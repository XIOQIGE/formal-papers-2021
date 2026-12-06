module

/-
Source paper attribution (adapted work):
Title: Isotonic regression for functionals of elicitation complexity greater than one
Authors: Anja Mühlemann, Johanna F. Ziegel
Copyright © 2021 Anja Mühlemann, Johanna F. Ziegel.
Source: https://arxiv.org/abs/2106.15369 (arXiv:2106.15369v1)
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
Adaptation notice: This Lean 4 formalization is an AI-generated derivative adapted from the
  source preprint above. Pursuant to CC BY 4.0 §5, the source work is provided as-is without
  warranty of any kind, and no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2106_15369.PartialOrder
public import Papers.arxiv_2106_15369.SimultaneousOptimality
public import Papers.arxiv_2106_15369.TotalOrder

/-!
# Worked Example (Figure 1) and Errata Counterexamples

This module formalizes the worked example in Figure 1 of Mühlemann and
Ziegel (`arXiv:2106.15369v1`) together with the constructive counterexamples documented in
`README.md#formalization-notes`:

* `fig_2biv_counterexample`: Figure 1, constructing the `n = 7` sample for
  `(q_{1/2}, ES_{1/2})` with `y = (10, 8, 8, 3, 10, 6, 7)`, verifying
  `gHat₁⁻ = (8, ..., 8)` and `gHat₂⁻ = (-11/2, -11/2, -11/2, -11/2, -6, -6, -6)`, showing failure
  of suffix optimality on `{z_5, z_6, z_7}`, and exhibiting `(g₁', g₂')` strictly beating
  `(gHat₁⁻, gHat₂⁻)` at `η = 13/2`.
* `prop_main_unweighted_counterexample`: Erratum 1 (Proposition 3.7 & Proposition A.4),
  demonstrating on `n = 2` with `h(t) = √(t² + 1) - t` (`h > 0`, `StrictAnti h`, `h → 0` at `∞`)
  that unweighted `gHat₁⁻(·; 1)` does not minimize the bivariate objective for non-constant `g₂`.
* `prop_criterion_unrestricted_counterexample`: Erratum 2 (Proposition 3.9 &
  Proposition A.6), demonstrating on `n = 2` that even when `gHat₂⁻ = (25, 25)` has zero
  jumps, **no** unrestricted simultaneously optimal pair `(gHat₁, gHat₂)` exists.
* `prop_criterion2_interval_counterexample`: Erratum 3, demonstrating
  on `n = 6` with `y = (10, 8, 8, 2, 10, 6)` that `(gHat₁⁻, gHat₂⁻)` is simultaneously optimal even
  though on the jump superlevel set `U = {z_5, z_6}` we have `gHat₁⁻|_{U} = (8, 8) ≠ (6, 6) =
  gHat_{1; U}⁻`.
* `lem_mixture_leftContinuous_counterexample`: Erratum 4, demonstrating
  that pointwise representation of `bregmanBayesScore` by `mixtureBregmanLoss` fails without
  left-continuity of `h`, even up to an additive `y`-only function `f(y)`.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_15369

/-- **Figure 1**: Constructive sample of `n = 7` points with
`(q_{1/2}, ES_{1/2})`, `V = quantileIdFun (1 / 2)`, `L = quantileLoss (1 / 2)`, and
`y = (10, 8, 8, 3, 10, 6, 7)` (matching `y₁ = y₅ > y₂ = y₃ > y₇ > y₆ > y₄`), verifying:
1. `V` is an identification function (`IsIdentificationFun V`),
   `gHat₁⁻ = isotoneIdLower z V 1 y = (8, 8, 8, 8, 8, 8, 8)`, and
   `gHat₂⁻ = antitoneLSE z 1 (L(gHat₁⁻, y)) = (-11/2, -11/2, -11/2, -11/2, -6, -6, -6)`.
2. At `m = 4` (1-based index `z_5`), `gHat₂⁻(z_4) = -11/2 > -6 = gHat₂⁻(z_5)` and
   `gHat₁⁻(z_4) = 8 = gHat₁⁻(z_5)`, yet `gHat₁⁻|_{4:6}` is not optimal on `{z_5, z_6, z_7}`
   because `g_alt = (7, 7, 7)` achieves loss `-19 < -18`.
3. Taking `g₁' = (7, ..., 7)` and
   `g₂' = antitoneLSE z 1 (L(g₁', y)) = (-5, -5, -5, -5, -6, -6, -7)`, at `η = 13/2` the candidate
   `(g₁', g₂')` strictly beats `(gHat₁⁻, gHat₂⁻)` (`-1/2 < 0`), so
   `(gHat₁⁻, gHat₂⁻)` is not unrestrictedly simultaneously optimal. -/
theorem fig_2biv_counterexample :
    let z : Fin 7 → ℕ := fun i ↦ i.1
    let y : Fin 7 → ℝ := ![10, 8, 8, 3, 10, 6, 7]
    let V : ℝ → ℝ → ℝ := quantileIdFun (1 / 2)
    let L : ℝ → ℝ → ℝ := quantileLoss (1 / 2)
    let gHat₁ : Fin 7 → ℝ := isotoneIdLower z V (fun _ ↦ 1) y
    let gHat₂ : Fin 7 → ℝ := antitoneLSE z (fun _ ↦ 1) (fun i ↦ L (gHat₁ i) (y i))
    let g₁' : Fin 7 → ℝ := ![7, 7, 7, 7, 7, 7, 7]
    let g₂' : Fin 7 → ℝ := ![-5, -5, -5, -5, -6, -6, -7]
    IsIdentificationFun V ∧
    gHat₁ = ![8, 8, 8, 8, 8, 8, 8] ∧
    gHat₂ = ![-11 / 2, -11 / 2, -11 / 2, -11 / 2, -6, -6, -6] ∧
    gHat₂ 4 < gHat₂ 3 ∧
    gHat₁ 3 = gHat₁ 4 ∧
    (∃ g_alt ∈ isotoneCone (fun i : suffixFinset 7 4 ↦ z i.1),
      ∑ i : suffixFinset 7 4, L (g_alt i) (y i.1) <
        ∑ i : suffixFinset 7 4, L (gHat₁ i.1) (y i.1)) ∧
    g₁' ∈ isotoneCone z ∧
    g₂' = antitoneLSE z (fun _ ↦ 1) (fun i ↦ L (g₁' i) (y i)) ∧
    (∑ i : Fin 7, elemBayesScore L (13 / 2) (g₁' i) (g₂' i) (y i) <
      ∑ i : Fin 7, elemBayesScore L (13 / 2) (gHat₁ i) (gHat₂ i) (y i)) ∧
    ¬ IsSimultaneouslyOptimal z V L gHat₁ gHat₂ y := by
  intro z y V L gHat₁ gHat₂ g₁' g₂'
  have hV : IsIdentificationFun V := IsIdentificationFun.of_quantile (1 / 2)
  have hbr : ∀ S : Finset (Fin 7), S.Nonempty →
      (∃ a, ∑ i ∈ S, (1 : ℝ) * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, (1 : ℝ) * V b (y i)) := by
    intro S hS
    refine ⟨⟨-1, Finset.sum_neg (fun i _ ↦ ?_) hS⟩, ⟨11, Finset.sum_pos (fun i _ ↦ ?_) hS⟩⟩
    · fin_cases i <;> dsimp only [V, quantileIdFun_def, y] <;> norm_num
    · fin_cases i <;> dsimp only [V, quantileIdFun_def, y] <;> norm_num
  have hg1_cone : gHat₁ ∈ isotoneCone z :=
    isotoneIdLower_mem_isotoneCone hV (fun _ ↦ zero_le_one) hbr
  have hgHat₁_eq : gHat₁ = ![8, 8, 8, 8, 8, 8, 8] := by
    have hupper6 : gHat₁ 6 ≤ 8 := by
      dsimp only [gHat₁]
      rw [isotoneIdLower_def, Finset.sup'_le_iff]
      intro U hU
      have hL₀ : Finset.univ ∈ lowerSetsContaining z 6 :=
        mem_lowerSetsContaining_iff.mpr ⟨univ_mem_inducedLowerSets z, Finset.mem_univ 6⟩
      refine le_trans (Finset.inf'_le _ hL₀) ?_
      have hne : (U ∩ Finset.univ).Nonempty :=
        inter_nonempty_of_mem_upperSetsContaining_of_mem_lowerSetsContaining hU hL₀
      obtain ⟨hneg, _⟩ := hbr (U ∩ Finset.univ) hne
      rw [idFunctionalLower_def]
      refine csSup_le hneg fun r hr ↦ ?_
      by_contra hgt; push Not at hgt
      obtain ⟨hU_up, h6_U⟩ := mem_upperSetsContaining_iff.mp hU
      have hstep : ∀ a b : Fin 7, a ∈ U → a ≤ b → b ∈ U := fun a b ha hab ↦
        (mem_inducedUpperSets_iff.mp hU_up) ha (show z a ≤ z b by simp [z, hab])
      have hsum_eq :
          ∑ i ∈ U ∩ Finset.univ, (1 : ℝ) * V r (y i) =
            ∑ i : Fin 7, if i ∈ U then V r (y i) else 0 := by
        rw [Finset.inter_univ, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        simp only [one_mul]
      have hv0 : -1 / 2 ≤ V r (y 0) := by
        dsimp only [V, quantileIdFun_def, y]; split_ifs <;> norm_num
      have hv1 : V r (y 1) = 1 / 2 := by
        dsimp only [V, quantileIdFun_def, y]; simp [hgt]; norm_num
      have hv2 : V r (y 2) = 1 / 2 := by
        dsimp only [V, quantileIdFun_def, y]; simp [hgt]; norm_num
      have hv3 : V r (y 3) = 1 / 2 := by
        dsimp only [V, quantileIdFun_def, y]
        have : (3 : ℝ) < r := by linarith
        simp [this]; norm_num
      have hv4 : -1 / 2 ≤ V r (y 4) := by
        dsimp only [V, quantileIdFun_def, y]; split_ifs <;> norm_num
      have hv5 : V r (y 5) = 1 / 2 := by
        dsimp only [V, quantileIdFun_def, y]
        have : (6 : ℝ) < r := by linarith
        simp [this]; norm_num
      have hv6 : V r (y 6) = 1 / 2 := by
        dsimp only [V, quantileIdFun_def, y]
        have : (7 : ℝ) < r := by linarith
        simp [this]; norm_num
      have hb0 : (if (0 : Fin 7) ∈ U then -1 / 2 else 0) ≤
          if (0 : Fin 7) ∈ U then V r (y 0) else 0 := by split_ifs <;> linarith
      have hb4 : (if (4 : Fin 7) ∈ U then -1 / 2 else 0) ≤
          if (4 : Fin 7) ∈ U then V r (y 4) else 0 := by split_ifs <;> linarith
      have hb2 : (0 : ℝ) ≤ if (2 : Fin 7) ∈ U then 1 / 2 else 0 := by split_ifs <;> norm_num
      have hb3 : (0 : ℝ) ≤ if (3 : Fin 7) ∈ U then 1 / 2 else 0 := by split_ifs <;> norm_num
      rw [Set.mem_ofPred_eq] at hr
      rw [hsum_eq, Fin.sum_univ_seven] at hr
      simp only [hv1, hv2, hv3, hv5, hv6, h6_U, ↓reduceIte] at hr
      have hc01 : (0 : ℝ) ≤ (if (0 : Fin 7) ∈ U then (-1 / 2 : ℝ) else 0) +
          if (1 : Fin 7) ∈ U then 1 / 2 else 0 := by
        by_cases h0 : (0 : Fin 7) ∈ U
        · have h1 : (1 : Fin 7) ∈ U := hstep 0 1 h0 (by decide)
          simp [h0, h1]; norm_num
        · by_cases h1 : (1 : Fin 7) ∈ U <;> simp [h0, h1]
      have hc45 : (0 : ℝ) ≤ (if (4 : Fin 7) ∈ U then (-1 / 2 : ℝ) else 0) +
          if (5 : Fin 7) ∈ U then 1 / 2 else 0 := by
        by_cases h4 : (4 : Fin 7) ∈ U
        · have h5 : (5 : Fin 7) ∈ U := hstep 4 5 h4 (by decide)
          simp [h4, h5]; norm_num
        · by_cases h5 : (5 : Fin 7) ∈ U <;> simp [h4, h5]
      linarith
    have hlower0 : 8 ≤ gHat₁ 0 := by
      dsimp only [gHat₁]
      rw [isotoneIdLower_def]
      have hU₀ : Finset.univ ∈ upperSetsContaining z 0 :=
        mem_upperSetsContaining_iff.mpr ⟨univ_mem_inducedUpperSets z, Finset.mem_univ 0⟩
      refine le_trans (Finset.le_inf' (lowerSetsContaining_nonempty z 0) _ fun L' hL' ↦ ?_)
        (Finset.le_sup' (f := fun U ↦ (lowerSetsContaining z 0).inf'
          (lowerSetsContaining_nonempty z 0) fun L' ↦
            idFunctionalLower V (fun _ ↦ 1) y (U ∩ L')) hU₀)
      obtain ⟨hL'_low, h0_L'⟩ := mem_lowerSetsContaining_iff.mp hL'
      have hne : (Finset.univ ∩ L').Nonempty := ⟨0, Finset.mem_inter.mpr ⟨Finset.mem_univ 0, h0_L'⟩⟩
      obtain ⟨_, hpos⟩ := hbr (Finset.univ ∩ L') hne
      have hstep : ∀ k m : Fin 7, k ∈ L' → m ≤ k → m ∈ L' := fun k m hk hmk ↦
        (mem_inducedLowerSets_iff.mp hL'_low) hk (show z m ≤ z k by simp [z, hmk])
      refine le_of_forall_lt fun r hr ↦ ?_
      let x₀ : ℝ := (r + 8) / 2
      have hrx₀ : r < x₀ := by dsimp only [x₀]; linarith
      have hx₀8 : x₀ < 8 := by dsimp only [x₀]; linarith
      have hsum_neg : ∑ i ∈ Finset.univ ∩ L', (1 : ℝ) * V x₀ (y i) < 0 := by
        have hsum_eq :
            ∑ i ∈ Finset.univ ∩ L', (1 : ℝ) * V x₀ (y i) =
              ∑ i : Fin 7, if i ∈ L' then V x₀ (y i) else 0 := by
          rw [Finset.univ_inter, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          simp only [one_mul]
        have hv0 : V x₀ (y 0) = -1 / 2 := by
          dsimp only [V, quantileIdFun_def, y]
          have : ¬ (10 : ℝ) < x₀ := by linarith
          simp [this]; norm_num
        have hv1 : V x₀ (y 1) = -1 / 2 := by
          dsimp only [V, quantileIdFun_def, y]
          have : ¬ (8 : ℝ) < x₀ := by linarith
          simp [this]; norm_num
        have hv2 : V x₀ (y 2) = -1 / 2 := by
          dsimp only [V, quantileIdFun_def, y]
          have : ¬ (8 : ℝ) < x₀ := by linarith
          simp [this]; norm_num
        have hv4 : V x₀ (y 4) = -1 / 2 := by
          dsimp only [V, quantileIdFun_def, y]
          have : ¬ (10 : ℝ) < x₀ := by linarith
          simp [this]; norm_num
        have hv3 : V x₀ (y 3) ≤ 1 / 2 := by
          dsimp only [V, quantileIdFun_def, y]; split_ifs <;> norm_num
        have hv5 : V x₀ (y 5) ≤ 1 / 2 := by
          dsimp only [V, quantileIdFun_def, y]; split_ifs <;> norm_num
        have hv6 : V x₀ (y 6) ≤ 1 / 2 := by
          dsimp only [V, quantileIdFun_def, y]; split_ifs <;> norm_num
        have hb3 : (if (3 : Fin 7) ∈ L' then V x₀ (y 3) else 0) ≤
            if (3 : Fin 7) ∈ L' then 1 / 2 else 0 := by split_ifs <;> linarith
        have hb5 : (if (5 : Fin 7) ∈ L' then V x₀ (y 5) else 0) ≤
            if (5 : Fin 7) ∈ L' then 1 / 2 else 0 := by split_ifs <;> linarith
        have hb6 : (if (6 : Fin 7) ∈ L' then V x₀ (y 6) else 0) ≤
            if (6 : Fin 7) ∈ L' then 1 / 2 else 0 := by split_ifs <;> linarith
        have hc23 : (if (2 : Fin 7) ∈ L' then (-1 / 2 : ℝ) else 0) +
            (if (3 : Fin 7) ∈ L' then 1 / 2 else 0) ≤ 0 := by
          by_cases h3 : (3 : Fin 7) ∈ L'
          · have h2 : (2 : Fin 7) ∈ L' := hstep 3 2 h3 (by decide)
            simp [h2, h3]; norm_num
          · by_cases h2 : (2 : Fin 7) ∈ L' <;> simp [h2, h3]; norm_num
        have hc45 : (if (4 : Fin 7) ∈ L' then (-1 / 2 : ℝ) else 0) +
            (if (5 : Fin 7) ∈ L' then 1 / 2 else 0) ≤ 0 := by
          by_cases h5 : (5 : Fin 7) ∈ L'
          · have h4 : (4 : Fin 7) ∈ L' := hstep 5 4 h5 (by decide)
            simp [h4, h5]; norm_num
          · by_cases h4 : (4 : Fin 7) ∈ L' <;> simp [h4, h5]; norm_num
        have hc16 : (if (1 : Fin 7) ∈ L' then (-1 / 2 : ℝ) else 0) +
            (if (6 : Fin 7) ∈ L' then 1 / 2 else 0) ≤ 0 := by
          by_cases h6 : (6 : Fin 7) ∈ L'
          · have h1 : (1 : Fin 7) ∈ L' := hstep 6 1 h6 (by decide)
            simp [h1, h6]; norm_num
          · by_cases h1 : (1 : Fin 7) ∈ L' <;> simp [h1, h6]; norm_num
        rw [hsum_eq, Fin.sum_univ_seven]
        simp only [hv0, hv1, hv2, hv4, h0_L', ↓reduceIte]
        linarith
      exact lt_of_lt_of_le hrx₀
        (le_idFunctionalLower_of_weightedSum_lt_zero hV (fun _ _ ↦ zero_le_one) hpos hsum_neg)
    ext j
    have hj_val : (![8, 8, 8, 8, 8, 8, 8] : Fin 7 → ℝ) j = 8 := by fin_cases j <;> rfl
    have h0j : gHat₁ 0 ≤ gHat₁ j := hg1_cone (show z 0 ≤ z j by simp [z])
    have hj6 : gHat₁ j ≤ gHat₁ 6 := hg1_cone (show z j ≤ z 6 by
      simp only [z]; exact Nat.le_of_lt_succ j.2)
    rw [hj_val]
    linarith
  have hgHat₂_eq : gHat₂ = ![-11 / 2, -11 / 2, -11 / 2, -11 / 2, -6, -6, -6] := by
    dsimp only [gHat₂]
    symm
    rw [eq_antitoneLSE_iff_variational (fun _ ↦ zero_lt_one)]
    refine ⟨?_, fun h hh ↦ ?_⟩
    · intro a b hab
      have hab' : a ≤ b := by
        by_contra hlt; push Not at hlt
        exact not_le_of_gt (by simpa [z] using hlt) hab
      fin_cases a <;> fin_cases b <;> simp at hab' ⊢ <;> norm_num
    · rw [hgHat₁_eq]
      have h03 : h 3 ≤ h 0 := hh (show z 0 ≤ z 3 by simp [z])
      have h13 : h 3 ≤ h 1 := hh (show z 1 ≤ z 3 by simp [z])
      have h23 : h 3 ≤ h 2 := hh (show z 2 ≤ z 3 by simp [z])
      have h45 : h 5 ≤ h 4 := hh (show z 4 ≤ z 5 by simp [z])
      simp only [Fin.sum_univ_seven, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
        y, L, quantileLoss_def]
      norm_num
      linarith
  have hjump : gHat₂ 4 < gHat₂ 3 := by rw [hgHat₂_eq]; norm_num
  have hflat : gHat₁ 3 = gHat₁ 4 := by rw [hgHat₁_eq]; norm_num
  have hsuf_subopt :
      ∃ g_alt ∈ isotoneCone (fun i : suffixFinset 7 4 ↦ z i.1),
        ∑ i : suffixFinset 7 4, L (g_alt i) (y i.1) <
          ∑ i : suffixFinset 7 4, L (gHat₁ i.1) (y i.1) := by
    refine ⟨fun _ ↦ 7, fun _ _ _ ↦ le_rfl, ?_⟩
    have hsum1 :
        (∑ i : suffixFinset 7 4, L ((fun _ ↦ (7 : ℝ)) i) (y i.1)) =
          ∑ i ∈ suffixFinset 7 4, L 7 (y i) :=
      (Finset.sum_coe_sort (suffixFinset 7 4) fun i ↦ L 7 (y i)).symm
    have hsum2 :
        (∑ i : suffixFinset 7 4, L (gHat₁ i.1) (y i.1)) =
          ∑ i ∈ suffixFinset 7 4, L (gHat₁ i) (y i) :=
      (Finset.sum_coe_sort (suffixFinset 7 4) fun i ↦ L (gHat₁ i) (y i)).symm
    rw [hsum1, hsum2, hgHat₁_eq]
    have hsuf4 : suffixFinset 7 4 = {4, 5, 6} := by
      ext i; fin_cases i <;> simp [mem_suffixFinset_iff]
    rw [hsuf4, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [L, quantileLoss_def, y, Matrix.cons_val]
    norm_num
  have hg₁'_cone : g₁' ∈ isotoneCone z := by
    intro a b _; fin_cases a <;> fin_cases b <;> simp [g₁']
  have hg₂'_eq : g₂' = antitoneLSE z (fun _ ↦ 1) (fun i ↦ L (g₁' i) (y i)) := by
    rw [eq_antitoneLSE_iff_variational (fun _ ↦ zero_lt_one)]
    refine ⟨?_, fun h hh ↦ ?_⟩
    · intro a b hab
      have hab' : a ≤ b := by
        by_contra hlt; push Not at hlt
        exact not_le_of_gt (by simpa [z] using hlt) hab
      fin_cases a <;> fin_cases b <;> simp at hab' ⊢ <;> norm_num [g₂']
    · have h03 : h 3 ≤ h 0 := hh (show z 0 ≤ z 3 by simp [z])
      have h13 : h 3 ≤ h 1 := hh (show z 1 ≤ z 3 by simp [z])
      have h23 : h 3 ≤ h 2 := hh (show z 2 ≤ z 3 by simp [z])
      have h45 : h 5 ≤ h 4 := hh (show z 4 ≤ z 5 by simp [z])
      simp only [Fin.sum_univ_seven, Fin.isValue, g₁', g₂', y, L,
        quantileLoss_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val]
      norm_num
      linarith
  have hg₂'_cone : g₂' ∈ antitoneCone z := by
    rw [hg₂'_eq]; exact antitoneLSE_mem_antitoneCone z _ _
  have hmurphy :
      ∑ i : Fin 7, elemBayesScore L (13 / 2) (g₁' i) (g₂' i) (y i) <
        ∑ i : Fin 7, elemBayesScore L (13 / 2) (gHat₁ i) (gHat₂ i) (y i) := by
    rw [hgHat₁_eq, hgHat₂_eq]
    simp only [Fin.sum_univ_seven, Fin.isValue, elemBayesScore_def, g₁', g₂', y, L,
      quantileLoss_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val]
    norm_num
  have hnot_sim : ¬ IsSimultaneouslyOptimal z V L gHat₁ gHat₂ y := by
    intro hsim
    rw [isSimultaneouslyOptimal_iff] at hsim
    exact not_lt_of_ge (hsim.2.2.2 (13 / 2) hg₁'_cone hg₂'_cone) hmurphy
  exact ⟨hV, hgHat₁_eq, hgHat₂_eq, hjump, hflat, hsuf_subopt,
    hg₁'_cone, hg₂'_eq, hmurphy, hnot_sim⟩

private lemma sqrt_sq_add_one_gt (t : ℝ) : t < Real.sqrt (t ^ 2 + 1) := by
  have hs_nonneg : 0 ≤ Real.sqrt (t ^ 2 + 1) := Real.sqrt_nonneg _
  have hs_sq : Real.sqrt (t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (by positivity)
  nlinarith

/-- **Erratum 1 Counterexample (Proposition 3.7 & Proposition A.4)**: Demonstrates that
for non-constant weights `w_i = h(g₂(z_i))`, Proposition 3.7 and Proposition A.4 require the
*weighted* estimator `gHat₁⁻(·; h(g₂))` rather than the unweighted `gHat₁⁻(·; 1)`: under the
standing assumptions `h : ℝ → (0, ∞)` strictly decreasing with `lim_{x → ∞} h(x) = 0`
(`h(t) = √(t² + 1) - t`), for `n = 2`, `y = (10, 0)`, squared error `L(x, y) = (x - y)²`,
and `g₂ = (0, -4900 / 99)`, the weights are `h(g₂) = (1, 99)`, so the unweighted isotonic LSE
`gHat₁_unweighted = (5, 5)` has strictly larger bivariate objective than `g₁ = (0, 0)`. -/
theorem prop_main_unweighted_counterexample :
    (let z : Fin 2 → ℕ := ![0, 1]
    let y : Fin 2 → ℝ := ![10, 0]
    let L : ℝ → ℝ → ℝ := fun x₁ y₀ ↦ (x₁ - y₀) ^ 2
    let h : ℝ → ℝ := fun t ↦ Real.sqrt (t ^ 2 + 1) - t
    let g₂ : Fin 2 → ℝ := ![0, -4900 / 99]
    let gHat₁_unweighted : Fin 2 → ℝ := isotoneLSE z (fun _ ↦ 1) y
    (∀ t : ℝ, 0 < h t) ∧
    StrictAnti h ∧
    Tendsto h atTop (nhds 0) ∧
    g₂ ∈ antitoneCone z ∧
    gHat₁_unweighted = ![5, 5] ∧
    (![0, 0] : Fin 2 → ℝ) ∈ isotoneCone z ∧
    isoBregmanObj L h ![0, 0] g₂ y < isoBregmanObj L h gHat₁_unweighted g₂ y) := by
  intro z y L h g₂ gHat₁_unweighted
  have hh_pos : ∀ t : ℝ, 0 < h t := fun t ↦ sub_pos.mpr (sqrt_sq_add_one_gt t)
  have hh_anti : StrictAnti h := by
    intro a b hab
    have hha : 0 < h a := hh_pos a
    have hhb : 0 < h b := hh_pos b
    have hsa_pos : 0 < Real.sqrt (a ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsb_pos : 0 < Real.sqrt (b ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsq_a : Real.sqrt (a ^ 2 + 1) ^ 2 = a ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hsq_b : Real.sqrt (b ^ 2 + 1) ^ 2 = b ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hid :
        (h a - h b) * (Real.sqrt (a ^ 2 + 1) + Real.sqrt (b ^ 2 + 1)) =
          (b - a) * (h a + h b) := by
      dsimp only [h]
      calc
        ((Real.sqrt (a ^ 2 + 1) - a) - (Real.sqrt (b ^ 2 + 1) - b)) *
            (Real.sqrt (a ^ 2 + 1) + Real.sqrt (b ^ 2 + 1)) =
          (Real.sqrt (a ^ 2 + 1) ^ 2 - Real.sqrt (b ^ 2 + 1) ^ 2) +
            (b - a) * (Real.sqrt (a ^ 2 + 1) + Real.sqrt (b ^ 2 + 1)) := by ring
        _ = ((a ^ 2 + 1) - (b ^ 2 + 1)) +
            (b - a) * (Real.sqrt (a ^ 2 + 1) + Real.sqrt (b ^ 2 + 1)) := by rw [hsq_a, hsq_b]
        _ = (b - a) * ((Real.sqrt (a ^ 2 + 1) - a) + (Real.sqrt (b ^ 2 + 1) - b)) := by ring
    nlinarith
  have hh_top : Tendsto h atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨1 / ε + 1, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
    have h1 : t < Real.sqrt (t ^ 2 + 1) := sqrt_sq_add_one_gt t
    have hprod : h t * (Real.sqrt (t ^ 2 + 1) + t) = 1 := by
      dsimp only [h]
      calc
        (Real.sqrt (t ^ 2 + 1) - t) * (Real.sqrt (t ^ 2 + 1) + t) =
            Real.sqrt (t ^ 2 + 1) ^ 2 - t ^ 2 := by ring
        _ = (t ^ 2 + 1) - t ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ = 1 := by ring
    have hlt_eps : h t < ε := by
      have hgt : 1 / ε < Real.sqrt (t ^ 2 + 1) + t := by linarith
      rw [div_lt_iff₀ hε] at hgt
      nlinarith [hh_pos t]
    rw [Real.dist_eq, sub_zero, abs_of_pos (hh_pos t)]
    exact hlt_eps
  have hg2_anti : g₂ ∈ antitoneCone z := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [z] at hab <;> norm_num [g₂]
  have hunw_eq : gHat₁_unweighted = ![5, 5] := by
    dsimp only [gHat₁_unweighted]
    symm
    rw [eq_isotoneLSE_iff_variational (fun _ ↦ zero_lt_one)]
    refine ⟨?_, fun g hg ↦ ?_⟩
    · intro a b _; fin_cases a <;> fin_cases b <;> simp
    · have h01 : g 0 ≤ g 1 := hg (show z 0 ≤ z 1 by simp [z])
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, y]
      linarith
  have h0_iso : (![0, 0] : Fin 2 → ℝ) ∈ isotoneCone z := by
    intro a b _; fin_cases a <;> fin_cases b <;> simp
  have hh0 : h (g₂ 0) = 1 := by
    simp [h, g₂]
  have hh1 : h (g₂ 1) = 99 := by
    dsimp only [h, g₂]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have hsq : Real.sqrt ((-4900 / 99 : ℝ) ^ 2 + 1) = 4901 / 99 := by
      rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    rw [hsq]
    norm_num
  have hstrict : isoBregmanObj L h ![0, 0] g₂ y < isoBregmanObj L h gHat₁_unweighted g₂ y := by
    rw [hunw_eq]
    simp only [isoBregmanObj_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      hh0, hh1, L, y]
    norm_num
    linarith
  exact ⟨hh_pos, hh_anti, hh_top, hg2_anti, hunw_eq, h0_iso, hstrict⟩

/-- **Erratum 2 Counterexample (Proposition 3.9 & Proposition A.6)**:
Demonstrates that under unrestricted competition `IsSimultaneouslyOptimal` (eqs. `(eq:elem1)`–
`(eq:elem2)` without restricting `g₁'` to `T`-optimal isotonic functions), even when `gHat₂⁻` is
constant with zero jumps so Proposition 3.9's jump criterion holds vacuously, **no** unrestricted
simultaneously optimal pair `(gHat₁, gHat₂)` exists: for `n = 2`, `z = (0, 1)`, `y = (10, 0)`,
`V(η, y) = 2(η - y)`, and `L(x₁, y) = (x₁ - y)²`, any `IsSimultaneouslyOptimal` pair is forced
to equal `((5, 5), (25, 25))`, which is strictly beaten at `η = -10` by `((0, 0), (100, 0))`. -/
theorem prop_criterion_unrestricted_counterexample :
    let z : Fin 2 → ℕ := ![0, 1]
    let y : Fin 2 → ℝ := ![10, 0]
    let V : ℝ → ℝ → ℝ := fun η y₀ ↦ 2 * (η - y₀)
    let L : ℝ → ℝ → ℝ := fun x₁ y₀ ↦ (x₁ - y₀) ^ 2
    let gHat₁_minus : Fin 2 → ℝ := isotoneLSE z (fun _ ↦ 1) y
    let gHat₂_minus : Fin 2 → ℝ := antitoneLSE z (fun _ ↦ 1) (fun i ↦ L (gHat₁_minus i) (y i))
    gHat₁_minus = ![5, 5] ∧
    gHat₂_minus = ![25, 25] ∧
    (∀ (m : ℕ) (hm1 : 1 ≤ m) (hm : m < 2),
      ¬ gHat₂_minus ⟨m, hm⟩ < gHat₂_minus ⟨m - 1, by omega⟩) ∧
    ∀ gHat₁ gHat₂ : Fin 2 → ℝ, ¬ IsSimultaneouslyOptimal z V L gHat₁ gHat₂ y := by
  intro z y V L gHat₁_minus gHat₂_minus
  have hg1_eq : gHat₁_minus = ![5, 5] := by
    dsimp only [gHat₁_minus]
    symm
    rw [eq_isotoneLSE_iff_variational (fun _ ↦ zero_lt_one)]
    refine ⟨?_, fun g hg ↦ ?_⟩
    · intro a b _; fin_cases a <;> fin_cases b <;> simp
    · have h01 : g 0 ≤ g 1 := hg (show z 0 ≤ z 1 by simp [z])
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, y]
      linarith
  have hg2_eq : gHat₂_minus = ![25, 25] := by
    dsimp only [gHat₂_minus]
    symm
    rw [eq_antitoneLSE_iff_variational (fun _ ↦ zero_lt_one)]
    refine ⟨?_, fun h hh ↦ ?_⟩
    · intro a b _; fin_cases a <;> fin_cases b <;> simp
    · rw [hg1_eq]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, L, y]
      norm_num
  have hno_jump :
      ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm : m < 2),
        ¬ gHat₂_minus ⟨m, hm⟩ < gHat₂_minus ⟨m - 1, by omega⟩ := by
    intro m hm1 hm
    have hm_eq : m = 1 := by omega
    subst hm_eq
    rw [hg2_eq]
    norm_num
  have hnot_any : ∀ gHat₁ gHat₂ : Fin 2 → ℝ, ¬ IsSimultaneouslyOptimal z V L gHat₁ gHat₂ y := by
    intro gHat₁ gHat₂ hsim
    rw [isSimultaneouslyOptimal_iff, isElementaryFirstOptimal_iff] at hsim
    obtain ⟨hg1_iso, hg2_anti, ⟨_, hopt1⟩, hopt2⟩ := hsim
    have hg1_01 : gHat₁ 0 ≤ gHat₁ 1 := hg1_iso (show z 0 ≤ z 1 by simp [z])
    have h5_iso : (![5, 5] : Fin 2 → ℝ) ∈ isotoneCone z := by
      intro a b _; fin_cases a <;> fin_cases b <;> simp
    have h25_anti : (![25, 25] : Fin 2 → ℝ) ∈ antitoneCone z := by
      intro a b _; fin_cases a <;> fin_cases b <;> simp
    have hg1_val : gHat₁ = ![5, 5] := by
      have h_above : ∀ ε > 0, ε < 1 → gHat₁ 1 ≤ 5 + ε := by
        intro ε hε hε1
        have h1 := hopt1 (5 + ε / 2) h5_iso
        simp only [Fin.sum_univ_two, elemIdScore_def, V, y, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h1
        have hc10 : 5 + ε / 2 ≤ 10 := by linarith
        have hc0 : ¬ 5 + ε / 2 ≤ 0 := by linarith
        have hc5 : ¬ 5 + ε / 2 ≤ 5 := by linarith
        by_contra hgt; push Not at hgt
        have hle1 : 5 + ε / 2 ≤ gHat₁ 1 := by linarith
        by_cases hle0 : 5 + ε / 2 ≤ gHat₁ 0 <;>
          · simp only [hle0, hle1, hc10, hc0, hc5, ↓reduceIte] at h1
            norm_num at h1; linarith
      have h_below : ∀ ε > 0, ε < 1 → 5 - ε ≤ gHat₁ 0 := by
        intro ε hε hε1
        have h1 := hopt1 (5 - ε / 2) h5_iso
        simp only [Fin.sum_univ_two, elemIdScore_def, V, y, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h1
        have hc10 : 5 - ε / 2 ≤ 10 := by linarith
        have hc0 : ¬ 5 - ε / 2 ≤ 0 := by linarith
        have hc5 : 5 - ε / 2 ≤ 5 := by linarith
        by_contra hlt; push Not at hlt
        have hn0 : ¬ 5 - ε / 2 ≤ gHat₁ 0 := by linarith
        by_cases hle1 : 5 - ε / 2 ≤ gHat₁ 1 <;>
          · simp only [hn0, hle1, hc10, hc0, hc5, ↓reduceIte] at h1
            norm_num at h1; linarith
      have hg1_0_eq : gHat₁ 0 = 5 := le_antisymm
        (le_of_forall_pos_le_add fun ε hε ↦ le_trans hg1_01
          (le_trans (h_above (min ε (1 / 2)) (lt_min hε (by norm_num))
            (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
            (by linarith [min_le_left ε (1 / 2)])))
        (le_of_forall_pos_le_add fun ε hε ↦ by
          have hb := h_below (min ε (1 / 2)) (lt_min hε (by norm_num))
            (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
          linarith [min_le_left ε (1 / 2)])
      have hg1_1_eq : gHat₁ 1 = 5 := le_antisymm
        (le_of_forall_pos_le_add fun ε hε ↦
          le_trans (h_above (min ε (1 / 2)) (lt_min hε (by norm_num))
            (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
            (by linarith [min_le_left ε (1 / 2)]))
        (le_trans (le_of_forall_pos_le_add fun ε hε ↦ by
          have hb := h_below (min ε (1 / 2)) (lt_min hε (by norm_num))
            (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
          linarith [min_le_left ε (1 / 2)]) hg1_01)
      ext i; fin_cases i <;> simp [hg1_0_eq, hg1_1_eq]
    have hg2_val : gHat₂ = ![25, 25] := by
      have hg2_10 : gHat₂ 1 ≤ gHat₂ 0 := hg2_anti (show z 0 ≤ z 1 by simp [z])
      have h_above : ∀ ε > 0, ε < 1 → gHat₂ 0 ≤ 25 + ε := by
        intro ε hε hε1
        have h2 := hopt2 (-25 - ε / 2) hg1_iso h25_anti
        rw [hg1_val] at h2
        simp only [Fin.sum_univ_two, elemBayesScore_def, L, y, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h2
        have hc25 : -25 - ε / 2 ≤ -25 := by linarith
        have hc0 : -25 - ε / 2 ≤ 0 := by linarith
        by_contra hgt; push Not at hgt
        have hn0 : ¬ -25 - ε / 2 ≤ -gHat₂ 0 := by linarith
        by_cases hle1 : -25 - ε / 2 ≤ -gHat₂ 1 <;>
          · simp only [hn0, hle1, hc25, hc0, ↓reduceIte] at h2
            norm_num at h2; linarith
      have h_below : ∀ ε > 0, ε < 1 → 25 - ε ≤ gHat₂ 1 := by
        intro ε hε hε1
        have h2 := hopt2 (-25 + ε / 2) hg1_iso h25_anti
        rw [hg1_val] at h2
        simp only [Fin.sum_univ_two, elemBayesScore_def, L, y, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h2
        have hc25 : ¬ -25 + ε / 2 ≤ -25 := by linarith
        have hc0 : -25 + ε / 2 ≤ 0 := by linarith
        by_contra hlt; push Not at hlt
        have hle1 : -25 + ε / 2 ≤ -gHat₂ 1 := by linarith
        by_cases hle0 : -25 + ε / 2 ≤ -gHat₂ 0 <;>
          · simp only [hle0, hle1, hc25, hc0, ↓reduceIte] at h2
            norm_num at h2; linarith
      have hg2_0_eq : gHat₂ 0 = 25 := le_antisymm
        (le_of_forall_pos_le_add fun ε hε ↦
          le_trans (h_above (min ε (1 / 2)) (lt_min hε (by norm_num))
            (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
            (by linarith [min_le_left ε (1 / 2)]))
        (le_trans (le_of_forall_pos_le_add fun ε hε ↦ by
          have hb := h_below (min ε (1 / 2)) (lt_min hε (by norm_num))
            (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
          linarith [min_le_left ε (1 / 2)]) hg2_10)
      have hg2_1_eq : gHat₂ 1 = 25 := le_antisymm
        (le_of_forall_pos_le_add fun ε hε ↦ le_trans hg2_10
          (le_trans (h_above (min ε (1 / 2)) (lt_min hε (by norm_num))
            (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
            (by linarith [min_le_left ε (1 / 2)])))
        (le_of_forall_pos_le_add fun ε hε ↦ by
          have hb := h_below (min ε (1 / 2)) (lt_min hε (by norm_num))
            (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
          linarith [min_le_left ε (1 / 2)])
      ext i; fin_cases i <;> simp [hg2_0_eq, hg2_1_eq]
    let g₁' : Fin 2 → ℝ := ![0, 0]
    let g₂' : Fin 2 → ℝ := ![100, 0]
    have hg₁' : g₁' ∈ isotoneCone z := by
      intro a b _; fin_cases a <;> fin_cases b <;> simp [g₁']
    have hg₂' : g₂' ∈ antitoneCone z := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [z] at hab <;> norm_num [g₂']
    have hcomp := hopt2 (-10) hg₁' hg₂'
    rw [hg1_val, hg2_val] at hcomp
    simp only [Fin.sum_univ_two, elemBayesScore_def, g₁', g₂', y, L,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hcomp
    norm_num at hcomp
  exact ⟨hg1_eq, hg2_eq, hno_jump, hnot_any⟩

/-- **Erratum 3 Counterexample**: Demonstrates that for interval-valued
functionals such as `(q_{1/2}, ES_{1/2})`, even when `(gHat₁⁻, gHat₂⁻)` IS unrestrictedly
simultaneously optimal (`IsSimultaneouslyOptimal` and `IsSimultaneouslyOptimalPO`) on `n = 6`
points `y = (10, 8, 8, 2, 10, 6)`, its restriction `gHat₁⁻|_U = (8, 8)` to the jump superlevel set
`U = {z_5, z_6}` (`suffixFinset 6 4`, assumed by `gHat₂⁻ = (-5, -5, -5, -5, -6, -6)` at
`η = 11/2`) need **not** equal the subsample lower estimator `gHat_{1; U}⁻ = (6, 6)` — it is only
required to be *an optimal* isotonic solution on `U`. -/
theorem prop_criterion2_interval_counterexample :
    let z : Fin 6 → ℕ := fun i ↦ i.1
    let y : Fin 6 → ℝ := ![10, 8, 8, 2, 10, 6]
    let V : ℝ → ℝ → ℝ := quantileIdFun (1 / 2)
    let L : ℝ → ℝ → ℝ := quantileLoss (1 / 2)
    let gHat₁ : Fin 6 → ℝ := isotoneIdLower z V (fun _ ↦ 1) y
    let gHat₂ : Fin 6 → ℝ := antitoneLSE z (fun _ ↦ 1) (fun i ↦ L (gHat₁ i) (y i))
    let U : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 ↦ (11 / 2 : ℝ) ≤ -gHat₂ i
    gHat₁ = ![8, 8, 8, 8, 8, 8] ∧
    gHat₂ = ![-5, -5, -5, -5, -6, -6] ∧
    IsSimultaneouslyOptimal z V L gHat₁ gHat₂ y ∧
    IsSimultaneouslyOptimalPO z V L gHat₁ gHat₂ y ∧
    U = suffixFinset 6 4 ∧
    isotoneIdLower (fun i : U ↦ z i.1) V (fun _ ↦ 1) (fun i : U ↦ y i.1) ≠
      (fun i : U ↦ gHat₁ i.1) := by
  intro z y V L gHat₁ gHat₂ U
  have hV : IsIdentificationFun V := IsIdentificationFun.of_quantile (1 / 2)
  have hbr : ∀ S : Finset (Fin 6), S.Nonempty →
      (∃ a, ∑ i ∈ S, (1 : ℝ) * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, (1 : ℝ) * V b (y i)) := by
    intro S hS
    refine ⟨⟨-1, Finset.sum_neg (fun i _ ↦ ?_) hS⟩, ⟨11, Finset.sum_pos (fun i _ ↦ ?_) hS⟩⟩
    · fin_cases i <;> dsimp only [V, quantileIdFun_def, y] <;> norm_num
    · fin_cases i <;> dsimp only [V, quantileIdFun_def, y] <;> norm_num
  have hg1_cone : gHat₁ ∈ isotoneCone z :=
    isotoneIdLower_mem_isotoneCone hV (fun _ ↦ zero_le_one) hbr
  have hg1_eq : gHat₁ = ![8, 8, 8, 8, 8, 8] := by
    have hupper5 : gHat₁ 5 ≤ 8 := by
      dsimp only [gHat₁]
      rw [isotoneIdLower_def, Finset.sup'_le_iff]
      intro U' hU'
      have hL₀ : Finset.univ ∈ lowerSetsContaining z 5 :=
        mem_lowerSetsContaining_iff.mpr ⟨univ_mem_inducedLowerSets z, Finset.mem_univ 5⟩
      refine le_trans (Finset.inf'_le _ hL₀) ?_
      have hne : (U' ∩ Finset.univ).Nonempty :=
        inter_nonempty_of_mem_upperSetsContaining_of_mem_lowerSetsContaining hU' hL₀
      obtain ⟨hneg, _⟩ := hbr (U' ∩ Finset.univ) hne
      rw [idFunctionalLower_def]
      refine csSup_le hneg fun r hr ↦ ?_
      by_contra hgt; push Not at hgt
      obtain ⟨hU'_up, h5_U'⟩ := mem_upperSetsContaining_iff.mp hU'
      have hstep : ∀ a b : Fin 6, a ∈ U' → a ≤ b → b ∈ U' := fun a b ha hab ↦
        (mem_inducedUpperSets_iff.mp hU'_up) ha (show z a ≤ z b by simp [z, hab])
      have hsum_eq :
          ∑ i ∈ U' ∩ Finset.univ, (1 : ℝ) * V r (y i) =
            ∑ i : Fin 6, if i ∈ U' then V r (y i) else 0 := by
        rw [Finset.inter_univ, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        simp only [one_mul]
      have hv0 : -1 / 2 ≤ V r (y 0) := by
        dsimp only [V, quantileIdFun_def, y]; split_ifs <;> norm_num
      have hv1 : V r (y 1) = 1 / 2 := by
        dsimp only [V, quantileIdFun_def, y]; simp [hgt]; norm_num
      have hv2 : V r (y 2) = 1 / 2 := by
        dsimp only [V, quantileIdFun_def, y]; simp [hgt]; norm_num
      have hv3 : V r (y 3) = 1 / 2 := by
        dsimp only [V, quantileIdFun_def, y]
        have : (2 : ℝ) < r := by linarith
        simp [this]; norm_num
      have hv4 : -1 / 2 ≤ V r (y 4) := by
        dsimp only [V, quantileIdFun_def, y]; split_ifs <;> norm_num
      have hv5 : V r (y 5) = 1 / 2 := by
        dsimp only [V, quantileIdFun_def, y]
        have : (6 : ℝ) < r := by linarith
        simp [this]; norm_num
      have hb0 : (if (0 : Fin 6) ∈ U' then -1 / 2 else 0) ≤
          if (0 : Fin 6) ∈ U' then V r (y 0) else 0 := by split_ifs <;> linarith
      have hb4 : (if (4 : Fin 6) ∈ U' then -1 / 2 else 0) ≤
          if (4 : Fin 6) ∈ U' then V r (y 4) else 0 := by split_ifs <;> linarith
      have hb2 : (0 : ℝ) ≤ if (2 : Fin 6) ∈ U' then 1 / 2 else 0 := by split_ifs <;> norm_num
      have hb3 : (0 : ℝ) ≤ if (3 : Fin 6) ∈ U' then 1 / 2 else 0 := by split_ifs <;> norm_num
      rw [Set.mem_ofPred_eq] at hr
      rw [hsum_eq, Fin.sum_univ_six] at hr
      simp only [hv1, hv2, hv3, hv5, h5_U', ↓reduceIte] at hr
      have hc01 : (0 : ℝ) ≤ (if (0 : Fin 6) ∈ U' then (-1 / 2 : ℝ) else 0) +
          if (1 : Fin 6) ∈ U' then 1 / 2 else 0 := by
        by_cases h0 : (0 : Fin 6) ∈ U'
        · have h1 : (1 : Fin 6) ∈ U' := hstep 0 1 h0 (by decide)
          simp [h0, h1]; norm_num
        · by_cases h1 : (1 : Fin 6) ∈ U' <;> simp [h0, h1]
      have hc45 : (0 : ℝ) ≤ (if (4 : Fin 6) ∈ U' then (-1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) := by
        split_ifs <;> norm_num
      linarith
    have hlower0 : 8 ≤ gHat₁ 0 := by
      dsimp only [gHat₁]
      rw [isotoneIdLower_def]
      have hU₀ : Finset.univ ∈ upperSetsContaining z 0 :=
        mem_upperSetsContaining_iff.mpr ⟨univ_mem_inducedUpperSets z, Finset.mem_univ 0⟩
      refine le_trans (Finset.le_inf' (lowerSetsContaining_nonempty z 0) _ fun L' hL' ↦ ?_)
        (Finset.le_sup' (f := fun U₀ ↦ (lowerSetsContaining z 0).inf'
          (lowerSetsContaining_nonempty z 0) fun L' ↦
            idFunctionalLower V (fun _ ↦ 1) y (U₀ ∩ L')) hU₀)
      obtain ⟨hL'_low, h0_L'⟩ := mem_lowerSetsContaining_iff.mp hL'
      have hne : (Finset.univ ∩ L').Nonempty := ⟨0, Finset.mem_inter.mpr ⟨Finset.mem_univ 0, h0_L'⟩⟩
      obtain ⟨_, hpos⟩ := hbr (Finset.univ ∩ L') hne
      have hstep : ∀ k m : Fin 6, k ∈ L' → m ≤ k → m ∈ L' := fun k m hk hmk ↦
        (mem_inducedLowerSets_iff.mp hL'_low) hk (show z m ≤ z k by simp [z, hmk])
      refine le_of_forall_lt fun r hr ↦ ?_
      let x₀ : ℝ := (r + 8) / 2
      have hrx₀ : r < x₀ := by dsimp only [x₀]; linarith
      have hx₀8 : x₀ < 8 := by dsimp only [x₀]; linarith
      have hsum_neg : ∑ i ∈ Finset.univ ∩ L', (1 : ℝ) * V x₀ (y i) < 0 := by
        have hsum_eq :
            ∑ i ∈ Finset.univ ∩ L', (1 : ℝ) * V x₀ (y i) =
              ∑ i : Fin 6, if i ∈ L' then V x₀ (y i) else 0 := by
          rw [Finset.univ_inter, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          simp only [one_mul]
        have hv0 : V x₀ (y 0) = -1 / 2 := by
          dsimp only [V, quantileIdFun_def, y]
          have : ¬ (10 : ℝ) < x₀ := by linarith
          simp [this]; norm_num
        have hv1 : V x₀ (y 1) = -1 / 2 := by
          dsimp only [V, quantileIdFun_def, y]
          have : ¬ (8 : ℝ) < x₀ := by linarith
          simp [this]; norm_num
        have hv2 : V x₀ (y 2) = -1 / 2 := by
          dsimp only [V, quantileIdFun_def, y]
          have : ¬ (8 : ℝ) < x₀ := by linarith
          simp [this]; norm_num
        have hv4 : V x₀ (y 4) = -1 / 2 := by
          dsimp only [V, quantileIdFun_def, y]
          have : ¬ (10 : ℝ) < x₀ := by linarith
          simp [this]; norm_num
        have hv3 : V x₀ (y 3) ≤ 1 / 2 := by
          dsimp only [V, quantileIdFun_def, y]; split_ifs <;> norm_num
        have hv5 : V x₀ (y 5) ≤ 1 / 2 := by
          dsimp only [V, quantileIdFun_def, y]; split_ifs <;> norm_num
        have hb1 : (if (1 : Fin 6) ∈ L' then (-1 / 2 : ℝ) else 0) ≤ 0 := by
          split_ifs <;> norm_num
        have hb3 : (if (3 : Fin 6) ∈ L' then V x₀ (y 3) else 0) ≤
            if (3 : Fin 6) ∈ L' then 1 / 2 else 0 := by split_ifs <;> linarith
        have hb5 : (if (5 : Fin 6) ∈ L' then V x₀ (y 5) else 0) ≤
            if (5 : Fin 6) ∈ L' then 1 / 2 else 0 := by split_ifs <;> linarith
        have hc23 : (if (2 : Fin 6) ∈ L' then (-1 / 2 : ℝ) else 0) +
            (if (3 : Fin 6) ∈ L' then 1 / 2 else 0) ≤ 0 := by
          by_cases h3 : (3 : Fin 6) ∈ L'
          · have h2 : (2 : Fin 6) ∈ L' := hstep 3 2 h3 (by decide)
            simp [h2, h3]; norm_num
          · by_cases h2 : (2 : Fin 6) ∈ L' <;> simp [h2, h3]; norm_num
        have hc45 : (if (4 : Fin 6) ∈ L' then (-1 / 2 : ℝ) else 0) +
            (if (5 : Fin 6) ∈ L' then 1 / 2 else 0) ≤ 0 := by
          by_cases h5 : (5 : Fin 6) ∈ L'
          · have h4 : (4 : Fin 6) ∈ L' := hstep 5 4 h5 (by decide)
            simp [h4, h5]; norm_num
          · by_cases h4 : (4 : Fin 6) ∈ L' <;> simp [h4, h5]; norm_num
        rw [hsum_eq, Fin.sum_univ_six]
        simp only [hv0, hv1, hv2, hv4, h0_L', ↓reduceIte]
        linarith
      exact lt_of_lt_of_le hrx₀
        (le_idFunctionalLower_of_weightedSum_lt_zero hV (fun _ _ ↦ zero_le_one) hpos hsum_neg)
    ext j
    have hj_val : (![8, 8, 8, 8, 8, 8] : Fin 6 → ℝ) j = 8 := by fin_cases j <;> rfl
    have h0j : gHat₁ 0 ≤ gHat₁ j := hg1_cone (show z 0 ≤ z j by simp [z])
    have hj5 : gHat₁ j ≤ gHat₁ 5 := hg1_cone (show z j ≤ z 5 by
      simp only [z]; exact Nat.le_of_lt_succ j.2)
    rw [hj_val]
    linarith
  have hg2_eq : gHat₂ = ![-5, -5, -5, -5, -6, -6] := by
    dsimp only [gHat₂]
    symm
    rw [eq_antitoneLSE_iff_variational (fun _ ↦ zero_lt_one)]
    refine ⟨?_, fun h hh ↦ ?_⟩
    · intro a b hab
      have hab' : a ≤ b := by
        by_contra hlt; push Not at hlt
        exact not_le_of_gt (by simpa [z] using hlt) hab
      fin_cases a <;> fin_cases b <;> simp at hab' ⊢ <;> norm_num
    · rw [hg1_eq]
      have h03 : h 3 ≤ h 0 := hh (show z 0 ≤ z 3 by simp [z])
      have h13 : h 3 ≤ h 1 := hh (show z 1 ≤ z 3 by simp [z])
      have h23 : h 3 ≤ h 2 := hh (show z 2 ≤ z 3 by simp [z])
      have h45 : h 5 ≤ h 4 := hh (show z 4 ≤ z 5 by simp [z])
      simp only [Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
        y, L, quantileLoss_def]
      norm_num
      linarith
  have hg2_cone : gHat₂ ∈ antitoneCone z := antitoneLSE_mem_antitoneCone z _ _
  have hL_neg_x : ∀ x y₀ : ℝ, -x ≤ L x y₀ := by
    intro x y₀; dsimp only [L, quantileLoss_def]; split_ifs <;> linarith
  have hL_sub_2y : ∀ x y₀ : ℝ, x - 2 * y₀ ≤ L x y₀ := by
    intro x y₀; dsimp only [L, quantileLoss_def]; split_ifs <;> linarith
  have hL_neg_y : ∀ x y₀ : ℝ, -y₀ ≤ L x y₀ := by
    intro x y₀; dsimp only [L, quantileLoss_def]; split_ifs <;> linarith
  have hopt_all : ∀ (η : ℝ) {g₁' g₂' : Fin 6 → ℝ},
      g₁' ∈ isotoneCone z → g₂' ∈ antitoneCone z →
      ∑ i : Fin 6, elemBayesScore L η (gHat₁ i) (gHat₂ i) (y i) ≤
        ∑ i : Fin 6, elemBayesScore L η (g₁' i) (g₂' i) (y i) := by
    intro η g₁' g₂' hg₁' hg₂'
    rw [elemBayesScore_sum_eq_tail, elemBayesScore_sum_eq_tail]
    have hLHS_le :
        ∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ η ≤ -gHat₂ i), (L (gHat₁ i) (y i) + η) ≤
          0 ∧
        (η ≤ 5 → ∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ η ≤ -gHat₂ i),
          (L (gHat₁ i) (y i) + η) = -32 + 6 * η) ∧
        (5 < η → η ≤ 6 → ∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ η ≤ -gHat₂ i),
          (L (gHat₁ i) (y i) + η) = -12 + 2 * η) ∧
        (6 < η → ∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ η ≤ -gHat₂ i),
          (L (gHat₁ i) (y i) + η) = 0) := by
      rw [hg1_eq, hg2_eq]
      by_cases h5 : η ≤ 5
      · have hf : (Finset.univ.filter fun i : Fin 6 ↦
            η ≤ -((![-5, -5, -5, -5, -6, -6] : Fin 6 → ℝ) i)) = Finset.univ := by
          ext i; fin_cases i <;> simp <;> linarith
        rw [hf, Fin.sum_univ_six]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, L, quantileLoss_def, y]
        norm_num
        refine ⟨by linarith, fun _ ↦ by ring, fun h _ ↦ absurd h (not_lt.mpr h5),
          fun h ↦ absurd h (not_lt.mpr (by linarith))⟩
      · by_cases h6 : η ≤ 6
        · have hf : (Finset.univ.filter fun i : Fin 6 ↦
              η ≤ -((![-5, -5, -5, -5, -6, -6] : Fin 6 → ℝ) i)) = {4, 5} := by
            ext i; fin_cases i <;> simp <;> linarith
          rw [hf, Finset.sum_pair (by decide)]
          simp only [Fin.isValue, Matrix.cons_val_four, Matrix.cons_val, L, quantileLoss_def, y]
          norm_num
          refine ⟨by linarith, fun h ↦ absurd h h5, fun _ _ ↦ by ring,
            fun h ↦ absurd h (not_lt.mpr h6)⟩
        · have hf : (Finset.univ.filter fun i : Fin 6 ↦
              η ≤ -((![-5, -5, -5, -5, -6, -6] : Fin 6 → ℝ) i)) = ∅ := by
            ext i; fin_cases i <;> simp <;> linarith
          rw [hf, Finset.sum_empty]
          refine ⟨le_rfl, fun h ↦ absurd h h5, fun _ h ↦ absurd h h6, fun _ ↦ rfl⟩
    let U' : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 ↦ η ≤ -g₂' i
    have hRHS_ge : ∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ η ≤ -gHat₂ i),
        (L (gHat₁ i) (y i) + η) ≤ ∑ i ∈ U', (L (g₁' i) (y i) + η) := by
      by_cases hne : U'.Nonempty
      · obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun i : Fin 6 ↦ i.1)
        let m : ℕ := U'.inf' hne (fun i : Fin 6 ↦ i.1)
        have hm_lt : m < 6 := by
          change U'.inf' hne (fun i : Fin 6 ↦ i.1) < 6; rw [hi₀_eq]; exact i₀.2
        have hU'_eq : U' = suffixFinset 6 m := by
          ext k
          simp only [U', Finset.mem_filter, Finset.mem_univ, true_and, mem_suffixFinset_iff]
          refine ⟨fun hk ↦ Finset.inf'_le (f := fun i : Fin 6 ↦ i.1)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩), fun hk ↦ ?_⟩
          have hle : z i₀ ≤ z k := by
            change i₀.1 ≤ k.1
            change U'.inf' hne (fun i : Fin 6 ↦ i.1) ≤ k.1 at hk
            rw [hi₀_eq] at hk
            exact hk
          have hmem := (Finset.mem_filter.mp hi₀_mem).2
          linarith [hg₂' hle]
        rw [hU'_eq]
        have hy0 : y 0 = 10 := rfl
        have hy1 : y 1 = 8 := rfl
        have hy2 : y 2 = 8 := rfl
        have hy3 : y 3 = 2 := rfl
        have hy4 : y 4 = 10 := rfl
        have hy5 : y 5 = 6 := rfl
        have h01 : g₁' 0 ≤ g₁' 3 := hg₁' (show z 0 ≤ z 3 by simp [z])
        have h13 : g₁' 1 ≤ g₁' 3 := hg₁' (show z 1 ≤ z 3 by simp [z])
        have h25 : g₁' 2 ≤ g₁' 5 := hg₁' (show z 2 ≤ z 5 by simp [z])
        have h45 : g₁' 4 ≤ g₁' 5 := hg₁' (show z 4 ≤ z 5 by simp [z])
        rcases m with _ | _ | _ | _ | _ | _ | m
        · have hs0 : suffixFinset 6 0 = Finset.univ := by
            ext i; simp [mem_suffixFinset_iff]
          rw [hs0, Fin.sum_univ_six, hy0, hy1, hy2, hy3, hy4, hy5]
          have b0 : -g₁' 0 ≤ L (g₁' 0) 10 := hy0 ▸ hL_neg_x (g₁' 0) (y 0)
          have b1 : -8 ≤ L (g₁' 1) 8 := hy1 ▸ hL_neg_y (g₁' 1) (y 1)
          have b2 : -8 ≤ L (g₁' 2) 8 := hy2 ▸ hL_neg_y (g₁' 2) (y 2)
          have b3 : g₁' 3 - 2 * 2 ≤ L (g₁' 3) 2 := hy3 ▸ hL_sub_2y (g₁' 3) (y 3)
          have b4 : -g₁' 4 ≤ L (g₁' 4) 10 := hy4 ▸ hL_neg_x (g₁' 4) (y 4)
          have b5 : g₁' 5 - 2 * 6 ≤ L (g₁' 5) 6 := hy5 ▸ hL_sub_2y (g₁' 5) (y 5)
          by_cases h5 : η ≤ 5
          · linarith [hLHS_le.2.1 h5]
          · by_cases h6 : η ≤ 6
            · linarith [hLHS_le.2.2.1 (not_le.mp h5) h6]
            · linarith [hLHS_le.2.2.2 (not_le.mp h6)]
        · have hs1 : suffixFinset 6 1 = {1, 2, 3, 4, 5} := by
            ext i; fin_cases i <;> simp [mem_suffixFinset_iff]
          rw [hs1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_pair (by decide),
            hy1, hy2, hy3, hy4, hy5]
          have b1 : -g₁' 1 ≤ L (g₁' 1) 8 := hy1 ▸ hL_neg_x (g₁' 1) (y 1)
          have b2 : -g₁' 2 ≤ L (g₁' 2) 8 := hy2 ▸ hL_neg_x (g₁' 2) (y 2)
          have b3 : g₁' 3 - 2 * 2 ≤ L (g₁' 3) 2 := hy3 ▸ hL_sub_2y (g₁' 3) (y 3)
          have b4 : -10 ≤ L (g₁' 4) 10 := hy4 ▸ hL_neg_y (g₁' 4) (y 4)
          have b5 : g₁' 5 - 2 * 6 ≤ L (g₁' 5) 6 := hy5 ▸ hL_sub_2y (g₁' 5) (y 5)
          by_cases h5 : η ≤ 5
          · linarith [hLHS_le.2.1 h5]
          · by_cases h6 : η ≤ 6
            · linarith [hLHS_le.2.2.1 (not_le.mp h5) h6]
            · linarith [hLHS_le.2.2.2 (not_le.mp h6)]
        · have hs2 : suffixFinset 6 2 = {2, 3, 4, 5} := by
            ext i; fin_cases i <;> simp [mem_suffixFinset_iff]
          rw [hs2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_pair (by decide), hy2, hy3, hy4, hy5]
          have b2 : -8 ≤ L (g₁' 2) 8 := hy2 ▸ hL_neg_y (g₁' 2) (y 2)
          have b3 : -2 ≤ L (g₁' 3) 2 := hy3 ▸ hL_neg_y (g₁' 3) (y 3)
          have b4 : -g₁' 4 ≤ L (g₁' 4) 10 := hy4 ▸ hL_neg_x (g₁' 4) (y 4)
          have b5 : g₁' 5 - 2 * 6 ≤ L (g₁' 5) 6 := hy5 ▸ hL_sub_2y (g₁' 5) (y 5)
          by_cases h5 : η ≤ 5
          · linarith [hLHS_le.2.1 h5]
          · by_cases h6 : η ≤ 6
            · linarith [hLHS_le.2.2.1 (not_le.mp h5) h6]
            · linarith [hLHS_le.2.2.2 (not_le.mp h6)]
        · have hs3 : suffixFinset 6 3 = {3, 4, 5} := by
            ext i; fin_cases i <;> simp [mem_suffixFinset_iff]
          rw [hs3, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hy3, hy4, hy5]
          have b3 : -2 ≤ L (g₁' 3) 2 := hy3 ▸ hL_neg_y (g₁' 3) (y 3)
          have b4 : -g₁' 4 ≤ L (g₁' 4) 10 := hy4 ▸ hL_neg_x (g₁' 4) (y 4)
          have b5 : g₁' 5 - 2 * 6 ≤ L (g₁' 5) 6 := hy5 ▸ hL_sub_2y (g₁' 5) (y 5)
          by_cases h5 : η ≤ 5
          · linarith [hLHS_le.2.1 h5]
          · by_cases h6 : η ≤ 6
            · linarith [hLHS_le.2.2.1 (not_le.mp h5) h6]
            · linarith [hLHS_le.2.2.2 (not_le.mp h6)]
        · have hs4 : suffixFinset 6 4 = {4, 5} := by
            ext i; fin_cases i <;> simp [mem_suffixFinset_iff]
          rw [hs4, Finset.sum_pair (by decide), hy4, hy5]
          have b4 : -g₁' 4 ≤ L (g₁' 4) 10 := hy4 ▸ hL_neg_x (g₁' 4) (y 4)
          have b5 : g₁' 5 - 2 * 6 ≤ L (g₁' 5) 6 := hy5 ▸ hL_sub_2y (g₁' 5) (y 5)
          by_cases h5 : η ≤ 5
          · linarith [hLHS_le.2.1 h5]
          · by_cases h6 : η ≤ 6
            · linarith [hLHS_le.2.2.1 (not_le.mp h5) h6]
            · linarith [hLHS_le.2.2.2 (not_le.mp h6)]
        · have hs5 : suffixFinset 6 5 = {5} := by
            ext i; fin_cases i <;> simp [mem_suffixFinset_iff]
          rw [hs5, Finset.sum_singleton, hy5]
          have b5 : -6 ≤ L (g₁' 5) 6 := hy5 ▸ hL_neg_y (g₁' 5) (y 5)
          by_cases h5 : η ≤ 5
          · linarith [hLHS_le.2.1 h5]
          · by_cases h6 : η ≤ 6
            · linarith [hLHS_le.2.2.1 (not_le.mp h5) h6]
            · linarith [hLHS_le.2.2.2 (not_le.mp h6)]
        · omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.sum_empty]
        exact hLHS_le.1
    linarith
  have h1st := isElementaryFirstOptimal_isotoneIdLower z hV y hbr
  have hsim : IsSimultaneouslyOptimal z V L gHat₁ gHat₂ y := by
    rw [isSimultaneouslyOptimal_iff]
    exact ⟨hg1_cone, hg2_cone, h1st, fun η {g₁' g₂'} hg₁' hg₂' ↦ hopt_all η hg₁' hg₂'⟩
  have hsimPO : IsSimultaneouslyOptimalPO z V L gHat₁ gHat₂ y := by
    rw [isSimultaneouslyOptimalPO_iff]
    exact ⟨hg1_cone, hg2_cone, isElementaryFirstOptimalPO_isotoneIdLower z hV y hbr,
      fun η {g₁' g₂'} hg₁' hg₂' ↦ hopt_all η hg₁' hg₂'⟩
  have hU_eq : U = suffixFinset 6 4 := by
    dsimp only [U]
    rw [hg2_eq]
    ext i
    fin_cases i <;> simp [mem_suffixFinset_iff] <;> norm_num
  have hne_sub : isotoneIdLower (fun i : U ↦ z i.1) V (fun _ ↦ 1) (fun i : U ↦ y i.1) ≠
      fun i : U ↦ gHat₁ i.1 := by
    intro heq
    have h4U : (4 : Fin 6) ∈ U := by rw [hU_eq, mem_suffixFinset_iff]; decide
    have h5U : (5 : Fin 6) ∈ U := by rw [hU_eq, mem_suffixFinset_iff]; decide
    have h4_eq : isotoneIdLower (fun i : U ↦ z i.1) V (fun _ ↦ 1) (fun i : U ↦ y i.1)
        ⟨4, h4U⟩ = gHat₁ 4 := congrFun heq ⟨4, h4U⟩
    have hg4_val : gHat₁ 4 = 8 := by rw [hg1_eq]; norm_num
    have hle6 : isotoneIdLower (fun i : U ↦ z i.1) V (fun _ ↦ 1) (fun i : U ↦ y i.1)
        ⟨4, h4U⟩ ≤ 6 := by
      rw [isotoneIdLower_def, Finset.sup'_le_iff]
      intro U' hU'
      have hL₀ : Finset.univ ∈ lowerSetsContaining (fun i : U ↦ z i.1) ⟨4, h4U⟩ :=
        mem_lowerSetsContaining_iff.mpr ⟨univ_mem_inducedLowerSets _, Finset.mem_univ _⟩
      refine le_trans (Finset.inf'_le _ hL₀) ?_
      obtain ⟨hU'_up, h4_U'⟩ := mem_upperSetsContaining_iff.mp hU'
      have h5_U' : (⟨5, h5U⟩ : U) ∈ U' :=
        (mem_inducedUpperSets_iff.mp hU'_up) h4_U' (show z 4 ≤ z 5 by simp [z])
      have hU'_univ : U' ∩ Finset.univ = Finset.univ := by
        ext ⟨i, hi⟩
        simp only [Finset.mem_inter, Finset.mem_univ, and_true, iff_true]
        have hi4 : 4 ≤ i.1 := by rw [hU_eq, mem_suffixFinset_iff] at hi; exact hi
        fin_cases i
        · exact absurd hi4 (by decide)
        · exact absurd hi4 (by decide)
        · exact absurd hi4 (by decide)
        · exact absurd hi4 (by decide)
        · exact h4_U'
        · exact h5_U'
      rw [hU'_univ, idFunctionalLower_def]
      have hneg_sub : ∃ a, ∑ i : U, (1 : ℝ) * V a (y i.1) < 0 := by
        refine ⟨-1, Finset.sum_neg (fun i _ ↦ ?_) ⟨⟨4, h4U⟩, Finset.mem_univ _⟩⟩
        dsimp only [V, quantileIdFun_def]
        have : ¬ y i.1 < -1 := by rcases i with ⟨i, _⟩; fin_cases i <;> norm_num [y]
        simp [this]
      refine csSup_le hneg_sub fun r hr ↦ ?_
      by_contra hgt; push Not at hgt
      have huniv_U : (Finset.univ : Finset U) = {⟨4, h4U⟩, ⟨5, h5U⟩} := by
        ext ⟨i, hi⟩
        have hi4 : 4 ≤ i.1 := by rw [hU_eq, mem_suffixFinset_iff] at hi; exact hi
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
          true_iff]
        fin_cases i
        · exact absurd hi4 (by decide)
        · exact absurd hi4 (by decide)
        · exact absurd hi4 (by decide)
        · exact absurd hi4 (by decide)
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hne_pair : (⟨4, h4U⟩ : U) ≠ ⟨5, h5U⟩ := by simp [Subtype.ext_iff]
      rw [Set.mem_ofPred_eq, huniv_U, Finset.sum_pair hne_pair] at hr
      have hv4 : -1 / 2 ≤ V r (y 4) := by
        dsimp only [V, quantileIdFun_def, y]; split_ifs <;> norm_num
      have hv5 : V r (y 5) = 1 / 2 := by
        dsimp only [V, quantileIdFun_def, y]
        have : (6 : ℝ) < r := by linarith
        simp [this]; norm_num
      linarith
    linarith
  exact ⟨hg1_eq, hg2_eq, hsim, hsimPO, hU_eq, hne_sub⟩

/-- **Erratum 4 Counterexample**: Demonstrates that Lemma 2.1 requires left-continuity of `h`
for a pointwise representation via
`mixtureBregmanLoss`: for `V = meanIdFun`, `H₁ = H_L = volume`, and
`h(x) = if x < 0 then 2 - x else 1 / (1 + x)` (which satisfies `0 < h x`, `StrictAnti h`, and
`Tendsto h atTop (nhds 0)`), no locally finite `H₁'`, ray-finite `H₂`, and `y`-only shift `f`
can satisfy `bregmanBayesScore (mixtureIdLoss V H₁) (mixtureIdLoss V H_L) h x₁ x₂ y =
mixtureBregmanLoss V (mixtureIdLoss V H_L) H₁' H₂ x₁ x₂ y + f y` identically, because
`x₂ ↦ H₂.real (Iic (-x₂))` is necessarily left-continuous while `h` jumps at `0`. -/
theorem lem_mixture_leftContinuous_counterexample :
    let V : ℝ → ℝ → ℝ := meanIdFun
    let H₁ : Measure ℝ := volume
    let H_L : Measure ℝ := volume
    let h : ℝ → ℝ := fun x ↦ if x < 0 then 2 - x else 1 / (1 + x)
    IsIdentificationFun V ∧
    IsLocallyFiniteMeasure H₁ ∧
    IsLocallyFiniteMeasure H_L ∧
    (∀ a b : ℝ, a < b → 0 < H_L (Ioo a b)) ∧
    (∀ x : ℝ, 0 < h x) ∧
    StrictAnti h ∧
    Tendsto h atTop (nhds 0) ∧
    (¬ ∃ (H₁' H₂ : Measure ℝ), IsLocallyFiniteMeasure H₁' ∧ (∀ r : ℝ, H₂ (Iic r) < ⊤) ∧
      ∀ x₁ x₂ y : ℝ,
        bregmanBayesScore (mixtureIdLoss V H₁) (mixtureIdLoss V H_L) h x₁ x₂ y =
          mixtureBregmanLoss V (mixtureIdLoss V H_L) H₁' H₂ x₁ x₂ y) ∧
    (¬ ∃ (H₁' H₂ : Measure ℝ) (f : ℝ → ℝ),
      IsLocallyFiniteMeasure H₁' ∧ (∀ r : ℝ, H₂ (Iic r) < ⊤) ∧
      ∀ x₁ x₂ y : ℝ,
        bregmanBayesScore (mixtureIdLoss V H₁) (mixtureIdLoss V H_L) h x₁ x₂ y =
          mixtureBregmanLoss V (mixtureIdLoss V H_L) H₁' H₂ x₁ x₂ y + f y) := by
  intro V H₁ H_L h
  have hV : IsIdentificationFun V := IsIdentificationFun.of_linear
  have hH₁ : IsLocallyFiniteMeasure H₁ := inferInstance
  have hH_L : IsLocallyFiniteMeasure H_L := inferInstance
  have hH_L_open : ∀ a b : ℝ, a < b → 0 < H_L (Ioo a b) := fun a b hab ↦ by
    dsimp only [H_L]; rw [Real.volume_Ioo]; simp [sub_pos.mpr hab]
  have hh_pos : ∀ x : ℝ, 0 < h x := by
    intro x; dsimp only [h]
    split_ifs with hx
    · linarith
    · have : 0 < 1 + x := by linarith
      positivity
  have hh_anti : StrictAnti h := by
    intro a b hab
    dsimp only [h]
    by_cases ha : a < 0 <;> by_cases hb : b < 0
    · simp only [ha, hb, ↓reduceIte]; linarith
    · have h1 : 1 / (1 + b) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      simp only [ha, hb, ↓reduceIte]; linarith
    · exact absurd (lt_trans hab hb) ha
    · simp only [ha, hb, ↓reduceIte]
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hh_top : Tendsto h atTop (nhds 0) := by
    have hev : h =ᶠ[atTop] fun x : ℝ ↦ 1 / (x + 1) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      dsimp only [h]; simp only [not_lt.mpr hx, ↓reduceIte]; ring
    exact (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)).congr' hev.symm
  have hno_shift : ¬ ∃ (H₁' H₂ : Measure ℝ) (f : ℝ → ℝ),
      IsLocallyFiniteMeasure H₁' ∧ (∀ r : ℝ, H₂ (Iic r) < ⊤) ∧
      ∀ x₁ x₂ y : ℝ,
        bregmanBayesScore (mixtureIdLoss V H₁) (mixtureIdLoss V H_L) h x₁ x₂ y =
          mixtureBregmanLoss V (mixtureIdLoss V H_L) H₁' H₂ x₁ x₂ y + f y := by
    rintro ⟨H₁', H₂, f, _, hH₂, heq⟩
    let L : ℝ → ℝ → ℝ := mixtureIdLoss V H_L
    have hd_pos : 0 < L 1 0 - L 0 0 := by
      dsimp only [L]
      rw [mixtureIdLoss_sub_mixtureIdLoss hV.monotone H_L 1 0 0]
      let g : ℝ → ℝ := fun η ↦
        ((if η ≤ 1 then (1 : ℝ) else 0) - (if η ≤ 0 then (1 : ℝ) else 0)) * V η 0
      let lo : ℝ → ℝ := (Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))
      have hlo_int : Integrable lo volume :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      have hg_int : Integrable g volume :=
        ((integrable_elemIdScore hV.monotone volume 1 0).sub
          (integrable_elemIdScore hV.monotone volume 0 0)).congr
          (ae_of_all _ fun η ↦ elemIdScore_sub_elemIdScore V η 1 0 0)
      have hV_eq : ∀ a b : ℝ, V a b = a - b := fun _ _ ↦ rfl
      have hlo_le : lo ≤ g := by
        intro η; dsimp only [lo, g]
        by_cases hη : η ∈ Icc (1 / 2 : ℝ) 1
        · rw [indicator_of_mem hη, hV_eq]
          have h1 : η ≤ 1 := hη.2
          have h0 : ¬ η ≤ 0 := by linarith [hη.1]
          simp only [h1, h0, ↓reduceIte, sub_zero, one_mul]
          exact hη.1
        · rw [indicator_of_notMem hη]
          split_ifs with h1 h0
          · simp only [sub_self, zero_mul, le_refl]
          · rw [hV_eq]; linarith
          · linarith
          · simp only [sub_self, zero_mul, le_refl]
      have hint_lo : ∫ η, lo η ∂volume = 1 / 4 := by
        dsimp only [lo]
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc_of_le (by norm_num)]
        norm_num
      have hle : 1 / 4 ≤ ∫ η, g η ∂volume := hint_lo ▸ integral_mono hlo_int hg_int hlo_le
      dsimp only [H_L] at *
      linarith
    let d : ℝ := L 1 0 - L 0 0
    let C : ℝ := mixtureIdLoss V H₁' 1 0 - mixtureIdLoss V H₁' 0 0
    have hid : ∀ x₂ : ℝ, d * (1 + h x₂) = C + d * H₂.real (Iic (-x₂)) := by
      intro x₂
      have h1 := heq 1 x₂ 0
      have h0 := heq 0 x₂ 0
      rw [mixtureBregmanLoss_eq_bregmanBayesScore V L H₁' H₂ hH₂, bregmanBayesScore_apply,
        bregmanBayesScore_apply] at h1
      rw [mixtureBregmanLoss_eq_bregmanBayesScore V L H₁' H₂ hH₂, bregmanBayesScore_apply,
        bregmanBayesScore_apply] at h0
      have hL1 : mixtureIdLoss V H₁ 1 0 = L 1 0 := rfl
      have hL0 : mixtureIdLoss V H₁ 0 0 = L 0 0 := rfl
      rw [hL1] at h1; rw [hL0] at h0
      dsimp only [d, C]
      linarith
    have hlim_lhs : Tendsto (fun k : ℕ ↦ d * (1 + h (-(1 / ((k : ℝ) + 1)))))
        atTop (nhds (3 * d)) := by
      have hseq : (fun k : ℕ ↦ d * (1 + h (-(1 / ((k : ℝ) + 1))))) =
          fun k : ℕ ↦ d * (3 + 1 / ((k : ℝ) + 1)) := by
        ext k
        have hneg : -(1 / ((k : ℝ) + 1)) < 0 := neg_neg_of_pos (by positivity)
        simp only [h, hneg, ↓reduceIte]; ring
      rw [hseq]
      have h1 : Tendsto (fun k : ℕ ↦ d * (3 + 1 / ((k : ℝ) + 1)))
          atTop (nhds (d * (3 + 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
      simpa only [add_zero, mul_comm] using h1
    let s : ℕ → Set ℝ := fun k ↦ Iic (1 / ((k : ℝ) + 1))
    have hs_meas : ∀ k, NullMeasurableSet (s k) H₂ := fun _ ↦ nullMeasurableSet_Iic
    have hs_anti : Antitone s := fun a b hab ↦ Iic_subset_Iic.mpr
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1))
    have hs_inter : (⋂ k : ℕ, s k) = Iic (0 : ℝ) := by
      ext r; simp only [mem_iInter, mem_Iic, s]
      refine ⟨fun hr ↦ ?_, fun hr k ↦ hr.trans (by positivity)⟩
      by_contra hgt; push Not at hgt
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hgt
      linarith [hr N]
    have hH₂_tend := tendsto_measure_iInter_atTop hs_meas hs_anti ⟨0, (hH₂ _).ne⟩
    rw [hs_inter] at hH₂_tend
    have hH₂_real : Tendsto (fun k : ℕ ↦ H₂.real (Iic (1 / ((k : ℝ) + 1)))) atTop
        (nhds (H₂.real (Iic 0))) :=
      ((ENNReal.continuousAt_toReal (hH₂ 0).ne).tendsto).comp hH₂_tend
    have hlim_rhs : Tendsto (fun k : ℕ ↦ C + d * H₂.real (Iic (-(-(1 / ((k : ℝ) + 1))))))
        atTop (nhds (C + d * H₂.real (Iic 0))) := by
      simpa only [neg_neg] using tendsto_const_nhds.add (tendsto_const_nhds.mul hH₂_real)
    have heq_seq : (fun k : ℕ ↦ d * (1 + h (-(1 / ((k : ℝ) + 1))))) =
        fun k : ℕ ↦ C + d * H₂.real (Iic (-(-(1 / ((k : ℝ) + 1))))) := funext fun k ↦ hid _
    have h3d : 3 * d = C + d * H₂.real (Iic 0) :=
      tendsto_nhds_unique hlim_lhs (heq_seq ▸ hlim_rhs)
    have h2d : 2 * d = C + d * H₂.real (Iic 0) := by
      have hid0 := hid 0
      have hh0 : h 0 = 1 := by simp [h]
      rw [hh0, neg_zero] at hid0
      linarith
    linarith
  have hno_lit : ¬ ∃ (H₁' H₂ : Measure ℝ),
      IsLocallyFiniteMeasure H₁' ∧ (∀ r : ℝ, H₂ (Iic r) < ⊤) ∧
      ∀ x₁ x₂ y : ℝ,
        bregmanBayesScore (mixtureIdLoss V H₁) (mixtureIdLoss V H_L) h x₁ x₂ y =
          mixtureBregmanLoss V (mixtureIdLoss V H_L) H₁' H₂ x₁ x₂ y := by
    rintro ⟨H₁', H₂, hH₁', hH₂', heq⟩
    exact hno_shift ⟨H₁', H₂, fun _ ↦ 0, hH₁', hH₂', fun x₁ x₂ y ↦ by simpa using heq x₁ x₂ y⟩
  exact ⟨hV, hH₁, hH_L, hH_L_open, hh_pos, hh_anti, hh_top, hno_lit, hno_shift⟩

end Papers.arxiv_2106_15369
