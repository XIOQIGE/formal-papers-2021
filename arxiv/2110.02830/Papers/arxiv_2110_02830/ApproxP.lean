module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sugyani Mahapatra, Manikandan Narayanan, N
   S Narayanaswamy, "Parameterized Algorithms for the Steiner Arborescence Problem on a
   Hypercube", arXiv:2110.02830, https://arxiv.org/abs/2110.02830. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02830.ApproxPHitting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Steiner-Node-Parameterized Approximation Algorithm (`thm:p:approx`)

This module proves Theorem `thm:p:approx` (`main.tex:256-263`) and its Case-1 boundary analysis,
combining the candidate builders from `ApproxPHitting` with polynomial-time computability proofs:

1. **`thm_p_approx_zero_steiner_counterexample`**: when `optSteinerNodes m R = 0` or
   `maxLevel R ≤ 1`, the literal factor `min (ℓ - 1) (p_opt / 2) * min ℓ (ln |R| + 2)` evaluates
   to `0` while `optCost m R > 0`, so no Steiner arborescence satisfies the unguarded bound at
   those degenerate boundaries.
2. **`thm_p_approx`**: for every terminal set `R` with `0^m ∈ R`, `1 ≤ optSteinerNodes m R`, and
   `2 ≤ maxLevel R`, our deterministic polynomial-time algorithm `pApproxVerts` produces a valid
   `SteinerArborescence m (zeroVertex m) R` of cost at most
   `min (ℓ - 1) (p_opt / 2) * min ℓ (Real.log |R| + 2) * optCost m R`.
3. **`thm_p_approx_all`**: unconditionally for every `0^m ∈ R`, the same polynomial-time algorithm
   achieves cost at most
   `max 1 (min (ℓ - 1) (p_opt / 2) * min ℓ (Real.log |R| + 2)) * optCost m R`.

## Main results

* `thm_p_approx_zero_steiner_counterexample`: Case-1 boundary witnesses for `p_opt = 0` and
  `ℓ = 1`.
* `pApproxVerts_spec`: master correctness and cost bound of `pApproxVerts`.
* `computableInPolyTime_pApproxVerts`: `pApproxVerts` is computable in polynomial time.
* `thm_p_approx`: exact literal approximation bound for `1 ≤ optSteinerNodes m R` and
  `2 ≤ maxLevel R`.
* `thm_p_approx_all`: unconditional `max 1 (...)` approximation bound for all `0^m ∈ R`.
-/

public section

namespace Papers.arxiv_2110_02830

open Turing Turing.MultiTapeTM

/-! ### Full `pApproxVerts` Correctness, Case-1 Counterexample, and `thm:p:approx` -/

/-! ### Master Specification and Boundary Counterexample -/

/-- **Case-1 Boundary Counterexample for `thm:p:approx` (`main.tex:256-259`)**:
When `optSteinerNodes m R = 0` (witnessed by `R₁ = {00, 10, 11}` with `ℓ = 2, optCost = 2`) or
`maxLevel R = 1` (witnessed by `R₂ = {00, 10, 01}` with `ℓ = 1, p_opt = 0, optCost = 2`), the
unguarded factor `min (ℓ - 1) (p_opt / 2) * min ℓ (Real.log |R| + 2)` evaluates to `0`, whereas
`optCost > 0`, so no Steiner arborescence can satisfy the unguarded ratio at these boundaries. -/
theorem thm_p_approx_zero_steiner_counterexample :
    ∃ (R₁ R₂ : Finset (QVertex 2)),
      zeroVertex 2 ∈ R₁ ∧ maxLevel R₁ = 2 ∧ optSteinerNodes 2 R₁ = 0 ∧ 0 < optCost 2 R₁ ∧
      min ((maxLevel R₁ : ℝ) - 1) ((optSteinerNodes 2 R₁ : ℝ) / 2) *
        min (maxLevel R₁ : ℝ) (Real.log (R₁.card : ℝ) + 2) * (optCost 2 R₁ : ℝ) = 0 ∧
      zeroVertex 2 ∈ R₂ ∧ maxLevel R₂ = 1 ∧ optSteinerNodes 2 R₂ = 0 ∧ 0 < optCost 2 R₂ ∧
      min ((maxLevel R₂ : ℝ) - 1) ((optSteinerNodes 2 R₂ : ℝ) / 2) *
        min (maxLevel R₂ : ℝ) (Real.log (R₂.card : ℝ) + 2) * (optCost 2 R₂ : ℝ) = 0 := by
  let v00 : QVertex 2 := fun _ ↦ false
  let v10 : QVertex 2 := fun i ↦ decide (i.val = 0)
  let v01 : QVertex 2 := fun i ↦ decide (i.val = 1)
  let v11 : QVertex 2 := fun _ ↦ true
  let R₁ : Finset (QVertex 2) := {v00, v10, v11}
  let R₂ : Finset (QVertex 2) := {v00, v10, v01}
  have h0_R₁ : zeroVertex 2 ∈ R₁ := by
    have : zeroVertex 2 = v00 := funext fun _ ↦ rfl
    rw [this]; simp [R₁]
  have h0_R₂ : zeroVertex 2 ∈ R₂ := by
    have : zeroVertex 2 = v00 := funext fun _ ↦ rfl
    rw [this]; simp [R₂]
  have hcard1 : R₁.card = 3 := by decide
  have hcard2 : R₂.card = 3 := by decide
  have hmax1 : maxLevel R₁ = 2 := by
    have hle : maxLevel R₁ ≤ 2 := Finset.sup_le fun t _ ↦ level_le_dim t
    have hge : 2 ≤ maxLevel R₁ := by
      have h11 : v11 ∈ R₁ := by simp [R₁]
      have hl : level v11 = 2 := by decide
      calc 2 = level v11 := hl.symm
        _ ≤ maxLevel R₁ := level_le_maxLevel h11
    omega
  have hmax2 : maxLevel R₂ = 1 := by
    have hle : maxLevel R₂ ≤ 1 := by
      refine Finset.sup_le fun t ht ↦ ?_
      simp only [R₂, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> decide
    have hge : 1 ≤ maxLevel R₂ := by
      have h10 : v10 ∈ R₂ := by simp [R₂]
      have hl : level v10 = 1 := by decide
      rw [← hl]; exact level_le_maxLevel h10
    omega
  have hopt1 : optCost 2 R₁ = 2 := by
    have hge : 2 ≤ optCost 2 R₁ := by
      obtain ⟨T, hT⟩ := exists_opt_arborescence 2 R₁
      rw [← hT, T.cost_eq_verts_card_sub_one]
      have := Finset.card_le_card T.terminals_subset
      omega
    have hle : optCost 2 R₁ ≤ 2 := by
      rw [optCost_le_iff_exists_closed_verts]
      refine ⟨R₁, h0_R₁, Finset.Subset.refl _, by omega, fun v hv hne ↦ ?_⟩
      simp only [R₁, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact absurd (funext fun _ ↦ rfl) hne
      · exact ⟨v00, by simp [R₁], by decide⟩
      · exact ⟨v10, by simp [R₁], by decide⟩
    omega
  have hopt2 : optCost 2 R₂ = 2 := by
    have hge : 2 ≤ optCost 2 R₂ := by
      obtain ⟨T, hT⟩ := exists_opt_arborescence 2 R₂
      rw [← hT, T.cost_eq_verts_card_sub_one]
      have := Finset.card_le_card T.terminals_subset
      omega
    have hle : optCost 2 R₂ ≤ 2 := by
      rw [optCost_le_iff_exists_closed_verts]
      refine ⟨R₂, h0_R₂, Finset.Subset.refl _, by omega, fun v hv hne ↦ ?_⟩
      simp only [R₂, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact absurd (funext fun _ ↦ rfl) hne
      · exact ⟨v00, by simp [R₂], by decide⟩
      · exact ⟨v00, by simp [R₂], by decide⟩
    omega
  have hp1 : optSteinerNodes 2 R₁ = 0 := by rw [optSteinerNodes_eq_sub 2 R₁, hopt1, hcard1]
  have hp2 : optSteinerNodes 2 R₂ = 0 := by rw [optSteinerNodes_eq_sub 2 R₂, hopt2, hcard2]
  refine ⟨R₁, R₂, h0_R₁, hmax1, hp1, by omega, ?_, h0_R₂, hmax2, hp2, by omega, ?_⟩
  · rw [hmax1, hp1]; norm_num
  · rw [hmax2, hp2]; norm_num

/-- Master specification of `pApproxVerts`: for every well-formed instance `x` with
`0^m ∈ toTerminalFinset x`, `pApproxVerts x` induces a valid Steiner arborescence achieving:
1. the exact literal ratio `min (ℓ - 1) (p_opt / 2) * min ℓ (Real.log |R| + 2)` whenever
   `1 ≤ optSteinerNodes m R` and `2 ≤ maxLevel R`; and
2. the unconditional ratio `max 1 (min (ℓ - 1) (p_opt / 2) * min ℓ (Real.log |R| + 2))` for all
   `0^m ∈ R`. -/
theorem pApproxVerts_spec {x : MSAInstance}
    (hwf : ∀ t ∈ x.terminals, t.length = x.dim)
    (h0 : zeroVertex x.dim ∈ toTerminalFinset x) :
    let m := x.dim
    let R := toTerminalFinset x
    let V : Finset (QVertex m) := ((pApproxVerts x).map (toQVertex m)).toFinset
    let ratio : ℝ :=
      min ((maxLevel R : ℝ) - 1) ((optSteinerNodes m R : ℝ) / 2) *
        min (maxLevel R : ℝ) (Real.log (R.card : ℝ) + 2)
    zeroVertex m ∈ V ∧
    R ⊆ V ∧
    (∀ v ∈ V, v ≠ zeroVertex m → ∃ u ∈ V, (directedHypercube m).Adj u v) ∧
    (1 ≤ optSteinerNodes m R → 2 ≤ maxLevel R →
      ((V.card - 1 : ℕ) : ℝ) ≤ ratio * (optCost m R : ℝ)) ∧
    ((V.card - 1 : ℕ) : ℝ) ≤ max 1 ratio * (optCost m R : ℝ) ∧
    ∃ T : SteinerArborescence m (zeroVertex m) R,
      (1 ≤ optSteinerNodes m R → 2 ≤ maxLevel R → (T.cost : ℝ) ≤ ratio * (optCost m R : ℝ)) ∧
      (T.cost : ℝ) ≤ max 1 ratio * (optCost m R : ℝ) := by
  set m := x.dim
  set R := toTerminalFinset x
  set ts := x.terminals.eraseDupsBy fun a b ↦ decide (a = b)
  have hts_wf : ∀ t ∈ ts, t.length = m := fun t ht ↦ hwf t (List.mem_eraseDupsBy_eq.mp ht)
  have hts_nd : ts.Nodup := List.nodup_eraseDupsBy_eq x.terminals
  have hR_eq : subFinset m ts = R := by
    ext v
    simp only [mem_subFinset_iff, m, R, mem_toTerminalFinset_iff, ts, List.mem_eraseDupsBy_eq]
  have h0_ts : zeroVertex m ∈ subFinset m ts := hR_eq.symm ▸ h0
  set c0 := pApproxExactP0 m ts
  set c1 := pApproxExactP1 m ts
  set c2 := pApproxNearAnc m ts
  set c3 := pApproxHittingSet m ts
  have hc0_wf : ∀ v ∈ c0, v.length = m := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact length_zeroBitList m
    · exact hts_wf v hv'
  obtain ⟨hc1_wf, hc1_0, hc1_R_ts⟩ := pApproxExactP1_mem_props hts_wf
  have hc1_R : R ⊆ (c1.map (toQVertex m)).toFinset := hR_eq ▸ hc1_R_ts
  have hc0_0 : zeroVertex m ∈ (c0.map (toQVertex m)).toFinset := by
    rw [← toQVertex_zeroBitList m]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self)
  have hc0_R : R ⊆ (c0.map (toQVertex m)).toFinset := by
    intro v hv; rw [← hR_eq] at hv
    obtain ⟨t, ht, rfl⟩ := mem_subFinset_iff.mp hv
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_cons_of_mem _ ht))
  obtain ⟨hc2_wf, hc2_0, hc2_R, hc2_cl, hc2_bnd, hc2_r2⟩ := pApproxNearAnc_spec hts_wf hts_nd h0_ts
  obtain ⟨hc3_wf, hc3_0, hc3_R, hc3_cl, hc3_bnd⟩ := pApproxHittingSet_spec hts_wf hts_nd h0_ts
  rw [hR_eq] at hc2_R hc2_bnd hc2_r2 hc3_R hc3_bnd
  set s32 := pickBetterVerts m c3 c2
  obtain ⟨hs32_wf, hs32_0, hs32_R, hs32_cl, hs32_le2, hs32_le3⟩ :=
    pickBetterVerts_spec hc3_wf hc2_wf hc3_0 hc2_0 hc3_R hc2_R hc2_cl
  set s132 := pickBetterVerts m c1 s32
  obtain ⟨hs132_wf, hs132_0, hs132_R, hs132_cl, hs132_le32, hs132_le1⟩ :=
    pickBetterVerts_spec hc1_wf hs32_wf hc1_0 hs32_0 hc1_R hs32_R hs32_cl
  obtain ⟨hV_wf, hV_0, hV_R, hV_cl, hV_le132, hV_le0⟩ :=
    pickBetterVerts_spec hc0_wf hs132_wf hc0_0 hs132_0 hc0_R hs132_R hs132_cl
  set V := ((pApproxVerts x).map (toQVertex m)).toFinset
  have hV_le2 : V.card ≤ (c2.map (toQVertex m)).toFinset.card :=
    hV_le132.trans (hs132_le32.trans hs32_le2)
  have hV_le3 : V.card ≤ (c3.map (toQVertex m)).toFinset.card :=
    hV_le132.trans (hs132_le32.trans (hs32_le3 hc3_cl))
  have hV_le1 : isClosedVertsList m c1 = true → V.card ≤ (c1.map (toQVertex m)).toFinset.card :=
    fun h ↦ hV_le132.trans (hs132_le1 h)
  have hV_par : ∀ v ∈ V, v ≠ zeroVertex m → ∃ u ∈ V, (directedHypercube m).Adj u v :=
    (isClosedVertsList_eq_true_iff hV_wf).mp hV_cl
  set p := optSteinerNodes m R
  set ℓ := maxLevel R
  set r := R.card
  set OPT := optCost m R
  set ratio : ℝ := min ((ℓ : ℝ) - 1) ((p : ℝ) / 2) * min (ℓ : ℝ) (Real.log (r : ℝ) + 2)
  have hOPT_eq : OPT = (r - 1) + p := by
    have hp := optSteinerNodes_eq_sub m R
    have hge : r - 1 ≤ OPT := by
      dsimp only [OPT, r]
      obtain ⟨T, hT⟩ := exists_opt_arborescence m R
      rw [← hT, T.cost_eq_verts_card_sub_one]
      exact Nat.sub_le_sub_right (Finset.card_le_card T.terminals_subset) 1
    omega
  have hlit : 1 ≤ p → 2 ≤ ℓ → ((V.card - 1 : ℕ) : ℝ) ≤ ratio * (OPT : ℝ) := by
    intro hp_ge1 hℓ_ge2
    have hr_ge2 : 2 ≤ r := by
      obtain ⟨t, htR, ht_lev⟩ := exists_mem_level_eq_maxLevel ⟨zeroVertex m, h0⟩
      have ht_ne0 : t ≠ zeroVertex m := fun h ↦ by rw [h, level_zero] at ht_lev; omega
      have hpair : ({zeroVertex m, t} : Finset (QVertex m)) ⊆ R := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      calc 2 = ({zeroVertex m, t} : Finset (QVertex m)).card := (Finset.card_pair ht_ne0.symm).symm
        _ ≤ R.card := Finset.card_le_card hpair
    have hlog_ge0 : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
    have hB_ge2 : (2 : ℝ) ≤ min (ℓ : ℝ) (Real.log (r : ℝ) + 2) :=
      le_min (by exact_mod_cast hℓ_ge2) (by linarith)
    have hℓR_ge2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge2
    have hpR_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge1
    have hA_ge_half : (1 / 2 : ℝ) ≤ min ((ℓ : ℝ) - 1) ((p : ℝ) / 2) :=
      le_min (by linarith) (by linarith)
    have hratio_ge1 : 1 ≤ ratio := by
      have : (1 / 2 : ℝ) * 2 ≤ ratio :=
        mul_le_mul hA_ge_half hB_ge2 (by positivity) (by positivity)
      linarith
    by_cases hr2 : r = 2
    · have hV_opt : V.card - 1 ≤ OPT := (Nat.sub_le_sub_right hV_le2 1).trans (hc2_r2 hr2)
      have hV_optR : ((V.card - 1 : ℕ) : ℝ) ≤ (OPT : ℝ) := by exact_mod_cast hV_opt
      calc ((V.card - 1 : ℕ) : ℝ) ≤ 1 * (OPT : ℝ) := by linarith
        _ ≤ ratio * (OPT : ℝ) := mul_le_mul_of_nonneg_right hratio_ge1 (by positivity)
    · by_cases hp1 : p = 1
      · obtain ⟨hc1_cl, hc1_opt⟩ := pApproxExactP1_spec hts_wf h0_ts (by rwa [hR_eq])
        rw [hR_eq] at hc1_opt
        have hV_opt : V.card - 1 ≤ OPT := (Nat.sub_le_sub_right (hV_le1 hc1_cl) 1).trans hc1_opt
        have hV_optR : ((V.card - 1 : ℕ) : ℝ) ≤ (OPT : ℝ) := by exact_mod_cast hV_opt
        calc ((V.card - 1 : ℕ) : ℝ) ≤ 1 * (OPT : ℝ) := by linarith
          _ ≤ ratio * (OPT : ℝ) := mul_le_mul_of_nonneg_right hratio_ge1 (by positivity)
      · have hr_ge3 : 3 ≤ r := by omega
        have hp_ge2 : 2 ≤ p := by omega
        have hOPT_R : (OPT : ℝ) = ((r - 1 : ℕ) : ℝ) + (p : ℝ) := by exact_mod_cast hOPT_eq
        have hℓ1_R : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
        have hr1_nn : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
        by_cases hℓ2 : ℓ = 2
        · have hratio_eq2 : ratio = 2 := by
            have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
            have hA : min ((ℓ : ℝ) - 1) ((p : ℝ) / 2) = 1 := by rw [hℓ2]; norm_num; linarith
            have hB : min (ℓ : ℝ) (Real.log (r : ℝ) + 2) = 2 := by rw [hℓ2]; norm_num; linarith
            dsimp only [ratio]; rw [hA, hB]; norm_num
          have hV3 : ((V.card - 1 : ℕ) : ℝ) ≤ ((c3.map (toQVertex m)).toFinset.card - 1 : ℕ) := by
            exact_mod_cast Nat.sub_le_sub_right hV_le3 1
          have hc3' : ((V.card - 1 : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) + 2 * (p : ℝ) := by
            have h1 := hV3.trans hc3_bnd
            rw [hℓ1_R, hℓ2] at h1
            have h2 : min (2 : ℝ) (Real.log (r : ℝ) + 1) ≤ 2 := min_le_left _ _
            have h1' : ((V.card - 1 : ℕ) : ℝ) ≤
                ((r - 1 : ℕ) : ℝ) + min (2 : ℝ) (Real.log (r : ℝ) + 1) * (p : ℝ) := by
              have : ((2 : ℕ) : ℝ) = 2 := by norm_num
              rw [this] at h1; linarith
            nlinarith
          rw [hratio_eq2, hOPT_R]
          linarith
        · have hℓ_ge3 : 3 ≤ ℓ := by omega
          have hℓR_ge3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge3
          have hlog3 : 1 < Real.log (r : ℝ) := by
            have hexp1 : Real.exp 1 < (r : ℝ) := by
              have hlt := Real.exp_one_lt_d9
              have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge3
              linarith
            have hlog := Real.log_lt_log (Real.exp_pos 1) hexp1
            rwa [Real.log_exp] at hlog
          have hB_ge3 : (3 : ℝ) ≤ min (ℓ : ℝ) (Real.log (r : ℝ) + 2) :=
            le_min hℓR_ge3 (by linarith)
          by_cases hA_case : ((ℓ : ℝ) - 1) ≤ (p : ℝ) / 2
          · have hA_eq : min ((ℓ : ℝ) - 1) ((p : ℝ) / 2) = (ℓ : ℝ) - 1 := min_eq_left hA_case
            have hV3 : ((V.card - 1 : ℕ) : ℝ) ≤ ((c3.map (toQVertex m)).toFinset.card - 1 : ℕ) := by
              exact_mod_cast Nat.sub_le_sub_right hV_le3 1
            have hmin_mono : min (ℓ : ℝ) (Real.log (r : ℝ) + 1) ≤
                min (ℓ : ℝ) (Real.log (r : ℝ) + 2) :=
              min_le_min_left (ℓ : ℝ) (by linarith)
            have h1 := hV3.trans hc3_bnd
            rw [hℓ1_R] at h1
            have h1' : ((V.card - 1 : ℕ) : ℝ) ≤
                ((r - 1 : ℕ) : ℝ) + ((ℓ : ℝ) - 1) * min (ℓ : ℝ) (Real.log (r : ℝ) + 2) * (p : ℝ) :=
              h1.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmin_mono (by linarith)) hp_nn))
            have hprod_ge1 : (1 : ℝ) ≤ ((ℓ : ℝ) - 1) * min (ℓ : ℝ) (Real.log (r : ℝ) + 2) := by
              nlinarith
            have hr1_le : ((r - 1 : ℕ) : ℝ) ≤
                ((ℓ : ℝ) - 1) * min (ℓ : ℝ) (Real.log (r : ℝ) + 2) * ((r - 1 : ℕ) : ℝ) := by
              nlinarith
            dsimp only [ratio]; rw [hA_eq, hOPT_R]
            linarith
          · have hA_eq : min ((ℓ : ℝ) - 1) ((p : ℝ) / 2) = (p : ℝ) / 2 :=
              min_eq_right (le_of_not_ge hA_case)
            have hV2 : ((V.card - 1 : ℕ) : ℝ) ≤ ((p : ℝ) + 1) * ((r - 1 : ℕ) : ℝ) := by
              have hnat : V.card - 1 ≤ (p + 1) * (r - 1) :=
                (Nat.sub_le_sub_right hV_le2 1).trans hc2_bnd
              exact_mod_cast hnat
            have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
            have hcoeff : (p : ℝ) + 1 ≤ (p : ℝ) / 2 * min (ℓ : ℝ) (Real.log (r : ℝ) + 2) := by
              nlinarith
            have hr_term : ((p : ℝ) + 1) * ((r - 1 : ℕ) : ℝ) ≤
                (p : ℝ) / 2 * min (ℓ : ℝ) (Real.log (r : ℝ) + 2) * ((r - 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hcoeff hr1_nn
            have hp_term : 0 ≤ (p : ℝ) / 2 * min (ℓ : ℝ) (Real.log (r : ℝ) + 2) * (p : ℝ) := by
              nlinarith
            dsimp only [ratio]; rw [hA_eq, hOPT_R]
            linarith
  have hall : ((V.card - 1 : ℕ) : ℝ) ≤ max 1 ratio * (OPT : ℝ) := by
    by_cases hp0 : p = 0
    · obtain ⟨hc0_cl, hc0_opt⟩ := pApproxExactP0_spec hts_wf h0_ts (by rwa [hR_eq])
      rw [hR_eq] at hc0_opt
      have hV_opt : ((V.card - 1 : ℕ) : ℝ) ≤ (OPT : ℝ) := by
        exact_mod_cast (Nat.sub_le_sub_right (hV_le0 hc0_cl) 1).trans hc0_opt
      calc ((V.card - 1 : ℕ) : ℝ) ≤ 1 * (OPT : ℝ) := by linarith
        _ ≤ max 1 ratio * (OPT : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left 1 ratio) (by positivity)
    · have hp_ge1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
      have hℓ_ge2 : 2 ≤ ℓ := by
        by_contra hlt2
        have hle1 : maxLevel R ≤ 1 := by omega
        have hR_closed : ∀ v ∈ R, v ≠ zeroVertex m → ∃ u ∈ R, (directedHypercube m).Adj u v := by
          intro v hv hne0
          have hv_lev : level v = 1 := by
            have h1 := level_le_maxLevel hv
            have h2 : 0 < level v := by
              by_contra h0l; exact hne0 (level_eq_zero_iff.mp (by omega))
            omega
          have hd1 : hammingDist (zeroVertex m) v = 1 := by
            rw [← level_eq_hammingDist_zero, hv_lev]
          exact ⟨zeroVertex m, h0, SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hd1,
            by rw [hv_lev, level_zero]⟩
        obtain ⟨T', hT'⟩ :=
          exists_steinerArborescence_of_closed_finset h0 (Finset.Subset.refl R) hR_closed
        have hopt_le : optCost m R ≤ R.card - 1 := (optCost_le T').trans hT'
        have hp_zero : p = 0 := by
          rw [show p = optSteinerNodes m R from rfl, optSteinerNodes_eq_sub m R]
          omega
        exact hp0 hp_zero
      exact (hlit hp_ge1 hℓ_ge2).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 ratio) (by positivity))
  obtain ⟨T, hT_le⟩ := exists_steinerArborescence_of_closed_finset hV_0 hV_R hV_par
  have hTR : (T.cost : ℝ) ≤ ((V.card - 1 : ℕ) : ℝ) := by exact_mod_cast hT_le
  exact ⟨hV_0, hV_R, hV_par, hlit, hall, T, fun h1 h2 ↦ hTR.trans (hlit h1 h2), hTR.trans hall⟩

/-! ### Polynomial-Time Computability of `pApproxVerts` -/

open ComputableInPolyTime in
private theorem computableInPolyTime_bitListParents :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ bitListParents p.1 p.2)
      (encPair encUnary encBits) (encList encBits) := by
  let encP := encPair encUnary encBits
  let encQ := encPair encP encUnary
  let encR := encPair encQ encUnary
  have hm : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.1) encP encUnary := fst _ _
  have ht : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.2) encP encBits := snd _ _
  have hones : ComputableInPolyTime
      (fun p : ℕ × List Bool ↦ (List.range p.1).filter fun j ↦ p.2.getD j false)
      encP (encList encUnary) :=
    filterWithInput (range.comp hm)
      (bitsGetDWithInput (ht.comp (fst encP encUnary)) (snd encP encUnary) false)
  have hbit : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × ℕ) × ℕ ↦
        if decide (r.2 = r.1.2) then false else r.1.1.2.getD r.2 false)
      encR encBool :=
    ite' ((snd encQ encUnary).decide_eq' ((snd encP encUnary).comp (fst encQ encUnary)))
      (const false)
      (bitsGetDWithInput (ht.comp ((fst encP encUnary).comp (fst encQ encUnary)))
        (snd encQ encUnary) false)
  have hpar : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ ↦
        (List.range q.1.1).map fun i ↦ if decide (i = q.2) then false else q.1.2.getD i false)
      encQ encBits :=
    (bits_encList_polyTime encBool).2.comp
      (mapWith hbit id' (range.comp (hm.comp (fst encP encUnary))))
  exact mapWith hpar id' hones

open ComputableInPolyTime in
private theorem computableInPolyTime_isClosedVertsList :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ isClosedVertsList p.1 p.2)
      (encPair encUnary (encList encBits)) encBool := by
  let encP := encPair encUnary (encList encBits)
  let encQ := encPair encP encBits
  let encR := encPair encQ encBits
  have hm : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ p.1) encP encUnary := fst _ _
  have hV : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ p.2) encP (encList encBits) :=
    snd _ _
  have hzero : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × List Bool ↦ decide (q.2 = zeroBitList q.1.1))
      encQ encBool :=
    (snd encP encBits).decide_eq'
      (computableInPolyTime_zeroBitList.comp (hm.comp (fst encP encBits)))
  have harc : ComputableInPolyTime
      (fun r : ((ℕ × List (List Bool)) × List Bool) × List Bool ↦
        isDirArcBool r.1.1.1 r.2 r.1.2) encR encBool :=
    computableInPolyTime_isDirArcBool.comp
      (((hm.comp ((fst encP encBits).comp (fst encQ encBits))).prod (snd encQ encBits)).prod
        ((snd encP encBits).comp (fst encQ encBits)))
  have hany : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × List Bool ↦ q.1.2.any fun u ↦ isDirArcBool q.1.1 u q.2)
      encQ encBool :=
    anyWithInput (hV.comp (fst encP encBits)) harc
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × List Bool ↦
        decide (q.2 = zeroBitList q.1.1) || q.1.2.any fun u ↦ isDirArcBool q.1.1 u q.2)
      encQ encBool := bool_or.comp (hzero.prod hany)
  exact allWithInput hV hbody

open ComputableInPolyTime in
private theorem computableInPolyTime_pApproxExactP0 :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ pApproxExactP0 p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encBits) :=
  (cons encBits).comp
    ((computableInPolyTime_zeroBitList.comp (fst encUnary (encList encBits))).prod
      (snd encUnary (encList encBits)))

open ComputableInPolyTime in
private theorem computableInPolyTime_pApproxExactP1 :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ pApproxExactP1 p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encBits) := by
  let encP := encPair encUnary (encList encBits)
  let encQ := encPair encP encBits
  have hm : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ p.1) encP encUnary := fst _ _
  have hts : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ p.2) encP (encList encBits) :=
    snd _ _
  have hpars : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) ↦ p.2.flatMap (bitListParents p.1)) encP (encList encBits) :=
    flatMapWith computableInPolyTime_bitListParents hm hts
  have hcand : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × List Bool ↦
        isClosedVertsList q.1.1 (q.2 :: zeroBitList q.1.1 :: q.1.2)) encQ encBool :=
    computableInPolyTime_isClosedVertsList.comp
      ((hm.comp (fst encP encBits)).prod
        ((cons encBits).comp ((snd encP encBits).prod
          ((cons encBits).comp
            ((computableInPolyTime_zeroBitList.comp (hm.comp (fst encP encBits))).prod
              (hts.comp (fst encP encBits)))))))
  have hgood : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) ↦
        (p.2.flatMap (bitListParents p.1)).filter fun s ↦
          isClosedVertsList p.1 (s :: zeroBitList p.1 :: p.2)) encP (encList encBits) :=
    filterWithInput hpars hcand
  have hcond : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) ↦
        !((p.2.flatMap (bitListParents p.1)).filter fun s ↦
          isClosedVertsList p.1 (s :: zeroBitList p.1 :: p.2)).isEmpty) encP encBool :=
    bool_not.comp ((listIsEmpty' encBits).comp hgood)
  have hbase : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) ↦ zeroBitList p.1 :: p.2) encP (encList encBits) :=
    computableInPolyTime_pApproxExactP0
  have hhead : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) ↦
        ((p.2.flatMap (bitListParents p.1)).filter fun s ↦
          isClosedVertsList p.1 (s :: zeroBitList p.1 :: p.2)).headD (zeroBitList p.1))
      encP encBits :=
    listHeadDWithInput hgood (computableInPolyTime_zeroBitList.comp hm)
  exact ite' hcond ((cons encBits).comp (hhead.prod hbase)) hbase

open ComputableInPolyTime in
private theorem computableInPolyTime_pApproxNearAnc :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ pApproxNearAnc p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encBits) := by
  let encP := encPair encUnary (encList encBits)
  let encQ := encPair encP encBits
  have hm : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ p.1) encP encUnary := fst _ _
  have hts : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ p.2) encP (encList encBits) :=
    snd _ _
  have hisAnc : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool ↦ isProperAncBitList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) encBool := by
    let encA := encPair (encPair encUnary encBits) encBits
    let encB := encPair encA encUnary
    have hmA : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ p.1.1) encA encUnary :=
      (fst encUnary encBits).comp (fst _ _)
    have haA : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ p.1.2) encA encBits :=
      (snd encUnary encBits).comp (fst _ _)
    have htA : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ p.2) encA encBits :=
      snd _ _
    have hbit : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦
          !q.1.1.2.getD q.2 false || q.1.2.getD q.2 false) encB encBool :=
      bool_or.comp
        ((bool_not.comp
            (bitsGetDWithInput (haA.comp (fst encA encUnary)) (snd encA encUnary) false)).prod
          (bitsGetDWithInput (htA.comp (fst encA encUnary)) (snd encA encUnary) false))
    exact bool_and.comp
      ((allWithInput (range.comp hmA) hbit).prod
        (unary_lt' (computableInPolyTime_bitListLevel.comp haA)
          (computableInPolyTime_bitListLevel.comp htA)))
  have hbest : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × List Bool ↦ bestTerminalAnc q.1.1 q.1.2 q.2)
      encQ encBits := by
    have hmQ : ComputableInPolyTime (fun q : (ℕ × List (List Bool)) × List Bool ↦ q.1.1)
        encQ encUnary := hm.comp (fst encP encBits)
    have htsQ : ComputableInPolyTime (fun q : (ℕ × List (List Bool)) × List Bool ↦ q.1.2)
        encQ (encList encBits) := hts.comp (fst encP encBits)
    have htQ : ComputableInPolyTime (fun q : (ℕ × List (List Bool)) × List Bool ↦ q.2)
        encQ encBits := snd encP encBits
    have hpool : ComputableInPolyTime
        (fun q : (ℕ × List (List Bool)) × List Bool ↦ zeroBitList q.1.1 :: q.1.2)
        encQ (encList encBits) :=
      (cons encBits).comp ((computableInPolyTime_zeroBitList.comp hmQ).prod htsQ)
    have hancs : ComputableInPolyTime
        (fun q : (ℕ × List (List Bool)) × List Bool ↦
          (zeroBitList q.1.1 :: q.1.2).filter fun a ↦ isProperAncBitList q.1.1 a q.2)
        encQ (encList encBits) :=
      filterWithInput hpool
        (hisAnc.comp (((hmQ.comp (fst encQ encBits)).prod (snd encQ encBits)).prod
          (htQ.comp (fst encQ encBits))))
    let encS := encPair (encPair encQ encBits) encBits
    have hstep : ComputableInPolyTime
        (fun r : (((ℕ × List (List Bool)) × List Bool) × List Bool) × List Bool ↦
          if decide (bitListLevel r.1.2 < bitListLevel r.2) then r.2 else r.1.2)
        encS encBits :=
      ite' (unary_lt'
          (computableInPolyTime_bitListLevel.comp ((snd encQ encBits).comp (fst _ _)))
          (computableInPolyTime_bitListLevel.comp (snd _ _)))
        (snd _ _) ((snd encQ encBits).comp (fst _ _))
    refine foldlWithInput_of_bounded_growth (encA := encBits) (encL := encList encBits)
      (computableInPolyTime_zeroBitList.comp hmQ)
      ⟨hancs, hstep, inferInstance, inferInstance⟩
      (growth := fun q ↦ (encList encBits (zeroBitList q.1.1 :: q.1.2)).length)
      ⟨?_, fun q acc a ha ↦ ?_⟩
    · refine PolyBounded.of_forall_le 4 1 fun q ↦ ?_
      simp only [encQ, encP, length_encPair, length_encList, List.map_cons, List.sum_cons,
        encBits_apply, length_zeroBitList, encUnary_apply, List.length_replicate, pow_one]
      omega
    · have ha_mem : a ∈ zeroBitList q.1.1 :: q.1.2 := (List.mem_filter.mp ha).1
      have ha_le : a.length ≤ (encList encBits (zeroBitList q.1.1 :: q.1.2)).length := by
        have h1 : a.length ≤ ((zeroBitList q.1.1 :: q.1.2).map fun bs ↦ (encBits bs).length).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem ha_mem)
        exact h1.trans (sum_length_le_length_encList encBits _)
      simp only [encBits_apply]
      split_ifs <;> omega
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × List Bool ↦
        if decide (q.2 = zeroBitList q.1.1) then []
        else osePathVertsList q.1.1 (bestTerminalAnc q.1.1 q.1.2 q.2) q.2)
      encQ (encList encBits) :=
    ite' ((snd encP encBits).decide_eq'
        (computableInPolyTime_zeroBitList.comp (hm.comp (fst encP encBits))))
      (const [])
      (computableInPolyTime_osePathVertsList.comp
        (((hm.comp (fst encP encBits)).prod hbest).prod (snd encP encBits)))
  exact (cons encBits).comp
    ((computableInPolyTime_zeroBitList.comp hm).prod (flatMapWith hbody id' hts))

open ComputableInPolyTime in
private theorem computableInPolyTime_hittingSetDisjoint :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ hittingSetDisjoint p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encBits) := by
  let encP := encPair encUnary (encList encBits)
  let encS := encPair (encPair encP (encList encBits)) encBits
  have hm : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ p.1) encP encUnary := fst _ _
  have hts : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ p.2) encP (encList encBits) :=
    snd _ _
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List (List Bool)) × List (List Bool)) × List Bool ↦
        let pars := bitListParents q.1.1.1 q.2
        if pars.any (fun u ↦ q.1.2.any fun h ↦ decide (h = u)) then q.1.2 else pars ++ q.1.2)
      encS (encList encBits) := by
    have hmS : ComputableInPolyTime (fun q : _ × List Bool ↦ q.1.1.1) encS encUnary :=
      hm.comp ((fst encP _).comp (fst _ _))
    have hH : ComputableInPolyTime (fun q : _ × List Bool ↦ q.1.2) encS (encList encBits) :=
      (snd encP _).comp (fst _ _)
    have ht : ComputableInPolyTime (fun q : _ × List Bool ↦ q.2) encS encBits := snd _ _
    have hpars : ComputableInPolyTime
        (fun q : ((ℕ × List (List Bool)) × List (List Bool)) × List Bool ↦
          bitListParents q.1.1.1 q.2) encS (encList encBits) :=
      computableInPolyTime_bitListParents.comp (hmS.prod ht)
    have hinner : ComputableInPolyTime
        (fun r : (((ℕ × List (List Bool)) × List (List Bool)) × List Bool) × List Bool ↦
          r.1.1.2.any fun h ↦ decide (h = r.2)) (encPair encS encBits) encBool := by
      have htest : ComputableInPolyTime
          (fun w : ((((ℕ × List (List Bool)) × List (List Bool)) × List Bool) × List Bool) ×
              List Bool ↦ decide (w.2 = w.1.2))
          (encPair (encPair encS encBits) encBits) encBool :=
        (snd (encPair encS encBits) encBits).decide_eq'
          ((snd encS encBits).comp (fst (encPair encS encBits) encBits))
      exact anyWithInput (hH.comp (fst encS encBits)) htest
    have hhit : ComputableInPolyTime
        (fun q : ((ℕ × List (List Bool)) × List (List Bool)) × List Bool ↦
          (bitListParents q.1.1.1 q.2).any fun u ↦ q.1.2.any fun h ↦ decide (h = u))
        encS encBool := anyWithInput hpars hinner
    exact ite' hhit hH ((listAppend encBits).comp (hpars.prod hH))
  refine foldlWithInput_of_bounded_growth (encA := encBits) (encL := encList encBits)
    (const []) ⟨hts, hstep, inferInstance, inferInstance⟩
    (growth := fun p ↦ p.1 * (2 * p.1 + 1)) ⟨?_, fun p acc t _ ↦ ?_⟩
  · refine PolyBounded.of_forall_le 3 2 fun p ↦ ?_
    have h1 : p.1 ≤ (encPair encUnary (encList encBits) p).length := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    nlinarith
  · dsimp only
    split_ifs
    · omega
    · rw [length_encList, List.map_append, List.sum_append, ← length_encList, ← length_encList]
      have hpars_le : (encList encBits (bitListParents p.1 t)).length ≤ p.1 * (2 * p.1 + 1) := by
        have hlen_p : (bitListParents p.1 t).length ≤ p.1 := length_bitListParents_le p.1 t
        have hmem_p : ∀ u ∈ bitListParents p.1 t, (encBits u).length ≤ p.1 := by
          intro u hu; rw [encBits_apply, (mem_bitListParents_iff.mp hu).1]
        exact (length_encList_le encBits _ hmem_p).trans (Nat.mul_le_mul_right _ hlen_p)
      omega

open ComputableInPolyTime in
private theorem computableInPolyTime_greedyHitStep :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × (List (List Bool) × List (List Bool)) ↦
        greedyHitStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encBits)) (encPair (encList encBits) (encList encBits)))
      (encPair (encList encBits) (encList encBits)) := by
  let encIn := encPair encUnary (encList encBits)
  let encSt := encPair (encList encBits) (encList encBits)
  let encP := encPair encIn encSt
  have hm : ComputableInPolyTime (fun p : _ × _ ↦ p.1.1) encP encUnary :=
    (fst encUnary _).comp (fst encIn encSt)
  have hcand : ComputableInPolyTime (fun p : _ × _ ↦ p.1.2) encP (encList encBits) :=
    (snd encUnary _).comp (fst encIn encSt)
  have hst : ComputableInPolyTime (fun p : _ × _ ↦ p.2) encP encSt := snd encIn encSt
  have hrem : ComputableInPolyTime (fun p : _ × _ ↦ p.2.1) encP (encList encBits) :=
    (fst (encList encBits) _).comp hst
  have hH : ComputableInPolyTime (fun p : _ × _ ↦ p.2.2) encP (encList encBits) :=
    (snd (encList encBits) _).comp hst
  have hcnt : ComputableInPolyTime
      (fun q : ((ℕ × List (List Bool)) × (List (List Bool) × List (List Bool))) × List Bool ↦
        (q.1.2.1.filter fun t ↦ isDirArcBool q.1.1.1 q.2 t).length)
      (encPair encP encBits) encUnary :=
    (length_list encBits).comp
      (filterWithInput (hrem.comp (fst encP encBits))
        (computableInPolyTime_isDirArcBool.comp
          (((hm.comp ((fst encP encBits).comp (fst _ _))).prod
            ((snd encP encBits).comp (fst _ _))).prod (snd _ _))))
  have hbest : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × (List (List Bool) × List (List Bool)) ↦
        p.1.2.foldl (fun b u ↦
          if decide ((p.2.1.filter fun t ↦ isDirArcBool p.1.1 b t).length <
              (p.2.1.filter fun t ↦ isDirArcBool p.1.1 u t).length) then u else b)
          (p.1.2.headD (zeroBitList p.1.1))) encP encBits := by
    let encS := encPair (encPair encP encBits) encBits
    have hstep : ComputableInPolyTime
        (fun r : (((ℕ × List (List Bool)) × (List (List Bool) × List (List Bool))) × List Bool) ×
            List Bool ↦
          if decide ((r.1.1.2.1.filter fun t ↦ isDirArcBool r.1.1.1.1 r.1.2 t).length <
              (r.1.1.2.1.filter fun t ↦ isDirArcBool r.1.1.1.1 r.2 t).length)
          then r.2 else r.1.2) encS encBits :=
      ite' (unary_lt' (hcnt.comp (fst _ _))
          (hcnt.comp (((fst encP encBits).comp (fst _ _)).prod (snd _ _))))
        (snd _ _) ((snd encP encBits).comp (fst _ _))
    refine foldlWithInput_of_bounded_growth (encA := encBits) (encL := encList encBits)
      (listHeadDWithInput hcand (computableInPolyTime_zeroBitList.comp hm))
      ⟨hcand, hstep, inferInstance, inferInstance⟩
      (growth := fun p ↦ (encList encBits p.1.2).length) ⟨?_, fun p acc u hu ↦ ?_⟩
    · refine PolyBounded.of_forall_le 1 1 fun p ↦ ?_
      simp only [encP, encIn, length_encPair, pow_one, one_mul]; omega
    · have hu_le : u.length ≤ (encList encBits p.1.2).length :=
        (List.le_sum_of_mem (List.mem_map_of_mem hu)).trans
          (by simpa [encBits_apply] using sum_length_le_length_encList encBits p.1.2)
      simp only [encBits_apply]
      split_ifs <;> omega
  have hrem' : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × (List (List Bool) × List (List Bool)) ↦
        p.2.1.filter fun t ↦ !isDirArcBool p.1.1
          (p.1.2.foldl (fun b u ↦
            if decide ((p.2.1.filter fun t ↦ isDirArcBool p.1.1 b t).length <
                (p.2.1.filter fun t ↦ isDirArcBool p.1.1 u t).length) then u else b)
            (p.1.2.headD (zeroBitList p.1.1))) t)
      encP (encList encBits) := by
    have htest : ComputableInPolyTime
        (fun q : ((ℕ × List (List Bool)) × (List (List Bool) × List (List Bool))) × List Bool ↦
          !isDirArcBool q.1.1.1
            (q.1.1.2.foldl (fun b u ↦
              if decide ((q.1.2.1.filter fun t ↦ isDirArcBool q.1.1.1 b t).length <
                  (q.1.2.1.filter fun t ↦ isDirArcBool q.1.1.1 u t).length) then u else b)
              (q.1.1.2.headD (zeroBitList q.1.1.1))) q.2)
        (encPair encP encBits) encBool :=
      bool_not.comp (computableInPolyTime_isDirArcBool.comp
        (((hm.comp (fst encP encBits)).prod (hbest.comp (fst encP encBits))).prod
          (snd encP encBits)))
    exact filterWithInput hrem htest
  exact ite' ((listIsEmpty' encBits).comp hrem) hst
    (hrem'.prod ((cons encBits).comp (hbest.prod hH)))

open ComputableInPolyTime in
private theorem computableInPolyTime_hittingSetGreedy :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ hittingSetGreedy p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encBits) := by
  let encP := encPair encUnary (encList encBits)
  let encSt := encPair (encList encBits) (encList encBits)
  have hm : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ p.1) encP encUnary := fst _ _
  have hts : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ p.2) encP (encList encBits) :=
    snd _ _
  have hcand : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) ↦
        (p.2.flatMap (bitListParents p.1)).eraseDupsBy fun a b ↦ decide (a = b))
      encP (encList encBits) :=
    eraseDupsByWithInput (flatMapWith computableInPolyTime_bitListParents hm hts)
      (((snd encP encBits).comp (fst _ _)).decide_eq' (snd (encPair encP encBits) encBits))
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List (List Bool)) × (List (List Bool) × List (List Bool))) × ℕ ↦
        greedyHitStep q.1.1.1
          ((q.1.1.2.flatMap (bitListParents q.1.1.1)).eraseDupsBy fun a b ↦ decide (a = b)) q.1.2)
      (encPair (encPair encP encSt) encUnary) encSt :=
    computableInPolyTime_greedyHitStep.comp
      ((((hm.comp (fst encP encSt)).prod (hcand.comp (fst encP encSt))).prod
        (snd encP encSt)).comp (fst _ _))
  have hfold : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) ↦
        (List.range p.2.length).foldl
          (fun st _ ↦ greedyHitStep p.1
            ((p.2.flatMap (bitListParents p.1)).eraseDupsBy fun a b ↦ decide (a = b)) st)
          (p.2, [])) encP encSt := by
    refine foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
      (hts.prod (const []))
      ⟨range.comp ((length_list encBits).comp hts), hstep, inferInstance, inferInstance⟩
      (growth := fun p ↦ 2 * p.1 + 2) ⟨?_, fun p st _ _ ↦ ?_⟩
    · refine PolyBounded.of_forall_le 2 1 fun p ↦ ?_
      simp only [encP, length_encPair, encUnary_apply, List.length_replicate, pow_one]; omega
    · set cand := (p.2.flatMap (bitListParents p.1)).eraseDupsBy fun a b ↦ decide (a = b)
      have hcand_len : ∀ u ∈ cand, u.length = p.1 := by
        intro u hu
        obtain ⟨_, _, hup⟩ := List.mem_flatMap.mp (List.mem_eraseDupsBy_eq.mp hu)
        exact (mem_bitListParents_iff.mp hup).1
      obtain ⟨hsub1, h2⟩ := greedyHitStep_sublist_and_len st hcand_len
      have hle1 := length_encList_sublist encBits hsub1
      rcases h2 with hsame | ⟨b, hb, hcons⟩
      · simp only [encSt, length_encPair, hsame]; omega
      · simp only [encSt, length_encPair, hcons, length_encList, List.map_cons, List.sum_cons,
          encBits_apply, hb] at hle1 ⊢
        omega
  exact (snd (encList encBits) (encList encBits)).comp hfold

private theorem computableInPolyTime_congr_approxP {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f g : α → β} (h : ComputableInPolyTime f encA encB)
    (heq : ∀ x, f x = g x) : ComputableInPolyTime g encA encB := by
  have : f = g := funext heq
  exact this ▸ h

open ComputableInPolyTime in
private theorem computableInPolyTime_pApproxHittingSet :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ pApproxHittingSet p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encBits) := by
  let encP := encPair encUnary (encList encBits)
  let encQ := encPair encP encBits
  have hm : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ p.1) encP encUnary :=
    fst encUnary (encList encBits)
  have hts : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ p.2) encP (encList encBits) :=
    snd encUnary (encList encBits)
  have hne0 : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × List Bool ↦ !decide (q.2 = zeroBitList q.1.1))
      encQ encBool :=
    bool_not.comp ((snd encP encBits).decide_eq'
      (computableInPolyTime_zeroBitList.comp (hm.comp (fst encP encBits))))
  have hnoPar : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × List Bool ↦
        !(q.1.2.any fun u ↦ isDirArcBool q.1.1 u q.2))
      encQ encBool :=
    bool_not.comp (anyWithInput (hts.comp (fst encP encBits))
      (computableInPolyTime_isDirArcBool.comp
        (((hm.comp ((fst encP encBits).comp (fst encQ encBits))).prod (snd encQ encBits)).prod
          ((snd encP encBits).comp (fst encQ encBits)))))
  have htest : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × List Bool ↦
        !(decide (q.2 = zeroBitList q.1.1)) && !(q.1.2.any fun u ↦ isDirArcBool q.1.1 u q.2))
      (encPair encP encBits) encBool :=
    bool_and.comp (hne0.prod hnoPar)
  have hneed : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) ↦ p.2.filter fun t ↦
        !(decide (t = zeroBitList p.1)) && !(p.2.any fun u ↦ isDirArcBool p.1 u t))
      encP (encList encBits) :=
    filterWithInput hts htest
  have hDisj := computableInPolyTime_hittingSetDisjoint.comp (hm.prod hneed)
  have hGrd := computableInPolyTime_hittingSetGreedy.comp (hm.prod hneed)
  have hH := ite' (unary_le' ((length_list encBits).comp hDisj) ((length_list encBits).comp hGrd))
    hDisj hGrd
  have hose : ComputableInPolyTime
      (fun q : ℕ × List Bool ↦ osePathVertsList q.1 (zeroBitList q.1) q.2)
      (encPair encUnary encBits) (encList encBits) :=
    computableInPolyTime_osePathVertsList.comp
      (((fst encUnary encBits).prod
        (computableInPolyTime_zeroBitList.comp (fst encUnary encBits))).prod
        (snd encUnary encBits))
  have hfull := cons' (computableInPolyTime_zeroBitList.comp hm)
    ((listAppend encBits).comp (hts.prod (flatMapWith hose hm hH)))
  exact computableInPolyTime_congr_approxP hfull fun _ ↦ rfl

open ComputableInPolyTime in
private theorem computableInPolyTime_pickBetterVerts :
    ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List (List Bool) ↦
        pickBetterVerts p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encBits)) (encList encBits)) (encList encBits) := by
  let encIn := encPair encUnary (encList encBits)
  let encP := encPair encIn (encList encBits)
  have hm : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List (List Bool) ↦ p.1.1)
      encP encUnary := (fst encUnary (encList encBits)).comp (fst encIn (encList encBits))
  have ha : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List (List Bool) ↦ p.1.2)
      encP (encList encBits) := (snd encUnary (encList encBits)).comp (fst encIn (encList encBits))
  have hb : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List (List Bool) ↦ p.2)
      encP (encList encBits) := snd encIn (encList encBits)
  have heqTest : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List (List Bool)) × List Bool) × List Bool ↦
        decide (q.1.2 = q.2))
      (encPair (encPair encP encBits) encBits) encBool :=
    ((snd encP encBits).comp (fst (encPair encP encBits) encBits)).decide_eq'
      (snd (encPair encP encBits) encBits)
  have hda : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List (List Bool) ↦
        p.1.2.eraseDupsBy fun a b ↦ decide (a = b))
      encP (encList encBits) := eraseDupsByWithInput ha heqTest
  have hdb : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List (List Bool) ↦
        p.2.eraseDupsBy fun a b ↦ decide (a = b))
      encP (encList encBits) := eraseDupsByWithInput hb heqTest
  have hcla := computableInPolyTime_isClosedVertsList.comp (hm.prod hda)
  have hclb := computableInPolyTime_isClosedVertsList.comp (hm.prod hdb)
  have hcond := bool_and.comp (hcla.prod (bool_or.comp
    ((bool_not.comp hclb).prod
      (unary_le' ((length_list encBits).comp hda) ((length_list encBits).comp hdb)))))
  exact computableInPolyTime_congr_approxP (ite' hcond hda hdb) fun _ ↦ rfl

open ComputableInPolyTime in
/-- `pApproxVerts` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_pApproxVerts :
    ComputableInPolyTime pApproxVerts encMSAInstance (encList encBits) := by
  have hm := computableInPolyTime_msaDim
  have heqTest : ComputableInPolyTime
      (fun q : (MSAInstance × List Bool) × List Bool ↦ decide (q.1.2 = q.2))
      (encPair (encPair encMSAInstance encBits) encBits) encBool :=
    ((snd encMSAInstance encBits).comp (fst (encPair encMSAInstance encBits) encBits)).decide_eq'
      (snd (encPair encMSAInstance encBits) encBits)
  have hts : ComputableInPolyTime
      (fun x : MSAInstance ↦ x.terminals.eraseDupsBy fun a b ↦ decide (a = b))
      encMSAInstance (encList encBits) :=
    eraseDupsByWithInput computableInPolyTime_msaTerminals heqTest
  have hp := hm.prod hts
  have hc0 := computableInPolyTime_pApproxExactP0.comp hp
  have hc1 := computableInPolyTime_pApproxExactP1.comp hp
  have hc2 := computableInPolyTime_pApproxNearAnc.comp hp
  have hc3 := computableInPolyTime_pApproxHittingSet.comp hp
  have hs32 := computableInPolyTime_pickBetterVerts.comp ((hm.prod hc3).prod hc2)
  have hs132 := computableInPolyTime_pickBetterVerts.comp ((hm.prod hc1).prod hs32)
  have hfull := computableInPolyTime_pickBetterVerts.comp ((hm.prod hc0).prod hs132)
  exact computableInPolyTime_congr_approxP hfull fun _ ↦ rfl

/-- **Theorem (`thm:p:approx`, `main.tex:256-263`)**:
For every terminal set `R ⊆ V(Q⃗_m)` with `0^m ∈ R`, `1 ≤ optSteinerNodes m R`, and
`2 ≤ maxLevel R`, there exists a Steiner arborescence `T` (constructed by the deterministic
polynomial-time algorithm `pApproxVerts`) with cost at most
`min (ℓ - 1) (p_opt / 2) * min ℓ (Real.log |R| + 2) * optCost m R` where `ℓ = maxLevel R`. -/
theorem thm_p_approx {m : ℕ} {R : Finset (QVertex m)}
    (h0 : zeroVertex m ∈ R) (hp : 1 ≤ optSteinerNodes m R) (hℓ : 2 ≤ maxLevel R) :
    ∃ T : SteinerArborescence m (zeroVertex m) R,
      (T.cost : ℝ) ≤
        min ((maxLevel R : ℝ) - 1) ((optSteinerNodes m R : ℝ) / 2) *
          min (maxLevel R : ℝ) (Real.log (R.card : ℝ) + 2) * (optCost m R : ℝ) := by
  let x : MSAInstance := ⟨m, R.toList.map toBitList, 0⟩
  have hwf : ∀ t ∈ x.terminals, t.length = x.dim := by
    intro t ht; obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht; exact length_toBitList v
  have hR_eq : toTerminalFinset x = R := by
    ext v
    rw [mem_toTerminalFinset_iff (x := x)]
    simp only [x, List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa [toQVertex_toBitList] using hu
    · intro hv; exact ⟨toBitList v, ⟨v, hv, rfl⟩, toQVertex_toBitList v⟩
  have hspec := pApproxVerts_spec (x := x) hwf (by rwa [hR_eq])
  obtain ⟨T, hT_lit, _⟩ := hR_eq ▸ hspec.2.2.2.2.2
  exact ⟨T, hT_lit hp hℓ⟩

/-- **Unconditional `max 1 (...)` Version of `thm:p:approx`**:
For every terminal set `R ⊆ V(Q⃗_m)` with `0^m ∈ R` (including `p_opt = 0` and `maxLevel R ≤ 1`),
there exists a Steiner arborescence `T` (constructed by `pApproxVerts`) with cost at most
`max 1 (min (ℓ - 1) (p_opt / 2) * min ℓ (Real.log |R| + 2)) * optCost m R`. -/
theorem thm_p_approx_all {m : ℕ} {R : Finset (QVertex m)} (h0 : zeroVertex m ∈ R) :
    ∃ T : SteinerArborescence m (zeroVertex m) R,
      (T.cost : ℝ) ≤
        max 1 (min ((maxLevel R : ℝ) - 1) ((optSteinerNodes m R : ℝ) / 2) *
          min (maxLevel R : ℝ) (Real.log (R.card : ℝ) + 2)) * (optCost m R : ℝ) := by
  let x : MSAInstance := ⟨m, R.toList.map toBitList, 0⟩
  have hwf : ∀ t ∈ x.terminals, t.length = x.dim := by
    intro t ht; obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht; exact length_toBitList v
  have hR_eq : toTerminalFinset x = R := by
    ext v
    rw [mem_toTerminalFinset_iff (x := x)]
    simp only [x, List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa [toQVertex_toBitList] using hu
    · intro hv; exact ⟨toBitList v, ⟨v, hv, rfl⟩, toQVertex_toBitList v⟩
  have hspec := pApproxVerts_spec (x := x) hwf (by rwa [hR_eq])
  obtain ⟨T, _, hT_all⟩ := hR_eq ▸ hspec.2.2.2.2.2
  exact ⟨T, hT_all⟩

end Papers.arxiv_2110_02830
