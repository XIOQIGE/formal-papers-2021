module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Gottesbüren, Tobias Heuer, Peter
   Sanders, Christian Schulz, Daniel Seemaier, "Deep Multilevel Graph Partitioning",
   arXiv:2105.02022, https://arxiv.org/abs/2105.02022. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2105_02022.DeepMGP

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Running-Time Analysis of Deep MGP (Theorem 1) and Witnesses

Proves **Theorem 1** (``, `main.tex:826-830`) and the component bounds of
Appendix B (`appendix:runtime_proof`, `main.tex:1198-1221`) for Gottesbüren, Heuer, Sanders,
Schulz, and Seemaier, *Deep Multilevel Graph Partitioning* (`arXiv:2105.02022`), together with
unconditional non-degenerate joint-hypothesis witnesses.

## Main definitions

- `DeepMGPInstance`: Parameter tuple `(n, p, k, C)` satisfying Assumptions (1) and (2).

## Main results

- `replication_phase_time_le`: Appendix B replication phase bound (`main.tex:1206-1210`).
- `bipartition_case_a_bound`, `bipartition_case_b_bound`, `bipartition_case_c_time_le`:
  Appendix B Cases (a), (b), and (c) bipartitioning bounds (`main.tex:1212-1220`).
- `running_time`, `running_time_isBigO` (**Theorem 1**, ``,
  `main.tex:826-830`): Under Assumptions (1)–(5), parallel Deep MGP requires time
  `O((n / p) * max(1, log₂(k * C / n)) + (log₂ n)^2)`.
- `running_time_nonvacuity_witness`, `graph_contraction_and_adaptive_bipartition_witness`:
  Unconditional non-degenerate joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2105_02022

section RuntimeProof

/-! #### Elementary logarithmic and halving inequalities -/

private lemma real_logb_two_nonneg {m : ℕ} (hm : 1 ≤ m) : 0 ≤ Real.logb 2 (m : ℝ) :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)

private lemma real_one_le_logb_two {m : ℕ} (hm : 2 ≤ m) : 1 ≤ Real.logb 2 (m : ℝ) := by
  calc (1 : ℝ) = Real.logb 2 (2 : ℝ) := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 (m : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hm)

private lemma nat_clog_two_le_real_logb_add_one {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) + 1 := by
  by_cases hm1 : m = 1
  · subst hm1; simp
  · have hm2 : 2 ≤ m := by omega
    have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) hm2
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
      by_contra hle
      push Not at hle
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
      omega
    have hltR : ((2 : ℝ) ^ (Nat.clog 2 m - 1)) < (m : ℝ) := by exact_mod_cast hlt
    have hlog : Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 m - 1)) ≤ Real.logb 2 (m : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (le_of_lt hltR)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hsub : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith

private lemma nat_clog_two_le_two_mul_logb {m : ℕ} (hm : 2 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ 2 * Real.logb 2 (m : ℝ) := by
  have h1 := nat_clog_two_le_real_logb_add_one (by omega : 1 ≤ m)
  have h2 := real_one_le_logb_two hm
  linarith

private lemma nat_clog_halve_le {m : ℕ} {halve : ℕ → ℕ}
    (hhalve : IsHalvingCoarsening halve) (hm : 3 ≤ m) :
    Nat.clog 2 (halve m) + 1 ≤ Nat.clog 2 m := by
  have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) (by omega)
  set r := Nat.clog 2 m - 1
  have hr : Nat.clog 2 m = r + 1 := (Nat.sub_add_cancel hpos).symm
  have hm_le : m ≤ 2 ^ (r + 1) := by
    rw [← hr]
    exact Nat.le_pow_clog (by decide) m
  have hhm : halve m ≤ 2 ^ r := by
    have h1 := ((isHalvingCoarsening_iff halve).mp hhalve m).2
    rw [pow_succ'] at hm_le
    omega
  have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hhm
  omega

private lemma nat_clog_half_le_sub {q : ℕ} (hq : 2 ≤ q) :
    Nat.clog 2 (q - q / 2) + 1 ≤ Nat.clog 2 q ∧ Nat.clog 2 (q / 2) + 1 ≤ Nat.clog 2 q := by
  have hpos : 0 < Nat.clog 2 q := Nat.clog_pos (by decide) hq
  set r := Nat.clog 2 q - 1
  have hr : Nat.clog 2 q = r + 1 := (Nat.sub_add_cancel hpos).symm
  have hq_le : q ≤ 2 ^ (r + 1) := by
    rw [← hr]
    exact Nat.le_pow_clog (by decide) q
  rw [pow_succ'] at hq_le
  have hR : q - q / 2 ≤ 2 ^ r := by omega
  have hL : q / 2 ≤ 2 ^ r := by omega
  have hcR := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hR
  have hcL := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hL
  omega

private lemma nat_ceil_div_le_two_mul_div {b q : ℕ} (hq : 1 ≤ q) (hbq : q ≤ 2 * b) :
    (((b + q - 1) / q : ℕ) : ℝ) ≤ 2 * ((b : ℝ) / q) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [← mul_div_assoc, le_div_iff₀ hqR]
  have hnat : ((b + q - 1) / q) * q ≤ 2 * b := by
    by_cases hle : b < q
    · have hdiv1 : (b + q - 1) / q ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hq]
        omega
      calc ((b + q - 1) / q) * q ≤ 1 * q := Nat.mul_le_mul_right q hdiv1
        _ = q := one_mul q
        _ ≤ 2 * b := hbq
    · push Not at hle
      have hdiv : ((b + q - 1) / q) * q ≤ b + q - 1 := Nat.div_mul_le_self _ _
      omega
  have hR : (((b + q - 1) / q : ℕ) : ℝ) * (q : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hnat
  linarith

private lemma nat_ceil_div_le_four {b q : ℕ} (hq : 1 ≤ q) (hb : b < 4 * q) :
    ((b + q - 1) / q : ℕ) ≤ 4 := by
  rw [Nat.div_le_iff_le_mul_add_pred hq]
  omega

/-! #### Bipartitioning loop bounds at a single uncoarsening level -/

private lemma bipartitionLoopTime_le_two_rounds (M : ParallelCostModel) (ε : ℝ) (m q : ℕ)
    {b kt : ℕ} (hb_pos : 0 < b) (h4 : kt ≤ 4 * b) :
    bipartitionLoopTime M ε m q b kt ≤
      (if b < kt then bipartitionRoundTime M ε m b q else 0) +
      (if 2 * b < kt then bipartitionRoundTime M ε m (2 * b) q else 0) := by
  by_cases h1 : b < kt
  · rw [bipartitionLoopTime_of_lt M ε hb_pos h1]
    simp only [h1, ↓reduceIte]
    by_cases h2 : 2 * b < kt
    · rw [bipartitionLoopTime_of_lt M ε (by omega) h2,
        bipartitionLoopTime_eq_zero_of_ge M ε m q (2 * (2 * b)) kt (by omega), add_zero]
      simp only [h2, ↓reduceIte, le_refl]
    · rw [bipartitionLoopTime_eq_zero_of_ge M ε m q (2 * b) kt (not_lt.mp h2)]
      simp only [h2, ↓reduceIte, le_refl]
  · rw [bipartitionLoopTime_eq_zero_of_ge M ε m q b kt (not_lt.mp h1)]
    have h2 : ¬ 2 * b < kt := by omega
    simp only [h1, h2, ↓reduceIte, add_zero, le_refl]

private lemma subTarget_le_four_mul_halve {m k C : ℕ} {halve : ℕ → ℕ}
    (hhalve : IsHalvingCoarsening halve) (hC : 0 < C) (hkPow : IsPowTwo k) (hk2 : 2 ≤ k)
    (hm : 2 * C < m) :
    subTargetBlockCount m k C ≤ 4 * subTargetBlockCount (halve m) k C := by
  set bc := subTargetBlockCount (halve m) k C
  set kt := subTargetBlockCount m k C
  by_cases hbc_eq : bc = k
  · have hkt_le : kt ≤ k := (subTargetBlockCount_bounds hk2).2
    omega
  · have hbc_lt : bc < k := lt_of_le_of_ne (subTargetBlockCount_bounds hk2).2 hbc_eq
    have hbc_ge_ceil : ceilPow2 (halve m) C ≤ bc := by
      have hbc_eq_def : bc = max (min k (ceilPow2 (halve m) C)) 2 :=
        subTargetBlockCount_eq (halve m) k C
      omega
    have hm_c_le : halve m ≤ bc * C :=
      (le_ceilPow2_mul hC).trans (Nat.mul_le_mul_right C hbc_ge_ceil)
    have hhm := ((isHalvingCoarsening_iff halve).mp hhalve m).1
    have hm_le_4 : m ≤ (4 * bc) * C := by
      have hm_le_3 : m ≤ 3 * halve m := by omega
      calc m ≤ 3 * halve m := hm_le_3
        _ ≤ 3 * (bc * C) := Nat.mul_le_mul_left 3 hm_c_le
        _ ≤ 4 * (bc * C) := by omega
        _ = (4 * bc) * C := by ring
    have h4bc_pow : IsPowTwo (4 * bc) :=
      isPowTwo_four_mul (isPowTwo_subTargetBlockCount (nCur := halve m) (C := C) hkPow)
    have hceil_le : ceilPow2 m C ≤ 4 * bc := ceilPow2_le_of_isPowTwo hC h4bc_pow hm_le_4
    have hbc_ge2 : 2 ≤ bc := (subTargetBlockCount_bounds hk2).1
    have hkt_eq_def : kt = max (min k (ceilPow2 m C)) 2 := subTargetBlockCount_eq m k C
    omega

private lemma bipartitionLoopTime_le_rep {M : ParallelCostModel} {A₁ A₂ ε : ℝ}
    {halve : ℕ → ℕ} (hhalve : IsHalvingCoarsening halve)
    (hscal : HasScalableComponents M A₁ A₂) (hε : 0 ≤ ε)
    {k C m q : ℕ} (hC : 0 < C) (hkPow : IsPowTwo k) (hk2 : 2 ≤ k)
    (hq : 1 ≤ q) (hm_gt : 2 * C < m) (hm_le : m ≤ 2 * q * C) :
    bipartitionLoopTime M ε m q (subTargetBlockCount (halve m) k C)
      (subTargetBlockCount m k C) ≤ 8 * A₂ * (4 + 3 * ε) * (C : ℝ) := by
  set bc := subTargetBlockCount (halve m) k C
  set kt := subTargetBlockCount m k C
  have hbc_pos : 0 < bc := by
    have := (subTargetBlockCount_bounds (nCur := halve m) (C := C) hk2).1; omega
  have h4 := subTarget_le_four_mul_halve hhalve hC hkPow hk2 hm_gt
  have htwo := bipartitionLoopTime_le_two_rounds M ε m q hbc_pos h4
  obtain ⟨_, hA₂, _, hbip⟩ := (hasScalableComponents_iff M A₁ A₂).mp hscal
  have hceil_le_4q : ceilPow2 m C ≤ 4 * q := by
    have hlt : ceilPow2 m C * C < 2 * m := ceilPow2_mul_lt_two_mul hC (by omega)
    have h1 : ceilPow2 m C * C < 4 * q * C := by
      calc ceilPow2 m C * C < 2 * m := hlt
        _ ≤ 2 * (2 * q * C) := Nat.mul_le_mul_left 2 hm_le
        _ = 4 * q * C := by ring
    exact le_of_lt (Nat.lt_of_mul_lt_mul_right h1)
  have hround : ∀ b : ℕ, bc ≤ b → b < kt →
      bipartitionRoundTime M ε m b q ≤ 4 * A₂ * (4 + 3 * ε) * (C : ℝ) := by
    intro b hbc_le hb_lt
    have hb_lt_4q : b < 4 * q := by
      have hkt_eq_def : kt = max (min k (ceilPow2 m C)) 2 := subTargetBlockCount_eq m k C
      omega
    have hperPE : (((b + q - 1) / q : ℕ) : ℝ) ≤ 4 := by
      exact_mod_cast nat_ceil_div_le_four hq hb_lt_4q
    have hbc_lt_k : bc < k := by
      have hkt_le : kt ≤ k := (subTargetBlockCount_bounds hk2).2
      omega
    have hbc_ge_ceil : ceilPow2 (halve m) C ≤ bc := by
      have hbc_eq_def : bc = max (min k (ceilPow2 (halve m) C)) 2 :=
        subTargetBlockCount_eq (halve m) k C
      omega
    have hm_le_3bC : m ≤ 3 * b * C := by
      have hhm := ((isHalvingCoarsening_iff halve).mp hhalve m).1
      have h1 : m ≤ 3 * halve m := by omega
      have h2 : halve m ≤ bc * C :=
        (le_ceilPow2_mul hC).trans (Nat.mul_le_mul_right C hbc_ge_ceil)
      calc m ≤ 3 * halve m := h1
        _ ≤ 3 * (bc * C) := Nat.mul_le_mul_left 3 h2
        _ ≤ 3 * (b * C) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right C hbc_le)
        _ = 3 * b * C := by ring
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast (lt_of_lt_of_le hbc_pos hbc_le)
    have hratio : (m : ℝ) / b ≤ 3 * (C : ℝ) := by
      rw [div_le_iff₀ hb_pos]
      have hR : (m : ℝ) ≤ 3 * (b : ℝ) * (C : ℝ) := by exact_mod_cast hm_le_3bC
      linarith
    have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
    have hsize : (maxUnitBlockSize m b ε : ℝ) ≤ (4 + 3 * ε) * (C : ℝ) := by
      calc (maxUnitBlockSize m b ε : ℝ)
          ≤ (1 + ε) * ((m : ℝ) / b) + 1 := maxUnitBlockSize_le m b hε
        _ ≤ (1 + ε) * (3 * (C : ℝ)) + (C : ℝ) := by nlinarith
        _ = (4 + 3 * ε) * (C : ℝ) := by ring
    have hbt : M.bipartitionTime (maxUnitBlockSize m b ε) ≤ A₂ * ((4 + 3 * ε) * (C : ℝ)) :=
      (hbip _).trans (mul_le_mul_of_nonneg_left hsize hA₂)
    rw [bipartitionRoundTime_eq]
    calc (((b + q - 1) / q : ℕ) : ℝ) * M.bipartitionTime (maxUnitBlockSize m b ε)
        ≤ 4 * (A₂ * ((4 + 3 * ε) * (C : ℝ))) :=
          mul_le_mul hperPE hbt (M.bipartitionTime_nonneg _) (by positivity)
      _ = 4 * A₂ * (4 + 3 * ε) * (C : ℝ) := by ring
  have hterm1 : (if bc < kt then bipartitionRoundTime M ε m bc q else 0) ≤
      4 * A₂ * (4 + 3 * ε) * (C : ℝ) := by
    split_ifs with h
    · exact hround bc le_rfl h
    · positivity
  have hterm2 : (if 2 * bc < kt then bipartitionRoundTime M ε m (2 * bc) q else 0) ≤
      4 * A₂ * (4 + 3 * ε) * (C : ℝ) := by
    split_ifs with h
    · exact hround (2 * bc) (by omega) h
    · positivity
  linarith

private lemma bipartitionLoopTime_le_top {M : ParallelCostModel} {A₁ A₂ ε : ℝ}
    {halve : ℕ → ℕ} (hhalve : IsHalvingCoarsening halve)
    (hscal : HasScalableComponents M A₁ A₂) (hε : 0 ≤ ε)
    {k C m q : ℕ} (hC : 0 < C) (hkPow : IsPowTwo k) (hk2 : 2 ≤ k)
    (hq : 1 ≤ q) (hm_gt : 2 * C < m) (hm_qC : q * C < m) :
    bipartitionLoopTime M ε m q (subTargetBlockCount (halve m) k C)
      (subTargetBlockCount m k C) ≤ 4 * A₂ * (3 + ε) * ((m : ℝ) / q) := by
  set bc := subTargetBlockCount (halve m) k C
  set kt := subTargetBlockCount m k C
  have hbc_pos : 0 < bc := by
    have := (subTargetBlockCount_bounds (nCur := halve m) (C := C) hk2).1; omega
  have h4 := subTarget_le_four_mul_halve hhalve hC hkPow hk2 hm_gt
  have htwo := bipartitionLoopTime_le_two_rounds M ε m q hbc_pos h4
  obtain ⟨_, hA₂, _, hbip⟩ := (hasScalableComponents_iff M A₁ A₂).mp hscal
  have hround : ∀ b : ℕ, bc ≤ b → b < kt →
      bipartitionRoundTime M ε m b q ≤ 2 * A₂ * (3 + ε) * ((m : ℝ) / q) := by
    intro b hbc_le hb_lt
    have hbc_lt_k : bc < k := by
      have hkt_le : kt ≤ k := (subTargetBlockCount_bounds hk2).2
      omega
    have hbc_ge_ceil : ceilPow2 (halve m) C ≤ bc := by
      have hbc_eq_def : bc = max (min k (ceilPow2 (halve m) C)) 2 :=
        subTargetBlockCount_eq (halve m) k C
      omega
    have hq_le_2b : q ≤ 2 * b := by
      have hhm := ((isHalvingCoarsening_iff halve).mp hhalve m).1
      have hmc_ge : q * C ≤ 2 * halve m := by omega
      have hmc_le : halve m ≤ b * C :=
        (le_ceilPow2_mul hC).trans
          (Nat.mul_le_mul_right C (hbc_ge_ceil.trans hbc_le))
      have hmul : q * C ≤ (2 * b) * C := by
        calc q * C ≤ 2 * halve m := hmc_ge
          _ ≤ 2 * (b * C) := Nat.mul_le_mul_left 2 hmc_le
          _ = (2 * b) * C := by ring
      exact Nat.le_of_mul_le_mul_right hmul hC
    have hperPE : (((b + q - 1) / q : ℕ) : ℝ) ≤ 2 * ((b : ℝ) / q) :=
      nat_ceil_div_le_two_mul_div hq hq_le_2b
    have hb_lt_2m : b < 2 * m := by
      have hkt_eq_def : kt = max (min k (ceilPow2 m C)) 2 := subTargetBlockCount_eq m k C
      have hceil_lt : ceilPow2 m C * C < 2 * m := ceilPow2_mul_lt_two_mul hC (by omega)
      have hceil_le : ceilPow2 m C ≤ ceilPow2 m C * C := Nat.le_mul_of_pos_right _ hC
      omega
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast (lt_of_lt_of_le hbc_pos hbc_le)
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    have hbt : M.bipartitionTime (maxUnitBlockSize m b ε) ≤
        A₂ * ((1 + ε) * ((m : ℝ) / b) + 1) :=
      (hbip _).trans (mul_le_mul_of_nonneg_left (maxUnitBlockSize_le m b hε) hA₂)
    have hb_le_2mR : (b : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (le_of_lt hb_lt_2m)
    rw [bipartitionRoundTime_eq]
    calc (((b + q - 1) / q : ℕ) : ℝ) * M.bipartitionTime (maxUnitBlockSize m b ε)
        ≤ (2 * ((b : ℝ) / q)) * (A₂ * ((1 + ε) * ((m : ℝ) / b) + 1)) :=
          mul_le_mul hperPE hbt (M.bipartitionTime_nonneg _) (by positivity)
      _ = 2 * A₂ * (1 + ε) * ((m : ℝ) / q) + 2 * A₂ * ((b : ℝ) / q) := by
          field_simp
      _ ≤ 2 * A₂ * (1 + ε) * ((m : ℝ) / q) + 2 * A₂ * (2 * (m : ℝ) / q) := by
          have hdiv : (b : ℝ) / q ≤ 2 * (m : ℝ) / q :=
            div_le_div_of_nonneg_right hb_le_2mR (le_of_lt hq_pos)
          nlinarith
      _ = 2 * A₂ * (3 + ε) * ((m : ℝ) / q) := by ring
  have hterm1 : (if bc < kt then bipartitionRoundTime M ε m bc q else 0) ≤
      2 * A₂ * (3 + ε) * ((m : ℝ) / q) := by
    split_ifs with h
    · exact hround bc le_rfl h
    · positivity
  have hterm2 : (if 2 * bc < kt then bipartitionRoundTime M ε m (2 * bc) q else 0) ≤
      2 * A₂ * (3 + ε) * ((m : ℝ) / q) := by
    split_ifs with h
    · exact hround (2 * bc) (by omega) h
    · positivity
  linarith

/-! #### Potential-function bound for the replication phase (`m ≤ 2 * q * C`) -/

private def repPotential (C m q : ℕ) : ℕ :=
  2 * Nat.clog 2 q + (if q * C < m then 1 else 0) + 1

private lemma repPotential_ge_one (C m q : ℕ) : (1 : ℝ) ≤ (repPotential C m q : ℝ) := by
  have h : 1 ≤ repPotential C m q := by unfold repPotential; omega
  exact_mod_cast h

private lemma replication_subtree_time_le {M : ParallelCostModel} {A₁ A₂ ε : ℝ}
    {halve : ℕ → ℕ} (hhalve : IsHalvingCoarsening halve)
    (hscal : HasScalableComponents M A₁ A₂) (hε : 0 ≤ ε)
    {k C : ℕ} (hC : 0 < C) (hkPow : IsPowTwo k) (hk2 : 2 ≤ k) :
    ∀ (m q : ℕ), 1 ≤ m → 1 ≤ q → m ≤ 2 * q * C →
      (deepMGPHierarchyRun M ε halve k C m q).2 ≤
        (10 * A₁ + 8 * A₂ * (4 + 3 * ε)) * (repPotential C m q : ℝ) *
          ((C : ℝ) + Real.logb 2 (m : ℝ) + 1) := by
  intro m q
  induction hsum : m + q using Nat.strong_induction_on generalizing m q with
  | _ s ih =>
    intro hm hq hm_le
    set α := 10 * A₁ + 8 * A₂ * (4 + 3 * ε)
    obtain ⟨hA₁, hA₂, hcuAll, hbipAll⟩ := (hasScalableComponents_iff M A₁ A₂).mp hscal
    have hα_nonneg : 0 ≤ α := by positivity
    have hlog_nonneg : 0 ≤ Real.logb 2 (m : ℝ) := real_logb_two_nonneg hm
    have hbase_nonneg : 0 ≤ (C : ℝ) + Real.logb 2 (m : ℝ) + 1 := by positivity
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    have hpot_ge1 : (1 : ℝ) ≤ (repPotential C m q : ℝ) := repPotential_ge_one C m q
    by_cases htop : 2 * C < m ∧ q * C < m ∧ halve m < m
    · -- Branch 1: `q * C < m ≤ 2 * q * C` and `2 * C < m`
      rw [deepMGPHierarchyRun_time_top M ε halve htop]
      have hhm := (isHalvingCoarsening_iff halve).mp hhalve m
      have hmc_ge1 : 1 ≤ halve m := by omega
      have hm_le' : m ≤ 2 * (q * C) := by
        have : 2 * q * C = 2 * (q * C) := by ring
        omega
      have hmc_le_qC : halve m ≤ q * C := by omega
      have hmc_le_2qC : halve m ≤ 2 * q * C := by
        have : q * C ≤ 2 * q * C := by
          calc q * C = 1 * (q * C) := (one_mul _).symm
            _ ≤ 2 * (q * C) := Nat.mul_le_mul_right _ (by decide)
            _ = 2 * q * C := by ring
        omega
      have hih := ih (halve m + q) (by omega) (halve m) q rfl hmc_ge1 hq hmc_le_2qC
      have hlog_mono : Real.logb 2 ((halve m : ℕ) : ℝ) ≤ Real.logb 2 (m : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hmc_ge1)
          (by exact_mod_cast (le_of_lt htop.2.2))
      have hpot_drop : repPotential C (halve m) q + 1 ≤ repPotential C m q := by
        unfold repPotential
        have hnot : ¬ (q * C < halve m) := by omega
        simp [htop.2.1, hnot]
      have hpotR : (repPotential C (halve m) q : ℝ) ≤ (repPotential C m q : ℝ) - 1 := by
        have : (repPotential C (halve m) q : ℝ) + 1 ≤ (repPotential C m q : ℝ) := by
          exact_mod_cast hpot_drop
        linarith
      have hsub_nonneg : 0 ≤ (C : ℝ) + Real.logb 2 ((halve m : ℕ) : ℝ) + 1 := by
        have := real_logb_two_nonneg hmc_ge1; positivity
      have hrec_le : (deepMGPHierarchyRun M ε halve k C (halve m) q).2 ≤
          α * ((repPotential C m q : ℝ) - 1) * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1) :=
        hih.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpotR hα_nonneg) (by linarith)
          hsub_nonneg (mul_nonneg hα_nonneg (by linarith)))
      have hmq : (m : ℝ) / q ≤ 2 * (C : ℝ) := by
        rw [div_le_iff₀ hq_pos]
        have hR : (m : ℝ) ≤ 2 * (q : ℝ) * (C : ℝ) := by exact_mod_cast hm_le
        linarith
      have hcu := hcuAll m q hm hq
      have hcoarsen_le : M.coarsenTime m q ≤ A₁ * (2 * (C : ℝ) + Real.logb 2 (m : ℝ) + 1) :=
        hcu.1.trans (mul_le_mul_of_nonneg_left (by linarith) hA₁)
      have huncoarsen_le : M.uncoarsenBalanceTime m q ≤
          A₁ * (2 * (C : ℝ) + Real.logb 2 (m : ℝ) + 1) :=
        hcu.2.trans (mul_le_mul_of_nonneg_left (by linarith) hA₁)
      have hblk := deepMGPHierarchyRun_blocks M ε hhalve hC hk2 (halve m) q
      have hbip_le : bipartitionLoopTime M ε m q
          (deepMGPHierarchyRun M ε halve k C (halve m) q).1 (subTargetBlockCount m k C) ≤
          8 * A₂ * (4 + 3 * ε) * (C : ℝ) := by
        rw [hblk]
        exact bipartitionLoopTime_le_rep hhalve hscal hε hC hkPow hk2 hq htop.1 hm_le
      have hstep_le : M.coarsenTime m q +
          bipartitionLoopTime M ε m q (deepMGPHierarchyRun M ε halve k C (halve m) q).1
            (subTargetBlockCount m k C) + M.uncoarsenBalanceTime m q ≤
          α * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1) := by
        have hpos1 : 0 ≤ A₁ * (C : ℝ) := by positivity
        have hpos2 : 0 ≤ A₁ * (Real.logb 2 (m : ℝ) + 1) := by positivity
        have hpos3 : 0 ≤ 8 * A₂ * (4 + 3 * ε) * (Real.logb 2 (m : ℝ) + 1) := by positivity
        dsimp only [α]
        linarith
      linarith
    · by_cases hrep : 2 ≤ q
      · by_cases hcoarsen : 2 * C < m ∧ halve m < m
        · -- Branch 2: Replicated coarsening (`2 ≤ q`, `2 * C < m ≤ q * C`)
          rw [deepMGPHierarchyRun_time_rep_coarsen M ε halve htop hrep hcoarsen]
          have hm_le_qC : m ≤ q * C := by
            by_contra hgt
            push Not at hgt
            exact htop ⟨hcoarsen.1, hgt, hcoarsen.2⟩
          set qL := q / 2
          set qR := q - q / 2
          have hqL_ge1 : 1 ≤ qL := by omega
          have hqR_ge1 : 1 ≤ qR := by omega
          have hhm := (isHalvingCoarsening_iff halve).mp hhalve m
          have hmc_ge1 : 1 ≤ halve m := by omega
          have hmc_le_2qL : halve m ≤ 2 * qL * C := by
            have hq_le : q ≤ 3 * qL := by omega
            have h2 : m ≤ 3 * (qL * C) := by
              calc m ≤ q * C := hm_le_qC
                _ ≤ (3 * qL) * C := Nat.mul_le_mul_right C hq_le
                _ = 3 * (qL * C) := by ring
            have hpos : 1 ≤ qL * C := Nat.mul_pos hqL_ge1 hC
            have h3 : 2 * (qL * C) = 2 * qL * C := by ring
            omega
          have hmc_le_2qR : halve m ≤ 2 * qR * C := by
            have hq_le : q ≤ 2 * qR := by omega
            have h2 : m ≤ 2 * (qR * C) := by
              calc m ≤ q * C := hm_le_qC
                _ ≤ (2 * qR) * C := Nat.mul_le_mul_right C hq_le
                _ = 2 * (qR * C) := by ring
            have h3 : 2 * (qR * C) = 2 * qR * C := by ring
            omega
          have hihL := ih (halve m + qL) (by omega) (halve m) qL rfl hmc_ge1 hqL_ge1 hmc_le_2qL
          have hihR := ih (halve m + qR) (by omega) (halve m) qR rfl hmc_ge1 hqR_ge1 hmc_le_2qR
          obtain ⟨hclogR, hclogL⟩ := nat_clog_half_le_sub hrep
          have hclogL' : Nat.clog 2 qL + 1 ≤ Nat.clog 2 q := hclogL
          have hclogR' : Nat.clog 2 qR + 1 ≤ Nat.clog 2 q := hclogR
          have hpotL : repPotential C (halve m) qL + 1 ≤ repPotential C m q := by
            unfold repPotential
            have hnot : ¬ (q * C < m) := by omega
            simp only [hnot, ↓reduceIte, add_zero]
            split_ifs <;> omega
          have hpotR : repPotential C (halve m) qR + 1 ≤ repPotential C m q := by
            unfold repPotential
            have hnot : ¬ (q * C < m) := by omega
            simp only [hnot, ↓reduceIte, add_zero]
            split_ifs <;> omega
          have hlog_mono : Real.logb 2 ((halve m : ℕ) : ℝ) ≤ Real.logb 2 (m : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hmc_ge1)
              (by exact_mod_cast (le_of_lt hcoarsen.2))
          have hsub_nonneg : 0 ≤ (C : ℝ) + Real.logb 2 ((halve m : ℕ) : ℝ) + 1 := by
            have := real_logb_two_nonneg hmc_ge1; positivity
          have hrecL : (deepMGPHierarchyRun M ε halve k C (halve m) qL).2 ≤
              α * ((repPotential C m q : ℝ) - 1) * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1) := by
            have hp : (repPotential C (halve m) qL : ℝ) ≤ (repPotential C m q : ℝ) - 1 := by
              have : (repPotential C (halve m) qL : ℝ) + 1 ≤ (repPotential C m q : ℝ) := by
                exact_mod_cast hpotL
              linarith
            exact hihL.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp hα_nonneg) (by linarith)
              hsub_nonneg (mul_nonneg hα_nonneg (by linarith)))
          have hrecR : (deepMGPHierarchyRun M ε halve k C (halve m) qR).2 ≤
              α * ((repPotential C m q : ℝ) - 1) * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1) := by
            have hp : (repPotential C (halve m) qR : ℝ) ≤ (repPotential C m q : ℝ) - 1 := by
              have : (repPotential C (halve m) qR : ℝ) + 1 ≤ (repPotential C m q : ℝ) := by
                exact_mod_cast hpotR
              linarith
            exact hihR.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp hα_nonneg) (by linarith)
              hsub_nonneg (mul_nonneg hα_nonneg (by linarith)))
          have hmq : (m : ℝ) / q ≤ (C : ℝ) := by
            rw [div_le_iff₀ hq_pos]
            have hR : (m : ℝ) ≤ (q : ℝ) * (C : ℝ) := by exact_mod_cast hm_le_qC
            linarith
          have hmqL : (m : ℝ) / qL ≤ 3 * (C : ℝ) := by
            have hqL_pos : (0 : ℝ) < qL := by exact_mod_cast hqL_ge1
            rw [div_le_iff₀ hqL_pos]
            have hnat : m ≤ 3 * qL * C := hm_le_qC.trans (Nat.mul_le_mul_right C (by omega))
            have hR : (m : ℝ) ≤ 3 * (qL : ℝ) * (C : ℝ) := by exact_mod_cast hnat
            linarith
          have hmqR : (m : ℝ) / qR ≤ 2 * (C : ℝ) := by
            have hqR_pos : (0 : ℝ) < qR := by exact_mod_cast hqR_ge1
            rw [div_le_iff₀ hqR_pos]
            have hnat : m ≤ 2 * qR * C := hm_le_qC.trans (Nat.mul_le_mul_right C (by omega))
            have hR : (m : ℝ) ≤ 2 * (qR : ℝ) * (C : ℝ) := by exact_mod_cast hnat
            linarith
          have hcL : M.coarsenTime m qL ≤ A₁ * (3 * (C : ℝ) + Real.logb 2 (m : ℝ) + 1) :=
            (hcuAll m qL hm hqL_ge1).1.trans (mul_le_mul_of_nonneg_left (by linarith) hA₁)
          have hcR : M.coarsenTime m qR ≤ A₁ * (3 * (C : ℝ) + Real.logb 2 (m : ℝ) + 1) :=
            (hcuAll m qR hm hqR_ge1).1.trans (mul_le_mul_of_nonneg_left (by linarith) hA₁)
          have huq : M.uncoarsenBalanceTime m q ≤ A₁ * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1) :=
            (hcuAll m q hm hq).2.trans (mul_le_mul_of_nonneg_left (by linarith) hA₁)
          have hpar_le : max (M.coarsenTime m qL +
              (deepMGPHierarchyRun M ε halve k C (halve m) qL).2)
              (M.coarsenTime m qR + (deepMGPHierarchyRun M ε halve k C (halve m) qR).2) ≤
              A₁ * (3 * (C : ℝ) + Real.logb 2 (m : ℝ) + 1) +
                α * ((repPotential C m q : ℝ) - 1) * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1) :=
            max_le (by linarith) (by linarith)
          have hblkL := deepMGPHierarchyRun_blocks M ε hhalve hC hk2 (halve m) qL
          have hblkR := deepMGPHierarchyRun_blocks M ε hhalve hC hk2 (halve m) qR
          have hbip_le : bipartitionLoopTime M ε m q
              (min (deepMGPHierarchyRun M ε halve k C (halve m) qL).1
                (deepMGPHierarchyRun M ε halve k C (halve m) qR).1)
              (subTargetBlockCount m k C) ≤ 8 * A₂ * (4 + 3 * ε) * (C : ℝ) := by
            rw [hblkL, hblkR, min_self]
            exact bipartitionLoopTime_le_rep hhalve hscal hε hC hkPow hk2 hq hcoarsen.1 hm_le
          have hstep : 2 * (A₁ * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1)) +
              A₁ * (3 * (C : ℝ) + Real.logb 2 (m : ℝ) + 1) + 8 * A₂ * (4 + 3 * ε) * (C : ℝ) ≤
              α * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1) := by
            have hpos1 : 0 ≤ A₁ * (C : ℝ) := by positivity
            have hpos2 : 0 ≤ A₁ * (Real.logb 2 (m : ℝ) + 1) := by positivity
            have hpos3 : 0 ≤ 8 * A₂ * (4 + 3 * ε) * (Real.logb 2 (m : ℝ) + 1) := by positivity
            dsimp only [α]
            linarith
          linarith
        · -- Branch 3: Replicated base (`2 ≤ q`, `m ≤ 2 * C`)
          rw [deepMGPHierarchyRun_time_rep_base M ε halve htop hrep hcoarsen]
          have hm_le_2C : m ≤ 2 * C := by
            by_contra hgt
            push Not at hgt
            have hlt : halve m < m := by
              have := ((isHalvingCoarsening_iff halve).mp hhalve m).2; omega
            exact hcoarsen ⟨hgt, hlt⟩
          set qL := q / 2
          set qR := q - q / 2
          have hqL_ge1 : 1 ≤ qL := by omega
          have hqR_ge1 : 1 ≤ qR := by omega
          have hm_le_2qL : m ≤ 2 * qL * C :=
            hm_le_2C.trans (Nat.mul_le_mul_right C (by omega : 2 ≤ 2 * qL))
          have hm_le_2qR : m ≤ 2 * qR * C :=
            hm_le_2C.trans (Nat.mul_le_mul_right C (by omega : 2 ≤ 2 * qR))
          have hihL := ih (m + qL) (by omega) m qL rfl hm hqL_ge1 hm_le_2qL
          have hihR := ih (m + qR) (by omega) m qR rfl hm hqR_ge1 hm_le_2qR
          obtain ⟨hclogR, hclogL⟩ := nat_clog_half_le_sub hrep
          have hclogL' : Nat.clog 2 qL + 1 ≤ Nat.clog 2 q := hclogL
          have hclogR' : Nat.clog 2 qR + 1 ≤ Nat.clog 2 q := hclogR
          have hm_le_qC : m ≤ q * C := hm_le_2C.trans (Nat.mul_le_mul_right C hrep)
          have hpotL : repPotential C m qL + 1 ≤ repPotential C m q := by
            unfold repPotential
            have hnot : ¬ (q * C < m) := by omega
            simp only [hnot, ↓reduceIte, add_zero]
            split_ifs <;> omega
          have hpotR : repPotential C m qR + 1 ≤ repPotential C m q := by
            unfold repPotential
            have hnot : ¬ (q * C < m) := by omega
            simp only [hnot, ↓reduceIte, add_zero]
            split_ifs <;> omega
          have hrecL : (deepMGPHierarchyRun M ε halve k C m qL).2 ≤
              α * ((repPotential C m q : ℝ) - 1) * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1) := by
            have hp : (repPotential C m qL : ℝ) ≤ (repPotential C m q : ℝ) - 1 := by
              have : (repPotential C m qL : ℝ) + 1 ≤ (repPotential C m q : ℝ) := by
                exact_mod_cast hpotL
              linarith
            exact hihL.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hα_nonneg)
              hbase_nonneg)
          have hrecR : (deepMGPHierarchyRun M ε halve k C m qR).2 ≤
              α * ((repPotential C m q : ℝ) - 1) * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1) := by
            have hp : (repPotential C m qR : ℝ) ≤ (repPotential C m q : ℝ) - 1 := by
              have : (repPotential C m qR : ℝ) + 1 ≤ (repPotential C m q : ℝ) := by
                exact_mod_cast hpotR
              linarith
            exact hihR.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hα_nonneg)
              hbase_nonneg)
          have hmq : (m : ℝ) / q ≤ (C : ℝ) := by
            rw [div_le_iff₀ hq_pos]
            have hR : (m : ℝ) ≤ (q : ℝ) * (C : ℝ) := by exact_mod_cast hm_le_qC
            linarith
          have huq : M.uncoarsenBalanceTime m q ≤ A₁ * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1) :=
            (hcuAll m q hm hq).2.trans (mul_le_mul_of_nonneg_left (by linarith) hA₁)
          have hpar_le : max (deepMGPHierarchyRun M ε halve k C m qL).2
              (deepMGPHierarchyRun M ε halve k C m qR).2 ≤
              α * ((repPotential C m q : ℝ) - 1) * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1) :=
            max_le hrecL hrecR
          have hstep : 2 * (A₁ * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1)) ≤
              α * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1) := by
            have hcoef : 2 * A₁ ≤ α := by
              have hpos : 0 ≤ 8 * A₂ * (4 + 3 * ε) := by positivity
              dsimp only [α]; linarith
            have := mul_le_mul_of_nonneg_right hcoef hbase_nonneg
            linarith
          linarith
      · -- Branch 4: Base case (`q = 1`, `m ≤ 2 * C`)
        rw [deepMGPHierarchyRun_time_base M ε halve htop hrep]
        have hq1 : q = 1 := by omega
        subst hq1
        have hm_le_2C : m ≤ 2 * C := by omega
        have hmR : (m : ℝ) ≤ 2 * (C : ℝ) := by exact_mod_cast hm_le_2C
        have hbip : (if 2 ≤ k then M.bipartitionTime m else 0) ≤ 2 * A₂ * (C : ℝ) := by
          simp only [hk2, ↓reduceIte]
          calc M.bipartitionTime m ≤ A₂ * (m : ℝ) := hbipAll m
            _ ≤ A₂ * (2 * (C : ℝ)) := mul_le_mul_of_nonneg_left hmR hA₂
            _ = 2 * A₂ * (C : ℝ) := by ring
        have hu1 : M.uncoarsenBalanceTime m 1 ≤
            A₁ * (2 * (C : ℝ) + Real.logb 2 (m : ℝ) + 1) := by
          have h := (hcuAll m 1 hm le_rfl).2
          simp only [Nat.cast_one, div_one] at h
          exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hA₁)
        have hstep : 2 * A₂ * (C : ℝ) + A₁ * (2 * (C : ℝ) + Real.logb 2 (m : ℝ) + 1) ≤
            α * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1) := by
          have hpos1 : 0 ≤ A₁ * (C : ℝ) := by positivity
          have hpos2 : 0 ≤ A₁ * (Real.logb 2 (m : ℝ) + 1) := by positivity
          have hpos3 : 0 ≤ A₂ * (C : ℝ) := by positivity
          have hpos4 : 0 ≤ A₂ * ε * (C : ℝ) := by positivity
          have hpos5 : 0 ≤ 8 * A₂ * (4 + 3 * ε) * (Real.logb 2 (m : ℝ) + 1) := by positivity
          dsimp only [α]
          linarith
        have hmul : α * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1) ≤
            α * (repPotential C m 1 : ℝ) * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1) := by
          calc α * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1)
              = α * 1 * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1) := by ring
            _ ≤ α * (repPotential C m 1 : ℝ) * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpot_ge1 hα_nonneg)
                  hbase_nonneg
        linarith

/-- Appendix B replication phase bound (`main.tex:1206-1210`): whenever `2 ≤ p`, `m ≤ p * C`,
and `n > C * p * log₂ p`, the entire replication subtree on `m` nodes and `p` PEs takes time
`O(C * log₂ p + log₂ p * log₂ n) ⊆ O(n / p + (log₂ n)^2)`. -/
theorem replication_phase_time_le {M : ParallelCostModel} {A₁ A₂ ε : ℝ}
    {halve : ℕ → ℕ} (hhalve : IsHalvingCoarsening halve)
    (hscal : HasScalableComponents M A₁ A₂) (hε : 0 ≤ ε)
    {n p k C m : ℕ} (hC : 0 < C) (hkPow : IsPowTwo k) (hk2 : 2 ≤ k)
    (hp2 : 2 ≤ p) (hm1 : 1 ≤ m) (hm_pC : m ≤ p * C) (hm_n : m ≤ n)
    (hAssump2 : (C : ℝ) * p * Real.logb 2 p < n) :
    (deepMGPHierarchyRun M ε halve k C m p).2 ≤
      (50 * A₁ + 40 * A₂ * (4 + 3 * ε)) * ((n : ℝ) / p) +
        (100 * A₁ + 80 * A₂ * (4 + 3 * ε)) * (Real.logb 2 n) ^ 2 := by
  have h1 := replication_subtree_time_le hhalve hscal hε hC hkPow hk2 m p hm1 (by omega)
    (hm_pC.trans (by nlinarith))
  have hpot : (repPotential C m p : ℝ) ≤ 5 * Real.logb 2 (p : ℝ) := by
    unfold repPotential
    have hnot : ¬ (p * C < m) := by omega
    simp only [hnot, ↓reduceIte, add_zero]
    have hclog := nat_clog_two_le_two_mul_logb hp2
    have hlog1 := real_one_le_logb_two hp2
    push_cast
    linarith
  have hlogp_ge1 : 1 ≤ Real.logb 2 (p : ℝ) := real_one_le_logb_two hp2
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hClogp : (C : ℝ) * Real.logb 2 (p : ℝ) ≤ (n : ℝ) / p := by
    rw [le_div_iff₀ hp_pos]
    linarith
  have hp_lt_n : (p : ℝ) < n := by
    have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
    have hCp : (p : ℝ) ≤ (C : ℝ) * p := by nlinarith
    have hCplog : (C : ℝ) * p ≤ (C : ℝ) * p * Real.logb 2 (p : ℝ) := by nlinarith
    linarith
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) < n := lt_of_le_of_lt (by exact_mod_cast hp2) hp_lt_n
    exact_mod_cast (le_of_lt this)
  have hlogp_le_logn : Real.logb 2 (p : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hp_pos (le_of_lt hp_lt_n)
  have hlogm_le_logn : Real.logb 2 (m : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hm1) (by exact_mod_cast hm_n)
  have hlogn_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := real_one_le_logb_two hn2
  obtain ⟨hA₁, hA₂, _, _⟩ := (hasScalableComponents_iff M A₁ A₂).mp hscal
  set α := 10 * A₁ + 8 * A₂ * (4 + 3 * ε)
  have hα_nonneg : 0 ≤ α := by positivity
  have hbase_nonneg : 0 ≤ (C : ℝ) + Real.logb 2 (m : ℝ) + 1 := by
    have := real_logb_two_nonneg hm1; positivity
  calc (deepMGPHierarchyRun M ε halve k C m p).2
      ≤ α * (repPotential C m p : ℝ) * ((C : ℝ) + Real.logb 2 (m : ℝ) + 1) := h1
    _ ≤ α * (5 * Real.logb 2 (p : ℝ)) * ((C : ℝ) + 2 * Real.logb 2 (n : ℝ)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hpot hα_nonneg
        · linarith
        · exact hbase_nonneg
        · positivity
    _ = 5 * α * ((C : ℝ) * Real.logb 2 (p : ℝ)) +
          10 * α * (Real.logb 2 (p : ℝ) * Real.logb 2 (n : ℝ)) := by ring
    _ ≤ 5 * α * ((n : ℝ) / p) + 10 * α * (Real.logb 2 (n : ℝ) * Real.logb 2 (n : ℝ)) := by
        have hsq : Real.logb 2 (p : ℝ) * Real.logb 2 (n : ℝ) ≤
            Real.logb 2 (n : ℝ) * Real.logb 2 (n : ℝ) :=
          mul_le_mul_of_nonneg_right hlogp_le_logn (by linarith)
        nlinarith
    _ = (50 * A₁ + 40 * A₂ * (4 + 3 * ε)) * ((n : ℝ) / p) +
          (100 * A₁ + 80 * A₂ * (4 + 3 * ε)) * (Real.logb 2 n) ^ 2 := by
        dsimp only [α]; ring

/-! #### Top coarsening chain bound (`m > max(p * C, 2 * C)`) -/

private lemma top_hierarchy_time_le {M : ParallelCostModel} {A₁ A₂ ε : ℝ}
    {halve : ℕ → ℕ} (hhalve : IsHalvingCoarsening halve)
    (hscal : HasScalableComponents M A₁ A₂) (hε : 0 ≤ ε)
    {n p k C : ℕ} (hC : 0 < C) (hkPow : IsPowTwo k) (hk2 : 2 ≤ k) (hp : 1 ≤ p)
    (hAssump2 : (C : ℝ) * p * Real.logb 2 p < n) :
    ∀ (m : ℕ), 1 ≤ m → m ≤ n →
      (deepMGPHierarchyRun M ε halve k C m p).2 ≤
        ((50 * A₁ + 40 * A₂ * (4 + 3 * ε)) * ((n : ℝ) / p) +
          (100 * A₁ + 80 * A₂ * (4 + 3 * ε)) * (Real.logb 2 n) ^ 2) +
        (6 * A₁ + 12 * A₂ * (3 + ε)) * ((m : ℝ) / p) +
        2 * A₁ * (Nat.clog 2 m : ℝ) * (Real.logb 2 n + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hm_le_n
    set baseB := (50 * A₁ + 40 * A₂ * (4 + 3 * ε)) * ((n : ℝ) / p) +
      (100 * A₁ + 80 * A₂ * (4 + 3 * ε)) * (Real.logb 2 n) ^ 2
    obtain ⟨hA₁, hA₂, hcuAll, hbipAll⟩ := (hasScalableComponents_iff M A₁ A₂).mp hscal
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
    have hn1 : 1 ≤ n := le_trans hm hm_le_n
    have hlogn_nonneg : 0 ≤ Real.logb 2 (n : ℝ) := real_logb_two_nonneg hn1
    by_cases htop : 2 * C < m ∧ p * C < m ∧ halve m < m
    · -- Top-phase coarsening step
      rw [deepMGPHierarchyRun_time_top M ε halve htop]
      have hm3 : 3 ≤ m := by omega
      have hhm := (isHalvingCoarsening_iff halve).mp hhalve m
      have hmc_ge1 : 1 ≤ halve m := by omega
      have hih := ih (halve m) htop.2.2 hmc_ge1 (le_trans (le_of_lt htop.2.2) hm_le_n)
      have hmc_le_23 : ((halve m : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * (m : ℝ) := by
        have hnat : 3 * halve m ≤ 2 * m := by omega
        have hR : 3 * ((halve m : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnat
        linarith
      have hclog_drop := nat_clog_halve_le hhalve hm3
      have hclogR : (Nat.clog 2 (halve m) : ℝ) + 1 ≤ (Nat.clog 2 m : ℝ) := by
        exact_mod_cast hclog_drop
      have hlogm_le_n : Real.logb 2 (m : ℝ) ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hm) (by exact_mod_cast hm_le_n)
      have hcu := hcuAll m p hm hp
      have hcoarsen : M.coarsenTime m p ≤ A₁ * ((m : ℝ) / p + Real.logb 2 (n : ℝ) + 1) :=
        hcu.1.trans (mul_le_mul_of_nonneg_left (by linarith) hA₁)
      have huncoarsen : M.uncoarsenBalanceTime m p ≤
          A₁ * ((m : ℝ) / p + Real.logb 2 (n : ℝ) + 1) :=
        hcu.2.trans (mul_le_mul_of_nonneg_left (by linarith) hA₁)
      have hblk := deepMGPHierarchyRun_blocks M ε hhalve hC hk2 (halve m) p
      have hbip : bipartitionLoopTime M ε m p
          (deepMGPHierarchyRun M ε halve k C (halve m) p).1 (subTargetBlockCount m k C) ≤
          4 * A₂ * (3 + ε) * ((m : ℝ) / p) := by
        rw [hblk]
        exact bipartitionLoopTime_le_top hhalve hscal hε hC hkPow hk2 hp htop.1 htop.2.1
      have hdiv_step : ((halve m : ℕ) : ℝ) / p ≤ (2 / 3 : ℝ) * ((m : ℝ) / p) := by
        rw [div_le_iff₀ hp_pos]
        have : (2 / 3 : ℝ) * ((m : ℝ) / p) * p = (2 / 3 : ℝ) * (m : ℝ) := by field_simp
        linarith
      have hlin_c : 0 ≤ 6 * A₁ + 12 * A₂ * (3 + ε) := by positivity
      have hlin_step : (6 * A₁ + 12 * A₂ * (3 + ε)) * (((halve m : ℕ) : ℝ) / p) +
          (2 * A₁ + 4 * A₂ * (3 + ε)) * ((m : ℝ) / p) ≤
          (6 * A₁ + 12 * A₂ * (3 + ε)) * ((m : ℝ) / p) := by
        nlinarith
      have hpos_f : 0 ≤ 2 * A₁ * (Real.logb 2 (n : ℝ) + 1) := by positivity
      have hlog_step : 2 * A₁ * (Nat.clog 2 (halve m) : ℝ) * (Real.logb 2 (n : ℝ) + 1) +
          2 * A₁ * (Real.logb 2 (n : ℝ) + 1) ≤
          2 * A₁ * (Nat.clog 2 m : ℝ) * (Real.logb 2 (n : ℝ) + 1) := by
        calc 2 * A₁ * (Nat.clog 2 (halve m) : ℝ) * (Real.logb 2 (n : ℝ) + 1) +
              2 * A₁ * (Real.logb 2 (n : ℝ) + 1)
            = 2 * A₁ * (Real.logb 2 (n : ℝ) + 1) * ((Nat.clog 2 (halve m) : ℝ) + 1) := by ring
          _ ≤ 2 * A₁ * (Real.logb 2 (n : ℝ) + 1) * (Nat.clog 2 m : ℝ) :=
              mul_le_mul_of_nonneg_left hclogR hpos_f
          _ = 2 * A₁ * (Nat.clog 2 m : ℝ) * (Real.logb 2 (n : ℝ) + 1) := by ring
      linarith
    · -- Entry into replication (`p ≥ 2`) or base case (`p = 1`)
      by_cases hp2 : 2 ≤ p
      · have hm_le_pC : m ≤ p * C := by
          by_contra hgt
          push Not at hgt
          have h2C : 2 * C < m := lt_of_le_of_lt (Nat.mul_le_mul_right C hp2) hgt
          have hlt : halve m < m := by
            have := ((isHalvingCoarsening_iff halve).mp hhalve m).2; omega
          exact htop ⟨h2C, hgt, hlt⟩
        have hrep := replication_phase_time_le hhalve hscal hε hC hkPow hk2 hp2 hm hm_le_pC
          hm_le_n hAssump2
        have hrem_nonneg : 0 ≤ (6 * A₁ + 12 * A₂ * (3 + ε)) * ((m : ℝ) / p) +
            2 * A₁ * (Nat.clog 2 m : ℝ) * (Real.logb 2 n + 1) := by positivity
        linarith
      · have hp1 : p = 1 := by omega
        subst hp1
        rw [deepMGPHierarchyRun_time_base M ε halve htop hp2]
        have hbip : (if 2 ≤ k then M.bipartitionTime m else 0) ≤ A₂ * (m : ℝ) := by
          simp only [hk2, ↓reduceIte]
          exact hbipAll m
        have hu1 : M.uncoarsenBalanceTime m 1 ≤ A₁ * ((m : ℝ) + Real.logb 2 (m : ℝ) + 1) := by
          have h := (hcuAll m 1 hm le_rfl).2
          simpa using h
        have hlogm_le_n : Real.logb 2 (m : ℝ) ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hm) (by exact_mod_cast hm_le_n)
        have hlog_bound : Real.logb 2 (n : ℝ) + 1 ≤ (n : ℝ) + 2 * (Real.logb 2 (n : ℝ)) ^ 2 := by
          by_cases hn2 : 2 ≤ n
          · have h1 := real_one_le_logb_two hn2
            have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            nlinarith
          · have hn1_eq : n = 1 := by omega
            subst hn1_eq
            simp
        have hmR : (m : ℝ) ≤ n := by exact_mod_cast hm_le_n
        have hrem_nonneg : 0 ≤ (6 * A₁ + 12 * A₂ * (3 + ε)) * ((m : ℝ) / (1 : ℕ)) +
            2 * A₁ * (Nat.clog 2 m : ℝ) * (Real.logb 2 n + 1) := by positivity
        dsimp only [baseB]
        simp only [Nat.cast_one, div_one] at hrem_nonneg ⊢
        have hbase_ge : (A₁ + A₂) * (n : ℝ) + A₁ * ((n : ℝ) + 2 * (Real.logb 2 (n : ℝ)) ^ 2) ≤
            (50 * A₁ + 40 * A₂ * (4 + 3 * ε)) * (n : ℝ) +
              (100 * A₁ + 80 * A₂ * (4 + 3 * ε)) * (Real.logb 2 (n : ℝ)) ^ 2 := by
          have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have hsq_nn : 0 ≤ (Real.logb 2 (n : ℝ)) ^ 2 := sq_nonneg _
          have hc1 : A₁ + A₂ + A₁ ≤ 50 * A₁ + 40 * A₂ * (4 + 3 * ε) := by nlinarith
          have hc2 : 2 * A₁ ≤ 100 * A₁ + 80 * A₂ * (4 + 3 * ε) := by nlinarith
          have ht1 := mul_le_mul_of_nonneg_right hc1 hn_nn
          have ht2 := mul_le_mul_of_nonneg_right hc2 hsq_nn
          linarith
        nlinarith

/-! #### Case (c): Finest-level extra recursive bipartitioning (`main.tex:1217-1220`) -/

/-- Appendix B Case (c) bound (`main.tex:1217-1220`): the additional finest-level recursive
bipartitioning and final balance/refinement when `k > subTargetBlockCount n k C` takes time
`O((n / p) * max(1, log₂(k * C / n)) + (log₂ n)^2)`. -/
theorem bipartition_case_c_time_le {M : ParallelCostModel} {A₁ A₂ ε : ℝ}
    (hscal : HasScalableComponents M A₁ A₂) (hε : 0 ≤ ε)
    {n p k C : ℕ} (hC : 0 < C) (hk2 : 2 ≤ k) (hp : 1 ≤ p)
    (hAssump2 : (C : ℝ) * p * Real.logb 2 p < n) :
    finestExtraBipartTime M ε n p k C ≤
      (2 * A₁ + 2 * A₂ * (3 + ε)) *
          ((n : ℝ) / p * max 1 (Real.logb 2 ((k : ℝ) * C / n))) +
        2 * A₁ * (Real.logb 2 n) ^ 2 := by
  obtain ⟨hA₁, hA₂, hcuAll, hbipAll⟩ := (hasScalableComponents_iff M A₁ A₂).mp hscal
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hn1 : 1 ≤ n := by
    have hnonneg : 0 ≤ (C : ℝ) * p * Real.logb 2 p := by
      have := real_logb_two_nonneg hp; positivity
    have hpos : (0 : ℝ) < n := lt_of_le_of_lt hnonneg hAssump2
    exact_mod_cast (show (0 : ℕ) < n by exact_mod_cast hpos)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hmax1 : 1 ≤ max 1 (Real.logb 2 ((k : ℝ) * C / n)) := le_max_left _ _
  by_cases hlt : subTargetBlockCount n k C < k
  · rw [finestExtraBipartTime_of_lt M ε hlt]
    set k0 := subTargetBlockCount n k C
    set d := Nat.log 2 (k / k0)
    set blocksPerPE := (k0 + p - 1) / p
    set s := maxUnitBlockSize n k0 ε
    have hk0_ge2 : 2 ≤ k0 := (subTargetBlockCount_bounds hk2).1
    have hk0_pos : (0 : ℝ) < k0 := by exact_mod_cast (by omega : 0 < k0)
    have hk0_ge_ceil : ceilPow2 n C ≤ k0 := by
      have hk0_eq_def : k0 = max (min k (ceilPow2 n C)) 2 := subTargetBlockCount_eq n k C
      omega
    have hk0_ge_nC : (n : ℝ) / C ≤ k0 := by
      have hC_pos : (0 : ℝ) < C := by exact_mod_cast hC
      rw [div_le_iff₀ hC_pos]
      have hnat : n ≤ k0 * C :=
        (le_ceilPow2_mul hC).trans (Nat.mul_le_mul_right C hk0_ge_ceil)
      exact_mod_cast hnat
    have hd_le : (d : ℝ) ≤ Real.logb 2 ((k : ℝ) * C / n) := by
      have hdiv_pos : 1 ≤ k / k0 := Nat.div_pos (le_of_lt hlt) (by omega)
      have hpow_le : (2 : ℕ) ^ d ≤ k / k0 := Nat.pow_log_le_self 2 (by omega)
      have hpow_mul : (2 : ℕ) ^ d * k0 ≤ k :=
        (Nat.mul_le_mul_right k0 hpow_le).trans (Nat.div_mul_le_self k k0)
      have hpowR : ((2 : ℝ) ^ d) * (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpow_mul
      have hpow_le_div : (2 : ℝ) ^ d ≤ (k : ℝ) * (C : ℝ) / (n : ℝ) := by
        have hC_pos : (0 : ℝ) < C := by exact_mod_cast hC
        have h1 : (2 : ℝ) ^ d ≤ (k : ℝ) / (k0 : ℝ) := (le_div_iff₀ hk0_pos).mpr hpowR
        have h2 : (k : ℝ) / (k0 : ℝ) ≤ (k : ℝ) / ((n : ℝ) / C) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg k) (div_pos hn_pos hC_pos) hk0_ge_nC
        have h3 : (k : ℝ) / ((n : ℝ) / C) = (k : ℝ) * (C : ℝ) / (n : ℝ) := by field_simp
        linarith
      have hlog : Real.logb 2 ((2 : ℝ) ^ d) ≤ Real.logb 2 ((k : ℝ) * (C : ℝ) / (n : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_le_div
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hprod_le : (blocksPerPE : ℝ) * (s : ℝ) ≤ 2 * (3 + ε) * ((n : ℝ) / p) := by
      by_cases hn_le_C : n ≤ C
      · have hp1 : p = 1 := by
          by_contra hne
          have hp2 : 2 ≤ p := by omega
          have hlogp : 1 ≤ Real.logb 2 (p : ℝ) := real_one_le_logb_two hp2
          have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
          have hCR : (1 : ℝ) ≤ C := by exact_mod_cast hC
          have h1 : (C : ℝ) * 2 ≤ (C : ℝ) * p := by nlinarith
          have h2 : (C : ℝ) * p ≤ (C : ℝ) * p * Real.logb 2 (p : ℝ) := by nlinarith
          have hnR : (n : ℝ) ≤ C := by exact_mod_cast hn_le_C
          linarith
        subst hp1
        have hceil1 : ceilPow2 n C = 1 := ceilPow2_eq_one_of_le hC hn_le_C
        have hk0_eq2 : k0 = 2 := by
          have hk0_eq_def : k0 = max (min k (ceilPow2 n C)) 2 := subTargetBlockCount_eq n k C
          rw [hceil1] at hk0_eq_def
          omega
        have hbp : blocksPerPE = 2 := by simp [blocksPerPE, hk0_eq2]
        have hs_le : (s : ℝ) ≤ (1 + ε) * ((n : ℝ) / 2) + 1 := by
          simpa [s, hk0_eq2] using maxUnitBlockSize_le n 2 hε
        have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        rw [hbp]
        simp only [Nat.cast_ofNat, Nat.cast_one, div_one]
        nlinarith
      · push Not at hn_le_C
        have hceil2 : 2 ≤ ceilPow2 n C := two_le_ceilPow2_of_lt hC hn_le_C
        have hk0_eq_ceil : k0 = ceilPow2 n C := by
          have hk0_eq_def : k0 = max (min k (ceilPow2 n C)) 2 := subTargetBlockCount_eq n k C
          omega
        have hk0_lt_2n : k0 < 2 * n := by
          have hmul := ceilPow2_mul_lt_two_mul hC hn_le_C
          have h1 : ceilPow2 n C ≤ ceilPow2 n C * C := Nat.le_mul_of_pos_right _ hC
          omega
        have h1_le_2div : (1 : ℝ) ≤ 2 * ((n : ℝ) / k0) := by
          have hk0R : (k0 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hk0_lt_2n
          rw [mul_div_assoc', one_le_div hk0_pos]
          linarith
        have hs_le : (s : ℝ) ≤ (3 + ε) * ((n : ℝ) / k0) := by
          have h := maxUnitBlockSize_le n k0 hε
          linarith
        have hp_le_2k0 : p ≤ 2 * k0 := by
          by_cases hp2 : 2 ≤ p
          · have hlogp : 1 ≤ Real.logb 2 (p : ℝ) := real_one_le_logb_two hp2
            have hp_lt_nC : (p : ℝ) < (n : ℝ) / C := by
              have hC_pos : (0 : ℝ) < C := by exact_mod_cast hC
              rw [lt_div_iff₀ hC_pos]
              have hCp_nn : (0 : ℝ) ≤ (C : ℝ) * p := by positivity
              have h1 : (C : ℝ) * p ≤ (C : ℝ) * p * Real.logb 2 (p : ℝ) := by nlinarith
              linarith
            have hp_lt_k0 : (p : ℝ) < k0 := lt_of_lt_of_le hp_lt_nC hk0_ge_nC
            have : p < k0 := by exact_mod_cast hp_lt_k0
            omega
          · omega
        have hbp_le : (blocksPerPE : ℝ) ≤ 2 * ((k0 : ℝ) / p) :=
          nat_ceil_div_le_two_mul_div hp hp_le_2k0
        calc (blocksPerPE : ℝ) * (s : ℝ)
            ≤ (2 * ((k0 : ℝ) / p)) * ((3 + ε) * ((n : ℝ) / k0)) :=
              mul_le_mul hbp_le hs_le (Nat.cast_nonneg _) (by positivity)
          _ = 2 * (3 + ε) * ((n : ℝ) / p) := by field_simp
    have hseq : recursiveBipartitionSeqTime M s d ≤ A₂ * (s : ℝ) * (d : ℝ) :=
      recursiveBipartitionSeqTime_le hbipAll s d
    have hbip_part : (blocksPerPE : ℝ) * recursiveBipartitionSeqTime M s d ≤
        2 * A₂ * (3 + ε) * ((n : ℝ) / p * max 1 (Real.logb 2 ((k : ℝ) * C / n))) := by
      have hd_max : (d : ℝ) ≤ max 1 (Real.logb 2 ((k : ℝ) * C / n)) :=
        hd_le.trans (le_max_right _ _)
      calc (blocksPerPE : ℝ) * recursiveBipartitionSeqTime M s d
          ≤ (blocksPerPE : ℝ) * (A₂ * (s : ℝ) * (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hseq (Nat.cast_nonneg _)
        _ = A₂ * ((blocksPerPE : ℝ) * (s : ℝ)) * (d : ℝ) := by ring
        _ ≤ A₂ * (2 * (3 + ε) * ((n : ℝ) / p)) * max 1 (Real.logb 2 ((k : ℝ) * C / n)) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hprod_le hA₂
            · exact hd_max
            · exact Nat.cast_nonneg d
            · positivity
        _ = 2 * A₂ * (3 + ε) * ((n : ℝ) / p * max 1 (Real.logb 2 ((k : ℝ) * C / n))) := by ring
    have hu_part : M.uncoarsenBalanceTime n p ≤
        2 * A₁ * ((n : ℝ) / p * max 1 (Real.logb 2 ((k : ℝ) * C / n))) +
          2 * A₁ * (Real.logb 2 n) ^ 2 := by
      have hu := (hcuAll n p hn1 hp).2
      have hlog_bd : Real.logb 2 (n : ℝ) + 1 ≤ (n : ℝ) / p + 2 * (Real.logb 2 (n : ℝ)) ^ 2 := by
        by_cases hn2 : 2 ≤ n
        · have h1 := real_one_le_logb_two hn2
          have hnp_nonneg : 0 ≤ (n : ℝ) / p := by positivity
          nlinarith
        · have hn1_eq : n = 1 := by omega
          have hp1_eq : p = 1 := by
            by_contra hne
            have hp2 : 2 ≤ p := by omega
            have hlogp := real_one_le_logb_two hp2
            have hCR : (1 : ℝ) ≤ C := by exact_mod_cast hC
            have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
            rw [hn1_eq] at hAssump2
            push_cast at hAssump2
            have h1 : (2 : ℝ) ≤ (C : ℝ) * p := by nlinarith
            have h2 : (C : ℝ) * p ≤ (C : ℝ) * p * Real.logb 2 (p : ℝ) := by nlinarith
            linarith
          subst hn1_eq hp1_eq
          simp
      have hnp_max : (n : ℝ) / p ≤ (n : ℝ) / p * max 1 (Real.logb 2 ((k : ℝ) * C / n)) :=
        le_mul_of_one_le_right (by positivity) hmax1
      nlinarith
    linarith
  · rw [finestExtraBipartTime_eq_zero_of_ge M ε (not_lt.mp hlt)]
    have hmax_nn : 0 ≤ max 1 (Real.logb 2 ((k : ℝ) * C / n)) :=
      le_trans zero_le_one hmax1
    positivity

/-! #### Appendix B Cases (a) and (b) summary lemmas (`main.tex:1213-1216`) -/

/-- Appendix B Case (a) (`main.tex:1213-1214`): when `k ≤ p` and `n > C * p * log₂ p`,
`C * log₂ k ≤ C * log₂ p < n / p`. -/
theorem bipartition_case_a_bound {n p k C : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k)
    (hkp : k ≤ p) (hAssump2 : (C : ℝ) * p * Real.logb 2 p < n) :
    (C : ℝ) * Real.logb 2 k < (n : ℝ) / p := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : Real.logb 2 (k : ℝ) ≤ Real.logb 2 (p : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hk_pos (by exact_mod_cast hkp)
  have hCp : 0 ≤ (C : ℝ) * p := by positivity
  have hmul : (C : ℝ) * p * Real.logb 2 k ≤ (C : ℝ) * p * Real.logb 2 p :=
    mul_le_mul_of_nonneg_left hlog hCp
  rw [lt_div_iff₀ hp_pos]
  linarith

/-- Appendix B Case (b) (`main.tex:1215-1216`): when `p < k ≤ n / C` and `n > C * p * log₂ p`,
`C * (k / p + log₂ p) < 2 * (n / p)`. -/
theorem bipartition_case_b_bound {n p k C : ℕ} (hC : 0 < C) (hp : 1 ≤ p)
    (hk_le : (k : ℝ) ≤ (n : ℝ) / C) (hAssump2 : (C : ℝ) * p * Real.logb 2 p < n) :
    (C : ℝ) * ((k : ℝ) / p + Real.logb 2 p) < 2 * ((n : ℝ) / p) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hC_pos : (0 : ℝ) < C := by exact_mod_cast hC
  have h1 : (C : ℝ) * ((k : ℝ) / p) ≤ (n : ℝ) / p := by
    have hCk : (C : ℝ) * k ≤ n := by
      have := (le_div_iff₀ hC_pos).mp hk_le
      linarith
    calc (C : ℝ) * ((k : ℝ) / p) = ((C : ℝ) * k) / p := by ring
      _ ≤ (n : ℝ) / p := div_le_div_of_nonneg_right hCk (le_of_lt hp_pos)
  have h2 : (C : ℝ) * Real.logb 2 p < (n : ℝ) / p := by
    rw [lt_div_iff₀ hp_pos]
    linarith
  linarith

/-! #### Headline Theorem 1 (``, `main.tex:826-830`) -/

/-- **Theorem 1** (``, `main.tex:826-830`, proof in Appendix B
`main.tex:1198-1221`): Under Assumptions (1)–(5), parallel Deep MGP runs in time
`O((n / p) * max(1, log₂(k * C / n)) + (log₂ n)^2)`, with an explicit uniform constant `K`
depending only on the component scaling constants `A₁, A₂` and imbalance `ε` (independent of
`n, p, k, C`). -/
theorem running_time {M : ParallelCostModel} {A₁ A₂ ε : ℝ} {halve : ℕ → ℕ}
    (hhalve : IsHalvingCoarsening halve) (hscal : HasScalableComponents M A₁ A₂) (hε : 0 ≤ ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n p k C : ℕ),
      IsPowTwo k → 2 ≤ k → 1 ≤ p → 1 ≤ C →
      (C : ℝ) * p * Real.logb 2 p < n →
      deepMGPTime M ε halve n p k C ≤
        K * ((n : ℝ) / p * max 1 (Real.logb 2 ((k : ℝ) * C / n)) + (Real.logb 2 n) ^ 2) := by
  obtain ⟨hA₁, hA₂, _, _⟩ := (hasScalableComponents_iff M A₁ A₂).mp hscal
  set K := 110 * A₁ + 80 * A₂ * (4 + 3 * ε)
  refine ⟨K, by positivity, ?_⟩
  intro n p k C hkPow hk2 hp hC hAssump2
  have hn1 : 1 ≤ n := by
    have hnonneg : 0 ≤ (C : ℝ) * p * Real.logb 2 p := by
      have := real_logb_two_nonneg hp; positivity
    have hpos : (0 : ℝ) < n := lt_of_le_of_lt hnonneg hAssump2
    exact_mod_cast (show (0 : ℕ) < n by exact_mod_cast hpos)
  have htop := top_hierarchy_time_le hhalve hscal hε hC hkPow hk2 hp hAssump2 n hn1 le_rfl
  have hcaseC := bipartition_case_c_time_le hscal hε hC hk2 hp hAssump2
  have hclog_prod : (Nat.clog 2 n : ℝ) * (Real.logb 2 n + 1) ≤ 4 * (Real.logb 2 n) ^ 2 := by
    by_cases hn2 : 2 ≤ n
    · have hc := nat_clog_two_le_two_mul_logb hn2
      have h1 := real_one_le_logb_two hn2
      nlinarith
    · have hn1_eq : n = 1 := by omega
      subst hn1_eq
      simp
  have hmax1 : 1 ≤ max 1 (Real.logb 2 ((k : ℝ) * C / n)) := le_max_left _ _
  have hnp_nn : 0 ≤ (n : ℝ) / p := by positivity
  have hnp_max : (n : ℝ) / p ≤ (n : ℝ) / p * max 1 (Real.logb 2 ((k : ℝ) * C / n)) :=
    le_mul_of_one_le_right hnp_nn hmax1
  have hT_nn : 0 ≤ (n : ℝ) / p * max 1 (Real.logb 2 ((k : ℝ) * C / n)) :=
    le_trans hnp_nn hnp_max
  have hL_nn : 0 ≤ (Real.logb 2 n) ^ 2 := sq_nonneg _
  have hc1_nn : 0 ≤ (50 * A₁ + 40 * A₂ * (4 + 3 * ε)) + (6 * A₁ + 12 * A₂ * (3 + ε)) := by
    positivity
  have hcoef1 : ((50 * A₁ + 40 * A₂ * (4 + 3 * ε)) + (6 * A₁ + 12 * A₂ * (3 + ε)) +
      (2 * A₁ + 2 * A₂ * (3 + ε))) ≤ K := by
    dsimp only [K]; nlinarith
  have hcoef2 : (100 * A₁ + 80 * A₂ * (4 + 3 * ε)) + 8 * A₁ + 2 * A₁ ≤ K := by
    dsimp only [K]; linarith
  have htermA : ((50 * A₁ + 40 * A₂ * (4 + 3 * ε)) + (6 * A₁ + 12 * A₂ * (3 + ε))) *
        ((n : ℝ) / p) +
      (2 * A₁ + 2 * A₂ * (3 + ε)) *
        ((n : ℝ) / p * max 1 (Real.logb 2 ((k : ℝ) * C / n))) ≤
      K * ((n : ℝ) / p * max 1 (Real.logb 2 ((k : ℝ) * C / n))) := by
    have h1 := mul_le_mul_of_nonneg_left hnp_max hc1_nn
    have h2 := mul_le_mul_of_nonneg_right hcoef1 hT_nn
    linarith
  have htermB : (100 * A₁ + 80 * A₂ * (4 + 3 * ε)) * (Real.logb 2 n) ^ 2 +
      2 * A₁ * (Nat.clog 2 n : ℝ) * (Real.logb 2 n + 1) + 2 * A₁ * (Real.logb 2 n) ^ 2 ≤
      K * (Real.logb 2 n) ^ 2 := by
    have h1 : 2 * A₁ * ((Nat.clog 2 n : ℝ) * (Real.logb 2 n + 1)) ≤
        2 * A₁ * (4 * (Real.logb 2 n) ^ 2) :=
      mul_le_mul_of_nonneg_left hclog_prod (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hcoef2 hL_nn
    linarith
  rw [deepMGPTime_eq]
  linarith

/-- Valid parameter tuple `(n, p, k, C)` satisfying Assumptions (1) and (2) of Theorem 1
(`main.tex:817-818`). -/
@[ext]
structure DeepMGPInstance where
  /-- Number of vertices `n` of the unit-weighted input graph. -/
  n : ℕ
  /-- Number of processing elements `p ≥ 1`. -/
  p : ℕ
  /-- Target number of blocks `k` (a power of two with `2 ≤ k`). -/
  k : ℕ
  /-- Coarsening threshold parameter `C ≥ 1`. -/
  C : ℕ
  /-- Assumption (1): `k` is a power of two. -/
  k_isPowTwo : IsPowTwo k
  /-- At least two blocks. -/
  two_le_k : 2 ≤ k
  /-- At least one processing element. -/
  one_le_p : 1 ≤ p
  /-- Positive coarsening constant. -/
  one_le_C : 1 ≤ C
  /-- Assumption (2): `n > C * p * log₂ p`. -/
  assump2 : (C : ℝ) * p * Real.logb 2 p < n

/-- **Theorem 1** (``, `main.tex:826-830`) expressed directly via Mathlib's
`Asymptotics.IsBigO` over all valid `DeepMGPInstance` tuples. -/
theorem running_time_isBigO {M : ParallelCostModel} {A₁ A₂ ε : ℝ} {halve : ℕ → ℕ}
    (hhalve : IsHalvingCoarsening halve) (hscal : HasScalableComponents M A₁ A₂) (hε : 0 ≤ ε) :
    (fun I : DeepMGPInstance ↦ deepMGPTime M ε halve I.n I.p I.k I.C) =O[⊤]
      (fun I : DeepMGPInstance ↦
        (I.n : ℝ) / I.p * max 1 (Real.logb 2 ((I.k : ℝ) * I.C / I.n)) +
          (Real.logb 2 I.n) ^ 2) := by
  obtain ⟨K, _, hK⟩ := running_time hhalve hscal hε
  rw [Asymptotics.isBigO_top]
  refine ⟨K, fun I ↦ ?_⟩
  have hlhs_nonneg : 0 ≤ deepMGPTime M ε halve I.n I.p I.k I.C :=
    deepMGPTime_nonneg M ε halve I.n I.p I.k I.C
  have hrhs_nonneg : 0 ≤ (I.n : ℝ) / I.p * max 1 (Real.logb 2 ((I.k : ℝ) * I.C / I.n)) +
      (Real.logb 2 I.n) ^ 2 := by
    have hmax1 : (0 : ℝ) ≤ max 1 (Real.logb 2 ((I.k : ℝ) * I.C / I.n)) :=
      le_trans zero_le_one (le_max_left _ _)
    positivity
  rw [Real.norm_of_nonneg hlhs_nonneg, Real.norm_of_nonneg hrhs_nonneg]
  exact hK I.n I.p I.k I.C I.k_isPowTwo I.two_le_k I.one_le_p I.one_le_C I.assump2

end RuntimeProof

/-! ### Unconditional non-degenerate joint-hypothesis witnesses -/

section NonVacuityWitnesses

/-- Unconditional non-degenerate witness jointly inhabiting all hypotheses of Theorem 1
(`running_time` and `running_time_isBigO`) with `n = 1000`, `p = 8`, `k = 256 > n / C`,
`C = 16`, `ε = 3 / 100`, floor halving, and a genuine scalable `ParallelCostModel`. -/
theorem running_time_nonvacuity_witness :
    ∃ (M : ParallelCostModel) (halve : ℕ → ℕ) (I : DeepMGPInstance),
      IsHalvingCoarsening halve ∧
      HasScalableComponents M 1 2 ∧
      I.n = 1000 ∧ I.p = 8 ∧ I.k = 256 ∧ I.C = 16 ∧
      (I.n : ℝ) / I.C < I.k := by
  let M : ParallelCostModel :=
    { coarsenTime := fun m q ↦ (m : ℝ) / q + max 0 (Real.logb 2 m)
      uncoarsenBalanceTime := fun m q ↦ (m : ℝ) / q + max 0 (Real.logb 2 m)
      bipartitionTime := fun m ↦ 2 * (m : ℝ)
      coarsenTime_nonneg := fun m q ↦ add_nonneg (by positivity) (le_max_left _ _)
      uncoarsenBalanceTime_nonneg := fun m q ↦ add_nonneg (by positivity) (le_max_left _ _)
      bipartitionTime_nonneg := fun m ↦ by positivity }
  have hlog8 : Real.logb 2 (8 : ℝ) = 3 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  let I : DeepMGPInstance :=
    { n := 1000
      p := 8
      k := 256
      C := 16
      k_isPowTwo := (isPowTwo_iff 256).mpr ⟨8, by norm_num⟩
      two_le_k := by decide
      one_le_p := by decide
      one_le_C := by decide
      assump2 := by
        push_cast
        rw [hlog8]
        norm_num }
  refine ⟨M, fun m ↦ m / 2, I, isHalvingCoarsening_div_two, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · rw [hasScalableComponents_iff]
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro m q hm _
      have hlog : 0 ≤ Real.logb 2 (m : ℝ) := real_logb_two_nonneg hm
      have hmax : max 0 (Real.logb 2 (m : ℝ)) = Real.logb 2 (m : ℝ) := max_eq_right hlog
      simp only [M, hmax, one_mul]
      exact ⟨by linarith, by linarith⟩
    · intro m
      simp [M]
  · simp only [I]
    norm_num

/-- Unconditional non-degenerate witness for graph contraction, cut preservation, greedy balancing,
and adaptive recursive bipartitioning on a 4-vertex weighted path graph (`Fin 4`) contracted to
2 clusters and recursively partitioned into `k = 3` blocks. -/
theorem graph_contraction_and_adaptive_bipartition_witness :
    ∃ (G : WeightedGraph (Fin 4)) (_ : DecidableRel G.graph.Adj)
      (𝒞 : Clustering (Fin 4) 2) (_ : DecidableRel (G.contract 𝒞).graph.Adj)
      (P_c : Partition (Fin 2) 2) (T : RecursiveBipartition (Fin 4)),
      (P_c.project 𝒞).cut G = P_c.cut (G.contract 𝒞) ∧
      (P_c.project 𝒞).cut G = 5 ∧
      T.verts = Finset.univ ∧ T.targetBlocks = 3 ∧ T.IsValid ∧
      T.IsAdaptivelyBalanced G (G.totalNodeWeight : ℝ) 3 (1 / 2) := by
  let H : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ (u.1 + 1 = v.1) ∨ (v.1 + 1 = u.1)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by omega⟩ }
  let _ : DecidableRel H.Adj := fun u v ↦ by unfold H; infer_instance
  let G : WeightedGraph (Fin 4) :=
    { graph := H
      nodeWeight := fun v ↦ match v.1 with | 0 => 2 | 1 => 2 | 2 => 2 | _ => 3
      nodeWeight_pos := fun v ↦ by fin_cases v <;> decide
      edgeWeight := fun e ↦
        if e = s((0 : Fin 4), (1 : Fin 4)) then 4
        else if e = s((1 : Fin 4), (2 : Fin 4)) then 5
        else if e = s((2 : Fin 4), (3 : Fin 4)) then 6
        else 0
      edgeWeight_pos_of_mem := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          fin_cases u <;> fin_cases v <;> simp [H, SimpleGraph.mem_edgeSet] at he ⊢
      edgeWeight_eq_zero_of_not_mem := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          fin_cases u <;> fin_cases v <;> simp [H, SimpleGraph.mem_edgeSet] at he ⊢ }
  let _ : DecidableRel G.graph.Adj := fun u v ↦ by change Decidable (H.Adj u v); infer_instance
  let 𝒞 : Clustering (Fin 4) 2 :=
    { clusterOf := fun v ↦ if v.1 < 2 then 0 else 1
      surjective := fun i ↦ by
        fin_cases i
        · exact ⟨0, by decide⟩
        · exact ⟨2, by decide⟩ }
  let _ : DecidableRel (G.contract 𝒞).graph.Adj := by
    intro i j
    exact decidable_of_iff
      (i ≠ j ∧ ∃ u v : Fin 4, G.graph.Adj u v ∧ 𝒞.clusterOf u = i ∧ 𝒞.clusterOf v = j)
      (WeightedGraph.contract_adj_iff G 𝒞).symm
  let P_c : Partition (Fin 2) 2 := ⟨id⟩
  let T : RecursiveBipartition (Fin 4) :=
    .split Finset.univ 3 (by decide)
      (.leaf {(3 : Fin 4)})
      (.split {(0 : Fin 4), 1, 2} 2 (by decide)
        (.leaf {(0 : Fin 4), 1})
        (.leaf {(2 : Fin 4)}))
  refine ⟨G, inferInstance, 𝒞, inferInstance, P_c, T,
    Partition.project_cut G 𝒞 P_c, ?_, by simp [T], by simp [T], ?_, ?_⟩
  · rw [Partition.cut_eq_sum_cutEdges, WeightedGraph.setEdgeWeight_eq_sum]
    have hflt : G.graph.edgeFinset.filter (fun e ↦ (P_c.project 𝒞).isCutEdge e) =
        {s((1 : Fin 4), (2 : Fin 4))} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Partition.isCutEdge_mk,
          Partition.project_blockOf, Finset.mem_singleton]
        fin_cases u <;> fin_cases v <;> decide
    rw [hflt, Finset.sum_singleton]
    decide
  · rw [RecursiveBipartition.isValid_split_iff]
    refine ⟨by simp, by
        simp only [RecursiveBipartition.verts_leaf, RecursiveBipartition.verts_split]
        decide,
      by simp, by simp, RecursiveBipartition.isValid_leaf _, ?_⟩
    rw [RecursiveBipartition.isValid_split_iff]
    exact ⟨by simp, by simp, by simp, by simp,
      RecursiveBipartition.isValid_leaf _, RecursiveBipartition.isValid_leaf _⟩
  · have htot : G.totalNodeWeight = 9 := by
      rw [WeightedGraph.totalNodeWeight_eq_setNodeWeight, WeightedGraph.setNodeWeight_eq_sum]
      decide
    have hw3 : G.setNodeWeight {(3 : Fin 4)} = 3 := by
      rw [WeightedGraph.setNodeWeight_eq_sum]; decide
    have hw012 : G.setNodeWeight {(0 : Fin 4), 1, 2} = 6 := by
      rw [WeightedGraph.setNodeWeight_eq_sum]; decide
    have hw01 : G.setNodeWeight {(0 : Fin 4), 1} = 4 := by
      rw [WeightedGraph.setNodeWeight_eq_sum]; decide
    have hw2 : G.setNodeWeight {(2 : Fin 4)} = 2 := by
      rw [WeightedGraph.setNodeWeight_eq_sum]; decide
    have hwU : G.setNodeWeight (Finset.univ : Finset (Fin 4)) = 9 := by
      rw [← WeightedGraph.totalNodeWeight_eq_setNodeWeight]; exact htot
    rw [RecursiveBipartition.isAdaptivelyBalanced_split_iff]
    dsimp only
    simp only [RecursiveBipartition.verts_leaf, RecursiveBipartition.verts_split,
      RecursiveBipartition.targetBlocks_leaf, RecursiveBipartition.targetBlocks_split,
      adaptiveImbalance_eq, htot, hw3, hw012, hwU]
    have hclog3 : Nat.clog 2 3 = 2 := by decide
    have hclog2 : Nat.clog 2 2 = 1 := by decide
    rw [hclog3]
    refine ⟨?_, ?_, RecursiveBipartition.isAdaptivelyBalanced_leaf _ _ _ _ _, ?_⟩
    · have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by norm_num) (by norm_num)
      have hsimp : (1 + (1 / 2 : ℝ)) * (9 / 3) * (3 / 9) = 3 / 2 := by norm_num
      push_cast
      rw [hsimp]
      nlinarith
    · have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by norm_num) (by norm_num)
      have hsimp : (1 + (1 / 2 : ℝ)) * (9 / 3) * (3 / 9) = 3 / 2 := by norm_num
      push_cast
      rw [hsimp]
      nlinarith
    · rw [RecursiveBipartition.isAdaptivelyBalanced_split_iff]
      dsimp only
      simp only [RecursiveBipartition.verts_leaf, RecursiveBipartition.targetBlocks_leaf,
        adaptiveImbalance_eq, hw012, hw01, hw2, hclog2]
      refine ⟨?_, ?_, RecursiveBipartition.isAdaptivelyBalanced_leaf _ _ _ _ _,
        RecursiveBipartition.isAdaptivelyBalanced_leaf _ _ _ _ _⟩
      · push_cast; norm_num
      · push_cast; norm_num

end NonVacuityWitnesses

end Papers.arxiv_2105_02022
