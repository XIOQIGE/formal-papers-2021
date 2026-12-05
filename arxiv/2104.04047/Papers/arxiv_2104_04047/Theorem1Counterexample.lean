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

public import Papers.arxiv_2104_04047.SecondMoment

import Mathlib.Data.Nat.Choose.Bounds
import Papers.arxiv_2104_04047.ScanTest

/-!
# Counterexample to Literal Powerlessness Without Upper Risk Control in Theorem 2.1

This module proves that the literal conclusion $\phi_{N_k}(T_k) \to 1$ for *every* binary test
sequence $T_k$ in Theorem 2.1 (``, `main.tex:249–256`,
given `IsAsymptoticallyPowerless` defined via $\phi_N(T) \to 1$ on `main.tex:193–194`) fails without
an upper bound $\limsup \phi_{N_k}(T_k) \le 1$, whereas minimax testing risk converges to $1$
(`thm1_minimax_testRisk_tendsto_one` in `SecondMoment.lean`).

## Main declarations

- `Papers.arxiv_2104_04047.thm1_literal_all_tests_powerless_counterexample`: constructs an
  explicit $3$-uniform hypergraph model sequence satisfying `Scenario2`, `SparsityCondition`, and
  `IndistinguishabilityCondition (1 / 2)` together with a binary test $T_k$ (rejecting when
  $A_{S_0} \le \frac{1 + \rho}{2} \mathbb{E}_0[A_{S_0}]$ on a fixed subset $S_0$) whose testing risk
  converges to $2$, disproving `IsAsymptoticallyPowerless p n ρ T`.

## Source correspondence & errata

- `main.tex`:
  - Section 1 & Section 2 (`main.tex:193–194` and Theorem 2.1 ``, `main.tex:249–256`):
    `thm1_literal_all_tests_powerless_counterexample`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory unitInterval ENNReal NNReal

namespace Papers.arxiv_2104_04047

section Theorem1Counterexample

private lemma log_two_ge_half_sm : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h; linarith

/-- **Counterexample to literal `IsAsymptoticallyPowerless` without `hUpper` in Theorem 2.1**:
there exist a 3-uniform model sequence satisfying `Scenario2`, `SparsityCondition`, and
`IndistinguishabilityCondition (1/2)`, and a binary test sequence `T k` (rejecting below the
midpoint on a fixed `S₀ k`) whose testing risk converges to `2` rather than `1`. -/
theorem thm1_literal_all_tests_powerless_counterexample :
    ∃ (N n : ℕ → ℕ) (p : ∀ k, Hyperedge 3 (N k) → unitInterval)
      (ρ : ∀ k, Finset (Fin (N k)) → ℝ) (T : ∀ k, HypergraphSample 3 (N k) → ℕ),
      (∀ k e, 0 < (p k e : ℝ) ∧ (p k e : ℝ) < 1) ∧
      (∀ k S, 1 < ρ k S) ∧
      Scenario2 p n ∧ SparsityCondition p n ρ ∧ IndistinguishabilityCondition p n ρ (1 / 2) ∧
      (∀ k ω, T k ω = 0 ∨ T k ω = 1) ∧
      Tendsto (fun k ↦ testRisk (p k) (n k) (ρ k) (T k)) atTop (nhds 2) ∧
      ¬IsAsymptoticallyPowerless p n ρ T := by
  classical
  let M : ℕ → ℕ := fun k ↦ k + 10
  let n : ℕ → ℕ := fun k ↦ (M k) ^ 2
  let N : ℕ → ℕ := fun k ↦ 2 ^ ((M k) ^ 7)
  let c : ℕ → unitInterval := fun k ↦
    ⟨1 / (M k : ℝ), by positivity,
      (div_le_one (by dsimp [M]; positivity)).mpr (by dsimp [M]; push_cast; linarith)⟩
  let p : ∀ k, Hyperedge 3 (N k) → unitInterval := fun k _ ↦ c k
  let ρ : ∀ k, Finset (Fin (N k)) → ℝ := fun k _ ↦ 1 + 1 / (M k : ℝ)
  have hM10 : ∀ k, 10 ≤ M k := fun k ↦ by dsimp [M]; omega
  have hM_pos : ∀ k, (0 : ℝ) < (M k : ℝ) := fun k ↦ by dsimp [M]; positivity
  have hn_lt_N : ∀ k, 3 ≤ n k ∧ n k < N k := fun k ↦ by
    have hM := hM10 k
    have hn3 : 3 ≤ n k := by dsimp [n]; nlinarith
    have h1 : n k < (M k) ^ 7 := by
      dsimp [n]
      have hMp : 2 ≤ M k := by omega
      calc (M k) ^ 2 = (M k) ^ 2 * 1 := by ring
        _ < (M k) ^ 2 * (M k) ^ 5 :=
            Nat.mul_lt_mul_of_pos_left (Nat.one_lt_pow (by decide) (by omega)) (by positivity)
        _ = (M k) ^ 7 := by ring
    have h2 : (M k) ^ 7 < N k := Nat.lt_two_pow_self
    exact ⟨hn3, h1.trans h2⟩
  let S₀ : ∀ k, Finset (Fin (N k)) := fun k ↦
    (Finset.range (n k)).attach.map
      ⟨fun i ↦ ⟨i.1, (Finset.mem_range.mp i.2).trans (hn_lt_N k).2⟩,
        fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩
  have hS₀_card : ∀ k, (S₀ k).card = n k := fun k ↦ by
    dsimp only [S₀]; rw [Finset.card_map, Finset.card_attach, Finset.card_range]
  let T : ∀ k, HypergraphSample 3 (N k) → ℕ := fun k ω ↦
    if subEdgeCount (S₀ k) ω ≤
        ((1 + (1 + 1 / (M k : ℝ))) / 2) * nullExpectedEdges (p k) (S₀ k) then 1 else 0
  have hT_bin : ∀ k ω, T k ω = 0 ∨ T k ω = 1 := fun k ω ↦ by
    dsimp only [T]; split_ifs <;> simp
  have hM_top : Tendsto (fun k : ℕ ↦ (M k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 10)
  have hn_top : Tendsto n atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_add_atTop_nat 10)
  have hN_top : Tendsto N atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      ((tendsto_pow_atTop (by decide : 7 ≠ 0)).comp (tendsto_add_atTop_nat 10))
  have hlog_n_le : ∀ k, Real.log (n k : ℝ) ≤ (M k : ℝ) ^ 2 := fun k ↦ by
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by have := (hn_lt_N k).1; omega)
    have h1 := Real.log_le_sub_one_of_pos hn_pos
    have h2 : (n k : ℝ) = (M k : ℝ) ^ 2 := by dsimp [n]; push_cast; ring
    linarith
  have hlog_N_ge : ∀ k, (1 / 2 : ℝ) * (M k : ℝ) ^ 7 ≤ Real.log (N k : ℝ) := fun k ↦ by
    have h1 : Real.log (N k : ℝ) = (M k : ℝ) ^ 7 * Real.log 2 := by
      dsimp [N]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; push_cast; ring
    calc (1 / 2 : ℝ) * (M k : ℝ) ^ 7 = (M k : ℝ) ^ 7 * (1 / 2) := by ring
      _ ≤ (M k : ℝ) ^ 7 * Real.log 2 :=
          mul_le_mul_of_nonneg_left log_two_ge_half_sm (pow_nonneg (hM_pos k).le 7)
      _ = Real.log (N k : ℝ) := h1.symm
  have hlog_Nn_ge :
      ∀ k, (1 / 4 : ℝ) * (M k : ℝ) ^ 7 ≤ Real.log ((N k : ℝ) / (n k : ℝ)) := fun k ↦ by
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by have := (hn_lt_N k).1; omega)
    have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by have := (hn_lt_N k).2; omega)
    have hM := hM10 k
    have hM2_le : (M k : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * (M k : ℝ) ^ 7 := by
      have hMr : (10 : ℝ) ≤ (M k : ℝ) := by exact_mod_cast hM
      have hpow5 : (4 : ℝ) ≤ (M k : ℝ) ^ 5 := by
        calc (4 : ℝ) ≤ 10 := by norm_num
          _ ≤ (M k : ℝ) := hMr
          _ ≤ (M k : ℝ) ^ 5 := le_self_pow₀ (by linarith) (by decide)
      calc (M k : ℝ) ^ 2 = 1 * (M k : ℝ) ^ 2 := by ring
        _ ≤ ((1 / 4 : ℝ) * (M k : ℝ) ^ 5) * (M k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = (1 / 4 : ℝ) * (M k : ℝ) ^ 7 := by ring
    rw [Real.log_div hN_pos.ne' hn_pos.ne']
    linarith [hlog_N_ge k, hlog_n_le k]
  have hScen2 : Scenario2 p n := by
    rw [scenario2_def]
    refine ⟨by decide, hn_top, hN_top, Eventually.of_forall hn_lt_N, ?_, fun η hη ↦ ?_⟩
    · have h0 : Tendsto (fun k ↦ (2 : ℝ) / (M k : ℝ) ^ 5) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 5 ≠ 0)).comp hM_top)
      refine squeeze_zero (fun k ↦ div_nonneg
          (Real.log_nonneg (by exact_mod_cast (by have := (hn_lt_N k).1; omega : 1 ≤ n k)))
          (by have := hlog_N_ge k; positivity)) (fun k ↦ ?_) h0
      have hM_ne : (M k : ℝ) ≠ 0 := (hM_pos k).ne'
      calc Real.log (n k : ℝ) / Real.log (N k : ℝ)
          ≤ (M k : ℝ) ^ 2 / ((1 / 2 : ℝ) * (M k : ℝ) ^ 7) :=
            div_le_div₀ (by positivity) (hlog_n_le k) (by positivity) (hlog_N_ge k)
        _ = 2 / (M k : ℝ) ^ 5 := by field_simp [hM_ne]
    · filter_upwards [eventually_ge_atTop ⌈4 / η⌉₊] with k hk S hS
      have hμS : edgeRate (p k) S = 1 / (M k : ℝ) :=
        edgeRate_const (c k) (by have := (hn_lt_N k).1; omega)
      have hMk := hM_pos k
      have h1 : 4 / η ≤ (M k : ℝ) := by
        have := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
        dsimp [M]; push_cast; linarith
      refine ⟨by rw [hμS]; positivity, ?_⟩
      have hden : (1 / 4 : ℝ) * (M k : ℝ) ^ 6 ≤
          edgeRate (p k) S * Real.log ((N k : ℝ) / (n k : ℝ)) := by
        rw [hμS]
        have hmul := mul_le_mul_of_nonneg_left (hlog_Nn_ge k) (by positivity : 0 ≤ 1 / (M k : ℝ))
        have hid : (1 / (M k : ℝ)) * ((1 / 4 : ℝ) * (M k : ℝ) ^ 7) =
            (1 / 4 : ℝ) * (M k : ℝ) ^ 6 := by field_simp [hMk.ne']
        linarith
      have hM6_pos : (0 : ℝ) < (M k : ℝ) ^ 6 := by positivity
      calc Real.log (n k : ℝ) / (edgeRate (p k) S * Real.log ((N k : ℝ) / (n k : ℝ)))
          ≤ (M k : ℝ) ^ 2 / ((1 / 4 : ℝ) * (M k : ℝ) ^ 6) :=
            div_le_div₀ (by positivity) (hlog_n_le k) (by positivity) hden
        _ = 4 / (M k : ℝ) ^ 4 := by field_simp [hMk.ne']
        _ ≤ 4 / (M k : ℝ) := by
            have hle : (M k : ℝ) ≤ (M k : ℝ) ^ 4 := by
              have hMr : (10 : ℝ) ≤ (M k : ℝ) := by exact_mod_cast hM10 k
              exact le_self_pow₀ (by linarith) (by decide : 4 ≠ 0)
            exact div_le_div_of_nonneg_left (by norm_num) hMk hle
        _ ≤ η := (div_le_iff₀ hMk).mpr (by have := (div_le_iff₀ hη).mp h1; linarith)
  have hSparse : SparsityCondition p n ρ := by
    rw [sparsityCondition_iff]
    intro η hη
    filter_upwards [eventually_ge_atTop ⌈4 / η⌉₊] with k hk S _ e _
    have hMk := hM_pos k
    have hMr : (10 : ℝ) ≤ (M k : ℝ) := by exact_mod_cast hM10 k
    have hρ_le2 : ρ k S ≤ 2 := by
      dsimp only [ρ]; linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (M k : ℝ)) hMk.le]
    have hρ2 : (ρ k S) ^ 2 ≤ 4 := by
      calc (ρ k S) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by dsimp [ρ]; positivity) hρ_le2 2
        _ = 4 := by norm_num
    have h1 : 4 / η ≤ (M k : ℝ) := by
      have := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
      dsimp [M]; push_cast; linarith
    calc (ρ k S) ^ 2 * (p k e : ℝ) ≤ 4 * (1 / (M k : ℝ)) :=
          mul_le_mul_of_nonneg_right hρ2 (by positivity)
      _ = 4 / (M k : ℝ) := by ring
      _ ≤ η := (div_le_iff₀ hMk).mpr (by have := (div_le_iff₀ hη).mp h1; linarith)
  have hInd : IndistinguishabilityCondition p n ρ (1 / 2) := by
    rw [indistinguishabilityCondition_iff]
    refine ⟨by norm_num, by norm_num, Eventually.of_forall fun k S hS ↦ ⟨?_, fun D hDS ↦ ?_⟩⟩
    · dsimp only [ρ]; linarith [show (0 : ℝ) < 1 / (M k : ℝ) by positivity]
    · by_cases h3 : 3 ≤ D.card
      · have hMk := hM_pos k
        have hMr : (10 : ℝ) ≤ (M k : ℝ) := by exact_mod_cast hM10 k
        have hD_le_n : D.card ≤ n k := hS ▸ Finset.card_le_card hDS
        have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by have := (hn_lt_N k).1; omega)
        have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by have := (hn_lt_N k).2; omega)
        have hch_div : (D.card.choose 3 : ℝ) / (D.card : ℝ) ≤ (M k : ℝ) ^ 4 := by
          have hch : (D.card.choose 3 : ℝ) ≤ (D.card : ℝ) ^ 3 := by
            exact_mod_cast Nat.choose_le_pow D.card 3
          have hsq : (D.card : ℝ) ^ 2 * (D.card : ℝ) = (D.card : ℝ) ^ 3 := by ring
          have h1 : (D.card.choose 3 : ℝ) / (D.card : ℝ) ≤ (D.card : ℝ) ^ 2 :=
            (div_le_iff₀ hD_pos).mpr (by linarith [hch, hsq])
          have h2 : (D.card : ℝ) ≤ (M k : ℝ) ^ 2 := by
            have := Nat.cast_le (α := ℝ).mpr hD_le_n
            dsimp [n] at this; push_cast at this; exact this
          exact h1.trans ((pow_le_pow_left₀ hD_pos.le h2 2).trans_eq (by ring))
        have hkl_nn : 0 ≤ klRate (ρ k S - 1) := by
          dsimp [ρ]; rw [add_sub_cancel_left]; exact klRate_nonneg (by positivity)
        have hkl_le : klRate (ρ k S - 1) ≤ 1 / (M k : ℝ) ^ 2 := by
          dsimp [ρ]; rw [add_sub_cancel_left]
          exact (klRate_le_sq (by positivity)).trans_eq (by ring)
        have hlog_ge_M7 :
            (1 / 4 : ℝ) * (M k : ℝ) ^ 7 ≤ Real.log ((N k : ℝ) / (D.card : ℝ)) :=
          (hlog_Nn_ge k).trans (Real.log_le_log (div_pos hN_pos hn_pos)
            (div_le_div_of_nonneg_left hN_pos.le hD_pos (Nat.cast_le.mpr hD_le_n)))
        have hlog_ge1 : 1 ≤ Real.log ((N k : ℝ) / (D.card : ℝ)) := by
          have hM7_ge : (4 : ℝ) ≤ (M k : ℝ) ^ 7 := by
            calc (4 : ℝ) ≤ 10 := by norm_num
              _ ≤ (M k : ℝ) := hMr
              _ ≤ (M k : ℝ) ^ 7 := le_self_pow₀ (by linarith) (by decide)
          have h1 : (1 : ℝ) ≤ (1 / 4 : ℝ) * (M k : ℝ) ^ 7 := by linarith
          exact h1.trans hlog_ge_M7
        have hfac2 :
            edgeRate (p k) D * klRate (ρ k S - 1) / Real.log ((N k : ℝ) / (D.card : ℝ)) ≤
              4 / (M k : ℝ) ^ 9 := by
          have hlog_M7_pos : 0 < (1 / 4 : ℝ) * (M k : ℝ) ^ 7 := by positivity
          calc edgeRate (p k) D * klRate (ρ k S - 1) / Real.log ((N k : ℝ) / (D.card : ℝ))
              ≤ (1 * (1 / (M k : ℝ) ^ 2)) / ((1 / 4 : ℝ) * (M k : ℝ) ^ 7) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul (edgeRate_le_one _ _) hkl_le hkl_nn zero_le_one)
                  hlog_M7_pos hlog_ge_M7
            _ = 4 / (M k : ℝ) ^ 9 := by field_simp [hMk.ne']
        have hmul_le : ((D.card.choose 3 : ℝ) / (D.card : ℝ)) *
            (edgeRate (p k) D * klRate (ρ k S - 1) / Real.log ((N k : ℝ) / (D.card : ℝ))) ≤
            4 / (M k : ℝ) ^ 5 := by
          have h1 := mul_le_mul hch_div hfac2
            (div_nonneg (mul_nonneg (edgeRate_nonneg _ _) hkl_nn) (zero_le_one.trans hlog_ge1))
            (by positivity)
          exact h1.trans_eq (by field_simp [hMk.ne'])
        have hM5_ge : (8 : ℝ) ≤ (M k : ℝ) ^ 5 := by
          have h10_5 : (8 : ℝ) ≤ (M k : ℝ) := by linarith
          calc (8 : ℝ) ≤ (M k : ℝ) := h10_5
            _ ≤ (M k : ℝ) ^ 5 := le_self_pow₀ (by linarith) (by decide)
        have h4_le : 4 / (M k : ℝ) ^ 5 ≤ 1 - 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        exact hmul_le.trans h4_le
      · push Not at h3
        rw [Nat.choose_eq_zero_of_lt h3, Nat.cast_zero, zero_div, zero_mul]
        norm_num
  have hS₀_sub : ∀ k, 3 ≤ (S₀ k).card := fun k ↦ by
    rw [hS₀_card]; exact (hn_lt_N k).1
  have hμ₀_eq : ∀ k, nullExpectedEdges (p k) (S₀ k) = ((n k).choose 3 : ℝ) / (M k : ℝ) := by
    intro k
    have hm_le : 3 ≤ (S₀ k).card := hS₀_sub k
    have heq := choose_mul_edgeRate_eq_nullExpectedEdges (p k) hm_le
    rw [hS₀_card k] at heq
    have her : edgeRate (p k) (S₀ k) = (c k : ℝ) := edgeRate_const (c k) hm_le
    rw [← heq, her]
    dsimp [c]; ring
  have hμ₀_ge : ∀ k, (1 / 24 : ℝ) * (M k : ℝ) ^ 5 ≤ nullExpectedEdges (p k) (S₀ k) := by
    intro k
    rw [hμ₀_eq k]
    have hM := hM10 k
    have hn_ge : 100 ≤ n k := by dsimp [n]; nlinarith
    have hdf := Nat.descFactorial_eq_factorial_mul_choose (n k) 3
    have hfact : (3 : ℕ).factorial = 6 := by decide
    rw [hfact] at hdf
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at hdf
    have hn1 : (n k : ℝ) ≤ 2 * ((n k : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast (by omega : 2 ≤ n k)
      linarith
    have hn2 : (n k : ℝ) ≤ 2 * ((n k : ℝ) - 2) := by
      have : (4 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast (by omega : 4 ≤ n k)
      linarith
    have hcast_df : 6 * ((n k).choose 3 : ℝ) =
        ((n k : ℝ) - 2) * (((n k : ℝ) - 1) * (n k : ℝ)) := by
      have h1 : (6 * (n k).choose 3 : ℕ) = (n k - 2) * ((n k - 1) * n k) := hdf.symm
      have h2 := congrArg (Nat.cast (R := ℝ)) h1
      push_cast [Nat.cast_sub (by omega : 2 ≤ n k), Nat.cast_sub (by omega : 1 ≤ n k)] at h2
      exact h2
    have hch_ge : (n k : ℝ) ^ 3 / 24 ≤ ((n k).choose 3 : ℝ) := by
      have hn0 : (0 : ℝ) ≤ (n k : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_le_mul hn1 (mul_le_mul hn2 le_rfl hn0 (by linarith)) (by positivity)
        (by linarith)]
    have hnr : (n k : ℝ) = (M k : ℝ) ^ 2 := by dsimp [n]; push_cast; ring
    have hMk := hM_pos k
    have hch_M : (M k : ℝ) ^ 6 / 24 ≤ ((n k).choose 3 : ℝ) := by
      calc (M k : ℝ) ^ 6 / 24 = ((M k : ℝ) ^ 2) ^ 3 / 24 := by ring
        _ = (n k : ℝ) ^ 3 / 24 := by rw [← hnr]
        _ ≤ ((n k).choose 3 : ℝ) := hch_ge
    calc (1 / 24 : ℝ) * (M k : ℝ) ^ 5
        = ((M k : ℝ) ^ 6 / 24) / (M k : ℝ) := by field_simp [hMk.ne']
      _ ≤ ((n k).choose 3 : ℝ) / (M k : ℝ) := div_le_div_of_nonneg_right hch_M hMk.le
  have hnull_tend :
      Tendsto (fun k ↦ (nullMeasure (p k)).real {ω | T k ω = 1}) atTop (nhds 1) := by
    have hbound : ∀ k, 1 - (nullMeasure (p k)).real {ω | T k ω = 1} ≤
        Real.exp (-(1 / 960 : ℝ) * (M k : ℝ) ^ 3) := by
      intro k
      have hMk := hM_pos k
      have hMr : (10 : ℝ) ≤ (M k : ℝ) := by exact_mod_cast hM10 k
      have hcompl : {ω | T k ω = 1}ᶜ ⊆
          {ω | (1 + 1 / (2 * (M k : ℝ))) * nullExpectedEdges (p k) (S₀ k) ≤
            subEdgeCount (S₀ k) ω} := by
        intro ω hω
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, T] at hω ⊢
        split_ifs at hω with hcond
        · exact absurd rfl hω
        · push Not at hcond
          have heq : (1 + 1 / (2 * (M k : ℝ))) = (1 + (1 + 1 / (M k : ℝ))) / 2 := by
            field_simp [hMk.ne']; ring
          rw [heq]; exact hcond.le
      rw [← probReal_compl_eq_one_sub MeasurableSet.of_discrete]
      have hcher := (measureReal_mono hcompl).trans
        (nullMeasure_real_subEdgeCount_ge_one_add_mul_le_exp_klRate (p k) (S₀ k)
          (by positivity : 0 ≤ 1 / (2 * (M k : ℝ))))
      refine hcher.trans (Real.exp_le_exp.mpr ?_)
      have hx1 : 1 / (2 * (M k : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hkl_ge :
          (1 / 10 : ℝ) * (1 / (2 * (M k : ℝ))) ^ 2 ≤ klRate (1 / (2 * (M k : ℝ))) := by
        have h1 := bernstein_rate_le_klRate (by positivity : 0 ≤ 1 / (2 * (M k : ℝ)))
        have hden : 2 * (1 + (1 / (2 * (M k : ℝ))) / 3) ≤ 10 := by linarith
        have h2 :
            (1 / (2 * (M k : ℝ))) ^ 2 / 10 ≤
              (1 / (2 * (M k : ℝ))) ^ 2 / (2 * (1 + (1 / (2 * (M k : ℝ))) / 3)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
        exact (h2.trans h1).trans_eq' (by ring)
      have hprod : (1 / 960 : ℝ) * (M k : ℝ) ^ 3 ≤
          nullExpectedEdges (p k) (S₀ k) * klRate (1 / (2 * (M k : ℝ))) := by
        have h1 : (1 / 24 : ℝ) * (M k : ℝ) ^ 5 * ((1 / 10 : ℝ) * (1 / (2 * (M k : ℝ))) ^ 2) =
            (1 / 960 : ℝ) * (M k : ℝ) ^ 3 := by field_simp [hMk.ne']; ring
        have h2 := mul_le_mul (hμ₀_ge k) hkl_ge
          (mul_nonneg (by norm_num) (sq_nonneg _)) (nullExpectedEdges_nonneg _ _)
        linarith only [h1, h2]
      linarith only [hprod]
    have hexp_tend :
        Tendsto (fun k ↦ Real.exp (-(1 / 960 : ℝ) * (M k : ℝ) ^ 3)) atTop (nhds 0) := by
      have hpow : Tendsto (fun k ↦ (M k : ℝ) ^ 3) atTop atTop :=
        (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hM_top
      have hneg : Tendsto (fun k ↦ -(1 / 960 : ℝ) * (M k : ℝ) ^ 3) atTop atBot := by
        have h1 : Tendsto (fun k ↦ -((1 / 960 : ℝ) * (M k : ℝ) ^ 3)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (hpow.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 960))
        simpa only [neg_mul] using h1
      exact Real.tendsto_exp_atBot.comp hneg
    have hcomp_zero :
        Tendsto (fun k ↦ 1 - (nullMeasure (p k)).real {ω | T k ω = 1}) atTop (nhds 0) :=
      squeeze_zero (fun k ↦ sub_nonneg.mpr measureReal_le_one) hbound hexp_tend
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcomp_zero
  have hplanted_tend :
      Tendsto (fun k ↦ (plantedMeasure (p k) (S₀ k) (ρ k (S₀ k))).real {ω | T k ω = 0})
        atTop (nhds 1) := by
    have hbound : ∀ k,
        1 - (plantedMeasure (p k) (S₀ k) (ρ k (S₀ k))).real {ω | T k ω = 0} ≤
          Real.exp (-(1 / 432 : ℝ) * (M k : ℝ) ^ 3) := by
      intro k
      have hMk := hM_pos k
      have hMr : (10 : ℝ) ≤ (M k : ℝ) := by exact_mod_cast hM10 k
      let ρ₀ : ℝ := 1 + 1 / (M k : ℝ)
      let δ₁ : ℝ := 1 / (2 * (M k : ℝ) + 2)
      have hρ₀_pos : 0 < ρ₀ := by dsimp [ρ₀]; positivity
      have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
      have hδ₁_lt1 : δ₁ < 1 := by dsimp [δ₁]; rw [div_lt_one (by positivity)]; linarith
      have h1δ_id : (1 - δ₁) * ρ₀ = (1 + ρ₀) / 2 := by
        dsimp [δ₁, ρ₀]; field_simp [hMk.ne']; ring
      have hcompl : {ω | T k ω = 0}ᶜ ⊆
          {ω | subEdgeCount (S₀ k) ω ≤ (1 - δ₁) * (ρ₀ * nullExpectedEdges (p k) (S₀ k))} := by
        intro ω hω
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, T] at hω ⊢
        split_ifs at hω with hcond
        · rw [← mul_assoc, h1δ_id]; exact hcond
        · exact absurd rfl hω
      rw [← probReal_compl_eq_one_sub MeasurableSet.of_discrete]
      have hρ_le1 : ∀ e ∈ subHyperedges 3 (S₀ k), ρ k (S₀ k) * (p k e : ℝ) ≤ 1 := by
        intro e _
        dsimp [ρ, p, c]
        have : (M k : ℝ) + 1 ≤ (M k : ℝ) ^ 2 := by nlinarith [hMr]
        have heq : (1 + 1 / (M k : ℝ)) * (1 / (M k : ℝ)) =
            ((M k : ℝ) + 1) / (M k : ℝ) ^ 2 := by field_simp [hMk.ne']
        rw [heq, div_le_one (by positivity)]; exact this
      have hcher := (measureReal_mono hcompl).trans
        (plantedMeasure_real_subEdgeCount_le_one_sub_mul_le_exp_klRate (p k)
          (Subset.rfl : S₀ k ⊆ S₀ k) hρ₀_pos.le hρ_le1 hδ₁_pos.le hδ₁_lt1)
      refine hcher.trans (Real.exp_le_exp.mpr ?_)
      have hkl_ge : δ₁ ^ 2 / 2 ≤ klRate (-δ₁) := sq_div_two_le_klRate_neg hδ₁_pos.le hδ₁_lt1
      have hδ₁_ge : 1 / (3 * (M k : ℝ)) ≤ δ₁ := by
        dsimp only [δ₁]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hprod : (1 / 432 : ℝ) * (M k : ℝ) ^ 3 ≤
          ρ₀ * nullExpectedEdges (p k) (S₀ k) * klRate (-δ₁) := by
        have hδ_sq : 1 / (9 * (M k : ℝ) ^ 2) ≤ δ₁ ^ 2 := by
          calc 1 / (9 * (M k : ℝ) ^ 2) = (1 / (3 * (M k : ℝ))) ^ 2 := by ring
            _ ≤ δ₁ ^ 2 := pow_le_pow_left₀ (by positivity) hδ₁_ge 2
        have hkl_ge' : 1 / (18 * (M k : ℝ) ^ 2) ≤ klRate (-δ₁) := by
          have hdiv := div_le_div_of_nonneg_right hδ_sq (by norm_num : (0 : ℝ) ≤ 2)
          have heq : 1 / (9 * (M k : ℝ) ^ 2) / 2 = 1 / (18 * (M k : ℝ) ^ 2) := by ring
          exact (heq ▸ hdiv).trans hkl_ge
        have hρ_ge1 : 1 ≤ ρ₀ := by
          dsimp [ρ₀]; linarith [show (0 : ℝ) ≤ 1 / (M k : ℝ) by positivity]
        have hμ_ge' : (1 / 24 : ℝ) * (M k : ℝ) ^ 5 ≤ ρ₀ * nullExpectedEdges (p k) (S₀ k) :=
          (hμ₀_ge k).trans (le_mul_of_one_le_left (nullExpectedEdges_nonneg _ _) hρ_ge1)
        have h1 : (1 / 24 : ℝ) * (M k : ℝ) ^ 5 * (1 / (18 * (M k : ℝ) ^ 2)) =
            (1 / 432 : ℝ) * (M k : ℝ) ^ 3 := by field_simp [hMk.ne']; ring
        have h2 := mul_le_mul hμ_ge' hkl_ge'
          (div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ 18 * (M k : ℝ) ^ 2))
          (mul_nonneg (zero_le_one.trans hρ_ge1) (nullExpectedEdges_nonneg _ _))
        linarith only [h1, h2]
      linarith only [hprod]
    have hexp_tend :
        Tendsto (fun k ↦ Real.exp (-(1 / 432 : ℝ) * (M k : ℝ) ^ 3)) atTop (nhds 0) := by
      have hpow : Tendsto (fun k ↦ (M k : ℝ) ^ 3) atTop atTop :=
        (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hM_top
      have hneg : Tendsto (fun k ↦ -(1 / 432 : ℝ) * (M k : ℝ) ^ 3) atTop atBot := by
        have h1 : Tendsto (fun k ↦ -((1 / 432 : ℝ) * (M k : ℝ) ^ 3)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (hpow.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 432))
        simpa only [neg_mul] using h1
      exact Real.tendsto_exp_atBot.comp hneg
    have hcomp_zero :
        Tendsto (fun k ↦
            1 - (plantedMeasure (p k) (S₀ k) (ρ k (S₀ k))).real {ω | T k ω = 0})
          atTop (nhds 0) :=
      squeeze_zero (fun k ↦ sub_nonneg.mpr measureReal_le_one) hbound hexp_tend
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcomp_zero
  have hmax_tend :
      Tendsto (fun k ↦ maxTypeIIError (p k) (n k) (ρ k) (T k)) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hplanted_tend tendsto_const_nhds ?_ ?_
    · intro k; dsimp only; rw [maxTypeIIError_def]
      refine le_csSup ?_ ⟨S₀ k, hS₀_card k, rfl⟩
      exact ⟨1, by rintro _ ⟨S, _, rfl⟩; exact measureReal_le_one⟩
    · intro k; exact maxTypeIIError_le_one _ _ _ _
  have hrisk_tend : Tendsto (fun k ↦ testRisk (p k) (n k) (ρ k) (T k)) atTop (nhds 2) := by
    simpa only [testRisk_def, show (1 : ℝ) + 1 = 2 by norm_num] using hnull_tend.add hmax_tend
  refine ⟨N, n, p, ρ, T, fun k _ ↦ ⟨by dsimp [p, c]; positivity, ?_⟩, fun k _ ↦ ?_,
    hScen2, hSparse, hInd, hT_bin, hrisk_tend, fun hpow ↦ ?_⟩
  · dsimp [p, c]; rw [div_lt_one (hM_pos k)]
    have hMr : (10 : ℝ) ≤ (M k : ℝ) := by exact_mod_cast hM10 k
    linarith
  · dsimp [ρ]; linarith [show (0 : ℝ) < 1 / (M k : ℝ) by positivity]
  · rw [isAsymptoticallyPowerless_iff] at hpow
    have heq : (1 : ℝ) = 2 := tendsto_nhds_unique hpow hrisk_tend
    norm_num at heq

end Theorem1Counterexample

end Papers.arxiv_2104_04047
