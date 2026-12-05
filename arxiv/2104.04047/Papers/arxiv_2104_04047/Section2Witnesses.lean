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

public import Papers.arxiv_2104_04047.Indistinguishability

import Mathlib.Data.Nat.Choose.Bounds

/-!
# Section 2 Non-Vacuity Witnesses (`m = 3`)

This module provides concrete $3$-uniform intended-domain non-vacuity witnesses jointly
satisfying `SparsityCondition`, `IndistinguishabilityCondition (1 / 2)`, and either `Scenario2`
(`exists_thm1_indistinguishable_model_m3`) or `Scenario1`
(`exists_thm1_indistinguishable_scenario1_model_m3`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory unitInterval ENNReal NNReal

namespace Papers.arxiv_2104_04047

section Section2Witnesses

private lemma log_two_ge_half_w : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h; linarith

/-- **Intended-domain non-vacuity witness for $m = 3$ under Scenario 2**:
there exist a 3-uniform hypergraph model sequence with $p_k(e) \in (0, 1)$ and $\rho_k(S) > 1$
satisfying `Scenario2`, `SparsityCondition`, and `IndistinguishabilityCondition` with
$\varepsilon = 1 / 2$. -/
theorem exists_thm1_indistinguishable_model_m3 :
    ∃ (N n : ℕ → ℕ) (p : ∀ k, Hyperedge 3 (N k) → unitInterval)
      (ρ : ∀ k, Finset (Fin (N k)) → ℝ),
      (∀ k e, 0 < (p k e : ℝ) ∧ (p k e : ℝ) < 1) ∧
      (∀ k S, 1 < ρ k S) ∧
      Scenario2 p n ∧ SparsityCondition p n ρ ∧ IndistinguishabilityCondition p n ρ (1 / 2) := by
  let n : ℕ → ℕ := fun k ↦ k + 3; let N : ℕ → ℕ := fun k ↦ 2 ^ ((k + 3) ^ 3)
  let c : ℕ → unitInterval := fun k ↦
    ⟨1 / ((k : ℝ) + 3), by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  let p : ∀ k, Hyperedge 3 (N k) → unitInterval := fun k _ ↦ c k
  let ρ : ∀ k, Finset (Fin (N k)) → ℝ := fun k _ ↦ 1 + 1 / ((k : ℝ) + 3) ^ 2
  have hn_top : Tendsto n atTop atTop := tendsto_add_atTop_nat 3
  have hN_top : Tendsto N atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
    ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp (tendsto_add_atTop_nat 3))
  have hnN_all : ∀ k : ℕ, 3 ≤ n k ∧ n k < N k := fun k ↦ ⟨by dsimp [n]; omega,
    (Nat.le_self_pow (by norm_num : 3 ≠ 0) (k + 3)).trans_lt Nat.lt_two_pow_self⟩
  have hlog_n_le : ∀ k : ℕ, Real.log (n k : ℝ) ≤ (k : ℝ) + 3 := fun k ↦ by
    have h1 :=
      Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (by dsimp [n]; omega) : (0 : ℝ) < (n k : ℝ))
    have h2 : (n k : ℝ) = (k : ℝ) + 3 := (by dsimp [n]; push_cast; ring); linarith
  have hlog_N_ge : ∀ k : ℕ, (1 / 2 : ℝ) * ((k : ℝ) + 3) ^ 3 ≤ Real.log (N k : ℝ) := fun k ↦ by
    have h1 : Real.log (N k : ℝ) = ((k : ℝ) + 3) ^ 3 * Real.log 2 := by
      dsimp [N]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    rw [h1]; nlinarith [log_two_ge_half_w, show (0 : ℝ) ≤ ((k : ℝ) + 3) ^ 3 by positivity]
  have hlog_Nn_ge : ∀ k : ℕ, (1 / 4 : ℝ) * ((k : ℝ) + 3) ^ 3 ≤ Real.log ((N k : ℝ) / (n k : ℝ)) :=
    fun k ↦ by
      have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by dsimp [n]; omega)
      have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by have := (hnN_all k).2; omega)
      rw [Real.log_div hN_pos.ne' hn_pos.ne']
      nlinarith [hlog_N_ge k, hlog_n_le k, sq_nonneg (k : ℝ)]
  have hrat_tend : Tendsto (fun k ↦ Real.log (n k : ℝ) / Real.log (N k : ℝ)) atTop (nhds 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 3) ^ 2) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop))
    refine squeeze_zero (fun k ↦ div_nonneg (Real.log_nonneg (by
        have : 1 ≤ n k := (by dsimp [n]; omega)
        exact_mod_cast this)) (by
        linarith [hlog_N_ge k, show (0 : ℝ) ≤ ((k : ℝ) + 3) ^ 3 by positivity]))
      (fun k ↦ (div_le_div₀ (by positivity) (hlog_n_le k) (by positivity) (hlog_N_ge k)).trans_eq
        (by have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
            field_simp [hk3.ne'])) h0
  have hScen2 : Scenario2 p n := by
    rw [scenario2_def]
    refine ⟨by norm_num, hn_top, hN_top, Eventually.of_forall hnN_all, hrat_tend, fun η hη ↦ ?_⟩
    filter_upwards [eventually_ge_atTop ⌈4 / η⌉₊] with k hk S hS
    have hμS : edgeRate (p k) S = 1 / ((k : ℝ) + 3) :=
      edgeRate_const (c k) (by have := (hnN_all k).1; omega)
    have hk3 : (0 : ℝ) < (k : ℝ) + 3 := (by positivity)
    have h1 : 4 / η ≤ (k : ℝ) + 3 :=
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk)).trans (by linarith)
    refine ⟨by rw [hμS]; positivity, ?_⟩
    have hden :
        (1 / 4 : ℝ) * ((k : ℝ) + 3) ^ 2 ≤ edgeRate (p k) S * Real.log ((N k : ℝ) / (n k : ℝ)) := by
      rw [hμS]
      have h2 := mul_le_mul_of_nonneg_left (hlog_Nn_ge k)
        (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 3))
      linarith [show (1 / ((k : ℝ) + 3)) * ((1 / 4 : ℝ) * ((k : ℝ) + 3) ^ 3) =
        (1 / 4 : ℝ) * ((k : ℝ) + 3) ^ 2 by field_simp [hk3.ne']]
    calc Real.log (n k : ℝ) / (edgeRate (p k) S * Real.log ((N k : ℝ) / (n k : ℝ))) ≤
          ((k : ℝ) + 3) / ((1 / 4 : ℝ) * ((k : ℝ) + 3) ^ 2) :=
          div_le_div₀ (by positivity) (hlog_n_le k) (by positivity) hden
      _ = 4 / ((k : ℝ) + 3) := by field_simp [hk3.ne']
      _ ≤ η := (div_le_iff₀ hk3).mpr (by have := (div_le_iff₀ hη).mp h1; linarith)
  have hSparse : SparsityCondition p n ρ := by
    rw [sparsityCondition_iff]
    intro η hη
    filter_upwards [eventually_ge_atTop ⌈4 / η⌉₊] with k hk S _ e _
    have hk3 : (0 : ℝ) < (k : ℝ) + 3 := (by positivity)
    have hρ_le2 : ρ k S ≤ 2 := by
      dsimp [ρ]
      linarith [div_le_one_of_le₀ (by nlinarith : (1 : ℝ) ≤ ((k : ℝ) + 3) ^ 2) (by positivity)]
    have hρ2 : (ρ k S) ^ 2 ≤ 4 := by
      calc (ρ k S) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by dsimp [ρ]; positivity) hρ_le2 2
        _ = 4 := (by norm_num)
    have h1 : 4 / η ≤ (k : ℝ) + 3 :=
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk)).trans (by linarith)
    calc (ρ k S) ^ 2 * (p k e : ℝ) ≤ 4 * (1 / ((k : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_right hρ2 (by positivity)
      _ = 4 / ((k : ℝ) + 3) := by ring
      _ ≤ η := (div_le_iff₀ hk3).mpr (by have := (div_le_iff₀ hη).mp h1; linarith)
  have hInd : IndistinguishabilityCondition p n ρ (1 / 2) := by
    rw [indistinguishabilityCondition_iff]
    refine ⟨by norm_num, by norm_num, Eventually.of_forall fun k S hS ↦ ⟨?_, fun D hDS ↦ ?_⟩⟩
    · dsimp [ρ]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 3) ^ 2 by positivity]
    · by_cases h3 : 3 ≤ D.card
      · have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
        have hD_le_n : D.card ≤ n k := hS ▸ Finset.card_le_card hDS
        have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by dsimp [n]; omega)
        have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by have := (hnN_all k).2; omega)
        have hch_div : (D.card.choose 3 : ℝ) / (D.card : ℝ) ≤ ((k : ℝ) + 3) ^ 2 := by
          have hch : (D.card.choose 3 : ℝ) ≤ (D.card : ℝ) ^ 3 := by
            exact_mod_cast Nat.choose_le_pow D.card 3
          have h1 : (D.card.choose 3 : ℝ) / (D.card : ℝ) ≤ (D.card : ℝ) ^ 2 :=
            (div_le_iff₀ hD_pos).mpr
              (by linarith [show (D.card : ℝ) ^ 2 * (D.card : ℝ) = (D.card : ℝ) ^ 3 by ring])
          have h2 : (D.card : ℝ) ≤ (k : ℝ) + 3 := by
            have : (D.card : ℝ) ≤ (n k : ℝ) := Nat.cast_le.mpr hD_le_n
            dsimp [n] at this; push_cast at this; exact this
          exact h1.trans (pow_le_pow_left₀ hD_pos.le h2 2)
        have hkl_nn : 0 ≤ klRate (ρ k S - 1) := by
          dsimp [ρ]; rw [add_sub_cancel_left]; exact klRate_nonneg (by positivity)
        have hkl_le : klRate (ρ k S - 1) ≤ (1 / ((k : ℝ) + 3) ^ 2) ^ 2 := by
          dsimp [ρ]; rw [add_sub_cancel_left]; exact klRate_le_sq (by positivity)
        have hlog_ge1 : 1 ≤ Real.log ((N k : ℝ) / (D.card : ℝ)) := by
          have h1 : Real.log ((N k : ℝ) / (n k : ℝ)) ≤ Real.log ((N k : ℝ) / (D.card : ℝ)) :=
            Real.log_le_log (div_pos hN_pos hn_pos) (div_le_div_of_nonneg_left hN_pos.le hD_pos
              (Nat.cast_le.mpr hD_le_n))
          have h2 : (1 : ℝ) ≤ (1 / 4 : ℝ) * ((k : ℝ) + 3) ^ 3 := (by nlinarith [sq_nonneg (k : ℝ)])
          exact (h2.trans (hlog_Nn_ge k)).trans h1
        have hfac2 : edgeRate (p k) D * klRate (ρ k S - 1) / Real.log ((N k : ℝ) / (D.card : ℝ)) ≤
            (1 / ((k : ℝ) + 3) ^ 2) ^ 2 := by
          calc edgeRate (p k) D * klRate (ρ k S - 1) / Real.log ((N k : ℝ) / (D.card : ℝ)) ≤
                (1 * (1 / ((k : ℝ) + 3) ^ 2) ^ 2) / 1 :=
                div_le_div₀ (by positivity) (mul_le_mul (edgeRate_le_one (p k) D) hkl_le
                  hkl_nn zero_le_one) zero_lt_one hlog_ge1
            _ = (1 / ((k : ℝ) + 3) ^ 2) ^ 2 := (by ring)
        calc ((D.card.choose 3 : ℝ) / (D.card : ℝ)) *
              (edgeRate (p k) D * klRate (ρ k S - 1) / Real.log ((N k : ℝ) / (D.card : ℝ))) ≤
            ((k : ℝ) + 3) ^ 2 * (1 / ((k : ℝ) + 3) ^ 2) ^ 2 :=
            mul_le_mul hch_div hfac2 (div_nonneg (mul_nonneg (edgeRate_nonneg _ _) hkl_nn)
              (zero_le_one.trans hlog_ge1)) (by positivity)
          _ = 1 / ((k : ℝ) + 3) ^ 2 := by field_simp [hk3.ne']
          _ ≤ 1 - 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (k : ℝ)])
      · push Not at h3
        rw [Nat.choose_eq_zero_of_lt h3, Nat.cast_zero, zero_div, zero_mul]; norm_num
  refine ⟨N, n, p, ρ, fun k _ ↦ ⟨by dsimp [p, c]; positivity, (div_lt_one (by positivity)).mpr
      (by linarith)⟩, fun k _ ↦ by
      dsimp [ρ]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 3) ^ 2 by positivity],
    hScen2, hSparse, hInd⟩

private lemma choose_3_ge_cube_div_24_w {x : ℕ} (hx : 10 ≤ x) :
    (x : ℝ) ^ 3 / 24 ≤ (x.choose 3 : ℝ) := by
  have hdf := Nat.descFactorial_eq_factorial_mul_choose x 3
  have hfact : (3 : ℕ).factorial = 6 := by decide
  rw [hfact] at hdf
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at hdf
  have hcast : 6 * (x.choose 3 : ℝ) = ((x : ℝ) - 2) * (((x : ℝ) - 1) * (x : ℝ)) := by
    have h1 : (6 * x.choose 3 : ℕ) = (x - 2) * ((x - 1) * x) := hdf.symm
    have h2 := congrArg (Nat.cast (R := ℝ)) h1
    push_cast [Nat.cast_sub (by omega : 2 ≤ x), Nat.cast_sub (by omega : 1 ≤ x)] at h2
    exact h2
  have hx1 : (x : ℝ) ≤ 2 * ((x : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 2 ≤ x)
    linarith
  have hx2 : (x : ℝ) ≤ 2 * ((x : ℝ) - 2) := by
    have : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 4 ≤ x)
    linarith
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  nlinarith [mul_le_mul hx1 (mul_le_mul hx2 le_rfl hx0 (by linarith)) (by positivity) (by linarith)]

private lemma choose_3_div_card_le_sq_w (d : ℕ) : (d.choose 3 : ℝ) / (d : ℝ) ≤ (d : ℝ) ^ 2 := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hch : (d.choose 3 : ℝ) ≤ (d : ℝ) ^ 3 := by exact_mod_cast Nat.choose_le_pow d 3
    rw [div_le_iff₀ hd_pos]
    linarith [show (d : ℝ) ^ 2 * (d : ℝ) = (d : ℝ) ^ 3 by ring]

private lemma scen1_witness_log_M_ge (k : ℕ) :
    (1 / 2 : ℝ) * ((k : ℝ) + 10) ^ 2 ≤ Real.log ((2 ^ ((k + 10) ^ 2) : ℕ) : ℝ) := by
  have h1 : Real.log ((2 ^ ((k + 10) ^ 2) : ℕ) : ℝ) = ((k : ℝ) + 10) ^ 2 * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  rw [h1]
  have := mul_le_mul_of_nonneg_left log_two_ge_half_w
    (by positivity : 0 ≤ ((k : ℝ) + 10) ^ 2)
  linarith

private lemma scen1_witness_het {M : ℕ → ℕ}
    (hM_ge : ∀ k, 2 ^ 100 ≤ M k)
    (hM_log : ∀ k : ℕ, (1 / 2 : ℝ) * ((k : ℝ) + 10) ^ 2 ≤ Real.log (M k : ℝ))
    (δ : ℝ) (hδ : δ = 1 / 8) :
    let N : ℕ → ℕ := fun k ↦ (M k) ^ 8
    let n : ℕ → ℕ := fun k ↦ 2 * (M k) ^ 3
    let γ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 10)
    let c : ℕ → unitInterval := fun k ↦
      ⟨1 / (M k : ℝ) ^ 4,
        div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) 4),
        (div_le_one (pow_pos (Nat.cast_pos.mpr (by have := hM_ge k; omega)) 4)).mpr
          (by exact_mod_cast Nat.one_le_pow 4 _ (by have := hM_ge k; omega))⟩
    let p : ∀ k, Hyperedge 3 (N k) → unitInterval := fun k _ ↦ c k
    ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k → ∀ D ⊆ S,
      (D.card : ℝ) < (n k : ℝ) / ((N k : ℝ) / (n k : ℝ)) ^ (γ k) →
      ((D.card.choose 3 : ℝ) * (S.card : ℝ)) / ((S.card.choose 3 : ℝ) * (D.card : ℝ)) *
        (edgeRate (p k) D / edgeRate (p k) S) ≤ δ := by
  intro N n γ c p
  have hM_rge : ∀ k, (1024 : ℝ) ≤ (M k : ℝ) := fun k ↦ by
    exact_mod_cast (by decide : 1024 ≤ 2 ^ 100).trans (hM_ge k)
  have hM_pos : ∀ k, (0 : ℝ) < (M k : ℝ) := fun k ↦ by linarith [hM_rge k]
  have hn_cast : ∀ k, (n k : ℝ) = 2 * (M k : ℝ) ^ 3 := fun k ↦ by dsimp [n]; push_cast; ring
  have hN_cast : ∀ k, (N k : ℝ) = (M k : ℝ) ^ 8 := fun k ↦ by dsimp [N]; push_cast; ring
  have hNn_ge : ∀ k, (M k : ℝ) ^ 4 ≤ (N k : ℝ) / (n k : ℝ) := fun k ↦ by
    have hMk := hM_pos k; have hMr := hM_rge k
    rw [hn_cast k, hN_cast k, le_div_iff₀ (by positivity)]
    have h2M : (2 : ℝ) ≤ (M k : ℝ) := by linarith
    calc (M k : ℝ) ^ 4 * (2 * (M k : ℝ) ^ 3) = 2 * (M k : ℝ) ^ 7 := by ring
      _ ≤ (M k : ℝ) * (M k : ℝ) ^ 7 := mul_le_mul_of_nonneg_right h2M (by positivity)
      _ = (M k : ℝ) ^ 8 := by ring
  have hlog_Nn_ge : ∀ k, 4 * Real.log (M k : ℝ) ≤ Real.log ((N k : ℝ) / (n k : ℝ)) := fun k ↦ by
    have h1 := Real.log_le_log (pow_pos (hM_pos k) 4) (hNn_ge k)
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hM_log_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ) + 10) atTop atTop :=
    tendsto_atTop_add_const_right _ 10 tendsto_natCast_atTop_atTop
  have hexp_Nn_top :
      Tendsto (fun k ↦ ((N k : ℝ) / (n k : ℝ)) ^ (γ k)) atTop atTop := by
    refine tendsto_atTop_mono' atTop (Eventually.of_forall fun k ↦ ?_)
      (Real.tendsto_exp_atTop.comp (hM_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    have hk10 : (0 : ℝ) < (k : ℝ) + 10 := by positivity
    have hMk := hM_pos k
    have hNn_pos : 0 < (N k : ℝ) / (n k : ℝ) := lt_of_lt_of_le (pow_pos hMk 4) (hNn_ge k)
    have harg : 2 * ((k : ℝ) + 10) ≤ γ k * Real.log ((N k : ℝ) / (n k : ℝ)) := by
      have h1 : 2 * ((k : ℝ) + 10) ^ 2 ≤ 4 * Real.log (M k : ℝ) := by
        linarith [hM_log k]
      have h2 := h1.trans (hlog_Nn_ge k)
      calc 2 * ((k : ℝ) + 10) = (1 / ((k : ℝ) + 10)) * (2 * ((k : ℝ) + 10) ^ 2) := by
            field_simp [hk10.ne']
        _ ≤ γ k * Real.log ((N k : ℝ) / (n k : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    change Real.exp (2 * ((k : ℝ) + 10)) ≤ ((N k : ℝ) / (n k : ℝ)) ^ (γ k)
    rw [Real.rpow_def_of_pos hNn_pos, mul_comm _ (γ k)]
    exact Real.exp_le_exp.mpr harg
  filter_upwards [hexp_Nn_top.eventually_ge_atTop 20] with k hPow20 S hS D _ hDlt
  by_cases hD3 : 3 ≤ D.card
  · have hμD : edgeRate (p k) D = (c k : ℝ) := edgeRate_const (c k) hD3
    have hS3 : 3 ≤ S.card := by
      rw [hS]; dsimp [n]
      have : 1024 ≤ (M k) ^ 3 :=
        ((by decide : 1024 ≤ 2 ^ 100).trans (hM_ge k)).trans (Nat.le_self_pow (by decide) _)
      omega
    have hμS : edgeRate (p k) S = (c k : ℝ) := edgeRate_const (c k) hS3
    have hc_pos : (0 : ℝ) < (c k : ℝ) := by
      have hMk := hM_pos k; dsimp [c]; positivity
    rw [hμD, hμS, div_self hc_pos.ne', mul_one, hS]
    have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnum : (D.card.choose 3 : ℝ) / (D.card : ℝ) ≤ (D.card : ℝ) ^ 2 :=
      choose_3_div_card_le_sq_w D.card
    have hn10 : 10 ≤ n k := by
      have h100 : 10 ≤ 2 ^ 100 := by decide
      dsimp [n]
      exact (h100.trans (hM_ge k)).trans
        ((Nat.le_self_pow (by decide : 3 ≠ 0) (M k)).trans (Nat.le_mul_of_pos_left _ (by decide)))
    have hden : (n k : ℝ) ^ 2 / 24 ≤ ((n k).choose 3 : ℝ) / (n k : ℝ) := by
      have hch := choose_3_ge_cube_div_24_w hn10
      rw [le_div_iff₀ hn_pos]
      linarith [show (n k : ℝ) ^ 2 / 24 * (n k : ℝ) = (n k : ℝ) ^ 3 / 24 by ring]
    have hD_lt_n20 : (D.card : ℝ) ≤ (n k : ℝ) / 20 :=
      hDlt.le.trans (div_le_div_of_nonneg_left hn_pos.le (by norm_num) hPow20)
    have hdiv_eq :
        ((D.card.choose 3 : ℝ) * (n k : ℝ)) / (((n k).choose 3 : ℝ) * (D.card : ℝ)) =
          ((D.card.choose 3 : ℝ) / (D.card : ℝ)) / (((n k).choose 3 : ℝ) / (n k : ℝ)) := by
      field_simp [hD_pos.ne', hn_pos.ne']
    rw [hdiv_eq]
    calc ((D.card.choose 3 : ℝ) / (D.card : ℝ)) / (((n k).choose 3 : ℝ) / (n k : ℝ))
        ≤ (D.card : ℝ) ^ 2 / ((n k : ℝ) ^ 2 / 24) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ ≤ ((n k : ℝ) / 20) ^ 2 / ((n k : ℝ) ^ 2 / 24) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hD_pos.le hD_lt_n20 2) (by positivity)
      _ = 24 / 400 := by field_simp [hn_pos.ne']; ring
      _ ≤ δ := by norm_num [hδ]
  · push Not at hD3; rw [Nat.choose_eq_zero_of_lt hD3, Nat.cast_zero, zero_mul, zero_div,
      zero_mul]; norm_num [hδ]

private lemma scen1_witness_sig_and_ind {M : ℕ → ℕ}
    (hM_ge : ∀ k, 2 ^ 100 ≤ M k)
    (hM_log : ∀ k : ℕ, (1 / 2 : ℝ) * ((k : ℝ) + 10) ^ 2 ≤ Real.log (M k : ℝ))
    (hM_top : Tendsto M atTop atTop) :
    let N : ℕ → ℕ := fun k ↦ (M k) ^ 8
    let n : ℕ → ℕ := fun k ↦ 2 * (M k) ^ 3
    let c : ℕ → unitInterval := fun k ↦
      ⟨1 / (M k : ℝ) ^ 4,
        div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) 4),
        (div_le_one (pow_pos (Nat.cast_pos.mpr (by have := hM_ge k; omega)) 4)).mpr
          (by exact_mod_cast Nat.one_le_pow 4 _ (by have := hM_ge k; omega))⟩
    let p : ∀ k, Hyperedge 3 (N k) → unitInterval := fun k _ ↦ c k
    let ρ : ∀ k, Finset (Fin (N k)) → ℝ := fun k _ ↦ 1 + 1 / (M k : ℝ) ^ 2
    (∀ η > (0 : ℝ), ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k →
      0 < edgeRate (p k) S ∧
      (n k : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ)) /
        (((n k).choose 3 : ℝ) * edgeRate (p k) S) ≤ η) ∧
    IndistinguishabilityCondition p n ρ (1 / 2) := by
  intro N n c p ρ
  have hM_rge : ∀ k, (1024 : ℝ) ≤ (M k : ℝ) := fun k ↦ by
    exact_mod_cast (by decide : 1024 ≤ 2 ^ 100).trans (hM_ge k)
  have hM_pos : ∀ k, (0 : ℝ) < (M k : ℝ) := fun k ↦ by linarith [hM_rge k]
  have hn_cast : ∀ k, (n k : ℝ) = 2 * (M k : ℝ) ^ 3 := fun k ↦ by dsimp [n]; push_cast; ring
  have hN_cast : ∀ k, (N k : ℝ) = (M k : ℝ) ^ 8 := fun k ↦ by dsimp [N]; push_cast; ring
  have hmn_all : ∀ k, 3 ≤ n k ∧ n k < N k := fun k ↦ by
    have h100 : 1024 ≤ M k := (by decide : 1024 ≤ 2 ^ 100).trans (hM_ge k)
    have hn3 : 3 ≤ n k := by
      dsimp [n]
      have hMp3 : 1024 ≤ (M k) ^ 3 := h100.trans (Nat.le_self_pow (by decide) _)
      omega
    refine ⟨hn3, ?_⟩
    dsimp [n, N]
    have h2 : 2 < (M k) ^ 5 := (by omega : 2 < M k).trans_le (Nat.le_self_pow (by decide) _)
    calc 2 * (M k) ^ 3 < (M k) ^ 5 * (M k) ^ 3 := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      _ = (M k) ^ 8 := by ring
  have hNn_ge : ∀ k, (M k : ℝ) ^ 4 ≤ (N k : ℝ) / (n k : ℝ) := fun k ↦ by
    have hMk := hM_pos k; have hMr := hM_rge k
    rw [hn_cast k, hN_cast k, le_div_iff₀ (by positivity)]
    have h2M : (2 : ℝ) ≤ (M k : ℝ) := by linarith
    calc (M k : ℝ) ^ 4 * (2 * (M k : ℝ) ^ 3) = 2 * (M k : ℝ) ^ 7 := by ring
      _ ≤ (M k : ℝ) * (M k : ℝ) ^ 7 := mul_le_mul_of_nonneg_right h2M (by positivity)
      _ = (M k : ℝ) ^ 8 := by ring
  have hlog_Nn_le : ∀ k, Real.log ((N k : ℝ) / (n k : ℝ)) ≤ 8 * Real.log (M k : ℝ) := fun k ↦ by
    have hMk := hM_pos k
    have hn_pos : (0 : ℝ) < (n k : ℝ) := by rw [hn_cast]; positivity
    have hdiv_le : (N k : ℝ) / (n k : ℝ) ≤ (M k : ℝ) ^ 8 := by
      rw [hN_cast k, div_le_iff₀ hn_pos]
      refine le_mul_of_one_le_right (by positivity) ?_
      rw [hn_cast]
      have hM1 : (1 : ℝ) ≤ (M k : ℝ) ^ 3 := one_le_pow₀ (by linarith [hM_rge k])
      linarith
    calc Real.log ((N k : ℝ) / (n k : ℝ)) ≤ Real.log ((M k : ℝ) ^ 8) :=
          Real.log_le_log (div_pos (by rw [hN_cast]; positivity) hn_pos) hdiv_le
      _ = 8 * Real.log (M k : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog_Nn_ge : ∀ k, 4 * Real.log (M k : ℝ) ≤ Real.log ((N k : ℝ) / (n k : ℝ)) := fun k ↦ by
    have h1 := Real.log_le_log (pow_pos (hM_pos k) 4) (hNn_ge k)
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  refine ⟨fun η hη ↦ ?_, ?_⟩
  · have hM_tend : Tendsto (fun k ↦ (1 : ℝ) / (M k : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hM_top)
    filter_upwards [hM_tend.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < η / 384))] with k
      hk S hS
    have hMk := hM_pos k
    have hS3 : 3 ≤ S.card := by rw [hS]; exact (hmn_all k).1
    have hμS : edgeRate (p k) S = 1 / (M k : ℝ) ^ 4 := edgeRate_const (c k) hS3
    refine ⟨by rw [hμS]; positivity, ?_⟩
    have hn10 : 10 ≤ n k := by
      have h100 : 10 ≤ 2 ^ 100 := by decide
      dsimp [n]
      exact (h100.trans (hM_ge k)).trans
        ((Nat.le_self_pow (by decide : 3 ≠ 0) (M k)).trans (Nat.le_mul_of_pos_left _ (by decide)))
    have hch_ge : (M k : ℝ) ^ 9 / 3 ≤ ((n k).choose 3 : ℝ) := by
      have h1 := choose_3_ge_cube_div_24_w hn10
      have h2 : (M k : ℝ) ^ 9 / 3 = (n k : ℝ) ^ 3 / 24 := by rw [hn_cast k]; ring
      exact h2 ▸ h1
    have hden_ge : (M k : ℝ) ^ 5 / 3 ≤ ((n k).choose 3 : ℝ) * edgeRate (p k) S := by
      rw [hμS]
      have h1 := mul_le_mul_of_nonneg_right hch_ge (by positivity : 0 ≤ 1 / (M k : ℝ) ^ 4)
      have h2 : (M k : ℝ) ^ 9 / 3 * (1 / (M k : ℝ) ^ 4) = (M k : ℝ) ^ 5 / 3 := by
        field_simp [hMk.ne']
      exact h2 ▸ h1
    have hlogM_le : Real.log (M k : ℝ) ≤ (M k : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hMk]
    have hnum_le : (n k : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ)) ≤ 16 * (M k : ℝ) ^ 4 := by
      have h1 : Real.log ((N k : ℝ) / (n k : ℝ)) ≤ 8 * (M k : ℝ) :=
        (hlog_Nn_le k).trans (mul_le_mul_of_nonneg_left hlogM_le (by norm_num))
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (n k))
      rw [hn_cast k] at h2 ⊢
      linarith only [h2, show 2 * (M k : ℝ) ^ 3 * (8 * (M k : ℝ)) = 16 * (M k : ℝ) ^ 4 by ring]
    calc (n k : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ)) / (((n k).choose 3 : ℝ) * edgeRate (p k) S)
        ≤ (16 * (M k : ℝ) ^ 4) / ((M k : ℝ) ^ 5 / 3) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = 48 / (M k : ℝ) := by field_simp [hMk.ne']; ring
      _ ≤ η := by
          have : 1 / (M k : ℝ) ≤ η / 384 := hk
          linarith [show (48 : ℝ) / (M k : ℝ) = 48 * (1 / (M k : ℝ)) by ring]
  · rw [indistinguishabilityCondition_iff]
    refine ⟨by norm_num, by norm_num, Eventually.of_forall fun k S hS ↦ ⟨?_, fun D hDS ↦ ?_⟩⟩
    · have hMk := hM_pos k; dsimp [ρ]; linarith [show (0 : ℝ) < 1 / (M k : ℝ) ^ 2 by positivity]
    · by_cases h3 : 3 ≤ D.card
      · have hMk := hM_pos k; have hMr := hM_rge k
        have hD_le_n : D.card ≤ n k := hS ▸ Finset.card_le_card hDS
        have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by have := (hmn_all k).1; omega)
        have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by have := (hmn_all k).2; omega)
        have hch_div : (D.card.choose 3 : ℝ) / (D.card : ℝ) ≤ 4 * (M k : ℝ) ^ 6 := by
          have h1 := choose_3_div_card_le_sq_w D.card
          have h2 : (D.card : ℝ) ≤ 2 * (M k : ℝ) ^ 3 := by
            have := Nat.cast_le (α := ℝ).mpr hD_le_n; rwa [hn_cast k] at this
          exact h1.trans ((pow_le_pow_left₀ hD_pos.le h2 2).trans_eq (by ring))
        have hkl_nn : 0 ≤ klRate (ρ k S - 1) := by
          dsimp [ρ]; rw [add_sub_cancel_left]; exact klRate_nonneg (by positivity)
        have hkl_le : klRate (ρ k S - 1) ≤ 1 / (M k : ℝ) ^ 4 := by
          dsimp [ρ]; rw [add_sub_cancel_left]
          exact (klRate_le_sq (by positivity)).trans_eq (by ring)
        have hlog_ge1 : 1 ≤ Real.log ((N k : ℝ) / (D.card : ℝ)) := by
          have h1 : Real.log ((N k : ℝ) / (n k : ℝ)) ≤ Real.log ((N k : ℝ) / (D.card : ℝ)) :=
            Real.log_le_log (div_pos hN_pos hn_pos)
              (div_le_div_of_nonneg_left hN_pos.le hD_pos (Nat.cast_le.mpr hD_le_n))
          have hk_sq : (50 : ℝ) ≤ (1 / 2 : ℝ) * ((k : ℝ) + 10) ^ 2 := by
            have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            nlinarith
          have h2 : (1 : ℝ) ≤ 4 * Real.log (M k : ℝ) := by
            linarith [hM_log k, hk_sq]
          exact (h2.trans (hlog_Nn_ge k)).trans h1
        have hμ_eq : edgeRate (p k) D = 1 / (M k : ℝ) ^ 4 := edgeRate_const (c k) h3
        have hfac : edgeRate (p k) D * klRate (ρ k S - 1) / Real.log ((N k : ℝ) / (D.card : ℝ)) ≤
            1 / (M k : ℝ) ^ 8 := by
          rw [hμ_eq]
          have h1 : (1 / (M k : ℝ) ^ 4) * klRate (ρ k S - 1) ≤
              (1 / (M k : ℝ) ^ 4) * (1 / (M k : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left hkl_le (by positivity)
          have h2 : (1 / (M k : ℝ) ^ 4) * klRate (ρ k S - 1) / Real.log ((N k : ℝ) / (D.card : ℝ)) ≤
              ((1 / (M k : ℝ) ^ 4) * (1 / (M k : ℝ) ^ 4)) / 1 :=
            div_le_div₀ (by positivity) h1 zero_lt_one hlog_ge1
          exact h2.trans_eq (by ring)
        have hmul := mul_le_mul hch_div hfac
          (div_nonneg (mul_nonneg (edgeRate_nonneg _ _) hkl_nn) (zero_le_one.trans hlog_ge1))
          (by positivity)
        have hid : (4 * (M k : ℝ) ^ 6) * (1 / (M k : ℝ) ^ 8) = 4 / (M k : ℝ) ^ 2 := by
          field_simp [hMk.ne']
        have hM2 : (8 : ℝ) ≤ (M k : ℝ) ^ 2 := by nlinarith [hMr]
        have h4 : 4 / (M k : ℝ) ^ 2 ≤ 1 - 1 / 2 := by
          rw [div_le_iff₀ (pow_pos hMk 2)]; linarith
        exact hmul.trans (hid ▸ h4)
      · push Not at h3
        rw [Nat.choose_eq_zero_of_lt h3, Nat.cast_zero, zero_div, zero_mul]; norm_num

/-- **Intended-domain non-vacuity witness for $m = 3$ under Scenario 1**:
there exist a 3-uniform hypergraph model sequence with $p_k(e) \in (0, 1)$, $\rho_k(S) > 1$,
and big-$O$ growth constant $C = 2$ (specifically $n_k = 2 M_k^3 = 2 N_k^{3/8}$ with $\delta = 1/8$,
$\gamma_k = 1 / (k + 10)$) jointly satisfying `Scenario1`, `SparsityCondition`, and
`IndistinguishabilityCondition (1 / 2)`. -/
theorem exists_thm1_indistinguishable_scenario1_model_m3 :
    ∃ (N n : ℕ → ℕ) (p : ∀ k, Hyperedge 3 (N k) → unitInterval)
      (ρ : ∀ k, Finset (Fin (N k)) → ℝ) (δ : ℝ) (γ : ℕ → ℝ),
      (∀ k e, 0 < (p k e : ℝ) ∧ (p k e : ℝ) < 1) ∧ (∀ k S, 1 < ρ k S) ∧
      Scenario1 p n δ γ ∧ SparsityCondition p n ρ ∧
        IndistinguishabilityCondition p n ρ (1 / 2) := by
  let M : ℕ → ℕ := fun k ↦ 2 ^ ((k + 10) ^ 2)
  let N : ℕ → ℕ := fun k ↦ (M k) ^ 8
  let n : ℕ → ℕ := fun k ↦ 2 * (M k) ^ 3
  let δ : ℝ := 1 / 8
  let γ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 10)
  have hM_ge : ∀ k, 2 ^ 100 ≤ M k := fun k ↦
    Nat.pow_le_pow_right (by decide)
      (calc 100 = 10 ^ 2 := by decide
        _ ≤ (k + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2)
  have hM_rge : ∀ k, (1024 : ℝ) ≤ (M k : ℝ) := fun k ↦ by
    exact_mod_cast (by decide : 1024 ≤ 2 ^ 100).trans (hM_ge k)
  have hM_pos : ∀ k, (0 : ℝ) < (M k : ℝ) := fun k ↦ by linarith [hM_rge k]
  let c : ℕ → unitInterval := fun k ↦
    ⟨1 / (M k : ℝ) ^ 4,
      div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) 4),
      (div_le_one (pow_pos (hM_pos k) 4)).mpr
        (by exact_mod_cast Nat.one_le_pow 4 _ (by have := hM_ge k; omega))⟩
  let p : ∀ k, Hyperedge 3 (N k) → unitInterval := fun k _ ↦ c k
  let ρ : ∀ k, Finset (Fin (N k)) → ℝ := fun k _ ↦ 1 + 1 / (M k : ℝ) ^ 2
  have hN_cast : ∀ k, (N k : ℝ) = (M k : ℝ) ^ 8 := fun k ↦ by dsimp [N]; push_cast; ring
  have hn_cast : ∀ k, (n k : ℝ) = 2 * (M k : ℝ) ^ 3 := fun k ↦ by dsimp [n]; push_cast; ring
  have hmn_all : ∀ k, 3 ≤ n k ∧ n k < N k := fun k ↦ by
    have h100 : 1024 ≤ M k := (by decide : 1024 ≤ 2 ^ 100).trans (hM_ge k)
    have hn3 : 3 ≤ n k := by
      dsimp [n]
      have hMp3 : 1024 ≤ (M k) ^ 3 := h100.trans (Nat.le_self_pow (by decide) _)
      omega
    refine ⟨hn3, ?_⟩
    dsimp [n, N]
    have h2 : 2 < (M k) ^ 5 := (by omega : 2 < M k).trans_le (Nat.le_self_pow (by decide) _)
    calc 2 * (M k) ^ 3 < (M k) ^ 5 * (M k) ^ 3 := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      _ = (M k) ^ 8 := by ring
  have hM_top : Tendsto M atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_add_atTop_nat 10))
  have hn_top : Tendsto n atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) hM_top
    dsimp [n]
    calc M k ≤ (M k) ^ 3 := Nat.le_self_pow (by decide) _
      _ ≤ 2 * (M k) ^ 3 := Nat.le_mul_of_pos_left _ (by decide)
  have hN_top : Tendsto N atTop atTop := (tendsto_pow_atTop (by decide : 8 ≠ 0)).comp hM_top
  have hγ_tend : Tendsto γ atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 10 tendsto_natCast_atTop_atTop)
  have hScale_pow : ∀ k, (n k : ℝ) ≤ 2 * (N k : ℝ) ^ (1 / 2 - δ) := fun k ↦ by
    have hexp : (N k : ℝ) ^ (1 / 2 - δ) = (M k : ℝ) ^ 3 := by
      rw [hN_cast k, ← Real.rpow_natCast (M k : ℝ) 8, ← Real.rpow_mul (hM_pos k).le]
      norm_num [δ]
    rw [hn_cast k, hexp]
  have hSparse : SparsityCondition p n ρ := by
    rw [sparsityCondition_iff]
    intro η hη
    have hM_tend : Tendsto (fun k ↦ (1 : ℝ) / (M k : ℝ) ^ 4) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp hM_top))
    filter_upwards [hM_tend.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < η / 4))] with k hk
      S _ e _
    have hMk := hM_pos k; have hMr := hM_rge k
    have hρ2 : (ρ k S) ^ 2 ≤ 4 := by
      have h1 : 1 / (M k : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact (by linarith : (1 : ℝ) ≤ M k).trans (le_self_pow₀ (by linarith) (by decide))
      have hρ_le2 : ρ k S ≤ 2 := by dsimp [ρ]; linarith
      exact (pow_le_pow_left₀ (by dsimp [ρ]; positivity) hρ_le2 2).trans (by norm_num)
    calc (ρ k S) ^ 2 * (p k e : ℝ) ≤ 4 * (1 / (M k : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right hρ2 (unitInterval.nonneg _)
      _ ≤ η := by linarith [hk]
  rcases scen1_witness_sig_and_ind hM_ge scen1_witness_log_M_ge hM_top with ⟨hSig, hInd⟩
  have hHet := scen1_witness_het hM_ge scen1_witness_log_M_ge δ rfl
  have hScen1 : Scenario1 p n δ γ := by
    rw [scenario1_def]
    exact ⟨by norm_num, by norm_num [δ], fun k ↦ by dsimp [γ]; positivity, hγ_tend, hn_top, hN_top,
      ⟨2, by norm_num, Eventually.of_forall fun k ↦ ⟨(hmn_all k).1, (hmn_all k).2, hScale_pow k⟩⟩,
      hHet, hSig⟩
  refine ⟨N, n, p, ρ, δ, γ, fun k _ ↦ ⟨by have := hM_pos k; dsimp [p, c]; positivity, ?_⟩,
    fun k _ ↦ ?_, hScen1, hSparse, hInd⟩
  · have hMk := hM_pos k
    dsimp [p, c]; rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by linarith [hM_rge k]) (by decide)
  · have hMk := hM_pos k
    dsimp [ρ]; linarith [show (0 : ℝ) < 1 / (M k : ℝ) ^ 2 by positivity]

end Section2Witnesses

end Papers.arxiv_2104_04047
