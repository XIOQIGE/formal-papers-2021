module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Bridged Hamiltonian
   Cycles in Sub-critical Random Geometric Graphs", arXiv:2112.05641,
   https://arxiv.org/abs/2112.05641. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05641.IsolatedBounds

/-!
# Main Result: Bridged Hamiltonian Cycles in Sub-critical RGGs (Theorem 1)

This module proves Theorem 1 (`thm_rob_rgg`, `(2.2)`–`(2.3)`) of Ganesan (`arXiv:2112.05641`):
- `thm_rob_rgg`: main finite-$n$ probability lower bound `(2.3)` for every `n ≥ 2` and every
  `r ≥ 0` satisfying `(2.2)` (`n r² = (1 / (4ε₁)) (log n + α log log n + ω_n)`). The proof handles
  general super-logarithmic `ω_n → ∞` by truncating `ω'_n := min (ω_n) (27 log n)` so that
  `θ_n(ω') ≤ D₂ log n` holds cleanly and `(2.3)` follows from `measureReal_hnEvent_ge_pow_ten`,
  `measureReal_hnEvent_le_bridgedHCEvent`, and `bridgedHCEvent_mono`.
- `thresholdRadius` and `thm_rob_rgg_sqrt`: explicit radius definition from `(2.2)` together with
  `(2.3)` for all `n ≥ 2` and eventual equality in `(2.2)`.
- `thm_rob_rgg_tendsto`: high-probability convergence `ℙ(E(2r_n, 16 / (L - 8))) → 1` as `n → ∞`.
- `thm_rob_rgg_nonvacuous`: non-vacuity witness showing all standing and Theorem 1 hypotheses are
  jointly satisfied with `0 ≤ r` realizing `(2.2)` for every `n ≥ 2`.
-/

public section

namespace Papers.arxiv_2112_05641

open MeasureTheory ProbabilityTheory Set Finset

private lemma exp_one_le_three_main : Real.exp 1 ≤ 3 := by
  have h := Real.exp_bound' zero_le_one le_rfl (by decide : 0 < 2)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma log_ge_one_of_three_le_main {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have hexp : Real.exp 1 ≤ (n : ℝ) := le_trans exp_one_le_three_main (by exact_mod_cast hn)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp

private lemma tendsto_min_atTop {α : Type*} [LinearOrder α] {f g : ℕ → α}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ min (f n) (g n)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop] at hf hg ⊢
  intro b
  exact ((hf b).and (hg b)).mono fun n ⟨h1, h2⟩ ↦ le_min h1 h2

private lemma small_n_lower_le_zero {α : ℝ} {ω : ℕ → ℝ} {L : ℕ}
    {n_cut : ℕ} {C : ℝ}
    (hC : 1 + ∑ m ∈ Finset.Ico 2 n_cut,
        (Real.log (m : ℝ)) ^ (α - 8 * (L : ℝ) + 1) * Real.exp (3 * ω m / 8) ≤ C)
    {n : ℕ} (hn2 : 2 ≤ n) (hn_lt : n < n_cut) :
    1 - 1 / (n : ℝ) ^ 9 -
        C / (Real.log (n : ℝ)) ^ (α - 8 * (L : ℝ) + 1) * Real.exp (-(3 * ω n / 8)) ≤ 0 := by
  let β : ℝ := α - 8 * (L : ℝ) + 1
  let g : ℕ → ℝ := fun m ↦ (Real.log (m : ℝ)) ^ β * Real.exp (3 * ω m / 8)
  have hgn_nn : ∀ m ∈ Finset.Ico 2 n_cut, 0 ≤ g m := fun m _ ↦ by
    dsimp only [g]
    exact mul_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg m) β) (Real.exp_pos _).le
  have hn_mem : n ∈ Finset.Ico 2 n_cut := Finset.mem_Ico.mpr ⟨hn2, hn_lt⟩
  have hgn_le : g n ≤ C :=
    (Finset.single_le_sum hgn_nn hn_mem).trans (le_trans (le_add_of_nonneg_left zero_le_one) hC)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlogβ_pos : 0 < (Real.log (n : ℝ)) ^ β := Real.rpow_pos_of_pos hlog_pos β
  have hexp_pos : 0 < Real.exp (3 * ω n / 8) := Real.exp_pos _
  have hgn_pos : 0 < g n := mul_pos hlogβ_pos hexp_pos
  have h1_le_div : 1 ≤ C / g n := (one_le_div hgn_pos).mpr hgn_le
  have heq_div : C / g n = C / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω n / 8)) := by
    dsimp only [g]
    rw [Real.exp_neg]
    field_simp [hlogβ_pos.ne', hexp_pos.ne']
  have hn9_nn : 0 ≤ 1 / (n : ℝ) ^ 9 := by positivity
  linarith [h1_le_div, heq_div]

/-- **Theorem 1 (`thm_rob_rgg`, `(2.2)`–`(2.3)`)**: For every measurable node density `f` on
`[-1/2, 1/2]^2` bounded between `ε₁ > 0` and `ε₂`, every `L ≥ 9`, `α ≥ 8L - 1`, and `ω n → ∞`,
there exists `C > 0` such that for all `n ≥ 2` and all `r ≥ 0` satisfying `(2.2)`
(`n r² = (1 / (4ε₁))(log n + α log log n + ω n)`),
`ℙ(E(2r, 16 / (L - 8))) ≥ 1 - 1 / n⁹ - C e^{-3 ω_n / 8} / (log n)^{α - 8L + 1}`. -/
theorem thm_rob_rgg {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ α : ℝ} {ω : ℕ → ℝ} {L : ℕ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1)
    (hL : 9 ≤ L) (hα : 8 * (L : ℝ) - 1 ≤ α)
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ r : ℝ, 0 ≤ r →
      (n : ℝ) * r ^ 2 = (1 / (4 * ε₁)) *
        (Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n) →
      1 - 1 / (n : ℝ) ^ 9 -
          C / (Real.log (n : ℝ)) ^ (α - 8 * (L : ℝ) + 1) * Real.exp (-(3 * ω n / 8)) ≤
        (sampleMeasure n f).real (bridgedHCEvent n r (2 * r) (16 / ((L : ℝ) - 8))) := by
  have hL_r : (9 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hα_pos : 0 < α := by linarith
  let ω' : ℕ → ℝ := fun n ↦ min (ω n) (27 * Real.log (n : ℝ))
  have hω' : Filter.Tendsto ω' Filter.atTop Filter.atTop := by
    refine tendsto_min_atTop hω ?_
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 27)
  let D₂ : ℝ := (1 + α + 27) / ε₁
  have hD₂ : 0 < D₂ := by dsimp only [D₂]; positivity
  obtain ⟨n₁, hn₁⟩ := eventually_log_div_le_thetaSeq hε₁ hα_pos.le hω'
  obtain ⟨n_grid, hn_grid⟩ := exists_perfect_grid_div_of_le_log hε₁ hD₂ 96 (by decide) α ω'
  obtain ⟨C₀, hC₀, n_hn, _, hn_hn⟩ := measureReal_hnEvent_ge_pow_ten hf_meas hε₁ hf_bounds
    hf_int hD₂ (by omega : 2 ≤ L) hα hω'
  let n_cut : ℕ := max 3 (max n₁ (max n_grid (max n_hn (Nat.ceil ((2 * C₀) ^ 8) + 1))))
  let β : ℝ := α - 8 * (L : ℝ) + 1
  have hβ_nn : 0 ≤ β := by dsimp only [β]; linarith
  let g : ℕ → ℝ := fun m ↦ (Real.log (m : ℝ)) ^ β * Real.exp (3 * ω m / 8)
  let S_small : ℝ := 1 + ∑ m ∈ Finset.Ico 2 n_cut, g m
  let C : ℝ := max C₀ S_small
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨C, hC_pos, fun n hn2 r hr hnr_eq ↦ ?_⟩
  let _ : IsProbabilityMeasure (sampleMeasure n f) :=
    isProbabilityMeasure_sampleMeasure n hf_meas hε₁ hf_bounds hf_int
  by_cases hn_cut : n < n_cut
  · exact (small_n_lower_le_zero (le_max_right C₀ S_small) hn2 hn_cut).trans measureReal_nonneg
  · have hn : n_cut ≤ n := not_lt.mp hn_cut
    have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
    have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn_grid_le : n_grid ≤ n :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
    have hn_hn_le : n_hn ≤ n :=
      le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          hn)))
    have hn_ceil : Nat.ceil ((2 * C₀) ^ 8) + 1 ≤ n :=
      le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          hn)))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := log_ge_one_of_three_le_main hn3
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hθ'_lo : Real.log (n : ℝ) / ε₁ ≤ thetaSeq ε₁ α ω' n := hn₁ n hn_n1
    have hθ'_hi : thetaSeq ε₁ α ω' n ≤ D₂ * Real.log (n : ℝ) := by
      have hloglog : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hlog_pos]
      have hω'n : ω' n ≤ 27 * Real.log (n : ℝ) := min_le_right _ _
      have hnum : Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω' n ≤
          (1 + α + 27) * Real.log (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hloglog hα_pos.le
        linarith
      rw [thetaSeq_def]
      dsimp only [D₂]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hnum hε₁.le
    obtain ⟨K, hK1, γ, hγ, hgrid⟩ := hn_grid n hn_grid_le hθ'_lo hθ'_hi
    have hHn := hn_hn n hn_hn_le K hK1 γ hγ hgrid hθ'_lo hθ'_hi
    have hθ'_pos : 0 < thetaSeq ε₁ α ω' n := lt_of_lt_of_le (div_pos hlog_pos hε₁) hθ'_lo
    let r' : ℝ := Real.sqrt (thetaSeq ε₁ α ω' n / (4 * (n : ℝ)))
    have hr'_nn : 0 ≤ r' := Real.sqrt_nonneg _
    have hr'_eq : 4 * (n : ℝ) * r' ^ 2 = thetaSeq ε₁ α ω' n := by
      dsimp only [r']
      rw [Real.sq_sqrt (by positivity)]
      field_simp [hn_pos.ne']
    have hr'_grid : Real.sqrt 2 * (1 / ((K * 96 : ℕ) : ℝ)) < r' :=
      sqrt_two_mul_grid_side_lt_radius (by omega : 0 < n) (Nat.mul_pos hK1 (by decide))
        hr'_nn hγ.1 hgrid hr'_eq
    have hbridge : (sampleMeasure n f).real (hnEvent n (K * 96) 96 K L rfl) ≤
        (sampleMeasure n f).real (bridgedHCEvent n r' (2 * r') (16 / ((L : ℝ) - 8))) :=
      measureReal_hnEvent_le_bridgedHCEvent hf_meas hε₁ hf_bounds hf_int (by decide : 0 < 96) hK1
        rfl hL hr'_grid
    have hnr_theta : 4 * (n : ℝ) * r ^ 2 = thetaSeq ε₁ α ω n := by
      rw [thetaSeq_def]
      have hmul := congrArg (4 * ·) hnr_eq
      linarith [show 4 * ((n : ℝ) * r ^ 2) = 4 * (n : ℝ) * r ^ 2 by ring,
        show 4 * ((1 / (4 * ε₁)) *
            (Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n)) =
          (Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n) / ε₁ by
            field_simp [hε₁.ne']]
    have hθ'_le_θ : thetaSeq ε₁ α ω' n ≤ thetaSeq ε₁ α ω n := by
      rw [thetaSeq_def, thetaSeq_def]
      exact div_le_div_of_nonneg_right (by linarith [min_le_left (ω n) (27 * Real.log (n : ℝ))])
        hε₁.le
    have hr'_sq_le : r' ^ 2 ≤ r ^ 2 := by
      have h4n : 4 * (n : ℝ) * r' ^ 2 ≤ 4 * (n : ℝ) * r ^ 2 := by linarith
      exact le_of_mul_le_mul_left h4n (by positivity)
    have hr'_le_r : r' ≤ r := by
      by_contra hlt
      have hlt' : r < r' := not_le.mp hlt
      have := pow_lt_pow_left₀ hlt' hr (by decide : 2 ≠ 0)
      linarith
    have hmono : (sampleMeasure n f).real (bridgedHCEvent n r' (2 * r') (16 / ((L : ℝ) - 8))) ≤
        (sampleMeasure n f).real (bridgedHCEvent n r (2 * r) (16 / ((L : ℝ) - 8))) :=
      measureReal_mono (bridgedHCEvent_mono hr'_le_r (by linarith) le_rfl)
    have hlogβ_pos : 0 < (Real.log (n : ℝ)) ^ β := Real.rpow_pos_of_pos hlog_pos β
    have hpow9_le : 1 / (n : ℝ) ^ 10 ≤ 1 / (n : ℝ) ^ 9 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn1 (by decide : 9 ≤ 10))
    have hlhs_le :
        1 - 1 / (n : ℝ) ^ 9 - C / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω n / 8)) ≤
          1 - 1 / (n : ℝ) ^ 10 - C₀ / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω' n / 8)) := by
      by_cases hcase : ω n ≤ 27 * Real.log (n : ℝ)
      · have hω'_eq : ω' n = ω n := min_eq_left hcase
        rw [hω'_eq]
        have hC_le : C₀ ≤ C := le_max_left _ _
        have hterm_le :
            C₀ / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω n / 8)) ≤
              C / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω n / 8)) := by
          gcongr
        linarith
      · have hcase' : 27 * Real.log (n : ℝ) ≤ ω n := (not_le.mp hcase).le
        have hω'_eq : ω' n = 27 * Real.log (n : ℝ) := min_eq_right hcase'
        have hlogβ_ge1 : 1 ≤ (Real.log (n : ℝ)) ^ β := Real.one_le_rpow hlog_ge1 hβ_nn
        have hexp_eq : Real.exp (-(3 * ω' n / 8)) = (n : ℝ) ^ (-(81 / 8 : ℝ)) := by
          rw [hω'_eq]
          rw [show -(3 * (27 * Real.log (n : ℝ)) / 8) = Real.log (n : ℝ) * (-(81 / 8 : ℝ)) by ring,
            ← Real.rpow_def_of_pos hn_pos]
        have hpow_split :
            (n : ℝ) ^ (-(81 / 8 : ℝ)) = ((n : ℝ) ^ 10 * (n : ℝ) ^ (1 / 8 : ℝ))⁻¹ := by
          rw [Real.rpow_neg hn_pos.le]
          congr 1
          rw [← Real.rpow_natCast (n : ℝ) 10, ← Real.rpow_add hn_pos]
          congr 1; norm_num
        have h2C_le : 2 * C₀ ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
          have hpow8 : (2 * C₀) ^ 8 ≤ (n : ℝ) := by
            have hceil : (Nat.ceil ((2 * C₀) ^ 8) : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast le_trans (Nat.le_add_right _ 1) hn_ceil
            exact le_trans (Nat.le_ceil _) hceil
          have h := Real.rpow_le_rpow (by positivity) hpow8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
          rwa [← Real.rpow_natCast (2 * C₀) 8, ← Real.rpow_mul (by positivity),
            show (8 : ℕ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at h
        have hterm_le :
            C₀ / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω' n / 8)) ≤ 1 / (2 * (n : ℝ) ^ 10) := by
          calc C₀ / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω' n / 8))
              ≤ C₀ / 1 * Real.exp (-(3 * ω' n / 8)) := by gcongr
            _ = C₀ / ((n : ℝ) ^ 10 * (n : ℝ) ^ (1 / 8 : ℝ)) := by
                rw [div_one, hexp_eq, hpow_split, ← div_eq_mul_inv]
            _ ≤ ((n : ℝ) ^ (1 / 8 : ℝ) / 2) / ((n : ℝ) ^ 10 * (n : ℝ) ^ (1 / 8 : ℝ)) := by
                refine div_le_div_of_nonneg_right (by linarith) (by positivity)
            _ = 1 / (2 * (n : ℝ) ^ 10) := by
                have hne : (n : ℝ) ^ (1 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
                field_simp [hn_pos.ne', hne]
        have hdiff_pow : 1 / (n : ℝ) ^ 10 + 1 / (2 * (n : ℝ) ^ 10) ≤ 1 / (n : ℝ) ^ 9 := by
          have h2n : (3 : ℝ) ≤ 2 * (n : ℝ) := by
            have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
            linarith
          have hmul : 3 * (n : ℝ) ^ 9 ≤ 2 * (n : ℝ) ^ 10 := by
            calc 3 * (n : ℝ) ^ 9 ≤ 2 * (n : ℝ) * (n : ℝ) ^ 9 :=
                  mul_le_mul_of_nonneg_right h2n (by positivity)
              _ = 2 * (n : ℝ) ^ 10 := by ring
          rw [show 1 / (n : ℝ) ^ 10 + 1 / (2 * (n : ℝ) ^ 10) = 3 / (2 * (n : ℝ) ^ 10) by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        have hlast_nn : 0 ≤ C / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω n / 8)) := by positivity
        linarith
    exact hlhs_le.trans (hHn.trans (hbridge.trans hmono))

/-- The threshold connectivity radius `r_n` solving `(2.2)`:
`r_n = sqrt ((1 / (4ε₁)) (log n + α log log n + ω_n) / n)`. -/
noncomputable def thresholdRadius (ε₁ α : ℝ) (ω : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((1 / (4 * ε₁)) * (Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n) /
    (n : ℝ))

theorem thresholdRadius_def (ε₁ α : ℝ) (ω : ℕ → ℝ) (n : ℕ) :
    thresholdRadius ε₁ α ω n =
      Real.sqrt ((1 / (4 * ε₁)) * (Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n) /
        (n : ℝ)) := by rfl

theorem thresholdRadius_nonneg (ε₁ α : ℝ) (ω : ℕ → ℝ) (n : ℕ) :
    0 ≤ thresholdRadius ε₁ α ω n :=
  Real.sqrt_nonneg _

theorem eventually_thresholdRadius_sq {ε₁ α : ℝ} (hε₁ : 0 < ε₁) (hα : 0 ≤ α)
    {ω : ℕ → ℝ} (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * (thresholdRadius ε₁ α ω n) ^ 2 =
        (1 / (4 * ε₁)) * (Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n) := by
  obtain ⟨n₀, hn₀⟩ := eventually_log_div_le_thetaSeq hε₁ hα hω
  refine Filter.eventually_atTop.mpr ⟨max 3 n₀, fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn_n0 : n₀ ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [log_ge_one_of_three_le_main hn3]
  have hθ_pos : 0 < thetaSeq ε₁ α ω n := lt_of_lt_of_le (div_pos hlog_pos hε₁) (hn₀ n hn_n0)
  have hsum_pos : 0 < Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n := by
    rw [thetaSeq_def, lt_div_iff₀ hε₁] at hθ_pos
    linarith
  have harg_nn :
      0 ≤ (1 / (4 * ε₁)) * (Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n) /
        (n : ℝ) := by positivity
  rw [thresholdRadius_def, Real.sq_sqrt harg_nn]
  field_simp [hn_pos.ne']

/-- Explicit-radius companion to Theorem 1 (`thm_rob_rgg`): defining
`r n := thresholdRadius ε₁ α ω n`, there exists `C > 0` such that `(2.3)` holds for every
`n ≥ 2`, while `(2.2)` holds eventually. -/
theorem thm_rob_rgg_sqrt {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ α : ℝ} {ω : ℕ → ℝ} {L : ℕ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1)
    (hL : 9 ≤ L) (hα : 8 * (L : ℝ) - 1 ≤ α)
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      1 - 1 / (n : ℝ) ^ 9 -
          C / (Real.log (n : ℝ)) ^ (α - 8 * (L : ℝ) + 1) * Real.exp (-(3 * ω n / 8)) ≤
        (sampleMeasure n f).real
          (bridgedHCEvent n (thresholdRadius ε₁ α ω n) (2 * thresholdRadius ε₁ α ω n)
            (16 / ((L : ℝ) - 8)))) ∧
    (∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * (thresholdRadius ε₁ α ω n) ^ 2 =
        (1 / (4 * ε₁)) * (Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n)) := by
  have hL_r : (9 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hα_pos : 0 < α := by linarith
  have hev := eventually_thresholdRadius_sq hε₁ hα_pos.le hω
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨C₀, hC₀, hthm⟩ := thm_rob_rgg hf_meas hε₁ hf_bounds hf_int hL hα hω
  let β : ℝ := α - 8 * (L : ℝ) + 1
  let S_small : ℝ := 1 + ∑ m ∈ Finset.Ico 2 n₀,
    (Real.log (m : ℝ)) ^ β * Real.exp (3 * ω m / 8)
  let C : ℝ := max C₀ S_small
  refine ⟨⟨C, lt_of_lt_of_le hC₀ (le_max_left _ _), fun n hn2 ↦ ?_⟩, hev⟩
  let _ : IsProbabilityMeasure (sampleMeasure n f) :=
    isProbabilityMeasure_sampleMeasure n hf_meas hε₁ hf_bounds hf_int
  by_cases hn_lt : n < n₀
  · exact (small_n_lower_le_zero (le_max_right C₀ S_small) hn2 hn_lt).trans measureReal_nonneg
  · have hn_ge : n₀ ≤ n := not_lt.mp hn_lt
    have hbase := hthm n hn2 (thresholdRadius ε₁ α ω n) (thresholdRadius_nonneg ε₁ α ω n)
      (hn₀ n hn_ge)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogβ_pos : 0 < (Real.log (n : ℝ)) ^ β := Real.rpow_pos_of_pos hlog_pos β
    have hC_le : C₀ ≤ C := le_max_left _ _
    have hterm_le :
        C₀ / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω n / 8)) ≤
          C / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω n / 8)) := by gcongr
    linarith

/-- High-probability asymptotic consequence of Theorem 1: as `n → ∞`, the probability of
a `(2 r_n, 16 / (L - 8))`-bridged Hamiltonian cycle converges to `1`. -/
theorem thm_rob_rgg_tendsto {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ α : ℝ} {ω : ℕ → ℝ} {L : ℕ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1)
    (hL : 9 ≤ L) (hα : 8 * (L : ℝ) - 1 ≤ α)
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n ↦ (sampleMeasure n f).real
        (bridgedHCEvent n (thresholdRadius ε₁ α ω n) (2 * thresholdRadius ε₁ α ω n)
          (16 / ((L : ℝ) - 8))))
      Filter.atTop (nhds 1) := by
  obtain ⟨⟨C, hC, hbd⟩, _⟩ := thm_rob_rgg_sqrt hf_meas hε₁ hf_bounds hf_int hL hα hω
  let β : ℝ := α - 8 * (L : ℝ) + 1
  have hβ_nn : 0 ≤ β := by dsimp only [β]; linarith
  have hpow9 : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 9) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((Filter.tendsto_pow_atTop (by decide : 9 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hexp_lim :
      Filter.Tendsto (fun n : ℕ ↦ C * Real.exp (-(3 * ω n / 8))) Filter.atTop (nhds 0) := by
    have hpos : Filter.Tendsto (fun n : ℕ ↦ 3 * ω n / 8) Filter.atTop Filter.atTop := by
      have h := hω.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 8)
      simpa [div_eq_mul_inv, mul_comm, mul_assoc] using h
    have hneg : Filter.Tendsto (fun n : ℕ ↦ -(3 * ω n / 8)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hpos
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul C
  have hterm_lim :
      Filter.Tendsto
        (fun n : ℕ ↦ C / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω n / 8)))
        Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim ?_ ?_
    · refine Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
      positivity
    · refine Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩
      have hlog1 : 1 ≤ Real.log (n : ℝ) := log_ge_one_of_three_le_main hn
      have hlogβ_ge1 : 1 ≤ (Real.log (n : ℝ)) ^ β := Real.one_le_rpow hlog1 hβ_nn
      calc C / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω n / 8))
          ≤ C / 1 * Real.exp (-(3 * ω n / 8)) := by gcongr
        _ = C * Real.exp (-(3 * ω n / 8)) := by rw [div_one]
  have hlhs_lim :
      Filter.Tendsto
        (fun n : ℕ ↦ 1 - 1 / (n : ℝ) ^ 9 -
          C / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω n / 8)))
        Filter.atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow9).sub hterm_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlhs_lim tendsto_const_nhds ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨2, hbd⟩
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    let _ : IsProbabilityMeasure (sampleMeasure n f) :=
      isProbabilityMeasure_sampleMeasure n hf_meas hε₁ hf_bounds hf_int
    exact measureReal_le_one

/-- Joint non-vacuity of the standing hypotheses and Theorem 1 (`thm_rob_rgg`) on the uniform
density `f ≡ 1` (`ε₁ = ε₂ = 1`), `L = 9`, `α = 71`, `ω n = n + 80`, with an explicit radius
`r ≥ 0` realizing `(2.2)` for every `n ≥ 2`. -/
theorem thm_rob_rgg_nonvacuous :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ε₁ ε₂ α : ℝ) (ω : ℕ → ℝ) (L : ℕ),
      Measurable f ∧ 0 < ε₁ ∧ (∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂) ∧
      (∫ x in centeredUnitSquare, f x = 1) ∧
      9 ≤ L ∧ 8 * (L : ℝ) - 1 ≤ α ∧ Filter.Tendsto ω Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, 2 ≤ n → ∃ r : ℝ, 0 ≤ r ∧
        (n : ℝ) * r ^ 2 = (1 / (4 * ε₁)) *
          (Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n)) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let ω : ℕ → ℝ := fun n ↦ (n : ℝ) + 80
  have hf_int : ∫ x in centeredUnitSquare, f x = 1 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_centeredUnitSquare,
      ENNReal.toReal_one, one_mul]
  have hω : Filter.Tendsto ω Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_add_const_right Filter.atTop 80 tendsto_natCast_atTop_atTop
  refine ⟨f, 1, 1, 71, ω, 9, measurable_const, one_pos, fun _ _ ↦ ⟨le_rfl, le_rfl⟩, hf_int,
    le_rfl, by norm_num, hω, fun n hn ↦ ?_⟩
  refine ⟨thresholdRadius 1 71 ω n, thresholdRadius_nonneg 1 71 ω n, ?_⟩
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [Real.exp_neg] at hneg
    have hmul := mul_le_mul_of_nonneg_left hneg hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    linarith
  have hhalf_le_log2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp_half
  have h2_le_n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    le_trans hhalf_le_log2 (Real.log_le_log (by norm_num) h2_le_n)
  have hexp_neg1 : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hloglog_ge : (-1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
    calc (-1 : ℝ) = Real.log (Real.exp (-1)) := (Real.log_exp (-1)).symm
      _ ≤ Real.log (1 / 2 : ℝ) := Real.log_le_log (Real.exp_pos (-1)) hexp_neg1
      _ ≤ Real.log (Real.log (n : ℝ)) := Real.log_le_log (by norm_num) hlog_ge_half
  have harg_nn :
      0 ≤ (1 / (4 * (1 : ℝ))) *
          (Real.log (n : ℝ) + 71 * Real.log (Real.log (n : ℝ)) + ω n) / (n : ℝ) := by
    have hnum_nn : 0 ≤ Real.log (n : ℝ) + 71 * Real.log (Real.log (n : ℝ)) + ω n := by
      dsimp only [ω]
      linarith
    positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [thresholdRadius_def, Real.sq_sqrt harg_nn]
  field_simp [hn_pos.ne']

end Papers.arxiv_2112_05641
