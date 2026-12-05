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

public import Papers.arxiv_2112_05641.Defs
import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Grid Discretization and Sparse-Cell Concentration Bounds

This module formalizes the repaired grid discretization procedure (Appendix and `(3.1)` of
Ganesan, `arXiv:2112.05641`) under the upper growth bound $\theta_n \le D_2 \log n$, the
downstream cell-size vs. connectivity-radius inequalities, the exact binomial law for cell node
counts, and both the uniform-in-$q$ and repaired fixed-$q$ sparse-cell Chernoff bounds
(Lemma 2 / `(3.2)`).
-/

public section

namespace Papers.arxiv_2112_05641

open MeasureTheory ProbabilityTheory Set Finset
open scoped unitInterval ProbabilityTheory

/-! ### Standing density bounds and asymptotic `thetaSeq` helpers -/

private lemma integrableOn_centeredUnitSquare {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂) :
    IntegrableOn f centeredUnitSquare volume := by
  let _ : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      centeredUnitSquare) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_centeredUnitSquare]; exact ENNReal.one_lt_top⟩
  refine IntegrableOn.mono_set ⟨hf_meas.aestronglyMeasurable, ?_⟩ Subset.rfl
  exact HasFiniteIntegral.of_mem_Icc 0 ε₂ (by
    filter_upwards [ae_restrict_mem measurableSet_centeredUnitSquare] with x hx
    exact ⟨le_trans (le_of_lt hε₁) (hf_bounds x hx).1, (hf_bounds x hx).2⟩)

theorem density_lower_le_one {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1) : ε₁ ≤ 1 := by
  have hint_f := integrableOn_centeredUnitSquare hf_meas hε₁ hf_bounds
  have hint_c : IntegrableOn (fun _ ↦ ε₁) centeredUnitSquare volume :=
    integrableOn_const (hs := by rw [volume_centeredUnitSquare]; exact ENNReal.one_ne_top)
  have hle : ∫ _x in centeredUnitSquare, ε₁ ∂volume ≤ ∫ x in centeredUnitSquare, f x ∂volume :=
    setIntegral_mono_ae_restrict hint_c hint_f
      (ae_restrict_of_forall_mem measurableSet_centeredUnitSquare fun x hx ↦ (hf_bounds x hx).1)
  rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_centeredUnitSquare,
    ENNReal.toReal_one, one_mul, hf_int] at hle
  exact hle

theorem one_le_density_upper {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1) : 1 ≤ ε₂ := by
  have hint_f := integrableOn_centeredUnitSquare hf_meas hε₁ hf_bounds
  have hint_c : IntegrableOn (fun _ ↦ ε₂) centeredUnitSquare volume :=
    integrableOn_const (hs := by rw [volume_centeredUnitSquare]; exact ENNReal.one_ne_top)
  have hle : ∫ x in centeredUnitSquare, f x ∂volume ≤ ∫ _x in centeredUnitSquare, ε₂ ∂volume :=
    setIntegral_mono_ae_restrict hint_f hint_c
      (ae_restrict_of_forall_mem measurableSet_centeredUnitSquare fun x hx ↦ (hf_bounds x hx).2)
  rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_centeredUnitSquare,
    ENNReal.toReal_one, one_mul, hf_int] at hle
  exact hle

private lemma exp_one_lt_five : Real.exp 1 < 5 := by
  have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hhalf_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hhalf_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at hneg
    have hmul := mul_le_mul_of_nonneg_left hneg hhalf_pos.le
    rw [mul_inv_cancel₀ hhalf_pos.ne'] at hmul
    linarith
  have hexp1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hle4 : Real.exp 1 ≤ 4 := by
    rw [hexp1]
    have := pow_le_pow_left₀ hhalf_pos.le hhalf_le 2
    linarith
  linarith

theorem eventually_log_div_le_thetaSeq {ε₁ α : ℝ} (hε₁ : 0 < ε₁) (hα : 0 ≤ α)
    {ω : ℕ → ℝ} (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Real.log (n : ℝ) / ε₁ ≤ thetaSeq ε₁ α ω n := by
  have hω_ev : ∀ᶠ n in Filter.atTop, 0 ≤ ω n := hω.eventually_ge_atTop 0
  have hlog_ev : ∀ᶠ n : ℕ in Filter.atTop, 5 ≤ n := Filter.eventually_ge_atTop 5
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hω_ev.and hlog_ev)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hωn, hn5⟩ := hn₀ n hn
  have h1 : (1 : ℝ) < Real.log (n : ℝ) := by
    have hn_exp : Real.exp 1 < (n : ℝ) := by
      have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
      linarith [exp_one_lt_five]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1) hn_exp
  have hloglog : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg h1.le
  rw [thetaSeq_def]
  exact div_le_div_of_nonneg_right (by linarith [mul_nonneg hα hloglog]) hε₁.le

private lemma log_cube_lt_nat_eventually {C : ℝ} (hC : 0 ≤ C) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, C * (Real.log (n : ℝ)) ^ 3 < (n : ℝ) := by
  let B : ℝ := C * 216
  let n₀ : ℕ := max 2 (Nat.ceil (B ^ 2) + 1)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_bd : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
    have h := Real.log_le_rpow_div hn_pos.le (by norm_num : (0 : ℝ) < 1 / 6)
    linarith [show (n : ℝ) ^ (1 / 6 : ℝ) / (1 / 6 : ℝ) = 6 * (n : ℝ) ^ (1 / 6 : ℝ) by ring]
  have hcube : (Real.log (n : ℝ)) ^ 3 ≤ 216 * Real.sqrt (n : ℝ) := by
    have h1 : (Real.log (n : ℝ)) ^ 3 ≤ (6 * (n : ℝ) ^ (1 / 6 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hlog_nn hlog_bd 3
    have h2 : ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 3 = Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 6 : ℝ)) 3,
        ← Real.rpow_mul hn_pos.le, show (1 / 6 : ℝ) * (3 : ℕ) = (1 / 2 : ℝ) by norm_num,
        Real.sqrt_eq_rpow]
    calc (Real.log (n : ℝ)) ^ 3 ≤ 216 * ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 3 := by linarith
      _ = 216 * Real.sqrt (n : ℝ) := by rw [h2]
  have hB : B < Real.sqrt (n : ℝ) := by
    have hB_nn : 0 ≤ B := by positivity
    have hn_gt : B ^ 2 < (n : ℝ) := by
      have hceil : (Nat.ceil (B ^ 2) : ℝ) < (n : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hn)
      exact lt_of_le_of_lt (Nat.le_ceil _) hceil
    rw [← Real.sqrt_sq hB_nn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  calc C * (Real.log (n : ℝ)) ^ 3 ≤ C * (216 * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hcube hC
    _ = B * Real.sqrt (n : ℝ) := by dsimp only [B]; ring
    _ < Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := mul_lt_mul_of_pos_right hB hsqrt_pos
    _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le

/-! ### Repaired Appendix discretization and downstream grid inequalities -/

theorem exists_perfect_grid_div_of_bounds {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (M : ℕ) (hM : 1 ≤ M) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ θ : ℝ,
      c₁ * Real.log (n : ℝ) ≤ θ → θ ≤ c₂ * Real.log (n : ℝ) →
      ∃ K : ℕ, 1 ≤ K ∧ ∃ γ : ℝ, γ ∈ Set.Ioo (0 : ℝ) 1 ∧
        8 * (n : ℝ) * (1 / ((K * M : ℕ) : ℝ)) ^ 2 = θ - γ := by
  obtain ⟨n₁, hn₁⟩ := log_cube_lt_nat_eventually (C := (M : ℝ) ^ 2 * c₂ ^ 3 / 2)
    (div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hc₂.le 3)) zero_le_two)
  let n₂ : ℕ := Nat.ceil (Real.exp (2 / c₁)) + 2
  refine ⟨max n₁ (max n₂ 2), fun n hn θ hθ_lo hθ_hi ↦ ?_⟩
  have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_n2 : n₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlog_ge : 2 / c₁ ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp (2 / c₁) ≤ (n : ℝ) := by
      have : (Nat.ceil (Real.exp (2 / c₁)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ 2) hn_n2
      exact le_trans (Nat.le_ceil _) this
    calc 2 / c₁ = Real.log (Real.exp (2 / c₁)) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp
  have hθ_ge2 : 2 ≤ θ := by
    have := mul_le_mul_of_nonneg_left hlog_ge hc₁.le
    rw [mul_div_cancel₀ _ hc₁.ne'] at this
    exact le_trans this hθ_lo
  have hθ_pos : 0 < θ := by linarith
  have hθ1_pos : 0 < θ - 1 := by linarith
  let a : ℝ := Real.sqrt (8 * (n : ℝ) / θ) / (M : ℝ)
  let b : ℝ := Real.sqrt (8 * (n : ℝ) / (θ - 1)) / (M : ℝ)
  have ha_pos : 0 < a := div_pos (Real.sqrt_pos.mpr (by positivity)) hM_pos
  have hgap : 1 < b - a := by
    have hsqrt_lt : Real.sqrt (θ - 1) < Real.sqrt θ := Real.sqrt_lt_sqrt hθ1_pos.le (by linarith)
    have hsum_lt : Real.sqrt θ + Real.sqrt (θ - 1) < 2 * Real.sqrt θ := by linarith
    have hprod_lt : Real.sqrt (θ - 1) * Real.sqrt θ < θ := by
      calc Real.sqrt (θ - 1) * Real.sqrt θ
          < Real.sqrt θ * Real.sqrt θ :=
            mul_lt_mul_of_pos_right hsqrt_lt (Real.sqrt_pos.mpr hθ_pos)
        _ = θ := Real.mul_self_sqrt hθ_pos.le
    have hden_pos : 0 < Real.sqrt (θ - 1) * Real.sqrt θ * (Real.sqrt θ + Real.sqrt (θ - 1)) := by
      positivity
    have hdiff_sqrt :
        1 / Real.sqrt (θ - 1) - 1 / Real.sqrt θ =
          1 / (Real.sqrt (θ - 1) * Real.sqrt θ * (Real.sqrt θ + Real.sqrt (θ - 1))) := by
      have hne1 : Real.sqrt (θ - 1) ≠ 0 := (Real.sqrt_pos.mpr hθ1_pos).ne'
      have hne2 : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.mpr hθ_pos).ne'
      have hne3 : Real.sqrt θ + Real.sqrt (θ - 1) ≠ 0 := by positivity
      have hdiff_sq :
          (Real.sqrt θ - Real.sqrt (θ - 1)) * (Real.sqrt θ + Real.sqrt (θ - 1)) = 1 := by
        have hsq1 : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ_pos.le
        have hsq2 : Real.sqrt (θ - 1) ^ 2 = θ - 1 := Real.sq_sqrt hθ1_pos.le
        linarith [show (Real.sqrt θ - Real.sqrt (θ - 1)) * (Real.sqrt θ + Real.sqrt (θ - 1)) =
          Real.sqrt θ ^ 2 - Real.sqrt (θ - 1) ^ 2 by ring]
      field_simp [hne1, hne2, hne3]
      linarith [hdiff_sq]
    have hinv_gt : 1 / (2 * θ * Real.sqrt θ) < 1 / Real.sqrt (θ - 1) - 1 / Real.sqrt θ := by
      rw [hdiff_sqrt]
      refine one_div_lt_one_div_of_lt hden_pos ?_
      calc Real.sqrt (θ - 1) * Real.sqrt θ * (Real.sqrt θ + Real.sqrt (θ - 1))
          < θ * (Real.sqrt θ + Real.sqrt (θ - 1)) :=
            mul_lt_mul_of_pos_right hprod_lt (by positivity)
        _ < θ * (2 * Real.sqrt θ) := mul_lt_mul_of_pos_left hsum_lt hθ_pos
        _ = 2 * θ * Real.sqrt θ := by ring
    have hba_eq : b - a = Real.sqrt (8 * (n : ℝ)) / (M : ℝ) *
        (1 / Real.sqrt (θ - 1) - 1 / Real.sqrt θ) := by
      dsimp only [b, a]
      rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
      ring
    have hba_gt : Real.sqrt (8 * (n : ℝ)) / (2 * (M : ℝ) * θ * Real.sqrt θ) < b - a := by
      rw [hba_eq, show Real.sqrt (8 * (n : ℝ)) / (2 * (M : ℝ) * θ * Real.sqrt θ) =
        Real.sqrt (8 * (n : ℝ)) / (M : ℝ) * (1 / (2 * θ * Real.sqrt θ)) by ring]
      exact mul_lt_mul_of_pos_left hinv_gt (by positivity)
    have hsq_gt : 1 < (Real.sqrt (8 * (n : ℝ)) / (2 * (M : ℝ) * θ * Real.sqrt θ)) ^ 2 := by
      have hcube_bd : ((M : ℝ) ^ 2 * c₂ ^ 3 / 2) * (Real.log (n : ℝ)) ^ 3 < (n : ℝ) :=
        hn₁ n hn_n1
      have hθ_cube : θ ^ 3 ≤ (c₂ * Real.log (n : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hθ_pos.le hθ_hi 3
      have hmain : (M : ℝ) ^ 2 * θ ^ 3 / 2 < (n : ℝ) := by
        calc (M : ℝ) ^ 2 * θ ^ 3 / 2
            ≤ (M : ℝ) ^ 2 * (c₂ * Real.log (n : ℝ)) ^ 3 / 2 := by gcongr
          _ = ((M : ℝ) ^ 2 * c₂ ^ 3 / 2) * (Real.log (n : ℝ)) ^ 3 := by ring
          _ < (n : ℝ) := hcube_bd
      have hnum_gt : 4 * (M : ℝ) ^ 2 * θ ^ 3 < 8 * (n : ℝ) := by linarith
      have hden_sq : (2 * (M : ℝ) * θ * Real.sqrt θ) ^ 2 = 4 * (M : ℝ) ^ 2 * θ ^ 3 := by
        calc (2 * (M : ℝ) * θ * Real.sqrt θ) ^ 2
            = 4 * (M : ℝ) ^ 2 * θ ^ 2 * (Real.sqrt θ) ^ 2 := by ring
          _ = 4 * (M : ℝ) ^ 2 * θ ^ 2 * θ := by rw [Real.sq_sqrt hθ_pos.le]
          _ = 4 * (M : ℝ) ^ 2 * θ ^ 3 := by ring
      rw [div_pow, Real.sq_sqrt (by positivity), hden_sq, one_lt_div (by positivity)]
      exact hnum_gt
    have h1_lt : 1 < Real.sqrt (8 * (n : ℝ)) / (2 * (M : ℝ) * θ * Real.sqrt θ) := by
      by_contra hle
      have hle' : Real.sqrt (8 * (n : ℝ)) / (2 * (M : ℝ) * θ * Real.sqrt θ) ≤ 1 := not_lt.mp hle
      have hsq_le := pow_le_pow_left₀ (by positivity) hle' 2
      linarith
    exact lt_trans h1_lt hba_gt
  let K : ℕ := Nat.floor a + 1
  have hK1 : 1 ≤ K := Nat.le_add_left 1 _
  have haK : a < (K : ℝ) := by
    dsimp only [K]; push_cast; exact Nat.lt_floor_add_one a
  have hKb : (K : ℝ) < b := by
    have hfl : (Nat.floor a : ℝ) ≤ a := Nat.floor_le ha_pos.le
    dsimp only [K]; push_cast; linarith
  have hKM_pos : (0 : ℝ) < ((K * M : ℕ) : ℝ) := by
    have : 0 < K * M := Nat.mul_pos hK1 hM
    exact_mod_cast this
  have hKM_lo : Real.sqrt (8 * (n : ℝ) / θ) < ((K * M : ℕ) : ℝ) := by
    have := mul_lt_mul_of_pos_right haK hM_pos
    rw [div_mul_cancel₀ _ hM_pos.ne'] at this
    simpa [Nat.cast_mul] using this
  have hKM_hi : ((K * M : ℕ) : ℝ) < Real.sqrt (8 * (n : ℝ) / (θ - 1)) := by
    have := mul_lt_mul_of_pos_right hKb hM_pos
    rw [div_mul_cancel₀ _ hM_pos.ne'] at this
    simpa [Nat.cast_mul] using this
  have hsq_lo : 8 * (n : ℝ) / θ < (((K * M : ℕ) : ℝ)) ^ 2 := by
    have h := pow_lt_pow_left₀ hKM_lo (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at h
  have hsq_hi : (((K * M : ℕ) : ℝ)) ^ 2 < 8 * (n : ℝ) / (θ - 1) := by
    have h := pow_lt_pow_left₀ hKM_hi hKM_pos.le (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at h
  have hval_lt : 8 * (n : ℝ) * (1 / ((K * M : ℕ) : ℝ)) ^ 2 < θ := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (sq_pos_of_pos hKM_pos)]
    linarith [(div_lt_iff₀ hθ_pos).mp hsq_lo]
  have hval_gt : θ - 1 < 8 * (n : ℝ) * (1 / ((K * M : ℕ) : ℝ)) ^ 2 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (sq_pos_of_pos hKM_pos)]
    linarith [(lt_div_iff₀ hθ1_pos).mp hsq_hi]
  refine ⟨K, hK1, θ - 8 * (n : ℝ) * (1 / ((K * M : ℕ) : ℝ)) ^ 2,
    ⟨by linarith, by linarith⟩, by ring⟩

theorem exists_perfect_grid_div_of_le_log {ε₁ D₂ : ℝ} (hε₁ : 0 < ε₁) (hD₂ : 0 < D₂)
    (M : ℕ) (hM : 1 ≤ M) (α : ℝ) (ω : ℕ → ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Real.log (n : ℝ) / ε₁ ≤ thetaSeq ε₁ α ω n →
      thetaSeq ε₁ α ω n ≤ D₂ * Real.log (n : ℝ) →
      ∃ K : ℕ, 1 ≤ K ∧ ∃ γ : ℝ, γ ∈ Set.Ioo (0 : ℝ) 1 ∧
        8 * (n : ℝ) * (1 / ((K * M : ℕ) : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ := by
  obtain ⟨n₀, hn₀⟩ := exists_perfect_grid_div_of_bounds (inv_pos.mpr hε₁) hD₂ M hM
  refine ⟨n₀, fun n hn hlo hhi ↦ hn₀ n hn (thetaSeq ε₁ α ω n) ?_ hhi⟩
  rwa [inv_mul_eq_div]

theorem sqrt_two_mul_grid_side_lt_radius {n N : ℕ} {θ γ r : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hr : 0 ≤ r) (hγ : 0 < γ)
    (hgrid : 8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 = θ - γ)
    (hr_eq : 4 * (n : ℝ) * r ^ 2 = θ) :
    Real.sqrt 2 * (1 / (N : ℝ)) < r := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsq : (Real.sqrt 2 * (1 / (N : ℝ))) ^ 2 < r ^ 2 := by
    have h1 : 4 * (n : ℝ) * (Real.sqrt 2 * (1 / (N : ℝ))) ^ 2 =
        8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
    have h2 : 4 * (n : ℝ) * (Real.sqrt 2 * (1 / (N : ℝ))) ^ 2 < 4 * (n : ℝ) * r ^ 2 := by
      linarith
    exact lt_of_mul_lt_mul_left h2 (by positivity)
  by_contra hle
  have hle' : r ≤ Real.sqrt 2 * (1 / (N : ℝ)) := not_lt.mp hle
  have hsq_le := pow_le_pow_left₀ hr hle' 2
  linarith

theorem grid_side_lt_radius_div_sqrt_two {n N : ℕ} {θ γ r : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hr : 0 ≤ r) (hγ : 0 < γ)
    (hgrid : 8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 = θ - γ)
    (hr_eq : 4 * (n : ℝ) * r ^ 2 = θ) :
    1 / (N : ℝ) < r / Real.sqrt 2 := by
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two), mul_comm]
  exact sqrt_two_mul_grid_side_lt_radius hn hN hr hγ hgrid hr_eq

theorem radius_div_two_le_grid_side {n N : ℕ} {θ γ r : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hθ : 2 ≤ θ) (hγ : γ ≤ 1)
    (hgrid : 8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 = θ - γ)
    (hr_eq : 4 * (n : ℝ) * r ^ 2 = θ) :
    r / 2 ≤ 1 / (N : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsq : (r / 2) ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
    have h1 : 8 * (n : ℝ) * (r / 2) ^ 2 = θ / 2 := by
      calc 8 * (n : ℝ) * (r / 2) ^ 2 = (4 * (n : ℝ) * r ^ 2) / 2 := by ring
        _ = θ / 2 := by rw [hr_eq]
    have h2 : 8 * (n : ℝ) * (r / 2) ^ 2 ≤ 8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 := by
      linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  by_contra hlt
  have hlt' : 1 / (N : ℝ) < r / 2 := not_le.mp hlt
  have hsq_lt := pow_lt_pow_left₀ hlt' (by positivity) (by decide : 2 ≠ 0)
  linarith

theorem radius_div_five_le_grid_side {n N : ℕ} {θ γ r : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hr : 0 ≤ r) (hθ : 2 ≤ θ) (hγ : γ ≤ 1)
    (hgrid : 8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 = θ - γ)
    (hr_eq : 4 * (n : ℝ) * r ^ 2 = θ) :
    r / 5 ≤ 1 / (N : ℝ) :=
  le_trans (by linarith) (radius_div_two_le_grid_side hn hN hθ hγ hgrid hr_eq)

theorem grid_div_sq_le_mul_div_theta {n N : ℕ} {θ γ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hθ : 2 ≤ θ) (hγ : γ ≤ 1)
    (hgrid : 8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 = θ - γ) :
    (N : ℝ) ^ 2 ≤ 16 * (n : ℝ) / θ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hθ_pos : 0 < θ := by linarith
  have hlow : θ / 2 ≤ 8 * (n : ℝ) / (N : ℝ) ^ 2 := by
    have heq : 8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 = 8 * (n : ℝ) / (N : ℝ) ^ 2 := by ring
    linarith
  have hmul : θ * (N : ℝ) ^ 2 ≤ 16 * (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hlow (sq_nonneg (N : ℝ))
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hN_pos).ne'] at h
    linarith
  rw [le_div_iff₀ hθ_pos]
  linarith

theorem grid_div_le_mul_sqrt {n N : ℕ} {θ γ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hθ : 2 ≤ θ) (hγ : γ ≤ 1)
    (hgrid : 8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 = θ - γ) :
    (N : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by
  have hsq : (N : ℝ) ^ 2 ≤ (4 * Real.sqrt (n : ℝ)) ^ 2 := by
    have h1 := grid_div_sq_le_mul_div_theta hn hN hθ hγ hgrid
    have h2 : 16 * (n : ℝ) / θ ≤ 16 * (n : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by positivity) zero_lt_two hθ
    have h3 : (4 * Real.sqrt (n : ℝ)) ^ 2 = 16 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    linarith
  by_contra hlt
  have hlt' : 4 * Real.sqrt (n : ℝ) < (N : ℝ) := not_le.mp hlt
  have hsq_lt := pow_lt_pow_left₀ hlt' (by positivity) (by decide : 2 ≠ 0)
  linarith

theorem grid_div_sq_le_div_log {n N : ℕ} {ε₁ θ γ : ℝ}
    (hn : 2 ≤ n) (hN : 0 < N) (hε₁ : 0 < ε₁) (hθ_lo : Real.log (n : ℝ) / ε₁ ≤ θ)
    (hθ : 2 ≤ θ) (hγ : γ ≤ 1)
    (hgrid : 8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 = θ - γ) :
    (N : ℝ) ^ 2 ≤ 16 * ε₁ * (n : ℝ) / Real.log (n : ℝ) := by
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 := grid_div_sq_le_mul_div_theta (by omega : 0 < n) hN hθ hγ hgrid
  have h2 : 16 * (n : ℝ) / θ ≤ 16 * (n : ℝ) / (Real.log (n : ℝ) / ε₁) :=
    div_le_div_of_nonneg_left (by positivity) (div_pos hlog_pos hε₁) hθ_lo
  calc (N : ℝ) ^ 2 ≤ 16 * (n : ℝ) / θ := h1
    _ ≤ 16 * (n : ℝ) / (Real.log (n : ℝ) / ε₁) := h2
    _ = 16 * ε₁ * (n : ℝ) / Real.log (n : ℝ) := by rw [div_div_eq_mul_div]; ring

/-! ### Binomial law for cell node counts -/

theorem sum_cellNodeCount_eq_card_filter_biUnion {n N : ℕ}
    (ω : Fin n → EuclideanSpace ℝ (Fin 2)) (S : Finset (Fin N × Fin N))
    [DecidablePred (· ∈ ⋃ ij ∈ S, squareCell N ij)] :
    ∑ ij ∈ S, cellNodeCount ω ij =
      #{i : Fin n | ω i ∈ ⋃ ij ∈ S, squareCell N ij} := by
  classical
  have hsum : ∀ ij : Fin N × Fin N,
      cellNodeCount ω ij =
        ∑ i : Fin n, if ω i ∈ squareCell N ij then (1 : ℕ) else 0 := fun ij ↦ by
    rw [cellNodeCount_eq_card_filter, Finset.card_filter]
  simp_rw [hsum]
  rw [Finset.sum_comm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : ω i ∈ ⋃ ij ∈ S, squareCell N ij
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    obtain ⟨ij₀, hij₀_S, hij₀_mem⟩ := Set.mem_iUnion₂.mp hi
    rw [Finset.sum_eq_single ij₀]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd hij₀_mem h
    · intro ij _ hij_ne
      have hdisj := pairwiseDisjoint_squareCell N hij_ne
      have hnot : ω i ∉ squareCell N ij := Set.disjoint_right.mp hdisj hij₀_mem
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    · intro hnot; exact absurd hij₀_S hnot
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hnot : ω i ∉ squareCell N ij := fun hm ↦ hi (Set.mem_biUnion hij hm)
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

theorem nodeMeasure_real_biUnion_squareCell_eq {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1)
    (N : ℕ) (S : Finset (Fin N × Fin N)) :
    (nodeMeasure f).real (⋃ ij ∈ S, squareCell N ij) =
      ∑ ij ∈ S, (nodeMeasure f).real (squareCell N ij) := by
  let _ : IsProbabilityMeasure (nodeMeasure f) :=
    isProbabilityMeasure_nodeMeasure hf_meas hε₁ hf_bounds hf_int
  have hdisj : (S : Set (Fin N × Fin N)).PairwiseDisjoint (squareCell N) :=
    (pairwiseDisjoint_squareCell N).set_pairwise _
  exact measureReal_biUnion_finset hdisj (fun ij _ ↦ measurableSet_squareCell N ij)

theorem nodeMeasure_real_biUnion_squareCell_bounds {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1)
    (N : ℕ) (S : Finset (Fin N × Fin N)) :
    ε₁ * (S.card : ℝ) / (N : ℝ) ^ 2 ≤ (nodeMeasure f).real (⋃ ij ∈ S, squareCell N ij) ∧
      (nodeMeasure f).real (⋃ ij ∈ S, squareCell N ij) ≤ ε₂ * (S.card : ℝ) / (N : ℝ) ^ 2 := by
  rw [nodeMeasure_real_biUnion_squareCell_eq hf_meas hε₁ hf_bounds hf_int]
  have hcell : ∀ ij : Fin N × Fin N,
      ε₁ * (1 / (N : ℝ)) ^ 2 ≤ (nodeMeasure f).real (squareCell N ij) ∧
        (nodeMeasure f).real (squareCell N ij) ≤ ε₂ * (1 / (N : ℝ)) ^ 2 := fun ij ↦ by
    have h := nodeMeasure_real_apply hf_meas hε₁ hf_bounds (squareCell N ij)
      (measurableSet_squareCell N ij)
    rwa [uniformSquareMeasure_real_squareCell] at h
  have hlo : ∑ _ij ∈ S, ε₁ * (1 / (N : ℝ)) ^ 2 ≤
      ∑ ij ∈ S, (nodeMeasure f).real (squareCell N ij) :=
    Finset.sum_le_sum fun ij _ ↦ (hcell ij).1
  have hhi : ∑ ij ∈ S, (nodeMeasure f).real (squareCell N ij) ≤
      ∑ _ij ∈ S, ε₂ * (1 / (N : ℝ)) ^ 2 :=
    Finset.sum_le_sum fun ij _ ↦ (hcell ij).2
  simp only [Finset.sum_const, nsmul_eq_mul] at hlo hhi
  constructor
  · convert hlo using 1; ring
  · convert hhi using 1; ring

theorem nodeMeasure_real_le_one {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1) (s : Set (EuclideanSpace ℝ (Fin 2))) :
    (nodeMeasure f).real s ≤ 1 := by
  let _ : IsProbabilityMeasure (nodeMeasure f) :=
    isProbabilityMeasure_nodeMeasure hf_meas hε₁ hf_bounds hf_int
  exact measureReal_le_one

theorem hasLaw_sum_cellNodeCount {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1)
    (n N : ℕ) (S : Finset (Fin N × Fin N)) :
    HasLaw (fun ω : Fin n → EuclideanSpace ℝ (Fin 2) ↦ ∑ ij ∈ S, cellNodeCount ω ij)
      Bin(n, ⟨(nodeMeasure f).real (⋃ ij ∈ S, squareCell N ij),
        measureReal_nonneg, nodeMeasure_real_le_one hf_meas hε₁ hf_bounds hf_int _⟩)
      (sampleMeasure n f) := by
  classical
  let _ : IsProbabilityMeasure (nodeMeasure f) :=
    isProbabilityMeasure_nodeMeasure hf_meas hε₁ hf_bounds hf_int
  have hU_meas : MeasurableSet (⋃ ij ∈ S, squareCell N ij) :=
    Finset.measurableSet_biUnion S fun ij _ ↦ measurableSet_squareCell N ij
  have hlaw := hasLaw_card_filter_mem_uniformSample (ι := Fin n) (nodeMeasure f) hU_meas
  rw [Fintype.card_fin] at hlaw
  have hfun : (fun ω : Fin n → EuclideanSpace ℝ (Fin 2) ↦ ∑ ij ∈ S, cellNodeCount ω ij) =
      fun ω ↦ #{i : Fin n | ω i ∈ ⋃ ij ∈ S, squareCell N ij} := by
    ext ω; exact sum_cellNodeCount_eq_card_filter_biUnion ω S
  rw [sampleMeasure_def, hfun]
  exact hlaw

/-! ### Uniform-in-`q` and repaired fixed-`q` sparse-cell Chernoff bounds -/

theorem binomial_real_Iic_le_exp_mul (n k : ℕ) (p : unitInterval)
    (hk : 1 ≤ k) (hkn : (k : ℝ) ≤ (p : ℝ) * (n : ℝ)) :
    Bin(n, p).real (Set.Iic k) ≤
      (Real.exp 1 * ((p : ℝ) * (n : ℝ)) / (k : ℝ)) ^ k * Real.exp (-((p : ℝ) * (n : ℝ))) := by
  set μ : ℝ := (p : ℝ) * (n : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hμ_pos : 0 < μ := lt_of_lt_of_le hk_pos hkn
  rcases hkn.eq_or_lt with h_eq | h_lt
  · have hrhs : (Real.exp 1 * μ / (k : ℝ)) ^ k * Real.exp (-μ) = 1 := by
      rw [← h_eq, mul_div_cancel_right₀ _ hk_pos.ne', ← Real.exp_nat_mul, mul_one,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hrhs]
    exact measureReal_le_one
  · let δ : ℝ := 1 - (k : ℝ) / μ
    have hdiv_lt : (k : ℝ) / μ < 1 := (div_lt_one hμ_pos).mpr h_lt
    have hδ0 : 0 ≤ δ := sub_nonneg.mpr hdiv_lt.le
    have hδ1 : δ < 1 := by dsimp only [δ]; linarith [div_pos hk_pos hμ_pos]
    have hsub_eq : 1 - δ = (k : ℝ) / μ := by dsimp only [δ]; ring
    have hthresh : (1 - δ) * μ = (k : ℝ) := by
      rw [hsub_eq, div_mul_cancel₀ _ hμ_pos.ne']
    have hset : Set.Iic k = {j : ℕ | (j : ℝ) ≤ (1 - δ) * μ} := by
      ext j; simp only [Set.mem_Iic, Set.mem_ofPred_eq, hthresh, Nat.cast_le]
    have hchern := binomial_real_le_one_sub_mul_le_exp_bennettRate n p hδ0 hδ1
    rw [← hset] at hchern
    have harg : 1 + -δ = (k : ℝ) / μ := by linarith [hsub_eq]
    have hrate_eq : -μ * bennettRate (-δ) =
        (k : ℝ) * Real.log (Real.exp 1 * μ / (k : ℝ)) - μ := by
      rw [bennettRate_def, harg]
      have hlog_inv : Real.log ((k : ℝ) / μ) = -Real.log (μ / (k : ℝ)) := by
        rw [Real.log_div hk_pos.ne' hμ_pos.ne', Real.log_div hμ_pos.ne' hk_pos.ne']; ring
      have hlog_mul : Real.log (Real.exp 1 * μ / (k : ℝ)) = 1 + Real.log (μ / (k : ℝ)) := by
        rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (div_pos hμ_pos hk_pos).ne',
          Real.log_exp]
      rw [hlog_inv, hlog_mul]
      have hk_cancel : μ * ((k : ℝ) / μ) = (k : ℝ) := mul_div_cancel₀ _ hμ_pos.ne'
      calc -μ * ((k : ℝ) / μ * -Real.log (μ / (k : ℝ)) - -δ)
          = (μ * ((k : ℝ) / μ)) * Real.log (μ / (k : ℝ)) - μ * δ := by ring
        _ = (k : ℝ) * Real.log (μ / (k : ℝ)) - μ * (1 - (k : ℝ) / μ) := by rw [hk_cancel]
        _ = (k : ℝ) * Real.log (μ / (k : ℝ)) - μ + μ * ((k : ℝ) / μ) := by ring
        _ = (k : ℝ) * (1 + Real.log (μ / (k : ℝ))) - μ := by rw [hk_cancel]; ring
    have hexp_eq : Real.exp (-μ * bennettRate (-δ)) =
        (Real.exp 1 * μ / (k : ℝ)) ^ k * Real.exp (-μ) := by
      rw [hrate_eq, sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul,
        Real.exp_log (by positivity)]
    exact hchern.trans_eq hexp_eq

theorem measureReal_iInter_sparseCellEvent_le_uniform
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ D₂ α γ : ℝ} {ω : ℕ → ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1)
    {n N L : ℕ} (hn : 2 ≤ n) (hL : 1 ≤ L)
    (S : Finset (Fin N × Fin N)) (hS : 1 ≤ S.card)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hgrid : 8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ)
    (hD₂ : (n : ℝ) / (N : ℝ) ^ 2 ≤ D₂ * Real.log (n : ℝ))
    (hmean : (L : ℝ) ≤ ε₁ * ((n : ℝ) / (N : ℝ) ^ 2)) :
    (sampleMeasure n f).real (⋂ ij ∈ S, sparseCellEvent n N L ij) ≤
      ((Real.exp 1 * ε₂ * D₂ * Real.log (n : ℝ) / (L : ℝ)) ^ L *
        Real.exp (1 / 8) / (n : ℝ) ^ (1 / 8 : ℝ) / (Real.log (n : ℝ)) ^ (α / 8) *
        Real.exp (-(ω n / 8))) ^ S.card := by
  let _ : IsProbabilityMeasure (sampleMeasure n f) :=
    isProbabilityMeasure_sampleMeasure n hf_meas hε₁ hf_bounds hf_int
  have hN_pos : 0 < N := by
    by_contra hN0
    have hN0' : N = 0 := Nat.eq_zero_of_not_pos hN0
    subst hN0'
    have hcard0 : S.card = 0 := by rw [Finset.card_eq_zero]; exact Finset.eq_empty_of_isEmpty S
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hq_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have hε₁_le1 : ε₁ ≤ 1 := density_lower_le_one hf_meas hε₁ hf_bounds hf_int
  have h1_leε₂ : 1 ≤ ε₂ := one_le_density_upper hf_meas hε₁ hf_bounds hf_int
  have hε₁_le_ε₂ : ε₁ ≤ ε₂ := le_trans hε₁_le1 h1_leε₂
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hD₂_pos : 0 < D₂ := by
    have hdiv_pos : 0 < (n : ℝ) / (N : ℝ) ^ 2 := by positivity
    have hprod_pos : 0 < D₂ * Real.log (n : ℝ) := lt_of_lt_of_le hdiv_pos hD₂
    exact (mul_pos_iff_of_pos_right hlog_pos).mp hprod_pos
  have hsub : (⋂ ij ∈ S, sparseCellEvent n N L ij) ⊆
      {ω₀ : Fin n → EuclideanSpace ℝ (Fin 2) | ∑ ij ∈ S, cellNodeCount ω₀ ij ≤ L * S.card} := by
    intro ω₀ hω₀
    simp only [Set.mem_iInter, mem_sparseCellEvent] at hω₀
    calc ∑ ij ∈ S, cellNodeCount ω₀ ij ≤ ∑ _ij ∈ S, L :=
          Finset.sum_le_sum fun ij hij ↦ (hω₀ ij hij).le
      _ = L * S.card := by simp [mul_comm]
  have hmono : (sampleMeasure n f).real (⋂ ij ∈ S, sparseCellEvent n N L ij) ≤
      (sampleMeasure n f).real
        {ω₀ : Fin n → EuclideanSpace ℝ (Fin 2) | ∑ ij ∈ S, cellNodeCount ω₀ ij ≤ L * S.card} :=
    measureReal_mono hsub
  let p : unitInterval :=
    ⟨(nodeMeasure f).real (⋃ ij ∈ S, squareCell N ij),
      measureReal_nonneg, nodeMeasure_real_le_one hf_meas hε₁ hf_bounds hf_int _⟩
  have hlaw := hasLaw_sum_cellNodeCount hf_meas hε₁ hf_bounds hf_int n N S
  have hlaw_eq :
      (sampleMeasure n f).real
          {ω₀ : Fin n → EuclideanSpace ℝ (Fin 2) | ∑ ij ∈ S, cellNodeCount ω₀ ij ≤ L * S.card} =
        Bin(n, p).real (Set.Iic (L * S.card)) := by
    rw [hlaw.measureReal_eq (p := fun k : ℕ ↦ k ≤ L * S.card) measurableSet_Iic]
    rfl
  have hScard_le : (S.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hle : S.card ≤ Fintype.card (Fin N × Fin N) := Finset.card_le_univ S
    rw [Fintype.card_prod, Fintype.card_fin, ← sq] at hle
    exact_mod_cast hle
  let p_lo_val : ℝ := ε₁ * (S.card : ℝ) / (N : ℝ) ^ 2
  have hp_lo_pos : 0 < p_lo_val := by dsimp only [p_lo_val]; positivity
  have hp_lo_le1 : p_lo_val ≤ 1 := by
    dsimp only [p_lo_val]
    rw [div_le_one (sq_pos_of_pos hN_rpos)]
    calc ε₁ * (S.card : ℝ) ≤ 1 * (N : ℝ) ^ 2 :=
          mul_le_mul hε₁_le1 hScard_le (Nat.cast_nonneg _) zero_le_one
      _ = (N : ℝ) ^ 2 := one_mul _
  let p_lo : unitInterval := ⟨p_lo_val, hp_lo_pos.le, hp_lo_le1⟩
  have hp_lo_le_p : p_lo ≤ p := by
    change p_lo_val ≤ (nodeMeasure f).real (⋃ ij ∈ S, squareCell N ij)
    exact (nodeMeasure_real_biUnion_squareCell_bounds hf_meas hε₁ hf_bounds hf_int N S).1
  have hanti : Bin(n, p).real (Set.Iic (L * S.card)) ≤ Bin(n, p_lo).real (Set.Iic (L * S.card)) :=
    binomial_real_Iic_anti_prob n hp_lo_le_p (L * S.card)
  have hLq_pos : 1 ≤ L * S.card := Nat.mul_pos hL hS
  have hmean_prod : ((L * S.card : ℕ) : ℝ) ≤ (p_lo : ℝ) * (n : ℝ) := by
    have hmul : (L : ℝ) * (S.card : ℝ) ≤ (ε₁ * ((n : ℝ) / (N : ℝ) ^ 2)) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_right hmean (Nat.cast_nonneg _)
    have heq : (ε₁ * ((n : ℝ) / (N : ℝ) ^ 2)) * (S.card : ℝ) = (p_lo : ℝ) * (n : ℝ) := by
      change (ε₁ * ((n : ℝ) / (N : ℝ) ^ 2)) * (S.card : ℝ) =
        (ε₁ * (S.card : ℝ) / (N : ℝ) ^ 2) * (n : ℝ)
      ring
    simpa [Nat.cast_mul, heq] using hmul
  have hchern := binomial_real_Iic_le_exp_mul n (L * S.card) p_lo hLq_pos hmean_prod
  have hgrid_div : (n : ℝ) / (N : ℝ) ^ 2 = (thetaSeq ε₁ α ω n - γ) / 8 := by
    have heq : 8 * ((n : ℝ) / (N : ℝ) ^ 2) = thetaSeq ε₁ α ω n - γ := by
      rw [← hgrid]; ring
    linarith
  have hp_lo_mul : (p_lo : ℝ) * (n : ℝ) =
      (S.card : ℝ) / 8 * (Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n - ε₁ * γ) := by
    change (ε₁ * (S.card : ℝ) / (N : ℝ) ^ 2) * (n : ℝ) = _
    have hmul : ε₁ * ((Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n) / ε₁ - γ) =
        Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n - ε₁ * γ := by
      field_simp [hε₁.ne']
    calc (ε₁ * (S.card : ℝ) / (N : ℝ) ^ 2) * (n : ℝ)
        = (S.card : ℝ) * (ε₁ * ((n : ℝ) / (N : ℝ) ^ 2)) := by ring
      _ = (S.card : ℝ) * (ε₁ * ((thetaSeq ε₁ α ω n - γ) / 8)) := by rw [hgrid_div]
      _ = (S.card : ℝ) / 8 *
            (ε₁ * ((Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n) / ε₁ - γ)) := by
          rw [thetaSeq_def]; ring
      _ = (S.card : ℝ) / 8 *
            (Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n - ε₁ * γ) := by
          rw [hmul]
  have hbase_le :
      Real.exp 1 * ((p_lo : ℝ) * (n : ℝ)) / ((L * S.card : ℕ) : ℝ) ≤
        Real.exp 1 * ε₂ * D₂ * Real.log (n : ℝ) / (L : ℝ) := by
    have hbase_eq :
        Real.exp 1 * ((p_lo : ℝ) * (n : ℝ)) / ((L * S.card : ℕ) : ℝ) =
          Real.exp 1 * ε₁ * ((n : ℝ) / (N : ℝ) ^ 2) / (L : ℝ) := by
      change Real.exp 1 * ((ε₁ * (S.card : ℝ) / (N : ℝ) ^ 2) * (n : ℝ)) /
        ((L * S.card : ℕ) : ℝ) = _
      rw [Nat.cast_mul]
      field_simp [hq_pos.ne', hL_pos.ne', (sq_pos_of_pos hN_rpos).ne']
    rw [hbase_eq]
    have hnum_le : Real.exp 1 * ε₁ * ((n : ℝ) / (N : ℝ) ^ 2) ≤
        Real.exp 1 * ε₂ * (D₂ * Real.log (n : ℝ)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hε₁_le_ε₂ (Real.exp_pos 1).le)
        hD₂ (by positivity) (by positivity)
    calc Real.exp 1 * ε₁ * ((n : ℝ) / (N : ℝ) ^ 2) / (L : ℝ)
        ≤ Real.exp 1 * ε₂ * (D₂ * Real.log (n : ℝ)) / (L : ℝ) :=
          div_le_div_of_nonneg_right hnum_le hL_pos.le
      _ = Real.exp 1 * ε₂ * D₂ * Real.log (n : ℝ) / (L : ℝ) := by ring
  have hpow_le :
      (Real.exp 1 * ((p_lo : ℝ) * (n : ℝ)) / ((L * S.card : ℕ) : ℝ)) ^ (L * S.card) ≤
        ((Real.exp 1 * ε₂ * D₂ * Real.log (n : ℝ) / (L : ℝ)) ^ L) ^ S.card := by
    rw [← pow_mul]
    exact pow_le_pow_left₀ (by positivity) hbase_le (L * S.card)
  have hε₁γ_le1 : ε₁ * γ ≤ 1 := by
    calc ε₁ * γ ≤ 1 * 1 := mul_le_mul hε₁_le1 hγ.2.le hγ.1.le zero_le_one
      _ = 1 := one_mul 1
  have hexp_le :
      Real.exp (-((p_lo : ℝ) * (n : ℝ))) ≤
        (Real.exp (1 / 8) / (n : ℝ) ^ (1 / 8 : ℝ) / (Real.log (n : ℝ)) ^ (α / 8) *
          Real.exp (-(ω n / 8))) ^ S.card := by
    have hineq : -((p_lo : ℝ) * (n : ℝ)) ≤
        (S.card : ℝ) *
          (1 / 8 - Real.log (n : ℝ) / 8 - α * Real.log (Real.log (n : ℝ)) / 8 - ω n / 8) := by
      rw [hp_lo_mul]
      have hmul := mul_le_mul_of_nonneg_left hε₁γ_le1 (by positivity : 0 ≤ (S.card : ℝ) / 8)
      linarith
    have hrpow_n : ((n : ℝ) ^ (1 / 8 : ℝ))⁻¹ = Real.exp (-(Real.log (n : ℝ) / 8)) := by
      rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]; congr 1; ring
    have hrpow_log : ((Real.log (n : ℝ)) ^ (α / 8))⁻¹ =
        Real.exp (-(α * Real.log (Real.log (n : ℝ)) / 8)) := by
      rw [Real.rpow_def_of_pos hlog_pos, ← Real.exp_neg]; congr 1; ring
    have hinside :
        Real.exp (1 / 8 - Real.log (n : ℝ) / 8 - α * Real.log (Real.log (n : ℝ)) / 8 - ω n / 8) =
          Real.exp (1 / 8) / (n : ℝ) ^ (1 / 8 : ℝ) / (Real.log (n : ℝ)) ^ (α / 8) *
            Real.exp (-(ω n / 8)) := by
      rw [show (1 / 8 : ℝ) - Real.log (n : ℝ) / 8 - α * Real.log (Real.log (n : ℝ)) / 8 -
          ω n / 8 = 1 / 8 + (-(Real.log (n : ℝ) / 8)) +
          (-(α * Real.log (Real.log (n : ℝ)) / 8)) + (-(ω n / 8)) by ring,
        Real.exp_add, Real.exp_add, Real.exp_add, ← hrpow_n, ← hrpow_log]
      ring
    calc Real.exp (-((p_lo : ℝ) * (n : ℝ)))
        ≤ Real.exp ((S.card : ℝ) *
            (1 / 8 - Real.log (n : ℝ) / 8 - α * Real.log (Real.log (n : ℝ)) / 8 - ω n / 8)) :=
          Real.exp_le_exp.mpr hineq
      _ = (Real.exp (1 / 8 - Real.log (n : ℝ) / 8 - α * Real.log (Real.log (n : ℝ)) / 8 -
            ω n / 8)) ^ S.card := Real.exp_nat_mul _ _
      _ = (Real.exp (1 / 8) / (n : ℝ) ^ (1 / 8 : ℝ) / (Real.log (n : ℝ)) ^ (α / 8) *
            Real.exp (-(ω n / 8))) ^ S.card := by rw [hinside]
  calc (sampleMeasure n f).real (⋂ ij ∈ S, sparseCellEvent n N L ij)
      ≤ Bin(n, p_lo).real (Set.Iic (L * S.card)) := hmono.trans (hlaw_eq ▸ hanti)
    _ ≤ (Real.exp 1 * ((p_lo : ℝ) * (n : ℝ)) / ((L * S.card : ℕ) : ℝ)) ^ (L * S.card) *
          Real.exp (-((p_lo : ℝ) * (n : ℝ))) := hchern
    _ ≤ ((Real.exp 1 * ε₂ * D₂ * Real.log (n : ℝ) / (L : ℝ)) ^ L) ^ S.card *
          (Real.exp (1 / 8) / (n : ℝ) ^ (1 / 8 : ℝ) / (Real.log (n : ℝ)) ^ (α / 8) *
            Real.exp (-(ω n / 8))) ^ S.card := by
        exact mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (by positivity)
    _ = ((Real.exp 1 * ε₂ * D₂ * Real.log (n : ℝ) / (L : ℝ)) ^ L *
          Real.exp (1 / 8) / (n : ℝ) ^ (1 / 8 : ℝ) / (Real.log (n : ℝ)) ^ (α / 8) *
          Real.exp (-(ω n / 8))) ^ S.card := by
        rw [← mul_pow]; congr 1; ring

theorem measureReal_iInter_sparseCellEvent_le_repaired
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ D₂ α : ℝ} {ω : ℕ → ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1)
    (hD₂ : 0 < D₂) {L q : ℕ} (hL : 1 ≤ L) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N : ℕ, ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ →
      Real.log (n : ℝ) / ε₁ ≤ thetaSeq ε₁ α ω n →
      thetaSeq ε₁ α ω n ≤ D₂ * Real.log (n : ℝ) →
      ∀ S : Finset (Fin N × Fin N), S.card = q →
        (sampleMeasure n f).real (⋂ ij ∈ S, sparseCellEvent n N L ij) ≤
          C / ((n : ℝ) ^ ((q : ℝ) / 8) *
            (Real.log (n : ℝ)) ^ ((q : ℝ) * (α / 8 - (L : ℝ)))) *
          Real.exp (-((q : ℝ) * ω n / 8)) := by
  have hε₁_le1 : ε₁ ≤ 1 := density_lower_le_one hf_meas hε₁ hf_bounds hf_int
  have h1_leε₂ : 1 ≤ ε₂ := one_le_density_upper hf_meas hε₁ hf_bounds hf_int
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  let c₀ : ℝ := (Real.exp 1 * ε₂ * D₂ / (L : ℝ)) ^ L * Real.exp (1 / 8)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  refine ⟨c₀ ^ q, pow_pos hc₀_pos q, max 2 (Nat.ceil (Real.exp (8 * (L : ℝ) + 1)) + 1),
    fun n hn N γ hγ hgrid hθ_lo hθ_hi S hS_card ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_ge : 8 * (L : ℝ) + 1 ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp (8 * (L : ℝ) + 1) ≤ (n : ℝ) := by
      have hceil : (Nat.ceil (Real.exp (8 * (L : ℝ) + 1)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ 1) (le_trans (le_max_right _ _) hn)
      exact le_trans (Nat.le_ceil _) hceil
    calc 8 * (L : ℝ) + 1 = Real.log (Real.exp (8 * (L : ℝ) + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp
  have hn_div_D₂ : (n : ℝ) / (N : ℝ) ^ 2 ≤ D₂ * Real.log (n : ℝ) := by
    have h8 : 8 * ((n : ℝ) / (N : ℝ) ^ 2) = thetaSeq ε₁ α ω n - γ := by
      rw [← hgrid]; ring
    have hD₂_nn : 0 ≤ D₂ * Real.log (n : ℝ) := mul_nonneg hD₂.le hlog_pos.le
    linarith [hγ.1]
  have hmean : (L : ℝ) ≤ ε₁ * ((n : ℝ) / (N : ℝ) ^ 2) := by
    have h8 : 8 * ((n : ℝ) / (N : ℝ) ^ 2) = thetaSeq ε₁ α ω n - γ := by
      rw [← hgrid]; ring
    have hε₁θ : Real.log (n : ℝ) ≤ ε₁ * thetaSeq ε₁ α ω n := by
      have := mul_le_mul_of_nonneg_left hθ_lo hε₁.le
      rwa [mul_div_cancel₀ _ hε₁.ne'] at this
    have hε₁γ : ε₁ * γ ≤ 1 := by
      calc ε₁ * γ ≤ 1 * 1 := mul_le_mul hε₁_le1 hγ.2.le hγ.1.le zero_le_one
        _ = 1 := one_mul 1
    have h8_lo : 8 * (L : ℝ) ≤ ε₁ * (thetaSeq ε₁ α ω n - γ) := by
      have heq : ε₁ * (thetaSeq ε₁ α ω n - γ) = ε₁ * thetaSeq ε₁ α ω n - ε₁ * γ := by ring
      linarith
    have h8_rhs : ε₁ * (thetaSeq ε₁ α ω n - γ) = 8 * (ε₁ * ((n : ℝ) / (N : ℝ) ^ 2)) := by
      rw [← h8]; ring
    linarith
  have hunif := measureReal_iInter_sparseCellEvent_le_uniform hf_meas hε₁ hf_bounds hf_int hn2 hL
    S (hS_card ▸ hq) hγ hgrid hn_div_D₂ hmean
  rw [hS_card] at hunif
  refine hunif.trans_eq ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hbase_eq :
      (Real.exp 1 * ε₂ * D₂ * Real.log (n : ℝ) / (L : ℝ)) ^ L *
          Real.exp (1 / 8) / (n : ℝ) ^ (1 / 8 : ℝ) / (Real.log (n : ℝ)) ^ (α / 8) *
          Real.exp (-(ω n / 8)) =
        c₀ * ((Real.log (n : ℝ)) ^ (L : ℝ) / (Real.log (n : ℝ)) ^ (α / 8) /
          (n : ℝ) ^ (1 / 8 : ℝ) * Real.exp (-(ω n / 8))) := by
    dsimp only [c₀]
    rw [show Real.exp 1 * ε₂ * D₂ * Real.log (n : ℝ) / (L : ℝ) =
        (Real.exp 1 * ε₂ * D₂ / (L : ℝ)) * Real.log (n : ℝ) by ring,
      mul_pow, Real.rpow_natCast]
    ring
  have hn_pow : ((n : ℝ) ^ (1 / 8 : ℝ)) ^ q = (n : ℝ) ^ ((q : ℝ) / 8) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) q, ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  have hlog_pow :
      ((Real.log (n : ℝ)) ^ (L : ℝ)) ^ q / ((Real.log (n : ℝ)) ^ (α / 8)) ^ q =
        ((Real.log (n : ℝ)) ^ ((q : ℝ) * (α / 8 - (L : ℝ))))⁻¹ := by
    rw [← Real.rpow_natCast ((Real.log (n : ℝ)) ^ (L : ℝ)) q,
      ← Real.rpow_natCast ((Real.log (n : ℝ)) ^ (α / 8)) q,
      ← Real.rpow_mul hlog_pos.le, ← Real.rpow_mul hlog_pos.le,
      ← Real.rpow_sub hlog_pos, ← Real.rpow_neg hlog_pos.le]
    congr 1; ring
  have hexp_pow : (Real.exp (-(ω n / 8))) ^ q = Real.exp (-((q : ℝ) * ω n / 8)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hrest :
      ((Real.log (n : ℝ)) ^ (L : ℝ) / (Real.log (n : ℝ)) ^ (α / 8) /
          (n : ℝ) ^ (1 / 8 : ℝ) * Real.exp (-(ω n / 8))) ^ q =
        ((Real.log (n : ℝ)) ^ (L : ℝ)) ^ q / ((Real.log (n : ℝ)) ^ (α / 8)) ^ q /
          ((n : ℝ) ^ (1 / 8 : ℝ)) ^ q * (Real.exp (-(ω n / 8))) ^ q := by
    simp only [mul_pow, div_pow]
  rw [hbase_eq, mul_pow, hrest, hn_pow, hlog_pow, hexp_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end Papers.arxiv_2112_05641
