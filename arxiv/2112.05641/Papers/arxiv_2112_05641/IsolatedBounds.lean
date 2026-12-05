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

public import Papers.arxiv_2112_05641.BackboneEvents

/-!
# Probability Estimates for `I_n`, `J_n`, and `H_n`

This module formalizes the Section 4 probability estimates of Ganesan (`arXiv:2112.05641`):
the shared Case I/II/III union-bound summation lemma `sum_case_three_five_eight_bound`,
equation `(4.4)` (`ei_main_est`, `measureReal_inEvent_le`), equation `(4.11)`
(`fi_main_est`, `measureReal_jnEvent_le`), and equations `(4.13)` (`hn_est`,
`measureReal_hnEvent_ge_pow_ten` and `measureReal_hnEvent_ge`).
-/

public section

namespace Papers.arxiv_2112_05641

open Combinatorics.Grid SimpleGraph MeasureTheory ProbabilityTheory Set Finset
open scoped unitInterval ProbabilityTheory

section SharpFactorAndUnionSum

/-- Sharp per-cell base factor from `measureReal_iInter_sparseCellEvent_le_sharp`. -/
noncomputable def sharpBase (ε₂ D₂ α : ℝ) (ω : ℕ → ℝ) (n L : ℕ) : ℝ :=
  (Real.exp 1 * ε₂ * D₂ * Real.log (n : ℝ) / ((L - 1 : ℕ) : ℝ)) ^ (L - 1) *
    Real.exp (1 / 8) / (n : ℝ) ^ (1 / 8 : ℝ) / (Real.log (n : ℝ)) ^ (α / 8) *
    Real.exp (-(ω n / 8))

theorem sharpBase_def (ε₂ D₂ α : ℝ) (ω : ℕ → ℝ) (n L : ℕ) :
    sharpBase ε₂ D₂ α ω n L =
      (Real.exp 1 * ε₂ * D₂ * Real.log (n : ℝ) / ((L - 1 : ℕ) : ℝ)) ^ (L - 1) *
        Real.exp (1 / 8) / (n : ℝ) ^ (1 / 8 : ℝ) / (Real.log (n : ℝ)) ^ (α / 8) *
        Real.exp (-(ω n / 8)) := by rfl

private lemma exp_one_le_three' : Real.exp 1 ≤ 3 := by
  have h := Real.exp_bound' zero_le_one le_rfl (by decide : 0 < 2)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma log_ge_one_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have hexp : Real.exp 1 ≤ (n : ℝ) := le_trans exp_one_le_three' (by exact_mod_cast hn)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp

private lemma sharpBase_nonneg {ε₂ D₂ α : ℝ} {ω : ℕ → ℝ} (hε₂ : 0 ≤ ε₂) (hD₂ : 0 ≤ D₂)
    {n L : ℕ} (hn : 2 ≤ n) : 0 ≤ sharpBase ε₂ D₂ α ω n L := by
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  dsimp only [sharpBase]
  positivity

private lemma sharpBase_pow_eq {ε₂ D₂ α : ℝ} {ω : ℕ → ℝ}
    {n L q : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) :
    let c₀ := (Real.exp 1 * ε₂ * D₂ / ((L - 1 : ℕ) : ℝ)) ^ (L - 1) * Real.exp (1 / 8)
    (sharpBase ε₂ D₂ α ω n L) ^ q =
      c₀ ^ q * (Real.log (n : ℝ)) ^ ((q : ℝ) * ((L : ℝ) - 1 - α / 8)) /
        (n : ℝ) ^ ((q : ℝ) / 8) * Real.exp (-((q : ℝ) * ω n / 8)) := by
  intro c₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := log_ge_one_of_three_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hL1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ L)
  have hbase : sharpBase ε₂ D₂ α ω n L =
      c₀ * ((Real.log (n : ℝ)) ^ (L - 1) / (Real.log (n : ℝ)) ^ (α / 8)) /
        (n : ℝ) ^ (1 / 8 : ℝ) * Real.exp (-(ω n / 8)) := by
    dsimp only [sharpBase, c₀]
    rw [show Real.exp 1 * ε₂ * D₂ * Real.log (n : ℝ) / ((L - 1 : ℕ) : ℝ) =
      (Real.exp 1 * ε₂ * D₂ / ((L - 1 : ℕ) : ℝ)) * Real.log (n : ℝ) by ring, mul_pow]
    ring
  have hlog_pow :
      ((Real.log (n : ℝ)) ^ (L - 1) / (Real.log (n : ℝ)) ^ (α / 8)) ^ q =
        (Real.log (n : ℝ)) ^ ((q : ℝ) * ((L : ℝ) - 1 - α / 8)) := by
    rw [div_pow, ← pow_mul, ← Real.rpow_natCast (Real.log (n : ℝ)) ((L - 1) * q),
      ← Real.rpow_natCast ((Real.log (n : ℝ)) ^ (α / 8)) q,
      ← Real.rpow_mul hlog_pos.le, ← Real.rpow_sub hlog_pos]
    congr 1
    rw [Nat.cast_mul, hL1]
    ring
  have hn_pow : ((n : ℝ) ^ (1 / 8 : ℝ)) ^ q = (n : ℝ) ^ ((q : ℝ) / 8) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) q, ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  have hexp_pow : (Real.exp (-(ω n / 8))) ^ q = Real.exp (-((q : ℝ) * ω n / 8)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hbase, mul_pow, div_pow, mul_pow, hlog_pow, hn_pow, hexp_pow]

private lemma mul_log_le_nat_eventually {C : ℝ} (hC : 0 ≤ C) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n ≥ n₀, C * Real.log (n : ℝ) < (n : ℝ) := by
  let B : ℝ := 2 * C
  refine ⟨max 3 (Nat.ceil (B ^ 2) + 1), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_bd : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h := Real.log_le_rpow_div hn_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith [show Real.sqrt (n : ℝ) / (1 / 2 : ℝ) = 2 * Real.sqrt (n : ℝ) by ring]
  have hB : B < Real.sqrt (n : ℝ) := by
    have hn_gt : B ^ 2 < (n : ℝ) := by
      have hceil : (Nat.ceil (B ^ 2) : ℝ) < (n : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hn)
      exact lt_of_le_of_lt (Nat.le_ceil _) hceil
    rw [← Real.sqrt_sq (by positivity : 0 ≤ B)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  calc C * Real.log (n : ℝ) ≤ C * (2 * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_bd hC
    _ = B * Real.sqrt (n : ℝ) := by dsimp only [B]; ring
    _ < Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := mul_lt_mul_of_pos_right hB hsqrt_pos
    _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le

private lemma hmean_of_log {ε₁ α : ℝ} {ω : ℕ → ℝ} (hε₁ : 0 < ε₁) (hε₁_le1 : ε₁ ≤ 1)
    {n N L : ℕ} {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hlog : 8 * (L : ℝ) + 1 ≤ Real.log (n : ℝ))
    (hgrid : 8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ)
    (hθ_lo : Real.log (n : ℝ) / ε₁ ≤ thetaSeq ε₁ α ω n) :
    (L : ℝ) ≤ ε₁ * ((n : ℝ) / (N : ℝ) ^ 2) := by
  have h8 : 8 * ((n : ℝ) / (N : ℝ) ^ 2) = thetaSeq ε₁ α ω n - γ := by rw [← hgrid]; ring
  have hε₁θ : Real.log (n : ℝ) ≤ ε₁ * thetaSeq ε₁ α ω n := by
    have := mul_le_mul_of_nonneg_left hθ_lo hε₁.le
    rwa [mul_div_cancel₀ _ hε₁.ne'] at this
  have hε₁γ : ε₁ * γ ≤ 1 := by
    calc ε₁ * γ ≤ 1 * 1 := mul_le_mul hε₁_le1 hγ.2.le hγ.1.le zero_le_one
      _ = 1 := one_mul 1
  have h8_lo : 8 * (L : ℝ) ≤ ε₁ * (thetaSeq ε₁ α ω n - γ) := by
    linarith [show ε₁ * (thetaSeq ε₁ α ω n - γ) = ε₁ * thetaSeq ε₁ α ω n - ε₁ * γ by ring]
  have h8_rhs : ε₁ * (thetaSeq ε₁ α ω n - γ) = 8 * (ε₁ * ((n : ℝ) / (N : ℝ) ^ 2)) := by
    rw [← h8]; ring
  linarith

private lemma div_sq_le_of_theta_bound {D₂ : ℝ} (hD₂ : 0 < D₂)
    {n N : ℕ} (hn : 3 ≤ n) {θ γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hgrid : 8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 = θ - γ)
    (hθ_hi : θ ≤ D₂ * Real.log (n : ℝ)) :
    (n : ℝ) / (N : ℝ) ^ 2 ≤ D₂ * Real.log (n : ℝ) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [log_ge_one_of_three_le hn]
  have h8 : 8 * ((n : ℝ) / (N : ℝ) ^ 2) = θ - γ := by rw [← hgrid]; ring
  linarith [hγ.1, mul_nonneg hD₂.le hlog_pos.le]

theorem grid_size_ge_of_bound {D₂ : ℝ} (hD₂ : 0 < D₂) {M : ℕ} (hM : 1 ≤ M) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ K : ℕ, 1 ≤ K → ∀ θ γ : ℝ,
      γ ∈ Set.Ioo (0 : ℝ) 1 →
      8 * (n : ℝ) * (1 / ((K * M : ℕ) : ℝ)) ^ 2 = θ - γ →
      θ ≤ D₂ * Real.log (n : ℝ) → 4 * M ≤ K * M := by
  obtain ⟨n₁, hn₁_3, hn₁⟩ := mul_log_le_nat_eventually
    (C := 2 * (M : ℝ) ^ 2 * D₂) (by positivity)
  refine ⟨n₁, hn₁_3, fun n hn K hK θ γ hγ hgrid hθ ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans hn₁_3 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [log_ge_one_of_three_le hn3]
  have hKM_pos : 0 < K * M := Nat.mul_pos hK hM
  have hKM_rpos : (0 : ℝ) < ((K * M : ℕ) : ℝ) := by exact_mod_cast hKM_pos
  have h8 : 8 * (n : ℝ) / ((K * M : ℕ) : ℝ) ^ 2 = θ - γ := by
    rw [← hgrid]; ring
  have hlt : 8 * (n : ℝ) / ((K * M : ℕ) : ℝ) ^ 2 < D₂ * Real.log (n : ℝ) := by linarith [hγ.1]
  have hlt2 : 8 * (n : ℝ) < D₂ * Real.log (n : ℝ) * ((K * M : ℕ) : ℝ) ^ 2 :=
    (div_lt_iff₀ (sq_pos_of_pos hKM_rpos)).mp hlt
  have hlt3 : 16 * (M : ℝ) ^ 2 * (D₂ * Real.log (n : ℝ)) < 8 * (n : ℝ) := by
    calc 16 * (M : ℝ) ^ 2 * (D₂ * Real.log (n : ℝ))
        = 8 * ((2 * (M : ℝ) ^ 2 * D₂) * Real.log (n : ℝ)) := by ring
      _ < 8 * (n : ℝ) := mul_lt_mul_of_pos_left (hn₁ n hn) (by norm_num)
  have hsq : ((4 * M : ℕ) : ℝ) ^ 2 < ((K * M : ℕ) : ℝ) ^ 2 := by
    have h1 : (4 * (M : ℝ)) ^ 2 * (D₂ * Real.log (n : ℝ)) <
        (D₂ * Real.log (n : ℝ)) * ((K * M : ℕ) : ℝ) ^ 2 := by
      have : (4 * (M : ℝ)) ^ 2 = 16 * (M : ℝ) ^ 2 := by ring
      rw [this]
      exact lt_trans hlt3 hlt2
    have h2 : (4 * (M : ℝ)) ^ 2 < ((K * M : ℕ) : ℝ) ^ 2 := by
      rw [mul_comm (D₂ * Real.log (n : ℝ))] at h1
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h2
  have h4M_lt : 4 * M < K * M := by
    by_contra hle
    have hle' : ((K * M : ℕ) : ℝ) ≤ ((4 * M : ℕ) : ℝ) := by exact_mod_cast not_lt.mp hle
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hle' 2
    linarith
  exact h4M_lt.le

/-- Shared Case I / II / III union-bound sum for per-cell events with `q = 3, 5, 8` sparse-cell
bounds involving `sharpBase`. -/
theorem sum_case_three_five_eight_bound
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ D₂ α : ℝ} {ω : ℕ → ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1)
    (hD₂ : 0 < D₂) {L M : ℕ} (hL : 2 ≤ L) (hM : 1 ≤ M) (hα : 8 * (L : ℝ) - 1 ≤ α)
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop)
    {Cmult : ℝ} (hCmult : 0 < Cmult)
    (val : ∀ (_n K : ℕ), Fin (K * M) × Fin (K * M) → ℝ)
    (hnn : ∀ n K A, 0 ≤ val n K A)
    (hbound : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ K : ℕ, 1 ≤ K →
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      8 * (n : ℝ) * (1 / ((K * M : ℕ) : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ →
      Real.log (n : ℝ) / ε₁ ≤ thetaSeq ε₁ α ω n →
      thetaSeq ε₁ α ω n ≤ D₂ * Real.log (n : ℝ) →
      (∀ A : Fin (K * M) × Fin (K * M),
        val n K A ≤ Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 3) ∧
      (∀ A : Fin (K * M) × Fin (K * M), ¬ isCaseI (K * M) A →
        val n K A ≤ Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 5) ∧
      (∀ A : Fin (K * M) × Fin (K * M), isCaseIII (K * M) A →
        val n K A ≤ Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 8)) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ K : ℕ, 1 ≤ K →
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      8 * (n : ℝ) * (1 / ((K * M : ℕ) : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ →
      Real.log (n : ℝ) / ε₁ ≤ thetaSeq ε₁ α ω n →
      thetaSeq ε₁ α ω n ≤ D₂ * Real.log (n : ℝ) →
      ∑ A : Fin (K * M) × Fin (K * M), val n K A ≤
        C / (Real.log (n : ℝ)) ^ (α - 8 * (L : ℝ) + 1) * Real.exp (-(3 * ω n / 8)) := by
  classical
  have hε₁_le1 : ε₁ ≤ 1 := density_lower_le_one hf_meas hε₁ hf_bounds hf_int
  have h1_leε₂ : 1 ≤ ε₂ := one_le_density_upper hf_meas hε₁ hf_bounds hf_int
  have hε₂_pos : 0 < ε₂ := lt_of_lt_of_le zero_lt_one h1_leε₂
  let c₀ : ℝ := (Real.exp 1 * ε₂ * D₂ / ((L - 1 : ℕ) : ℝ)) ^ (L - 1) * Real.exp (1 / 8)
  have hc₀_pos : 0 < c₀ := by
    have : 1 ≤ L - 1 := by omega
    dsimp only [c₀]; positivity
  let β : ℝ := α - 8 * (L : ℝ) + 1
  have hβ_nn : 0 ≤ β := by dsimp only [β]; linarith
  let C : ℝ := 2 + 16 * ε₁ * Cmult * c₀ ^ 8
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  obtain ⟨nb, hnb⟩ := hbound
  obtain ⟨n₁, _, hn₁⟩ := mul_log_rpow_le_rpow_eventually
    (C := 16 * Cmult * c₀ ^ 3) (a := β) (δ := 3 / 8) (by positivity) (by norm_num)
  obtain ⟨n₂, _, hn₂⟩ := mul_log_rpow_le_rpow_eventually
    (C := 48 * Cmult * c₀ ^ 5) (a := β) (δ := 1 / 8) (by positivity) (by norm_num)
  have hω_ev : ∃ n₃ : ℕ, ∀ n ≥ n₃, 0 ≤ ω n := Filter.eventually_atTop.mp (hω.eventually_ge_atTop 0)
  obtain ⟨n₃, hn₃⟩ := hω_ev
  let n_exp2 : ℕ := Nat.ceil (Real.exp 2) + 1
  let n₀ : ℕ := max nb (max (max n₁ n₂) (max n₃ (max 3 n_exp2)))
  refine ⟨C, hC_pos, n₀, fun n hn K hK γ hγ hgrid hθ_lo hθ_hi ↦ ?_⟩
  have hn_nb : nb ≤ n := le_trans (le_max_left _ _) hn
  have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) hn))
  have hn_n2 : n₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) hn))
  have hn_n3 : n₃ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) hn))
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
  have hn_exp2 : n_exp2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
  have hωn_nn : 0 ≤ ω n := hn₃ n hn_n3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := log_ge_one_of_three_le hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog_ge2 : 2 ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp 2 ≤ (n : ℝ) := by
      have : (Nat.ceil (Real.exp 2) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ 1) hn_exp2
      exact le_trans (Nat.le_ceil _) this
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 2) hexp
  have hθ_ge2 : 2 ≤ thetaSeq ε₁ α ω n := by
    have hε₁θ : Real.log (n : ℝ) ≤ ε₁ * thetaSeq ε₁ α ω n := by
      have := mul_le_mul_of_nonneg_left hθ_lo hε₁.le
      rwa [mul_div_cancel₀ _ hε₁.ne'] at this
    have hε₁_le : ε₁ * thetaSeq ε₁ α ω n ≤ 1 * thetaSeq ε₁ α ω n := by
      refine mul_le_mul_of_nonneg_right hε₁_le1 ?_
      exact le_trans (by positivity) hθ_lo
    linarith
  let N := K * M
  have hN_pos : 0 < N := Nat.mul_pos hK hM
  have hN_sqrt : (N : ℝ) ≤ 4 * Real.sqrt (n : ℝ) :=
    grid_div_le_mul_sqrt (by omega) hN_pos hθ_ge2 hγ.2.le hgrid
  have hN_sq : (N : ℝ) ^ 2 ≤ 16 * ε₁ * (n : ℝ) / Real.log (n : ℝ) :=
    grid_div_sq_le_div_log (by omega) hN_pos hε₁ hθ_lo hθ_ge2 hγ.2.le hgrid
  obtain ⟨hb1, hb2, hb3⟩ := hnb n hn_nb K hK γ hγ hgrid hθ_lo hθ_hi
  have hsplit : ∑ A : Fin N × Fin N, val n K A ≤
      (∑ A ∈ Finset.univ.filter (isCaseI N), val n K A) +
      (∑ A ∈ Finset.univ.filter (isCaseII N), val n K A) +
      (∑ A ∈ Finset.univ.filter (isCaseIII N), val n K A) := by
    have hpw : ∀ A : Fin N × Fin N, val n K A ≤
        (if isCaseI N A then val n K A else 0) +
        (if isCaseII N A then val n K A else 0) +
        (if isCaseIII N A then val n K A else 0) := fun A ↦ by
      have ha := hnn n K A
      rcases caseI_or_caseII_or_caseIII N A with h | h | h <;>
        [simp only [h, ↓reduceIte];
         simp only [h, ↓reduceIte];
         simp only [h, ↓reduceIte]] <;>
        split_ifs <;> linarith
    have hsum := Finset.sum_le_sum fun A (_ : A ∈ Finset.univ) ↦ hpw A
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
    exact hsum
  have hexp_le : ∀ q : ℕ, 3 ≤ q →
      Real.exp (-((q : ℝ) * ω n / 8)) ≤ Real.exp (-(3 * ω n / 8)) := fun q hq ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have := mul_le_mul_of_nonneg_right hq3 hωn_nn
    linarith
  have hlog_nonpos : (L : ℝ) - 1 - α / 8 ≤ 0 := by linarith
  have hlog_pow_le1 : ∀ q : ℕ,
      (Real.log (n : ℝ)) ^ ((q : ℝ) * ((L : ℝ) - 1 - α / 8)) ≤ 1 := fun q ↦ by
    have hle := Real.rpow_le_rpow_of_exponent_le hlog_ge1
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q) hlog_nonpos)
    simpa using hle
  have hlogβ_pos : 0 < (Real.log (n : ℝ)) ^ β := Real.rpow_pos_of_pos hlog_pos β
  have hterm1 : ∑ A ∈ Finset.univ.filter (isCaseI N), val n K A ≤
      1 / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω n / 8)) := by
    have hcard : ((Finset.univ.filter (isCaseI N)).card : ℝ) ≤ 16 := by
      exact_mod_cast card_filter_isCaseI_le N
    have hsum_le : ∑ A ∈ Finset.univ.filter (isCaseI N), val n K A ≤
        16 * (Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 3) := by
      calc ∑ A ∈ Finset.univ.filter (isCaseI N), val n K A
          ≤ ∑ _A ∈ Finset.univ.filter (isCaseI N), Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 3 :=
            Finset.sum_le_sum fun A _ ↦ hb1 A
        _ = ((Finset.univ.filter (isCaseI N)).card : ℝ) *
              (Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 16 * (Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 3) := by
            refine mul_le_mul_of_nonneg_right hcard <| mul_nonneg hCmult.le ?_
            exact pow_nonneg (sharpBase_nonneg hε₂_pos.le hD₂.le (by omega)) 3
    have hpow3 := sharpBase_pow_eq (ε₂ := ε₂) (D₂ := D₂) (α := α) (ω := ω) (n := n) (L := L)
      (q := 3) hn3 hL
    have hbd3 : 16 * (Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 3) ≤
        16 * Cmult * c₀ ^ 3 / (n : ℝ) ^ (3 / 8 : ℝ) * Real.exp (-(3 * ω n / 8)) := by
      rw [hpow3]
      simp only [Nat.cast_ofNat]
      have hlog3 : (Real.log (n : ℝ)) ^ ((3 : ℝ) * ((L : ℝ) - 1 - α / 8)) ≤ 1 := by
        simpa using hlog_pow_le1 3
      calc 16 * (Cmult * (c₀ ^ 3 * (Real.log (n : ℝ)) ^ ((3 : ℝ) * ((L : ℝ) - 1 - α / 8)) /
            (n : ℝ) ^ (3 / 8 : ℝ) * Real.exp (-(3 * ω n / 8))))
          ≤ 16 * (Cmult * (c₀ ^ 3 * 1 / (n : ℝ) ^ (3 / 8 : ℝ) * Real.exp (-(3 * ω n / 8)))) := by
            gcongr
        _ = 16 * Cmult * c₀ ^ 3 / (n : ℝ) ^ (3 / 8 : ℝ) * Real.exp (-(3 * ω n / 8)) := by ring
    have hmul_log : 16 * Cmult * c₀ ^ 3 * (Real.log (n : ℝ)) ^ β ≤ (n : ℝ) ^ (3 / 8 : ℝ) :=
      hn₁ n hn_n1
    have hcoeff_le : 16 * Cmult * c₀ ^ 3 / (n : ℝ) ^ (3 / 8 : ℝ) ≤ 1 / (Real.log (n : ℝ)) ^ β := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) hlogβ_pos, one_mul]
      exact hmul_log
    exact hsum_le.trans (hbd3.trans (mul_le_mul_of_nonneg_right hcoeff_le (Real.exp_pos _).le))
  have hterm2 : ∑ A ∈ Finset.univ.filter (isCaseII N), val n K A ≤
      1 / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω n / 8)) := by
    have hcard : ((Finset.univ.filter (isCaseII N)).card : ℝ) ≤ 12 * (N : ℝ) := by
      exact_mod_cast card_filter_isCaseII_le N
    have hsum_le : ∑ A ∈ Finset.univ.filter (isCaseII N), val n K A ≤
        12 * (N : ℝ) * (Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 5) := by
      calc ∑ A ∈ Finset.univ.filter (isCaseII N), val n K A
          ≤ ∑ _A ∈ Finset.univ.filter (isCaseII N), Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 5 :=
            Finset.sum_le_sum fun A hA ↦
              hb2 A ((isCaseII_iff N A).mp (Finset.mem_filter.mp hA).2).1
        _ = ((Finset.univ.filter (isCaseII N)).card : ℝ) *
              (Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 5) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 12 * (N : ℝ) * (Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 5) := by
            refine mul_le_mul_of_nonneg_right hcard <| mul_nonneg hCmult.le ?_
            exact pow_nonneg (sharpBase_nonneg hε₂_pos.le hD₂.le (by omega)) 5
    have hpow5 := sharpBase_pow_eq (ε₂ := ε₂) (D₂ := D₂) (α := α) (ω := ω) (n := n) (L := L)
      (q := 5) hn3 hL
    have hrpow_div : Real.sqrt (n : ℝ) / (n : ℝ) ^ (5 / 8 : ℝ) = ((n : ℝ) ^ (1 / 8 : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos, ← Real.rpow_neg hn_pos.le]
      congr 1; norm_num
    have hbd5 : 12 * (N : ℝ) * (Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 5) ≤
        48 * Cmult * c₀ ^ 5 / (n : ℝ) ^ (1 / 8 : ℝ) * Real.exp (-(3 * ω n / 8)) := by
      rw [hpow5]
      simp only [Nat.cast_ofNat]
      have hlog5 : (Real.log (n : ℝ)) ^ ((5 : ℝ) * ((L : ℝ) - 1 - α / 8)) ≤ 1 := by
        simpa using hlog_pow_le1 5
      have hexp5 : Real.exp (-(5 * ω n / 8)) ≤ Real.exp (-(3 * ω n / 8)) := by
        simpa using hexp_le 5 (by decide)
      calc 12 * (N : ℝ) * (Cmult * (c₀ ^ 5 * (Real.log (n : ℝ)) ^ ((5 : ℝ) *
              ((L : ℝ) - 1 - α / 8)) / (n : ℝ) ^ (5 / 8 : ℝ) *
            Real.exp (-(5 * ω n / 8))))
          ≤ 12 * (4 * Real.sqrt (n : ℝ)) *
              (Cmult * (c₀ ^ 5 * 1 / (n : ℝ) ^ (5 / 8 : ℝ) * Real.exp (-(3 * ω n / 8)))) := by
            gcongr
        _ = 48 * Cmult * c₀ ^ 5 * (Real.sqrt (n : ℝ) / (n : ℝ) ^ (5 / 8 : ℝ)) *
              Real.exp (-(3 * ω n / 8)) := by ring
        _ = 48 * Cmult * c₀ ^ 5 / (n : ℝ) ^ (1 / 8 : ℝ) * Real.exp (-(3 * ω n / 8)) := by
            rw [hrpow_div]; simp only [div_eq_mul_inv]
    have hmul_log : 48 * Cmult * c₀ ^ 5 * (Real.log (n : ℝ)) ^ β ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
      hn₂ n hn_n2
    have hcoeff_le : 48 * Cmult * c₀ ^ 5 / (n : ℝ) ^ (1 / 8 : ℝ) ≤ 1 / (Real.log (n : ℝ)) ^ β := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) hlogβ_pos, one_mul]
      exact hmul_log
    exact hsum_le.trans (hbd5.trans (mul_le_mul_of_nonneg_right hcoeff_le (Real.exp_pos _).le))
  have hterm3 : ∑ A ∈ Finset.univ.filter (isCaseIII N), val n K A ≤
      16 * ε₁ * Cmult * c₀ ^ 8 / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω n / 8)) := by
    have hcard : ((Finset.univ.filter (isCaseIII N)).card : ℝ) ≤ (N : ℝ) ^ 2 := by
      exact_mod_cast card_filter_isCaseIII_le N
    have hsum_le : ∑ A ∈ Finset.univ.filter (isCaseIII N), val n K A ≤
        (N : ℝ) ^ 2 * (Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 8) := by
      calc ∑ A ∈ Finset.univ.filter (isCaseIII N), val n K A
          ≤ ∑ _A ∈ Finset.univ.filter (isCaseIII N), Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 8 :=
            Finset.sum_le_sum fun A hA ↦ hb3 A (Finset.mem_filter.mp hA).2
        _ = ((Finset.univ.filter (isCaseIII N)).card : ℝ) *
              (Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 8) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) ^ 2 * (Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 8) := by
            refine mul_le_mul_of_nonneg_right hcard <| mul_nonneg hCmult.le ?_
            exact pow_nonneg (sharpBase_nonneg hε₂_pos.le hD₂.le (by omega)) 8
    have hpow8 := sharpBase_pow_eq (ε₂ := ε₂) (D₂ := D₂) (α := α) (ω := ω) (n := n) (L := L)
      (q := 8) hn3 hL
    have hexp8 : Real.exp (-(((8 : ℕ) : ℝ) * ω n / 8)) ≤ Real.exp (-(3 * ω n / 8)) :=
      hexp_le 8 (by decide)
    have hlog8_le :
        (Real.log (n : ℝ)) ^ (((8 : ℕ) : ℝ) * ((L : ℝ) - 1 - α / 8)) / Real.log (n : ℝ) ≤
          1 / (Real.log (n : ℝ)) ^ β := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (Real.log (n : ℝ)), ← Real.rpow_add hlog_pos,
        one_div, ← Real.rpow_neg hlog_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hlog_ge1 ?_
      dsimp only [β]
      norm_num
      linarith
    have hn_8 : (n : ℝ) / (n : ℝ) ^ (((8 : ℕ) : ℝ) / 8) = 1 := by
      rw [show (((8 : ℕ) : ℝ) / 8) = 1 by norm_num, Real.rpow_one, div_self hn_pos.ne']
    calc ∑ A ∈ Finset.univ.filter (isCaseIII N), val n K A
        ≤ (N : ℝ) ^ 2 * (Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 8) := hsum_le
      _ = (N : ℝ) ^ 2 * (Cmult * (c₀ ^ 8 * (Real.log (n : ℝ)) ^ (((8 : ℕ) : ℝ) *
              ((L : ℝ) - 1 - α / 8)) / (n : ℝ) ^ (((8 : ℕ) : ℝ) / 8) *
            Real.exp (-(((8 : ℕ) : ℝ) * ω n / 8)))) := by rw [hpow8]
      _ ≤ (16 * ε₁ * (n : ℝ) / Real.log (n : ℝ)) * (Cmult * (c₀ ^ 8 *
            (Real.log (n : ℝ)) ^ (((8 : ℕ) : ℝ) * ((L : ℝ) - 1 - α / 8)) /
            (n : ℝ) ^ (((8 : ℕ) : ℝ) / 8) * Real.exp (-(3 * ω n / 8)))) := by
            gcongr
      _ = 16 * ε₁ * Cmult * c₀ ^ 8 * ((n : ℝ) / (n : ℝ) ^ (((8 : ℕ) : ℝ) / 8)) *
            ((Real.log (n : ℝ)) ^ (((8 : ℕ) : ℝ) * ((L : ℝ) - 1 - α / 8)) / Real.log (n : ℝ)) *
            Real.exp (-(3 * ω n / 8)) := by ring
      _ ≤ 16 * ε₁ * Cmult * c₀ ^ 8 * 1 * (1 / (Real.log (n : ℝ)) ^ β) *
            Real.exp (-(3 * ω n / 8)) := by
            rw [hn_8]
            gcongr
      _ = 16 * ε₁ * Cmult * c₀ ^ 8 / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω n / 8)) := by
            ring
  have hsum_all :
      (∑ A ∈ Finset.univ.filter (isCaseI N), val n K A) +
      (∑ A ∈ Finset.univ.filter (isCaseII N), val n K A) +
      (∑ A ∈ Finset.univ.filter (isCaseIII N), val n K A) ≤
        C / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω n / 8)) := by
    calc (∑ A ∈ Finset.univ.filter (isCaseI N), val n K A) +
          (∑ A ∈ Finset.univ.filter (isCaseII N), val n K A) +
          (∑ A ∈ Finset.univ.filter (isCaseIII N), val n K A)
        ≤ 1 / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω n / 8)) +
            1 / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω n / 8)) +
            16 * ε₁ * Cmult * c₀ ^ 8 / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω n / 8)) := by
          linarith [hterm1, hterm2, hterm3]
      _ = C / (Real.log (n : ℝ)) ^ β * Real.exp (-(3 * ω n / 8)) := by
          dsimp only [C]; ring
  exact hsplit.trans hsum_all

end SharpFactorAndUnionSum

section IsolatedDenseBounds

/-- Cells within `intLInfDist ≤ 2 * M` of cell `A` in `Fin N × Fin N`. -/
def ballCells (N M : ℕ) (A : Fin N × Fin N) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun ij ↦ intLInfDist (gridCoord N A) (gridCoord N ij) ≤ 2 * M

theorem ballCells_def (N M : ℕ) (A : Fin N × Fin N) :
    ballCells N M A =
      Finset.univ.filter fun ij ↦ intLInfDist (gridCoord N A) (gridCoord N ij) ≤ 2 * M := by rfl

@[simp]
theorem mem_ballCells {N M : ℕ} {A ij : Fin N × Fin N} :
    ij ∈ ballCells N M A ↔ intLInfDist (gridCoord N A) (gridCoord N ij) ≤ 2 * M := by
  simp [ballCells_def]

theorem card_ballCells_le (N M : ℕ) (A : Fin N × Fin N) :
    (ballCells N M A).card ≤ (4 * M + 1) ^ 2 := by
  let f : Fin N × Fin N → Fin (4 * M + 1) × Fin (4 * M + 1) := fun ij ↦
    if h : ij ∈ ballCells N M A then
      (⟨((ij.1.1 : ℤ) - (A.1.1 : ℤ) + 2 * (M : ℤ)).toNat, by
          have h0 := (intLInfDist_le_iff.mp (mem_ballCells.mp h)) 0
          simp only [gridCoord_apply_zero] at h0
          omega⟩,
       ⟨((ij.2.1 : ℤ) - (A.2.1 : ℤ) + 2 * (M : ℤ)).toNat, by
          have h1 := (intLInfDist_le_iff.mp (mem_ballCells.mp h)) 1
          simp only [gridCoord_apply_one] at h1
          omega⟩)
    else (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩)
  have hinj : Set.InjOn f (ballCells N M A : Set (Fin N × Fin N)) := by
    intro u hu v hv hEq
    rw [Finset.mem_coe] at hu hv
    have hu0 := (intLInfDist_le_iff.mp (mem_ballCells.mp hu)) 0
    have hu1 := (intLInfDist_le_iff.mp (mem_ballCells.mp hu)) 1
    have hv0 := (intLInfDist_le_iff.mp (mem_ballCells.mp hv)) 0
    have hv1 := (intLInfDist_le_iff.mp (mem_ballCells.mp hv)) 1
    simp only [gridCoord_apply_zero, gridCoord_apply_one] at hu0 hu1 hv0 hv1
    dsimp only [f] at hEq
    rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hv)] at hEq
    have hfst : ((u.1.1 : ℤ) - (A.1.1 : ℤ) + 2 * (M : ℤ)).toNat =
        ((v.1.1 : ℤ) - (A.1.1 : ℤ) + 2 * (M : ℤ)).toNat :=
      congrArg (fun p : Fin (4 * M + 1) × Fin (4 * M + 1) ↦ p.1.1) hEq
    have hsnd : ((u.2.1 : ℤ) - (A.2.1 : ℤ) + 2 * (M : ℤ)).toNat =
        ((v.2.1 : ℤ) - (A.2.1 : ℤ) + 2 * (M : ℤ)).toNat :=
      congrArg (fun p : Fin (4 * M + 1) × Fin (4 * M + 1) ↦ p.2.1) hEq
    ext <;> omega
  have hle : (ballCells N M A).card ≤
      (Finset.univ : Finset (Fin (4 * M + 1) × Fin (4 * M + 1))).card :=
    Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa [Fintype.card_prod, Fintype.card_fin, sq] using hle

private lemma card_powersetCard_le_pow {α : Type*} (s : Finset α) (q : ℕ) :
    (s.powersetCard q).card ≤ s.card ^ q := by
  rw [Finset.card_powersetCard]
  rcases q with _ | q
  · simp
  · rw [Nat.choose_eq_descFactorial_div_factorial]
    exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow _ _)

private lemma inCellEvent_subset_biUnion_powersetCard {n M K L q : ℕ}
    (hM : 2 ≤ M) (hK : 1 ≤ K) (hKM : 4 * M ≤ K * M) (A : Fin (K * M) × Fin (K * M))
    (hq : q ≤ 3 ∨ (q ≤ 5 ∧ ¬ isCaseI (K * M) A) ∨ (q ≤ 8 ∧ isCaseIII (K * M) A)) :
    inCellEvent n (K * M) M K L rfl A ⊆
      ⋃ S ∈ (ballCells (K * M) M A).powersetCard q,
        ⋂ ij ∈ S, sparseCellEvent n (K * M) L ij := by
  intro ω₀ hω₀
  rw [mem_inCellEvent] at hω₀
  obtain ⟨hF, hA_d, B, hB_is, hne_B⟩ := hω₀
  obtain ⟨B₀, hB₀_ex, hB₀_lr, hB₀_tb, hB₀_iso⟩ :=
    backbone_component_unique_and_isolated (by omega : 0 < M) hK rfl hF
  have hB₀_is : IsBackboneComp (K * M) M K rfl (isDenseCell L ω₀) B₀ :=
    (isBackboneComp_def _ _ _ _ _ _).mpr ⟨hB₀_ex, hB₀_lr, hB₀_tb⟩
  have hBB₀ : B₀ = B := IsBackboneComp.unique hK rfl hB₀_is hB_is
  have hiso : ∀ z ∈ denseComp (K * M) (isDenseCell L ω₀) A,
      intLInfDist (gridCoord (K * M) A) (gridCoord (K * M) z) ≤ 2 * M - 1 :=
    fun z hz ↦ hB₀_iso A z hA_d (hBB₀.symm ▸ hne_B) hz
  have hncard : q ≤ (surroundingBoundary (K * M) (isDenseCell L ω₀) A ∩
      inBox (K * M) (K * M)).ncard := by
    rcases hq with hq3 | ⟨hq5, hnotI⟩ | ⟨hq8, hIII⟩
    · exact hq3.trans (card_surroundingBoundary_inter_inBox_ge_three hM hKM hA_d hiso)
    · exact hq5.trans (card_surroundingBoundary_inter_inBox_ge_five hM hKM hA_d hnotI hiso)
    · exact hq8.trans (card_surroundingBoundary_inter_inBox_ge_eight hM hKM hA_d hIII hiso)
  obtain ⟨S, hS_card, hS_mem⟩ :=
    exists_sparse_ballCells_subset_of_isolated (by omega : 1 ≤ M) hiso hncard
  refine Set.mem_iUnion₂.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨?_, hS_card⟩,
    Set.mem_iInter₂.mpr fun ij hij ↦ ?_⟩
  · intro ij hij
    exact mem_ballCells.mpr (hS_mem ij hij).1
  · exact (isDenseCell_eq_false_iff ω₀ ij).mp (hS_mem ij hij).2

/-- Equation `(4.4)` (`ei_main_est`): `ℙ(I_n) ≤ C_I / (log n)^(α - 8L + 1) * exp(-3 ω_n / 8)` for
any `M ≥ 2`, `L ≥ 2`, `α ≥ 8L - 1`, and `θ_n ≤ D₂ log n`. -/
theorem measureReal_inEvent_le {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ε₁ ε₂ D₂ α : ℝ} {ω : ℕ → ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1)
    (hD₂ : 0 < D₂) {L M : ℕ} (hL : 2 ≤ L) (hM : 2 ≤ M) (hα : 8 * (L : ℝ) - 1 ≤ α)
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ K : ℕ, 1 ≤ K →
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      8 * (n : ℝ) * (1 / ((K * M : ℕ) : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ →
      Real.log (n : ℝ) / ε₁ ≤ thetaSeq ε₁ α ω n →
      thetaSeq ε₁ α ω n ≤ D₂ * Real.log (n : ℝ) →
      (sampleMeasure n f).real (inEvent n (K * M) M K L rfl) ≤
        C / (Real.log (n : ℝ)) ^ (α - 8 * (L : ℝ) + 1) * Real.exp (-(3 * ω n / 8)) := by
  have hε₁_le1 : ε₁ ≤ 1 := density_lower_le_one hf_meas hε₁ hf_bounds hf_int
  have h1_leε₂ : 1 ≤ ε₂ := one_le_density_upper hf_meas hε₁ hf_bounds hf_int
  have hε₂_pos : 0 < ε₂ := lt_of_lt_of_le zero_lt_one h1_leε₂
  let Cmult : ℝ := (((4 * M + 1) ^ 2 : ℕ) : ℝ) ^ 8
  have hCmult_pos : 0 < Cmult := by dsimp only [Cmult]; positivity
  obtain ⟨ng, hng_3, hng⟩ := grid_size_ge_of_bound hD₂ (by omega : 1 ≤ M)
  let n_log : ℕ := Nat.ceil (Real.exp (8 * (L : ℝ) + 1)) + 1
  have hbound : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ K : ℕ, 1 ≤ K →
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      8 * (n : ℝ) * (1 / ((K * M : ℕ) : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ →
      Real.log (n : ℝ) / ε₁ ≤ thetaSeq ε₁ α ω n →
      thetaSeq ε₁ α ω n ≤ D₂ * Real.log (n : ℝ) →
      (∀ A : Fin (K * M) × Fin (K * M),
        (sampleMeasure n f).real (inCellEvent n (K * M) M K L rfl A) ≤
          Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 3) ∧
      (∀ A : Fin (K * M) × Fin (K * M), ¬ isCaseI (K * M) A →
        (sampleMeasure n f).real (inCellEvent n (K * M) M K L rfl A) ≤
          Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 5) ∧
      (∀ A : Fin (K * M) × Fin (K * M), isCaseIII (K * M) A →
        (sampleMeasure n f).real (inCellEvent n (K * M) M K L rfl A) ≤
          Cmult * (sharpBase ε₂ D₂ α ω n L) ^ 8) := by
    refine ⟨max ng n_log, fun n hn K hK γ hγ hgrid hθ_lo hθ_hi ↦ ?_⟩
    have hn_ng : ng ≤ n := le_trans (le_max_left _ _) hn
    have hn_log : n_log ≤ n := le_trans (le_max_right _ _) hn
    have hn3 : 3 ≤ n := le_trans hng_3 hn_ng
    have hlog_ge : 8 * (L : ℝ) + 1 ≤ Real.log (n : ℝ) := by
      have hexp : Real.exp (8 * (L : ℝ) + 1) ≤ (n : ℝ) := by
        have hceil : (Nat.ceil (Real.exp (8 * (L : ℝ) + 1)) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast le_trans (Nat.le_add_right _ 1) hn_log
        exact le_trans (Nat.le_ceil _) hceil
      calc 8 * (L : ℝ) + 1 = Real.log (Real.exp (8 * (L : ℝ) + 1)) := (Real.log_exp _).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp
    have hKM : 4 * M ≤ K * M := hng n hn_ng K hK _ γ hγ hgrid hθ_hi
    have hmean : (L : ℝ) ≤ ε₁ * ((n : ℝ) / ((K * M : ℕ) : ℝ) ^ 2) :=
      hmean_of_log hε₁ hε₁_le1 hγ hlog_ge hgrid hθ_lo
    have hn_div : (n : ℝ) / ((K * M : ℕ) : ℝ) ^ 2 ≤ D₂ * Real.log (n : ℝ) :=
      div_sq_le_of_theta_bound hD₂ hn3 hγ hgrid hθ_hi
    have hcell_bound : ∀ (A : Fin (K * M) × Fin (K * M)) (q : ℕ), 1 ≤ q → q ≤ 8 →
        (q ≤ 3 ∨ (q ≤ 5 ∧ ¬ isCaseI (K * M) A) ∨ (q ≤ 8 ∧ isCaseIII (K * M) A)) →
        (sampleMeasure n f).real (inCellEvent n (K * M) M K L rfl A) ≤
          Cmult * (sharpBase ε₂ D₂ α ω n L) ^ q := by
      intro A q hq1 hq8 hq_cond
      let _ : IsProbabilityMeasure (sampleMeasure n f) :=
        isProbabilityMeasure_sampleMeasure n hf_meas hε₁ hf_bounds hf_int
      have hsub := inCellEvent_subset_biUnion_powersetCard (n := n) (L := L) hM hK hKM A hq_cond
      have hmono := measureReal_mono (μ := sampleMeasure n f) hsub (measure_ne_top _ _)
      have hunion := measureReal_biUnion_finset_le (μ := sampleMeasure n f)
        ((ballCells (K * M) M A).powersetCard q)
        (fun S ↦ ⋂ ij ∈ S, sparseCellEvent n (K * M) L ij)
      have hterm : ∀ S ∈ (ballCells (K * M) M A).powersetCard q,
          (sampleMeasure n f).real (⋂ ij ∈ S, sparseCellEvent n (K * M) L ij) ≤
            (sharpBase ε₂ D₂ α ω n L) ^ q := by
        intro S hS
        have hScard : S.card = q := (Finset.mem_powersetCard.mp hS).2
        have hsharp := measureReal_iInter_sparseCellEvent_le_sharp hf_meas hε₁ hf_bounds hf_int
          (by omega : 2 ≤ n) hL S (hScard ▸ hq1) hγ hgrid hn_div hmean
        simpa [sharpBase_def, hScard] using hsharp
      have hcard_pow : (((ballCells (K * M) M A).powersetCard q).card : ℝ) ≤ Cmult := by
        have hc1 : ((ballCells (K * M) M A).powersetCard q).card ≤
            ((4 * M + 1) ^ 2) ^ 8 := by
          calc ((ballCells (K * M) M A).powersetCard q).card
              ≤ (ballCells (K * M) M A).card ^ q := card_powersetCard_le_pow _ q
            _ ≤ ((4 * M + 1) ^ 2) ^ q := Nat.pow_le_pow_left (card_ballCells_le _ _ _) q
            _ ≤ ((4 * M + 1) ^ 2) ^ 8 :=
                Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by positivity)) hq8
        dsimp only [Cmult]
        exact_mod_cast hc1
      calc (sampleMeasure n f).real (inCellEvent n (K * M) M K L rfl A)
          ≤ ∑ S ∈ (ballCells (K * M) M A).powersetCard q,
              (sampleMeasure n f).real (⋂ ij ∈ S, sparseCellEvent n (K * M) L ij) :=
            hmono.trans hunion
        _ ≤ ∑ _S ∈ (ballCells (K * M) M A).powersetCard q, (sharpBase ε₂ D₂ α ω n L) ^ q :=
            Finset.sum_le_sum hterm
        _ = (((ballCells (K * M) M A).powersetCard q).card : ℝ) *
              (sharpBase ε₂ D₂ α ω n L) ^ q := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Cmult * (sharpBase ε₂ D₂ α ω n L) ^ q := by
            refine mul_le_mul_of_nonneg_right hcard_pow ?_
            exact pow_nonneg (sharpBase_nonneg hε₂_pos.le hD₂.le (by omega)) q
    exact ⟨fun A ↦ hcell_bound A 3 (by decide) (by decide) (Or.inl le_rfl),
      fun A hnotI ↦ hcell_bound A 5 (by decide) (by decide) (Or.inr (Or.inl ⟨le_rfl, hnotI⟩)),
      fun A hIII ↦ hcell_bound A 8 (by decide) (by decide) (Or.inr (Or.inr ⟨le_rfl, hIII⟩))⟩
  obtain ⟨C, hC_pos, n₀, hn₀⟩ := sum_case_three_five_eight_bound hf_meas hε₁ hf_bounds hf_int hD₂
    hL (by omega : 1 ≤ M) hα hω hCmult_pos
    (fun n K A ↦ (sampleMeasure n f).real (inCellEvent n (K * M) M K L rfl A))
    (fun _ _ _ ↦ measureReal_nonneg) hbound
  refine ⟨C, hC_pos, n₀, fun n hn K hK γ hγ hgrid hθ_lo hθ_hi ↦ ?_⟩
  let _ : IsProbabilityMeasure (sampleMeasure n f) :=
    isProbabilityMeasure_sampleMeasure n hf_meas hε₁ hf_bounds hf_int
  have hunion : (sampleMeasure n f).real (inEvent n (K * M) M K L rfl) ≤
      ∑ A : Fin (K * M) × Fin (K * M),
        (sampleMeasure n f).real (inCellEvent n (K * M) M K L rfl A) := by
    rw [inEvent_def]
    exact measureReal_iUnion_fintype_le _
  exact hunion.trans (hn₀ n hn K hK γ hγ hgrid hθ_lo hθ_hi)

end IsolatedDenseBounds

section IsolatedSparseBounds

/-- `Finset` of `8`-neighbors (`cellMooreGraph N`) of cell `A` in `Fin N × Fin N`. -/
def mooreNeighbors (N : ℕ) (A : Fin N × Fin N) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun Z ↦ (cellMooreGraph N).Adj A Z

theorem mooreNeighbors_def (N : ℕ) (A : Fin N × Fin N) :
    mooreNeighbors N A = Finset.univ.filter fun Z ↦ (cellMooreGraph N).Adj A Z := by rfl

@[simp]
theorem mem_mooreNeighbors {N : ℕ} {A Z : Fin N × Fin N} :
    Z ∈ mooreNeighbors N A ↔ (cellMooreGraph N).Adj A Z := by
  simp [mooreNeighbors_def]

private lemma card_mooreNeighbors_from_offsets {N : ℕ} (A : Fin N × Fin N)
    (T : Finset (ℕ × ℕ)) (hdx : ∀ d ∈ T, d.1 ≤ 2) (hdy : ∀ d ∈ T, d.2 ≤ 2)
    (hne : (1, 1) ∉ T)
    (hbounds : ∀ d ∈ T, 1 ≤ A.1.1 + d.1 ∧ A.1.1 + d.1 ≤ N ∧ 1 ≤ A.2.1 + d.2 ∧ A.2.1 + d.2 ≤ N) :
    T.card ≤ (mooreNeighbors N A).card := by
  let g : ℕ × ℕ → Fin N × Fin N := fun d ↦
    if h : 1 ≤ A.1.1 + d.1 ∧ A.1.1 + d.1 ≤ N ∧ 1 ≤ A.2.1 + d.2 ∧ A.2.1 + d.2 ≤ N then
      (⟨A.1.1 + d.1 - 1, by omega⟩, ⟨A.2.1 + d.2 - 1, by omega⟩)
    else A
  have hmem : ∀ d ∈ T, g d ∈ mooreNeighbors N A := by
    intro d hd
    have hbd := hbounds d hd
    have hd1 := hdx d hd
    have hd2 := hdy d hd
    have hd_ne : d ≠ (1, 1) := fun h ↦ hne (h ▸ hd)
    dsimp only [g]
    rw [dite_eq_left_of_eq_true (eq_true hbd), mem_mooreNeighbors, cellMooreGraph_adj_iff_abs]
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      have h1 : A.1.1 + d.1 - 1 = A.1.1 := (congrArg (fun p : Fin N × Fin N ↦ p.1.1) hEq).symm
      have h2 : A.2.1 + d.2 - 1 = A.2.1 := (congrArg (fun p : Fin N × Fin N ↦ p.2.1) hEq).symm
      exact hd_ne (Prod.ext (by omega) (by omega))
    · simp only [abs_le]; omega
    · simp only [abs_le]; omega
  have hinj : Set.InjOn g (T : Set (ℕ × ℕ)) := by
    intro d₁ hd₁ d₂ hd₂ hEq
    rw [Finset.mem_coe] at hd₁ hd₂
    have hbd₁ := hbounds d₁ hd₁
    have hbd₂ := hbounds d₂ hd₂
    dsimp only [g] at hEq
    rw [dite_eq_left_of_eq_true (eq_true hbd₁), dite_eq_left_of_eq_true (eq_true hbd₂)] at hEq
    have h1 : A.1.1 + d₁.1 - 1 = A.1.1 + d₂.1 - 1 :=
      congrArg (fun p : Fin N × Fin N ↦ p.1.1) hEq
    have h2 : A.2.1 + d₁.2 - 1 = A.2.1 + d₂.2 - 1 :=
      congrArg (fun p : Fin N × Fin N ↦ p.2.1) hEq
    ext <;> omega
  exact Finset.card_le_card_of_injOn g hmem hinj

theorem three_le_card_mooreNeighbors {N : ℕ} (hN : 2 ≤ N) (A : Fin N × Fin N) :
    3 ≤ (mooreNeighbors N A).card := by
  let sx : ℕ := if A.1.1 + 1 < N then 1 else 0
  let sy : ℕ := if A.2.1 + 1 < N then 1 else 0
  let T := (Finset.product {sx, sx + 1} {sy, sy + 1}).erase (1, 1)
  have hT_card : T.card = 3 := by
    dsimp only [T, sx, sy]
    split_ifs <;> decide
  have hT_mem : ∀ d ∈ T, (d.1 = sx ∨ d.1 = sx + 1) ∧ (d.2 = sy ∨ d.2 = sy + 1) := by
    intro d hd
    have hp := Finset.mem_product.mp (Finset.mem_erase.mp hd).2
    have h1 : d.1 ∈ ({sx, sx + 1} : Finset ℕ) := hp.1
    have h2 : d.2 ∈ ({sy, sy + 1} : Finset ℕ) := hp.2
    rw [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    exact ⟨h1, h2⟩
  have hAx : A.1.1 < N := A.1.isLt
  have hAy : A.2.1 < N := A.2.isLt
  rw [← hT_card]
  refine card_mooreNeighbors_from_offsets A T
    (fun d hd ↦ ?_) (fun d hd ↦ ?_) (Finset.notMem_erase _ _) (fun d hd ↦ ?_)
  · have h1 := (hT_mem d hd).1
    dsimp only [sx] at h1
    split_ifs at h1 <;> omega
  · have h2 := (hT_mem d hd).2
    dsimp only [sy] at h2
    split_ifs at h2 <;> omega
  · obtain ⟨h1, h2⟩ := hT_mem d hd
    dsimp only [sx] at h1
    dsimp only [sy] at h2
    split_ifs at h1 h2 <;> omega

theorem five_le_card_mooreNeighbors_of_not_caseI {N : ℕ} (hN : 4 ≤ N) {A : Fin N × Fin N}
    (hnotI : ¬ isCaseI N A) : 5 ≤ (mooreNeighbors N A).card := by
  rw [isCaseI_iff] at hnotI
  have hAx : A.1.1 < N := A.1.isLt
  have hAy : A.2.1 < N := A.2.isLt
  have hcases : (1 ≤ A.1.1 ∧ A.1.1 + 1 < N) ∨ (1 ≤ A.2.1 ∧ A.2.1 + 1 < N) := by omega
  rcases hcases with hx | hy
  · let sy : ℕ := if A.2.1 + 1 < N then 1 else 0
    let T := (Finset.product {0, 1, 2} {sy, sy + 1}).erase (1, 1)
    have hT_card : T.card = 5 := by dsimp only [T, sy]; split_ifs <;> decide
    have hT_mem : ∀ d ∈ T, d.1 ≤ 2 ∧ (d.2 = sy ∨ d.2 = sy + 1) := by
      intro d hd
      have hp := Finset.mem_product.mp (Finset.mem_erase.mp hd).2
      have h1 : d.1 ∈ ({0, 1, 2} : Finset ℕ) := hp.1
      have h2 : d.2 ∈ ({sy, sy + 1} : Finset ℕ) := hp.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rw [Finset.mem_insert, Finset.mem_singleton] at h2
      exact ⟨by omega, h2⟩
    rw [← hT_card]
    refine card_mooreNeighbors_from_offsets A T
      (fun d hd ↦ (hT_mem d hd).1) (fun d hd ↦ ?_) (Finset.notMem_erase _ _) (fun d hd ↦ ?_)
    · have h2 := (hT_mem d hd).2
      dsimp only [sy] at h2
      split_ifs at h2 <;> omega
    · obtain ⟨h1, h2⟩ := hT_mem d hd
      dsimp only [sy] at h2
      split_ifs at h2 <;> omega
  · let sx : ℕ := if A.1.1 + 1 < N then 1 else 0
    let T := (Finset.product {sx, sx + 1} {0, 1, 2}).erase (1, 1)
    have hT_card : T.card = 5 := by dsimp only [T, sx]; split_ifs <;> decide
    have hT_mem : ∀ d ∈ T, (d.1 = sx ∨ d.1 = sx + 1) ∧ d.2 ≤ 2 := by
      intro d hd
      have hp := Finset.mem_product.mp (Finset.mem_erase.mp hd).2
      have h1 : d.1 ∈ ({sx, sx + 1} : Finset ℕ) := hp.1
      have h2 : d.2 ∈ ({0, 1, 2} : Finset ℕ) := hp.2
      rw [Finset.mem_insert, Finset.mem_singleton] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      exact ⟨h1, by omega⟩
    rw [← hT_card]
    refine card_mooreNeighbors_from_offsets A T
      (fun d hd ↦ ?_) (fun d hd ↦ (hT_mem d hd).2) (Finset.notMem_erase _ _) (fun d hd ↦ ?_)
    · have h1 := (hT_mem d hd).1
      dsimp only [sx] at h1
      split_ifs at h1 <;> omega
    · obtain ⟨h1, h2⟩ := hT_mem d hd
      dsimp only [sx] at h1
      split_ifs at h1 <;> omega

theorem eight_le_card_mooreNeighbors_of_caseIII {N : ℕ} {A : Fin N × Fin N}
    (hIII : isCaseIII N A) : 8 ≤ (mooreNeighbors N A).card := by
  rw [isCaseIII_iff] at hIII
  let T := (Finset.product {0, 1, 2} {0, 1, 2}).erase (1, 1)
  have hT_card : T.card = 8 := by decide
  have hT_mem : ∀ d ∈ T, d.1 ≤ 2 ∧ d.2 ≤ 2 := by
    intro d hd
    have hp := Finset.mem_product.mp (Finset.mem_erase.mp hd).2
    have h1 : d.1 ∈ ({0, 1, 2} : Finset ℕ) := hp.1
    have h2 : d.2 ∈ ({0, 1, 2} : Finset ℕ) := hp.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    omega
  rw [← hT_card]
  refine card_mooreNeighbors_from_offsets A T
    (fun d hd ↦ (hT_mem d hd).1) (fun d hd ↦ (hT_mem d hd).2)
    (Finset.notMem_erase _ _) (fun d hd ↦ ?_)
  obtain ⟨h1, h2⟩ := hT_mem d hd
  omega

/-- Equation `(4.11)` (`fi_main_est`): `ℙ(J_n) ≤ C_J / (log n)^(α - 8L + 1) * exp(-3 ω_n / 8)` for
any `M ≥ 1`, `L ≥ 2`, `α ≥ 8L - 1`, and `θ_n ≤ D₂ log n`. -/
theorem measureReal_jnEvent_le {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ε₁ ε₂ D₂ α : ℝ} {ω : ℕ → ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1)
    (hD₂ : 0 < D₂) {L M : ℕ} (hL : 2 ≤ L) (hM : 1 ≤ M) (hα : 8 * (L : ℝ) - 1 ≤ α)
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ K : ℕ, 1 ≤ K →
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      8 * (n : ℝ) * (1 / ((K * M : ℕ) : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ →
      Real.log (n : ℝ) / ε₁ ≤ thetaSeq ε₁ α ω n →
      thetaSeq ε₁ α ω n ≤ D₂ * Real.log (n : ℝ) →
      (sampleMeasure n f).real (jnEvent n (K * M) L) ≤
        C / (Real.log (n : ℝ)) ^ (α - 8 * (L : ℝ) + 1) * Real.exp (-(3 * ω n / 8)) := by
  have hε₁_le1 : ε₁ ≤ 1 := density_lower_le_one hf_meas hε₁ hf_bounds hf_int
  obtain ⟨ng, hng_3, hng⟩ := grid_size_ge_of_bound hD₂ hM
  let n_log : ℕ := Nat.ceil (Real.exp (8 * (L : ℝ) + 1)) + 1
  have hbound : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ K : ℕ, 1 ≤ K →
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      8 * (n : ℝ) * (1 / ((K * M : ℕ) : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ →
      Real.log (n : ℝ) / ε₁ ≤ thetaSeq ε₁ α ω n →
      thetaSeq ε₁ α ω n ≤ D₂ * Real.log (n : ℝ) →
      (∀ A : Fin (K * M) × Fin (K * M),
        (sampleMeasure n f).real (jnCellEvent n (K * M) L A) ≤
          1 * (sharpBase ε₂ D₂ α ω n L) ^ 3) ∧
      (∀ A : Fin (K * M) × Fin (K * M), ¬ isCaseI (K * M) A →
        (sampleMeasure n f).real (jnCellEvent n (K * M) L A) ≤
          1 * (sharpBase ε₂ D₂ α ω n L) ^ 5) ∧
      (∀ A : Fin (K * M) × Fin (K * M), isCaseIII (K * M) A →
        (sampleMeasure n f).real (jnCellEvent n (K * M) L A) ≤
          1 * (sharpBase ε₂ D₂ α ω n L) ^ 8) := by
    refine ⟨max ng n_log, fun n hn K hK γ hγ hgrid hθ_lo hθ_hi ↦ ?_⟩
    have hn_ng : ng ≤ n := le_trans (le_max_left _ _) hn
    have hn_log : n_log ≤ n := le_trans (le_max_right _ _) hn
    have hn3 : 3 ≤ n := le_trans hng_3 hn_ng
    have hlog_ge : 8 * (L : ℝ) + 1 ≤ Real.log (n : ℝ) := by
      have hexp : Real.exp (8 * (L : ℝ) + 1) ≤ (n : ℝ) := by
        have hceil : (Nat.ceil (Real.exp (8 * (L : ℝ) + 1)) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast le_trans (Nat.le_add_right _ 1) hn_log
        exact le_trans (Nat.le_ceil _) hceil
      calc 8 * (L : ℝ) + 1 = Real.log (Real.exp (8 * (L : ℝ) + 1)) := (Real.log_exp _).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp
    have hKM : 4 * M ≤ K * M := hng n hn_ng K hK _ γ hγ hgrid hθ_hi
    have hmean : (L : ℝ) ≤ ε₁ * ((n : ℝ) / ((K * M : ℕ) : ℝ) ^ 2) :=
      hmean_of_log hε₁ hε₁_le1 hγ hlog_ge hgrid hθ_lo
    have hn_div : (n : ℝ) / ((K * M : ℕ) : ℝ) ^ 2 ≤ D₂ * Real.log (n : ℝ) :=
      div_sq_le_of_theta_bound hD₂ hn3 hγ hgrid hθ_hi
    have hcell_bound : ∀ (A : Fin (K * M) × Fin (K * M)) (q : ℕ), 1 ≤ q →
        q ≤ (mooreNeighbors (K * M) A).card →
        (sampleMeasure n f).real (jnCellEvent n (K * M) L A) ≤
          1 * (sharpBase ε₂ D₂ α ω n L) ^ q := by
      intro A q hq1 hq_card
      let _ : IsProbabilityMeasure (sampleMeasure n f) :=
        isProbabilityMeasure_sampleMeasure n hf_meas hε₁ hf_bounds hf_int
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hq_card
      have hsub : jnCellEvent n (K * M) L A ⊆ ⋂ ij ∈ S, sparseCellEvent n (K * M) L ij := by
        intro ω₀ hω₀
        rw [mem_jnCellEvent] at hω₀
        refine Set.mem_iInter₂.mpr fun ij hij ↦ ?_
        exact (isDenseCell_eq_false_iff ω₀ ij).mp
          (hω₀ ij (mem_mooreNeighbors.mp (hS_sub hij)))
      have hsharp := measureReal_iInter_sparseCellEvent_le_sharp hf_meas hε₁ hf_bounds hf_int
        (by omega : 2 ≤ n) hL S (hS_card ▸ hq1) hγ hgrid hn_div hmean
      rw [one_mul, ← hS_card]
      exact (measureReal_mono hsub).trans hsharp
    exact ⟨fun A ↦ hcell_bound A 3 (by decide) (three_le_card_mooreNeighbors (by omega) A),
      fun A hnotI ↦ hcell_bound A 5 (by decide)
        (five_le_card_mooreNeighbors_of_not_caseI (by omega) hnotI),
      fun A hIII ↦ hcell_bound A 8 (by decide) (eight_le_card_mooreNeighbors_of_caseIII hIII)⟩
  obtain ⟨C, hC_pos, n₀, hn₀⟩ := sum_case_three_five_eight_bound hf_meas hε₁ hf_bounds hf_int hD₂
    hL hM hα hω one_pos
    (fun n K A ↦ (sampleMeasure n f).real (jnCellEvent n (K * M) L A))
    (fun _ _ _ ↦ measureReal_nonneg) hbound
  refine ⟨C, hC_pos, n₀, fun n hn K hK γ hγ hgrid hθ_lo hθ_hi ↦ ?_⟩
  let _ : IsProbabilityMeasure (sampleMeasure n f) :=
    isProbabilityMeasure_sampleMeasure n hf_meas hε₁ hf_bounds hf_int
  have hunion : (sampleMeasure n f).real (jnEvent n (K * M) L) ≤
      ∑ A : Fin (K * M) × Fin (K * M),
        (sampleMeasure n f).real (jnCellEvent n (K * M) L A) := by
    rw [jnEvent_def]
    exact measureReal_iUnion_fintype_le _
  exact hunion.trans (hn₀ n hn K hK γ hγ hgrid hθ_lo hθ_hi)

end IsolatedSparseBounds

section HnBounds

/-- Equation `(4.13)` with `1 / n ^ 10`: combining `fn_fin_est` `(4.1)`, `ei_main_est` `(4.4)`,
and `fi_main_est` `(4.11)` at `M = 96`. -/
theorem measureReal_hnEvent_ge_pow_ten {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ε₁ ε₂ D₂ α : ℝ} {ω : ℕ → ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1)
    (hD₂ : 0 < D₂) {L : ℕ} (hL : 2 ≤ L) (hα : 8 * (L : ℝ) - 1 ≤ α)
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ K : ℕ, 1 ≤ K →
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      8 * (n : ℝ) * (1 / ((K * 96 : ℕ) : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ →
      Real.log (n : ℝ) / ε₁ ≤ thetaSeq ε₁ α ω n →
      thetaSeq ε₁ α ω n ≤ D₂ * Real.log (n : ℝ) →
      1 - 1 / (n : ℝ) ^ 10 -
          C / (Real.log (n : ℝ)) ^ (α - 8 * (L : ℝ) + 1) * Real.exp (-(3 * ω n / 8)) ≤
        (sampleMeasure n f).real (hnEvent n (K * 96) 96 K L rfl) := by
  obtain ⟨nF, hnF_3, hnF⟩ := measureReal_fnEvent_ge_one_sub_pow_ten hf_meas hε₁ hf_bounds hf_int
    hD₂ hL hα hω
  obtain ⟨CI, hCI, nI, hnI⟩ := measureReal_inEvent_le hf_meas hε₁ hf_bounds hf_int hD₂
    hL (M := 96) (by decide) hα hω
  obtain ⟨CJ, hCJ, nJ, hnJ⟩ := measureReal_jnEvent_le hf_meas hε₁ hf_bounds hf_int hD₂
    hL (M := 96) (by decide) hα hω
  refine ⟨CI + CJ, add_pos hCI hCJ, max nF (max nI nJ),
    le_trans hnF_3 (le_max_left _ _), fun n hn K hK γ hγ hgrid hθ_lo hθ_hi ↦ ?_⟩
  let _ : IsProbabilityMeasure (sampleMeasure n f) :=
    isProbabilityMeasure_sampleMeasure n hf_meas hε₁ hf_bounds hf_int
  have hn_F : nF ≤ n := le_trans (le_max_left _ _) hn
  have hn_I : nI ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_J : nJ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hF := hnF n hn_F K hK γ hγ hgrid hθ_lo hθ_hi
  have hI := hnI n hn_I K hK γ hγ hgrid hθ_lo hθ_hi
  have hJ := hnJ n hn_J K hK γ hγ hgrid hθ_lo hθ_hi
  have hsub : fnEvent n (K * 96) 96 K L rfl ⊆
      hnEvent n (K * 96) 96 K L rfl ∪ (inEvent n (K * 96) 96 K L rfl ∪ jnEvent n (K * 96) L) := by
    intro ω₀ hω₀
    by_cases hIJ : ω₀ ∈ inEvent n (K * 96) 96 K L rfl ∪ jnEvent n (K * 96) L
    · exact Or.inr hIJ
    · exact Or.inl (mem_hnEvent.mpr ⟨hω₀, fun h ↦ hIJ (Or.inl h), fun h ↦ hIJ (Or.inr h)⟩)
  have hmono : (sampleMeasure n f).real (fnEvent n (K * 96) 96 K L rfl) ≤
      (sampleMeasure n f).real (hnEvent n (K * 96) 96 K L rfl) +
        (sampleMeasure n f).real (inEvent n (K * 96) 96 K L rfl) +
        (sampleMeasure n f).real (jnEvent n (K * 96) L) := by
    calc (sampleMeasure n f).real (fnEvent n (K * 96) 96 K L rfl)
        ≤ (sampleMeasure n f).real (hnEvent n (K * 96) 96 K L rfl ∪
            (inEvent n (K * 96) 96 K L rfl ∪ jnEvent n (K * 96) L)) :=
          measureReal_mono hsub
      _ ≤ (sampleMeasure n f).real (hnEvent n (K * 96) 96 K L rfl) +
            (sampleMeasure n f).real (inEvent n (K * 96) 96 K L rfl ∪ jnEvent n (K * 96) L) :=
          measureReal_union_le _ _
      _ ≤ (sampleMeasure n f).real (hnEvent n (K * 96) 96 K L rfl) +
            ((sampleMeasure n f).real (inEvent n (K * 96) 96 K L rfl) +
              (sampleMeasure n f).real (jnEvent n (K * 96) L)) :=
          add_le_add_right (measureReal_union_le _ _) _
      _ = _ := by ring
  linarith [show CI / (Real.log (n : ℝ)) ^ (α - 8 * (L : ℝ) + 1) * Real.exp (-(3 * ω n / 8)) +
      CJ / (Real.log (n : ℝ)) ^ (α - 8 * (L : ℝ) + 1) * Real.exp (-(3 * ω n / 8)) =
      (CI + CJ) / (Real.log (n : ℝ)) ^ (α - 8 * (L : ℝ) + 1) * Real.exp (-(3 * ω n / 8)) by
    ring]

/-- Equation `(4.13)` (`hn_est`):
`ℙ(H_n) ≥ 1 - 1 / n^9 - C / (log n)^(α - 8L + 1) * exp(-3 ω_n / 8)` for all sufficiently
large `n`. -/
theorem measureReal_hnEvent_ge {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ε₁ ε₂ D₂ α : ℝ} {ω : ℕ → ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1)
    (hD₂ : 0 < D₂) {L : ℕ} (hL : 2 ≤ L) (hα : 8 * (L : ℝ) - 1 ≤ α)
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ K : ℕ, 1 ≤ K →
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      8 * (n : ℝ) * (1 / ((K * 96 : ℕ) : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ →
      Real.log (n : ℝ) / ε₁ ≤ thetaSeq ε₁ α ω n →
      thetaSeq ε₁ α ω n ≤ D₂ * Real.log (n : ℝ) →
      1 - 1 / (n : ℝ) ^ 9 -
          C / (Real.log (n : ℝ)) ^ (α - 8 * (L : ℝ) + 1) * Real.exp (-(3 * ω n / 8)) ≤
        (sampleMeasure n f).real (hnEvent n (K * 96) 96 K L rfl) := by
  obtain ⟨C, hC, n₀, hn₀_3, hn₀⟩ :=
    measureReal_hnEvent_ge_pow_ten hf_meas hε₁ hf_bounds hf_int hD₂ hL hα hω
  refine ⟨C, hC, n₀, hn₀_3, fun n hn K hK γ hγ hgrid hθ_lo hθ_hi ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans hn₀_3 hn
  have hpow : (n : ℝ) ^ 9 ≤ (n : ℝ) ^ 10 := by
    refine pow_le_pow_right₀ ?_ (by decide)
    exact_mod_cast (by omega : 1 ≤ n)
  have hdiv : 1 / (n : ℝ) ^ 10 ≤ 1 / (n : ℝ) ^ 9 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 9 := by positivity
    exact one_div_le_one_div_of_le hn_pos hpow
  linarith [hn₀ n hn K hK γ hγ hgrid hθ_lo hθ_hi]

end HnBounds

end Papers.arxiv_2112_05641
