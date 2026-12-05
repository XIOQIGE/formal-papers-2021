module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongyong Cai, Jingrun Chen, Cheng Wang,
   Changjian Xie, "Convergence Analysis of A Second-order Accurate, Linear Numerical Scheme for
   The Landau-Lifshitz Equation with Large Damping Parameters", arXiv:2111.07537,
   https://arxiv.org/abs/2111.07537. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07537.EnergyStepBounds
public import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall

/-!
# Landau–Lifshitz BDF2 Scheme: Exact Trajectory Bounds, A-Priori Recovery, and Grönwall Core

Inductive building blocks for Theorem 2.1 (`\label{cccthm2}`) of Cai–Chen–Wang–Xie
(`arXiv:2111.07537`) under standard Lean axioms:

1. **Exact-trajectory bounds**: unit-norm, $W^{1,\infty}_h$, $W^{1,4}_h$, $\Delta_h \hat{\um}$,
   time-increment, and $\ell^2$ truncation-error bounds along `um q = 𝒫_h m(q k)`.
2. **A-priori recovery**: derivation of `(bound-3-1)`, `(bound-4)`, and `(bound-5-3)` (`‖\hat{m}‖_∞
   ≤ α₁`, `‖∇_h \hat{m}‖_4 ≤ 9 M + 1`) from the inductive assumption `(bound-2)`.
3. **Telescoped Grönwall inequality**: applies `discrete_gronwall_nonneg_forcing_exp_sum` to the
   single-step projection-energy estimate `projection_step_refine`, proving `(convergence-6-1)`
   under step-wise inequalities without restricting `γ₀ = α - 3`.

## Source correspondence

* `manuscript_arXiv.tex` (`\label{sec: convergence}`):
  * `\label{bound-1}`, `\label{bound-2}`, `\label{bound-3-1}`, `\label{bound-4}`,
    `\label{bound-5-3}`: `exact_traj_hat_bounds`, `apriori_bounds_up_to`
  * `\label{convergence-6-1}`: `gronwall_bound_of_steps`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2111_07537

/-! ### 1. Exact-Trajectory Discrete Bounds and Algebraic Helpers -/

section ExactTrajectoryBounds

private lemma h_le_k_div {C₁ k h : ℝ} (hC₁ : 0 < C₁) (hC₁h : C₁ * h ≤ k) : h ≤ k / C₁ :=
  (le_div_iff₀' hC₁).mpr hC₁h

/-- Under `C₁ * h ≤ k` (`C₁ > 0`, `0 ≤ h`), `k^2 + h^2 ≤ (1 + 1 / C₁^2) * k^2`. -/
theorem k2_add_h2_le {C₁ k h : ℝ} (hC₁ : 0 < C₁) (hh : 0 ≤ h) (hC₁h : C₁ * h ≤ k) :
    k ^ 2 + h ^ 2 ≤ (1 + 1 / C₁ ^ 2) * k ^ 2 := by
  have hh_le : h ≤ k / C₁ := h_le_k_div hC₁ hC₁h
  have hh2 : h ^ 2 ≤ (1 / C₁ ^ 2) * k ^ 2 := by
    have hpow := pow_le_pow_left₀ hh hh_le 2
    rw [div_pow] at hpow
    linarith [show k ^ 2 / C₁ ^ 2 = (1 / C₁ ^ 2) * k ^ 2 by ring]
  linarith

private lemma inv_h_rpow_le {C₂ k h r : ℝ} (hC₂ : 0 < C₂) (hh : 0 < h) (hk : 0 < k)
    (hr : 0 ≤ r) (hkC₂ : k ≤ C₂ * h) :
    h ^ (-r) ≤ C₂ ^ r * k ^ (-r) := by
  have hinv : 1 / h ≤ C₂ / k := by
    rw [div_le_div_iff₀ hh hk]
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity : 0 ≤ 1 / h) hinv hr
  rw [one_div, Real.inv_rpow hh.le, ← Real.rpow_neg hh.le, div_eq_mul_inv,
    Real.mul_rpow hC₂.le (by positivity), Real.inv_rpow hk.le, ← Real.rpow_neg hk.le] at hrpow
  exact hrpow

private lemma sum_prefix_le_two {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hf_zero : ∀ n ≥ 2, f n = 0) (m : ℕ) :
    ∑ n ∈ Finset.range m, f n ≤ f 0 + f 1 := by
  induction m with
  | zero => simp [add_nonneg (hf_nn 0) (hf_nn 1)]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    rcases lt_or_ge m 2 with hm | hm
    · interval_cases m
      · simp [hf_nn 1]
      · simp
    · rw [hf_zero m hm, add_zero]
      exact ih

/-- Pointwise unit-length property `|um^q| = 1` along `um q = 𝒫_h m(q k)`. -/
theorem exact_traj_unit (N : ℕ) {T k α : ℝ} (hk : 0 < k)
    {m₀ : (Fin 3 → ℝ) → Fin 3 → ℝ} {m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hsol : IsLLSolution α T m₀ m) (q : ℕ) (hqT : (q : ℝ) * k ≤ T) :
    let h : ℝ := 1 / (N : ℝ)
    let um : ℕ → GridVec N := fun r ↦ interpVec h (m ((r : ℝ) * k))
    ∀ p, vecNorm (um q p) = 1 := by
  intro h um p
  have hmem : (q : ℝ) * k ∈ Set.Icc (0 : ℝ) T := ⟨mul_nonneg (Nat.cast_nonneg q) hk.le, hqT⟩
  dsimp only [um, h]
  rw [interpVec_apply]
  exact ((isLLSolution_def _ _ _ _).mp hsol).2.1 _ hmem _ (cellPoint_mem_cubeDomain p)

/-- Uniform gradient bound `‖∇_h um^q‖_∞ ≤ 3 M` along `um q = 𝒫_h m(q k)`. -/
theorem exact_traj_gradLinf (N : ℕ) (hN : 0 < N) {T k M : ℝ} (hk : 0 < k)
    (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hx4 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ a : Fin 3, ContDiffOn ℝ 4 (fun x ↦ m t x a) cubeDomain)
    (hM_x1 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |spatialDeriv m t x j a| ≤ M)
    (q : ℕ) (hqT : (q : ℝ) * k ≤ T) :
    let h : ℝ := 1 / (N : ℝ)
    let um : ℕ → GridVec N := fun r ↦ interpVec h (m ((r : ℝ) * k))
    gridGradLinfNorm N h (um q) ≤ 3 * M := by
  intro h um
  have hmem : (q : ℝ) * k ∈ Set.Icc (0 : ℝ) T := ⟨mul_nonneg (Nat.cast_nonneg q) hk.le, hqT⟩
  exact gridGradLinfNorm_interpVec_le N hN M (m ((q : ℝ) * k))
    (fun a ↦ (hx4 _ hmem a).of_le (by norm_num))
    (fun x hx j a ↦ by simpa only [spatialDeriv_apply] using hM_x1 _ hmem x hx j a)

/-- One-step temporal increment bound `‖um^{n+2} - um^{n+1}‖_∞ ≤ C k`. -/
theorem exact_traj_step_diff (N : ℕ) {T k α M : ℝ} (hk : 0 < k) (hα : 0 < α)
    {m₀ : (Fin 3 → ℝ) → Fin 3 → ℝ} {m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hsol : IsLLSolution α T m₀ m)
    (ht3 : ∀ x ∈ cubeDomain, ∀ a : Fin 3, ContDiffOn ℝ 3 (fun τ ↦ m τ x a) (Set.Icc 0 T))
    (hM_x : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |spatialDeriv m t x j a| ≤ M ∧ |spatialSecondDeriv m t x j a| ≤ M)
    (n : ℕ) (hnT : ((n + 2 : ℕ) : ℝ) * k ≤ T) :
    let h : ℝ := 1 / (N : ℝ)
    let um : ℕ → GridVec N := fun r ↦ interpVec h (m ((r : ℝ) * k))
    gridLinfNorm (um (n + 2) - um (n + 1)) ≤
      Real.sqrt 3 * (6 * M + 3 * α * M + 9 * α * M ^ 2) * k := by
  intro h um
  have h1 : ((n + 1 : ℕ) : ℝ) * k ∈ Set.Icc (0 : ℝ) T :=
    ⟨mul_nonneg (Nat.cast_nonneg _) hk.le, by
      have : ((n + 1 : ℕ) : ℝ) * k ≤ ((n + 2 : ℕ) : ℝ) * k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (n + 1)) hk.le
      linarith⟩
  have h2 : ((n + 2 : ℕ) : ℝ) * k ∈ Set.Icc (0 : ℝ) T :=
    ⟨mul_nonneg (Nat.cast_nonneg _) hk.le, hnT⟩
  have hbd := gridLinfNorm_interpVec_sub_step_le N h2 h1 m
    (fun x hx a ↦ (ht3 x hx a).of_le (by norm_num))
    (abs_timeDeriv_le_of_isLLSolution hα hsol hM_x)
  have hdiff : |((n + 2 : ℕ) : ℝ) * k - ((n + 1 : ℕ) : ℝ) * k| = k := by
    rw [show ((n + 2 : ℕ) : ℝ) * k - ((n + 1 : ℕ) : ℝ) * k = k by push_cast; ring,
      abs_of_pos hk]
  dsimp only [um, h]
  rwa [hdiff] at hbd

/-- Combined extrapolated-exact-solution bounds and truncation estimate `(consistency-2)` at
step `n` (`(bound-1)`, `(bound-5-2)`). -/
theorem exact_traj_hat_bounds (N : ℕ) (hN : 0 < N) {T k α M : ℝ}
    (hk : 0 < k) (hα : 0 < α) (hT : 0 < T)
    {m₀ : (Fin 3 → ℝ) → Fin 3 → ℝ} {m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hsol : IsLLSolution α T m₀ m)
    (ht3 : ∀ x ∈ cubeDomain, ∀ a : Fin 3, ContDiffOn ℝ 3 (fun τ ↦ m τ x a) (Set.Icc 0 T))
    (ht2_x1 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      ContDiffOn ℝ 2 (fun τ ↦ spatialDeriv m τ x j a) (Set.Icc 0 T))
    (ht2_x2 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      ContDiffOn ℝ 2 (fun τ ↦ spatialSecondDeriv m τ x j a) (Set.Icc 0 T))
    (hx4 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ a : Fin 3, ContDiffOn ℝ 4 (fun x ↦ m t x a) cubeDomain)
    (hxt2 : ∀ a : Fin 3,
      ContDiffOn ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) ↦ m q.1 q.2 a) (Set.Icc 0 T ×ˢ cubeDomain))
    (hM_t : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ m s x a) (Set.Icc 0 T) τ| ≤ M ∧
      |iteratedDerivWithin 3 (fun s ↦ m s x a) (Set.Icc 0 T) τ| ≤ M)
    (hM_tx : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ spatialDeriv m s x j a) (Set.Icc 0 T) τ| ≤ M ∧
      |iteratedDerivWithin 2 (fun s ↦ spatialSecondDeriv m s x j a) (Set.Icc 0 T) τ| ≤ M)
    (hM_x : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |spatialDeriv m t x j a| ≤ M ∧
      |spatialSecondDeriv m t x j a| ≤ M ∧
      |iteratedDerivWithin 3 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M ∧
      |iteratedDerivWithin 4 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M)
    (n : ℕ) (hnT : ((n + 2 : ℕ) : ℝ) * k ≤ T) :
    let h : ℝ := 1 / (N : ℝ)
    let um : ℕ → GridVec N := fun r ↦ interpVec h (m ((r : ℝ) * k))
    gridLinfNorm (extrapVec (um n) (um (n + 1))) ≤ 1 + 2 * M * k ^ 2 ∧
    gridGradLinfNorm N h (extrapVec (um n) (um (n + 1))) ≤ 9 * M ∧
    gridGradL4Norm N h (extrapVec (um n) (um (n + 1))) ≤ 9 * M ∧
    gridLinfNorm (vecLaplacian N h (extrapVec (um n) (um (n + 1)))) ≤ 36 * M ∧
    gridL2Norm N h (truncError N h k α um n) ≤
      (15 * M + α * M + (72 + 324 * α) * M ^ 2 + 18 * α * M ^ 3) * (k ^ 2 + h ^ 2) := by
  intro h um
  have ht0 : 0 ≤ (n : ℝ) * k := mul_nonneg (Nat.cast_nonneg n) hk.le
  have htT : (n : ℝ) * k + 2 * k ≤ T := by
    have : (n : ℝ) * k + 2 * k = ((n + 2 : ℕ) : ℝ) * k := by push_cast; ring
    linarith
  have ht0_mem : (n : ℝ) * k ∈ Set.Icc (0 : ℝ) T := ⟨ht0, by linarith⟩
  have ht1_mem : (n : ℝ) * k + k ∈ Set.Icc (0 : ℝ) T := ⟨by linarith, by linarith⟩
  have h1_cast : ((n + 1 : ℕ) : ℝ) * k = (n : ℝ) * k + k := by push_cast; ring
  have h2_cast : ((n + 2 : ℕ) : ℝ) * k = (n : ℝ) * k + 2 * k := by push_cast; ring
  have hhat_eq : extrapVec (um n) (um (n + 1)) =
      extrapVec (interpVec h (m ((n : ℝ) * k))) (interpVec h (m ((n : ℝ) * k + k))) := by
    dsimp only [um]; rw [h1_cast]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hhat_eq]
    exact gridLinfNorm_hat_um_le N hk ht0 htT m
      (fun x hx ↦ ((isLLSolution_def _ _ _ _).mp hsol).2.1 _
        (by rw [← h2_cast]; exact ⟨by linarith, hnT⟩) x hx)
      (fun x hx a ↦ (ht3 x hx a).of_le (by norm_num))
      (fun τ hτ x hx a ↦ (hM_t τ hτ x hx a).1)
  · rw [hhat_eq]
    exact gridGradLinfNorm_hat_um_le N hN ht0_mem ht1_mem m
      (fun τ hτ a ↦ (hx4 τ hτ a).of_le (by norm_num))
      (fun τ hτ x hx j a ↦ (hM_x τ hτ x hx j a).1)
  · rw [hhat_eq]
    exact gridGradL4Norm_hat_um_le N hN ht0_mem ht1_mem m
      (fun τ hτ a ↦ (hx4 τ hτ a).of_le (by norm_num))
      (fun τ hτ x hx j a ↦ (hM_x τ hτ x hx j a).1)
  · rw [hhat_eq]
    exact gridLinfNorm_vecLaplacian_hat_um_le N hN ht0_mem ht1_mem m
      (fun τ hτ x hx j hxj a ↦ by
        simpa only [spatialDeriv_apply, Pi.zero_apply] using
          congrFun (((isLLSolution_def _ _ _ _).mp hsol).2.2.1 τ hτ x hx j hxj) a)
      (fun τ hτ a ↦ (hx4 τ hτ a).of_le (by norm_num))
      (fun τ hτ x hx j a ↦ (hM_x τ hτ x hx j a).2.1)
  · exact truncation_error_le N hN hk hα hT hsol ht3 ht2_x1 ht2_x2 hx4 hxt2 hM_t hM_tx hM_x
      n hnT

end ExactTrajectoryBounds

/-! ### 2. A-Priori Recovery from `(bound-2)` -/

section AprioriRecovery

/-- Recovers `(bound-3-1)`, `(bound-4)`, and `(bound-5-3)` for `0 ≤ p ≤ Q` under `(bound-2)` up to
`Q` and initial $O(k^2 + h^2)$ bounds at `p = 0, 1`. -/
theorem apriori_bounds_up_to (N : ℕ) (hN : 0 < N) {C₁ C₂ k α M C_init C₅₄ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hk : 0 < k) (hk_le1 : k ≤ 1) (hα : 3 < α)
    (hC_init : 0 ≤ C_init) (hC₅₄ : 0 ≤ C₅₄)
    (hk_C₁ : C₁ * (1 / (N : ℝ)) ≤ k) (hk_C₂ : k ≤ C₂ * (1 / (N : ℝ)))
    (um m_sol tilde_m : ℕ → GridVec N) (Q : ℕ)
    (hinit : ∀ p < 2,
      gridL2Norm N (1 / (N : ℝ)) (um p - m_sol p) +
        gridGradL2Norm N (1 / (N : ℝ)) (um p - m_sol p) ≤
        C_init * (k ^ 2 + (1 / (N : ℝ)) ^ 2))
    (h_e : ∀ p ≤ Q, gridL2Norm N (1 / (N : ℝ)) (um p - m_sol p) ≤ k ^ (31 / 16 : ℝ))
    (h_te : ∀ p, 2 ≤ p → p ≤ Q →
      gridL2Norm N (1 / (N : ℝ)) (um p - tilde_m p) ≤ 2 * k ^ (15 / 8 : ℝ) ∧
      gridGradL2Norm N (1 / (N : ℝ)) (um p - tilde_m p) ≤ (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ))
    (h_h1_54 : ∀ p, 2 ≤ p → p ≤ Q →
      gridGradL2Norm N (1 / (N : ℝ)) (um p - m_sol p) ≤
        (5 / 4 : ℝ) * gridGradL2Norm N (1 / (N : ℝ)) (um p - tilde_m p) +
        C₅₄ * gridL2Norm N (1 / (N : ℝ)) (um p - tilde_m p))
    (hk_c54 : 2 * C₅₄ * k ^ (1 / 2 : ℝ) ≤ 3 / 8)
    (hk_inf_init : 3 * (108 * Real.sqrt C₂ * C_init * (1 + 1 / C₁ ^ 2) * k ^ (3 / 2 : ℝ)) ≤
      (Real.sqrt (alpha1Sq α) - 1) / 2)
    (hk_inf_main : 3 * (108 * Real.sqrt C₂ * k ^ (7 / 8 : ℝ)) ≤
      (Real.sqrt (alpha1Sq α) - 1) / 2)
    (hk_ext_um : 2 * M * k ^ 2 ≤ (Real.sqrt (alpha1Sq α) - 1) / 2)
    (hk_l4_init : C₂ ^ (3 / 4 : ℝ) * C_init * (1 + 1 / C₁ ^ 2) * k ^ (5 / 4 : ℝ) ≤ 1 / 3)
    (hk_l4_main : C₂ ^ (3 / 4 : ℝ) * k ^ (5 / 8 : ℝ) ≤ 1 / 3) :
    let h : ℝ := 1 / (N : ℝ)
    let e : ℕ → GridVec N := fun p ↦ um p - m_sol p
    (∀ p, 2 ≤ p → p ≤ Q → gridGradL2Norm N h (e p) ≤ k ^ (11 / 8 : ℝ)) ∧
    (∀ p ≤ Q, 3 * gridLinfNorm (e p) ≤ (Real.sqrt (alpha1Sq α) - 1) / 2 ∧
      gridGradL4Norm N h (e p) ≤ 1 / 3) ∧
    (∀ n, n + 1 ≤ Q →
      gridLinfNorm (extrapVec (um n) (um (n + 1))) ≤ 1 + 2 * M * k ^ 2 →
      gridGradL4Norm N h (extrapVec (um n) (um (n + 1))) ≤ 9 * M →
      gridLinfNorm (extrapVec (m_sol n) (m_sol (n + 1))) ≤ Real.sqrt (alpha1Sq α) ∧
      gridGradL4Norm N h (extrapVec (m_sol n) (m_sol (n + 1))) ≤ 9 * M + 1) := by
  intro h e
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : 0 < h := div_pos zero_lt_one hN_pos
  have hk_11_nn : 0 ≤ k ^ (11 / 8 : ℝ) := Real.rpow_nonneg hk.le _
  have hgrad_bd : ∀ p, 2 ≤ p → p ≤ Q → gridGradL2Norm N h (e p) ≤ k ^ (11 / 8 : ℝ) := by
    intro p hp2 hpQ
    obtain ⟨hl2, hgrad⟩ := h_te p hp2 hpQ
    have h54 := h_h1_54 p hp2 hpQ
    have hk_pow : k ^ (15 / 8 : ℝ) = k ^ (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ) := by
      rw [← Real.rpow_add hk]; norm_num
    have hterm2 : C₅₄ * gridL2Norm N h (um p - tilde_m p) ≤ (3 / 8 : ℝ) * k ^ (11 / 8 : ℝ) := by
      calc C₅₄ * gridL2Norm N h (um p - tilde_m p)
          ≤ C₅₄ * (2 * k ^ (15 / 8 : ℝ)) := mul_le_mul_of_nonneg_left hl2 hC₅₄
        _ = (2 * C₅₄ * k ^ (1 / 2 : ℝ)) * k ^ (11 / 8 : ℝ) := by rw [hk_pow]; ring
        _ ≤ (3 / 8 : ℝ) * k ^ (11 / 8 : ℝ) := mul_le_mul_of_nonneg_right hk_c54 hk_11_nn
    dsimp only [e]
    linarith
  have hinf_l4 : ∀ p ≤ Q, 3 * gridLinfNorm (e p) ≤ (Real.sqrt (alpha1Sq α) - 1) / 2 ∧
      gridGradL4Norm N h (e p) ≤ 1 / 3 := by
    intro p hpQ
    have hinv_12 : h ^ (-1 / 2 : ℝ) ≤ Real.sqrt C₂ * k ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      simpa only [show -(1 / 2 : ℝ) = -1 / 2 by norm_num] using
        inv_h_rpow_le (r := 1 / 2) hC₂ hh_pos hk (by norm_num) hk_C₂
    have hinv_34 : h ^ (-3 / 4 : ℝ) ≤ C₂ ^ (3 / 4 : ℝ) * k ^ (-3 / 4 : ℝ) := by
      simpa only [show -(3 / 4 : ℝ) = -3 / 4 by norm_num] using
        inv_h_rpow_le (r := 3 / 4) hC₂ hh_pos hk (by norm_num) hk_C₂
    have hh1_inv := gridLinfNorm_le_h1_inverse N hN (e p)
    have hl4_inv := gridGradL4Norm_le_inv_l2 N hh_pos (e p)
    rcases lt_or_ge p 2 with hp2 | hp2
    · have hi := hinit p hp2
      have hk2_h2 := k2_add_h2_le hC₁ hh_pos.le hk_C₁
      have he_sum : gridL2Norm N h (e p) + gridGradL2Norm N h (e p) ≤
          C_init * (1 + 1 / C₁ ^ 2) * k ^ 2 :=
        hi.trans (by
          calc C_init * (k ^ 2 + h ^ 2) ≤ C_init * ((1 + 1 / C₁ ^ 2) * k ^ 2) :=
                mul_le_mul_of_nonneg_left hk2_h2 hC_init
            _ = C_init * (1 + 1 / C₁ ^ 2) * k ^ 2 := by ring)
      have he_grad : gridGradL2Norm N h (e p) ≤ C_init * (1 + 1 / C₁ ^ 2) * k ^ 2 :=
        (le_add_of_nonneg_left (gridL2Norm_nonneg N h (e p))).trans he_sum
      have hk32 : k ^ (-1 / 2 : ℝ) * k ^ 2 = k ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast k 2, ← Real.rpow_add hk]; norm_num
      have hk54 : k ^ (-3 / 4 : ℝ) * k ^ 2 = k ^ (5 / 4 : ℝ) := by
        rw [← Real.rpow_natCast k 2, ← Real.rpow_add hk]; norm_num
      have hinf_le : gridLinfNorm (e p) ≤
          108 * Real.sqrt C₂ * C_init * (1 + 1 / C₁ ^ 2) * k ^ (3 / 2 : ℝ) := by
        calc gridLinfNorm (e p) ≤ 54 * h ^ (-1 / 2 : ℝ) *
              (gridL2Norm N h (e p) + gridGradL2Norm N h (e p)) := hh1_inv
          _ ≤ 54 * (Real.sqrt C₂ * k ^ (-1 / 2 : ℝ)) *
                (C_init * (1 + 1 / C₁ ^ 2) * k ^ 2) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hinv_12 (by norm_num)) he_sum
                (add_nonneg (gridL2Norm_nonneg _ _ _) (gridGradL2Norm_nonneg _ _ _))
                (by positivity)
          _ = 54 * Real.sqrt C₂ * C_init * (1 + 1 / C₁ ^ 2) * (k ^ (-1 / 2 : ℝ) * k ^ 2) := by
              ring
          _ = 54 * Real.sqrt C₂ * C_init * (1 + 1 / C₁ ^ 2) * k ^ (3 / 2 : ℝ) := by rw [hk32]
          _ ≤ 108 * Real.sqrt C₂ * C_init * (1 + 1 / C₁ ^ 2) * k ^ (3 / 2 : ℝ) := by
              have hnn : 0 ≤ Real.sqrt C₂ * C_init * (1 + 1 / C₁ ^ 2) * k ^ (3 / 2 : ℝ) := by
                positivity
              linarith
      have hl4_le : gridGradL4Norm N h (e p) ≤
          C₂ ^ (3 / 4 : ℝ) * C_init * (1 + 1 / C₁ ^ 2) * k ^ (5 / 4 : ℝ) := by
        calc gridGradL4Norm N h (e p) ≤ h ^ (-3 / 4 : ℝ) * gridGradL2Norm N h (e p) := hl4_inv
          _ ≤ (C₂ ^ (3 / 4 : ℝ) * k ^ (-3 / 4 : ℝ)) * (C_init * (1 + 1 / C₁ ^ 2) * k ^ 2) :=
              mul_le_mul hinv_34 he_grad (gridGradL2Norm_nonneg _ _ _) (by positivity)
          _ = C₂ ^ (3 / 4 : ℝ) * C_init * (1 + 1 / C₁ ^ 2) * (k ^ (-3 / 4 : ℝ) * k ^ 2) := by
              ring
          _ = C₂ ^ (3 / 4 : ℝ) * C_init * (1 + 1 / C₁ ^ 2) * k ^ (5 / 4 : ℝ) := by rw [hk54]
      exact ⟨by linarith, hl4_le.trans hk_l4_init⟩
    · have he_l2 : gridL2Norm N h (e p) ≤ k ^ (11 / 8 : ℝ) :=
        (h_e p hpQ).trans (Real.rpow_le_rpow_of_exponent_ge hk hk_le1 (by norm_num))
      have he_grad : gridGradL2Norm N h (e p) ≤ k ^ (11 / 8 : ℝ) := hgrad_bd p hp2 hpQ
      have hk78 : k ^ (-1 / 2 : ℝ) * (2 * k ^ (11 / 8 : ℝ)) = 2 * k ^ (7 / 8 : ℝ) := by
        rw [mul_left_comm, ← Real.rpow_add hk]; norm_num
      have hk58 : k ^ (-3 / 4 : ℝ) * k ^ (11 / 8 : ℝ) = k ^ (5 / 8 : ℝ) := by
        rw [← Real.rpow_add hk]; norm_num
      have hinf_le : gridLinfNorm (e p) ≤ 108 * Real.sqrt C₂ * k ^ (7 / 8 : ℝ) := by
        calc gridLinfNorm (e p) ≤ 54 * h ^ (-1 / 2 : ℝ) *
              (gridL2Norm N h (e p) + gridGradL2Norm N h (e p)) := hh1_inv
          _ ≤ 54 * (Real.sqrt C₂ * k ^ (-1 / 2 : ℝ)) * (2 * k ^ (11 / 8 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hinv_12 (by norm_num))
                (by linarith) (add_nonneg (gridL2Norm_nonneg _ _ _)
                  (gridGradL2Norm_nonneg _ _ _)) (by positivity)
          _ = 54 * Real.sqrt C₂ * (k ^ (-1 / 2 : ℝ) * (2 * k ^ (11 / 8 : ℝ))) := by ring
          _ = 108 * Real.sqrt C₂ * k ^ (7 / 8 : ℝ) := by rw [hk78]; ring
      have hl4_le : gridGradL4Norm N h (e p) ≤ C₂ ^ (3 / 4 : ℝ) * k ^ (5 / 8 : ℝ) := by
        calc gridGradL4Norm N h (e p) ≤ h ^ (-3 / 4 : ℝ) * gridGradL2Norm N h (e p) := hl4_inv
          _ ≤ (C₂ ^ (3 / 4 : ℝ) * k ^ (-3 / 4 : ℝ)) * k ^ (11 / 8 : ℝ) :=
              mul_le_mul hinv_34 he_grad (gridGradL2Norm_nonneg _ _ _) (by positivity)
          _ = C₂ ^ (3 / 4 : ℝ) * (k ^ (-3 / 4 : ℝ) * k ^ (11 / 8 : ℝ)) := by ring
          _ = C₂ ^ (3 / 4 : ℝ) * k ^ (5 / 8 : ℝ) := by rw [hk58]
      exact ⟨by linarith, hl4_le.trans hk_l4_main⟩
  refine ⟨hgrad_bd, hinf_l4, ?_⟩
  intro n hnQ hhat_um_inf hhat_um_l4
  have hn0 : n ≤ Q := by omega
  have hn1 : n + 1 ≤ Q := hnQ
  have hsplit : extrapVec (m_sol n) (m_sol (n + 1)) =
      extrapVec (um n) (um (n + 1)) - extrapVec (e n) (e (n + 1)) := by
    ext p a; simp only [extrapVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e]; ring
  have hex_inf : gridLinfNorm (extrapVec (e n) (e (n + 1))) ≤
      2 * gridLinfNorm (e (n + 1)) + gridLinfNorm (e n) := by
    rw [extrapVec_def]
    refine (gridLinfNorm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [gridLinfNorm_smul, abs_of_pos zero_lt_two]
  have hex_l4 : gridGradL4Norm N h (extrapVec (e n) (e (n + 1))) ≤
      2 * gridGradL4Norm N h (e (n + 1)) + gridGradL4Norm N h (e n) := by
    rw [extrapVec_def]
    refine (gridGradL4Norm_sub_le N hh_pos.le _ _).trans (add_le_add ?_ le_rfl)
    rw [gridGradL4Norm_smul N hh_pos.le, abs_of_pos zero_lt_two]
  have ha1_ge : 1 < alpha1Sq α := by rw [alpha1Sq_def]; linarith
  have hsq_ge : 1 ≤ Real.sqrt (alpha1Sq α) := Real.one_le_sqrt.mpr ha1_ge.le
  constructor
  · rw [hsplit]
    have htri := (gridLinfNorm_sub_le _ _).trans (add_le_add hhat_um_inf hex_inf)
    linarith [(hinf_l4 n hn0).1, (hinf_l4 (n + 1) hn1).1]
  · rw [hsplit]
    have htri := (gridGradL4Norm_sub_le N hh_pos.le _ _).trans (add_le_add hhat_um_l4 hex_l4)
    linarith [(hinf_l4 n hn0).2, (hinf_l4 (n + 1) hn1).2]

end AprioriRecovery

/-! ### 3. Telescoped Grönwall Energy Inequality `(convergence-6-1)` -/

section GronwallStepBound

/-- Exponential Grönwall squared constant multiplying `(k^2 + h^2)^2` in `(convergence-6-1)`. -/
noncomputable def gronwallCoeffSq (α T C_rhs C_init C_τ : ℝ) : ℝ :=
  Real.exp ((64 * C_rhs + 4) * T) *
    ((18 + 8 * T * (1 + (α - 3) / 12)) * C_init ^ 2 + 2 * T * C_τ ^ 2)

theorem gronwallCoeffSq_def (α T C_rhs C_init C_τ : ℝ) :
    gronwallCoeffSq α T C_rhs C_init C_τ =
      Real.exp ((64 * C_rhs + 4) * T) *
        ((18 + 8 * T * (1 + (α - 3) / 12)) * C_init ^ 2 + 2 * T * C_τ ^ 2) := by
  rfl

/-- Non-negativity of `gronwallCoeffSq` for `α > 3` and `T > 0`. -/
theorem gronwallCoeffSq_nonneg {α T C_rhs C_init C_τ : ℝ} (hα : 3 < α) (hT : 0 < T) :
    0 ≤ gronwallCoeffSq α T C_rhs C_init C_τ := by
  rw [gronwallCoeffSq_def]
  have h1 : 0 ≤ 18 + 8 * T * (1 + (α - 3) / 12) := by positivity
  positivity

/-- **Telescoped Grönwall energy bound `(convergence-6-1)`**: sums the step-wise projection-energy
inequalities up to `S` and applies `discrete_gronwall_nonneg_forcing_exp_sum` to bound `E₂ m`,
`4 * k * Φ_G m`, and cumulative dissipation `k * γ₀ * ∑ G (n + 2)`. -/
theorem gronwall_bound_of_steps (N : ℕ) {T k α C_rhs C_init C_τ : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hα : 3 < α) (hC_rhs : 0 ≤ C_rhs)
    (hk_step : 24 * k * C_rhs + 2 * k ≤ 1)
    (um m_sol tilde_m : ℕ → GridVec N) (S : ℕ) (hS : 1 ≤ S)
    (hST : ((S + 1 : ℕ) : ℝ) * k ≤ T)
    (hinit : ∀ p < 2,
      gridL2Norm N (1 / (N : ℝ)) (um p - m_sol p) +
        gridGradL2Norm N (1 / (N : ℝ)) (um p - m_sol p) ≤
        C_init * (k ^ 2 + (1 / (N : ℝ)) ^ 2))
    (htrunc : ∀ n < S,
      gridL2Norm N (1 / (N : ℝ)) (truncError N (1 / (N : ℝ)) k α um n) ≤
        C_τ * (k ^ 2 + (1 / (N : ℝ)) ^ 2))
    (hsteps : ∀ n < S,
      let h : ℝ := 1 / (N : ℝ)
      let δ : ℝ := largeDampingDelta α
      let γ₀ : ℝ := α - 3
      let e : ℕ → GridVec N := fun q ↦ um q - m_sol q
      let te : ℕ → GridVec N := fun q ↦ um q - tilde_m q
      let G : ℕ → ℝ := fun p ↦ if p < 2 then 0 else gridGradNormSq N h (te p)
      let S_v : ℕ → ℝ := fun p ↦ if p < 2 then gridGradNormSq N h (e p) else 0
      let C_v : ℕ → ℝ := fun p ↦ if p < 2 then 0 else gridNormSq N h (te p - e p)
      gridNormSq N h (e (n + 2)) - gridNormSq N h (e (n + 1)) +
        gridNormSq N h ((2 : ℝ) • e (n + 2) - e (n + 1)) -
        gridNormSq N h ((2 : ℝ) • e (n + 1) - e n) + C_v (n + 2) +
        4 * k * ((3 / 2 : ℝ) * (1 + δ) * (1 + γ₀ / 12) + γ₀ / 4) *
          gridGradNormSq N h (te (n + 2)) -
        4 * k * (1 + δ) * (1 + γ₀ / 12) * (G (n + 1) + (1 / 2 : ℝ) * G n) ≤
        (8 * k * C_rhs + k) * gridNormSq N h (e (n + 2)) +
        (12 * k * C_rhs + k) * gridNormSq N h (e (n + 1)) +
        (12 * k * C_rhs) * gridNormSq N h (e n) +
        (8 * k * C_rhs) * (C_v (n + 2) + C_v (n + 1) + C_v n) +
        4 * k * (1 + γ₀ / 12) * (S_v (n + 1) + S_v n / 2) +
        2 * k * gridNormSq N h (truncError N h k α um n) +
        (if n = 0 then 2 * gridNormSq N h (e 1) else 0)) :
    let h : ℝ := 1 / (N : ℝ)
    let γ₀ : ℝ := α - 3
    let e : ℕ → GridVec N := fun q ↦ um q - m_sol q
    let te : ℕ → GridVec N := fun q ↦ um q - tilde_m q
    let E₂ : ℕ → ℝ := fun n ↦
      gridNormSq N h (e (n + 1)) + gridNormSq N h ((2 : ℝ) • e (n + 1) - e n)
    let G : ℕ → ℝ := fun p ↦ if p < 2 then 0 else gridGradNormSq N h (te p)
    let Φ_G : ℕ → ℝ := fun n ↦
      (1 + largeDampingDelta α) * (1 + γ₀ / 12) * ((3 / 2 : ℝ) * G (n + 1) + (1 / 2 : ℝ) * G n)
    ∀ m, 1 ≤ m → m ≤ S →
      (1 / 2 : ℝ) * E₂ m + 4 * k * Φ_G m +
          k * γ₀ * ∑ n ∈ Finset.range m, G (n + 2) ≤
        gronwallCoeffSq α T C_rhs C_init C_τ * (k ^ 2 + h ^ 2) ^ 2 := by
  intro h γ₀ e te E₂ G Φ_G
  have hh_nn : 0 ≤ h := div_nonneg zero_le_one (Nat.cast_nonneg N)
  have hγ_pos : 0 < γ₀ := sub_pos.mpr hα
  have hδ_pos : 0 < largeDampingDelta α := (large_damping_coeff_ineq hα).2.1
  have hK_nn : 0 ≤ (1 + largeDampingDelta α) * (1 + γ₀ / 12) := by positivity
  have hkc : 0 ≤ k * C_rhs := mul_nonneg hk.le hC_rhs
  have hk24 : 24 * k * C_rhs ≤ 1 := by linarith
  have hk12 : 12 * k * C_rhs ≤ 1 / 2 := by linarith
  have hk8 : 8 * k * C_rhs + k ≤ 1 / 2 := by linarith
  have hk_T : k ≤ T := by
    have h12 : (1 : ℝ) ≤ ((S + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ S + 1)
    nlinarith
  let S_v : ℕ → ℝ := fun p ↦ if p < 2 then gridGradNormSq N h (e p) else 0
  let C_v : ℕ → ℝ := fun p ↦ if p < 2 then 0 else gridNormSq N h (te p - e p)
  have hE2_nn : ∀ n, 0 ≤ E₂ n := fun n ↦
    add_nonneg (gridNormSq_nonneg N hh_nn _) (gridNormSq_nonneg N hh_nn _)
  have hG_nn : ∀ n, 0 ≤ G n := fun n ↦ by
    dsimp [G]; split_ifs <;> [exact le_rfl; exact gridGradNormSq_nonneg N hh_nn _]
  have hSv_nn : ∀ n, 0 ≤ S_v n := fun n ↦ by
    dsimp [S_v]; split_ifs <;> [exact gridGradNormSq_nonneg N hh_nn _; exact le_rfl]
  have hCv_nn : ∀ n, 0 ≤ C_v n := fun n ↦ by
    dsimp [C_v]; split_ifs <;> [exact le_rfl; exact gridNormSq_nonneg N hh_nn _]
  have hΦ_nn : ∀ n, 0 ≤ Φ_G n := fun n ↦
    mul_nonneg hK_nn (add_nonneg (mul_nonneg (by norm_num) (hG_nn _))
      (mul_nonneg (by norm_num) (hG_nn _)))
  have hΦ0 : Φ_G 0 = 0 := by
    have h0 : G 0 = 0 := ite_eq_left (by omega)
    have h1 : G 1 = 0 := ite_eq_left (by omega)
    dsimp [Φ_G]; rw [h0, h1]; ring
  have hinit_sq : ∀ p < 2,
      gridNormSq N h (e p) ≤ C_init ^ 2 * (k ^ 2 + h ^ 2) ^ 2 ∧
      gridGradNormSq N h (e p) ≤ C_init ^ 2 * (k ^ 2 + h ^ 2) ^ 2 := fun p hp ↦ by
    have hi := hinit p hp
    have hl2_le : gridL2Norm N h (e p) ≤ C_init * (k ^ 2 + h ^ 2) :=
      (le_add_of_nonneg_right (gridGradL2Norm_nonneg _ _ _)).trans hi
    have hgl2_le : gridGradL2Norm N h (e p) ≤ C_init * (k ^ 2 + h ^ 2) :=
      (le_add_of_nonneg_left (gridL2Norm_nonneg _ _ _)).trans hi
    rw [← gridL2Norm_sq N hh_nn, ← gridGradL2Norm_sq N hh_nn]
    exact ⟨(pow_le_pow_left₀ (gridL2Norm_nonneg _ _ _) hl2_le 2).trans_eq (by ring),
      (pow_le_pow_left₀ (gridGradL2Norm_nonneg _ _ _) hgl2_le 2).trans_eq (by ring)⟩
  let a : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * E₂ n + 4 * k * Φ_G n
  let b : ℕ → ℝ := fun n ↦ γ₀ * G (n + 1)
  let c : ℕ → ℝ := fun _ ↦ 2 * C_τ ^ 2 * (k ^ 2 + h ^ 2) ^ 2
  let d : ℕ → ℝ := fun _ ↦ 64 * C_rhs + 4
  let C₀ : ℝ := E₂ 0 + 2 * gridNormSq N h (e 1) + (1 / 2 : ℝ) * gridNormSq N h (e 0) +
    4 * T * (1 + γ₀ / 12) * ((1 / 2 : ℝ) * gridGradNormSq N h (e 0) +
      (3 / 2 : ℝ) * gridGradNormSq N h (e 1))
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦
    add_nonneg (mul_nonneg (by norm_num) (hE2_nn n)) (mul_nonneg (by positivity) (hΦ_nn n))
  have hb_nn : ∀ n, 0 ≤ b n := fun n ↦ mul_nonneg hγ_pos.le (hG_nn _)
  have hc_nn : ∀ n, 0 ≤ c n := fun _ ↦ by positivity
  have hd_nn : ∀ n, 0 ≤ d n := fun _ ↦ by positivity
  have hC₀_nn : 0 ≤ C₀ := by
    have := hE2_nn 0
    have := gridNormSq_nonneg N hh_nn (e 0)
    have := gridNormSq_nonneg N hh_nn (e 1)
    have := gridGradNormSq_nonneg N hh_nn (e 0)
    have := gridGradNormSq_nonneg N hh_nn (e 1)
    positivity
  have hE2_le_a : ∀ n, E₂ n ≤ 2 * a n := fun n ↦ by
    dsimp [a]; linarith [mul_nonneg (by positivity : 0 ≤ 8 * k) (hΦ_nn n)]
  have hcore : ∀ m, 1 ≤ m → m ≤ S →
      a m + k * ∑ n ∈ Finset.range m, b (n + 1) ≤
        k * ∑ n ∈ Finset.range m, a n * d n + k * ∑ n ∈ Finset.range m, c n + C₀ := by
    intro m hm1 hmS
    have hsum_lhs_rhs :
        ∑ n ∈ Finset.range m, ((E₂ (n + 1) - E₂ n) + C_v (n + 2) +
          (4 * k * Φ_G (n + 1) - 4 * k * Φ_G n) + k * γ₀ * G (n + 2)) ≤
        ∑ n ∈ Finset.range m,
          ((8 * k * C_rhs + k) * gridNormSq N h (e (n + 2)) +
          (12 * k * C_rhs + k) * gridNormSq N h (e (n + 1)) +
          (12 * k * C_rhs) * gridNormSq N h (e n) +
          (8 * k * C_rhs) * (C_v (n + 2) + C_v (n + 1) + C_v n) +
          4 * k * (1 + γ₀ / 12) * (S_v (n + 1) + S_v n / 2) +
          2 * k * gridNormSq N h (truncError N h k α um n) +
          (if n = 0 then 2 * gridNormSq N h (e 1) else 0)) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hnS : n < S := lt_of_lt_of_le (Finset.mem_range.mp hn) hmS
      have hs := hsteps n hnS
      have hGn : (if n + 2 < 2 then 0 else gridGradNormSq N h (te (n + 2))) =
          gridGradNormSq N h (te (n + 2)) := ite_eq_right (by omega)
      have hstep_eq :
          (E₂ (n + 1) - E₂ n) + C_v (n + 2) + (4 * k * Φ_G (n + 1) - 4 * k * Φ_G n) +
            k * γ₀ * G (n + 2) =
          gridNormSq N h (e (n + 2)) - gridNormSq N h (e (n + 1)) +
            gridNormSq N h ((2 : ℝ) • e (n + 2) - e (n + 1)) -
            gridNormSq N h ((2 : ℝ) • e (n + 1) - e n) + C_v (n + 2) +
            4 * k * ((3 / 2 : ℝ) * (1 + largeDampingDelta α) * (1 + γ₀ / 12) + γ₀ / 4) *
              gridGradNormSq N h (te (n + 2)) -
            4 * k * (1 + largeDampingDelta α) * (1 + γ₀ / 12) *
              (G (n + 1) + (1 / 2 : ℝ) * G n) := by
        dsimp only [E₂, Φ_G]
        rw [← hGn]
        dsimp only [G]
        ring
      rw [hstep_eq]
      exact hs
    have hlhs_simp :
        ∑ n ∈ Finset.range m, ((E₂ (n + 1) - E₂ n) + C_v (n + 2) +
          (4 * k * Φ_G (n + 1) - 4 * k * Φ_G n) + k * γ₀ * G (n + 2)) =
        (E₂ m - E₂ 0) + (∑ n ∈ Finset.range m, C_v (n + 2)) +
          4 * k * Φ_G m + k * ∑ n ∈ Finset.range m, b (n + 1) := by
      simp only [Finset.sum_add_distrib]
      have hE := Finset.sum_range_sub E₂ m
      have hΦ := Finset.sum_range_sub (fun n ↦ 4 * k * Φ_G n) m
      rw [hΦ0, mul_zero, sub_zero] at hΦ
      have hG : ∑ n ∈ Finset.range m, k * γ₀ * G (n + 2) =
          k * ∑ n ∈ Finset.range m, b (n + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by dsimp [b]; ring
      rw [hE, hΦ, hG]
    have hCv_sum :
        ∑ n ∈ Finset.range m, (8 * k * C_rhs) * (C_v (n + 2) + C_v (n + 1) + C_v n) ≤
        ∑ n ∈ Finset.range m, C_v (n + 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h1 : ∑ n ∈ Finset.range m, C_v (n + 1) ≤ ∑ n ∈ Finset.range m, C_v (n + 2) := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by omega)
        rw [Finset.sum_range_succ', show C_v 1 = 0 from ite_eq_left (by omega), add_zero]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun _ _ _ ↦ hCv_nn _
      have h0 : ∑ n ∈ Finset.range m, C_v n ≤ ∑ n ∈ Finset.range m, C_v (n + 2) := by
        rcases lt_or_ge m 2 with hm2 | hm2
        · have : m = 1 := by omega
          subst this; simp only [Finset.range_one, Finset.sum_singleton,
            show C_v 0 = 0 from ite_eq_left (by omega)]
          exact hCv_nn 2
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hm2
          rw [hr, Finset.sum_range_succ', Finset.sum_range_succ',
            show C_v 0 = 0 from ite_eq_left (by omega),
            show C_v 1 = 0 from ite_eq_left (by omega), add_zero, add_zero]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ ↦ hCv_nn _
      have hsum_nn : 0 ≤ ∑ n ∈ Finset.range m, C_v (n + 2) :=
        Finset.sum_nonneg fun _ _ ↦ hCv_nn _
      calc 8 * k * C_rhs * (∑ n ∈ Finset.range m, C_v (n + 2) +
              ∑ n ∈ Finset.range m, C_v (n + 1) + ∑ n ∈ Finset.range m, C_v n)
          ≤ 8 * k * C_rhs * (3 * ∑ n ∈ Finset.range m, C_v (n + 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (24 * k * C_rhs) * ∑ n ∈ Finset.range m, C_v (n + 2) := by ring
        _ ≤ 1 * ∑ n ∈ Finset.range m, C_v (n + 2) :=
            mul_le_mul_of_nonneg_right hk24 hsum_nn
        _ = ∑ n ∈ Finset.range m, C_v (n + 2) := one_mul _
    have he_sum :
        ∑ n ∈ Finset.range m,
          ((8 * k * C_rhs + k) * gridNormSq N h (e (n + 2)) +
          (12 * k * C_rhs + k) * gridNormSq N h (e (n + 1)) +
          (12 * k * C_rhs) * gridNormSq N h (e n)) ≤
        (1 / 2 : ℝ) * E₂ m + (1 / 2 : ℝ) * gridNormSq N h (e 0) +
          k * ∑ n ∈ Finset.range m, a n * d n := by
      have h_sub_E2 : ∀ r, gridNormSq N h (e (r + 1)) ≤ E₂ r := fun r ↦ by
        dsimp [E₂]; linarith [gridNormSq_nonneg N hh_nn ((2 : ℝ) • e (r + 1) - e r)]
      have he1_sum : ∑ n ∈ Finset.range m, gridNormSq N h (e (n + 1)) ≤
          ∑ n ∈ Finset.range m, E₂ n :=
        Finset.sum_le_sum fun n _ ↦ h_sub_E2 n
      have he2_sum : ∑ n ∈ Finset.range m, gridNormSq N h (e (n + 2)) ≤
          gridNormSq N h (e (m + 1)) + ∑ n ∈ Finset.range m, E₂ n := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by omega)
        rw [Finset.sum_range_succ]
        have hpart : ∑ n ∈ Finset.range r, gridNormSq N h (e (n + 2)) ≤
            ∑ n ∈ Finset.range (r + 1), gridNormSq N h (e (n + 1)) := by
          rw [Finset.sum_range_succ']
          exact le_add_of_le_of_nonneg le_rfl (gridNormSq_nonneg N hh_nn _)
        linarith [hpart, h_sub_E2 r,
          show ∑ n ∈ Finset.range (r + 1), gridNormSq N h (e (n + 1)) ≤
            ∑ n ∈ Finset.range (r + 1), E₂ n from
            Finset.sum_le_sum fun n _ ↦ h_sub_E2 n]
      have he0_sum : ∑ n ∈ Finset.range m, gridNormSq N h (e n) ≤
          gridNormSq N h (e 0) + ∑ n ∈ Finset.range m, E₂ n := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by omega)
        rw [Finset.sum_range_succ']
        have hpart : ∑ n ∈ Finset.range r, gridNormSq N h (e (n + 1)) ≤
            ∑ n ∈ Finset.range (r + 1), E₂ n :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ ↦ gridNormSq_nonneg N hh_nn _).trans
              (Finset.sum_le_sum fun n _ ↦ h_sub_E2 n)
        linarith
      have hEa : ∑ n ∈ Finset.range m, E₂ n ≤ 2 * ∑ n ∈ Finset.range m, a n := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n _ ↦ hE2_le_a n
      have hEm : gridNormSq N h (e (m + 1)) ≤ E₂ m := h_sub_E2 m
      have hsum1 := mul_le_mul_of_nonneg_left he2_sum (by positivity : 0 ≤ 8 * k * C_rhs + k)
      have hsum2 := mul_le_mul_of_nonneg_left he1_sum (by positivity : 0 ≤ 12 * k * C_rhs + k)
      have hsum3 := mul_le_mul_of_nonneg_left he0_sum (by positivity : 0 ≤ 12 * k * C_rhs)
      have h_lead : (8 * k * C_rhs + k) * gridNormSq N h (e (m + 1)) ≤ (1 / 2 : ℝ) * E₂ m :=
        (mul_le_mul_of_nonneg_left hEm (by positivity)).trans
          (mul_le_mul_of_nonneg_right hk8 (hE2_nn m))
      have h_e0 : (12 * k * C_rhs) * gridNormSq N h (e 0) ≤
          (1 / 2 : ℝ) * gridNormSq N h (e 0) :=
        mul_le_mul_of_nonneg_right hk12 (gridNormSq_nonneg N hh_nn _)
      have hd_sum : ∑ n ∈ Finset.range m, a n * d n =
          (64 * C_rhs + 4) * ∑ n ∈ Finset.range m, a n := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by dsimp [d]; ring
      have had : (32 * k * C_rhs + 2 * k) * ∑ n ∈ Finset.range m, E₂ n ≤
          k * ∑ n ∈ Finset.range m, a n * d n := by
        calc (32 * k * C_rhs + 2 * k) * ∑ n ∈ Finset.range m, E₂ n
            ≤ (32 * k * C_rhs + 2 * k) * (2 * ∑ n ∈ Finset.range m, a n) :=
              mul_le_mul_of_nonneg_left hEa (by positivity)
          _ = k * ∑ n ∈ Finset.range m, a n * d n := by rw [hd_sum]; ring
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum]
      linarith
    have hSv_sum :
        ∑ n ∈ Finset.range m, 4 * k * (1 + γ₀ / 12) * (S_v (n + 1) + S_v n / 2) ≤
        4 * T * (1 + γ₀ / 12) * ((1 / 2 : ℝ) * gridGradNormSq N h (e 0) +
          (3 / 2 : ℝ) * gridGradNormSq N h (e 1)) := by
      have hS1 : ∑ n ∈ Finset.range m, S_v (n + 1) ≤ S_v 1 := by
        have hp := sum_prefix_le_two (fun n ↦ hSv_nn (n + 1))
          (fun n hn ↦ ite_eq_right (by omega)) m
        rwa [show S_v (1 + 1) = 0 from ite_eq_right (by omega), add_zero] at hp
      have hS0 : ∑ n ∈ Finset.range m, S_v n ≤ S_v 0 + S_v 1 :=
        sum_prefix_le_two hSv_nn (fun n hn ↦ ite_eq_right (by omega)) m
      have hS0_eq : S_v 0 = gridGradNormSq N h (e 0) := ite_eq_left (by omega)
      have hS1_eq : S_v 1 = gridGradNormSq N h (e 1) := ite_eq_left (by omega)
      have hdiv : ∑ n ∈ Finset.range m, S_v n / 2 = (∑ n ∈ Finset.range m, S_v n) / 2 := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hdiv]
      have hmul1 : 4 * k * (1 + γ₀ / 12) *
          (∑ n ∈ Finset.range m, S_v (n + 1) + (∑ n ∈ Finset.range m, S_v n) / 2) ≤
          4 * k * (1 + γ₀ / 12) * ((1 / 2 : ℝ) * gridGradNormSq N h (e 0) +
            (3 / 2 : ℝ) * gridGradNormSq N h (e 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hS1_eq] at hS1; rw [hS0_eq, hS1_eq] at hS0
        linarith
      exact hmul1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_T (by norm_num))
          (by positivity))
        (add_nonneg (mul_nonneg (by norm_num) (gridGradNormSq_nonneg N hh_nn _))
          (mul_nonneg (by norm_num) (gridGradNormSq_nonneg N hh_nn _))))
    have htr_sum :
        ∑ n ∈ Finset.range m, 2 * k * gridNormSq N h (truncError N h k α um n) ≤
        k * ∑ n ∈ Finset.range m, c n := by
      calc ∑ n ∈ Finset.range m, 2 * k * gridNormSq N h (truncError N h k α um n)
          ≤ ∑ _ ∈ Finset.range m, (2 * k) * (C_τ ^ 2 * (k ^ 2 + h ^ 2) ^ 2) := by
            refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            have htn := htrunc n (lt_of_lt_of_le (Finset.mem_range.mp hn) hmS)
            rw [← gridL2Norm_sq N hh_nn]
            exact (pow_le_pow_left₀ (gridL2Norm_nonneg _ _ _) htn 2).trans_eq (by ring)
        _ = k * ∑ n ∈ Finset.range m, c n := by
            simp only [c, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
    have hj_sum : ∑ n ∈ Finset.range m, (if n = 0 then 2 * gridNormSq N h (e 1) else 0) =
        2 * gridNormSq N h (e 1) := by
      rw [Finset.sum_ite_eq']; simp [show 0 ∈ Finset.range m from Finset.mem_range.mpr hm1]
    rw [hlhs_simp] at hsum_lhs_rhs
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hj_sum] at hsum_lhs_rhs
    have ha_m : a m + (E₂ m / 2 - E₂ 0) = E₂ m - E₂ 0 + 4 * k * Φ_G m := by dsimp [a]; ring
    dsimp only [C₀]
    linarith [hsum_lhs_rhs, hCv_sum, he_sum, hSv_sum, htr_sum]
  let a' : ℕ → ℝ := fun n ↦ if n ≤ S then a n else 0
  let b' : ℕ → ℝ := fun n ↦ if n ≤ S then b n else 0
  have ha'_nn : ∀ n, 0 ≤ a' n := fun n ↦ by dsimp [a']; split_ifs <;> [exact ha_nn n; exact le_rfl]
  have hb'_nn : ∀ n, 0 ≤ b' n := fun n ↦ by dsimp [b']; split_ifs <;> [exact hb_nn n; exact le_rfl]
  have hle' : ∀ m ≥ 1,
      a' m + k * ∑ n ∈ Finset.range m, b' (n + 1) ≤
        k * ∑ n ∈ Finset.range m, a' n * d n + k * ∑ n ∈ Finset.range m, c n + C₀ := by
    intro m hm1
    have ha_sum_eq : ∀ r ≤ S, ∑ n ∈ Finset.range r, a' n * d n =
        ∑ n ∈ Finset.range r, a n * d n := fun r hrS ↦
      Finset.sum_congr rfl fun n hn ↦ by
        have hnS : n ≤ S := (Finset.mem_range.mp hn).le.trans hrS
        dsimp [a']; rw [ite_eq_left hnS]
    have hb_sum_eq : ∀ r ≤ S, ∑ n ∈ Finset.range r, b' (n + 1) =
        ∑ n ∈ Finset.range r, b (n + 1) := fun r hrS ↦
      Finset.sum_congr rfl fun n hn ↦ by
        have hn1S : n + 1 ≤ S := (Finset.mem_range.mp hn).trans_le hrS
        dsimp [b']; rw [ite_eq_left hn1S]
    by_cases hmS : m ≤ S
    · rw [show a' m = a m from ite_eq_left hmS, hb_sum_eq m hmS, ha_sum_eq m hmS]
      exact hcore m hm1 hmS
    · have hm_gt : S < m := Nat.lt_of_not_le hmS
      have ha'm : a' m = 0 := ite_eq_right hmS
      have hb_trunc : ∑ n ∈ Finset.range m, b' (n + 1) = ∑ n ∈ Finset.range S, b (n + 1) := by
        rw [← Finset.sum_range_add_sum_Ico _ hm_gt.le, hb_sum_eq S le_rfl]
        have hzero : ∑ n ∈ Finset.Ico S m, b' (n + 1) = 0 :=
          Finset.sum_eq_zero fun n hn ↦ by
            have hnS : ¬ n + 1 ≤ S := by have := (Finset.mem_Ico.mp hn).1; omega
            dsimp [b']; rw [ite_eq_right hnS]
        rw [hzero, add_zero]
      have ha_le : ∑ n ∈ Finset.range S, a n * d n ≤ ∑ n ∈ Finset.range m, a' n * d n := by
        rw [← ha_sum_eq S le_rfl]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_gt.le)
          fun n _ _ ↦ mul_nonneg (ha'_nn n) (hd_nn n)
      have hc_le : ∑ n ∈ Finset.range S, c n ≤ ∑ n ∈ Finset.range m, c n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_gt.le) fun n _ _ ↦ hc_nn n
      have hcore_S := hcore S hS le_rfl
      have hka_le := mul_le_mul_of_nonneg_left ha_le hk.le
      have hkc_le := mul_le_mul_of_nonneg_left hc_le hk.le
      have haS_nn : 0 ≤ a S := ha_nn S
      rw [ha'm, hb_trunc]
      linarith
  have hgron := discrete_gronwall_nonneg_forcing_exp_sum hk.le hC₀_nn ha'_nn hb'_nn hc_nn hd_nn hle'
  intro m hm1 hmS
  have hm_bd := hgron m hm1
  have ha'_m : a' m = a m := ite_eq_left hmS
  have hb'_m : ∑ n ∈ Finset.range m, b' (n + 1) = ∑ n ∈ Finset.range m, b (n + 1) :=
    Finset.sum_congr rfl fun n hn ↦ by
      dsimp [b']; exact ite_eq_left ((Finset.mem_range.mp hn).trans_le hmS)
  have ha'_0 : a' 0 = a 0 := ite_eq_left (Nat.zero_le S)
  have ha0_eq : a 0 = (1 / 2 : ℝ) * E₂ 0 := by dsimp [a]; rw [hΦ0]; ring
  have hmT : (m : ℝ) * k ≤ T := by
    have hm_cast : (m : ℝ) ≤ ((S + 1 : ℕ) : ℝ) := by exact_mod_cast hmS.trans (Nat.le_succ S)
    exact (mul_le_mul_of_nonneg_right hm_cast hk.le).trans hST
  have hd_sum : k * ∑ n ∈ Finset.range m, d n ≤ (64 * C_rhs + 4) * T := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc k * ((m : ℝ) * (64 * C_rhs + 4)) = ((m : ℝ) * k) * (64 * C_rhs + 4) := by ring
      _ ≤ T * (64 * C_rhs + 4) := mul_le_mul_of_nonneg_right hmT (by positivity)
      _ = (64 * C_rhs + 4) * T := by ring
  have hexp_le : Real.exp (k * ∑ n ∈ Finset.range m, d n) ≤
      Real.exp ((64 * C_rhs + 4) * T) := Real.exp_le_exp.mpr hd_sum
  have hc_sum : k * ∑ n ∈ Finset.range m, c n ≤ 2 * T * C_τ ^ 2 * (k ^ 2 + h ^ 2) ^ 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc k * ((m : ℝ) * (2 * C_τ ^ 2 * (k ^ 2 + h ^ 2) ^ 2)) =
          ((m : ℝ) * k) * (2 * C_τ ^ 2 * (k ^ 2 + h ^ 2) ^ 2) := by ring
      _ ≤ T * (2 * C_τ ^ 2 * (k ^ 2 + h ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_right hmT (by positivity)
      _ = 2 * T * C_τ ^ 2 * (k ^ 2 + h ^ 2) ^ 2 := by ring
  have hE2_0_le : E₂ 0 ≤ 7 * gridNormSq N h (e 1) + 3 * gridNormSq N h (e 0) := by
    dsimp [E₂]; linarith [gridNormSq_two_sub_le N hh_nn (e 1) (e 0)]
  have h0_sq := hinit_sq 0 (by omega)
  have h1_sq := hinit_sq 1 (by omega)
  have hE2_0_c : E₂ 0 ≤ 10 * (C_init ^ 2 * (k ^ 2 + h ^ 2) ^ 2) := by
    linarith [hE2_0_le, h0_sq.1, h1_sq.1]
  have hC0_a0 : C₀ + a' 0 ≤ (18 + 8 * T * (1 + γ₀ / 12)) * C_init ^ 2 * (k ^ 2 + h ^ 2) ^ 2 := by
    rw [ha'_0, ha0_eq]
    have hgrad01 :
        4 * T * (1 + γ₀ / 12) *
          ((1 / 2 : ℝ) * gridGradNormSq N h (e 0) + (3 / 2 : ℝ) * gridGradNormSq N h (e 1)) ≤
        4 * T * (1 + γ₀ / 12) * (2 * (C_init ^ 2 * (k ^ 2 + h ^ 2) ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [h0_sq.2, h1_sq.2]
    have hkh_nn : 0 ≤ C_init ^ 2 * (k ^ 2 + h ^ 2) ^ 2 := by positivity
    dsimp only [C₀]
    linarith [hE2_0_c, h0_sq.1, h1_sq.1, hgrad01]
  have hrhs_in : k * ∑ n ∈ Finset.range m, c n + (C₀ + a' 0) ≤
      ((18 + 8 * T * (1 + γ₀ / 12)) * C_init ^ 2 + 2 * T * C_τ ^ 2) *
        (k ^ 2 + h ^ 2) ^ 2 := by
    linarith
  have hrhs_out :
      Real.exp (k * ∑ n ∈ Finset.range m, d n) *
        (k * ∑ n ∈ Finset.range m, c n + (C₀ + a' 0)) ≤
      gronwallCoeffSq α T C_rhs C_init C_τ * (k ^ 2 + h ^ 2) ^ 2 := by
    rw [gronwallCoeffSq_def]
    calc Real.exp (k * ∑ n ∈ Finset.range m, d n) *
          (k * ∑ n ∈ Finset.range m, c n + (C₀ + a' 0))
        ≤ Real.exp ((64 * C_rhs + 4) * T) *
            (((18 + 8 * T * (1 + γ₀ / 12)) * C_init ^ 2 + 2 * T * C_τ ^ 2) *
              (k ^ 2 + h ^ 2) ^ 2) :=
          mul_le_mul hexp_le hrhs_in
            (add_nonneg (mul_nonneg hk.le (Finset.sum_nonneg fun n _ ↦ hc_nn n))
              (add_nonneg hC₀_nn (ha'_nn 0)))
            (Real.exp_pos _).le
      _ = (Real.exp ((64 * C_rhs + 4) * T) *
            ((18 + 8 * T * (1 + (α - 3) / 12)) * C_init ^ 2 + 2 * T * C_τ ^ 2)) *
            (k ^ 2 + h ^ 2) ^ 2 := by
          dsimp [γ₀]; ring
  rw [ha'_m, hb'_m] at hm_bd
  have hlhs_eq : a m + k * ∑ n ∈ Finset.range m, b (n + 1) =
      (1 / 2 : ℝ) * E₂ m + 4 * k * Φ_G m + k * γ₀ * ∑ n ∈ Finset.range m, G (n + 2) := by
    dsimp only [a, b]
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum]
  rw [← hlhs_eq]
  exact hm_bd.trans hrhs_out

end GronwallStepBound

end Papers.arxiv_2111_07537
