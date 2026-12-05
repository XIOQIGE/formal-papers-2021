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

public import Papers.arxiv_2111_07537.ConvergenceStep

/-!
# Landau–Lifshitz BDF2 Scheme: Main Convergence Theorem 2.1

Closes the mathematical induction using `inductive_apriori_step` and `gronwall_bound_of_apriori`
(`ConvergenceStep.lean`) to prove Theorem 2.1 (`\label{cccthm2}`, `\label{convergence-0}`) of
Cai–Chen–Wang–Xie (`arXiv:2111.07537`) under standard Lean axioms, together with a non-vacuity
witness instantiating all hypotheses jointly on a nontrivial initial-perturbation trajectory:

1. `convergence_alg22_general_init`: full `ℓ^∞(0, T; ℓ^2) ∩ ℓ^2(0, T; H_h^1)` convergence error
   estimate `(convergence-0)` when `‖∇_h (𝒫_h m(t₁) - \tilde{m}^1)‖_2 ≤ C_init (k^2 + h^2)`.
2. `convergence_alg22_from_two`: unconditional form of `(convergence-0)` summing `p ∈ [2, n]`
   without restricting the uninitialized first intermediate step `\tilde{m}^1`.
3. `convergence_alg22` (`\label{cccthm2}`, `\label{convergence-0}`): headline convergence theorem
   with `\tilde{m}^1 = m^1`.
4. `convergence_alg22_nonvacuity_witness`: explicit joint witness on `T = 1`, `α = 4`, `N ≥ 2`,
   `n = 2` with nonzero error `‖𝒫_h m(t₂) - m^2‖_2 > 0`.

## Source correspondence

* `manuscript_arXiv.tex` (`\label{cccthm2}`, `\label{convergence-0}`,
  `L500–506`; proof in `\label{sec: convergence}`): `convergence_alg22`,
  `convergence_alg22_general_init`, `convergence_alg22_from_two`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2111_07537

/-! ### 1. Algebraic and Finset Helpers -/

section Helpers

private lemma rpow_le_inv_of_le_pow_sixteen {k A e : ℝ} (hk : 0 < k) (hk_le1 : k ≤ 1)
    (hA : 0 < A) (hkA : k ≤ (1 / A) ^ 16) (he : 1 / 16 ≤ e) :
    k ^ e ≤ 1 / A := by
  have hk_e : k ^ e ≤ k ^ (1 / 16 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hk hk_le1 he
  have hk_16 : k ^ (1 / 16 : ℝ) ≤ ((1 / A) ^ 16) ^ (1 / 16 : ℝ) :=
    Real.rpow_le_rpow hk.le hkA (by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hk_16
  norm_num at hk_16
  rw [← one_div] at hk_16
  exact hk_e.trans hk_16

private lemma coeff_mul_rpow_le_one {k A a e : ℝ} (hk : 0 < k) (hk_le1 : k ≤ 1)
    (ha_le : a ≤ A) (hA : 0 < A) (hkA : k ≤ (1 / A) ^ 16) (he : 1 / 16 ≤ e) :
    a * k ^ e ≤ 1 := by
  have h1 := rpow_le_inv_of_le_pow_sixteen hk hk_le1 hA hkA he
  calc a * k ^ e ≤ A * (1 / A) := mul_le_mul ha_le h1 (Real.rpow_nonneg hk.le _) hA.le
    _ = 1 := mul_one_div_cancel hA.ne'

private lemma sum_Icc_two_eq_sum_range_add_two (f : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∑ p ∈ Finset.Icc 2 n, f p = ∑ r ∈ Finset.range (n - 1), f (r + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  clear hn
  rw [show m + 2 - 1 = m + 1 by omega]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 2 + 1), Finset.sum_range_succ, ih]

private lemma sum_Icc_one_eq_add_Icc_two (f : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∑ p ∈ Finset.Icc 1 n, f p = f 1 + ∑ p ∈ Finset.Icc 2 n, f p := by
  have hset : insert 1 (Finset.Icc 2 n) = Finset.Icc 1 n := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [← hset, Finset.sum_insert (by simp)]

private lemma alpha1_sqrt_sub_one_pos {α : ℝ} (hα : 3 < α) :
    0 < (Real.sqrt (alpha1Sq α) - 1) / 2 := by
  have h1 : 1 < alpha1Sq α := by rw [alpha1Sq_def]; linarith
  have hsq : 1 < Real.sqrt (alpha1Sq α) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one h1
  linarith

end Helpers

/-! ### 2. Main Convergence Theorems `(cccthm2)` / `(convergence-0)` -/

section MainConvergence

private lemma convergence_alg22_core {T α C₁ C₂ C_init M : ℝ}
    (hT : 0 < T) (hα : 3 < α) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC_init : 0 ≤ C_init)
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
      |iteratedDerivWithin 4 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M) :
    ∃ k₀ > 0, ∃ C > 0, ∃ K_gron ≥ 0,
      C = Real.sqrt (2 * K_gron) + Real.sqrt (K_gron / (α - 3)) + 1 ∧
      ∀ (N : ℕ), 0 < N → ∀ {k : ℝ}, 0 < k → k ≤ k₀ →
        C₁ * (1 / (N : ℝ)) ≤ k → k ≤ C₂ * (1 / (N : ℝ)) →
        ∀ (m_sol tilde_m : ℕ → GridVec N),
          (∀ p : ℕ, p < 2 →
            gridL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - m_sol p) +
              gridGradL2Norm N (1 / (N : ℝ))
                (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - m_sol p) ≤
              C_init * (k ^ 2 + (1 / (N : ℝ)) ^ 2)) →
          (∀ r : ℕ, ((r + 2 : ℕ) : ℝ) * k ≤ T →
            IsAlg22Step N (1 / (N : ℝ)) k α (m_sol r) (m_sol (r + 1))
              (m_sol (r + 2)) (tilde_m (r + 2))) →
          ∀ n : ℕ, 2 ≤ n → (n : ℝ) * k ≤ T →
            let h : ℝ := 1 / (N : ℝ)
            let um : ℕ → GridVec N := fun q ↦ interpVec h (m ((q : ℝ) * k))
            gridL2Norm N h (um n - m_sol n) ≤ Real.sqrt (2 * K_gron) * (k ^ 2 + h ^ 2) ∧
            Real.sqrt (k * ∑ p ∈ Finset.Icc 2 n, gridGradNormSq N h (um p - tilde_m p)) ≤
              Real.sqrt (K_gron / (α - 3)) * (k ^ 2 + h ^ 2) := by
  have hM_nn : 0 ≤ M := by
    have hx0 : (0 : Fin 3 → ℝ) ∈ cubeDomain :=
      (mem_cubeDomain_iff _).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
    exact (abs_nonneg _).trans (hM_x 0 ⟨le_rfl, hT.le⟩ 0 hx0 0 0).1
  have hCstar : 0 ≤ 3 * M := by positivity
  have hδ_pos : 0 < largeDampingDelta α := (large_damping_coeff_ineq hα).2.1
  have hγ_pos : 0 < α - 3 := sub_pos.mpr hα
  obtain ⟨k₀_h1, hk₀_h1, Cδ, hCδ, hstab⟩ := exists_proj_h1_stability hC₂ hCstar hδ_pos
  obtain ⟨k₀_54, hk₀_54, C₅₄, hC₅₄, h54⟩ := exists_proj_h1_l2_norm_five_quarters hC₂ hCstar
  let δ := largeDampingDelta α
  let C_τ := truncConst α M
  let C_rhs := energyStepConst α δ Cδ (9 * M) (36 * M) (9 * M + 1) (9 * M)
  let K_gron := gronwallCoeffSq α T C_rhs C_init C_τ
  let B_step := stepRhsBound α T C₁ C_init M Cδ
  have hC_rhs_nn : 0 ≤ C_rhs := energyStepConst_nonneg hα hδ_pos hCδ.le
  have hK_gron_nn : 0 ≤ K_gron := gronwallCoeffSq_nonneg hα hT
  have hB_nn : 0 ≤ B_step := stepRhsBound_nonneg hα hT hCδ.le
  let R_exp := (Real.sqrt (alpha1Sq α) - 1) / 2
  have hR_pos : 0 < R_exp := alpha1_sqrt_sub_one_pos hα
  let a₀ := C_init * (1 + 1 / C₁ ^ 2)
  let a₄ := 540 * Real.sqrt C₂
  let a₆ := 4 * Real.sqrt 3 * (6 * M + 3 * α * M + 9 * α * M ^ 2)
  let a₇ := (16 / 3 : ℝ) * C₅₄
  let a₈ := 3 * (108 * Real.sqrt C₂ * a₀) / R_exp
  let a₉ := 3 * (108 * Real.sqrt C₂) / R_exp
  let a₁₀ := 2 * M / R_exp
  let a₁₁ := 3 * (C₂ ^ (3 / 4 : ℝ) * a₀)
  let a₁₂ := 3 * C₂ ^ (3 / 4 : ℝ)
  let a₁₃ := 12 * B_step
  have ha₀ : 0 ≤ a₀ := by dsimp [a₀]; positivity
  have ha₄ : 0 ≤ a₄ := by dsimp [a₄]; positivity
  have ha₆ : 0 ≤ a₆ := by dsimp [a₆]; positivity
  have ha₇ : 0 ≤ a₇ := by dsimp [a₇]; positivity
  have ha₈ : 0 ≤ a₈ := by dsimp [a₈]; positivity
  have ha₉ : 0 ≤ a₉ := by dsimp [a₉]; positivity
  have ha₁₀ : 0 ≤ a₁₀ := by dsimp [a₁₀]; positivity
  have ha₁₁ : 0 ≤ a₁₁ := by dsimp [a₁₁]; positivity
  have ha₁₂ : 0 ≤ a₁₂ := by dsimp [a₁₂]; positivity
  have ha₁₃ : 0 ≤ a₁₃ := by dsimp [a₁₃]; positivity
  let A_max : ℝ := 1 + a₀ + a₄ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃
  have hA_ge1 : 1 ≤ A_max := by dsimp [A_max]; linarith
  have hA_pos : 0 < A_max := by linarith
  let k₀ : ℝ :=
    min k₀_h1 (min k₀_54 (min ((1 / 13 : ℝ) ^ 4) (min (1 / (24 * C_rhs + 2)) ((1 / A_max) ^ 16))))
  have hk₀_pos : 0 < k₀ := by
    refine lt_min hk₀_h1 (lt_min hk₀_54 (lt_min (by norm_num) (lt_min ?_ ?_)))
    · positivity
    · exact pow_pos (one_div_pos.mpr hA_pos) 16
  let C : ℝ := Real.sqrt (2 * K_gron) + Real.sqrt (K_gron / (α - 3)) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨k₀, hk₀_pos, C, hC_pos, K_gron, hK_gron_nn, rfl, ?_⟩
  intro N hN k hk hk_k₀ hk_C₁ hk_C₂ m_sol tilde_m hinit hsteps
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_nn : 0 ≤ (1 / (N : ℝ)) := by positivity
  have hk_h1 : k ≤ k₀_h1 := hk_k₀.trans (min_le_left _ _)
  have hk_54 : k ≤ k₀_54 := hk_k₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hk_le13 : k ≤ (1 / 13 : ℝ) ^ 4 :=
    hk_k₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hk_le1 : k ≤ 1 := hk_le13.trans (by norm_num)
  have hk_step_raw : k ≤ 1 / (24 * C_rhs + 2) :=
    hk_k₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hk_A : k ≤ (1 / A_max) ^ 16 :=
    hk_k₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hk_step : 24 * k * C_rhs + 2 * k ≤ 1 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 24 * C_rhs + 2)).mp hk_step_raw
    linarith [hmul]
  have hk_a0 : a₀ * k ^ (1 / 16 : ℝ) ≤ 1 :=
    coeff_mul_rpow_le_one (e := 1 / 16) hk hk_le1 (by dsimp [A_max]; linarith) hA_pos hk_A le_rfl
  have hk_small : 540 * Real.sqrt C₂ * k ^ (1 / 8 : ℝ) ≤ 1 :=
    coeff_mul_rpow_le_one (e := 1 / 8) hk hk_le1 (by dsimp [A_max]; linarith) hA_pos hk_A
      (by norm_num)
  have hk_diff : Real.sqrt 3 * (6 * M + 3 * α * M + 9 * α * M ^ 2) * k ^ (1 / 8 : ℝ) ≤ 1 / 4 := by
    have h1 := coeff_mul_rpow_le_one (a := a₆) (e := 1 / 8) hk hk_le1 (by dsimp [A_max]; linarith)
      hA_pos hk_A (by norm_num)
    dsimp [a₆] at h1; linarith
  have hk_c54 : 2 * C₅₄ * k ^ (1 / 2 : ℝ) ≤ 3 / 8 := by
    have h1 := coeff_mul_rpow_le_one (a := a₇) (e := 1 / 2) hk hk_le1 (by dsimp [A_max]; linarith)
      hA_pos hk_A (by norm_num)
    dsimp [a₇] at h1; linarith
  have hk_inf_init : 3 * (108 * Real.sqrt C₂ * C_init * (1 + 1 / C₁ ^ 2) * k ^ (3 / 2 : ℝ)) ≤
      R_exp := by
    have h1 := coeff_mul_rpow_le_one (a := a₈) (e := 3 / 2) hk hk_le1 (by dsimp [A_max]; linarith)
      hA_pos hk_A (by norm_num)
    have h2 : a₈ * R_exp = 3 * (108 * Real.sqrt C₂ * a₀) := by
      dsimp [a₈]; exact div_mul_cancel₀ _ hR_pos.ne'
    have hmul := mul_le_mul_of_nonneg_right h1 hR_pos.le
    rw [one_mul, mul_right_comm, h2] at hmul
    dsimp [a₀] at hmul; linarith
  have hk_inf_main : 3 * (108 * Real.sqrt C₂ * k ^ (7 / 8 : ℝ)) ≤ R_exp := by
    have h1 := coeff_mul_rpow_le_one (a := a₉) (e := 7 / 8) hk hk_le1 (by dsimp [A_max]; linarith)
      hA_pos hk_A (by norm_num)
    have h2 : a₉ * R_exp = 3 * (108 * Real.sqrt C₂) := by
      dsimp [a₉]; exact div_mul_cancel₀ _ hR_pos.ne'
    have hmul := mul_le_mul_of_nonneg_right h1 hR_pos.le
    rw [one_mul, mul_right_comm, h2] at hmul
    rwa [← mul_assoc]
  have hk_ext_um : 2 * M * k ^ 2 ≤ R_exp := by
    have h1 := coeff_mul_rpow_le_one (a := a₁₀) (e := 2) hk hk_le1 (by dsimp [A_max]; linarith)
      hA_pos hk_A (by norm_num)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    have h2 : a₁₀ * R_exp = 2 * M := by dsimp [a₁₀]; exact div_mul_cancel₀ _ hR_pos.ne'
    have hmul := mul_le_mul_of_nonneg_right h1 hR_pos.le
    rw [one_mul, mul_right_comm, h2] at hmul
    exact hmul
  have hk_l4_init : C₂ ^ (3 / 4 : ℝ) * C_init * (1 + 1 / C₁ ^ 2) * k ^ (5 / 4 : ℝ) ≤ 1 / 3 := by
    have h1 := coeff_mul_rpow_le_one (a := a₁₁) (e := 5 / 4) hk hk_le1 (by dsimp [A_max]; linarith)
      hA_pos hk_A (by norm_num)
    dsimp [a₁₁, a₀] at h1; linarith
  have hk_l4_main : C₂ ^ (3 / 4 : ℝ) * k ^ (5 / 8 : ℝ) ≤ 1 / 3 := by
    have h1 := coeff_mul_rpow_le_one (a := a₁₂) (e := 5 / 8) hk hk_le1 (by dsimp [A_max]; linarith)
      hA_pos hk_A (by norm_num)
    dsimp [a₁₂] at h1; linarith
  have hk_rhs : 12 * B_step * k ^ (1 / 8 : ℝ) ≤ 1 :=
    coeff_mul_rpow_le_one (e := 1 / 8) hk hk_le1 (by dsimp [A_max]; linarith) hA_pos hk_A
      (by norm_num)
  let h : ℝ := 1 / (N : ℝ)
  let um : ℕ → GridVec N := fun q ↦ interpVec h (m ((q : ℝ) * k))
  have hapriori : ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) * k ≤ T →
      (∀ p ≤ Q, gridL2Norm N h (um p - m_sol p) ≤ k ^ (31 / 16 : ℝ)) ∧
      (∀ p, 2 ≤ p → p ≤ Q →
        gridL2Norm N h (um p - tilde_m p) ≤ 2 * k ^ (15 / 8 : ℝ) ∧
        gridGradL2Norm N h (um p - tilde_m p) ≤ (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ)) := by
    intro Q
    induction Q with
    | zero => intro hQ _; omega
    | succ Q ih =>
      intro _ hQT
      rcases Nat.eq_zero_or_pos Q with rfl | hQ_pos
      · refine ⟨fun p hp ↦ ?_, fun p hp2 hp1 ↦ by omega⟩
        have hi := hinit p (by omega)
        have hl2 : gridL2Norm N h (um p - m_sol p) ≤ C_init * (k ^ 2 + h ^ 2) :=
          (le_add_of_nonneg_right (gridGradL2Norm_nonneg _ _ _)).trans hi
        have hk2 : k ^ 2 = k ^ (1 / 16 : ℝ) * k ^ (31 / 16 : ℝ) := by
          rw [← Real.rpow_natCast k 2, ← Real.rpow_add hk]; norm_num
        calc gridL2Norm N h (um p - m_sol p) ≤ C_init * (k ^ 2 + h ^ 2) := hl2
          _ ≤ C_init * ((1 + 1 / C₁ ^ 2) * k ^ 2) :=
              mul_le_mul_of_nonneg_left (k2_add_h2_le hC₁ hh_nn hk_C₁) hC_init
          _ = (a₀ * k ^ (1 / 16 : ℝ)) * k ^ (31 / 16 : ℝ) := by
              dsimp [a₀]; rw [hk2]; ring
          _ ≤ 1 * k ^ (31 / 16 : ℝ) :=
              mul_le_mul_of_nonneg_right hk_a0 (Real.rpow_nonneg hk.le _)
          _ = k ^ (31 / 16 : ℝ) := one_mul _
      · have hQ_ge1 : 1 ≤ Q := hQ_pos
        have hQT_Q : (Q : ℝ) * k ≤ T :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ Q) hk.le).trans hQT
        obtain ⟨ih_e, ih_te⟩ := ih hQ_ge1 hQT_Q
        have hstep_Q := inductive_apriori_step N hN hC₁ hC₂ hk hT hα hC_init hCδ.le hC₅₄.le
          hk_le13 hk_h1 hk_54 hk_C₁ hk_C₂ hk_small hk_step hk_diff hk_c54
          hk_inf_init hk_inf_main hk_ext_um hk_l4_init hk_l4_main hk_rhs
          hsol ht3 ht2_x1 ht2_x2 hx4 hxt2 hM_t hM_tx hM_x hstab h54 m_sol tilde_m Q hQ_ge1 hQT
          hinit (fun r hrQ ↦ hsteps r (by
            have hrT : ((r + 2 : ℕ) : ℝ) * k ≤ ((Q + 1 : ℕ) : ℝ) * k :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r + 2 ≤ Q + 1)) hk.le
            exact hrT.trans hQT))
          ih_e ih_te
        dsimp only at hstep_Q
        refine ⟨fun p hp ↦ ?_, fun p hp2 hpQ ↦ ?_⟩
        · rcases Nat.lt_or_eq_of_le hp with hlt | rfl
          · exact ih_e p (Nat.lt_succ_iff.mp hlt)
          · exact hstep_Q.2.2
        · rcases Nat.lt_or_eq_of_le hpQ with hlt | rfl
          · exact ih_te p hp2 (Nat.lt_succ_iff.mp hlt)
          · exact ⟨hstep_Q.1, hstep_Q.2.1⟩
  intro n hn2 hnT h um
  have hap := hapriori n (by omega) hnT
  have hS_ge1 : 1 ≤ n - 1 := by omega
  have hST : (((n - 1) + 1 : ℕ) : ℝ) * k ≤ T := by
    rwa [show (n - 1) + 1 = n by omega]
  have hgron := gronwall_bound_of_apriori N hN hC₁ hC₂ hk hT hα hC_init hCδ.le hC₅₄.le
    hk_le13 hk_h1 hk_54 hk_C₁ hk_C₂ hk_small hk_step hk_diff hk_c54
    hk_inf_init hk_inf_main hk_ext_um hk_l4_init hk_l4_main
    hsol ht3 ht2_x1 ht2_x2 hx4 hxt2 hM_t hM_tx hM_x hstab h54 m_sol tilde_m (n - 1) hS_ge1 hST
    hinit
    (fun r hr ↦ hsteps r (by
      have hrT : ((r + 2 : ℕ) : ℝ) * k ≤ (n : ℝ) * k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r + 2 ≤ n)) hk.le
      exact hrT.trans hnT))
    (fun p hp ↦ hap.1 p (by omega))
    (fun p hp2 hpS ↦ hap.2 p hp2 (by omega))
    (n - 1) hS_ge1 le_rfl
  dsimp only at hgron
  have hS1_eq : (n - 1) + 1 = n := by omega
  let te : ℕ → GridVec N := fun p ↦ um p - tilde_m p
  let G : ℕ → ℝ := fun p ↦ if p < 2 then 0 else gridGradNormSq N h (te p)
  have hE2_ge : gridNormSq N h (um n - m_sol n) ≤
      gridNormSq N h (um ((n - 1) + 1) - m_sol ((n - 1) + 1)) +
        gridNormSq N h ((2 : ℝ) • (um ((n - 1) + 1) - m_sol ((n - 1) + 1)) -
          (um (n - 1) - m_sol (n - 1))) := by
    rw [hS1_eq]
    exact le_add_of_nonneg_right (gridNormSq_nonneg N hh_nn _)
  have hG_nn : ∀ p, 0 ≤ G p := fun p ↦ by
    dsimp [G]; split_ifs <;> [exact le_rfl; exact gridGradNormSq_nonneg N hh_nn _]
  have hΦ_nn : 0 ≤ 4 * k * ((1 + δ) * (1 + (α - 3) / 12) *
      ((3 / 2 : ℝ) * G ((n - 1) + 1) + (1 / 2 : ℝ) * G (n - 1))) := by
    have h1 : 0 ≤ (1 + δ) * (1 + (α - 3) / 12) := by positivity
    have h2 : 0 ≤ (3 / 2 : ℝ) * G ((n - 1) + 1) + (1 / 2 : ℝ) * G (n - 1) := by
      exact add_nonneg (mul_nonneg (by norm_num) (hG_nn _)) (mul_nonneg (by norm_num) (hG_nn _))
    exact mul_nonneg (by positivity) (mul_nonneg h1 h2)
  have hsum_eq : ∑ r ∈ Finset.range (n - 1), G (r + 2) =
      ∑ p ∈ Finset.Icc 2 n, gridGradNormSq N h (um p - tilde_m p) := by
    rw [sum_Icc_two_eq_sum_range_add_two (fun p ↦ gridGradNormSq N h (um p - tilde_m p)) hn2]
    exact Finset.sum_congr rfl fun r _ ↦ by dsimp [G, te]
  have hsum_nn : 0 ≤ k * (α - 3) * ∑ r ∈ Finset.range (n - 1), G (r + 2) := by
    rw [hsum_eq]
    exact mul_nonneg (mul_nonneg hk.le hγ_pos.le)
      (Finset.sum_nonneg fun p _ ↦ gridGradNormSq_nonneg N hh_nn _)
  have hl2_sq : gridNormSq N h (um n - m_sol n) ≤ 2 * K_gron * (k ^ 2 + h ^ 2) ^ 2 := by
    change (1 / 2 : ℝ) * (gridNormSq N h (um ((n - 1) + 1) - m_sol ((n - 1) + 1)) +
        gridNormSq N h ((2 : ℝ) • (um ((n - 1) + 1) - m_sol ((n - 1) + 1)) -
          (um (n - 1) - m_sol (n - 1)))) +
      4 * k * ((1 + δ) * (1 + (α - 3) / 12) *
        ((3 / 2 : ℝ) * G ((n - 1) + 1) + (1 / 2 : ℝ) * G (n - 1))) +
      k * (α - 3) * ∑ r ∈ Finset.range (n - 1), G (r + 2) ≤
      K_gron * (k ^ 2 + h ^ 2) ^ 2 at hgron
    linarith [hE2_ge, hΦ_nn, hsum_nn]
  have hl2_bd : gridL2Norm N h (um n - m_sol n) ≤ Real.sqrt (2 * K_gron) * (k ^ 2 + h ^ 2) := by
    have hsq : gridL2Norm N h (um n - m_sol n) ^ 2 ≤
        (Real.sqrt (2 * K_gron) * (k ^ 2 + h ^ 2)) ^ 2 := by
      rw [gridL2Norm_sq N hh_nn, mul_pow, Real.sq_sqrt (by positivity)]
      exact hl2_sq
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hE_nn : 0 ≤ (1 / 2 : ℝ) * (gridNormSq N h (um ((n - 1) + 1) - m_sol ((n - 1) + 1)) +
      gridNormSq N h ((2 : ℝ) • (um ((n - 1) + 1) - m_sol ((n - 1) + 1)) -
        (um (n - 1) - m_sol (n - 1)))) :=
    mul_nonneg (by norm_num)
      (add_nonneg (gridNormSq_nonneg N hh_nn _) (gridNormSq_nonneg N hh_nn _))
  have hdiss_bd : k * (α - 3) * ∑ p ∈ Finset.Icc 2 n, gridGradNormSq N h (um p - tilde_m p) ≤
      K_gron * (k ^ 2 + h ^ 2) ^ 2 := by
    rw [← hsum_eq]
    change (1 / 2 : ℝ) * (gridNormSq N h (um ((n - 1) + 1) - m_sol ((n - 1) + 1)) +
        gridNormSq N h ((2 : ℝ) • (um ((n - 1) + 1) - m_sol ((n - 1) + 1)) -
          (um (n - 1) - m_sol (n - 1)))) +
      4 * k * ((1 + δ) * (1 + (α - 3) / 12) *
        ((3 / 2 : ℝ) * G ((n - 1) + 1) + (1 / 2 : ℝ) * G (n - 1))) +
      k * (α - 3) * ∑ r ∈ Finset.range (n - 1), G (r + 2) ≤
      K_gron * (k ^ 2 + h ^ 2) ^ 2 at hgron
    linarith [hE_nn, hΦ_nn]
  have hdiss_div : k * ∑ p ∈ Finset.Icc 2 n, gridGradNormSq N h (um p - tilde_m p) ≤
      (K_gron / (α - 3)) * (k ^ 2 + h ^ 2) ^ 2 := by
    rw [show k * ∑ p ∈ Finset.Icc 2 n, gridGradNormSq N h (um p - tilde_m p) =
        (k * (α - 3) * ∑ p ∈ Finset.Icc 2 n, gridGradNormSq N h (um p - tilde_m p)) / (α - 3) by
      field_simp [hγ_pos.ne']]
    exact (div_le_div_of_nonneg_right hdiss_bd hγ_pos.le).trans_eq (by ring)
  have hdiss_sqrt :
      Real.sqrt (k * ∑ p ∈ Finset.Icc 2 n, gridGradNormSq N h (um p - tilde_m p)) ≤
        Real.sqrt (K_gron / (α - 3)) * (k ^ 2 + h ^ 2) := by
    calc Real.sqrt (k * ∑ p ∈ Finset.Icc 2 n, gridGradNormSq N h (um p - tilde_m p))
        ≤ Real.sqrt ((K_gron / (α - 3)) * (k ^ 2 + h ^ 2) ^ 2) := Real.sqrt_le_sqrt hdiss_div
      _ = Real.sqrt (K_gron / (α - 3)) * Real.sqrt ((k ^ 2 + h ^ 2) ^ 2) :=
          Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (K_gron / (α - 3)) * (k ^ 2 + h ^ 2) := by
          rw [Real.sqrt_sq (by positivity)]
  exact ⟨hl2_bd, hdiss_sqrt⟩

/-- **Main Convergence Theorem (General First Intermediate Step)** `(convergence-0)`:
under the PDE regularity hypotheses, `α > 3`, `C₁ h ≤ k ≤ C₂ h`, initial error
`‖𝒫_h m(t_p) - m^p‖_2 + ‖∇_h(𝒫_h m(t_p) - m^p)‖_2 ≤ C_init (k^2 + h^2)` (`p = 0, 1`),
and `‖∇_h(𝒫_h m(t_1) - \tilde{m}^1)‖_2 ≤ C_init (k^2 + h^2)`, Algorithm 2.2 achieves second-order
convergence in `ℓ^∞(0, T; ℓ^2) ∩ ℓ^2(0, T; H_h^1)` for all `2 ≤ n ≤ ⌊T / k⌋`. -/
theorem convergence_alg22_general_init {T α C₁ C₂ C_init M : ℝ}
    (hT : 0 < T) (hα : 3 < α) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC_init : 0 ≤ C_init)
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
      |iteratedDerivWithin 4 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M) :
    ∃ k₀ > 0, ∃ C > 0,
      ∀ (N : ℕ), 0 < N → ∀ {k : ℝ}, 0 < k → k ≤ k₀ →
        C₁ * (1 / (N : ℝ)) ≤ k → k ≤ C₂ * (1 / (N : ℝ)) →
        ∀ (m_sol tilde_m : ℕ → GridVec N),
          (∀ p : ℕ, p < 2 →
            gridL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - m_sol p) +
              gridGradL2Norm N (1 / (N : ℝ))
                (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - m_sol p) ≤
              C_init * (k ^ 2 + (1 / (N : ℝ)) ^ 2)) →
          gridGradL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((1 : ℝ) * k)) - tilde_m 1) ≤
            C_init * (k ^ 2 + (1 / (N : ℝ)) ^ 2) →
          (∀ r : ℕ, ((r + 2 : ℕ) : ℝ) * k ≤ T →
            IsAlg22Step N (1 / (N : ℝ)) k α (m_sol r) (m_sol (r + 1))
              (m_sol (r + 2)) (tilde_m (r + 2))) →
          ∀ n : ℕ, 2 ≤ n → (n : ℝ) * k ≤ T →
            let h : ℝ := 1 / (N : ℝ)
            let um : ℕ → GridVec N := fun q ↦ interpVec h (m ((q : ℝ) * k))
            gridL2Norm N h (um n - m_sol n) +
              Real.sqrt (k * ∑ p ∈ Finset.Icc 1 n, gridGradNormSq N h (um p - tilde_m p)) ≤
              C * (k ^ 2 + h ^ 2) := by
  obtain ⟨k₀, hk₀, _, _, K_gron, hK_nn, _, hcore⟩ :=
    convergence_alg22_core hT hα hC₁ hC₂ hC_init hsol ht3 ht2_x1 ht2_x2 hx4 hxt2 hM_t hM_tx hM_x
  let C : ℝ := Real.sqrt (2 * K_gron) + Real.sqrt (T * C_init ^ 2 + K_gron / (α - 3)) + 1
  have hγ_pos : 0 < α - 3 := sub_pos.mpr hα
  have hC_pos : 0 < C := by positivity
  refine ⟨k₀, hk₀, C, hC_pos, ?_⟩
  intro N hN k hk hk_k₀ hk_C₁ hk_C₂ m_sol tilde_m hinit ht1_bd hsteps n hn2 hnT h um
  have hh_nn : 0 ≤ h := by positivity
  obtain ⟨hl2, hdiss2⟩ := hcore N hN hk hk_k₀ hk_C₁ hk_C₂ m_sol tilde_m hinit hsteps n hn2 hnT
  have hkT : k ≤ T := by
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    calc k = 1 * k := (one_mul k).symm
      _ ≤ (n : ℝ) * k := mul_le_mul_of_nonneg_right h1n hk.le
      _ ≤ T := hnT
  have h1_sq : k * gridGradNormSq N h (um 1 - tilde_m 1) ≤
      T * C_init ^ 2 * (k ^ 2 + h ^ 2) ^ 2 := by
    have hsq1 : gridGradNormSq N h (um 1 - tilde_m 1) ≤ C_init ^ 2 * (k ^ 2 + h ^ 2) ^ 2 := by
      rw [← gridGradL2Norm_sq N hh_nn]
      have h1 : gridGradL2Norm N h (um 1 - tilde_m 1) ≤ C_init * (k ^ 2 + h ^ 2) := by
        simpa only [h, um, Nat.cast_one] using ht1_bd
      exact (pow_le_pow_left₀ (gridGradL2Norm_nonneg _ _ _) h1 2).trans_eq (by ring)
    calc k * gridGradNormSq N h (um 1 - tilde_m 1)
        ≤ k * (C_init ^ 2 * (k ^ 2 + h ^ 2) ^ 2) := mul_le_mul_of_nonneg_left hsq1 hk.le
      _ ≤ T * (C_init ^ 2 * (k ^ 2 + h ^ 2) ^ 2) := mul_le_mul_of_nonneg_right hkT (by positivity)
      _ = T * C_init ^ 2 * (k ^ 2 + h ^ 2) ^ 2 := by ring
  have h2_sq : k * ∑ p ∈ Finset.Icc 2 n, gridGradNormSq N h (um p - tilde_m p) ≤
      (K_gron / (α - 3)) * (k ^ 2 + h ^ 2) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiss2 2
    rw [Real.sq_sqrt (mul_nonneg hk.le
      (Finset.sum_nonneg fun p _ ↦ gridGradNormSq_nonneg N hh_nn _)),
      mul_pow, Real.sq_sqrt (by positivity)] at hsq
    exact hsq
  have h1n_sq : k * ∑ p ∈ Finset.Icc 1 n, gridGradNormSq N h (um p - tilde_m p) ≤
      (T * C_init ^ 2 + K_gron / (α - 3)) * (k ^ 2 + h ^ 2) ^ 2 := by
    rw [sum_Icc_one_eq_add_Icc_two (fun p ↦ gridGradNormSq N h (um p - tilde_m p)) hn2, mul_add]
    linarith only [h1_sq, h2_sq]
  have h1n_sqrt :
      Real.sqrt (k * ∑ p ∈ Finset.Icc 1 n, gridGradNormSq N h (um p - tilde_m p)) ≤
        Real.sqrt (T * C_init ^ 2 + K_gron / (α - 3)) * (k ^ 2 + h ^ 2) := by
    calc Real.sqrt (k * ∑ p ∈ Finset.Icc 1 n, gridGradNormSq N h (um p - tilde_m p))
        ≤ Real.sqrt ((T * C_init ^ 2 + K_gron / (α - 3)) * (k ^ 2 + h ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt h1n_sq
      _ = Real.sqrt (T * C_init ^ 2 + K_gron / (α - 3)) * Real.sqrt ((k ^ 2 + h ^ 2) ^ 2) :=
          Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (T * C_init ^ 2 + K_gron / (α - 3)) * (k ^ 2 + h ^ 2) := by
          rw [Real.sqrt_sq (by positivity)]
  have hkh_nn : 0 ≤ k ^ 2 + h ^ 2 := by positivity
  dsimp only [C]
  linarith only [hl2, h1n_sqrt, hkh_nn]

/-- **Convergence Theorem from `p = 2`**: establishes the convergence estimate of
`convergence_alg22_general_init` with the dissipation sum starting at `p = 2`, requiring no
initialization condition on `\tilde{m}^1`. -/
theorem convergence_alg22_from_two {T α C₁ C₂ C_init M : ℝ}
    (hT : 0 < T) (hα : 3 < α) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC_init : 0 ≤ C_init)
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
      |iteratedDerivWithin 4 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M) :
    ∃ k₀ > 0, ∃ C > 0,
      ∀ (N : ℕ), 0 < N → ∀ {k : ℝ}, 0 < k → k ≤ k₀ →
        C₁ * (1 / (N : ℝ)) ≤ k → k ≤ C₂ * (1 / (N : ℝ)) →
        ∀ (m_sol tilde_m : ℕ → GridVec N),
          (∀ p : ℕ, p < 2 →
            gridL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - m_sol p) +
              gridGradL2Norm N (1 / (N : ℝ))
                (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - m_sol p) ≤
              C_init * (k ^ 2 + (1 / (N : ℝ)) ^ 2)) →
          (∀ r : ℕ, ((r + 2 : ℕ) : ℝ) * k ≤ T →
            IsAlg22Step N (1 / (N : ℝ)) k α (m_sol r) (m_sol (r + 1))
              (m_sol (r + 2)) (tilde_m (r + 2))) →
          ∀ n : ℕ, 2 ≤ n → (n : ℝ) * k ≤ T →
            let h : ℝ := 1 / (N : ℝ)
            let um : ℕ → GridVec N := fun q ↦ interpVec h (m ((q : ℝ) * k))
            gridL2Norm N h (um n - m_sol n) +
              Real.sqrt (k * ∑ p ∈ Finset.Icc 2 n, gridGradNormSq N h (um p - tilde_m p)) ≤
              C * (k ^ 2 + h ^ 2) := by
  obtain ⟨k₀, hk₀, C, hC, _, _, hC_eq, hcore⟩ :=
    convergence_alg22_core hT hα hC₁ hC₂ hC_init hsol ht3 ht2_x1 ht2_x2 hx4 hxt2 hM_t hM_tx hM_x
  refine ⟨k₀, hk₀, C, hC, fun N hN k hk hk_k₀ hk_C₁ hk_C₂ m_sol tilde_m hinit hsteps n hn2 hnT ↦ by
    obtain ⟨hl2, hdiss2⟩ := hcore N hN hk hk_k₀ hk_C₁ hk_C₂ m_sol tilde_m hinit hsteps n hn2 hnT
    have hkh_nn : 0 ≤ k ^ 2 + (1 / (N : ℝ)) ^ 2 := by positivity
    rw [hC_eq]
    linarith only [hl2, hdiss2, hkh_nn]⟩

/-- **Theorem 2.1 (`\label{cccthm2}`, `\label{convergence-0}`)**: second-order convergence of
Algorithm 2.2 `(scheme-1-1)–(scheme-1-2)` for the Landau–Lifshitz equation `(c1)` on `[0, 1]^3`
when `α > 3`, `C₁ h ≤ k ≤ C₂ h`, and `\tilde{m}^1 = m^1`. -/
theorem convergence_alg22 {T α C₁ C₂ C_init M : ℝ}
    (hT : 0 < T) (hα : 3 < α) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC_init : 0 ≤ C_init)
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
      |iteratedDerivWithin 4 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M) :
    ∃ k₀ > 0, ∃ C > 0,
      ∀ (N : ℕ), 0 < N → ∀ {k : ℝ}, 0 < k → k ≤ k₀ →
        C₁ * (1 / (N : ℝ)) ≤ k → k ≤ C₂ * (1 / (N : ℝ)) →
        ∀ (m_sol tilde_m : ℕ → GridVec N),
          (∀ p : ℕ, p < 2 →
            gridL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - m_sol p) +
              gridGradL2Norm N (1 / (N : ℝ))
                (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - m_sol p) ≤
              C_init * (k ^ 2 + (1 / (N : ℝ)) ^ 2)) →
          tilde_m 1 = m_sol 1 →
          (∀ r : ℕ, ((r + 2 : ℕ) : ℝ) * k ≤ T →
            IsAlg22Step N (1 / (N : ℝ)) k α (m_sol r) (m_sol (r + 1))
              (m_sol (r + 2)) (tilde_m (r + 2))) →
          ∀ n : ℕ, 2 ≤ n → (n : ℝ) * k ≤ T →
            let h : ℝ := 1 / (N : ℝ)
            let um : ℕ → GridVec N := fun q ↦ interpVec h (m ((q : ℝ) * k))
            gridL2Norm N h (um n - m_sol n) +
              Real.sqrt (k * ∑ p ∈ Finset.Icc 1 n, gridGradNormSq N h (um p - tilde_m p)) ≤
              C * (k ^ 2 + h ^ 2) := by
  obtain ⟨k₀, hk₀, C, hC, hgen⟩ :=
    convergence_alg22_general_init hT hα hC₁ hC₂ hC_init hsol ht3 ht2_x1 ht2_x2 hx4 hxt2
      hM_t hM_tx hM_x
  refine ⟨k₀, hk₀, C, hC, ?_⟩
  intro N hN k hk hk_k₀ hk_C₁ hk_C₂ m_sol tilde_m hinit ht1 hsteps n hn2 hnT
  have ht1_bd : gridGradL2Norm N (1 / (N : ℝ))
      (interpVec (1 / (N : ℝ)) (m ((1 : ℝ) * k)) - tilde_m 1) ≤
      C_init * (k ^ 2 + (1 / (N : ℝ)) ^ 2) := by
    rw [ht1]
    have h1 := hinit 1 (by omega)
    have hle := (le_add_of_nonneg_left (gridL2Norm_nonneg _ _ _)).trans h1
    simpa only [Nat.cast_one] using hle
  exact hgen N hN hk hk_k₀ hk_C₁ hk_C₂ m_sol tilde_m hinit ht1_bd hsteps n hn2 hnT

end MainConvergence

/-! ### 3. Joint Non-Vacuity Witness -/

section NonVacuity

private lemma vecSqNorm_triple' (x y z : ℝ) :
    vecSqNorm ![x, y, z] = x ^ 2 + y ^ 2 + z ^ 2 := by rw [vecSqNorm_eq_sum]; rfl

private lemma const_spatialDeriv_zero (v : Fin 3 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) (j : Fin 3) :
    spatialDeriv (fun _ _ ↦ v) t x j = 0 := by
  ext a; rw [spatialDeriv_apply, Pi.zero_apply]
  exact congrFun (derivWithin_const (Set.Icc 0 1) (v a)) (x j)

private lemma const_iteratedDerivWithin_succ_zero (m : ℕ) (c : ℝ) (s : Set ℝ) (x : ℝ) :
    iteratedDerivWithin (m + 1) (fun _ ↦ c) s x = 0 := by
  induction m generalizing x with
  | zero =>
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_zero]
    exact congrFun (derivWithin_const s c) x
  | succ m ih =>
    rw [iteratedDerivWithin_succ,
      show iteratedDerivWithin (m + 1) (fun _ ↦ c) s = fun _ ↦ 0 from funext ih]
    exact congrFun (derivWithin_const s (0 : ℝ)) x

private lemma const_iteratedDerivWithin_zero {n : ℕ} (hn : 0 < n) (c : ℝ) (s : Set ℝ) (x : ℝ) :
    iteratedDerivWithin n (fun _ ↦ c) s x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact const_iteratedDerivWithin_succ_zero m c s x

private lemma const_spatialSecondDeriv_zero (v : Fin 3 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) (j a : Fin 3) :
    spatialSecondDeriv (fun _ _ ↦ v) t x j a = 0 := by
  rw [spatialSecondDeriv_apply]
  exact const_iteratedDerivWithin_zero (by norm_num) (v a) (Set.Icc 0 1) (x j)

private lemma const_vecLaplacian_zero (N : ℕ) (h : ℝ) (v : Fin 3 → ℝ) :
    vecLaplacian N h (fun _ ↦ v) = 0 := by
  ext p a
  rw [vecLaplacian_apply, Pi.zero_apply]
  have hcomp : vecComp (fun _ ↦ v : GridVec N) a =
      Function.const (Fin N × Fin N × Fin N) (v a) := by
    ext q; rw [vecComp_apply]; rfl
  rw [hcomp, Matrix.neumannLaplacian3D_mulVec_const_eq_zero]; simp

private lemma const_avgGradSq_zero (N : ℕ) (h : ℝ) (v : Fin 3 → ℝ) (p : Fin N × Fin N × Fin N) :
    avgGradSq N h (fun _ ↦ v) p = 0 := by
  have hx : vecFwdDiffX N h (fun _ ↦ v) = 0 := by
    ext q a; rw [vecFwdDiffX_apply, Pi.zero_apply]; split_ifs <;> simp
  have hy : vecFwdDiffY N h (fun _ ↦ v) = 0 := by
    ext q a; rw [vecFwdDiffY_apply, Pi.zero_apply]; split_ifs <;> simp
  have hz : vecFwdDiffZ N h (fun _ ↦ v) = 0 := by
    ext q a; rw [vecFwdDiffZ_apply, Pi.zero_apply]; split_ifs <;> simp
  have hax : avgGradX N h (fun _ ↦ v) = 0 := by
    ext q a; rw [avgGradX_apply, diffBwdAvgX_apply, hx]; split_ifs <;> simp
  have hay : avgGradY N h (fun _ ↦ v) = 0 := by
    ext q a; rw [avgGradY_apply, diffBwdAvgY_apply, hy]; split_ifs <;> simp
  have haz : avgGradZ N h (fun _ ↦ v) = 0 := by
    ext q a; rw [avgGradZ_apply, diffBwdAvgZ_apply, hz]; split_ifs <;> simp
  rw [avgGradSq_apply, vecGradSq_apply, hax, hay, haz]; simp

private noncomputable def stepPairConst (c₀ c₁ : Fin 3 → ℝ) : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)
  | 0 => (c₀, c₀)
  | 1 => (c₁, c₁)
  | n + 2 =>
    let pPrev := (stepPairConst c₀ c₁ n).1
    let pCurr := (stepPairConst c₀ c₁ (n + 1)).1
    let tNext := (4 / 3 : ℝ) • pCurr - (1 / 3 : ℝ) • pPrev
    let mNext := (1 / vecNorm tNext) • tNext
    (mNext, tNext)

/-- Joint non-vacuity witness for `convergence_alg22`: with `T = 1`, `α = 4`, `C₁ = 1`, `C₂ = 1`,
`C_init = 1`, `M = 1`, and `m₀ = ![1, 0, 0]`, `m(t, x) = ![1, 0, 0]`, for every `k₀ > 0` produced
by `convergence_alg22` there exist `N ≥ 2`, `0 < k = 1 / N ≤ k₀`, an Algorithm 2.2 trajectory
`(m_sol, tilde_m)` with `\tilde{m}^1 = m^1`, and `n = 2 ≤ ⌊T / k⌋` satisfying every PDE,
regularity, initial, and scheme hypothesis together with `0 < ‖𝒫_h m(t₂) - m²‖_2`. -/
theorem convergence_alg22_nonvacuity_witness :
    let T : ℝ := 1
    let α : ℝ := 4
    let C₁ : ℝ := 1
    let C₂ : ℝ := 1
    let C_init : ℝ := 1
    let M : ℝ := 1
    let m₀ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun _ ↦ ![1, 0, 0]
    let m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ := fun _ _ ↦ ![1, 0, 0]
    IsLLSolution α T m₀ m ∧
    (∀ x ∈ cubeDomain, ∀ a : Fin 3, ContDiffOn ℝ 3 (fun τ ↦ m τ x a) (Set.Icc 0 T)) ∧
    (∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      ContDiffOn ℝ 2 (fun τ ↦ spatialDeriv m τ x j a) (Set.Icc 0 T)) ∧
    (∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      ContDiffOn ℝ 2 (fun τ ↦ spatialSecondDeriv m τ x j a) (Set.Icc 0 T)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ a : Fin 3, ContDiffOn ℝ 4 (fun x ↦ m t x a) cubeDomain) ∧
    (∀ a : Fin 3,
      ContDiffOn ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) ↦ m q.1 q.2 a) (Set.Icc 0 T ×ˢ cubeDomain)) ∧
    (∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ m s x a) (Set.Icc 0 T) τ| ≤ M ∧
      |iteratedDerivWithin 3 (fun s ↦ m s x a) (Set.Icc 0 T) τ| ≤ M) ∧
    (∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ spatialDeriv m s x j a) (Set.Icc 0 T) τ| ≤ M ∧
      |iteratedDerivWithin 2 (fun s ↦ spatialSecondDeriv m s x j a) (Set.Icc 0 T) τ| ≤ M) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |spatialDeriv m t x j a| ≤ M ∧
      |spatialSecondDeriv m t x j a| ≤ M ∧
      |iteratedDerivWithin 3 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M ∧
      |iteratedDerivWithin 4 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M) ∧
    ∀ {k₀ : ℝ}, 0 < k₀ →
      ∃ (N : ℕ) (k : ℝ) (m_sol tilde_m : ℕ → GridVec N) (n : ℕ),
        2 ≤ N ∧ 0 < k ∧ k ≤ k₀ ∧ C₁ * (1 / (N : ℝ)) ≤ k ∧ k ≤ C₂ * (1 / (N : ℝ)) ∧
        2 ≤ n ∧ (n : ℝ) * k ≤ T ∧
        (∀ p : ℕ, p < 2 →
          gridL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - m_sol p) +
            gridGradL2Norm N (1 / (N : ℝ))
              (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - m_sol p) ≤
            C_init * (k ^ 2 + (1 / (N : ℝ)) ^ 2)) ∧
        tilde_m 1 = m_sol 1 ∧
        (∀ r : ℕ, ((r + 2 : ℕ) : ℝ) * k ≤ T →
          IsAlg22Step N (1 / (N : ℝ)) k α (m_sol r) (m_sol (r + 1))
            (m_sol (r + 2)) (tilde_m (r + 2))) ∧
        0 < gridL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((n : ℝ) * k)) - m_sol n) := by
  intro T α C₁ C₂ C_init M m₀ m
  have hsd_eq : ∀ t x j a, spatialDeriv m t x j a = 0 := fun t x j a ↦ by
    have h := congrFun (const_spatialDeriv_zero ![1, 0, 0] t x j) a; exact h
  have hsd2_eq : ∀ t x j a, spatialSecondDeriv m t x j a = 0 := fun t x j a ↦
    const_spatialSecondDeriv_zero ![1, 0, 0] t x j a
  have hsol : IsLLSolution α T m₀ m := by
    rw [isLLSolution_def]
    refine ⟨fun t _ x _ ↦ ?_, fun t _ x _ ↦ ?_, fun t _ x _ j _ ↦ ?_, fun x _ ↦ rfl⟩
    · ext a
      have hlap : continuousLaplacian m t x = 0 := by
        ext b; rw [continuousLaplacian_apply, Pi.zero_apply]
        simp only [hsd2_eq, Finset.sum_const_zero]
      have hgr : continuousGradSq m t x = 0 := by
        rw [continuousGradSq_apply]
        have hsd_v : ∀ j, spatialDeriv m t x j = 0 := fun j ↦ funext (hsd_eq t x j)
        simp only [hsd_v, vecSqNorm_zero, Finset.sum_const_zero]
      have htd : timeDeriv T m t x a = 0 := by
        rw [timeDeriv_apply]
        exact congrFun (derivWithin_const (Set.Icc 0 T) (![1, 0, 0] a)) t
      rw [htd, hlap, hgr]; fin_cases a <;> simp [crossProduct]
    · rw [vecNorm_apply, vecSqNorm_triple']; norm_num
    · exact const_spatialDeriv_zero ![1, 0, 0] t x j
  refine ⟨hsol,
    fun _ _ _ ↦ contDiffOn_const,
    fun x _ j a ↦ by simp only [hsd_eq]; exact contDiffOn_const,
    fun x _ j a ↦ by simp only [hsd2_eq]; exact contDiffOn_const,
    fun _ _ _ ↦ contDiffOn_const,
    fun _ ↦ contDiffOn_const,
    fun τ _ x _ a ↦ ⟨by rw [const_iteratedDerivWithin_zero (by norm_num)]; norm_num,
      by rw [const_iteratedDerivWithin_zero (by norm_num)]; norm_num⟩,
    fun τ _ x _ j a ↦ ⟨by
        simp only [hsd_eq]; rw [const_iteratedDerivWithin_zero (by norm_num)]; norm_num,
      by
        simp only [hsd2_eq]; rw [const_iteratedDerivWithin_zero (by norm_num)]; norm_num⟩,
    fun t _ x _ j a ↦ ⟨by rw [hsd_eq]; norm_num, by rw [hsd2_eq]; norm_num,
      by rw [const_iteratedDerivWithin_zero (by norm_num)]; norm_num,
      by rw [const_iteratedDerivWithin_zero (by norm_num)]; norm_num⟩, ?_⟩
  intro k₀ hk₀
  let N : ℕ := max 2 (Nat.ceil (2 / k₀) + 1)
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) hN2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let h : ℝ := 1 / (N : ℝ)
  have hh_pos : 0 < h := div_pos zero_lt_one hN_pos
  have hk_k₀ : h ≤ k₀ := by
    have hgt : 2 / k₀ < (N : ℝ) := by
      have h1 : (Nat.ceil (2 / k₀) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast le_max_right 2 _
      linarith [Nat.le_ceil (2 / k₀)]
    have h2 : 2 / (N : ℝ) < k₀ := (div_lt_comm₀ hk₀ hN_pos).mp hgt
    have h12 : h ≤ 2 / (N : ℝ) := by dsimp [h]; rw [div_le_div_iff_of_pos_right hN_pos]; norm_num
    linarith
  have hk_half : h ≤ 1 / 2 := by
    have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    dsimp [h]; exact one_div_le_one_div_of_le (by norm_num) hN_real
  let ε : ℝ := (1 / 2 : ℝ) * h ^ 2
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 8 := by dsimp [ε]; nlinarith
  let c₀ : Fin 3 → ℝ := ![1, 0, 0]
  let c₁ : Fin 3 → ℝ := ![(1 - ε ^ 2) / (1 + ε ^ 2), 2 * ε / (1 + ε ^ 2), 0]
  let m_sol : ℕ → GridVec N := fun q _ ↦ (stepPairConst c₀ c₁ q).1
  let tilde_m : ℕ → GridVec N := fun q _ ↦ (stepPairConst c₀ c₁ q).2
  have hinit : ∀ p : ℕ, p < 2 →
      gridL2Norm N h (interpVec h (m ((p : ℝ) * h)) - m_sol p) +
        gridGradL2Norm N h (interpVec h (m ((p : ℝ) * h)) - m_sol p) ≤
        C_init * (h ^ 2 + h ^ 2) := by
    intro p hp
    have he_const : ∀ v : Fin 3 → ℝ,
        gridGradL2Norm N h (interpVec h (m ((p : ℝ) * h)) - fun _ ↦ v) = 0 := fun v ↦ by
      rw [gridGradL2Norm_apply, gridGradNormSq_eq_sum_diff]
      have hx : vecFwdDiffX N h (interpVec h (m ((p : ℝ) * h)) - fun _ ↦ v) = 0 := by
        ext q a; rw [vecFwdDiffX_apply, Pi.zero_apply]; split_ifs <;> simp [m]
      have hy : vecFwdDiffY N h (interpVec h (m ((p : ℝ) * h)) - fun _ ↦ v) = 0 := by
        ext q a; rw [vecFwdDiffY_apply, Pi.zero_apply]; split_ifs <;> simp [m]
      have hz : vecFwdDiffZ N h (interpVec h (m ((p : ℝ) * h)) - fun _ ↦ v) = 0 := by
        ext q a; rw [vecFwdDiffZ_apply, Pi.zero_apply]; split_ifs <;> simp [m]
      rw [hx, hy, hz, gridNormSq_zero]; norm_num
    interval_cases p
    · have hm0 : interpVec h (m ((0 : ℕ) * h)) - m_sol 0 = 0 := by
        ext q a; simp [m, m_sol, stepPairConst, c₀]
      rw [he_const, hm0, gridL2Norm_apply, gridNormSq_zero, Real.sqrt_zero, zero_add]
      positivity
    · rw [he_const, add_zero]
      have hd_const : interpVec h (m ((1 : ℕ) * h)) - m_sol 1 = fun _ ↦ c₀ - c₁ := by
        ext q a; simp [interpVec_apply, m, m_sol, stepPairConst, c₀]
      have hsq : vecSqNorm (c₀ - c₁) ≤ (h ^ 2) ^ 2 := by
        have hden : 0 < 1 + ε ^ 2 := by positivity
        rw [vecSqNorm_eq_sum]
        have hsum : (c₀ - c₁) 0 ^ 2 + (c₀ - c₁) 1 ^ 2 + (c₀ - c₁) 2 ^ 2 =
            4 * ε ^ 2 / (1 + ε ^ 2) := by
          dsimp [c₀, c₁]
          field_simp [hden.ne']
          ring
        change (c₀ - c₁) 0 ^ 2 + (c₀ - c₁) 1 ^ 2 + (c₀ - c₁) 2 ^ 2 ≤ (h ^ 2) ^ 2
        rw [hsum, div_le_iff₀ hden]
        have h4 : 4 * ε ^ 2 = (h ^ 2) ^ 2 := by dsimp [ε]; ring
        nlinarith [sq_nonneg ε, sq_nonneg (h ^ 2)]
      have hl2 : gridL2Norm N h (fun _ ↦ c₀ - c₁) ≤ h ^ 2 := by
        rw [gridL2Norm_apply, Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [gridNormSq_apply]
        calc h ^ 3 * ∑ _q : Fin N × Fin N × Fin N, vecSqNorm (c₀ - c₁)
            ≤ h ^ 3 * ∑ _q : Fin N × Fin N × Fin N, (h ^ 2) ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hsq) (by positivity)
          _ = (h ^ 2) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
                Fintype.card_fin, nsmul_eq_mul]
              dsimp [h]; push_cast; field_simp [hN_pos.ne']
      rw [hd_const]
      dsimp [C_init]
      linarith [sq_nonneg h]
  have hsteps : ∀ r : ℕ, ((r + 2 : ℕ) : ℝ) * h ≤ T →
      IsAlg22Step N h h α (m_sol r) (m_sol (r + 1)) (m_sol (r + 2)) (tilde_m (r + 2)) := by
    intro r _
    rw [isAlg22Step_def]
    constructor
    · intro p
      let pPrev := (stepPairConst c₀ c₁ r).1
      let pCurr := (stepPairConst c₀ c₁ (r + 1)).1
      have h1 : m_sol r = fun _ ↦ pPrev := rfl
      have h2 : m_sol (r + 1) = fun _ ↦ pCurr := rfl
      have h3 : tilde_m (r + 2) = fun _ ↦ (4 / 3 : ℝ) • pCurr - (1 / 3 : ℝ) • pPrev := rfl
      have hext : extrapVec (m_sol r) (m_sol (r + 1)) = fun _ ↦ (2 : ℝ) • pCurr - pPrev := by
        ext q a; simp [extrapVec_apply, m_sol, pPrev, pCurr]
      have hzero : ∀ v : Fin 3 → ℝ, v ⨯₃ (0 : GridVec N) p = 0 := fun v ↦ by
        simp only [Pi.zero_apply, map_zero]
      rw [h1, h2, h3, hext, const_vecLaplacian_zero, const_vecLaplacian_zero,
        const_avgGradSq_zero, hzero]
      ext a
      simp only [Pi.zero_apply, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      field_simp [hh_pos.ne']
      ring
    · ext p a
      simp only [m_sol, tilde_m, projUnitSphere_apply, stepPairConst, Pi.smul_apply, smul_eq_mul]
  have hnT : ((2 : ℕ) : ℝ) * h ≤ T := by
    dsimp [T, h]; rw [mul_one_div, div_le_one hN_pos]; exact_mod_cast hN2
  have hl2_pos : 0 < gridL2Norm N h (interpVec h (m ((2 : ℕ) * h)) - m_sol 2) := by
    let t2 : Fin 3 → ℝ := (4 / 3 : ℝ) • c₁ - (1 / 3 : ℝ) • c₀
    have ht2_eq : (stepPairConst c₀ c₁ 2).2 = t2 := rfl
    have ht2_norm : 0 < vecNorm t2 := by
      rw [vecNorm_apply, Real.sqrt_pos, vecSqNorm_eq_sum]
      have ht2_1 : 0 < t2 1 := by
        have hden : 0 < 1 + ε ^ 2 := by positivity
        change 0 < (4 / 3 : ℝ) * (2 * ε / (1 + ε ^ 2)) - (1 / 3 : ℝ) * 0
        rw [mul_zero, sub_zero]; positivity
      nlinarith [sq_nonneg (t2 0), sq_nonneg (t2 2)]
    have hm2_1 : m_sol 2 (⟨0, hN⟩, ⟨0, hN⟩, ⟨0, hN⟩) 1 ≠ 0 := by
      change ((1 / vecNorm t2) • t2) 1 ≠ 0
      have ht2_1 : 0 < t2 1 := by
        have hden : 0 < 1 + ε ^ 2 := by positivity
        change 0 < (4 / 3 : ℝ) * (2 * ε / (1 + ε ^ 2)) - (1 / 3 : ℝ) * 0
        rw [mul_zero, sub_zero]; positivity
      exact ne_of_gt (mul_pos (one_div_pos.mpr ht2_norm) ht2_1)
    rw [gridL2Norm_apply, Real.sqrt_pos, gridNormSq_apply]
    refine mul_pos (pow_pos hh_pos 3) (lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun q _ ↦ vecSqNorm_nonneg _) (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩, ⟨0, hN⟩))))
    rw [vecSqNorm_eq_sum]
    let d2 : GridVec N := interpVec h (m ((2 : ℕ) * h)) - m_sol 2
    have hc1 : d2 (⟨0, hN⟩, ⟨0, hN⟩, ⟨0, hN⟩) 1 ≠ 0 := by
      simp only [d2, Pi.sub_apply, interpVec_apply, m, Matrix.cons_val_one, Matrix.cons_val_zero,
        zero_sub, neg_ne_zero]
      exact hm2_1
    have hsq1 := sq_pos_iff.mpr hc1
    change 0 < d2 (⟨0, hN⟩, ⟨0, hN⟩, ⟨0, hN⟩) 0 ^ 2 + d2 (⟨0, hN⟩, ⟨0, hN⟩, ⟨0, hN⟩) 1 ^ 2 +
      d2 (⟨0, hN⟩, ⟨0, hN⟩, ⟨0, hN⟩) 2 ^ 2
    nlinarith [sq_nonneg (d2 (⟨0, hN⟩, ⟨0, hN⟩, ⟨0, hN⟩) 0),
      sq_nonneg (d2 (⟨0, hN⟩, ⟨0, hN⟩, ⟨0, hN⟩) 2)]
  exact ⟨N, h, m_sol, tilde_m, 2, hN2, hh_pos, hk_k₀, by simp [C₁, h], by simp [C₂, h],
    le_rfl, hnT, hinit, rfl, hsteps, hl2_pos⟩

end NonVacuity

end Papers.arxiv_2111_07537
