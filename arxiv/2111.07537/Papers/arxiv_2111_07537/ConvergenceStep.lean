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

public import Papers.arxiv_2111_07537.ConvergenceInductive

/-!
# Landau–Lifshitz BDF2 Scheme: Grönwall Assembly and Inductive A-Priori Recovery

Combines `exact_traj_hat_bounds`, `apriori_bounds_up_to`, `projection_step_refine`,
`gronwall_bound_of_steps`, and `energy_step_bound` to establish:

1. `gronwall_bound_of_apriori`: full discrete Grönwall bound `(convergence-6-1)` up to `S` under
   Algorithm 2.2 and `(bound-2)` up to `S + 1`.
2. `inductive_apriori_step`: recovers the a-priori estimates `(bound-2)` at time level `Q + 1`
   from `(bound-2)` up to `Q` (`1 ≤ Q`, `((Q + 1 : ℕ) : ℝ) * k ≤ T`) for all `α > 3`.

## Source correspondence

* `manuscript_arXiv.tex` (`\label{sec: convergence}`):
  * `\label{convergence-6-1}`: `gronwall_bound_of_apriori`
  * `\label{convergence-3}`–`\label{convergence-3-3}`, `\label{convergence-4-1}`:
    `inductive_apriori_step`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2111_07537

/-! ### 1. Constants and Helper Packaging -/

section StepConstantsAndHelpers

/-- Truncation error constant `C_τ` from `truncation_error_le` (`(consistency-2)`). -/
noncomputable def truncConst (α M : ℝ) : ℝ :=
  15 * M + α * M + (72 + 324 * α) * M ^ 2 + 18 * α * M ^ 3

theorem truncConst_def (α M : ℝ) :
    truncConst α M = 15 * M + α * M + (72 + 324 * α) * M ^ 2 + 18 * α * M ^ 3 := by rfl

theorem truncConst_nonneg {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M) : 0 ≤ truncConst α M := by
  rw [truncConst_def]; positivity

/-- Uniform coefficient `B_step` multiplying `k^3` on the right-hand side of the single-step
energy estimate at time level `Q + 1`. -/
noncomputable def stepRhsBound (α T C₁ C_init M Cδ : ℝ) : ℝ :=
  let δ := largeDampingDelta α
  let γ₀ := α - 3
  let C_τ := truncConst α M
  let C_rhs := energyStepConst α δ Cδ (9 * M) (36 * M) (9 * M + 1) (9 * M)
  let K_gron := gronwallCoeffSq α T C_rhs C_init C_τ
  let r₁ := (1 + 1 / C₁ ^ 2) ^ 2
  ((1 / 2 : ℝ) * K_gron + (3 / 2 : ℝ) * (1 + γ₀ / 12) * C_init ^ 2 + (1 / 2 : ℝ) * C_τ ^ 2) * r₁ +
    C_rhs * (10 + 2 * C_init ^ 2 * r₁)

theorem stepRhsBound_def (α T C₁ C_init M Cδ : ℝ) :
    stepRhsBound α T C₁ C_init M Cδ =
      let δ := largeDampingDelta α
      let γ₀ := α - 3
      let C_τ := truncConst α M
      let C_rhs := energyStepConst α δ Cδ (9 * M) (36 * M) (9 * M + 1) (9 * M)
      let K_gron := gronwallCoeffSq α T C_rhs C_init C_τ
      let r₁ := (1 + 1 / C₁ ^ 2) ^ 2
      ((1 / 2 : ℝ) * K_gron + (3 / 2 : ℝ) * (1 + γ₀ / 12) * C_init ^ 2 +
          (1 / 2 : ℝ) * C_τ ^ 2) * r₁ +
        C_rhs * (10 + 2 * C_init ^ 2 * r₁) := by
  rfl

theorem stepRhsBound_nonneg {α T C₁ C_init M Cδ : ℝ} (hα : 3 < α) (hT : 0 < T)
    (hCδ : 0 ≤ Cδ) :
    0 ≤ stepRhsBound α T C₁ C_init M Cδ := by
  rw [stepRhsBound_def]; dsimp only
  have hδ := (large_damping_coeff_ineq hα).2.1
  have hγ : 0 < α - 3 := sub_pos.mpr hα
  have hCrhs := energyStepConst_nonneg hα hδ hCδ (B₁ := 9 * M) (B₂ := 36 * M)
    (B₄ := 9 * M + 1) (B₄_um := 9 * M)
  have hKg := gronwallCoeffSq_nonneg hα hT (C_rhs :=
    energyStepConst α (largeDampingDelta α) Cδ (9 * M) (36 * M) (9 * M + 1) (9 * M))
    (C_init := C_init) (C_τ := truncConst α M)
  have h1γ : 0 ≤ 1 + (α - 3) / 12 := by linarith
  have h1 : 0 ≤ (1 + 1 / C₁ ^ 2) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * gronwallCoeffSq α T
      (energyStepConst α (largeDampingDelta α) Cδ (9 * M) (36 * M) (9 * M + 1) (9 * M))
      C_init (truncConst α M) +
      (3 / 2 : ℝ) * (1 + (α - 3) / 12) * C_init ^ 2 + (1 / 2 : ℝ) * truncConst α M ^ 2 := by
    positivity
  positivity

private lemma nonneg_M_of_hM_x {T M : ℝ} (hT : 0 < T) (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hM_x : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |spatialDeriv m t x j a| ≤ M ∧
      |spatialSecondDeriv m t x j a| ≤ M ∧
      |iteratedDerivWithin 3 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M ∧
      |iteratedDerivWithin 4 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M) :
    0 ≤ M := by
  have hx0 : (0 : Fin 3 → ℝ) ∈ cubeDomain :=
    (mem_cubeDomain_iff _).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  exact (abs_nonneg _).trans (hM_x 0 ⟨le_rfl, hT.le⟩ 0 hx0 0 0).1

private lemma isAlg22Step_proj_of_ge {N : ℕ} {h k α : ℝ} {m_sol tilde_m : ℕ → GridVec N}
    {L : ℕ}
    (hsteps : ∀ n < L, IsAlg22Step N h k α (m_sol n) (m_sol (n + 1)) (m_sol (n + 2))
      (tilde_m (n + 2)))
    {p : ℕ} (hp2 : 2 ≤ p) (hpL : p ≤ L + 1) :
    m_sol p = projUnitSphere (tilde_m p) := by
  have hlt : p - 2 < L := by omega
  have heq : p - 2 + 2 = p := by omega
  have hs := ((isAlg22Step_def _ _ _ _ _ _ _ _).mp (hsteps (p - 2) hlt)).2
  rwa [heq] at hs

private lemma proj_h1_uniform_of_apriori (N : ℕ) (hN : 0 < N) {C₂ T k α M k₀ Cδ : ℝ}
    (hk : 0 < k) (hk_le : k ≤ k₀) (hk_C₂ : k ≤ C₂ * (1 / (N : ℝ)))
    {m₀ : (Fin 3 → ℝ) → Fin 3 → ℝ} {m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hsol : IsLLSolution α T m₀ m)
    (hx4 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ a : Fin 3, ContDiffOn ℝ 4 (fun x ↦ m t x a) cubeDomain)
    (hM_x1 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |spatialDeriv m t x j a| ≤ M)
    (hstab : ∀ (N' : ℕ), 0 < N' → ∀ {k' : ℝ}, 0 < k' → k' ≤ k₀ →
      k' ≤ C₂ * (1 / (N' : ℝ)) →
      ∀ (um' tilde_m' : GridVec N'),
        (∀ q, vecNorm (um' q) = 1) →
        gridGradLinfNorm N' (1 / (N' : ℝ)) um' ≤ 3 * M →
        gridL2Norm N' (1 / (N' : ℝ)) (um' - tilde_m') ≤ 2 * k' ^ (15 / 8 : ℝ) →
        gridGradL2Norm N' (1 / (N' : ℝ)) (um' - tilde_m') ≤ (1 / 2 : ℝ) * k' ^ (11 / 8 : ℝ) →
        let h' : ℝ := 1 / (N' : ℝ)
        gridGradNormSq N' h' (um' - projUnitSphere tilde_m') ≤
          (1 + largeDampingDelta α) * gridGradNormSq N' h' (um' - tilde_m') +
            Cδ * gridNormSq N' h' (um' - tilde_m'))
    (m_sol tilde_m : ℕ → GridVec N) {Q L p : ℕ}
    (hQT : (Q : ℝ) * k ≤ T) (hpQ : p ≤ Q) (hpL : p ≤ L + 1)
    (hsteps : ∀ n < L, IsAlg22Step N (1 / (N : ℝ)) k α (m_sol n) (m_sol (n + 1))
      (m_sol (n + 2)) (tilde_m (n + 2)))
    (h_te : ∀ r, 2 ≤ r → r ≤ Q →
      gridL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((r : ℝ) * k)) - tilde_m r) ≤
        2 * k ^ (15 / 8 : ℝ) ∧
      gridGradL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((r : ℝ) * k)) - tilde_m r) ≤
        (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ)) :
    let h : ℝ := 1 / (N : ℝ)
    let um : ℕ → GridVec N := fun r ↦ interpVec h (m ((r : ℝ) * k))
    let e : ℕ → GridVec N := fun r ↦ um r - m_sol r
    let te : ℕ → GridVec N := fun r ↦ um r - tilde_m r
    let G : ℕ → ℝ := fun r ↦ if r < 2 then 0 else gridGradNormSq N h (te r)
    let S_v : ℕ → ℝ := fun r ↦ if r < 2 then gridGradNormSq N h (e r) else 0
    let C_v : ℕ → ℝ := fun r ↦ if r < 2 then 0 else gridNormSq N h (te r - e r)
    let T_v : ℕ → ℝ := fun r ↦ if r < 2 then 0 else gridNormSq N h (te r)
    0 ≤ T_v p ∧ T_v p ≤ 2 * gridNormSq N h (e p) + 2 * C_v p ∧
      gridGradNormSq N h (e p) ≤ (1 + largeDampingDelta α) * G p + Cδ * T_v p + S_v p := by
  intro h um e te G S_v C_v T_v
  have hh_nn : 0 ≤ h := div_nonneg zero_le_one (Nat.cast_nonneg N)
  rcases lt_or_ge p 2 with hp2 | hp2
  · have hG0 : G p = 0 := ite_eq_left hp2
    have hT0 : T_v p = 0 := ite_eq_left hp2
    have hC0 : C_v p = 0 := ite_eq_left hp2
    have hS0 : S_v p = gridGradNormSq N h (e p) := ite_eq_left hp2
    rw [hG0, hT0, hC0, hS0]
    refine ⟨le_rfl, ?_, by linarith⟩
    linarith [gridNormSq_nonneg N hh_nn (e p)]
  · have hG : G p = gridGradNormSq N h (te p) := ite_eq_right (by omega)
    have hT : T_v p = gridNormSq N h (te p) := ite_eq_right (by omega)
    have hC : C_v p = gridNormSq N h (te p - e p) := ite_eq_right (by omega)
    have hS : S_v p = 0 := ite_eq_right (by omega)
    have hpT : (p : ℝ) * k ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hpQ) hk.le).trans hQT
    have hum_unit : ∀ q, vecNorm (um p q) = 1 := exact_traj_unit N hk hsol p hpT
    have hum_grad : gridGradLinfNorm N h (um p) ≤ 3 * M :=
      exact_traj_gradLinf N hN hk m hx4 hM_x1 p hpT
    obtain ⟨hl2, hgrad⟩ := h_te p hp2 hpQ
    have hproj := isAlg22Step_proj_of_ge hsteps hp2 hpL
    have hs := hstab N hN hk hk_le hk_C₂ (um p) (tilde_m p) hum_unit hum_grad hl2 hgrad
    have hsplit : te p = e p + (te p - e p) := by ring
    have hte_le := gridNormSq_add_le N hh_nn (e p) (te p - e p)
    rw [← hsplit] at hte_le
    rw [hG, hT, hC, hS]
    refine ⟨gridNormSq_nonneg N hh_nn _, hte_le, ?_⟩
    have he_eq : e p = um p - projUnitSphere (tilde_m p) := by dsimp only [e]; rw [hproj]
    dsimp only at hs
    rw [← he_eq] at hs
    linarith

private lemma apriori_bounds_from_k54 (N : ℕ) (hN : 0 < N)
    {C₁ C₂ T k α M C_init k₀_54 C₅₄ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hk : 0 < k) (hk_le1 : k ≤ 1) (hα : 3 < α)
    (hC_init : 0 ≤ C_init) (hC₅₄ : 0 ≤ C₅₄) (hk_54 : k ≤ k₀_54)
    (hk_C₁ : C₁ * (1 / (N : ℝ)) ≤ k) (hk_C₂ : k ≤ C₂ * (1 / (N : ℝ)))
    {m₀ : (Fin 3 → ℝ) → Fin 3 → ℝ} {m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hsol : IsLLSolution α T m₀ m)
    (hx4 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ a : Fin 3, ContDiffOn ℝ 4 (fun x ↦ m t x a) cubeDomain)
    (hM_x1 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |spatialDeriv m t x j a| ≤ M)
    (h54 : ∀ (N' : ℕ), 0 < N' → ∀ {k' : ℝ}, 0 < k' → k' ≤ k₀_54 →
      k' ≤ C₂ * (1 / (N' : ℝ)) →
      ∀ (um' tilde_m' : GridVec N'),
        (∀ p, vecNorm (um' p) = 1) →
        gridGradLinfNorm N' (1 / (N' : ℝ)) um' ≤ 3 * M →
        gridL2Norm N' (1 / (N' : ℝ)) (um' - tilde_m') ≤ 2 * k' ^ (15 / 8 : ℝ) →
        gridGradL2Norm N' (1 / (N' : ℝ)) (um' - tilde_m') ≤ (1 / 2 : ℝ) * k' ^ (11 / 8 : ℝ) →
        let h' : ℝ := 1 / (N' : ℝ)
        gridGradL2Norm N' h' (um' - projUnitSphere tilde_m') ≤
          (5 / 4 : ℝ) * gridGradL2Norm N' h' (um' - tilde_m') +
            C₅₄ * gridL2Norm N' h' (um' - tilde_m'))
    (m_sol tilde_m : ℕ → GridVec N) (Q L : ℕ) (hQT : (Q : ℝ) * k ≤ T) (hQL : Q ≤ L + 1)
    (hsteps : ∀ n < L, IsAlg22Step N (1 / (N : ℝ)) k α (m_sol n) (m_sol (n + 1))
      (m_sol (n + 2)) (tilde_m (n + 2)))
    (hinit : ∀ p : ℕ, p < 2 →
      gridL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - m_sol p) +
        gridGradL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - m_sol p) ≤
        C_init * (k ^ 2 + (1 / (N : ℝ)) ^ 2))
    (h_e : ∀ p ≤ Q,
      gridL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - m_sol p) ≤
        k ^ (31 / 16 : ℝ))
    (h_te : ∀ p, 2 ≤ p → p ≤ Q →
      gridL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - tilde_m p) ≤
        2 * k ^ (15 / 8 : ℝ) ∧
      gridGradL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - tilde_m p) ≤
        (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ))
    (hk_c54 : 2 * C₅₄ * k ^ (1 / 2 : ℝ) ≤ 3 / 8)
    (hk_inf_init : 3 * (108 * Real.sqrt C₂ * C_init * (1 + 1 / C₁ ^ 2) * k ^ (3 / 2 : ℝ)) ≤
      (Real.sqrt (alpha1Sq α) - 1) / 2)
    (hk_inf_main : 3 * (108 * Real.sqrt C₂ * k ^ (7 / 8 : ℝ)) ≤
      (Real.sqrt (alpha1Sq α) - 1) / 2)
    (hk_ext_um : 2 * M * k ^ 2 ≤ (Real.sqrt (alpha1Sq α) - 1) / 2)
    (hk_l4_init : C₂ ^ (3 / 4 : ℝ) * C_init * (1 + 1 / C₁ ^ 2) * k ^ (5 / 4 : ℝ) ≤ 1 / 3)
    (hk_l4_main : C₂ ^ (3 / 4 : ℝ) * k ^ (5 / 8 : ℝ) ≤ 1 / 3) :
    let h : ℝ := 1 / (N : ℝ)
    let um : ℕ → GridVec N := fun q ↦ interpVec h (m ((q : ℝ) * k))
    let e : ℕ → GridVec N := fun p ↦ um p - m_sol p
    (∀ p, 2 ≤ p → p ≤ Q → gridGradL2Norm N h (e p) ≤ k ^ (11 / 8 : ℝ)) ∧
    (∀ p ≤ Q, 3 * gridLinfNorm (e p) ≤ (Real.sqrt (alpha1Sq α) - 1) / 2 ∧
      gridGradL4Norm N h (e p) ≤ 1 / 3) ∧
    (∀ n, n + 1 ≤ Q →
      gridLinfNorm (extrapVec (um n) (um (n + 1))) ≤ 1 + 2 * M * k ^ 2 →
      gridGradL4Norm N h (extrapVec (um n) (um (n + 1))) ≤ 9 * M →
      gridLinfNorm (extrapVec (m_sol n) (m_sol (n + 1))) ≤ Real.sqrt (alpha1Sq α) ∧
      gridGradL4Norm N h (extrapVec (m_sol n) (m_sol (n + 1))) ≤ 9 * M + 1) := by
  intro h um
  refine apriori_bounds_up_to N hN hC₁ hC₂ hk hk_le1 hα hC_init hC₅₄ hk_C₁ hk_C₂
    um m_sol tilde_m Q hinit h_e h_te ?_ hk_c54 hk_inf_init hk_inf_main hk_ext_um
    hk_l4_init hk_l4_main
  intro p hp2 hpQ
  have hpT : (p : ℝ) * k ≤ T :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hpQ) hk.le).trans hQT
  obtain ⟨hl2, hgrad⟩ := h_te p hp2 hpQ
  have hs := h54 N hN hk hk_54 hk_C₂ (um p) (tilde_m p)
    (exact_traj_unit N hk hsol p hpT) (exact_traj_gradLinf N hN hk m hx4 hM_x1 p hpT) hl2 hgrad
  have hproj := isAlg22Step_proj_of_ge hsteps hp2 (hpQ.trans hQL)
  dsimp only at hs
  rwa [← hproj] at hs

end StepConstantsAndHelpers

/-! ### 2. Full Grönwall Assembly `(convergence-6-1)` -/

section GronwallAssembly

/-- **Full Grönwall assembly `(convergence-6-1)`**: under Algorithm 2.2 steps `n < S` and the
a-priori assumption `(bound-2)` up to `S + 1`, bounds `E₂ m`, `4 k Φ_G m`, and cumulative
dissipation `k γ₀ ∑_{n < m} ‖∇_h \tilde{e}^{n+2}‖_2^2` for all `1 ≤ m ≤ S`. -/
theorem gronwall_bound_of_apriori (N : ℕ) (hN : 0 < N)
    {C₁ C₂ T k α M C_init k₀_h1 Cδ k₀_54 C₅₄ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hk : 0 < k) (hT : 0 < T) (hα : 3 < α)
    (hC_init : 0 ≤ C_init) (hCδ : 0 ≤ Cδ) (hC₅₄ : 0 ≤ C₅₄)
    (hk_le13 : k ≤ (1 / 13 : ℝ) ^ 4) (hk_h1 : k ≤ k₀_h1) (hk_54 : k ≤ k₀_54)
    (hk_C₁ : C₁ * (1 / (N : ℝ)) ≤ k) (hk_C₂ : k ≤ C₂ * (1 / (N : ℝ)))
    (hk_small : 540 * Real.sqrt C₂ * k ^ (1 / 8 : ℝ) ≤ 1)
    (hk_step : 24 * k * energyStepConst α (largeDampingDelta α) Cδ
      (9 * M) (36 * M) (9 * M + 1) (9 * M) + 2 * k ≤ 1)
    (hk_diff : Real.sqrt 3 * (6 * M + 3 * α * M + 9 * α * M ^ 2) * k ^ (1 / 8 : ℝ) ≤ 1 / 4)
    (hk_c54 : 2 * C₅₄ * k ^ (1 / 2 : ℝ) ≤ 3 / 8)
    (hk_inf_init : 3 * (108 * Real.sqrt C₂ * C_init * (1 + 1 / C₁ ^ 2) * k ^ (3 / 2 : ℝ)) ≤
      (Real.sqrt (alpha1Sq α) - 1) / 2)
    (hk_inf_main : 3 * (108 * Real.sqrt C₂ * k ^ (7 / 8 : ℝ)) ≤
      (Real.sqrt (alpha1Sq α) - 1) / 2)
    (hk_ext_um : 2 * M * k ^ 2 ≤ (Real.sqrt (alpha1Sq α) - 1) / 2)
    (hk_l4_init : C₂ ^ (3 / 4 : ℝ) * C_init * (1 + 1 / C₁ ^ 2) * k ^ (5 / 4 : ℝ) ≤ 1 / 3)
    (hk_l4_main : C₂ ^ (3 / 4 : ℝ) * k ^ (5 / 8 : ℝ) ≤ 1 / 3)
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
    (hstab : ∀ (N' : ℕ), 0 < N' → ∀ {k' : ℝ}, 0 < k' → k' ≤ k₀_h1 →
      k' ≤ C₂ * (1 / (N' : ℝ)) →
      ∀ (um' tilde_m' : GridVec N'),
        (∀ q, vecNorm (um' q) = 1) →
        gridGradLinfNorm N' (1 / (N' : ℝ)) um' ≤ 3 * M →
        gridL2Norm N' (1 / (N' : ℝ)) (um' - tilde_m') ≤ 2 * k' ^ (15 / 8 : ℝ) →
        gridGradL2Norm N' (1 / (N' : ℝ)) (um' - tilde_m') ≤ (1 / 2 : ℝ) * k' ^ (11 / 8 : ℝ) →
        let h' : ℝ := 1 / (N' : ℝ)
        gridGradNormSq N' h' (um' - projUnitSphere tilde_m') ≤
          (1 + largeDampingDelta α) * gridGradNormSq N' h' (um' - tilde_m') +
            Cδ * gridNormSq N' h' (um' - tilde_m'))
    (h54 : ∀ (N' : ℕ), 0 < N' → ∀ {k' : ℝ}, 0 < k' → k' ≤ k₀_54 →
      k' ≤ C₂ * (1 / (N' : ℝ)) →
      ∀ (um' tilde_m' : GridVec N'),
        (∀ q, vecNorm (um' q) = 1) →
        gridGradLinfNorm N' (1 / (N' : ℝ)) um' ≤ 3 * M →
        gridL2Norm N' (1 / (N' : ℝ)) (um' - tilde_m') ≤ 2 * k' ^ (15 / 8 : ℝ) →
        gridGradL2Norm N' (1 / (N' : ℝ)) (um' - tilde_m') ≤ (1 / 2 : ℝ) * k' ^ (11 / 8 : ℝ) →
        let h' : ℝ := 1 / (N' : ℝ)
        gridGradL2Norm N' h' (um' - projUnitSphere tilde_m') ≤
          (5 / 4 : ℝ) * gridGradL2Norm N' h' (um' - tilde_m') +
            C₅₄ * gridL2Norm N' h' (um' - tilde_m'))
    (m_sol tilde_m : ℕ → GridVec N) (S : ℕ) (hS : 1 ≤ S)
    (hST : ((S + 1 : ℕ) : ℝ) * k ≤ T)
    (hinit : ∀ p : ℕ, p < 2 →
      gridL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - m_sol p) +
        gridGradL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - m_sol p) ≤
        C_init * (k ^ 2 + (1 / (N : ℝ)) ^ 2))
    (hsteps : ∀ n < S, IsAlg22Step N (1 / (N : ℝ)) k α (m_sol n) (m_sol (n + 1))
      (m_sol (n + 2)) (tilde_m (n + 2)))
    (h_e : ∀ p ≤ S + 1,
      gridL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - m_sol p) ≤
        k ^ (31 / 16 : ℝ))
    (h_te : ∀ p, 2 ≤ p → p ≤ S + 1 →
      gridL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - tilde_m p) ≤
        2 * k ^ (15 / 8 : ℝ) ∧
      gridGradL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - tilde_m p) ≤
        (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ)) :
    let h : ℝ := 1 / (N : ℝ)
    let δ : ℝ := largeDampingDelta α
    let γ₀ : ℝ := α - 3
    let um : ℕ → GridVec N := fun q ↦ interpVec h (m ((q : ℝ) * k))
    let e : ℕ → GridVec N := fun q ↦ um q - m_sol q
    let te : ℕ → GridVec N := fun q ↦ um q - tilde_m q
    let E₂ : ℕ → ℝ := fun n ↦
      gridNormSq N h (e (n + 1)) + gridNormSq N h ((2 : ℝ) • e (n + 1) - e n)
    let G : ℕ → ℝ := fun p ↦ if p < 2 then 0 else gridGradNormSq N h (te p)
    let Φ_G : ℕ → ℝ := fun n ↦
      (1 + δ) * (1 + γ₀ / 12) * ((3 / 2 : ℝ) * G (n + 1) + (1 / 2 : ℝ) * G n)
    let C_rhs : ℝ := energyStepConst α δ Cδ (9 * M) (36 * M) (9 * M + 1) (9 * M)
    ∀ m_idx, 1 ≤ m_idx → m_idx ≤ S →
      (1 / 2 : ℝ) * E₂ m_idx + 4 * k * Φ_G m_idx +
          k * γ₀ * ∑ n ∈ Finset.range m_idx, G (n + 2) ≤
        gronwallCoeffSq α T C_rhs C_init (truncConst α M) * (k ^ 2 + h ^ 2) ^ 2 := by
  intro h δ γ₀ um e te E₂ G Φ_G C_rhs
  have hk_le1 : k ≤ 1 := hk_le13.trans (by norm_num)
  have hM_x1 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |spatialDeriv m t x j a| ≤ M := fun t ht x hx j a ↦ (hM_x t ht x hx j a).1
  have hM_x12 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |spatialDeriv m t x j a| ≤ M ∧ |spatialSecondDeriv m t x j a| ≤ M := fun t ht x hx j a ↦
    ⟨(hM_x t ht x hx j a).1, (hM_x t ht x hx j a).2.1⟩
  have hδ_pos := (large_damping_coeff_ineq hα).2.1
  have hC_rhs_nn : 0 ≤ C_rhs := energyStepConst_nonneg hα hδ_pos hCδ
  have hα_pos : 0 < α := by linarith
  have hap := apriori_bounds_from_k54 N hN hC₁ hC₂ hk hk_le1 hα hC_init hC₅₄ hk_54 hk_C₁ hk_C₂
    hsol hx4 hM_x1 h54 m_sol tilde_m (S + 1) S hST le_rfl hsteps hinit h_e h_te
    hk_c54 hk_inf_init hk_inf_main hk_ext_um hk_l4_init hk_l4_main
  have htrunc : ∀ n < S, gridL2Norm N h (truncError N h k α um n) ≤
      truncConst α M * (k ^ 2 + h ^ 2) := fun n hnS ↦ by
    have hnT : ((n + 2 : ℕ) : ℝ) * k ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n + 2 ≤ S + 1)) hk.le).trans hST
    rw [truncConst_def]
    exact (exact_traj_hat_bounds N hN hk hα_pos hT hsol ht3 ht2_x1 ht2_x2 hx4 hxt2
      hM_t hM_tx hM_x n hnT).2.2.2.2
  have hstep_ineq : ∀ n < S,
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
        (if n = 0 then 2 * gridNormSq N h (e 1) else 0) := by
    intro n hnS S_v C_v
    let T_v : ℕ → ℝ := fun p ↦ if p < 2 then 0 else gridNormSq N h (te p)
    have hnT : ((n + 2 : ℕ) : ℝ) * k ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n + 2 ≤ S + 1)) hk.le).trans hST
    have hex := exact_traj_hat_bounds N hN hk hα_pos hT hsol ht3 ht2_x1 ht2_x2 hx4 hxt2
      hM_t hM_tx hM_x n hnT
    obtain ⟨hhat_m_inf, hhat_m_grad4⟩ := hap.2.2 n (by omega) hex.1 hex.2.2.1
    have hp0 := proj_h1_uniform_of_apriori N hN hk hk_h1 hk_C₂ hsol hx4 hM_x1 hstab
      m_sol tilde_m hST (by omega : n ≤ S + 1) (by omega : n ≤ S + 1) hsteps h_te
    have hp1 := proj_h1_uniform_of_apriori N hN hk hk_h1 hk_C₂ hsol hx4 hM_x1 hstab
      m_sol tilde_m hST (by omega : n + 1 ≤ S + 1) (by omega : n + 1 ≤ S + 1) hsteps h_te
    obtain ⟨hl2_2, hgrad_2⟩ := h_te (n + 2) (by omega) (by omega)
    have h_prev : n = 0 ∨ (m_sol (n + 1) = projUnitSphere (tilde_m (n + 1)) ∧
        (∀ p, vecNorm (um (n + 1) p) = 1) ∧
        gridL2Norm N h (um (n + 1) - tilde_m (n + 1)) ≤ 2 * k ^ (15 / 8 : ℝ) ∧
        gridGradL2Norm N h (um (n + 1) - tilde_m (n + 1)) ≤ (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ) ∧
        gridLinfNorm (um (n + 2) - um (n + 1)) ≤ (1 / 4 : ℝ) * k ^ (7 / 8 : ℝ)) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inl rfl
      · refine Or.inr ⟨isAlg22Step_proj_of_ge hsteps (by omega) (by omega), ?_, ?_, ?_, ?_⟩
        · have hn1T : ((n + 1 : ℕ) : ℝ) * k ≤ T :=
            (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n + 1 ≤ S + 1))
              hk.le).trans hST
          exact exact_traj_unit N hk hsol (n + 1) hn1T
        · exact (h_te (n + 1) (by omega) (by omega)).1
        · exact (h_te (n + 1) (by omega) (by omega)).2
        · have hsd := exact_traj_step_diff N hk hα_pos hsol ht3 hM_x12 n hnT
          have hk_mul : k = k ^ (1 / 8 : ℝ) * k ^ (7 / 8 : ℝ) := by
            rw [← Real.rpow_add hk]; norm_num
          calc gridLinfNorm (um (n + 2) - um (n + 1))
              ≤ Real.sqrt 3 * (6 * M + 3 * α * M + 9 * α * M ^ 2) * k := hsd
            _ = (Real.sqrt 3 * (6 * M + 3 * α * M + 9 * α * M ^ 2) * k ^ (1 / 8 : ℝ)) *
                  k ^ (7 / 8 : ℝ) := by nth_rw 1 [hk_mul]; ring
            _ ≤ (1 / 4 : ℝ) * k ^ (7 / 8 : ℝ) :=
                mul_le_mul_of_nonneg_right hk_diff (Real.rpow_nonneg hk.le _)
    have href := projection_step_refine N hN hC₂ hk hk_le13 hα hCδ hk_small hk_C₂
      um m_sol tilde_m n (hsteps n hnS) ((isAlg22Step_def _ _ _ _ _ _ _ _).mp (hsteps n hnS)).2
      (exact_traj_unit N hk hsol (n + 2) hnT) hl2_2 hgrad_2 h_prev
      hhat_m_inf hhat_m_grad4 hex.2.1 hex.2.2.1 hex.2.2.2.1
      hp0.1 hp1.1 hp0.2.2 hp1.2.2 hp0.2.1 hp1.2.1
    have hCv2 : C_v (n + 2) = gridNormSq N h (te (n + 2) - e (n + 2)) := ite_eq_right (by omega)
    dsimp only at href
    rwa [← hCv2] at href
  exact gronwall_bound_of_steps N hk hT hα hC_rhs_nn hk_step um m_sol tilde_m S hS hST
    hinit htrunc hstep_ineq

end GronwallAssembly

/-! ### 3. Inductive A-Priori Recovery at `Q + 1` -/

section InductiveStep

/-- **Inductive recovery of `(bound-2)` at time level `Q + 1`**: from `(bound-2)` up to `Q`
(`1 ≤ Q`, `((Q + 1 : ℕ) : ℝ) * k ≤ T`) and Algorithm 2.2 steps `n < Q`, establishes the
a-priori estimates `‖\tilde{e}^{Q+1}‖_2 ≤ 2 k^{15/8}`, `‖∇_h \tilde{e}^{Q+1}‖_2 ≤ (1/2) k^{11/8}`,
and `‖e^{Q+1}‖_2 ≤ k^{31/16}` for all `α > 3`. -/
theorem inductive_apriori_step (N : ℕ) (hN : 0 < N)
    {C₁ C₂ T k α M C_init k₀_h1 Cδ k₀_54 C₅₄ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hk : 0 < k) (hT : 0 < T) (hα : 3 < α)
    (hC_init : 0 ≤ C_init) (hCδ : 0 ≤ Cδ) (hC₅₄ : 0 ≤ C₅₄)
    (hk_le13 : k ≤ (1 / 13 : ℝ) ^ 4) (hk_h1 : k ≤ k₀_h1) (hk_54 : k ≤ k₀_54)
    (hk_C₁ : C₁ * (1 / (N : ℝ)) ≤ k) (hk_C₂ : k ≤ C₂ * (1 / (N : ℝ)))
    (hk_small : 540 * Real.sqrt C₂ * k ^ (1 / 8 : ℝ) ≤ 1)
    (hk_step : 24 * k * energyStepConst α (largeDampingDelta α) Cδ
      (9 * M) (36 * M) (9 * M + 1) (9 * M) + 2 * k ≤ 1)
    (hk_diff : Real.sqrt 3 * (6 * M + 3 * α * M + 9 * α * M ^ 2) * k ^ (1 / 8 : ℝ) ≤ 1 / 4)
    (hk_c54 : 2 * C₅₄ * k ^ (1 / 2 : ℝ) ≤ 3 / 8)
    (hk_inf_init : 3 * (108 * Real.sqrt C₂ * C_init * (1 + 1 / C₁ ^ 2) * k ^ (3 / 2 : ℝ)) ≤
      (Real.sqrt (alpha1Sq α) - 1) / 2)
    (hk_inf_main : 3 * (108 * Real.sqrt C₂ * k ^ (7 / 8 : ℝ)) ≤
      (Real.sqrt (alpha1Sq α) - 1) / 2)
    (hk_ext_um : 2 * M * k ^ 2 ≤ (Real.sqrt (alpha1Sq α) - 1) / 2)
    (hk_l4_init : C₂ ^ (3 / 4 : ℝ) * C_init * (1 + 1 / C₁ ^ 2) * k ^ (5 / 4 : ℝ) ≤ 1 / 3)
    (hk_l4_main : C₂ ^ (3 / 4 : ℝ) * k ^ (5 / 8 : ℝ) ≤ 1 / 3)
    (hk_rhs : 12 * stepRhsBound α T C₁ C_init M Cδ * k ^ (1 / 8 : ℝ) ≤ 1)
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
    (hstab : ∀ (N' : ℕ), 0 < N' → ∀ {k' : ℝ}, 0 < k' → k' ≤ k₀_h1 →
      k' ≤ C₂ * (1 / (N' : ℝ)) →
      ∀ (um' tilde_m' : GridVec N'),
        (∀ q, vecNorm (um' q) = 1) →
        gridGradLinfNorm N' (1 / (N' : ℝ)) um' ≤ 3 * M →
        gridL2Norm N' (1 / (N' : ℝ)) (um' - tilde_m') ≤ 2 * k' ^ (15 / 8 : ℝ) →
        gridGradL2Norm N' (1 / (N' : ℝ)) (um' - tilde_m') ≤ (1 / 2 : ℝ) * k' ^ (11 / 8 : ℝ) →
        let h' : ℝ := 1 / (N' : ℝ)
        gridGradNormSq N' h' (um' - projUnitSphere tilde_m') ≤
          (1 + largeDampingDelta α) * gridGradNormSq N' h' (um' - tilde_m') +
            Cδ * gridNormSq N' h' (um' - tilde_m'))
    (h54 : ∀ (N' : ℕ), 0 < N' → ∀ {k' : ℝ}, 0 < k' → k' ≤ k₀_54 →
      k' ≤ C₂ * (1 / (N' : ℝ)) →
      ∀ (um' tilde_m' : GridVec N'),
        (∀ q, vecNorm (um' q) = 1) →
        gridGradLinfNorm N' (1 / (N' : ℝ)) um' ≤ 3 * M →
        gridL2Norm N' (1 / (N' : ℝ)) (um' - tilde_m') ≤ 2 * k' ^ (15 / 8 : ℝ) →
        gridGradL2Norm N' (1 / (N' : ℝ)) (um' - tilde_m') ≤ (1 / 2 : ℝ) * k' ^ (11 / 8 : ℝ) →
        let h' : ℝ := 1 / (N' : ℝ)
        gridGradL2Norm N' h' (um' - projUnitSphere tilde_m') ≤
          (5 / 4 : ℝ) * gridGradL2Norm N' h' (um' - tilde_m') +
            C₅₄ * gridL2Norm N' h' (um' - tilde_m'))
    (m_sol tilde_m : ℕ → GridVec N) (Q : ℕ) (hQ : 1 ≤ Q)
    (hQT : ((Q + 1 : ℕ) : ℝ) * k ≤ T)
    (hinit : ∀ p : ℕ, p < 2 →
      gridL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - m_sol p) +
        gridGradL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - m_sol p) ≤
        C_init * (k ^ 2 + (1 / (N : ℝ)) ^ 2))
    (hsteps : ∀ n < Q, IsAlg22Step N (1 / (N : ℝ)) k α (m_sol n) (m_sol (n + 1))
      (m_sol (n + 2)) (tilde_m (n + 2)))
    (h_e : ∀ p ≤ Q,
      gridL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - m_sol p) ≤
        k ^ (31 / 16 : ℝ))
    (h_te : ∀ p, 2 ≤ p → p ≤ Q →
      gridL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - tilde_m p) ≤
        2 * k ^ (15 / 8 : ℝ) ∧
      gridGradL2Norm N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) (m ((p : ℝ) * k)) - tilde_m p) ≤
        (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ)) :
    let h : ℝ := 1 / (N : ℝ)
    let um : ℕ → GridVec N := fun q ↦ interpVec h (m ((q : ℝ) * k))
    gridL2Norm N h (um (Q + 1) - tilde_m (Q + 1)) ≤ 2 * k ^ (15 / 8 : ℝ) ∧
    gridGradL2Norm N h (um (Q + 1) - tilde_m (Q + 1)) ≤ (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ) ∧
    gridL2Norm N h (um (Q + 1) - m_sol (Q + 1)) ≤ k ^ (31 / 16 : ℝ) := by
  intro h um
  set δ := largeDampingDelta α
  set γ₀ := α - 3
  set e : ℕ → GridVec N := fun q ↦ um q - m_sol q
  set te : ℕ → GridVec N := fun q ↦ um q - tilde_m q
  set E₂ : ℕ → ℝ := fun n ↦
    gridNormSq N h (e (n + 1)) + gridNormSq N h ((2 : ℝ) • e (n + 1) - e n)
  set G : ℕ → ℝ := fun p ↦ if p < 2 then 0 else gridGradNormSq N h (te p)
  set Φ_G : ℕ → ℝ := fun n ↦
    (1 + δ) * (1 + γ₀ / 12) * ((3 / 2 : ℝ) * G (n + 1) + (1 / 2 : ℝ) * G n)
  set C_τ := truncConst α M
  set C_rhs := energyStepConst α δ Cδ (9 * M) (36 * M) (9 * M + 1) (9 * M)
  set K_gron := gronwallCoeffSq α T C_rhs C_init C_τ
  set r₁ := (1 + 1 / C₁ ^ 2) ^ 2
  set B_step := stepRhsBound α T C₁ C_init M Cδ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : 0 < h := div_pos zero_lt_one hN_pos
  have hh_nn : 0 ≤ h := hh_pos.le
  have hk_le1 : k ≤ 1 := hk_le13.trans (by norm_num)
  have hM_nn : 0 ≤ M := nonneg_M_of_hM_x hT m hM_x
  have hα_pos : 0 < α := by linarith
  have hγ_pos : 0 < γ₀ := sub_pos.mpr hα
  have hδ_pos : 0 < δ := (large_damping_coeff_ineq hα).2.1
  have hC_rhs_nn : 0 ≤ C_rhs := energyStepConst_nonneg hα hδ_pos hCδ
  have hB_nn : 0 ≤ B_step := stepRhsBound_nonneg hα hT hCδ
  have hM_x1 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |spatialDeriv m t x j a| ≤ M := fun t ht x hx j a ↦ (hM_x t ht x hx j a).1
  have hQT_Q : (Q : ℝ) * k ≤ T :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ Q) hk.le).trans hQT
  have hk2h2 : (k ^ 2 + h ^ 2) ^ 2 ≤ r₁ * k ^ 4 := by
    have h1 := k2_add_h2_le hC₁ hh_nn hk_C₁
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    exact hsq.trans_eq (by dsimp only [r₁]; ring)
  have hk4_le_k3 : k ^ 4 ≤ k ^ 3 := pow_le_pow_of_le_one hk.le hk_le1 (by norm_num)
  have hinit_sq : ∀ p < 2,
      gridNormSq N h (e p) ≤ C_init ^ 2 * r₁ * k ^ 4 ∧
      gridGradNormSq N h (e p) ≤ C_init ^ 2 * r₁ * k ^ 4 := fun p hp ↦ by
    have hi := hinit p hp
    have hl2 : gridL2Norm N h (e p) ≤ C_init * (k ^ 2 + h ^ 2) :=
      (le_add_of_nonneg_right (gridGradL2Norm_nonneg _ _ _)).trans hi
    have hgl2 : gridGradL2Norm N h (e p) ≤ C_init * (k ^ 2 + h ^ 2) :=
      (le_add_of_nonneg_left (gridL2Norm_nonneg _ _ _)).trans hi
    rw [← gridL2Norm_sq N hh_nn, ← gridGradL2Norm_sq N hh_nn]
    have h1 := ((pow_le_pow_left₀ (gridL2Norm_nonneg _ _ _) hl2 2).trans_eq
      (mul_pow _ _ 2)).trans (mul_le_mul_of_nonneg_left hk2h2 (sq_nonneg C_init))
    have h2 := ((pow_le_pow_left₀ (gridGradL2Norm_nonneg _ _ _) hgl2 2).trans_eq
      (mul_pow _ _ 2)).trans (mul_le_mul_of_nonneg_left hk2h2 (sq_nonneg C_init))
    exact ⟨h1.trans_eq (by ring), h2.trans_eq (by ring)⟩
  have hap := apriori_bounds_from_k54 N hN hC₁ hC₂ hk hk_le1 hα hC_init hC₅₄ hk_54 hk_C₁ hk_C₂
    hsol hx4 hM_x1 h54 m_sol tilde_m Q Q hQT_Q (by omega) hsteps hinit h_e h_te
    hk_c54 hk_inf_init hk_inf_main hk_ext_um hk_l4_init hk_l4_main
  have hQ_sub : (Q - 1) + 2 = Q + 1 := by omega
  have hQ_sub1 : (Q - 1) + 1 = Q := by omega
  have hex := exact_traj_hat_bounds N hN hk hα_pos hT hsol ht3 ht2_x1 ht2_x2 hx4 hxt2
    hM_t hM_tx hM_x (Q - 1) (by rwa [hQ_sub])
  obtain ⟨hhat_m_inf, hhat_m_grad4⟩ := hap.2.2 (Q - 1) (by omega) hex.1 hex.2.2.1
  have hp0 := proj_h1_uniform_of_apriori N hN hk hk_h1 hk_C₂ hsol hx4 hM_x1 hstab
    m_sol tilde_m hQT_Q (by omega : Q - 1 ≤ Q) (by omega : Q - 1 ≤ Q + 1) hsteps h_te
  have hp1 := proj_h1_uniform_of_apriori N hN hk hk_h1 hk_C₂ hsol hx4 hM_x1 hstab
    m_sol tilde_m hQT_Q (by omega : (Q - 1) + 1 ≤ Q) (by omega : (Q - 1) + 1 ≤ Q + 1) hsteps h_te
  have hest := energy_step_bound N hN hk hα hCδ um m_sol tilde_m (Q - 1)
    (hsteps (Q - 1) (by omega)) hhat_m_inf hhat_m_grad4 hex.2.1 hex.2.2.1 hex.2.2.2.1
    hp0.1 hp1.1 hp0.2.2 hp1.2.2
  rw [hQ_sub, hQ_sub1] at hest
  dsimp only at hest
  have hG_nn : ∀ p, 0 ≤ G p := fun p ↦ by
    dsimp only [G]; split_ifs <;> [exact le_rfl; exact gridGradNormSq_nonneg N hh_nn _]
  have hΦ_nn : 0 ≤ Φ_G (Q - 1) := by
    have hK_nn : 0 ≤ (1 + δ) * (1 + γ₀ / 12) := by positivity
    dsimp only [Φ_G]
    exact mul_nonneg hK_nn (add_nonneg (mul_nonneg (by norm_num) (hG_nn _))
      (mul_nonneg (by norm_num) (hG_nn _)))
  have hE2_nn : 0 ≤ E₂ (Q - 1) :=
    add_nonneg (gridNormSq_nonneg N hh_nn _) (gridNormSq_nonneg N hh_nn _)
  have hgron_bd : (1 / 2 : ℝ) * E₂ (Q - 1) + 4 * k * Φ_G (Q - 1) ≤
      K_gron * (k ^ 2 + h ^ 2) ^ 2 := by
    rcases eq_or_lt_of_le hQ with rfl | hQ2
    · have hG0 : G 0 = 0 := ite_eq_left (by omega)
      have hG1 : G 1 = 0 := ite_eq_left (by omega)
      have hΦ0 : Φ_G (1 - 1) = 0 := by dsimp only [Φ_G]; rw [hG0, hG1]; ring
      have hE0_le : E₂ (1 - 1) ≤ 7 * gridNormSq N h (e 1) + 3 * gridNormSq N h (e 0) := by
        dsimp only [E₂]; linarith [gridNormSq_two_sub_le N hh_nn (e 1) (e 0)]
      have h0_sq : gridNormSq N h (e 0) ≤ C_init ^ 2 * (k ^ 2 + h ^ 2) ^ 2 := by
        have hl2 : gridL2Norm N h (e 0) ≤ C_init * (k ^ 2 + h ^ 2) :=
          (le_add_of_nonneg_right (gridGradL2Norm_nonneg _ _ _)).trans (hinit 0 (by omega))
        rw [← gridL2Norm_sq N hh_nn]
        exact (pow_le_pow_left₀ (gridL2Norm_nonneg _ _ _) hl2 2).trans_eq (by ring)
      have h1_sq : gridNormSq N h (e 1) ≤ C_init ^ 2 * (k ^ 2 + h ^ 2) ^ 2 := by
        have hl2 : gridL2Norm N h (e 1) ≤ C_init * (k ^ 2 + h ^ 2) :=
          (le_add_of_nonneg_right (gridGradL2Norm_nonneg _ _ _)).trans (hinit 1 (by omega))
        rw [← gridL2Norm_sq N hh_nn]
        exact (pow_le_pow_left₀ (gridL2Norm_nonneg _ _ _) hl2 2).trans_eq (by ring)
      have hE0_c : (1 / 2 : ℝ) * E₂ (1 - 1) ≤ 5 * C_init ^ 2 * (k ^ 2 + h ^ 2) ^ 2 := by
        linarith
      have hexp1 : 1 ≤ Real.exp ((64 * C_rhs + 4) * T) :=
        Real.one_le_exp (mul_nonneg (by positivity) hT.le)
      have h5_le : 5 * C_init ^ 2 ≤ K_gron := by
        dsimp only [K_gron]; rw [gronwallCoeffSq_def]
        have hlin : 5 * C_init ^ 2 ≤
            (18 + 8 * T * (1 + (α - 3) / 12)) * C_init ^ 2 + 2 * T * C_τ ^ 2 := by
          have h1 : 0 ≤ T * (1 + (α - 3) / 12) * C_init ^ 2 := by
            have : 0 ≤ 1 + (α - 3) / 12 := by linarith
            positivity
          have h2 : 0 ≤ T * C_τ ^ 2 := by positivity
          linarith [sq_nonneg C_init]
        calc 5 * C_init ^ 2 = 1 * (5 * C_init ^ 2) := (one_mul _).symm
          _ ≤ Real.exp ((64 * C_rhs + 4) * T) *
                ((18 + 8 * T * (1 + (α - 3) / 12)) * C_init ^ 2 + 2 * T * C_τ ^ 2) :=
              mul_le_mul hexp1 hlin (by positivity) (Real.exp_pos _).le
      rw [hΦ0, mul_zero, add_zero]
      exact hE0_c.trans (mul_le_mul_of_nonneg_right h5_le (sq_nonneg _))
    · have hgb := gronwall_bound_of_apriori N hN hC₁ hC₂ hk hT hα hC_init hCδ hC₅₄ hk_le13
        hk_h1 hk_54 hk_C₁ hk_C₂ hk_small hk_step hk_diff hk_c54 hk_inf_init hk_inf_main
        hk_ext_um hk_l4_init hk_l4_main hsol ht3 ht2_x1 ht2_x2 hx4 hxt2 hM_t hM_tx hM_x
        hstab h54 m_sol tilde_m (Q - 1) (by omega) (by rwa [hQ_sub1]) hinit
        (fun n hn ↦ hsteps n (by omega))
        (fun p hp ↦ h_e p (by omega)) (fun p hp2 hpQ ↦ h_te p hp2 (by omega))
        (Q - 1) (by omega) le_rfl
      change (1 / 2 : ℝ) * E₂ (Q - 1) + 4 * k * Φ_G (Q - 1) +
          k * γ₀ * ∑ n ∈ Finset.range (Q - 1), G (n + 2) ≤
        K_gron * (k ^ 2 + h ^ 2) ^ 2 at hgb
      have hsum_nn : 0 ≤ k * γ₀ * ∑ n ∈ Finset.range (Q - 1), G (n + 2) :=
        mul_nonneg (mul_nonneg hk.le hγ_pos.le) (Finset.sum_nonneg fun n _ ↦ hG_nn (n + 2))
      linarith only [hgb, hsum_nn]
  have hE_Phi_bd : (1 / (4 * k)) * E₂ (Q - 1) +
      (1 + δ) * (1 + γ₀ / 12) * (G Q + (1 / 2 : ℝ) * G (Q - 1)) ≤
      ((1 / 2 : ℝ) * K_gron * r₁) * k ^ 3 := by
    have hPhi_le : (1 + δ) * (1 + γ₀ / 12) * (G Q + (1 / 2 : ℝ) * G (Q - 1)) ≤ Φ_G (Q - 1) := by
      dsimp only [Φ_G]; rw [hQ_sub1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [hG_nn Q]
    have hE_Phi_sum : (1 / (4 * k)) * E₂ (Q - 1) + Φ_G (Q - 1) ≤
        (1 / (2 * k)) * ((1 / 2 : ℝ) * E₂ (Q - 1) + 4 * k * Φ_G (Q - 1)) := by
      have h1 : (1 / (4 * k)) * E₂ (Q - 1) = (1 / (2 * k)) * ((1 / 2 : ℝ) * E₂ (Q - 1)) := by
        field_simp [hk.ne']; ring
      have h2 : Φ_G (Q - 1) ≤ (1 / (2 * k)) * (4 * k * Φ_G (Q - 1)) := by
        rw [show (1 / (2 * k)) * (4 * k * Φ_G (Q - 1)) = 2 * Φ_G (Q - 1) by
          field_simp [hk.ne']; norm_num]
        linarith only [hΦ_nn]
      linarith only [h1, h2]
    calc (1 / (4 * k)) * E₂ (Q - 1) +
          (1 + δ) * (1 + γ₀ / 12) * (G Q + (1 / 2 : ℝ) * G (Q - 1))
        ≤ (1 / (4 * k)) * E₂ (Q - 1) + Φ_G (Q - 1) := by linarith only [hPhi_le]
      _ ≤ (1 / (2 * k)) * ((1 / 2 : ℝ) * E₂ (Q - 1) + 4 * k * Φ_G (Q - 1)) := hE_Phi_sum
      _ ≤ (1 / (2 * k)) * (K_gron * (k ^ 2 + h ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hgron_bd (by positivity)
      _ ≤ (1 / (2 * k)) * (K_gron * (r₁ * k ^ 4)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hk2h2 ?_) (by positivity)
          exact gronwallCoeffSq_nonneg hα hT
      _ = ((1 / 2 : ℝ) * K_gron * r₁) * k ^ 3 := by field_simp [hk.ne']
  have hT_bd : ∀ p ≤ Q, (if p < 2 then 0 else gridNormSq N h (te p)) ≤ 4 * k ^ 3 := fun p hpQ ↦ by
    split_ifs with hp2
    · positivity
    · have hk15 : k ^ (15 / 4 : ℝ) ≤ k ^ 3 := by
        rw [← Real.rpow_natCast k 3]
        exact Real.rpow_le_rpow_of_exponent_ge hk hk_le1 (by norm_num)
      have hsq : gridNormSq N h (te p) ≤ 4 * k ^ (15 / 4 : ℝ) := by
        rw [← gridL2Norm_sq N hh_nn]
        have hl2 := (h_te p (by omega) hpQ).1
        have hpow := pow_le_pow_left₀ (gridL2Norm_nonneg _ _ _) hl2 2
        rwa [mul_pow, ← Real.rpow_natCast (k ^ (15 / 8 : ℝ)) 2, ← Real.rpow_mul hk.le,
          show (15 / 8 : ℝ) * (2 : ℕ) = 15 / 4 by norm_num,
          show (2 : ℝ) ^ 2 = 4 by norm_num] at hpow
      linarith only [hsq, mul_le_mul_of_nonneg_left hk15 (by norm_num : (0 : ℝ) ≤ 4)]
  have he_bd : ∀ p ≤ Q, gridNormSq N h (e p) ≤ (C_init ^ 2 * r₁ + 1) * k ^ 3 := fun p hpQ ↦ by
    rcases lt_or_ge p 2 with hp2 | hp2
    · have h1 := (hinit_sq p hp2).1
      have h2 := mul_le_mul_of_nonneg_left hk4_le_k3 (by positivity : 0 ≤ C_init ^ 2 * r₁)
      have hk3_nn : 0 ≤ k ^ 3 := pow_nonneg hk.le 3
      linarith only [h1, h2, hk3_nn]
    · have hk31 : k ^ (31 / 8 : ℝ) ≤ k ^ 3 := by
        rw [← Real.rpow_natCast k 3]
        exact Real.rpow_le_rpow_of_exponent_ge hk hk_le1 (by norm_num)
      have hsq : gridNormSq N h (e p) ≤ k ^ (31 / 8 : ℝ) := by
        rw [← gridL2Norm_sq N hh_nn]
        have hpow := pow_le_pow_left₀ (gridL2Norm_nonneg _ _ _) (h_e p hpQ) 2
        rwa [← Real.rpow_natCast (k ^ (31 / 16 : ℝ)) 2, ← Real.rpow_mul hk.le,
          show (31 / 16 : ℝ) * (2 : ℕ) = 31 / 8 by norm_num] at hpow
      have hnn : 0 ≤ C_init ^ 2 * r₁ * k ^ 3 := by positivity
      linarith only [hsq, hk31, hnn]
  have hSv_bd : ∀ p, (if p < 2 then gridGradNormSq N h (e p) else 0) ≤
      C_init ^ 2 * r₁ * k ^ 3 := fun p ↦ by
    split_ifs with hp2
    · exact (hinit_sq p hp2).2.trans
        (mul_le_mul_of_nonneg_left hk4_le_k3 (by positivity))
    · positivity
  have htr_bd : (1 / 2 : ℝ) * gridNormSq N h (truncError N h k α um (Q - 1)) ≤
      (1 / 2 : ℝ) * C_τ ^ 2 * r₁ * k ^ 3 := by
    have htr := truncation_error_le N hN hk hα_pos hT hsol ht3 ht2_x1 ht2_x2 hx4 hxt2
      hM_t hM_tx hM_x (Q - 1) (by rwa [hQ_sub])
    change gridL2Norm N h (truncError N h k α um (Q - 1)) ≤ C_τ * (k ^ 2 + h ^ 2) at htr
    rw [← gridL2Norm_sq N hh_nn]
    have hsq := ((pow_le_pow_left₀ (gridL2Norm_nonneg _ _ _) htr 2).trans_eq
      (mul_pow _ _ 2)).trans (mul_le_mul_of_nonneg_left hk2h2 (sq_nonneg C_τ))
    have hle4 : C_τ ^ 2 * (r₁ * k ^ 4) ≤ C_τ ^ 2 * r₁ * k ^ 3 := by
      have := mul_le_mul_of_nonneg_left hk4_le_k3 (by positivity : 0 ≤ C_τ ^ 2 * r₁)
      linarith only [this]
    linarith only [hsq, hle4]
  have h2_drop : 0 ≤ (1 / (4 * k)) * gridNormSq N h ((2 : ℝ) • te (Q + 1) - e Q) :=
    mul_nonneg (by positivity) (gridNormSq_nonneg N hh_nn _)
  have hlhs_ge :
      (1 / (4 * k) - C_rhs) * gridNormSq N h (te (Q + 1)) +
        ((3 / 2 : ℝ) * (1 + δ) * (1 + γ₀ / 12) + γ₀ / 4) * gridGradNormSq N h (te (Q + 1)) ≤
      B_step * k ^ 3 := by
    have hE_eq : (1 / (4 * k)) * E₂ (Q - 1) =
        (1 / (4 * k)) * (gridNormSq N h (e Q) + gridNormSq N h ((2 : ℝ) • e Q - e (Q - 1))) := by
      dsimp only [E₂]; rw [hQ_sub1]
    have hSv1 := hSv_bd Q
    have hSv0 := hSv_bd (Q - 1)
    have hT1 := hT_bd Q le_rfl
    have hT0 := hT_bd (Q - 1) (by omega)
    have he1 := he_bd Q le_rfl
    have he0 := he_bd (Q - 1) (by omega)
    have hCrhs_mul :
        C_rhs * ((if Q < 2 then 0 else gridNormSq N h (te Q)) +
            (if Q - 1 < 2 then 0 else gridNormSq N h (te (Q - 1))) +
            gridNormSq N h (e Q) + gridNormSq N h (e (Q - 1))) ≤
          C_rhs * (10 + 2 * C_init ^ 2 * r₁) * k ^ 3 := by
      calc C_rhs * ((if Q < 2 then 0 else gridNormSq N h (te Q)) +
              (if Q - 1 < 2 then 0 else gridNormSq N h (te (Q - 1))) +
              gridNormSq N h (e Q) + gridNormSq N h (e (Q - 1)))
          ≤ C_rhs * (4 * k ^ 3 + 4 * k ^ 3 +
              (C_init ^ 2 * r₁ + 1) * k ^ 3 + (C_init ^ 2 * r₁ + 1) * k ^ 3) :=
            mul_le_mul_of_nonneg_left (by linarith only [hT1, hT0, he1, he0]) hC_rhs_nn
        _ = C_rhs * (10 + 2 * C_init ^ 2 * r₁) * k ^ 3 := by ring
    have hSv_mul :
        (1 + γ₀ / 12) * ((if Q < 2 then gridGradNormSq N h (e Q) else 0) +
            (if Q - 1 < 2 then gridGradNormSq N h (e (Q - 1)) else 0) / 2) ≤
          (3 / 2 : ℝ) * (1 + γ₀ / 12) * C_init ^ 2 * r₁ * k ^ 3 := by
      have hK : 0 ≤ 1 + γ₀ / 12 := by positivity
      calc (1 + γ₀ / 12) * ((if Q < 2 then gridGradNormSq N h (e Q) else 0) +
              (if Q - 1 < 2 then gridGradNormSq N h (e (Q - 1)) else 0) / 2)
          ≤ (1 + γ₀ / 12) * (C_init ^ 2 * r₁ * k ^ 3 + C_init ^ 2 * r₁ * k ^ 3 / 2) :=
            mul_le_mul_of_nonneg_left (by linarith only [hSv1, hSv0]) hK
        _ = (3 / 2 : ℝ) * (1 + γ₀ / 12) * C_init ^ 2 * r₁ * k ^ 3 := by ring
    have hB_eq : B_step * k ^ 3 =
        ((1 / 2 : ℝ) * K_gron * r₁) * k ^ 3 +
        (3 / 2 : ℝ) * (1 + γ₀ / 12) * C_init ^ 2 * r₁ * k ^ 3 +
        (1 / 2 : ℝ) * C_τ ^ 2 * r₁ * k ^ 3 +
        C_rhs * (10 + 2 * C_init ^ 2 * r₁) * k ^ 3 := by
      dsimp only [B_step, stepRhsBound, K_gron, C_rhs, C_τ, r₁, γ₀, δ]; ring
    change (1 / (4 * k)) * (gridNormSq N h (te (Q + 1)) - gridNormSq N h (e Q) +
        gridNormSq N h ((2 : ℝ) • te (Q + 1) - e Q) -
        gridNormSq N h ((2 : ℝ) • e Q - e (Q - 1))) +
      ((3 / 2 : ℝ) * (1 + δ) * (1 + γ₀ / 12) + γ₀ / 4) * gridGradNormSq N h (te (Q + 1)) -
      (1 + δ) * (1 + γ₀ / 12) * (G Q + (1 / 2 : ℝ) * G (Q - 1)) ≤
      C_rhs * (gridNormSq N h (te (Q + 1)) +
        (if Q < 2 then 0 else gridNormSq N h (te Q)) +
        (if Q - 1 < 2 then 0 else gridNormSq N h (te (Q - 1))) +
        gridNormSq N h (e Q) + gridNormSq N h (e (Q - 1))) +
      (1 + γ₀ / 12) * ((if Q < 2 then gridGradNormSq N h (e Q) else 0) +
        (if Q - 1 < 2 then gridGradNormSq N h (e (Q - 1)) else 0) / 2) +
      (1 / 2 : ℝ) * gridNormSq N h (truncError N h k α um (Q - 1)) at hest
    have hsplit1 : (1 / (4 * k)) * (gridNormSq N h (te (Q + 1)) - gridNormSq N h (e Q) +
        gridNormSq N h ((2 : ℝ) • te (Q + 1) - e Q) -
        gridNormSq N h ((2 : ℝ) • e Q - e (Q - 1))) =
        (1 / (4 * k)) * gridNormSq N h (te (Q + 1)) +
        (1 / (4 * k)) * gridNormSq N h ((2 : ℝ) • te (Q + 1) - e Q) -
        (1 / (4 * k)) * E₂ (Q - 1) := by
      rw [hE_eq]; ring
    have hsplit2 : C_rhs * (gridNormSq N h (te (Q + 1)) +
        (if Q < 2 then 0 else gridNormSq N h (te Q)) +
        (if Q - 1 < 2 then 0 else gridNormSq N h (te (Q - 1))) +
        gridNormSq N h (e Q) + gridNormSq N h (e (Q - 1))) =
        C_rhs * gridNormSq N h (te (Q + 1)) +
        C_rhs * ((if Q < 2 then 0 else gridNormSq N h (te Q)) +
          (if Q - 1 < 2 then 0 else gridNormSq N h (te (Q - 1))) +
          gridNormSq N h (e Q) + gridNormSq N h (e (Q - 1))) := by
      ring
    rw [hsplit1, hsplit2] at hest
    rw [hB_eq, sub_mul]
    linarith only [hest, hE_Phi_bd, h2_drop, hCrhs_mul, hSv_mul, htr_bd]
  change 24 * k * C_rhs + 2 * k ≤ 1 at hk_step
  change 12 * B_step * k ^ (1 / 8 : ℝ) ≤ 1 at hk_rhs
  have h16_le : 1 / (6 * k) ≤ 1 / (4 * k) - C_rhs := by
    have h12_eq : 24 * k * C_rhs = 2 * (12 * k * C_rhs) := by ring
    have h12 : 12 * k * C_rhs ≤ 1 := by
      linarith only [hk_step, h12_eq,
        show 0 ≤ 12 * k * C_rhs by positivity, show 0 ≤ 2 * k by positivity]
    have hCrhs_le : C_rhs ≤ 1 / (12 * k) := (le_div_iff₀ (by positivity : 0 < 12 * k)).mpr
      (by linarith only [h12, show C_rhs * (12 * k) = 12 * k * C_rhs by ring])
    have hdiff : 1 / (4 * k) - 1 / (6 * k) = 1 / (12 * k) := by field_simp [hk.ne']; ring
    linarith only [hCrhs_le, hdiff]
  have hk_14_18 : k ^ (1 / 4 : ℝ) ≤ k ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hk hk_le1 (by norm_num)
  have hte_l2_sq : gridNormSq N h (te (Q + 1)) ≤ 4 * k ^ (15 / 4 : ℝ) := by
    have hlead : (1 / (6 * k)) * gridNormSq N h (te (Q + 1)) ≤
        (1 / (4 * k) - C_rhs) * gridNormSq N h (te (Q + 1)) :=
      mul_le_mul_of_nonneg_right h16_le (gridNormSq_nonneg N hh_nn _)
    have hgrad_drop : 0 ≤ ((3 / 2 : ℝ) * (1 + δ) * (1 + γ₀ / 12) + γ₀ / 4) *
        gridGradNormSq N h (te (Q + 1)) :=
      mul_nonneg (by positivity) (gridGradNormSq_nonneg N hh_nn _)
    have h16_bd : (1 / (6 * k)) * gridNormSq N h (te (Q + 1)) ≤ B_step * k ^ 3 :=
      by linarith only [hlhs_ge, hlead, hgrad_drop]
    have hmul : gridNormSq N h (te (Q + 1)) ≤ 6 * B_step * k ^ 4 := by
      have h6 := mul_le_mul_of_nonneg_left h16_bd (by positivity : 0 ≤ 6 * k)
      rw [show 6 * k * ((1 / (6 * k)) * gridNormSq N h (te (Q + 1))) =
        gridNormSq N h (te (Q + 1)) by field_simp [hk.ne']] at h6
      linarith only [h6, show 6 * k * (B_step * k ^ 3) = 6 * B_step * k ^ 4 by ring]
    have hk4_eq : k ^ 4 = k ^ (1 / 4 : ℝ) * k ^ (15 / 4 : ℝ) := by
      rw [← Real.rpow_natCast k 4, ← Real.rpow_add hk]; norm_num
    have hcoeff : 6 * B_step * k ^ (1 / 4 : ℝ) ≤ 4 := by
      have h1 : 6 * B_step * k ^ (1 / 4 : ℝ) ≤ 6 * B_step * k ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left hk_14_18 (by positivity)
      linarith only [h1, hk_rhs]
    calc gridNormSq N h (te (Q + 1)) ≤ 6 * B_step * k ^ 4 := hmul
      _ = (6 * B_step * k ^ (1 / 4 : ℝ)) * k ^ (15 / 4 : ℝ) := by
          nth_rw 1 [hk4_eq]; ring
      _ ≤ 4 * k ^ (15 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hk.le _)
  have hte_l2 : gridL2Norm N h (te (Q + 1)) ≤ 2 * k ^ (15 / 8 : ℝ) := by
    have hsq : gridL2Norm N h (te (Q + 1)) ^ 2 ≤ (2 * k ^ (15 / 8 : ℝ)) ^ 2 := by
      rw [gridL2Norm_sq N hh_nn, mul_pow, ← Real.rpow_natCast (k ^ (15 / 8 : ℝ)) 2,
        ← Real.rpow_mul hk.le, show (15 / 8 : ℝ) * (2 : ℕ) = 15 / 4 by norm_num,
        show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact hte_l2_sq
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hte_grad : gridGradL2Norm N h (te (Q + 1)) ≤ (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ) := by
    have hgrad_drop : 0 ≤ (1 / (4 * k) - C_rhs) * gridNormSq N h (te (Q + 1)) :=
      mul_nonneg (le_trans (by positivity) h16_le) (gridNormSq_nonneg N hh_nn _)
    have h32_le : 3 / 2 ≤ (3 / 2 : ℝ) * (1 + δ) * (1 + γ₀ / 12) + γ₀ / 4 := by
      have h1 : 0 ≤ δ := hδ_pos.le
      have h2 : 0 ≤ γ₀ := hγ_pos.le
      nlinarith only [h1, h2]
    have h32_bd : (3 / 2 : ℝ) * gridGradNormSq N h (te (Q + 1)) ≤ B_step * k ^ 3 := by
      have := mul_le_mul_of_nonneg_right h32_le (gridGradNormSq_nonneg N hh_nn (te (Q + 1)))
      linarith only [hlhs_ge, hgrad_drop, this]
    have hsq_bd : gridGradNormSq N h (te (Q + 1)) ≤ (2 / 3 : ℝ) * B_step * k ^ 3 :=
      by linarith only [h32_bd]
    have hk3_eq : k ^ 3 = k ^ (1 / 4 : ℝ) * k ^ (11 / 4 : ℝ) := by
      rw [← Real.rpow_natCast k 3, ← Real.rpow_add hk]; norm_num
    have hcoeff : (2 / 3 : ℝ) * B_step * k ^ (1 / 4 : ℝ) ≤ 1 / 4 := by
      have h1 : (2 / 3 : ℝ) * B_step * k ^ (1 / 4 : ℝ) ≤ (2 / 3 : ℝ) * B_step * k ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left hk_14_18 (by positivity)
      linarith only [h1, hk_rhs]
    have hsq : gridGradL2Norm N h (te (Q + 1)) ^ 2 ≤ ((1 / 2 : ℝ) * k ^ (11 / 8 : ℝ)) ^ 2 := by
      rw [gridGradL2Norm_sq N hh_nn, mul_pow, ← Real.rpow_natCast (k ^ (11 / 8 : ℝ)) 2,
        ← Real.rpow_mul hk.le, show (11 / 8 : ℝ) * (2 : ℕ) = 11 / 4 by norm_num,
        show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
      calc gridGradNormSq N h (te (Q + 1)) ≤ (2 / 3 : ℝ) * B_step * k ^ 3 := hsq_bd
        _ = ((2 / 3 : ℝ) * B_step * k ^ (1 / 4 : ℝ)) * k ^ (11 / 4 : ℝ) := by
            nth_rw 1 [hk3_eq]; ring
        _ ≤ (1 / 4 : ℝ) * k ^ (11 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hk.le _)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have he_l2 : gridL2Norm N h (e (Q + 1)) ≤ k ^ (31 / 16 : ℝ) := by
    have hproj_eq : m_sol (Q + 1) = projUnitSphere (tilde_m (Q + 1)) := by
      have := ((isAlg22Step_def _ _ _ _ _ _ _ _).mp (hsteps (Q - 1) (by omega))).2
      rwa [hQ_sub] at this
    have hstab_l2 := proj_l2_stability N hN hC₂ hk hk_le1 hk_small hk_C₂
      (um (Q + 1)) (tilde_m (Q + 1)) (exact_traj_unit N hk hsol (Q + 1) hQT) hte_l2 hte_grad
    dsimp only at hstab_l2
    have h14_le : k ^ (1 / 4 : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_one hk.le hk_le1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hk_half : k ≤ 1 / 2 := hk_le13.trans (by norm_num)
    have h54_le : k ^ (5 / 4 : ℝ) ≤ 1 / 2 := by
      have h1 : k ^ (5 / 4 : ℝ) ≤ k := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hk hk_le1 (by norm_num : (1 : ℝ) ≤ 5 / 4)
      linarith only [h1, hk_half]
    have hterm2_nn : 0 ≤ (1 - k ^ (1 / 4 : ℝ)) * gridNormSq N h (te (Q + 1) - e (Q + 1)) :=
      mul_nonneg (sub_nonneg.mpr h14_le) (gridNormSq_nonneg N hh_nn _)
    have he_proj : (1 / 2 : ℝ) * gridNormSq N h (e (Q + 1)) ≤
        gridNormSq N h (te (Q + 1)) := by
      have hle : (1 / 2 : ℝ) * gridNormSq N h (e (Q + 1)) ≤
          (1 - k ^ (5 / 4 : ℝ)) * gridNormSq N h (e (Q + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith only [h54_le]) (gridNormSq_nonneg N hh_nn _)
      have heq_e : um (Q + 1) - projUnitSphere (tilde_m (Q + 1)) = e (Q + 1) := by
        dsimp only [e]; rw [hproj_eq]
      rw [heq_e] at hstab_l2
      change (1 - k ^ (5 / 4 : ℝ)) * gridNormSq N h (e (Q + 1)) +
          (1 - k ^ (1 / 4 : ℝ)) * gridNormSq N h (te (Q + 1) - e (Q + 1)) ≤
        gridNormSq N h (te (Q + 1)) at hstab_l2
      linarith only [hle, hstab_l2, hterm2_nn]
    have h16_bd : (1 / (6 * k)) * gridNormSq N h (te (Q + 1)) ≤ B_step * k ^ 3 := by
      have hlead : (1 / (6 * k)) * gridNormSq N h (te (Q + 1)) ≤
          (1 / (4 * k) - C_rhs) * gridNormSq N h (te (Q + 1)) :=
        mul_le_mul_of_nonneg_right h16_le (gridNormSq_nonneg N hh_nn _)
      have hgrad_drop : 0 ≤ ((3 / 2 : ℝ) * (1 + δ) * (1 + γ₀ / 12) + γ₀ / 4) *
          gridGradNormSq N h (te (Q + 1)) :=
        mul_nonneg (by positivity) (gridGradNormSq_nonneg N hh_nn _)
      linarith only [hlhs_ge, hlead, hgrad_drop]
    have he_k4 : gridNormSq N h (e (Q + 1)) ≤ 12 * B_step * k ^ 4 := by
      have h12 := mul_le_mul_of_nonneg_left h16_bd (by positivity : 0 ≤ 12 * k)
      rw [show 12 * k * ((1 / (6 * k)) * gridNormSq N h (te (Q + 1))) =
        2 * gridNormSq N h (te (Q + 1)) by field_simp [hk.ne']; ring] at h12
      linarith only [h12, he_proj, show 12 * k * (B_step * k ^ 3) = 12 * B_step * k ^ 4 by ring]
    have hk4_eq : k ^ 4 = k ^ (1 / 8 : ℝ) * k ^ (31 / 8 : ℝ) := by
      rw [← Real.rpow_natCast k 4, ← Real.rpow_add hk]; norm_num
    have hsq : gridL2Norm N h (e (Q + 1)) ^ 2 ≤ (k ^ (31 / 16 : ℝ)) ^ 2 := by
      rw [gridL2Norm_sq N hh_nn, ← Real.rpow_natCast (k ^ (31 / 16 : ℝ)) 2,
        ← Real.rpow_mul hk.le, show (31 / 16 : ℝ) * (2 : ℕ) = 31 / 8 by norm_num]
      calc gridNormSq N h (e (Q + 1)) ≤ 12 * B_step * k ^ 4 := he_k4
        _ = (12 * B_step * k ^ (1 / 8 : ℝ)) * k ^ (31 / 8 : ℝ) := by
            nth_rw 1 [hk4_eq]; ring
        _ ≤ 1 * k ^ (31 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right hk_rhs (Real.rpow_nonneg hk.le _)
        _ = k ^ (31 / 8 : ℝ) := one_mul _
    exact le_of_pow_le_pow_left₀ two_ne_zero (Real.rpow_nonneg hk.le _) hsq
  exact ⟨hte_l2, hte_grad, he_l2⟩

end InductiveStep

end Papers.arxiv_2111_07537
