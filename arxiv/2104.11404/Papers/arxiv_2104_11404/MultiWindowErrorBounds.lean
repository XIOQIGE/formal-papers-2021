module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Matthew Copeland, Siu Wun Cheung,
   Kevin Huynh, Youngsoo Choi, "Reduced order models for Lagrangian hydrodynamics",
   arXiv:2104.11404, https://arxiv.org/abs/2104.11404, DOI:
   https://doi.org/10.1016/j.cma.2021.114259. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11404.SemidiscreteAposterioriBound
public import Papers.arxiv_2104_11404.SemidiscreteAprioriBound

import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Multi-Window Semidiscrete Error Stacking and Joint Non-Vacuity Witness

Formalization of the multi-window error stacking remark (`pap_rev.tex`, lines 1494–1497) and a
joint intended-domain non-vacuity witness on `Fin 2` for Sections 5.1–5.2 of Dylan Matthew
Copeland, Siu Wun Cheung, Kevin Huynh, and Youngsoo Choi, *Reduced order models for Lagrangian
hydrodynamics* (`arXiv:2104.11404`), proved under standard Lean axioms.

## Main declarations and source correspondence

- **Multi-window error stacking (`pap_rev.tex`, lines 1494–1497)**: `multiwindow_error_stacking`,
  `multiwindow_apriori_error_bound`, `multiwindow_aposteriori_error_bound`.
- **Joint intended-domain non-vacuity witness (`Fin 2`)**:
  `exists_semidiscrete_error_bounds_witness_fin_two`.

## Formalization notes

None (uses the repaired a-posteriori bound from `SemidiscreteAposterioriBound.lean`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2104_11404

/-! ### 1. Multi-Window Error Stacking (`pap_rev.tex`, lines 1494–1497) -/

section MultiWindow

variable {N_V N_E n_v n_e n_x : ℕ}

private theorem hasDerivAt_pi_local {n : ℕ} {f : ℝ → Fin n → ℝ} {df : Fin n → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun τ ↦ f τ i) (df i) t) : HasDerivAt f df t := by
  simpa using (hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt).hasDerivAt

private theorem one_le_prod_range {α : ℕ → ℝ} {m : ℕ} (hα : ∀ w < m, 1 ≤ α w) :
    1 ≤ ∏ w ∈ Finset.range m, α w := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    exact one_le_mul_of_one_le_of_one_le
      (ih fun w hw ↦ hα w (Nat.lt_succ_of_lt hw)) (hα n (Nat.lt_succ_self n))

private theorem multiwindow_nat_stacking (E α B : ℕ → ℝ) (k : ℕ)
    (hα : ∀ w < k, 1 ≤ α w) (hB : ∀ w < k, 0 ≤ B w)
    (hStep : ∀ w < k, E (w + 1) ≤ α w * (E w + B w)) :
    E k ≤ (∏ w ∈ Finset.range k, α w) * (E 0 + ∑ w ∈ Finset.range k, B w) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hα_m : 1 ≤ α m := hα m (Nat.lt_succ_self m)
    have hB_m : 0 ≤ B m := hB m (Nat.lt_succ_self m)
    have hP_ge_one : 1 ≤ ∏ w ∈ Finset.range m, α w :=
      one_le_prod_range fun w hw ↦ hα w (Nat.lt_succ_of_lt hw)
    have hBm_le : B m ≤ (∏ w ∈ Finset.range m, α w) * B m := by
      simpa using mul_le_mul_of_nonneg_right hP_ge_one hB_m
    have hIH := ih (fun w hw ↦ hα w (Nat.lt_succ_of_lt hw))
      (fun w hw ↦ hB w (Nat.lt_succ_of_lt hw)) (fun w hw ↦ hStep w (Nat.lt_succ_of_lt hw))
    calc E (m + 1) ≤ α m * (E m + B m) := hStep m (Nat.lt_succ_self m)
      _ ≤ α m * ((∏ w ∈ Finset.range m, α w) * (E 0 + ∑ w ∈ Finset.range m, B w) +
            (∏ w ∈ Finset.range m, α w) * B m) :=
          mul_le_mul_of_nonneg_left (add_le_add hIH hBm_le) (zero_le_one.trans hα_m)
      _ = (∏ w ∈ Finset.range m, α w) * α m * (E 0 + (∑ w ∈ Finset.range m, B w + B m)) := by ring

/-- **Multi-window error stacking recurrence (`pap_rev.tex`, lines 1494–1497)**: if on each time
window `[T_w, T_{w+1}]` (`w < k`) the error satisfies `E(T_{w+1}) ≤ α_w (E(T_w) + B_w)` with
`α_w ≥ 1` and `B_w ≥ 0`, then at `T_k` the global error is bounded by
`E(T_k) ≤ (∏_{w < k} α_w) (E(T_0) + ∑_{w < k} B_w)`. -/
theorem multiwindow_error_stacking {E : ℝ → ℝ} {T : ℕ → ℝ} {α B : ℕ → ℝ} (k : ℕ)
    (hα : ∀ w < k, 1 ≤ α w) (hB : ∀ w < k, 0 ≤ B w)
    (hStep : ∀ w < k, E (T (w + 1)) ≤ α w * (E (T w) + B w)) :
    E (T k) ≤ (∏ w ∈ Finset.range k, α w) * (E (T 0) + ∑ w ∈ Finset.range k, B w) :=
  multiwindow_nat_stacking (fun w ↦ E (T w)) α B k hα hB hStep

/-- Multi-window a-priori error stacking bound across `k` sequential local reduced-order bases
on `[T_w, T_{w+1}]` with continuous state handoff across window boundaries. -/
theorem multiwindow_apriori_error_bound
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {K₁ K₂ : ℝ} (hLip : ForceLipCondition M_V M_E F K₁ K₂)
    (vOS : ℕ → Fin N_V → ℝ) (eOS : ℕ → Fin N_E → ℝ) (xOS : ℕ → Fin N_V → ℝ)
    (Φ_v : ℕ → Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : ℕ → Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : ℕ → Matrix (Fin N_V) (Fin n_x) ℝ)
    (hΦv : ∀ w, Function.Injective (Φ_v w).mulVec) (hΦe : ∀ w, Function.Injective (Φ_e w).mulVec)
    (hΦx : ∀ w, Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) (Φ_x w))
    (P₁ : ℕ → Matrix (Fin N_V) (Fin N_V) ℝ) (P₂ : ℕ → Matrix (Fin N_E) (Fin N_E) ℝ)
    (v : ℝ → Fin N_V → ℝ) (e : ℝ → Fin N_E → ℝ) (x : ℝ → Fin N_V → ℝ)
    (vHat : ℕ → ℝ → Fin n_v → ℝ) (eHat : ℕ → ℝ → Fin n_e → ℝ) (xHat : ℕ → ℝ → Fin n_x → ℝ)
    (T : ℕ → ℝ) (k : ℕ) (hT_mono : ∀ w < k, T w ≤ T (w + 1))
    (hFOM : ∀ w < k, IsSemidiscreteFOMSol M_V M_E F v e x (Set.Icc (T w) (T (w + 1))))
    (hROM : ∀ w < k, IsSemidiscreteROMHRSol M_V M_E F (vOS w) (eOS w) (xOS w)
      (Φ_v w) (Φ_e w) (Φ_x w) (P₁ w) (P₂ w) (vHat w) (eHat w) (xHat w)
      (Set.Icc (T w) (T (w + 1))))
    (hHandoff : ∀ w < k,
      fullNorm M_V M_E (contApproxError v e x (vOS (w + 1)) (eOS (w + 1)) (xOS (w + 1))
        (Φ_v (w + 1)) (Φ_e (w + 1)) (Φ_x (w + 1)) (vHat (w + 1)) (eHat (w + 1))
        (xHat (w + 1)) (T (w + 1))) ≤
      fullNorm M_V M_E (contApproxError v e x (vOS w) (eOS w) (xOS w)
        (Φ_v w) (Φ_e w) (Φ_x w) (vHat w) (eHat w) (xHat w) (T (w + 1)))) :
    let E : ℕ → ℝ := fun w ↦ fullNorm M_V M_E
      (contApproxError v e x (vOS w) (eOS w) (xOS w) (Φ_v w) (Φ_e w) (Φ_x w)
        (vHat w) (eHat w) (xHat w) (T w))
    let α : ℕ → ℝ := fun w ↦ Real.sqrt 3 *
      Real.exp (Real.sqrt 3 * aprioriErrorConst M_V M_E (P₁ w) (P₂ w) K₁ K₂ * (T (w + 1) - T w))
    let B : ℕ → ℝ := fun w ↦
      sSup ((fun s ↦ fullNorm M_V M_E (projError M_V M_E (vOS w) (eOS w) (xOS w)
        (Φ_v w) (Φ_e w) (Φ_x w) (v s) (e s) (x s))) '' Set.Icc (T w) (T (w + 1))) +
      ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
        (∫ s in T w..T (w + 1), Matrix.qNorm 1 ((1 - P₁ w) *ᵥ forceOne F (v s) (e s) (x s))) +
      ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
        (∫ s in T w..T (w + 1), Matrix.qNorm 1 ((1 - P₂ w) *ᵥ forceTv F (v s) (e s) (x s)))
    E k ≤ (∏ w ∈ Finset.range k, α w) * (E 0 + ∑ w ∈ Finset.range k, B w) := by
  intro E α B
  refine multiwindow_nat_stacking E α B k ?_ ?_ ?_
  · intro w hw
    have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hexp : 1 ≤ Real.exp (Real.sqrt 3 * aprioriErrorConst M_V M_E (P₁ w) (P₂ w) K₁ K₂ *
        (T (w + 1) - T w)) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 3)
        (aprioriErrorConst_nonneg M_V M_E (P₁ w) (P₂ w) K₁ K₂)) (sub_nonneg.mpr (hT_mono w hw)))
    nlinarith
  · intro w hw
    obtain ⟨hvC, heC, hxC, _, _, _⟩ := continuousOn_fom_rom_states (hFOM w hw) (hROM w hw)
    have hθC := continuousOn_fullNorm_projError (M_V := M_V) (M_E := M_E)
      (vOS w) (eOS w) (xOS w) (Φ_v w) (Φ_e w) (Φ_x w) hvC heC hxC
    have hS_nn : 0 ≤ sSup ((fun s ↦ fullNorm M_V M_E (projError M_V M_E (vOS w) (eOS w) (xOS w)
        (Φ_v w) (Φ_e w) (Φ_x w) (v s) (e s) (x s))) '' Set.Icc (T w) (T (w + 1))) :=
      (fullNorm_nonneg M_V M_E _).trans (le_csSup
        (isCompact_Icc.image_of_continuousOn hθC).bddAbove ⟨T w, ⟨le_rfl, hT_mono w hw⟩, rfl⟩)
    have h1_nn : 0 ≤ ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
        (∫ s in T w..T (w + 1), Matrix.qNorm 1 ((1 - P₁ w) *ᵥ forceOne F (v s) (e s) (x s))) :=
      mul_nonneg (norm_nonneg _)
        (intervalIntegral.integral_nonneg (hT_mono w hw) fun _ _ ↦ Matrix.qNorm_nonneg 1 _)
    have h2_nn : 0 ≤ ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
        (∫ s in T w..T (w + 1), Matrix.qNorm 1 ((1 - P₂ w) *ᵥ forceTv F (v s) (e s) (x s))) :=
      mul_nonneg (norm_nonneg _)
        (intervalIntegral.integral_nonneg (hT_mono w hw) fun _ _ ↦ Matrix.qNorm_nonneg 1 _)
    exact add_nonneg (add_nonneg hS_nn h1_nn) h2_nn
  · intro w hw
    have hwin := apriori_semidiscrete_error_bound_shifted hMV hME hLip (hΦv w) (hΦe w) (hΦx w)
      (hFOM w hw) (hROM w hw) ⟨hT_mono w hw, le_rfl⟩
    dsimp only at hwin
    have hinit := initMismatch_fullNorm_le_contApproxError hMV hME (vOS w) (eOS w) (xOS w)
      (hΦv w) (hΦe w) (hΦx w) v e x (vHat w) (eHat w) (xHat w) (T w)
    refine (hHandoff w hw).trans (hwin.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    dsimp only [E, B]; linarith

/-- Multi-window repaired a-posteriori error stacking bound across `k` sequential local
reduced-order bases on `[T_w, T_{w+1}]`. -/
theorem multiwindow_aposteriori_error_bound
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {K₁ K₂ : ℝ} (hLip : ForceLipCondition M_V M_E F K₁ K₂)
    (vOS : ℕ → Fin N_V → ℝ) (eOS : ℕ → Fin N_E → ℝ) (xOS : ℕ → Fin N_V → ℝ)
    (Φ_v : ℕ → Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : ℕ → Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : ℕ → Matrix (Fin N_V) (Fin n_x) ℝ)
    (P₁ : ℕ → Matrix (Fin N_V) (Fin N_V) ℝ) (P₂ : ℕ → Matrix (Fin N_E) (Fin N_E) ℝ)
    (v : ℝ → Fin N_V → ℝ) (e : ℝ → Fin N_E → ℝ) (x : ℝ → Fin N_V → ℝ)
    (vHat : ℕ → ℝ → Fin n_v → ℝ) (eHat : ℕ → ℝ → Fin n_e → ℝ) (xHat : ℕ → ℝ → Fin n_x → ℝ)
    (T : ℕ → ℝ) (k : ℕ) (hT_mono : ∀ w < k, T w ≤ T (w + 1))
    (hFOM : ∀ w < k, IsSemidiscreteFOMSol M_V M_E F v e x (Set.Icc (T w) (T (w + 1))))
    (hROM : ∀ w < k, IsSemidiscreteROMHRSol M_V M_E F (vOS w) (eOS w) (xOS w)
      (Φ_v w) (Φ_e w) (Φ_x w) (P₁ w) (P₂ w) (vHat w) (eHat w) (xHat w)
      (Set.Icc (T w) (T (w + 1))))
    (hHandoff : ∀ w < k,
      fullNorm M_V M_E (contApproxError v e x (vOS (w + 1)) (eOS (w + 1)) (xOS (w + 1))
        (Φ_v (w + 1)) (Φ_e (w + 1)) (Φ_x (w + 1)) (vHat (w + 1)) (eHat (w + 1))
        (xHat (w + 1)) (T (w + 1))) ≤
      fullNorm M_V M_E (contApproxError v e x (vOS w) (eOS w) (xOS w)
        (Φ_v w) (Φ_e w) (Φ_x w) (vHat w) (eHat w) (xHat w) (T (w + 1)))) :
    let E : ℕ → ℝ := fun w ↦ fullNorm M_V M_E
      (contApproxError v e x (vOS w) (eOS w) (xOS w) (Φ_v w) (Φ_e w) (Φ_x w)
        (vHat w) (eHat w) (xHat w) (T w))
    let α : ℕ → ℝ := fun w ↦ Real.sqrt 3 *
      Real.exp (Real.sqrt 3 * aposterioriErrorConst M_V M_E K₁ K₂ * (T (w + 1) - T w))
    let B : ℕ → ℝ := fun w ↦
      ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
        (∫ s in T w..T (w + 1), Matrix.qNorm 1
          ((1 - M_V * Φ_v w * (galReducedMass M_V (Φ_v w))⁻¹ * (Φ_v w)ᵀ * P₁ w) *ᵥ
            forceOne F (liftedField (vOS w) (Φ_v w) (vHat w s))
              (liftedField (eOS w) (Φ_e w) (eHat w s))
              (liftedField (xOS w) (Φ_x w) (xHat w s)))) +
      ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
        (∫ s in T w..T (w + 1), Matrix.qNorm 1
          ((1 - M_E * Φ_e w * (galReducedMass M_E (Φ_e w))⁻¹ * (Φ_e w)ᵀ * P₂ w) *ᵥ
            forceTv F (liftedField (vOS w) (Φ_v w) (vHat w s))
              (liftedField (eOS w) (Φ_e w) (eHat w s))
              (liftedField (xOS w) (Φ_x w) (xHat w s)))) +
      (∫ s in T w..T (w + 1),
        Matrix.qNorm 1 ((1 - Φ_x w * (Φ_x w)ᵀ) *ᵥ liftedField (vOS w) (Φ_v w) (vHat w s)))
    E k ≤ (∏ w ∈ Finset.range k, α w) * (E 0 + ∑ w ∈ Finset.range k, B w) := by
  intro E α B
  refine multiwindow_nat_stacking E α B k ?_ ?_ ?_
  · intro w hw
    have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hexp : 1 ≤ Real.exp (Real.sqrt 3 * aposterioriErrorConst M_V M_E K₁ K₂ *
        (T (w + 1) - T w)) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 3)
        (aposterioriErrorConst_nonneg M_V M_E K₁ K₂)) (sub_nonneg.mpr (hT_mono w hw)))
    nlinarith
  · intro w hw
    have h1_nn : 0 ≤ ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
        (∫ s in T w..T (w + 1), Matrix.qNorm 1
          ((1 - M_V * Φ_v w * (galReducedMass M_V (Φ_v w))⁻¹ * (Φ_v w)ᵀ * P₁ w) *ᵥ
            forceOne F (liftedField (vOS w) (Φ_v w) (vHat w s))
              (liftedField (eOS w) (Φ_e w) (eHat w s))
              (liftedField (xOS w) (Φ_x w) (xHat w s)))) :=
      mul_nonneg (norm_nonneg _)
        (intervalIntegral.integral_nonneg (hT_mono w hw) fun _ _ ↦ Matrix.qNorm_nonneg 1 _)
    have h2_nn : 0 ≤ ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
        (∫ s in T w..T (w + 1), Matrix.qNorm 1
          ((1 - M_E * Φ_e w * (galReducedMass M_E (Φ_e w))⁻¹ * (Φ_e w)ᵀ * P₂ w) *ᵥ
            forceTv F (liftedField (vOS w) (Φ_v w) (vHat w s))
              (liftedField (eOS w) (Φ_e w) (eHat w s))
              (liftedField (xOS w) (Φ_x w) (xHat w s)))) :=
      mul_nonneg (norm_nonneg _)
        (intervalIntegral.integral_nonneg (hT_mono w hw) fun _ _ ↦ Matrix.qNorm_nonneg 1 _)
    have h3_nn : 0 ≤ ∫ s in T w..T (w + 1),
        Matrix.qNorm 1 ((1 - Φ_x w * (Φ_x w)ᵀ) *ᵥ liftedField (vOS w) (Φ_v w) (vHat w s)) :=
      intervalIntegral.integral_nonneg (hT_mono w hw) fun _ _ ↦ Matrix.qNorm_nonneg 1 _
    exact add_nonneg (add_nonneg h1_nn h2_nn) h3_nn
  · intro w hw
    have hwin := aposteriori_semidiscrete_error_bound_shifted hMV hME hLip
      (hFOM w hw) (hROM w hw) ⟨hT_mono w hw, le_rfl⟩
    dsimp only at hwin
    refine (hHandoff w hw).trans (hwin.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    dsimp only [E, B]; linarith

end MultiWindow

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness (`Fin 2`) -/

/-- Joint non-vacuity witness on `Fin 2` with non-identity SPD mass matrices `M_V ≠ 1, M_E ≠ 1`,
nontrivial Lipschitz force `F ≠ 0`, orthonormal bases `Φ_v, Φ_e, Φ_x`, DEIM oblique projectors
`P₁ ≠ 1, P₂ ≠ 1`, and time-varying FOM and ROM-HR trajectories on `[0, 1]` with strictly positive
approximation error at `t = 1`, simultaneously satisfying all hypotheses of
`apriori_semidiscrete_error_bound` and `aposteriori_semidiscrete_error_bound_repaired`. -/
theorem exists_semidiscrete_error_bounds_witness_fin_two :
    ∃ (M_V M_E : Matrix (Fin 2) (Fin 2) ℝ)
      (F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (vOS eOS xOS : Fin 2 → ℝ)
      (Φ_v Φ_e Φ_x U₁ U₂ Z₁ Z₂ : Matrix (Fin 2) (Fin 1) ℝ)
      (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ)
      (v e x : ℝ → Fin 2 → ℝ)
      (vHat eHat xHat : ℝ → Fin 1 → ℝ),
      M_V.PosDef ∧ M_V ≠ 1 ∧ M_E.PosDef ∧ M_E ≠ 1 ∧ F ≠ 0 ∧
      Function.Injective Φ_v.mulVec ∧ Function.Injective Φ_e.mulVec ∧
      Matrix.IsQOrthonormal 1 Φ_x ∧
      P₁ = deimObliqProj U₁ Z₁ ∧ P₁ ≠ 1 ∧
      P₂ = deimObliqProj U₂ Z₂ ∧ P₂ ≠ 1 ∧
      ForceLipCondition M_V M_E F 1 1 ∧
      IsSemidiscreteFOMSol M_V M_E F v e x (Set.Icc 0 1) ∧
      IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ vHat eHat xHat (Set.Icc 0 1) ∧
      0 < fullNorm M_V M_E (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat 1) := by
  let M_V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  let M_E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 5]
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ _ _ ↦ Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let vOS : Fin 2 → ℝ := ![1, 2]
  let eOS : Fin 2 → ℝ := ![0, 1]
  let xOS : Fin 2 → ℝ := ![0, 0]
  let Φ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let U₁ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
  let U₂ : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
  let Z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.deimSelectionMatrix (fun _ : Fin 1 ↦ (0 : Fin 2))
  let P₁ : Matrix (Fin 2) (Fin 2) ℝ := deimObliqProj U₁ Z
  let P₂ : Matrix (Fin 2) (Fin 2) ℝ := deimObliqProj U₂ Z
  let v : ℝ → Fin 2 → ℝ := fun t ↦ ![1, 2 - t / 3]
  let e : ℝ → Fin 2 → ℝ := fun t ↦ ![t / 2 - t ^ 2 / 24, 1]
  let x : ℝ → Fin 2 → ℝ := fun t ↦ ![t, 2 * t - t ^ 2 / 6]
  let vHat : ℝ → Fin 1 → ℝ := fun _ ↦ ![0]
  let eHat : ℝ → Fin 1 → ℝ := fun t ↦ ![t / 2]
  let xHat : ℝ → Fin 1 → ℝ := fun t ↦ ![t]
  have hF1 : ∀ u y z, forceOne F u y z = ![0, 1] := fun u y z ↦ by
    ext i; fin_cases i <;> simp [F, forceOne_apply, Matrix.mulVec, dotProduct]
  have hF2 : ∀ u y z, forceTv F u y z = ![u 1, 0] := fun u y z ↦ by
    ext i; fin_cases i <;> simp [F, forceTv_apply, Matrix.mulVec, dotProduct]
  have hMV_pd : M_V.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hME_pd : M_E.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hΦ : Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Φ := by
    rw [Matrix.isQOrthonormal_def]; ext i j; fin_cases i; fin_cases j; simp [Φ, Matrix.mul_apply]
  have h1pinv : (1 : Matrix (Fin 1) (Fin 1) ℝ).pinv = 1 := by
    have hi : Function.Injective (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec := fun a b h ↦ by
      simpa only [Matrix.one_mulVec] using h
    rw [Matrix.pinv_eq_of_mulVec_injective hi]; simp
  have hP1 : P₁ = !![1, 0; 1, 0] := by
    have hZ : Zᵀ * U₁ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [Z, U₁, Matrix.transpose_deimSelectionMatrix_mul]
    change deimObliqProj U₁ Z = _; rw [deimObliqProj_def, hZ, h1pinv, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₁, Z, Matrix.mul_apply]
  have hP2 : P₂ = !![1, 0; -1, 0] := by
    have hZ : Zᵀ * U₂ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [Z, U₂, Matrix.transpose_deimSelectionMatrix_mul]
    change deimObliqProj U₂ Z = _; rw [deimObliqProj_def, hZ, h1pinv, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₂, Z, Matrix.mul_apply]
  have hMV_inv : (galReducedMass M_V Φ)⁻¹ = !![1 / 2] :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i; fin_cases j; simp [galReducedMass_def, M_V, Φ, Matrix.mul_apply]
  have hME_inv : (galReducedMass M_E Φ)⁻¹ = !![1 / 4] :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i; fin_cases j; simp [galReducedMass_def, M_E, Φ, Matrix.mul_apply]
  refine ⟨M_V, M_E, F, vOS, eOS, xOS, Φ, Φ, Φ, U₁, U₂, Z, Z, P₁, P₂,
    v, e, x, vHat, eHat, xHat, hMV_pd,
    fun h ↦ by have h0 := congrFun (congrFun h 0) 0; norm_num [M_V] at h0, hME_pd,
    fun h ↦ by have h0 := congrFun (congrFun h 0) 0; norm_num [M_E] at h0,
    fun h ↦ by
      have h0 := congrFun (congrFun (congrFun (congrFun (congrFun h 0) 0) 0) 1) 0
      simp [F] at h0,
    hΦ.mulVec_injective, hΦ.mulVec_injective, hΦ, rfl,
    fun h ↦ by have h0 := congrFun (congrFun (hP1.symm.trans h) 1) 1; norm_num at h0, rfl,
    fun h ↦ by have h0 := congrFun (congrFun (hP2.symm.trans h) 1) 1; norm_num at h0,
    ?_, ?_, ?_, ?_⟩
  · rw [forceLipCondition_iff]
    refine ⟨zero_lt_one, zero_lt_one, fun w w' ↦ ⟨?_, ?_⟩⟩
    · simp only [hF1, sub_self, Matrix.qNorm_zero, one_mul, fullNorm_nonneg M_V M_E _]
    · have h1 := (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).posSemidef
      have hq0 := Matrix.qNorm_nonneg (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (forceTv F w.1 w.2.1 w.2.2 - forceTv F w'.1 w'.2.1 w'.2.2)
      rw [one_mul]
      refine (sq_le_sq₀ hq0 (fullNorm_nonneg M_V M_E _)).mp ?_
      rw [Matrix.qNorm_sq h1, fullNorm_sq hMV_pd.posSemidef hME_pd.posSemidef,
        fullNormSq_eq_sum, Matrix.qNormSq_one, Matrix.qNormSq_def M_V, Matrix.qInner_def,
        dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [hF2, M_V, Matrix.mulVec_diagonal, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
      nlinarith [sq_nonneg (w.1 0 - w'.1 0), sq_nonneg (w.1 1 - w'.1 1),
        sq_nonneg (w.2.2 0 - w'.2.2 0), sq_nonneg (w.2.2 1 - w'.2.2 1),
        Matrix.qNormSq_nonneg hME_pd.posSemidef (w.2.1 - w'.2.1)]
  · rw [isSemidiscreteFOMSol_iff]; intro t _
    have hMinvV : M_V⁻¹ = Matrix.diagonal ![1 / 2, 1 / 3] :=
      Matrix.inv_eq_right_inv <| by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M_V, Matrix.mul_apply]
    have hMinvE : M_E⁻¹ = Matrix.diagonal ![1 / 4, 1 / 5] :=
      Matrix.inv_eq_right_inv <| by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M_E, Matrix.mul_apply]
    have hv_rhs : -(M_V⁻¹ *ᵥ forceOne F (v t) (e t) (x t)) = ![0, -(1 / 3)] := by
      rw [hF1]; ext i; fin_cases i <;> simp [hMinvV, Matrix.mulVec, dotProduct]
    have he_rhs : M_E⁻¹ *ᵥ forceTv F (v t) (e t) (x t) = ![(2 - t / 3) / 4, 0] := by
      rw [hF2]; ext i; fin_cases i <;> simp [hMinvE, v, Matrix.mulVec, dotProduct]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hv_rhs]; refine hasDerivAt_pi_local fun i ↦ ?_; fin_cases i
      · simpa [v] using hasDerivAt_const t (1 : ℝ)
      · simpa [v] using (hasDerivAt_const t (2 : ℝ)).fun_sub ((hasDerivAt_id' t).div_const 3)
    · rw [he_rhs]; refine hasDerivAt_pi_local fun i ↦ ?_; fin_cases i
      · have hd := ((hasDerivAt_id' t).div_const 2).fun_sub ((hasDerivAt_pow 2 t).div_const 24)
        simpa [e] using hd.congr_deriv (by ring)
      · simpa [e] using hasDerivAt_const t (1 : ℝ)
    · refine hasDerivAt_pi_local fun i ↦ ?_; fin_cases i
      · simpa [x, v] using hasDerivAt_id' t
      · have hd := ((hasDerivAt_id' t).const_mul 2).fun_sub ((hasDerivAt_pow 2 t).div_const 6)
        simpa [x, v] using hd.congr_deriv (by ring)
  · rw [isSemidiscreteROMHRSol_iff]; intro t _
    have hv_rhs : -((galReducedMass M_V Φ)⁻¹ *ᵥ (Φᵀ *ᵥ (P₁ *ᵥ
        forceOne F (liftedField vOS Φ (vHat t)) (liftedField eOS Φ (eHat t))
          (liftedField xOS Φ (xHat t))))) = ![0] := by
      rw [hF1]; ext i; fin_cases i
      simp [hMV_inv, hP1, Φ, dotProduct]
    have he_rhs : (galReducedMass M_E Φ)⁻¹ *ᵥ (Φᵀ *ᵥ (P₂ *ᵥ
        forceTv F (liftedField vOS Φ (vHat t)) (liftedField eOS Φ (eHat t))
          (liftedField xOS Φ (xHat t)))) = ![1 / 2] := by
      rw [hF2]; ext i; fin_cases i
      simp [hME_inv, hP2, Φ, vOS, vHat, liftedField_def, Matrix.mulVec, dotProduct]
      norm_num
    have hx_rhs : Φᵀ *ᵥ liftedField vOS Φ (vHat t) = ![1] := by
      ext i; fin_cases i; simp [Φ, vOS, vHat, liftedField_def, Matrix.mulVec, dotProduct]
    refine ⟨?_, ?_, ?_⟩
    · rw [hv_rhs]; refine hasDerivAt_pi_local fun i ↦ ?_; fin_cases i; exact hasDerivAt_const t 0
    · rw [he_rhs]; refine hasDerivAt_pi_local fun i ↦ ?_; fin_cases i
      simpa [eHat] using (hasDerivAt_id' t).div_const 2
    · rw [hx_rhs]; refine hasDerivAt_pi_local fun i ↦ ?_; fin_cases i
      simpa [xHat] using hasDerivAt_id' t
  · rw [fullNorm_def, Real.sqrt_pos, fullNormSq_eq_sum]
    have h1_psd := (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).posSemidef
    have hv_sq : Matrix.qNormSq M_V
        (contApproxError v e x vOS eOS xOS Φ Φ Φ vHat eHat xHat 1).1 = 1 / 3 := by
      rw [Matrix.qNormSq_def, Matrix.qInner_def, dotProduct, Fin.sum_univ_two]
      simp [contApproxError_fst, liftedField_def, M_V, v, vOS, vHat, Φ,
        Matrix.mulVec, dotProduct]
    linarith [Matrix.qNormSq_nonneg hME_pd.posSemidef
        (contApproxError v e x vOS eOS xOS Φ Φ Φ vHat eHat xHat 1).2.1,
      Matrix.qNormSq_nonneg h1_psd
        (contApproxError v e x vOS eOS xOS Φ Φ Φ vHat eHat xHat 1).2.2]

end Papers.arxiv_2104_11404
