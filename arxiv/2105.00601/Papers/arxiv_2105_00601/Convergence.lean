module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Gute, Xingjie Helen Li, "Maximum
   Principle Preserving Finite Difference Scheme for 1-D Nonlocal-to-Local Diffusion Problems",
   arXiv:2105.00601, https://arxiv.org/abs/2105.00601. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00601.Consistency
public import Papers.arxiv_2105_00601.Stability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global Convergence Analysis of the QNL Finite-Difference Scheme

Formalization of Section 5 (``, `\eqref{Conv}`–`\eqref{Conv5}`) of
Amanda Gute and Xingjie Helen Li, *Maximum Principle Preserving Finite Difference Scheme for 1-D
Nonlocal-to-Local Diffusion Problems* (`arXiv:2105.00601`, 2021-05-02 snapshot):

- **Global Error Estimate (`O(Δx + Δt)`)**:
  - `qnl_convergence` and `qnlSec4_convergence`: combining the Section 3 consistency bounds with
    the Section 4 discrete maximum principle / stability estimate on the error grid function
    `e_i^n = u(x_i, t^n) - u_i^n`, establishes the uniform global bound
    `|u(x_i, t^n) - u_i^n| ≤ T · C_δ · (Δx + Δt)` for all `n ≤ N_T` and `i ∈ totalIdx N r` under
    the parabolic CFL condition `Δt / Δx^2 ≤ 1 / 4` (with `2 * r ≤ N + 1` for
    `IsDiscreteQNLSolutionSec4`).
  - `qnl_convergence_of_isQNLSolution_of_interface_match` and
    `qnlSec4_convergence_of_isQNLSolution_of_interface_match`: corresponding global convergence
    estimates for unmodified `IsQNLSolution` whenever `nonlocalOp` and `transitionalOp` agree at
    the interface `x = 0`.

## Main declarations

- `Papers.arxiv_2105_00601.qnl_convergence`,
  `Papers.arxiv_2105_00601.qnlSec4_convergence`,
  `Papers.arxiv_2105_00601.qnl_convergence_of_isQNLSolution_of_interface_match`,
  `Papers.arxiv_2105_00601.qnlSec4_convergence_of_isQNLSolution_of_interface_match`.

## Source correspondence

- Section 5 (`\eqref{Conv}`–`\eqref{Conv5}`, lines 712–767): `qnl_convergence`,
  `qnlSec4_convergence`, `qnl_convergence_of_isQNLSolution_of_interface_match`,
  `qnlSec4_convergence_of_isQNLSolution_of_interface_match`.

## Formalization Notes

- Section 5 (`\eqref{Conv}`, line 717) states the global error bound as
  `T · C_δ (Δx^2 + Δt)`, inheriting the `O(Δx^2)` spatial claim from Section 3 and the `C^2`
  and `x = 0` interface mismatch from Sections 2–3; repaired here to `T · C_δ · (Δx + Δt)` for
  `C^3([-1 - δ, 1] × [0, T])` solutions with continuous-at-`0` forcing under interface alignment
  `qnlOpNonlocalInterface` (or interface matching for unmodified `IsQNLSolution`).
-/

@[expose] public section

namespace Papers.arxiv_2105_00601

open MeasureTheory Set

/-! ### 1. Grid, Boundary, and Residual Helpers -/

section Helpers

private lemma gridPt_mem_Ioo_neg_one_one {N : ℕ} (hN : 1 ≤ N) {i : ℤ}
    (hi : i ∈ interiorIdx N) : gridPt N i ∈ Ioo (-1 : ℝ) 1 := by
  simp only [mem_interiorIdx] at hi
  have hdx := Δx_pos hN
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have h1 : -(N : ℝ) < (i - N : ℤ) := by exact_mod_cast (by omega : -(N : ℤ) < i - N)
  have h2 : ((i - N : ℤ) : ℝ) < N := by exact_mod_cast (by omega : i - N < N)
  have hlo : -(N : ℝ) * Δx N = -1 := by rw [Δx_def]; field_simp [hN0]
  have hhi : (N : ℝ) * Δx N = 1 := by rw [Δx_def]; field_simp [hN0]
  rw [gridPt_apply]
  exact ⟨by linarith [mul_lt_mul_of_pos_right h1 hdx],
    by linarith [mul_lt_mul_of_pos_right h2 hdx]⟩

private lemma timePt_mem_Icc_zero_T {T : ℝ} (hT : 0 < T) {N_T n : ℕ} (hNT : 1 ≤ N_T)
    (hn : n ≤ N_T) : timePt T N_T n ∈ Icc 0 T := by
  refine ⟨mul_nonneg (Nat.cast_nonneg n) (Δt_nonneg hT.le N_T), ?_⟩
  rw [timePt_apply, Δt_def]
  have hNT_pos : (0 : ℝ) < N_T := by exact_mod_cast hNT
  have hn_le : (n : ℝ) ≤ N_T := by exact_mod_cast hn
  calc
    (n : ℝ) * (T / N_T) = ((n : ℝ) / N_T) * T := by ring
    _ ≤ 1 * T := mul_le_mul_of_nonneg_right ((div_le_one hNT_pos).mpr hn_le) hT.le
    _ = T := one_mul T

private lemma eval_bdry_eq_zero {T δ : ℝ} {u : ℝ → ℝ → ℝ} {N r : ℕ} (hN : 1 ≤ N)
    (hhor : horizon N r = δ)
    (hbc : ∀ t ∈ Icc (0 : ℝ) T, (∀ x ∈ Icc (-1 - δ) (-1), u x t = 0) ∧ u 1 t = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {k : ℤ} (hk : k ∈ bdryIdx N r) :
    u (gridPt N k) t = 0 := by
  rcases mem_bdryIdx N r k |>.mp hk with hk_nl | rfl
  · have hmem : gridPt N k ∈ Icc (-1 - δ) (-1) := by
      have hdx := Δx_nonneg N
      have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      rw [gridPt_apply, ← hhor, horizon_def]
      constructor
      · have h1 : -(N : ℝ) - r ≤ (k - N : ℤ) := by
          have : -(N : ℤ) - r ≤ k - N := by omega
          exact_mod_cast this
        have h2 : (-(N : ℝ) - r) * Δx N = -1 - (r : ℝ) * Δx N := by
          rw [Δx_def]; field_simp [hN0]
        linarith [mul_le_mul_of_nonneg_right h1 hdx]
      · have h1 : ((k - N : ℤ) : ℝ) ≤ -N := by
          have : k - N ≤ -(N : ℤ) := by omega
          exact_mod_cast this
        have h2 : -(N : ℝ) * Δx N = -1 := by rw [Δx_def]; field_simp [hN0]
        linarith [mul_le_mul_of_nonneg_right h1 hdx]
    exact (hbc t ht).1 (gridPt N k) hmem
  · have hgrid : gridPt N (2 * (N : ℤ)) = 1 := gridPt_two_mul hN
    rw [hgrid]
    exact (hbc t ht).2

private lemma eval_ic_eq_sampled {T δ : ℝ} (hT : 0 < T) {u : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {N r : ℕ} (hN : 1 ≤ N) (hhor : horizon N r = δ)
    (hic : ∀ x ∈ Ioo (-1 : ℝ) 1, u x 0 = u₀ x)
    (hbc : ∀ t ∈ Icc (0 : ℝ) T, (∀ x ∈ Icc (-1 - δ) (-1), u x t = 0) ∧ u 1 t = 0)
    {k : ℤ} (hk : k ∈ totalIdx N r) :
    u (gridPt N k) 0 = (if k ∈ interiorIdx N then u₀ (gridPt N k) else 0) := by
  rcases mem_totalIdx N r k |>.mp hk with hk_int | hk_bdry
  · simp only [hk_int, ↓reduceIte]
    exact hic (gridPt N k) (gridPt_mem_Ioo_neg_one_one hN hk_int)
  · have hnot : k ∉ interiorIdx N :=
      Finset.disjoint_right.mp (disjoint_interiorIdx_bdryIdx N r) hk_bdry
    simp only [hnot, ↓reduceIte]
    exact eval_bdry_eq_zero hN hhor hbc ⟨le_rfl, hT.le⟩ hk_bdry

private lemma abs_truncation_residual_le {u_t u_next dt L_disc f_val C dx : ℝ}
    (hdt : 0 < dt)
    (hstep : |u_t + dt * (L_disc + f_val) - u_next| ≤ C * dt * (dx + dt)) :
    |(u_next - u_t) / dt - (L_disc + f_val)| ≤ C * (dx + dt) := by
  have hrew : (u_next - u_t) / dt - (L_disc + f_val) =
      -(u_t + dt * (L_disc + f_val) - u_next) / dt := by
    field_simp [hdt.ne']; ring
  rw [hrew, abs_div, abs_neg, abs_of_pos hdt, div_le_iff₀ hdt]
  exact hstep.trans_eq (by ring)

end Helpers

/-! ### 2. Global Error Estimates (`\eqref{Conv}` Repaired) -/

section GlobalConvergence

/-- Global `l^∞` error estimate for `discreteQNLOp`:
for any `C^3([-1 - δ, 1] × [0, T])` solution `u` of the interface-aligned QNL PDE
(`qnlOpNonlocalInterface`) with continuous-at-`0` forcing `f`, there exists a constant `C_δ > 0`
independent of `Δx`, `Δt`, and the discrete solution `u_disc` such that under `Δt / Δx^2 ≤ 1 / 4`,
`|u(x_i, t^n) - u_i^n| ≤ T · C_δ · (Δx + Δt)` holds for all `n ≤ N_T` and `i ∈ totalIdx N r`. -/
theorem qnl_convergence {δ T : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : 0 < T)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u f : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T))
    (hpde : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun τ ↦ u x τ)
        (qnlOpNonlocalInterface δ (rescaledKernel δ γ) (fun y ↦ u y t) x + f x t) t)
    (hic : ∀ x ∈ Ioo (-1 : ℝ) 1, u x 0 = u₀ x)
    (hbc : ∀ t ∈ Icc (0 : ℝ) T, (∀ x ∈ Icc (-1 - δ) (-1), u x t = 0) ∧ u 1 t = 0)
    (hf : ∀ x ∈ Ioo (-1 : ℝ) 1, ContinuousWithinAt (f x) (Icc 0 T) 0) :
    ∃ C > 0, ∀ {N r N_T : ℕ}, 1 ≤ N → 1 ≤ r → r ≤ N → 1 ≤ N_T → horizon N r = δ →
      Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4 →
      ∀ {u_disc : ℤ → ℕ → ℝ},
        IsDiscreteQNLSolution N r N_T T (rescaledKernel δ γ) u_disc
          (fun k n ↦ f (gridPt N k) (timePt T N_T n))
          (fun k ↦ if k ∈ interiorIdx N then u₀ (gridPt N k) else 0)
          (fun _ _ ↦ 0) →
        ∀ n ≤ N_T, ∀ i ∈ totalIdx N r,
          |u (gridPt N i) (timePt T N_T n) - u_disc i n| ≤ T * C * (Δx N + Δt T N_T) := by
  obtain ⟨C, hC_pos, hcons⟩ := qnl_consistency hδ hδ1 hT hγ hu hpde hf
  refine ⟨C, hC_pos, fun {N r N_T} hN hr hrN hNT hhor hcfl {u_disc} hu_disc ↦ ?_⟩
  let γ_δ := rescaledKernel (horizon N r) γ
  let e : ℤ → ℕ → ℝ := fun k n ↦ u (gridPt N k) (timePt T N_T n) - u_disc k n
  let ε_c : ℤ → ℕ → ℝ := fun k n ↦
    ((u (gridPt N k) (timePt T N_T (n + 1)) - u (gridPt N k) (timePt T N_T n)) / Δt T N_T) -
      (discreteQNLOp N r γ_δ (fun m ↦ u (gridPt N m) (timePt T N_T n)) k +
        f (gridPt N k) (timePt T N_T n))
  let q_err : ℤ → ℕ → ℝ := fun k n ↦ u (gridPt N k) (timePt T N_T n)
  have he_sol : IsDiscreteQNLSolution N r N_T T γ_δ e ε_c (fun _ ↦ 0) q_err := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi n hn
      have he_eq : (fun m ↦ e m n) =
          (fun m ↦ u (gridPt N m) (timePt T N_T n)) - (fun m ↦ u_disc m n) := rfl
      have hdisc := hu_disc.step i hi n hn
      dsimp only [e, ε_c, γ_δ]
      rw [hhor, he_eq, discreteQNLOp_sub,
        show (u (gridPt N i) (timePt T N_T (n + 1)) - u_disc i (n + 1) -
            (u (gridPt N i) (timePt T N_T n) - u_disc i n)) / Δt T N_T =
          (u (gridPt N i) (timePt T N_T (n + 1)) - u (gridPt N i) (timePt T N_T n)) / Δt T N_T -
            (u_disc i (n + 1) - u_disc i n) / Δt T N_T by ring,
        hdisc]
      ring
    · intro k hk
      dsimp only [e]
      rw [timePt_zero, hu_disc.ic k hk, eval_ic_eq_sampled hT hN hhor hic hbc hk, sub_self]
    · intro k hk n
      dsimp only [e, q_err]
      rw [hu_disc.bc k hk n, sub_zero]
  have hF_nn : 0 ≤ C * (Δx N + Δt T N_T) :=
    mul_nonneg hC_pos.le (add_nonneg (Δx_nonneg N) (Δt_nonneg hT.le N_T))
  have hf_bd : ∀ i ∈ interiorIdx N, ∀ n < N_T, |ε_c i n| ≤ C * (Δx N + Δt T N_T) := by
    intro i hi n hn
    refine abs_truncation_residual_le (Δt_pos hT hNT) ?_
    simpa [γ_δ, hhor] using hcons hN hr hrN hNT hhor i hi n hn
  have hq_bd : ∀ i ∈ bdryIdx N r, ∀ n ≤ N_T, |q_err i n| ≤ 0 := by
    intro i hi n hn
    dsimp only [q_err]
    rw [eval_bdry_eq_zero hN hhor hbc (timePt_mem_Icc_zero_T hT hNT hn) hi, abs_zero]
  have hstab := discreteQNLOp_stability_abs hr hrN hT hNT hcfl hγ he_sol hF_nn hf_bd
    (fun _ _ ↦ by simp) hq_bd
  intro n hn i hi
  simpa [e, mul_assoc] using hstab n hn i hi

/-- Global `l^∞` error estimate (`T · C_δ · (Δx + Δt)`) for the second-moment transitional operator
`discreteQNLOpSec4` under `Δt / Δx^2 ≤ 1 / 4` and `2 * r ≤ N + 1`. -/
theorem qnlSec4_convergence {δ T : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : 0 < T)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u f : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T))
    (hpde : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun τ ↦ u x τ)
        (qnlOpNonlocalInterface δ (rescaledKernel δ γ) (fun y ↦ u y t) x + f x t) t)
    (hic : ∀ x ∈ Ioo (-1 : ℝ) 1, u x 0 = u₀ x)
    (hbc : ∀ t ∈ Icc (0 : ℝ) T, (∀ x ∈ Icc (-1 - δ) (-1), u x t = 0) ∧ u 1 t = 0)
    (hf : ∀ x ∈ Ioo (-1 : ℝ) 1, ContinuousWithinAt (f x) (Icc 0 T) 0) :
    ∃ C > 0, ∀ {N r N_T : ℕ}, 1 ≤ N → 1 ≤ r → 2 * r ≤ N + 1 → 1 ≤ N_T → horizon N r = δ →
      Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4 →
      ∀ {u_disc : ℤ → ℕ → ℝ},
        IsDiscreteQNLSolutionSec4 N r N_T T (rescaledKernel δ γ) u_disc
          (fun k n ↦ f (gridPt N k) (timePt T N_T n))
          (fun k ↦ if k ∈ interiorIdx N then u₀ (gridPt N k) else 0)
          (fun _ _ ↦ 0) →
        ∀ n ≤ N_T, ∀ i ∈ totalIdx N r,
          |u (gridPt N i) (timePt T N_T n) - u_disc i n| ≤ T * C * (Δx N + Δt T N_T) := by
  obtain ⟨C, hC_pos, hcons⟩ := qnlSec4_consistency hδ hδ1 hT hγ hu hpde hf
  refine ⟨C, hC_pos, fun {N r N_T} hN hr h2r hNT hhor hcfl {u_disc} hu_disc ↦ ?_⟩
  let γ_δ := rescaledKernel (horizon N r) γ
  let e : ℤ → ℕ → ℝ := fun k n ↦ u (gridPt N k) (timePt T N_T n) - u_disc k n
  let ε_c : ℤ → ℕ → ℝ := fun k n ↦
    ((u (gridPt N k) (timePt T N_T (n + 1)) - u (gridPt N k) (timePt T N_T n)) / Δt T N_T) -
      (discreteQNLOpSec4 N r γ_δ (fun m ↦ u (gridPt N m) (timePt T N_T n)) k +
        f (gridPt N k) (timePt T N_T n))
  let q_err : ℤ → ℕ → ℝ := fun k n ↦ u (gridPt N k) (timePt T N_T n)
  have he_sol : IsDiscreteQNLSolutionSec4 N r N_T T γ_δ e ε_c (fun _ ↦ 0) q_err := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi n hn
      have he_eq : (fun m ↦ e m n) =
          (fun m ↦ u (gridPt N m) (timePt T N_T n)) - (fun m ↦ u_disc m n) := rfl
      have hdisc := hu_disc.step i hi n hn
      dsimp only [e, ε_c, γ_δ]
      rw [hhor, he_eq, discreteQNLOpSec4_sub,
        show (u (gridPt N i) (timePt T N_T (n + 1)) - u_disc i (n + 1) -
            (u (gridPt N i) (timePt T N_T n) - u_disc i n)) / Δt T N_T =
          (u (gridPt N i) (timePt T N_T (n + 1)) - u (gridPt N i) (timePt T N_T n)) / Δt T N_T -
            (u_disc i (n + 1) - u_disc i n) / Δt T N_T by ring,
        hdisc]
      ring
    · intro k hk
      dsimp only [e]
      rw [timePt_zero, hu_disc.ic k hk, eval_ic_eq_sampled hT hN hhor hic hbc hk, sub_self]
    · intro k hk n
      dsimp only [e, q_err]
      rw [hu_disc.bc k hk n, sub_zero]
  have hF_nn : 0 ≤ C * (Δx N + Δt T N_T) :=
    mul_nonneg hC_pos.le (add_nonneg (Δx_nonneg N) (Δt_nonneg hT.le N_T))
  have hf_bd : ∀ i ∈ interiorIdx N, ∀ n < N_T, |ε_c i n| ≤ C * (Δx N + Δt T N_T) := by
    intro i hi n hn
    refine abs_truncation_residual_le (Δt_pos hT hNT) ?_
    simpa [γ_δ, hhor] using hcons hN hr h2r hNT hhor i hi n hn
  have hq_bd : ∀ i ∈ bdryIdx N r, ∀ n ≤ N_T, |q_err i n| ≤ 0 := by
    intro i hi n hn
    dsimp only [q_err]
    rw [eval_bdry_eq_zero hN hhor hbc (timePt_mem_Icc_zero_T hT hNT hn) hi, abs_zero]
  have hstab := discreteQNLOpSec4_stability_abs hr (by omega) (by omega) hT hNT hcfl hγ he_sol
    hF_nn hf_bd (fun _ _ ↦ by simp) hq_bd
  intro n hn i hi
  simpa [e, mul_assoc] using hstab n hn i hi

private lemma isQNLSolution_pde_nonlocalInterface {δ T : ℝ} (hδ : 0 ≤ δ) {γ_δ : ℝ → ℝ}
    {u f : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} (hu_sol : IsQNLSolution δ T γ_δ u f u₀)
    (hmatch : ∀ t ∈ Ioo (0 : ℝ) T,
      nonlocalOp δ γ_δ (fun y ↦ u y t) 0 = transitionalOp δ γ_δ (fun y ↦ u y t) 0) :
    ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun τ ↦ u x τ)
        (qnlOpNonlocalInterface δ γ_δ (fun y ↦ u y t) x + f x t) t := by
  intro x hx t ht
  have hp := hu_sol.pde x hx t ht
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [qnlOpNonlocalInterface_of_le_zero _ _ _ le_rfl, hmatch t ht]
    simpa [qnlOp_of_nonneg_of_le _ _ _ le_rfl hδ] using hp
  · rcases lt_or_gt_of_ne hx0 with hx_lt | _
    · rw [qnlOpNonlocalInterface_of_le_zero _ _ _ hx_lt.le]
      simpa [qnlOp_of_lt_zero _ _ _ hx_lt] using hp
    · rwa [qnlOpNonlocalInterface_eq_qnlOp_of_ne_zero δ γ_δ (fun y ↦ u y t) hx0]

/-- Global convergence for unmodified `IsQNLSolution` under interface matching:
if `u` satisfies `IsQNLSolution` with `u ∈ C^3`, continuous-at-`0` forcing `f`, and
`nonlocalOp` equals `transitionalOp` at the interface `x = 0`, then `discreteQNLOp` achieves
the uniform `T · C_δ · (Δx + Δt)` global convergence estimate. -/
theorem qnl_convergence_of_isQNLSolution_of_interface_match {δ T : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : 0 < T) {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u f : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hu_sol : IsQNLSolution δ T (rescaledKernel δ γ) u f u₀)
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T))
    (hf : ∀ x ∈ Ioo (-1 : ℝ) 1, ContinuousWithinAt (f x) (Icc 0 T) 0)
    (hmatch : ∀ t ∈ Ioo (0 : ℝ) T,
      nonlocalOp δ (rescaledKernel δ γ) (fun y ↦ u y t) 0 =
        transitionalOp δ (rescaledKernel δ γ) (fun y ↦ u y t) 0) :
    ∃ C > 0, ∀ {N r N_T : ℕ}, 1 ≤ N → 1 ≤ r → r ≤ N → 1 ≤ N_T → horizon N r = δ →
      Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4 →
      ∀ {u_disc : ℤ → ℕ → ℝ},
        IsDiscreteQNLSolution N r N_T T (rescaledKernel δ γ) u_disc
          (fun k n ↦ f (gridPt N k) (timePt T N_T n))
          (fun k ↦ if k ∈ interiorIdx N then u₀ (gridPt N k) else 0)
          (fun _ _ ↦ 0) →
        ∀ n ≤ N_T, ∀ i ∈ totalIdx N r,
          |u (gridPt N i) (timePt T N_T n) - u_disc i n| ≤ T * C * (Δx N + Δt T N_T) :=
  qnl_convergence hδ hδ1 hT hγ hu (isQNLSolution_pde_nonlocalInterface hδ.le hu_sol hmatch)
    hu_sol.ic hu_sol.bc hf

/-- **Global Convergence of `discreteQNLOpSec4` for Unmodified `IsQNLSolution` under Interface
Matching**. -/
theorem qnlSec4_convergence_of_isQNLSolution_of_interface_match {δ T : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hT : 0 < T) {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u f : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hu_sol : IsQNLSolution δ T (rescaledKernel δ γ) u f u₀)
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T))
    (hf : ∀ x ∈ Ioo (-1 : ℝ) 1, ContinuousWithinAt (f x) (Icc 0 T) 0)
    (hmatch : ∀ t ∈ Ioo (0 : ℝ) T,
      nonlocalOp δ (rescaledKernel δ γ) (fun y ↦ u y t) 0 =
        transitionalOp δ (rescaledKernel δ γ) (fun y ↦ u y t) 0) :
    ∃ C > 0, ∀ {N r N_T : ℕ}, 1 ≤ N → 1 ≤ r → 2 * r ≤ N + 1 → 1 ≤ N_T → horizon N r = δ →
      Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4 →
      ∀ {u_disc : ℤ → ℕ → ℝ},
        IsDiscreteQNLSolutionSec4 N r N_T T (rescaledKernel δ γ) u_disc
          (fun k n ↦ f (gridPt N k) (timePt T N_T n))
          (fun k ↦ if k ∈ interiorIdx N then u₀ (gridPt N k) else 0)
          (fun _ _ ↦ 0) →
        ∀ n ≤ N_T, ∀ i ∈ totalIdx N r,
          |u (gridPt N i) (timePt T N_T n) - u_disc i n| ≤ T * C * (Δx N + Δt T N_T) :=
  qnlSec4_convergence hδ hδ1 hT hγ hu (isQNLSolution_pde_nonlocalInterface hδ.le hu_sol hmatch)
    hu_sol.ic hu_sol.bc hf

end GlobalConvergence

end Papers.arxiv_2105_00601
