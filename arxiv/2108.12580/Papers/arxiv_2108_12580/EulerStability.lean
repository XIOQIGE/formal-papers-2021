module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric T. Chung, Yalchin Efendiev, Wing Tat
   Leung, Wenyuan Li, "Contrast-independent partially explicit time discretizations for
   nonlinear multiscale problems", arXiv:2108.12580v1, https://arxiv.org/abs/2108.12580. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12580.Defs

/-!
# Energy Stability of Backward Euler, Forward Euler, and Lemma 4.1 (`arXiv:2108.12580v1`)

This module formalizes the energy stability analysis of Section 3 (Backward Euler and Forward Euler
discretizations) and Section 4 **Lemma 4.1** for the partially explicit scheme
with space splitting from:

* Eric T. Chung, Yalchin Efendiev, Wing Tat Leung, Wenyuan Li,
  *"Contrast-independent partially explicit time discretizations for nonlinear multiscale
  problems"*, `arXiv:2108.12580v1`.

## Main declarations

* `Papers.arxiv_2108_12580.backwardEuler_tested_eq`,
  `Papers.arxiv_2108_12580.exists_backwardEuler_taylor_identity`,
  `Papers.arxiv_2108_12580.backwardEuler_energy_dissipation_pointwise`,
  `Papers.arxiv_2108_12580.backwardEuler_energy_dissipation`,
  `Papers.arxiv_2108_12580.backwardEuler_energy_dissipation_strict`,
  `Papers.arxiv_2108_12580.backwardEuler_energy_le_of_mul_le_two`,
  `Papers.arxiv_2108_12580.backwardEuler_energy_le`,
  `Papers.arxiv_2108_12580.backwardEuler_energy_le_init`: Section 3 backward Euler Taylor energy
  identity, repaired dissipation inequalities (see `README.md`, `## Formalization Notes`), and
  energy stability under `Δt * b̲ ≤ 2` (and in particular `Δt * b̲ ≤ 1`; `paper5.tex`,
  lines 379–401).
* `Papers.arxiv_2108_12580.forwardEuler_tested_eq`,
  `Papers.arxiv_2108_12580.exists_forwardEuler_taylor_identity`,
  `Papers.arxiv_2108_12580.forwardEuler_energy_dissipation`,
  `Papers.arxiv_2108_12580.forwardEuler_energy_le`,
  `Papers.arxiv_2108_12580.forwardEuler_energy_le_of_subspaceInverseRatio`,
  `Papers.arxiv_2108_12580.forwardEuler_energy_le_init`: Section 3 forward Euler Taylor energy
  identity and conditional energy stability (`paper5.tex`, lines 403–426).
* `Papers.arxiv_2108_12580.splittingEnergy`: modified discrete energy
  `(γ / (2 Δt)) ∑_i ‖u_{H,i}^{n+1} - u_{H,i}^n‖² + F(u_H^{n+1}) + G(u_H^{n+1})` for the partially
  explicit space-splitting scheme (`paper5.tex`, Section 4, lines 464 & 554).
* `Papers.arxiv_2108_12580.partiallyExplicit_tested_first`,
  `Papers.arxiv_2108_12580.partiallyExplicit_tested_second`,
  `Papers.arxiv_2108_12580.partiallyExplicit_tested_sum`,
  `Papers.arxiv_2108_12580.partiallyExplicit_time_diff_lower_bound`,
  `Papers.arxiv_2108_12580.partiallyExplicit_intermediate_dissipation`,
  `Papers.arxiv_2108_12580.partiallyExplicit_energy_stability_lemma1`,
  `Papers.arxiv_2108_12580.partiallyExplicit_splittingEnergy_le_lemma1`,
  `Papers.arxiv_2108_12580.partiallyExplicit_splittingEnergy_le_init_lemma1`: full proof chain
  and statement of **Lemma 4.1** (`\label{lem:lem1}`, `paper5.tex`, lines 452–539).
-/

public section

namespace Papers.arxiv_2108_12580

open Set

open scoped InnerProductSpace

universe u v

/-! ### Section 3: Backward Euler and Forward Euler Energy Stability -/

section EulerStability

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem inner_inv_dt_smul_self (ι : V →L[ℝ] H) (dt : ℝ) (d : V) :
    ⟪(dt⁻¹) • ι d, ι d⟫_ℝ = (1 / dt) * ‖ι d‖ ^ 2 := by
  rw [inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real, one_div]

/-- Testing the Backward Euler step with `v = u_H^{n+1} - u_H^n ∈ V_H` (`paper5.tex`, line 390):
`(1 / Δt) ‖u_H^{n+1} - u_H^n‖² + (f(u_H^{n+1}) + g(u_H^{n+1}), u_H^{n+1} - u_H^n) = 0`. -/
theorem backwardEuler_tested_eq {ι : V →L[ℝ] H} {F G : V → ℝ} {V_H : Submodule ℝ V}
    {dt : ℝ} {u_curr u_next : V}
    (hstep : IsBackwardEulerStep ι F G V_H dt u_curr u_next) :
    (1 / dt) * ‖ι (u_next - u_curr)‖ ^ 2 +
      (varDeriv F u_next (u_next - u_curr) + varDeriv G u_next (u_next - u_curr)) = 0 := by
  rw [isBackwardEulerStep_iff] at hstep
  rcases hstep with ⟨hu_curr, hu_next, heq⟩
  have hmem : u_next - u_curr ∈ V_H := V_H.sub_mem hu_next hu_curr
  have htest := heq (u_next - u_curr) hmem
  rwa [inner_inv_dt_smul_self] at htest

/-- Exact second-order Taylor energy identity for Backward Euler (`paper5.tex`, Section 3,
lines 390–392): there exist `λ₁, λ₂ ∈ (0, 1)` such that for
`ξ_i = (1 - λ_i) u_H^{n+1} + λ_i u_H^n ∈ V_H`,
`0 = (1 / Δt) ‖u_H^{n+1} - u_H^n‖² + F(u_H^{n+1}) - F(u_H^n) + G(u_H^{n+1}) - G(u_H^n)`
`+ (1 / 2) δ²F(ξ₁)(u_H^{n+1} - u_H^n, u_H^{n+1} - u_H^n)`
`+ (1 / 2) δ²G(ξ₂)(u_H^{n+1} - u_H^n, u_H^{n+1} - u_H^n)`. -/
theorem exists_backwardEuler_taylor_identity {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) {V_H : Submodule ℝ V}
    {dt : ℝ} {u_curr u_next : V}
    (hstep : IsBackwardEulerStep ι F G V_H dt u_curr u_next) :
    ∃ lam₁ ∈ Ioo (0 : ℝ) 1, ∃ lam₂ ∈ Ioo (0 : ℝ) 1,
      let ξ₁ := (1 - lam₁) • u_next + lam₁ • u_curr
      let ξ₂ := (1 - lam₂) • u_next + lam₂ • u_curr
      ξ₁ ∈ V_H ∧ ξ₂ ∈ V_H ∧
      0 = (1 / dt) * ‖ι (u_next - u_curr)‖ ^ 2 +
        (F u_next - F u_curr) + (G u_next - G u_curr) +
        (1 / 2 : ℝ) * varHessian F ξ₁ (u_next - u_curr) (u_next - u_curr) +
        (1 / 2 : ℝ) * varHessian G ξ₂ (u_next - u_curr) (u_next - u_curr) := by
  obtain ⟨lam₁, hlam₁, hTayF⟩ := exists_taylor_backward_lagrange hF u_curr u_next
  obtain ⟨lam₂, hlam₂, hTayG⟩ := exists_taylor_backward_lagrange hG u_curr u_next
  have htest := backwardEuler_tested_eq hstep
  rw [isBackwardEulerStep_iff] at hstep
  rcases hstep with ⟨hu_curr, hu_next, _⟩
  refine ⟨lam₁, hlam₁, lam₂, hlam₂,
    convexCombo_mem hu_next hu_curr lam₁,
    convexCombo_mem hu_next hu_curr lam₂, ?_⟩
  dsimp only at hTayF hTayG ⊢
  linarith

/-- Sharp repaired pointwise one-step energy dissipation inequality for Backward Euler
(`paper5.tex`, Section 3, line 393; see `README.md`, `## Formalization Notes`): there exist
`λ₁, λ₂ ∈ (0, 1)` such that for
`ξ_i = (1 - λ_i) u_H^{n+1} + λ_i u_H^n ∈ V_H`,
`(1 / Δt + b(ξ₂) / 2) ‖u_H^{n+1} - u_H^n‖² + F(u_H^{n+1}) - F(u_H^n)`
`+ G(u_H^{n+1}) - G(u_H^n) + (c(ξ₁) / 2) ‖u_H^{n+1} - u_H^n‖_V² ≤ 0`.
This restores the factor `1 / 2` on `b(ξ₂)` dropped in the printed inequality of line 393
(refuted in `backwardEuler_line393_counterexample`) and evaluates `c, b` at the Taylor
intermediate points `ξ₁, ξ₂`. -/
theorem backwardEuler_energy_dissipation_pointwise {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c b : V → ℝ} {bUnder : ℝ}
    (hF_lower : IsSecondVarLowerBounded F c)
    (hG_lower : IsSecondVarL2LowerBounded ι G b bUnder)
    {V_H : Submodule ℝ V} {dt : ℝ} {u_curr u_next : V}
    (hstep : IsBackwardEulerStep ι F G V_H dt u_curr u_next) :
    ∃ lam₁ ∈ Ioo (0 : ℝ) 1, ∃ lam₂ ∈ Ioo (0 : ℝ) 1,
      let ξ₁ := (1 - lam₁) • u_next + lam₁ • u_curr
      let ξ₂ := (1 - lam₂) • u_next + lam₂ • u_curr
      ξ₁ ∈ V_H ∧ ξ₂ ∈ V_H ∧
      (1 / dt + b ξ₂ / 2) * ‖ι (u_next - u_curr)‖ ^ 2 +
        (F u_next - F u_curr) + (G u_next - G u_curr) +
        (c ξ₁ / 2) * ‖u_next - u_curr‖ ^ 2 ≤ 0 := by
  obtain ⟨lam₁, hlam₁, lam₂, hlam₂, hξ₁, hξ₂, hId⟩ :=
    exists_backwardEuler_taylor_identity hF hG hstep
  rw [isSecondVarLowerBounded_iff] at hF_lower
  rw [isSecondVarL2LowerBounded_iff] at hG_lower
  refine ⟨lam₁, hlam₁, lam₂, hlam₂, hξ₁, hξ₂, ?_⟩
  let ξ₁ := (1 - lam₁) • u_next + lam₁ • u_curr
  let ξ₂ := (1 - lam₂) • u_next + lam₂ • u_curr
  have hFc : c ξ₁ * ‖u_next - u_curr‖ ^ 2 ≤
      varHessian F ξ₁ (u_next - u_curr) (u_next - u_curr) :=
    hF_lower.2 ξ₁ (u_next - u_curr)
  have hGb : b ξ₂ * ‖ι (u_next - u_curr)‖ ^ 2 ≤
      varHessian G ξ₂ (u_next - u_curr) (u_next - u_curr) :=
    hG_lower.2 ξ₂ (u_next - u_curr)
  linarith

/-- One-step energy dissipation inequality for Backward Euler (`paper5.tex`, Section 3,
lines 393–398; see `README.md`, `## Formalization Notes`): there exists
`ξ₁ = (1 - λ₁) u_H^{n+1} + λ₁ u_H^n ∈ V_H` with
`λ₁ ∈ (0, 1)` such that
`F(u_H^{n+1}) + G(u_H^{n+1}) + (c(ξ₁) / 2) ‖u_H^{n+1} - u_H^n‖_V² +`
`(1 / Δt - b̲ / 2) ‖u_H^{n+1} - u_H^n‖² ≤ F(u_H^n) + G(u_H^n)`. -/
theorem backwardEuler_energy_dissipation {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c b : V → ℝ} {bUnder : ℝ}
    (hF_lower : IsSecondVarLowerBounded F c)
    (hG_lower : IsSecondVarL2LowerBounded ι G b bUnder)
    {V_H : Submodule ℝ V} {dt : ℝ} {u_curr u_next : V}
    (hstep : IsBackwardEulerStep ι F G V_H dt u_curr u_next) :
    ∃ lam₁ ∈ Ioo (0 : ℝ) 1,
      let ξ₁ := (1 - lam₁) • u_next + lam₁ • u_curr
      ξ₁ ∈ V_H ∧
      F u_next + G u_next + (c ξ₁ / 2) * ‖u_next - u_curr‖ ^ 2 +
        (1 / dt - bUnder / 2) * ‖ι (u_next - u_curr)‖ ^ 2 ≤ F u_curr + G u_curr := by
  obtain ⟨lam₁, hlam₁, lam₂, _, hξ₁, _, hPt⟩ :=
    backwardEuler_energy_dissipation_pointwise hF hG hF_lower hG_lower hstep
  rw [isSecondVarL2LowerBounded_iff] at hG_lower
  refine ⟨lam₁, hlam₁, hξ₁, ?_⟩
  let ξ₂ := (1 - lam₂) • u_next + lam₂ • u_curr
  have hbUnder : -bUnder * ‖ι (u_next - u_curr)‖ ^ 2 ≤ b ξ₂ * ‖ι (u_next - u_curr)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (hG_lower.1 ξ₂) (sq_nonneg _)
  linarith

/-- One-step energy dissipation inequality in the form of `paper5.tex`, lines 397–398, with
`(1 / Δt - b̲)` when `0 ≤ b̲`:
`F(u_H^{n+1}) + G(u_H^{n+1}) + (c(ξ₁) / 2) ‖u_H^{n+1} - u_H^n‖_V² +`
`(1 / Δt - b̲) ‖u_H^{n+1} - u_H^n‖² ≤ F(u_H^n) + G(u_H^n)`. -/
theorem backwardEuler_energy_dissipation_strict {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c b : V → ℝ} {bUnder : ℝ} (hbUnder : 0 ≤ bUnder)
    (hF_lower : IsSecondVarLowerBounded F c)
    (hG_lower : IsSecondVarL2LowerBounded ι G b bUnder)
    {V_H : Submodule ℝ V} {dt : ℝ} {u_curr u_next : V}
    (hstep : IsBackwardEulerStep ι F G V_H dt u_curr u_next) :
    ∃ lam₁ ∈ Ioo (0 : ℝ) 1,
      let ξ₁ := (1 - lam₁) • u_next + lam₁ • u_curr
      ξ₁ ∈ V_H ∧
      F u_next + G u_next + (c ξ₁ / 2) * ‖u_next - u_curr‖ ^ 2 +
        (1 / dt - bUnder) * ‖ι (u_next - u_curr)‖ ^ 2 ≤ F u_curr + G u_curr := by
  obtain ⟨lam₁, hlam₁, hξ₁, hDiss⟩ :=
    backwardEuler_energy_dissipation hF hG hF_lower hG_lower hstep
  refine ⟨lam₁, hlam₁, hξ₁, ?_⟩
  have hsq : 0 ≤ ‖ι (u_next - u_curr)‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Sharp **Backward Euler energy stability** (`paper5.tex`, Section 3, lines 397–401; see
`README.md`, `## Formalization Notes`): restoring the factor `1 / 2` in line 393 shows that
`0 < Δt` and `Δt * b̲ ≤ 2`
already suffice for `F(u_H^{n+1}) + G(u_H^{n+1}) ≤ F(u_H^n) + G(u_H^n)`. -/
theorem backwardEuler_energy_le_of_mul_le_two {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c b : V → ℝ} {bUnder : ℝ}
    (hF_lower : IsSecondVarLowerBounded F c)
    (hG_lower : IsSecondVarL2LowerBounded ι G b bUnder)
    {V_H : Submodule ℝ V} {dt : ℝ} (hdt : 0 < dt) (hstab : dt * bUnder ≤ 2)
    {u_curr u_next : V}
    (hstep : IsBackwardEulerStep ι F G V_H dt u_curr u_next) :
    F u_next + G u_next ≤ F u_curr + G u_curr := by
  obtain ⟨lam₁, _, _, hDiss⟩ :=
    backwardEuler_energy_dissipation hF hG hF_lower hG_lower hstep
  rw [isSecondVarLowerBounded_iff] at hF_lower
  let ξ₁ := (1 - lam₁) • u_next + lam₁ • u_curr
  have hc0 : 0 ≤ (c ξ₁ / 2) * ‖u_next - u_curr‖ ^ 2 :=
    mul_nonneg (div_nonneg (hF_lower.1 ξ₁) zero_le_two) (sq_nonneg _)
  have hdt_inv : bUnder / 2 ≤ 1 / dt := by
    rw [le_div_iff₀ hdt]
    linarith
  have hb0 : 0 ≤ (1 / dt - bUnder / 2) * ‖ι (u_next - u_curr)‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hdt_inv) (sq_nonneg _)
  linarith

/-- **Backward Euler energy stability** (`paper5.tex`, Section 3, lines 397–401): if `0 < Δt` and
`Δt * b̲ ≤ 1`, then `F(u_H^{n+1}) + G(u_H^{n+1}) ≤ F(u_H^n) + G(u_H^n)`. -/
theorem backwardEuler_energy_le {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c b : V → ℝ} {bUnder : ℝ}
    (hF_lower : IsSecondVarLowerBounded F c)
    (hG_lower : IsSecondVarL2LowerBounded ι G b bUnder)
    {V_H : Submodule ℝ V} {dt : ℝ} (hdt : 0 < dt) (hstab : dt * bUnder ≤ 1)
    {u_curr u_next : V}
    (hstep : IsBackwardEulerStep ι F G V_H dt u_curr u_next) :
    F u_next + G u_next ≤ F u_curr + G u_curr :=
  backwardEuler_energy_le_of_mul_le_two hF hG hF_lower hG_lower hdt (by linarith) hstep

/-- Multi-step energy stability of Backward Euler over `N` steps:
`F(u_H^N) + G(u_H^N) ≤ F(u_H^0) + G(u_H^0)`. -/
theorem backwardEuler_energy_le_init {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c b : V → ℝ} {bUnder : ℝ}
    (hF_lower : IsSecondVarLowerBounded F c)
    (hG_lower : IsSecondVarL2LowerBounded ι G b bUnder)
    {V_H : Submodule ℝ V} {dt : ℝ} (hdt : 0 < dt) (hstab : dt * bUnder ≤ 1)
    (u : ℕ → V) (N : ℕ)
    (hsteps : ∀ n < N, IsBackwardEulerStep ι F G V_H dt (u n) (u (n + 1))) :
    F (u N) + G (u N) ≤ F (u 0) + G (u 0) := by
  induction N with
  | zero => exact le_rfl
  | succ k ih =>
    have hstep_k := hsteps k (Nat.lt_succ_self k)
    have hle_k := backwardEuler_energy_le hF hG hF_lower hG_lower hdt hstab hstep_k
    exact hle_k.trans (ih fun n hn ↦ hsteps n (Nat.lt_succ_of_lt hn))

/-- Testing the Forward Euler step with `v = u_H^{n+1} - u_H^n ∈ V_H` (`paper5.tex`, line 412):
`(1 / Δt) ‖u_H^{n+1} - u_H^n‖² + (f(u_H^n) + g(u_H^n), u_H^{n+1} - u_H^n) = 0`. -/
theorem forwardEuler_tested_eq {ι : V →L[ℝ] H} {F G : V → ℝ} {V_H : Submodule ℝ V}
    {dt : ℝ} {u_curr u_next : V}
    (hstep : IsForwardEulerStep ι F G V_H dt u_curr u_next) :
    (1 / dt) * ‖ι (u_next - u_curr)‖ ^ 2 +
      (varDeriv F u_curr (u_next - u_curr) + varDeriv G u_curr (u_next - u_curr)) = 0 := by
  rw [isForwardEulerStep_iff] at hstep
  rcases hstep with ⟨hu_curr, hu_next, heq⟩
  have hmem : u_next - u_curr ∈ V_H := V_H.sub_mem hu_next hu_curr
  have htest := heq (u_next - u_curr) hmem
  rwa [inner_inv_dt_smul_self] at htest

/-- Exact second-order Taylor energy identity for Forward Euler (`paper5.tex`, Section 3,
lines 412–414): there exist `λ₁, λ₂ ∈ (0, 1)` such that for
`ξ_i = (1 - λ_i) u_H^{n+1} + λ_i u_H^n ∈ V_H`,
`0 = (1 / Δt) ‖u_H^{n+1} - u_H^n‖² + F(u_H^{n+1}) - F(u_H^n) + G(u_H^{n+1}) - G(u_H^n)`
`- (1 / 2) δ²F(ξ₁)(u_H^{n+1} - u_H^n, u_H^{n+1} - u_H^n)`
`- (1 / 2) δ²G(ξ₂)(u_H^{n+1} - u_H^n, u_H^{n+1} - u_H^n)`. -/
theorem exists_forwardEuler_taylor_identity {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) {V_H : Submodule ℝ V}
    {dt : ℝ} {u_curr u_next : V}
    (hstep : IsForwardEulerStep ι F G V_H dt u_curr u_next) :
    ∃ lam₁ ∈ Ioo (0 : ℝ) 1, ∃ lam₂ ∈ Ioo (0 : ℝ) 1,
      let ξ₁ := (1 - lam₁) • u_next + lam₁ • u_curr
      let ξ₂ := (1 - lam₂) • u_next + lam₂ • u_curr
      ξ₁ ∈ V_H ∧ ξ₂ ∈ V_H ∧
      0 = (1 / dt) * ‖ι (u_next - u_curr)‖ ^ 2 +
        (F u_next - F u_curr) + (G u_next - G u_curr) -
        (1 / 2 : ℝ) * varHessian F ξ₁ (u_next - u_curr) (u_next - u_curr) -
        (1 / 2 : ℝ) * varHessian G ξ₂ (u_next - u_curr) (u_next - u_curr) := by
  obtain ⟨lam₁, hlam₁, hTayF⟩ := exists_taylor_forward_lagrange hF u_curr u_next
  obtain ⟨lam₂, hlam₂, hTayG⟩ := exists_taylor_forward_lagrange hG u_curr u_next
  have htest := forwardEuler_tested_eq hstep
  rw [isForwardEulerStep_iff] at hstep
  rcases hstep with ⟨hu_curr, hu_next, _⟩
  refine ⟨lam₁, hlam₁, lam₂, hlam₂,
    convexCombo_mem hu_next hu_curr lam₁,
    convexCombo_mem hu_next hu_curr lam₂, ?_⟩
  dsimp only at hTayF hTayG ⊢
  linarith

/-- One-step energy inequality for Forward Euler (`paper5.tex`, Section 3, line 415):
there exists `ξ₁ = (1 - λ₁) u_H^{n+1} + λ₁ u_H^n ∈ V_H` with `λ₁ ∈ (0, 1)` such that
`(1 / Δt - B) ‖u_H^{n+1} - u_H^n‖² + F(u_H^{n+1}) - F(u_H^n) + G(u_H^{n+1}) - G(u_H^n)`
`- (C(ξ₁) / 2) ‖u_H^{n+1} - u_H^n‖_V² ≤ 0`. -/
theorem forwardEuler_energy_dissipation {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {C : V → ℝ} {B : ℝ}
    (hF_upper : IsSecondVarUpperBounded F C)
    (hG_upper : IsSecondVarL2UpperBounded ι G B)
    {V_H : Submodule ℝ V} {dt : ℝ} {u_curr u_next : V}
    (hstep : IsForwardEulerStep ι F G V_H dt u_curr u_next) :
    ∃ lam₁ ∈ Ioo (0 : ℝ) 1,
      let ξ₁ := (1 - lam₁) • u_next + lam₁ • u_curr
      ξ₁ ∈ V_H ∧
      (1 / dt - B) * ‖ι (u_next - u_curr)‖ ^ 2 +
        (F u_next - F u_curr) + (G u_next - G u_curr) -
        (C ξ₁ / 2) * ‖u_next - u_curr‖ ^ 2 ≤ 0 := by
  obtain ⟨lam₁, hlam₁, lam₂, _, hξ₁, _, hId⟩ :=
    exists_forwardEuler_taylor_identity hF hG hstep
  rw [isSecondVarUpperBounded_iff] at hF_upper
  rw [isSecondVarL2UpperBounded_iff] at hG_upper
  refine ⟨lam₁, hlam₁, hξ₁, ?_⟩
  let ξ₁ := (1 - lam₁) • u_next + lam₁ • u_curr
  let ξ₂ := (1 - lam₂) • u_next + lam₂ • u_curr
  let d := u_next - u_curr
  have hFC : varHessian F ξ₁ d d ≤ C ξ₁ * ‖d‖ ^ 2 := by
    have habs := (le_abs_self _).trans (hF_upper.2 ξ₁ d d)
    linarith [sq ‖d‖]
  have hGB : varHessian G ξ₂ d d ≤ B * ‖ι d‖ ^ 2 := by
    have habs := (le_abs_self _).trans (hG_upper.2 ξ₂ d d)
    linarith [sq ‖ι d‖]
  have hBpos : 0 ≤ B * ‖ι d‖ ^ 2 :=
    mul_nonneg (le_of_lt hG_upper.1) (sq_nonneg _)
  dsimp [d] at hFC hGB hBpos
  linarith

/-- **Forward Euler conditional energy stability** (`paper5.tex`, Section 3, lines 417–422):
if `0 < Δt` and
`Δt * ((C(ξ) / 2) * (‖u_H^{n+1} - u_H^n‖_V² / ‖u_H^{n+1} - u_H^n‖²) + B) ≤ 1`
for every `ξ = (1 - λ) u_H^{n+1} + λ u_H^n` with `λ ∈ (0, 1)`, then
`F(u_H^{n+1}) + G(u_H^{n+1}) ≤ F(u_H^n) + G(u_H^n)`. -/
theorem forwardEuler_energy_le {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {C : V → ℝ} {B : ℝ}
    (hF_upper : IsSecondVarUpperBounded F C)
    (hG_upper : IsSecondVarL2UpperBounded ι G B)
    {V_H : Submodule ℝ V} (hinj : ∀ v ∈ V_H, ι v = 0 → v = 0)
    {dt : ℝ} (hdt : 0 < dt) {u_curr u_next : V}
    (hstep : IsForwardEulerStep ι F G V_H dt u_curr u_next)
    (hcfl : ∀ lam ∈ Ioo (0 : ℝ) 1,
      let ξ := (1 - lam) • u_next + lam • u_curr
      dt * ((C ξ / 2) * (‖u_next - u_curr‖ ^ 2 / ‖ι (u_next - u_curr)‖ ^ 2) + B) ≤ 1) :
    F u_next + G u_next ≤ F u_curr + G u_curr := by
  by_cases hιd : ‖ι (u_next - u_curr)‖ = 0
  · have hstep' := hstep
    rw [isForwardEulerStep_iff] at hstep'
    rcases hstep' with ⟨hu_curr, hu_next, _⟩
    have hd0 : u_next - u_curr = 0 :=
      hinj (u_next - u_curr) (V_H.sub_mem hu_next hu_curr) (norm_eq_zero.mp hιd)
    have heq : u_next = u_curr := sub_eq_zero.mp hd0
    rw [heq]
  · obtain ⟨lam₁, hlam₁, _, hDiss⟩ :=
      forwardEuler_energy_dissipation hF hG hF_upper hG_upper hstep
    let ξ₁ := (1 - lam₁) • u_next + lam₁ • u_curr
    have hpos : 0 < ‖ι (u_next - u_curr)‖ ^ 2 := sq_pos_of_ne_zero hιd
    have hcfl₁ := hcfl lam₁ hlam₁
    dsimp only at hcfl₁
    have hdiv : (C ξ₁ / 2) * (‖u_next - u_curr‖ ^ 2 / ‖ι (u_next - u_curr)‖ ^ 2) + B ≤ 1 / dt :=
      (le_div_iff₀' hdt).mpr hcfl₁
    have hmul := mul_le_mul_of_nonneg_right hdiv (le_of_lt hpos)
    have hcancel :
        ((C ξ₁ / 2) * (‖u_next - u_curr‖ ^ 2 / ‖ι (u_next - u_curr)‖ ^ 2) + B) *
          ‖ι (u_next - u_curr)‖ ^ 2 =
        (C ξ₁ / 2) * ‖u_next - u_curr‖ ^ 2 + B * ‖ι (u_next - u_curr)‖ ^ 2 := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hpos)]
    rw [hcancel] at hmul
    linarith

/-- Forward Euler energy stability under the uniform subspace inverse-inequality CFL condition
(`paper5.tex`, Section 3, lines 424–426): if `C(ξ) ≤ C_max` for all `ξ ∈ V_H` and
`Δt * ((C_max / 2) * sup_{v ∈ V_H} (‖v‖_V² / ‖v‖²) + B) ≤ 1`, then
`F(u_H^{n+1}) + G(u_H^{n+1}) ≤ F(u_H^n) + G(u_H^n)`. -/
theorem forwardEuler_energy_le_of_subspaceInverseRatio {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {C : V → ℝ} {C_max B : ℝ}
    (hF_upper : IsSecondVarUpperBounded F C)
    (hG_upper : IsSecondVarL2UpperBounded ι G B)
    {V_H : Submodule ℝ V} (hinj : ∀ v ∈ V_H, ι v = 0 → v = 0)
    (hbdd : BddAbove {r : ℝ | ∃ v ∈ V_H, r = ‖v‖ ^ 2 / ‖ι v‖ ^ 2})
    (hC_max : ∀ ξ ∈ V_H, C ξ ≤ C_max)
    {dt : ℝ} (hdt : 0 < dt)
    (hcfl : dt * ((C_max / 2) * subspaceInverseRatio ι V_H + B) ≤ 1)
    {u_curr u_next : V}
    (hstep : IsForwardEulerStep ι F G V_H dt u_curr u_next) :
    F u_next + G u_next ≤ F u_curr + G u_curr := by
  obtain ⟨lam₁, _, hξ₁_mem, hDiss⟩ :=
    forwardEuler_energy_dissipation hF hG hF_upper hG_upper hstep
  rw [isForwardEulerStep_iff] at hstep
  rcases hstep with ⟨hu_curr, hu_next, _⟩
  rw [isSecondVarUpperBounded_iff] at hF_upper
  let ξ₁ := (1 - lam₁) • u_next + lam₁ • u_curr
  have hd_mem : u_next - u_curr ∈ V_H := V_H.sub_mem hu_next hu_curr
  have hC_le : C ξ₁ ≤ C_max := hC_max ξ₁ hξ₁_mem
  have hC_pos : 0 ≤ C ξ₁ := le_of_lt (hF_upper.1 ξ₁)
  have hinv :
      ‖u_next - u_curr‖ ^ 2 ≤ subspaceInverseRatio ι V_H * ‖ι (u_next - u_curr)‖ ^ 2 :=
    norm_sq_le_subspaceInverseRatio_mul ι V_H hinj hbdd hd_mem
  have hdiv : (C_max / 2) * subspaceInverseRatio ι V_H + B ≤ 1 / dt :=
    (le_div_iff₀' hdt).mpr hcfl
  have hterm1 :
      (C ξ₁ / 2) * ‖u_next - u_curr‖ ^ 2 ≤
        (C_max / 2) * ‖u_next - u_curr‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hterm2 :
      (C_max / 2) * ‖u_next - u_curr‖ ^ 2 ≤
        ((C_max / 2) * subspaceInverseRatio ι V_H) * ‖ι (u_next - u_curr)‖ ^ 2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hinv (by linarith)
  have hterm3 :
      ((C_max / 2) * subspaceInverseRatio ι V_H) * ‖ι (u_next - u_curr)‖ ^ 2 ≤
        (1 / dt - B) * ‖ι (u_next - u_curr)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- Multi-step energy stability of Forward Euler over `N` steps under the uniform subspace
inverse-inequality CFL condition: `F(u_H^N) + G(u_H^N) ≤ F(u_H^0) + G(u_H^0)`. -/
theorem forwardEuler_energy_le_init {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {C : V → ℝ} {C_max B : ℝ}
    (hF_upper : IsSecondVarUpperBounded F C)
    (hG_upper : IsSecondVarL2UpperBounded ι G B)
    {V_H : Submodule ℝ V} (hinj : ∀ v ∈ V_H, ι v = 0 → v = 0)
    (hbdd : BddAbove {r : ℝ | ∃ v ∈ V_H, r = ‖v‖ ^ 2 / ‖ι v‖ ^ 2})
    (hC_max : ∀ ξ ∈ V_H, C ξ ≤ C_max)
    {dt : ℝ} (hdt : 0 < dt)
    (hcfl : dt * ((C_max / 2) * subspaceInverseRatio ι V_H + B) ≤ 1)
    (u : ℕ → V) (N : ℕ)
    (hsteps : ∀ n < N, IsForwardEulerStep ι F G V_H dt (u n) (u (n + 1))) :
    F (u N) + G (u N) ≤ F (u 0) + G (u 0) := by
  induction N with
  | zero => exact le_rfl
  | succ k ih =>
    have hstep_k := hsteps k (Nat.lt_succ_self k)
    have hle_k :=
      forwardEuler_energy_le_of_subspaceInverseRatio hF hG hF_upper hG_upper hinj hbdd hC_max
        hdt hcfl hstep_k
    exact hle_k.trans (ih fun n hn ↦ hsteps n (Nat.lt_succ_of_lt hn))

end EulerStability

/-! ### Section 4: Partially Explicit Scheme with Space Splitting — Proof of Lemma 4.1 -/

section PartiallyExplicitLemma1

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **modified discrete splitting energy** (`paper5.tex`, Section 4, Lemma 4.1 & Lemma 4.2,
lines 464 & 554):
`E_split(u_1^n, u_1^{n+1}, u_2^n, u_2^{n+1}) =`
`(γ / (2 Δt)) (‖u_{H,1}^{n+1} - u_{H,1}^n‖² + ‖u_{H,2}^{n+1} - u_{H,2}^n‖²) +`
`F(u_H^{n+1}) + G(u_H^{n+1})`. -/
noncomputable def splittingEnergy (ι : V →L[ℝ] H) (F G : V → ℝ) (V₁ V₂ : Submodule ℝ V)
    (dt : ℝ) (u₁_prev u₁_curr u₂_prev u₂_curr : V) : ℝ :=
  (strengthenedCauchySchwarz ι V₁ V₂ / (2 * dt)) *
    (‖ι (u₁_curr - u₁_prev)‖ ^ 2 + ‖ι (u₂_curr - u₂_prev)‖ ^ 2) +
    F (u₁_curr + u₂_curr) + G (u₁_curr + u₂_curr)

/-- Evaluation of `splittingEnergy`. -/
theorem splittingEnergy_apply (ι : V →L[ℝ] H) (F G : V → ℝ) (V₁ V₂ : Submodule ℝ V)
    (dt : ℝ) (u₁_prev u₁_curr u₂_prev u₂_curr : V) :
    splittingEnergy ι F G V₁ V₂ dt u₁_prev u₁_curr u₂_prev u₂_curr =
      (strengthenedCauchySchwarz ι V₁ V₂ / (2 * dt)) *
        (‖ι (u₁_curr - u₁_prev)‖ ^ 2 + ‖ι (u₂_curr - u₂_prev)‖ ^ 2) +
        F (u₁_curr + u₂_curr) + G (u₁_curr + u₂_curr) := by
  rfl

/-- Step 1 of Lemma 4.1 (`paper5.tex`, lines 471–474): substituting `v₁ = u_{H,1}^{n+1} - u_{H,1}^n`
into the first equation of the partially explicit scheme gives
`(1 / Δt) ‖u_{H,1}^{n+1} - u_{H,1}^n‖² +`
`(1 / Δt) (u_{H,2}^n - u_{H,2}^{n-1}, u_{H,1}^{n+1} - u_{H,1}^n) +`
`(f(u_{H,1}^{n+1} + u_{H,2}^n) + g(u_H^n), u_{H,1}^{n+1} - u_{H,1}^n) = 0`. -/
theorem partiallyExplicit_tested_first {ι : V →L[ℝ] H} {F G : V → ℝ} {V₁ V₂ : Submodule ℝ V}
    {dt : ℝ} {u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next : V}
    (hstep : IsPartiallyExplicitStep ι F G V₁ V₂ dt
      u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next) :
    (1 / dt) * ‖ι (u₁_next - u₁_curr)‖ ^ 2 +
      (1 / dt) * ⟪ι (u₂_curr - u₂_prev), ι (u₁_next - u₁_curr)⟫_ℝ +
      (varDeriv F (u₁_next + u₂_curr) (u₁_next - u₁_curr) +
        varDeriv G (u₁_curr + u₂_curr) (u₁_next - u₁_curr)) = 0 := by
  rw [isPartiallyExplicitStep_iff] at hstep
  rcases hstep with ⟨_, hu₁c, hu₁n, _, _, _, heq₁, _⟩
  have hmem₁ : u₁_next - u₁_curr ∈ V₁ := V₁.sub_mem hu₁n hu₁c
  have htest := heq₁ (u₁_next - u₁_curr) hmem₁
  rw [inner_add_left, inner_inv_dt_smul_self, inner_smul_left, RCLike.conj_to_real,
    ← one_div] at htest
  exact htest

/-- Step 2 of Lemma 4.1 (`paper5.tex`, lines 476–479): substituting `v₂ = u_{H,2}^{n+1} - u_{H,2}^n`
into the second equation of the partially explicit scheme gives
`(1 / Δt) ‖u_{H,2}^{n+1} - u_{H,2}^n‖² +`
`(1 / Δt) (u_{H,1}^n - u_{H,1}^{n-1}, u_{H,2}^{n+1} - u_{H,2}^n) +`
`(f(u_{H,1}^{n+1} + u_{H,2}^n) + g(u_H^n), u_{H,2}^{n+1} - u_{H,2}^n) = 0`. -/
theorem partiallyExplicit_tested_second {ι : V →L[ℝ] H} {F G : V → ℝ} {V₁ V₂ : Submodule ℝ V}
    {dt : ℝ} {u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next : V}
    (hstep : IsPartiallyExplicitStep ι F G V₁ V₂ dt
      u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next) :
    (1 / dt) * ‖ι (u₂_next - u₂_curr)‖ ^ 2 +
      (1 / dt) * ⟪ι (u₁_curr - u₁_prev), ι (u₂_next - u₂_curr)⟫_ℝ +
      (varDeriv F (u₁_next + u₂_curr) (u₂_next - u₂_curr) +
        varDeriv G (u₁_curr + u₂_curr) (u₂_next - u₂_curr)) = 0 := by
  rw [isPartiallyExplicitStep_iff] at hstep
  rcases hstep with ⟨_, _, _, _, hu₂c, hu₂n, _, heq₂⟩
  have hmem₂ : u₂_next - u₂_curr ∈ V₂ := V₂.sub_mem hu₂n hu₂c
  have htest := heq₂ (u₂_next - u₂_curr) hmem₂
  rw [inner_add_left, inner_inv_dt_smul_self, inner_smul_left, RCLike.conj_to_real,
    ← one_div] at htest
  linarith

/-- Step 3 of Lemma 4.1 (`paper5.tex`, lines 480–484): summing the two tested equations gives
`(1 / Δt) ∑_i ‖u_{H,i}^{n+1} - u_{H,i}^n‖² +`
`(1 / Δt) ∑_{i ≠ j} (u_{H,i}^n - u_{H,i}^{n-1}, u_{H,j}^{n+1} - u_{H,j}^n) +`
`(f(u_{H,1}^{n+1} + u_{H,2}^n) + g(u_H^n), u_H^{n+1} - u_H^n) = 0`. -/
theorem partiallyExplicit_tested_sum {ι : V →L[ℝ] H} {F G : V → ℝ} {V₁ V₂ : Submodule ℝ V}
    {dt : ℝ} {u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next : V}
    (hstep : IsPartiallyExplicitStep ι F G V₁ V₂ dt
      u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next) :
    let u_curr := u₁_curr + u₂_curr
    let u_next := u₁_next + u₂_next
    (1 / dt) * (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) +
      (1 / dt) *
        (⟪ι (u₁_curr - u₁_prev), ι (u₂_next - u₂_curr)⟫_ℝ +
          ⟪ι (u₂_curr - u₂_prev), ι (u₁_next - u₁_curr)⟫_ℝ) +
      (varDeriv F (u₁_next + u₂_curr) (u_next - u_curr) +
        varDeriv G u_curr (u_next - u_curr)) = 0 := by
  have h1 := partiallyExplicit_tested_first hstep
  have h2 := partiallyExplicit_tested_second hstep
  have hdiff : (u₁_next + u₂_next) - (u₁_curr + u₂_curr) =
      (u₁_next - u₁_curr) + (u₂_next - u₂_curr) := by
    abel
  dsimp only
  rw [hdiff, map_add, map_add]
  linarith

/-- Step 4 of Lemma 4.1 (`paper5.tex`, lines 485–494): applying strengthened Cauchy–Schwarz to the
cross-term `(1 / Δt) ∑_{i ≠ j} (u_{H,i}^n - u_{H,i}^{n-1}, u_{H,j}^{n+1} - u_{H,j}^n)` yields
`((2 - γ) / (2 Δt)) ∑_i ‖u_{H,i}^{n+1} - u_{H,i}^n‖² -`
`(γ / (2 Δt)) ∑_i ‖u_{H,i}^n - u_{H,i}^{n-1}‖² ≤`
`(1 / Δt) ∑_i ‖u_{H,i}^{n+1} - u_{H,i}^n‖² +`
`(1 / Δt) ∑_{i ≠ j} (u_{H,i}^n - u_{H,i}^{n-1}, u_{H,j}^{n+1} - u_{H,j}^n)`. -/
theorem partiallyExplicit_time_diff_lower_bound (ι : V →L[ℝ] H) {V₁ V₂ : Submodule ℝ V}
    {dt : ℝ} (hdt : 0 < dt)
    {u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next : V}
    (hu₁p : u₁_prev ∈ V₁) (hu₁c : u₁_curr ∈ V₁) (hu₁n : u₁_next ∈ V₁)
    (hu₂p : u₂_prev ∈ V₂) (hu₂c : u₂_curr ∈ V₂) (hu₂n : u₂_next ∈ V₂) :
    let γ := strengthenedCauchySchwarz ι V₁ V₂
    ((2 - γ) / (2 * dt)) * (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) -
      (γ / (2 * dt)) * (‖ι (u₁_curr - u₁_prev)‖ ^ 2 + ‖ι (u₂_curr - u₂_prev)‖ ^ 2) ≤
    (1 / dt) * (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) +
      (1 / dt) *
        (⟪ι (u₁_curr - u₁_prev), ι (u₂_next - u₂_curr)⟫_ℝ +
          ⟪ι (u₂_curr - u₂_prev), ι (u₁_next - u₁_curr)⟫_ℝ) := by
  have hcross :=
    abs_cross_inner_le_strengthenedCauchySchwarz ι V₁ V₂
      (V₁.sub_mem hu₁n hu₁c) (V₁.sub_mem hu₁c hu₁p)
      (V₂.sub_mem hu₂n hu₂c) (V₂.sub_mem hu₂c hu₂p)
  have hneg :
      -(strengthenedCauchySchwarz ι V₁ V₂ / 2 *
          (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2 +
            ‖ι (u₁_curr - u₁_prev)‖ ^ 2 + ‖ι (u₂_curr - u₂_prev)‖ ^ 2)) ≤
        ⟪ι (u₁_curr - u₁_prev), ι (u₂_next - u₂_curr)⟫_ℝ +
          ⟪ι (u₂_curr - u₂_prev), ι (u₁_next - u₁_curr)⟫_ℝ :=
    (abs_le.mp hcross).1
  have hmul := mul_le_mul_of_nonneg_left hneg (le_of_lt (one_div_pos.mpr hdt))
  dsimp only
  have halg :
      ((2 - strengthenedCauchySchwarz ι V₁ V₂) / (2 * dt)) *
          (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) -
        (strengthenedCauchySchwarz ι V₁ V₂ / (2 * dt)) *
          (‖ι (u₁_curr - u₁_prev)‖ ^ 2 + ‖ι (u₂_curr - u₂_prev)‖ ^ 2) =
      (1 / dt) * (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) +
        (1 / dt) *
          -(strengthenedCauchySchwarz ι V₁ V₂ / 2 *
            (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2 +
              ‖ι (u₁_curr - u₁_prev)‖ ^ 2 + ‖ι (u₂_curr - u₂_prev)‖ ^ 2)) := by
    field_simp [ne_of_gt hdt]
    ring
  linarith

/-- Step 5 of Lemma 4.1 (`paper5.tex`, lines 520–525): combining the summed tested equation with the
Taylor expansions of `F` and `G` yields the intermediate energy dissipation inequality
`(γ / (2 Δt)) ∑_i ‖δu_i^{n+1}‖² + ((1 - γ) / Δt) ∑_i ‖δu_i^{n+1}‖² + F(u_H^{n+1}) + G(u_H^{n+1}) +`
`(c(ξ₁^n) / 2) ‖u_H^{n+1} - u_H^n‖_V² ≤`
`(γ / (2 Δt)) ∑_i ‖δu_i^n‖² + F(u_H^n) + G(u_H^n) + (B / 2) ‖u_H^{n+1} - u_H^n‖² +`
`(f(u_H^{n+1}) - f(u_{H,1}^{n+1} + u_{H,2}^n), u_H^{n+1} - u_H^n)`. -/
theorem partiallyExplicit_intermediate_dissipation {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c : V → ℝ} {B : ℝ}
    (hF_lower : IsSecondVarLowerBounded F c)
    (hG_upper : IsSecondVarL2UpperBounded ι G B)
    {V_H V₁ V₂ : Submodule ℝ V} (hV₁ : V₁ ≤ V_H) (hV₂ : V₂ ≤ V_H)
    {dt : ℝ} (hdt : 0 < dt)
    {u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next : V}
    (hstep : IsPartiallyExplicitStep ι F G V₁ V₂ dt
      u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next) :
    let u_curr := u₁_curr + u₂_curr
    let u_next := u₁_next + u₂_next
    let γ := strengthenedCauchySchwarz ι V₁ V₂
    ∃ lam₁ ∈ Ioo (0 : ℝ) 1,
      let ξ₁ := (1 - lam₁) • u_next + lam₁ • u_curr
      ξ₁ ∈ V_H ∧
      (γ / (2 * dt)) * (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) +
        ((1 - γ) / dt) * (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) +
        F u_next + G u_next + (c ξ₁ / 2) * ‖u_next - u_curr‖ ^ 2 ≤
      (γ / (2 * dt)) * (‖ι (u₁_curr - u₁_prev)‖ ^ 2 + ‖ι (u₂_curr - u₂_prev)‖ ^ 2) +
        F u_curr + G u_curr + (B / 2) * ‖ι (u_next - u_curr)‖ ^ 2 +
        (varDeriv F u_next (u_next - u_curr) -
          varDeriv F (u₁_next + u₂_curr) (u_next - u_curr)) := by
  let u_curr := u₁_curr + u₂_curr
  let u_next := u₁_next + u₂_next
  obtain ⟨lam₁, hlam₁, hTayF⟩ := exists_taylor_backward_lagrange hF u_curr u_next
  obtain ⟨lam₂, _, hTayG⟩ := exists_taylor_forward_lagrange hG u_curr u_next
  have hsum := partiallyExplicit_tested_sum hstep
  rw [isPartiallyExplicitStep_iff] at hstep
  rcases hstep with ⟨hu₁p, hu₁c, hu₁n, hu₂p, hu₂c, hu₂n, _, _⟩
  rw [isSecondVarLowerBounded_iff] at hF_lower
  rw [isSecondVarL2UpperBounded_iff] at hG_upper
  have htime := partiallyExplicit_time_diff_lower_bound ι hdt hu₁p hu₁c hu₁n hu₂p hu₂c hu₂n
  have hu_curr_mem : u_curr ∈ V_H := V_H.add_mem (hV₁ hu₁c) (hV₂ hu₂c)
  have hu_next_mem : u_next ∈ V_H := V_H.add_mem (hV₁ hu₁n) (hV₂ hu₂n)
  let ξ₁ := (1 - lam₁) • u_next + lam₁ • u_curr
  let ξ₂ := (1 - lam₂) • u_next + lam₂ • u_curr
  refine ⟨lam₁, hlam₁, convexCombo_mem hu_next_mem hu_curr_mem lam₁, ?_⟩
  have hFc : c ξ₁ * ‖u_next - u_curr‖ ^ 2 ≤
      varHessian F ξ₁ (u_next - u_curr) (u_next - u_curr) :=
    hF_lower.2 ξ₁ (u_next - u_curr)
  have hGB : varHessian G ξ₂ (u_next - u_curr) (u_next - u_curr) ≤
      B * ‖ι (u_next - u_curr)‖ ^ 2 := by
    have habs := (le_abs_self _).trans (hG_upper.2 ξ₂ (u_next - u_curr) (u_next - u_curr))
    linarith [sq ‖ι (u_next - u_curr)‖]
  have hγ_split :
      (strengthenedCauchySchwarz ι V₁ V₂ / (2 * dt)) +
        ((1 - strengthenedCauchySchwarz ι V₁ V₂) / dt) =
      (2 - strengthenedCauchySchwarz ι V₁ V₂) / (2 * dt) := by
    field_simp [ne_of_gt hdt]
    ring
  dsimp only [u_curr, u_next, ξ₁, ξ₂] at hTayF hTayG hsum htime hFc hGB ⊢
  nlinarith

/-- **Lemma 4.1** (`paper5.tex`, Section 4, lines 452–466, proof lines
468–539): if
`(f(u_H^{n+1}) - f(u_{H,1}^{n+1} + u_{H,2}^n), u_H^{n+1} - u_H^n) ≤`
`(c̄ / 2) ‖u_H^{n+1} - u_H^n‖_V² +`
`((1 - γ) / Δt - (1 + γ) (B / 2)) ∑_i ‖u_{H,i}^{n+1} - u_{H,i}^n‖²`,
where `c̄ = inf_{u ∈ V_H} c(u)` and `γ = sup_{v₁ ∈ V_{H,1}, v₂ ∈ V_{H,2}} (v₁, v₂) / (‖v₁‖ ‖v₂‖)`,
then the partially explicit space-splitting scheme satisfies the energy stability estimate
`(γ / (2 Δt)) ∑_i ‖u_{H,i}^{n+1} - u_{H,i}^n‖² + F(u_H^{n+1}) + G(u_H^{n+1}) ≤`
`(γ / (2 Δt)) ∑_i ‖u_{H,i}^n - u_{H,i}^{n-1}‖² + F(u_H^n) + G(u_H^n)`. -/
theorem partiallyExplicit_energy_stability_lemma1 {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c : V → ℝ} {B : ℝ}
    (hF_lower : IsSecondVarLowerBounded F c)
    (hG_upper : IsSecondVarL2UpperBounded ι G B)
    {V_H V₁ V₂ : Submodule ℝ V} (hV₁ : V₁ ≤ V_H) (hV₂ : V₂ ≤ V_H)
    {dt : ℝ} (hdt : 0 < dt)
    {u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next : V}
    (hstep : IsPartiallyExplicitStep ι F G V₁ V₂ dt
      u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next)
    (hcond :
      let u_curr := u₁_curr + u₂_curr
      let u_next := u₁_next + u₂_next
      let cBar := infCoercivity V_H c
      let γ := strengthenedCauchySchwarz ι V₁ V₂
      varDeriv F u_next (u_next - u_curr) -
          varDeriv F (u₁_next + u₂_curr) (u_next - u_curr) ≤
        (cBar / 2) * ‖u_next - u_curr‖ ^ 2 +
          ((1 - γ) / dt - (1 + γ) * (B / 2)) *
            (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2)) :
    let u_curr := u₁_curr + u₂_curr
    let u_next := u₁_next + u₂_next
    let γ := strengthenedCauchySchwarz ι V₁ V₂
    (γ / (2 * dt)) * (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) +
      F u_next + G u_next ≤
    (γ / (2 * dt)) * (‖ι (u₁_curr - u₁_prev)‖ ^ 2 + ‖ι (u₂_curr - u₂_prev)‖ ^ 2) +
      F u_curr + G u_curr := by
  obtain ⟨lam₁, _, hξ₁_mem, hDiss⟩ :=
    partiallyExplicit_intermediate_dissipation hF hG hF_lower hG_upper hV₁ hV₂ hdt hstep
  rw [isPartiallyExplicitStep_iff] at hstep
  rcases hstep with ⟨_, hu₁c, hu₁n, _, hu₂c, hu₂n, _, _⟩
  rw [isSecondVarLowerBounded_iff] at hF_lower
  rw [isSecondVarL2UpperBounded_iff] at hG_upper
  let u_curr := u₁_curr + u₂_curr
  let u_next := u₁_next + u₂_next
  let ξ₁ := (1 - lam₁) • u_next + lam₁ • u_curr
  have hcBar_le : infCoercivity V_H c ≤ c ξ₁ :=
    infCoercivity_le V_H hF_lower.1 hξ₁_mem
  have hcBar_term :
      (infCoercivity V_H c / 2) * ‖u_next - u_curr‖ ^ 2 ≤
        (c ξ₁ / 2) * ‖u_next - u_curr‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hdiff_eq : u_next - u_curr = (u₁_next - u₁_curr) + (u₂_next - u₂_curr) := by
    dsimp [u_curr, u_next]
    abel
  have hnorm_sum :
      ‖ι (u_next - u_curr)‖ ^ 2 ≤
        (1 + strengthenedCauchySchwarz ι V₁ V₂) *
          (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) := by
    rw [hdiff_eq]
    exact norm_add_sq_le_one_add_strengthenedCauchySchwarz ι V₁ V₂
      (V₁.sub_mem hu₁n hu₁c) (V₂.sub_mem hu₂n hu₂c)
  have hB_term :
      (B / 2) * ‖ι (u_next - u_curr)‖ ^ 2 ≤
        (1 + strengthenedCauchySchwarz ι V₁ V₂) * (B / 2) *
          (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) := by
    have hB0 : 0 ≤ B / 2 := div_nonneg (le_of_lt hG_upper.1) zero_le_two
    nlinarith
  dsimp only [u_curr, u_next] at hcond hDiss hcBar_term hB_term ⊢
  linarith

/-- Formulation of **Lemma 4.1** in terms of `splittingEnergy`. -/
theorem partiallyExplicit_splittingEnergy_le_lemma1 {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c : V → ℝ} {B : ℝ}
    (hF_lower : IsSecondVarLowerBounded F c)
    (hG_upper : IsSecondVarL2UpperBounded ι G B)
    {V_H V₁ V₂ : Submodule ℝ V} (hV₁ : V₁ ≤ V_H) (hV₂ : V₂ ≤ V_H)
    {dt : ℝ} (hdt : 0 < dt)
    {u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next : V}
    (hstep : IsPartiallyExplicitStep ι F G V₁ V₂ dt
      u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next)
    (hcond :
      let u_curr := u₁_curr + u₂_curr
      let u_next := u₁_next + u₂_next
      let cBar := infCoercivity V_H c
      let γ := strengthenedCauchySchwarz ι V₁ V₂
      varDeriv F u_next (u_next - u_curr) -
          varDeriv F (u₁_next + u₂_curr) (u_next - u_curr) ≤
        (cBar / 2) * ‖u_next - u_curr‖ ^ 2 +
          ((1 - γ) / dt - (1 + γ) * (B / 2)) *
            (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2)) :
    splittingEnergy ι F G V₁ V₂ dt u₁_curr u₁_next u₂_curr u₂_next ≤
      splittingEnergy ι F G V₁ V₂ dt u₁_prev u₁_curr u₂_prev u₂_curr := by
  rw [splittingEnergy_apply, splittingEnergy_apply]
  exact partiallyExplicit_energy_stability_lemma1 hF hG hF_lower hG_upper hV₁ hV₂ hdt hstep hcond

/-- Multi-step energy decay over `N` steps under the hypothesis of Lemma 4.1. -/
theorem partiallyExplicit_splittingEnergy_le_init_lemma1 {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c : V → ℝ} {B : ℝ}
    (hF_lower : IsSecondVarLowerBounded F c)
    (hG_upper : IsSecondVarL2UpperBounded ι G B)
    {V_H V₁ V₂ : Submodule ℝ V} (hV₁ : V₁ ≤ V_H) (hV₂ : V₂ ≤ V_H)
    {dt : ℝ} (hdt : 0 < dt)
    (u₁ u₂ : ℕ → V) (N : ℕ)
    (hsteps : ∀ n < N,
      IsPartiallyExplicitStep ι F G V₁ V₂ dt
        (u₁ n) (u₁ (n + 1)) (u₁ (n + 2)) (u₂ n) (u₂ (n + 1)) (u₂ (n + 2)))
    (hconds : ∀ n < N,
      let u_curr := u₁ (n + 1) + u₂ (n + 1)
      let u_next := u₁ (n + 2) + u₂ (n + 2)
      let cBar := infCoercivity V_H c
      let γ := strengthenedCauchySchwarz ι V₁ V₂
      varDeriv F u_next (u_next - u_curr) -
          varDeriv F (u₁ (n + 2) + u₂ (n + 1)) (u_next - u_curr) ≤
        (cBar / 2) * ‖u_next - u_curr‖ ^ 2 +
          ((1 - γ) / dt - (1 + γ) * (B / 2)) *
            (‖ι (u₁ (n + 2) - u₁ (n + 1))‖ ^ 2 + ‖ι (u₂ (n + 2) - u₂ (n + 1))‖ ^ 2)) :
    splittingEnergy ι F G V₁ V₂ dt (u₁ N) (u₁ (N + 1)) (u₂ N) (u₂ (N + 1)) ≤
      splittingEnergy ι F G V₁ V₂ dt (u₁ 0) (u₁ 1) (u₂ 0) (u₂ 1) := by
  induction N with
  | zero => exact le_rfl
  | succ k ih =>
    have hstep_k := hsteps k (Nat.lt_succ_self k)
    have hcond_k := hconds k (Nat.lt_succ_self k)
    have hle_k :=
      partiallyExplicit_splittingEnergy_le_lemma1 hF hG hF_lower hG_upper hV₁ hV₂ hdt
        hstep_k hcond_k
    exact hle_k.trans (ih (fun n hn ↦ hsteps n (Nat.lt_succ_of_lt hn))
      (fun n hn ↦ hconds n (Nat.lt_succ_of_lt hn)))

end PartiallyExplicitLemma1

end Papers.arxiv_2108_12580
