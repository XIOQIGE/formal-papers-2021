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

public import Papers.arxiv_2108_12580.EulerStability

/-!
# Splitting Stability: Lemma 4.2, Example 1, and Section 5 (`arXiv:2108.12580v1`)

This module formalizes Section 4 **Lemma 4.2** and **Example 1**
(`paper5.tex`, lines 540–610), Section 5.1 (`G = 0` discussion, lines 614–645), and Section 5.2 /
Section 6.3 (`G ≠ 0` partially explicit reaction `g(u_{H,1}^{n+1} + u_{H,2}^n)` variant, lines
648 & 1338–1346) from:

* Eric T. Chung, Yalchin Efendiev, Wing Tat Leung, Wenyuan Li,
  *"Contrast-independent partially explicit time discretizations for nonlinear multiscale
  problems"*, `arXiv:2108.12580v1`.

## Main declarations

* `Papers.arxiv_2108_12580.exists_partiallyExplicit_varDeriv_diff_eq_varHessian`,
  `Papers.arxiv_2108_12580.exists_partiallyExplicit_varDeriv_diff_le_mixedHessianNorm`,
  `Papers.arxiv_2108_12580.exists_partiallyExplicit_varDeriv_diff_young_le`,
  `Papers.arxiv_2108_12580.partiallyExplicit_lemma1_cond_of_lemma2_cond`,
  `Papers.arxiv_2108_12580.partiallyExplicit_energy_stability_lemma2`,
  `Papers.arxiv_2108_12580.partiallyExplicit_splittingEnergy_le_lemma2`,
  `Papers.arxiv_2108_12580.partiallyExplicit_splittingEnergy_le_init_lemma2`: full proof chain
  and statement of **Lemma 4.2** (`\label{lem:lem2}`, `paper5.tex`, lines 540–593).
* `Papers.arxiv_2108_12580.partiallyExplicit_quadraticEnergy_stability`: Section 4 Example 1
  quadratic diffusion energy stability under
  `(Δt / 2) * sup_{v₂ ∈ V_{H,2}} (‖v₂‖_V² / ‖v₂‖²) ≤ 1 - γ` (`paper5.tex`, lines 594–610).
* `Papers.arxiv_2108_12580.partiallyExplicit_zeroReaction_lemma1`,
  `Papers.arxiv_2108_12580.partiallyExplicit_zeroReaction_lemma2`: Section 5.1 `G = 0`
  stability conditions (`paper5.tex`, eq. (5.1), lines 614–645).
* `Papers.arxiv_2108_12580.partiallyExplicitReaction_energy_stability_lemma1`,
  `Papers.arxiv_2108_12580.partiallyExplicitReaction_energy_stability_lemma2`: Section 5.2 and
  Section 6.3 energy stability for the partially explicit reaction scheme with
  `g(u_{H,1}^{n+1} + u_{H,2}^n)` (`paper5.tex`, lines 648 & 1338–1346).
-/

public section

namespace Papers.arxiv_2108_12580

open Set

open scoped InnerProductSpace

universe u v

/-! ### Section 4: Proof of Lemma 4.2, Example 1, and Section 5 / 6.3 Discussions -/

section PartiallyExplicitLemma2

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Step 1 of Lemma 4.2 (`paper5.tex`, lines 565–570): there exists `λ̃ ∈ (0, 1)` such that for
`ξ̃^n = (1 - λ̃) u_H^{n+1} + λ̃ (u_{H,1}^{n+1} + u_{H,2}^n) ∈ V_H`,
`(f(u_H^{n+1}) - f(u_{H,1}^{n+1} + u_{H,2}^n), u_H^{n+1} - u_H^n) =`
`δ²F(ξ̃^n)(u_{H,2}^{n+1} - u_{H,2}^n, u_H^{n+1} - u_H^n)`. -/
theorem exists_partiallyExplicit_varDeriv_diff_eq_varHessian {F : V → ℝ}
    (hF : ContDiff ℝ 2 F) {V_H V₁ V₂ : Submodule ℝ V} (hV₁ : V₁ ≤ V_H) (hV₂ : V₂ ≤ V_H)
    {u₁_curr u₁_next u₂_curr u₂_next : V}
    (hu₁n : u₁_next ∈ V₁) (hu₂c : u₂_curr ∈ V₂) (hu₂n : u₂_next ∈ V₂) :
    let u_curr := u₁_curr + u₂_curr
    let u_next := u₁_next + u₂_next
    ∃ lam ∈ Ioo (0 : ℝ) 1,
      let ξ_tilde := (1 - lam) • u_next + lam • (u₁_next + u₂_curr)
      ξ_tilde ∈ V_H ∧
      varDeriv F u_next (u_next - u_curr) -
          varDeriv F (u₁_next + u₂_curr) (u_next - u_curr) =
        varHessian F ξ_tilde (u₂_next - u₂_curr) (u_next - u_curr) := by
  let u_curr := u₁_curr + u₂_curr
  let u_next := u₁_next + u₂_next
  obtain ⟨lam, hlam, hMVT⟩ :=
    exists_varDeriv_sub_eq_varHessian hF u_next (u₁_next + u₂_curr) (u_next - u_curr)
  have hu_next_mem : u_next ∈ V_H := V_H.add_mem (hV₁ hu₁n) (hV₂ hu₂n)
  have hu_mid_mem : u₁_next + u₂_curr ∈ V_H := V_H.add_mem (hV₁ hu₁n) (hV₂ hu₂c)
  refine ⟨lam, hlam, convexCombo_mem hu_next_mem hu_mid_mem lam, ?_⟩
  have hsub : u_next - (u₁_next + u₂_curr) = u₂_next - u₂_curr := by
    dsimp [u_next]
    abel
  dsimp only [u_curr, u_next] at hMVT ⊢
  rwa [hsub] at hMVT

/-- Step 2 of Lemma 4.2 (`paper5.tex`, lines 570–572): bounding
`(f(u_H^{n+1}) - f(u_{H,1}^{n+1} + u_{H,2}^n), u_H^{n+1} - u_H^n)` by
`C₂(ξ̃^n) ‖u_H^{n+1} - u_H^n‖_V ‖u_{H,2}^{n+1} - u_{H,2}^n‖_V`. -/
theorem exists_partiallyExplicit_varDeriv_diff_le_mixedHessianNorm {F : V → ℝ}
    (hF : ContDiff ℝ 2 F) {C : V → ℝ} (hF_upper : IsSecondVarUpperBounded F C)
    {V_H V₁ V₂ : Submodule ℝ V} (hV₁ : V₁ ≤ V_H) (hV₂ : V₂ ≤ V_H)
    {u₁_curr u₁_next u₂_curr u₂_next : V}
    (hu₁c : u₁_curr ∈ V₁) (hu₁n : u₁_next ∈ V₁) (hu₂c : u₂_curr ∈ V₂) (hu₂n : u₂_next ∈ V₂) :
    let u_curr := u₁_curr + u₂_curr
    let u_next := u₁_next + u₂_next
    ∃ lam ∈ Ioo (0 : ℝ) 1,
      let ξ_tilde := (1 - lam) • u_next + lam • (u₁_next + u₂_curr)
      ξ_tilde ∈ V_H ∧
      varDeriv F u_next (u_next - u_curr) -
          varDeriv F (u₁_next + u₂_curr) (u_next - u_curr) ≤
        mixedHessianNorm F V_H V₂ ξ_tilde * (‖u_next - u_curr‖ * ‖u₂_next - u₂_curr‖) := by
  obtain ⟨lam, hlam, hξ_mem, hEq⟩ :=
    exists_partiallyExplicit_varDeriv_diff_eq_varHessian hF hV₁ hV₂ hu₁n hu₂c hu₂n
  refine ⟨lam, hlam, hξ_mem, ?_⟩
  have hu_diff_mem : (u₁_next + u₂_next) - (u₁_curr + u₂_curr) ∈ V_H :=
    V_H.sub_mem (V_H.add_mem (hV₁ hu₁n) (hV₂ hu₂n)) (V_H.add_mem (hV₁ hu₁c) (hV₂ hu₂c))
  have hu₂_diff_mem : u₂_next - u₂_curr ∈ V₂ := V₂.sub_mem hu₂n hu₂c
  rw [hEq]
  exact varHessian_le_mixedHessianNorm hF_upper V_H V₂ _ hu_diff_mem hu₂_diff_mem

/-- Step 3 of Lemma 4.2 (`paper5.tex`, lines 574–580): applying weighted Young's inequality gives
`(f(u_H^{n+1}) - f(u_{H,1}^{n+1} + u_{H,2}^n), u_H^{n+1} - u_H^n) ≤`
`(c̄ / 2) ‖u_H^{n+1} - u_H^n‖_V² + (C₂(ξ̃^n)² / (2 c̄)) ‖u_{H,2}^{n+1} - u_{H,2}^n‖_V²`. -/
theorem exists_partiallyExplicit_varDeriv_diff_young_le {F : V → ℝ}
    (hF : ContDiff ℝ 2 F) {c C : V → ℝ} (hF_upper : IsSecondVarUpperBounded F C)
    {V_H V₁ V₂ : Submodule ℝ V} (hV₁ : V₁ ≤ V_H) (hV₂ : V₂ ≤ V_H)
    (hcBar : 0 < infCoercivity V_H c)
    {u₁_curr u₁_next u₂_curr u₂_next : V}
    (hu₁c : u₁_curr ∈ V₁) (hu₁n : u₁_next ∈ V₁) (hu₂c : u₂_curr ∈ V₂) (hu₂n : u₂_next ∈ V₂) :
    let u_curr := u₁_curr + u₂_curr
    let u_next := u₁_next + u₂_next
    let cBar := infCoercivity V_H c
    ∃ lam ∈ Ioo (0 : ℝ) 1,
      let ξ_tilde := (1 - lam) • u_next + lam • (u₁_next + u₂_curr)
      ξ_tilde ∈ V_H ∧
      varDeriv F u_next (u_next - u_curr) -
          varDeriv F (u₁_next + u₂_curr) (u_next - u_curr) ≤
        (cBar / 2) * ‖u_next - u_curr‖ ^ 2 +
          (mixedHessianNorm F V_H V₂ ξ_tilde ^ 2 / (2 * cBar)) * ‖u₂_next - u₂_curr‖ ^ 2 := by
  obtain ⟨lam, hlam, hξ_mem, hBound⟩ :=
    exists_partiallyExplicit_varDeriv_diff_le_mixedHessianNorm hF hF_upper hV₁ hV₂
      hu₁c hu₁n hu₂c hu₂n
  refine ⟨lam, hlam, hξ_mem, ?_⟩
  let cBar := infCoercivity V_H c
  let u_curr := u₁_curr + u₂_curr
  let u_next := u₁_next + u₂_next
  let ξ_tilde := (1 - lam) • u_next + lam • (u₁_next + u₂_curr)
  let C₂ := mixedHessianNorm F V_H V₂ ξ_tilde
  have hyoung :
      C₂ * (‖u_next - u_curr‖ * ‖u₂_next - u₂_curr‖) ≤
        (cBar / 2) * ‖u_next - u_curr‖ ^ 2 + (C₂ ^ 2 / (2 * cBar)) * ‖u₂_next - u₂_curr‖ ^ 2 := by
    have hsq : 0 ≤ (cBar * ‖u_next - u_curr‖ - C₂ * ‖u₂_next - u₂_curr‖) ^ 2 := sq_nonneg _
    have hmul_pos : 0 < 2 * cBar := by linarith
    have hprod :
        2 * cBar * ((cBar / 2) * ‖u_next - u_curr‖ ^ 2 +
          (C₂ ^ 2 / (2 * cBar)) * ‖u₂_next - u₂_curr‖ ^ 2 -
          C₂ * (‖u_next - u_curr‖ * ‖u₂_next - u₂_curr‖)) =
        (cBar * ‖u_next - u_curr‖ - C₂ * ‖u₂_next - u₂_curr‖) ^ 2 := by
      have hcne : cBar ≠ 0 := ne_of_gt hcBar
      field_simp [hcne]
      ring
    nlinarith
  exact hBound.trans hyoung

/-- Step 4 of Lemma 4.2 (`paper5.tex`, lines 581–591): under the stability condition (4.2),
`(C̄₂² / (2 c̄)) sup_{v₂ ∈ V_{H,2}} (‖v₂‖_V² / ‖v₂‖²) + (1 + γ) (B / 2) ≤ (1 - γ) / Δt`,
the hypothesis of Lemma 4.1 holds. -/
theorem partiallyExplicit_lemma1_cond_of_lemma2_cond {ι : V →L[ℝ] H} {F : V → ℝ}
    (hF : ContDiff ℝ 2 F) {c C : V → ℝ} {B : ℝ}
    (hF_upper : IsSecondVarUpperBounded F C)
    {V_H V₁ V₂ : Submodule ℝ V} (hV₁ : V₁ ≤ V_H) (hV₂ : V₂ ≤ V_H)
    (hinj₂ : ∀ v₂ ∈ V₂, ι v₂ = 0 → v₂ = 0)
    (hcBar : 0 < infCoercivity V_H c)
    (hC₂_bdd : BddAbove (mixedHessianNorm F V_H V₂ '' (V_H : Set V)))
    (hΛ₂_bdd : BddAbove {r : ℝ | ∃ v₂ ∈ V₂, r = ‖v₂‖ ^ 2 / ‖ι v₂‖ ^ 2})
    {dt : ℝ}
    (hstab :
      let cBar := infCoercivity V_H c
      let C₂Bar := supMixedHessianNorm F V_H V₂
      let γ := strengthenedCauchySchwarz ι V₁ V₂
      (C₂Bar ^ 2 / (2 * cBar)) * subspaceInverseRatio ι V₂ + (1 + γ) * (B / 2) ≤ (1 - γ) / dt)
    {u₁_curr u₁_next u₂_curr u₂_next : V}
    (hu₁c : u₁_curr ∈ V₁) (hu₁n : u₁_next ∈ V₁) (hu₂c : u₂_curr ∈ V₂) (hu₂n : u₂_next ∈ V₂) :
    let u_curr := u₁_curr + u₂_curr
    let u_next := u₁_next + u₂_next
    let cBar := infCoercivity V_H c
    let γ := strengthenedCauchySchwarz ι V₁ V₂
    varDeriv F u_next (u_next - u_curr) -
        varDeriv F (u₁_next + u₂_curr) (u_next - u_curr) ≤
      (cBar / 2) * ‖u_next - u_curr‖ ^ 2 +
        ((1 - γ) / dt - (1 + γ) * (B / 2)) *
          (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) := by
  obtain ⟨lam, _, hξ_mem, hYoung⟩ :=
    exists_partiallyExplicit_varDeriv_diff_young_le hF hF_upper hV₁ hV₂ hcBar
      hu₁c hu₁n hu₂c hu₂n
  let cBar := infCoercivity V_H c
  let C₂Bar := supMixedHessianNorm F V_H V₂
  let γ := strengthenedCauchySchwarz ι V₁ V₂
  let u_curr := u₁_curr + u₂_curr
  let u_next := u₁_next + u₂_next
  let ξ_tilde := (1 - lam) • u_next + lam • (u₁_next + u₂_curr)
  have hC₂_nonneg : 0 ≤ mixedHessianNorm F V_H V₂ ξ_tilde :=
    mixedHessianNorm_nonneg hF_upper V_H V₂ ξ_tilde
  have hC₂_le : mixedHessianNorm F V_H V₂ ξ_tilde ≤ C₂Bar :=
    mixedHessianNorm_le_supMixedHessianNorm F V_H V₂ hC₂_bdd hξ_mem
  have hC₂_sq_le : mixedHessianNorm F V_H V₂ ξ_tilde ^ 2 ≤ C₂Bar ^ 2 :=
    sq_le_sq' (by linarith) hC₂_le
  have hdiv_le :
      mixedHessianNorm F V_H V₂ ξ_tilde ^ 2 / (2 * cBar) ≤ C₂Bar ^ 2 / (2 * cBar) :=
    div_le_div_of_nonneg_right hC₂_sq_le (by linarith)
  have hinv₂ :
      ‖u₂_next - u₂_curr‖ ^ 2 ≤ subspaceInverseRatio ι V₂ * ‖ι (u₂_next - u₂_curr)‖ ^ 2 :=
    norm_sq_le_subspaceInverseRatio_mul ι V₂ hinj₂ hΛ₂_bdd (V₂.sub_mem hu₂n hu₂c)
  have hC₂Bar_div_nonneg : 0 ≤ C₂Bar ^ 2 / (2 * cBar) :=
    div_nonneg (sq_nonneg _) (by linarith)
  have hΛ₂_nonneg : 0 ≤ subspaceInverseRatio ι V₂ :=
    subspaceInverseRatio_nonneg ι V₂ hΛ₂_bdd
  have hcoef_nonneg : 0 ≤ (C₂Bar ^ 2 / (2 * cBar)) * subspaceInverseRatio ι V₂ :=
    mul_nonneg hC₂Bar_div_nonneg hΛ₂_nonneg
  have hcoef_le :
      (C₂Bar ^ 2 / (2 * cBar)) * subspaceInverseRatio ι V₂ ≤
        (1 - γ) / dt - (1 + γ) * (B / 2) := by
    dsimp only [cBar, C₂Bar, γ] at hstab ⊢
    linarith
  have hrhs_nonneg : 0 ≤ (1 - γ) / dt - (1 + γ) * (B / 2) :=
    hcoef_nonneg.trans hcoef_le
  have hstep1 :
      (mixedHessianNorm F V_H V₂ ξ_tilde ^ 2 / (2 * cBar)) * ‖u₂_next - u₂_curr‖ ^ 2 ≤
        (C₂Bar ^ 2 / (2 * cBar)) * ‖u₂_next - u₂_curr‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)
  have hstep2 :
      (C₂Bar ^ 2 / (2 * cBar)) * ‖u₂_next - u₂_curr‖ ^ 2 ≤
        ((C₂Bar ^ 2 / (2 * cBar)) * subspaceInverseRatio ι V₂) * ‖ι (u₂_next - u₂_curr)‖ ^ 2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hinv₂ hC₂Bar_div_nonneg
  have hstep3 :
      ((C₂Bar ^ 2 / (2 * cBar)) * subspaceInverseRatio ι V₂) * ‖ι (u₂_next - u₂_curr)‖ ^ 2 ≤
        ((1 - γ) / dt - (1 + γ) * (B / 2)) * ‖ι (u₂_next - u₂_curr)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _)
  have hstep4 :
      ((1 - γ) / dt - (1 + γ) * (B / 2)) * ‖ι (u₂_next - u₂_curr)‖ ^ 2 ≤
        ((1 - γ) / dt - (1 + γ) * (B / 2)) *
          (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) := by
    have h1 : 0 ≤ ‖ι (u₁_next - u₁_curr)‖ ^ 2 := sq_nonneg _
    nlinarith
  dsimp only [u_curr, u_next, cBar, γ] at hYoung ⊢
  linarith

/-- **Lemma 4.2** (`paper5.tex`, Section 4, lines 540–556, proof lines
558–593): if the multiscale space-splitting stability condition
`(C̄₂² / (2 c̄)) sup_{v₂ ∈ V_{H,2}} (‖v₂‖_V² / ‖v₂‖²) + (1 + γ) (B / 2) ≤ (1 - γ) / Δt`
holds, where `c̄ = inf_{u ∈ V_H} c(u)`, `C̄₂ = sup_{ξ ∈ V_H} C₂(ξ)`, and
`C₂(ξ) = sup_{v ∈ V_H, w ∈ V_{H,2}} δ²F(ξ)(w, v) / (‖v‖_V ‖w‖_V)`, then the partially explicit
scheme satisfies the energy stability inequality
`(γ / (2 Δt)) ∑_i ‖u_{H,i}^{n+1} - u_{H,i}^n‖² + F(u_H^{n+1}) + G(u_H^{n+1}) ≤`
`(γ / (2 Δt)) ∑_i ‖u_{H,i}^n - u_{H,i}^{n-1}‖² + F(u_H^n) + G(u_H^n)`. -/
theorem partiallyExplicit_energy_stability_lemma2 {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c C : V → ℝ} {B : ℝ}
    (hF_lower : IsSecondVarLowerBounded F c)
    (hF_upper : IsSecondVarUpperBounded F C)
    (hG_upper : IsSecondVarL2UpperBounded ι G B)
    {V_H V₁ V₂ : Submodule ℝ V} (hV₁ : V₁ ≤ V_H) (hV₂ : V₂ ≤ V_H)
    (hinj₂ : ∀ v₂ ∈ V₂, ι v₂ = 0 → v₂ = 0)
    (hcBar : 0 < infCoercivity V_H c)
    (hC₂_bdd : BddAbove (mixedHessianNorm F V_H V₂ '' (V_H : Set V)))
    (hΛ₂_bdd : BddAbove {r : ℝ | ∃ v₂ ∈ V₂, r = ‖v₂‖ ^ 2 / ‖ι v₂‖ ^ 2})
    {dt : ℝ} (hdt : 0 < dt)
    (hstab :
      let cBar := infCoercivity V_H c
      let C₂Bar := supMixedHessianNorm F V_H V₂
      let γ := strengthenedCauchySchwarz ι V₁ V₂
      (C₂Bar ^ 2 / (2 * cBar)) * subspaceInverseRatio ι V₂ + (1 + γ) * (B / 2) ≤ (1 - γ) / dt)
    {u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next : V}
    (hstep : IsPartiallyExplicitStep ι F G V₁ V₂ dt
      u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next) :
    let u_curr := u₁_curr + u₂_curr
    let u_next := u₁_next + u₂_next
    let γ := strengthenedCauchySchwarz ι V₁ V₂
    (γ / (2 * dt)) * (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) +
      F u_next + G u_next ≤
    (γ / (2 * dt)) * (‖ι (u₁_curr - u₁_prev)‖ ^ 2 + ‖ι (u₂_curr - u₂_prev)‖ ^ 2) +
      F u_curr + G u_curr := by
  have hstep' := hstep
  rw [isPartiallyExplicitStep_iff] at hstep'
  rcases hstep' with ⟨_, hu₁c, hu₁n, _, hu₂c, hu₂n, _, _⟩
  have hcond :=
    partiallyExplicit_lemma1_cond_of_lemma2_cond hF hF_upper hV₁ hV₂ hinj₂ hcBar hC₂_bdd hΛ₂_bdd
      hstab hu₁c hu₁n hu₂c hu₂n
  exact partiallyExplicit_energy_stability_lemma1 hF hG hF_lower hG_upper hV₁ hV₂ hdt hstep hcond

/-- Formulation of **Lemma 4.2** in terms of `splittingEnergy`. -/
theorem partiallyExplicit_splittingEnergy_le_lemma2 {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c C : V → ℝ} {B : ℝ}
    (hF_lower : IsSecondVarLowerBounded F c)
    (hF_upper : IsSecondVarUpperBounded F C)
    (hG_upper : IsSecondVarL2UpperBounded ι G B)
    {V_H V₁ V₂ : Submodule ℝ V} (hV₁ : V₁ ≤ V_H) (hV₂ : V₂ ≤ V_H)
    (hinj₂ : ∀ v₂ ∈ V₂, ι v₂ = 0 → v₂ = 0)
    (hcBar : 0 < infCoercivity V_H c)
    (hC₂_bdd : BddAbove (mixedHessianNorm F V_H V₂ '' (V_H : Set V)))
    (hΛ₂_bdd : BddAbove {r : ℝ | ∃ v₂ ∈ V₂, r = ‖v₂‖ ^ 2 / ‖ι v₂‖ ^ 2})
    {dt : ℝ} (hdt : 0 < dt)
    (hstab :
      let cBar := infCoercivity V_H c
      let C₂Bar := supMixedHessianNorm F V_H V₂
      let γ := strengthenedCauchySchwarz ι V₁ V₂
      (C₂Bar ^ 2 / (2 * cBar)) * subspaceInverseRatio ι V₂ + (1 + γ) * (B / 2) ≤ (1 - γ) / dt)
    {u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next : V}
    (hstep : IsPartiallyExplicitStep ι F G V₁ V₂ dt
      u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next) :
    splittingEnergy ι F G V₁ V₂ dt u₁_curr u₁_next u₂_curr u₂_next ≤
      splittingEnergy ι F G V₁ V₂ dt u₁_prev u₁_curr u₂_prev u₂_curr := by
  rw [splittingEnergy_apply, splittingEnergy_apply]
  exact partiallyExplicit_energy_stability_lemma2 hF hG hF_lower hF_upper hG_upper hV₁ hV₂ hinj₂
    hcBar hC₂_bdd hΛ₂_bdd hdt hstab hstep

/-- Multi-step energy decay over `N` steps under the stability condition (4.2) of Lemma 4.2. -/
theorem partiallyExplicit_splittingEnergy_le_init_lemma2 {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c C : V → ℝ} {B : ℝ}
    (hF_lower : IsSecondVarLowerBounded F c)
    (hF_upper : IsSecondVarUpperBounded F C)
    (hG_upper : IsSecondVarL2UpperBounded ι G B)
    {V_H V₁ V₂ : Submodule ℝ V} (hV₁ : V₁ ≤ V_H) (hV₂ : V₂ ≤ V_H)
    (hinj₂ : ∀ v₂ ∈ V₂, ι v₂ = 0 → v₂ = 0)
    (hcBar : 0 < infCoercivity V_H c)
    (hC₂_bdd : BddAbove (mixedHessianNorm F V_H V₂ '' (V_H : Set V)))
    (hΛ₂_bdd : BddAbove {r : ℝ | ∃ v₂ ∈ V₂, r = ‖v₂‖ ^ 2 / ‖ι v₂‖ ^ 2})
    {dt : ℝ} (hdt : 0 < dt)
    (hstab :
      let cBar := infCoercivity V_H c
      let C₂Bar := supMixedHessianNorm F V_H V₂
      let γ := strengthenedCauchySchwarz ι V₁ V₂
      (C₂Bar ^ 2 / (2 * cBar)) * subspaceInverseRatio ι V₂ + (1 + γ) * (B / 2) ≤ (1 - γ) / dt)
    (u₁ u₂ : ℕ → V) (N : ℕ)
    (hsteps : ∀ n < N,
      IsPartiallyExplicitStep ι F G V₁ V₂ dt
        (u₁ n) (u₁ (n + 1)) (u₁ (n + 2)) (u₂ n) (u₂ (n + 1)) (u₂ (n + 2))) :
    splittingEnergy ι F G V₁ V₂ dt (u₁ N) (u₁ (N + 1)) (u₂ N) (u₂ (N + 1)) ≤
      splittingEnergy ι F G V₁ V₂ dt (u₁ 0) (u₁ 1) (u₂ 0) (u₂ 1) := by
  induction N with
  | zero => exact le_rfl
  | succ k ih =>
    have hstep_k := hsteps k (Nat.lt_succ_self k)
    have hle_k :=
      partiallyExplicit_splittingEnergy_le_lemma2 hF hG hF_lower hF_upper hG_upper hV₁ hV₂ hinj₂
        hcBar hC₂_bdd hΛ₂_bdd hdt hstab hstep_k
    exact hle_k.trans (ih fun n hn ↦ hsteps n (Nat.lt_succ_of_lt hn))

/-- **Section 4 Example 1** (`paper5.tex`, lines 594–610): for the quadratic energy
`F(u) = (1 / 2) * a(u, u)` where `a` is symmetric, coercive (`‖v‖_V² ≤ a(v, v)`), and bounded
(`|a(w, v)| ≤ ‖v‖_V ‖w‖_V`) with `G = 0`, we have `c̄ = 1`, `C₂(ξ) ≤ 1`, and the partially
explicit scheme is energy stable whenever
`(Δt / 2) * sup_{v₂ ∈ V_{H,2}} (‖v₂‖_V² / ‖v₂‖²) ≤ 1 - γ`. -/
theorem partiallyExplicit_quadraticEnergy_stability {ι : V →L[ℝ] H}
    (a : V →L[ℝ] V →L[ℝ] ℝ) (hsym : ∀ u v : V, a u v = a v u)
    (hcoer : ∀ v : V, ‖v‖ ^ 2 ≤ a v v)
    (hbnd : ∀ w v : V, |a w v| ≤ ‖v‖ * ‖w‖)
    {V₁ V₂ : Submodule ℝ V}
    (hinj₂ : ∀ v₂ ∈ V₂, ι v₂ = 0 → v₂ = 0)
    (hΛ₂_bdd : BddAbove {r : ℝ | ∃ v₂ ∈ V₂, r = ‖v₂‖ ^ 2 / ‖ι v₂‖ ^ 2})
    {dt : ℝ} (hdt : 0 < dt)
    (hstab : (dt / 2) * subspaceInverseRatio ι V₂ ≤ 1 - strengthenedCauchySchwarz ι V₁ V₂)
    {u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next : V}
    (hstep : IsPartiallyExplicitStep ι (quadraticEnergy a) (fun _ ↦ 0) V₁ V₂ dt
      u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next) :
    let u_curr := u₁_curr + u₂_curr
    let u_next := u₁_next + u₂_next
    let γ := strengthenedCauchySchwarz ι V₁ V₂
    (γ / (2 * dt)) * (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) +
      quadraticEnergy a u_next ≤
    (γ / (2 * dt)) * (‖ι (u₁_curr - u₁_prev)‖ ^ 2 + ‖ι (u₂_curr - u₂_prev)‖ ^ 2) +
      quadraticEnergy a u_curr := by
  let u_curr := u₁_curr + u₂_curr
  let u_next := u₁_next + u₂_next
  let γ := strengthenedCauchySchwarz ι V₁ V₂
  have hsum := partiallyExplicit_tested_sum hstep
  rw [isPartiallyExplicitStep_iff] at hstep
  rcases hstep with ⟨hu₁p, hu₁c, hu₁n, hu₂p, hu₂c, hu₂n, _, _⟩
  have htime := partiallyExplicit_time_diff_lower_bound ι hdt hu₁p hu₁c hu₁n hu₂p hu₂c hu₂n
  have hG0 : ∀ x v : V, varDeriv (fun _ : V ↦ (0 : ℝ)) x v = 0 := by
    intro x v
    simp [varDeriv_apply]
  have hquad_taylor :
      quadraticEnergy a u_curr =
        quadraticEnergy a u_next - a u_next (u_next - u_curr) +
          (1 / 2 : ℝ) * a (u_next - u_curr) (u_next - u_curr) := by
    simp only [quadraticEnergy_apply, map_sub, sub_apply, hsym u_curr u_next]
    ring
  have hdiff_a :
      varDeriv (quadraticEnergy a) u_next (u_next - u_curr) -
        varDeriv (quadraticEnergy a) (u₁_next + u₂_curr) (u_next - u_curr) =
      a (u₂_next - u₂_curr) (u_next - u_curr) := by
    rw [varDeriv_quadraticEnergy a hsym, varDeriv_quadraticEnergy a hsym]
    have hsub : u_next - (u₁_next + u₂_curr) = u₂_next - u₂_curr := by
      dsimp [u_next]
      abel
    rw [← hsub, a.map_sub, sub_apply]
  have ha_le :
      a (u₂_next - u₂_curr) (u_next - u_curr) ≤
        (1 / 2 : ℝ) * ‖u_next - u_curr‖ ^ 2 + (1 / 2 : ℝ) * ‖u₂_next - u₂_curr‖ ^ 2 := by
    have hab := (le_abs_self _).trans (hbnd (u₂_next - u₂_curr) (u_next - u_curr))
    have hsq : 0 ≤ (‖u_next - u_curr‖ - ‖u₂_next - u₂_curr‖) ^ 2 := sq_nonneg _
    nlinarith
  have hinv₂ :
      ‖u₂_next - u₂_curr‖ ^ 2 ≤ subspaceInverseRatio ι V₂ * ‖ι (u₂_next - u₂_curr)‖ ^ 2 :=
    norm_sq_le_subspaceInverseRatio_mul ι V₂ hinj₂ hΛ₂_bdd (V₂.sub_mem hu₂n hu₂c)
  have hstab_div : (1 / 2 : ℝ) * subspaceInverseRatio ι V₂ ≤ (1 - γ) / dt := by
    rw [le_div_iff₀ hdt]
    linarith
  have hΛ₂_nonneg : 0 ≤ (1 - γ) / dt :=
    (mul_nonneg (by norm_num) (subspaceInverseRatio_nonneg ι V₂ hΛ₂_bdd)).trans hstab_div
  have hcoer_d : ‖u_next - u_curr‖ ^ 2 ≤ a (u_next - u_curr) (u_next - u_curr) :=
    hcoer (u_next - u_curr)
  have hγ_split :
      (γ / (2 * dt)) + ((1 - γ) / dt) = (2 - γ) / (2 * dt) := by
    field_simp [ne_of_gt hdt]
    ring
  have hterm₂ :
      (1 / 2 : ℝ) * ‖u₂_next - u₂_curr‖ ^ 2 ≤
        ((1 - γ) / dt) * (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) := by
    have h1 : (1 / 2 : ℝ) * ‖u₂_next - u₂_curr‖ ^ 2 ≤
        ((1 / 2 : ℝ) * subspaceInverseRatio ι V₂) * ‖ι (u₂_next - u₂_curr)‖ ^ 2 := by
      linarith
    have h2 : ((1 / 2 : ℝ) * subspaceInverseRatio ι V₂) * ‖ι (u₂_next - u₂_curr)‖ ^ 2 ≤
        ((1 - γ) / dt) * ‖ι (u₂_next - u₂_curr)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hstab_div (sq_nonneg _)
    have h3 : 0 ≤ ‖ι (u₁_next - u₁_curr)‖ ^ 2 := sq_nonneg _
    nlinarith
  have hF_u_next :
      varDeriv (quadraticEnergy a) u_next (u_next - u_curr) = a u_next (u_next - u_curr) := by
    rw [varDeriv_quadraticEnergy a hsym]
  dsimp only [u_curr, u_next, γ] at hsum htime hquad_taylor hdiff_a ha_le
  dsimp only [u_curr, u_next, γ] at hcoer_d hγ_split hterm₂ hF_u_next ⊢
  rw [hG0] at hsum
  nlinarith

/-- **Section 5.1 Discussion (`G = 0` case, first condition)** (`paper5.tex`, eq. (5.1), lines
619–625): when `G = 0`, if
`(f(u_{H,1}^{n+1} + u_{H,2}^{n+1}) - f(u_{H,1}^{n+1} + u_{H,2}^n), u_H^{n+1} - u_H^n) ≤`
`(c̄ / 2) ‖u_H^{n+1} - u_H^n‖_V² + ((1 - γ) / Δt) ∑_i ‖u_{H,i}^{n+1} - u_{H,i}^n‖²`,
then `(γ / (2 Δt)) ∑_i ‖u_{H,i}^{n+1} - u_{H,i}^n‖² + F(u_H^{n+1}) ≤`
`(γ / (2 Δt)) ∑_i ‖u_{H,i}^n - u_{H,i}^{n-1}‖² + F(u_H^n)`. -/
theorem partiallyExplicit_zeroReaction_lemma1 {ι : V →L[ℝ] H} {F : V → ℝ}
    (hF : ContDiff ℝ 2 F) {c : V → ℝ}
    (hF_lower : IsSecondVarLowerBounded F c)
    {V_H V₁ V₂ : Submodule ℝ V} (hV₁ : V₁ ≤ V_H) (hV₂ : V₂ ≤ V_H)
    {dt : ℝ} (hdt : 0 < dt)
    {u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next : V}
    (hstep : IsPartiallyExplicitStep ι F (fun _ ↦ 0) V₁ V₂ dt
      u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next)
    (hcond :
      let u_curr := u₁_curr + u₂_curr
      let u_next := u₁_next + u₂_next
      let cBar := infCoercivity V_H c
      let γ := strengthenedCauchySchwarz ι V₁ V₂
      varDeriv F u_next (u_next - u_curr) -
          varDeriv F (u₁_next + u₂_curr) (u_next - u_curr) ≤
        (cBar / 2) * ‖u_next - u_curr‖ ^ 2 +
          ((1 - γ) / dt) * (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2)) :
    let u_curr := u₁_curr + u₂_curr
    let u_next := u₁_next + u₂_next
    let γ := strengthenedCauchySchwarz ι V₁ V₂
    (γ / (2 * dt)) * (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) + F u_next ≤
    (γ / (2 * dt)) * (‖ι (u₁_curr - u₁_prev)‖ ^ 2 + ‖ι (u₂_curr - u₂_prev)‖ ^ 2) + F u_curr := by
  let u_curr := u₁_curr + u₂_curr
  let u_next := u₁_next + u₂_next
  let γ := strengthenedCauchySchwarz ι V₁ V₂
  obtain ⟨lam₁, _, hTayF⟩ := exists_taylor_backward_lagrange hF u_curr u_next
  have hsum := partiallyExplicit_tested_sum hstep
  rw [isPartiallyExplicitStep_iff] at hstep
  rcases hstep with ⟨hu₁p, hu₁c, hu₁n, hu₂p, hu₂c, hu₂n, _, _⟩
  rw [isSecondVarLowerBounded_iff] at hF_lower
  have htime := partiallyExplicit_time_diff_lower_bound ι hdt hu₁p hu₁c hu₁n hu₂p hu₂c hu₂n
  have hG0 : varDeriv (fun _ : V ↦ (0 : ℝ)) u_curr (u_next - u_curr) = 0 := by
    simp [varDeriv_apply]
  let ξ₁ := (1 - lam₁) • u_next + lam₁ • u_curr
  have hξ₁_mem : ξ₁ ∈ V_H :=
    convexCombo_mem (V_H.add_mem (hV₁ hu₁n) (hV₂ hu₂n)) (V_H.add_mem (hV₁ hu₁c) (hV₂ hu₂c)) lam₁
  have hcBar_le : infCoercivity V_H c ≤ c ξ₁ := infCoercivity_le V_H hF_lower.1 hξ₁_mem
  have hFc : infCoercivity V_H c * ‖u_next - u_curr‖ ^ 2 ≤
      varHessian F ξ₁ (u_next - u_curr) (u_next - u_curr) :=
    (mul_le_mul_of_nonneg_right hcBar_le (sq_nonneg _)).trans
      (hF_lower.2 ξ₁ (u_next - u_curr))
  have hγ_split :
      (γ / (2 * dt)) + ((1 - γ) / dt) = (2 - γ) / (2 * dt) := by
    field_simp [ne_of_gt hdt]
    ring
  dsimp only [u_curr, u_next, γ, ξ₁] at hTayF hsum htime hG0 hFc hγ_split hcond ⊢
  rw [hG0] at hsum
  nlinarith

/-- **Section 5.1 Discussion (`G = 0` case, second condition)** (`paper5.tex`, line 642):
when `G = 0`, if `(C̄₂² / (2 c̄)) sup_{v₂ ∈ V_{H,2}} (‖v₂‖_V² / ‖v₂‖²) ≤ (1 - γ) / Δt`, then
`(γ / (2 Δt)) ∑_i ‖u_{H,i}^{n+1} - u_{H,i}^n‖² + F(u_H^{n+1}) ≤`
`(γ / (2 Δt)) ∑_i ‖u_{H,i}^n - u_{H,i}^{n-1}‖² + F(u_H^n)`. -/
theorem partiallyExplicit_zeroReaction_lemma2 {ι : V →L[ℝ] H} {F : V → ℝ}
    (hF : ContDiff ℝ 2 F) {c C : V → ℝ}
    (hF_lower : IsSecondVarLowerBounded F c)
    (hF_upper : IsSecondVarUpperBounded F C)
    {V_H V₁ V₂ : Submodule ℝ V} (hV₁ : V₁ ≤ V_H) (hV₂ : V₂ ≤ V_H)
    (hinj₂ : ∀ v₂ ∈ V₂, ι v₂ = 0 → v₂ = 0)
    (hcBar : 0 < infCoercivity V_H c)
    (hC₂_bdd : BddAbove (mixedHessianNorm F V_H V₂ '' (V_H : Set V)))
    (hΛ₂_bdd : BddAbove {r : ℝ | ∃ v₂ ∈ V₂, r = ‖v₂‖ ^ 2 / ‖ι v₂‖ ^ 2})
    {dt : ℝ} (hdt : 0 < dt)
    (hstab :
      let cBar := infCoercivity V_H c
      let C₂Bar := supMixedHessianNorm F V_H V₂
      let γ := strengthenedCauchySchwarz ι V₁ V₂
      (C₂Bar ^ 2 / (2 * cBar)) * subspaceInverseRatio ι V₂ ≤ (1 - γ) / dt)
    {u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next : V}
    (hstep : IsPartiallyExplicitStep ι F (fun _ ↦ 0) V₁ V₂ dt
      u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next) :
    let u_curr := u₁_curr + u₂_curr
    let u_next := u₁_next + u₂_next
    let γ := strengthenedCauchySchwarz ι V₁ V₂
    (γ / (2 * dt)) * (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) + F u_next ≤
    (γ / (2 * dt)) * (‖ι (u₁_curr - u₁_prev)‖ ^ 2 + ‖ι (u₂_curr - u₂_prev)‖ ^ 2) + F u_curr := by
  have hstep' := hstep
  rw [isPartiallyExplicitStep_iff] at hstep'
  rcases hstep' with ⟨_, hu₁c, hu₁n, _, hu₂c, hu₂n, _, _⟩
  have hcond0 :=
    partiallyExplicit_lemma1_cond_of_lemma2_cond (B := 0) hF hF_upper hV₁ hV₂ hinj₂ hcBar
      hC₂_bdd hΛ₂_bdd (by simpa using hstab) hu₁c hu₁n hu₂c hu₂n
  exact partiallyExplicit_zeroReaction_lemma1 hF hF_lower hV₁ hV₂ hdt hstep (by simpa using hcond0)

/-- **Section 5.2 & Section 6.3 (`G ≠ 0` partially explicit reaction `g(u_{H,1}^{n+1} + u_{H,2}^n)`
variant of Lemma 4.1)** (`paper5.tex`, lines 648 & 1338–1346): energy stability when `g` is
evaluated at the partially explicit state `u_{H,1}^{n+1} + u_{H,2}^n`. -/
theorem partiallyExplicitReaction_energy_stability_lemma1 {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c b : V → ℝ} {bUnder : ℝ}
    (hF_lower : IsSecondVarLowerBounded F c)
    (hG_lower : IsSecondVarL2LowerBounded ι G b bUnder)
    {V_H V₁ V₂ : Submodule ℝ V} (hV₁ : V₁ ≤ V_H) (hV₂ : V₂ ≤ V_H)
    {dt : ℝ} (hdt : 0 < dt)
    {u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next : V}
    (hstep : IsPartiallyExplicitReactionStep ι F G V₁ V₂ dt
      u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next)
    (hcond :
      let u_curr := u₁_curr + u₂_curr
      let u_next := u₁_next + u₂_next
      let cBar := infCoercivity V_H c
      let γ := strengthenedCauchySchwarz ι V₁ V₂
      (varDeriv F u_next (u_next - u_curr) -
          varDeriv F (u₁_next + u₂_curr) (u_next - u_curr)) +
        (varDeriv G u_next (u_next - u_curr) -
          varDeriv G (u₁_next + u₂_curr) (u_next - u_curr)) ≤
        (cBar / 2) * ‖u_next - u_curr‖ ^ 2 +
          ((1 - γ) / dt - (1 + γ) * (bUnder / 2)) *
            (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2))
    (hbUnder : 0 ≤ bUnder) :
    splittingEnergy ι F G V₁ V₂ dt u₁_curr u₁_next u₂_curr u₂_next ≤
      splittingEnergy ι F G V₁ V₂ dt u₁_prev u₁_curr u₂_prev u₂_curr := by
  rw [splittingEnergy_apply, splittingEnergy_apply]
  let u_curr := u₁_curr + u₂_curr
  let u_next := u₁_next + u₂_next
  let γ := strengthenedCauchySchwarz ι V₁ V₂
  obtain ⟨lam₁, _, hTayF⟩ := exists_taylor_backward_lagrange hF u_curr u_next
  obtain ⟨lam₂, _, hTayG⟩ := exists_taylor_backward_lagrange hG u_curr u_next
  rw [isPartiallyExplicitReactionStep_iff] at hstep
  rcases hstep with ⟨hu₁p, hu₁c, hu₁n, hu₂p, hu₂c, hu₂n, heq₁, heq₂⟩
  rw [isSecondVarLowerBounded_iff] at hF_lower
  rw [isSecondVarL2LowerBounded_iff] at hG_lower
  have hmem₁ : u₁_next - u₁_curr ∈ V₁ := V₁.sub_mem hu₁n hu₁c
  have hmem₂ : u₂_next - u₂_curr ∈ V₂ := V₂.sub_mem hu₂n hu₂c
  have ht₁ := heq₁ (u₁_next - u₁_curr) hmem₁
  have ht₂ := heq₂ (u₂_next - u₂_curr) hmem₂
  rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
    RCLike.conj_to_real, ← one_div] at ht₁ ht₂
  have hdiff : u_next - u_curr = (u₁_next - u₁_curr) + (u₂_next - u₂_curr) := by
    dsimp [u_curr, u_next]
    abel
  have hsum :
      (1 / dt) * (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) +
        (1 / dt) *
          (⟪ι (u₁_curr - u₁_prev), ι (u₂_next - u₂_curr)⟫_ℝ +
            ⟪ι (u₂_curr - u₂_prev), ι (u₁_next - u₁_curr)⟫_ℝ) +
        (varDeriv F (u₁_next + u₂_curr) (u_next - u_curr) +
          varDeriv G (u₁_next + u₂_curr) (u_next - u_curr)) = 0 := by
    rw [hdiff, map_add, map_add]
    linarith
  have htime := partiallyExplicit_time_diff_lower_bound ι hdt hu₁p hu₁c hu₁n hu₂p hu₂c hu₂n
  let ξ₁ := (1 - lam₁) • u_next + lam₁ • u_curr
  let ξ₂ := (1 - lam₂) • u_next + lam₂ • u_curr
  have hξ₁_mem : ξ₁ ∈ V_H :=
    convexCombo_mem (V_H.add_mem (hV₁ hu₁n) (hV₂ hu₂n)) (V_H.add_mem (hV₁ hu₁c) (hV₂ hu₂c)) lam₁
  have hcBar_le : infCoercivity V_H c ≤ c ξ₁ := infCoercivity_le V_H hF_lower.1 hξ₁_mem
  have hFc : infCoercivity V_H c * ‖u_next - u_curr‖ ^ 2 ≤
      varHessian F ξ₁ (u_next - u_curr) (u_next - u_curr) :=
    (mul_le_mul_of_nonneg_right hcBar_le (sq_nonneg _)).trans
      (hF_lower.2 ξ₁ (u_next - u_curr))
  have hGb : -bUnder * ‖ι (u_next - u_curr)‖ ^ 2 ≤
      varHessian G ξ₂ (u_next - u_curr) (u_next - u_curr) :=
    (mul_le_mul_of_nonneg_right (hG_lower.1 ξ₂) (sq_nonneg _)).trans
      (hG_lower.2 ξ₂ (u_next - u_curr))
  have hnorm_sum :
      ‖ι (u_next - u_curr)‖ ^ 2 ≤
        (1 + γ) * (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) := by
    rw [hdiff]
    exact norm_add_sq_le_one_add_strengthenedCauchySchwarz ι V₁ V₂ hmem₁ hmem₂
  have hb_term :
      (bUnder / 2) * ‖ι (u_next - u_curr)‖ ^ 2 ≤
        (1 + γ) * (bUnder / 2) *
          (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) := by
    nlinarith
  have hγ_split :
      (γ / (2 * dt)) + ((1 - γ) / dt) = (2 - γ) / (2 * dt) := by
    field_simp [ne_of_gt hdt]
    ring
  dsimp only [u_curr, u_next, γ, ξ₁, ξ₂] at hTayF hTayG hsum htime hFc
  dsimp only [u_curr, u_next, γ, ξ₁, ξ₂] at hGb hb_term hγ_split hcond ⊢
  nlinarith

/-- **Section 5.2 & Section 6.3 (`G ≠ 0` partially explicit reaction `g(u_{H,1}^{n+1} + u_{H,2}^n)`
variant of Lemma 4.2)** (`paper5.tex`, lines 648 & 1338–1346): when `g` is evaluated at
`u_{H,1}^{n+1} + u_{H,2}^n`, bounding
`(g(u_H^{n+1}) - g(u_{H,1}^{n+1} + u_{H,2}^n), u_H^{n+1} - u_H^n)` by
`B ‖u_H^{n+1} - u_H^n‖ ‖u_{H,2}^{n+1} - u_{H,2}^n‖` yields energy stability under
`(C̄₂² / (2 c̄)) sup_{v₂ ∈ V_{H,2}} (‖v₂‖_V² / ‖v₂‖²) +`
`(1 + γ) ((b̲ + 2 B) / 2) ≤ (1 - γ) / Δt`. -/
theorem partiallyExplicitReaction_energy_stability_lemma2 {ι : V →L[ℝ] H} {F G : V → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c C b : V → ℝ} {bUnder B : ℝ}
    (hF_lower : IsSecondVarLowerBounded F c)
    (hF_upper : IsSecondVarUpperBounded F C)
    (hG_lower : IsSecondVarL2LowerBounded ι G b bUnder)
    (hG_upper : IsSecondVarL2UpperBounded ι G B)
    (hbUnder : 0 ≤ bUnder)
    {V_H V₁ V₂ : Submodule ℝ V} (hV₁ : V₁ ≤ V_H) (hV₂ : V₂ ≤ V_H)
    (hinj₂ : ∀ v₂ ∈ V₂, ι v₂ = 0 → v₂ = 0)
    (hcBar : 0 < infCoercivity V_H c)
    (hC₂_bdd : BddAbove (mixedHessianNorm F V_H V₂ '' (V_H : Set V)))
    (hΛ₂_bdd : BddAbove {r : ℝ | ∃ v₂ ∈ V₂, r = ‖v₂‖ ^ 2 / ‖ι v₂‖ ^ 2})
    {dt : ℝ} (hdt : 0 < dt)
    (hstab :
      let cBar := infCoercivity V_H c
      let C₂Bar := supMixedHessianNorm F V_H V₂
      let γ := strengthenedCauchySchwarz ι V₁ V₂
      (C₂Bar ^ 2 / (2 * cBar)) * subspaceInverseRatio ι V₂ +
        (1 + γ) * ((bUnder + 2 * B) / 2) ≤ (1 - γ) / dt)
    {u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next : V}
    (hstep : IsPartiallyExplicitReactionStep ι F G V₁ V₂ dt
      u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next) :
    splittingEnergy ι F G V₁ V₂ dt u₁_curr u₁_next u₂_curr u₂_next ≤
      splittingEnergy ι F G V₁ V₂ dt u₁_prev u₁_curr u₂_prev u₂_curr := by
  refine partiallyExplicitReaction_energy_stability_lemma1 hF hG hF_lower hG_lower
    hV₁ hV₂ hdt hstep ?_ hbUnder
  rw [isPartiallyExplicitReactionStep_iff] at hstep
  rcases hstep with ⟨_, hu₁c, hu₁n, _, hu₂c, hu₂n, _, _⟩
  rw [isSecondVarL2UpperBounded_iff] at hG_upper
  let u_curr := u₁_curr + u₂_curr
  let u_next := u₁_next + u₂_next
  let γ := strengthenedCauchySchwarz ι V₁ V₂
  have hF_cond :=
    partiallyExplicit_lemma1_cond_of_lemma2_cond (B := bUnder + 2 * B) hF hF_upper hV₁ hV₂ hinj₂
      hcBar hC₂_bdd hΛ₂_bdd hstab hu₁c hu₁n hu₂c hu₂n
  obtain ⟨lamG, _, hGMVT⟩ :=
    exists_varDeriv_sub_eq_varHessian hG u_next (u₁_next + u₂_curr) (u_next - u_curr)
  have hsub : u_next - (u₁_next + u₂_curr) = u₂_next - u₂_curr := by
    dsimp [u_next]
    abel
  let ξG := (1 - lamG) • u_next + lamG • (u₁_next + u₂_curr)
  have hG_diff :
      varDeriv G u_next (u_next - u_curr) - varDeriv G (u₁_next + u₂_curr) (u_next - u_curr) ≤
        B * ‖ι (u_next - u_curr)‖ * ‖ι (u₂_next - u₂_curr)‖ := by
    dsimp only [u_curr, u_next] at hGMVT ⊢
    rw [hGMVT, hsub]
    exact (le_abs_self _).trans (hG_upper.2 ξG (u₂_next - u₂_curr) (u_next - u_curr))
  have hdiff_eq : u_next - u_curr = (u₁_next - u₁_curr) + (u₂_next - u₂_curr) := by
    dsimp [u_curr, u_next]
    abel
  have hnorm_sum :
      ‖ι (u_next - u_curr)‖ ^ 2 ≤
        (1 + γ) * (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) := by
    rw [hdiff_eq]
    exact norm_add_sq_le_one_add_strengthenedCauchySchwarz ι V₁ V₂
      (V₁.sub_mem hu₁n hu₁c) (V₂.sub_mem hu₂n hu₂c)
  have hG_quad :
      B * ‖ι (u_next - u_curr)‖ * ‖ι (u₂_next - u₂_curr)‖ ≤
        (1 + γ) * B * (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) := by
    have hγ0 : 0 ≤ γ := strengthenedCauchySchwarz_nonneg ι V₁ V₂
    have hB0 : 0 ≤ B := le_of_lt hG_upper.1
    have hsq1 : 0 ≤ (‖ι (u_next - u_curr)‖ - ‖ι (u₂_next - u₂_curr)‖) ^ 2 :=
      sq_nonneg _
    have hsq2 : 0 ≤ ‖ι (u₁_next - u₁_curr)‖ ^ 2 := sq_nonneg _
    have hsq3 : 0 ≤ ‖ι (u₂_next - u₂_curr)‖ ^ 2 := sq_nonneg _
    have hprod2 :
        2 * (‖ι (u_next - u_curr)‖ * ‖ι (u₂_next - u₂_curr)‖) ≤
          2 * (1 + γ) * (‖ι (u₁_next - u₁_curr)‖ ^ 2 + ‖ι (u₂_next - u₂_curr)‖ ^ 2) := by
      nlinarith
    nlinarith
  dsimp only [u_curr, u_next, γ] at hF_cond hG_diff hG_quad ⊢
  linarith

end PartiallyExplicitLemma2

end Papers.arxiv_2108_12580
