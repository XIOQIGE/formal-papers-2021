module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kilian Fatras, Thibault Séjourné, Nicolas
   Courty, Rémi Flamary, "Unbalanced minibatch Optimal Transport; applications to Domain
   Adaptation", arXiv:2103.03606 (v1), https://arxiv.org/abs/2103.03606. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03606.ClarkeRegularity
public import Papers.arxiv_2103_03606.UOTSelector

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Danskin Generalized Gradient Calculus for UOT and Sinkhorn Divergence (`arXiv:2103.03606v1`)

This module formalizes Custom Lemma 4 for Unbalanced Sinkhorn Divergence, Custom Lemma 7 (Clarke
regularity and Danskin generalized gradient of parameterized Unbalanced Optimal Transport and
Unbalanced Sinkhorn Divergence), the sample-tuple chain rule, and the Eq. (44) sign-convention
counterexample from Fatras, Séjourné, Courty, and Flamary, *Unbalanced minibatch Optimal Transport;
applications to Domain Adaptation* (`arXiv:2103.03606v1`, Section 3.3 and Appendix B.1.2 & B.2.2),
under standard Lean axioms.

## Main declarations

- `abs_unbalancedSinkhornDiv_sub_le`, `isLocallyLipschitzAt_unbalancedSinkhornDiv`: Custom Lemma 4
  global and local Lipschitz continuity in the cost matrices for $S_\phi^{\tau, \varepsilon}$.
- `transportPairingCLM`, `planCostPullbackCLM`, `concaveOn_uotValue`, `convexOn_neg_uotValue`,
  `isClarkeRegularAt_neg_uotValue`, `isClarkeRegularAt_neg_uotValue_comp`,
  `toReal_clarkeDirDeriv_neg_uotValue_comp`,
  `clarkeSubdiff_neg_uotValue_comp_eq_closure_convexHull`,
  `clarkeSubdiff_uotValue_comp_eq_closure_convexHull`,
  `clarkeSubdiff_uotValue_comp_eq_singleton_of_eps_pos`,
  `isClarkeRegularAt_unbalancedSinkhornDiv_comp_of_eps_pos`,
  `isClarkeRegularAt_neg_unbalancedSinkhornDiv_comp`.
- `sampleCostDerivCLM`, `hasStrictFDerivAt_groundCostMatrix_sample`,
  `isClarkeRegularAt_neg_uotValue_groundCostMatrix`,
  `clarkeSubdiff_neg_uotValue_groundCostMatrix_eq`,
  `isClarkeRegularAt_neg_minibatchSinkhornKernel`, `customLemma7_eq19_sign_counterexample`.

## Source correspondence

- `\label{lemma:Lipschitz}`, `appendix.tex:291-315` (Custom Lemma 4 for
  $S_\phi^{\tau, \varepsilon}$): `abs_unbalancedSinkhornDiv_sub_le`,
  `isLocallyLipschitzAt_unbalancedSinkhornDiv`.
- `\label{app:OT_clark_reg}`, `\label{eq:exchange_theorem_eq1_proof}`, `appendix.tex:477-502`
  (Custom Lemma 7): `isClarkeRegularAt_neg_uotValue_comp`,
  `clarkeSubdiff_neg_uotValue_comp_eq_closure_convexHull`,
  `clarkeSubdiff_uotValue_comp_eq_closure_convexHull`,
  `clarkeSubdiff_neg_uotValue_comp_line_eq_closure_convexHull`,
  `isClarkeRegularAt_unbalancedSinkhornDiv_comp_of_eps_pos`,
  `isClarkeRegularAt_neg_unbalancedSinkhornDiv_comp`, `hasStrictFDerivAt_groundCostMatrix_sample`.

## Formalization notes

In `arXiv:2103.03606v1`, Equation (44) (`\label{eq:exchange_theorem_eq1_proof}`,
`appendix.tex:479-482`) writes a leading minus sign inside the closed convex hull on the right-hand
side of $\partial_{\theta_i} h(\uu, \uu, C(\XX, \YY_\theta))$ for
$h = \mathrm{OT}_\phi^{\tau, \varepsilon}$, corresponding to the generalized gradient of $-h$
derived in the proof (`appendix.tex:489-493`); for $+h$ itself the minus sign is omitted, as
verified on $\iota = \kappa = \mathrm{Fin}\,1$ in `customLemma7_eq19_sign_counterexample`
(legacy identifier for compiled Equation (44)).
-/

@[expose] public section

open Filter InformationTheory MeasureTheory NormedSpace ProbabilityTheory Real Set
  VariationalAnalysis
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise Topology Pointwise

namespace Papers.arxiv_2103_03606

private lemma ereal_limsup_le_const {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ a in l, u a ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2

/-! ### 1. Custom Lemma 4 for Unbalanced Sinkhorn Divergence (`appendix.tex:291-315`) -/

section SinkhornLipschitz

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Custom Lemma 4 (Global Lipschitz continuity of $S_\phi^{\tau, \varepsilon}$ on uniformly
bounded costs $0 \le C \le M$)** (`\label{lemma:Lipschitz}`, `appendix.tex:291-315`). -/
theorem abs_unbalancedSinkhornDiv_sub_le {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C_xy₁ C_xy₂ : Matrix ι κ ℝ} {C_xx₁ C_xx₂ : Matrix ι ι ℝ} {C_yy₁ C_yy₂ : Matrix κ κ ℝ}
    (hC_xy₁0 : ∀ i j, 0 ≤ C_xy₁ i j) (hC_xy₁M : ∀ i j, C_xy₁ i j ≤ M)
    (hC_xy₂0 : ∀ i j, 0 ≤ C_xy₂ i j) (hC_xy₂M : ∀ i j, C_xy₂ i j ≤ M)
    (hC_xx₁0 : ∀ i j, 0 ≤ C_xx₁ i j) (hC_xx₁M : ∀ i j, C_xx₁ i j ≤ M)
    (hC_xx₂0 : ∀ i j, 0 ≤ C_xx₂ i j) (hC_xx₂M : ∀ i j, C_xx₂ i j ≤ M)
    (hC_yy₁0 : ∀ i j, 0 ≤ C_yy₁ i j) (hC_yy₁M : ∀ i j, C_yy₁ i j ≤ M)
    (hC_yy₂0 : ∀ i j, 0 ≤ C_yy₂ i j) (hC_yy₂M : ∀ i j, C_yy₂ i j ≤ M) :
    |unbalancedSinkhornDiv φ τ ε a b C_xy₁ C_xx₁ C_yy₁ -
      unbalancedSinkhornDiv φ τ ε a b C_xy₂ C_xx₂ C_yy₂| ≤
      uotPlanMassBound φ τ ε M (vectorMass a) (vectorMass b) * ‖C_xy₁ - C_xy₂‖ +
        (1 / 2 : ℝ) * uotPlanMassBound φ τ ε M (vectorMass a) (vectorMass a) * ‖C_xx₁ - C_xx₂‖ +
        (1 / 2 : ℝ) * uotPlanMassBound φ τ ε M (vectorMass b) (vectorMass b) * ‖C_yy₁ - C_yy₂‖ := by
  have hdiff :
      unbalancedSinkhornDiv φ τ ε a b C_xy₁ C_xx₁ C_yy₁ -
        unbalancedSinkhornDiv φ τ ε a b C_xy₂ C_xx₂ C_yy₂ =
      (uotValue φ τ ε a b C_xy₁ - uotValue φ τ ε a b C_xy₂) -
        (1 / 2 : ℝ) * (uotValue φ τ ε a a C_xx₁ - uotValue φ τ ε a a C_xx₂) -
        (1 / 2 : ℝ) * (uotValue φ τ ε b b C_yy₁ - uotValue φ τ ε b b C_yy₂) := by
    simp only [unbalancedSinkhornDiv_def]; ring
  rw [hdiff]
  have h1 := abs_uotValue_sub_le_uotPlanMassBound_mul_norm hφ hτ hε hcoerc ha hb
    hC_xy₁0 hC_xy₁M hC_xy₂0 hC_xy₂M
  have h2 := abs_uotValue_sub_le_uotPlanMassBound_mul_norm hφ hτ hε hcoerc ha ha
    hC_xx₁0 hC_xx₁M hC_xx₂0 hC_xx₂M
  have h3 := abs_uotValue_sub_le_uotPlanMassBound_mul_norm hφ hτ hε hcoerc hb hb
    hC_yy₁0 hC_yy₁M hC_yy₂0 hC_yy₂M
  have htri : ∀ u v w : ℝ, |u - (1 / 2 : ℝ) * v - (1 / 2 : ℝ) * w| ≤
      |u| + (1 / 2 : ℝ) * |v| + (1 / 2 : ℝ) * |w| := fun u v w ↦ by
    calc |u - (1 / 2 : ℝ) * v - (1 / 2 : ℝ) * w|
        ≤ |u - (1 / 2 : ℝ) * v| + |(1 / 2 : ℝ) * w| := abs_sub _ _
      _ ≤ (|u| + |(1 / 2 : ℝ) * v|) + |(1 / 2 : ℝ) * w| := add_le_add (abs_sub _ _) le_rfl
      _ = |u| + (1 / 2 : ℝ) * |v| + (1 / 2 : ℝ) * |w| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact (htri _ _ _).trans (by linarith)

/-- **Custom Lemma 4 (Local Lipschitz continuity of $S_\phi^{\tau, \varepsilon}$ in the cost
matrices at nonnegative costs)** (`\label{lemma:Lipschitz}`, `appendix.tex:291-315`). -/
theorem isLocallyLipschitzAt_unbalancedSinkhornDiv {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C_xy : Matrix ι κ ℝ} {C_xx : Matrix ι ι ℝ} {C_yy : Matrix κ κ ℝ}
    (hC_xy0 : ∀ i j, 0 ≤ C_xy i j) (hC_xx0 : ∀ i j, 0 ≤ C_xx i j)
    (hC_yy0 : ∀ i j, 0 ≤ C_yy i j) :
    IsLocallyLipschitzAt
      (fun T : Matrix ι κ ℝ × Matrix ι ι ℝ × Matrix κ κ ℝ ↦
        unbalancedSinkhornDiv φ τ ε a b T.1 T.2.1 T.2.2)
      (C_xy, C_xx, C_yy) := by
  have h1 : IsLocallyLipschitzAt
      (fun T : Matrix ι κ ℝ × Matrix ι ι ℝ × Matrix κ κ ℝ ↦ uotValue φ τ ε a b T.1)
      (C_xy, C_xx, C_yy) := by
    rcases isLocallyLipschitzAt_iff.mp (isLocallyLipschitzAt_uotValue hφ hτ hε hcoerc ha hb hC_xy0)
      with ⟨K₁, hK₁⟩
    rcases isLocallyLipschitzWithAt_iff.mp hK₁ with ⟨hK₁0, U₁, hU₁, hlip₁⟩
    refine isLocallyLipschitzAt_iff.mpr ⟨K₁, isLocallyLipschitzWithAt_iff.mpr
      ⟨hK₁0, Prod.fst ⁻¹' U₁, continuous_fst.continuousAt.preimage_mem_nhds hU₁,
        fun T₁ hT₁ T₂ hT₂ ↦ ?_⟩⟩
    exact (hlip₁ T₁.1 hT₁ T₂.1 hT₂).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (T₁ - T₂)) hK₁0)
  have h2 : IsLocallyLipschitzAt
      (fun T : Matrix ι κ ℝ × Matrix ι ι ℝ × Matrix κ κ ℝ ↦
        (-(1 / 2 : ℝ)) • uotValue φ τ ε a a T.2.1)
      (C_xy, C_xx, C_yy) := by
    rcases isLocallyLipschitzAt_iff.mp (isLocallyLipschitzAt_uotValue hφ hτ hε hcoerc ha ha hC_xx0)
      with ⟨K₂, hK₂⟩
    rcases isLocallyLipschitzWithAt_iff.mp hK₂ with ⟨hK₂0, U₂, hU₂, hlip₂⟩
    refine isLocallyLipschitzAt_iff.mpr ⟨(1 / 2 : ℝ) * K₂, isLocallyLipschitzWithAt_iff.mpr
      ⟨by positivity, (fun T : Matrix ι κ ℝ × Matrix ι ι ℝ × Matrix κ κ ℝ ↦ T.2.1) ⁻¹' U₂,
        (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds hU₂,
        fun T₁ hT₁ T₂ hT₂ ↦ ?_⟩⟩
    change |(-(1 / 2 : ℝ)) * uotValue φ τ ε a a T₁.2.1 -
      (-(1 / 2 : ℝ)) * uotValue φ τ ε a a T₂.2.1| ≤ (1 / 2 : ℝ) * K₂ * ‖T₁ - T₂‖
    rw [← mul_sub, abs_mul, abs_of_neg (by norm_num : (-(1 / 2 : ℝ)) < 0), neg_neg]
    have hnorm : ‖T₁.2.1 - T₂.2.1‖ ≤ ‖T₁ - T₂‖ :=
      (norm_fst_le (T₁.2 - T₂.2)).trans (norm_snd_le (T₁ - T₂))
    calc (1 / 2 : ℝ) * |uotValue φ τ ε a a T₁.2.1 - uotValue φ τ ε a a T₂.2.1|
        ≤ (1 / 2 : ℝ) * (K₂ * ‖T₁.2.1 - T₂.2.1‖) :=
          mul_le_mul_of_nonneg_left (hlip₂ T₁.2.1 hT₁ T₂.2.1 hT₂) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * K₂ * ‖T₁ - T₂‖ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hnorm hK₂0) (by norm_num)
  have h3 : IsLocallyLipschitzAt
      (fun T : Matrix ι κ ℝ × Matrix ι ι ℝ × Matrix κ κ ℝ ↦
        (-(1 / 2 : ℝ)) • uotValue φ τ ε b b T.2.2)
      (C_xy, C_xx, C_yy) := by
    rcases isLocallyLipschitzAt_iff.mp (isLocallyLipschitzAt_uotValue hφ hτ hε hcoerc hb hb hC_yy0)
      with ⟨K₃, hK₃⟩
    rcases isLocallyLipschitzWithAt_iff.mp hK₃ with ⟨hK₃0, U₃, hU₃, hlip₃⟩
    refine isLocallyLipschitzAt_iff.mpr ⟨(1 / 2 : ℝ) * K₃, isLocallyLipschitzWithAt_iff.mpr
      ⟨by positivity, (fun T : Matrix ι κ ℝ × Matrix ι ι ℝ × Matrix κ κ ℝ ↦ T.2.2) ⁻¹' U₃,
        (continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds hU₃,
        fun T₁ hT₁ T₂ hT₂ ↦ ?_⟩⟩
    change |(-(1 / 2 : ℝ)) * uotValue φ τ ε b b T₁.2.2 -
      (-(1 / 2 : ℝ)) * uotValue φ τ ε b b T₂.2.2| ≤ (1 / 2 : ℝ) * K₃ * ‖T₁ - T₂‖
    rw [← mul_sub, abs_mul, abs_of_neg (by norm_num : (-(1 / 2 : ℝ)) < 0), neg_neg]
    have hnorm : ‖T₁.2.2 - T₂.2.2‖ ≤ ‖T₁ - T₂‖ :=
      (norm_snd_le (T₁.2 - T₂.2)).trans (norm_snd_le (T₁ - T₂))
    calc (1 / 2 : ℝ) * |uotValue φ τ ε b b T₁.2.2 - uotValue φ τ ε b b T₂.2.2|
        ≤ (1 / 2 : ℝ) * (K₃ * ‖T₁.2.2 - T₂.2.2‖) :=
          mul_le_mul_of_nonneg_left (hlip₃ T₁.2.2 hT₁ T₂.2.2 hT₂) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * K₃ * ‖T₁ - T₂‖ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hnorm hK₃0) (by norm_num)
  have h4 : IsLocallyLipschitzAt
      (fun _ : Matrix ι κ ℝ × Matrix ι ι ℝ × Matrix κ κ ℝ ↦
        (ε / 2) * (vectorMass a - vectorMass b) ^ 2)
      (C_xy, C_xx, C_yy) :=
    isLocallyLipschitzAt_of_hasStrictFDerivAt
      (hasStrictFDerivAt_const (𝕜 := ℝ) ((ε / 2) * (vectorMass a - vectorMass b) ^ 2)
        (C_xy, C_xx, C_yy))
  refine isLocallyLipschitzAt_congr_nhds (Filter.Eventually.of_forall fun T ↦ ?_)
    (((h1.add h2).add h3).add h4)
  change uotValue φ τ ε a b T.1 + (-(1 / 2 : ℝ)) * uotValue φ τ ε a a T.2.1 +
    (-(1 / 2 : ℝ)) * uotValue φ τ ε b b T.2.2 + (ε / 2) * (vectorMass a - vectorMass b) ^ 2 =
    unbalancedSinkhornDiv φ τ ε a b T.1 T.2.1 T.2.2
  rw [unbalancedSinkhornDiv_def]; ring

end SinkhornLipschitz

/-! ### 2. Custom Lemma 7: Danskin Generalized Gradient of UOT and Sinkhorn Divergence -/

section CustomLemma7

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma continuous_transportPairing_left (D : Matrix ι κ ℝ) :
    Continuous (fun P : Matrix ι κ ℝ ↦ transportPairing P D) := by
  have hPij (i : ι) (j : κ) : Continuous (fun P : Matrix ι κ ℝ ↦ P i j) :=
    (continuous_apply j).comp (continuous_apply i)
  simp_rw [transportPairing_def]
  exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    (hPij i j).mul continuous_const

private lemma continuous_transportPairing_prod :
    Continuous (fun p : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ transportPairing p.1 p.2) := by
  have hPij (i : ι) (j : κ) : Continuous (fun M : Matrix ι κ ℝ ↦ M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  simp_rw [transportPairing_def]
  exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    ((hPij i j).comp continuous_fst).mul ((hPij i j).comp continuous_snd)

private lemma bddBelow_uotEnergy_of_nonneg {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : Matrix ι κ ℝ} (hC0 : ∀ i j, 0 ≤ C i j) :
    BddBelow (uotEnergy φ τ ε a b C '' uotAdmissiblePlanSet φ τ ε a b) :=
  ⟨0, by
    rintro _ ⟨Q, hQ, rfl⟩
    exact hφ.uotEnergy_nonneg hτ hε ha hb hC0 (mem_uotAdmissiblePlanSet_iff.mp hQ).1⟩

/-- The continuous linear functional $D \mapsto \langle P, D \rangle$ on
$\mathrm{Matrix}\;\iota\;\kappa\;\mathbb{R}$ associated to a transport plan $P$. -/
noncomputable def transportPairingCLM (P : Matrix ι κ ℝ) : Matrix ι κ ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun D ↦ transportPairing P D
      map_add' := fun D₁ D₂ ↦ by
        simp only [transportPairing_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c D ↦ by
        simp only [transportPairing_def, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum, mul_left_comm] }
    (∑ i : ι, ∑ j : κ, |P i j|)
    (fun D ↦ by
      rw [Real.norm_eq_abs]
      change |transportPairing P D| ≤ (∑ i : ι, ∑ j : κ, |P i j|) * ‖D‖
      rw [transportPairing_def, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (P i j))
      simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm D (i := i) (j := j))

/-- Pointwise evaluation of `transportPairingCLM`. -/
@[simp]
theorem transportPairingCLM_apply (P D : Matrix ι κ ℝ) :
    transportPairingCLM P D = transportPairing P D := rfl

/-- The pullback continuous linear functional $v \mapsto \langle P, C'(v) \rangle$ on a parameter
space $E$, associated to a transport plan $P$ and cost derivative $C'$. -/
noncomputable def planCostPullbackCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Matrix ι κ ℝ) (C' : E →L[ℝ] Matrix ι κ ℝ) : E →L[ℝ] ℝ :=
  (transportPairingCLM P).comp C'

/-- Pointwise evaluation of `planCostPullbackCLM`. -/
@[simp]
theorem planCostPullbackCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Matrix ι κ ℝ) (C' : E →L[ℝ] Matrix ι κ ℝ) (v : E) :
    planCostPullbackCLM P C' v = transportPairing P (C' v) := rfl

/-- Evaluation of `planCostPullbackCLM` at the zero plan. -/
@[simp]
theorem planCostPullbackCLM_zero_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C' : E →L[ℝ] Matrix ι κ ℝ) :
    planCostPullbackCLM (0 : Matrix ι κ ℝ) C' = 0 := by ext v; simp

/-- Evaluation of `planCostPullbackCLM` at the zero derivative. -/
@[simp]
theorem planCostPullbackCLM_zero_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Matrix ι κ ℝ) :
    planCostPullbackCLM P (0 : E →L[ℝ] Matrix ι κ ℝ) = 0 := by ext v; simp

/-- Additivity of `planCostPullbackCLM` in the transport plan $P$. -/
theorem planCostPullbackCLM_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P₁ P₂ : Matrix ι κ ℝ) (C' : E →L[ℝ] Matrix ι κ ℝ) :
    planCostPullbackCLM (P₁ + P₂) C' =
      planCostPullbackCLM P₁ C' + planCostPullbackCLM P₂ C' := by
  ext v
  simp only [planCostPullbackCLM_apply, add_apply, transportPairing_def, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]

/-- Scalar homogeneity of `planCostPullbackCLM` in the transport plan $P$. -/
theorem planCostPullbackCLM_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (P : Matrix ι κ ℝ) (C' : E →L[ℝ] Matrix ι κ ℝ) :
    planCostPullbackCLM (c • P) C' = c • planCostPullbackCLM P C' := by
  ext v
  simp only [planCostPullbackCLM_apply, smul_apply, transportPairing_def, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Expansion of `planCostPullbackCLM P C'` into matrix-entry pullback functionals. -/
theorem planCostPullbackCLM_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Matrix ι κ ℝ) (C' : E →L[ℝ] Matrix ι κ ℝ) :
    planCostPullbackCLM P C' =
      ∑ i : ι, ∑ j : κ,
        P i j • (((ContinuousLinearMap.proj (R := ℝ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) i)).comp C') := by
  ext v
  rw [planCostPullbackCLM_apply, transportPairing_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  rfl

/-- Continuity of $P \mapsto \mathrm{planCostPullbackCLM}\;P\;C'$ in the plan $P$. -/
theorem continuous_planCostPullbackCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C' : E →L[ℝ] Matrix ι κ ℝ) :
    Continuous (fun P : Matrix ι κ ℝ ↦ planCostPullbackCLM P C') := by
  have hPij (i : ι) (j : κ) : Continuous (fun P : Matrix ι κ ℝ ↦ P i j) :=
    (continuous_apply j).comp (continuous_apply i)
  simp_rw [planCostPullbackCLM_eq_sum]
  exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    (hPij i j).smul continuous_const

/-- Concavity of $C \mapsto \mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb, C)$ on entrywise
nonnegative cost matrices for general nonnegative weights $\aa, \bb \ge 0$. -/
theorem concaveOn_uotValue {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    ConcaveOn ℝ {C : Matrix ι κ ℝ | ∀ i j, 0 ≤ C i j} (uotValue φ τ ε a b) := by
  have hconv_set : Convex ℝ {C : Matrix ι κ ℝ | ∀ i j, 0 ≤ C i j} := fun C₁ hC₁ C₂ hC₂ u v hu hv _
    i j ↦ add_nonneg (mul_nonneg hu (hC₁ i j)) (mul_nonneg hv (hC₂ i j))
  refine ⟨hconv_set, fun C₁ hC₁ C₂ hC₂ u v hu hv huv ↦ ?_⟩
  obtain ⟨P, hP⟩ :=
    nonempty_uotOptimalPlanSet hφ hτ hε hcoerc ha hb (hconv_set hC₁ hC₂ hu hv huv)
  have hP_adm : P ∈ uotAdmissiblePlanSet φ τ ε a b := (mem_uotOptimalPlanSet_iff.mp hP).1
  have hle₁ : uotValue φ τ ε a b C₁ ≤ uotEnergy φ τ ε a b C₁ P := by
    rw [uotValue_def]
    exact csInf_le (bddBelow_uotEnergy_of_nonneg hφ hτ hε ha hb hC₁) ⟨P, hP_adm, rfl⟩
  have hle₂ : uotValue φ τ ε a b C₂ ≤ uotEnergy φ τ ε a b C₂ P := by
    rw [uotValue_def]
    exact csInf_le (bddBelow_uotEnergy_of_nonneg hφ hτ hε ha hb hC₂) ⟨P, hP_adm, rfl⟩
  rw [uotValue_eq_uotEnergy_of_mem_uotOptimalPlanSet hP]
  have hpair : transportPairing P (u • C₁ + v • C₂) =
      u * transportPairing P C₁ + v * transportPairing P C₂ := by
    change transportPairingCLM P (u • C₁ + v • C₂) = _; rw [map_add, map_smul, map_smul]; rfl
  have hlin : uotEnergy φ τ ε a b (u • C₁ + v • C₂) P =
      u * uotEnergy φ τ ε a b C₁ P + v * uotEnergy φ τ ε a b C₂ P := by
    let reg : ℝ := τ * discreteCsiszarDiv φ (planLeftMarginal P) a +
      τ * discreteCsiszarDiv φ (planRightMarginal P) b + ε * planKLDiv a b P
    calc uotEnergy φ τ ε a b (u • C₁ + v • C₂) P
        = transportPairing P (u • C₁ + v • C₂) + 1 * reg := by simp only [uotEnergy_def, reg]; ring
      _ = (u * transportPairing P C₁ + v * transportPairing P C₂) + (u + v) * reg := by
          rw [hpair, huv]
      _ = u * uotEnergy φ τ ε a b C₁ P + v * uotEnergy φ τ ε a b C₂ P := by
          simp only [uotEnergy_def, reg]; ring
  simp only [smul_eq_mul]; rw [hlin]; nlinarith

/-- Convexity of $C \mapsto -\mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb, C)$ on entrywise
nonnegative cost matrices for general nonnegative weights $\aa, \bb \ge 0$. -/
theorem convexOn_neg_uotValue {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    ConvexOn ℝ {C : Matrix ι κ ℝ | ∀ i j, 0 ≤ C i j} (fun C ↦ -uotValue φ τ ε a b C) :=
  (concaveOn_uotValue hφ hτ hε hcoerc ha hb).neg

/-- Upper semicontinuity of the optimal-plan pairing correspondence near $C \ge 0$. -/
theorem eventually_sSup_neg_transportPairing_add_gt {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : Matrix ι κ ℝ} (hC0 : ∀ i j, 0 ≤ C i j)
    (D : Matrix ι κ ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ C₁ : Matrix ι κ ℝ in 𝓝 C,
      ∀ P₁ ∈ uotOptimalPlanSet φ τ ε a b C₁,
        -transportPairing P₁ D <
          sSup ((fun P ↦ -transportPairing P D) '' uotOptimalPlanSet φ τ ε a b C) + δ := by
  let _ : Countable ι := Finite.to_countable
  let _ : Countable κ := Finite.to_countable
  let _ : FirstCountableTopology (Matrix ι κ ℝ) :=
    inferInstanceAs (FirstCountableTopology (ι → κ → ℝ))
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨U, B, hU_open, hCU, _, hU_opt⟩ :=
    exists_open_nhds_uotOptimalPlanSet_subset_box hφ hτ hε hcoerc ha hb hC0
  have hfreq : ∃ᶠ C₁ : Matrix ι κ ℝ in 𝓝 C,
      C₁ ∈ U ∧ ∃ P₁ ∈ uotOptimalPlanSet φ τ ε a b C₁,
        sSup ((fun P ↦ -transportPairing P D) ''
          uotOptimalPlanSet φ τ ε a b C) + δ ≤ -transportPairing P₁ D := by
    refine hnot.mp ?_
    filter_upwards [hU_open.mem_nhds hCU] with C₁ hC₁ hnot₁
    push Not at hnot₁; exact ⟨hC₁, hnot₁⟩
  obtain ⟨u, hu_tendsto, hu_mem⟩ := Filter.exists_seq_forall_of_frequently hfreq
  choose Pseq hPseq_opt hPseq_ge using fun n ↦ (hu_mem n).2
  let K : Set (Matrix ι κ ℝ) := uotAdmissiblePlanSet φ τ ε a b ∩ uotPlanCompactBox B
  have hK_comp : IsCompact K :=
    (isCompact_uotPlanCompactBox B).inter_left (isClosed_uotAdmissiblePlanSet φ τ ε a b)
  have hPseq_K : ∀ n, Pseq n ∈ K := fun n ↦
    ⟨(mem_uotOptimalPlanSet_iff.mp (hPseq_opt n)).1,
      (hU_opt (u n) (hu_mem n).1).2 (hPseq_opt n)⟩
  obtain ⟨P_star, hP_star_K, φ_sub, hφ_mono, hφ_tendsto⟩ := hK_comp.tendsto_subseq hPseq_K
  have hP_star_opt : P_star ∈ uotOptimalPlanSet φ τ ε a b C := by
    refine mem_uotOptimalPlanSet_of_uotEnergy_eq_uotValue
      (bddBelow_uotEnergy_of_nonneg hφ hτ hε ha hb hC0) hP_star_K.1 ?_
    have hval_lim : Tendsto (fun n ↦ uotValue φ τ ε a b (u (φ_sub n))) atTop
        (𝓝 (uotValue φ τ ε a b C)) :=
      ((isLocallyLipschitzAt_uotValue hφ hτ hε hcoerc ha hb hC0).continuousAt.tendsto).comp
        (hu_tendsto.comp hφ_mono.tendsto_atTop)
    have henergy_eq : (fun n ↦ uotValue φ τ ε a b (u (φ_sub n))) =
        fun n ↦ uotEnergy φ τ ε a b (u (φ_sub n)) (Pseq (φ_sub n)) :=
      funext fun n ↦ uotValue_eq_uotEnergy_of_mem_uotOptimalPlanSet (hPseq_opt (φ_sub n))
    rw [henergy_eq] at hval_lim
    have hdecomp : (fun n ↦ uotEnergy φ τ ε a b (u (φ_sub n)) (Pseq (φ_sub n))) =
        fun n ↦ uotEnergy φ τ ε a b C (Pseq (φ_sub n)) +
          transportPairing (Pseq (φ_sub n)) (u (φ_sub n) - C) :=
      funext fun n ↦ by
        linarith [uotEnergy_sub_uotEnergy_eq_transportPairing φ τ ε a b
          (u (φ_sub n)) C (Pseq (φ_sub n))]
    have h1 : Tendsto (fun n ↦ uotEnergy φ τ ε a b C (Pseq (φ_sub n))) atTop
        (𝓝 (uotEnergy φ τ ε a b C P_star)) :=
      ((continuousOn_uotEnergy hφ τ ε a b C).continuousWithinAt hP_star_K.1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tendsto
          (Filter.Eventually.of_forall fun n ↦
            (mem_uotOptimalPlanSet_iff.mp (hPseq_opt (φ_sub n))).1))
    have h2 : Tendsto (fun n ↦ transportPairing (Pseq (φ_sub n)) (u (φ_sub n) - C)) atTop
        (𝓝 0) := by
      have hlim0 : Tendsto (fun n ↦ (Pseq (φ_sub n), u (φ_sub n) - C)) atTop (𝓝 (P_star, 0)) :=
        hφ_tendsto.prodMk_nhds (by simpa using (hu_tendsto.comp hφ_mono.tendsto_atTop).sub_const C)
      simpa [Function.comp_def, transportPairing_zero_right] using
        (continuous_transportPairing_prod.tendsto (P_star, 0)).comp hlim0
    have henergy_lim : Tendsto (fun n ↦ uotEnergy φ τ ε a b (u (φ_sub n)) (Pseq (φ_sub n)))
        atTop (𝓝 (uotEnergy φ τ ε a b C P_star)) := by rw [hdecomp]; simpa using h1.add h2
    exact tendsto_nhds_unique henergy_lim hval_lim
  have hpair_cont : Continuous (fun P : Matrix ι κ ℝ ↦ -transportPairing P D) :=
    (continuous_transportPairing_left D).neg
  have hge_lim : sSup ((fun P ↦ -transportPairing P D) '' uotOptimalPlanSet φ τ ε a b C) + δ ≤
      -transportPairing P_star D :=
    ge_of_tendsto ((hpair_cont.tendsto P_star).comp hφ_tendsto)
      (Filter.Eventually.of_forall fun n ↦ hPseq_ge (φ_sub n))
  have hbdd_above :
      BddAbove ((fun P ↦ -transportPairing P D) '' uotOptimalPlanSet φ τ ε a b C) :=
    ((isCompact_uotOptimalPlanSet hφ hτ hε hcoerc ha hb hC0).image hpair_cont).bddAbove
  linarith [le_csSup hbdd_above ⟨P_star, hP_star_opt, rfl⟩]

/-- Local Lipschitz continuity of $\theta \mapsto \mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb,
C(\theta))$ at $\theta_0$ when $C$ has strict Fréchet derivative $C'$ and $C(\theta_0) \ge 0$. -/
theorem isLocallyLipschitzAt_uotValue_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : E → Matrix ι κ ℝ} {C' : E →L[ℝ] Matrix ι κ ℝ} {θ₀ : E}
    (hC : HasStrictFDerivAt C C' θ₀) (hC0 : ∀ i j, 0 ≤ C θ₀ i j) :
    IsLocallyLipschitzAt (fun θ ↦ uotValue φ τ ε a b (C θ)) θ₀ := by
  rcases isLocallyLipschitzAt_iff.mp (isLocallyLipschitzAt_uotValue hφ hτ hε hcoerc ha hb hC0)
    with ⟨L₁, hL₁'⟩
  rcases isLocallyLipschitzWithAt_iff.mp hL₁' with ⟨hL₁, U₁, hU₁, hlip₁⟩
  obtain ⟨K₂, U₂, hU₂, hlip₂⟩ := hC.exists_lipschitzOnWith
  refine isLocallyLipschitzAt_iff.mpr ⟨L₁ * (K₂ : ℝ), isLocallyLipschitzWithAt_iff.mpr
    ⟨mul_nonneg hL₁ K₂.coe_nonneg, C ⁻¹' U₁ ∩ U₂,
      Filter.inter_mem (hC.continuousAt.preimage_mem_nhds hU₁) hU₂, fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩⟩
  calc |uotValue φ τ ε a b (C θ₁) - uotValue φ τ ε a b (C θ₂)|
      ≤ L₁ * ‖C θ₁ - C θ₂‖ := hlip₁ (C θ₁) hθ₁.1 (C θ₂) hθ₂.1
    _ ≤ L₁ * ((K₂ : ℝ) * ‖θ₁ - θ₂‖) :=
        mul_le_mul_of_nonneg_left (hlip₂.norm_sub_le hθ₁.2 hθ₂.2) hL₁
    _ = L₁ * (K₂ : ℝ) * ‖θ₁ - θ₂‖ := by ring

/-- Local Lipschitz continuity of $\theta \mapsto -\mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb,
C(\theta))$ at $\theta_0$. -/
theorem isLocallyLipschitzAt_neg_uotValue_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : E → Matrix ι κ ℝ} {C' : E →L[ℝ] Matrix ι κ ℝ} {θ₀ : E}
    (hC : HasStrictFDerivAt C C' θ₀) (hC0 : ∀ i j, 0 ≤ C θ₀ i j) :
    IsLocallyLipschitzAt (fun θ ↦ -uotValue φ τ ε a b (C θ)) θ₀ :=
  (isLocallyLipschitzAt_uotValue_comp hφ hτ hε hcoerc ha hb hC hC0).neg

private lemma clarkeDirDeriv_neg_uotValue_comp_le_sSup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : E → Matrix ι κ ℝ} {C' : E →L[ℝ] Matrix ι κ ℝ} {θ₀ : E}
    (hC : HasStrictFDerivAt C C' θ₀) (hC0 : ∀ i j, 0 ≤ C θ₀ i j) (v : E) :
    (clarkeDirDeriv (fun θ ↦ -uotValue φ τ ε a b (C θ)) θ₀ v).toReal ≤
      sSup ((fun P ↦ -transportPairing P (C' v)) '' uotOptimalPlanSet φ τ ε a b (C θ₀)) := by
  let g : E → ℝ := fun θ ↦ -uotValue φ τ ε a b (C θ)
  rcases isLocallyLipschitzAt_iff.mp
    (isLocallyLipschitzAt_neg_uotValue_comp hφ hτ hε hcoerc ha hb hC hC0) with ⟨K, hK⟩
  obtain ⟨U, B, hU_open, hCU, _, hU_opt⟩ :=
    exists_open_nhds_uotOptimalPlanSet_subset_box hφ hτ hε hcoerc ha hb hC0
  let Lbox : ℝ := (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * B
  have hmass_box {P : Matrix ι κ ℝ} (hP : P ∈ uotPlanCompactBox B) : planTotalMass P ≤ Lbox := by
    rw [planTotalMass_def]
    calc ∑ i : ι, ∑ j : κ, P i j ≤ ∑ _ : ι, ∑ _ : κ, B :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            (by rw [uotPlanCompactBox_def] at hP; exact (hP i j).2)
      _ = Lbox := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Lbox]; ring
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rw [← EReal.coe_le_coe_iff, hK.coe_toReal_clarkeDirDeriv v, clarkeDirDeriv_def]
  have husc := eventually_sSup_neg_transportPairing_add_gt hφ hτ hε hcoerc ha hb hC0 (C' v)
    (half_pos hδ)
  have hψ : Tendsto (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.1))
      (𝓝 θ₀ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (θ₀, θ₀)) := by
    have hc : Continuous (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.1)) :=
      (continuous_fst.add (continuous_snd.smul continuous_const)).prodMk continuous_fst
    have h0 : Tendsto (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.1))
        (𝓝 (θ₀, (0 : ℝ))) (𝓝 (θ₀, θ₀)) := by simpa using hc.tendsto (θ₀, 0)
    exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
  have hC_shift : Tendsto (fun p : E × ℝ ↦ C (p.1 + p.2 • v))
      (𝓝 θ₀ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (C θ₀)) :=
    hC.continuousAt.tendsto.comp (continuous_fst.tendsto (θ₀, θ₀) |>.comp hψ)
  have hC_base : Tendsto (fun p : E × ℝ ↦ C p.1) (𝓝 θ₀ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (C θ₀)) :=
    hC.continuousAt.tendsto.comp (continuous_snd.tendsto (θ₀, θ₀) |>.comp hψ)
  let η : ℝ := δ / (2 * (Lbox + 1) * (‖v‖ + 1))
  have hη_pos : 0 < η := div_pos hδ (by positivity)
  refine ereal_limsup_le_const ?_
  filter_upwards [hC_shift.eventually (hU_open.mem_nhds hCU),
    hC_base.eventually (hU_open.mem_nhds hCU), hC_shift.eventually husc,
    hψ.eventually (hC.isLittleO.bound hη_pos),
    prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))]
    with p hp_shiftU hp_baseU hp_usc hp_fderiv hp_pos
  have ht_pos : 0 < p.2 := hp_pos.2
  rw [EReal.coe_le_coe_iff]
  obtain ⟨⟨P₁, hP₁⟩, hsub₁⟩ := hU_opt (C (p.1 + p.2 • v)) hp_shiftU
  obtain ⟨⟨P₀, hP₀⟩, _⟩ := hU_opt (C p.1) hp_baseU
  have hbdd₀ : BddBelow (uotEnergy φ τ ε a b (C p.1) '' uotAdmissiblePlanSet φ τ ε a b) :=
    ⟨uotEnergy φ τ ε a b (C p.1) P₀,
      by rintro _ ⟨Q, hQ, rfl⟩; exact (mem_uotOptimalPlanSet_iff.mp hP₀).2 hQ⟩
  have hsub_le := uotValue_sub_le_transportPairing hbdd₀ hP₁
  have hg_diff : g (p.1 + p.2 • v) - g p.1 ≤ -transportPairing P₁ (C (p.1 + p.2 • v) - C p.1) := by
    dsimp only [g]
    have hneg : transportPairing P₁ (C p.1 - C (p.1 + p.2 • v)) =
        -transportPairing P₁ (C (p.1 + p.2 • v) - C p.1) := by
      change transportPairingCLM P₁ (C p.1 - C (p.1 + p.2 • v)) =
        -transportPairingCLM P₁ (C (p.1 + p.2 • v) - C p.1)
      rw [← map_neg, neg_sub]
    linarith
  let R : Matrix ι κ ℝ := C (p.1 + p.2 • v) - C p.1 - p.2 • C' v
  have hR_norm : ‖R‖ ≤ η * (p.2 * ‖v‖) := by
    change ‖C (p.1 + p.2 • v) - C p.1 - C' (p.1 + p.2 • v - p.1)‖ ≤
      η * ‖p.1 + p.2 • v - p.1‖ at hp_fderiv
    simpa [R, add_sub_cancel_left, C'.map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le]
      using hp_fderiv
  have hpair_decomp : -transportPairing P₁ (C (p.1 + p.2 • v) - C p.1) =
      p.2 * (-transportPairing P₁ (C' v)) - transportPairing P₁ R := by
    have hR_apply : transportPairingCLM P₁ R =
        transportPairingCLM P₁ (C (p.1 + p.2 • v) - C p.1) - p.2 * transportPairingCLM P₁ (C' v) :=
      by dsimp only [R]; rw [map_sub, map_smul, smul_eq_mul]
    change -transportPairingCLM P₁ (C (p.1 + p.2 • v) - C p.1) =
      p.2 * (-transportPairingCLM P₁ (C' v)) - transportPairingCLM P₁ R
    linarith
  have hP₁_nn : NonnegPlan P₁ :=
    (mem_uotAdmissiblePlanSet_iff.mp (mem_uotOptimalPlanSet_iff.mp hP₁).1).1
  have hpair_R : |transportPairing P₁ R| ≤ p.2 * (δ / 2) := by
    have hL1_pos : 0 < Lbox + 1 := by positivity
    have hv1_pos : 0 < ‖v‖ + 1 := by positivity
    calc |transportPairing P₁ R|
        ≤ planTotalMass P₁ * ‖R‖ := abs_transportPairing_le_planTotalMass_mul_norm hP₁_nn R
      _ ≤ Lbox * (η * (p.2 * ‖v‖)) :=
          mul_le_mul (hmass_box (hsub₁ hP₁)) hR_norm (norm_nonneg R) (by positivity)
      _ ≤ (Lbox + 1) * (η * (p.2 * (‖v‖ + 1))) :=
          mul_le_mul (by linarith)
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith) ht_pos.le) hη_pos.le)
            (by positivity) hL1_pos.le
      _ = p.2 * (δ / 2) := by dsimp only [η]; field_simp [hL1_pos.ne', hv1_pos.ne']
  rw [div_le_iff₀ ht_pos]
  nlinarith [(abs_le.1 hpair_R).1, mul_lt_mul_of_pos_left (hp_usc P₁ hP₁) ht_pos]

/-- Clarke regularity and Danskin directional derivative formula for
$\theta \mapsto -\mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb, C(\theta))$ at $\theta_0$. -/
theorem isClarkeRegularAt_neg_uotValue_comp_and_toReal_clarkeDirDeriv_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : E → Matrix ι κ ℝ} {C' : E →L[ℝ] Matrix ι κ ℝ} {θ₀ : E}
    (hC : HasStrictFDerivAt C C' θ₀) (hC0 : ∀ i j, 0 ≤ C θ₀ i j) :
    IsClarkeRegularAt (fun θ ↦ -uotValue φ τ ε a b (C θ)) θ₀ ∧
      ∀ v : E,
        (clarkeDirDeriv (fun θ ↦ -uotValue φ τ ε a b (C θ)) θ₀ v).toReal =
          sSup ((fun P ↦ -transportPairing P (C' v)) '' uotOptimalPlanSet φ τ ε a b (C θ₀)) := by
  let g : E → ℝ := fun θ ↦ -uotValue φ τ ε a b (C θ)
  let d : E → ℝ := fun v ↦
    sSup ((fun P ↦ -transportPairing P (C' v)) '' uotOptimalPlanSet φ τ ε a b (C θ₀))
  obtain ⟨U, _, hU_open, hCU, _, hU_opt⟩ :=
    exists_open_nhds_uotOptimalPlanSet_subset_box hφ hτ hε hcoerc ha hb hC0
  refine isClarkeRegularAt_and_toReal_clarkeDirDeriv_eq_of_le_of_eventually_gt
    (isLocallyLipschitzAt_neg_uotValue_comp hφ hτ hε hcoerc ha hb hC hC0)
    (fun v ↦ clarkeDirDeriv_neg_uotValue_comp_le_sSup hφ hτ hε hcoerc ha hb hC hC0 v)
    (fun v δ hδ ↦ ?_)
  obtain ⟨P_star, hP_star_opt, hP_star_max⟩ :=
    (isCompact_uotOptimalPlanSet hφ hτ hε hcoerc ha hb hC0).exists_isMaxOn
      (hU_opt (C θ₀) hCU).1 (continuous_transportPairing_left (C' v)).neg.continuousOn
  have hdv_eq : d v = -transportPairing P_star (C' v) :=
    IsGreatest.csSup_eq ⟨⟨P_star, hP_star_opt, rfl⟩,
      by rintro _ ⟨P, hP, rfl⟩; exact hP_star_max hP⟩
  have hC0' : HasFDerivAt C C' (θ₀ + (0 : ℝ) • v) := by simpa using hC.hasFDerivAt
  have hline_C : HasFDerivAt (fun t : ℝ ↦ C (θ₀ + t • v))
      (C'.comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v)) (0 : ℝ) := by
    simpa [Function.comp_def] using
      hC0'.comp (0 : ℝ) (hasStrictFDerivAt_line_zero θ₀ v).hasFDerivAt
  have hpair_deriv : HasDerivAt (fun t : ℝ ↦ -transportPairing P_star (C (θ₀ + t • v)))
      (-transportPairing P_star (C' v)) (0 : ℝ) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (-transportPairingCLM P_star) (C (θ₀ + t • v)))
        (((-transportPairingCLM P_star).comp
          (C'.comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v))) 1) (0 : ℝ) :=
      ((-(transportPairingCLM P_star)).hasFDerivAt.comp (0 : ℝ) hline_C).hasDerivAt
    exact (by simpa [Function.comp_def] using h1 :
      HasDerivAt (fun t : ℝ ↦ -transportPairing P_star (C (θ₀ + t • v))) _ 0).congr_deriv (by simp)
  have hlim_quot : Tendsto
      (fun t : ℝ ↦ (-transportPairing P_star (C (θ₀ + t • v) - C θ₀)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (d v)) := by
    rw [hdv_eq]
    refine hpair_deriv.tendsto_slope_zero_right.congr fun t ↦ ?_
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul, transportPairing_def,
      Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have hC_line_tendsto : Tendsto (fun t : ℝ ↦ C (θ₀ + t • v)) (𝓝[>] (0 : ℝ)) (𝓝 (C θ₀)) :=
    hC.continuousAt.tendsto.comp (tendsto_line_nhdsGT_zero θ₀ v)
  filter_upwards [Metric.tendsto_nhds.1 hlim_quot δ hδ,
    hC_line_tendsto.eventually (hU_open.mem_nhds hCU),
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht_dist ht_U (ht_pos : 0 < t)
  obtain ⟨⟨Pt, hPt⟩, _⟩ := hU_opt (C (θ₀ + t • v)) ht_U
  have hbdd_t :
      BddBelow (uotEnergy φ τ ε a b (C (θ₀ + t • v)) '' uotAdmissiblePlanSet φ τ ε a b) :=
    ⟨uotEnergy φ τ ε a b (C (θ₀ + t • v)) Pt,
      by rintro _ ⟨Q, hQ, rfl⟩; exact (mem_uotOptimalPlanSet_iff.mp hPt).2 hQ⟩
  have hsub_le := uotValue_sub_le_transportPairing hbdd_t hP_star_opt
  have hg_ge : (-transportPairing P_star (C (θ₀ + t • v) - C θ₀)) / t ≤
      (g (θ₀ + t • v) - g θ₀) / t :=
    div_le_div_of_nonneg_right (by dsimp only [g]; linarith) ht_pos.le
  rw [Real.dist_eq, abs_lt] at ht_dist; linarith

/-- Clarke regularity of $\theta \mapsto -\mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb, C(\theta))$
at $\theta_0$. -/
theorem isClarkeRegularAt_neg_uotValue_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : E → Matrix ι κ ℝ} {C' : E →L[ℝ] Matrix ι κ ℝ} {θ₀ : E}
    (hC : HasStrictFDerivAt C C' θ₀) (hC0 : ∀ i j, 0 ≤ C θ₀ i j) :
    IsClarkeRegularAt (fun θ ↦ -uotValue φ τ ε a b (C θ)) θ₀ :=
  (isClarkeRegularAt_neg_uotValue_comp_and_toReal_clarkeDirDeriv_eq
    hφ hτ hε hcoerc ha hb hC hC0).1

/-- Danskin formula for the Clarke directional derivative of
$\theta \mapsto -\mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb, C(\theta))$ at $\theta_0$. -/
theorem toReal_clarkeDirDeriv_neg_uotValue_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : E → Matrix ι κ ℝ} {C' : E →L[ℝ] Matrix ι κ ℝ} {θ₀ : E}
    (hC : HasStrictFDerivAt C C' θ₀) (hC0 : ∀ i j, 0 ≤ C θ₀ i j) (v : E) :
    (clarkeDirDeriv (fun θ ↦ -uotValue φ τ ε a b (C θ)) θ₀ v).toReal =
      sSup ((fun P ↦ -transportPairing P (C' v)) '' uotOptimalPlanSet φ τ ε a b (C θ₀)) :=
  (isClarkeRegularAt_neg_uotValue_comp_and_toReal_clarkeDirDeriv_eq
    hφ hτ hε hcoerc ha hb hC hC0).2 v

/-- Clarke regularity of $C \mapsto -\mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb, C)$ at every
entrywise nonnegative cost matrix $C \ge 0$. -/
theorem isClarkeRegularAt_neg_uotValue {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : Matrix ι κ ℝ} (hC0 : ∀ i j, 0 ≤ C i j) :
    IsClarkeRegularAt (fun C' ↦ -uotValue φ τ ε a b C') C :=
  isClarkeRegularAt_neg_uotValue_comp hφ hτ hε hcoerc ha hb (hasStrictFDerivAt_id C) hC0

/-- Compactness of the negative Danskin pullback set in $E \to_L[\mathbb{R}] \mathbb{R}$. -/
theorem isCompact_image_neg_planCostPullbackCLM
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : Matrix ι κ ℝ} (hC0 : ∀ i j, 0 ≤ C i j) (C' : E →L[ℝ] Matrix ι κ ℝ) :
    IsCompact ((fun P ↦ -planCostPullbackCLM P C') '' uotOptimalPlanSet φ τ ε a b C) :=
  (isCompact_uotOptimalPlanSet hφ hτ hε hcoerc ha hb hC0).image
    (continuous_planCostPullbackCLM C').neg

/-- Convexity of the negative Danskin pullback set in $E \to_L[\mathbb{R}] \mathbb{R}$. -/
theorem convex_image_neg_planCostPullbackCLM
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (C : Matrix ι κ ℝ) (C' : E →L[ℝ] Matrix ι κ ℝ) :
    Convex ℝ ((fun P ↦ -planCostPullbackCLM P C') '' uotOptimalPlanSet φ τ ε a b C) := by
  rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ u v hu hv huv
  refine ⟨u • P₁ + v • P₂, convex_uotOptimalPlanSet hφ hτ hε ha hb C hP₁ hP₂ hu hv huv, ?_⟩
  dsimp only
  rw [planCostPullbackCLM_add, planCostPullbackCLM_smul, planCostPullbackCLM_smul,
    neg_add, smul_neg, smul_neg]

/-- The closed convex hull of the negative optimal-plan pullback set equals the image set itself. -/
theorem closure_convexHull_image_neg_planCostPullbackCLM_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : Matrix ι κ ℝ} (hC0 : ∀ i j, 0 ≤ C i j) (C' : E →L[ℝ] Matrix ι κ ℝ) :
    closure (convexHull ℝ ((fun P ↦ -planCostPullbackCLM P C') ''
      uotOptimalPlanSet φ τ ε a b C)) =
        (fun P ↦ -planCostPullbackCLM P C') '' uotOptimalPlanSet φ τ ε a b C := by
  rw [(convex_image_neg_planCostPullbackCLM hφ hτ hε ha hb C C').convexHull_eq,
    (isCompact_image_neg_planCostPullbackCLM hφ hτ hε hcoerc ha hb hC0 C').isClosed.closure_eq]

/-- The closed convex hull of the positive optimal-plan pullback set equals the image set itself. -/
theorem closure_convexHull_image_planCostPullbackCLM_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : Matrix ι κ ℝ} (hC0 : ∀ i j, 0 ≤ C i j) (C' : E →L[ℝ] Matrix ι κ ℝ) :
    closure (convexHull ℝ ((fun P ↦ planCostPullbackCLM P C') ''
      uotOptimalPlanSet φ τ ε a b C)) =
        (fun P ↦ planCostPullbackCLM P C') '' uotOptimalPlanSet φ τ ε a b C := by
  have hconv : Convex ℝ ((fun P ↦ planCostPullbackCLM P C') '' uotOptimalPlanSet φ τ ε a b C) := by
    rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ u v hu hv huv
    refine ⟨u • P₁ + v • P₂, convex_uotOptimalPlanSet hφ hτ hε ha hb C hP₁ hP₂ hu hv huv, ?_⟩
    dsimp only; rw [planCostPullbackCLM_add, planCostPullbackCLM_smul, planCostPullbackCLM_smul]
  have hcomp :
      IsCompact ((fun P ↦ planCostPullbackCLM P C') '' uotOptimalPlanSet φ τ ε a b C) :=
    (isCompact_uotOptimalPlanSet hφ hτ hε hcoerc ha hb hC0).image
      (continuous_planCostPullbackCLM C')
  rw [hconv.convexHull_eq, hcomp.isClosed.closure_eq]

/-- Closed convex hull inclusion in the Clarke subdifferential of
$\theta \mapsto -\mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb, C(\theta))$ on any normed space. -/
theorem closure_convexHull_neg_planCostPullback_subset_clarkeSubdiff_neg_uotValue_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : E → Matrix ι κ ℝ} {C' : E →L[ℝ] Matrix ι κ ℝ} {θ₀ : E}
    (hC : HasStrictFDerivAt C C' θ₀) (hC0 : ∀ i j, 0 ≤ C θ₀ i j) :
    closure (convexHull ℝ ((fun P ↦ -planCostPullbackCLM P C') ''
      uotOptimalPlanSet φ τ ε a b (C θ₀))) ⊆
        clarkeSubdiff (fun θ ↦ -uotValue φ τ ε a b (C θ)) θ₀ := by
  rw [closure_convexHull_image_neg_planCostPullbackCLM_eq hφ hτ hε hcoerc ha hb hC0 C']
  rintro _ ⟨P, hP, rfl⟩
  rw [mem_clarkeSubdiff_iff]; intro v
  rcases isLocallyLipschitzAt_iff.mp
    (isLocallyLipschitzAt_neg_uotValue_comp hφ hτ hε hcoerc ha hb hC hC0) with ⟨K, hK⟩
  rw [← hK.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff,
    toReal_clarkeDirDeriv_neg_uotValue_comp hφ hτ hε hcoerc ha hb hC hC0 v]
  have hbdd :
      BddAbove ((fun Q ↦ -transportPairing Q (C' v)) '' uotOptimalPlanSet φ τ ε a b (C θ₀)) :=
    ((isCompact_uotOptimalPlanSet hφ hτ hε hcoerc ha hb hC0).image
      (continuous_transportPairing_left (C' v)).neg).bddAbove
  simpa using le_csSup hbdd ⟨P, hP, rfl⟩

/-- Closed convex hull inclusion in the Clarke subdifferential of
$\theta \mapsto \mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb, C(\theta))$ on any normed space. -/
theorem closure_convexHull_planCostPullback_subset_clarkeSubdiff_uotValue_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : E → Matrix ι κ ℝ} {C' : E →L[ℝ] Matrix ι κ ℝ} {θ₀ : E}
    (hC : HasStrictFDerivAt C C' θ₀) (hC0 : ∀ i j, 0 ≤ C θ₀ i j) :
    closure (convexHull ℝ ((fun P ↦ planCostPullbackCLM P C') ''
      uotOptimalPlanSet φ τ ε a b (C θ₀))) ⊆
        clarkeSubdiff (fun θ ↦ uotValue φ τ ε a b (C θ)) θ₀ := by
  rw [closure_convexHull_image_planCostPullbackCLM_eq hφ hτ hε hcoerc ha hb hC0 C']
  rintro _ ⟨P, hP, rfl⟩
  have hsub := closure_convexHull_neg_planCostPullback_subset_clarkeSubdiff_neg_uotValue_comp
    hφ hτ hε hcoerc ha hb hC hC0
  rw [closure_convexHull_image_neg_planCostPullbackCLM_eq hφ hτ hε hcoerc ha hb hC0 C'] at hsub
  have hmem : -planCostPullbackCLM P C' ∈
      clarkeSubdiff (-(fun θ ↦ uotValue φ τ ε a b (C θ))) θ₀ := hsub ⟨P, hP, rfl⟩
  rwa [clarkeSubdiff_neg, Set.mem_neg, neg_neg] at hmem

/-- Full finite-dimensional Clarke subdifferential equality for the negative UOT loss
$\theta \mapsto -\mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb, C(\theta))$. -/
theorem clarkeSubdiff_neg_uotValue_comp_eq_closure_convexHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : E → Matrix ι κ ℝ} {C' : E →L[ℝ] Matrix ι κ ℝ} {θ₀ : E}
    (hC : HasStrictFDerivAt C C' θ₀) (hC0 : ∀ i j, 0 ≤ C θ₀ i j) :
    clarkeSubdiff (fun θ ↦ -uotValue φ τ ε a b (C θ)) θ₀ =
      closure (convexHull ℝ ((fun P ↦ -planCostPullbackCLM P C') ''
        uotOptimalPlanSet φ τ ε a b (C θ₀))) := by
  refine clarkeSubdiff_eq_of_isClosed_of_convex_of_sSup_eq
    (isLocallyLipschitzAt_neg_uotValue_comp hφ hτ hε hcoerc ha hb hC hC0)
    isClosed_closure (convex_convexHull ℝ _).closure
    (closure_convexHull_neg_planCostPullback_subset_clarkeSubdiff_neg_uotValue_comp
      hφ hτ hε hcoerc ha hb hC hC0)
    fun v ↦ ?_
  rw [closure_convexHull_image_neg_planCostPullbackCLM_eq hφ hτ hε hcoerc ha hb hC0 C',
    toReal_clarkeDirDeriv_neg_uotValue_comp hφ hτ hε hcoerc ha hb hC hC0 v]
  obtain ⟨P_max, hP_max_opt, hP_max⟩ :=
    (isCompact_uotOptimalPlanSet hφ hτ hε hcoerc ha hb hC0).exists_isMaxOn
      (nonempty_uotOptimalPlanSet hφ hτ hε hcoerc ha hb hC0)
      (continuous_transportPairing_left (C' v)).neg.continuousOn
  have hmax_eq : sSup ((fun P ↦ -transportPairing P (C' v)) ''
      uotOptimalPlanSet φ τ ε a b (C θ₀)) = -transportPairing P_max (C' v) :=
    IsGreatest.csSup_eq ⟨⟨P_max, hP_max_opt, rfl⟩,
      by rintro _ ⟨P, hP, rfl⟩; exact hP_max hP⟩
  exact ⟨-planCostPullbackCLM P_max C', ⟨P_max, hP_max_opt, rfl⟩, by simp [hmax_eq]⟩

/-- Full finite-dimensional Clarke subdifferential equality for the positive UOT value
$\theta \mapsto \mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb, C(\theta))$. -/
theorem clarkeSubdiff_uotValue_comp_eq_closure_convexHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : E → Matrix ι κ ℝ} {C' : E →L[ℝ] Matrix ι κ ℝ} {θ₀ : E}
    (hC : HasStrictFDerivAt C C' θ₀) (hC0 : ∀ i j, 0 ≤ C θ₀ i j) :
    clarkeSubdiff (fun θ ↦ uotValue φ τ ε a b (C θ)) θ₀ =
      closure (convexHull ℝ ((fun P ↦ planCostPullbackCLM P C') ''
        uotOptimalPlanSet φ τ ε a b (C θ₀))) := by
  have hneg := clarkeSubdiff_neg_uotValue_comp_eq_closure_convexHull
    hφ hτ hε hcoerc ha hb hC hC0
  rw [closure_convexHull_image_neg_planCostPullbackCLM_eq hφ hτ hε hcoerc ha hb hC0 C'] at hneg
  rw [closure_convexHull_image_planCostPullbackCLM_eq hφ hτ hε hcoerc ha hb hC0 C']
  have hfun : (fun θ ↦ uotValue φ τ ε a b (C θ)) = -(fun θ ↦ -uotValue φ τ ε a b (C θ)) := by
    ext θ; simp
  rw [hfun, clarkeSubdiff_neg, hneg]
  ext ξ; simp only [Set.mem_neg, Set.mem_image]
  exact ⟨fun ⟨P, hP, hPξ⟩ ↦ ⟨P, hP, neg_inj.mp hPξ⟩,
    fun ⟨P, hP, hPξ⟩ ↦ ⟨P, hP, congrArg Neg.neg hPξ⟩⟩

/-- Exact 1D / coordinate-slice Clarke subdifferential equality for
$t \mapsto -\mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb, C(\theta_0 + t v))$ at $t = 0$. -/
theorem clarkeSubdiff_neg_uotValue_comp_line_eq_closure_convexHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : E → Matrix ι κ ℝ} {C' : E →L[ℝ] Matrix ι κ ℝ} {θ₀ : E}
    (hC : HasStrictFDerivAt C C' θ₀) (hC0 : ∀ i j, 0 ≤ C θ₀ i j) (v : E) :
    let L_v : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
    clarkeSubdiff (fun t : ℝ ↦ -uotValue φ τ ε a b (C (θ₀ + t • v))) 0 =
      closure (convexHull ℝ ((fun P ↦ -planCostPullbackCLM P (C'.comp L_v)) ''
        uotOptimalPlanSet φ τ ε a b (C θ₀))) := by
  intro L_v
  have hC0' : HasStrictFDerivAt C C' (θ₀ + (0 : ℝ) • v) := by simpa using hC
  have hC_line : HasStrictFDerivAt (fun t : ℝ ↦ C (θ₀ + t • v)) (C'.comp L_v) (0 : ℝ) := by
    simpa [Function.comp_def] using hC0'.comp (0 : ℝ) (hasStrictFDerivAt_line_zero θ₀ v)
  have hC0_line : ∀ i j, 0 ≤ C (θ₀ + (0 : ℝ) • v) i j := by simpa using hC0
  simpa using clarkeSubdiff_neg_uotValue_comp_eq_closure_convexHull
    hφ hτ hε hcoerc ha hb hC_line hC0_line

/-- Exact 1D / coordinate-slice Clarke subdifferential equality for
$t \mapsto \mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb, C(\theta_0 + t v))$ at $t = 0$. -/
theorem clarkeSubdiff_uotValue_comp_line_eq_closure_convexHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : E → Matrix ι κ ℝ} {C' : E →L[ℝ] Matrix ι κ ℝ} {θ₀ : E}
    (hC : HasStrictFDerivAt C C' θ₀) (hC0 : ∀ i j, 0 ≤ C θ₀ i j) (v : E) :
    let L_v : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
    clarkeSubdiff (fun t : ℝ ↦ uotValue φ τ ε a b (C (θ₀ + t • v))) 0 =
      closure (convexHull ℝ ((fun P ↦ planCostPullbackCLM P (C'.comp L_v)) ''
        uotOptimalPlanSet φ τ ε a b (C θ₀))) := by
  intro L_v
  have hC0' : HasStrictFDerivAt C C' (θ₀ + (0 : ℝ) • v) := by simpa using hC
  have hC_line : HasStrictFDerivAt (fun t : ℝ ↦ C (θ₀ + t • v)) (C'.comp L_v) (0 : ℝ) := by
    simpa [Function.comp_def] using hC0'.comp (0 : ℝ) (hasStrictFDerivAt_line_zero θ₀ v)
  have hC0_line : ∀ i j, 0 ≤ C (θ₀ + (0 : ℝ) • v) i j := by simpa using hC0
  simpa using clarkeSubdiff_uotValue_comp_eq_closure_convexHull
    hφ hτ hε hcoerc ha hb hC_line hC0_line

/-- Singleton collapse of $\partial_C (-\mathrm{OT}_\phi^{\tau, \varepsilon} \circ C)(\theta_0)$
when $\varepsilon > 0$. -/
theorem clarkeSubdiff_neg_uotValue_comp_eq_singleton_of_eps_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : E → Matrix ι κ ℝ} {C' : E →L[ℝ] Matrix ι κ ℝ} {θ₀ : E}
    (hC : HasStrictFDerivAt C C' θ₀) (hC0 : ∀ i j, 0 ≤ C θ₀ i j)
    {P_star : Matrix ι κ ℝ} (hP_star : P_star ∈ uotOptimalPlanSet φ τ ε a b (C θ₀)) :
    clarkeSubdiff (fun θ ↦ -uotValue φ τ ε a b (C θ)) θ₀ = {-planCostPullbackCLM P_star C'} := by
  have hopt_eq : uotOptimalPlanSet φ τ ε a b (C θ₀) = {P_star} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hP_star, fun P hP ↦
      subsingleton_uotOptimalPlanSet_of_eps_pos hφ hτ hε ha hb (C θ₀) hP hP_star⟩
  refine clarkeSubdiff_eq_singleton_of_toReal_clarkeDirDeriv_eq
    (isLocallyLipschitzAt_neg_uotValue_comp hφ hτ hε.le (Or.inr hε) ha hb hC hC0) fun v ↦ ?_
  rw [toReal_clarkeDirDeriv_neg_uotValue_comp hφ hτ hε.le (Or.inr hε) ha hb hC hC0 v, hopt_eq]
  simp

/-- Singleton collapse of $\partial_C (\mathrm{OT}_\phi^{\tau, \varepsilon} \circ C)(\theta_0)$
when $\varepsilon > 0$. -/
theorem clarkeSubdiff_uotValue_comp_eq_singleton_of_eps_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : E → Matrix ι κ ℝ} {C' : E →L[ℝ] Matrix ι κ ℝ} {θ₀ : E}
    (hC : HasStrictFDerivAt C C' θ₀) (hC0 : ∀ i j, 0 ≤ C θ₀ i j)
    {P_star : Matrix ι κ ℝ} (hP_star : P_star ∈ uotOptimalPlanSet φ τ ε a b (C θ₀)) :
    clarkeSubdiff (fun θ ↦ uotValue φ τ ε a b (C θ)) θ₀ = {planCostPullbackCLM P_star C'} := by
  have hneg := clarkeSubdiff_neg_uotValue_comp_eq_singleton_of_eps_pos
    hφ hτ hε ha hb hC hC0 hP_star
  have hfun : (fun θ ↦ uotValue φ τ ε a b (C θ)) = -(fun θ ↦ -uotValue φ τ ε a b (C θ)) := by
    ext θ; simp
  rw [hfun, clarkeSubdiff_neg, hneg, Set.neg_singleton, neg_neg]

/-- When $\varepsilon > 0$, $+\mathrm{OT}_\phi^{\tau, \varepsilon} \circ C$ is Clarke regular at
$\theta_0$ with directional derivative $\langle P_\star, C'(v) \rangle$. -/
theorem isClarkeRegularAt_uotValue_comp_and_toReal_clarkeDirDeriv_eq_of_eps_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : E → Matrix ι κ ℝ} {C' : E →L[ℝ] Matrix ι κ ℝ} {θ₀ : E}
    (hC : HasStrictFDerivAt C C' θ₀) (hC0 : ∀ i j, 0 ≤ C θ₀ i j)
    {P_star : Matrix ι κ ℝ} (hP_star : P_star ∈ uotOptimalPlanSet φ τ ε a b (C θ₀)) :
    IsClarkeRegularAt (fun θ ↦ uotValue φ τ ε a b (C θ)) θ₀ ∧
      ∀ v : E,
        (clarkeDirDeriv (fun θ ↦ uotValue φ τ ε a b (C θ)) θ₀ v).toReal =
          transportPairing P_star (C' v) := by
  have hopt_eq : uotOptimalPlanSet φ τ ε a b (C θ₀) = {P_star} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hP_star, fun P hP ↦
      subsingleton_uotOptimalPlanSet_of_eps_pos hφ hτ hε ha hb (C θ₀) hP hP_star⟩
  have hneg_reg := isClarkeRegularAt_neg_uotValue_comp hφ hτ hε.le (Or.inr hε) ha hb hC hC0
  have hneg_dir (w : E) :
      (clarkeDirDeriv (fun θ ↦ -uotValue φ τ ε a b (C θ)) θ₀ w).toReal =
        -transportPairing P_star (C' w) := by
    rw [toReal_clarkeDirDeriv_neg_uotValue_comp hφ hτ hε.le (Or.inr hε) ha hb hC hC0 w, hopt_eq]
    simp
  have hpos_dir (v : E) :
      (clarkeDirDeriv (fun θ ↦ uotValue φ τ ε a b (C θ)) θ₀ v).toReal =
        transportPairing P_star (C' v) := by
    have hrefl : clarkeDirDeriv (fun θ ↦ uotValue φ τ ε a b (C θ)) θ₀ v =
        clarkeDirDeriv (fun θ ↦ -uotValue φ τ ε a b (C θ)) θ₀ (-v) := by
      simpa using clarkeDirDeriv_neg_fun (fun θ ↦ -uotValue φ τ ε a b (C θ)) θ₀ v
    rw [hrefl, hneg_dir (-v), C'.map_neg]
    simp only [transportPairing_def, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_neg]
  refine ⟨⟨isLocallyLipschitzAt_uotValue_comp hφ hτ hε.le (Or.inr hε) ha hb hC hC0, fun v ↦ ?_⟩,
    hpos_dir⟩
  rw [hpos_dir v]
  have hlim := (hneg_reg.tendsto_div v).neg
  rw [hneg_dir v, neg_neg] at hlim
  exact hlim.congr fun t ↦ by ring

/-- For $\varepsilon > 0$, both the Unbalanced Sinkhorn Divergence and its negation are Clarke
regular at $\theta_0$, with singleton Clarke subdifferential. -/
theorem isClarkeRegularAt_unbalancedSinkhornDiv_comp_of_eps_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C_xy : E → Matrix ι κ ℝ} {C'_xy : E →L[ℝ] Matrix ι κ ℝ}
    {C_xx : E → Matrix ι ι ℝ} {C'_xx : E →L[ℝ] Matrix ι ι ℝ}
    {C_yy : E → Matrix κ κ ℝ} {C'_yy : E →L[ℝ] Matrix κ κ ℝ} {θ₀ : E}
    (hC_xy : HasStrictFDerivAt C_xy C'_xy θ₀) (hC0_xy : ∀ i j, 0 ≤ C_xy θ₀ i j)
    (hC_xx : HasStrictFDerivAt C_xx C'_xx θ₀) (hC0_xx : ∀ i j, 0 ≤ C_xx θ₀ i j)
    (hC_yy : HasStrictFDerivAt C_yy C'_yy θ₀) (hC0_yy : ∀ i j, 0 ≤ C_yy θ₀ i j)
    {P_xy : Matrix ι κ ℝ} (hP_xy : P_xy ∈ uotOptimalPlanSet φ τ ε a b (C_xy θ₀))
    {P_xx : Matrix ι ι ℝ} (hP_xx : P_xx ∈ uotOptimalPlanSet φ τ ε a a (C_xx θ₀))
    {P_yy : Matrix κ κ ℝ} (hP_yy : P_yy ∈ uotOptimalPlanSet φ τ ε b b (C_yy θ₀)) :
    IsClarkeRegularAt
        (fun θ ↦ unbalancedSinkhornDiv φ τ ε a b (C_xy θ) (C_xx θ) (C_yy θ)) θ₀ ∧
      IsClarkeRegularAt
        (fun θ ↦ -unbalancedSinkhornDiv φ τ ε a b (C_xy θ) (C_xx θ) (C_yy θ)) θ₀ ∧
      clarkeSubdiff
        (fun θ ↦ unbalancedSinkhornDiv φ τ ε a b (C_xy θ) (C_xx θ) (C_yy θ)) θ₀ =
        {planCostPullbackCLM P_xy C'_xy -
          (1 / 2 : ℝ) • planCostPullbackCLM P_xx C'_xx -
          (1 / 2 : ℝ) • planCostPullbackCLM P_yy C'_yy} := by
  have h1 := isClarkeRegularAt_uotValue_comp_and_toReal_clarkeDirDeriv_eq_of_eps_pos
    hφ hτ hε ha hb hC_xy hC0_xy hP_xy
  have h2_neg := isClarkeRegularAt_neg_uotValue_comp_and_toReal_clarkeDirDeriv_eq
    hφ hτ hε.le (Or.inr hε) ha ha hC_xx hC0_xx
  have h3_neg := isClarkeRegularAt_neg_uotValue_comp_and_toReal_clarkeDirDeriv_eq
    hφ hτ hε.le (Or.inr hε) hb hb hC_yy hC0_yy
  have hopt_xx : uotOptimalPlanSet φ τ ε a a (C_xx θ₀) = {P_xx} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hP_xx, fun P hP ↦
      subsingleton_uotOptimalPlanSet_of_eps_pos hφ hτ hε ha ha (C_xx θ₀) hP hP_xx⟩
  have hopt_yy : uotOptimalPlanSet φ τ ε b b (C_yy θ₀) = {P_yy} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hP_yy, fun P hP ↦
      subsingleton_uotOptimalPlanSet_of_eps_pos hφ hτ hε hb hb (C_yy θ₀) hP hP_yy⟩
  let f₁ : E → ℝ := fun θ ↦ uotValue φ τ ε a b (C_xy θ)
  let f₂ : E → ℝ := (1 / 2 : ℝ) • fun θ ↦ -uotValue φ τ ε a a (C_xx θ)
  let f₃ : E → ℝ := (1 / 2 : ℝ) • fun θ ↦ -uotValue φ τ ε b b (C_yy θ)
  let f₄ : E → ℝ := fun _ ↦ (ε / 2) * (vectorMass a - vectorMass b) ^ 2
  have hf₂_reg : IsClarkeRegularAt f₂ θ₀ := h2_neg.1.const_smul_of_nonneg (by norm_num)
  have hf₃_reg : IsClarkeRegularAt f₃ θ₀ := h3_neg.1.const_smul_of_nonneg (by norm_num)
  have hf₄_strict : HasStrictFDerivAt f₄ 0 θ₀ :=
    hasStrictFDerivAt_const (𝕜 := ℝ) ((ε / 2) * (vectorMass a - vectorMass b) ^ 2) θ₀
  have hf₂_dir (v : E) : (clarkeDirDeriv f₂ θ₀ v).toReal =
      -(1 / 2 : ℝ) * transportPairing P_xx (C'_xx v) := by
    rw [toReal_clarkeDirDeriv_smul_of_pos h2_neg.1.isLocallyLipschitzAt (by norm_num) v,
      h2_neg.2 v, hopt_xx]
    simp
  have hf₃_dir (v : E) : (clarkeDirDeriv f₃ θ₀ v).toReal =
      -(1 / 2 : ℝ) * transportPairing P_yy (C'_yy v) := by
    rw [toReal_clarkeDirDeriv_smul_of_pos h3_neg.1.isLocallyLipschitzAt (by norm_num) v,
      h3_neg.2 v, hopt_yy]
    simp
  have hf₄_dir (v : E) : (clarkeDirDeriv f₄ θ₀ v).toReal = 0 := by
    rw [hf₄_strict.clarkeDirDeriv_eq v]; simp
  have h12 := h1.1.add_and_toReal_clarkeDirDeriv_eq hf₂_reg
  have h123 := h12.1.add_and_toReal_clarkeDirDeriv_eq hf₃_reg
  have h1234 := h123.1.add_and_toReal_clarkeDirDeriv_eq (isClarkeRegularAt_of_hasStrictFDerivAt
    hf₄_strict)
  have hfun_eq : (fun θ ↦ unbalancedSinkhornDiv φ τ ε a b (C_xy θ) (C_xx θ) (C_yy θ)) =
      f₁ + f₂ + f₃ + f₄ := by
    ext θ
    change unbalancedSinkhornDiv φ τ ε a b (C_xy θ) (C_xx θ) (C_yy θ) =
      f₁ θ + f₂ θ + f₃ θ + f₄ θ
    rw [unbalancedSinkhornDiv_def]
    dsimp only [f₁, f₂, f₃, f₄, Pi.smul_apply, smul_eq_mul]; ring
  have hpos_reg : IsClarkeRegularAt
      (fun θ ↦ unbalancedSinkhornDiv φ τ ε a b (C_xy θ) (C_xx θ) (C_yy θ)) θ₀ := by
    rw [hfun_eq]; exact h1234.1
  have hpos_dir (v : E) :
      (clarkeDirDeriv
        (fun θ ↦ unbalancedSinkhornDiv φ τ ε a b (C_xy θ) (C_xx θ) (C_yy θ)) θ₀ v).toReal =
        (planCostPullbackCLM P_xy C'_xy -
          (1 / 2 : ℝ) • planCostPullbackCLM P_xx C'_xx -
          (1 / 2 : ℝ) • planCostPullbackCLM P_yy C'_yy) v := by
    rw [hfun_eq, h1234.2 v, h123.2 v, h12.2 v, h1.2 v, hf₂_dir v, hf₃_dir v, hf₄_dir v]
    simp only [sub_apply, smul_apply, planCostPullbackCLM_apply, smul_eq_mul]; ring
  have hneg_reg : IsClarkeRegularAt
      (fun θ ↦ -unbalancedSinkhornDiv φ τ ε a b (C_xy θ) (C_xx θ) (C_yy θ)) θ₀ := by
    refine ⟨hpos_reg.isLocallyLipschitzAt.neg, fun v ↦ ?_⟩
    rw [clarkeDirDeriv_neg_fun _ θ₀ v, hpos_dir (-v), ContinuousLinearMap.map_neg]
    have hlim := (hpos_reg.tendsto_div v).neg
    rw [hpos_dir v] at hlim
    exact hlim.congr fun t ↦ by ring
  exact ⟨hpos_reg, hneg_reg,
    clarkeSubdiff_eq_singleton_of_toReal_clarkeDirDeriv_eq hpos_reg.isLocallyLipschitzAt hpos_dir⟩

/-- Unified Clarke regularity of the negative Unbalanced Sinkhorn Divergence
$\theta \mapsto -S_\phi^{\tau, \varepsilon}(\aa, \bb, C_{XY}(\theta), C_{XX}(\theta),
C_{YY}(\theta))$ for all $\varepsilon \ge 0$. -/
theorem isClarkeRegularAt_neg_unbalancedSinkhornDiv_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C_xy : E → Matrix ι κ ℝ} {C'_xy : E →L[ℝ] Matrix ι κ ℝ}
    {C_xx : E → Matrix ι ι ℝ} {C'_xx : E →L[ℝ] Matrix ι ι ℝ}
    {C_yy : E → Matrix κ κ ℝ} {C'_yy : E →L[ℝ] Matrix κ κ ℝ} {θ₀ : E}
    (hC_xy : HasStrictFDerivAt C_xy C'_xy θ₀) (hC0_xy : ∀ i j, 0 ≤ C_xy θ₀ i j)
    (hC_xx : HasStrictFDerivAt C_xx C'_xx θ₀) (hC0_xx : ∀ i i', 0 ≤ C_xx θ₀ i i')
    (hC_yy : HasStrictFDerivAt C_yy C'_yy θ₀) (hC0_yy : ∀ j j', 0 ≤ C_yy θ₀ j j')
    (hzero_eps : ε = 0 → ∀ᶠ θ in 𝓝 θ₀,
      (∀ i i', 0 ≤ C_xx θ i i') ∧ (∀ i, C_xx θ i i = 0) ∧
      (∀ j j', 0 ≤ C_yy θ j j') ∧ (∀ j, C_yy θ j j = 0)) :
    IsClarkeRegularAt
      (fun θ ↦ -unbalancedSinkhornDiv φ τ ε a b (C_xy θ) (C_xx θ) (C_yy θ)) θ₀ := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · refine (isClarkeRegularAt_neg_uotValue_comp hφ hτ le_rfl hcoerc ha hb hC_xy hC0_xy).congr_nhds
      ?_
    filter_upwards [hzero_eps rfl] with θ ⟨h1, h2, h3, h4⟩
    change -uotValue φ τ 0 a b (C_xy θ) =
      -unbalancedSinkhornDiv φ τ 0 a b (C_xy θ) (C_xx θ) (C_yy θ)
    rw [unbalancedSinkhornDiv_zero_eps_eq_uotValue hφ hτ ha hb (C_xy θ) h1 h2 h3 h4]
  · obtain ⟨P_xy, hP_xy, _⟩ :=
      existsUnique_mem_uotOptimalPlanSet_of_eps_pos hφ hτ hε_pos ha hb (C_xy θ₀)
    obtain ⟨P_xx, hP_xx, _⟩ :=
      existsUnique_mem_uotOptimalPlanSet_of_eps_pos hφ hτ hε_pos ha ha (C_xx θ₀)
    obtain ⟨P_yy, hP_yy, _⟩ :=
      existsUnique_mem_uotOptimalPlanSet_of_eps_pos hφ hτ hε_pos hb hb (C_yy θ₀)
    exact (isClarkeRegularAt_unbalancedSinkhornDiv_comp_of_eps_pos
      hφ hτ hε_pos ha hb hC_xy hC0_xy hC_xx hC0_xx hC_yy hC0_yy hP_xy hP_xx hP_yy).2.1

end CustomLemma7

/-! ### 3. Explicit Sample-Tuple Chain Rule (`appendix.tex:477-492`) -/

section SampleChainRule

/-- Continuous linear map $E \to_L[\mathbb{R}] \mathrm{Matrix}\;\iota\;\kappa\;\mathbb{R}$ sending
$v \in E$ to the matrix with $(j, k)$-entry $\mathrm{cy}'_{j, k}(Y'_k(v))$. -/
noncomputable def sampleCostDerivCLM
    {ι κ E F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (Y' : κ → E →L[ℝ] F₂) (cy' : ι → κ → F₂ →L[ℝ] ℝ) : E →L[ℝ] Matrix ι κ ℝ :=
  ContinuousLinearMap.pi fun j : ι ↦ ContinuousLinearMap.pi fun k : κ ↦ (cy' j k).comp (Y' k)

/-- Definitional unfolding of `sampleCostDerivCLM`. -/
theorem sampleCostDerivCLM_def
    {ι κ E F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (Y' : κ → E →L[ℝ] F₂) (cy' : ι → κ → F₂ →L[ℝ] ℝ) :
    sampleCostDerivCLM Y' cy' =
      ContinuousLinearMap.pi fun j : ι ↦
        ContinuousLinearMap.pi fun k : κ ↦ (cy' j k).comp (Y' k) := rfl

/-- Entrywise evaluation of `sampleCostDerivCLM`. -/
@[simp]
theorem sampleCostDerivCLM_apply
    {ι κ E F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (Y' : κ → E →L[ℝ] F₂) (cy' : ι → κ → F₂ →L[ℝ] ℝ) (v : E) (j : ι) (k : κ) :
    sampleCostDerivCLM Y' cy' v j k = cy' j k (Y' k v) := rfl

/-- Evaluation of `planCostPullbackCLM P (sampleCostDerivCLM Y' cy')` expands as
$\sum_{j, k} P_{j, k} \, \mathrm{cy}'_{j, k}(Y'_k(v))$. -/
theorem planCostPullbackCLM_sampleCostDerivCLM_apply
    {ι κ E F₂ : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (P : Matrix ι κ ℝ) (Y' : κ → E →L[ℝ] F₂) (cy' : ι → κ → F₂ →L[ℝ] ℝ) (v : E) :
    planCostPullbackCLM P (sampleCostDerivCLM Y' cy') v =
      ∑ j : ι, ∑ k : κ, P j k * cy' j k (Y' k v) := by
  simp [planCostPullbackCLM_apply, transportPairing_def]

/-- Sample-tuple chain rule for `groundCostMatrix`. -/
theorem hasStrictFDerivAt_groundCostMatrix_sample
    {ι κ F₁ E F₂ : Type*} [Finite ι] [Finite κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {c : F₁ → F₂ → ℝ} {X : ι → F₁} {Y : E → κ → F₂} {θ₀ : E}
    {Y' : κ → E →L[ℝ] F₂} {cy' : ι → κ → F₂ →L[ℝ] ℝ}
    (hY : ∀ k, HasStrictFDerivAt (fun θ ↦ Y θ k) (Y' k) θ₀)
    (hc : ∀ j k, HasStrictFDerivAt (c (X j)) (cy' j k) (Y θ₀ k)) :
    HasStrictFDerivAt (fun θ ↦ groundCostMatrix c X (Y θ)) (sampleCostDerivCLM Y' cy') θ₀ := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  rw [show (fun θ ↦ groundCostMatrix c X (Y θ)) = fun θ j k ↦ c (X j) (Y θ k) by
    ext θ j k; exact groundCostMatrix_apply c X (Y θ) j k]
  exact hasStrictFDerivAt_pi.mpr fun j ↦ hasStrictFDerivAt_pi.mpr fun k ↦
    by simpa [Function.comp_def] using (hc j k).comp θ₀ (hY k)

/-- Clarke regularity of the uniform-weight minibatch negative UOT loss under the sample-tuple
chain rule. -/
theorem isClarkeRegularAt_neg_uotValue_groundCostMatrix
    {m : ℕ} {F₁ E F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {c : F₁ → F₂ → ℝ} {X : Fin m → F₁} {Y : E → Fin m → F₂} {θ₀ : E}
    {Y' : Fin m → E →L[ℝ] F₂} {cy' : Fin m → Fin m → F₂ →L[ℝ] ℝ}
    (hY : ∀ k, HasStrictFDerivAt (fun θ ↦ Y θ k) (Y' k) θ₀)
    (hc : ∀ j k, HasStrictFDerivAt (c (X j)) (cy' j k) (Y θ₀ k))
    (hc0 : ∀ j k, 0 ≤ c (X j) (Y θ₀ k)) :
    IsClarkeRegularAt
      (fun θ ↦ -uotValue φ τ ε (uniformWeight m) (uniformWeight m)
        (groundCostMatrix c X (Y θ))) θ₀ :=
  isClarkeRegularAt_neg_uotValue_comp hφ hτ hε hcoerc
    (uniformWeight_nonneg m) (uniformWeight_nonneg m)
    (hasStrictFDerivAt_groundCostMatrix_sample hY hc)
    (fun j k ↦ by rw [groundCostMatrix_apply]; exact hc0 j k)

/-- Full finite-dimensional Clarke subdifferential formulas for the uniform-weight minibatch
negative UOT loss and positive UOT value under the sample-tuple chain rule. -/
theorem clarkeSubdiff_neg_uotValue_groundCostMatrix_eq
    {m : ℕ} {F₁ E F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {c : F₁ → F₂ → ℝ} {X : Fin m → F₁} {Y : E → Fin m → F₂} {θ₀ : E}
    {Y' : Fin m → E →L[ℝ] F₂} {cy' : Fin m → Fin m → F₂ →L[ℝ] ℝ}
    (hY : ∀ k, HasStrictFDerivAt (fun θ ↦ Y θ k) (Y' k) θ₀)
    (hc : ∀ j k, HasStrictFDerivAt (c (X j)) (cy' j k) (Y θ₀ k))
    (hc0 : ∀ j k, 0 ≤ c (X j) (Y θ₀ k)) :
    clarkeSubdiff
        (fun θ ↦ -uotValue φ τ ε (uniformWeight m) (uniformWeight m)
          (groundCostMatrix c X (Y θ))) θ₀ =
      closure (convexHull ℝ
        ((fun P ↦ -planCostPullbackCLM P (sampleCostDerivCLM Y' cy')) ''
          uotOptimalPlanSet φ τ ε (uniformWeight m) (uniformWeight m)
            (groundCostMatrix c X (Y θ₀)))) ∧
      clarkeSubdiff
        (fun θ ↦ uotValue φ τ ε (uniformWeight m) (uniformWeight m)
          (groundCostMatrix c X (Y θ))) θ₀ =
      closure (convexHull ℝ
        ((fun P ↦ planCostPullbackCLM P (sampleCostDerivCLM Y' cy')) ''
          uotOptimalPlanSet φ τ ε (uniformWeight m) (uniformWeight m)
            (groundCostMatrix c X (Y θ₀)))) :=
  ⟨clarkeSubdiff_neg_uotValue_comp_eq_closure_convexHull hφ hτ hε hcoerc
      (uniformWeight_nonneg m) (uniformWeight_nonneg m)
      (hasStrictFDerivAt_groundCostMatrix_sample hY hc)
      (fun j k ↦ by rw [groundCostMatrix_apply]; exact hc0 j k),
    clarkeSubdiff_uotValue_comp_eq_closure_convexHull hφ hτ hε hcoerc
      (uniformWeight_nonneg m) (uniformWeight_nonneg m)
      (hasStrictFDerivAt_groundCostMatrix_sample hY hc)
      (fun j k ↦ by rw [groundCostMatrix_apply]; exact hc0 j k)⟩

/-- Clarke regularity of the parameterized negative minibatch Unbalanced Sinkhorn Divergence
$\theta \mapsto -\mathrm{minibatchSinkhornKernel}\;m\;\phi\;\tau\;\varepsilon\;c\;X\;(Y\;\theta)$
for all $\varepsilon \ge 0$ when $c$ is $\mathbf{C}^1$, nonnegative, and zero on the diagonal. -/
theorem isClarkeRegularAt_neg_minibatchSinkhornKernel
    {m : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {c : F → F → ℝ} (hc_diff : ContDiff ℝ 1 (Function.uncurry c))
    (hc0 : ∀ x y, 0 ≤ c x y) (hcdiag : ∀ x, c x x = 0)
    (X : Fin m → F) {Y : E → Fin m → F} {θ₀ : E}
    (hY : ∀ k, ContDiffAt ℝ 1 (fun θ ↦ Y θ k) θ₀) :
    IsClarkeRegularAt (fun θ ↦ -minibatchSinkhornKernel m φ τ ε c X (Y θ)) θ₀ := by
  have hY_strict : ∀ k, HasStrictFDerivAt (fun θ ↦ Y θ k) (fderiv ℝ (fun θ ↦ Y θ k) θ₀) θ₀ :=
    fun k ↦ (hY k).hasStrictFDerivAt_fderiv one_ne_zero
  have hc_xy : ∀ j k, HasStrictFDerivAt (c (X j))
      ((fderiv ℝ (Function.uncurry c) (X j, Y θ₀ k)).comp (ContinuousLinearMap.inr ℝ F F))
      (Y θ₀ k) := fun j k ↦ by
    have hc_at := (hc_diff.contDiffAt (x := (X j, Y θ₀ k))).hasStrictFDerivAt_fderiv one_ne_zero
    have h1 := hc_at.comp (Y θ₀ k)
      ((hasStrictFDerivAt_const (𝕜 := ℝ) (X j) (Y θ₀ k)).prodMk (hasStrictFDerivAt_id (Y θ₀ k)))
    exact (by simpa [Function.comp_def] using h1 :
      HasStrictFDerivAt (c (X j)) _ (Y θ₀ k)).congr_fderiv (by ext v; simp)
  have hC_xy := hasStrictFDerivAt_groundCostMatrix_sample hY_strict hc_xy
  have hC_xx : HasStrictFDerivAt (fun _ : E ↦ groundCostMatrix c X X)
      (0 : E →L[ℝ] Matrix (Fin m) (Fin m) ℝ) θ₀ :=
    hasStrictFDerivAt_const (𝕜 := ℝ) (groundCostMatrix c X X) θ₀
  let cyy_entry : Fin m → Fin m → E →L[ℝ] ℝ := fun j k ↦
    (fderiv ℝ (Function.uncurry c) (Y θ₀ j, Y θ₀ k)).comp
      ((fderiv ℝ (fun θ ↦ Y θ j) θ₀).prod (fderiv ℝ (fun θ ↦ Y θ k) θ₀))
  have hC_yy : HasStrictFDerivAt (fun θ ↦ groundCostMatrix c (Y θ) (Y θ))
      (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun k ↦ cyy_entry j k) θ₀ := by
    rw [show (fun θ ↦ groundCostMatrix c (Y θ) (Y θ)) = fun θ j k ↦ c (Y θ j) (Y θ k) by
      ext θ j k; exact groundCostMatrix_apply c (Y θ) (Y θ) j k]
    exact hasStrictFDerivAt_pi.mpr fun j ↦ hasStrictFDerivAt_pi.mpr fun k ↦ by
      simpa [Function.comp_def, cyy_entry] using
        ((hc_diff.contDiffAt (x := (Y θ₀ j, Y θ₀ k))).hasStrictFDerivAt_fderiv one_ne_zero).comp
          θ₀ ((hY_strict j).prodMk (hY_strict k))
  have hreg := isClarkeRegularAt_neg_unbalancedSinkhornDiv_comp hφ hτ hε hcoerc
    (uniformWeight_nonneg m) (uniformWeight_nonneg m)
    hC_xy (fun j k ↦ by rw [groundCostMatrix_apply]; exact hc0 (X j) (Y θ₀ k))
    hC_xx (fun i i' ↦ by rw [groundCostMatrix_apply]; exact hc0 (X i) (X i'))
    hC_yy (fun j j' ↦ by rw [groundCostMatrix_apply]; exact hc0 (Y θ₀ j) (Y θ₀ j'))
    (fun _ ↦ Filter.Eventually.of_forall fun θ ↦
      ⟨fun i i' ↦ by rw [groundCostMatrix_apply]; exact hc0 (X i) (X i'),
       fun i ↦ by rw [groundCostMatrix_apply]; exact hcdiag (X i),
       fun j j' ↦ by rw [groundCostMatrix_apply]; exact hc0 (Y θ j) (Y θ j'),
       fun j ↦ by rw [groundCostMatrix_apply]; exact hcdiag (Y θ j)⟩)
  simpa only [minibatchSinkhornKernel_apply] using hreg

end SampleChainRule

/-! ### 4. Sign Convention Verification on `Fin 1` (`README.md#formalization-notes` Anchor) -/

section SignCounterexample

/-- Concrete verification of the Danskin sign convention for compiled Equation (44)
(`appendix.tex:479-482`; legacy identifier `eq19`) on $\iota = \kappa = \mathrm{Fin}\,1$,
$E = \mathbb{R}$, $\phi = \mathrm{klFun}$, $\tau = 1$, $\varepsilon = 1$,
$\aa = \bb = \mathrm{uniformWeight}\;1$, $X \equiv 0$, $Y_\theta \equiv \theta$, and squared
Euclidean cost $c(x, y) = (x - y)^2$ at $\theta_0 = 1$. -/
theorem customLemma7_eq19_sign_counterexample :
    let c : ℝ → ℝ → ℝ := fun x y ↦ (x - y) ^ 2
    let X : Fin 1 → ℝ := fun _ ↦ 0
    let Y : ℝ → Fin 1 → ℝ := fun θ _ ↦ θ
    let C' : ℝ →L[ℝ] Matrix (Fin 1) (Fin 1) ℝ :=
      sampleCostDerivCLM (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
        (fun _ _ ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 : ℝ))
    let S_opt : Set (Matrix (Fin 1) (Fin 1) ℝ) :=
      uotOptimalPlanSet klFun 1 1 (uniformWeight 1) (uniformWeight 1)
        (groundCostMatrix c X (Y 1))
    ContDiff ℝ 1 (Function.uncurry c) ∧
      ContDiff ℝ 1 Y ∧
      (∀ x y, 0 ≤ c x y) ∧
      HasStrictFDerivAt (fun θ ↦ groundCostMatrix c X (Y θ)) C' 1 ∧
      clarkeSubdiff
        (fun θ ↦ -uotValue klFun 1 1 (uniformWeight 1) (uniformWeight 1)
          (groundCostMatrix c X (Y θ))) 1 =
        (fun P ↦ -planCostPullbackCLM P C') '' S_opt ∧
      clarkeSubdiff
        (fun θ ↦ uotValue klFun 1 1 (uniformWeight 1) (uniformWeight 1)
          (groundCostMatrix c X (Y θ))) 1 =
        (fun P ↦ planCostPullbackCLM P C') '' S_opt ∧
      clarkeSubdiff
        (fun θ ↦ uotValue klFun 1 1 (uniformWeight 1) (uniformWeight 1)
          (groundCostMatrix c X (Y θ))) 1 ≠
        closure (convexHull ℝ ((fun P ↦ -planCostPullbackCLM P C') '' S_opt)) := by
  intro c X Y C' S_opt
  have hc_diff : ContDiff ℝ 1 (Function.uncurry c) := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2); fun_prop
  have hY_diff : ContDiff ℝ 1 Y := by
    change ContDiff ℝ 1 (fun (θ : ℝ) (_ : Fin 1) ↦ θ); fun_prop
  have hc0 : ∀ x y, 0 ≤ c x y := fun x y ↦ sq_nonneg (x - y)
  have hY_fderiv : ∀ k : Fin 1,
      HasStrictFDerivAt (fun θ : ℝ ↦ Y θ k) (ContinuousLinearMap.id ℝ ℝ) 1 :=
    fun _ ↦ hasStrictFDerivAt_id (1 : ℝ)
  have hc_fderiv : ∀ j k : Fin 1,
      HasStrictFDerivAt (c (X j))
        (ContinuousLinearMap.toSpanSingleton ℝ (2 : ℝ)) (Y 1 k) := by
    intro _ _
    have hd : HasStrictDerivAt (fun y : ℝ ↦ (0 - y) ^ 2) 2 1 := by
      have hpow := ((hasStrictDerivAt_const (1 : ℝ) (0 : ℝ)).sub
        (hasStrictDerivAt_id (1 : ℝ))).pow 2
      exact hpow.congr_deriv (by dsimp; ring)
    exact hd.hasStrictFDerivAt
  have hC_deriv : HasStrictFDerivAt (fun θ ↦ groundCostMatrix c X (Y θ)) C' 1 :=
    hasStrictFDerivAt_groundCostMatrix_sample hY_fderiv hc_fderiv
  have hC0_mat : ∀ i j : Fin 1, 0 ≤ groundCostMatrix c X (Y 1) i j :=
    fun i j ↦ by rw [groundCostMatrix_apply]; exact hc0 (X i) (Y 1 j)
  have hcoerc : (0 < (1 : ℝ) ∧ 0 < recessionConstant klFun) ∨ 0 < (1 : ℝ) := Or.inr zero_lt_one
  have hu1 : ∀ i : Fin 1, 0 ≤ uniformWeight 1 i := uniformWeight_nonneg 1
  have hsub := clarkeSubdiff_neg_uotValue_groundCostMatrix_eq
    isEntropyGenerator_klFun zero_le_one zero_le_one hcoerc hY_fderiv hc_fderiv
    (fun j k ↦ hc0 (X j) (Y 1 k))
  have hcl_neg := closure_convexHull_image_neg_planCostPullbackCLM_eq
    isEntropyGenerator_klFun zero_le_one zero_le_one hcoerc hu1 hu1 hC0_mat C'
  have hcl_pos := closure_convexHull_image_planCostPullbackCLM_eq
    isEntropyGenerator_klFun zero_le_one zero_le_one hcoerc hu1 hu1 hC0_mat C'
  have hsub_neg : clarkeSubdiff
      (fun θ ↦ -uotValue klFun 1 1 (uniformWeight 1) (uniformWeight 1)
        (groundCostMatrix c X (Y θ))) 1 =
      (fun P ↦ -planCostPullbackCLM P C') '' S_opt := by
    change _ = (fun P ↦ -planCostPullbackCLM P C') '' S_opt; rw [hsub.1]; exact hcl_neg
  have hsub_pos : clarkeSubdiff
      (fun θ ↦ uotValue klFun 1 1 (uniformWeight 1) (uniformWeight 1)
        (groundCostMatrix c X (Y θ))) 1 =
      (fun P ↦ planCostPullbackCLM P C') '' S_opt := by
    change _ = (fun P ↦ planCostPullbackCLM P C') '' S_opt; rw [hsub.2]; exact hcl_pos
  refine ⟨hc_diff, hY_diff, hc0, hC_deriv, hsub_neg, hsub_pos, ?_⟩
  obtain ⟨P_star, hP_star, _⟩ := existsUnique_mem_uotOptimalPlanSet_of_eps_pos
    isEntropyGenerator_klFun zero_le_one zero_lt_one hu1 hu1 (groundCostMatrix c X (Y 1))
  have hS_singleton : S_opt = {P_star} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hP_star, fun P hP ↦
      subsingleton_uotOptimalPlanSet_of_eps_pos isEntropyGenerator_klFun
        zero_le_one zero_lt_one hu1 hu1 (groundCostMatrix c X (Y 1)) hP hP_star⟩
  have henergy_const (p : ℝ) :
      uotEnergy klFun 1 1 (uniformWeight 1) (uniformWeight 1)
        (groundCostMatrix c X (Y 1)) (Matrix.of fun _ _ : Fin 1 ↦ p) = p + 3 * klFun p := by
    have hu_pos : ∀ i : Fin 1, 0 < uniformWeight 1 i := uniformWeight_pos Nat.one_pos
    rw [uotEnergy_def, discreteCsiszarDiv_of_pos klFun _ hu_pos,
      discreteCsiszarDiv_of_pos klFun _ hu_pos, transportPairing_def, planKLDiv_def]
    simp [planLeftMarginal_apply, planRightMarginal_apply, uniformWeight_apply,
      groundCostMatrix_apply, c, X, Y]
    ring
  have hP_pos : 0 < P_star 0 0 := by
    have hP_nn : 0 ≤ P_star 0 0 :=
      (mem_uotAdmissiblePlanSet_iff.mp (mem_uotOptimalPlanSet_iff.mp hP_star).1).1 0 0
    rcases eq_or_lt_of_le hP_nn with h0 | hpos
    · exfalso
      have hP_eq0 : P_star = Matrix.of (fun _ _ : Fin 1 ↦ (0 : ℝ)) := by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, ← h0]; rfl
      let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
      have hQ_adm : Q ∈ uotAdmissiblePlanSet klFun 1 1 (uniformWeight 1) (uniformWeight 1) := by
        rw [uotAdmissiblePlanSet_of_pos klFun 1 1
          (uniformWeight_pos Nat.one_pos) (uniformWeight_pos Nat.one_pos)]
        exact nonnegPlan_iff.mpr fun _ _ ↦ by norm_num [Q]
      have hmin : uotEnergy klFun 1 1 (uniformWeight 1) (uniformWeight 1)
          (groundCostMatrix c X (Y 1)) P_star ≤
          uotEnergy klFun 1 1 (uniformWeight 1) (uniformWeight 1)
            (groundCostMatrix c X (Y 1)) Q :=
        (mem_uotOptimalPlanSet_iff.mp hP_star).2 hQ_adm
      rw [hP_eq0, henergy_const 0, klFun_zero] at hmin
      have hQ_en : uotEnergy klFun 1 1 (uniformWeight 1) (uniformWeight 1)
          (groundCostMatrix c X (Y 1)) Q = 2 - (3 / 2 : ℝ) * Real.log 2 := by
        dsimp only [Q]; rw [henergy_const (1 / 2), klFun_apply, one_div, Real.log_inv]; ring
      rw [hQ_en] at hmin
      linarith [Real.log_pos one_lt_two]
    · exact hpos
  have hrhs_eq : closure (convexHull ℝ ((fun P ↦ -planCostPullbackCLM P C') '' S_opt)) =
      {-planCostPullbackCLM P_star C'} := by
    change closure (convexHull ℝ ((fun P ↦ -planCostPullbackCLM P C') ''
      uotOptimalPlanSet klFun 1 1 (uniformWeight 1) (uniformWeight 1)
        (groundCostMatrix c X (Y 1)))) = _
    rw [hcl_neg]
    change (fun P ↦ -planCostPullbackCLM P C') '' S_opt = _
    rw [hS_singleton, Set.image_singleton]
  have hlhs_eq : clarkeSubdiff
      (fun θ ↦ uotValue klFun 1 1 (uniformWeight 1) (uniformWeight 1)
        (groundCostMatrix c X (Y θ))) 1 = {planCostPullbackCLM P_star C'} := by
    rw [hsub_pos, hS_singleton, Set.image_singleton]
  rw [hlhs_eq, hrhs_eq]
  intro heq
  have hval := ContinuousLinearMap.ext_iff.mp (Set.singleton_eq_singleton_iff.mp heq) 1
  simp only [neg_apply, planCostPullbackCLM_apply, transportPairing_def, Fin.sum_univ_one] at hval
  have hC'1 : C' 1 0 0 = 2 := by simp [C', sampleCostDerivCLM_apply]
  rw [hC'1] at hval
  linarith

end SignCounterexample

end Papers.arxiv_2103_03606
