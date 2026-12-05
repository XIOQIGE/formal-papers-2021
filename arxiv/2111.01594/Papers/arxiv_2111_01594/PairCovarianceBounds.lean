module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier, Nicolas Gast, "Mean
   Field and Refined Mean Field Approximations for Heterogeneous Systems: It Works!",
   arXiv:2111.01594 (v1), https://arxiv.org/abs/2111.01594. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01594.CovarianceExpansion
public import Papers.arxiv_2111_01594.CovarianceKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Refinement Covariance Kernel Derivative and Expectation Bounds

First- and second-order spatial partial-derivative bounds on `M.refinementWKernel`, together
with the pointwise and time-integrated comparison bounds between
`M.ctmcExpect cfg₀ τ (fun cfg ↦ M.refinementWKernel (binaryState cfg) (t - τ) p₁ p₂)` and
`M.refinementWKernel (M.meanFieldFlow (binaryState cfg₀) τ) (t - τ) p₁ p₂` (Term 1 of the
Appendix C.2 covariance expansion, `draft.tex:1185–1202`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_01594.HeterogeneousPopulation.abs_coordPartial_refinementWKernel_le`:
  first spatial partial derivative bound on `M.refinementWKernel`.
* `Papers.arxiv_2111_01594.HeterogeneousPopulation.sum_abs_coordPartial2_refinementWKernel_le`:
  weighted double-sum second spatial partial derivative bound on `M.refinementWKernel`.
* `Papers.arxiv_2111_01594.HeterogeneousPopulation.abs_ctmcExpect_refinementWKernel_sub_le`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.abs_integral_refinementWKernel_sub_le`:
  pointwise and integrated `O(interactionWeight k₁ k₂ / n)` comparison bounds for Term 1 of the
  pairwise covariance expansion.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_01594

section Helpers

private def ce_w2_pt {n : ℕ} (cardS dMax : ℕ) (rBar u : ℝ) (k₁ k₂ u₁ r₁ a b : Fin n) : ℝ :=
  let Q₀ := covConstNat cardS dMax rBar 0
  let Q₁ := covConstNat cardS dMax rBar 1
  let Q₂ := covConstNat cardS dMax rBar 2
  let K₁ := phiDerivConst1 cardS dMax rBar u
  let K₂ := phiDerivConst2 cardS dMax rBar u
  let K₃ := phiDerivConst3 cardS dMax rBar u
  (if u₁ = r₁ then (0 : ℝ) else Q₂ * quadInteractionWeight a b u₁ r₁) *
      (K₁ * interactionWeight k₁ a) * (K₁ * interactionWeight k₂ b) +
    Q₁ * tripleInteractionWeight a b u₁ *
      ((K₂ / (n : ℝ)) * (interactionWeight k₁ r₁ + interactionWeight k₁ a)) *
      (K₁ * interactionWeight k₂ b) +
    Q₁ * tripleInteractionWeight a b u₁ * (K₁ * interactionWeight k₁ a) *
      ((K₂ / (n : ℝ)) * (interactionWeight k₂ r₁ + interactionWeight k₂ b)) +
    Q₁ * tripleInteractionWeight a b r₁ *
      ((K₂ / (n : ℝ)) * (interactionWeight k₁ u₁ + interactionWeight k₁ a)) *
      (K₁ * interactionWeight k₂ b) +
    Q₀ * interactionWeight a b *
      ((K₃ / (n : ℝ) ^ 2) *
        (interactionWeight k₁ r₁ + interactionWeight k₁ u₁ + interactionWeight k₁ a)) *
      (K₁ * interactionWeight k₂ b) +
    Q₀ * interactionWeight a b *
      ((K₂ / (n : ℝ)) * (interactionWeight k₁ u₁ + interactionWeight k₁ a)) *
      ((K₂ / (n : ℝ)) * (interactionWeight k₂ r₁ + interactionWeight k₂ b)) +
    Q₁ * tripleInteractionWeight a b r₁ * (K₁ * interactionWeight k₁ a) *
      ((K₂ / (n : ℝ)) * (interactionWeight k₂ u₁ + interactionWeight k₂ b)) +
    Q₀ * interactionWeight a b *
      ((K₂ / (n : ℝ)) * (interactionWeight k₁ r₁ + interactionWeight k₁ a)) *
      ((K₂ / (n : ℝ)) * (interactionWeight k₂ u₁ + interactionWeight k₂ b)) +
    Q₀ * interactionWeight a b * (K₁ * interactionWeight k₁ a) *
      ((K₃ / (n : ℝ) ^ 2) *
        (interactionWeight k₂ r₁ + interactionWeight k₂ u₁ + interactionWeight k₂ b))

private theorem ce_w2_pt_nonneg {n : ℕ} (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar)
    (u : ℝ) (k₁ k₂ u₁ r₁ a b : Fin n) :
    0 ≤ ce_w2_pt cardS dMax rBar u k₁ k₂ u₁ r₁ a b := by
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 0
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 1
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 2
  have := phiDerivConst1_nonneg cardS dMax hrBar u
  have := phiDerivConst2_nonneg cardS dMax hrBar u
  have := phiDerivConst3_nonneg cardS dMax hrBar u
  have := interactionWeight_nonneg k₁ a; have := interactionWeight_nonneg k₁ u₁
  have := interactionWeight_nonneg k₁ r₁; have := interactionWeight_nonneg k₂ b
  have := interactionWeight_nonneg k₂ u₁; have := interactionWeight_nonneg k₂ r₁
  have := interactionWeight_nonneg a b; have := tripleInteractionWeight_nonneg a b u₁
  have := tripleInteractionWeight_nonneg a b r₁
  have := quadInteractionWeight_nonneg a b u₁ r₁
  dsimp only [ce_w2_pt]; split_ifs <;> positivity

private theorem ce_sum_w2_pt_le {n : ℕ} (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar)
    (u : ℝ) (k₁ k₂ : Fin n) :
    ∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        interactionWeight u₁ r₁ * ce_w2_pt cardS dMax rBar u k₁ k₂ u₁ r₁ a b ≤
      (135 * covConstNat cardS dMax rBar 2 * phiDerivConst1 cardS dMax rBar u ^ 2 +
       1260 * covConstNat cardS dMax rBar 1 *
         phiDerivConst1 cardS dMax rBar u * phiDerivConst2 cardS dMax rBar u +
       100 * covConstNat cardS dMax rBar 0 *
         phiDerivConst1 cardS dMax rBar u * phiDerivConst3 cardS dMax rBar u +
       136 * covConstNat cardS dMax rBar 0 * phiDerivConst2 cardS dMax rBar u ^ 2) *
        (interactionWeight k₁ k₂ / (n : ℝ)) := by
  let Q₀ := covConstNat cardS dMax rBar 0
  let Q₁ := covConstNat cardS dMax rBar 1
  let Q₂ := covConstNat cardS dMax rBar 2
  let K₁ := phiDerivConst1 cardS dMax rBar u
  let K₂ := phiDerivConst2 cardS dMax rBar u
  let K₃ := phiDerivConst3 cardS dMax rBar u
  have hQ₀ := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 0
  have hQ₁ := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 1
  have hQ₂ := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 2
  have hK₁ := phiDerivConst1_nonneg cardS dMax hrBar u
  have hK₂ := phiDerivConst2_nonneg cardS dMax hrBar u
  have hK₃ := phiDerivConst3_nonneg cardS dMax hrBar u
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos k₁)
  have h1 : (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight u₁ r₁ *
        ((if u₁ = r₁ then (0 : ℝ) else Q₂ * quadInteractionWeight a b u₁ r₁) *
          (K₁ * interactionWeight k₁ a) * (K₁ * interactionWeight k₂ b))) ≤
      135 * Q₂ * K₁ ^ 2 * (interactionWeight k₁ k₂ / (n : ℝ)) := by
    have hswap : ∀ f : Fin n → Fin n → Fin n → Fin n → ℝ,
        (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n, f u₁ r₁ a b) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ u₁ : Fin n, ∑ r₁ : Fin n, f u₁ r₁ a b := fun f ↦ by
      have s1 : (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n, f u₁ r₁ a b) =
          ∑ u₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ r₁ : Fin n, f u₁ r₁ a b := by
        refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        exact Finset.sum_comm
      rw [s1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact Finset.sum_comm
    have heq : (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        interactionWeight u₁ r₁ *
          ((if u₁ = r₁ then (0 : ℝ) else Q₂ * quadInteractionWeight a b u₁ r₁) *
            (K₁ * interactionWeight k₁ a) * (K₁ * interactionWeight k₂ b))) =
        Q₂ * K₁ ^ 2 * ∑ a : Fin n, ∑ b : Fin n,
          interactionWeight k₁ a * interactionWeight k₂ b * ∑ u₁ : Fin n, ∑ r₁ : Fin n,
            if u₁ = r₁ then (0 : ℝ) else
              interactionWeight u₁ r₁ * quadInteractionWeight a b u₁ r₁ := by
      rw [hswap]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    have hq : ∑ a : Fin n, ∑ b : Fin n, interactionWeight k₁ a * interactionWeight k₂ b *
        ∑ u₁ : Fin n, ∑ r₁ : Fin n,
          (if u₁ = r₁ then (0 : ℝ) else
            interactionWeight u₁ r₁ * quadInteractionWeight a b u₁ r₁) ≤
        (15 / (n : ℝ)) * ∑ a : Fin n, ∑ b : Fin n,
          interactionWeight a b * interactionWeight k₁ a * interactionWeight k₂ b := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ ↦ ?_
      have hnn := mul_nonneg (interactionWeight_nonneg k₁ a) (interactionWeight_nonneg k₂ b)
      refine (mul_le_mul_of_nonneg_left (ce_sum_quadInteractionWeight_le a b) hnn).trans_eq ?_
      ring
    rw [heq]
    refine (mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left
      (ce_sum_interactionWeight_conv3_le k₁ k₂) (by positivity : (0 : ℝ) ≤ 15 / (n : ℝ))))
      (by positivity : 0 ≤ Q₂ * K₁ ^ 2)).trans_eq ?_
    ring
  have h24 : (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      (interactionWeight u₁ r₁ * (Q₁ * tripleInteractionWeight a b u₁ *
          ((K₂ / (n : ℝ)) * (interactionWeight k₁ r₁ + interactionWeight k₁ a)) *
          (K₁ * interactionWeight k₂ b)) +
       interactionWeight u₁ r₁ * (Q₁ * tripleInteractionWeight a b r₁ *
          ((K₂ / (n : ℝ)) * (interactionWeight k₁ u₁ + interactionWeight k₁ a)) *
          (K₁ * interactionWeight k₂ b)))) ≤
      630 * Q₁ * K₁ * K₂ * (interactionWeight k₁ k₂ / (n : ℝ)) := by
    simp_rw [Finset.sum_add_distrib]
    rw [ce_sum4_swap12 (fun u₁ r₁ a b ↦ Q₁ * tripleInteractionWeight a b u₁ *
      ((K₂ / (n : ℝ)) * (interactionWeight k₁ r₁ + interactionWeight k₁ a)) *
      (K₁ * interactionWeight k₂ b)), ← two_mul]
    have hfac : (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        interactionWeight u₁ r₁ * (Q₁ * tripleInteractionWeight a b u₁ *
          ((K₂ / (n : ℝ)) * (interactionWeight k₁ r₁ + interactionWeight k₁ a)) *
          (K₁ * interactionWeight k₂ b))) =
        (Q₁ * K₁ * (K₂ / (n : ℝ))) * ∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          interactionWeight u₁ r₁ * tripleInteractionWeight a b u₁ *
            (interactionWeight k₁ r₁ + interactionWeight k₁ a) * interactionWeight k₂ b := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (ce_sum_quad_triple_conv_le k₁ k₂) (by positivity : 0 ≤ Q₁ * K₁ * (K₂ / (n : ℝ))))
      (by norm_num)).trans_eq ?_
    ring
  have h37 : (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      (interactionWeight u₁ r₁ * (Q₁ * tripleInteractionWeight a b u₁ *
          (K₁ * interactionWeight k₁ a) *
          ((K₂ / (n : ℝ)) * (interactionWeight k₂ r₁ + interactionWeight k₂ b))) +
       interactionWeight u₁ r₁ * (Q₁ * tripleInteractionWeight a b r₁ *
          (K₁ * interactionWeight k₁ a) *
          ((K₂ / (n : ℝ)) * (interactionWeight k₂ u₁ + interactionWeight k₂ b))))) ≤
      630 * Q₁ * K₁ * K₂ * (interactionWeight k₁ k₂ / (n : ℝ)) := by
    simp_rw [Finset.sum_add_distrib]
    rw [ce_sum4_swap12 (fun u₁ r₁ a b ↦ Q₁ * tripleInteractionWeight a b u₁ *
      (K₁ * interactionWeight k₁ a) *
      ((K₂ / (n : ℝ)) * (interactionWeight k₂ r₁ + interactionWeight k₂ b))), ← two_mul]
    have hfac : (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        interactionWeight u₁ r₁ * (Q₁ * tripleInteractionWeight a b u₁ *
          (K₁ * interactionWeight k₁ a) *
          ((K₂ / (n : ℝ)) * (interactionWeight k₂ r₁ + interactionWeight k₂ b)))) =
        (Q₁ * K₁ * (K₂ / (n : ℝ))) * ∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          interactionWeight u₁ r₁ * tripleInteractionWeight a b u₁ *
            (interactionWeight k₂ r₁ + interactionWeight k₂ a) * interactionWeight k₁ b := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        rw [tripleInteractionWeight_swap12 b a u₁]; ring
    rw [hfac]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (ce_sum_quad_triple_conv_le k₂ k₁) (by positivity : 0 ≤ Q₁ * K₁ * (K₂ / (n : ℝ))))
      (by norm_num)).trans_eq ?_
    rw [interactionWeight_comm k₂ k₁]; ring
  have h5 : (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight u₁ r₁ * (Q₀ * interactionWeight a b *
        ((K₃ / (n : ℝ) ^ 2) *
          (interactionWeight k₁ r₁ + interactionWeight k₁ u₁ + interactionWeight k₁ a)) *
        (K₁ * interactionWeight k₂ b))) ≤
      50 * Q₀ * K₁ * K₃ * (interactionWeight k₁ k₂ / (n : ℝ)) := by
    have hfac : (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        interactionWeight u₁ r₁ * (Q₀ * interactionWeight a b *
          ((K₃ / (n : ℝ) ^ 2) *
            (interactionWeight k₁ r₁ + interactionWeight k₁ u₁ + interactionWeight k₁ a)) *
          (K₁ * interactionWeight k₂ b))) =
        (Q₀ * K₁ * (K₃ / (n : ℝ) ^ 2)) * ∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          interactionWeight u₁ r₁ * interactionWeight a b *
            (interactionWeight k₁ r₁ + interactionWeight k₁ u₁ + interactionWeight k₁ a) *
            interactionWeight k₂ b := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac]
    refine (mul_le_mul_of_nonneg_left (ce_sum_quad_weight_ord3_le k₁ k₂)
      (by positivity : 0 ≤ Q₀ * K₁ * (K₃ / (n : ℝ) ^ 2))).trans_eq ?_
    field_simp [hn_pos.ne']
  have h9 : (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight u₁ r₁ * (Q₀ * interactionWeight a b *
        (K₁ * interactionWeight k₁ a) *
        ((K₃ / (n : ℝ) ^ 2) *
          (interactionWeight k₂ r₁ + interactionWeight k₂ u₁ + interactionWeight k₂ b)))) ≤
      50 * Q₀ * K₁ * K₃ * (interactionWeight k₁ k₂ / (n : ℝ)) := by
    have hfac : (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        interactionWeight u₁ r₁ * (Q₀ * interactionWeight a b *
          (K₁ * interactionWeight k₁ a) *
          ((K₃ / (n : ℝ) ^ 2) *
            (interactionWeight k₂ r₁ + interactionWeight k₂ u₁ + interactionWeight k₂ b)))) =
        (Q₀ * K₁ * (K₃ / (n : ℝ) ^ 2)) * ∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          interactionWeight u₁ r₁ * interactionWeight a b *
            (interactionWeight k₂ r₁ + interactionWeight k₂ u₁ + interactionWeight k₂ a) *
            interactionWeight k₁ b := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        rw [interactionWeight_comm b a]; ring
    rw [hfac]
    refine (mul_le_mul_of_nonneg_left (ce_sum_quad_weight_ord3_le k₂ k₁)
      (by positivity : 0 ≤ Q₀ * K₁ * (K₃ / (n : ℝ) ^ 2))).trans_eq ?_
    rw [interactionWeight_comm k₂ k₁]; field_simp [hn_pos.ne']
  have h68 : (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      (interactionWeight u₁ r₁ * (Q₀ * interactionWeight a b *
          ((K₂ / (n : ℝ)) * (interactionWeight k₁ u₁ + interactionWeight k₁ a)) *
          ((K₂ / (n : ℝ)) * (interactionWeight k₂ r₁ + interactionWeight k₂ b))) +
       interactionWeight u₁ r₁ * (Q₀ * interactionWeight a b *
          ((K₂ / (n : ℝ)) * (interactionWeight k₁ r₁ + interactionWeight k₁ a)) *
          ((K₂ / (n : ℝ)) * (interactionWeight k₂ u₁ + interactionWeight k₂ b))))) ≤
      136 * Q₀ * K₂ ^ 2 * (interactionWeight k₁ k₂ / (n : ℝ)) := by
    simp_rw [Finset.sum_add_distrib]
    rw [ce_sum4_swap12 (fun u₁ r₁ a b ↦ Q₀ * interactionWeight a b *
      ((K₂ / (n : ℝ)) * (interactionWeight k₁ u₁ + interactionWeight k₁ a)) *
      ((K₂ / (n : ℝ)) * (interactionWeight k₂ r₁ + interactionWeight k₂ b))), ← two_mul]
    have hfac : (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        interactionWeight u₁ r₁ * (Q₀ * interactionWeight a b *
          ((K₂ / (n : ℝ)) * (interactionWeight k₁ u₁ + interactionWeight k₁ a)) *
          ((K₂ / (n : ℝ)) * (interactionWeight k₂ r₁ + interactionWeight k₂ b)))) =
        (Q₀ * (K₂ / (n : ℝ)) ^ 2) * ∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          interactionWeight u₁ r₁ * interactionWeight a b *
            (interactionWeight k₁ u₁ + interactionWeight k₁ a) *
            (interactionWeight k₂ r₁ + interactionWeight k₂ b) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (ce_sum_quad_weight_prod_le k₁ k₂) (by positivity : 0 ≤ Q₀ * (K₂ / (n : ℝ)) ^ 2))
      (by norm_num)).trans_eq ?_
    field_simp [hn_pos.ne']; ring
  have hsum_split : (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight u₁ r₁ * ce_w2_pt cardS dMax rBar u k₁ k₂ u₁ r₁ a b) =
      (∑ u₁, ∑ r₁, ∑ a, ∑ b, interactionWeight u₁ r₁ *
        ((if u₁ = r₁ then (0 : ℝ) else Q₂ * quadInteractionWeight a b u₁ r₁) *
          (K₁ * interactionWeight k₁ a) * (K₁ * interactionWeight k₂ b))) +
      (∑ u₁, ∑ r₁, ∑ a, ∑ b,
        (interactionWeight u₁ r₁ * (Q₁ * tripleInteractionWeight a b u₁ *
            ((K₂ / (n : ℝ)) * (interactionWeight k₁ r₁ + interactionWeight k₁ a)) *
            (K₁ * interactionWeight k₂ b)) +
         interactionWeight u₁ r₁ * (Q₁ * tripleInteractionWeight a b r₁ *
            ((K₂ / (n : ℝ)) * (interactionWeight k₁ u₁ + interactionWeight k₁ a)) *
            (K₁ * interactionWeight k₂ b)))) +
      (∑ u₁, ∑ r₁, ∑ a, ∑ b,
        (interactionWeight u₁ r₁ * (Q₁ * tripleInteractionWeight a b u₁ *
            (K₁ * interactionWeight k₁ a) *
            ((K₂ / (n : ℝ)) * (interactionWeight k₂ r₁ + interactionWeight k₂ b))) +
         interactionWeight u₁ r₁ * (Q₁ * tripleInteractionWeight a b r₁ *
            (K₁ * interactionWeight k₁ a) *
            ((K₂ / (n : ℝ)) * (interactionWeight k₂ u₁ + interactionWeight k₂ b))))) +
      (∑ u₁, ∑ r₁, ∑ a, ∑ b, interactionWeight u₁ r₁ * (Q₀ * interactionWeight a b *
        ((K₃ / (n : ℝ) ^ 2) *
          (interactionWeight k₁ r₁ + interactionWeight k₁ u₁ + interactionWeight k₁ a)) *
        (K₁ * interactionWeight k₂ b))) +
      (∑ u₁, ∑ r₁, ∑ a, ∑ b, interactionWeight u₁ r₁ * (Q₀ * interactionWeight a b *
        (K₁ * interactionWeight k₁ a) *
        ((K₃ / (n : ℝ) ^ 2) *
          (interactionWeight k₂ r₁ + interactionWeight k₂ u₁ + interactionWeight k₂ b)))) +
      (∑ u₁, ∑ r₁, ∑ a, ∑ b,
        (interactionWeight u₁ r₁ * (Q₀ * interactionWeight a b *
            ((K₂ / (n : ℝ)) * (interactionWeight k₁ u₁ + interactionWeight k₁ a)) *
            ((K₂ / (n : ℝ)) * (interactionWeight k₂ r₁ + interactionWeight k₂ b))) +
         interactionWeight u₁ r₁ * (Q₀ * interactionWeight a b *
            ((K₂ / (n : ℝ)) * (interactionWeight k₁ r₁ + interactionWeight k₁ a)) *
            ((K₂ / (n : ℝ)) * (interactionWeight k₂ u₁ + interactionWeight k₂ b))))) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        dsimp only [ce_w2_pt, Q₀, Q₁, Q₂, K₁, K₂, K₃]; ring
  rw [hsum_split]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h24) h37) h5) h9)
    h68).trans_eq ?_
  dsimp only [Q₀, Q₁, Q₂, K₁, K₂, K₃]; ring

end Helpers

namespace HeterogeneousPopulation

section RefinementWKernelBounds

variable {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

/-- First spatial partial-derivative bound on `M.refinementWKernel` on `simplexHull n S`. -/
theorem abs_coordPartial_refinementWKernel_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) {z : Fin n × S → ℝ} (hz : z ∈ simplexHull n S)
    {u : ℝ} (hu : 0 ≤ u) (p₁ p₂ w : Fin n × S) :
    |coordPartial w (fun y ↦ M.refinementWKernel y u p₁ p₂) z| ≤
      (Fintype.card S : ℝ) ^ 2 *
        ((27 * covDerivConst S dMax rBar 1 * phiDerivConst1 (Fintype.card S) dMax rBar u ^ 2 *
            (interactionWeight p₁.1 w.1 + interactionWeight p₂.1 w.1) +
          18 * covDerivConst S dMax rBar 0 * phiDerivConst1 (Fintype.card S) dMax rBar u *
            phiDerivConst2 (Fintype.card S) dMax rBar u / (n : ℝ)) *
          interactionWeight p₁.1 p₂.1 +
        (4 * covDerivConst S dMax rBar 0 * phiDerivConst1 (Fintype.card S) dMax rBar u *
          phiDerivConst2 (Fintype.card S) dMax rBar u / (n : ℝ)) *
          (interactionWeight p₁.1 w.1 + interactionWeight p₂.1 w.1)) := by
  have hrBar := hM.rBar_nonneg
  let Q₀ := covDerivConst S dMax rBar 0
  let Q₁ := covDerivConst S dMax rBar 1
  let K₁ := phiDerivConst1 (Fintype.card S) dMax rBar u
  let K₂ := phiDerivConst2 (Fintype.card S) dMax rBar u
  have hQ₀ := covDerivConst_nonneg S dMax hrBar 0
  have hQ₁ := covDerivConst_nonneg S dMax hrBar 1
  have hK₁ := phiDerivConst1_nonneg (Fintype.card S) dMax hrBar u
  have hK₂ := phiDerivConst2_nonneg (Fintype.card S) dMax hrBar u
  let Q (i j : Fin n × S) : (Fin n × S → ℝ) → ℝ := fun y ↦ M.covTensor y i j
  let F₁ (i : Fin n × S) : (Fin n × S → ℝ) → ℝ :=
    coordPartial i (fun y ↦ M.meanFieldFlow y u p₁)
  let F₂ (j : Fin n × S) : (Fin n × S → ℝ) → ℝ :=
    coordPartial j (fun y ↦ M.meanFieldFlow y u p₂)
  have hQ_sm (i j) : ContDiff ℝ ∞ (Q i j) := M.contDiff_covTensor i j
  have hF₁_sm (i) : ContDiff ℝ ∞ (F₁ i) :=
    ContDiff.coordPartial (M.contDiff_meanFieldFlow_apply u p₁)
  have hF₂_sm (j) : ContDiff ℝ ∞ (F₂ j) :=
    ContDiff.coordPartial (M.contDiff_meanFieldFlow_apply u p₂)
  have hdiff_prod (i j) : DifferentiableAt ℝ (fun y ↦ Q i j y * F₁ i y * F₂ j y) z :=
    (((hQ_sm i j).mul (hF₁_sm i)).mul (hF₂_sm j)).differentiable (by simp) z
  have hcomp : coordPartial w (fun y ↦ M.refinementWKernel y u p₁ p₂) z =
      ∑ i : Fin n × S, ∑ j : Fin n × S,
        (coordPartial w (Q i j) z * F₁ i z * F₂ j z +
         Q i j z * coordPartial w (F₁ i) z * F₂ j z +
         Q i j z * F₁ i z * coordPartial w (F₂ j) z) := by
    rw [show (fun y ↦ M.refinementWKernel y u p₁ p₂) =
        fun y ↦ ∑ i, ∑ j, Q i j y * F₁ i y * F₂ j y from
      funext fun y ↦ M.refinementWKernel_def y u p₁ p₂,
      coordPartial_sum w Finset.univ fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ hdiff_prod i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordPartial_sum w Finset.univ fun j _ ↦ hdiff_prod i j]
    exact Finset.sum_congr rfl fun j _ ↦ ce_coordPartial_mul3 (hQ_sm i j) (hF₁_sm i) (hF₂_sm j) w z
  have hF₁_comm (i) : coordPartial w (F₁ i) z =
      coordPartial w (coordPartial i (fun y ↦ M.meanFieldFlow y u p₁)) z := rfl
  have hF₂_comm (j) : coordPartial w (F₂ j) z =
      coordPartial w (coordPartial j (fun y ↦ M.meanFieldFlow y u p₂)) z := rfl
  rw [hcomp]; simp only [Finset.sum_add_distrib]
  have hS1 : |∑ i : Fin n × S, ∑ j : Fin n × S, coordPartial w (Q i j) z * F₁ i z * F₂ j z| ≤
      (Fintype.card S : ℝ) ^ 2 * (27 * Q₁ * K₁ ^ 2 *
        (interactionWeight p₁.1 w.1 + interactionWeight p₂.1 w.1) *
        interactionWeight p₁.1 p₂.1) := by
    refine (ce_sum_prod_state_const (n := n) (S := S)
      (g := fun a b ↦ (Q₁ * K₁ ^ 2) *
        (tripleInteractionWeight a b w.1 * interactionWeight p₁.1 a * interactionWeight p₂.1 b))
      fun a sa b sb ↦ by
        rw [abs_mul, abs_mul]
        have h1 := M.abs_coordPartial_covTensor_le hM hrBar a b w.1 sa sb w.2 hz
        have h2 := M.abs_coordPartial_meanFieldFlow_le hM hrBar hz hu p₁.1 p₁.2 (a, sa)
        have h3 := M.abs_coordPartial_meanFieldFlow_le hM hrBar hz hu p₂.1 p₂.2 (b, sb)
        exact (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _)
          (mul_nonneg hQ₁ (tripleInteractionWeight_nonneg _ _ _))) h3 (abs_nonneg _)
          (mul_nonneg (mul_nonneg hQ₁ (tripleInteractionWeight_nonneg _ _ _))
            (mul_nonneg hK₁ (interactionWeight_nonneg _ _)))).trans_eq (by ring)).trans ?_
    simp_rw [← Finset.mul_sum]
    have hw := mul_le_mul_of_nonneg_left (ce_sum_tripleInteractionWeight_conv3_le p₁.1 p₂.1 w.1)
      (by positivity : 0 ≤ (Fintype.card S : ℝ) ^ 2 * (Q₁ * K₁ ^ 2))
    exact (le_of_eq (by ring)).trans (hw.trans_eq (by ring))
  have hS2 : |∑ i : Fin n × S, ∑ j : Fin n × S, Q i j z * coordPartial w (F₁ i) z * F₂ j z| ≤
      (Fintype.card S : ℝ) ^ 2 * (Q₀ * K₁ * K₂ / (n : ℝ)) *
        (4 * interactionWeight p₁.1 w.1 + 9 * interactionWeight p₁.1 p₂.1) := by
    refine (ce_sum_prod_state_const (n := n) (S := S)
      (g := fun a b ↦ (Q₀ * K₁ * K₂ / (n : ℝ)) *
        (interactionWeight a b * (interactionWeight p₁.1 w.1 + interactionWeight p₁.1 a) *
          interactionWeight p₂.1 b))
      fun a sa b sb ↦ by
        rw [abs_mul, abs_mul, hF₁_comm]
        have h1 := M.abs_covTensor_le hM hrBar a b sa sb hz
        have h2 := M.abs_coordPartial2_meanFieldFlow_le hM hrBar hz hu p₁.1 p₁.2 w (a, sa)
        have h3 := M.abs_coordPartial_meanFieldFlow_le hM hrBar hz hu p₂.1 p₂.2 (b, sb)
        exact (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _)
          (mul_nonneg hQ₀ (interactionWeight_nonneg _ _))) h3 (abs_nonneg _)
          (mul_nonneg (mul_nonneg hQ₀ (interactionWeight_nonneg _ _))
            (mul_nonneg (by positivity) (add_nonneg (interactionWeight_nonneg _ _)
              (interactionWeight_nonneg _ _))))).trans_eq (by ring)).trans ?_
    simp_rw [← Finset.mul_sum]
    have hsplit : (∑ a : Fin n, ∑ b : Fin n, interactionWeight a b *
          (interactionWeight p₁.1 w.1 + interactionWeight p₁.1 a) * interactionWeight p₂.1 b) =
        interactionWeight p₁.1 w.1 *
          ∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight p₂.1 b +
        ∑ a : Fin n, ∑ b : Fin n,
          interactionWeight a b * interactionWeight p₁.1 a * interactionWeight p₂.1 b := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hb1 : ∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight p₂.1 b ≤ 4 := by
      rw [Finset.sum_comm]
      calc ∑ b : Fin n, ∑ a : Fin n, interactionWeight a b * interactionWeight p₂.1 b
          = ∑ b : Fin n, (∑ a : Fin n, interactionWeight a b) * interactionWeight p₂.1 b :=
            Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul _ _ _).symm
        _ ≤ ∑ b : Fin n, 2 * interactionWeight p₂.1 b := Finset.sum_le_sum fun b _ ↦
            mul_le_mul_of_nonneg_right (sum_interactionWeight_left_le_two b)
              (interactionWeight_nonneg _ _)
        _ = 2 * ∑ b : Fin n, interactionWeight p₂.1 b := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 := by linarith [sum_interactionWeight_le_two p₂.1]
    have hsum_le : ∑ a : Fin n, ∑ b : Fin n, interactionWeight a b *
          (interactionWeight p₁.1 w.1 + interactionWeight p₁.1 a) * interactionWeight p₂.1 b ≤
        4 * interactionWeight p₁.1 w.1 + 9 * interactionWeight p₁.1 p₂.1 := by
      rw [hsplit]
      exact add_le_add
        ((mul_le_mul_of_nonneg_left hb1 (interactionWeight_nonneg _ _)).trans_eq (mul_comm _ _))
        (ce_sum_interactionWeight_conv3_le p₁.1 p₂.1)
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hsum_le
      (by positivity : 0 ≤ (Fintype.card S : ℝ) ^ 2 * (Q₀ * K₁ * K₂ / (n : ℝ)))).trans_eq ?_
    ring
  have hS3 : |∑ i : Fin n × S, ∑ j : Fin n × S, Q i j z * F₁ i z * coordPartial w (F₂ j) z| ≤
      (Fintype.card S : ℝ) ^ 2 * (Q₀ * K₁ * K₂ / (n : ℝ)) *
        (4 * interactionWeight p₂.1 w.1 + 9 * interactionWeight p₁.1 p₂.1) := by
    refine (ce_sum_prod_state_const (n := n) (S := S)
      (g := fun a b ↦ (Q₀ * K₁ * K₂ / (n : ℝ)) *
        (interactionWeight a b * interactionWeight p₁.1 a *
          (interactionWeight p₂.1 w.1 + interactionWeight p₂.1 b)))
      fun a sa b sb ↦ by
        rw [abs_mul, abs_mul, hF₂_comm]
        have h1 := M.abs_covTensor_le hM hrBar a b sa sb hz
        have h2 := M.abs_coordPartial_meanFieldFlow_le hM hrBar hz hu p₁.1 p₁.2 (a, sa)
        have h3 := M.abs_coordPartial2_meanFieldFlow_le hM hrBar hz hu p₂.1 p₂.2 w (b, sb)
        exact (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _)
          (mul_nonneg hQ₀ (interactionWeight_nonneg _ _))) h3 (abs_nonneg _)
          (mul_nonneg (mul_nonneg hQ₀ (interactionWeight_nonneg _ _))
            (mul_nonneg hK₁ (interactionWeight_nonneg _ _)))).trans_eq (by ring)).trans ?_
    simp_rw [← Finset.mul_sum]
    have hsplit : (∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight p₁.1 a *
          (interactionWeight p₂.1 w.1 + interactionWeight p₂.1 b)) =
        interactionWeight p₂.1 w.1 *
          ∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight p₁.1 a +
        ∑ a : Fin n, ∑ b : Fin n,
          interactionWeight a b * interactionWeight p₁.1 a * interactionWeight p₂.1 b := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have ha1 : ∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight p₁.1 a ≤ 4 := by
      calc ∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight p₁.1 a
          = ∑ a : Fin n, (∑ b : Fin n, interactionWeight a b) * interactionWeight p₁.1 a :=
            Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
        _ ≤ ∑ a : Fin n, 2 * interactionWeight p₁.1 a := Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_right (sum_interactionWeight_le_two a)
              (interactionWeight_nonneg _ _)
        _ = 2 * ∑ a : Fin n, interactionWeight p₁.1 a := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 := by linarith [sum_interactionWeight_le_two p₁.1]
    have hsum_le : ∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight p₁.1 a *
          (interactionWeight p₂.1 w.1 + interactionWeight p₂.1 b) ≤
        4 * interactionWeight p₂.1 w.1 + 9 * interactionWeight p₁.1 p₂.1 := by
      rw [hsplit]
      exact add_le_add
        ((mul_le_mul_of_nonneg_left ha1 (interactionWeight_nonneg _ _)).trans_eq (mul_comm _ _))
        (ce_sum_interactionWeight_conv3_le p₁.1 p₂.1)
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hsum_le
      (by positivity : 0 ≤ (Fintype.card S : ℝ) ^ 2 * (Q₀ * K₁ * K₂ / (n : ℝ)))).trans_eq ?_
    ring
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hS1 hS2) hS3).trans_eq (by dsimp [Q₀, Q₁, K₁, K₂]; ring))

private theorem ce_abs_coordPartial2_refinementWKernel_pt_le
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    {z : Fin n × S → ℝ} (hz : z ∈ simplexHull n S) {u : ℝ} (hu : 0 ≤ u)
    (p₁ p₂ u' r' : Fin n × S) :
    |coordPartial r' (coordPartial u' (fun y ↦ M.refinementWKernel y u p₁ p₂)) z| ≤
      (Fintype.card S : ℝ) ^ 2 * ∑ a : Fin n, ∑ b : Fin n,
        ce_w2_pt (Fintype.card S) dMax rBar u p₁.1 p₂.1 u'.1 r'.1 a b := by
  have hrBar := hM.rBar_nonneg
  let Q₀ := covDerivConst S dMax rBar 0
  let Q₁ := covDerivConst S dMax rBar 1
  let Q₂ := covDerivConst S dMax rBar 2
  let K₁ := phiDerivConst1 (Fintype.card S) dMax rBar u
  let K₂ := phiDerivConst2 (Fintype.card S) dMax rBar u
  let K₃ := phiDerivConst3 (Fintype.card S) dMax rBar u
  let Q (i j : Fin n × S) : (Fin n × S → ℝ) → ℝ := fun y ↦ M.covTensor y i j
  let F₁ (i : Fin n × S) : (Fin n × S → ℝ) → ℝ :=
    coordPartial i (fun y ↦ M.meanFieldFlow y u p₁)
  let F₂ (j : Fin n × S) : (Fin n × S → ℝ) → ℝ :=
    coordPartial j (fun y ↦ M.meanFieldFlow y u p₂)
  have hQ_sm (i j) : ContDiff ℝ ∞ (Q i j) := M.contDiff_covTensor i j
  have hF₁_sm (i) : ContDiff ℝ ∞ (F₁ i) :=
    ContDiff.coordPartial (M.contDiff_meanFieldFlow_apply u p₁)
  have hF₂_sm (j) : ContDiff ℝ ∞ (F₂ j) :=
    ContDiff.coordPartial (M.contDiff_meanFieldFlow_apply u p₂)
  have hdiff1 (i j : Fin n × S) : DifferentiableAt ℝ
      (coordPartial u' (fun y ↦ Q i j y * F₁ i y * F₂ j y)) z :=
    (ContDiff.coordPartial (((hQ_sm i j).mul (hF₁_sm i)).mul (hF₂_sm j))).differentiable
      (by simp) z
  have hhexp :
      coordPartial r' (coordPartial u' (fun y ↦ M.refinementWKernel y u p₁ p₂)) z =
        ∑ i : Fin n × S, ∑ j : Fin n × S,
          coordPartial r' (coordPartial u' (fun y ↦ Q i j y * F₁ i y * F₂ j y)) z := by
    have hfn : coordPartial u' (fun y ↦ M.refinementWKernel y u p₁ p₂) =
        fun y ↦ ∑ i, ∑ j, coordPartial u' (fun z' ↦ Q i j z' * F₁ i z' * F₂ j z') y := by
      ext y
      rw [show (fun z' ↦ M.refinementWKernel z' u p₁ p₂) =
          fun z' ↦ ∑ i, ∑ j, Q i j z' * F₁ i z' * F₂ j z' from
        funext fun z' ↦ M.refinementWKernel_def z' u p₁ p₂,
        coordPartial_sum u' Finset.univ fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
          (((hQ_sm i j).mul (hF₁_sm i)).mul (hF₂_sm j)).differentiable (by simp) y]
      exact Finset.sum_congr rfl fun i _ ↦ coordPartial_sum u' Finset.univ fun j _ ↦
        (((hQ_sm i j).mul (hF₁_sm i)).mul (hF₂_sm j)).differentiable (by simp) y
    rw [hfn, coordPartial_sum r' Finset.univ fun i _ ↦
      DifferentiableAt.fun_sum fun j _ ↦ hdiff1 i j]
    exact Finset.sum_congr rfl fun i _ ↦ coordPartial_sum r' Finset.univ fun j _ ↦ hdiff1 i j
  have hpt (i j : Fin n × S) :
      |coordPartial r' (coordPartial u' (fun y ↦ Q i j y * F₁ i y * F₂ j y)) z| ≤
        ce_w2_pt (Fintype.card S) dMax rBar u p₁.1 p₂.1 u'.1 r'.1 i.1 j.1 := by
    rw [ce_coordPartial2_mul3 (hQ_sm i j) (hF₁_sm i) (hF₂_sm j) r' u' z]
    have abs9 (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℝ) :
        |(a₁ + a₂ + a₃) + (b₁ + b₂ + b₃) + (c₁ + c₂ + c₃)| ≤
          |a₁| + |a₂| + |a₃| + |b₁| + |b₂| + |b₃| + |c₁| + |c₂| + |c₃| := by
      have := abs_add_le (a₁ + a₂ + a₃ + (b₁ + b₂ + b₃)) (c₁ + c₂ + c₃)
      have := abs_add_le (a₁ + a₂ + a₃) (b₁ + b₂ + b₃)
      have := abs_add_le (a₁ + a₂) a₃; have := abs_add_le a₁ a₂
      have := abs_add_le (b₁ + b₂) b₃; have := abs_add_le b₁ b₂
      have := abs_add_le (c₁ + c₂) c₃; have := abs_add_le c₁ c₂; linarith
    have hQ0 : |Q i j z| ≤ Q₀ * interactionWeight i.1 j.1 :=
      M.abs_covTensor_le hM hrBar i.1 j.1 i.2 j.2 hz
    have hQ1 (w : Fin n × S) : |coordPartial w (Q i j) z| ≤
        Q₁ * tripleInteractionWeight i.1 j.1 w.1 :=
      M.abs_coordPartial_covTensor_le hM hrBar i.1 j.1 w.1 i.2 j.2 w.2 hz
    have hQ2 : |coordPartial r' (coordPartial u' (Q i j)) z| ≤
        if u'.1 = r'.1 then 0 else Q₂ * quadInteractionWeight i.1 j.1 u'.1 r'.1 := by
      by_cases hur : u'.1 = r'.1
      · rcases u' with ⟨u₁, u₂⟩; rcases r' with ⟨r₁, r₂⟩; dsimp at hur; subst hur
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          M.coordPartial2_covTensor_eq_zero_of_eq i.1 j.1 u₁ i.2 j.2 u₂ r₂ z, abs_zero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hur)]
        exact M.abs_coordPartial2_covTensor_le_of_ne hM hrBar i.1 j.1 hur i.2 j.2 u'.2 r'.2 hz
    have h1a : |F₁ i z| ≤ K₁ * interactionWeight p₁.1 i.1 :=
      M.abs_coordPartial_meanFieldFlow_le hM hrBar hz hu p₁.1 p₁.2 i
    have h2a : |F₂ j z| ≤ K₁ * interactionWeight p₂.1 j.1 :=
      M.abs_coordPartial_meanFieldFlow_le hM hrBar hz hu p₂.1 p₂.2 j
    have h1b (w : Fin n × S) : |coordPartial w (F₁ i) z| ≤
        (K₂ / (n : ℝ)) * (interactionWeight p₁.1 w.1 + interactionWeight p₁.1 i.1) :=
      M.abs_coordPartial2_meanFieldFlow_le hM hrBar hz hu p₁.1 p₁.2 w i
    have h2b (w : Fin n × S) : |coordPartial w (F₂ j) z| ≤
        (K₂ / (n : ℝ)) * (interactionWeight p₂.1 w.1 + interactionWeight p₂.1 j.1) :=
      M.abs_coordPartial2_meanFieldFlow_le hM hrBar hz hu p₂.1 p₂.2 w j
    have h1c : |coordPartial r' (coordPartial u' (F₁ i)) z| ≤
        (K₃ / (n : ℝ) ^ 2) * (interactionWeight p₁.1 r'.1 + interactionWeight p₁.1 u'.1 +
          interactionWeight p₁.1 i.1) :=
      M.abs_coordPartial3_meanFieldFlow_le hM hrBar hz hu p₁.1 p₁.2 r' u' i
    have h2c : |coordPartial r' (coordPartial u' (F₂ j)) z| ≤
        (K₃ / (n : ℝ) ^ 2) * (interactionWeight p₂.1 r'.1 + interactionWeight p₂.1 u'.1 +
          interactionWeight p₂.1 j.1) :=
      M.abs_coordPartial3_meanFieldFlow_le hM hrBar hz hu p₂.1 p₂.2 r' u' j
    have m3 {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ} (h₁ : |x₁| ≤ y₁) (h₂ : |x₂| ≤ y₂) (h₃ : |x₃| ≤ y₃) :
        |x₁ * x₂ * x₃| ≤ y₁ * y₂ * y₃ := by
      have hy₁ := (abs_nonneg x₁).trans h₁
      have hy₂ := (abs_nonneg x₂).trans h₂
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) hy₁) h₃ (abs_nonneg _) (mul_nonneg hy₁ hy₂)
    refine (abs9 _ _ _ _ _ _ _ _ _).trans ?_
    have t1 := m3 hQ2 h1a h2a
    have t2 := m3 (hQ1 u') (h1b r') h2a
    have t3 := m3 (hQ1 u') h1a (h2b r')
    have t4 := m3 (hQ1 r') (h1b u') h2a
    have t5 := m3 hQ0 h1c h2a
    have t6 := m3 hQ0 (h1b u') (h2b r')
    have t7 := m3 (hQ1 r') h1a (h2b u')
    have t8 := m3 hQ0 (h1b r') (h2b u')
    have t9 := m3 hQ0 h1a h2c
    dsimp only [ce_w2_pt]
    dsimp only [Q₀, Q₁, Q₂] at t1 t2 t3 t4 t5 t6 t7 t8 t9
    simp_rw [← covConstNat_eq] at t1 t2 t3 t4 t5 t6 t7 t8 t9
    linarith
  rw [hhexp]
  exact (ce_sum_prod_state_const (n := n) (S := S)
    (g := fun a b ↦ ce_w2_pt (Fintype.card S) dMax rBar u p₁.1 p₂.1 u'.1 r'.1 a b)
    fun a sa b sb ↦ hpt (a, sa) (b, sb))

/-- Weighted double-sum second spatial partial derivative bound on `M.refinementWKernel`. -/
theorem sum_abs_coordPartial2_refinementWKernel_le
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    {z : Fin n × S → ℝ} (hz : z ∈ simplexHull n S) {u : ℝ} (hu : 0 ≤ u) (p₁ p₂ : Fin n × S) :
    ∑ u' : Fin n × S, ∑ r' : Fin n × S, interactionWeight u'.1 r'.1 *
        |coordPartial r' (coordPartial u' (fun y ↦ M.refinementWKernel y u p₁ p₂)) z| ≤
      (Fintype.card S : ℝ) ^ 4 *
        (135 * covDerivConst S dMax rBar 2 * phiDerivConst1 (Fintype.card S) dMax rBar u ^ 2 +
         1260 * covDerivConst S dMax rBar 1 *
           phiDerivConst1 (Fintype.card S) dMax rBar u *
           phiDerivConst2 (Fintype.card S) dMax rBar u +
         100 * covDerivConst S dMax rBar 0 *
           phiDerivConst1 (Fintype.card S) dMax rBar u *
           phiDerivConst3 (Fintype.card S) dMax rBar u +
         136 * covDerivConst S dMax rBar 0 *
           phiDerivConst2 (Fintype.card S) dMax rBar u ^ 2) *
        (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by
  have hrBar := hM.rBar_nonneg
  calc ∑ u' : Fin n × S, ∑ r' : Fin n × S, interactionWeight u'.1 r'.1 *
        |coordPartial r' (coordPartial u' (fun y ↦ M.refinementWKernel y u p₁ p₂)) z|
      ≤ ∑ u' : Fin n × S, ∑ r' : Fin n × S, interactionWeight u'.1 r'.1 *
          ((Fintype.card S : ℝ) ^ 2 * ∑ a : Fin n, ∑ b : Fin n,
            ce_w2_pt (Fintype.card S) dMax rBar u p₁.1 p₂.1 u'.1 r'.1 a b) :=
        Finset.sum_le_sum fun u' _ ↦ Finset.sum_le_sum fun r' _ ↦
          mul_le_mul_of_nonneg_left
            (M.ce_abs_coordPartial2_refinementWKernel_pt_le hM hz hu p₁ p₂ u' r')
            (interactionWeight_nonneg _ _)
    _ = (Fintype.card S : ℝ) ^ 2 * ∑ u' : Fin n × S, ∑ r' : Fin n × S,
          interactionWeight u'.1 r'.1 * ∑ a : Fin n, ∑ b : Fin n,
            ce_w2_pt (Fintype.card S) dMax rBar u p₁.1 p₂.1 u'.1 r'.1 a b := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun r' _ ↦ by ring
    _ = (Fintype.card S : ℝ) ^ 4 * ∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          interactionWeight u₁ r₁ * ce_w2_pt (Fintype.card S) dMax rBar u p₁.1 p₂.1 u₁ r₁ a b := by
        rw [ce_sum_prod2_state_eq (n := n) (S := S)
          (g := fun u₁ r₁ ↦ interactionWeight u₁ r₁ * ∑ a : Fin n, ∑ b : Fin n,
            ce_w2_pt (Fintype.card S) dMax rBar u p₁.1 p₂.1 u₁ r₁ a b)]
        rw [← mul_assoc, show (Fintype.card S : ℝ) ^ 2 * (Fintype.card S : ℝ) ^ 2 =
            (Fintype.card S : ℝ) ^ 4 by ring]
        congr 1; refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ ?_
        simp_rw [Finset.mul_sum]
    _ ≤ (Fintype.card S : ℝ) ^ 4 *
          ((135 * covConstNat (Fintype.card S) dMax rBar 2 *
              phiDerivConst1 (Fintype.card S) dMax rBar u ^ 2 +
            1260 * covConstNat (Fintype.card S) dMax rBar 1 *
              phiDerivConst1 (Fintype.card S) dMax rBar u *
              phiDerivConst2 (Fintype.card S) dMax rBar u +
            100 * covConstNat (Fintype.card S) dMax rBar 0 *
              phiDerivConst1 (Fintype.card S) dMax rBar u *
              phiDerivConst3 (Fintype.card S) dMax rBar u +
            136 * covConstNat (Fintype.card S) dMax rBar 0 *
              phiDerivConst2 (Fintype.card S) dMax rBar u ^ 2) *
           (interactionWeight p₁.1 p₂.1 / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (ce_sum_w2_pt_le (Fintype.card S) dMax hrBar u p₁.1 p₂.1)
          (by positivity)
    _ = _ := by
        rw [covConstNat_eq, covConstNat_eq, covConstNat_eq]; ring

private theorem abs_sum_configRate_taylorRemainder1_refinementWKernel_flow_le
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg : Fin n → S) (p₁ p₂ : Fin n × S) {u v t : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hut : u ≤ t) (hvt : v ≤ t) :
    |∑ cfg' : Fin n → S, M.configRate cfg cfg' *
        taylorRemainder1 (fun y ↦ M.refinementWKernel (M.meanFieldFlow y v) u p₁ p₂)
          (binaryState cfg) (binaryState cfg')| ≤
      pairCovWKernelRemConst (Fintype.card S) dMax rBar t *
        (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by
  have hrBar := hM.rBar_nonneg
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos p₁.1)
  have h1n : 1 / (n : ℝ) ≤ interactionWeight p₁.1 p₂.1 := one_div_le_interactionWeight p₁.1 p₂.1
  let Q₀ := covDerivConst S dMax rBar 0
  let Q₁ := covDerivConst S dMax rBar 1
  let K₁u := phiDerivConst1 (Fintype.card S) dMax rBar u
  let K₂u := phiDerivConst2 (Fintype.card S) dMax rBar u
  let K₁v := phiDerivConst1 (Fintype.card S) dMax rBar v
  let K₂v := phiDerivConst2 (Fintype.card S) dMax rBar v
  have hQ₀ := covDerivConst_nonneg S dMax hrBar 0
  have hQ₁ := covDerivConst_nonneg S dMax hrBar 1
  have hK₁u := phiDerivConst1_nonneg (Fintype.card S) dMax hrBar u
  have hK₂u := phiDerivConst2_nonneg (Fintype.card S) dMax hrBar u
  have hK₁v := phiDerivConst1_nonneg (Fintype.card S) dMax hrBar v
  have hK₂v := phiDerivConst2_nonneg (Fintype.card S) dMax hrBar v
  let w2B (u₁ r₁ : Fin n) : ℝ :=
    (Fintype.card S : ℝ) ^ 2 * ∑ a : Fin n, ∑ b : Fin n,
      ce_w2_pt (Fintype.card S) dMax rBar u p₁.1 p₂.1 u₁ r₁ a b
  let w1B (u₁ : Fin n) : ℝ :=
    (Fintype.card S : ℝ) ^ 2 *
      ((27 * Q₁ * K₁u ^ 2 * (interactionWeight p₁.1 u₁ + interactionWeight p₂.1 u₁) +
        18 * Q₀ * K₁u * K₂u / (n : ℝ)) * interactionWeight p₁.1 p₂.1 +
      (4 * Q₀ * K₁u * K₂u / (n : ℝ)) * (interactionWeight p₁.1 u₁ + interactionWeight p₂.1 u₁))
  let B₁ (i j : Fin n × S) : ℝ := ∑ u' : Fin n × S, ∑ r' : Fin n × S,
    w2B u'.1 r'.1 * (K₁v * interactionWeight u'.1 j.1) * (K₁v * interactionWeight r'.1 i.1)
  let B₂ (i j : Fin n × S) : ℝ := ∑ u' : Fin n × S,
    w1B u'.1 * ((K₂v / (n : ℝ)) * (interactionWeight u'.1 i.1 + interactionWeight u'.1 j.1))
  have hw2B_nn (u₁ r₁ : Fin n) : 0 ≤ w2B u₁ r₁ :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      ce_w2_pt_nonneg (Fintype.card S) dMax hrBar u p₁.1 p₂.1 u₁ r₁ _ _)
  have hw1B_nn (u₁ : Fin n) : 0 ≤ w1B u₁ := by
    have := interactionWeight_nonneg p₁.1 u₁; have := interactionWeight_nonneg p₂.1 u₁
    have := interactionWeight_nonneg p₁.1 p₂.1
    dsimp only [w1B]; positivity
  have hg : ContDiff ℝ ∞ (fun y ↦ M.refinementWKernel (M.meanFieldFlow y v) u p₁ p₂) :=
    (M.contDiff_refinementWKernel u p₁ p₂).comp (M.contDiff_meanFieldFlow v)
  have hB : ∀ z ∈ simplexHull n S, ∀ i j : Fin n × S,
      |coordPartial i (coordPartial j
        (fun y ↦ M.refinementWKernel (M.meanFieldFlow y v) u p₁ p₂)) z| ≤ B₁ i j + B₂ i j := by
    intro z hz i j
    have hy' := M.meanFieldFlow_mem_simplexHull hz hv
    rw [ce_coordPartial2_comp_flow M (M.contDiff_refinementWKernel u p₁ p₂) i j z v]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · calc |∑ u' : Fin n × S, ∑ r' : Fin n × S,
            coordPartial r' (coordPartial u' (fun y ↦ M.refinementWKernel y u p₁ p₂))
              (M.meanFieldFlow z v) *
              coordPartial j (fun y ↦ M.meanFieldFlow y v u') z *
              coordPartial i (fun y ↦ M.meanFieldFlow y v r') z|
          ≤ ∑ u' : Fin n × S, ∑ r' : Fin n × S,
              |coordPartial r' (coordPartial u' (fun y ↦ M.refinementWKernel y u p₁ p₂))
                (M.meanFieldFlow z v) *
                coordPartial j (fun y ↦ M.meanFieldFlow y v u') z *
                coordPartial i (fun y ↦ M.meanFieldFlow y v r') z| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ u' : Fin n × S, ∑ r' : Fin n × S,
              w2B u'.1 r'.1 * (K₁v * interactionWeight u'.1 j.1) *
                (K₁v * interactionWeight r'.1 i.1) := by
            refine Finset.sum_le_sum fun u' _ ↦ Finset.sum_le_sum fun r' _ ↦ ?_
            rw [abs_mul, abs_mul]
            have h2 := M.ce_abs_coordPartial2_refinementWKernel_pt_le hM hy' hu p₁ p₂ u' r'
            have h1a := M.abs_coordPartial_meanFieldFlow_le hM hrBar hz hv u'.1 u'.2 j
            have h1b := M.abs_coordPartial_meanFieldFlow_le hM hrBar hz hv r'.1 r'.2 i
            exact mul_le_mul (mul_le_mul h2 h1a (abs_nonneg _) (hw2B_nn _ _)) h1b (abs_nonneg _)
              (mul_nonneg (hw2B_nn _ _) (mul_nonneg hK₁v (interactionWeight_nonneg _ _)))
        _ = B₁ i j := rfl
    · calc |∑ u' : Fin n × S,
            coordPartial u' (fun y ↦ M.refinementWKernel y u p₁ p₂) (M.meanFieldFlow z v) *
              coordPartial i (coordPartial j (fun y ↦ M.meanFieldFlow y v u')) z|
          ≤ ∑ u' : Fin n × S,
              |coordPartial u' (fun y ↦ M.refinementWKernel y u p₁ p₂) (M.meanFieldFlow z v) *
                coordPartial i (coordPartial j (fun y ↦ M.meanFieldFlow y v u')) z| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u' : Fin n × S,
              w1B u'.1 * ((K₂v / (n : ℝ)) *
                (interactionWeight u'.1 i.1 + interactionWeight u'.1 j.1)) := by
            refine Finset.sum_le_sum fun u' _ ↦ ?_
            rw [abs_mul]
            have h1 := M.abs_coordPartial_refinementWKernel_le hM hy' hu p₁ p₂ u'
            have h2 := M.abs_coordPartial2_meanFieldFlow_le hM hrBar hz hv u'.1 u'.2 i j
            exact mul_le_mul h1 h2 (abs_nonneg _) (hw1B_nn _)
        _ = B₂ i j := rfl
  have hrem := M.abs_sum_configRate_taylorRemainder1_le_of_hessian hg cfg hB
  have hS1 : ∑ i : Fin n × S, ∑ j : Fin n × S,
      B₁ i j * |M.covTensor (binaryState cfg) i j| ≤
      9 * (Fintype.card S : ℝ) ^ 6 * Q₀ * K₁v ^ 2 *
        (135 * covConstNat (Fintype.card S) dMax rBar 2 * K₁u ^ 2 +
         1260 * covConstNat (Fintype.card S) dMax rBar 1 * K₁u * K₂u +
         100 * covConstNat (Fintype.card S) dMax rBar 0 * K₁u *
           phiDerivConst3 (Fintype.card S) dMax rBar u +
         136 * covConstNat (Fintype.card S) dMax rBar 0 * K₂u ^ 2) *
        (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by
    have hcov : ∑ i : Fin n × S, ∑ j : Fin n × S, B₁ i j * |M.covTensor (binaryState cfg) i j| ≤
        ∑ i : Fin n × S, ∑ j : Fin n × S,
          B₁ i j * (Q₀ * interactionWeight i.1 j.1) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (M.abs_covTensor_le hM hrBar i.1 j.1 i.2 j.2 (binaryState_mem_simplexHull cfg))
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (mul_nonneg (hw2B_nn _ _) (mul_nonneg hK₁v (interactionWeight_nonneg _ _)))
            (mul_nonneg hK₁v (interactionWeight_nonneg _ _)))
    have hexp : (∑ i : Fin n × S, ∑ j : Fin n × S,
          B₁ i j * (Q₀ * interactionWeight i.1 j.1)) =
        (Q₀ * K₁v ^ 2) * ∑ u' : Fin n × S, ∑ r' : Fin n × S, w2B u'.1 r'.1 *
          ∑ i : Fin n × S, ∑ j : Fin n × S,
            interactionWeight i.1 j.1 * interactionWeight u'.1 i.1 *
              interactionWeight r'.1 j.1 := by
      simp only [B₁, Finset.sum_mul]
      have s1 : ∀ f : Fin n × S → Fin n × S → Fin n × S → Fin n × S → ℝ,
          (∑ i, ∑ j, ∑ u', ∑ r', f i j u' r') = ∑ u', ∑ r', ∑ i, ∑ j, f i j u' r' := fun f ↦ by
        have ha : (∑ i, ∑ j, ∑ u', ∑ r', f i j u' r') =
            ∑ i, ∑ u', ∑ r', ∑ j, f i j u' r' := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u' _ ↦ ?_
          exact Finset.sum_comm
        rw [ha, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' _ ↦ ?_
        exact Finset.sum_comm
      rw [s1]
      simp only [Finset.mul_sum, ← mul_assoc]
      refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun r' _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [interactionWeight_comm i.1 j.1]; ring
    have hcon : ∑ u' : Fin n × S, ∑ r' : Fin n × S, w2B u'.1 r'.1 *
          ∑ i : Fin n × S, ∑ j : Fin n × S,
            interactionWeight i.1 j.1 * interactionWeight u'.1 i.1 *
              interactionWeight r'.1 j.1 ≤
        9 * (Fintype.card S : ℝ) ^ 2 * ∑ u' : Fin n × S, ∑ r' : Fin n × S,
          interactionWeight u'.1 r'.1 * w2B u'.1 r'.1 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u' _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r' _ ↦ ?_
      rw [ce_sum_prod2_state_eq (n := n) (S := S)
        (g := fun a b ↦ interactionWeight a b * interactionWeight u'.1 a *
          interactionWeight r'.1 b)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (ce_sum_interactionWeight_conv3_le u'.1 r'.1) (sq_nonneg _)) (hw2B_nn _ _)).trans_eq ?_
      ring
    have h4 : ∑ u' : Fin n × S, ∑ r' : Fin n × S, interactionWeight u'.1 r'.1 * w2B u'.1 r'.1 =
        (Fintype.card S : ℝ) ^ 4 * ∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          interactionWeight u₁ r₁ * ce_w2_pt (Fintype.card S) dMax rBar u p₁.1 p₂.1 u₁ r₁ a b := by
      rw [ce_sum_prod2_state_eq (n := n) (S := S)
        (g := fun u₁ r₁ ↦ interactionWeight u₁ r₁ * w2B u₁ r₁)]
      dsimp only [w2B]
      have hs : (∑ u₁ : Fin n, ∑ r₁ : Fin n, interactionWeight u₁ r₁ *
            ((Fintype.card S : ℝ) ^ 2 * ∑ a : Fin n, ∑ b : Fin n,
              ce_w2_pt (Fintype.card S) dMax rBar u p₁.1 p₂.1 u₁ r₁ a b)) =
          (Fintype.card S : ℝ) ^ 2 * ∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
            interactionWeight u₁ r₁ *
              ce_w2_pt (Fintype.card S) dMax rBar u p₁.1 p₂.1 u₁ r₁ a b := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs]; ring
    refine hcov.trans (hexp ▸ (mul_le_mul_of_nonneg_left hcon (by positivity)).trans ?_)
    rw [h4]
    calc Q₀ * K₁v ^ 2 * (9 * (Fintype.card S : ℝ) ^ 2 * ((Fintype.card S : ℝ) ^ 4 *
            ∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              interactionWeight u₁ r₁ *
                ce_w2_pt (Fintype.card S) dMax rBar u p₁.1 p₂.1 u₁ r₁ a b))
        ≤ Q₀ * K₁v ^ 2 * (9 * (Fintype.card S : ℝ) ^ 2 * ((Fintype.card S : ℝ) ^ 4 *
            ((135 * covConstNat (Fintype.card S) dMax rBar 2 * K₁u ^ 2 +
              1260 * covConstNat (Fintype.card S) dMax rBar 1 * K₁u * K₂u +
              100 * covConstNat (Fintype.card S) dMax rBar 0 * K₁u *
                phiDerivConst3 (Fintype.card S) dMax rBar u +
              136 * covConstNat (Fintype.card S) dMax rBar 0 * K₂u ^ 2) *
              (interactionWeight p₁.1 p₂.1 / (n : ℝ))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (ce_sum_w2_pt_le (Fintype.card S) dMax hrBar u p₁.1 p₂.1) (by positivity))
            (by positivity)) (by positivity)
      _ = _ := by dsimp only [K₁u, K₂u]; ring
  have hS2 : ∑ i : Fin n × S, ∑ j : Fin n × S,
      B₂ i j * |M.covTensor (binaryState cfg) i j| ≤
      (Fintype.card S : ℝ) ^ 5 *
        (864 * Q₀ * Q₁ * K₁u ^ 2 * K₂v + 272 * Q₀ ^ 2 * K₁u * K₂u * K₂v) *
        (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by
    have hcov : ∑ i : Fin n × S, ∑ j : Fin n × S, B₂ i j * |M.covTensor (binaryState cfg) i j| ≤
        ∑ i : Fin n × S, ∑ j : Fin n × S,
          B₂ i j * (Q₀ * interactionWeight i.1 j.1) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (M.abs_covTensor_le hM hrBar i.1 j.1 i.2 j.2 (binaryState_mem_simplexHull cfg))
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hw1B_nn _)
          (mul_nonneg (by positivity) (add_nonneg (interactionWeight_nonneg _ _)
            (interactionWeight_nonneg _ _))))
    have hexp : (∑ i : Fin n × S, ∑ j : Fin n × S,
          B₂ i j * (Q₀ * interactionWeight i.1 j.1)) =
        (Q₀ * (K₂v / (n : ℝ))) * ∑ u' : Fin n × S, w1B u'.1 *
          ∑ i : Fin n × S, ∑ j : Fin n × S,
            interactionWeight i.1 j.1 * (interactionWeight u'.1 i.1 +
              interactionWeight u'.1 j.1) := by
      simp only [B₂, Finset.sum_mul]
      have s1 : ∀ f : Fin n × S → Fin n × S → Fin n × S → ℝ,
          (∑ i, ∑ j, ∑ u', f i j u') = ∑ u', ∑ i, ∑ j, f i j u' := fun f ↦ by
        have ha : (∑ i, ∑ j, ∑ u', f i j u') = ∑ i, ∑ u', ∑ j, f i j u' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        rw [ha, Finset.sum_comm]
      rw [s1]
      simp only [Finset.mul_sum, ← mul_assoc]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcon : ∑ u' : Fin n × S, w1B u'.1 * ∑ i : Fin n × S, ∑ j : Fin n × S,
          interactionWeight i.1 j.1 * (interactionWeight u'.1 i.1 + interactionWeight u'.1 j.1) ≤
        8 * (Fintype.card S : ℝ) ^ 3 * ∑ u₁ : Fin n, w1B u₁ := by
      have h1 : ∑ u' : Fin n × S, w1B u'.1 * ∑ i : Fin n × S, ∑ j : Fin n × S,
            interactionWeight i.1 j.1 * (interactionWeight u'.1 i.1 + interactionWeight u'.1 j.1) ≤
          ∑ u' : Fin n × S, w1B u'.1 * (8 * (Fintype.card S : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun u' _ ↦ mul_le_mul_of_nonneg_left ?_ (hw1B_nn _)
        rw [ce_sum_prod2_state_eq (n := n) (S := S)
          (g := fun a b ↦ interactionWeight a b * (interactionWeight u'.1 a +
            interactionWeight u'.1 b))]
        exact (mul_le_mul_of_nonneg_left (ce_sum_interactionWeight_mul_pair_le u'.1)
          (sq_nonneg _)).trans_eq (by ring)
      refine h1.trans_eq ?_
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hw1sum : ∑ u₁ : Fin n, w1B u₁ ≤ (Fintype.card S : ℝ) ^ 2 *
        (108 * Q₁ * K₁u ^ 2 + 34 * Q₀ * K₁u * K₂u) * interactionWeight p₁.1 p₂.1 := by
      have hs1 : ∑ u₁ : Fin n, (interactionWeight p₁.1 u₁ + interactionWeight p₂.1 u₁) ≤ 4 := by
        rw [Finset.sum_add_distrib]
        linarith [sum_interactionWeight_le_two p₁.1, sum_interactionWeight_le_two p₂.1]
      have hs2 : ∑ _u₁ : Fin n, (1 / (n : ℝ)) = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
      have hsum_eq : ∑ u₁ : Fin n, w1B u₁ = (Fintype.card S : ℝ) ^ 2 *
          ((27 * Q₁ * K₁u ^ 2 * (∑ u₁, (interactionWeight p₁.1 u₁ + interactionWeight p₂.1 u₁)) +
            18 * Q₀ * K₁u * K₂u * ∑ _u₁ : Fin n, (1 / (n : ℝ))) * interactionWeight p₁.1 p₂.1 +
          (4 * Q₀ * K₁u * K₂u / (n : ℝ)) *
            ∑ u₁, (interactionWeight p₁.1 u₁ + interactionWeight p₂.1 u₁)) := by
        simp only [w1B, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
          (congrArg₂ (· + ·) ?_ ?_) <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum_eq, hs2, mul_one]
      have hterm2 : (4 * Q₀ * K₁u * K₂u / (n : ℝ)) *
          ∑ u₁, (interactionWeight p₁.1 u₁ + interactionWeight p₂.1 u₁) ≤
          16 * Q₀ * K₁u * K₂u * interactionWeight p₁.1 p₂.1 :=
        calc (4 * Q₀ * K₁u * K₂u / (n : ℝ)) *
              ∑ u₁, (interactionWeight p₁.1 u₁ + interactionWeight p₂.1 u₁)
            ≤ (4 * Q₀ * K₁u * K₂u / (n : ℝ)) * 4 :=
              mul_le_mul_of_nonneg_left hs1 (by positivity)
          _ = 16 * Q₀ * K₁u * K₂u * (1 / (n : ℝ)) := by ring
          _ ≤ 16 * Q₀ * K₁u * K₂u * interactionWeight p₁.1 p₂.1 :=
              mul_le_mul_of_nonneg_left h1n (by positivity)
      calc (Fintype.card S : ℝ) ^ 2 *
            ((27 * Q₁ * K₁u ^ 2 * ∑ u₁, (interactionWeight p₁.1 u₁ + interactionWeight p₂.1 u₁) +
              18 * Q₀ * K₁u * K₂u) * interactionWeight p₁.1 p₂.1 +
            (4 * Q₀ * K₁u * K₂u / (n : ℝ)) *
              ∑ u₁, (interactionWeight p₁.1 u₁ + interactionWeight p₂.1 u₁))
          ≤ (Fintype.card S : ℝ) ^ 2 *
              ((27 * Q₁ * K₁u ^ 2 * 4 + 18 * Q₀ * K₁u * K₂u) * interactionWeight p₁.1 p₂.1 +
                16 * Q₀ * K₁u * K₂u * interactionWeight p₁.1 p₂.1) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ hterm2) (sq_nonneg _)
            exact mul_le_mul_of_nonneg_right
              (add_le_add (mul_le_mul_of_nonneg_left hs1 (by positivity)) le_rfl)
              (interactionWeight_nonneg _ _)
        _ = (Fintype.card S : ℝ) ^ 2 *
              (108 * Q₁ * K₁u ^ 2 + 34 * Q₀ * K₁u * K₂u) * interactionWeight p₁.1 p₂.1 := by ring
    refine hcov.trans (hexp ▸ (mul_le_mul_of_nonneg_left
      (hcon.trans (mul_le_mul_of_nonneg_left hw1sum (by positivity))) (by positivity)).trans_eq ?_)
    ring
  have hcomb : (1 / 2 : ℝ) * ∑ i : Fin n × S, ∑ j : Fin n × S,
      (B₁ i j + B₂ i j) * |M.covTensor (binaryState cfg) i j| ≤
      pairCovWKernelRemConst (Fintype.card S) dMax rBar t *
        (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by
    have hsplit_sum : (∑ i : Fin n × S, ∑ j : Fin n × S,
        (B₁ i j + B₂ i j) * |M.covTensor (binaryState cfg) i j|) =
        (∑ i, ∑ j, B₁ i j * |M.covTensor (binaryState cfg) i j|) +
        ∑ i, ∑ j, B₂ i j * |M.covTensor (binaryState cfg) i j| := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    have hK₁u_le := phiDerivConst1_mono (Fintype.card S) dMax hrBar hut
    have hK₂u_le := phiDerivConst2_mono (Fintype.card S) dMax hrBar hut
    have hK₃u_le := phiDerivConst3_mono (Fintype.card S) dMax hrBar hut
    have hK₁v_le := phiDerivConst1_mono (Fintype.card S) dMax hrBar hvt
    have hK₂v_le := phiDerivConst2_mono (Fintype.card S) dMax hrBar hvt
    have hQ₀_nn := covConstNat_nonneg (cardS := Fintype.card S) (dMax := dMax) hrBar 0
    have hQ₁_nn := covConstNat_nonneg (cardS := Fintype.card S) (dMax := dMax) hrBar 1
    have hQ₂_nn := covConstNat_nonneg (cardS := Fintype.card S) (dMax := dMax) hrBar 2
    have hK₁t := phiDerivConst1_nonneg (Fintype.card S) dMax hrBar t
    have hK₂t := phiDerivConst2_nonneg (Fintype.card S) dMax hrBar t
    have hK₃u_nn := phiDerivConst3_nonneg (Fintype.card S) dMax hrBar u
    have hmono1 : 9 * (Fintype.card S : ℝ) ^ 6 * Q₀ * K₁v ^ 2 *
        (135 * covConstNat (Fintype.card S) dMax rBar 2 * K₁u ^ 2 +
         1260 * covConstNat (Fintype.card S) dMax rBar 1 * K₁u * K₂u +
         100 * covConstNat (Fintype.card S) dMax rBar 0 * K₁u *
           phiDerivConst3 (Fintype.card S) dMax rBar u +
         136 * covConstNat (Fintype.card S) dMax rBar 0 * K₂u ^ 2) *
        (interactionWeight p₁.1 p₂.1 / (n : ℝ)) ≤
        9 * (Fintype.card S : ℝ) ^ 6 * covConstNat (Fintype.card S) dMax rBar 0 *
          phiDerivConst1 (Fintype.card S) dMax rBar t ^ 2 *
          (135 * covConstNat (Fintype.card S) dMax rBar 2 *
             phiDerivConst1 (Fintype.card S) dMax rBar t ^ 2 +
           1260 * covConstNat (Fintype.card S) dMax rBar 1 *
             phiDerivConst1 (Fintype.card S) dMax rBar t *
             phiDerivConst2 (Fintype.card S) dMax rBar t +
           100 * covConstNat (Fintype.card S) dMax rBar 0 *
             phiDerivConst1 (Fintype.card S) dMax rBar t *
             phiDerivConst3 (Fintype.card S) dMax rBar t +
           136 * covConstNat (Fintype.card S) dMax rBar 0 *
             phiDerivConst2 (Fintype.card S) dMax rBar t ^ 2) *
          (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by
      dsimp only [Q₀, K₁u, K₂u, K₁v]
      simp_rw [← covConstNat_eq]
      have hcw : 0 ≤ interactionWeight p₁.1 p₂.1 / (n : ℝ) :=
        div_nonneg (interactionWeight_nonneg _ _) (Nat.cast_nonneg _)
      gcongr
    have hmono2 : (Fintype.card S : ℝ) ^ 5 *
        (864 * Q₀ * Q₁ * K₁u ^ 2 * K₂v + 272 * Q₀ ^ 2 * K₁u * K₂u * K₂v) *
        (interactionWeight p₁.1 p₂.1 / (n : ℝ)) ≤
        (Fintype.card S : ℝ) ^ 5 *
          (864 * covConstNat (Fintype.card S) dMax rBar 0 *
             covConstNat (Fintype.card S) dMax rBar 1 *
             phiDerivConst1 (Fintype.card S) dMax rBar t ^ 2 *
             phiDerivConst2 (Fintype.card S) dMax rBar t +
           272 * covConstNat (Fintype.card S) dMax rBar 0 ^ 2 *
             phiDerivConst1 (Fintype.card S) dMax rBar t *
             phiDerivConst2 (Fintype.card S) dMax rBar t ^ 2) *
          (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by
      dsimp only [Q₀, Q₁, K₁u, K₂u, K₂v]
      simp_rw [← covConstNat_eq]
      have hcw : 0 ≤ interactionWeight p₁.1 p₂.1 / (n : ℝ) :=
        div_nonneg (interactionWeight_nonneg _ _) (Nat.cast_nonneg _)
      have hsq1 : phiDerivConst1 (Fintype.card S) dMax rBar u ^ 2 ≤
          phiDerivConst1 (Fintype.card S) dMax rBar t ^ 2 := by
        nlinarith [hK₁u, hK₁t, hK₁u_le]
      have h12 : phiDerivConst1 (Fintype.card S) dMax rBar u ^ 2 *
            phiDerivConst2 (Fintype.card S) dMax rBar v ≤
          phiDerivConst1 (Fintype.card S) dMax rBar t ^ 2 *
            phiDerivConst2 (Fintype.card S) dMax rBar t :=
        mul_le_mul hsq1 hK₂v_le hK₂v (sq_nonneg _)
      have h23 : phiDerivConst1 (Fintype.card S) dMax rBar u *
            (phiDerivConst2 (Fintype.card S) dMax rBar u *
              phiDerivConst2 (Fintype.card S) dMax rBar v) ≤
          phiDerivConst1 (Fintype.card S) dMax rBar t *
            phiDerivConst2 (Fintype.card S) dMax rBar t ^ 2 := by
        have hp2 : phiDerivConst2 (Fintype.card S) dMax rBar u *
              phiDerivConst2 (Fintype.card S) dMax rBar v ≤
            phiDerivConst2 (Fintype.card S) dMax rBar t ^ 2 := by
          rw [sq]; exact mul_le_mul hK₂u_le hK₂v_le hK₂v hK₂t
        exact mul_le_mul hK₁u_le hp2 (mul_nonneg hK₂u hK₂v) hK₁t
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add ?_ ?_) (by positivity)) hcw
      · calc 864 * covConstNat (Fintype.card S) dMax rBar 0 *
              covConstNat (Fintype.card S) dMax rBar 1 *
              phiDerivConst1 (Fintype.card S) dMax rBar u ^ 2 *
              phiDerivConst2 (Fintype.card S) dMax rBar v
            = (864 * covConstNat (Fintype.card S) dMax rBar 0 *
                covConstNat (Fintype.card S) dMax rBar 1) *
                (phiDerivConst1 (Fintype.card S) dMax rBar u ^ 2 *
                  phiDerivConst2 (Fintype.card S) dMax rBar v) := by ring
          _ ≤ (864 * covConstNat (Fintype.card S) dMax rBar 0 *
                covConstNat (Fintype.card S) dMax rBar 1) *
                (phiDerivConst1 (Fintype.card S) dMax rBar t ^ 2 *
                  phiDerivConst2 (Fintype.card S) dMax rBar t) :=
              mul_le_mul_of_nonneg_left h12 (by positivity)
          _ = _ := by ring
      · calc 272 * covConstNat (Fintype.card S) dMax rBar 0 ^ 2 *
              phiDerivConst1 (Fintype.card S) dMax rBar u *
              phiDerivConst2 (Fintype.card S) dMax rBar u *
              phiDerivConst2 (Fintype.card S) dMax rBar v
            = (272 * covConstNat (Fintype.card S) dMax rBar 0 ^ 2) *
                (phiDerivConst1 (Fintype.card S) dMax rBar u *
                  (phiDerivConst2 (Fintype.card S) dMax rBar u *
                    phiDerivConst2 (Fintype.card S) dMax rBar v)) := by ring
          _ ≤ (272 * covConstNat (Fintype.card S) dMax rBar 0 ^ 2) *
                (phiDerivConst1 (Fintype.card S) dMax rBar t *
                  phiDerivConst2 (Fintype.card S) dMax rBar t ^ 2) :=
              mul_le_mul_of_nonneg_left h23 (by positivity)
          _ = _ := by ring
    rw [hsplit_sum]
    refine (mul_le_mul_of_nonneg_left (add_le_add (hS1.trans hmono1) (hS2.trans hmono2))
      (by positivity)).trans_eq ?_
    rw [pairCovWKernelRemConst_def]; ring
  exact hrem.trans hcomb

/-- Pointwise expectation comparison bound for `M.refinementWKernel` at time `τ` and lag `u`. -/
theorem abs_ctmcExpect_refinementWKernel_sub_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (cfg₀ : Fin n → S) (p₁ p₂ : Fin n × S)
    {u τ : ℝ} (hu : 0 ≤ u) (hτ : 0 ≤ τ) :
    |M.ctmcExpect cfg₀ τ (fun cfg ↦ M.refinementWKernel (binaryState cfg) u p₁ p₂) -
        M.refinementWKernel (M.meanFieldFlow (binaryState cfg₀) τ) u p₁ p₂| ≤
      τ * (pairCovWKernelRemConst (Fintype.card S) dMax rBar (max u τ) *
        (interactionWeight p₁.1 p₂.1 / (n : ℝ))) :=
  M.abs_ctmcExpect_sub_le_of_taylorRemainder1 (M.contDiff_refinementWKernel u p₁ p₂) cfg₀ hτ
    fun _ hν cfg ↦ M.abs_sum_configRate_taylorRemainder1_refinementWKernel_flow_le hM cfg p₁ p₂
      hu (sub_nonneg.mpr hν.2) (le_max_left _ _)
      (le_trans (sub_le_self τ hν.1) (le_max_right _ _))

/-- Time-integrated `O(interactionWeight p₁.1 p₂.1 / n)` error bound for the `refinementWKernel`
term (Term 1 of `centeredPairCov_sub_refinementW_eq`). -/
theorem abs_integral_refinementWKernel_sub_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (cfg₀ : Fin n → S) (p₁ p₂ : Fin n × S)
    {t : ℝ} (ht : 0 ≤ t) :
    |∫ τ in (0 : ℝ)..t,
        (M.ctmcExpect cfg₀ τ (fun cfg ↦ M.refinementWKernel (binaryState cfg) (t - τ) p₁ p₂) -
          M.refinementWKernel (M.meanFieldFlow (binaryState cfg₀) τ) (t - τ) p₁ p₂)| ≤
      t ^ 2 * pairCovWKernelRemConst (Fintype.card S) dMax rBar t *
        (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by
  have hrBar := hM.rBar_nonneg
  have hc1 := M.continuous_ctmcExpect_refinementWKernel cfg₀ t p₁ p₂
  have hc2 := M.continuous_refinementWKernel_flow (binaryState cfg₀) t p₁ p₂
  let C : ℝ := pairCovWKernelRemConst (Fintype.card S) dMax rBar t *
    (interactionWeight p₁.1 p₂.1 / (n : ℝ))
  have hC : 0 ≤ C := mul_nonneg (pairCovWKernelRemConst_nonneg _ _ hrBar t)
    (div_nonneg (interactionWeight_nonneg _ _) (Nat.cast_nonneg _))
  have hint_id : (∫ τ in (0 : ℝ)..t, τ * C) = (t ^ 2 / 2) * C := by
    have hd : ∀ r ∈ uIcc (0 : ℝ) t, HasDerivAt (fun ξ : ℝ ↦ (ξ ^ 2 / 2) * C) (r * C) r :=
      fun r _ ↦ by
        have hp := (((hasDerivAt_id' r).fun_pow 2).div_const 2).mul_const C
        have hv : ((2 : ℕ) : ℝ) * r ^ (2 - 1) * 1 / 2 * C = r * C := by push_cast; ring
        rwa [hv] at hp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.mul continuous_const).intervalIntegrable 0 t)]
    ring
  calc |∫ τ in (0 : ℝ)..t,
        (M.ctmcExpect cfg₀ τ (fun cfg ↦ M.refinementWKernel (binaryState cfg) (t - τ) p₁ p₂) -
          M.refinementWKernel (M.meanFieldFlow (binaryState cfg₀) τ) (t - τ) p₁ p₂)|
      ≤ ∫ τ in (0 : ℝ)..t,
          |M.ctmcExpect cfg₀ τ (fun cfg ↦ M.refinementWKernel (binaryState cfg) (t - τ) p₁ p₂) -
            M.refinementWKernel (M.meanFieldFlow (binaryState cfg₀) τ) (t - τ) p₁ p₂| :=
        intervalIntegral.abs_integral_le_integral_abs ht
    _ ≤ ∫ τ in (0 : ℝ)..t, τ * C := by
        refine intervalIntegral.integral_mono_on ht ((hc1.sub hc2).abs.intervalIntegrable 0 t)
          ((continuous_id.mul continuous_const).intervalIntegrable 0 t) fun τ hτ ↦ ?_
        have hsub := M.abs_ctmcExpect_refinementWKernel_sub_le hM cfg₀ p₁ p₂
          (sub_nonneg.mpr hτ.2) hτ.1
        have hle : max (t - τ) τ ≤ t := max_le (sub_le_self t hτ.1) hτ.2
        exact hsub.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pairCovWKernelRemConst_mono (Fintype.card S) dMax hrBar hle)
          (div_nonneg (interactionWeight_nonneg _ _) (Nat.cast_nonneg _))) hτ.1)
    _ = (t ^ 2 / 2) * C := hint_id
    _ ≤ t ^ 2 * C := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg t]) hC
    _ = t ^ 2 * pairCovWKernelRemConst (Fintype.card S) dMax rBar t *
          (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by dsimp [C]; ring

end RefinementWKernelBounds

end HeterogeneousPopulation

end Papers.arxiv_2111_01594
