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

public import Papers.arxiv_2111_01594.PairCovarianceBounds
import Papers.arxiv_2111_01594.RefinedMeanField
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pairwise Covariance Expansion Bounds (`O(c^{k₁}_{k₂} / n)`)

Formalization of the Appendix C.2 (`\label{apx:cache_adaptation2}`, `draft.tex:1185–1202`)
centered pairwise covariance error bounds for Allmeier and Gast (`arXiv:2111.01594v1`), proved
under standard Lean axioms by bounding the remaining cross terms and second-order Taylor remainder
in `centeredPairCov_sub_refinementW_eq`.

## Main declarations

* `Papers.arxiv_2111_01594.HeterogeneousPopulation.abs_centeredPairCov_sub_refinementW_le`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.abs_centeredPairCov_sub_refinementW_diag_le`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.abs_centeredPairCov_sub_refinementW_ne_le`:
  uniform `O(interactionWeight k₁ k₂ / n)` covariance expansion bounds around `M.refinementW`
  (`O(1/n)` on diagonal `k₁ = k₂` and `O(1/n^2)` off-diagonal `k₁ ≠ k₂`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_01594

namespace HeterogeneousPopulation

section CrossAndRemainderBounds

variable {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

private theorem abs_sub_le_one_of_mem_Icc {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : |a - b| ≤ 1 :=
  abs_le.mpr ⟨by linarith, by linarith⟩

private theorem abs_coordPartial_refinementKernel_flow_le
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    {z : Fin n × S → ℝ} (hz : z ∈ simplexHull n S) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (p₁ w : Fin n × S) :
    |coordPartial w (fun y ↦ M.refinementKernel (M.meanFieldFlow y v) u p₁) z| ≤
      3 * (Fintype.card S : ℝ) *
        (refinementKernelDerivConst1 (Fintype.card S) dMax rBar u *
          phiDerivConst1 (Fintype.card S) dMax rBar v / (n : ℝ)) *
        interactionWeight p₁.1 w.1 := by
  have hrBar := hM.rBar_nonneg
  have hz' := M.meanFieldFlow_mem_simplexHull hz hv
  let KD1 := refinementKernelDerivConst1 (Fintype.card S) dMax rBar u
  let K₁ := phiDerivConst1 (Fintype.card S) dMax rBar v
  have hKD1 := refinementKernelDerivConst1_nonneg (Fintype.card S) dMax hrBar u
  have hK₁ := phiDerivConst1_nonneg (Fintype.card S) dMax hrBar v
  rw [ce_coordPartial_comp_flow M (M.contDiff_refinementKernel u p₁) w z v]
  calc |∑ u' : Fin n × S,
        coordPartial u' (fun y ↦ M.refinementKernel y u p₁) (M.meanFieldFlow z v) *
          coordPartial w (fun y ↦ M.meanFieldFlow y v u') z|
      ≤ ∑ u' : Fin n × S,
          |coordPartial u' (fun y ↦ M.refinementKernel y u p₁) (M.meanFieldFlow z v)| *
            |coordPartial w (fun y ↦ M.meanFieldFlow y v u') z| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
        rw [abs_mul]
    _ ≤ ∑ u' : Fin n × S,
          ((KD1 / (n : ℝ)) * interactionWeight p₁.1 u'.1) *
            (K₁ * interactionWeight u'.1 w.1) := by
        refine Finset.sum_le_sum fun u' _ ↦ mul_le_mul
          (M.abs_coordPartial_refinementKernel_le hM hrBar hz' hu p₁.1 p₁.2 u')
          (M.abs_coordPartial_meanFieldFlow_le hM hrBar hz hv u'.1 u'.2 w)
          (abs_nonneg _) (mul_nonneg (by positivity) (interactionWeight_nonneg _ _))
    _ = (Fintype.card S : ℝ) * (KD1 * K₁ / (n : ℝ)) *
          ∑ u₁ : Fin n, interactionWeight p₁.1 u₁ * interactionWeight u₁ w.1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₁ _ ↦ ?_; ring
    _ ≤ (Fintype.card S : ℝ) * (KD1 * K₁ / (n : ℝ)) * (3 * interactionWeight p₁.1 w.1) :=
        mul_le_mul_of_nonneg_left (sum_interactionWeight_mul_interactionWeight_le p₁.1 w.1)
          (by positivity)
    _ = 3 * (Fintype.card S : ℝ) * (KD1 * K₁ / (n : ℝ)) * interactionWeight p₁.1 w.1 := by
        ring

private theorem abs_sum_configRate_taylorRemainder1_crossKernel_flow_le
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg : Fin n → S) (p₁ p₂ : Fin n × S) {c₂ u v t : ℝ}
    (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hut : u ≤ t) (hvut : v + u ≤ t) :
    |∑ cfg' : Fin n → S, M.configRate cfg cfg' *
        taylorRemainder1 (fun y ↦
          M.refinementKernel (M.meanFieldFlow y v) u p₁ *
            (M.meanFieldFlow (M.meanFieldFlow y v) u p₂ - c₂))
          (binaryState cfg) (binaryState cfg')| ≤
      pairCovCrossKernelRemConst (Fintype.card S) dMax rBar t *
        (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by
  have hrBar := hM.rBar_nonneg
  have hvt : v ≤ t := le_trans (le_add_of_nonneg_right hu) hvut
  have hvu_nn : 0 ≤ v + u := add_nonneg hv hu
  have h1n : 1 / (n : ℝ) ≤ interactionWeight p₁.1 p₂.1 := one_div_le_interactionWeight p₁.1 p₂.1
  have hcardS_ge : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨p₁.2⟩
  let Q₀ := covDerivConst S dMax rBar 0
  let KD0 := refinementKernelConst (Fintype.card S) dMax rBar t
  let KD1 := refinementKernelDerivConst1 (Fintype.card S) dMax rBar t
  let KD2 := refinementKernelDerivConst2 (Fintype.card S) dMax rBar t
  let K₁ := phiDerivConst1 (Fintype.card S) dMax rBar t
  let K₂ := phiDerivConst2 (Fintype.card S) dMax rBar t
  have hQ₀ := covDerivConst_nonneg S dMax hrBar 0
  have hKD0 := refinementKernelConst_nonneg (Fintype.card S) dMax hrBar t
  have hKD1 := refinementKernelDerivConst1_nonneg (Fintype.card S) dMax hrBar t
  have hKD2 := refinementKernelDerivConst2_nonneg (Fintype.card S) dMax hrBar t
  have hK₁ := phiDerivConst1_nonneg (Fintype.card S) dMax hrBar t
  have hK₂ := phiDerivConst2_nonneg (Fintype.card S) dMax hrBar t
  let A : (Fin n × S → ℝ) → ℝ := fun y ↦ M.refinementKernel (M.meanFieldFlow y v) u p₁
  let B : (Fin n × S → ℝ) → ℝ := fun y ↦ M.meanFieldFlow y (v + u) p₂ - c₂
  have hfn : (fun y ↦ M.refinementKernel (M.meanFieldFlow y v) u p₁ *
      (M.meanFieldFlow (M.meanFieldFlow y v) u p₂ - c₂)) = fun y ↦ A y * B y := by
    ext y; rw [M.meanFieldFlow_add_cutoff]
  have hA : ContDiff ℝ ∞ A :=
    (M.contDiff_refinementKernel u p₁).comp (M.contDiff_meanFieldFlow v)
  have hB : ContDiff ℝ ∞ B := (M.contDiff_meanFieldFlow_apply (v + u) p₂).sub contDiff_const
  let C₁ : ℝ := 6 * (Fintype.card S : ℝ) ^ 2 * K₁ ^ 2 * KD2 +
    3 * (Fintype.card S : ℝ) * KD1 * K₂
  let C₂ : ℝ := KD0 * K₂
  let C₃ : ℝ := 3 * (Fintype.card S : ℝ) * (KD1 * K₁ ^ 2 / (n : ℝ))
  let Bound (i j : Fin n × S) : ℝ :=
    (C₁ / (n : ℝ) ^ 2) * (interactionWeight p₁.1 i.1 + interactionWeight p₁.1 j.1) +
    (C₂ / (n : ℝ) ^ 2) * (interactionWeight p₂.1 i.1 + interactionWeight p₂.1 j.1) +
    C₃ * interactionWeight p₁.1 j.1 * interactionWeight p₂.1 i.1 +
    C₃ * interactionWeight p₁.1 i.1 * interactionWeight p₂.1 j.1
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃]; positivity
  have hBnd : ∀ z ∈ simplexHull n S, ∀ i j : Fin n × S,
      |coordPartial i (coordPartial j (fun y ↦ A y * B y)) z| ≤ Bound i j := by
    intro z hz i j
    rw [ce_coordPartial2_mul2 hA hB i j z]
    have abs4 (a₁ a₂ a₃ a₄ : ℝ) : |a₁ + a₂ + a₃ + a₄| ≤ |a₁| + |a₂| + |a₃| + |a₄| := by
      have := abs_add_le (a₁ + a₂ + a₃) a₄; have := abs_add_le (a₁ + a₂) a₃
      have := abs_add_le a₁ a₂; linarith
    have hA0 : |A z| ≤ KD0 / (n : ℝ) :=
      (M.abs_refinementKernel_le hM hrBar (M.meanFieldFlow_mem_simplexHull hz hv) hu
        p₁.1 p₁.2).trans
        (div_le_div_of_nonneg_right (refinementKernelConst_mono _ dMax hrBar hut)
          (Nat.cast_nonneg _))
    have hB0 : |B z| ≤ 1 := abs_sub_le_one_of_mem_Icc
      (M.meanFieldFlow_nonneg hz hvu_nn _) (M.meanFieldFlow_le_one hz hvu_nn _) hc₂0 hc₂1
    have hA1 (w : Fin n × S) : |coordPartial w A z| ≤
        3 * (Fintype.card S : ℝ) * (KD1 * K₁ / (n : ℝ)) * interactionWeight p₁.1 w.1 := by
      refine (M.abs_coordPartial_refinementKernel_flow_le hM hz hu hv p₁ w).trans ?_
      have h1 := refinementKernelDerivConst1_mono (Fintype.card S) dMax hrBar hut
      have h2 := phiDerivConst1_mono (Fintype.card S) dMax hrBar hvt
      have h1_0 := refinementKernelDerivConst1_nonneg (Fintype.card S) dMax hrBar u
      have h2_0 := phiDerivConst1_nonneg (Fintype.card S) dMax hrBar v
      have hwn := interactionWeight_nonneg p₁.1 w.1
      dsimp only [KD1, K₁]; gcongr
    have hB1 (w : Fin n × S) : |coordPartial w B z| ≤ K₁ * interactionWeight p₂.1 w.1 := by
      have hdw : coordPartial w B z =
          coordPartial w (fun y ↦ M.meanFieldFlow y (v + u) p₂) z := by
        have hd := (M.contDiff_meanFieldFlow_apply (v + u) p₂).differentiable (by simp) z
        rw [show B = fun y ↦ M.meanFieldFlow y (v + u) p₂ - c₂ from rfl,
          coordPartial_sub w hd (differentiableAt_const _), coordPartial_const, sub_zero]
      rw [hdw]
      exact (M.abs_coordPartial_meanFieldFlow_le hM hrBar hz hvu_nn p₂.1 p₂.2 w).trans
        (mul_le_mul_of_nonneg_right (phiDerivConst1_mono (Fintype.card S) dMax hrBar hvut)
          (interactionWeight_nonneg _ _))
    have hA2 : |coordPartial i (coordPartial j A) z| ≤
        (C₁ / (n : ℝ) ^ 2) * (interactionWeight p₁.1 i.1 + interactionWeight p₁.1 j.1) := by
      have h2 :=
        M.abs_coordPartial2_refinementKernel_comp_meanFieldFlow_le hM hz hu hv p₁.1 p₁.2 i j
      have hKD1_u := refinementKernelDerivConst1_mono (Fintype.card S) dMax hrBar hut
      have hKD2_u := refinementKernelDerivConst2_mono (Fintype.card S) dMax hrBar hut
      have hK₁_v := phiDerivConst1_mono (Fintype.card S) dMax hrBar hvt
      have hK₂_v := phiDerivConst2_mono (Fintype.card S) dMax hrBar hvt
      have hKD1_u0 := refinementKernelDerivConst1_nonneg (Fintype.card S) dMax hrBar u
      have hKD2_u0 := refinementKernelDerivConst2_nonneg (Fintype.card S) dMax hrBar u
      have hK₁_v0 := phiDerivConst1_nonneg (Fintype.card S) dMax hrBar v
      have hK₂_v0 := phiDerivConst2_nonneg (Fintype.card S) dMax hrBar v
      have hnum : 3 * refinementKernelDerivConst1 (Fintype.card S) dMax rBar u *
            phiDerivConst2 (Fintype.card S) dMax rBar v +
          6 * refinementKernelDerivConst2 (Fintype.card S) dMax rBar u *
            phiDerivConst1 (Fintype.card S) dMax rBar v ^ 2 ≤ C₁ := by
        have h1s : 3 * refinementKernelDerivConst1 (Fintype.card S) dMax rBar u *
            phiDerivConst2 (Fintype.card S) dMax rBar v ≤
            3 * (Fintype.card S : ℝ) * KD1 * K₂ := by
          calc 3 * refinementKernelDerivConst1 (Fintype.card S) dMax rBar u *
                phiDerivConst2 (Fintype.card S) dMax rBar v
              ≤ 3 * KD1 * K₂ := by dsimp only [KD1, K₂]; gcongr
            _ = 1 * (3 * KD1 * K₂) := (one_mul _).symm
            _ ≤ (Fintype.card S : ℝ) * (3 * KD1 * K₂) :=
                mul_le_mul_of_nonneg_right hcardS_ge (by positivity)
            _ = 3 * (Fintype.card S : ℝ) * KD1 * K₂ := by ring
        have h2s : 6 * refinementKernelDerivConst2 (Fintype.card S) dMax rBar u *
            phiDerivConst1 (Fintype.card S) dMax rBar v ^ 2 ≤
            6 * (Fintype.card S : ℝ) ^ 2 * K₁ ^ 2 * KD2 := by
          have hsq : (1 : ℝ) ≤ (Fintype.card S : ℝ) ^ 2 := by nlinarith
          calc 6 * refinementKernelDerivConst2 (Fintype.card S) dMax rBar u *
                phiDerivConst1 (Fintype.card S) dMax rBar v ^ 2
              ≤ 6 * KD2 * K₁ ^ 2 := by dsimp only [KD2, K₁]; gcongr
            _ = 1 * (6 * K₁ ^ 2 * KD2) := by ring
            _ ≤ (Fintype.card S : ℝ) ^ 2 * (6 * K₁ ^ 2 * KD2) :=
                mul_le_mul_of_nonneg_right hsq (by positivity)
            _ = 6 * (Fintype.card S : ℝ) ^ 2 * K₁ ^ 2 * KD2 := by ring
        dsimp only [C₁]; linarith
      refine h2.trans ?_
      have hwn := add_nonneg (interactionWeight_nonneg p₁.1 i.1) (interactionWeight_nonneg p₁.1 j.1)
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum (sq_nonneg _)) hwn
    have hB2 : |coordPartial i (coordPartial j B) z| ≤
        (K₂ / (n : ℝ)) * (interactionWeight p₂.1 i.1 + interactionWeight p₂.1 j.1) := by
      have hd : coordPartial j B = coordPartial j (fun y ↦ M.meanFieldFlow y (v + u) p₂) := by
        ext y
        have hdf := (M.contDiff_meanFieldFlow_apply (v + u) p₂).differentiable (by simp) y
        rw [show B = fun w ↦ M.meanFieldFlow w (v + u) p₂ - c₂ from rfl,
          coordPartial_sub j hdf (differentiableAt_const _), coordPartial_const, sub_zero]
      rw [hd]
      have h2 := M.abs_coordPartial2_meanFieldFlow_le hM hrBar hz hvu_nn p₂.1 p₂.2 i j
      have hK₂_le := phiDerivConst2_mono (Fintype.card S) dMax hrBar hvut
      have hwn := add_nonneg (interactionWeight_nonneg p₂.1 i.1) (interactionWeight_nonneg p₂.1 j.1)
      exact h2.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK₂_le
        (Nat.cast_nonneg _)) hwn)
    have ht1 : |coordPartial i (coordPartial j A) z * B z| ≤
        (C₁ / (n : ℝ) ^ 2) * (interactionWeight p₁.1 i.1 + interactionWeight p₁.1 j.1) := by
      rw [abs_mul]
      exact (mul_le_mul hA2 hB0 (abs_nonneg _)
        (mul_nonneg (by positivity) (add_nonneg (interactionWeight_nonneg _ _)
          (interactionWeight_nonneg _ _)))).trans_eq (mul_one _)
    have ht2 : |coordPartial j A z * coordPartial i B z| ≤
        C₃ * interactionWeight p₁.1 j.1 * interactionWeight p₂.1 i.1 := by
      rw [abs_mul]
      exact (mul_le_mul (hA1 j) (hB1 i) (abs_nonneg _)
        (mul_nonneg (by positivity) (interactionWeight_nonneg _ _))).trans_eq
        (by dsimp only [C₃]; ring)
    have ht3 : |coordPartial i A z * coordPartial j B z| ≤
        C₃ * interactionWeight p₁.1 i.1 * interactionWeight p₂.1 j.1 := by
      rw [abs_mul]
      exact (mul_le_mul (hA1 i) (hB1 j) (abs_nonneg _)
        (mul_nonneg (by positivity) (interactionWeight_nonneg _ _))).trans_eq
        (by dsimp only [C₃]; ring)
    have ht4 : |A z * coordPartial i (coordPartial j B) z| ≤
        (C₂ / (n : ℝ) ^ 2) * (interactionWeight p₂.1 i.1 + interactionWeight p₂.1 j.1) := by
      rw [abs_mul]
      exact (mul_le_mul hA0 hB2 (abs_nonneg _) (by positivity)).trans_eq
        (by dsimp only [C₂]; ring)
    refine (abs4 _ _ _ _).trans ?_
    dsimp only [Bound]; linarith
  rw [hfn]
  have hrem := M.abs_sum_configRate_taylorRemainder1_le_of_hessian (hA.mul hB) cfg hBnd
  have hpair_sum (p : Fin n) (C : ℝ) (hC : 0 ≤ C) :
      ∑ i : Fin n × S, ∑ j : Fin n × S,
        ((C / (n : ℝ) ^ 2) * (interactionWeight p i.1 + interactionWeight p j.1)) *
          |M.covTensor (binaryState cfg) i j| ≤
        8 * (Fintype.card S : ℝ) ^ 2 * Q₀ * C * (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by
    calc ∑ i : Fin n × S, ∑ j : Fin n × S,
          ((C / (n : ℝ) ^ 2) * (interactionWeight p i.1 + interactionWeight p j.1)) *
            |M.covTensor (binaryState cfg) i j|
        ≤ ∑ i : Fin n × S, ∑ j : Fin n × S,
            ((C / (n : ℝ) ^ 2) * (interactionWeight p i.1 + interactionWeight p j.1)) *
              (Q₀ * interactionWeight i.1 j.1) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left
              (M.abs_covTensor_le hM hrBar i.1 j.1 i.2 j.2 (binaryState_mem_simplexHull cfg))
              (mul_nonneg (by positivity) (add_nonneg (interactionWeight_nonneg _ _)
                (interactionWeight_nonneg _ _)))
      _ = (Fintype.card S : ℝ) ^ 2 * (Q₀ * (C / (n : ℝ) ^ 2)) *
            ∑ k₁ : Fin n, ∑ k₂ : Fin n,
              interactionWeight k₁ k₂ * (interactionWeight p k₁ + interactionWeight p k₂) := by
          rw [ce_sum_prod2_state_eq (n := n) (S := S)
            (g := fun k₁ k₂ ↦ (C / (n : ℝ) ^ 2) * (interactionWeight p k₁ +
              interactionWeight p k₂) * (Q₀ * interactionWeight k₁ k₂))]
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (Fintype.card S : ℝ) ^ 2 * (Q₀ * (C / (n : ℝ) ^ 2)) * 8 :=
          mul_le_mul_of_nonneg_left (ce_sum_interactionWeight_mul_pair_le p) (by positivity)
      _ = (8 * (Fintype.card S : ℝ) ^ 2 * Q₀ * C / (n : ℝ)) * (1 / (n : ℝ)) := by ring
      _ ≤ (8 * (Fintype.card S : ℝ) ^ 2 * Q₀ * C / (n : ℝ)) *
            interactionWeight p₁.1 p₂.1 :=
          mul_le_mul_of_nonneg_left h1n (by positivity)
      _ = 8 * (Fintype.card S : ℝ) ^ 2 * Q₀ * C *
            (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by ring
  have hconv_sum1 : ∑ i : Fin n × S, ∑ j : Fin n × S,
      (C₃ * interactionWeight p₁.1 j.1 * interactionWeight p₂.1 i.1) *
        |M.covTensor (binaryState cfg) i j| ≤
      9 * (Fintype.card S : ℝ) ^ 2 * Q₀ * C₃ * interactionWeight p₁.1 p₂.1 := by
    calc ∑ i : Fin n × S, ∑ j : Fin n × S,
          (C₃ * interactionWeight p₁.1 j.1 * interactionWeight p₂.1 i.1) *
            |M.covTensor (binaryState cfg) i j|
        ≤ ∑ i : Fin n × S, ∑ j : Fin n × S,
            (C₃ * interactionWeight p₁.1 j.1 * interactionWeight p₂.1 i.1) *
              (Q₀ * interactionWeight i.1 j.1) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left
              (M.abs_covTensor_le hM hrBar i.1 j.1 i.2 j.2 (binaryState_mem_simplexHull cfg))
              (mul_nonneg (mul_nonneg hC₃ (interactionWeight_nonneg _ _))
                (interactionWeight_nonneg _ _))
      _ = (Fintype.card S : ℝ) ^ 2 * Q₀ * C₃ *
            ∑ k₁ : Fin n, ∑ k₂ : Fin n,
              interactionWeight k₁ k₂ * interactionWeight p₂.1 k₁ * interactionWeight p₁.1 k₂ := by
          rw [ce_sum_prod2_state_eq (n := n) (S := S)
            (g := fun k₁ k₂ ↦ (C₃ * interactionWeight p₁.1 k₂ * interactionWeight p₂.1 k₁) *
              (Q₀ * interactionWeight k₁ k₂))]
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (Fintype.card S : ℝ) ^ 2 * Q₀ * C₃ * (9 * interactionWeight p₂.1 p₁.1) :=
          mul_le_mul_of_nonneg_left (ce_sum_interactionWeight_conv3_le p₂.1 p₁.1) (by positivity)
      _ = 9 * (Fintype.card S : ℝ) ^ 2 * Q₀ * C₃ * interactionWeight p₁.1 p₂.1 := by
          rw [interactionWeight_comm p₂.1 p₁.1]; ring
  have hconv_sum2 : ∑ i : Fin n × S, ∑ j : Fin n × S,
      (C₃ * interactionWeight p₁.1 i.1 * interactionWeight p₂.1 j.1) *
        |M.covTensor (binaryState cfg) i j| ≤
      9 * (Fintype.card S : ℝ) ^ 2 * Q₀ * C₃ * interactionWeight p₁.1 p₂.1 := by
    calc ∑ i : Fin n × S, ∑ j : Fin n × S,
          (C₃ * interactionWeight p₁.1 i.1 * interactionWeight p₂.1 j.1) *
            |M.covTensor (binaryState cfg) i j|
        ≤ ∑ i : Fin n × S, ∑ j : Fin n × S,
            (C₃ * interactionWeight p₁.1 i.1 * interactionWeight p₂.1 j.1) *
              (Q₀ * interactionWeight i.1 j.1) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left
              (M.abs_covTensor_le hM hrBar i.1 j.1 i.2 j.2 (binaryState_mem_simplexHull cfg))
              (mul_nonneg (mul_nonneg hC₃ (interactionWeight_nonneg _ _))
                (interactionWeight_nonneg _ _))
      _ = (Fintype.card S : ℝ) ^ 2 * Q₀ * C₃ *
            ∑ k₁ : Fin n, ∑ k₂ : Fin n,
              interactionWeight k₁ k₂ * interactionWeight p₁.1 k₁ * interactionWeight p₂.1 k₂ := by
          rw [ce_sum_prod2_state_eq (n := n) (S := S)
            (g := fun k₁ k₂ ↦ (C₃ * interactionWeight p₁.1 k₁ * interactionWeight p₂.1 k₂) *
              (Q₀ * interactionWeight k₁ k₂))]
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (Fintype.card S : ℝ) ^ 2 * Q₀ * C₃ * (9 * interactionWeight p₁.1 p₂.1) :=
          mul_le_mul_of_nonneg_left (ce_sum_interactionWeight_conv3_le p₁.1 p₂.1) (by positivity)
      _ = 9 * (Fintype.card S : ℝ) ^ 2 * Q₀ * C₃ * interactionWeight p₁.1 p₂.1 := by ring
  have hsplit : (∑ i : Fin n × S, ∑ j : Fin n × S,
      Bound i j * |M.covTensor (binaryState cfg) i j|) =
      (∑ i, ∑ j, ((C₁ / (n : ℝ) ^ 2) * (interactionWeight p₁.1 i.1 +
        interactionWeight p₁.1 j.1)) * |M.covTensor (binaryState cfg) i j|) +
      (∑ i, ∑ j, ((C₂ / (n : ℝ) ^ 2) * (interactionWeight p₂.1 i.1 +
        interactionWeight p₂.1 j.1)) * |M.covTensor (binaryState cfg) i j|) +
      (∑ i, ∑ j, (C₃ * interactionWeight p₁.1 j.1 * interactionWeight p₂.1 i.1) *
        |M.covTensor (binaryState cfg) i j|) +
      (∑ i, ∑ j, (C₃ * interactionWeight p₁.1 i.1 * interactionWeight p₂.1 j.1) *
        |M.covTensor (binaryState cfg) i j|) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    dsimp only [Bound]; ring
  refine hrem.trans ?_
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
    (hpair_sum p₁.1 C₁ hC₁) (hpair_sum p₂.1 C₂ hC₂)) hconv_sum1) hconv_sum2)
    (by positivity)).trans_eq ?_
  dsimp only [Q₀, C₁, C₂, C₃, KD0, KD1, KD2, K₁, K₂]
  rw [pairCovCrossKernelRemConst_def, covConstNat_eq]
  ring

private theorem abs_ctmcExpect_crossKernel_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (cfg₀ : Fin n → S) (p₁ p₂ : Fin n × S)
    {t τ : ℝ} (hτ : 0 ≤ τ) (hτt : τ ≤ t) :
    |M.ctmcExpect cfg₀ τ (fun cfg ↦
        M.refinementKernel (binaryState cfg) (t - τ) p₁ *
          (M.meanFieldFlow (binaryState cfg) (t - τ) p₂ -
            M.meanFieldFlow (binaryState cfg₀) t p₂))| ≤
      τ * (pairCovCrossKernelRemConst (Fintype.card S) dMax rBar t *
        (interactionWeight p₁.1 p₂.1 / (n : ℝ))) := by
  have ht : 0 ≤ t := le_trans hτ hτt
  have hx₀ := binaryState_mem_simplexHull cfg₀
  let c₂ := M.meanFieldFlow (binaryState cfg₀) t p₂
  have hc₂0 : 0 ≤ c₂ := M.meanFieldFlow_nonneg hx₀ ht p₂
  have hc₂1 : c₂ ≤ 1 := M.meanFieldFlow_le_one hx₀ ht p₂
  let h : (Fin n × S → ℝ) → ℝ := fun y ↦
    M.refinementKernel y (t - τ) p₁ * (M.meanFieldFlow y (t - τ) p₂ - c₂)
  have hh : ContDiff ℝ ∞ h :=
    (M.contDiff_refinementKernel (t - τ) p₁).mul
      ((M.contDiff_meanFieldFlow_apply (t - τ) p₂).sub contDiff_const)
  have hzero : h (M.meanFieldFlow (binaryState cfg₀) τ) = 0 := by
    dsimp only [h, c₂]
    rw [M.meanFieldFlow_add_cutoff, add_sub_cancel, sub_self, mul_zero]
  have hsub := M.abs_ctmcExpect_sub_le_of_taylorRemainder1 hh cfg₀ hτ
    (C := pairCovCrossKernelRemConst (Fintype.card S) dMax rBar t *
      (interactionWeight p₁.1 p₂.1 / (n : ℝ)))
    fun ν hν cfg ↦
      M.abs_sum_configRate_taylorRemainder1_crossKernel_flow_le hM cfg p₁ p₂ hc₂0 hc₂1
        (sub_nonneg.mpr hτt) (sub_nonneg.mpr hν.2) (sub_le_self t hτ) (by linarith [hν.1])
  rwa [hzero, sub_zero] at hsub

private theorem abs_integral_crossKernel_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (cfg₀ : Fin n → S) (p₁ p₂ : Fin n × S)
    {t : ℝ} (ht : 0 ≤ t) :
    |∫ τ in (0 : ℝ)..t,
        M.ctmcExpect cfg₀ τ (fun cfg ↦
          M.refinementKernel (binaryState cfg) (t - τ) p₁ *
            (M.meanFieldFlow (binaryState cfg) (t - τ) p₂ -
              M.meanFieldFlow (binaryState cfg₀) t p₂))| ≤
      t ^ 2 * pairCovCrossKernelRemConst (Fintype.card S) dMax rBar t *
        (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by
  have hrBar := hM.rBar_nonneg
  let c₂ := M.meanFieldFlow (binaryState cfg₀) t p₂
  have hflow_cont (cfg : Fin n → S) (p : Fin n × S) :
      Continuous (fun τ : ℝ ↦ M.meanFieldFlow (binaryState cfg) (t - τ) p) :=
    (M.contDiff_meanFieldFlow_apply_uncurry p).continuous.comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))
  have hpart2_cont (cfg : Fin n → S) (i j p : Fin n × S) :
      Continuous (fun τ : ℝ ↦
        coordPartial i (coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) p))
          (binaryState cfg)) :=
    (ContDiff.iteratedCoordPartial_fst (is := [i, j])
      (Φ := fun y r ↦ M.meanFieldFlow y r p)
      (M.contDiff_meanFieldFlow_apply_uncurry p)).continuous.comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))
  have hU_cont : Continuous (fun τ : ℝ ↦ M.ctmcExpect cfg₀ τ (fun cfg ↦
      M.refinementKernel (binaryState cfg) (t - τ) p₁ *
        (M.meanFieldFlow (binaryState cfg) (t - τ) p₂ - c₂))) :=
    ce_continuous_ctmcExpect_timeDep M cfg₀ fun cfg ↦ by
      simp_rw [refinementKernel_def]
      exact (ce_continuous_sum_univ fun i ↦ ce_continuous_sum_univ fun j ↦
        continuous_const.mul (hpart2_cont cfg i j p₁)).mul
          ((hflow_cont cfg p₂).sub continuous_const)
  let C : ℝ := pairCovCrossKernelRemConst (Fintype.card S) dMax rBar t *
    (interactionWeight p₁.1 p₂.1 / (n : ℝ))
  have hC : 0 ≤ C := mul_nonneg (pairCovCrossKernelRemConst_nonneg _ _ hrBar t)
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
  calc |∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (fun cfg ↦
          M.refinementKernel (binaryState cfg) (t - τ) p₁ *
            (M.meanFieldFlow (binaryState cfg) (t - τ) p₂ - c₂))|
      ≤ ∫ τ in (0 : ℝ)..t, |M.ctmcExpect cfg₀ τ (fun cfg ↦
          M.refinementKernel (binaryState cfg) (t - τ) p₁ *
            (M.meanFieldFlow (binaryState cfg) (t - τ) p₂ - c₂))| :=
        intervalIntegral.abs_integral_le_integral_abs ht
    _ ≤ ∫ τ in (0 : ℝ)..t, τ * C :=
        intervalIntegral.integral_mono_on ht (hU_cont.abs.intervalIntegrable 0 t)
          ((continuous_id.mul continuous_const).intervalIntegrable 0 t) fun τ hτ ↦
          M.abs_ctmcExpect_crossKernel_le hM cfg₀ p₁ p₂ hτ.1 hτ.2
    _ = (t ^ 2 / 2) * C := hint_id
    _ ≤ t ^ 2 * C := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg t]) hC
    _ = t ^ 2 * pairCovCrossKernelRemConst (Fintype.card S) dMax rBar t *
          (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by dsimp [C]; ring

private theorem abs_sum_configRate_taylorRemainder2_pairCov_le
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg : Fin n → S) (p₁ p₂ : Fin n × S) {c₁ c₂ u t : ℝ}
    (hc₁0 : 0 ≤ c₁) (hc₁1 : c₁ ≤ 1) (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ ≤ 1)
    (hu : 0 ≤ u) (hut : u ≤ t) :
    |∑ cfg' : Fin n → S, M.configRate cfg cfg' *
        taylorRemainder2 (fun y ↦
          (M.meanFieldFlow y u p₁ - c₁) * (M.meanFieldFlow y u p₂ - c₂))
          (binaryState cfg) (binaryState cfg')| ≤
      pairCovTaylorRem2Const (Fintype.card S) dMax rBar t *
        (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by
  have hrBar := hM.rBar_nonneg
  have h1n : 1 / (n : ℝ) ≤ interactionWeight p₁.1 p₂.1 := one_div_le_interactionWeight p₁.1 p₂.1
  let R₀ := thirdMomentConst S dMax rBar
  let K₁ := phiDerivConst1 (Fintype.card S) dMax rBar t
  let K₂ := phiDerivConst2 (Fintype.card S) dMax rBar t
  let K₃ := phiDerivConst3 (Fintype.card S) dMax rBar t
  have hR₀ := thirdMomentConst_nonneg S dMax hrBar
  have hK₁ := phiDerivConst1_nonneg (Fintype.card S) dMax hrBar t
  have hK₂ := phiDerivConst2_nonneg (Fintype.card S) dMax hrBar t
  have hK₃ := phiDerivConst3_nonneg (Fintype.card S) dMax hrBar t
  let A : (Fin n × S → ℝ) → ℝ := fun y ↦ M.meanFieldFlow y u p₁ - c₁
  let B : (Fin n × S → ℝ) → ℝ := fun y ↦ M.meanFieldFlow y u p₂ - c₂
  have hA : ContDiff ℝ ∞ A := (M.contDiff_meanFieldFlow_apply u p₁).sub contDiff_const
  have hB : ContDiff ℝ ∞ B := (M.contDiff_meanFieldFlow_apply u p₂).sub contDiff_const
  let D (i j w : Fin n × S) : ℝ :=
    (K₃ / (n : ℝ) ^ 2) *
        (interactionWeight p₁.1 i.1 + interactionWeight p₁.1 j.1 + interactionWeight p₁.1 w.1) +
      (K₃ / (n : ℝ) ^ 2) *
        (interactionWeight p₂.1 i.1 + interactionWeight p₂.1 j.1 + interactionWeight p₂.1 w.1) +
      ((K₂ / (n : ℝ)) * (interactionWeight p₁.1 j.1 + interactionWeight p₁.1 w.1)) *
        (K₁ * interactionWeight p₂.1 i.1) +
      ((K₂ / (n : ℝ)) * (interactionWeight p₁.1 i.1 + interactionWeight p₁.1 w.1)) *
        (K₁ * interactionWeight p₂.1 j.1) +
      ((K₂ / (n : ℝ)) * (interactionWeight p₁.1 i.1 + interactionWeight p₁.1 j.1)) *
        (K₁ * interactionWeight p₂.1 w.1) +
      (K₁ * interactionWeight p₁.1 w.1) *
        ((K₂ / (n : ℝ)) * (interactionWeight p₂.1 i.1 + interactionWeight p₂.1 j.1)) +
      (K₁ * interactionWeight p₁.1 j.1) *
        ((K₂ / (n : ℝ)) * (interactionWeight p₂.1 i.1 + interactionWeight p₂.1 w.1)) +
      (K₁ * interactionWeight p₁.1 i.1) *
        ((K₂ / (n : ℝ)) * (interactionWeight p₂.1 j.1 + interactionWeight p₂.1 w.1))
  have hD : ∀ y ∈ simplexHull n S, ∀ i j w : Fin n × S,
      |coordPartial i (coordPartial j (coordPartial w (fun z ↦ A z * B z))) y| ≤ D i j w := by
    intro y hy i j w
    rw [ce_coordPartial3_mul2 hA hB i j w y]
    have abs8 (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℝ) :
        |a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈| ≤
          |a₁| + |a₂| + |a₃| + |a₄| + |a₅| + |a₆| + |a₇| + |a₈| := by
      have := abs_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇) a₈
      have := abs_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) a₇
      have := abs_add_le (a₁ + a₂ + a₃ + a₄ + a₅) a₆
      have := abs_add_le (a₁ + a₂ + a₃ + a₄) a₅
      have := abs_add_le (a₁ + a₂ + a₃) a₄
      have := abs_add_le (a₁ + a₂) a₃
      have := abs_add_le a₁ a₂
      linarith
    have hA0 : |A y| ≤ 1 := abs_sub_le_one_of_mem_Icc
      (M.meanFieldFlow_nonneg hy hu p₁) (M.meanFieldFlow_le_one hy hu p₁) hc₁0 hc₁1
    have hB0 : |B y| ≤ 1 := abs_sub_le_one_of_mem_Icc
      (M.meanFieldFlow_nonneg hy hu p₂) (M.meanFieldFlow_le_one hy hu p₂) hc₂0 hc₂1
    have hA1_eq (q : Fin n × S) :
        coordPartial q A = coordPartial q (fun z ↦ M.meanFieldFlow z u p₁) := by
      ext z; have hd := (M.contDiff_meanFieldFlow_apply u p₁).differentiable (by simp) z
      rw [show A = fun z' ↦ M.meanFieldFlow z' u p₁ - c₁ from rfl,
        coordPartial_sub q hd (differentiableAt_const _), coordPartial_const, sub_zero]
    have hB1_eq (q : Fin n × S) :
        coordPartial q B = coordPartial q (fun z ↦ M.meanFieldFlow z u p₂) := by
      ext z; have hd := (M.contDiff_meanFieldFlow_apply u p₂).differentiable (by simp) z
      rw [show B = fun z' ↦ M.meanFieldFlow z' u p₂ - c₂ from rfl,
        coordPartial_sub q hd (differentiableAt_const _), coordPartial_const, sub_zero]
    have hA1 (q : Fin n × S) : |coordPartial q A y| ≤ K₁ * interactionWeight p₁.1 q.1 := by
      rw [hA1_eq]
      exact (M.abs_coordPartial_meanFieldFlow_le hM hrBar hy hu p₁.1 p₁.2 q).trans
        (mul_le_mul_of_nonneg_right (phiDerivConst1_mono (Fintype.card S) dMax hrBar hut)
          (interactionWeight_nonneg _ _))
    have hB1 (q : Fin n × S) : |coordPartial q B y| ≤ K₁ * interactionWeight p₂.1 q.1 := by
      rw [hB1_eq]
      exact (M.abs_coordPartial_meanFieldFlow_le hM hrBar hy hu p₂.1 p₂.2 q).trans
        (mul_le_mul_of_nonneg_right (phiDerivConst1_mono (Fintype.card S) dMax hrBar hut)
          (interactionWeight_nonneg _ _))
    have hA2 (q r : Fin n × S) : |coordPartial q (coordPartial r A) y| ≤
        (K₂ / (n : ℝ)) * (interactionWeight p₁.1 q.1 + interactionWeight p₁.1 r.1) := by
      rw [hA1_eq r]
      exact (M.abs_coordPartial2_meanFieldFlow_le hM hrBar hy hu p₁.1 p₁.2 q r).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (phiDerivConst2_mono (Fintype.card S) dMax hrBar hut) (Nat.cast_nonneg _))
          (add_nonneg (interactionWeight_nonneg _ _) (interactionWeight_nonneg _ _)))
    have hB2 (q r : Fin n × S) : |coordPartial q (coordPartial r B) y| ≤
        (K₂ / (n : ℝ)) * (interactionWeight p₂.1 q.1 + interactionWeight p₂.1 r.1) := by
      rw [hB1_eq r]
      exact (M.abs_coordPartial2_meanFieldFlow_le hM hrBar hy hu p₂.1 p₂.2 q r).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (phiDerivConst2_mono (Fintype.card S) dMax hrBar hut) (Nat.cast_nonneg _))
          (add_nonneg (interactionWeight_nonneg _ _) (interactionWeight_nonneg _ _)))
    have hA3 : |coordPartial i (coordPartial j (coordPartial w A)) y| ≤
        (K₃ / (n : ℝ) ^ 2) *
          (interactionWeight p₁.1 i.1 + interactionWeight p₁.1 j.1 +
            interactionWeight p₁.1 w.1) := by
      rw [hA1_eq w]
      exact (M.abs_coordPartial3_meanFieldFlow_le hM hrBar hy hu p₁.1 p₁.2 i j w).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (phiDerivConst3_mono (Fintype.card S) dMax hrBar hut) (sq_nonneg _))
          (add_nonneg (add_nonneg (interactionWeight_nonneg _ _) (interactionWeight_nonneg _ _))
            (interactionWeight_nonneg _ _)))
    have hB3 : |coordPartial i (coordPartial j (coordPartial w B)) y| ≤
        (K₃ / (n : ℝ) ^ 2) *
          (interactionWeight p₂.1 i.1 + interactionWeight p₂.1 j.1 +
            interactionWeight p₂.1 w.1) := by
      rw [hB1_eq w]
      exact (M.abs_coordPartial3_meanFieldFlow_le hM hrBar hy hu p₂.1 p₂.2 i j w).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (phiDerivConst3_mono (Fintype.card S) dMax hrBar hut) (sq_nonneg _))
          (add_nonneg (add_nonneg (interactionWeight_nonneg _ _) (interactionWeight_nonneg _ _))
            (interactionWeight_nonneg _ _)))
    have m2 {x₁ x₂ y₁ y₂ : ℝ} (h₁ : |x₁| ≤ y₁) (h₂ : |x₂| ≤ y₂) : |x₁ * x₂| ≤ y₁ * y₂ := by
      rw [abs_mul]; exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg x₁).trans h₁)
    refine (abs8 _ _ _ _ _ _ _ _).trans ?_
    have t1 := (m2 hA3 hB0).trans_eq (mul_one _)
    have t2 := m2 (hA2 j w) (hB1 i)
    have t3 := m2 (hA2 i w) (hB1 j)
    have t4 := m2 (hA1 w) (hB2 i j)
    have t5 := m2 (hA2 i j) (hB1 w)
    have t6 := m2 (hA1 j) (hB2 i w)
    have t7 := m2 (hA1 i) (hB2 j w)
    have t8 := (m2 hA0 hB3).trans_eq (one_mul _)
    dsimp only [D]; linarith
  have hrem := M.abs_sum_configRate_taylorRemainder2_le_of_deriv3 (hA.mul hB) cfg hD
  have hterm_mono : ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
      D i j w * |M.thirdMomentTensor (binaryState cfg) i j w| ≤
      ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
        D i j w * (R₀ * tripleInteractionWeight i.1 j.1 w.1) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun w _ ↦
      mul_le_mul_of_nonneg_left (M.abs_thirdMomentTensor_le hM hrBar i.1 j.1 w.1 i.2 j.2 w.2
        (binaryState_mem_simplexHull cfg)) ?_
    have := interactionWeight_nonneg p₁.1 i.1; have := interactionWeight_nonneg p₁.1 j.1
    have := interactionWeight_nonneg p₁.1 w.1; have := interactionWeight_nonneg p₂.1 i.1
    have := interactionWeight_nonneg p₂.1 j.1; have := interactionWeight_nonneg p₂.1 w.1
    dsimp only [D]; positivity
  have hord3 (p : Fin n) : ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
      ((K₃ / (n : ℝ) ^ 2) *
        (interactionWeight p i.1 + interactionWeight p j.1 + interactionWeight p w.1)) *
        (R₀ * tripleInteractionWeight i.1 j.1 w.1) ≤
      126 * (Fintype.card S : ℝ) ^ 3 * R₀ * K₃ * (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by
    rw [ce_sum_prod3_state_eq (n := n) (S := S)
      (g := fun a b c ↦ ((K₃ / (n : ℝ) ^ 2) *
        (interactionWeight p a + interactionWeight p b + interactionWeight p c)) *
        (R₀ * tripleInteractionWeight a b c))]
    have hfac : (Fintype.card S : ℝ) ^ 3 * ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        ((K₃ / (n : ℝ) ^ 2) *
          (interactionWeight p a + interactionWeight p b + interactionWeight p c)) *
          (R₀ * tripleInteractionWeight a b c) =
        ((Fintype.card S : ℝ) ^ 3 * R₀ * (K₃ / (n : ℝ) ^ 2)) *
          ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, tripleInteractionWeight a b c *
            (interactionWeight p a + interactionWeight p b + interactionWeight p c) := by
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac]
    have hb := (mul_le_mul_of_nonneg_left (sum_tripleInteractionWeight_sum3_le p)
      (by positivity : 0 ≤ (Fintype.card S : ℝ) ^ 3 * R₀ * (K₃ / (n : ℝ) ^ 2))).trans_eq
      (by ring : ((Fintype.card S : ℝ) ^ 3 * R₀ * (K₃ / (n : ℝ) ^ 2)) * 126 =
        (126 * (Fintype.card S : ℝ) ^ 3 * R₀ * K₃ / (n : ℝ)) * (1 / (n : ℝ)))
    exact hb.trans ((mul_le_mul_of_nonneg_left h1n (by positivity)).trans_eq (by ring))
  have hm_sum (q₁ q₂ : Fin n) (hq : interactionWeight q₁ q₂ = interactionWeight p₁.1 p₂.1)
      (f : Fin n → Fin n → Fin n → ℝ)
      (hf : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        tripleInteractionWeight a b c * f a b c ≤ 126 * interactionWeight q₁ q₂) :
      ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
        ((K₁ * K₂ / (n : ℝ)) * f i.1 j.1 w.1) * (R₀ * tripleInteractionWeight i.1 j.1 w.1) ≤
      126 * (Fintype.card S : ℝ) ^ 3 * R₀ * K₁ * K₂ *
        (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by
    rw [ce_sum_prod3_state_eq (n := n) (S := S)
      (g := fun a b c ↦ ((K₁ * K₂ / (n : ℝ)) * f a b c) *
        (R₀ * tripleInteractionWeight a b c))]
    have hfac : (Fintype.card S : ℝ) ^ 3 * ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        ((K₁ * K₂ / (n : ℝ)) * f a b c) * (R₀ * tripleInteractionWeight a b c) =
        ((Fintype.card S : ℝ) ^ 3 * R₀ * (K₁ * K₂ / (n : ℝ))) *
          ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, tripleInteractionWeight a b c * f a b c := by
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac]
    exact (mul_le_mul_of_nonneg_left (hf.trans_eq (by rw [hq])) (by positivity)).trans_eq
      (by ring)
  have hm1 := hm_sum p₁.1 p₂.1 rfl
    (fun a b c ↦ (interactionWeight p₁.1 b + interactionWeight p₁.1 c) *
      interactionWeight p₂.1 a)
    (by simpa only [mul_assoc] using ce_sum_triple_ord2_ord1_fst_le p₁.1 p₂.1)
  have hm2 := hm_sum p₁.1 p₂.1 rfl
    (fun a b c ↦ (interactionWeight p₁.1 a + interactionWeight p₁.1 c) *
      interactionWeight p₂.1 b)
    (by simpa only [mul_assoc] using ce_sum_triple_ord2_ord1_mid_le p₁.1 p₂.1)
  have hm3 := hm_sum p₁.1 p₂.1 rfl
    (fun a b c ↦ (interactionWeight p₁.1 a + interactionWeight p₁.1 b) *
      interactionWeight p₂.1 c)
    (by simpa only [mul_assoc] using ce_sum_triple_ord2_ord1_le p₁.1 p₂.1)
  have hm4 := hm_sum p₂.1 p₁.1 (interactionWeight_comm p₂.1 p₁.1)
    (fun a b c ↦ (interactionWeight p₂.1 a + interactionWeight p₂.1 b) *
      interactionWeight p₁.1 c)
    (by simpa only [mul_assoc] using ce_sum_triple_ord2_ord1_le p₂.1 p₁.1)
  have hm5 := hm_sum p₂.1 p₁.1 (interactionWeight_comm p₂.1 p₁.1)
    (fun a b c ↦ (interactionWeight p₂.1 a + interactionWeight p₂.1 c) *
      interactionWeight p₁.1 b)
    (by simpa only [mul_assoc] using ce_sum_triple_ord2_ord1_mid_le p₂.1 p₁.1)
  have hm6 := hm_sum p₂.1 p₁.1 (interactionWeight_comm p₂.1 p₁.1)
    (fun a b c ↦ (interactionWeight p₂.1 b + interactionWeight p₂.1 c) *
      interactionWeight p₁.1 a)
    (by simpa only [mul_assoc] using ce_sum_triple_ord2_ord1_fst_le p₂.1 p₁.1)
  have hsplit : (∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
      D i j w * (R₀ * tripleInteractionWeight i.1 j.1 w.1)) =
      (∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
        ((K₃ / (n : ℝ) ^ 2) * (interactionWeight p₁.1 i.1 +
          interactionWeight p₁.1 j.1 + interactionWeight p₁.1 w.1)) *
        (R₀ * tripleInteractionWeight i.1 j.1 w.1)) +
      (∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
        ((K₃ / (n : ℝ) ^ 2) * (interactionWeight p₂.1 i.1 +
          interactionWeight p₂.1 j.1 + interactionWeight p₂.1 w.1)) *
        (R₀ * tripleInteractionWeight i.1 j.1 w.1)) +
      (∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
        ((K₁ * K₂ / (n : ℝ)) * (interactionWeight p₁.1 j.1 +
          interactionWeight p₁.1 w.1) * interactionWeight p₂.1 i.1) *
        (R₀ * tripleInteractionWeight i.1 j.1 w.1)) +
      (∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
        ((K₁ * K₂ / (n : ℝ)) * (interactionWeight p₁.1 i.1 +
          interactionWeight p₁.1 w.1) * interactionWeight p₂.1 j.1) *
        (R₀ * tripleInteractionWeight i.1 j.1 w.1)) +
      (∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
        ((K₁ * K₂ / (n : ℝ)) * (interactionWeight p₁.1 i.1 +
          interactionWeight p₁.1 j.1) * interactionWeight p₂.1 w.1) *
        (R₀ * tripleInteractionWeight i.1 j.1 w.1)) +
      (∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
        ((K₁ * K₂ / (n : ℝ)) * (interactionWeight p₂.1 i.1 +
          interactionWeight p₂.1 j.1) * interactionWeight p₁.1 w.1) *
        (R₀ * tripleInteractionWeight i.1 j.1 w.1)) +
      (∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
        ((K₁ * K₂ / (n : ℝ)) * (interactionWeight p₂.1 i.1 +
          interactionWeight p₂.1 w.1) * interactionWeight p₁.1 j.1) *
        (R₀ * tripleInteractionWeight i.1 j.1 w.1)) +
      (∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
        ((K₁ * K₂ / (n : ℝ)) * (interactionWeight p₂.1 j.1 +
          interactionWeight p₂.1 w.1) * interactionWeight p₁.1 i.1) *
        (R₀ * tripleInteractionWeight i.1 j.1 w.1)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ ?_
    dsimp only [D]; ring
  have h1 := hord3 p₁.1
  have h2 := hord3 p₂.1
  have hsum_le : ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
      D i j w * (R₀ * tripleInteractionWeight i.1 j.1 w.1) ≤
      (2 * (126 * (Fintype.card S : ℝ) ^ 3 * R₀ * K₃) +
       6 * (126 * (Fintype.card S : ℝ) ^ 3 * R₀ * K₁ * K₂)) *
        (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by
    rw [hsplit]
    have h6 : ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
          ((K₁ * K₂ / (n : ℝ)) * (interactionWeight p₁.1 j.1 +
            interactionWeight p₁.1 w.1) * interactionWeight p₂.1 i.1) *
          (R₀ * tripleInteractionWeight i.1 j.1 w.1) ≤
        126 * (Fintype.card S : ℝ) ^ 3 * R₀ * K₁ * K₂ *
          (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by simpa only [mul_assoc] using hm1
    have h7 : ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
          ((K₁ * K₂ / (n : ℝ)) * (interactionWeight p₁.1 i.1 +
            interactionWeight p₁.1 w.1) * interactionWeight p₂.1 j.1) *
          (R₀ * tripleInteractionWeight i.1 j.1 w.1) ≤
        126 * (Fintype.card S : ℝ) ^ 3 * R₀ * K₁ * K₂ *
          (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by simpa only [mul_assoc] using hm2
    have h8 : ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
          ((K₁ * K₂ / (n : ℝ)) * (interactionWeight p₁.1 i.1 +
            interactionWeight p₁.1 j.1) * interactionWeight p₂.1 w.1) *
          (R₀ * tripleInteractionWeight i.1 j.1 w.1) ≤
        126 * (Fintype.card S : ℝ) ^ 3 * R₀ * K₁ * K₂ *
          (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by simpa only [mul_assoc] using hm3
    have h9 : ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
          ((K₁ * K₂ / (n : ℝ)) * (interactionWeight p₂.1 i.1 +
            interactionWeight p₂.1 j.1) * interactionWeight p₁.1 w.1) *
          (R₀ * tripleInteractionWeight i.1 j.1 w.1) ≤
        126 * (Fintype.card S : ℝ) ^ 3 * R₀ * K₁ * K₂ *
          (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by simpa only [mul_assoc] using hm4
    have h10 : ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
          ((K₁ * K₂ / (n : ℝ)) * (interactionWeight p₂.1 i.1 +
            interactionWeight p₂.1 w.1) * interactionWeight p₁.1 j.1) *
          (R₀ * tripleInteractionWeight i.1 j.1 w.1) ≤
        126 * (Fintype.card S : ℝ) ^ 3 * R₀ * K₁ * K₂ *
          (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by simpa only [mul_assoc] using hm5
    have h11 : ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
          ((K₁ * K₂ / (n : ℝ)) * (interactionWeight p₂.1 j.1 +
            interactionWeight p₂.1 w.1) * interactionWeight p₁.1 i.1) *
          (R₀ * tripleInteractionWeight i.1 j.1 w.1) ≤
        126 * (Fintype.card S : ℝ) ^ 3 * R₀ * K₁ * K₂ *
          (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by simpa only [mul_assoc] using hm6
    linarith
  refine hrem.trans ((mul_le_mul_of_nonneg_left (hterm_mono.trans hsum_le)
    (by positivity)).trans_eq ?_)
  dsimp only [R₀, K₁, K₂, K₃]
  rw [thirdMomentConst_def, pairCovTaylorRem2Const_def]; ring

private theorem ce_sum_configRate_linear_eq_drift (M : HeterogeneousPopulation n S dMax)
    (g : (Fin n × S → ℝ) → ℝ) (cfg : Fin n → S) :
    (∑ cfg' : Fin n → S, M.configRate cfg cfg' *
        ∑ j : Fin n × S, coordPartial j g (binaryState cfg) *
          (binaryState cfg' j - binaryState cfg j)) =
      ∑ j : Fin n × S, coordPartial j g (binaryState cfg) * M.drift (binaryState cfg) j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← M.jumpGenerator_coord_eq_drift cfg j, jumpGenerator_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun cfg' _ ↦ by ring

private theorem ce_sum_configRate_sub_drift_eq_quad_add_taylorRemainder2
    (M : HeterogeneousPopulation n S dMax) {g : (Fin n × S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (cfg : Fin n → S) :
    (∑ cfg' : Fin n → S, M.configRate cfg cfg' * (g (binaryState cfg') - g (binaryState cfg))) -
        (∑ j : Fin n × S, coordPartial j g (binaryState cfg) * M.drift (binaryState cfg) j) =
      (1 / 2 : ℝ) * (∑ i : Fin n × S, ∑ j : Fin n × S,
        M.covTensor (binaryState cfg) i j * coordPartial i (coordPartial j g) (binaryState cfg)) +
      ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
        taylorRemainder2 g (binaryState cfg) (binaryState cfg') := by
  simp_rw [sub_eq_sum_coordPartial_add_taylorRemainder2 hg (binaryState cfg), mul_add,
    Finset.sum_add_distrib, ce_sum_configRate_linear_eq_drift M g cfg]
  have hquad : (∑ cfg' : Fin n → S, M.configRate cfg cfg' * ((1 / 2 : ℝ) *
        ∑ i : Fin n × S, ∑ j : Fin n × S, coordPartial i (coordPartial j g) (binaryState cfg) *
          (binaryState cfg' i - binaryState cfg i) * (binaryState cfg' j - binaryState cfg j))) =
      (1 / 2 : ℝ) * ∑ i : Fin n × S, ∑ j : Fin n × S,
        M.covTensor (binaryState cfg) i j *
          coordPartial i (coordPartial j g) (binaryState cfg) := by
    simp_rw [← mul_assoc, mul_comm (M.configRate cfg _) (1 / 2 : ℝ), mul_assoc, ← Finset.mul_sum]
    congr 1; simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← M.sum_configRate_mul_sq_eq_covTensor cfg i j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun cfg' _ ↦ by ring
  rw [hquad]; ring

private theorem continuous_ctmcExpect_taylorRemainder2_pairCov
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t c₁ c₂ : ℝ)
    (p₁ p₂ : Fin n × S) :
    Continuous (fun τ : ℝ ↦ M.ctmcExpect cfg₀ τ (fun cfg ↦
      ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
        taylorRemainder2 (fun y ↦
          (M.meanFieldFlow y (t - τ) p₁ - c₁) * (M.meanFieldFlow y (t - τ) p₂ - c₂))
          (binaryState cfg) (binaryState cfg'))) := by
  have hh_joint : ContDiff ℝ ∞ (fun q : (Fin n × S → ℝ) × ℝ ↦
      (M.meanFieldFlow q.1 q.2 p₁ - c₁) * (M.meanFieldFlow q.1 q.2 p₂ - c₂)) :=
    ((M.contDiff_meanFieldFlow_apply_uncurry p₁).sub contDiff_const).mul
      ((M.contDiff_meanFieldFlow_apply_uncurry p₂).sub contDiff_const)
  have hflow_cont (cfg : Fin n → S) (p : Fin n × S) :
      Continuous (fun τ : ℝ ↦ M.meanFieldFlow (binaryState cfg) (t - τ) p) :=
    (M.contDiff_meanFieldFlow_apply_uncurry p).continuous.comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))
  have hgen_cont (cfg : Fin n → S) : Continuous (fun τ : ℝ ↦
      ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
        ((M.meanFieldFlow (binaryState cfg') (t - τ) p₁ - c₁) *
           (M.meanFieldFlow (binaryState cfg') (t - τ) p₂ - c₂) -
         (M.meanFieldFlow (binaryState cfg) (t - τ) p₁ - c₁) *
           (M.meanFieldFlow (binaryState cfg) (t - τ) p₂ - c₂))) :=
    ce_continuous_sum_univ fun cfg' ↦ continuous_const.mul
      ((((hflow_cont cfg' p₁).sub continuous_const).mul
        ((hflow_cont cfg' p₂).sub continuous_const)).sub
        (((hflow_cont cfg p₁).sub continuous_const).mul
          ((hflow_cont cfg p₂).sub continuous_const)))
  have hdr_cont (cfg : Fin n → S) : Continuous (fun τ : ℝ ↦
      ∑ j : Fin n × S, coordPartial j (fun y ↦
        (M.meanFieldFlow y (t - τ) p₁ - c₁) * (M.meanFieldFlow y (t - τ) p₂ - c₂))
          (binaryState cfg) * M.drift (binaryState cfg) j) :=
    ce_continuous_sum_univ fun j ↦
      ((ContDiff.coordPartial_fst
          (Φ := fun y r ↦ (M.meanFieldFlow y r p₁ - c₁) * (M.meanFieldFlow y r p₂ - c₂))
          hh_joint).continuous.comp
        (continuous_const.prodMk (continuous_const.sub continuous_id))).mul continuous_const
  have hquad_cont (cfg : Fin n → S) : Continuous (fun τ : ℝ ↦
      ∑ i : Fin n × S, ∑ j : Fin n × S,
        M.covTensor (binaryState cfg) i j *
          coordPartial i (coordPartial j (fun y ↦
            (M.meanFieldFlow y (t - τ) p₁ - c₁) * (M.meanFieldFlow y (t - τ) p₂ - c₂)))
            (binaryState cfg)) :=
    ce_continuous_sum_univ fun i ↦ ce_continuous_sum_univ fun j ↦ continuous_const.mul
      ((ContDiff.iteratedCoordPartial_fst (is := [i, j])
          (Φ := fun y r ↦ (M.meanFieldFlow y r p₁ - c₁) * (M.meanFieldFlow y r p₂ - c₂))
          hh_joint).continuous.comp
        (continuous_const.prodMk (continuous_const.sub continuous_id)))
  refine ce_continuous_ctmcExpect_timeDep M cfg₀ fun cfg ↦
    ((hgen_cont cfg).sub (hdr_cont cfg) |>.sub ((hquad_cont cfg).const_mul (1 / 2 : ℝ))).congr
      fun τ ↦ ?_
  have hgτ : ContDiff ℝ ∞ (fun y ↦
      (M.meanFieldFlow y (t - τ) p₁ - c₁) * (M.meanFieldFlow y (t - τ) p₂ - c₂)) :=
    ((M.contDiff_meanFieldFlow_apply (t - τ) p₁).sub contDiff_const).mul
      ((M.contDiff_meanFieldFlow_apply (t - τ) p₂).sub contDiff_const)
  dsimp only [Pi.sub_apply]
  linarith [ce_sum_configRate_sub_drift_eq_quad_add_taylorRemainder2 M hgτ cfg]

private theorem abs_integral_ctmcExpect_taylorRemainder2_pairCov_le
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg₀ : Fin n → S) (p₁ p₂ : Fin n × S) {t : ℝ} (ht : 0 ≤ t) :
    |∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (fun cfg ↦
        ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
          taylorRemainder2 (fun y ↦
            (M.meanFieldFlow y (t - τ) p₁ - M.meanFieldFlow (binaryState cfg₀) t p₁) *
              (M.meanFieldFlow y (t - τ) p₂ - M.meanFieldFlow (binaryState cfg₀) t p₂))
            (binaryState cfg) (binaryState cfg'))| ≤
      t * pairCovTaylorRem2Const (Fintype.card S) dMax rBar t *
        (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by
  have hx₀ := binaryState_mem_simplexHull cfg₀
  let c₁ := M.meanFieldFlow (binaryState cfg₀) t p₁
  let c₂ := M.meanFieldFlow (binaryState cfg₀) t p₂
  have hc₁0 : 0 ≤ c₁ := M.meanFieldFlow_nonneg hx₀ ht p₁
  have hc₁1 : c₁ ≤ 1 := M.meanFieldFlow_le_one hx₀ ht p₁
  have hc₂0 : 0 ≤ c₂ := M.meanFieldFlow_nonneg hx₀ ht p₂
  have hc₂1 : c₂ ≤ 1 := M.meanFieldFlow_le_one hx₀ ht p₂
  have hcont := M.continuous_ctmcExpect_taylorRemainder2_pairCov cfg₀ t c₁ c₂ p₁ p₂
  let C : ℝ := pairCovTaylorRem2Const (Fintype.card S) dMax rBar t *
    (interactionWeight p₁.1 p₂.1 / (n : ℝ))
  calc |∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (fun cfg ↦
          ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
            taylorRemainder2 (fun y ↦
              (M.meanFieldFlow y (t - τ) p₁ - c₁) * (M.meanFieldFlow y (t - τ) p₂ - c₂))
              (binaryState cfg) (binaryState cfg'))|
      ≤ ∫ τ in (0 : ℝ)..t, |M.ctmcExpect cfg₀ τ (fun cfg ↦
          ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
            taylorRemainder2 (fun y ↦
              (M.meanFieldFlow y (t - τ) p₁ - c₁) * (M.meanFieldFlow y (t - τ) p₂ - c₂))
              (binaryState cfg) (binaryState cfg'))| :=
        intervalIntegral.abs_integral_le_integral_abs ht
    _ ≤ ∫ _τ in (0 : ℝ)..t, C :=
        intervalIntegral.integral_mono_on ht (hcont.abs.intervalIntegrable 0 t)
          intervalIntegrable_const fun τ hτ ↦ M.abs_ctmcExpect_le cfg₀ hτ.1 fun cfg ↦
            M.abs_sum_configRate_taylorRemainder2_pairCov_le hM cfg p₁ p₂ hc₁0 hc₁1 hc₂0 hc₂1
              (sub_nonneg.mpr hτ.2) (sub_le_self t hτ.1)
    _ = t * pairCovTaylorRem2Const (Fintype.card S) dMax rBar t *
          (interactionWeight p₁.1 p₂.1 / (n : ℝ)) := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        dsimp [C]; ring

end CrossAndRemainderBounds

section MainCovarianceExpansion

variable {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

/-- Unified Appendix C.2 (`\label{apx:cache_adaptation2}`, `draft.tex:1187–1193`) covariance
expansion bound: under `M.IsRateBounded rBar`, for all `cfg₀`, `(k₁, s₁)`, `(k₂, s₂)`, and
`0 ≤ t`,
$\left|\mathbb{E}[(X_{(k_1, s_1)}(t) - \phi_{(k_1, s_1)}(\mathbf{x}_0, t))
(X_{(k_2, s_2)}(t) - \phi_{(k_2, s_2)}(\mathbf{x}_0, t))] -
w_{(k_1, s_1), (k_2, s_2)}(\mathbf{x}_0, t)\right| \le
\mathrm{pairCovErrorConst}(|\mathcal{S}|, d_{\max}, \bar{r}, t) \cdot
\frac{c^{k_1}_{k_2}}{n}$. -/
theorem abs_centeredPairCov_sub_refinementW_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (cfg₀ : Fin n → S) {t : ℝ} (ht : 0 ≤ t)
    (k₁ k₂ : Fin n) (s₁ s₂ : S) :
    |M.centeredPairCov cfg₀ t (k₁, s₁) (k₂, s₂) -
        M.refinementW (binaryState cfg₀) t (k₁, s₁) (k₂, s₂)| ≤
      pairCovErrorConst (Fintype.card S) dMax rBar t * (interactionWeight k₁ k₂ / (n : ℝ)) := by
  have abs4 (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
    have := abs_add_le (a + b + c) d; have := abs_add_le (a + b) c
    have := abs_add_le a b; linarith
  rw [M.centeredPairCov_sub_refinementW_eq cfg₀ ht (k₁, s₁) (k₂, s₂)]
  have h1 := M.abs_integral_refinementWKernel_sub_le hM cfg₀ (k₁, s₁) (k₂, s₂) ht
  have h2 := M.abs_integral_crossKernel_le hM cfg₀ (k₁, s₁) (k₂, s₂) ht
  have h3_raw := M.abs_integral_crossKernel_le hM cfg₀ (k₂, s₂) (k₁, s₁) ht
  have h3 : |(1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (fun cfg ↦
        (M.meanFieldFlow (binaryState cfg) (t - τ) (k₁, s₁) -
          M.meanFieldFlow (binaryState cfg₀) t (k₁, s₁)) *
          M.refinementKernel (binaryState cfg) (t - τ) (k₂, s₂))| ≤
      (1 / 2 : ℝ) * (t ^ 2 * pairCovCrossKernelRemConst (Fintype.card S) dMax rBar t *
        (interactionWeight k₁ k₂ / (n : ℝ))) := by
    have hmul (τ : ℝ) : (fun cfg ↦ (M.meanFieldFlow (binaryState cfg) (t - τ) (k₁, s₁) -
          M.meanFieldFlow (binaryState cfg₀) t (k₁, s₁)) *
          M.refinementKernel (binaryState cfg) (t - τ) (k₂, s₂)) =
        fun cfg ↦ M.refinementKernel (binaryState cfg) (t - τ) (k₂, s₂) *
          (M.meanFieldFlow (binaryState cfg) (t - τ) (k₁, s₁) -
            M.meanFieldFlow (binaryState cfg₀) t (k₁, s₁)) := by
      ext cfg; ring
    have heq : (∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (fun cfg ↦
        (M.meanFieldFlow (binaryState cfg) (t - τ) (k₁, s₁) -
          M.meanFieldFlow (binaryState cfg₀) t (k₁, s₁)) *
          M.refinementKernel (binaryState cfg) (t - τ) (k₂, s₂))) =
        ∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (fun cfg ↦
          M.refinementKernel (binaryState cfg) (t - τ) (k₂, s₂) *
            (M.meanFieldFlow (binaryState cfg) (t - τ) (k₁, s₁) -
              M.meanFieldFlow (binaryState cfg₀) t (k₁, s₁))) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ congrArg (M.ctmcExpect cfg₀ τ) (hmul τ)
    rw [heq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), interactionWeight_comm k₁ k₂]
    exact mul_le_mul_of_nonneg_left h3_raw (by positivity)
  have h2' : |(1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (fun cfg ↦
        M.refinementKernel (binaryState cfg) (t - τ) (k₁, s₁) *
          (M.meanFieldFlow (binaryState cfg) (t - τ) (k₂, s₂) -
            M.meanFieldFlow (binaryState cfg₀) t (k₂, s₂)))| ≤
      (1 / 2 : ℝ) * (t ^ 2 * pairCovCrossKernelRemConst (Fintype.card S) dMax rBar t *
        (interactionWeight k₁ k₂ / (n : ℝ))) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 := M.abs_integral_ctmcExpect_taylorRemainder2_pairCov_le hM cfg₀ (k₁, s₁) (k₂, s₂) ht
  refine (abs4 _ _ _ _).trans ((add_le_add (add_le_add (add_le_add h1 h2') h3) h4).trans_eq ?_)
  rw [pairCovErrorConst_def, max_eq_left ht]; ring

/-- Diagonal $O(1/n)$ covariance expansion bound (`k₁ = k₂`, Appendix C.2, `draft.tex:1189`). -/
theorem abs_centeredPairCov_sub_refinementW_diag_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (cfg₀ : Fin n → S) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin n) (s₁ s₂ : S) :
    |M.centeredPairCov cfg₀ t (k, s₁) (k, s₂) -
        M.refinementW (binaryState cfg₀) t (k, s₁) (k, s₂)| ≤
      pairCovErrorConst (Fintype.card S) dMax rBar t / (n : ℝ) := by
  have h := M.abs_centeredPairCov_sub_refinementW_le hM cfg₀ ht k k s₁ s₂
  rw [interactionWeight_self] at h
  exact h.trans_eq (by ring)

/-- Off-diagonal $O(1/n^2)$ covariance expansion bound (`k₁ ≠ k₂`, Appendix C.2,
`draft.tex:1190`). -/
theorem abs_centeredPairCov_sub_refinementW_ne_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (cfg₀ : Fin n → S) {t : ℝ} (ht : 0 ≤ t)
    {k₁ k₂ : Fin n} (hk : k₁ ≠ k₂) (s₁ s₂ : S) :
    |M.centeredPairCov cfg₀ t (k₁, s₁) (k₂, s₂) -
        M.refinementW (binaryState cfg₀) t (k₁, s₁) (k₂, s₂)| ≤
      pairCovErrorConst (Fintype.card S) dMax rBar t / (n : ℝ) ^ 2 := by
  have h := M.abs_centeredPairCov_sub_refinementW_le hM cfg₀ ht k₁ k₂ s₁ s₂
  rw [interactionWeight_of_ne hk] at h
  exact h.trans_eq (by ring)

end MainCovarianceExpansion

end HeterogeneousPopulation

end Papers.arxiv_2111_01594
