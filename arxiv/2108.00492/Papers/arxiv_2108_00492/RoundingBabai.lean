module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinming Wen, Xiao Wen Chang, "On the
   Success Probability of Three Detectors for the Box-Constrained Integer Linear Model",
   arXiv:2108.00492 (v1), https://arxiv.org/abs/2108.00492. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md. -/
public import Papers.arxiv_2108_00492.GaussianInequality
public import Papers.arxiv_2108_00492.SuccessProb
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Success Probabilities of the Box-Constrained Rounding and Babai Detectors

This module formalizes Section II-B (`\label{ss:PBR}`), Section II-C, Section III-A, Appendix A
(`\label{ss:pfPBRR}`), and Appendix F (`\label{ss:PBRPBB}`) of Jinming Wen and Xiao-Wen Chang,
*"On the Success Probability of Three Detectors for the Box-Constrained Integer Linear Model"*
(`arXiv:2108.00492v1`).

## Main declarations

* `Papers.arxiv_2108_00492.det_pos_of_blockTriangular`,
  `Papers.arxiv_2108_00492.isUnit_det_of_blockTriangular`,
  `Papers.arxiv_2108_00492.setIntegral_preimage_mulVec_inv`,
  `Papers.arxiv_2108_00492.scaledBoxRoundingInterval`, `Papers.arxiv_2108_00492.boxWeightAlpha`,
  `Papers.arxiv_2108_00492.boxWeightBeta`,
  `Papers.arxiv_2108_00492.sum_bilsFinbox_setIntegral_scaledBoxRoundingInterval_eq`,
  `Papers.arxiv_2108_00492.mul_setIntegral_symmChoiceInterval_exp_eq`: change of variables and
  scaled box-averaging API.
* `Papers.arxiv_2108_00492.detBoxRoundingSuccessProb_eq_integral`,
  `Papers.arxiv_2108_00492.ordRoundingSuccessProb_eq_integral`,
  `Papers.arxiv_2108_00492.ordRoundingSuccessProb_le_detBoxRoundingSuccessProb`,
  `Papers.arxiv_2108_00492.detBoxRoundingSuccessProb_eq_ordRoundingSuccessProb_iff`,
  `Papers.arxiv_2108_00492.randBoxRoundingSuccessProb_eq_sum_detBoxRoundingSuccessProb`,
  `Papers.arxiv_2108_00492.randBoxRoundingSuccessProb_eq_sum_choice_integral`,
  `Papers.arxiv_2108_00492.ordRoundingSuccessProb_lt_randBoxRoundingSuccessProb`,
  `Papers.arxiv_2108_00492.tendsto_randBoxRoundingSuccessProb_ordRoundingSuccessProb`: Section
  II-B (Theorems 1–2, Corollaries 1–2) and Appendix A.
* `Papers.arxiv_2108_00492.babaiCoordSuccessProb`,
  `Papers.arxiv_2108_00492.detBoxBabaiSuccessProb_eq_prod`,
  `Papers.arxiv_2108_00492.ordBabaiSuccessProb_eq_prod`,
  `Papers.arxiv_2108_00492.ordBabaiSuccessProb_le_detBoxBabaiSuccessProb`,
  `Papers.arxiv_2108_00492.detBoxBabaiSuccessProb_le_prod_half_one_add_phiSigma`,
  `Papers.arxiv_2108_00492.detBoxBabaiSuccessProb_eq_ordBabaiSuccessProb_iff`,
  `Papers.arxiv_2108_00492.detBoxBabaiSuccessProb_eq_prod_half_one_add_phiSigma_iff`,
  `Papers.arxiv_2108_00492.randBoxBabaiSuccessProb_eq_prod`,
  `Papers.arxiv_2108_00492.ordBabaiSuccessProb_lt_randBoxBabaiSuccessProb`,
  `Papers.arxiv_2108_00492.tendsto_randBoxBabaiSuccessProb_ordBabaiSuccessProb`: Section II-C
  (Theorems 3–4, Corollary 3).
* `Papers.arxiv_2108_00492.ordRoundingSuccessProb_le_ordBabaiSuccessProb`,
  `Papers.arxiv_2108_00492.detBoxRoundingSuccessProb_le_detBoxBabaiSuccessProb_of_interior`,
  `Papers.arxiv_2108_00492.randBoxRoundingSuccessProb_le_randBoxBabaiSuccessProb`: Section III-A
  and Theorem 9 (`\label{t:PBRPBB}`, Appendix F).
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real Matrix
open scoped Topology ENNReal NNReal
namespace Papers.arxiv_2108_00492

/-- Local typeclass helper so `gaussianReal μ ⟨r, hr⟩` is recognized as a probability measure. -/
local instance instIsProbabilityMeasureGaussianRealSubtype (μ : ℝ) (r : ℝ) (hr : 0 ≤ r) :
    IsProbabilityMeasure (gaussianReal μ ⟨r, hr⟩) := instIsProbabilityMeasureGaussianReal μ (⟨r, hr⟩
    : ℝ≥0)

/-! ### 1. Matrix change of variables and scaled box-averaging API -/

/-- The determinant of an upper triangular matrix `R` with positive diagonal entries is positive. -/
theorem det_pos_of_blockTriangular {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.BlockTriangular
    id) (hR_pos : ∀ i, 0 < R i i) : 0 < R.det := by
  rw [Matrix.det_of_isUpperTriangular hR]; exact Finset.prod_pos fun i _ => hR_pos i
/-- The determinant of an upper triangular matrix `R` with positive diagonal entries is a unit. -/
theorem isUnit_det_of_blockTriangular {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.BlockTriangular
    id) (hR_pos : ∀ i, 0 < R i i) : IsUnit R.det := (det_pos_of_blockTriangular hR
    hR_pos).ne'.isUnit
/-- Linear change of variables `v = M *ᵥ ξ` (`ξ = M⁻¹ *ᵥ v`) for `0 < M.det`. -/
theorem setIntegral_preimage_mulVec_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : 0 < M.det) (S :
    Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ) : (∫ v in {v : Fin n → ℝ | M⁻¹ *ᵥ v ∈ S}, g v) = M.det *
    ∫ ξ in S, g (M *ᵥ ξ) := by
  have hunit : IsUnit M.det := hM.ne'.isUnit; let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    { toFun := toLin' M⁻¹, invFun := toLin' M,
      left_inv := fun v => by
        change M *ᵥ (M⁻¹ *ᵥ v) = v; rw [mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, one_mulVec]
      right_inv := fun ξ => by
        change M⁻¹ *ᵥ (M *ᵥ ξ) = ξ; rw [mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, one_mulVec]
      measurable_toFun := (LinearMap.continuous_on_pi (toLin' M⁻¹)).measurable
      measurable_invFun := (LinearMap.continuous_on_pi (toLin' M)).measurable }
  have hdet_inv : M⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hM.ne'
  have hmap : Measure.map e (volume : Measure (Fin n → ℝ)) = ENNReal.ofReal M.det • (volume :
    Measure (Fin n → ℝ)) := by
    change Measure.map (toLin' M⁻¹) volume = _
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_inv, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', inv_inv, abs_of_pos hM]
  have hchg := setIntegral_map_equiv (μ := (volume : Measure (Fin n → ℝ))) e (fun ξ => g (M *ᵥ ξ)) S
  rw [hmap, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hM.le, smul_eq_mul]
    at hchg
  rw [hchg]; refine integral_congr_ae (ae_of_all _ fun v => ?_)
  change g v = g (e.symm (e v)); rw [e.symm_apply_apply]
/-- Scaled coordinate rounding interval (`\eqref{e:I}` and `\eqref{e:Ihbxi}`). -/
def scaledBoxRoundingInterval {n : ℕ} (ℓ u xhat : Fin n → ℤ) (a : Fin n → ℝ) (i : Fin n) : Set ℝ :=
    if xhat i = ℓ i then Iic (a i) else if xhat i = u i then Ioi (-a i) else Ioc (-a i) (a i)
theorem scaledBoxRoundingInterval_def {n : ℕ} (ℓ u xhat : Fin n → ℤ) (a : Fin n → ℝ) (i : Fin n) :
    scaledBoxRoundingInterval ℓ u xhat a i = if xhat i = ℓ i then Iic (a i) else if xhat i = u i
    then Ioi (-a i) else Ioc (-a i) (a i) := rfl
/-- At radius `1 / 2`, `scaledBoxRoundingInterval` coincides with `boxRoundingInterval`. -/
theorem scaledBoxRoundingInterval_half {n : ℕ} (ℓ u xhat : Fin n → ℤ) :
    scaledBoxRoundingInterval ℓ u xhat (fun _ => 1 / 2) = boxRoundingInterval ℓ u xhat := by
  ext i t; rw [scaledBoxRoundingInterval_def, boxRoundingInterval_def, neg_div]
/-- Every scaled coordinate interval `scaledBoxRoundingInterval ℓ u xhat a i` is measurable. -/
theorem measurableSet_scaledBoxRoundingInterval {n : ℕ} (ℓ u xhat : Fin n → ℤ) (a : Fin n → ℝ) (i :
    Fin n) : MeasurableSet (scaledBoxRoundingInterval ℓ u xhat a i) := by
  rw [scaledBoxRoundingInterval_def]; split_ifs
  exacts [measurableSet_Iic, measurableSet_Ioi, measurableSet_Ioc]
/-- Coordinate weight `\alpha_i = 1 / (u_i - \ell_i + 1)` from `\eqref{e:alphabeta}`. -/
def boxWeightAlpha {n : ℕ} (ℓ u : Fin n → ℤ) (i : Fin n) : ℝ := 1 / ((u i - ℓ i + 1 : ℤ) : ℝ)
theorem boxWeightAlpha_def {n : ℕ} (ℓ u : Fin n → ℤ) (i : Fin n) : boxWeightAlpha ℓ u i = 1 / ((u i
    - ℓ i + 1 : ℤ) : ℝ) := rfl
/-- Coordinate weight `\beta_i = (u_i - \ell_i) / (u_i - \ell_i + 1)` from `\eqref{e:alphabeta}`. -/
def boxWeightBeta {n : ℕ} (ℓ u : Fin n → ℤ) (i : Fin n) : ℝ := ((u i - ℓ i : ℤ) : ℝ) / ((u i - ℓ i +
    1 : ℤ) : ℝ)
theorem boxWeightBeta_def {n : ℕ} (ℓ u : Fin n → ℤ) (i : Fin n) : boxWeightBeta ℓ u i = ((u i - ℓ i
    : ℤ) : ℝ) / ((u i - ℓ i + 1 : ℤ) : ℝ) := rfl
/-- For `\ell_i < u_i`, `\alpha_i > 0`. -/
theorem boxWeightAlpha_pos {n : ℕ} {ℓ u : Fin n → ℤ} {i : Fin n} (hlu : ℓ i < u i) : 0 <
    boxWeightAlpha ℓ u i := by
  rw [boxWeightAlpha_def]
  exact div_pos one_pos (by exact_mod_cast (by omega : (0 : ℤ) < u i - ℓ i + 1))
/-- For `\ell_i < u_i`, `\beta_i > 0`. -/
theorem boxWeightBeta_pos {n : ℕ} {ℓ u : Fin n → ℤ} {i : Fin n} (hlu : ℓ i < u i) : 0 <
    boxWeightBeta ℓ u i := by
  rw [boxWeightBeta_def]
  exact div_pos (by exact_mod_cast (by omega : (0 : ℤ) < u i - ℓ i)) (by exact_mod_cast (by omega :
    (0 : ℤ) < u i - ℓ i + 1))
/-- For `\ell_i < u_i`, `\alpha_i + \beta_i = 1`. -/
@[simp] theorem boxWeightAlpha_add_boxWeightBeta {n : ℕ} {ℓ u : Fin n → ℤ} {i : Fin n} (hlu : ℓ i <
    u i) : boxWeightAlpha ℓ u i + boxWeightBeta ℓ u i = 1 := by
  rw [boxWeightAlpha_def, boxWeightBeta_def, ← add_div]
  have hden : ((u i - ℓ i + 1 : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : (u i - ℓ i + 1 : ℤ) ≠ 0)
  have hnum : (1 : ℝ) + ((u i - ℓ i : ℤ) : ℝ) = ((u i - ℓ i + 1 : ℤ) : ℝ) := by push_cast; ring
  rw [hnum, div_self hden]
private theorem sum_Icc_ite_endpoints {l r : ℤ} (hlr : l < r) (a b c : ℝ) : (∑ k ∈ Finset.Icc l r,
    if k = l then a else if k = r then b else c) = a + b + (((r - l : ℤ) : ℝ) - 1) * c := by
  have hdecomp : Finset.Icc l r = insert l (insert r (Finset.Ioo l r)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
  have hl_not : l ∉ insert r (Finset.Ioo l r) := by
    simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
  have hr_not : r ∉ Finset.Ioo l r := by simp only [Finset.mem_Ioo]; omega
  rw [hdecomp, Finset.sum_insert hl_not, Finset.sum_insert hr_not, ite_eq_left rfl, ite_eq_right
    hlr.ne', ite_eq_left rfl, ← add_assoc]; congr 1
  have hcongr : ∀ k ∈ Finset.Ioo l r, (if k = l then a else if k = r then b else c) = c := fun k hk
    => by rw [Finset.mem_Ioo] at hk; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, Int.card_Ioo]; congr 1
  have htoNat : ((r - l - 1).toNat : ℤ) = r - l - 1 := by omega
  have hcast : (((r - l - 1).toNat : ℕ) : ℝ) = ((r - l - 1 : ℤ) : ℝ) := by exact_mod_cast htoNat
  rw [hcast]; push_cast; ring
private theorem sum_Icc_indicator_scaledInterval_eq {l r : ℤ} (hlr : l < r) {c : ℝ} (hc : 0 ≤ c) (t
    : ℝ) : ((r - l + 1 : ℤ) : ℝ)⁻¹ * (∑ k ∈ Finset.Icc l r, (if k = l then Iic c else if k = r then
    Ioi (-c) else Ioc (-c) c).indicator (fun _ => (1 : ℝ)) t) = ∑ b : Bool, (if b then ((r - l : ℤ)
    : ℝ) / ((r - l + 1 : ℤ) : ℝ) else 1 / ((r - l + 1 : ℤ) : ℝ)) * (if b then Ioc (-c) c else
    Set.univ).indicator (fun _ => (1 : ℝ)) t := by
  have hite : ∀ k : ℤ, (if k = l then Iic c else if k = r then Ioi (-c) else Ioc (-c) c).indicator
    (fun _ => (1 : ℝ)) t = if k = l then (Iic c).indicator (fun _ => (1 : ℝ)) t else if k = r then
    (Ioi (-c)).indicator (fun _ => (1 : ℝ)) t else (Ioc (-c) c).indicator (fun _ => (1 : ℝ)) t :=
    fun k => by split_ifs <;> rfl
  simp_rw [hite]; rw [sum_Icc_ite_endpoints hlr]
  have ends_eq : (Iic c).indicator (fun _ => (1 : ℝ)) t + (Ioi (-c)).indicator (fun _ => (1 : ℝ)) t
    = 1 + (Ioc (-c) c).indicator (fun _ => (1 : ℝ)) t := by
    by_cases h₁ : t ≤ c <;> by_cases h₂ : -c < t
    · have hmem : t ∈ Ioc (-c) c := ⟨h₂, h₁⟩; simp [indicator_of_mem, h₁, h₂, hmem]
    · have hnot : t ∉ Ioc (-c) c := fun h => h₂ h.1
      simp [indicator_of_mem, indicator_of_notMem, h₁, h₂, hnot]
    · have hnot : t ∉ Ioc (-c) c := fun h => h₁ h.2
      simp [indicator_of_mem, indicator_of_notMem, h₁, h₂, hnot]
    · exfalso; linarith
  rw [ends_eq, Fintype.sum_bool]; simp only [Bool.false_eq_true, ↓reduceIte, indicator_univ]; ring
private theorem prod_indicator_one_eq_pi_indicator {n : ℕ} (S : Fin n → Set ℝ) (ξ : Fin n → ℝ) : (∏
    i : Fin n, (S i).indicator (fun _ => (1 : ℝ)) (ξ i)) = (Set.pi univ S).indicator (fun _ => (1 :
    ℝ)) ξ := by
  by_cases hξ : ξ ∈ Set.pi univ S
  · rw [indicator_of_mem hξ]
    exact Finset.prod_eq_one fun i _ => indicator_of_mem (hξ i trivial) _
  · rw [indicator_of_notMem hξ]; rw [mem_univ_pi, not_forall] at hξ; rcases hξ with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
private theorem bilsFinbox_eq_piFinset {n : ℕ} (ℓ u : Fin n → ℤ) : bilsFinbox ℓ u = Fintype.piFinset
    fun i => Finset.Icc (ℓ i) (u i) := by
  ext x; simp only [mem_bilsFinbox_iff, Fintype.mem_piFinset, Finset.mem_Icc]
/-- Box-averaging integral identity (`\eqref{e:PBRRproof}` in Appendix A and Appendix E). -/
theorem sum_bilsFinbox_setIntegral_scaledBoxRoundingInterval_eq {n : ℕ} {ℓ u : Fin n → ℤ} (hlu : ∀
    i, ℓ i < u i) {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) {f : (Fin n → ℝ) → ℝ} (hf : Integrable f
    (volume : Measure (Fin n → ℝ))) : (∏ i : Fin n, ((u i - ℓ i + 1 : ℤ) : ℝ))⁻¹ * (∑ xbar ∈
    bilsFinbox ℓ u, ∫ ξ in Set.pi univ (scaledBoxRoundingInterval ℓ u xbar a), f ξ) = ∑ b : Fin n →
    Bool, (∏ i : Fin n, if b i then boxWeightBeta ℓ u i else boxWeightAlpha ℓ u i) * ∫ ξ in Set.pi
    univ (fun i => symmChoiceInterval (a i) (b i)), f ξ := by
  let S_box : (Fin n → ℤ) → Set (Fin n → ℝ) := fun xbar => Set.pi univ (scaledBoxRoundingInterval ℓ
    u xbar a)
  let S_Ioc : (Fin n → Bool) → Set (Fin n → ℝ) := fun b => Set.pi univ fun i => if b i then Ioc (-a
    i) (a i) else Set.univ
  have hS_box_meas : ∀ xbar, MeasurableSet (S_box xbar) := fun xbar =>
    MeasurableSet.univ_pi fun i => measurableSet_scaledBoxRoundingInterval ℓ u xbar a i
  have hS_Ioc_meas : ∀ b, MeasurableSet (S_Ioc b) := fun b =>
    MeasurableSet.univ_pi fun i => by split_ifs; exacts [measurableSet_Ioc, MeasurableSet.univ]
  have hpt : ∀ ξ : Fin n → ℝ, (∏ i : Fin n, ((u i - ℓ i + 1 : ℤ) : ℝ))⁻¹ * (∑ xbar ∈ bilsFinbox ℓ u,
    (S_box xbar).indicator f ξ) = ∑ b : Fin n → Bool, (∏ i : Fin n, if b i then boxWeightBeta ℓ u i
    else boxWeightAlpha ℓ u i) * (S_Ioc b).indicator f ξ := fun ξ => by
    have hind : ∀ s : Set (Fin n → ℝ), s.indicator f ξ = s.indicator (fun _ => (1 : ℝ)) ξ * f ξ :=
      fun s => by
      by_cases h : ξ ∈ s <;> simp [indicator_of_mem, indicator_of_notMem, h]
    simp_rw [hind, ← mul_assoc, ← Finset.sum_mul, ← mul_assoc]; congr 1
    dsimp only [S_box, S_Ioc]; simp_rw [← prod_indicator_one_eq_pi_indicator]
    rw [bilsFinbox_eq_piFinset]
    have hprod_sum : (∑ xbar ∈ Fintype.piFinset (fun i => Finset.Icc (ℓ i) (u i)), ∏ i : Fin n,
      (scaledBoxRoundingInterval ℓ u xbar a i).indicator (fun _ => (1 : ℝ)) (ξ i)) = ∏ i : Fin n, ∑
      k ∈ Finset.Icc (ℓ i) (u i), (if k = ℓ i then Iic (a i) else if k = u i then Ioi (-a i) else
      Ioc (-a i) (a i)).indicator (fun _ => (1 : ℝ)) (ξ i) := by
      simp_rw [scaledBoxRoundingInterval_def]
      exact (Finset.prod_univ_sum (fun i => Finset.Icc (ℓ i) (u i)) fun i k =>
        (if k = ℓ i then Iic (a i) else if k = u i then Ioi (-a i)
          else Ioc (-a i) (a i)).indicator (fun _ => (1 : ℝ)) (ξ i)).symm
    rw [hprod_sum, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    have hcoord : ∀ i : Fin n, ((u i - ℓ i + 1 : ℤ) : ℝ)⁻¹ * (∑ k ∈ Finset.Icc (ℓ i) (u i), (if k =
      ℓ i then Iic (a i) else if k = u i then Ioi (-a i) else Ioc (-a i) (a i)).indicator (fun _ =>
      (1 : ℝ)) (ξ i)) = ∑ b : Bool, (if b then boxWeightBeta ℓ u i else boxWeightAlpha ℓ u i) * (if
      b then Ioc (-a i) (a i) else Set.univ).indicator (fun _ => (1 : ℝ)) (ξ i) := fun i => by
        rw [boxWeightAlpha_def, boxWeightBeta_def]
        exact sum_Icc_indicator_scaledInterval_eq (hlu i) (ha i) (ξ i)
    simp_rw [hcoord]; rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.prod_mul_distrib]
  have hint_lhs : (∏ i : Fin n, ((u i - ℓ i + 1 : ℤ) : ℝ))⁻¹ * (∑ xbar ∈ bilsFinbox ℓ u, ∫ ξ in
    S_box xbar, f ξ) = ∫ ξ, (∏ i : Fin n, ((u i - ℓ i + 1 : ℤ) : ℝ))⁻¹ * (∑ xbar ∈ bilsFinbox ℓ u,
    (S_box xbar).indicator f ξ) := by
    rw [integral_const_mul, integral_finsetSum _ fun xbar _ => hf.indicator (hS_box_meas xbar)]
    simp_rw [integral_indicator (hS_box_meas _)]
  rw [hint_lhs, integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ fun b _ => (hf.indicator
    (hS_Ioc_meas b)).const_mul _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, integral_indicator (hS_Ioc_meas b)]; congr 1
  refine setIntegral_congr_set ?_
  change S_Ioc b =ᵐ[Measure.pi fun _ : Fin n => (volume : Measure ℝ)] _
  refine Measure.ae_eq_set_pi fun i _ => ?_
  rw [symmChoiceInterval_def]; split_ifs; exacts [Ioc_ae_eq_Icc, ae_of_all _ fun _ => Iff.rfl]
/-- One-dimensional Gaussian integral identity on `symmChoiceInterval a b`. -/
theorem mul_setIntegral_symmChoiceInterval_exp_eq {σ u a : ℝ} (hσ : 0 < σ) (hu : 0 < u) (ha : 0 ≤ a)
    (b : Bool) : u / (sqrt (2 * Real.pi) * σ) * (∫ t in symmChoiceInterval a b, exp (-((u / (sqrt 2
    * σ)) ^ 2 * t ^ 2))) = if b then phiSigma σ (2 * a * u) else 1 := by
  cases b
  · rw [symmChoiceInterval_false, Measure.restrict_univ]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hrew : (fun t : ℝ => exp (-((u / (sqrt 2 * σ)) ^ 2 * t ^ 2))) = fun t : ℝ =>
      exp (-(u / (sqrt 2 * σ)) ^ 2 * t ^ 2) := by ext t; rw [neg_mul]
    rw [hrew, integral_gaussian ((u / (sqrt 2 * σ)) ^ 2)]
    have hc_pos : 0 < u / (sqrt 2 * σ) := by positivity
    rw [sqrt_div Real.pi_pos.le, sqrt_sq hc_pos.le, sqrt_mul zero_le_two]
    have hu_ne : u ≠ 0 := hu.ne'; have hσ_ne : σ ≠ 0 := hσ.ne'
    have h2_ne : sqrt 2 ≠ 0 := by positivity
    have hπ_ne : sqrt Real.pi ≠ 0 := by positivity
    field_simp
  · rw [symmChoiceInterval_true]; simp only [↓reduceIte]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [neg_zero, integral_Icc_eq_integral_Ioc, Ioc_self,
        Measure.restrict_empty, integral_zero_measure, mul_zero, mul_zero, zero_mul, phiSigma_zero]
    · have ha_le : -a ≤ a := by linarith
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha_le]
      have h2a : (2 * a : ℝ) ≠ 0 := by positivity
      have hcomp := intervalIntegral.integral_comp_mul_left (f := fun t : ℝ => exp (-((u / (sqrt 2 *
        σ)) ^ 2 * t ^ 2))) (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) h2a
      simp only [smul_eq_mul, show (2 * a) * (-1 / 2 : ℝ) = -a by ring, show (2 * a) * (1 / 2 : ℝ) =
        a by ring] at hcomp
      have hexp : ∀ x : ℝ, -((u / (sqrt 2 * σ)) ^ 2 * (2 * a * x) ^ 2) = -((2 * a * u) ^ 2 / (2 * σ
        ^ 2)) * x ^ 2 := fun x => by
        have hsq2 : (sqrt 2) ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
        calc -((u / (sqrt 2 * σ)) ^ 2 * (2 * a * x) ^ 2)
            = -(u ^ 2 / ((sqrt 2) ^ 2 * σ ^ 2) * (4 * a ^ 2 * x ^ 2)) := by ring
          _ = -((2 * a * u) ^ 2 / (2 * σ ^ 2)) * x ^ 2 := by rw [hsq2]; ring
      simp_rw [hexp] at hcomp; rw [phiSigma_eq_intervalIntegral_half hσ (2 * a * u), hcomp]
      have hσ_ne : σ ≠ 0 := hσ.ne'; have hπ_ne : sqrt (2 * Real.pi) ≠ 0 := by positivity
      field_simp

/-! ### 2. Section II-B (`\label{ss:PBR}`) and Appendix A (`\label{ss:pfPBRR}`): Rounding -/

private theorem integrable_exp_neg_norm_mulVec_sq_div {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ}
    (hM : 0 < M.det) (hσ : 0 < σ) : Integrable (fun ξ : Fin n → ℝ => exp (-‖WithLp.toLp 2 (M *ᵥ ξ)‖
    ^ 2 / (2 * σ ^ 2))) (volume : Measure (Fin n → ℝ)) := by
  have huniv := gaussianVecMeasure_real_eq_integral (n := n) hσ Set.univ
  rw [probReal_univ] at huniv
  have hpre : {v : Fin n → ℝ | M⁻¹ *ᵥ v ∈ (Set.univ : Set (Fin n → ℝ))} = Set.univ := rfl
  have hchg := setIntegral_preimage_mulVec_inv hM Set.univ (fun v => exp (-‖WithLp.toLp 2 v‖ ^ 2 /
    (2 * σ ^ 2)))
  rw [hpre] at hchg; rw [hchg, Measure.restrict_univ] at huniv
  by_contra hnot; rw [integral_undef hnot, mul_zero, mul_zero] at huniv; exact one_ne_zero huniv
/-- **Theorem 1** (`\label{t:PBRD}`, `\eqref{e:PBRD}`): Integral formula for
`P_{\mathrm{D}}^{\mathrm{BR}}(\hat{x})`. -/
theorem detBoxRoundingSuccessProb_eq_integral {n : ℕ} {ℓ u xhat : Fin n → ℤ} {R : Matrix (Fin n)
    (Fin n) ℝ} {σ : ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (hσ : 0 < σ) (hlu : ∀
    i, ℓ i < u i) (hxhat : xhat ∈ bilsBox ℓ u) : detBoxRoundingSuccessProb ℓ u R σ xhat = R.det /
    (sqrt (2 * Real.pi) * σ) ^ n * ∫ ξ in Set.pi univ (boxRoundingInterval ℓ u xhat), exp
    (-‖WithLp.toLp 2 (R *ᵥ ξ)‖ ^ 2 / (2 * σ ^ 2)) := by
  have hdet : 0 < R.det := det_pos_of_blockTriangular hR hR_pos
  have hunit : IsUnit R.det := isUnit_det_of_blockTriangular hR hR_pos
  rw [detBoxRoundingSuccessProb_def, detDetectorSuccessProb_def]
  have hset : {v : Fin n → ℝ | boxRoundingDetector ℓ u R (R *ᵥ intVecToReal xhat + v) = xhat} = {v :
    Fin n → ℝ | R⁻¹ *ᵥ v ∈ Set.pi univ (boxRoundingInterval ℓ u xhat)} := by
    ext v; rw [mem_ofPred_eq, mem_ofPred_eq, boxRoundingDetector_eq_iff hunit hlu hxhat,
      mem_univ_pi]
  rw [hset, gaussianVecMeasure_real_eq_integral hσ, setIntegral_preimage_mulVec_inv hdet (Set.pi
    Set.univ (boxRoundingInterval ℓ u xhat))]; ring
/-- Integral formula for `P^{\mathrm{OR}}` over `\prod_{i=1}^n (-1/2, 1/2]`. -/
theorem ordRoundingSuccessProb_eq_integral_Ioc {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} (hR :
    R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (hσ : 0 < σ) : ordRoundingSuccessProb R σ =
    R.det / (sqrt (2 * Real.pi) * σ) ^ n * ∫ ξ in Set.pi univ (fun _ : Fin n => Ioc (-1 / 2 : ℝ) (1
    / 2)), exp (-‖WithLp.toLp 2 (R *ᵥ ξ)‖ ^ 2 / (2 * σ ^ 2)) := by
  have hdet : 0 < R.det := det_pos_of_blockTriangular hR hR_pos
  have hunit : IsUnit R.det := isUnit_det_of_blockTriangular hR hR_pos
  rw [ordRoundingSuccessProb_def, detDetectorSuccessProb_def]
  have hset : {v : Fin n → ℝ | ordRoundingDetector R (R *ᵥ intVecToReal 0 + v) = 0} = {v : Fin n → ℝ
    | R⁻¹ *ᵥ v ∈ Set.pi univ (fun _ => Ioc (-1 / 2) (1 / 2))} := by
    ext v; rw [mem_ofPred_eq, mem_ofPred_eq, ordRoundingDetector_eq_iff hunit 0, mem_univ_pi]
  rw [hset, gaussianVecMeasure_real_eq_integral hσ, setIntegral_preimage_mulVec_inv hdet (Set.pi
    Set.univ (fun _ => Ioc (-1 / 2) (1 / 2)))]
  ring
/-- Integral formula for `P^{\mathrm{OR}}` over `\prod_{i=1}^n [-1/2, 1/2]` -/
theorem ordRoundingSuccessProb_eq_integral {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} (hR :
    R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (hσ : 0 < σ) : ordRoundingSuccessProb R σ =
    R.det / (sqrt (2 * Real.pi) * σ) ^ n * ∫ ξ in Set.pi univ (fun _ : Fin n => Icc (-1 / 2 : ℝ) (1
    / 2)), exp (-‖WithLp.toLp 2 (R *ᵥ ξ)‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [ordRoundingSuccessProb_eq_integral_Ioc hR hR_pos hσ]; congr 1; refine setIntegral_congr_set ?_
  change Set.pi univ (fun _ : Fin n => Ioc (-1 / 2 : ℝ) (1 / 2)) =ᵐ[ Measure.pi fun _ : Fin n =>
    (volume : Measure ℝ)] _
  exact Measure.ae_eq_set_pi fun _ _ => Ioc_ae_eq_Icc
/-- **Corollary 1 (Lower bound)** (`\label{c:boundPBRD}`): `P^{\mathrm{OR}} \le
P_{\mathrm{D}}^{\mathrm{BR}}(\hat{x})`. -/
theorem ordRoundingSuccessProb_le_detBoxRoundingSuccessProb {n : ℕ} {ℓ u xhat : Fin n → ℤ} {R :
    Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (hσ : 0
    < σ) (hlu : ∀ i, ℓ i < u i) (hxhat : xhat ∈ bilsBox ℓ u) : ordRoundingSuccessProb R σ ≤
    detBoxRoundingSuccessProb ℓ u R σ xhat := by
  have hdet : 0 < R.det := det_pos_of_blockTriangular hR hR_pos
  rw [ordRoundingSuccessProb_eq_integral_Ioc hR hR_pos hσ, detBoxRoundingSuccessProb_eq_integral hR
    hR_pos hσ hlu hxhat]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_set (integrable_exp_neg_norm_mulVec_sq_div hdet hσ).integrableOn
    (ae_of_all _ fun _ => exp_nonneg _) (Eventually.of_forall fun ξ hξ i hi =>
      Ioc_subset_boxRoundingInterval ℓ u xhat i (hξ i hi))
/-- **Corollary 1 (Equality condition)** (`\label{c:boundPBRD}`):
`P_{\mathrm{D}}^{\mathrm{BR}}(\hat{x}) = P^{\mathrm{OR}} ↔ ∀ i, \ell_i < \hat{x}_i < u_i`. -/
theorem detBoxRoundingSuccessProb_eq_ordRoundingSuccessProb_iff {n : ℕ} {ℓ u xhat : Fin n → ℤ} {R :
    Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (hσ : 0
    < σ) (hlu : ∀ i, ℓ i < u i) (hxhat : xhat ∈ bilsBox ℓ u) : detBoxRoundingSuccessProb ℓ u R σ
    xhat = ordRoundingSuccessProb R σ ↔ ∀ i, ℓ i < xhat i ∧ xhat i < u i := by
  refine ⟨fun heq => ?_, fun hint => ?_⟩
  · by_contra hnot; rw [not_forall] at hnot; rcases hnot with ⟨i₀, hi₀⟩
    have hdet : 0 < R.det := det_pos_of_blockTriangular hR hR_pos
    have hcoef_pos : 0 < R.det / (sqrt (2 * Real.pi) * σ) ^ n := by positivity
    let f : (Fin n → ℝ) → ℝ := fun ξ => exp (-‖WithLp.toLp 2 (R *ᵥ ξ)‖ ^ 2 / (2 * σ ^ 2))
    let I_ord : Set (Fin n → ℝ) := Set.pi univ fun _ => Ioc (-1 / 2) (1 / 2)
    let I_box : Set (Fin n → ℝ) := Set.pi univ (boxRoundingInterval ℓ u xhat)
    have hf_int : Integrable f (volume : Measure (Fin n → ℝ)) :=
      integrable_exp_neg_norm_mulVec_sq_div hdet hσ
    have hI_ord_meas : MeasurableSet I_ord := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    have hI_sub : I_ord ⊆ I_box := fun ξ hξ i hi =>
      Ioc_subset_boxRoundingInterval ℓ u xhat i (hξ i hi)
    rw [detBoxRoundingSuccessProb_eq_integral hR hR_pos hσ hlu hxhat,
      ordRoundingSuccessProb_eq_integral_Ioc hR hR_pos hσ] at heq
    have hint_eq : (∫ ξ in I_box, f ξ) = ∫ ξ in I_ord, f ξ := mul_left_cancel₀ hcoef_pos.ne' heq
    have hdiff_zero : (∫ ξ in I_box \ I_ord, f ξ) = 0 := by
      rw [setIntegral_sdiff hI_ord_meas hf_int.integrableOn hI_sub, hint_eq, sub_self]
    let c : Fin n → ℝ := fun i => if i = i₀ then (if xhat i₀ = ℓ i₀ then -1 else 1) else 0
    let U : Set (Fin n → ℝ) := Set.pi univ fun i => Ioo (c i - 1 / 2) (c i + 1 / 2)
    have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have hU_nonempty : U.Nonempty := ⟨c, fun i _ => ⟨by linarith, by linarith⟩⟩
    have hU_sub : U ⊆ I_box \ I_ord := fun ξ hξ => by
      refine ⟨fun i _ => ?_, fun hord => ?_⟩
      · have hi := hξ i trivial
        by_cases hii₀ : i = i₀
        · subst hii₀; simp only [c, ↓reduceIte, mem_Ioo] at hi
          by_cases hleft : xhat i = ℓ i
          · rw [ite_eq_left hleft] at hi; rw [boxRoundingInterval_of_eq_left hleft, mem_Iic]
            linarith [hi.2]
          · rw [ite_eq_right hleft] at hi; have hbx := (mem_bilsBox_iff.mp hxhat) i
            rw [boxRoundingInterval_of_eq_right (hlu i) (by omega), mem_Ioi]; linarith [hi.1]
        · simp only [c, ite_eq_right hii₀, zero_sub, zero_add] at hi
          exact Ioc_subset_boxRoundingInterval ℓ u xhat i ⟨by linarith [hi.1], by linarith [hi.2]⟩
      · have hi₀_ord := hord i₀ trivial; have hi₀_U := hξ i₀ trivial
        simp only [c, ↓reduceIte, mem_Ioo] at hi₀_U
        split_ifs at hi₀_U <;> linarith [hi₀_ord.1, hi₀_ord.2, hi₀_U.1, hi₀_U.2]
    have hsupp : Function.support f ∩ (I_box \ I_ord) = I_box \ I_ord :=
      Set.inter_eq_self_of_subset_right fun ξ _ => exp_ne_zero _
    have hpos : 0 < ∫ ξ in I_box \ I_ord, f ξ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => exp_nonneg _)
        hf_int.integrableOn, hsupp]
      exact (hU_open.measure_pos volume hU_nonempty).trans_le (measure_mono hU_sub)
    exact hpos.ne' hdiff_zero
  · rw [detBoxRoundingSuccessProb_eq_integral hR hR_pos hσ hlu hxhat,
      ordRoundingSuccessProb_eq_integral_Ioc hR hR_pos hσ]
    have hbox : boxRoundingInterval ℓ u xhat = fun _ => Ioc (-1 / 2) (1 / 2) := by
      ext i t; exact Set.ext_iff.mp (boxRoundingInterval_of_lt_of_lt (hint i).1 (hint i).2) t
    rw [hbox]
/-- Law of total probability (`\eqref{e:PBRR}` in Appendix A) for `P_{\mathrm{R}}^{\mathrm{BR}}`. -/
theorem randBoxRoundingSuccessProb_eq_sum_detBoxRoundingSuccessProb {n : ℕ} {ℓ u : Fin n → ℤ} (hlu :
    ∀ i, ℓ i ≤ u i) (R : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) : randBoxRoundingSuccessProb ℓ u R σ = (∏
    i : Fin n, ((u i - ℓ i + 1 : ℤ) : ℝ))⁻¹ * ∑ xbar ∈ bilsFinbox ℓ u, detBoxRoundingSuccessProb ℓ u
    R σ xbar := by
  rw [randBoxRoundingSuccessProb_def, randDetectorSuccessProb_eq_sum_detDetectorSuccessProb hlu R σ
    (measurable_boxRoundingDetector ℓ u R)]; rfl
/-- **Theorem 2** (`\label{t:PBRR}`, `\eqref{e:PBRR11}`): Binary-choice integral expansion for
`P_{\mathrm{R}}^{\mathrm{BR}}`. -/
theorem randBoxRoundingSuccessProb_eq_sum_choice_integral {n : ℕ} {ℓ u : Fin n → ℤ} {R : Matrix (Fin
    n) (Fin n) ℝ} {σ : ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (hσ : 0 < σ) (hlu :
    ∀ i, ℓ i < u i) : randBoxRoundingSuccessProb ℓ u R σ = R.det / (sqrt (2 * Real.pi) * σ) ^ n * ∑
    b : Fin n → Bool, (∏ i : Fin n, if b i then boxWeightBeta ℓ u i else boxWeightAlpha ℓ u i) * ∫ ξ
    in Set.pi univ (fun i => symmChoiceInterval (1 / 2) (b i)), exp (-‖WithLp.toLp 2 (R *ᵥ ξ)‖ ^ 2 /
    (2 * σ ^ 2)) := by
  have hdet : 0 < R.det := det_pos_of_blockTriangular hR hR_pos
  rw [randBoxRoundingSuccessProb_eq_sum_detBoxRoundingSuccessProb (fun i => (hlu i).le) R σ]
  have hterms : ∀ xbar ∈ bilsFinbox ℓ u, detBoxRoundingSuccessProb ℓ u R σ xbar = R.det / (sqrt (2 *
    Real.pi) * σ) ^ n * ∫ ξ in Set.pi univ (scaledBoxRoundingInterval ℓ u xbar (fun _ => 1 / 2)),
    exp (-‖WithLp.toLp 2 (R *ᵥ ξ)‖ ^ 2 / (2 * σ ^ 2)) := fun xbar hxbar => by
    rw [scaledBoxRoundingInterval_half]
    exact detBoxRoundingSuccessProb_eq_integral hR hR_pos hσ hlu (mem_bilsBox_iff.mpr
      (mem_bilsFinbox_iff.mp hxbar))
  rw [Finset.sum_congr rfl hterms, ← Finset.mul_sum, ← mul_assoc, mul_comm (∏ i : Fin n, ((u i - ℓ i
    + 1 : ℤ) : ℝ))⁻¹, mul_assoc, sum_bilsFinbox_setIntegral_scaledBoxRoundingInterval_eq hlu (fun _
    => by norm_num) (integrable_exp_neg_norm_mulVec_sq_div hdet hσ)]
/-- **Corollary 2 (Strict lower bound)** (`\label{c:boundPBRR}`, `\eqref{e:PBRRld}`): For `n ≥ 1`,
`P^{\mathrm{OR}} < P_{\mathrm{R}}^{\mathrm{BR}}`. -/
theorem ordRoundingSuccessProb_lt_randBoxRoundingSuccessProb {n : ℕ} [NeZero n] {ℓ u : Fin n → ℤ} {R
    : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (hσ :
    0 < σ) (hlu : ∀ i, ℓ i < u i) : ordRoundingSuccessProb R σ < randBoxRoundingSuccessProb ℓ u R σ
    := by
  have hle : ∀ i, ℓ i ≤ u i := fun i => (hlu i).le
  rw [randBoxRoundingSuccessProb_eq_sum_detBoxRoundingSuccessProb hle R σ]
  have hcard_pos : (0 : ℝ) < ∏ i : Fin n, ((u i - ℓ i + 1 : ℤ) : ℝ) := Finset.prod_pos fun i _ => by
      have := hlu i; exact_mod_cast (by omega : (0 : ℤ) < u i - ℓ i + 1)
  have hℓ_mem : ℓ ∈ bilsFinbox ℓ u := mem_bilsFinbox_iff.mpr fun i => ⟨le_rfl, hle i⟩
  have hlt_ℓ : ordRoundingSuccessProb R σ < detBoxRoundingSuccessProb ℓ u R σ ℓ := by
    refine lt_of_le_of_ne (ordRoundingSuccessProb_le_detBoxRoundingSuccessProb hR hR_pos hσ hlu
      (mem_bilsBox_iff.mpr (mem_bilsFinbox_iff.mp hℓ_mem))) fun heq => ?_
    have hint := (detBoxRoundingSuccessProb_eq_ordRoundingSuccessProb_iff hR hR_pos hσ hlu
      (mem_bilsBox_iff.mpr (mem_bilsFinbox_iff.mp hℓ_mem))).mp heq.symm
    exact (hint 0).1.ne rfl
  have hsum_lt : (∑ _xbar ∈ bilsFinbox ℓ u, ordRoundingSuccessProb R σ) < ∑ xbar ∈ bilsFinbox ℓ u,
    detBoxRoundingSuccessProb ℓ u R σ xbar := Finset.sum_lt_sum (fun xbar hxbar =>
    ordRoundingSuccessProb_le_detBoxRoundingSuccessProb hR hR_pos hσ hlu (mem_bilsBox_iff.mpr
    (mem_bilsFinbox_iff.mp hxbar))) ⟨ℓ, hℓ_mem, hlt_ℓ⟩
  rw [Finset.sum_const, nsmul_eq_mul, card_bilsFinbox_eq_prod hle] at hsum_lt
  rw [← inv_mul_cancel_left₀ hcard_pos.ne' (ordRoundingSuccessProb R σ)]
  exact mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hcard_pos)
private theorem tendsto_boxWeightAlpha_zero {n : ℕ} {ℓ_seq u_seq : ℕ → Fin n → ℤ} (htend : ∀ i,
    Tendsto (fun k => u_seq k i - ℓ_seq k i) atTop atTop) (i : Fin n) : Tendsto (fun k =>
    boxWeightAlpha (ℓ_seq k) (u_seq k) i) atTop (nhds 0) := by
  have hcast : Tendsto (fun k => ((u_seq k i - ℓ_seq k i : ℤ) : ℝ)) atTop atTop :=
    (tendsto_intCast_atTop_atTop (R := ℝ)).comp (htend i)
  have hadd : Tendsto (fun k => ((u_seq k i - ℓ_seq k i + 1 : ℤ) : ℝ)) atTop atTop := by
    have hrew : (fun k => ((u_seq k i - ℓ_seq k i + 1 : ℤ) : ℝ)) = fun k => ((u_seq k i - ℓ_seq k i
      : ℤ) : ℝ) + 1 := by ext k; push_cast; rfl
    rw [hrew]; exact hcast.atTop_add tendsto_const_nhds
  simpa only [Function.comp_def, boxWeightAlpha_def, one_div] using tendsto_inv_atTop_zero.comp hadd
private theorem tendsto_boxWeightBeta_one {n : ℕ} {ℓ_seq u_seq : ℕ → Fin n → ℤ} (hlu : ∀ k i, ℓ_seq
    k i < u_seq k i) (htend : ∀ i, Tendsto (fun k => u_seq k i - ℓ_seq k i) atTop atTop) (i : Fin n)
    : Tendsto (fun k => boxWeightBeta (ℓ_seq k) (u_seq k) i) atTop (nhds 1) := by
  have hrew : (fun k => boxWeightBeta (ℓ_seq k) (u_seq k) i) = fun k => 1 - boxWeightAlpha (ℓ_seq k)
    (u_seq k) i := by
    ext k; linarith [boxWeightAlpha_add_boxWeightBeta (hlu k i)]
  simpa only [hrew, sub_zero] using tendsto_const_nhds.sub (tendsto_boxWeightAlpha_zero htend i)
/-- **Corollary 2 (Expanding-box limit)** (`\label{c:boundPBRR}`, `\eqref{e:PBRRlim}`): As `u_i -
\ell_i \to \infty` for every coordinate `i`, `P_{\mathrm{R}}^{\mathrm{BR}} \to P^{\mathrm{OR}}`. -/
theorem tendsto_randBoxRoundingSuccessProb_ordRoundingSuccessProb {n : ℕ} {ℓ_seq u_seq : ℕ → Fin n →
    ℤ} {R : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i)
    (hσ : 0 < σ) (hlu : ∀ k i, ℓ_seq k i < u_seq k i) (htend : ∀ i, Tendsto (fun k => u_seq k i -
    ℓ_seq k i) atTop atTop) : Tendsto (fun k => randBoxRoundingSuccessProb (ℓ_seq k) (u_seq k) R σ)
    atTop (nhds (ordRoundingSuccessProb R σ)) := by
  let I : (Fin n → Bool) → ℝ := fun b =>
    ∫ ξ in Set.pi univ (fun i => symmChoiceInterval (1 / 2) (b i)),
      exp (-‖WithLp.toLp 2 (R *ᵥ ξ)‖ ^ 2 / (2 * σ ^ 2))
  have hrew : (fun k => randBoxRoundingSuccessProb (ℓ_seq k) (u_seq k) R σ) = fun k =>
      R.det / (sqrt (2 * Real.pi) * σ) ^ n * ∑ b : Fin n → Bool,
        (∏ i : Fin n, if b i then boxWeightBeta (ℓ_seq k) (u_seq k) i
          else boxWeightAlpha (ℓ_seq k) (u_seq k) i) * I b :=
    funext fun k => randBoxRoundingSuccessProb_eq_sum_choice_integral hR hR_pos hσ (hlu k)
  have hord : ordRoundingSuccessProb R σ = R.det / (sqrt (2 * Real.pi) * σ) ^ n * ∑ b : Fin n →
    Bool, (∏ i : Fin n, if b i then (1 : ℝ) else 0) * I b := by
    rw [ordRoundingSuccessProb_eq_integral hR hR_pos hσ]; congr 1
    rw [Finset.sum_eq_single (fun _ : Fin n => true)]
    · simp only [↓reduceIte, Finset.prod_const_one, one_mul, I, symmChoiceInterval_true, neg_div]
    · intro b _ hb
      have hex : ∃ i, b i = false := by
        by_contra hall; apply hb; ext i; cases hbi : b i; exacts [False.elim (hall ⟨i, hbi⟩), rfl]
      rcases hex with ⟨i, hi⟩; rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [hrew, hord]
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun b _ => Tendsto.mul_const _ ?_)
  refine tendsto_finsetProd _ fun i _ => ?_
  cases b i
  · simpa using tendsto_boxWeightAlpha_zero htend i
  · simpa using tendsto_boxWeightBeta_one hlu htend i

/-! ### 3. Section II-C: Box-constrained Babai detector success probabilities -/

/-- Coordinate Babai success probability `\omega_i(r_{ii})` from `\eqref{e:omega}`. -/
def babaiCoordSuccessProb {n : ℕ} (ℓ u xhat : Fin n → ℤ) (σ : ℝ) (i : Fin n) (rii : ℝ) : ℝ := if
    xhat i = ℓ i ∨ xhat i = u i then (1 + phiSigma σ rii) / 2 else phiSigma σ rii
theorem babaiCoordSuccessProb_def {n : ℕ} (ℓ u xhat : Fin n → ℤ) (σ : ℝ) (i : Fin n) (rii : ℝ) :
    babaiCoordSuccessProb ℓ u xhat σ i rii = if xhat i = ℓ i ∨ xhat i = u i then (1 + phiSigma σ
    rii) / 2 else phiSigma σ rii := rfl
private theorem gaussianReal_preimage_div_boxRoundingInterval {n : ℕ} {ℓ u xhat : Fin n → ℤ} {σ rii
    : ℝ} {i : Fin n} (hσ : 0 < σ) (hrii : 0 < rii) (hlu : ℓ i < u i) (hx : ℓ i ≤ xhat i ∧ xhat i ≤ u
    i) : (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real {t : ℝ | t / rii ∈ boxRoundingInterval ℓ u xhat
    i} = babaiCoordSuccessProb ℓ u xhat σ i rii := by
  by_cases hleft : xhat i = ℓ i
  · rw [boxRoundingInterval_of_eq_left hleft, babaiCoordSuccessProb_def, ite_eq_left (Or.inl hleft)]
    have hset : {t : ℝ | t / rii ∈ Iic (1 / 2)} = Iic (rii / 2) := by
      ext t; rw [mem_ofPred_eq, mem_Iic, mem_Iic, div_le_iff₀ hrii]; ring_nf
    rw [hset, gaussianReal_real_Iic_half hσ rii]
  · by_cases hright : xhat i = u i
    · rw [boxRoundingInterval_of_eq_right hlu hright, babaiCoordSuccessProb_def,
        ite_eq_left (Or.inr hright)]
      have hset : {t : ℝ | t / rii ∈ Ioi (-1 / 2)} = Ioi (-rii / 2) := by
        ext t; rw [mem_ofPred_eq, mem_Ioi, mem_Ioi, lt_div_iff₀ hrii]; ring_nf
      rw [hset, gaussianReal_real_Ioi_neg_half hσ rii]
    · have hlx : ℓ i < xhat i := lt_of_le_of_ne hx.1 (Ne.symm hleft)
      have hxu : xhat i < u i := lt_of_le_of_ne hx.2 hright
      rw [boxRoundingInterval_of_lt_of_lt hlx hxu, babaiCoordSuccessProb_def, ite_eq_right
        (not_or.mpr ⟨hleft, hright⟩)]
      have hset : {t : ℝ | t / rii ∈ Ioc (-1 / 2) (1 / 2)} = Ioc (-rii / 2) (rii / 2) := by
        ext t; rw [mem_ofPred_eq, mem_Ioc, mem_Ioc, lt_div_iff₀ hrii, div_le_iff₀ hrii]; ring_nf
      rw [hset, gaussianReal_real_Ioc_half hσ hrii.le]
/-- **Theorem 3** (`\label{t:PBBD}`, `\eqref{e:PBBD}`): Product formula for
`P_{\mathrm{D}}^{\mathrm{BB}}(\hat{x}) = \prod_{i=1}^n \omega_i(r_{ii})`. -/
theorem detBoxBabaiSuccessProb_eq_prod {n : ℕ} {ℓ u xhat : Fin n → ℤ} {R : Matrix (Fin n) (Fin n) ℝ}
    {σ : ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (hσ : 0 < σ) (hlu : ∀ i, ℓ i < u
    i) (hxhat : xhat ∈ bilsBox ℓ u) : detBoxBabaiSuccessProb ℓ u R σ xhat = ∏ i : Fin n,
    babaiCoordSuccessProb ℓ u xhat σ i (R i i) := by
  rw [detBoxBabaiSuccessProb_def, detDetectorSuccessProb_def, gaussianVecMeasure_def]
  have hset : {v : Fin n → ℝ | boxBabaiDetector ℓ u R (R *ᵥ intVecToReal xhat + v) = xhat} = Set.pi
    Set.univ fun i => {t : ℝ | t / R i i ∈ boxRoundingInterval ℓ u xhat i} := by
    ext v; rw [mem_ofPred_eq, boxBabaiDetector_eq_iff hR hR_pos hlu hxhat, mem_univ_pi]; rfl
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_; rw [← measureReal_def]
  exact gaussianReal_preimage_div_boxRoundingInterval hσ (hR_pos i) (hlu i) ((mem_bilsBox_iff.mp
    hxhat) i)
/-- Product formula (`\eqref{e:BBLUBD}`) for `P^{\mathrm{OB}} = \prod_{i=1}^n \phi_\sigma(r_{ii})`.
-/
theorem ordBabaiSuccessProb_eq_prod {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} (hR :
    R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (hσ : 0 < σ) : ordBabaiSuccessProb R σ = ∏ i :
    Fin n, phiSigma σ (R i i) := by
  rw [ordBabaiSuccessProb_def, detDetectorSuccessProb_def, gaussianVecMeasure_def]
  have hset : {v : Fin n → ℝ | ordBabaiDetector R (R *ᵥ intVecToReal 0 + v) = 0} = Set.pi univ fun i
    => Ioc (-R i i / 2) (R i i / 2) := by
    ext v; rw [mem_ofPred_eq, ordBabaiDetector_eq_iff hR hR_pos 0, mem_univ_pi]
    refine forall_congr' fun i => ?_
    rw [mem_Ioc, mem_Ioc, lt_div_iff₀ (hR_pos i), div_le_iff₀ (hR_pos i)]; ring_nf
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← measureReal_def, gaussianReal_real_Ioc_half hσ (hR_pos i).le]
private theorem phiSigma_le_babaiCoordSuccessProb {n : ℕ} (ℓ u xhat : Fin n → ℤ) (σ : ℝ) (i : Fin n)
    (rii : ℝ) : phiSigma σ rii ≤ babaiCoordSuccessProb ℓ u xhat σ i rii := by
  rw [babaiCoordSuccessProb_def]; split_ifs
  · linarith [phiSigma_lt_one σ rii]
  · exact le_rfl
private theorem babaiCoordSuccessProb_le_half_one_add_phiSigma {n : ℕ} (ℓ u xhat : Fin n → ℤ) (σ :
    ℝ) (i : Fin n) (rii : ℝ) : babaiCoordSuccessProb ℓ u xhat σ i rii ≤ (1 + phiSigma σ rii) / 2 :=
  by
  rw [babaiCoordSuccessProb_def]; split_ifs
  · exact le_rfl
  · linarith [phiSigma_lt_one σ rii]
private theorem prod_eq_prod_iff_of_pos_of_le {ι : Type*} [Fintype ι] {a b : ι → ℝ} (ha : ∀ i, 0 < a
    i) (hab : ∀ i, a i ≤ b i) : (∏ i : ι, a i) = (∏ i : ι, b i) ↔ ∀ i, a i = b i := by
  refine ⟨fun heq i => ?_, fun h => Finset.prod_congr rfl fun i _ => h i⟩
  by_contra hne
  exact (Finset.prod_lt_prod₀ (fun j _ => ha j) (fun j _ => hab j) ⟨i, Finset.mem_univ i,
    lt_of_le_of_ne (hab i) hne⟩).ne heq
/-- **Corollary 3 (Lower bound)** (`\label{c:PBBDLUB}`, `\eqref{e:BBLUBD}`): `P^{\mathrm{OB}} \le
P_{\mathrm{D}}^{\mathrm{BB}}(\hat{x})`. -/
theorem ordBabaiSuccessProb_le_detBoxBabaiSuccessProb {n : ℕ} {ℓ u xhat : Fin n → ℤ} {R : Matrix
    (Fin n) (Fin n) ℝ} {σ : ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (hσ : 0 < σ)
    (hlu : ∀ i, ℓ i < u i) (hxhat : xhat ∈ bilsBox ℓ u) : ordBabaiSuccessProb R σ ≤
    detBoxBabaiSuccessProb ℓ u R σ xhat := by
  rw [ordBabaiSuccessProb_eq_prod hR hR_pos hσ, detBoxBabaiSuccessProb_eq_prod hR hR_pos hσ hlu
    hxhat]
  exact Finset.prod_le_prod₀ (fun i _ => (phiSigma_pos hσ (hR_pos i)).le) fun i _ =>
    phiSigma_le_babaiCoordSuccessProb ℓ u xhat σ i (R i i)
/-- **Corollary 3 (Upper bound)** (`\label{c:PBBDLUB}`, `\eqref{e:BBLUBD}`):
`P_{\mathrm{D}}^{\mathrm{BB}}(\hat{x}) \le \prod_{i=1}^n (1 + \phi_\sigma(r_{ii})) / 2`. -/
theorem detBoxBabaiSuccessProb_le_prod_half_one_add_phiSigma {n : ℕ} {ℓ u xhat : Fin n → ℤ} {R :
    Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (hσ : 0
    < σ) (hlu : ∀ i, ℓ i < u i) (hxhat : xhat ∈ bilsBox ℓ u) : detBoxBabaiSuccessProb ℓ u R σ xhat ≤
    ∏ i : Fin n, (1 + phiSigma σ (R i i)) / 2 := by
  rw [detBoxBabaiSuccessProb_eq_prod hR hR_pos hσ hlu hxhat]
  exact Finset.prod_le_prod₀ (fun i _ => (phiSigma_pos hσ (hR_pos i)).le.trans
    (phiSigma_le_babaiCoordSuccessProb ℓ u xhat σ i (R i i))) fun i _ =>
    babaiCoordSuccessProb_le_half_one_add_phiSigma ℓ u xhat σ i (R i i)
/-- **Corollary 3 (Lower-bound equality condition)** (`\label{c:PBBDLUB}`, `\eqref{e:BBLUBD}`):
`P_{\mathrm{D}}^{\mathrm{BB}}(\hat{x}) = P^{\mathrm{OB}} ↔ ∀ i, \ell_i < \hat{x}_i < u_i`. -/
theorem detBoxBabaiSuccessProb_eq_ordBabaiSuccessProb_iff {n : ℕ} {ℓ u xhat : Fin n → ℤ} {R : Matrix
    (Fin n) (Fin n) ℝ} {σ : ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (hσ : 0 < σ)
    (hlu : ∀ i, ℓ i < u i) (hxhat : xhat ∈ bilsBox ℓ u) : detBoxBabaiSuccessProb ℓ u R σ xhat =
    ordBabaiSuccessProb R σ ↔ ∀ i, ℓ i < xhat i ∧ xhat i < u i := by
  rw [detBoxBabaiSuccessProb_eq_prod hR hR_pos hσ hlu hxhat, ordBabaiSuccessProb_eq_prod hR hR_pos
    hσ, eq_comm, prod_eq_prod_iff_of_pos_of_le (fun i => phiSigma_pos hσ (hR_pos i)) (fun i =>
    phiSigma_le_babaiCoordSuccessProb ℓ u xhat σ i (R i i))]
  refine forall_congr' fun i => ?_
  have hbx := (mem_bilsBox_iff.mp hxhat) i; have hlt1 := phiSigma_lt_one σ (R i i)
  rw [babaiCoordSuccessProb_def]; split_ifs with hbd
  · refine ⟨fun h => by linarith, fun h => ?_⟩; rcases hbd with h | h <;> omega
  · refine ⟨fun _ => ?_, fun _ => rfl⟩; rw [not_or] at hbd; omega
/-- **Corollary 3 (Upper-bound equality condition)** (`\label{c:PBBDLUB}`, `\eqref{e:BBLUBD}`). -/
theorem detBoxBabaiSuccessProb_eq_prod_half_one_add_phiSigma_iff {n : ℕ} {ℓ u xhat : Fin n → ℤ} {R :
    Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (hσ : 0
    < σ) (hlu : ∀ i, ℓ i < u i) (hxhat : xhat ∈ bilsBox ℓ u) : detBoxBabaiSuccessProb ℓ u R σ xhat =
    (∏ i : Fin n, (1 + phiSigma σ (R i i)) / 2) ↔ ∀ i, xhat i = ℓ i ∨ xhat i = u i := by
  rw [detBoxBabaiSuccessProb_eq_prod hR hR_pos hσ hlu hxhat, prod_eq_prod_iff_of_pos_of_le (fun i =>
    (phiSigma_pos hσ (hR_pos i)).trans_le (phiSigma_le_babaiCoordSuccessProb ℓ u xhat σ i (R i i)))
    (fun i => babaiCoordSuccessProb_le_half_one_add_phiSigma ℓ u xhat σ i (R i i))]
  refine forall_congr' fun i => ?_; have hlt1 := phiSigma_lt_one σ (R i i)
  rw [babaiCoordSuccessProb_def]; split_ifs with hbd
  · exact ⟨fun _ => hbd, fun _ => rfl⟩
  · exact ⟨fun h => by linarith, fun h => False.elim (hbd h)⟩
/-- **Theorem 4 (Closed-form product formula)** (`\label{t:PBBR}`, `\eqref{e:PBBR}`). -/
theorem randBoxBabaiSuccessProb_eq_prod {n : ℕ} {ℓ u : Fin n → ℤ} {R : Matrix (Fin n) (Fin n) ℝ} {σ
    : ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (hσ : 0 < σ) (hlu : ∀ i, ℓ i < u i) :
    randBoxBabaiSuccessProb ℓ u R σ = ∏ i : Fin n, (1 + ((u i - ℓ i : ℤ) : ℝ) * phiSigma σ (R i i))
    / ((u i - ℓ i + 1 : ℤ) : ℝ) := by
  rw [randBoxBabaiSuccessProb_def, randDetectorSuccessProb_eq_sum_detDetectorSuccessProb (fun i =>
    (hlu i).le) R σ (measurable_boxBabaiDetector ℓ u R)]
  have hterms : ∀ xbar ∈ bilsFinbox ℓ u, detDetectorSuccessProb R σ (boxBabaiDetector ℓ u R) xbar =
    ∏ i : Fin n, babaiCoordSuccessProb ℓ u xbar σ i (R i i) := fun xbar hxbar => by
    rw [← detBoxBabaiSuccessProb_def]
    exact detBoxBabaiSuccessProb_eq_prod hR hR_pos hσ hlu (mem_bilsBox_iff.mpr
      (mem_bilsFinbox_iff.mp hxbar))
  rw [Finset.sum_congr rfl hterms, bilsFinbox_eq_piFinset]
  have hprod_sum : (∑ xbar ∈ Fintype.piFinset (fun i => Finset.Icc (ℓ i) (u i)), ∏ i : Fin n,
    babaiCoordSuccessProb ℓ u xbar σ i (R i i)) = ∏ i : Fin n, ∑ k ∈ Finset.Icc (ℓ i) (u i), (if k =
    ℓ i then (1 + phiSigma σ (R i i)) / 2 else if k = u i then (1 + phiSigma σ (R i i)) / 2 else
    phiSigma σ (R i i)) := by
    have hba : ∀ (xbar : Fin n → ℤ) (i : Fin n), babaiCoordSuccessProb ℓ u xbar σ i (R i i) = if
      xbar i = ℓ i then (1 + phiSigma σ (R i i)) / 2 else if xbar i = u i then (1 + phiSigma σ (R i
      i)) / 2 else phiSigma σ (R i i) := fun xbar i => by rw [babaiCoordSuccessProb_def]; split_ifs
      <;> tauto
    simp_rw [hba]; exact (Finset.prod_univ_sum (fun i => Finset.Icc (ℓ i) (u i)) fun i k =>
      if k = ℓ i then (1 + phiSigma σ (R i i)) / 2
      else if k = u i then (1 + phiSigma σ (R i i)) / 2 else phiSigma σ (R i i)).symm
  rw [hprod_sum, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sum_Icc_ite_endpoints (hlu i), div_eq_inv_mul]; ring
/-- **Theorem 4 (Strict lower bound)** (`\label{t:PBBR}`): For `n ≥ 1`, `P^{\mathrm{OB}} <
P_{\mathrm{R}}^{\mathrm{BB}}`. -/
theorem ordBabaiSuccessProb_lt_randBoxBabaiSuccessProb {n : ℕ} [NeZero n] {ℓ u : Fin n → ℤ} {R :
    Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (hσ : 0
    < σ) (hlu : ∀ i, ℓ i < u i) : ordBabaiSuccessProb R σ < randBoxBabaiSuccessProb ℓ u R σ := by
  rw [ordBabaiSuccessProb_eq_prod hR hR_pos hσ, randBoxBabaiSuccessProb_eq_prod hR hR_pos hσ hlu]
  have hlt : ∀ i : Fin n, phiSigma σ (R i i) < (1 + ((u i - ℓ i : ℤ) : ℝ) * phiSigma σ (R i i)) /
    ((u i - ℓ i + 1 : ℤ) : ℝ) := fun i => by
    have hden : (0 : ℝ) < ((u i - ℓ i + 1 : ℤ) : ℝ) := by
      have := hlu i; exact_mod_cast (by omega : (0 : ℤ) < u i - ℓ i + 1)
    rw [lt_div_iff₀ hden]
    have hcast : ((u i - ℓ i + 1 : ℤ) : ℝ) = ((u i - ℓ i : ℤ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]; linarith [phiSigma_lt_one σ (R i i)]
  exact Finset.prod_lt_prod₀ (fun i _ => phiSigma_pos hσ (hR_pos i)) (fun i _ => (hlt i).le) ⟨0,
    Finset.mem_univ 0, hlt 0⟩
/-- **Theorem 4 (Expanding-box limit)** (`\label{t:PBBR}`): As `u_i - \ell_i \to \infty` for every
`i`, `P_{\mathrm{R}}^{\mathrm{BB}} \to P^{\mathrm{OB}}`. -/
theorem tendsto_randBoxBabaiSuccessProb_ordBabaiSuccessProb {n : ℕ} {ℓ_seq u_seq : ℕ → Fin n → ℤ} {R
    : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (hσ :
    0 < σ) (hlu : ∀ k i, ℓ_seq k i < u_seq k i) (htend : ∀ i, Tendsto (fun k => u_seq k i - ℓ_seq k
    i) atTop atTop) : Tendsto (fun k => randBoxBabaiSuccessProb (ℓ_seq k) (u_seq k) R σ) atTop (nhds
    (ordBabaiSuccessProb R σ)) := by
  have hrew : (fun k => randBoxBabaiSuccessProb (ℓ_seq k) (u_seq k) R σ) = fun k =>
      ∏ i : Fin n, (boxWeightAlpha (ℓ_seq k) (u_seq k) i +
        boxWeightBeta (ℓ_seq k) (u_seq k) i * phiSigma σ (R i i)) := by
    ext k; rw [randBoxBabaiSuccessProb_eq_prod hR hR_pos hσ (hlu k)]
    refine Finset.prod_congr rfl fun i _ => ?_; rw [boxWeightAlpha_def, boxWeightBeta_def]; ring
  rw [hrew, ordBabaiSuccessProb_eq_prod hR hR_pos hσ]; refine tendsto_finsetProd _ fun i _ => ?_
  simpa using (tendsto_boxWeightAlpha_zero htend i).add ((tendsto_boxWeightBeta_one hlu htend
    i).mul_const (phiSigma σ (R i i)))

/-! ### 4. Section III-A and Appendix F (`\label{ss:PBRPBB}`): Comparing Rounding and Babai -/

private theorem exp_neg_norm_mulVec_sq_div_eq_smul {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (ξ
    : Fin n → ℝ) : exp (-‖WithLp.toLp 2 (R *ᵥ ξ)‖ ^ 2 / (2 * σ ^ 2)) = exp (-‖WithLp.toLp 2 (((sqrt
    2 * σ)⁻¹ • R) *ᵥ ξ)‖ ^ 2) := by
  congr 1; rw [smul_mulVec, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [← Finset.mul_sum, inv_pow, mul_pow, sq_sqrt zero_le_two]; ring
private theorem det_div_sqrt_two_pi_mul_pow_eq_prod {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR :
    R.BlockTriangular id) (σ : ℝ) : R.det / (sqrt (2 * Real.pi) * σ) ^ n = ∏ i : Fin n, R i i /
    (sqrt (2 * Real.pi) * σ) := by
  have hpow : (∏ _i : Fin n, (sqrt (2 * Real.pi) * σ)) = (sqrt (2 * Real.pi) * σ) ^ n := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Matrix.det_of_isUpperTriangular hR, ← hpow, Finset.prod_div_distrib]
/-- Ordinary rounding vs. ordinary Babai success probability (`\cite[eq.~(20)]{Teu98a}`, Section
III-A): `P^{\mathrm{OR}} \le P^{\mathrm{OB}}`. -/
theorem ordRoundingSuccessProb_le_ordBabaiSuccessProb {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ}
    (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (hσ : 0 < σ) : ordRoundingSuccessProb R σ
    ≤ ordBabaiSuccessProb R σ := by
  let U : Matrix (Fin n) (Fin n) ℝ := (sqrt 2 * σ)⁻¹ • R
  have hU_tri : U.BlockTriangular id := fun i j hij => by
    change (sqrt 2 * σ)⁻¹ * R i j = 0; rw [hR hij, mul_zero]
  have hU_diag : ∀ i, 0 < U i i := fun i => by
    change 0 < (sqrt 2 * σ)⁻¹ * R i i; have := hR_pos i; positivity
  rw [ordRoundingSuccessProb_eq_integral hR hR_pos hσ, ordBabaiSuccessProb_eq_prod hR hR_pos hσ]
  simp_rw [exp_neg_norm_mulVec_sq_div_eq_smul R σ]
  have hle := integral_exp_neg_norm_upperTriangular_le_prod_Icc hU_tri hU_diag (fun _ : Fin n => (by
    norm_num : (0 : ℝ) < 1 / 2))
  have hneg : (-(1 / 2 : ℝ)) = -1 / 2 := by ring
  rw [hneg] at hle
  refine (mul_le_mul_of_nonneg_left hle (div_nonneg (det_pos_of_blockTriangular hR hR_pos).le (by
    positivity))).trans_eq ?_
  rw [det_div_sqrt_two_pi_mul_pow_eq_prod hR σ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hUi : ∀ t : ℝ, -(U i i ^ 2 * t ^ 2) = -((R i i / (sqrt 2 * σ)) ^ 2 * t ^ 2) := fun t =>
    by
    change -(((sqrt 2 * σ)⁻¹ * R i i) ^ 2 * t ^ 2) = _; ring
  simp_rw [hUi]
  have h1D := mul_setIntegral_symmChoiceInterval_exp_eq hσ (hR_pos i) (by norm_num : (0 : ℝ) ≤ 1 /
    2) true
  rw [symmChoiceInterval_true, hneg, show 2 * (1 / 2 : ℝ) * R i i = R i i by ring] at h1D
  simpa only [↓reduceIte] using h1D
/-- When `\hat{x}` lies in the strict interior of `\mathcal{B}` (`\ell_i < \hat{x}_i < u_i` for all
`i`), `P_{\mathrm{D}}^{\mathrm{BR}}(\hat{x}) \le P_{\mathrm{D}}^{\mathrm{BB}}(\hat{x})` (Section
III-A). -/
theorem detBoxRoundingSuccessProb_le_detBoxBabaiSuccessProb_of_interior {n : ℕ} {ℓ u xhat : Fin n →
    ℤ} {R : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i)
    (hσ : 0 < σ) (hint : ∀ i, ℓ i < xhat i ∧ xhat i < u i) : detBoxRoundingSuccessProb ℓ u R σ xhat
    ≤ detBoxBabaiSuccessProb ℓ u R σ xhat := by
  have hlu : ∀ i, ℓ i < u i := fun i => (hint i).1.trans (hint i).2
  have hxhat : xhat ∈ bilsBox ℓ u := mem_bilsBox_iff.mpr fun i => ⟨(hint i).1.le, (hint i).2.le⟩
  rw [(detBoxRoundingSuccessProb_eq_ordRoundingSuccessProb_iff hR hR_pos hσ hlu hxhat).mpr hint,
    (detBoxBabaiSuccessProb_eq_ordBabaiSuccessProb_iff hR hR_pos hσ hlu hxhat).mpr hint]
  exact ordRoundingSuccessProb_le_ordBabaiSuccessProb hR hR_pos hσ
/-- **Theorem 9** (`\label{t:PBRPBB}`, `\eqref{e:PBRPBB}`, Appendix F `\label{ss:PBRPBB}`): For
`\hat{x}` uniformly distributed over `\mathcal{B}` independent of `\tilde{v}`,
`P_{\mathrm{R}}^{\mathrm{BR}} \le P_{\mathrm{R}}^{\mathrm{BB}}`. -/
theorem randBoxRoundingSuccessProb_le_randBoxBabaiSuccessProb {n : ℕ} {ℓ u : Fin n → ℤ} {R : Matrix
    (Fin n) (Fin n) ℝ} {σ : ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (hσ : 0 < σ)
    (hlu : ∀ i, ℓ i < u i) :
    randBoxRoundingSuccessProb ℓ u R σ ≤ randBoxBabaiSuccessProb ℓ u R σ := by
  let U : Matrix (Fin n) (Fin n) ℝ := (sqrt 2 * σ)⁻¹ • R
  have hU_tri : U.BlockTriangular id := fun i j hij => by
    change (sqrt 2 * σ)⁻¹ * R i j = 0; rw [hR hij, mul_zero]
  have hU_diag : ∀ i, 0 < U i i := fun i => by
    change 0 < (sqrt 2 * σ)⁻¹ * R i i; have := hR_pos i; positivity
  rw [randBoxRoundingSuccessProb_eq_sum_choice_integral hR hR_pos hσ hlu,
    randBoxBabaiSuccessProb_eq_prod hR hR_pos hσ hlu]
  simp_rw [exp_neg_norm_mulVec_sq_div_eq_smul R σ]
  have hsum_le : (∑ b : Fin n → Bool, (∏ i : Fin n, if b i then boxWeightBeta ℓ u i else
    boxWeightAlpha ℓ u i) * ∫ ξ in Set.pi univ (fun i => symmChoiceInterval (1 / 2) (b i)), exp
    (-‖WithLp.toLp 2 (U *ᵥ ξ)‖ ^ 2)) ≤ ∑ b : Fin n → Bool, (∏ i : Fin n, if b i then boxWeightBeta ℓ
    u i else boxWeightAlpha ℓ u i) * ∏ i : Fin n, ∫ t in symmChoiceInterval (1 / 2) (b i), exp (-(U
    i i ^ 2 * t ^ 2)) := by
    refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
      (integral_exp_neg_norm_upperTriangular_le_prod_choice hU_tri hU_diag (fun _ => (by norm_num :
      (0 : ℝ) < 1 / 2)) b) ?_
    refine Finset.prod_nonneg fun i _ => ?_
    split_ifs; exacts [(boxWeightBeta_pos (hlu i)).le, (boxWeightAlpha_pos (hlu i)).le]
  refine (mul_le_mul_of_nonneg_left hsum_le (div_nonneg (det_pos_of_blockTriangular hR hR_pos).le
    (by positivity))).trans_eq ?_
  rw [det_div_sqrt_two_pi_mul_pow_eq_prod hR σ, Finset.mul_sum]
  have hterm : ∀ b : Fin n → Bool, (∏ i : Fin n, R i i / (sqrt (2 * Real.pi) * σ)) * ((∏ i : Fin n,
    if b i then boxWeightBeta ℓ u i else boxWeightAlpha ℓ u i) * ∏ i : Fin n, ∫ t in
    symmChoiceInterval (1 / 2) (b i), exp (-(U i i ^ 2 * t ^ 2))) = ∏ i : Fin n, (if b i then
    boxWeightBeta ℓ u i else boxWeightAlpha ℓ u i) * (if b i then phiSigma σ (R i i) else 1) := fun
    b => by
    rw [← mul_assoc, mul_comm (∏ i : Fin n, R i i / (sqrt (2 * Real.pi) * σ)), mul_assoc, ←
      Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_; congr 1
    have hUi : ∀ t : ℝ, -(U i i ^ 2 * t ^ 2) = -((R i i / (sqrt 2 * σ)) ^ 2 * t ^ 2) := fun t => by
      change -(((sqrt 2 * σ)⁻¹ * R i i) ^ 2 * t ^ 2) = _; ring
    simp_rw [hUi]
    have h1D := mul_setIntegral_symmChoiceInterval_exp_eq hσ (hR_pos i) (by norm_num : (0 : ℝ) ≤ 1 /
      2) (b i)
    rw [show 2 * (1 / 2 : ℝ) * R i i = R i i by ring] at h1D; exact h1D
  simp_rw [hterm]; have hprod_sum := Fintype.prod_sum fun (i : Fin n) (b : Bool) =>
    (if b then boxWeightBeta ℓ u i else boxWeightAlpha ℓ u i) *
      (if b then phiSigma σ (R i i) else 1)
  rw [← hprod_sum]; refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, boxWeightAlpha_def, boxWeightBeta_def]
  simp only [Bool.false_eq_true, ↓reduceIte]; ring

end Papers.arxiv_2108_00492
