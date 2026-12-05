module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Hanin, "Random neural networks in the
   infinite width limit as Gaussian processes", arXiv:2107.01562,
   https://arxiv.org/abs/2107.01562, DOI: https://doi.org/10.1214/23-aap1933. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2107_01562.NetworkDefs

import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2107_01562.ConditionalGaussian
import Papers.arxiv_2107_01562.MomentsAndPrep

/-!
# Lindeberg Column-Swapping Bound and Smooth Compactly Supported Test Criterion

Vectorized finite-dimensional network outputs, third-order Taylor remainder estimates for compactly
supported $C^3$ test functions, the Lindeberg column-swapping comparison between non-Gaussian and
Gaussian final-layer weights, its uniform infinite-width vanishing corollary, and the smooth
compactly supported test-function criterion for weak convergence of probability measures on
finite-dimensional real normed spaces.

## Main declarations

- **Vectorized output**: `Papers.«arxiv-2107.01562».preActMatrix`,
  `Papers.«arxiv-2107.01562».preActMatrix_def`, `Papers.«arxiv-2107.01562».preActMatrix_apply`,
  `Papers.«arxiv-2107.01562».continuous_preActMatrix`,
  `Papers.«arxiv-2107.01562».measurable_preActMatrix`.
- **Third-order Taylor remainder**:
  `Papers.«arxiv-2107.01562».exists_taylor_remainder_three_bound`.
- **Lindeberg column-swapping bound**: `Papers.«arxiv-2107.01562».lindebergObs`,
  `Papers.«arxiv-2107.01562».lindebergObs_def`,
  `Papers.«arxiv-2107.01562».continuous_lindebergObs`,
  `Papers.«arxiv-2107.01562».exists_poly_bound_lindebergObs`,
  `Papers.«arxiv-2107.01562».lindeberg_swap_bound`,
  `Papers.«arxiv-2107.01562».lindeberg_swap_bound_uniform`.
- **Smooth compactly supported weak-convergence criterion**:
  `Papers.«arxiv-2107.01562».tendsto_probabilityMeasure_of_forall_contDiff_hasCompactSupport`.

## Source correspondence

Formalizes the smooth test-function weak-convergence reduction and the Lindeberg swapping lemma
from Section 2.1.3 of Boris Hanin, *Random Neural Networks in the Infinite Width Limit
as Gaussian Processes* (`NN_GP.tex`):

- Smooth compactly supported weak-convergence criterion (Section 2.1.3):
  `tendsto_probabilityMeasure_of_forall_contDiff_hasCompactSupport`.
- Lemma 2.5 and reduction of Eq. (2.15) to Eq. (2.19):
  `lindebergObs`, `lindeberg_swap_bound`, `lindeberg_swap_bound_uniform`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators ContDiff

namespace Papers.arxiv_2107_01562

/-! ### 1. Vectorized network output -/

section PreActMatrix

/-- Vectorized network output matrix `z_A^{(L+1)} ∈ ℝ^{nOut × |ι|}` collecting all output neuron
pre-activations across an indexed family of inputs `x`. -/
noncomputable def preActMatrix (σ : ℝ → ℝ) (C_W : ℝ) {n₀ nOut L : ℕ}
    (w : Fin L → ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n₀))
    (θ : NetParams (fullWidths n₀ nOut w)) :
    EuclideanSpace ℝ (Fin nOut × ι) :=
  WithLp.toLp 2 fun p : Fin nOut × ι ↦
    preAct σ C_W (fullWidths n₀ nOut w) θ (x p.2)
      (Fin.cast (fullWidths_last n₀ nOut w).symm p.1)

theorem preActMatrix_def (σ : ℝ → ℝ) (C_W : ℝ) {n₀ nOut L : ℕ}
    (w : Fin L → ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n₀))
    (θ : NetParams (fullWidths n₀ nOut w)) :
    preActMatrix σ C_W w x θ =
      WithLp.toLp 2 fun p : Fin nOut × ι ↦
        preAct σ C_W (fullWidths n₀ nOut w) θ (x p.2)
          (Fin.cast (fullWidths_last n₀ nOut w).symm p.1) := rfl

@[simp, grind =]
theorem preActMatrix_apply (σ : ℝ → ℝ) (C_W : ℝ) {n₀ nOut L : ℕ}
    (w : Fin L → ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n₀))
    (θ : NetParams (fullWidths n₀ nOut w)) (p : Fin nOut × ι) :
    preActMatrix σ C_W w x θ p =
      preAct σ C_W (fullWidths n₀ nOut w) θ (x p.2)
        (Fin.cast (fullWidths_last n₀ nOut w).symm p.1) := rfl

/-- `θ ↦ preActMatrix σ C_W w x θ` is continuous whenever `σ` is continuous. -/
theorem continuous_preActMatrix {σ : ℝ → ℝ} (hσ : Continuous σ) (C_W : ℝ) {n₀ nOut L : ℕ}
    (w : Fin L → ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    Continuous (preActMatrix (nOut := nOut) σ C_W w x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ ?_)
  exact (PiLp.continuous_apply 2 _ _).comp
    ((continuous_preAct_uncurry hσ C_W (fullWidths n₀ nOut w)).comp
      (continuous_id.prodMk continuous_const))

/-- `θ ↦ preActMatrix σ C_W w x θ` is Borel measurable whenever `σ` is measurable. -/
theorem measurable_preActMatrix {σ : ℝ → ℝ} (hσ : Measurable σ) (C_W : ℝ) {n₀ nOut L : ℕ}
    (w : Fin L → ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    Measurable (preActMatrix (nOut := nOut) σ C_W w x) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun p ↦
    measurable_preAct_apply hσ C_W (fullWidths n₀ nOut w) (x p.2) _)

end PreActMatrix

/-! ### 2. Third-order Taylor remainder for compactly supported $C^3$ functions -/

section TaylorThree

/-- Uniform cubic remainder bound in the second-order Taylor expansion of a compactly supported
`C^3` real-valued function on a real normed space. -/
theorem exists_taylor_remainder_three_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ 3 g) (hg_supp : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Z H : E,
      |g (Z + H) - (g Z + fderiv ℝ g Z H + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 g Z ![H, H])| ≤
        M * ‖H‖ ^ 3 := by
  obtain ⟨C₀, hC₀⟩ := (hg_supp.iteratedFDeriv 3).exists_bound_of_continuous
    (hg.continuous_iteratedFDeriv (by simp : (3 : ℕ∞ω) ≤ 3))
  set C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hC_bd : ∀ y : E, ‖iteratedFDeriv ℝ 3 g y‖ ≤ C := fun y ↦ (hC₀ y).trans (le_max_left C₀ 0)
  refine ⟨C / 2, by positivity, fun Z H ↦ ?_⟩
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) H
  let gZ : E → ℝ := fun u ↦ g (Z + u)
  have hgZ : ContDiff ℝ 3 gZ := hg.comp (contDiff_const.add contDiff_id)
  let φ : ℝ → ℝ := gZ ∘ L
  have hφ : ContDiff ℝ 3 φ := hgZ.comp L.contDiff
  have hiter : ∀ (k : ℕ), k ≤ 3 → ∀ t : ℝ,
      iteratedDeriv k φ t = iteratedFDeriv ℝ k g (Z + t • H) (fun _ : Fin k ↦ H) := by
    intro k hk t
    have hle : (k : ℕ∞ω) ≤ 3 := by exact_mod_cast hk
    rw [iteratedDeriv_eq_iteratedFDeriv]
    change (iteratedFDeriv ℝ k (gZ ∘ L) t) (fun _ : Fin k ↦ 1) = _
    rw [L.iteratedFDeriv_comp_right hgZ t hle]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, L,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    change iteratedFDeriv ℝ k (fun u ↦ g (Z + u)) (t • H) (fun _ : Fin k ↦ H) = _
    rw [iteratedFDeriv_comp_add_left k Z (t • H)]
  have hwithin : ∀ (k : ℕ), k ≤ 3 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin k φ (Set.Icc 0 1) t =
        iteratedFDeriv ℝ k g (Z + t • H) (fun _ : Fin k ↦ H) := fun k hk t ht ↦ by
    have hle : (k : ℕ∞ω) ≤ 3 := by exact_mod_cast hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hφ.contDiffAt.of_le hle) ht]
    exact hiter k hk t
  have hrem := taylor_mean_remainder_bound (f := φ) (a := 0) (b := 1) (n := 2) (C := C * ‖H‖ ^ 3)
    hφ.contDiffOn (Set.right_mem_Icc.mpr zero_le_one)
    fun t ht ↦ by
      rw [hwithin 3 le_rfl t ht]
      refine ((iteratedFDeriv ℝ 3 g (Z + t • H)).le_opNorm (fun _ : Fin 3 ↦ H)).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (hC_bd (Z + t • H)) (pow_nonneg (norm_nonneg H) 3)
  have htay : taylorWithinEval φ 2 (Set.Icc 0 1) 0 1 =
      g Z + fderiv ℝ g Z H + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 g Z ![H, H] := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    have h0 : φ 0 = g Z := by simp [φ, gZ, L]
    have h1 : iteratedDerivWithin 1 φ (Set.Icc 0 1) 0 = fderiv ℝ g Z H := by
      rw [hwithin 1 (by norm_num) 0 (Set.left_mem_Icc.mpr zero_le_one), zero_smul, add_zero,
        iteratedFDeriv_one_apply]
    have h2 : iteratedDerivWithin 2 φ (Set.Icc 0 1) 0 = iteratedFDeriv ℝ 2 g Z ![H, H] := by
      rw [hwithin 2 (by norm_num) 0 (Set.left_mem_Icc.mpr zero_le_one), zero_smul, add_zero]
      congr 1; ext i; fin_cases i <;> rfl
    rw [h0, h1, h2]
    norm_num [Nat.factorial]
  have hφ1 : φ 1 = g (Z + H) := by simp [φ, gZ, L]
  rw [hφ1, htay, Real.norm_eq_abs] at hrem
  refine hrem.trans_eq ?_
  norm_num [Nat.factorial]; ring

end TaylorThree

/-! ### 3. Lindeberg column-swapping bound -/

section Lindeberg

/-- Degree-3 collective observable integrand `z ↦ (∑ α, |σ (z α)|) ^ 3` appearing in the
Lindeberg column-swapping bound. -/
noncomputable def lindebergObs (σ : ℝ → ℝ) {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℝ ι) : ℝ :=
  (∑ α : ι, |σ (z α)|) ^ 3

theorem lindebergObs_def (σ : ℝ → ℝ) {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ ι) :
    lindebergObs σ z = (∑ α : ι, |σ (z α)|) ^ 3 := rfl

/-- `lindebergObs σ` is continuous whenever `σ` is continuous. -/
theorem continuous_lindebergObs {σ : ℝ → ℝ} (hσ : Continuous σ) {ι : Type*} [Fintype ι] :
    Continuous (lindebergObs σ (ι := ι)) :=
  (continuous_finsetSum _ fun α _ ↦ (hσ.comp (PiLp.continuous_apply 2 _ α)).abs).pow 3

/-- `lindebergObs σ` is polynomially bounded whenever `σ` satisfies `IsPolyBoundedAbsCont`. -/
theorem exists_poly_bound_lindebergObs {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {ι : Type*} [Fintype ι] :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ z : EuclideanSpace ℝ ι, |lindebergObs σ z| ≤ C * (1 + ‖z‖ ^ k) := by
  obtain ⟨C₀, k₀, hC₀, hbd⟩ := hσ.exists_nat_poly_bound
  refine ⟨8 * ((Fintype.card ι : ℝ) * C₀) ^ 3, 3 * k₀, by positivity, fun z ↦ ?_⟩
  have hsum_nn : 0 ≤ ∑ α : ι, |σ (z α)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [lindebergObs_def, abs_of_nonneg (pow_nonneg hsum_nn 3)]
  have hsum_le : ∑ α : ι, |σ (z α)| ≤ ((Fintype.card ι : ℝ) * C₀) * (1 + ‖z‖ ^ k₀) := by
    calc ∑ α : ι, |σ (z α)|
        ≤ ∑ _α : ι, C₀ * (1 + ‖z‖ ^ k₀) := Finset.sum_le_sum fun α _ ↦ (hbd (z α)).trans <|
            mul_le_mul_of_nonneg_left (add_le_add_right
              (pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le z α) k₀) 1) hC₀
      _ = ((Fintype.card ι : ℝ) * C₀) * (1 + ‖z‖ ^ k₀) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hcube : (1 + ‖z‖ ^ k₀) ^ 3 ≤ 8 * (1 + ‖z‖ ^ (3 * k₀)) := by
    set u : ℝ := ‖z‖ ^ k₀
    have hu : 0 ≤ u := by positivity
    have hmax : (max 1 u) ^ 3 ≤ 1 + u ^ 3 := by
      rcases le_total u 1 with h | h
      · rw [max_eq_left h, one_pow]; exact le_add_of_nonneg_right (by positivity)
      · rw [max_eq_right h]; linarith
    have hpow : u ^ 3 = ‖z‖ ^ (3 * k₀) := by rw [← pow_mul, mul_comm k₀ 3]
    calc (1 + u) ^ 3 ≤ (2 * max 1 u) ^ 3 := pow_le_pow_left₀ (by positivity)
          (by linarith [le_max_left 1 u, le_max_right 1 u]) 3
      _ = 8 * (max 1 u) ^ 3 := by ring
      _ ≤ 8 * (1 + u ^ 3) := by linarith
      _ = 8 * (1 + ‖z‖ ^ (3 * k₀)) := by rw [hpow]
  calc (∑ α : ι, |σ (z α)|) ^ 3
      ≤ (((Fintype.card ι : ℝ) * C₀) * (1 + ‖z‖ ^ k₀)) ^ 3 :=
        pow_le_pow_left₀ hsum_nn hsum_le 3
    _ = ((Fintype.card ι : ℝ) * C₀) ^ 3 * (1 + ‖z‖ ^ k₀) ^ 3 := mul_pow _ _ 3
    _ ≤ ((Fintype.card ι : ℝ) * C₀) ^ 3 * (8 * (1 + ‖z‖ ^ (3 * k₀))) :=
        mul_le_mul_of_nonneg_left hcube (by positivity)
    _ = 8 * ((Fintype.card ι : ℝ) * C₀) ^ 3 * (1 + ‖z‖ ^ (3 * k₀)) := by ring

private lemma euclidean_norm_le_sum_abs {κ : Type*} [Fintype κ] (v : EuclideanSpace ℝ κ) :
    ‖v‖ ≤ ∑ i : κ, |v i| := by
  have hsum_nn : 0 ≤ ∑ i : κ, |v i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : κ, |v i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsub : ∑ i : κ, |v i| ^ 2 ≤ ∑ i : κ, ∑ j : κ, |v i| * |v j| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [sq]
      exact Finset.single_le_sum (f := fun j ↦ |v i| * |v j|)
        (fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    simpa only [Real.norm_eq_abs, sq, Finset.sum_mul_sum] using hsub
  exact le_of_sq_le_sq hsq hsum_nn

private lemma sum_abs_pow_three_le {κ : Type*} [Fintype κ] (f : κ → ℝ) :
    (∑ i : κ, |f i|) ^ 3 ≤ (Fintype.card κ : ℝ) ^ 2 * ∑ i : κ, |f i| ^ 3 := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := (Finset.univ : Finset κ))
    (f := fun i ↦ |f i|) (by norm_num : (1 : ℝ) ≤ (3 : ℝ)) (fun _ _ ↦ abs_nonneg _)
  norm_num [Finset.card_univ] at h
  simpa only [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, Real.rpow_natCast] using h

private lemma measurePreserving_update_row {nPrev : ℕ} (k : Fin nPrev)
    (m : Fin nPrev → Measure ℝ) [∀ j, IsProbabilityMeasure (m j)]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun q : ℝ × (Fin nPrev → ℝ) ↦ Function.update q.2 k q.1)
      (ρ.prod (Measure.pi m)) (Measure.pi (Function.update m k ρ)) := by
  have hprob_upd : ∀ j : Fin nPrev, IsProbabilityMeasure (Function.update m k ρ j) := fun j ↦ by
    by_cases hj : j = k
    · subst hj; simpa using ‹IsProbabilityMeasure ρ›
    · simpa [Function.update_of_ne hj] using ‹∀ j, IsProbabilityMeasure (m j)› j
  have hmeas : Measurable (fun q : ℝ × (Fin nPrev → ℝ) ↦ Function.update q.2 k q.1) := by
    refine Measurable.of_eval fun j ↦ ?_
    by_cases hj : j = k
    · subst hj; simpa using measurable_fst
    · simpa [hj, Function.comp_def] using (measurable_pi_apply j).comp measurable_snd
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun q : ℝ × (Fin nPrev → ℝ) ↦ Function.update q.2 k q.1) ⁻¹' Set.univ.pi s =
      s k ×ˢ Set.univ.pi (Function.update s k Set.univ) := by
    ext ⟨u, w⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h ↦ ⟨by simpa using h k, fun j ↦ ?_⟩, fun ⟨hu, hw⟩ j ↦ ?_⟩
    · by_cases hj : j = k
      · subst hj; simp
      · simpa [hj] using h j
    · by_cases hj : j = k
      · subst hj; simpa using hu
      · simpa [hj] using hw j
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod : ∏ j : Fin nPrev, m j (Function.update s k Set.univ j) =
      ∏ j ∈ Finset.univ.erase k, m j (s j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [Function.update_self, measure_univ, one_mul]
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod, ← Finset.mul_prod_erase Finset.univ (fun j ↦ Function.update m k ρ j (s j))
    (Finset.mem_univ k), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma measurePreserving_setColWeight {nPrev nOut : ℕ} (k : Fin nPrev)
    (m : Fin nPrev → Measure ℝ) [∀ j, IsProbabilityMeasure (m j)]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    MeasurePreserving
      (fun q : (Fin nOut → ℝ) × (Fin nOut → Fin nPrev → ℝ) ↦
        fun i ↦ Function.update (q.2 i) k (q.1 i))
      ((Measure.pi fun _ : Fin nOut ↦ ρ).prod (Measure.pi fun _ : Fin nOut ↦ Measure.pi m))
      (Measure.pi fun _ : Fin nOut ↦ Measure.pi (Function.update m k ρ)) := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow ℝ (Fin nPrev → ℝ) (Fin nOut)
    (fun _ ↦ ρ) (fun _ ↦ Measure.pi m)).symm
  have hrow := measurePreserving_update_row k m ρ
  have h2 : MeasurePreserving
      (fun f : Fin nOut → ℝ × (Fin nPrev → ℝ) ↦ fun i ↦ Function.update (f i).2 k (f i).1)
      (Measure.pi fun _ : Fin nOut ↦ ρ.prod (Measure.pi m))
      (Measure.pi fun _ : Fin nOut ↦ Measure.pi (Function.update m k ρ)) :=
    ⟨Measurable.of_eval fun i ↦ hrow.measurable.comp (measurable_pi_apply i), by
      rw [Measure.pi_map_pi fun _ ↦ hrow.aemeasurable]; simp_rw [hrow.map_eq]⟩
  have hcomp :
      (fun q : (Fin nOut → ℝ) × (Fin nOut → Fin nPrev → ℝ) ↦
        fun i ↦ Function.update (q.2 i) k (q.1 i)) =
      (fun f : Fin nOut → ℝ × (Fin nPrev → ℝ) ↦ fun i ↦ Function.update (f i).2 k (f i).1) ∘
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin nPrev → ℝ) (Fin nOut)).symm := by
    ext q i j; rfl
  rw [hcomp]
  exact h2.comp h1

private def setCol {nPrev nOut : ℕ} (k : Fin nPrev) (v : Fin nOut → ℝ)
    (p : LayerParams nPrev nOut) : LayerParams nPrev nOut :=
  (fun i ↦ Function.update (p.1 i) k (v i), p.2)

private noncomputable def hybridRowMeasure (μ ν : Measure ℝ) (nPrev m : ℕ) :
    Measure (Fin nPrev → ℝ) :=
  Measure.pi fun j : Fin nPrev ↦ if j.1 < m then ν else μ

private noncomputable def layerSwapMeasure (μ ν : Measure ℝ) (C_b : ℝ≥0) (nPrev nOut m : ℕ) :
    Measure (LayerParams nPrev nOut) :=
  (Measure.pi fun _ : Fin nOut ↦ hybridRowMeasure μ ν nPrev m).prod
    (Measure.pi fun _ : Fin nOut ↦ gaussianReal 0 C_b)

private instance instIsProbabilityMeasureHybridRowMeasure (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (nPrev m : ℕ) :
    IsProbabilityMeasure (hybridRowMeasure μ ν nPrev m) := by
  have : ∀ j : Fin nPrev, IsProbabilityMeasure (if j.1 < m then ν else μ) := fun j ↦ by
    split_ifs <;> infer_instance
  rw [hybridRowMeasure]; infer_instance

private instance instIsProbabilityMeasureLayerSwapMeasure (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (C_b : ℝ≥0) (nPrev nOut m : ℕ) :
    IsProbabilityMeasure (layerSwapMeasure μ ν C_b nPrev nOut m) := by
  rw [layerSwapMeasure]; infer_instance

private lemma layerSwapMeasure_zero (μ ν : Measure ℝ) (C_b : ℝ≥0) (nPrev nOut : ℕ) :
    layerSwapMeasure μ ν C_b nPrev nOut 0 = layerMeasure μ C_b nPrev nOut := by
  simp [layerSwapMeasure, hybridRowMeasure, layerMeasure_def]

private lemma layerSwapMeasure_last (μ ν : Measure ℝ) (C_b : ℝ≥0) (nPrev nOut : ℕ) :
    layerSwapMeasure μ ν C_b nPrev nOut nPrev = layerMeasure ν C_b nPrev nOut := by
  simp only [layerSwapMeasure, hybridRowMeasure, layerMeasure_def]
  congr 1; congr 1; funext _; congr 1; funext j; exact ite_eq_left j.isLt

private lemma measurePreserving_setCol {nPrev nOut : ℕ} (k : Fin nPrev)
    (μ ν ρ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] (C_b : ℝ≥0) :
    MeasurePreserving
      (fun q : (Fin nOut → ℝ) × LayerParams nPrev nOut ↦ setCol k q.1 q.2)
      ((Measure.pi fun _ : Fin nOut ↦ ρ).prod (layerSwapMeasure μ ν C_b nPrev nOut k.1))
      ((Measure.pi fun _ : Fin nOut ↦
          Measure.pi (Function.update (fun j : Fin nPrev ↦ if j.1 < k.1 then ν else μ) k ρ)).prod
        (Measure.pi fun _ : Fin nOut ↦ gaussianReal 0 C_b)) := by
  let m : Fin nPrev → Measure ℝ := fun j ↦ if j.1 < k.1 then ν else μ
  have hm : ∀ j : Fin nPrev, IsProbabilityMeasure (m j) := fun j ↦ by
    dsimp only [m]; split_ifs <;> infer_instance
  have hassoc := MeasureTheory.measurePreserving_prodAssoc
    (μa := Measure.pi fun _ : Fin nOut ↦ ρ)
    (μb := Measure.pi fun _ : Fin nOut ↦ Measure.pi m)
    (μc := Measure.pi fun _ : Fin nOut ↦ gaussianReal 0 C_b)
  have hprod := (measurePreserving_setColWeight (nOut := nOut) k m ρ).prod
    (MeasurePreserving.id (Measure.pi fun _ : Fin nOut ↦ gaussianReal 0 C_b))
  have hcomp :
      (fun q : (Fin nOut → ℝ) × LayerParams nPrev nOut ↦ setCol k q.1 q.2) =
      Prod.map (fun r : (Fin nOut → ℝ) × (Fin nOut → Fin nPrev → ℝ) ↦
          fun i ↦ Function.update (r.2 i) k (r.1 i)) id ∘
        (MeasurableEquiv.prodAssoc (α := Fin nOut → ℝ)
          (β := Fin nOut → Fin nPrev → ℝ) (γ := Fin nOut → ℝ)).symm :=
    rfl
  rw [hcomp]
  exact hprod.comp hassoc.symm

private lemma measurePreserving_setCol_left {nPrev nOut : ℕ} (k : Fin nPrev)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (C_b : ℝ≥0) :
    MeasurePreserving
      (fun q : (Fin nOut → ℝ) × LayerParams nPrev nOut ↦ setCol k q.1 q.2)
      ((Measure.pi fun _ : Fin nOut ↦ μ).prod (layerSwapMeasure μ ν C_b nPrev nOut k.1))
      (layerSwapMeasure μ ν C_b nPrev nOut k.1) := by
  have hupd : Function.update (fun j : Fin nPrev ↦ if j.1 < k.1 then ν else μ) k μ =
      fun j : Fin nPrev ↦ if j.1 < k.1 then ν else μ := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  simpa only [layerSwapMeasure, hybridRowMeasure, hupd] using
    measurePreserving_setCol (nOut := nOut) k μ ν μ C_b

private lemma measurePreserving_setCol_right {nPrev nOut : ℕ} (k : Fin nPrev)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (C_b : ℝ≥0) :
    MeasurePreserving
      (fun q : (Fin nOut → ℝ) × LayerParams nPrev nOut ↦ setCol k q.1 q.2)
      ((Measure.pi fun _ : Fin nOut ↦ ν).prod (layerSwapMeasure μ ν C_b nPrev nOut k.1))
      (layerSwapMeasure μ ν C_b nPrev nOut (k.1 + 1)) := by
  have hupd : Function.update (fun j : Fin nPrev ↦ if j.1 < k.1 then ν else μ) k ν =
      fun j : Fin nPrev ↦ if j.1 < k.1 + 1 then ν else μ := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · rw [Function.update_of_ne hj]
      have hiff : j.1 < k.1 ↔ j.1 < k.1 + 1 := by
        have hne : j.1 ≠ k.1 := fun h ↦ hj (Fin.ext h)
        omega
      simp [hiff]
  simpa only [layerSwapMeasure, hybridRowMeasure, hupd] using
    measurePreserving_setCol (nOut := nOut) k μ ν ν C_b

private lemma continuousMultilinearMap_fin2_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ) {n : ℕ} (v : Fin n → ℝ) (e : Fin n → E) :
    B ![∑ i : Fin n, v i • e i, ∑ j : Fin n, v j • e j] =
      ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * B ![e i, e j] := by
  have h1 : ∀ y : E, B ![∑ i : Fin n, v i • e i, y] = ∑ i : Fin n, v i * B ![e i, y] := fun y ↦ by
    have hupd : ![∑ i : Fin n, v i • e i, y] =
        Function.update ![0, y] (0 : Fin 2) (∑ i : Fin n, v i • e i) := by
      ext m; fin_cases m <;> rfl
    rw [hupd]
    change B.toMultilinearMap (Function.update ![0, y] 0 (∑ i : Fin n, v i • e i)) = _
    rw [B.toMultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [B.toMultilinearMap.map_update_smul, smul_eq_mul]
    have harg : Function.update ![0, y] (0 : Fin 2) (e i) = ![e i, y] := by
      ext m; fin_cases m <;> rfl
    rw [harg]; rfl
  have h2 : ∀ x : E, B ![x, ∑ j : Fin n, v j • e j] = ∑ j : Fin n, v j * B ![x, e j] := fun x ↦ by
    have hupd : ![x, ∑ j : Fin n, v j • e j] =
        Function.update ![x, 0] (1 : Fin 2) (∑ j : Fin n, v j • e j) := by
      ext m; fin_cases m <;> rfl
    rw [hupd]
    change B.toMultilinearMap (Function.update ![x, 0] 1 (∑ j : Fin n, v j • e j)) = _
    rw [B.toMultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [B.toMultilinearMap.map_update_smul, smul_eq_mul]
    have harg : Function.update ![x, 0] (1 : Fin 2) (e j) = ![x, e j] := by
      ext m; fin_cases m <;> rfl
    rw [harg]; rfl
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integral_pi_eval_eq_zero {ρ : Measure ℝ} (hρ : IsCenteredUnitVarAllMoments ρ)
    {n : ℕ} (i : Fin n) :
    ∫ v : Fin n → ℝ, v i ∂(Measure.pi fun _ : Fin n ↦ ρ) = 0 := by
  have _ := hρ.isProbabilityMeasure
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ ρ) i
  have him := integral_map hmp.aemeasurable (aestronglyMeasurable_id (μ := (Measure.pi _).map _))
  rw [hmp.map_eq] at him
  simpa [hρ.2.1] using him.symm

private lemma integral_pi_eval_mul_eval {ρ : Measure ℝ} (hρ : IsCenteredUnitVarAllMoments ρ)
    {n : ℕ} (i j : Fin n) :
    ∫ v : Fin n → ℝ, v i * v j ∂(Measure.pi fun _ : Fin n ↦ ρ) = if i = j then 1 else 0 := by
  have _ := hρ.isProbabilityMeasure
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ρ
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ ρ) i
    have hasm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (P.map (Function.eval i)) := by
      rw [hmp.map_eq]; exact (continuous_pow 2).aestronglyMeasurable
    have him := integral_map hmp.aemeasurable hasm
    rw [hmp.map_eq] at him
    change ∫ v : Fin n → ℝ, v i * v i ∂P = 1
    simp_rw [← sq]
    exact him.symm.trans hρ.2.2.1
  · rw [ite_eq_right hij]
    have hind : (Function.eval i : (Fin n → ℝ) → ℝ) ⟂ᵢ[P] (Function.eval j) :=
      (iIndepFun_pi (μ := fun _ : Fin n ↦ ρ) fun _ ↦ aemeasurable_id).indepFun hij
    rw [hind.integral_fun_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable,
      integral_pi_eval_eq_zero hρ i, zero_mul]

private lemma integral_pi_abs_eval_pow_three {ρ : Measure ℝ} (hρ : IsCenteredUnitVarAllMoments ρ)
    {n : ℕ} (i : Fin n) :
    ∫ v : Fin n → ℝ, |v i| ^ 3 ∂(Measure.pi fun _ : Fin n ↦ ρ) = ∫ u : ℝ, |u| ^ 3 ∂ρ := by
  have _ := hρ.isProbabilityMeasure
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ ρ) i
  have hasm : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ 3)
      ((Measure.pi fun _ : Fin n ↦ ρ).map (Function.eval i)) := by
    rw [hmp.map_eq]; exact (continuous_abs.pow 3).aestronglyMeasurable
  have him := integral_map hmp.aemeasurable hasm
  rw [hmp.map_eq] at him
  exact him.symm

private lemma single_step_taylor_swap_bound {nOut : ℕ} {ι : Type*} [Fintype ι]
    {μ ν : Measure ℝ} (hμ : IsCenteredUnitVarAllMoments μ) (hν : IsCenteredUnitVarAllMoments ν)
    {g : EuclideanSpace ℝ (Fin nOut × ι) → ℝ} (hg : ContDiff ℝ 3 g)
    (hg_supp : HasCompactSupport g) {M : ℝ} (hM_nn : 0 ≤ M)
    (hTaylor : ∀ Z H : EuclideanSpace ℝ (Fin nOut × ι),
      |g (Z + H) - (g Z + fderiv ℝ g Z H + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 g Z ![H, H])| ≤
        M * ‖H‖ ^ 3)
    {c : ℝ} (hc : 0 ≤ c) (u : ι → ℝ) (Z : EuclideanSpace ℝ (Fin nOut × ι)) :
    |∫ v : Fin nOut → ℝ,
        g (Z + WithLp.toLp 2 fun idx : Fin nOut × ι ↦ c * v idx.1 * u idx.2)
          ∂(Measure.pi fun _ ↦ μ) -
      ∫ v : Fin nOut → ℝ,
        g (Z + WithLp.toLp 2 fun idx : Fin nOut × ι ↦ c * v idx.1 * u idx.2)
          ∂(Measure.pi fun _ ↦ ν)| ≤
      M * (∫ t : ℝ, |t| ^ 3 ∂μ + ∫ t : ℝ, |t| ^ 3 ∂ν) * c ^ 3 * (nOut : ℝ) ^ 3 *
        (∑ α : ι, |u α|) ^ 3 := by
  have _ := hμ.isProbabilityMeasure; have _ := hν.isProbabilityMeasure
  obtain ⟨B_g, hBg⟩ := hg_supp.exists_bound_of_continuous hg.continuous
  let H : (Fin nOut → ℝ) → EuclideanSpace ℝ (Fin nOut × ι) :=
    fun v ↦ WithLp.toLp 2 fun idx : Fin nOut × ι ↦ c * v idx.1 * u idx.2
  have hH_cont : Continuous H := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦
    (continuous_const.mul (continuous_apply idx.1)).mul continuous_const)
  let e : Fin nOut → EuclideanSpace ℝ (Fin nOut × ι) :=
    fun i ↦ WithLp.toLp 2 fun idx : Fin nOut × ι ↦ if idx.1 = i then c * u idx.2 else 0
  have hH_eq : ∀ v : Fin nOut → ℝ, H v = ∑ i : Fin nOut, v i • e i := fun v ↦ by
    ext idx
    change c * v idx.1 * u idx.2 = (∑ i : Fin nOut, v i • e i).ofLp idx
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, e,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  let P : (Fin nOut → ℝ) → ℝ := fun v ↦
    g Z + fderiv ℝ g Z (H v) + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 g Z ![H v, H v]
  let R : (Fin nOut → ℝ) → ℝ := fun v ↦ g (Z + H v) - P v
  have hlin_eq : ∀ v : Fin nOut → ℝ,
      fderiv ℝ g Z (H v) = ∑ i : Fin nOut, v i * fderiv ℝ g Z (e i) := fun v ↦ by
      rw [hH_eq v, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  have hquad_eq : ∀ v : Fin nOut → ℝ,
      iteratedFDeriv ℝ 2 g Z ![H v, H v] =
        ∑ i : Fin nOut, ∑ j : Fin nOut, (v i * v j) * iteratedFDeriv ℝ 2 g Z ![e i, e j] :=
    fun v ↦ by rw [hH_eq v]; exact continuousMultilinearMap_fin2_sum (iteratedFDeriv ℝ 2 g Z) v e
  have hP_int : ∀ {ρ : Measure ℝ} (hρ : IsCenteredUnitVarAllMoments ρ),
      Integrable P (Measure.pi fun _ : Fin nOut ↦ ρ) ∧
        ∫ v : Fin nOut → ℝ, P v ∂(Measure.pi fun _ : Fin nOut ↦ ρ) =
          g Z + (1 / 2 : ℝ) * ∑ i : Fin nOut, iteratedFDeriv ℝ 2 g Z ![e i, e i] := by
    intro ρ hρ
    have _ := hρ.isProbabilityMeasure
    let Q : Measure (Fin nOut → ℝ) := Measure.pi fun _ : Fin nOut ↦ ρ
    have h2ρ : MemLp (id : ℝ → ℝ) 2 ρ := by simpa using hρ.2.2.2 2
    have hint1 : ∀ i : Fin nOut, Integrable (fun v : Fin nOut → ℝ ↦ v i) Q := fun i ↦ by
      simpa using ((hρ.2.2.2 1).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin nOut ↦ ρ) i)).integrable (by simp)
    have hint2 : ∀ i j : Fin nOut, Integrable (fun v : Fin nOut → ℝ ↦ v i * v j) Q := fun i j ↦
      (h2ρ.comp_measurePreserving (measurePreserving_eval _ i)).integrable_mul
        (h2ρ.comp_measurePreserving (measurePreserving_eval _ j))
    have hlin_int : Integrable (fun v : Fin nOut → ℝ ↦ fderiv ℝ g Z (H v)) Q := by
      simp_rw [hlin_eq]
      exact integrable_finsetSum _ fun i _ ↦ (hint1 i).mul_const _
    have hquad_int : Integrable (fun v : Fin nOut → ℝ ↦ iteratedFDeriv ℝ 2 g Z ![H v, H v]) Q := by
      simp_rw [hquad_eq]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (hint2 i j).mul_const _
    refine ⟨((integrable_const (g Z)).add hlin_int).add (hquad_int.const_mul (1 / 2 : ℝ)), ?_⟩
    have hlin_zero : ∫ v : Fin nOut → ℝ, fderiv ℝ g Z (H v) ∂Q = 0 := by
      simp_rw [hlin_eq]
      rw [integral_finsetSum _ fun i _ ↦ (hint1 i).mul_const _]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_mul_const, integral_pi_eval_eq_zero hρ i, zero_mul]
    have hquad_val : ∫ v : Fin nOut → ℝ, iteratedFDeriv ℝ 2 g Z ![H v, H v] ∂Q =
        ∑ i : Fin nOut, iteratedFDeriv ℝ 2 g Z ![e i, e i] := by
      simp_rw [hquad_eq]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint2 i j).mul_const _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ (hint2 i j).mul_const _]
      dsimp only [Q]
      simp_rw [integral_mul_const, integral_pi_eval_mul_eval hρ]
      simp
    change ∫ v, (g Z + fderiv ℝ g Z (H v) + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 g Z ![H v, H v]) ∂Q = _
    rw [integral_add (f := fun v ↦ g Z + fderiv ℝ g Z (H v))
        (g := fun v ↦ (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 g Z ![H v, H v])
        ((integrable_const (g Z)).add hlin_int) (hquad_int.const_mul (1 / 2 : ℝ)),
      integral_add (f := fun _ ↦ g Z) (g := fun v ↦ fderiv ℝ g Z (H v))
        (integrable_const (g Z)) hlin_int,
      integral_const, probReal_univ, one_smul, hlin_zero, add_zero, integral_const_mul, hquad_val]
  have hg_int : ∀ {ρ : Measure ℝ} [IsProbabilityMeasure ρ],
      Integrable (fun v : Fin nOut → ℝ ↦ g (Z + H v)) (Measure.pi fun _ : Fin nOut ↦ ρ) := by
    intro ρ _
    exact (integrable_const B_g).mono'
      (hg.continuous.comp (continuous_const.add hH_cont)).aestronglyMeasurable
      (.of_forall fun v ↦ hBg (Z + H v))
  have hnorm_H : ∀ v : Fin nOut → ℝ, ‖H v‖ ≤ c * (∑ i : Fin nOut, |v i|) * (∑ α : ι, |u α|) :=
    fun v ↦ (euclidean_norm_le_sum_abs (H v)).trans_eq <| by
      simp only [H, abs_mul, abs_of_nonneg hc]
      rw [Fintype.sum_prod_type]
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  have hR_bound : ∀ {ρ : Measure ℝ} (hρ : IsCenteredUnitVarAllMoments ρ),
      ∫ v : Fin nOut → ℝ, |R v| ∂(Measure.pi fun _ : Fin nOut ↦ ρ) ≤
        M * (∫ t : ℝ, |t| ^ 3 ∂ρ) * c ^ 3 * (nOut : ℝ) ^ 3 * (∑ α : ι, |u α|) ^ 3 := by
    intro ρ hρ
    have _ := hρ.isProbabilityMeasure
    let Q : Measure (Fin nOut → ℝ) := Measure.pi fun _ : Fin nOut ↦ ρ
    have hR_int : Integrable R Q := hg_int.sub (hP_int hρ).1
    have hv3_int : ∀ i : Fin nOut, Integrable (fun v : Fin nOut → ℝ ↦ |v i| ^ 3) Q := fun i ↦ by
      simpa [Real.norm_eq_abs] using ((hρ.2.2.2 3).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin nOut ↦ ρ) i)).integrable_norm_pow (by norm_num)
    have hdom_int : Integrable (fun v : Fin nOut → ℝ ↦
        (M * c ^ 3 * (∑ α : ι, |u α|) ^ 3 * (nOut : ℝ) ^ 2) * ∑ i : Fin nOut, |v i| ^ 3) Q :=
      (integrable_finsetSum _ fun i _ ↦ hv3_int i).const_mul _
    calc ∫ v, |R v| ∂Q
        ≤ ∫ v, (M * c ^ 3 * (∑ α : ι, |u α|) ^ 3 * (nOut : ℝ) ^ 2) *
            ∑ i : Fin nOut, |v i| ^ 3 ∂Q :=
          integral_mono hR_int.abs hdom_int fun v ↦ by
            have h3 : ‖H v‖ ^ 3 ≤
                c ^ 3 * ((nOut : ℝ) ^ 2 * ∑ i : Fin nOut, |v i| ^ 3) * (∑ α : ι, |u α|) ^ 3 := by
              calc ‖H v‖ ^ 3
                  ≤ (c * (∑ i : Fin nOut, |v i|) * (∑ α : ι, |u α|)) ^ 3 :=
                    pow_le_pow_left₀ (norm_nonneg _) (hnorm_H v) 3
                _ = c ^ 3 * (∑ i : Fin nOut, |v i|) ^ 3 * (∑ α : ι, |u α|) ^ 3 := by ring
                _ ≤ c ^ 3 * ((nOut : ℝ) ^ 2 * ∑ i : Fin nOut, |v i| ^ 3) *
                      (∑ α : ι, |u α|) ^ 3 := by
                    have hsum3 := sum_abs_pow_three_le v
                    simp only [Fintype.card_fin] at hsum3
                    gcongr
            calc |R v| ≤ M * ‖H v‖ ^ 3 := hTaylor Z (H v)
              _ ≤ M * (c ^ 3 * ((nOut : ℝ) ^ 2 * ∑ i : Fin nOut, |v i| ^ 3) *
                    (∑ α : ι, |u α|) ^ 3) := mul_le_mul_of_nonneg_left h3 hM_nn
              _ = (M * c ^ 3 * (∑ α : ι, |u α|) ^ 3 * (nOut : ℝ) ^ 2) *
                    ∑ i : Fin nOut, |v i| ^ 3 := by ring
      _ = (M * c ^ 3 * (∑ α : ι, |u α|) ^ 3 * (nOut : ℝ) ^ 2) *
            ∑ i : Fin nOut, ∫ v, |v i| ^ 3 ∂Q := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hv3_int i]
      _ = M * (∫ t : ℝ, |t| ^ 3 ∂ρ) * c ^ 3 * (nOut : ℝ) ^ 3 * (∑ α : ι, |u α|) ^ 3 := by
          dsimp only [Q]
          simp_rw [integral_pi_abs_eval_pow_three hρ, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
  have hdiff_eq :
      ∫ v : Fin nOut → ℝ, g (Z + H v) ∂(Measure.pi fun _ ↦ μ) -
        ∫ v : Fin nOut → ℝ, g (Z + H v) ∂(Measure.pi fun _ ↦ ν) =
      ∫ v : Fin nOut → ℝ, R v ∂(Measure.pi fun _ ↦ μ) -
        ∫ v : Fin nOut → ℝ, R v ∂(Measure.pi fun _ ↦ ν) := by
    have hsplit : ∀ {ρ : Measure ℝ} (hρ : IsCenteredUnitVarAllMoments ρ),
        ∫ v : Fin nOut → ℝ, g (Z + H v) ∂(Measure.pi fun _ ↦ ρ) =
          ∫ v : Fin nOut → ℝ, R v ∂(Measure.pi fun _ ↦ ρ) +
            ∫ v : Fin nOut → ℝ, P v ∂(Measure.pi fun _ ↦ ρ) := fun hρ ↦ by
      have _ := hρ.isProbabilityMeasure
      rw [← integral_add (f := R) (g := P) (hg_int.sub (hP_int hρ).1) (hP_int hρ).1]
      exact integral_congr_ae (.of_forall fun v ↦ by simp [R])
    rw [hsplit hμ, hsplit hν, (hP_int hμ).2, (hP_int hν).2]
    ring
  change |∫ v : Fin nOut → ℝ, g (Z + H v) ∂(Measure.pi fun _ ↦ μ) -
      ∫ v : Fin nOut → ℝ, g (Z + H v) ∂(Measure.pi fun _ ↦ ν)| ≤ _
  rw [hdiff_eq]
  calc |∫ v, R v ∂(Measure.pi fun _ ↦ μ) - ∫ v, R v ∂(Measure.pi fun _ ↦ ν)|
      ≤ |∫ v, R v ∂(Measure.pi fun _ ↦ μ)| + |∫ v, R v ∂(Measure.pi fun _ ↦ ν)| := abs_sub _ _
    _ ≤ ∫ v, |R v| ∂(Measure.pi fun _ ↦ μ) + ∫ v, |R v| ∂(Measure.pi fun _ ↦ ν) := by
        gcongr <;> exact abs_integral_le_integral_abs
    _ ≤ M * (∫ t : ℝ, |t| ^ 3 ∂μ) * c ^ 3 * (nOut : ℝ) ^ 3 * (∑ α : ι, |u α|) ^ 3 +
          M * (∫ t : ℝ, |t| ^ 3 ∂ν) * c ^ 3 * (nOut : ℝ) ^ 3 * (∑ α : ι, |u α|) ^ 3 :=
        add_le_add (hR_bound hμ) (hR_bound hν)
    _ = M * (∫ t : ℝ, |t| ^ 3 ∂μ + ∫ t : ℝ, |t| ^ 3 ∂ν) * c ^ 3 * (nOut : ℝ) ^ 3 *
          (∑ α : ι, |u α|) ^ 3 := by ring

private noncomputable def layerOut {nPrev nOut : ℕ} {ι : Type*} (c : ℝ)
    (a : Fin nPrev → ι → ℝ) (p : LayerParams nPrev nOut) :
    EuclideanSpace ℝ (Fin nOut × ι) :=
  WithLp.toLp 2 fun idx : Fin nOut × ι ↦
    p.2 idx.1 + c * ∑ j : Fin nPrev, p.1 idx.1 j * a j idx.2

private lemma continuous_layerOut {nPrev nOut : ℕ} {ι : Type*} (c : ℝ)
    (a : Fin nPrev → ι → ℝ) : Continuous (layerOut (nOut := nOut) c a) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦
    ((continuous_apply idx.1).comp continuous_snd).add (continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ by
        have hw : Continuous (fun p : LayerParams nPrev nOut ↦ p.1 idx.1 j) :=
          (continuous_apply j).comp ((continuous_apply idx.1).comp continuous_fst)
        exact hw.mul continuous_const)))

private lemma layer_lindeberg_swap_bound {nPrev nOut : ℕ} {ι : Type*} [Fintype ι]
    {μ ν : Measure ℝ} (hμ : IsCenteredUnitVarAllMoments μ) (hν : IsCenteredUnitVarAllMoments ν)
    (C_b : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) (a : Fin nPrev → ι → ℝ)
    {g : EuclideanSpace ℝ (Fin nOut × ι) → ℝ} (hg : ContDiff ℝ 3 g)
    (hg_supp : HasCompactSupport g) {M : ℝ} (hM_nn : 0 ≤ M)
    (hTaylor : ∀ Z H : EuclideanSpace ℝ (Fin nOut × ι),
      |g (Z + H) - (g Z + fderiv ℝ g Z H + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 g Z ![H, H])| ≤
        M * ‖H‖ ^ 3) :
    |∫ p, g (layerOut c a p) ∂(layerMeasure μ C_b nPrev nOut) -
      ∫ p, g (layerOut c a p) ∂(layerMeasure ν C_b nPrev nOut)| ≤
      M * (∫ t : ℝ, |t| ^ 3 ∂μ + ∫ t : ℝ, |t| ^ 3 ∂ν) * c ^ 3 * (nOut : ℝ) ^ 3 *
        ∑ k : Fin nPrev, (∑ α : ι, |a k α|) ^ 3 := by
  have _ := hμ.isProbabilityMeasure; have _ := hν.isProbabilityMeasure
  obtain ⟨B_g, hBg⟩ := hg_supp.exists_bound_of_continuous hg.continuous
  let F : ℕ → ℝ := fun m ↦ ∫ p, g (layerOut c a p) ∂(layerSwapMeasure μ ν C_b nPrev nOut m)
  have htele : F 0 - F nPrev = ∑ k : Fin nPrev, (F k.1 - F (k.1 + 1)) := by
    have hsum := Finset.sum_range_sub' F nPrev
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ F k - F (k + 1)) nPrev]
    exact hsum.symm
  have hstep : ∀ k : Fin nPrev,
      |F k.1 - F (k.1 + 1)| ≤
        M * (∫ t : ℝ, |t| ^ 3 ∂μ + ∫ t : ℝ, |t| ^ 3 ∂ν) * c ^ 3 * (nOut : ℝ) ^ 3 *
          (∑ α : ι, |a k α|) ^ 3 := fun k ↦ by
    let P_k := layerSwapMeasure μ ν C_b nPrev nOut k.1
    let Z : LayerParams nPrev nOut → EuclideanSpace ℝ (Fin nOut × ι) :=
      fun p ↦ layerOut c a (setCol k 0 p)
    let H : (Fin nOut → ℝ) → EuclideanSpace ℝ (Fin nOut × ι) :=
      fun v ↦ WithLp.toLp 2 fun idx : Fin nOut × ι ↦ c * v idx.1 * a k idx.2
    have hsplit_out : ∀ (v : Fin nOut → ℝ) (p : LayerParams nPrev nOut),
        layerOut c a (setCol k v p) = Z p + H v := fun v p ↦ by
      ext idx
      simp only [layerOut, setCol, Z, H, PiLp.toLp_apply, PiLp.add_apply, Pi.zero_apply]
      have hsum_split :
          ∑ j : Fin nPrev, Function.update (p.1 idx.1) k (v idx.1) j * a j idx.2 =
          (∑ j : Fin nPrev, Function.update (p.1 idx.1) k 0 j * a j idx.2) +
            v idx.1 * a k idx.2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        simp only [Function.update_self, zero_mul, zero_add]
        have heq : ∑ j ∈ Finset.univ.erase k,
              Function.update (p.1 idx.1) k (v idx.1) j * a j idx.2 =
            ∑ j ∈ Finset.univ.erase k,
              Function.update (p.1 idx.1) k 0 j * a j idx.2 :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
              Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [heq]; ring
      rw [hsum_split]; ring
    have hsetCol_cont : Continuous (fun q : (Fin nOut → ℝ) × LayerParams nPrev nOut ↦
        setCol k q.1 q.2) := by
      refine Continuous.prodMk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
        (continuous_snd.comp continuous_snd)
      by_cases hj : j = k
      · subst hj
        simpa [Function.update_self, Function.comp_def] using
          (continuous_apply i).comp (continuous_fst : Continuous fun q : (Fin nOut → ℝ) × _ ↦ q.1)
      · simpa [Function.update_of_ne hj, Function.comp_def] using
          (continuous_apply j).comp ((continuous_apply i).comp
            (continuous_fst.comp (continuous_snd : Continuous fun q : (Fin nOut → ℝ) × _ ↦ q.2)))
    have hrew : ∀ {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {Q : Measure (LayerParams nPrev nOut)},
        MeasurePreserving (fun q : (Fin nOut → ℝ) × LayerParams nPrev nOut ↦ setCol k q.1 q.2)
          ((Measure.pi fun _ : Fin nOut ↦ ρ).prod P_k) Q →
        ∫ p, g (layerOut c a p) ∂Q =
          ∫ p, (∫ v : Fin nOut → ℝ, g (Z p + H v) ∂(Measure.pi fun _ : Fin nOut ↦ ρ)) ∂P_k := by
      intro ρ _ Q hmp
      have hmeas_g : AEStronglyMeasurable (fun p ↦ g (layerOut c a p))
          (((Measure.pi fun _ : Fin nOut ↦ ρ).prod P_k).map
            (fun q : (Fin nOut → ℝ) × LayerParams nPrev nOut ↦ setCol k q.1 q.2)) :=
        (hg.continuous.comp (continuous_layerOut c a)).aestronglyMeasurable
      have him := integral_map hmp.aemeasurable hmeas_g
      rw [hmp.map_eq] at him
      have hint_prod : Integrable (fun q : (Fin nOut → ℝ) × LayerParams nPrev nOut ↦
          g (Z q.2 + H q.1)) ((Measure.pi fun _ : Fin nOut ↦ ρ).prod P_k) := by
        refine (integrable_const B_g).mono' ?_ (.of_forall fun q ↦ hBg _)
        have hcont : Continuous (fun q : (Fin nOut → ℝ) × LayerParams nPrev nOut ↦
            g (Z q.2 + H q.1)) := by
          have : (fun q : (Fin nOut → ℝ) × LayerParams nPrev nOut ↦ g (Z q.2 + H q.1)) =
              fun q ↦ g (layerOut c a (setCol k q.1 q.2)) := by
            ext q; rw [hsplit_out]
          rw [this]
          exact hg.continuous.comp ((continuous_layerOut c a).comp hsetCol_cont)
        exact hcont.aestronglyMeasurable
      rw [him]
      have hcongr : (fun q : (Fin nOut → ℝ) × LayerParams nPrev nOut ↦
          g (layerOut c a (setCol k q.1 q.2))) = fun q ↦ g (Z q.2 + H q.1) := by
        ext q; rw [hsplit_out]
      rw [hcongr, integral_prod_symm _ hint_prod]
    have hFk : F k.1 = ∫ p, (∫ v, g (Z p + H v) ∂(Measure.pi fun _ ↦ μ)) ∂P_k :=
      hrew (measurePreserving_setCol_left k μ ν C_b)
    have hFk1 : F (k.1 + 1) = ∫ p, (∫ v, g (Z p + H v) ∂(Measure.pi fun _ ↦ ν)) ∂P_k :=
      hrew (measurePreserving_setCol_right k μ ν C_b)
    have hint_inner : ∀ {ρ : Measure ℝ} [IsProbabilityMeasure ρ],
        Integrable (fun p ↦ ∫ v : Fin nOut → ℝ, g (Z p + H v) ∂(Measure.pi fun _ ↦ ρ)) P_k := by
      intro ρ _
      have hint_prod : Integrable (fun q : (Fin nOut → ℝ) × LayerParams nPrev nOut ↦
          g (Z q.2 + H q.1)) ((Measure.pi fun _ : Fin nOut ↦ ρ).prod P_k) := by
        refine (integrable_const B_g).mono' ?_ (.of_forall fun q ↦ hBg _)
        have : (fun q : (Fin nOut → ℝ) × LayerParams nPrev nOut ↦ g (Z q.2 + H q.1)) =
            fun q ↦ g (layerOut c a (setCol k q.1 q.2)) := by ext q; rw [hsplit_out]
        rw [this]
        exact (hg.continuous.comp
          ((continuous_layerOut c a).comp hsetCol_cont)).aestronglyMeasurable
      exact hint_prod.integral_prod_right
    let B_step : ℝ := M * (∫ t : ℝ, |t| ^ 3 ∂μ + ∫ t : ℝ, |t| ^ 3 ∂ν) * c ^ 3 *
      (nOut : ℝ) ^ 3 * (∑ α : ι, |a k α|) ^ 3
    rw [hFk, hFk1, ← integral_sub hint_inner hint_inner]
    calc |∫ p, ((∫ v, g (Z p + H v) ∂(Measure.pi fun _ ↦ μ)) -
            (∫ v, g (Z p + H v) ∂(Measure.pi fun _ ↦ ν))) ∂P_k|
        ≤ ∫ p, |(∫ v, g (Z p + H v) ∂(Measure.pi fun _ ↦ μ)) -
            (∫ v, g (Z p + H v) ∂(Measure.pi fun _ ↦ ν))| ∂P_k :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _p, B_step ∂P_k :=
          integral_mono (hint_inner.sub hint_inner).abs (integrable_const B_step) fun p ↦
            single_step_taylor_swap_bound hμ hν hg hg_supp hM_nn hTaylor hc (a k) (Z p)
      _ = B_step := by rw [integral_const, probReal_univ, one_smul]
  rw [← layerSwapMeasure_zero μ ν C_b nPrev nOut, ← layerSwapMeasure_last μ ν C_b nPrev nOut]
  change |F 0 - F nPrev| ≤ _
  rw [htele, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hstep k)

private lemma integrable_lindebergObs_netMeasure {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) (C_W : ℝ) (C_b : ℝ≥0) {d : ℕ}
    (n : Fin (d + 2) → ℕ) {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin (n 0)))
    (k : Fin (n (Fin.last (d + 1)))) :
    Integrable (fun θ₁ : NetParams n ↦
      lindebergObs σ (WithLp.toLp 2 fun α : ι ↦ preAct σ C_W n θ₁ (x α) k))
      (netMeasure μ₁ μDeep C_b n) := by
  have _ := hμ₁.isProbabilityMeasure; have _ := hμDeep.isProbabilityMeasure
  obtain ⟨C₀, k₀, _, hbd⟩ := exists_poly_bound_lindebergObs hσ (ι := ι)
  simpa using (memLp_poly_preAct_row hσ hμ₁ hμDeep C_W C_b n x k
    (continuous_lindebergObs hσ.continuous).measurable hbd 1).integrable (by simp)

private lemma integral_lindebergObs_sum_congr {σ : ℝ → ℝ} (μ₁ μDeep : Measure ℝ)
    (C_W : ℝ) (C_b : ℝ≥0) {d n₀ m : ℕ} {n₁ n₂ : Fin (d + 2) → ℕ} (hn : n₁ = n₂)
    (h0₁ : n₁ 0 = n₀) (h0₂ : n₂ 0 = n₀)
    (hl₁ : n₁ (Fin.last (d + 1)) = m) (hl₂ : n₂ (Fin.last (d + 1)) = m)
    {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    ∫ θ₁ : NetParams n₁, ((m : ℝ)⁻¹ * ∑ k : Fin m,
        lindebergObs σ (WithLp.toLp 2 fun α : ι ↦
          preAct σ C_W n₁ θ₁ (WithLp.toLp 2 fun j ↦ x α (j.cast h0₁)) (k.cast hl₁.symm)))
      ∂(netMeasure μ₁ μDeep C_b n₁) =
    ∫ θ₁ : NetParams n₂, ((m : ℝ)⁻¹ * ∑ k : Fin m,
        lindebergObs σ (WithLp.toLp 2 fun α : ι ↦
          preAct σ C_W n₂ θ₁ (WithLp.toLp 2 fun j ↦ x α (j.cast h0₂)) (k.cast hl₂.symm)))
      ∂(netMeasure μ₁ μDeep C_b n₂) := by
  subst hn; rfl

/-- Lindeberg column-swapping bound comparing `netMeasure` against `hybridNetMeasure` with
Gaussian last-layer weights for any compactly supported `C^3` test function `g`. -/
theorem lindeberg_swap_bound {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    {n₀ nOut d : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n₀))
    {g : EuclideanSpace ℝ (Fin nOut × ι) → ℝ} (hg : ContDiff ℝ 3 g)
    (hg_supp : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Fin (d + 1) → ℕ), (∀ l, 0 < w l) →
      |∫ θ, g (preActMatrix σ C_W w x θ) ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)) -
        ∫ θ, g (preActMatrix σ C_W w x θ)
          ∂(hybridNetMeasure μ₁ μDeep (gaussianReal 0 1) C_b (fullWidths n₀ nOut w))| ≤
        C * (nOut : ℝ) ^ 3 * (w (Fin.last d) : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∫ θ₁, ((w (Fin.last d) : ℝ)⁻¹ *
            ∑ k : Fin (w (Fin.last d)),
              lindebergObs σ (WithLp.toLp 2 fun α : ι ↦
                preAct σ C_W (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) θ₁ (x α)
                  (Fin.cast (fullWidths_last n₀ (w (Fin.last d)) (Fin.init w)).symm k)))
            ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w))) := by
  have _ := hμ₁.isProbabilityMeasure; have _ := hμDeep.isProbabilityMeasure
  have hgauss : IsCenteredUnitVarAllMoments (gaussianReal 0 1) :=
    isCenteredUnitVarAllMoments_gaussianReal
  obtain ⟨M, hM_nn, hTaylor⟩ := exists_taylor_remainder_three_bound hg hg_supp
  obtain ⟨B_g, hBg⟩ := hg_supp.exists_bound_of_continuous hg.continuous
  set M₃ : ℝ := ∫ t : ℝ, |t| ^ 3 ∂μDeep + ∫ t : ℝ, |t| ^ 3 ∂(gaussianReal 0 1)
  have hM₃_nn : 0 ≤ M₃ := add_nonneg
    (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3)
    (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3)
  set C : ℝ := M * M₃ * (Real.sqrt C_W) ^ 3
  refine ⟨C, by positivity, fun w hw ↦ ?_⟩
  let n := fullWidths n₀ nOut w
  let nPrev := n (Fin.last (d + 1)).castSucc
  let nLast := n (Fin.last (d + 2))
  have hnLast : nLast = nOut := fullWidths_last n₀ nOut w
  have hnPrev : nPrev = w (Fin.last d) := by
    change fullWidths n₀ nOut w (Fin.last (d + 1)).castSucc = w (Fin.last d)
    have hidx : (Fin.last (d + 1)).castSucc = (Fin.last d).castSucc.succ := by ext; simp
    rw [hidx, fullWidths_castSucc_succ]
  have hnPrev_pos : 0 < nPrev := by rw [hnPrev]; exact hw (Fin.last d)
  let P_prev := netMeasure μ₁ μDeep C_b (Fin.init n)
  let c : ℝ := Real.sqrt (C_W / (nPrev : ℝ))
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  let eOut : LayerParams nPrev nLast ≃ᵐ LayerParams nPrev nOut :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin nOut ↦ Fin nPrev → ℝ) (finCongr hnLast)).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : Fin nOut ↦ ℝ) (finCongr hnLast))
  have hmp_eOut : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      MeasurePreserving eOut (layerMeasure ρ C_b nPrev nLast) (layerMeasure ρ C_b nPrev nOut) := by
    intro ρ _
    rw [layerMeasure_def, layerMeasure_def]
    exact (measurePreserving_piCongrLeft (fun _ : Fin nOut ↦ Measure.pi fun _ : Fin nPrev ↦ ρ)
        (finCongr hnLast)).prod
      (measurePreserving_piCongrLeft (fun _ : Fin nOut ↦ gaussianReal 0 C_b) (finCongr hnLast))
  have hlayer_eq : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (θ₁ : NetParams (Fin.init n)),
      ∫ θ₂ : LayerParams nPrev nLast, g (preActMatrix σ C_W w x (θ₁, θ₂))
          ∂(layerMeasure ρ C_b nPrev nLast) =
        ∫ p : LayerParams nPrev nOut,
          g (layerOut c (fun j α ↦ σ (preAct σ C_W (Fin.init n) θ₁ (x α) j)) p)
          ∂(layerMeasure ρ C_b nPrev nOut) := by
    intro ρ _ θ₁
    have hmp := hmp_eOut ρ
    have hcomp : (fun θ₂ : LayerParams nPrev nLast ↦ g (preActMatrix σ C_W w x (θ₁, θ₂))) =
        (fun p : LayerParams nPrev nOut ↦
          g (layerOut c (fun j α ↦ σ (preAct σ C_W (Fin.init n) θ₁ (x α) j)) p)) ∘ eOut := by
      ext θ₂
      change g (preActMatrix σ C_W w x (θ₁, θ₂)) =
        g (layerOut c (fun j α ↦ σ (preAct σ C_W (Fin.init n) θ₁ (x α) j)) (eOut θ₂))
      congr 1
    rw [hcomp]
    have hasm : AEStronglyMeasurable (fun p : LayerParams nPrev nOut ↦
        g (layerOut c (fun j α ↦ σ (preAct σ C_W (Fin.init n) θ₁ (x α) j)) p))
        ((layerMeasure ρ C_b nPrev nLast).map eOut) :=
      (hg.continuous.comp (continuous_layerOut c _)).aestronglyMeasurable
    have him := integral_map hmp.aemeasurable hasm
    rw [hmp.map_eq] at him
    exact him.symm
  have hint_prod : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      Integrable (fun q : NetParams (Fin.init n) × LayerParams nPrev nLast ↦
        g (preActMatrix σ C_W w x q)) (P_prev.prod (layerMeasure ρ C_b nPrev nLast)) := fun ρ _ ↦
    (integrable_const B_g).mono'
      (hg.continuous.comp (continuous_preActMatrix hσ.continuous C_W w x)).aestronglyMeasurable
      (.of_forall fun q ↦ hBg _)
  have hF_μ : ∫ θ, g (preActMatrix σ C_W w x θ) ∂(netMeasure μ₁ μDeep C_b n) =
      ∫ θ₁, (∫ p : LayerParams nPrev nOut,
        g (layerOut c (fun j α ↦ σ (preAct σ C_W (Fin.init n) θ₁ (x α) j)) p)
        ∂(layerMeasure μDeep C_b nPrev nOut)) ∂P_prev := by
    rw [netMeasure_succ]
    change ∫ q : NetParams (Fin.init n) × LayerParams nPrev nLast, g (preActMatrix σ C_W w x q)
        ∂(P_prev.prod (layerMeasure μDeep C_b nPrev nLast)) = _
    rw [integral_prod _ (hint_prod μDeep)]
    exact integral_congr_ae (.of_forall fun θ₁ ↦ hlayer_eq μDeep θ₁)
  have hF_g : ∫ θ, g (preActMatrix σ C_W w x θ)
        ∂(hybridNetMeasure μ₁ μDeep (gaussianReal 0 1) C_b n) =
      ∫ θ₁, (∫ p : LayerParams nPrev nOut,
        g (layerOut c (fun j α ↦ σ (preAct σ C_W (Fin.init n) θ₁ (x α) j)) p)
        ∂(layerMeasure (gaussianReal 0 1) C_b nPrev nOut)) ∂P_prev := by
    rw [hybridNetMeasure_def]
    change ∫ q : NetParams (Fin.init n) × LayerParams nPrev nLast, g (preActMatrix σ C_W w x q)
        ∂(P_prev.prod (layerMeasure (gaussianReal 0 1) C_b nPrev nLast)) = _
    rw [integral_prod _ (hint_prod (gaussianReal 0 1))]
    exact integral_congr_ae (.of_forall fun θ₁ ↦ hlayer_eq (gaussianReal 0 1) θ₁)
  have hint_l_μ : Integrable (fun θ₁ : NetParams (Fin.init n) ↦
      ∫ p : LayerParams nPrev nOut,
        g (layerOut c (fun j α ↦ σ (preAct σ C_W (Fin.init n) θ₁ (x α) j)) p)
        ∂(layerMeasure μDeep C_b nPrev nOut)) P_prev :=
    (hint_prod μDeep).integral_prod_left.congr (.of_forall fun θ₁ ↦ hlayer_eq μDeep θ₁)
  have hint_l_g : Integrable (fun θ₁ : NetParams (Fin.init n) ↦
      ∫ p : LayerParams nPrev nOut,
        g (layerOut c (fun j α ↦ σ (preAct σ C_W (Fin.init n) θ₁ (x α) j)) p)
        ∂(layerMeasure (gaussianReal 0 1) C_b nPrev nOut)) P_prev :=
    (hint_prod (gaussianReal 0 1)).integral_prod_left.congr
      (.of_forall fun θ₁ ↦ hlayer_eq (gaussianReal 0 1) θ₁)
  have hint_obs_sum : Integrable (fun θ₁ : NetParams (Fin.init n) ↦
      ∑ k : Fin nPrev, lindebergObs σ (WithLp.toLp 2 fun α : ι ↦
        preAct σ C_W (Fin.init n) θ₁ (x α) k)) P_prev :=
    integrable_finsetSum _ fun k _ ↦
      integrable_lindebergObs_netMeasure hσ hμ₁ hμDeep C_W C_b (Fin.init n) x k
  have hc3 : c ^ 3 = (Real.sqrt C_W) ^ 3 * (nPrev : ℝ) ^ (-(1 / 2 : ℝ)) * (nPrev : ℝ)⁻¹ := by
    have hnp_pos : (0 : ℝ) < (nPrev : ℝ) := Nat.cast_pos.mpr hnPrev_pos
    have hsqrt_eq : Real.sqrt (nPrev : ℝ) = (nPrev : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hsqrt_pow : (Real.sqrt (nPrev : ℝ)) ^ 3 = (nPrev : ℝ) ^ (3 / 2 : ℝ) := by
      rw [hsqrt_eq, ← Real.rpow_natCast, ← Real.rpow_mul hnp_pos.le]; norm_num
    have hpow_split : ((nPrev : ℝ) ^ (3 / 2 : ℝ))⁻¹ =
        (nPrev : ℝ) ^ (-(1 / 2 : ℝ)) * (nPrev : ℝ)⁻¹ := by
      rw [← Real.rpow_neg hnp_pos.le, ← Real.rpow_neg_one, ← Real.rpow_add hnp_pos]; norm_num
    dsimp only [c]
    rw [Real.sqrt_div hCW, div_pow, div_eq_mul_inv, hsqrt_pow, hpow_split, mul_assoc]
  have hnPrev_cast : (nPrev : ℝ) = (w (Fin.last d) : ℝ) := congrArg Nat.cast hnPrev
  have hrhs_cast :
      ∫ θ₁ : NetParams (Fin.init n), ((nPrev : ℝ)⁻¹ * ∑ k : Fin nPrev,
          lindebergObs σ (WithLp.toLp 2 fun α : ι ↦
            preAct σ C_W (Fin.init n) θ₁ (x α) k)) ∂P_prev =
      ∫ θ₁, ((w (Fin.last d) : ℝ)⁻¹ *
          ∑ k : Fin (w (Fin.last d)),
            lindebergObs σ (WithLp.toLp 2 fun α : ι ↦
              preAct σ C_W (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) θ₁ (x α)
                (Fin.cast (fullWidths_last n₀ (w (Fin.last d)) (Fin.init w)).symm k)))
        ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w))) := by
    have hinit : Fin.init n = fullWidths n₀ (w (Fin.last d)) (Fin.init w) :=
      init_fullWidths_succ n₀ nOut w
    have h1 := integral_lindebergObs_sum_congr (σ := σ) μ₁ μDeep C_W C_b hinit
      (by rw [hinit, fullWidths_zero]) (fullWidths_zero _ _ _) hnPrev
      (fullWidths_last n₀ (w (Fin.last d)) (Fin.init w)) x
    have hlhs_eq :
        (∫ θ₁ : NetParams (Fin.init n), ((nPrev : ℝ)⁻¹ * ∑ k : Fin nPrev,
            lindebergObs σ (WithLp.toLp 2 fun α : ι ↦
              preAct σ C_W (Fin.init n) θ₁ (x α) k)) ∂P_prev) =
        ∫ θ₁ : NetParams (Fin.init n), ((w (Fin.last d) : ℝ)⁻¹ * ∑ k : Fin (w (Fin.last d)),
            lindebergObs σ (WithLp.toLp 2 fun α : ι ↦
              preAct σ C_W (Fin.init n) θ₁
                (WithLp.toLp 2 fun j ↦ x α (j.cast (by rw [hinit, fullWidths_zero])))
                (k.cast hnPrev.symm))) ∂P_prev := by
      refine integral_congr_ae (.of_forall fun θ₁ ↦ ?_)
      dsimp only
      rw [hnPrev_cast]
      congr 1
      exact Fintype.sum_equiv (finCongr hnPrev) _ _ fun _ ↦ rfl
    exact hlhs_eq.trans h1
  rw [hF_μ, hF_g, ← integral_sub hint_l_μ hint_l_g]
  calc |∫ θ₁, ((∫ p : LayerParams nPrev nOut,
            g (layerOut c (fun j α ↦ σ (preAct σ C_W (Fin.init n) θ₁ (x α) j)) p)
            ∂(layerMeasure μDeep C_b nPrev nOut)) -
          (∫ p : LayerParams nPrev nOut,
            g (layerOut c (fun j α ↦ σ (preAct σ C_W (Fin.init n) θ₁ (x α) j)) p)
            ∂(layerMeasure (gaussianReal 0 1) C_b nPrev nOut))) ∂P_prev|
      ≤ ∫ θ₁, |(∫ p : LayerParams nPrev nOut,
            g (layerOut c (fun j α ↦ σ (preAct σ C_W (Fin.init n) θ₁ (x α) j)) p)
            ∂(layerMeasure μDeep C_b nPrev nOut)) -
          (∫ p : LayerParams nPrev nOut,
            g (layerOut c (fun j α ↦ σ (preAct σ C_W (Fin.init n) θ₁ (x α) j)) p)
            ∂(layerMeasure (gaussianReal 0 1) C_b nPrev nOut))| ∂P_prev :=
        abs_integral_le_integral_abs
    _ ≤ ∫ θ₁, (M * M₃ * c ^ 3 * (nOut : ℝ) ^ 3 *
          ∑ k : Fin nPrev, lindebergObs σ (WithLp.toLp 2 fun α : ι ↦
            preAct σ C_W (Fin.init n) θ₁ (x α) k)) ∂P_prev :=
        integral_mono (hint_l_μ.sub hint_l_g).abs (hint_obs_sum.const_mul _) fun θ₁ ↦
          layer_lindeberg_swap_bound hμDeep hgauss C_b hc_nn
            (fun j α ↦ σ (preAct σ C_W (Fin.init n) θ₁ (x α) j)) hg hg_supp hM_nn hTaylor
    _ = C * (nOut : ℝ) ^ 3 * (w (Fin.last d) : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∫ θ₁, ((nPrev : ℝ)⁻¹ * ∑ k : Fin nPrev,
            lindebergObs σ (WithLp.toLp 2 fun α : ι ↦
              preAct σ C_W (Fin.init n) θ₁ (x α) k)) ∂P_prev := by
        rw [integral_const_mul, integral_const_mul, hc3, hnPrev_cast]
        dsimp only [C]; ring
    _ = _ := by rw [hrhs_cast]

/-- Uniform infinite-width vanishing of the Lindeberg column-swapping difference between
`netMeasure` and `hybridNetMeasure` with Gaussian last-layer weights. -/
theorem lindeberg_swap_bound_uniform {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    {n₀ nOut d : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n₀))
    {g : EuclideanSpace ℝ (Fin nOut × ι) → ℝ} (hg : ContDiff ℝ 3 g)
    (hg_supp : HasCompactSupport g) :
    Tendsto (fun w : Fin (d + 1) → ℕ ↦
        ∫ θ, g (preActMatrix σ C_W w x θ) ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)) -
        ∫ θ, g (preActMatrix σ C_W w x θ)
          ∂(hybridNetMeasure μ₁ μDeep (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)))
      (widthsFilter (d + 1)) (𝓝 0) := by
  have _ := hμ₁.isProbabilityMeasure; have _ := hμDeep.isProbabilityMeasure
  obtain ⟨C, hC_nn, hswap⟩ := lindeberg_swap_bound (d := d) hσ hμ₁ hμDeep hCW C_b x hg hg_supp
  obtain ⟨C_σ, k_σ, hCσ_nn, hσ_bd⟩ := hσ.exists_nat_poly_bound
  let T : Set (EuclideanSpace ℝ (Fin n₀)) := Set.range x
  have hT : IsCompact T := (Set.finite_range x).isCompact
  obtain ⟨M_mom, _, hMmom⟩ := exists_uniform_moment_bound_netMeasure hσ hμ₁ hμDeep hCW C_b
    (nOut := 1) (L := d) hT (3 * k_σ)
  set M_obs : ℝ := (Fintype.card ι : ℝ) ^ 3 * (2 * C_σ) ^ 3 * (1 + M_mom)
  have hobs_bd : ∀ (w : Fin (d + 1) → ℕ), (∀ l, 0 < w l) →
      ∫ θ₁, ((w (Fin.last d) : ℝ)⁻¹ *
        ∑ k : Fin (w (Fin.last d)),
          lindebergObs σ (WithLp.toLp 2 fun α : ι ↦
            preAct σ C_W (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) θ₁ (x α)
              (Fin.cast (fullWidths_last n₀ (w (Fin.last d)) (Fin.init w)).symm k)))
        ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w))) ≤ M_obs := by
    intro w hw
    let m := w (Fin.last d)
    have hm_pos : 0 < m := hw (Fin.last d)
    let nInit := fullWidths n₀ m (Fin.init w)
    let P_init := netMeasure μ₁ μDeep C_b nInit
    let P_one := netMeasure μ₁ μDeep C_b (fullWidths n₀ 1 (Fin.init w))
    have hint_k : ∀ k : Fin m, Integrable (fun θ₁ : NetParams nInit ↦
        lindebergObs σ (WithLp.toLp 2 fun α : ι ↦
          preAct σ C_W nInit θ₁ (x α) (k.cast (fullWidths_last n₀ m (Fin.init w)).symm))) P_init :=
      fun k ↦ integrable_lindebergObs_netMeasure hσ hμ₁ hμDeep C_W C_b nInit x _
    have hrow_eq : ∀ k : Fin m,
        ∫ θ₁ : NetParams nInit,
          lindebergObs σ (WithLp.toLp 2 fun α : ι ↦
            preAct σ C_W nInit θ₁ (x α) (k.cast (fullWidths_last n₀ m (Fin.init w)).symm))
          ∂P_init =
        ∫ θ₁ : NetParams nInit,
          lindebergObs σ (WithLp.toLp 2 fun α : ι ↦
            preAct σ C_W nInit θ₁ (x α)
              ((⟨0, hm_pos⟩ : Fin m).cast (fullWidths_last n₀ m (Fin.init w)).symm))
          ∂P_init := fun k ↦
      ((identDistrib_preAct_row hσ.measurable C_W μ₁ μDeep C_b nInit x _ _).comp
        (continuous_lindebergObs hσ.continuous).measurable).integral_eq
    have hwidth_one :
        ∫ θ₁ : NetParams nInit,
          lindebergObs σ (WithLp.toLp 2 fun α : ι ↦
            preAct σ C_W nInit θ₁ (x α)
              ((⟨0, hm_pos⟩ : Fin m).cast (fullWidths_last n₀ m (Fin.init w)).symm))
          ∂P_init =
        ∫ θ₁ : NetParams (fullWidths n₀ 1 (Fin.init w)),
          lindebergObs σ (WithLp.toLp 2 fun α : ι ↦
            preAct σ C_W (fullWidths n₀ 1 (Fin.init w)) θ₁ (x α)
              ((0 : Fin 1).cast (fullWidths_last n₀ 1 (Fin.init w)).symm))
          ∂P_one := by
      have hmap := map_preActOut_row_eq_width_one hσ.measurable C_W μ₁ μDeep C_b n₀ m hm_pos
        (Fin.init w) x
      have hmeas_obs : AEStronglyMeasurable (lindebergObs σ (ι := ι))
          (P_init.map (fun θ₁ ↦ preActOut σ C_W n₀ m (Fin.init w) x θ₁ ⟨0, hm_pos⟩)) :=
        (continuous_lindebergObs hσ.continuous).aestronglyMeasurable
      have hmeas_obs1 : AEStronglyMeasurable (lindebergObs σ (ι := ι))
          (P_one.map (fun θ₁ ↦ preActOut σ C_W n₀ 1 (Fin.init w) x θ₁ 0)) :=
        (continuous_lindebergObs hσ.continuous).aestronglyMeasurable
      have h1 : ∫ y, lindebergObs σ y
          ∂(P_init.map fun θ₁ ↦ preActOut σ C_W n₀ m (Fin.init w) x θ₁ ⟨0, hm_pos⟩) =
        ∫ θ₁ : NetParams nInit,
          lindebergObs σ (preActOut σ C_W n₀ m (Fin.init w) x θ₁ ⟨0, hm_pos⟩) ∂P_init := by
        simpa only [Function.comp_def] using integral_map
          (((measurable_pi_apply ⟨0, hm_pos⟩).comp
            (measurable_preActOut hσ.measurable C_W n₀ m (Fin.init w) x)).aemeasurable) hmeas_obs
      have h2 : ∫ y, lindebergObs σ y
          ∂(P_one.map fun θ₁ ↦ preActOut σ C_W n₀ 1 (Fin.init w) x θ₁ 0) =
        ∫ θ₁ : NetParams (fullWidths n₀ 1 (Fin.init w)),
          lindebergObs σ (preActOut σ C_W n₀ 1 (Fin.init w) x θ₁ 0) ∂P_one := by
        simpa only [Function.comp_def] using integral_map
          (((measurable_pi_apply (0 : Fin 1)).comp
            (measurable_preActOut hσ.measurable C_W n₀ 1 (Fin.init w) x)).aemeasurable) hmeas_obs1
      change ∫ θ₁ : NetParams nInit,
          lindebergObs σ (preActOut σ C_W n₀ m (Fin.init w) x θ₁ ⟨0, hm_pos⟩) ∂P_init =
        ∫ θ₁ : NetParams (fullWidths n₀ 1 (Fin.init w)),
          lindebergObs σ (preActOut σ C_W n₀ 1 (Fin.init w) x θ₁ 0) ∂P_one
      rw [← h1, ← h2]
      exact congrArg (fun μ ↦ ∫ y, lindebergObs σ y ∂μ) hmap
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hint_k k]
    simp_rw [hrow_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne'), one_mul, hwidth_one]
    have hint_one := integrable_lindebergObs_netMeasure hσ hμ₁ hμDeep C_W C_b
      (fullWidths n₀ 1 (Fin.init w)) x ((0 : Fin 1).cast (fullWidths_last n₀ 1 (Fin.init w)).symm)
    have hint_pow : ∀ α : ι, Integrable (fun θ₁ : NetParams (fullWidths n₀ 1 (Fin.init w)) ↦
        |preAct σ C_W (fullWidths n₀ 1 (Fin.init w)) θ₁ (x α)
          ((0 : Fin 1).cast (fullWidths_last n₀ 1 (Fin.init w)).symm)| ^ (3 * k_σ)) P_one := by
      intro α
      rcases eq_or_ne k_σ 0 with rfl | hk0
      · simp
      · simpa [Real.norm_eq_abs] using (memLp_preAct_apply_netMeasure hσ hμ₁ hμDeep C_W C_b
          (fullWidths n₀ 1 (Fin.init w)) (x α) _ (3 * k_σ)).integrable_norm_pow (by positivity)
    have hdom_int : Integrable (fun θ₁ : NetParams (fullWidths n₀ 1 (Fin.init w)) ↦
        (Fintype.card ι : ℝ) ^ 2 * (2 * C_σ) ^ 3 * ∑ α : ι,
          (1 + |preAct σ C_W (fullWidths n₀ 1 (Fin.init w)) θ₁ (x α)
            ((0 : Fin 1).cast (fullWidths_last n₀ 1 (Fin.init w)).symm)| ^ (3 * k_σ))) P_one :=
      (integrable_finsetSum _ fun α _ ↦ (integrable_const (1 : ℝ)).add (hint_pow α)).const_mul _
    calc ∫ θ₁, lindebergObs σ (WithLp.toLp 2 fun α : ι ↦
            preAct σ C_W (fullWidths n₀ 1 (Fin.init w)) θ₁ (x α)
              ((0 : Fin 1).cast (fullWidths_last n₀ 1 (Fin.init w)).symm)) ∂P_one
        ≤ ∫ θ₁, ((Fintype.card ι : ℝ) ^ 2 * (2 * C_σ) ^ 3 * ∑ α : ι,
            (1 + |preAct σ C_W (fullWidths n₀ 1 (Fin.init w)) θ₁ (x α)
              ((0 : Fin 1).cast (fullWidths_last n₀ 1 (Fin.init w)).symm)| ^ (3 * k_σ)))
          ∂P_one := integral_mono hint_one hdom_int fun θ₁ ↦ by
            have h1 := sum_abs_pow_three_le fun α : ι ↦
              σ (preAct σ C_W (fullWidths n₀ 1 (Fin.init w)) θ₁ (x α)
                ((0 : Fin 1).cast (fullWidths_last n₀ 1 (Fin.init w)).symm))
            refine h1.trans ?_
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun α _ ↦ ?_
            set u := preAct σ C_W (fullWidths n₀ 1 (Fin.init w)) θ₁ (x α)
              ((0 : Fin 1).cast (fullWidths_last n₀ 1 (Fin.init w)).symm)
            have hmax : (max 1 (|u| ^ k_σ)) ^ 3 ≤ 1 + |u| ^ (3 * k_σ) := by
              rcases le_total (|u| ^ k_σ) 1 with h | h
              · rw [max_eq_left h, one_pow]; exact le_add_of_nonneg_right (by positivity)
              · rw [max_eq_right h, ← pow_mul, mul_comm k_σ 3]; linarith
            calc |σ u| ^ 3 ≤ (C_σ * (2 * max 1 (|u| ^ k_σ))) ^ 3 :=
                  pow_le_pow_left₀ (abs_nonneg _) ((hσ_bd u).trans (mul_le_mul_of_nonneg_left
                    (by linarith [le_max_left 1 (|u| ^ k_σ), le_max_right 1 (|u| ^ k_σ)])
                    hCσ_nn)) 3
              _ = (2 * C_σ) ^ 3 * (max 1 (|u| ^ k_σ)) ^ 3 := by ring
              _ ≤ (2 * C_σ) ^ 3 * (1 + |u| ^ (3 * k_σ)) :=
                  mul_le_mul_of_nonneg_left hmax (by positivity)
      _ = (Fintype.card ι : ℝ) ^ 2 * (2 * C_σ) ^ 3 * ∑ α : ι,
            (1 + ∫ θ₁, |preAct σ C_W (fullWidths n₀ 1 (Fin.init w)) θ₁ (x α)
              ((0 : Fin 1).cast (fullWidths_last n₀ 1 (Fin.init w)).symm)| ^ (3 * k_σ) ∂P_one) := by
          rw [integral_const_mul, integral_finsetSum (f := fun α θ₁ ↦
              1 + |preAct σ C_W (fullWidths n₀ 1 (Fin.init w)) θ₁ (x α)
                ((0 : Fin 1).cast (fullWidths_last n₀ 1 (Fin.init w)).symm)| ^ (3 * k_σ)) _
            fun α _ ↦ (integrable_const (1 : ℝ)).add (hint_pow α)]
          congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun θ₁ ↦
              |preAct σ C_W (fullWidths n₀ 1 (Fin.init w)) θ₁ (x α)
                ((0 : Fin 1).cast (fullWidths_last n₀ 1 (Fin.init w)).symm)| ^ (3 * k_σ))
              (integrable_const (1 : ℝ)) (hint_pow α),
            integral_const, probReal_univ, one_smul]
      _ ≤ (Fintype.card ι : ℝ) ^ 2 * (2 * C_σ) ^ 3 * ∑ _α : ι, (1 + M_mom) := by
          gcongr with α _
          exact hMmom (Fin.init w) (fun l ↦ hw l.castSucc) ⟨x α, ⟨α, rfl⟩⟩ 0
      _ = M_obs := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M_obs]; ring
  have hrhs_tendsto :
      Tendsto (fun w : Fin (d + 1) → ℕ ↦
        C * (nOut : ℝ) ^ 3 * M_obs * (w (Fin.last d) : ℝ) ^ (-(1 / 2 : ℝ)))
      (widthsFilter (d + 1)) (𝓝 0) := by
    have hpow : Tendsto (fun w : Fin (d + 1) → ℕ ↦ (w (Fin.last d) : ℝ) ^ (-(1 / 2 : ℝ)))
        (widthsFilter (d + 1)) (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_widthsFilter_last d))
    simpa only [mul_zero] using hpow.const_mul (C * (nOut : ℝ) ^ 3 * M_obs)
  refine squeeze_zero_norm' ?_ hrhs_tendsto
  filter_upwards [eventually_pos_widthsFilter (d + 1)] with w hw
  rw [Real.norm_eq_abs]
  refine (hswap w hw).trans ?_
  have hfac_nn : 0 ≤ C * (nOut : ℝ) ^ 3 * (w (Fin.last d) : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  calc C * (nOut : ℝ) ^ 3 * (w (Fin.last d) : ℝ) ^ (-(1 / 2 : ℝ)) * _
      ≤ C * (nOut : ℝ) ^ 3 * (w (Fin.last d) : ℝ) ^ (-(1 / 2 : ℝ)) * M_obs :=
        mul_le_mul_of_nonneg_left (hobs_bd w hw) hfac_nn
    _ = C * (nOut : ℝ) ^ 3 * M_obs * (w (Fin.last d) : ℝ) ^ (-(1 / 2 : ℝ)) := by ring

end Lindeberg

/-! ### 4. Smooth compactly supported weak-convergence criterion -/

section SmoothTestCriterion

/-- Weak convergence criterion via smooth compactly supported test functions: on any
finite-dimensional real normed space `E`, convergence of integrals against all `g ∈ C_c^∞(E, ℝ)`
along a filter `l` implies weak convergence of probability measures `P a → Q`. -/
theorem tendsto_probabilityMeasure_of_forall_contDiff_hasCompactSupport
    {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {l : Filter α}
    {P : α → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      Tendsto (fun a ↦ ∫ x, g x ∂(P a : Measure E)) l (𝓝 (∫ x, g x ∂(Q : Measure E)))) :
    Tendsto P l (𝓝 Q) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := ‖f‖ + 1
  have hM_pos : 0 < M := by positivity
  have hf_bd : ∀ x : E, |f x| ≤ M := fun x ↦ by
    have hle : ‖f x‖ ≤ ‖f‖ := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at hle
    linarith
  have hR_ex : ∃ R : ℝ, 0 < R ∧
      (Q : Measure E).real (Metric.closedBall (0 : E) R)ᶜ < ε / (8 * M) := by
    let S : ℕ → Set E := fun n ↦ Metric.closedBall (0 : E) (n + 1 : ℝ)
    have hS_mono : Monotone S := fun m n hmn ↦
      Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hmn 1)
    have hS_union : ⋃ n : ℕ, S n = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S, Metric.mem_closedBall, dist_zero_right]
      exact ⟨Nat.ceil ‖x‖, (Nat.le_ceil ‖x‖).trans (by linarith)⟩
    have htend_enn : Tendsto (fun n : ℕ ↦ (Q : Measure E) (S n)) atTop (𝓝 (1 : ℝ≥0∞)) := by
      simpa [hS_union, Function.comp_def] using
        tendsto_measure_iUnion_atTop (μ := (Q : Measure E)) hS_mono
    have htend_real : Tendsto (fun n : ℕ ↦ (Q : Measure E).real (S n)) atTop (𝓝 (1 : ℝ)) := by
      simpa [Measure.real, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htend_enn
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp htend_real (ε / (8 * M)) (by positivity)
    refine ⟨(n + 1 : ℝ), by positivity, ?_⟩
    rw [probReal_compl_eq_one_sub Metric.isClosed_closedBall.measurableSet]
    have hdist : |(Q : Measure E).real (S n) - 1| < ε / (8 * M) := by
      simpa [Real.dist_eq] using hn n le_rfl
    linarith [(abs_lt.mp hdist).1]
  obtain ⟨R, hR_pos, hQ_tail⟩ := hR_ex
  let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hR_pos, lt_add_one R⟩
  have hχ_sm : ContDiff ℝ ∞ χ := χ.contDiff
  have hχ_supp : HasCompactSupport χ := χ.hasCompactSupport
  have hQ_chi : 1 - ∫ x, χ x ∂(Q : Measure E) < ε / (8 * M) := by
    have hχ_int : Integrable (fun x : E ↦ χ x) (Q : Measure E) :=
      (integrable_const (1 : ℝ)).mono' χ.continuous.aestronglyMeasurable
        (.of_forall fun x ↦ by rw [Real.norm_of_nonneg χ.nonneg]; exact χ.le_one)
    have hind_int : Integrable (Set.indicator (Metric.closedBall (0 : E) R)ᶜ (1 : E → ℝ))
        (Q : Measure E) :=
      (integrable_const (1 : ℝ)).indicator Metric.isClosed_closedBall.measurableSet.compl
    have hle : ∫ x, (1 - χ x) ∂(Q : Measure E) ≤
        ∫ x, Set.indicator (Metric.closedBall (0 : E) R)ᶜ (1 : E → ℝ) x ∂(Q : Measure E) :=
      integral_mono ((integrable_const (1 : ℝ)).sub hχ_int) hind_int fun x ↦ by
        by_cases hx : x ∈ Metric.closedBall (0 : E) R
        · have hx' : x ∉ (Metric.closedBall (0 : E) R)ᶜ := by simp [hx]
          rw [Set.indicator_of_notMem hx', χ.one_of_mem_closedBall hx, sub_self]
        · rw [Set.indicator_of_mem hx, Pi.one_apply]; linarith [χ.nonneg' x]
    rw [integral_sub (integrable_const (1 : ℝ)) hχ_int, integral_const, probReal_univ, one_smul,
      integral_indicator_one Metric.isClosed_closedBall.measurableSet.compl] at hle
    exact hle.trans_lt hQ_tail
  have hK2 : IsCompact (Metric.closedBall (0 : E) (R + 2)) := isCompact_closedBall 0 (R + 2)
  have hunif : UniformContinuousOn f (Metric.closedBall (0 : E) (R + 2)) :=
    hK2.uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 8) (by positivity)
  obtain ⟨h_sm_fn, hh_sm, hh_bd⟩ :=
    f.continuous.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hδ_pos)
  have hh_close : ∀ x ∈ Metric.closedBall (0 : E) (R + 1), |h_sm_fn x - f x| ≤ ε / 8 := by
    intro x hx
    rw [← Real.dist_eq]
    refine hh_bd x (ε / 8) fun y hy ↦ ?_
    rw [Metric.mem_ball, lt_min_iff] at hy
    have hx2 : x ∈ Metric.closedBall (0 : E) (R + 2) :=
      Metric.closedBall_subset_closedBall (by linarith) hx
    have hy2 : y ∈ Metric.closedBall (0 : E) (R + 2) := by
      rw [Metric.mem_closedBall] at hx ⊢
      exact (dist_triangle y x 0).trans (by linarith [hy.1])
    exact (hδ y hy2 x hx2 hy.2).le
  let g : E → ℝ := fun x ↦ χ x * h_sm_fn x
  have hg_sm : ContDiff ℝ ∞ g := hχ_sm.mul hh_sm
  have hg_supp : HasCompactSupport g := hχ_supp.mul_right
  have happrox : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ ε / 8 + M * (1 - ∫ x, χ x ∂μ) := by
    intro μ _
    have hf_int : Integrable (fun x ↦ f x) μ := f.integrable μ
    obtain ⟨B_g, hBg⟩ := hg_supp.exists_bound_of_continuous hg_sm.continuous
    have hg_int : Integrable g μ :=
      (integrable_const B_g).mono' hg_sm.continuous.aestronglyMeasurable (.of_forall hBg)
    have hχ_int : Integrable (fun x ↦ χ x) μ :=
      (integrable_const (1 : ℝ)).mono' χ.continuous.aestronglyMeasurable
        (.of_forall fun x ↦ by rw [Real.norm_of_nonneg χ.nonneg]; exact χ.le_one)
    rw [← integral_sub hf_int hg_int]
    calc |∫ x, (f x - g x) ∂μ| ≤ ∫ x, |f x - g x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (ε / 8 + M * (1 - χ x)) ∂μ :=
          integral_mono (hf_int.sub hg_int).abs
            ((integrable_const (ε / 8)).add (((integrable_const (1 : ℝ)).sub hχ_int).const_mul M))
            fun x ↦ by
              have hsplit : f x - g x = χ x * (f x - h_sm_fn x) + (1 - χ x) * f x := by
                dsimp only [g]; ring
              have h1 : |χ x * (f x - h_sm_fn x)| ≤ ε / 8 := by
                by_cases hx : x ∈ Metric.closedBall (0 : E) (R + 1)
                · rw [abs_mul, abs_of_nonneg (χ.nonneg' x), abs_sub_comm]
                  calc χ x * |h_sm_fn x - f x| ≤ 1 * (ε / 8) :=
                        mul_le_mul (χ.le_one) (hh_close x hx) (abs_nonneg _) zero_le_one
                    _ = ε / 8 := one_mul _
                · have hzero : χ x = 0 := χ.zero_of_le_dist (le_of_lt (by
                    simpa [Metric.mem_closedBall] using hx))
                  rw [hzero, zero_mul, abs_zero]; positivity
              have h2 : |(1 - χ x) * f x| ≤ M * (1 - χ x) := by
                rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr χ.le_one), mul_comm]
                exact mul_le_mul_of_nonneg_right (hf_bd x) (sub_nonneg.mpr χ.le_one)
              rw [hsplit]
              exact (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = ε / 8 + M * (1 - ∫ x, χ x ∂μ) := by
          have hsub_int : Integrable (fun x : E ↦ 1 - χ x) μ :=
            (integrable_const (1 : ℝ)).sub hχ_int
          rw [integral_add (f := fun _ : E ↦ ε / 8) (g := fun x : E ↦ M * (1 - χ x))
              (integrable_const (ε / 8)) (hsub_int.const_mul M),
            integral_const, probReal_univ, one_smul, integral_const_mul,
            integral_sub (f := fun _ : E ↦ (1 : ℝ)) (g := fun x : E ↦ χ x)
              (integrable_const (1 : ℝ)) hχ_int,
            integral_const, probReal_univ, one_smul]
  have hg_ev := Metric.tendsto_nhds.mp (h g hg_sm hg_supp) (ε / 4) (by positivity)
  have hχ_ev := Metric.tendsto_nhds.mp (h χ hχ_sm hχ_supp) (ε / (8 * M)) (by positivity)
  filter_upwards [hg_ev, hχ_ev] with a hga hχa
  rw [Real.dist_eq] at hga hχa ⊢
  have hPa_chi : 1 - ∫ x, χ x ∂(P a : Measure E) < ε / (4 * M) := by
    have hdiff : ∫ x, χ x ∂(Q : Measure E) - ∫ x, χ x ∂(P a : Measure E) < ε / (8 * M) := by
      linarith [(abs_lt.mp hχa).1]
    have h1 : ε / (8 * M) + ε / (8 * M) = ε / (4 * M) := by field_simp [hM_pos.ne']; ring
    linarith
  have hM_Pa : M * (1 - ∫ x, χ x ∂(P a : Measure E)) < ε / 4 := by
    calc M * (1 - ∫ x, χ x ∂(P a : Measure E)) < M * (ε / (4 * M)) :=
          mul_lt_mul_of_pos_left hPa_chi hM_pos
      _ = ε / 4 := by field_simp [hM_pos.ne']
  have hM_Q : M * (1 - ∫ x, χ x ∂(Q : Measure E)) < ε / 8 := by
    calc M * (1 - ∫ x, χ x ∂(Q : Measure E)) < M * (ε / (8 * M)) :=
          mul_lt_mul_of_pos_left hQ_chi hM_pos
      _ = ε / 8 := by field_simp [hM_pos.ne']
  have htri : |∫ x, f x ∂(P a : Measure E) - ∫ x, f x ∂(Q : Measure E)| ≤
      |∫ x, f x ∂(P a : Measure E) - ∫ x, g x ∂(P a : Measure E)| +
        |∫ x, g x ∂(P a : Measure E) - ∫ x, g x ∂(Q : Measure E)| +
        |∫ x, g x ∂(Q : Measure E) - ∫ x, f x ∂(Q : Measure E)| := by
    have hab := abs_add_le
      (∫ x, g x ∂(P a : Measure E) - ∫ x, g x ∂(Q : Measure E))
      (∫ x, g x ∂(Q : Measure E) - ∫ x, f x ∂(Q : Measure E))
    calc |∫ x, f x ∂(P a : Measure E) - ∫ x, f x ∂(Q : Measure E)|
        = |(∫ x, f x ∂(P a : Measure E) - ∫ x, g x ∂(P a : Measure E)) +
            ((∫ x, g x ∂(P a : Measure E) - ∫ x, g x ∂(Q : Measure E)) +
              (∫ x, g x ∂(Q : Measure E) - ∫ x, f x ∂(Q : Measure E)))| := by ring_nf
      _ ≤ |∫ x, f x ∂(P a : Measure E) - ∫ x, g x ∂(P a : Measure E)| +
            |(∫ x, g x ∂(P a : Measure E) - ∫ x, g x ∂(Q : Measure E)) +
              (∫ x, g x ∂(Q : Measure E) - ∫ x, f x ∂(Q : Measure E))| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hQ_ap := happrox (Q : Measure E)
  rw [abs_sub_comm] at hQ_ap
  linarith [htri, happrox (P a : Measure E), hQ_ap, hga, hM_Pa, hM_Q]

end SmoothTestCriterion

end Papers.arxiv_2107_01562
