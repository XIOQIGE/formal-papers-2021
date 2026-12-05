module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, David P. Woodruff,
   "The Product of Gaussian Matrices is Close to Gaussian", arXiv:2108.09887 (v1, 2021),
   https://arxiv.org/abs/2108.09887. Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09887.Defs

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Exact Variance of the Schatten-4 Functional for a Single Gaussian Matrix

Formalizes Appendix C (`exact_variance.tex`, lines 1–148) of Yi Li and David P. Woodruff,
*The Product of Gaussian Matrices is Close to Gaussian* (`arXiv:2108.09887v1`):
Gaussian chi-squared and inner-product moments, column-covariance decomposition `U_1`–`U_7`,
exact variance polynomials for `schattenFourPow` and `gramTraceSq`, counterexample witness at
`exact_variance.tex` line 145 (`\sqrt{96} > 6` at $p = q = d = 1$; see
`README.md#formalization-notes`),
and repaired $r = 2$ ratio bounds (`10` unconditionally and `6 + \varepsilon` asymptotically).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2108_09887

/-! ### 1. Polynomial $L^r$ Integrability and Chi-Squared / Inner-Product Moments -/

section MomentsAndMemLp

private lemma holderTriple_two_mul (r : ℝ≥0) (hr : 0 < r) :
    ENNReal.HolderTriple ((2 * r : ℝ≥0) : ℝ≥0∞) ((2 * r : ℝ≥0) : ℝ≥0∞) (r : ℝ≥0∞) := by
  rw [ENNReal.holderTriple_coe_iff hr.ne', ← NNReal.holderTriple_coe_iff, Real.holderTriple_iff]
  have hr_pos : (0 : ℝ) < r := hr
  refine ⟨?_, by positivity, by positivity⟩; push_cast; field_simp; ring

private lemma memLp_all_finsetSum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, ∀ r : ℝ≥0, 0 < r → MemLp (f i) r μ) :
    ∀ r : ℝ≥0, 0 < r → MemLp (fun ω ↦ ∑ i ∈ s, f i ω) r μ := by
  classical
  induction s using Finset.induction_on with
  | empty => intro r _; simp
  | @insert i s hi ih =>
      intro r hr; simp_rw [Finset.sum_insert hi]
      exact MemLp.add (f := f i) (g := fun ω ↦ ∑ j ∈ s, f j ω)
        (hf i (Finset.mem_insert_self i s) r hr)
        (ih (fun j hj r' hr' ↦ hf j (Finset.mem_insert_of_mem hj) r' hr') r hr)

private lemma memLp_all_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : ∀ r : ℝ≥0, 0 < r → MemLp f r μ) (hg : ∀ r : ℝ≥0, 0 < r → MemLp g r μ) :
    ∀ r : ℝ≥0, 0 < r → MemLp (fun ω ↦ f ω * g ω) r μ := fun r hr ↦
  have := holderTriple_two_mul r hr
  (hf (2 * r) (mul_pos two_pos hr)).fun_mul (hg (2 * r) (mul_pos two_pos hr))

private lemma memLp_all_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : ∀ r : ℝ≥0, 0 < r → MemLp f r μ) (n : ℕ) :
    ∀ r : ℝ≥0, 0 < r → MemLp (fun ω ↦ f ω ^ n) r μ := by
  induction n with
  | zero => intro r _; simpa using memLp_const (1 : ℝ)
  | succ n ih => simpa [pow_succ'] using memLp_all_mul hf ih

private lemma memLp_all_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (i : ι) :
    ∀ r : ℝ≥0, 0 < r → MemLp (fun x : ι → ℝ ↦ x i) r
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := fun r _ ↦
  (memLp_id_gaussianReal r).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i)

private lemma memLp_all_eval_stdGaussianMatrix (p q : ℕ) (i : Fin p) (j : Fin q) :
    ∀ r : ℝ≥0, 0 < r → MemLp (fun G : Matrix (Fin p) (Fin q) ℝ ↦ G i j) r
      (stdGaussianMatrix p q) := fun r _ ↦
  (memLp_id_gaussianReal r).comp_measurePreserving
    ((measurePreserving_eval (fun _ : Fin p × Fin q ↦ gaussianReal 0 1) (i, j)).comp
      (measurePreserving_entry_stdGaussianMatrix p q))

private lemma memLp_all_gramEntry_stdGaussianMatrix (p q : ℕ) (i j : Fin q) :
    ∀ r : ℝ≥0, 0 < r → MemLp (fun G : Matrix (Fin p) (Fin q) ℝ ↦ (Gᵀ * G) i j) r
      (stdGaussianMatrix p q) := by
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
  exact memLp_all_finsetSum Finset.univ fun k _ ↦ memLp_all_mul
    (memLp_all_eval_stdGaussianMatrix p q k i) (memLp_all_eval_stdGaussianMatrix p q k j)

private lemma memLp_all_gramEntrySq_stdGaussianMatrix (p q : ℕ) (i j : Fin q) :
    ∀ r : ℝ≥0, 0 < r → MemLp (fun G : Matrix (Fin p) (Fin q) ℝ ↦ ((Gᵀ * G) i j) ^ 2) r
      (stdGaussianMatrix p q) :=
  memLp_all_pow (memLp_all_gramEntry_stdGaussianMatrix p q i j) 2

private lemma memLp_scaledStdGaussianMatrix_of_smul {p q : ℕ}
    {f : Matrix (Fin p) (Fin q) ℝ → ℝ} (hf_cont : Continuous f)
    (hf_mem : MemLp f 2 (stdGaussianMatrix p q)) (s : ℝ)
    (hf_smul : ∀ G, f (s • G) = s ^ 4 * f G) : MemLp f 2 (scaledStdGaussianMatrix p q s) := by
  rw [scaledStdGaussianMatrix_def, scaledGaussianMatrix_def,
    memLp_map_measure_iff hf_cont.aestronglyMeasurable
      (continuous_const_smul s).measurable.aemeasurable]
  simpa [Function.comp_def, hf_smul] using hf_mem.const_mul (s ^ 4)

/-- `schattenFourPow` belongs to $L^2$ under `stdGaussianMatrix p q`. -/
theorem memLp_schattenFourPow_stdGaussianMatrix (p q : ℕ) :
    MemLp (schattenFourPow (p := p) (q := q)) 2 (stdGaussianMatrix p q) := by
  rw [show (schattenFourPow (p := p) (q := q)) =
      fun G ↦ ∑ i : Fin q, ∑ j : Fin q, ((Gᵀ * G) i j) ^ 2 from funext schattenFourPow_eq_sum_sq]
  exact memLp_all_finsetSum Finset.univ (fun i _ ↦ memLp_all_finsetSum Finset.univ fun j _ ↦
    memLp_all_gramEntrySq_stdGaussianMatrix p q i j) 2 two_pos

/-- `gramTraceSq` belongs to $L^2$ under `stdGaussianMatrix p q`. -/
theorem memLp_gramTraceSq_stdGaussianMatrix (p q : ℕ) :
    MemLp (gramTraceSq (p := p) (q := q)) 2 (stdGaussianMatrix p q) := by
  rw [show (gramTraceSq (p := p) (q := q)) = fun G ↦ (∑ i : Fin q, (Gᵀ * G) i i) ^ 2 from
    funext fun G ↦ by rw [gramTraceSq_def, Matrix.trace]; rfl]
  exact memLp_all_pow (memLp_all_finsetSum Finset.univ fun i _ ↦
    memLp_all_gramEntry_stdGaussianMatrix p q i i) 2 2 two_pos

/-- `schattenFourPow` belongs to $L^2$ under `scaledStdGaussianMatrix p q s`. -/
theorem memLp_schattenFourPow_scaledStdGaussianMatrix (p q : ℕ) (s : ℝ) :
    MemLp (schattenFourPow (p := p) (q := q)) 2 (scaledStdGaussianMatrix p q s) :=
  memLp_scaledStdGaussianMatrix_of_smul continuous_schattenFourPow
    (memLp_schattenFourPow_stdGaussianMatrix p q) s (schattenFourPow_smul s)

/-- `gramTraceSq` belongs to $L^2$ under `scaledStdGaussianMatrix p q s`. -/
theorem memLp_gramTraceSq_scaledStdGaussianMatrix (p q : ℕ) (s : ℝ) :
    MemLp (gramTraceSq (p := p) (q := q)) 2 (scaledStdGaussianMatrix p q s) :=
  memLp_scaledStdGaussianMatrix_of_smul continuous_gramTraceSq
    (memLp_gramTraceSq_stdGaussianMatrix p q) s (gramTraceSq_smul s)

/-- `schattenFourPow` belongs to $L^2$ under `singleNormalizedGaussianLaw p q d1`. -/
theorem memLp_schattenFourPow_singleNormalizedGaussianLaw (p q d1 : ℕ) :
    MemLp (schattenFourPow (p := p) (q := q)) 2 (singleNormalizedGaussianLaw p q d1) := by
  rw [singleNormalizedGaussianLaw_def]; exact memLp_schattenFourPow_scaledStdGaussianMatrix p q _

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [TopologicalSpace β] [OpensMeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β}
    (hmp : MeasurePreserving f μ ν) {g : β → ℝ} (hg : Continuous g) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  have hg' : AEStronglyMeasurable g (μ.map f) := hmp.map_eq ▸ hg.aestronglyMeasurable
  simpa [hmp.map_eq] using (integral_map hmp.measurable.aemeasurable hg').symm

private lemma integral_pow_two_mul_gaussianReal_zero_one (k : ℕ) :
    ∫ t : ℝ, t ^ (2 * k) ∂gaussianReal 0 1 = (Nat.doubleFactorial (2 * k - 1) : ℝ) := by
  simpa using integral_sub_pow_two_mul_gaussianReal 0 1 k

private lemma integral_poly4_gaussianReal (a4 a3 a2 a1 a0 : ℝ) :
    ∫ t : ℝ, (a4 * t ^ 4 + a3 * t ^ 3 + a2 * t ^ 2 + a1 * t + a0) ∂gaussianReal 0 1 =
      3 * a4 + a2 + a0 := by
  have hi (k : ℕ) (c : ℝ) : Integrable (fun t : ℝ ↦ c * t ^ k) (gaussianReal 0 1) :=
    ((memLp_all_pow (fun r _ ↦ memLp_id_gaussianReal r) k 1 one_pos).integrable le_rfl).const_mul c
  have hi1 : Integrable (fun t : ℝ ↦ a1 * t) (gaussianReal 0 1) := by simpa using hi 1 a1
  have h3 : ∫ t : ℝ, t ^ 3 ∂gaussianReal 0 1 = 0 := by
    simpa [centralMoment] using centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
  have h4 : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
    have h := integral_pow_two_mul_gaussianReal_zero_one 2
    norm_num [Nat.doubleFactorial] at h; exact h
  rw [integral_add _ (integrable_const a0), integral_add _ hi1, integral_add _ (hi 2 a2),
    integral_add (hi 4 a4) (hi 3 a3), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul a1 (fun t : ℝ ↦ t), integral_const, h4, h3, integral_sq_gaussianReal,
    integral_id_gaussianReal, probReal_univ, NNReal.coe_one]
  · ring
  · exact (hi 4 a4).add (hi 3 a3)
  · exact ((hi 4 a4).add (hi 3 a3)).add (hi 2 a2)
  · exact (((hi 4 a4).add (hi 3 a3)).add (hi 2 a2)).add hi1

private lemma measurePreserving_piFinSuccAbove_zero (p : ℕ) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ ℝ) 0).symm
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1))
      (Measure.pi fun _ : Fin (p + 1) ↦ gaussianReal 0 1) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (p + 1) ↦ gaussianReal 0 1) 0).symm

private lemma integral_sum_sq_pow_succ_pi_gaussianReal (p m : ℕ) :
    ∫ x : Fin (p + 1) → ℝ, (∑ r : Fin (p + 1), x r ^ 2) ^ m
        ∂(Measure.pi fun _ : Fin (p + 1) ↦ gaussianReal 0 1) =
      ∑ k ∈ Finset.range m, (m.choose k : ℝ) * (Nat.doubleFactorial (2 * k - 1) : ℝ) *
        ∫ y : Fin p → ℝ, (∑ r : Fin p, y r ^ 2) ^ (m - k)
          ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) +
      (Nat.doubleFactorial (2 * m - 1) : ℝ) := by
  rw [← integral_comp_measurePreserving (measurePreserving_piFinSuccAbove_zero p)
    (g := fun x : Fin (p + 1) → ℝ ↦ (∑ r : Fin (p + 1), x r ^ 2) ^ m) (by fun_prop)]
  have hsplit (q : ℝ × (Fin p → ℝ)) :
      (∑ r : Fin (p + 1),
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ ℝ) 0).symm q r) ^ 2) ^ m =
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) *
          (q.1 ^ (2 * k) * (∑ r : Fin p, q.2 r ^ 2) ^ (m - k)) := by
    rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, Fin.sum_univ_succ, Fin.cons_zero]
    simp_rw [Fin.cons_succ]; rw [add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul]; ring
  simp_rw [hsplit]
  have hint (k : ℕ) : Integrable (fun q : ℝ × (Fin p → ℝ) ↦
      (m.choose k : ℝ) * (q.1 ^ (2 * k) * (∑ r : Fin p, q.2 r ^ 2) ^ (m - k)))
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)) :=
    (((memLp_all_pow (fun r _ ↦ memLp_id_gaussianReal r) (2 * k) 1 one_pos).integrable
      le_rfl).mul_prod ((memLp_all_pow (memLp_all_finsetSum Finset.univ fun i _ ↦
      memLp_all_pow (memLp_all_eval_pi_gaussianReal i) 2) (m - k) 1 one_pos).integrable
      le_rfl)).const_mul _
  rw [integral_finsetSum (Finset.range (m + 1)) fun k _ ↦ hint k, Finset.sum_range_succ]
  have hterm (k : ℕ) : ∫ q : ℝ × (Fin p → ℝ),
      (m.choose k : ℝ) * (q.1 ^ (2 * k) * (∑ r : Fin p, q.2 r ^ 2) ^ (m - k))
      ∂((gaussianReal 0 1).prod (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)) =
      (m.choose k : ℝ) * (Nat.doubleFactorial (2 * k - 1) : ℝ) *
        ∫ y : Fin p → ℝ, (∑ r : Fin p, y r ^ 2) ^ (m - k)
          ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) := by
    rw [integral_const_mul, integral_prod_mul (fun t : ℝ ↦ t ^ (2 * k))
      (fun y : Fin p → ℝ ↦ (∑ r : Fin p, y r ^ 2) ^ (m - k)),
      integral_pow_two_mul_gaussianReal_zero_one]; ring
  simp_rw [hterm, Nat.sub_self, pow_zero, integral_const, probReal_univ, smul_eq_mul,
    Nat.choose_self]; ring

/-- First moment of the standard Gaussian squared norm: $\mathbb{E}\|X\|_2^2 = p$. -/
theorem integral_sum_sq_pi_gaussianReal (p : ℕ) :
    ∫ x : Fin p → ℝ, ∑ r : Fin p, x r ^ 2
      ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) = (p : ℝ) := by
  induction p with | zero => simp | succ p ih =>
    have h := integral_sum_sq_pow_succ_pi_gaussianReal p 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, pow_one] at h
    norm_num [Nat.choose, Nat.doubleFactorial] at h; rw [h, ih]; push_cast; ring

/-- Second moment of the standard Gaussian squared norm: $\mathbb{E}\|X\|_2^4 = p(p + 2)$. -/
theorem integral_sum_sq_pow_two_pi_gaussianReal (p : ℕ) :
    ∫ x : Fin p → ℝ, (∑ r : Fin p, x r ^ 2) ^ 2
      ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) = (p : ℝ) * ((p : ℝ) + 2) := by
  induction p with | zero => simp | succ p ih =>
    have h := integral_sum_sq_pow_succ_pi_gaussianReal p 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.succ_sub_succ_eq_sub, pow_one] at h
    norm_num [Nat.choose, Nat.doubleFactorial] at h
    rw [h, ih, integral_sum_sq_pi_gaussianReal p]; push_cast; ring

/-- Third moment of the standard Gaussian squared norm:
$\mathbb{E}\|X\|_2^6 = p(p + 2)(p + 4)$. -/
theorem integral_sum_sq_pow_three_pi_gaussianReal (p : ℕ) :
    ∫ x : Fin p → ℝ, (∑ r : Fin p, x r ^ 2) ^ 3
      ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) =
      (p : ℝ) * ((p : ℝ) + 2) * ((p : ℝ) + 4) := by
  induction p with | zero => simp | succ p ih =>
    have h := integral_sum_sq_pow_succ_pi_gaussianReal p 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.succ_sub_succ_eq_sub, pow_one] at h
    norm_num [Nat.choose, Nat.doubleFactorial] at h
    rw [h, ih, integral_sum_sq_pow_two_pi_gaussianReal p,
      integral_sum_sq_pi_gaussianReal p]; push_cast; ring

/-- Fourth moment of the standard Gaussian squared norm:
$\mathbb{E}\|X\|_2^8 = p(p + 2)(p + 4)(p + 6)$. -/
theorem integral_sum_sq_pow_four_pi_gaussianReal (p : ℕ) :
    ∫ x : Fin p → ℝ, (∑ r : Fin p, x r ^ 2) ^ 4
      ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) =
      (p : ℝ) * ((p : ℝ) + 2) * ((p : ℝ) + 4) * ((p : ℝ) + 6) := by
  induction p with | zero => simp | succ p ih =>
    have h := integral_sum_sq_pow_succ_pi_gaussianReal p 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.succ_sub_succ_eq_sub, pow_one] at h
    norm_num [Nat.choose, Nat.doubleFactorial] at h
    rw [h, ih, integral_sum_sq_pow_three_pi_gaussianReal p,
      integral_sum_sq_pow_two_pi_gaussianReal p, integral_sum_sq_pi_gaussianReal p]; push_cast; ring

private lemma memLp_all_dotProduct_pi_gaussianReal {p : ℕ} (x : Fin p → ℝ) :
    ∀ r : ℝ≥0, 0 < r → MemLp (fun y : Fin p → ℝ ↦ ∑ k : Fin p, x k * y k) r
      (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) :=
  memLp_all_finsetSum Finset.univ fun k _ ↦
    memLp_all_mul (fun _ _ ↦ memLp_const (x k)) (memLp_all_eval_pi_gaussianReal k)

private lemma integral_dotProduct_pow_succ_pi_gaussianReal {p : ℕ} (x : Fin (p + 1) → ℝ)
    (m : ℕ) :
    ∫ y : Fin (p + 1) → ℝ, (∑ r : Fin (p + 1), x r * y r) ^ m
        ∂(Measure.pi fun _ : Fin (p + 1) ↦ gaussianReal 0 1) =
      ∫ z : Fin p → ℝ, ∫ t : ℝ, (x 0 * t + ∑ r : Fin p, x r.succ * z r) ^ m
        ∂(gaussianReal 0 1) ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) := by
  rw [← integral_comp_measurePreserving (measurePreserving_piFinSuccAbove_zero p)
    (g := fun y : Fin (p + 1) → ℝ ↦ (∑ r : Fin (p + 1), x r * y r) ^ m) (by fun_prop)]
  have hsplit (q : ℝ × (Fin p → ℝ)) :
      (∑ r : Fin (p + 1),
        x r * (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ ℝ) 0).symm q r) ^ m =
        (x 0 * q.1 + ∑ r : Fin p, x r.succ * q.2 r) ^ m := by
    rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, Fin.sum_univ_succ, Fin.cons_zero]
    simp_rw [Fin.cons_succ]
  simp_rw [hsplit]
  exact integral_prod_symm _ ((memLp_all_pow (fun r hr ↦
    (memLp_all_mul (fun _ _ ↦ memLp_const (x 0)) (fun s _ ↦
      (memLp_id_gaussianReal s).comp_measurePreserving measurePreserving_fst) r hr).add
    ((memLp_all_dotProduct_pi_gaussianReal (fun k ↦ x k.succ) r hr).comp_measurePreserving
      measurePreserving_snd)) m 1 one_pos).integrable le_rfl)

/-- Second moment of a fixed-vector inner product with a standard Gaussian vector:
$\mathbb{E}[\langle x, Y \rangle^2] = \|x\|_2^2$. -/
theorem integral_dotProduct_sq_pi_gaussianReal (p : ℕ) (x : Fin p → ℝ) :
    ∫ y : Fin p → ℝ, (∑ r : Fin p, x r * y r) ^ 2
      ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) = ∑ r : Fin p, x r ^ 2 := by
  induction p with | zero => simp | succ p ih =>
    rw [integral_dotProduct_pow_succ_pi_gaussianReal x 2]
    have hinner (z : Fin p → ℝ) :
        ∫ t : ℝ, (x 0 * t + ∑ r : Fin p, x r.succ * z r) ^ 2 ∂gaussianReal 0 1 =
          x 0 ^ 2 + (∑ r : Fin p, x r.succ * z r) ^ 2 := by
      set s := ∑ r : Fin p, x r.succ * z r
      rw [show (fun t : ℝ ↦ (x 0 * t + s) ^ 2) = fun t ↦
        0 * t ^ 4 + 0 * t ^ 3 + x 0 ^ 2 * t ^ 2 + (2 * x 0 * s) * t + s ^ 2 by funext t; ring,
        integral_poly4_gaussianReal]; ring
    simp_rw [hinner]
    rw [integral_add (integrable_const _) ((memLp_all_pow (memLp_all_dotProduct_pi_gaussianReal
        (fun r ↦ x r.succ)) 2 1 one_pos).integrable le_rfl),
      integral_const, probReal_univ, smul_eq_mul, one_mul, ih (fun r ↦ x r.succ),
      Fin.sum_univ_succ]

/-- Fourth moment of a fixed-vector inner product with a standard Gaussian vector:
$\mathbb{E}[\langle x, Y \rangle^4] = 3 \|x\|_2^4$. -/
theorem integral_dotProduct_pow_four_pi_gaussianReal (p : ℕ) (x : Fin p → ℝ) :
    ∫ y : Fin p → ℝ, (∑ r : Fin p, x r * y r) ^ 4
      ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) = 3 * (∑ r : Fin p, x r ^ 2) ^ 2 := by
  induction p with | zero => simp | succ p ih =>
    rw [integral_dotProduct_pow_succ_pi_gaussianReal x 4]
    have hinner (z : Fin p → ℝ) :
        ∫ t : ℝ, (x 0 * t + ∑ r : Fin p, x r.succ * z r) ^ 4 ∂gaussianReal 0 1 =
          3 * x 0 ^ 4 + 6 * x 0 ^ 2 * (∑ r : Fin p, x r.succ * z r) ^ 2 +
            (∑ r : Fin p, x r.succ * z r) ^ 4 := by
      set s := ∑ r : Fin p, x r.succ * z r
      rw [show (fun t : ℝ ↦ (x 0 * t + s) ^ 4) = fun t ↦ x 0 ^ 4 * t ^ 4 +
        (4 * x 0 ^ 3 * s) * t ^ 3 + (6 * x 0 ^ 2 * s ^ 2) * t ^ 2 + (4 * x 0 * s ^ 3) * t + s ^ 4
        by funext t; ring, integral_poly4_gaussianReal]
    simp_rw [hinner]
    have hS2 := (memLp_all_pow (memLp_all_dotProduct_pi_gaussianReal (fun r ↦ x r.succ)) 2 1
      one_pos).integrable le_rfl
    have hS4 := (memLp_all_pow (memLp_all_dotProduct_pi_gaussianReal (fun r ↦ x r.succ)) 4 1
      one_pos).integrable le_rfl
    rw [integral_add _ hS4, integral_add (integrable_const _) (hS2.const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_dotProduct_sq_pi_gaussianReal p (fun r ↦ x r.succ), ih (fun r ↦ x r.succ),
      Fin.sum_univ_succ]
    · ring
    · exact (integrable_const _).add (hS2.const_mul _)

/-- Splitting a standard Gaussian `p × q` matrix into its `q` independent columns on `Fin p → ℝ`
is measure-preserving. -/
theorem measurePreserving_cols_stdGaussianMatrix (p q : ℕ) :
    MeasurePreserving (fun G : Matrix (Fin p) (Fin q) ℝ ↦ fun j : Fin q ↦ fun i : Fin p ↦ G i j)
      (stdGaussianMatrix p q)
      (Measure.pi fun _ : Fin q ↦ Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let e : (j : Fin q) × Fin p ≃ Fin p × Fin q :=
    (Equiv.sigmaEquivProd (Fin q) (Fin p)).trans (Equiv.prodComm (Fin q) (Fin p))
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin p × Fin q ↦ ℝ) e).symm
      (Measure.pi fun _ : Fin p × Fin q ↦ γ) (Measure.pi fun _ : (j : Fin q) × Fin p ↦ γ) :=
    (measurePreserving_piCongrLeft (fun _ : Fin p × Fin q ↦ γ) e).symm
      (MeasurableEquiv.piCongrLeft (fun _ : Fin p × Fin q ↦ ℝ) e)
  exact (((TauCeti.measurePreserving_piCurry (fun (_ : Fin q) (_ : Fin p) ↦ γ)).comp h2).comp
    (measurePreserving_entry_stdGaussianMatrix p q)).congr (by fun_prop)
      (ae_of_all _ fun G ↦ by funext j i; rfl)

/-- For any column `i : Fin q` and power `m : ℕ`, `(Gᵀ * G) i i ^ m` under `stdGaussianMatrix p q`
has the same expectation as `(∑ r : Fin p, x r ^ 2) ^ m` under i.i.d. standard Gaussians. -/
theorem integral_gram_diag_sq_pow (p q : ℕ) (i : Fin q) (m : ℕ) :
    ∫ G : Matrix (Fin p) (Fin q) ℝ, ((Gᵀ * G) i i) ^ m ∂(stdGaussianMatrix p q) =
      ∫ x : Fin p → ℝ, (∑ r : Fin p, x r ^ 2) ^ m
        ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) := by
  have hmp : MeasurePreserving (fun G : Matrix (Fin p) (Fin q) ℝ ↦ fun r : Fin p ↦ G r i)
      (stdGaussianMatrix p q) (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : Fin q ↦ Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)
      i).comp (measurePreserving_cols_stdGaussianMatrix p q)
  have heq : (fun G : Matrix (Fin p) (Fin q) ℝ ↦ ((Gᵀ * G) i i) ^ m) =
      fun G ↦ (∑ r : Fin p, G r i ^ 2) ^ m := by funext G; simp [Matrix.mul_apply, sq]
  rw [heq, integral_comp_measurePreserving hmp
    (by fun_prop : Continuous fun x : Fin p → ℝ ↦ (∑ r : Fin p, x r ^ 2) ^ m)]

end MomentsAndMemLp

/-! ### 2. Column-Covariance Decomposition (`U_1`–`U_7`) -/

section CovUDecomposition

/-- Diagonal entry-squared variance $U_1(p, q) = \mathrm{Var}((A^\top A)_{00}^2)$ ($1 \le q$). -/
def covU1 {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) : ℝ :=
  if hq : 1 ≤ q then Var[fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨0, hq⟩ ⟨0, hq⟩) ^ 2; μ]
  else 0

/-- Definitional unfolding of `covU1`. -/
theorem covU1_def {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) :
    covU1 μ = if hq : 1 ≤ q then
      Var[fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨0, hq⟩ ⟨0, hq⟩) ^ 2; μ] else 0 := rfl

/-- Off-diagonal entry-squared variance
$U_2(p, q) = \mathrm{Var}((A^\top A)_{01}^2)$ ($2 \le q$). -/
def covU2 {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) : ℝ :=
  if hq : 2 ≤ q then
    Var[fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨0, by omega⟩ ⟨1, hq⟩) ^ 2; μ] else 0

/-- Definitional unfolding of `covU2`. -/
theorem covU2_def {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) :
    covU2 μ = if hq : 2 ≤ q then
      Var[fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨0, by omega⟩ ⟨1, hq⟩) ^ 2; μ] else 0 := rfl

/-- Same-row diagonal/off-diagonal covariance $U_3(p, q)$ ($2 \le q$). -/
def covU3 {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) : ℝ :=
  if hq : 2 ≤ q then
    cov[fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2,
      fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨0, by omega⟩ ⟨1, hq⟩) ^ 2; μ] else 0

/-- Definitional unfolding of `covU3`. -/
theorem covU3_def {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) :
    covU3 μ = if hq : 2 ≤ q then
      cov[fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2,
        fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨0, by omega⟩ ⟨1, hq⟩) ^ 2; μ] else 0 := rfl

/-- Same-row off-diagonal covariance $U_4(p, q)$ ($3 \le q$). -/
def covU4 {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) : ℝ :=
  if hq : 3 ≤ q then
    cov[fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨0, by omega⟩ ⟨1, by omega⟩) ^ 2,
      fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨0, by omega⟩ ⟨2, hq⟩) ^ 2; μ] else 0

/-- Definitional unfolding of `covU4`. -/
theorem covU4_def {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) :
    covU4 μ = if hq : 3 ≤ q then
      cov[fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨0, by omega⟩ ⟨1, by omega⟩) ^ 2,
        fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨0, by omega⟩ ⟨2, hq⟩) ^ 2; μ] else 0 := rfl

/-- Disjoint-diagonal covariance $U_5(p, q)$ ($2 \le q$). -/
def covU5 {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) : ℝ :=
  if hq : 2 ≤ q then
    cov[fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2,
      fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨1, hq⟩ ⟨1, hq⟩) ^ 2; μ] else 0

/-- Definitional unfolding of `covU5`. -/
theorem covU5_def {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) :
    covU5 μ = if hq : 2 ≤ q then
      cov[fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2,
        fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨1, hq⟩ ⟨1, hq⟩) ^ 2; μ] else 0 := rfl

/-- Disjoint diagonal/off-diagonal covariance $U_6(p, q)$ ($3 \le q$). -/
def covU6 {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) : ℝ :=
  if hq : 3 ≤ q then
    cov[fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2,
      fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨1, by omega⟩ ⟨2, hq⟩) ^ 2; μ] else 0

/-- Definitional unfolding of `covU6`. -/
theorem covU6_def {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) :
    covU6 μ = if hq : 3 ≤ q then
      cov[fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2,
        fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨1, by omega⟩ ⟨2, hq⟩) ^ 2; μ] else 0 := rfl

/-- Disjoint off-diagonal covariance $U_7(p, q)$ ($4 \le q$). -/
def covU7 {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) : ℝ :=
  if hq : 4 ≤ q then
    cov[fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨0, by omega⟩ ⟨1, by omega⟩) ^ 2,
      fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨2, by omega⟩ ⟨3, hq⟩) ^ 2; μ] else 0

/-- Definitional unfolding of `covU7`. -/
theorem covU7_def {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) :
    covU7 μ = if hq : 4 ≤ q then
      cov[fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨0, by omega⟩ ⟨1, by omega⟩) ^ 2,
        fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ⟨2, by omega⟩ ⟨3, hq⟩) ^ 2; μ] else 0 := rfl

private lemma exists_perm_fin_of_embedding {k q : ℕ} (hkq : k ≤ q) (s : Fin k ↪ Fin q) :
    ∃ e : Equiv.Perm (Fin q), ∀ r : Fin k, e ⟨r.1, lt_of_lt_of_le r.2 hkq⟩ = s r := by
  induction k with
  | zero => exact ⟨Equiv.refl _, fun r ↦ Fin.elim0 r⟩
  | succ k ih =>
      obtain ⟨e₁, he₁⟩ := ih (Nat.le_of_succ_le hkq)
        ⟨fun r ↦ s r.castSucc, fun a b h ↦ by simpa using s.injective h⟩
      let kFin : Fin q := ⟨k, hkq⟩
      refine ⟨e₁ * Equiv.swap kFin (e₁.symm (s (Fin.last k))), fun r ↦ ?_⟩
      by_cases hr : r.1 < k
      · let r' : Fin k := ⟨r.1, hr⟩
        have hne1 : (⟨r.1, lt_of_lt_of_le r.2 hkq⟩ : Fin q) ≠ kFin := by
          intro h; have hv := congrArg Fin.val h; simp only [kFin] at hv; omega
        have hne2 : (⟨r.1, lt_of_lt_of_le r.2 hkq⟩ : Fin q) ≠ e₁.symm (s (Fin.last k)) := by
          intro h; have happ := congrArg e₁ h; rw [Equiv.apply_symm_apply] at happ
          have hv := congrArg Fin.val (s.injective ((he₁ r').symm.trans happ))
          simp only [Fin.val_castSucc, Fin.val_last, r'] at hv; omega
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact (he₁ r').trans (congrArg s (Fin.ext rfl))
      · have hrk : r = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hrk; simp [kFin]

private def embFin2 {α : Type*} {a b : α} (hab : a ≠ b) : Fin 2 ↪ α where
  toFun | ⟨0, _⟩ => a | ⟨1, _⟩ => b
  inj' x y h := by fin_cases x <;> fin_cases y <;> simp_all

private def embFin3 {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ↪ α where
  toFun | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
  inj' x y h := by fin_cases x <;> fin_cases y <;> simp_all

private def embFin4 {α : Type*} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Fin 4 ↪ α where
  toFun | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d
  inj' x y h := by fin_cases x <;> fin_cases y <;> simp_all

private lemma card_le_of_embedding {k q : ℕ} (s : Fin k ↪ Fin q) : k ≤ q := by
  simpa using Fintype.card_le_of_injective s s.injective

private lemma continuous_gramEntrySq {p q : ℕ} (i j : Fin q) :
    Continuous (fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) i j) ^ 2) := by fun_prop

private lemma gramEntrySq_submatrix_col_perm {p q : ℕ} (e : Equiv.Perm (Fin q))
    (A : Matrix (Fin p) (Fin q) ℝ) (i j : Fin q) :
    (((A.submatrix id e)ᵀ * (A.submatrix id e)) i j) ^ 2 = ((Aᵀ * A) (e i) (e j)) ^ 2 := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]

private lemma gramEntrySq_symm {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (i j : Fin q) :
    ((Aᵀ * A) j i) ^ 2 = ((Aᵀ * A) i j) ^ 2 := by
  rw [show (Aᵀ * A) j i = (Aᵀ * A) i j by
    simp [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]]

private def gramEntrySqCov {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ))
    (i j k l : Fin q) : ℝ :=
  cov[fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) i j) ^ 2,
    fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) k l) ^ 2; μ]

private lemma cov_gramEntrySq_of_emb {p q k : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hperm : ∀ e : Equiv.Perm (Fin q), μ.map (fun A ↦ A.submatrix id e) = μ)
    (s : Fin k ↪ Fin q) (a b c d : Fin k) :
    gramEntrySqCov μ (s a) (s b) (s c) (s d) =
      gramEntrySqCov μ ⟨a.1, lt_of_lt_of_le a.2 (card_le_of_embedding s)⟩
        ⟨b.1, lt_of_lt_of_le b.2 (card_le_of_embedding s)⟩
        ⟨c.1, lt_of_lt_of_le c.2 (card_le_of_embedding s)⟩
        ⟨d.1, lt_of_lt_of_le d.2 (card_le_of_embedding s)⟩ := by
  unfold gramEntrySqCov
  obtain ⟨e, he⟩ := exists_perm_fin_of_embedding (card_le_of_embedding s) s
  have hcov := covariance_map (μ := μ) (Z := fun A ↦ A.submatrix id e)
    (X := fun A : Matrix (Fin p) (Fin q) ℝ ↦
      ((Aᵀ * A) ⟨a.1, lt_of_lt_of_le a.2 (card_le_of_embedding s)⟩
        ⟨b.1, lt_of_lt_of_le b.2 (card_le_of_embedding s)⟩) ^ 2)
    (Y := fun A : Matrix (Fin p) (Fin q) ℝ ↦
      ((Aᵀ * A) ⟨c.1, lt_of_lt_of_le c.2 (card_le_of_embedding s)⟩
        ⟨d.1, lt_of_lt_of_le d.2 (card_le_of_embedding s)⟩) ^ 2)
    (continuous_gramEntrySq _ _).aestronglyMeasurable
    (continuous_gramEntrySq _ _).aestronglyMeasurable
    (continuous_id.matrix_submatrix id e).measurable.aemeasurable
  rw [hperm e] at hcov; simp only [Function.comp_def, gramEntrySq_submatrix_col_perm] at hcov
  rw [← he a, ← he b, ← he c, ← he d, hcov]

private lemma cov_gramEntrySq_u1 {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hperm : ∀ e : Equiv.Perm (Fin q), μ.map (fun A ↦ A.submatrix id e) = μ) (i : Fin q) :
    gramEntrySqCov μ i i i i = covU1 μ := by
  let s : Fin 1 ↪ Fin q := ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
  have h : gramEntrySqCov μ i i i i = _ := cov_gramEntrySq_of_emb hperm s 0 0 0 0
  rw [h, gramEntrySqCov, covariance_self (continuous_gramEntrySq _ _).aemeasurable,
    covU1_def, dite_eq_left_of_eq_true (eq_true (card_le_of_embedding s))]; rfl

private lemma cov_gramEntrySq_u2 {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hperm : ∀ e : Equiv.Perm (Fin q), μ.map (fun A ↦ A.submatrix id e) = μ)
    {i j : Fin q} (hij : i ≠ j) : gramEntrySqCov μ i j i j = covU2 μ := by
  have h : gramEntrySqCov μ i j i j = _ := cov_gramEntrySq_of_emb hperm (embFin2 hij) 0 1 0 1
  rw [h, gramEntrySqCov, covariance_self (continuous_gramEntrySq _ _).aemeasurable,
    covU2_def, dite_eq_left_of_eq_true (eq_true (card_le_of_embedding (embFin2 hij)))]; rfl

private lemma cov_gramEntrySq_u3 {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hperm : ∀ e : Equiv.Perm (Fin q), μ.map (fun A ↦ A.submatrix id e) = μ)
    {i j : Fin q} (hij : i ≠ j) : gramEntrySqCov μ i i i j = covU3 μ := by
  rw [covU3_def, dite_eq_left_of_eq_true (eq_true (card_le_of_embedding (embFin2 hij)))]
  exact cov_gramEntrySq_of_emb hperm (embFin2 hij) 0 0 0 1

private lemma cov_gramEntrySq_u4 {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hperm : ∀ e : Equiv.Perm (Fin q), μ.map (fun A ↦ A.submatrix id e) = μ)
    {i j k : Fin q} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    gramEntrySqCov μ i j i k = covU4 μ := by
  rw [covU4_def, dite_eq_left_of_eq_true (eq_true (card_le_of_embedding (embFin3 hij hik hjk)))]
  exact cov_gramEntrySq_of_emb hperm (embFin3 hij hik hjk) 0 1 0 2

private lemma cov_gramEntrySq_u5 {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hperm : ∀ e : Equiv.Perm (Fin q), μ.map (fun A ↦ A.submatrix id e) = μ)
    {i j : Fin q} (hij : i ≠ j) : gramEntrySqCov μ i i j j = covU5 μ := by
  rw [covU5_def, dite_eq_left_of_eq_true (eq_true (card_le_of_embedding (embFin2 hij)))]
  exact cov_gramEntrySq_of_emb hperm (embFin2 hij) 0 0 1 1

private lemma cov_gramEntrySq_u6 {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hperm : ∀ e : Equiv.Perm (Fin q), μ.map (fun A ↦ A.submatrix id e) = μ)
    {i j k : Fin q} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    gramEntrySqCov μ i i j k = covU6 μ := by
  rw [covU6_def, dite_eq_left_of_eq_true (eq_true (card_le_of_embedding (embFin3 hij hik hjk)))]
  exact cov_gramEntrySq_of_emb hperm (embFin3 hij hik hjk) 0 0 1 2

private lemma cov_gramEntrySq_u7 {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hperm : ∀ e : Equiv.Perm (Fin q), μ.map (fun A ↦ A.submatrix id e) = μ)
    {i j k l : Fin q} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    gramEntrySqCov μ i j k l = covU7 μ := by
  rw [covU7_def,
    dite_eq_left_of_eq_true (eq_true (card_le_of_embedding (embFin4 hij hik hil hjk hjl hkl)))]
  exact cov_gramEntrySq_of_emb hperm (embFin4 hij hik hil hjk hjl hkl) 0 1 2 3

private lemma sum_eq_mul_of_forall {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ)
    (h : ∀ x ∈ s, f x = c) : ∑ x ∈ s, f x = (s.card : ℝ) * c := by
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

private lemma card_erase_fin_cast {q : ℕ} (i : Fin q) :
    ((Finset.univ.erase i).card : ℝ) = (q : ℝ) - 1 := by
  have h1 : 1 ≤ q := by have := i.isLt; omega
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.cast_sub h1, Nat.cast_one]

private lemma card_erase2_fin_cast {q : ℕ} {i j : Fin q} (hij : j ∈ Finset.univ.erase i) :
    (((Finset.univ.erase i).erase j).card : ℝ) = (q : ℝ) - 2 := by
  have h2 : 2 ≤ q := card_le_of_embedding (embFin2 (Finset.ne_of_mem_erase hij).symm)
  rw [show ((Finset.univ.erase i).erase j).card = q - 2 by
    rw [Finset.card_erase_of_mem hij, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin]; omega, Nat.cast_sub h2, Nat.cast_ofNat]

private lemma card_erase3_fin_cast {q : ℕ} {i j k : Fin q}
    (hij : j ∈ Finset.univ.erase i) (hk : k ∈ (Finset.univ.erase i).erase j) :
    ((((Finset.univ.erase i).erase j).erase k).card : ℝ) = (q : ℝ) - 3 := by
  have h3 : 3 ≤ q := card_le_of_embedding (embFin3 (Finset.ne_of_mem_erase hij).symm
    (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm (Finset.ne_of_mem_erase hk).symm)
  rw [show (((Finset.univ.erase i).erase j).erase k).card = q - 3 by
    rw [Finset.card_erase_of_mem hk, Finset.card_erase_of_mem hij,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega,
    Nat.cast_sub h3, Nat.cast_ofNat]

private lemma sum_erase1 {q : ℕ} (a : Fin q) (g : Fin q → ℝ) (c : ℝ) (hg : ∀ x ≠ a, g x = c) :
    ∑ x : Fin q, g x = g a + ((q : ℝ) - 1) * c := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ a),
    sum_eq_mul_of_forall _ _ c fun x hx ↦ hg x (Finset.ne_of_mem_erase hx),
    card_erase_fin_cast]

private lemma sum_erase2 {q : ℕ} {a b : Fin q} (hab : b ∈ Finset.univ.erase a) (g : Fin q → ℝ)
    (c : ℝ) (hg : ∀ x, x ≠ a → x ≠ b → g x = c) :
    ∑ x ∈ Finset.univ.erase a, g x = g b + ((q : ℝ) - 2) * c := by
  rw [← Finset.add_sum_erase (Finset.univ.erase a) g hab,
    sum_eq_mul_of_forall _ _ c fun x hx ↦ hg x
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
      (Finset.ne_of_mem_erase hx), card_erase2_fin_cast hab]

private lemma sum_fin_four_covU {q : ℕ} (f : Fin q → Fin q → Fin q → Fin q → ℝ)
    (u1 u2 u3 u4 u5 u6 u7 : ℝ)
    (hsym1 : ∀ i j k l, f j i k l = f i j k l) (hsym2 : ∀ i j k l, f i j l k = f i j k l)
    (hcomm : ∀ i j k l, f k l i j = f i j k l) (hu1 : ∀ i, f i i i i = u1)
    (hu2 : ∀ i j, i ≠ j → f i j i j = u2) (hu3 : ∀ i j, i ≠ j → f i i i j = u3)
    (hu4 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → f i j i k = u4)
    (hu5 : ∀ i j, i ≠ j → f i i j j = u5)
    (hu6 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → f i i j k = u6)
    (hu7 : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → f i j k l = u7) :
    ∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin q, ∑ l : Fin q, f i j k l =
      (q : ℝ) * u1 + (q : ℝ) * ((q : ℝ) - 1) * (2 * u2 + 4 * u3 + u5) +
        2 * (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) * (2 * u4 + u6) +
        (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) * ((q : ℝ) - 3) * u7 := by
  have hsplit_l (a b c : Fin q) :
      ∑ l : Fin q, f a b c l = f a b c c + ∑ l ∈ Finset.univ.erase c, f a b c l :=
    (Finset.add_sum_erase Finset.univ (f a b c) (Finset.mem_univ c)).symm
  have hdiag (i : Fin q) : ∑ k : Fin q, ∑ l : Fin q, f i i k l =
      u1 + ((q : ℝ) - 1) * (2 * u3 + u5) + ((q : ℝ) - 1) * ((q : ℝ) - 2) * u6 := by
    simp_rw [hsplit_l i i, Finset.sum_add_distrib]
    have hA : ∑ k : Fin q, f i i k k = u1 + ((q : ℝ) - 1) * u5 := by
      rw [sum_erase1 i (fun k ↦ f i i k k) u5 fun k hk ↦ hu5 i k hk.symm, hu1]
    have hB1 : ∑ l ∈ Finset.univ.erase i, f i i i l = ((q : ℝ) - 1) * u3 := by
      rw [sum_eq_mul_of_forall _ _ u3 fun l hl ↦ hu3 i l (Finset.ne_of_mem_erase hl).symm,
        card_erase_fin_cast]
    have hB : ∑ k : Fin q, ∑ l ∈ Finset.univ.erase k, f i i k l =
        ((q : ℝ) - 1) * u3 + ((q : ℝ) - 1) * (u3 + ((q : ℝ) - 2) * u6) := by
      rw [sum_erase1 i (fun k ↦ ∑ l ∈ Finset.univ.erase k, f i i k l) (u3 + ((q : ℝ) - 2) * u6)
        (fun k hk ↦ ?_), hB1]
      have hik : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ _⟩
      rw [sum_erase2 hik (f i i k) u6 fun l hlk hli ↦ hu6 i k l hk.symm hli.symm hlk.symm,
        hsym2, hu3 i k hk.symm]
    rw [hA, hB]; ring
  have hoff1 (a b : Fin q) (hab : b ∈ Finset.univ.erase a) :
      ∑ l ∈ Finset.univ.erase a, f a b a l = u2 + ((q : ℝ) - 2) * u4 := by
    rw [sum_erase2 hab (f a b a) u4 fun l hla hlb ↦
      hu4 a b l (Finset.ne_of_mem_erase hab).symm hla.symm hlb.symm,
      hu2 a b (Finset.ne_of_mem_erase hab).symm]
  have hoff {i j : Fin q} (hij : j ∈ Finset.univ.erase i) :
      ∑ k : Fin q, ∑ l : Fin q, f i j k l =
        2 * u2 + 2 * u3 + ((q : ℝ) - 2) * (4 * u4 + u6) + ((q : ℝ) - 2) * ((q : ℝ) - 3) * u7 := by
    have hne : i ≠ j := (Finset.ne_of_mem_erase hij).symm
    have hji : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    simp_rw [hsplit_l i j, Finset.sum_add_distrib]
    have hA : ∑ k : Fin q, f i j k k = 2 * u3 + ((q : ℝ) - 2) * u6 := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ f i j k k) (Finset.mem_univ i),
        sum_erase2 hij (fun k ↦ f i j k k) u6 fun k hki hkj ↦ by
          rw [hcomm]; exact hu6 k i j hki hkj hne,
        show f i j i i = u3 by rw [hcomm, hu3 i j hne],
        show f i j j j = u3 by rw [hcomm, hsym2, hu3 j i hne.symm]]; ring
    have hB : ∑ k : Fin q, ∑ l ∈ Finset.univ.erase k, f i j k l =
        (u2 + ((q : ℝ) - 2) * u4) + ((u2 + ((q : ℝ) - 2) * u4) +
          ((q : ℝ) - 2) * (2 * u4 + ((q : ℝ) - 3) * u7)) := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ ∑ l ∈ Finset.univ.erase k, f i j k l)
          (Finset.mem_univ i),
        sum_erase2 hij (fun k ↦ ∑ l ∈ Finset.univ.erase k, f i j k l)
          (2 * u4 + ((q : ℝ) - 3) * u7) fun k hki hkj ↦ ?_,
        hoff1 i j hij, show ∑ l ∈ Finset.univ.erase j, f i j j l = u2 + ((q : ℝ) - 2) * u4 by
          simp_rw [hsym1 j i]; exact hoff1 j i hji]
      have hik : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ _⟩
      have hjk : j ∈ (Finset.univ.erase k).erase i :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase k) (f i j k) hik,
        ← Finset.add_sum_erase ((Finset.univ.erase k).erase i) (f i j k) hjk,
        show f i j k i = u4 by rw [hsym2]; exact hu4 i j k hne hki.symm hkj.symm,
        show f i j k j = u4 by rw [hsym1, hsym2]; exact hu4 j i k hne.symm hkj.symm hki.symm,
        sum_eq_mul_of_forall _ _ u7 fun l hl ↦ hu7 i j k l hne hki.symm
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)).symm hkj.symm
          (Finset.ne_of_mem_erase hl).symm
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))).symm,
        card_erase3_fin_cast hik hjk]; ring
    rw [hA, hB]; ring
  have houter (i : Fin q) : ∑ j : Fin q, ∑ k : Fin q, ∑ l : Fin q, f i j k l =
      (u1 + ((q : ℝ) - 1) * (2 * u3 + u5) + ((q : ℝ) - 1) * ((q : ℝ) - 2) * u6) +
      ((q : ℝ) - 1) * (2 * u2 + 2 * u3 + ((q : ℝ) - 2) * (4 * u4 + u6) +
        ((q : ℝ) - 2) * ((q : ℝ) - 3) * u7) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ∑ k : Fin q, ∑ l : Fin q, f i j k l)
        (Finset.mem_univ i), hdiag i,
      sum_eq_mul_of_forall _ _ _ fun j hj ↦ hoff hj, card_erase_fin_cast]
  simp_rw [houter, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma variance_sum_prod_eq {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Fintype ι] [Fintype κ] (Y : ι → κ → Ω → ℝ)
    (hY : ∀ i j, MemLp (Y i j) 2 μ) :
    Var[fun ω ↦ ∑ i : ι, ∑ j : κ, Y i j ω; μ] =
      ∑ i : ι, ∑ j : κ, ∑ k : ι, ∑ l : κ, cov[Y i j, Y k l; μ] := by
  have h1 : (fun ω ↦ ∑ i : ι, ∑ j : κ, Y i j ω) = fun ω ↦ ∑ t : ι × κ, Y t.1 t.2 ω := by
    funext ω; simp [Fintype.sum_prod_type]
  rw [h1, variance_fun_sum (X := fun t : ι × κ ↦ Y t.1 t.2) (fun t ↦ hY t.1 t.2),
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [Fintype.sum_prod_type]

/-- **Column-covariance decomposition (`exact_variance.tex`, lines 15–29)**:
for any finite column-permutation-invariant measure `μ` on `p × q` matrices with
`MemLp schattenFourPow 2 μ`,
$\mathrm{Var}(\mathrm{tr}((A^\top A)^2)) = q U_1 + q(q-1)(2U_2 + 4U_3 + U_5) +
2q(q-1)(q-2)(2U_4 + U_6) + q(q-1)(q-2)(q-3)U_7$. -/
theorem variance_schattenFourPow_eq_covU {p q : ℕ}
    {μ : Measure (Matrix (Fin p) (Fin q) ℝ)} [IsFiniteMeasure μ]
    (hmem : MemLp (schattenFourPow (p := p) (q := q)) 2 μ)
    (hperm : ∀ e : Equiv.Perm (Fin q), μ.map (fun A ↦ A.submatrix id e) = μ) :
    Var[schattenFourPow (p := p) (q := q); μ] =
      (q : ℝ) * covU1 μ +
        (q : ℝ) * ((q : ℝ) - 1) * (2 * covU2 μ + 4 * covU3 μ + covU5 μ) +
        2 * (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) * (2 * covU4 μ + covU6 μ) +
        (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) * ((q : ℝ) - 3) * covU7 μ := by
  have hX_mem (i j : Fin q) :
      MemLp (fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) i j) ^ 2) 2 μ := by
    refine hmem.mono' (continuous_gramEntrySq i j).aestronglyMeasurable (ae_of_all _ fun A ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), schattenFourPow_eq_sum_sq]
    exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i))
  rw [show Var[schattenFourPow (p := p) (q := q); μ] =
      ∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin q, ∑ l : Fin q, gramEntrySqCov μ i j k l by
    rw [show (schattenFourPow (p := p) (q := q)) =
      fun A ↦ ∑ i : Fin q, ∑ j : Fin q, ((Aᵀ * A) i j) ^ 2 from funext schattenFourPow_eq_sum_sq]
    exact variance_sum_prod_eq
      (fun (i j : Fin q) (A : Matrix (Fin p) (Fin q) ℝ) ↦ ((Aᵀ * A) i j) ^ 2) hX_mem]
  exact sum_fin_four_covU (gramEntrySqCov μ)
    (covU1 μ) (covU2 μ) (covU3 μ) (covU4 μ) (covU5 μ) (covU6 μ) (covU7 μ)
    (fun i j _ _ ↦ by unfold gramEntrySqCov; congr 1; funext A; exact gramEntrySq_symm A i j)
    (fun _ _ k l ↦ by unfold gramEntrySqCov; congr 1; funext A; exact gramEntrySq_symm A k l)
    (fun _ _ _ _ ↦ covariance_comm _ _)
    (cov_gramEntrySq_u1 hperm) (fun _ _ ↦ cov_gramEntrySq_u2 hperm)
    (fun _ _ ↦ cov_gramEntrySq_u3 hperm) (fun _ _ _ ↦ cov_gramEntrySq_u4 hperm)
    (fun _ _ ↦ cov_gramEntrySq_u5 hperm) (fun _ _ _ ↦ cov_gramEntrySq_u6 hperm)
    (fun _ _ _ _ ↦ cov_gramEntrySq_u7 hperm)

/-- `stdGaussianMatrix p q` is invariant under column permutations `A ↦ A.submatrix id e`. -/
theorem measurePreserving_submatrix_col_perm_stdGaussianMatrix (p q : ℕ)
    (e : Equiv.Perm (Fin q)) :
    MeasurePreserving (fun A : Matrix (Fin p) (Fin q) ℝ ↦ A.submatrix id e)
      (stdGaussianMatrix p q) (stdGaussianMatrix p q) := by
  let R : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun a b ↦ if a = e b then 1 else 0
  have hR : Rᵀ * R = 1 := by
    ext i j
    simp only [R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e i)]
    · simp [e.injective.eq_iff]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact (measurePreserving_mul_right_stdGaussianMatrix (m := p) hR).congr (by fun_prop)
    (ae_of_all _ fun A ↦ by ext i j; simp [R, Matrix.mul_apply, Matrix.submatrix_apply])

end CovUDecomposition

/-! ### 3. Exact Gaussian Values of `U_1`–`U_7` -/

section GaussianCovU

private lemma gramEntrySq_col_apply {p q : ℕ} (G : Matrix (Fin p) (Fin q) ℝ) (i j : Fin q) :
    ((Gᵀ * G) i j) ^ 2 = (∑ r : Fin p, G r i * G r j) ^ 2 := by
  simp [Matrix.mul_apply, Matrix.transpose_apply]

private lemma gramEntrySq_diag_col_apply {p q : ℕ} (G : Matrix (Fin p) (Fin q) ℝ) (i : Fin q) :
    ((Gᵀ * G) i i) ^ 2 = (∑ r : Fin p, G r i ^ 2) ^ 2 := by
  rw [gramEntrySq_col_apply]; simp_rw [← sq]

private lemma measurePreserving_two_cols_stdGaussianMatrix {p q : ℕ} {i j : Fin q}
    (hij : i ≠ j) :
    MeasurePreserving
      (fun G : Matrix (Fin p) (Fin q) ℝ ↦ (fun r : Fin p ↦ G r i, fun r : Fin p ↦ G r j))
      (stdGaussianMatrix p q)
      ((Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)) :=
  (TauCeti.measurePreserving_eval_pair
    (fun _ : Fin q ↦ Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) hij).comp
      (measurePreserving_cols_stdGaussianMatrix p q)

private lemma measurePreserving_three_cols_stdGaussianMatrix {p q : ℕ} (hq : 3 ≤ q) :
    MeasurePreserving
      (fun G : Matrix (Fin p) (Fin q) ℝ ↦
        (fun r : Fin p ↦ G r ⟨0, by omega⟩, fun r : Fin p ↦ G r ⟨1, by omega⟩,
          fun r : Fin p ↦ G r ⟨2, hq⟩))
      (stdGaussianMatrix p q)
      ((Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).prod
        ((Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1))) := by
  let μπ : Measure (Fin p → ℝ) := Measure.pi fun _ : Fin p ↦ gaussianReal 0 1
  let e3 : Fin 3 ↪ Fin q :=
    embFin3 (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, by omega⟩)
      (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin q) ≠ ⟨2, hq⟩)
      (by simp [Fin.ext_iff] : (⟨1, by omega⟩ : Fin q) ≠ ⟨2, hq⟩)
  refine ((TauCeti.measurePreserving_finThreeArrow μπ).comp
    ((TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin q ↦ μπ) e3).comp
      (measurePreserving_cols_stdGaussianMatrix p q))).congr (by fun_prop) (ae_of_all _ fun G ↦ ?_)
  change TauCeti.finThreeArrow (fun i : Fin 3 ↦ (fun j r ↦ G r j) (e3 i)) = _
  rw [TauCeti.finThreeArrow_apply]; rfl

private lemma integrable_gramEntrySq_prod_stdGaussianMatrix {p q : ℕ} (i j k l : Fin q) :
    Integrable (fun A : Matrix (Fin p) (Fin q) ℝ ↦
      ((Aᵀ * A) i j) ^ 2 * ((Aᵀ * A) k l) ^ 2) (stdGaussianMatrix p q) :=
  (by simpa using memLp_all_gramEntrySq_stdGaussianMatrix p q i j 2 two_pos :
      MemLp (fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) i j) ^ 2) (2 : ℝ≥0∞)
        (stdGaussianMatrix p q)).integrable_mul
    (by simpa using memLp_all_gramEntrySq_stdGaussianMatrix p q k l 2 two_pos)

private lemma integral_two_cols_stdGaussianMatrix {p q : ℕ} {i j : Fin q} (hij : i ≠ j)
    {g : (Fin p → ℝ) × (Fin p → ℝ) → ℝ} (hg : Continuous g)
    (hint : Integrable (fun A : Matrix (Fin p) (Fin q) ℝ ↦
      g (fun r ↦ A r i, fun r ↦ A r j)) (stdGaussianMatrix p q)) :
    ∫ A : Matrix (Fin p) (Fin q) ℝ, g (fun r ↦ A r i, fun r ↦ A r j) ∂(stdGaussianMatrix p q) =
      ∫ x : Fin p → ℝ, ∫ y : Fin p → ℝ, g (x, y)
        ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)
        ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) := by
  have hmp := measurePreserving_two_cols_stdGaussianMatrix (p := p) hij
  have hint' : Integrable g ((Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)) := by
    rw [← hmp.map_eq, integrable_map_measure hg.aestronglyMeasurable hmp.measurable.aemeasurable]
    exact hint
  rw [integral_comp_measurePreserving hmp hg, integral_prod _ hint']

private lemma integral_gramEntrySq_diag_stdGaussianMatrix {p q : ℕ} (i : Fin q) :
    ∫ A : Matrix (Fin p) (Fin q) ℝ, ((Aᵀ * A) i i) ^ 2 ∂(stdGaussianMatrix p q) =
      (p : ℝ) * ((p : ℝ) + 2) := by
  rw [integral_gram_diag_sq_pow, integral_sum_sq_pow_two_pi_gaussianReal]

private lemma integral_gramEntrySq_off_stdGaussianMatrix {p q : ℕ} {i j : Fin q}
    (hij : i ≠ j) :
    ∫ A : Matrix (Fin p) (Fin q) ℝ, ((Aᵀ * A) i j) ^ 2 ∂(stdGaussianMatrix p q) = (p : ℝ) := by
  have heq : (fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) i j) ^ 2) =
      fun A ↦ (∑ r : Fin p, A r i * A r j) ^ 2 := funext fun A ↦ gramEntrySq_col_apply A i j
  rw [heq, integral_two_cols_stdGaussianMatrix hij (g := fun z ↦ (∑ r : Fin p, z.1 r * z.2 r) ^ 2)
    (by fun_prop) (by simpa [heq] using
      (memLp_all_gramEntrySq_stdGaussianMatrix p q i j 2 two_pos).integrable one_le_two)]
  simp_rw [integral_dotProduct_sq_pi_gaussianReal, integral_sum_sq_pi_gaussianReal]

private lemma memLp_normSq_sq_pi (p : ℕ) :
    MemLp (fun x : Fin p → ℝ ↦ (∑ r : Fin p, x r ^ 2) ^ 2) 2
      (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) :=
  memLp_all_pow (memLp_all_finsetSum Finset.univ fun r _ ↦
    memLp_all_pow (memLp_all_eval_pi_gaussianReal r) 2) 2 2 two_pos

private lemma memLp_dotProduct_sq_pi (p : ℕ) :
    MemLp (fun z : (Fin p → ℝ) × (Fin p → ℝ) ↦ (∑ r : Fin p, z.1 r * z.2 r) ^ 2) 2
      ((Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)) := by
  have hmp := measurePreserving_two_cols_stdGaussianMatrix (p := p) (by decide : (0 : Fin 2) ≠ 1)
  rw [← hmp.map_eq, memLp_map_measure_iff (by fun_prop : Continuous _).aestronglyMeasurable
    hmp.measurable.aemeasurable]
  simpa [Function.comp_def, gramEntrySq_col_apply] using
    memLp_all_gramEntrySq_stdGaussianMatrix p 2 0 1 2 two_pos

private lemma covariance_comp_fst_snd_eq_zero {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} {ν₁ : Measure α} {ν₂ : Measure β}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {φ : Ω → α × β}
    (hmp : MeasurePreserving φ μ (ν₁.prod ν₂)) {g₁ : α → ℝ} {g₂ : β → ℝ}
    (hg₁ : MemLp g₁ 2 ν₁) (hg₂ : MemLp g₂ 2 ν₂) :
    cov[fun ω ↦ g₁ (φ ω).1, fun ω ↦ g₂ (φ ω).2; μ] = 0 := by
  change cov[(fun z : α × β ↦ g₁ z.1) ∘ φ, (fun z : α × β ↦ g₂ z.2) ∘ φ; μ] = 0
  rw [← covariance_map
    (hmp.map_eq ▸ (hg₁.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst))
    (hmp.map_eq ▸ (hg₂.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd))
    hmp.measurable.aemeasurable, hmp.map_eq]
  exact covariance_fst_snd_prod hg₁ hg₂

/-- Exact value $U_1(p, q) = 8p(p+2)(p+3)$ for $1 \le q$ (`exact_variance.tex`, lines 90–94). -/
theorem covU1_stdGaussianMatrix {p q : ℕ} (hq : 1 ≤ q) :
    covU1 (stdGaussianMatrix p q) = 8 * (p : ℝ) * ((p : ℝ) + 2) * ((p : ℝ) + 3) := by
  rw [covU1_def, dite_eq_left_of_eq_true (eq_true hq)]
  let i0 : Fin q := ⟨0, hq⟩
  rw [variance_eq_sub (memLp_all_gramEntrySq_stdGaussianMatrix p q i0 i0 2 two_pos)]
  simp only [Pi.pow_apply]
  rw [show (fun A : Matrix (Fin p) (Fin q) ℝ ↦ (((Aᵀ * A) i0 i0) ^ 2) ^ 2) =
      fun A ↦ ((Aᵀ * A) i0 i0) ^ 4 by funext A; ring,
    integral_gram_diag_sq_pow, integral_sum_sq_pow_four_pi_gaussianReal,
    integral_gramEntrySq_diag_stdGaussianMatrix i0]; ring

/-- Exact value $U_2(p, q) = 2p(p+3)$ for $2 \le q$ (`exact_variance.tex`, lines 96–102). -/
theorem covU2_stdGaussianMatrix {p q : ℕ} (hq : 2 ≤ q) :
    covU2 (stdGaussianMatrix p q) = 2 * (p : ℝ) * ((p : ℝ) + 3) := by
  rw [covU2_def, dite_eq_left_of_eq_true (eq_true hq)]
  let i0 : Fin q := ⟨0, by omega⟩; let i1 : Fin q := ⟨1, hq⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  rw [variance_eq_sub (memLp_all_gramEntrySq_stdGaussianMatrix p q i0 i1 2 two_pos)]
  simp only [Pi.pow_apply]
  have heq : (fun A : Matrix (Fin p) (Fin q) ℝ ↦ (((Aᵀ * A) i0 i1) ^ 2) ^ 2) =
      fun A ↦ (∑ r : Fin p, A r i0 * A r i1) ^ 4 := by
    funext A; rw [gramEntrySq_col_apply]; ring
  rw [heq, integral_two_cols_stdGaussianMatrix hne (g := fun z ↦ (∑ r : Fin p, z.1 r * z.2 r) ^ 4)
    (by fun_prop) (by simpa [← heq] using
      (memLp_all_gramEntrySq_stdGaussianMatrix p q i0 i1 2 two_pos).integrable_sq)]
  simp_rw [integral_dotProduct_pow_four_pi_gaussianReal, integral_const_mul,
    integral_sum_sq_pow_two_pi_gaussianReal, integral_gramEntrySq_off_stdGaussianMatrix hne]; ring

/-- Exact value $U_3(p, q) = 4p(p+2)$ for $2 \le q$ (`exact_variance.tex`, lines 104–110). -/
theorem covU3_stdGaussianMatrix {p q : ℕ} (hq : 2 ≤ q) :
    covU3 (stdGaussianMatrix p q) = 4 * (p : ℝ) * ((p : ℝ) + 2) := by
  rw [covU3_def, dite_eq_left_of_eq_true (eq_true hq)]
  let i0 : Fin q := ⟨0, by omega⟩; let i1 : Fin q := ⟨1, hq⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  rw [covariance_eq_sub (memLp_all_gramEntrySq_stdGaussianMatrix p q i0 i0 2 two_pos)
    (memLp_all_gramEntrySq_stdGaussianMatrix p q i0 i1 2 two_pos)]
  have heq : (fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) i0 i0) ^ 2 * ((Aᵀ * A) i0 i1) ^ 2) =
      fun A ↦ (∑ r : Fin p, A r i0 ^ 2) ^ 2 * (∑ r : Fin p, A r i0 * A r i1) ^ 2 := by
    funext A; rw [gramEntrySq_diag_col_apply, gramEntrySq_col_apply]
  have h12 : ∫ A : Matrix (Fin p) (Fin q) ℝ,
      (((Aᵀ * A) i0 i0) ^ 2 * ((Aᵀ * A) i0 i1) ^ 2) ∂(stdGaussianMatrix p q) =
      (p : ℝ) * ((p : ℝ) + 2) * ((p : ℝ) + 4) := by
    rw [heq, integral_two_cols_stdGaussianMatrix hne
      (g := fun z ↦ (∑ r : Fin p, z.1 r ^ 2) ^ 2 * (∑ r : Fin p, z.1 r * z.2 r) ^ 2)
      (by fun_prop)
      (by simpa [← heq] using integrable_gramEntrySq_prod_stdGaussianMatrix i0 i0 i0 i1)]
    have hinner (x : Fin p → ℝ) :
        ∫ y : Fin p → ℝ, (∑ r : Fin p, x r ^ 2) ^ 2 * (∑ r : Fin p, x r * y r) ^ 2
          ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) = (∑ r : Fin p, x r ^ 2) ^ 3 := by
      rw [integral_const_mul, integral_dotProduct_sq_pi_gaussianReal]; ring
    simp_rw [hinner, integral_sum_sq_pow_three_pi_gaussianReal]
  change (∫ A, ((Aᵀ * A) i0 i0) ^ 2 * ((Aᵀ * A) i0 i1) ^ 2 ∂stdGaussianMatrix p q) -
    (∫ A, ((Aᵀ * A) i0 i0) ^ 2 ∂stdGaussianMatrix p q) *
      (∫ A, ((Aᵀ * A) i0 i1) ^ 2 ∂stdGaussianMatrix p q) = _
  rw [h12, integral_gramEntrySq_diag_stdGaussianMatrix i0,
    integral_gramEntrySq_off_stdGaussianMatrix hne]; ring

/-- Exact value $U_4(p, q) = 2p$ for $3 \le q$ (`exact_variance.tex`, lines 112–117). -/
theorem covU4_stdGaussianMatrix {p q : ℕ} (hq : 3 ≤ q) :
    covU4 (stdGaussianMatrix p q) = 2 * (p : ℝ) := by
  rw [covU4_def, dite_eq_left_of_eq_true (eq_true hq)]
  let i0 : Fin q := ⟨0, by omega⟩; let i1 : Fin q := ⟨1, by omega⟩; let i2 : Fin q := ⟨2, hq⟩
  rw [covariance_eq_sub (memLp_all_gramEntrySq_stdGaussianMatrix p q i0 i1 2 two_pos)
    (memLp_all_gramEntrySq_stdGaussianMatrix p q i0 i2 2 two_pos)]
  have h12 : ∫ A : Matrix (Fin p) (Fin q) ℝ,
      (((Aᵀ * A) i0 i1) ^ 2 * ((Aᵀ * A) i0 i2) ^ 2) ∂(stdGaussianMatrix p q) =
      (p : ℝ) * ((p : ℝ) + 2) := by
    have hmp := measurePreserving_three_cols_stdGaussianMatrix (p := p) hq
    have heq : (fun A : Matrix (Fin p) (Fin q) ℝ ↦
        ((Aᵀ * A) i0 i1) ^ 2 * ((Aᵀ * A) i0 i2) ^ 2) =
        fun G ↦ (∑ r : Fin p, G r ⟨0, by omega⟩ * G r ⟨1, by omega⟩) ^ 2 *
          (∑ r : Fin p, G r ⟨0, by omega⟩ * G r ⟨2, hq⟩) ^ 2 := by
      funext A; rw [gramEntrySq_col_apply, gramEntrySq_col_apply]
    have hint : Integrable
        (fun z : (Fin p → ℝ) × (Fin p → ℝ) × (Fin p → ℝ) ↦
          (∑ r : Fin p, z.1 r * z.2.1 r) ^ 2 * (∑ r : Fin p, z.1 r * z.2.2 r) ^ 2)
        ((Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).prod
          ((Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1))) := by
      rw [← hmp.map_eq, integrable_map_measure
        (by fun_prop : Continuous _).aestronglyMeasurable hmp.measurable.aemeasurable]
      simpa [Function.comp_def, ← heq] using
        integrable_gramEntrySq_prod_stdGaussianMatrix i0 i1 i0 i2
    rw [heq, integral_comp_measurePreserving hmp
      (g := fun z : (Fin p → ℝ) × (Fin p → ℝ) × (Fin p → ℝ) ↦
        (∑ r : Fin p, z.1 r * z.2.1 r) ^ 2 * (∑ r : Fin p, z.1 r * z.2.2 r) ^ 2)
      (by fun_prop), integral_prod _ hint]
    have hinner (x : Fin p → ℝ) :
        ∫ yz : (Fin p → ℝ) × (Fin p → ℝ),
          (∑ r : Fin p, x r * yz.1 r) ^ 2 * (∑ r : Fin p, x r * yz.2 r) ^ 2
          ∂((Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)) = (∑ r : Fin p, x r ^ 2) ^ 2 := by
      rw [integral_prod_mul (fun y : Fin p → ℝ ↦ (∑ r : Fin p, x r * y r) ^ 2)
        (fun z : Fin p → ℝ ↦ (∑ r : Fin p, x r * z r) ^ 2),
        integral_dotProduct_sq_pi_gaussianReal, sq]
    simp_rw [hinner, integral_sum_sq_pow_two_pi_gaussianReal]
  change (∫ A, ((Aᵀ * A) i0 i1) ^ 2 * ((Aᵀ * A) i0 i2) ^ 2 ∂stdGaussianMatrix p q) -
    (∫ A, ((Aᵀ * A) i0 i1) ^ 2 ∂stdGaussianMatrix p q) *
      (∫ A, ((Aᵀ * A) i0 i2) ^ 2 ∂stdGaussianMatrix p q) = _
  rw [h12, integral_gramEntrySq_off_stdGaussianMatrix (by simp [i0, i1, Fin.ext_iff]),
    integral_gramEntrySq_off_stdGaussianMatrix (by simp [i0, i2, Fin.ext_iff])]; ring

/-- Disjoint-diagonal covariance vanishes: $U_5(p, q) = 0$ for $2 \le q$
(`exact_variance.tex`, lines 119–122). -/
theorem covU5_stdGaussianMatrix {p q : ℕ} (hq : 2 ≤ q) :
    covU5 (stdGaussianMatrix p q) = 0 := by
  rw [covU5_def, dite_eq_left_of_eq_true (eq_true hq)]
  simp_rw [gramEntrySq_diag_col_apply]
  exact covariance_comp_fst_snd_eq_zero (measurePreserving_two_cols_stdGaussianMatrix (p := p)
    (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, hq⟩))
    (memLp_normSq_sq_pi p) (memLp_normSq_sq_pi p)

/-- Disjoint diagonal/off-diagonal covariance vanishes: $U_6(p, q) = 0$ for $3 \le q$
(`exact_variance.tex`, lines 124–127). -/
theorem covU6_stdGaussianMatrix {p q : ℕ} (hq : 3 ≤ q) :
    covU6 (stdGaussianMatrix p q) = 0 := by
  rw [covU6_def, dite_eq_left_of_eq_true (eq_true hq)]
  simp_rw [gramEntrySq_diag_col_apply, gramEntrySq_col_apply]
  exact covariance_comp_fst_snd_eq_zero (measurePreserving_three_cols_stdGaussianMatrix (p := p) hq)
    (memLp_normSq_sq_pi p) (memLp_dotProduct_sq_pi p)

/-- Disjoint off-diagonal covariance vanishes: $U_7(p, q) = 0$ for $4 \le q$
(`exact_variance.tex`, lines 129–132). -/
theorem covU7_stdGaussianMatrix {p q : ℕ} (hq : 4 ≤ q) :
    covU7 (stdGaussianMatrix p q) = 0 := by
  rw [covU7_def, dite_eq_left_of_eq_true (eq_true hq)]
  let μπ : Measure (Fin p → ℝ) := Measure.pi fun _ : Fin p ↦ gaussianReal 0 1
  let e4 : Fin 4 ↪ Fin q :=
    embFin4 (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin q) ≠ ⟨2, by omega⟩)
      (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, by omega⟩)
      (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin q) ≠ ⟨3, hq⟩)
      (by simp [Fin.ext_iff] : (⟨2, by omega⟩ : Fin q) ≠ ⟨1, by omega⟩)
      (by simp [Fin.ext_iff] : (⟨2, by omega⟩ : Fin q) ≠ ⟨3, hq⟩)
      (by simp [Fin.ext_iff] : (⟨1, by omega⟩ : Fin q) ≠ ⟨3, hq⟩)
  have hmp : MeasurePreserving
      (fun G : Matrix (Fin p) (Fin q) ℝ ↦
        ((fun r : Fin p ↦ G r ⟨0, by omega⟩, fun r : Fin p ↦ G r ⟨1, by omega⟩),
          (fun r : Fin p ↦ G r ⟨2, by omega⟩, fun r : Fin p ↦ G r ⟨3, hq⟩)))
      (stdGaussianMatrix p q) ((μπ.prod μπ).prod (μπ.prod μπ)) := by
    refine ((TauCeti.measurePreserving_finFourArrowPairPair μπ).comp
      ((TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin q ↦ μπ) e4).comp
        (measurePreserving_cols_stdGaussianMatrix p q))).congr (by fun_prop)
      (ae_of_all _ fun G ↦ ?_)
    change TauCeti.finFourArrowPairPair (fun i : Fin 4 ↦ (fun j r ↦ G r j) (e4 i)) = _
    rw [TauCeti.finFourArrowPairPair_apply]; rfl
  simp_rw [gramEntrySq_col_apply]
  exact covariance_comp_fst_snd_eq_zero hmp (memLp_dotProduct_sq_pi p) (memLp_dotProduct_sq_pi p)

end GaussianCovU

/-! ### 4. Exact Variance Polynomials and Upper Bounds -/

section ExactVariancePolynomials

private lemma inv_sqrt_pow_eight (d : ℕ) : ((Real.sqrt (d : ℝ))⁻¹) ^ 8 = ((d : ℝ) ^ 4)⁻¹ := by
  rw [inv_pow, show (Real.sqrt (d : ℝ)) ^ 8 = ((Real.sqrt (d : ℝ)) ^ 2) ^ 4 by ring,
    Real.sq_sqrt (Nat.cast_nonneg d)]

/-- **Exact variance of $\mathrm{tr}((G^\top G)^2)$ for a standard Gaussian $p \times q$ matrix**
(`exact_variance.tex`, line 140):
$\mathrm{Var}(\mathrm{tr}((G^\top G)^2)) = 4pq(5 + 5p + 5q + 2p^2 + 5pq + 2q^2)$ for all $p, q$. -/
theorem variance_schattenFourPow_stdGaussianMatrix (p q : ℕ) :
    Var[schattenFourPow (p := p) (q := q); stdGaussianMatrix p q] =
      4 * (p : ℝ) * (q : ℝ) *
        (5 + 5 * (p : ℝ) + 5 * (q : ℝ) + 2 * (p : ℝ) ^ 2 + 5 * (p : ℝ) * (q : ℝ) +
          2 * (q : ℝ) ^ 2) := by
  rw [variance_schattenFourPow_eq_covU (memLp_schattenFourPow_stdGaussianMatrix p q)
    (fun e ↦ (measurePreserving_submatrix_col_perm_stdGaussianMatrix p q e).map_eq)]
  rcases q with _ | _ | _ | _ | q
  · simp
  · simp [covU1_stdGaussianMatrix (by omega : 1 ≤ 1)]; ring
  · simp [covU1_stdGaussianMatrix (by omega : 1 ≤ 2), covU2_stdGaussianMatrix (by omega : 2 ≤ 2),
      covU3_stdGaussianMatrix (by omega : 2 ≤ 2), covU5_stdGaussianMatrix (by omega : 2 ≤ 2)]; ring
  · simp [covU1_stdGaussianMatrix (by omega : 1 ≤ 3), covU2_stdGaussianMatrix (by omega : 2 ≤ 3),
      covU3_stdGaussianMatrix (by omega : 2 ≤ 3), covU4_stdGaussianMatrix (by omega : 3 ≤ 3),
      covU5_stdGaussianMatrix (by omega : 2 ≤ 3), covU6_stdGaussianMatrix (by omega : 3 ≤ 3)]; ring
  · rw [covU1_stdGaussianMatrix (by omega), covU2_stdGaussianMatrix (by omega),
      covU3_stdGaussianMatrix (by omega), covU4_stdGaussianMatrix (by omega),
      covU5_stdGaussianMatrix (by omega), covU6_stdGaussianMatrix (by omega),
      covU7_stdGaussianMatrix (by omega)]; ring

/-- Variance of `schattenFourPow` under `scaledStdGaussianMatrix p q s`. -/
theorem variance_schattenFourPow_scaledStdGaussianMatrix (p q : ℕ) (s : ℝ) :
    Var[schattenFourPow (p := p) (q := q); scaledStdGaussianMatrix p q s] =
      s ^ 8 * (4 * (p : ℝ) * (q : ℝ) *
        (5 + 5 * (p : ℝ) + 5 * (q : ℝ) + 2 * (p : ℝ) ^ 2 + 5 * (p : ℝ) * (q : ℝ) +
          2 * (q : ℝ) ^ 2)) := by
  rw [scaledStdGaussianMatrix_def, scaledGaussianMatrix_def,
    variance_map continuous_schattenFourPow.measurable.aemeasurable
      (continuous_const_smul s).measurable.aemeasurable,
    show (schattenFourPow (p := p) (q := q)) ∘ (fun G ↦ s • G) =
      fun G ↦ s ^ 4 * schattenFourPow G by funext G; exact schattenFourPow_smul s G,
    variance_const_mul, variance_schattenFourPow_stdGaussianMatrix]; ring

/-- **Exact variance of $\mathrm{tr}((A_1^\top A_1)^2)$ for $A_1 \sim \frac{1}{\sqrt{d_1}} G$**:
$\mathrm{Var}(\mathrm{tr}((A_1^\top A_1)^2)) =
4pq(5 + 5p + 5q + 2p^2 + 5pq + 2q^2) / d_1^4$. -/
theorem variance_schattenFourPow_singleNormalizedGaussianLaw (p q d1 : ℕ) :
    Var[schattenFourPow (p := p) (q := q); singleNormalizedGaussianLaw p q d1] =
      4 * (p : ℝ) * (q : ℝ) *
        (5 + 5 * (p : ℝ) + 5 * (q : ℝ) + 2 * (p : ℝ) ^ 2 + 5 * (p : ℝ) * (q : ℝ) +
          2 * (q : ℝ) ^ 2) / (d1 : ℝ) ^ 4 := by
  rw [singleNormalizedGaussianLaw_def, variance_schattenFourPow_scaledStdGaussianMatrix,
    inv_sqrt_pow_eight]; ring

/-- Upper bound on the single-Gaussian Schatten-4 variance: for $1 \le p, q, d_1$,
$\mathrm{Var}(\mathrm{tr}((A_1^\top A_1)^2)) \le 96 (p^3 q + p q^3) / d_1^4$. -/
theorem variance_schattenFourPow_singleNormalizedGaussianLaw_le {p q d1 : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : 1 ≤ d1) :
    Var[schattenFourPow (p := p) (q := q); singleNormalizedGaussianLaw p q d1] ≤
      96 * ((p : ℝ) ^ 3 * (q : ℝ) + (p : ℝ) * (q : ℝ) ^ 3) / (d1 : ℝ) ^ 4 := by
  rw [variance_schattenFourPow_singleNormalizedGaussianLaw]
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  refine div_le_div_of_nonneg_right ?_ (pow_pos (by exact_mod_cast hd : (0 : ℝ) < d1) 4).le
  have hpoly : 5 + 5 * (p : ℝ) + 5 * (q : ℝ) + 2 * (p : ℝ) ^ 2 + 5 * (p : ℝ) * (q : ℝ) +
      2 * (q : ℝ) ^ 2 ≤ 24 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
    nlinarith [sq_nonneg ((p : ℝ) - (q : ℝ))]
  have := mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ 4 * (p : ℝ) * (q : ℝ)); linarith

/-- Exact variance of `gramTraceSq`: for any $p, q \in \mathbb{N}$,
$\mathrm{Var}((\mathrm{tr}(G^\top G))^2) = 8(pq)(pq+2)(pq+3)$ under `stdGaussianMatrix p q`. -/
theorem variance_gramTraceSq_stdGaussianMatrix (p q : ℕ) :
    Var[gramTraceSq (p := p) (q := q); stdGaussianMatrix p q] =
      8 * ((p : ℝ) * (q : ℝ)) * ((p : ℝ) * (q : ℝ) + 2) * ((p : ℝ) * (q : ℝ) + 3) := by
  let e : Fin (p * q) ≃ Fin p × Fin q := finProdFinEquiv.symm
  have hmp : MeasurePreserving
      (fun G : Matrix (Fin p) (Fin q) ℝ ↦ fun k : Fin (p * q) ↦ G (e k).1 (e k).2)
      (stdGaussianMatrix p q) (Measure.pi fun _ : Fin (p * q) ↦ gaussianReal 0 1) :=
    ((measurePreserving_piCongrLeft (fun _ : Fin p × Fin q ↦ gaussianReal 0 1) e).symm
      (MeasurableEquiv.piCongrLeft (fun _ : Fin p × Fin q ↦ ℝ) e)).comp
        (measurePreserving_entry_stdGaussianMatrix p q)
  have hfn : (gramTraceSq (p := p) (q := q)) =
      (fun x : Fin (p * q) → ℝ ↦ (∑ k : Fin (p * q), x k ^ 2) ^ 2) ∘
        (fun G ↦ fun k : Fin (p * q) ↦ G (e k).1 (e k).2) := by
    funext G; rw [gramTraceSq_def, Matrix.trace]
    simp only [Function.comp_apply, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    congr 1
    rw [show (∑ j : Fin q, ∑ i : Fin p, G i j * G i j) = ∑ ij : Fin p × Fin q, G ij.1 ij.2 ^ 2 by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ (sq _).symm,
      ← e.sum_comp (fun ij : Fin p × Fin q ↦ G ij.1 ij.2 ^ 2)]
  rw [hfn, ← variance_map (by fun_prop : Continuous _).measurable.aemeasurable
    hmp.measurable.aemeasurable, hmp.map_eq, variance_eq_sub (memLp_normSq_sq_pi (p * q))]
  simp only [Pi.pow_apply]
  rw [show (fun x : Fin (p * q) → ℝ ↦ ((∑ k : Fin (p * q), x k ^ 2) ^ 2) ^ 2) =
      fun x ↦ (∑ k : Fin (p * q), x k ^ 2) ^ 4 by funext x; ring,
    integral_sum_sq_pow_four_pi_gaussianReal, integral_sum_sq_pow_two_pi_gaussianReal,
    Nat.cast_mul]; ring

/-- Exact variance of `gramTraceSq` under `scaledStdGaussianMatrix p q s`. -/
theorem variance_gramTraceSq_scaledStdGaussianMatrix (p q : ℕ) (s : ℝ) :
    Var[gramTraceSq (p := p) (q := q); scaledStdGaussianMatrix p q s] =
      s ^ 8 * (8 * ((p : ℝ) * (q : ℝ)) * ((p : ℝ) * (q : ℝ) + 2) *
        ((p : ℝ) * (q : ℝ) + 3)) := by
  rw [scaledStdGaussianMatrix_def, scaledGaussianMatrix_def,
    variance_map continuous_gramTraceSq.measurable.aemeasurable
      (continuous_const_smul s).measurable.aemeasurable,
    show (gramTraceSq (p := p) (q := q)) ∘ (fun G ↦ s • G) =
      fun G ↦ s ^ 4 * gramTraceSq G by funext G; exact gramTraceSq_smul s G,
    variance_const_mul, variance_gramTraceSq_stdGaussianMatrix]; ring

/-- Upper bound on the variance of `gramTraceSq` under
`scaledStdGaussianMatrix p q ((Real.sqrt d1)⁻¹)`: for $1 \le p, q, d_1$,
$\mathrm{Var}((\mathrm{tr}(A_1^\top A_1))^2) \le 96 p^3 q^3 / d_1^4$. -/
theorem variance_gramTraceSq_scaledStdGaussianMatrix_le {p q d1 : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : 1 ≤ d1) :
    Var[gramTraceSq (p := p) (q := q);
      scaledStdGaussianMatrix p q ((Real.sqrt (d1 : ℝ))⁻¹)] ≤
      96 * (p : ℝ) ^ 3 * (q : ℝ) ^ 3 / (d1 : ℝ) ^ 4 := by
  rw [variance_gramTraceSq_scaledStdGaussianMatrix, inv_sqrt_pow_eight, inv_mul_eq_div]
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpq : (1 : ℝ) ≤ (p : ℝ) * (q : ℝ) := by nlinarith
  refine div_le_div_of_nonneg_right ?_ (pow_pos (by exact_mod_cast hd : (0 : ℝ) < d1) 4).le
  have hquad : ((p : ℝ) * (q : ℝ) + 2) * ((p : ℝ) * (q : ℝ) + 3) ≤
      12 * ((p : ℝ) * (q : ℝ)) ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ 8 * ((p : ℝ) * (q : ℝ))); linarith

/-- Upper bound on the variance of `gramTraceSq` under `singleNormalizedGaussianLaw p q d1`:
for $1 \le p, q, d_1$,
$\mathrm{Var}((\mathrm{tr}(A_1^\top A_1))^2) \le 96 p^3 q^3 / d_1^4$. -/
theorem variance_gramTraceSq_singleNormalizedGaussianLaw_le {p q d1 : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : 1 ≤ d1) :
    Var[gramTraceSq (p := p) (q := q); singleNormalizedGaussianLaw p q d1] ≤
      96 * (p : ℝ) ^ 3 * (q : ℝ) ^ 3 / (d1 : ℝ) ^ 4 := by
  rw [singleNormalizedGaussianLaw_def]
  exact variance_gramTraceSq_scaledStdGaussianMatrix_le hp hq hd

end ExactVariancePolynomials

/-! ### 5. Erratum Witness and Repaired $r = 2$ Ratio Bounds -/

section RatioAndErratum

/-- **Erratum witness (`exact_variance.tex`, line 145)**: at $p = 1, q = 1, d = 1$,
$\mathrm{Var}(h(A_1)) = 96$, so $\sqrt{\mathrm{Var}(h(A_1))} / (p^2 q^2 / d^3) = \sqrt{96} > 6$. -/
theorem erratum_exact_variance_factor_six_counterexample :
    Var[schattenFourPow (p := 1) (q := 1); singleNormalizedGaussianLaw 1 1 1] = 96 ∧
      6 * (1 : ℝ) / ((max (1 : ℝ) 1) ^ (1 / 2 : ℝ) * (min (1 : ℝ) 1) ^ (3 / 2 : ℝ)) <
        Real.sqrt Var[schattenFourPow (p := 1) (q := 1); singleNormalizedGaussianLaw 1 1 1] /
          (((1 : ℝ) ^ 2 * (1 : ℝ) ^ 2) / (1 : ℝ) ^ 3) := by
  have hvar : Var[schattenFourPow (p := 1) (q := 1); singleNormalizedGaussianLaw 1 1 1] = 96 := by
    rw [variance_schattenFourPow_singleNormalizedGaussianLaw]; norm_num
  refine ⟨hvar, ?_⟩; rw [hvar]
  simp only [max_self, min_self, Real.one_rpow, mul_one, one_pow, div_one]
  have h6 : (6 : ℝ) < Real.sqrt 96 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- On the diagonal $p = q = n \ge 1$ with any $d \ge 1$, the ratio strictly exceeds the
unmodified constant-$6$ bound from `exact_variance.tex` line 145. -/
theorem erratum_exact_variance_factor_six_diagonal {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    6 * (d : ℝ) / ((max (n : ℝ) n) ^ (1 / 2 : ℝ) * (min (n : ℝ) n) ^ (3 / 2 : ℝ)) <
      Real.sqrt Var[schattenFourPow (p := n) (q := n); singleNormalizedGaussianLaw n n d] /
        (((n : ℝ) ^ 2 * (n : ℝ) ^ 2) / (d : ℝ) ^ 3) := by
  rw [variance_schattenFourPow_singleNormalizedGaussianLaw]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [show (max (n : ℝ) n) ^ (1 / 2 : ℝ) * (min (n : ℝ) n) ^ (3 / 2 : ℝ) = (n : ℝ) ^ 2 by
    simp only [max_self, min_self]; rw [← Real.rpow_add hn_pos]; norm_num]
  have hpoly : 4 * (n : ℝ) * (n : ℝ) *
      (5 + 5 * (n : ℝ) + 5 * (n : ℝ) + 2 * (n : ℝ) ^ 2 + 5 * (n : ℝ) * (n : ℝ) +
        2 * (n : ℝ) ^ 2) > (6 * (n : ℝ) ^ 2) ^ 2 := by nlinarith
  have hlt : (6 * (n : ℝ) ^ 2 / (d : ℝ) ^ 2) <
      Real.sqrt (4 * (n : ℝ) * (n : ℝ) *
        (5 + 5 * (n : ℝ) + 5 * (n : ℝ) + 2 * (n : ℝ) ^ 2 + 5 * (n : ℝ) * (n : ℝ) +
          2 * (n : ℝ) ^ 2) / (d : ℝ) ^ 4) := by
    rw [Real.lt_sqrt (by positivity), div_pow, ← pow_mul]
    exact div_lt_div_of_pos_right hpoly (pow_pos hd_pos 4)
  rw [show (6 * (d : ℝ) / (n : ℝ) ^ 2) =
    (6 * (n : ℝ) ^ 2 / (d : ℝ) ^ 2) / (((n : ℝ) ^ 2 * (n : ℝ) ^ 2) / (d : ℝ) ^ 3) by field_simp]
  exact div_lt_div_of_pos_right hlt (by positivity)

private lemma variance_schattenFourPow_scaled_ratio_of_poly_bound {p q d : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : 1 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hpoly : 4 * (5 + 5 * (p : ℝ) + 5 * (q : ℝ) + 2 * (p : ℝ) ^ 2 + 5 * (p : ℝ) * (q : ℝ) +
      2 * (q : ℝ) ^ 2) ≤ C ^ 2 * (max (p : ℝ) (q : ℝ)) ^ 2) :
    Real.sqrt Var[schattenFourPow (p := p) (q := q); singleNormalizedGaussianLaw p q d] /
        (((p : ℝ) ^ 2 * (q : ℝ) ^ 2) / (d : ℝ) ^ 3) ≤
      C * (d : ℝ) /
        ((max (p : ℝ) (q : ℝ)) ^ (1 / 2 : ℝ) * (min (p : ℝ) (q : ℝ)) ^ (3 / 2 : ℝ)) := by
  rw [variance_schattenFourPow_singleNormalizedGaussianLaw]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  set M : ℝ := max (p : ℝ) (q : ℝ); set m : ℝ := min (p : ℝ) (q : ℝ)
  have hM_pos : 0 < M := lt_max_of_lt_left hp_pos
  have hm_pos : 0 < m := lt_min hp_pos hq_pos
  have hden_pos : 0 < M ^ (1 / 2 : ℝ) * m ^ (3 / 2 : ℝ) := by positivity
  have hrpow_sq : (M ^ (1 / 2 : ℝ) * m ^ (3 / 2 : ℝ)) ^ 2 = M * m ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast (M ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_natCast (m ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hM_pos.le,
      ← Real.rpow_mul hm_pos.le]; norm_num
  have hpq_eq : ((p : ℝ) ^ 2 * (q : ℝ) ^ 2) ^ 2 = M ^ 3 * m ^ 3 * ((p : ℝ) * (q : ℝ)) := by
    have h3 := congrArg (· ^ 3) (min_mul_max (p : ℝ) (q : ℝ))
    calc ((p : ℝ) ^ 2 * (q : ℝ) ^ 2) ^ 2 = ((p : ℝ) * (q : ℝ)) ^ 3 * ((p : ℝ) * (q : ℝ)) := by ring
      _ = (m * M) ^ 3 * ((p : ℝ) * (q : ℝ)) := by rw [h3]
      _ = M ^ 3 * m ^ 3 * ((p : ℝ) * (q : ℝ)) := by ring
  have hvar_le : 4 * (p : ℝ) * (q : ℝ) *
      (5 + 5 * (p : ℝ) + 5 * (q : ℝ) + 2 * (p : ℝ) ^ 2 + 5 * (p : ℝ) * (q : ℝ) +
        2 * (q : ℝ) ^ 2) / (d : ℝ) ^ 4 ≤
      (C * ((p : ℝ) ^ 2 * (q : ℝ) ^ 2 / (d : ℝ) ^ 2) /
        (M ^ (1 / 2 : ℝ) * m ^ (3 / 2 : ℝ))) ^ 2 := by
    rw [show (C * ((p : ℝ) ^ 2 * (q : ℝ) ^ 2 / (d : ℝ) ^ 2) /
        (M ^ (1 / 2 : ℝ) * m ^ (3 / 2 : ℝ))) ^ 2 =
        C ^ 2 * M ^ 2 * (p : ℝ) * (q : ℝ) / (d : ℝ) ^ 4 by
      rw [div_pow, hrpow_sq, mul_pow, div_pow, hpq_eq]; field_simp]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hd_pos.le 4)
    have := mul_le_mul_of_nonneg_left hpoly (mul_pos hp_pos hq_pos).le; linarith
  have hsqrt := Real.sqrt_le_sqrt hvar_le
  rw [Real.sqrt_sq (by positivity)] at hsqrt
  exact (div_le_div_of_nonneg_right hsqrt
    (by positivity : (0 : ℝ) < (p : ℝ) ^ 2 * (q : ℝ) ^ 2 / (d : ℝ) ^ 3).le).trans_eq (by
    field_simp)

/-- **Repaired $r = 2$ variance-to-mean ratio bound with unconditional constant $10$**:
for all $1 \le p, q, d$,
$\frac{\sqrt{\mathrm{Var}(\mathrm{tr}((A_1^\top A_1)^2))}}{p^2 q^2 / d^3} \le
\frac{10 d}{\max(p, q)^{1/2} \min(p, q)^{3/2}}$. -/
theorem variance_schattenFourPow_scaled_ratio_le_ten {p q d : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    Real.sqrt Var[schattenFourPow (p := p) (q := q); singleNormalizedGaussianLaw p q d] /
        (((p : ℝ) ^ 2 * (q : ℝ) ^ 2) / (d : ℝ) ^ 3) ≤
      10 * (d : ℝ) /
        ((max (p : ℝ) (q : ℝ)) ^ (1 / 2 : ℝ) * (min (p : ℝ) (q : ℝ)) ^ (3 / 2 : ℝ)) := by
  refine variance_schattenFourPow_scaled_ratio_of_poly_bound hp hq hd (by norm_num) ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpM : (p : ℝ) ≤ max (p : ℝ) (q : ℝ) := le_max_left _ _
  have hqM : (q : ℝ) ≤ max (p : ℝ) (q : ℝ) := le_max_right _ _
  have hM1 : (1 : ℝ) ≤ max (p : ℝ) (q : ℝ) := hp1.trans hpM
  nlinarith [sq_nonneg (max (p : ℝ) (q : ℝ) - p), sq_nonneg (max (p : ℝ) (q : ℝ) - q),
    sq_nonneg (max (p : ℝ) (q : ℝ) - 1)]

/-- **Asymptotic repaired $r = 2$ ratio bound (`exact_variance.tex`, line 145)**:
for every $\varepsilon > 0$, there exists $N \in \mathbb{N}$ such that for all $1 \le p, q, d$
with $\max(p, q) \ge N$,
$\frac{\sqrt{\mathrm{Var}(\mathrm{tr}((A_1^\top A_1)^2))}}{p^2 q^2 / d^3} \le
\frac{(6 + \varepsilon) d}{\max(p, q)^{1/2} \min(p, q)^{3/2}}$. -/
theorem variance_schattenFourPow_scaled_ratio_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {p q d : ℕ}, 1 ≤ p → 1 ≤ q → 1 ≤ d → N ≤ max p q →
      Real.sqrt Var[schattenFourPow (p := p) (q := q); singleNormalizedGaussianLaw p q d] /
          (((p : ℝ) ^ 2 * (q : ℝ) ^ 2) / (d : ℝ) ^ 3) ≤
        (6 + ε) * (d : ℝ) /
          ((max (p : ℝ) (q : ℝ)) ^ (1 / 2 : ℝ) * (min (p : ℝ) (q : ℝ)) ^ (3 / 2 : ℝ)) := by
  refine ⟨Nat.ceil (5 / ε) + 1, fun {p q d} hp hq hd hN ↦ ?_⟩
  refine variance_schattenFourPow_scaled_ratio_of_poly_bound hp hq hd (by positivity) ?_
  have hpM : (p : ℝ) ≤ max (p : ℝ) (q : ℝ) := le_max_left _ _
  have hqM : (q : ℝ) ≤ max (p : ℝ) (q : ℝ) := le_max_right _ _
  have hMN : (Nat.ceil (5 / ε) + 1 : ℝ) ≤ max (p : ℝ) (q : ℝ) := by exact_mod_cast hN
  have hM_ge : 5 / ε ≤ max (p : ℝ) (q : ℝ) := (Nat.le_ceil (5 / ε)).trans (by linarith)
  have hM1 : (1 : ℝ) ≤ max (p : ℝ) (q : ℝ) := by
    linarith [Nat.zero_le (Nat.ceil (5 / ε))]
  have h5 : 5 ≤ ε * max (p : ℝ) (q : ℝ) := (div_le_iff₀' hε).mp hM_ge
  have hlead : 4 * (5 + 5 * (p : ℝ) + 5 * (q : ℝ) + 2 * (p : ℝ) ^ 2 +
      5 * (p : ℝ) * (q : ℝ) + 2 * (q : ℝ) ^ 2) ≤
      36 * (max (p : ℝ) (q : ℝ)) ^ 2 + 40 * max (p : ℝ) (q : ℝ) + 20 := by
    nlinarith [sq_nonneg (max (p : ℝ) (q : ℝ) - p), sq_nonneg (max (p : ℝ) (q : ℝ) - q),
      mul_nonneg (sub_nonneg.mpr hpM) (sub_nonneg.mpr hqM)]
  have htail : 40 * max (p : ℝ) (q : ℝ) + 20 ≤
      (12 * ε + ε ^ 2) * (max (p : ℝ) (q : ℝ)) ^ 2 := by
    have h1 : 40 * max (p : ℝ) (q : ℝ) + 20 ≤ 60 * max (p : ℝ) (q : ℝ) := by linarith
    have h2 : 60 * max (p : ℝ) (q : ℝ) ≤
        12 * (ε * max (p : ℝ) (q : ℝ)) * max (p : ℝ) (q : ℝ) := by nlinarith
    have h3 : 0 ≤ ε ^ 2 * (max (p : ℝ) (q : ℝ)) ^ 2 := by positivity
    linarith
  linarith

end RatioAndErratum

end Papers.arxiv_2108_09887

end
