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

public import Papers.arxiv_2111_01594.MeanField
public import Papers.arxiv_2111_01594.RefinementODE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Refined Mean-Field Approximation Accuracy ($O(1/n^2)$ Bound)

Formalization of Lemma E.4 and Theorem 4.2
(`\label{th:RMF}`, Section 6.4 `\label{sec:proof_rmf}`) of Allmeier
and Gast (`arXiv:2111.01594v1`), proved under standard Lean axioms.

## Main declarations

* `refinementRemConst`, `refinementBoundConst`, `rmfErrorConst`: population-size-independent
  error constants for the refinement kernel expectation comparison and refined mean-field
  approximation.
* `HeterogeneousPopulation.abs_coordPartial2_refinementKernel_comp_meanFieldFlow_le`,
  `HeterogeneousPopulation.sum_covTensor_deriv2_refinementKernel_comp_le`,
  `HeterogeneousPopulation.abs_sum_configRate_taylorRemainder1_refinementKernel_flow_le`:
  second-order spatial chain-rule and Taylor remainder bounds for
  $y \mapsto g_{(k, s)}(\phi(y, v), u)$ on `simplexHull n S`.
* `HeterogeneousPopulation.abs_ctmcExpect_refinementKernel_sub_le`,
  `HeterogeneousPopulation.abs_integral_refinementKernel_sub_le`,
  `HeterogeneousPopulation.refinement_bound`: pointwise and time-integrated $O(1/n^2)$ bounds
  comparing the expected quadratic refinement kernel to `M.refinementV`.
* `HeterogeneousPopulation.abs_expectedState_sub_refined_le`,
  `HeterogeneousPopulation.abs_objectStateProb_sub_refined_le`,
  `HeterogeneousPopulation.refined_mean_field_accuracy`,
  `HeterogeneousPopulation.refined_mean_field_state_fraction_accuracy`: $O(1/n^2)$ accuracy of
  the refined mean-field approximation $\phi + v$.
-/

public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_01594

/-! ### 1. Population-Size-Independent Refined Mean-Field Scaling Constants -/

/-- Population-size-independent constant bounding the second-order Taylor generator remainder
of $y \mapsto g_{(k, s)}(\boldsymbol{\phi}(y, v), u)$ on `simplexHull n S` by
`refinementRemConst (Fintype.card S) dMax rBar (max u v) / n ^ 2`. -/
def refinementRemConst (cardS dMax : ℕ) (rBar t : ℝ) : ℝ :=
  (cardS : ℝ) ^ 2 * covConstNat cardS dMax rBar 0 *
    (12 * refinementKernelDerivConst1 cardS dMax rBar t * phiDerivConst2 cardS dMax rBar t +
      24 * refinementKernelDerivConst2 cardS dMax rBar t *
        phiDerivConst1 cardS dMax rBar t ^ 2)

/-- Definitional expansion of `refinementRemConst`. -/
theorem refinementRemConst_def (cardS dMax : ℕ) (rBar t : ℝ) :
    refinementRemConst cardS dMax rBar t =
      (cardS : ℝ) ^ 2 * covConstNat cardS dMax rBar 0 *
        (12 * refinementKernelDerivConst1 cardS dMax rBar t * phiDerivConst2 cardS dMax rBar t +
          24 * refinementKernelDerivConst2 cardS dMax rBar t *
            phiDerivConst1 cardS dMax rBar t ^ 2) := by rfl

/-- Nonnegativity of `refinementRemConst` for `0 ≤ rBar`. -/
theorem refinementRemConst_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) (t : ℝ) :
    0 ≤ refinementRemConst cardS dMax rBar t := by
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 0
  have := refinementKernelDerivConst1_nonneg cardS dMax hrBar t
  have := refinementKernelDerivConst2_nonneg cardS dMax hrBar t
  have := phiDerivConst1_nonneg cardS dMax hrBar t
  have := phiDerivConst2_nonneg cardS dMax hrBar t
  rw [refinementRemConst_def]
  positivity

/-- Monotonicity of `refinementRemConst` in `t` for `0 ≤ rBar`. -/
theorem refinementRemConst_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) :
    refinementRemConst cardS dMax rBar t₁ ≤ refinementRemConst cardS dMax rBar t₂ := by
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 0
  have := refinementKernelDerivConst1_nonneg cardS dMax hrBar t₁
  have := refinementKernelDerivConst1_nonneg cardS dMax hrBar t₂
  have := refinementKernelDerivConst1_mono cardS dMax hrBar ht
  have := refinementKernelDerivConst2_nonneg cardS dMax hrBar t₁
  have := refinementKernelDerivConst2_nonneg cardS dMax hrBar t₂
  have := refinementKernelDerivConst2_mono cardS dMax hrBar ht
  have := phiDerivConst1_nonneg cardS dMax hrBar t₁
  have := phiDerivConst1_mono cardS dMax hrBar ht
  have := phiDerivConst2_nonneg cardS dMax hrBar t₁
  have := phiDerivConst2_mono cardS dMax hrBar ht
  rw [refinementRemConst_def, refinementRemConst_def]
  gcongr

/-- Population-size-independent constant bounding the time-integrated difference between the
expected refinement kernel and `refinementV` over `[0, t]` by
`refinementBoundConst (Fintype.card S) dMax rBar t / n ^ 2`. -/
def refinementBoundConst (cardS dMax : ℕ) (rBar t : ℝ) : ℝ :=
  ((max t 0) ^ 2 / 4) * refinementRemConst cardS dMax rBar t

/-- Definitional expansion of `refinementBoundConst`. -/
theorem refinementBoundConst_def (cardS dMax : ℕ) (rBar t : ℝ) :
    refinementBoundConst cardS dMax rBar t =
      ((max t 0) ^ 2 / 4) * refinementRemConst cardS dMax rBar t := by rfl

/-- Nonnegativity of `refinementBoundConst` for `0 ≤ rBar`. -/
theorem refinementBoundConst_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) (t : ℝ) :
    0 ≤ refinementBoundConst cardS dMax rBar t := by
  have := refinementRemConst_nonneg cardS dMax hrBar t
  rw [refinementBoundConst_def]
  positivity

/-- Monotonicity of `refinementBoundConst` in `t` for `0 ≤ rBar`. -/
theorem refinementBoundConst_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) :
    refinementBoundConst cardS dMax rBar t₁ ≤ refinementBoundConst cardS dMax rBar t₂ := by
  have := refinementRemConst_nonneg cardS dMax hrBar t₁
  have := refinementRemConst_mono cardS dMax hrBar ht
  have := max_le_max_right (0 : ℝ) ht
  rw [refinementBoundConst_def, refinementBoundConst_def]
  gcongr

/-- Population-size-independent constant bounding the $O(1/n^2)$ refined mean-field
approximation error at time `t` by `rmfErrorConst (Fintype.card S) dMax rBar t / n ^ 2`. -/
def rmfErrorConst (cardS dMax : ℕ) (rBar t : ℝ) : ℝ :=
  refinementBoundConst cardS dMax rBar t + max t 0 * taylorRemConst2 cardS dMax rBar t

/-- Definitional expansion of `rmfErrorConst`. -/
theorem rmfErrorConst_def (cardS dMax : ℕ) (rBar t : ℝ) :
    rmfErrorConst cardS dMax rBar t =
      refinementBoundConst cardS dMax rBar t +
        max t 0 * taylorRemConst2 cardS dMax rBar t := by rfl

/-- Nonnegativity of `rmfErrorConst` for `0 ≤ rBar`. -/
theorem rmfErrorConst_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) (t : ℝ) :
    0 ≤ rmfErrorConst cardS dMax rBar t :=
  add_nonneg (refinementBoundConst_nonneg cardS dMax hrBar t)
    (mul_nonneg (le_max_right t 0) (taylorRemConst2_nonneg cardS dMax hrBar t))

/-- Monotonicity of `rmfErrorConst` in `t` for `0 ≤ rBar`. -/
theorem rmfErrorConst_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) : rmfErrorConst cardS dMax rBar t₁ ≤ rmfErrorConst cardS dMax rBar t₂ := by
  have := taylorRemConst2_nonneg cardS dMax hrBar t₁
  have := taylorRemConst2_mono cardS dMax hrBar ht
  have := max_le_max_right (0 : ℝ) ht
  rw [rmfErrorConst_def, rmfErrorConst_def]
  exact add_le_add (refinementBoundConst_mono cardS dMax hrBar ht) (by gcongr)

/-! ### 2. Second-Order Chain Rule and Generator Remainder Bounds -/

private theorem sum_interactionWeight_mul_pair_le {n : ℕ} (k : Fin n) :
    ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      interactionWeight k₁ k₂ * (interactionWeight k k₁ + interactionWeight k k₂) ≤ 8 := by
  have hleft : ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      interactionWeight k₁ k₂ * interactionWeight k k₁ ≤ 4 := by
    calc ∑ k₁ : Fin n, ∑ k₂ : Fin n, interactionWeight k₁ k₂ * interactionWeight k k₁
        = ∑ k₁ : Fin n, (∑ k₂ : Fin n, interactionWeight k₁ k₂) * interactionWeight k k₁ :=
          Finset.sum_congr rfl fun k₁ _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ k₁ : Fin n, 2 * interactionWeight k k₁ := Finset.sum_le_sum fun k₁ _ ↦
          mul_le_mul_of_nonneg_right (sum_interactionWeight_le_two k₁)
            (interactionWeight_nonneg _ _)
      _ = 2 * ∑ k₁ : Fin n, interactionWeight k k₁ := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 := by linarith [sum_interactionWeight_le_two k]
  have hright : ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      interactionWeight k₁ k₂ * interactionWeight k k₂ ≤ 4 := by
    rw [Finset.sum_comm]
    simpa [interactionWeight_comm] using hleft
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

namespace HeterogeneousPopulation

variable {n : ℕ} {S : Type*} {dMax : ℕ}

private theorem coordPartial_comp_flow [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {g : (Fin n × S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (i : Fin n × S) (x : Fin n × S → ℝ) (t : ℝ) :
    coordPartial i (fun y ↦ g (M.meanFieldFlow y t)) x =
      ∑ u : Fin n × S,
        coordPartial u g (M.meanFieldFlow x t) *
          coordPartial i (fun y ↦ M.meanFieldFlow y t u) x :=
  coordPartial_comp i (hg.differentiable (by simp) _)
    fun u ↦ (M.contDiff_meanFieldFlow_apply t u).differentiable (by simp) x

private theorem coordPartial2_comp_flow [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {h : (Fin n × S → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h)
    (i j : Fin n × S) (z : Fin n × S → ℝ) (v : ℝ) :
    coordPartial i (coordPartial j (fun y ↦ h (M.meanFieldFlow y v))) z =
      (∑ u : Fin n × S,
        coordPartial u h (M.meanFieldFlow z v) *
          coordPartial i (coordPartial j (fun y ↦ M.meanFieldFlow y v u)) z) +
      ∑ u : Fin n × S, ∑ r : Fin n × S,
        coordPartial r (coordPartial u h) (M.meanFieldFlow z v) *
          coordPartial j (fun y ↦ M.meanFieldFlow y v u) z *
          coordPartial i (fun y ↦ M.meanFieldFlow y v r) z := by
  let A (u : Fin n × S) (y : Fin n × S → ℝ) : ℝ := coordPartial u h (M.meanFieldFlow y v)
  let B (u : Fin n × S) (y : Fin n × S → ℝ) : ℝ :=
    coordPartial j (fun w ↦ M.meanFieldFlow w v u) y
  have hA (u : Fin n × S) : ContDiff ℝ ∞ (A u) :=
    (ContDiff.coordPartial hh).comp (M.contDiff_meanFieldFlow v)
  have hB (u : Fin n × S) : ContDiff ℝ ∞ (B u) :=
    ContDiff.coordPartial (M.contDiff_meanFieldFlow_apply v u)
  have hfn : coordPartial j (fun y ↦ h (M.meanFieldFlow y v)) =
      fun y ↦ ∑ u : Fin n × S, A u y * B u y :=
    funext fun y ↦ M.coordPartial_comp_flow hh j y v
  rw [hfn, coordPartial_sum i Finset.univ
    (fun u _ ↦ ((hA u).mul (hB u)).differentiable (by simp) z)]
  have hterm : ∀ u : Fin n × S, coordPartial i (fun y ↦ A u y * B u y) z =
      coordPartial u h (M.meanFieldFlow z v) *
        coordPartial i (coordPartial j (fun y ↦ M.meanFieldFlow y v u)) z +
      ∑ r : Fin n × S, coordPartial r (coordPartial u h) (M.meanFieldFlow z v) *
        coordPartial j (fun y ↦ M.meanFieldFlow y v u) z *
        coordPartial i (fun y ↦ M.meanFieldFlow y v r) z := fun u ↦ by
    rw [coordPartial_mul i ((hA u).differentiable (by simp) z)
      ((hB u).differentiable (by simp) z)]
    dsimp only [A, B]
    rw [M.coordPartial_comp_flow (ContDiff.coordPartial hh) i z v, Finset.sum_mul, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib]

/-- Joint space-time `C^∞` smoothness of `(y, u) ↦ M.refinementKernel y u p`. -/
theorem contDiff_refinementKernel_uncurry [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (p : Fin n × S) :
    ContDiff ℝ ∞ (fun q : (Fin n × S → ℝ) × ℝ ↦ M.refinementKernel q.1 q.2 p) := by
  have heq : (fun q : (Fin n × S → ℝ) × ℝ ↦ M.refinementKernel q.1 q.2 p) =
      fun q ↦ ∑ i : Fin n × S, ∑ j : Fin n × S,
        M.covTensor q.1 i j *
          iteratedCoordPartial [i, j] (fun z ↦ M.meanFieldFlow z q.2 p) q.1 := by
    ext q
    simp [M.refinementKernel_def]
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    ((M.contDiff_covTensor i j).comp contDiff_fst).mul
      (ContDiff.iteratedCoordPartial_fst (is := [i, j]) (Φ := fun y r ↦ M.meanFieldFlow y r p)
        (M.contDiff_meanFieldFlow_apply_uncurry p))

private theorem sum_interactionWeight_pair_prod_le [Fintype S]
    (k i₁ j₁ : Fin n) {K₁ : ℝ} (hK₁ : 0 ≤ K₁) {A B : Fin n × S → ℝ}
    (hBnn : ∀ r, 0 ≤ B r)
    (hA_s : ∀ k', ∑ s', A (k', s') ≤ K₁ * interactionWeight k' j₁)
    (hB_s : ∀ k'', ∑ s'', B (k'', s'') ≤ K₁ * interactionWeight k'' i₁)
    (hA_u : ∑ u, A u ≤ 2 * K₁) (hB_u : ∑ r, B r ≤ 2 * K₁) :
    ∑ u' : Fin n × S, ∑ r' : Fin n × S,
        (interactionWeight k u'.1 + interactionWeight k r'.1) * A u' * B r' ≤
      6 * K₁ ^ 2 * (interactionWeight k i₁ + interactionWeight k j₁) := by
  have hconv : ∀ (a : Fin n) (F : Fin n × S → ℝ),
      (∀ k', ∑ s', F (k', s') ≤ K₁ * interactionWeight k' a) →
      (∑ u' : Fin n × S, interactionWeight k u'.1 * F u') ≤ 3 * K₁ * interactionWeight k a := by
    intro a F hF
    rw [Fintype.sum_prod_type]
    calc (∑ k' : Fin n, ∑ s' : S, interactionWeight k k' * F (k', s'))
        = ∑ k' : Fin n, interactionWeight k k' * ∑ s' : S, F (k', s') :=
          Finset.sum_congr rfl fun k' _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ k' : Fin n, interactionWeight k k' * (K₁ * interactionWeight k' a) :=
          Finset.sum_le_sum fun k' _ ↦
            mul_le_mul_of_nonneg_left (hF k') (interactionWeight_nonneg k k')
      _ = K₁ * ∑ k' : Fin n, interactionWeight k k' * interactionWeight k' a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ K₁ * (3 * interactionWeight k a) :=
          mul_le_mul_of_nonneg_left (sum_interactionWeight_mul_interactionWeight_le k a) hK₁
      _ = 3 * K₁ * interactionWeight k a := by ring
  have hsplit : (∑ u' : Fin n × S, ∑ r' : Fin n × S,
        (interactionWeight k u'.1 + interactionWeight k r'.1) * A u' * B r') =
      (∑ u', interactionWeight k u'.1 * A u') * (∑ r', B r') +
        (∑ u', A u') * (∑ r', interactionWeight k r'.1 * B r') := by
    have h1 : (∑ u', ∑ r', interactionWeight k u'.1 * A u' * B r') =
        (∑ u', interactionWeight k u'.1 * A u') * (∑ r', B r') := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u' _ ↦ (Finset.mul_sum _ _ _).symm
    have h2 : (∑ u', ∑ r', interactionWeight k r'.1 * A u' * B r') =
        (∑ u', A u') * (∑ r', interactionWeight k r'.1 * B r') := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r' _ ↦ by ring
    simp_rw [← h1, ← h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit]
  have hcA := hconv j₁ A hA_s
  have hcB := hconv i₁ B hB_s
  have hB0 : 0 ≤ ∑ r', B r' := Finset.sum_nonneg fun r' _ ↦ hBnn r'
  have hcB0 : 0 ≤ ∑ r', interactionWeight k r'.1 * B r' :=
    Finset.sum_nonneg fun r' _ ↦ mul_nonneg (interactionWeight_nonneg _ _) (hBnn r')
  exact (add_le_add
    (mul_le_mul hcA hB_u hB0 (mul_nonneg (by positivity) (interactionWeight_nonneg _ _)))
    (mul_le_mul hA_u hcB hcB0 (by positivity))).trans_eq (by ring)

/-- Pointwise second-order spatial partial derivative bound on the composite refinement kernel
$y \mapsto g_{(k, s)}(\boldsymbol{\phi}(y, v), u)$ over `simplexHull n S`. -/
theorem abs_coordPartial2_refinementKernel_comp_meanFieldFlow_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    {z : Fin n × S → ℝ} (hz : z ∈ simplexHull n S) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (k : Fin n) (s : S) (i j : Fin n × S) :
    |coordPartial i (coordPartial j
        (fun y ↦ M.refinementKernel (M.meanFieldFlow y v) u (k, s))) z| ≤
      ((3 * refinementKernelDerivConst1 (Fintype.card S) dMax rBar u *
          phiDerivConst2 (Fintype.card S) dMax rBar v +
        6 * refinementKernelDerivConst2 (Fintype.card S) dMax rBar u *
          phiDerivConst1 (Fintype.card S) dMax rBar v ^ 2) / (n : ℝ) ^ 2) *
        (interactionWeight k i.1 + interactionWeight k j.1) := by
  have hrBar := hM.rBar_nonneg
  have hΦz := M.meanFieldFlow_mem_simplexHull hz hv
  let KD1 := refinementKernelDerivConst1 (Fintype.card S) dMax rBar u
  let KD2 := refinementKernelDerivConst2 (Fintype.card S) dMax rBar u
  let K₁ := phiDerivConst1 (Fintype.card S) dMax rBar v
  let K₂ := phiDerivConst2 (Fintype.card S) dMax rBar v
  have hKD1 := refinementKernelDerivConst1_nonneg (Fintype.card S) dMax hrBar u
  have hKD2 := refinementKernelDerivConst2_nonneg (Fintype.card S) dMax hrBar u
  have hK₁ := phiDerivConst1_nonneg (Fintype.card S) dMax hrBar v
  have hK₂ := phiDerivConst2_nonneg (Fintype.card S) dMax hrBar v
  let h : (Fin n × S → ℝ) → ℝ := fun y ↦ M.refinementKernel y u (k, s)
  rw [M.coordPartial2_comp_flow (M.contDiff_refinementKernel u (k, s)) i j z v]
  have hT1 : |∑ u' : Fin n × S,
      coordPartial u' h (M.meanFieldFlow z v) *
        coordPartial i (coordPartial j (fun y ↦ M.meanFieldFlow y v u')) z| ≤
      (3 * KD1 * K₂ / (n : ℝ) ^ 2) * (interactionWeight k i.1 + interactionWeight k j.1) := by
    calc |∑ u' : Fin n × S,
          coordPartial u' h (M.meanFieldFlow z v) *
            coordPartial i (coordPartial j (fun y ↦ M.meanFieldFlow y v u')) z|
        ≤ ∑ u' : Fin n × S,
            |coordPartial u' h (M.meanFieldFlow z v)| *
              |coordPartial i (coordPartial j (fun y ↦ M.meanFieldFlow y v u')) z| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u' _ ↦ ?_)
          rw [abs_mul]
      _ = ∑ k' : Fin n, ∑ s' : S,
            |coordPartial (k', s') h (M.meanFieldFlow z v)| *
              |coordPartial i (coordPartial j (fun y ↦ M.meanFieldFlow y v (k', s'))) z| :=
          Fintype.sum_prod_type _
      _ ≤ ∑ k' : Fin n, ((KD1 / (n : ℝ)) * interactionWeight k k') *
            ∑ s' : S,
              |coordPartial i (coordPartial j (fun y ↦ M.meanFieldFlow y v (k', s'))) z| := by
          refine Finset.sum_le_sum fun k' _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_right
            (M.abs_coordPartial_refinementKernel_le hM hrBar hΦz hu k s (k', s'))
            (abs_nonneg _)
      _ ≤ ∑ k' : Fin n, ((KD1 / (n : ℝ)) * interactionWeight k k') *
            ((K₂ / (n : ℝ)) * (interactionWeight k' i.1 + interactionWeight k' j.1)) := by
          refine Finset.sum_le_sum fun k' _ ↦ mul_le_mul_of_nonneg_left
            (M.sum_abs_coordPartial2_meanFieldFlow_le hM hrBar hz hv k' i j)
            (mul_nonneg (by positivity) (interactionWeight_nonneg k k'))
      _ = (KD1 * K₂ / (n : ℝ) ^ 2) *
            ((∑ k' : Fin n, interactionWeight k k' * interactionWeight k' i.1) +
              (∑ k' : Fin n, interactionWeight k k' * interactionWeight k' j.1)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [sq]
          ring
      _ ≤ (KD1 * K₂ / (n : ℝ) ^ 2) *
            (3 * interactionWeight k i.1 + 3 * interactionWeight k j.1) := by
          exact mul_le_mul_of_nonneg_left (add_le_add
            (sum_interactionWeight_mul_interactionWeight_le k i.1)
            (sum_interactionWeight_mul_interactionWeight_le k j.1)) (by positivity)
      _ = (3 * KD1 * K₂ / (n : ℝ) ^ 2) * (interactionWeight k i.1 + interactionWeight k j.1) := by
          ring
  have hT2 : |∑ u' : Fin n × S, ∑ r' : Fin n × S,
      coordPartial r' (coordPartial u' h) (M.meanFieldFlow z v) *
        coordPartial j (fun y ↦ M.meanFieldFlow y v u') z *
        coordPartial i (fun y ↦ M.meanFieldFlow y v r') z| ≤
      (6 * KD2 * K₁ ^ 2 / (n : ℝ) ^ 2) * (interactionWeight k i.1 + interactionWeight k j.1) := by
    let A (u' : Fin n × S) : ℝ := |coordPartial j (fun y ↦ M.meanFieldFlow y v u') z|
    let B (r' : Fin n × S) : ℝ := |coordPartial i (fun y ↦ M.meanFieldFlow y v r') z|
    have hprod : ∑ u' : Fin n × S, ∑ r' : Fin n × S,
          (interactionWeight k u'.1 + interactionWeight k r'.1) * A u' * B r' ≤
        6 * K₁ ^ 2 * (interactionWeight k i.1 + interactionWeight k j.1) :=
      sum_interactionWeight_pair_prod_le k i.1 j.1 hK₁ (fun _ ↦ abs_nonneg _)
        (fun k' ↦ M.sum_abs_coordPartial_meanFieldFlow_le hM hrBar hz hv k' j)
        (fun k'' ↦ M.sum_abs_coordPartial_meanFieldFlow_le hM hrBar hz hv k'' i)
        (M.sum_univ_abs_coordPartial_meanFieldFlow_le hM hrBar hz hv j)
        (M.sum_univ_abs_coordPartial_meanFieldFlow_le hM hrBar hz hv i)
    calc |∑ u' : Fin n × S, ∑ r' : Fin n × S,
          coordPartial r' (coordPartial u' h) (M.meanFieldFlow z v) *
            coordPartial j (fun y ↦ M.meanFieldFlow y v u') z *
            coordPartial i (fun y ↦ M.meanFieldFlow y v r') z|
        ≤ ∑ u' : Fin n × S, ∑ r' : Fin n × S,
            |coordPartial r' (coordPartial u' h) (M.meanFieldFlow z v)| * A u' * B r' := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u' _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' _ ↦ ?_))
          rw [abs_mul, abs_mul]
      _ ≤ ∑ u' : Fin n × S, ∑ r' : Fin n × S,
            ((KD2 / (n : ℝ) ^ 2) * (interactionWeight k u'.1 + interactionWeight k r'.1)) *
              A u' * B r' := by
          refine Finset.sum_le_sum fun u' _ ↦ Finset.sum_le_sum fun r' _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (M.abs_coordPartial2_refinementKernel_le hM hrBar hΦz hu k s r' u')
            (abs_nonneg _)) (abs_nonneg _)
      _ = (KD2 / (n : ℝ) ^ 2) * ∑ u' : Fin n × S, ∑ r' : Fin n × S,
            (interactionWeight k u'.1 + interactionWeight k r'.1) * A u' * B r' := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (KD2 / (n : ℝ) ^ 2) *
            (6 * K₁ ^ 2 * (interactionWeight k i.1 + interactionWeight k j.1)) :=
          mul_le_mul_of_nonneg_left hprod (div_nonneg hKD2 (sq_nonneg _))
      _ = (6 * KD2 * K₁ ^ 2 / (n : ℝ) ^ 2) *
            (interactionWeight k i.1 + interactionWeight k j.1) := by ring
  exact (abs_add_le _ _).trans ((add_le_add hT1 hT2).trans_eq (by ring))

private theorem sum_covTensor_interactionPair_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (k : Fin n) {y : Fin n × S → ℝ} (hy : y ∈ simplexHull n S)
    {C : ℝ} (hC : 0 ≤ C) :
    (1 / 2 : ℝ) * ∑ i : Fin n × S, ∑ j : Fin n × S,
        ((C / (n : ℝ) ^ 2) * (interactionWeight k i.1 + interactionWeight k j.1)) *
          |M.covTensor y i j| ≤
      (4 * (Fintype.card S : ℝ) ^ 2 * covConstNat (Fintype.card S) dMax rBar 0 * C) /
        (n : ℝ) ^ 2 := by
  have hrBar := hM.rBar_nonneg
  let Q₀ := covDerivConst S dMax rBar 0
  have hQ₀ := covDerivConst_nonneg S dMax hrBar 0
  have hsum : (∑ i : Fin n × S, ∑ j : Fin n × S,
        ((C / (n : ℝ) ^ 2) * (interactionWeight k i.1 + interactionWeight k j.1)) *
          |M.covTensor y i j|) ≤
      (Fintype.card S : ℝ) ^ 2 * (Q₀ * (C / (n : ℝ) ^ 2)) * 8 := by
    calc (∑ i : Fin n × S, ∑ j : Fin n × S,
          ((C / (n : ℝ) ^ 2) * (interactionWeight k i.1 + interactionWeight k j.1)) *
            |M.covTensor y i j|)
        ≤ ∑ i : Fin n × S, ∑ j : Fin n × S,
            ((C / (n : ℝ) ^ 2) * (interactionWeight k i.1 + interactionWeight k j.1)) *
              (Q₀ * interactionWeight i.1 j.1) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (M.abs_covTensor_le hM hrBar i.1 j.1 i.2 j.2 hy)
            (mul_nonneg (by positivity) (add_nonneg (interactionWeight_nonneg _ _)
              (interactionWeight_nonneg _ _)))
      _ = (Fintype.card S : ℝ) ^ 2 * (Q₀ * (C / (n : ℝ) ^ 2)) *
            ∑ k₁ : Fin n, ∑ k₂ : Fin n,
              interactionWeight k₁ k₂ * (interactionWeight k k₁ + interactionWeight k k₂) := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring
      _ ≤ (Fintype.card S : ℝ) ^ 2 * (Q₀ * (C / (n : ℝ) ^ 2)) * 8 :=
          mul_le_mul_of_nonneg_left (sum_interactionWeight_mul_pair_le k) (by positivity)
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  dsimp [Q₀]
  rw [covConstNat_eq]
  ring

private theorem refinementKernel_hessian_factor_nonneg (cardS dMax : ℕ) {rBar : ℝ}
    (hrBar : 0 ≤ rBar) (u v : ℝ) :
    0 ≤ 3 * refinementKernelDerivConst1 cardS dMax rBar u * phiDerivConst2 cardS dMax rBar v +
      6 * refinementKernelDerivConst2 cardS dMax rBar u *
        phiDerivConst1 cardS dMax rBar v ^ 2 := by
  have := refinementKernelDerivConst1_nonneg cardS dMax hrBar u
  have := refinementKernelDerivConst2_nonneg cardS dMax hrBar u
  have := phiDerivConst1_nonneg cardS dMax hrBar v
  have := phiDerivConst2_nonneg cardS dMax hrBar v
  positivity

private theorem refinementRemConst_mono_pair (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar)
    (u v : ℝ) :
    4 * (cardS : ℝ) ^ 2 * covConstNat cardS dMax rBar 0 *
        (3 * refinementKernelDerivConst1 cardS dMax rBar u * phiDerivConst2 cardS dMax rBar v +
          6 * refinementKernelDerivConst2 cardS dMax rBar u *
            phiDerivConst1 cardS dMax rBar v ^ 2) ≤
      refinementRemConst cardS dMax rBar (max u v) := by
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 0
  have := refinementKernelDerivConst1_nonneg cardS dMax hrBar u
  have := refinementKernelDerivConst1_nonneg cardS dMax hrBar (max u v)
  have := refinementKernelDerivConst2_nonneg cardS dMax hrBar u
  have := refinementKernelDerivConst2_nonneg cardS dMax hrBar (max u v)
  have := phiDerivConst1_nonneg cardS dMax hrBar v
  have := phiDerivConst2_nonneg cardS dMax hrBar v
  have := refinementKernelDerivConst1_mono cardS dMax hrBar (le_max_left u v)
  have := refinementKernelDerivConst2_mono cardS dMax hrBar (le_max_left u v)
  have := phiDerivConst1_mono cardS dMax hrBar (le_max_right u v)
  have := phiDerivConst2_mono cardS dMax hrBar (le_max_right u v)
  rw [refinementRemConst_def]
  calc 4 * (cardS : ℝ) ^ 2 * covConstNat cardS dMax rBar 0 *
        (3 * refinementKernelDerivConst1 cardS dMax rBar u * phiDerivConst2 cardS dMax rBar v +
          6 * refinementKernelDerivConst2 cardS dMax rBar u *
            phiDerivConst1 cardS dMax rBar v ^ 2)
      = (cardS : ℝ) ^ 2 * covConstNat cardS dMax rBar 0 *
          (12 * refinementKernelDerivConst1 cardS dMax rBar u *
              phiDerivConst2 cardS dMax rBar v +
            24 * refinementKernelDerivConst2 cardS dMax rBar u *
              phiDerivConst1 cardS dMax rBar v ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- Uniform $O(1/n^2)$ bound on the covariance-weighted second-derivative sum of the composite
refinement kernel $y \mapsto g_{(k, s)}(\boldsymbol{\phi}(y, v), u)$ over `simplexHull n S`
(`\eqref{eq:bound_refinement_taylor}`, Lemma E.4). -/
theorem sum_covTensor_deriv2_refinementKernel_comp_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    {y z : Fin n × S → ℝ} (hy : y ∈ simplexHull n S) (hz : z ∈ simplexHull n S)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (k : Fin n) (s : S) :
    (1 / 2 : ℝ) * ∑ i : Fin n × S, ∑ j : Fin n × S,
        |M.covTensor y i j| *
          |coordPartial i (coordPartial j
            (fun w ↦ M.refinementKernel (M.meanFieldFlow w v) u (k, s))) z| ≤
      refinementRemConst (Fintype.card S) dMax rBar (max u v) / (n : ℝ) ^ 2 := by
  have hrBar := hM.rBar_nonneg
  let C : ℝ := 3 * refinementKernelDerivConst1 (Fintype.card S) dMax rBar u *
      phiDerivConst2 (Fintype.card S) dMax rBar v +
    6 * refinementKernelDerivConst2 (Fintype.card S) dMax rBar u *
      phiDerivConst1 (Fintype.card S) dMax rBar v ^ 2
  have hC : 0 ≤ C := refinementKernel_hessian_factor_nonneg (Fintype.card S) dMax hrBar u v
  have hle : (1 / 2 : ℝ) * ∑ i : Fin n × S, ∑ j : Fin n × S,
        |M.covTensor y i j| *
          |coordPartial i (coordPartial j
            (fun w ↦ M.refinementKernel (M.meanFieldFlow w v) u (k, s))) z| ≤
      (1 / 2 : ℝ) * ∑ i : Fin n × S, ∑ j : Fin n × S,
        ((C / (n : ℝ) ^ 2) * (interactionWeight k i.1 + interactionWeight k j.1)) *
          |M.covTensor y i j| := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      ?_) (by positivity)
    exact (mul_le_mul_of_nonneg_left
      (M.abs_coordPartial2_refinementKernel_comp_meanFieldFlow_le hM hz hu hv k s i j)
      (abs_nonneg _)).trans_eq (by ring)
  exact hle.trans ((M.sum_covTensor_interactionPair_le hM k hy hC).trans
    (div_le_div_of_nonneg_right
      (refinementRemConst_mono_pair (Fintype.card S) dMax hrBar u v) (sq_nonneg _)))

/-- Pointwise $O(1/n^2)$ bound on the transition-rate-weighted first-order Taylor remainder of
$y \mapsto g_{(k, s)}(\boldsymbol{\phi}(y, v), u)$ at configuration `cfg` (Lemma E.4). -/
theorem abs_sum_configRate_taylorRemainder1_refinementKernel_flow_le
    [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg : Fin n → S) (k : Fin n) (s : S) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |∑ cfg' : Fin n → S, M.configRate cfg cfg' *
        taylorRemainder1 (fun y ↦ M.refinementKernel (M.meanFieldFlow y v) u (k, s))
          (binaryState cfg) (binaryState cfg')| ≤
      refinementRemConst (Fintype.card S) dMax rBar (max u v) / (n : ℝ) ^ 2 := by
  have hrBar := hM.rBar_nonneg
  let C : ℝ := 3 * refinementKernelDerivConst1 (Fintype.card S) dMax rBar u *
      phiDerivConst2 (Fintype.card S) dMax rBar v +
    6 * refinementKernelDerivConst2 (Fintype.card S) dMax rBar u *
      phiDerivConst1 (Fintype.card S) dMax rBar v ^ 2
  have hC : 0 ≤ C := refinementKernel_hessian_factor_nonneg (Fintype.card S) dMax hrBar u v
  let B (i j : Fin n × S) : ℝ :=
    (C / (n : ℝ) ^ 2) * (interactionWeight k i.1 + interactionWeight k j.1)
  have hg : ContDiff ℝ ∞
      (fun y ↦ M.refinementKernel (M.meanFieldFlow y v) u (k, s)) :=
    (M.contDiff_refinementKernel u (k, s)).comp (M.contDiff_meanFieldFlow v)
  have hB : ∀ z ∈ simplexHull n S, ∀ i j, |coordPartial i (coordPartial j
      (fun y ↦ M.refinementKernel (M.meanFieldFlow y v) u (k, s))) z| ≤ B i j :=
    fun _ hz i j ↦ M.abs_coordPartial2_refinementKernel_comp_meanFieldFlow_le hM hz hu hv k s i j
  have hrem := M.abs_sum_configRate_taylorRemainder1_le_of_hessian hg cfg hB
  exact hrem.trans ((M.sum_covTensor_interactionPair_le hM k
    (binaryState_mem_simplexHull cfg) hC).trans (div_le_div_of_nonneg_right
      (refinementRemConst_mono_pair (Fintype.card S) dMax hrBar u v) (sq_nonneg _)))

/-! ### 3. Refinement Kernel Expectation Comparison (Lemma E.4) -/

private theorem ctmcExpect_sum [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ)
    {ι : Type*} (u : Finset ι) (f : ι → (Fin n → S) → ℝ) :
    M.ctmcExpect cfg₀ t (fun cfg ↦ ∑ a ∈ u, f a cfg) = ∑ a ∈ u, M.ctmcExpect cfg₀ t (f a) := by
  have hf : (fun cfg ↦ ∑ a ∈ u, f a cfg) = ∑ a ∈ u, f a := by ext cfg; simp [Finset.sum_apply]
  rw [hf, M.ctmcExpect_def, map_sum, Finset.sum_apply]
  simp_rw [← M.ctmcExpect_def]

private theorem ctmcExpect_eq_sum_ind [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ) (g : (Fin n → S) → ℝ) :
    M.ctmcExpect cfg₀ t g = ∑ cfg : Fin n → S,
      M.ctmcExpect cfg₀ t (fun c ↦ if c = cfg then 1 else 0) * g cfg := by
  have hg : g = fun c ↦ ∑ cfg : Fin n → S, g cfg * (if c = cfg then (1 : ℝ) else 0) := by
    ext c; simp
  conv_lhs => rw [hg]
  rw [M.ctmcExpect_sum]
  refine Finset.sum_congr rfl fun cfg _ ↦ ?_
  simpa [Pi.smul_def, mul_comm] using
    M.ctmcExpect_smul cfg₀ t (g cfg) (fun c ↦ if c = cfg then 1 else 0)

private theorem continuous_ctmcExpect_timeDep [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S)
    {G : ℝ → (Fin n → S) → ℝ} (hG : ∀ cfg, Continuous (fun r ↦ G r cfg)) :
    Continuous (fun r ↦ M.ctmcExpect cfg₀ r (G r)) := by
  simp_rw [fun r ↦ M.ctmcExpect_eq_sum_ind cfg₀ r (G r)]
  have hc : ∀ cfg ∈ Finset.univ,
      Continuous (fun r ↦ M.ctmcExpect cfg₀ r (fun c ↦ if c = cfg then 1 else 0) * G r cfg) :=
    fun cfg _ ↦ (M.continuous_ctmcExpect cfg₀ _).mul (hG cfg)
  fun_prop

private theorem continuous_ctmcExpect_refinementKernel [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ) (p : Fin n × S) :
    Continuous (fun τ : ℝ ↦
      M.ctmcExpect cfg₀ τ (fun cfg ↦ M.refinementKernel (binaryState cfg) (t - τ) p)) :=
  M.continuous_ctmcExpect_timeDep cfg₀ fun _ ↦
    (M.contDiff_refinementKernel_uncurry p).continuous.comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))

private theorem continuous_refinementKernel_flow [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ) (p : Fin n × S) :
    Continuous (fun τ : ℝ ↦
      M.refinementKernel (M.meanFieldFlow (binaryState cfg₀) τ) (t - τ) p) :=
  (M.contDiff_refinementKernel_uncurry p).continuous.comp
    ((M.continuous_meanFieldFlow.comp (continuous_const.prodMk continuous_id)).prodMk
      (continuous_const.sub continuous_id))

/-- Pointwise $O(1/n^2)$ expectation comparison for the refinement kernel:
$|\mathbb{E}[g_{(k, s)}(\mathbf{X}(\tau), u)] - g_{(k, s)}(\boldsymbol{\phi}(\mathbf{x}, \tau),
u)| \le \tau\, C(\bar{r}, |\mathcal{S}|, d_{\max}, \max(u, \tau)) / n^2$. -/
theorem abs_ctmcExpect_refinementKernel_sub_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg₀ : Fin n → S) (k : Fin n) (s : S) {u τ : ℝ} (hu : 0 ≤ u) (hτ : 0 ≤ τ) :
    |M.ctmcExpect cfg₀ τ (fun cfg ↦ M.refinementKernel (binaryState cfg) u (k, s)) -
        M.refinementKernel (M.meanFieldFlow (binaryState cfg₀) τ) u (k, s)| ≤
      τ * refinementRemConst (Fintype.card S) dMax rBar (max u τ) / (n : ℝ) ^ 2 := by
  have hrBar := hM.rBar_nonneg
  have hbound := M.abs_ctmcExpect_sub_le_of_taylorRemainder1
    (M.contDiff_refinementKernel u (k, s)) cfg₀ hτ
    (C := refinementRemConst (Fintype.card S) dMax rBar (max u τ) / (n : ℝ) ^ 2)
    fun ν hν cfg ↦ by
      have hrem := M.abs_sum_configRate_taylorRemainder1_refinementKernel_flow_le hM cfg k s
        hu (sub_nonneg.mpr hν.2)
      have hle : max u (τ - ν) ≤ max u τ := max_le (le_max_left _ _)
        (le_trans (sub_le_self τ hν.1) (le_max_right _ _))
      exact hrem.trans (div_le_div_of_nonneg_right
        (refinementRemConst_mono (Fintype.card S) dMax hrBar hle) (sq_nonneg _))
  simpa only [mul_div_assoc] using hbound

/-- Time-integrated $O(1/n^2)$ expectation comparison for the refinement kernel:
$\left|\frac{1}{2} \int_0^t \left(\mathbb{E}[g_{(k, s)}(\mathbf{X}(\tau), t - \tau)] -
g_{(k, s)}(\boldsymbol{\phi}(\mathbf{x}, \tau), t - \tau)\right) d\tau\right| \le
\mathrm{refinementBoundConst} / n^2$. -/
theorem abs_integral_refinementKernel_sub_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg₀ : Fin n → S) (k : Fin n) (s : S) {t : ℝ} (ht : 0 ≤ t) :
    |(1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t,
        (M.ctmcExpect cfg₀ τ (fun cfg ↦ M.refinementKernel (binaryState cfg) (t - τ) (k, s)) -
          M.refinementKernel (M.meanFieldFlow (binaryState cfg₀) τ) (t - τ) (k, s))| ≤
      refinementBoundConst (Fintype.card S) dMax rBar t / (n : ℝ) ^ 2 := by
  have hrBar := hM.rBar_nonneg
  have hc1 := M.continuous_ctmcExpect_refinementKernel cfg₀ t (k, s)
  have hc2 := M.continuous_refinementKernel_flow cfg₀ t (k, s)
  let C : ℝ := refinementRemConst (Fintype.card S) dMax rBar t / (n : ℝ) ^ 2
  have hC : 0 ≤ C := div_nonneg (refinementRemConst_nonneg _ dMax hrBar t) (sq_nonneg _)
  have hint_id : (∫ τ in (0 : ℝ)..t, τ * C) = (t ^ 2 / 2) * C := by
    have hd : ∀ r ∈ uIcc (0 : ℝ) t, HasDerivAt (fun ξ : ℝ ↦ (ξ ^ 2 / 2) * C) (r * C) r :=
      fun r _ ↦ by
        have hp := (((hasDerivAt_id' r).fun_pow 2).div_const 2).mul_const C
        have hv : ((2 : ℕ) : ℝ) * r ^ (2 - 1) * 1 / 2 * C = r * C := by push_cast; ring
        rwa [hv] at hp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.mul continuous_const).intervalIntegrable 0 t)]
    ring
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |∫ τ in (0 : ℝ)..t,
        (M.ctmcExpect cfg₀ τ (fun cfg ↦ M.refinementKernel (binaryState cfg) (t - τ) (k, s)) -
          M.refinementKernel (M.meanFieldFlow (binaryState cfg₀) τ) (t - τ) (k, s))|
      ≤ (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t,
          |M.ctmcExpect cfg₀ τ (fun cfg ↦ M.refinementKernel (binaryState cfg) (t - τ) (k, s)) -
            M.refinementKernel (M.meanFieldFlow (binaryState cfg₀) τ) (t - τ) (k, s)| :=
        mul_le_mul_of_nonneg_left
          (intervalIntegral.abs_integral_le_integral_abs ht) (by positivity)
    _ ≤ (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t, τ * C := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht
          ((hc1.sub hc2).abs.intervalIntegrable 0 t)
          ((continuous_id.mul continuous_const).intervalIntegrable 0 t) fun τ hτ ↦ ?_)
          (by positivity)
        have hsub := M.abs_ctmcExpect_refinementKernel_sub_le hM cfg₀ k s
          (sub_nonneg.mpr hτ.2) hτ.1
        have hle : max (t - τ) τ ≤ t := max_le (sub_le_self t hτ.1) hτ.2
        exact hsub.trans (by
          simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (refinementRemConst_mono (Fintype.card S) dMax hrBar hle) (sq_nonneg _)) hτ.1)
    _ = refinementBoundConst (Fintype.card S) dMax rBar t / (n : ℝ) ^ 2 := by
        rw [hint_id, refinementBoundConst_def, max_eq_left ht]
        dsimp [C]
        ring

/-- Lemma E.4: the expected integrated quadratic refinement
term differs from the refinement ODE solution `M.refinementV (binaryState cfg₀) t (k, s)` by at
most `refinementBoundConst (Fintype.card S) dMax rBar t / n ^ 2`. -/
theorem refinement_bound [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg₀ : Fin n → S) (k : Fin n) (s : S) {t : ℝ} (ht : 0 ≤ t) :
    |((1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t,
        M.ctmcExpect cfg₀ τ (fun cfg ↦ M.refinementKernel (binaryState cfg) (t - τ) (k, s))) -
        M.refinementV (binaryState cfg₀) t (k, s)| ≤
      refinementBoundConst (Fintype.card S) dMax rBar t / (n : ℝ) ^ 2 := by
  have hc1 := M.continuous_ctmcExpect_refinementKernel cfg₀ t (k, s)
  have hc2 := M.continuous_refinementKernel_flow cfg₀ t (k, s)
  rw [M.refinementV_eq_integral (binaryState_mem_simplexHull cfg₀) ht (k, s), ← mul_sub,
    ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t)]
  exact M.abs_integral_refinementKernel_sub_le hM cfg₀ k s ht

/-! ### 4. Accuracy of the Refined Mean-Field Approximation (Theorem 4.2) -/

/-- Coordinatewise $O(1/n^2)$ error bound between `M.expectedState cfg₀ t (k, s)` and the
refined mean-field approximation
`M.meanFieldFlow (binaryState cfg₀) t (k, s) + M.refinementV (binaryState cfg₀) t (k, s)`
for `0 ≤ t`. -/
theorem abs_expectedState_sub_refined_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg₀ : Fin n → S) (k : Fin n) (s : S) {t : ℝ} (ht : 0 ≤ t) :
    |M.expectedState cfg₀ t (k, s) -
        (M.meanFieldFlow (binaryState cfg₀) t (k, s) +
          M.refinementV (binaryState cfg₀) t (k, s))| ≤
      rmfErrorConst (Fintype.card S) dMax rBar t / (n : ℝ) ^ 2 := by
  have hdecomp := M.expectedState_sub_eq_integral_quad_add_taylorRemainder2 cfg₀ t (k, s)
  have heq : M.expectedState cfg₀ t (k, s) -
        (M.meanFieldFlow (binaryState cfg₀) t (k, s) +
          M.refinementV (binaryState cfg₀) t (k, s)) =
      (((1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t,
          M.ctmcExpect cfg₀ τ (fun cfg ↦ M.refinementKernel (binaryState cfg) (t - τ) (k, s))) -
          M.refinementV (binaryState cfg₀) t (k, s)) +
        ∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (fun cfg ↦
          ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
            taylorRemainder2 (fun y ↦ M.meanFieldFlow y (t - τ) (k, s))
              (binaryState cfg) (binaryState cfg')) := by
    have hsub : M.expectedState cfg₀ t (k, s) -
          (M.meanFieldFlow (binaryState cfg₀) t (k, s) +
            M.refinementV (binaryState cfg₀) t (k, s)) =
        (M.expectedState cfg₀ t (k, s) - M.meanFieldFlow (binaryState cfg₀) t (k, s)) -
          M.refinementV (binaryState cfg₀) t (k, s) := by ring
    rw [hsub, hdecomp]
    simp_rw [refinementKernel_def]
    ring
  rw [heq]
  have h1 := M.refinement_bound hM cfg₀ k s ht
  have h2 := M.abs_integral_ctmcExpect_taylorRemainder2_flow_le hM cfg₀ k s ht
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [rmfErrorConst_def, max_eq_left ht]
  ring

/-- Marginal-probability $O(1/n^2)$ error bound between `M.objectStateProb cfg₀ t k s` and
`M.meanFieldFlow (binaryState cfg₀) t (k, s) + M.refinementV (binaryState cfg₀) t (k, s)` for
`0 ≤ t`. -/
theorem abs_objectStateProb_sub_refined_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg₀ : Fin n → S) (k : Fin n) (s : S) {t : ℝ} (ht : 0 ≤ t) :
    |M.objectStateProb cfg₀ t k s -
        (M.meanFieldFlow (binaryState cfg₀) t (k, s) +
          M.refinementV (binaryState cfg₀) t (k, s))| ≤
      rmfErrorConst (Fintype.card S) dMax rBar t / (n : ℝ) ^ 2 := by
  rw [M.objectStateProb_eq_expectedState]
  exact M.abs_expectedState_sub_refined_le hM cfg₀ k s ht

/-- Refined mean-field approximation accuracy: under
`M.IsRateBounded rBar`, for every `cfg₀`, `k`, `s`, and `0 ≤ t`, $\mathbb{P}(S_k^{(n)}(t) = s)$
equals $\mathbb{E}[X_{(k, s)}^{(n)}(t)]$ and differs from
$\phi_{(k, s)}^{(n)}(\mathbf{x}, t) + v_{(k, s)}^{(n)}(\mathbf{x}, t)$ by at most
`rmfErrorConst (Fintype.card S) dMax rBar t / n ^ 2`. -/
theorem refined_mean_field_accuracy [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg₀ : Fin n → S) (k : Fin n) (s : S) {t : ℝ} (ht : 0 ≤ t) :
    M.objectStateProb cfg₀ t k s = M.expectedState cfg₀ t (k, s) ∧
      |M.objectStateProb cfg₀ t k s -
          (M.meanFieldFlow (binaryState cfg₀) t (k, s) +
            M.refinementV (binaryState cfg₀) t (k, s))| ≤
        rmfErrorConst (Fintype.card S) dMax rBar t / (n : ℝ) ^ 2 :=
  ⟨M.objectStateProb_eq_expectedState cfg₀ t k s,
    M.abs_objectStateProb_sub_refined_le hM cfg₀ k s ht⟩

/-- Empirical state-fraction refined accuracy: for any nonempty population (`0 < n`) satisfying
`M.IsRateBounded rBar` and any `0 ≤ t`, the expected empirical fraction of objects in state `s`
equals $\sum_{k=1}^n \frac{1}{n} \mathbb{P}(S_k^{(n)}(t) = s)$ and is approximated by
$\sum_{k=1}^n \frac{1}{n} (\phi_{(k, s)}^{(n)}(\mathbf{x}, t) + v_{(k, s)}^{(n)}(\mathbf{x}, t))$
within `rmfErrorConst (Fintype.card S) dMax rBar t / n ^ 2`. -/
theorem refined_mean_field_state_fraction_accuracy [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (hn : 0 < n) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg₀ : Fin n → S) (s : S) {t : ℝ} (ht : 0 ≤ t) :
    M.ctmcExpect cfg₀ t (fun cfg ↦ ∑ k : Fin n, (1 / (n : ℝ)) * binaryState cfg (k, s)) =
        ∑ k : Fin n, (1 / (n : ℝ)) * M.objectStateProb cfg₀ t k s ∧
      |M.ctmcExpect cfg₀ t (fun cfg ↦ ∑ k : Fin n, (1 / (n : ℝ)) * binaryState cfg (k, s)) -
          ∑ k : Fin n, (1 / (n : ℝ)) *
            (M.meanFieldFlow (binaryState cfg₀) t (k, s) +
              M.refinementV (binaryState cfg₀) t (k, s))| ≤
        rmfErrorConst (Fintype.card S) dMax rBar t / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hexp : M.ctmcExpect cfg₀ t
        (fun cfg ↦ ∑ k : Fin n, (1 / (n : ℝ)) * binaryState cfg (k, s)) =
      ∑ k : Fin n, (1 / (n : ℝ)) * M.objectStateProb cfg₀ t k s := by
    rw [M.ctmcExpect_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [M.objectStateProb_eq_expectedState, M.expectedState_apply]
    simpa [Pi.smul_def] using
      M.ctmcExpect_smul cfg₀ t (1 / (n : ℝ)) (fun cfg ↦ binaryState cfg (k, s))
  refine ⟨hexp, ?_⟩
  rw [hexp, ← Finset.sum_sub_distrib]
  trans (∑ _k : Fin n, (1 / (n : ℝ)) *
      (rmfErrorConst (Fintype.card S) dMax rBar t / (n : ℝ) ^ 2))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    exact mul_le_mul_of_nonneg_left
      (M.abs_objectStateProb_sub_refined_le hM cfg₀ k s ht) (by positivity)
  · refine le_of_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul]

end HeterogeneousPopulation

end Papers.arxiv_2111_01594
