module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Wang, Vincent K. N. Lau, "Multi-Level
   Over-the-Air Aggregation of Mobile Edge Computing over D2D Wireless Networks",
   arXiv:2105.00471 (v1), https://arxiv.org/abs/2105.00471. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00471.NetworkTopology
public import Papers.arxiv_2105_00471.MultiLevelOTA
public import Papers.arxiv_2105_00471.CommonCoeffOpt
public import Papers.arxiv_2105_00471.DinkelbachGeneralOpt

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Formalization Notes Counterexamples and Joint Intended-Domain Non-Vacuity Witnesses

This module provides compiling counterexamples on genuine carriers for the compiled mathematical
discrepancies in `main-single-column.tex` (`arXiv:2105.00471v1`),
together with a joint non-vacuity witness on a nontrivial 3-device multihop D2D tree (`Fin 3`)
showing that the system model, inductive multi-level OTA aggregation, probabilistic AWGN MSE
identity, and closed-form/general transceiver optimization hypotheses hold simultaneously:

1. **Example 1 (`erratum_example1_constant_reduce_ne_arithMean`, L133)**: the paper writes
   `\psi(x) = 1` for the weighted arithmetic average `\sum_n \omega_n d^T f_n`, which fails
   whenever the weighted mean is not `1` (the true reduce function is `\psi(x) = x`).
2. **Lemma 2 (`erratum_lemma2_coupled_vs_decoupled_finThree`, `\eqref{eq:power-x}`, L379)**:
   for intermediate WDs `i \in \mathcal{K}_{\mathrm{inter}}`, the physical power constraint
   `\eqref{eq.power-x-inter}` couples all subtree coefficients `\{\eta_j : j \in \{i\} \cup
   \mathcal{N}_i^+\}` via `|\sum_{j \in \{i\} \cup \mathcal{N}_i^+} \eta_j a_j|^2 \le
   |h_{i \to o}|^2 \bar{P}_i`, whereas `\eqref{eq:power-x}` writes the decoupled diagonal bound
   `|\eta_i|^2 \le (|h_{i \to o}|^2 / |\bm{1}^T \bm{b}_i|^2) \bar{P}_i`. On the 3-node path tree
   `0 - 1 - 2` rooted at `2`, we exhibit heterogeneous `(\eta_0, \eta_1)` and `(a_0, a_1)`
   satisfying the decoupled bound while violating the physical intermediate transmit power bound.
3. **Equations `(35)`–`(36)` (`erratum_optGammaVec_unconjugated_neg` and
   `erratum_mseVec_unconjugated_nonzero_misalignment`, L551, L557)**: omitting the complex
   conjugate on `\bm{1}_{K-1}^T \bm{a}` in `{\rm Re}(\bm\eta^T \bm a \bm 1^T \bm a)` and
   `e^{j\theta} = \bm 1^T \bm a / |\bm 1^T \bm a|` yields a negative receive filtering factor
   `\gamma < 0` when `\bm 1^T \bm a = \bm\eta^T \bm a = \sqrt{-1}` and nonzero misalignment
   `\mathrm{Im}(e^{j\theta} \bm\eta^T \bm a) = \sqrt{2} \neq 0` when `\bm 1^T \bm a =
   \bm\eta^T \bm a = 1 + \sqrt{-1}`.
4. **Joint non-vacuity (`joint_ota_system_nonvacuity_finThree`,
   `general_vector_complex_nonvacuity_finThree`)**: simultaneous satisfaction of
   all network, protocol, resource-complexity, probabilistic AWGN MSE, physical transmit power,
   common-coefficient closed-form, and general complex-vector optimization hypotheses on the
   3-device multihop tree `0 - 1 - 2`.

## Main declarations

* `erratum_example1_constant_reduce_ne_arithMean`
* `erratum_lemma2_coupled_vs_decoupled_finThree`
* `erratum_optGammaVec_unconjugated_neg`, `erratum_mseVec_unconjugated_nonzero_misalignment`
* `joint_ota_system_nonvacuity_finThree`, `general_vector_complex_nonvacuity_finThree`

## Source correspondence

Compiled source `main-single-column.tex` (`arXiv:2105.00471v1`):
* Example 1 (L133): `erratum_example1_constant_reduce_ne_arithMean`.
* Lemma 2 `\label{lem:Tx-power}` `\eqref{eq:power-x}` vs `\eqref{eq.power-x-inter}` (L310, L379):
  `erratum_lemma2_coupled_vs_decoupled_finThree`.
* Sec. VI-A `\eqref{eq.opt-gamma-vec}`–`\eqref{eq.mse-vec}` (L551, L557):
  `erratum_optGammaVec_unconjugated_neg`, `erratum_mseVec_unconjugated_nonzero_misalignment`.
* Sec. II–VII-1 joint system model (L120–707): `joint_ota_system_nonvacuity_finThree`,
  `general_vector_complex_nonvacuity_finThree`.

## Formalization notes

See `Papers/arxiv_2105_00471/README.md` (`## Formalization Notes`) for full prose descriptions
of the three compiled discrepancies witnessed here.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2105_00471

section ErrataCounterexamples

/-- **Counterexample to Example 1 (L133)**: with `N = 2`, `\omega_0 = \omega_1 = 1/2 \in (0, 1)`
(`\sum \omega_n = 1`), `d = (1)`, and `f_0 = f_1 = (2)` (`d^T f_n = 2 > 0`), the weighted
arithmetic average is `2`, whereas using `\psi(x) = 1` produces `1 \neq 2`. -/
theorem erratum_example1_constant_reduce_ne_arithMean :
    let s : Finset (Fin 2) := Finset.univ
    let ω : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
    let d : Fin 1 → ℝ := fun _ ↦ 1
    let f : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 2
    let φ : Fin 2 → (Fin 1 → ℝ) → ℂ := fun n fn ↦ ((ω n * (∑ j : Fin 1, d j * fn j) : ℝ) : ℂ)
    (∀ n, 0 < ω n ∧ ω n < 1) ∧
      (∑ n ∈ s, ω n = 1) ∧
      (∀ n, 0 < ∑ j : Fin 1, d j * f n j) ∧
      ((∑ n ∈ s, ω n * (∑ j : Fin 1, d j * f n j) : ℝ) : ℂ) = 2 ∧
      nomographicEval s φ (fun _ ↦ 1) f = 1 ∧
      nomographicEval s φ (fun _ ↦ 1) f ≠
        ((∑ n ∈ s, ω n * (∑ j : Fin 1, d j * f n j) : ℝ) : ℂ) := by
  dsimp only
  refine ⟨fun _ ↦ by norm_num, ?_, fun _ ↦ by simp, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [nomographicEval_def]
  · simp [nomographicEval_def]

/-- The 3-device path graph `0 - 1 - 2` is a tree. -/
theorem isTree_pathGraph_three : (SimpleGraph.pathGraph 3).IsTree :=
  SimpleGraph.isTree_pathGraph.mpr (by decide)

private theorem dist_pathGraph_three_two_one : (SimpleGraph.pathGraph 3).dist 2 1 = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (by simp [SimpleGraph.pathGraph_adj])

private theorem dist_pathGraph_three_two_zero : (SimpleGraph.pathGraph 3).dist 2 0 = 2 := by
  have hT := isTree_pathGraph_three
  have hadj01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
  have hadj12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
  have hle : (SimpleGraph.pathGraph 3).dist 2 0 ≤ 2 :=
    SimpleGraph.dist_le
      (SimpleGraph.Walk.cons hadj12.symm (SimpleGraph.Walk.cons hadj01.symm SimpleGraph.Walk.nil))
  have hne0 : (SimpleGraph.pathGraph 3).dist 2 0 ≠ 0 := by
    simp [hT.connected.dist_eq_zero_iff]
  have hne1 : (SimpleGraph.pathGraph 3).dist 2 0 ≠ 1 := by
    simp [SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.pathGraph_adj]
  omega

private theorem isChild_pathGraph_three_one_zero :
    isTree_pathGraph_three.IsChild 2 1 0 := by
  rw [isTree_pathGraph_three.isChild_iff_adj_and_dist_eq]
  refine ⟨by simp [SimpleGraph.pathGraph_adj], ?_⟩
  rw [dist_pathGraph_three_two_zero, dist_pathGraph_three_two_one]

private theorem isChild_pathGraph_three_two_one :
    isTree_pathGraph_three.IsChild 2 2 1 := by
  rw [isTree_pathGraph_three.isChild_iff_adj_and_dist_eq]
  refine ⟨by simp [SimpleGraph.pathGraph_adj], ?_⟩
  simp [dist_pathGraph_three_two_one]

private theorem mem_leafWDs_pathGraph_three_zero :
    (0 : Fin 3) ∈ leafWDs isTree_pathGraph_three 2 := by
  rw [mem_leafWDs_iff]
  refine ⟨by decide, ?_⟩
  ext w
  simp only [SimpleGraph.IsTree.mem_childrenFinset_iff, Finset.notMem_empty, iff_false]
  intro hw
  obtain ⟨hadj, hd⟩ := isTree_pathGraph_three.isChild_iff_adj_and_dist_eq.mp hw
  rw [dist_pathGraph_three_two_zero] at hd
  fin_cases w
  · simp at hadj
  · change (SimpleGraph.pathGraph 3).dist 2 1 = 2 + 1 at hd
    rw [dist_pathGraph_three_two_one] at hd
    omega
  · simp at hd

private theorem mem_interWDs_pathGraph_three_one :
    (1 : Fin 3) ∈ interWDs isTree_pathGraph_three 2 := by
  rw [mem_interWDs_iff]
  exact ⟨by decide,
    ⟨0, (SimpleGraph.IsTree.mem_childrenFinset_iff isTree_pathGraph_three).mpr
      isChild_pathGraph_three_one_zero⟩⟩

private theorem interWDs_pathGraph_three_eq :
    interWDs isTree_pathGraph_three 2 = {1} := by
  ext w
  rw [Finset.mem_singleton]
  fin_cases w
  · constructor
    · intro h
      exact (Finset.disjoint_left.mp (disjoint_leafWDs_interWDs isTree_pathGraph_three 2)
        mem_leafWDs_pathGraph_three_zero h).elim
    · intro h; cases h
  · constructor
    · intro _; rfl
    · intro _; exact mem_interWDs_pathGraph_three_one
  · simp [mem_interWDs_iff]

private theorem strictDescendants_pathGraph_three_one :
    strictDescendants isTree_pathGraph_three 2 1 = {0} := by
  ext v
  rw [mem_strictDescendants_iff, Finset.mem_singleton]
  fin_cases v
  · simp [isChild_pathGraph_three_one_zero.isAncestor]
  · simp
  · simp [isTree_pathGraph_three.isAncestor_root_iff]

/-- **Counterexample to Lemma 2 (`\eqref{eq:power-x}`, L379) vs `\eqref{eq.power-x-inter}` (L310)**:
on the 3-device path tree `0 - 1 - 2` rooted at `2` with unit channel gains, positive noise
variances `\sigma_j^2 = 1`, `a_0 = 1`, `a_1 = 2`, `P_i = 17` (`\bar{P}_0 = 17 > 0`,
`\bar{P}_1 = 16 > 0`), and heterogeneous coefficients `\eta_0 = 3`, `\eta_1 = 1`, every source
device `i \neq 2` satisfies the decoupled bound of `\eqref{eq:power-x}` (`|\eta_0|^2 = 9 \le 17`,
`|\eta_1|^2 = 1 \le 1`), while intermediate device `1` violates the physical coupled transmit power
bound `|\eta_0 a_0 + \eta_1 a_1|^2 = 25 > 16` of `\eqref{eq.power-x-inter}`. -/
theorem erratum_lemma2_coupled_vs_decoupled_finThree :
    let hT := isTree_pathGraph_three
    let o : Fin 3 := 2
    let h : Fin 3 → Fin 3 → ℂ := fun _ _ ↦ 1
    let a : Fin 3 → ℂ := fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 0
    let η : Fin 3 → ℂ := fun i ↦ if i = 0 then 3 else if i = 1 then 1 else 0
    let P : Fin 3 → ℝ := fun _ ↦ 17
    let σ_sq : Fin 3 → ℝ := fun _ ↦ 1
    (1 : Fin 3) ∈ interWDs hT o ∧
      (∀ i ≠ o, 0 < effPowerBudget hT h o P σ_sq i) ∧
      (∀ i ≠ o, ‖η i‖ ^ 2 ≤ decoupledPowerBound hT h o a P σ_sq i) ∧
      ‖effChannel hT h o 1‖ ^ 2 * effPowerBudget hT h o P σ_sq 1 <
        ‖∑ j ∈ insert 1 (strictDescendants hT o 1), η j * a j‖ ^ 2 := by
  dsimp only
  have heff21 : effChannel isTree_pathGraph_three (fun _ _ ↦ 1) 2 1 = 1 := by
    rw [effChannel_of_isChild isTree_pathGraph_three _ isChild_pathGraph_three_two_one,
      effChannel_self, mul_one]
  have heff20 : effChannel isTree_pathGraph_three (fun _ _ ↦ 1) 2 0 = 1 := by
    rw [effChannel_of_isChild isTree_pathGraph_three _ isChild_pathGraph_three_one_zero,
      heff21, mul_one]
  have hbud0 :
      effPowerBudget isTree_pathGraph_three (fun _ _ ↦ 1) 2 (fun _ ↦ 17) (fun _ ↦ 1) 0 = 17 := by
    rw [effPowerBudget_of_leaf isTree_pathGraph_three _ _ _ _ mem_leafWDs_pathGraph_three_zero]
  have hbud1 :
      effPowerBudget isTree_pathGraph_three (fun _ _ ↦ 1) 2 (fun _ ↦ 17) (fun _ ↦ 1) 1 = 16 := by
    rw [effPowerBudget_of_inter isTree_pathGraph_three _ _ _ _ mem_interWDs_pathGraph_three_one,
      strictDescendants_pathGraph_three_one, interWDs_pathGraph_three_eq]
    simp
    norm_num
  have hsupp0 :
      (∑ j ∈ Finset.univ.erase (2 : Fin 3),
        powerSupportVec isTree_pathGraph_three 2
          (fun i : Fin 3 ↦ if i = 0 then (1 : ℂ) else if i = 1 then 2 else 0) 0 j) = 1 := by
    rw [sum_powerSupportVec_eq isTree_pathGraph_three (by decide : (0 : Fin 3) ≠ 2),
      strictDescendants_eq_empty_of_mem_leafWDs isTree_pathGraph_three
        mem_leafWDs_pathGraph_three_zero]
    simp
  have hsupp1 :
      (∑ j ∈ Finset.univ.erase (2 : Fin 3),
        powerSupportVec isTree_pathGraph_three 2
          (fun i : Fin 3 ↦ if i = 0 then (1 : ℂ) else if i = 1 then 2 else 0) 1 j) = 4 := by
    rw [sum_powerSupportVec_eq isTree_pathGraph_three (by decide : (1 : Fin 3) ≠ 2),
      strictDescendants_pathGraph_three_one]
    norm_num
  have hbound0 :
      decoupledPowerBound isTree_pathGraph_three (fun _ _ ↦ 1) 2
        (fun i : Fin 3 ↦ if i = 0 then (1 : ℂ) else if i = 1 then 2 else 0)
        (fun _ ↦ 17) (fun _ ↦ 1) 0 = 17 := by
    rw [decoupledPowerBound_def, heff20, hbud0, hsupp0]
    norm_num
  have hbound1 :
      decoupledPowerBound isTree_pathGraph_three (fun _ _ ↦ 1) 2
        (fun i : Fin 3 ↦ if i = 0 then (1 : ℂ) else if i = 1 then 2 else 0)
        (fun _ ↦ 17) (fun _ ↦ 1) 1 = 1 := by
    rw [decoupledPowerBound_def, heff21, hbud1, hsupp1]
    norm_num
  have hsum_coupled :
      (∑ j ∈ insert (1 : Fin 3) (strictDescendants isTree_pathGraph_three 2 1),
        (if j = 0 then (3 : ℂ) else if j = 1 then 1 else 0) *
          (if j = 0 then 1 else if j = 1 then 2 else 0)) = 5 := by
    rw [strictDescendants_pathGraph_three_one]
    norm_num
  refine ⟨mem_interWDs_pathGraph_three_one, ?_, ?_, ?_⟩
  · intro i hi
    fin_cases i
    · change 0 < effPowerBudget isTree_pathGraph_three (fun _ _ ↦ 1) 2 (fun _ ↦ 17) (fun _ ↦ 1) 0
      rw [hbud0]; norm_num
    · change 0 < effPowerBudget isTree_pathGraph_three (fun _ _ ↦ 1) 2 (fun _ ↦ 17) (fun _ ↦ 1) 1
      rw [hbud1]; norm_num
    · exact (hi rfl).elim
  · intro i hi
    fin_cases i
    · change ‖(if (0 : Fin 3) = 0 then (3 : ℂ) else if (0 : Fin 3) = 1 then 1 else 0)‖ ^ 2 ≤
        decoupledPowerBound isTree_pathGraph_three (fun _ _ ↦ 1) 2
          (fun i : Fin 3 ↦ if i = 0 then (1 : ℂ) else if i = 1 then 2 else 0)
          (fun _ ↦ 17) (fun _ ↦ 1) 0
      rw [hbound0]; norm_num
    · change ‖(if (1 : Fin 3) = 0 then (3 : ℂ) else if (1 : Fin 3) = 1 then 1 else 0)‖ ^ 2 ≤
        decoupledPowerBound isTree_pathGraph_three (fun _ _ ↦ 1) 2
          (fun i : Fin 3 ↦ if i = 0 then (1 : ℂ) else if i = 1 then 2 else 0)
          (fun _ ↦ 17) (fun _ ↦ 1) 1
      rw [hbound1]; norm_num
    · exact (hi rfl).elim
  · rw [heff21, hbud1, hsum_coupled]
    norm_num

/-- **Counterexample to `\eqref{eq.opt-gamma-vec}` (L551)**: when `\bm{1}^T \bm{a} = \sqrt{-1}`,
`\bm{\eta}^T \bm{a} = \sqrt{-1}`, and `\sigma^2 = 1`, the paper's un-conjugated formula
`(|\bm{\eta}^T \bm{a}|^2 + \sigma^2) / {\rm Re}(\bm{\eta}^T \bm{a} \, \bm{1}^T \bm{a})`
evaluates to `-2 < 0` (violating `\gamma > 0`), whereas the conjugate-corrected formula
`optGammaVec` evaluates to `2 > 0`. -/
theorem erratum_optGammaVec_unconjugated_neg :
    let a : Fin 1 → ℂ := fun _ ↦ Complex.I
    let η : Fin 1 → ℂ := fun _ ↦ 1
    let σ_sq : ℝ := 1
    let γ_unconj :=
      (‖∑ i : Fin 1, η i * a i‖ ^ 2 + σ_sq) /
        Complex.re ((∑ i : Fin 1, η i * a i) * (∑ i : Fin 1, a i))
    γ_unconj = -2 ∧ γ_unconj < 0 ∧ optGammaVec a σ_sq η = 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [Complex.I_mul_I]
    norm_num
  · simp [Complex.I_mul_I]
    norm_num
  · rw [optGammaVec_def]
    simp
    norm_num

/-- **Counterexample to `\eqref{eq.mse-vec}` (L557)**: when `\bm{1}^T \bm{a} = 1 + \sqrt{-1}`
and `\bm{\eta}^T \bm{a} = 1 + \sqrt{-1}` (zero signal misalignment), using `e^{j\theta} =
\bm{1}^T \bm{a} / |\bm{1}^T \bm{a}|` gives `{\rm Im}(e^{j\theta} \bm{\eta}^T \bm{a}) = \sqrt{2}
\neq 0`, whereas `unitPhaseConj a = (\bm{1}^T \bm{a})^* / |\bm{1}^T \bm{a}|` gives `0`. -/
theorem erratum_mseVec_unconjugated_nonzero_misalignment :
    let a : Fin 1 → ℂ := fun _ ↦ 1 + Complex.I
    let η : Fin 1 → ℂ := fun _ ↦ 1
    let ejθ_unconj := (∑ i : Fin 1, a i) / (‖∑ i : Fin 1, a i‖ : ℂ)
    Complex.im (ejθ_unconj * (∑ i : Fin 1, η i * a i)) ≠ 0 ∧
      Complex.im (unitPhaseConj a * (∑ i : Fin 1, η i * a i)) = 0 := by
  dsimp only
  have hnorm : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    have hsq : Complex.normSq ((1 : ℂ) + Complex.I) = 2 := by
      simp [Complex.normSq_apply]
      norm_num
    rw [Complex.norm_def, hsq]
  refine ⟨?_, ?_⟩
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, one_mul,
      hnorm]
    have hmul : ((1 : ℂ) + Complex.I) * (1 + Complex.I) = 2 * Complex.I := by
      apply Complex.ext
      · simp
      · simp; norm_num
    rw [div_mul_eq_mul_div, hmul, Complex.div_ofReal_im]
    simp
  · rw [unitPhaseConj_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, one_mul,
      hnorm]
    have hmul : star ((1 : ℂ) + Complex.I) * (1 + Complex.I) = 2 := by
      apply Complex.ext
      · simp; norm_num
      · simp
    rw [div_mul_eq_mul_div, hmul, Complex.div_ofReal_im]
    simp

end ErrataCounterexamples

section JointNonVacuity

open MeasureTheory

/-- Uniform probability measure over 3 independent binary signs `\Omega = \mathrm{Fin}\, 3 \to
\mathrm{Bool}`. -/
noncomputable def rademacherProbMeasure : Measure (Fin 3 → Bool) :=
  ((8 : ℝ≥0∞))⁻¹ • Measure.sum (fun ω : Fin 3 → Bool ↦ Measure.dirac ω)

theorem isProbabilityMeasure_rademacher :
    IsProbabilityMeasure rademacherProbMeasure := by
  refine ⟨?_⟩
  rw [rademacherProbMeasure, FunLike.coe_smul, Pi.smul_apply,
    Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), tsum_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Independent Rademacher noise variables `n_j(\omega) \in \{-1, +1\}` with zero mean and unit
variance (`\sigma_j^2 = 1`). -/
def rademacherNoise (j : Fin 3) (ω : Fin 3 → Bool) : ℂ :=
  if ω j then 1 else -1

private theorem rademacherNoise_mean (j : Fin 3) :
    ∫ ω, rademacherNoise j ω ∂rademacherProbMeasure = 0 := by
  rw [rademacherProbMeasure, integral_smul_measure, integral_sum_measure Integrable.of_finite]
  simp only [integral_dirac, tsum_fintype]
  have hprod : ∀ ω : Fin 3 → Bool,
      rademacherNoise j ω =
        ∏ k : Fin 3, if j = k then (if ω k then (1 : ℂ) else -1) else 1 := by
    intro ω
    rw [Finset.prod_ite_eq Finset.univ j (fun k ↦ if ω k then (1 : ℂ) else -1)]
    simp [rademacherNoise]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun k (b : Bool) ↦ if j = k then (if b then (1 : ℂ) else -1) else 1),
    Fin.prod_univ_three]
  fin_cases j <;> simp

private theorem rademacherNoise_normSq_integral (j : Fin 3) :
    ∫ ω, ‖rademacherNoise j ω‖ ^ 2 ∂rademacherProbMeasure = 1 := by
  rw [rademacherProbMeasure, integral_smul_measure, integral_sum_measure Integrable.of_finite]
  simp only [integral_dirac, tsum_fintype]
  have hnorm : ∀ ω : Fin 3 → Bool, ‖rademacherNoise j ω‖ ^ 2 = 1 := by
    intro ω
    unfold rademacherNoise
    split_ifs <;> simp
  simp [hnorm]

private theorem rademacherNoise_uncorr (j₁ j₂ : Fin 3) (hne : j₁ ≠ j₂) :
    ∫ ω, rademacherNoise j₁ ω * star (rademacherNoise j₂ ω) ∂rademacherProbMeasure = 0 := by
  rw [rademacherProbMeasure, integral_smul_measure, integral_sum_measure Integrable.of_finite]
  simp only [integral_dirac, tsum_fintype]
  have hprod : ∀ ω : Fin 3 → Bool,
      rademacherNoise j₁ ω * star (rademacherNoise j₂ ω) =
        ∏ k : Fin 3,
          (if j₁ = k then (if ω k then (1 : ℂ) else -1) else 1) *
            (if j₂ = k then (if ω k then (1 : ℂ) else -1) else 1) := by
    intro ω
    rw [Finset.prod_mul_distrib,
      Finset.prod_ite_eq Finset.univ j₁ (fun k ↦ if ω k then (1 : ℂ) else -1),
      Finset.prod_ite_eq Finset.univ j₂ (fun k ↦ if ω k then (1 : ℂ) else -1)]
    simp only [Finset.mem_univ, ↓reduceIte]
    unfold rademacherNoise
    split_ifs <;> simp
  simp_rw [hprod]
  rw [← Fintype.prod_sum
      (fun k (b : Bool) ↦
        (if j₁ = k then (if b then (1 : ℂ) else -1) else 1) *
          (if j₂ = k then (if b then (1 : ℂ) else -1) else 1)),
    Fin.prod_univ_three]
  fin_cases j₁ <;> fin_cases j₂
  all_goals first | exact (hne rfl).elim | simp

/-- **Joint Intended-Domain Non-Vacuity Witness**: on the 3-device multihop D2D path tree
`0 - 1 - 2` rooted at destination `o = 2` with channel gains `h = 2`, noise variances `\sigma_j^2
= 1`, transmit power budgets `P_i = 10`, local IVAs `a_i = 1`, and independent Rademacher noise
variables `rademacherNoise` on `rademacherProbMeasure`, all structural, protocol,
resource-complexity, probabilistic AWGN MSE, and common-coefficient closed-form optimality
hypotheses hold simultaneously (see `general_vector_complex_nonvacuity_finThree` for
heterogeneous complex general-vector optimization). -/
theorem joint_ota_system_nonvacuity_finThree :
    have : Nonempty {i : Fin 3 // i ≠ (2 : Fin 3)} := ⟨⟨0, by decide⟩⟩
    let T := SimpleGraph.pathGraph 3
    let hT := isTree_pathGraph_three
    let o : Fin 3 := 2
    let h : Fin 3 → Fin 3 → ℂ := fun _ _ ↦ 2
    let a : Fin 3 → ℂ := fun _ ↦ 1
    let σ_sq : Fin 3 → ℝ := fun _ ↦ 1
    let P : Fin 3 → ℝ := fun _ ↦ 10
    let a_src : {i : Fin 3 // i ≠ o} → ℂ := fun i ↦ a i.1
    let σ_eff := effNoiseVar hT h o σ_sq
    let B : {i : Fin 3 // i ≠ o} → ℝ := fun i ↦ decoupledPowerBound hT h o a P σ_sq i.1
    (0 : Fin 3) ∈ leafWDs hT o ∧
      (1 : Fin 3) ∈ interWDs hT o ∧
      otaResourceBlocks T o < digitalResourceBlocks T o ∧
      (∀ v ≠ o, effChannel hT h o v ≠ 0) ∧
      0 < σ_eff ∧
      (∀ i, 0 < B i) ∧
      0 < optEtaCommon B ∧
      0 < optGammaJointCommon (‖∑ i, a_src i‖ ^ 2) σ_eff B ∧
      mseCommon a_src σ_eff (optEtaCommon B)
          (optGammaJointCommon (‖∑ i, a_src i‖ ^ 2) σ_eff B) <
        mseCommon a_src σ_eff (optEtaCommon B) (optEtaCommon B) ∧
      (∀ (η : Fin 3 → ℂ) {γ : ℝ}, γ ≠ 0 →
        ∫ ω, ‖reconstructedIVA hT h o η a (fun j ↦ rademacherNoise j ω) γ -
            ∑ i : Fin 3, a i‖ ^ 2 ∂rademacherProbMeasure =
          mseObj a_src σ_eff (fun i : {i : Fin 3 // i ≠ o} ↦ η i.1) γ) := by
  have : Nonempty {i : Fin 3 // i ≠ (2 : Fin 3)} := ⟨⟨0, by decide⟩⟩
  dsimp only
  have heff21 : effChannel isTree_pathGraph_three (fun _ _ ↦ 2) 2 1 = 2 := by
    rw [effChannel_of_isChild isTree_pathGraph_three _ isChild_pathGraph_three_two_one,
      effChannel_self, mul_one]
  have heff20 : effChannel isTree_pathGraph_three (fun _ _ ↦ 2) 2 0 = 4 := by
    rw [effChannel_of_isChild isTree_pathGraph_three _ isChild_pathGraph_three_one_zero, heff21]
    norm_num
  have hchan_nz : ∀ v : Fin 3, v ≠ 2 → effChannel isTree_pathGraph_three (fun _ _ ↦ 2) 2 v ≠ 0 := by
    intro v hv
    fin_cases v
    · change effChannel isTree_pathGraph_three (fun _ _ ↦ 2) 2 0 ≠ 0
      rw [heff20]; norm_num
    · change effChannel isTree_pathGraph_three (fun _ _ ↦ 2) 2 1 ≠ 0
      rw [heff21]; norm_num
    · exact (hv rfl).elim
  have hσ_eff : effNoiseVar isTree_pathGraph_three (fun _ _ ↦ 2) 2 (fun _ ↦ 1) = 5 := by
    rw [effNoiseVar_def, interWDs_pathGraph_three_eq, Finset.sum_singleton, heff21]
    norm_num
  have hB0 :
      decoupledPowerBound isTree_pathGraph_three (fun _ _ ↦ 2) 2 (fun _ ↦ 1) (fun _ ↦ 10)
        (fun _ ↦ 1) 0 = 160 := by
    rw [decoupledPowerBound_def, effPowerBudget_of_leaf isTree_pathGraph_three _ _ _ _
        mem_leafWDs_pathGraph_three_zero,
      sum_powerSupportVec_eq isTree_pathGraph_three (by decide : (0 : Fin 3) ≠ 2),
      strictDescendants_eq_empty_of_mem_leafWDs isTree_pathGraph_three
        mem_leafWDs_pathGraph_three_zero, heff20]
    norm_num
  have hB1 :
      decoupledPowerBound isTree_pathGraph_three (fun _ _ ↦ 2) 2 (fun _ ↦ 1) (fun _ ↦ 10)
        (fun _ ↦ 1) 1 = 9 := by
    rw [decoupledPowerBound_def, effPowerBudget_of_inter isTree_pathGraph_three _ _ _ _
        mem_interWDs_pathGraph_three_one,
      sum_powerSupportVec_eq isTree_pathGraph_three (by decide : (1 : Fin 3) ≠ 2),
      strictDescendants_pathGraph_three_one, interWDs_pathGraph_three_eq, heff21]
    simp
    norm_num
  have hB_pos :
      ∀ i : {i : Fin 3 // i ≠ 2},
        0 < decoupledPowerBound isTree_pathGraph_three (fun _ _ ↦ 2) 2 (fun _ ↦ 1) (fun _ ↦ 10)
          (fun _ ↦ 1) i.1 := by
    rintro ⟨i, hi⟩
    fin_cases i
    · change 0 < decoupledPowerBound isTree_pathGraph_three (fun _ _ ↦ 2) 2 (fun _ ↦ 1)
        (fun _ ↦ 10) (fun _ ↦ 1) 0
      rw [hB0]; norm_num
    · change 0 < decoupledPowerBound isTree_pathGraph_three (fun _ _ ↦ 2) 2 (fun _ ↦ 1)
        (fun _ ↦ 10) (fun _ ↦ 1) 1
      rw [hB1]; norm_num
    · exact (hi rfl).elim
  have ha_sum_ne : (∑ i : {i : Fin 3 // i ≠ 2}, (1 : ℂ)) ≠ 0 := by
    have hcard : Fintype.card {i : Fin 3 // i ≠ 2} = 2 := by decide
    simp [hcard]
  have hS_pos : 0 < ‖∑ i : {i : Fin 3 // i ≠ 2}, (1 : ℂ)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr ha_sum_ne)
  have hσ_pos : 0 < effNoiseVar isTree_pathGraph_three (fun _ _ ↦ 2) 2 (fun _ ↦ 1) := by
    rw [hσ_eff]; norm_num
  have : IsProbabilityMeasure rademacherProbMeasure := isProbabilityMeasure_rademacher
  refine ⟨mem_leafWDs_pathGraph_three_zero, mem_interWDs_pathGraph_three_one,
    otaResourceBlocks_lt_digitalResourceBlocks isTree_pathGraph_three 2,
    hchan_nz, hσ_pos, hB_pos, optEtaCommon_pos hB_pos,
    optGammaJointCommon_pos hS_pos hσ_pos.le hB_pos,
    mseCommon_opt_lt_unbiased hσ_pos ha_sum_ne hB_pos, ?_⟩
  intro η γ hγ
  exact reconstructedIVA_mse_integral_eq (Ω := Fin 3 → Bool) isTree_pathGraph_three hchan_nz η
    (fun _ ↦ 1) hγ rademacherProbMeasure (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite) rademacherNoise_mean rademacherNoise_uncorr
    (fun j ↦ rademacherNoise_normSq_integral j)

section ComplexGeneralNonVacuity

open scoped Matrix

/-- **Complex General-Vector Non-Vacuity Witness**: on the 3-device multihop D2D path tree
`0 - 1 - 2` rooted at `o = 2` with channel gains `h = 2`, noise variances `\sigma_j^2 = 1`,
power budgets `P_i = 100`, genuinely complex local IVAs `a_0 = 1 + i`, `a_1 = 1 + 2i`
(`\mathrm{Im}(\sum a_i) = 3 \neq 0`), and heterogeneous complex transmit coefficients
`\eta_0 = 2 + i`, `\eta_1 = 1 - i`, all Section IV-B physical leaf/intermediate power constraints,
Section VI general-vector optimal receive filtering, real extended fractional-program equivalence,
SDP rank-1 lifting, Gaussian randomization scaling feasibility, and Section VII-1 generalized
Rayleigh quotient consistency hypotheses hold simultaneously. -/
theorem general_vector_complex_nonvacuity_finThree :
    let hT := isTree_pathGraph_three
    let o : Fin 3 := 2
    let h : Fin 3 → Fin 3 → ℂ := fun _ _ ↦ 2
    let a : Fin 3 → ℂ := fun i ↦ if i = 0 then 1 + Complex.I else if i = 1 then 1 + 2 * Complex.I
      else 0
    let η : Fin 3 → ℂ := fun i ↦ if i = 0 then 2 + Complex.I else if i = 1 then 1 - Complex.I
      else 0
    let σ_sq : Fin 3 → ℝ := fun _ ↦ 1
    let P : Fin 3 → ℝ := fun _ ↦ 100
    let a_src : {i : Fin 3 // i ≠ o} → ℂ := fun i ↦ a i.1
    let η_src : {i : Fin 3 // i ≠ o} → ℂ := fun i ↦ η i.1
    let σ_eff := effNoiseVar hT h o σ_sq
    let B : {i : Fin 3 // i ≠ o} → ℝ := fun i ↦ decoupledPowerBound hT h o a P σ_sq i.1
    let x := realExtVec η_src
    let normSq := dotProduct x x
    (∀ i, 0 < B i) ∧
      (∑ i, a_src i) ≠ 0 ∧
      (∑ i, a_src i).im ≠ 0 ∧
      (∀ i, ‖η_src i‖ ^ 2 ≤ B i) ∧
      ‖leafTxSignal hT h o η a 0‖ ^ 2 ≤ P 0 ∧
      (∫ ω, ‖interTxSignal hT h o η a (fun j ↦ rademacherNoise j ω) 1‖ ^ 2
        ∂rademacherProbMeasure) ≤ P 1 ∧
      0 < Complex.re ((∑ i, η_src i * a_src i) * star (∑ i, a_src i)) ∧
      0 < optGammaVec a_src σ_eff η_src ∧
      x ∈ powerBallExt B ∧
      Matrix.vecMulVec x x ∈ sdpRelaxFeasible B ∧
      gaussianRandomizationScale B x • x ∈ powerBallExt B ∧
      mseObj a_src σ_eff η_src (optGammaVec a_src σ_eff η_src) =
        ‖∑ i, a_src i‖ ^ 2 * quadRatioExt a_src σ_eff x ∧
      normSq ≠ 0 ∧
      (star x ⬝ᵥ (rayleighNumeratorMatrix a_src σ_eff normSq *ᵥ x)) /
          (star x ⬝ᵥ (rayleighDenominatorMatrix a_src σ_eff normSq *ᵥ x)) =
        quadRatioExt a_src σ_eff x := by
  dsimp only
  let a : Fin 3 → ℂ := fun i ↦ if i = 0 then 1 + Complex.I else if i = 1 then 1 + 2 * Complex.I
    else 0
  let η : Fin 3 → ℂ := fun i ↦ if i = 0 then 2 + Complex.I else if i = 1 then 1 - Complex.I
    else 0
  let a_src : {i : Fin 3 // i ≠ (2 : Fin 3)} → ℂ := fun i ↦ a i.1
  let η_src : {i : Fin 3 // i ≠ (2 : Fin 3)} → ℂ := fun i ↦ η i.1
  let B : {i : Fin 3 // i ≠ (2 : Fin 3)} → ℝ :=
    fun i ↦ decoupledPowerBound isTree_pathGraph_three (fun _ _ ↦ 2) 2 a (fun _ ↦ 100)
      (fun _ ↦ 1) i.1
  let σ_eff := effNoiseVar isTree_pathGraph_three (fun _ _ ↦ 2) 2 (fun _ ↦ 1)
  have heff21 : effChannel isTree_pathGraph_three (fun _ _ ↦ 2) 2 1 = 2 := by
    rw [effChannel_of_isChild isTree_pathGraph_three _ isChild_pathGraph_three_two_one,
      effChannel_self, mul_one]
  have heff20 : effChannel isTree_pathGraph_three (fun _ _ ↦ 2) 2 0 = 4 := by
    rw [effChannel_of_isChild isTree_pathGraph_three _ isChild_pathGraph_three_one_zero, heff21]
    norm_num
  have hchan_nz : ∀ v : Fin 3, v ≠ 2 → effChannel isTree_pathGraph_three (fun _ _ ↦ 2) 2 v ≠ 0 := by
    intro v hv
    fin_cases v
    · change effChannel isTree_pathGraph_three (fun _ _ ↦ 2) 2 0 ≠ 0
      rw [heff20]; norm_num
    · change effChannel isTree_pathGraph_three (fun _ _ ↦ 2) 2 1 ≠ 0
      rw [heff21]; norm_num
    · exact (hv rfl).elim
  have hσ_eff : σ_eff = 5 := by
    change effNoiseVar isTree_pathGraph_three (fun _ _ ↦ 2) 2 (fun _ ↦ 1) = 5
    rw [effNoiseVar_def, interWDs_pathGraph_three_eq, Finset.sum_singleton, heff21]
    norm_num
  have ha0 : a 0 = 1 + Complex.I := by simp [a]
  have ha1 : a 1 = 1 + 2 * Complex.I := by simp [a]
  have hη0 : η 0 = 2 + Complex.I := by simp [η]
  have hη1 : η 1 = 1 - Complex.I := by simp [η]
  have ha0_sq : ‖a 0‖ ^ 2 = 2 := by
    rw [ha0, Complex.sq_norm, Complex.normSq_apply]
    simp; norm_num
  have ha1_sq : ‖a 1‖ ^ 2 = 5 := by
    rw [ha1, Complex.sq_norm, Complex.normSq_apply]
    simp; norm_num
  have hη0_sq : ‖η 0‖ ^ 2 = 5 := by
    rw [hη0, Complex.sq_norm, Complex.normSq_apply]
    simp; norm_num
  have hη1_sq : ‖η 1‖ ^ 2 = 2 := by
    rw [hη1, Complex.sq_norm, Complex.normSq_apply]
    simp; norm_num
  have hbud0 :
      effPowerBudget isTree_pathGraph_three (fun _ _ ↦ 2) 2 (fun _ ↦ 100) (fun _ ↦ 1) 0 = 100 := by
    rw [effPowerBudget_of_leaf isTree_pathGraph_three _ _ _ _ mem_leafWDs_pathGraph_three_zero]
  have hbud1 :
      effPowerBudget isTree_pathGraph_three (fun _ _ ↦ 2) 2 (fun _ ↦ 100) (fun _ ↦ 1) 1 = 99 := by
    rw [effPowerBudget_of_inter isTree_pathGraph_three _ _ _ _ mem_interWDs_pathGraph_three_one,
      strictDescendants_pathGraph_three_one, interWDs_pathGraph_three_eq]
    have hinter01 : ({0} ∩ {1} : Finset (Fin 3)) = ∅ := by decide
    rw [hinter01, Finset.sum_empty]
    norm_num
  have hB0 :
      decoupledPowerBound isTree_pathGraph_three (fun _ _ ↦ 2) 2 a (fun _ ↦ 100)
        (fun _ ↦ 1) 0 = 800 := by
    rw [decoupledPowerBound_def, heff20, hbud0,
      sum_powerSupportVec_eq isTree_pathGraph_three (by decide : (0 : Fin 3) ≠ 2),
      strictDescendants_eq_empty_of_mem_leafWDs isTree_pathGraph_three
        mem_leafWDs_pathGraph_three_zero]
    have hcard0 : (insert (0 : Fin 3) (∅ : Finset (Fin 3))).card = 1 := by decide
    rw [hcard0, Nat.cast_one, one_mul, ha0_sq]
    norm_num
  have hB1 :
      decoupledPowerBound isTree_pathGraph_three (fun _ _ ↦ 2) 2 a (fun _ ↦ 100)
        (fun _ ↦ 1) 1 = 99 / 5 := by
    rw [decoupledPowerBound_def, heff21, hbud1,
      sum_powerSupportVec_eq isTree_pathGraph_three (by decide : (1 : Fin 3) ≠ 2),
      strictDescendants_pathGraph_three_one]
    have hcard1 : (insert (1 : Fin 3) ({0} : Finset (Fin 3))).card = 2 := by decide
    rw [hcard1, norm_mul, mul_pow, ha1_sq]
    norm_num
  have hB_pos : ∀ i, 0 < B i := by
    rintro ⟨i, hi⟩
    fin_cases i
    · change 0 < decoupledPowerBound isTree_pathGraph_three (fun _ _ ↦ 2) 2 a (fun _ ↦ 100)
        (fun _ ↦ 1) 0
      rw [hB0]; norm_num
    · change 0 < decoupledPowerBound isTree_pathGraph_three (fun _ _ ↦ 2) 2 a (fun _ ↦ 100)
        (fun _ ↦ 1) 1
      rw [hB1]; norm_num
    · exact (hi rfl).elim
  have hη_feas : ∀ i, ‖η_src i‖ ^ 2 ≤ B i := by
    rintro ⟨i, hi⟩
    fin_cases i
    · change ‖η 0‖ ^ 2 ≤ decoupledPowerBound isTree_pathGraph_three (fun _ _ ↦ 2) 2 a
        (fun _ ↦ 100) (fun _ ↦ 1) 0
      rw [hη0_sq, hB0]; norm_num
    · change ‖η 1‖ ^ 2 ≤ decoupledPowerBound isTree_pathGraph_three (fun _ _ ↦ 2) 2 a
        (fun _ ↦ 100) (fun _ ↦ 1) 1
      rw [hη1_sq, hB1]; norm_num
    · exact (hi rfl).elim
  have hmem_iff : ∀ i : Fin 3, i ∈ Finset.univ.erase (2 : Fin 3) ↔ i ≠ 2 := fun i ↦ by simp
  have herase : Finset.univ.erase (2 : Fin 3) = ({0, 1} : Finset (Fin 3)) := by decide
  have ha_sum : ∑ i, a_src i = 2 + 3 * Complex.I := by
    change ∑ i : {i : Fin 3 // i ≠ (2 : Fin 3)}, a i.1 = 2 + 3 * Complex.I
    rw [← Finset.sum_subtype (Finset.univ.erase 2) hmem_iff a, herase,
      Finset.sum_pair (by decide), ha0, ha1]
    ring
  have ha_ne : ∑ i, a_src i ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    rw [ha_sum] at him
    simp at him
  have ha_im : (∑ i, a_src i).im ≠ 0 := by
    rw [ha_sum]
    simp
  have hηa_sum : ∑ i, η_src i * a_src i = 4 + 4 * Complex.I := by
    change ∑ i : {i : Fin 3 // i ≠ (2 : Fin 3)}, η i.1 * a i.1 = 4 + 4 * Complex.I
    rw [← Finset.sum_subtype (Finset.univ.erase 2) hmem_iff (fun i ↦ η i * a i), herase,
      Finset.sum_pair (by decide), hη0, ha0, hη1, ha1]
    apply Complex.ext <;> simp <;> norm_num
  have hre_pos : 0 < Complex.re ((∑ i, η_src i * a_src i) * star (∑ i, a_src i)) := by
    rw [hηa_sum, ha_sum]
    simp [Complex.mul_re]
    norm_num
  have ha0_ne : a 0 ≠ 0 := by
    rw [ha0]
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  have hleaf_pow : ‖leafTxSignal isTree_pathGraph_three (fun _ _ ↦ 2) 2 η a 0‖ ^ 2 ≤ 100 := by
    rw [leaf_txPower_iff isTree_pathGraph_three a η (fun _ ↦ 100) (fun _ ↦ 1)
      mem_leafWDs_pathGraph_three_zero (hchan_nz 0 (by decide)) ha0_ne]
    simpa [η_src] using hη_feas ⟨0, by decide⟩
  have hinter_pow :
      (∫ ω, ‖interTxSignal isTree_pathGraph_three (fun _ _ ↦ 2) 2 η a
          (fun j ↦ rademacherNoise j ω) 1‖ ^ 2 ∂rademacherProbMeasure) ≤ 100 := by
    have : IsProbabilityMeasure rademacherProbMeasure := isProbabilityMeasure_rademacher
    rw [inter_expected_txPower_le_iff_coupled isTree_pathGraph_three hchan_nz η a (fun _ ↦ 100)
      rademacherProbMeasure (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
      rademacherNoise_mean rademacherNoise_uncorr (fun j ↦ rademacherNoise_normSq_integral j)
      mem_interWDs_pathGraph_three_one, strictDescendants_pathGraph_three_one, heff21, hbud1]
    have hsum_coupled :
        ∑ j ∈ insert (1 : Fin 3) {0}, η j * a j = 4 + 4 * Complex.I := by
      rw [Finset.sum_insert (by decide), Finset.sum_singleton, hη1, ha1, hη0, ha0]
      apply Complex.ext <;> simp <;> norm_num
    rw [hsum_coupled]
    have hsq : ‖(4 : ℂ) + 4 * Complex.I‖ ^ 2 = 32 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp; norm_num
    rw [hsq]
    norm_num
  have hσ_nonneg : 0 ≤ σ_eff := by rw [hσ_eff]; norm_num
  have hx_mem : realExtVec η_src ∈ powerBallExt B :=
    (mem_powerBallExt_realExtVec_iff B η_src).mpr hη_feas
  have hnorm_sq : dotProduct (realExtVec η_src) (realExtVec η_src) = 7 := by
    rw [dotProduct, Fintype.sum_sum_type]
    have hsum_re : (∑ i : {i : Fin 3 // i ≠ (2 : Fin 3)},
        (realExtVec η_src (Sum.inl i)) ^ 2 +
        ∑ i : {i : Fin 3 // i ≠ (2 : Fin 3)}, (realExtVec η_src (Sum.inr i)) ^ 2) =
        ∑ i : {i : Fin 3 // i ≠ (2 : Fin 3)}, ‖η_src i‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [realExtVec_def, Complex.sq_norm, Complex.normSq_apply]
      ring
    have hsq_sum : (∑ i : {i : Fin 3 // i ≠ (2 : Fin 3)}, ‖η_src i‖ ^ 2) = 7 := by
      rw [← Finset.sum_subtype (Finset.univ.erase 2) hmem_iff (fun i ↦ ‖η i‖ ^ 2), herase,
        Finset.sum_pair (by decide), hη0_sq, hη1_sq]
      norm_num
    simp_rw [← sq]
    exact hsum_re.trans hsq_sum
  have hnorm_ne : dotProduct (realExtVec η_src) (realExtVec η_src) ≠ 0 := by
    rw [hnorm_sq]; norm_num
  refine ⟨hB_pos, ha_ne, ha_im, hη_feas, hleaf_pow, hinter_pow, hre_pos,
    optGammaVec_pos hσ_nonneg hre_pos, hx_mem,
    (rankOneLift_mem_sdpRelaxFeasible B (realExtVec η_src)).mp hx_mem,
    gaussianRandomizationScale_mem_powerBallExt (fun i ↦ (hB_pos i).le) (realExtVec η_src),
    mseObj_optGammaVec_eq_quadRatio hσ_nonneg ha_ne hre_pos, hnorm_ne,
    rayleighQuotientExt_eq_quadRatioExt a_src σ_eff hnorm_ne rfl⟩

end ComplexGeneralNonVacuity

end JointNonVacuity

end Papers.arxiv_2105_00471
