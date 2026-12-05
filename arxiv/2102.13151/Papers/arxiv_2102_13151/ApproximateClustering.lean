module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastian Prasse, Karel Devriendt, Piet Van
   Mieghem, "Clustering for epidemics on networks: a geometric approach", arXiv:2102.13151 (v1),
   https://arxiv.org/abs/2102.13151, DOI: https://doi.org/10.1063/5.0048779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13151.EquitablePartition

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Kamke–Müller Comparison, Equitable Partition Bounds, and Cell-Average Approximation

This module formalizes Section 4 and Appendices G and H of Bastian Prasse, Karel Devriendt, and
Piet Van Mieghem, *"Clustering for epidemics on networks: a geometric approach"*
(`arXiv:2102.13151v1`), under standard Lean axioms:

1. **Kamke–Müller monotone comparison for NIMFA**:
   - Pointwise monotonicity of $f_{\mathrm{NIMFA}}$ with respect to curing and infection rates on
     $[0, 1]^N$ (`nimfaField_le_of_rates`), the Kamke–Müller cooperative condition at equal $i$-th
     coordinates (`nimfaField_sub_eq_of_eq_coord`, `nimfaField_le_of_le_of_eq_coord`), and monotone
     trajectory comparison on compact intervals $[a, b]$ (`nimfa_monotone_comparison_Ioo`) and rays
     $[a, \infty)$ (`nimfa_monotone_comparison_Ici`), proved without irreducibility assumptions.
2. **Partition degree/curing extrema and equitable bounding matrices**:
   - Minimum and maximum inter-cell degree matrices $B_{\min}, B_{\max}$ (`minDegreeMatrix`,
     `maxDegreeMatrix`), minimum and maximum cell curing rates $\delta_{\min}, \delta_{\max}$
     (`minCuringRates`, `maxCuringRates`), cellwise state extrema (`minStateVec`, `maxStateVec`),
     and collapse to $(B^\pi, S^\pi)$ on equitable partitions.
   - Existence of nonnegative equitable lower- and upper-bounding infection rate matrices
     $\tilde{B}_{\min} \le B \le \tilde{B}_{\max}$ with quotient matrices $B_{\min}$ and $B_{\max}$
     (`exists_equitable_lower_matrix`, `exists_equitable_upper_matrix`).
3. **Reduced $r$-dimensional envelope bounds on arbitrary partitions**:
   - Pointwise trajectory bounds $v_{\mathrm{lb}, l}(t) \le v_i(t) \le v_{\mathrm{ub}, l}(t)$ for
     all $t \ge 0$ and $i \in \mathcal{N}_l$ (`equitable_partition_nimfa_bounds`), global existence
     from tightest cellwise initial bounds (`exists_equitable_partition_nimfa_bounds`), and exact
     collapse $v_{\mathrm{lb}, l}(t) = v_i(t) = v_{\mathrm{ub}, l}(t)$ when $\pi$ is equitable
     (`equitable_partition_nimfa_bounds_eq_of_isEquitable`).
4. **Cell-average reduced NIMFA system and non-vacuity**:
   - Cell-average degree matrix $\bar{B}$ (`avgDegreeMatrix`), curing rates $\bar{\delta}$
     (`avgCuringRates`), state average $v_{\mathrm{avg}}$ (`cellAvgVec`), prevalence deviation
     $\epsilon_{\mathrm{avg}}$ (`prevalenceDeviation`), global existence and uniqueness of
     $\bar{v}(t)$ on $[0, \infty)$ (`existsUnique_avg_nimfa_trajectory_Ici`), exact coincidence of
     $\bar{v}(t)$ with $v_{\mathrm{avg}}(t)$ and with the orthogonal projection onto
     $\mathcal{V}_\pi$ on block-constant equitable partitions
     (`avg_nimfa_eq_cellAvgVec_of_blockConstant`), and a concrete $3$-node non-equitable
     path-graph check (`nonEquitable_pathGraph3_bounds`).

## Main declarations

* `Papers.«arxiv-2102.13151».nimfaField_le_of_le_of_eq_coord`,
  `Papers.«arxiv-2102.13151».nimfa_monotone_comparison_Ioo`,
  `Papers.«arxiv-2102.13151».nimfa_monotone_comparison_Ici`
* `Papers.«arxiv-2102.13151».NodePartition.minDegreeMatrix`,
  `Papers.«arxiv-2102.13151».NodePartition.maxDegreeMatrix`,
  `Papers.«arxiv-2102.13151».NodePartition.minCuringRates`,
  `Papers.«arxiv-2102.13151».NodePartition.maxCuringRates`
* `Papers.«arxiv-2102.13151».NodePartition.exists_equitable_lower_matrix`,
  `Papers.«arxiv-2102.13151».NodePartition.exists_equitable_upper_matrix`
* `Papers.«arxiv-2102.13151».equitable_partition_nimfa_bounds`,
  `Papers.«arxiv-2102.13151».exists_equitable_partition_nimfa_bounds`,
  `Papers.«arxiv-2102.13151».equitable_partition_nimfa_bounds_eq_of_isEquitable`
* `Papers.«arxiv-2102.13151».NodePartition.avgDegreeMatrix`,
  `Papers.«arxiv-2102.13151».NodePartition.avgCuringRates`,
  `Papers.«arxiv-2102.13151».NodePartition.cellAvgVec`,
  `Papers.«arxiv-2102.13151».NodePartition.cellAvgVec_isNimfaSolutionOn_of_blockConstant`,
  `Papers.«arxiv-2102.13151».avg_nimfa_eq_cellAvgVec_of_blockConstant`

## Source correspondence

* `\label{theorem:NIMFA_bounds}`, `\label{appendix:NIMFA_bounds}`,
  `\label{khjbnksdsdfsdsdssdd}` (`main.tex:594-601, 1944-1975`):
  `nimfaField_le_of_rates`, `nimfaField_sub_eq_of_eq_coord`, `nimfaField_le_of_le_of_eq_coord`,
  `nimfa_monotone_comparison_Ioo`, `nimfa_monotone_comparison_Ici`
* `\label{d_lowwwww}`, `\label{d_uppp}`, `\label{delta_lb_def}`, `\label{delta_ub_def}`
  (`main.tex:602-616`): `NodePartition.minDegreeMatrix`, `NodePartition.maxDegreeMatrix`,
  `NodePartition.minCuringRates`, `NodePartition.maxCuringRates`
* `\label{lemma:beta_lb_beta}`, `\label{kjnergergeg}`, `\label{asdasdasssssaaa}`,
  `\label{kjntgrtgtrrrr}` (`main.tex:1984-2009`):
  `NodePartition.exists_equitable_lower_matrix`, `NodePartition.exists_equitable_upper_matrix`
* `\label{theorem:bound_by_equitable}`, `\label{wrfaergaergaergrea}`, `\label{khbkervgergeg}`,
  `\label{appendix:bound_by_equitable}`, `\label{hiuouhqwer}`, `\label{kjbaergergea}`
  (`main.tex:618-634, 1976-2019`): `equitable_partition_nimfa_bounds`,
  `exists_equitable_partition_nimfa_bounds`, `equitable_partition_nimfa_bounds_eq_of_isEquitable`
* `\label{khbjegvetgetbtbrtbrt}`, `\label{ljnergvesrgstbtgb}`, `\label{ejnjnkjnkjbkb}`
  (`main.tex:636-654, 689-703`): `NodePartition.avgDegreeMatrix`, `NodePartition.avgCuringRates`,
  `NodePartition.cellAvgVec`, `NodePartition.prevalenceDeviation`,
  `existsUnique_avg_nimfa_trajectory_Ici`,
  `NodePartition.cellAvgVec_isNimfaSolutionOn_of_blockConstant`,
  `avg_nimfa_eq_cellAvgVec_of_blockConstant`

## Formalization notes

None in the results of this module. Note that irreducibility in `\label{theorem:NIMFA_bounds}` and
symmetry/irreducibility (`NimfaAssumption4`) in `\label{theorem:bound_by_equitable}` are not used
in the proofs and are omitted from the Lean hypotheses (essential in Appendix H, since the
lower-bounding matrix $\tilde{B}_{\min}$ of `\label{lemma:beta_lb_beta}` need not be irreducible).
-/

public section

namespace Papers.arxiv_2102_13151

open Set Matrix
open scoped RealInnerProductSpace

/-! ### Section 4 & Appendix G: Kamke–Müller monotone comparison for NIMFA -/

/-- Decreasing curing rates ($\tilde{\delta}_i \le \delta_i$) and increasing infection rates
($\beta_{ij} \le \tilde{\beta}_{ij}$) pointwise increases the NIMFA vector field at any physical
viral state $v \in [0, 1]^N$. -/
theorem nimfaField_le_of_rates {N : ℕ} {δ δ_tilde : Fin N → ℝ}
    {B B_tilde : Matrix (Fin N) (Fin N) ℝ} {v : EuclideanSpace ℝ (Fin N)} {i : Fin N}
    (hv : ∀ j, v j ∈ Icc (0 : ℝ) 1) (hδ : δ_tilde i ≤ δ i) (hB : ∀ j, B i j ≤ B_tilde i j) :
    nimfaField δ B v i ≤ nimfaField δ_tilde B_tilde v i := by
  rw [nimfaField_apply, nimfaField_apply]
  have hvi := hv i
  have h1 : -δ i * v i ≤ -δ_tilde i * v i := by nlinarith [hvi.1]
  have hsum : ∑ j : Fin N, B i j * v j ≤ ∑ j : Fin N, B_tilde i j * v j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hB j) (hv j).1
  have h2 : (1 - v i) * ∑ j : Fin N, B i j * v j ≤
      (1 - v i) * ∑ j : Fin N, B_tilde i j * v j :=
    mul_le_mul_of_nonneg_left hsum (by linarith [hvi.2])
  linarith

/-- Exact difference of the NIMFA vector field at two states $v, \tilde{v}$ sharing the $i$-th
coordinate ($v_i = \tilde{v}_i$):
$\tilde{f}_{\mathrm{NIMFA}, i}(v) - \tilde{f}_{\mathrm{NIMFA}, i}(\tilde{v}) =
\sum_{j=1}^N \tilde{\beta}_{ij}(1 - v_i)(v_j - \tilde{v}_j)$. -/
theorem nimfaField_sub_eq_of_eq_coord {N : ℕ} (δ_tilde : Fin N → ℝ)
    (B_tilde : Matrix (Fin N) (Fin N) ℝ) {v v_tilde : EuclideanSpace ℝ (Fin N)} {i : Fin N}
    (hvi_eq : v i = v_tilde i) :
    nimfaField δ_tilde B_tilde v i - nimfaField δ_tilde B_tilde v_tilde i =
      ∑ j : Fin N, B_tilde i j * (1 - v i) * (v j - v_tilde j) := by
  rw [nimfaField_apply, nimfaField_apply, ← hvi_eq]
  have hsub :
      (1 - v i) * (∑ j : Fin N, B_tilde i j * v j) -
        (1 - v i) * (∑ j : Fin N, B_tilde i j * v_tilde j) =
      ∑ j : Fin N, B_tilde i j * (1 - v i) * (v j - v_tilde j) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Kamke–Müller cooperative condition for NIMFA: if $\tilde{\beta}_{ij} \ge 0$, $v_i \in [0, 1]$,
$v_j \le \tilde{v}_j$ for all $j$, and $v_i = \tilde{v}_i$, then
$\tilde{f}_{\mathrm{NIMFA}, i}(v) \le \tilde{f}_{\mathrm{NIMFA}, i}(\tilde{v})$. -/
theorem nimfaField_le_of_le_of_eq_coord {N : ℕ} (δ_tilde : Fin N → ℝ)
    {B_tilde : Matrix (Fin N) (Fin N) ℝ} {v v_tilde : EuclideanSpace ℝ (Fin N)} {i : Fin N}
    (hB_tilde : ∀ j, 0 ≤ B_tilde i j) (hvi : v i ∈ Icc (0 : ℝ) 1)
    (hle : ∀ j, v j ≤ v_tilde j) (hvi_eq : v i = v_tilde i) :
    nimfaField δ_tilde B_tilde v i ≤ nimfaField δ_tilde B_tilde v_tilde i := by
  rw [← sub_nonpos, nimfaField_sub_eq_of_eq_coord δ_tilde B_tilde hvi_eq]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (hB_tilde j) (by linarith [hvi.2])) (by linarith [hle j])

private theorem pos_part_mul_nimfaField_sub_le {N : ℕ} {δ δ_tilde : Fin N → ℝ}
    {B B_tilde : Matrix (Fin N) (Fin N) ℝ}
    (hδ_tilde : ∀ i, 0 ≤ δ_tilde i) (hδ_le : ∀ i, δ_tilde i ≤ δ i)
    (hB : ∀ i j, 0 ≤ B i j) (hB_le : ∀ i j, B i j ≤ B_tilde i j)
    {u w : EuclideanSpace ℝ (Fin N)}
    (hu : ∀ j, u j ∈ Icc (0 : ℝ) 1) (hw : ∀ j, w j ∈ Icc (0 : ℝ) 1) (i : Fin N) :
    2 * max (u i - w i) 0 * (nimfaField δ B u i - nimfaField δ_tilde B_tilde w i) ≤
      ∑ j : Fin N, 2 * B_tilde i j * max (u i - w i) 0 * max (u j - w j) 0 := by
  have hB_tilde (p q : Fin N) : 0 ≤ B_tilde p q := (hB p q).trans (hB_le p q)
  rcases le_or_gt (u i - w i) 0 with hle | hgt
  · rw [max_eq_right hle]
    simp
  · have hmax_i : max (u i - w i) 0 = u i - w i := max_eq_left hgt.le
    have hrate := nimfaField_le_of_rates hu (hδ_le i) (hB_le i)
    have hdecomp :
        nimfaField δ_tilde B_tilde u i - nimfaField δ_tilde B_tilde w i =
          -δ_tilde i * (u i - w i) - (u i - w i) * (∑ j : Fin N, B_tilde i j * w j) +
            (1 - u i) * ∑ j : Fin N, B_tilde i j * (u j - w j) := by
      rw [nimfaField_apply, nimfaField_apply]
      have hsum_sub :
          (∑ j : Fin N, B_tilde i j * (u j - w j)) =
            (∑ j : Fin N, B_tilde i j * u j) - ∑ j : Fin N, B_tilde i j * w j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_sub]
      ring
    have hw_sum : 0 ≤ ∑ j : Fin N, B_tilde i j * w j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB_tilde i j) (hw j).1
    have hm_sum_le :
        ∑ j : Fin N, B_tilde i j * (u j - w j) ≤
          ∑ j : Fin N, B_tilde i j * max (u j - w j) 0 :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (le_max_left _ _) (hB_tilde i j)
    have hm_sum_nonneg : 0 ≤ ∑ j : Fin N, B_tilde i j * max (u j - w j) 0 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB_tilde i j) (le_max_right _ _)
    have h1_u : 0 ≤ 1 - u i := by linarith [(hu i).2]
    have h1_le : 1 - u i ≤ 1 := by linarith [(hu i).1]
    have hprod_le :
        (1 - u i) * ∑ j : Fin N, B_tilde i j * (u j - w j) ≤
          ∑ j : Fin N, B_tilde i j * max (u j - w j) 0 := by
      calc (1 - u i) * ∑ j : Fin N, B_tilde i j * (u j - w j)
        _ ≤ (1 - u i) * ∑ j : Fin N, B_tilde i j * max (u j - w j) 0 :=
            mul_le_mul_of_nonneg_left hm_sum_le h1_u
        _ ≤ 1 * ∑ j : Fin N, B_tilde i j * max (u j - w j) 0 :=
            mul_le_mul_of_nonneg_right h1_le hm_sum_nonneg
        _ = ∑ j : Fin N, B_tilde i j * max (u j - w j) 0 := one_mul _
    have hdiff_le :
        nimfaField δ B u i - nimfaField δ_tilde B_tilde w i ≤
          ∑ j : Fin N, B_tilde i j * max (u j - w j) 0 := by
      have hneg1 : -δ_tilde i * (u i - w i) ≤ 0 := by nlinarith [hδ_tilde i]
      have hneg2 : -(u i - w i) * (∑ j : Fin N, B_tilde i j * w j) ≤ 0 := by nlinarith
      linarith
    have h2m_nonneg : 0 ≤ 2 * max (u i - w i) 0 := by positivity
    calc 2 * max (u i - w i) 0 * (nimfaField δ B u i - nimfaField δ_tilde B_tilde w i)
      _ ≤ 2 * max (u i - w i) 0 * ∑ j : Fin N, B_tilde i j * max (u j - w j) 0 :=
          mul_le_mul_of_nonneg_left hdiff_le h2m_nonneg
      _ = ∑ j : Fin N, 2 * B_tilde i j * max (u i - w i) 0 * max (u j - w j) 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Monotone comparison of NIMFA trajectories on a compact interval $[a, b]$: if
$0 \le \tilde{\delta}_i \le \delta_i$, $0 \le \beta_{ij} \le \tilde{\beta}_{ij}$,
$v(a), \tilde{v}(a) \in [0, 1]^N$, and $v(a) \le \tilde{v}(a)$ entrywise, then
$v(t) \le \tilde{v}(t)$ entrywise for all $t \in [a, b]$. -/
theorem nimfa_monotone_comparison_Ioo {N : ℕ} {δ δ_tilde : Fin N → ℝ}
    {B B_tilde : Matrix (Fin N) (Fin N) ℝ}
    (hδ_tilde : ∀ i, 0 ≤ δ_tilde i) (hδ_le : ∀ i, δ_tilde i ≤ δ i)
    (hB : ∀ i j, 0 ≤ B i j) (hB_le : ∀ i j, B i j ≤ B_tilde i j)
    {v v_tilde : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ}
    (hv_cont : ContinuousOn v (Icc a b)) (hv_tilde_cont : ContinuousOn v_tilde (Icc a b))
    (hv_deriv : ∀ t ∈ Ioo a b, HasDerivAt v (nimfaField δ B (v t)) t)
    (hv_tilde_deriv : ∀ t ∈ Ioo a b, HasDerivAt v_tilde (nimfaField δ_tilde B_tilde (v_tilde t)) t)
    (hva : ∀ i, v a i ∈ Icc (0 : ℝ) 1) (hv_tilde_a : ∀ i, v_tilde a i ∈ Icc (0 : ℝ) 1)
    (hle_a : ∀ i, v a i ≤ v_tilde a i) :
    ∀ t ∈ Icc a b, ∀ i : Fin N, v t i ≤ v_tilde t i := by
  have hδ (i : Fin N) : 0 ≤ δ i := (hδ_tilde i).trans (hδ_le i)
  have hB_tilde (i j : Fin N) : 0 ≤ B_tilde i j := (hB i j).trans (hB_le i j)
  have hv_mem := mem_Icc_of_isNimfaSolution_Ioo hδ hB hv_cont hv_deriv hva
  have hv_tilde_mem :=
    mem_Icc_of_isNimfaSolution_Ioo hδ_tilde hB_tilde hv_tilde_cont hv_tilde_deriv hv_tilde_a
  let E : ℝ → ℝ := fun t ↦ ∑ i : Fin N, max (v t i - v_tilde t i) 0 ^ 2
  have hE_cont : ContinuousOn E (Icc a b) := by
    have hsum : ∀ s : Finset (Fin N),
        ContinuousOn (fun t ↦ ∑ i ∈ s, max (v t i - v_tilde t i) 0 ^ 2) (Icc a b) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using continuousOn_const
      | cons i s hi ih =>
        simp only [Finset.sum_cons]
        have hdiff_i : ContinuousOn (fun t ↦ v t i - v_tilde t i) (Icc a b) :=
          ((EuclideanSpace.proj i).continuous.comp_continuousOn hv_cont).sub
            ((EuclideanSpace.proj i).continuous.comp_continuousOn hv_tilde_cont)
        exact (((continuous_id.max continuous_const).pow 2).comp_continuousOn hdiff_i).add ih
    exact hsum Finset.univ
  have hE_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt E (∑ i : Fin N, 2 * max (v t i - v_tilde t i) 0 *
        (nimfaField δ B (v t) i - nimfaField δ_tilde B_tilde (v_tilde t) i)) t := by
    intro t ht
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hsub_t : HasDerivAt (fun s ↦ v s i - v_tilde s i)
        (nimfaField δ B (v t) i - nimfaField δ_tilde B_tilde (v_tilde t) i) t := by
      have hv_i : HasDerivAt (fun s ↦ v s i) (nimfaField δ B (v t) i) t := by
        change HasDerivAt (EuclideanSpace.proj i ∘ v)
          (EuclideanSpace.proj i (nimfaField δ B (v t))) t
        exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t (hv_deriv t ht)
      have hvt_i : HasDerivAt (fun s ↦ v_tilde s i)
          (nimfaField δ_tilde B_tilde (v_tilde t) i) t := by
        change HasDerivAt (EuclideanSpace.proj i ∘ v_tilde)
          (EuclideanSpace.proj i (nimfaField δ_tilde B_tilde (v_tilde t))) t
        exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t (hv_tilde_deriv t ht)
      exact hv_i.sub hvt_i
    exact (hasDerivAt_max_zero_sq (v t i - v_tilde t i)).comp t hsub_t
  have hE_a : E a = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [max_eq_right (sub_nonpos.mpr (hle_a i)), zero_pow (by decide)]
  let C : ℝ := ∑ i : Fin N, ∑ j : Fin N, 2 * B_tilde i j
  have hE_ineq : ∀ t ∈ Ioo a b, deriv E t ≤ C * E t := by
    intro t ht
    have ht_Icc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    rw [(hE_deriv t ht).deriv]
    let m : Fin N → ℝ := fun j ↦ max (v t j - v_tilde t j) 0
    have hm_sq_le (j : Fin N) : m j ^ 2 ≤ E t :=
      Finset.single_le_sum (f := fun k ↦ m k ^ 2) (fun k _ ↦ sq_nonneg (m k)) (Finset.mem_univ j)
    calc ∑ i : Fin N, 2 * m i *
            (nimfaField δ B (v t) i - nimfaField δ_tilde B_tilde (v_tilde t) i)
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, 2 * B_tilde i j * m i * m j :=
          Finset.sum_le_sum fun i _ ↦
            pos_part_mul_nimfaField_sub_le hδ_tilde hδ_le hB hB_le
              (hv_mem t ht_Icc) (hv_tilde_mem t ht_Icc) i
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, (2 * B_tilde i j) * E t := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have h2ij : m i * m j ≤ E t := by
            nlinarith [sq_nonneg (m i - m j), hm_sq_le i, hm_sq_le j]
          have hB2 : 0 ≤ 2 * B_tilde i j := by linarith [hB_tilde i j]
          calc 2 * B_tilde i j * m i * m j
            _ = (2 * B_tilde i j) * (m i * m j) := by ring
            _ ≤ (2 * B_tilde i j) * E t := mul_le_mul_of_nonneg_left h2ij hB2
      _ = C * E t := by
          simp only [C, ← Finset.sum_mul]
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun t ht ↦ (hE_deriv t ht).differentiableAt) hE_a
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hE_ineq
  intro t ht i
  have hsq_le : max (v t i - v_tilde t i) 0 ^ 2 ≤ E t :=
    Finset.single_le_sum (f := fun k ↦ max (v t k - v_tilde t k) 0 ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hmax_zero : max (v t i - v_tilde t i) 0 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (hsq_le.trans_eq (hE_zero ht)) (sq_nonneg _))
  have hsub_nonpos : v t i - v_tilde t i ≤ 0 := by
    calc v t i - v_tilde t i ≤ max (v t i - v_tilde t i) 0 := le_max_left _ _
      _ = 0 := hmax_zero
  linarith

/-- Monotone comparison of NIMFA trajectories on $[a, \infty)$: if
$0 \le \tilde{\delta}_i \le \delta_i$, $0 \le \beta_{ij} \le \tilde{\beta}_{ij}$,
$v(a), \tilde{v}(a) \in [0, 1]^N$, and $v(a) \le \tilde{v}(a)$ entrywise, then
$v(t) \le \tilde{v}(t)$ entrywise for all $t \ge a$. -/
theorem nimfa_monotone_comparison_Ici {N : ℕ} {δ δ_tilde : Fin N → ℝ}
    {B B_tilde : Matrix (Fin N) (Fin N) ℝ}
    (hδ_tilde : ∀ i, 0 ≤ δ_tilde i) (hδ_le : ∀ i, δ_tilde i ≤ δ i)
    (hB : ∀ i j, 0 ≤ B i j) (hB_le : ∀ i j, B i j ≤ B_tilde i j)
    {v v_tilde : ℝ → EuclideanSpace ℝ (Fin N)} {a : ℝ}
    (hv : IsNimfaSolutionOn δ B v (Ici a))
    (hv_tilde : IsNimfaSolutionOn δ_tilde B_tilde v_tilde (Ici a))
    (hva : ∀ i, v a i ∈ Icc (0 : ℝ) 1) (hv_tilde_a : ∀ i, v_tilde a i ∈ Icc (0 : ℝ) 1)
    (hle_a : ∀ i, v a i ≤ v_tilde a i) :
    ∀ t ∈ Ici a, ∀ i : Fin N, v t i ≤ v_tilde t i := by
  intro t (ht : a ≤ t) i
  exact nimfa_monotone_comparison_Ioo hδ_tilde hδ_le hB hB_le
    (hv.continuousOn.mono Icc_subset_Ici_self)
    (hv_tilde.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs ↦ hv.hasDerivAt_Ioi hs.1)
    (fun s hs ↦ hv_tilde.hasDerivAt_Ioi hs.1)
    hva hv_tilde_a hle_a t ⟨ht, le_rfl⟩ i

/-! ### Partition degree/curing extrema and equitable bounding matrices -/

namespace NodePartition

variable {N r : ℕ}

/-- The $r \times r$ minimum inter-cell degree matrix $B_{\min}$ of a partition $\pi$, with entries
$(B_{\min})_{pl} = d_{\min, pl} =
\min_{i \in \mathcal{N}_p} \sum_{k \in \mathcal{N}_l} \beta_{ik}$. -/
noncomputable def minDegreeMatrix (π : NodePartition N r)
    (B : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  fun p l ↦ (π.cell p).inf' (π.cell_nonempty p) (fun i ↦ ∑ k ∈ π.cell l, B i k)

theorem minDegreeMatrix_def (π : NodePartition N r) (B : Matrix (Fin N) (Fin N) ℝ) :
    π.minDegreeMatrix B =
      fun p l ↦ (π.cell p).inf' (π.cell_nonempty p) (fun i ↦ ∑ k ∈ π.cell l, B i k) := by
  rfl

@[simp, grind =]
theorem minDegreeMatrix_apply (π : NodePartition N r) (B : Matrix (Fin N) (Fin N) ℝ)
    (p l : Fin r) :
    π.minDegreeMatrix B p l =
      (π.cell p).inf' (π.cell_nonempty p) (fun i ↦ ∑ k ∈ π.cell l, B i k) := by
  rfl

/-- The $r \times r$ maximum inter-cell degree matrix $B_{\max}$ of a partition $\pi$, with entries
$(B_{\max})_{pl} = d_{\max, pl} =
\max_{i \in \mathcal{N}_p} \sum_{k \in \mathcal{N}_l} \beta_{ik}$. -/
noncomputable def maxDegreeMatrix (π : NodePartition N r)
    (B : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  fun p l ↦ (π.cell p).sup' (π.cell_nonempty p) (fun i ↦ ∑ k ∈ π.cell l, B i k)

theorem maxDegreeMatrix_def (π : NodePartition N r) (B : Matrix (Fin N) (Fin N) ℝ) :
    π.maxDegreeMatrix B =
      fun p l ↦ (π.cell p).sup' (π.cell_nonempty p) (fun i ↦ ∑ k ∈ π.cell l, B i k) := by
  rfl

@[simp, grind =]
theorem maxDegreeMatrix_apply (π : NodePartition N r) (B : Matrix (Fin N) (Fin N) ℝ)
    (p l : Fin r) :
    π.maxDegreeMatrix B p l =
      (π.cell p).sup' (π.cell_nonempty p) (fun i ↦ ∑ k ∈ π.cell l, B i k) := by
  rfl

/-- The minimum curing rate vector $\delta_{\min} \in \mathbb{R}^r$ of a partition $\pi$, with
entries $\delta_{\min, l} = \min_{i \in \mathcal{N}_l} \delta_i$. -/
noncomputable def minCuringRates (π : NodePartition N r) (δ : Fin N → ℝ) : Fin r → ℝ :=
  fun l ↦ (π.cell l).inf' (π.cell_nonempty l) δ

theorem minCuringRates_def (π : NodePartition N r) (δ : Fin N → ℝ) :
    π.minCuringRates δ = fun l ↦ (π.cell l).inf' (π.cell_nonempty l) δ := by
  rfl

@[simp, grind =]
theorem minCuringRates_apply (π : NodePartition N r) (δ : Fin N → ℝ) (l : Fin r) :
    π.minCuringRates δ l = (π.cell l).inf' (π.cell_nonempty l) δ := by
  rfl

/-- The maximum curing rate vector $\delta_{\max} \in \mathbb{R}^r$ of a partition $\pi$, with
entries $\delta_{\max, l} = \max_{i \in \mathcal{N}_l} \delta_i$. -/
noncomputable def maxCuringRates (π : NodePartition N r) (δ : Fin N → ℝ) : Fin r → ℝ :=
  fun l ↦ (π.cell l).sup' (π.cell_nonempty l) δ

theorem maxCuringRates_def (π : NodePartition N r) (δ : Fin N → ℝ) :
    π.maxCuringRates δ = fun l ↦ (π.cell l).sup' (π.cell_nonempty l) δ := by
  rfl

@[simp, grind =]
theorem maxCuringRates_apply (π : NodePartition N r) (δ : Fin N → ℝ) (l : Fin r) :
    π.maxCuringRates δ l = (π.cell l).sup' (π.cell_nonempty l) δ := by
  rfl

/-- The cellwise minimum reduced viral state vector $v_{\mathrm{lb}} \in \mathbb{R}^r$, with
entries $(v_{\mathrm{lb}})_l = \min_{i \in \mathcal{N}_l} v_i$. -/
noncomputable def minStateVec (π : NodePartition N r)
    (v : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun l ↦ (π.cell l).inf' (π.cell_nonempty l) v)

theorem minStateVec_def (π : NodePartition N r) (v : EuclideanSpace ℝ (Fin N)) :
    π.minStateVec v = WithLp.toLp 2 (fun l ↦ (π.cell l).inf' (π.cell_nonempty l) v) := by
  rfl

@[simp, grind =]
theorem minStateVec_apply (π : NodePartition N r) (v : EuclideanSpace ℝ (Fin N)) (l : Fin r) :
    π.minStateVec v l = (π.cell l).inf' (π.cell_nonempty l) v := by
  rfl

/-- The cellwise maximum reduced viral state vector $v_{\mathrm{ub}} \in \mathbb{R}^r$, with
entries $(v_{\mathrm{ub}})_l = \max_{i \in \mathcal{N}_l} v_i$. -/
noncomputable def maxStateVec (π : NodePartition N r)
    (v : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun l ↦ (π.cell l).sup' (π.cell_nonempty l) v)

theorem maxStateVec_def (π : NodePartition N r) (v : EuclideanSpace ℝ (Fin N)) :
    π.maxStateVec v = WithLp.toLp 2 (fun l ↦ (π.cell l).sup' (π.cell_nonempty l) v) := by
  rfl

@[simp, grind =]
theorem maxStateVec_apply (π : NodePartition N r) (v : EuclideanSpace ℝ (Fin N)) (l : Fin r) :
    π.maxStateVec v l = (π.cell l).sup' (π.cell_nonempty l) v := by
  rfl

/-- For every node $i \in \mathcal{N}_p$,
$d_{\min, pl} \le \sum_{k \in \mathcal{N}_l} \beta_{ik}$. -/
theorem minDegreeMatrix_le_sum (π : NodePartition N r) (B : Matrix (Fin N) (Fin N) ℝ)
    {p l : Fin r} {i : Fin N} (hi : i ∈ π.cell p) :
    π.minDegreeMatrix B p l ≤ ∑ k ∈ π.cell l, B i k :=
  Finset.inf'_le (fun j ↦ ∑ k ∈ π.cell l, B j k) hi

/-- For every node $i \in \mathcal{N}_p$,
$\sum_{k \in \mathcal{N}_l} \beta_{ik} \le d_{\max, pl}$. -/
theorem sum_le_maxDegreeMatrix (π : NodePartition N r) (B : Matrix (Fin N) (Fin N) ℝ)
    {p l : Fin r} {i : Fin N} (hi : i ∈ π.cell p) :
    ∑ k ∈ π.cell l, B i k ≤ π.maxDegreeMatrix B p l :=
  Finset.le_sup' (fun j ↦ ∑ k ∈ π.cell l, B j k) hi

/-- Entrywise inequality $d_{\min, pl} \le d_{\max, pl}$ between minimum and maximum inter-cell
degrees. -/
theorem minDegreeMatrix_le_maxDegreeMatrix (π : NodePartition N r)
    (B : Matrix (Fin N) (Fin N) ℝ) (p l : Fin r) :
    π.minDegreeMatrix B p l ≤ π.maxDegreeMatrix B p l :=
  (π.minDegreeMatrix_le_sum B (π.rep_mem_cell p)).trans
    (π.sum_le_maxDegreeMatrix B (π.rep_mem_cell p))

/-- Nonnegativity of $B_{\min}$ when $B$ has nonnegative entries. -/
theorem minDegreeMatrix_nonneg (π : NodePartition N r) {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (p l : Fin r) :
    0 ≤ π.minDegreeMatrix B p l :=
  Finset.le_inf' _ _ fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hB i k

/-- Nonnegativity of $B_{\max}$ when $B$ has nonnegative entries. -/
theorem maxDegreeMatrix_nonneg (π : NodePartition N r) {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (p l : Fin r) :
    0 ≤ π.maxDegreeMatrix B p l :=
  (π.minDegreeMatrix_nonneg hB p l).trans (π.minDegreeMatrix_le_maxDegreeMatrix B p l)

/-- For every node $i \in \mathcal{N}_l$, $\delta_{\min, l} \le \delta_i$. -/
theorem minCuringRates_le (π : NodePartition N r) (δ : Fin N → ℝ)
    {l : Fin r} {i : Fin N} (hi : i ∈ π.cell l) :
    π.minCuringRates δ l ≤ δ i :=
  Finset.inf'_le δ hi

/-- For every node $i \in \mathcal{N}_l$, $\delta_i \le \delta_{\max, l}$. -/
theorem le_maxCuringRates (π : NodePartition N r) (δ : Fin N → ℝ)
    {l : Fin r} {i : Fin N} (hi : i ∈ π.cell l) :
    δ i ≤ π.maxCuringRates δ l :=
  Finset.le_sup' δ hi

/-- Cellwise inequality $\delta_{\min, l} \le \delta_{\max, l}$. -/
theorem minCuringRates_le_maxCuringRates (π : NodePartition N r) (δ : Fin N → ℝ) (l : Fin r) :
    π.minCuringRates δ l ≤ π.maxCuringRates δ l :=
  (π.minCuringRates_le δ (π.rep_mem_cell l)).trans (π.le_maxCuringRates δ (π.rep_mem_cell l))

/-- Strict positivity of $\delta_{\min}$ when all curing rates $\delta_i$ are strictly positive. -/
theorem minCuringRates_pos (π : NodePartition N r) {δ : Fin N → ℝ}
    (hδ : ∀ i, 0 < δ i) (l : Fin r) :
    0 < π.minCuringRates δ l :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ i

/-- Strict positivity of $\delta_{\max}$ when all curing rates $\delta_i$ are strictly positive. -/
theorem maxCuringRates_pos (π : NodePartition N r) {δ : Fin N → ℝ}
    (hδ : ∀ i, 0 < δ i) (l : Fin r) :
    0 < π.maxCuringRates δ l :=
  (π.minCuringRates_pos hδ l).trans_le (π.minCuringRates_le_maxCuringRates δ l)

/-- Nonnegativity of $\delta_{\min}$ when all curing rates $\delta_i$ are nonnegative. -/
theorem minCuringRates_nonneg (π : NodePartition N r) {δ : Fin N → ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (l : Fin r) :
    0 ≤ π.minCuringRates δ l :=
  Finset.le_inf' _ _ fun i _ ↦ hδ i

/-- Nonnegativity of $\delta_{\max}$ when all curing rates $\delta_i$ are nonnegative. -/
theorem maxCuringRates_nonneg (π : NodePartition N r) {δ : Fin N → ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (l : Fin r) :
    0 ≤ π.maxCuringRates δ l :=
  (π.minCuringRates_nonneg hδ l).trans (π.minCuringRates_le_maxCuringRates δ l)

/-- When $\pi$ is an equitable partition of $B$, $B_{\min} = B^\pi$. -/
theorem minDegreeMatrix_eq_quotientMatrix_of_isEquitable {π : NodePartition N r}
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : π.IsEquitable B) :
    π.minDegreeMatrix B = π.quotientMatrix B := by
  ext p l
  refine le_antisymm ?_ ?_
  · rw [quotientMatrix_apply]
    exact π.minDegreeMatrix_le_sum B (π.rep_mem_cell p)
  · exact Finset.le_inf' _ _ fun i hi ↦ (π.sum_cell_eq_quotientMatrix hB hi).ge

/-- When $\pi$ is an equitable partition of $B$, $B_{\max} = B^\pi$. -/
theorem maxDegreeMatrix_eq_quotientMatrix_of_isEquitable {π : NodePartition N r}
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : π.IsEquitable B) :
    π.maxDegreeMatrix B = π.quotientMatrix B := by
  ext p l
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le _ _ fun i hi ↦ (π.sum_cell_eq_quotientMatrix hB hi).le
  · rw [quotientMatrix_apply]
    exact π.sum_le_maxDegreeMatrix B (π.rep_mem_cell p)

/-- When $\delta$ is constant on each cell of $\pi$, $\delta_{\min}$ equals the reduced curing
rate vector along any cell representatives. -/
theorem minCuringRates_eq_reducedCuringRates_of_isCellConstantVec {π : NodePartition N r}
    {δ : Fin N → ℝ} (hδ : π.IsCellConstantVec δ) {rep : Fin r → Fin N}
    (hrep : ∀ l, rep l ∈ π.cell l) :
    π.minCuringRates δ = reducedCuringRates rep δ := by
  ext l
  rw [reducedCuringRates_apply]
  refine le_antisymm (π.minCuringRates_le δ (hrep l)) ?_
  exact Finset.le_inf' _ _ fun i hi ↦ ((π.isCellConstantVec_iff δ).mp hδ l (rep l) (hrep l) i hi).le

/-- When $\delta$ is constant on each cell of $\pi$, $\delta_{\max}$ equals the reduced curing
rate vector along any cell representatives. -/
theorem maxCuringRates_eq_reducedCuringRates_of_isCellConstantVec {π : NodePartition N r}
    {δ : Fin N → ℝ} (hδ : π.IsCellConstantVec δ) {rep : Fin r → Fin N}
    (hrep : ∀ l, rep l ∈ π.cell l) :
    π.maxCuringRates δ = reducedCuringRates rep δ := by
  ext l
  rw [reducedCuringRates_apply]
  refine le_antisymm ?_ (π.le_maxCuringRates δ (hrep l))
  exact Finset.sup'_le _ _ fun i hi ↦ ((π.isCellConstantVec_iff δ).mp hδ l i hi (rep l) (hrep l)).le

/-- Cellwise bounds $\min_{j \in \mathcal{N}_l} v_j \le v_i \le \max_{j \in \mathcal{N}_l} v_j$
for every node $i \in \mathcal{N}_l$. -/
theorem minStateVec_le_and_le_maxStateVec (π : NodePartition N r)
    (v : EuclideanSpace ℝ (Fin N)) {l : Fin r} {i : Fin N} (hi : i ∈ π.cell l) :
    π.minStateVec v l ≤ v i ∧ v i ≤ π.maxStateVec v l :=
  ⟨Finset.inf'_le v hi, Finset.le_sup' v hi⟩

/-- If $v \in [0, 1]^N$, then `π.minStateVec v` and `π.maxStateVec v` lie in $[0, 1]^r$. -/
theorem minStateVec_mem_Icc_and_maxStateVec_mem_Icc (π : NodePartition N r)
    {v : EuclideanSpace ℝ (Fin N)} (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) (l : Fin r) :
    π.minStateVec v l ∈ Icc (0 : ℝ) 1 ∧ π.maxStateVec v l ∈ Icc (0 : ℝ) 1 := by
  rw [minStateVec_apply, maxStateVec_apply]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact Finset.le_inf' (π.cell_nonempty l) v fun i _ ↦ (hv i).1
  · exact (Finset.inf'_le v (π.rep_mem_cell l)).trans (hv (π.rep l)).2
  · exact (hv (π.rep l)).1.trans (Finset.le_sup' v (π.rep_mem_cell l))
  · exact Finset.sup'_le (π.cell_nonempty l) v fun i _ ↦ (hv i).2

/-- On a cell-constant state $v$, both `minStateVec` and `maxStateVec` agree with `reducedVec`. -/
theorem minStateVec_and_maxStateVec_eq_of_isCellConstantVec {π : NodePartition N r}
    {v : EuclideanSpace ℝ (Fin N)} (hv : π.IsCellConstantVec v)
    {rep : Fin r → Fin N} (hrep : ∀ l, rep l ∈ π.cell l) :
    π.minStateVec v = reducedVec rep v ∧ π.maxStateVec v = reducedVec rep v := by
  constructor <;> ext l <;> rw [reducedVec_apply]
  · rw [minStateVec_apply]
    refine le_antisymm (Finset.inf'_le v (hrep l)) ?_
    exact Finset.le_inf' (π.cell_nonempty l) v fun i hi ↦
      ((π.isCellConstantVec_iff v).mp hv l (rep l) (hrep l) i hi).le
  · rw [maxStateVec_apply]
    refine le_antisymm ?_ (Finset.le_sup' v (hrep l))
    exact Finset.sup'_le (π.cell_nonempty l) v fun i hi ↦
      ((π.isCellConstantVec_iff v).mp hv l i hi (rep l) (hrep l)).le

/-- Existence of a nonnegative lower-bounding infection rate matrix $\tilde{B}_{\min} \le B$ for
any partition $\pi$ and nonnegative matrix $B$, satisfying
$\sum_{j \in \mathcal{N}_l} (\tilde{B}_{\min})_{ij} = d_{\min, pl}$ for all $i \in \mathcal{N}_p$
(hence $\pi$ is an equitable partition of $\tilde{B}_{\min}$ with quotient $B_{\min}$). -/
theorem exists_equitable_lower_matrix (π : NodePartition N r) {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) :
    ∃ B_lb : Matrix (Fin N) (Fin N) ℝ,
      (∀ i j, 0 ≤ B_lb i j) ∧ (∀ i j, B_lb i j ≤ B i j) ∧
        (∀ p l : Fin r, ∀ i ∈ π.cell p, ∑ j ∈ π.cell l, B_lb i j = π.minDegreeMatrix B p l) ∧
        π.IsEquitable B_lb ∧ π.quotientMatrix B_lb = π.minDegreeMatrix B := by
  let B_lb : Matrix (Fin N) (Fin N) ℝ := fun i j ↦
    let s := ∑ k ∈ π.cell (π.cellOf j), B i k
    if s = 0 then 0 else (π.minDegreeMatrix B (π.cellOf i) (π.cellOf j) / s) * B i j
  have hcell : ∀ p l : Fin r, ∀ i ∈ π.cell p,
      ∑ j ∈ π.cell l, B_lb i j = π.minDegreeMatrix B p l := by
    intro p l i hi
    have hip : π.cellOf i = p := π.cellOf_eq_of_mem hi
    let s := ∑ k ∈ π.cell l, B i k
    have hcongr : ∑ j ∈ π.cell l, B_lb i j =
        ∑ j ∈ π.cell l, if s = 0 then 0 else (π.minDegreeMatrix B p l / s) * B i j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [B_lb, hip, π.cellOf_eq_of_mem hj, s]
    rw [hcongr]
    by_cases hs : s = 0
    · simp only [hs, ↓reduceIte, Finset.sum_const_zero]
      exact (le_antisymm
        ((π.minDegreeMatrix_le_sum B hi).trans_eq hs) (π.minDegreeMatrix_nonneg hB p l)).symm
    · simp only [hs, ↓reduceIte, ← Finset.mul_sum]
      exact div_mul_cancel₀ _ hs
  refine ⟨B_lb, ?_, ?_, hcell, ?_, ?_⟩
  · intro i j
    dsimp only [B_lb]
    split_ifs with hs
    · exact le_rfl
    · have hs_nonneg : 0 ≤ ∑ k ∈ π.cell (π.cellOf j), B i k :=
        Finset.sum_nonneg fun k _ ↦ hB i k
      have hd_nonneg := π.minDegreeMatrix_nonneg hB (π.cellOf i) (π.cellOf j)
      exact mul_nonneg (div_nonneg hd_nonneg hs_nonneg) (hB i j)
  · intro i j
    dsimp only [B_lb]
    split_ifs with hs
    · exact hB i j
    · have hs_nonneg : 0 ≤ ∑ k ∈ π.cell (π.cellOf j), B i k :=
        Finset.sum_nonneg fun k _ ↦ hB i k
      have hs_pos : 0 < ∑ k ∈ π.cell (π.cellOf j), B i k :=
        lt_of_le_of_ne hs_nonneg (Ne.symm hs)
      have hd_le := π.minDegreeMatrix_le_sum B (l := π.cellOf j) (π.cellOf_mem i)
      have hdiv_le : π.minDegreeMatrix B (π.cellOf i) (π.cellOf j) /
          (∑ k ∈ π.cell (π.cellOf j), B i k) ≤ 1 := (div_le_one hs_pos).mpr hd_le
      calc (π.minDegreeMatrix B (π.cellOf i) (π.cellOf j) /
              ∑ k ∈ π.cell (π.cellOf j), B i k) * B i j
        _ ≤ 1 * B i j := mul_le_mul_of_nonneg_right hdiv_le (hB i j)
        _ = B i j := one_mul _
  · rw [isEquitable_iff]
    intro p l i hi j hj
    rw [hcell p l i hi, hcell p l j hj]
  · ext p l
    rw [quotientMatrix_apply, hcell p l (π.rep p) (π.rep_mem_cell p)]

/-- Existence of a nonnegative upper-bounding infection rate matrix $\tilde{B}_{\max} \ge B$ for
any partition $\pi$ and nonnegative matrix $B$, satisfying
$\sum_{j \in \mathcal{N}_l} (\tilde{B}_{\max})_{ij} = d_{\max, pl}$ for all $i \in \mathcal{N}_p$
(hence $\pi$ is an equitable partition of $\tilde{B}_{\max}$ with quotient $B_{\max}$). -/
theorem exists_equitable_upper_matrix (π : NodePartition N r) {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) :
    ∃ B_ub : Matrix (Fin N) (Fin N) ℝ,
      (∀ i j, 0 ≤ B_ub i j) ∧ (∀ i j, B i j ≤ B_ub i j) ∧
        (∀ p l : Fin r, ∀ i ∈ π.cell p, ∑ j ∈ π.cell l, B_ub i j = π.maxDegreeMatrix B p l) ∧
        π.IsEquitable B_ub ∧ π.quotientMatrix B_ub = π.maxDegreeMatrix B := by
  let B_ub : Matrix (Fin N) (Fin N) ℝ := fun i j ↦
    B i j + if j = π.rep (π.cellOf j) then
      π.maxDegreeMatrix B (π.cellOf i) (π.cellOf j) - ∑ k ∈ π.cell (π.cellOf j), B i k
    else 0
  have hle : ∀ i j, B i j ≤ B_ub i j := by
    intro i j
    dsimp only [B_ub]
    split_ifs
    · have hmax := π.sum_le_maxDegreeMatrix B (l := π.cellOf j) (π.cellOf_mem i)
      linarith
    · linarith
  have hcell : ∀ p l : Fin r, ∀ i ∈ π.cell p,
      ∑ j ∈ π.cell l, B_ub i j = π.maxDegreeMatrix B p l := by
    intro p l i hi
    have hip : π.cellOf i = p := π.cellOf_eq_of_mem hi
    have hcongr : ∑ j ∈ π.cell l, B_ub i j =
        (∑ j ∈ π.cell l, B i j) +
          ∑ j ∈ π.cell l,
            if j = π.rep l then π.maxDegreeMatrix B p l - ∑ k ∈ π.cell l, B i k else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [B_ub, hip, π.cellOf_eq_of_mem hj]
    rw [hcongr, Finset.sum_ite_eq' (π.cell l) (π.rep l)]
    simp only [π.rep_mem_cell l, ↓reduceIte]
    ring
  refine ⟨B_ub, fun i j ↦ (hB i j).trans (hle i j), hle, hcell, ?_, ?_⟩
  · rw [isEquitable_iff]
    intro p l i hi j hj
    rw [hcell p l i hi, hcell p l j hj]
  · ext p l
    rw [quotientMatrix_apply, hcell p l (π.rep p) (π.rep_mem_cell p)]

end NodePartition

/-! ### Reduced $r$-dimensional NIMFA trajectory bounds (Section 4 & Appendix H) -/

/-- Reduced $r$-dimensional upper and lower NIMFA bounds for an arbitrary node partition $\pi$:
under `NimfaAssumption3 δ B` (note that symmetry and irreducibility of $B$ in `NimfaAssumption4 B`
are not required), if $v(t)$ solves the $N$-dimensional NIMFA system on $[0, \infty)$ with
$v(0) \in [0, 1]^N$, $v_{\mathrm{lb}}(t)$ solves the $r$-dimensional NIMFA system with
$(\delta_{\max}, B_{\min})$, $v_{\mathrm{ub}}(t)$ solves the $r$-dimensional NIMFA system with
$(\delta_{\min}, B_{\max})$, and $v_{\mathrm{lb}, l}(0) \le v_i(0) \le v_{\mathrm{ub}, l}(0)$ for
all $i \in \mathcal{N}_l$, then $v_{\mathrm{lb}, l}(t) \le v_i(t) \le v_{\mathrm{ub}, l}(t)$ for
all $t \ge 0$ and all $i \in \mathcal{N}_l$. -/
theorem equitable_partition_nimfa_bounds {N r : ℕ} (π : NodePartition N r)
    {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ} (h3 : NimfaAssumption3 δ B)
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {v_lb v_ub : ℝ → EuclideanSpace ℝ (Fin r)}
    (hv : IsNimfaSolutionOn δ B v (Ici 0))
    (hv_lb : IsNimfaSolutionOn (π.maxCuringRates δ) (π.minDegreeMatrix B) v_lb (Ici 0))
    (hv_ub : IsNimfaSolutionOn (π.minCuringRates δ) (π.maxDegreeMatrix B) v_ub (Ici 0))
    (hv0 : ∀ i, v 0 i ∈ Icc (0 : ℝ) 1)
    (hv_lb0 : ∀ l, v_lb 0 l ∈ Icc (0 : ℝ) 1)
    (hv_ub0 : ∀ l, v_ub 0 l ∈ Icc (0 : ℝ) 1)
    (hinit : ∀ l : Fin r, ∀ i ∈ π.cell l, v_lb 0 l ≤ v 0 i ∧ v 0 i ≤ v_ub 0 l) :
    ∀ t ∈ Ici (0 : ℝ), ∀ l : Fin r, ∀ i ∈ π.cell l,
      v_lb t l ≤ v t i ∧ v t i ≤ v_ub t l := by
  obtain ⟨hδ_pos, hB_nonneg⟩ := (nimfaAssumption3_iff δ B).mp h3
  have hδ_nonneg (i : Fin N) : 0 ≤ δ i := (hδ_pos i).le
  obtain ⟨B_lb, hB_lb_nonneg, hB_lb_le, -, hB_lb_eq, hB_lb_quot⟩ :=
    π.exists_equitable_lower_matrix hB_nonneg
  obtain ⟨B_ub, -, hB_ub_ge, -, hB_ub_eq, hB_ub_quot⟩ :=
    π.exists_equitable_upper_matrix hB_nonneg
  let δ_max_lift : Fin N → ℝ := fun i ↦ π.maxCuringRates δ (π.cellOf i)
  have hδ_max_const : π.IsCellConstantVec δ_max_lift := by
    rw [NodePartition.isCellConstantVec_iff]
    intro l i hi j hj
    simp [δ_max_lift, π.cellOf_eq_of_mem hi, π.cellOf_eq_of_mem hj]
  have hδ_max_red : reducedCuringRates π.rep δ_max_lift = π.maxCuringRates δ := by
    ext l; simp [δ_max_lift]
  have hv_lb_lift : IsNimfaSolutionOn δ_max_lift B_lb (fun τ ↦ π.liftVec (v_lb τ)) (Ici 0) := by
    refine π.liftVec_isNimfaSolutionOn_of_reduced hB_lb_eq hδ_max_const π.rep_mem_cell ?_
    rwa [hδ_max_red, hB_lb_quot]
  have hcmp_lb := nimfa_monotone_comparison_Ici hδ_nonneg
    (fun i ↦ π.le_maxCuringRates δ (π.cellOf_mem i)) hB_lb_nonneg hB_lb_le hv_lb_lift hv
    (fun i ↦ by rw [π.liftVec_apply]; exact hv_lb0 (π.cellOf i)) hv0
    (fun i ↦ by rw [π.liftVec_apply]; exact (hinit (π.cellOf i) i (π.cellOf_mem i)).1)
  let δ_min_lift : Fin N → ℝ := fun i ↦ π.minCuringRates δ (π.cellOf i)
  have hδ_min_const : π.IsCellConstantVec δ_min_lift := by
    rw [NodePartition.isCellConstantVec_iff]
    intro l i hi j hj
    simp [δ_min_lift, π.cellOf_eq_of_mem hi, π.cellOf_eq_of_mem hj]
  have hδ_min_red : reducedCuringRates π.rep δ_min_lift = π.minCuringRates δ := by
    ext l; simp [δ_min_lift]
  have hv_ub_lift : IsNimfaSolutionOn δ_min_lift B_ub (fun τ ↦ π.liftVec (v_ub τ)) (Ici 0) := by
    refine π.liftVec_isNimfaSolutionOn_of_reduced hB_ub_eq hδ_min_const π.rep_mem_cell ?_
    rwa [hδ_min_red, hB_ub_quot]
  have hcmp_ub := nimfa_monotone_comparison_Ici
    (fun i ↦ π.minCuringRates_nonneg hδ_nonneg (π.cellOf i))
    (fun i ↦ π.minCuringRates_le δ (π.cellOf_mem i)) hB_nonneg hB_ub_ge hv hv_ub_lift
    hv0 (fun i ↦ by rw [π.liftVec_apply]; exact hv_ub0 (π.cellOf i))
    (fun i ↦ by rw [π.liftVec_apply]; exact (hinit (π.cellOf i) i (π.cellOf_mem i)).2)
  intro t ht l i hi
  have hil : π.cellOf i = l := π.cellOf_eq_of_mem hi
  exact ⟨by simpa [hil] using hcmp_lb t ht i, by simpa [hil] using hcmp_ub t ht i⟩

/-- Global existence of the tightest $r$-dimensional NIMFA bounding trajectories $v_{\mathrm{lb}}$
and $v_{\mathrm{ub}}$ on $[0, \infty)$ starting from the cellwise extrema
$v_{\mathrm{lb}, l}(0) = \min_{j \in \mathcal{N}_l} v_j(0)$ and
$v_{\mathrm{ub}, l}(0) = \max_{j \in \mathcal{N}_l} v_j(0)$. -/
theorem exists_equitable_partition_nimfa_bounds {N r : ℕ} (π : NodePartition N r)
    {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ} (h3 : NimfaAssumption3 δ B)
    {v : ℝ → EuclideanSpace ℝ (Fin N)} (hv : IsNimfaSolutionOn δ B v (Ici 0))
    (hv0 : ∀ i, v 0 i ∈ Icc (0 : ℝ) 1) :
    ∃ v_lb v_ub : ℝ → EuclideanSpace ℝ (Fin r),
      v_lb 0 = π.minStateVec (v 0) ∧ v_ub 0 = π.maxStateVec (v 0) ∧
        IsNimfaSolutionOn (π.maxCuringRates δ) (π.minDegreeMatrix B) v_lb (Ici 0) ∧
        IsNimfaSolutionOn (π.minCuringRates δ) (π.maxDegreeMatrix B) v_ub (Ici 0) ∧
        (∀ t ∈ Ici (0 : ℝ), ∀ l : Fin r,
          v_lb t l ∈ Icc (0 : ℝ) 1 ∧ v_ub t l ∈ Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Ici (0 : ℝ), ∀ l : Fin r, ∀ i ∈ π.cell l,
          v_lb t l ≤ v t i ∧ v t i ≤ v_ub t l) := by
  obtain ⟨hδ_pos, hB_nonneg⟩ := (nimfaAssumption3_iff δ B).mp h3
  have hδ_nonneg (i : Fin N) : 0 ≤ δ i := (hδ_pos i).le
  have hinit_mem := π.minStateVec_mem_Icc_and_maxStateVec_mem_Icc hv0
  obtain ⟨v_lb, hv_lb0, hv_lb_sol, hv_lb_mem⟩ :=
    exists_nimfa_trajectory_Ici (π.maxCuringRates_nonneg hδ_nonneg)
      (π.minDegreeMatrix_nonneg hB_nonneg) 0 (fun l ↦ (hinit_mem l).1)
  obtain ⟨v_ub, hv_ub0, hv_ub_sol, hv_ub_mem⟩ :=
    exists_nimfa_trajectory_Ici (π.minCuringRates_nonneg hδ_nonneg)
      (π.maxDegreeMatrix_nonneg hB_nonneg) 0 (fun l ↦ (hinit_mem l).2)
  refine ⟨v_lb, v_ub, hv_lb0, hv_ub0, hv_lb_sol, hv_ub_sol,
    fun t ht l ↦ ⟨hv_lb_mem t ht l, hv_ub_mem t ht l⟩, ?_⟩
  refine equitable_partition_nimfa_bounds π h3 hv hv_lb_sol hv_ub_sol hv0
    (fun l ↦ hv_lb0.symm ▸ (hinit_mem l).1)
    (fun l ↦ hv_ub0.symm ▸ (hinit_mem l).2)
    (fun l i hi ↦ ?_)
  rw [hv_lb0, hv_ub0]
  exact π.minStateVec_le_and_le_maxStateVec (v 0) hi

/-- Exact collapse of the lower and upper NIMFA bounds on an equitable partition: if $\pi$ is an
equitable partition of $B$, $\delta$ and $v(0)$ are constant on each cell of $\pi$, and
$v_{\mathrm{lb}}(0) = \mathrm{minStateVec}(v(0))$ and
$v_{\mathrm{ub}}(0) = \mathrm{maxStateVec}(v(0))$, then
$v_{\mathrm{lb}, l}(t) = v_i(t) = v_{\mathrm{ub}, l}(t)$ for all $t \ge 0$ and
$i \in \mathcal{N}_l$. -/
theorem equitable_partition_nimfa_bounds_eq_of_isEquitable {N r : ℕ} {π : NodePartition N r}
    {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : π.IsEquitable B) (hδ : π.IsCellConstantVec δ)
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {v_lb v_ub : ℝ → EuclideanSpace ℝ (Fin r)}
    (hv : IsNimfaSolutionOn δ B v (Ici 0))
    (hv_lb : IsNimfaSolutionOn (π.maxCuringRates δ) (π.minDegreeMatrix B) v_lb (Ici 0))
    (hv_ub : IsNimfaSolutionOn (π.minCuringRates δ) (π.maxDegreeMatrix B) v_ub (Ici 0))
    (hv0_const : π.IsCellConstantVec (v 0))
    (hv_lb0 : v_lb 0 = π.minStateVec (v 0))
    (hv_ub0 : v_ub 0 = π.maxStateVec (v 0)) :
    ∀ t ∈ Ici (0 : ℝ), ∀ l : Fin r, ∀ i ∈ π.cell l,
      v_lb t l = v t i ∧ v t i = v_ub t l := by
  obtain ⟨hmin_v0, hmax_v0⟩ :=
    π.minStateVec_and_maxStateVec_eq_of_isCellConstantVec hv0_const π.rep_mem_cell
  have hv_lb_red : IsNimfaSolutionOn (reducedCuringRates π.rep δ) (π.quotientMatrix B)
      v_lb (Ici 0) := by
    rwa [← π.maxCuringRates_eq_reducedCuringRates_of_isCellConstantVec hδ π.rep_mem_cell,
      ← π.minDegreeMatrix_eq_quotientMatrix_of_isEquitable hB]
  have hv_ub_red : IsNimfaSolutionOn (reducedCuringRates π.rep δ) (π.quotientMatrix B)
      v_ub (Ici 0) := by
    rwa [← π.minCuringRates_eq_reducedCuringRates_of_isCellConstantVec hδ π.rep_mem_cell,
      ← π.maxDegreeMatrix_eq_quotientMatrix_of_isEquitable hB]
  have hlb_lift := π.liftVec_isNimfaSolutionOn_of_reduced hB hδ π.rep_mem_cell hv_lb_red
  have hub_lift := π.liftVec_isNimfaSolutionOn_of_reduced hB hδ π.rep_mem_cell hv_ub_red
  have hlb_eq : EqOn (fun τ ↦ π.liftVec (v_lb τ)) v (Ici 0) :=
    eqOn_of_isNimfaSolutionOn_Ici hlb_lift hv
      (by rw [hv_lb0, hmin_v0, π.liftVec_reducedVec_of_isCellConstantVec π.rep_mem_cell hv0_const])
  have hub_eq : EqOn (fun τ ↦ π.liftVec (v_ub τ)) v (Ici 0) :=
    eqOn_of_isNimfaSolutionOn_Ici hub_lift hv
      (by rw [hv_ub0, hmax_v0, π.liftVec_reducedVec_of_isCellConstantVec π.rep_mem_cell hv0_const])
  intro t ht l i hi
  have hil : π.cellOf i = l := π.cellOf_eq_of_mem hi
  have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) (hlb_eq ht)
  have h2 := congr_arg (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) (hub_eq ht)
  exact ⟨by simpa [hil] using h1, by simpa [hil] using h2.symm⟩

/-! ### Cell-average reduced NIMFA system and block-constant exactness -/

namespace NodePartition

variable {N r : ℕ}

/-- The $r \times r$ cell-average inter-cell degree matrix $\bar{B}$ of a partition $\pi$, with
entries $\bar{d}_{pl} = \frac{1}{|\mathcal{N}_p|} \sum_{i \in \mathcal{N}_p}
\sum_{k \in \mathcal{N}_l} \beta_{ik}$. -/
noncomputable def avgDegreeMatrix (π : NodePartition N r)
    (B : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  fun p l ↦ ((π.cell p).card : ℝ)⁻¹ * ∑ i ∈ π.cell p, ∑ k ∈ π.cell l, B i k

theorem avgDegreeMatrix_def (π : NodePartition N r) (B : Matrix (Fin N) (Fin N) ℝ) :
    π.avgDegreeMatrix B =
      fun p l ↦ ((π.cell p).card : ℝ)⁻¹ * ∑ i ∈ π.cell p, ∑ k ∈ π.cell l, B i k := by
  rfl

@[simp, grind =]
theorem avgDegreeMatrix_apply (π : NodePartition N r) (B : Matrix (Fin N) (Fin N) ℝ)
    (p l : Fin r) :
    π.avgDegreeMatrix B p l =
      ((π.cell p).card : ℝ)⁻¹ * ∑ i ∈ π.cell p, ∑ k ∈ π.cell l, B i k := by
  rfl

/-- The cell-average curing rate vector $\bar{\delta} \in \mathbb{R}^r$ of a partition $\pi$, with
entries $\bar{\delta}_l = \frac{1}{|\mathcal{N}_l|} \sum_{i \in \mathcal{N}_l} \delta_i$. -/
noncomputable def avgCuringRates (π : NodePartition N r) (δ : Fin N → ℝ) : Fin r → ℝ :=
  fun l ↦ ((π.cell l).card : ℝ)⁻¹ * ∑ i ∈ π.cell l, δ i

theorem avgCuringRates_def (π : NodePartition N r) (δ : Fin N → ℝ) :
    π.avgCuringRates δ = fun l ↦ ((π.cell l).card : ℝ)⁻¹ * ∑ i ∈ π.cell l, δ i := by
  rfl

@[simp, grind =]
theorem avgCuringRates_apply (π : NodePartition N r) (δ : Fin N → ℝ) (l : Fin r) :
    π.avgCuringRates δ l = ((π.cell l).card : ℝ)⁻¹ * ∑ i ∈ π.cell l, δ i := by
  rfl

/-- The exact cell-average viral state vector $v_{\mathrm{avg}} \in \mathbb{R}^r$ of a viral state
$v \in \mathbb{R}^N$, with entries
$v_{\mathrm{avg}, l} = \frac{1}{|\mathcal{N}_l|} \sum_{i \in \mathcal{N}_l} v_i$. -/
noncomputable def cellAvgVec (π : NodePartition N r)
    (v : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun l ↦ ((π.cell l).card : ℝ)⁻¹ * ∑ i ∈ π.cell l, v i)

theorem cellAvgVec_def (π : NodePartition N r) (v : EuclideanSpace ℝ (Fin N)) :
    π.cellAvgVec v =
      WithLp.toLp 2 (fun l ↦ ((π.cell l).card : ℝ)⁻¹ * ∑ i ∈ π.cell l, v i) := by
  rfl

@[simp, grind =]
theorem cellAvgVec_apply (π : NodePartition N r) (v : EuclideanSpace ℝ (Fin N)) (l : Fin r) :
    π.cellAvgVec v l = ((π.cell l).card : ℝ)⁻¹ * ∑ i ∈ π.cell l, v i := by
  rfl

/-- Discrete-time prevalence deviation
$\epsilon_{\mathrm{avg}} = \sum_{k=0}^{n-1} \left| \frac{1}{N} \sum_{i=1}^N v_i(t_k) -
\frac{1}{N} \sum_{l=1}^r |\mathcal{N}_l| \bar{v}_l(t_k) \right|$ over $n$ observation times. -/
noncomputable def prevalenceDeviation (π : NodePartition N r) {n : ℕ} (ts : Fin n → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin N)) (v_bar : ℝ → EuclideanSpace ℝ (Fin r)) : ℝ :=
  ∑ k : Fin n,
    |(N : ℝ)⁻¹ * (∑ i : Fin N, v (ts k) i) -
      (N : ℝ)⁻¹ * ∑ l : Fin r, ((π.cell l).card : ℝ) * v_bar (ts k) l|

theorem prevalenceDeviation_def (π : NodePartition N r) {n : ℕ} (ts : Fin n → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin N)) (v_bar : ℝ → EuclideanSpace ℝ (Fin r)) :
    π.prevalenceDeviation ts v v_bar =
      ∑ k : Fin n,
        |(N : ℝ)⁻¹ * (∑ i : Fin N, v (ts k) i) -
          (N : ℝ)⁻¹ * ∑ l : Fin r, ((π.cell l).card : ℝ) * v_bar (ts k) l| := by
  rfl

/-- Entrywise sandwich $d_{\min, pl} \le \bar{d}_{pl} \le d_{\max, pl}$ for the cell-average
degree matrix $\bar{B}$. -/
theorem minDegreeMatrix_le_avgDegreeMatrix_and_le_maxDegreeMatrix (π : NodePartition N r)
    (B : Matrix (Fin N) (Fin N) ℝ) (p l : Fin r) :
    π.minDegreeMatrix B p l ≤ π.avgDegreeMatrix B p l ∧
      π.avgDegreeMatrix B p l ≤ π.maxDegreeMatrix B p l := by
  have hpos : (0 : ℝ) < (π.cell p).card := Nat.cast_pos.mpr (π.card_cell_pos p)
  have hne : ((π.cell p).card : ℝ) ≠ 0 := hpos.ne'
  rw [avgDegreeMatrix_apply]
  constructor
  · have hsum : ((π.cell p).card : ℝ) * π.minDegreeMatrix B p l ≤
        ∑ i ∈ π.cell p, ∑ k ∈ π.cell l, B i k := by
      calc ((π.cell p).card : ℝ) * π.minDegreeMatrix B p l
        _ = ∑ _i ∈ π.cell p, π.minDegreeMatrix B p l := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ π.cell p, ∑ k ∈ π.cell l, B i k :=
            Finset.sum_le_sum fun i hi ↦ π.minDegreeMatrix_le_sum B hi
    calc π.minDegreeMatrix B p l
      _ = ((π.cell p).card : ℝ)⁻¹ * (((π.cell p).card : ℝ) * π.minDegreeMatrix B p l) := by
          rw [inv_mul_cancel_left₀ hne]
      _ ≤ ((π.cell p).card : ℝ)⁻¹ * ∑ i ∈ π.cell p, ∑ k ∈ π.cell l, B i k :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
  · have hsum : (∑ i ∈ π.cell p, ∑ k ∈ π.cell l, B i k) ≤
        ((π.cell p).card : ℝ) * π.maxDegreeMatrix B p l := by
      calc (∑ i ∈ π.cell p, ∑ k ∈ π.cell l, B i k)
        _ ≤ ∑ _i ∈ π.cell p, π.maxDegreeMatrix B p l :=
            Finset.sum_le_sum fun i hi ↦ π.sum_le_maxDegreeMatrix B hi
        _ = ((π.cell p).card : ℝ) * π.maxDegreeMatrix B p l := by
            rw [Finset.sum_const, nsmul_eq_mul]
    calc ((π.cell p).card : ℝ)⁻¹ * ∑ i ∈ π.cell p, ∑ k ∈ π.cell l, B i k
      _ ≤ ((π.cell p).card : ℝ)⁻¹ * (((π.cell p).card : ℝ) * π.maxDegreeMatrix B p l) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
      _ = π.maxDegreeMatrix B p l := by rw [inv_mul_cancel_left₀ hne]

/-- Cellwise sandwich $\delta_{\min, l} \le \bar{\delta}_l \le \delta_{\max, l}$ for the
cell-average curing rates $\bar{\delta}$. -/
theorem minCuringRates_le_avgCuringRates_and_le_maxCuringRates (π : NodePartition N r)
    (δ : Fin N → ℝ) (l : Fin r) :
    π.minCuringRates δ l ≤ π.avgCuringRates δ l ∧
      π.avgCuringRates δ l ≤ π.maxCuringRates δ l := by
  have hpos : (0 : ℝ) < (π.cell l).card := Nat.cast_pos.mpr (π.card_cell_pos l)
  have hne : ((π.cell l).card : ℝ) ≠ 0 := hpos.ne'
  rw [avgCuringRates_apply]
  constructor
  · have hsum : ((π.cell l).card : ℝ) * π.minCuringRates δ l ≤ ∑ i ∈ π.cell l, δ i := by
      calc ((π.cell l).card : ℝ) * π.minCuringRates δ l
        _ = ∑ _i ∈ π.cell l, π.minCuringRates δ l := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ π.cell l, δ i := Finset.sum_le_sum fun i hi ↦ π.minCuringRates_le δ hi
    calc π.minCuringRates δ l
      _ = ((π.cell l).card : ℝ)⁻¹ * (((π.cell l).card : ℝ) * π.minCuringRates δ l) := by
          rw [inv_mul_cancel_left₀ hne]
      _ ≤ ((π.cell l).card : ℝ)⁻¹ * ∑ i ∈ π.cell l, δ i :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
  · have hsum : (∑ i ∈ π.cell l, δ i) ≤ ((π.cell l).card : ℝ) * π.maxCuringRates δ l := by
      calc (∑ i ∈ π.cell l, δ i)
        _ ≤ ∑ _i ∈ π.cell l, π.maxCuringRates δ l :=
            Finset.sum_le_sum fun i hi ↦ π.le_maxCuringRates δ hi
        _ = ((π.cell l).card : ℝ) * π.maxCuringRates δ l := by
            rw [Finset.sum_const, nsmul_eq_mul]
    calc ((π.cell l).card : ℝ)⁻¹ * ∑ i ∈ π.cell l, δ i
      _ ≤ ((π.cell l).card : ℝ)⁻¹ * (((π.cell l).card : ℝ) * π.maxCuringRates δ l) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
      _ = π.maxCuringRates δ l := by rw [inv_mul_cancel_left₀ hne]

/-- If $v \in [0, 1]^N$, then the cell-average state $v_{\mathrm{avg}}$ lies in $[0, 1]^r$. -/
theorem cellAvgVec_mem_Icc (π : NodePartition N r) {v : EuclideanSpace ℝ (Fin N)}
    (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) (l : Fin r) :
    π.cellAvgVec v l ∈ Icc (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < (π.cell l).card := Nat.cast_pos.mpr (π.card_cell_pos l)
  rw [cellAvgVec_apply]
  refine ⟨mul_nonneg (inv_nonneg.mpr hpos.le) (Finset.sum_nonneg fun i _ ↦ (hv i).1), ?_⟩
  have hsum : (∑ i ∈ π.cell l, v i) ≤ (π.cell l).card := by
    calc (∑ i ∈ π.cell l, v i) ≤ ∑ _i ∈ π.cell l, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (hv i).2
      _ = (π.cell l).card := by simp
  calc ((π.cell l).card : ℝ)⁻¹ * ∑ i ∈ π.cell l, v i
    _ ≤ ((π.cell l).card : ℝ)⁻¹ * (π.cell l).card :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- Conservation of total viral prevalence across cells:
$\sum_{l=1}^r |\mathcal{N}_l| v_{\mathrm{avg}, l} = \sum_{i=1}^N v_i$. -/
theorem sum_card_mul_cellAvgVec (π : NodePartition N r) (v : EuclideanSpace ℝ (Fin N)) :
    (∑ l : Fin r, ((π.cell l).card : ℝ) * π.cellAvgVec v l) = ∑ i : Fin N, v i := by
  rw [← π.sum_biUnion_cell]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hne : ((π.cell l).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (π.card_cell_pos l).ne'
  rw [cellAvgVec_apply, mul_inv_cancel_left₀ hne]

/-- When $\pi$ is an equitable partition of $B$, the cell-average degree matrix $\bar{B}$ equals
the quotient matrix $B^\pi$. -/
theorem avgDegreeMatrix_eq_quotientMatrix_of_isEquitable {π : NodePartition N r}
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : π.IsEquitable B) :
    π.avgDegreeMatrix B = π.quotientMatrix B := by
  ext p l
  have hbd := π.minDegreeMatrix_le_avgDegreeMatrix_and_le_maxDegreeMatrix B p l
  rw [π.minDegreeMatrix_eq_quotientMatrix_of_isEquitable hB,
    π.maxDegreeMatrix_eq_quotientMatrix_of_isEquitable hB] at hbd
  exact le_antisymm hbd.2 hbd.1

/-- When $\delta$ is constant on each cell of $\pi$, $\bar{\delta}$ equals the reduced curing
rates along any cell representatives. -/
theorem avgCuringRates_eq_reducedCuringRates_of_isCellConstantVec {π : NodePartition N r}
    {δ : Fin N → ℝ} (hδ : π.IsCellConstantVec δ) {rep : Fin r → Fin N}
    (hrep : ∀ l, rep l ∈ π.cell l) :
    π.avgCuringRates δ = reducedCuringRates rep δ := by
  ext l
  have hbd := π.minCuringRates_le_avgCuringRates_and_le_maxCuringRates δ l
  rw [π.minCuringRates_eq_reducedCuringRates_of_isCellConstantVec hδ hrep,
    π.maxCuringRates_eq_reducedCuringRates_of_isCellConstantVec hδ hrep] at hbd
  exact le_antisymm hbd.2 hbd.1

/-- Lifting the cell-average vector `π.cellAvgVec v` equals the orthogonal projection of $v$ onto
the partition subspace $\mathcal{V}_\pi = \mathrm{span}\{y_1, \dots, y_r\}$. -/
theorem starProjection_partitionSubspace_eq_liftVec_cellAvgVec (π : NodePartition N r)
    (v : EuclideanSpace ℝ (Fin N)) :
    π.partitionSubspace.starProjection v = π.liftVec (π.cellAvgVec v) := by
  let w := π.liftVec (π.cellAvgVec v)
  have hw : w ∈ π.partitionSubspace :=
    (π.mem_partitionSubspace_iff w).mpr (π.isCellConstantVec_liftVec _)
  have horth : v - w ∈ π.partitionSubspaceᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    have hu_const : π.IsCellConstantVec u := (π.mem_partitionSubspace_iff u).mp hu
    rw [PiLp.inner_apply, ← π.sum_biUnion_cell]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hne : ((π.cell l).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (π.card_cell_pos l).ne'
    have hcell_sum :
        (∑ i ∈ π.cell l, inner ℝ ((v - w) i) (u i)) =
          u (π.rep l) * ((∑ i ∈ π.cell l, v i) - ((π.cell l).card : ℝ) * π.cellAvgVec v l) := by
      calc (∑ i ∈ π.cell l, inner ℝ ((v - w) i) (u i))
        _ = ∑ i ∈ π.cell l, u (π.rep l) * (v i - π.cellAvgVec v l) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hui := (π.isCellConstantVec_iff u).mp hu_const l i hi (π.rep l) (π.rep_mem_cell l)
            simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, w, liftVec_apply,
              π.cellOf_eq_of_mem hi, hui]
        _ = u (π.rep l) * ∑ i ∈ π.cell l, (v i - π.cellAvgVec v l) := (Finset.mul_sum _ _ _).symm
        _ = u (π.rep l) *
              ((∑ i ∈ π.cell l, v i) - ((π.cell l).card : ℝ) * π.cellAvgVec v l) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hcell_sum, cellAvgVec_apply, mul_inv_cancel_left₀ hne, sub_self, mul_zero]
  have hv_split : v = w + (v - w) := (add_sub_cancel w v).symm
  conv_lhs => rw [hv_split]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hw,
    (Submodule.starProjection_apply_eq_zero_iff π.partitionSubspace).mpr horth, add_zero]

/-- On a block-constant infection rate matrix $B$ (all entries $\beta_{ij}$ equal for
$i \in \mathcal{N}_p, j \in \mathcal{N}_l$) with cell-constant curing rates $\delta$, averaging
the microscopic NIMFA vector field over each cell commutes exactly with `cellAvgVec` for every
state $x \in \mathbb{R}^N$. -/
theorem cellAvgVec_nimfaField_of_blockConstant (π : NodePartition N r)
    {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB_block : ∀ p l : Fin r, ∀ i ∈ π.cell p, ∀ i' ∈ π.cell p,
      ∀ j ∈ π.cell l, ∀ j' ∈ π.cell l, B i j = B i' j')
    (hδ : π.IsCellConstantVec δ) (x : EuclideanSpace ℝ (Fin N)) :
    π.cellAvgVec (nimfaField δ B x) =
      nimfaField (π.avgCuringRates δ) (π.avgDegreeMatrix B) (π.cellAvgVec x) := by
  have hB_eq : π.IsEquitable B := by
    rw [isEquitable_iff]
    intro p l i hi i' hi'
    exact Finset.sum_congr rfl fun k hk ↦ hB_block p l i hi i' hi' k hk k hk
  ext p
  have hp_ne : ((π.cell p).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (π.card_cell_pos p).ne'
  have hδ_avg : π.avgCuringRates δ p = δ (π.rep p) := by
    rw [π.avgCuringRates_eq_reducedCuringRates_of_isCellConstantVec hδ π.rep_mem_cell,
      reducedCuringRates_apply]
  have hB_avg (l : Fin r) :
      π.avgDegreeMatrix B p l = ((π.cell l).card : ℝ) * B (π.rep p) (π.rep l) := by
    rw [π.avgDegreeMatrix_eq_quotientMatrix_of_isEquitable hB_eq, quotientMatrix_apply]
    have hconst : ∑ k ∈ π.cell l, B (π.rep p) k = ∑ _k ∈ π.cell l, B (π.rep p) (π.rep l) :=
      Finset.sum_congr rfl fun k hk ↦
        hB_block p l (π.rep p) (π.rep_mem_cell p) (π.rep p) (π.rep_mem_cell p)
          k hk (π.rep l) (π.rep_mem_cell l)
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  let S_p : ℝ := ∑ l : Fin r, π.avgDegreeMatrix B p l * π.cellAvgVec x l
  have hrow_sum (i : Fin N) (hi : i ∈ π.cell p) : (∑ j : Fin N, B i j * x j) = S_p := by
    rw [← π.sum_biUnion_cell]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl_ne : ((π.cell l).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (π.card_cell_pos l).ne'
    calc (∑ j ∈ π.cell l, B i j * x j)
      _ = ∑ j ∈ π.cell l, B (π.rep p) (π.rep l) * x j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hB_block p l i hi (π.rep p) (π.rep_mem_cell p) j hj (π.rep l) (π.rep_mem_cell l)]
      _ = B (π.rep p) (π.rep l) * ∑ j ∈ π.cell l, x j := (Finset.mul_sum _ _ _).symm
      _ = (((π.cell l).card : ℝ) * B (π.rep p) (π.rep l)) * π.cellAvgVec x l := by
          rw [cellAvgVec_apply]
          field_simp [hl_ne]
      _ = π.avgDegreeMatrix B p l * π.cellAvgVec x l := by rw [← hB_avg l]
  have hcell_sum :
      (∑ i ∈ π.cell p, nimfaField δ B x i) =
        -((π.cell p).card : ℝ) * (δ (π.rep p) * π.cellAvgVec x p) +
          ((π.cell p).card : ℝ) * ((1 - π.cellAvgVec x p) * S_p) := by
    have hrew : (∑ i ∈ π.cell p, nimfaField δ B x i) =
        ∑ i ∈ π.cell p, (S_p - (δ (π.rep p) + S_p) * x i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hδi := (π.isCellConstantVec_iff δ).mp hδ p i hi (π.rep p) (π.rep_mem_cell p)
      rw [nimfaField_apply, hδi, hrow_sum i hi]
      ring
    rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      cellAvgVec_apply]
    field_simp [hp_ne]
    ring
  rw [cellAvgVec_apply, hcell_sum, nimfaField_apply, hδ_avg]
  change ((π.cell p).card : ℝ)⁻¹ *
      (-((π.cell p).card : ℝ) * (δ (π.rep p) * π.cellAvgVec x p) +
        ((π.cell p).card : ℝ) * ((1 - π.cellAvgVec x p) * S_p)) =
    -δ (π.rep p) * π.cellAvgVec x p + (1 - π.cellAvgVec x p) * S_p
  field_simp [hp_ne]

/-- On a block-constant infection rate matrix $B$ with cell-constant curing rates $\delta$, for any
NIMFA trajectory $v$ on $s$ (from an arbitrary, not necessarily cell-constant initial state), the
exact cell-average trajectory $t \mapsto \pi.\mathrm{cellAvgVec}(v(t))$ solves the $r$-dimensional
cell-average NIMFA differential equation on $s$. -/
theorem cellAvgVec_isNimfaSolutionOn_of_blockConstant (π : NodePartition N r)
    {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB_block : ∀ p l : Fin r, ∀ i ∈ π.cell p, ∀ i' ∈ π.cell p,
      ∀ j ∈ π.cell l, ∀ j' ∈ π.cell l, B i j = B i' j')
    (hδ : π.IsCellConstantVec δ) {v : ℝ → EuclideanSpace ℝ (Fin N)} {s : Set ℝ}
    (hv : IsNimfaSolutionOn δ B v s) :
    IsNimfaSolutionOn (π.avgCuringRates δ) (π.avgDegreeMatrix B)
      (fun t ↦ π.cellAvgVec (v t)) s := by
  rw [isNimfaSolutionOn_iff] at hv ⊢
  let A_lin : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    { toFun := π.cellAvgVec
      map_add' := fun x y ↦ by
        ext l; simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c x ↦ by
        ext l; simp [← Finset.mul_sum, mul_left_comm] }
  let A_CLM : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    A_lin.toContinuousLinearMap
  intro t ht
  have hdt : HasDerivWithinAt (fun τ ↦ A_CLM (v τ)) (A_CLM (nimfaField δ B (v t))) s t :=
    A_CLM.hasFDerivAt.comp_hasDerivWithinAt t (hv t ht)
  simpa only [A_CLM, A_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, π.cellAvgVec_nimfaField_of_blockConstant hB_block hδ (v t)] using hdt

end NodePartition

/-- Global existence and uniqueness of the $r$-dimensional cell-average NIMFA approximation
$\bar{v}(t)$ on $[0, \infty)$ starting from $\bar{v}(0) = \pi.\mathrm{cellAvgVec}(v_0)$ for any
initial viral state $v_0 \in [0, 1]^N$ under `NimfaAssumption3 δ B`. -/
theorem existsUnique_avg_nimfa_trajectory_Ici {N r : ℕ} (π : NodePartition N r)
    {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ} (h3 : NimfaAssumption3 δ B)
    {v₀ : EuclideanSpace ℝ (Fin N)} (hv₀ : ∀ i, v₀ i ∈ Icc (0 : ℝ) 1) :
    ∃ v_bar : ℝ → EuclideanSpace ℝ (Fin r),
      v_bar 0 = π.cellAvgVec v₀ ∧
        IsNimfaSolutionOn (π.avgCuringRates δ) (π.avgDegreeMatrix B) v_bar (Ici 0) ∧
        (∀ t ∈ Ici (0 : ℝ), ∀ l : Fin r, v_bar t l ∈ Icc (0 : ℝ) 1) ∧
        ∀ w : ℝ → EuclideanSpace ℝ (Fin r),
          w 0 = π.cellAvgVec v₀ →
          IsNimfaSolutionOn (π.avgCuringRates δ) (π.avgDegreeMatrix B) w (Ici 0) →
          EqOn w v_bar (Ici 0) := by
  obtain ⟨hδ_pos, hB_nonneg⟩ := (nimfaAssumption3_iff δ B).mp h3
  have hδ_avg (l : Fin r) : 0 ≤ π.avgCuringRates δ l :=
    (π.minCuringRates_nonneg (fun i ↦ (hδ_pos i).le) l).trans
      (π.minCuringRates_le_avgCuringRates_and_le_maxCuringRates δ l).1
  have hB_avg (p l : Fin r) : 0 ≤ π.avgDegreeMatrix B p l :=
    (π.minDegreeMatrix_nonneg hB_nonneg p l).trans
      (π.minDegreeMatrix_le_avgDegreeMatrix_and_le_maxDegreeMatrix B p l).1
  obtain ⟨v_bar, hv0, hsol, hmem⟩ :=
    exists_nimfa_trajectory_Ici hδ_avg hB_avg 0 (π.cellAvgVec_mem_Icc hv₀)
  exact ⟨v_bar, hv0, hsol, hmem,
    fun w hw0 hw_sol ↦ eqOn_of_isNimfaSolutionOn_Ici hw_sol hsol (hw0.trans hv0.symm)⟩

/-- Exactness of the cell-average NIMFA approximation $\bar{v}(t)$ on block-constant equitable
partitions: when $\beta_{ij}$ depends only on the cells of $i$ and $j$ and $\delta$ is
cell-constant, for any NIMFA trajectory $v$ on $[0, \infty)$ (from any initial state $v(0)$, not
necessarily cell-constant) and any solution $\bar{v}$ of the cell-average reduced ODE with
$\bar{v}(0) = \pi.\mathrm{cellAvgVec}(v(0))$, $\bar{v}(t) = \pi.\mathrm{cellAvgVec}(v(t))$,
$\pi.\mathrm{liftVec}(\bar{v}(t))$ equals the orthogonal projection of $v(t)$ onto
$\mathcal{V}_\pi$, and the prevalence deviation $\epsilon_{\mathrm{avg}}$ vanishes along all
nonnegative observation times. -/
theorem avg_nimfa_eq_cellAvgVec_of_blockConstant {N r : ℕ} (π : NodePartition N r)
    {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB_block : ∀ p l : Fin r, ∀ i ∈ π.cell p, ∀ i' ∈ π.cell p,
      ∀ j ∈ π.cell l, ∀ j' ∈ π.cell l, B i j = B i' j')
    (hδ : π.IsCellConstantVec δ)
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {v_bar : ℝ → EuclideanSpace ℝ (Fin r)}
    (hv : IsNimfaSolutionOn δ B v (Ici 0))
    (hv_bar : IsNimfaSolutionOn (π.avgCuringRates δ) (π.avgDegreeMatrix B) v_bar (Ici 0))
    (hinit : v_bar 0 = π.cellAvgVec (v 0)) :
    (∀ t ∈ Ici (0 : ℝ), v_bar t = π.cellAvgVec (v t)) ∧
      (∀ t ∈ Ici (0 : ℝ),
        π.liftVec (v_bar t) = π.partitionSubspace.starProjection (v t)) ∧
      ∀ {n : ℕ} (ts : Fin n → ℝ), (∀ k, 0 ≤ ts k) →
        π.prevalenceDeviation ts v v_bar = 0 := by
  have havg_sol := π.cellAvgVec_isNimfaSolutionOn_of_blockConstant hB_block hδ hv
  have heq : EqOn v_bar (fun t ↦ π.cellAvgVec (v t)) (Ici 0) :=
    eqOn_of_isNimfaSolutionOn_Ici hv_bar havg_sol hinit
  refine ⟨fun t ht ↦ heq ht, fun t ht ↦ ?_, fun ts hts ↦ ?_⟩
  · rw [heq ht, π.starProjection_partitionSubspace_eq_liftVec_cellAvgVec]
  · rw [NodePartition.prevalenceDeviation_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [heq (hts k), π.sum_card_mul_cellAvgVec, sub_self, abs_zero]

/-! ### Non-vacuity check on a $3$-node non-equitable network -/

/-- Asymmetric $2$-cell partition $\pi = \{\{0, 1\}, \{2\}\}$ of the $3$-node path graph. -/
def asymPath3Partition : NodePartition 3 2 where
  cell := ![{0, 1}, {2}]
  isNodePartition :=
    ⟨by decide, fun l p hne ↦ by fin_cases l <;> fin_cases p <;> first | contradiction | decide,
      by decide⟩

/-- Non-vacuity witness on the $3$-node path graph with the non-equitable partition
$\pi = \{\{0, 1\}, \{2\}\}$, heterogeneous positive curing rates $\delta = (1, 2, 1)$, and
non-cell-constant initial viral state $v_0 = (1/4, 1/2, 3/4)^T \in [0, 1]^3$:
$\pi$ is not equitable for `pathGraph3Adj`, $B_{\min} \ne B_{\max}$, and global trajectories
$v, v_{\mathrm{lb}}, v_{\mathrm{ub}}, \bar{v}$ exist on $[0, \infty)$ satisfying
$0 \le v_{\mathrm{lb}, l}(t) \le v_i(t) \le v_{\mathrm{ub}, l}(t) \le 1$ for all $t \ge 0$ and
$i \in \mathcal{N}_l$, with strict separation
$v_{\mathrm{lb}, 0}(0) < \bar{v}_0(0) < v_{\mathrm{ub}, 0}(0)$. -/
theorem nonEquitable_pathGraph3_bounds :
    let δ : Fin 3 → ℝ := ![1, 2, 1]
    let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 1 / 2, 3 / 4]
    ¬ asymPath3Partition.IsEquitable pathGraph3Adj ∧
      NimfaAssumption3 δ pathGraph3Adj ∧
      asymPath3Partition.minDegreeMatrix pathGraph3Adj ≠
        asymPath3Partition.maxDegreeMatrix pathGraph3Adj ∧
      ∃ (v : ℝ → EuclideanSpace ℝ (Fin 3))
        (v_lb v_ub v_bar : ℝ → EuclideanSpace ℝ (Fin 2)),
        v 0 = v₀ ∧
          IsNimfaSolutionOn δ pathGraph3Adj v (Ici 0) ∧
          IsNimfaSolutionOn (asymPath3Partition.maxCuringRates δ)
            (asymPath3Partition.minDegreeMatrix pathGraph3Adj) v_lb (Ici 0) ∧
          IsNimfaSolutionOn (asymPath3Partition.minCuringRates δ)
            (asymPath3Partition.maxDegreeMatrix pathGraph3Adj) v_ub (Ici 0) ∧
          IsNimfaSolutionOn (asymPath3Partition.avgCuringRates δ)
            (asymPath3Partition.avgDegreeMatrix pathGraph3Adj) v_bar (Ici 0) ∧
          v_lb 0 0 < v_bar 0 0 ∧ v_bar 0 0 < v_ub 0 0 ∧
          ∀ t ∈ Ici (0 : ℝ), ∀ l : Fin 2, ∀ i ∈ asymPath3Partition.cell l,
            0 ≤ v_lb t l ∧ v_lb t l ≤ v t i ∧ v t i ≤ v_ub t l ∧ v_ub t l ≤ 1 := by
  intro δ v₀
  have hnot_eq : ¬ asymPath3Partition.IsEquitable pathGraph3Adj := by
    rw [NodePartition.isEquitable_iff]
    intro h
    have h01 := h 0 1 0 (by decide) 1 (by decide)
    simp [asymPath3Partition, pathGraph3Adj_def] at h01
  have h3 : NimfaAssumption3 δ pathGraph3Adj := by
    rw [nimfaAssumption3_iff]
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> norm_num [δ]
    · fin_cases i <;> fin_cases j <;> norm_num [pathGraph3Adj_def]
  have hmin_lt_max :
      asymPath3Partition.minDegreeMatrix pathGraph3Adj 0 1 <
        asymPath3Partition.maxDegreeMatrix pathGraph3Adj 0 1 := by
    have hle : asymPath3Partition.minDegreeMatrix pathGraph3Adj 0 1 ≤ 0 := by
      calc asymPath3Partition.minDegreeMatrix pathGraph3Adj 0 1
        _ ≤ ∑ k ∈ asymPath3Partition.cell 1, pathGraph3Adj 0 k :=
            asymPath3Partition.minDegreeMatrix_le_sum pathGraph3Adj (i := 0) (by decide)
        _ = 0 := by simp [asymPath3Partition, pathGraph3Adj_def]
    have hge : 1 ≤ asymPath3Partition.maxDegreeMatrix pathGraph3Adj 0 1 := by
      calc (1 : ℝ) = ∑ k ∈ asymPath3Partition.cell 1, pathGraph3Adj 1 k := by
            simp [asymPath3Partition, pathGraph3Adj_def]
        _ ≤ asymPath3Partition.maxDegreeMatrix pathGraph3Adj 0 1 :=
            asymPath3Partition.sum_le_maxDegreeMatrix pathGraph3Adj (i := 1) (by decide)
    linarith
  have hne_deg :
      asymPath3Partition.minDegreeMatrix pathGraph3Adj ≠
        asymPath3Partition.maxDegreeMatrix pathGraph3Adj := by
    intro heq
    have h01 := congr_fun (congr_fun heq 0) 1
    linarith
  have hv₀_mem : ∀ i : Fin 3, v₀ i ∈ Icc (0 : ℝ) 1 := by
    intro i; fin_cases i <;> norm_num [v₀]
  obtain ⟨hδ_pos, hAdj_nonneg⟩ := (nimfaAssumption3_iff δ pathGraph3Adj).mp h3
  obtain ⟨v, hv0_eq, hv_sol, -⟩ :=
    exists_nimfa_trajectory_Ici (fun i ↦ (hδ_pos i).le) hAdj_nonneg 0 hv₀_mem
  obtain ⟨v_lb, v_ub, hv_lb0, hv_ub0, hv_lb_sol, hv_ub_sol, hbds_Icc, hbds⟩ :=
    exists_equitable_partition_nimfa_bounds asymPath3Partition h3 hv_sol
      (fun i ↦ hv0_eq.symm ▸ hv₀_mem i)
  obtain ⟨v_bar, hv_bar0, hv_bar_sol, -, -⟩ :=
    existsUnique_avg_nimfa_trajectory_Ici asymPath3Partition h3 hv₀_mem
  have hv_lb00 : v_lb 0 0 ≤ 1 / 4 := by
    rw [hv_lb0, hv0_eq]
    calc asymPath3Partition.minStateVec v₀ 0 ≤ v₀ 0 :=
          (asymPath3Partition.minStateVec_le_and_le_maxStateVec v₀ (l := 0) (i := 0) (by decide)).1
      _ = 1 / 4 := by simp [v₀]
  have hv_ub00 : 1 / 2 ≤ v_ub 0 0 := by
    rw [hv_ub0, hv0_eq]
    calc (1 / 2 : ℝ) = v₀ 1 := by simp [v₀]
      _ ≤ asymPath3Partition.maxStateVec v₀ 0 :=
          (asymPath3Partition.minStateVec_le_and_le_maxStateVec v₀ (l := 0) (i := 1) (by decide)).2
  have hv_bar00 : v_bar 0 0 = 3 / 8 := by
    rw [hv_bar0, NodePartition.cellAvgVec_apply]
    simp [asymPath3Partition, v₀]
    norm_num
  refine ⟨hnot_eq, h3, hne_deg, v, v_lb, v_ub, v_bar, hv0_eq, hv_sol, hv_lb_sol, hv_ub_sol,
    hv_bar_sol, by linarith, by linarith, fun t ht l i hi ↦ ?_⟩
  exact ⟨(hbds_Icc t ht l).1.1, (hbds t ht l i hi).1, (hbds t ht l i hi).2,
    (hbds_Icc t ht l).2.2⟩

end Papers.arxiv_2102_13151
