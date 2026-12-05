module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengqiao Luo, "Polyhedral Analysis of a
   Polytope from a Service Center Location Problem with a Type of Decision-Dependent Customer
   Demand", arXiv:2112.05252, https://arxiv.org/abs/2112.05252. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05252.FacetExtension
public import Papers.arxiv_2112_05252.ValidInequalities

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Critical Demand–Capacity Competition Facets and Projected Polytope Summary

This module formalizes the critical demand–capacity competition condition on customer subset
$I \subseteq [m]$ and facility subset $J \subseteq [n]$, proves the unique solvability of the
associated $(|J| + 1) \times (|J| + 1)$ linear coefficient system, establishes that the resulting
critical inequality is valid and facet-defining for the restricted convex hull $\mathcal{C}(I, J)$,
the lifted polytope $\mathrm{conv}(\chi^L)$, and the projected $[x, y]$ polytope
$\mathrm{conv}(\chi)$, summarizes the projected polyhedral inequalities on $\mathrm{conv}(\chi)$,
and verifies the demand–capacity competition benchmark instance, proved in Lean with standard
axioms.

## Main declarations

- `Papers.«arxiv-2112.05252».IsCriticalPair`, `Papers.«arxiv-2112.05252».isCriticalPair_iff_sup'`,
  `Papers.«arxiv-2112.05252».IsCriticalPair.nonempty_J`,
  `Papers.«arxiv-2112.05252».IsCriticalPair.two_le_card_J`,
  `Papers.«arxiv-2112.05252».IsCriticalPair.nonempty_I`,
  `Papers.«arxiv-2112.05252».IsCriticalPair.c_pos_of_mem`: critical demand–capacity competition
  condition on $(I, J)$ and structural consequences ($|I| \ge 1$, $|J| \ge 2$, $c_j > 0$).
- `Papers.«arxiv-2112.05252».criticalFacetFunctionalXY`,
  `Papers.«arxiv-2112.05252».criticalFacetFunctional`,
  `Papers.«arxiv-2112.05252».criticalFacetRHS`,
  `Papers.«arxiv-2112.05252».critical_coeff_system_iff`: continuous linear functionals, right-hand
  side, and unique solution of the tight-slice linear equation system.
- `Papers.«arxiv-2112.05252».isValidInequality_critical_chiL`,
  `Papers.«arxiv-2112.05252».isFacetDefiningInequality_critical_restrictedHull`,
  `Papers.«arxiv-2112.05252».isFacetDefiningInequality_critical_chiL`,
  `Papers.«arxiv-2112.05252».isFacetDefiningInequality_critical_chiL_of_fullDim`,
  `Papers.«arxiv-2112.05252».isFacet_critical_hyperplane_chiL_sup'`: validity and facetness on
  $\mathcal{C}(I, J)$ and $\mathrm{conv}(\chi^L)$.
- `Papers.«arxiv-2112.05252».isValidInequality_critical_chi`,
  `Papers.«arxiv-2112.05252».isFacetDefiningInequality_critical_chi`,
  `Papers.«arxiv-2112.05252».isFacetDefiningInequality_critical_chi_of_fullDim`,
  `Papers.«arxiv-2112.05252».isFacet_critical_hyperplane_chi_sup'`,
  `Papers.«arxiv-2112.05252».projected_polytope_valid_and_facet_summary`: validity and facetness on
  $\mathrm{conv}(\chi)$ and combined summary of projected valid and facet-defining inequalities.
- `Papers.«arxiv-2112.05252».fig1Capacities`, `Papers.«arxiv-2112.05252».fig1Demands`,
  `Papers.«arxiv-2112.05252».fig1_demand_capacity_competition`,
  `Papers.«arxiv-2112.05252».not_isValidInequality_critical_chiL_of_demand_gt_cap`: concrete
  three-site competition benchmark and hypothesis-sharpness counterexample.

## Source correspondence

Source file: `article.tex` (`arXiv:2112.05252v1`):
- Section 2, Figure 1 (`\label{fig:dmd-cap-compete}`, lines 423–435): `fig1Capacities`,
  `fig1Demands`, `fig1_demand_capacity_competition`.
- Section 2.2, Theorem 3 (`\label{thm:facet-critical-IJ}`, lines 921–1096): `IsCriticalPair`,
  `isCriticalPair_iff_sup'`, `criticalFacetFunctionalXY`, `criticalFacetFunctional`,
  `criticalFacetRHS`, `critical_coeff_system_iff`, `isValidInequality_critical_chiL`,
  `isFacetDefiningInequality_critical_restrictedHull`, `isFacetDefiningInequality_critical_chiL`,
  `isFacetDefiningInequality_critical_chiL_of_fullDim`, `isFacet_critical_hyperplane_chiL_sup'`.
- Section 2.2, Corollary 1 (lines 1123–1129): `isFacetDefiningInequality_critical_chi`,
  `isFacetDefiningInequality_critical_chi_of_fullDim`, `isFacet_critical_hyperplane_chi_sup'`,
  `projected_polytope_valid_and_facet_summary`.
-/

public section

open Set Finset

namespace Papers.arxiv_2112_05252

/-! ### Critical demand–capacity competition condition -/

/-- Critical demand–capacity competition condition on customer subset $I \subseteq [m]$ and
facility subset $J \subseteq [n]$:
1. $\sum_{i \in I} \max_{j \in J} d_{ij} < \sum_{j \in J} c_j$;
2. $\max_{j \in [n]} d_{ij} = \max_{j \in J} d_{ij}$ for all $i \in I$;
3. $\sum_{j \in J \setminus \{j_0\}} c_j < \sum_{i \in I} \max_{j \in J \setminus \{j_0\}} d_{ij}$
   for all $j_0 \in J$. -/
def IsCriticalPair {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) : Prop :=
  (∑ i ∈ I, maxDemandOn d J i < ∑ j ∈ J, c j) ∧
    (∀ i ∈ I, maxDemandOn d Finset.univ i = maxDemandOn d J i) ∧
    (∀ j₀ ∈ J, ∑ j ∈ J.erase j₀, c j < ∑ i ∈ I, maxDemandOn d (J.erase j₀) i)

/-- Definitional unfolding of `IsCriticalPair`. -/
lemma isCriticalPair_def {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    IsCriticalPair c d I J =
      ((∑ i ∈ I, maxDemandOn d J i < ∑ j ∈ J, c j) ∧
        (∀ i ∈ I, maxDemandOn d Finset.univ i = maxDemandOn d J i) ∧
        (∀ j₀ ∈ J, ∑ j ∈ J.erase j₀, c j < ∑ i ∈ I, maxDemandOn d (J.erase j₀) i)) := by rfl

/-- Logical characterization of `IsCriticalPair`. -/
@[simp, grind =]
lemma isCriticalPair_iff {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)} :
    IsCriticalPair c d I J ↔
      (∑ i ∈ I, maxDemandOn d J i < ∑ j ∈ J, c j) ∧
        (∀ i ∈ I, maxDemandOn d Finset.univ i = maxDemandOn d J i) ∧
        (∀ j₀ ∈ J, ∑ j ∈ J.erase j₀, c j < ∑ i ∈ I, maxDemandOn d (J.erase j₀) i) := by rfl

/-- Any critical pair $(I, J)$ has a nonempty facility subset $J$. -/
theorem IsCriticalPair.nonempty_J {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)} (hcrit : IsCriticalPair c d I J) : J.Nonempty := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · have h1 := hcrit.1
    simp only [maxDemandOn_empty, Finset.sum_const_zero, Finset.sum_empty, lt_self_iff_false] at h1
  · exact hne

/-- Any critical pair $(I, J)$ has at least two facilities ($2 \le |J|$). -/
theorem IsCriticalPair.two_le_card_J {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)} (hcrit : IsCriticalPair c d I J) : 2 ≤ J.card := by
  by_contra hlt
  have hpos : 0 < J.card := Finset.card_pos.mpr hcrit.nonempty_J
  obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp (by omega : J.card = 1)
  have h3 := hcrit.2.2 j₀ (Finset.mem_singleton_self j₀)
  simp only [Finset.erase_singleton, Finset.sum_empty, maxDemandOn_empty, Finset.sum_const_zero,
    lt_self_iff_false] at h3

/-- Any critical pair $(I, J)$ has a nonempty customer subset $I$. -/
theorem IsCriticalPair.nonempty_I {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)} (hcrit : IsCriticalPair c d I J) : I.Nonempty := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exfalso
    have hC_pos : 0 < ∑ j ∈ J, c j := by simpa using hcrit.1
    have hlt_each : ∀ j₀ ∈ J, (∑ j ∈ J, c j) - c j₀ < 0 := fun j₀ hj₀ ↦ by
      have h3 : ∑ j ∈ J.erase j₀, c j < 0 := by simpa using hcrit.2.2 j₀ hj₀
      linarith [Finset.add_sum_erase J c hj₀]
    have hsum_neg := Finset.sum_lt_sum_of_nonempty hcrit.nonempty_J hlt_each
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero] at hsum_neg
    have hcard_ge : (2 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hcrit.two_le_card_J
    nlinarith
  · exact hne

/-- Every facility $j_0 \in J$ in a critical pair $(I, J)$ has strictly positive capacity
$c_{j_0} > 0$. -/
theorem IsCriticalPair.c_pos_of_mem {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)} (hcrit : IsCriticalPair c d I J)
    {j₀ : Fin n} (hj₀ : j₀ ∈ J) : 0 < c j₀ := by
  have hJ2 : 2 ≤ J.card := hcrit.two_le_card_J
  have herase_ne : (J.erase j₀).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_erase_add_one hj₀; omega)
  have hmono : ∀ i ∈ I, maxDemandOn d (J.erase j₀) i ≤ maxDemandOn d J i := fun i _ ↦ by
    rw [maxDemandOn_of_nonempty d herase_ne, maxDemandOn_of_nonempty d ⟨j₀, hj₀⟩]
    exact Finset.sup'_mono (d i) (Finset.erase_subset j₀ J) herase_ne
  linarith [Finset.sum_le_sum hmono, hcrit.1, hcrit.2.2 j₀ hj₀, Finset.add_sum_erase J c hj₀]

/-- Explicit `Finset.sup'` characterization of `IsCriticalPair` when $2 \le |J|$. -/
theorem isCriticalPair_iff_sup' {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)} (hJ : 2 ≤ J.card) :
    IsCriticalPair c d I J ↔
      (∑ i ∈ I, J.sup' (Finset.card_pos.mp (by omega)) (d i) < ∑ j ∈ J, c j) ∧
      (∀ i ∈ I, Finset.univ.sup'
          ((Finset.card_pos.mp (by omega) : J.Nonempty).mono (Finset.subset_univ J)) (d i) =
        J.sup' (Finset.card_pos.mp (by omega)) (d i)) ∧
      (∀ j₀ (hj₀ : j₀ ∈ J), ∑ j ∈ J.erase j₀, c j < ∑ i ∈ I, (J.erase j₀).sup'
        (Finset.card_pos.mp (by have := Finset.card_erase_add_one hj₀; omega)) (d i)) := by
  have hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := hJ_ne.mono (Finset.subset_univ J)
  rw [isCriticalPair_iff]
  refine and_congr (by simp_rw [maxDemandOn_of_nonempty d hJ_ne])
    (and_congr (forall₂_congr fun i _ ↦ by
      rw [maxDemandOn_of_nonempty d huniv_ne, maxDemandOn_of_nonempty d hJ_ne]) ?_)
  refine ⟨fun h j₀ hj₀ ↦ ?_, fun h j₀ hj₀ ↦ ?_⟩ <;>
    (have herase_ne : (J.erase j₀).Nonempty :=
      Finset.card_pos.mp (by have := Finset.card_erase_add_one hj₀; omega)
     simpa [maxDemandOn_of_nonempty d herase_ne] using h j₀ hj₀)

/-! ### Critical facet linear functionals, right-hand side, and linear coefficient system -/

private lemma sum_indicator_prod_xy {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n))
    (x : Fin m → Fin n → ℝ) :
    (∑ i : Fin m, ∑ j : Fin n, (if i ∈ I ∧ j ∈ J then (1 : ℝ) else 0) * x i j) =
      ∑ i ∈ I, ∑ j ∈ J, x i j := by
  have h1 : ∀ (i : Fin m) (j : Fin n), (if i ∈ I ∧ j ∈ J then (1 : ℝ) else 0) * x i j =
      if i ∈ I then (if j ∈ J then x i j else 0) else 0 := fun i j ↦ by
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ J <;> simp [hi, hj]
  have h2 : ∀ i : Fin m, (∑ j : Fin n, if i ∈ I then (if j ∈ J then x i j else 0) else 0) =
      if i ∈ I then ∑ j ∈ J, x i j else 0 := fun i ↦ by
    by_cases hi : i ∈ I <;> simp [hi, Finset.sum_ite_mem]
  simp_rw [h1, h2, Finset.sum_ite_mem, Finset.univ_inter]

/-- Continuous linear functional on `XYSpace m n` representing the left-hand side of the critical
demand–capacity competition facet-defining inequality on $\mathrm{conv}(\chi)$. -/
noncomputable def criticalFacetFunctionalXY {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) : StrongDual ℝ (XYSpace m n) :=
  xyLinearFunctional (fun i j ↦ if i ∈ I ∧ j ∈ J then 1 else 0)
    (fun j ↦ if j ∈ J then (∑ j' ∈ J.erase j, c j') - ∑ i ∈ I, maxDemandOn d J i else 0)

/-- Definitional unfolding of `criticalFacetFunctionalXY`. -/
lemma criticalFacetFunctionalXY_def {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    criticalFacetFunctionalXY c d I J =
      xyLinearFunctional (fun i j ↦ if i ∈ I ∧ j ∈ J then 1 else 0)
        (fun j ↦
          if j ∈ J then (∑ j' ∈ J.erase j, c j') - ∑ i ∈ I, maxDemandOn d J i else 0) := by rfl

/-- Coordinate evaluation of `criticalFacetFunctionalXY` on $p = (x, y)$. -/
@[simp, grind =]
theorem criticalFacetFunctionalXY_apply {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (p : XYSpace m n) :
    criticalFacetFunctionalXY c d I J p =
      (∑ i ∈ I, ∑ j ∈ J, p.1 i j) +
        ∑ j ∈ J, ((∑ j' ∈ J.erase j, c j') - ∑ i ∈ I, maxDemandOn d J i) * p.2 j := by
  rw [criticalFacetFunctionalXY_def, xyLinearFunctional_apply, sum_indicator_prod_xy]; congr 1
  have hy : ∀ j : Fin n,
      (if j ∈ J then (∑ j' ∈ J.erase j, c j') - ∑ i ∈ I, maxDemandOn d J i else 0) * p.2 j =
      if j ∈ J then ((∑ j' ∈ J.erase j, c j') - ∑ i ∈ I, maxDemandOn d J i) * p.2 j else 0 :=
    fun j ↦ by split_ifs <;> ring
  simp_rw [hy, Finset.sum_ite_mem, Finset.univ_inter]

/-- Sub-supported lifted continuous linear functional on `XYQSpace m n` for the critical
demand–capacity competition facet-defining inequality on $\mathrm{conv}(\chi^L)$. -/
noncomputable def criticalFacetFunctional {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) : StrongDual ℝ (XYQSpace m n) :=
  liftedSubFunctional I J (fun j ↦ (∑ j' ∈ J.erase j, c j') - ∑ i ∈ I, maxDemandOn d J i) 0

/-- Definitional unfolding of `criticalFacetFunctional`. -/
lemma criticalFacetFunctional_def {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    criticalFacetFunctional c d I J =
      liftedSubFunctional I J
        (fun j ↦ (∑ j' ∈ J.erase j, c j') - ∑ i ∈ I, maxDemandOn d J i) 0 := by rfl

/-- Coordinate evaluation of `criticalFacetFunctional` on $p = (x, y, q)$. -/
@[simp, grind =]
theorem criticalFacetFunctional_apply {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (p : XYQSpace m n) :
    criticalFacetFunctional c d I J p =
      (∑ i ∈ I, ∑ j ∈ J, p.1 i j) +
        ∑ j ∈ J, ((∑ j' ∈ J.erase j, c j') - ∑ i ∈ I, maxDemandOn d J i) * p.2.1 j := by
  rw [criticalFacetFunctional_def, liftedSubFunctional_apply]
  simp only [Pi.zero_apply, zero_mul, add_zero]; exact add_comm _ _

/-- Factorization of `criticalFacetFunctional` through the coordinate projection `projXY m n`. -/
theorem criticalFacetFunctional_eq_comp_projXY {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    criticalFacetFunctional c d I J = (criticalFacetFunctionalXY c d I J).comp (projXY m n) := by
  rw [criticalFacetFunctional_def, criticalFacetFunctionalXY_def,
    liftedSubFunctional_zero_eq_comp_projXY]

/-- Right-hand side $(|J| - 1)\bigl(\sum_{j \in J} c_j - \sum_{i \in I} \max_{j' \in J} d_{ij'}
\bigr)$ of the critical demand–capacity competition inequality. -/
def criticalFacetRHS {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) : ℝ :=
  ((J.card : ℝ) - 1) * ((∑ j ∈ J, c j) - ∑ i ∈ I, maxDemandOn d J i)

/-- Definitional unfolding of `criticalFacetRHS`. -/
lemma criticalFacetRHS_def {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    criticalFacetRHS c d I J =
      ((J.card : ℝ) - 1) * ((∑ j ∈ J, c j) - ∑ i ∈ I, maxDemandOn d J i) := by rfl

/-- Under `IsCriticalPair c d I J`, the right-hand side `criticalFacetRHS c d I J` is strictly
positive. -/
theorem IsCriticalPair.criticalFacetRHS_pos {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)} (hcrit : IsCriticalPair c d I J) :
    0 < criticalFacetRHS c d I J := by
  rw [criticalFacetRHS_def]
  have hcard : (2 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hcrit.two_le_card_J
  exact mul_pos (by linarith) (sub_pos.mpr hcrit.1)

/-- Unique solvability of the $(|J| + 1) \times (|J| + 1)$ tight-slice linear equation system
determining the coefficients $a_j$ ($j \in J$) and right-hand side $b$ of the critical
inequality. -/
theorem critical_coeff_system_iff {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (a : Fin n → ℝ) (b : ℝ) :
    ((∑ i ∈ I, maxDemandOn d J i) + (∑ j ∈ J, a j) = b ∧
      ∀ j ∈ J, (∑ j' ∈ J.erase j, c j') + (∑ j' ∈ J.erase j, a j') = b) ↔
    (b = criticalFacetRHS c d I J ∧
      ∀ j ∈ J, a j = (∑ j' ∈ J.erase j, c j') - ∑ i ∈ I, maxDemandOn d J i) := by
  let D : ℝ := ∑ i ∈ I, maxDemandOn d J i
  let C : ℝ := ∑ j ∈ J, c j
  have hsum_formula : (∀ j ∈ J, a j = (∑ j' ∈ J.erase j, c j') - D) →
      ∑ j ∈ J, a j = (J.card : ℝ) * (C - D) - C := fun ha ↦ by
    have hterm : ∀ j ∈ J, a j = (C - D) - c j := fun j hj ↦ by
      linarith [ha j hj, Finset.add_sum_erase J c hj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hb, ha⟩ ↦ ?_⟩
  · have ha : ∀ j ∈ J, a j = (∑ j' ∈ J.erase j, c j') - D := fun j hj ↦ by
      linarith [h2 j hj, Finset.add_sum_erase J a hj]
    refine ⟨?_, ha⟩
    rw [criticalFacetRHS_def]; change b = ((J.card : ℝ) - 1) * (C - D)
    linarith [hsum_formula ha]
  · have h1 : D + ∑ j ∈ J, a j = b := by
      rw [hb, criticalFacetRHS_def, hsum_formula ha]
      change D + ((J.card : ℝ) * (C - D) - C) = ((J.card : ℝ) - 1) * (C - D); ring
    exact ⟨h1, fun j hj ↦ by linarith [ha j hj, Finset.add_sum_erase J a hj]⟩

/-! ### Step A: Validity of the critical inequality on `convexHull ℝ (chiL c d)` -/

/-- Under nonnegative demands $d_{ij} \ge 0$ and the critical competition condition
`IsCriticalPair c d I J`, the critical inequality is valid for $\mathrm{conv}(\chi^L)$. -/
theorem isValidInequality_critical_chiL {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)}
    (hd : ∀ i j, 0 ≤ d i j) (hcrit : IsCriticalPair c d I J) :
    IsValidInequality (convexHull ℝ (chiL c d)) (criticalFacetFunctional c d I J)
      (criticalFacetRHS c d I J) := by
  classical
  rw [isValidInequality_convexHull_iff]; intro p hp
  rw [criticalFacetFunctional_apply, criticalFacetRHS_def]
  obtain ⟨hcap, hdmd, hq1, _, hxnn, hqnn, hy⟩ := mem_chiL_iff.mp hp
  let C : ℝ := ∑ j ∈ J, c j
  let D : ℝ := ∑ i ∈ I, maxDemandOn d J i
  let J₀ : Finset (Fin n) := J.filter (fun j ↦ p.2.1 j = 0)
  let J₁ : Finset (Fin n) := J.filter (fun j ↦ p.2.1 j = 1)
  have hdisj : Disjoint J₀ J₁ := Finset.disjoint_left.mpr fun j hj0 hj1 ↦ by
    linarith [(Finset.mem_filter.mp hj0).2, (Finset.mem_filter.mp hj1).2]
  have hunion : J₀ ∪ J₁ = J := by
    ext j; simp only [J₀, J₁, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hj ↦ ?_⟩
    rcases isBinaryVec_iff.mp hy j with h0 | h1
    · exact Or.inl ⟨hj, h0⟩
    · exact Or.inr ⟨hj, h1⟩
  have hcard : (J.card : ℝ) = (J₀.card : ℝ) + (J₁.card : ℝ) := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  let wy : Fin n → ℝ := fun j ↦ ((∑ j' ∈ J.erase j, c j') - D) * p.2.1 j
  have hy_sum : (∑ j ∈ J, wy j) = (J₁.card : ℝ) * (C - D) - ∑ j ∈ J₁, c j := by
    rw [← hunion, Finset.sum_union hdisj]
    have h0_sum : (∑ j ∈ J₀, wy j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [wy, (Finset.mem_filter.mp hj).2]
    have h1_sum : (∑ j ∈ J₁, wy j) = ∑ j ∈ J₁, ((C - D) - c j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        obtain ⟨hjJ, hy1⟩ := Finset.mem_filter.mp hj
        dsimp [wy]; rw [hy1, mul_one]; linarith [Finset.add_sum_erase J c hjJ]
    rw [h0_sum, zero_add, h1_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  change (∑ i ∈ I, ∑ j ∈ J, p.1 i j) + ∑ j ∈ J, wy j ≤ ((J.card : ℝ) - 1) * (C - D)
  rw [hy_sum, hcard]
  rcases J₀.eq_empty_or_nonempty with hJ₀_empty | hJ₀_ne
  · have hJ₁_eq : J₁ = J := by simpa [hJ₀_empty] using hunion
    rw [hJ₀_empty, Finset.card_empty, Nat.cast_zero, hJ₁_eq]
    have hx_le_D : ∑ i ∈ I, ∑ j ∈ J, p.1 i j ≤ D := Finset.sum_le_sum fun i hi ↦ by
      have hM_nn : 0 ≤ maxDemandOn d Finset.univ i := maxDemandOn_nonneg fun j _ ↦ hd i j
      calc ∑ j ∈ J, p.1 i j
          ≤ ∑ j : Fin n, p.1 i j := Finset.sum_le_univ_sum_of_nonneg fun j ↦ hxnn i j
        _ ≤ ∑ j : Fin n, d i j * p.2.2 i j := hdmd i
        _ ≤ ∑ j : Fin n, maxDemandOn d Finset.univ i * p.2.2 i j := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (le_maxDemandOn (Finset.mem_univ j)) (hqnn i j)
        _ = maxDemandOn d Finset.univ i * ∑ j : Fin n, p.2.2 i j := (Finset.mul_sum _ _ _).symm
        _ ≤ maxDemandOn d Finset.univ i * 1 := mul_le_mul_of_nonneg_left (hq1 i) hM_nn
        _ = maxDemandOn d J i := by rw [mul_one, hcrit.2.1 i hi]
    change (∑ i ∈ I, ∑ j ∈ J, p.1 i j) + ((J.card : ℝ) * (C - D) - C) ≤
      (0 + (J.card : ℝ) - 1) * (C - D); linarith
  · have hJ₀_card : (1 : ℝ) ≤ (J₀.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hJ₀_ne
    have hslack_nn : 0 ≤ ((J₀.card : ℝ) - 1) * (C - D) :=
      mul_nonneg (by linarith) (sub_pos.mpr hcrit.1).le
    have hx_le_cap : ∑ i ∈ I, ∑ j ∈ J, p.1 i j ≤ ∑ j ∈ J₁, c j := by
      rw [Finset.sum_comm, ← hunion, Finset.sum_union hdisj]
      have hx0 : (∑ j ∈ J₀, ∑ i ∈ I, p.1 i j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
        have hcol0 : ∑ k : Fin m, p.1 k j = 0 := le_antisymm
          (by simpa [(Finset.mem_filter.mp hj).2] using hcap j)
          (Finset.sum_nonneg fun k _ ↦ hxnn k j)
        exact Finset.sum_eq_zero fun i _ ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hxnn k j).mp hcol0 i (Finset.mem_univ i)
      have hx1 : (∑ j ∈ J₁, ∑ i ∈ I, p.1 i j) ≤ ∑ j ∈ J₁, c j := Finset.sum_le_sum fun j hj ↦
        (Finset.sum_le_univ_sum_of_nonneg fun i ↦ hxnn i j).trans
          ((hcap j).trans_eq (by rw [(Finset.mem_filter.mp hj).2, mul_one]))
      linarith
    linarith

/-- Pointwise coordinate form of the critical valid inequality on $\mathrm{conv}(\chi^L)$ expressed
directly via `Finset.sup'`. -/
theorem critical_le_of_mem_convexHull_chiL {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)}
    (hd : ∀ i j, 0 ≤ d i j) (hcrit : IsCriticalPair c d I J)
    {p : XYQSpace m n} (hp : p ∈ convexHull ℝ (chiL c d)) :
    (∑ i ∈ I, ∑ j ∈ J, p.1 i j) +
      ∑ j ∈ J, ((∑ j' ∈ J.erase j, c j') - ∑ i ∈ I, J.sup' hcrit.nonempty_J (d i)) * p.2.1 j ≤
      ((J.card : ℝ) - 1) * ((∑ j ∈ J, c j) - ∑ i ∈ I, J.sup' hcrit.nonempty_J (d i)) := by
  have hval := isValidInequality_critical_chiL hd hcrit p hp
  rw [criticalFacetFunctional_apply, criticalFacetRHS_def] at hval
  simpa [maxDemandOn_of_nonempty d hcrit.nonempty_J] using hval

/-! ### Step B: Full-support critical sub-instance tight points, perturbations, and facetness -/

private def eXVec {m n : ℕ} (i : Fin m) (j : Fin n) (r : ℝ) : XYQSpace m n :=
  (Pi.single i (Pi.single j r), 0, 0)
private def eYVec {m n : ℕ} (j : Fin n) (r : ℝ) : XYQSpace m n := (0, Pi.single j r, 0)
private def eQVec {m n : ℕ} (i : Fin m) (j : Fin n) (r : ℝ) : XYQSpace m n :=
  (0, 0, Pi.single i (Pi.single j r))

private lemma matSingle_eq_ite {m n : ℕ} (i i' : Fin m) (j j' : Fin n) (r : ℝ) :
    (Pi.single i (Pi.single j r) : Fin m → Fin n → ℝ) i' j' =
      if i' = i ∧ j' = j then r else 0 := by
  by_cases hi : i' = i
  · subst hi; rw [Pi.single_eq_same]
    by_cases hj : j' = j
    · subst hj; simp
    · rw [Pi.single_eq_of_ne hj]; simp [hj]
  · rw [Pi.single_eq_of_ne hi]; simp [hi]

private lemma sum_col_single {m n : ℕ} (i : Fin m) (j j' : Fin n) (r : ℝ) :
    (∑ i' : Fin m, (Pi.single i (Pi.single j r) : Fin m → Fin n → ℝ) i' j') =
      if j' = j then r else 0 := by
  rw [Finset.sum_eq_single i (fun i' _ hne ↦ by simp [matSingle_eq_ite, hne])
    (fun h ↦ False.elim (h (Finset.mem_univ i)))]; simp [matSingle_eq_ite]

private lemma sum_row_single {m n : ℕ} (i i' : Fin m) (j : Fin n) (r : ℝ) :
    (∑ j' : Fin n, (Pi.single i (Pi.single j r) : Fin m → Fin n → ℝ) i' j') =
      if i' = i then r else 0 := by
  rw [Finset.sum_eq_single j (fun j' _ hne ↦ by simp [matSingle_eq_ite, hne])
    (fun h ↦ False.elim (h (Finset.mem_univ j)))]; simp [matSingle_eq_ite]

private lemma xyq_eq_sum_basis {m n : ℕ} (p : XYQSpace m n) :
    p = (∑ i : Fin m, ∑ j : Fin n, p.1 i j • eXVec i j 1) + (∑ j : Fin n, p.2.1 j • eYVec j 1) +
        (∑ i : Fin m, ∑ j : Fin n, p.2.2 i j • eQVec i j 1) := by
  refine Prod.ext (funext fun i' ↦ funext fun j' ↦ ?_)
    (Prod.ext (funext fun j' ↦ ?_) (funext fun i' ↦ funext fun j' ↦ ?_))
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, eXVec, eYVec, eQVec, smul_zero,
      Finset.sum_const_zero, add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      matSingle_eq_ite]
    rw [Finset.sum_eq_single i' (fun i _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ i'))),
      Finset.sum_eq_single j' (fun _ _ hne ↦ by simp [hne.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ j')))]; simp
  · simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Prod.smul_snd,
      Prod.smul_fst, eXVec, eYVec, eQVec, smul_zero, Finset.sum_const_zero, zero_add, add_zero,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j' (fun _ _ hne ↦ by rw [Pi.single_eq_of_ne hne.symm, mul_zero])
      (fun h ↦ False.elim (h (Finset.mem_univ j')))]; simp
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, eXVec, eYVec, eQVec, smul_zero,
      Finset.sum_const_zero, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      matSingle_eq_ite]
    rw [Finset.sum_eq_single i' (fun i _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ i'))),
      Finset.sum_eq_single j' (fun _ _ hne ↦ by simp [hne.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ j')))]; simp

private lemma mem_chiL_and_tight_of_x_exchange {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {p : XYQSpace m n} {b : ℝ} (hp : p ∈ chiL c d)
    (htight : criticalFacetFunctional c d Finset.univ Finset.univ p = b)
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (hne : ¬ (i₁ = i₂ ∧ j₁ = j₂)) (hx_pos : 0 < p.1 i₂ j₂)
    (hcol : j₁ = j₂ ∨ ∑ i : Fin m, p.1 i j₁ < c j₁ * p.2.1 j₁)
    (hrow : i₁ = i₂ ∨ ∑ j : Fin n, p.1 i₁ j < ∑ j : Fin n, d i₁ j * p.2.2 i₁ j) :
    ∃ ε > 0, p + (eXVec i₁ j₁ ε - eXVec i₂ j₂ ε) ∈ chiL c d ∧
      criticalFacetFunctional c d Finset.univ Finset.univ
        (p + (eXVec i₁ j₁ ε - eXVec i₂ j₂ ε)) = b := by
  obtain ⟨hcap, hdmd, hq1, hqy, hxnn, hqnn, hbin⟩ := mem_chiL_iff.mp hp
  let εc : ℝ := if j₁ = j₂ then 1 else (c j₁ * p.2.1 j₁ - ∑ i : Fin m, p.1 i j₁) / 2
  let εr : ℝ := if i₁ = i₂ then 1
    else ((∑ j : Fin n, d i₁ j * p.2.2 i₁ j) - ∑ j : Fin n, p.1 i₁ j) / 2
  have hεc_pos : 0 < εc := by
    dsimp [εc]; split_ifs with hj; exacts [zero_lt_one, by linarith [hcol.resolve_left hj]]
  have hεr_pos : 0 < εr := by
    dsimp [εr]; split_ifs with hi; exacts [zero_lt_one, by linarith [hrow.resolve_left hi]]
  let ε : ℝ := min (p.1 i₂ j₂ / 2) (min εc εr)
  have hε_pos : 0 < ε := lt_min (half_pos hx_pos) (lt_min hεc_pos hεr_pos)
  have hε_x : ε ≤ p.1 i₂ j₂ / 2 := min_le_left _ _
  have hε_c : ε ≤ εc := (min_le_right _ _).trans (min_le_left _ _)
  have hε_r : ε ≤ εr := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε_pos, ?_, ?_⟩
  · rw [mem_chiL_iff]
    refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun i ↦ by simpa [eXVec] using hq1 i,
      fun i j ↦ by simpa [eXVec] using hqy i j, fun i j ↦ ?_,
      fun i j ↦ by simpa [eXVec] using hqnn i j, fun j ↦ by simpa [eXVec] using hbin j⟩
    · change (∑ i : Fin m, (p.1 i j +
        ((Pi.single i₁ (Pi.single j₁ ε) : Fin m → Fin n → ℝ) i j -
          (Pi.single i₂ (Pi.single j₂ ε) : Fin m → Fin n → ℝ) i j))) ≤ c j * (p.2.1 j + (0 - 0))
      simp_rw [← add_sub_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_col_single,
        sub_zero, add_zero]
      by_cases hj12 : j₁ = j₂
      · subst hj12; split_ifs <;> linarith [hcap j]
      · by_cases hj1 : j = j₁
        · subst hj1; simp only [↓reduceIte, hj12, sub_zero]
          dsimp [εc] at hε_c; rw [ite_eq_right hj12] at hε_c; linarith [hcol.resolve_left hj12]
        · simp only [hj1, ↓reduceIte, add_zero]; split_ifs <;> linarith [hcap j]
    · change (∑ j : Fin n, (p.1 i j +
        ((Pi.single i₁ (Pi.single j₁ ε) : Fin m → Fin n → ℝ) i j -
          (Pi.single i₂ (Pi.single j₂ ε) : Fin m → Fin n → ℝ) i j))) ≤
        ∑ j : Fin n, d i j * (p.2.2 i j + (0 - 0))
      simp_rw [← add_sub_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_row_single,
        sub_zero, add_zero]
      by_cases hi12 : i₁ = i₂
      · subst hi12; split_ifs <;> linarith [hdmd i]
      · by_cases hi1 : i = i₁
        · subst hi1; simp only [↓reduceIte, hi12, sub_zero]
          dsimp [εr] at hε_r; rw [ite_eq_right hi12] at hε_r; linarith [hrow.resolve_left hi12]
        · simp only [hi1, ↓reduceIte, add_zero]; split_ifs <;> linarith [hdmd i]
    · change 0 ≤ p.1 i j +
        ((Pi.single i₁ (Pi.single j₁ ε) : Fin m → Fin n → ℝ) i j -
          (Pi.single i₂ (Pi.single j₂ ε) : Fin m → Fin n → ℝ) i j)
      rw [matSingle_eq_ite, matSingle_eq_ite]
      by_cases h2 : i = i₂ ∧ j = j₂
      · rcases h2 with ⟨rfl, rfl⟩
        have hnot1 : ¬ (i = i₁ ∧ j = j₁) := fun h ↦ hne ⟨h.1.symm, h.2.symm⟩
        simp only [hnot1, ↓reduceIte, and_self]; linarith
      · simp only [h2, ↓reduceIte, sub_zero]; split_ifs <;> linarith [hxnn i j]
  · rw [map_add, htight, map_sub, criticalFacetFunctional_apply, criticalFacetFunctional_apply]
    simp only [eXVec, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    have hsum1 : (∑ i : Fin m, ∑ j : Fin n,
        (Pi.single i₁ (Pi.single j₁ ε) : Fin m → Fin n → ℝ) i j) = ε := by
      simp_rw [sum_row_single]; simp
    have hsum2 : (∑ i : Fin m, ∑ j : Fin n,
        (Pi.single i₂ (Pi.single j₂ ε) : Fin m → Fin n → ℝ) i j) = ε := by
      simp_rw [sum_row_single]; simp
    rw [hsum1, hsum2, sub_self, add_zero]

private lemma sum_mul_ite_eq {n : ℕ} (k : Fin n) (r : ℝ) (f : Fin n → ℝ) :
    (∑ j : Fin n, f j * (if j = k then r else 0)) = f k * r := by
  rw [Finset.sum_eq_single k (fun j _ hne ↦ by simp [hne])
    (fun h ↦ False.elim (h (Finset.mem_univ k)))]; simp

private lemma sum_ite_eq_val {n : ℕ} (k : Fin n) (r : ℝ) :
    (∑ j : Fin n, if j = k then r else 0) = r := by
  rw [Finset.sum_eq_single k (fun j _ hne ↦ by simp [hne])
    (fun h ↦ False.elim (h (Finset.mem_univ k)))]; simp

private noncomputable def allOpenTightPoint {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (hcrit : IsCriticalPair c d Finset.univ Finset.univ) : XYQSpace m n :=
  let huniv : (Finset.univ : Finset (Fin n)).Nonempty := hcrit.nonempty_J
  let C : ℝ := ∑ j : Fin n, c j
  let k₀ : Fin m → Fin n := fun i ↦ (Finset.exists_mem_eq_sup' huniv (d i)).choose
  (fun i j ↦ maxDemandOn d Finset.univ i * (c j / C), fun _ ↦ 1,
   fun i j ↦ if j = k₀ i then 1 else 0)

private lemma allOpenTightPoint_props {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    (hd : ∀ i j, 0 < d i j) (hcrit : IsCriticalPair c d Finset.univ Finset.univ) :
    let p0 := allOpenTightPoint c d hcrit
    p0 ∈ chiL c d ∧ criticalFacetFunctional c d Finset.univ Finset.univ p0 =
      criticalFacetRHS c d Finset.univ Finset.univ ∧
      (∀ j : Fin n, p0.2.1 j = 1 ∧ ∑ i : Fin m, p0.1 i j < c j) ∧
      (∀ (i : Fin m) {j₁ j₂ : Fin n}, j₁ ≠ j₂ →
        ∃ ε > 0, p0 + (eXVec i j₁ ε - eXVec i j₂ ε) ∈ chiL c d ∧
          criticalFacetFunctional c d Finset.univ Finset.univ
            (p0 + (eXVec i j₁ ε - eXVec i j₂ ε)) =
            criticalFacetRHS c d Finset.univ Finset.univ) := by
  intro p0; have huniv := hcrit.nonempty_J
  have hc : ∀ j : Fin n, 0 < c j := fun j ↦ hcrit.c_pos_of_mem (Finset.mem_univ j)
  let C : ℝ := ∑ j : Fin n, c j; let D : ℝ := ∑ i : Fin m, maxDemandOn d Finset.univ i
  have hC_pos : 0 < C := Finset.sum_pos (fun j _ ↦ hc j) huniv
  have hDi_pos : ∀ i : Fin m, 0 < maxDemandOn d Finset.univ i := fun i ↦ by
    obtain ⟨j₀, hj₀⟩ := huniv; exact (hd i j₀).trans_le (le_maxDemandOn hj₀)
  let k₀ : Fin m → Fin n := fun i ↦ (Finset.exists_mem_eq_sup' huniv (d i)).choose
  have hk₀_eq : ∀ i : Fin m, d i (k₀ i) = maxDemandOn d Finset.univ i := fun i ↦ by
    rw [maxDemandOn_of_nonempty d huniv]
    exact (Finset.exists_mem_eq_sup' huniv (d i)).choose_spec.2.symm
  have hx_row : ∀ i : Fin m, (∑ j : Fin n, p0.1 i j) = maxDemandOn d Finset.univ i := fun i ↦ by
    change (∑ j : Fin n, maxDemandOn d Finset.univ i * (c j / C)) = maxDemandOn d Finset.univ i
    rw [← Finset.mul_sum, ← Finset.sum_div, div_self hC_pos.ne', mul_one]
  have hx_col_lt : ∀ j : Fin n, (∑ i : Fin m, p0.1 i j) < c j := fun j ↦ by
    change (∑ i : Fin m, maxDemandOn d Finset.univ i * (c j / C)) < c j; rw [← Finset.sum_mul]
    exact (mul_lt_mul_of_pos_right hcrit.1 (div_pos (hc j) hC_pos)).trans_eq
      (mul_div_cancel₀ (c j) hC_pos.ne')
  have hq_dmd : ∀ i : Fin m, (∑ j : Fin n, d i j * p0.2.2 i j) = maxDemandOn d Finset.univ i :=
    fun i ↦ by
      change (∑ j : Fin n, d i j * (if j = k₀ i then (1 : ℝ) else 0)) = _
      rw [sum_mul_ite_eq, mul_one, hk₀_eq i]
  have hq_sum : ∀ i : Fin m, (∑ j : Fin n, p0.2.2 i j) = 1 := fun i ↦ sum_ite_eq_val (k₀ i) 1
  have hp0_mem : p0 ∈ chiL c d := mem_chiL_iff.mpr
    ⟨fun j ↦ by simpa [p0, allOpenTightPoint] using (hx_col_lt j).le,
     fun i ↦ by rw [hx_row i, hq_dmd i], fun i ↦ (hq_sum i).le,
     fun i j ↦ by change (if j = k₀ i then (1 : ℝ) else 0) ≤ 1; split_ifs <;> norm_num,
     fun i j ↦ mul_nonneg (hDi_pos i).le (div_nonneg (hc j).le hC_pos.le),
     fun i j ↦ by change 0 ≤ (if j = k₀ i then (1 : ℝ) else 0); split_ifs <;> norm_num,
     fun _ ↦ Or.inr rfl⟩
  have hp0_tight : criticalFacetFunctional c d Finset.univ Finset.univ p0 =
      criticalFacetRHS c d Finset.univ Finset.univ := by
    rw [criticalFacetFunctional_apply]
    have hx_tot : (∑ i : Fin m, ∑ j : Fin n, p0.1 i j) = D := by simp_rw [hx_row]; rfl
    have hcoeff := (critical_coeff_system_iff c d Finset.univ Finset.univ
      (fun j ↦ (∑ j' ∈ Finset.univ.erase j, c j') - D)
      (criticalFacetRHS c d Finset.univ Finset.univ)).mpr ⟨rfl, fun _ _ ↦ rfl⟩
    have hy1 : ∀ j : Fin n, p0.2.1 j = 1 := fun _ ↦ rfl
    simp_rw [hy1, mul_one]; rw [hx_tot]; exact hcoeff.1
  exact ⟨hp0_mem, hp0_tight, fun j ↦ ⟨rfl, hx_col_lt j⟩, fun i₀ {j₁ j₂} hj₁₂ ↦
    mem_chiL_and_tight_of_x_exchange hp0_mem hp0_tight (fun h ↦ hj₁₂ h.2)
      (mul_pos (hDi_pos i₀) (div_pos (hc j₂) hC_pos))
      (Or.inr (by simpa [p0, allOpenTightPoint] using hx_col_lt j₁)) (Or.inl rfl)⟩

private lemma univ_erase_nonempty_of_isCriticalPair {m n : ℕ} {c : Fin n → ℝ}
    {d : Fin m → Fin n → ℝ} (hcrit : IsCriticalPair c d Finset.univ Finset.univ) (j₀ : Fin n) :
    (Finset.univ.erase j₀).Nonempty := by
  have h2 := hcrit.two_le_card_J; have hcard := Finset.card_erase_add_one (Finset.mem_univ j₀)
  exact Finset.card_pos.mp (by omega)

private noncomputable def singleClosedTightPoint {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (hcrit : IsCriticalPair c d Finset.univ Finset.univ) (j₀ : Fin n) : XYQSpace m n :=
  let S₀ := Finset.univ.erase j₀; have hS₀ := univ_erase_nonempty_of_isCriticalPair hcrit j₀
  let C₀ : ℝ := ∑ j ∈ S₀, c j; let D₀ : ℝ := ∑ i : Fin m, maxDemandOn d S₀ i
  let k₁ : Fin m → Fin n := fun i ↦ (Finset.exists_mem_eq_sup' hS₀ (d i)).choose
  (fun i j ↦ if j = j₀ then 0 else (maxDemandOn d S₀ i / D₀) * c j,
   fun j ↦ if j = j₀ then 0 else 1, fun i j ↦ if j = k₁ i then (C₀ / D₀ + 1) / 2 else 0)

private lemma singleClosedTightPoint_props {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    (hd : ∀ i j, 0 < d i j) (hcrit : IsCriticalPair c d Finset.univ Finset.univ) (j₀ : Fin n) :
    let p1 := singleClosedTightPoint c d hcrit j₀
    p1 ∈ chiL c d ∧ criticalFacetFunctional c d Finset.univ Finset.univ p1 =
      criticalFacetRHS c d Finset.univ Finset.univ ∧
      p1.2.1 j₀ = 0 ∧ (∀ i : Fin m, ∑ j : Fin n, p1.2.2 i j < 1) ∧
      (∀ (i₁ : Fin m) {j₁ : Fin n}, j₁ ≠ j₀ → ∃ ε > 0, p1 + eQVec i₁ j₁ ε ∈ chiL c d ∧
        criticalFacetFunctional c d Finset.univ Finset.univ (p1 + eQVec i₁ j₁ ε) =
          criticalFacetRHS c d Finset.univ Finset.univ) ∧
      (∀ {i₁ i₂ : Fin m} {j₁ : Fin n}, i₁ ≠ i₂ → j₁ ≠ j₀ →
        ∃ ε > 0, p1 + (eXVec i₁ j₁ ε - eXVec i₂ j₁ ε) ∈ chiL c d ∧
          criticalFacetFunctional c d Finset.univ Finset.univ
            (p1 + (eXVec i₁ j₁ ε - eXVec i₂ j₁ ε)) =
            criticalFacetRHS c d Finset.univ Finset.univ) := by
  intro p1; let S₀ := Finset.univ.erase j₀
  have hS₀ := univ_erase_nonempty_of_isCriticalPair hcrit j₀
  have hc : ∀ j : Fin n, 0 < c j := fun j ↦ hcrit.c_pos_of_mem (Finset.mem_univ j)
  let C₀ : ℝ := ∑ j ∈ S₀, c j
  let D₀ : ℝ := ∑ i : Fin m, maxDemandOn d S₀ i
  have hC₀_pos : 0 < C₀ := Finset.sum_pos (fun j _ ↦ hc j) hS₀
  have hD₀i_pos : ∀ i : Fin m, 0 < maxDemandOn d S₀ i := fun i ↦ by
    obtain ⟨j₁, hj₁⟩ := hS₀; exact (hd i j₁).trans_le (le_maxDemandOn hj₁)
  have hD₀_pos : 0 < D₀ := Finset.sum_pos (fun i _ ↦ hD₀i_pos i) hcrit.nonempty_I
  have hratio_pos : 0 < C₀ / D₀ := div_pos hC₀_pos hD₀_pos
  have hratio_lt1 : C₀ / D₀ < 1 := (div_lt_one hD₀_pos).mpr (hcrit.2.2 j₀ (Finset.mem_univ j₀))
  let θ : ℝ := (C₀ / D₀ + 1) / 2
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have hθ_gt : C₀ / D₀ < θ := by dsimp [θ]; linarith
  have hθ_lt1 : θ < 1 := by dsimp [θ]; linarith
  let k₁ : Fin m → Fin n := fun i ↦ (Finset.exists_mem_eq_sup' hS₀ (d i)).choose
  have hk₁_ne : ∀ i, k₁ i ≠ j₀ := fun i ↦
    (Finset.mem_erase.mp (Finset.exists_mem_eq_sup' hS₀ (d i)).choose_spec.1).1
  have hk₁_eq : ∀ i, d i (k₁ i) = maxDemandOn d S₀ i := fun i ↦
    (Finset.exists_mem_eq_sup' hS₀ (d i)).choose_spec.2.symm.trans
      (maxDemandOn_of_nonempty d hS₀ i).symm
  have hx_col : ∀ j : Fin n, (∑ i : Fin m, p1.1 i j) = c j * p1.2.1 j := fun j ↦
    if hj : j = j₀ then by
      change (∑ _ : Fin m, if j = j₀ then (0 : ℝ) else _) = c j * (if j = j₀ then 0 else 1)
      simp [hj]
    else by
      change (∑ i : Fin m, if j = j₀ then (0 : ℝ) else (maxDemandOn d S₀ i / D₀) * c j) =
        c j * (if j = j₀ then 0 else 1)
      simp only [hj, ↓reduceIte, mul_one, ← Finset.sum_mul, ← Finset.sum_div]
      change (D₀ / D₀) * c j = c j; rw [div_self hD₀_pos.ne', one_mul]
  have hx_row : ∀ i : Fin m, (∑ j : Fin n, p1.1 i j) = maxDemandOn d S₀ i * (C₀ / D₀) := fun i ↦ by
    change (∑ j : Fin n, if j = j₀ then (0 : ℝ) else (maxDemandOn d S₀ i / D₀) * c j) = _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hrest : (∑ j ∈ S₀, (if j = j₀ then (0 : ℝ) else (maxDemandOn d S₀ i / D₀) * c j)) =
        (maxDemandOn d S₀ i / D₀) * C₀ := by
      rw [Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_erase.mp hj).1, ← Finset.mul_sum]
    simp only [↓reduceIte, zero_add]; rw [hrest]; ring
  have hq_dmd : ∀ i : Fin m, (∑ j : Fin n, d i j * p1.2.2 i j) = maxDemandOn d S₀ i * θ :=
    fun i ↦ by
      change (∑ j : Fin n, d i j * (if j = k₁ i then θ else 0)) = _; rw [sum_mul_ite_eq, hk₁_eq i]
  have hx_lt_dq : ∀ i : Fin m, (∑ j : Fin n, p1.1 i j) < ∑ j : Fin n, d i j * p1.2.2 i j :=
    fun i ↦ by rw [hx_row i, hq_dmd i]; exact mul_lt_mul_of_pos_left hθ_gt (hD₀i_pos i)
  have hq_sum : ∀ i : Fin m, (∑ j : Fin n, p1.2.2 i j) = θ := fun i ↦ sum_ite_eq_val (k₁ i) θ
  have hp1_mem : p1 ∈ chiL c d := by
    rw [mem_chiL_iff]
    refine ⟨fun j ↦ (hx_col j).le, fun i ↦ (hx_lt_dq i).le, fun i ↦ (hq_sum i).trans_le hθ_lt1.le,
      fun i j ↦ ?_, fun i j ↦ ?_,
      fun i j ↦ by change 0 ≤ (if j = k₁ i then θ else 0); split_ifs <;> linarith,
      fun j ↦ by
        change (if j = j₀ then (0 : ℝ) else 1) = 0 ∨ (if j = j₀ then (0 : ℝ) else 1) = 1
        split_ifs <;> simp⟩
    · change (if j = k₁ i then θ else 0) ≤ (if j = j₀ then 0 else 1)
      by_cases hjk : j = k₁ i
      · subst hjk; simp [hk₁_ne i, hθ_lt1.le]
      · simp only [hjk, ↓reduceIte]; split_ifs <;> norm_num
    · change 0 ≤ (if j = j₀ then 0 else (maxDemandOn d S₀ i / D₀) * c j)
      split_ifs; exacts [le_rfl, mul_nonneg (div_nonneg (hD₀i_pos i).le hD₀_pos.le) (hc j).le]
  have hy_split : ∀ g : Fin n → ℝ, (∑ j : Fin n, g j * p1.2.1 j) = ∑ j ∈ S₀, g j := fun g ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hy0 : p1.2.1 j₀ = 0 := by simp [p1, singleClosedTightPoint]
    rw [hy0, mul_zero, zero_add]; exact Finset.sum_congr rfl fun j hj ↦ by
      have hy1 : p1.2.1 j = 1 := by simp [p1, singleClosedTightPoint, (Finset.mem_erase.mp hj).1]
      rw [hy1, mul_one]
  have hp1_tight : criticalFacetFunctional c d Finset.univ Finset.univ p1 =
      criticalFacetRHS c d Finset.univ Finset.univ := by
    rw [criticalFacetFunctional_apply]
    have hx_tot : (∑ i : Fin m, ∑ j : Fin n, p1.1 i j) = C₀ := by
      rw [Finset.sum_comm]; simp_rw [hx_col]; exact hy_split c
    have hcoeff := (critical_coeff_system_iff c d Finset.univ Finset.univ
      (fun j ↦ (∑ j' ∈ Finset.univ.erase j, c j') - ∑ i : Fin m, maxDemandOn d Finset.univ i)
      (criticalFacetRHS c d Finset.univ Finset.univ)).mpr ⟨rfl, fun _ _ ↦ rfl⟩
    rw [hx_tot, hy_split]; exact hcoeff.2 j₀ (Finset.mem_univ j₀)
  refine ⟨hp1_mem, hp1_tight, by simp [p1, singleClosedTightPoint],
    fun i ↦ by rw [hq_sum i]; exact hθ_lt1, fun i₁ {j₁} hj₁ ↦ ?_, fun {i₁ i₂ j₁} hi₁₂ hj₁ ↦ ?_⟩
  · let ε : ℝ := (1 - θ) / 2
    refine ⟨ε, by dsimp [ε]; linarith,
      mem_chiL_iff.mpr ⟨fun j ↦ by simpa [eQVec] using (hx_col j).le, fun i ↦ ?_, fun i ↦ ?_,
        fun i j ↦ ?_, fun i j ↦ by simpa [eQVec] using hp1_mem.2.2.2.2.1 i j,
        fun i j ↦ ?_, fun j ↦ by simpa [eQVec] using hp1_mem.2.2.2.2.2.2 j⟩,
      by rw [map_add, hp1_tight, criticalFacetFunctional_apply]; simp [eQVec]⟩
    · simp only [Prod.fst_add, Prod.snd_add, eQVec, Pi.add_apply, Pi.zero_apply, add_zero]
      refine (hx_lt_dq i).le.trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hnn : 0 ≤ (Pi.single i₁ (Pi.single j₁ ε) : Fin m → Fin n → ℝ) i j := by
        rw [matSingle_eq_ite]; dsimp [ε]; split_ifs <;> linarith
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnn) (hd i j).le
    · simp only [Prod.snd_add, eQVec, Pi.add_apply]
      rw [Finset.sum_add_distrib, hq_sum i, sum_row_single]; dsimp only [ε]; split_ifs <;> linarith
    · simp only [Prod.snd_add, Prod.fst_add, eQVec, Pi.add_apply, Pi.zero_apply, add_zero,
        matSingle_eq_ite]; split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        have hy1 : p1.2.1 j = 1 := by simp [p1, singleClosedTightPoint, hj₁]
        have hq_le : p1.2.2 i j ≤ θ := by
          change (if j = k₁ i then θ else 0) ≤ θ; split_ifs <;> linarith
        rw [hy1]; dsimp only [ε]; linarith
      · simpa using hp1_mem.2.2.2.1 i j
    · simp only [Prod.snd_add, eQVec, Pi.add_apply, matSingle_eq_ite]
      have hnn := hp1_mem.2.2.2.2.2.1 i j; dsimp [ε]; split_ifs <;> linarith
  · have hx_pos : 0 < p1.1 i₂ j₁ := by
      change 0 < (if j₁ = j₀ then 0 else (maxDemandOn d S₀ i₂ / D₀) * c j₁)
      rw [ite_eq_right hj₁]; exact mul_pos (div_pos (hD₀i_pos i₂) hD₀_pos) (hc j₁)
    exact mem_chiL_and_tight_of_x_exchange hp1_mem hp1_tight (fun h ↦ hi₁₂ h.1) hx_pos
      (Or.inl rfl) (Or.inr (hx_lt_dq i₁))

/-- On a full-support critical instance $(I, J) = ([m], [n])$, the critical inequality defines a
facet of $\mathrm{conv}(\chi^L)$. -/
private theorem isFacetDefiningInequality_critical_fullSupport {m n : ℕ}
    {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    (hd : ∀ i j, 0 < d i j) (hcrit : IsCriticalPair c d Finset.univ Finset.univ) :
    IsFacetDefiningInequality (convexHull ℝ (chiL c d))
      (criticalFacetFunctional c d Finset.univ Finset.univ)
      (criticalFacetRHS c d Finset.univ Finset.univ) := by
  let P := convexHull ℝ (chiL c d)
  let L := criticalFacetFunctional c d Finset.univ Finset.univ
  let b := criticalFacetRHS c d Finset.univ Finset.univ
  have hn2 : 2 ≤ n := by simpa using hcrit.two_le_card_J
  have hm1 : 1 ≤ m := (Finset.card_pos.mpr hcrit.nonempty_I).trans_le (by simp)
  have hval : IsValidInequality P L b :=
    isValidInequality_critical_chiL (fun i j ↦ (hd i j).le) hcrit
  have hb_pos : 0 < b := hcrit.criticalFacetRHS_pos
  let p0 := allOpenTightPoint c d hcrit
  obtain ⟨hp0_mem, hp0_tight, _, hp0_pert⟩ := allOpenTightPoint_props hd hcrit
  let p1 := singleClosedTightPoint c d hcrit
  have hp1_props := fun j₀ ↦ singleClosedTightPoint_props hd hcrit j₀
  let V : Set (XYQSpace m n) := {z ∈ P | L z = b}
  have hV_face : Convex.IsFace P V := isFace_activeHyperplane hval
  have hp0_V : p0 ∈ V := ⟨subset_convexHull ℝ _ hp0_mem, hp0_tight⟩
  have hp1_V : ∀ j₀ : Fin n, p1 j₀ ∈ V := fun j₀ ↦
    ⟨subset_convexHull ℝ _ (hp1_props j₀).1, (hp1_props j₀).2.1⟩
  have hV_ne_P : V ≠ P := fun heq ↦ by
    have h0_V : (0 : XYQSpace m n) ∈ V := heq ▸ subset_convexHull ℝ _ (zero_mem_chiL c d)
    linarith [h0_V.2, map_zero L]
  obtain ⟨H, hH_facet, hVH⟩ :=
    Convex.exists_isFacet_superset (isPolytope_convexHull_chiL c d) hV_face ⟨p0, hp0_V⟩ hV_ne_P
  rw [Convex.isFacet_iff] at hH_facet
  obtain ⟨hH_face, hH_ne, hH_ne_P, hH_dim⟩ := hH_facet
  obtain ⟨M, hM⟩ := hH_face hH_ne
  obtain ⟨q₀, hq₀⟩ := hH_ne
  have hM_ne : M ≠ 0 := by rintro rfl; exact hH_ne_P (by rw [hM]; ext; simp)
  rw [hM] at hq₀
  let μ : ℝ := M q₀
  have hH_eq : H = {z ∈ P | M z = μ} := by
    rw [hM]; ext z; exact and_congr_right fun hzP ↦
      ⟨fun hmax ↦ le_antisymm (hq₀.2 z hzP) (hmax q₀ hq₀.1), fun heq _ hyP ↦ heq ▸ hq₀.2 _ hyP⟩
  have hM_eq_on_V : ∀ z ∈ V, M z = μ := fun z hz ↦ by
    have hzH : z ∈ H := hVH hz; rw [hH_eq] at hzH; exact hzH.2
  have hex_other : ∀ j : Fin n, ∃ j₀ : Fin n, j ≠ j₀ := fun j ↦
    if hj0 : j = ⟨0, by omega⟩ then
      ⟨⟨1, by omega⟩, fun h ↦ by rw [hj0] at h; exact absurd (congrArg Fin.val h) (by norm_num)⟩
    else ⟨⟨0, by omega⟩, hj0⟩
  have hscale_eX : ∀ (i : Fin m) (j : Fin n) (r : ℝ), eXVec i j r = r • eXVec i j 1 :=
    fun i j r ↦ Prod.ext (funext fun i' ↦ funext fun j' ↦ by
      simp only [eXVec, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, matSingle_eq_ite]
      split_ifs <;> ring) (Prod.ext (by simp [eXVec]) (by simp [eXVec]))
  have hM_eQ : ∀ (i : Fin m) (j : Fin n), M (eQVec i j 1) = 0 := fun i j ↦ by
    obtain ⟨j₀, hj_ne⟩ := hex_other j
    obtain ⟨ε, hε_pos, hpert_mem, hpert_tight⟩ := (hp1_props j₀).2.2.2.2.1 i hj_ne
    have h1 : M (p1 j₀) = μ := hM_eq_on_V _ (hp1_V j₀)
    have h2 : M (p1 j₀ + eQVec i j ε) = μ :=
      hM_eq_on_V _ ⟨subset_convexHull ℝ _ hpert_mem, hpert_tight⟩
    have hscale : eQVec i j ε = ε • eQVec i j 1 :=
      Prod.ext (by simp [eQVec]) (Prod.ext (by simp [eQVec]) (funext fun i' ↦ funext fun j' ↦ by
        simp only [eQVec, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, matSingle_eq_ite]
        split_ifs <;> ring))
    rw [map_add, h1, hscale, map_smul, smul_eq_mul] at h2
    exact (mul_eq_zero.mp (by linarith : ε * M (eQVec i j 1) = 0)).resolve_left hε_pos.ne'
  have hM_eX_col : ∀ (i : Fin m) (j₁ j₂ : Fin n), M (eXVec i j₁ 1) = M (eXVec i j₂ 1) :=
    fun i j₁ j₂ ↦ if hj : j₁ = j₂ then hj ▸ rfl else by
      obtain ⟨ε, hε_pos, hpert_mem, hpert_tight⟩ := hp0_pert i hj
      have h1 : M p0 = μ := hM_eq_on_V _ hp0_V
      have h2 : M (p0 + (eXVec i j₁ ε - eXVec i j₂ ε)) = μ :=
        hM_eq_on_V _ ⟨subset_convexHull ℝ _ hpert_mem, hpert_tight⟩
      rw [map_add, h1, map_sub, hscale_eX i j₁ ε, hscale_eX i j₂ ε, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul] at h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp
        (by linarith : ε * (M (eXVec i j₁ 1) - M (eXVec i j₂ 1)) = 0)).resolve_left hε_pos.ne')
  have hM_eX_row : ∀ (i₁ i₂ : Fin m) (j : Fin n), M (eXVec i₁ j 1) = M (eXVec i₂ j 1) :=
    fun i₁ i₂ j ↦ if hi : i₁ = i₂ then hi ▸ rfl else by
      obtain ⟨j₀, hj_ne⟩ := hex_other j
      obtain ⟨ε, hε_pos, hpert_mem, hpert_tight⟩ := (hp1_props j₀).2.2.2.2.2 hi hj_ne
      have h1 : M (p1 j₀) = μ := hM_eq_on_V _ (hp1_V j₀)
      have h2 : M (p1 j₀ + (eXVec i₁ j ε - eXVec i₂ j ε)) = μ :=
        hM_eq_on_V _ ⟨subset_convexHull ℝ _ hpert_mem, hpert_tight⟩
      rw [map_add, h1, map_sub, hscale_eX i₁ j ε, hscale_eX i₂ j ε, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul] at h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp
        (by linarith : ε * (M (eXVec i₁ j 1) - M (eXVec i₂ j 1)) = 0)).resolve_left hε_pos.ne')
  let α : ℝ := M (eXVec ⟨0, hm1⟩ ⟨0, by omega⟩ 1)
  have hM_eX : ∀ (i : Fin m) (j : Fin n), M (eXVec i j 1) = α := fun i j ↦
    (hM_eX_row i ⟨0, hm1⟩ j).trans (hM_eX_col ⟨0, hm1⟩ j ⟨0, by omega⟩)
  have hM_eval : ∀ z : XYQSpace m n,
      M z = α * (∑ i : Fin m, ∑ j : Fin n, z.1 i j) + ∑ j : Fin n, M (eYVec j 1) * z.2.1 j :=
    fun z ↦ by
      conv_lhs => rw [xyq_eq_sum_basis z]
      simp only [map_add, map_sum, map_smul, smul_eq_mul, hM_eX, hM_eQ, mul_zero,
        Finset.sum_const_zero, add_zero]
      exact congrArg₂ (· + ·) (by simp_rw [mul_comm _ α, ← Finset.mul_sum])
        (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  let D : ℝ := ∑ i : Fin m, maxDemandOn d Finset.univ i
  have hcoeff_L := (critical_coeff_system_iff c d Finset.univ Finset.univ
    (fun j ↦ (∑ j' ∈ Finset.univ.erase j, c j') - D) b).mpr ⟨rfl, fun _ _ ↦ rfl⟩
  have hMp0 : α * D + ∑ j : Fin n, M (eYVec j 1) = μ := by
    have ht := hp0_tight; rw [criticalFacetFunctional_apply] at ht
    have hy1 : ∀ j : Fin n, (allOpenTightPoint c d hcrit).2.1 j = 1 := fun _ ↦ rfl
    simp_rw [hy1, mul_one] at ht
    have hx_sum : (∑ i : Fin m, ∑ j : Fin n, p0.1 i j) = D := by linarith [hcoeff_L.1]
    have h := hM_eq_on_V p0 hp0_V; rw [hM_eval p0, hx_sum] at h; simpa [p0, hy1] using h
  have hMp1 : ∀ j₀ : Fin n, α * (∑ j' ∈ Finset.univ.erase j₀, c j') +
      ∑ j' ∈ Finset.univ.erase j₀, M (eYVec j' 1) = μ := fun j₀ ↦ by
    have hy_split : ∀ g : Fin n → ℝ,
        (∑ j : Fin n, g j * (p1 j₀).2.1 j) = ∑ j ∈ Finset.univ.erase j₀, g j := fun g ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
        (hp1_props j₀).2.2.1, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by
        have hy1 : (p1 j₀).2.1 j = 1 := by
          change (if j = j₀ then (0 : ℝ) else 1) = 1
          exact ite_eq_right (Finset.mem_erase.mp hj).1
        rw [hy1, mul_one]
    have ht := (hp1_props j₀).2.1; rw [criticalFacetFunctional_apply, hy_split] at ht
    have hx_sum : (∑ i : Fin m, ∑ j : Fin n, (p1 j₀).1 i j) =
        ∑ j' ∈ Finset.univ.erase j₀, c j' := by linarith [hcoeff_L.2 j₀ (Finset.mem_univ j₀), ht]
    have h := hM_eq_on_V (p1 j₀) (hp1_V j₀)
    rw [hM_eval (p1 j₀), hx_sum, hy_split] at h; exact h
  have hα_ne : α ≠ 0 := fun hα0 ↦ by
    rw [hα0, zero_mul, zero_add] at hMp0
    have heY0 : ∀ j₀ : Fin n, M (eYVec j₀ 1) = 0 := fun j₀ ↦ by
      have h1 := hMp1 j₀; rw [hα0, zero_mul, zero_add] at h1
      linarith [Finset.add_sum_erase Finset.univ (fun j ↦ M (eYVec j 1)) (Finset.mem_univ j₀)]
    exact hM_ne (ContinuousLinearMap.ext fun z ↦ by rw [hM_eval z, hα0]; simp [heY0])
  have hsys : D + (∑ j ∈ Finset.univ, M (eYVec j 1) / α) = μ / α ∧
      ∀ j₀ ∈ (Finset.univ : Finset (Fin n)), (∑ j' ∈ Finset.univ.erase j₀, c j') +
        (∑ j' ∈ Finset.univ.erase j₀, M (eYVec j' 1) / α) = μ / α :=
    ⟨by rw [← Finset.sum_div]; apply (mul_right_inj' hα_ne).mp
        rw [mul_add, mul_div_cancel₀ _ hα_ne, hMp0, mul_div_cancel₀ μ hα_ne],
     fun j₀ _ ↦ by
        rw [← Finset.sum_div]; apply (mul_right_inj' hα_ne).mp
        rw [mul_add, mul_div_cancel₀ _ hα_ne, hMp1 j₀, mul_div_cancel₀ μ hα_ne]⟩
  obtain ⟨hμ_div, ha_div⟩ := (critical_coeff_system_iff c d Finset.univ Finset.univ
    (fun j ↦ M (eYVec j 1) / α) (μ / α)).mp hsys
  have hμ_eq : μ = α * b := by dsimp only [b]; rw [← hμ_div, mul_div_cancel₀ μ hα_ne]
  have heY_eq : ∀ j : Fin n,
      M (eYVec j 1) = α * ((∑ j' ∈ Finset.univ.erase j, c j') - D) := fun j ↦ by
    rw [← ha_div j (Finset.mem_univ j), mul_div_cancel₀ _ hα_ne]
  have hM_eq_αL : ∀ z : XYQSpace m n, M z = α * L z := fun z ↦ by
    rw [hM_eval z, show L z = (∑ i : Fin m, ∑ j : Fin n, z.1 i j) +
      ∑ j : Fin n, ((∑ j' ∈ Finset.univ.erase j, c j') - D) * z.2.1 j from
      criticalFacetFunctional_apply c d Finset.univ Finset.univ z]
    simp_rw [heY_eq, mul_assoc, ← Finset.mul_sum, mul_add]
  have hHV : H = V := by
    rw [hH_eq]; ext z; simp only [V, Set.mem_ofPred_eq, hM_eq_αL, hμ_eq, mul_right_inj' hα_ne]
  rw [isFacetDefiningInequality_iff]; refine ⟨hval, ?_⟩
  change Convex.IsFacet P V; rw [← hHV]
  exact Convex.isFacet_iff.mpr ⟨hH_face, ⟨p0, hVH hp0_V⟩, hH_ne_P, hH_dim⟩

/-! ### Sub-instance index translation and `isFacetDefiningInequality_critical_restrictedHull` -/

private lemma map_orderEmbOfFin_erase {n : ℕ} (J : Finset (Fin n)) (j : Fin J.card) :
    (Finset.univ.erase j).map (J.orderEmbOfFin rfl).toEmbedding =
      J.erase (J.orderEmbOfFin rfl j) := by
  ext x; simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
    RelEmbedding.coe_toEmbedding]
  refine ⟨fun ⟨k, hkj, hkx⟩ ↦ hkx ▸ ⟨(J.orderEmbOfFin rfl).injective.ne hkj,
    Finset.orderEmbOfFin_mem J rfl k⟩, fun ⟨hxne, hxJ⟩ ↦ ?_⟩
  have hrange : x ∈ Set.range (J.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
  obtain ⟨k, rfl⟩ := hrange; exact ⟨k, fun h ↦ hxne (congrArg _ h), rfl⟩

private lemma sum_subInstance_univ {k : ℕ} {α : Type*} [LinearOrder α]
    (s : Finset α) (hs : s.card = k) (f : α → ℝ) :
    (∑ i : Fin k, f (s.orderEmbOfFin hs i)) = ∑ a ∈ s, f a := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s hs, Finset.sum_map]
  rfl

private lemma maxDemandOn_subInstance_eq {m n : ℕ} (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (S : Finset (Fin J.card)) (i : Fin I.card) :
    maxDemandOn (fun i' j' ↦ d (I.orderEmbOfFin rfl i') (J.orderEmbOfFin rfl j')) S i =
      maxDemandOn d (S.map (J.orderEmbOfFin rfl).toEmbedding) (I.orderEmbOfFin rfl i) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [maxDemandOn_of_nonempty _ hS, maxDemandOn_of_nonempty _ hS.map, Finset.sup'_map]; rfl

private lemma sum_maxDemandOn_subInstance {m n : ℕ} (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    (∑ i : Fin I.card,
      maxDemandOn (fun i' j' ↦ d (I.orderEmbOfFin rfl i') (J.orderEmbOfFin rfl j'))
        Finset.univ i) = ∑ i ∈ I, maxDemandOn d J i := by
  rw [← sum_subInstance_univ I rfl]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [maxDemandOn_subInstance_eq, Finset.map_orderEmbOfFin_univ J rfl]

private lemma isCriticalPair_subInstance {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)} (hcrit : IsCriticalPair c d I J) :
    IsCriticalPair (fun j ↦ c (J.orderEmbOfFin rfl j))
      (fun i j ↦ d (I.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j))
      Finset.univ Finset.univ := by
  rw [isCriticalPair_iff]
  refine ⟨by rw [sum_maxDemandOn_subInstance, sum_subInstance_univ J rfl c]; exact hcrit.1,
    fun _ _ ↦ rfl, fun j₀ _ ↦ ?_⟩
  have herase_c : (∑ j ∈ Finset.univ.erase j₀, c (J.orderEmbOfFin rfl j)) =
      ∑ j ∈ J.erase (J.orderEmbOfFin rfl j₀), c j := by
    rw [← map_orderEmbOfFin_erase, Finset.sum_map]; rfl
  have herase_d : ∀ i : Fin I.card,
      maxDemandOn (fun i' j' ↦ d (I.orderEmbOfFin rfl i') (J.orderEmbOfFin rfl j'))
        (Finset.univ.erase j₀) i =
      maxDemandOn d (J.erase (J.orderEmbOfFin rfl j₀)) (I.orderEmbOfFin rfl i) := fun i ↦ by
    rw [maxDemandOn_subInstance_eq, map_orderEmbOfFin_erase]
  simp_rw [herase_d]; rw [herase_c, sum_subInstance_univ I rfl]
  exact hcrit.2.2 _ (Finset.orderEmbOfFin_mem J rfl j₀)

private lemma criticalFacetFunctional_comp_subEmbedXYQ {m n : ℕ}
    (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) (I : Finset (Fin m)) (J : Finset (Fin n)) :
    (criticalFacetFunctional c d I J).comp (subEmbedXYQ I J) =
      criticalFacetFunctional (fun j ↦ c (J.orderEmbOfFin rfl j))
        (fun i j ↦ d (I.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j)) Finset.univ Finset.univ := by
  rw [criticalFacetFunctional_def, criticalFacetFunctional_def,
    liftedSubFunctional_comp_subEmbedXYQ]; congr 1; ext j
  have hc_eq : (∑ j' ∈ J.erase (J.orderEmbOfFin rfl j), c j') =
      ∑ j' ∈ Finset.univ.erase j, c (J.orderEmbOfFin rfl j') := by
    rw [← map_orderEmbOfFin_erase, Finset.sum_map]; rfl
  rw [hc_eq, sum_maxDemandOn_subInstance]

private lemma criticalFacetRHS_subInstance_eq {m n : ℕ}
    (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) (I : Finset (Fin m)) (J : Finset (Fin n)) :
    criticalFacetRHS c d I J =
      criticalFacetRHS (fun j ↦ c (J.orderEmbOfFin rfl j))
        (fun i j ↦ d (I.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j)) Finset.univ Finset.univ := by
  rw [criticalFacetRHS_def, criticalFacetRHS_def, Finset.card_univ, Fintype.card_fin,
    ← sum_subInstance_univ J rfl c, sum_maxDemandOn_subInstance]

/-- For positive demands $d_{ij} > 0$ and a critical pair $(I, J)$, the critical inequality defines
a facet of the restricted hull $\mathcal{C}(I, J)$. -/
theorem isFacetDefiningInequality_critical_restrictedHull {m n : ℕ}
    {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    (hd : ∀ i j, 0 < d i j) (hcrit : IsCriticalPair c d I J) :
    IsFacetDefiningInequality (restrictedHull c d I J) (criticalFacetFunctional c d I J)
      (criticalFacetRHS c d I J) := by
  rw [isFacetDefiningInequality_restrictedHull_iff_subInstance,
    criticalFacetFunctional_comp_subEmbedXYQ, criticalFacetRHS_subInstance_eq]
  exact isFacetDefiningInequality_critical_fullSupport
    (fun i j ↦ hd _ _) (isCriticalPair_subInstance hcrit)

/-! ### Step C: Extension of the critical facet from `restrictedHull` to `convexHull ℝ (chiL c d)`
-/

private lemma exists_affineIndependent_tight_fullSupport {m n : ℕ}
    {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    (hd : ∀ i j, 0 < d i j) (hcrit : IsCriticalPair c d Finset.univ Finset.univ) :
    ∃ v : Fin ((2 * m + 1) * n) → XYQSpace m n, AffineIndependent ℝ v ∧
      (∀ k, v k ∈ chiL c d ∧ criticalFacetFunctional c d Finset.univ Finset.univ (v k) =
        criticalFacetRHS c d Finset.univ Finset.univ) ∧
      (∀ j : Fin n, ∃ k, (v k).2.1 j = 1 ∧ ∑ i : Fin m, (v k).1 i j < c j) ∧
      (∀ i : Fin m, ∃ k, ∑ j : Fin n, (v k).2.2 i j < 1) := by
  classical
  let L := criticalFacetFunctional c d Finset.univ Finset.univ
  let b := criticalFacetRHS c d Finset.univ Finset.univ
  let V_bin : Set (XYQSpace m n) := {z ∈ chiL c d | L z = b}
  let V_sub : Set (XYQSpace m n) := {z ∈ convexHull ℝ (chiL c d) | L z = b}
  have hc : ∀ j : Fin n, 0 < c j := fun j ↦ hcrit.c_pos_of_mem (Finset.mem_univ j)
  have hn2 : 2 ≤ n := by simpa using hcrit.two_le_card_J
  have hd_int_ge : 2 ≤ (2 * m + 1) * n := by nlinarith
  obtain ⟨_, hV_facet⟩ :=
    isFacetDefiningInequality_iff.mp (isFacetDefiningInequality_critical_fullSupport hd hcrit)
  rw [Convex.isFacet_iff] at hV_facet
  have hdim_V : Convex.affineDim V_sub = (2 * m + 1) * n - 1 := by
    have h : Convex.affineDim V_sub + 1 = Convex.affineDim (convexHull ℝ (chiL c d)) :=
      hV_facet.2.2.2
    rw [affineDim_convexHull_chiL hc hd] at h; omega
  have hconv_eq : convexHull ℝ V_bin = V_sub := by
    have hface_V : Convex.IsFace (convexHull ℝ (chiL c d)) V_sub := hV_facet.1
    have hext : V_sub = convexHull ℝ ((convexHull ℝ (chiL c d)).extremePoints ℝ ∩ V_sub) :=
      hface_V.eq_convexHull_extremePoints (isPolytope_convexHull_chiL c d)
    have hsub1 : (convexHull ℝ (chiL c d)).extremePoints ℝ ∩ V_sub ⊆ V_bin :=
      fun z ⟨hz_ext, hz_V⟩ ↦ ⟨extremePoints_convexHull_subset hz_ext, hz_V.2⟩
    refine Subset.antisymm (convexHull_min (fun z hz ↦ ⟨subset_convexHull ℝ _ hz.1, hz.2⟩)
      (hface_V.convex (convex_convexHull ℝ _))) ?_
    rw [hext]; exact convexHull_mono hsub1
  let p0 := allOpenTightPoint c d hcrit
  obtain ⟨hp0_mem, hp0_tight, hp0_cap, _⟩ := allOpenTightPoint_props hd hcrit
  let j₀ : Fin n := ⟨0, by omega⟩
  let q₁ := singleClosedTightPoint c d hcrit j₀
  obtain ⟨hq₁_mem, hq₁_tight, hq₁_y0, hq₁_q, _⟩ := singleClosedTightPoint_props hd hcrit j₀
  have hp0_bin : p0 ∈ V_bin := ⟨hp0_mem, hp0_tight⟩
  have hq₁_bin : q₁ ∈ V_bin := ⟨hq₁_mem, hq₁_tight⟩
  have hdiff_ne : q₁ - p0 ≠ 0 := fun h0 ↦ by
    have hy_eq := congrFun (congrArg (fun z : XYQSpace m n ↦ z.2.1) (sub_eq_zero.mp h0)) j₀
    rw [hq₁_y0, (hp0_cap j₀).1] at hy_eq; norm_num at hy_eq
  let T_diff : Set (XYQSpace m n) := (fun z ↦ z - p0) '' V_bin
  have hs_sub : ({q₁ - p0} : Set (XYQSpace m n)) ⊆ T_diff :=
    Set.singleton_subset_iff.mpr ⟨q₁, hq₁_bin, rfl⟩
  have hs_li : LinearIndepOn ℝ id ({q₁ - p0} : Set (XYQSpace m n)) := by
    rw [← linearIndependent_subtype_iff]
    let _ := Fintype.ofFinite ({q₁ - p0} : Set (XYQSpace m n))
    refine Fintype.linearIndependent_iff.mpr fun g hg k ↦ ?_
    rw [Finset.sum_eq_single k (fun k' _ hne ↦ False.elim (hne (Subtype.ext
      ((Set.mem_singleton_iff.mp k'.2).trans (Set.mem_singleton_iff.mp k.2).symm))))
      (fun h ↦ False.elim (h (Finset.mem_univ k)))] at hg
    have hk_ne : (k : XYQSpace m n) ≠ 0 := by rwa [Set.mem_singleton_iff.mp k.2]
    exact (smul_eq_zero.mp hg).resolve_right hk_ne
  obtain ⟨B_set, hB_sub, hsB, hT_span, hB_li_on⟩ := exists_linearIndepOn_id_extension hs_li hs_sub
  have hB_li : LinearIndependent ℝ ((↑) : B_set → XYQSpace m n) :=
    linearIndependent_subtype_iff.mpr hB_li_on
  have hspan_B : Submodule.span ℝ B_set = vectorSpan ℝ V_sub := by
    have h1 := le_antisymm (Submodule.span_mono hB_sub) (Submodule.span_le.mpr hT_span)
    have h2 : Submodule.span ℝ T_diff = vectorSpan ℝ V_bin := by
      simpa [T_diff, vsub_eq_sub] using (vectorSpan_eq_span_vsub_set_right ℝ hp0_bin).symm
    have h3 : vectorSpan ℝ V_bin = vectorSpan ℝ V_sub := by
      rw [← hconv_eq, ← direction_affineSpan ℝ V_bin,
        ← direction_affineSpan ℝ (convexHull ℝ V_bin), affineSpan_convexHull]
    exact h1.trans (h2.trans h3)
  have : Finite B_set := hB_li.finite
  let B : Finset (XYQSpace m n) := Set.Finite.toFinset (Set.toFinite B_set)
  let eB : B ≃ Fin B.card := B.equivFin
  let vB : Fin B.card → XYQSpace m n := fun r ↦ (eB.symm r : B).1
  have hvB_li : LinearIndependent ℝ vB := hB_li.comp
    (fun r : Fin B.card ↦ ⟨(eB.symm r).1, (Set.Finite.mem_toFinset _).mp (eB.symm r).2⟩)
    fun a b hab ↦ eB.symm.injective (Subtype.ext (Subtype.mk.inj hab))
  have hrange_vB : Set.range vB = B_set := by
    ext x; simp only [vB, Set.mem_range]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (Set.Finite.mem_toFinset _).mp (eB.symm r).2,
      fun hx ↦ ⟨eB ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩, by simp⟩⟩
  have hB_card : B.card = (2 * m + 1) * n - 1 := by
    have hfr := finrank_span_eq_card hvB_li
    rw [hrange_vB, hspan_B, ← Convex.affineDim_def, hdim_V] at hfr; simpa using hfr.symm
  let f : Fin (B.card + 1) → XYQSpace m n := Fin.cons p0 (fun r ↦ p0 + vB r)
  have hf_aff : AffineIndependent ℝ f := by
    rw [affineIndependent_iff_of_fintype]; intro w hw0 hwsum
    rw [Finset.weightedVSub_eq_linear_combination _ hw0] at hwsum
    have hdiff_sum : (∑ k : Fin (B.card + 1), w k • (f k - p0)) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, hwsum, ← Finset.sum_smul, hw0, zero_smul, sub_zero]
    rw [Fin.sum_univ_succ] at hdiff_sum
    have hf_succ : ∀ r : Fin B.card, f r.succ - p0 = vB r := fun r ↦ by simp [f]
    simp only [show f 0 - p0 = 0 by simp [f], smul_zero, zero_add, hf_succ] at hdiff_sum
    have hw_succ : ∀ r : Fin B.card, w r.succ = 0 :=
      Fintype.linearIndependent_iff.mp hvB_li (fun r ↦ w r.succ) hdiff_sum
    exact Fin.cases (by rw [Fin.sum_univ_succ] at hw0; simpa [hw_succ] using hw0) hw_succ
  have hf_bin : ∀ k : Fin (B.card + 1), f k ∈ V_bin := Fin.cases hp0_bin fun r ↦ by
    obtain ⟨z, hz_bin, hzeq⟩ := hB_sub ((Set.Finite.mem_toFinset _).mp (eB.symm r).2)
    have hpz : p0 + vB r = z := by dsimp only [vB]; rw [← hzeq]; exact add_sub_cancel p0 z
    simpa [f, hpz] using hz_bin
  have hq₁_in_B : q₁ - p0 ∈ B :=
    (Set.Finite.mem_toFinset _).mpr (hsB (Set.mem_singleton (q₁ - p0)))
  let r₁ : Fin B.card := eB ⟨q₁ - p0, hq₁_in_B⟩
  have hf_r₁ : f r₁.succ = q₁ := by
    change p0 + (eB.symm (eB ⟨q₁ - p0, hq₁_in_B⟩) : B).1 = q₁
    rw [Equiv.symm_apply_apply]; exact add_sub_cancel p0 q₁
  let eCast : Fin ((2 * m + 1) * n) ≃ Fin (B.card + 1) :=
    (Fin.castOrderIso (by omega : (2 * m + 1) * n = B.card + 1)).toEquiv
  exact ⟨f ∘ eCast, hf_aff.comp_embedding eCast.toEmbedding, fun k ↦ hf_bin (eCast k),
    fun j ↦ ⟨eCast.symm 0, by simpa [f] using hp0_cap j⟩,
    fun i ↦ ⟨eCast.symm r₁.succ, by simpa [hf_r₁] using hq₁_q i⟩⟩

/-- **Critical facet-defining inequality on $\mathrm{conv}(\chi^L)$**: for positive capacities
$c_j > 0$, positive demands $d_{ij} > 0$, and any critical pair $(I, J)$, the critical inequality
defines a facet of $\mathrm{conv}(\chi^L)$. -/
theorem isFacetDefiningInequality_critical_chiL {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)}
    (hc : ∀ j, 0 < c j) (hd : ∀ i j, 0 < d i j) (hcrit : IsCriticalPair c d I J) :
    IsFacetDefiningInequality (convexHull ℝ (chiL c d)) (criticalFacetFunctional c d I J)
      (criticalFacetRHS c d I J) := by
  have hdim := affineDim_convexHull_chiL hc hd
  have hfacet_sub := isFacetDefiningInequality_critical_restrictedHull hd hcrit
  have hval := isValidInequality_critical_chiL (fun i j ↦ (hd i j).le) hcrit
  obtain ⟨v', hv'_ind, hv'_mem, hv'_cap, hv'_q⟩ :=
    exists_affineIndependent_tight_fullSupport (fun i j ↦ hd _ _) (isCriticalPair_subInstance hcrit)
  let v : Fin ((2 * I.card + 1) * J.card) → XYQSpace m n := fun k ↦ subEmbedXYQ I J (v' k)
  have hv_ind : AffineIndependent ℝ v :=
    hv'_ind.map' (subEmbedXYQ I J).toLinearMap.toAffineMap (subEmbedXYQ_injective I J)
  have hv_mem : ∀ k, v k ∈ restrictedHull c d I J ∧
      criticalFacetFunctional c d I J (v k) = criticalFacetRHS c d I J := fun k ↦
    ⟨by rw [restrictedHull_eq_image_subEmbedXYQ]
        exact ⟨v' k, subset_convexHull ℝ _ (hv'_mem k).1, rfl⟩,
     by change ((criticalFacetFunctional c d I J).comp (subEmbedXYQ I J)) (v' k) = _
        rw [criticalFacetFunctional_comp_subEmbedXYQ, criticalFacetRHS_subInstance_eq]
        exact (hv'_mem k).2⟩
  have hv_bin : ∀ k, ∀ j ∈ J, (v k).2.1 j = 0 ∨ (v k).2.1 j = 1 := fun k j hj ↦ by
    obtain ⟨j', rfl⟩ : j ∈ Set.range (J.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    simpa [v] using (mem_chiL_iff.mp (hv'_mem k).1).2.2.2.2.2.2 j'
  have hv_cap : ∀ j ∈ J, ∃ k, (v k).2.1 j = 1 ∧ ∑ i ∈ I, (v k).1 i j < c j := fun j hj ↦ by
    obtain ⟨j', rfl⟩ : j ∈ Set.range (J.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨k, hy1, hlt⟩ := hv'_cap j'
    exact ⟨k, by simpa [v] using hy1, by rw [← sum_subInstance_univ I rfl]; simpa [v] using hlt⟩
  have hv_q : ∀ i ∈ I, ∃ k, ∑ j ∈ J, (v k).2.2 i j < 1 := fun i hi ↦ by
    obtain ⟨i', rfl⟩ : i ∈ Set.range (I.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨k, hlt⟩ := hv'_q i'
    exact ⟨k, by rw [← sum_subInstance_univ J rfl]; simpa [v] using hlt⟩
  rw [criticalFacetFunctional_def] at hfacet_sub hval hv_mem ⊢
  exact isFacetDefiningInequality_convexHull_chiL_of_restrictedHull hdim hd hfacet_sub hval
    ⟨v, hv_ind, hv_mem, hv_bin, hv_cap, hv_q⟩

private lemma c_pos_of_fullDim_and_nonempty_I {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    (hdim : Convex.affineDim (convexHull ℝ (chiL c d)) = (2 * m + 1) * n)
    {I : Finset (Fin m)} (hI : I.Nonempty) (j : Fin n) : 0 < c j := by
  obtain ⟨i₀, _⟩ := hI; by_contra hle; push Not at hle
  have hx0_chiL : ∀ p ∈ chiL c d, p.1 i₀ j = 0 := fun p hp ↦ by
    obtain ⟨hcap, _, _, _, hxnn, _, hy⟩ := mem_chiL_iff.mp hp
    exact le_antisymm ((Finset.single_le_sum (fun i _ ↦ hxnn i j) (Finset.mem_univ i₀)).trans
      ((hcap j).trans (mul_nonpos_of_nonpos_of_nonneg hle (hy.nonneg j)))) (hxnn i₀ j)
  let ψ : Module.Dual ℝ (XYQSpace m n) :=
    { toFun := fun z ↦ z.1 i₀ j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    have hev : ψ (eXVec i₀ j 1) = 0 := LinearMap.congr_fun h0 (eXVec i₀ j 1); simp [ψ, eXVec] at hev
  have hzero_hull : ∀ p ∈ convexHull ℝ (chiL c d), ψ p = 0 := fun p hp ↦
    le_antisymm (convexHull_min (fun z hz ↦ (hx0_chiL z hz).le)
      ((convex_Iic 0).linear_preimage ψ) hp) (x_nonneg_of_mem_convexHull_chiL hp i₀ j)
  have hspan_le : vectorSpan ℝ (convexHull ℝ (chiL c d)) ≤ LinearMap.ker ψ := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
    change ψ (a - b) = 0; rw [map_sub, hzero_hull a ha, hzero_hull b hb, sub_zero]
  let K := LinearMap.ker (ψ : XYQSpace m n →ₗ[ℝ] ℝ)
  have hle_dim : Convex.affineDim (convexHull ℝ (chiL c d)) ≤ Module.finrank ℝ K :=
    Submodule.finrank_mono hspan_le
  have hker : Module.finrank ℝ K + 1 = (2 * m + 1) * n := by
    rw [← finrank_xyqSpace m n]; exact Module.Dual.finrank_ker_add_one_of_ne_zero hψ_ne
  omega

/-- Full-dimension variant of `isFacetDefiningInequality_critical_chiL`, assuming
$\dim \mathrm{conv}(\chi^L) = (2m + 1) n$, $d_{ij} > 0$, and `IsCriticalPair c d I J`. -/
theorem isFacetDefiningInequality_critical_chiL_of_fullDim {m n : ℕ}
    {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    (hdim : Convex.affineDim (convexHull ℝ (chiL c d)) = (2 * m + 1) * n)
    (hd : ∀ i j, 0 < d i j) (hcrit : IsCriticalPair c d I J) :
    IsFacetDefiningInequality (convexHull ℝ (chiL c d)) (criticalFacetFunctional c d I J)
      (criticalFacetRHS c d I J) :=
  isFacetDefiningInequality_critical_chiL
    (c_pos_of_fullDim_and_nonempty_I hdim hcrit.nonempty_I) hd hcrit

/-- Explicit `Finset.sup'` coordinate and hyperplane-facet theorem for $\mathrm{conv}(\chi^L)$. -/
theorem isFacet_critical_hyperplane_chiL_sup' {m n : ℕ}
    {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    (hc : ∀ j, 0 < c j) (hd : ∀ i j, 0 < d i j) (hJ : 2 ≤ J.card)
    (hcap_gt : ∑ i ∈ I, J.sup' (Finset.card_pos.mp (by omega)) (d i) < ∑ j ∈ J, c j)
    (hmax_eq : ∀ i ∈ I, Finset.univ.sup'
        ((Finset.card_pos.mp (by omega) : J.Nonempty).mono (Finset.subset_univ J)) (d i) =
      J.sup' (Finset.card_pos.mp (by omega)) (d i))
    (herase_lt : ∀ j₀ (hj₀ : j₀ ∈ J), ∑ j ∈ J.erase j₀, c j < ∑ i ∈ I, (J.erase j₀).sup'
      (Finset.card_pos.mp (by have := Finset.card_erase_add_one hj₀; omega)) (d i)) :
    let hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
    (∀ p ∈ convexHull ℝ (chiL c d), (∑ i ∈ I, ∑ j ∈ J, p.1 i j) +
      ∑ j ∈ J, ((∑ j' ∈ J.erase j, c j') - ∑ i ∈ I, J.sup' hJ_ne (d i)) * p.2.1 j ≤
      ((J.card : ℝ) - 1) * ((∑ j ∈ J, c j) - ∑ i ∈ I, J.sup' hJ_ne (d i))) ∧
    Convex.IsFacet (convexHull ℝ (chiL c d)) {p ∈ convexHull ℝ (chiL c d) |
      (∑ i ∈ I, ∑ j ∈ J, p.1 i j) +
        ∑ j ∈ J, ((∑ j' ∈ J.erase j, c j') - ∑ i ∈ I, J.sup' hJ_ne (d i)) * p.2.1 j =
        ((J.card : ℝ) - 1) * ((∑ j ∈ J, c j) - ∑ i ∈ I, J.sup' hJ_ne (d i))} := by
  intro hJ_ne
  have hcrit := (isCriticalPair_iff_sup' hJ).mpr ⟨hcap_gt, hmax_eq, herase_lt⟩
  obtain ⟨hval, hfacet⟩ :=
    isFacetDefiningInequality_iff.mp (isFacetDefiningInequality_critical_chiL hc hd hcrit)
  have hlhs : ∀ p : XYQSpace m n, criticalFacetFunctional c d I J p = (∑ i ∈ I, ∑ j ∈ J, p.1 i j) +
      ∑ j ∈ J, ((∑ j' ∈ J.erase j, c j') - ∑ i ∈ I, J.sup' hJ_ne (d i)) * p.2.1 j :=
    fun p ↦ by simp [maxDemandOn_of_nonempty d hJ_ne]
  have hrhs : criticalFacetRHS c d I J =
      ((J.card : ℝ) - 1) * ((∑ j ∈ J, c j) - ∑ i ∈ I, J.sup' hJ_ne (d i)) := by
    simp [criticalFacetRHS_def, maxDemandOn_of_nonempty d hJ_ne]
  have hset : {p ∈ convexHull ℝ (chiL c d) | (∑ i ∈ I, ∑ j ∈ J, p.1 i j) +
      ∑ j ∈ J, ((∑ j' ∈ J.erase j, c j') - ∑ i ∈ I, J.sup' hJ_ne (d i)) * p.2.1 j =
      ((J.card : ℝ) - 1) * ((∑ j ∈ J, c j) - ∑ i ∈ I, J.sup' hJ_ne (d i))} =
      {z ∈ convexHull ℝ (chiL c d) |
        criticalFacetFunctional c d I J z = criticalFacetRHS c d I J} := by
    ext p; simp only [Set.mem_ofPred_eq, hlhs p, hrhs]
  exact ⟨fun p hp ↦ by have h := hval p hp; rwa [hlhs p, hrhs] at h, hset ▸ hfacet⟩

/-! ### Projected validity, critical facets on `convexHull ℝ (chi c d)`, and summary -/

/-- Under nonnegative demands $d_{ij} \ge 0$ and `IsCriticalPair c d I J`, the critical inequality
is valid for the projected $[x, y]$ polytope $\mathrm{conv}(\chi)$. -/
theorem isValidInequality_critical_chi {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)}
    (hd : ∀ i j, 0 ≤ d i j) (hcrit : IsCriticalPair c d I J) :
    IsValidInequality (convexHull ℝ (chi c d)) (criticalFacetFunctionalXY c d I J)
      (criticalFacetRHS c d I J) := by
  refine isValidInequality_of_projXY (convexHull_chi_eq_projXY_convexHull_chiL hd) ?_
  rw [← criticalFacetFunctional_eq_comp_projXY]; exact isValidInequality_critical_chiL hd hcrit

/-- **Critical facet-defining inequality on $\mathrm{conv}(\chi)$**: for positive capacities
$c_j > 0$, positive demands $d_{ij} > 0$, and any critical pair $(I, J)$, the critical inequality
defines a facet of the projected polytope $\mathrm{conv}(\chi)$. -/
theorem isFacetDefiningInequality_critical_chi {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)}
    (hc : ∀ j, 0 < c j) (hd : ∀ i j, 0 < d i j) (hcrit : IsCriticalPair c d I J) :
    IsFacetDefiningInequality (convexHull ℝ (chi c d)) (criticalFacetFunctionalXY c d I J)
      (criticalFacetRHS c d I J) := by
  refine isFacetDefiningInequality_of_projXY (isPolytope_convexHull_chiL c d)
    (affineDim_convexHull_chiL hc hd)
    (convexHull_chi_eq_projXY_convexHull_chiL fun i j ↦ (hd i j).le) ?_
  rw [← criticalFacetFunctional_eq_comp_projXY]
  exact isFacetDefiningInequality_critical_chiL hc hd hcrit

/-- Full-dimension variant of `isFacetDefiningInequality_critical_chi`, assuming
$\dim \mathrm{conv}(\chi^L) = (2m + 1) n$, $d_{ij} > 0$, and `IsCriticalPair c d I J`. -/
theorem isFacetDefiningInequality_critical_chi_of_fullDim {m n : ℕ}
    {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    (hdim : Convex.affineDim (convexHull ℝ (chiL c d)) = (2 * m + 1) * n)
    (hd : ∀ i j, 0 < d i j) (hcrit : IsCriticalPair c d I J) :
    IsFacetDefiningInequality (convexHull ℝ (chi c d)) (criticalFacetFunctionalXY c d I J)
      (criticalFacetRHS c d I J) :=
  isFacetDefiningInequality_critical_chi
    (c_pos_of_fullDim_and_nonempty_I hdim hcrit.nonempty_I) hd hcrit

/-- Explicit `Finset.sup'` coordinate and hyperplane-facet theorem for $\mathrm{conv}(\chi)$. -/
theorem isFacet_critical_hyperplane_chi_sup' {m n : ℕ}
    {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    (hc : ∀ j, 0 < c j) (hd : ∀ i j, 0 < d i j) (hJ : 2 ≤ J.card)
    (hcap_gt : ∑ i ∈ I, J.sup' (Finset.card_pos.mp (by omega)) (d i) < ∑ j ∈ J, c j)
    (hmax_eq : ∀ i ∈ I, Finset.univ.sup'
        ((Finset.card_pos.mp (by omega) : J.Nonempty).mono (Finset.subset_univ J)) (d i) =
      J.sup' (Finset.card_pos.mp (by omega)) (d i))
    (herase_lt : ∀ j₀ (hj₀ : j₀ ∈ J), ∑ j ∈ J.erase j₀, c j < ∑ i ∈ I, (J.erase j₀).sup'
      (Finset.card_pos.mp (by have := Finset.card_erase_add_one hj₀; omega)) (d i)) :
    let hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
    (∀ p ∈ convexHull ℝ (chi c d), (∑ i ∈ I, ∑ j ∈ J, p.1 i j) +
      ∑ j ∈ J, ((∑ j' ∈ J.erase j, c j') - ∑ i ∈ I, J.sup' hJ_ne (d i)) * p.2 j ≤
      ((J.card : ℝ) - 1) * ((∑ j ∈ J, c j) - ∑ i ∈ I, J.sup' hJ_ne (d i))) ∧
    Convex.IsFacet (convexHull ℝ (chi c d)) {p ∈ convexHull ℝ (chi c d) |
      (∑ i ∈ I, ∑ j ∈ J, p.1 i j) +
        ∑ j ∈ J, ((∑ j' ∈ J.erase j, c j') - ∑ i ∈ I, J.sup' hJ_ne (d i)) * p.2 j =
        ((J.card : ℝ) - 1) * ((∑ j ∈ J, c j) - ∑ i ∈ I, J.sup' hJ_ne (d i))} := by
  intro hJ_ne
  have hcrit := (isCriticalPair_iff_sup' hJ).mpr ⟨hcap_gt, hmax_eq, herase_lt⟩
  obtain ⟨hval, hfacet⟩ :=
    isFacetDefiningInequality_iff.mp (isFacetDefiningInequality_critical_chi hc hd hcrit)
  have hlhs : ∀ p : XYSpace m n, criticalFacetFunctionalXY c d I J p =
      (∑ i ∈ I, ∑ j ∈ J, p.1 i j) +
        ∑ j ∈ J, ((∑ j' ∈ J.erase j, c j') - ∑ i ∈ I, J.sup' hJ_ne (d i)) * p.2 j :=
    fun p ↦ by simp [maxDemandOn_of_nonempty d hJ_ne]
  have hrhs : criticalFacetRHS c d I J =
      ((J.card : ℝ) - 1) * ((∑ j ∈ J, c j) - ∑ i ∈ I, J.sup' hJ_ne (d i)) := by
    simp [criticalFacetRHS_def, maxDemandOn_of_nonempty d hJ_ne]
  have hset : {p ∈ convexHull ℝ (chi c d) | (∑ i ∈ I, ∑ j ∈ J, p.1 i j) +
      ∑ j ∈ J, ((∑ j' ∈ J.erase j, c j') - ∑ i ∈ I, J.sup' hJ_ne (d i)) * p.2 j =
      ((J.card : ℝ) - 1) * ((∑ j ∈ J, c j) - ∑ i ∈ I, J.sup' hJ_ne (d i))} =
      {z ∈ convexHull ℝ (chi c d) |
        criticalFacetFunctionalXY c d I J z = criticalFacetRHS c d I J} := by
    ext p; simp only [Set.mem_ofPred_eq, hlhs p, hrhs]
  exact ⟨fun p hp ↦ by have h := hval p hp; rwa [hlhs p, hrhs] at h, hset ▸ hfacet⟩

/-- Summary of projected polyhedral properties on $\mathrm{conv}(\chi)$ for positive capacities
$c_j > 0$ and positive demands $d_{ij} > 0$: single-outside validity, multi-outside validity, and
critical demand–capacity competition facetness. -/
theorem projected_polytope_valid_and_facet_summary {m n : ℕ}
    {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ} (hc : ∀ j, 0 < c j) (hd : ∀ i j, 0 < d i j) :
    (∀ (I : Finset (Fin m)) {J : Finset (Fin n)} {j' : Fin n}, j' ∉ J →
      IsValidInequality (convexHull ℝ (chi c d)) (singleOutsideFunctionalXY c d I J j')
        (∑ j ∈ J, c j)) ∧
    (∀ (I : Finset (Fin m)) (J : Finset (Fin n)), ∑ j ∈ J, c j ≤ ∑ i ∈ I, maxDemandOn d J i →
      IsValidInequality (convexHull ℝ (chi c d)) (multiOutsideFunctionalXY c d I J)
        (∑ j ∈ J, c j)) ∧
    (∀ (I : Finset (Fin m)) (J : Finset (Fin n)), IsCriticalPair c d I J →
      IsFacetDefiningInequality (convexHull ℝ (chi c d)) (criticalFacetFunctionalXY c d I J)
        (criticalFacetRHS c d I J)) :=
  ⟨fun I {_} {_} hj' ↦ isValidInequality_singleOutside_chi (fun j ↦ (hc j).le) hd I hj',
   fun I J hcd ↦ isValidInequality_multiOutside_chi (fun j ↦ (hc j).le) hd I J hcd,
   fun _ _ hcrit ↦ isFacetDefiningInequality_critical_chi hc hd hcrit⟩

/-! ### Demand–capacity competition benchmark and hypothesis-sharpness counterexample -/

/-- Three-facility capacity vector $[4, 4, 4]$ for the demand–capacity competition benchmark. -/
def fig1Capacities : Fin 3 → ℝ := ![4, 4, 4]

/-- Definitional unfolding of `fig1Capacities`. -/
lemma fig1Capacities_def : fig1Capacities = ![4, 4, 4] := by rfl

/-- Three-by-three demand matrix for customer sites $S_1, S_2, S_3$ and facilities $F_1, F_2, F_3$.
-/
def fig1Demands : Fin 3 → Fin 3 → ℝ := ![![2, 1, 1], ![2, 2, 1], ![1, 2, 1]]

/-- Definitional unfolding of `fig1Demands`. -/
lemma fig1Demands_def : fig1Demands = ![![2, 1, 1], ![2, 2, 1], ![1, 2, 1]] := by rfl

/-- Joint non-vacuity and demand–capacity competition verification on
`(fig1Capacities, fig1Demands)` ($m = 3$, $n = 3$, $J = \{0, 1\} \subset [3]$): verifies cases (a),
(b), and (c) of the competition diagram, full affine dimensions $21$ and $12$, `IsCriticalPair`,
critical facets on $\mathrm{conv}(\chi^L)$ and $\mathrm{conv}(\chi)$, and single/multi-outside
valid inequalities on $\mathrm{conv}(\chi)$. -/
theorem fig1_demand_capacity_competition :
    let J : Finset (Fin 3) := {0, 1}
    (maxDemandOn fig1Demands {0} 0 = 2 ∧ maxDemandOn fig1Demands {0} 1 = 2 ∧
      maxDemandOn fig1Demands {0} 2 = 1 ∧
      fig1Capacities 0 < ∑ i : Fin 3, maxDemandOn fig1Demands {0} i) ∧
    (maxDemandOn fig1Demands {1} 0 = 1 ∧ maxDemandOn fig1Demands {1} 1 = 2 ∧
      maxDemandOn fig1Demands {1} 2 = 2 ∧
      fig1Capacities 1 < ∑ i : Fin 3, maxDemandOn fig1Demands {1} i) ∧
    ((∀ i : Fin 3, maxDemandOn fig1Demands J i = 2) ∧
      ∑ i : Fin 3, maxDemandOn fig1Demands J i < ∑ j ∈ J, fig1Capacities j) ∧
    Convex.affineDim (convexHull ℝ (chiL fig1Capacities fig1Demands)) = 21 ∧
    Convex.affineDim (convexHull ℝ (chi fig1Capacities fig1Demands)) = 12 ∧
    IsCriticalPair fig1Capacities fig1Demands Finset.univ J ∧
    IsFacetDefiningInequality (convexHull ℝ (chiL fig1Capacities fig1Demands))
      (criticalFacetFunctional fig1Capacities fig1Demands Finset.univ J)
      (criticalFacetRHS fig1Capacities fig1Demands Finset.univ J) ∧
    IsFacetDefiningInequality (convexHull ℝ (chi fig1Capacities fig1Demands))
      (criticalFacetFunctionalXY fig1Capacities fig1Demands Finset.univ J)
      (criticalFacetRHS fig1Capacities fig1Demands Finset.univ J) ∧
    IsValidInequality (convexHull ℝ (chi fig1Capacities fig1Demands))
      (singleOutsideFunctionalXY fig1Capacities fig1Demands Finset.univ {0} 1)
      (∑ j ∈ ({0} : Finset (Fin 3)), fig1Capacities j) ∧
    IsValidInequality (convexHull ℝ (chi fig1Capacities fig1Demands))
      (multiOutsideFunctionalXY fig1Capacities fig1Demands Finset.univ {0})
      (∑ j ∈ ({0} : Finset (Fin 3)), fig1Capacities j) := by
  intro J
  have hc_pos : ∀ j : Fin 3, 0 < fig1Capacities j := fun j ↦ by
    fin_cases j <;> norm_num [fig1Capacities]
  have hd_pos : ∀ (i j : Fin 3), 0 < fig1Demands i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [fig1Demands]
  have hmax0 : maxDemandOn fig1Demands {0} 0 = 2 ∧ maxDemandOn fig1Demands {0} 1 = 2 ∧
      maxDemandOn fig1Demands {0} 2 = 1 := by simp [fig1Demands]
  have hmax1 : maxDemandOn fig1Demands {1} 0 = 1 ∧ maxDemandOn fig1Demands {1} 1 = 2 ∧
      maxDemandOn fig1Demands {1} 2 = 2 := by simp [fig1Demands]
  have hmax_sup : ∀ (S : Finset (Fin 3)) (hS : S.Nonempty), (0 : Fin 3) ∈ S → (1 : Fin 3) ∈ S →
      ∀ i : Fin 3, maxDemandOn fig1Demands S i = 2 := fun S hS h0S h1S i ↦ by
    rw [maxDemandOn_of_nonempty fig1Demands hS]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [fig1Demands]) ?_
    fin_cases i
    · exact (by norm_num [fig1Demands] : (2 : ℝ) ≤ fig1Demands 0 0).trans (Finset.le_sup' _ h0S)
    · exact (by norm_num [fig1Demands] : (2 : ℝ) ≤ fig1Demands 1 0).trans (Finset.le_sup' _ h0S)
    · exact (by norm_num [fig1Demands] : (2 : ℝ) ≤ fig1Demands 2 1).trans (Finset.le_sup' _ h1S)
  have hmaxJ := hmax_sup J ⟨0, by simp [J]⟩ (by simp [J]) (by simp [J])
  have hmaxUniv := hmax_sup Finset.univ Finset.univ_nonempty (Finset.mem_univ 0) (Finset.mem_univ 1)
  have hsumJ_c : ∑ j ∈ J, fig1Capacities j = 8 := by
    simp [J, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), fig1Capacities]; norm_num
  have hcrit : IsCriticalPair fig1Capacities fig1Demands Finset.univ J := by
    rw [isCriticalPair_iff]
    refine ⟨by simp only [hmaxJ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsumJ_c]; norm_num,
      fun i _ ↦ (hmaxUniv i).trans (hmaxJ i).symm, fun j₀ hj₀ ↦ ?_⟩
    fin_cases j₀
    · change ∑ j ∈ J.erase 0, fig1Capacities j < ∑ i, maxDemandOn fig1Demands (J.erase 0) i
      rw [show J.erase 0 = {1} by decide, Finset.sum_singleton, Fin.sum_univ_three,
        hmax1.1, hmax1.2.1, hmax1.2.2]; norm_num [fig1Capacities]
    · change ∑ j ∈ J.erase 1, fig1Capacities j < ∑ i, maxDemandOn fig1Demands (J.erase 1) i
      rw [show J.erase 1 = {0} by decide, Finset.sum_singleton, Fin.sum_univ_three,
        hmax0.1, hmax0.2.1, hmax0.2.2]; norm_num [fig1Capacities]
    · simp [J] at hj₀
  refine ⟨⟨hmax0.1, hmax0.2.1, hmax0.2.2, ?_⟩, ⟨hmax1.1, hmax1.2.1, hmax1.2.2, ?_⟩, ⟨hmaxJ, ?_⟩,
    by simpa using affineDim_convexHull_chiL hc_pos hd_pos,
    by simpa using affineDim_convexHull_chi hc_pos hd_pos, hcrit,
    isFacetDefiningInequality_critical_chiL hc_pos hd_pos hcrit,
    isFacetDefiningInequality_critical_chi hc_pos hd_pos hcrit,
    isValidInequality_singleOutside_chi (fun j ↦ (hc_pos j).le) hd_pos Finset.univ
      (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3))), ?_⟩
  · rw [Fin.sum_univ_three, hmax0.1, hmax0.2.1, hmax0.2.2]; norm_num [fig1Capacities]
  · rw [Fin.sum_univ_three, hmax1.1, hmax1.2.1, hmax1.2.2]; norm_num [fig1Capacities]
  · simp only [hmaxJ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsumJ_c]
    norm_num
  · refine isValidInequality_multiOutside_chi (fun j ↦ (hc_pos j).le) hd_pos Finset.univ {0} ?_
    rw [Finset.sum_singleton, Fin.sum_univ_three, hmax0.1, hmax0.2.1, hmax0.2.2]
    norm_num [fig1Capacities]

/-- Hypothesis-sharpness counterexample: when $\sum_{j \in J} c_j < \sum_{i \in I} \max_{j \in J}
d_{ij}$ (violating the first condition of `IsCriticalPair` while keeping $|J| \ge 2$, $c_j > 0$,
$d_{ij} > 0$, and the second and third conditions satisfied), the critical inequality fails to be
valid for $\mathrm{conv}(\chi^L)$. -/
theorem not_isValidInequality_critical_chiL_of_demand_gt_cap :
    ∃ (c : Fin 2 → ℝ) (d : Fin 2 → Fin 2 → ℝ),
      (∀ j, 0 < c j) ∧ (∀ i j, 0 < d i j) ∧
      (∑ j : Fin 2, c j < ∑ i : Fin 2, maxDemandOn d Finset.univ i) ∧
      (∀ j₀ ∈ (Finset.univ : Finset (Fin 2)),
        ∑ j ∈ Finset.univ.erase j₀, c j < ∑ i : Fin 2, maxDemandOn d (Finset.univ.erase j₀) i) ∧
      ¬ IsValidInequality (convexHull ℝ (chiL c d))
        (criticalFacetFunctional c d Finset.univ Finset.univ)
        (criticalFacetRHS c d Finset.univ Finset.univ) := by
  let c : Fin 2 → ℝ := ![2, 2]
  let d : Fin 2 → Fin 2 → ℝ := ![![3, 3], ![3, 3]]
  have hmax : ∀ (S : Finset (Fin 2)), S.Nonempty → ∀ i : Fin 2, maxDemandOn d S i = 3 :=
    fun S hS i ↦ by
      rw [maxDemandOn_of_nonempty d hS]; obtain ⟨j₀, hj₀⟩ := hS
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by
        fin_cases i <;> fin_cases j <;> norm_num [d]) ?_
      exact (by fin_cases i <;> fin_cases j₀ <;> norm_num [d] : (3 : ℝ) ≤ d i j₀).trans
        (Finset.le_sup' (d i) hj₀)
  refine ⟨c, d, fun j ↦ by fin_cases j <;> norm_num [c],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [d], ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, hmax _ Finset.univ_nonempty 0,
      hmax _ Finset.univ_nonempty 1]; norm_num [c]
  · intro j₀ _; fin_cases j₀
    · change ∑ j ∈ Finset.univ.erase 0, c j < ∑ i, maxDemandOn d (Finset.univ.erase 0) i
      rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.sum_singleton,
        Fin.sum_univ_two, hmax _ (Finset.singleton_nonempty 1) 0,
        hmax _ (Finset.singleton_nonempty 1) 1]; norm_num [c]
    · change ∑ j ∈ Finset.univ.erase 1, c j < ∑ i, maxDemandOn d (Finset.univ.erase 1) i
      rw [show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide, Finset.sum_singleton,
        Fin.sum_univ_two, hmax _ (Finset.singleton_nonempty 0) 0,
        hmax _ (Finset.singleton_nonempty 0) 1]; norm_num [c]
  · intro hval
    have h0 := hval 0 (subset_convexHull ℝ _ (zero_mem_chiL c d))
    rw [map_zero, criticalFacetRHS_def, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two,
      Fin.sum_univ_two, hmax _ Finset.univ_nonempty 0, hmax _ Finset.univ_nonempty 1] at h0
    norm_num [c] at h0

end Papers.arxiv_2112_05252
