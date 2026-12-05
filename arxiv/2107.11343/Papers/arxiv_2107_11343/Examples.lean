module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rahul Mondal,
"Rough Cauchy sequences in a cone metric space", arXiv:2107.11343 (v1),
https://arxiv.org/abs/2107.11343. Original paper copyright (c) 2021 Rahul Mondal,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.ConeMetricSpace.Instances
public import Papers.arxiv_2107_11343.RoughCauchy

/-!
# Infinite-Dimensional Benchmarks and Counterexamples for Rough Cauchy Sequences

This module constructs infinite-dimensional Banach-space cone metric benchmarks and non-solid normal
cone counterexamples accompanying `Papers.arxiv_2107_11343.RoughCauchy` (`arXiv:2107.11343v1`),
under standard Lean axioms:

1. **Intended-domain benchmarks on $C([0, 1], \mathbb{R})$**: on the complete infinite-dimensional
   Banach space $C([0, 1], \mathbb{R})$ equipped with the solid normal cone
   `ConeMetric.posConeContinuousMap UnitInterval` and cone metric `ConeMetric.absSubContinuousMap`,
   we construct the oscillating sequence `Papers.arxiv_2107_11343.oscUnitSeq`, its asymptotically
   perturbed companion `Papers.arxiv_2107_11343.pertOscUnitSeq`, and the nonzero harmonic sequence
   `Papers.arxiv_2107_11343.harmonicUnitSeq`, certifying joint hypothesis inhabitation and
   non-triviality across all main rough Cauchy results.
2. **Non-solid Banach cone counterexamples on $\ell^2(\mathbb{N})$**: on the complete
   infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2` equipped with the coordinatewise
   nonnegative cone `ConeMetric.posConeLpTwo` (normal and symmetrically normal with constant $1$,
   yet having empty interior) and cone metric `ConeMetric.absSubLpTwo`, we refute the unguarded
   small-interior-element preliminary statement and show that
   `Papers.arxiv_2107_11343.constSingleLpTwoSeq` satisfies every hypothesis of the norm-difference
   convergence theorem at $r = 0$ except cone solidity while failing norm convergence to $0$.

## Main declarations

- `Papers.arxiv_2107_11343.UnitInterval`,
  `Papers.arxiv_2107_11343.completeSpace_continuousMap_unitInterval`,
  `Papers.arxiv_2107_11343.oscUnitSeq`, `Papers.arxiv_2107_11343.pertOscUnitSeq`,
  `Papers.arxiv_2107_11343.harmonicUnitSeq`.
- `Papers.arxiv_2107_11343.not_isCauchySeq_oscUnitSeq`,
  `Papers.arxiv_2107_11343.not_convergesTo_oscUnitSeq_zero`,
  `Papers.arxiv_2107_11343.roughConvergesTo_oscUnitSeq_zero`,
  `Papers.arxiv_2107_11343.isRoughConvergent_oscUnitSeq`,
  `Papers.arxiv_2107_11343.isRoughCauchySeq_one_oscUnitSeq`,
  `Papers.arxiv_2107_11343.benchmark_isRoughCauchySeq_of_half_isRoughConvergent`.
- `Papers.arxiv_2107_11343.isBoundedSeq_oscUnitSeq`,
  `Papers.arxiv_2107_11343.exists_isRoughCauchySeq_oscUnitSeq`,
  `Papers.arxiv_2107_11343.benchmark_exists_isRoughCauchySeq_of_isBoundedSeq`.
- `Papers.arxiv_2107_11343.oscUnitSeq_ne_pertOscUnitSeq`,
  `Papers.arxiv_2107_11343.tendsto_absSubContinuousMap_oscUnitSeq_pertOscUnitSeq`,
  `Papers.arxiv_2107_11343.not_isCauchySeq_pertOscUnitSeq`,
  `Papers.arxiv_2107_11343.isRoughCauchySeq_one_pertOscUnitSeq`,
  `Papers.arxiv_2107_11343.benchmark_isRoughCauchySeq_iff_of_tendsto_zero`.
- `Papers.arxiv_2107_11343.isRoughCauchySeq_dist_oscUnitSeq_pertOscUnitSeq`,
  `Papers.arxiv_2107_11343.not_isRoughCauchySeq_zero_dist_oscUnitSeq_constQuarter`,
  `Papers.arxiv_2107_11343.isRoughCauchySeq_dist_oscUnitSeq_constQuarter`,
  `Papers.arxiv_2107_11343.benchmark_isRoughCauchySeq_dist_of_isRoughCauchySeq`.
- `Papers.arxiv_2107_11343.harmonicUnitSeq_ne_zero`,
  `Papers.arxiv_2107_11343.convergesTo_harmonicUnitSeq_zero`,
  `Papers.arxiv_2107_11343.isRoughCauchySeq_zero_harmonicUnitSeq`,
  `Papers.arxiv_2107_11343.tendsto_absSubContinuousMap_harmonicUnitSeq_sub_zero`,
  `Papers.arxiv_2107_11343.eq_zero_of_isRoughCauchySeq_harmonicUnitSeq`,
  `Papers.arxiv_2107_11343.benchmark_tendsto_sub_zero_of_isRoughCauchySeq_of_convergesTo`.
- `Papers.arxiv_2107_11343.completeSpace_lpTwo`,
  `Papers.arxiv_2107_11343.not_exists_mem_interior_mul_norm_lt_posConeLpTwo`,
  `Papers.arxiv_2107_11343.constSingleLpTwoSeq`,
  `Papers.arxiv_2107_11343.counterexample_tendsto_sub_zero_posConeLpTwo`.

## Source correspondence

- `main.tex` (`arXiv:2107.11343v1`):
  - Section 2 preliminary interior-element statement (p. 3, line 93):
    `Papers.arxiv_2107_11343.not_exists_mem_interior_mul_norm_lt_posConeLpTwo`.
  - Theorem 3.1 (lines 109–115): `Papers.arxiv_2107_11343.not_isCauchySeq_oscUnitSeq`,
    `Papers.arxiv_2107_11343.roughConvergesTo_oscUnitSeq_zero`,
    `Papers.arxiv_2107_11343.isRoughConvergent_oscUnitSeq`,
    `Papers.arxiv_2107_11343.isRoughCauchySeq_one_oscUnitSeq`,
    `Papers.arxiv_2107_11343.benchmark_isRoughCauchySeq_of_half_isRoughConvergent`.
  - Theorem 3.2 (lines 119–125): `Papers.arxiv_2107_11343.isBoundedSeq_oscUnitSeq`,
    `Papers.arxiv_2107_11343.exists_isRoughCauchySeq_oscUnitSeq`,
    `Papers.arxiv_2107_11343.benchmark_exists_isRoughCauchySeq_of_isBoundedSeq`.
  - Theorem 3.3 (lines 127–134):
    `Papers.arxiv_2107_11343.isRoughCauchySeq_dist_oscUnitSeq_pertOscUnitSeq`,
    `Papers.arxiv_2107_11343.not_isRoughCauchySeq_zero_dist_oscUnitSeq_constQuarter`,
    `Papers.arxiv_2107_11343.isRoughCauchySeq_dist_oscUnitSeq_constQuarter`,
    `Papers.arxiv_2107_11343.benchmark_isRoughCauchySeq_dist_of_isRoughCauchySeq`.
  - Theorem 3.4 (lines 137–143): `Papers.arxiv_2107_11343.oscUnitSeq_ne_pertOscUnitSeq`,
    `Papers.arxiv_2107_11343.tendsto_absSubContinuousMap_oscUnitSeq_pertOscUnitSeq`,
    `Papers.arxiv_2107_11343.isRoughCauchySeq_one_pertOscUnitSeq`,
    `Papers.arxiv_2107_11343.benchmark_isRoughCauchySeq_iff_of_tendsto_zero`.
  - Theorem 3.5 (lines 147–153): `Papers.arxiv_2107_11343.harmonicUnitSeq_ne_zero`,
    `Papers.arxiv_2107_11343.tendsto_absSubContinuousMap_harmonicUnitSeq_sub_zero`,
    `Papers.arxiv_2107_11343.eq_zero_of_isRoughCauchySeq_harmonicUnitSeq`,
    `Papers.arxiv_2107_11343.benchmark_tendsto_sub_zero_of_isRoughCauchySeq_of_convergesTo`,
    `Papers.arxiv_2107_11343.counterexample_tendsto_sub_zero_posConeLpTwo`.

## Formalization Notes

In `arXiv:2107.11343v1`, the preliminary statement on p. 3 (line 93) asserts that for any normal
cone $P$ with constant $k$ and $\varepsilon > 0$ one can choose $c \in \mathrm{int}(P)$ with
$k \|c\| < \varepsilon$, and Theorem 3.5 (p. 4, lines 147–153) uses this choice without explicitly
repeating the solid-cone hypothesis $\mathrm{int}(P) \ne \emptyset$ of Huang and Zhang (2007). The
theorems `Papers.arxiv_2107_11343.not_exists_mem_interior_mul_norm_lt_posConeLpTwo` and
`Papers.arxiv_2107_11343.counterexample_tendsto_sub_zero_posConeLpTwo` exhibit a complete
infinite-dimensional real Banach space ($\ell^2(\mathbb{N})$) with a normal and symmetrically
normal cone of empty interior where both unguarded statements fail.
-/

@[expose] public section

open Filter Metric Set PaperLib
open PaperLib.ConeMetric
open scoped Topology ENNReal

namespace Papers.arxiv_2107_11343

/-! ### Infinite-Dimensional Intended-Domain Benchmarks on `C([0, 1], ℝ)` -/

/-- The compact real unit interval $[0, 1] \subseteq \mathbb{R}$ as a subtype, used as the domain
of the infinite-dimensional Banach space $C([0, 1], \mathbb{R})$. -/
abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

lemma unitInterval_def : UnitInterval = (Set.Icc (0 : ℝ) 1 : Type) := rfl

private def zeroUnitInterval : UnitInterval :=
  ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩

/-- The compact unit interval $[0, 1]$ is nonempty. -/
instance instNonemptyUnitInterval : Nonempty UnitInterval :=
  ⟨zeroUnitInterval⟩

/-- The Banach space $C([0, 1], \mathbb{R})$ of continuous real-valued functions on the compact unit
interval is a complete metric space. -/
theorem completeSpace_continuousMap_unitInterval : CompleteSpace C(UnitInterval, ℝ) :=
  (ContinuousMap.isometryEquivBoundedOfCompact UnitInterval ℝ).completeSpace_iff.mpr inferInstance

/-- Oscillating sequence of constant functions $u_n = ((-1)^n / 4) \cdot \mathbf{1}$ in
$C([0, 1], \mathbb{R})$. -/
noncomputable def oscUnitSeq (n : ℕ) : C(UnitInterval, ℝ) :=
  (((-1 : ℝ) ^ n) * (4⁻¹ : ℝ)) • (1 : C(UnitInterval, ℝ))

lemma oscUnitSeq_def (n : ℕ) :
    oscUnitSeq n = (((-1 : ℝ) ^ n) * (4⁻¹ : ℝ)) • (1 : C(UnitInterval, ℝ)) := rfl

@[simp, grind =]
lemma oscUnitSeq_apply (n : ℕ) (t : UnitInterval) :
    oscUnitSeq n t = (-1 : ℝ) ^ n * (4⁻¹ : ℝ) := by
  simp [oscUnitSeq_def]

/-- Perturbed oscillating sequence $v_n = ((-1)^n / 4 + (n + 1)^{-1}) \cdot \mathbf{1}$ in
$C([0, 1], \mathbb{R})$. -/
noncomputable def pertOscUnitSeq (n : ℕ) : C(UnitInterval, ℝ) :=
  (((-1 : ℝ) ^ n) * (4⁻¹ : ℝ) + ((n : ℝ) + 1)⁻¹) • (1 : C(UnitInterval, ℝ))

lemma pertOscUnitSeq_def (n : ℕ) :
    pertOscUnitSeq n =
      (((-1 : ℝ) ^ n) * (4⁻¹ : ℝ) + ((n : ℝ) + 1)⁻¹) • (1 : C(UnitInterval, ℝ)) := rfl

@[simp, grind =]
lemma pertOscUnitSeq_apply (n : ℕ) (t : UnitInterval) :
    pertOscUnitSeq n t = (-1 : ℝ) ^ n * (4⁻¹ : ℝ) + ((n : ℝ) + 1)⁻¹ := by
  simp [pertOscUnitSeq_def]

/-- Harmonic sequence of positive constant functions $h_n = (n + 1)^{-1} \cdot \mathbf{1}$ in
$C([0, 1], \mathbb{R})$. -/
noncomputable def harmonicUnitSeq (n : ℕ) : C(UnitInterval, ℝ) :=
  ((n : ℝ) + 1)⁻¹ • (1 : C(UnitInterval, ℝ))

lemma harmonicUnitSeq_def (n : ℕ) :
    harmonicUnitSeq n = ((n : ℝ) + 1)⁻¹ • (1 : C(UnitInterval, ℝ)) := rfl

@[simp, grind =]
lemma harmonicUnitSeq_apply (n : ℕ) (t : UnitInterval) :
    harmonicUnitSeq n t = ((n : ℝ) + 1)⁻¹ := by
  simp [harmonicUnitSeq_def]

private lemma abs_oscUnitSeq_eq_quarter (n : ℕ) (t : UnitInterval) :
    |oscUnitSeq n t| = (4⁻¹ : ℝ) := by
  rw [oscUnitSeq_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  norm_num

private lemma even_neg_one_pow (m : ℕ) : (-1 : ℝ) ^ (2 * m) = 1 := by
  rw [pow_mul]
  norm_num

private lemma odd_neg_one_pow (m : ℕ) : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
  rw [pow_succ, even_neg_one_pow, mul_neg_one]

/-- The oscillating sequence `oscUnitSeq` is not an ordinary cone Cauchy sequence in
$(C([0, 1], \mathbb{R}), d_{C([0, 1])})$. -/
theorem not_isCauchySeq_oscUnitSeq :
    ¬ IsCauchySeq (posConeContinuousMap UnitInterval) absSubContinuousMap oscUnitSeq := by
  intro hcauchy
  let ε : C(UnitInterval, ℝ) := (4⁻¹ : ℝ) • (1 : C(UnitInterval, ℝ))
  have hε : coneLl (posConeContinuousMap UnitInterval) 0 ε := by
    rw [coneLl_posConeContinuousMap_iff]
    intro t
    simp only [ContinuousMap.zero_apply, ε, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one]
    norm_num
  obtain ⟨m, hm⟩ := isCauchySeq_iff.mp hcauchy ε hε
  have hpair :=
    coneLl_posConeContinuousMap_iff.mp (hm (2 * m) (by omega) (2 * m + 1) (by omega))
      zeroUnitInterval
  simp only [absSubContinuousMap_apply, oscUnitSeq_apply, even_neg_one_pow, odd_neg_one_pow, ε,
    ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one] at hpair
  norm_num at hpair

/-- The oscillating sequence `oscUnitSeq` does not cone-converge to `0` in
$(C([0, 1], \mathbb{R}), d_{C([0, 1])})$. -/
theorem not_convergesTo_oscUnitSeq_zero :
    ¬ ConvergesTo (posConeContinuousMap UnitInterval) absSubContinuousMap oscUnitSeq 0 :=
  fun hconv ↦ not_isCauchySeq_oscUnitSeq
    (isCauchySeq_of_convergesTo isCone_posConeContinuousMap isConeMetric_absSubContinuousMap hconv)

/-- The constant-one function $\mathbf{1} \in C([0, 1], \mathbb{R})$ satisfies $0 \ll_P \mathbf{1}$
with respect to `posConeContinuousMap UnitInterval`. -/
theorem coneLl_zero_one_posConeContinuousMap :
    coneLl (posConeContinuousMap UnitInterval) 0 (1 : C(UnitInterval, ℝ)) :=
  coneLl_zero_left.mpr one_mem_interior_posConeContinuousMap

/-- The constant-one function $\mathbf{1} \in C([0, 1], \mathbb{R})$ is an admissible rough radius
with respect to `posConeContinuousMap UnitInterval`. -/
theorem isRoughRadius_one_posConeContinuousMap :
    IsRoughRadius (posConeContinuousMap UnitInterval) (1 : C(UnitInterval, ℝ)) :=
  IsRoughRadius.of_coneLl coneLl_zero_one_posConeContinuousMap

/-- The oscillating sequence `oscUnitSeq` is $((1 / 2) \cdot \mathbf{1})$-convergent to $0$ in
$(C([0, 1], \mathbb{R}), d_{C([0, 1])})$. -/
theorem roughConvergesTo_oscUnitSeq_zero :
    RoughConvergesTo (posConeContinuousMap UnitInterval) absSubContinuousMap
      ((2⁻¹ : ℝ) • (1 : C(UnitInterval, ℝ))) oscUnitSeq 0 := by
  rw [roughConvergesTo_iff]
  intro ε hε
  refine ⟨0, fun n _ ↦ ?_⟩
  rw [coneLl_posConeContinuousMap_iff]
  intro t
  have hεt : 0 < ε t := by
    simpa only [ContinuousMap.zero_apply] using coneLl_posConeContinuousMap_iff.mp hε t
  simp only [absSubContinuousMap_apply, ContinuousMap.zero_apply, sub_zero,
    abs_oscUnitSeq_eq_quarter, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, smul_eq_mul, mul_one]
  linarith

/-- The oscillating sequence `oscUnitSeq` is $((1 / 2) \cdot \mathbf{1})$-convergent in
$(C([0, 1], \mathbb{R}), d_{C([0, 1])})$. -/
theorem isRoughConvergent_oscUnitSeq :
    IsRoughConvergent (posConeContinuousMap UnitInterval) absSubContinuousMap
      ((2⁻¹ : ℝ) • (1 : C(UnitInterval, ℝ))) oscUnitSeq :=
  isRoughConvergent_iff.mpr ⟨0, roughConvergesTo_oscUnitSeq_zero⟩

/-- The oscillating sequence `oscUnitSeq` is $\mathbf{1}$-Cauchy in
$(C([0, 1], \mathbb{R}), d_{C([0, 1])})$, deduced from $((1 / 2) \cdot \mathbf{1})$-convergence via
`Papers.arxiv_2107_11343.isRoughCauchySeq_of_half_isRoughConvergent`. -/
theorem isRoughCauchySeq_one_oscUnitSeq :
    IsRoughCauchySeq (posConeContinuousMap UnitInterval) absSubContinuousMap 1 oscUnitSeq :=
  isRoughCauchySeq_of_half_isRoughConvergent isCone_posConeContinuousMap
    isConeMetric_absSubContinuousMap isRoughConvergent_oscUnitSeq

/-- Infinite-dimensional benchmark on $C([0, 1], \mathbb{R})$ certifying that `oscUnitSeq` is not
ordinary Cauchy, is $((1 / 2) \cdot \mathbf{1})$-convergent, and is $\mathbf{1}$-Cauchy for the
admissible interior rough radius $\mathbf{1}$. -/
theorem benchmark_isRoughCauchySeq_of_half_isRoughConvergent :
    ¬ FiniteDimensional ℝ C(UnitInterval, ℝ) ∧
      CompleteSpace C(UnitInterval, ℝ) ∧
      IsCone (posConeContinuousMap UnitInterval) ∧
      IsConeMetric (posConeContinuousMap UnitInterval) absSubContinuousMap ∧
      IsRoughRadius (posConeContinuousMap UnitInterval) 1 ∧
      ¬ IsCauchySeq (posConeContinuousMap UnitInterval) absSubContinuousMap oscUnitSeq ∧
      IsRoughConvergent (posConeContinuousMap UnitInterval) absSubContinuousMap
        ((2⁻¹ : ℝ) • (1 : C(UnitInterval, ℝ))) oscUnitSeq ∧
      IsRoughCauchySeq (posConeContinuousMap UnitInterval) absSubContinuousMap 1 oscUnitSeq :=
  ⟨not_finiteDimensional_continuousMap_unitInterval,
    completeSpace_continuousMap_unitInterval,
    isCone_posConeContinuousMap,
    isConeMetric_absSubContinuousMap,
    isRoughRadius_one_posConeContinuousMap,
    not_isCauchySeq_oscUnitSeq,
    isRoughConvergent_oscUnitSeq,
    isRoughCauchySeq_one_oscUnitSeq⟩

/-- The oscillating sequence `oscUnitSeq` is cone-bounded in
$(C([0, 1], \mathbb{R}), d_{C([0, 1])})$, witnessed explicitly by
$\mathbf{1} \in \mathrm{int}(P)$. -/
theorem isBoundedSeq_oscUnitSeq :
    IsBoundedSeq (posConeContinuousMap UnitInterval) absSubContinuousMap oscUnitSeq := by
  rw [isBoundedSeq_iff]
  refine ⟨1, one_mem_interior_posConeContinuousMap, fun m n ↦ ?_⟩
  rw [coneLl_posConeContinuousMap_iff]
  intro t
  have hle : |oscUnitSeq m t - oscUnitSeq n t| ≤ |oscUnitSeq m t| + |oscUnitSeq n t| :=
    abs_sub (oscUnitSeq m t) (oscUnitSeq n t)
  rw [abs_oscUnitSeq_eq_quarter, abs_oscUnitSeq_eq_quarter] at hle
  simp only [absSubContinuousMap_apply, ContinuousMap.one_apply]
  linarith

/-- Existence of an admissible rough radius making `oscUnitSeq` rough Cauchy in
$(C([0, 1], \mathbb{R}), d_{C([0, 1])})$, obtained directly from
`Papers.arxiv_2107_11343.exists_isRoughCauchySeq_of_isBoundedSeq`. -/
theorem exists_isRoughCauchySeq_oscUnitSeq :
    ∃ r : C(UnitInterval, ℝ),
      IsRoughRadius (posConeContinuousMap UnitInterval) r ∧
        IsRoughCauchySeq (posConeContinuousMap UnitInterval) absSubContinuousMap r oscUnitSeq :=
  exists_isRoughCauchySeq_of_isBoundedSeq isCone_posConeContinuousMap isBoundedSeq_oscUnitSeq

/-- Infinite-dimensional benchmark on $C([0, 1], \mathbb{R})$ certifying cone boundedness of the
non-Cauchy sequence `oscUnitSeq` (witnessed by $\mathbf{1} \in \mathrm{int}(P)$) together with rough
Cauchyness for an admissible rough radius. -/
theorem benchmark_exists_isRoughCauchySeq_of_isBoundedSeq :
    ¬ FiniteDimensional ℝ C(UnitInterval, ℝ) ∧
      (1 : C(UnitInterval, ℝ)) ∈ interior (posConeContinuousMap UnitInterval) ∧
      IsBoundedSeq (posConeContinuousMap UnitInterval) absSubContinuousMap oscUnitSeq ∧
      ¬ IsCauchySeq (posConeContinuousMap UnitInterval) absSubContinuousMap oscUnitSeq ∧
      ∃ r : C(UnitInterval, ℝ),
        IsRoughRadius (posConeContinuousMap UnitInterval) r ∧
          IsRoughCauchySeq (posConeContinuousMap UnitInterval) absSubContinuousMap r oscUnitSeq :=
  ⟨not_finiteDimensional_continuousMap_unitInterval,
    one_mem_interior_posConeContinuousMap,
    isBoundedSeq_oscUnitSeq,
    not_isCauchySeq_oscUnitSeq,
    exists_isRoughCauchySeq_oscUnitSeq⟩

/-- The sequences `oscUnitSeq` and `pertOscUnitSeq` are distinct sequences in
$C([0, 1], \mathbb{R})$. -/
theorem oscUnitSeq_ne_pertOscUnitSeq : oscUnitSeq ≠ pertOscUnitSeq := by
  intro h
  have h0 : oscUnitSeq 0 zeroUnitInterval = pertOscUnitSeq 0 zeroUnitInterval :=
    DFunLike.congr_fun (congr_fun h 0) zeroUnitInterval
  simp only [oscUnitSeq_apply, pertOscUnitSeq_apply] at h0
  norm_num at h0

/-- Pointwise cone distance between `oscUnitSeq n` and `pertOscUnitSeq n` equals
`harmonicUnitSeq n`. -/
@[simp]
theorem absSubContinuousMap_oscUnitSeq_pertOscUnitSeq (n : ℕ) :
    absSubContinuousMap (oscUnitSeq n) (pertOscUnitSeq n) = harmonicUnitSeq n := by
  ext t
  have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  simp only [absSubContinuousMap_apply, oscUnitSeq_apply, pertOscUnitSeq_apply,
    harmonicUnitSeq_apply, sub_add_cancel_left, abs_neg, abs_of_pos hpos]

/-- The harmonic sequence `harmonicUnitSeq` converges to $0$ in the supremum norm topology of
$C([0, 1], \mathbb{R})$. -/
theorem tendsto_harmonicUnitSeq_zero :
    Filter.Tendsto harmonicUnitSeq Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_zero_right, (harmonicUnitSeq n).norm_lt_iff hε]
  intro t
  have hn_pos : 0 < (n : ℝ) + 1 := by positivity
  rw [harmonicUnitSeq_apply, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have hlt : 1 / ε < (n : ℝ) + 1 := by
    have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  exact (inv_lt_comm₀ hε hn_pos).mp (by simpa only [one_div] using hlt)

/-- The cone distance $d_{C([0, 1])}(\text{oscUnitSeq}_n, \text{pertOscUnitSeq}_n)$ converges to
$0$ in the norm topology of $C([0, 1], \mathbb{R})$. -/
theorem tendsto_absSubContinuousMap_oscUnitSeq_pertOscUnitSeq :
    Filter.Tendsto (fun n ↦ absSubContinuousMap (oscUnitSeq n) (pertOscUnitSeq n))
      Filter.atTop (nhds 0) := by
  simpa only [absSubContinuousMap_oscUnitSeq_pertOscUnitSeq] using tendsto_harmonicUnitSeq_zero

/-- The perturbed oscillating sequence `pertOscUnitSeq` is not an ordinary cone Cauchy sequence in
$(C([0, 1], \mathbb{R}), d_{C([0, 1])})$. -/
theorem not_isCauchySeq_pertOscUnitSeq :
    ¬ IsCauchySeq (posConeContinuousMap UnitInterval) absSubContinuousMap pertOscUnitSeq := by
  intro hcauchy
  have hiff := isRoughCauchySeq_iff_of_tendsto_zero isCone_posConeContinuousMap
    isConeMetric_absSubContinuousMap tendsto_absSubContinuousMap_oscUnitSeq_pertOscUnitSeq 0
  exact not_isCauchySeq_oscUnitSeq
    (isRoughCauchySeq_zero_iff.mp (hiff.mpr (isRoughCauchySeq_zero_iff.mpr hcauchy)))

/-- The perturbed oscillating sequence `pertOscUnitSeq` is $\mathbf{1}$-Cauchy in
$(C([0, 1], \mathbb{R}), d_{C([0, 1])})$, transferred from `oscUnitSeq` via
`Papers.arxiv_2107_11343.isRoughCauchySeq_iff_of_tendsto_zero`. -/
theorem isRoughCauchySeq_one_pertOscUnitSeq :
    IsRoughCauchySeq (posConeContinuousMap UnitInterval) absSubContinuousMap 1 pertOscUnitSeq :=
  (isRoughCauchySeq_iff_of_tendsto_zero isCone_posConeContinuousMap
    isConeMetric_absSubContinuousMap tendsto_absSubContinuousMap_oscUnitSeq_pertOscUnitSeq 1).mp
    isRoughCauchySeq_one_oscUnitSeq

/-- Infinite-dimensional benchmark on $C([0, 1], \mathbb{R})$ certifying asymptotic transfer of
$\mathbf{1}$-Cauchyness between distinct non-Cauchy sequences `oscUnitSeq` and `pertOscUnitSeq`. -/
theorem benchmark_isRoughCauchySeq_iff_of_tendsto_zero :
    ¬ FiniteDimensional ℝ C(UnitInterval, ℝ) ∧
      oscUnitSeq ≠ pertOscUnitSeq ∧
      ¬ IsCauchySeq (posConeContinuousMap UnitInterval) absSubContinuousMap oscUnitSeq ∧
      ¬ IsCauchySeq (posConeContinuousMap UnitInterval) absSubContinuousMap pertOscUnitSeq ∧
      Filter.Tendsto (fun n ↦ absSubContinuousMap (oscUnitSeq n) (pertOscUnitSeq n))
        Filter.atTop (nhds 0) ∧
      IsRoughCauchySeq (posConeContinuousMap UnitInterval) absSubContinuousMap 1 pertOscUnitSeq :=
  ⟨not_finiteDimensional_continuousMap_unitInterval,
    oscUnitSeq_ne_pertOscUnitSeq,
    not_isCauchySeq_oscUnitSeq,
    not_isCauchySeq_pertOscUnitSeq,
    tendsto_absSubContinuousMap_oscUnitSeq_pertOscUnitSeq,
    isRoughCauchySeq_one_pertOscUnitSeq⟩

/-- The constant function $2 \cdot \mathbf{1} \in C([0, 1], \mathbb{R})$ satisfies
$0 \ll_P 2 \cdot \mathbf{1}$ with respect to `posConeContinuousMap UnitInterval`. -/
theorem coneLl_two_smul_one_posConeContinuousMap :
    coneLl (posConeContinuousMap UnitInterval) 0 ((2 : ℝ) • (1 : C(UnitInterval, ℝ))) := by
  simpa only [smul_zero] using
    (isCone_posConeContinuousMap (K := UnitInterval)).coneLl_smul_of_pos zero_lt_two
      coneLl_zero_one_posConeContinuousMap

private lemma half_smul_two_smul_one_eq_one :
    ((1 / (2 * (1 : ℝ) ^ 2) : ℝ) • ((2 : ℝ) • (1 : C(UnitInterval, ℝ)))) =
      (1 : C(UnitInterval, ℝ)) := by
  rw [smul_smul]
  norm_num

/-- Rough Cauchyness in norm of $n \mapsto d_{C([0, 1])}(\text{oscUnitSeq}_n,
\text{pertOscUnitSeq}_n)$ at radius $\|2 \cdot \mathbf{1}\|$, deduced via
`Papers.arxiv_2107_11343.isRoughCauchySeq_dist_of_isRoughCauchySeq` with normality constant
$k = 1$. -/
theorem isRoughCauchySeq_dist_oscUnitSeq_pertOscUnitSeq :
    NormedRough.IsRoughCauchySeq ‖(2 : ℝ) • (1 : C(UnitInterval, ℝ))‖
      (fun n ↦ absSubContinuousMap (oscUnitSeq n) (pertOscUnitSeq n)) :=
  isRoughCauchySeq_dist_of_isRoughCauchySeq isCone_posConeContinuousMap
    isConeMetric_absSubContinuousMap isNormalConeWith_posConeContinuousMap
    isSymmetricNormalWith_posConeContinuousMap coneLl_two_smul_one_posConeContinuousMap
    (by rw [half_smul_two_smul_one_eq_one]; exact isRoughCauchySeq_one_oscUnitSeq)
    (by rw [half_smul_two_smul_one_eq_one]; exact isRoughCauchySeq_one_pertOscUnitSeq)

/-- The sequence of cone distances between `oscUnitSeq` and the constant function
$(1 / 4) \cdot \mathbf{1}$ is not $0$-Cauchy in the norm of $C([0, 1], \mathbb{R})$. -/
theorem not_isRoughCauchySeq_zero_dist_oscUnitSeq_constQuarter :
    ¬ NormedRough.IsRoughCauchySeq 0
      (fun n ↦ absSubContinuousMap (oscUnitSeq n) ((4⁻¹ : ℝ) • (1 : C(UnitInterval, ℝ)))) := by
  intro hcauchy
  obtain ⟨m, hm⟩ := NormedRough.isRoughCauchySeq_iff.mp hcauchy (4⁻¹ : ℝ) (by norm_num)
  have hlt := hm (2 * m) (by omega) (2 * m + 1) (by omega)
  let diff : C(UnitInterval, ℝ) :=
    absSubContinuousMap (oscUnitSeq (2 * m)) ((4⁻¹ : ℝ) • (1 : C(UnitInterval, ℝ))) -
      absSubContinuousMap (oscUnitSeq (2 * m + 1)) ((4⁻¹ : ℝ) • (1 : C(UnitInterval, ℝ)))
  have heval : ‖diff zeroUnitInterval‖ ≤ ‖diff‖ := diff.norm_coe_le_norm zeroUnitInterval
  have hval : ‖diff zeroUnitInterval‖ = (2⁻¹ : ℝ) := by
    simp only [diff, ContinuousMap.sub_apply, absSubContinuousMap_apply, oscUnitSeq_apply,
      even_neg_one_pow, odd_neg_one_pow, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one, Real.norm_eq_abs]
    norm_num
  have hlt' : ‖diff‖ < (0 : ℝ) + 4⁻¹ := hlt
  linarith

/-- Rough Cauchyness in norm of the non-Cauchy distance sequence
$n \mapsto d_{C([0, 1])}(\text{oscUnitSeq}_n, (1 / 4) \cdot \mathbf{1})$ at radius
$\|2 \cdot \mathbf{1}\|$, deduced via
`Papers.arxiv_2107_11343.isRoughCauchySeq_dist_of_isRoughCauchySeq`. -/
theorem isRoughCauchySeq_dist_oscUnitSeq_constQuarter :
    NormedRough.IsRoughCauchySeq ‖(2 : ℝ) • (1 : C(UnitInterval, ℝ))‖
      (fun n ↦ absSubContinuousMap (oscUnitSeq n) ((4⁻¹ : ℝ) • (1 : C(UnitInterval, ℝ)))) :=
  isRoughCauchySeq_dist_of_isRoughCauchySeq isCone_posConeContinuousMap
    isConeMetric_absSubContinuousMap isNormalConeWith_posConeContinuousMap
    isSymmetricNormalWith_posConeContinuousMap coneLl_two_smul_one_posConeContinuousMap
    (by rw [half_smul_two_smul_one_eq_one]; exact isRoughCauchySeq_one_oscUnitSeq)
    (by
      rw [half_smul_two_smul_one_eq_one]
      exact isRoughCauchySeq_const isCone_posConeContinuousMap isConeMetric_absSubContinuousMap
        (interior_subset one_mem_interior_posConeContinuousMap) _)

/-- Infinite-dimensional benchmark on $C([0, 1], \mathbb{R})$ with $k = 1$ and
$r = 2 \cdot \mathbf{1}$ certifying rough Cauchyness of pairwise cone-distance sequences both for
two non-Cauchy input sequences (`oscUnitSeq`, `pertOscUnitSeq`) and for a pair whose distance
sequence is not $0$-Cauchy in norm. -/
theorem benchmark_isRoughCauchySeq_dist_of_isRoughCauchySeq :
    ¬ FiniteDimensional ℝ C(UnitInterval, ℝ) ∧
      IsNormalConeWith (posConeContinuousMap UnitInterval) 1 ∧
      IsSymmetricNormalWith (posConeContinuousMap UnitInterval) 1 ∧
      coneLl (posConeContinuousMap UnitInterval) 0 ((2 : ℝ) • (1 : C(UnitInterval, ℝ))) ∧
      ¬ IsCauchySeq (posConeContinuousMap UnitInterval) absSubContinuousMap oscUnitSeq ∧
      ¬ IsCauchySeq (posConeContinuousMap UnitInterval) absSubContinuousMap pertOscUnitSeq ∧
      IsRoughCauchySeq (posConeContinuousMap UnitInterval) absSubContinuousMap
        ((1 / (2 * (1 : ℝ) ^ 2) : ℝ) • ((2 : ℝ) • (1 : C(UnitInterval, ℝ)))) oscUnitSeq ∧
      IsRoughCauchySeq (posConeContinuousMap UnitInterval) absSubContinuousMap
        ((1 / (2 * (1 : ℝ) ^ 2) : ℝ) • ((2 : ℝ) • (1 : C(UnitInterval, ℝ)))) pertOscUnitSeq ∧
      NormedRough.IsRoughCauchySeq ‖(2 : ℝ) • (1 : C(UnitInterval, ℝ))‖
        (fun n ↦ absSubContinuousMap (oscUnitSeq n) (pertOscUnitSeq n)) ∧
      ¬ NormedRough.IsRoughCauchySeq 0
        (fun n ↦ absSubContinuousMap (oscUnitSeq n) ((4⁻¹ : ℝ) • (1 : C(UnitInterval, ℝ)))) ∧
      NormedRough.IsRoughCauchySeq ‖(2 : ℝ) • (1 : C(UnitInterval, ℝ))‖
        (fun n ↦ absSubContinuousMap (oscUnitSeq n) ((4⁻¹ : ℝ) • (1 : C(UnitInterval, ℝ)))) :=
  ⟨not_finiteDimensional_continuousMap_unitInterval,
    isNormalConeWith_posConeContinuousMap,
    isSymmetricNormalWith_posConeContinuousMap,
    coneLl_two_smul_one_posConeContinuousMap,
    not_isCauchySeq_oscUnitSeq,
    not_isCauchySeq_pertOscUnitSeq,
    by rw [half_smul_two_smul_one_eq_one]; exact isRoughCauchySeq_one_oscUnitSeq,
    by rw [half_smul_two_smul_one_eq_one]; exact isRoughCauchySeq_one_pertOscUnitSeq,
    isRoughCauchySeq_dist_oscUnitSeq_pertOscUnitSeq,
    not_isRoughCauchySeq_zero_dist_oscUnitSeq_constQuarter,
    isRoughCauchySeq_dist_oscUnitSeq_constQuarter⟩

/-- Every term of `harmonicUnitSeq` is nonzero in $C([0, 1], \mathbb{R})$. -/
theorem harmonicUnitSeq_ne_zero (n : ℕ) : harmonicUnitSeq n ≠ 0 := by
  intro h
  have h0 : harmonicUnitSeq n zeroUnitInterval = (0 : C(UnitInterval, ℝ)) zeroUnitInterval :=
    DFunLike.congr_fun h zeroUnitInterval
  simp only [harmonicUnitSeq_apply, ContinuousMap.zero_apply] at h0
  have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  exact hpos.ne' h0

/-- The harmonic sequence `harmonicUnitSeq` cone-converges to $0$ in
$(C([0, 1], \mathbb{R}), d_{C([0, 1])})$. -/
theorem convergesTo_harmonicUnitSeq_zero :
    ConvergesTo (posConeContinuousMap UnitInterval) absSubContinuousMap harmonicUnitSeq 0 :=
  convergesTo_absSubContinuousMap_iff.mpr tendsto_harmonicUnitSeq_zero

/-- The harmonic sequence `harmonicUnitSeq` is $0$-Cauchy in
$(C([0, 1], \mathbb{R}), d_{C([0, 1])})$. -/
theorem isRoughCauchySeq_zero_harmonicUnitSeq :
    IsRoughCauchySeq (posConeContinuousMap UnitInterval) absSubContinuousMap 0 harmonicUnitSeq :=
  isRoughCauchySeq_zero_iff.mpr
    (isCauchySeq_of_convergesTo isCone_posConeContinuousMap isConeMetric_absSubContinuousMap
      convergesTo_harmonicUnitSeq_zero)

/-- For every $n \in \mathbb{N}$, $d_{C([0, 1])}(\text{harmonicUnitSeq}_n, 0) - 0$ lies in
`posConeContinuousMap UnitInterval`. -/
theorem sub_zero_mem_posConeContinuousMap_harmonicUnitSeq (n : ℕ) :
    absSubContinuousMap (harmonicUnitSeq n) 0 - 0 ∈ posConeContinuousMap UnitInterval := by
  rw [sub_zero]
  exact isConeMetric_absSubContinuousMap.mem_cone (harmonicUnitSeq n) 0

/-- Norm convergence of $d_{C([0, 1])}(\text{harmonicUnitSeq}_n, 0) - 0$ to $0$ in
$C([0, 1], \mathbb{R})$, deduced directly via
`Papers.arxiv_2107_11343.tendsto_sub_zero_of_isRoughCauchySeq_of_convergesTo`. -/
theorem tendsto_absSubContinuousMap_harmonicUnitSeq_sub_zero :
    Filter.Tendsto (fun n ↦ absSubContinuousMap (harmonicUnitSeq n) 0 - 0)
      Filter.atTop (nhds 0) :=
  tendsto_sub_zero_of_isRoughCauchySeq_of_convergesTo isCone_posConeContinuousMap
    interior_posConeContinuousMap_nonempty isConeMetric_absSubContinuousMap
    isNormalConeWith_posConeContinuousMap isRoughCauchySeq_zero_harmonicUnitSeq
    convergesTo_harmonicUnitSeq_zero sub_zero_mem_posConeContinuousMap_harmonicUnitSeq

/-- For `harmonicUnitSeq` on $(C([0, 1], \mathbb{R}), d_{C([0, 1])})$, $r = 0$ is the unique
roughness radius $r \in C([0, 1], \mathbb{R})$ for which `harmonicUnitSeq` is $r$-Cauchy and
$d_{C([0, 1])}(\text{harmonicUnitSeq}_n, 0) - r$ belongs to `posConeContinuousMap UnitInterval` for
all $n \in \mathbb{N}$. -/
theorem eq_zero_of_isRoughCauchySeq_harmonicUnitSeq {r : C(UnitInterval, ℝ)}
    (hcauchy :
      IsRoughCauchySeq (posConeContinuousMap UnitInterval) absSubContinuousMap r harmonicUnitSeq)
    (hmem : ∀ n : ℕ,
      absSubContinuousMap (harmonicUnitSeq n) 0 - r ∈ posConeContinuousMap UnitInterval) :
    r = 0 :=
  eq_zero_of_isRoughCauchySeq_of_convergesTo_of_sub_mem isCone_posConeContinuousMap
    interior_posConeContinuousMap_nonempty isConeMetric_absSubContinuousMap
    isNormalConeWith_posConeContinuousMap hcauchy convergesTo_harmonicUnitSeq_zero hmem

/-- Infinite-dimensional benchmark on $C([0, 1], \mathbb{R})$ certifying joint inhabitation of all
hypotheses of `Papers.arxiv_2107_11343.tendsto_sub_zero_of_isRoughCauchySeq_of_convergesTo` by the
non-constant nonzero sequence `harmonicUnitSeq` at roughness radius $r = 0$. -/
theorem benchmark_tendsto_sub_zero_of_isRoughCauchySeq_of_convergesTo :
    ¬ FiniteDimensional ℝ C(UnitInterval, ℝ) ∧
      CompleteSpace C(UnitInterval, ℝ) ∧
      (interior (posConeContinuousMap UnitInterval)).Nonempty ∧
      IsNormalConeWith (posConeContinuousMap UnitInterval) 1 ∧
      (∀ n : ℕ, harmonicUnitSeq n ≠ 0) ∧
      IsRoughRadius (posConeContinuousMap UnitInterval) 0 ∧
      IsRoughCauchySeq (posConeContinuousMap UnitInterval) absSubContinuousMap 0 harmonicUnitSeq ∧
      ConvergesTo (posConeContinuousMap UnitInterval) absSubContinuousMap harmonicUnitSeq 0 ∧
      (∀ n : ℕ,
        absSubContinuousMap (harmonicUnitSeq n) 0 - 0 ∈ posConeContinuousMap UnitInterval) ∧
      Filter.Tendsto (fun n ↦ absSubContinuousMap (harmonicUnitSeq n) 0 - 0)
        Filter.atTop (nhds 0) :=
  ⟨not_finiteDimensional_continuousMap_unitInterval,
    completeSpace_continuousMap_unitInterval,
    interior_posConeContinuousMap_nonempty,
    isNormalConeWith_posConeContinuousMap,
    harmonicUnitSeq_ne_zero,
    IsRoughRadius.zero,
    isRoughCauchySeq_zero_harmonicUnitSeq,
    convergesTo_harmonicUnitSeq_zero,
    sub_zero_mem_posConeContinuousMap_harmonicUnitSeq,
    tendsto_absSubContinuousMap_harmonicUnitSeq_sub_zero⟩

/-! ### Infinite-Dimensional Non-Solid Banach Cone Counterexamples on `ℓ²(ℕ)` -/

/-- The sequence space $\ell^2(\mathbb{N})$ is a complete metric space (hence a real Banach
space). -/
theorem completeSpace_lpTwo : CompleteSpace (lp (fun _ : ℕ ↦ ℝ) 2) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  infer_instance

/-- In the infinite-dimensional real Banach space $\ell^2(\mathbb{N})$, `posConeLpTwo` is a cone
that is normal with constant $k = 1$, yet no element $c \in \mathrm{int}(\text{posConeLpTwo})$
satisfies $1 \cdot \|c\| < 1$ because `interior posConeLpTwo` is empty. -/
theorem not_exists_mem_interior_mul_norm_lt_posConeLpTwo :
    IsCone posConeLpTwo ∧
      IsNormalConeWith posConeLpTwo 1 ∧
      ¬ ∃ c ∈ interior posConeLpTwo, (1 : ℝ) * ‖c‖ < 1 := by
  refine ⟨isCone_posConeLpTwo, isNormalConeWith_posConeLpTwo, ?_⟩
  rintro ⟨c, hc, -⟩
  exact not_nonempty_interior_posConeLpTwo ⟨c, hc⟩

/-- Constant sequence in $\ell^2(\mathbb{N})$ equal at every index to the standard basis vector
$e_0 = (1, 0, 0, \dots)$. -/
noncomputable def constSingleLpTwoSeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 :=
  fun _ ↦ lp.single 2 0 (1 : ℝ)

lemma constSingleLpTwoSeq_def :
    constSingleLpTwoSeq = fun _ : ℕ ↦ lp.single 2 0 (1 : ℝ) := rfl

@[simp, grind =]
lemma constSingleLpTwoSeq_apply (n : ℕ) :
    constSingleLpTwoSeq n = lp.single 2 0 (1 : ℝ) := rfl

/-- Counterexample on $\ell^2(\mathbb{N})$ showing that without the solid-cone hypothesis
`(interior P).Nonempty`, a sequence in a cone metric space over a normal (and symmetrically normal)
cone in an infinite-dimensional real Banach space can be $0$-Cauchy, cone-converge to $0$, and
satisfy $d(u_n, 0) - 0 \in P$ for all $n \in \mathbb{N}$ while $d(u_n, 0) - 0$ fails to converge to
$0$ in norm. -/
theorem counterexample_tendsto_sub_zero_posConeLpTwo :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      IsCone posConeLpTwo ∧
      IsNormalConeWith posConeLpTwo 1 ∧
      IsSymmetricNormalWith posConeLpTwo 1 ∧
      IsConeMetric posConeLpTwo absSubLpTwo ∧
      IsRoughRadius posConeLpTwo 0 ∧
      IsRoughCauchySeq posConeLpTwo absSubLpTwo 0 constSingleLpTwoSeq ∧
      ConvergesTo posConeLpTwo absSubLpTwo constSingleLpTwoSeq 0 ∧
      (∀ n : ℕ, absSubLpTwo (constSingleLpTwoSeq n) 0 - 0 ∈ posConeLpTwo) ∧
      ¬ Filter.Tendsto (fun n ↦ absSubLpTwo (constSingleLpTwoSeq n) 0 - 0)
          Filter.atTop (nhds 0) := by
  refine ⟨not_finiteDimensional_lpTwo, isCone_posConeLpTwo, isNormalConeWith_posConeLpTwo,
    isSymmetricNormalWith_posConeLpTwo, isConeMetric_absSubLpTwo, IsRoughRadius.zero, ?_,
    convergesTo_posConeLpTwo absSubLpTwo constSingleLpTwoSeq 0, fun n ↦ ?_, ?_⟩
  · exact isRoughCauchySeq_zero_iff.mpr
      (isCauchySeq_const isConeMetric_absSubLpTwo (lp.single 2 0 (1 : ℝ)))
  · rw [sub_zero]
    exact isConeMetric_absSubLpTwo.mem_cone (constSingleLpTwoSeq n) 0
  · intro htend
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
    have hlt := hN N le_rfl
    have hnorm : ‖absSubLpTwo (constSingleLpTwoSeq N) 0 - 0‖ = 1 := by
      rw [sub_zero, constSingleLpTwoSeq_apply, norm_absSubLpTwo, sub_zero,
        lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
    rw [dist_zero_right, hnorm] at hlt
    exact lt_irrefl (1 : ℝ) hlt

end Papers.arxiv_2107_11343
