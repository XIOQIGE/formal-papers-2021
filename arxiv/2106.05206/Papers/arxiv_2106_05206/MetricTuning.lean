module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Deyo and Veit Elser, "Avoiding Traps in
   Nonconvex Problems", arXiv:2106.05206 (v2), https://arxiv.org/abs/2106.05206. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Multi-Type Partitioned Euclidean Spaces and Adiabatic Metric Parameter Updates

Formalization of Section 4 of Deyo and Elser ("Avoiding Traps in Nonconvex Problems",
arXiv:2106.05206v2), covering `k`-type partitioned `L²` Euclidean product spaces, normalized
per-type root-mean-square (RMS) constraint discrepancies, the overall RMS average across variable
types, the symmetric and reference-type adiabatic metric parameter update rules, positivity and
sharpness bounds on the tuning rate `α`, directional equilibration, global equipartition fixed-point
characterizations, projective scale invariance, exact one-step / small-`α` ratio correspondence,
and concrete `Fin 2` witnesses.

## Main declarations

- **Partitioned Euclidean space**: `Papers.arxiv_2106_05206.PartitionedSpace`,
  `Papers.arxiv_2106_05206.norm_partitionedSpace_sq`,
  `Papers.arxiv_2106_05206.dist_partitionedSpace_eq_sqrt_sum`.
- **Normalized RMS constraint errors**: `Papers.arxiv_2106_05206.typeRmsError` (`_def`,
  `_apply`, `_eq_div`, `_nonneg`, `_eq_zero_iff`, `_strictAnti_of_ne_zero`, `_smul`),
  `Papers.arxiv_2106_05206.projTypeRmsError` (`_def`, `_apply`, `_eq_div`, `_nonneg`,
  `_eq_zero_iff`), `Papers.arxiv_2106_05206.meanTypeError` (`_def`, `_nonneg`, `_sq`,
  `_eq_zero_iff`, `_pos_iff`, `_const`, `_smul`, `_smul_of_nonneg`, `_typeRmsError_smul`),
  `Papers.arxiv_2106_05206.sum_div_meanTypeError_sq`.
- **Symmetric adiabatic metric update**: `Papers.arxiv_2106_05206.metricUpdate` (`_def`,
  `_apply`, `_zero`, `_pos`, `_pos_of_exists_pos`, `_one_eq_zero`, `_neg_of_one_lt_alpha`,
  `_lt_iff`, `lt_metricUpdate_iff`, `_eq_iff`, `_eq_self_iff_const`, `_smul_right`,
  `_smul_left`),
  `Papers.arxiv_2106_05206.metricUpdateFromDiscrepancy` (`_def`, `_apply`, `_zero`, `_smul`).
- **Reference-type metric update & ratio comparison**:
  `Papers.arxiv_2106_05206.metricUpdateRel` (`_def`, `_apply`, `_apply_self`, `_apply_of_ne`,
  `_zero`, `_pos`, `_neg_of_one_lt_alpha`, `_lt_iff`, `lt_metricUpdateRel_iff`, `_eq_iff`,
  `_eq_self_iff_const`, `_smul_left`),
  `Papers.arxiv_2106_05206.metricUpdate_effective_rate_nonneg`,
  `Papers.arxiv_2106_05206.metricUpdate_effective_rate_lt_one`,
  `Papers.arxiv_2106_05206.metricUpdate_div_eq_metricUpdateRel`,
  `Papers.arxiv_2106_05206.metricUpdate_div_sub_metricUpdateRel_eq`,
  `Papers.arxiv_2106_05206.metricUpdate_div_sub_metricUpdateRel_rescaled`,
  `Papers.arxiv_2106_05206.abs_metricUpdate_div_sub_metricUpdateRel_rescaled_le`,
  `Papers.arxiv_2106_05206.metricUpdate_div_lt_iff`,
  `Papers.arxiv_2106_05206.lt_metricUpdate_div_iff`,
  `Papers.arxiv_2106_05206.metricUpdate_div_eq_iff`.
- **Multi-type witnesses**: `Papers.arxiv_2106_05206.witnessDim`,
  `Papers.arxiv_2106_05206.witnessEta`, `Papers.arxiv_2106_05206.witnessDiscrepancy`,
  `Papers.arxiv_2106_05206.typeRmsError_witnessDiscrepancy_zero`,
  `Papers.arxiv_2106_05206.typeRmsError_witnessDiscrepancy_one`,
  `Papers.arxiv_2106_05206.meanTypeError_witnessDiscrepancy`,
  `Papers.arxiv_2106_05206.metricUpdateFromDiscrepancy_witness_ordered`,
  `Papers.arxiv_2106_05206.exists_fin2_metricUpdate_equilibration_witness`,
  `Papers.arxiv_2106_05206.projTypeRmsError_witnessDiscrepancy`,
  `Papers.arxiv_2106_05206.exists_fin2_metricUpdate_neg_witness`.

## Source correspondence

- `main.tex` (Section 4, lines 209–239):
  - Multi-type partitioned `L²` product space and Eq. (4.1) distance:
    `PartitionedSpace`, `norm_partitionedSpace_sq`, `dist_partitionedSpace_eq_sqrt_sum`.
  - Per-type normalized RMS error and overall RMS average (lines 222–227):
    `typeRmsError`, `projTypeRmsError`, `meanTypeError`, `sum_div_meanTypeError_sq`.
  - Symmetric adiabatic metric update `` (lines 228–230):
    `metricUpdate`, `metricUpdateFromDiscrepancy`, `metricUpdate_pos`,
    `metricUpdate_neg_of_one_lt_alpha`, `metricUpdate_lt_iff`, `lt_metricUpdate_iff`,
    `metricUpdate_eq_self_iff_const`.
  - Reference-type metric update `` and projective invariance (lines 231–238):
    `metricUpdateRel`, `metricUpdateRel_apply_self`, `metricUpdateRel_zero`,
    `metricUpdateRel_eq_self_iff_const`, `typeRmsError_smul`,
    `meanTypeError_typeRmsError_smul`, `metricUpdateFromDiscrepancy_smul`,
    `metricUpdate_div_eq_metricUpdateRel`, `metricUpdate_div_sub_metricUpdateRel_rescaled`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2106_05206

/-! ### Partitioned Multi-Type Euclidean Space -/

section PartitionedSpace

/-- The `L²` product Euclidean space of variable blocks indexed by `ι`, where block `i : ι` has
ambient dimension `l i`. -/
abbrev PartitionedSpace {ι : Type*} (l : ι → ℕ) : Type _ :=
  PiLp 2 (fun i : ι ↦ EuclideanSpace ℝ (Fin (l i)))

/-- Squared Euclidean norm on `PartitionedSpace l` as the sum of squared block norms. -/
theorem norm_partitionedSpace_sq {ι : Type*} [Fintype ι] {l : ι → ℕ}
    (x : PartitionedSpace l) : ‖x‖ ^ 2 = ∑ i : ι, ‖x i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]

/-- Euclidean distance between two vectors in `PartitionedSpace l` as the square root of the sum
of squared block distances. -/
theorem dist_partitionedSpace_eq_sqrt_sum {ι : Type*} [Fintype ι] {l : ι → ℕ}
    (x x' : PartitionedSpace l) : dist x x' = √(∑ i : ι, ‖x i - x' i‖ ^ 2) := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x - x')), norm_partitionedSpace_sq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [PiLp.sub_apply]

end PartitionedSpace

/-! ### Normalized Per-Type RMS Constraint Errors and Type-RMS Average -/

section TypeRmsError

variable {ι : Type*} {l : ι → ℕ}

/-- Normalized root-mean-square discrepancy `(1 / η i) * √(‖d i‖ ^ 2 / l i)` of variable type `i`
for discrepancy vector `d : PartitionedSpace l` and metric weights `η`. -/
def typeRmsError (η : ι → ℝ) (d : PartitionedSpace l) (i : ι) : ℝ :=
  (1 / η i) * √(‖d i‖ ^ 2 / (l i : ℝ))

/-- Definitional unfolding of `typeRmsError`. -/
theorem typeRmsError_def (η : ι → ℝ) (d : PartitionedSpace l) :
    typeRmsError η d = fun i ↦ (1 / η i) * √(‖d i‖ ^ 2 / (l i : ℝ)) := by rfl

/-- Componentwise evaluation of `typeRmsError`. -/
@[grind =]
theorem typeRmsError_apply (η : ι → ℝ) (d : PartitionedSpace l) (i : ι) :
    typeRmsError η d i = (1 / η i) * √(‖d i‖ ^ 2 / (l i : ℝ)) := by rfl

/-- When `0 < η i` and `0 < l i`, `typeRmsError η d i` simplifies to `‖d i‖ / (η i * √(l i))`. -/
@[simp, grind =]
theorem typeRmsError_eq_div {η : ι → ℝ} {d : PartitionedSpace l} {i : ι}
    (hη : 0 < η i) (hl : 0 < l i) :
    typeRmsError η d i = ‖d i‖ / (η i * √(l i : ℝ)) := by
  have hsqrt : 0 < √(l i : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hl)
  rw [typeRmsError_apply, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  field_simp [hη.ne', hsqrt.ne']

/-- Nonnegativity of `typeRmsError η d i` when the metric weight `η i` is positive. -/
theorem typeRmsError_nonneg {η : ι → ℝ} {d : PartitionedSpace l} {i : ι} (hη : 0 < η i) :
    0 ≤ typeRmsError η d i := by
  rw [typeRmsError_apply]
  exact mul_nonneg (one_div_nonneg.mpr hη.le) (Real.sqrt_nonneg _)

/-- For `0 < η i` and `0 < l i`, the normalized RMS error of type `i` vanishes iff block `d i`
vanishes. -/
theorem typeRmsError_eq_zero_iff {η : ι → ℝ} {d : PartitionedSpace l} {i : ι}
    (hη : 0 < η i) (hl : 0 < l i) : typeRmsError η d i = 0 ↔ d i = 0 := by
  have hden : 0 < η i * √(l i : ℝ) :=
    mul_pos hη (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hl))
  rw [typeRmsError_eq_div hη hl, div_eq_zero_iff, norm_eq_zero]
  exact or_iff_left hden.ne'

/-- Whenever `d i ≠ 0` and `0 < l i`, increasing the metric weight `η i` strictly decreases
`typeRmsError η d i` (and conversely, lowering `η i` increases the normalized discrepancy). -/
theorem typeRmsError_strictAnti_of_ne_zero {η₁ η₂ : ι → ℝ} {d : PartitionedSpace l} {i : ι}
    (hη₁ : 0 < η₁ i) (hη₁₂ : η₁ i < η₂ i) (hl : 0 < l i) (hd : d i ≠ 0) :
    typeRmsError η₂ d i < typeRmsError η₁ d i := by
  have hη₂ : 0 < η₂ i := hη₁.trans hη₁₂
  have hsqrt : 0 < √(l i : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hl)
  have hnorm : 0 < ‖d i‖ := norm_pos_iff.mpr hd
  rw [typeRmsError_eq_div hη₂ hl, typeRmsError_eq_div hη₁ hl]
  refine div_lt_div_of_pos_left hnorm (mul_pos hη₁ hsqrt) ?_
  exact mul_lt_mul_of_pos_right hη₁₂ hsqrt

/-- Rescaling all metric weights by a positive scalar `c` scales `typeRmsError` by `c⁻¹`. -/
theorem typeRmsError_smul {c : ℝ} (hc : 0 < c) (η : ι → ℝ) (d : PartitionedSpace l) :
    typeRmsError (c • η) d = c⁻¹ • typeRmsError η d := by
  ext i
  rw [Pi.smul_apply, smul_eq_mul, typeRmsError_apply, typeRmsError_apply, Pi.smul_apply,
    smul_eq_mul]
  field_simp [hc.ne']

/-- Normalized per-type RMS error computed from the Douglas–Rachford discrepancy
`P_A x - P_B (2 • P_A x - x)` of two constraint projection maps `P_A, P_B` on
`PartitionedSpace l`. -/
def projTypeRmsError (P_A P_B : PartitionedSpace l → PartitionedSpace l) (η : ι → ℝ)
    (x : PartitionedSpace l) (i : ι) : ℝ :=
  typeRmsError η (P_A x - P_B ((2 : ℝ) • P_A x - x)) i

/-- Definitional unfolding of `projTypeRmsError`. -/
theorem projTypeRmsError_def (P_A P_B : PartitionedSpace l → PartitionedSpace l) (η : ι → ℝ)
    (x : PartitionedSpace l) :
    projTypeRmsError P_A P_B η x =
      fun i ↦ typeRmsError η (P_A x - P_B ((2 : ℝ) • P_A x - x)) i := by rfl

/-- Evaluation of `projTypeRmsError` in terms of `typeRmsError`. -/
@[simp, grind =]
theorem projTypeRmsError_apply (P_A P_B : PartitionedSpace l → PartitionedSpace l) (η : ι → ℝ)
    (x : PartitionedSpace l) (i : ι) :
    projTypeRmsError P_A P_B η x i =
      typeRmsError η (P_A x - P_B ((2 : ℝ) • P_A x - x)) i := by rfl

/-- Closed-form division expression for `projTypeRmsError` when `0 < η i` and `0 < l i`. -/
theorem projTypeRmsError_eq_div (P_A P_B : PartitionedSpace l → PartitionedSpace l)
    {η : ι → ℝ} {x : PartitionedSpace l} {i : ι} (hη : 0 < η i) (hl : 0 < l i) :
    projTypeRmsError P_A P_B η x i =
      ‖(P_A x - P_B ((2 : ℝ) • P_A x - x)) i‖ / (η i * √(l i : ℝ)) := by
  rw [projTypeRmsError_apply, typeRmsError_eq_div hη hl]

/-- Nonnegativity of `projTypeRmsError` for positive metric weight `η i`. -/
theorem projTypeRmsError_nonneg (P_A P_B : PartitionedSpace l → PartitionedSpace l)
    {η : ι → ℝ} (x : PartitionedSpace l) {i : ι} (hη : 0 < η i) :
    0 ≤ projTypeRmsError P_A P_B η x i :=
  typeRmsError_nonneg hη

/-- For `0 < η i` and `0 < l i`, `projTypeRmsError` vanishes at type `i` iff the `i`-th
projection discrepancy block vanishes. -/
theorem projTypeRmsError_eq_zero_iff (P_A P_B : PartitionedSpace l → PartitionedSpace l)
    {η : ι → ℝ} {x : PartitionedSpace l} {i : ι} (hη : 0 < η i) (hl : 0 < l i) :
    projTypeRmsError P_A P_B η x i = 0 ↔
      (P_A x - P_B ((2 : ℝ) • P_A x - x)) i = 0 :=
  typeRmsError_eq_zero_iff hη hl

end TypeRmsError

section MeanTypeError

variable {ι : Type*} [Fintype ι]

/-- Overall root-mean-square average `√((1 / k) * ∑ i, (ε i) ^ 2)` across the `k` variable
types indexed by `ι`. -/
def meanTypeError (ε : ι → ℝ) : ℝ :=
  √((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (ε i) ^ 2)

/-- Definitional unfolding of `meanTypeError`. -/
theorem meanTypeError_def (ε : ι → ℝ) :
    meanTypeError ε = √((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (ε i) ^ 2) := by rfl

/-- Nonnegativity of `meanTypeError ε`. -/
theorem meanTypeError_nonneg (ε : ι → ℝ) : 0 ≤ meanTypeError ε :=
  Real.sqrt_nonneg _

/-- The square of `meanTypeError ε` equals `(1 / |ι|) * ∑ i, (ε i) ^ 2`. -/
theorem meanTypeError_sq (ε : ι → ℝ) :
    (meanTypeError ε) ^ 2 = (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (ε i) ^ 2 := by
  have hnonneg : 0 ≤ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (ε i) ^ 2 := by
    refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) ?_
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (ε i)
  rw [meanTypeError_def, Real.sq_sqrt hnonneg]

/-- On a nonempty index type, `meanTypeError ε = 0` iff every per-type error `ε i` vanishes. -/
theorem meanTypeError_eq_zero_iff [Nonempty ι] (ε : ι → ℝ) :
    meanTypeError ε = 0 ↔ ∀ i : ι, ε i = 0 := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hnonneg : 0 ≤ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (ε i) ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr hcard.le) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  rw [meanTypeError_def, Real.sqrt_eq_zero hnonneg, mul_eq_zero,
    or_iff_right (one_div_ne_zero hcard.ne'),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (ε i))]
  simp

/-- On a nonempty index type, `0 < meanTypeError ε` iff at least one per-type error is
nonzero. -/
theorem meanTypeError_pos_iff [Nonempty ι] (ε : ι → ℝ) :
    0 < meanTypeError ε ↔ ∃ i : ι, ε i ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (meanTypeError_nonneg ε)]
  simp only [ne_eq, eq_comm (a := (0 : ℝ)), meanTypeError_eq_zero_iff, not_forall]

/-- For a constant nonnegative error `c` on a nonempty index type, `meanTypeError` equals `c`. -/
@[simp]
theorem meanTypeError_const [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) :
    meanTypeError (fun _ : ι ↦ c) = c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [meanTypeError_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, one_div_mul_cancel hcard, one_mul, Real.sqrt_sq hc]

/-- Scaling all per-type errors by `c : ℝ` scales `meanTypeError` by `|c|`. -/
theorem meanTypeError_smul (c : ℝ) (ε : ι → ℝ) :
    meanTypeError (c • ε) = |c| * meanTypeError ε := by
  rw [meanTypeError_def, meanTypeError_def]
  have hsum : ∑ i : ι, ((c • ε) i) ^ 2 = c ^ 2 * ∑ i : ι, (ε i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [hsum, mul_left_comm, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Scaling all per-type errors by a nonnegative `c` scales `meanTypeError` by `c`. -/
theorem meanTypeError_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (ε : ι → ℝ) :
    meanTypeError (c • ε) = c * meanTypeError ε := by
  rw [meanTypeError_smul, abs_of_nonneg hc]

/-- Projective scaling of `meanTypeError ∘ typeRmsError` under positive rescaling `c • η` of
the metric parameters. -/
theorem meanTypeError_typeRmsError_smul {l : ι → ℕ} {c : ℝ} (hc : 0 < c) (η : ι → ℝ)
    (d : PartitionedSpace l) :
    meanTypeError (typeRmsError (c • η) d) = c⁻¹ * meanTypeError (typeRmsError η d) := by
  rw [typeRmsError_smul hc, meanTypeError_smul_of_nonneg (inv_nonneg.mpr hc.le)]

/-- Whenever `meanTypeError ε ≠ 0` on a nonempty index type, the normalized squared errors
`(ε i / meanTypeError ε) ^ 2` sum to the number of variable types `Fintype.card ι`. -/
theorem sum_div_meanTypeError_sq [Nonempty ι] {ε : ι → ℝ} (hε : meanTypeError ε ≠ 0) :
    ∑ i : ι, (ε i / meanTypeError ε) ^ 2 = Fintype.card ι := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsq : (meanTypeError ε) ^ 2 = (∑ i : ι, (ε i) ^ 2) / (Fintype.card ι : ℝ) := by
    rw [meanTypeError_sq, one_div_mul_eq_div]
  have hsum : ∑ i : ι, (ε i) ^ 2 = (Fintype.card ι : ℝ) * (meanTypeError ε) ^ 2 := by
    rw [hsq, mul_div_cancel₀ _ hcard]
  calc
    ∑ i : ι, (ε i / meanTypeError ε) ^ 2
      = (∑ i : ι, (ε i) ^ 2) / (meanTypeError ε) ^ 2 := by
        simp only [div_pow, ← Finset.sum_div]
    _ = ((Fintype.card ι : ℝ) * (meanTypeError ε) ^ 2) / (meanTypeError ε) ^ 2 := by
        rw [hsum]
    _ = Fintype.card ι := mul_div_cancel_right₀ _ (pow_ne_zero 2 hε)

end MeanTypeError

/-! ### Symmetric Adiabatic Metric Parameter Update -/

section MetricUpdate

variable {ι : Type*} [Fintype ι]

/-- Symmetric adiabatic metric parameter update `η i * (1 + α * (ε i / meanTypeError ε - 1))`
for tuning rate `α` and per-type errors `ε`. -/
def metricUpdate (α : ℝ) (ε η : ι → ℝ) (i : ι) : ℝ :=
  η i * (1 + α * (ε i / meanTypeError ε - 1))

/-- Definitional unfolding of `metricUpdate`. -/
theorem metricUpdate_def (α : ℝ) (ε η : ι → ℝ) :
    metricUpdate α ε η = fun i ↦ η i * (1 + α * (ε i / meanTypeError ε - 1)) := by rfl

/-- Componentwise evaluation of `metricUpdate`. -/
@[grind =]
theorem metricUpdate_apply (α : ℝ) (ε η : ι → ℝ) (i : ι) :
    metricUpdate α ε η i = η i * (1 + α * (ε i / meanTypeError ε - 1)) := by rfl

/-- Zero-tuning identity: at `α = 0`, `metricUpdate` leaves all metric weights unchanged. -/
@[simp, grind =]
theorem metricUpdate_zero (ε η : ι → ℝ) : metricUpdate 0 ε η = η := by
  ext i
  rw [metricUpdate_apply, zero_mul, add_zero, mul_one]

/-- Strict positivity preservation: for `0 ≤ α < 1`, nonnegative `ε i`, and `0 < meanTypeError ε`,
`metricUpdate` keeps positive metric weights strictly positive. -/
theorem metricUpdate_pos {α : ℝ} {ε η : ι → ℝ} {i : ι}
    (hη : 0 < η i) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hεi : 0 ≤ ε i)
    (hε : 0 < meanTypeError ε) : 0 < metricUpdate α ε η i := by
  rw [metricUpdate_apply]
  refine mul_pos hη ?_
  have hratio : 0 ≤ ε i / meanTypeError ε := div_nonneg hεi hε.le
  have hstep : -α ≤ α * (ε i / meanTypeError ε - 1) := by
    calc
      -α = α * (-1) := by ring
      _ ≤ α * (ε i / meanTypeError ε - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hα₀
  linarith

/-- Global positivity preservation for `metricUpdate` when all weights are positive, all errors
are nonnegative, at least one error is strictly positive, and `0 ≤ α < 1`. -/
theorem metricUpdate_pos_of_exists_pos {α : ℝ} {ε η : ι → ℝ}
    (hη : ∀ i : ι, 0 < η i) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hε₀ : ∀ i : ι, 0 ≤ ε i) (hεpos : ∃ i : ι, 0 < ε i) (i : ι) :
    0 < metricUpdate α ε η i := by
  obtain ⟨j, hj⟩ := hεpos
  have : Nonempty ι := ⟨j⟩
  have hmean : 0 < meanTypeError ε := (meanTypeError_pos_iff ε).mpr ⟨j, hj.ne'⟩
  exact metricUpdate_pos (hη i) hα₀ hα₁ (hε₀ i) hmean

/-- Boundary collapse at `α = 1`: when `0 < meanTypeError ε`, a zero-error type (`ε i = 0`)
has its weight mapped to `0`. -/
theorem metricUpdate_one_eq_zero {ε η : ι → ℝ} {i : ι}
    (hεi : ε i = 0) (hε : 0 < meanTypeError ε) :
    metricUpdate 1 ε η i = 0 := by
  have hratio : ε i / meanTypeError ε = 0 := (div_eq_iff hε.ne').mpr (by rw [hεi, zero_mul])
  rw [metricUpdate_apply, hratio, zero_sub, one_mul, add_neg_cancel, mul_zero]

/-- Sharpness of `α < 1`: for any `α > 1`, if `ε i = 0 < meanTypeError ε` and `η i > 0`, then
`metricUpdate` produces a negative weight. -/
theorem metricUpdate_neg_of_one_lt_alpha {α : ℝ} {ε η : ι → ℝ} {i : ι}
    (hα : 1 < α) (hεi : ε i = 0) (hε : 0 < meanTypeError ε) (hη : 0 < η i) :
    metricUpdate α ε η i < 0 := by
  have hratio : ε i / meanTypeError ε = 0 := (div_eq_iff hε.ne').mpr (by rw [hεi, zero_mul])
  rw [metricUpdate_apply, hratio]
  have hfac : 1 + α * (0 - 1) < 0 := by linarith
  exact mul_neg_of_pos_of_neg hη hfac

private lemma mul_sub_lt_zero_iff_of_pos {c a b : ℝ} (hc : 0 < c) :
    c * (a - b) < 0 ↔ a < b := by
  constructor
  · intro h
    nlinarith
  · intro h
    exact mul_neg_of_pos_of_neg hc (sub_lt_zero.mpr h)

private lemma mul_sub_pos_iff_of_pos {c a b : ℝ} (hc : 0 < c) :
    0 < c * (a - b) ↔ b < a := by
  constructor
  · intro h
    nlinarith
  · intro h
    exact mul_pos hc (sub_pos.mpr h)

private lemma metricUpdate_sub_self (α : ℝ) (ε η : ι → ℝ) (i : ι)
    (hε : meanTypeError ε ≠ 0) :
    metricUpdate α ε η i - η i =
      (η i * α / meanTypeError ε) * (ε i - meanTypeError ε) := by
  rw [metricUpdate_apply]
  field_simp [hε]
  ring

/-- Directional equilibration (downward): for `0 < η i`, `0 < α`, and `0 < meanTypeError ε`, a
variable type with below-average RMS error receives a strictly smaller metric weight. -/
theorem metricUpdate_lt_iff {α : ℝ} {ε η : ι → ℝ} {i : ι}
    (hη : 0 < η i) (hα : 0 < α) (hε : 0 < meanTypeError ε) :
    metricUpdate α ε η i < η i ↔ ε i < meanTypeError ε := by
  have hcoeff : 0 < η i * α / meanTypeError ε := div_pos (mul_pos hη hα) hε
  rw [← sub_lt_zero, metricUpdate_sub_self α ε η i hε.ne', mul_sub_lt_zero_iff_of_pos hcoeff]

/-- Directional equilibration (upward): for `0 < η i`, `0 < α`, and `0 < meanTypeError ε`, a
variable type with above-average RMS error receives a strictly larger metric weight. -/
theorem lt_metricUpdate_iff {α : ℝ} {ε η : ι → ℝ} {i : ι}
    (hη : 0 < η i) (hα : 0 < α) (hε : 0 < meanTypeError ε) :
    η i < metricUpdate α ε η i ↔ meanTypeError ε < ε i := by
  have hcoeff : 0 < η i * α / meanTypeError ε := div_pos (mul_pos hη hα) hε
  rw [← sub_pos, metricUpdate_sub_self α ε η i hε.ne', mul_sub_pos_iff_of_pos hcoeff]

/-- Single-type fixed-point characterization for `metricUpdate`: when `0 < η i`, `0 < α`, and
`0 < meanTypeError ε`, type `i`'s metric weight is stationary iff `ε i = meanTypeError ε`. -/
theorem metricUpdate_eq_iff {α : ℝ} {ε η : ι → ℝ} {i : ι}
    (hη : 0 < η i) (hα : 0 < α) (hε : 0 < meanTypeError ε) :
    metricUpdate α ε η i = η i ↔ ε i = meanTypeError ε := by
  have hcoeff : η i * α / meanTypeError ε ≠ 0 := (div_pos (mul_pos hη hα) hε).ne'
  rw [← sub_eq_zero, metricUpdate_sub_self α ε η i hε.ne', mul_eq_zero, or_iff_right hcoeff,
    sub_eq_zero]

/-- Global equipartition fixed-point theorem: for positive weights `η`, nonnegative errors `ε`
with at least one strictly positive entry, and positive tuning rate `α`, the update leaves every
metric weight fixed iff all per-type RMS errors are equal. -/
theorem metricUpdate_eq_self_iff_const {α : ℝ} {ε η : ι → ℝ}
    (hη : ∀ i : ι, 0 < η i) (hε₀ : ∀ i : ι, 0 ≤ ε i) (hα : 0 < α)
    (hεpos : ∃ i : ι, 0 < ε i) :
    (∀ i : ι, metricUpdate α ε η i = η i) ↔ (∀ i j : ι, ε i = ε j) := by
  obtain ⟨k, hk⟩ := hεpos
  have : Nonempty ι := ⟨k⟩
  have hmean : 0 < meanTypeError ε := (meanTypeError_pos_iff ε).mpr ⟨k, hk.ne'⟩
  constructor
  · intro hfix i j
    have hi := (metricUpdate_eq_iff (hη i) hα hmean).mp (hfix i)
    have hj := (metricUpdate_eq_iff (hη j) hα hmean).mp (hfix j)
    exact hi.trans hj.symm
  · intro hconst i
    have hεeq : ε = fun _ : ι ↦ ε k := funext fun j ↦ hconst j k
    have hm : meanTypeError ε = ε i := by
      calc
        meanTypeError ε = meanTypeError (fun _ : ι ↦ ε k) := by rw [hεeq]
        _ = ε k := meanTypeError_const (hε₀ k)
        _ = ε i := (hconst i k).symm
    exact (metricUpdate_eq_iff (hη i) hα hmean).mpr hm.symm

/-- `metricUpdate` is linear in the metric parameter vector `η`. -/
theorem metricUpdate_smul_right (c α : ℝ) (ε η : ι → ℝ) :
    metricUpdate α ε (c • η) = c • metricUpdate α ε η := by
  ext i
  rw [metricUpdate_apply, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul,
    metricUpdate_apply, mul_assoc]

/-- `metricUpdate` is invariant under positive uniform rescaling of the per-type errors `ε`. -/
theorem metricUpdate_smul_left {c : ℝ} (hc : 0 < c) (α : ℝ) (ε η : ι → ℝ)
    (hε : 0 < meanTypeError ε) :
    metricUpdate α (c • ε) η = metricUpdate α ε η := by
  ext i
  rw [metricUpdate_apply, metricUpdate_apply, meanTypeError_smul_of_nonneg hc.le,
    Pi.smul_apply, smul_eq_mul]
  field_simp [hc.ne', hε.ne']

/-- Metric parameter update computed directly from a partitioned discrepancy vector
`d : PartitionedSpace l` via `typeRmsError`. -/
def metricUpdateFromDiscrepancy {l : ι → ℕ} (α : ℝ) (η : ι → ℝ) (d : PartitionedSpace l)
    (i : ι) : ℝ :=
  metricUpdate α (typeRmsError η d) η i

/-- Definitional unfolding of `metricUpdateFromDiscrepancy`. -/
theorem metricUpdateFromDiscrepancy_def {l : ι → ℕ} (α : ℝ) (η : ι → ℝ)
    (d : PartitionedSpace l) :
    metricUpdateFromDiscrepancy α η d = metricUpdate α (typeRmsError η d) η := by rfl

/-- Componentwise evaluation of `metricUpdateFromDiscrepancy`. -/
@[simp, grind =]
theorem metricUpdateFromDiscrepancy_apply {l : ι → ℕ} (α : ℝ) (η : ι → ℝ)
    (d : PartitionedSpace l) (i : ι) :
    metricUpdateFromDiscrepancy α η d i = metricUpdate α (typeRmsError η d) η i := by rfl

/-- Zero-tuning identity for `metricUpdateFromDiscrepancy`. -/
@[simp, grind =]
theorem metricUpdateFromDiscrepancy_zero {l : ι → ℕ} (η : ι → ℝ) (d : PartitionedSpace l) :
    metricUpdateFromDiscrepancy 0 η d = η := by
  rw [metricUpdateFromDiscrepancy_def, metricUpdate_zero]

/-- Projective scale equivariance of `metricUpdateFromDiscrepancy`: rescaling all metric weights
by a positive constant `c` rescales the updated weights by the same `c`. -/
theorem metricUpdateFromDiscrepancy_smul {l : ι → ℕ} {c : ℝ} (hc : 0 < c) (α : ℝ)
    (η : ι → ℝ) (d : PartitionedSpace l) (hε : 0 < meanTypeError (typeRmsError η d)) :
    metricUpdateFromDiscrepancy α (c • η) d = c • metricUpdateFromDiscrepancy α η d := by
  ext i
  rw [metricUpdateFromDiscrepancy_apply, Pi.smul_apply, smul_eq_mul,
    metricUpdateFromDiscrepancy_apply, metricUpdate_apply, metricUpdate_apply,
    meanTypeError_typeRmsError_smul hc, typeRmsError_smul hc,
    Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul]
  field_simp [hc.ne', hε.ne']

end MetricUpdate

/-! ### Reference-Type Metric Update and Exact Ratio Comparison -/

section MetricUpdateRel

variable {ι : Type*} [DecidableEq ι]

/-- Reference-type adiabatic metric parameter update fixing `η i₀ = 1` and updating every other
type `i ≠ i₀` by `η i * (1 + α * (ε i / ε i₀ - 1))`. -/
def metricUpdateRel (i₀ : ι) (α : ℝ) (ε η : ι → ℝ) (i : ι) : ℝ :=
  if i = i₀ then 1 else η i * (1 + α * (ε i / ε i₀ - 1))

/-- Definitional unfolding of `metricUpdateRel`. -/
theorem metricUpdateRel_def (i₀ : ι) (α : ℝ) (ε η : ι → ℝ) :
    metricUpdateRel i₀ α ε η =
      fun i ↦ if i = i₀ then 1 else η i * (1 + α * (ε i / ε i₀ - 1)) := by rfl

/-- Componentwise evaluation of `metricUpdateRel`. -/
@[grind =]
theorem metricUpdateRel_apply (i₀ : ι) (α : ℝ) (ε η : ι → ℝ) (i : ι) :
    metricUpdateRel i₀ α ε η i =
      if i = i₀ then 1 else η i * (1 + α * (ε i / ε i₀ - 1)) := by rfl

/-- At the reference type `i₀`, `metricUpdateRel` always returns `1`. -/
@[simp, grind =]
theorem metricUpdateRel_apply_self (i₀ : ι) (α : ℝ) (ε η : ι → ℝ) :
    metricUpdateRel i₀ α ε η i₀ = 1 := by
  rw [metricUpdateRel_apply, ite_eq_left_iff]
  intro h
  exact absurd rfl h

/-- For any non-reference type `i ≠ i₀`, `metricUpdateRel` simplifies to
`η i * (1 + α * (ε i / ε i₀ - 1))`. -/
@[simp, grind =]
theorem metricUpdateRel_apply_of_ne {i₀ : ι} (α : ℝ) (ε η : ι → ℝ) {i : ι} (hi : i ≠ i₀) :
    metricUpdateRel i₀ α ε η i = η i * (1 + α * (ε i / ε i₀ - 1)) := by
  rw [metricUpdateRel_apply, ite_eq_right_iff]
  intro h
  exact absurd h hi

/-- Zero-tuning identity for `metricUpdateRel`: when `η i₀ = 1` and `α = 0`, `metricUpdateRel`
leaves `η` unchanged. -/
@[simp, grind =]
theorem metricUpdateRel_zero {i₀ : ι} (ε : ι → ℝ) {η : ι → ℝ} (hη₀ : η i₀ = 1) :
    metricUpdateRel i₀ 0 ε η = η := by
  ext i
  by_cases hi : i = i₀
  · subst hi; simp [hη₀]
  · simp [hi]

/-- Strict positivity preservation for `metricUpdateRel` when `0 ≤ α < 1`, `0 < η i`, `0 ≤ ε i`,
and `0 < ε i₀`. -/
theorem metricUpdateRel_pos {i₀ : ι} {α : ℝ} {ε η : ι → ℝ} {i : ι}
    (hη : 0 < η i) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hεi : 0 ≤ ε i) (hε₀ : 0 < ε i₀) :
    0 < metricUpdateRel i₀ α ε η i := by
  by_cases hi : i = i₀
  · subst hi; simp
  · rw [metricUpdateRel_apply_of_ne α ε η hi]
    refine mul_pos hη ?_
    have hratio : 0 ≤ ε i / ε i₀ := div_nonneg hεi hε₀.le
    have hstep : -α ≤ α * (ε i / ε i₀ - 1) := by
      calc
        -α = α * (-1) := by ring
        _ ≤ α * (ε i / ε i₀ - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hα₀
    linarith

/-- Sharpness of `α < 1` for `metricUpdateRel`: when `1 < α`, `ε i = 0 < ε i₀`, `i ≠ i₀`, and
`0 < η i`, the updated weight is strictly negative. -/
theorem metricUpdateRel_neg_of_one_lt_alpha {i₀ : ι} {α : ℝ} {ε η : ι → ℝ} {i : ι}
    (hi : i ≠ i₀) (hα : 1 < α) (hεi : ε i = 0) (hε₀ : 0 < ε i₀) (hη : 0 < η i) :
    metricUpdateRel i₀ α ε η i < 0 := by
  have hratio : ε i / ε i₀ = 0 := (div_eq_iff hε₀.ne').mpr (by rw [hεi, zero_mul])
  rw [metricUpdateRel_apply_of_ne α ε η hi, hratio]
  have hfac : 1 + α * (0 - 1) < 0 := by linarith
  exact mul_neg_of_pos_of_neg hη hfac

private lemma metricUpdateRel_sub_self {i₀ : ι} (α : ℝ) (ε η : ι → ℝ) {i : ι}
    (hi : i ≠ i₀) (hε₀ : ε i₀ ≠ 0) :
    metricUpdateRel i₀ α ε η i - η i = (η i * α / ε i₀) * (ε i - ε i₀) := by
  rw [metricUpdateRel_apply_of_ne α ε η hi]
  field_simp [hε₀]
  ring

/-- Directional equilibration (downward) for `metricUpdateRel` at a non-reference type `i ≠ i₀`. -/
theorem metricUpdateRel_lt_iff {i₀ : ι} {α : ℝ} {ε η : ι → ℝ} {i : ι}
    (hi : i ≠ i₀) (hη : 0 < η i) (hα : 0 < α) (hε₀ : 0 < ε i₀) :
    metricUpdateRel i₀ α ε η i < η i ↔ ε i < ε i₀ := by
  have hcoeff : 0 < η i * α / ε i₀ := div_pos (mul_pos hη hα) hε₀
  rw [← sub_lt_zero, metricUpdateRel_sub_self α ε η hi hε₀.ne', mul_sub_lt_zero_iff_of_pos hcoeff]

/-- Directional equilibration (upward) for `metricUpdateRel` at a non-reference type `i ≠ i₀`. -/
theorem lt_metricUpdateRel_iff {i₀ : ι} {α : ℝ} {ε η : ι → ℝ} {i : ι}
    (hi : i ≠ i₀) (hη : 0 < η i) (hα : 0 < α) (hε₀ : 0 < ε i₀) :
    η i < metricUpdateRel i₀ α ε η i ↔ ε i₀ < ε i := by
  have hcoeff : 0 < η i * α / ε i₀ := div_pos (mul_pos hη hα) hε₀
  rw [← sub_pos, metricUpdateRel_sub_self α ε η hi hε₀.ne', mul_sub_pos_iff_of_pos hcoeff]

/-- Single-type fixed-point characterization for `metricUpdateRel` at a non-reference type. -/
theorem metricUpdateRel_eq_iff {i₀ : ι} {α : ℝ} {ε η : ι → ℝ} {i : ι}
    (hi : i ≠ i₀) (hη : 0 < η i) (hα : 0 < α) (hε₀ : 0 < ε i₀) :
    metricUpdateRel i₀ α ε η i = η i ↔ ε i = ε i₀ := by
  have hcoeff : η i * α / ε i₀ ≠ 0 := (div_pos (mul_pos hη hα) hε₀).ne'
  rw [← sub_eq_zero, metricUpdateRel_sub_self α ε η hi hε₀.ne', mul_eq_zero,
    or_iff_right hcoeff, sub_eq_zero]

/-- Global equipartition fixed-point theorem for `metricUpdateRel`: when `η i₀ = 1`, all weights
are positive, `0 < ε i₀`, and `0 < α`, `metricUpdateRel` fixes every weight iff all per-type
errors are equal. -/
theorem metricUpdateRel_eq_self_iff_const {i₀ : ι} {α : ℝ} {ε η : ι → ℝ}
    (hη₀ : η i₀ = 1) (hη : ∀ i : ι, 0 < η i) (hε₀ : 0 < ε i₀) (hα : 0 < α) :
    (∀ i : ι, metricUpdateRel i₀ α ε η i = η i) ↔ (∀ i j : ι, ε i = ε j) := by
  constructor
  · intro hfix i j
    have hpt : ∀ k : ι, ε k = ε i₀ := fun k ↦ by
      by_cases hk : k = i₀
      · subst hk; rfl
      · exact (metricUpdateRel_eq_iff hk (hη k) hα hε₀).mp (hfix k)
    exact (hpt i).trans (hpt j).symm
  · intro hconst i
    by_cases hi : i = i₀
    · subst hi; simp [hη₀]
    · exact (metricUpdateRel_eq_iff hi (hη i) hα hε₀).mpr (hconst i i₀)

/-- `metricUpdateRel` is invariant under positive uniform rescaling of the per-type errors `ε`. -/
theorem metricUpdateRel_smul_left {i₀ : ι} {c : ℝ} (hc : 0 < c) (α : ℝ) (ε η : ι → ℝ)
    (hε₀ : 0 < ε i₀) :
    metricUpdateRel i₀ α (c • ε) η = metricUpdateRel i₀ α ε η := by
  ext i
  by_cases hi : i = i₀
  · subst hi; simp
  · rw [metricUpdateRel_apply_of_ne _ _ _ hi, metricUpdateRel_apply_of_ne _ _ _ hi,
      Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul]
    field_simp [hc.ne', hε₀.ne']

end MetricUpdateRel

section RatioComparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonnegativity of the effective reference-update rate corresponding to `metricUpdate` when
`0 ≤ α < 1`, `0 ≤ ε₀`, and `0 < εbar`. -/
theorem metricUpdate_effective_rate_nonneg {α ε₀ εbar : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hε₀ : 0 ≤ ε₀) (hε : 0 < εbar) :
    0 ≤ α * ε₀ / (εbar + α * (ε₀ - εbar)) := by
  have hden : 0 < εbar + α * (ε₀ - εbar) := by
    have hsplit : εbar + α * (ε₀ - εbar) = (1 - α) * εbar + α * ε₀ := by ring
    rw [hsplit]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hα₁) hε) (mul_nonneg hα₀ hε₀)
  exact div_nonneg (mul_nonneg hα₀ hε₀) hden.le

/-- Strict upper bound `< 1` on the effective reference-update rate corresponding to
`metricUpdate` when `0 ≤ α < 1`, `0 ≤ ε₀`, and `0 < εbar`. -/
theorem metricUpdate_effective_rate_lt_one {α ε₀ εbar : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hε₀ : 0 ≤ ε₀) (hε : 0 < εbar) :
    α * ε₀ / (εbar + α * (ε₀ - εbar)) < 1 := by
  have hden : 0 < εbar + α * (ε₀ - εbar) := by
    have hsplit : εbar + α * (ε₀ - εbar) = (1 - α) * εbar + α * ε₀ := by ring
    rw [hsplit]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hα₁) hε) (mul_nonneg hα₀ hε₀)
  rw [div_lt_one hden]
  linarith [mul_pos (sub_pos.mpr hα₁) hε]

/-- Exact one-step ratio agreement between the symmetric update `metricUpdate` and the
reference-type update `metricUpdateRel`: when `η i₀ = 1` and `meanTypeError ε + α * (ε i₀ -
meanTypeError ε) ≠ 0`, normalizing `metricUpdate α ε η` by its value at `i₀` agrees identically
with `metricUpdateRel i₀ αEff ε η` at effective rate
`αEff = α * ε i₀ / (meanTypeError ε + α * (ε i₀ - meanTypeError ε))`. -/
theorem metricUpdate_div_eq_metricUpdateRel {i₀ : ι} {α : ℝ} {ε η : ι → ℝ}
    (hη₀ : η i₀ = 1) (hε₀ : ε i₀ ≠ 0) (hε : meanTypeError ε ≠ 0)
    (hden : meanTypeError ε + α * (ε i₀ - meanTypeError ε) ≠ 0) (i : ι) :
    metricUpdate α ε η i / metricUpdate α ε η i₀ =
      metricUpdateRel i₀
        (α * ε i₀ / (meanTypeError ε + α * (ε i₀ - meanTypeError ε))) ε η i := by
  have hupd₀ : metricUpdate α ε η i₀ =
      (meanTypeError ε + α * (ε i₀ - meanTypeError ε)) / meanTypeError ε := by
    rw [metricUpdate_apply, hη₀, one_mul]
    field_simp [hε]
  have hupd₀_ne : metricUpdate α ε η i₀ ≠ 0 := by
    rw [hupd₀]
    exact div_ne_zero hden hε
  by_cases hi : i = i₀
  · subst hi
    rw [div_self hupd₀_ne, metricUpdateRel_apply_self]
  · rw [metricUpdateRel_apply_of_ne _ ε η hi, metricUpdate_apply, hupd₀]
    field_simp [hε, hε₀, hden]
    ring

/-- Exact algebraic difference at a shared tuning rate `α` between the normalized ratio of
`metricUpdate` and `metricUpdateRel` for `i ≠ i₀`. -/
theorem metricUpdate_div_sub_metricUpdateRel_eq {i₀ : ι} {α : ℝ} {ε η : ι → ℝ} {i : ι}
    (hi : i ≠ i₀) (hη₀ : η i₀ = 1) (hε₀ : ε i₀ ≠ 0) (hε : meanTypeError ε ≠ 0)
    (hden : meanTypeError ε + α * (ε i₀ - meanTypeError ε) ≠ 0) :
    metricUpdate α ε η i / metricUpdate α ε η i₀ - metricUpdateRel i₀ α ε η i =
      η i * (α * (1 - α) * (ε i - ε i₀) * (ε i₀ - meanTypeError ε)) /
        (ε i₀ * (meanTypeError ε + α * (ε i₀ - meanTypeError ε))) := by
  rw [metricUpdate_apply, metricUpdate_apply, hη₀, one_mul, metricUpdateRel_apply_of_ne _ _ _ hi]
  field_simp [hε, hε₀, hden]
  ring

/-- Small-`α` expansion agreement: comparing the normalized ratio of `metricUpdate α` with
`metricUpdateRel i₀` run at the rescaled first-order rate `α * (ε i₀ / meanTypeError ε)`
cancels the linear `O(α)` term, leaving an exact `O(α²)` remainder. -/
theorem metricUpdate_div_sub_metricUpdateRel_rescaled {i₀ : ι} {α : ℝ} {ε η : ι → ℝ} {i : ι}
    (hi : i ≠ i₀) (hη₀ : η i₀ = 1) (hε₀ : ε i₀ ≠ 0) (hε : meanTypeError ε ≠ 0)
    (hden : meanTypeError ε + α * (ε i₀ - meanTypeError ε) ≠ 0) :
    metricUpdate α ε η i / metricUpdate α ε η i₀ -
        metricUpdateRel i₀ (α * (ε i₀ / meanTypeError ε)) ε η i =
      -(η i * α ^ 2 * (ε i - ε i₀) * (ε i₀ - meanTypeError ε)) /
        (meanTypeError ε * (meanTypeError ε + α * (ε i₀ - meanTypeError ε))) := by
  rw [metricUpdate_apply, metricUpdate_apply, hη₀, one_mul, metricUpdateRel_apply_of_ne _ _ _ hi]
  field_simp [hε, hε₀, hden]
  ring

/-- Quantitative `O(α²)` error bound between the normalized symmetric update and the first-order
rescaled reference update when `0 ≤ α ≤ 1 / 2` and `0 < ε i₀`. -/
theorem abs_metricUpdate_div_sub_metricUpdateRel_rescaled_le {i₀ : ι} {α : ℝ} {ε η : ι → ℝ}
    {i : ι} (hi : i ≠ i₀) (hη₀ : η i₀ = 1) (hε₀ : 0 < ε i₀) (hε : 0 < meanTypeError ε)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1 / 2) :
    |metricUpdate α ε η i / metricUpdate α ε η i₀ -
        metricUpdateRel i₀ (α * (ε i₀ / meanTypeError ε)) ε η i| ≤
      2 * |η i| * |ε i - ε i₀| * |ε i₀ - meanTypeError ε| / (meanTypeError ε) ^ 2 * α ^ 2 := by
  have hden_ge : meanTypeError ε / 2 ≤ meanTypeError ε + α * (ε i₀ - meanTypeError ε) := by
    have hsplit : meanTypeError ε + α * (ε i₀ - meanTypeError ε) =
        (1 - α) * meanTypeError ε + α * ε i₀ := by ring
    rw [hsplit]
    have h1 : meanTypeError ε / 2 ≤ (1 - α) * meanTypeError ε := by nlinarith
    have h2 : 0 ≤ α * ε i₀ := mul_nonneg hα₀ hε₀.le
    linarith
  have hden_pos : 0 < meanTypeError ε + α * (ε i₀ - meanTypeError ε) :=
    lt_of_lt_of_le (half_pos hε) hden_ge
  rw [metricUpdate_div_sub_metricUpdateRel_rescaled hi hη₀ hε₀.ne' hε.ne' hden_pos.ne',
    abs_div, abs_of_pos (mul_pos hε hden_pos), abs_neg, abs_mul, abs_mul, abs_mul, abs_sq]
  have hprod_ge : (meanTypeError ε) ^ 2 / 2 ≤
      meanTypeError ε * (meanTypeError ε + α * (ε i₀ - meanTypeError ε)) := by
    calc
      (meanTypeError ε) ^ 2 / 2 = meanTypeError ε * (meanTypeError ε / 2) := by ring
      _ ≤ meanTypeError ε * (meanTypeError ε + α * (ε i₀ - meanTypeError ε)) :=
        mul_le_mul_of_nonneg_left hden_ge hε.le
  have hprod_pos : 0 < (meanTypeError ε) ^ 2 / 2 := half_pos (sq_pos_of_pos hε)
  calc
    |η i| * α ^ 2 * |ε i - ε i₀| * |ε i₀ - meanTypeError ε| /
        (meanTypeError ε * (meanTypeError ε + α * (ε i₀ - meanTypeError ε)))
      ≤ |η i| * α ^ 2 * |ε i - ε i₀| * |ε i₀ - meanTypeError ε| /
          ((meanTypeError ε) ^ 2 / 2) := by
        refine div_le_div_of_nonneg_left ?_ hprod_pos hprod_ge
        positivity
    _ = 2 * |η i| * |ε i - ε i₀| * |ε i₀ - meanTypeError ε| / (meanTypeError ε) ^ 2 * α ^ 2 := by
        ring

end RatioComparison

section RatioMonotonicity

variable {ι : Type*} [Fintype ι]

private lemma metricUpdate_div_sub_eta {i₀ : ι} {α : ℝ} {ε η : ι → ℝ} (i : ι)
    (hη₀ : η i₀ = 1) (hε : 0 < meanTypeError ε)
    (hden : 0 < meanTypeError ε + α * (ε i₀ - meanTypeError ε)) :
    metricUpdate α ε η i / metricUpdate α ε η i₀ - η i =
      (η i * α / (meanTypeError ε + α * (ε i₀ - meanTypeError ε))) * (ε i - ε i₀) := by
  have hupd₀ : metricUpdate α ε η i₀ =
      (meanTypeError ε + α * (ε i₀ - meanTypeError ε)) / meanTypeError ε := by
    rw [metricUpdate_apply, hη₀, one_mul]
    field_simp [hε.ne']
  rw [metricUpdate_apply, hupd₀]
  field_simp [hε.ne', hden.ne']
  ring

private lemma ratio_den_pos {α ε₀ εbar : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hε₀ : 0 ≤ ε₀) (hε : 0 < εbar) : 0 < εbar + α * (ε₀ - εbar) := by
  have hsplit : εbar + α * (ε₀ - εbar) = (1 - α) * εbar + α * ε₀ := by ring
  rw [hsplit]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hα₁) hε) (mul_nonneg hα₀.le hε₀)

/-- Same-sign downward monotonicity of the normalized ratio `metricUpdate α ε η i /
metricUpdate α ε η i₀` for `0 < α < 1`, matching `metricUpdateRel_lt_iff` at the same `α`. -/
theorem metricUpdate_div_lt_iff {i₀ : ι} {α : ℝ} {ε η : ι → ℝ} {i : ι}
    (hη₀ : η i₀ = 1) (hηi : 0 < η i) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hε₀ : 0 ≤ ε i₀) (hε : 0 < meanTypeError ε) :
    metricUpdate α ε η i / metricUpdate α ε η i₀ < η i ↔ ε i < ε i₀ := by
  have hden : 0 < meanTypeError ε + α * (ε i₀ - meanTypeError ε) :=
    ratio_den_pos hα₀ hα₁ hε₀ hε
  have hcoeff : 0 < η i * α / (meanTypeError ε + α * (ε i₀ - meanTypeError ε)) :=
    div_pos (mul_pos hηi hα₀) hden
  rw [← sub_lt_zero, metricUpdate_div_sub_eta i hη₀ hε hden, mul_sub_lt_zero_iff_of_pos hcoeff]

/-- Same-sign upward monotonicity of the normalized ratio `metricUpdate α ε η i /
metricUpdate α ε η i₀` for `0 < α < 1`, matching `lt_metricUpdateRel_iff` at the same `α`. -/
theorem lt_metricUpdate_div_iff {i₀ : ι} {α : ℝ} {ε η : ι → ℝ} {i : ι}
    (hη₀ : η i₀ = 1) (hηi : 0 < η i) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hε₀ : 0 ≤ ε i₀) (hε : 0 < meanTypeError ε) :
    η i < metricUpdate α ε η i / metricUpdate α ε η i₀ ↔ ε i₀ < ε i := by
  have hden : 0 < meanTypeError ε + α * (ε i₀ - meanTypeError ε) :=
    ratio_den_pos hα₀ hα₁ hε₀ hε
  have hcoeff : 0 < η i * α / (meanTypeError ε + α * (ε i₀ - meanTypeError ε)) :=
    div_pos (mul_pos hηi hα₀) hden
  rw [← sub_pos, metricUpdate_div_sub_eta i hη₀ hε hden, mul_sub_pos_iff_of_pos hcoeff]

/-- Stationarity of the normalized ratio `metricUpdate α ε η i / metricUpdate α ε η i₀` iff
`ε i = ε i₀`. -/
theorem metricUpdate_div_eq_iff {i₀ : ι} {α : ℝ} {ε η : ι → ℝ} {i : ι}
    (hη₀ : η i₀ = 1) (hηi : 0 < η i) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hε₀ : 0 ≤ ε i₀) (hε : 0 < meanTypeError ε) :
    metricUpdate α ε η i / metricUpdate α ε η i₀ = η i ↔ ε i = ε i₀ := by
  have hden : 0 < meanTypeError ε + α * (ε i₀ - meanTypeError ε) :=
    ratio_den_pos hα₀ hα₁ hε₀ hε
  have hcoeff : η i * α / (meanTypeError ε + α * (ε i₀ - meanTypeError ε)) ≠ 0 :=
    (div_pos (mul_pos hηi hα₀) hden).ne'
  rw [← sub_eq_zero, metricUpdate_div_sub_eta i hη₀ hε hden, mul_eq_zero,
    or_iff_right hcoeff, sub_eq_zero]

end RatioMonotonicity

/-! ### Concrete Multi-Type Intended-Domain Witnesses -/

section Witnesses

/-- Concrete two-type block dimension profile `l = ![4, 2]`. -/
def witnessDim : Fin 2 → ℕ := ![4, 2]

/-- Initial unit metric parameter vector `η = (1, 1)` on two variable types. -/
def witnessEta : Fin 2 → ℝ := fun _ ↦ 1

/-- Concrete non-equipartitioned discrepancy vector in `PartitionedSpace ![4, 2]` with block `0`
equal to `(1, 1, 1, 1)` and block `1` equal to `(7, 7)`. -/
def witnessDiscrepancy : PartitionedSpace witnessDim :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ match i with
    | ⟨0, _⟩ => WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 : ℝ))
    | ⟨1, _⟩ => WithLp.toLp 2 (fun _ : Fin 2 ↦ (7 : ℝ)))

/-- Block `0` of `witnessDiscrepancy` has normalized RMS error `1`. -/
theorem typeRmsError_witnessDiscrepancy_zero :
    typeRmsError witnessEta witnessDiscrepancy 0 = 1 := by
  have hl0 : witnessDim 0 = 4 := rfl
  have hnorm_sq : ‖witnessDiscrepancy 0‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [witnessDiscrepancy, Finset.card_univ, hl0]
  rw [typeRmsError_apply, hnorm_sq, hl0]
  simp [witnessEta]

/-- Block `1` of `witnessDiscrepancy` has normalized RMS error `7`. -/
theorem typeRmsError_witnessDiscrepancy_one :
    typeRmsError witnessEta witnessDiscrepancy 1 = 7 := by
  have hl1 : witnessDim 1 = 2 := rfl
  have hnorm_sq : ‖witnessDiscrepancy 1‖ ^ 2 = 98 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [witnessDiscrepancy, Finset.card_univ, hl1]
    norm_num
  rw [typeRmsError_apply, hnorm_sq, hl1]
  simp only [witnessEta, one_div, inv_one, one_mul]
  rw [show (98 : ℝ) / ((2 : ℕ) : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The overall type-RMS average of `witnessDiscrepancy` is `5`. -/
theorem meanTypeError_witnessDiscrepancy :
    meanTypeError (typeRmsError witnessEta witnessDiscrepancy) = 5 := by
  rw [meanTypeError_def, Fin.sum_univ_two, typeRmsError_witnessDiscrepancy_zero,
    typeRmsError_witnessDiscrepancy_one]
  rw [show (1 / (Fintype.card (Fin 2) : ℝ)) * (1 ^ 2 + 7 ^ 2) = 5 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- On `witnessDiscrepancy` with `α = 10⁻⁴`, `ε₀ < meanTypeError ε < ε₁`, `metricUpdate`
strictly decreases `η₀` while keeping it positive, and strictly increases `η₁`. -/
theorem metricUpdateFromDiscrepancy_witness_ordered :
    let ε := typeRmsError witnessEta witnessDiscrepancy
    let η' := metricUpdateFromDiscrepancy ((10 : ℝ) ^ (-4 : ℤ)) witnessEta witnessDiscrepancy
    ε 0 < meanTypeError ε ∧ meanTypeError ε < ε 1 ∧
      0 < η' 0 ∧ η' 0 < witnessEta 0 ∧ witnessEta 1 < η' 1 := by
  intro ε η'
  have hε0 : ε 0 = 1 := typeRmsError_witnessDiscrepancy_zero
  have hε1 : ε 1 = 7 := typeRmsError_witnessDiscrepancy_one
  have hmean : meanTypeError ε = 5 := meanTypeError_witnessDiscrepancy
  have hη0 : η' 0 = 12499 / 12500 := by
    dsimp only [η']
    rw [metricUpdateFromDiscrepancy_apply, metricUpdate_apply,
      typeRmsError_witnessDiscrepancy_zero, meanTypeError_witnessDiscrepancy]
    norm_num [witnessEta]
  have hη1 : η' 1 = 25001 / 25000 := by
    dsimp only [η']
    rw [metricUpdateFromDiscrepancy_apply, metricUpdate_apply,
      typeRmsError_witnessDiscrepancy_one, meanTypeError_witnessDiscrepancy]
    norm_num [witnessEta]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [hε0, hε1, hmean, hη0, hη1, witnessEta]

/-- Existential non-vacuity witness on `PartitionedSpace ![4, 2]` with `α = 10⁻⁴`. -/
theorem exists_fin2_metricUpdate_equilibration_witness :
    ∃ (η : Fin 2 → ℝ) (d : PartitionedSpace ![4, 2]),
      (∀ i, 0 < η i) ∧
      typeRmsError η d 0 < meanTypeError (typeRmsError η d) ∧
      meanTypeError (typeRmsError η d) < typeRmsError η d 1 ∧
      0 < metricUpdateFromDiscrepancy ((10 : ℝ) ^ (-4 : ℤ)) η d 0 ∧
      metricUpdateFromDiscrepancy ((10 : ℝ) ^ (-4 : ℤ)) η d 0 < η 0 ∧
      η 1 < metricUpdateFromDiscrepancy ((10 : ℝ) ^ (-4 : ℤ)) η d 1 := by
  refine ⟨witnessEta, witnessDiscrepancy, fun _ ↦ by norm_num [witnessEta], ?_⟩
  exact metricUpdateFromDiscrepancy_witness_ordered

/-- On `witnessDiscrepancy`, the Douglas–Rachford discrepancy for `P_A := const witnessDiscrepancy`
and `P_B := const 0` recovers `typeRmsError witnessEta witnessDiscrepancy`. -/
theorem projTypeRmsError_witnessDiscrepancy (x : PartitionedSpace witnessDim) :
    projTypeRmsError (fun _ ↦ witnessDiscrepancy) (fun _ ↦ 0) witnessEta x =
      typeRmsError witnessEta witnessDiscrepancy := by
  ext i
  rw [projTypeRmsError_apply, sub_zero]

/-- Sharpness witness for `α < 1`: for any `α > 1` on `PartitionedSpace ![4, 2]`, a discrepancy
vanishing on type `0` and nonzero on type `1` produces a strictly negative updated weight on
type `0`. -/
theorem exists_fin2_metricUpdate_neg_witness {α : ℝ} (hα : 1 < α) :
    ∃ (η : Fin 2 → ℝ) (d : PartitionedSpace ![4, 2]),
      (∀ i, 0 < η i) ∧ d 0 = 0 ∧ d 1 ≠ 0 ∧
      metricUpdateFromDiscrepancy α η d 0 < 0 := by
  let d : PartitionedSpace ![4, 2] :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ match i with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)))
  have hd0 : d 0 = 0 := rfl
  have hd1 : d 1 ≠ 0 := by
    intro hzero
    have h10 : (d 1).ofLp ⟨0, by decide⟩ = 1 := rfl
    have hz0 : (d 1).ofLp ⟨0, by decide⟩ = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin (![4, 2] 1)) ↦ v.ofLp ⟨0, by decide⟩) hzero
    linarith
  have hε0 : typeRmsError witnessEta d 0 = 0 :=
    (typeRmsError_eq_zero_iff (by norm_num [witnessEta]) (by decide)).mpr hd0
  have hε1_ne : typeRmsError witnessEta d 1 ≠ 0 :=
    mt (typeRmsError_eq_zero_iff (by norm_num [witnessEta]) (by decide)).mp hd1
  have hmean : 0 < meanTypeError (typeRmsError witnessEta d) :=
    (meanTypeError_pos_iff _).mpr ⟨1, hε1_ne⟩
  refine ⟨witnessEta, d, fun _ ↦ by norm_num [witnessEta], hd0, hd1, ?_⟩
  exact metricUpdate_neg_of_one_lt_alpha hα hε0 hmean (by norm_num [witnessEta])

end Witnesses

end Papers.arxiv_2106_05206

end
