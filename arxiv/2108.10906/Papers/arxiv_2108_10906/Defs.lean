module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akim Adekpedjou, Aladji Babacar Niang,
   Chérif Mamadou Moctar Traoré, Gane samb Lo, "Central limit theorems for associated possibly
   moving partial sums and application to the non-stationary invariance principle",
   arXiv:2108.10906 (v1), https://arxiv.org/abs/2108.10906. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.Independence.PositiveAssociation
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Core Definitions and Variance Calculus for Moving Partial Sums and Invariance Principles

Foundational objects, asymptotic regularity hypotheses, block-regrouping quantities, and
finite-dimensional Wiener convergence APIs for 1-indexed sequences of random variables
`(X k)_{k ≥ 1}` on a probability space `(Ω, P)`, proved under standard Lean axioms:

1. **Standing 1-indexed sequence predicates**: `IsCenteredSeq`, `IsL2Seq`, `IsIndepSeq`, and
   `IsAssociatedSeq`, with `IsIndepSeq.isAssociatedSeq`.
2. **Shifted, full, and moving partial sums and variances**: `shiftedSum`, `partialSum`,
   `movingSum`, `termSecondMoment`, `shiftedVar`, `shiftedStdDev`, `partialVar`, `partialStdDev`,
   `movingVar`, `movingStdDev`, independent variance additivity, and associated superadditivity.
3. **Independent moving CLT and invariance quantities**: `movingLyapunovRatio`,
   `movingMaxVarRatio`, `movingLindebergRatio`, `IsFullLindeberg`, `partialSumProcess`, and
   `HasVarianceProfile`.
4. **Block regrouping and associated moving CLT / full-data quantities**: `regroupedBlock`,
   `scaledBlock`, `regroupedBlockVar`, `regroupedTotalVar`, `regroupedTotalStdDev`,
   `maxRegroupedStdRatio`, `IsWindowBlockDecomp`, `IsBlockDecomp`, `CondH0`, `CondHa`, `CondHab`,
   `CondHb`, `CondHc`, `IsRegroupedLindeberg`, `regroupedUANProb`, `regroupedVarBound`,
   `simpleVarBound`, `regroupedLyapunovRatio`, `simpleAssocLyapunovRatio`,
   `regroupedLindebergRatio`, and `simpleAssocLindebergRatio`.
5. **Non-stationary associated variance profiles and Wiener FDD convergence**:
   `HasTwoIntervalVarProfile`, `HasLiteralTwoIntervalVarProfile`, and
   `TendstoFDDTimeChangedWiener`, with universe-polymorphic elimination and `Finset unitInterval`
   restriction equivalence.

## Main declarations

* `Papers.arxiv_2108_10906.IsCenteredSeq`, `Papers.arxiv_2108_10906.IsL2Seq`,
  `Papers.arxiv_2108_10906.IsIndepSeq`, `Papers.arxiv_2108_10906.IsAssociatedSeq`,
  `Papers.arxiv_2108_10906.Icc_add_one_left_eq_Ioc`, `Papers.arxiv_2108_10906.shiftedSum`,
  `Papers.arxiv_2108_10906.partialSum`, `Papers.arxiv_2108_10906.movingSum`,
  `Papers.arxiv_2108_10906.shiftedVar`, `Papers.arxiv_2108_10906.partialVar`,
  `Papers.arxiv_2108_10906.movingVar`, `Papers.arxiv_2108_10906.shiftedVar_add_le`.
* `Papers.arxiv_2108_10906.movingLyapunovRatio`, `Papers.arxiv_2108_10906.movingMaxVarRatio`,
  `Papers.arxiv_2108_10906.movingLindebergRatio`, `Papers.arxiv_2108_10906.IsFullLindeberg`,
  `Papers.arxiv_2108_10906.partialSumProcess`, `Papers.arxiv_2108_10906.HasVarianceProfile`.
* `Papers.arxiv_2108_10906.regroupedBlock`, `Papers.arxiv_2108_10906.scaledBlock`,
  `Papers.arxiv_2108_10906.regroupedBlockVar`, `Papers.arxiv_2108_10906.regroupedTotalVar`,
  `Papers.arxiv_2108_10906.maxRegroupedStdRatio`, `Papers.arxiv_2108_10906.IsWindowBlockDecomp`,
  `Papers.arxiv_2108_10906.IsBlockDecomp`, `Papers.arxiv_2108_10906.CondH0`,
  `Papers.arxiv_2108_10906.CondHa`, `Papers.arxiv_2108_10906.CondHab`,
  `Papers.arxiv_2108_10906.CondHb`, `Papers.arxiv_2108_10906.CondHc`,
  `Papers.arxiv_2108_10906.IsRegroupedLindeberg`, `Papers.arxiv_2108_10906.regroupedUANProb`,
  `Papers.arxiv_2108_10906.regroupedVarBound`, `Papers.arxiv_2108_10906.simpleVarBound`,
  `Papers.arxiv_2108_10906.regroupedLyapunovRatio`,
  `Papers.arxiv_2108_10906.simpleAssocLyapunovRatio`,
  `Papers.arxiv_2108_10906.regroupedLindebergRatio`,
  `Papers.arxiv_2108_10906.simpleAssocLindebergRatio`.
* `Papers.arxiv_2108_10906.HasTwoIntervalVarProfile`,
  `Papers.arxiv_2108_10906.HasLiteralTwoIntervalVarProfile`,
  `Papers.arxiv_2108_10906.TendstoFDDTimeChangedWiener`,
  `Papers.arxiv_2108_10906.TendstoFDDTimeChangedWiener.tendstoInDistribution`,
  `Papers.arxiv_2108_10906.tendstoFDDTimeChangedWiener_iff_finset_restrict`.

## Source correspondence

* `main.tex` (`arXiv:2108.10906v1`):
  * ``, ``, ``: `IsCenteredSeq`, `IsL2Seq`,
    `IsIndepSeq`, `IsAssociatedSeq`, `shiftedSum`, `partialSum`, `movingSum`, `termSecondMoment`,
    `shiftedVar`, `shiftedStdDev`, `partialVar`, `partialStdDev`, `movingVar`, `movingStdDev`.
  * ``, ``, ``, ``,
    ``: `movingLyapunovRatio`, `movingMaxVarRatio`, `movingLindebergRatio`,
    `IsFullLindeberg`, `partialSumProcess`, `HasVarianceProfile`.
  * ``, ``, ``, ``,
    ``, ``, ``: `regroupedBlock`, `scaledBlock`,
    `regroupedBlockVar`, `regroupedTotalVar`, `regroupedTotalStdDev`, `maxRegroupedStdRatio`,
    `IsWindowBlockDecomp`, `IsBlockDecomp`, `CondH0`, `CondHa`, `CondHab`, `CondHb`, `CondHc`,
    `IsRegroupedLindeberg`, `HasTwoIntervalVarProfile`, `HasLiteralTwoIntervalVarProfile`,
    `TendstoFDDTimeChangedWiener`.
  * ``, ``, ``, ``, ``,
    ``, ``: `regroupedUANProb`, `regroupedVarBound`,
    `simpleVarBound`, `regroupedLyapunovRatio`, `simpleAssocLyapunovRatio`,
    `regroupedLindebergRatio`, `simpleAssocLindebergRatio`.

## Formalization Notes

* In Section 3.4 (`(H1-NSA)`), the literal strict positivity condition `0 < s₁` without anchoring
  `a 0 = 0` leaves `a 0` unconstrained under additive shifts of `a`, whereas `W (a 0)` is evaluated
  at `t = 0` while `Y_n 0 = 0`, and the proof of the associated invariance principle evaluates
  `t₀ = 0`. Both `HasTwoIntervalVarProfile` (`a 0 = 0` and `0 ≤ s₁`) and
  `HasLiteralTwoIntervalVarProfile` (`0 < s₁` without `a 0 = 0`) are formalized here.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_10906

/-! ### 1. Standing 1-indexed sequence predicates -/

section SequencePredicates

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A 1-indexed real random sequence `X : ℕ → Ω → ℝ` is centered under `P` on `k ≥ 1`. -/
def IsCenteredSeq (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop := ∀ k, 1 ≤ k → ∫ ω, X k ω ∂P = 0

/-- Definitional expansion of `IsCenteredSeq`. -/
theorem isCenteredSeq_def (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsCenteredSeq X P = ∀ k, 1 ≤ k → ∫ ω, X k ω ∂P = 0 := rfl

/-- Characterization of `IsCenteredSeq`. -/
@[simp, grind =] theorem isCenteredSeq_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} :
    IsCenteredSeq X P ↔ ∀ k, 1 ≤ k → ∫ ω, X k ω ∂P = 0 := Iff.rfl

/-- Active coordinates `X k` (`1 ≤ k`) of a centered sequence have zero integral. -/
theorem IsCenteredSeq.integral_eq_zero {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsCenteredSeq X P) {k : ℕ} (hk : 1 ≤ k) : ∫ ω, X k ω ∂P = 0 := h k hk

/-- A 1-indexed real random sequence `X : ℕ → Ω → ℝ` is square-integrable under `P` on `k ≥ 1`. -/
def IsL2Seq (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop := ∀ k, 1 ≤ k → MemLp (X k) 2 P

/-- Definitional expansion of `IsL2Seq`. -/
theorem isL2Seq_def (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsL2Seq X P = ∀ k, 1 ≤ k → MemLp (X k) 2 P := rfl

/-- Characterization of `IsL2Seq`. -/
@[simp, grind =] theorem isL2Seq_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} :
    IsL2Seq X P ↔ ∀ k, 1 ≤ k → MemLp (X k) 2 P := Iff.rfl

/-- Active coordinates `X k` (`1 ≤ k`) of an `IsL2Seq` belong to `L²(P)`. -/
theorem IsL2Seq.memLp {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsL2Seq X P) {k : ℕ} (hk : 1 ≤ k) : MemLp (X k) 2 P := h k hk

/-- Active coordinates `X k` (`1 ≤ k`) of an `IsL2Seq` are almost everywhere measurable. -/
theorem IsL2Seq.aemeasurable {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsL2Seq X P) {k : ℕ} (hk : 1 ≤ k) : AEMeasurable (X k) P := (h k hk).aemeasurable

/-- On a finite measure space, active coordinates `X k` (`1 ≤ k`) of an `IsL2Seq` are integrable. -/
theorem IsL2Seq.integrable {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (h : IsL2Seq X P) {k : ℕ} (hk : 1 ≤ k) : Integrable (X k) P := (h k hk).integrable one_le_two

/-- A 1-indexed sequence `X : ℕ → Ω → ℝ` is mutually independent on `k ≥ 1` under `P`. -/
def IsIndepSeq (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ProbabilityTheory.iIndepFun (fun k : ℕ ↦ X (k + 1)) P

/-- Definitional expansion of `IsIndepSeq`. -/
theorem isIndepSeq_def (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsIndepSeq X P = ProbabilityTheory.iIndepFun (fun k : ℕ ↦ X (k + 1)) P := rfl

/-- Characterization of `IsIndepSeq`. -/
@[simp, grind =] theorem isIndepSeq_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} :
    IsIndepSeq X P ↔ ProbabilityTheory.iIndepFun (fun k : ℕ ↦ X (k + 1)) P := Iff.rfl

/-- Distinct active coordinates `X i` and `X j` (`1 ≤ i`, `1 ≤ j`, `i ≠ j`) are independent. -/
theorem IsIndepSeq.indepFun {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsIndepSeq X P) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) :
    ProbabilityTheory.IndepFun (X i) (X j) P := by
  have hsub : i - 1 ≠ j - 1 := by omega
  simpa only [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] using
    ProbabilityTheory.iIndepFun.indepFun h hsub

/-- A 1-indexed real random sequence `X : ℕ → Ω → ℝ` is positively associated on `k ≥ 1`. -/
def IsAssociatedSeq (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ProbabilityTheory.IsPosAssociated (fun k : ℕ ↦ X (k + 1)) P

/-- Definitional expansion of `IsAssociatedSeq`. -/
theorem isAssociatedSeq_def (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsAssociatedSeq X P = ProbabilityTheory.IsPosAssociated (fun k : ℕ ↦ X (k + 1)) P := rfl

/-- Characterization of `IsAssociatedSeq`. -/
@[simp, grind =] theorem isAssociatedSeq_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} :
    IsAssociatedSeq X P ↔ ProbabilityTheory.IsPosAssociated (fun k : ℕ ↦ X (k + 1)) P := Iff.rfl

/-- Every mutually independent 1-indexed sequence of almost everywhere measurable real random
variables on a probability space is positively associated. -/
theorem IsIndepSeq.isAssociatedSeq {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hind : IsIndepSeq X P) (hmeas : ∀ k, 1 ≤ k → AEMeasurable (X k) P) :
    IsAssociatedSeq X P :=
  ProbabilityTheory.iIndepFun.isPosAssociated hind fun k ↦ hmeas (k + 1) (Nat.le_add_left 1 k)

/-- Convenience specialization of `IsIndepSeq.isAssociatedSeq` for square-integrable sequences. -/
theorem IsIndepSeq.isAssociatedSeq_of_isL2Seq {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hind : IsIndepSeq X P) (hL2 : IsL2Seq X P) :
    IsAssociatedSeq X P :=
  hind.isAssociatedSeq fun _ hk ↦ hL2.aemeasurable hk

/-- Active square-integrable coordinates of a positively associated sequence have nonnegative
covariance. -/
theorem IsAssociatedSeq.covariance_nonneg {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hassoc : IsAssociatedSeq X P) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hXi : MemLp (X i) 2 P) (hXj : MemLp (X j) 2 P) : 0 ≤ cov[X i, X j; P] := by
  have hi' : (i - 1) + 1 = i := Nat.sub_add_cancel hi
  have hj' : (j - 1) + 1 = j := Nat.sub_add_cancel hj
  simpa only [hi', hj'] using ProbabilityTheory.IsPosAssociated.covariance_nonneg
    hassoc (i - 1) (j - 1) (hi'.symm ▸ hXi) (hj'.symm ▸ hXj)

end SequencePredicates

/-! ### 2. Shifted sums, partial sums, moving sums, variances, and standard deviations -/

/-- Natural-number interval bridge equating `[q + 1, q + m]` with `(q, q + m]`. -/
theorem Icc_add_one_left_eq_Ioc (q m : ℕ) :
    Finset.Icc (q + 1) (q + m) = Finset.Ioc q (q + m) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

private lemma one_le_of_mem_Ioc {q m k : ℕ} (hk : k ∈ Finset.Ioc q (q + m)) : 1 ≤ k := by
  simp only [Finset.mem_Ioc] at hk; omega

section PointwiseSums

variable {Ω : Type*}

/-- Shifted partial sum `∑_{k = q + 1}^{q + m} X_k(ω)` of length `m` starting after index `q`. -/
def shiftedSum (X : ℕ → Ω → ℝ) (q m : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.Ioc q (q + m), X k ω

/-- Definitional expansion of `shiftedSum`. -/
theorem shiftedSum_def (X : ℕ → Ω → ℝ) (q m : ℕ) (ω : Ω) :
    shiftedSum X q m ω = ∑ k ∈ Finset.Ioc q (q + m), X k ω := rfl

/-- Closed-interval sum representation `∑_{k = q + 1}^{q + m} X_k(ω)` of `shiftedSum`. -/
theorem shiftedSum_eq_sum_Icc (X : ℕ → Ω → ℝ) (q m : ℕ) (ω : Ω) :
    shiftedSum X q m ω = ∑ k ∈ Finset.Icc (q + 1) (q + m), X k ω := by
  rw [shiftedSum_def, Icc_add_one_left_eq_Ioc]

/-- Shifted-index `Finset.Ico` representation `∑_{r = q}^{q + m - 1} X_{r + 1}(ω)` of
`shiftedSum`. -/
theorem shiftedSum_eq_sum_Ico_succ (X : ℕ → Ω → ℝ) (q m : ℕ) (ω : Ω) :
    shiftedSum X q m ω = ∑ r ∈ Finset.Ico q (q + m), X (r + 1) ω := by
  rw [shiftedSum_def]; symm
  refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
  · intro r hr; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hr ⊢; omega
  · intro k hk; simp only [Finset.mem_Ioc] at hk
    exact ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩

/-- A shifted sum of window length `0` vanishes identically. -/
@[simp, grind =] theorem shiftedSum_zero (X : ℕ → Ω → ℝ) (q : ℕ) (ω : Ω) :
    shiftedSum X q 0 ω = 0 := by simp [shiftedSum]

private lemma shiftedSum_zero_fun (X : ℕ → Ω → ℝ) (q : ℕ) : shiftedSum X q 0 = 0 :=
  funext (shiftedSum_zero X q)

/-- A shifted sum of window length `1` equals the single term `X (q + 1)`. -/
theorem shiftedSum_one (X : ℕ → Ω → ℝ) (q : ℕ) (ω : Ω) :
    shiftedSum X q 1 ω = X (q + 1) ω := by
  rw [shiftedSum_eq_sum_Icc, Finset.Icc_self, Finset.sum_singleton]

/-- Concatenation identity splitting a shifted sum of length `m₁ + m₂` at `q + m₁`. -/
theorem shiftedSum_add (X : ℕ → Ω → ℝ) (q m₁ m₂ : ℕ) (ω : Ω) :
    shiftedSum X q (m₁ + m₂) ω = shiftedSum X q m₁ ω + shiftedSum X (q + m₁) m₂ ω := by
  have hsplit : Finset.Ioc q (q + (m₁ + m₂)) =
      Finset.Ioc q (q + m₁) ∪ Finset.Ioc (q + m₁) (q + m₁ + m₂) := by
    rw [← add_assoc]
    exact (Finset.Ioc_union_Ioc_eq_Ioc (Nat.le_add_right q m₁)
      (Nat.le_add_right (q + m₁) m₂)).symm
  rw [shiftedSum_def, shiftedSum_def, shiftedSum_def, hsplit,
    Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]

private lemma shiftedSum_add_fun (X : ℕ → Ω → ℝ) (q m₁ m₂ : ℕ) :
    shiftedSum X q (m₁ + m₂) = shiftedSum X q m₁ + shiftedSum X (q + m₁) m₂ :=
  funext (shiftedSum_add X q m₁ m₂)

/-- Difference of two nested shifted sums starting at `q` for `m₁ ≤ m₂`. -/
theorem shiftedSum_sub_shiftedSum (X : ℕ → Ω → ℝ) (q : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (ω : Ω) :
    shiftedSum X q m₂ ω - shiftedSum X q m₁ ω = shiftedSum X (q + m₁) (m₂ - m₁) ω := by
  have h := shiftedSum_add X q m₁ (m₂ - m₁) ω; rw [Nat.add_sub_of_le hm] at h; linarith

/-- Unconditional representation of `∑_{j = a + 1}^b X_j` as `shiftedSum X a (b - a)`. -/
theorem shiftedSum_sub_eq_sum_Icc (X : ℕ → Ω → ℝ) (a b : ℕ) (ω : Ω) :
    shiftedSum X a (b - a) ω = ∑ j ∈ Finset.Icc (a + 1) b, X j ω := by
  rw [shiftedSum_eq_sum_Icc]; congr 1; ext k; simp only [Finset.mem_Icc]; omega

/-- Full partial sum `S_n(ω) = ∑_{k = 1}^n X_k(ω)` of the first `n` active terms. -/
def partialSum (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.Icc 1 n, X k ω

/-- Definitional expansion of `partialSum`. -/
theorem partialSum_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSum X n ω = ∑ k ∈ Finset.Icc 1 n, X k ω := rfl

/-- `partialSum X n` coincides with the zero-shift sum `shiftedSum X 0 n`. -/
theorem partialSum_eq_shiftedSum_zero (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSum X n ω = shiftedSum X 0 n ω := by
  rw [partialSum_def, shiftedSum_eq_sum_Icc, zero_add, zero_add]

private lemma partialSum_eq_shiftedSum_zero_fun (X : ℕ → Ω → ℝ) (n : ℕ) :
    partialSum X n = shiftedSum X 0 n := funext (partialSum_eq_shiftedSum_zero X n)

/-- At `n = 0`, the partial sum `partialSum X 0` vanishes identically. -/
@[simp, grind =] theorem partialSum_zero (X : ℕ → Ω → ℝ) (ω : Ω) : partialSum X 0 ω = 0 := by
  rw [partialSum_eq_shiftedSum_zero, shiftedSum_zero]

/-- Increment `S_n - S_m` (`m ≤ n`) expressed as `shiftedSum X m (n - m)`. -/
theorem partialSum_sub_partialSum (X : ℕ → Ω → ℝ) {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    partialSum X n ω - partialSum X m ω = shiftedSum X m (n - m) ω := by
  rw [partialSum_eq_shiftedSum_zero, partialSum_eq_shiftedSum_zero,
    shiftedSum_sub_shiftedSum X 0 hmn, zero_add]

/-- Moving partial sum `S'_n(ω) = ∑_{k = p(n) + 1}^{p(n) + n} X_k(ω)` along shift sequence `p`. -/
def movingSum (X : ℕ → Ω → ℝ) (p : ℕ → ℕ) (n : ℕ) (ω : Ω) : ℝ := shiftedSum X (p n) n ω

/-- Definitional expansion of `movingSum`. -/
theorem movingSum_def (X : ℕ → Ω → ℝ) (p : ℕ → ℕ) (n : ℕ) (ω : Ω) :
    movingSum X p n ω = shiftedSum X (p n) n ω := rfl

/-- Closed-interval sum representation of `movingSum`. -/
theorem movingSum_eq_sum_Icc (X : ℕ → Ω → ℝ) (p : ℕ → ℕ) (n : ℕ) (ω : Ω) :
    movingSum X p n ω = ∑ k ∈ Finset.Icc (p n + 1) (p n + n), X k ω :=
  shiftedSum_eq_sum_Icc X (p n) n ω

/-- At `n = 0`, the moving partial sum `movingSum X p 0` vanishes identically. -/
@[simp, grind =] theorem movingSum_zero (X : ℕ → Ω → ℝ) (p : ℕ → ℕ) (ω : Ω) :
    movingSum X p 0 ω = 0 := shiftedSum_zero X (p 0) ω

/-- With identically zero shift `p = fun _ ↦ 0`, `movingSum` reduces to `partialSum`. -/
@[simp, grind =] theorem movingSum_zero_shift (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    movingSum X (fun _ ↦ 0) n ω = partialSum X n ω :=
  (partialSum_eq_shiftedSum_zero X n ω).symm

end PointwiseSums

section VariancesAndMoments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Second moment `σ_k^2 = ∫ (X_k ω)^2 dP` of the `k`-th coordinate. -/
def termSecondMoment (X : ℕ → Ω → ℝ) (P : Measure Ω) (k : ℕ) : ℝ := ∫ ω, (X k ω) ^ 2 ∂P

/-- Definitional expansion of `termSecondMoment`. -/
theorem termSecondMoment_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (k : ℕ) :
    termSecondMoment X P k = ∫ ω, (X k ω) ^ 2 ∂P := rfl

/-- Every coordinate second moment `termSecondMoment X P k` is nonnegative. -/
theorem termSecondMoment_nonneg (X : ℕ → Ω → ℝ) (P : Measure Ω) (k : ℕ) :
    0 ≤ termSecondMoment X P k := integral_nonneg fun ω ↦ sq_nonneg (X k ω)

/-- Variance `Var(∑_{k = q + 1}^{q + m} X_k)` of a shifted partial sum. -/
def shiftedVar (X : ℕ → Ω → ℝ) (P : Measure Ω) (q m : ℕ) : ℝ :=
  ProbabilityTheory.variance (shiftedSum X q m) P

/-- Definitional expansion of `shiftedVar`. -/
theorem shiftedVar_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (q m : ℕ) :
    shiftedVar X P q m = ProbabilityTheory.variance (shiftedSum X q m) P := rfl

/-- Standard deviation `√(shiftedVar X P q m)` of a shifted partial sum. -/
def shiftedStdDev (X : ℕ → Ω → ℝ) (P : Measure Ω) (q m : ℕ) : ℝ := √(shiftedVar X P q m)

/-- Definitional expansion of `shiftedStdDev`. -/
theorem shiftedStdDev_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (q m : ℕ) :
    shiftedStdDev X P q m = √(shiftedVar X P q m) := rfl

/-- Variance `s_n^2 = Var(S_n)` of the full partial sum `partialSum X n`. -/
def partialVar (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) : ℝ :=
  ProbabilityTheory.variance (partialSum X n) P

/-- Definitional expansion of `partialVar`. -/
theorem partialVar_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    partialVar X P n = ProbabilityTheory.variance (partialSum X n) P := rfl

/-- Standard deviation `s_n = √(partialVar X P n)` of the full partial sum `partialSum X n`. -/
def partialStdDev (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) : ℝ := √(partialVar X P n)

/-- Definitional expansion of `partialStdDev`. -/
theorem partialStdDev_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    partialStdDev X P n = √(partialVar X P n) := rfl

/-- Variance `s_n^{\prime 2} = Var(S'_n)` of the moving partial sum `movingSum X p n`. -/
def movingVar (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) (n : ℕ) : ℝ :=
  ProbabilityTheory.variance (movingSum X p n) P

/-- Definitional expansion of `movingVar`. -/
theorem movingVar_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) (n : ℕ) :
    movingVar X P p n = ProbabilityTheory.variance (movingSum X p n) P := rfl

/-- Standard deviation `s'_n = √(movingVar X P p n)` of the moving partial sum `movingSum X p n`. -/
def movingStdDev (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) (n : ℕ) : ℝ := √(movingVar X P p n)

/-- Definitional expansion of `movingStdDev`. -/
theorem movingStdDev_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) (n : ℕ) :
    movingStdDev X P p n = √(movingVar X P p n) := rfl

/-- `shiftedVar` is nonnegative. -/
theorem shiftedVar_nonneg (X : ℕ → Ω → ℝ) (P : Measure Ω) (q m : ℕ) :
    0 ≤ shiftedVar X P q m := variance_nonneg _ _

/-- `shiftedStdDev` is nonnegative. -/
theorem shiftedStdDev_nonneg (X : ℕ → Ω → ℝ) (P : Measure Ω) (q m : ℕ) :
    0 ≤ shiftedStdDev X P q m := Real.sqrt_nonneg _

/-- Squaring `shiftedStdDev` recovers `shiftedVar`. -/
@[simp, grind =] theorem sq_shiftedStdDev (X : ℕ → Ω → ℝ) (P : Measure Ω) (q m : ℕ) :
    shiftedStdDev X P q m ^ 2 = shiftedVar X P q m := Real.sq_sqrt (shiftedVar_nonneg X P q m)

/-- `partialVar` is nonnegative. -/
theorem partialVar_nonneg (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    0 ≤ partialVar X P n := variance_nonneg _ _

/-- `partialStdDev` is nonnegative. -/
theorem partialStdDev_nonneg (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    0 ≤ partialStdDev X P n := Real.sqrt_nonneg _

/-- Squaring `partialStdDev` recovers `partialVar`. -/
@[simp, grind =] theorem sq_partialStdDev (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    partialStdDev X P n ^ 2 = partialVar X P n := Real.sq_sqrt (partialVar_nonneg X P n)

/-- `movingVar` is nonnegative. -/
theorem movingVar_nonneg (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) (n : ℕ) :
    0 ≤ movingVar X P p n := variance_nonneg _ _

/-- `movingStdDev` is nonnegative. -/
theorem movingStdDev_nonneg (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) (n : ℕ) :
    0 ≤ movingStdDev X P p n := Real.sqrt_nonneg _

/-- Squaring `movingStdDev` recovers `movingVar`. -/
@[simp, grind =] theorem sq_movingStdDev (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) (n : ℕ) :
    movingStdDev X P p n ^ 2 = movingVar X P p n := Real.sq_sqrt (movingVar_nonneg X P p n)

/-- `partialVar X P n` equals `shiftedVar X P 0 n`. -/
theorem partialVar_eq_shiftedVar_zero (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    partialVar X P n = shiftedVar X P 0 n := by
  rw [partialVar_def, shiftedVar_def, partialSum_eq_shiftedSum_zero_fun]

/-- `partialStdDev X P n` equals `shiftedStdDev X P 0 n`. -/
theorem partialStdDev_eq_shiftedStdDev_zero (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    partialStdDev X P n = shiftedStdDev X P 0 n := by
  rw [partialStdDev_def, shiftedStdDev_def, partialVar_eq_shiftedVar_zero]

/-- `movingVar X P p n` equals `shiftedVar X P (p n) n`. -/
theorem movingVar_eq_shiftedVar (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) (n : ℕ) :
    movingVar X P p n = shiftedVar X P (p n) n := rfl

/-- `movingStdDev X P p n` equals `shiftedStdDev X P (p n) n`. -/
theorem movingStdDev_eq_shiftedStdDev (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) (n : ℕ) :
    movingStdDev X P p n = shiftedStdDev X P (p n) n := rfl

/-- At window length `0`, `shiftedVar` vanishes. -/
@[simp, grind =] theorem shiftedVar_zero (X : ℕ → Ω → ℝ) (P : Measure Ω) (q : ℕ) :
    shiftedVar X P q 0 = 0 := by rw [shiftedVar_def, shiftedSum_zero_fun, variance_zero]

/-- At window length `0`, `shiftedStdDev` vanishes. -/
@[simp, grind =] theorem shiftedStdDev_zero (X : ℕ → Ω → ℝ) (P : Measure Ω) (q : ℕ) :
    shiftedStdDev X P q 0 = 0 := by rw [shiftedStdDev_def, shiftedVar_zero, Real.sqrt_zero]

/-- At `n = 0`, `partialVar` vanishes. -/
@[simp, grind =] theorem partialVar_zero (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    partialVar X P 0 = 0 := by rw [partialVar_eq_shiftedVar_zero, shiftedVar_zero]

/-- At `n = 0`, `partialStdDev` vanishes. -/
@[simp, grind =] theorem partialStdDev_zero (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    partialStdDev X P 0 = 0 := by rw [partialStdDev_def, partialVar_zero, Real.sqrt_zero]

/-- At `n = 0`, `movingVar` vanishes. -/
@[simp, grind =] theorem movingVar_zero (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) :
    movingVar X P p 0 = 0 := shiftedVar_zero X P (p 0)

/-- At `n = 0`, `movingStdDev` vanishes. -/
@[simp, grind =] theorem movingStdDev_zero (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) :
    movingStdDev X P p 0 = 0 := shiftedStdDev_zero X P (p 0)

/-- With zero shift `p = fun _ ↦ 0`, `movingVar` reduces to `partialVar`. -/
@[simp, grind =] theorem movingVar_zero_shift (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    movingVar X P (fun _ ↦ 0) n = partialVar X P n := (partialVar_eq_shiftedVar_zero X P n).symm

/-- With zero shift `p = fun _ ↦ 0`, `movingStdDev` reduces to `partialStdDev`. -/
@[simp, grind =] theorem movingStdDev_zero_shift (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    movingStdDev X P (fun _ ↦ 0) n = partialStdDev X P n :=
  (partialStdDev_eq_shiftedStdDev_zero X P n).symm

/-- Under `IsL2Seq X P`, every `shiftedSum X q m` belongs to `L²(P)`. -/
theorem IsL2Seq.memLp_shiftedSum {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hL2 : IsL2Seq X P) (q m : ℕ) : MemLp (shiftedSum X q m) 2 P :=
  memLp_finsetSum (Finset.Ioc q (q + m)) fun _ hk ↦ hL2.memLp (one_le_of_mem_Ioc hk)

/-- Under `IsL2Seq X P`, every `partialSum X n` belongs to `L²(P)`. -/
theorem IsL2Seq.memLp_partialSum {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hL2 : IsL2Seq X P) (n : ℕ) : MemLp (partialSum X n) 2 P := by
  rw [partialSum_eq_shiftedSum_zero_fun]; exact hL2.memLp_shiftedSum 0 n

/-- Under `IsL2Seq X P`, every `movingSum X p n` belongs to `L²(P)`. -/
theorem IsL2Seq.memLp_movingSum {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hL2 : IsL2Seq X P) (p : ℕ → ℕ) (n : ℕ) : MemLp (movingSum X p n) 2 P :=
  hL2.memLp_shiftedSum (p n) n

/-- Under `IsCenteredSeq` and `IsL2Seq` on a finite measure space, `shiftedSum` has mean `0`. -/
theorem integral_shiftedSum_eq_zero {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (q m : ℕ) :
    ∫ ω, shiftedSum X q m ω ∂P = 0 := by
  simp_rw [shiftedSum_def]
  rw [integral_finsetSum (Finset.Ioc q (q + m)) fun _ hk ↦ hL2.integrable (one_le_of_mem_Ioc hk)]
  exact Finset.sum_eq_zero fun _ hk ↦ hcent.integral_eq_zero (one_le_of_mem_Ioc hk)

/-- Under `IsCenteredSeq` and `IsL2Seq` on a finite measure space, `partialSum` has mean `0`. -/
theorem integral_partialSum_eq_zero {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (n : ℕ) :
    ∫ ω, partialSum X n ω ∂P = 0 := by
  simp_rw [partialSum_eq_shiftedSum_zero]; exact integral_shiftedSum_eq_zero hcent hL2 0 n

/-- Under `IsCenteredSeq` and `IsL2Seq` on a finite measure space, `movingSum` has mean `0`. -/
theorem integral_movingSum_eq_zero {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (p : ℕ → ℕ) (n : ℕ) :
    ∫ ω, movingSum X p n ω ∂P = 0 := integral_shiftedSum_eq_zero hcent hL2 (p n) n

/-- For a centered `L²` sequence on `(Ω, P)`, `Var(X_k) = termSecondMoment X P k` (`1 ≤ k`). -/
theorem variance_eq_termSecondMoment {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) {k : ℕ} (hk : 1 ≤ k) :
    ProbabilityTheory.variance (X k) P = termSecondMoment X P k := by
  rw [variance_eq_sub (hL2.memLp hk), termSecondMoment_def]
  have h0 : P[X k] = 0 := hcent.integral_eq_zero hk
  rw [h0]; simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero]

/-- For a centered `L²` sequence on a probability space, `shiftedVar` equals `∫ shiftedSum^2 dP`. -/
theorem shiftedVar_eq_integral_sq {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (q m : ℕ) :
    shiftedVar X P q m = ∫ ω, (shiftedSum X q m ω) ^ 2 ∂P := by
  rw [shiftedVar_def, variance_eq_sub (hL2.memLp_shiftedSum q m)]
  have h0 : P[shiftedSum X q m] = 0 := integral_shiftedSum_eq_zero hcent hL2 q m
  rw [h0]; simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero]

/-- For a centered `L²` sequence on a probability space, `partialVar` equals `∫ partialSum^2 dP`. -/
theorem partialVar_eq_integral_sq {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (n : ℕ) :
    partialVar X P n = ∫ ω, (partialSum X n ω) ^ 2 ∂P := by
  simp_rw [partialVar_eq_shiftedVar_zero, partialSum_eq_shiftedSum_zero]
  exact shiftedVar_eq_integral_sq hcent hL2 0 n

/-- For a centered `L²` sequence on a probability space, `movingVar` equals `∫ movingSum^2 dP`. -/
theorem movingVar_eq_integral_sq {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (p : ℕ → ℕ) (n : ℕ) :
    movingVar X P p n = ∫ ω, (movingSum X p n ω) ^ 2 ∂P :=
  shiftedVar_eq_integral_sq hcent hL2 (p n) n

/-- Under mutual independence, centeredness, and `L²` integrability, `shiftedVar` is additive. -/
theorem shiftedVar_eq_sum_termSecondMoment {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (hind : IsIndepSeq X P) (q m : ℕ) :
    shiftedVar X P q m = ∑ k ∈ Finset.Ioc q (q + m), termSecondMoment X P k := by
  have hfn : shiftedSum X q m = ∑ k ∈ Finset.Ioc q (q + m), X k := by
    ext ω; simp only [shiftedSum_def, Finset.sum_apply]
  rw [shiftedVar_def, hfn, IndepFun.variance_sum]
  · exact Finset.sum_congr rfl fun k hk ↦ variance_eq_termSecondMoment hcent hL2
      (one_le_of_mem_Ioc hk)
  · exact fun _ hk ↦ hL2.memLp (one_le_of_mem_Ioc hk)
  · exact fun _ hi _ hj hij ↦ hind.indepFun (one_le_of_mem_Ioc hi) (one_le_of_mem_Ioc hj) hij

/-- Under mutual independence, centeredness, and `L²`, `partialVar X P n = ∑_{k=1}^n σ_k^2`. -/
theorem partialVar_eq_sum_termSecondMoment {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (hind : IsIndepSeq X P) (n : ℕ) :
    partialVar X P n = ∑ k ∈ Finset.Icc 1 n, termSecondMoment X P k := by
  rw [partialVar_eq_shiftedVar_zero, shiftedVar_eq_sum_termSecondMoment hcent hL2 hind 0 n,
    ← Icc_add_one_left_eq_Ioc, zero_add, zero_add]

/-- Under mutual independence, centeredness, and `L²` integrability, `movingVar` equals the window
sum of second moments. -/
theorem movingVar_eq_sum_termSecondMoment {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (hind : IsIndepSeq X P) (p : ℕ → ℕ) (n : ℕ) :
    movingVar X P p n = ∑ k ∈ Finset.Ioc (p n) (p n + n), termSecondMoment X P k :=
  shiftedVar_eq_sum_termSecondMoment hcent hL2 hind (p n) n

/-- Under mutual independence, centeredness, and `L²` integrability, for `m ≤ n`,
`partialVar X P n - partialVar X P m = shiftedVar X P m (n - m)`. -/
theorem partialVar_sub_partialVar_eq_shiftedVar {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P)
    (hind : IsIndepSeq X P) {m n : ℕ} (hmn : m ≤ n) :
    partialVar X P n - partialVar X P m = shiftedVar X P m (n - m) := by
  rw [partialVar_eq_shiftedVar_zero, partialVar_eq_shiftedVar_zero,
    shiftedVar_eq_sum_termSecondMoment hcent hL2 hind 0 n,
    shiftedVar_eq_sum_termSecondMoment hcent hL2 hind 0 m,
    shiftedVar_eq_sum_termSecondMoment hcent hL2 hind m (n - m)]
  have hsplit : Finset.Ioc 0 n = Finset.Ioc 0 m ∪ Finset.Ioc m (m + (n - m)) := by
    rw [Nat.add_sub_of_le hmn]; exact (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le m) hmn).symm
  rw [zero_add, zero_add, hsplit, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]; ring

/-- Any family of `shiftedSum`s of a positively associated sequence is positively associated. -/
theorem IsAssociatedSeq.isPosAssociated_shiftedSum {κ : Type*} {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hassoc : IsAssociatedSeq X P) (q m : κ → ℕ) :
    ProbabilityTheory.IsPosAssociated (fun j ↦ shiftedSum X (q j) (m j)) P := by
  have hsum := hassoc.finsetSum fun j ↦ Finset.Ico (q j) (q j + m j)
  have heq : (fun j ω ↦ ∑ r ∈ Finset.Ico (q j) (q j + m j), X (r + 1) ω) =
      fun j ↦ shiftedSum X (q j) (m j) := by
    ext j ω; exact (shiftedSum_eq_sum_Ico_succ X (q j) (m j) ω).symm
  rwa [heq] at hsum

/-- Any two `shiftedSum`s of a positively associated `L²` sequence have nonnegative covariance. -/
theorem IsAssociatedSeq.covariance_shiftedSum_nonneg {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hassoc : IsAssociatedSeq X P) (hL2 : IsL2Seq X P) (q₁ m₁ q₂ m₂ : ℕ) :
    0 ≤ cov[shiftedSum X q₁ m₁, shiftedSum X q₂ m₂; P] := by
  have hpair := hassoc.isPosAssociated_shiftedSum ![q₁, q₂] ![m₁, m₂]
  simpa using ProbabilityTheory.IsPosAssociated.covariance_nonneg hpair (0 : Fin 2) (1 : Fin 2)
    (hL2.memLp_shiftedSum q₁ m₁) (hL2.memLp_shiftedSum q₂ m₂)

/-- Variance superadditivity for positively associated sequences: splitting a window of length
`m₁ + m₂` at `q + m₁` never increases total variance. -/
theorem shiftedVar_add_le {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hL2 : IsL2Seq X P) (hassoc : IsAssociatedSeq X P) (q m₁ m₂ : ℕ) :
    shiftedVar X P q m₁ + shiftedVar X P (q + m₁) m₂ ≤ shiftedVar X P q (m₁ + m₂) := by
  rw [shiftedVar_def, shiftedVar_def, shiftedVar_def, shiftedSum_add_fun,
    variance_add (hL2.memLp_shiftedSum q m₁) (hL2.memLp_shiftedSum (q + m₁) m₂)]
  linarith [hassoc.covariance_shiftedSum_nonneg hL2 q m₁ (q + m₁) m₂]

/-- Under positive association and `L²` integrability, `partialVar X P` is monotone in `n`. -/
theorem partialVar_mono {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hL2 : IsL2Seq X P) (hassoc : IsAssociatedSeq X P) : Monotone (partialVar X P) := by
  intro m n hmn
  rw [partialVar_eq_shiftedVar_zero, partialVar_eq_shiftedVar_zero]
  have h := shiftedVar_add_le hL2 hassoc 0 m (n - m)
  rw [Nat.add_sub_of_le hmn, zero_add] at h
  linarith [shiftedVar_nonneg X P m (n - m)]

end VariancesAndMoments

/-! ### 3. Independent moving CLT and invariance-principle quantities -/

section IndependentMovingQuantities

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Moving Lyapunov ratio `(s'_n)^{-(2 + δ)} ∑_{k = p(n) + 1}^{p(n) + n} ∫ |X_k|^{2 + δ} dP`. -/
def movingLyapunovRatio (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) (δ : ℝ) (n : ℕ) : ℝ :=
  (movingStdDev X P p n ^ (2 + δ))⁻¹ *
    ∑ k ∈ Finset.Ioc (p n) (p n + n), ∫ ω, |X k ω| ^ (2 + δ) ∂P

/-- Definitional expansion of `movingLyapunovRatio`. -/
theorem movingLyapunovRatio_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) (δ : ℝ) (n : ℕ) :
    movingLyapunovRatio X P p δ n = (movingStdDev X P p n ^ (2 + δ))⁻¹ *
      ∑ k ∈ Finset.Ioc (p n) (p n + n), ∫ ω, |X k ω| ^ (2 + δ) ∂P := rfl

/-- `movingLyapunovRatio` is nonnegative. -/
theorem movingLyapunovRatio_nonneg (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) (δ : ℝ) (n : ℕ) :
    0 ≤ movingLyapunovRatio X P p δ n :=
  mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (movingStdDev_nonneg X P p n) _))
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

/-- Maximum relative coordinate variance ratio `max_{p(n) + 1 ≤ k ≤ p(n) + n} (σ_k / s'_n)^2`. -/
def movingMaxVarRatio (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) (n : ℕ) : ℝ :=
  (Finset.Ioc (p n) (p n + n)).fold max 0 fun k ↦
    (√(termSecondMoment X P k) / movingStdDev X P p n) ^ 2

/-- Definitional expansion of `movingMaxVarRatio`. -/
theorem movingMaxVarRatio_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) (n : ℕ) :
    movingMaxVarRatio X P p n = (Finset.Ioc (p n) (p n + n)).fold max 0 fun k ↦
      (√(termSecondMoment X P k) / movingStdDev X P p n) ^ 2 := rfl

/-- Equivalent `termSecondMoment / movingVar` representation of `movingMaxVarRatio`. -/
theorem movingMaxVarRatio_eq_fold_div (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) (n : ℕ) :
    movingMaxVarRatio X P p n = (Finset.Ioc (p n) (p n + n)).fold max 0 fun k ↦
      termSecondMoment X P k / movingVar X P p n := by
  rw [movingMaxVarRatio_def]; congr 1; ext k
  rw [div_pow, Real.sq_sqrt (termSecondMoment_nonneg X P k), sq_movingStdDev]

/-- At `n = 0`, `movingMaxVarRatio` vanishes. -/
@[simp, grind =] theorem movingMaxVarRatio_zero (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) :
    movingMaxVarRatio X P p 0 = 0 := by simp [movingMaxVarRatio]

/-- Moving Lindeberg ratio `(s'_n)^{-2} ∑_{k = p(n) + 1}^{p(n) + n} ∫_{|X_k| ≥ ε s'_n} X_k^2 dP`. -/
def movingLindebergRatio (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) (ε : ℝ) (n : ℕ) : ℝ :=
  (movingVar X P p n)⁻¹ * ∑ k ∈ Finset.Ioc (p n) (p n + n),
    ∫ ω in {ω | ε * movingStdDev X P p n ≤ |X k ω|}, (X k ω) ^ 2 ∂P

/-- Definitional expansion of `movingLindebergRatio`. -/
theorem movingLindebergRatio_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) (ε : ℝ) (n : ℕ) :
    movingLindebergRatio X P p ε n = (movingVar X P p n)⁻¹ * ∑ k ∈ Finset.Ioc (p n) (p n + n),
      ∫ ω in {ω | ε * movingStdDev X P p n ≤ |X k ω|}, (X k ω) ^ 2 ∂P := rfl

/-- `movingLindebergRatio` is nonnegative. -/
theorem movingLindebergRatio_nonneg (X : ℕ → Ω → ℝ) (P : Measure Ω) (p : ℕ → ℕ) (ε : ℝ) (n : ℕ) :
    0 ≤ movingLindebergRatio X P p ε n :=
  mul_nonneg (inv_nonneg.mpr (movingVar_nonneg X P p n))
    (Finset.sum_nonneg fun k _ ↦ setIntegral_nonneg_of_ae
      (Eventually.of_forall fun ω ↦ sq_nonneg (X k ω)))

/-- At `n = 0`, `movingLindebergRatio` vanishes. -/
@[simp, grind =] theorem movingLindebergRatio_zero (X : ℕ → Ω → ℝ) (P : Measure Ω)
    (p : ℕ → ℕ) (ε : ℝ) : movingLindebergRatio X P p ε 0 = 0 := by simp [movingLindebergRatio]

/-- Pushforward-law representation of `∫_{|X_k| ≥ c} X_k^2 dP`. -/
theorem setIntegral_sq_abs_ge_eq_map {X : ℕ → Ω → ℝ} {P : Measure Ω} {k : ℕ}
    (hXk : AEMeasurable (X k) P) (c : ℝ) :
    ∫ ω in {ω | c ≤ |X k ω|}, (X k ω) ^ 2 ∂P =
      ∫ x in {x : ℝ | c ≤ |x|}, x ^ 2 ∂(P.map (X k)) :=
  (setIntegral_map (isClosed_le continuous_const continuous_abs).measurableSet
    (continuous_pow 2).aestronglyMeasurable hXk).symm

/-- Pushforward-law representation of `movingLindebergRatio` via `P.map (X k)`. -/
theorem movingLindebergRatio_eq_sum_map {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hmeas : ∀ k, 1 ≤ k → AEMeasurable (X k) P) (p : ℕ → ℕ) (ε : ℝ) (n : ℕ) :
    movingLindebergRatio X P p ε n = (movingVar X P p n)⁻¹ *
      ∑ k ∈ Finset.Ioc (p n) (p n + n),
        ∫ x in {x : ℝ | ε * movingStdDev X P p n ≤ |x|}, x ^ 2 ∂(P.map (X k)) := by
  rw [movingLindebergRatio_def]; congr 1
  exact Finset.sum_congr rfl fun k hk ↦
    setIntegral_sq_abs_ge_eq_map (hmeas k (one_le_of_mem_Ioc hk)) _

/-- Full-sequence Lindeberg condition (`p = 0`): `movingLindebergRatio X P 0 ε n → 0` (`ε > 0`). -/
def IsFullLindeberg (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ ε > 0, Tendsto (movingLindebergRatio X P (fun _ ↦ 0) ε) atTop (𝓝 0)

/-- Characterization of `IsFullLindeberg`. -/
@[simp, grind =] theorem isFullLindeberg_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} :
    IsFullLindeberg X P ↔ ∀ ε > 0, Tendsto (movingLindebergRatio X P (fun _ ↦ 0) ε) atTop (𝓝 0) :=
  Iff.rfl

/-- Normalized step partial-sum process `Y_n(t) = (S_{⌊nt⌋₊} / s_n) · 1_{nt ≥ 1}`. -/
def partialSumProcess (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  if 1 ≤ (n : ℝ) * t then partialSum X ⌊(n : ℝ) * t⌋₊ ω / partialStdDev X P n else 0

/-- Definitional expansion of `partialSumProcess`. -/
theorem partialSumProcess_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) (t : ℝ) (ω : Ω) :
    partialSumProcess X P n t ω =
      if 1 ≤ (n : ℝ) * t then partialSum X ⌊(n : ℝ) * t⌋₊ ω / partialStdDev X P n else 0 := rfl

/-- The indicator `1 ≤ n * t` in `partialSumProcess` simplifies unconditionally (and in particular
for all `0 ≤ t`) because `⌊n * t⌋₊ = 0` and `partialSum X 0 = 0` whenever `n * t < 1`. -/
@[simp, grind =]
theorem partialSumProcess_eq_div (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) (t : ℝ) (ω : Ω) :
    partialSumProcess X P n t ω = partialSum X ⌊(n : ℝ) * t⌋₊ ω / partialStdDev X P n := by
  rw [partialSumProcess_def]; split_ifs with hnt
  · rfl
  · push Not at hnt; rw [Nat.floor_eq_zero.mpr hnt, partialSum_zero, zero_div]

/-- At `t = 0`, `partialSumProcess X P n 0` vanishes identically. -/
theorem partialSumProcess_zero_right (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) (ω : Ω) :
    partialSumProcess X P n 0 ω = 0 := by simp

/-- Almost everywhere measurability of `partialSumProcess X P n t`. -/
theorem aemeasurable_partialSumProcess {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hmeas : ∀ k, 1 ≤ k → AEMeasurable (X k) P) (n : ℕ) (t : ℝ) :
    AEMeasurable (partialSumProcess X P n t) P := by
  classical
  change AEMeasurable (fun ω ↦
    if 1 ≤ (n : ℝ) * t then partialSum X ⌊(n : ℝ) * t⌋₊ ω / partialStdDev X P n else 0) P
  split_ifs
  · exact (Finset.aemeasurable_fun_sum (Finset.Icc 1 ⌊(n : ℝ) * t⌋₊) fun k hk ↦
      hmeas k (Finset.mem_Icc.mp hk).1).div_const _
  · exact aemeasurable_const

/-- Asymptotic variance profile condition: `s_{⌊nt⌋₊}^2 / s_n^2 → a(t)` for every `t ∈ [0, 1]`. -/
def HasVarianceProfile (X : ℕ → Ω → ℝ) (P : Measure Ω) (a : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1,
    Tendsto (fun n : ℕ ↦ partialVar X P ⌊(n : ℝ) * t⌋₊ / partialVar X P n) atTop (𝓝 (a t))

/-- Characterization of `HasVarianceProfile`. -/
@[simp, grind =] theorem hasVarianceProfile_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} {a : ℝ → ℝ} :
    HasVarianceProfile X P a ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ partialVar X P ⌊(n : ℝ) * t⌋₊ / partialVar X P n) atTop (𝓝 (a t)) :=
  Iff.rfl

/-- Any variance profile `a` satisfying `HasVarianceProfile X P a` satisfies `a 0 = 0`. -/
theorem HasVarianceProfile.apply_zero {X : ℕ → Ω → ℝ} {P : Measure Ω} {a : ℝ → ℝ}
    (ha : HasVarianceProfile X P a) : a 0 = 0 := by
  have h0 := ha 0 ⟨le_rfl, zero_le_one⟩
  simp only [mul_zero, Nat.floor_zero, partialVar_zero, zero_div] at h0
  exact tendsto_nhds_unique h0 tendsto_const_nhds

/-- If `partialVar X P n` is eventually nonzero, any variance profile `a` satisfies `a 1 = 1`. -/
theorem HasVarianceProfile.apply_one {X : ℕ → Ω → ℝ} {P : Measure Ω} {a : ℝ → ℝ}
    (ha : HasVarianceProfile X P a) (hpos : ∀ᶠ n in atTop, partialVar X P n ≠ 0) : a 1 = 1 := by
  have h1 := ha 1 ⟨zero_le_one, le_rfl⟩
  have heq : (fun n : ℕ ↦ partialVar X P ⌊(n : ℝ) * 1⌋₊ / partialVar X P n) =ᶠ[atTop]
      fun _ ↦ (1 : ℝ) := by filter_upwards [hpos] with n hn; simp [div_self hn]
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' heq.symm)

/-- Under positive association and `L²` integrability on a finite measure space, any variance
profile `a` satisfying `HasVarianceProfile X P a` is nondecreasing on `[0, 1]`. -/
theorem HasVarianceProfile.monotoneOn {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {a : ℝ → ℝ} (ha : HasVarianceProfile X P a) (hL2 : IsL2Seq X P) (hassoc : IsAssociatedSeq X P) :
    MonotoneOn a (Set.Icc 0 1) := fun s hs t ht hst ↦
  le_of_tendsto_of_tendsto (ha s hs) (ha t ht) (Eventually.of_forall fun n ↦
    div_le_div_of_nonneg_right (partialVar_mono hL2 hassoc
      (Nat.floor_le_floor (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))))
      (partialVar_nonneg X P n))

end IndependentMovingQuantities

/-! ### 4. Block decompositions and associated moving CLT / full-data quantities -/

/-- Asymptotic Euclidean block decomposition of a general window length `Δ(n)`. -/
def IsWindowBlockDecomp (Δ l m r : ℕ → ℕ) : Prop :=
  (∀ᶠ n in atTop, Δ n = m n * l n + r n ∧ r n < l n) ∧
    Tendsto m atTop atTop ∧ Tendsto (fun n ↦ (l n : ℝ) / (Δ n : ℝ)) atTop (𝓝 0)

/-- Characterization of `IsWindowBlockDecomp`. -/
@[simp, grind =] theorem isWindowBlockDecomp_iff {Δ l m r : ℕ → ℕ} :
    IsWindowBlockDecomp Δ l m r ↔ (∀ᶠ n in atTop, Δ n = m n * l n + r n ∧ r n < l n) ∧
      Tendsto m atTop atTop ∧ Tendsto (fun n ↦ (l n : ℝ) / (Δ n : ℝ)) atTop (𝓝 0) := Iff.rfl

/-- Under `IsWindowBlockDecomp`, `l n` is eventually positive. -/
theorem IsWindowBlockDecomp.eventually_l_pos {Δ l m r : ℕ → ℕ}
    (h : IsWindowBlockDecomp Δ l m r) : ∀ᶠ n in atTop, 0 < l n :=
  h.1.mono fun _ hn ↦ Nat.zero_lt_of_lt hn.2

/-- Under `IsWindowBlockDecomp`, eventually `m n * l n ≤ Δ n` and `Δ n - m n * l n = r n`. -/
theorem IsWindowBlockDecomp.eventually_mul_le_and_sub {Δ l m r : ℕ → ℕ}
    (h : IsWindowBlockDecomp Δ l m r) :
    ∀ᶠ n in atTop, m n * l n ≤ Δ n ∧ Δ n - m n * l n = r n :=
  h.1.mono fun _ hn ↦ ⟨by omega, by omega⟩

/-- Euclidean block decomposition of row length `n` (`n ≥ 1`). -/
def IsBlockDecomp (l m r : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → n = m n * l n + r n ∧ r n < l n) ∧
    Tendsto m atTop atTop ∧ Tendsto (fun n ↦ (l n : ℝ) / (n : ℝ)) atTop (𝓝 0)

/-- Characterization of `IsBlockDecomp`. -/
@[simp, grind =] theorem isBlockDecomp_iff {l m r : ℕ → ℕ} :
    IsBlockDecomp l m r ↔ (∀ n, 1 ≤ n → n = m n * l n + r n ∧ r n < l n) ∧
      Tendsto m atTop atTop ∧ Tendsto (fun n ↦ (l n : ℝ) / (n : ℝ)) atTop (𝓝 0) := Iff.rfl

/-- Every `IsBlockDecomp l m r` induces `IsWindowBlockDecomp id l m r`. -/
theorem IsBlockDecomp.isWindowBlockDecomp {l m r : ℕ → ℕ} (h : IsBlockDecomp l m r) :
    IsWindowBlockDecomp id l m r :=
  ⟨(eventually_ge_atTop 1).mono fun n hn ↦ h.1 n hn, h.2.1, h.2.2⟩

section PointwiseBlocks

variable {Ω : Type*}

/-- The `j`-th regrouped block `∑_{h = q + (j - 1) l + 1}^{q + j l} X_h(ω)` of length `l`. -/
def regroupedBlock (X : ℕ → Ω → ℝ) (q l j : ℕ) (ω : Ω) : ℝ := shiftedSum X (q + (j - 1) * l) l ω

/-- Definitional expansion of `regroupedBlock`. -/
theorem regroupedBlock_def (X : ℕ → Ω → ℝ) (q l j : ℕ) (ω : Ω) :
    regroupedBlock X q l j ω = shiftedSum X (q + (j - 1) * l) l ω := rfl

/-- At block length `0`, `regroupedBlock` vanishes. -/
@[simp, grind =] theorem regroupedBlock_zero_length (X : ℕ → Ω → ℝ) (q j : ℕ) (ω : Ω) :
    regroupedBlock X q 0 j ω = 0 := by simp [regroupedBlock]

/-- Increment representation of `regroupedBlock X q l j` for `1 ≤ j`. -/
theorem regroupedBlock_eq_shiftedSum_sub (X : ℕ → Ω → ℝ) (q l : ℕ) {j : ℕ} (hj : 1 ≤ j) (ω : Ω) :
    regroupedBlock X q l j ω = shiftedSum X q (j * l) ω - shiftedSum X q ((j - 1) * l) ω := by
  have hle : (j - 1) * l ≤ j * l := Nat.mul_le_mul_right l (Nat.sub_le j 1)
  have hsub : j * l - (j - 1) * l = l := by rw [← Nat.sub_mul, Nat.sub_sub_self hj, one_mul]
  rw [shiftedSum_sub_shiftedSum X q hle ω, hsub, regroupedBlock_def]

/-- Summing `regroupedBlock X q l j` over `1 ≤ j ≤ m` telescopes to `shiftedSum X q (m * l)`. -/
theorem sum_regroupedBlock (X : ℕ → Ω → ℝ) (q l m : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.Icc 1 m, regroupedBlock X q l j ω = shiftedSum X q (m * l) ω := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hmem, ih, regroupedBlock_def, Nat.add_sub_cancel, add_comm,
      ← shiftedSum_add, Nat.succ_mul]

/-- Normalized block `Y_{j, l}(ω) = regroupedBlock X q l j ω / √l`. -/
def scaledBlock (X : ℕ → Ω → ℝ) (q l j : ℕ) (ω : Ω) : ℝ := regroupedBlock X q l j ω / √(l : ℝ)

/-- Definitional expansion of `scaledBlock`. -/
theorem scaledBlock_def (X : ℕ → Ω → ℝ) (q l j : ℕ) (ω : Ω) :
    scaledBlock X q l j ω = regroupedBlock X q l j ω / √(l : ℝ) := rfl

/-- At block length `0`, `scaledBlock` vanishes. -/
@[simp, grind =] theorem scaledBlock_zero_length (X : ℕ → Ω → ℝ) (q j : ℕ) (ω : Ω) :
    scaledBlock X q 0 j ω = 0 := by simp [scaledBlock]

/-- For `0 < l`, `√l * ∑_{j = 1}^m Y_{j, l}(ω) = shiftedSum X q (m * l) ω`. -/
theorem sqrt_mul_sum_scaledBlock (X : ℕ → Ω → ℝ) (q : ℕ) {l : ℕ} (hl : 0 < l) (m : ℕ) (ω : Ω) :
    √(l : ℝ) * ∑ j ∈ Finset.Icc 1 m, scaledBlock X q l j ω = shiftedSum X q (m * l) ω := by
  have hsqrt : √(l : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hl)
  simp_rw [scaledBlock_def, div_eq_mul_inv, ← Finset.sum_mul]
  rw [← mul_assoc, mul_comm √(l : ℝ), mul_assoc, mul_inv_cancel₀ hsqrt, mul_one,
    sum_regroupedBlock]

end PointwiseBlocks

section BlockVariancesAndHypotheses

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Variance `τ_{j, n}^{\prime 2} = Var(regroupedBlock X q l j)` of the `j`-th regrouped block. -/
def regroupedBlockVar (X : ℕ → Ω → ℝ) (P : Measure Ω) (q l j : ℕ) : ℝ :=
  ProbabilityTheory.variance (regroupedBlock X q l j) P

/-- Definitional expansion of `regroupedBlockVar`. -/
theorem regroupedBlockVar_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (q l j : ℕ) :
    regroupedBlockVar X P q l j = ProbabilityTheory.variance (regroupedBlock X q l j) P := rfl

/-- `regroupedBlockVar` equals `shiftedVar X P (q + (j - 1) * l) l`. -/
theorem regroupedBlockVar_eq_shiftedVar (X : ℕ → Ω → ℝ) (P : Measure Ω) (q l j : ℕ) :
    regroupedBlockVar X P q l j = shiftedVar X P (q + (j - 1) * l) l := rfl

/-- `regroupedBlockVar` is nonnegative. -/
theorem regroupedBlockVar_nonneg (X : ℕ → Ω → ℝ) (P : Measure Ω) (q l j : ℕ) :
    0 ≤ regroupedBlockVar X P q l j := variance_nonneg _ _

/-- Variance of `scaledBlock X q l j` expressed as `regroupedBlockVar X P q l j / l`. -/
theorem variance_scaledBlock (X : ℕ → Ω → ℝ) (P : Measure Ω) (q l j : ℕ) :
    ProbabilityTheory.variance (scaledBlock X q l j) P = regroupedBlockVar X P q l j / (l : ℝ) := by
  have hfn : scaledBlock X q l j = fun ω ↦ (√(l : ℝ))⁻¹ * regroupedBlock X q l j ω := by
    ext ω; rw [scaledBlock_def, div_eq_inv_mul]
  rw [hfn, variance_const_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg l), ← regroupedBlockVar_def,
    inv_mul_eq_div]

/-- Sum of block variances `τ_n^{\prime 2} = ∑_{j = 1}^m τ_{j, n}^{\prime 2}`. -/
def regroupedTotalVar (X : ℕ → Ω → ℝ) (P : Measure Ω) (q l m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, regroupedBlockVar X P q l j

/-- Definitional expansion of `regroupedTotalVar`. -/
theorem regroupedTotalVar_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (q l m : ℕ) :
    regroupedTotalVar X P q l m = ∑ j ∈ Finset.Icc 1 m, regroupedBlockVar X P q l j := rfl

/-- `regroupedTotalVar` is nonnegative. -/
theorem regroupedTotalVar_nonneg (X : ℕ → Ω → ℝ) (P : Measure Ω) (q l m : ℕ) :
    0 ≤ regroupedTotalVar X P q l m :=
  Finset.sum_nonneg fun j _ ↦ regroupedBlockVar_nonneg X P q l j

/-- Total regrouped standard deviation `τ'_n = √(regroupedTotalVar X P q l m)`. -/
def regroupedTotalStdDev (X : ℕ → Ω → ℝ) (P : Measure Ω) (q l m : ℕ) : ℝ :=
  √(regroupedTotalVar X P q l m)

/-- Definitional expansion of `regroupedTotalStdDev`. -/
theorem regroupedTotalStdDev_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (q l m : ℕ) :
    regroupedTotalStdDev X P q l m = √(regroupedTotalVar X P q l m) := rfl

/-- `regroupedTotalStdDev` is nonnegative. -/
theorem regroupedTotalStdDev_nonneg (X : ℕ → Ω → ℝ) (P : Measure Ω) (q l m : ℕ) :
    0 ≤ regroupedTotalStdDev X P q l m := Real.sqrt_nonneg _

/-- Squaring `regroupedTotalStdDev` recovers `regroupedTotalVar`. -/
@[simp, grind =] theorem sq_regroupedTotalStdDev (X : ℕ → Ω → ℝ) (P : Measure Ω) (q l m : ℕ) :
    regroupedTotalStdDev X P q l m ^ 2 = regroupedTotalVar X P q l m :=
  Real.sq_sqrt (regroupedTotalVar_nonneg X P q l m)

/-- Maximum block standard-deviation ratio `B_n = max_{1 ≤ j ≤ m} (τ'_{j, n} / τ'_n)`. -/
def maxRegroupedStdRatio (X : ℕ → Ω → ℝ) (P : Measure Ω) (q l m : ℕ) : ℝ :=
  (Finset.Icc 1 m).fold max 0 fun j ↦
    √(regroupedBlockVar X P q l j) / regroupedTotalStdDev X P q l m

/-- Definitional expansion of `maxRegroupedStdRatio`. -/
theorem maxRegroupedStdRatio_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (q l m : ℕ) :
    maxRegroupedStdRatio X P q l m = (Finset.Icc 1 m).fold max 0 fun j ↦
      √(regroupedBlockVar X P q l j) / regroupedTotalStdDev X P q l m := rfl

/-- Block-length variance negligibility on window `(q, Δ)`: `l(n) / shiftedVar → 0`. -/
def CondH0 (X : ℕ → Ω → ℝ) (P : Measure Ω) (q Δ l : ℕ → ℕ) : Prop :=
  Tendsto (fun n ↦ (l n : ℝ) / shiftedVar X P (q n) (Δ n)) atTop (𝓝 0)

/-- Definitional expansion of `CondH0`. -/
theorem condH0_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (q Δ l : ℕ → ℕ) :
    CondH0 X P q Δ l = Tendsto (fun n ↦ (l n : ℝ) / shiftedVar X P (q n) (Δ n)) atTop (𝓝 0) := rfl

/-- Characterization of `CondH0`. -/
@[simp, grind =] theorem condH0_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} {q Δ l : ℕ → ℕ} :
    CondH0 X P q Δ l ↔ Tendsto (fun n ↦ (l n : ℝ) / shiftedVar X P (q n) (Δ n)) atTop (𝓝 0) :=
  Iff.rfl

/-- Asymptotic block-variance exhaustion on window `(q, Δ)`. -/
def CondHa (X : ℕ → Ω → ℝ) (P : Measure Ω) (q Δ l m : ℕ → ℕ) : Prop :=
  Tendsto (fun n ↦ ((l n : ℝ) / shiftedVar X P (q n) (Δ n)) *
    ∑ j ∈ Finset.Icc 1 (m n), ProbabilityTheory.variance (scaledBlock X (q n) (l n) j) P)
    atTop (𝓝 1)

/-- Definitional expansion of `CondHa`. -/
theorem condHa_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (q Δ l m : ℕ → ℕ) :
    CondHa X P q Δ l m = Tendsto (fun n ↦ ((l n : ℝ) / shiftedVar X P (q n) (Δ n)) *
      ∑ j ∈ Finset.Icc 1 (m n), ProbabilityTheory.variance (scaledBlock X (q n) (l n) j) P)
      atTop (𝓝 1) := rfl

/-- Characterization of `CondHa`. -/
@[simp, grind =] theorem condHa_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} {q Δ l m : ℕ → ℕ} :
    CondHa X P q Δ l m ↔ Tendsto (fun n ↦ ((l n : ℝ) / shiftedVar X P (q n) (Δ n)) *
      ∑ j ∈ Finset.Icc 1 (m n), ProbabilityTheory.variance (scaledBlock X (q n) (l n) j) P)
      atTop (𝓝 1) := Iff.rfl

/-- When `0 < l n` eventually, `CondHa` is equivalent to `regroupedTotalVar / shiftedVar → 1`. -/
theorem condHa_iff_tendsto_regroupedTotalVar_div {X : ℕ → Ω → ℝ} {P : Measure Ω}
    {q Δ l m : ℕ → ℕ} (hl : ∀ᶠ n in atTop, 0 < l n) :
    CondHa X P q Δ l m ↔ Tendsto (fun n ↦
      regroupedTotalVar X P (q n) (l n) (m n) / shiftedVar X P (q n) (Δ n)) atTop (𝓝 1) := by
  refine tendsto_congr' ?_; filter_upwards [hl] with n hn
  have hln : (l n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp_rw [variance_scaledBlock X P (q n) (l n), ← Finset.sum_div, ← regroupedTotalVar_def]
  field_simp [hln]

/-- Under `CondHa`, `shiftedVar X P (q n) (Δ n)` is eventually strictly positive. -/
theorem CondHa.eventually_shiftedVar_pos {X : ℕ → Ω → ℝ} {P : Measure Ω}
    {q Δ l m : ℕ → ℕ} (ha : CondHa X P q Δ l m) :
    ∀ᶠ n in atTop, 0 < shiftedVar X P (q n) (Δ n) := by
  refine ((tendsto_order.mp ha).1 (1 / 2) (by norm_num)).mono fun n hn ↦ ?_
  by_contra hle; push Not at hle
  rw [le_antisymm hle (shiftedVar_nonneg X P (q n) (Δ n))] at hn; norm_num at hn

/-- Under `CondHa` and eventual positivity of `l`, `regroupedTotalVar` is eventually positive. -/
theorem CondHa.eventually_regroupedTotalVar_pos {X : ℕ → Ω → ℝ} {P : Measure Ω}
    {q Δ l m : ℕ → ℕ} (ha : CondHa X P q Δ l m) (hl : ∀ᶠ n in atTop, 0 < l n) :
    ∀ᶠ n in atTop, 0 < regroupedTotalVar X P (q n) (l n) (m n) := by
  have hdiv := (condHa_iff_tendsto_regroupedTotalVar_div hl).mp ha
  refine ((tendsto_order.mp hdiv).1 (1 / 2) (by norm_num)).mono fun n hn ↦ ?_
  by_contra hle; push Not at hle
  rw [le_antisymm hle (regroupedTotalVar_nonneg X P (q n) (l n) (m n))] at hn; norm_num at hn

/-- Residual tail-block variance negligibility on window `(q, Δ)`. -/
def CondHab (X : ℕ → Ω → ℝ) (P : Measure Ω) (q Δ l m : ℕ → ℕ) : Prop :=
  Tendsto (fun n ↦ shiftedVar X P (q n + m n * l n) (Δ n - m n * l n) / shiftedVar X P (q n) (Δ n))
    atTop (𝓝 0)

/-- Characterization of `CondHab`. -/
@[simp, grind =] theorem condHab_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} {q Δ l m : ℕ → ℕ} :
    CondHab X P q Δ l m ↔ Tendsto (fun n ↦
      shiftedVar X P (q n + m n * l n) (Δ n - m n * l n) / shiftedVar X P (q n) (Δ n))
      atTop (𝓝 0) := Iff.rfl

/-- Closed-interval remainder sum characterization of `CondHab`. -/
theorem condHab_iff_sum_Icc {X : ℕ → Ω → ℝ} {P : Measure Ω} {q Δ l m : ℕ → ℕ} :
    CondHab X P q Δ l m ↔ Tendsto (fun n ↦ (shiftedVar X P (q n) (Δ n))⁻¹ *
      ProbabilityTheory.variance
        (fun ω ↦ ∑ j ∈ Finset.Icc (q n + m n * l n + 1) (q n + Δ n), X j ω) P) atTop (𝓝 0) := by
  rw [condHab_iff]; refine tendsto_congr fun n ↦ ?_
  have hfn : shiftedSum X (q n + m n * l n) (Δ n - m n * l n) =
      fun ω ↦ ∑ j ∈ Finset.Icc (q n + m n * l n + 1) (q n + Δ n), X j ω := by
    ext ω; rw [← Nat.add_sub_add_left (q n) (Δ n) (m n * l n), shiftedSum_sub_eq_sum_Icc]
  rw [shiftedVar_def, hfn, div_eq_inv_mul]

/-- Uniform negligibility of individual block variances on window `(q, Δ)`. -/
def CondHb (X : ℕ → Ω → ℝ) (P : Measure Ω) (q Δ l m : ℕ → ℕ) : Prop :=
  Tendsto (fun n ↦ (Finset.Icc 1 (m n)).fold max 0 fun j ↦
    ((l n : ℝ) / shiftedVar X P (q n) (Δ n)) *
      ProbabilityTheory.variance (scaledBlock X (q n) (l n) j) P) atTop (𝓝 0)

/-- Characterization of `CondHb`. -/
@[simp, grind =] theorem condHb_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} {q Δ l m : ℕ → ℕ} :
    CondHb X P q Δ l m ↔ Tendsto (fun n ↦ (Finset.Icc 1 (m n)).fold max 0 fun j ↦
      ((l n : ℝ) / shiftedVar X P (q n) (Δ n)) *
        ProbabilityTheory.variance (scaledBlock X (q n) (l n) j) P) atTop (𝓝 0) := Iff.rfl

/-- When `0 < l n` eventually, `CondHb` is equivalent to
`max_j (regroupedBlockVar / shiftedVar) → 0`. -/
theorem condHb_iff_fold_regroupedBlockVar {X : ℕ → Ω → ℝ} {P : Measure Ω}
    {q Δ l m : ℕ → ℕ} (hl : ∀ᶠ n in atTop, 0 < l n) :
    CondHb X P q Δ l m ↔ Tendsto (fun n ↦ (Finset.Icc 1 (m n)).fold max 0 fun j ↦
      regroupedBlockVar X P (q n) (l n) j / shiftedVar X P (q n) (Δ n)) atTop (𝓝 0) := by
  refine tendsto_congr' ?_; filter_upwards [hl] with n hn
  have hln : (l n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  congr 1; ext j; rw [variance_scaledBlock X P (q n) (l n) j]; field_simp [hln]

/-- Regrouped-block Lyapunov condition of order `2 + δ` on window `(q, Δ)`. -/
def CondHc (X : ℕ → Ω → ℝ) (P : Measure Ω) (q Δ l m : ℕ → ℕ) (δ : ℝ) : Prop :=
  Tendsto (fun n ↦ (shiftedStdDev X P (q n) (Δ n) ^ (2 + δ))⁻¹ *
    ∑ j ∈ Finset.Icc 1 (m n), ∫ ω, |regroupedBlock X (q n) (l n) j ω| ^ (2 + δ) ∂P) atTop (𝓝 0)

/-- Characterization of `CondHc`. -/
@[simp, grind =] theorem condHc_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} {q Δ l m : ℕ → ℕ} {δ : ℝ} :
    CondHc X P q Δ l m δ ↔ Tendsto (fun n ↦ (shiftedStdDev X P (q n) (Δ n) ^ (2 + δ))⁻¹ *
      ∑ j ∈ Finset.Icc 1 (m n), ∫ ω, |regroupedBlock X (q n) (l n) j ω| ^ (2 + δ) ∂P)
      atTop (𝓝 0) := Iff.rfl

/-- Regrouped-block Lindeberg condition on window `(q, Δ)`. -/
def IsRegroupedLindeberg (X : ℕ → Ω → ℝ) (P : Measure Ω) (q Δ l m : ℕ → ℕ) : Prop :=
  ∀ ε > 0, Tendsto (fun n ↦ (shiftedVar X P (q n) (Δ n))⁻¹ * ∑ j ∈ Finset.Icc 1 (m n),
    ∫ ω in {ω | ε * regroupedTotalStdDev X P (q n) (l n) (m n) ≤
      |regroupedBlock X (q n) (l n) j ω|}, |regroupedBlock X (q n) (l n) j ω| ^ 2 ∂P) atTop (𝓝 0)

/-- Characterization of `IsRegroupedLindeberg`. -/
@[simp, grind =] theorem isRegroupedLindeberg_iff {X : ℕ → Ω → ℝ} {P : Measure Ω}
    {q Δ l m : ℕ → ℕ} :
    IsRegroupedLindeberg X P q Δ l m ↔ ∀ ε > 0,
      Tendsto (fun n ↦ (shiftedVar X P (q n) (Δ n))⁻¹ * ∑ j ∈ Finset.Icc 1 (m n),
        ∫ ω in {ω | ε * regroupedTotalStdDev X P (q n) (l n) (m n) ≤
          |regroupedBlock X (q n) (l n) j ω|},
          |regroupedBlock X (q n) (l n) j ω| ^ 2 ∂P) atTop (𝓝 0) := Iff.rfl

/-- Regrouped uniform asymptotic negligibility tail probability `U''(n)`. -/
def regroupedUANProb (X : ℕ → Ω → ℝ) (P : Measure Ω) (p l m : ℕ → ℕ) (ε : ℝ) (n : ℕ) : ℝ :=
  (Finset.Icc 1 (m n)).fold max 0 fun j ↦
    P.real {ω | ε * regroupedTotalStdDev X P (p n) (l n) (m n) ≤
      |regroupedBlock X (p n) (l n) j ω|}

/-- Definitional expansion of `regroupedUANProb`. -/
theorem regroupedUANProb_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (p l m : ℕ → ℕ) (ε : ℝ) (n : ℕ) :
    regroupedUANProb X P p l m ε n = (Finset.Icc 1 (m n)).fold max 0 fun j ↦
      P.real {ω | ε * regroupedTotalStdDev X P (p n) (l n) (m n) ≤
        |regroupedBlock X (p n) (l n) j ω|} := rfl

/-- Regrouped Chebyshev variance bound `B''_n(ε)` on `(p, l, m)`. -/
def regroupedVarBound (X : ℕ → Ω → ℝ) (P : Measure Ω) (p l m : ℕ → ℕ) (ε : ℝ) (n : ℕ) : ℝ :=
  (ε ^ 2 * regroupedTotalVar X P (p n) (l n) (m n))⁻¹ *
    (Finset.Icc 1 (m n)).fold max 0 fun j ↦ regroupedBlockVar X P (p n) (l n) j

/-- Definitional expansion of `regroupedVarBound`. -/
theorem regroupedVarBound_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (p l m : ℕ → ℕ) (ε : ℝ) (n : ℕ) :
    regroupedVarBound X P p l m ε n = (ε ^ 2 * regroupedTotalVar X P (p n) (l n) (m n))⁻¹ *
      (Finset.Icc 1 (m n)).fold max 0 fun j ↦ regroupedBlockVar X P (p n) (l n) j := rfl

/-- Unregrouped variance negligibility bound `(l(n)^2 / (ε^2 s_n^{\prime 2})) * max E[X_j^2]`. -/
def simpleVarBound (X : ℕ → Ω → ℝ) (P : Measure Ω) (p l : ℕ → ℕ) (ε : ℝ) (n : ℕ) : ℝ :=
  ((l n : ℝ) ^ 2 / (ε ^ 2 * movingVar X P p n)) *
    (Finset.Ioc (p n) (p n + n)).fold max 0 fun j ↦ termSecondMoment X P j

/-- Definitional expansion of `simpleVarBound`. -/
theorem simpleVarBound_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (p l : ℕ → ℕ) (ε : ℝ) (n : ℕ) :
    simpleVarBound X P p l ε n = ((l n : ℝ) ^ 2 / (ε ^ 2 * movingVar X P p n)) *
      (Finset.Ioc (p n) (p n + n)).fold max 0 fun j ↦ termSecondMoment X P j := rfl

/-- Regrouped Lyapunov ratio `(τ'_n)^{-(2 + δ)} ∑_{j = 1}^{m(n)} ∫ |T_{j, n}|^{2 + δ} dP`. -/
def regroupedLyapunovRatio (X : ℕ → Ω → ℝ) (P : Measure Ω) (p l m : ℕ → ℕ)
    (δ : ℝ) (n : ℕ) : ℝ :=
  (regroupedTotalStdDev X P (p n) (l n) (m n) ^ (2 + δ))⁻¹ *
    ∑ j ∈ Finset.Icc 1 (m n), ∫ ω, |regroupedBlock X (p n) (l n) j ω| ^ (2 + δ) ∂P

/-- Definitional expansion of `regroupedLyapunovRatio`. -/
theorem regroupedLyapunovRatio_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (p l m : ℕ → ℕ)
    (δ : ℝ) (n : ℕ) :
    regroupedLyapunovRatio X P p l m δ n =
      (regroupedTotalStdDev X P (p n) (l n) (m n) ^ (2 + δ))⁻¹ *
        ∑ j ∈ Finset.Icc 1 (m n), ∫ ω, |regroupedBlock X (p n) (l n) j ω| ^ (2 + δ) ∂P := rfl

/-- Unregrouped associated Lyapunov ratio `(l(n)^{1 + δ} / s'_n^{2 + δ}) ∑ ∫ |X_j|^{2 + δ} dP`. -/
def simpleAssocLyapunovRatio (X : ℕ → Ω → ℝ) (P : Measure Ω) (p l : ℕ → ℕ)
    (δ : ℝ) (n : ℕ) : ℝ :=
  ((l n : ℝ) ^ (1 + δ) / movingStdDev X P p n ^ (2 + δ)) *
    ∑ j ∈ Finset.Ioc (p n) (p n + n), ∫ ω, |X j ω| ^ (2 + δ) ∂P

/-- Definitional expansion of `simpleAssocLyapunovRatio`. -/
theorem simpleAssocLyapunovRatio_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (p l : ℕ → ℕ)
    (δ : ℝ) (n : ℕ) :
    simpleAssocLyapunovRatio X P p l δ n = ((l n : ℝ) ^ (1 + δ) / movingStdDev X P p n ^ (2 + δ)) *
      ∑ j ∈ Finset.Ioc (p n) (p n + n), ∫ ω, |X j ω| ^ (2 + δ) ∂P := rfl

/-- `simpleAssocLyapunovRatio` equals `l(n)^{1 + δ} * movingLyapunovRatio`. -/
theorem simpleAssocLyapunovRatio_eq_mul_movingLyapunovRatio (X : ℕ → Ω → ℝ) (P : Measure Ω)
    (p l : ℕ → ℕ) (δ : ℝ) (n : ℕ) :
    simpleAssocLyapunovRatio X P p l δ n =
      (l n : ℝ) ^ (1 + δ) * movingLyapunovRatio X P p δ n := by
  rw [simpleAssocLyapunovRatio_def, movingLyapunovRatio_def, div_eq_mul_inv, mul_assoc]

/-- Regrouped Lindeberg ratio `L''_n(ε)` on `(p, l, m)`. -/
def regroupedLindebergRatio (X : ℕ → Ω → ℝ) (P : Measure Ω) (p l m : ℕ → ℕ)
    (ε : ℝ) (n : ℕ) : ℝ :=
  (regroupedTotalVar X P (p n) (l n) (m n))⁻¹ * ∑ j ∈ Finset.Icc 1 (m n),
    ∫ ω in {ω | ε * regroupedTotalStdDev X P (p n) (l n) (m n) ≤
      |regroupedBlock X (p n) (l n) j ω|}, |regroupedBlock X (p n) (l n) j ω| ^ 2 ∂P

/-- Definitional expansion of `regroupedLindebergRatio`. -/
theorem regroupedLindebergRatio_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (p l m : ℕ → ℕ)
    (ε : ℝ) (n : ℕ) :
    regroupedLindebergRatio X P p l m ε n =
      (regroupedTotalVar X P (p n) (l n) (m n))⁻¹ * ∑ j ∈ Finset.Icc 1 (m n),
        ∫ ω in {ω | ε * regroupedTotalStdDev X P (p n) (l n) (m n) ≤
          |regroupedBlock X (p n) (l n) j ω|}, |regroupedBlock X (p n) (l n) j ω| ^ 2 ∂P := rfl

/-- Unregrouped associated Lindeberg ratio with strict threshold `|X_j| > ε s'_n`. -/
def simpleAssocLindebergRatio (X : ℕ → Ω → ℝ) (P : Measure Ω) (p l : ℕ → ℕ)
    (ε : ℝ) (n : ℕ) : ℝ :=
  ((l n : ℝ) ^ 2 / movingVar X P p n) * ∑ j ∈ Finset.Ioc (p n) (p n + n),
    ∫ ω in {ω | ε * movingStdDev X P p n < |X j ω|}, (X j ω) ^ 2 ∂P

/-- Definitional expansion of `simpleAssocLindebergRatio`. -/
theorem simpleAssocLindebergRatio_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (p l : ℕ → ℕ)
    (ε : ℝ) (n : ℕ) :
    simpleAssocLindebergRatio X P p l ε n =
      ((l n : ℝ) ^ 2 / movingVar X P p n) * ∑ j ∈ Finset.Ioc (p n) (p n + n),
        ∫ ω in {ω | ε * movingStdDev X P p n < |X j ω|}, (X j ω) ^ 2 ∂P := rfl

end BlockVariancesAndHypotheses

/-! ### 5. Non-stationary associated variance profiles and Wiener FDD convergence -/

/-- Any two real pre-Brownian motions induce identical finite-dimensional pushforward laws along
any tuple of nonnegative times `τ : Fin k → ℝ≥0`. -/
theorem map_pi_eq_of_isPreBrownianReal
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {W₁ : ℝ≥0 → Ω₁ → ℝ} {W₂ : ℝ≥0 → Ω₂ → ℝ}
    (hW₁ : ProbabilityTheory.IsPreBrownianReal W₁ P₁)
    (hW₂ : ProbabilityTheory.IsPreBrownianReal W₂ P₂) {k : ℕ} (τ : Fin k → ℝ≥0) :
    P₁.map (fun ω₁ (j : Fin k) ↦ W₁ (τ j) ω₁) = P₂.map (fun ω₂ (j : Fin k) ↦ W₂ (τ j) ω₂) := by
  let I : Finset ℝ≥0 := Finset.univ.image τ
  let π : (I → ℝ) → (Fin k → ℝ) :=
    fun x j ↦ x ⟨τ j, Finset.mem_image_of_mem τ (Finset.mem_univ j)⟩
  have hπ : Measurable π := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
  have h1 : (fun ω₁ (j : Fin k) ↦ W₁ (τ j) ω₁) = π ∘ fun ω₁ ↦ I.restrict (W₁ · ω₁) := rfl
  have h2 : (fun ω₂ (j : Fin k) ↦ W₂ (τ j) ω₂) = π ∘ fun ω₂ ↦ I.restrict (W₂ · ω₂) := rfl
  rw [h1, h2,
    ← AEMeasurable.map_map_of_aemeasurable hπ.aemeasurable (hW₁.hasLaw I).aemeasurable,
    (hW₁.hasLaw I).map_eq,
    ← AEMeasurable.map_map_of_aemeasurable hπ.aemeasurable (hW₂.hasLaw I).aemeasurable,
    (hW₂.hasLaw I).map_eq]

section NonStationaryInvariance

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Repaired two-interval asymptotic variance profile condition: `a` is measurable with `a 0 = 0`,
and for all `0 ≤ s₁ < s₂ ≤ t₁ < t₂ ≤ 1`, the normalized variance of the sum of increments over
`(⌊n s₁⌋₊, ⌊n s₂⌋₊]` and `(⌊n t₁⌋₊, ⌊n t₂⌋₊]` converges to `(a s₂ - a s₁) + (a t₂ - a t₁)`. -/
def HasTwoIntervalVarProfile (X : ℕ → Ω → ℝ) (P : Measure Ω) (a : ℝ → ℝ) : Prop :=
  Measurable a ∧ a 0 = 0 ∧ ∀ ⦃s₁ s₂ t₁ t₂ : ℝ⦄, 0 ≤ s₁ → s₁ < s₂ → s₂ ≤ t₁ → t₁ < t₂ → t₂ ≤ 1 →
    Tendsto (fun n : ℕ ↦ ProbabilityTheory.variance
      (fun ω ↦ shiftedSum X ⌊(n : ℝ) * s₁⌋₊ (⌊(n : ℝ) * s₂⌋₊ - ⌊(n : ℝ) * s₁⌋₊) ω +
        shiftedSum X ⌊(n : ℝ) * t₁⌋₊ (⌊(n : ℝ) * t₂⌋₊ - ⌊(n : ℝ) * t₁⌋₊) ω) P / partialVar X P n)
      atTop (𝓝 ((a s₂ - a s₁) + (a t₂ - a t₁)))

/-- Characterization of `HasTwoIntervalVarProfile`. -/
@[simp, grind =] theorem hasTwoIntervalVarProfile_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} {a : ℝ → ℝ} :
    HasTwoIntervalVarProfile X P a ↔ Measurable a ∧ a 0 = 0 ∧
      ∀ ⦃s₁ s₂ t₁ t₂ : ℝ⦄, 0 ≤ s₁ → s₁ < s₂ → s₂ ≤ t₁ → t₁ < t₂ → t₂ ≤ 1 →
        Tendsto (fun n : ℕ ↦ ProbabilityTheory.variance
          (fun ω ↦ shiftedSum X ⌊(n : ℝ) * s₁⌋₊ (⌊(n : ℝ) * s₂⌋₊ - ⌊(n : ℝ) * s₁⌋₊) ω +
            shiftedSum X ⌊(n : ℝ) * t₁⌋₊ (⌊(n : ℝ) * t₂⌋₊ - ⌊(n : ℝ) * t₁⌋₊) ω) P /
          partialVar X P n) atTop (𝓝 ((a s₂ - a s₁) + (a t₂ - a t₁))) := Iff.rfl

/-- Literal two-interval variance profile condition with strict `0 < s₁` and without `a 0 = 0`. -/
def HasLiteralTwoIntervalVarProfile (X : ℕ → Ω → ℝ) (P : Measure Ω) (a : ℝ → ℝ) : Prop :=
  Measurable a ∧ ∀ ⦃s₁ s₂ t₁ t₂ : ℝ⦄, 0 < s₁ → s₁ < s₂ → s₂ ≤ t₁ → t₁ < t₂ → t₂ ≤ 1 →
    Tendsto (fun n : ℕ ↦ ProbabilityTheory.variance
      (fun ω ↦ shiftedSum X ⌊(n : ℝ) * s₁⌋₊ (⌊(n : ℝ) * s₂⌋₊ - ⌊(n : ℝ) * s₁⌋₊) ω +
        shiftedSum X ⌊(n : ℝ) * t₁⌋₊ (⌊(n : ℝ) * t₂⌋₊ - ⌊(n : ℝ) * t₁⌋₊) ω) P / partialVar X P n)
      atTop (𝓝 ((a s₂ - a s₁) + (a t₂ - a t₁)))

/-- Characterization of `HasLiteralTwoIntervalVarProfile`. -/
@[simp, grind =] theorem hasLiteralTwoIntervalVarProfile_iff {X : ℕ → Ω → ℝ} {P : Measure Ω}
    {a : ℝ → ℝ} :
    HasLiteralTwoIntervalVarProfile X P a ↔ Measurable a ∧
      ∀ ⦃s₁ s₂ t₁ t₂ : ℝ⦄, 0 < s₁ → s₁ < s₂ → s₂ ≤ t₁ → t₁ < t₂ → t₂ ≤ 1 →
        Tendsto (fun n : ℕ ↦ ProbabilityTheory.variance
          (fun ω ↦ shiftedSum X ⌊(n : ℝ) * s₁⌋₊ (⌊(n : ℝ) * s₂⌋₊ - ⌊(n : ℝ) * s₁⌋₊) ω +
            shiftedSum X ⌊(n : ℝ) * t₁⌋₊ (⌊(n : ℝ) * t₂⌋₊ - ⌊(n : ℝ) * t₁⌋₊) ω) P /
          partialVar X P n) atTop (𝓝 ((a s₂ - a s₁) + (a t₂ - a t₁))) := Iff.rfl

/-- `HasTwoIntervalVarProfile` implies `HasLiteralTwoIntervalVarProfile`. -/
theorem HasTwoIntervalVarProfile.hasLiteralTwoIntervalVarProfile
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {a : ℝ → ℝ} (ha : HasTwoIntervalVarProfile X P a) :
    HasLiteralTwoIntervalVarProfile X P a := ⟨ha.1, fun _ _ _ _ hs₁ ↦ ha.2.2 hs₁.le⟩

/-- Choosing `s₂ = t₁ = (s + t) / 2` in `HasTwoIntervalVarProfile` yields single-interval variance
convergence `shiftedVar X P ⌊n s⌋₊ (⌊n t⌋₊ - ⌊n s⌋₊) / partialVar X P n → a t - a s`. -/
theorem HasTwoIntervalVarProfile.tendsto_shiftedVar_div
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {a : ℝ → ℝ} (ha : HasTwoIntervalVarProfile X P a)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Tendsto (fun n : ℕ ↦
      shiftedVar X P ⌊(n : ℝ) * s⌋₊ (⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊) / partialVar X P n)
      atTop (𝓝 (a t - a s)) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp [sub_self, shiftedVar_zero]
  · let u : ℝ := (s + t) / 2
    have hsu : s < u := by dsimp [u]; linarith
    have hut : u < t := by dsimp [u]; linarith
    have hlim := ha.2.2 hs hsu le_rfl hut ht
    have htarget : (a u - a s) + (a t - a u) = a t - a s := by ring
    rw [htarget] at hlim
    refine hlim.congr fun n ↦ ?_
    have hfn : (fun ω ↦ shiftedSum X ⌊(n : ℝ) * s⌋₊ (⌊(n : ℝ) * u⌋₊ - ⌊(n : ℝ) * s⌋₊) ω +
        shiftedSum X ⌊(n : ℝ) * u⌋₊ (⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * u⌋₊) ω) =
        shiftedSum X ⌊(n : ℝ) * s⌋₊ (⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊) := by
      ext ω
      have h1 : ⌊(n : ℝ) * s⌋₊ ≤ ⌊(n : ℝ) * u⌋₊ :=
        Nat.floor_le_floor (mul_le_mul_of_nonneg_left hsu.le (Nat.cast_nonneg n))
      have h2 : ⌊(n : ℝ) * u⌋₊ ≤ ⌊(n : ℝ) * t⌋₊ :=
        Nat.floor_le_floor (mul_le_mul_of_nonneg_left hut.le (Nat.cast_nonneg n))
      have hadd := shiftedSum_add X ⌊(n : ℝ) * s⌋₊
        (⌊(n : ℝ) * u⌋₊ - ⌊(n : ℝ) * s⌋₊) (⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * u⌋₊) ω
      have hlen : (⌊(n : ℝ) * u⌋₊ - ⌊(n : ℝ) * s⌋₊) + (⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * u⌋₊) =
          ⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊ := by omega
      rw [hlen, Nat.add_sub_of_le h1] at hadd; exact hadd.symm
    rw [hfn, ← shiftedVar_def]

/-- `HasTwoIntervalVarProfile X P a` implies `HasVarianceProfile X P a`. -/
theorem HasTwoIntervalVarProfile.hasVarianceProfile
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {a : ℝ → ℝ} (ha : HasTwoIntervalVarProfile X P a) :
    HasVarianceProfile X P a := fun t ht ↦ by
  have h := ha.tendsto_shiftedVar_div le_rfl ht.1 ht.2
  rw [ha.2.1, sub_zero] at h
  exact h.congr fun n ↦ by simp [partialVar_eq_shiftedVar_zero]

/-- Finite-dimensional distributional convergence of `Y n` on `[0, 1]` to a time-changed Wiener
process `t ↦ W (Real.toNNReal (a t))`. -/
def TendstoFDDTimeChangedWiener (Y : ℕ → ℝ → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (a : ℝ → ℝ) : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (W : ℝ≥0 → Ω' → ℝ), ProbabilityTheory.IsBrownianReal W P' →
      ∀ (k : ℕ) (t : Fin k → ℝ), (∀ j, t j ∈ Set.Icc 0 1) →
        MeasureTheory.TendstoInDistribution
          (fun n ω (j : Fin k) ↦ Y n (t j) ω) atTop
          (fun ω' (j : Fin k) ↦ W (Real.toNNReal (a (t j))) ω') (fun _ ↦ P) P'

/-- Definitional expansion of `TendstoFDDTimeChangedWiener`. -/
theorem tendstoFDDTimeChangedWiener_def (Y : ℕ → ℝ → Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (a : ℝ → ℝ) :
    TendstoFDDTimeChangedWiener Y P a =
      ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (W : ℝ≥0 → Ω' → ℝ), ProbabilityTheory.IsBrownianReal W P' →
          ∀ (k : ℕ) (t : Fin k → ℝ), (∀ j, t j ∈ Set.Icc 0 1) →
            MeasureTheory.TendstoInDistribution
              (fun n ω (j : Fin k) ↦ Y n (t j) ω) atTop
              (fun ω' (j : Fin k) ↦ W (Real.toNNReal (a (t j))) ω') (fun _ ↦ P) P' := rfl

/-- Universe-polymorphic elimination of `TendstoFDDTimeChangedWiener` to any real pre-Brownian
motion `W` on an arbitrary probability space `(Ω', P')` in any universe. -/
theorem TendstoFDDTimeChangedWiener.tendstoInDistribution
    {Y : ℕ → ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {a : ℝ → ℝ}
    (h : TendstoFDDTimeChangedWiener Y P a)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {W : ℝ≥0 → Ω' → ℝ} (hW : ProbabilityTheory.IsPreBrownianReal W P')
    (k : ℕ) (t : Fin k → ℝ) (ht : ∀ j, t j ∈ Set.Icc 0 1) :
    MeasureTheory.TendstoInDistribution
      (fun n ω (j : Fin k) ↦ Y n (t j) ω) atTop
      (fun ω' (j : Fin k) ↦ W (Real.toNNReal (a (t j))) ω') (fun _ ↦ P) P' := by
  have h₀ := h ProbabilityTheory.stdWienerInfinitePi ProbabilityTheory.gluedWienerProcess
    ProbabilityTheory.isBrownianReal_gluedWienerProcess k t ht
  have hlim : (⟨ProbabilityTheory.stdWienerInfinitePi.map
        (fun ω₀ (j : Fin k) ↦ ProbabilityTheory.gluedWienerProcess (Real.toNNReal (a (t j))) ω₀),
        inferInstance⟩ : ProbabilityMeasure (Fin k → ℝ)) =
      ⟨P'.map (fun ω' (j : Fin k) ↦ W (Real.toNNReal (a (t j))) ω'), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (map_pi_eq_of_isPreBrownianReal
      ProbabilityTheory.isPreBrownianReal_gluedWienerProcess hW (fun j ↦ Real.toNNReal (a (t j))))
  exact ⟨h₀.forall_aemeasurable, aemeasurable_pi_iff.mpr fun _ ↦ hW.aemeasurable _,
    by simpa only [hlim] using h₀.tendsto⟩

/-- Universe-polymorphic elimination of `TendstoFDDTimeChangedWiener` to any real Brownian motion
`W` on `(Ω', P')`. -/
theorem TendstoFDDTimeChangedWiener.tendstoInDistribution_of_isBrownianReal
    {Y : ℕ → ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {a : ℝ → ℝ}
    (h : TendstoFDDTimeChangedWiener Y P a)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {W : ℝ≥0 → Ω' → ℝ} (hW : ProbabilityTheory.IsBrownianReal W P')
    (k : ℕ) (t : Fin k → ℝ) (ht : ∀ j, t j ∈ Set.Icc 0 1) :
    MeasureTheory.TendstoInDistribution
      (fun n ω (j : Fin k) ↦ Y n (t j) ω) atTop
      (fun ω' (j : Fin k) ↦ W (Real.toNNReal (a (t j))) ω') (fun _ ↦ P) P' :=
  h.tendstoInDistribution P' hW.toIsPreBrownianReal k t ht

/-- Introducing `TendstoFDDTimeChangedWiener` from finite-dimensional convergence to a single
pre-Brownian motion `W₀` on `(Ω₀, P₀)`. -/
theorem tendstoFDDTimeChangedWiener_of_isPreBrownianReal
    {Y : ℕ → ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {a : ℝ → ℝ}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {W₀ : ℝ≥0 → Ω₀ → ℝ} (hW₀ : ProbabilityTheory.IsPreBrownianReal W₀ P₀)
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ), (∀ j, t j ∈ Set.Icc 0 1) →
      MeasureTheory.TendstoInDistribution
        (fun n ω (j : Fin k) ↦ Y n (t j) ω) atTop
        (fun ω₀ (j : Fin k) ↦ W₀ (Real.toNNReal (a (t j))) ω₀) (fun _ ↦ P) P₀) :
    TendstoFDDTimeChangedWiener Y P a := by
  intro Ω' _ P' _ W hW k t ht
  have h₀ := hfdd k t ht
  have hlim : (⟨P₀.map (fun ω₀ (j : Fin k) ↦ W₀ (Real.toNNReal (a (t j))) ω₀),
        inferInstance⟩ : ProbabilityMeasure (Fin k → ℝ)) =
      ⟨P'.map (fun ω' (j : Fin k) ↦ W (Real.toNNReal (a (t j))) ω'), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (map_pi_eq_of_isPreBrownianReal hW₀
      hW.toIsPreBrownianReal (fun j ↦ Real.toNNReal (a (t j))))
  exact ⟨h₀.forall_aemeasurable,
    aemeasurable_pi_iff.mpr fun _ ↦ hW.toIsPreBrownianReal.aemeasurable _,
    by simpa only [hlim] using h₀.tendsto⟩

/-- Elimination of `TendstoFDDTimeChangedWiener` along `J.restrict` for any finite subset
`J : Finset unitInterval` and any pre-Brownian motion `W` on `(Ω', P')`. -/
theorem TendstoFDDTimeChangedWiener.tendstoInDistribution_restrict
    {Y : ℕ → ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {a : ℝ → ℝ}
    (h : TendstoFDDTimeChangedWiener Y P a)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {W : ℝ≥0 → Ω' → ℝ} (hW : ProbabilityTheory.IsPreBrownianReal W P')
    (J : Finset unitInterval) :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ J.restrict (fun u : unitInterval ↦ Y n (u : ℝ) ω)) atTop
      (fun ω' ↦ J.restrict (fun u : unitInterval ↦ W (Real.toNNReal (a (u : ℝ))) ω'))
      (fun _ ↦ P) P' := by
  let k : ℕ := Fintype.card J
  let e : Fin k ≃ J := (Fintype.equivFin J).symm
  let t : Fin k → ℝ := fun j ↦ ((e j : J) : ℝ)
  let g : (Fin k → ℝ) → (J → ℝ) := fun x u ↦ x (e.symm u)
  have hcomp := (h.tendstoInDistribution P' hW k t fun j ↦ (e j).1.2).continuous_comp
    (continuous_pi fun u ↦ continuous_apply (e.symm u) : Continuous g)
  have hseq : (fun n ↦ g ∘ fun ω (j : Fin k) ↦ Y n (t j) ω) =
      fun n ω ↦ J.restrict (fun u : unitInterval ↦ Y n (u : ℝ) ω) := by ext n ω u; simp [g, t]
  have hlim : (g ∘ fun ω' (j : Fin k) ↦ W (Real.toNNReal (a (t j))) ω') =
      fun ω' ↦ J.restrict (fun u : unitInterval ↦ W (Real.toNNReal (a (u : ℝ))) ω') := by
    ext ω' u; simp [g, t]
  rwa [hseq, hlim] at hcomp

/-- Equivalence between `TendstoFDDTimeChangedWiener` on arbitrary tuples `t : Fin k → ℝ` in
`[0, 1]` and convergence in distribution along `J.restrict` for all `J : Finset unitInterval`. -/
theorem tendstoFDDTimeChangedWiener_iff_finset_restrict
    {Y : ℕ → ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {a : ℝ → ℝ} :
    TendstoFDDTimeChangedWiener Y P a ↔
      ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (W : ℝ≥0 → Ω' → ℝ), ProbabilityTheory.IsBrownianReal W P' →
          ∀ J : Finset unitInterval,
            MeasureTheory.TendstoInDistribution
              (fun n ω ↦ J.restrict (fun u : unitInterval ↦ Y n (u : ℝ) ω)) atTop
              (fun ω' ↦ J.restrict (fun u : unitInterval ↦ W (Real.toNNReal (a (u : ℝ))) ω'))
              (fun _ ↦ P) P' := by
  refine ⟨fun h Ω' _ P' _ W hW J ↦ h.tendstoInDistribution_restrict P' hW.toIsPreBrownianReal J,
    fun h Ω' _ P' _ W hW k t ht ↦ ?_⟩
  let t' : Fin k → unitInterval := fun j ↦ ⟨t j, ht j⟩
  let J : Finset unitInterval := Finset.univ.image t'
  exact (h P' W hW J).continuous_comp (continuous_pi fun j ↦
    continuous_apply ⟨t' j, Finset.mem_image_of_mem t' (Finset.mem_univ j)⟩)

/-- Reduction of `TendstoFDDTimeChangedWiener` to strictly increasing positive grids
`s : Fin m → ℝ` in `(0, 1]` when `Y n 0 = 0` almost everywhere and `a 0 ≤ 0`. -/
theorem tendstoFDDTimeChangedWiener_of_strictMono_Ioc
    {Y : ℕ → ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {a : ℝ → ℝ}
    (ha0 : a 0 ≤ 0) (hY0 : ∀ n, Y n 0 =ᵐ[P] 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {W₀ : ℝ≥0 → Ω₀ → ℝ} (hW₀ : ProbabilityTheory.IsPreBrownianReal W₀ P₀)
    (hstrict : ∀ (m : ℕ) (s : Fin m → ℝ), StrictMono s → (∀ i, s i ∈ Set.Ioc 0 1) →
      MeasureTheory.TendstoInDistribution
        (fun n ω (i : Fin m) ↦ Y n (s i) ω) atTop
        (fun ω₀ (i : Fin m) ↦ W₀ (Real.toNNReal (a (s i))) ω₀) (fun _ ↦ P) P₀) :
    TendstoFDDTimeChangedWiener Y P a := by
  classical
  refine tendstoFDDTimeChangedWiener_of_isPreBrownianReal P₀ hW₀ fun k t ht ↦ ?_
  let S : Finset ℝ := (Finset.univ.image t).erase 0
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let s : Fin S.card → ℝ := fun i ↦ (e i : ℝ)
  have hs_mono : StrictMono s := fun _ _ hij ↦ e.strictMono hij
  have hs_mem : ∀ i, s i ∈ Set.Ioc 0 1 := fun i ↦ by
    obtain ⟨hne, j, _, hj_eq⟩ := (Finset.mem_erase.mp (e i).2).imp_right Finset.mem_image.mp
    dsimp only [s]; rw [← hj_eq]
    exact ⟨lt_of_le_of_ne (ht j).1 fun h0 ↦ hne (hj_eq ▸ h0.symm), (ht j).2⟩
  let Φ : (Fin S.card → ℝ) → (Fin k → ℝ) := fun x j ↦
    if h0 : t j = 0 then 0
    else x (e.symm ⟨t j, Finset.mem_erase.mpr ⟨h0, Finset.mem_image_of_mem t (Finset.mem_univ j)⟩⟩)
  have hΦ : Continuous Φ := continuous_pi fun j ↦ by
    dsimp only [Φ]; split_ifs; exacts [continuous_const, continuous_apply _]
  refine ((hstrict S.card s hs_mono hs_mem).continuous_comp hΦ).congr (fun n ↦ ?_) ?_
  · filter_upwards [hY0 n] with ω hω0; ext j; dsimp only [Function.comp_def, Φ, s]
    split_ifs with h0; · rw [h0]; exact hω0.symm
    · simp
  · filter_upwards [hW₀.eval_zero_ae_eq_zero] with ω₀ hW0; ext j
    dsimp only [Function.comp_def, Φ, s]
    split_ifs with h0; · rw [h0, Real.toNNReal_of_nonpos ha0, hW0]
    · simp

end NonStationaryInvariance

section FoldMaxZero

/-- `Finset.fold max (0 : ℝ)` is always nonnegative. -/
theorem fold_max_zero_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f :=
  (Finset.le_fold_max 0).mpr (.inl le_rfl)

/-- Upper bound for `Finset.fold max (0 : ℝ)` from a nonnegative bound on all elements. -/
theorem fold_max_zero_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ j ∈ s, f j ≤ c) : s.fold max (0 : ℝ) f ≤ c :=
  (Finset.fold_max_le c).mpr ⟨hc, hf⟩

/-- Pointwise dominance `f j ≤ s.fold max (0 : ℝ) f` for `j ∈ s`. -/
theorem le_fold_max_zero {ι : Type*} {s : Finset ι} {f : ι → ℝ} {j : ι} (hj : j ∈ s) :
    f j ≤ s.fold max (0 : ℝ) f :=
  (Finset.le_fold_max (f j)).mpr (.inr ⟨j, hj, le_rfl⟩)

/-- Nonnegative scalar multiplication commutes with `Finset.fold max (0 : ℝ)`. -/
theorem mul_fold_max_zero {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) :
    c * s.fold max (0 : ℝ) f = s.fold max (0 : ℝ) fun j ↦ c * f j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t _ ih =>
    rw [Finset.fold_insert_idem, Finset.fold_insert_idem, ← ih, mul_max_of_nonneg _ _ hc]

/-- Squaring commutes with `Finset.fold max (0 : ℝ)` for nonnegative summands. -/
theorem fold_max_zero_sq {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ j ∈ s, 0 ≤ f j) :
    (s.fold max (0 : ℝ) fun j ↦ f j ^ 2) = (s.fold max (0 : ℝ) f) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t _ ih =>
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht : ∀ j ∈ t, 0 ≤ f j := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.fold_insert_idem, Finset.fold_insert_idem, ih ht]
    rcases le_total (f a) (t.fold max (0 : ℝ) f) with hle | hge
    · rw [max_eq_right hle, max_eq_right (pow_le_pow_left₀ ha hle 2)]
    · rw [max_eq_left hge, max_eq_left (pow_le_pow_left₀ (fold_max_zero_nonneg t f) hge 2)]

end FoldMaxZero

end Papers.arxiv_2108_10906
