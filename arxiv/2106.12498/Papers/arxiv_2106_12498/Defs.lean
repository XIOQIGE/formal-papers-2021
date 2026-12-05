module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shao-Bo Lin, Kaidong Wang, Yao Wang,
   Ding-Xuan Zhou, "Universal Consistency of Deep Convolutional Neural Networks",
   arXiv:2106.12498, https://arxiv.org/abs/2106.12498, DOI:
   https://doi.org/10.1109/tit.2022.3151753. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ConvolutionalNetwork.Basic
public import PaperLib.Probability.EmpiricalProcess.ExcessRisk
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Core Definitions for Strong Universal Consistency of Expansive DCNNs

Foundational definitions and regularity/measurability APIs for universal consistency of empirical
risk minimization on expansive deep convolutional neural networks (`EDCNN`) over
`EuclideanSpace ℝ (Fin d)`:

1. Truncated population and empirical squared-loss risk functionals (`truncSqRisk`, `truncEmpRisk`)
   with truncation-contraction and uniform $4M^2$ bounds.
2. Exact and $\delta$-approximate empirical risk minimization predicates (`IsExactERM`,
   `IsApproxERM`) and their `sInf` characterization.
3. Canonical Borel-measurable $\delta$-approximate ERM selector (`ratParams`, `approxERMParams`,
   `approxERM`) on `ConvolutionalNetwork.EDCNN.hypothesisSpace d L s` via rational parameter
   enumeration and `Nat.find`.
4. The asymptotic network/truncation growth condition (`edcnnUniversalCondition`) and strong
   universal consistency (`IsStronglyUniversallyConsistentOn`,
   `IsStronglyUniversallyConsistent`).

## Main declarations

* `Papers.arxiv_2106_12498.truncSqRisk`, `truncSqRisk_def`, `truncSqRisk_nonneg`,
  `truncSqRisk_eq_sqRisk_map`, `truncSqRisk_le_four_mul_sq`.
* `Papers.arxiv_2106_12498.truncEmpRisk`, `truncEmpRisk_def`,
  `truncEmpRisk_apply`, `truncEmpRisk_nonneg`, `truncEmpRisk_clipReal_le`,
  `truncEmpRisk_le_four_mul_sq`.
* `Papers.arxiv_2106_12498.IsExactERM`, `IsApproxERM`,
  `IsExactERM.isApproxERM`, `isApproxERM_zero_iff_isExactERM`, `isApproxERM_iff_le_sInf`.
* `Papers.arxiv_2106_12498.ratParams`,
  `iInf_empiricalSqRisk_ratParams_eq_sInf`, `approxERMParams`, `approxERM`,
  `isApproxERM_approxERM`, `continuous_approxERM`, `measurable_approxERM`,
  `measurable_approxERM_uncurry`.
* `Papers.arxiv_2106_12498.edcnnUniversalCondition`,
  `edcnnUniversalCondition_def`.
* `Papers.arxiv_2106_12498.IsStronglyUniversallyConsistentOn`,
  `IsStronglyUniversallyConsistent`, `isStronglyUniversallyConsistentOn_mono`.

## Source correspondence

Corresponds to `Universal-con-dcnn210520.tex`:
* ``, ``, ``, ``,
  `` — `ConvolutionalNetwork.expansiveConv`, `ConvolutionalNetwork.contractingConv`,
  `ConvolutionalNetwork.expansiveToeplitz`, `ConvolutionalNetwork.EDCNN.eval`.
* ``, `` — `ConvolutionalNetwork.EDCNN.hypothesisSpace`,
  `IsExactERM`, `IsApproxERM`, `ratParams`, `approxERMParams`, `approxERM`.
* `` — `IsStronglyUniversallyConsistentOn`,
  `IsStronglyUniversallyConsistent`.
* `` — `edcnnUniversalCondition`.
* Appendix A.2 — `truncSqRisk`, `truncEmpRisk`.

## Formalization Notes

* In `` (line 123) and `` (line 127), the source prints
  $v_j$ inside the summation $\sum_\ell w_{j-\ell} v_j$ instead of $v_\ell$; the canonical 1-D
  convolution `ConvolutionalNetwork.expansiveConv` uses `v ℓ`.

## Formalization conventions

* `IsStronglyUniversallyConsistent` makes explicit the compact input domain `IsCompact K` (`ρ.fst
  Kᶜ = 0`, Section 2, line 345) and unconditional second-moment bound `Integrable (fun p ↦ p.2 ^ 2)
  ρ` used in the proof of Theorem 1 (line 973).
* Exact ERM on the unregularized `EDCNN` hypothesis space need not attain its infimum or admit
  a measurable exact selector; `approxERM` realizes a Borel-measurable $\delta$-approximate ERM
  selector via `Nat.find` on a fixed rational parameter enumeration `ratParams`.
-/

@[expose] public section
noncomputable section

open ConvolutionalNetwork Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2106_12498

/-! ### 1. Truncated Population and Empirical Squared-Loss Risks -/

section TruncatedRisks

/-- Population squared-loss risk with target values clipped to $[-M, M]$ via `Real.clipReal M`. -/
def truncSqRisk {d : ℕ} (M : ℝ) (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, (f p.1 - Real.clipReal M p.2) ^ 2 ∂ρ

/-- Definitional expansion of `truncSqRisk`. -/
lemma truncSqRisk_def {d : ℕ} (M : ℝ) (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    truncSqRisk M ρ f =
      ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, (f p.1 - Real.clipReal M p.2) ^ 2 ∂ρ := rfl

/-- `truncSqRisk` is always nonnegative. -/
theorem truncSqRisk_nonneg {d : ℕ} (M : ℝ) (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ truncSqRisk M ρ f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- `truncSqRisk` vanishes under the zero measure. -/
@[simp]
theorem truncSqRisk_zero_measure {d : ℕ} (M : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    truncSqRisk M (0 : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) f = 0 := by
  simp [truncSqRisk_def]

/-- Evaluation of `truncSqRisk` at a Dirac measure for Borel-measurable `f`. -/
@[simp]
theorem truncSqRisk_dirac {d : ℕ} (M : ℝ) (p : EuclideanSpace ℝ (Fin d) × ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    truncSqRisk M (Measure.dirac p) f = (f p.1 - Real.clipReal M p.2) ^ 2 :=
  integral_dirac'
    (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (f q.1 - Real.clipReal M q.2) ^ 2) p
    (((hf.comp measurable_fst).sub
      ((Real.measurable_clipReal M).comp measurable_snd)).pow_const 2).stronglyMeasurable

/-- `truncSqRisk` depends on `f` only up to `ρ.fst`-almost everywhere equality. -/
theorem truncSqRisk_congr_fst_ae {d : ℕ} (M : ℝ) {ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (h : f =ᵐ[ρ.fst] g) :
    truncSqRisk M ρ f = truncSqRisk M ρ g :=
  integral_congr_ae
    ((ae_of_ae_map measurable_fst.aemeasurable h).mono fun _ hp ↦ by simp only [hp])

/-- For Borel-measurable `f`, `truncSqRisk M ρ f` equals `ProbabilityTheory.sqRisk` under the
target-clipped pushforward measure. -/
theorem truncSqRisk_eq_sqRisk_map {d : ℕ} (M : ℝ)
    (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) :
    truncSqRisk M ρ f =
      ProbabilityTheory.sqRisk (ρ.map fun p ↦ (p.1, Real.clipReal M p.2)) f := by
  rw [truncSqRisk_def, ProbabilityTheory.sqRisk_def]
  have hφ : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1, Real.clipReal M p.2)) :=
    measurable_fst.prodMk ((Real.measurable_clipReal M).comp measurable_snd)
  have hsm : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (f q.1 - q.2) ^ 2)
      (ρ.map fun p ↦ (p.1, Real.clipReal M p.2)) :=
    (((hf.comp measurable_fst).sub measurable_snd).pow_const 2).aestronglyMeasurable
  exact (integral_map hφ.aemeasurable hsm).symm

/-- If `ρ` is a probability measure, `0 ≤ M`, and `f` is measurable with `|f x| ≤ M` everywhere,
then `truncSqRisk M ρ f ≤ 4 * M ^ 2`. -/
theorem truncSqRisk_le_four_mul_sq {d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure ρ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hfM : ∀ x, |f x| ≤ M) :
    truncSqRisk M ρ f ≤ 4 * M ^ 2 := by
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (f p.1 - Real.clipReal M p.2) ^ 2) :=
    ((hf.comp measurable_fst).sub ((Real.measurable_clipReal M).comp measurable_snd)).pow_const 2
  have hbdd : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
      (f p.1 - Real.clipReal M p.2) ^ 2 ≤ 4 * M ^ 2 := fun p ↦ by
    have hdiff : |f p.1 - Real.clipReal M p.2| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hfM p.1, Real.abs_clipReal_le hM p.2])
    have hsq : (f p.1 - Real.clipReal M p.2) ^ 2 ≤ (2 * M) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    linarith
  have hint : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (f p.1 - Real.clipReal M p.2) ^ 2) ρ :=
    Integrable.of_bound hm.aestronglyMeasurable (4 * M ^ 2) (ae_of_all ρ fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbdd p)
  rw [truncSqRisk_def]
  exact (integral_mono hint (integrable_const (4 * M ^ 2)) hbdd).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

/-- Empirical squared-loss risk over sample `z` with target labels clipped via `Real.clipReal M`. -/
def truncEmpRisk {d m : ℕ} (M : ℝ) (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ProbabilityTheory.empiricalSqRisk (fun i ↦ ((z i).1, Real.clipReal M (z i).2)) f

/-- Definitional expansion of `truncEmpRisk`. -/
lemma truncEmpRisk_def {d m : ℕ} (M : ℝ) (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    truncEmpRisk M z f =
      ProbabilityTheory.empiricalSqRisk (fun i ↦ ((z i).1, Real.clipReal M (z i).2)) f := rfl

/-- Explicit finite-average formula for `truncEmpRisk`. -/
@[simp, grind =]
theorem truncEmpRisk_apply {d m : ℕ} (M : ℝ) (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    truncEmpRisk M z f =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (f (z i).1 - Real.clipReal M (z i).2) ^ 2 := by
  simp [truncEmpRisk_def, ProbabilityTheory.empiricalSqRisk_def,
    ProbabilityTheory.empiricalExpectation_def]

/-- `truncEmpRisk` is always nonnegative. -/
theorem truncEmpRisk_nonneg {d m : ℕ} (M : ℝ) (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ truncEmpRisk M z f :=
  ProbabilityTheory.empiricalSqRisk_nonneg _ _

/-- Clipping the predictor to `[-M, M]` never increases `truncEmpRisk M z` when `0 ≤ M`. -/
theorem truncEmpRisk_clipReal_le {d m : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    truncEmpRisk M z (fun x ↦ Real.clipReal M (f x)) ≤ truncEmpRisk M z f := by
  simp only [truncEmpRisk_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg m))
  have hterm := Real.abs_clipReal_sub_le_abs_sub (M := M) (t := f (z i).1)
    (y := Real.clipReal M (z i).2) (Real.abs_clipReal_le hM (z i).2)
  rw [← sq_abs (Real.clipReal M (f (z i).1) - Real.clipReal M (z i).2),
    ← sq_abs (f (z i).1 - Real.clipReal M (z i).2)]
  exact pow_le_pow_left₀ (abs_nonneg _) hterm 2

/-- If `0 ≤ M` and `|f x| ≤ M` everywhere, then `truncEmpRisk M z f ≤ 4 * M ^ 2`. -/
theorem truncEmpRisk_le_four_mul_sq {d m : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfM : ∀ x, |f x| ≤ M) : truncEmpRisk M z f ≤ 4 * M ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : truncEmpRisk M z f = 0 := by simp [truncEmpRisk_apply]
    rw [h0]
    positivity
  · simp only [truncEmpRisk_apply]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    calc
      (m : ℝ)⁻¹ * ∑ i : Fin m, (f (z i).1 - Real.clipReal M (z i).2) ^ 2
          ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m, 4 * M ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
              (inv_nonneg.mpr hm_pos.le)
            have hdiff : |f (z i).1 - Real.clipReal M (z i).2| ≤ 2 * M :=
              (abs_sub _ _).trans (by linarith [hfM (z i).1, Real.abs_clipReal_le hM (z i).2])
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) hdiff 2).trans_eq (by ring)
      _ = 4 * M ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hm_pos.ne']

end TruncatedRisks

/-! ### 2. Exact and Approximate Empirical Risk Minimization -/

section ERM

/-- Exact empirical risk minimizer of `ProbabilityTheory.empiricalSqRisk z` over `ℱ`. -/
def IsExactERM {α : Type*} {m : ℕ} (ℱ : Set (α → ℝ)) (z : Fin m → α × ℝ)
    (f : α → ℝ) : Prop :=
  f ∈ ℱ ∧ ∀ g ∈ ℱ, ProbabilityTheory.empiricalSqRisk z f ≤ ProbabilityTheory.empiricalSqRisk z g

/-- Definitional expansion of `IsExactERM`. -/
lemma isExactERM_def {α : Type*} {m : ℕ} (ℱ : Set (α → ℝ)) (z : Fin m → α × ℝ)
    (f : α → ℝ) :
    IsExactERM ℱ z f =
      (f ∈ ℱ ∧ ∀ g ∈ ℱ,
        ProbabilityTheory.empiricalSqRisk z f ≤ ProbabilityTheory.empiricalSqRisk z g) := rfl

/-- Characterization of `IsExactERM`. -/
@[simp, grind =]
theorem isExactERM_iff {α : Type*} {m : ℕ} {ℱ : Set (α → ℝ)} {z : Fin m → α × ℝ}
    {f : α → ℝ} :
    IsExactERM ℱ z f ↔
      f ∈ ℱ ∧ ∀ g ∈ ℱ,
        ProbabilityTheory.empiricalSqRisk z f ≤ ProbabilityTheory.empiricalSqRisk z g := Iff.rfl

/-- An exact empirical risk minimizer over `ℱ` belongs to `ℱ`. -/
theorem IsExactERM.mem {α : Type*} {m : ℕ} {ℱ : Set (α → ℝ)} {z : Fin m → α × ℝ}
    {f : α → ℝ} (h : IsExactERM ℱ z f) : f ∈ ℱ := h.1

/-- An exact empirical risk minimizer achieves empirical risk at most that of any `g ∈ ℱ`. -/
theorem IsExactERM.le {α : Type*} {m : ℕ} {ℱ : Set (α → ℝ)} {z : Fin m → α × ℝ}
    {f : α → ℝ} (h : IsExactERM ℱ z f) {g : α → ℝ} (hg : g ∈ ℱ) :
    ProbabilityTheory.empiricalSqRisk z f ≤ ProbabilityTheory.empiricalSqRisk z g := h.2 g hg

/-- `δ`-approximate empirical risk minimizer of `ProbabilityTheory.empiricalSqRisk z` over `ℱ`. -/
def IsApproxERM {α : Type*} {m : ℕ} (δ : ℝ) (ℱ : Set (α → ℝ)) (z : Fin m → α × ℝ)
    (f : α → ℝ) : Prop :=
  f ∈ ℱ ∧
    ∀ g ∈ ℱ, ProbabilityTheory.empiricalSqRisk z f ≤ ProbabilityTheory.empiricalSqRisk z g + δ

/-- Definitional expansion of `IsApproxERM`. -/
lemma isApproxERM_def {α : Type*} {m : ℕ} (δ : ℝ) (ℱ : Set (α → ℝ)) (z : Fin m → α × ℝ)
    (f : α → ℝ) :
    IsApproxERM δ ℱ z f =
      (f ∈ ℱ ∧ ∀ g ∈ ℱ,
        ProbabilityTheory.empiricalSqRisk z f ≤ ProbabilityTheory.empiricalSqRisk z g + δ) := rfl

/-- Characterization of `IsApproxERM`. -/
@[simp, grind =]
theorem isApproxERM_iff {α : Type*} {m : ℕ} {δ : ℝ} {ℱ : Set (α → ℝ)} {z : Fin m → α × ℝ}
    {f : α → ℝ} :
    IsApproxERM δ ℱ z f ↔
      f ∈ ℱ ∧ ∀ g ∈ ℱ,
        ProbabilityTheory.empiricalSqRisk z f ≤ ProbabilityTheory.empiricalSqRisk z g + δ :=
  Iff.rfl

/-- An approximate empirical risk minimizer over `ℱ` belongs to `ℱ`. -/
theorem IsApproxERM.mem {α : Type*} {m : ℕ} {δ : ℝ} {ℱ : Set (α → ℝ)} {z : Fin m → α × ℝ}
    {f : α → ℝ} (h : IsApproxERM δ ℱ z f) : f ∈ ℱ := h.1

/-- A `δ`-approximate ERM has empirical risk at most `empiricalSqRisk z g + δ` for all `g ∈ ℱ`. -/
theorem IsApproxERM.le {α : Type*} {m : ℕ} {δ : ℝ} {ℱ : Set (α → ℝ)} {z : Fin m → α × ℝ}
    {f : α → ℝ} (h : IsApproxERM δ ℱ z f) {g : α → ℝ} (hg : g ∈ ℱ) :
    ProbabilityTheory.empiricalSqRisk z f ≤ ProbabilityTheory.empiricalSqRisk z g + δ :=
  h.2 g hg

/-- Monotonicity of `IsApproxERM` in the approximation tolerance `δ`. -/
theorem IsApproxERM.mono {α : Type*} {m : ℕ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) {ℱ : Set (α → ℝ)}
    {z : Fin m → α × ℝ} {f : α → ℝ} (h : IsApproxERM δ₁ ℱ z f) : IsApproxERM δ₂ ℱ z f :=
  ⟨h.mem, fun _ hg ↦ (h.le hg).trans (by gcongr)⟩

/-- Every exact ERM is a `δ`-approximate ERM for `0 ≤ δ`. -/
theorem IsExactERM.isApproxERM {α : Type*} {m : ℕ} {ℱ : Set (α → ℝ)} {z : Fin m → α × ℝ}
    {f : α → ℝ} (h : IsExactERM ℱ z f) {δ : ℝ} (hδ : 0 ≤ δ) : IsApproxERM δ ℱ z f :=
  ⟨h.mem, fun _ hg ↦ (h.le hg).trans (le_add_of_nonneg_right hδ)⟩

/-- `0`-approximate ERM coincides with exact ERM. -/
theorem isApproxERM_zero_iff_isExactERM {α : Type*} {m : ℕ} (ℱ : Set (α → ℝ))
    (z : Fin m → α × ℝ) (f : α → ℝ) :
    IsApproxERM 0 ℱ z f ↔ IsExactERM ℱ z f := by
  simp only [isApproxERM_iff, isExactERM_iff, add_zero]

/-- For nonempty `ℱ`, `f` is a `δ`-approximate ERM iff `f ∈ ℱ` and its empirical risk is at most
`sInf (ProbabilityTheory.empiricalSqRisk z '' ℱ) + δ`. -/
theorem isApproxERM_iff_le_sInf {α : Type*} {m : ℕ} {δ : ℝ} {ℱ : Set (α → ℝ)}
    (hℱ : ℱ.Nonempty) {z : Fin m → α × ℝ} {f : α → ℝ} :
    IsApproxERM δ ℱ z f ↔
      f ∈ ℱ ∧ ProbabilityTheory.empiricalSqRisk z f ≤
        sInf (ProbabilityTheory.empiricalSqRisk z '' ℱ) + δ := by
  have hbdd : BddBelow (ProbabilityTheory.empiricalSqRisk z '' ℱ) :=
    ⟨0, by rintro _ ⟨g, _, rfl⟩; exact ProbabilityTheory.empiricalSqRisk_nonneg z g⟩
  refine ⟨fun h ↦ ⟨h.mem, ?_⟩, fun ⟨hf, hle⟩ ↦ ⟨hf, fun g hg ↦ ?_⟩⟩
  · have hlb : ProbabilityTheory.empiricalSqRisk z f - δ ∈
        lowerBounds (ProbabilityTheory.empiricalSqRisk z '' ℱ) := by
      rintro _ ⟨g, hg, rfl⟩
      linarith [h.le hg]
    linarith [le_csInf (hℱ.image _) hlb]
  · linarith [csInf_le hbdd (mem_image_of_mem _ hg)]

end ERM

/-! ### 3. Canonical Measurable Approximate-ERM Selector on `EDCNN.hypothesisSpace` -/

section ApproxERMSelector

/-- Fixed deterministic enumeration of `EDCNN.Params d L s` with rational flattened parameters. -/
def ratParams (d L s : ℕ) (k : ℕ) : EDCNN.Params d L s :=
  (EDCNN.flattenEquiv d L s).symm
    (fun i ↦ ((exists_surjective_nat (Fin (EDCNN.freeParamCount L s d) → ℚ)).choose k i : ℝ))

/-- Definitional expansion of `ratParams`. -/
lemma ratParams_def (d L s : ℕ) (k : ℕ) :
    ratParams d L s k =
      (EDCNN.flattenEquiv d L s).symm
        (fun i ↦
          ((exists_surjective_nat (Fin (EDCNN.freeParamCount L s d) → ℚ)).choose k i : ℝ)) :=
  rfl

private lemma denseRange_ratSeq (n : ℕ) :
    DenseRange (fun k : ℕ ↦
      (fun i : Fin n ↦ ((exists_surjective_nat (Fin n → ℚ)).choose k i : ℝ))) := by
  have hsurj : Function.Surjective (exists_surjective_nat (Fin n → ℚ)).choose :=
    (exists_surjective_nat (Fin n → ℚ)).choose_spec
  have hpi : DenseRange (Pi.map fun _ : Fin n ↦ (Rat.cast : ℚ → ℝ)) :=
    DenseRange.piMap fun _ ↦ Rat.denseRange_cast
  have hrange : Set.range (fun k i ↦ ((exists_surjective_nat (Fin n → ℚ)).choose k i : ℝ)) =
      Set.range (Pi.map fun _ : Fin n ↦ (Rat.cast : ℚ → ℝ)) := by
    change Set.range ((Pi.map fun _ : Fin n ↦ (Rat.cast : ℚ → ℝ)) ∘
        (exists_surjective_nat (Fin n → ℚ)).choose) = _
    exact hsurj.range_comp _
  rw [DenseRange, hrange]
  exact hpi

/-- The infimum of empirical squared-loss risks over `ratParams d L s` equals the infimum over
the entire hypothesis space `EDCNN.hypothesisSpace d L s`. -/
theorem iInf_empiricalSqRisk_ratParams_eq_sInf (d L s : ℕ) {m : ℕ}
    (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ) :
    (⨅ k : ℕ, ProbabilityTheory.empiricalSqRisk z (EDCNN.eval (ratParams d L s k))) =
      sInf (ProbabilityTheory.empiricalSqRisk z '' EDCNN.hypothesisSpace d L s) := by
  let n := EDCNN.freeParamCount L s d
  let Φ : (Fin n → ℝ) → ℝ := fun v ↦
    ProbabilityTheory.empiricalSqRisk z (EDCNN.eval ((EDCNN.flattenEquiv d L s).symm v))
  let q : ℕ → Fin n → ℝ := fun k i ↦ ((exists_surjective_nat (Fin n → ℚ)).choose k i : ℝ)
  have hrange_eq : ProbabilityTheory.empiricalSqRisk z '' EDCNN.hypothesisSpace d L s =
      Set.range Φ := by
    ext r
    simp only [Set.mem_image, EDCNN.mem_hypothesisSpace_iff, Set.mem_range, Φ]
    constructor
    · rintro ⟨f, ⟨θ, rfl⟩, rfl⟩
      refine ⟨EDCNN.flattenEquiv d L s θ, ?_⟩
      simp
    · rintro ⟨v, rfl⟩
      exact ⟨EDCNN.eval ((EDCNN.flattenEquiv d L s).symm v), ⟨_, rfl⟩, rfl⟩
  have hcont : Continuous Φ := by
    have hsum : Continuous (fun v : Fin n → ℝ ↦
        (m : ℝ)⁻¹ * ∑ i : Fin m,
          (EDCNN.eval ((EDCNN.flattenEquiv d L s).symm v) (z i).1 - (z i).2) ^ 2) :=
      continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        (((EDCNN.continuous_eval_uncurry d L s).comp
          (continuous_id.prodMk continuous_const)).sub continuous_const).pow 2)
    simpa only [Φ, ProbabilityTheory.empiricalSqRisk_def,
      ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin] using hsum
  have hbdd : BddBelow (Set.range Φ) :=
    ⟨0, by rintro _ ⟨v, rfl⟩; exact ProbabilityTheory.empiricalSqRisk_nonneg z _⟩
  have hsub : Set.range (Φ ∘ q) ⊆ Set.range Φ := Set.range_comp_subset_range q Φ
  have h1 : sInf (Set.range Φ) ≤ sInf (Set.range (Φ ∘ q)) :=
    csInf_le_csInf hbdd (Set.range_nonempty (Φ ∘ q)) hsub
  have h2 : sInf (Set.range (Φ ∘ q)) ≤ sInf (Set.range Φ) := by
    refine le_csInf (Set.range_nonempty Φ) ?_
    rintro _ ⟨v, rfl⟩
    have hmem : Φ v ∈ closure (Set.range (Φ ∘ q)) := by
      have himg : Φ '' closure (Set.range q) ⊆ closure (Φ '' Set.range q) :=
        image_closure_subset_closure_image hcont
      have hv_cl : v ∈ closure (Set.range q) :=
        (denseRange_ratSeq n).closure_range ▸ Set.mem_univ v
      simpa only [Set.range_comp] using himg (Set.mem_image_of_mem Φ hv_cl)
    have hcl_sub : closure (Set.range (Φ ∘ q)) ⊆ Set.Ici (sInf (Set.range (Φ ∘ q))) :=
      closure_minimal (fun _ hy ↦ csInf_le (hbdd.mono hsub) hy) isClosed_Ici
    exact hcl_sub hmem
  have hiInf : (⨅ k : ℕ, ProbabilityTheory.empiricalSqRisk z (EDCNN.eval (ratParams d L s k))) =
      sInf (Set.range (Φ ∘ q)) := by
    change sInf (Set.range fun k : ℕ ↦
        ProbabilityTheory.empiricalSqRisk z (EDCNN.eval (ratParams d L s k))) =
      sInf (Set.range (Φ ∘ q))
    rfl
  rw [hiInf, hrange_eq]
  exact le_antisymm h2 h1

/-- For any `0 < δ`, some rational parameter index `k : ℕ` achieves empirical risk strictly below
the infimum over `EDCNN.hypothesisSpace d L s` plus `δ`. -/
theorem exists_ratParams_empiricalSqRisk_lt (d L s : ℕ) {m : ℕ}
    (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ,
      ProbabilityTheory.empiricalSqRisk z (EDCNN.eval (ratParams d L s k)) <
        sInf (ProbabilityTheory.empiricalSqRisk z '' EDCNN.hypothesisSpace d L s) + δ := by
  have hbdd : BddBelow
      (Set.range fun k : ℕ ↦
        ProbabilityTheory.empiricalSqRisk z (EDCNN.eval (ratParams d L s k))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact ProbabilityTheory.empiricalSqRisk_nonneg z _⟩
  rw [← ciInf_lt_iff hbdd, iInf_empiricalSqRisk_ratParams_eq_sInf d L s z]
  linarith

/-- Canonical parameter tuple chosen by `Nat.find` on `ratParams d L s` achieving empirical risk
within `δ` of the infimum over `EDCNN.hypothesisSpace d L s`. -/
def approxERMParams (d L s m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ) : EDCNN.Params d L s :=
  let _ := Classical.propDecidable
  ratParams d L s (Nat.find (exists_ratParams_empiricalSqRisk_lt d L s z hδ))

/-- Definitional expansion of `approxERMParams`. -/
lemma approxERMParams_def (d L s m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ) :
    let _ := Classical.propDecidable
    approxERMParams d L s m hδ z =
      ratParams d L s (Nat.find (exists_ratParams_empiricalSqRisk_lt d L s z hδ)) := rfl

/-- `approxERMParams d L s m hδ z` achieves empirical risk strictly below the hypothesis-space
infimum plus `δ`. -/
theorem approxERMParams_empiricalSqRisk_lt (d L s m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ) :
    ProbabilityTheory.empiricalSqRisk z (EDCNN.eval (approxERMParams d L s m hδ z)) <
      sInf (ProbabilityTheory.empiricalSqRisk z '' EDCNN.hypothesisSpace d L s) + δ := by
  let _ := Classical.propDecidable
  rw [approxERMParams_def]
  exact Nat.find_spec (exists_ratParams_empiricalSqRisk_lt d L s z hδ)

/-- Canonical Borel-measurable `δ`-approximate empirical risk minimizer on
`EDCNN.hypothesisSpace d L s`. -/
def approxERM (d L s m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  EDCNN.eval (approxERMParams d L s m hδ z)

/-- Definitional expansion of `approxERM`. -/
lemma approxERM_def (d L s m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ) :
    approxERM d L s m hδ z = EDCNN.eval (approxERMParams d L s m hδ z) := rfl

/-- Pointwise evaluation formula for `approxERM`. -/
@[simp, grind =]
theorem approxERM_apply (d L s m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    approxERM d L s m hδ z x = EDCNN.eval (approxERMParams d L s m hδ z) x := rfl

/-- `approxERM d L s m hδ z` is a `δ`-approximate ERM over `EDCNN.hypothesisSpace d L s`. -/
theorem isApproxERM_approxERM (d L s m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ) :
    IsApproxERM δ (EDCNN.hypothesisSpace d L s) z (approxERM d L s m hδ z) := by
  have hne : (EDCNN.hypothesisSpace d L s).Nonempty := ⟨0, EDCNN.zero_mem_hypothesisSpace d L s⟩
  refine (isApproxERM_iff_le_sInf hne).mpr ⟨?_, ?_⟩
  · exact EDCNN.eval_mem_hypothesisSpace (approxERMParams d L s m hδ z)
  · exact (approxERMParams_empiricalSqRisk_lt d L s m hδ z).le

/-- For each fixed sample `z`, `approxERM d L s m hδ z` is continuous on
`EuclideanSpace ℝ (Fin d)`. -/
@[continuity, fun_prop]
theorem continuous_approxERM (d L s m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ) :
    Continuous (approxERM d L s m hδ z) := by
  rw [approxERM_def]
  exact EDCNN.continuous_eval _

/-- For each fixed sample `z`, `approxERM d L s m hδ z` is Borel measurable. -/
@[fun_prop]
theorem measurable_approxERM (d L s m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ) :
    Measurable (approxERM d L s m hδ z) :=
  (continuous_approxERM d L s m hδ z).measurable

private lemma measurable_natFind {α : Type*} [MeasurableSpace α] {p : α → ℕ → Prop}
    [∀ a n, Decidable (p a n)] (hp : ∀ n, MeasurableSet {a | p a n})
    (hex : ∀ a, ∃ n, p a n) :
    Measurable (fun a ↦ Nat.find (hex a)) := by
  refine measurable_to_countable' fun n ↦ ?_
  have heq : (fun a ↦ Nat.find (hex a)) ⁻¹' {n} =
      {a | p a n} ∩ ⋂ (k : ℕ) (_ : k < n), {a | ¬ p a k} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Nat.find_eq_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter]
  rw [heq]
  exact (hp n).inter (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ (hp k).compl)

/-- Joint Borel measurability of `(z, x) ↦ approxERM d L s m hδ z x`. -/
@[fun_prop]
theorem measurable_approxERM_uncurry (d L s m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Measurable
      (fun p : (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
        approxERM d L s m hδ p.1 p.2) := by
  let _ := Classical.propDecidable
  have hrisk_meas : ∀ k : ℕ, Measurable (fun z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ ↦
      ProbabilityTheory.empiricalSqRisk z (EDCNN.eval (ratParams d L s k))) := by
    intro k
    simp_rw [ProbabilityTheory.empiricalSqRisk_def]
    exact ProbabilityTheory.measurable_empiricalExpectation
      (((EDCNN.measurable_eval (ratParams d L s k)).comp measurable_fst).sub
        measurable_snd |>.pow_const 2)
  have hinf_meas : Measurable (fun z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ ↦
      sInf (ProbabilityTheory.empiricalSqRisk z '' EDCNN.hypothesisSpace d L s)) := by
    have heq : (fun z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ ↦
        sInf (ProbabilityTheory.empiricalSqRisk z '' EDCNN.hypothesisSpace d L s)) =
        fun z ↦ ⨅ k : ℕ, ProbabilityTheory.empiricalSqRisk z (EDCNN.eval (ratParams d L s k)) :=
      funext fun z ↦ (iInf_empiricalSqRisk_ratParams_eq_sInf d L s z).symm
    rw [heq]
    exact Measurable.iInf hrisk_meas
  have hidx_meas : Measurable (fun z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ ↦
      Nat.find (exists_ratParams_empiricalSqRisk_lt d L s z hδ)) :=
    measurable_natFind (fun k ↦ measurableSet_lt (hrisk_meas k) (hinf_meas.add measurable_const))
      (fun z ↦ exists_ratParams_empiricalSqRisk_lt d L s z hδ)
  have heval_prod : Measurable (fun q : ℕ × EuclideanSpace ℝ (Fin d) ↦
      EDCNN.eval (ratParams d L s q.1) q.2) :=
    measurable_from_prod_countable_right fun k ↦ EDCNN.measurable_eval (ratParams d L s k)
  have hcomp : (fun p : (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      approxERM d L s m hδ p.1 p.2) =
      (fun q : ℕ × EuclideanSpace ℝ (Fin d) ↦ EDCNN.eval (ratParams d L s q.1) q.2) ∘
        (fun p ↦ (Nat.find (exists_ratParams_empiricalSqRisk_lt d L s p.1 hδ), p.2)) := by
    ext p
    simp only [Function.comp_apply, approxERM_apply, approxERMParams_def]
  rw [hcomp]
  exact heval_prod.comp ((hidx_meas.comp measurable_fst).prodMk measurable_snd)

end ApproxERMSelector

/-! ### 4. Asymptotic Growth Condition and Strong Universal Consistency -/

section ConsistencyDefinitions

/-- Asymptotic growth condition linking truncation height `M`, depth `L`, input dimension `d`,
and sample size `m` with exponent parameter `θ`. -/
def edcnnUniversalCondition (d : ℕ) (θ : ℝ) (L : ℕ → ℕ) (M : ℕ → ℝ) : Prop :=
  Filter.Tendsto
    (fun m : ℕ ↦
      (M m) ^ 4 * (L m : ℝ) ^ 2 * ((L m : ℝ) + d) * Real.log (L m : ℝ) *
        Real.log ((M m) ^ 2 * (m : ℝ)) / (m : ℝ) ^ (1 - 2 * θ))
    Filter.atTop (nhds 0)

/-- Definitional expansion of `edcnnUniversalCondition`. -/
lemma edcnnUniversalCondition_def (d : ℕ) (θ : ℝ) (L : ℕ → ℕ) (M : ℕ → ℝ) :
    edcnnUniversalCondition d θ L M =
      Filter.Tendsto
        (fun m : ℕ ↦
          (M m) ^ 4 * (L m : ℝ) ^ 2 * ((L m : ℝ) + d) * Real.log (L m : ℝ) *
            Real.log ((M m) ^ 2 * (m : ℝ)) / (m : ℝ) ^ (1 - 2 * θ))
        Filter.atTop (nhds 0) := rfl

/-- A sequence of regression estimators `f_est` is strongly universally consistent on
`K : Set (EuclideanSpace ℝ (Fin d))` if for every probability distribution `ρ` with `ρ.fst Kᶜ = 0`
and finite target second moment `Integrable (fun p ↦ p.2 ^ 2) ρ`, the excess squared-loss risk
converges to `0` almost surely under the i.i.d. infinite product measure `Measure.infinitePi`. -/
def IsStronglyUniversallyConsistentOn {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (f_est : (m : ℕ) → (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure ρ],
    ρ.fst Kᶜ = 0 →
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 ^ 2) ρ →
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ρ),
      Filter.Tendsto
        (fun m ↦
          ProbabilityTheory.sqRisk ρ (f_est m (fun i : Fin m ↦ ω i.val)) -
            ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ))
        Filter.atTop (nhds 0)

/-- Definitional expansion of `IsStronglyUniversallyConsistentOn`. -/
lemma isStronglyUniversallyConsistentOn_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (f_est : (m : ℕ) → (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStronglyUniversallyConsistentOn K f_est =
      (∀ (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure ρ],
        ρ.fst Kᶜ = 0 →
        Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 ^ 2) ρ →
        ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ρ),
          Filter.Tendsto
            (fun m ↦
              ProbabilityTheory.sqRisk ρ (f_est m (fun i : Fin m ↦ ω i.val)) -
                ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ))
            Filter.atTop (nhds 0)) := rfl

/-- Characterization of `IsStronglyUniversallyConsistentOn`. -/
@[simp, grind =]
theorem isStronglyUniversallyConsistentOn_iff {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {f_est : (m : ℕ) → (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStronglyUniversallyConsistentOn K f_est ↔
      ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure ρ],
        ρ.fst Kᶜ = 0 →
        Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 ^ 2) ρ →
        ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ρ),
          Filter.Tendsto
            (fun m ↦
              ProbabilityTheory.sqRisk ρ (f_est m (fun i : Fin m ↦ ω i.val)) -
                ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ))
            Filter.atTop (nhds 0) := Iff.rfl

/-- Strong universal consistency on a set `K₂` passes to every subset `K₁ ⊆ K₂`. -/
theorem isStronglyUniversallyConsistentOn_mono {d : ℕ}
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))} (hsub : K₁ ⊆ K₂)
    {f_est : (m : ℕ) → (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsStronglyUniversallyConsistentOn K₂ f_est) :
    IsStronglyUniversallyConsistentOn K₁ f_est := by
  intro ρ _ hρ hy2
  exact h ρ (measure_mono_null (compl_subset_compl.mpr hsub) hρ) hy2

/-- Strong universal consistency on every compact subset `K` of `EuclideanSpace ℝ (Fin d)`. -/
def IsStronglyUniversallyConsistent {d : ℕ}
    (f_est : (m : ℕ) → (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → IsStronglyUniversallyConsistentOn K f_est

/-- Definitional expansion of `IsStronglyUniversallyConsistent`. -/
lemma isStronglyUniversallyConsistent_def {d : ℕ}
    (f_est : (m : ℕ) → (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStronglyUniversallyConsistent f_est =
      (∀ K : Set (EuclideanSpace ℝ (Fin d)),
        IsCompact K → IsStronglyUniversallyConsistentOn K f_est) := rfl

/-- Characterization of `IsStronglyUniversallyConsistent`. -/
@[simp, grind =]
theorem isStronglyUniversallyConsistent_iff {d : ℕ}
    {f_est : (m : ℕ) → (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStronglyUniversallyConsistent f_est ↔
      ∀ K : Set (EuclideanSpace ℝ (Fin d)),
        IsCompact K → IsStronglyUniversallyConsistentOn K f_est := Iff.rfl

end ConsistencyDefinitions

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for `approxERM` and `isApproxERM_approxERM` at `d = 2, L = 1, s = 2`. -/
theorem witness_isApproxERM_approxERM :
    ∃ (hδ : (0 : ℝ) < 1 / 2),
      let z : Fin 1 → EuclideanSpace ℝ (Fin 2) × ℝ := fun _ ↦ (0, 0)
      IsApproxERM (1 / 2 : ℝ) (EDCNN.hypothesisSpace 2 1 2) z (approxERM 2 1 2 1 hδ z) ∧
        ProbabilityTheory.empiricalSqRisk z (approxERM 2 1 2 1 hδ z) ≤ (1 / 2 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro z
  have happrox := isApproxERM_approxERM 2 1 2 1 (by norm_num : (0 : ℝ) < 1 / 2) z
  refine ⟨happrox, ?_⟩
  have hzero := happrox.le (EDCNN.zero_mem_hypothesisSpace 2 1 2)
  have hrz : ProbabilityTheory.empiricalSqRisk z (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = 0 := by
    simp [z, ProbabilityTheory.empiricalSqRisk_def, ProbabilityTheory.empiricalExpectation_def]
  linarith

/-- Non-vacuity witness showing the identically-zero estimator fails
`IsStronglyUniversallyConsistentOn {0}` in `EuclideanSpace ℝ (Fin 1)`. -/
theorem witness_not_isStronglyUniversallyConsistentOn_zero :
    ¬ IsStronglyUniversallyConsistentOn ({0} : Set (EuclideanSpace ℝ (Fin 1)))
        (fun _ _ _ ↦ 0) := by
  intro hcons
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let ρ : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) := Measure.dirac (x₀, (1 : ℝ))
  have hfst : ρ.fst ({0} : Set (EuclideanSpace ℝ (Fin 1)))ᶜ = 0 := by
    rw [Measure.fst_apply (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 1))).compl]
    simp [ρ, x₀]
  have hy2 : Integrable (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.2 ^ 2) ρ :=
    integrable_dirac (by simp)
  have hae := hcons ρ hfst hy2
  have hdirac : (Measure.infinitePi fun _ : ℕ ↦ ρ) =
      Measure.dirac (fun _ : ℕ ↦ (x₀, (1 : ℝ))) :=
    Measure.infinitePi_dirac _
  rw [hdirac, ae_dirac_eq] at hae
  have hr0 : ProbabilityTheory.sqRisk ρ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) = 1 := by
    rw [ProbabilityTheory.sqRisk_dirac _ measurable_const]
    norm_num
  have hr_reg : ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ) = 0 := by
    rw [ProbabilityTheory.sqRisk_dirac _ (ProbabilityTheory.measurable_regressionFun ρ)]
    simp [ρ]
  have hconst : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [Filter.eventually_pure, hr0, hr_reg, sub_zero] using hae
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst)

end Witnesses

end Papers.arxiv_2106_12498

end
