module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Bale, Amneet Pal Singh Bhalla, Boyce
   E. Griffith, Makoto Tsubokura, "A one-sided direct forcing immersed boundary method using
   moving least squares", arXiv:2104.07738, https://arxiv.org/abs/2104.07738, DOI:
   https://doi.org/10.1016/j.jcp.2021.110359. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_07738.OneSidedMLS

/-!
# Mollified One-Sided Moving Least Squares Kernels (CVS and NCVS)

This module formalizes the weight-shifting mollification strategies for one-sided moving least
squares (MLS) immersed boundary kernels from Sections 3.4 and 3.6 (`MLSTheory.tex`, lines
210–296 `\label{subsec_positivity}` and lines 363–370 `\label{sec_cvs_ncvs_perf}`) of Bale,
Bhalla, Griffith, and Tsubokura (`arXiv:2104.07738v1`):

1. **CVS and NCVS mollified weights (`\label{eqn_psim_cvs}`,
   `MLSTheory.tex` lines 231–238, 291)**:
   constant vector shift (`cvsWeights`) restricted to the fluid domain $\Omega_b^+$, non-constant
   vector shift (`ncvsWeights`) weighted by $W_{\mathrm{MLS}}$, the general $(\alpha, \beta)$-blend
   (`ncvsBlendWeights`), specialization from NCVS to CVS (`ncvsWeights_of_heaviside_eq_cvsWeights`),
   and the Hadamard-factor identity $\boldsymbol{\Psi} + c \mathcal{W}_{\mathrm{MLS}} =
   \mathcal{W}_{\mathrm{MLS}} \odot (\boldsymbol{\mathcal{L}} + c \mathbf{1})$
   (`ncvsWeights_eq_mul_factorVec`).
2. **One-sidedness preservation (`MLSTheory.tex` line 239)**:
   exact vanishing of `cvsWeights` and `ncvsWeights` at masked interior nodes $\mathbf{x}_i \notin
   \Omega_b^+$ (`\mathbf{x}_i \in \Omega_b^-`).
3. **Denominator and discrete moment identities**:
   normalized denominators $1 + c \sum_i w_i$ and $1 + c N^+$, universal zeroth-moment partition
   of unity, shifted moment vector formula $A \boldsymbol{\Psi}^m = (P(\mathbf{X}) + c A \mathbf{w})
   / (1 + c \sum_i w_i)$, centered first-moment shift formula, and strict non-vanishing of the
   first moment for $c \neq 0$ when $\sum_i (x_{i,a} - X_a) w_i \neq 0$.
4. **Exact minimum nonnegativity thresholds and reversion (`MLSTheory.tex` lines 283–284, 294)**:
   sharp minimum shifts `minCvsShift` and `minNcvsShift` guaranteeing $\boldsymbol{\Psi}^m \ge 0$,
   reversion to $\boldsymbol{\Psi}$ when weights/factors are already nonnegative, and explicit
   instantiation eliminating the negative tail undershoots of off-grid one-sided `peskin4Kernel`
   weights (`peskin4_oneSided_exists_neg_and_overshoot_of_offGrid`).
5. **CVS vs NCVS radial decay and tail behavior (`\label{sec_cvs_ncvs_perf}`, `MLSTheory.tex`
   lines 363–370)**:
   monotonicity preservation `ncvsWeights_le_of_le` for NCVS versus strict positive tail uplift
   `ncvsWeights_eq_zero_lt_cvsWeights_at_tail` and loss of monotonicity for CVS.

## Main declarations

* **Definitions**:
  `Papers.arxiv_2104_07738.cvsWeights`,
  `Papers.arxiv_2104_07738.ncvsWeights`,
  `Papers.arxiv_2104_07738.ncvsBlendWeights`,
  `Papers.arxiv_2104_07738.minCvsShift`,
  `Papers.arxiv_2104_07738.minNcvsShift`.
* **Identities & one-sidedness**:
  `Papers.arxiv_2104_07738.ncvsBlendWeights_one_eq_ncvsWeights`,
  `Papers.arxiv_2104_07738.ncvsWeights_of_heaviside_eq_cvsWeights`,
  `Papers.arxiv_2104_07738.ncvsWeights_eq_mul_factorVec`,
  `Papers.arxiv_2104_07738.cvsWeights_eq_zero_of_notMem`,
  `Papers.arxiv_2104_07738.IsInterfacePartition.cvsWeights_eq_zero`,
  `Papers.arxiv_2104_07738.ncvsWeights_eq_zero_of_weight_eq_zero`,
  `Papers.arxiv_2104_07738.IsInterfacePartition.ncvsWeights_eq_zero`.
* **Denominators & moments**:
  `Papers.arxiv_2104_07738.sum_add_mul_weight_eq_one_add`,
  `Papers.arxiv_2104_07738.sum_add_mul_heavisideBody_eq_one_add`,
  `Papers.arxiv_2104_07738.sum_ncvsWeights_eq_one`,
  `Papers.arxiv_2104_07738.sum_cvsWeights_eq_one`,
  `Papers.arxiv_2104_07738.basisMatrix_mulVec_ncvsWeights`,
  `Papers.arxiv_2104_07738.sum_sub_mul_ncvsWeights_eq`,
  `Papers.arxiv_2104_07738.sum_sub_mul_cvsWeights_eq`,
  `Papers.arxiv_2104_07738.ncvsWeights_first_moment_ne_zero`.
* **Minimum nonnegativity thresholds & off-grid `peskin4Kernel` instantiation**:
  `Papers.arxiv_2104_07738.minCvsShift_nonneg`,
  `Papers.arxiv_2104_07738.cvsWeights_nonneg_of_minCvsShift_le`,
  `Papers.arxiv_2104_07738.minCvsShift_le_of_cvsWeights_nonneg`,
  `Papers.arxiv_2104_07738.minCvsShift_eq_zero_and_cvsWeights_eq_self_of_nonneg`,
  `Papers.arxiv_2104_07738.minNcvsShift_nonneg`,
  `Papers.arxiv_2104_07738.ncvsWeights_nonneg_of_minNcvsShift_le`,
  `Papers.arxiv_2104_07738.minNcvsShift_le_of_ncvsWeights_nonneg`,
  `Papers.arxiv_2104_07738.minNcvsShift_eq_zero_and_ncvsWeights_eq_self_of_nonneg`,
  `Papers.arxiv_2104_07738.peskin4_oneSided_minNcvsShift_pos_and_nonneg`.
* **CVS vs NCVS monotonicity & tail decay**:
  `Papers.arxiv_2104_07738.ncvsWeights_le_of_le`,
  `Papers.arxiv_2104_07738.ncvsWeights_eq_zero_lt_cvsWeights_at_tail`,
  `Papers.arxiv_2104_07738.cvsWeights_lt_at_tail_of_neg`,
  `Papers.arxiv_2104_07738.ncvsWeights_le_of_antitone_halfSpace_1d`,
  `Papers.arxiv_2104_07738.peskin4_oneSided_ncvsWeights_antitone_1d`,
  `Papers.arxiv_2104_07738.peskin4_oneSided_cvs_nonmonotone_vs_ncvs_monotone_witness`.

## Source correspondence

* `arXiv:2104.07738v1`, Section 3.4 (`MLSTheory.tex`, lines 210–296): CVS/NCVS definitions, Hadamard
  factorization, one-sidedness, moment formulas, and sharp positivity thresholds.
* `arXiv:2104.07738v1`, Section 3.6 (`MLSTheory.tex`, lines 363–370):
  radial monotonicity preservation of NCVS versus exterior tail uplift of CVS.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_07738

open Matrix
open scoped BigOperators

/-! ### 1. CVS, NCVS, and $(\alpha, \beta)$-Blended Mollified Weights -/

section MollifiedDefs

/-- Constant-vector-shifted (CVS) mollified MLS weights
$\boldsymbol{\Psi}^m_{\mathrm{CVS}} = (\boldsymbol{\Psi} + c \mathbf{1}_{\Omega_b^+}) /
\sum (\boldsymbol{\Psi} + c \mathbf{1}_{\Omega_b^+})$ (`\label{eqn_psim_cvs}`,
`MLSTheory.tex` lines 231, 236). -/
noncomputable def cvsWeights {d : ℕ} {ι : Type*} [Fintype ι]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) (x : ι → EuclideanSpace ℝ (Fin d))
    (Ψ : ι → ℝ) (c : ℝ) (i : ι) : ℝ :=
  (Ψ i + c * heavisideBody Ωplus (x i)) / ∑ j : ι, (Ψ j + c * heavisideBody Ωplus (x j))

/-- Definitional formula for `Papers.arxiv_2104_07738.cvsWeights`. -/
theorem cvsWeights_def {d : ℕ} {ι : Type*} [Fintype ι]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) (x : ι → EuclideanSpace ℝ (Fin d))
    (Ψ : ι → ℝ) (c : ℝ) :
    cvsWeights Ωplus x Ψ c =
      fun i ↦ (Ψ i + c * heavisideBody Ωplus (x i)) /
        ∑ j : ι, (Ψ j + c * heavisideBody Ωplus (x j)) := rfl

/-- Component evaluation of `Papers.arxiv_2104_07738.cvsWeights`. -/
@[simp, grind =] theorem cvsWeights_apply {d : ℕ} {ι : Type*} [Fintype ι]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) (x : ι → EuclideanSpace ℝ (Fin d))
    (Ψ : ι → ℝ) (c : ℝ) (i : ι) :
    cvsWeights Ωplus x Ψ c i =
      (Ψ i + c * heavisideBody Ωplus (x i)) /
        ∑ j : ι, (Ψ j + c * heavisideBody Ωplus (x j)) := rfl

/-- Non-constant-vector-shifted (NCVS) mollified MLS weights
$\boldsymbol{\Psi}^m_{\mathrm{NCVS}} = (\boldsymbol{\Psi} + c \mathbf{w}) /
\sum (\boldsymbol{\Psi} + c \mathbf{w})$ (`\label{eqn_psim_ncvs}`,
`MLSTheory.tex` lines 232, 237). -/
noncomputable def ncvsWeights {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (Ψ : ι → ℝ) (c : ℝ) (i : ι) : ℝ :=
  (Ψ i + c * w i) / ∑ j : ι, (Ψ j + c * w j)

/-- Definitional formula for `Papers.arxiv_2104_07738.ncvsWeights`. -/
theorem ncvsWeights_def {ι : Type*} [Fintype ι] (w : ι → ℝ) (Ψ : ι → ℝ) (c : ℝ) :
    ncvsWeights w Ψ c = fun i ↦ (Ψ i + c * w i) / ∑ j : ι, (Ψ j + c * w j) := rfl

/-- Component evaluation of `Papers.arxiv_2104_07738.ncvsWeights`. -/
@[simp, grind =] theorem ncvsWeights_apply {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (Ψ : ι → ℝ) (c : ℝ) (i : ι) :
    ncvsWeights w Ψ c i = (Ψ i + c * w i) / ∑ j : ι, (Ψ j + c * w j) := rfl

/-- Generalized $(\alpha, \beta)$-blended mollified MLS weights
$(\alpha \boldsymbol{\Psi} + \beta \mathbf{w}) / \sum (\alpha \boldsymbol{\Psi} + \beta \mathbf{w})$
(`MLSTheory.tex` line 291). -/
noncomputable def ncvsBlendWeights {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (Ψ : ι → ℝ) (α β : ℝ) (i : ι) : ℝ :=
  (α * Ψ i + β * w i) / ∑ j : ι, (α * Ψ j + β * w j)

/-- Definitional formula for `Papers.arxiv_2104_07738.ncvsBlendWeights`. -/
theorem ncvsBlendWeights_def {ι : Type*} [Fintype ι] (w : ι → ℝ) (Ψ : ι → ℝ) (α β : ℝ) :
    ncvsBlendWeights w Ψ α β =
      fun i ↦ (α * Ψ i + β * w i) / ∑ j : ι, (α * Ψ j + β * w j) := rfl

/-- Component evaluation of `Papers.arxiv_2104_07738.ncvsBlendWeights`. -/
@[simp, grind =] theorem ncvsBlendWeights_apply {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (Ψ : ι → ℝ) (α β : ℝ) (i : ι) :
    ncvsBlendWeights w Ψ α β i = (α * Ψ i + β * w i) / ∑ j : ι, (α * Ψ j + β * w j) := rfl

/-- Setting `α = 1` and `β = c` in `ncvsBlendWeights` recovers `ncvsWeights`
(`MLSTheory.tex` lines 291–294). -/
theorem ncvsBlendWeights_one_eq_ncvsWeights {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (Ψ : ι → ℝ) (c : ℝ) :
    ncvsBlendWeights w Ψ 1 c = ncvsWeights w Ψ c := by
  ext i
  simp [ncvsBlendWeights_apply, ncvsWeights_apply]

/-- Specializing `ncvsWeights` to the body Heaviside weights `w i = heavisideBody Ωplus (x i)`
recovers `cvsWeights` (`MLSTheory.tex` lines 268, 279–280). -/
theorem ncvsWeights_of_heaviside_eq_cvsWeights {d : ℕ} {ι : Type*} [Fintype ι]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) (x : ι → EuclideanSpace ℝ (Fin d))
    (Ψ : ι → ℝ) (c : ℝ) :
    ncvsWeights (fun i ↦ heavisideBody Ωplus (x i)) Ψ c = cvsWeights Ωplus x Ψ c := rfl

/-- **Hadamard-factor representation (`\label{eqn_psim_ncvs}`, `MLSTheory.tex` line 237).**
Whenever $\Psi_i = w_i \mathcal{L}_i$, the shifted numerator factors as
$\Psi_i + c w_i = w_i (\mathcal{L}_i + c)$ and `ncvsWeights w Ψ c i` equals
$(w_i (\mathcal{L}_i + c)) / \sum_j (\Psi_j + c w_j)$. -/
theorem ncvsWeights_eq_mul_factorVec {ι : Type*} [Fintype ι]
    (w Ψ L : ι → ℝ) (hΨ : ∀ i : ι, Ψ i = w i * L i) (c : ℝ) (i : ι) :
    Ψ i + c * w i = w i * (L i + c) ∧
      ncvsWeights w Ψ c i = (w i * (L i + c)) / ∑ j : ι, (Ψ j + c * w j) := by
  have hnum : Ψ i + c * w i = w i * (L i + c) := by rw [hΨ i]; ring
  exact ⟨hnum, by rw [ncvsWeights_apply, hnum]⟩

/-- Specialization of `ncvsWeights_eq_mul_factorVec` to `MovingLeastSquares.generatingVec` and
`MovingLeastSquares.factorVec`. -/
theorem ncvsWeights_generatingVec_eq_mul_factorVec {α κ ι : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) (c : ℝ) (i : ι) :
    ncvsWeights w (MovingLeastSquares.generatingVec p x w X) c i =
      (w i * (MovingLeastSquares.factorVec p x w X i + c)) /
        ∑ j : ι, (MovingLeastSquares.generatingVec p x w X j + c * w j) :=
  (ncvsWeights_eq_mul_factorVec w _ _ (fun _ ↦ rfl) c i).2

end MollifiedDefs

/-! ### 2. One-Sidedness Preservation (`MLSTheory.tex` line 239) -/

section OneSidednessPreservation

/-- `cvsWeights` vanishes identically at any node `x i ∉ Ωplus` where `Ψ i = 0`, preserving
one-sidedness across the interface (`MLSTheory.tex` line 239). -/
theorem cvsWeights_eq_zero_of_notMem {d : ℕ} {ι : Type*} [Fintype ι]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) (x : ι → EuclideanSpace ℝ (Fin d))
    {Ψ : ι → ℝ} {i : ι} (hΨi : Ψ i = 0) (hi : x i ∉ Ωplus) (c : ℝ) :
    cvsWeights Ωplus x Ψ c i = 0 := by
  simp [cvsWeights_apply, hΨi, hi]

/-- Under `IsInterfacePartition Ω Ωplus Ωminus`, `cvsWeights` vanishes on `Ωminus` whenever
`Ψ i = 0`. -/
theorem IsInterfacePartition.cvsWeights_eq_zero {d : ℕ} {ι : Type*} [Fintype ι]
    {Ω Ωplus Ωminus : Set (EuclideanSpace ℝ (Fin d))} (h : IsInterfacePartition Ω Ωplus Ωminus)
    (x : ι → EuclideanSpace ℝ (Fin d)) {Ψ : ι → ℝ} {i : ι} (hΨi : Ψ i = 0)
    (hi : x i ∈ Ωminus) (c : ℝ) :
    cvsWeights Ωplus x Ψ c i = 0 :=
  cvsWeights_eq_zero_of_notMem Ωplus x hΨi (h.notMem_left_of_mem_right hi) c

/-- `ncvsWeights` vanishes identically at any node `i` where both `w i = 0` and `Ψ i = 0`
(`MLSTheory.tex` line 239). -/
theorem ncvsWeights_eq_zero_of_weight_eq_zero {ι : Type*} [Fintype ι]
    {w Ψ : ι → ℝ} {i : ι} (hwi : w i = 0) (hΨi : Ψ i = 0) (c : ℝ) :
    ncvsWeights w Ψ c i = 0 := by
  simp [ncvsWeights_apply, hwi, hΨi]

/-- For one-sided weights `oneSidedWeightKernel d Ωplus W (x j) X`, `ncvsWeights` vanishes at every
masked node `x i ∉ Ωplus` where `Ψ i = 0`. -/
theorem ncvsWeights_oneSidedWeightKernel_eq_zero_of_notMem {d : ℕ} {ι : Type*} [Fintype ι]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d))
    {Ψ : ι → ℝ} {i : ι} (hΨi : Ψ i = 0) (hi : x i ∉ Ωplus) (c : ℝ) :
    ncvsWeights (fun j ↦ oneSidedWeightKernel d Ωplus W (x j) X) Ψ c i = 0 :=
  ncvsWeights_eq_zero_of_weight_eq_zero
    (w := fun j ↦ oneSidedWeightKernel d Ωplus W (x j) X)
    (oneSidedWeightKernel_of_notMem W hi X) hΨi c

/-- Under `IsInterfacePartition Ω Ωplus Ωminus`, `ncvsWeights` with `oneSidedWeightKernel` vanishes
on `Ωminus` whenever `Ψ i = 0`. -/
theorem IsInterfacePartition.ncvsWeights_eq_zero {d : ℕ} {ι : Type*} [Fintype ι]
    {Ω Ωplus Ωminus : Set (EuclideanSpace ℝ (Fin d))} (h : IsInterfacePartition Ω Ωplus Ωminus)
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d))
    {Ψ : ι → ℝ} {i : ι} (hΨi : Ψ i = 0) (hi : x i ∈ Ωminus) (c : ℝ) :
    ncvsWeights (fun j ↦ oneSidedWeightKernel d Ωplus W (x j) X) Ψ c i = 0 :=
  ncvsWeights_oneSidedWeightKernel_eq_zero_of_notMem Ωplus W x X hΨi
    (h.notMem_left_of_mem_right hi) c

end OneSidednessPreservation

/-! ### 3. Denominator and Discrete Moment Identities -/

section DenominatorAndMoments

/-- Denominator identity $\sum_j (\Psi_j + c w_j) = 1 + c \sum_j w_j$ when $\sum_j \Psi_j = 1$
(`\label{eqn_psim_restricted}`, `MLSTheory.tex` line 246). -/
theorem sum_add_mul_weight_eq_one_add {ι : Type*} [Fintype ι]
    (w : ι → ℝ) {Ψ : ι → ℝ} (hm0 : ∑ j : ι, Ψ j = 1) (c : ℝ) :
    ∑ j : ι, (Ψ j + c * w j) = 1 + c * ∑ j : ι, w j := by
  rw [Finset.sum_add_distrib, hm0, ← Finset.mul_sum]

/-- Explicit `1 + c * ∑ j, w j` component formula for `ncvsWeights` when `∑ j, Ψ j = 1`. -/
theorem ncvsWeights_eq_div_one_add {ι : Type*} [Fintype ι]
    (w : ι → ℝ) {Ψ : ι → ℝ} (hm0 : ∑ j : ι, Ψ j = 1) (c : ℝ) (i : ι) :
    ncvsWeights w Ψ c i = (Ψ i + c * w i) / (1 + c * ∑ j : ι, w j) := by
  rw [ncvsWeights_apply, sum_add_mul_weight_eq_one_add w hm0 c]

private lemma sum_heavisideBody_eq_card_filter {d : ℕ} {ι : Type*} [Fintype ι]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) [DecidablePred (· ∈ Ωplus)]
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    ∑ j : ι, heavisideBody Ωplus (x j) =
      (Finset.univ.filter (fun j : ι ↦ x j ∈ Ωplus)).card := by
  have hterm : ∀ j : ι, heavisideBody Ωplus (x j) = if x j ∈ Ωplus then (1 : ℝ) else 0 := fun j ↦ by
    by_cases hj : x j ∈ Ωplus <;> simp [hj]
  simp_rw [hterm, Finset.sum_boole]

/-- CVS denominator identity
$\sum_j (\Psi_j + c H(\mathbf{x}_j)) = 1 + c N^+$ where
$N^+ = \#\{j \mid \mathbf{x}_j \in \Omega_b^+\}$ (`MLSTheory.tex` lines 242–246, 268). -/
theorem sum_add_mul_heavisideBody_eq_one_add {d : ℕ} {ι : Type*} [Fintype ι]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) [DecidablePred (· ∈ Ωplus)]
    (x : ι → EuclideanSpace ℝ (Fin d)) {Ψ : ι → ℝ} (hm0 : ∑ j : ι, Ψ j = 1) (c : ℝ) :
    ∑ j : ι, (Ψ j + c * heavisideBody Ωplus (x j)) =
      1 + c * (Finset.univ.filter (fun j : ι ↦ x j ∈ Ωplus)).card := by
  rw [sum_add_mul_weight_eq_one_add _ hm0 c, sum_heavisideBody_eq_card_filter]

/-- Explicit `1 + c * N^+` component formula for `cvsWeights` when `∑ j, Ψ j = 1`. -/
theorem cvsWeights_eq_div_one_add {d : ℕ} {ι : Type*} [Fintype ι]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) [DecidablePred (· ∈ Ωplus)]
    (x : ι → EuclideanSpace ℝ (Fin d)) {Ψ : ι → ℝ} (hm0 : ∑ j : ι, Ψ j = 1) (c : ℝ) (i : ι) :
    cvsWeights Ωplus x Ψ c i =
      (Ψ i + c * heavisideBody Ωplus (x i)) /
        (1 + c * (Finset.univ.filter (fun j : ι ↦ x j ∈ Ωplus)).card) := by
  rw [cvsWeights_apply, sum_add_mul_heavisideBody_eq_one_add Ωplus x hm0 c]

/-- **Universal zeroth-moment preservation for `ncvsWeights`**: whenever `∑ j, Ψ j = 1` and
`1 + c * ∑ j, w j ≠ 0`, `∑ i, ncvsWeights w Ψ c i = 1`. -/
theorem sum_ncvsWeights_eq_one {ι : Type*} [Fintype ι]
    (w : ι → ℝ) {Ψ : ι → ℝ} (hm0 : ∑ j : ι, Ψ j = 1) {c : ℝ}
    (hc : 1 + c * ∑ j : ι, w j ≠ 0) :
    ∑ i : ι, ncvsWeights w Ψ c i = 1 := by
  simp_rw [ncvsWeights_eq_div_one_add w hm0 c _]
  rw [← Finset.sum_div, sum_add_mul_weight_eq_one_add w hm0 c, div_self hc]

/-- **Universal zeroth-moment preservation for `cvsWeights`**: whenever `∑ j, Ψ j = 1` and
`1 + c * N^+ ≠ 0`, `∑ i, cvsWeights Ωplus x Ψ c i = 1`. -/
theorem sum_cvsWeights_eq_one {d : ℕ} {ι : Type*} [Fintype ι]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) [DecidablePred (· ∈ Ωplus)]
    (x : ι → EuclideanSpace ℝ (Fin d)) {Ψ : ι → ℝ} (hm0 : ∑ j : ι, Ψ j = 1) {c : ℝ}
    (hc : 1 + c * (Finset.univ.filter (fun j : ι ↦ x j ∈ Ωplus)).card ≠ 0) :
    ∑ i : ι, cvsWeights Ωplus x Ψ c i = 1 := by
  apply sum_ncvsWeights_eq_one (fun j ↦ heavisideBody Ωplus (x j)) hm0
  rwa [sum_heavisideBody_eq_card_filter]

private lemma sum_mul_ncvsWeights_eq {ι : Type*} [Fintype ι]
    (g w : ι → ℝ) {Ψ : ι → ℝ} (hm0 : ∑ j : ι, Ψ j = 1) (c : ℝ) :
    ∑ i : ι, g i * ncvsWeights w Ψ c i =
      ((∑ i : ι, g i * Ψ i) + c * ∑ i : ι, g i * w i) / (1 + c * ∑ i : ι, w i) := by
  have hterm : ∀ i : ι, g i * ncvsWeights w Ψ c i =
      (g i * Ψ i + c * (g i * w i)) / (1 + c * ∑ j : ι, w j) := fun i ↦ by
    rw [ncvsWeights_eq_div_one_add w hm0 c i]; ring
  simp_rw [hterm]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Shifted matrix moment formula (`\label{eqn_psim_ws}`, `MLSTheory.tex` line 250)**:
$A \boldsymbol{\Psi}^m_{\mathrm{NCVS}} = (P(\mathbf{X}) + c (A \mathbf{w})) /
(1 + c \sum_i w_i)$ whenever $\sum_j \Psi_j = 1$ and $A \boldsymbol{\Psi} = P(\mathbf{X})$. -/
theorem basisMatrix_mulVec_ncvsWeights {α κ ι : Type*} [Fintype ι]
    (p : κ → α → ℝ) (x : ι → α) (X : α) (w : ι → ℝ) {Ψ : ι → ℝ}
    (hm0 : ∑ j : ι, Ψ j = 1)
    (hrep : MovingLeastSquares.basisMatrix p x *ᵥ Ψ = MovingLeastSquares.targetVec p X) (c : ℝ) :
    MovingLeastSquares.basisMatrix p x *ᵥ ncvsWeights w Ψ c =
      fun j ↦ (MovingLeastSquares.targetVec p X j +
        (c • (MovingLeastSquares.basisMatrix p x *ᵥ w)) j) /
          (1 + c * ∑ i : ι, w i) := by
  ext j
  have hj := congrFun hrep j
  simp only [Matrix.mulVec, dotProduct, MovingLeastSquares.basisMatrix_apply,
    MovingLeastSquares.targetVec_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
  rw [sum_mul_ncvsWeights_eq (fun i ↦ p j (x i)) w hm0 c, hj]

/-- **Centered first-moment formula for `ncvsWeights` (`\label{eqn_pm_restricted}`,
`MLSTheory.tex` lines 262–266)**: when $\sum_j \Psi_j = 1$ and
$\sum_i (x_{i,a} - X_a) \Psi_i = 0$, the shifted centered first moment equals
$(c \sum_i (x_{i,a} - X_a) w_i) / (1 + c \sum_i w_i)$. -/
theorem sum_sub_mul_ncvsWeights_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d))
    (w : ι → ℝ) {Ψ : ι → ℝ} (hm0 : ∑ j : ι, Ψ j = 1)
    (hm1 : ∀ a : Fin d, ∑ i : ι, (x i a - X a) * Ψ i = 0) (c : ℝ) (a : Fin d) :
    ∑ i : ι, (x i a - X a) * ncvsWeights w Ψ c i =
      (c * ∑ i : ι, (x i a - X a) * w i) / (1 + c * ∑ i : ι, w i) := by
  rw [sum_mul_ncvsWeights_eq (fun i ↦ x i a - X a) w hm0 c, hm1 a, zero_add]

/-- **Centered first-moment formula for `cvsWeights` (`MLSTheory.tex` line 268)**:
specialization of `sum_sub_mul_ncvsWeights_eq` to `heavisideBody Ωplus (x i)`. -/
theorem sum_sub_mul_cvsWeights_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) [DecidablePred (· ∈ Ωplus)]
    (x : ι → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d))
    {Ψ : ι → ℝ} (hm0 : ∑ j : ι, Ψ j = 1)
    (hm1 : ∀ a : Fin d, ∑ i : ι, (x i a - X a) * Ψ i = 0) (c : ℝ) (a : Fin d) :
    ∑ i : ι, (x i a - X a) * cvsWeights Ωplus x Ψ c i =
      (c * ∑ i ∈ Finset.univ.filter (fun i : ι ↦ x i ∈ Ωplus), (x i a - X a)) /
        (1 + c * (Finset.univ.filter (fun j : ι ↦ x j ∈ Ωplus)).card) := by
  have hsum : ∑ i : ι, (x i a - X a) * heavisideBody Ωplus (x i) =
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ x i ∈ Ωplus), (x i a - X a) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i ∈ Ωplus <;> simp [hi]
  rw [← ncvsWeights_of_heaviside_eq_cvsWeights,
    sum_sub_mul_ncvsWeights_eq x X _ hm0 hm1 c a, hsum, sum_heavisideBody_eq_card_filter]

/-- **Loss of linear polynomial reproduction in general (`MLSTheory.tex` lines 273–277).**
Whenever `c ≠ 0`, `1 + c * ∑ i, w i ≠ 0`, and `∑ i, (x i a - X a) * w i ≠ 0`, the shifted
centered first moment of `ncvsWeights` is strictly nonzero. -/
theorem ncvsWeights_first_moment_ne_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d))
    (w : ι → ℝ) {Ψ : ι → ℝ} (hm0 : ∑ j : ι, Ψ j = 1)
    (hm1 : ∀ a : Fin d, ∑ i : ι, (x i a - X a) * Ψ i = 0)
    {c : ℝ} (hc0 : c ≠ 0) (hc : 1 + c * ∑ i : ι, w i ≠ 0)
    {a : Fin d} (hw_mom : ∑ i : ι, (x i a - X a) * w i ≠ 0) :
    ∑ i : ι, (x i a - X a) * ncvsWeights w Ψ c i ≠ 0 := by
  rw [sum_sub_mul_ncvsWeights_eq x X w hm0 hm1 c a]
  exact div_ne_zero (mul_ne_zero hc0 hw_mom) hc

end DenominatorAndMoments

/-! ### 4. Exact Minimum Nonnegativity Thresholds and Reversion (`MLSTheory.tex` lines 283–284) -/

section MinimumShiftThresholds

/-- Minimum nonnegative CVS shift parameter $c_{\mathrm{CVS}} = |\min(0, \min_{\mathbf{x}_i \in
\Omega_b^+} \Psi_i)| = \max(0, -\inf_{\mathbf{x}_i \in \Omega_b^+} \Psi_i)$
(`MLSTheory.tex` lines 283–284). -/
noncomputable def minCvsShift {d : ℕ} {ι : Type*}
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) (x : ι → EuclideanSpace ℝ (Fin d))
    (Ψ : ι → ℝ) : ℝ :=
  sSup (insert (0 : ℝ) ((fun i : ι ↦ -Ψ i) '' {i : ι | x i ∈ Ωplus}))

/-- Definitional formula for `Papers.arxiv_2104_07738.minCvsShift`. -/
theorem minCvsShift_def {d : ℕ} {ι : Type*}
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) (x : ι → EuclideanSpace ℝ (Fin d))
    (Ψ : ι → ℝ) :
    minCvsShift Ωplus x Ψ =
      sSup (insert (0 : ℝ) ((fun i : ι ↦ -Ψ i) '' {i : ι | x i ∈ Ωplus})) := rfl

private lemma minCvsShift_bddAbove {d : ℕ} {ι : Type*} [Finite ι]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) (x : ι → EuclideanSpace ℝ (Fin d))
    (Ψ : ι → ℝ) :
    BddAbove (insert (0 : ℝ) ((fun i : ι ↦ -Ψ i) '' {i : ι | x i ∈ Ωplus})) :=
  (((Set.toFinite {i : ι | x i ∈ Ωplus}).image (fun i ↦ -Ψ i)).insert 0).bddAbove

private lemma minCvsShift_nonempty {d : ℕ} {ι : Type*}
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) (x : ι → EuclideanSpace ℝ (Fin d))
    (Ψ : ι → ℝ) :
    (insert (0 : ℝ) ((fun i : ι ↦ -Ψ i) '' {i : ι | x i ∈ Ωplus})).Nonempty :=
  ⟨0, Set.mem_insert 0 _⟩

/-- `minCvsShift` is always nonnegative (`0 ≤ minCvsShift Ωplus x Ψ`). -/
theorem minCvsShift_nonneg {d : ℕ} {ι : Type*} [Finite ι]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) (x : ι → EuclideanSpace ℝ (Fin d))
    (Ψ : ι → ℝ) :
    0 ≤ minCvsShift Ωplus x Ψ :=
  le_csSup (minCvsShift_bddAbove Ωplus x Ψ) (Set.mem_insert 0 _)

private lemma neg_le_minCvsShift {d : ℕ} {ι : Type*} [Finite ι]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) (x : ι → EuclideanSpace ℝ (Fin d))
    (Ψ : ι → ℝ) {i : ι} (hi : x i ∈ Ωplus) :
    -Ψ i ≤ minCvsShift Ωplus x Ψ :=
  le_csSup (minCvsShift_bddAbove Ωplus x Ψ) (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩)

/-- **CVS nonnegativity above `minCvsShift` (`MLSTheory.tex` lines 283–284).**
Whenever `Ψ` is nonnegative outside `Ωplus` (in particular, vanishes on `Ωminus`),
`minCvsShift Ωplus x Ψ ≤ c`, and the normalization denominator is positive, every
`cvsWeights Ωplus x Ψ c i` is nonnegative. -/
theorem cvsWeights_nonneg_of_minCvsShift_le {d : ℕ} {ι : Type*} [Fintype ι]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) (x : ι → EuclideanSpace ℝ (Fin d))
    {Ψ : ι → ℝ} (hΨ_out : ∀ i : ι, x i ∉ Ωplus → 0 ≤ Ψ i)
    {c : ℝ} (hc : minCvsShift Ωplus x Ψ ≤ c)
    (hden : 0 < ∑ j : ι, (Ψ j + c * heavisideBody Ωplus (x j))) (i : ι) :
    0 ≤ cvsWeights Ωplus x Ψ c i := by
  rw [cvsWeights_apply]
  refine div_nonneg ?_ hden.le
  by_cases hi : x i ∈ Ωplus
  · have hneg := neg_le_minCvsShift Ωplus x Ψ hi
    rw [heavisideBody_of_mem hi, mul_one]
    linarith
  · rw [heavisideBody_of_notMem hi, mul_zero, add_zero]
    exact hΨ_out i hi

/-- **Exact minimality of `minCvsShift` (`MLSTheory.tex` line 284).** Any shift `c ≥ 0` with
positive denominator making all `cvsWeights` nonnegative satisfies `minCvsShift Ωplus x Ψ ≤ c`. -/
theorem minCvsShift_le_of_cvsWeights_nonneg {d : ℕ} {ι : Type*} [Fintype ι]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) (x : ι → EuclideanSpace ℝ (Fin d))
    (Ψ : ι → ℝ) {c : ℝ} (hc0 : 0 ≤ c)
    (hden : 0 < ∑ j : ι, (Ψ j + c * heavisideBody Ωplus (x j)))
    (hnonneg : ∀ i : ι, 0 ≤ cvsWeights Ωplus x Ψ c i) :
    minCvsShift Ωplus x Ψ ≤ c := by
  rw [minCvsShift_def, csSup_le_iff (minCvsShift_bddAbove Ωplus x Ψ)
    (minCvsShift_nonempty Ωplus x Ψ)]
  rintro r (rfl | ⟨i, hi, rfl⟩)
  · exact hc0
  · have hnum : 0 ≤ Ψ i + c * heavisideBody Ωplus (x i) :=
      (div_nonneg_iff.mp (hnonneg i)).resolve_right (fun h ↦ not_lt_of_ge h.2 hden) |>.1
    rw [heavisideBody_of_mem hi, mul_one] at hnum
    linarith

/-- **CVS reversion when `Ψ ≥ 0` (`MLSTheory.tex` line 294).** When `∑ j, Ψ j = 1` and
`∀ i, 0 ≤ Ψ i`, `minCvsShift` equals `0` and `cvsWeights` at `c = 0` (and `c = minCvsShift`)
reverts identically to `Ψ`. -/
theorem minCvsShift_eq_zero_and_cvsWeights_eq_self_of_nonneg {d : ℕ} {ι : Type*} [Fintype ι]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) (x : ι → EuclideanSpace ℝ (Fin d))
    {Ψ : ι → ℝ} (hm0 : ∑ j : ι, Ψ j = 1) (hΨ : ∀ i : ι, 0 ≤ Ψ i) :
    minCvsShift Ωplus x Ψ = 0 ∧
      cvsWeights Ωplus x Ψ 0 = Ψ ∧
      cvsWeights Ωplus x Ψ (minCvsShift Ωplus x Ψ) = Ψ := by
  have hle0 : minCvsShift Ωplus x Ψ ≤ 0 := by
    rw [minCvsShift_def, csSup_le_iff (minCvsShift_bddAbove Ωplus x Ψ)
      (minCvsShift_nonempty Ωplus x Ψ)]
    rintro r (rfl | ⟨i, _, rfl⟩)
    · exact le_rfl
    · exact neg_nonpos.mpr (hΨ i)
  have h0 : minCvsShift Ωplus x Ψ = 0 := le_antisymm hle0 (minCvsShift_nonneg Ωplus x Ψ)
  have hrev : cvsWeights Ωplus x Ψ 0 = Ψ := by
    ext i
    simp [cvsWeights_apply, hm0]
  exact ⟨h0, hrev, h0 ▸ hrev⟩

/-- Minimum nonnegative NCVS shift parameter $c_{\mathrm{NCVS}} = |\min(0, \min_{w_i > 0}
\mathcal{L}_i)| = \max(0, -\inf_{w_i > 0} \mathcal{L}_i)$ (`MLSTheory.tex` lines 284, 294). -/
noncomputable def minNcvsShift {ι : Type*} (w L : ι → ℝ) : ℝ :=
  sSup (insert (0 : ℝ) ((fun i : ι ↦ -L i) '' {i : ι | 0 < w i}))

/-- Definitional formula for `Papers.arxiv_2104_07738.minNcvsShift`. -/
theorem minNcvsShift_def {ι : Type*} (w L : ι → ℝ) :
    minNcvsShift w L = sSup (insert (0 : ℝ) ((fun i : ι ↦ -L i) '' {i : ι | 0 < w i})) := rfl

private lemma minNcvsShift_bddAbove {ι : Type*} [Finite ι] (w L : ι → ℝ) :
    BddAbove (insert (0 : ℝ) ((fun i : ι ↦ -L i) '' {i : ι | 0 < w i})) :=
  (((Set.toFinite {i : ι | 0 < w i}).image (fun i ↦ -L i)).insert 0).bddAbove

private lemma minNcvsShift_nonempty {ι : Type*} (w L : ι → ℝ) :
    (insert (0 : ℝ) ((fun i : ι ↦ -L i) '' {i : ι | 0 < w i})).Nonempty :=
  ⟨0, Set.mem_insert 0 _⟩

/-- `minNcvsShift` is always nonnegative (`0 ≤ minNcvsShift w L`). -/
theorem minNcvsShift_nonneg {ι : Type*} [Finite ι] (w L : ι → ℝ) :
    0 ≤ minNcvsShift w L :=
  le_csSup (minNcvsShift_bddAbove w L) (Set.mem_insert 0 _)

private lemma neg_le_minNcvsShift {ι : Type*} [Finite ι] (w L : ι → ℝ)
    {i : ι} (hwi : 0 < w i) :
    -L i ≤ minNcvsShift w L :=
  le_csSup (minNcvsShift_bddAbove w L) (Set.mem_insert_of_mem _ ⟨i, hwi, rfl⟩)

/-- **NCVS nonnegativity above `minNcvsShift` (`MLSTheory.tex` lines 284, 294).**
Whenever `0 ≤ w i`, `Ψ i = w i * L i`, `minNcvsShift w L ≤ c`, and the normalization denominator
is positive, every `ncvsWeights w Ψ c i` is nonnegative. -/
theorem ncvsWeights_nonneg_of_minNcvsShift_le {ι : Type*} [Fintype ι]
    {w : ι → ℝ} (hw : ∀ i : ι, 0 ≤ w i) (Ψ L : ι → ℝ)
    (hΨ : ∀ i : ι, Ψ i = w i * L i) {c : ℝ} (hc : minNcvsShift w L ≤ c)
    (hden : 0 < ∑ j : ι, (Ψ j + c * w j)) (i : ι) :
    0 ≤ ncvsWeights w Ψ c i := by
  rw [(ncvsWeights_eq_mul_factorVec w Ψ L hΨ c i).2]
  refine div_nonneg ?_ hden.le
  rcases eq_or_lt_of_le (hw i) with hwi0 | hwi_pos
  · rw [← hwi0, zero_mul]
  · have hneg := neg_le_minNcvsShift w L hwi_pos
    exact mul_nonneg hwi_pos.le (by linarith)

/-- **Exact minimality of `minNcvsShift` (`MLSTheory.tex` line 284).** Any shift `c ≥ 0` with
positive denominator making all `ncvsWeights` nonnegative satisfies `minNcvsShift w L ≤ c`. -/
theorem minNcvsShift_le_of_ncvsWeights_nonneg {ι : Type*} [Fintype ι]
    (w Ψ L : ι → ℝ) (hΨ : ∀ i : ι, Ψ i = w i * L i) {c : ℝ} (hc0 : 0 ≤ c)
    (hden : 0 < ∑ j : ι, (Ψ j + c * w j))
    (hnonneg : ∀ i : ι, 0 ≤ ncvsWeights w Ψ c i) :
    minNcvsShift w L ≤ c := by
  rw [minNcvsShift_def, csSup_le_iff (minNcvsShift_bddAbove w L) (minNcvsShift_nonempty w L)]
  rintro r (rfl | ⟨i, hwi, rfl⟩)
  · exact hc0
  · have hmul : 0 ≤ w i * (L i + c) := by
      rw [← (ncvsWeights_eq_mul_factorVec w Ψ L hΨ c i).1]
      exact (div_nonneg_iff.mp (hnonneg i)).resolve_right (fun h ↦ not_lt_of_ge h.2 hden) |>.1
    have hLc : 0 ≤ L i + c := nonneg_of_mul_nonneg_right hmul hwi
    linarith

/-- **NCVS reversion when `L ≥ 0` on active support (`MLSTheory.tex` line 294).** When
`∑ j, Ψ j = 1` and `0 ≤ L i` whenever `0 < w i`, `minNcvsShift w L` equals `0` and `ncvsWeights`
at `c = 0` (and `c = minNcvsShift w L`) reverts identically to `Ψ`. -/
theorem minNcvsShift_eq_zero_and_ncvsWeights_eq_self_of_nonneg {ι : Type*} [Fintype ι]
    (w : ι → ℝ) {Ψ : ι → ℝ} (hm0 : ∑ j : ι, Ψ j = 1) (L : ι → ℝ)
    (hL : ∀ i : ι, 0 < w i → 0 ≤ L i) :
    minNcvsShift w L = 0 ∧
      ncvsWeights w Ψ 0 = Ψ ∧
      ncvsWeights w Ψ (minNcvsShift w L) = Ψ := by
  have hle0 : minNcvsShift w L ≤ 0 := by
    rw [minNcvsShift_def, csSup_le_iff (minNcvsShift_bddAbove w L) (minNcvsShift_nonempty w L)]
    rintro r (rfl | ⟨i, hwi, rfl⟩)
    · exact le_rfl
    · exact neg_nonpos.mpr (hL i hwi)
  have h0 : minNcvsShift w L = 0 := le_antisymm hle0 (minNcvsShift_nonneg w L)
  have hrev : ncvsWeights w Ψ 0 = Ψ := by
    ext i
    simp [ncvsWeights_apply, hm0]
  exact ⟨h0, hrev, h0 ▸ hrev⟩

/-- **NCVS elimination of off-grid one-sided `peskin4Kernel` undershoots (`MLSTheory.tex`
lines 283–284, 294, Figure 3e).** On any off-grid half-space stencil where unshifted one-sided
`peskin4Kernel` weights suffer negative tail undershoots
(`peskin4_oneSided_exists_neg_and_overshoot_of_offGrid`), the minimum NCVS shift
`c* = minNcvsShift w L` is strictly positive, keeps the denominator positive, preserves
one-sidedness on `Ωplusᶜ`, sums to `1`, and restores nonnegativity `0 ≤ ncvsWeights w Ψ c* idx`
across every grid node. -/
theorem peskin4_oneSided_minNcvsShift_pos_and_nonneg {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x0 X : EuclideanSpace ℝ (Fin (d + 1))) (hoff : ∀ k : ℤ, X 0 ≠ x0 0 + (k : ℝ) * h)
    (s : Fin (d + 1) → Finset ℤ)
    (hs : ∀ a : Fin (d + 1), ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < 2 → k ∈ s a) :
    let Ωplus := halfSpaceRegion (d + 1) (euclidBasisVec (d + 1) 0) X
    let x := fun idx : ↥(Fintype.piFinset s) ↦ uniformGridCenter (d + 1) x0 h idx.1
    let w := fun idx : ↥(Fintype.piFinset s) ↦
      oneSidedWeightKernel (d + 1) Ωplus (tensorKernelWeight (d + 1) peskin4Kernel h) (x idx) X
    let L := MovingLeastSquares.factorVec (MovingLeastSquares.centeredLinearBasis (d + 1) X) x w X
    let Ψ := oneSidedGeneratingVec Ωplus (tensorKernelWeight (d + 1) peskin4Kernel h) x X
    let cStar := minNcvsShift w L
    0 < cStar ∧
      0 < (∑ idx : ↥(Fintype.piFinset s), (Ψ idx + cStar * w idx)) ∧
      (∑ idx : ↥(Fintype.piFinset s), ncvsWeights w Ψ cStar idx = 1) ∧
      (∀ idx : ↥(Fintype.piFinset s), x idx ∉ Ωplus → ncvsWeights w Ψ cStar idx = 0) ∧
      (∀ idx : ↥(Fintype.piFinset s), 0 ≤ ncvsWeights w Ψ cStar idx) := by
  intro Ωplus x w L Ψ cStar
  obtain ⟨⟨idx₀, hneg₀⟩, _, _⟩ :=
    peskin4_oneSided_exists_neg_and_overshoot_of_offGrid hh x0 X hoff s hs
  have hprod_neg : w idx₀ * L idx₀ < 0 := hneg₀
  have hw_nonneg : ∀ idx : ↥(Fintype.piFinset s), 0 ≤ w idx := fun idx ↦
    oneSidedWeightKernel_nonneg _ (fun y Y ↦ tensorKernelWeight_nonneg peskin4Kernel_nonneg h y Y)
      (x idx) X
  have hw₀_pos : 0 < w idx₀ := by
    refine lt_of_le_of_ne (hw_nonneg idx₀) fun h0 ↦ ?_
    rw [← h0, zero_mul] at hprod_neg
    exact lt_irrefl 0 hprod_neg
  have hL₀_neg : L idx₀ < 0 := neg_of_mul_neg_right hprod_neg hw₀_pos.le
  have hcStar_pos : 0 < cStar :=
    lt_of_lt_of_le (neg_pos.mpr hL₀_neg) (neg_le_minNcvsShift w L hw₀_pos)
  have hG := posDef_oneSided_gramMatrix_peskin4_halfSpace hh x0 X (euclidBasisVec (d + 1) 0) s hs
  have hm0 : ∑ idx : ↥(Fintype.piFinset s), Ψ idx = 1 := sum_oneSidedGeneratingVec_eq_one hG.isUnit
  have hden_pos : 0 < ∑ idx : ↥(Fintype.piFinset s), (Ψ idx + cStar * w idx) := by
    rw [sum_add_mul_weight_eq_one_add w hm0 cStar]
    have hsumw : 0 ≤ ∑ idx : ↥(Fintype.piFinset s), w idx :=
      Finset.sum_nonneg fun idx _ ↦ hw_nonneg idx
    linarith [mul_nonneg hcStar_pos.le hsumw]
  have hden_one_add_ne : 1 + cStar * ∑ idx : ↥(Fintype.piFinset s), w idx ≠ 0 := by
    rw [← sum_add_mul_weight_eq_one_add w hm0 cStar]
    exact hden_pos.ne'
  refine ⟨hcStar_pos, hden_pos, sum_ncvsWeights_eq_one w hm0 hden_one_add_ne, ?_, ?_⟩
  · intro idx hnot
    exact ncvsWeights_oneSidedWeightKernel_eq_zero_of_notMem Ωplus
      (tensorKernelWeight (d + 1) peskin4Kernel h) x X
      (oneSidedGeneratingVec_eq_zero_of_notMem Ωplus _ x X hnot) hnot cStar
  · exact ncvsWeights_nonneg_of_minNcvsShift_le hw_nonneg Ψ L (fun _ ↦ rfl) le_rfl hden_pos

end MinimumShiftThresholds

/-! ### 5. CVS vs NCVS Monotonicity and Tail Decay -/

section CvsNcvsComparison

/-- **NCVS radial decay / order preservation (`\label{sec_cvs_ncvs_perf}`, `MLSTheory.tex`
lines 367–368).** For `0 ≤ c` and positive denominator `1 + c * ∑ k, w k > 0`, `ncvsWeights`
preserves the ordering `w j ≤ w i` and `Ψ j ≤ Ψ i`: nodes farther from the marker with smaller
input weight `w j ≤ w i` and smaller unshifted weight `Ψ j ≤ Ψ i` receive smaller mollified
weight `ncvsWeights w Ψ c j ≤ ncvsWeights w Ψ c i`. -/
theorem ncvsWeights_le_of_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) {Ψ : ι → ℝ} (hm0 : ∑ k : ι, Ψ k = 1) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : 0 < 1 + c * ∑ k : ι, w k)
    {i j : ι} (hw_le : w j ≤ w i) (hΨ_le : Ψ j ≤ Ψ i) :
    ncvsWeights w Ψ c j ≤ ncvsWeights w Ψ c i := by
  rw [ncvsWeights_eq_div_one_add w hm0 c j, ncvsWeights_eq_div_one_add w hm0 c i]
  exact div_le_div_of_nonneg_right (by nlinarith) hc.le

/-- **Zero NCVS tail weight vs strictly positive CVS tail weight (`\label{sec_cvs_ncvs_perf}`,
`MLSTheory.tex` lines 367–370).** At an exterior fluid tail node `j` (`x j ∈ Ωplus`) outside the
kernel support where `w j = 0` and `Ψ j = 0`, for any `c > 0` with `1 + c * N^+ > 0`,
`ncvsWeights w Ψ c j = 0` whereas `cvsWeights Ωplus x Ψ c j = c / (1 + c * N^+) > 0`. -/
theorem ncvsWeights_eq_zero_lt_cvsWeights_at_tail {d : ℕ} {ι : Type*} [Fintype ι]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) [DecidablePred (· ∈ Ωplus)]
    (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) {Ψ : ι → ℝ} (hm0 : ∑ k : ι, Ψ k = 1)
    {c : ℝ} (hc0 : 0 < c)
    (hc : 0 < 1 + c * (Finset.univ.filter (fun k : ι ↦ x k ∈ Ωplus)).card)
    {j : ι} (hxj : x j ∈ Ωplus) (hwj : w j = 0) (hΨj : Ψ j = 0) :
    ncvsWeights w Ψ c j = 0 ∧
      0 < cvsWeights Ωplus x Ψ c j ∧
      cvsWeights Ωplus x Ψ c j =
        c / (1 + c * (Finset.univ.filter (fun k : ι ↦ x k ∈ Ωplus)).card) ∧
      ncvsWeights w Ψ c j < cvsWeights Ωplus x Ψ c j := by
  have hncvs : ncvsWeights w Ψ c j = 0 := ncvsWeights_eq_zero_of_weight_eq_zero hwj hΨj c
  have hcvs : cvsWeights Ωplus x Ψ c j =
      c / (1 + c * (Finset.univ.filter (fun k : ι ↦ x k ∈ Ωplus)).card) := by
    rw [cvsWeights_eq_div_one_add Ωplus x hm0 c j, hΨj, heavisideBody_of_mem hxj, zero_add, mul_one]
  have hcvs_pos : 0 < cvsWeights Ωplus x Ψ c j := by
    rw [hcvs]
    exact div_pos hc0 hc
  exact ⟨hncvs, hcvs_pos, hcvs, hncvs.symm ▸ hcvs_pos⟩

/-- **Non-monotonicity of CVS weights at exterior tail nodes (`MLSTheory.tex` lines 367–370).**
If an interior fluid node `i` (`x i ∈ Ωplus`) has `Ψ i < 0` while a far-away exterior fluid tail
node `j` (`x j ∈ Ωplus`) has `Ψ j = 0`, then `cvsWeights Ωplus x Ψ c i < cvsWeights Ωplus x Ψ c j`
whenever `1 + c * N^+ > 0`. -/
theorem cvsWeights_lt_at_tail_of_neg {d : ℕ} {ι : Type*} [Fintype ι]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d))) [DecidablePred (· ∈ Ωplus)]
    (x : ι → EuclideanSpace ℝ (Fin d)) {Ψ : ι → ℝ} (hm0 : ∑ k : ι, Ψ k = 1) (c : ℝ)
    (hc : 0 < 1 + c * (Finset.univ.filter (fun k : ι ↦ x k ∈ Ωplus)).card)
    {i j : ι} (hxi : x i ∈ Ωplus) (hxj : x j ∈ Ωplus) (hΨi : Ψ i < 0) (hΨj : Ψ j = 0) :
    cvsWeights Ωplus x Ψ c i < cvsWeights Ωplus x Ψ c j := by
  rw [cvsWeights_eq_div_one_add Ωplus x hm0 c i, cvsWeights_eq_div_one_add Ωplus x hm0 c j,
    heavisideBody_of_mem hxi, heavisideBody_of_mem hxj, hΨj]
  exact div_lt_div_of_pos_right (by linarith) hc

/-- **1D half-space radial monotonicity of `ncvsWeights`.** On a 1D right half-space weight
distribution (`∀ k, 0 < w k → X 0 ≤ x k 0`) with nonnegative weights `0 ≤ w k` antitone in
distance (`X 0 ≤ x i 0 → x i 0 ≤ x j 0 → w j ≤ w i`) and invertible linear MLS Gram matrix, the
Lagrange slope is nonpositive, making `factorVec` antitone and guaranteeing
`ncvsWeights w Ψ c j ≤ ncvsWeights w Ψ c i` whenever `X 0 ≤ x i 0 ≤ x j 0` and
`minNcvsShift w L ≤ c`, without assuming `Ψ j ≤ Ψ i`. -/
theorem ncvsWeights_le_of_antitone_halfSpace_1d {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin 1)) (X : EuclideanSpace ℝ (Fin 1)) {w : ι → ℝ}
    (hw : ∀ k : ι, 0 ≤ w k) (hsupp : ∀ k : ι, 0 < w k → X 0 ≤ x k 0)
    (hw_anti : ∀ i j : ι, X 0 ≤ x i 0 → x i 0 ≤ x j 0 → w j ≤ w i)
    (hG : IsUnit (MovingLeastSquares.gramMatrix (MovingLeastSquares.centeredLinearBasis 1 X) x w))
    {c : ℝ}
    (hc : minNcvsShift w
      (MovingLeastSquares.factorVec (MovingLeastSquares.centeredLinearBasis 1 X) x w X) ≤ c) :
    ∀ i j : ι, X 0 ≤ x i 0 → x i 0 ≤ x j 0 →
      ncvsWeights w
          (MovingLeastSquares.generatingVec (MovingLeastSquares.centeredLinearBasis 1 X) x w X)
          c j ≤
        ncvsWeights w
          (MovingLeastSquares.generatingVec (MovingLeastSquares.centeredLinearBasis 1 X) x w X)
          c i := by
  set p := MovingLeastSquares.centeredLinearBasis 1 X
  set G := MovingLeastSquares.gramMatrix p x w
  set lam := MovingLeastSquares.multipliers p x w X
  set L := MovingLeastSquares.factorVec p x w X
  set Ψ := MovingLeastSquares.generatingVec p x w X
  have hGpos : G.PosDef := (MovingLeastSquares.posDef_gramMatrix_iff_isUnit p x hw).mpr hG
  have hGsymm : G 1 0 = G 0 1 := by
    have hs := congrFun (congrFun (MovingLeastSquares.isSymm_gramMatrix p x w).eq 0) 1
    simpa [G, Matrix.transpose_apply] using hs
  have hG00_pos : 0 < G 0 0 := by
    have hq := hGpos.dotProduct_mulVec_pos (x := Pi.single (0 : Fin 2) (1 : ℝ))
      (by intro h0; have := congrFun h0 0; simp at this)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hq
  have hG01_nonneg : 0 ≤ G 0 1 := by
    simp only [G, p, MovingLeastSquares.gramMatrix_apply,
      MovingLeastSquares.centeredLinearBasis_zero, MovingLeastSquares.centeredLinearBasis_one,
      one_mul]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rcases (hw k).eq_or_lt with hk0 | hkpos
    · rw [← hk0, mul_zero]
    · exact mul_nonneg (sub_nonneg.mpr (hsupp k hkpos)) hkpos.le
  have hdet_pos : 0 < G 0 0 * G 1 1 - G 0 1 * G 1 0 := by
    let v : Fin 2 → ℝ := ![-G 0 1, G 0 0]
    have hv : v ≠ 0 := by
      intro h0
      have h1 : v 1 = 0 := congrFun h0 1
      simp only [v, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      linarith
    have hq := hGpos.dotProduct_mulVec_pos hv
    have hquad : star v ⬝ᵥ (G *ᵥ v) = G 0 0 * (G 0 0 * G 1 1 - G 0 1 * G 1 0) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.isValue,
        Fin.succ_zero_eq_one, v, Matrix.cons_val_zero, Matrix.cons_val_one, hGsymm]
      ring
    rw [hquad] at hq
    exact pos_of_mul_pos_right hq hG00_pos.le
  have hGlam : G *ᵥ lam = MovingLeastSquares.targetVec p X := by
    have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
    rw [show lam = G⁻¹ *ᵥ MovingLeastSquares.targetVec p X from rfl,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hdet, Matrix.one_mulVec]
  have hrow0 : G 0 0 * lam 0 + G 0 1 * lam 1 = 1 := by
    have h0 := congrFun hGlam 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p] using h0
  have hrow1 : G 0 1 * lam 0 + G 1 1 * lam 1 = 0 := by
    have h1 := congrFun hGlam 1
    rw [← hGsymm]
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p] using h1
  have hdet_lam1 : (G 0 0 * G 1 1 - G 0 1 * G 1 0) * lam 1 = -G 0 1 := by
    rw [hGsymm]
    linear_combination G 0 0 * hrow1 - G 0 1 * hrow0
  have hlam1_nonpos : lam 1 ≤ 0 := by
    by_contra! hpos
    have hmul : 0 < (G 0 0 * G 1 1 - G 0 1 * G 1 0) * lam 1 := mul_pos hdet_pos hpos
    linarith
  have hL_eval : ∀ k : ι, L k = lam 0 + (x k 0 - X 0) * lam 1 := fun k ↦ by
    rw [show L k = ∑ j : Fin 2, p j (x k) * lam j from MovingLeastSquares.factorVec_apply p x w X k,
      Fin.sum_univ_two]
    simp only [p, MovingLeastSquares.centeredLinearBasis_zero,
      MovingLeastSquares.centeredLinearBasis_one, one_mul]
  have hm0 : ∑ k : ι, Ψ k = 1 :=
    ((basisMatrix_centeredLinearBasis_mulVec_eq_targetVec_iff x Ψ X).mp
      (MovingLeastSquares.basisMatrix_mulVec_generatingVec hG X)).1
  have hc0 : 0 ≤ c := (minNcvsShift_nonneg w L).trans hc
  have hden_pos : 0 < ∑ k : ι, (Ψ k + c * w k) := by
    rw [sum_add_mul_weight_eq_one_add w hm0 c]
    have hsumw : 0 ≤ ∑ k : ι, w k := Finset.sum_nonneg fun k _ ↦ hw k
    linarith [mul_nonneg hc0 hsumw]
  intro i j hi hij
  rw [(ncvsWeights_eq_mul_factorVec w Ψ L (fun _ ↦ rfl) c j).2,
    (ncvsWeights_eq_mul_factorVec w Ψ L (fun _ ↦ rfl) c i).2]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  have hL_le : L j ≤ L i := by
    rw [hL_eval j, hL_eval i]
    nlinarith
  have hw_le : w j ≤ w i := hw_anti i j hi hij
  rcases (hw j).eq_or_lt with hwj0 | hwj_pos
  · rw [← hwj0, zero_mul]
    rcases (hw i).eq_or_lt with hwi0 | hwi_pos
    · rw [← hwi0, zero_mul]
    · have hneg := neg_le_minNcvsShift w L hwi_pos
      exact mul_nonneg hwi_pos.le (by linarith)
  · have hneg := neg_le_minNcvsShift w L hwj_pos
    exact mul_le_mul hw_le (by linarith) (by linarith) (hw i)

/-- **1D half-space radial monotonicity of NCVS-mollified one-sided `peskin4Kernel` weights.**
On any 1D full-support stencil with half-space `Ωplus = halfSpaceRegion 1 (euclidBasisVec 1 0) X`
and minimum NCVS shift `cStar = minNcvsShift w L`, the mollified weights `ncvsWeights w Ψ cStar`
decrease monotonically away from `X` across all fluid nodes `X 0 ≤ x i 0 ≤ x j 0`. -/
theorem peskin4_oneSided_ncvsWeights_antitone_1d {h : ℝ} (hh : 0 < h)
    (x0 X : EuclideanSpace ℝ (Fin 1)) (s : Fin 1 → Finset ℤ)
    (hs : ∀ a : Fin 1, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < 2 → k ∈ s a) :
    let Ωplus := halfSpaceRegion 1 (euclidBasisVec 1 0) X
    let x := fun idx : ↥(Fintype.piFinset s) ↦ uniformGridCenter 1 x0 h idx.1
    let w := fun idx : ↥(Fintype.piFinset s) ↦
      oneSidedWeightKernel 1 Ωplus (tensorKernelWeight 1 peskin4Kernel h) (x idx) X
    let L := MovingLeastSquares.factorVec (MovingLeastSquares.centeredLinearBasis 1 X) x w X
    let Ψ := oneSidedGeneratingVec Ωplus (tensorKernelWeight 1 peskin4Kernel h) x X
    let cStar := minNcvsShift w L
    ∀ i j : ↥(Fintype.piFinset s),
      X 0 ≤ x i 0 → x i 0 ≤ x j 0 →
      ncvsWeights w Ψ cStar j ≤ ncvsWeights w Ψ cStar i := by
  intro Ωplus x w L Ψ cStar
  have hmem_iff : ∀ y : EuclideanSpace ℝ (Fin 1), y ∈ Ωplus ↔ X 0 ≤ y 0 := fun y ↦ by
    simp only [Ωplus, mem_halfSpaceRegion_iff, inner_euclidBasisVec_left, PiLp.sub_apply,
      sub_nonneg]
  have hw_nonneg : ∀ idx : ↥(Fintype.piFinset s), 0 ≤ w idx := fun idx ↦
    oneSidedWeightKernel_nonneg Ωplus
      (fun y Y ↦ tensorKernelWeight_nonneg peskin4Kernel_nonneg h y Y) (x idx) X
  have hsupp : ∀ idx : ↥(Fintype.piFinset s), 0 < w idx → X 0 ≤ x idx 0 := fun idx hpos ↦ by
    rw [← hmem_iff]
    by_contra hnot
    have h0 : w idx = 0 := oneSidedWeightKernel_of_notMem _ hnot X
    linarith
  have hw_anti : ∀ i j : ↥(Fintype.piFinset s), X 0 ≤ x i 0 → x i 0 ≤ x j 0 → w j ≤ w i := by
    intro i j hi hij
    have hmi : x i ∈ Ωplus := (hmem_iff (x i)).mpr hi
    have hmj : x j ∈ Ωplus := (hmem_iff (x j)).mpr (hi.trans hij)
    simp only [w, oneSidedWeightKernel_of_mem _ hmi, oneSidedWeightKernel_of_mem _ hmj,
      tensorKernelWeight_def, Fin.prod_univ_one]
    exact peskin4Kernel_antitoneOn (div_nonneg (sub_nonneg.mpr hi) hh.le)
      (div_nonneg (sub_nonneg.mpr (hi.trans hij)) hh.le)
      (div_le_div_of_nonneg_right (sub_le_sub_right hij (X 0)) hh.le)
  have hG := posDef_oneSided_gramMatrix_peskin4_halfSpace hh x0 X (euclidBasisVec 1 0) s hs
  exact ncvsWeights_le_of_antitone_halfSpace_1d x X hw_nonneg hsupp hw_anti hG.isUnit le_rfl

/-- **Concrete 1D off-grid `peskin4Kernel` comparison witness contrasting NCVS monotonicity
against CVS non-monotonicity.** On the unit grid (`x0 = 0`, `h = 1`) with marker `X = ![1 / 2]`
and stencil `s 0 = {-1, 0, 1, 2, 3}`, the fluid nodes `1, 2, 3` satisfy
`|x_1 - X| < |x_2 - X| < |x_3 - X|`, both minimum shifts `cNcvs` and `cCvs` are strictly
positive, `ncvsWeights w Ψ cNcvs` is monotonically decreasing along `1, 2, 3`, whereas
`cvsWeights Ωplus x Ψ cCvs` violates radial monotonicity with `cvsWeights ... 2 < cvsWeights ... 3`
despite `|x_2 - X| < |x_3 - X|`. -/
theorem peskin4_oneSided_cvs_nonmonotone_vs_ncvs_monotone_witness :
    let x0 : EuclideanSpace ℝ (Fin 1) := 0
    let X : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 / 2 : ℝ)]
    let s : Fin 1 → Finset ℤ := fun _ ↦ ({-1, 0, 1, 2, 3} : Finset ℤ)
    let Ωplus := halfSpaceRegion 1 (euclidBasisVec 1 0) X
    let x := fun idx : ↥(Fintype.piFinset s) ↦ uniformGridCenter 1 x0 1 idx.1
    let w := fun idx : ↥(Fintype.piFinset s) ↦
      oneSidedWeightKernel 1 Ωplus (tensorKernelWeight 1 peskin4Kernel 1) (x idx) X
    let L := MovingLeastSquares.factorVec (MovingLeastSquares.centeredLinearBasis 1 X) x w X
    let Ψ := oneSidedGeneratingVec Ωplus (tensorKernelWeight 1 peskin4Kernel 1) x X
    let cNcvs := minNcvsShift w L
    let cCvs := minCvsShift Ωplus x Ψ
    let idx1 : ↥(Fintype.piFinset s) := ⟨fun _ ↦ 1, by simp [s]⟩
    let idx2 : ↥(Fintype.piFinset s) := ⟨fun _ ↦ 2, by simp [s]⟩
    let idx3 : ↥(Fintype.piFinset s) := ⟨fun _ ↦ 3, by simp [s]⟩
    |x idx1 0 - X 0| < |x idx2 0 - X 0| ∧
      |x idx2 0 - X 0| < |x idx3 0 - X 0| ∧
      0 < cNcvs ∧
      0 < cCvs ∧
      ncvsWeights w Ψ cNcvs idx3 ≤ ncvsWeights w Ψ cNcvs idx2 ∧
      ncvsWeights w Ψ cNcvs idx2 ≤ ncvsWeights w Ψ cNcvs idx1 ∧
      cvsWeights Ωplus x Ψ cCvs idx2 < cvsWeights Ωplus x Ψ cCvs idx3 := by
  intro x0 X s Ωplus x w L Ψ cNcvs cCvs idx1 idx2 idx3
  have hX0 : X 0 = 1 / 2 := rfl
  have hx_eval : ∀ idx : ↥(Fintype.piFinset s), x idx 0 = (idx.1 0 : ℝ) := fun idx ↦ by
    simp only [x, x0, uniformGridCenter_apply, PiLp.zero_apply, zero_add, mul_one]
  have hs : ∀ a : Fin 1, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / 1| < 2 → k ∈ s a := by
    intro a k hk
    fin_cases a
    change |(k : ℝ) - (X 0 - x0 0) / 1| < 2 at hk
    simp only [x0, PiLp.zero_apply, sub_zero, div_one, hX0] at hk
    have habs := abs_lt.mp hk
    have hlo : (-2 : ℤ) < k := by
      exact_mod_cast (by linarith : (-2 : ℝ) < (k : ℝ))
    have hhi : k < (3 : ℤ) := by
      exact_mod_cast (by linarith : (k : ℝ) < (3 : ℝ))
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> simp [s]
  have hoff : ∀ k : ℤ, X 0 ≠ x0 0 + (k : ℝ) * 1 := by
    intro k hk
    simp only [hX0, x0, PiLp.zero_apply, zero_add, mul_one] at hk
    have h2 : ((2 * k : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
    have h2z : 2 * k = 1 := Int.cast_inj.mp h2
    omega
  have hmem_iff : ∀ idx : ↥(Fintype.piFinset s), x idx ∈ Ωplus ↔ (1 / 2 : ℝ) ≤ (idx.1 0 : ℝ) := by
    intro idx
    simp only [Ωplus, mem_halfSpaceRegion_iff, inner_euclidBasisVec_left, PiLp.sub_apply,
      sub_nonneg, hx_eval, hX0]
  have hmem2 : x idx2 ∈ Ωplus := (hmem_iff idx2).mpr (by dsimp only [idx2]; norm_num)
  have hmem3 : x idx3 ∈ Ωplus := (hmem_iff idx3).mpr (by dsimp only [idx3]; norm_num)
  have hG := posDef_oneSided_gramMatrix_peskin4_halfSpace zero_lt_one x0 X (euclidBasisVec 1 0) s hs
  have hm0 : ∑ idx : ↥(Fintype.piFinset s), Ψ idx = 1 := sum_oneSidedGeneratingVec_eq_one hG.isUnit
  have hm1 : ∑ idx : ↥(Fintype.piFinset s), (x idx 0 - X 0) * Ψ idx = 0 :=
    sum_sub_mul_oneSidedGeneratingVec_eq_zero hG.isUnit 0
  have hw3 : w idx3 = 0 := by
    simp only [w, oneSidedWeightKernel_of_mem _ hmem3, tensorKernelWeight_def, Fin.prod_univ_one,
      hx_eval, hX0, idx3, div_one]
    exact peskin4Kernel_eq_zero_of_le_abs (by norm_num)
  have hΨ3 : Ψ idx3 = 0 := by
    rw [show Ψ idx3 = w idx3 * L idx3 from rfl, hw3, zero_mul]
  have hidx_eq : ∀ (idx : ↥(Fintype.piFinset s)) (k : ℤ)
    (hk : (fun _ : Fin 1 ↦ k) ∈ Fintype.piFinset s),
      idx.1 0 = k → idx = ⟨fun _ ↦ k, hk⟩ := fun idx k hk heq ↦ by
    apply Subtype.ext
    ext a
    fin_cases a
    exact heq
  have hΨ_other : ∀ idx : ↥(Fintype.piFinset s), idx ≠ idx1 → idx ≠ idx2 → Ψ idx = 0 := by
    intro idx h1 h2
    have hmem_s : idx.1 0 ∈ ({-1, 0, 1, 2, 3} : Finset ℤ) := Fintype.mem_piFinset.mp idx.2 0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_s
    rcases hmem_s with hk | hk | hk | hk | hk
    · exact oneSidedGeneratingVec_eq_zero_of_notMem Ωplus _ x X
        (by rw [hmem_iff, hk]; norm_num)
    · exact oneSidedGeneratingVec_eq_zero_of_notMem Ωplus _ x X
        (by rw [hmem_iff, hk]; norm_num)
    · exact absurd (hidx_eq idx 1 idx1.2 hk) h1
    · exact absurd (hidx_eq idx 2 idx2.2 hk) h2
    · rw [hidx_eq idx 3 idx3.2 hk]
      exact hΨ3
  have hne12 : idx1 ≠ idx2 := by
    intro h
    have h0 : idx1.1 0 = idx2.1 0 := congrArg (fun idx ↦ idx.1 0) h
    dsimp only [idx1, idx2] at h0
    norm_num at h0
  have hsum0 : Ψ idx1 + Ψ idx2 = 1 := by
    have hsub : ∑ idx ∈ ({idx1, idx2} : Finset ↥(Fintype.piFinset s)), Ψ idx =
        ∑ idx : ↥(Fintype.piFinset s), Ψ idx :=
      Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hΨ_other idx hnot.1 hnot.2
    rw [Finset.sum_pair hne12, hm0] at hsub
    exact hsub
  have hsum1 : (1 / 2 : ℝ) * Ψ idx1 + (3 / 2 : ℝ) * Ψ idx2 = 0 := by
    have hsub : ∑ idx ∈ ({idx1, idx2} : Finset ↥(Fintype.piFinset s)),
          (x idx 0 - X 0) * Ψ idx =
        ∑ idx : ↥(Fintype.piFinset s), (x idx 0 - X 0) * Ψ idx :=
      Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [hΨ_other idx hnot.1 hnot.2, mul_zero]
    rw [Finset.sum_pair hne12, hm1, hx_eval idx1, hx_eval idx2, hX0] at hsub
    have h1 : (idx1.1 0 : ℝ) - 1 / 2 = 1 / 2 := by dsimp only [idx1]; norm_num
    have h2 : (idx2.1 0 : ℝ) - 1 / 2 = 3 / 2 := by dsimp only [idx2]; norm_num
    rw [h1, h2] at hsub
    exact hsub
  have hΨ2_neg : Ψ idx2 < 0 := by linarith
  have hcNcvs_pos : 0 < cNcvs :=
    (peskin4_oneSided_minNcvsShift_pos_and_nonneg (d := 0) zero_lt_one x0 X hoff s hs).1
  have hcCvs_pos : 0 < cCvs :=
    lt_of_lt_of_le (neg_pos.mpr hΨ2_neg) (neg_le_minCvsShift Ωplus x Ψ hmem2)
  have hanti := peskin4_oneSided_ncvsWeights_antitone_1d zero_lt_one x0 X s hs
  have hncvs32 : ncvsWeights w Ψ cNcvs idx3 ≤ ncvsWeights w Ψ cNcvs idx2 :=
    hanti idx2 idx3 (by rw [hX0, hx_eval idx2]; dsimp only [idx2]; norm_num)
      (by rw [hx_eval idx2, hx_eval idx3]; dsimp only [idx2, idx3]; norm_num)
  have hncvs21 : ncvsWeights w Ψ cNcvs idx2 ≤ ncvsWeights w Ψ cNcvs idx1 :=
    hanti idx1 idx2 (by rw [hX0, hx_eval idx1]; dsimp only [idx1]; norm_num)
      (by rw [hx_eval idx1, hx_eval idx2]; dsimp only [idx1, idx2]; norm_num)
  classical
  have hcCvs_den : 0 < 1 + cCvs *
      (Finset.univ.filter (fun k : ↥(Fintype.piFinset s) ↦ x k ∈ Ωplus)).card := by
    have hcard : 0 ≤ ((Finset.univ.filter
        (fun k : ↥(Fintype.piFinset s) ↦ x k ∈ Ωplus)).card : ℝ) := Nat.cast_nonneg _
    linarith [mul_nonneg hcCvs_pos.le hcard]
  have hcvs23 : cvsWeights Ωplus x Ψ cCvs idx2 < cvsWeights Ωplus x Ψ cCvs idx3 :=
    cvsWeights_lt_at_tail_of_neg Ωplus x hm0 cCvs hcCvs_den hmem2 hmem3 hΨ2_neg hΨ3
  refine ⟨?_, ?_, hcNcvs_pos, hcCvs_pos, hncvs32, hncvs21, hcvs23⟩
  · rw [hx_eval idx1, hx_eval idx2, hX0]; dsimp only [idx1, idx2]; norm_num
  · rw [hx_eval idx2, hx_eval idx3, hX0]; dsimp only [idx2, idx3]; norm_num

end CvsNcvsComparison

end Papers.arxiv_2104_07738
