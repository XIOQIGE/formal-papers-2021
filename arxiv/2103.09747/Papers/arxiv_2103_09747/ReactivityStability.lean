module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Harrington, Mark A. Lewis, P. van
   den Driessche, "A framework for studying transients in marine metapopulations",
   arXiv:2103.09747 (v1), https://arxiv.org/abs/2103.09747, DOI:
   https://doi.org/10.1137/21M140451X. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2103_09747.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Reactivity, Attenuation, and Stability Bridges

This module formalizes Sections 2.1 and 2.3 of Peter D. Harrington,
Mark A. Lewis, and P. van den Driessche, *A Framework for Studying Transients in Marine
Metapopulations* (`arXiv:2103.09747v1`), verified under standard Lean axioms:

1. **Closed-form $\ell_1$ reactivity and attenuation (Section 2.1, Lemmas 2.1–2.2)**: boundedness
   of the nonnegative-orthant $\ell_1$ initial growth-rate set, closed-form characterizations of
   `l1Reactivity` (Lemma 2.1) and `l1Attenuation` as the maximum and minimum column
   sums ($\lambda_j = \sum_i A_{ij}$), and equivalence between vanishing reactivity/attenuation and
   conservation of total population size across all forward times (line 99).
2. **Stability versus reactivity and attenuation in $\ell_1$ and $\ell_2$ (Section 2.3, Lemmas
   2.3–2.4)**: existence of a normalized nonnegative right eigenvector for the dominant eigenvalue
   $\mu(A) = A.\text{spectralAbscissa}$ of a Metzler matrix, the $\ell_1$ sandwich
   $\underline{\sigma}_1 \le \mu(A) \le \bar{\sigma}_1$ and Hurwitz/instability consequences
   (Lemma 2.3), the Euclidean Rayleigh quotient formula (Eq. (6)), symmetric-part
   extreme-eigenvalue characterizations, Bendixson bounds, and $\ell_2$ stability/instability
   consequences (Lemma 2.4).
-/

@[expose] public section

namespace Papers.arxiv_2103_09747

open Filter Matrix NormedSpace Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal ENNReal Topology

/-! ### 1. Section 2.1: Closed-form $\ell_1$ reactivity and attenuation (Lemmas 2.1 & 2.2) -/

section L1ReactivityAttenuation

/-- Total rate of change $\sum_i (A x)_i$ expressed as $\sum_j \lambda_j x_j$ (Lemma 2.1). -/
theorem sum_mulVec_eq_sum_patchInitialGrowthRate_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    ∑ i : ι, (A *ᵥ x) i = ∑ j : ι, patchInitialGrowthRate A j * x j := by
  calc ∑ i : ι, (A *ᵥ x) i
    _ = ∑ j : ι, ∑ i : ι, A i j * x j := Finset.sum_comm
    _ = ∑ j : ι, (∑ i : ι, A i j) * x j :=
        Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j : ι, patchInitialGrowthRate A j * x j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [patchInitialGrowthRate_eq_colSum]

private lemma pi_single_one_nonneg {ι : Type*} [DecidableEq ι] (j k : ι) :
    0 ≤ (Pi.single j (1 : ℝ) : ι → ℝ) k := by
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [Pi.single_eq_of_ne hkj]

private lemma pi_single_one_ne_zero {ι : Type*} [DecidableEq ι] (j : ι) :
    (Pi.single j (1 : ℝ) : ι → ℝ) ≠ 0 := fun h ↦ by
  have h1 := congrFun h j; simp at h1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Starting from a unit population on patch `j`, `l1InitialGrowthRate` equals $\lambda_j$. -/
theorem l1InitialGrowthRate_single_one {A : Matrix ι ι ℝ} (hA : A.IsMetzler) (j : ι) :
    l1InitialGrowthRate A (Pi.single j 1) = patchInitialGrowthRate A j := by
  rw [l1InitialGrowthRate_of_nonneg hA (pi_single_one_nonneg j),
    sum_mulVec_eq_sum_patchInitialGrowthRate_mul, ← l1Norm_of_nonneg (pi_single_one_nonneg j),
    l1Norm_single_one, div_one, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma l1InitialGrowthRate_mem_Icc [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsMetzler)
    {x₀ : ι → ℝ} (hx₀ : ∀ j, 0 ≤ x₀ j) (hne : x₀ ≠ 0) :
    Finset.univ.inf' Finset.univ_nonempty (patchInitialGrowthRate A) ≤ l1InitialGrowthRate A x₀ ∧
      l1InitialGrowthRate A x₀ ≤
        Finset.univ.sup' Finset.univ_nonempty (patchInitialGrowthRate A) := by
  have hpos : 0 < ∑ j : ι, x₀ j := by
    rw [← l1Norm_of_nonneg hx₀]; exact l1Norm_pos_iff.mpr hne
  rw [l1InitialGrowthRate_of_nonneg hA hx₀, sum_mulVec_eq_sum_patchInitialGrowthRate_mul,
    le_div_iff₀ hpos, div_le_iff₀ hpos, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (Finset.inf'_le (patchInitialGrowthRate A) (Finset.mem_univ j)) (hx₀ j),
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (Finset.le_sup' (patchInitialGrowthRate A) (Finset.mem_univ j)) (hx₀ j)⟩

/-- The set of nonnegative-orthant $\ell_1$ initial growth rates of a Metzler matrix is bounded
above. -/
theorem bddAbove_l1InitialGrowthRate_set {A : Matrix ι ι ℝ} (hA : A.IsMetzler) :
    BddAbove {r : ℝ | ∃ x₀ : ι → ℝ, (∀ j, 0 ≤ x₀ j) ∧ x₀ ≠ 0 ∧ l1InitialGrowthRate A x₀ = r} := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, fun _ ⟨x₀, _, hne, _⟩ ↦ absurd (Subsingleton.elim x₀ 0) hne⟩
  · exact ⟨Finset.univ.sup' Finset.univ_nonempty (patchInitialGrowthRate A),
      fun _ ⟨_, hx₀, hne, hr⟩ ↦ hr ▸ (l1InitialGrowthRate_mem_Icc hA hx₀ hne).2⟩

/-- The set of nonnegative-orthant $\ell_1$ initial growth rates of a Metzler matrix is bounded
below. -/
theorem bddBelow_l1InitialGrowthRate_set {A : Matrix ι ι ℝ} (hA : A.IsMetzler) :
    BddBelow {r : ℝ | ∃ x₀ : ι → ℝ, (∀ j, 0 ≤ x₀ j) ∧ x₀ ≠ 0 ∧ l1InitialGrowthRate A x₀ = r} := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, fun _ ⟨x₀, _, hne, _⟩ ↦ absurd (Subsingleton.elim x₀ 0) hne⟩
  · exact ⟨Finset.univ.inf' Finset.univ_nonempty (patchInitialGrowthRate A),
      fun _ ⟨_, hx₀, hne, hr⟩ ↦ hr ▸ (l1InitialGrowthRate_mem_Icc hA hx₀ hne).1⟩

/-- **Lemma 2.1**: on a nonempty patch set, the $\ell_1$ reactivity of a
Metzler system equals $\max_j \lambda_j$. -/
theorem l1Reactivity_eq_sup_patchInitialGrowthRate [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsMetzler) :
    l1Reactivity A = Finset.univ.sup' Finset.univ_nonempty (patchInitialGrowthRate A) := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  rw [l1Reactivity_def]
  refine le_antisymm
    (csSup_le ⟨_, Pi.single j₀ 1, pi_single_one_nonneg j₀, pi_single_one_ne_zero j₀, rfl⟩
      fun _ ⟨_, hx₀, hne, hr⟩ ↦ hr ▸ (l1InitialGrowthRate_mem_Icc hA hx₀ hne).2)
    (Finset.sup'_le _ _ fun j _ ↦ le_csSup (bddAbove_l1InitialGrowthRate_set hA)
      ⟨Pi.single j 1, pi_single_one_nonneg j, pi_single_one_ne_zero j,
        l1InitialGrowthRate_single_one hA j⟩)

/-- **Lemma 2.1 (column-sum form)**: on a nonempty patch set, `l1Reactivity A` equals the maximum
column sum $\max_j \sum_i A_{ij}$. -/
theorem l1Reactivity_eq_sup_colSum [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsMetzler) :
    l1Reactivity A = Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ ∑ i : ι, A i j) := by
  rw [l1Reactivity_eq_sup_patchInitialGrowthRate hA]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ patchInitialGrowthRate_eq_colSum A j

/-- A Metzler system on a nonempty patch set is $\ell_1$-reactive iff some patch has
$\lambda_j > 0$. -/
theorem isL1Reactive_iff_exists_pos_patchInitialGrowthRate [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsMetzler) :
    IsL1Reactive A ↔ ∃ j : ι, 0 < patchInitialGrowthRate A j := by
  rw [isL1Reactive_iff, l1Reactivity_eq_sup_patchInitialGrowthRate hA, Finset.lt_sup'_iff]
  simp

/-- A Metzler system on a nonempty patch set is $\ell_1$-reactive iff some column sum of `A` is
strictly positive. -/
theorem isL1Reactive_iff_exists_pos_colSum [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsMetzler) :
    IsL1Reactive A ↔ ∃ j : ι, 0 < ∑ i : ι, A i j := by
  simp_rw [isL1Reactive_iff_exists_pos_patchInitialGrowthRate hA, patchInitialGrowthRate_eq_colSum]

/-- **Lemma 2.2**: on a nonempty patch set, the $\ell_1$ attenuation of a Metzler system equals
$\min_j \lambda_j$. -/
theorem l1Attenuation_eq_inf_patchInitialGrowthRate [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsMetzler) :
    l1Attenuation A = Finset.univ.inf' Finset.univ_nonempty (patchInitialGrowthRate A) := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  rw [l1Attenuation_def]
  refine le_antisymm
    (Finset.le_inf' _ _ fun j _ ↦ csInf_le (bddBelow_l1InitialGrowthRate_set hA)
      ⟨Pi.single j 1, pi_single_one_nonneg j, pi_single_one_ne_zero j,
        l1InitialGrowthRate_single_one hA j⟩)
    (le_csInf ⟨_, Pi.single j₀ 1, pi_single_one_nonneg j₀, pi_single_one_ne_zero j₀, rfl⟩
      fun _ ⟨_, hx₀, hne, hr⟩ ↦ hr ▸ (l1InitialGrowthRate_mem_Icc hA hx₀ hne).1)

/-- **Lemma 2.2 (column-sum form)**: on a nonempty patch set, `l1Attenuation A` equals the minimum
column sum $\min_j \sum_i A_{ij}$. -/
theorem l1Attenuation_eq_inf_colSum [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsMetzler) :
    l1Attenuation A = Finset.univ.inf' Finset.univ_nonempty (fun j : ι ↦ ∑ i : ι, A i j) := by
  rw [l1Attenuation_eq_inf_patchInitialGrowthRate hA]
  exact Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦ patchInitialGrowthRate_eq_colSum A j

/-- A Metzler system on a nonempty patch set attenuates in $\ell_1$ iff some patch has
$\lambda_j < 0$. -/
theorem attenuatesL1_iff_exists_neg_patchInitialGrowthRate [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsMetzler) :
    AttenuatesL1 A ↔ ∃ j : ι, patchInitialGrowthRate A j < 0 := by
  rw [attenuatesL1_iff, l1Attenuation_eq_inf_patchInitialGrowthRate hA, Finset.inf'_lt_iff]
  simp

/-- A Metzler system on a nonempty patch set attenuates in $\ell_1$ iff some column sum of `A` is
strictly negative. -/
theorem attenuatesL1_iff_exists_neg_colSum [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsMetzler) :
    AttenuatesL1 A ↔ ∃ j : ι, ∑ i : ι, A i j < 0 := by
  simp_rw [attenuatesL1_iff_exists_neg_patchInitialGrowthRate hA, patchInitialGrowthRate_eq_colSum]

/-- A Metzler system is neither reactive nor attenuating in $\ell_1$ iff $\lambda_j = 0$ for all
patches `j`. -/
theorem not_isL1Reactive_and_not_attenuatesL1_iff_forall_patchInitialGrowthRate_eq_zero [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsMetzler) :
    (¬ IsL1Reactive A ∧ ¬ AttenuatesL1 A) ↔ ∀ j : ι, patchInitialGrowthRate A j = 0 := by
  rw [isL1Reactive_iff_exists_pos_patchInitialGrowthRate hA,
    attenuatesL1_iff_exists_neg_patchInitialGrowthRate hA]
  push Not
  exact ⟨fun ⟨hle, hge⟩ j ↦ le_antisymm (hle j) (hge j),
    fun h ↦ ⟨fun j ↦ (h j).le, fun j ↦ (h j).ge⟩⟩

/-- **Constant total population characterization (Section 2.1, line 99)**: a Metzler system on a
nonempty patch set is neither reactive nor attenuating in $\ell_1$ iff $\|x(t)\|_1 = \|x_0\|_1$ for
all $t \ge 0$ and all $x_0 \ge 0$. -/
theorem not_isL1Reactive_and_not_attenuatesL1_iff_forall_l1Norm_eq [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsMetzler) :
    (¬ IsL1Reactive A ∧ ¬ AttenuatesL1 A) ↔
      ∀ t : ℝ, 0 ≤ t → ∀ x₀ : ι → ℝ, (∀ j, 0 ≤ x₀ j) →
        l1Norm (metapopSolution A x₀ t) = l1Norm x₀ := by
  rw [not_isL1Reactive_and_not_attenuatesL1_iff_forall_patchInitialGrowthRate_eq_zero hA]
  refine ⟨fun hzero t ht x₀ hx₀ ↦ ?_, fun hconst j ↦ ?_⟩
  · let f : ℝ → ℝ := fun s ↦ ∑ i : ι, metapopSolution A x₀ s i
    have hdf : ∀ s : ℝ, HasDerivAt f 0 s := fun s ↦ by
      refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        hasDerivAt_metapopSolution_apply A x₀ s i).congr_deriv ?_
      rw [sum_mulVec_eq_sum_patchInitialGrowthRate_mul]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hzero j, zero_mul]
    have hfeq : f t = f 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hdf s).differentiableAt) (fun s ↦ (hdf s).deriv) t 0
    rw [l1Norm_of_nonneg (metapopSolution_nonneg_of_isMetzler hA ht hx₀), l1Norm_of_nonneg hx₀]
    simpa [f, metapopSolution_zero] using hfeq
  · have h1 := hasDerivWithinAt_l1Norm_metapopSolution_zero hA (pi_single_one_nonneg j)
    have h2 : HasDerivWithinAt (fun t : ℝ ↦ l1Norm (metapopSolution A (Pi.single j 1) t))
        0 (Set.Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (l1Norm (Pi.single j (1 : ℝ)))).congr
        (fun t ht ↦ hconst t ht (Pi.single j 1) (pi_single_one_nonneg j))
        (hconst 0 le_rfl (Pi.single j 1) (pi_single_one_nonneg j))
    have hud := uniqueDiffOn_Ici (0 : ℝ) 0 le_rfl
    have heq : (∑ i : ι, (A *ᵥ Pi.single j (1 : ℝ)) i) = 0 :=
      (h1.derivWithin hud).symm.trans (h2.derivWithin hud)
    rw [sum_mulVec_eq_sum_patchInitialGrowthRate_mul, Finset.sum_eq_single j] at heq
    · simpa using heq
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj

end L1ReactivityAttenuation

/-! ### 2. Section 2.3: Stability vs. reactivity and attenuation in $\ell_1$ and $\ell_2$ -/

section StabilityBridges

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any real eigenvalue `μ` of `A` with normalized eigenvector `v` ($\sum_j v_j = 1$) equals
$\sum_j \lambda_j v_j$. -/
theorem eigenvalue_eq_sum_patchInitialGrowthRate_mul {A : Matrix ι ι ℝ} {μ : ℝ} {v : ι → ℝ}
    (hv1 : ∑ j : ι, v j = 1) (hAv : A *ᵥ v = μ • v) :
    μ = ∑ j : ι, patchInitialGrowthRate A j * v j := by
  have hsum : ∑ i : ι, (A *ᵥ v) i = ∑ i : ι, (μ • v) i := congrArg (fun u : ι → ℝ ↦ ∑ i, u i) hAv
  rw [sum_mulVec_eq_sum_patchInitialGrowthRate_mul] at hsum
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv1, mul_one] at hsum
  exact hsum.symm

/-- **Dominant Metzler eigenvector theorem (Section 2.3, lines 243–251)**: for any Metzler matrix
`A` on a nonempty patch set, `A.spectralAbscissa` admits a nonnegative normalized right eigenvector
`v` ($\sum_j v_j = 1$). -/
theorem exists_nonneg_normalized_eigenvector_spectralAbscissa [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsMetzler) :
    ∃ v : ι → ℝ, (∀ j, 0 ≤ v j) ∧ ∑ j, v j = 1 ∧ A *ᵥ v = A.spectralAbscissa • v := by
  obtain ⟨α, _, hB⟩ := (Matrix.isMetzler_iff_exists_add_smul_one_nonneg A).mp hA
  let B : Matrix ι ι ℝ := A + α • (1 : Matrix ι ι ℝ)
  obtain ⟨r, hr0, hρ, w, hw0, hwne, hBw⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (A := B) (fun i j ↦ hB i j)
  have hsum_pos : 0 < ∑ j : ι, w j := by
    rw [← l1Norm_of_nonneg hw0]; exact l1Norm_pos_iff.mpr hwne
  let v : ι → ℝ := (∑ j : ι, w j)⁻¹ • w
  have hv0 : ∀ j : ι, 0 ≤ v j := fun j ↦ mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hw0 j)
  have hv1 : ∑ j : ι, v j = 1 := by simp [v, ← Finset.mul_sum, hsum_pos.ne']
  have hBv : B *ᵥ v = r • v := by dsimp [v]; rw [Matrix.mulVec_smul, hBw, smul_comm]
  have hAv : A *ᵥ v = (r - α) • v := by
    ext i
    have hi := congrFun hBv i
    simp only [B, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hr_mem : (r : ℂ) ∈ spectrum ℂ B.toComplex := by
    rw [Matrix.toComplex_real, mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨fun j ↦ (w j : ℂ), ?_, ?_⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hwne
      exact fun h ↦ hj (by simpa using congrFun h j)
    · ext i
      simpa [Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hBw i)
  have hr_le : r ≤ B.spectralAbscissa := by simpa using Matrix.re_le_spectralAbscissa hr_mem
  have hB_le : B.spectralAbscissa ≤ r := by
    rw [spectralRadius_eq_of_unital] at hρ
    refine (Matrix.spectralAbscissa_le_iff_forall_re_le B r).mpr fun z hz ↦ ?_
    rw [Matrix.toComplex_real] at hz
    have hrad : (‖z‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      rw [← hρ]
      exact le_iSup₂_of_le z hz le_rfl
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_le_ofReal_iff hr0] at hrad
    exact (Complex.re_le_norm z).trans hrad
  have hB_eq : B.spectralAbscissa = r := le_antisymm hB_le hr_le
  have hshift : B.spectralAbscissa = A.spectralAbscissa + α :=
    Matrix.spectralAbscissa_add_ofReal_smul_one A α
  have hr_sub : r - α = A.spectralAbscissa := by linarith
  exact ⟨v, hv0, hv1, hr_sub ▸ hAv⟩

/-- **Lemma 2.3 (sandwich inequality)**: for any Metzler matrix `A` on a nonempty patch set,
`l1Attenuation A ≤ A.spectralAbscissa ≤ l1Reactivity A`. -/
theorem l1Attenuation_le_spectralAbscissa_le_l1Reactivity [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsMetzler) :
    l1Attenuation A ≤ A.spectralAbscissa ∧ A.spectralAbscissa ≤ l1Reactivity A := by
  obtain ⟨v, hv0, hv1, hAv⟩ := exists_nonneg_normalized_eigenvector_spectralAbscissa hA
  have hconv := eigenvalue_eq_sum_patchInitialGrowthRate_mul hv1 hAv
  rw [l1Attenuation_eq_inf_patchInitialGrowthRate hA,
    l1Reactivity_eq_sup_patchInitialGrowthRate hA]
  let m := Finset.univ.inf' Finset.univ_nonempty (patchInitialGrowthRate A)
  let M := Finset.univ.sup' Finset.univ_nonempty (patchInitialGrowthRate A)
  refine ⟨?_, ?_⟩
  · calc m = ∑ j : ι, m * v j := by rw [← Finset.mul_sum, hv1, mul_one]
      _ ≤ ∑ j : ι, patchInitialGrowthRate A j * v j := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right
            (Finset.inf'_le (patchInitialGrowthRate A) (Finset.mem_univ j)) (hv0 j)
      _ = A.spectralAbscissa := hconv.symm
  · calc A.spectralAbscissa = ∑ j : ι, patchInitialGrowthRate A j * v j := hconv
      _ ≤ ∑ j : ι, M * v j := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right
            (Finset.le_sup' (patchInitialGrowthRate A) (Finset.mem_univ j)) (hv0 j)
      _ = M := by rw [← Finset.mul_sum, hv1, mul_one]

/-- **Lemma 2.3 (Hurwitz stability implies $\ell_1$ attenuation)**: if `A` is a Hurwitz-stable
Metzler matrix on a nonempty patch set, then $\min_j \lambda_j < 0$ and `AttenuatesL1 A`. -/
theorem attenuatesL1_of_isHurwitzStable [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsMetzler)
    (hstab : A.IsHurwitzStable) :
    Finset.univ.inf' Finset.univ_nonempty (patchInitialGrowthRate A) < 0 ∧ AttenuatesL1 A := by
  have hatt : l1Attenuation A < 0 :=
    (l1Attenuation_le_spectralAbscissa_le_l1Reactivity hA).1.trans_lt
      ((Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero A).mp hstab)
  exact ⟨(l1Attenuation_eq_inf_patchInitialGrowthRate hA).symm ▸ hatt,
    attenuatesL1_iff.mpr hatt⟩

/-- **Lemma 2.3 (spectral instability implies $\ell_1$ reactivity)**: if `A` is a Metzler matrix on
a nonempty patch set with `0 < A.spectralAbscissa`, then $0 < \max_j \lambda_j$ and
`IsL1Reactive A`. -/
theorem isL1Reactive_of_spectralAbscissa_pos [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsMetzler)
    (hunst : 0 < A.spectralAbscissa) :
    0 < Finset.univ.sup' Finset.univ_nonempty (patchInitialGrowthRate A) ∧ IsL1Reactive A := by
  have hre : 0 < l1Reactivity A :=
    hunst.trans_le (l1Attenuation_le_spectralAbscissa_le_l1Reactivity hA).2
  exact ⟨(l1Reactivity_eq_sup_patchInitialGrowthRate hA).symm ▸ hre, isL1Reactive_iff.mpr hre⟩

/-- **Lemma 2.3 (Lyapunov-unboundedness variant)**: if `A` is a Metzler matrix on a nonempty patch
set admitting a forward-unbounded trajectory, then $0 < \max_j \lambda_j$ and `IsL1Reactive A`. -/
theorem isL1Reactive_of_exists_unbounded_metapopSolution [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsMetzler)
    (hunst : ∃ x₀ : ι → ℝ, ¬ Bornology.IsBounded (metapopSolution A x₀ '' Set.Ici 0)) :
    0 < Finset.univ.sup' Finset.univ_nonempty (patchInitialGrowthRate A) ∧ IsL1Reactive A := by
  suffices hre : IsL1Reactive A by
    exact ⟨by rwa [← l1Reactivity_eq_sup_patchInitialGrowthRate hA, ← isL1Reactive_iff], hre⟩
  by_contra hnot
  have hcol : ∀ j : ι, patchInitialGrowthRate A j ≤ 0 := by
    rw [isL1Reactive_iff_exists_pos_patchInitialGrowthRate hA] at hnot
    push Not at hnot; exact hnot
  have hnoninc : ∀ y₀ : ι → ℝ, (∀ j, 0 ≤ y₀ j) → ∀ t : ℝ, 0 ≤ t →
      l1Norm (metapopSolution A y₀ t) ≤ l1Norm y₀ := fun y₀ hy₀ t ht ↦ by
    let g : ℝ → ℝ := fun s ↦ ∑ i : ι, metapopSolution A y₀ s i
    have hdg : ∀ s : ℝ, HasDerivAt g (∑ i : ι, (A *ᵥ metapopSolution A y₀ s) i) s := fun s ↦
      HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hasDerivAt_metapopSolution_apply A y₀ s i
    have hanti : AntitoneOn g (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ ↦ (hdg s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hdg s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [(hdg s).deriv, sum_mulVec_eq_sum_patchInitialGrowthRate_mul]
      exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hcol j)
        (metapopSolution_nonneg_of_isMetzler hA (interior_subset hs) hy₀ j)
    rw [l1Norm_of_nonneg (metapopSolution_nonneg_of_isMetzler hA ht hy₀), l1Norm_of_nonneg hy₀]
    simpa [g, metapopSolution_zero] using hanti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  obtain ⟨x₀, hunb⟩ := hunst
  let xPos : ι → ℝ := fun j ↦ max (x₀ j) 0
  let xNeg : ι → ℝ := fun j ↦ max (-x₀ j) 0
  have hx_eq : x₀ = xPos + (-1 : ℝ) • xNeg := by
    ext j; simp only [xPos, xNeg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases le_total 0 (x₀ j) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  refine hunb (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨l1Norm xPos + l1Norm xNeg, ?_⟩)
  rintro _ ⟨t, ht, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (l1Norm_nonneg xPos) (l1Norm_nonneg xNeg))).mpr
    fun i ↦ ?_
  have hi_le : ‖metapopSolution A x₀ t i‖ ≤ l1Norm (metapopSolution A x₀ t) := by
    rw [Real.norm_eq_abs, l1Norm_eq_sum_abs]
    exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (metapopSolution A x₀ t k))
      (Finset.mem_univ i)
  refine hi_le.trans ?_
  calc l1Norm (metapopSolution A x₀ t)
    _ = l1Norm (metapopSolution A xPos t + (-1 : ℝ) • metapopSolution A xNeg t) := by
        conv_lhs => rw [hx_eq, metapopSolution_add_vec, metapopSolution_smul]
    _ ≤ l1Norm (metapopSolution A xPos t) + l1Norm ((-1 : ℝ) • metapopSolution A xNeg t) :=
        l1Norm_add_le _ _
    _ = l1Norm (metapopSolution A xPos t) + l1Norm (metapopSolution A xNeg t) := by
        rw [l1Norm_smul]; norm_num
    _ ≤ l1Norm xPos + l1Norm xNeg := add_le_add
        (hnoninc xPos (fun j ↦ le_max_right _ _) t ht)
        (hnoninc xNeg (fun j ↦ le_max_right _ _) t ht)

/-- Real quadratic form identity $\langle x, H(A) x\rangle = \langle x, A x\rangle$ for
`symmPart A`. -/
theorem inner_symmPart_toEuclideanLin (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪x, (symmPart A).toEuclideanLin x⟫_ℝ = ⟪x, A.toEuclideanLin x⟫_ℝ := by
  have htr : ⟪x, Aᵀ.toEuclideanLin x⟫_ℝ = ⟪x, A.toEuclideanLin x⟫_ℝ := by
    have hconj : Aᵀ = Aᴴ := by ext i j; simp
    rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      real_inner_comm]
  rw [symmPart_def, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    inner_smul_right, inner_add_right, htr]
  ring

/-- **Rayleigh quotient identity (Eq. (6), Section 2.3, line 264)**: for any real
square matrix `A` and nonzero `x₀`, `l2InitialGrowthRate A x₀` equals
$\langle x_0, H(A) x_0\rangle / \|x_0\|_2^2$. -/
theorem l2InitialGrowthRate_eq_rayleigh (A : Matrix ι ι ℝ) {x₀ : EuclideanSpace ℝ ι}
    (hx₀ : x₀ ≠ 0) :
    l2InitialGrowthRate A x₀ = ⟪x₀, (symmPart A).toEuclideanLin x₀⟫_ℝ / ‖x₀‖ ^ 2 := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let f : ℝ → EuclideanSpace ℝ ι := fun t ↦ (NormedSpace.exp (t • A)).toEuclideanLin x₀
  have hfeq : ∀ t : ℝ, f t = NormedSpace.exp (t • T) x₀ := fun t ↦ by
    dsimp only [f]
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_exp_rclike, map_smul]
  have hdf : HasDerivAt f (A.toEuclideanLin x₀) 0 := by
    have hd_op : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • T)) T 0 := by
      simpa using hasDerivAt_exp_smul_const T (0 : ℝ)
    let Φ : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ] EuclideanSpace ℝ ι :=
      ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) x₀
    have hc := (Φ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd_op).congr_of_eventuallyEq
      (Eventually.of_forall hfeq)
    change HasDerivAt f (T x₀) 0 at hc
    rwa [Matrix.toEuclideanCLM_apply] at hc
  have hf0 : f 0 = x₀ := by simp [f, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hd_sq : HasDerivAt (fun t : ℝ ↦ ‖f t‖ ^ 2) (2 * ⟪x₀, A.toEuclideanLin x₀⟫_ℝ) 0 := by
    have hfun : (fun t : ℝ ↦ ‖f t‖ ^ 2) = fun t ↦ ⟪f t, f t⟫_ℝ := by
      funext t; exact (real_inner_self_eq_norm_sq (f t)).symm
    rw [hfun]
    refine (hdf.inner ℝ hdf).congr_deriv ?_
    rw [hf0, real_inner_comm (A.toEuclideanLin x₀) x₀, two_mul]
  have hd_norm : HasDerivAt (fun t : ℝ ↦ ‖f t‖) (⟪x₀, A.toEuclideanLin x₀⟫_ℝ / ‖x₀‖) 0 := by
    have hsqrt_fun : (fun t : ℝ ↦ ‖f t‖) = fun t ↦ Real.sqrt (‖f t‖ ^ 2) := by
      funext t; exact (Real.sqrt_sq (norm_nonneg (f t))).symm
    rw [hsqrt_fun]
    have hsq_ne : ‖f 0‖ ^ 2 ≠ 0 := by rw [hf0]; positivity
    refine (hd_sq.sqrt hsq_ne).congr_deriv ?_
    rw [hf0, Real.sqrt_sq hnorm_pos.le]
    field_simp [hnorm_pos.ne']
  rw [l2InitialGrowthRate_def, hd_norm.deriv, inner_symmPart_toEuclideanLin, div_div, sq]

private lemma l2InitialGrowthRate_mem_Icc [Nonempty ι] (A : Matrix ι ι ℝ)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ≠ 0) :
    (isHermitian_symmPart A).minEigenvalue ≤ l2InitialGrowthRate A x₀ ∧
      l2InitialGrowthRate A x₀ ≤ (isHermitian_symmPart A).maxEigenvalue := by
  have hsq : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  rw [l2InitialGrowthRate_eq_rayleigh A hx₀, le_div_iff₀ hsq, div_le_iff₀ hsq]
  exact ⟨by simpa using (isHermitian_symmPart A).minEigenvalue_mul_norm_sq_le_re_inner x₀,
    by simpa using (isHermitian_symmPart A).re_inner_le_maxEigenvalue_mul_norm_sq x₀⟩

/-- The set of Euclidean $\ell_2$ initial growth rates over nonzero vectors is bounded above. -/
theorem bddAbove_l2InitialGrowthRate_set (A : Matrix ι ι ℝ) :
    BddAbove {r : ℝ | ∃ x₀ : EuclideanSpace ℝ ι, x₀ ≠ 0 ∧ l2InitialGrowthRate A x₀ = r} := by
  refine ⟨A.reactivity, ?_⟩
  rintro r ⟨x₀, hx₀, rfl⟩
  have hsq : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  rw [l2InitialGrowthRate_eq_rayleigh A hx₀, inner_symmPart_toEuclideanLin, div_le_iff₀ hsq]
  simpa using Matrix.re_inner_le_reactivity A x₀

/-- The set of Euclidean $\ell_2$ initial growth rates over nonzero vectors is bounded below. -/
theorem bddBelow_l2InitialGrowthRate_set (A : Matrix ι ι ℝ) :
    BddBelow {r : ℝ | ∃ x₀ : EuclideanSpace ℝ ι, x₀ ≠ 0 ∧ l2InitialGrowthRate A x₀ = r} := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, fun _ ⟨x₀, hx₀, _⟩ ↦ absurd (Subsingleton.elim x₀ 0) hx₀⟩
  · exact ⟨(isHermitian_symmPart A).minEigenvalue,
      fun _ ⟨_, hx₀, hr⟩ ↦ hr ▸ (l2InitialGrowthRate_mem_Icc A hx₀).1⟩

/-- `l2Reactivity A` coincides with the canonical numerical abscissa `A.reactivity`. -/
theorem l2Reactivity_eq_reactivity (A : Matrix ι ι ℝ) :
    l2Reactivity A = A.reactivity := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [l2Reactivity_def, Matrix.reactivity_of_isEmpty]
    have hempty : {r : ℝ | ∃ x₀ : EuclideanSpace ℝ ι,
        x₀ ≠ 0 ∧ l2InitialGrowthRate A x₀ = r} = ∅ := by
      ext r
      exact ⟨fun ⟨x₀, hx₀, _⟩ ↦ (hx₀ (Subsingleton.elim x₀ 0)).elim, False.elim⟩
    rw [hempty, Real.sSup_empty]
  · obtain ⟨v, hv1, hv_eq⟩ := Matrix.exists_norm_one_re_inner_eq_reactivity A
    have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv1
    have hv_rate : l2InitialGrowthRate A v = A.reactivity := by
      rw [l2InitialGrowthRate_eq_rayleigh A hv_ne, inner_symmPart_toEuclideanLin, hv1, one_pow,
        div_one]
      simpa using hv_eq
    rw [l2Reactivity_def]
    refine le_antisymm (csSup_le ⟨A.reactivity, v, hv_ne, hv_rate⟩ ?_)
      (le_csSup (bddAbove_l2InitialGrowthRate_set A) ⟨v, hv_ne, hv_rate⟩)
    rintro r ⟨x₀, hx₀, rfl⟩
    have hsq : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
    rw [l2InitialGrowthRate_eq_rayleigh A hx₀, inner_symmPart_toEuclideanLin, div_le_iff₀ hsq]
    simpa using Matrix.re_inner_le_reactivity A x₀

/-- On a nonempty index type, `l2Reactivity A` equals $\lambda_{\max}(H(A))$. -/
theorem l2Reactivity_eq_maxEigenvalue_symmPart [Nonempty ι] (A : Matrix ι ι ℝ) :
    l2Reactivity A = (isHermitian_symmPart A).maxEigenvalue := by
  let hH := isHermitian_symmPart A
  obtain ⟨i, hi⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  let v : EuclideanSpace ℝ ι := hH.eigenvectorBasis i
  have hv1 : ‖v‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv1
  have heig : (symmPart A).toEuclideanLin v = hH.maxEigenvalue • v := by
    apply WithLp.ofLp_injective 2
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul, hi, v] using hH.mulVec_eigenvectorBasis i
  have hv_rate : l2InitialGrowthRate A v = hH.maxEigenvalue := by
    rw [l2InitialGrowthRate_eq_rayleigh A hv_ne, heig, inner_smul_right,
      real_inner_self_eq_norm_sq, hv1, one_pow, mul_one, div_one]
  rw [l2Reactivity_def]
  exact le_antisymm
    (csSup_le ⟨hH.maxEigenvalue, v, hv_ne, hv_rate⟩ fun _ ⟨_, hx₀, hr⟩ ↦
      hr ▸ (l2InitialGrowthRate_mem_Icc A hx₀).2)
    (le_csSup (bddAbove_l2InitialGrowthRate_set A) ⟨v, hv_ne, hv_rate⟩)

/-- On a nonempty index type, `l2Attenuation A` equals $\lambda_{\min}(H(A))$. -/
theorem l2Attenuation_eq_minEigenvalue_symmPart [Nonempty ι] (A : Matrix ι ι ℝ) :
    l2Attenuation A = (isHermitian_symmPart A).minEigenvalue := by
  let hH := isHermitian_symmPart A
  obtain ⟨i, hi⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
  let v : EuclideanSpace ℝ ι := hH.eigenvectorBasis i
  have hv1 : ‖v‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv1
  have heig : (symmPart A).toEuclideanLin v = hH.minEigenvalue • v := by
    apply WithLp.ofLp_injective 2
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul, hi, v] using hH.mulVec_eigenvectorBasis i
  have hv_rate : l2InitialGrowthRate A v = hH.minEigenvalue := by
    rw [l2InitialGrowthRate_eq_rayleigh A hv_ne, heig, inner_smul_right,
      real_inner_self_eq_norm_sq, hv1, one_pow, mul_one, div_one]
  rw [l2Attenuation_def]
  exact le_antisymm
    (csInf_le (bddBelow_l2InitialGrowthRate_set A) ⟨v, hv_ne, hv_rate⟩)
    (le_csInf ⟨hH.minEigenvalue, v, hv_ne, hv_rate⟩ fun _ ⟨_, hx₀, hr⟩ ↦
      hr ▸ (l2InitialGrowthRate_mem_Icc A hx₀).1)

/-- **Bendixson eigenvalue bounds**: on a nonempty index type, every complex eigenvalue of `A` has
real part in $[\lambda_{\min}(H(A)), \lambda_{\max}(H(A))]$. -/
theorem bendixson_re_spectrum_bounds [Nonempty ι] (A : Matrix ι ι ℝ) {z : ℂ}
    (hz : z ∈ spectrum ℂ A.toComplex) :
    (isHermitian_symmPart A).minEigenvalue ≤ z.re ∧
      z.re ≤ (isHermitian_symmPart A).maxEigenvalue := by
  have hupper : z.re ≤ (isHermitian_symmPart A).maxEigenvalue := by
    calc z.re ≤ A.spectralAbscissa := Matrix.re_le_spectralAbscissa hz
      _ ≤ A.reactivity := Matrix.spectralAbscissa_le_reactivity A
      _ = l2Reactivity A := (l2Reactivity_eq_reactivity A).symm
      _ = (isHermitian_symmPart A).maxEigenvalue := l2Reactivity_eq_maxEigenvalue_symmPart A
  have hneg_mem : -z ∈ spectrum ℂ (-A).toComplex := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hz ⊢
    have heq : (-z) • (1 : Matrix ι ι ℂ) - (-A).toComplex = -(z • 1 - A.toComplex) := by
      rw [Matrix.toComplex_neg, neg_smul]; abel
    rw [heq]
    intro hunit
    exact hz (by simpa only [neg_neg] using hunit.neg)
  have hneg_symm : symmPart (-A) = -symmPart A := by ext i j; simp [symmPart_apply]; ring
  have hneg_max : (isHermitian_symmPart (-A)).maxEigenvalue =
      -(isHermitian_symmPart A).minEigenvalue := by
    have hcongr : (isHermitian_symmPart (-A)).maxEigenvalue =
        (isHermitian_symmPart A).neg.maxEigenvalue := by
      rw [IsHermitian.maxEigenvalue_eq_sSup_range, IsHermitian.maxEigenvalue_eq_sSup_range,
        ← (isHermitian_symmPart (-A)).spectrum_real_eq_range_eigenvalues,
        ← (isHermitian_symmPart A).neg.spectrum_real_eq_range_eigenvalues, hneg_symm]
    rw [hcongr, (isHermitian_symmPart A).maxEigenvalue_neg]
  have hneg_le : (-z).re ≤ (-A).spectralAbscissa := Matrix.re_le_spectralAbscissa hneg_mem
  have hneg_react : (-A).spectralAbscissa ≤ -(isHermitian_symmPart A).minEigenvalue := by
    calc (-A).spectralAbscissa ≤ (-A).reactivity := Matrix.spectralAbscissa_le_reactivity (-A)
      _ = l2Reactivity (-A) := (l2Reactivity_eq_reactivity (-A)).symm
      _ = (isHermitian_symmPart (-A)).maxEigenvalue := l2Reactivity_eq_maxEigenvalue_symmPart (-A)
      _ = -(isHermitian_symmPart A).minEigenvalue := hneg_max
  exact ⟨by linarith [Complex.neg_re z], hupper⟩

/-- **Bendixson spectral-abscissa sandwich (Section 2.3, line 276)**: on a nonempty index type,
$\lambda_{\min}(H(A)) \le \mu(A) \le \lambda_{\max}(H(A))$. -/
theorem minEigenvalue_symmPart_le_spectralAbscissa_le_maxEigenvalue_symmPart [Nonempty ι]
    (A : Matrix ι ι ℝ) :
    (isHermitian_symmPart A).minEigenvalue ≤ A.spectralAbscissa ∧
      A.spectralAbscissa ≤ (isHermitian_symmPart A).maxEigenvalue := by
  obtain ⟨z, hz, hre⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa A
  simpa [hre] using bendixson_re_spectrum_bounds A hz

/-- Sandwich of `A.spectralAbscissa` between `l2Attenuation A` and `l2Reactivity A`. -/
theorem l2Attenuation_le_spectralAbscissa_le_l2Reactivity [Nonempty ι] (A : Matrix ι ι ℝ) :
    l2Attenuation A ≤ A.spectralAbscissa ∧ A.spectralAbscissa ≤ l2Reactivity A := by
  rw [l2Attenuation_eq_minEigenvalue_symmPart, l2Reactivity_eq_maxEigenvalue_symmPart]
  exact minEigenvalue_symmPart_le_spectralAbscissa_le_maxEigenvalue_symmPart A

/-- **Lemma 2.4 (Hurwitz stability implies $\ell_2$ attenuation)**: if `A` is Hurwitz-stable on a
nonempty index type, then `l2Attenuation A < 0` and `AttenuatesL2 A`. -/
theorem attenuatesL2_of_isHurwitzStable [Nonempty ι] {A : Matrix ι ι ℝ}
    (hstab : A.IsHurwitzStable) :
    l2Attenuation A < 0 ∧ AttenuatesL2 A := by
  have hatt : l2Attenuation A < 0 :=
    (l2Attenuation_le_spectralAbscissa_le_l2Reactivity A).1.trans_lt
      ((Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero A).mp hstab)
  exact ⟨hatt, attenuatesL2_iff.mpr hatt⟩

/-- **Lemma 2.4 (spectral instability implies $\ell_2$ reactivity)**: if `0 < A.spectralAbscissa`
on a nonempty index type, then `0 < l2Reactivity A` and `IsL2Reactive A`. -/
theorem isL2Reactive_of_spectralAbscissa_pos [Nonempty ι] {A : Matrix ι ι ℝ}
    (hunst : 0 < A.spectralAbscissa) :
    0 < l2Reactivity A ∧ IsL2Reactive A := by
  have hre : 0 < l2Reactivity A :=
    hunst.trans_le (l2Attenuation_le_spectralAbscissa_le_l2Reactivity A).2
  exact ⟨hre, isL2Reactive_iff.mpr hre⟩

/-- **Lemma 2.4 (Lyapunov-unboundedness variant)**: if `A` admits a forward-unbounded trajectory,
then `0 < l2Reactivity A` and `IsL2Reactive A`. -/
theorem isL2Reactive_of_exists_unbounded_metapopSolution {A : Matrix ι ι ℝ}
    (hunst : ∃ x₀ : ι → ℝ, ¬ Bornology.IsBounded (metapopSolution A x₀ '' Set.Ici 0)) :
    0 < l2Reactivity A ∧ IsL2Reactive A := by
  suffices hre : IsL2Reactive A by exact ⟨isL2Reactive_iff.mp hre, hre⟩
  by_contra hnot
  have hnonpos : A.reactivity ≤ 0 := by
    rwa [isL2Reactive_iff, l2Reactivity_eq_reactivity, not_lt] at hnot
  obtain ⟨x₀, hunb⟩ := hunst
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x₀
  refine hunb (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨‖v‖, ?_⟩)
  rintro _ ⟨t, ht, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i ↦ ?_
  let u : EuclideanSpace ℝ ι := (NormedSpace.exp (t • A)).toEuclideanLin v
  have hu_coord : u.ofLp i = metapopSolution A x₀ t i := by simp [u, v, metapopSolution_def]
  have hi_le : ‖metapopSolution A x₀ t i‖ ≤ ‖u‖ := by
    have hsq : ‖u.ofLp i‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u.ofLp j‖) (Finset.mem_univ i)
    rw [← hu_coord]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hop : ‖u‖ ≤ ‖NormedSpace.exp (t • A)‖ * ‖v‖ := by
    have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A))).le_opNorm v
    rwa [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] at h
  have hexp : ‖NormedSpace.exp (t • A)‖ ≤ 1 :=
    (Matrix.l2_opNorm_exp_le_exp_smul_reactivity A ht).trans
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht hnonpos))
  exact hi_le.trans (hop.trans (by nlinarith [norm_nonneg v]))

end StabilityBridges

end Papers.arxiv_2103_09747
