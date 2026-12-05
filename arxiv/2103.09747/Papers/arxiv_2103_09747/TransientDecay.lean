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

public import Papers.arxiv_2103_09747.ReactivityStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Transient Decay to Arbitrarily Small Population Levels

This module formalizes Section 3.2 (lines 354–436, Eqs. (9)–(10), Figure 4) of Peter D.
Harrington, Mark A. Lewis, and P. van den Driessche, *A Framework for Studying Transients in Marine
Metapopulations* (`arXiv:2103.09747v1`), verified under standard Lean axioms:

1. **General symmetric-dispersal two-patch system (lines 357–381)**: `symmDispersalMatrix`,
   Metzler structure, spectral instability (`0 < spectralAbscissa`) when `0 < b₂ - d₂`, and
   simultaneous initial attenuation in $\ell_1$ and $\ell_2$ when `b₁ - d₁ + ε < 0` with `0 < ε`.
2. **Reduced single-parameter family (Eq. (9), lines 382–435)**: `asympDecayMatrix`,
   Metzler and block-irreducibility properties, spectral instability, $\ell_2$ attenuation,
   $\ell_1$ attenuation for `0 < ε < 1`, and long-time divergence
   `l1Norm (metapopSolution (asympDecayMatrix ε) ![1, 0] t) → +∞` as `t → +∞` for `0 < ε`.
3. **Composite matched-asymptotic expansion (Eq. (10), lines 391–424)**:
   `asympDecayApproxX`, `asympDecayApproxY`, `asympDecayTotalApprox`, inner-outer matching limits,
   composite rule, and uniform $O(\varepsilon^2)$ error bounds on `[0, T / ε]` and `[0, T]`.
4. **Arbitrarily small transient minimum and threshold crossing (lines 380 & 425)**: lower
   boundedness of forward total-population trajectories, vanishing of the all-time infimum as
   `ε → 0⁺`, and transient dip below any `δ > 0` followed by divergence to `+∞`.
-/

@[expose] public section

namespace Papers.arxiv_2103_09747

open Filter Matrix NormedSpace Set
open scoped InnerProductSpace Matrix Topology

/-! ### 1. General symmetric-dispersal two-patch system (Section 3.2, lines 357–381) -/

section SymmetricDispersal

private lemma diag_mem_l2InitialGrowthRate_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (j : ι) :
    l2Attenuation A ≤ A j j ∧ A j j ≤ l2Reactivity A := by
  let e : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hnorm_sq : ‖e‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j]
    · simp [e]
    · intro i _ hij; simp [e, Pi.single_eq_of_ne hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hne : e ≠ 0 := fun h ↦ by rw [h] at hnorm_sq; norm_num at hnorm_sq
  have hinner : ⟪e, (symmPart A).toEuclideanLin e⟫_ℝ = A j j := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · have hval : ((symmPart A).toEuclideanLin e).ofLp j = symmPart A j j := by
        change (symmPart A *ᵥ Pi.single j 1) j = symmPart A j j
        rw [Matrix.mulVec_single_one]; rfl
      rw [hval]; simp [e, symmPart_apply]; ring
    · intro i _ hij
      have hzero : e.ofLp i = 0 := by simp [e, Pi.single_eq_of_ne hij]
      simp [hzero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hrate : l2InitialGrowthRate A e = A j j := by
    rw [l2InitialGrowthRate_eq_rayleigh A hne, hinner, hnorm_sq, div_one]
  exact ⟨csInf_le (bddBelow_l2InitialGrowthRate_set A) ⟨e, hne, hrate⟩,
    le_csSup (bddAbove_l2InitialGrowthRate_set A) ⟨e, hne, hrate⟩⟩

private lemma spectralAbscissa_eq_l2Reactivity_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    A.spectralAbscissa = l2Reactivity A := by
  refine le_antisymm (l2Attenuation_le_spectralAbscissa_le_l2Reactivity A).2 ?_
  have hsymm : symmPart A = A := by ext i j; simp [symmPart_apply, hA.apply i j]; ring
  let hH := isHermitian_symmPart A
  obtain ⟨k, hk⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  let v : ι → ℝ := (hH.eigenvectorBasis k).ofLp
  have hv_norm : ‖hH.eigenvectorBasis k‖ = 1 := hH.eigenvectorBasis.norm_eq_one k
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 : hH.eigenvectorBasis k = 0 := WithLp.ofLp_injective 2 h; simp [h0] at hv_norm
  have hmul : A *ᵥ v = hH.maxEigenvalue • v :=
    calc A *ᵥ v = symmPart A *ᵥ v := by rw [hsymm]
      _ = hH.eigenvalues k • v := hH.mulVec_eigenvectorBasis k
      _ = hH.maxEigenvalue • v := by rw [hk]
  have hmem : (hH.maxEigenvalue : ℂ) ∈ spectrum ℂ A.toComplex := by
    rw [Matrix.toComplex_real, mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨fun j ↦ (v j : ℂ), ?_, ?_⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hv_ne
      exact fun h ↦ hj (by simpa using congrFun h j)
    · ext i; simpa [Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hmul i)
  rw [l2Reactivity_eq_maxEigenvalue_symmPart A]
  simpa using Matrix.re_le_spectralAbscissa hmem

/-- General two-patch metapopulation matrix with intrinsic growth rates `b₁ - d₁`, `b₂ - d₂` and
symmetric dispersal rate `ε` (Section 3.2, lines 357–365). -/
def symmDispersalMatrix (b₁ d₁ b₂ d₂ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![b₁ - d₁, ε], ![ε, b₂ - d₂]]

/-- Definitional expansion of `symmDispersalMatrix`. -/
theorem symmDispersalMatrix_def (b₁ d₁ b₂ d₂ ε : ℝ) :
    symmDispersalMatrix b₁ d₁ b₂ d₂ ε = Matrix.of ![![b₁ - d₁, ε], ![ε, b₂ - d₂]] := rfl

/-- Entry `(0, 0)` of `symmDispersalMatrix`. -/
@[simp, grind =]
theorem symmDispersalMatrix_apply_zero_zero (b₁ d₁ b₂ d₂ ε : ℝ) :
    symmDispersalMatrix b₁ d₁ b₂ d₂ ε 0 0 = b₁ - d₁ := rfl

/-- Entry `(0, 1)` of `symmDispersalMatrix`. -/
@[simp, grind =]
theorem symmDispersalMatrix_apply_zero_one (b₁ d₁ b₂ d₂ ε : ℝ) :
    symmDispersalMatrix b₁ d₁ b₂ d₂ ε 0 1 = ε := rfl

/-- Entry `(1, 0)` of `symmDispersalMatrix`. -/
@[simp, grind =]
theorem symmDispersalMatrix_apply_one_zero (b₁ d₁ b₂ d₂ ε : ℝ) :
    symmDispersalMatrix b₁ d₁ b₂ d₂ ε 1 0 = ε := rfl

/-- Entry `(1, 1)` of `symmDispersalMatrix`. -/
@[simp, grind =]
theorem symmDispersalMatrix_apply_one_one (b₁ d₁ b₂ d₂ ε : ℝ) :
    symmDispersalMatrix b₁ d₁ b₂ d₂ ε 1 1 = b₂ - d₂ := rfl

/-- `symmDispersalMatrix` is real symmetric. -/
theorem isSymm_symmDispersalMatrix (b₁ d₁ b₂ d₂ ε : ℝ) :
    (symmDispersalMatrix b₁ d₁ b₂ d₂ ε).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Patch-1 initial $\ell_1$ growth rate $\lambda_1 = b_1 - d_1 + \varepsilon$. -/
theorem patchInitialGrowthRate_symmDispersalMatrix_zero (b₁ d₁ b₂ d₂ ε : ℝ) :
    patchInitialGrowthRate (symmDispersalMatrix b₁ d₁ b₂ d₂ ε) 0 = b₁ - d₁ + ε := by
  simp [Fin.sum_univ_two]

/-- Patch-2 initial $\ell_1$ growth rate $\lambda_2 = \varepsilon + (b_2 - d_2)$. -/
theorem patchInitialGrowthRate_symmDispersalMatrix_one (b₁ d₁ b₂ d₂ ε : ℝ) :
    patchInitialGrowthRate (symmDispersalMatrix b₁ d₁ b₂ d₂ ε) 1 = ε + (b₂ - d₂) := by
  simp [Fin.sum_univ_two]

/-- `symmDispersalMatrix b₁ d₁ b₂ d₂ ε` is Metzler whenever `0 ≤ ε`. -/
theorem isMetzler_symmDispersalMatrix (b₁ d₁ b₂ d₂ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (symmDispersalMatrix b₁ d₁ b₂ d₂ ε).IsMetzler := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simpa using hε
  · simpa using hε
  · exact absurd rfl hij

private lemma isBlockIrreducible_symmDispersalMatrix (b₁ d₁ b₂ d₂ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    (symmDispersalMatrix b₁ d₁ b₂ d₂ ε).IsBlockIrreducible := by
  refine ⟨inferInstance, ?_⟩
  rintro ⟨s, ⟨j, hj⟩, hs_ne, hzero⟩
  have hnot_univ : ∃ i : Fin 2, i ∉ s := by
    by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨i, hi⟩ := hnot_univ
  have hij := hzero i hi j hj
  fin_cases i <;> fin_cases j
  · exact hi hj
  · exact hε (by simpa using hij)
  · exact hε (by simpa using hij)
  · exact hi hj

/-- When `0 < b₂ - d₂`, `symmDispersalMatrix` is spectrally unstable (`0 < spectralAbscissa`). -/
theorem spectralAbscissa_symmDispersalMatrix_pos (b₁ d₁ : ℝ) {b₂ d₂ : ℝ} (hb₂ : 0 < b₂ - d₂)
    (ε : ℝ) :
    0 < (symmDispersalMatrix b₁ d₁ b₂ d₂ ε).spectralAbscissa := by
  rw [spectralAbscissa_eq_l2Reactivity_of_isSymm (isSymm_symmDispersalMatrix b₁ d₁ b₂ d₂ ε)]
  exact hb₂.trans_le
    (by simpa using (diag_mem_l2InitialGrowthRate_bounds (symmDispersalMatrix b₁ d₁ b₂ d₂ ε) 1).2)

/-- When `0 ≤ ε` and `b₁ - d₁ + ε < 0`, `symmDispersalMatrix` attenuates initially in $\ell_1$. -/
theorem attenuatesL1_symmDispersalMatrix {b₁ d₁ : ℝ} (b₂ d₂ : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hb₁ : b₁ - d₁ + ε < 0) :
    AttenuatesL1 (symmDispersalMatrix b₁ d₁ b₂ d₂ ε) := by
  rw [attenuatesL1_iff_exists_neg_patchInitialGrowthRate
    (isMetzler_symmDispersalMatrix b₁ d₁ b₂ d₂ hε)]
  exact ⟨0, by rwa [patchInitialGrowthRate_symmDispersalMatrix_zero]⟩

/-- When `0 ≤ ε` and `b₁ - d₁ + ε < 0`, `symmDispersalMatrix` attenuates initially in $\ell_2$. -/
theorem attenuatesL2_symmDispersalMatrix {b₁ d₁ : ℝ} (b₂ d₂ : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hb₁ : b₁ - d₁ + ε < 0) :
    AttenuatesL2 (symmDispersalMatrix b₁ d₁ b₂ d₂ ε) := by
  rw [attenuatesL2_iff]
  have hle : l2Attenuation (symmDispersalMatrix b₁ d₁ b₂ d₂ ε) ≤ b₁ - d₁ := by
    simpa using (diag_mem_l2InitialGrowthRate_bounds (symmDispersalMatrix b₁ d₁ b₂ d₂ ε) 0).1
  linarith

/-- **Section 3.2 general symmetric-dispersal instability with initial attenuation (lines
357–381)**: for `0 < ε`, `0 < b₂ - d₂`, and `b₁ - d₁ + ε < 0`, `symmDispersalMatrix` is Metzler and
spectrally unstable yet attenuates initially in both $\ell_1$ and $\ell_2$. -/
theorem symmDispersalMatrix_unstable_and_attenuates {b₁ d₁ b₂ d₂ ε : ℝ} (hε : 0 < ε)
    (hb₂ : 0 < b₂ - d₂) (hb₁ : b₁ - d₁ + ε < 0) :
    (symmDispersalMatrix b₁ d₁ b₂ d₂ ε).IsMetzler ∧
      0 < (symmDispersalMatrix b₁ d₁ b₂ d₂ ε).spectralAbscissa ∧
      AttenuatesL1 (symmDispersalMatrix b₁ d₁ b₂ d₂ ε) ∧
      AttenuatesL2 (symmDispersalMatrix b₁ d₁ b₂ d₂ ε) :=
  ⟨isMetzler_symmDispersalMatrix b₁ d₁ b₂ d₂ hε.le,
    spectralAbscissa_symmDispersalMatrix_pos b₁ d₁ hb₂ ε,
    attenuatesL1_symmDispersalMatrix b₂ d₂ hε.le hb₁,
    attenuatesL2_symmDispersalMatrix b₂ d₂ hε.le hb₁⟩

end SymmetricDispersal

/-! ### 2. Reduced system (Eq. (9)), exact trajectory, and long-time divergence -/

section ReducedSystem

private lemma metapopSolution_eq_of_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u : ℝ → ι → ℝ)
    (hu : ∀ t i, HasDerivAt (fun s : ℝ ↦ u s i) ((A *ᵥ u t) i) t) (t : ℝ) :
    metapopSolution A (u 0) t = u t := by
  have hconst : ∀ i : ι, (NormedSpace.exp (t • (-A)) *ᵥ u t) i = u 0 i := fun i ↦ by
    let g : ℝ → ℝ := fun s ↦ ∑ j : ι, NormedSpace.exp (s • (-A)) i j * u s j
    have hdg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
      have hsum : HasDerivAt g
          (∑ j : ι, ((NormedSpace.exp (s • (-A)) * (-A)) i j * u s j +
            NormedSpace.exp (s • (-A)) i j * (A *ᵥ u s) j)) s := by
        simpa [g] using HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
          (Matrix.hasDerivAt_exp_smul_const_apply (-A) s i j).mul (hu s j)
      refine hsum.congr_deriv ?_
      let E : Matrix ι ι ℝ := NormedSpace.exp (s • (-A))
      have hsplit : (∑ j : ι, ((E * (-A)) i j * u s j + E i j * (A *ᵥ u s) j)) =
          ((E * (-A)) *ᵥ u s) i + (E *ᵥ (A *ᵥ u s)) i := Finset.sum_add_distrib
      rw [hsplit, Matrix.mul_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec]; simp
    have heq := is_const_of_deriv_eq_zero (fun s ↦ (hdg s).differentiableAt)
      (fun s ↦ (hdg s).deriv) t 0
    have hg0 : g 0 = u 0 i := by
      change (NormedSpace.exp ((0 : ℝ) • (-A)) *ᵥ u 0) i = u 0 i; simp
    exact hg0 ▸ heq
  have hvec : NormedSpace.exp (t • (-A)) *ᵥ u t = u 0 := funext hconst
  rw [← hvec, metapopSolution_def, Matrix.mulVec_mulVec, smul_neg]
  have hcomm : Commute (t • A) (-(t • A)) := (Commute.refl (t • A)).neg_right
  rw [← Matrix.exp_add_of_commute (t • A) (-(t • A)) hcomm, add_neg_cancel, NormedSpace.exp_zero,
    Matrix.one_mulVec]

/-- Reduced single-parameter symmetric-dispersal generator
$A_\varepsilon = \begin{bmatrix} -1 & \varepsilon \\ \varepsilon & \varepsilon \end{bmatrix}$
(Eq. (9), Section 3.2, line 382). -/
def asympDecayMatrix (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-1 : ℝ), ε], ![ε, ε]]

/-- Definitional expansion of `asympDecayMatrix`. -/
theorem asympDecayMatrix_def (ε : ℝ) :
    asympDecayMatrix ε = Matrix.of ![![(-1 : ℝ), ε], ![ε, ε]] := rfl

/-- Specialization of `symmDispersalMatrix` recovering `asympDecayMatrix ε`. -/
theorem asympDecayMatrix_eq_symmDispersalMatrix (ε : ℝ) :
    asympDecayMatrix ε = symmDispersalMatrix 0 1 ε 0 ε := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [asympDecayMatrix, symmDispersalMatrix]

/-- Entry `(0, 0)` of `asympDecayMatrix`. -/
@[simp, grind =]
theorem asympDecayMatrix_apply_zero_zero (ε : ℝ) : asympDecayMatrix ε 0 0 = -1 := rfl

/-- Entry `(0, 1)` of `asympDecayMatrix`. -/
@[simp, grind =]
theorem asympDecayMatrix_apply_zero_one (ε : ℝ) : asympDecayMatrix ε 0 1 = ε := rfl

/-- Entry `(1, 0)` of `asympDecayMatrix`. -/
@[simp, grind =]
theorem asympDecayMatrix_apply_one_zero (ε : ℝ) : asympDecayMatrix ε 1 0 = ε := rfl

/-- Entry `(1, 1)` of `asympDecayMatrix`. -/
@[simp, grind =]
theorem asympDecayMatrix_apply_one_one (ε : ℝ) : asympDecayMatrix ε 1 1 = ε := rfl

/-- Patch-1 initial $\ell_1$ growth rate $\lambda_1 = -1 + \varepsilon$ of `asympDecayMatrix ε`. -/
theorem patchInitialGrowthRate_asympDecayMatrix_zero (ε : ℝ) :
    patchInitialGrowthRate (asympDecayMatrix ε) 0 = -1 + ε := by simp [Fin.sum_univ_two]

/-- Patch-2 initial $\ell_1$ growth rate $\lambda_2 = 2\varepsilon$ of `asympDecayMatrix ε`. -/
theorem patchInitialGrowthRate_asympDecayMatrix_one (ε : ℝ) :
    patchInitialGrowthRate (asympDecayMatrix ε) 1 = 2 * ε := by simp [Fin.sum_univ_two]; ring

/-- `asympDecayMatrix ε` is Metzler whenever `0 ≤ ε`. -/
theorem isMetzler_asympDecayMatrix {ε : ℝ} (hε : 0 ≤ ε) :
    (asympDecayMatrix ε).IsMetzler := by
  rw [asympDecayMatrix_eq_symmDispersalMatrix]; exact isMetzler_symmDispersalMatrix 0 1 ε 0 hε

/-- `asympDecayMatrix ε` is block-irreducible for every `0 < ε`. -/
theorem isBlockIrreducible_asympDecayMatrix {ε : ℝ} (hε : 0 < ε) :
    (asympDecayMatrix ε).IsBlockIrreducible := by
  rw [asympDecayMatrix_eq_symmDispersalMatrix]
  exact isBlockIrreducible_symmDispersalMatrix 0 1 ε 0 hε.ne'

/-- `asympDecayMatrix ε` is spectrally unstable (`0 < spectralAbscissa`) for every `0 < ε`. -/
theorem spectralAbscissa_asympDecayMatrix_pos {ε : ℝ} (hε : 0 < ε) :
    0 < (asympDecayMatrix ε).spectralAbscissa := by
  rw [asympDecayMatrix_eq_symmDispersalMatrix]
  exact spectralAbscissa_symmDispersalMatrix_pos 0 1 (by linarith) ε

/-- `asympDecayMatrix ε` attenuates initially in the Euclidean $\ell_2$ norm (`AttenuatesL2`). -/
theorem attenuatesL2_asympDecayMatrix (ε : ℝ) :
    AttenuatesL2 (asympDecayMatrix ε) := by
  rw [attenuatesL2_iff]
  have hle : l2Attenuation (asympDecayMatrix ε) ≤ -1 := by
    simpa using (diag_mem_l2InitialGrowthRate_bounds (asympDecayMatrix ε) 0).1
  linarith

/-- For `0 ≤ ε`, `asympDecayMatrix ε` attenuates in $\ell_1$ if and only if `ε < 1`. -/
theorem attenuatesL1_asympDecayMatrix_iff {ε : ℝ} (hε : 0 ≤ ε) :
    AttenuatesL1 (asympDecayMatrix ε) ↔ ε < 1 := by
  rw [attenuatesL1_iff_exists_neg_patchInitialGrowthRate (isMetzler_asympDecayMatrix hε),
    Fin.exists_fin_two]
  simp only [patchInitialGrowthRate_asympDecayMatrix_zero,
    patchInitialGrowthRate_asympDecayMatrix_one]
  exact ⟨fun h ↦ by rcases h with h0 | h1 <;> linarith, fun h ↦ Or.inl (by linarith)⟩

/-- For `0 < ε` and `ε < 1`, `asympDecayMatrix ε` attenuates initially in the $\ell_1$ norm. -/
theorem attenuatesL1_asympDecayMatrix {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    AttenuatesL1 (asympDecayMatrix ε) :=
  (attenuatesL1_asympDecayMatrix_iff hε0.le).mpr hε1

/-- Summary of spectral instability and $\ell_1$/$\ell_2$ initial attenuation of `asympDecayMatrix`
for `0 < ε < 1` (Section 3.2, lines 382–390). -/
theorem asympDecayMatrix_unstable_and_attenuates {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (asympDecayMatrix ε).IsMetzler ∧
      (asympDecayMatrix ε).IsBlockIrreducible ∧
      0 < (asympDecayMatrix ε).spectralAbscissa ∧
      AttenuatesL1 (asympDecayMatrix ε) ∧
      AttenuatesL2 (asympDecayMatrix ε) :=
  ⟨isMetzler_asympDecayMatrix hε0.le, isBlockIrreducible_asympDecayMatrix hε0,
    spectralAbscissa_asympDecayMatrix_pos hε0, attenuatesL1_asympDecayMatrix hε0 hε1,
    attenuatesL2_asympDecayMatrix ε⟩

private noncomputable def decaySqrt (ε : ℝ) : ℝ := Real.sqrt (1 + 2 * ε + 5 * ε ^ 2)

private lemma decaySqrt_sq (ε : ℝ) : decaySqrt ε ^ 2 = 1 + 2 * ε + 5 * ε ^ 2 :=
  Real.sq_sqrt (by nlinarith [sq_nonneg (1 + 5 * ε)])

private lemma decaySqrt_pos (ε : ℝ) : 0 < decaySqrt ε :=
  Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (1 + 5 * ε)])

private noncomputable def decayDelta (ε : ℝ) : ℝ := (decaySqrt ε - (1 + ε)) / 2
private noncomputable def decayMuPos (ε : ℝ) : ℝ := ε + decayDelta ε
private noncomputable def decayMuNeg (ε : ℝ) : ℝ := -1 - decayDelta ε

private noncomputable def decayExactX (ε t : ℝ) : ℝ :=
  (1 - decayDelta ε / decaySqrt ε) * Real.exp (decayMuNeg ε * t) +
    (decayDelta ε / decaySqrt ε) * Real.exp (decayMuPos ε * t)

private noncomputable def decayExactY (ε t : ℝ) : ℝ :=
  (ε / decaySqrt ε) * (Real.exp (decayMuPos ε * t) - Real.exp (decayMuNeg ε * t))

private lemma decayDelta_mul_sub (ε : ℝ) :
    (decaySqrt ε - decayDelta ε) * decayDelta ε = ε ^ 2 := by
  unfold decayDelta; linear_combination (decaySqrt_sq ε) / 4

private lemma decayDelta_bounds {ε : ℝ} (hε : 0 < ε) :
    1 + ε < decaySqrt ε ∧ 0 < decayDelta ε ∧ decayDelta ε < ε ^ 2 := by
  have hs_pos : 0 < decaySqrt ε := decaySqrt_pos ε
  have hs_sq : decaySqrt ε ^ 2 = 1 + 2 * ε + 5 * ε ^ 2 := decaySqrt_sq ε
  have hs_gt : 1 + ε < decaySqrt ε := by nlinarith [sq_pos_of_pos hε]
  have hprod : (decaySqrt ε + 1 + ε) * decayDelta ε = 2 * ε ^ 2 := by
    unfold decayDelta; linear_combination hs_sq / 2
  have hδ_pos : 0 < decayDelta ε := by unfold decayDelta; linarith
  exact ⟨hs_gt, hδ_pos, by nlinarith⟩

private lemma metapopSolution_asympDecayMatrix_eq (ε t : ℝ) :
    metapopSolution (asympDecayMatrix ε) ![1, 0] t = ![decayExactX ε t, decayExactY ε t] := by
  let u : ℝ → Fin 2 → ℝ := fun s ↦ ![decayExactX ε s, decayExactY ε s]
  have hu0 : u 0 = ![1, 0] := by ext i; fin_cases i <;> simp [u, decayExactX, decayExactY]
  rw [← hu0]
  refine metapopSolution_eq_of_hasDerivAt (asympDecayMatrix ε) u (fun s i ↦ ?_) t
  have hd_exp (c : ℝ) : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (c * Real.exp (c * s)) s := by
    simpa only [id_eq, mul_one, mul_comm (Real.exp (c * s)) c] using
      ((hasDerivAt_id s).const_mul c).exp
  have hs_ne : decaySqrt ε ≠ 0 := (decaySqrt_pos ε).ne'
  have hkey1 : (1 - decayDelta ε / decaySqrt ε) * decayMuNeg ε =
      -(1 - decayDelta ε / decaySqrt ε) - ε * (ε / decaySqrt ε) := by
    unfold decayMuNeg; field_simp [hs_ne]; linear_combination -decayDelta_mul_sub ε
  have hkey2 : (decayDelta ε / decaySqrt ε) * decayMuPos ε =
      -(decayDelta ε / decaySqrt ε) + ε * (ε / decaySqrt ε) := by
    have hs_sub : decaySqrt ε - decayDelta ε = 1 + ε + decayDelta ε := by unfold decayDelta; ring
    have hrel : (1 + ε + decayDelta ε) * decayDelta ε = ε ^ 2 := hs_sub ▸ decayDelta_mul_sub ε
    unfold decayMuPos; field_simp [hs_ne]; linear_combination hrel
  fin_cases i
  · change HasDerivAt (decayExactX ε) ((asympDecayMatrix ε *ᵥ u s) 0) s
    refine (((hd_exp (decayMuNeg ε)).const_mul (1 - decayDelta ε / decaySqrt ε)).add
      ((hd_exp (decayMuPos ε)).const_mul (decayDelta ε / decaySqrt ε))).congr_deriv ?_
    simp only [u, asympDecayMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    unfold decayExactX decayExactY
    linear_combination Real.exp (decayMuNeg ε * s) * hkey1 + Real.exp (decayMuPos ε * s) * hkey2
  · change HasDerivAt (decayExactY ε) ((asympDecayMatrix ε *ᵥ u s) 1) s
    refine (((hd_exp (decayMuPos ε)).sub (hd_exp (decayMuNeg ε))).const_mul
      (ε / decaySqrt ε)).congr_deriv ?_
    simp only [u, asympDecayMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    unfold decayExactX decayExactY decayMuPos decayMuNeg decayDelta
    field_simp [hs_ne]; ring

private lemma l1Norm_metapopSolution_asympDecayMatrix_eq {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    l1Norm (metapopSolution (asympDecayMatrix ε) ![1, 0] t) =
      decayExactX ε t + decayExactY ε t := by
  have hx₀ : ∀ j : Fin 2, 0 ≤ (![(1 : ℝ), 0] : Fin 2 → ℝ) j := fun j ↦ by fin_cases j <;> norm_num
  rw [l1Norm_of_nonneg (metapopSolution_nonneg_of_isMetzler (isMetzler_asympDecayMatrix hε) ht hx₀),
    metapopSolution_asympDecayMatrix_eq, Fin.sum_univ_two]
  rfl

/-- **Long-time divergence of the reduced system (Eq. (9), Section 3.2, line 425)**: for
every `0 < ε`, `l1Norm (metapopSolution (asympDecayMatrix ε) ![1, 0] t) → +∞` as `t → +∞`. -/
theorem tendsto_l1Norm_asympDecayMatrix_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ ↦ l1Norm (metapopSolution (asympDecayMatrix ε) ![1, 0] t)) atTop atTop := by
  obtain ⟨_, hδ_pos, _⟩ := decayDelta_bounds hε
  have hs_pos : 0 < decaySqrt ε := decaySqrt_pos ε
  have hcoeff_pos : 0 < (ε + decayDelta ε) / decaySqrt ε := div_pos (by linarith) hs_pos
  have hmu_pos : 0 < decayMuPos ε := by unfold decayMuPos; linarith
  have h1_nonneg : 0 ≤ 1 - (ε + decayDelta ε) / decaySqrt ε := by
    have hsum : decaySqrt ε = 1 + ε + 2 * decayDelta ε := by unfold decayDelta; ring
    rw [sub_nonneg, div_le_one hs_pos]; linarith
  have hdom : Tendsto (fun t : ℝ ↦ ((ε + decayDelta ε) / decaySqrt ε) * Real.exp (decayMuPos ε * t))
      atTop atTop :=
    Tendsto.const_mul_atTop hcoeff_pos
      (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hmu_pos tendsto_id))
  refine tendsto_atTop_mono' atTop ?_ hdom
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [l1Norm_metapopSolution_asympDecayMatrix_eq hε.le ht]
  have hcomb : decayExactX ε t + decayExactY ε t =
      (1 - (ε + decayDelta ε) / decaySqrt ε) * Real.exp (decayMuNeg ε * t) +
        ((ε + decayDelta ε) / decaySqrt ε) * Real.exp (decayMuPos ε * t) := by
    unfold decayExactX decayExactY; ring
  rw [hcomb]
  linarith [mul_nonneg h1_nonneg (Real.exp_pos (decayMuNeg ε * t)).le]

end ReducedSystem

/-! ### 3. Composite matched-asymptotic approximation (Eq. (10), lines 391–424) -/

section MatchedAsymptotics

/-- Leading-order composite matched-asymptotic approximation $x_{\mathrm{approx}}(t) = e^{-t}$ of
patch 1 population in Eq. (9) (Section 3.2, line 421). -/
noncomputable def asympDecayApproxX (t : ℝ) : ℝ := Real.exp (-t)

/-- Definitional expansion of `asympDecayApproxX`. -/
theorem asympDecayApproxX_def (t : ℝ) : asympDecayApproxX t = Real.exp (-t) := rfl

/-- At `t = 0`, `asympDecayApproxX 0 = 1`. -/
@[simp]
theorem asympDecayApproxX_zero : asympDecayApproxX 0 = 1 := by simp [asympDecayApproxX]

/-- Leading-order composite matched-asymptotic approximation
$y_{\mathrm{approx}}(\varepsilon, t) = \varepsilon (e^{\varepsilon t} - e^{-t})$ of patch 2
population in Eq. (9) (Section 3.2, line 422). -/
noncomputable def asympDecayApproxY (ε t : ℝ) : ℝ := ε * (Real.exp (ε * t) - Real.exp (-t))

/-- Definitional expansion of `asympDecayApproxY`. -/
theorem asympDecayApproxY_def (ε t : ℝ) :
    asympDecayApproxY ε t = ε * (Real.exp (ε * t) - Real.exp (-t)) := rfl

/-- At `t = 0`, `asympDecayApproxY ε 0 = 0`. -/
@[simp]
theorem asympDecayApproxY_zero (ε : ℝ) : asympDecayApproxY ε 0 = 0 := by simp [asympDecayApproxY]

/-- Composite matched-asymptotic total-population approximation
$N_{\mathrm{approx}}(\varepsilon, t) = e^{-t} + \varepsilon (e^{\varepsilon t} - e^{-t})$
(Eq. (10), Section 3.2, line 423). -/
noncomputable def asympDecayTotalApprox (ε t : ℝ) : ℝ :=
  Real.exp (-t) + ε * (Real.exp (ε * t) - Real.exp (-t))

/-- Definitional expansion of `asympDecayTotalApprox`. -/
theorem asympDecayTotalApprox_def (ε t : ℝ) :
    asympDecayTotalApprox ε t = Real.exp (-t) + ε * (Real.exp (ε * t) - Real.exp (-t)) := rfl

/-- `asympDecayTotalApprox` equals `asympDecayApproxX t + asympDecayApproxY ε t`. -/
theorem asympDecayTotalApprox_eq_add (ε t : ℝ) :
    asympDecayTotalApprox ε t = asympDecayApproxX t + asympDecayApproxY ε t := rfl

/-- At `t = 0`, `asympDecayTotalApprox ε 0 = 1`. -/
@[simp]
theorem asympDecayTotalApprox_zero (ε : ℝ) : asympDecayTotalApprox ε 0 = 1 := by
  simp [asympDecayTotalApprox]

/-- Inner-layer fast-time decay of `asympDecayApproxX`: $\lim_{t \to +\infty} e^{-t} = 0$, matching
the outer initial condition $X(0^+) = 0$ (`C = 0`, Section 3.2, line 415). -/
theorem tendsto_asympDecayApproxX_atTop :
    Tendsto asympDecayApproxX atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero

/-- **Inner-outer matched-asymptotic matching and composite decomposition (Eq. (10),
Section 3.2, lines 415–423)**: fast-time limits of the inner approximations
`asympDecayApproxX t = e^{-t} → 0` and `ε * (1 - asympDecayApproxX t) → ε` as `t → +∞`, slow-time
limit `ε * e^τ → ε` as `τ → 0⁺` (`C = 0, K = 1`), and Van Dyke composite identity
`inner + outer - overlap = asympDecayApproxY ε t`. -/
theorem asympDecay_inner_outer_matching (ε : ℝ) :
    Tendsto asympDecayApproxX atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ ε * (1 - asympDecayApproxX t)) atTop (𝓝 ε) ∧
      Tendsto (fun τ : ℝ ↦ ε * Real.exp τ) (𝓝[>] 0) (𝓝 ε) ∧
      ∀ t : ℝ, ε * (1 - asympDecayApproxX t) + ε * Real.exp (ε * t) - ε =
        asympDecayApproxY ε t :=
  ⟨tendsto_asympDecayApproxX_atTop,
    by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      tendsto_asympDecayApproxX_atTop).const_mul ε,
    by simpa using ((Real.continuous_exp.tendsto 0).const_mul ε).mono_left nhdsWithin_le_nhds,
    fun t ↦ by unfold asympDecayApproxX asympDecayApproxY; ring⟩

private lemma abs_sub_add_le (a b c : ℝ) : |a - b + c| ≤ |a| + |b| + |c| := by
  linarith [abs_add_le (a - b) c, abs_sub a b]

private lemma exp_sub_one_le_mul_exp (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1; linarith

private lemma abs_exp_neg_one_sub_le {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t) :
    |Real.exp ((-1 - δ) * t) - Real.exp (-t)| ≤ δ := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))]
  have hsplit : (-1 - δ) * t = -t + -(δ * t) := by ring
  rw [hsplit, Real.exp_add]
  have h1 : 1 - Real.exp (-(δ * t)) ≤ δ * t := by linarith [Real.add_one_le_exp (-(δ * t))]
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-t)).le
  have ht_exp : t * Real.exp (-t) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp t] : t ≤ Real.exp t) (Real.exp_pos (-t)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
  nlinarith

private lemma abs_exp_add_sub_le_outer {T ε δ t : ℝ} (hT : 0 < T) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε ^ 2) (ht0 : 0 ≤ t) (htT : t ≤ T / ε) :
    |Real.exp ((ε + δ) * t) - Real.exp (ε * t)| ≤ T * Real.exp (2 * T) * ε := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))]
  have hadd : (ε + δ) * t = ε * t + δ * t := by ring
  rw [hadd, Real.exp_add]
  have hεt_le : ε * t ≤ T :=
    (mul_le_mul_of_nonneg_left htT hε0.le).trans_eq (mul_div_cancel₀ T hε0.ne')
  have hδt_le_εT : δ * t ≤ ε * T := by
    calc δ * t ≤ ε ^ 2 * t := mul_le_mul_of_nonneg_right hδ ht0
      _ = ε * (ε * t) := by ring
      _ ≤ ε * T := mul_le_mul_of_nonneg_left hεt_le hε0.le
  have hexp_εt : Real.exp (ε * t) ≤ Real.exp T := Real.exp_le_exp.mpr hεt_le
  have hexp_δt : Real.exp (δ * t) ≤ Real.exp T := Real.exp_le_exp.mpr (by nlinarith)
  have hdiff_nn : 0 ≤ Real.exp (δ * t) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hδ0 ht0))
  calc Real.exp (ε * t) * Real.exp (δ * t) - Real.exp (ε * t)
    _ = Real.exp (ε * t) * (Real.exp (δ * t) - 1) := by ring
    _ ≤ Real.exp T * ((δ * t) * Real.exp (δ * t)) :=
        (mul_le_mul_of_nonneg_right hexp_εt hdiff_nn).trans
          (mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp (δ * t)) (Real.exp_pos T).le)
    _ ≤ Real.exp T * ((ε * T) * Real.exp T) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hδt_le_εT hexp_δt (Real.exp_pos _).le (by positivity)) (Real.exp_pos T).le
    _ = T * Real.exp (2 * T) * ε := by
        rw [show Real.exp (2 * T) = Real.exp T * Real.exp T by rw [← Real.exp_add, ← two_mul]]; ring

/-- **Coordinatewise uniform $O(\varepsilon^2)$ matched-asymptotic error bound on `[0, T / ε]`
(Section 3.2, lines 420–424)**. -/
theorem exists_asympDecayApprox_coord_error_bound_outer {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) (T / ε),
      |metapopSolution (asympDecayMatrix ε) ![1, 0] t 0 - asympDecayApproxX t| ≤ C * ε ^ 2 ∧
        |metapopSolution (asympDecayMatrix ε) ![1, 0] t 1 - asympDecayApproxY ε t| ≤
          C * ε ^ 2 := by
  let C : ℝ := 3 + 3 * Real.exp T + (1 + T) * Real.exp (2 * T)
  refine ⟨C, by positivity, fun ε ⟨hε0, hε1⟩ t ⟨ht0, htT⟩ ↦ ?_⟩
  obtain ⟨hs_gt, hδ0, hδ_lt⟩ := decayDelta_bounds hε0
  have hs_gt1 : 1 < decaySqrt ε := by linarith
  have hs_pos : 0 < decaySqrt ε := decaySqrt_pos ε
  have h1 : |Real.exp ((-1 - decayDelta ε) * t) - Real.exp (-t)| ≤ ε ^ 2 :=
    (abs_exp_neg_one_sub_le hδ0.le ht0).trans hδ_lt.le
  have h2 := abs_exp_add_sub_le_outer hT hε0 hε1 hδ0.le hδ_lt.le ht0 htT
  have hδs_le : decayDelta ε / decaySqrt ε ≤ ε ^ 2 :=
    (div_le_self hδ0.le hs_gt1.le).trans hδ_lt.le
  have hεs_le : ε / decaySqrt ε ≤ ε := div_le_self hε0.le hs_gt1.le
  have hεt_le : ε * t ≤ T :=
    (mul_le_mul_of_nonneg_left htT hε0.le).trans_eq (mul_div_cancel₀ T hε0.ne')
  have hexp_neg_le1 : Real.exp ((-1 - decayDelta ε) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_pos_le : Real.exp ((ε + decayDelta ε) * t) ≤ Real.exp (2 * T) := by
    refine Real.exp_le_exp.mpr ?_
    have hδt : decayDelta ε * t ≤ ε * (ε * t) := by
      have hm := mul_le_mul_of_nonneg_right hδ_lt.le ht0; linarith
    nlinarith
  rw [metapopSolution_asympDecayMatrix_eq]
  refine ⟨?_, ?_⟩
  · change |decayExactX ε t - asympDecayApproxX t| ≤ C * ε ^ 2
    have hx_split : decayExactX ε t - asympDecayApproxX t =
        (Real.exp ((-1 - decayDelta ε) * t) - Real.exp (-t)) -
          (decayDelta ε / decaySqrt ε) * Real.exp ((-1 - decayDelta ε) * t) +
          (decayDelta ε / decaySqrt ε) * Real.exp ((ε + decayDelta ε) * t) := by
      unfold decayExactX asympDecayApproxX decayMuPos decayMuNeg; ring
    have hb1 : |(decayDelta ε / decaySqrt ε) * Real.exp ((-1 - decayDelta ε) * t)| ≤ ε ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [Real.exp_pos ((-1 - decayDelta ε) * t)]
    have hb2 : |(decayDelta ε / decaySqrt ε) * Real.exp ((ε + decayDelta ε) * t)| ≤
        Real.exp (2 * T) * ε ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul hδs_le hexp_pos_le (Real.exp_pos _).le (sq_nonneg ε)).trans_eq
        (mul_comm _ _)
    rw [hx_split]
    have htri := abs_sub_add_le (Real.exp ((-1 - decayDelta ε) * t) - Real.exp (-t))
      ((decayDelta ε / decaySqrt ε) * Real.exp ((-1 - decayDelta ε) * t))
      ((decayDelta ε / decaySqrt ε) * Real.exp ((ε + decayDelta ε) * t))
    have hposT : 0 ≤ Real.exp T := (Real.exp_pos T).le
    have hpos2T : 0 ≤ T * Real.exp (2 * T) := by positivity
    dsimp only [C]; nlinarith
  · change |decayExactY ε t - asympDecayApproxY ε t| ≤ C * ε ^ 2
    have hy_split : decayExactY ε t - asympDecayApproxY ε t =
        (ε / decaySqrt ε) * (Real.exp ((ε + decayDelta ε) * t) - Real.exp (ε * t)) -
          (ε / decaySqrt ε) * (Real.exp ((-1 - decayDelta ε) * t) - Real.exp (-t)) +
          (ε / decaySqrt ε - ε) * (Real.exp (ε * t) - Real.exp (-t)) := by
      unfold decayExactY asympDecayApproxY decayMuPos decayMuNeg; ring
    have hc1 : |(ε / decaySqrt ε) * (Real.exp ((ε + decayDelta ε) * t) - Real.exp (ε * t))| ≤
        T * Real.exp (2 * T) * ε ^ 2 := by
      rw [abs_mul, abs_of_pos (div_pos hε0 hs_pos)]
      exact (mul_le_mul hεs_le h2 (abs_nonneg _) hε0.le).trans_eq (by ring)
    have hc2 : |(ε / decaySqrt ε) * (Real.exp ((-1 - decayDelta ε) * t) - Real.exp (-t))| ≤
        ε ^ 2 := by
      rw [abs_mul, abs_of_pos (div_pos hε0 hs_pos)]
      have hm := mul_le_mul hεs_le h1 (abs_nonneg _) hε0.le; nlinarith
    have hcoef_diff : |ε / decaySqrt ε - ε| ≤ 3 * ε ^ 2 := by
      have hs_rel : decaySqrt ε = 1 + ε + 2 * decayDelta ε := by unfold decayDelta; ring
      have hneg : ε / decaySqrt ε - ε = -(ε * (ε + 2 * decayDelta ε) / decaySqrt ε) := by
        field_simp [hs_pos.ne']; rw [hs_rel]; ring
      rw [hneg, abs_neg, abs_of_pos (div_pos (by positivity) hs_pos)]
      have hd := div_le_self (by positivity : 0 ≤ ε * (ε + 2 * decayDelta ε)) hs_gt1.le
      nlinarith
    have hexp_diff : |Real.exp (ε * t) - Real.exp (-t)| ≤ Real.exp T := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))]
      linarith [Real.exp_le_exp.mpr hεt_le, Real.exp_pos (-t)]
    have hc3 : |(ε / decaySqrt ε - ε) * (Real.exp (ε * t) - Real.exp (-t))| ≤
        3 * Real.exp T * ε ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul hcoef_diff hexp_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [hy_split]
    have htri := abs_sub_add_le
      ((ε / decaySqrt ε) * (Real.exp ((ε + decayDelta ε) * t) - Real.exp (ε * t)))
      ((ε / decaySqrt ε) * (Real.exp ((-1 - decayDelta ε) * t) - Real.exp (-t)))
      ((ε / decaySqrt ε - ε) * (Real.exp (ε * t) - Real.exp (-t)))
    have hpos2T : 0 ≤ Real.exp (2 * T) := (Real.exp_pos (2 * T)).le
    dsimp only [C]; nlinarith

/-- **Uniform $O(\varepsilon^2)$ total-population error bound on the outer interval `[0, T / ε]`
(Eq. (10), Section 3.2, lines 422–424)**. -/
theorem exists_asympDecayTotalApprox_error_bound_outer {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) (T / ε),
      |l1Norm (metapopSolution (asympDecayMatrix ε) ![1, 0] t) - asympDecayTotalApprox ε t| ≤
        C * ε ^ 2 := by
  obtain ⟨C₀, hC₀, hcoord⟩ := exists_asympDecayApprox_coord_error_bound_outer hT
  refine ⟨2 * C₀, by positivity, fun ε hε t ht ↦ ?_⟩
  obtain ⟨hx, hy⟩ := hcoord ε hε t ht
  rw [l1Norm_metapopSolution_asympDecayMatrix_eq hε.1.le ht.1, asympDecayTotalApprox_eq_add]
  have hmet := metapopSolution_asympDecayMatrix_eq ε t
  have hx' : |decayExactX ε t - asympDecayApproxX t| ≤ C₀ * ε ^ 2 := by simpa [hmet] using hx
  have hy' : |decayExactY ε t - asympDecayApproxY ε t| ≤ C₀ * ε ^ 2 := by simpa [hmet] using hy
  have hsplit : (decayExactX ε t + decayExactY ε t) -
      (asympDecayApproxX t + asympDecayApproxY ε t) =
      (decayExactX ε t - asympDecayApproxX t) + (decayExactY ε t - asympDecayApproxY ε t) := by
    ring
  rw [hsplit]
  linarith [abs_add_le (decayExactX ε t - asympDecayApproxX t)
    (decayExactY ε t - asympDecayApproxY ε t)]

/-- **Uniform $O(\varepsilon^2)$ total-population error bound on `[0, T]`**
(Eq. (10)). -/
theorem exists_asympDecayTotalApprox_error_bound {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) T,
      |l1Norm (metapopSolution (asympDecayMatrix ε) ![1, 0] t) - asympDecayTotalApprox ε t| ≤
        C * ε ^ 2 := by
  obtain ⟨C, hC, houter⟩ := exists_asympDecayTotalApprox_error_bound_outer hT
  refine ⟨C, hC, fun ε hε t ht ↦ houter ε hε t ⟨ht.1, ht.2.trans ?_⟩⟩
  simpa using div_le_div_of_nonneg_left hT.le hε.1 hε.2.le

end MatchedAsymptotics

/-! ### 4. Arbitrarily small transient minimum and threshold crossing (lines 380 & 425) -/

section ArbitrarilySmallMinimum

/-- Forward total-population values over `t ∈ [0, ∞)` are bounded below (by `0`). -/
theorem bddBelow_l1Norm_asympDecayMatrix_image (ε : ℝ) :
    BddBelow ((fun t : ℝ ↦ l1Norm (metapopSolution (asympDecayMatrix ε) ![1, 0] t)) ''
      Set.Ici 0) :=
  ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ l1Norm_nonneg _⟩

/-- **Arbitrarily small transient decay limit (Section 3.2, lines 380 & 425)**: as `ε → 0⁺`, the
minimum forward total population $\inf_{t \ge 0} \|x_\varepsilon(t)\|_1$ converges to `0`. -/
theorem tendsto_sInf_l1Norm_asympDecayMatrix_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ sInf ((fun t : ℝ ↦
        l1Norm (metapopSolution (asympDecayMatrix ε) ![1, 0] t)) '' Set.Ici 0))
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨tStar, htStar⟩ :=
    (tendsto_asympDecayApproxX_atTop.eventually (gt_mem_nhds (half_pos hη))).exists_forall_of_atTop
  let t₀ : ℝ := max tStar 1
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_right tStar 1)
  have hexp_lt : Real.exp (-t₀) < η / 2 := htStar t₀ (le_max_left tStar 1)
  obtain ⟨C, hC, herr⟩ := exists_asympDecayTotalApprox_error_bound ht₀_pos
  let B : ℝ := Real.exp t₀ + C
  have hB_pos : 0 < B := by positivity
  refine ⟨min 1 (η / (2 * B)), lt_min zero_lt_one (div_pos hη (by positivity)),
    fun ε hε_gt hε_dist ↦ ?_⟩
  have hε0 : 0 < ε := hε_gt
  rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hε_dist
  have hε1 : ε < 1 := hε_dist.trans_le (min_le_left _ _)
  have hε_bound : ε < η / (2 * B) := hε_dist.trans_le (min_le_right _ _)
  let S : Set ℝ :=
    (fun t : ℝ ↦ l1Norm (metapopSolution (asympDecayMatrix ε) ![1, 0] t)) '' Set.Ici 0
  have hS_nonneg : 0 ≤ sInf S :=
    le_csInf ⟨_, 0, le_rfl, rfl⟩ fun _ ⟨_, _, hr⟩ ↦ hr ▸ l1Norm_nonneg _
  have hS_le : sInf S ≤ l1Norm (metapopSolution (asympDecayMatrix ε) ![1, 0] t₀) :=
    csInf_le (bddBelow_l1Norm_asympDecayMatrix_image ε) ⟨t₀, ht₀_pos.le, rfl⟩
  have happrox := (abs_le.mp (herr ε ⟨hε0, hε1⟩ t₀ ⟨ht₀_pos.le, le_rfl⟩)).2
  have htot_le : asympDecayTotalApprox ε t₀ + C * ε ^ 2 ≤ Real.exp (-t₀) + B * ε := by
    unfold asympDecayTotalApprox; dsimp only [B]
    have hexp_εt₀ : Real.exp (ε * t₀) ≤ Real.exp t₀ := Real.exp_le_exp.mpr (by nlinarith)
    have hp1 : ε * Real.exp (ε * t₀) ≤ ε * Real.exp t₀ := mul_le_mul_of_nonneg_left hexp_εt₀ hε0.le
    have hp2 : C * ε ^ 2 ≤ C * ε := mul_le_mul_of_nonneg_left (by nlinarith) hC.le
    have hp3 : 0 ≤ ε * Real.exp (-t₀) := by positivity
    linarith
  have hBε_lt : B * ε < η / 2 := by
    have hm := mul_lt_mul_of_pos_left hε_bound hB_pos
    rwa [show B * (η / (2 * B)) = η / 2 by field_simp [hB_pos.ne']] at hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hS_nonneg]; linarith

/-- **Arbitrarily small transient dip followed by unbounded growth (Section 3.2, line 425)**: for
every threshold `δ > 0`, there exists `ε₀ > 0` such that for every `ε ∈ (0, ε₀)`, the total
population starting from `![1, 0]` drops strictly below `δ` at some time `t > 0` while eventually
diverging to `+∞` as `t → +∞`. -/
theorem exists_transient_decay_below_and_tendsto_atTop {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      (∃ t : ℝ, 0 < t ∧ l1Norm (metapopSolution (asympDecayMatrix ε) ![1, 0] t) < δ) ∧
        Tendsto (fun t : ℝ ↦ l1Norm (metapopSolution (asympDecayMatrix ε) ![1, 0] t))
          atTop atTop := by
  let δ' : ℝ := min δ 1
  have hev := tendsto_sInf_l1Norm_asympDecayMatrix_nhdsGT_zero.eventually
    (gt_mem_nhds (lt_min hδ zero_lt_one : 0 < δ'))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε₀, hε₀, hall⟩ := hev
  refine ⟨ε₀, hε₀, fun ε hε ↦ ⟨?_, tendsto_l1Norm_asympDecayMatrix_atTop hε.1⟩⟩
  have hdist : dist ε 0 < ε₀ := by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2
  have hne : ((fun t : ℝ ↦ l1Norm (metapopSolution (asympDecayMatrix ε) ![1, 0] t)) ''
      Set.Ici 0).Nonempty := ⟨_, 0, le_rfl, rfl⟩
  obtain ⟨_, ⟨t, ht0, rfl⟩, ht_lt⟩ := exists_lt_of_csInf_lt hne (hall hdist hε.1)
  have ht_ne0 : t ≠ 0 := by
    rintro rfl; dsimp only at ht_lt
    have hnorm0 : l1Norm (![(1 : ℝ), 0] : Fin 2 → ℝ) = 1 := by
      simp [l1Norm_eq_sum_abs, Fin.sum_univ_two]
    rw [metapopSolution_zero, hnorm0] at ht_lt
    exact lt_irrefl (1 : ℝ) (ht_lt.trans_le (min_le_right δ 1))
  exact ⟨t, lt_of_le_of_ne ht0 ht_ne0.symm, ht_lt.trans_le (min_le_left δ 1)⟩

end ArbitrarilySmallMinimum

end Papers.arxiv_2103_09747
