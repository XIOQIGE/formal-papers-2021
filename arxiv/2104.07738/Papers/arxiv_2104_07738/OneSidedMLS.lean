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

public import PaperLib.NumericalAnalysis.Approximation.MovingLeastSquares
public import Papers.arxiv_2104_07738.AppendixKernels
public import Papers.arxiv_2104_07738.ContinuousIB
public import Papers.arxiv_2104_07738.DiscreteIBScheme

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# One-Sided Immersed Boundary Moving Least Squares Kernels, Stability, and Constant Shift

This module formalizes the moving least squares (MLS) theory for one-sided immersed boundary (IB)
kernels from Sections 3.1–3.3 (`MLSTheory.tex`, lines 1–209, 217–218, 227–228, 356–357), Section
5.6 (`Results.tex`, lines 196–238), and Section 6 (`Conclusion.tex`, line 5) of Bale, Bhalla,
Griffith, and Tsubokura (`arXiv:2104.07738v1`):

1. **Full-support weight reproduction & Figure 2 kernel invariance**:
   Lemma 1 proving $\boldsymbol{\mathcal{L}}(\mathbf{X}) = \mathbf{1}$,
   $\boldsymbol{\Psi}(\mathbf{X}) = \mathbf{w}$, and $\|\boldsymbol{\Psi} - \mathbf{w}\| = 0$
   whenever input weights already satisfy the discrete reproducing conditions; universal Cartesian
   Gram positive definiteness and exact MLS invariance for the four moment-reproducing tensor
   kernels (`delta3Kernel`, `peskin4Kernel`, `phi5SplineKernel`, `phi6SplineKernel`); and strict
   MLS modification ($\boldsymbol{\Psi} \neq \mathbf{w}$) for `phi2SplineKernel` and `rbfKernel`.
2. **One-sided IB/MLS kernels and discrete operators**:
   body Heaviside indicator `heavisideBody`, masked weights identity
   `\label{eqn_wmls}`, `oneSidedGeneratingVec`, volume-scaled `oneSidedIBKernel`, and discrete
   operators `discOneSidedInterp` and `discOneSidedSpread`, together with interior-solid
   vanishing, exterior-fluid
   locality, $\ell^2$-adjointness, affine velocity reproduction, and exact discrete total force and
   2D/3D torque equivalence.
3. **Support-width stability of the one-sided Gram matrix (Section 5.6 & Section 6)**:
   half-space domain `halfSpaceRegion`, rank-deficiency / singularity of the one-sided Gram matrix
   for narrow kernels (`delta3Kernel` of half-width $3/2$ and `phi2SplineKernel` of half-width
   $6/5$) at half-cell interface offsets, and universal strict positive definiteness across every
   dimension $d$, grid spacing $h > 0$, origin $\mathbf{x}_0$, marker $\mathbf{X}$, and normal
   $\mathbf{n}$ for width-$\ge 2$ kernels (`peskin4Kernel`, `phi5SplineKernel`, `phi6SplineKernel`).
4. **Undershoot and overshoot of unshifted one-sided MLS**:
   strict half-space sign-indefiniteness (`exists_neg_and_overshoot_of_strict_halfSpace`) proving
   both negative tail undershoots ($\exists i, \Psi_i < 0$) and positive sum overshoot
   ($\sum_{\Psi_i > 0} \Psi_i > 1$), instantiated on off-grid one-sided `peskin4Kernel` weights.
5. **Constant nullspace shift & Lemma 2**:
   `constShiftWeights`, denominator identity $1 + N c$, zeroth-moment preservation for arbitrary
   $\mathbf{X}$, shifted moment formula `\label{eqn_psim}`, Lemma 2 first-moment preservation on
   centrally symmetric stencils and cell centroids `X = uniformGridCenter d x0 h idx0`, vanishing
   mixed odd-degree bilinear moments versus non-vanishing even-degree quadratic moments, and loss
   of one-sidedness on masked interior nodes.

## Main declarations

* **Section 3.1 (Lemma 1 & full-support kernels)**:
  `Papers.arxiv_2104_07738.basisMatrix_centeredLinearBasis_mulVec_eq_targetVec_iff`,
  `Papers.arxiv_2104_07738.trivial_factorVec_and_generatingVec_of_one_mem_span`,
  `Papers.arxiv_2104_07738.trivial_factorVec_and_generatingVec_of_moments`,
  `Papers.arxiv_2104_07738.posDef_gramMatrix_of_unitHypercube`,
  `Papers.arxiv_2104_07738.posDef_gramMatrix_fullSupport_tensorKernelWeight`,
  `Papers.arxiv_2104_07738.fullSupport_mls_invariance_delta3Kernel`,
  `Papers.arxiv_2104_07738.fullSupport_mls_invariance_peskin4Kernel`,
  `Papers.arxiv_2104_07738.fullSupport_mls_invariance_phi5SplineKernel`,
  `Papers.arxiv_2104_07738.fullSupport_mls_invariance_phi6SplineKernel`,
  `Papers.arxiv_2104_07738.fullSupport_mls_modifies_phi2SplineKernel`,
  `Papers.arxiv_2104_07738.fullSupport_mls_modifies_rbfKernel`.
* **Section 3.2 (One-sided MLS operators)**:
  `Papers.arxiv_2104_07738.heavisideBody`,
  `Papers.arxiv_2104_07738.oneSidedWeightKernel_eq_mul_heavisideBody`,
  `Papers.arxiv_2104_07738.oneSidedGeneratingVec`,
  `Papers.arxiv_2104_07738.oneSidedIBKernel`,
  `Papers.arxiv_2104_07738.discOneSidedInterp`,
  `Papers.arxiv_2104_07738.discOneSidedSpread`,
  `Papers.arxiv_2104_07738.discOneSidedInterp_congr_plus`,
  `Papers.arxiv_2104_07738.discOneSidedSpread_eq_zero_of_notMem`,
  `Papers.arxiv_2104_07738.discOneSidedSpread_inner_eq_discOneSidedInterp_inner`,
  `Papers.arxiv_2104_07738.sum_discOneSidedSpread_eq`,
  `Papers.arxiv_2104_07738.sum_torque2D_discOneSidedSpread_eq`,
  `Papers.arxiv_2104_07738.sum_torque3D_discOneSidedSpread_eq`.
* **Section 5.6 (Support-width Gram stability)**:
  `Papers.arxiv_2104_07738.halfSpaceRegion`,
  `Papers.arxiv_2104_07738.not_isUnit_oneSided_gramMatrix_delta3_halfCell`,
  `Papers.arxiv_2104_07738.not_isUnit_oneSided_gramMatrix_phi2_halfCell`,
  `Papers.arxiv_2104_07738.posDef_oneSided_gramMatrix_peskin4_halfSpace`,
  `Papers.arxiv_2104_07738.posDef_oneSided_gramMatrix_phi5_halfSpace`,
  `Papers.arxiv_2104_07738.posDef_oneSided_gramMatrix_phi6_halfSpace`.
* **Section 3.4 / 3.5 (Undershoot & overshoot)**:
  `Papers.arxiv_2104_07738.exists_neg_and_overshoot_of_strict_halfSpace`,
  `Papers.arxiv_2104_07738.peskin4_oneSided_exists_neg_and_overshoot_of_offGrid`.
* **Section 3.3 (Constant shift & Lemma 2)**:
  `Papers.arxiv_2104_07738.constShiftWeights`,
  `Papers.arxiv_2104_07738.constShiftWeights_eq_div_one_add_card_mul`,
  `Papers.arxiv_2104_07738.sum_constShiftWeights_eq_one`,
  `Papers.arxiv_2104_07738.basisMatrix_mulVec_constShiftWeights`,
  `Papers.arxiv_2104_07738.constShiftWeights_first_moment_eq_zero_of_involutive`,
  `Papers.arxiv_2104_07738.symmBoxStencil`,
  `Papers.arxiv_2104_07738.constShiftWeights_moments_at_uniformGridCenter`,
  `Papers.arxiv_2104_07738.constShiftWeights_mixed_bilinear_eq_zero`,
  `Papers.arxiv_2104_07738.constShiftWeights_second_moment_ne_zero`,
  `Papers.arxiv_2104_07738.constShiftWeights_of_eq_zero`.

## Source correspondence

* `arXiv:2104.07738v1`, Section 3.1 (`MLSTheory.tex`, lines 86–121): Lemma 1 and full-support
  kernel invariance / modification theorems.
* `arXiv:2104.07738v1`, Section 3.2 (`MLSTheory.tex`, lines 122–159): `heavisideBody`,
  `oneSidedGeneratingVec`, `oneSidedIBKernel`,
  `discOneSidedInterp`, `discOneSidedSpread`, and conservation/decoupling theorems.
* `arXiv:2104.07738v1`, Section 3.3 (`MLSTheory.tex`, lines 161–209, 226–228): `constShiftWeights`,
  Lemma 2, symmetric-stencil higher-moment remarks, and loss of one-sidedness.
* `arXiv:2104.07738v1`, Sections 3.4–3.5 (`MLSTheory.tex`, lines 217–218, 356–357):
  `exists_neg_and_overshoot_of_strict_halfSpace` and
  `peskin4_oneSided_exists_neg_and_overshoot_of_offGrid`.
* `arXiv:2104.07738v1`, Section 5.6 (`Results.tex`, lines 196–238) and Section 6
  (`Conclusion.tex`, line 5): narrow-kernel Gram singularity and universal width-$\ge 2$ half-space
  Gram positive definiteness.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_07738

open Matrix
open scoped BigOperators Matrix RealInnerProductSpace

/-! ### 1. Section 3.1: Lemma 1 and Full-Support Two-Sided Kernel Invariance -/

section FullSupportInvariance

/-- A weight vector `w : ι → ℝ` satisfies `A *ᵥ w = P(X)` for `centeredLinearBasis d X` iff its
zeroth moment is `1` and all `d` centered first moments vanish (`MLSTheory.tex` lines 88–92). -/
theorem basisMatrix_centeredLinearBasis_mulVec_eq_targetVec_iff {d : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (X : EuclideanSpace ℝ (Fin d)) :
    MovingLeastSquares.basisMatrix (MovingLeastSquares.centeredLinearBasis d X) x *ᵥ w =
        MovingLeastSquares.targetVec (MovingLeastSquares.centeredLinearBasis d X) X ↔
      (∑ i : ι, w i = 1) ∧ ∀ a : Fin d, ∑ i : ι, (x i a - X a) * w i = 0 := by
  rw [funext_iff, Fin.forall_fin_succ]
  simp [Matrix.mulVec, dotProduct]

/-- **Lemma 1 (`\label{lem:trivial_psi}`, general polynomial basis form).** When `1` lies in the
span of `p`, `gramMatrix p x w` is invertible, and `A *ᵥ w = P(X)`, `factorVec` is identically `1`,
`generatingVec` equals `w`, and both the `L^∞` and discrete `L^2` differences vanish. -/
theorem trivial_factorVec_and_generatingVec_of_one_mem_span {α κ ι : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} {X : α}
    (h1 : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range p))
    (hG : IsUnit (MovingLeastSquares.gramMatrix p x w))
    (hw : MovingLeastSquares.basisMatrix p x *ᵥ w = MovingLeastSquares.targetVec p X) :
    MovingLeastSquares.factorVec p x w X = (fun _ ↦ 1) ∧
      MovingLeastSquares.generatingVec p x w X = w ∧
      ‖MovingLeastSquares.generatingVec p x w X - w‖ = 0 ∧
      ∑ i : ι, (MovingLeastSquares.generatingVec p x w X i - w i) ^ 2 = 0 := by
  obtain ⟨_, hfac, hgen, _⟩ := MovingLeastSquares.fixedPoint_of_one_mem_span h1 hG hw
  refine ⟨hfac, hgen, by rw [hgen, sub_self, norm_zero], ?_⟩
  rw [hgen]; simp

/-- **Lemma 1 (`\label{lem:trivial_psi}`, centered affine basis form).** If `w` has invertible
linear MLS Gram matrix at `X` and satisfies `∑ i, w i = 1` and `∑ i, (x_i a - X_a) w_i = 0`, then
`multipliers = e_0`, `factorVec = 1`, `generatingVec = w`, and `‖Ψ - w‖ = 0`. -/
theorem trivial_factorVec_and_generatingVec_of_moments {d : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {w : ι → ℝ} {X : EuclideanSpace ℝ (Fin d)}
    (hG : IsUnit (MovingLeastSquares.gramMatrix (MovingLeastSquares.centeredLinearBasis d X) x w))
    (hm0 : ∑ i : ι, w i = 1) (hm1 : ∀ a : Fin d, ∑ i : ι, (x i a - X a) * w i = 0) :
    MovingLeastSquares.multipliers (MovingLeastSquares.centeredLinearBasis d X) x w X =
        Pi.single 0 1 ∧
      MovingLeastSquares.factorVec (MovingLeastSquares.centeredLinearBasis d X) x w X =
        (fun _ ↦ 1) ∧
      MovingLeastSquares.generatingVec (MovingLeastSquares.centeredLinearBasis d X) x w X = w ∧
      ‖MovingLeastSquares.generatingVec (MovingLeastSquares.centeredLinearBasis d X) x w X - w‖ =
        0 ∧
      ∑ i : ι, (MovingLeastSquares.generatingVec
        (MovingLeastSquares.centeredLinearBasis d X) x w X i - w i) ^ 2 = 0 := by
  have hw := (basisMatrix_centeredLinearBasis_mulVec_eq_targetVec_iff x w X).mpr ⟨hm0, hm1⟩
  have he : (MovingLeastSquares.basisMatrix (MovingLeastSquares.centeredLinearBasis d X) x)ᵀ *ᵥ
      (Pi.single (0 : Fin (d + 1)) (1 : ℝ)) = fun _ ↦ 1 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      MovingLeastSquares.basisMatrix_apply]
    rw [Fin.sum_univ_succ]; simp
  obtain ⟨hmult, hfac, hgen⟩ :=
    MovingLeastSquares.fixedPoint_of_transpose_basisMatrix_mulVec_eq_one hG he hw
  refine ⟨hmult, hfac, hgen, by rw [hgen, sub_self, norm_zero], ?_⟩
  rw [hgen]; simp

/-- **Unit-hypercube positive-definiteness criterion.** For `0 ≤ w i` and `0 < h`, if every vertex
of a unit `2^d` grid hypercube `∏_a {m_a, m_a + 1}` appears with strictly positive weight, then
`gramMatrix (centeredLinearBasis d X) x w` is strictly positive definite (`Matrix.PosDef`). -/
theorem posDef_gramMatrix_of_unitHypercube {d : ℕ} {ι : Type*} [Fintype ι]
    (x0 X : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h)
    (x : ι → EuclideanSpace ℝ (Fin d)) {w : ι → ℝ} (hw : ∀ i : ι, 0 ≤ w i) (m : Fin d → ℤ)
    (hcube : ∀ idx : Fin d → ℤ, (∀ a : Fin d, idx a = m a ∨ idx a = m a + 1) →
      ∃ i : ι, x i = uniformGridCenter d x0 h idx ∧ 0 < w i) :
    (MovingLeastSquares.gramMatrix (MovingLeastSquares.centeredLinearBasis d X) x w).PosDef := by
  rw [MovingLeastSquares.posDef_gramMatrix_iff_linearIndependent _ x hw,
    Fintype.linearIndependent_iff]
  intro c hc
  have heval : ∀ idx : Fin d → ℤ, (∀ a : Fin d, idx a = m a ∨ idx a = m a + 1) →
      c 0 + ∑ b : Fin d, c b.succ * (uniformGridCenter d x0 h idx b - X b) = 0 := by
    intro idx hidx
    obtain ⟨i, hxi, hwi⟩ := hcube idx hidx
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_succ,
      MovingLeastSquares.centeredLinearBasis_zero, mul_one,
      MovingLeastSquares.centeredLinearBasis_succ, hxi] using congrFun hc ⟨i, hwi⟩
  have hm0 := heval m (fun _ ↦ Or.inl rfl)
  have hc_succ : ∀ a : Fin d, c a.succ = 0 := fun a ↦ by
    let idx_a : Fin d → ℤ := Function.update m a (m a + 1)
    have hma := heval idx_a fun b ↦ by
      by_cases hba : b = a
      · rw [hba]; exact Or.inr (Function.update_self a (m a + 1) m)
      · exact Or.inl (Function.update_of_ne hba (m a + 1) m)
    have hdiff : (∑ b : Fin d, c b.succ * (uniformGridCenter d x0 h idx_a b - X b)) -
        (∑ b : Fin d, c b.succ * (uniformGridCenter d x0 h m b - X b)) = c a.succ * h := by
      rw [← Finset.sum_sub_distrib,
        Finset.sum_eq_single a (fun b _ hba ↦ ?_) (fun ha ↦ absurd (Finset.mem_univ a) ha)]
      · simp only [idx_a, Function.update_self, uniformGridCenter_apply]; push_cast; ring
      · simp only [idx_a, uniformGridCenter_apply, Function.update_of_ne hba, sub_self]
    exact (mul_eq_zero.mp (by linarith : c a.succ * h = 0)).resolve_right hh.ne'
  have hc0 : c 0 = 0 := by
    have hsum0 : ∑ b : Fin d, c b.succ * (uniformGridCenter d x0 h m b - X b) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by rw [hc_succ b, zero_mul]
    linarith
  exact fun j ↦ Fin.cases hc0 hc_succ j

private lemma coord_sub_div_eq {d : ℕ} (x0 X : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : h ≠ 0)
    (idx : Fin d → ℤ) (a : Fin d) :
    (uniformGridCenter d x0 h idx a - X a) / h = (idx a : ℝ) - (X a - x0 a) / h := by
  rw [uniformGridCenter_apply]; field_simp [hh]; ring

/-- **Full-support Cartesian Gram positive definiteness.** For any nonnegative 1D kernel `φ` with
`0 < φ r ↔ |r| < R` and `1 < R`, the linear MLS Gram matrix of `tensorKernelWeight d φ h` on any
full-support Cartesian stencil `Fintype.piFinset s` is strictly positive definite. -/
theorem posDef_gramMatrix_fullSupport_tensorKernelWeight {d : ℕ} {φ : ℝ → ℝ} {R h : ℝ}
    (hR : 1 < R) (hh : 0 < h) (hφ_nonneg : ∀ r : ℝ, 0 ≤ φ r) (hφ_pos : ∀ r : ℝ, 0 < φ r ↔ |r| < R)
    (x0 X : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hs : ∀ a : Fin d, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < R → k ∈ s a) :
    (MovingLeastSquares.gramMatrix (MovingLeastSquares.centeredLinearBasis d X)
      (fun idx : ↥(Fintype.piFinset s) ↦ uniformGridCenter d x0 h idx.1)
      (fun idx : ↥(Fintype.piFinset s) ↦
        tensorKernelWeight d φ h (uniformGridCenter d x0 h idx.1) X)).PosDef := by
  let m : Fin d → ℤ := fun a ↦ ⌊(X a - x0 a) / h⌋
  refine posDef_gramMatrix_of_unitHypercube x0 X hh _
    (fun _ ↦ tensorKernelWeight_nonneg hφ_nonneg h _ X) m fun idx hidx ↦ ?_
  have hlt : ∀ a : Fin d, |(idx a : ℝ) - (X a - x0 a) / h| < R := fun a ↦ by
    set u := (X a - x0 a) / h
    have h1 := Int.floor_le u; have h2 := Int.lt_floor_add_one u
    rcases hidx a with ha | ha <;> rw [ha]
    · dsimp only [m]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · dsimp only [m]; push_cast; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨⟨idx, Fintype.mem_piFinset.mpr fun a ↦ hs a (idx a) (hlt a)⟩, rfl,
    (tensorKernelWeight_pos_iff hφ_nonneg h _ X).mpr fun a ↦ ?_⟩
  rw [coord_sub_div_eq x0 X hh.ne' idx a]; exact (hφ_pos _).mpr (hlt a)

private lemma sum_coe_piFinset {d : ℕ} (s : Fin d → Finset ℤ) (f : (Fin d → ℤ) → ℝ) :
    (∑ idx : ↥(Fintype.piFinset s), f idx.1) = ∑ idx ∈ Fintype.piFinset s, f idx :=
  Finset.sum_coe_sort (Fintype.piFinset s) f

/-- General full-support Cartesian MLS invariance theorem for any nonnegative 1D kernel `φ` of
positivity half-width `1 < R` satisfying the 1D zeroth (`= 1`) and first (`= 0`) discrete moment
conditions (`MLSTheory.tex` lines 96–120, Lemma 1 & Figure 2). -/
theorem fullSupport_mls_invariance_of_moments {d : ℕ} {φ : ℝ → ℝ} {R h : ℝ}
    (hR : 1 < R) (hh : 0 < h) (hφ_nonneg : ∀ r : ℝ, 0 ≤ φ r) (hφ_pos : ∀ r : ℝ, 0 < φ r ↔ |r| < R)
    (x0 X : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hs : ∀ a : Fin d, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < R → k ∈ s a)
    (hm0 : ∀ a : Fin d, ∑ k ∈ s a, φ ((k : ℝ) - (X a - x0 a) / h) = 1)
    (hm1 : ∀ a : Fin d, ∑ k ∈ s a,
      ((k : ℝ) - (X a - x0 a) / h) * φ ((k : ℝ) - (X a - x0 a) / h) = 0) :
    let p := MovingLeastSquares.centeredLinearBasis d X
    let x := fun idx : ↥(Fintype.piFinset s) ↦ uniformGridCenter d x0 h idx.1
    let w := fun idx : ↥(Fintype.piFinset s) ↦ tensorKernelWeight d φ h (x idx) X
    (MovingLeastSquares.gramMatrix p x w).PosDef ∧
      MovingLeastSquares.factorVec p x w X = (fun _ ↦ 1) ∧
      MovingLeastSquares.generatingVec p x w X = w ∧
      ‖MovingLeastSquares.generatingVec p x w X - w‖ = 0 := by
  intro p x w
  have hpos := posDef_gramMatrix_fullSupport_tensorKernelWeight hR hh hφ_nonneg hφ_pos x0 X s hs
  have hsum0 : ∑ idx : ↥(Fintype.piFinset s), w idx = 1 :=
    (sum_coe_piFinset s fun idx ↦ tensorKernelWeight d φ h (uniformGridCenter d x0 h idx) X).trans
      (sum_tensorKernelWeight_eq_one hh.ne' x0 X s hm0)
  have hsum1 : ∀ a : Fin d, ∑ idx : ↥(Fintype.piFinset s), (x idx a - X a) * w idx = 0 := fun a ↦
    (sum_coe_piFinset s fun idx ↦ (uniformGridCenter d x0 h idx a - X a) *
      tensorKernelWeight d φ h (uniformGridCenter d x0 h idx) X).trans
      (sum_coord_mul_tensorKernelWeight_eq_zero hh.ne' x0 X s hm1 a)
  obtain ⟨_, hfac, hgen, hnorm, _⟩ :=
    trivial_factorVec_and_generatingVec_of_moments hpos.isUnit hsum0 hsum1
  exact ⟨hpos, hfac, hgen, hnorm⟩

/-- Full-support Gram positive definiteness and exact MLS invariance (`factorVec = 1`,
`generatingVec = w`, `‖Ψ - w‖ = 0`) for `delta3Kernel` in arbitrary dimension `d`. -/
theorem fullSupport_mls_invariance_delta3Kernel {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x0 X : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hs : ∀ a : Fin d, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < 3 / 2 → k ∈ s a) :
    let p := MovingLeastSquares.centeredLinearBasis d X
    let x := fun idx : ↥(Fintype.piFinset s) ↦ uniformGridCenter d x0 h idx.1
    let w := fun idx : ↥(Fintype.piFinset s) ↦ tensorKernelWeight d delta3Kernel h (x idx) X
    (MovingLeastSquares.gramMatrix p x w).PosDef ∧
      MovingLeastSquares.factorVec p x w X = (fun _ ↦ 1) ∧
      MovingLeastSquares.generatingVec p x w X = w ∧
      ‖MovingLeastSquares.generatingVec p x w X - w‖ = 0 :=
  fullSupport_mls_invariance_of_moments (by norm_num) hh delta3Kernel_nonneg
    (fun _ ↦ delta3Kernel_pos_iff) x0 X s hs
    (fun a ↦ sum_delta3Kernel_eq_one _ (hs a)) (fun a ↦ sum_mul_delta3Kernel_eq_zero _ (hs a))

/-- Full-support Gram positive definiteness and exact MLS invariance (`factorVec = 1`,
`generatingVec = w`, `‖Ψ - w‖ = 0`) for `peskin4Kernel` in arbitrary dimension `d` (Figure 2). -/
theorem fullSupport_mls_invariance_peskin4Kernel {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x0 X : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hs : ∀ a : Fin d, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < 2 → k ∈ s a) :
    let p := MovingLeastSquares.centeredLinearBasis d X
    let x := fun idx : ↥(Fintype.piFinset s) ↦ uniformGridCenter d x0 h idx.1
    let w := fun idx : ↥(Fintype.piFinset s) ↦ tensorKernelWeight d peskin4Kernel h (x idx) X
    (MovingLeastSquares.gramMatrix p x w).PosDef ∧
      MovingLeastSquares.factorVec p x w X = (fun _ ↦ 1) ∧
      MovingLeastSquares.generatingVec p x w X = w ∧
      ‖MovingLeastSquares.generatingVec p x w X - w‖ = 0 :=
  fullSupport_mls_invariance_of_moments (by norm_num) hh peskin4Kernel_nonneg
    (fun _ ↦ peskin4Kernel_pos_iff) x0 X s hs
    (fun a ↦ sum_peskin4Kernel_eq_one _ (hs a)) (fun a ↦ sum_mul_peskin4Kernel_eq_zero _ (hs a))

/-- Full-support Gram positive definiteness and exact MLS invariance (`factorVec = 1`,
`generatingVec = w`, `‖Ψ - w‖ = 0`) for `phi5SplineKernel` in arbitrary dimension `d` (Figure 2). -/
theorem fullSupport_mls_invariance_phi5SplineKernel {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x0 X : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hs : ∀ a : Fin d, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < 5 / 2 → k ∈ s a) :
    let p := MovingLeastSquares.centeredLinearBasis d X
    let x := fun idx : ↥(Fintype.piFinset s) ↦ uniformGridCenter d x0 h idx.1
    let w := fun idx : ↥(Fintype.piFinset s) ↦ tensorKernelWeight d phi5SplineKernel h (x idx) X
    (MovingLeastSquares.gramMatrix p x w).PosDef ∧
      MovingLeastSquares.factorVec p x w X = (fun _ ↦ 1) ∧
      MovingLeastSquares.generatingVec p x w X = w ∧
      ‖MovingLeastSquares.generatingVec p x w X - w‖ = 0 :=
  fullSupport_mls_invariance_of_moments (by norm_num) hh phi5SplineKernel_nonneg
    (fun _ ↦ phi5SplineKernel_pos_iff) x0 X s hs
    (fun a ↦ sum_phi5SplineKernel_eq_one _ (hs a))
    (fun a ↦ sum_mul_phi5SplineKernel_eq_zero _ (hs a))

/-- Full-support Gram positive definiteness and exact MLS invariance (`factorVec = 1`,
`generatingVec = w`, `‖Ψ - w‖ = 0`) for `phi6SplineKernel` in arbitrary dimension `d` (Figure 2). -/
theorem fullSupport_mls_invariance_phi6SplineKernel {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x0 X : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hs : ∀ a : Fin d, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < 3 → k ∈ s a) :
    let p := MovingLeastSquares.centeredLinearBasis d X
    let x := fun idx : ↥(Fintype.piFinset s) ↦ uniformGridCenter d x0 h idx.1
    let w := fun idx : ↥(Fintype.piFinset s) ↦ tensorKernelWeight d phi6SplineKernel h (x idx) X
    (MovingLeastSquares.gramMatrix p x w).PosDef ∧
      MovingLeastSquares.factorVec p x w X = (fun _ ↦ 1) ∧
      MovingLeastSquares.generatingVec p x w X = w ∧
      ‖MovingLeastSquares.generatingVec p x w X - w‖ = 0 :=
  fullSupport_mls_invariance_of_moments (by norm_num) hh phi6SplineKernel_nonneg
    (fun _ ↦ phi6SplineKernel_pos_iff) x0 X s hs
    (fun a ↦ sum_phi6SplineKernel_eq_one _ (hs a))
    (fun a ↦ sum_mul_phi6SplineKernel_eq_zero _ (hs a))

/-- Whenever `gramMatrix (centeredLinearBasis d X) x w` is invertible and `∑ i, w i ≠ 1`, the MLS
procedure strictly modifies `w` (`generatingVec ≠ w` and `0 < ‖Ψ - w‖`). -/
theorem generatingVec_ne_self_of_sum_ne_one {d : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {w : ι → ℝ} {X : EuclideanSpace ℝ (Fin d)}
    (hG : IsUnit (MovingLeastSquares.gramMatrix (MovingLeastSquares.centeredLinearBasis d X) x w))
    (hsum : ∑ i : ι, w i ≠ 1) :
    MovingLeastSquares.generatingVec (MovingLeastSquares.centeredLinearBasis d X) x w X ≠ w ∧
      0 < ‖MovingLeastSquares.generatingVec
        (MovingLeastSquares.centeredLinearBasis d X) x w X - w‖ := by
  have hne : MovingLeastSquares.generatingVec
      (MovingLeastSquares.centeredLinearBasis d X) x w X ≠ w := fun heq ↦ by
    have hrep := MovingLeastSquares.basisMatrix_mulVec_generatingVec hG X
    rw [heq, basisMatrix_centeredLinearBasis_mulVec_eq_targetVec_iff] at hrep
    exact hsum hrep.1
  exact ⟨hne, norm_sub_pos_iff.mpr hne⟩

private lemma sum_fullSupport_tensorKernelWeight_at_origin {d : ℕ} {φ : ℝ → ℝ} {R h : ℝ}
    (hh : h ≠ 0) (hzero : ∀ r : ℝ, R ≤ |r| → φ r = 0)
    (x0 : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hs : ∀ a : Fin d, ∀ k : ℤ, |(k : ℝ) - 0| < R → k ∈ s a) :
    ∑ idx ∈ Fintype.piFinset s,
        tensorKernelWeight d φ h (uniformGridCenter d x0 h idx) x0 =
      (∑' k : ℤ, φ ((k : ℝ) - 0)) ^ d := by
  have h1d : ∀ a : Fin d, ∑ k ∈ s a, φ ((k : ℝ) - 0) = ∑' k : ℤ, φ ((k : ℝ) - 0) := fun a ↦
    (tsum_eq_sum fun k hk ↦ hzero _ (le_of_not_gt fun hlt ↦ hk (hs a k hlt))).symm
  have hprod : ∑ idx ∈ Fintype.piFinset s,
        tensorKernelWeight d φ h (uniformGridCenter d x0 h idx) x0 =
      ∏ a : Fin d, ∑ k ∈ s a, φ ((k : ℝ) - 0) := by
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [tensorKernelWeight_def]
    exact Finset.prod_congr rfl fun a _ ↦ by
      rw [coord_sub_div_eq x0 x0 hh idx a, sub_self, zero_div]
  rw [hprod]; simp_rw [h1d, Finset.prod_const, Finset.card_fin]

/-- **Strict MLS modification of `phi2SplineKernel` (`MLSTheory.tex` line 120, Figure 2).** In
every positive dimension `d + 1` (including 1D and 2D), on any full-support Cartesian stencil
around `x0`, `phi2SplineKernel` has a strictly positive definite Gram matrix yet satisfies
`∑ w = (55 / 81) ^ (d + 1) ≠ 1`, so `generatingVec ≠ w` and `0 < ‖Ψ - w‖`. -/
theorem fullSupport_mls_modifies_phi2SplineKernel (d : ℕ) {h : ℝ} (hh : 0 < h)
    (x0 : EuclideanSpace ℝ (Fin (d + 1))) (s : Fin (d + 1) → Finset ℤ)
    (hs : ∀ a : Fin (d + 1), ∀ k : ℤ, |(k : ℝ)| < 6 / 5 → k ∈ s a) :
    let x := fun idx : ↥(Fintype.piFinset s) ↦ uniformGridCenter (d + 1) x0 h idx.1
    let w := fun idx : ↥(Fintype.piFinset s) ↦
      tensorKernelWeight (d + 1) phi2SplineKernel h (x idx) x0
    (MovingLeastSquares.gramMatrix (MovingLeastSquares.centeredLinearBasis (d + 1) x0) x w).PosDef ∧
      MovingLeastSquares.generatingVec
        (MovingLeastSquares.centeredLinearBasis (d + 1) x0) x w x0 ≠ w ∧
      0 < ‖MovingLeastSquares.generatingVec
        (MovingLeastSquares.centeredLinearBasis (d + 1) x0) x w x0 - w‖ := by
  intro x w
  have hs' : ∀ a : Fin (d + 1), ∀ k : ℤ, |(k : ℝ) - (x0 a - x0 a) / h| < 6 / 5 → k ∈ s a := by
    simpa only [sub_self, zero_div, sub_zero] using hs
  have hs0 : ∀ a : Fin (d + 1), ∀ k : ℤ, |(k : ℝ) - 0| < 6 / 5 → k ∈ s a := fun a k hk ↦
    hs a k (by simpa only [sub_zero] using hk)
  have hpos := posDef_gramMatrix_fullSupport_tensorKernelWeight (by norm_num) hh
    phi2SplineKernel_nonneg (fun _ ↦ phi2SplineKernel_pos_iff) x0 x0 s hs'
  have hsum_ne : ∑ idx : ↥(Fintype.piFinset s), w idx ≠ 1 := by
    rw [sum_coe_piFinset s fun idx ↦
        tensorKernelWeight (d + 1) phi2SplineKernel h (uniformGridCenter (d + 1) x0 h idx) x0,
      sum_fullSupport_tensorKernelWeight_at_origin hh.ne'
        (fun _ ↦ phi2SplineKernel_eq_zero_of_le_abs) x0 s hs0,
      tsum_phi2SplineKernel_zero_eq]
    exact ne_of_lt (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero d))
  obtain ⟨hne, hnorm⟩ := generatingVec_ne_self_of_sum_ne_one hpos.isUnit hsum_ne
  exact ⟨hpos, hne, hnorm⟩

/-- **Strict MLS modification of `rbfKernel` (`MLSTheory.tex` line 120, Figure 2).** In every
positive dimension `d + 1` (including 1D and 2D), on any full-support Cartesian stencil around
`x0`, the four-point Gaussian `rbfKernel` has a strictly positive definite Gram matrix yet
satisfies `∑ w > 1`, so `generatingVec ≠ w` and `0 < ‖Ψ - w‖`. -/
theorem fullSupport_mls_modifies_rbfKernel (d : ℕ) {h : ℝ} (hh : 0 < h)
    (x0 : EuclideanSpace ℝ (Fin (d + 1))) (s : Fin (d + 1) → Finset ℤ)
    (hs : ∀ a : Fin (d + 1), ∀ k : ℤ, |(k : ℝ)| < 2 → k ∈ s a) :
    let x := fun idx : ↥(Fintype.piFinset s) ↦ uniformGridCenter (d + 1) x0 h idx.1
    let w := fun idx : ↥(Fintype.piFinset s) ↦ tensorKernelWeight (d + 1) rbfKernel h (x idx) x0
    (MovingLeastSquares.gramMatrix (MovingLeastSquares.centeredLinearBasis (d + 1) x0) x w).PosDef ∧
      MovingLeastSquares.generatingVec
        (MovingLeastSquares.centeredLinearBasis (d + 1) x0) x w x0 ≠ w ∧
      0 < ‖MovingLeastSquares.generatingVec
        (MovingLeastSquares.centeredLinearBasis (d + 1) x0) x w x0 - w‖ := by
  intro x w
  have hs' : ∀ a : Fin (d + 1), ∀ k : ℤ, |(k : ℝ) - (x0 a - x0 a) / h| < 2 → k ∈ s a := by
    simpa only [sub_self, zero_div, sub_zero] using hs
  have hs0 : ∀ a : Fin (d + 1), ∀ k : ℤ, |(k : ℝ) - 0| < 2 → k ∈ s a := fun a k hk ↦
    hs a k (by simpa only [sub_zero] using hk)
  have hpos := posDef_gramMatrix_fullSupport_tensorKernelWeight (by norm_num) hh rbfKernel_nonneg
    (fun _ ↦ rbfKernel_pos_iff) x0 x0 s hs'
  have h1_gt : 1 < ∑' k : ℤ, rbfKernel ((k : ℝ) - 0) := by
    have hsub : ({0, 1} : Finset ℤ) ⊆ s 0 := fun k hk ↦ by
      rcases Finset.mem_insert.mp hk with rfl | hk1
      · exact hs0 0 0 (by norm_num)
      · rw [Finset.mem_singleton.mp hk1]; exact hs0 0 1 (by norm_num)
    have hfin : ∑' k : ℤ, rbfKernel ((k : ℝ) - 0) =
        ∑ k ∈ ({0, 1} : Finset ℤ), rbfKernel ((k : ℝ) - 0) +
          ∑ k ∈ (s 0) \ {0, 1}, rbfKernel ((k : ℝ) - 0) := by
      rw [tsum_eq_sum fun k hk ↦ rbfKernel_eq_zero_of_le_abs
        (le_of_not_gt fun hlt ↦ hk (hs0 0 k hlt)), ← Finset.sum_sdiff hsub, add_comm]
    have h0 : rbfKernel (((0 : ℤ) : ℝ) - 0) = 1 := by rw [rbfKernel_def]; norm_num
    have h1pos : 0 < rbfKernel (((1 : ℤ) : ℝ) - 0) := rbfKernel_pos_iff.mpr (by norm_num)
    have hrest : 0 ≤ ∑ k ∈ (s 0) \ {0, 1}, rbfKernel ((k : ℝ) - 0) :=
      Finset.sum_nonneg fun k _ ↦ rbfKernel_nonneg _
    rw [hfin, Finset.sum_pair (by decide), h0]; linarith
  have hsum_ne : ∑ idx : ↥(Fintype.piFinset s), w idx ≠ 1 := by
    rw [sum_coe_piFinset s fun idx ↦
        tensorKernelWeight (d + 1) rbfKernel h (uniformGridCenter (d + 1) x0 h idx) x0,
      sum_fullSupport_tensorKernelWeight_at_origin hh.ne'
        (fun _ ↦ rbfKernel_eq_zero_of_le_abs) x0 s hs0]
    exact ne_of_gt (one_lt_pow₀ h1_gt (Nat.succ_ne_zero d))
  obtain ⟨hne, hnorm⟩ := generatingVec_ne_self_of_sum_ne_one hpos.isUnit hsum_ne
  exact ⟨hpos, hne, hnorm⟩

end FullSupportInvariance

/-! ### 2. Section 3.2: Body Heaviside Function, Masked Weights, and One-Sided IB Operators -/

section OneSidedIBOperators

/-- Body Heaviside indicator function $H(\mathbf{x})$ (`\label{eq_heaviside_body}`,
`MLSTheory.tex` lines 125–131), equal to `1` on `Ωplus` ($\Omega_b^+ \cup \partial\Omega_b$) and
`0` on its complement ($\Omega_b^-$). -/
noncomputable def heavisideBody {d : ℕ} (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Ωplus.indicator (fun _ ↦ 1) x

/-- Definitional formula for `Papers.arxiv_2104_07738.heavisideBody`. -/
theorem heavisideBody_def {d : ℕ} (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    heavisideBody Ωplus x = Ωplus.indicator (fun _ ↦ 1) x := rfl

/-- `heavisideBody Ωplus x = 1` for `x ∈ Ωplus`. -/
@[simp, grind =] theorem heavisideBody_of_mem {d : ℕ} {Ωplus : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ωplus) : heavisideBody Ωplus x = 1 :=
  Set.indicator_of_mem hx _

/-- `heavisideBody Ωplus x = 0` for `x ∉ Ωplus`. -/
@[simp, grind =] theorem heavisideBody_of_notMem {d : ℕ} {Ωplus : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Ωplus) : heavisideBody Ωplus x = 0 :=
  Set.indicator_of_notMem hx _

/-- Global nonnegativity `0 ≤ heavisideBody Ωplus x`. -/
theorem heavisideBody_nonneg {d : ℕ} (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ heavisideBody Ωplus x :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- Upper bound `heavisideBody Ωplus x ≤ 1`. -/
theorem heavisideBody_le_one {d : ℕ} (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : heavisideBody Ωplus x ≤ 1 := by
  by_cases hx : x ∈ Ωplus <;> simp [hx]

/-- Under `IsInterfacePartition Ω Ωplus Ωminus`, `heavisideBody Ωplus` vanishes on `Ωminus`. -/
theorem IsInterfacePartition.heavisideBody_eq_zero {d : ℕ}
    {Ω Ωplus Ωminus : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsInterfacePartition Ω Ωplus Ωminus) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ωminus) :
    heavisideBody Ωplus x = 0 :=
  heavisideBody_of_notMem (h.notMem_left_of_mem_right hx)

/-- Multiplicative Heaviside masking identity
$W_{\mathrm{MLS}}(\mathbf{x}, \mathbf{X}) = W(\mathbf{x}, \mathbf{X})\,H(\mathbf{x})$ matching
`\label{eqn_wmls}` (`MLSTheory.tex` line 135). -/
theorem oneSidedWeightKernel_eq_mul_heavisideBody {d : ℕ}
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x X : EuclideanSpace ℝ (Fin d)) :
    oneSidedWeightKernel d Ωplus W x X = W x X * heavisideBody Ωplus x := by
  by_cases hx : x ∈ Ωplus <;> simp [hx]

/-- Nonnegativity of `oneSidedWeightKernel` whenever the unrestricted weight `W` is nonnegative. -/
theorem oneSidedWeightKernel_nonneg {d : ℕ} (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hW : ∀ y X, 0 ≤ W y X) (x X : EuclideanSpace ℝ (Fin d)) :
    0 ≤ oneSidedWeightKernel d Ωplus W x X := by
  rw [oneSidedWeightKernel_eq_mul_heavisideBody]
  exact mul_nonneg (hW x X) (heavisideBody_nonneg Ωplus x)

/-- One-sided linear MLS generating vector $\boldsymbol{\Psi}(\mathbf{X})$ computed from masked
weights $W_{\mathrm{MLS}}(\mathbf{x}_i, \mathbf{X})$ and `centeredLinearBasis d X`
(`MLSTheory.tex` lines 134–138). -/
noncomputable def oneSidedGeneratingVec {d : ℕ} {ιE : Type*} [Fintype ιE]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d)) : ιE → ℝ :=
  MovingLeastSquares.generatingVec (MovingLeastSquares.centeredLinearBasis d X) x
    (fun i ↦ oneSidedWeightKernel d Ωplus W (x i) X) X

/-- Definitional formula for `Papers.arxiv_2104_07738.oneSidedGeneratingVec`. -/
theorem oneSidedGeneratingVec_def {d : ℕ} {ιE : Type*} [Fintype ιE]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d)) :
    oneSidedGeneratingVec Ωplus W x X =
      MovingLeastSquares.generatingVec (MovingLeastSquares.centeredLinearBasis d X) x
        (fun i ↦ oneSidedWeightKernel d Ωplus W (x i) X) X := rfl

/-- Component formula for `Papers.arxiv_2104_07738.oneSidedGeneratingVec`. -/
@[simp, grind =] theorem oneSidedGeneratingVec_apply {d : ℕ} {ιE : Type*} [Fintype ιE]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d)) (i : ιE) :
    oneSidedGeneratingVec Ωplus W x X i =
      oneSidedWeightKernel d Ωplus W (x i) X *
        MovingLeastSquares.factorVec (MovingLeastSquares.centeredLinearBasis d X) x
          (fun k ↦ oneSidedWeightKernel d Ωplus W (x k) X) X i := rfl

/-- `oneSidedGeneratingVec` vanishes identically at every grid node `x i ∉ Ωplus`
(`MLSTheory.tex` line 137). -/
theorem oneSidedGeneratingVec_eq_zero_of_notMem {d : ℕ} {ιE : Type*} [Fintype ιE]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d))
    {i : ιE} (hi : x i ∉ Ωplus) :
    oneSidedGeneratingVec Ωplus W x X i = 0 :=
  MovingLeastSquares.generatingVec_eq_zero_of_weight_eq_zero _ x
    (oneSidedWeightKernel_of_notMem W hi X) X

/-- Under `IsInterfacePartition Ω Ωplus Ωminus`, `oneSidedGeneratingVec` vanishes on `Ωminus`. -/
theorem IsInterfacePartition.oneSidedGeneratingVec_eq_zero {d : ℕ} {ιE : Type*} [Fintype ιE]
    {Ω Ωplus Ωminus : Set (EuclideanSpace ℝ (Fin d))} (h : IsInterfacePartition Ω Ωplus Ωminus)
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d))
    {i : ιE} (hi : x i ∈ Ωminus) :
    oneSidedGeneratingVec Ωplus W x X i = 0 :=
  oneSidedGeneratingVec_eq_zero_of_notMem Ωplus W x X (h.notMem_left_of_mem_right hi)

/-- Zeroth-moment partition of unity `∑ i, oneSidedGeneratingVec Ωplus W x X i = 1` whenever the
one-sided Gram matrix at `X` is invertible. -/
theorem sum_oneSidedGeneratingVec_eq_one {d : ℕ} {ιE : Type*} [Fintype ιE]
    {Ωplus : Set (EuclideanSpace ℝ (Fin d))}
    {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ιE → EuclideanSpace ℝ (Fin d)} {X : EuclideanSpace ℝ (Fin d)}
    (hG : IsUnit (MovingLeastSquares.gramMatrix (MovingLeastSquares.centeredLinearBasis d X) x
      (fun i ↦ oneSidedWeightKernel d Ωplus W (x i) X))) :
    ∑ i : ιE, oneSidedGeneratingVec Ωplus W x X i = 1 :=
  ((basisMatrix_centeredLinearBasis_mulVec_eq_targetVec_iff x _ X).mp
    (MovingLeastSquares.basisMatrix_mulVec_generatingVec hG X)).1

/-- Centered first-moment exactness `∑ i, (x i a - X a) * oneSidedGeneratingVec Ωplus W x X i = 0`
whenever the one-sided Gram matrix at `X` is invertible. -/
theorem sum_sub_mul_oneSidedGeneratingVec_eq_zero {d : ℕ} {ιE : Type*} [Fintype ιE]
    {Ωplus : Set (EuclideanSpace ℝ (Fin d))}
    {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ιE → EuclideanSpace ℝ (Fin d)} {X : EuclideanSpace ℝ (Fin d)}
    (hG : IsUnit (MovingLeastSquares.gramMatrix (MovingLeastSquares.centeredLinearBasis d X) x
      (fun i ↦ oneSidedWeightKernel d Ωplus W (x i) X))) (a : Fin d) :
    ∑ i : ιE, (x i a - X a) * oneSidedGeneratingVec Ωplus W x X i = 0 :=
  ((basisMatrix_centeredLinearBasis_mulVec_eq_targetVec_iff x _ X).mp
    (MovingLeastSquares.basisMatrix_mulVec_generatingVec hG X)).2 a

/-- Volume-scaled one-sided immersed boundary MLS kernel
$\psi_h(\mathbf{y}, \mathbf{X}) = \Delta V^{-1} W_{\mathrm{MLS}}(\mathbf{y}, \mathbf{X})
\sum_{j=0}^{d} p_j^{(\mathbf{X})}(\mathbf{y})\,\lambda_j(\mathbf{X})$ satisfying
$\psi_h(\mathbf{x}_i, \mathbf{X}) = \Psi_i(\mathbf{X}) / \Delta V$. -/
noncomputable def oneSidedIBKernel {d : ℕ} {ιE : Type*} [Fintype ιE]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (ΔV : ℝ) (y X : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (oneSidedWeightKernel d Ωplus W y X *
    ∑ j : Fin (d + 1),
      MovingLeastSquares.centeredLinearBasis d X j y *
        MovingLeastSquares.multipliers (MovingLeastSquares.centeredLinearBasis d X) x
          (fun i ↦ oneSidedWeightKernel d Ωplus W (x i) X) X j) / ΔV

/-- Definitional formula for `Papers.arxiv_2104_07738.oneSidedIBKernel`. -/
theorem oneSidedIBKernel_def {d : ℕ} {ιE : Type*} [Fintype ιE]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (ΔV : ℝ) (y X : EuclideanSpace ℝ (Fin d)) :
    oneSidedIBKernel Ωplus W x ΔV y X =
      (oneSidedWeightKernel d Ωplus W y X *
        ∑ j : Fin (d + 1),
          MovingLeastSquares.centeredLinearBasis d X j y *
            MovingLeastSquares.multipliers (MovingLeastSquares.centeredLinearBasis d X) x
              (fun i ↦ oneSidedWeightKernel d Ωplus W (x i) X) X j) / ΔV := rfl

/-- At cell center `x i`, `oneSidedIBKernel` equals `oneSidedGeneratingVec Ωplus W x X i / ΔV`. -/
theorem oneSidedIBKernel_node_eq {d : ℕ} {ιE : Type*} [Fintype ιE]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (ΔV : ℝ) (i : ιE) (X : EuclideanSpace ℝ (Fin d)) :
    oneSidedIBKernel Ωplus W x ΔV (x i) X = oneSidedGeneratingVec Ωplus W x X i / ΔV := by
  rw [oneSidedIBKernel_def, oneSidedGeneratingVec_apply, MovingLeastSquares.factorVec_apply]

/-- For `ΔV ≠ 0`, `oneSidedIBKernel Ωplus W x ΔV (x i) X * ΔV = oneSidedGeneratingVec`. -/
theorem oneSidedIBKernel_node_mul_vol {d : ℕ} {ιE : Type*} [Fintype ιE]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) {ΔV : ℝ} (hΔV : ΔV ≠ 0)
    (i : ιE) (X : EuclideanSpace ℝ (Fin d)) :
    oneSidedIBKernel Ωplus W x ΔV (x i) X * ΔV = oneSidedGeneratingVec Ωplus W x X i := by
  rw [oneSidedIBKernel_node_eq, div_mul_cancel₀ _ hΔV]

/-- `oneSidedIBKernel` vanishes identically at every `y ∉ Ωplus` (`MLSTheory.tex` line 137). -/
@[simp, grind =] theorem oneSidedIBKernel_of_notMem {d : ℕ} {ιE : Type*} [Fintype ιE]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (ΔV : ℝ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ Ωplus) (X : EuclideanSpace ℝ (Fin d)) :
    oneSidedIBKernel Ωplus W x ΔV y X = 0 := by
  rw [oneSidedIBKernel_def, oneSidedWeightKernel_of_notMem W hy X, zero_mul, zero_div]

/-- One-sided discrete velocity interpolation operator $\mathcal{J}_{\mathrm{MLS}}[\mathbf{X}]
\mathbf{u}$ (`\label{eqn_U_interp_one_sided}`, `MLSTheory.tex` lines 143–149). -/
noncomputable def discOneSidedInterp {d : ℕ} {ιE ιL : Type*} [Fintype ιE]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (u : ιE → EuclideanSpace ℝ (Fin d)) : ιL → EuclideanSpace ℝ (Fin d) :=
  discVelInterp (oneSidedIBKernel Ωplus W x ΔV) x X ΔV u

/-- Definitional formula for `Papers.arxiv_2104_07738.discOneSidedInterp`. -/
theorem discOneSidedInterp_def {d : ℕ} {ιE ιL : Type*} [Fintype ιE]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (u : ιE → EuclideanSpace ℝ (Fin d)) :
    discOneSidedInterp Ωplus W x X ΔV u =
      discVelInterp (oneSidedIBKernel Ωplus W x ΔV) x X ΔV u := rfl

/-- Evaluation of `discOneSidedInterp` at Lagrangian marker `l : ιL`. -/
@[simp, grind =] theorem discOneSidedInterp_apply {d : ℕ} {ιE ιL : Type*} [Fintype ιE]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (u : ιE → EuclideanSpace ℝ (Fin d)) (l : ιL) :
    discOneSidedInterp Ωplus W x X ΔV u l =
      ∑ i : ιE, (oneSidedIBKernel Ωplus W x ΔV (x i) (X l) * ΔV) • u i := rfl

/-- For `ΔV ≠ 0`, `discOneSidedInterp` expands directly in terms of `oneSidedGeneratingVec`. -/
theorem discOneSidedInterp_eq_sum_oneSidedGeneratingVec {d : ℕ} {ιE ιL : Type*} [Fintype ιE]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    {ΔV : ℝ} (hΔV : ΔV ≠ 0) (u : ιE → EuclideanSpace ℝ (Fin d)) (l : ιL) :
    discOneSidedInterp Ωplus W x X ΔV u l =
      ∑ i : ιE, oneSidedGeneratingVec Ωplus W x (X l) i • u i := by
  rw [discOneSidedInterp_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [oneSidedIBKernel_node_mul_vol Ωplus W x hΔV i (X l)]

/-- One-sided discrete force-spreading operator $\mathcal{S}_{\mathrm{MLS}}[\mathbf{X}]\mathbf{F}$
(`\label{eqn_f3_spread_one_sided}`, `MLSTheory.tex` lines 150–158). -/
noncomputable def discOneSidedSpread {d : ℕ} {ιE ιL : Type*} [Fintype ιE] [Fintype ιL]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (ΔS : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin d)) :
    ιE → EuclideanSpace ℝ (Fin d) :=
  discForceSpread (oneSidedIBKernel Ωplus W x ΔV) x X ΔS F

/-- Definitional formula for `Papers.arxiv_2104_07738.discOneSidedSpread`. -/
theorem discOneSidedSpread_def {d : ℕ} {ιE ιL : Type*} [Fintype ιE] [Fintype ιL]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (ΔS : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin d)) :
    discOneSidedSpread Ωplus W x X ΔV ΔS F =
      discForceSpread (oneSidedIBKernel Ωplus W x ΔV) x X ΔS F := rfl

/-- Evaluation of `discOneSidedSpread` at Eulerian cell center `i : ιE`. -/
@[simp, grind =] theorem discOneSidedSpread_apply {d : ℕ} {ιE ιL : Type*} [Fintype ιE] [Fintype ιL]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (ΔS : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin d)) (i : ιE) :
    discOneSidedSpread Ωplus W x X ΔV ΔS F i =
      ∑ l : ιL, (oneSidedIBKernel Ωplus W x ΔV (x i) (X l) * ΔS l) • F l := rfl

/-- **Exterior-fluid locality.** `discOneSidedInterp` depends solely on fluid velocities at grid
nodes in `Ωplus`, decoupling completely from interior flow values outside `Ωplus`. -/
theorem discOneSidedInterp_congr_plus {d : ℕ} {ιE ιL : Type*} [Fintype ιE]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) {u₁ u₂ : ιE → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i : ιE, x i ∈ Ωplus → u₁ i = u₂ i) :
    discOneSidedInterp Ωplus W x X ΔV u₁ = discOneSidedInterp Ωplus W x X ΔV u₂ := by
  ext l a
  have hsum : ∑ i : ιE, (oneSidedIBKernel Ωplus W x ΔV (x i) (X l) * ΔV) • u₁ i =
      ∑ i : ιE, (oneSidedIBKernel Ωplus W x ΔV (x i) (X l) * ΔV) • u₂ i :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : x i ∈ Ωplus
      · rw [hu i hi]
      · rw [oneSidedIBKernel_of_notMem Ωplus W x ΔV hi (X l), zero_mul, zero_smul, zero_smul]
  simp only [discOneSidedInterp_apply, hsum]

/-- **Interior-solid force vanishing.** `discOneSidedSpread` vanishes identically at every grid
node `x i ∉ Ωplus` (`\mathbf{x}_i \in \Omega_b^-`, `MLSTheory.tex` line 137). -/
theorem discOneSidedSpread_eq_zero_of_notMem {d : ℕ} {ιE ιL : Type*} [Fintype ιE] [Fintype ιL]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (ΔS : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin d))
    {i : ιE} (hi : x i ∉ Ωplus) :
    discOneSidedSpread Ωplus W x X ΔV ΔS F i = 0 := by
  rw [discOneSidedSpread_apply]
  exact Finset.sum_eq_zero fun l _ ↦ by
    rw [oneSidedIBKernel_of_notMem Ωplus W x ΔV hi (X l), zero_mul, zero_smul]

/-- Under `IsInterfacePartition Ω Ωplus Ωminus`, `discOneSidedSpread` vanishes on `Ωminus`. -/
theorem IsInterfacePartition.discOneSidedSpread_eq_zero {d : ℕ} {ιE ιL : Type*}
    [Fintype ιE] [Fintype ιL] {Ω Ωplus Ωminus : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsInterfacePartition Ω Ωplus Ωminus)
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (ΔS : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin d))
    {i : ιE} (hi : x i ∈ Ωminus) :
    discOneSidedSpread Ωplus W x X ΔV ΔS F i = 0 :=
  discOneSidedSpread_eq_zero_of_notMem Ωplus W x X ΔV ΔS F (h.notMem_left_of_mem_right hi)

/-- **Discrete $\ell^2(\Delta V) \leftrightarrow \ell^2(\Delta S)$ adjointness and mechanical power
conservation** ($\mathcal{S}_{\mathrm{MLS}} = \mathcal{J}_{\mathrm{MLS}}^*$). -/
theorem discOneSidedSpread_inner_eq_discOneSidedInterp_inner {d : ℕ} {ιE ιL : Type*}
    [Fintype ιE] [Fintype ιL] (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (ΔS : ιL → ℝ)
    (F : ιL → EuclideanSpace ℝ (Fin d)) (u : ιE → EuclideanSpace ℝ (Fin d)) :
    ∑ i : ιE, inner ℝ (discOneSidedSpread Ωplus W x X ΔV ΔS F i) (u i) * ΔV =
      ∑ l : ιL, inner ℝ (F l) (discOneSidedInterp Ωplus W x X ΔV u l) * ΔS l :=
  discForceSpread_inner_eq_discVelInterp_inner (oneSidedIBKernel Ωplus W x ΔV) x X ΔV ΔS F u

private lemma first_moment_vec_oneSidedGeneratingVec {d : ℕ} {ιE : Type*} [Fintype ιE]
    {Ωplus : Set (EuclideanSpace ℝ (Fin d))}
    {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ιE → EuclideanSpace ℝ (Fin d)} {X : EuclideanSpace ℝ (Fin d)}
    (hG : IsUnit (MovingLeastSquares.gramMatrix (MovingLeastSquares.centeredLinearBasis d X) x
      (fun i ↦ oneSidedWeightKernel d Ωplus W (x i) X))) :
    ∑ i : ιE, oneSidedGeneratingVec Ωplus W x X i • (x i - X) = 0 := by
  ext a
  have hproj := map_sum (EuclideanSpace.proj (𝕜 := ℝ) a)
    (fun i ↦ oneSidedGeneratingVec Ωplus W x X i • (x i - X)) Finset.univ
  simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    PiLp.zero_apply] at hproj ⊢
  rw [hproj]
  simpa only [mul_comm] using sum_sub_mul_oneSidedGeneratingVec_eq_zero hG a

/-- **Exact affine velocity reproduction by `discOneSidedInterp`.** Whenever `ΔV ≠ 0` and the
one-sided Gram matrix is invertible at `X l`, `discOneSidedInterp` exactly reproduces any affine
velocity field `u i = U0 + L (x i - X0)` at marker `X l`. -/
theorem discOneSidedInterp_affine_exact {d : ℕ} {ιE ιL : Type*} [Fintype ιE]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    {ΔV : ℝ} (hΔV : ΔV ≠ 0) (U0 X0 : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (l : ιL)
    (hG : IsUnit (MovingLeastSquares.gramMatrix (MovingLeastSquares.centeredLinearBasis d (X l)) x
      (fun i ↦ oneSidedWeightKernel d Ωplus W (x i) (X l)))) :
    discOneSidedInterp Ωplus W x X ΔV (fun i ↦ U0 + L (x i - X0)) l = U0 + L (X l - X0) := by
  rw [discOneSidedInterp_eq_sum_oneSidedGeneratingVec Ωplus W x X hΔV _ l]
  have hsplit : ∀ i : ιE,
      oneSidedGeneratingVec Ωplus W x (X l) i • (U0 + L (x i - X0)) =
        oneSidedGeneratingVec Ωplus W x (X l) i • (U0 + L (X l - X0)) +
          L (oneSidedGeneratingVec Ωplus W x (X l) i • (x i - X l)) := fun i ↦ by
    have hsub : x i - X0 = (X l - X0) + (x i - X l) := by abel
    rw [hsub, map_add, smul_add, smul_add, ← add_assoc, ← smul_add, map_smul]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, sum_oneSidedGeneratingVec_eq_one hG, one_smul,
    ← map_sum L, first_moment_vec_oneSidedGeneratingVec hG, map_zero, add_zero]

/-- **Exact discrete total force equivalence for `discOneSidedSpread`** (`MLSTheory.tex` line 89).
Whenever `ΔV ≠ 0` and every marker `X l` has an invertible one-sided Gram matrix, total spread
Eulerian force equals total Lagrangian force. -/
theorem sum_discOneSidedSpread_eq {d : ℕ} {ιE ιL : Type*} [Fintype ιE] [Fintype ιL]
    (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    {ΔV : ℝ} (hΔV : ΔV ≠ 0) (ΔS : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin d))
    (hG : ∀ l : ιL, IsUnit (MovingLeastSquares.gramMatrix
      (MovingLeastSquares.centeredLinearBasis d (X l)) x
      (fun i ↦ oneSidedWeightKernel d Ωplus W (x i) (X l)))) :
    ∑ i : ιE, ΔV • discOneSidedSpread Ωplus W x X ΔV ΔS F i = ∑ l : ιL, ΔS l • F l := by
  rw [discOneSidedSpread_def]
  refine sum_discForceSpread_eq_of_zeroth_moment _ x X ΔV ΔS F fun l ↦ ?_
  simp_rw [oneSidedIBKernel_node_mul_vol Ωplus W x hΔV _ (X l)]
  exact sum_oneSidedGeneratingVec_eq_one (hG l)

/-- **Exact 2D discrete torque equivalence for `discOneSidedSpread`** (`MLSTheory.tex`
lines 89–90). -/
theorem sum_torque2D_discOneSidedSpread_eq {ιE ιL : Type*} [Fintype ιE] [Fintype ιL]
    (Ωplus : Set (EuclideanSpace ℝ (Fin 2)))
    (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin 2)) (X : ιL → EuclideanSpace ℝ (Fin 2))
    {ΔV : ℝ} (hΔV : ΔV ≠ 0) (ΔS : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin 2))
    (hG : ∀ l : ιL, IsUnit (MovingLeastSquares.gramMatrix
      (MovingLeastSquares.centeredLinearBasis 2 (X l)) x
      (fun i ↦ oneSidedWeightKernel 2 Ωplus W (x i) (X l)))) :
    ∑ i : ιE, torque2D (x i) (discOneSidedSpread Ωplus W x X ΔV ΔS F i) * ΔV =
      ∑ l : ιL, torque2D (X l) (F l) * ΔS l := by
  rw [discOneSidedSpread_def]
  refine sum_torque2D_discForceSpread_eq _ x X ΔV ΔS F (fun l ↦ ?_) (fun l ↦ ?_)
  · simp_rw [oneSidedIBKernel_node_mul_vol Ωplus W x hΔV _ (X l)]
    exact sum_oneSidedGeneratingVec_eq_one (hG l)
  · simp_rw [oneSidedIBKernel_node_mul_vol Ωplus W x hΔV _ (X l)]
    exact first_moment_vec_oneSidedGeneratingVec (hG l)

/-- **Exact 3D discrete torque equivalence for `discOneSidedSpread`** (`MLSTheory.tex`
lines 89–90, 202–203). -/
theorem sum_torque3D_discOneSidedSpread_eq {ιE ιL : Type*} [Fintype ιE] [Fintype ιL]
    (Ωplus : Set (EuclideanSpace ℝ (Fin 3)))
    (W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin 3)) (X : ιL → EuclideanSpace ℝ (Fin 3))
    {ΔV : ℝ} (hΔV : ΔV ≠ 0) (ΔS : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin 3))
    (hG : ∀ l : ιL, IsUnit (MovingLeastSquares.gramMatrix
      (MovingLeastSquares.centeredLinearBasis 3 (X l)) x
      (fun i ↦ oneSidedWeightKernel 3 Ωplus W (x i) (X l)))) :
    ∑ i : ιE, ΔV • torque3D (x i) (discOneSidedSpread Ωplus W x X ΔV ΔS F i) =
      ∑ l : ιL, ΔS l • torque3D (X l) (F l) := by
  rw [discOneSidedSpread_def]
  refine sum_torque3D_discForceSpread_eq _ x X ΔV ΔS F (fun l ↦ ?_) (fun l ↦ ?_)
  · simp_rw [oneSidedIBKernel_node_mul_vol Ωplus W x hΔV _ (X l)]
    exact sum_oneSidedGeneratingVec_eq_one (hG l)
  · simp_rw [oneSidedIBKernel_node_mul_vol Ωplus W x hΔV _ (X l)]
    exact first_moment_vec_oneSidedGeneratingVec (hG l)

end OneSidedIBOperators

/-! ### 3. Section 5.6: Support-Width Stability of the One-Sided Gram Matrix -/

section SupportWidthStability

/-- Closed half-space fluid-interface region
$\Omega^+(\mathbf{n}, \mathbf{X}) = \{\mathbf{x} \in \mathbb{R}^d \mid
\langle \mathbf{n}, \mathbf{x} - \mathbf{X} \rangle \ge 0\}$ through marker `X` with normal `n`. -/
def halfSpaceRegion (d : ℕ) (n X : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | 0 ≤ inner ℝ n (x - X)}

/-- Definitional formula for `Papers.arxiv_2104_07738.halfSpaceRegion`. -/
theorem halfSpaceRegion_def (d : ℕ) (n X : EuclideanSpace ℝ (Fin d)) :
    halfSpaceRegion d n X = {x | 0 ≤ inner ℝ n (x - X)} := rfl

/-- Membership characterization for `Papers.arxiv_2104_07738.halfSpaceRegion`. -/
@[simp, grind =] theorem mem_halfSpaceRegion_iff {d : ℕ} (n X x : EuclideanSpace ℝ (Fin d)) :
    x ∈ halfSpaceRegion d n X ↔ 0 ≤ inner ℝ n (x - X) := Iff.rfl

/-- Every interface marker `X` belongs to `halfSpaceRegion d n X`. -/
theorem self_mem_halfSpaceRegion (d : ℕ) (n X : EuclideanSpace ℝ (Fin d)) :
    X ∈ halfSpaceRegion d n X := by simp

/-- For `n ≠ 0`, both `halfSpaceRegion d n X` and its masked complement are nonempty. -/
theorem halfSpaceRegion_nonempty_and_compl_nonempty {d : ℕ}
    {n : EuclideanSpace ℝ (Fin d)} (hn : n ≠ 0) (X : EuclideanSpace ℝ (Fin d)) :
    (halfSpaceRegion d n X).Nonempty ∧ (halfSpaceRegion d n X)ᶜ.Nonempty := by
  refine ⟨⟨X, self_mem_halfSpaceRegion d n X⟩, ⟨X - n, ?_⟩⟩
  rw [Set.mem_compl_iff, mem_halfSpaceRegion_iff, sub_sub_cancel_left, inner_neg_right,
    real_inner_self_eq_norm_sq]
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hn)]

/-- **General narrow-kernel half-cell Gram singularity.** In dimension `d + 1`, if `φ` vanishes for
`3 / 2 ≤ |r|` and `X 0 = x0 0 + (m0 + 1 / 2) * h` (`0 < h`), then on **every** finite stencil `S`,
every active one-sided node in `halfSpaceRegion (d + 1) (euclidBasisVec (d + 1) 0) X` satisfies
`idx 0 = m0 + 1`, so the one-sided linear MLS Gram matrix is singular (`¬ IsUnit`, `¬ PosDef`,
`det = 0`). -/
theorem not_isUnit_oneSided_gramMatrix_of_half_width_le_three_halves {d : ℕ} {φ : ℝ → ℝ}
    (hsupp : ∀ r : ℝ, 3 / 2 ≤ |r| → φ r = 0) {h : ℝ} (hh : 0 < h)
    (x0 X : EuclideanSpace ℝ (Fin (d + 1))) (m0 : ℤ)
    (hX0 : X 0 = x0 0 + ((m0 : ℝ) + 1 / 2) * h) (S : Finset (Fin (d + 1) → ℤ)) :
    let Ωplus := halfSpaceRegion (d + 1) (euclidBasisVec (d + 1) 0) X
    let x := fun idx : ↥S ↦ uniformGridCenter (d + 1) x0 h idx.1
    let w := fun idx : ↥S ↦
      oneSidedWeightKernel (d + 1) Ωplus (tensorKernelWeight (d + 1) φ h) (x idx) X
    let G := MovingLeastSquares.gramMatrix (MovingLeastSquares.centeredLinearBasis (d + 1) X) x w
    (∀ idx : ↥S, w idx ≠ 0 → idx.1 0 = m0 + 1) ∧ ¬ IsUnit G ∧ ¬ G.PosDef ∧ G.det = 0 := by
  intro Ωplus x w G
  have hplane : ∀ idx : ↥S, w idx ≠ 0 → idx.1 0 = m0 + 1 := fun idx hw_ne ↦ by
    have hmem : x idx ∈ Ωplus := by
      by_contra hnot; exact hw_ne (oneSidedWeightKernel_of_notMem _ hnot X)
    have hmem0 := hmem
    rw [mem_halfSpaceRegion_iff, inner_euclidBasisVec_left, PiLp.sub_apply] at hmem0
    have hx0 : x idx 0 = x0 0 + (idx.1 0 : ℝ) * h := rfl
    have hge_real : (m0 : ℝ) + 1 / 2 ≤ (idx.1 0 : ℝ) := by nlinarith [hmem0, hX0, hx0, hh]
    have hge : m0 + 1 ≤ idx.1 0 := by
      by_contra! hlt
      have hle_r : (idx.1 0 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast (by omega : idx.1 0 ≤ m0)
      linarith
    have hφ0_ne : φ ((x idx 0 - X 0) / h) ≠ 0 := fun hzero ↦ by
      dsimp only [w] at hw_ne
      rw [oneSidedWeightKernel_of_mem _ hmem, tensorKernelWeight_def,
        Finset.prod_eq_zero (Finset.mem_univ 0) hzero] at hw_ne
      exact hw_ne rfl
    have habs_lt : |(x idx 0 - X 0) / h| < 3 / 2 := by
      by_contra! hge_abs; exact hφ0_ne (hsupp _ hge_abs)
    have hquot : (x idx 0 - X 0) / h = (idx.1 0 : ℝ) - (m0 : ℝ) - 1 / 2 := by
      rw [hx0, hX0]; field_simp [hh.ne']; ring
    rw [hquot, abs_lt] at habs_lt
    have hle : idx.1 0 ≤ m0 + 1 := by
      by_contra! hgt
      have hge2_r : (m0 : ℝ) + 2 ≤ (idx.1 0 : ℝ) := by exact_mod_cast (by omega : m0 + 2 ≤ idx.1 0)
      linarith
    omega
  let c : Fin (d + 2) → ℝ := Fin.cases (-(h / 2)) (Fin.cases 1 (fun _ ↦ 0))
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have h1 : c (Fin.succ 0) = 0 := congrFun hc0 (Fin.succ 0)
    dsimp only [c] at h1
    rw [Fin.cases_succ, Fin.cases_zero] at h1
    norm_num at h1
  have hGc : G *ᵥ c = 0 := by
    ext j
    simp only [G, Matrix.mulVec, dotProduct, MovingLeastSquares.gramMatrix_apply, Pi.zero_apply]
    calc ∑ k : Fin (d + 2), (∑ idx : ↥S,
            MovingLeastSquares.centeredLinearBasis (d + 1) X j (x idx) *
              MovingLeastSquares.centeredLinearBasis (d + 1) X k (x idx) * w idx) * c k
        = ∑ idx : ↥S, MovingLeastSquares.centeredLinearBasis (d + 1) X j (x idx) * w idx *
            ∑ k : Fin (d + 2),
              MovingLeastSquares.centeredLinearBasis (d + 1) X k (x idx) * c k := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := Finset.sum_eq_zero fun idx _ ↦ by
          by_cases hwi : w idx = 0
          · rw [hwi, mul_zero, zero_mul]
          · have hlin0 : ∑ k : Fin (d + 2),
                MovingLeastSquares.centeredLinearBasis (d + 1) X k (x idx) * c k = 0 := by
              rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
              simp only [MovingLeastSquares.centeredLinearBasis_zero,
                MovingLeastSquares.centeredLinearBasis_succ, c, Fin.cases_zero, Fin.cases_succ,
                mul_zero, Finset.sum_const_zero, add_zero]
              have hx0 : x idx 0 = x0 0 + (idx.1 0 : ℝ) * h := rfl
              rw [hx0, hplane idx hwi, hX0]; push_cast; ring
            rw [hlin0, mul_zero]
  have hnot_unit : ¬ IsUnit G := fun hunit ↦
    hc_ne (Matrix.mulVec_injective_iff_isUnit.mpr hunit (hGc.trans (Matrix.mulVec_zero _).symm))
  have hdet0 : G.det = 0 := by
    by_contra hdet
    exact hnot_unit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  exact ⟨hplane, hnot_unit, fun hpos ↦ hnot_unit hpos.isUnit, hdet0⟩

/-- **Smoothed three-point kernel (`delta3Kernel`) one-sided Gram singularity** (`Results.tex`
line 198, `Conclusion.tex` line 5). At `X 0 = x0 0 + (m0 + 1 / 2) * h` (`0 < h`), the one-sided
linear MLS Gram matrix of `delta3Kernel` is singular on every finite stencil `S`. -/
theorem not_isUnit_oneSided_gramMatrix_delta3_halfCell {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x0 X : EuclideanSpace ℝ (Fin (d + 1))) (m0 : ℤ)
    (hX0 : X 0 = x0 0 + ((m0 : ℝ) + 1 / 2) * h) (S : Finset (Fin (d + 1) → ℤ)) :
    let Ωplus := halfSpaceRegion (d + 1) (euclidBasisVec (d + 1) 0) X
    let x := fun idx : ↥S ↦ uniformGridCenter (d + 1) x0 h idx.1
    let w := fun idx : ↥S ↦
      oneSidedWeightKernel (d + 1) Ωplus (tensorKernelWeight (d + 1) delta3Kernel h) (x idx) X
    let G := MovingLeastSquares.gramMatrix (MovingLeastSquares.centeredLinearBasis (d + 1) X) x w
    (∀ idx : ↥S, w idx ≠ 0 → idx.1 0 = m0 + 1) ∧ ¬ IsUnit G ∧ ¬ G.PosDef ∧ G.det = 0 :=
  not_isUnit_oneSided_gramMatrix_of_half_width_le_three_halves
    (fun _ ↦ delta3Kernel_eq_zero_of_le_abs) hh x0 X m0 hX0 S

/-- **Two-point cubic spline (`phi2SplineKernel`) one-sided Gram singularity** (`Results.tex`
line 198). Because `phi2SplineKernel` has half-width `6 / 5 < 3 / 2`, its one-sided linear MLS Gram
matrix at `X 0 = x0 0 + (m0 + 1 / 2) * h` (`0 < h`) is singular on every finite stencil `S`. -/
theorem not_isUnit_oneSided_gramMatrix_phi2_halfCell {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x0 X : EuclideanSpace ℝ (Fin (d + 1))) (m0 : ℤ)
    (hX0 : X 0 = x0 0 + ((m0 : ℝ) + 1 / 2) * h) (S : Finset (Fin (d + 1) → ℤ)) :
    let Ωplus := halfSpaceRegion (d + 1) (euclidBasisVec (d + 1) 0) X
    let x := fun idx : ↥S ↦ uniformGridCenter (d + 1) x0 h idx.1
    let w := fun idx : ↥S ↦
      oneSidedWeightKernel (d + 1) Ωplus (tensorKernelWeight (d + 1) phi2SplineKernel h) (x idx) X
    let G := MovingLeastSquares.gramMatrix (MovingLeastSquares.centeredLinearBasis (d + 1) X) x w
    (∀ idx : ↥S, w idx ≠ 0 → idx.1 0 = m0 + 1) ∧ ¬ IsUnit G ∧ ¬ G.PosDef ∧ G.det = 0 :=
  not_isUnit_oneSided_gramMatrix_of_half_width_le_three_halves
    (fun _ hr ↦ phi2SplineKernel_eq_zero_of_le_abs (by linarith)) hh x0 X m0 hX0 S

private lemma halfSpace_coord_index_bounds (u ν : ℝ) :
    let m : ℤ := if 0 ≤ ν then ⌈u⌉ else ⌊u⌋ - 1
    ∀ k : ℤ, (k = m ∨ k = m + 1) → |(k : ℝ) - u| < 2 ∧ 0 ≤ ν * ((k : ℝ) - u) := by
  intro m k hk
  by_cases hν : 0 ≤ ν
  · have hm : m = ⌈u⌉ := ite_eq_left hν
    have h1 := Int.le_ceil u; have h2 := Int.ceil_lt_add_one u
    rcases hk with rfl | rfl <;> rw [hm]
    · exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, mul_nonneg hν (by linarith)⟩
    · push_cast; exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, mul_nonneg hν (by linarith)⟩
  · have hν_lt : ν < 0 := not_le.mp hν
    have hm : m = ⌊u⌋ - 1 := ite_eq_right hν
    have h1 := Int.floor_le u; have h2 := Int.lt_floor_add_one u
    rcases hk with rfl | rfl <;> rw [hm]
    · push_cast
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
        mul_nonneg_of_nonpos_of_nonpos hν_lt.le (by linarith)⟩
    · rw [sub_add_cancel]
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
        mul_nonneg_of_nonpos_of_nonpos hν_lt.le (by linarith)⟩

/-- **Universal half-space one-sided Gram positive definiteness for width-`≥ 2` kernels.** For any
nonnegative 1D kernel `φ` with `0 < φ r ↔ |r| < R` and `2 ≤ R`, the one-sided linear MLS Gram
matrix on `halfSpaceRegion d n X` is strictly positive definite in **every** dimension `d : ℕ` for
**every** `0 < h`, `x0`, `X`, and `n` on any full-support Cartesian stencil `Fintype.piFinset s`. -/
theorem posDef_oneSided_gramMatrix_halfSpace_of_two_le {d : ℕ} {φ : ℝ → ℝ} {R h : ℝ}
    (hR : 2 ≤ R) (hh : 0 < h) (hφ_nonneg : ∀ r : ℝ, 0 ≤ φ r) (hφ_pos : ∀ r : ℝ, 0 < φ r ↔ |r| < R)
    (x0 X n : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hs : ∀ a : Fin d, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < R → k ∈ s a) :
    (MovingLeastSquares.gramMatrix (MovingLeastSquares.centeredLinearBasis d X)
      (fun idx : ↥(Fintype.piFinset s) ↦ uniformGridCenter d x0 h idx.1)
      (fun idx : ↥(Fintype.piFinset s) ↦
        oneSidedWeightKernel d (halfSpaceRegion d n X) (tensorKernelWeight d φ h)
          (uniformGridCenter d x0 h idx.1) X)).PosDef := by
  let m : Fin d → ℤ := fun a ↦ if 0 ≤ n a then ⌈(X a - x0 a) / h⌉ else ⌊(X a - x0 a) / h⌋ - 1
  refine posDef_gramMatrix_of_unitHypercube x0 X hh _
    (fun _ ↦ oneSidedWeightKernel_nonneg _ (fun y Y ↦ tensorKernelWeight_nonneg hφ_nonneg h y Y)
      _ X) m fun idx hidx ↦ ?_
  have hcoord : ∀ a : Fin d, |(idx a : ℝ) - (X a - x0 a) / h| < R ∧
      0 ≤ n a * ((idx a : ℝ) - (X a - x0 a) / h) := fun a ↦ by
    obtain ⟨hlt2, hnn⟩ := halfSpace_coord_index_bounds ((X a - x0 a) / h) (n a) (idx a) (hidx a)
    exact ⟨hlt2.trans_le hR, hnn⟩
  have hmem_half : uniformGridCenter d x0 h idx ∈ halfSpaceRegion d n X := by
    rw [mem_halfSpaceRegion_iff, PiLp.inner_apply]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    have hdiff : uniformGridCenter d x0 h idx a - X a = h * ((idx a : ℝ) - (X a - x0 a) / h) := by
      rw [uniformGridCenter_apply]; field_simp [hh.ne']; ring
    rw [hdiff]; linarith [mul_nonneg hh.le (hcoord a).2]
  refine ⟨⟨idx, Fintype.mem_piFinset.mpr fun a ↦ hs a (idx a) (hcoord a).1⟩, rfl, ?_⟩
  rw [oneSidedWeightKernel_of_mem _ hmem_half, tensorKernelWeight_pos_iff hφ_nonneg h]
  exact fun a ↦ (coord_sub_div_eq x0 X hh.ne' idx a).symm ▸ (hφ_pos _).mpr (hcoord a).1

/-- **Universal one-sided half-space Gram positive definiteness for `peskin4Kernel`**
(`Results.tex` lines 198–238, `Conclusion.tex` line 5). -/
theorem posDef_oneSided_gramMatrix_peskin4_halfSpace {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x0 X n : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hs : ∀ a : Fin d, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < 2 → k ∈ s a) :
    (MovingLeastSquares.gramMatrix (MovingLeastSquares.centeredLinearBasis d X)
      (fun idx : ↥(Fintype.piFinset s) ↦ uniformGridCenter d x0 h idx.1)
      (fun idx : ↥(Fintype.piFinset s) ↦
        oneSidedWeightKernel d (halfSpaceRegion d n X) (tensorKernelWeight d peskin4Kernel h)
          (uniformGridCenter d x0 h idx.1) X)).PosDef :=
  posDef_oneSided_gramMatrix_halfSpace_of_two_le le_rfl hh peskin4Kernel_nonneg
    (fun _ ↦ peskin4Kernel_pos_iff) x0 X n s hs

/-- **Universal one-sided half-space Gram positive definiteness for `phi5SplineKernel`**
(`Results.tex` lines 198–238, Table 2). -/
theorem posDef_oneSided_gramMatrix_phi5_halfSpace {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x0 X n : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hs : ∀ a : Fin d, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < 5 / 2 → k ∈ s a) :
    (MovingLeastSquares.gramMatrix (MovingLeastSquares.centeredLinearBasis d X)
      (fun idx : ↥(Fintype.piFinset s) ↦ uniformGridCenter d x0 h idx.1)
      (fun idx : ↥(Fintype.piFinset s) ↦
        oneSidedWeightKernel d (halfSpaceRegion d n X) (tensorKernelWeight d phi5SplineKernel h)
          (uniformGridCenter d x0 h idx.1) X)).PosDef :=
  posDef_oneSided_gramMatrix_halfSpace_of_two_le (by norm_num) hh phi5SplineKernel_nonneg
    (fun _ ↦ phi5SplineKernel_pos_iff) x0 X n s hs

/-- **Universal one-sided half-space Gram positive definiteness for `phi6SplineKernel`**
(`Results.tex` lines 198–238, Table 2). -/
theorem posDef_oneSided_gramMatrix_phi6_halfSpace {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x0 X n : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hs : ∀ a : Fin d, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < 3 → k ∈ s a) :
    (MovingLeastSquares.gramMatrix (MovingLeastSquares.centeredLinearBasis d X)
      (fun idx : ↥(Fintype.piFinset s) ↦ uniformGridCenter d x0 h idx.1)
      (fun idx : ↥(Fintype.piFinset s) ↦
        oneSidedWeightKernel d (halfSpaceRegion d n X) (tensorKernelWeight d phi6SplineKernel h)
          (uniformGridCenter d x0 h idx.1) X)).PosDef :=
  posDef_oneSided_gramMatrix_halfSpace_of_two_le (by norm_num) hh phi6SplineKernel_nonneg
    (fun _ ↦ phi6SplineKernel_pos_iff) x0 X n s hs

end SupportWidthStability

/-! ### 4. Inevitable Undershoot and Overshoot of Unshifted One-Sided MLS -/

section UndershootAndOvershoot

/-- **Strict half-space undershoot and overshoot theorem** (`MLSTheory.tex` lines 217–218,
356–357). If `∑ i, Ψ i = 1`, `∀ a, ∑ i, (x_i a - X_a) Ψ_i = 0`, and every active node (`Ψ_i ≠ 0`)
satisfies `0 < ⟨n, x_i - X⟩`, then `Ψ` necessarily has both a negative tail weight (`∃ i, Ψ i < 0`)
and a positive-weight sum strictly exceeding `1` (`1 < ∑_{Ψ_i > 0} Ψ_i`). -/
theorem exists_neg_and_overshoot_of_strict_halfSpace {d : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (X n : EuclideanSpace ℝ (Fin d)) (Ψ : ι → ℝ)
    (hm0 : ∑ i : ι, Ψ i = 1) (hm1 : ∀ a : Fin d, ∑ i : ι, (x i a - X a) * Ψ i = 0)
    (hstrict : ∀ i : ι, Ψ i ≠ 0 → 0 < inner ℝ n (x i - X)) :
    (∃ i : ι, Ψ i < 0) ∧ 1 < ∑ i : ι with 0 < Ψ i, Ψ i := by
  have hinner_sum : ∑ i : ι, inner ℝ n (x i - X) * Ψ i = 0 := by
    calc ∑ i : ι, inner ℝ n (x i - X) * Ψ i
        = ∑ i : ι, (∑ a : Fin d, n a * (x i a - X a)) * Ψ i := Finset.sum_congr rfl fun i _ ↦ by
            rw [PiLp.inner_apply]; congr 1
            exact Finset.sum_congr rfl fun a _ ↦ by
              rw [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, mul_comm]
      _ = ∑ a : Fin d, n a * ∑ i : ι, (x i a - X a) * Ψ i := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := Finset.sum_eq_zero fun a _ ↦ by rw [hm1 a, mul_zero]
  have hex_neg : ∃ i : ι, Ψ i < 0 := by
    by_contra! hnonneg
    obtain ⟨i₀, _, hi₀_ne⟩ : ∃ i₀ ∈ (Finset.univ : Finset ι), Ψ i₀ ≠ 0 := by
      by_contra! hall0
      have h0 : ∑ i : ι, Ψ i = 0 := Finset.sum_eq_zero hall0
      linarith
    have hi₀_pos : 0 < Ψ i₀ := lt_of_le_of_ne (hnonneg i₀) hi₀_ne.symm
    have hsum_pos : 0 < ∑ i : ι, inner ℝ n (x i - X) * Ψ i := by
      refine lt_of_lt_of_le (mul_pos (hstrict i₀ hi₀_ne) hi₀_pos)
        (Finset.single_le_sum (f := fun i : ι ↦ inner ℝ n (x i - X) * Ψ i) (fun i _ ↦ ?_)
          (Finset.mem_univ i₀))
      by_cases hi : Ψ i = 0
      · rw [hi, mul_zero]
      · exact mul_nonneg (hstrict i hi).le (hnonneg i)
    linarith
  obtain ⟨i₁, hi₁⟩ := hex_neg
  refine ⟨⟨i₁, hi₁⟩, ?_⟩
  classical
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
    (fun i : ι ↦ 0 < Ψ i) Ψ
  rw [hm0] at hpart
  have hmem_neg : i₁ ∈ Finset.univ.filter (fun i : ι ↦ ¬ 0 < Ψ i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, not_lt.mpr hi₁.le⟩
  have hneg_sum : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ 0 < Ψ i), Ψ i < 0 := by
    rw [← Finset.add_sum_erase _ _ hmem_neg]
    have herase : ∑ i ∈ (Finset.univ.filter (fun i : ι ↦ ¬ 0 < Ψ i)).erase i₁, Ψ i ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ not_lt.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
    linarith
  linarith

/-- **Off-grid one-sided `peskin4Kernel` undershoot and overshoot** (`MLSTheory.tex` lines 217–218,
356–357, Figure 3c). Whenever `0 < h` and `∀ k : ℤ, X 0 ≠ x0 0 + k * h`, the unshifted one-sided
`peskin4Kernel` MLS weights on `halfSpaceRegion (d + 1) (euclidBasisVec (d + 1) 0) X` strictly
exhibit negative undershoot, positive overshoot, and Lebesgue constant `> 1`. -/
theorem peskin4_oneSided_exists_neg_and_overshoot_of_offGrid {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x0 X : EuclideanSpace ℝ (Fin (d + 1))) (hoff : ∀ k : ℤ, X 0 ≠ x0 0 + (k : ℝ) * h)
    (s : Fin (d + 1) → Finset ℤ)
    (hs : ∀ a : Fin (d + 1), ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < 2 → k ∈ s a) :
    let Ωplus := halfSpaceRegion (d + 1) (euclidBasisVec (d + 1) 0) X
    let x := fun idx : ↥(Fintype.piFinset s) ↦ uniformGridCenter (d + 1) x0 h idx.1
    let Ψ := oneSidedGeneratingVec Ωplus (tensorKernelWeight (d + 1) peskin4Kernel h) x X
    (∃ idx : ↥(Fintype.piFinset s), Ψ idx < 0) ∧
      1 < (∑ idx : ↥(Fintype.piFinset s) with 0 < Ψ idx, Ψ idx) ∧
      1 < MovingLeastSquares.lebesgueConst (MovingLeastSquares.centeredLinearBasis (d + 1) X) x
        (fun idx ↦ oneSidedWeightKernel (d + 1) Ωplus
          (tensorKernelWeight (d + 1) peskin4Kernel h) (x idx) X) X := by
  intro Ωplus x Ψ
  have hpos := posDef_oneSided_gramMatrix_peskin4_halfSpace hh x0 X (euclidBasisVec (d + 1) 0) s hs
  have hstrict : ∀ idx : ↥(Fintype.piFinset s),
      Ψ idx ≠ 0 → 0 < inner ℝ (euclidBasisVec (d + 1) 0) (x idx - X) := fun idx hΨ_ne ↦ by
    have hmem : x idx ∈ Ωplus := by
      by_contra hnot; exact hΨ_ne (oneSidedGeneratingVec_eq_zero_of_notMem Ωplus _ x X hnot)
    refine lt_of_le_of_ne (mem_halfSpaceRegion_iff _ _ _ |>.mp hmem) ?_
    rw [inner_euclidBasisVec_left, PiLp.sub_apply]
    have hx0 : x idx 0 = x0 0 + (idx.1 0 : ℝ) * h := rfl
    rw [hx0]; exact fun h0 ↦ hoff (idx.1 0) (by linarith)
  obtain ⟨hneg, hover⟩ := exists_neg_and_overshoot_of_strict_halfSpace x X
    (euclidBasisVec (d + 1) 0) Ψ (sum_oneSidedGeneratingVec_eq_one hpos.isUnit)
    (sum_sub_mul_oneSidedGeneratingVec_eq_zero hpos.isUnit) hstrict
  refine ⟨hneg, hover, hover.trans_le ?_⟩
  rw [MovingLeastSquares.lebesgueConst_def]
  exact (Finset.sum_congr rfl fun idx hidx ↦
    (abs_of_pos (Finset.mem_filter.mp hidx).2).symm).trans_le
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)

end UndershootAndOvershoot

/-! ### 5. Section 3.3: Constant Nullspace Shift and Lemma 2 -/

section ConstantNullspaceShift

/-- Unrestricted constant-shifted and renormalized weight vector
$\Psi_i^m = (\Psi_i + c) / \sum_{j \in \iota} (\Psi_j + c)$ (`MLSTheory.tex` line 173). -/
noncomputable def constShiftWeights {ι : Type*} [Fintype ι] (Ψ : ι → ℝ) (c : ℝ) (i : ι) : ℝ :=
  (Ψ i + c) / ∑ j : ι, (Ψ j + c)

/-- Definitional formula for `Papers.arxiv_2104_07738.constShiftWeights`. -/
theorem constShiftWeights_def {ι : Type*} [Fintype ι] (Ψ : ι → ℝ) (c : ℝ) :
    constShiftWeights Ψ c = fun i ↦ (Ψ i + c) / ∑ j : ι, (Ψ j + c) := rfl

/-- Component evaluation of `Papers.arxiv_2104_07738.constShiftWeights`. -/
@[simp, grind =] theorem constShiftWeights_apply {ι : Type*} [Fintype ι]
    (Ψ : ι → ℝ) (c : ℝ) (i : ι) :
    constShiftWeights Ψ c i = (Ψ i + c) / ∑ j : ι, (Ψ j + c) := rfl

private lemma sum_add_const_eq_one_add_card_mul {ι : Type*} [Fintype ι]
    {Ψ : ι → ℝ} (hm0 : ∑ j : ι, Ψ j = 1) (c : ℝ) :
    ∑ j : ι, (Ψ j + c) = 1 + (Fintype.card ι : ℝ) * c := by
  rw [Finset.sum_add_distrib, hm0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Denominator identity `∑ j, (Ψ j + c) = 1 + N * c` and explicit `1 + N * c` formula
`constShiftWeights Ψ c i = (Ψ i + c) / (1 + N * c)` when `∑ j, Ψ j = 1`
(`MLSTheory.tex` lines 173–177). -/
theorem constShiftWeights_eq_div_one_add_card_mul {ι : Type*} [Fintype ι]
    {Ψ : ι → ℝ} (hm0 : ∑ j : ι, Ψ j = 1) (c : ℝ) (i : ι) :
    (∑ j : ι, (Ψ j + c) = 1 + (Fintype.card ι : ℝ) * c) ∧
      constShiftWeights Ψ c i = (Ψ i + c) / (1 + (Fintype.card ι : ℝ) * c) :=
  ⟨sum_add_const_eq_one_add_card_mul hm0 c, by
    rw [constShiftWeights_apply, sum_add_const_eq_one_add_card_mul hm0]⟩

/-- **Universal zeroth-moment preservation** (`MLSTheory.tex` lines 203–204): whenever
`∑ j, Ψ j = 1` and `1 + N * c ≠ 0`, `∑ i, constShiftWeights Ψ c i = 1` for every `X`. -/
theorem sum_constShiftWeights_eq_one {ι : Type*} [Fintype ι]
    {Ψ : ι → ℝ} (hm0 : ∑ j : ι, Ψ j = 1) {c : ℝ}
    (hc : 1 + (Fintype.card ι : ℝ) * c ≠ 0) :
    ∑ i : ι, constShiftWeights Ψ c i = 1 := by
  simp_rw [(constShiftWeights_eq_div_one_add_card_mul hm0 c _).2]
  rw [← Finset.sum_div, sum_add_const_eq_one_add_card_mul hm0 c, div_self hc]

private lemma sum_mul_constShiftWeights_eq {ι : Type*} [Fintype ι]
    (g : ι → ℝ) {Ψ : ι → ℝ} (hm0 : ∑ j : ι, Ψ j = 1) (c : ℝ) :
    ∑ i : ι, g i * constShiftWeights Ψ c i =
      ((∑ i : ι, g i * Ψ i) + c * ∑ i : ι, g i) / (1 + (Fintype.card ι : ℝ) * c) := by
  have hterm : ∀ i : ι, g i * constShiftWeights Ψ c i =
      (g i * Ψ i + c * g i) / (1 + (Fintype.card ι : ℝ) * c) := fun i ↦ by
    rw [(constShiftWeights_eq_div_one_add_card_mul hm0 c i).2]; ring
  simp_rw [hterm]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Shifted matrix moment relation (`\label{eqn_psim}`, `MLSTheory.tex` line 180)**:
`A *ᵥ constShiftWeights Ψ c = (P(X) + A *ᵥ (c • 1)) / (1 + N * c)` when `∑ j, Ψ j = 1` and
`A *ᵥ Ψ = P(X)`. -/
theorem basisMatrix_mulVec_constShiftWeights {α κ ι : Type*} [Fintype ι]
    (p : κ → α → ℝ) (x : ι → α) (X : α) {Ψ : ι → ℝ}
    (hm0 : ∑ j : ι, Ψ j = 1)
    (hrep : MovingLeastSquares.basisMatrix p x *ᵥ Ψ = MovingLeastSquares.targetVec p X) (c : ℝ) :
    MovingLeastSquares.basisMatrix p x *ᵥ constShiftWeights Ψ c =
      fun j ↦ (MovingLeastSquares.targetVec p X j +
        (MovingLeastSquares.basisMatrix p x *ᵥ fun _ ↦ c) j) /
          (1 + (Fintype.card ι : ℝ) * c) := by
  ext j
  have hj := congrFun hrep j
  simp only [Matrix.mulVec, dotProduct, MovingLeastSquares.basisMatrix_apply,
    MovingLeastSquares.targetVec_apply] at hj ⊢
  rw [sum_mul_constShiftWeights_eq (fun i ↦ p j (x i)) hm0 c, hj]
  congr 2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- On any finite stencil equipped with a central-symmetry involution `σ` around `X`
(`x (σ i) - X = -(x i - X)`), all first-order coordinate sums `∑ i, (x i a - X a)` vanish
(`MLSTheory.tex` lines 190–191). -/
theorem sum_sub_eq_zero_of_involutive {d : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d))
    {σ : ι → ι} (hσ : Function.Involutive σ)
    (hsym : ∀ i : ι, x (σ i) - X = -(x i - X)) (a : Fin d) :
    ∑ i : ι, (x i a - X a) = 0 := by
  have hbij := Fintype.sum_bijective σ hσ.bijective
    (fun i : ι ↦ x (σ i) a - X a) (fun i : ι ↦ x i a - X a) (fun _ ↦ rfl)
  have hneg : ∑ i : ι, (x (σ i) a - X a) = -(∑ i : ι, (x i a - X a)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simpa only [PiLp.sub_apply, PiLp.neg_apply] using congrArg (fun v ↦ v a) (hsym i)
  linarith

/-- **Lemma 2 (`\label{lem:constant_shift}`, `MLSTheory.tex` lines 168–203).** If the stencil is
centrally symmetric around `X` via an involution `σ`, `Ψ` satisfies the zeroth and first discrete
moment conditions at `X`, and `1 + N * c ≠ 0`, then `constShiftWeights Ψ c` preserves both the
zeroth moment (`= 1`) and all `d` centered first moments (`= 0`), reproducing
`centeredLinearBasis d X` (`A *ᵥ Ψ^m = P(X)`). -/
theorem constShiftWeights_first_moment_eq_zero_of_involutive {d : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d))
    {σ : ι → ι} (hσ : Function.Involutive σ) (hsym : ∀ i : ι, x (σ i) - X = -(x i - X))
    {Ψ : ι → ℝ} (hm0 : ∑ i : ι, Ψ i = 1) (hm1 : ∀ a : Fin d, ∑ i : ι, (x i a - X a) * Ψ i = 0)
    {c : ℝ} (hc : 1 + (Fintype.card ι : ℝ) * c ≠ 0) :
    (∑ i : ι, constShiftWeights Ψ c i = 1) ∧
      (∀ a : Fin d, ∑ i : ι, (x i a - X a) * constShiftWeights Ψ c i = 0) ∧
      MovingLeastSquares.basisMatrix (MovingLeastSquares.centeredLinearBasis d X) x *ᵥ
          constShiftWeights Ψ c =
        MovingLeastSquares.targetVec (MovingLeastSquares.centeredLinearBasis d X) X := by
  have hm0' := sum_constShiftWeights_eq_one hm0 hc
  have hm1' : ∀ a : Fin d, ∑ i : ι, (x i a - X a) * constShiftWeights Ψ c i = 0 := fun a ↦ by
    rw [sum_mul_constShiftWeights_eq (fun i ↦ x i a - X a) hm0 c, hm1 a,
      sum_sub_eq_zero_of_involutive x X hσ hsym a, mul_zero, add_zero, zero_div]
  exact ⟨hm0', hm1',
    (basisMatrix_centeredLinearBasis_mulVec_eq_targetVec_iff x _ X).mpr ⟨hm0', hm1'⟩⟩

/-- Centrally symmetric `(2 R + 1)^d` Cartesian box stencil `∏_a [idx0_a - R, idx0_a + R]`
centered at grid index `idx0 : Fin d → ℤ`. -/
def symmBoxStencil (d : ℕ) (idx0 : Fin d → ℤ) (R : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun a ↦ Finset.Icc (idx0 a - (R : ℤ)) (idx0 a + (R : ℤ))

/-- Definitional formula for `Papers.arxiv_2104_07738.symmBoxStencil`. -/
theorem symmBoxStencil_def (d : ℕ) (idx0 : Fin d → ℤ) (R : ℕ) :
    symmBoxStencil d idx0 R =
      Fintype.piFinset fun a ↦ Finset.Icc (idx0 a - (R : ℤ)) (idx0 a + (R : ℤ)) := rfl

/-- Membership characterization for `Papers.arxiv_2104_07738.symmBoxStencil`. -/
@[simp, grind =] theorem mem_symmBoxStencil_iff {d : ℕ}
    (idx0 : Fin d → ℤ) (R : ℕ) (idx : Fin d → ℤ) :
    idx ∈ symmBoxStencil d idx0 R ↔
      ∀ a : Fin d, idx0 a - (R : ℤ) ≤ idx a ∧ idx a ≤ idx0 a + (R : ℤ) := by
  simp [symmBoxStencil]

private def symmBoxReflect {d : ℕ} (idx0 : Fin d → ℤ) (R : ℕ)
    (idx : ↥(symmBoxStencil d idx0 R)) : ↥(symmBoxStencil d idx0 R) :=
  ⟨fun a ↦ 2 * idx0 a - idx.1 a, (mem_symmBoxStencil_iff idx0 R _).mpr fun a ↦ by
    obtain ⟨hlo, hhi⟩ := (mem_symmBoxStencil_iff idx0 R idx.1).mp idx.2 a; omega⟩

private lemma involutive_symmBoxReflect {d : ℕ} (idx0 : Fin d → ℤ) (R : ℕ) :
    Function.Involutive (symmBoxReflect idx0 R) := fun idx ↦ by
  ext a; dsimp [symmBoxReflect]; omega

/-- **Lemma 2 instantiated at a cell centroid (`MLSTheory.tex` lines 168–203).** In arbitrary
spatial dimension `d` (including 2D and 3D), when `X = uniformGridCenter d x0 h idx0` on
`symmBoxStencil d idx0 R` and `1 + N * c ≠ 0`, `constShiftWeights Ψ c` preserves both the zeroth
and first discrete moment conditions. -/
theorem constShiftWeights_moments_at_uniformGridCenter (d : ℕ)
    (x0 : EuclideanSpace ℝ (Fin d)) (h : ℝ) (idx0 : Fin d → ℤ) (R : ℕ)
    {Ψ : ↥(symmBoxStencil d idx0 R) → ℝ}
    (hm0 : ∑ idx : ↥(symmBoxStencil d idx0 R), Ψ idx = 1)
    (hm1 : ∀ a : Fin d, ∑ idx : ↥(symmBoxStencil d idx0 R),
      (uniformGridCenter d x0 h idx.1 a - uniformGridCenter d x0 h idx0 a) * Ψ idx = 0)
    {c : ℝ} (hc : 1 + (Fintype.card ↥(symmBoxStencil d idx0 R) : ℝ) * c ≠ 0) :
    let X := uniformGridCenter d x0 h idx0
    let x := fun idx : ↥(symmBoxStencil d idx0 R) ↦ uniformGridCenter d x0 h idx.1
    (∑ idx : ↥(symmBoxStencil d idx0 R), constShiftWeights Ψ c idx = 1) ∧
      (∀ a : Fin d, ∑ idx : ↥(symmBoxStencil d idx0 R),
        (x idx a - X a) * constShiftWeights Ψ c idx = 0) ∧
      MovingLeastSquares.basisMatrix (MovingLeastSquares.centeredLinearBasis d X) x *ᵥ
          constShiftWeights Ψ c =
        MovingLeastSquares.targetVec (MovingLeastSquares.centeredLinearBasis d X) X := by
  refine constShiftWeights_first_moment_eq_zero_of_involutive _ _
    (involutive_symmBoxReflect idx0 R) (fun idx ↦ ?_) hm0 hm1 hc
  ext a; simp only [PiLp.sub_apply, PiLp.neg_apply, uniformGridCenter_apply, symmBoxReflect]
  push_cast; ring

/-- **Mixed bilinear odd-degree cancellation (`MLSTheory.tex` line 208).** On `symmBoxStencil`,
for any `a ≠ b`, `∑ idx, (x_idx a - X_a) * (x_idx b - X_b) = 0`, so `constShiftWeights Ψ c`
preserves mixed bilinear reproduction at `X = uniformGridCenter d x0 h idx0`. -/
theorem constShiftWeights_mixed_bilinear_eq_zero {d : ℕ}
    (x0 : EuclideanSpace ℝ (Fin d)) (h : ℝ) (idx0 : Fin d → ℤ) (R : ℕ) {a b : Fin d} (hab : a ≠ b)
    {Ψ : ↥(symmBoxStencil d idx0 R) → ℝ}
    (hm0 : ∑ idx : ↥(symmBoxStencil d idx0 R), Ψ idx = 1)
    (hm_ab : ∑ idx : ↥(symmBoxStencil d idx0 R),
      (uniformGridCenter d x0 h idx.1 a - uniformGridCenter d x0 h idx0 a) *
        (uniformGridCenter d x0 h idx.1 b - uniformGridCenter d x0 h idx0 b) * Ψ idx = 0)
    (c : ℝ) :
    let X := uniformGridCenter d x0 h idx0
    let x := fun idx : ↥(symmBoxStencil d idx0 R) ↦ uniformGridCenter d x0 h idx.1
    (∑ idx : ↥(symmBoxStencil d idx0 R), (x idx a - X a) * (x idx b - X b) = 0) ∧
      (∑ idx : ↥(symmBoxStencil d idx0 R),
        (x idx a - X a) * (x idx b - X b) * constShiftWeights Ψ c idx = 0) := by
  intro X x
  let τ : ↥(symmBoxStencil d idx0 R) → ↥(symmBoxStencil d idx0 R) := fun idx ↦
    ⟨Function.update idx.1 a (2 * idx0 a - idx.1 a),
      (mem_symmBoxStencil_iff idx0 R _).mpr fun k ↦ by
        by_cases hka : k = a
        · rw [hka]; obtain ⟨hlo, hhi⟩ := (mem_symmBoxStencil_iff idx0 R idx.1).mp idx.2 a
          rw [Function.update_self]; omega
        · rw [Function.update_of_ne hka]; exact (mem_symmBoxStencil_iff idx0 R idx.1).mp idx.2 k⟩
  have hτ_inv : Function.Involutive τ := fun idx ↦ by
    ext k; dsimp [τ]
    by_cases hka : k = a
    · rw [hka]; simp only [Function.update_self]; omega
    · simp [Function.update_of_ne hka]
  have hmixed : ∑ idx : ↥(symmBoxStencil d idx0 R), (x idx a - X a) * (x idx b - X b) = 0 := by
    have hbij := Fintype.sum_bijective τ hτ_inv.bijective
      (fun idx ↦ (x (τ idx) a - X a) * (x (τ idx) b - X b))
      (fun idx ↦ (x idx a - X a) * (x idx b - X b)) (fun _ ↦ rfl)
    have hneg : ∑ idx : ↥(symmBoxStencil d idx0 R), (x (τ idx) a - X a) * (x (τ idx) b - X b) =
        -(∑ idx : ↥(symmBoxStencil d idx0 R), (x idx a - X a) * (x idx b - X b)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have ha : x (τ idx) a - X a = -(x idx a - X a) := by
        simp only [x, X, τ, Function.update_self, uniformGridCenter_apply]; push_cast; ring
      have hb : x (τ idx) b - X b = x idx b - X b := by
        simp [x, X, τ, Function.update_of_ne hab.symm]
      rw [ha, hb, neg_mul]
    linarith
  refine ⟨hmixed, ?_⟩
  rw [sum_mul_constShiftWeights_eq (fun idx ↦ (x idx a - X a) * (x idx b - X b)) hm0 c,
    hm_ab, hmixed, mul_zero, add_zero, zero_div]

/-- **Failure of even-degree quadratic moment preservation (`MLSTheory.tex` lines 205–207).** When
`0 < h` and `1 ≤ R`, `∑ idx, (x_idx a - X_a)^2 > 0` on `symmBoxStencil (d + 1) idx0 R`, so any
nonzero constant shift `c ≠ 0` (`1 + N * c ≠ 0`) breaks quadratic moment reproduction at `X`. -/
theorem constShiftWeights_second_moment_ne_zero {d : ℕ}
    (x0 : EuclideanSpace ℝ (Fin (d + 1))) {h : ℝ} (hh : 0 < h)
    (idx0 : Fin (d + 1) → ℤ) {R : ℕ} (hR : 1 ≤ R) (a : Fin (d + 1))
    {Ψ : ↥(symmBoxStencil (d + 1) idx0 R) → ℝ}
    (hm0 : ∑ idx : ↥(symmBoxStencil (d + 1) idx0 R), Ψ idx = 1)
    (hm2 : ∑ idx : ↥(symmBoxStencil (d + 1) idx0 R),
      (uniformGridCenter (d + 1) x0 h idx.1 a -
        uniformGridCenter (d + 1) x0 h idx0 a) ^ 2 * Ψ idx = 0)
    {c : ℝ} (hc0 : c ≠ 0)
    (hc : 1 + (Fintype.card ↥(symmBoxStencil (d + 1) idx0 R) : ℝ) * c ≠ 0) :
    let X := uniformGridCenter (d + 1) x0 h idx0
    let x := fun idx : ↥(symmBoxStencil (d + 1) idx0 R) ↦ uniformGridCenter (d + 1) x0 h idx.1
    (0 < ∑ idx : ↥(symmBoxStencil (d + 1) idx0 R), (x idx a - X a) ^ 2) ∧
      (∑ idx : ↥(symmBoxStencil (d + 1) idx0 R),
        (x idx a - X a) ^ 2 * constShiftWeights Ψ c idx ≠ 0) := by
  intro X x
  let idx₁ : ↥(symmBoxStencil (d + 1) idx0 R) :=
    ⟨Function.update idx0 a (idx0 a + 1), (mem_symmBoxStencil_iff idx0 R _).mpr fun k ↦ by
      by_cases hka : k = a
      · subst k; rw [Function.update_self]; omega
      · rw [Function.update_of_ne hka]; omega⟩
  have hsq_pos : 0 < ∑ idx : ↥(symmBoxStencil (d + 1) idx0 R), (x idx a - X a) ^ 2 := by
    have hterm : (x idx₁ a - X a) ^ 2 = h ^ 2 := by
      simp only [x, X, idx₁, Function.update_self, uniformGridCenter_apply]; push_cast; ring
    exact lt_of_lt_of_le (by rw [hterm]; exact sq_pos_of_pos hh)
      (Finset.single_le_sum (f := fun idx : ↥(symmBoxStencil (d + 1) idx0 R) ↦ (x idx a - X a) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx₁))
  refine ⟨hsq_pos, ?_⟩
  rw [sum_mul_constShiftWeights_eq (fun idx ↦ (x idx a - X a) ^ 2) hm0 c, hm2, zero_add]
  exact div_ne_zero (mul_ne_zero hc0 hsq_pos.ne') hc

/-- **Loss of one-sidedness under unrestricted `constShiftWeights` (`MLSTheory.tex`
lines 227–228).** At any masked interior node where `Ψ i = 0`, `constShiftWeights Ψ c i` equals
`c / (1 + N * c)` and is strictly nonzero whenever `c ≠ 0` and `1 + N * c ≠ 0`. -/
theorem constShiftWeights_of_eq_zero {ι : Type*} [Fintype ι]
    {Ψ : ι → ℝ} (hm0 : ∑ j : ι, Ψ j = 1) {i : ι} (hΨi : Ψ i = 0)
    {c : ℝ} (hc0 : c ≠ 0) (hc : 1 + (Fintype.card ι : ℝ) * c ≠ 0) :
    constShiftWeights Ψ c i = c / (1 + (Fintype.card ι : ℝ) * c) ∧
      constShiftWeights Ψ c i ≠ 0 := by
  have heq : constShiftWeights Ψ c i = c / (1 + (Fintype.card ι : ℝ) * c) := by
    rw [(constShiftWeights_eq_div_one_add_card_mul hm0 c i).2, hΨi, zero_add]
  exact ⟨heq, heq ▸ div_ne_zero hc0 hc⟩

end ConstantNullspaceShift

end Papers.arxiv_2104_07738
