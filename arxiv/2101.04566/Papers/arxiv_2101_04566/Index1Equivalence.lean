module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Du, M. Monir Uddin, A. Mostakim Fony,
   Md. Tanzim Hossain, Mohammaed Sahadat-Hossain, "Frequency Limited $\mathcal{H}_2$ Optimal
   Model Reduction of Large-Scale Sparse Dynamical Systems", arXiv:2101.04566 (v1),
   https://arxiv.org/abs/2101.04566. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04566.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Equivalence and Structured Projection of Index-1 Descriptor Realizations

This module formalizes the equivalence between structured semi-explicit index-1 differential-
algebraic realizations and their Schur-complement generalized realizations, together with sparse
structured Petrov--Galerkin projection without dense algebraic elimination, from Section 5 of
Xin Du, M. Monir Uddin, A. Mostakim Fony, Md. Tanzim Hossain, and Mohammaed Sahadat-Hossain,
*Frequency Limited $\mathcal{H}_2$ Optimal Model Reduction of Large-Scale Sparse Dynamical Systems*
(`arXiv:2101.04566v1`):

1. **Equivalence of structured index-1 and Schur-eliminated generalized realizations
   (\eqref{eq:flmor-1:index1sys}--\eqref{eq:flmor-1:index0})**:
   For `Index1Realization` representing
   $$E_1 \dot x(t) = J_1 x(t) + J_2 z(t) + B_1 u(t), \quad
     0 = J_3 x(t) + J_4 z(t) + B_2 u(t), \quad
     y(t) = C_1 x(t) + C_2 z(t) + D_a u(t),$$
   and its Schur-complement generalized realization `Index1Realization.toGenRealization` with
   $E = E_1$, $A = J_1 - J_2 J_4^{-1} J_3$, $B = B_1 - J_2 J_4^{-1} B_2$,
   $C = C_1 - C_2 J_4^{-1} J_3$, and $D = D_a - C_2 J_4^{-1} B_2$, we prove under standard Lean
   axioms:
   * **Full-descriptor trajectory bridge**
     (`Index1Realization.toFullRealization_isTrajectoryOn_iff`,
     `Index1Realization.isTrajectoryOn_of_toFullRealization`): exact correspondence between DAE
     trajectories of `sys` and descriptor trajectories of `sys.toFullRealization`.
   * **Time-domain trajectory and output response equivalence**
     (`Index1Realization.isTrajectoryOn_iff_toGenRealization`): when $J_4$ is invertible,
     $(x, z, u, y)$ is a trajectory of `sys` on $s \subseteq \mathbb{R}$ if and only if $(x, u, y)$
     is a trajectory of `sys.toGenRealization` on $s$ with identical output response $y$ and
     algebraic state $z(t) = -J_4^{-1}(J_3 x(t) + B_2 u(t))$ for all $t \in s$.
   * **Finite-eigenvalue and transfer-function equivalence**
     (`Index1Realization.det_pencil_eq`, `Index1Realization.isUnit_pencil_iff`,
     `Index1Realization.transfer_eq_toGenRealization`):
     $\det(s E_{\mathrm{full}} - A_{\mathrm{full}}) = \det(-J_4)\,\det(s E - A)$ and
     `sys.toFullRealization.transfer s = sys.toGenRealization.transfer s` whenever $J_4$ and
     $s E - A$ are invertible.
2. **Structured reduced-order realizations without dense elimination (\eqref{eq:rmat4dae})**:
   `Index1Realization.reducedRealization` assembling the reduced standard realization from sparse
   projected blocks $\hat J_1 = W^\mathsf{T} E_1^{-1} J_1 V$,
   $\hat J_2 = W^\mathsf{T} E_1^{-1} J_2$, $\hat J_3 = J_3 V$,
   $\hat B_1 = W^\mathsf{T} E_1^{-1} B_1$, and $\hat C_1 = C_1 V$, together with entrywise
   coincidence with dense projection of `sys.toGenRealization`
   (`Index1Realization.reducedRealization_eq_projected`).

## Main declarations

* `Papers.arxiv_2101_04566.Index1Realization.toFullRealization_isTrajectoryOn_iff`,
  `Papers.arxiv_2101_04566.Index1Realization.isTrajectoryOn_of_toFullRealization`,
  `Papers.arxiv_2101_04566.Index1Realization.isTrajectoryOn_iff_toGenRealization`.
* `Papers.arxiv_2101_04566.Index1Realization.det_pencil_eq`,
  `Papers.arxiv_2101_04566.Index1Realization.isUnit_pencil_iff`,
  `Papers.arxiv_2101_04566.Index1Realization.transfer_eq_toGenRealization`.
* `Papers.arxiv_2101_04566.Index1Realization.reducedRealization`,
  `Papers.arxiv_2101_04566.Index1Realization.reducedRealization_def`,
  `Papers.arxiv_2101_04566.Index1Realization.reducedRealization_eq_projected`.

## Source correspondence

All references are to `main1.tex` (`arXiv:2101.04566v1`):
* Section 5, \eqref{eq:flmor-1:index1sys}--\eqref{eq:flmor-1:index0}, lines 446--467:
  `Papers.arxiv_2101_04566.Index1Realization.toFullRealization_isTrajectoryOn_iff`,
  `Papers.arxiv_2101_04566.Index1Realization.isTrajectoryOn_of_toFullRealization`,
  `Papers.arxiv_2101_04566.Index1Realization.isTrajectoryOn_iff_toGenRealization`,
  `Papers.arxiv_2101_04566.Index1Realization.det_pencil_eq`,
  `Papers.arxiv_2101_04566.Index1Realization.isUnit_pencil_iff`,
  `Papers.arxiv_2101_04566.Index1Realization.transfer_eq_toGenRealization`.
* Section 5, \eqref{eq:rmat4dae}:
  `Papers.arxiv_2101_04566.Index1Realization.reducedRealization`,
  `Papers.arxiv_2101_04566.Index1Realization.reducedRealization_def`,
  `Papers.arxiv_2101_04566.Index1Realization.reducedRealization_eq_projected`.

## Formalization Notes

In `arXiv:2101.04566v1`, \eqref{eq:rmat4dae} writes $\hat J_2 = W^\mathsf{T} J_2$ (omitting the
$E_1^{-1}$ factor needed under the $E_1^{-1}$-scaled Petrov--Galerkin convention of
Algorithms 1--2) and writes $\hat J_4^{-1}$ in place of $J_4^{-1}$ (no reduced $\hat J_4$ is
defined). `Index1Realization.reducedRealization` uses $\hat J_2 = W^\mathsf{T} E_1^{-1} J_2$ and
$J_4^{-1}$ so `reducedRealization_eq_projected` holds; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2101_04566

open Matrix
open scoped Matrix

/-! ### 1. Equivalence of Structured Index-1 and Schur-Eliminated Realizations -/

namespace Index1Realization

section TrajectoryEquivalence

private lemma sum_elim_eq_sum_elim_iff {α β γ : Type*} (f₁ f₂ : α → γ) (g₁ g₂ : β → γ) :
    Sum.elim f₁ g₁ = Sum.elim f₂ g₂ ↔ f₁ = f₂ ∧ g₁ = g₂ := by
  constructor
  · intro h
    exact ⟨funext fun a ↦ congrFun h (Sum.inl a), funext fun b ↦ congrFun h (Sum.inr b)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma toFullRealization_B_mulVec {n₁ n₂ p m R : Type*} [Fintype p] [CommRing R]
    (sys : Index1Realization n₁ n₂ p m R) (u : p → R) :
    sys.toFullRealization.B *ᵥ u = Sum.elim (sys.B₁ *ᵥ u) (sys.B₂ *ᵥ u) := by
  ext k
  cases k <;> simp [mulVec, dotProduct]

private lemma toFullRealization_C_mulVec {n₁ n₂ p m R : Type*}
    [Fintype n₁] [Fintype n₂] [CommRing R]
    (sys : Index1Realization n₁ n₂ p m R) (x : n₁ → R) (z : n₂ → R) :
    sys.toFullRealization.C *ᵥ Sum.elim x z = sys.C₁ *ᵥ x + sys.C₂ *ᵥ z := by
  ext i
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

private lemma schur_elim_linear_rhs {n₁ n₂ p k R : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [Fintype p] [CommRing R]
    (M₁ : Matrix k n₁ R) (M₂ : Matrix k n₂ R) (N₁ : Matrix k p R)
    (J₃ : Matrix n₂ n₁ R) (J₄ : Matrix n₂ n₂ R) (B₂ : Matrix n₂ p R)
    (x : n₁ → R) (z : n₂ → R) (u : p → R)
    (hz : z = -(J₄⁻¹ *ᵥ (J₃ *ᵥ x + B₂ *ᵥ u))) :
    M₁ *ᵥ x + M₂ *ᵥ z + N₁ *ᵥ u =
      (M₁ - M₂ * J₄⁻¹ * J₃) *ᵥ x + (N₁ - M₂ * J₄⁻¹ * B₂) *ᵥ u := by
  rw [hz, Matrix.sub_mulVec, Matrix.sub_mulVec, mulVec_neg, mulVec_add, mulVec_add,
    mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_assoc]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

/-- **Full-descriptor trajectory equivalence**: the combined state `t ↦ Sum.elim (x t) (z t)` is a
trajectory of `sys.toFullRealization` on `s` if and only if `(x, z, u, y)` is a DAE trajectory of
`sys` on `s` and the algebraic state `z` has a derivative at every `t ∈ s`. -/
theorem toFullRealization_isTrajectoryOn_iff {n₁ n₂ p m : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype p]
    (sys : Index1Realization n₁ n₂ p m ℝ)
    (x : ℝ → n₁ → ℝ) (z : ℝ → n₂ → ℝ) (u : ℝ → p → ℝ) (y : ℝ → m → ℝ) (s : Set ℝ) :
    sys.toFullRealization.IsTrajectoryOn (fun t ↦ Sum.elim (x t) (z t)) u y s ↔
      sys.IsTrajectoryOn x z u y s ∧ ∀ t ∈ s, ∃ dz : n₂ → ℝ, HasDerivAt z dz t := by
  rw [DescriptorRealization.isTrajectoryOn_iff, isTrajectoryOn_iff]
  constructor
  · intro h
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨⟨dw, hdw, heq⟩, hy⟩ := h t ht
      have hdw_pi := hasDerivAt_pi.mp hdw
      have hdx : HasDerivAt x (dw ∘ Sum.inl) t :=
        hasDerivAt_pi.mpr fun i ↦ hdw_pi (Sum.inl i)
      have hdw_eq : Sum.elim (dw ∘ Sum.inl) (dw ∘ Sum.inr) = dw := by
        ext k; cases k <;> rfl
      rw [← hdw_eq, toFullRealization_E, toFullRealization_A, fromBlocks_mulVec,
        fromBlocks_mulVec, toFullRealization_B_mulVec] at heq
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero] at heq
      have hsum : Sum.elim (sys.J₁ *ᵥ x t + sys.J₂ *ᵥ z t) (sys.J₃ *ᵥ x t + sys.J₄ *ᵥ z t) +
          Sum.elim (sys.B₁ *ᵥ u t) (sys.B₂ *ᵥ u t) =
          Sum.elim (sys.J₁ *ᵥ x t + sys.J₂ *ᵥ z t + sys.B₁ *ᵥ u t)
            (sys.J₃ *ᵥ x t + sys.J₄ *ᵥ z t + sys.B₂ *ᵥ u t) := by
        ext k; cases k <;> rfl
      rw [hsum] at heq
      obtain ⟨heq₁, heq₂⟩ := (sum_elim_eq_sum_elim_iff _ _ _ _).mp heq
      rw [toFullRealization_C_mulVec, toFullRealization_D] at hy
      exact ⟨⟨dw ∘ Sum.inl, hdx, heq₁⟩, heq₂.symm, by simpa only [add_assoc] using hy⟩
    · obtain ⟨⟨dw, hdw, _⟩, _⟩ := h t ht
      have hdw_pi := hasDerivAt_pi.mp hdw
      exact ⟨dw ∘ Sum.inr, hasDerivAt_pi.mpr fun j ↦ hdw_pi (Sum.inr j)⟩
  · rintro ⟨hsys, hz⟩ t ht
    obtain ⟨⟨dx, hdx, heq₁⟩, heq₂, hy⟩ := hsys t ht
    obtain ⟨dz, hdz⟩ := hz t ht
    refine ⟨⟨Sum.elim dx dz, ?_, ?_⟩, ?_⟩
    · rw [hasDerivAt_pi]
      rintro (i | j)
      · exact hasDerivAt_pi.mp hdx i
      · exact hasDerivAt_pi.mp hdz j
    · rw [toFullRealization_E, toFullRealization_A, fromBlocks_mulVec, fromBlocks_mulVec,
        toFullRealization_B_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero]
      ext k
      cases k with
      | inl i =>
        simpa only [Sum.elim_inl, Pi.add_apply] using congrFun heq₁ i
      | inr j =>
        simpa only [Sum.elim_inr, Pi.zero_apply, Pi.add_apply] using (congrFun heq₂ j).symm
    · rw [toFullRealization_C_mulVec, toFullRealization_D]
      simpa only [add_assoc] using hy

/-- Any trajectory `t ↦ Sum.elim (x t) (z t)` of the full `(n₁ ⊕ n₂)`-state descriptor
realization `sys.toFullRealization` restricts to a structured index-1 DAE trajectory
`(x, z, u, y)` of `sys`. -/
theorem isTrajectoryOn_of_toFullRealization {n₁ n₂ p m : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype p]
    (sys : Index1Realization n₁ n₂ p m ℝ)
    (x : ℝ → n₁ → ℝ) (z : ℝ → n₂ → ℝ) (u : ℝ → p → ℝ) (y : ℝ → m → ℝ) (s : Set ℝ)
    (h : sys.toFullRealization.IsTrajectoryOn (fun t ↦ Sum.elim (x t) (z t)) u y s) :
    sys.IsTrajectoryOn x z u y s :=
  ((sys.toFullRealization_isTrajectoryOn_iff x z u y s).mp h).1

/-- **Time-domain trajectory and output response equivalence**: when `sys.J₄` is invertible,
`(x, z, u, y)` is a trajectory of the structured index-1 realization `sys` on `s` if and only if
`(x, u, y)` is a trajectory of the Schur-eliminated generalized realization `sys.toGenRealization`
on `s` (with the exact same output response `y`) and
`z t = -(sys.J₄⁻¹ *ᵥ (sys.J₃ *ᵥ x t + sys.B₂ *ᵥ u t))` for all `t ∈ s`. -/
theorem isTrajectoryOn_iff_toGenRealization {n₁ n₂ p m : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [Fintype p]
    (sys : Index1Realization n₁ n₂ p m ℝ) (hJ₄ : IsUnit sys.J₄)
    (x : ℝ → n₁ → ℝ) (z : ℝ → n₂ → ℝ) (u : ℝ → p → ℝ) (y : ℝ → m → ℝ) (s : Set ℝ) :
    sys.IsTrajectoryOn x z u y s ↔
      sys.toGenRealization.IsTrajectoryOn x u y s ∧
        ∀ t ∈ s, z t = -(sys.J₄⁻¹ *ᵥ (sys.J₃ *ᵥ x t + sys.B₂ *ᵥ u t)) := by
  have hJ₄_det : IsUnit sys.J₄.det := (isUnit_iff_isUnit_det sys.J₄).mp hJ₄
  have hmul_inv : sys.J₄ * sys.J₄⁻¹ = 1 := Matrix.mul_nonsing_inv sys.J₄ hJ₄_det
  have hinv_mul : sys.J₄⁻¹ * sys.J₄ = 1 := Matrix.nonsing_inv_mul sys.J₄ hJ₄_det
  have halg : ∀ t : ℝ,
      sys.J₃ *ᵥ x t + sys.J₄ *ᵥ z t + sys.B₂ *ᵥ u t = 0 ↔
        z t = -(sys.J₄⁻¹ *ᵥ (sys.J₃ *ᵥ x t + sys.B₂ *ᵥ u t)) := by
    intro t
    constructor
    · intro h0
      have hJ₄z : sys.J₄ *ᵥ z t = -(sys.J₃ *ᵥ x t + sys.B₂ *ᵥ u t) := by
        ext i
        have hi := congrFun h0 i
        simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hi ⊢
        linarith
      calc
        z t = sys.J₄⁻¹ *ᵥ (sys.J₄ *ᵥ z t) := by
          rw [mulVec_mulVec, hinv_mul, one_mulVec]
        _ = -(sys.J₄⁻¹ *ᵥ (sys.J₃ *ᵥ x t + sys.B₂ *ᵥ u t)) := by
          rw [hJ₄z, mulVec_neg]
    · intro hz
      rw [hz, mulVec_neg, mulVec_mulVec, hmul_inv, one_mulVec]
      ext i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
      ring
  rw [isTrajectoryOn_iff, DescriptorRealization.isTrajectoryOn_iff]
  constructor
  · intro h
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ (halg t).mp (h t ht).2.1⟩
    obtain ⟨⟨dx, hdx, heq⟩, h0, hy⟩ := h t ht
    have hz : z t = -(sys.J₄⁻¹ *ᵥ (sys.J₃ *ᵥ x t + sys.B₂ *ᵥ u t)) := (halg t).mp h0
    rw [schur_elim_linear_rhs sys.J₁ sys.J₂ sys.B₁ sys.J₃ sys.J₄ sys.B₂ (x t) (z t) (u t) hz]
      at heq
    rw [schur_elim_linear_rhs sys.C₁ sys.C₂ sys.Dₐ sys.J₃ sys.J₄ sys.B₂ (x t) (z t) (u t) hz]
      at hy
    exact ⟨⟨dx, hdx, by simpa only [toGenRealization_E, toGenRealization_A,
      toGenRealization_B] using heq⟩,
      by simpa only [toGenRealization_C, toGenRealization_D] using hy⟩
  · rintro ⟨hgen, hz_all⟩ t ht
    obtain ⟨⟨dx, hdx, heq⟩, hy⟩ := hgen t ht
    have hz := hz_all t ht
    refine ⟨⟨dx, hdx, ?_⟩, (halg t).mpr hz, ?_⟩
    · rw [schur_elim_linear_rhs sys.J₁ sys.J₂ sys.B₁ sys.J₃ sys.J₄ sys.B₂ (x t) (z t) (u t) hz]
      simpa only [toGenRealization_E, toGenRealization_A, toGenRealization_B] using heq
    · rw [schur_elim_linear_rhs sys.C₁ sys.C₂ sys.Dₐ sys.J₃ sys.J₄ sys.B₂ (x t) (z t) (u t) hz]
      simpa only [toGenRealization_C, toGenRealization_D] using hy

end TrajectoryEquivalence

section PencilAndTransferEquivalence

variable {n₁ n₂ p m R : Type*}
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [CommRing R]

/-- **Finite-eigenvalue determinant factorization**: when `sys.J₄` is invertible, the pencil
determinant of the full index-1 descriptor realization factors as
$$\det(s E_{\mathrm{full}} - A_{\mathrm{full}})
  = \det(-J_4)\,\det(s E - A),$$
where $(E, A)$ is the Schur-eliminated generalized realization `sys.toGenRealization`. -/
theorem det_pencil_eq (sys : Index1Realization n₁ n₂ p m R) (hJ₄ : IsUnit sys.J₄) (s : R) :
    (s • sys.toFullRealization.E - sys.toFullRealization.A).det =
      (-sys.J₄).det * (s • sys.toGenRealization.E - sys.toGenRealization.A).det := by
  have hneg : IsUnit (-sys.J₄) := hJ₄.neg
  let _ : Invertible (-sys.J₄) := hneg.invertible
  have hblk : s • sys.toFullRealization.E - sys.toFullRealization.A =
      fromBlocks (s • sys.E₁ - sys.J₁) (-sys.J₂) (-sys.J₃) (-sys.J₄) := by
    rw [toFullRealization_E, toFullRealization_A]
    ext x y
    cases x <;> cases y <;> simp [fromBlocks]
  have hinv : (⅟(-sys.J₄) : Matrix n₂ n₂ R) = -(sys.J₄⁻¹) := by
    rw [Matrix.invOf_eq_nonsing_inv]
    have hdet : IsUnit sys.J₄.det := (isUnit_iff_isUnit_det sys.J₄).mp hJ₄
    have hprod : (-sys.J₄) * (-(sys.J₄⁻¹)) = 1 := by
      simp [Matrix.mul_nonsing_inv sys.J₄ hdet]
    exact Matrix.inv_eq_right_inv hprod
  rw [hblk, det_fromBlocks₂₂, hinv, toGenRealization_E, toGenRealization_A]
  congr 1
  congr 1
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_sub_eq_add_sub, sub_neg_eq_add]
  abel

/-- **Pencil invertibility equivalence**: when `sys.J₄` is invertible,
$s E_{\mathrm{full}} - A_{\mathrm{full}}$ is invertible if and only if $s E - A$ is invertible;
equivalently, the finite generalized eigenvalues of the index-1 realization and its
Schur-eliminated generalized realization coincide. -/
theorem isUnit_pencil_iff (sys : Index1Realization n₁ n₂ p m R) (hJ₄ : IsUnit sys.J₄) (s : R) :
    IsUnit (s • sys.toFullRealization.E - sys.toFullRealization.A) ↔
      IsUnit (s • sys.toGenRealization.E - sys.toGenRealization.A) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_pencil_eq sys hJ₄ s, IsUnit.mul_iff]
  exact and_iff_right ((isUnit_iff_isUnit_det (-sys.J₄)).mp hJ₄.neg)

/-- **Transfer-function equivalence of index-1 and Schur-eliminated generalized realizations**:
whenever $J_4$ and $s E - A$ are invertible, the transfer function of `sys.toFullRealization`
equals the transfer function of `sys.toGenRealization` at $s$. -/
theorem transfer_eq_toGenRealization (sys : Index1Realization n₁ n₂ p m R) (hJ₄ : IsUnit sys.J₄)
    (s : R) (hS : IsUnit (s • sys.toGenRealization.E - sys.toGenRealization.A)) :
    sys.toFullRealization.transfer s = sys.toGenRealization.transfer s := by
  have hJ₄_det : IsUnit sys.J₄.det := (isUnit_iff_isUnit_det sys.J₄).mp hJ₄
  have hS_det : IsUnit (s • sys.toGenRealization.E - sys.toGenRealization.A).det :=
    (isUnit_iff_isUnit_det _).mp hS
  set S := s • sys.toGenRealization.E - sys.toGenRealization.A
  have hblk : s • sys.toFullRealization.E - sys.toFullRealization.A =
      fromBlocks (s • sys.E₁ - sys.J₁) (-sys.J₂) (-sys.J₃) (-sys.J₄) := by
    rw [toFullRealization_E, toFullRealization_A]
    ext x y
    cases x <;> cases y <;> simp [fromBlocks]
  have hS_eq : (s • sys.E₁ - sys.J₁) + sys.J₂ * sys.J₄⁻¹ * sys.J₃ = S := by
    simp only [S, toGenRealization_E, toGenRealization_A, sub_sub_eq_add_sub]
    abel
  set invBlk : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) R :=
    fromBlocks S⁻¹ (-(S⁻¹ * sys.J₂ * sys.J₄⁻¹))
      (-(sys.J₄⁻¹ * sys.J₃ * S⁻¹)) (-(sys.J₄⁻¹) + sys.J₄⁻¹ * sys.J₃ * S⁻¹ * sys.J₂ * sys.J₄⁻¹)
  have hprod : fromBlocks (s • sys.E₁ - sys.J₁) (-sys.J₂) (-sys.J₃) (-sys.J₄) * invBlk = 1 := by
    simp only [invBlk, fromBlocks_multiply, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_add]
    rw [← fromBlocks_one]
    congr 1
    · calc
        (s • sys.E₁ - sys.J₁) * S⁻¹ + sys.J₂ * (sys.J₄⁻¹ * sys.J₃ * S⁻¹)
            = ((s • sys.E₁ - sys.J₁) + sys.J₂ * sys.J₄⁻¹ * sys.J₃) * S⁻¹ := by
              simp only [Matrix.add_mul, Matrix.mul_assoc]
        _ = S * S⁻¹ := by rw [hS_eq]
        _ = 1 := Matrix.mul_nonsing_inv S hS_det
    · calc
        -((s • sys.E₁ - sys.J₁) * (S⁻¹ * sys.J₂ * sys.J₄⁻¹)) +
            (sys.J₂ * sys.J₄⁻¹ + -(sys.J₂ * (sys.J₄⁻¹ * sys.J₃ * S⁻¹ * sys.J₂ * sys.J₄⁻¹)))
            = -(((s • sys.E₁ - sys.J₁) + sys.J₂ * sys.J₄⁻¹ * sys.J₃) * S⁻¹ * sys.J₂ * sys.J₄⁻¹) +
                sys.J₂ * sys.J₄⁻¹ := by
              simp only [Matrix.add_mul, neg_add_rev, Matrix.mul_assoc]
              abel
        _ = -(S * S⁻¹ * sys.J₂ * sys.J₄⁻¹) + sys.J₂ * sys.J₄⁻¹ := by rw [hS_eq]
        _ = 0 := by rw [Matrix.mul_nonsing_inv S hS_det, Matrix.one_mul, neg_add_cancel]
    · calc
        -(sys.J₃ * S⁻¹) + sys.J₄ * (sys.J₄⁻¹ * sys.J₃ * S⁻¹)
            = -(sys.J₃ * S⁻¹) + (sys.J₄ * sys.J₄⁻¹) * (sys.J₃ * S⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [Matrix.mul_nonsing_inv sys.J₄ hJ₄_det, Matrix.one_mul, neg_add_cancel]
    · calc
        sys.J₃ * (S⁻¹ * sys.J₂ * sys.J₄⁻¹) +
            (sys.J₄ * sys.J₄⁻¹ + -(sys.J₄ * (sys.J₄⁻¹ * sys.J₃ * S⁻¹ * sys.J₂ * sys.J₄⁻¹)))
            = sys.J₃ * S⁻¹ * sys.J₂ * sys.J₄⁻¹ + (sys.J₄ * sys.J₄⁻¹) -
                (sys.J₄ * sys.J₄⁻¹) * (sys.J₃ * S⁻¹ * sys.J₂ * sys.J₄⁻¹) := by
              simp only [Matrix.mul_assoc, sub_eq_add_neg]
              abel
        _ = 1 := by
              rw [Matrix.mul_nonsing_inv sys.J₄ hJ₄_det, Matrix.one_mul]
              abel
  have hinv_eq : (s • sys.toFullRealization.E - sys.toFullRealization.A)⁻¹ = invBlk := by
    rw [hblk]
    exact Matrix.inv_eq_right_inv hprod
  rw [DescriptorRealization.transfer_def, DescriptorRealization.transfer_def, pencilTransfer_def,
    pencilTransfer_def, hinv_eq, toFullRealization_D, toGenRealization_C, toGenRealization_B,
    toGenRealization_D]
  have hC : sys.toFullRealization.C * invBlk * sys.toFullRealization.B =
      (sys.C₁ - sys.C₂ * sys.J₄⁻¹ * sys.J₃) * S⁻¹ * (sys.B₁ - sys.J₂ * sys.J₄⁻¹ * sys.B₂) -
        sys.C₂ * sys.J₄⁻¹ * sys.B₂ := by
    have h1 : sys.toFullRealization.C * invBlk * sys.toFullRealization.B =
        sys.C₁ * S⁻¹ * sys.B₁ - sys.C₁ * (S⁻¹ * sys.J₂ * sys.J₄⁻¹) * sys.B₂ -
        sys.C₂ * (sys.J₄⁻¹ * sys.J₃ * S⁻¹) * sys.B₁ - sys.C₂ * sys.J₄⁻¹ * sys.B₂ +
        sys.C₂ * (sys.J₄⁻¹ * sys.J₃ * S⁻¹ * sys.J₂ * sys.J₄⁻¹) * sys.B₂ := by
      ext i j
      have hstep : (sys.toFullRealization.C * invBlk) i =
          Sum.elim ((sys.C₁ * S⁻¹ - sys.C₂ * (sys.J₄⁻¹ * sys.J₃ * S⁻¹)) i)
            ((-sys.C₁ * (S⁻¹ * sys.J₂ * sys.J₄⁻¹) - sys.C₂ * sys.J₄⁻¹ +
              sys.C₂ * (sys.J₄⁻¹ * sys.J₃ * S⁻¹ * sys.J₂ * sys.J₄⁻¹)) i) := by
        ext x
        cases x with
        | inl k =>
          simp [invBlk, Matrix.mul_apply, Fintype.sum_sum_type, sub_eq_add_neg,
            Finset.sum_neg_distrib]
        | inr k =>
          simp only [invBlk, Matrix.mul_apply, Fintype.sum_sum_type, toFullRealization_C_inl,
            toFullRealization_C_inr, fromBlocks_apply₁₂, fromBlocks_apply₂₂, Sum.elim_inr,
            Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, mul_add, mul_neg, neg_mul,
            Finset.sum_add_distrib, Finset.sum_neg_distrib]
          ring
      rw [Matrix.mul_apply, hstep, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, toFullRealization_B_inl, toFullRealization_B_inr,
        Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, add_mul, sub_mul, neg_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Matrix.mul_apply]
      ring
    rw [h1]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hC]
  abel

end PencilAndTransferEquivalence

/-! ### 2. Structured Reduced-Order Realizations Without Dense Elimination -/

section StructuredReduction

variable {n₁ n₂ r p m R : Type*} [Fintype n₁] [DecidableEq n₁]
  [Fintype n₂] [DecidableEq n₂] [DecidableEq r] [CommRing R]

/-- **Structured reduced-order realization of an index-1 realization**: given left and right
projection matrices `W, V : Matrix n₁ r R` (under the $E_1^{-1}$-scaled Petrov--Galerkin
convention with $W^\mathsf{T} V = I_r$), form the sparse intermediate products
$$\hat J_1 = W^\mathsf{T} E_1^{-1} J_1 V, \quad
  \hat J_2 = W^\mathsf{T} E_1^{-1} J_2, \quad
  \hat J_3 = J_3 V, \quad
  \hat B_1 = W^\mathsf{T} E_1^{-1} B_1, \quad
  \hat C_1 = C_1 V,$$
and assemble $\hat A = \hat J_1 - \hat J_2 J_4^{-1} \hat J_3$,
$\hat B = \hat B_1 - \hat J_2 J_4^{-1} B_2$,
$\hat C = \hat C_1 - C_2 J_4^{-1} \hat J_3$, and
$\hat D = D_a - C_2 J_4^{-1} B_2$ into a standard identity-mass `DescriptorRealization`. -/
noncomputable def reducedRealization (sys : Index1Realization n₁ n₂ p m R)
    (W V : Matrix n₁ r R) : DescriptorRealization r p m R :=
  let J1hat := Wᵀ * sys.E₁⁻¹ * sys.J₁ * V
  let J2hat := Wᵀ * sys.E₁⁻¹ * sys.J₂
  let J3hat := sys.J₃ * V
  let B1hat := Wᵀ * sys.E₁⁻¹ * sys.B₁
  let C1hat := sys.C₁ * V
  DescriptorRealization.std
    (J1hat - J2hat * sys.J₄⁻¹ * J3hat)
    (B1hat - J2hat * sys.J₄⁻¹ * sys.B₂)
    (C1hat - sys.C₂ * sys.J₄⁻¹ * J3hat)
    (sys.Dₐ - sys.C₂ * sys.J₄⁻¹ * sys.B₂)

/-- Definitional expansion of `Index1Realization.reducedRealization`. -/
theorem reducedRealization_def (sys : Index1Realization n₁ n₂ p m R) (W V : Matrix n₁ r R) :
    sys.reducedRealization W V =
      DescriptorRealization.std
        (Wᵀ * sys.E₁⁻¹ * sys.J₁ * V - (Wᵀ * sys.E₁⁻¹ * sys.J₂) * sys.J₄⁻¹ * (sys.J₃ * V))
        (Wᵀ * sys.E₁⁻¹ * sys.B₁ - (Wᵀ * sys.E₁⁻¹ * sys.J₂) * sys.J₄⁻¹ * sys.B₂)
        (sys.C₁ * V - sys.C₂ * sys.J₄⁻¹ * (sys.J₃ * V))
        (sys.Dₐ - sys.C₂ * sys.J₄⁻¹ * sys.B₂) :=
  rfl

@[simp, grind =]
theorem reducedRealization_E (sys : Index1Realization n₁ n₂ p m R) (W V : Matrix n₁ r R) :
    (sys.reducedRealization W V).E = 1 :=
  rfl

@[simp, grind =]
theorem reducedRealization_A (sys : Index1Realization n₁ n₂ p m R) (W V : Matrix n₁ r R) :
    (sys.reducedRealization W V).A =
      Wᵀ * sys.E₁⁻¹ * sys.J₁ * V - (Wᵀ * sys.E₁⁻¹ * sys.J₂) * sys.J₄⁻¹ * (sys.J₃ * V) :=
  rfl

@[simp, grind =]
theorem reducedRealization_B (sys : Index1Realization n₁ n₂ p m R) (W V : Matrix n₁ r R) :
    (sys.reducedRealization W V).B =
      Wᵀ * sys.E₁⁻¹ * sys.B₁ - (Wᵀ * sys.E₁⁻¹ * sys.J₂) * sys.J₄⁻¹ * sys.B₂ :=
  rfl

@[simp, grind =]
theorem reducedRealization_C (sys : Index1Realization n₁ n₂ p m R) (W V : Matrix n₁ r R) :
    (sys.reducedRealization W V).C =
      sys.C₁ * V - sys.C₂ * sys.J₄⁻¹ * (sys.J₃ * V) :=
  rfl

@[simp, grind =]
theorem reducedRealization_D (sys : Index1Realization n₁ n₂ p m R) (W V : Matrix n₁ r R) :
    (sys.reducedRealization W V).D = sys.Dₐ - sys.C₂ * sys.J₄⁻¹ * sys.B₂ :=
  rfl

/-- **Exact equivalence between sparse structured reduction and dense projection of the
Schur-eliminated realization**: `sys.reducedRealization W V` coincides entry-for-entry with
projecting `sys.toGenRealization` via $\hat A = W^\mathsf{T} E^{-1} A V$,
$\hat B = W^\mathsf{T} E^{-1} B$, $\hat C = C V$, and $\hat D = D$. -/
theorem reducedRealization_eq_projected (sys : Index1Realization n₁ n₂ p m R)
    (W V : Matrix n₁ r R) :
    sys.reducedRealization W V =
      DescriptorRealization.std
        (Wᵀ * sys.toGenRealization.E⁻¹ * sys.toGenRealization.A * V)
        (Wᵀ * sys.toGenRealization.E⁻¹ * sys.toGenRealization.B)
        (sys.toGenRealization.C * V)
        sys.toGenRealization.D := by
  ext <;>
    simp only [reducedRealization_E, reducedRealization_A, reducedRealization_B,
      reducedRealization_C, reducedRealization_D, DescriptorRealization.std_E,
      DescriptorRealization.std_A, DescriptorRealization.std_B, DescriptorRealization.std_C,
      DescriptorRealization.std_D, toGenRealization_E, toGenRealization_A, toGenRealization_B,
      toGenRealization_C, toGenRealization_D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

end StructuredReduction

end Index1Realization

end Papers.arxiv_2101_04566
