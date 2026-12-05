/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Bossion, Pengfei Huo, "General
   Formulas of the Structure Constants in the $\mathfrak{su}(N)$ Lie Algebra", arXiv:2108.07219
   (v1), https://arxiv.org/abs/2108.07219. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Papers.arxiv_2108_07219.AntisymmetricConstants

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adjoint Representation of $\mathfrak{su}(N)$ in $\mathfrak{so}(N^2 - 1)$

This module formalizes the adjoint representation construction (`main.tex:221`) from
Duncan Bossion and Pengfei Huo (`arXiv:2108.07219v1`):

* `adjointGenT`: the `(N^2 - 1) × (N^2 - 1)` complex adjoint matrices
  `[\hat{\mathcal{T}}_α]_{βγ} = -i f_{αβγ}`.
* `adjointGenT_eq_closedStructF`: analytic entry expression via `closedStructF` (Eq. (14)).
* `adjointGenT_properties` and `comm_adjointGenT`: antisymmetry, vanishing diagonal,
  tracelessness, Hermiticity, and commutation law `[T̂_α, T̂_β] = i ∑_γ f_{αβγ} T̂_γ`.
* `adjointGenSo`, `adjointLieHom`, and `adjointLieHom_injective`: faithful Lie algebra
  embedding `su (Fin N) →ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (GellMannLabel N) ℝ`.
-/

public section

namespace Papers.arxiv_2108_07219

open Matrix Complex LieAlgebra.Unitary

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Adjoint representation matrix `[\hat{\mathcal{T}}_α]_{βγ} = -i f_{αβγ}` (`main.tex:221`). -/
noncomputable def adjointGenT {N : ℕ} (α : GellMannLabel N) :
    Matrix (GellMannLabel N) (GellMannLabel N) ℂ :=
  fun β γ ↦ -Complex.I * (structF α β γ : ℂ)

/-- Definitional entry of `adjointGenT`. -/
@[simp]
theorem adjointGenT_apply {N : ℕ} (α β γ : GellMannLabel N) :
    adjointGenT α β γ = -Complex.I * (structF α β γ : ℂ) := (rfl)

/-- Analytic closed formula for entries of `adjointGenT` via `closedStructF` (Eq. (14)). -/
theorem adjointGenT_eq_closedStructF {N : ℕ} (α β γ : GellMannLabel N) :
    adjointGenT α β γ = -Complex.I * (closedStructF α β γ : ℂ) := by
  rw [adjointGenT_apply, structF_eq_closedStructF]

/-- Every `adjointGenT α` is antisymmetric (`T_αᵀ = -T_α`), zero on the diagonal, traceless,
and Hermitian (`main.tex:221`). -/
theorem adjointGenT_properties {N : ℕ} (α : GellMannLabel N) :
    (adjointGenT α)ᵀ = -adjointGenT α ∧
    (∀ β, adjointGenT α β β = 0) ∧
    (adjointGenT α).trace = 0 ∧
    (adjointGenT α).IsHermitian := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext β γ
    simp only [Matrix.transpose_apply, Matrix.neg_apply, adjointGenT_apply,
      structF_swap_right α β γ, Complex.ofReal_neg]
    ring
  · intro β; simp [structF_self_right]
  · simp [Matrix.trace, structF_self_right]
  · rw [Matrix.IsHermitian.ext_iff]
    intro β γ
    simp only [adjointGenT_apply, Complex.star_def, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, structF_swap_right α β γ, Complex.ofReal_neg]
    ring

/-- Commutation relation `[T̂_α, T̂_β] = i ∑_γ f_{αβγ} T̂_γ` of the adjoint matrices. -/
theorem comm_adjointGenT {N : ℕ} (α β : GellMannLabel N) :
    adjointGenT α * adjointGenT β - adjointGenT β * adjointGenT α =
      Complex.I • ∑ γ : GellMannLabel N, (structF α β γ : ℂ) • adjointGenT γ := by
  have hjac : ∀ a : GellMannLabel N,
      ⁅gellMannSu α, ⁅gellMannSu β, gellMannSu a⁆⁆ -
        ⁅gellMannSu β, ⁅gellMannSu α, gellMannSu a⁆⁆ =
      ⁅⁅gellMannSu α, gellMannSu β⁆, gellMannSu a⁆ := fun a ↦ by
    rw [leibniz_lie (gellMannSu α) (gellMannSu β) (gellMannSu a)]
    abel
  have hcoeff : ∀ a b : GellMannLabel N,
      (∑ c : GellMannLabel N, (structF α c b * structF β a c - structF β c b * structF α a c)) =
        ∑ γ : GellMannLabel N, structF α β γ * structF γ a b := by
    intro a b
    have hcoeff_sum : ∀ f : GellMannLabel N → ℝ,
        ((Complex.I • ((∑ x : GellMannLabel N, f x • gellMannSu x : su (Fin N)) :
          Matrix (Fin N) (Fin N) ℂ)) * gellMannGenerator b).trace.re = f b / 2 := by
      intro f
      have hcoe : ((∑ x : GellMannLabel N, f x • gellMannSu x : su (Fin N)) :
          Matrix (Fin N) (Fin N) ℂ) =
          ∑ x : GellMannLabel N, (f x : ℂ) • ((-Complex.I) • gellMannGenerator x) := by
        simp [coe_gellMannSu]
      rw [hcoe, Finset.smul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      have hterm : ∀ x : GellMannLabel N,
          ((Complex.I • ((f x : ℂ) • (-Complex.I • gellMannGenerator x))) *
            gellMannGenerator b).trace.re = if x = b then f b / 2 else 0 := by
        intro x
        rw [smul_comm Complex.I (f x : ℂ)]
        have hi : Complex.I • (-Complex.I • gellMannGenerator x) = gellMannGenerator x := by
          rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
        rw [Matrix.smul_mul, Matrix.trace_smul, hi, trace_gellMannGenerator_mul]
        split_ifs with hx
        · subst hx; simp [div_eq_mul_inv]
        · simp
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hlhs_sum : ⁅gellMannSu α, ∑ c : GellMannLabel N, structF β a c • gellMannSu c⁆ -
        ⁅gellMannSu β, ∑ c : GellMannLabel N, structF α a c • gellMannSu c⁆ =
        ∑ d : GellMannLabel N,
          (∑ c : GellMannLabel N,
            (structF α c d * structF β a c - structF β c d * structF α a c)) • gellMannSu d := by
      simp only [lie_sum, lie_smul, bracket_gellMannSu, Finset.smul_sum, smul_smul]
      have hl : (∑ d : GellMannLabel N,
          ∑ c : GellMannLabel N, (structF β a c * structF α c d) • gellMannSu d) -
          (∑ d : GellMannLabel N,
            ∑ c : GellMannLabel N, (structF α a c * structF β c d) • gellMannSu d) =
          ∑ d : GellMannLabel N,
            (∑ c : GellMannLabel N,
              (structF α c d * structF β a c - structF β c d * structF α a c)) •
                gellMannSu d := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul]
        congr 1
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        ring
      rw [← hl]
      congr 1 <;> rw [Finset.sum_comm]
    have hrhs_sum : ⁅∑ γ : GellMannLabel N, structF α β γ • gellMannSu γ, gellMannSu a⁆ =
        ∑ d : GellMannLabel N,
          (∑ γ : GellMannLabel N, structF α β γ * structF γ a d) • gellMannSu d := by
      simp only [sum_lie, smul_lie, bracket_gellMannSu, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_smul]
    have hjac2 : (∑ d : GellMannLabel N,
        (∑ c : GellMannLabel N,
          (structF α c d * structF β a c - structF β c d * structF α a c)) • gellMannSu d) =
        ∑ d : GellMannLabel N,
          (∑ γ : GellMannLabel N, structF α β γ * structF γ a d) • gellMannSu d := by
      have h0 := hjac a
      conv_lhs at h0 => arg 1; arg 2; rw [bracket_gellMannSu]
      conv_lhs at h0 => arg 2; arg 2; rw [bracket_gellMannSu]
      conv_rhs at h0 => arg 1; rw [bracket_gellMannSu]
      rw [hlhs_sum, hrhs_sum] at h0
      exact h0
    have he := congrArg (fun X : su (Fin N) ↦
      ((Complex.I • (X : Matrix (Fin N) (Fin N) ℂ)) * gellMannGenerator b).trace.re) hjac2
    rw [hcoeff_sum, hcoeff_sum] at he
    linarith
  ext a b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply,
    adjointGenT_apply, smul_eq_mul]
  have h1 := congrArg (fun r : ℝ ↦ (r : ℂ)) (hcoeff a b)
  push_cast at h1
  calc ∑ c : GellMannLabel N,
      (-Complex.I * (structF α a c : ℂ)) * (-Complex.I * (structF β c b : ℂ)) -
        ∑ c : GellMannLabel N,
          (-Complex.I * (structF β a c : ℂ)) * (-Complex.I * (structF α c b : ℂ))
    _ = ∑ c : GellMannLabel N,
          ((structF α c b : ℂ) * (structF β a c : ℂ) -
            (structF β c b : ℂ) * (structF α a c : ℂ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        calc (-Complex.I * (structF α a c : ℂ)) * (-Complex.I * (structF β c b : ℂ)) -
              (-Complex.I * (structF β a c : ℂ)) * (-Complex.I * (structF α c b : ℂ))
          _ = (Complex.I * Complex.I) * ((structF α a c : ℂ) * (structF β c b : ℂ) -
                (structF β a c : ℂ) * (structF α c b : ℂ)) := by ring
          _ = (structF α c b : ℂ) * (structF β a c : ℂ) -
                (structF β c b : ℂ) * (structF α a c : ℂ) := by rw [Complex.I_mul_I]; ring
    _ = Complex.I * ∑ γ : GellMannLabel N,
          (structF α β γ : ℂ) * (-Complex.I * (structF γ a b : ℂ)) := by
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        calc (structF α β γ : ℂ) * (structF γ a b : ℂ)
          _ = -(Complex.I * Complex.I) * ((structF α β γ : ℂ) * (structF γ a b : ℂ)) := by
              rw [Complex.I_mul_I]; ring
          _ = Complex.I * ((structF α β γ : ℂ) * (-Complex.I * (structF γ a b : ℂ))) := by ring

/-- Real skew-symmetric matrix `(-i * T̂_α).re` in `LieAlgebra.Orthogonal.so (GellMannLabel N) ℝ`
(`(A_α)_{βγ} = -structF α β γ = structF α γ β`). -/
noncomputable def adjointGenSo {N : ℕ} (α : GellMannLabel N) :
    LieAlgebra.Orthogonal.so (GellMannLabel N) ℝ :=
  ⟨Matrix.of fun β γ ↦ -structF α β γ, by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext β γ
    simp [Matrix.transpose_apply, structF_swap_right α β γ]⟩

/-- Underlying matrix entry of `adjointGenSo α`. -/
@[simp]
theorem adjointGenSo_apply {N : ℕ} (α β γ : GellMannLabel N) :
    (adjointGenSo α : Matrix (GellMannLabel N) (GellMannLabel N) ℝ) β γ = -structF α β γ := (rfl)

/-- Lie algebra homomorphism `adjointLieHom : su (Fin N) →ₗ⁅ℝ⁆ so (GellMannLabel N) ℝ`
sending `gellMannSu α` to `adjointGenSo α` (`main.tex:221`). -/
noncomputable def adjointLieHom (N : ℕ) :
    su (Fin N) →ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (GellMannLabel N) ℝ where
  toLinearMap := (gellMannBasis N).constr ℝ (adjointGenSo (N := N))
  map_lie' {X Y} := by
    have hX := (gellMannBasis N).sum_repr X
    have hY := (gellMannBasis N).sum_repr Y
    have hconstr : ∀ α : GellMannLabel N,
        (gellMannBasis N).constr ℝ (adjointGenSo (N := N)) (gellMannSu α) = adjointGenSo α :=
      fun α ↦ by
        rw [← gellMannBasis_apply (N := N) α]
        exact (gellMannBasis N).constr_basis ℝ _ α
    conv_lhs => rw [← hX, ← hY]
    conv_rhs => rw [← hX, ← hY]
    simp only [gellMannBasis_apply, sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul,
      LinearMap.toFun_eq_coe, hconstr]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1
    rw [bracket_gellMannSu, map_sum]
    simp only [map_smul, hconstr]
    apply Subtype.ext
    have hcomm := comm_adjointGenT α β
    ext a b
    have he := congrArg (fun M : Matrix (GellMannLabel N) (GellMannLabel N) ℂ ↦
      (M a b).re) hcomm
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply,
      adjointGenT_apply, smul_eq_mul, Complex.sub_re, Complex.re_sum] at he
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, LieSubalgebra.coe_bracket,
      Ring.lie_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      adjointGenSo_apply, smul_eq_mul]
    have hlhs : ∀ x y : GellMannLabel N,
        (∑ c : GellMannLabel N, ((-Complex.I * (structF x a c : ℂ)) *
          (-Complex.I * (structF y c b : ℂ))).re) =
        -(∑ c : GellMannLabel N, (-structF x a c) * (-structF y c b)) := by
      intro x y
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hc : (-Complex.I * (structF x a c : ℂ)) * (-Complex.I * (structF y c b : ℂ)) =
          (-(structF x a c * structF y c b : ℝ) : ℂ) := by
        calc (-Complex.I * (structF x a c : ℂ)) * (-Complex.I * (structF y c b : ℂ))
          _ = (Complex.I * Complex.I) * ((structF x a c : ℂ) * (structF y c b : ℂ)) := by ring
          _ = (-(structF x a c * structF y c b : ℝ) : ℂ) := by
              rw [Complex.I_mul_I]; push_cast; ring
      rw [hc, Complex.neg_re, Complex.ofReal_re]
      ring
    have hrhs : (Complex.I * ∑ γ : GellMannLabel N,
        (structF α β γ : ℂ) * (-Complex.I * (structF γ a b : ℂ))).re =
        -(∑ γ : GellMannLabel N, structF α β γ * (-structF γ a b)) := by
      rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hc : Complex.I * ((structF α β γ : ℂ) * (-Complex.I * (structF γ a b : ℂ))) =
          ((structF α β γ * structF γ a b : ℝ) : ℂ) := by
        calc Complex.I * ((structF α β γ : ℂ) * (-Complex.I * (structF γ a b : ℂ)))
          _ = -(Complex.I * Complex.I) * ((structF α β γ : ℂ) * (structF γ a b : ℂ)) := by ring
          _ = ((structF α β γ * structF γ a b : ℝ) : ℂ) := by
              rw [Complex.I_mul_I]; push_cast; ring
      rw [hc, Complex.ofReal_re]
      ring
    rw [hlhs α β, hlhs β α, hrhs] at he
    linarith

/-- Image of `gellMannSu α` under `adjointLieHom N` is `adjointGenSo α`. -/
@[simp]
theorem adjointLieHom_gellMannSu {N : ℕ} (α : GellMannLabel N) :
    adjointLieHom N (gellMannSu α) = adjointGenSo α := by
  rw [← gellMannBasis_apply (N := N) α]
  change (gellMannBasis N).constr ℝ (adjointGenSo (N := N)) (gellMannBasis N α) = adjointGenSo α
  exact (gellMannBasis N).constr_basis ℝ _ α

/-- The adjoint representation `adjointLieHom N : su (Fin N) →ₗ⁅ℝ⁆ so (GellMannLabel N) ℝ`
is faithful (injective) for every `N : ℕ`. -/
theorem adjointLieHom_injective (N : ℕ) : Function.Injective (adjointLieHom N) := by
  rw [injective_iff_map_eq_zero]
  intro X hX
  let H : Matrix (Fin N) (Fin N) ℂ := Complex.I • (X : Matrix (Fin N) (Fin N) ℂ)
  have hH_tr : H.trace = 0 := by
    rw [Matrix.trace_smul, trace_eq_zero_of_mem_su X.2, smul_zero]
  have hcomm_gen : ∀ β : GellMannLabel N, H * gellMannGenerator β = gellMannGenerator β * H := by
    intro β
    have hcoeff : ∀ γ : GellMannLabel N,
        ∑ α : GellMannLabel N, ((gellMannBasis N).repr X α) * structF α β γ = 0 := by
      intro γ
      have h0 := congrArg (fun M : LieAlgebra.Orthogonal.so (GellMannLabel N) ℝ ↦
        (M : Matrix (GellMannLabel N) (GellMannLabel N) ℝ) β γ) hX
      have hsum := (gellMannBasis N).sum_repr X
      have hmap : adjointLieHom N X =
          ∑ α : GellMannLabel N, ((gellMannBasis N).repr X α) • adjointGenSo α := by
        conv_lhs => rw [← hsum]
        simp only [gellMannBasis_apply, map_sum, map_smul, adjointLieHom_gellMannSu]
      rw [hmap] at h0
      simp only [ZeroMemClass.coe_zero, Matrix.zero_apply, AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply, adjointGenSo_apply,
        smul_eq_mul, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h0
      exact h0
    have hbr : ⁅X, gellMannSu β⁆ = 0 := by
      have hsum := (gellMannBasis N).sum_repr X
      conv_lhs => rw [← hsum]
      simp only [gellMannBasis_apply, sum_lie, smul_lie, bracket_gellMannSu, Finset.smul_sum,
        smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun γ _ ↦ ?_
      rw [← Finset.sum_smul, hcoeff γ, zero_smul]
    have hmat := congrArg (fun Z : su (Fin N) ↦ (Z : Matrix (Fin N) (Fin N) ℂ)) hbr
    rw [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero] at hmat
    change (X : Matrix (Fin N) (Fin N) ℂ) * (gellMannSu β : Matrix (Fin N) (Fin N) ℂ) -
        (gellMannSu β : Matrix (Fin N) (Fin N) ℂ) * (X : Matrix (Fin N) (Fin N) ℂ) = 0 at hmat
    rw [coe_gellMannSu, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_eq_zero] at hmat
    rcases hmat with hi0 | hcomm0
    · exact absurd hi0 (neg_ne_zero.mpr Complex.I_ne_zero)
    · have hsub : H * gellMannGenerator β - gellMannGenerator β * H = 0 := by
        simp only [H, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, hcomm0, smul_zero]
      exact sub_eq_zero.mp hsub
  have hcomm_all : ∀ M : Matrix (Fin N) (Fin N) ℂ, H * M = M * H := by
    intro M
    conv_lhs => rw [matrix_eq_tracelessProj_add_sum_gellMannGenerator M]
    conv_rhs => rw [matrix_eq_tracelessProj_add_sum_gellMannGenerator M]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_sum, Matrix.sum_mul, hcomm_gen]
  have hH_zero : H = 0 := by
    by_cases hN : N = 0
    · subst hN; ext i; exact Fin.elim0 i
    · have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hdiag : ∀ i j : Fin N, i ≠ j → H i j = 0 := by
        intro i j hij
        have hs := congrFun (congrFun (hcomm_all (Matrix.single j j 1)) i) j
        rw [Matrix.mul_apply, Matrix.mul_apply] at hs
        simpa [Matrix.single_apply, hij.symm] using hs
      have heq_diag : ∀ i j : Fin N, H i i = H j j := by
        intro i j
        have hs := congrFun (congrFun (hcomm_all (Matrix.single i j 1)) i) j
        rw [Matrix.mul_apply, Matrix.mul_apply] at hs
        simpa [Matrix.single_apply] using hs
      have h0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
      have htr : H.trace = (N : ℂ) * H h0 h0 := by
        rw [Matrix.trace]
        calc ∑ i : Fin N, H i i
          _ = ∑ _i : Fin N, H h0 h0 := Finset.sum_congr rfl fun i _ ↦ heq_diag i h0
          _ = (N : ℂ) * H h0 h0 := by simp [Finset.sum_const, nsmul_eq_mul]
      rw [hH_tr] at htr
      have hh0 : H h0 h0 = 0 := (mul_eq_zero.mp htr.symm).resolve_left hNc
      ext i j
      by_cases hij : i = j
      · subst hij; rw [heq_diag i h0, hh0, Matrix.zero_apply]
      · exact hdiag i j hij
  apply Subtype.ext
  have hX0 : (-Complex.I) • H = 0 := by rw [hH_zero, smul_zero]
  simpa [H, smul_smul, neg_mul, Complex.I_mul_I] using hX0

end Papers.arxiv_2108_07219
