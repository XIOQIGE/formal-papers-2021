module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyeok Byeon, Seung-Yeal Ha, Hansol Park,
   "Asymptotic interplay of states and adapted coupling gains in the Lohe hermitian sphere
   model", arXiv:2101.03450 (v1), https://arxiv.org/abs/2101.03450. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03450.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Stuart–Landau Polar Decomposition and Realification

Polar-coordinate decomposition (`z_j = r_j w_j`) of the generalized Stuart–Landau model on
`EuclideanSpace ℂ (Fin (d + 1))` showing how the unit-modulus specialization produces the
Stuart–Landau coupling-gain pair `λ_{jk} = -κ / 2` in the LHS model, together with the
realification from `ℂ^{d+1}` to `ℝ^{2(d+1)}` transforming the Stuart–Landau-pair LHS vector field
into the real Lohe sphere model under standard Lean axioms.

## Main declarations

- `stuartLandauRHS`, `IsStuartLandauSol`: generalized Stuart–Landau model `(2.16)`.
- `stuartLandau_polar_radius_hasDerivAt`, `stuartLandau_polar_phase_hasDerivAt`,
  `stuartLandau_unit_phase_rhs_eq_lhsStateRHS`: radial and directional polar ODEs and the
  unit-modulus specialization `(2.17)`–`(2.20)`.
- `realifyVec`, `realifyMatrix`, `realifyMatrix_transpose_of_skewHermitian`,
  `realifyVec_toLpLin`, `inner_add_swap_eq_two_inner_realifyVec`, `realifyVec_lhsStateRHS_sl`,
  `hasDerivAt_realifyVec_of_lhsStateRHS_sl`: realification from `ℂ^{d+1}` to `ℝ^{2(d+1)}`
  `(2.21)`–`(2.24)`.

## Source correspondence

- `arXiv:2101.03450v1`, `main.tex`:
  - Section 2.3 (`B-9`, `B-10`, `B-11`, `B-12`, `B-12-1`, `B-13`, `B-14`, `B-15`, `B-16`,
    lines 563–648)

## Formalization Notes

None; note that in Section 2.3 (`main.tex` line 625) skew-Hermiticity `Ωᴴ = -Ω` makes `Re(Ω)`
skew-symmetric and `Im(Ω)` symmetric, which yields skew-symmetry
`(realifyMatrix Ω)ᵀ = -realifyMatrix Ω` of the block matrix `\tilde{Ω}` (`main.tex:627–630`).
-/

public section

namespace Papers.arxiv_2101_03450

open Filter Matrix Set Topology WithLp
open scoped ComplexConjugate InnerProductSpace Matrix

section Helpers

private lemma hasDerivAt_coord_real_sum {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin (d + 1) ⊕ Fin (d + 1))}
    {f' : EuclideanSpace ℝ (Fin (d + 1) ⊕ Fin (d + 1))} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : Fin (d + 1) ⊕ Fin (d + 1)) :
    HasDerivAt (fun s ↦ f s i) (f' i) t :=
  hasDerivAt_pi.mp
    ((PiLp.continuousLinearEquiv 2 ℝ
      fun _ : Fin (d + 1) ⊕ Fin (d + 1) ↦ ℝ).hasFDerivAt.comp_hasDerivAt t hf) i

private lemma hasDerivAt_of_coord_real_sum {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin (d + 1) ⊕ Fin (d + 1))}
    {f' : EuclideanSpace ℝ (Fin (d + 1) ⊕ Fin (d + 1))} {t : ℝ}
    (hf : ∀ i : Fin (d + 1) ⊕ Fin (d + 1), HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt f f' t :=
  (PiLp.continuousLinearEquiv 2 ℝ
    fun _ : Fin (d + 1) ⊕ Fin (d + 1) ↦ ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr hf)

private lemma hasDerivAt_coord_complex {d : ℕ}
    {f : ℝ → EuclideanSpace ℂ (Fin (d + 1))} {f' : EuclideanSpace ℂ (Fin (d + 1))} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : Fin (d + 1)) : HasDerivAt (fun s ↦ f s i) (f' i) t :=
  hasDerivAt_pi.mp
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (d + 1) ↦ ℂ).hasFDerivAt.comp_hasDerivAt t hf) i

private lemma hasDerivAt_of_coord_complex {d : ℕ}
    {f : ℝ → EuclideanSpace ℂ (Fin (d + 1))} {f' : EuclideanSpace ℂ (Fin (d + 1))} {t : ℝ}
    (hf : ∀ i : Fin (d + 1), HasDerivAt (fun s ↦ f s i) (f' i) t) : HasDerivAt f f' t :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (d + 1) ↦ ℂ).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr hf)

private lemma piLp2_sum_apply {E ι κ : Type*} [AddCommGroup E] {s : Finset κ}
    (f : κ → PiLp 2 (fun _ : ι ↦ E)) (i : ι) : (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  change (∑ k ∈ s, f k).ofLp i = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]

private lemma hasDerivAt_re {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (g s).re) g'.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg

private lemma hasDerivAt_im {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (g s).im) g'.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg

private lemma hasDerivAt_ofReal {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (g s : ℂ)) (g' : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hg

private lemma real_smul_eq_coe_smul {d : ℕ} (c : ℝ) (v : EuclideanSpace ℂ (Fin (d + 1))) :
    c • v = (c : ℂ) • v := by ext α; simp [Complex.real_smul]

end Helpers

section StuartLandauAndRealification

variable {N d : ℕ}

/-- Right-hand side of the generalized Stuart–Landau model on `EuclideanSpace ℂ (Fin (d + 1))`. -/
noncomputable def stuartLandauRHS (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (κ : ℝ) (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (j : Fin N) :
    EuclideanSpace ℂ (Fin (d + 1)) :=
  ((1 - ‖z j‖ ^ 2 : ℝ) : ℂ) • z j + Matrix.toLpLin 2 2 Ω (z j) +
    ((κ / (N : ℝ) : ℝ) : ℂ) • ∑ k : Fin N, (z k - z j)

theorem stuartLandauRHS_def (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (κ : ℝ) (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (j : Fin N) :
    stuartLandauRHS Ω κ z j =
      ((1 - ‖z j‖ ^ 2 : ℝ) : ℂ) • z j + Matrix.toLpLin 2 2 Ω (z j) +
        ((κ / (N : ℝ) : ℝ) : ℂ) • ∑ k : Fin N, (z k - z j) := by rfl

theorem stuartLandauRHS_eq_matrix_form (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (κ : ℝ) (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (j : Fin N) :
    stuartLandauRHS Ω κ z j =
      Matrix.toLpLin 2 2 (((1 - ‖z j‖ ^ 2 : ℝ) : ℂ) • 1 + Ω) (z j) +
        ((κ / (N : ℝ) : ℝ) : ℂ) • ∑ k : Fin N, (z k - z j) := by
  rw [stuartLandauRHS_def, map_add, map_smul, Matrix.toLpLin_one]; rfl

/-- Classical solution predicate on `[0, ∞)` for the generalized Stuart–Landau model. -/
def IsStuartLandauSol (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (κ : ℝ) (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))) : Prop :=
  (∀ j, ContinuousOn (z j) (Ici 0)) ∧
  (∀ j, ∀ t > 0, HasDerivAt (z j) (stuartLandauRHS Ω κ (fun i ↦ z i t) j) t)

theorem isStuartLandauSol_def :
    (@IsStuartLandauSol N d) = fun Ω κ z ↦
      (∀ j, ContinuousOn (z j) (Ici 0)) ∧
      (∀ j, ∀ t > 0, HasDerivAt (z j) (stuartLandauRHS Ω κ (fun i ↦ z i t) j) t) := by rfl

@[simp]
theorem isStuartLandauSol_iff (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (κ : ℝ) (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))) :
    IsStuartLandauSol Ω κ z ↔
      (∀ j, ContinuousOn (z j) (Ici 0)) ∧
      (∀ j, ∀ t > 0, HasDerivAt (z j) (stuartLandauRHS Ω κ (fun i ↦ z i t) j) t) := by rfl

private lemma hasDerivAt_norm_complex_euclidean {f : ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {f' : EuclideanSpace ℂ (Fin (d + 1))} {t : ℝ}
    (hf : HasDerivAt f f' t) (hpos : 0 < ‖f t‖) :
    HasDerivAt (fun s ↦ ‖f s‖) ((inner ℂ ((‖f t‖)⁻¹ • f t) f').re) t := by
  have hsq : HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (inner ℂ (f t) f').re) t := by
    have hre := hasDerivAt_re (hf.inner ℂ hf)
    have hfun : (fun s ↦ (inner ℂ (f s) (f s)).re) = fun s ↦ ‖f s‖ ^ 2 :=
      funext fun s ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) (f s)).symm
    have hval : (inner ℂ (f t) f' + inner ℂ f' (f t)).re = 2 * (inner ℂ (f t) f').re := by
      simpa using congrArg Complex.re (inner_add_swap (f t) f')
    rw [hfun, hval] at hre
    exact hre
  have hsqrt := hsq.sqrt (pow_ne_zero 2 hpos.ne')
  have hfun2 : (fun y ↦ Real.sqrt (‖f y‖ ^ 2)) = fun y ↦ ‖f y‖ :=
    funext fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  rw [hfun2, Real.sqrt_sq hpos.le] at hsqrt
  refine hsqrt.congr_deriv ?_
  rw [real_smul_eq_coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  field_simp [hpos.ne']

/-- Radial polar ODE for `r_j(t) = ‖z_j(t)‖` and `w_j(t) = z_j(t) / ‖z_j(t)‖` along a nonzero
solution of the generalized Stuart–Landau model with skew-Hermitian `Ω`. -/
theorem stuartLandau_polar_radius_hasDerivAt
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} {κ : ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    (hsol : IsStuartLandauSol Ω κ z) (hΩ : Ωᴴ = -Ω)
    (hr_pos : ∀ j, ∀ t ≥ 0, 0 < ‖z j t‖) (j : Fin N) {t : ℝ} (ht : 0 < t) :
    let r : Fin N → ℝ → ℝ := fun i s ↦ ‖z i s‖
    let w : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)) := fun i s ↦ (‖z i s‖)⁻¹ • z i s
    HasDerivAt (r j)
      ((1 - r j t ^ 2) * r j t +
        (κ / (N : ℝ)) * ∑ k : Fin N, (r k t * (inner ℂ (w j t) (w k t)).re - r j t)) t := by
  intro r w
  have hr_deriv := hasDerivAt_norm_complex_euclidean (hsol.2 j t ht) (hr_pos j t ht.le)
  refine hr_deriv.congr_deriv ?_
  have hrj_ne : r j t ≠ 0 := (hr_pos j t ht.le).ne'
  have hz_decomp : ∀ i : Fin N, z i t = (r i t : ℂ) • w i t := fun i ↦ by
    have hi_ne : r i t ≠ 0 := (hr_pos i t ht.le).ne'
    dsimp only [w, r]
    rw [real_smul_eq_coe_smul, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hi_ne, Complex.ofReal_one, one_smul]
  have hw_norm : ‖w j t‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr_pos j t ht.le)),
      inv_mul_cancel₀ hrj_ne]
  have hw_self : inner ℂ (w j t) (w j t) = 1 := inner_self_eq_one_of_norm_eq_one hw_norm
  have hw_Ω : (inner ℂ (w j t) (Matrix.toLpLin 2 2 Ω (z j t))).re = 0 := by
    rw [hz_decomp j, map_smul, inner_smul_right, Complex.re_ofReal_mul,
      re_inner_toLpLin_skewHermitian_eq_zero hΩ (w j t), mul_zero]
  change (inner ℂ (w j t) (stuartLandauRHS Ω κ (fun i ↦ z i t) j)).re = _
  rw [stuartLandauRHS_def, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re,
    hw_Ω, add_zero]
  have h1 : (inner ℂ (w j t) (((1 - r j t ^ 2 : ℝ) : ℂ) • z j t)).re =
      (1 - r j t ^ 2) * r j t := by
    rw [hz_decomp j, inner_smul_right, inner_smul_right, hw_self, mul_one,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have h2 : (inner ℂ (w j t) (((κ / (N : ℝ) : ℝ) : ℂ) • ∑ k : Fin N, (z k t - z j t))).re =
      (κ / (N : ℝ)) * ∑ k : Fin N, (r k t * (inner ℂ (w j t) (w k t)).re - r j t) := by
    rw [inner_smul_right, Complex.re_ofReal_mul, inner_sum, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sub_right, hz_decomp k, hz_decomp j, inner_smul_right, inner_smul_right, hw_self,
      mul_one, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  change (inner ℂ (w j t) (((1 - r j t ^ 2 : ℝ) : ℂ) • z j t)).re +
    (inner ℂ (w j t) (((κ / (N : ℝ) : ℝ) : ℂ) • ∑ k : Fin N, (z k t - z j t))).re = _
  rw [h1, h2]

/-- Directional phase ODE for `w_j(t) = z_j(t) / ‖z_j(t)‖` along a nonzero solution of the
generalized Stuart–Landau model with skew-Hermitian `Ω`. -/
theorem stuartLandau_polar_phase_hasDerivAt
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} {κ : ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    (hsol : IsStuartLandauSol Ω κ z) (hΩ : Ωᴴ = -Ω)
    (hr_pos : ∀ j, ∀ t ≥ 0, 0 < ‖z j t‖) (j : Fin N) {t : ℝ} (ht : 0 < t) :
    let r : Fin N → ℝ → ℝ := fun i s ↦ ‖z i s‖
    let w : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)) := fun i s ↦ (‖z i s‖)⁻¹ • z i s
    HasDerivAt (w j)
      (Matrix.toLpLin 2 2 Ω (w j t) +
        ((κ / (N : ℝ) : ℝ) : ℂ) • ∑ k : Fin N,
          ((r k t / r j t : ℝ) : ℂ) •
            (w k t - ((inner ℂ (w k t) (w j t)).re : ℂ) • w j t)) t := by
  intro r w
  have hr_deriv : HasDerivAt (r j)
      ((1 - r j t ^ 2) * r j t +
        (κ / (N : ℝ)) * ∑ k : Fin N, (r k t * (inner ℂ (w j t) (w k t)).re - r j t)) t :=
    stuartLandau_polar_radius_hasDerivAt hsol hΩ hr_pos j ht
  have hrj_ne : r j t ≠ 0 := (hr_pos j t ht.le).ne'
  refine ((hr_deriv.inv hrj_ne).smul (hsol.2 j t ht)).congr_deriv ?_
  have hz_decomp : ∀ i : Fin N, z i t = (r i t : ℂ) • w i t := fun i ↦ by
    have hi_ne : r i t ≠ 0 := (hr_pos i t ht.le).ne'
    dsimp only [w, r]
    rw [real_smul_eq_coe_smul, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hi_ne, Complex.ofReal_one, one_smul]
  have hre_symm : ∀ k : Fin N, (inner ℂ (w j t) (w k t)).re = (inner ℂ (w k t) (w j t)).re :=
    fun k ↦ by simpa only [rePair_apply] using rePair_symm (fun i ↦ w i t) j k
  have hΩ_eq : Matrix.toLpLin 2 2 Ω (z j t) = (r j t : ℂ) • Matrix.toLpLin 2 2 Ω (w j t) := by
    rw [hz_decomp j, map_smul]
  have hr_norm : ‖z j t‖ = r j t := rfl
  ext α
  have hcoord : ∀ i : Fin N, z i t α = (r i t : ℂ) * w i t α := fun i ↦ by
    rw [hz_decomp i, PiLp.smul_apply, smul_eq_mul]
  simp only [Pi.inv_apply, stuartLandauRHS_def, hΩ_eq, hr_norm, PiLp.add_apply, PiLp.smul_apply,
    piLp2_sum_apply, PiLp.sub_apply, Complex.real_smul, smul_eq_mul, hre_symm, hcoord]
  set c : ℂ := ((κ / (N : ℝ) : ℝ) : ℂ)
  have hrj_c : (r j t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrj_ne
  have hsplit_lhs : (((r j t)⁻¹ : ℝ) : ℂ) *
      ((((1 - r j t ^ 2 : ℝ) : ℂ) * ((r j t : ℂ) * w j t α) +
        (r j t : ℂ) * Matrix.toLpLin 2 2 Ω (w j t) α +
        c * ∑ k : Fin N, ((r k t : ℂ) * w k t α - (r j t : ℂ) * w j t α))) +
      ((-((1 - r j t ^ 2) * r j t +
          (κ / (N : ℝ)) * ∑ k : Fin N, (r k t * (inner ℂ (w k t) (w j t)).re - r j t)) /
          r j t ^ 2 : ℝ) : ℂ) * ((r j t : ℂ) * w j t α) =
      Matrix.toLpLin 2 2 Ω (w j t) α +
        c * (((r j t : ℂ))⁻¹ * ∑ k : Fin N, ((r k t : ℂ) * w k t α - (r j t : ℂ) * w j t α) -
          ((r j t : ℂ))⁻¹ *
            ((∑ k : Fin N, ((r k t : ℂ) * ((inner ℂ (w k t) (w j t)).re : ℂ) - (r j t : ℂ))) *
              w j t α)) := by
    simp only [c, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_sum, Complex.ofReal_inv]
    field_simp [hrj_c]; ring
  rw [hsplit_lhs]
  congr 1
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast; field_simp [hrj_c]; ring

/-- Unit-modulus specialization of the Stuart–Landau phase vector field: when `‖w_j‖ = 1`,
the reduced vector field coincides with both the symmetric real-part form and `lhsStateRHS` at
the Stuart–Landau coupling gain pair `λ = -κ / 2`. -/
theorem stuartLandau_unit_phase_rhs_eq_lhsStateRHS
    (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (κ : ℝ)
    {w : Fin N → EuclideanSpace ℂ (Fin (d + 1))} {j : Fin N} (hwj : ‖w j‖ = 1) :
    Matrix.toLpLin 2 2 Ω (w j) +
        ((κ / (N : ℝ) : ℝ) : ℂ) • ∑ k : Fin N,
          (w k - ((inner ℂ (w k) (w j)).re : ℂ) • w j) =
      Matrix.toLpLin 2 2 Ω (w j) +
        ((κ / (N : ℝ) : ℝ) : ℂ) • ∑ k : Fin N,
          (w k - ((inner ℂ (w k) (w j) + inner ℂ (w j) (w k)) / 2) • w j) ∧
    Matrix.toLpLin 2 2 Ω (w j) +
        ((κ / (N : ℝ) : ℝ) : ℂ) • ∑ k : Fin N,
          (w k - ((inner ℂ (w k) (w j)).re : ℂ) • w j) =
      lhsStateRHS Ω w (fun _ _ ↦ κ) (fun _ _ ↦ -κ / 2) j := by
  have hre_half : ∀ k : Fin N,
      ((inner ℂ (w k) (w j)).re : ℂ) = (inner ℂ (w k) (w j) + inner ℂ (w j) (w k)) / 2 :=
    fun k ↦ by rw [inner_add_swap]; push_cast; ring
  refine ⟨by congr 2; exact Finset.sum_congr rfl fun k _ ↦ by rw [hre_half k], ?_⟩
  rw [lhsStateRHS_def, inner_self_eq_one_of_norm_eq_one hwj]
  ext α
  simp only [PiLp.add_apply, PiLp.smul_apply, piLp2_sum_apply, PiLp.sub_apply,
    one_smul, smul_eq_mul, hre_half]
  have hdiv : (((κ / (N : ℝ) : ℝ) : ℂ)) = (κ : ℂ) * (N : ℂ)⁻¹ := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · push_cast; ring
  rw [hdiv]
  simp only [Finset.mul_sum]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

/-- Realification map `w ↦ (Re(w), Im(w))` from `ℂ^{d+1}` to `ℝ^{2(d+1)}` indexed by
`Fin (d + 1) ⊕ Fin (d + 1)`. -/
noncomputable def realifyVec (w : EuclideanSpace ℂ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1) ⊕ Fin (d + 1)) :=
  toLp 2 (Sum.elim (fun α ↦ (w α).re) (fun α ↦ (w α).im))

theorem realifyVec_def :
    (@realifyVec d) = fun w ↦ toLp 2 (Sum.elim (fun α ↦ (w α).re) (fun α ↦ (w α).im)) := by rfl

@[simp] theorem realifyVec_apply_inl (w : EuclideanSpace ℂ (Fin (d + 1))) (α : Fin (d + 1)) :
    realifyVec w (Sum.inl α) = (w α).re := by rfl

@[simp] theorem realifyVec_apply_inr (w : EuclideanSpace ℂ (Fin (d + 1))) (α : Fin (d + 1)) :
    realifyVec w (Sum.inr α) = (w α).im := by rfl

theorem realifyVec_add (u v : EuclideanSpace ℂ (Fin (d + 1))) :
    realifyVec (u + v) = realifyVec u + realifyVec v := by ext x; rcases x with α | α <;> simp

theorem realifyVec_sub (u v : EuclideanSpace ℂ (Fin (d + 1))) :
    realifyVec (u - v) = realifyVec u - realifyVec v := by ext x; rcases x with α | α <;> simp

theorem realifyVec_real_smul (c : ℝ) (w : EuclideanSpace ℂ (Fin (d + 1))) :
    realifyVec ((c : ℂ) • w) = c • realifyVec w := by
  ext x; rcases x with α | α <;> simp [smul_eq_mul]

theorem realifyVec_sum {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℂ (Fin (d + 1))) :
    realifyVec (∑ i ∈ s, f i) = ∑ i ∈ s, realifyVec (f i) := by
  ext x; rcases x with α | α <;> simp [piLp2_sum_apply, Complex.re_sum, Complex.im_sum]

/-- Realification commutes with time differentiation (`\dot{\tilde{w}} = \widetilde{\dot{w}}`). -/
theorem hasDerivAt_realifyVec_iff
    {w : ℝ → EuclideanSpace ℂ (Fin (d + 1))} {w' : EuclideanSpace ℂ (Fin (d + 1))} {t : ℝ} :
    HasDerivAt (fun s ↦ realifyVec (w s)) (realifyVec w') t ↔ HasDerivAt w w' t := by
  constructor
  · intro h
    refine hasDerivAt_of_coord_complex fun α ↦ ?_
    have hsum := (hasDerivAt_ofReal (hasDerivAt_coord_real_sum h (Sum.inl α))).add
      ((hasDerivAt_ofReal (hasDerivAt_coord_real_sum h (Sum.inr α))).mul_const Complex.I)
    have hfun : ((fun s ↦ (realifyVec (w s) (Sum.inl α) : ℂ)) +
        fun s ↦ (realifyVec (w s) (Sum.inr α) : ℂ) * Complex.I) = fun s ↦ w s α :=
      funext fun s ↦ Complex.re_add_im (w s α)
    rw [hfun] at hsum
    exact hsum.congr_deriv (Complex.re_add_im (w' α))
  · intro h
    refine hasDerivAt_of_coord_real_sum fun x ↦ ?_
    rcases x with α | α
    · exact hasDerivAt_re (hasDerivAt_coord_complex h α)
    · exact hasDerivAt_im (hasDerivAt_coord_complex h α)

/-- Block `2(d+1) × 2(d+1)` realification `[Re(Ω), -Im(Ω); Im(Ω), Re(Ω)]` of a complex
`(d+1) × (d+1)` matrix `Ω`. -/
def realifyMatrix (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    Matrix (Fin (d + 1) ⊕ Fin (d + 1)) (Fin (d + 1) ⊕ Fin (d + 1)) ℝ :=
  Matrix.fromBlocks (Ω.map Complex.re) (-Ω.map Complex.im) (Ω.map Complex.im) (Ω.map Complex.re)

theorem realifyMatrix_def (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    realifyMatrix Ω = Matrix.fromBlocks (Ω.map Complex.re) (-Ω.map Complex.im)
      (Ω.map Complex.im) (Ω.map Complex.re) := by rfl

@[simp] theorem realifyMatrix_apply_inl_inl (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (α β : Fin (d + 1)) : realifyMatrix Ω (Sum.inl α) (Sum.inl β) = (Ω α β).re := by rfl

@[simp] theorem realifyMatrix_apply_inl_inr (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (α β : Fin (d + 1)) : realifyMatrix Ω (Sum.inl α) (Sum.inr β) = -(Ω α β).im := by rfl

@[simp] theorem realifyMatrix_apply_inr_inl (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (α β : Fin (d + 1)) : realifyMatrix Ω (Sum.inr α) (Sum.inl β) = (Ω α β).im := by rfl

@[simp] theorem realifyMatrix_apply_inr_inr (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (α β : Fin (d + 1)) : realifyMatrix Ω (Sum.inr α) (Sum.inr β) = (Ω α β).re := by rfl

/-- If `Ω` is skew-Hermitian (`Ωᴴ = -Ω`), then `realifyMatrix Ω` is skew-symmetric
(`(realifyMatrix Ω)ᵀ = -realifyMatrix Ω`). -/
theorem realifyMatrix_transpose_of_skewHermitian
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hΩ : Ωᴴ = -Ω) :
    (realifyMatrix Ω)ᵀ = -realifyMatrix Ω := by
  ext p q
  have hentry : ∀ α β : Fin (d + 1), conj (Ω β α) = -Ω α β := fun α β ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hΩ α) β
  rcases p with α | α <;> rcases q with β | β
  · simpa only [Matrix.transpose_apply, realifyMatrix_apply_inl_inl, Matrix.neg_apply,
      Complex.conj_re, Complex.neg_re] using congrArg Complex.re (hentry α β)
  · have h := congrArg Complex.im (hentry α β)
    simp only [Complex.conj_im, Complex.neg_im] at h
    simp only [Matrix.transpose_apply, realifyMatrix_apply_inr_inl, realifyMatrix_apply_inl_inr,
      Matrix.neg_apply]; linarith
  · have h := congrArg Complex.im (hentry α β)
    simp only [Complex.conj_im, Complex.neg_im] at h
    simp only [Matrix.transpose_apply, realifyMatrix_apply_inl_inr, realifyMatrix_apply_inr_inl,
      Matrix.neg_apply]; linarith
  · simpa only [Matrix.transpose_apply, realifyMatrix_apply_inr_inr, Matrix.neg_apply,
      Complex.conj_re, Complex.neg_re] using congrArg Complex.re (hentry α β)

/-- Equivariance of linear matrix action under realification:
`realifyVec (Ω w) = (realifyMatrix Ω) (realifyVec w)`. -/
theorem realifyVec_toLpLin (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (w : EuclideanSpace ℂ (Fin (d + 1))) :
    realifyVec (Matrix.toLpLin 2 2 Ω w) =
      Matrix.toLpLin 2 2 (realifyMatrix Ω) (realifyVec w) := by
  ext p
  rcases p with α | α
  · simp only [realifyVec_apply_inl, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, realifyMatrix_apply_inl_inl, realifyMatrix_apply_inl_inr,
      realifyVec_apply_inr, Complex.re_sum, Complex.mul_re]
    rw [Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [realifyVec_apply_inr, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, realifyMatrix_apply_inr_inl, realifyMatrix_apply_inr_inr,
      realifyVec_apply_inl, Complex.im_sum, Complex.mul_im]
    rw [Finset.sum_add_distrib, add_comm]

/-- The real Euclidean inner product of realifications equals the real part of the Hermitian
inner product. -/
theorem inner_realifyVec (u v : EuclideanSpace ℂ (Fin (d + 1))) :
    inner ℝ (realifyVec u) (realifyVec v) = (inner ℂ u v).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fintype.sum_sum_type, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Pi.star_apply, star_trivial, RCLike.star_def, realifyVec_apply_inl,
    realifyVec_apply_inr, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Symmetrized Hermitian inner-product identity under realification:
`⟨w_k, w_j⟩ + ⟨w_j, w_k⟩ = 2 ⟨w̃_k, w̃_j⟩_ℝ`. -/
theorem inner_add_swap_eq_two_inner_realifyVec (wk wj : EuclideanSpace ℂ (Fin (d + 1))) :
    inner ℂ wk wj + inner ℂ wj wk = ((2 * inner ℝ (realifyVec wk) (realifyVec wj) : ℝ) : ℂ) := by
  rw [inner_add_swap, inner_realifyVec]

/-- Realification is norm-preserving (`‖realifyVec w‖ = ‖w‖`). -/
theorem norm_realifyVec (w : EuclideanSpace ℂ (Fin (d + 1))) : ‖realifyVec w‖ = ‖w‖ := by
  have h1 : ‖realifyVec w‖ ^ 2 = inner ℝ (realifyVec w) (realifyVec w) :=
    norm_sq_eq_re_inner (𝕜 := ℝ) (realifyVec w)
  have h2 : ‖w‖ ^ 2 = (inner ℂ w w).re := norm_sq_eq_re_inner (𝕜 := ℂ) w
  have hsq : ‖realifyVec w‖ ^ 2 = ‖w‖ ^ 2 := by rw [h1, h2, inner_realifyVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Realification transforms the Stuart–Landau-pair LHS vector field (`λ_{jk} = -κ / 2`) on the
Hermitian unit sphere into the real Lohe sphere vector field on `ℝ^{2(d+1)}`. -/
theorem realifyVec_lhsStateRHS_sl
    (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (κ : ℝ)
    {w : Fin N → EuclideanSpace ℂ (Fin (d + 1))} {j : Fin N} (hwj : ‖w j‖ = 1) :
    realifyVec (lhsStateRHS Ω w (fun _ _ ↦ κ) (fun _ _ ↦ -κ / 2) j) =
      Matrix.toLpLin 2 2 (realifyMatrix Ω) (realifyVec (w j)) +
        (κ / (N : ℝ)) • ∑ k : Fin N,
          (realifyVec (w k) -
            inner ℝ (realifyVec (w k)) (realifyVec (w j)) • realifyVec (w j)) := by
  rw [← (stuartLandau_unit_phase_rhs_eq_lhsStateRHS Ω κ hwj).2,
    realifyVec_add, realifyVec_toLpLin, realifyVec_real_smul, realifyVec_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [realifyVec_sub, realifyVec_real_smul, inner_realifyVec]

/-- Trajectory-level realification: any unit-sphere solution of the Stuart–Landau-pair LHS ODE
(`λ_{jk} = -κ / 2`) maps via `realifyVec` to a solution of the real Lohe sphere ODE on
`ℝ^{2(d+1)}`. -/
theorem hasDerivAt_realifyVec_of_lhsStateRHS_sl
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} {κ : ℝ}
    {w : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {j : Fin N} {t : ℝ} (hwj : ‖w j t‖ = 1)
    (hw_deriv : HasDerivAt (w j)
      (lhsStateRHS Ω (fun k ↦ w k t) (fun _ _ ↦ κ) (fun _ _ ↦ -κ / 2) j) t) :
    HasDerivAt (fun s ↦ realifyVec (w j s))
      (Matrix.toLpLin 2 2 (realifyMatrix Ω) (realifyVec (w j t)) +
        (κ / (N : ℝ)) • ∑ k : Fin N,
          (realifyVec (w k t) -
            inner ℝ (realifyVec (w k t)) (realifyVec (w j t)) • realifyVec (w j t))) t :=
  (hasDerivAt_realifyVec_iff.mpr hw_deriv).congr_deriv (realifyVec_lhsStateRHS_sl Ω κ hwj)

end StuartLandauAndRealification

end Papers.arxiv_2101_03450
