module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey E. Mikhailov, "Periodic Solutions in
   $\mathbb R^n$ for Stationary Anisotropic Stokes and Navier-Stokes Systems", arXiv:2111.04170,
   https://arxiv.org/abs/2111.04170, DOI: https://doi.org/10.1007/978-3-031-07171-3_16. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04170.Operators

/-!
# Toroidal Sobolev Inequalities and Finite-Mode Density

This module formalizes the Section 3 inequalities and density results of Sergey E. Mikhailov,
*Periodic Solutions in $\mathbb R^n$ for Stationary Anisotropic Stokes and Navier-Stokes Systems*
(`arXiv:2111.04170`, `stat-torus-paper5.tex`), under standard Lean
axioms:

1. **Bessel-weight comparisons and gradient norm equivalences (``)**:
   `half_besselWeight_sq_le_intNormSq`, `intNormSq_le_besselWeight_sq` (`\eqref{eq:mik9}`),
   `norm_gradOp_sq_bounds` (`\eqref{eq:mik13}`), `norm_vecGrad_sq_bounds` (`\eqref{eq:mik14}`),
   and `norm_vecGrad_sq_pi_bounds`.
2. **First Korn inequality and viscous coercivity**: `first_korn_inequality` (`\eqref{eq:mik15}`),
   `viscous_form_coercive`, and `viscous_form_coercive_divFree`.
3. **Finite-mode spectral truncation and density**: `truncModes`, `isSmoothPeriodic_truncModes`,
   and `tendsto_truncModes`.

## Main declarations

* `half_besselWeight_sq_le_intNormSq`, `intNormSq_le_besselWeight_sq`: two-sided comparison
  `(1 / 2) ρ(ξ)² ≤ |ξ|² ≤ ρ(ξ)²` for `ξ ≠ 0`.
* `norm_gradOp_sq_bounds`, `norm_vecGrad_sq_bounds`, `norm_vecGrad_sq_pi_bounds`: scalar and
  vector gradient norm equivalences on mean-zero Sobolev spaces `\dot{H}^1_#` and
  `\dot{\mathbf{H}}^1_#`.
* `first_korn_inequality`, `viscous_form_coercive`, `viscous_form_coercive_divFree`: first Korn
  inequality and coercivity of the symmetric viscous form on divergence-free fields.
* `truncModes`, `truncModes_coeff`, `isSmoothPeriodic_truncModes`, `tendsto_truncModes`: smooth
  finite-mode spectral truncations converging to `u` in `TorusSobolev n s`.

## Source correspondence

* `stat-torus-paper5.tex` (``,
  `\eqref{eq:mik9}`, `\eqref{eq:mik13}`–`\eqref{eq:mik15}`, lines 234–316): all declarations in
  this module.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology PeriodicBox
open scoped InnerProductSpace

namespace Papers.arxiv_2111_04170

section SobolevInequalities

/-- Lower Bessel-weight comparison `(1 / 2) * ρ(ξ)^2 ≤ |ξ|^2` for nonzero wavevectors `ξ ≠ 0`
(`\eqref{eq:mik9}`). -/
theorem half_besselWeight_sq_le_intNormSq {n : ℕ} {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) :
    (1 / 2 : ℝ) * besselWeight 1 ξ ^ 2 ≤ intNormSq ξ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hξ
  have habs : (1 : ℝ) ≤ |(ξ j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have hsq : (1 : ℝ) ≤ intNormSq ξ :=
    (by nlinarith [sq_abs (ξ j : ℝ)] : (1 : ℝ) ≤ (ξ j : ℝ) ^ 2).trans
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (ξ i : ℝ)) (Finset.mem_univ j))
  rw [besselWeight_sq, Real.rpow_one]; linarith

/-- Upper Bessel-weight comparison `|ξ|^2 ≤ ρ(ξ)^2` (`\eqref{eq:mik9}`). -/
theorem intNormSq_le_besselWeight_sq {n : ℕ} (ξ : Fin n → ℤ) :
    intNormSq ξ ≤ besselWeight 1 ξ ^ 2 := by
  rw [besselWeight_sq, Real.rpow_one]; linarith

/-- Scalar gradient norm equivalence `\eqref{eq:mik13}` on mean-zero functions `g ∈ \dot{H}^1_#`:
`2π² ‖g‖_{H^1}^2 ≤ ∑_k ‖∂_k g‖_{H^0}^2 ≤ 4π² ‖g‖_{H^1}^2`. -/
theorem norm_gradOp_sq_bounds {n : ℕ} (g : MeanZeroTorusSobolev n 1) :
    2 * Real.pi ^ 2 * ‖g‖ ^ 2 ≤
      ∑ k : Fin n, ‖gradOp n 0 (sobolevCast (zero_add 1).symm (g : TorusSobolev n 1)) k‖ ^ 2 ∧
    ∑ k : Fin n, ‖gradOp n 0 (sobolevCast (zero_add 1).symm (g : TorusSobolev n 1)) k‖ ^ 2 ≤
      4 * Real.pi ^ 2 * ‖g‖ ^ 2 := by
  let g0 := sobolevCast (zero_add 1).symm (g : TorusSobolev n 1)
  have hgrad_sum : HasSum (fun ξ : Fin n → ℤ ↦
        (2 * Real.pi) ^ 2 * intNormSq ξ * ‖(g : TorusSobolev n 1).coeff ξ‖ ^ 2)
      (∑ k : Fin n, ‖gradOp n 0 g0 k‖ ^ 2) := by
    refine (hasSum_sum fun k _ ↦ hasSum_norm_sq (gradOp n 0 g0 k)).congr_fun fun ξ ↦ ?_
    simp only [g0, gradOp_apply, partDeriv_coeff, sobolevCast_coeff, Real.rpow_zero, one_mul,
      norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_I, mul_one, Complex.norm_intCast, mul_pow, sq_abs, intNormSq_def]
    rw [Finset.mul_sum, Finset.sum_mul]
  have hg_sum :
      HasSum (fun ξ : Fin n → ℤ ↦ besselWeight 1 ξ ^ 2 * ‖(g : TorusSobolev n 1).coeff ξ‖ ^ 2)
        (‖g‖ ^ 2) := by
    change HasSum _ (‖(g : TorusSobolev n 1)‖ ^ 2)
    exact (hasSum_norm_sq (g : TorusSobolev n 1)).congr_fun fun ξ ↦ by rw [besselWeight_sq]
  have hcoeff (ξ : Fin n → ℤ) : 0 ≤ ‖(g : TorusSobolev n 1).coeff ξ‖ ^ 2 := sq_nonneg _
  refine ⟨hasSum_le (fun ξ ↦ ?_) (hg_sum.mul_left (2 * Real.pi ^ 2)) hgrad_sum,
    hasSum_le (fun ξ ↦ ?_) hgrad_sum (hg_sum.mul_left (4 * Real.pi ^ 2))⟩
  · by_cases hξ : ξ = 0
    · subst hξ; simp [mem_meanZeroSubmodule.1 g.2]
    · have hw := half_besselWeight_sq_le_intNormSq hξ
      have hterm := mul_le_mul_of_nonneg_right hw
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2) (hcoeff ξ))
      nlinarith
  · have hw := intNormSq_le_besselWeight_sq ξ
    have hterm := mul_le_mul_of_nonneg_right hw
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2) (hcoeff ξ))
    nlinarith

/-- Vector gradient norm equivalence `\eqref{eq:mik14}` on `\dot{\mathbf{H}}^1_#` in terms of the
componentwise `L²`-sum squared norm `∑_k ‖v_k‖_{H^1}^2`. -/
theorem norm_vecGrad_sq_bounds {n : ℕ} (v : MeanZeroVecTorusSobolev n 1) :
    2 * Real.pi ^ 2 * ∑ k : Fin n, ‖(v k : TorusSobolev n 1)‖ ^ 2 ≤
      ∑ k : Fin n, ∑ β : Fin n,
        ‖partDeriv n 0 β (sobolevCast (zero_add 1).symm (v k : TorusSobolev n 1))‖ ^ 2 ∧
    ∑ k : Fin n, ∑ β : Fin n,
        ‖partDeriv n 0 β (sobolevCast (zero_add 1).symm (v k : TorusSobolev n 1))‖ ^ 2 ≤
      4 * Real.pi ^ 2 * ∑ k : Fin n, ‖(v k : TorusSobolev n 1)‖ ^ 2 := by
  have hcomp (k : Fin n) := norm_gradOp_sq_bounds (v k)
  simp only [gradOp_apply] at hcomp
  exact ⟨by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ (hcomp k).1,
    by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ (hcomp k).2⟩

/-- Bounding the Mathlib `Pi` supremum norm on `\dot{\mathbf{H}}^s_#` by the Euclidean
componentwise `ℓ²`-norm. -/
theorem pi_norm_le_sqrt_sum_sq {n : ℕ} {s : ℝ} (v : MeanZeroVecTorusSobolev n s) :
    ‖v‖ ≤ Real.sqrt (∑ k : Fin n, ‖(v k : TorusSobolev n s)‖ ^ 2) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k ↦ ?_
  refine Real.le_sqrt_of_sq_le ?_
  simpa [Submodule.norm_coe] using
    Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖(v i : TorusSobolev n s)‖) (Finset.mem_univ k)

/-- Bounding the Euclidean componentwise `ℓ²`-norm on `\dot{\mathbf{H}}^s_#` by `√n * ‖v‖`. -/
theorem sqrt_sum_sq_le_sqrt_mul_pi_norm {n : ℕ} {s : ℝ} (v : MeanZeroVecTorusSobolev n s) :
    Real.sqrt (∑ k : Fin n, ‖(v k : TorusSobolev n s)‖ ^ 2) ≤ Real.sqrt (n : ℝ) * ‖v‖ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  exact (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [Submodule.norm_coe] using norm_le_pi_norm v k) 2).trans_eq
    (by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)])

/-- Vector gradient norm bounds on `\dot{\mathbf{H}}^1_#` expressed in the Mathlib Pi supremum
norm `‖v‖ = sup_k ‖v_k‖`. -/
theorem norm_vecGrad_sq_pi_bounds {n : ℕ} (v : MeanZeroVecTorusSobolev n 1) :
    2 * Real.pi ^ 2 * ‖v‖ ^ 2 ≤
      ∑ k : Fin n, ∑ β : Fin n,
        ‖partDeriv n 0 β (sobolevCast (zero_add 1).symm (v k : TorusSobolev n 1))‖ ^ 2 ∧
    ∑ k : Fin n, ∑ β : Fin n,
        ‖partDeriv n 0 β (sobolevCast (zero_add 1).symm (v k : TorusSobolev n 1))‖ ^ 2 ≤
      4 * Real.pi ^ 2 * (n : ℝ) * ‖v‖ ^ 2 := by
  have hsum := norm_vecGrad_sq_bounds v
  have h1 : ‖v‖ ^ 2 ≤ ∑ k : Fin n, ‖(v k : TorusSobolev n 1)‖ ^ 2 := by
    simpa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using
      pow_le_pow_left₀ (norm_nonneg v) (pi_norm_le_sqrt_sum_sq v) 2
  have h2 : ∑ k : Fin n, ‖(v k : TorusSobolev n 1)‖ ^ 2 ≤ (n : ℝ) * ‖v‖ ^ 2 := by
    simpa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_sum_sq_le_sqrt_mul_pi_norm v) 2
  have hpi2 : 0 ≤ 2 * Real.pi ^ 2 := by positivity
  have hpi4 : 0 ≤ 4 * Real.pi ^ 2 := by positivity
  exact ⟨by nlinarith, by nlinarith⟩

/-- **First Korn inequality** `\eqref{eq:mik15}` on the periodic Sobolev space `\mathbf{H}^1_#`:
`∑_{j,β} ‖∂_β v_j‖_{H^0}^2 ≤ 2 ∑_{j,β} ‖E_{jβ}(v)‖_{H^0}^2`. -/
theorem first_korn_inequality {n : ℕ} (v : VecTorusSobolev n 1) :
    ∑ j : Fin n, ∑ β : Fin n,
        ‖partDeriv n 0 β (sobolevCast (zero_add 1).symm (v j))‖ ^ 2 ≤
      2 * ∑ j : Fin n, ∑ β : Fin n,
        ‖symGrad n 0 j β (fun i ↦ sobolevCast (zero_add 1).symm (v i))‖ ^ 2 := by
  let v0 (i : Fin n) := sobolevCast (zero_add 1).symm (v i)
  have hgrad : HasSum (fun ξ : Fin n → ℤ ↦ ∑ j : Fin n, ∑ β : Fin n,
        ‖(2 * Real.pi : ℂ) * Complex.I * (ξ β : ℂ) * (v j).coeff ξ‖ ^ 2)
      (∑ j : Fin n, ∑ β : Fin n, ‖partDeriv n 0 β (v0 j)‖ ^ 2) :=
    (hasSum_sum fun j _ ↦ hasSum_sum fun β _ ↦ hasSum_norm_sq (partDeriv n 0 β (v0 j))).congr_fun
      fun ξ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ by
        simp [v0, partDeriv_coeff, sobolevCast_coeff]
  have hsym : HasSum (fun ξ : Fin n → ℤ ↦ 2 * ∑ j : Fin n, ∑ β : Fin n,
        ‖(1 / 2 : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * (v β).coeff ξ +
          (2 * Real.pi : ℂ) * Complex.I * (ξ β : ℂ) * (v j).coeff ξ)‖ ^ 2)
      (2 * ∑ j : Fin n, ∑ β : Fin n, ‖symGrad n 0 j β v0‖ ^ 2) :=
    ((hasSum_sum fun j _ ↦ hasSum_sum fun β _ ↦ hasSum_norm_sq (symGrad n 0 j β v0)).mul_left 2
      ).congr_fun fun ξ ↦ congrArg (2 * ·) <| Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun β _ ↦ by simp [v0, symGrad_coeff, sobolevCast_coeff]
  refine hasSum_le (fun ξ ↦ ?_) hgrad hsym
  set a : Fin n → Fin n → ℂ :=
    fun j β ↦ (2 * Real.pi : ℂ) * Complex.I * (ξ β : ℂ) * (v j).coeff ξ
  have hpoint (j β : Fin n) : 2 * ‖(1 / 2 : ℂ) * (a β j + a j β)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖a j β‖ ^ 2 + (1 / 2 : ℝ) * ‖a β j‖ ^ 2 + (a β j * star (a j β)).re := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat, mul_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hcross : ∑ j : Fin n, ∑ β : Fin n, (a β j * star (a j β)).re =
      ‖∑ j : Fin n, (2 * Real.pi : ℂ) * (ξ j : ℂ) * (v j).coeff ξ‖ ^ 2 := by
    have hterm (j β : Fin n) : (a β j * star (a j β)).re =
        (((2 * Real.pi : ℂ) * (ξ j : ℂ) * (v j).coeff ξ) *
          star ((2 * Real.pi : ℂ) * (ξ β : ℂ) * (v β).coeff ξ)).re := by
      have hconj :
          a β j * star (a j β) =
            star (((2 * Real.pi : ℂ) * (ξ j : ℂ) * (v j).coeff ξ) *
              star ((2 * Real.pi : ℂ) * (ξ β : ℂ) * (v β).coeff ξ)) := by
        simp only [a, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
          Complex.conj_ofNat, map_intCast, Complex.conj_conj]
        calc
          (2 * ↑Real.pi * Complex.I * ↑(ξ j) * (v β).coeff ξ) *
              (2 * ↑Real.pi * (-Complex.I) * ↑(ξ β) * starRingEnd ℂ ((v j).coeff ξ))
            = -(Complex.I ^ 2) * ((2 * ↑Real.pi * ↑(ξ j) * starRingEnd ℂ ((v j).coeff ξ)) *
                (2 * ↑Real.pi * ↑(ξ β) * (v β).coeff ξ)) := by ring
          _ = (2 * ↑Real.pi * ↑(ξ j) * starRingEnd ℂ ((v j).coeff ξ)) *
                (2 * ↑Real.pi * ↑(ξ β) * (v β).coeff ξ) := by
              rw [Complex.I_sq]; ring
      rw [hconj, Complex.star_def, Complex.conj_re]
    rw [show (∑ j : Fin n, ∑ β : Fin n, (a β j * star (a j β)).re) =
        (∑ j : Fin n, ∑ β : Fin n,
          ((2 * Real.pi : ℂ) * (ξ j : ℂ) * (v j).coeff ξ) *
            star ((2 * Real.pi : ℂ) * (ξ β : ℂ) * (v β).coeff ξ)).re from by
      simp only [Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ hterm j β]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← star_sum, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hhalf : (∑ j : Fin n, ∑ β : Fin n, ‖a j β‖ ^ 2) =
      (∑ j, ∑ β, (1 / 2 : ℝ) * ‖a j β‖ ^ 2) + (∑ j, ∑ β, (1 / 2 : ℝ) * ‖a β j‖ ^ 2) := by
    rw [Finset.sum_comm (f := fun j β ↦ (1 / 2 : ℝ) * ‖a β j‖ ^ 2), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun β _ ↦ by ring
  have hsym_sum :
      2 * ∑ j : Fin n, ∑ β : Fin n, ‖(1 / 2 : ℂ) * (a β j + a j β)‖ ^ 2 =
        (∑ j, ∑ β, (1 / 2 : ℝ) * ‖a j β‖ ^ 2) + (∑ j, ∑ β, (1 / 2 : ℝ) * ‖a β j‖ ^ 2) +
          ∑ j, ∑ β, (a β j * star (a j β)).re := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, hpoint, Finset.sum_add_distrib]
  rw [hhalf, hsym_sum, hcross]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Coercivity of the symmetric viscous bilinear form on divergence-free vector fields in
`\mathbf{H}^1_#` under relaxed ellipticity `IsRelaxedElliptic A C_A`. -/
theorem viscous_form_coercive {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hEll : IsRelaxedElliptic A C_A) (v : VecTorusSobolev n 1)
    (hdiv : ∀ ξ : Fin n → ℤ, ∑ k : Fin n, (ξ k : ℂ) * (v k).coeff ξ = 0) :
    (1 / C_A) * ∑ k : Fin n, ∑ α : Fin n,
        ‖symGrad n 0 k α (fun i ↦ sobolevCast (zero_add 1).symm (v i))‖ ^ 2 ≤
      ∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        A k j α β *
          ⟪symGrad n 0 j β (fun i ↦ sobolevCast (zero_add 1).symm (v i)),
            symGrad n 0 k α (fun i ↦ sobolevCast (zero_add 1).symm (v i))⟫_ℝ := by
  let E (k α : Fin n) : TorusSobolev n 0 :=
    symGrad n 0 k α (fun i ↦ sobolevCast (zero_add 1).symm (v i))
  have hlhs : HasSum (fun ξ : Fin n → ℤ ↦ (1 / C_A) * ∑ k, ∑ α, ‖(E k α).coeff ξ‖ ^ 2)
      ((1 / C_A) * ∑ k, ∑ α, ‖E k α‖ ^ 2) :=
    ((hasSum_sum fun k _ ↦ hasSum_sum fun α _ ↦ hasSum_norm_sq (E k α)).mul_left
      (1 / C_A)).congr_fun fun ξ ↦ congrArg ((1 / C_A) * ·) <|
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ by simp
  have hrhs : HasSum (fun ξ : Fin n → ℤ ↦ ∑ k, ∑ j, ∑ α, ∑ β,
        A k j α β * (inner ℂ ((E j β).coeff ξ) ((E k α).coeff ξ)).re)
      (∑ k, ∑ j, ∑ α, ∑ β, A k j α β * ⟪E j β, E k α⟫_ℝ) :=
    hasSum_sum fun k _ ↦ hasSum_sum fun j _ ↦ hasSum_sum fun α _ ↦ hasSum_sum fun β _ ↦
      ((lp.hasSum_inner (𝕜 := ℝ) (toBesselℓ2 (E j β)) (toBesselℓ2 (E k α))).congr_fun
        fun ξ ↦ by simp [toBesselℓ2_apply, RCLike.inner_apply]).mul_left (A k j α β)
  refine hasSum_le (fun ξ ↦ ?_) hlhs hrhs
  let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k α ↦ ((E k α).coeff ξ).re
  let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k α ↦ ((E k α).coeff ξ).im
  have hEsymm (k α : Fin n) : (E k α).coeff ξ = (E α k).coeff ξ := by
    rw [show E k α = E α k from symGrad_symm n 0 k α _]
  have hEtrace : ∑ k : Fin n, (E k k).coeff ξ = 0 := by
    have hsum : (∑ k : Fin n, (E k k).coeff ξ) =
        (2 * Real.pi : ℂ) * Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (v k).coeff ξ := by
      simp only [E, symGrad_coeff, sobolevCast_coeff, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, hdiv ξ, MulZeroClass.mul_zero]
  rw [show (∑ k, ∑ j, ∑ α, ∑ β, A k j α β * (inner ℂ ((E j β).coeff ξ) ((E k α).coeff ξ)).re) =
      (∑ k, ∑ j, ∑ α, ∑ β, A k j α β * X k α * X j β) +
        (∑ k, ∑ j, ∑ α, ∑ β, A k j α β * Y k α * Y j β) from by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, X, Y,
      Matrix.of_apply]
    ring,
    show (∑ k, ∑ α, ‖(E k α).coeff ξ‖ ^ 2) =
      (∑ k, ∑ α, X k α ^ 2) + (∑ k, ∑ α, Y k α ^ 2) from by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [X, Y, sq]]
  have hXsym : X.IsSymm := by ext k α; simp [X, hEsymm α k]
  have hYsym : Y.IsSymm := by ext k α; simp [Y, hEsymm α k]
  have hXtr : Matrix.trace X = 0 := by
    have := congrArg Complex.re hEtrace
    simpa [Matrix.trace, X] using this
  have hYtr : Matrix.trace Y = 0 := by
    have := congrArg Complex.im hEtrace
    simpa [Matrix.trace, Y] using this
  linarith [hEll.bound hXsym hXtr, hEll.bound hYsym hYtr]

/-- Specialization of `viscous_form_coercive` to elements of `DivFreeTorusSobolev n 1`. -/
theorem viscous_form_coercive_divFree {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hEll : IsRelaxedElliptic A C_A) (v : DivFreeTorusSobolev n 1) :
    (1 / C_A) * ∑ k : Fin n, ∑ α : Fin n,
        ‖symGrad n 0 k α (fun i ↦ sobolevCast (zero_add 1).symm (v.1 i : TorusSobolev n 1))‖ ^ 2 ≤
      ∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        A k j α β *
          ⟪symGrad n 0 j β (fun i ↦ sobolevCast (zero_add 1).symm (v.1 i : TorusSobolev n 1)),
            symGrad n 0 k α
              (fun i ↦ sobolevCast (zero_add 1).symm (v.1 i : TorusSobolev n 1))⟫_ℝ :=
  viscous_form_coercive hEll (fun i ↦ (v.1 i : TorusSobolev n 1)) (mem_divFreeSubmodule.1 v.2)

/-- Finite-mode spectral truncation keeping modes `ξ` with `∀ j, |ξ j| ≤ N` and lifting to
arbitrary Sobolev order `t : ℝ`. -/
@[expose] def truncModes {n : ℕ} {s t : ℝ} (N : ℕ) (u : TorusSobolev n s) : TorusSobolev n t where
  toBox := PeriodicBox.projLift (unitBox n) s t (2 * N) u.toBox
  conj_coeff ξ := by
    rw [PeriodicBox.projLift_coeff, PeriodicBox.projLift_coeff]
    have hmem : (-ξ ∈ PeriodicBox.modeBox n (2 * N)) ↔ (ξ ∈ PeriodicBox.modeBox n (2 * N)) := by
      simp only [PeriodicBox.mem_modeBox, Nat.mul_div_cancel_left _ two_pos, Pi.neg_apply, abs_neg]
    by_cases hξ : ξ ∈ PeriodicBox.modeBox n (2 * N)
    · have hneg : -ξ ∈ PeriodicBox.modeBox n (2 * N) := hmem.2 hξ
      rw [ite_eq_left hneg, ite_eq_left hξ]
      exact u.conj_coeff ξ
    · have hneg : -ξ ∉ PeriodicBox.modeBox n (2 * N) := fun h ↦ hξ (hmem.1 h)
      rw [ite_eq_right hneg, ite_eq_right hξ, star_zero]

theorem truncModes_def {n : ℕ} {s t : ℝ} (N : ℕ) (u : TorusSobolev n s) :
    (truncModes (t := t) N u).toBox = PeriodicBox.projLift (unitBox n) s t (2 * N) u.toBox := rfl

@[simp] theorem truncModes_coeff {n : ℕ} {s t : ℝ} (N : ℕ) (u : TorusSobolev n s)
    (ξ : Fin n → ℤ) :
    (truncModes (t := t) N u).coeff ξ =
      if ∀ j : Fin n, |ξ j| ≤ (N : ℤ) then u.coeff ξ else 0 := by
  rw [TorusSobolev.coeff_def, truncModes_def, PeriodicBox.projLift_coeff, TorusSobolev.toBox_coeff]
  have hiff : (ξ ∈ PeriodicBox.modeBox n (2 * N)) ↔ (∀ j : Fin n, |ξ j| ≤ (N : ℤ)) := by
    rw [PeriodicBox.mem_modeBox, Nat.mul_div_cancel_left _ two_pos]
  by_cases hξ : ξ ∈ PeriodicBox.modeBox n (2 * N)
  · have h2 : ∀ j : Fin n, |ξ j| ≤ (N : ℤ) := hiff.1 hξ
    rw [ite_eq_left hξ, ite_eq_left h2]
  · have h2 : ¬ ∀ j : Fin n, |ξ j| ≤ (N : ℤ) := fun h ↦ hξ (hiff.2 h)
    rw [ite_eq_right hξ, ite_eq_right h2]

/-- Every finite-mode truncation `truncModes N u` belongs to `IsSmoothPeriodic`. -/
theorem isSmoothPeriodic_truncModes {n : ℕ} {s t : ℝ} (N : ℕ) (u : TorusSobolev n s) :
    IsSmoothPeriodic (truncModes (t := t) N u) :=
  (isSmoothPeriodic_def _).2 fun r ↦
    ⟨truncModes (t := r) N u, funext fun ξ ↦ by simp only [truncModes_coeff]⟩

/-- Strong convergence `truncModes N u → u` as `N → ∞` in `TorusSobolev n s`. -/
theorem tendsto_truncModes {n : ℕ} {s : ℝ} (u : TorusSobolev n s) :
    Tendsto (fun N : ℕ ↦ (truncModes (t := s) N u)) atTop (𝓝 u) := by
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ le_trans ha (Nat.le_mul_of_pos_left a two_pos)⟩
  have hbox : Tendsto (fun N : ℕ ↦ (truncModes (t := s) N u).toBox) atTop (𝓝 u.toBox) :=
    ((PeriodicBox.tendsto_proj (unitBox n) s u.toBox).comp h2N).congr fun N ↦ by
      simp [truncModes_def, PeriodicBox.projLift_same]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hbox).const_mul (torusLowerConst s)⁻¹)
  rw [inv_mul_eq_div, le_div_iff₀' (torusLowerConst_pos s)]
  exact norm_le_norm_toBox (truncModes (t := s) N u - u)

end SobolevInequalities

end Papers.arxiv_2111_04170
