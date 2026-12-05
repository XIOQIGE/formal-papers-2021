module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2107_04149.RotationPiHalf

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Algebra.Algebra.Rat
import TauCeti.Analysis.Matrix.Normed

/-!
# Euler-Rodrigues Formula for All Angles via Fractional Powers

This module formalizes Definition 2.8, Theorem 2.9, Corollary 2.10, and Remark 2.11 of Bezerra
and Santos (*Euler-Rodrigues formula for three-dimensional rotation via fractional powers of
matrices*, `arXiv:2107.04149`):

- **Definition 2.8** (``): `rotAxisMatrix n θ := realMatrixRpow (rotPiHalfMatrix n)
  (2 * θ / Real.pi)` defines three-dimensional rotation by an arbitrary real angle $\theta \in
  \mathbb{R}$ about a unit axis $\hat{n} = (n_1, n_2, n_3) \in \mathbb{R}^3$.
- **Theorem 2.9** (``): `rotAxisMatrix_eq_rodrigues` proves $A(\hat{n}, \theta) =
  R(\hat{n}, \theta)$ for every $\theta \in \mathbb{R}$ by induction across intervals
  $[(k-1)\pi/2, k\pi/2]$ for $\theta \ge 0$, inversion/reflection onto $[-\pi/2, 0]$, and downward
  induction for $\theta \le 0$.
- **Corollary 2.10**: `rotAxisMatrix_zero`, `rotAxisMatrix_add`, `rotAxisMatrix_neg`,
  `uniformContinuous_rotAxisMatrix`, `hasDerivAt_rotAxisMatrix_zero`,
  `tendsto_rotAxisMatrix_generator`, and `rotAxisMatrix_eq_exp_crossProductMatrix` establish that
  $\{A(\hat{n}, \theta) : \theta \in \mathbb{R}\}$ is a uniformly continuous group on
  $\mathbb{R}^3$ with infinitesimal generator $G = [\hat{n}]_\times$.
- **Remark 2.11** (repaired on $(-\pi, \pi)$ + $\theta = 2\pi$ counterexample):
  `principalRealMatrixLog_rotAxisMatrix` and `realMatrixRpow_rotAxisMatrix` prove
  $\log A(\hat{n}, \theta) = \theta G$ and $A^\alpha(\hat{n}, \theta) = A(\hat{n}, \alpha\theta)$
  for $\theta \in (-\pi, \pi)$, while `remark2_11_two_pi_counterexample` exhibits the failure of
  the unrestricted remark at $\theta = 2\pi$.

## Source correspondence

- `main.tex` (`arXiv:2107.04149`):
  - Definition 2.8 (`main.tex:241-246`, ``): `rotAxisMatrix`, `rotAxisMatrix_def`.
  - Theorem 2.9 (`main.tex:251-298`, ``): `rotAxisMatrix_eq_rodrigues`.
  - Corollary 2.10 (`main.tex:300-326`): `rotAxisMatrix_eq_matrix`, `rotAxisMatrix_zero`,
    `rotAxisMatrix_add`, `rotAxisMatrix_neg`, `uniformContinuous_rotAxisMatrix`,
    `uniformContinuous_rotAxisMatrix_mulVec`, `hasDerivAt_rotAxisMatrix_zero`,
    `tendsto_rotAxisMatrix_generator`, `rotAxisMatrix_eq_exp_crossProductMatrix`.
  - Remark 2.11 (`main.tex:328-335`): `principalRealMatrixLog_rotAxisMatrix`,
    `realMatrixRpow_rotAxisMatrix`, `remark2_11_two_pi_counterexample`.

## Formalization Notes

- Remark 2.11 (`main.tex:328-335`) writes $\log A(\hat{n}, \theta) = \theta G$ for general
  $\theta$ without restricting $\theta$ to the principal branch interval $(-\pi, \pi)$. At
  $\theta = 2\pi$, $A(\hat{n}, 2\pi) = I$ has principal logarithm $0 \ne 2\pi G$
  (`remark2_11_two_pi_counterexample`); the sharp repaired identity holds for
  $\theta \in (-\pi, \pi)$ (`principalRealMatrixLog_rotAxisMatrix`).
-/

public section

open Filter Matrix MeasureTheory Metric NormedSpace PaperLib Set Topology

namespace Papers.arxiv_2107_04149

open scoped Matrix.Norms.Operator

/-! ### 1. Definition of rotation by $\theta \in \mathbb{R}$ via fractional powers (Definition 2.8)
-/

section DefinitionRotation

/-- Rotation by $\theta \in \mathbb{R}$ about the axis $\hat{n} = (n_1, n_2, n_3)$, defined as the
fractional power $A^{\frac{2\theta}{\pi}}(\hat{n}, \frac{\pi}{2})$ (`\eqref{eqrot}` of
`arXiv:2107.04149`). -/
@[expose] noncomputable def rotAxisMatrix (n : Fin 3 → ℝ) (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  realMatrixRpow (rotPiHalfMatrix n) (2 * θ / Real.pi)

/-- Definitional unfolding of `rotAxisMatrix`. -/
theorem rotAxisMatrix_def (n : Fin 3 → ℝ) (θ : ℝ) :
    rotAxisMatrix n θ = realMatrixRpow (rotPiHalfMatrix n) (2 * θ / Real.pi) :=
  rfl

end DefinitionRotation

/-! ### 2. Equivalence with the Euler-Rodrigues formula for all $\theta \in \mathbb{R}$
(Theorem 2.9) -/

section EulerRodriguesAllAngles

private lemma ofReal_map_mul (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma complexMatrixRpow_rotPiHalfMatrix_unit_interval {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    complexMatrixRpow ((rotPiHalfMatrix n).map Complex.ofReal) α =
      (rodriguesMatrix n (α * Real.pi / 2)).map Complex.ofReal := by
  have him_zero : (complexMatrixRpow ((rotPiHalfMatrix n).map Complex.ofReal) α).map Complex.im =
      0 := by
    rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
    · ext i j
      simp [Matrix.one_apply]; split_ifs <;> simp
    rcases eq_or_lt_of_le hα₁ with rfl | hα_lt1
    · rw [complexMatrixRpow_one (rotPiHalfMatrix_hasNoNonposRealEigenvalues hn).isUnit]
      ext i j
      simp
    · ext i j
      rw [Matrix.map_apply,
        balakrishnan_integral_entry (rotPiHalfMatrix_hasNoNonposRealEigenvalues hn)
          hα_pos hα_lt1 i j,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      have hcongr :
          (fun lam : ℝ ↦
            ((lam ^ (α - 1) : ℝ) : ℂ) *
              ((rotPiHalfMatrix n).map Complex.ofReal *
                ((lam : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
                  (rotPiHalfMatrix n).map Complex.ofReal)⁻¹) i j) =ᶠ[
            ae (volume.restrict (Set.Ioi (0 : ℝ)))]
          (fun lam : ℝ ↦
            ((lam ^ (α - 1) *
              (((rotPiHalfMatrix n * (lam • 1 + rotPiHalfMatrix n)⁻¹) i j)) : ℝ) : ℂ)) := by
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun lam hlam ↦ ?_
        have hlam_pos : 0 < lam := hlam
        have hunit_R : IsUnit (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) + rotPiHalfMatrix n) := by
          have hdet_ne : (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) + rotPiHalfMatrix n).det ≠ 0 := by
            have hn_sq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
              simpa [dotProduct, Fin.sum_univ_three, sq] using hn
            have hA : ∀ a b : Fin 3, rotPiHalfMatrix n a b =
                (Matrix.vecMulVec n n + TauCeti.crossProductMatrix ℝ n) a b := fun a b ↦ by
              rw [rotPiHalfMatrix_eq_vecMulVec_add_crossProductMatrix]
            have hdet_eq :
                (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) + rotPiHalfMatrix n).det =
                  (lam + 1) * (lam ^ 2 + 1) := by
              rw [Matrix.det_fin_three]
              simp only [Matrix.add_apply, Matrix.smul_apply, hA]
              simp [Matrix.vecMulVec_apply, TauCeti.crossProductMatrix_apply]
              linear_combination
                (lam ^ 2 + lam + n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 + 1) * hn_sq
            rw [hdet_eq]
            positivity
          exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet_ne)
        have hmap_inv :
            (((lam : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
              (rotPiHalfMatrix n).map Complex.ofReal)⁻¹) =
            ((lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) + rotPiHalfMatrix n)⁻¹).map Complex.ofReal := by
          obtain ⟨u, hu⟩ := hunit_R
          let u_C : (Matrix (Fin 3) (Fin 3) ℂ)ˣ :=
            { val := (u : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal
              inv := ((u⁻¹ : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ).map
                Complex.ofReal
              val_inv := by
                rw [← ofReal_map_mul, Units.mul_inv]
                ext a b; simp [Matrix.one_apply]; split_ifs <;> simp
              inv_val := by
                rw [← ofReal_map_mul, Units.inv_mul]
                ext a b; simp [Matrix.one_apply]; split_ifs <;> simp }
          have hu_C : ((lam : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
              (rotPiHalfMatrix n).map Complex.ofReal) = (u_C : Matrix (Fin 3) (Fin 3) ℂ) := by
            have hu' := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M.map Complex.ofReal) hu
            ext a b
            have hab := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M a b) hu'
            by_cases h : a = b <;> simpa [u_C, Matrix.one_apply, h] using hab.symm
          have hinv_u : ((lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) + rotPiHalfMatrix n)⁻¹) =
              ((u⁻¹ : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ) := by
            rw [← hu, Matrix.coe_units_inv]
          have hinv_uC : (((lam : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
              (rotPiHalfMatrix n).map Complex.ofReal)⁻¹) =
              ((u_C⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix (Fin 3) (Fin 3) ℂ) := by
            rw [hu_C, Matrix.coe_units_inv]
          rw [hinv_u, hinv_uC]
          rfl
        dsimp only
        rw [hmap_inv, ← ofReal_map_mul, Matrix.map_apply, ← Complex.ofReal_mul]
      have hofReal :
          (fun lam : ℝ ↦
            ((lam ^ (α - 1) *
              (((rotPiHalfMatrix n * (lam • 1 + rotPiHalfMatrix n)⁻¹) i j)) : ℝ) : ℂ)) =
          fun lam : ℝ ↦
            RCLike.ofReal (lam ^ (α - 1) *
              (((rotPiHalfMatrix n * (lam • 1 + rotPiHalfMatrix n)⁻¹) i j))) := rfl
      rw [integral_congr_ae hcongr, hofReal, integral_ofReal]
      simp [Matrix.zero_apply]
  have hre_eq : (complexMatrixRpow ((rotPiHalfMatrix n).map Complex.ofReal) α).map Complex.re =
      rodriguesMatrix n (α * Real.pi / 2) :=
    realMatrixRpow_rotPiHalfMatrix_eq_rodrigues hn hα₀ hα₁
  ext i j
  apply Complex.ext
  · have hre := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j) hre_eq
    simpa [Matrix.map_apply] using hre
  · have him := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j) him_zero
    simpa [Matrix.map_apply] using him

private lemma complexMatrixRpow_rotPiHalfMatrix_eq_rodrigues {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (θ : ℝ) :
    complexMatrixRpow ((rotPiHalfMatrix n).map Complex.ofReal) (2 * θ / Real.pi) =
      (rodriguesMatrix n θ).map Complex.ofReal := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hunit_A : IsUnit ((rotPiHalfMatrix n).map Complex.ofReal) :=
    (rotPiHalfMatrix_hasNoNonposRealEigenvalues hn).isUnit
  have hstep_pos : ∀ k : ℕ, ∀ φ : ℝ,
      (k : ℝ) * (Real.pi / 2) ≤ φ → φ ≤ ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) →
      complexMatrixRpow ((rotPiHalfMatrix n).map Complex.ofReal) (2 * φ / Real.pi) =
        (rodriguesMatrix n φ).map Complex.ofReal := by
    intro k
    induction k with
    | zero =>
        intro φ hlo hhi
        simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul] at hlo hhi
        have hα₀ : 0 ≤ 2 * φ / Real.pi := div_nonneg (mul_nonneg (by norm_num) hlo) hpi_pos.le
        have hα₁ : 2 * φ / Real.pi ≤ 1 := by
          rw [div_le_one hpi_pos]
          linarith
        have harg : (2 * φ / Real.pi) * Real.pi / 2 = φ := by field_simp [hpi_ne]
        simpa [harg] using complexMatrixRpow_rotPiHalfMatrix_unit_interval hn hα₀ hα₁
    | succ k ih =>
        intro φ hlo hhi
        have hlo' : (k : ℝ) * (Real.pi / 2) ≤ φ - Real.pi / 2 := by push_cast at hlo; linarith
        have hhi' : φ - Real.pi / 2 ≤ ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) := by
          push_cast at hhi ⊢; linarith
        have hexp_split : 2 * φ / Real.pi = (2 * (φ - Real.pi / 2) / Real.pi) + 1 := by
          field_simp [hpi_ne]; ring
        rw [hexp_split, complexMatrixRpow_add, ih (φ - Real.pi / 2) hlo' hhi',
          complexMatrixRpow_one hunit_A, ← rodriguesMatrix_pi_div_two n, ← ofReal_map_mul,
          ← rodriguesMatrix_add hn, sub_add_cancel]
  have hnonneg : ∀ φ : ℝ, 0 ≤ φ →
      complexMatrixRpow ((rotPiHalfMatrix n).map Complex.ofReal) (2 * φ / Real.pi) =
        (rodriguesMatrix n φ).map Complex.ofReal := by
    intro φ hφ
    set x : ℝ := 2 * φ / Real.pi
    have hx_nn : 0 ≤ x := div_nonneg (mul_nonneg (by norm_num) hφ) hpi_pos.le
    set k : ℕ := Nat.floor x
    have hk_le : (k : ℝ) ≤ x := Nat.floor_le hx_nn
    have hlt_k1 : x < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one x
    have hlo : (k : ℝ) * (Real.pi / 2) ≤ φ := by
      have : (k : ℝ) * Real.pi ≤ 2 * φ := (le_div_iff₀ hpi_pos).mp hk_le
      linarith
    have hhi : φ ≤ ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) := by
      have : 2 * φ ≤ ((k + 1 : ℕ) : ℝ) * Real.pi := (div_le_iff₀ hpi_pos).mp hlt_k1.le
      linarith
    exact hstep_pos k φ hlo hhi
  by_cases hθ : 0 ≤ θ
  · exact hnonneg θ hθ
  · push Not at hθ
    have hneg_pos : 0 ≤ -θ := by linarith
    have hexp_neg : 2 * θ / Real.pi = -(2 * (-θ) / Real.pi) := by ring
    rw [hexp_neg, complexMatrixRpow_neg, hnonneg (-θ) hneg_pos]
    have hprod_id : (rodriguesMatrix n (-θ)).map Complex.ofReal *
        (rodriguesMatrix n θ).map Complex.ofReal = 1 := by
      rw [← ofReal_map_mul, ← rodriguesMatrix_add hn, neg_add_cancel, rodriguesMatrix_zero]
      ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
    exact Matrix.inv_eq_right_inv hprod_id

/-- **Theorem 2.9** (`` of `arXiv:2107.04149`): for every unit axis
$\hat{n} = (n_1, n_2, n_3)$ and every angle $\theta \in \mathbb{R}$, the fractional-power rotation
matrix $A(\hat{n}, \theta) = A^{\frac{2\theta}{\pi}}(\hat{n}, \frac{\pi}{2})$ coincides with the
Euler-Rodrigues rotation matrix $R(\hat{n}, \theta)$. -/
theorem rotAxisMatrix_eq_rodrigues {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    rotAxisMatrix n θ = rodriguesMatrix n θ := by
  rw [rotAxisMatrix_def, realMatrixRpow_def, complexMatrixRpow_rotPiHalfMatrix_eq_rodrigues hn θ]
  ext i j
  simp

end EulerRodriguesAllAngles

/-! ### 3. Uniformly continuous rotation group & infinitesimal generator (Corollary 2.10) -/

section UniformlyContinuousGroup

/-- Explicit `3 × 3` matrix form of `rotAxisMatrix n θ` (`main.tex:304-306`). -/
theorem rotAxisMatrix_eq_matrix {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    rotAxisMatrix n θ =
      !![n 0 ^ 2 * (1 - Real.cos θ) + Real.cos θ,
         n 0 * n 1 * (1 - Real.cos θ) - n 2 * Real.sin θ,
         n 0 * n 2 * (1 - Real.cos θ) + n 1 * Real.sin θ;
         n 0 * n 1 * (1 - Real.cos θ) + n 2 * Real.sin θ,
         n 1 ^ 2 * (1 - Real.cos θ) + Real.cos θ,
         n 1 * n 2 * (1 - Real.cos θ) - n 0 * Real.sin θ;
         n 0 * n 2 * (1 - Real.cos θ) - n 1 * Real.sin θ,
         n 1 * n 2 * (1 - Real.cos θ) + n 0 * Real.sin θ,
         n 2 ^ 2 * (1 - Real.cos θ) + Real.cos θ] := by
  rw [rotAxisMatrix_eq_rodrigues hn, rodriguesMatrix_eq_matrix]

@[simp]
theorem rotAxisMatrix_zero (n : Fin 3 → ℝ) : rotAxisMatrix n 0 = 1 := by
  simp [rotAxisMatrix_def]

theorem rotAxisMatrix_add {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ₁ θ₂ : ℝ) :
    rotAxisMatrix n (θ₁ + θ₂) = rotAxisMatrix n θ₁ * rotAxisMatrix n θ₂ := by
  rw [rotAxisMatrix_eq_rodrigues hn, rotAxisMatrix_eq_rodrigues hn,
    rotAxisMatrix_eq_rodrigues hn, rodriguesMatrix_add hn]

theorem rotAxisMatrix_neg {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    rotAxisMatrix n (-θ) = (rotAxisMatrix n θ)⁻¹ := by
  rw [rotAxisMatrix_eq_rodrigues hn, rotAxisMatrix_eq_rodrigues hn, rodriguesMatrix_neg hn]

theorem rotAxisMatrix_mem_specialOrthogonalGroup {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    rotAxisMatrix n θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [rotAxisMatrix_eq_rodrigues hn]
  exact rodriguesMatrix_mem_specialOrthogonalGroup hn θ

/-- **Corollary 2.10** (uniform continuity, `main.tex:308`): for any unit axis `n`, the map
`θ ↦ rotAxisMatrix n θ` is uniformly continuous on `ℝ`. -/
theorem uniformContinuous_rotAxisMatrix {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    UniformContinuous (rotAxisMatrix n) := by
  have huc_const_mul : ∀ (c : ℝ) (f : ℝ → ℝ),
      UniformContinuous f → UniformContinuous (fun θ ↦ c * f θ) := fun c f hf ↦
    (uniformContinuous_const_smul c).comp hf
  have hcos : UniformContinuous Real.cos :=
    (lipschitzWith_of_nnNorm_deriv_le (C := 1) Real.differentiable_cos fun x ↦
      NNReal.coe_le_coe.mp (by
        simpa [Real.deriv_cos, Real.norm_eq_abs] using Real.abs_sin_le_one x)).uniformContinuous
  have hsin : UniformContinuous Real.sin :=
    (lipschitzWith_of_nnNorm_deriv_le (C := 1) Real.differentiable_sin fun x ↦
      NNReal.coe_le_coe.mp (by
        simpa [Real.deriv_sin, Real.norm_eq_abs] using Real.abs_cos_le_one x)).uniformContinuous
  have huc_entry : ∀ i j : Fin 3, UniformContinuous (fun θ : ℝ ↦ rotAxisMatrix n θ i j) := by
    intro i j
    have hfun : (fun θ : ℝ ↦ rotAxisMatrix n θ i j) =
        fun θ : ℝ ↦ (!![n 0 ^ 2 * (1 - Real.cos θ) + Real.cos θ,
           n 0 * n 1 * (1 - Real.cos θ) - n 2 * Real.sin θ,
           n 0 * n 2 * (1 - Real.cos θ) + n 1 * Real.sin θ;
           n 0 * n 1 * (1 - Real.cos θ) + n 2 * Real.sin θ,
           n 1 ^ 2 * (1 - Real.cos θ) + Real.cos θ,
           n 1 * n 2 * (1 - Real.cos θ) - n 0 * Real.sin θ;
           n 0 * n 2 * (1 - Real.cos θ) - n 1 * Real.sin θ,
           n 1 * n 2 * (1 - Real.cos θ) + n 0 * Real.sin θ,
           n 2 ^ 2 * (1 - Real.cos θ) + Real.cos θ] : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      ext θ
      rw [rotAxisMatrix_eq_matrix hn]
    rw [hfun]
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact (huc_const_mul _ _ (uniformContinuous_const.sub hcos)).add hcos
    · exact (huc_const_mul _ _ (uniformContinuous_const.sub hcos)).sub (huc_const_mul _ _ hsin)
    · exact (huc_const_mul _ _ (uniformContinuous_const.sub hcos)).add (huc_const_mul _ _ hsin)
    · exact (huc_const_mul _ _ (uniformContinuous_const.sub hcos)).add (huc_const_mul _ _ hsin)
    · exact (huc_const_mul _ _ (uniformContinuous_const.sub hcos)).add hcos
    · exact (huc_const_mul _ _ (uniformContinuous_const.sub hcos)).sub (huc_const_mul _ _ hsin)
    · exact (huc_const_mul _ _ (uniformContinuous_const.sub hcos)).sub (huc_const_mul _ _ hsin)
    · exact (huc_const_mul _ _ (uniformContinuous_const.sub hcos)).add (huc_const_mul _ _ hsin)
    · exact (huc_const_mul _ _ (uniformContinuous_const.sub hcos)).add hcos
  exact uniformContinuous_pi.mpr fun i ↦ uniformContinuous_pi.mpr fun j ↦ huc_entry i j

/-- **Corollary 2.10** (uniform continuity on `ℝ³`, `main.tex:308`): for every vector
`u : Fin 3 → ℝ`, `θ ↦ rotAxisMatrix n θ *ᵥ u` is uniformly continuous on `ℝ`. -/
theorem uniformContinuous_rotAxisMatrix_mulVec {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (u : Fin 3 → ℝ) :
    UniformContinuous (fun θ : ℝ ↦ rotAxisMatrix n θ *ᵥ u) := by
  rw [uniformContinuous_pi]
  intro i
  change UniformContinuous (fun θ : ℝ ↦ ∑ j : Fin 3, rotAxisMatrix n θ i j * u j)
  refine Finset.uniformContinuous_sum Finset.univ fun j _ ↦ ?_
  have hentry : UniformContinuous (fun θ : ℝ ↦ rotAxisMatrix n θ i j) :=
    (uniformContinuous_pi.mp ((uniformContinuous_pi.mp (uniformContinuous_rotAxisMatrix hn)) i)) j
  have h1 : UniformContinuous (fun θ ↦ u j * rotAxisMatrix n θ i j) :=
    (uniformContinuous_const_smul (u j)).comp hentry
  simpa [mul_comm] using h1

/-- Derivative of `θ ↦ rotAxisMatrix n θ` at any angle `θ : ℝ` is
`rotAxisMatrix n θ * TauCeti.crossProductMatrix ℝ n`. -/
theorem hasDerivAt_rotAxisMatrix {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    HasDerivAt (rotAxisMatrix n) (rotAxisMatrix n θ * TauCeti.crossProductMatrix ℝ n) θ := by
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  have hcos := Real.hasDerivAt_cos θ
  have hsin := Real.hasDerivAt_sin θ
  have hfun : (fun t : ℝ ↦ rotAxisMatrix n t i j) =
      fun t : ℝ ↦ (!![n 0 ^ 2 * (1 - Real.cos t) + Real.cos t,
         n 0 * n 1 * (1 - Real.cos t) - n 2 * Real.sin t,
         n 0 * n 2 * (1 - Real.cos t) + n 1 * Real.sin t;
         n 0 * n 1 * (1 - Real.cos t) + n 2 * Real.sin t,
         n 1 ^ 2 * (1 - Real.cos t) + Real.cos t,
         n 1 * n 2 * (1 - Real.cos t) - n 0 * Real.sin t;
         n 0 * n 2 * (1 - Real.cos t) - n 1 * Real.sin t,
         n 1 * n 2 * (1 - Real.cos t) + n 0 * Real.sin t,
         n 2 ^ 2 * (1 - Real.cos t) + Real.cos t] : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    ext t
    rw [rotAxisMatrix_eq_matrix hn]
  rw [hfun, rotAxisMatrix_eq_matrix hn]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · refine ((((hasDerivAt_const θ (1 : ℝ)).sub hcos).const_mul (n 0 ^ 2)).add hcos).congr_deriv ?_
    simp [TauCeti.crossProductMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination Real.sin θ * hn_sq
  · refine ((((hasDerivAt_const θ (1 : ℝ)).sub hcos).const_mul (n 0 * n 1)).sub
      (hsin.const_mul (n 2))).congr_deriv ?_
    simp [TauCeti.crossProductMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · refine ((((hasDerivAt_const θ (1 : ℝ)).sub hcos).const_mul (n 0 * n 2)).add
      (hsin.const_mul (n 1))).congr_deriv ?_
    simp [TauCeti.crossProductMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · refine ((((hasDerivAt_const θ (1 : ℝ)).sub hcos).const_mul (n 0 * n 1)).add
      (hsin.const_mul (n 2))).congr_deriv ?_
    simp [TauCeti.crossProductMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · refine ((((hasDerivAt_const θ (1 : ℝ)).sub hcos).const_mul (n 1 ^ 2)).add hcos).congr_deriv ?_
    simp [TauCeti.crossProductMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination Real.sin θ * hn_sq
  · refine ((((hasDerivAt_const θ (1 : ℝ)).sub hcos).const_mul (n 1 * n 2)).sub
      (hsin.const_mul (n 0))).congr_deriv ?_
    simp [TauCeti.crossProductMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · refine ((((hasDerivAt_const θ (1 : ℝ)).sub hcos).const_mul (n 0 * n 2)).sub
      (hsin.const_mul (n 1))).congr_deriv ?_
    simp [TauCeti.crossProductMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · refine ((((hasDerivAt_const θ (1 : ℝ)).sub hcos).const_mul (n 1 * n 2)).add
      (hsin.const_mul (n 0))).congr_deriv ?_
    simp [TauCeti.crossProductMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · refine ((((hasDerivAt_const θ (1 : ℝ)).sub hcos).const_mul (n 2 ^ 2)).add hcos).congr_deriv ?_
    simp [TauCeti.crossProductMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination Real.sin θ * hn_sq

/-- **Corollary 2.10** (`main.tex:308-313`): the derivative at `θ = 0` of the rotation group
`{A(n, θ) : θ ∈ ℝ}` is the skew-symmetric cross-product matrix `G = [n]ₓ`. -/
theorem hasDerivAt_rotAxisMatrix_zero {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    HasDerivAt (rotAxisMatrix n) (TauCeti.crossProductMatrix ℝ n) 0 := by
  simpa [rotAxisMatrix_zero] using hasDerivAt_rotAxisMatrix hn 0

/-- **Corollary 2.10** (`main.tex:319-324`): every `u ∈ ℝ³` lies in the domain of the
infinitesimal generator `G = [n]ₓ` with `lim_{θ → 0} θ⁻¹ (A(n, θ) u - u) = G u`. -/
theorem tendsto_rotAxisMatrix_generator {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (u : Fin 3 → ℝ) :
    Tendsto (fun θ : ℝ ↦ θ⁻¹ • (rotAxisMatrix n θ *ᵥ u - u)) (𝓝[≠] 0)
      (𝓝 (TauCeti.crossProductMatrix ℝ n *ᵥ u)) := by
  have hd0 := hasDerivAt_rotAxisMatrix_zero hn
  have hvec : HasDerivAt (fun θ : ℝ ↦ rotAxisMatrix n θ *ᵥ u)
      (TauCeti.crossProductMatrix ℝ n *ᵥ u) 0 := by
    rw [hasDerivAt_pi]
    intro i
    change HasDerivAt (fun θ : ℝ ↦ ∑ j : Fin 3, rotAxisMatrix n θ i j * u j)
      (∑ j : Fin 3, TauCeti.crossProductMatrix ℝ n i j * u j) 0
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hij := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hd0) i)) j
    exact hij.mul_const (u j)
  have hslope :
      Tendsto (fun θ : ℝ ↦ θ⁻¹ • ((rotAxisMatrix n θ *ᵥ u) - (rotAxisMatrix n 0 *ᵥ u)))
        (𝓝[≠] 0) (𝓝 (TauCeti.crossProductMatrix ℝ n *ᵥ u)) := by
    simpa [zero_add] using hvec.tendsto_slope_zero
  simpa [rotAxisMatrix_zero, Matrix.one_mulVec] using hslope

/-- Exponential representation `A(n, θ) = exp(θ [n]ₓ)` of the uniformly continuous rotation group
for all `θ : ℝ`. -/
theorem rotAxisMatrix_eq_exp_crossProductMatrix {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    rotAxisMatrix n θ = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n) := by
  set G : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ n
  have hcomm_G : ∀ t : ℝ, Commute G (rotAxisMatrix n t) := by
    intro t
    rw [rotAxisMatrix_eq_matrix hn]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, TauCeti.crossProductMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three] <;>
      ring
  let h : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s ↦ NormedSpace.exp (s • (-G)) * rotAxisMatrix n s
  have hh_const : ∀ s : ℝ, h s = h 0 := by
    intro s
    ext i j
    have hderiv : ∀ u : ℝ, HasDerivAt (fun r : ℝ ↦ h r i j) 0 u := by
      intro u
      have hE_left : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • (-G)))
          ((-G) * NormedSpace.exp (u • (-G))) u :=
        hasDerivAt_exp_smul_const' (-G) u
      have hE_entry : ∀ a b : Fin 3, HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • (-G)) a b)
          (((-G) * NormedSpace.exp (u • (-G))) a b) u := by
        intro a b
        let hproj : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
          { toFun := fun M ↦ M a b
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            cont := (continuous_apply b).comp (continuous_apply a) }
        exact hproj.hasFDerivAt.comp_hasDerivAt u hE_left
      have hR_entry : ∀ a b : Fin 3, HasDerivAt (fun r : ℝ ↦ rotAxisMatrix n r a b)
          ((rotAxisMatrix n u * G) a b) u := fun a b ↦
        (hasDerivAt_pi.mp ((hasDerivAt_pi.mp (hasDerivAt_rotAxisMatrix hn u)) a)) b
      have hprod : HasDerivAt (fun r : ℝ ↦ ∑ k : Fin 3,
          NormedSpace.exp (r • (-G)) i k * rotAxisMatrix n r k j)
          (∑ k : Fin 3, (((-G) * NormedSpace.exp (u • (-G))) i k * rotAxisMatrix n u k j +
            NormedSpace.exp (u • (-G)) i k * (rotAxisMatrix n u * G) k j)) u :=
        HasDerivAt.fun_sum fun k _ ↦ (hE_entry i k).mul (hR_entry k j)
      have hcomm_exp : Commute G (NormedSpace.exp (u • (-G))) :=
        ((Commute.refl G).neg_right.smul_right u).exp_right
      have hsum0 : (∑ k : Fin 3,
          (((-G) * NormedSpace.exp (u • (-G))) i k * rotAxisMatrix n u k j +
            NormedSpace.exp (u • (-G)) i k * (rotAxisMatrix n u * G) k j)) = 0 := by
        rw [Finset.sum_add_distrib]
        change (((-G) * NormedSpace.exp (u • (-G)) * rotAxisMatrix n u) +
          (NormedSpace.exp (u • (-G)) * (rotAxisMatrix n u * G))) i j = 0
        rw [← (hcomm_G u).eq, ← Matrix.mul_assoc (NormedSpace.exp (u • (-G))) G, ← hcomm_exp.eq,
          neg_mul, neg_mul, neg_add_cancel, Matrix.zero_apply]
      exact hprod.congr_deriv hsum0
    exact is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
      (fun u ↦ (hderiv u).deriv) s 0
  have hht := hh_const θ
  have hh0 : h 0 = 1 := by simp [h, NormedSpace.exp_zero, rotAxisMatrix_zero]
  rw [hh0] at hht
  dsimp only [h] at hht
  have hcomm_neg : Commute (θ • G) (θ • (-G)) :=
    ((Commute.refl G).neg_right.smul_left θ).smul_right θ
  have hcancel : NormedSpace.exp (θ • G) * NormedSpace.exp (θ • (-G)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm_neg, ← smul_add, add_neg_cancel, smul_zero,
      NormedSpace.exp_zero]
  calc rotAxisMatrix n θ = 1 * rotAxisMatrix n θ := (Matrix.one_mul _).symm
    _ = (NormedSpace.exp (θ • G) * NormedSpace.exp (θ • (-G))) * rotAxisMatrix n θ := by
          rw [hcancel]
    _ = NormedSpace.exp (θ • G) * (NormedSpace.exp (θ • (-G)) * rotAxisMatrix n θ) :=
          Matrix.mul_assoc _ _ _
    _ = NormedSpace.exp (θ • G) := by rw [hht, Matrix.mul_one]

end UniformlyContinuousGroup

/-! ### 4. Principal logarithm on $(-\pi, \pi)$ and $2\pi$ counterexample (Remark 2.11) -/

section PrincipalLogarithmRemark

private lemma smul_crossProductMatrix_eigenvalue_im_lt_pi {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {θ : ℝ} (hθ_lo : -Real.pi < θ) (hθ_hi : θ < Real.pi) :
    ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toLinAlgEquiv' ((θ • TauCeti.crossProductMatrix ℝ n).map Complex.ofReal) :
        Module.End ℂ (Fin 3 → ℂ)) μ →
      -Real.pi < μ.im ∧ μ.im ≤ Real.pi := by
  intro μ hμ
  obtain ⟨v, hv_eig, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hμ
  rw [Module.End.mem_eigenspace_iff] at hv_eig
  set X_C : Matrix (Fin 3) (Fin 3) ℂ := (θ • TauCeti.crossProductMatrix ℝ n).map Complex.ofReal
  have hXv : X_C *ᵥ v = μ • v := hv_eig
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  have hpoly_R : (θ • TauCeti.crossProductMatrix ℝ n) *
      ((θ • TauCeti.crossProductMatrix ℝ n) ^ 2 +
        (θ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [TauCeti.crossProductMatrix_apply, sq, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_three]; ring
    · simp [TauCeti.crossProductMatrix_apply, sq, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_three]
      linear_combination (θ ^ 3 * n 2) * hn_sq
    · simp [TauCeti.crossProductMatrix_apply, sq, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_three]
      linear_combination -(θ ^ 3 * n 1) * hn_sq
    · simp [TauCeti.crossProductMatrix_apply, sq, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_three]
      linear_combination -(θ ^ 3 * n 2) * hn_sq
    · simp [TauCeti.crossProductMatrix_apply, sq, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_three]; ring
    · simp [TauCeti.crossProductMatrix_apply, sq, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_three]
      linear_combination (θ ^ 3 * n 0) * hn_sq
    · simp [TauCeti.crossProductMatrix_apply, sq, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_three]
      linear_combination (θ ^ 3 * n 1) * hn_sq
    · simp [TauCeti.crossProductMatrix_apply, sq, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_three]
      linear_combination -(θ ^ 3 * n 0) * hn_sq
    · simp [TauCeti.crossProductMatrix_apply, sq, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_three]; ring
  have hpoly_C : X_C * (X_C ^ 2 + ((θ : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 0 := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j) hpoly_R
    have hij_C := congrArg Complex.ofReal hij
    simp only [Matrix.map_apply, X_C, sq, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, Fin.sum_univ_three] at hij_C ⊢
    push_cast at hij_C ⊢
    simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] at hij_C ⊢
    exact hij_C
  have hX2v : (X_C ^ 2) *ᵥ v = (μ ^ 2) • v := by
    rw [sq, ← Matrix.mulVec_mulVec, hXv, Matrix.mulVec_smul, hXv, smul_smul, sq]
  have hvec0 : (μ * (μ ^ 2 + (θ : ℂ) ^ 2)) • v = 0 := by
    have h1 : (X_C * (X_C ^ 2 + ((θ : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) *ᵥ v = 0 := by
      rw [hpoly_C, Matrix.zero_mulVec]
    rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hX2v,
      ← add_smul, Matrix.mulVec_smul, hXv, smul_smul, mul_comm] at h1
    exact h1
  have hroot : μ * (μ ^ 2 + (θ : ℂ) ^ 2) = 0 :=
    (smul_eq_zero.mp hvec0).resolve_right hv_ne
  rcases mul_eq_zero.mp hroot with rfl | hquad
  · simp [Real.pi_pos, Real.pi_pos.le]
  · have hsq : μ ^ 2 = ((Complex.I * (θ : ℂ)) ^ 2) := by
      rw [mul_pow, Complex.I_sq]
      linear_combination hquad
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;>
      simp [hθ_lo, hθ_hi, hθ_hi.le, show -θ ≤ Real.pi by linarith]

/-- **Remark 2.11** (repaired principal logarithm on `(-π, π)`, `main.tex:328-335`): for any unit
axis `n` and angle `θ ∈ (-π, π)`, the principal real matrix logarithm of `A(n, θ)` is
`θ • [n]ₓ`. -/
theorem principalRealMatrixLog_rotAxisMatrix {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {θ : ℝ} (hθ_lo : -Real.pi < θ) (hθ_hi : θ < Real.pi) :
    LieAlgebra.principalRealMatrixLog (rotAxisMatrix n θ) =
      θ • TauCeti.crossProductMatrix ℝ n := by
  rw [rotAxisMatrix_eq_exp_crossProductMatrix hn]
  exact LieAlgebra.principalRealMatrixLog_exp_of_eigenvalue_im
    (smul_crossProductMatrix_eigenvalue_im_lt_pi hn hθ_lo hθ_hi)

/-- **Remark 2.11** (fractional power semigroup on `(-π, π)`): for `θ ∈ (-π, π)` and any
`α : ℝ`, `A^α(n, θ) = A(n, α θ)`. -/
theorem realMatrixRpow_rotAxisMatrix {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {θ : ℝ} (hθ_lo : -Real.pi < θ) (hθ_hi : θ < Real.pi) (α : ℝ) :
    realMatrixRpow (rotAxisMatrix n θ) α = rotAxisMatrix n (α * θ) := by
  have hexp_C : ((rotAxisMatrix n θ).map Complex.ofReal) =
      NormedSpace.exp ((θ • TauCeti.crossProductMatrix ℝ n).map Complex.ofReal) := by
    rw [rotAxisMatrix_eq_exp_crossProductMatrix hn]
    let φ : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ :=
      { toFun := fun M ↦ M.map Complex.ofReal
        map_one' := by ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
        map_mul' := fun M N ↦ ofReal_map_mul M N
        map_zero' := by ext i j; simp
        map_add' := fun M N ↦ by ext i j; simp }
    have hcont : Continuous φ := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      change Continuous fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (M i j : ℂ)
      fun_prop
    exact NormedSpace.map_exp φ hcont (θ • TauCeti.crossProductMatrix ℝ n)
  have hlog_C : LieAlgebra.principalMatrixLog ((rotAxisMatrix n θ).map Complex.ofReal) =
      (θ • TauCeti.crossProductMatrix ℝ n).map Complex.ofReal := by
    rw [hexp_C]
    exact LieAlgebra.principalMatrixLog_exp_of_eigenvalue_im
      (smul_crossProductMatrix_eigenvalue_im_lt_pi hn hθ_lo hθ_hi)
  have hexp_α :
      NormedSpace.exp ((α : ℂ) • ((θ • TauCeti.crossProductMatrix ℝ n).map Complex.ofReal)) =
      (NormedSpace.exp ((α * θ) • TauCeti.crossProductMatrix ℝ n)).map Complex.ofReal := by
    let φ : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ :=
      { toFun := fun M ↦ M.map Complex.ofReal
        map_one' := by ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
        map_mul' := fun M N ↦ ofReal_map_mul M N
        map_zero' := by ext i j; simp
        map_add' := fun M N ↦ by ext i j; simp }
    have hcont : Continuous φ := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      change Continuous fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (M i j : ℂ)
      fun_prop
    have harg : φ ((α * θ) • TauCeti.crossProductMatrix ℝ n) =
        (α : ℂ) • ((θ • TauCeti.crossProductMatrix ℝ n).map Complex.ofReal) := by
      ext i j
      simp [φ, mul_assoc]
    rw [← harg]
    exact (NormedSpace.map_exp φ hcont ((α * θ) • TauCeti.crossProductMatrix ℝ n)).symm
  rw [realMatrixRpow_def, complexMatrixRpow_def, hlog_C, hexp_α,
    rotAxisMatrix_eq_exp_crossProductMatrix hn]
  ext i j
  simp

/-- **Counterexample to unrestricted Remark 2.11 (`main.tex:328-335`)**: for the unit axis
`n = (0, 0, 1)` and `θ = 2π`, `A(n, 2π) = 1` so `principalRealMatrixLog (A(n, 2π)) = 0`, whereas
`(2π) • [n]ₓ ≠ 0`. -/
theorem remark2_11_two_pi_counterexample :
    let n : Fin 3 → ℝ := ![0, 0, 1]
    n ⬝ᵥ n = 1 ∧
    rotAxisMatrix n (2 * Real.pi) = 1 ∧
    LieAlgebra.principalRealMatrixLog (rotAxisMatrix n (2 * Real.pi)) = 0 ∧
    LieAlgebra.principalRealMatrixLog (rotAxisMatrix n (2 * Real.pi)) ≠
      (2 * Real.pi) • TauCeti.crossProductMatrix ℝ n := by
  intro n
  have hn : n ⬝ᵥ n = 1 := by
    simp [n, dotProduct, Fin.sum_univ_three]
  have hrot : rotAxisMatrix n (2 * Real.pi) = 1 := by
    rw [rotAxisMatrix_eq_matrix hn]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [n]
  have hlog : LieAlgebra.principalRealMatrixLog (rotAxisMatrix n (2 * Real.pi)) = 0 := by
    rw [hrot, LieAlgebra.principalRealMatrixLog_one]
  refine ⟨hn, hrot, hlog, ?_⟩
  rw [hlog]
  intro heq
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) heq
  simp [n, TauCeti.crossProductMatrix_apply, Real.pi_ne_zero] at h01

end PrincipalLogarithmRemark

end Papers.arxiv_2107_04149
