module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06434.LagrangeStiffness

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Spectral Order-Zero Analysis of $\mathbf{f}_{\mathbb{Q}_r}$ (`\label{thm:order_zero}`) and $r = 2$

Formalization of Theorem 5.1 (`\label{thm:order_zero}`, Section 5.1) for all polynomial degrees
$r \ge 1$, the closed-form quadratic ($r = 2$) stiffness symbol $\mathbf{f}_{\mathbb{Q}_2}$
(Section 5.5), and the concrete $n = 2, r = 2$ 1D Jacobian scaling witness of Bolten, Donatelli,
Ferrari, and Furci (`arXiv:2101.06434v2`), under standard Lean axioms.

## Main declarations

* `dotProduct_lagrangeStiffnessSymbol_mulVec`, `posSemidef_lagrangeStiffnessSymbol`,
  `lagrangeStiffnessSymbol_zero_mulVec_one`, `ker_lagrangeStiffnessSymbol_zero`,
  `posDef_lagrangeStiffnessSymbol_of_ne_two_pi_int_mul`,
  `posDef_blockToeplitz_lagrangeStiffnessSymbol`: polynomial integral quadratic-form identity,
  kernel at $\theta = 0$, and strict positivity for $\theta \notin 2\pi\mathbb{Z}$.
* `lagrangeSymbolEigenvalue`, `exists_lagrangeSymbolEigenvalue_zero_bounds`,
  `exists_lagrangeSymbolEigenvalue_pos_bounds`, `lagrangeStiffnessSymbol_order_zero`: complete proof
  of `\label{thm:order_zero}` for all $r \ge 1$.
* `refElemStiffness_two`, `lagrangeStiffnessSymbol_two`, `exists_femStiffness_scaling_discrepancy`:
  explicit $r = 2$ symbol $\mathbf{f}_{\mathbb{Q}_2}(\theta)$ and 1D scaling witness.

## Source correspondence

`file.tex` (`arXiv:2101.06434v2`):
* `\label{thm:order_zero}` (lines 1341–1374): `lagrangeStiffnessSymbol_zero_mulVec_one`,
  `exists_lagrangeSymbolEigenvalue_zero_bounds`, `exists_lagrangeSymbolEigenvalue_pos_bounds`,
  `lagrangeStiffnessSymbol_order_zero`.
* Section 5.5 (lines 1759–1780): `lagrangeStiffnessSymbol_two`,
  `lagrangeStiffnessSymbol_two_zero_mulVec_one`.

## Formalization notes

* On lines 1340 and 1343 of `arXiv:2101.06434v2`, the normalized 1D stiffness sequence associated
  with $[T_n(\mathbf{f}_{\mathbb{Q}_r})]_-$ is written $\{n K_n^{(r)}\}_n$. In 1D ($d = 1$), the
  element Jacobian $dx = n^{-1}\,dt$ and derivative scaling $d/dx = n\,d/dt$ make $K_n^{(r)}$ scale
  like $n$, so $n^{-1} K_n^{(r)} = [T_n(\mathbf{f}_{\mathbb{Q}_r})]_-$
  (`exists_femStiffness_scaling_discrepancy`).
-/

public section

open scoped BigOperators ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2101_06434

open Matrix

/-! ### 1. Polynomial Quadratic Form and Spectral Order-Zero Analysis (`\label{thm:order_zero}`) -/

section SpectralOrderZero

/-- Quasi-periodic local nodal vector $w \in \mathbb{C}^{r + 1}$ extending $v \in \mathbb{C}^r$ by
$w_0 = e^{i\theta} v_{r - 1}$ and $w_{\alpha + 1} = v_\alpha$. -/
noncomputable def lagrangeSymbolVecExt {r : ℕ} [NeZero r] (θ : ℝ) (v : Fin r → ℂ) :
    Fin (r + 1) → ℂ :=
  Fin.cases (Complex.exp (Complex.I * (θ : ℂ)) * v ⟨r - 1, Nat.sub_lt (NeZero.pos r) one_pos⟩) v
/-- Unfolded definition of `lagrangeSymbolVecExt`. -/
theorem lagrangeSymbolVecExt_def {r : ℕ} [NeZero r] (θ : ℝ) (v : Fin r → ℂ) :
    lagrangeSymbolVecExt θ v = Fin.cases
      (Complex.exp (Complex.I * (θ : ℂ)) * v ⟨r - 1, Nat.sub_lt (NeZero.pos r) one_pos⟩) v := by
  rfl
/-- Value of `lagrangeSymbolVecExt` at node `0`. -/
@[simp] theorem lagrangeSymbolVecExt_zero {r : ℕ} [NeZero r] (θ : ℝ) (v : Fin r → ℂ) :
    lagrangeSymbolVecExt θ v 0 =
      Complex.exp (Complex.I * (θ : ℂ)) * v ⟨r - 1, Nat.sub_lt (NeZero.pos r) one_pos⟩ := by
  simp [lagrangeSymbolVecExt]
/-- Value of `lagrangeSymbolVecExt` at node `α.succ`. -/
@[simp] theorem lagrangeSymbolVecExt_succ {r : ℕ} [NeZero r] (θ : ℝ) (v : Fin r → ℂ) (α : Fin r) :
    lagrangeSymbolVecExt θ v α.succ = v α := by simp [lagrangeSymbolVecExt]

/-- Exact reference-element polynomial integral representation of the Hermitian quadratic form
$\overline{v}^T (\mathbf{f}_{\mathbb{Q}_r}(\theta) v)$ for every $r \ge 1$. -/
theorem dotProduct_lagrangeStiffnessSymbol_mulVec (r : ℕ) [NeZero r] (θ : ℝ) (v : Fin r → ℂ) :
    star v ⬝ᵥ (lagrangeStiffnessSymbol r θ *ᵥ v) =
      ((∫ t in (0 : ℝ)..1, ‖∑ k : Fin (r + 1), lagrangeSymbolVecExt θ v k *
        (((refLagrangePoly r k).derivative.eval t : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  let w := lagrangeSymbolVecExt θ v
  let ρ : Fin r := ⟨r - 1, Nat.sub_lt (NeZero.pos r) one_pos⟩
  have hρ_iff : ∀ α : Fin r, α.val + 1 = r ↔ α = ρ := fun α ↦
    ⟨fun h ↦ Fin.ext (by dsimp [ρ]; omega),
      fun h ↦ by subst h; dsimp [ρ]; exact Nat.sub_add_cancel (NeZero.pos r)⟩
  have hint_pair : ∀ k l : Fin (r + 1), IntervalIntegrable
      (fun t : ℝ ↦ star (w k) * w l * (((refLagrangePoly r k).derivative.eval t *
        (refLagrangePoly r l).derivative.eval t : ℝ) : ℂ)) MeasureTheory.volume 0 1 := fun k l ↦
    ((Complex.continuous_ofReal.comp
      (((refLagrangePoly r k).derivative.continuous).mul
        (refLagrangePoly r l).derivative.continuous)).const_mul _).intervalIntegrable 0 1
  have hpt : ∀ t : ℝ, ((‖∑ k : Fin (r + 1), w k *
        (((refLagrangePoly r k).derivative.eval t : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ k : Fin (r + 1), ∑ l : Fin (r + 1), star (w k) * w l *
        (((refLagrangePoly r k).derivative.eval t *
          (refLagrangePoly r l).derivative.eval t : ℝ) : ℂ) := fun t ↦ by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm, ← Complex.star_def, star_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_congr fun t _ ↦ hpt t,
    intervalIntegral.integral_finsetSum fun k _ ↦ by
      rw [show (fun t ↦ ∑ l, star (w k) * w l *
          (((refLagrangePoly r k).derivative.eval t *
            (refLagrangePoly r l).derivative.eval t : ℝ) : ℂ)) =
        ∑ l, fun t ↦ star (w k) * w l *
          (((refLagrangePoly r k).derivative.eval t *
            (refLagrangePoly r l).derivative.eval t : ℝ) : ℂ) by funext t; simp]
      exact IntervalIntegrable.sum _ fun l _ ↦ hint_pair k l]
  have hsum_ref : ∀ k : Fin (r + 1), (∫ t in (0 : ℝ)..1, ∑ l : Fin (r + 1), star (w k) * w l *
        (((refLagrangePoly r k).derivative.eval t *
          (refLagrangePoly r l).derivative.eval t : ℝ) : ℂ)) =
      ∑ l : Fin (r + 1), star (w k) * w l * (refElemStiffness r k l : ℂ) := fun k ↦ by
    rw [intervalIntegral.integral_finsetSum fun l _ ↦ hint_pair k l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      refElemStiffness_apply]
  simp_rw [hsum_ref]
  rw [Fin.sum_univ_succ]; simp_rw [Fin.sum_univ_succ]
  have hw0 : w 0 = Complex.exp (Complex.I * (θ : ℂ)) * v ρ := lagrangeSymbolVecExt_zero θ v
  have hws : ∀ α : Fin r, w α.succ = v α := lagrangeSymbolVecExt_succ θ v
  have hstar_exp : star (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (-Complex.I * (θ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  have hexp_norm : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  simp only [hw0, hws, star_mul, hstar_exp]
  have hlhs : star v ⬝ᵥ (lagrangeStiffnessSymbol r θ *ᵥ v) =
      (∑ α : Fin r, ∑ β : Fin r, star (v α) * v β * (refElemStiffness r α.succ β.succ : ℂ)) +
      star (v ρ) * v ρ * (refElemStiffness r 0 0 : ℂ) +
      (∑ α : Fin r, star (v α) * (Complex.exp (Complex.I * (θ : ℂ)) * v ρ) *
        (refElemStiffness r α.succ 0 : ℂ)) +
      (∑ β : Fin r, star (v ρ) * Complex.exp (-Complex.I * (θ : ℂ)) * v β *
        (refElemStiffness r 0 β.succ : ℂ)) := by
    simp only [mulVec, dotProduct, Pi.star_apply, lagrangeStiffnessSymbol_apply,
      lagrangeStiffnessA0_apply, lagrangeStiffnessA1_apply, transpose_apply, hρ_iff, Finset.mul_sum]
    have hsplit : ∀ α β : Fin r, star (v α) * ((
          ((refElemStiffness r α.succ β.succ +
            if α = ρ ∧ β = ρ then refElemStiffness r 0 0 else 0 : ℝ) : ℂ) +
          Complex.exp (Complex.I * (θ : ℂ)) *
            (if β = ρ then (refElemStiffness r α.succ 0 : ℂ) else 0) +
          Complex.exp (-Complex.I * (θ : ℂ)) *
            (if α = ρ then (refElemStiffness r β.succ 0 : ℂ) else 0)) * v β) =
        star (v α) * v β * (refElemStiffness r α.succ β.succ : ℂ) +
        (if α = ρ ∧ β = ρ then star (v ρ) * v ρ * (refElemStiffness r 0 0 : ℂ) else 0) +
        (if β = ρ then star (v α) * (Complex.exp (Complex.I * (θ : ℂ)) * v ρ) *
          (refElemStiffness r α.succ 0 : ℂ) else 0) +
        (if α = ρ then star (v ρ) * Complex.exp (-Complex.I * (θ : ℂ)) * v β *
          (refElemStiffness r 0 β.succ : ℂ) else 0) := fun α β ↦ by
      rw [← (isSymm_refElemStiffness r).apply 0 β.succ]
      by_cases hα : α = ρ <;> by_cases hβ : β = ρ <;>
        simp [hα, hβ, Complex.ofReal_add] <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hs2 : (∑ α : Fin r, ∑ β : Fin r,
          if α = ρ ∧ β = ρ then star (v ρ) * v ρ * (refElemStiffness r 0 0 : ℂ) else 0) =
        star (v ρ) * v ρ * (refElemStiffness r 0 0 : ℂ) := by
      rw [Finset.sum_eq_single ρ]
      · rw [Finset.sum_eq_single ρ]
        · simp
        · intro β _ hβ; simp [hβ]
        · intro habs; exact absurd (Finset.mem_univ ρ) habs
      · intro α _ hα; exact Finset.sum_eq_zero fun β _ ↦ by simp [hα]
      · intro habs; exact absurd (Finset.mem_univ ρ) habs
    have hs3 : (∑ α : Fin r, ∑ β : Fin r,
          if β = ρ then star (v α) * (Complex.exp (Complex.I * (θ : ℂ)) * v ρ) *
            (refElemStiffness r α.succ 0 : ℂ) else 0) =
        ∑ α : Fin r, star (v α) * (Complex.exp (Complex.I * (θ : ℂ)) * v ρ) *
          (refElemStiffness r α.succ 0 : ℂ) :=
      Finset.sum_congr rfl fun α _ ↦ by
        rw [Finset.sum_eq_single ρ]
        · simp
        · intro β _ hβ; simp [hβ]
        · intro habs; exact absurd (Finset.mem_univ ρ) habs
    have hs4 : (∑ α : Fin r, ∑ β : Fin r,
          if α = ρ then star (v ρ) * Complex.exp (-Complex.I * (θ : ℂ)) * v β *
            (refElemStiffness r 0 β.succ : ℂ) else 0) =
        ∑ β : Fin r, star (v ρ) * Complex.exp (-Complex.I * (θ : ℂ)) * v β *
          (refElemStiffness r 0 β.succ : ℂ) := by
      rw [Finset.sum_eq_single ρ]
      · simp
      · intro α _ hα; exact Finset.sum_eq_zero fun β _ ↦ by simp [hα]
      · intro habs; exact absurd (Finset.mem_univ ρ) habs
    rw [hs2, hs3, hs4]
  rw [hlhs, Finset.sum_add_distrib]
  linear_combination -(star (v ρ) * v ρ * (refElemStiffness r 0 0 : ℂ) * hexp_norm)

/-- Pointwise positive semidefiniteness of `lagrangeStiffnessSymbol r θ`. -/
theorem posSemidef_lagrangeStiffnessSymbol (r : ℕ) (θ : ℝ) :
    (lagrangeStiffnessSymbol r θ).PosSemidef := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_lagrangeStiffnessSymbol 0 θ)
      fun v ↦ by simp [Subsingleton.elim v 0]
  · have : NeZero r := ⟨hr⟩
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_lagrangeStiffnessSymbol r θ)
      fun v ↦ ?_
    rw [dotProduct_lagrangeStiffnessSymbol_mulVec r θ v]
    exact RCLike.nonneg_iff.mpr
      ⟨intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _, by simp⟩

private lemma norm_sq_vecExt_sub_le_quad (r : ℕ) [NeZero r] (θ : ℝ) (v : Fin r → ℂ)
    {m₁ m₂ : Fin (r + 1)} (hm : m₁ ≤ m₂) :
    ‖lagrangeSymbolVecExt θ v m₂ - lagrangeSymbolVecExt θ v m₁‖ ^ 2 ≤
      (star v ⬝ᵥ (lagrangeStiffnessSymbol r θ *ᵥ v)).re := by
  let w := lagrangeSymbolVecExt θ v
  let pR : Polynomial ℝ := ∑ k : Fin (r + 1), Polynomial.C (w k).re * refLagrangePoly r k
  let pI : Polynomial ℝ := ∑ k : Fin (r + 1), Polynomial.C (w k).im * refLagrangePoly r k
  have hpR_eval : ∀ m : Fin (r + 1), pR.eval ((m.val : ℝ) / (r : ℝ)) = (w m).re := fun m ↦ by
    simp only [pR, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      refLagrangePoly_eval_node]
    rw [Finset.sum_eq_single m]; · simp
    · intro k _ hk; simp [hk]
    · intro habs; exact absurd (Finset.mem_univ m) habs
  have hpI_eval : ∀ m : Fin (r + 1), pI.eval ((m.val : ℝ) / (r : ℝ)) = (w m).im := fun m ↦ by
    simp only [pI, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      refLagrangePoly_eval_node]
    rw [Finset.sum_eq_single m]; · simp
    · intro k _ hk; simp [hk]
    · intro habs; exact absurd (Finset.mem_univ m) habs
  have hnorm_pt : ∀ t : ℝ, (pR.derivative.eval t) ^ 2 + (pI.derivative.eval t) ^ 2 =
      ‖∑ k : Fin (r + 1), w k * (((refLagrangePoly r k).derivative.eval t : ℝ) : ℂ)‖ ^ 2 :=
    fun t ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (∑ k : Fin (r + 1), w k *
            (((refLagrangePoly r k).derivative.eval t : ℝ) : ℂ)).re = pR.derivative.eval t := by
        simp [pR, Polynomial.eval_finsetSum]
      have him : (∑ k : Fin (r + 1), w k *
            (((refLagrangePoly r k).derivative.eval t : ℝ) : ℂ)).im = pI.derivative.eval t := by
        simp [pI, Polynomial.eval_finsetSum]
      rw [hre, him]; ring
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  have ha : 0 ≤ (m₁.val : ℝ) / (r : ℝ) := by positivity
  have hab : (m₁.val : ℝ) / (r : ℝ) ≤ (m₂.val : ℝ) / (r : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) hr_pos.le
  have hb : (m₂.val : ℝ) / (r : ℝ) ≤ 1 :=
    (div_le_one hr_pos).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp m₂.isLt))
  have hR := sq_eval_sub_le_integral_deriv_sq pR ha hab hb
  have hI := sq_eval_sub_le_integral_deriv_sq pI ha hab hb
  rw [hpR_eval m₂, hpR_eval m₁] at hR
  rw [hpI_eval m₂, hpI_eval m₁] at hI
  have hint_sum : (∫ t in (0 : ℝ)..1, (pR.derivative.eval t) ^ 2) +
      (∫ t in (0 : ℝ)..1, (pI.derivative.eval t) ^ 2) =
      ∫ t in (0 : ℝ)..1, ‖∑ k : Fin (r + 1), w k *
        (((refLagrangePoly r k).derivative.eval t : ℝ) : ℂ)‖ ^ 2 := by
    rw [← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t : ℝ ↦ (pR.derivative.eval t) ^ 2).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦ (pI.derivative.eval t) ^ 2).intervalIntegrable 0 1)]
    exact intervalIntegral.integral_congr fun t _ ↦ hnorm_pt t
  rw [dotProduct_lagrangeStiffnessSymbol_mulVec r θ v, Complex.ofReal_re, ← hint_sum,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  nlinarith

private lemma norm_sq_one_sub_exp_I (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = 2 - 2 * Real.cos θ := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
    Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Quadratic form of `lagrangeStiffnessSymbol r θ` evaluated at the all-ones vector
$e_r = (1, \dots, 1)^T$: $\overline{e_r}^T \mathbf{f}_{\mathbb{Q}_r}(\theta) e_r =
E_{0, 0}^{(r)} (2 - 2 \cos\theta)$. -/
theorem dotProduct_lagrangeStiffnessSymbol_mulVec_one (r : ℕ) [NeZero r] (θ : ℝ) :
    star (fun _ : Fin r ↦ (1 : ℂ)) ⬝ᵥ
        (lagrangeStiffnessSymbol r θ *ᵥ (fun _ : Fin r ↦ (1 : ℂ))) =
      ((refElemStiffness r 0 0 * (2 - 2 * Real.cos θ) : ℝ) : ℂ) := by
  rw [dotProduct_lagrangeStiffnessSymbol_mulVec r θ (fun _ ↦ 1)]
  congr 1
  have hsum_deriv : ∑ k : Fin (r + 1), (refLagrangePoly r k).derivative = 0 := by
    rw [← Polynomial.derivative_sum, sum_refLagrangePoly, Polynomial.derivative_one]
  have hpt : ∀ t : ℝ, (∑ k : Fin (r + 1), lagrangeSymbolVecExt θ (fun _ ↦ 1) k *
        (((refLagrangePoly r k).derivative.eval t : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * (θ : ℂ)) - 1) *
        (((refLagrangePoly r 0).derivative.eval t : ℝ) : ℂ) := fun t ↦ by
    have h0 : ∑ k : Fin (r + 1), (((refLagrangePoly r k).derivative.eval t : ℝ) : ℂ) = 0 := by
      have := congrArg (Polynomial.eval t) hsum_deriv
      rw [Polynomial.eval_finsetSum, Polynomial.eval_zero] at this
      exact_mod_cast this
    rw [Fin.sum_univ_succ] at h0 ⊢
    simp only [lagrangeSymbolVecExt_zero, lagrangeSymbolVecExt_succ, mul_one, one_mul]
    linear_combination (h0 : _)
  have hnorm_c : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
    rw [← norm_neg, neg_sub]; exact norm_sq_one_sub_exp_I θ
  have hint : ∀ t : ℝ, ‖∑ k : Fin (r + 1), lagrangeSymbolVecExt θ (fun _ ↦ 1) k *
        (((refLagrangePoly r k).derivative.eval t : ℝ) : ℂ)‖ ^ 2 =
      (2 - 2 * Real.cos θ) *
        ((refLagrangePoly r 0).derivative.eval t * (refLagrangePoly r 0).derivative.eval t) :=
    fun t ↦ by
      rw [hpt t, norm_mul, mul_pow, hnorm_c, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  rw [intervalIntegral.integral_congr fun t _ ↦ hint t, intervalIntegral.integral_const_mul,
    refElemStiffness_apply, mul_comm]

/-- First statement of `\label{thm:order_zero}`: $\mathbf{f}_{\mathbb{Q}_r}(0) e_r = 0$ where $e_r$
is the vector of all ones. -/
theorem lagrangeStiffnessSymbol_zero_mulVec_one (r : ℕ) :
    lagrangeStiffnessSymbol r 0 *ᵥ (fun _ : Fin r ↦ (1 : ℂ)) = 0 := by
  rcases eq_or_ne r 0 with rfl | hr
  · ext i; exact Fin.elim0 i
  · have : NeZero r := ⟨hr⟩
    have hq := dotProduct_lagrangeStiffnessSymbol_mulVec_one r 0
    rw [Real.cos_zero, mul_one, sub_self, mul_zero, Complex.ofReal_zero] at hq
    exact (posSemidef_lagrangeStiffnessSymbol r 0).dotProduct_mulVec_zero_iff.mp hq

private lemma eq_const_of_lagrangeStiffnessSymbol_mulVec_eq_zero {r : ℕ} [NeZero r] {θ : ℝ}
    {v : Fin r → ℂ} (hv : lagrangeStiffnessSymbol r θ *ᵥ v = 0) :
    let ρ : Fin r := ⟨r - 1, Nat.sub_lt (NeZero.pos r) one_pos⟩
    (∀ α : Fin r, v α = v ρ) ∧ (2 - 2 * Real.cos θ) * ‖v ρ‖ ^ 2 = 0 := by
  let ρ : Fin r := ⟨r - 1, Nat.sub_lt (NeZero.pos r) one_pos⟩
  have hq0 : (star v ⬝ᵥ (lagrangeStiffnessSymbol r θ *ᵥ v)).re = 0 := by simp [hv]
  have hlast_eq : Fin.last r = ρ.succ :=
    Fin.ext (by dsimp [Fin.val_last, ρ]; exact (Nat.sub_add_cancel (NeZero.pos r)).symm)
  refine ⟨fun α ↦ ?_, ?_⟩
  · have hle := norm_sq_vecExt_sub_le_quad r θ v (Fin.le_last α.succ)
    rw [hlast_eq, lagrangeSymbolVecExt_succ, lagrangeSymbolVecExt_succ, hq0] at hle
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hle (sq_nonneg _))))).symm
  · have hle := norm_sq_vecExt_sub_le_quad r θ v (Fin.zero_le (Fin.last r))
    rw [hlast_eq, lagrangeSymbolVecExt_succ, lagrangeSymbolVecExt_zero, hq0,
      show v ρ - Complex.exp (Complex.I * (θ : ℂ)) * v ρ =
        (1 - Complex.exp (Complex.I * (θ : ℂ))) * v ρ by ring,
      norm_mul, mul_pow, norm_sq_one_sub_exp_I] at hle
    exact le_antisymm hle (mul_nonneg (by linarith [Real.cos_le_one θ]) (sq_nonneg _))

/-- Kernel characterization of $\mathbf{f}_{\mathbb{Q}_r}(0)$: a vector $v \in \mathbb{C}^r$
satisfies $\mathbf{f}_{\mathbb{Q}_r}(0) v = 0$ if and only if $v$ is a scalar multiple of the
all-ones vector $e_r$. -/
theorem lagrangeStiffnessSymbol_zero_mulVec_eq_zero_iff (r : ℕ) [NeZero r] (v : Fin r → ℂ) :
    lagrangeStiffnessSymbol r 0 *ᵥ v = 0 ↔ ∃ c : ℂ, v = c • (fun _ : Fin r ↦ (1 : ℂ)) := by
  refine ⟨fun hv ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · let ρ : Fin r := ⟨r - 1, Nat.sub_lt (NeZero.pos r) one_pos⟩
    have hconst := (eq_const_of_lagrangeStiffnessSymbol_mulVec_eq_zero hv).1
    exact ⟨v ρ, funext fun α ↦ by rw [hconst α]; simp [ρ]⟩
  · rw [hc, mulVec_smul, lagrangeStiffnessSymbol_zero_mulVec_one, smul_zero]

/-- Exact linear-map kernel
$\ker(\mathbf{f}_{\mathbb{Q}_r}(0)) = \mathrm{span}_{\mathbb{C}}\{e_r\}$. -/
theorem ker_lagrangeStiffnessSymbol_zero (r : ℕ) [NeZero r] :
    LinearMap.ker (toLin' (lagrangeStiffnessSymbol r 0)) =
      Submodule.span ℂ {(fun _ : Fin r ↦ (1 : ℂ))} := by
  ext v; rw [LinearMap.mem_ker, toLin'_apply, lagrangeStiffnessSymbol_zero_mulVec_eq_zero_iff,
    Submodule.mem_span_singleton]; simp [eq_comm]

/-- Strict positive definiteness of `lagrangeStiffnessSymbol r θ` away from integer multiples of
`2π`. -/
theorem posDef_lagrangeStiffnessSymbol_of_ne_two_pi_int_mul (r : ℕ) [NeZero r] {θ : ℝ}
    (hθ : ∀ m : ℤ, θ ≠ (m : ℝ) * (2 * Real.pi)) :
    (lagrangeStiffnessSymbol r θ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_lagrangeStiffnessSymbol r θ) fun v hv ↦ ?_
  have hpsd := posSemidef_lagrangeStiffnessSymbol r θ
  refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg v) fun hzero ↦ hv ?_
  have hmv : lagrangeStiffnessSymbol r θ *ᵥ v = 0 :=
    hpsd.dotProduct_mulVec_zero_iff.mp hzero.symm
  have ⟨hconst, hprod⟩ := eq_const_of_lagrangeStiffnessSymbol_mulVec_eq_zero hmv
  have h2cos : 2 - 2 * Real.cos θ ≠ 0 := fun hz ↦ by
    have hnorm0 : ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = 0 :=
      (norm_sq_one_sub_exp_I θ).trans hz
    have hexp1 : Complex.exp (Complex.I * (θ : ℂ)) = 1 :=
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))).symm
    rcases Complex.exp_eq_one_iff.mp hexp1 with ⟨m, hm⟩
    have hm' : Complex.I * (θ : ℂ) = Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      push_cast; linear_combination hm
    exact hθ m (Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hm'))
  have hρ0 : v ⟨r - 1, Nat.sub_lt (NeZero.pos r) one_pos⟩ = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod).resolve_left h2cos))
  exact funext fun α ↦ (hconst α).trans hρ0

/-- Strict positive definiteness of `blockToeplitz n (lagrangeStiffnessSymbol r)` for every
`n : ℕ` and `r ≥ 1`. -/
theorem posDef_blockToeplitz_lagrangeStiffnessSymbol (n r : ℕ) [NeZero r] :
    (blockToeplitz n (lagrangeStiffnessSymbol r)).PosDef := by
  refine posDef_blockToeplitz n (continuous_lagrangeStiffnessSymbol r)
    (posSemidef_lagrangeStiffnessSymbol r)
    ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      posDef_lagrangeStiffnessSymbol_of_ne_two_pi_int_mul r fun m hm ↦ ?_⟩
  have hpi := Real.pi_pos
  rcases lt_trichotomy m 0 with hlt | rfl | hgt
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    nlinarith
  · nlinarith
  · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
    nlinarith

/-- Monotonically increasing real eigenvalues $\lambda_1(\mathbf{f}_{\mathbb{Q}_r}(\theta)) \le
\dots \le \lambda_r(\mathbf{f}_{\mathbb{Q}_r}(\theta))$ indexed by `j : Fin r`. -/
noncomputable def lagrangeSymbolEigenvalue (r : ℕ) (θ : ℝ) (j : Fin r) : ℝ :=
  (isHermitian_lagrangeStiffnessSymbol r θ).eigenvalues₀
    ((Fin.rev j).cast (Fintype.card_fin r).symm)
/-- Unfolded definition of `lagrangeSymbolEigenvalue`. -/
theorem lagrangeSymbolEigenvalue_def (r : ℕ) (θ : ℝ) (j : Fin r) :
    lagrangeSymbolEigenvalue r θ j = (isHermitian_lagrangeStiffnessSymbol r θ).eigenvalues₀
      ((Fin.rev j).cast (Fintype.card_fin r).symm) := by rfl

/-- Monotonicity `j₁ ≤ j₂ → lagrangeSymbolEigenvalue r θ j₁ ≤ lagrangeSymbolEigenvalue r θ j₂`. -/
theorem monotone_lagrangeSymbolEigenvalue (r : ℕ) (θ : ℝ) :
    Monotone (lagrangeSymbolEigenvalue r θ) := fun j₁ j₂ hj ↦
  (isHermitian_lagrangeStiffnessSymbol r θ).eigenvalues₀_antitone
    (by simp only [← Fin.val_fin_le, Fin.val_cast]; exact Fin.rev_le_rev.mpr hj)

/-- Continuity of `θ ↦ lagrangeSymbolEigenvalue r θ j`. -/
theorem continuous_lagrangeSymbolEigenvalue (r : ℕ) (j : Fin r) :
    Continuous fun θ ↦ lagrangeSymbolEigenvalue r θ j :=
  (continuous_apply ((Fin.rev j).cast (Fintype.card_fin r).symm)).comp
    (continuous_hermitian_eigenvalues₀ (continuous_lagrangeStiffnessSymbol r)
      (isHermitian_lagrangeStiffnessSymbol r))

/-- `2π`-periodicity of `θ ↦ lagrangeSymbolEigenvalue r θ j`. -/
theorem periodic_lagrangeSymbolEigenvalue (r : ℕ) (j : Fin r) :
    Function.Periodic (fun θ ↦ lagrangeSymbolEigenvalue r θ j) (2 * Real.pi) := fun θ ↦ by
  have heq : (⟨lagrangeStiffnessSymbol r (θ + 2 * Real.pi),
        isHermitian_lagrangeStiffnessSymbol r (θ + 2 * Real.pi)⟩ :
        {A : Matrix (Fin r) (Fin r) ℂ // A.IsHermitian}) =
      ⟨lagrangeStiffnessSymbol r θ, isHermitian_lagrangeStiffnessSymbol r θ⟩ :=
    Subtype.ext (periodic_lagrangeStiffnessSymbol r θ)
  exact congrFun (congrArg (fun S : {A : Matrix (Fin r) (Fin r) ℂ // A.IsHermitian} ↦
    S.2.eigenvalues₀) heq) ((Fin.rev j).cast (Fintype.card_fin r).symm)

/-- Nonnegativity of `lagrangeSymbolEigenvalue r θ j`. -/
theorem lagrangeSymbolEigenvalue_nonneg (r : ℕ) (θ : ℝ) (j : Fin r) :
    0 ≤ lagrangeSymbolEigenvalue r θ j :=
  (posSemidef_lagrangeStiffnessSymbol r θ).eigenvalues₀_nonneg _

private lemma quad_lower_lagrangeStiffnessSymbol (r : ℕ) [NeZero r] (θ : ℝ) (v : Fin r → ℂ) :
    (10 * (r : ℝ))⁻¹ * (2 - 2 * Real.cos θ) * ∑ α : Fin r, ‖v α‖ ^ 2 ≤
      (star v ⬝ᵥ (lagrangeStiffnessSymbol r θ *ᵥ v)).re := by
  let Q := (star v ⬝ᵥ (lagrangeStiffnessSymbol r θ *ᵥ v)).re
  let ρ : Fin r := ⟨r - 1, Nat.sub_lt (NeZero.pos r) one_pos⟩
  have hlast_eq : Fin.last r = ρ.succ :=
    Fin.ext (by dsimp [Fin.val_last, ρ]; exact (Nat.sub_add_cancel (NeZero.pos r)).symm)
  have hρ_bound : (2 - 2 * Real.cos θ) * ‖v ρ‖ ^ 2 ≤ Q := by
    have hle := norm_sq_vecExt_sub_le_quad r θ v (Fin.zero_le (Fin.last r))
    rw [hlast_eq, lagrangeSymbolVecExt_succ, lagrangeSymbolVecExt_zero,
      show v ρ - Complex.exp (Complex.I * (θ : ℂ)) * v ρ =
        (1 - Complex.exp (Complex.I * (θ : ℂ))) * v ρ by ring,
      norm_mul, mul_pow, norm_sq_one_sub_exp_I] at hle
    exact hle
  have hdiff_bound : ∀ α : Fin r, ‖v α - v ρ‖ ^ 2 ≤ Q := fun α ↦ by
    have hle := norm_sq_vecExt_sub_le_quad r θ v (Fin.le_last α.succ)
    rw [hlast_eq, lagrangeSymbolVecExt_succ, lagrangeSymbolVecExt_succ, norm_sub_rev] at hle
    exact hle
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hcomp : ∀ α : Fin r, (2 - 2 * Real.cos θ) * ‖v α‖ ^ 2 ≤ 10 * Q := fun α ↦ by
    have htri : ‖v α‖ ≤ ‖v α - v ρ‖ + ‖v ρ‖ := by simpa using norm_add_le (v α - v ρ) (v ρ)
    have hsq : ‖v α‖ ^ 2 ≤ 2 * ‖v α - v ρ‖ ^ 2 + 2 * ‖v ρ‖ ^ 2 := by
      nlinarith [norm_nonneg (v α), sq_nonneg (‖v α - v ρ‖ - ‖v ρ‖)]
    have h1 := mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ 2 - 2 * Real.cos θ)
    have h2 : (2 - 2 * Real.cos θ) * ‖v α - v ρ‖ ^ 2 ≤ 4 * Q := by
      calc (2 - 2 * Real.cos θ) * ‖v α - v ρ‖ ^ 2
          ≤ 4 * ‖v α - v ρ‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ ≤ 4 * Q := mul_le_mul_of_nonneg_left (hdiff_bound α) (by positivity)
    linarith [hρ_bound]
  have hsum : (2 - 2 * Real.cos θ) * ∑ α : Fin r, ‖v α‖ ^ 2 ≤ (10 * (r : ℝ)) * Q := by
    rw [Finset.mul_sum]
    calc ∑ α : Fin r, (2 - 2 * Real.cos θ) * ‖v α‖ ^ 2
        ≤ ∑ _ : Fin r, (10 * Q) := Finset.sum_le_sum fun α _ ↦ hcomp α
      _ = (10 * (r : ℝ)) * Q := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hr_pos : (0 : ℝ) < 10 * (r : ℝ) := by
    have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
    positivity
  have hdiv : ((2 - 2 * Real.cos θ) * ∑ α : Fin r, ‖v α‖ ^ 2) / (10 * (r : ℝ)) ≤ Q :=
    (div_le_iff₀ hr_pos).mpr (by linarith [hsum])
  linarith [show (10 * (r : ℝ))⁻¹ * (2 - 2 * Real.cos θ) * ∑ α : Fin r, ‖v α‖ ^ 2 =
    ((2 - 2 * Real.cos θ) * ∑ α : Fin r, ‖v α‖ ^ 2) / (10 * (r : ℝ)) by ring]

private lemma min_eig_mul_norm_sq_le_quad (r : ℕ) [NeZero r] (θ : ℝ) (v : Fin r → ℂ) :
    lagrangeSymbolEigenvalue r θ ⟨0, NeZero.pos r⟩ * (∑ α : Fin r, ‖v α‖ ^ 2) ≤
      (star v ⬝ᵥ (lagrangeStiffnessSymbol r θ *ᵥ v)).re := by
  let hH := isHermitian_lagrangeStiffnessSymbol r θ
  let b := hH.eigenvectorBasis
  let x : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 v
  have hnorm : ∑ α : Fin r, ‖v α‖ ^ 2 = ∑ p : Fin r, ‖b.repr x p‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq x, ← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  have hrepr : ∀ p : Fin r, b.repr (WithLp.toLp 2 (lagrangeStiffnessSymbol r θ *ᵥ v)) p =
      (hH.eigenvalues p : ℂ) * b.repr x p := fun p ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, x]
    have hcomm : (lagrangeStiffnessSymbol r θ *ᵥ v) ⬝ᵥ star (b p).ofLp =
        v ⬝ᵥ star ((lagrangeStiffnessSymbol r θ)ᴴ *ᵥ (b p).ofLp) := by
      rw [dotProduct_comm, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec,
        dotProduct_comm]
    rw [hcomm, hH.eq, hH.mulVec_eigenvectorBasis p]
    change v ⬝ᵥ star (hH.eigenvalues p • (b p).ofLp) = _
    rw [star_smul, star_trivial, dotProduct_smul, RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_eq_mul]
    rfl
  have hquad : (star v ⬝ᵥ (lagrangeStiffnessSymbol r θ *ᵥ v)).re =
      ∑ p : Fin r, hH.eigenvalues p * ‖b.repr x p‖ ^ 2 := by
    have hinner : star v ⬝ᵥ (lagrangeStiffnessSymbol r θ *ᵥ v) =
        @inner ℂ (EuclideanSpace ℂ (Fin r)) _ x
          (WithLp.toLp 2 (lagrangeStiffnessSymbol r θ *ᵥ v)) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, x]; exact dotProduct_comm _ _
    rw [hinner, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, hrepr, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hnorm, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))
  have hp_eq : hH.eigenvalues p = hH.eigenvalues₀ (e.symm p) := rfl
  rw [hp_eq, lagrangeSymbolEigenvalue_def]
  refine hH.eigenvalues₀_antitone ?_
  rw [← Fin.val_fin_le, Fin.val_cast, Fin.val_rev]; dsimp
  have hlt : (e.symm p).val < r := (e.symm p).isLt.trans_eq (Fintype.card_fin r)
  omega

/-- Second statement of `\label{thm:order_zero}`: two-sided order-2 bounds
$C_1 (2 - 2\cos\theta) \le \lambda_1(\mathbf{f}_{\mathbb{Q}_r}(\theta)) \le C_2 (2 - 2\cos\theta)$
with $0 < C_1 \le C_2$ for all $r \ge 1$. -/
theorem exists_lagrangeSymbolEigenvalue_zero_bounds (r : ℕ) [NeZero r] :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ ∀ θ : ℝ,
      C₁ * (2 - 2 * Real.cos θ) ≤ lagrangeSymbolEigenvalue r θ ⟨0, NeZero.pos r⟩ ∧
      lagrangeSymbolEigenvalue r θ ⟨0, NeZero.pos r⟩ ≤ C₂ * (2 - 2 * Real.cos θ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  let C₁ : ℝ := (10 * (r : ℝ))⁻¹
  let C₂ : ℝ := refElemStiffness r 0 0 / (r : ℝ)
  have hE00 : 1 ≤ refElemStiffness r 0 0 := one_le_refElemStiffness_zero_zero r
  refine ⟨C₁, C₂, by positivity, ?_, fun θ ↦ ⟨?_, ?_⟩⟩
  · dsimp only [C₁, C₂]
    have h1 : (10 * (r : ℝ))⁻¹ ≤ 1 / (r : ℝ) := by
      rw [one_div]; exact inv_anti₀ hr_pos (by linarith)
    exact h1.trans (div_le_div_of_nonneg_right hE00 hr_pos.le)
  · let hH := isHermitian_lagrangeStiffnessSymbol r θ
    let i₀ : Fin (Fintype.card (Fin r)) :=
      (Fin.rev (⟨0, NeZero.pos r⟩ : Fin r)).cast (Fintype.card_fin r).symm
    let p₀ : Fin r := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r))) i₀
    let u : Fin r → ℂ := (hH.eigenvectorBasis p₀).ofLp
    have hu_norm : ∑ α : Fin r, ‖u α‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis p₀),
        hH.eigenvectorBasis.orthonormal.1 p₀, one_pow]
    have hu_dot_re : (star u ⬝ᵥ u).re = 1 := by
      rw [← hu_norm]; simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have heig_eq : hH.eigenvalues p₀ = lagrangeSymbolEigenvalue r θ ⟨0, NeZero.pos r⟩ := by
      simp [p₀, i₀, lagrangeSymbolEigenvalue_def, IsHermitian.eigenvalues]
    have hu_eig : lagrangeStiffnessSymbol r θ *ᵥ u =
        (lagrangeSymbolEigenvalue r θ ⟨0, NeZero.pos r⟩ : ℂ) • u := by
      have h := hH.mulVec_eigenvectorBasis p₀
      rwa [heig_eq, RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
    have hlo := quad_lower_lagrangeStiffnessSymbol r θ u
    rw [hu_norm, mul_one, hu_eig, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hu_dot_re, mul_one] at hlo
    exact hlo
  · have hhi := min_eig_mul_norm_sq_le_quad r θ (fun _ ↦ 1)
    rw [dotProduct_lagrangeStiffnessSymbol_mulVec_one, Complex.ofReal_re] at hhi
    have hones : (∑ _ : Fin r, ‖(1 : ℂ)‖ ^ 2) = (r : ℝ) := by simp
    rw [hones] at hhi
    exact (le_div_iff₀ hr_pos).mpr hhi |>.trans_eq (by dsimp [C₂]; ring)

/-- Strict positivity $\lambda_j(\mathbf{f}_{\mathbb{Q}_r}(\theta)) > 0$ for every
$\theta \in \mathbb{R}$ and every higher eigenvalue index $j \ge 1$ (`j.val ≠ 0`). -/
theorem lagrangeSymbolEigenvalue_pos_of_ne_zero (r : ℕ) (θ : ℝ) (j : Fin r) (hj : j.val ≠ 0) :
    0 < lagrangeSymbolEigenvalue r θ j := by
  have hr_pos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have : NeZero r := ⟨hr_pos.ne'⟩
  refine lt_of_le_of_ne (lagrangeSymbolEigenvalue_nonneg r θ j) fun heq0 ↦ ?_
  have hj_zero : lagrangeSymbolEigenvalue r θ j = 0 := heq0.symm
  have h0_zero : lagrangeSymbolEigenvalue r θ ⟨0, hr_pos⟩ = 0 := le_antisymm
    ((monotone_lagrangeSymbolEigenvalue r θ (Fin.zero_le j)).trans_eq hj_zero)
    (lagrangeSymbolEigenvalue_nonneg r θ ⟨0, hr_pos⟩)
  let hH := isHermitian_lagrangeStiffnessSymbol r θ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))
  let i₀ : Fin (Fintype.card (Fin r)) :=
    (Fin.rev (⟨0, hr_pos⟩ : Fin r)).cast (Fintype.card_fin r).symm
  let iⱼ : Fin (Fintype.card (Fin r)) := (Fin.rev j).cast (Fintype.card_fin r).symm
  have hp_ne : e i₀ ≠ e iⱼ := fun hp ↦ hj <| by
    have hi : i₀ = iⱼ := e.injective hp
    have hrev : Fin.rev (⟨0, hr_pos⟩ : Fin r) = Fin.rev j :=
      Fin.ext (by simpa [i₀, iⱼ] using congrArg Fin.val hi)
    exact (congrArg Fin.val (Fin.rev_injective hrev)).symm
  let u₀ : Fin r → ℂ := (hH.eigenvectorBasis (e i₀)).ofLp
  let uⱼ : Fin r → ℂ := (hH.eigenvectorBasis (e iⱼ)).ofLp
  have hu₀_ker : lagrangeStiffnessSymbol r θ *ᵥ u₀ = 0 := by
    have h := hH.mulVec_eigenvectorBasis (e i₀)
    have he0 : hH.eigenvalues (e i₀) = 0 := by
      simpa [IsHermitian.eigenvalues, e, i₀, lagrangeSymbolEigenvalue_def] using h0_zero
    simpa [he0, u₀] using h
  have huⱼ_ker : lagrangeStiffnessSymbol r θ *ᵥ uⱼ = 0 := by
    have h := hH.mulVec_eigenvectorBasis (e iⱼ)
    have hej : hH.eigenvalues (e iⱼ) = 0 := by
      simpa [IsHermitian.eigenvalues, e, iⱼ, lagrangeSymbolEigenvalue_def] using hj_zero
    simpa [hej, uⱼ] using h
  let ρ : Fin r := ⟨r - 1, Nat.sub_lt hr_pos one_pos⟩
  have hc₀ := (eq_const_of_lagrangeStiffnessSymbol_mulVec_eq_zero hu₀_ker).1
  have hcⱼ := (eq_const_of_lagrangeStiffnessSymbol_mulVec_eq_zero huⱼ_ker).1
  have hu₀_ne : u₀ ρ ≠ 0 := fun hz ↦ by
    have hnorm := hH.eigenvectorBasis.orthonormal.1 (e i₀)
    have h0 : hH.eigenvectorBasis (e i₀) = 0 :=
      (WithLp.ofLp_injective 2) (funext fun α ↦ (hc₀ α).trans hz)
    simp [h0] at hnorm
  have huⱼ_ne : uⱼ ρ ≠ 0 := fun hz ↦ by
    have hnorm := hH.eigenvectorBasis.orthonormal.1 (e iⱼ)
    have h0 : hH.eigenvectorBasis (e iⱼ) = 0 :=
      (WithLp.ofLp_injective 2) (funext fun α ↦ (hcⱼ α).trans hz)
    simp [h0] at hnorm
  have horth : @inner ℂ (EuclideanSpace ℂ (Fin r)) _
      (hH.eigenvectorBasis (e i₀)) (hH.eigenvectorBasis (e iⱼ)) = 0 :=
    hH.eigenvectorBasis.orthonormal.2 hp_ne
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at horth
  have hdot : star u₀ ⬝ᵥ uⱼ = (r : ℂ) * (star (u₀ ρ) * uⱼ ρ) := by
    simp only [dotProduct, Pi.star_apply, hc₀, hcⱼ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ρ]
  change star u₀ ⬝ᵥ uⱼ = 0 at horth
  rw [hdot] at horth
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
  exact mul_ne_zero hr_ne (mul_ne_zero (star_ne_zero.mpr hu₀_ne) huⱼ_ne) horth

/-- Third statement of `\label{thm:order_zero}`: uniform positive bounds
$0 < M_1 \le \lambda_j(\mathbf{f}_{\mathbb{Q}_r}(\theta)) \le M_2$ for all $\theta \in \mathbb{R}$
and all $j \in \{2, \dots, r\}$ (`j.val ≠ 0`). -/
theorem exists_lagrangeSymbolEigenvalue_pos_bounds (r : ℕ) :
    ∃ M₁ M₂ : ℝ, 0 < M₁ ∧ M₁ ≤ M₂ ∧ ∀ θ : ℝ, ∀ j : Fin r, j.val ≠ 0 →
      M₁ ≤ lagrangeSymbolEigenvalue r θ j ∧ lagrangeSymbolEigenvalue r θ j ≤ M₂ := by
  by_cases hr2 : 2 ≤ r
  · let j₁ : Fin r := ⟨1, hr2⟩
    let jₘ : Fin r := ⟨r - 1, Nat.sub_lt (by omega) one_pos⟩
    have hK_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, by positivity⟩
    obtain ⟨θ_min, hθ_min_mem, hθ_min⟩ := isCompact_Icc.exists_isMinOn hK_ne
      (continuous_lagrangeSymbolEigenvalue r j₁).continuousOn
    obtain ⟨θ_max, _, hθ_max⟩ := isCompact_Icc.exists_isMaxOn hK_ne
      (continuous_lagrangeSymbolEigenvalue r jₘ).continuousOn
    have hmin_pos : 0 < lagrangeSymbolEigenvalue r θ_min j₁ :=
      lagrangeSymbolEigenvalue_pos_of_ne_zero r θ_min j₁ one_ne_zero
    have h1_le_m : j₁ ≤ jₘ := Fin.mk_le_mk.mpr (by omega)
    have hle_M : lagrangeSymbolEigenvalue r θ_min j₁ ≤ lagrangeSymbolEigenvalue r θ_max jₘ :=
      (monotone_lagrangeSymbolEigenvalue r θ_min h1_le_m).trans
        (isMaxOn_iff.mp hθ_max θ_min hθ_min_mem)
    refine ⟨lagrangeSymbolEigenvalue r θ_min j₁, lagrangeSymbolEigenvalue r θ_max jₘ,
      hmin_pos, hle_M, fun θ j hj ↦ ?_⟩
    have h2pi : 0 < 2 * Real.pi := by positivity
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hθ₀_Icc : θ₀ ∈ Set.Icc 0 (2 * Real.pi) := by
      refine ⟨sub_nonneg.mpr ((le_div_iff₀ h2pi).mp (Int.floor_le _)),
        sub_le_iff_le_add.mpr ?_⟩
      have hlt := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
      linarith
    have hper : lagrangeSymbolEigenvalue r θ j = lagrangeSymbolEigenvalue r θ₀ j := by
      have := (periodic_lagrangeSymbolEigenvalue r j).int_mul k θ₀
      simpa [θ₀] using this
    rw [hper]
    have hj_lo : j₁ ≤ j := Fin.mk_le_mk.mpr (Nat.one_le_iff_ne_zero.mpr hj)
    have hj_hi : j ≤ jₘ := Fin.mk_le_mk.mpr (by have := j.isLt; omega)
    exact ⟨(isMinOn_iff.mp hθ_min θ₀ hθ₀_Icc).trans
        (monotone_lagrangeSymbolEigenvalue r θ₀ hj_lo),
      (monotone_lagrangeSymbolEigenvalue r θ₀ hj_hi).trans
        (isMaxOn_iff.mp hθ_max θ₀ hθ₀_Icc)⟩
  · refine ⟨1, 1, one_pos, le_rfl, fun _ j hj ↦ ?_⟩
    exfalso; have := j.isLt; omega

/-- Complete statement of `\label{thm:order_zero}` for all $r \ge 1$: $\mathbf{f}_{\mathbb{Q}_r}$
is a trigonometric polynomial $a_0 + a_1 e^{i\theta} + a_1^T e^{-i\theta}$ whose normalized
block-Toeplitz cut equals $n^{-1} K_n^{(r)}$, satisfying $\mathbf{f}_{\mathbb{Q}_r}(0) e_r = 0$, a
two-sided order-2 zero of $\lambda_1$ at $\theta = 0$, and uniform positive bounds on
$\lambda_2, \dots, \lambda_r$. -/
theorem lagrangeStiffnessSymbol_order_zero (r : ℕ) [NeZero r] :
    (∀ θ : ℝ, lagrangeStiffnessSymbol r θ = lagrangeStiffnessA0 r +
      Complex.exp (Complex.I * (θ : ℂ)) • lagrangeStiffnessA1 r +
      Complex.exp (-Complex.I * (θ : ℂ)) • (lagrangeStiffnessA1 r)ᵀ) ∧
    (∀ (n : ℕ) [NeZero n], (((n : ℝ)⁻¹ • femStiffnessMatrix n r).map Complex.ofReal) =
      (reindex finProdFinEquiv finProdFinEquiv
        (blockToeplitz n (lagrangeStiffnessSymbol r))).submatrix
        (fun i : Fin (n * r - 1) ↦ ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩)
        (fun j : Fin (n * r - 1) ↦ ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩)) ∧
    lagrangeStiffnessSymbol r 0 *ᵥ (fun _ : Fin r ↦ (1 : ℂ)) = 0 ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ ∀ θ : ℝ,
      C₁ * (2 - 2 * Real.cos θ) ≤ lagrangeSymbolEigenvalue r θ ⟨0, NeZero.pos r⟩ ∧
      lagrangeSymbolEigenvalue r θ ⟨0, NeZero.pos r⟩ ≤ C₂ * (2 - 2 * Real.cos θ)) ∧
    (∃ M₁ M₂ : ℝ, 0 < M₁ ∧ M₁ ≤ M₂ ∧ ∀ θ : ℝ, ∀ j : Fin r, j.val ≠ 0 →
      M₁ ≤ lagrangeSymbolEigenvalue r θ j ∧ lagrangeSymbolEigenvalue r θ j ≤ M₂) :=
  ⟨fun _ ↦ by rw [lagrangeStiffnessSymbol_def],
    fun n _ ↦ femStiffnessMatrix_inv_smul_eq_blockToeplitz_submatrix n r,
    lagrangeStiffnessSymbol_zero_mulVec_one r, exists_lagrangeSymbolEigenvalue_zero_bounds r,
    exists_lagrangeSymbolEigenvalue_pos_bounds r⟩

end SpectralOrderZero

/-! ### 2. Explicit Quadratic ($r = 2$) Symbol $\mathbf{f}_{\mathbb{Q}_2}$ and Scaling Witness -/

section QuadraticCase

private lemma poly_deg_two_eq {p q : Polynomial ℝ} (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2)
    (h0 : p.eval 0 = q.eval 0) (h1 : p.eval (1 / 2) = q.eval (1 / 2))
    (h2 : p.eval 1 = q.eval 1) : p = q := by
  rw [eq_sum_eval_mul_refLagrangePoly hp, eq_sum_eval_mul_refLagrangePoly hq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  fin_cases k <;> norm_num [h0, h1, h2]

private lemma refLagrangePoly_two_deriv_zero_eval (t : ℝ) :
    (refLagrangePoly 2 0).derivative.eval t = 4 * t - 3 := by
  have hp : refLagrangePoly 2 0 =
      Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1 := by
    refine poly_deg_two_eq (natDegree_refLagrangePoly_le 2 0) (by compute_degree) ?_ ?_ ?_
    · rw [refLagrangePoly_eval_zero]; simp
    · have h := refLagrangePoly_eval_node 2 0 1; norm_num at h ⊢; exact h
    · rw [refLagrangePoly_eval_one 2 0]; simp [Fin.last]; norm_num
  rw [hp]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X_pow, Polynomial.derivative_X,
    Polynomial.derivative_one, zero_mul, zero_add, mul_one, add_zero]
  simp; ring

private lemma refLagrangePoly_two_deriv_one_eval (t : ℝ) :
    (refLagrangePoly 2 1).derivative.eval t = -8 * t + 4 := by
  have hp : refLagrangePoly 2 1 =
      Polynomial.C (-4) * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X := by
    refine poly_deg_two_eq (natDegree_refLagrangePoly_le 2 1) (by compute_degree) ?_ ?_ ?_
    · rw [refLagrangePoly_eval_zero]; simp
    · have h := refLagrangePoly_eval_node 2 1 1; norm_num at h ⊢; exact h
    · rw [refLagrangePoly_eval_one 2 1]; simp [Fin.last]
  rw [hp]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X_pow, Polynomial.derivative_X, zero_mul, zero_add, mul_one]
  simp; ring

private lemma refLagrangePoly_two_deriv_two_eval (t : ℝ) :
    (refLagrangePoly 2 2).derivative.eval t = 4 * t - 1 := by
  have hp : refLagrangePoly 2 2 =
      Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.X := by
    refine poly_deg_two_eq (natDegree_refLagrangePoly_le 2 2) (by compute_degree) ?_ ?_ ?_
    · rw [refLagrangePoly_eval_zero]; simp
    · have h := refLagrangePoly_eval_node 2 2 1; norm_num at h ⊢; exact h
    · rw [refLagrangePoly_eval_one 2 2]; simp [Fin.last]; norm_num
  rw [hp]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X_pow, Polynomial.derivative_X, zero_mul, zero_add]
  simp; ring

private lemma integral_linear_mul (a b c d : ℝ) :
    (∫ t in (0 : ℝ)..1, (a * t + b) * (c * t + d)) =
      a * c / 3 + (a * d + b * c) / 2 + b * d := by
  let F : ℝ → ℝ := fun t ↦ a * c * t ^ 3 / 3 + (a * d + b * c) * t ^ 2 / 2 + b * d * t
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((a * t + b) * (c * t + d)) t :=
    fun t _ ↦ by
      have hp : HasDerivAt (fun x : ℝ ↦ (Polynomial.C (a * c / 3) * Polynomial.X ^ 3 +
          Polynomial.C ((a * d + b * c) / 2) * Polynomial.X ^ 2 +
          Polynomial.C (b * d) * Polynomial.X).eval x) ((a * t + b) * (c * t + d)) t := by
        refine Polynomial.hasDerivAt _ t |>.congr_deriv ?_
        simp; ring
      exact hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp [F]; ring)
  have hint : IntervalIntegrable (fun t ↦ (a * t + b) * (c * t + d)) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ (a * t + b) * (c * t + d)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp [F]

private lemma refElemStiffness_two_entry (k l : Fin 3) :
    refElemStiffness 2 k l = (3⁻¹ : ℝ) *
      (of ![![7, -8, 1], ![-8, 16, -8], ![1, -8, 7]] : Matrix (Fin 3) (Fin 3) ℝ) k l := by
  have hd : ∀ (i : Fin 3) (t : ℝ), (refLagrangePoly 2 i).derivative.eval t =
      (![4, -8, 4] : Fin 3 → ℝ) i * t + (![-3, 4, -1] : Fin 3 → ℝ) i := fun i t ↦ by
    fin_cases i
    · simpa [sub_eq_add_neg] using refLagrangePoly_two_deriv_zero_eval t
    · simpa using refLagrangePoly_two_deriv_one_eval t
    · simpa [sub_eq_add_neg] using refLagrangePoly_two_deriv_two_eval t
  rw [refElemStiffness_apply, of_apply,
    show (∫ t in (0 : ℝ)..1,
        (refLagrangePoly 2 k).derivative.eval t * (refLagrangePoly 2 l).derivative.eval t) =
      ∫ t in (0 : ℝ)..1,
        ((![4, -8, 4] : Fin 3 → ℝ) k * t + (![-3, 4, -1] : Fin 3 → ℝ) k) *
          ((![4, -8, 4] : Fin 3 → ℝ) l * t + (![-3, 4, -1] : Fin 3 → ℝ) l) by
      congr 1; funext t; rw [hd k t, hd l t],
    integral_linear_mul]
  fin_cases k <;> fin_cases l <;> norm_num

/-- Explicit $3 \times 3$ reference element stiffness matrix for quadratic ($\mathbb{Q}_2$)
Lagrange elements on `[0, 1]`. -/
theorem refElemStiffness_two :
    refElemStiffness 2 = (3⁻¹ : ℝ) •
      of ![![7, -8, 1], ![-8, 16, -8], ![1, -8, 7]] := by
  ext i j; rw [Matrix.smul_apply, smul_eq_mul, refElemStiffness_two_entry]

/-- Explicit $2 \times 2$ diagonal block $a_0$ of $\mathbf{f}_{\mathbb{Q}_2}$. -/
theorem lagrangeStiffnessA0_two :
    lagrangeStiffnessA0 2 = (3⁻¹ : ℂ) • of ![![16, -8], ![-8, 14]] := by
  ext α β
  rw [lagrangeStiffnessA0_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  fin_cases α <;> fin_cases β
  · rw [refElemStiffness_two_entry]; norm_num
  · rw [refElemStiffness_two_entry]; norm_num
  · rw [refElemStiffness_two_entry]; norm_num
  · rw [refElemStiffness_two_entry, refElemStiffness_two_entry]; norm_num

/-- Explicit $2 \times 2$ coupling block $a_1$ of $\mathbf{f}_{\mathbb{Q}_2}$. -/
theorem lagrangeStiffnessA1_two :
    lagrangeStiffnessA1 2 = (3⁻¹ : ℂ) • of ![![0, -8], ![0, 1]] := by
  ext α β
  rw [lagrangeStiffnessA1_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  fin_cases α <;> fin_cases β
  · norm_num
  · rw [refElemStiffness_two_entry]; norm_num
  · norm_num
  · rw [refElemStiffness_two_entry]; norm_num

/-- Explicit closed-form $2 \times 2$ generating symbol $\mathbf{f}_{\mathbb{Q}_2}(\theta)$ for
quadratic Lagrangian elements. -/
theorem lagrangeStiffnessSymbol_two (θ : ℝ) :
    lagrangeStiffnessSymbol 2 θ = (3⁻¹ : ℂ) •
      of ![![16, -8 * (1 + Complex.exp (Complex.I * (θ : ℂ)))],
           ![-8 * (1 + Complex.exp (-Complex.I * (θ : ℂ))),
             14 + Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))]] := by
  ext α β
  rw [lagrangeStiffnessSymbol_apply, lagrangeStiffnessA0_two, lagrangeStiffnessA1_two]
  fin_cases α <;> fin_cases β <;> simp <;> ring

/-- Kernel identity $\mathbf{f}_{\mathbb{Q}_2}(0) [1, 1]^T = 0$. -/
theorem lagrangeStiffnessSymbol_two_zero_mulVec_one :
    lagrangeStiffnessSymbol 2 0 *ᵥ ![1, 1] = 0 := by
  rw [show (![1, 1] : Fin 2 → ℂ) = fun _ ↦ 1 by ext i; fin_cases i <;> rfl]
  exact lagrangeStiffnessSymbol_zero_mulVec_one 2

/-- Concrete $n = 2, r = 2$ Jacobian scaling witness: $(K_2^{(2)})_{0, 0} = 32 / 3$, so
$2 (K_2^{(2)})_{0, 0} = 64 / 3 \ne 16 / 3 =
\mathrm{Re}((T_2(\mathbf{f}_{\mathbb{Q}_2}))_{(0, 0), (0, 0)})$, whereas
$2^{-1} (K_2^{(2)})_{0, 0} = 16 / 3$. -/
theorem exists_femStiffness_scaling_discrepancy :
    femStiffnessMatrix 2 2 0 0 = 32 / 3 ∧
    (blockToeplitz 2 (lagrangeStiffnessSymbol 2) (0, 0) (0, 0)).re = 16 / 3 ∧
    (2 : ℝ) * femStiffnessMatrix 2 2 0 0 ≠
      (blockToeplitz 2 (lagrangeStiffnessSymbol 2) (0, 0) (0, 0)).re ∧
    (2 : ℝ)⁻¹ * femStiffnessMatrix 2 2 0 0 =
      (blockToeplitz 2 (lagrangeStiffnessSymbol 2) (0, 0) (0, 0)).re := by
  have hcut := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ (M 0 0).re)
    (femStiffnessMatrix_inv_smul_eq_blockToeplitz_submatrix 2 2)
  have hbt : blockToeplitz 2 (lagrangeStiffnessSymbol 2) (0, 0) (0, 0) = 16 / 3 := by
    rw [blockToeplitz_lagrangeStiffnessSymbol_apply]
    simp only [sub_self, lagrangeStiffnessCoeff_def, ↓reduceIte, lagrangeStiffnessA0_two]
    norm_num
  have hsymm : finProdFinEquiv.symm (0 : Fin 4) = ((0 : Fin 2), (0 : Fin 2)) := by
    rw [finProdFinEquiv.symm_apply_eq]; rfl
  simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_re, submatrix_apply,
    reindex_apply, Fin.val_zero, Nat.cast_ofNat] at hcut
  have hidx : (⟨0, Nat.lt_of_lt_pred (0 : Fin 3).isLt⟩ : Fin 4) = 0 := rfl
  rw [hidx, hsymm, hbt] at hcut
  have h16 : ((16 / 3 : ℂ)).re = 16 / 3 := by norm_num
  rw [h16] at hcut
  have hre : (blockToeplitz 2 (lagrangeStiffnessSymbol 2) (0, 0) (0, 0)).re = 16 / 3 := by
    rw [hbt]; exact h16
  have hK : femStiffnessMatrix 2 2 0 0 = 32 / 3 := by linarith
  refine ⟨hK, hre, ?_, ?_⟩
  · rw [hK, hre]; norm_num
  · rw [hK, hre]; norm_num

end QuadraticCase

end Papers.arxiv_2101_06434
