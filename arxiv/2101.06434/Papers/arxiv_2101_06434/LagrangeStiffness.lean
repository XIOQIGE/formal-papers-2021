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

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Order.Interval.Set.ProjIcc
public import Papers.arxiv_2101_06434.BlockToeplitz
public import Papers.arxiv_2101_06434.LagrangeFEMSpace

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.ProjIcc

/-!
# $\mathbb{Q}_r$ Lagrangian FEM Stiffness Matrices and Block-Toeplitz Generating Symbol

Formalization of the 1D $\mathbb{Q}_r$ Galerkin stiffness matrix $K_n^{(r)}$, discrete variational
linear system (`\label{eq:variational_problem}`), matrix-valued generating symbol
$\mathbf{f}_{\mathbb{Q}_r}$, and principal-submatrix block-Toeplitz cut identity
$n^{-1} K_n^{(r)} = [T_n(\mathbf{f}_{\mathbb{Q}_r})]_-$ of Section 5.1 of Bolten, Donatelli,
Ferrari, and Furci (`arXiv:2101.06434v2`), under standard Lean axioms.

## Main declarations

* `femExtend`, `femEnergyForm`, `femStiffnessMatrix`, `posDef_femStiffnessMatrix`,
  `femVariational_iff_mulVec`, `existsUnique_femVariational_solution`: $H^1_0(0, 1)$ Dirichlet
  energy form, connection to `Matrix.galerkinStiffness`, Poincaré coercivity, positive definiteness,
  and equivalence of (`\label{eq:variational_problem}`) with $K_n^{(r)} \mathbf{u} = \mathbf{b}$.
* `refElemStiffness`, `lagrangeStiffnessA0`, `lagrangeStiffnessA1`, `lagrangeStiffnessSymbol`,
  `femStiffnessMatrix_inv_smul_eq_blockToeplitz_submatrix`: reference element stiffness matrix,
  symbol $\mathbf{f}_{\mathbb{Q}_r}(\theta) = a_0 + a_1 e^{i\theta} + a_1^T e^{-i\theta}$, and
  exact principal-submatrix identity $n^{-1} K_n^{(r)} = [T_n(\mathbf{f}_{\mathbb{Q}_r})]_-$.

## Source correspondence

`file.tex` (`arXiv:2101.06434v2`), `\label{sub:stiff_matrices}`:
* `\label{eq:variational_problem}` (lines 1314–1339): `femEnergyForm`, `femStiffnessMatrix`,
  `posDef_femStiffnessMatrix`, `femVariational_iff_mulVec`, `existsUnique_femVariational_solution`.
* Lines 1340–1346: `lagrangeStiffnessSymbol`,
  `femStiffnessMatrix_inv_smul_eq_blockToeplitz_submatrix`.
-/

public section

open scoped BigOperators ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2101_06434

open Matrix

/-! ### 1. Dirichlet Energy Form, Galerkin Stiffness $K_n^{(r)}$, and Variational Problem -/

section EnergyAndStiffness

private lemma sq_eval_sub_le_integral_deriv_sq_elem (p : Polynomial ℝ) {a b : ℝ} (hab : a ≤ b)
    (c : ℝ) :
    0 ≤ (∫ t in a..b, (p.derivative.eval t) ^ 2) -
      2 * c * (∫ t in a..b, |p.derivative.eval t|) + (b - a) * c ^ 2 := by
  have h1 : IntervalIntegrable (fun t ↦ (p.derivative.eval t) ^ 2) MeasureTheory.volume a b :=
    (p.derivative.continuous.pow 2).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun t ↦ 2 * c * |p.derivative.eval t|) MeasureTheory.volume a b :=
    (p.derivative.continuous.abs.const_mul (2 * c)).intervalIntegrable a b
  have hnonneg : 0 ≤ ∫ t in a..b, (|p.derivative.eval t| - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hrew : (fun t : ℝ ↦ (|p.derivative.eval t| - c) ^ 2) =
      fun t : ℝ ↦ ((p.derivative.eval t) ^ 2 - 2 * c * |p.derivative.eval t|) + c ^ 2 := by
    funext t; rw [sub_sq, sq_abs]; ring
  rw [hrew, intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnonneg
  exact hnonneg

/-- Polynomial Sobolev inequality `(p(b) - p(a))² ≤ ∫_0^1 p'(t)² dt` for `0 ≤ a ≤ b ≤ 1`. -/
theorem sq_eval_sub_le_integral_deriv_sq (p : Polynomial ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (p.eval b - p.eval a) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (p.derivative.eval t) ^ 2 := by
  have hftc : p.eval b - p.eval a = ∫ t in a..b, p.derivative.eval t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ p.hasDerivAt x)
      (p.derivative.continuous.intervalIntegrable (μ := MeasureTheory.volume) a b)).symm
  let J : ℝ := ∫ t in a..b, |p.derivative.eval t|
  have habs : |p.eval b - p.eval a| ≤ J := by
    rw [hftc]; exact intervalIntegral.abs_integral_le_integral_abs hab
  have hJ_nonneg : 0 ≤ J := (abs_nonneg _).trans habs
  have hsq_le : (p.eval b - p.eval a) ^ 2 ≤ J ^ 2 := by
    nlinarith [sq_abs (p.eval b - p.eval a), abs_nonneg (p.eval b - p.eval a)]
  have hquad := sq_eval_sub_le_integral_deriv_sq_elem p hab J
  have hba : b - a ≤ 1 := by linarith
  have hJ_ab : J ^ 2 ≤ ∫ t in a..b, (p.derivative.eval t) ^ 2 := by
    nlinarith [sq_nonneg J, mul_le_mul_of_nonneg_right hba (sq_nonneg J)]
  have hmono : (∫ t in a..b, (p.derivative.eval t) ^ 2) ≤
      ∫ t in (0 : ℝ)..1, (p.derivative.eval t) ^ 2 :=
    intervalIntegral.integral_mono_interval ha hab hb
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((p.derivative.continuous.pow 2).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  exact hsq_le.trans (hJ_ab.trans hmono)

/-- Continuous clamping extension of `u ∈ C([0, 1], ℝ)` to `ℝ` via `Set.projIcc 0 1`. -/
noncomputable def femExtend (u : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : ℝ) : ℝ :=
  u (Set.projIcc 0 1 zero_le_one x)
/-- Unfolded function definition of `femExtend`. -/
theorem femExtend_def (u : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    femExtend u = fun x ↦ u (Set.projIcc 0 1 zero_le_one x) := by rfl
/-- Pointwise formula for `femExtend`. -/
theorem femExtend_apply (u : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : ℝ) :
    femExtend u x = u (Set.projIcc 0 1 zero_le_one x) := by rfl
/-- On `[0, 1]`, `femExtend u` agrees with `u`. -/
@[simp] theorem femExtend_of_mem (u : C(Set.Icc (0 : ℝ) 1, ℝ)) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : femExtend u x = u ⟨x, hx⟩ := by
  rw [femExtend_apply, Set.projIcc_of_mem zero_le_one hx]

private lemma deriv_femExtend_of_mem_elem_Ioo (n r : ℕ) [NeZero n] (m : Fin n)
    (u : femSpaceV n r) {x : ℝ}
    (hx : x ∈ Set.Ioo ((m.val : ℝ) / (n : ℝ)) (((m.val : ℝ) + 1) / (n : ℝ))) :
    deriv (femExtend u.1) x = (elemPoly n r m u).derivative.eval x := by
  have hev : femExtend u.1 =ᶠ[nhds x] fun y ↦ (elemPoly n r m u).eval y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hyIcc := Set.Ioo_subset_Icc_self hy
    rw [femExtend_of_mem u.1 (elem_sub_Icc m hyIcc)]
    exact (elemPoly_eval_of_mem n r m u ⟨y, elem_sub_Icc m hyIcc⟩ hyIcc).symm
  exact hev.deriv_eq.trans ((elemPoly n r m u).hasDerivAt x).deriv

/-- Elementwise Dirichlet energy bilinear form $a(u, v) = \int_0^1 u'(x) v'(x)\,dx$ on
`femSpaceV n r`. -/
noncomputable def femEnergyForm (n r : ℕ) [NeZero n] :
    femSpaceV n r →ₗ[ℝ] femSpaceV n r →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∑ m : Fin n,
      ∫ x in ((m.val : ℝ) / (n : ℝ))..(((m.val : ℝ) + 1) / (n : ℝ)),
        (elemPoly n r m u).derivative.eval x * (elemPoly n r m v).derivative.eval x)
    (fun u₁ u₂ v ↦ by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have h1 : IntervalIntegrable
          (fun x ↦ (elemPoly n r m u₁).derivative.eval x * (elemPoly n r m v).derivative.eval x)
          MeasureTheory.volume ((m.val : ℝ) / (n : ℝ)) (((m.val : ℝ) + 1) / (n : ℝ)) :=
        (((elemPoly n r m u₁).derivative.continuous).mul
          (elemPoly n r m v).derivative.continuous).intervalIntegrable _ _
      have h2 : IntervalIntegrable
          (fun x ↦ (elemPoly n r m u₂).derivative.eval x * (elemPoly n r m v).derivative.eval x)
          MeasureTheory.volume ((m.val : ℝ) / (n : ℝ)) (((m.val : ℝ) + 1) / (n : ℝ)) :=
        (((elemPoly n r m u₂).derivative.continuous).mul
          (elemPoly n r m v).derivative.continuous).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add h1 h2]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        simp [map_add, Polynomial.eval_add, add_mul])
    (fun c u v ↦ by
      rw [smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        simp only [map_smul, Polynomial.eval_smul, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have h1 : IntervalIntegrable
          (fun x ↦ (elemPoly n r m u).derivative.eval x * (elemPoly n r m v₁).derivative.eval x)
          MeasureTheory.volume ((m.val : ℝ) / (n : ℝ)) (((m.val : ℝ) + 1) / (n : ℝ)) :=
        (((elemPoly n r m u).derivative.continuous).mul
          (elemPoly n r m v₁).derivative.continuous).intervalIntegrable _ _
      have h2 : IntervalIntegrable
          (fun x ↦ (elemPoly n r m u).derivative.eval x * (elemPoly n r m v₂).derivative.eval x)
          MeasureTheory.volume ((m.val : ℝ) / (n : ℝ)) (((m.val : ℝ) + 1) / (n : ℝ)) :=
        (((elemPoly n r m u).derivative.continuous).mul
          (elemPoly n r m v₂).derivative.continuous).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add h1 h2]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        simp [map_add, Polynomial.eval_add, mul_add])
    (fun c u v ↦ by
      rw [smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        simp only [map_smul, Polynomial.eval_smul, smul_eq_mul]; ring)

/-- Unfolded formula for `femEnergyForm`. -/
theorem femEnergyForm_def (n r : ℕ) [NeZero n] (u v : femSpaceV n r) :
    femEnergyForm n r u v = ∑ m : Fin n,
      ∫ x in ((m.val : ℝ) / (n : ℝ))..(((m.val : ℝ) + 1) / (n : ℝ)),
        (elemPoly n r m u).derivative.eval x * (elemPoly n r m v).derivative.eval x := by rfl

/-- Pointwise evaluation alias for `femEnergyForm`. -/
theorem femEnergyForm_apply (n r : ℕ) [NeZero n] (u v : femSpaceV n r) :
    femEnergyForm n r u v = ∑ m : Fin n,
      ∫ x in ((m.val : ℝ) / (n : ℝ))..(((m.val : ℝ) + 1) / (n : ℝ)),
        (elemPoly n r m u).derivative.eval x * (elemPoly n r m v).derivative.eval x := by rfl

/-- Agreement of `femEnergyForm` with the global Lebesgue interval integral
`∫ x in (0 : ℝ)..1, deriv (femExtend u.1) x * deriv (femExtend v.1) x`. -/
theorem femEnergyForm_eq_integral_deriv (n r : ℕ) [NeZero n] (u v : femSpaceV n r) :
    femEnergyForm n r u v =
      ∫ x in (0 : ℝ)..1, deriv (femExtend u.1) x * deriv (femExtend v.1) x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let F : ℝ → ℝ := fun x ↦ deriv (femExtend u.1) x * deriv (femExtend v.1) x
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (n : ℝ)
  have hle : ∀ k : ℕ, a k ≤ a (k + 1) := fun k ↦
    div_le_div_of_nonneg_right (by push_cast; linarith) hn_pos.le
  have hEq : ∀ m : Fin n, Set.EqOn
      (fun x ↦ (elemPoly n r m u).derivative.eval x * (elemPoly n r m v).derivative.eval x)
      F (Set.Ioo (a m.val) (a (m.val + 1))) := fun m x hx ↦ by
    have hx' : x ∈ Set.Ioo ((m.val : ℝ) / (n : ℝ)) (((m.val : ℝ) + 1) / (n : ℝ)) := by
      simpa [a] using hx
    simp only [F, deriv_femExtend_of_mem_elem_Ioo n r m u hx',
      deriv_femExtend_of_mem_elem_Ioo n r m v hx']
  have hint : ∀ k < n, IntervalIntegrable F MeasureTheory.volume (a k) (a (k + 1)) :=
    fun k hk ↦ by
      let m : Fin n := ⟨k, hk⟩
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (hle k)]
      have hp : IntervalIntegrable
          (fun x ↦ (elemPoly n r m u).derivative.eval x * (elemPoly n r m v).derivative.eval x)
          MeasureTheory.volume (a k) (a (k + 1)) :=
        (((elemPoly n r m u).derivative.continuous).mul
          (elemPoly n r m v).derivative.continuous).intervalIntegrable (a k) (a (k + 1))
      exact (hp.1.mono_set Set.Ioo_subset_Ioc_self).congr_fun (hEq m) measurableSet_Ioo
  have hsum1 : femEnergyForm n r u v = ∑ m : Fin n, ∫ x in a m.val..a (m.val + 1), F x := by
    rw [femEnergyForm_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm1 : a (m.val + 1) = ((m.val : ℝ) + 1) / (n : ℝ) := by dsimp [a]; push_cast; rfl
    rw [← hm1]; exact intervalIntegral.integral_congr_Ioo_of_le (hle m.val) (hEq m)
  rw [hsum1, Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in a k..a (k + 1), F x) n,
    intervalIntegral.sum_integral_adjacent_intervals hint]
  dsimp only [a, F]
  rw [Nat.cast_zero, zero_div, div_self hn_ne]

/-- Symmetry of `femEnergyForm`. -/
theorem femEnergyForm_symm (n r : ℕ) [NeZero n] (u v : femSpaceV n r) :
    femEnergyForm n r u v = femEnergyForm n r v u := by
  simp only [femEnergyForm_apply, mul_comm]

/-- Nonnegativity of `femEnergyForm n r u u`. -/
theorem femEnergyForm_self_nonneg (n r : ℕ) [NeZero n] (u : femSpaceV n r) :
    0 ≤ femEnergyForm n r u u := by
  rw [femEnergyForm_apply]; refine Finset.sum_nonneg fun m _ ↦ ?_
  have hle : (m.val : ℝ) / (n : ℝ) ≤ ((m.val : ℝ) + 1) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  exact intervalIntegral.integral_nonneg hle fun _ _ ↦ mul_self_nonneg _

/-- Poincaré–Friedrichs coercivity `‖w‖ ^ 2 ≤ femEnergyForm n r w w` on `femSpaceV n r` for
functions vanishing at `0`. -/
theorem norm_sq_le_femEnergyForm_of_eval_zero (n r : ℕ) [NeZero n] (w : femSpaceV n r)
    (hw0 : w.1 ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0) :
    ‖w‖ ^ 2 ≤ femEnergyForm n r w w := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (n : ℝ)
  let I : Fin n → ℝ := fun s ↦
    ∫ t in a s.val..a (s.val + 1), |(elemPoly n r s w).derivative.eval t|
  let J : ℝ := ∑ s : Fin n, I s
  have hle_a : ∀ k : ℕ, a k ≤ a (k + 1) := fun k ↦
    div_le_div_of_nonneg_right (by push_cast; linarith) hn_pos.le
  have hI_nonneg : ∀ s : Fin n, 0 ≤ I s := fun s ↦
    intervalIntegral.integral_nonneg (hle_a s.val) fun _ _ ↦ abs_nonneg _
  have hJ_nonneg : 0 ≤ J := Finset.sum_nonneg fun s _ ↦ hI_nonneg s
  have hJ_sq : J ^ 2 ≤ femEnergyForm n r w w := by
    have hsum := Finset.sum_nonneg (s := Finset.univ) fun s (_ : s ∈ Finset.univ) ↦
      sq_eval_sub_le_integral_deriv_sq_elem (elemPoly n r s w) (hle_a s.val) J
    have hlen : ∀ s : Fin n, a (s.val + 1) - a s.val = (n : ℝ)⁻¹ := fun s ↦ by
      dsimp only [a]; push_cast; field_simp [hn_ne]; ring
    have hE : ∑ s : Fin n, (∫ t in a s.val..a (s.val + 1),
        ((elemPoly n r s w).derivative.eval t) ^ 2) = femEnergyForm n r w w := by
      rw [femEnergyForm_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs1 : a (s.val + 1) = ((s.val : ℝ) + 1) / (n : ℝ) := by dsimp [a]; push_cast; rfl
      rw [hs1]; exact intervalIntegral.integral_congr fun _ _ ↦ sq _
    have hsum1 : ∑ s : Fin n, (2 * J * I s) = 2 * J ^ 2 := by
      rw [← Finset.mul_sum]; dsimp only [J]; ring
    have hsum2 : ∑ _ : Fin n, ((n : ℝ)⁻¹ * J ^ 2) = J ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hn_ne, one_mul]
    simp_rw [hlen, sub_add_eq_add_sub] at hsum
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hE, hsum2] at hsum
    change 0 ≤ femEnergyForm n r w w + J ^ 2 - ∑ s : Fin n, (2 * J * I s) at hsum
    rw [hsum1] at hsum; linarith
  have hpt : ∀ x : Set.Icc (0 : ℝ) 1, |w.1 x| ≤ J := fun x ↦ by
    let k0 : ℕ := min ⌊(n : ℝ) * (x : ℝ)⌋₊ (n - 1)
    have hk0_lt : k0 < n := by have := NeZero.pos n; omega
    let m : Fin n := ⟨k0, hk0_lt⟩
    have hxm : (x : ℝ) ∈ Set.Icc (a m.val) (a (m.val + 1)) := by
      have hx0 : 0 ≤ (n : ℝ) * (x : ℝ) := mul_nonneg hn_pos.le x.2.1
      have hx1 : (n : ℝ) * (x : ℝ) ≤ (n : ℝ) := by nlinarith [x.2.2]
      dsimp only [a, m, k0]
      by_cases hfl : ⌊(n : ℝ) * (x : ℝ)⌋₊ ≤ n - 1
      · rw [min_eq_left hfl]; push_cast
        exact ⟨(div_le_iff₀ hn_pos).mpr (by linarith [Nat.floor_le hx0]),
          (le_div_iff₀ hn_pos).mpr (by linarith [Nat.lt_floor_add_one ((n : ℝ) * (x : ℝ))])⟩
      · rw [min_eq_right (by omega)]; push_cast
        have hnx : (n : ℝ) * (x : ℝ) = (n : ℝ) := le_antisymm hx1
          (le_trans (Nat.cast_le.mpr (by omega : n ≤ _)) (Nat.floor_le hx0))
        have hm1 : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (NeZero.pos n)
        exact ⟨(div_le_iff₀ hn_pos).mpr (by linarith), (le_div_iff₀ hn_pos).mpr (by linarith)⟩
    have ha_mem : ∀ k ≤ n, a k ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦
      ⟨by dsimp [a]; positivity, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)⟩
    have htel : w.1 ⟨a m.val, ha_mem m.val m.isLt.le⟩ =
        ∑ k ∈ Finset.range m.val, (femExtend w.1 (a (k + 1)) - femExtend w.1 (a k)) := by
      have h := Finset.sum_range_sub (fun k ↦ femExtend w.1 (a k)) m.val
      simp only [femExtend_of_mem w.1 (ha_mem m.val m.isLt.le),
        show femExtend w.1 (a 0) = 0 by
          simpa [a] using (femExtend_of_mem w.1 (Set.left_mem_Icc.mpr zero_le_one)).trans hw0,
        sub_zero] at h
      exact h.symm
    have hstep : ∀ (s : Fin n) {y : ℝ} (hy : y ∈ Set.Icc (a s.val) (a (s.val + 1)))
        (hy01 : y ∈ Set.Icc (0 : ℝ) 1),
        |w.1 ⟨y, hy01⟩ - w.1 ⟨a s.val, ha_mem s.val s.isLt.le⟩| ≤ I s := fun s y hy hy01 ↦ by
      have hy' : y ∈ Set.Icc ((s.val : ℝ) / (n : ℝ)) (((s.val : ℝ) + 1) / (n : ℝ)) := by
        simpa [a] using hy
      have ha' : a s.val ∈ Set.Icc ((s.val : ℝ) / (n : ℝ)) (((s.val : ℝ) + 1) / (n : ℝ)) :=
        ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hn_pos.le⟩
      rw [← elemPoly_eval_of_mem n r s w ⟨y, hy01⟩ hy',
        ← elemPoly_eval_of_mem n r s w ⟨a s.val, ha_mem s.val s.isLt.le⟩ ha',
        ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ (elemPoly n r s w).hasDerivAt z)
          ((elemPoly n r s w).derivative.continuous.intervalIntegrable
            (μ := MeasureTheory.volume) (a s.val) y)]
      exact (intervalIntegral.abs_integral_le_integral_abs hy.1).trans
        (intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((elemPoly n r s w).derivative.continuous.abs.intervalIntegrable
            (μ := MeasureTheory.volume) (a s.val) (a (s.val + 1))))
    have hpre : |w.1 ⟨a m.val, ha_mem m.val m.isLt.le⟩| ≤
        ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s.val < m.val), I s := by
      rw [htel]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      let emb : {k // k ∈ Finset.range m.val} → Fin n :=
        fun k ↦ ⟨k.1, Nat.lt_trans (Finset.mem_range.mp k.2) m.isLt⟩
      rw [← Finset.sum_attach]
      have hterm_le : ∀ k : {k // k ∈ Finset.range m.val},
          |femExtend w.1 (a (k.1 + 1)) - femExtend w.1 (a k.1)| ≤ I (emb k) := fun k ↦ by
        have hk_lt : k.1 < m.val := Finset.mem_range.mp k.2
        have hm_lt : m.val < n := m.isLt
        rw [femExtend_of_mem w.1 (ha_mem (k.1 + 1) (by omega)),
          femExtend_of_mem w.1 (ha_mem k.1 (by omega))]
        exact hstep (emb k) ⟨hle_a k.1, le_rfl⟩ (ha_mem (k.1 + 1) (by omega))
      refine (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans ?_
      rw [← Finset.sum_image (f := I) (g := emb) fun k₁ _ k₂ _ h ↦
        Subtype.ext (congrArg Fin.val h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun s hs ↦ by
          rcases Finset.mem_image.mp hs with ⟨k, -, rfl⟩
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.mem_range.mp k.2⟩)
        (fun s _ _ ↦ hI_nonneg s)
    have hlast : |w.1 x - w.1 ⟨a m.val, ha_mem m.val m.isLt.le⟩| ≤ I m := hstep m hxm x.2
    have hsplit : (∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s.val < m.val), I s) + I m ≤ J := by
      have hdisj : Disjoint (Finset.univ.filter (fun s : Fin n ↦ s.val < m.val)) {m} :=
        Finset.disjoint_singleton_right.mpr (by simp)
      rw [← Finset.sum_singleton (f := I) (a := m), ← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ ↦ hI_nonneg s
    have htri : |w.1 x| ≤ |w.1 ⟨a m.val, ha_mem m.val m.isLt.le⟩| +
        |w.1 x - w.1 ⟨a m.val, ha_mem m.val m.isLt.le⟩| := by
      simpa using abs_add_le (w.1 ⟨a m.val, ha_mem m.val m.isLt.le⟩)
        (w.1 x - w.1 ⟨a m.val, ha_mem m.val m.isLt.le⟩)
    linarith
  have hnorm : ‖w‖ ≤ J := (ContinuousMap.norm_le w.1 hJ_nonneg).mpr hpt
  exact (pow_le_pow_left₀ (norm_nonneg w) hnorm 2).trans hJ_sq

/-- Global 1D $\mathbb{Q}_r$ Galerkin stiffness matrix
$K_n^{(r)} = [a(\phi_j^{n, r}, \phi_i^{n, r})]_{i, j = 1}^{nr - 1}$, defined via
`Matrix.galerkinStiffness` on `femSpaceV n r`. -/
noncomputable def femStiffnessMatrix (n r : ℕ) [NeZero n] [NeZero r] :
    Matrix (Fin (n * r - 1)) (Fin (n * r - 1)) ℝ :=
  Matrix.galerkinStiffness (femEnergyForm n r)
    fun i ↦ ⟨femInteriorBasis n r i, femInteriorBasis_mem_femSpaceV n r i⟩

/-- Unfolded definition of `femStiffnessMatrix` via `Matrix.galerkinStiffness`. -/
theorem femStiffnessMatrix_def (n r : ℕ) [NeZero n] [NeZero r] :
    femStiffnessMatrix n r = Matrix.galerkinStiffness (femEnergyForm n r)
      fun i ↦ ⟨femInteriorBasis n r i, femInteriorBasis_mem_femSpaceV n r i⟩ := by rfl

/-- Entrywise formula `(K_n^{(r)})_{i, j} = a(φ_j^{n, r}, φ_i^{n, r})`. -/
@[simp, grind =] theorem femStiffnessMatrix_apply (n r : ℕ) [NeZero n] [NeZero r]
    (i j : Fin (n * r - 1)) :
    femStiffnessMatrix n r i j = femEnergyForm n r
      ⟨femInteriorBasis n r j, femInteriorBasis_mem_femSpaceV n r j⟩
      ⟨femInteriorBasis n r i, femInteriorBasis_mem_femSpaceV n r i⟩ := by rfl

/-- Integral-derivative representation of `femStiffnessMatrix n r i j`. -/
theorem femStiffnessMatrix_eq_integral_deriv (n r : ℕ) [NeZero n] [NeZero r]
    (i j : Fin (n * r - 1)) :
    femStiffnessMatrix n r i j = ∫ x in (0 : ℝ)..1,
      deriv (femExtend (femInteriorBasis n r j)) x *
        deriv (femExtend (femInteriorBasis n r i)) x :=
  femEnergyForm_eq_integral_deriv n r _ _

/-- Symmetry of `femStiffnessMatrix n r`. -/
theorem isSymm_femStiffnessMatrix (n r : ℕ) [NeZero n] [NeZero r] :
    (femStiffnessMatrix n r).IsSymm :=
  Matrix.isSymm_galerkinStiffness _ (femEnergyForm_symm n r)

/-- Strict symmetric positive definiteness of `femStiffnessMatrix n r`. -/
theorem posDef_femStiffnessMatrix (n r : ℕ) [NeZero n] [NeZero r] :
    (femStiffnessMatrix n r).PosDef := by
  let Φ : Fin (n * r - 1) → femSpaceV n r :=
    fun i ↦ ⟨femInteriorBasis n r i, femInteriorBasis_mem_femSpaceV n r i⟩
  have hli : LinearIndependent ℝ Φ := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hc' := congrArg (femSpaceV n r).subtype hc
    rw [map_sum, map_zero] at hc'; simp only [map_smul, Submodule.subtype_apply, Φ] at hc'
    exact Fintype.linearIndependent_iff.mp (linearIndependent_femInteriorBasis n r) c hc' i
  refine Matrix.posDef_galerkinStiffness hli
    (fun u _ v _ ↦ femEnergyForm_symm n r u v) one_pos fun w hw ↦ ?_
  rw [one_mul]
  have hw0 : w.1 ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by
    refine Submodule.span_induction ?_ rfl
      (fun x y _ _ hx hy ↦ by change x.1 _ + y.1 _ = 0; rw [hx, hy, add_zero])
      (fun c x _ hx ↦ by change c * x.1 _ = 0; rw [hx, mul_zero]) hw
    rintro _ ⟨i, rfl⟩
    exact (mem_femSpaceW_iff.mp (femInteriorBasis_mem_femSpaceW n r i)).2.1
  exact norm_sq_le_femEnergyForm_of_eval_zero n r w hw0

/-- Right-hand side $L^2(0, 1)$ pairing $\langle \psi, v \rangle = \int_0^1 \psi(x) v(x)\,dx$. -/
noncomputable def femLoadPairing (ψ : ℝ → ℝ) (v : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  ∫ x in (0 : ℝ)..1, ψ x * femExtend v x
/-- Unfolded definition of `femLoadPairing`. -/
theorem femLoadPairing_def (ψ : ℝ → ℝ) (v : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    femLoadPairing ψ v = ∫ x in (0 : ℝ)..1, ψ x * femExtend v x := by rfl

/-- Right-hand side Galerkin load vector $\mathbf{b}_i = \langle \psi, \phi_i^{n, r} \rangle$. -/
noncomputable def femLoadVec (n r : ℕ) [NeZero n] [NeZero r] (ψ : ℝ → ℝ) :
    Fin (n * r - 1) → ℝ := fun i ↦ femLoadPairing ψ (femInteriorBasis n r i)
/-- Entrywise formula for `femLoadVec`. -/
@[simp] theorem femLoadVec_apply (n r : ℕ) [NeZero n] [NeZero r] (ψ : ℝ → ℝ)
    (i : Fin (n * r - 1)) :
    femLoadVec n r ψ i = femLoadPairing ψ (femInteriorBasis n r i) := by rfl

/-- Equivalence between the discrete Galerkin variational problem on $W_n^{(r)}$ and the linear
system $K_n^{(r)} \mathbf{u} = \mathbf{b}$. -/
theorem femVariational_iff_mulVec (n r : ℕ) [NeZero n] [NeZero r] {ψ : ℝ → ℝ}
    (hψ : IntervalIntegrable ψ MeasureTheory.volume 0 1) (u : Fin (n * r - 1) → ℝ) :
    (∀ v : femSpaceW n r,
      femEnergyForm n r
        ⟨(∑ j, u j • femInteriorBasisW n r j : femSpaceW n r).1,
          femSpaceW_le_femSpaceV n r (∑ j, u j • femInteriorBasisW n r j).2⟩
        ⟨v.1, femSpaceW_le_femSpaceV n r v.2⟩ = femLoadPairing ψ v.1) ↔
      femStiffnessMatrix n r *ᵥ u = femLoadVec n r ψ := by
  let Φ : Fin (n * r - 1) → femSpaceV n r :=
    fun i ↦ ⟨femInteriorBasis n r i, femInteriorBasis_mem_femSpaceV n r i⟩
  have hu_eq : (⟨(∑ j, u j • femInteriorBasisW n r j : femSpaceW n r).1,
      femSpaceW_le_femSpaceV n r (∑ j, u j • femInteriorBasisW n r j).2⟩ : femSpaceV n r) =
      ∑ j, u j • Φ j := by
    ext x; simp [Φ, ContinuousMap.coe_sum]
  refine ⟨fun hvar ↦ funext fun i ↦ ?_, fun hsys v ↦ ?_⟩
  · have hi := hvar (femInteriorBasisW n r i)
    have hΦi : (⟨(femInteriorBasisW n r i).1,
        femSpaceW_le_femSpaceV n r (femInteriorBasisW n r i).2⟩ : femSpaceV n r) = Φ i := by
      ext x; simp [Φ]
    rw [hu_eq, hΦi, ← Matrix.mulVec_galerkinStiffness_apply (femEnergyForm n r) Φ u i] at hi
    simpa [femStiffnessMatrix_def, Φ, femLoadVec_apply] using hi
  · let c := (femInteriorBasisW n r).repr v
    have hv_sum : v.1 = ∑ i, c i • femInteriorBasis n r i := by
      have hv := congrArg (femSpaceW n r).subtype ((femInteriorBasisW n r).sum_repr v)
      rw [map_sum] at hv; simpa [Submodule.subtype_apply] using hv.symm
    have hvV : (⟨v.1, femSpaceW_le_femSpaceV n r v.2⟩ : femSpaceV n r) = ∑ i, c i • Φ i := by
      ext x; simp [hv_sum, Φ, ContinuousMap.coe_sum]
    rw [hu_eq, hvV, ← Matrix.dotProduct_mulVec_galerkinStiffness, ← femStiffnessMatrix_def, hsys,
      femLoadPairing_def, hv_sum]
    have hint : ∀ i : Fin (n * r - 1), IntervalIntegrable
        (fun x ↦ c i * (ψ x * femExtend (femInteriorBasis n r i) x))
        MeasureTheory.volume 0 1 := fun i ↦
      (hψ.mul_continuousOn
        ((femInteriorBasis n r i).continuous.comp continuous_projIcc).continuousOn).const_mul (c i)
    have hrew : (fun x : ℝ ↦ ψ x * femExtend (∑ i, c i • femInteriorBasis n r i) x) =
        fun x : ℝ ↦ ∑ i, c i * (ψ x * femExtend (femInteriorBasis n r i) x) := by
      funext x; simp only [femExtend_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl
        fun i _ ↦ by ring
    rw [hrew, intervalIntegral.integral_finsetSum fun i _ ↦ hint i, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [intervalIntegral.integral_const_mul, femLoadVec_apply, femLoadPairing_def]

/-- Unique solvability of the discrete Galerkin variational problem on $W_n^{(r)}$. -/
theorem existsUnique_femVariational_solution (n r : ℕ) [NeZero n] [NeZero r] {ψ : ℝ → ℝ}
    (hψ : IntervalIntegrable ψ MeasureTheory.volume 0 1) :
    ∃! u : femSpaceW n r, ∀ v : femSpaceW n r,
      femEnergyForm n r ⟨u.1, femSpaceW_le_femSpaceV n r u.2⟩
        ⟨v.1, femSpaceW_le_femSpaceV n r v.2⟩ = femLoadPairing ψ v.1 := by
  have hK_unit : IsUnit (femStiffnessMatrix n r) := (posDef_femStiffnessMatrix n r).isUnit
  have hinj : Function.Injective (femStiffnessMatrix n r).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hK_unit
  let u_vec : Fin (n * r - 1) → ℝ := (femStiffnessMatrix n r)⁻¹ *ᵥ femLoadVec n r ψ
  have hu_sys : femStiffnessMatrix n r *ᵥ u_vec = femLoadVec n r ψ := by
    rw [show u_vec = (femStiffnessMatrix n r)⁻¹ *ᵥ femLoadVec n r ψ from rfl,
      Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((femStiffnessMatrix n r).isUnit_iff_isUnit_det.mp hK_unit),
      Matrix.one_mulVec]
  let uW : femSpaceW n r := ∑ j, u_vec j • femInteriorBasisW n r j
  refine ⟨uW, (femVariational_iff_mulVec n r hψ u_vec).mpr hu_sys, fun w hw ↦ ?_⟩
  let w_vec := (femInteriorBasisW n r).repr w
  have hw_eq : w = ∑ j, w_vec j • femInteriorBasisW n r j :=
    ((femInteriorBasisW n r).sum_repr w).symm
  rw [hw_eq] at hw
  have hw_sys := (femVariational_iff_mulVec n r hψ w_vec).mp hw
  have hvec_eq : w_vec = u_vec := hinj (hw_sys.trans hu_sys.symm)
  rw [hw_eq, hvec_eq]

end EnergyAndStiffness

/-! ### 2. Reference Element Stiffness, Symbol $\mathbf{f}_{\mathbb{Q}_r}$, and Toeplitz Cut -/

section SymbolAndToeplitzCut

/-- Reference element stiffness matrix
$E_{i, j}^{(r)} = \int_0^1 (\ell_i^{(r)})'(t) (\ell_j^{(r)})'(t)\,dt$ on `[0, 1]`. -/
noncomputable def refElemStiffness (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  of fun i j ↦ ∫ t in (0 : ℝ)..1,
    (refLagrangePoly r i).derivative.eval t * (refLagrangePoly r j).derivative.eval t
/-- Unfolded definition of `refElemStiffness`. -/
theorem refElemStiffness_def (r : ℕ) :
    refElemStiffness r = of fun i j ↦ ∫ t in (0 : ℝ)..1,
      (refLagrangePoly r i).derivative.eval t * (refLagrangePoly r j).derivative.eval t := by rfl
/-- Entrywise formula for `refElemStiffness`. -/
@[simp, grind =] theorem refElemStiffness_apply (r : ℕ) (i j : Fin (r + 1)) :
    refElemStiffness r i j = ∫ t in (0 : ℝ)..1,
      (refLagrangePoly r i).derivative.eval t * (refLagrangePoly r j).derivative.eval t := by rfl

/-- Symmetry of `refElemStiffness r`. -/
theorem isSymm_refElemStiffness (r : ℕ) : (refElemStiffness r).IsSymm :=
  IsSymm.ext fun i j ↦ by simp only [refElemStiffness_apply, mul_comm]

/-- Transpose invariance `(refElemStiffness r)ᵀ = refElemStiffness r`. -/
@[simp] theorem refElemStiffness_transpose (r : ℕ) :
    (refElemStiffness r)ᵀ = refElemStiffness r := isSymm_refElemStiffness r

/-- Universal lower bound `1 ≤ refElemStiffness r 0 0` for `r ≥ 1`. -/
theorem one_le_refElemStiffness_zero_zero (r : ℕ) [NeZero r] :
    1 ≤ refElemStiffness r 0 0 := by
  have h := sq_eval_sub_le_integral_deriv_sq (refLagrangePoly r 0) le_rfl zero_le_one le_rfl
  have h01 : (0 : Fin (r + 1)) ≠ Fin.last r :=
    fun heq ↦ NeZero.ne r (by simpa [Fin.val_last] using (congrArg Fin.val heq).symm)
  simp only [refLagrangePoly_eval_one, refLagrangePoly_eval_zero, h01, ↓reduceIte] at h
  simpa [refElemStiffness_apply, sq] using h

/-- Diagonal block $a_0 \in \mathbb{C}^{r \times r}$ of the generating symbol
$\mathbf{f}_{\mathbb{Q}_r}$. -/
noncomputable def lagrangeStiffnessA0 (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  of fun α β ↦ ((refElemStiffness r α.succ β.succ +
    if α.val + 1 = r ∧ β.val + 1 = r then refElemStiffness r 0 0 else 0 : ℝ) : ℂ)
/-- Unfolded definition of `lagrangeStiffnessA0`. -/
theorem lagrangeStiffnessA0_def (r : ℕ) :
    lagrangeStiffnessA0 r = of fun α β ↦ ((refElemStiffness r α.succ β.succ +
      if α.val + 1 = r ∧ β.val + 1 = r then refElemStiffness r 0 0 else 0 : ℝ) : ℂ) := by rfl
/-- Entrywise formula for `lagrangeStiffnessA0`. -/
@[simp, grind =] theorem lagrangeStiffnessA0_apply (r : ℕ) (α β : Fin r) :
    lagrangeStiffnessA0 r α β = ((refElemStiffness r α.succ β.succ +
      if α.val + 1 = r ∧ β.val + 1 = r then refElemStiffness r 0 0 else 0 : ℝ) : ℂ) := by rfl

/-- Hermitian symmetry of `lagrangeStiffnessA0 r`. -/
theorem isHermitian_lagrangeStiffnessA0 (r : ℕ) : (lagrangeStiffnessA0 r).IsHermitian := by
  ext α β
  rw [conjTranspose_apply, lagrangeStiffnessA0_apply, lagrangeStiffnessA0_apply, Complex.star_def,
    Complex.conj_ofReal, (isSymm_refElemStiffness r).apply β.succ α.succ]
  by_cases h1 : α.val + 1 = r <;> by_cases h2 : β.val + 1 = r <;> simp [h1, h2]

/-- Subdiagonal inter-element coupling block $a_1 \in \mathbb{C}^{r \times r}$ of
$\mathbf{f}_{\mathbb{Q}_r}$. -/
noncomputable def lagrangeStiffnessA1 (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  of fun α β ↦ if β.val + 1 = r then (refElemStiffness r α.succ 0 : ℂ) else 0
/-- Unfolded definition of `lagrangeStiffnessA1`. -/
theorem lagrangeStiffnessA1_def (r : ℕ) :
    lagrangeStiffnessA1 r =
      of fun α β ↦ if β.val + 1 = r then (refElemStiffness r α.succ 0 : ℂ) else 0 := by rfl
/-- Entrywise formula for `lagrangeStiffnessA1`. -/
@[simp, grind =] theorem lagrangeStiffnessA1_apply (r : ℕ) (α β : Fin r) :
    lagrangeStiffnessA1 r α β =
      if β.val + 1 = r then (refElemStiffness r α.succ 0 : ℂ) else 0 := by rfl

private lemma conjTranspose_lagrangeStiffnessA1 (r : ℕ) :
    (lagrangeStiffnessA1 r)ᴴ = (lagrangeStiffnessA1 r)ᵀ := by
  ext α β; simp only [conjTranspose_apply, transpose_apply, lagrangeStiffnessA1_apply]
  split_ifs <;> simp

private lemma conjTranspose_transpose_lagrangeStiffnessA1 (r : ℕ) :
    ((lagrangeStiffnessA1 r)ᵀ)ᴴ = lagrangeStiffnessA1 r := by
  ext α β; simp only [conjTranspose_apply, transpose_apply, lagrangeStiffnessA1_apply]
  split_ifs <;> simp

/-- Matrix-valued generating symbol
$\mathbf{f}_{\mathbb{Q}_r}(\theta) = a_0 + a_1 e^{i\theta} + a_1^T e^{-i\theta}$. -/
noncomputable def lagrangeStiffnessSymbol (r : ℕ) (θ : ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  lagrangeStiffnessA0 r + Complex.exp (Complex.I * (θ : ℂ)) • lagrangeStiffnessA1 r +
    Complex.exp (-Complex.I * (θ : ℂ)) • (lagrangeStiffnessA1 r)ᵀ
/-- Unfolded function definition of `lagrangeStiffnessSymbol`. -/
theorem lagrangeStiffnessSymbol_def (r : ℕ) :
    lagrangeStiffnessSymbol r = fun (θ : ℝ) ↦ lagrangeStiffnessA0 r +
      Complex.exp (Complex.I * (θ : ℂ)) • lagrangeStiffnessA1 r +
      Complex.exp (-Complex.I * (θ : ℂ)) • (lagrangeStiffnessA1 r)ᵀ := by rfl
/-- Pointwise formula for `lagrangeStiffnessSymbol`. -/
theorem lagrangeStiffnessSymbol_apply (r : ℕ) (θ : ℝ) (α β : Fin r) :
    lagrangeStiffnessSymbol r θ α β = lagrangeStiffnessA0 r α β +
      Complex.exp (Complex.I * (θ : ℂ)) * lagrangeStiffnessA1 r α β +
      Complex.exp (-Complex.I * (θ : ℂ)) * (lagrangeStiffnessA1 r)ᵀ α β := by
  simp [lagrangeStiffnessSymbol, smul_eq_mul]

/-- Indexed matrix Fourier coefficients of `lagrangeStiffnessSymbol r` on `ℤ`. -/
noncomputable def lagrangeStiffnessCoeff (r : ℕ) (k : ℤ) : Matrix (Fin r) (Fin r) ℂ :=
  if k = 0 then lagrangeStiffnessA0 r
  else if k = 1 then lagrangeStiffnessA1 r
  else if k = -1 then (lagrangeStiffnessA1 r)ᵀ
  else 0

/-- Unfolded definition of `lagrangeStiffnessCoeff`. -/
theorem lagrangeStiffnessCoeff_def (r : ℕ) (k : ℤ) :
    lagrangeStiffnessCoeff r k =
      if k = 0 then lagrangeStiffnessA0 r
      else if k = 1 then lagrangeStiffnessA1 r
      else if k = -1 then (lagrangeStiffnessA1 r)ᵀ
      else 0 := by rfl

/-- Representation of `lagrangeStiffnessSymbol r` as a matrix trigonometric polynomial supported on
`{-1, 0, 1}`. -/
theorem lagrangeStiffnessSymbol_eq_sum_trigPoly (r : ℕ) (θ : ℝ) :
    lagrangeStiffnessSymbol r θ = ∑ k ∈ ({-1, 0, 1} : Finset ℤ),
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) • lagrangeStiffnessCoeff r k := by
  have hsum : ∑ k ∈ ({-1, 0, 1} : Finset ℤ),
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) • lagrangeStiffnessCoeff r k =
      Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (θ : ℂ)) • lagrangeStiffnessCoeff r (-1) +
      (Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (θ : ℂ)) • lagrangeStiffnessCoeff r 0 +
        Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ)) • lagrangeStiffnessCoeff r 1) := by
    simp
  rw [hsum, lagrangeStiffnessSymbol]; simp only [lagrangeStiffnessCoeff]; norm_num; abel

/-- Continuity of `lagrangeStiffnessSymbol r`. -/
theorem continuous_lagrangeStiffnessSymbol (r : ℕ) : Continuous (lagrangeStiffnessSymbol r) := by
  rw [lagrangeStiffnessSymbol_def]; fun_prop

/-- `2π`-periodicity of `lagrangeStiffnessSymbol r`. -/
theorem periodic_lagrangeStiffnessSymbol (r : ℕ) :
    Function.Periodic (lagrangeStiffnessSymbol r) (2 * Real.pi) := fun θ ↦ by
  simp only [lagrangeStiffnessSymbol]
  have h1 : Complex.exp (Complex.I * (((θ + 2 * Real.pi : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [show Complex.I * (((θ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.I * (θ : ℂ) + 2 * ↑Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h2 : Complex.exp (-Complex.I * (((θ + 2 * Real.pi : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * (θ : ℂ)) := by
    rw [show -Complex.I * (((θ + 2 * Real.pi : ℝ) : ℂ)) =
        -Complex.I * (θ : ℂ) + (-1 : ℤ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h1, h2]

/-- Pointwise Hermitian symmetry of `lagrangeStiffnessSymbol r θ`. -/
theorem isHermitian_lagrangeStiffnessSymbol (r : ℕ) (θ : ℝ) :
    (lagrangeStiffnessSymbol r θ).IsHermitian := by
  rw [IsHermitian, lagrangeStiffnessSymbol, conjTranspose_add, conjTranspose_add,
    conjTranspose_smul, conjTranspose_smul, (isHermitian_lagrangeStiffnessA0 r).eq,
    conjTranspose_lagrangeStiffnessA1, conjTranspose_transpose_lagrangeStiffnessA1]
  have hc1 : star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-Complex.I * (θ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  have hc2 : star (Complex.exp (-Complex.I * (θ : ℂ))) = Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  rw [hc1, hc2]; abel

/-- Exact Fourier coefficients of `lagrangeStiffnessSymbol r`. -/
@[simp] theorem symbolFourierCoeff_lagrangeStiffnessSymbol (r : ℕ) (j : ℤ) :
    symbolFourierCoeff (lagrangeStiffnessSymbol r) j = lagrangeStiffnessCoeff r j := by
  rw [show lagrangeStiffnessSymbol r = fun (θ : ℝ) ↦ ∑ k ∈ ({-1, 0, 1} : Finset ℤ),
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) • lagrangeStiffnessCoeff r k from
    funext (lagrangeStiffnessSymbol_eq_sum_trigPoly r), symbolFourierCoeff_trigPoly]
  by_cases hj : j ∈ ({-1, 0, 1} : Finset ℤ)
  · simp [hj]
  · simp only [hj, ↓reduceIte, lagrangeStiffnessCoeff]
    have h1 : j ≠ -1 := fun h ↦ hj (by simp [h])
    have h0 : j ≠ 0 := fun h ↦ hj (by simp [h])
    have hp1 : j ≠ 1 := fun h ↦ hj (by simp [h])
    simp [h0, hp1, h1]

/-- Block-entrywise evaluation of `blockToeplitz n (lagrangeStiffnessSymbol r)`. -/
theorem blockToeplitz_lagrangeStiffnessSymbol_apply (n r : ℕ) (m₁ m₂ : Fin n) (α β : Fin r) :
    blockToeplitz n (lagrangeStiffnessSymbol r) (m₁, α) (m₂, β) =
      lagrangeStiffnessCoeff r ((m₁.val : ℤ) - (m₂.val : ℤ)) α β := by
  rw [blockToeplitz_apply, symbolFourierCoeff_lagrangeStiffnessSymbol]

private lemma inv_mul_elem_stiffness (n r : ℕ) [NeZero n]
    (I J : Fin (n * r + 1)) (m : Fin n) :
    (n : ℝ)⁻¹ * (∫ x in ((m.val : ℝ) / (n : ℝ))..(((m.val : ℝ) + 1) / (n : ℝ)),
        (femNodalElemPoly n r I m).derivative.eval x *
          (femNodalElemPoly n r J m).derivative.eval x) =
      if h : (m.val * r ≤ I.val ∧ I.val ≤ m.val * r + r) ∧
             (m.val * r ≤ J.val ∧ J.val ≤ m.val * r + r) then
        refElemStiffness r ⟨I.val - m.val * r, by omega⟩ ⟨J.val - m.val * r, by omega⟩
      else 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let q : Polynomial ℝ := Polynomial.C (n : ℝ) * Polynomial.X - Polynomial.C (m.val : ℝ)
  have hq_deriv : q.derivative = Polynomial.C (n : ℝ) := by simp [q, Polynomial.derivative_sub]
  by_cases hI : m.val * r ≤ I.val ∧ I.val ≤ m.val * r + r
  · by_cases hJ : m.val * r ≤ J.val ∧ J.val ≤ m.val * r + r
    · simp only [hI, hJ, and_self, ↓reduceDIte]
      let kI : Fin (r + 1) := ⟨I.val - m.val * r, by omega⟩
      let kJ : Fin (r + 1) := ⟨J.val - m.val * r, by omega⟩
      have hpI : femNodalElemPoly n r I m = (refLagrangePoly r kI).comp q := by
        simp [femNodalElemPoly_def, hI, kI, q]
      have hpJ : femNodalElemPoly n r J m = (refLagrangePoly r kJ).comp q := by
        simp [femNodalElemPoly_def, hJ, kJ, q]
      let g : ℝ → ℝ := fun t ↦
        (refLagrangePoly r kI).derivative.eval t * (refLagrangePoly r kJ).derivative.eval t
      have hrew : (fun x : ℝ ↦ (femNodalElemPoly n r I m).derivative.eval x *
            (femNodalElemPoly n r J m).derivative.eval x) =
          fun x : ℝ ↦ (n : ℝ) ^ 2 * g ((n : ℝ) * x - (m.val : ℝ)) := by
        funext x; rw [hpI, hpJ, Polynomial.derivative_comp, Polynomial.derivative_comp, hq_deriv]
        simp only [q, g, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub,
          Polynomial.eval_C, Polynomial.eval_X]; ring
      rw [hrew, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_sub g hn (m.val : ℝ)]
      have h0 : (n : ℝ) * ((m.val : ℝ) / (n : ℝ)) - (m.val : ℝ) = 0 := by field_simp [hn]; ring
      have h1 : (n : ℝ) * (((m.val : ℝ) + 1) / (n : ℝ)) - (m.val : ℝ) = 1 := by
        field_simp [hn]; ring
      rw [h0, h1, smul_eq_mul, refElemStiffness_apply]; dsimp only [g, kI, kJ]; field_simp [hn]
    · simp [hI, hJ, femNodalElemPoly_def]
  · simp [hI, femNodalElemPoly_def]

/-- Exact principal-submatrix identity $(n^{-1} K_n^{(r)}) = [T_n(\mathbf{f}_{\mathbb{Q}_r})]_-$
for every mesh size $n \ge 1$ and polynomial degree $r \ge 1$. -/
theorem femStiffnessMatrix_inv_smul_eq_blockToeplitz_submatrix (n r : ℕ) [NeZero n] [NeZero r] :
    (((n : ℝ)⁻¹ • femStiffnessMatrix n r).map Complex.ofReal) =
      (reindex finProdFinEquiv finProdFinEquiv
        (blockToeplitz n (lagrangeStiffnessSymbol r))).submatrix
        (fun i : Fin (n * r - 1) ↦ ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩)
        (fun j : Fin (n * r - 1) ↦ ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩) := by
  ext i j
  let i' : Fin (n * r) := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  let j' : Fin (n * r) := ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩
  let m₁ : Fin n := (finProdFinEquiv.symm i').1
  let α : Fin r := (finProdFinEquiv.symm i').2
  let m₂ : Fin n := (finProdFinEquiv.symm j').1
  let β : Fin r := (finProdFinEquiv.symm j').2
  have hi_eq : finProdFinEquiv (m₁, α) = i' := finProdFinEquiv.apply_symm_apply i'
  have hj_eq : finProdFinEquiv (m₂, β) = j' := finProdFinEquiv.apply_symm_apply j'
  let I := femInteriorIndex i
  let J := femInteriorIndex j
  have hI_val : I.val = m₁.val * r + α.val + 1 := by
    have hv : α.val + r * m₁.val = i.val := by
      simpa [finProdFinEquiv, i'] using congrArg Fin.val hi_eq
    rw [femInteriorIndex_val, ← hv]; ring
  have hJ_val : J.val = m₂.val * r + β.val + 1 := by
    have hv : β.val + r * m₂.val = j.val := by
      simpa [finProdFinEquiv, j'] using congrArg Fin.val hj_eq
    rw [femInteriorIndex_val, ← hv]; ring
  have hm₁_next : α.val + 1 = r → m₁.val + 1 < n := fun hα ↦ by
    have hlt : I.val < n * r := by rw [femInteriorIndex_val]; have := i.isLt; omega
    have hmul : (m₁.val + 1) * r < n * r := by nlinarith [hI_val, hα, hlt]
    exact Nat.lt_of_mul_lt_mul_right hmul
  change (((n : ℝ)⁻¹ * femStiffnessMatrix n r i j : ℝ) : ℂ) =
    blockToeplitz n (lagrangeStiffnessSymbol r) (m₁, α) (m₂, β)
  rw [blockToeplitz_lagrangeStiffnessSymbol_apply, femStiffnessMatrix_apply, femEnergyForm_symm,
    femEnergyForm_apply, Finset.mul_sum]
  let term : Fin n → ℝ := fun m ↦
    if h : (m.val * r ≤ I.val ∧ I.val ≤ m.val * r + r) ∧
           (m.val * r ≤ J.val ∧ J.val ≤ m.val * r + r) then
      refElemStiffness r ⟨I.val - m.val * r, by omega⟩ ⟨J.val - m.val * r, by omega⟩
    else 0
  have hterm_eq : ∀ m : Fin n, (n : ℝ)⁻¹ * (∫ x in ((m.val : ℝ) / (n : ℝ))..(((m.val : ℝ) + 1) /
        (n : ℝ)), (elemPoly n r m ⟨femInteriorBasis n r i,
          femInteriorBasis_mem_femSpaceV n r i⟩).derivative.eval x *
          (elemPoly n r m ⟨femInteriorBasis n r j,
            femInteriorBasis_mem_femSpaceV n r j⟩).derivative.eval x) = term m := fun m ↦ by
    simp only [femInteriorBasis_eq, elemPoly_femNodalBasis]
    exact inv_mul_elem_stiffness n r I J m
  simp_rw [hterm_eq]
  have hsuppI : ∀ m : Fin n, m.val * r ≤ I.val ∧ I.val ≤ m.val * r + r →
      m.val = m₁.val ∨ (m.val = m₁.val + 1 ∧ α.val + 1 = r) := fun m hm ↦ by
    rw [hI_val] at hm; have hα := α.isLt
    rcases lt_trichotomy m.val m₁.val with hlt | heq | hgt
    · exfalso; have : m.val + 1 ≤ m₁.val := hlt; nlinarith
    · exact Or.inl heq
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq1 | hgt1
      · exact Or.inr ⟨heq1.symm, by nlinarith⟩
      · exfalso; have : m₁.val + 2 ≤ m.val := hgt1; nlinarith
  have hsuppJ : ∀ m : Fin n, m.val * r ≤ J.val ∧ J.val ≤ m.val * r + r →
      m.val = m₂.val ∨ (m.val = m₂.val + 1 ∧ β.val + 1 = r) := fun m hm ↦ by
    rw [hJ_val] at hm; have hβ := β.isLt
    rcases lt_trichotomy m.val m₂.val with hlt | heq | hgt
    · exfalso; have : m.val + 1 ≤ m₂.val := hlt; nlinarith
    · exact Or.inl heq
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq1 | hgt1
      · exact Or.inr ⟨heq1.symm, by nlinarith⟩
      · exfalso; have : m₂.val + 2 ≤ m.val := hgt1; nlinarith
  by_cases hd0 : m₁.val = m₂.val
  · have hcoeff0 : lagrangeStiffnessCoeff r ((m₁.val : ℤ) - (m₂.val : ℤ)) α β =
        lagrangeStiffnessA0 r α β := by rw [hd0]; simp [lagrangeStiffnessCoeff]
    rw [hcoeff0, lagrangeStiffnessA0_apply]
    have hm1_val : term m₁ = refElemStiffness r α.succ β.succ := by
      have hcond : (m₁.val * r ≤ I.val ∧ I.val ≤ m₁.val * r + r) ∧
          (m₁.val * r ≤ J.val ∧ J.val ≤ m₁.val * r + r) := by
        rw [hI_val, hJ_val, ← hd0]; have := α.isLt; have := β.isLt; omega
      dsimp only [term]; simp only [hcond]
      exact congrArg₂ (refElemStiffness r)
        (Fin.ext (by dsimp; rw [hI_val]; omega))
        (Fin.ext (by dsimp; rw [hJ_val, ← hd0]; omega))
    by_cases hαβ : α.val + 1 = r ∧ β.val + 1 = r
    · let m₁' : Fin n := ⟨m₁.val + 1, hm₁_next hαβ.1⟩
      have hne : m₁ ≠ m₁' := fun h ↦ by have := congrArg Fin.val h; dsimp [m₁'] at this; omega
      have hm1'_val : term m₁' = refElemStiffness r 0 0 := by
        have hcond : (m₁'.val * r ≤ I.val ∧ I.val ≤ m₁'.val * r + r) ∧
            (m₁'.val * r ≤ J.val ∧ J.val ≤ m₁'.val * r + r) := by
          dsimp [m₁']; rw [hI_val, hJ_val, ← hd0, Nat.add_mul, one_mul]; omega
        dsimp only [term]; simp only [hcond]
        exact congrArg₂ (refElemStiffness r)
          (Fin.ext (by dsimp [m₁']; rw [hI_val, Nat.add_mul, one_mul]; omega))
          (Fin.ext (by dsimp [m₁']; rw [hJ_val, ← hd0, Nat.add_mul, one_mul]; omega))
      rw [← Finset.sum_subset (Finset.subset_univ ({m₁, m₁'} : Finset (Fin n)))]
      · rw [Finset.sum_pair hne, hm1_val, hm1'_val]; simp [hαβ]
      · intro m _ hm; dsimp only [term]; split_ifs with h
        · exfalso; rcases hsuppI m h.1 with hmI | ⟨hmI, -⟩
          · exact hm (by simp [Fin.ext hmI])
          · exact hm (by simp [show m = m₁' from Fin.ext hmI])
        · rfl
    · rw [Finset.sum_eq_single m₁]
      · rw [hm1_val]; simp [hαβ]
      · intro m _ hm; dsimp only [term]; split_ifs with h
        · exfalso
          rcases hsuppI m h.1 with hmI | ⟨hmI, hα⟩
          · exact hm (Fin.ext hmI)
          · rcases hsuppJ m h.2 with hmJ | ⟨-, hβ⟩
            · omega
            · exact hαβ ⟨hα, hβ⟩
        · rfl
      · intro habs; exact absurd (Finset.mem_univ m₁) habs
  · by_cases hd1 : m₁.val = m₂.val + 1
    · have hcoeff1 : lagrangeStiffnessCoeff r ((m₁.val : ℤ) - (m₂.val : ℤ)) α β =
          lagrangeStiffnessA1 r α β := by
        have : (m₁.val : ℤ) - (m₂.val : ℤ) = 1 := by omega
        simp [lagrangeStiffnessCoeff, this]
      rw [hcoeff1, lagrangeStiffnessA1_apply, Finset.sum_eq_single m₁]
      · by_cases hβ : β.val + 1 = r
        · have hm1_val : term m₁ = refElemStiffness r α.succ 0 := by
            have hcond : (m₁.val * r ≤ I.val ∧ I.val ≤ m₁.val * r + r) ∧
                (m₁.val * r ≤ J.val ∧ J.val ≤ m₁.val * r + r) := by
              have := α.isLt; rw [hI_val, hJ_val, hd1, Nat.add_mul, one_mul]; omega
            dsimp only [term]; simp only [hcond]
            exact congrArg₂ (refElemStiffness r)
              (Fin.ext (by dsimp; rw [hI_val]; omega))
              (Fin.ext (by dsimp; rw [hJ_val, hd1, Nat.add_mul, one_mul]; omega))
          rw [hm1_val]; simp only [hβ, ↓reduceIte]
        · have hnot : ¬ ((m₁.val * r ≤ I.val ∧ I.val ≤ m₁.val * r + r) ∧
              (m₁.val * r ≤ J.val ∧ J.val ≤ m₁.val * r + r)) := fun h ↦ by
            rcases hsuppJ m₁ h.2 with hmJ | ⟨-, hβ'⟩
            · omega
            · exact hβ hβ'
          dsimp only [term]; simp only [hnot, ↓reduceDIte, hβ, ↓reduceIte, Complex.ofReal_zero]
      · intro m _ hm; dsimp only [term]; split_ifs with h
        · exfalso
          rcases hsuppI m h.1 with hmI | ⟨hmI, -⟩ <;> rcases hsuppJ m h.2 with hmJ | ⟨hmJ, -⟩
          · exact hm (Fin.ext hmI)
          · exact hm (Fin.ext hmI)
          · omega
          · omega
        · rfl
      · intro habs; exact absurd (Finset.mem_univ m₁) habs
    · by_cases hdm1 : m₂.val = m₁.val + 1
      · have hcoeffm1 : lagrangeStiffnessCoeff r ((m₁.val : ℤ) - (m₂.val : ℤ)) α β =
            (lagrangeStiffnessA1 r)ᵀ α β := by
          have : (m₁.val : ℤ) - (m₂.val : ℤ) = -1 := by omega
          simp [lagrangeStiffnessCoeff, this]
        rw [hcoeffm1, transpose_apply, lagrangeStiffnessA1_apply, Finset.sum_eq_single m₂]
        · by_cases hα : α.val + 1 = r
          · have hm2_val : term m₂ = refElemStiffness r β.succ 0 := by
              have hcond : (m₂.val * r ≤ I.val ∧ I.val ≤ m₂.val * r + r) ∧
                  (m₂.val * r ≤ J.val ∧ J.val ≤ m₂.val * r + r) := by
                have := β.isLt; rw [hI_val, hJ_val, hdm1, Nat.add_mul, one_mul]; omega
              have hsym : refElemStiffness r β.succ 0 = refElemStiffness r 0 β.succ := by
                simpa [transpose_apply] using
                  (congr_fun (congr_fun (isSymm_refElemStiffness r).eq β.succ) 0).symm
              rw [hsym]; dsimp only [term]; simp only [hcond]
              exact congrArg₂ (refElemStiffness r)
                (Fin.ext (by dsimp; rw [hI_val, hdm1, Nat.add_mul, one_mul]; omega))
                (Fin.ext (by dsimp; rw [hJ_val]; omega))
            rw [hm2_val]; simp only [hα, ↓reduceIte]
          · have hnot : ¬ ((m₂.val * r ≤ I.val ∧ I.val ≤ m₂.val * r + r) ∧
                (m₂.val * r ≤ J.val ∧ J.val ≤ m₂.val * r + r)) := fun h ↦ by
              rcases hsuppI m₂ h.1 with hmI | ⟨-, hα'⟩
              · omega
              · exact hα hα'
            dsimp only [term]; simp only [hnot, ↓reduceDIte, hα, ↓reduceIte, Complex.ofReal_zero]
        · intro m _ hm; dsimp only [term]; split_ifs with h
          · exfalso
            rcases hsuppI m h.1 with hmI | ⟨hmI, -⟩ <;> rcases hsuppJ m h.2 with hmJ | ⟨hmJ, -⟩
            · omega
            · omega
            · exact hm (Fin.ext hmJ)
            · omega
          · rfl
        · intro habs; exact absurd (Finset.mem_univ m₂) habs
      · have hcoeff_far : lagrangeStiffnessCoeff r ((m₁.val : ℤ) - (m₂.val : ℤ)) α β = 0 := by
          have h0 : (m₁.val : ℤ) - (m₂.val : ℤ) ≠ 0 := by omega
          have h1 : (m₁.val : ℤ) - (m₂.val : ℤ) ≠ 1 := by omega
          have hm1 : (m₁.val : ℤ) - (m₂.val : ℤ) ≠ -1 := by omega
          simp [lagrangeStiffnessCoeff, h0, h1, hm1]
        rw [hcoeff_far, Finset.sum_eq_zero]
        · exact Complex.ofReal_zero
        · intro m _; dsimp only [term]; split_ifs with h
          · exfalso
            rcases hsuppI m h.1 with hmI | ⟨hmI, -⟩ <;>
              rcases hsuppJ m h.2 with hmJ | ⟨hmJ, -⟩ <;> omega
          · rfl

end SymbolAndToeplitzCut

end Papers.arxiv_2101_06434
