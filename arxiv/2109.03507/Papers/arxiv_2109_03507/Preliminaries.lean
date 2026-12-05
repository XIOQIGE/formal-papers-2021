module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng-Li Zhang, Xiao-Dong Zhang, "Lower
   bounds for the $\mathcal{A}_{\alpha}$-spectral radius of uniform hypergraphs",
   arXiv:2109.03507, https://arxiv.org/abs/2109.03507. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Sequences
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Tensor Preliminaries, Perron–Frobenius Theory, and Analytic Inequalities

Formalization under standard Lean axioms of the tensor preliminaries, Perron–Frobenius spectral
theorems, Kronecker and Shao general tensor product identities, and sharp analytic inequalities for
`arXiv:2109.03507v1` (Section 2 and the analytic inequalities invoked in Section 4).

## Main declarations

* `Papers.arxiv_2109_03507.perron_frobenius_nonneg`,
  `Papers.arxiv_2109_03507.perron_frobenius_nonneg_unitSphereNonneg`,
  `Papers.arxiv_2109_03507.isEigenvalue_spectralRadius_of_isNonneg`,
  `Papers.arxiv_2109_03507.perron_frobenius_symmetric_weaklyIrreducible`,
  `Papers.arxiv_2109_03507.existsUnique_unit_pos_perron_vector`:
  Perron–Frobenius theorem for general entrywise nonnegative hypermatrices (via Brouwer's
  fixed-point theorem on the standard simplex without symmetry) and positivity/uniqueness for
  symmetric weakly irreducible nonnegative hypermatrices.
* `Papers.arxiv_2109_03507.isGreatest_eval_unitSphereNonneg_spectralRadius`,
  `Papers.arxiv_2109_03507.isEigenvector_spectralRadius_iff_isMaxOn`,
  `Papers.arxiv_2109_03507.eval_eq_spectralRadius_iff_eq_principalEigenvector`:
  Qi's variational formula on `unitSphereNonneg k V` and optimality of Perron eigenvectors.
* `Papers.arxiv_2109_03507.kronecker_add_left`, `Papers.arxiv_2109_03507.kronecker_add_right`,
  `Papers.arxiv_2109_03507.kronecker_smul_left`, `Papers.arxiv_2109_03507.kronecker_smul_right`,
  `Papers.arxiv_2109_03507.kronecker_laws_complex`,
  `Papers.arxiv_2109_03507.generalMulTensor_kronecker_mixed`,
  `Papers.arxiv_2109_03507.generalMulTensor_kronecker_same_order`,
  `Papers.arxiv_2109_03507.contract_kronecker_vec`:
  distributivity, scalar homogeneity, and Shao's mixed-product law for hypermatrices.
* `Papers.arxiv_2109_03507.arith_sub_geom_ge_sum_sq_sqrt`,
  `Papers.arxiv_2109_03507.arith_sub_geom_ge_sum_sq_sqrt_finset`,
  `Papers.arxiv_2109_03507.sum_pow_sub_card_mul_prod_ge_sum_sq_rpow_finset`,
  `Papers.arxiv_2109_03507.arith_sub_geom_eq_sum_sq_sqrt_iff_of_pos`,
  `Papers.arxiv_2109_03507.arith_sub_geom_eq_sum_sq_sqrt_iff_of_nonneg`,
  `Papers.arxiv_2109_03507.square_inequality_eq_counterexample_n_eq_two`,
  `Papers.arxiv_2109_03507.square_inequality_eq_counterexample_three_nonneg`:
  quadratic square-root refinement of AM–GM, sharp equality characterizations, and counterexamples.
* `Papers.arxiv_2109_03507.jensen_pow_div_le_of_nonneg`,
  `Papers.arxiv_2109_03507.jensen_pow_div_eq_iff_of_nonneg`,
  `Papers.arxiv_2109_03507.jensen_pow_div_le_finset`,
  `Papers.arxiv_2109_03507.jensen_pow_div_eq_iff_finset`,
  `Papers.arxiv_2109_03507.sum_pow_ge_pow_sum_div_pow_finset`,
  `Papers.arxiv_2109_03507.jensen_pow_div_le_of_even`,
  `Papers.arxiv_2109_03507.jensen_pow_div_eq_iff_of_even`,
  `Papers.arxiv_2109_03507.jensen_pow_counterexample_neg_odd`:
  power-mean Jensen inequalities, equality conditions, and odd-degree negative counterexample.
* `Papers.arxiv_2109_03507.chebyshev_rpow_degree_le`,
  `Papers.arxiv_2109_03507.chebyshev_rpow_degree_eq_iff`,
  `Papers.arxiv_2109_03507.chebyshev_rpow_degree_div_le`,
  `Papers.arxiv_2109_03507.holder_rpow_degree_le`,
  `Papers.arxiv_2109_03507.holder_rpow_degree_eq_iff`,
  `Papers.arxiv_2109_03507.holder_mul_rpow_degree_le`,
  `Papers.arxiv_2109_03507.mul_le_two_mul_rpow_half_add_sub_two`,
  `Papers.arxiv_2109_03507.add_sub_one_pow_sub_pow_div_le_pow_sub_one`,
  `Papers.arxiv_2109_03507.pow_mul_sub_one_le_add_sub_one_pow_sub_pow`:
  comonotone Chebyshev, Hölder, and pointwise algebraic inequalities for Section 4 bounds.

## Source correspondence

* `main.tex` (`arXiv:2109.03507v1`), Section 2:
  * Lemma 2.1 (`\label{Perron Frobenius}`, lines 284–299) -> `perron_frobenius_nonneg`,
    `perron_frobenius_nonneg_unitSphereNonneg`, `isEigenvalue_spectralRadius_of_isNonneg`,
    `perron_frobenius_symmetric_weaklyIrreducible`, `existsUnique_unit_pos_perron_vector`.
  * Lemma 2.2 (`\label{spectral radius}`, lines 304–315) ->
    `isGreatest_eval_unitSphereNonneg_spectralRadius`, `isEigenvector_spectralRadius_iff_isMaxOn`,
    `eval_eq_spectralRadius_iff_eq_principalEigenvector`.
  * Proposition 2.4 (`\label{direct product law1}`, lines 334–342) -> `kronecker_add_left`,
    `kronecker_add_right`, `kronecker_smul_left`, `kronecker_smul_right`,
    `kronecker_smul_left_eq_right`, `kronecker_laws_complex`.
  * Theorem 2.5 (`\label{direct product law2}`, lines 346–350) ->
    `generalMulTensor_kronecker_mixed`, `generalMulTensor_kronecker_same_order`,
    `contract_kronecker_vec`.
  * Lemma 2.7 (`\label{square inequality}`, lines 360–364) -> `arith_sub_geom_ge_sum_sq_sqrt`,
    `arith_sub_geom_ge_sum_sq_sqrt_finset`, `sum_pow_sub_card_mul_prod_ge_sum_sq_rpow_finset`,
    `arith_sub_geom_eq_sum_sq_sqrt_iff_of_pos`, `arith_sub_geom_eq_sum_sq_sqrt_iff_of_nonneg`,
    `square_inequality_eq_counterexample_n_eq_two`,
    `square_inequality_eq_counterexample_three_nonneg`.
  * Lemma 2.8 (`\label{Jensen's inequality}`, lines 366–370) -> `jensen_pow_div_le_of_nonneg`,
    `jensen_pow_div_eq_iff_of_nonneg`, `jensen_pow_div_le_finset`, `jensen_pow_div_eq_iff_finset`,
    `sum_pow_ge_pow_sum_div_pow_finset`, `jensen_pow_div_le_of_even`,
    `jensen_pow_div_eq_iff_of_even`, `jensen_pow_counterexample_neg_odd`.
* `main.tex` (`arXiv:2109.03507v1`), Section 4:
  * Lines 723–739, 793–806, 1113–1156, 1236–1248 -> `chebyshev_rpow_degree_le`,
    `chebyshev_rpow_degree_eq_iff`, `chebyshev_rpow_degree_div_le`, `holder_rpow_degree_le`,
    `holder_rpow_degree_eq_iff`, `holder_mul_rpow_degree_le`,
    `mul_le_two_mul_rpow_half_add_sub_two`, `add_sub_one_pow_sub_pow_div_le_pow_sub_one`,
    `pow_mul_sub_one_le_add_sub_one_pow_sub_pow`.

## Formalization Notes

* Lemma 2.7 (`\label{square inequality}`, lines 360–364 of `arXiv:2109.03507v1`): the inequality
  holds unconditionally for all `n ≥ 2` and `y_i ≥ 0` (`arith_sub_geom_ge_sum_sq_sqrt`), which is
  the direction used in Section 4. In the auxiliary equality clause,
  equality holds identically for `n = 2` (e.g. `y = (1, 4)`, see
  `square_inequality_eq_counterexample_n_eq_two`) and whenever at most one entry is nonzero (e.g.
  `n = 3`, `y = (1, 0, 0)`, see `square_inequality_eq_counterexample_three_nonneg`). For `n ≥ 3`
  and `y_i > 0`, equality holds iff all `y_i` coincide (`arith_sub_geom_eq_sum_sq_sqrt_iff_of_pos`);
  see `arith_sub_geom_eq_sum_sq_sqrt_iff_of_nonneg` for the full nonnegative characterization.
* Lemma 2.8 (`\label{Jensen's inequality}`, lines 366–370 of `arXiv:2109.03507v1`): stated for
  arbitrary real numbers `y_1, \dots, y_n` (`n ≥ 2`), whereas `t ↦ t^n` is convex on `ℝ` only for
  even `n` (`jensen_pow_div_le_of_even`) and on `[0, ∞)` for general `n ≥ 2`
  (`jensen_pow_div_le_of_nonneg`, which suffices for `\label{k square lemma}` since `x ≥ 0`). For
  odd `n = 3`, `y = (-2, 0, 0)` yields `-8 / 3 < -8 / 27` (`jensen_pow_counterexample_neg_odd`).
-/

public section

namespace Papers.arxiv_2109_03507

/-! ### Section 1: Perron–Frobenius theory for nonnegative hypermatrices -/

section PerronFrobenius

private def stdSimplex (V : Type*) [Fintype V] : Set (V → ℝ) :=
  { x : V → ℝ | (∀ i : V, 0 ≤ x i) ∧ ∑ i : V, x i = 1 }

private lemma stdSimplex_nonempty (V : Type*) [Fintype V] [Nonempty V] :
    (stdSimplex V).Nonempty := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨fun _ ↦ (Fintype.card V : ℝ)⁻¹, fun _ ↦ inv_nonneg.mpr hcard.le, by
    simp [Finset.sum_const, nsmul_eq_mul]⟩

private lemma isCompact_stdSimplex (V : Type*) [Fintype V] : IsCompact (stdSimplex V) := by
  have hclosed : IsClosed (stdSimplex V) := by
    have hset : stdSimplex V =
        (⋂ i : V, { x : V → ℝ | 0 ≤ x i }) ∩ { x : V → ℝ | ∑ i : V, x i = 1 } := by
      ext x; simp [stdSimplex]
    rw [hset]
    exact IsClosed.inter
      (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq (by fun_prop) continuous_const)
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : V ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)) hclosed fun x hx i _ ↦
    ⟨hx.1 i, (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans_eq hx.2⟩

private lemma convex_stdSimplex (V : Type*) [Fintype V] : Convex ℝ (stdSimplex V) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, mul_one, hab]

private lemma continuous_contract_coord {k : ℕ} {V : Type*} [Fintype V]
    (T : Hypermatrix k V ℝ) (i : V) :
    Continuous (fun x : V → ℝ ↦ Hypermatrix.contract T x i) := by
  cases k with
  | zero =>
    simp only [Hypermatrix.contract_zero_order, Pi.zero_apply]
    exact continuous_const
  | succ r =>
    simp only [Hypermatrix.contract_apply_succ]
    fun_prop

private lemma exists_pos_eigenvector_perturbAllOnes {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {T : Hypermatrix k V ℝ} (hNonneg : T.IsNonneg) {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : V → ℝ) (lam : ℝ), x ∈ stdSimplex V ∧ x ∈ Hypermatrix.posOrthant V ∧ 0 < lam ∧
      (Hypermatrix.perturbAllOnes T ε).IsEigenvector lam x := by
  set Tε : Hypermatrix k V ℝ := Hypermatrix.perturbAllOnes T ε
  set p : ℝ := (1 : ℝ) / ((k - 1 : ℕ) : ℝ)
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos one_pos hkm1_pos
  let g : (V → ℝ) → V → ℝ := fun x i ↦ (Hypermatrix.contract Tε x i) ^ p
  let F : (V → ℝ) → V → ℝ := fun x i ↦ g x i / ∑ j : V, g x j
  have hTε_simplex : ∀ x ∈ stdSimplex V, ∀ i : V, ε ≤ Hypermatrix.contract Tε x i := by
    intro x hx i
    dsimp only [Tε]
    rw [Hypermatrix.perturbAllOnes_def, Hypermatrix.contract_add, Pi.add_apply,
      Hypermatrix.contract_smul_left, Pi.smul_apply, smul_eq_mul,
      Hypermatrix.contract_allOnesTensor_apply (by omega : 1 ≤ k), hx.2, one_pow, mul_one]
    linarith [Hypermatrix.contract_nonneg hNonneg hx.1 i]
  have hg_pos : ∀ x ∈ stdSimplex V, ∀ i : V, 0 < g x i := fun x hx i ↦
    Real.rpow_pos_of_pos (lt_of_lt_of_le hε (hTε_simplex x hx i)) p
  have hsum_g_pos : ∀ x ∈ stdSimplex V, 0 < ∑ j : V, g x j := fun x hx ↦
    Finset.sum_pos (fun j _ ↦ hg_pos x hx j) Finset.univ_nonempty
  have hg_cont : ∀ i : V, Continuous (fun x : V → ℝ ↦ g x i) := fun i ↦
    (continuous_contract_coord Tε i).rpow_const fun _ ↦ Or.inr hp_pos.le
  have hsum_cont : Continuous (fun x : V → ℝ ↦ ∑ j : V, g x j) := by fun_prop
  have hF_cont : ContinuousOn F (stdSimplex V) :=
    continuousOn_pi.mpr fun i ↦
      (hg_cont i).continuousOn.div hsum_cont.continuousOn fun x hx ↦ (hsum_g_pos x hx).ne'
  have hF_maps : Set.MapsTo F (stdSimplex V) (stdSimplex V) := fun x hx ↦
    ⟨fun i ↦ div_nonneg (hg_pos x hx i).le (hsum_g_pos x hx).le,
      by simp only [F, ← Finset.sum_div, div_self (hsum_g_pos x hx).ne']⟩
  obtain ⟨x, hxS, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_stdSimplex V) (convex_stdSimplex V) (stdSimplex_nonempty V) hF_cont hF_maps
  set D : ℝ := ∑ j : V, g x j
  have hD_pos : 0 < D := hsum_g_pos x hxS
  have hx_pos : x ∈ Hypermatrix.posOrthant V := fun i ↦ by
    rw [← congrFun hfix i]; exact div_pos (hg_pos x hxS i) hD_pos
  have hx_ne : x ≠ 0 := fun h0 ↦ by have hsum := hxS.2; rw [h0] at hsum; simp at hsum
  refine ⟨x, D ^ (k - 1), hxS, hx_pos, pow_pos hD_pos _, hx_ne, funext fun i ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply, ← mul_pow]
  have hcoord : g x i = D * x i := by
    have hi := congrFun hfix i
    dsimp only [F] at hi
    exact ((div_eq_iff hD_pos.ne').mp hi).trans (mul_comm _ _)
  have hc_nonneg : 0 ≤ Hypermatrix.contract Tε x i := (hε.trans_le (hTε_simplex x hxS i)).le
  calc Hypermatrix.contract Tε x i
      = (Hypermatrix.contract Tε x i) ^ ((1 : ℝ)) := (Real.rpow_one _).symm
    _ = (Hypermatrix.contract Tε x i) ^ (p * ((k - 1 : ℕ) : ℝ)) := by
        rw [one_div_mul_cancel hkm1_pos.ne']
    _ = (g x i) ^ (k - 1) := by rw [Real.rpow_mul hc_nonneg, Real.rpow_natCast]
    _ = (D * x i) ^ (k - 1) := by rw [hcoord]

private lemma norm_le_of_pos_eigenvector_of_le {k : ℕ} {V : Type*} [Fintype V] (hk : 2 ≤ k)
    {A B : Hypermatrix k V ℝ} (hANonneg : A.IsNonneg) (hAB : ∀ m, A m ≤ B m)
    {lam : ℝ} {x : V → ℝ} (hx_pos : x ∈ Hypermatrix.posOrthant V) (hx : B.IsEigenvector lam x)
    {μ : ℂ} (hμ : Hypermatrix.IsEigenvalue (R := ℂ) A.toComplex μ) :
    ‖μ‖ ≤ lam := by
  rcases hμ with ⟨z, hz_ne, hz_eq⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  have hBNonneg : B.IsNonneg := fun m ↦ (hANonneg m).trans (hAB m)
  let a : V → ℝ := fun i ↦ ‖z i‖
  have ha_nonneg : a ∈ Hypermatrix.nonnegOrthant V := fun i ↦ norm_nonneg (z i)
  have ha_ne : a ≠ 0 := fun h0 ↦ hz_ne (funext fun i ↦ norm_eq_zero.mp (congrFun h0 i))
  refine Hypermatrix.ge_of_isEigenvector_of_le_contract_of_mem_posOrthant (by omega) hBNonneg
    hx_pos hx ha_nonneg ha_ne fun i ↦ ?_
  have hi := congrFun hz_eq i
  simp only [Nat.add_sub_cancel, Hypermatrix.contract_apply_succ, Hypermatrix.toComplex_apply,
    Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at hi
  calc ‖μ‖ * a i ^ r = ‖μ * z i ^ r‖ := by rw [norm_mul, norm_pow]
    _ = ‖∑ m : Fin r → V, (A (Fin.cons i m) : ℂ) * ∏ j : Fin r, z (m j)‖ := by rw [← hi]
    _ ≤ ∑ m : Fin r → V, ‖(A (Fin.cons i m) : ℂ) * ∏ j : Fin r, z (m j)‖ := norm_sum_le _ _
    _ = Hypermatrix.contract A a i := by
        simp only [Hypermatrix.contract_apply_succ]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hANonneg _), norm_prod]
    _ ≤ Hypermatrix.contract B a i := Hypermatrix.contract_mono hAB ha_nonneg i

private lemma spectralRadius_le_of_pos_eigenvector_of_le {k : ℕ} {V : Type*} [Fintype V]
    (hk : 2 ≤ k) {A B : Hypermatrix k V ℝ} (hANonneg : A.IsNonneg) (hAB : ∀ m, A m ≤ B m)
    {lam : ℝ} (hlam : 0 ≤ lam) {x : V → ℝ} (hx_pos : x ∈ Hypermatrix.posOrthant V)
    (hx : B.IsEigenvector lam x) :
    A.spectralRadius ≤ lam := by
  rw [Hypermatrix.spectralRadius_def]
  set E : Set ℝ := { t : ℝ | ∃ μ : ℂ, Hypermatrix.IsEigenvalue (R := ℂ) A.toComplex μ ∧ t = ‖μ‖ }
  rcases E.eq_empty_or_nonempty with hE | hE
  · rw [hE, Real.sSup_empty]; exact hlam
  · refine csSup_le hE ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact norm_le_of_pos_eigenvector_of_le hk hANonneg hAB hx_pos hx hμ

/-- **Perron–Frobenius theorem for general nonnegative hypermatrices** (Yang–Yang): every entrywise
nonnegative hypermatrix `T` of order `k ≥ 2` on a nonempty finite index set `V` admits a
nonnegative eigenvector corresponding to `T.spectralRadius` (without assuming symmetry). -/
theorem perron_frobenius_nonneg {k : ℕ} {V : Type*} [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {T : Hypermatrix k V ℝ} (hNonneg : T.IsNonneg) :
    ∃ x : V → ℝ, x ∈ Hypermatrix.nonnegOrthant V ∧ T.IsEigenvector T.spectralRadius x := by
  obtain ⟨x₁, lam₁, -, hx₁_pos, _, hx₁_eig⟩ :=
    exists_pos_eigenvector_perturbAllOnes hk hNonneg one_pos
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hε_pos : ∀ m : ℕ, 0 < ε m := fun m ↦ by dsimp only [ε]; positivity
  have hε_le_one : ∀ m : ℕ, ε m ≤ 1 := fun m ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
  choose xm lamm hxm_S hxm_pos hlamm_pos hxm_eig using
    fun m : ℕ ↦ exists_pos_eigenvector_perturbAllOnes hk hNonneg (hε_pos m)
  have hlamm_lo : ∀ m : ℕ, T.spectralRadius ≤ lamm m := fun m ↦
    spectralRadius_le_of_pos_eigenvector_of_le hk hNonneg
      (fun _ ↦ by simp [(hε_pos m).le]) (hlamm_pos m).le (hxm_pos m) (hxm_eig m)
  have hlamm_hi : ∀ m : ℕ, lamm m ≤ lam₁ := fun m ↦
    Hypermatrix.ge_of_isEigenvector_of_le_contract_of_mem_posOrthant (by omega)
      (hNonneg.perturbAllOnes one_pos.le) hx₁_pos hx₁_eig (hxm_S m).1 (hxm_eig m).1 fun i ↦
        (congrFun (hxm_eig m).2 i).symm.trans_le
          (Hypermatrix.contract_mono (fun _ ↦ by simp [hε_le_one m]) (hxm_S m).1 i)
  have hK : IsCompact (stdSimplex V ×ˢ Set.Icc T.spectralRadius lam₁) :=
    (isCompact_stdSimplex V).prod isCompact_Icc
  obtain ⟨⟨xStar, lamStar⟩, ⟨hxStar_S, hlamStar_Icc⟩, φ, hφ_mono, hφ_lim⟩ :=
    hK.tendsto_subseq (x := fun m ↦ (xm m, lamm m))
      fun m ↦ ⟨hxm_S m, hlamm_lo m, hlamm_hi m⟩
  have hx_lim : Filter.Tendsto (fun m ↦ xm (φ m)) Filter.atTop (nhds xStar) :=
    (continuous_fst.tendsto (xStar, lamStar)).comp hφ_lim
  have hlam_lim : Filter.Tendsto (fun m ↦ lamm (φ m)) Filter.atTop (nhds lamStar) :=
    (continuous_snd.tendsto (xStar, lamStar)).comp hφ_lim
  have hε_lim : Filter.Tendsto (fun m ↦ ε (φ m)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by have hsum := hxStar_S.2; rw [h0] at hsum; simp at hsum
  have hxStar_eig : T.IsEigenvector lamStar xStar := by
    refine ⟨hxStar_ne, funext fun i ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply]
    have h_eq : ∀ m : ℕ,
        Hypermatrix.contract T (xm (φ m)) i + ε (φ m) =
          lamm (φ m) * (xm (φ m) i) ^ (k - 1) := fun m ↦ by
      have hi := congrFun (hxm_eig (φ m)).2 i
      rw [Hypermatrix.perturbAllOnes_def, Hypermatrix.contract_add, Pi.add_apply,
        Hypermatrix.contract_smul_left, Pi.smul_apply, smul_eq_mul,
        Hypermatrix.contract_allOnesTensor_apply (by omega : 1 ≤ k),
        (hxm_S (φ m)).2, one_pow, mul_one] at hi
      simpa [Pi.smul_apply, smul_eq_mul] using hi
    have hLHS : Filter.Tendsto (fun m ↦ Hypermatrix.contract T (xm (φ m)) i + ε (φ m))
        Filter.atTop (nhds (Hypermatrix.contract T xStar i + 0)) :=
      ((continuous_contract_coord T i).tendsto xStar |>.comp hx_lim).add hε_lim
    have hRHS : Filter.Tendsto (fun m ↦ lamm (φ m) * (xm (φ m) i) ^ (k - 1))
        Filter.atTop (nhds (lamStar * xStar i ^ (k - 1))) :=
      hlam_lim.mul (((continuous_apply i).tendsto xStar |>.comp hx_lim).pow (k - 1))
    rw [add_zero] at hLHS
    exact tendsto_nhds_unique hLHS (by simpa only [h_eq] using hRHS)
  have hlamStar_eq : lamStar = T.spectralRadius :=
    le_antisymm ((le_abs_self lamStar).trans
      (Hypermatrix.abs_le_spectralRadius (by omega) hxStar_eig.isEigenvalue)) hlamStar_Icc.1
  exact ⟨xStar, hxStar_S.1, hlamStar_eq ▸ hxStar_eig⟩

/-- Every entrywise nonnegative hypermatrix `T` of order `k ≥ 2` on a nonempty finite index set `V`
admits a Perron eigenvector normalized to lie on `Hypermatrix.unitSphereNonneg k V`. -/
theorem perron_frobenius_nonneg_unitSphereNonneg {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {T : Hypermatrix k V ℝ} (hNonneg : T.IsNonneg) :
    ∃ x : V → ℝ, x ∈ Hypermatrix.unitSphereNonneg k V ∧ T.IsEigenvector T.spectralRadius x := by
  obtain ⟨x, hx_nonneg, hx_eig⟩ := perron_frobenius_nonneg hk hNonneg
  have ⟨i₀, hi₀⟩ : ∃ i : V, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx_eig.1 (funext hall)
  set S : ℝ := ∑ i : V, x i ^ k
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (pow_pos (lt_of_le_of_ne (hx_nonneg i₀) hi₀.symm) k)
      (Finset.single_le_sum (fun j _ ↦ pow_nonneg (hx_nonneg j) k) (Finset.mem_univ i₀))
  set c : ℝ := S ^ (-(1 : ℝ) / (k : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hS_pos _
  refine ⟨c • x, ⟨fun i ↦ mul_nonneg hc_pos.le (hx_nonneg i), ?_⟩,
    hx_eig.smul (by omega) hc_pos.ne'⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le,
    div_mul_cancel₀ (-1) (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_neg_one,
    inv_mul_cancel₀ hS_pos.ne']

/-- The spectral radius of any entrywise nonnegative hypermatrix `T` of order `k ≥ 2` on a nonempty
finite index set `V` is a real eigenvalue of `T` (without requiring symmetry). -/
theorem isEigenvalue_spectralRadius_of_isNonneg {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {T : Hypermatrix k V ℝ} (hNonneg : T.IsNonneg) :
    T.IsEigenvalue T.spectralRadius := by
  obtain ⟨x, -, hx⟩ := perron_frobenius_nonneg hk hNonneg
  exact ⟨x, hx⟩

/-- **Perron–Frobenius theorem for symmetric weakly irreducible nonnegative hypermatrices**
(Friedland–Gaubert–Han): if `T` is symmetric, entrywise nonnegative, and weakly irreducible of
order `k ≥ 2` on a nonempty finite index set `V`, then `T.spectralRadius` admits a strictly
positive eigenvector, is the unique eigenvalue with a positive eigenvector, determines that
positive eigenvector uniquely up to positive scaling, and admits a unique unit positive Perron
vector on `unitSphereNonneg k V ∩ posOrthant V`. -/
theorem perron_frobenius_symmetric_weaklyIrreducible {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {T : Hypermatrix k V ℝ} (hSym : T.IsSymmetric) (hNonneg : T.IsNonneg)
    (hIrr : T.IsWeaklyIrreducible) :
    (∃ x : V → ℝ, x ∈ Hypermatrix.posOrthant V ∧ T.IsEigenvector T.spectralRadius x) ∧
    (∀ (μ : ℝ) (y : V → ℝ), y ∈ Hypermatrix.posOrthant V →
      T.IsEigenvector μ y → μ = T.spectralRadius) ∧
    (∀ (μ : ℝ) (x y : V → ℝ), x ∈ Hypermatrix.posOrthant V → y ∈ Hypermatrix.posOrthant V →
      T.IsEigenvector T.spectralRadius x → T.IsEigenvector μ y → ∃ c : ℝ, 0 < c ∧ y = c • x) ∧
    (∃! x : V → ℝ, x ∈ Hypermatrix.unitSphereNonneg k V ∧ x ∈ Hypermatrix.posOrthant V ∧
      T.IsEigenvector T.spectralRadius x) :=
  ⟨⟨Hypermatrix.principalEigenvector hk T,
      Hypermatrix.principalEigenvector_mem_posOrthant hk hNonneg hIrr,
      Hypermatrix.isEigenvector_principalEigenvector hk hSym hNonneg⟩,
    fun _ _ hy_pos hy_eig ↦
      Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant hk hSym hNonneg
        hy_pos hy_eig,
    fun _ _ _ hx_pos hy_pos hx_eig hy_eig ↦
      Hypermatrix.exists_pos_smul_eq_of_isEigenvector_of_mem_posOrthant hk hNonneg hIrr
        hy_pos hx_pos hy_eig hx_eig,
    ⟨Hypermatrix.principalEigenvector hk T,
      ⟨Hypermatrix.principalEigenvector_mem_unitSphereNonneg hk T,
       Hypermatrix.principalEigenvector_mem_posOrthant hk hNonneg hIrr,
       Hypermatrix.isEigenvector_principalEigenvector hk hSym hNonneg⟩,
      fun _ ⟨hy_sph, hy_pos, hy_eig⟩ ↦
        Hypermatrix.eq_of_isEigenvector_of_mem_unitSphereNonneg_of_mem_posOrthant hk hNonneg hIrr
          hy_sph (Hypermatrix.principalEigenvector_mem_unitSphereNonneg hk T)
          hy_pos (Hypermatrix.principalEigenvector_mem_posOrthant hk hNonneg hIrr)
          hy_eig (Hypermatrix.isEigenvector_principalEigenvector hk hSym hNonneg)⟩⟩

/-- Existence and uniqueness of the unit positive Perron vector for a symmetric, entrywise
nonnegative, weakly irreducible hypermatrix `T` of order `k ≥ 2`. -/
theorem existsUnique_unit_pos_perron_vector {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {T : Hypermatrix k V ℝ} (hSym : T.IsSymmetric) (hNonneg : T.IsNonneg)
    (hIrr : T.IsWeaklyIrreducible) :
    ∃! x : V → ℝ, x ∈ Hypermatrix.unitSphereNonneg k V ∧ x ∈ Hypermatrix.posOrthant V ∧
      T.IsEigenvector T.spectralRadius x :=
  (perron_frobenius_symmetric_weaklyIrreducible hk hSym hNonneg hIrr).2.2.2

end PerronFrobenius

/-! ### Section 2: Qi's variational characterization of the spectral radius -/

section QiVariational
variable {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]

/-- **Qi's variational formula**: for symmetric nonnegative `T` of order `k ≥ 2`,
`T.spectralRadius` is the greatest value of `Hypermatrix.eval T` on `unitSphereNonneg k V`. -/
theorem isGreatest_eval_unitSphereNonneg_spectralRadius (hk : 2 ≤ k) {T : Hypermatrix k V ℝ}
    (hSym : T.IsSymmetric) (hNonneg : T.IsNonneg) :
    IsGreatest (Hypermatrix.eval T '' Hypermatrix.unitSphereNonneg k V) T.spectralRadius :=
  Hypermatrix.isGreatest_eval_unitSphereNonneg hk hSym hNonneg

/-- **Optimality characterization of Perron eigenvectors**: on `unitSphereNonneg k V`, `x` is an
eigenvector of symmetric nonnegative `T` (`k ≥ 2`) for `T.spectralRadius` iff `x` maximizes
`Hypermatrix.eval T` on `unitSphereNonneg k V`. -/
theorem isEigenvector_spectralRadius_iff_isMaxOn (hk : 2 ≤ k) {T : Hypermatrix k V ℝ}
    (hSym : T.IsSymmetric) (hNonneg : T.IsNonneg) {x : V → ℝ}
    (hx : x ∈ Hypermatrix.unitSphereNonneg k V) :
    T.IsEigenvector T.spectralRadius x ↔
      IsMaxOn (Hypermatrix.eval T) (Hypermatrix.unitSphereNonneg k V) x :=
  (Hypermatrix.isMaxOn_unitSphereNonneg_iff_isEigenvector hk hSym hNonneg hx).symm

/-- For symmetric nonnegative weakly irreducible `T` (`k ≥ 2`) and `x ∈ unitSphereNonneg k V`,
`Hypermatrix.eval T x = T.spectralRadius` iff `x = Hypermatrix.principalEigenvector hk T`. -/
theorem eval_eq_spectralRadius_iff_eq_principalEigenvector (hk : 2 ≤ k) {T : Hypermatrix k V ℝ}
    (hSym : T.IsSymmetric) (hNonneg : T.IsNonneg) (hIrr : T.IsWeaklyIrreducible)
    {x : V → ℝ} (hx : x ∈ Hypermatrix.unitSphereNonneg k V) :
    Hypermatrix.eval T x = T.spectralRadius ↔ x = Hypermatrix.principalEigenvector hk T := by
  rw [Hypermatrix.eval_eq_spectralRadius_iff_isEigenvector hk hSym hNonneg hx]
  exact ⟨Hypermatrix.eq_principalEigenvector_of_isEigenvector_of_mem_unitSphereNonneg hk
      hSym hNonneg hIrr hx,
    fun h ↦ h ▸ Hypermatrix.isEigenvector_principalEigenvector hk hSym hNonneg⟩

end QiVariational

/-! ### Section 3: Kronecker (direct) product and Shao's general product laws -/

section KroneckerAndGeneralProduct

/-- Right-distributivity `(A₁ + A₂) ⊗ B = A₁ ⊗ B + A₂ ⊗ B` of the Kronecker product. -/
theorem kronecker_add_left {k : ℕ} {V W R : Type*} [Distrib R]
    (A₁ A₂ : Hypermatrix k V R) (B : Hypermatrix k W R) :
    Hypermatrix.kronecker (A₁ + A₂) B =
      Hypermatrix.kronecker A₁ B + Hypermatrix.kronecker A₂ B :=
  Hypermatrix.add_kronecker A₁ A₂ B

/-- Left-distributivity `A ⊗ (B₁ + B₂) = A ⊗ B₁ + A ⊗ B₂` of the Kronecker product. -/
theorem kronecker_add_right {k : ℕ} {V W R : Type*} [Distrib R]
    (A : Hypermatrix k V R) (B₁ B₂ : Hypermatrix k W R) :
    Hypermatrix.kronecker A (B₁ + B₂) =
      Hypermatrix.kronecker A B₁ + Hypermatrix.kronecker A B₂ :=
  Hypermatrix.kronecker_add A B₁ B₂

/-- Right-distributivity of the Kronecker product over hypermatrix subtraction. -/
theorem kronecker_sub_left {k : ℕ} {V W R : Type*} [Ring R]
    (A₁ A₂ : Hypermatrix k V R) (B : Hypermatrix k W R) :
    Hypermatrix.kronecker (A₁ - A₂) B =
      Hypermatrix.kronecker A₁ B - Hypermatrix.kronecker A₂ B :=
  funext fun _ ↦ by simp [sub_mul]

/-- Left-distributivity of the Kronecker product over hypermatrix subtraction. -/
theorem kronecker_sub_right {k : ℕ} {V W R : Type*} [Ring R]
    (A : Hypermatrix k V R) (B₁ B₂ : Hypermatrix k W R) :
    Hypermatrix.kronecker A (B₁ - B₂) =
      Hypermatrix.kronecker A B₁ - Hypermatrix.kronecker A B₂ :=
  funext fun _ ↦ by simp [mul_sub]

/-- Left scalar homogeneity `(c • A) ⊗ B = c • (A ⊗ B)` of the Kronecker product. -/
theorem kronecker_smul_left {k : ℕ} {V W R : Type*} [CommSemiring R] (c : R)
    (A : Hypermatrix k V R) (B : Hypermatrix k W R) :
    Hypermatrix.kronecker (c • A) B = c • Hypermatrix.kronecker A B :=
  Hypermatrix.smul_kronecker c A B

/-- Right scalar homogeneity `A ⊗ (c • B) = c • (A ⊗ B)` of the Kronecker product. -/
theorem kronecker_smul_right {k : ℕ} {V W R : Type*} [CommSemiring R] (c : R)
    (A : Hypermatrix k V R) (B : Hypermatrix k W R) :
    Hypermatrix.kronecker A (c • B) = c • Hypermatrix.kronecker A B :=
  Hypermatrix.kronecker_smul c A B

/-- Scalar interchange `(c • A) ⊗ B = A ⊗ (c • B)` across the Kronecker product. -/
theorem kronecker_smul_left_eq_right {k : ℕ} {V W R : Type*} [CommSemiring R] (c : R)
    (A : Hypermatrix k V R) (B : Hypermatrix k W R) :
    Hypermatrix.kronecker (c • A) B = Hypermatrix.kronecker A (c • B) := by
  rw [kronecker_smul_left, kronecker_smul_right]

/-- Bilinearity and complex scalar homogeneity `(c • A) ⊗ B = A ⊗ (c • B) = c • (A ⊗ B)`
over `ℂ`. -/
theorem kronecker_laws_complex {k : ℕ} {V W : Type*}
    (A A₁ A₂ : Hypermatrix k V ℂ) (B B₁ B₂ : Hypermatrix k W ℂ) (c : ℂ) :
    Hypermatrix.kronecker (A₁ + A₂) B =
        Hypermatrix.kronecker A₁ B + Hypermatrix.kronecker A₂ B ∧
      Hypermatrix.kronecker A (B₁ + B₂) =
        Hypermatrix.kronecker A B₁ + Hypermatrix.kronecker A B₂ ∧
      Hypermatrix.kronecker (c • A) B = Hypermatrix.kronecker A (c • B) ∧
      Hypermatrix.kronecker A (c • B) = c • Hypermatrix.kronecker A B :=
  ⟨kronecker_add_left A₁ A₂ B, kronecker_add_right A B₁ B₂,
    kronecker_smul_left_eq_right c A B, kronecker_smul_right c A B⟩

/-- **Shao's mixed-product law** at general orders `r + 1` and `l + 1`:
`generalMulTensor (kronecker A B) (kronecker C D) =
kronecker (generalMulTensor A C) (generalMulTensor B D)`. -/
theorem generalMulTensor_kronecker_mixed {r l : ℕ} {V W R : Type*} [Fintype V] [Fintype W]
    [CommSemiring R] (A : Hypermatrix (r + 1) V R) (B : Hypermatrix (r + 1) W R)
    (C : Hypermatrix (l + 1) V R) (D : Hypermatrix (l + 1) W R) :
    Hypermatrix.generalMulTensor (Hypermatrix.kronecker A B) (Hypermatrix.kronecker C D) =
      Hypermatrix.kronecker (Hypermatrix.generalMulTensor A C)
        (Hypermatrix.generalMulTensor B D) :=
  Hypermatrix.generalMulTensor_kronecker A B C D

/-- **Shao's mixed-product law** for four hypermatrices of common order `k + 1`. -/
theorem generalMulTensor_kronecker_same_order {k : ℕ} {V W R : Type*} [Fintype V] [Fintype W]
    [CommSemiring R] (A : Hypermatrix (k + 1) V R) (B : Hypermatrix (k + 1) W R)
    (C : Hypermatrix (k + 1) V R) (D : Hypermatrix (k + 1) W R) :
    Hypermatrix.generalMulTensor (Hypermatrix.kronecker A B) (Hypermatrix.kronecker C D) =
      Hypermatrix.kronecker (Hypermatrix.generalMulTensor A C)
        (Hypermatrix.generalMulTensor B D) :=
  Hypermatrix.generalMulTensor_kronecker A B C D

/-- Mixed-product law specialized to vector contraction: `(A ⊗ B)(u ⊗ v) = (A u) ⊗ (B v)`. -/
theorem contract_kronecker_vec {k : ℕ} {V W R : Type*} [Fintype V] [Fintype W] [CommSemiring R]
    (A : Hypermatrix k V R) (B : Hypermatrix k W R) (u : V → R) (v : W → R) :
    Hypermatrix.contract (Hypermatrix.kronecker A B) (Hypermatrix.kroneckerVec u v) =
      Hypermatrix.kroneckerVec (Hypermatrix.contract A u) (Hypermatrix.contract B v) :=
  Hypermatrix.contract_kronecker A B u v

end KroneckerAndGeneralProduct

/-! ### Section 4: Quadratic square-root refinement of AM–GM, equality cases, and counterexamples -/

section SquareInequality

private def upperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

private def lowerPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.2 < p.1

private def nePairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2

private lemma upper_lower_partition (n : ℕ) :
    Disjoint (upperPairs n) (lowerPairs n) ∧ upperPairs n ∪ lowerPairs n = nePairs n := by
  refine ⟨Finset.disjoint_filter.mpr fun _ _ hlt hgt ↦ lt_asymm hlt hgt, ?_⟩
  ext ⟨i, j⟩
  simp only [upperPairs, lowerPairs, nePairs, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, fun hne ↦ lt_or_gt_of_ne hne⟩

private lemma sum_nePairs_eq_sum_erase {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ p ∈ nePairs n, f p.1 p.2) = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j := by
  rw [nePairs, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp [ne_comm]

private lemma sum_nePairs_eq_two_mul_upperPairs {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, f i j = f j i) :
    (∑ p ∈ nePairs n, f p.1 p.2) = 2 * ∑ p ∈ upperPairs n, f p.1 p.2 := by
  obtain ⟨hdisj, hunion⟩ := upper_lower_partition n
  have hlow : (∑ p ∈ lowerPairs n, f p.1 p.2) = ∑ p ∈ upperPairs n, f p.1 p.2 :=
    Finset.sum_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by simpa [upperPairs, lowerPairs] using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simpa [upperPairs, lowerPairs] using hp, Prod.swap_swap p⟩)
      (fun p _ ↦ hsym p.1 p.2)
  rw [← hunion, Finset.sum_union hdisj, hlow, two_mul]

private lemma card_upperPairs_real {n : ℕ} (hn : 2 ≤ n) :
    ((upperPairs n).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h1 : (∑ _p ∈ nePairs n, (1 : ℝ)) = 2 * ∑ _p ∈ upperPairs n, (1 : ℝ) :=
    sum_nePairs_eq_two_mul_upperPairs (fun _ _ ↦ 1) (fun _ _ ↦ rfl)
  rw [sum_nePairs_eq_sum_erase (fun _ _ ↦ (1 : ℝ))] at h1
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h1
  linarith

private lemma double_sum_eq_two_mul_sum_upperPairs {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) = 2 * ∑ p ∈ upperPairs n, f p.1 p.2 := by
  rw [← sum_nePairs_eq_two_mul_upperPairs f hsym, sum_nePairs_eq_sum_erase f]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ f i j) (Finset.mem_univ i), hdiag i, zero_add]

private lemma sum_upperPairs_sq_sub {n : ℕ} (z : Fin n → ℝ) :
    (∑ p ∈ upperPairs n, (z p.1 - z p.2) ^ 2) =
      ((n : ℝ) - 1) * (∑ i : Fin n, z i ^ 2) - 2 * ∑ p ∈ upperPairs n, z p.1 * z p.2 := by
  have h1 : 2 * (∑ p ∈ upperPairs n, (z p.1 - z p.2) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (z i - z j) ^ 2 :=
    (double_sum_eq_two_mul_sum_upperPairs (fun i j ↦ (z i - z j) ^ 2)
      (fun _ _ ↦ by ring) (fun _ ↦ by ring)).symm
  have h2 : (∑ i : Fin n, ∑ j : Fin n, z i * z j) =
      (∑ i : Fin n, z i ^ 2) + 2 * ∑ p ∈ upperPairs n, z p.1 * z p.2 := by
    rw [← sum_nePairs_eq_two_mul_upperPairs (fun i j ↦ z i * z j) (fun _ _ ↦ mul_comm _ _),
      sum_nePairs_eq_sum_erase (fun i j ↦ z i * z j), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ z i * z j) (Finset.mem_univ i), sq]
  have h3 : (∑ i : Fin n, ∑ j : Fin n, (z i - z j) ^ 2) =
      2 * (n : ℝ) * (∑ i : Fin n, z i ^ 2) - 2 * ∑ i : Fin n, ∑ j : Fin n, z i * z j := by
    have hexp : ∀ i : Fin n, (∑ j : Fin n, (z i - z j) ^ 2) =
        (n : ℝ) * z i ^ 2 - 2 * (∑ j : Fin n, z i * z j) + ∑ j : Fin n, z j ^ 2 := fun i ↦ by
      have hsub : (∑ j : Fin n, (z i - z j) ^ 2) =
          ∑ j : Fin n, ((z i ^ 2 - 2 * (z i * z j)) + z j ^ 2) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [Finset.sum_const, nsmul_eq_mul]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

private lemma prod_upperPairs_mul {n : ℕ} {z : Fin n → ℝ} (hz : ∀ i, 0 ≤ z i) :
    (∏ p ∈ upperPairs n, (z p.1 * z p.2)) = (∏ i : Fin n, z i) ^ (n - 1) := by
  obtain ⟨hdisj, hunion⟩ := upper_lower_partition n
  have hlow : (∏ p ∈ lowerPairs n, (z p.1 * z p.2)) = ∏ p ∈ upperPairs n, (z p.1 * z p.2) :=
    Finset.prod_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by simpa [upperPairs, lowerPairs] using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simpa [upperPairs, lowerPairs] using hp, Prod.swap_swap p⟩)
      (fun p _ ↦ mul_comm (z p.1) (z p.2))
  have hne_fst : (∏ p ∈ nePairs n, z p.1) = (∏ i : Fin n, z i) ^ (n - 1) := by
    rw [nePairs, Finset.prod_filter, Fintype.prod_prod_type]
    have hinner : ∀ i : Fin n, (∏ j : Fin n, if i ≠ j then z i else 1) = z i ^ (n - 1) :=
      fun i ↦ by
        rw [← Finset.prod_filter]
        have heq : (Finset.univ.filter fun j : Fin n ↦ i ≠ j) = Finset.univ.erase i := by
          ext j; simp [ne_comm]
        rw [heq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
    simp_rw [hinner, Finset.prod_pow]
  have hne_snd : (∏ p ∈ nePairs n, z p.2) = (∏ i : Fin n, z i) ^ (n - 1) := by
    rw [← hne_fst]
    exact Finset.prod_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by simpa [nePairs, ne_comm] using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simpa [nePairs, ne_comm] using hp, Prod.swap_swap p⟩)
      (fun _ _ ↦ rfl)
  have hsq : (∏ p ∈ upperPairs n, (z p.1 * z p.2)) ^ 2 = ((∏ i : Fin n, z i) ^ (n - 1)) ^ 2 := by
    calc (∏ p ∈ upperPairs n, (z p.1 * z p.2)) ^ 2
        = (∏ p ∈ upperPairs n, (z p.1 * z p.2)) * (∏ p ∈ lowerPairs n, (z p.1 * z p.2)) := by
            rw [sq, hlow]
      _ = ∏ p ∈ nePairs n, (z p.1 * z p.2) := by rw [← hunion, Finset.prod_union hdisj]
      _ = (∏ p ∈ nePairs n, z p.1) * (∏ p ∈ nePairs n, z p.2) := Finset.prod_mul_distrib
      _ = ((∏ i : Fin n, z i) ^ (n - 1)) ^ 2 := by rw [hne_fst, hne_snd, sq]
  exact (sq_eq_sq₀ (Finset.prod_nonneg fun p _ ↦ mul_nonneg (hz p.1) (hz p.2))
    (pow_nonneg (Finset.prod_nonneg fun i _ ↦ hz i) _)).mp hsq

private lemma am_gm_bridge_identities {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i) :
    let w₀ : ℝ := 2 / ((n : ℝ) * ((n : ℝ) - 1))
    let z : Fin n → ℝ := fun i ↦ Real.sqrt (y i)
    0 < w₀ ∧ (∑ _p ∈ upperPairs n, w₀) = 1 ∧
      (∑ p ∈ upperPairs n, w₀ * (z p.1 * z p.2)) =
        (∑ i : Fin n, y i) / (n : ℝ) -
          (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ p ∈ upperPairs n, (z p.1 - z p.2) ^ 2 ∧
      (∏ p ∈ upperPairs n, (z p.1 * z p.2) ^ w₀) =
        (∏ i : Fin n, y i) ^ ((1 : ℝ) / (n : ℝ)) := by
  intro w₀ z
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hw₀_pos : 0 < w₀ := div_pos two_pos (mul_pos hn_pos hnm1_pos)
  have hw₀_sum : (∑ _p ∈ upperPairs n, w₀) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, card_upperPairs_real hn]
    dsimp only [w₀]; field_simp
  have hz_nonneg : ∀ i : Fin n, 0 ≤ z i := fun i ↦ Real.sqrt_nonneg (y i)
  have hz_sq : ∀ i : Fin n, z i ^ 2 = y i := fun i ↦ Real.sq_sqrt (hy i)
  have harith : (∑ p ∈ upperPairs n, w₀ * (z p.1 * z p.2)) =
      (∑ i : Fin n, y i) / (n : ℝ) -
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ p ∈ upperPairs n, (z p.1 - z p.2) ^ 2 := by
    rw [← Finset.mul_sum, sum_upperPairs_sq_sub z]
    simp_rw [hz_sq]
    dsimp only [w₀]; field_simp; ring
  have hgeom : (∏ p ∈ upperPairs n, (z p.1 * z p.2) ^ w₀) =
      (∏ i : Fin n, y i) ^ ((1 : ℝ) / (n : ℝ)) := by
    rw [Real.finsetProd_rpow (upperPairs n) (fun p ↦ z p.1 * z p.2)
      (fun p _ ↦ mul_nonneg (hz_nonneg p.1) (hz_nonneg p.2)) w₀,
      prod_upperPairs_mul hz_nonneg]
    have hprod_z : 0 ≤ ∏ i : Fin n, z i := Finset.prod_nonneg fun i _ ↦ hz_nonneg i
    have hexp : (((n - 1 : ℕ) : ℝ) * w₀) = (2 : ℝ) * ((1 : ℝ) / (n : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      dsimp only [w₀]; field_simp
    calc ((∏ i : Fin n, z i) ^ (n - 1)) ^ w₀
        = (∏ i : Fin n, z i) ^ (((n - 1 : ℕ) : ℝ) * w₀) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_z]
      _ = ((∏ i : Fin n, z i) ^ (2 : ℕ)) ^ ((1 : ℝ) / (n : ℝ)) := by
            rw [hexp, Real.rpow_mul hprod_z, Real.rpow_two]
      _ = (∏ i : Fin n, y i) ^ ((1 : ℝ) / (n : ℝ)) := by
            congr 1; rw [← Finset.prod_pow]; simp_rw [hz_sq]
  exact ⟨hw₀_pos, hw₀_sum, harith, hgeom⟩

/-- **Quadratic square-root refinement of the AM–GM inequality**: for `n ≥ 2` and `∀ i, 0 ≤ y i`,
`(1 / (n * (n - 1))) * ∑_{i < j} (√(y i) - √(y j))² ≤ (∑ i, y i) / n - (∏ i, y i) ^ (1 / n)`. -/
theorem arith_sub_geom_ge_sum_sq_sqrt {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, 0 ≤ y i) :
    (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
          (Real.sqrt (y p.1) - Real.sqrt (y p.2)) ^ 2) ≤
      ((∑ i : Fin n, y i) / (n : ℝ)) - (∏ i : Fin n, y i) ^ ((1 : ℝ) / (n : ℝ)) := by
  obtain ⟨hw₀_pos, hw₀_sum, harith, hgeom⟩ := am_gm_bridge_identities hn hy
  have hamgm := Real.geom_mean_le_arith_mean_weighted (upperPairs n)
    (fun _ ↦ 2 / ((n : ℝ) * ((n : ℝ) - 1)))
    (fun p ↦ Real.sqrt (y p.1) * Real.sqrt (y p.2))
    (fun _ _ ↦ hw₀_pos.le) hw₀_sum
    (fun p _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [harith, hgeom] at hamgm
  change (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
      (∑ p ∈ upperPairs n, (Real.sqrt (y p.1) - Real.sqrt (y p.2)) ^ 2) ≤ _
  linarith

/-- `Finset`-indexed unordered-pairs quadratic refinement of AM–GM (requiring no `DecidableEq` on
`ι`): for `s : Finset ι` with `2 ≤ s.card` and `∀ i ∈ s, 0 ≤ y i`,
`(1 / (2 * s.card * (s.card - 1))) * ∑ i ∈ s, ∑ j ∈ s, (√(y i) - √(y j))² ≤
(∑ i ∈ s, y i) / s.card - (∏ i ∈ s, y i) ^ (1 / s.card)`. -/
theorem arith_sub_geom_ge_sum_sq_sqrt_finset {ι : Type*} {s : Finset ι} (hs : 2 ≤ s.card)
    {y : ι → ℝ} (hy : ∀ i ∈ s, 0 ≤ y i) :
    (1 / (2 * (s.card : ℝ) * ((s.card : ℝ) - 1))) *
        (∑ i ∈ s, ∑ j ∈ s, (Real.sqrt (y i) - Real.sqrt (y j)) ^ 2) ≤
      ((∑ i ∈ s, y i) / (s.card : ℝ)) - (∏ i ∈ s, y i) ^ ((1 : ℝ) / (s.card : ℝ)) := by
  have hcard : Fintype.card (Fin s.card) = Fintype.card ↥s := by
    rw [Fintype.card_fin, Fintype.card_coe]
  obtain ⟨e⟩ : Nonempty (Fin s.card ≃ ↥s) := ⟨Fintype.equivOfCardEq hcard⟩
  let y' : Fin s.card → ℝ := fun a ↦ y (e a).1
  have hfin := arith_sub_geom_ge_sum_sq_sqrt hs (y := y') fun a ↦ hy (e a).1 (e a).2
  have hsum_y : (∑ a : Fin s.card, y' a) = ∑ i ∈ s, y i :=
    (Equiv.sum_comp e fun x : ↥s ↦ y x.1).trans (Finset.sum_coe_sort s y)
  have hprod_y : (∏ a : Fin s.card, y' a) = ∏ i ∈ s, y i :=
    (Equiv.prod_comp e fun x : ↥s ↦ y x.1).trans (Finset.prod_coe_sort s y)
  have hdouble : (∑ i ∈ s, ∑ j ∈ s, (Real.sqrt (y i) - Real.sqrt (y j)) ^ 2) =
      2 * ∑ p ∈ upperPairs s.card, (Real.sqrt (y' p.1) - Real.sqrt (y' p.2)) ^ 2 := by
    rw [← double_sum_eq_two_mul_sum_upperPairs
      (fun a b ↦ (Real.sqrt (y' a) - Real.sqrt (y' b)) ^ 2)
      (fun _ _ ↦ by ring) (fun _ ↦ by ring)]
    have h1 : (∑ a : Fin s.card, ∑ b : Fin s.card, (Real.sqrt (y' a) - Real.sqrt (y' b)) ^ 2) =
        ∑ x : ↥s, ∑ z : ↥s, (Real.sqrt (y x.1) - Real.sqrt (y z.1)) ^ 2 := by
      refine (Finset.sum_congr rfl fun a _ ↦
        Equiv.sum_comp e fun z : ↥s ↦ (Real.sqrt (y (e a).1) - Real.sqrt (y z.1)) ^ 2).trans ?_
      exact Equiv.sum_comp e fun x : ↥s ↦ ∑ z : ↥s, (Real.sqrt (y x.1) - Real.sqrt (y z.1)) ^ 2
    have h2 : (∑ x : ↥s, ∑ z : ↥s, (Real.sqrt (y x.1) - Real.sqrt (y z.1)) ^ 2) =
        ∑ i ∈ s, ∑ j ∈ s, (Real.sqrt (y i) - Real.sqrt (y j)) ^ 2 :=
      (Finset.sum_congr rfl fun x _ ↦
        Finset.sum_coe_sort s fun j ↦ (Real.sqrt (y x.1) - Real.sqrt (y j)) ^ 2).trans
        (Finset.sum_coe_sort s fun i ↦ ∑ j ∈ s, (Real.sqrt (y i) - Real.sqrt (y j)) ^ 2)
    exact (h1.trans h2).symm
  rw [hdouble, ← hsum_y, ← hprod_y]
  have hs2 : (2 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := by linarith
  have hsm1_pos : (0 : ℝ) < (s.card : ℝ) - 1 := by linarith
  have hcoef : (1 / (2 * (s.card : ℝ) * ((s.card : ℝ) - 1))) *
      (2 * ∑ p ∈ upperPairs s.card, (Real.sqrt (y' p.1) - Real.sqrt (y' p.2)) ^ 2) =
      (1 / ((s.card : ℝ) * ((s.card : ℝ) - 1))) *
        ∑ p ∈ upperPairs s.card, (Real.sqrt (y' p.1) - Real.sqrt (y' p.2)) ^ 2 := by field_simp
  rwa [hcoef]

/-- Edge-sum specialization of `arith_sub_geom_ge_sum_sq_sqrt_finset` for `y i = x i ^ k` on `s`
of cardinality `k ≥ 2` (`∀ i ∈ s, 0 ≤ x i`):
`(1 / (2 * (k - 1))) * ∑ i ∈ s, ∑ j ∈ s, (x i ^ (k / 2) - x j ^ (k / 2))² ≤
(∑ i ∈ s, x i ^ k) - k * ∏ i ∈ s, x i`. -/
theorem sum_pow_sub_card_mul_prod_ge_sum_sq_rpow_finset {ι : Type*} {s : Finset ι} {k : ℕ}
    (hk : 2 ≤ k) (hs : s.card = k) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    (1 / (2 * ((k : ℝ) - 1))) *
        (∑ i ∈ s, ∑ j ∈ s, (x i ^ ((k : ℝ) / 2) - x j ^ ((k : ℝ) / 2)) ^ 2) ≤
      (∑ i ∈ s, x i ^ k) - (k : ℝ) * ∏ i ∈ s, x i := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase := arith_sub_geom_ge_sum_sq_sqrt_finset (hs ▸ hk)
    (y := fun i ↦ x i ^ k) (fun i hi ↦ pow_nonneg (hx i hi) k)
  rw [hs] at hbase
  have hsqrt : ∀ i ∈ s, Real.sqrt (x i ^ k) = x i ^ ((k : ℝ) / 2) := fun i hi ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (hx i hi)]
    congr 1; ring
  have hsum_eq :
      (∑ i ∈ s, ∑ j ∈ s, (Real.sqrt (x i ^ k) - Real.sqrt (x j ^ k)) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, (x i ^ ((k : ℝ) / 2) - x j ^ ((k : ℝ) / 2)) ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
      rw [hsqrt i hi, hsqrt j hj]
  have hprod_eq : (∏ i ∈ s, x i ^ k) ^ ((1 : ℝ) / (k : ℝ)) = ∏ i ∈ s, x i := by
    have hp : 0 ≤ ∏ i ∈ s, x i := Finset.prod_nonneg fun i hi ↦ hx i hi
    have hpp : (∏ i ∈ s, x i ^ k) = (∏ i ∈ s, x i) ^ k := Finset.prod_pow s k x
    rw [hpp, ← Real.rpow_natCast, ← Real.rpow_mul hp, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
  rw [hsum_eq, hprod_eq] at hbase
  have hmul := mul_le_mul_of_nonneg_left hbase hk_pos.le
  have hL : (k : ℝ) * ((1 / (2 * (k : ℝ) * ((k : ℝ) - 1))) *
      ∑ i ∈ s, ∑ j ∈ s, (x i ^ ((k : ℝ) / 2) - x j ^ ((k : ℝ) / 2)) ^ 2) =
      (1 / (2 * ((k : ℝ) - 1))) *
        ∑ i ∈ s, ∑ j ∈ s, (x i ^ ((k : ℝ) / 2) - x j ^ ((k : ℝ) / 2)) ^ 2 := by field_simp
  have hR : (k : ℝ) * (((∑ i ∈ s, x i ^ k) / (k : ℝ)) - ∏ i ∈ s, x i) =
      (∑ i ∈ s, x i ^ k) - (k : ℝ) * ∏ i ∈ s, x i := by field_simp
  rwa [hL, hR] at hmul

private lemma eq_iff_pairwise_sqrt_mul_const {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, 0 ≤ y i) :
    ((∑ i : Fin n, y i) / (n : ℝ)) - (∏ i : Fin n, y i) ^ ((1 : ℝ) / (n : ℝ)) =
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
          (∑ p ∈ upperPairs n, (Real.sqrt (y p.1) - Real.sqrt (y p.2)) ^ 2) ↔
      ∀ p ∈ upperPairs n, ∀ q ∈ upperPairs n,
        Real.sqrt (y p.1) * Real.sqrt (y p.2) = Real.sqrt (y q.1) * Real.sqrt (y q.2) := by
  obtain ⟨hw₀_pos, hw₀_sum, harith, hgeom⟩ := am_gm_bridge_identities hn hy
  have hiff := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos (upperPairs n)
    (fun _ ↦ 2 / ((n : ℝ) * ((n : ℝ) - 1)))
    (fun p ↦ Real.sqrt (y p.1) * Real.sqrt (y p.2))
    (fun _ _ ↦ hw₀_pos) hw₀_sum
    (fun p _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [harith, hgeom] at hiff
  refine Iff.trans ?_ hiff
  constructor <;> intro h <;> linarith

private lemma offDiag_sqrt_mul_eq {n : ℕ} (z : Fin n → ℝ)
    (hall : ∀ p ∈ upperPairs n, ∀ q ∈ upperPairs n, z p.1 * z p.2 = z q.1 * z q.2)
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    z i * z j = z k * z l := by
  rcases lt_or_gt_of_ne hij with hij_lt | hij_gt <;>
    rcases lt_or_gt_of_ne hkl with hkl_lt | hkl_gt
  · exact hall (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij_lt⟩)
      (k, l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl_lt⟩)
  · rw [mul_comm (z k) (z l)]
    exact hall (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij_lt⟩)
      (l, k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl_gt⟩)
  · rw [mul_comm (z i) (z j)]
    exact hall (j, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij_gt⟩)
      (k, l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl_lt⟩)
  · rw [mul_comm (z i) (z j), mul_comm (z k) (z l)]
    exact hall (j, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij_gt⟩)
      (l, k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl_gt⟩)

private lemma exists_third_fin {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  by_cases h0 : i.val ≠ 0 ∧ j.val ≠ 0
  · exact ⟨⟨0, by omega⟩, fun h ↦ h0.1 (congrArg Fin.val h).symm,
      fun h ↦ h0.2 (congrArg Fin.val h).symm⟩
  by_cases h1 : i.val ≠ 1 ∧ j.val ≠ 1
  · exact ⟨⟨1, by omega⟩, fun h ↦ h1.1 (congrArg Fin.val h).symm,
      fun h ↦ h1.2 (congrArg Fin.val h).symm⟩
  refine ⟨⟨2, by omega⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hi2 : i.val = 2 := (congrArg Fin.val h).symm
    omega
  · have hj2 : j.val = 2 := (congrArg Fin.val h).symm
    omega

/-- **Sharp equality characterization for strictly positive vectors (`n ≥ 3`)**: for `3 ≤ n` and
`∀ i, 0 < y i`, equality holds in `arith_sub_geom_ge_sum_sq_sqrt` iff `∀ i j, y i = y j`. -/
theorem arith_sub_geom_eq_sum_sq_sqrt_iff_of_pos {n : ℕ} (hn : 3 ≤ n) {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, 0 < y i) :
    ((∑ i : Fin n, y i) / (n : ℝ)) - (∏ i : Fin n, y i) ^ ((1 : ℝ) / (n : ℝ)) =
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
          (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
            (Real.sqrt (y p.1) - Real.sqrt (y p.2)) ^ 2) ↔
      ∀ i j : Fin n, y i = y j := by
  change _ = (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
      (∑ p ∈ upperPairs n, (Real.sqrt (y p.1) - Real.sqrt (y p.2)) ^ 2) ↔ _
  rw [eq_iff_pairwise_sqrt_mul_const (by omega) fun i ↦ (hy i).le]
  constructor
  · intro hall i j
    by_cases hij : i = j
    · subst hij; rfl
    · obtain ⟨k, hki, hkj⟩ := exists_third_fin hn i j
      have hzk : Real.sqrt (y k) ≠ 0 := (Real.sqrt_pos.mpr (hy k)).ne'
      have hzi_eq : Real.sqrt (y i) = Real.sqrt (y j) :=
        mul_right_cancel₀ hzk
          (offDiag_sqrt_mul_eq (fun t ↦ Real.sqrt (y t)) hall (Ne.symm hki) (Ne.symm hkj))
      rw [← Real.sq_sqrt (hy i).le, ← Real.sq_sqrt (hy j).le, hzi_eq]
  · intro hall p _ q _
    rw [hall p.1 q.1, hall p.2 q.2]

/-- **Complete equality characterization for nonnegative vectors (`n ≥ 2`)**: equality holds in
`arith_sub_geom_ge_sum_sq_sqrt` iff `n = 2`, all coordinates of `y` are equal, or `y` has at most
one nonzero coordinate. -/
theorem arith_sub_geom_eq_sum_sq_sqrt_iff_of_nonneg {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, 0 ≤ y i) :
    ((∑ i : Fin n, y i) / (n : ℝ)) - (∏ i : Fin n, y i) ^ ((1 : ℝ) / (n : ℝ)) =
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
          (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
            (Real.sqrt (y p.1) - Real.sqrt (y p.2)) ^ 2) ↔
      n = 2 ∨ (∀ i j : Fin n, y i = y j) ∨
        (Finset.univ.filter (fun i : Fin n ↦ y i ≠ 0)).card ≤ 1 := by
  change _ = (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
      (∑ p ∈ upperPairs n, (Real.sqrt (y p.1) - Real.sqrt (y p.2)) ^ 2) ↔ _
  rw [eq_iff_pairwise_sqrt_mul_const hn hy]
  constructor
  · intro hall
    by_cases hn2 : n = 2
    · exact Or.inl hn2
    · have hn3 : 3 ≤ n := by omega
      by_cases hcard : (Finset.univ.filter (fun i : Fin n ↦ y i ≠ 0)).card ≤ 1
      · exact Or.inr (Or.inr hcard)
      · push Not at hcard
        obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hcard
        have hya : 0 < y a := lt_of_le_of_ne (hy a) (Ne.symm (Finset.mem_filter.mp ha).2)
        have hyb : 0 < y b := lt_of_le_of_ne (hy b) (Ne.symm (Finset.mem_filter.mp hb).2)
        have hc_pos : 0 < Real.sqrt (y a) * Real.sqrt (y b) :=
          mul_pos (Real.sqrt_pos.mpr hya) (Real.sqrt_pos.mpr hyb)
        have hy_pos : ∀ k : Fin n, 0 < y k := fun k ↦ by
          obtain ⟨l, hlk, -⟩ := exists_third_fin hn3 k k
          have hprod : Real.sqrt (y k) * Real.sqrt (y l) = Real.sqrt (y a) * Real.sqrt (y b) :=
            offDiag_sqrt_mul_eq (fun t ↦ Real.sqrt (y t)) hall (Ne.symm hlk) hab
          have hzk_ne : Real.sqrt (y k) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hprod; linarith
          exact lt_of_le_of_ne (hy k) fun h0 ↦ hzk_ne (by rw [← h0, Real.sqrt_zero])
        exact Or.inr (Or.inl ((arith_sub_geom_eq_sum_sq_sqrt_iff_of_pos hn3 hy_pos).mp
          ((eq_iff_pairwise_sqrt_mul_const hn hy).mpr hall)))
  · rintro (rfl | hall | hcard)
    · intro p hp q hq
      have hp' : p = (0, 1) := by
        rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
        have hij : i < j := (Finset.mem_filter.mp hp).2
        ext <;> dsimp <;> omega
      have hq' : q = (0, 1) := by
        rcases q with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
        have hij : i < j := (Finset.mem_filter.mp hq).2
        ext <;> dsimp <;> omega
      rw [hp', hq']
    · intro p _ q _
      rw [hall p.1 q.1, hall p.2 q.2]
    · have hzero : ∀ p ∈ upperPairs n, Real.sqrt (y p.1) * Real.sqrt (y p.2) = 0 := fun p hp ↦ by
        have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
        by_cases h1 : y p.1 = 0
        · rw [h1, Real.sqrt_zero, zero_mul]
        · have h2 : y p.2 = 0 := by
            by_contra h2
            exact hne (Finset.card_le_one_iff.mp hcard
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
          rw [h2, Real.sqrt_zero, mul_zero]
      exact fun p hp q hq ↦ (hzero p hp).trans (hzero q hq).symm

/-- **Boundary counterexample at `n = 2`**: the strictly positive vector `y = ![1, 4]` satisfies
`y 0 ≠ y 1`, yet attains equality in `arith_sub_geom_ge_sum_sq_sqrt`. -/
theorem square_inequality_eq_counterexample_n_eq_two :
    let y : Fin 2 → ℝ := ![1, 4]
    (∀ i : Fin 2, 0 < y i) ∧ y 0 ≠ y 1 ∧
      ((∑ i : Fin 2, y i) / (2 : ℝ)) - (∏ i : Fin 2, y i) ^ ((1 : ℝ) / (2 : ℝ)) =
        (1 / ((2 : ℝ) * ((2 : ℝ) - 1))) *
          (∑ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 < p.2),
            (Real.sqrt (y p.1) - Real.sqrt (y p.2)) ^ 2) := by
  dsimp only
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num, ?_⟩
  exact (arith_sub_geom_eq_sum_sq_sqrt_iff_of_nonneg (by decide : 2 ≤ 2)
    (fun i ↦ by fin_cases i <;> norm_num)).mpr (Or.inl rfl)

/-- **Boundary counterexample at `n = 3` on nonnegative reals**: `y = ![1, 0, 0]` satisfies
`y 0 ≠ y 1`, yet attains equality in `arith_sub_geom_ge_sum_sq_sqrt`. -/
theorem square_inequality_eq_counterexample_three_nonneg :
    let y : Fin 3 → ℝ := ![1, 0, 0]
    (∀ i : Fin 3, 0 ≤ y i) ∧ y 0 ≠ y 1 ∧
      ((∑ i : Fin 3, y i) / (3 : ℝ)) - (∏ i : Fin 3, y i) ^ ((1 : ℝ) / (3 : ℝ)) =
        (1 / ((3 : ℝ) * ((3 : ℝ) - 1))) *
          (∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2),
            (Real.sqrt (y p.1) - Real.sqrt (y p.2)) ^ 2) := by
  dsimp only
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num, ?_⟩
  refine (arith_sub_geom_eq_sum_sq_sqrt_iff_of_nonneg (by decide : 2 ≤ 3)
    (fun i ↦ by fin_cases i <;> norm_num)).mpr (Or.inr (Or.inr ?_))
  refine Finset.card_le_one_iff.mpr fun {a b} ha hb ↦ ?_
  have ha0 : a = 0 := by have ha' := (Finset.mem_filter.mp ha).2; fin_cases a <;> simp_all
  have hb0 : b = 0 := by have hb' := (Finset.mem_filter.mp hb).2; fin_cases b <;> simp_all
  exact ha0.trans hb0.symm

end SquareInequality

/-! ### Section 5: Power-mean Jensen inequality, equality conditions, and odd counterexample -/

section JensenInequality

/-- `Finset`-indexed power-mean Jensen inequality for nonnegative reals (`s.Nonempty`, no
`DecidableEq` on `ι`): `((∑ i ∈ s, y i) / s.card) ^ k ≤ (∑ i ∈ s, y i ^ k) / s.card`. -/
theorem jensen_pow_div_le_finset {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (k : ℕ)
    {y : ι → ℝ} (hy : ∀ i ∈ s, 0 ≤ y i) :
    ((∑ i ∈ s, y i) / (s.card : ℝ)) ^ k ≤ (∑ i ∈ s, y i ^ k) / (s.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hw_nonneg : ∀ _i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hcard_pos.le
  have hw_sum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hj := (convexOn_pow (𝕜 := ℝ) k).map_sum_le hw_nonneg hw_sum fun i hi ↦ hy i hi
  simpa only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul] using hj

/-- Cleared-denominator `Finset` Jensen inequality for `s.card = k` (`1 ≤ k`, `∀ i ∈ s, 0 ≤ y i`):
`(∑ i ∈ s, y i) ^ k / k ^ (k - 1) ≤ ∑ i ∈ s, y i ^ k`. -/
theorem sum_pow_ge_pow_sum_div_pow_finset {ι : Type*} {s : Finset ι} {k : ℕ} (hk : 1 ≤ k)
    (hs : s.card = k) {y : ι → ℝ} (hy : ∀ i ∈ s, 0 ≤ y i) :
    (∑ i ∈ s, y i) ^ k / (k : ℝ) ^ (k - 1) ≤ ∑ i ∈ s, y i ^ k := by
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hj := jensen_pow_div_le_finset hs_ne k hy
  rw [hs, div_pow] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hk_pos.le
  have hpow : (k : ℝ) ^ k = (k : ℝ) * (k : ℝ) ^ (k - 1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp [pow_succ, mul_comm]
  rw [hpow] at hmul
  have hL : (k : ℝ) * ((∑ i ∈ s, y i) ^ k / ((k : ℝ) * (k : ℝ) ^ (k - 1))) =
      (∑ i ∈ s, y i) ^ k / (k : ℝ) ^ (k - 1) := by field_simp
  have hR : (k : ℝ) * ((∑ i ∈ s, y i ^ k) / (k : ℝ)) = ∑ i ∈ s, y i ^ k :=
    mul_div_cancel₀ _ hk_pos.ne'
  rwa [hL, hR] at hmul

/-- Equality characterization for `jensen_pow_div_le_finset` (`2 ≤ k`, `s.Nonempty`): equality
holds if and only if `y` is constant on `s`. -/
theorem jensen_pow_div_eq_iff_finset {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (hk : 2 ≤ k) {y : ι → ℝ} (hy : ∀ i ∈ s, 0 ≤ y i) :
    ((∑ i ∈ s, y i) / (s.card : ℝ)) ^ k = (∑ i ∈ s, y i ^ k) / (s.card : ℝ) ↔
      ∀ i ∈ s, ∀ j ∈ s, y i = y j := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hw_pos : ∀ _i ∈ s, (0 : ℝ) < (s.card : ℝ)⁻¹ := fun _ _ ↦ inv_pos.mpr hcard_pos
  have hw_sum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hiff := (strictConvexOn_pow hk).map_sum_eq_iff_of_pos hw_pos hw_sum fun i hi ↦ hy i hi
  have hL : (∑ i ∈ s, (s.card : ℝ)⁻¹ • y i) = (∑ i ∈ s, y i) / (s.card : ℝ) := by
    simp only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]
  have hR : (∑ i ∈ s, (s.card : ℝ)⁻¹ • (y i ^ k)) = (∑ i ∈ s, y i ^ k) / (s.card : ℝ) := by
    simp only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]
  rw [← hL, ← hR]
  exact hiff.trans ⟨fun h i hi j hj ↦ h hi hj, fun h i hi j hj ↦ h i hi j hj⟩

/-- **Repaired power-mean Jensen inequality on `Fin n`** (`n ≥ 2`, `∀ i, 0 ≤ y i`):
`((∑ i, y i) / n) ^ n ≤ (∑ i, y i ^ n) / n`. -/
theorem jensen_pow_div_le_of_nonneg {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, 0 ≤ y i) :
    ((∑ i : Fin n, y i) / (n : ℝ)) ^ n ≤ (∑ i : Fin n, y i ^ n) / (n : ℝ) :=
  by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    simpa using jensen_pow_div_le_finset hne n fun i _ ↦ hy i

/-- **Sharp equality characterization for `jensen_pow_div_le_of_nonneg`** (`n ≥ 2`, `∀ i, 0 ≤ y i`):
equality holds if and only if `∀ i j, y i = y j`. -/
theorem jensen_pow_div_eq_iff_of_nonneg {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, 0 ≤ y i) :
    ((∑ i : Fin n, y i) / (n : ℝ)) ^ n = (∑ i : Fin n, y i ^ n) / (n : ℝ) ↔
      ∀ i j : Fin n, y i = y j := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  simpa using jensen_pow_div_eq_iff_finset hne hn fun i _ ↦ hy i

/-- **Unconditional even-exponent Jensen inequality on `Fin n`** (`n ≥ 2`, `Even n`): for arbitrary
real numbers `y : Fin n → ℝ`, `((∑ i, y i) / n) ^ n ≤ (∑ i, y i ^ n) / n`. -/
theorem jensen_pow_div_le_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (y : Fin n → ℝ) :
    ((∑ i : Fin n, y i) / (n : ℝ)) ^ n ≤ (∑ i : Fin n, y i ^ n) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_nonneg : ∀ _i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (n : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hn_pos.le
  have hw_sum : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  have hj := (heven.convexOn_pow (𝕜 := ℝ)).map_sum_le hw_nonneg hw_sum fun i _ ↦ Set.mem_univ (y i)
  simpa only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul] using hj

/-- **Equality characterization for even-exponent Jensen inequality** (`n ≥ 2`, `Even n`): for
arbitrary real numbers `y : Fin n → ℝ`, equality holds iff `∀ i j, y i = y j`. -/
theorem jensen_pow_div_eq_iff_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (y : Fin n → ℝ) :
    ((∑ i : Fin n, y i) / (n : ℝ)) ^ n = (∑ i : Fin n, y i ^ n) / (n : ℝ) ↔
      ∀ i j : Fin n, y i = y j := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_pos : ∀ _i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) < (n : ℝ)⁻¹ :=
    fun _ _ ↦ inv_pos.mpr hn_pos
  have hw_sum : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  have hiff := (heven.strictConvexOn_pow (by omega : n ≠ 0)).map_sum_eq_iff_of_pos
    hw_pos hw_sum fun i _ ↦ Set.mem_univ (y i)
  have hL : (∑ i : Fin n, (n : ℝ)⁻¹ • y i) = (∑ i : Fin n, y i) / (n : ℝ) := by
    simp only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]
  have hR : (∑ i : Fin n, (n : ℝ)⁻¹ • (y i ^ n)) = (∑ i : Fin n, y i ^ n) / (n : ℝ) := by
    simp only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]
  rw [← hL, ← hR]
  exact hiff.trans ⟨fun h i j ↦ h (Finset.mem_univ i) (Finset.mem_univ j), fun h i _ j _ ↦ h i j⟩

/-- **Odd-exponent counterexample on negative reals**: for `n = 3` and `y = ![-2, 0, 0]`,
`(∑ i, y i ^ 3) / 3 = -8 / 3 < -8 / 27 = ((∑ i, y i) / 3) ^ 3`. -/
theorem jensen_pow_counterexample_neg_odd :
    let y : Fin 3 → ℝ := ![-2, 0, 0]
    (2 ≤ (3 : ℕ)) ∧ (∑ i : Fin 3, y i ^ 3) / (3 : ℝ) < ((∑ i : Fin 3, y i) / (3 : ℝ)) ^ 3 := by
  dsimp only
  refine ⟨by decide, ?_⟩
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num

end JensenInequality

/-! ### Section 6: Chebyshev, Hölder, and algebraic degree inequalities for Section 4 -/

section AnalyticDegreeInequalities

private lemma chebyshev_lagrange_identity {ι : Type*} (S : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, (f i - f j) * (g i - g j)) =
      2 * ((S.card : ℝ) * (∑ i ∈ S, f i * g i) - (∑ i ∈ S, f i) * (∑ j ∈ S, g j)) := by
  have hinner : ∀ i ∈ S,
      (∑ j ∈ S, (f i - f j) * (g i - g j)) =
        (S.card : ℝ) * (f i * g i) - f i * (∑ j ∈ S, g j) -
          (∑ j ∈ S, f j) * g i + ∑ j ∈ S, f j * g j := fun i _ ↦ by
    have hexp : (∑ j ∈ S, (f i - f j) * (g i - g j)) =
        ∑ j ∈ S, (((f i * g i - f i * g j) - f j * g i) + f j * g j) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum S g (f i), ← Finset.sum_mul S f (g i)]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  ring

private lemma rpow_mul_self_degree {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((k : ℝ) / ((k : ℝ) - 1)) * x = x ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_two, Nat.cast_one]
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [mul_zero, hcast, Real.zero_rpow]
    exact (div_pos (by linarith) hkm1_pos).ne'
  · calc x ^ ((k : ℝ) / ((k : ℝ) - 1)) * x
        = x ^ ((k : ℝ) / ((k : ℝ) - 1)) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((k : ℝ) / ((k : ℝ) - 1) + 1) := (Real.rpow_add hx_pos _ _).symm
      _ = x ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) := by
            congr 1; rw [hcast]; field_simp; ring

/-- **Comonotone Chebyshev sum inequality** on `S : Finset ι` (`k ≥ 2`, `∀ i ∈ S, 0 ≤ d i`, no
`DecidableEq` on `ι`):
`(∑ i ∈ S, d i ^ (k / (k - 1))) * (∑ i ∈ S, d i) ≤ |S| * ∑ i ∈ S, d i ^ ((2k - 1) / (k - 1))`. -/
theorem chebyshev_rpow_degree_le {ι : Type*} {S : Finset ι} {k : ℕ} (hk : 2 ≤ k) {d : ι → ℝ}
    (hd : ∀ i ∈ S, 0 ≤ d i) :
    (∑ i ∈ S, d i ^ ((k : ℝ) / ((k : ℝ) - 1))) * (∑ i ∈ S, d i) ≤
      (S.card : ℝ) * ∑ i ∈ S, d i ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) := by
  set p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hp_pos : 0 < p := div_pos (by linarith) (by linarith)
  let f : ι → ℝ := fun i ↦ d i ^ p
  have hterm_nonneg : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ (f i - f j) * (d i - d j) := fun i hi j hj ↦ by
    rcases le_total (d i) (d j) with hij | hji
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.rpow_le_rpow (hd i hi) hij hp_pos.le)) (sub_nonpos.mpr hij)
    · exact mul_nonneg
        (sub_nonneg.mpr (Real.rpow_le_rpow (hd j hj) hji hp_pos.le)) (sub_nonneg.mpr hji)
  have hsum_nonneg : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (f i - f j) * (d i - d j) :=
    Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ hterm_nonneg i hi j hj
  rw [chebyshev_lagrange_identity S f d,
    Finset.sum_congr rfl fun i hi ↦ rpow_mul_self_degree hk (hd i hi)] at hsum_nonneg
  linarith

/-- **Sharp equality characterization for `chebyshev_rpow_degree_le`**: equality holds iff `d` is
constant on `S`. -/
theorem chebyshev_rpow_degree_eq_iff {ι : Type*} {S : Finset ι} {k : ℕ} (hk : 2 ≤ k) {d : ι → ℝ}
    (hd : ∀ i ∈ S, 0 ≤ d i) :
    (∑ i ∈ S, d i ^ ((k : ℝ) / ((k : ℝ) - 1))) * (∑ i ∈ S, d i) =
        (S.card : ℝ) * ∑ i ∈ S, d i ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) ↔
      ∀ i ∈ S, ∀ j ∈ S, d i = d j := by
  set p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hp_pos : 0 < p := div_pos (by linarith) (by linarith)
  let f : ι → ℝ := fun i ↦ d i ^ p
  have hterm_nonneg : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ (f i - f j) * (d i - d j) := fun i hi j hj ↦ by
    rcases le_total (d i) (d j) with hij | hji
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.rpow_le_rpow (hd i hi) hij hp_pos.le)) (sub_nonpos.mpr hij)
    · exact mul_nonneg
        (sub_nonneg.mpr (Real.rpow_le_rpow (hd j hj) hji hp_pos.le)) (sub_nonneg.mpr hji)
  have hlag := chebyshev_lagrange_identity S f d
  rw [Finset.sum_congr rfl fun i hi ↦ rpow_mul_self_degree hk (hd i hi)] at hlag
  constructor
  · intro heq i hi j hj
    have hsum0 : (∑ a ∈ S, ∑ b ∈ S, (f a - f b) * (d a - d b)) = 0 := by linarith
    have hij0 : (f i - f j) * (d i - d j) = 0 := by
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun a ha ↦ Finset.sum_nonneg fun b hb ↦ hterm_nonneg a ha b hb)).mp hsum0 i hi
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun b hb ↦ hterm_nonneg i hi b hb)).mp ha0 j hj
    rcases mul_eq_zero.mp hij0 with hf0 | hd0
    · exact (Real.rpow_left_inj (hd i hi) (hd j hj) hp_pos.ne').mp (sub_eq_zero.mp hf0)
    · exact sub_eq_zero.mp hd0
  · intro hall
    have hsum0 : (∑ a ∈ S, ∑ b ∈ S, (f a - f b) * (d a - d b)) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by
        rw [hall a ha b hb, sub_self, mul_zero]
    linarith

/-- Quotient form of `chebyshev_rpow_degree_le` valid unconditionally for `∀ i ∈ S, 0 ≤ d i`:
`∑ i ∈ S, d i ≤ |S| * (∑ i ∈ S, d i ^ ((2k - 1) / (k - 1))) / (∑ i ∈ S, d i ^ (k / (k - 1)))`. -/
theorem chebyshev_rpow_degree_div_le {ι : Type*} {S : Finset ι} {k : ℕ} (hk : 2 ≤ k) {d : ι → ℝ}
    (hd : ∀ i ∈ S, 0 ≤ d i) :
    ∑ i ∈ S, d i ≤
      (S.card : ℝ) * (∑ i ∈ S, d i ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
        (∑ i ∈ S, d i ^ ((k : ℝ) / ((k : ℝ) - 1))) := by
  set p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hp_pos : 0 < p := div_pos (by linarith) (by linarith)
  set D : ℝ := ∑ i ∈ S, d i ^ p
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hd i hi) p
  rcases hD_nonneg.eq_or_lt with hD0 | hD_pos
  · have hd0 : ∀ i ∈ S, d i = 0 := fun i hi ↦
      (Real.rpow_eq_zero (hd i hi) hp_pos.ne').mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ Real.rpow_nonneg (hd j hj) p).mp
          hD0.symm i hi)
    rw [Finset.sum_eq_zero hd0, ← hD0, div_zero]
  · rw [le_div_iff₀ hD_pos, mul_comm]
    exact chebyshev_rpow_degree_le hk hd

/-- **General Hölder inequality for hypergraph degrees** on `S : Finset ι` (`k ≥ 2`,
`∀ i ∈ S, 0 ≤ d i`, `∀ i ∈ S, 0 ≤ a i`, no `DecidableEq` on `ι`):
`∑ i ∈ S, d i * a i ≤ (∑ i ∈ S, a i ^ k) ^ (1 / k) *
(∑ i ∈ S, d i ^ (k / (k - 1))) ^ ((k - 1) / k)`. -/
theorem holder_mul_rpow_degree_le {ι : Type*} {S : Finset ι} {k : ℕ} (hk : 2 ≤ k)
    {d a : ι → ℝ} (hd : ∀ i ∈ S, 0 ≤ d i) (ha : ∀ i ∈ S, 0 ≤ a i) :
    ∑ i ∈ S, d i * a i ≤
      (∑ i ∈ S, a i ^ k) ^ ((1 : ℝ) / (k : ℝ)) *
        (∑ i ∈ S, d i ^ ((k : ℝ) / ((k : ℝ) - 1))) ^ (((k : ℝ) - 1) / (k : ℝ)) := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  set q : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  have hpq : ((k : ℝ)).HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hk_gt1, ?_⟩
    dsimp only [q]; field_simp; ring
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg S hpq ha hd
  have hcomm : (∑ i ∈ S, d i * a i) = ∑ i ∈ S, a i * d i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm (d i) (a i)
  have hapow : (∑ i ∈ S, a i ^ (k : ℝ)) = ∑ i ∈ S, a i ^ k :=
    Finset.sum_congr rfl fun i _ ↦ Real.rpow_natCast (a i) k
  have hqinv : (1 : ℝ) / q = ((k : ℝ) - 1) / (k : ℝ) := by dsimp only [q]; field_simp
  rwa [← hcomm, hapow, hqinv] at hhold

/-- **Power-mean / Hölder degree inequality** on `S : Finset ι` (`k ≥ 2`, `∀ i ∈ S, 0 ≤ d i`, no
`DecidableEq` on `ι`):
`∑ i ∈ S, d i ≤ |S| ^ (1 / k) * (∑ i ∈ S, d i ^ (k / (k - 1))) ^ ((k - 1) / k)`. -/
theorem holder_rpow_degree_le {ι : Type*} {S : Finset ι} {k : ℕ} (hk : 2 ≤ k) {d : ι → ℝ}
    (hd : ∀ i ∈ S, 0 ≤ d i) :
    ∑ i ∈ S, d i ≤
      (S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
        (∑ i ∈ S, d i ^ ((k : ℝ) / ((k : ℝ) - 1))) ^ (((k : ℝ) - 1) / (k : ℝ)) := by
  simpa using holder_mul_rpow_degree_le hk hd (a := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)

/-- **Sharp equality characterization for `holder_rpow_degree_le`**: equality holds iff `d` is
constant on `S`. -/
theorem holder_rpow_degree_eq_iff {ι : Type*} {S : Finset ι} {k : ℕ} (hk : 2 ≤ k) {d : ι → ℝ}
    (hd : ∀ i ∈ S, 0 ≤ d i) :
    ∑ i ∈ S, d i =
        (S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
          (∑ i ∈ S, d i ^ ((k : ℝ) / ((k : ℝ) - 1))) ^ (((k : ℝ) - 1) / (k : ℝ)) ↔
      ∀ i ∈ S, ∀ j ∈ S, d i = d j := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  set p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  have hp_gt1 : 1 < p := (one_lt_div hkm1_pos).mpr (by linarith)
  have hp_pos : 0 < p := by linarith
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · rw [Finset.sum_empty, Finset.card_empty, Nat.cast_zero,
      Real.zero_rpow (one_div_ne_zero hk_pos.ne'), zero_mul]
    simp
  · set s : ℝ := (S.card : ℝ)
    have hs_pos : 0 < s := Nat.cast_pos.mpr hS_ne.card_pos
    have hw_pos : ∀ _i ∈ S, 0 < s⁻¹ := fun _ _ ↦ inv_pos.mpr hs_pos
    have hw_sum : ∑ _i ∈ S, s⁻¹ = 1 := by
      simp [s, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hs_pos.ne']
    have hjensen_eq := (strictConvexOn_rpow hp_gt1).map_sum_eq_iff_of_pos hw_pos hw_sum
      fun i hi ↦ hd i hi
    have hL_sum : (∑ i ∈ S, s⁻¹ • d i) = (∑ i ∈ S, d i) / s := by
      simp only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]
    have hR_sum : (∑ i ∈ S, s⁻¹ • (d i ^ p)) = (∑ i ∈ S, d i ^ p) / s := by
      simp only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]
    rw [hL_sum, hR_sum] at hjensen_eq
    have hjensen_iff : ((∑ i ∈ S, d i) / s) ^ p = (∑ i ∈ S, d i ^ p) / s ↔
        ∀ i ∈ S, ∀ j ∈ S, d i = d j :=
      hjensen_eq.trans ⟨fun h i hi j hj ↦ h hi hj, fun h i hi j hj ↦ h i hi j hj⟩
    rw [← hjensen_iff]
    have hL_nonneg : 0 ≤ (∑ i ∈ S, d i) / s :=
      div_nonneg (Finset.sum_nonneg fun i hi ↦ hd i hi) hs_pos.le
    have hsum_p_nonneg : 0 ≤ ∑ i ∈ S, d i ^ p :=
      Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hd i hi) p
    have hRHS_id : s ^ ((1 : ℝ) / (k : ℝ)) * (∑ i ∈ S, d i ^ p) ^ (((k : ℝ) - 1) / (k : ℝ)) =
        s * (((∑ i ∈ S, d i ^ p) / s) ^ (1 / p)) := by
      have hpinv : 1 / p = ((k : ℝ) - 1) / (k : ℝ) := by dsimp only [p]; field_simp
      have hs_pow : s ^ ((1 : ℝ) / (k : ℝ)) * s ^ (((k : ℝ) - 1) / (k : ℝ)) = s := by
        rw [← Real.rpow_add hs_pos]
        have hexp : (1 : ℝ) / (k : ℝ) + ((k : ℝ) - 1) / (k : ℝ) = 1 := by field_simp; ring
        rw [hexp, Real.rpow_one]
      have hs_p_ne : s ^ (((k : ℝ) - 1) / (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
      symm
      calc s * (((∑ i ∈ S, d i ^ p) / s) ^ (1 / p))
          = s * ((∑ i ∈ S, d i ^ p) ^ (((k : ℝ) - 1) / (k : ℝ)) /
              s ^ (((k : ℝ) - 1) / (k : ℝ))) := by
              rw [hpinv, Real.div_rpow hsum_p_nonneg hs_pos.le]
        _ = (s / s ^ (((k : ℝ) - 1) / (k : ℝ))) *
              (∑ i ∈ S, d i ^ p) ^ (((k : ℝ) - 1) / (k : ℝ)) := by ring
        _ = s ^ ((1 : ℝ) / (k : ℝ)) * (∑ i ∈ S, d i ^ p) ^ (((k : ℝ) - 1) / (k : ℝ)) := by
              rw [(eq_div_iff hs_p_ne).mpr hs_pow]
    rw [hRHS_id]
    constructor
    · intro heq
      have hdiv : (∑ i ∈ S, d i) / s = ((∑ i ∈ S, d i ^ p) / s) ^ (1 / p) :=
        (div_eq_iff hs_pos.ne').mpr (by linarith)
      rw [hdiv, ← Real.rpow_mul (div_nonneg hsum_p_nonneg hs_pos.le),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    · intro heq
      have h1 : (((∑ i ∈ S, d i) / s) ^ p) ^ (1 / p) = ((∑ i ∈ S, d i ^ p) / s) ^ (1 / p) :=
        congrArg (fun t : ℝ ↦ t ^ (1 / p)) heq
      rw [← Real.rpow_mul hL_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1
      have hmul := congrArg (fun t : ℝ ↦ s * t) h1
      simpa [mul_div_cancel₀ _ hs_pos.ne'] using hmul

/-- **Pointwise AM–GM comparison inequality** (`k ≥ 2`, `0 ≤ a`):
`k * a ≤ 2 * a ^ (k / 2) + (k - 2)`. -/
theorem mul_le_two_mul_rpow_half_add_sub_two {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 0 ≤ a) :
    (k : ℝ) * a ≤ 2 * a ^ ((k : ℝ) / 2) + ((k : ℝ) - 2) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  set w₁ : ℝ := 2 / (k : ℝ)
  set w₂ : ℝ := ((k : ℝ) - 2) / (k : ℝ)
  have hw₁ : 0 ≤ w₁ := div_nonneg zero_le_two hk_pos.le
  have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith) hk_pos.le
  have hw_sum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp; ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
    (Real.rpow_nonneg ha ((k : ℝ) / 2)) zero_le_one hw_sum
  have hgeom : (a ^ ((k : ℝ) / 2)) ^ w₁ * (1 : ℝ) ^ w₂ = a := by
    rw [Real.one_rpow, mul_one, ← Real.rpow_mul ha]
    have hexp : ((k : ℝ) / 2) * w₁ = 1 := by dsimp only [w₁]; field_simp
    rw [hexp, Real.rpow_one]
  rw [hgeom, mul_one] at hamgm
  have hmul := mul_le_mul_of_nonneg_left hamgm hk_pos.le
  have hR : (k : ℝ) * (w₁ * a ^ ((k : ℝ) / 2) + w₂) =
      2 * a ^ ((k : ℝ) / 2) + ((k : ℝ) - 2) := by dsimp only [w₁, w₂]; field_simp
  rwa [hR] at hmul

/-- **Pointwise convexity comparison inequality** (`k ≥ 2`, `0 ≤ a`):
`((a + (k - 1)) ^ k - k ^ k) / k ^ (k - 1) ≤ a ^ k - 1`. -/
theorem add_sub_one_pow_sub_pow_div_le_pow_sub_one {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 0 ≤ a) :
    ((a + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k) / (k : ℝ) ^ (k - 1) ≤ a ^ k - 1 := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkpow_pos : (0 : ℝ) < (k : ℝ) ^ (k - 1) := pow_pos hk_pos _
  set w₁ : ℝ := 1 / (k : ℝ)
  set w₂ : ℝ := ((k : ℝ) - 1) / (k : ℝ)
  have hw₁ : 0 ≤ w₁ := div_nonneg zero_le_one hk_pos.le
  have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith) hk_pos.le
  have hw : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp; ring
  have hconv := (convexOn_pow (𝕜 := ℝ) k).2 ha (zero_le_one : (0 : ℝ) ≤ 1) hw₁ hw₂ hw
  simp only [smul_eq_mul, one_pow, mul_one] at hconv
  have hcomb : w₁ * a + w₂ = (a + ((k : ℝ) - 1)) / (k : ℝ) := by dsimp only [w₁, w₂]; field_simp
  have hcomb_rhs : w₁ * a ^ k + w₂ = (a ^ k + ((k : ℝ) - 1)) / (k : ℝ) := by
    dsimp only [w₁, w₂]; field_simp
  rw [hcomb, div_pow, hcomb_rhs] at hconv
  have hk_split : (k : ℝ) ^ k = (k : ℝ) * (k : ℝ) ^ (k - 1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k); simp [pow_succ, mul_comm]
  have hmul := mul_le_mul_of_nonneg_left hconv (pow_pos hk_pos k).le
  rw [mul_div_cancel₀ _ (pow_pos hk_pos k).ne', hk_split] at hmul
  have hR : (k : ℝ) * (k : ℝ) ^ (k - 1) * ((a ^ k + ((k : ℝ) - 1)) / (k : ℝ)) =
      (k : ℝ) ^ (k - 1) * (a ^ k + ((k : ℝ) - 1)) := by field_simp
  rw [hR] at hmul
  rw [div_le_iff₀ hkpow_pos, hk_split]
  linarith

/-- **Pointwise Bernoulli lower bound** (`k ≥ 2`, `0 ≤ a`):
`k ^ k * (a - 1) ≤ (a + (k - 1)) ^ k - k ^ k`. -/
theorem pow_mul_sub_one_le_add_sub_one_pow_sub_pow {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 0 ≤ a) :
    (k : ℝ) ^ k * (a - 1) ≤ (a + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  set s : ℝ := (a - 1) / (k : ℝ)
  have hs : -2 ≤ s := (le_div_iff₀ hk_pos).mpr (by linarith)
  have hbern := one_add_mul_le_pow hs k
  have h1s : 1 + s = (a + ((k : ℝ) - 1)) / (k : ℝ) := by dsimp only [s]; field_simp; ring
  have hns : 1 + (k : ℝ) * s = a := by dsimp only [s]; field_simp; ring
  rw [h1s, div_pow, hns] at hbern
  have hmul := mul_le_mul_of_nonneg_left hbern (pow_pos hk_pos k).le
  rw [mul_div_cancel₀ _ (pow_pos hk_pos k).ne'] at hmul
  linarith

end AnalyticDegreeInequalities

end Papers.arxiv_2109_03507
