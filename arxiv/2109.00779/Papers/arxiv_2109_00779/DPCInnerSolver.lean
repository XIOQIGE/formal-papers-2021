module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Liu, Tianyao Huang, Yimin Liu,
   "Transmit Design for Joint MIMO Radar and Multiuser Communications with Transmit Covariance
   Constraint", arXiv:2109.00779 (v1), https://arxiv.org/abs/2109.00779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Quasiconvex
public import Papers.arxiv_2109_00779.DPCSINRDuality
public import Papers.arxiv_2109_00779.DPCSINRBalancing
public import Papers.arxiv_2109_00779.SignalModel
public import Papers.arxiv_2109_00779.SimplexProjections

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef

/-!
# Dirty Paper Coding SINR Balancing: Fixed-Point Inner Solver and Quasiconvexity

This module formalizes Section IV-B.2 (Algorithm 1, Eqs. (29)–(30)) and the
convexity/quasiconvexity structure of the inner optimal value `\gamma_o(Y)` from Section IV-B.3 of
Xiang Liu, Tianyao Huang, and Yimin Liu, *Transmit Design for Joint MIMO Radar and Multiuser
Communications with Transmit Covariance Constraint* (`arXiv:2109.00779v1`), in Lean with standard
Lean axioms.

## Main declarations

* **Fixed-point inner minimization (Algorithm 1, Eqs. (29)–(30))**:
  `dpcInnerUnnormStep`, `dpcInnerFixedPointStep`, `dpcForwardParam`,
  `existsUnique_dpcInnerSolution`, `dpcInnerOptVal`, `dpcInnerOptVec`, `dpcInnerOptVal_pos`,
  `dpcInnerOptVec_pos`, `sum_dpcInnerOptVec_eq_one`, `dpcInnerOpt_eq`, `dpcInnerOpt_unique`,
  `isLeast_dpcInnerOptVal`, `dpcInnerFixedPointStep_opt`, `dpcInnerOptVal_anti_loewner`.
* **Singular-direction index set `\mathcal{I}(Y)` (Eq. (30))**:
  `dpcSingularIndexSet`, `mem_dpcSingularIndexSet_iff`, `dpcSingularIndexSet_eq_empty_of_posDef`,
  `dpcInnerFeasible_eq_zero_of_mem_dpcSingularIndexSet`.
* **Concavity of forward parameters, quasiconvexity of `\gamma_o(Y)`, and `K = 10` counterexample**:
  `concaveOn_dpcForwardParam_apply_posDef`, `concaveOn_sum_dpcForwardParam_posDef`,
  `quasiconvexOn_dpcInnerOptVal_posDef`, `convexOn_dpcInnerOptVal_posDef_fin_one`,
  `erratum_sec4_gamma_o_not_convex_counterexample`.

## Source correspondence

Corresponds to `arXiv:2109.00779v1`, Section IV-B.2 (Eqs. (29)–(30), Algorithm 1) and
Section IV-B.3.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2109_00779

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### Private Matrix and Quadratic-Form Utilities -/

section Helpers

private lemma isHermitian_vecMulVec_self {r : ℕ} (v : Fin r → ℂ) :
    (Matrix.vecMulVec v (star v)).IsHermitian := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec]

private lemma mulVec_vecMulVec_self {r : ℕ} (u f : Fin r → ℂ) :
    Matrix.vecMulVec u (star u) *ᵥ f = (star u ⬝ᵥ f) • u := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul, Pi.star_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma posSemidef_vecMulVec_self {r : ℕ} (v : Fin r → ℂ) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_vecMulVec_self v) fun x ↦ ?_
  have h1 : star x ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ x) = ((‖star v ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mulVec_vecMulVec_self, dotProduct_smul, smul_eq_mul, mul_comm,
      show star x ⬝ᵥ v = star (star v ⬝ᵥ x) by simp [dotProduct, mul_comm],
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [h1, Complex.nonneg_iff]; exact ⟨sq_nonneg _, rfl⟩

private lemma posDef_dpcDualMatrixStep {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) {d : Fin K → ℝ}
    (hd : ∀ i, 0 ≤ d i) (k : Fin K) : (dpcDualMatrixStep u Y d k).PosDef := by
  rw [dpcDualMatrixStep_def]
  exact hY.add_posSemidef (Finset.sum_induction _ Matrix.PosSemidef
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
    fun i _ ↦ (posSemidef_vecMulVec_self (u i)).smul (hd i))

private lemma posDef_dpcDualMatrixStep_of_lt {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) {d : Fin K → ℝ} {k : Fin K}
    (hd : ∀ i : Fin K, i < k → 0 ≤ d i) : (dpcDualMatrixStep u Y d k).PosDef := by
  rw [dpcDualMatrixStep_def]
  exact hY.add_posSemidef (Finset.sum_induction _ Matrix.PosSemidef
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
    fun i hi ↦ (posSemidef_vecMulVec_self (u i)).smul (hd i (Finset.mem_filter.mp hi).2))

private lemma ringInverse_eq_matrixInv {n : Type*} [Fintype n] [DecidableEq n]
    {α : Type*} [CommRing α] {M : Matrix n n α} (hM : IsUnit M) :
    Ring.inverse M = M⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  calc Ring.inverse M = Ring.inverse M * (M * M⁻¹) := by rw [Matrix.mul_nonsing_inv M hdet, mul_one]
    _ = (Ring.inverse M * M) * M⁻¹ := by rw [mul_assoc]
    _ = M⁻¹ := by rw [Ring.inverse_mul_cancel M hM, one_mul]

private lemma loewner_le_dpcDualMatrixStep {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) {d₁ d₂ : Fin K → ℝ} {k : Fin K}
    (hle : ∀ i : Fin K, i < k → d₁ i ≤ d₂ i) :
    dpcDualMatrixStep u Y d₁ k ≤ dpcDualMatrixStep u Y d₂ k := by
  rw [dpcDualMatrixStep_def, dpcDualMatrixStep_def, Matrix.le_iff]
  have hdiff :
      (Y + ∑ i ∈ Finset.univ.filter (· < k), d₂ i • Matrix.vecMulVec (u i) (star (u i))) -
        (Y + ∑ i ∈ Finset.univ.filter (· < k), d₁ i • Matrix.vecMulVec (u i) (star (u i))) =
      ∑ i ∈ Finset.univ.filter (· < k),
        (d₂ i - d₁ i) • Matrix.vecMulVec (u i) (star (u i)) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (sub_smul (d₂ i) (d₁ i) _).symm
  rw [hdiff]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
    Matrix.PosSemidef.zero fun i hi ↦
      (posSemidef_vecMulVec_self (u i)).smul (sub_nonneg.mpr (hle i (Finset.mem_filter.mp hi).2))

private lemma continuousOn_finset_sum' {ι α R : Type*} [TopologicalSpace α]
    [AddCommMonoid R] [TopologicalSpace R] [ContinuousAdd R] (s : Finset ι)
    {f : ι → α → R} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma posDef_sub_rankOne_iff {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.PosDef)
    {u : Fin r → ℂ} (hu : u ≠ 0) (c : ℝ) :
    (M - c • Matrix.vecMulVec u (star u)).PosSemidef ↔ c * (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re ≤ 1 := by
  have hquad_pos : 0 < (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re := hM.inv.re_dotProduct_pos hu
  rcases le_or_gt c 0 with hc0 | hc0
  · refine ⟨fun _ ↦ (mul_nonpos_of_nonpos_of_nonneg hc0 hquad_pos.le).trans zero_le_one, fun _ ↦ ?_⟩
    rw [show M - c • Matrix.vecMulVec u (star u) = M + (-c) • Matrix.vecMulVec u (star u) by
      rw [neg_smul, sub_eq_add_neg]]
    exact hM.posSemidef.add ((posSemidef_vecMulVec_self u).smul (neg_nonneg.mpr hc0))
  · let X : Matrix (Fin r) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) u
    have hqol : Matrix.quadOverLin X M = Matrix.of (fun _ _ : Fin 1 ↦ star u ⬝ᵥ (M⁻¹ *ᵥ u)) := by
      ext _ _; simp only [Matrix.quadOverLin_def, X, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.replicateCol_apply, Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    let D : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal fun _ ↦ ((c⁻¹ : ℝ) : ℂ)
    have hD_pd : D.PosDef :=
      Matrix.PosDef.diagonal fun _ ↦ Complex.pos_iff.mpr ⟨inv_pos.mpr hc0, rfl⟩
    have hDp : D.hermitianPseudoInverse = Matrix.diagonal fun _ ↦ (c : ℂ) := by
      rw [Matrix.hermitianPseudoInverse_of_posDef hD_pd]; ext _ _; simp [D, Complex.ofReal_inv]
    have hDDp : D * D.hermitianPseudoInverse = 1 := by
      rw [hDp, Matrix.diagonal_mul_diagonal]; ext _ _; simp [hc0.ne']
    have h1 : (Matrix.fromBlocks M X Xᴴ D).PosSemidef ↔
        (M - c • Matrix.vecMulVec u (star u)).PosSemidef := by
      rw [Matrix.posSemidef_fromBlocks_iff_hermitianPseudoInverse₂₂]
      have hmul : X * D.hermitianPseudoInverse * Xᴴ = c • Matrix.vecMulVec u (star u) := by
        rw [hDp]; ext i j
        simp [X, Matrix.mul_apply, Matrix.vecMulVec_apply, Complex.real_smul]; ring
      simp [hD_pd.posSemidef, hmul, hDDp]
    have him : (star u ⬝ᵥ (M⁻¹ *ᵥ u)).im = 0 := by
      simpa using hM.inv.isHermitian.im_star_dotProduct_mulVec_self u
    have hreal : star u ⬝ᵥ (M⁻¹ *ᵥ u) = ((star u ⬝ᵥ (M⁻¹ *ᵥ u)).re : ℂ) := Complex.ext rfl him
    have hherm : (D - Matrix.of (fun _ _ : Fin 1 ↦ star u ⬝ᵥ (M⁻¹ *ᵥ u))).IsHermitian := by
      rw [Matrix.IsHermitian]; ext i j; fin_cases i; fin_cases j; simp [D, Complex.ext_iff, him]
    have heig : (D - Matrix.of (fun _ _ : Fin 1 ↦ star u ⬝ᵥ (M⁻¹ *ᵥ u))).PosSemidef ↔
        0 ≤ (c⁻¹ - (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re) := by
      refine ⟨fun hpsd ↦ by simpa [D] using (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := 0))).1,
        fun hnn ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_⟩
      rw [Complex.nonneg_iff]; refine ⟨?_, (hherm.im_star_dotProduct_mulVec_self x).symm⟩
      have hdiff : D 0 0 - (Matrix.of (fun _ _ : Fin 1 ↦ star u ⬝ᵥ (M⁻¹ *ᵥ u))) 0 0 =
          ((c⁻¹ - (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re : ℝ) : ℂ) := by
        dsimp [D]; rw [Matrix.diagonal_apply_eq, hreal]; simp
      have hmv : ((D - Matrix.of (fun _ _ : Fin 1 ↦ star u ⬝ᵥ (M⁻¹ *ᵥ u))) *ᵥ x) 0 =
          ((c⁻¹ - (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re : ℝ) : ℂ) * x 0 := by
        change ∑ j : Fin 1,
          (D 0 j - (Matrix.of fun _ _ : Fin 1 ↦ star u ⬝ᵥ (M⁻¹ *ᵥ u)) 0 j) * x j = _
        rw [Fin.sum_univ_one, hdiff]
      have hdot : (star x ⬝ᵥ ((D - Matrix.of (fun _ _ : Fin 1 ↦
            star u ⬝ᵥ (M⁻¹ *ᵥ u))) *ᵥ x)).re =
          (c⁻¹ - (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re) * ‖x 0‖ ^ 2 := by
        rw [dotProduct, Fin.sum_univ_one, hmv, Pi.star_apply, Complex.star_def,
          show starRingEnd ℂ (x 0) * (↑(c⁻¹ - (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re) * x 0) =
            ↑(c⁻¹ - (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re) * (starRingEnd ℂ (x 0) * x 0) by ring,
          Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hdot]; exact mul_nonneg hnn (sq_nonneg _)
    rw [← h1, hM.posSemidef_fromBlocks_iff_quadOverLin_le X D, Matrix.le_iff, hqol, heig,
      sub_nonneg, ← one_div c, le_div_iff₀ hc0, mul_comm]

end Helpers

/-! ### 1. Fixed-Point Inner Minimization (`\label{fix-point}`, `\eqref{eq-opty}`, `\eqref{eq-dd}`)
-/

section InnerMinimization

/-- Unnormalized fixed-point update `\hat{d}_k = (u_kᴴ (Y + ∑_{i < k} d_i u_i u_iᴴ)† u_k)⁻¹`
in Algorithm 1 (`\label{fix-point}`). -/
def dpcInnerUnnormStep {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (d : Fin K → ℝ) (k : Fin K) : ℝ :=
  ((star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y d k).hermitianPseudoInverse *ᵥ u k)).re)⁻¹

/-- Definitional expansion of `dpcInnerUnnormStep`. -/
theorem dpcInnerUnnormStep_def {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (d : Fin K → ℝ) :
    dpcInnerUnnormStep u Y d = fun k ↦
      ((star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y d k).hermitianPseudoInverse *ᵥ u k)).re)⁻¹ :=
  funext fun k ↦ by rw [dpcInnerUnnormStep]

/-- Pointwise evaluation of `dpcInnerUnnormStep`. -/
@[simp, grind =]
theorem dpcInnerUnnormStep_apply {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (d : Fin K → ℝ) (k : Fin K) :
    dpcInnerUnnormStep u Y d k =
      ((star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y d k).hermitianPseudoInverse *ᵥ u k)).re)⁻¹ := by
  rw [dpcInnerUnnormStep]

/-- Normalized fixed-point iteration step `d_k ↦ \hat{d}_k / ∑_i \hat{d}_i` in Algorithm 1
(`\label{fix-point}`). -/
def dpcInnerFixedPointStep {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (d : Fin K → ℝ) (k : Fin K) : ℝ :=
  dpcInnerUnnormStep u Y d k / ∑ i : Fin K, dpcInnerUnnormStep u Y d i

/-- Definitional expansion of `dpcInnerFixedPointStep`. -/
theorem dpcInnerFixedPointStep_def {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (d : Fin K → ℝ) :
    dpcInnerFixedPointStep u Y d = fun k ↦
      dpcInnerUnnormStep u Y d k / ∑ i : Fin K, dpcInnerUnnormStep u Y d i :=
  funext fun k ↦ by rw [dpcInnerFixedPointStep]

/-- Pointwise evaluation of `dpcInnerFixedPointStep`. -/
@[simp, grind =]
theorem dpcInnerFixedPointStep_apply {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (d : Fin K → ℝ) (k : Fin K) :
    dpcInnerFixedPointStep u Y d k =
      dpcInnerUnnormStep u Y d k / ∑ i : Fin K, dpcInnerUnnormStep u Y d i := by
  rw [dpcInnerFixedPointStep]

private def dpcForwardAux {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (γ : ℝ) : ℕ → Fin K → ℝ
  | 0 => fun _ ↦ 0
  | n + 1 =>
      let d := dpcForwardAux u Y γ n
      fun k ↦ if (k : ℕ) < n then d k
        else if (k : ℕ) = n then
          γ / (star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y d k)⁻¹ *ᵥ u k)).re
        else 0

private lemma dpcForwardAux_prefix {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (γ : ℝ) {m n : ℕ} (hmn : m ≤ n) {k : Fin K} (hk : (k : ℕ) < m) :
    dpcForwardAux u Y γ n k = dpcForwardAux u Y γ m k := by
  induction n with
  | zero => omega
  | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hkn : (k : ℕ) < n := by omega
        simp only [dpcForwardAux, ite_eq_left_iff.mpr (fun h ↦ absurd hkn h)]
        exact ih (by omega)

private lemma dpcDualMatrixStep_dpcForwardAux {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (γ : ℝ) {m n : ℕ} (hmn : m ≤ n) {k : Fin K}
    (hk : (k : ℕ) ≤ m) :
    dpcDualMatrixStep u Y (dpcForwardAux u Y γ n) k =
      dpcDualMatrixStep u Y (dpcForwardAux u Y γ m) k := by
  rw [dpcDualMatrixStep_def, dpcDualMatrixStep_def]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : (i : ℕ) < m := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hk
  rw [dpcForwardAux_prefix u Y γ hmn him]

private lemma dpcForwardAux_eq {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (γ : ℝ) {n : ℕ} {k : Fin K} (hk : (k : ℕ) < n) :
    dpcForwardAux u Y γ n k =
      γ / (star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y (dpcForwardAux u Y γ n) k)⁻¹ *ᵥ u k)).re := by
  have hk1 : (k : ℕ) + 1 ≤ n := hk
  rw [dpcForwardAux_prefix u Y γ hk1 (Nat.lt_succ_self k)]
  simp only [dpcForwardAux, lt_irrefl, ↓reduceIte]
  rw [dpcDualMatrixStep_dpcForwardAux u Y γ (le_of_lt hk) le_rfl]

/-- Forward recursive parameter vector `d(γ) : Fin K → ℝ` defined inductively on `k : Fin K`
by `d_k = γ / (u_kᴴ (Y + ∑_{i < k} d_i u_i u_iᴴ)⁻¹ u_k).re`. -/
def dpcForwardParam {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (γ : ℝ) : Fin K → ℝ :=
  dpcForwardAux u Y γ K

/-- Recursive fixed-point equation satisfied by `dpcForwardParam u Y γ` at every index `k`. -/
theorem dpcForwardParam_eq {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (γ : ℝ) (k : Fin K) :
    dpcForwardParam u Y γ k =
      γ / (star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y (dpcForwardParam u Y γ) k)⁻¹ *ᵥ u k)).re := by
  rw [dpcForwardParam]; exact dpcForwardAux_eq u Y γ k.isLt

/-- Strict positivity of `dpcForwardParam u Y γ k` when `Y.PosDef`, `0 < γ`, and `∀ k, u k ≠ 0`. -/
theorem dpcForwardParam_pos {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) {γ : ℝ} (hγ : 0 < γ)
    (hu : ∀ k, u k ≠ 0) (k : Fin K) : 0 < dpcForwardParam u Y γ k := by
  have hind : ∀ m : ℕ, ∀ j : Fin K, (j : ℕ) < m → 0 < dpcForwardParam u Y γ j := by
    intro m; induction m with
    | zero => intro _ hj; omega
    | succ m ih =>
        intro j hj
        rw [dpcForwardParam_eq]
        have hM : (dpcDualMatrixStep u Y (dpcForwardParam u Y γ) j).PosDef :=
          posDef_dpcDualMatrixStep_of_lt u hY fun i hij ↦ (ih i (by omega)).le
        exact div_pos hγ (hM.inv.re_dotProduct_pos (hu j))
  exact hind K k k.isLt

/-- Cleared-denominator identity
`d_k(γ) * (u_kᴴ (Y + ∑_{i < k} d_i(γ) u_i u_iᴴ)⁻¹ u_k).re = γ`. -/
theorem dpcForwardParam_mul_quad_eq {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) {γ : ℝ} (hγ : 0 < γ)
    (hu : ∀ k, u k ≠ 0) (k : Fin K) :
    dpcForwardParam u Y γ k *
      (star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y (dpcForwardParam u Y γ) k)⁻¹ *ᵥ u k)).re = γ := by
  have hpos := dpcForwardParam_pos u hY hγ hu
  have hM : (dpcDualMatrixStep u Y (dpcForwardParam u Y γ) k).PosDef :=
    posDef_dpcDualMatrixStep u hY (fun i ↦ (hpos i).le) k
  have hden : 0 <
      (star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y (dpcForwardParam u Y γ) k)⁻¹ *ᵥ u k)).re :=
    hM.inv.re_dotProduct_pos (hu k)
  rw [dpcForwardParam_eq, div_mul_cancel₀ _ hden.ne']

/-- Componentwise strict monotonicity of `γ ↦ dpcForwardParam u Y γ k` on `(0, ∞)`. -/
theorem strictMonoOn_dpcForwardParam_apply {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0) (k : Fin K) :
    StrictMonoOn (fun γ : ℝ ↦ dpcForwardParam u Y γ k) (Set.Ioi 0) := by
  have hind : ∀ m : ℕ, ∀ j : Fin K, (j : ℕ) < m →
      StrictMonoOn (fun γ : ℝ ↦ dpcForwardParam u Y γ j) (Set.Ioi 0) := by
    intro m; induction m with
    | zero => intro _ hj; omega
    | succ m ih =>
        intro j hj γ₁ hγ₁ γ₂ hγ₂ hlt
        dsimp only
        have hpos₁ := dpcForwardParam_pos u hY hγ₁ hu
        have hpos₂ := dpcForwardParam_pos u hY hγ₂ hu
        have hM₁ : (dpcDualMatrixStep u Y (dpcForwardParam u Y γ₁) j).PosDef :=
          posDef_dpcDualMatrixStep u hY (fun i ↦ (hpos₁ i).le) j
        have hM₂ : (dpcDualMatrixStep u Y (dpcForwardParam u Y γ₂) j).PosDef :=
          posDef_dpcDualMatrixStep u hY (fun i ↦ (hpos₂ i).le) j
        have hM_le : dpcDualMatrixStep u Y (dpcForwardParam u Y γ₁) j ≤
            dpcDualMatrixStep u Y (dpcForwardParam u Y γ₂) j :=
          loewner_le_dpcDualMatrixStep u Y fun i hij ↦
            (ih i (by omega) hγ₁ hγ₂ hlt).le
        have hq_le :
            (star (u j) ⬝ᵥ ((dpcDualMatrixStep u Y (dpcForwardParam u Y γ₂) j)⁻¹ *ᵥ u j)).re ≤
              (star (u j) ⬝ᵥ
                ((dpcDualMatrixStep u Y (dpcForwardParam u Y γ₁) j)⁻¹ *ᵥ u j)).re := by
          have hsub := Matrix.le_iff.mp (hM₁.inv_le_inv hM_le)
          have hnn := hsub.re_dotProduct_nonneg (u j)
          rw [Matrix.sub_mulVec, dotProduct_sub, RCLike.re_to_complex, Complex.sub_re] at hnn
          linarith
        have hq₂_pos : 0 <
            (star (u j) ⬝ᵥ ((dpcDualMatrixStep u Y (dpcForwardParam u Y γ₂) j)⁻¹ *ᵥ u j)).re :=
          hM₂.inv.re_dotProduct_pos (hu j)
        rw [dpcForwardParam_eq, dpcForwardParam_eq]
        exact (div_lt_div_iff_of_pos_right (hq₂_pos.trans_le hq_le)).mpr hlt |>.trans_le
          (div_le_div_of_nonneg_left hγ₂.le hq₂_pos hq_le)
  exact hind K k k.isLt

/-- Strict monotonicity of `γ ↦ ∑ k, dpcForwardParam u Y γ k` on `(0, ∞)` when `0 < K`. -/
theorem strictMonoOn_sum_dpcForwardParam {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0) :
    StrictMonoOn (fun γ : ℝ ↦ ∑ k : Fin K, dpcForwardParam u Y γ k) (Set.Ioi 0) := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦
    strictMonoOn_dpcForwardParam_apply u hY hu k hγ₁ hγ₂ hlt

/-- Continuity of `γ ↦ dpcForwardParam u Y γ k` on `(0, ∞)`. -/
theorem continuousOn_dpcForwardParam_apply {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0) (k : Fin K) :
    ContinuousOn (fun γ : ℝ ↦ dpcForwardParam u Y γ k) (Set.Ioi 0) := by
  have hind : ∀ m : ℕ, ∀ j : Fin K, (j : ℕ) < m →
      ContinuousOn (fun γ : ℝ ↦ dpcForwardParam u Y γ j) (Set.Ioi 0) := by
    intro m; induction m with
    | zero => intro _ hj; omega
    | succ m ih =>
        intro j hj
        have hstep_cont : ContinuousOn
            (fun γ : ℝ ↦ dpcDualMatrixStep u Y (dpcForwardParam u Y γ) j) (Set.Ioi 0) := by
          simp_rw [dpcDualMatrixStep_def]
          refine continuousOn_const.add (continuousOn_finset_sum' _ fun i hi ↦ ?_)
          have him : (i : ℕ) < m := by
            have := (Finset.mem_filter.mp hi).2; omega
          exact (Complex.continuous_ofReal.comp_continuousOn (ih i him)).smul continuousOn_const
        have hinv_cont : ContinuousOn
            (fun γ : ℝ ↦ (dpcDualMatrixStep u Y (dpcForwardParam u Y γ) j)⁻¹) (Set.Ioi 0) := by
          intro γ hγ
          have hpos := dpcForwardParam_pos u hY hγ hu
          have hM : (dpcDualMatrixStep u Y (dpcForwardParam u Y γ) j).PosDef :=
            posDef_dpcDualMatrixStep u hY (fun i ↦ (hpos i).le) j
          have hinv_mat : ContinuousAt
              (Ring.inverse : Matrix (Fin r) (Fin r) ℂ → Matrix (Fin r) (Fin r) ℂ)
              (dpcDualMatrixStep u Y (dpcForwardParam u Y γ) j) := by
            convert NormedRing.inverse_continuousAt hM.isUnit.unit
            exact hM.isUnit.unit_spec.symm
          have hring : ContinuousAt
              (fun x : ℝ ↦ Ring.inverse (dpcDualMatrixStep u Y (dpcForwardParam u Y x) j)) γ :=
            ContinuousAt.comp
              (f := fun x : ℝ ↦ dpcDualMatrixStep u Y (dpcForwardParam u Y x) j)
              (g := Ring.inverse)
              hinv_mat (hstep_cont.continuousAt (isOpen_Ioi.mem_nhds hγ))
          have heq_nhds :
              (fun x : ℝ ↦ (dpcDualMatrixStep u Y (dpcForwardParam u Y x) j)⁻¹) =ᶠ[nhds γ]
                (fun x : ℝ ↦ Ring.inverse (dpcDualMatrixStep u Y (dpcForwardParam u Y x) j)) := by
            filter_upwards [isOpen_Ioi.mem_nhds hγ] with x hx
            have hposx := dpcForwardParam_pos u hY hx hu
            have hMx : (dpcDualMatrixStep u Y (dpcForwardParam u Y x) j).PosDef :=
              posDef_dpcDualMatrixStep u hY (fun i ↦ (hposx i).le) j
            exact (ringInverse_eq_matrixInv hMx.isUnit).symm
          exact (hring.congr_of_eventuallyEq heq_nhds).continuousWithinAt
        have hquad_cont : ContinuousOn
            (fun γ : ℝ ↦ (star (u j) ⬝ᵥ
              ((dpcDualMatrixStep u Y (dpcForwardParam u Y γ) j)⁻¹ *ᵥ u j)).re) (Set.Ioi 0) := by
          simp only [dotProduct, Matrix.mulVec]
          refine Complex.continuous_re.comp_continuousOn
            (continuousOn_finset_sum' _ fun a _ ↦ continuousOn_const.mul ?_)
          exact continuousOn_finset_sum' _ fun b _ ↦
            ((continuous_apply b).comp_continuousOn
              ((continuous_apply a).comp_continuousOn hinv_cont)).mul continuousOn_const
        have heq : (fun γ : ℝ ↦ dpcForwardParam u Y γ j) =
            fun γ ↦ γ / (star (u j) ⬝ᵥ
              ((dpcDualMatrixStep u Y (dpcForwardParam u Y γ) j)⁻¹ *ᵥ u j)).re :=
          funext fun γ ↦ dpcForwardParam_eq u Y γ j
        rw [heq]
        refine continuousOn_id.div hquad_cont fun γ hγ ↦ ?_
        have hpos := dpcForwardParam_pos u hY hγ hu
        have hM : (dpcDualMatrixStep u Y (dpcForwardParam u Y γ) j).PosDef :=
          posDef_dpcDualMatrixStep u hY (fun i ↦ (hpos i).le) j
        exact (hM.inv.re_dotProduct_pos (hu j)).ne'
  exact hind K k k.isLt

private lemma eq_dpcForwardParam_of_mul_quad_eq {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0)
    {d : Fin K → ℝ} {γ : ℝ} (hpos : ∀ k, 0 < d k)
    (heq : ∀ k, γ = d k * (star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y d k)⁻¹ *ᵥ u k)).re) :
    d = dpcForwardParam u Y γ := by
  have hind : ∀ m : ℕ, ∀ j : Fin K, (j : ℕ) < m → d j = dpcForwardParam u Y γ j := by
    intro m; induction m with
    | zero => intro _ hj; omega
    | succ m ih =>
        intro j hj
        have hstep : dpcDualMatrixStep u Y d j =
            dpcDualMatrixStep u Y (dpcForwardParam u Y γ) j := by
          rw [dpcDualMatrixStep_def, dpcDualMatrixStep_def]
          congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [ih i (by have := (Finset.mem_filter.mp hi).2; omega)]
        have hM := posDef_dpcDualMatrixStep u hY (fun i ↦ (hpos i).le) j
        have hq_pos : 0 < (star (u j) ⬝ᵥ ((dpcDualMatrixStep u Y d j)⁻¹ *ᵥ u j)).re :=
          hM.inv.re_dotProduct_pos (hu j)
        rw [dpcForwardParam_eq, ← hstep, heq j, mul_div_cancel_right₀ _ hq_pos.ne']
  ext j; exact hind K j j.isLt

/-- Existence and uniqueness of the inner solution `(d*(Y), γ_o(Y))` solving `\eqref{eq-dd}` when
`0 < K`, `Y.PosDef`, and `∀ k, u k ≠ 0`. -/
theorem existsUnique_dpcInnerSolution {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0) :
    ∃! p : (Fin K → ℝ) × ℝ,
      (∑ k : Fin K, p.1 k = 1) ∧ (∀ k : Fin K, 0 < p.1 k) ∧
        ∀ k : Fin K, p.2 =
          p.1 k * (star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y p.1 k)⁻¹ *ᵥ u k)).re := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  let f : ℝ → ℝ := fun γ ↦ ∑ k : Fin K, dpcForwardParam u Y γ k
  have hf_cont : ContinuousOn f (Set.Ioi 0) :=
    continuousOn_finset_sum' _ fun k _ ↦ continuousOn_dpcForwardParam_apply u hY hu k
  have hf_mono : StrictMonoOn f (Set.Ioi 0) := strictMonoOn_sum_dpcForwardParam hK u hY hu
  let k₀ : Fin K := ⟨0, hK⟩
  let γ_hi : ℝ := (star (u k₀) ⬝ᵥ (Y⁻¹ *ᵥ u k₀)).re
  have hγ_hi_pos : 0 < γ_hi := hY.inv.re_dotProduct_pos (hu k₀)
  have hf_hi : 1 ≤ f γ_hi := by
    have hpos := dpcForwardParam_pos u hY hγ_hi_pos hu
    have hY_le : Y ≤ dpcDualMatrixStep u Y (dpcForwardParam u Y γ_hi) k₀ := by
      rw [dpcDualMatrixStep_def, Matrix.le_iff, add_sub_cancel_left]
      exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
        Matrix.PosSemidef.zero fun i _ ↦ (posSemidef_vecMulVec_self (u i)).smul (hpos i).le
    have hq_le : (star (u k₀) ⬝ᵥ ((dpcDualMatrixStep u Y (dpcForwardParam u Y γ_hi) k₀)⁻¹ *ᵥ
        u k₀)).re ≤ γ_hi := by
      have hnn := (Matrix.le_iff.mp (hY.inv_le_inv hY_le)).re_dotProduct_nonneg (u k₀)
      rw [Matrix.sub_mulVec, dotProduct_sub, RCLike.re_to_complex, Complex.sub_re] at hnn
      linarith
    have hM₀ : (dpcDualMatrixStep u Y (dpcForwardParam u Y γ_hi) k₀).PosDef :=
      posDef_dpcDualMatrixStep u hY (fun i ↦ (hpos i).le) k₀
    have hq₀_pos : 0 < (star (u k₀) ⬝ᵥ
        ((dpcDualMatrixStep u Y (dpcForwardParam u Y γ_hi) k₀)⁻¹ *ᵥ u k₀)).re :=
      hM₀.inv.re_dotProduct_pos (hu k₀)
    have h1_le : 1 ≤ dpcForwardParam u Y γ_hi k₀ := by
      rw [dpcForwardParam_eq, one_le_div hq₀_pos]; exact hq_le
    exact h1_le.trans (Finset.single_le_sum (fun i _ ↦ (hpos i).le) (Finset.mem_univ k₀))
  let q₁ : Fin K → ℝ := fun k ↦
    (star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y (dpcForwardParam u Y 1) k)⁻¹ *ᵥ u k)).re
  have hq₁_pos : ∀ k, 0 < q₁ k := fun k ↦
    (posDef_dpcDualMatrixStep u hY
      (fun i ↦ (dpcForwardParam_pos u hY one_pos hu i).le) k).inv.re_dotProduct_pos (hu k)
  let q_min : ℝ := Finset.univ.inf' Finset.univ_nonempty q₁
  have hq_min_pos : 0 < q_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hq₁_pos k
  let γ_lo : ℝ := min 1 (q_min / (K : ℝ))
  have hγ_lo_pos : 0 < γ_lo := lt_min one_pos (div_pos hq_min_pos (Nat.cast_pos.mpr hK))
  have hγ_lo_le1 : γ_lo ≤ 1 := min_le_left _ _
  have hf_lo : f γ_lo ≤ 1 := by
    have hpos_lo := dpcForwardParam_pos u hY hγ_lo_pos hu
    have hk_le (k : Fin K) : dpcForwardParam u Y γ_lo k ≤ γ_lo / q_min := by
      have hM_le : dpcDualMatrixStep u Y (dpcForwardParam u Y γ_lo) k ≤
          dpcDualMatrixStep u Y (dpcForwardParam u Y 1) k := by
        rcases eq_or_lt_of_le hγ_lo_le1 with heq | hlt
        · rw [heq]
        · exact loewner_le_dpcDualMatrixStep u Y fun i _ ↦
            (strictMonoOn_dpcForwardParam_apply u hY hu i hγ_lo_pos one_pos hlt).le
      have hM_lo : (dpcDualMatrixStep u Y (dpcForwardParam u Y γ_lo) k).PosDef :=
        posDef_dpcDualMatrixStep u hY (fun i ↦ (hpos_lo i).le) k
      have hq_ge : q_min ≤ (star (u k) ⬝ᵥ
          ((dpcDualMatrixStep u Y (dpcForwardParam u Y γ_lo) k)⁻¹ *ᵥ u k)).re := by
        have hnn := (Matrix.le_iff.mp (hM_lo.inv_le_inv hM_le)).re_dotProduct_nonneg (u k)
        rw [Matrix.sub_mulVec, dotProduct_sub, RCLike.re_to_complex, Complex.sub_re] at hnn
        exact (Finset.inf'_le q₁ (Finset.mem_univ k)).trans (by dsimp [q₁]; linarith)
      rw [dpcForwardParam_eq]
      exact div_le_div_of_nonneg_left hγ_lo_pos.le hq_min_pos hq_ge
    calc f γ_lo ≤ ∑ _ : Fin K, (γ_lo / q_min) := Finset.sum_le_sum fun k _ ↦ hk_le k
      _ = (K : ℝ) * (γ_lo / q_min) := by simp
      _ ≤ (K : ℝ) * ((q_min / (K : ℝ)) / q_min) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_right _ _) hq_min_pos.le)
            (Nat.cast_nonneg _)
      _ = 1 := by field_simp [(Nat.cast_pos.mpr hK).ne', hq_min_pos.ne']
  have hlo_le_hi : γ_lo ≤ γ_hi := by
    by_contra hgt; push Not at hgt
    have := hf_mono hγ_hi_pos hγ_lo_pos hgt; linarith
  have hmem_ivt : (1 : ℝ) ∈ Set.Icc (f γ_lo) (f γ_hi) := ⟨hf_lo, hf_hi⟩
  obtain ⟨γStar, hγStar_icc, hγStar_eq⟩ := intermediate_value_Icc hlo_le_hi
    (hf_cont.mono fun x hx ↦ hγ_lo_pos.trans_le hx.1) hmem_ivt
  have hγStar_pos : 0 < γStar := hγ_lo_pos.trans_le hγStar_icc.1
  refine ⟨(dpcForwardParam u Y γStar, γStar),
    ⟨hγStar_eq, dpcForwardParam_pos u hY hγStar_pos hu,
      fun k ↦ (dpcForwardParam_mul_quad_eq u hY hγStar_pos hu k).symm⟩, ?_⟩
  rintro ⟨d', γ'⟩ ⟨hsum', hpos', heq'⟩
  dsimp only at hsum' hpos' heq'
  have hγ'_pos : 0 < γ' := by
    have hM₀ : (dpcDualMatrixStep u Y d' k₀).PosDef :=
      posDef_dpcDualMatrixStep u hY (fun i ↦ (hpos' i).le) k₀
    rw [heq' k₀]
    exact mul_pos (hpos' k₀) (hM₀.inv.re_dotProduct_pos (hu k₀))
  have hd'_eq : d' = dpcForwardParam u Y γ' :=
    eq_dpcForwardParam_of_mul_quad_eq u hY hu hpos' heq'
  have hγ'_eq : γ' = γStar := hf_mono.injOn hγ'_pos hγStar_pos
    (by change ∑ k, dpcForwardParam u Y γ' k = f γStar; rw [← hd'_eq, hsum', ← hγStar_eq])
  exact Prod.ext (hd'_eq.trans (hγ'_eq ▸ rfl)) hγ'_eq

/-- Optimal inner value `γ_o(Y)` of `\eqref{eq-opty}` / `\eqref{eq-dd}`. -/
def dpcInnerOptVal {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  sInf {γ : ℝ | 0 < γ ∧ ∑ k : Fin K, dpcForwardParam u Y γ k = 1}

/-- Definitional expansion of `dpcInnerOptVal`. -/
theorem dpcInnerOptVal_def {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ) :
    dpcInnerOptVal u Y = sInf {γ : ℝ | 0 < γ ∧ ∑ k : Fin K, dpcForwardParam u Y γ k = 1} := by
  rw [dpcInnerOptVal]

/-- Optimal inner dual vector `d*(Y)` of `\eqref{eq-opty}` / `\eqref{eq-dd}`. -/
def dpcInnerOptVec {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ) :
    Fin K → ℝ :=
  dpcForwardParam u Y (dpcInnerOptVal u Y)

/-- Definitional expansion of `dpcInnerOptVec`. -/
theorem dpcInnerOptVec_def {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ) :
    dpcInnerOptVec u Y = dpcForwardParam u Y (dpcInnerOptVal u Y) := by
  rw [dpcInnerOptVec]

/-- Characterization of `(dpcInnerOptVec u Y, dpcInnerOptVal u Y)` as the unique solution of
`\eqref{eq-dd}`. -/
theorem dpcInnerOpt_eq {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0) :
    (∑ k : Fin K, dpcInnerOptVec u Y k = 1) ∧
      (∀ k : Fin K, 0 < dpcInnerOptVec u Y k) ∧
      0 < dpcInnerOptVal u Y ∧
      ∀ k : Fin K, dpcInnerOptVal u Y =
        dpcInnerOptVec u Y k *
          (star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y (dpcInnerOptVec u Y) k)⁻¹ *ᵥ u k)).re := by
  obtain ⟨⟨dStar, γStar⟩, ⟨hsum, hpos, heq⟩, huniq⟩ := existsUnique_dpcInnerSolution hK u hY hu
  dsimp only at hsum hpos heq
  have hγStar_pos : 0 < γStar := by
    let k₀ : Fin K := ⟨0, hK⟩
    have hM₀ := posDef_dpcDualMatrixStep u hY (fun i ↦ (hpos i).le) k₀
    rw [heq k₀]; exact mul_pos (hpos k₀) (hM₀.inv.re_dotProduct_pos (hu k₀))
  have hdStar_eq : dStar = dpcForwardParam u Y γStar :=
    eq_dpcForwardParam_of_mul_quad_eq u hY hu hpos heq
  have hset : {γ : ℝ | 0 < γ ∧ ∑ k : Fin K, dpcForwardParam u Y γ k = 1} = {γStar} := by
    ext γ; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hγ, hs⟩ ↦ ?_, fun h ↦ h ▸ ⟨hγStar_pos, by rw [← hdStar_eq, hsum]⟩⟩
    exact (Prod.mk.inj (huniq (dpcForwardParam u Y γ, γ)
      ⟨hs, dpcForwardParam_pos u hY hγ hu,
        fun k ↦ (dpcForwardParam_mul_quad_eq u hY hγ hu k).symm⟩)).2
  have hval : dpcInnerOptVal u Y = γStar := by rw [dpcInnerOptVal_def, hset, csInf_singleton]
  have hvec : dpcInnerOptVec u Y = dStar := by rw [dpcInnerOptVec_def, hval, ← hdStar_eq]
  rw [hval, hvec]; exact ⟨hsum, hpos, hγStar_pos, heq⟩

/-- Strict positivity of `dpcInnerOptVal u Y`. -/
theorem dpcInnerOptVal_pos {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0) :
    0 < dpcInnerOptVal u Y :=
  (dpcInnerOpt_eq hK u hY hu).2.2.1

/-- Strict positivity of `dpcInnerOptVec u Y k`. -/
theorem dpcInnerOptVec_pos {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0) (k : Fin K) :
    0 < dpcInnerOptVec u Y k :=
  (dpcInnerOpt_eq hK u hY hu).2.1 k

/-- Unit simplex normalization `∑ k, dpcInnerOptVec u Y k = 1`. -/
theorem sum_dpcInnerOptVec_eq_one {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0) :
    ∑ k : Fin K, dpcInnerOptVec u Y k = 1 :=
  (dpcInnerOpt_eq hK u hY hu).1

/-- Uniqueness of any solution `(d, γ)` to `\eqref{eq-dd}`. -/
theorem dpcInnerOpt_unique {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0)
    {d : Fin K → ℝ} {γ : ℝ} (hsum : ∑ k : Fin K, d k = 1) (hpos : ∀ k, 0 < d k)
    (heq : ∀ k, γ = d k * (star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y d k)⁻¹ *ᵥ u k)).re) :
    d = dpcInnerOptVec u Y ∧ γ = dpcInnerOptVal u Y := by
  obtain ⟨hsumStar, hposStar, _, heqStar⟩ := dpcInnerOpt_eq hK u hY hu
  have h1 : (d, γ) = (dpcInnerOptVec u Y, dpcInnerOptVal u Y) :=
    (existsUnique_dpcInnerSolution hK u hY hu).unique
      ⟨hsum, hpos, heq⟩ ⟨hsumStar, hposStar, heqStar⟩
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

/-- Equivalence with the inner minimization problem `\eqref{eq-opty}`: `dpcInnerOptVal u Y` is the
minimum of `{γ > 0 | ∃ d ≥ 0, 1 ≤ ∑ k, d k ∧ ∀ k, (M_k(Y, d) - (d_k / γ) u_k u_kᴴ).PosSemidef}`. -/
theorem isLeast_dpcInnerOptVal {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0) :
    IsLeast
      {γ : ℝ | 0 < γ ∧ ∃ d : Fin K → ℝ, (∀ k, 0 ≤ d k) ∧ 1 ≤ ∑ k, d k ∧
        ∀ k : Fin K,
          (dpcDualMatrixStep u Y d k -
            (d k / γ) • Matrix.vecMulVec (u k) (star (u k))).PosSemidef}
      (dpcInnerOptVal u Y) := by
  obtain ⟨hsumStar, hposStar, hγStar_pos, heqStar⟩ := dpcInnerOpt_eq hK u hY hu
  refine ⟨⟨hγStar_pos, dpcInnerOptVec u Y, fun k ↦ (hposStar k).le, hsumStar.ge, fun k ↦ ?_⟩, ?_⟩
  · have hM := posDef_dpcDualMatrixStep u hY (fun i ↦ (hposStar i).le) k
    rw [posDef_sub_rankOne_iff hM (hu k), div_mul_eq_mul_div, ← heqStar k, div_self hγStar_pos.ne']
  · rintro γ ⟨hγ_pos, d, hd_nn, hsum_ge1, hpsd⟩
    have hd_le_fwd : ∀ m : ℕ, ∀ j : Fin K, (j : ℕ) < m → d j ≤ dpcForwardParam u Y γ j := by
      intro m; induction m with
      | zero => intro _ hj; omega
      | succ m ih =>
          intro j hj
          have hM_d := posDef_dpcDualMatrixStep u hY hd_nn j
          have hfwd_pos := dpcForwardParam_pos u hY hγ_pos hu
          have hM_f := posDef_dpcDualMatrixStep u hY (fun i ↦ (hfwd_pos i).le) j
          have hM_le : dpcDualMatrixStep u Y d j ≤
              dpcDualMatrixStep u Y (dpcForwardParam u Y γ) j :=
            loewner_le_dpcDualMatrixStep u Y fun i hij ↦ ih i (by omega)
          have hq_le : (star (u j) ⬝ᵥ
              ((dpcDualMatrixStep u Y (dpcForwardParam u Y γ) j)⁻¹ *ᵥ u j)).re ≤
              (star (u j) ⬝ᵥ ((dpcDualMatrixStep u Y d j)⁻¹ *ᵥ u j)).re := by
            have hnn := (Matrix.le_iff.mp (hM_d.inv_le_inv hM_le)).re_dotProduct_nonneg (u j)
            rw [Matrix.sub_mulVec, dotProduct_sub, RCLike.re_to_complex, Complex.sub_re] at hnn
            linarith
          have hqf_pos : 0 < (star (u j) ⬝ᵥ
              ((dpcDualMatrixStep u Y (dpcForwardParam u Y γ) j)⁻¹ *ᵥ u j)).re :=
            hM_f.inv.re_dotProduct_pos (hu j)
          have hbound := (posDef_sub_rankOne_iff hM_d (hu j) (d j / γ)).mp (hpsd j)
          have hd_le_div :
              d j ≤ γ / (star (u j) ⬝ᵥ ((dpcDualMatrixStep u Y d j)⁻¹ *ᵥ u j)).re := by
            rw [le_div_iff₀ (hqf_pos.trans_le hq_le)]
            have hmul := mul_le_mul_of_nonneg_right hbound hγ_pos.le
            rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hγ_pos.ne', one_mul] at hmul
          rw [dpcForwardParam_eq]
          exact hd_le_div.trans (div_le_div_of_nonneg_left hγ_pos.le hqf_pos hq_le)
    have hsum_le : ∑ k : Fin K, dpcInnerOptVec u Y k ≤ ∑ k : Fin K, dpcForwardParam u Y γ k := by
      rw [hsumStar]
      exact hsum_ge1.trans (Finset.sum_le_sum fun k _ ↦ hd_le_fwd K k k.isLt)
    by_contra hlt; push Not at hlt
    have hstrict := strictMonoOn_sum_dpcForwardParam hK u hY hu hγ_pos hγStar_pos hlt
    change ∑ k : Fin K, dpcForwardParam u Y γ k <
      ∑ k : Fin K, dpcForwardParam u Y (dpcInnerOptVal u Y) k at hstrict
    rw [← dpcInnerOptVec_def] at hstrict
    linarith

/-- Fixed-point invariance of `dpcInnerOptVec u Y` under Algorithm 1 (`dpcInnerFixedPointStep`). -/
theorem dpcInnerFixedPointStep_opt {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0) :
    dpcInnerFixedPointStep u Y (dpcInnerOptVec u Y) = dpcInnerOptVec u Y := by
  obtain ⟨hsumStar, hposStar, hγStar_pos, heqStar⟩ := dpcInnerOpt_eq hK u hY hu
  have hunnorm (k : Fin K) :
      dpcInnerUnnormStep u Y (dpcInnerOptVec u Y) k =
        dpcInnerOptVec u Y k / dpcInnerOptVal u Y := by
    have hM := posDef_dpcDualMatrixStep u hY (fun i ↦ (hposStar i).le) k
    rw [dpcInnerUnnormStep_apply, Matrix.hermitianPseudoInverse_of_posDef hM]
    have hq_eq : (star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y (dpcInnerOptVec u Y) k)⁻¹ *ᵥ u k)).re =
        dpcInnerOptVal u Y / dpcInnerOptVec u Y k := by
      rw [eq_div_iff (hposStar k).ne', mul_comm]; exact (heqStar k).symm
    rw [hq_eq, inv_div]
  ext k
  rw [dpcInnerFixedPointStep_apply]
  simp_rw [hunnorm, ← Finset.sum_div, hsumStar, one_div, div_inv_eq_mul,
    div_mul_cancel₀ _ hγStar_pos.ne']

/-- Loewner antitonicity of the inner optimal value:
`Y₁ ≤ Y₂ → dpcInnerOptVal u Y₂ ≤ dpcInnerOptVal u Y₁`. -/
theorem dpcInnerOptVal_anti_loewner {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y₁ Y₂ : Matrix (Fin r) (Fin r) ℂ} (hY₁ : Y₁.PosDef) (hle : Y₁ ≤ Y₂) (hu : ∀ k, u k ≠ 0) :
    dpcInnerOptVal u Y₂ ≤ dpcInnerOptVal u Y₁ := by
  have hY₂ : Y₂.PosDef := by
    simpa only [add_sub_cancel] using hY₁.add_posSemidef (Matrix.le_iff.mp hle)
  obtain ⟨hsum₁, hpos₁, hγ₁_pos, heq₁⟩ := dpcInnerOpt_eq hK u hY₁ hu
  refine (isLeast_dpcInnerOptVal hK u hY₂ hu).2
    ⟨hγ₁_pos, dpcInnerOptVec u Y₁, fun k ↦ (hpos₁ k).le, hsum₁.ge, fun k ↦ ?_⟩
  have hM₁ := posDef_dpcDualMatrixStep u hY₁ (fun i ↦ (hpos₁ i).le) k
  have hpsd₁ : (dpcDualMatrixStep u Y₁ (dpcInnerOptVec u Y₁) k -
      (dpcInnerOptVec u Y₁ k / dpcInnerOptVal u Y₁) •
        Matrix.vecMulVec (u k) (star (u k))).PosSemidef := by
    rw [posDef_sub_rankOne_iff hM₁ (hu k), div_mul_eq_mul_div, ← heq₁ k, div_self hγ₁_pos.ne']
  have hsplit : dpcDualMatrixStep u Y₂ (dpcInnerOptVec u Y₁) k -
      (dpcInnerOptVec u Y₁ k / dpcInnerOptVal u Y₁) • Matrix.vecMulVec (u k) (star (u k)) =
      (dpcDualMatrixStep u Y₁ (dpcInnerOptVec u Y₁) k -
        (dpcInnerOptVec u Y₁ k / dpcInnerOptVal u Y₁) •
          Matrix.vecMulVec (u k) (star (u k))) +
        (Y₂ - Y₁) := by
    rw [dpcDualMatrixStep_def, dpcDualMatrixStep_def]; abel
  rw [hsplit]
  exact hpsd₁.add (Matrix.le_iff.mp hle)

end InnerMinimization

/-! ### 2. Singular-Direction Index Set `\mathcal{I}(Y)` (`\eqref{eq-dd}`) -/

section SingularDirections

/-- Singular-direction index set `\mathcal{I}(Y) = \{k \mid u_k \notin \mathcal{C}(Y)\}` of users
whose effective channel vector lies outside the column space of `Y`
(`document.tex`, lines 686, 1509). -/
def dpcSingularIndexSet {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) : Set (Fin K) :=
  {k | u k ∉ Set.range Y.mulVec}

/-- Definitional expansion of `dpcSingularIndexSet`. -/
theorem dpcSingularIndexSet_def {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) :
    dpcSingularIndexSet u Y = {k | u k ∉ Set.range Y.mulVec} := by
  rw [dpcSingularIndexSet]

/-- Membership criterion for `dpcSingularIndexSet`. -/
@[simp, grind =]
theorem mem_dpcSingularIndexSet_iff {r K : ℕ} {u : Fin K → Fin r → ℂ}
    {Y : Matrix (Fin r) (Fin r) ℂ} {k : Fin K} :
    k ∈ dpcSingularIndexSet u Y ↔ u k ∉ Set.range Y.mulVec := by
  rw [dpcSingularIndexSet_def]; rfl

/-- When `Y` is positive definite, `\mathcal{I}(Y)` is empty (`document.tex`, line 1509). -/
theorem dpcSingularIndexSet_eq_empty_of_posDef {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) :
    dpcSingularIndexSet u Y = ∅ := by
  have hdet : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).mp hY.isUnit
  refine Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ ?_
  rw [mem_dpcSingularIndexSet_iff] at hk
  exact hk ⟨Y⁻¹ *ᵥ u k, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Y hdet,
    Matrix.one_mulVec]⟩

private lemma exists_ker_dotProduct_ne_zero_of_notMem_range {r : ℕ}
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.IsHermitian) {v : Fin r → ℂ}
    (hv : v ∉ Set.range Y.mulVec) :
    ∃ z : Fin r → ℂ, Y *ᵥ z = 0 ∧ star v ⬝ᵥ z ≠ 0 := by
  let Q : Matrix (Fin r) (Fin r) ℂ := 1 - Y.hermitianRangeProj
  let z : Fin r → ℂ := Q *ᵥ v
  have hQ_herm : Q.IsHermitian :=
    Matrix.isHermitian_one.sub (Matrix.isHermitian_hermitianRangeProj Y)
  have hQ_idem : Q * Q = Q := by
    calc (1 - Y.hermitianRangeProj) * (1 - Y.hermitianRangeProj)
        = 1 - Y.hermitianRangeProj - Y.hermitianRangeProj +
            Y.hermitianRangeProj * Y.hermitianRangeProj := by noncomm_ring
      _ = 1 - Y.hermitianRangeProj - Y.hermitianRangeProj + Y.hermitianRangeProj := by
          rw [Matrix.hermitianRangeProj_mul_self]
      _ = 1 - Y.hermitianRangeProj := by abel
  have hYQ : Y * Q = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_hermitianRangeProj_eq hY, sub_self]
  refine ⟨z, by dsimp only [z]; rw [Matrix.mulVec_mulVec, hYQ, Matrix.zero_mulVec],
    fun hdot ↦ hv ?_⟩
  have hzz : star z ⬝ᵥ z = star v ⬝ᵥ z := by
    calc star z ⬝ᵥ z = (star v ᵥ* Qᴴ) ⬝ᵥ (Q *ᵥ v) := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (Qᴴ *ᵥ (Q *ᵥ v)) := (Matrix.dotProduct_mulVec (star v) Qᴴ (Q *ᵥ v)).symm
      _ = star v ⬝ᵥ ((Q * Q) *ᵥ v) := by rw [hQ_herm.eq, Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ z := by rw [hQ_idem]
  have hre0 : ∑ j : Fin r, ‖z j‖ ^ 2 = 0 := by
    have h1 : (star z ⬝ᵥ z).re = ∑ j : Fin r, ‖z j‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← h1, hzz, hdot, Complex.zero_re]
  have hz0 : z = 0 := by
    ext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hre0 j
      (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  have hv_eq : v = Y *ᵥ (Y.hermitianPseudoInverse *ᵥ v) := by
    have hsub : v - Y.hermitianRangeProj *ᵥ v = 0 := by
      simpa [z, Q, Matrix.sub_mulVec] using hz0
    calc v = Y.hermitianRangeProj *ᵥ v := sub_eq_zero.mp hsub
      _ = (Y * Y.hermitianPseudoInverse) *ᵥ v := by rw [Matrix.hermitianRangeProj_def]
      _ = Y *ᵥ (Y.hermitianPseudoInverse *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
  exact ⟨Y.hermitianPseudoInverse *ᵥ v, hv_eq.symm⟩

/-- First optimality condition in `\eqref{eq-dd}`: any dual-feasible vector `d ≥ 0` for the inner
problem `\eqref{eq-opty}` at a positive semidefinite `Y` satisfies `d k = 0` for every
`k ∈ dpcSingularIndexSet u Y`. -/
theorem dpcInnerFeasible_eq_zero_of_mem_dpcSingularIndexSet {r K : ℕ}
    (u : Fin K → Fin r → ℂ) {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) {d : Fin K → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hpsd : ∀ i : Fin K,
      (dpcDualMatrixStep u Y d i -
        (d i / γ) • Matrix.vecMulVec (u i) (star (u i))).PosSemidef)
    {k : Fin K} (hk : k ∈ dpcSingularIndexSet u Y) :
    d k = 0 := by
  have hind : ∀ m : ℕ, ∀ j : Fin K, (j : ℕ) < m → j ∈ dpcSingularIndexSet u Y → d j = 0 := by
    intro m; induction m with
    | zero => intro _ hj; omega
    | succ m ih =>
        intro j hj hmem
        rw [mem_dpcSingularIndexSet_iff] at hmem
        obtain ⟨z, hYz, hdot_ne⟩ :=
          exists_ker_dotProduct_ne_zero_of_notMem_range hY.isHermitian hmem
        have hstep_z : dpcDualMatrixStep u Y d j *ᵥ z = 0 := by
          rw [dpcDualMatrixStep_def, Matrix.add_mulVec, hYz, zero_add, Matrix.sum_mulVec]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hij : i < j := (Finset.mem_filter.mp hi).2
          by_cases hsing : i ∈ dpcSingularIndexSet u Y
          · rw [ih i (by omega) hsing, zero_smul, Matrix.zero_mulVec]
          · rw [mem_dpcSingularIndexSet_iff, not_not] at hsing
            obtain ⟨w, hw⟩ := hsing
            have hiz : star (u i) ⬝ᵥ z = 0 := by
              rw [← hw, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hY.isHermitian.eq, hYz,
                dotProduct_zero]
            rw [Matrix.smul_mulVec, mulVec_vecMulVec_self, hiz, zero_smul, smul_zero]
        have hnn := (hpsd j).re_dotProduct_nonneg z
        have hval : (star z ⬝ᵥ ((dpcDualMatrixStep u Y d j -
            (d j / γ) • Matrix.vecMulVec (u j) (star (u j))) *ᵥ z)).re =
            -(d j / γ) * ‖star (u j) ⬝ᵥ z‖ ^ 2 := by
          rw [Matrix.sub_mulVec, hstep_z, zero_sub, dotProduct_neg, Complex.neg_re,
            Matrix.smul_mulVec, mulVec_vecMulVec_self, dotProduct_smul, dotProduct_smul,
            Complex.real_smul, smul_eq_mul,
            show star z ⬝ᵥ u j = star (star (u j) ⬝ᵥ z) by simp [dotProduct, mul_comm],
            mul_comm (star (u j) ⬝ᵥ z), Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
            ← Complex.ofReal_mul, Complex.ofReal_re, neg_mul]
        rw [RCLike.re_to_complex, hval] at hnn
        have hsq_pos : 0 < ‖star (u j) ⬝ᵥ z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdot_ne)
        have hdiv_le : d j / γ ≤ 0 := by nlinarith
        exact (div_eq_zero_iff.mp (le_antisymm hdiv_le (div_nonneg (hd j) hγ.le))).resolve_right
          hγ.ne'
  exact hind K k k.isLt hk

end SingularDirections

/-! ### 3. Quasiconvexity for All `K` and Counterexample to Convexity at `K = 10` -/

section QuasiconvexityAndCounterexample

private lemma convex_posDef_selfAdjoint (r : ℕ) :
    Convex ℝ {X : selfAdjoint (Matrix (Fin r) (Fin r) ℂ) | X.1.PosDef} := by
  intro X₁ hX₁ X₂ hX₂ a b ha hb hab
  change (a • X₁.1 + b • X₂.1).PosDef
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hX₂
  · exact (hX₁.smul ha_pos).add_posSemidef (hX₂.posSemidef.smul hb)

private lemma inv_re_dotProduct_combo_le {r : ℕ} {M₁ M₂ M : Matrix (Fin r) (Fin r) ℂ}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef) (hM : M.PosDef) {u : Fin r → ℂ} (hu : u ≠ 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : a • M₁ + b • M₂ ≤ M) :
    a * ((star u ⬝ᵥ (M₁⁻¹ *ᵥ u)).re)⁻¹ + b * ((star u ⬝ᵥ (M₂⁻¹ *ᵥ u)).re)⁻¹ ≤
      ((star u ⬝ᵥ (M⁻¹ *ᵥ u)).re)⁻¹ := by
  let c₁ : ℝ := ((star u ⬝ᵥ (M₁⁻¹ *ᵥ u)).re)⁻¹
  let c₂ : ℝ := ((star u ⬝ᵥ (M₂⁻¹ *ᵥ u)).re)⁻¹
  have hq₁ : 0 < (star u ⬝ᵥ (M₁⁻¹ *ᵥ u)).re := hM₁.inv.re_dotProduct_pos hu
  have hq₂ : 0 < (star u ⬝ᵥ (M₂⁻¹ *ᵥ u)).re := hM₂.inv.re_dotProduct_pos hu
  have hqM : 0 < (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re := hM.inv.re_dotProduct_pos hu
  have hp₁ : (M₁ - c₁ • Matrix.vecMulVec u (star u)).PosSemidef := by
    rw [posDef_sub_rankOne_iff hM₁ hu, inv_mul_cancel₀ hq₁.ne']
  have hp₂ : (M₂ - c₂ • Matrix.vecMulVec u (star u)).PosSemidef := by
    rw [posDef_sub_rankOne_iff hM₂ hu, inv_mul_cancel₀ hq₂.ne']
  have hcomb : (M - (a * c₁ + b * c₂) • Matrix.vecMulVec u (star u)).PosSemidef := by
    have hsplit : M - (a * c₁ + b * c₂) • Matrix.vecMulVec u (star u) =
        a • (M₁ - c₁ • Matrix.vecMulVec u (star u)) +
          b • (M₂ - c₂ • Matrix.vecMulVec u (star u)) +
          (M - (a • M₁ + b • M₂)) := by
      rw [smul_sub, smul_sub, add_smul, smul_smul, smul_smul]; abel
    rw [hsplit]
    exact ((hp₁.smul ha).add (hp₂.smul hb)).add (Matrix.le_iff.mp hle)
  have hbound := (posDef_sub_rankOne_iff hM hu (a * c₁ + b * c₂)).mp hcomb
  calc a * ((star u ⬝ᵥ (M₁⁻¹ *ᵥ u)).re)⁻¹ + b * ((star u ⬝ᵥ (M₂⁻¹ *ᵥ u)).re)⁻¹
      = ((a * c₁ + b * c₂) * (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re) *
          ((star u ⬝ᵥ (M⁻¹ *ᵥ u)).re)⁻¹ := by
        dsimp only [c₁, c₂]; rw [mul_assoc, mul_inv_cancel₀ hqM.ne', mul_one]
    _ ≤ 1 * ((star u ⬝ᵥ (M⁻¹ *ᵥ u)).re)⁻¹ :=
        mul_le_mul_of_nonneg_right hbound (inv_nonneg.mpr hqM.le)
    _ = ((star u ⬝ᵥ (M⁻¹ *ᵥ u)).re)⁻¹ := one_mul _

/-- Concavity of `X ↦ dpcForwardParam u X.1 γ k` on the positive definite Hermitian cone when
`0 < γ` and `∀ k, u k ≠ 0`. -/
theorem concaveOn_dpcForwardParam_apply_posDef {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {γ : ℝ} (hγ : 0 < γ) (hu : ∀ k, u k ≠ 0) (k : Fin K) :
    ConcaveOn ℝ {X : selfAdjoint (Matrix (Fin r) (Fin r) ℂ) | X.1.PosDef}
      (fun X ↦ dpcForwardParam u X.1 γ k) := by
  have hind : ∀ m : ℕ, ∀ j : Fin K, (j : ℕ) < m →
      ConcaveOn ℝ {X : selfAdjoint (Matrix (Fin r) (Fin r) ℂ) | X.1.PosDef}
        (fun X ↦ dpcForwardParam u X.1 γ j) := by
    intro m; induction m with
    | zero => intro _ hj; omega
    | succ m ih =>
        intro j hj
        refine ⟨convex_posDef_selfAdjoint r, fun X₁ hX₁ X₂ hX₂ a b ha hb hab ↦ ?_⟩
        have hX : (a • X₁ + b • X₂).1.PosDef :=
          convex_posDef_selfAdjoint r hX₁ hX₂ ha hb hab
        have hM₁ := posDef_dpcDualMatrixStep u hX₁
          (fun i ↦ (dpcForwardParam_pos u hX₁ hγ hu i).le) j
        have hM₂ := posDef_dpcDualMatrixStep u hX₂
          (fun i ↦ (dpcForwardParam_pos u hX₂ hγ hu i).le) j
        have hM := posDef_dpcDualMatrixStep u hX
          (fun i ↦ (dpcForwardParam_pos u hX hγ hu i).le) j
        have hM_le :
            a • dpcDualMatrixStep u X₁.1 (dpcForwardParam u X₁.1 γ) j +
              b • dpcDualMatrixStep u X₂.1 (dpcForwardParam u X₂.1 γ) j ≤
              dpcDualMatrixStep u (a • X₁ + b • X₂).1
                (dpcForwardParam u (a • X₁ + b • X₂).1 γ) j := by
          have hlin :
              a • dpcDualMatrixStep u X₁.1 (dpcForwardParam u X₁.1 γ) j +
                b • dpcDualMatrixStep u X₂.1 (dpcForwardParam u X₂.1 γ) j =
                dpcDualMatrixStep u (a • X₁ + b • X₂).1
                  (fun i ↦ a * dpcForwardParam u X₁.1 γ i +
                    b * dpcForwardParam u X₂.1 γ i) j := by
            rw [dpcDualMatrixStep_def, dpcDualMatrixStep_def, dpcDualMatrixStep_def,
              smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
            have hcoe : (a • X₁ + b • X₂).1 = a • X₁.1 + b • X₂.1 := rfl
            rw [hcoe]
            calc (a • X₁.1 + ∑ i ∈ Finset.univ.filter (· < j),
                    a • dpcForwardParam u X₁.1 γ i • Matrix.vecMulVec (u i) (star (u i))) +
                  (b • X₂.1 + ∑ i ∈ Finset.univ.filter (· < j),
                    b • dpcForwardParam u X₂.1 γ i • Matrix.vecMulVec (u i) (star (u i)))
                = (a • X₁.1 + b • X₂.1) + ∑ i ∈ Finset.univ.filter (· < j),
                    (a • dpcForwardParam u X₁.1 γ i • Matrix.vecMulVec (u i) (star (u i)) +
                      b • dpcForwardParam u X₂.1 γ i • Matrix.vecMulVec (u i) (star (u i))) := by
                    rw [Finset.sum_add_distrib]; abel
              _ = _ := by
                    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [smul_smul, smul_smul, ← add_smul]
          rw [hlin]
          exact loewner_le_dpcDualMatrixStep u _ fun i hij ↦
            (ih i (by omega)).2 hX₁ hX₂ ha hb hab
        have hmul := mul_le_mul_of_nonneg_left
          (inv_re_dotProduct_combo_le hM₁ hM₂ hM (hu j) ha hb hM_le) hγ.le
        dsimp only [smul_eq_mul]
        rw [dpcForwardParam_eq, dpcForwardParam_eq, dpcForwardParam_eq,
          div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        linarith
  exact hind K k k.isLt

/-- Concavity of `X ↦ ∑ k, dpcForwardParam u X.1 γ k` on the positive definite Hermitian cone
when `0 < γ` and `∀ k, u k ≠ 0`. -/
theorem concaveOn_sum_dpcForwardParam_posDef {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {γ : ℝ} (hγ : 0 < γ) (hu : ∀ k, u k ≠ 0) :
    ConcaveOn ℝ {X : selfAdjoint (Matrix (Fin r) (Fin r) ℂ) | X.1.PosDef}
      (fun X ↦ ∑ k : Fin K, dpcForwardParam u X.1 γ k) := by
  refine ⟨convex_posDef_selfAdjoint r, fun X₁ hX₁ X₂ hX₂ a b ha hb hab ↦ ?_⟩
  dsimp only [smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦
    (concaveOn_dpcForwardParam_apply_posDef u hγ hu k).2 hX₁ hX₂ ha hb hab

/-- Quasiconvexity of `X ↦ dpcInnerOptVal u X.1` on the positive definite Hermitian cone for all
`K > 0` and nonzero channel vectors `u` (`document.tex`, Section 4.2.3). -/
theorem quasiconvexOn_dpcInnerOptVal_posDef {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    (hu : ∀ k, u k ≠ 0) :
    QuasiconvexOn ℝ {X : selfAdjoint (Matrix (Fin r) (Fin r) ℂ) | X.1.PosDef}
      (fun X ↦ dpcInnerOptVal u X.1) := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_posDef_selfAdjoint r, fun X₁ hX₁ X₂ hX₂ a b ha hb hab ↦ ?_⟩
  let β : ℝ := max (dpcInnerOptVal u X₁.1) (dpcInnerOptVal u X₂.1)
  have hγ₁_pos : 0 < dpcInnerOptVal u X₁.1 := dpcInnerOptVal_pos hK u hX₁ hu
  have hγ₂_pos : 0 < dpcInnerOptVal u X₂.1 := dpcInnerOptVal_pos hK u hX₂ hu
  have hβ_pos : 0 < β := hγ₁_pos.trans_le (le_max_left _ _)
  have hf₁ : 1 ≤ ∑ k : Fin K, dpcForwardParam u X₁.1 β k := by
    rw [← sum_dpcInnerOptVec_eq_one hK u hX₁ hu, dpcInnerOptVec_def]
    exact (strictMonoOn_sum_dpcForwardParam hK u hX₁ hu).monotoneOn hγ₁_pos hβ_pos
      (le_max_left _ _)
  have hf₂ : 1 ≤ ∑ k : Fin K, dpcForwardParam u X₂.1 β k := by
    rw [← sum_dpcInnerOptVec_eq_one hK u hX₂ hu, dpcInnerOptVec_def]
    exact (strictMonoOn_sum_dpcForwardParam hK u hX₂ hu).monotoneOn hγ₂_pos hβ_pos
      (le_max_right _ _)
  have hX : (a • X₁ + b • X₂).1.PosDef := convex_posDef_selfAdjoint r hX₁ hX₂ ha hb hab
  have hconc := (concaveOn_sum_dpcForwardParam_posDef u hβ_pos hu).2 hX₁ hX₂ ha hb hab
  dsimp only [smul_eq_mul] at hconc
  have hfX : 1 ≤ ∑ k : Fin K, dpcForwardParam u (a • X₁ + b • X₂).1 β k := by nlinarith
  by_contra hgt; push Not at hgt
  have hγX_pos : 0 < dpcInnerOptVal u (a • X₁ + b • X₂).1 := dpcInnerOptVal_pos hK u hX hu
  have hstrict := strictMonoOn_sum_dpcForwardParam hK u hX hu hβ_pos hγX_pos hgt
  change ∑ k : Fin K, dpcForwardParam u (a • X₁ + b • X₂).1 β k <
    ∑ k : Fin K, dpcForwardParam u (a • X₁ + b • X₂).1
      (dpcInnerOptVal u (a • X₁ + b • X₂).1) k at hstrict
  rw [← dpcInnerOptVec_def, sum_dpcInnerOptVec_eq_one hK u hX hu] at hstrict; linarith

/-- For a single user (`K = 1`), `X ↦ dpcInnerOptVal u X.1` equals `(u_0ᴴ X⁻¹ u_0).re` and is
genuinely convex on the positive definite Hermitian cone. -/
theorem convexOn_dpcInnerOptVal_posDef_fin_one {r : ℕ} (u : Fin 1 → Fin r → ℂ)
    (hu : ∀ k, u k ≠ 0) :
    ConvexOn ℝ {X : selfAdjoint (Matrix (Fin r) (Fin r) ℂ) | X.1.PosDef}
      (fun X ↦ dpcInnerOptVal u X.1) := by
  have hval : ∀ {Y : Matrix (Fin r) (Fin r) ℂ}, Y.PosDef →
      dpcInnerOptVal u Y = (star (u 0) ⬝ᵥ (Y⁻¹ *ᵥ u 0)).re := by
    intro Y hY
    refine ((dpcInnerOpt_unique (by decide) u hY hu (d := fun _ ↦ 1)
      (by simp) (fun _ ↦ one_pos) fun k ↦ ?_).2).symm
    rw [Subsingleton.elim k 0]
    have hstep : dpcDualMatrixStep u Y (fun _ ↦ 1) 0 = Y := by
      rw [dpcDualMatrixStep_def]
      have hemp : (Finset.univ.filter (· < (0 : Fin 1))) = ∅ := by
        ext i; rw [Subsingleton.elim i 0]; simp
      rw [hemp, Finset.sum_empty, add_zero]
    rw [hstep, one_mul]
  refine ⟨convex_posDef_selfAdjoint r, fun X₁ hX₁ X₂ hX₂ a b ha hb hab ↦ ?_⟩
  have hX : (a • X₁ + b • X₂).1.PosDef := convex_posDef_selfAdjoint r hX₁ hX₂ ha hb hab
  dsimp only [smul_eq_mul]; rw [hval hX, hval hX₁, hval hX₂]
  have ha_eq : a = 1 - b := by linarith
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hcoe : (a • X₁ + b • X₂).1 = (1 - b) • X₁.1 + b • X₂.1 := by
    change a • X₁.1 + b • X₂.1 = (1 - b) • X₁.1 + b • X₂.1; rw [ha_eq]
  rw [hcoe, ha_eq]
  have hnn := (Matrix.le_iff.mp (hX₁.inv_one_sub_smul_add_smul_le hX₂ hb_mem)).re_dotProduct_nonneg
    (u 0)
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, RCLike.re_to_complex,
    Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hnn
  linarith

private lemma ext_fin_two {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private def ceU (k : Fin 10) : Fin 2 → ℂ :=
  if k = 0 then ![2 + Complex.I, 0]
  else if k = 1 then ![0, 1000000]
  else if k = 9 then ![32805, 0]
  else ![1000000, 0]

private def ceFwdVec (y₀ y₁ γ : ℝ) (k : Fin 10) : ℝ :=
  if (k : ℕ) = 0 then γ * y₀ / 5
  else if (k : ℕ) = 1 then γ * y₁ / 1000000 ^ 2
  else if (k : ℕ) = 9 then γ * y₀ * (1 + γ) ^ 8 / 32805 ^ 2
  else γ * y₀ * (1 + γ) ^ ((k : ℕ) - 1) / 1000000 ^ 2

private lemma ceU_ne_zero (k : Fin 10) : ceU k ≠ 0 := by
  intro h
  by_cases hk0 : k = 0
  · subst hk0; simpa [ceU, Complex.ext_iff] using congrFun h 0
  · by_cases hk1 : k = 1
    · subst hk1; simpa [ceU] using congrFun h 1
    · by_cases hk9 : k = 9
      · subst hk9; simpa [ceU] using congrFun h 0
      · simpa [ceU, hk0, hk1, hk9] using congrFun h 0

private lemma vecMulVec_ceU_eq (k : Fin 10) :
    Matrix.vecMulVec (ceU k) (star (ceU k)) =
      if (k : ℕ) = 0 then Matrix.diagonal ![(5 : ℂ), 0]
      else if (k : ℕ) = 1 then Matrix.diagonal ![0, (1000000 ^ 2 : ℂ)]
      else if (k : ℕ) = 9 then Matrix.diagonal ![(32805 ^ 2 : ℂ), 0]
      else Matrix.diagonal ![(1000000 ^ 2 : ℂ), 0] := by
  by_cases hk0 : (k : ℕ) = 0
  · have hk : k = 0 := Fin.ext hk0; subst hk
    refine ext_fin_two ?_ (by simp [ceU]) (by simp [ceU]) (by simp [ceU])
    change (2 + Complex.I) * star (2 + Complex.I) = 5
    rw [Complex.star_def, Complex.ext_iff]; norm_num
  · by_cases hk1 : (k : ℕ) = 1
    · have hk : k = 1 := Fin.ext hk1; subst hk
      refine ext_fin_two (by simp [ceU]) (by simp [ceU]) (by simp [ceU]) ?_
      change (1000000 : ℂ) * star (1000000 : ℂ) = 1000000 ^ 2; norm_num
    · by_cases hk9 : (k : ℕ) = 9
      · have hk : k = 9 := Fin.ext hk9; subst hk
        refine ext_fin_two ?_ (by simp [ceU]) (by simp [ceU]) (by simp [ceU])
        change (32805 : ℂ) * star (32805 : ℂ) = 32805 ^ 2; norm_num
      · have hce : ceU k = ![1000000, 0] := by
          rw [ceU, ite_eq_right (fun h ↦ hk0 (congrArg Fin.val h)),
            ite_eq_right (fun h ↦ hk1 (congrArg Fin.val h)),
            ite_eq_right (fun h ↦ hk9 (congrArg Fin.val h))]
        simp only [hk0, hk1, hk9, ↓reduceIte, hce]
        refine ext_fin_two ?_ (by simp) (by simp) (by simp)
        change (1000000 : ℂ) * star (1000000 : ℂ) = 1000000 ^ 2; norm_num

private lemma dpcDualMatrixStep_ceFwdVec (y₀ y₁ γ : ℝ) (k : Fin 10) :
    dpcDualMatrixStep ceU (Matrix.diagonal ![(y₀ : ℂ), (y₁ : ℂ)]) (ceFwdVec y₀ y₁ γ) k =
      if (k : ℕ) = 0 then Matrix.diagonal ![(y₀ : ℂ), (y₁ : ℂ)]
      else if (k : ℕ) = 1 then Matrix.diagonal ![(y₀ * (1 + γ) : ℂ), (y₁ : ℂ)]
      else Matrix.diagonal
        ![((y₀ * (1 + γ) ^ ((k : ℕ) - 1) : ℝ) : ℂ), ((y₁ * (1 + γ) : ℝ) : ℂ)] := by
  have hind : ∀ m : ℕ, (hm : m < 10) →
      dpcDualMatrixStep ceU (Matrix.diagonal ![(y₀ : ℂ), (y₁ : ℂ)])
          (ceFwdVec y₀ y₁ γ) ⟨m, hm⟩ =
        if m = 0 then Matrix.diagonal ![(y₀ : ℂ), (y₁ : ℂ)]
        else if m = 1 then Matrix.diagonal ![(y₀ * (1 + γ) : ℂ), (y₁ : ℂ)]
        else Matrix.diagonal
          ![((y₀ * (1 + γ) ^ (m - 1) : ℝ) : ℂ), ((y₁ * (1 + γ) : ℝ) : ℂ)] := by
    intro m; induction m with
    | zero =>
        intro hm; rw [dpcDualMatrixStep_def]
        have hemp : (Finset.univ.filter (· < (⟨0, hm⟩ : Fin 10))) = ∅ := by ext i; simp
        rw [hemp]; simp
    | succ m ih =>
        intro hm; have hm' : m < 10 := by omega
        have hfilt : (Finset.univ.filter (· < (⟨m + 1, hm⟩ : Fin 10))) =
            insert (⟨m, hm'⟩ : Fin 10) (Finset.univ.filter (· < (⟨m, hm'⟩ : Fin 10))) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.lt_def, Fin.ext_iff]; omega
        have hstep : dpcDualMatrixStep ceU (Matrix.diagonal ![(y₀ : ℂ), (y₁ : ℂ)])
              (ceFwdVec y₀ y₁ γ) ⟨m + 1, hm⟩ =
            dpcDualMatrixStep ceU (Matrix.diagonal ![(y₀ : ℂ), (y₁ : ℂ)])
              (ceFwdVec y₀ y₁ γ) ⟨m, hm'⟩ +
              ceFwdVec y₀ y₁ γ ⟨m, hm'⟩ •
                Matrix.vecMulVec (ceU ⟨m, hm'⟩) (star (ceU ⟨m, hm'⟩)) := by
          rw [dpcDualMatrixStep_def, dpcDualMatrixStep_def, hfilt, Finset.sum_insert (by simp)]
          abel
        rw [hstep, ih hm', vecMulVec_ceU_eq ⟨m, hm'⟩]
        by_cases hm0 : m = 0
        · subst hm0
          have hc : ceFwdVec y₀ y₁ γ ⟨0, hm'⟩ = γ * y₀ / 5 := by simp [ceFwdVec]
          rw [hc]; simp only [↓reduceIte]
          refine ext_fin_two ?_ (by simp) (by simp) (by simp)
          change (y₀ : ℂ) + ((γ * y₀ / 5 : ℝ) : ℂ) * 5 = (y₀ : ℂ) * (1 + (γ : ℂ))
          push_cast; ring
        · by_cases hm1 : m = 1
          · subst hm1
            have hc : ceFwdVec y₀ y₁ γ ⟨1, hm'⟩ = γ * y₁ / 1000000 ^ 2 := by simp [ceFwdVec]
            rw [hc]
            simp only [one_ne_zero, ↓reduceIte, show (1 + 1 : ℕ) ≠ 0 by decide,
              show (1 + 1 : ℕ) ≠ 1 by decide, Nat.add_sub_cancel, pow_one]
            refine ext_fin_two ?_ (by simp) (by simp) ?_
            · change (y₀ : ℂ) * (1 + (γ : ℂ)) + ((γ * y₁ / 1000000 ^ 2 : ℝ) : ℂ) * 0 =
                ((y₀ * (1 + γ) : ℝ) : ℂ)
              push_cast; ring
            · change (y₁ : ℂ) + ((γ * y₁ / 1000000 ^ 2 : ℝ) : ℂ) * 1000000 ^ 2 =
                ((y₁ * (1 + γ) : ℝ) : ℂ)
              push_cast; ring
          · have hm9 : m ≠ 9 := by omega
            have hpow : m - 1 + 1 = m := by omega
            have hc : ceFwdVec y₀ y₁ γ ⟨m, hm'⟩ = γ * y₀ * (1 + γ) ^ (m - 1) / 1000000 ^ 2 := by
              simp [ceFwdVec, hm0, hm1, hm9]
            rw [hc]
            simp only [Nat.succ_ne_zero, hm0, hm1, hm9, ↓reduceIte,
              show m + 1 ≠ 1 by omega, Nat.add_sub_cancel]
            refine ext_fin_two ?_ (by simp) (by simp) (by simp)
            change ((y₀ * (1 + γ) ^ (m - 1) : ℝ) : ℂ) +
              ((γ * y₀ * (1 + γ) ^ (m - 1) / 1000000 ^ 2 : ℝ) : ℂ) * 1000000 ^ 2 =
              ((y₀ * (1 + γ) ^ m : ℝ) : ℂ)
            push_cast
            calc (y₀ : ℂ) * (1 + (γ : ℂ)) ^ (m - 1) +
                  (γ : ℂ) * (y₀ : ℂ) * (1 + (γ : ℂ)) ^ (m - 1) / (1000000 : ℂ) ^ 2 *
                    (1000000 : ℂ) ^ 2
                = (y₀ : ℂ) * ((1 + (γ : ℂ)) ^ (m - 1) * (1 + (γ : ℂ))) := by ring
              _ = (y₀ : ℂ) * (1 + (γ : ℂ)) ^ m := by rw [← pow_succ, hpow]
  exact hind k.1 k.2

private lemma dpcForwardParam_ceU_eq {y₀ y₁ γ : ℝ} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) (hγ : 0 < γ) :
    dpcForwardParam ceU (Matrix.diagonal ![(y₀ : ℂ), (y₁ : ℂ)]) γ = ceFwdVec y₀ y₁ γ := by
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(y₀ : ℂ), (y₁ : ℂ)]
  have h1γ : 0 < 1 + γ := by linarith
  have hdiag_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      (Matrix.diagonal ![(a : ℂ), (b : ℂ)])⁻¹ =
        Matrix.diagonal ![((a⁻¹ : ℝ) : ℂ), ((b⁻¹ : ℝ) : ℂ)] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;>
      simp [Complex.ofReal_ne_zero.mpr ha.ne', Complex.ofReal_ne_zero.mpr hb.ne']
  have hquad0 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (c : ℂ) :
      (star ![c, (0 : ℂ)] ⬝ᵥ
        ((Matrix.diagonal ![(a : ℂ), (b : ℂ)])⁻¹ *ᵥ ![c, (0 : ℂ)])).re = ‖c‖ ^ 2 * a⁻¹ := by
    rw [hdiag_inv a b ha hb]
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.star_apply, star_zero, mul_zero, add_zero]
    rw [show star c * (((a⁻¹ : ℝ) : ℂ) * c) = ((a⁻¹ : ℝ) : ℂ) * (star c * c) by ring,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_comm]
  have hquad1 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (c : ℂ) :
      (star ![(0 : ℂ), c] ⬝ᵥ
        ((Matrix.diagonal ![(a : ℂ), (b : ℂ)])⁻¹ *ᵥ ![(0 : ℂ), c])).re = ‖c‖ ^ 2 * b⁻¹ := by
    rw [hdiag_inv a b ha hb]
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.star_apply, star_zero, mul_zero, zero_add]
    rw [show star c * (((b⁻¹ : ℝ) : ℂ) * c) = ((b⁻¹ : ℝ) : ℂ) * (star c * c) by ring,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_comm]
  have hrec (k : Fin 10) :
      ceFwdVec y₀ y₁ γ k =
        γ / (star (ceU k) ⬝ᵥ
          ((dpcDualMatrixStep ceU Y (ceFwdVec y₀ y₁ γ) k)⁻¹ *ᵥ ceU k)).re := by
    rw [dpcDualMatrixStep_ceFwdVec y₀ y₁ γ k]
    by_cases hk0 : (k : ℕ) = 0
    · have hk : k = 0 := Fin.ext hk0; subst hk
      have hnorm : ‖(2 : ℂ) + Complex.I‖ ^ 2 = 5 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
      simp only [ceFwdVec, ceU, Fin.val_zero, ↓reduceIte]
      rw [hquad0 y₀ y₁ hy₀ hy₁, hnorm]; field_simp [hy₀.ne']
    · by_cases hk1 : (k : ℕ) = 1
      · have hk : k = 1 := Fin.ext hk1; subst hk
        simp only [ceFwdVec, ceU, show ((1 : Fin 10) : ℕ) = 1 from rfl, one_ne_zero,
          ↓reduceIte, show (1 : Fin 10) ≠ 0 by decide]
        rw [show ((y₀ : ℂ) * (1 + (γ : ℂ))) = ((y₀ * (1 + γ) : ℝ) : ℂ) by push_cast; rfl,
          hquad1 (y₀ * (1 + γ)) y₁ (mul_pos hy₀ h1γ) hy₁, show ‖(1000000 : ℂ)‖ ^ 2 = 1000000 ^ 2 by
            norm_num]
        field_simp [hy₁.ne']
      · have hp_pos : 0 < (1 + γ) ^ ((k : ℕ) - 1) := pow_pos h1γ _
        have hstep_pos : 0 < y₀ * (1 + γ) ^ ((k : ℕ) - 1) := mul_pos hy₀ hp_pos
        by_cases hk9 : (k : ℕ) = 9
        · have hk : k = 9 := Fin.ext hk9; subst hk
          simp only [ceFwdVec, ceU, show ((9 : Fin 10) : ℕ) = 9 from rfl, ↓reduceIte,
            show (9 : ℕ) ≠ 0 by decide, show (9 : ℕ) ≠ 1 by decide,
            show (9 : Fin 10) ≠ 0 by decide, show (9 : Fin 10) ≠ 1 by decide]
          rw [hquad0 (y₀ * (1 + γ) ^ (9 - 1)) (y₁ * (1 + γ)) hstep_pos (mul_pos hy₁ h1γ),
            show ‖(32805 : ℂ)‖ ^ 2 = 32805 ^ 2 by norm_num, show (9 - 1 : ℕ) = 8 from rfl]
          field_simp [hy₀.ne', (pow_pos h1γ 8).ne']
        · have hne : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 9 := ⟨fun h ↦ hk0 (congrArg Fin.val h),
            fun h ↦ hk1 (congrArg Fin.val h), fun h ↦ hk9 (congrArg Fin.val h)⟩
          simp only [ceFwdVec, ceU, hk0, hk1, hk9, hne.1, hne.2.1, hne.2.2, ↓reduceIte]
          rw [hquad0 (y₀ * (1 + γ) ^ ((k : ℕ) - 1)) (y₁ * (1 + γ)) hstep_pos (mul_pos hy₁ h1γ),
            show ‖(1000000 : ℂ)‖ ^ 2 = 1000000 ^ 2 by norm_num]
          field_simp [hy₀.ne', hp_pos.ne']
  have hind : ∀ m : ℕ, ∀ j : Fin 10, (j : ℕ) < m →
      dpcForwardParam ceU Y γ j = ceFwdVec y₀ y₁ γ j := by
    intro m; induction m with
    | zero => intro _ hj; omega
    | succ m ih =>
        intro j hj
        have hstep : dpcDualMatrixStep ceU Y (dpcForwardParam ceU Y γ) j =
            dpcDualMatrixStep ceU Y (ceFwdVec y₀ y₁ γ) j := by
          rw [dpcDualMatrixStep_def, dpcDualMatrixStep_def]
          congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [ih i (by have := (Finset.mem_filter.mp hi).2; omega)]
        rw [dpcForwardParam_eq, hstep, ← hrec j]
  ext j; exact hind 10 j j.isLt

private lemma sum_ceFwdVec_eq (y₀ y₁ γ : ℝ) :
    ∑ k : Fin 10, ceFwdVec y₀ y₁ γ k =
      γ * y₀ / 5 + γ * y₁ / 1000000 ^ 2 +
        γ * y₀ * ((1 + γ) ^ 1 + (1 + γ) ^ 2 + (1 + γ) ^ 3 + (1 + γ) ^ 4 +
          (1 + γ) ^ 5 + (1 + γ) ^ 6 + (1 + γ) ^ 7) / 1000000 ^ 2 +
        γ * y₀ * (1 + γ) ^ 8 / 32805 ^ 2 := by
  have hfun : ∑ k : Fin 10, ceFwdVec y₀ y₁ γ k =
      ∑ m ∈ Finset.range 10,
        (if m = 0 then γ * y₀ / 5
        else if m = 1 then γ * y₁ / 1000000 ^ 2
        else if m = 9 then γ * y₀ * (1 + γ) ^ 8 / 32805 ^ 2
        else γ * y₀ * (1 + γ) ^ (m - 1) / 1000000 ^ 2) := by
    rw [← Fin.sum_univ_eq_sum_range]; rfl
  rw [hfun]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring

/-- Counterexample to literal convexity of `Y ↦ dpcInnerOptVal u Y` on `{Y ∈ omega2 2 | Y.PosDef}`
(`arXiv:2109.00779v1`, Section 4.2.3, line 734): for `K = 10` and `r = 2`, there exist nonzero
effective channel vectors `u : Fin 10 → Fin 2 → ℂ` with positive definite Gram matrix and strictly
feasible matrices `Y₁, Y₂ ∈ omega2 2` (`Y₁.PosDef`, `Y₂.PosDef`) such that `dpcInnerOptVal u`
strictly violates midpoint convexity at `(1 / 2 : ℝ) • Y₁ + (1 / 2 : ℝ) • Y₂`. -/
theorem erratum_sec4_gamma_o_not_convex_counterexample :
    ∃ (u : Fin 10 → Fin 2 → ℂ) (Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ k, u k ≠ 0) ∧
      (∑ k : Fin 10, Matrix.vecMulVec (u k) (star (u k))).PosDef ∧
      Y₁ ∈ omega2 2 ∧ Y₁.PosDef ∧
      Y₂ ∈ omega2 2 ∧ Y₂.PosDef ∧
      (1 / 2 : ℝ) * dpcInnerOptVal u Y₁ + (1 / 2 : ℝ) * dpcInnerOptVal u Y₂ <
        dpcInnerOptVal u ((1 / 2 : ℝ) • Y₁ + (1 / 2 : ℝ) • Y₂) ∧
      ¬ ConvexOn ℝ
        {X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) | X.1 ∈ omega2 2 ∧ X.1.PosDef}
        (fun X ↦ dpcInnerOptVal u X.1) := by
  let Y₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![((5 / 12 : ℝ) : ℂ), ((7 / 12 : ℝ) : ℂ)]
  let Y₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![((5 / 8 : ℝ) : ℂ), ((3 / 8 : ℝ) : ℂ)]
  let Ym : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![((25 / 48 : ℝ) : ℂ), ((23 / 48 : ℝ) : ℂ)]
  have hY₁_pd : Y₁.PosDef := Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i <;> exact Complex.pos_iff.mpr ⟨by norm_num, by simp⟩
  have hY₂_pd : Y₂.PosDef := Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i <;> exact Complex.pos_iff.mpr ⟨by norm_num, by simp⟩
  have hYm_pd : Ym.PosDef := Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i <;> exact Complex.pos_iff.mpr ⟨by norm_num, by simp⟩
  have hY₁_mem : Y₁ ∈ omega2 2 := mem_omega2_iff.mpr ⟨hY₁_pd.posSemidef, by
    simp only [Y₁, Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num⟩
  have hY₂_mem : Y₂ ∈ omega2 2 := mem_omega2_iff.mpr ⟨hY₂_pd.posSemidef, by
    simp only [Y₂, Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num⟩
  have hYm_eq : (1 / 2 : ℝ) • Y₁ + (1 / 2 : ℝ) • Y₂ = Ym := by
    refine ext_fin_two
      (by change ((1 / 2 : ℝ) : ℂ) * ((5 / 12 : ℝ) : ℂ) +
            ((1 / 2 : ℝ) : ℂ) * ((5 / 8 : ℝ) : ℂ) = ((25 / 48 : ℝ) : ℂ); norm_num)
      (by simp [Y₁, Y₂, Ym]) (by simp [Y₁, Y₂, Ym])
      (by change ((1 / 2 : ℝ) : ℂ) * ((7 / 12 : ℝ) : ℂ) +
            ((1 / 2 : ℝ) : ℂ) * ((3 / 8 : ℝ) : ℂ) = ((23 / 48 : ℝ) : ℂ); norm_num)
  have hgram_pd : (∑ k : Fin 10, Matrix.vecMulVec (ceU k) (star (ceU k))).PosDef := by
    have h0 : Matrix.vecMulVec (ceU 0) (star (ceU 0)) = Matrix.diagonal ![(5 : ℂ), 0] := by
      simpa using vecMulVec_ceU_eq 0
    have h1 : Matrix.vecMulVec (ceU 1) (star (ceU 1)) =
        Matrix.diagonal ![0, (1000000 ^ 2 : ℂ)] := by
      simpa using vecMulVec_ceU_eq 1
    have h01 : (Matrix.vecMulVec (ceU 0) (star (ceU 0)) +
        Matrix.vecMulVec (ceU 1) (star (ceU 1))).PosDef := by
      rw [show Matrix.vecMulVec (ceU 0) (star (ceU 0)) + Matrix.vecMulVec (ceU 1) (star (ceU 1)) =
          Matrix.diagonal ![(5 : ℂ), (1000000 ^ 2 : ℂ)] by
        rw [h0, h1]; exact ext_fin_two (by simp) (by simp) (by simp) (by simp)]
      exact Matrix.PosDef.diagonal fun i ↦ by
        fin_cases i <;> exact Complex.pos_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 10)),
      ← Finset.add_sum_erase (Finset.univ.erase 0) _
        (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (1 : Fin 10)⟩), ← add_assoc]
    exact h01.add_posSemidef (Finset.sum_induction _ Matrix.PosSemidef
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
      fun k _ ↦ posSemidef_vecMulVec_self (ceU k))
  have hs₁ : 1 < ∑ k : Fin 10, dpcForwardParam ceU Y₁ (8733 / 1000) k := by
    rw [dpcForwardParam_ceU_eq (by norm_num) (by norm_num) (by norm_num), sum_ceFwdVec_eq]; norm_num
  have hs₂ : 1 < ∑ k : Fin 10, dpcForwardParam ceU Y₂ (7265 / 1000) k := by
    rw [dpcForwardParam_ceU_eq (by norm_num) (by norm_num) (by norm_num), sum_ceFwdVec_eq]; norm_num
  have hsm : ∑ k : Fin 10, dpcForwardParam ceU Ym (7999 / 1000) k < 1 := by
    rw [dpcForwardParam_ceU_eq (by norm_num) (by norm_num) (by norm_num), sum_ceFwdVec_eq]; norm_num
  have hlt_of_gt {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y.PosDef) {γ : ℝ} (hγ : 0 < γ)
      (hs : 1 < ∑ k : Fin 10, dpcForwardParam ceU Y γ k) : dpcInnerOptVal ceU Y < γ := by
    by_contra hle; push Not at hle
    have hmono := (strictMonoOn_sum_dpcForwardParam (by decide) ceU hY ceU_ne_zero).monotoneOn hγ
      (dpcInnerOptVal_pos (by decide) ceU hY ceU_ne_zero) hle
    change ∑ k : Fin 10, dpcForwardParam ceU Y γ k ≤
      ∑ k : Fin 10, dpcForwardParam ceU Y (dpcInnerOptVal ceU Y) k at hmono
    rw [← dpcInnerOptVec_def, sum_dpcInnerOptVec_eq_one (by decide) ceU hY ceU_ne_zero] at hmono
    linarith
  have hlt₁ : dpcInnerOptVal ceU Y₁ < 8733 / 1000 := hlt_of_gt hY₁_pd (by norm_num) hs₁
  have hlt₂ : dpcInnerOptVal ceU Y₂ < 7265 / 1000 := hlt_of_gt hY₂_pd (by norm_num) hs₂
  have hgtm : 7999 / 1000 < dpcInnerOptVal ceU Ym := by
    by_contra hle; push Not at hle
    have hmono := (strictMonoOn_sum_dpcForwardParam (by decide) ceU hYm_pd ceU_ne_zero).monotoneOn
      (dpcInnerOptVal_pos (by decide) ceU hYm_pd ceU_ne_zero) (by norm_num : (0 : ℝ) < 7999 / 1000)
      hle
    change ∑ k : Fin 10, dpcForwardParam ceU Ym (dpcInnerOptVal ceU Ym) k ≤
      ∑ k : Fin 10, dpcForwardParam ceU Ym (7999 / 1000) k at hmono
    rw [← dpcInnerOptVec_def,
      sum_dpcInnerOptVec_eq_one (by decide) ceU hYm_pd ceU_ne_zero] at hmono; linarith
  have hjensen : (1 / 2 : ℝ) * dpcInnerOptVal ceU Y₁ + (1 / 2 : ℝ) * dpcInnerOptVal ceU Y₂ <
      dpcInnerOptVal ceU ((1 / 2 : ℝ) • Y₁ + (1 / 2 : ℝ) • Y₂) := by
    rw [hYm_eq]; linarith
  refine ⟨ceU, Y₁, Y₂, ceU_ne_zero, hgram_pd, hY₁_mem, hY₁_pd, hY₂_mem, hY₂_pd, hjensen, ?_⟩
  intro hconv
  let X₁ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := ⟨Y₁, hY₁_pd.isHermitian.eq⟩
  let X₂ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := ⟨Y₂, hY₂_pd.isHermitian.eq⟩
  have hle := hconv.2 (x := X₁) ⟨hY₁_mem, hY₁_pd⟩ (y := X₂) ⟨hY₂_mem, hY₂_pd⟩
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  dsimp only [smul_eq_mul] at hle
  change dpcInnerOptVal ceU ((1 / 2 : ℝ) • Y₁ + (1 / 2 : ℝ) • Y₂) ≤
    (1 / 2 : ℝ) * dpcInnerOptVal ceU Y₁ + (1 / 2 : ℝ) * dpcInnerOptVal ceU Y₂ at hle
  linarith

end QuasiconvexityAndCounterexample

end Papers.arxiv_2109_00779

end
