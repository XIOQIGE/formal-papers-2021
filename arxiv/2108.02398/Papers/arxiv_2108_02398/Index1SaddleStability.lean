module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Pandey, Shibabrat Naik, Srihari
   Keshavamurthy, "Influence of low frequency modes on dynamical concertedness in double proton
   transfer dynamics", arXiv:2108.02398 (v1), https://arxiv.org/abs/2108.02398, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106326. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2108_02398.LinearStability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Calculus.Morse.Index
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potential Hessian, Index-1 Saddle Stability, and Canonical Morse Index Classification

This module formalizes the $3 \times 3$ potential Hessian `hessianV`, the exact block-matrix
characteristic polynomial relation `(jacobian3D p z).charpoly = ∏ i, (X^2 + μ_i)` in terms of
its real eigenvalues `μ_0 ≥ μ_1 ≥ μ_2`, the `S-C-C` linear stability and complex spectrum of all
four index-1 saddles, benchmark Hessian checks, and the canonical `TauCeti.morseIndex`
classification across all nine equilibria of the 3-DOF double proton transfer potential.

## Main declarations

- `hessianV`, `hessianV_def`, `hessianV_apply`, `hessianV_isHermitian`: symmetric $3 \times 3$
  Hessian matrix of `potential3D`.
- `charpoly_jacobian3D_eq_eval_hessianV`, `charpoly_jacobian3D_eq_prod_eigenvalues`: reduction of
  the $6 \times 6$ Jacobian characteristic polynomial to `hessianV` and its eigenvalues.
- `hessianV_index1Saddle_eigenvalues`, `index1Saddle_scc_stability`,
  `benchmark_index1Saddle_hessian_det_neg`: `S-C-C` stability and spectral characterization of the
  four index-1 saddles.
- `potential3DEuclid`, `eqConfig`, `hessianQuadraticForm_potential3DEuclid_apply`,
  `hessianQuadraticForm_potential3DEuclid_equivalent`: connection between
  `TauCeti.hessianQuadraticForm` and `hessianV`.
- `morseIndex_potential3DEuclid_index2Saddle`, `morseIndex_potential3DEuclid_index1Saddle`,
  `morseIndex_potential3DEuclid_minima`: canonical `TauCeti.morseIndex` values (`2`, `1`, and `0`)
  at all nine equilibria.

## Source correspondence

- `manuscript.tex`, Section 2
  (`tab:eqpt_energy_stab_scaledham3dof`) and Appendix B (`jacobian_vf`, Eq. `eqn:jacobian_3dof`).
-/

namespace Papers.arxiv_2108_02398

noncomputable section

public section

/-! ### Potential Hessian and Characteristic Polynomial Factorization -/

/-- The $3 \times 3$ Hessian matrix `∇^2 V(X_s, X_a, Y)` of the 3-DOF potential energy surface,
extracted as `-J_{3+i, j}` from the lower-left block of `jacobian3D p z`. -/
def hessianV (p : DptParameters) (z : PhasePoint) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ -jacobian3D p z (Fin.natAdd 3 i) (Fin.castAdd 3 j)

theorem hessianV_def (p : DptParameters) (z : PhasePoint) :
    hessianV p z = Matrix.of fun i j ↦ -jacobian3D p z (Fin.natAdd 3 i) (Fin.castAdd 3 j) := by
  cases p; cases z; unfold hessianV; rfl

@[simp]
theorem hessianV_apply (p : DptParameters) (z : PhasePoint) (i j : Fin 3) :
    hessianV p z i j = -jacobian3D p z (Fin.natAdd 3 i) (Fin.castAdd 3 j) := by
  cases p; cases z; unfold hessianV; rfl

/-- The potential Hessian `hessianV p z` is symmetric (`IsHermitian` over `ℝ`). -/
theorem hessianV_isHermitian (p : DptParameters) (z : PhasePoint) :
    (hessianV p z).IsHermitian := by
  cases p; cases z; ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem hessianV_00 (p : DptParameters) (z : PhasePoint) :
    hessianV p z 0 0 =
      4 * (p.alphaBarS * (3 * z.Xs ^ 2 - p.deltaXs ^ 2) + p.rBar * z.Xa ^ 2) -
        2 * p.lam * (z.Y - p.lam / p.ωY ^ 2 * (3 * z.Xs ^ 2) -
          p.lam' / p.ωY ^ 2 * z.Xa ^ 2) := by
  rw [hessianV_apply]; change -jacobian3D p z 3 0 = _; simp only [jacobian3D_apply]; ring

private theorem hessianV_01 (p : DptParameters) (z : PhasePoint) :
    hessianV p z 0 1 = 4 * (2 * p.rBar + p.lam * p.lam' / p.ωY ^ 2) * z.Xs * z.Xa := by
  rw [hessianV_apply]; change -jacobian3D p z 3 1 = _; simp only [jacobian3D_apply]; ring

private theorem hessianV_02 (p : DptParameters) (z : PhasePoint) :
    hessianV p z 0 2 = -2 * p.lam * z.Xs := by
  rw [hessianV_apply]; change -jacobian3D p z 3 2 = _; simp only [jacobian3D_apply]; ring

private theorem hessianV_10 (p : DptParameters) (z : PhasePoint) :
    hessianV p z 1 0 = hessianV p z 0 1 := by simp

private theorem hessianV_11 (p : DptParameters) (z : PhasePoint) :
    hessianV p z 1 1 =
      4 * (p.alphaBarA * (3 * z.Xa ^ 2 - p.deltaXa ^ 2) + p.rBar * z.Xs ^ 2) -
        2 * p.lam' * (z.Y - p.lam / p.ωY ^ 2 * z.Xs ^ 2 -
          p.lam' / p.ωY ^ 2 * (3 * z.Xa ^ 2)) := by
  rw [hessianV_apply]; change -jacobian3D p z 4 1 = _; simp only [jacobian3D_apply]; ring

private theorem hessianV_12 (p : DptParameters) (z : PhasePoint) :
    hessianV p z 1 2 = -2 * p.lam' * z.Xa := by
  rw [hessianV_apply]; change -jacobian3D p z 4 2 = _; simp only [jacobian3D_apply]; ring

private theorem hessianV_20 (p : DptParameters) (z : PhasePoint) :
    hessianV p z 2 0 = hessianV p z 0 2 := by simp

private theorem hessianV_21 (p : DptParameters) (z : PhasePoint) :
    hessianV p z 2 1 = hessianV p z 1 2 := by simp

private theorem hessianV_22 (p : DptParameters) (z : PhasePoint) :
    hessianV p z 2 2 = p.ωY ^ 2 := by
  rw [hessianV_apply]; change -jacobian3D p z 5 2 = _; simp only [jacobian3D_apply, neg_neg]

private def qpBlockEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6 where
  toFun
    | Sum.inl i => Fin.castAdd 3 i
    | Sum.inr i => Fin.natAdd 3 i
  invFun i :=
    if h : i.1 < 3 then Sum.inl ⟨i.1, h⟩
    else Sum.inr ⟨i.1 - 3, by omega⟩
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private theorem sign_sumComm_fin3 :
    Equiv.Perm.sign (Equiv.sumComm (Fin 3) (Fin 3)) = -1 := by
  have heq :
      Equiv.sumComm (Fin 3) (Fin 3) =
        Equiv.swap (Sum.inl (0 : Fin 3)) (Sum.inr 0) *
          Equiv.swap (Sum.inl (1 : Fin 3)) (Sum.inr 1) *
          Equiv.swap (Sum.inl (2 : Fin 3)) (Sum.inr 2) := by
    ext x; rcases x with i | i <;> fin_cases i <;> rfl
  rw [heq, map_mul, map_mul, Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  norm_num

/-- For symmetric proton masses (`δm = 0`), the characteristic polynomial of `jacobian3D p z`
equals `det (X^2 I_3 + hessianV p z)` and `-((hessianV p z).charpoly.comp (-X^2))`. -/
theorem charpoly_jacobian3D_eq_eval_hessianV {p : DptParameters} (hs : p.IsSymmetricMass)
    (z : PhasePoint) :
    (jacobian3D p z).charpoly =
      (Matrix.diagonal (fun _ : Fin 3 ↦ Polynomial.X ^ 2) +
        (hessianV p z).map Polynomial.C).det ∧
    (jacobian3D p z).charpoly =
      -((hessianV p z).charpoly.comp (-Polynomial.X ^ 2)) := by
  have hm : p.m1 = p.m2 := (DptParameters.isSymmetricMass_iff p).mp hs
  have hblock :
      Matrix.reindex qpBlockEquiv.symm qpBlockEquiv.symm (jacobian3D p z) =
        Matrix.fromBlocks 0 1 (-hessianV p z) 0 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.reindex_apply, qpBlockEquiv, hessianV_apply, jacobian3D_apply, hm]
  have h1 :
      (jacobian3D p z).charpoly =
        (Matrix.diagonal (fun _ : Fin 3 ↦ Polynomial.X ^ 2) +
          (hessianV p z).map Polynomial.C).det := by
    rw [← Matrix.charpoly_reindex qpBlockEquiv.symm (jacobian3D p z), hblock]
    exact charpoly_fromBlocks_zero_one sign_sumComm_fin3 (hessianV p z)
  refine ⟨h1, ?_⟩
  rw [h1]
  let φ : Polynomial ℝ →+* Polynomial ℝ := Polynomial.compRingHom (-Polynomial.X ^ 2)
  have hφ_comp (q : Polynomial ℝ) : φ q = q.comp (-Polynomial.X ^ 2) :=
    congr_fun (Polynomial.coe_compRingHom (-Polynomial.X ^ 2)) q
  have hcharm_map :
      (hessianV p z).charmatrix.map φ =
        -(Matrix.diagonal (fun _ : Fin 3 ↦ Polynomial.X ^ 2) +
          (hessianV p z).map Polynomial.C) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · simp only [Matrix.map_apply, Matrix.charmatrix_apply_eq, hij, hφ_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, Matrix.neg_apply, Matrix.add_apply,
        Matrix.diagonal_apply_eq]
      ring
    · simp only [Matrix.map_apply, Matrix.charmatrix_apply_ne _ _ _ hij, hφ_comp,
        Polynomial.neg_comp, Polynomial.C_comp, Matrix.neg_apply, Matrix.add_apply,
        Matrix.diagonal_apply_ne _ hij, zero_add]
  have hdet_map :
      φ ((hessianV p z).charpoly) =
        -(Matrix.diagonal (fun _ : Fin 3 ↦ Polynomial.X ^ 2) +
          (hessianV p z).map Polynomial.C).det := by
    rw [Matrix.charpoly, RingHom.map_det, RingHom.mapMatrix_apply, hcharm_map, Matrix.det_neg]
    norm_num
  rw [← hφ_comp, hdet_map, neg_neg]

/-- Product-over-eigenvalues factorization of `(jacobian3D p z).charpoly` in terms of the three
ordered real eigenvalues `μ₀ ≥ μ₁ ≥ μ₂` of `hessianV p z`. -/
theorem charpoly_jacobian3D_eq_prod_eigenvalues {p : DptParameters} (hs : p.IsSymmetricMass)
    (z : PhasePoint) :
    (jacobian3D p z).charpoly =
      ∏ i : Fin 3,
        (Polynomial.X ^ 2 + Polynomial.C ((hessianV_isHermitian p z).eigenvalues₀ i)) := by
  have hH := hessianV_isHermitian p z
  have hcomp :
      (hessianV p z).charpoly.comp (-Polynomial.X ^ 2) =
        ∏ i : Fin 3, (-Polynomial.X ^ 2 - Polynomial.C (hH.eigenvalues i)) := by
    rw [hH.charpoly_eq, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      RCLike.ofReal_real_eq_id, id_eq]
  have heq :
      ∏ i : Fin 3, (-Polynomial.X ^ 2 - Polynomial.C (hH.eigenvalues i)) =
        -(∏ i : Fin 3, (Polynomial.X ^ 2 + Polynomial.C (hH.eigenvalues₀ i))) := by
    have hneg :
        (∏ i : Fin 3, (-Polynomial.X ^ 2 - Polynomial.C (hH.eigenvalues i))) =
          -(∏ i : Fin 3, (Polynomial.X ^ 2 + Polynomial.C (hH.eigenvalues i))) := by
      rw [Fin.prod_univ_three, Fin.prod_univ_three]; ring
    rw [hneg]
    congr 1
    let e : Fin 3 ≃ Fin (Fintype.card (Fin 3)) :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))).symm
    exact Fintype.prod_equiv e _ _ fun _ ↦ rfl
  rw [(charpoly_jacobian3D_eq_eval_hessianV hs z).2, hcomp, heq, neg_neg]

/-! ### Eigenvalues and `S-C-C` Stability of the Four Index-1 Saddles -/

private theorem alphaBar_det_eq {p : DptParameters} (ha : p.IsAdmissible) :
    p.alphaBarS * p.alphaBarA - p.rBar ^ 2 = -(8 * (1 + p.D)) / p.totalMass ^ 4 := by
  have hM : p.totalMass ≠ 0 := ha.totalMass_ne_zero
  simp only [DptParameters.alphaBarS_eq, DptParameters.alphaBarA_eq, DptParameters.rBar_eq]
  field_simp [hM]; ring

/-- Determinant, trace, and exact eigenvalue sign signature `μ₀ ≥ μ₁ > 0 > μ₂` of `hessianV` at
each of the four index-1 saddles `(σ_s X_s^‡, σ_a X_a^‡, Y^‡)` (`σ_s^2 = 1`, `σ_a^2 = 1`). -/
theorem hessianV_index1Saddle_eigenvalues {p : DptParameters} (ha : p.IsAdmissible)
    (hD : 2 * p.G - 1 < p.D) {σs σa : ℝ} (hσs : σs ^ 2 = 1) (hσa : σa ^ 2 = 1) :
    let z := index1Saddle p σs σa
    let H := hessianV p z
    let μ : Fin 3 → ℝ := (hessianV_isHermitian p z).eigenvalues₀
    H.det = -(512 * (1 + p.D) * p.ωY ^ 2 / p.totalMass ^ 4) *
        p.saddle1Xs ^ 2 * p.saddle1Xa ^ 2 ∧
      H.det < 0 ∧ 0 < H.trace ∧ μ 2 ≤ μ 1 ∧ μ 1 ≤ μ 0 ∧ 0 < μ 0 ∧ 0 < μ 1 ∧ μ 2 < 0 := by
  intro z H μ
  have hM : p.totalMass ≠ 0 := ha.totalMass_ne_zero
  have h1D : 1 - p.D ≠ 0 := ne_of_gt ha.one_sub_D_pos
  have h1pD : 1 + p.D ≠ 0 := ne_of_gt ha.one_add_D_pos
  have hω : p.ωY ≠ 0 := ha.ωY_ne_zero
  have hXs2 : (σs * p.saddle1Xs) ^ 2 = p.saddle1Xs ^ 2 := by rw [mul_pow, hσs, one_mul]
  have hXa2 : (σa * p.saddle1Xa) ^ 2 = p.saddle1Xa ^ 2 := by rw [mul_pow, hσa, one_mul]
  have hS_eq : p.alphaBarS * (p.saddle1Xs ^ 2 - p.deltaXs ^ 2) + p.rBar * p.saddle1Xa ^ 2 = 0 := by
    simp only [saddle1Xs_sq_eq ha hD, saddle1Xa_sq_eq ha, ha.deltaXs_sq,
      DptParameters.alphaBarS_eq, DptParameters.rBar_eq]
    field_simp [hM, h1D, h1pD]; ring
  have hA_eq : p.alphaBarA * (p.saddle1Xa ^ 2 - p.deltaXa ^ 2) + p.rBar * p.saddle1Xs ^ 2 = 0 := by
    simp only [saddle1Xs_sq_eq ha hD, saddle1Xa_sq_eq ha, ha.deltaXa_sq,
      DptParameters.alphaBarA_eq, DptParameters.rBar_eq]
    field_simp [hM, h1D, h1pD]; ring
  have h00 : H 0 0 = 8 * p.alphaBarS * p.saddle1Xs ^ 2 +
      4 * p.lam ^ 2 / p.ωY ^ 2 * p.saddle1Xs ^ 2 := by
    simp only [H, z, hessianV_00, index1Saddle_def, hXs2, hXa2]; linear_combination 4 * hS_eq
  have h11 : H 1 1 = 8 * p.alphaBarA * p.saddle1Xa ^ 2 +
      4 * p.lam' ^ 2 / p.ωY ^ 2 * p.saddle1Xa ^ 2 := by
    simp only [H, z, hessianV_11, index1Saddle_def, hXs2, hXa2]; linear_combination 4 * hA_eq
  have h22 : H 2 2 = p.ωY ^ 2 := hessianV_22 p z
  have h01 : H 0 1 = 4 * (2 * p.rBar + p.lam * p.lam' / p.ωY ^ 2) * (σs * p.saddle1Xs) *
      (σa * p.saddle1Xa) := by simp only [H, z, hessianV_01, index1Saddle_def]
  have h10 : H 1 0 = H 0 1 := hessianV_10 p z
  have h02 : H 0 2 = -2 * p.lam * (σs * p.saddle1Xs) := by
    simp only [H, z, hessianV_02, index1Saddle_def]
  have h20 : H 2 0 = H 0 2 := hessianV_20 p z
  have h12 : H 1 2 = -2 * p.lam' * (σa * p.saddle1Xa) := by
    simp only [H, z, hessianV_12, index1Saddle_def]
  have h21 : H 2 1 = H 1 2 := hessianV_21 p z
  have hdet : H.det = -(512 * (1 + p.D) * p.ωY ^ 2 / p.totalMass ^ 4) *
      p.saddle1Xs ^ 2 * p.saddle1Xa ^ 2 := by
    have hdet1 : H.det = 64 * p.ωY ^ 2 * p.saddle1Xs ^ 2 * p.saddle1Xa ^ 2 *
        (p.alphaBarS * p.alphaBarA - p.rBar ^ 2) := by
      rw [Matrix.det_fin_three, h00, h11, h22, h10, h20, h21, h01, h02, h12]
      field_simp [hω]; ring_nf; rw [hσs, hσa]; ring
    rw [hdet1, alphaBar_det_eq ha]; ring
  have hdet_neg : H.det < 0 := by
    rw [hdet]
    have hpos : 0 < (512 * (1 + p.D) * p.ωY ^ 2 / p.totalMass ^ 4) *
        p.saddle1Xs ^ 2 * p.saddle1Xa ^ 2 := by
      have := ha.one_add_D_pos; have := ha.ωY_pos; have := ha.totalMass_pos
      have := saddle1Xs_pos ha hD; have := saddle1Xa_pos ha; positivity
    linarith
  have htrace_pos : 0 < H.trace := by
    rw [Matrix.trace_fin_three, h00, h11, h22]
    have := ha.alphaBarS_pos; have := ha.alphaBarA_pos; have := ha.ωY_pos
    have := saddle1Xs_pos ha hD; have := saddle1Xa_pos ha
    have : 0 ≤ 4 * p.lam ^ 2 / p.ωY ^ 2 * p.saddle1Xs ^ 2 := by positivity
    have : 0 ≤ 4 * p.lam' ^ 2 / p.ωY ^ 2 * p.saddle1Xa ^ 2 := by positivity
    positivity
  have hH := hessianV_isHermitian p z
  have h21_le : μ 2 ≤ μ 1 := hH.eigenvalues₀_antitone (by decide : (1 : Fin 3) ≤ 2)
  have h10_le : μ 1 ≤ μ 0 := hH.eigenvalues₀_antitone (by decide : (0 : Fin 3) ≤ 1)
  let e : Fin 3 ≃ Fin (Fintype.card (Fin 3)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))).symm
  have hprod_eq : H.det = μ 0 * μ 1 * μ 2 := by
    rw [hH.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [Fintype.prod_equiv e hH.eigenvalues (fun j ↦ hH.eigenvalues₀ j) fun _ ↦ rfl]
    change (∏ j : Fin 3, μ j) = μ 0 * μ 1 * μ 2
    rw [Fin.prod_univ_three]
  have hsum_eq : H.trace = μ 0 + μ 1 + μ 2 := by
    rw [hH.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [Fintype.sum_equiv e hH.eigenvalues (fun j ↦ hH.eigenvalues₀ j) fun _ ↦ rfl]
    change (∑ j : Fin 3, μ j) = μ 0 + μ 1 + μ 2
    rw [Fin.sum_univ_three]
  have hprod_neg : μ 0 * μ 1 * μ 2 < 0 := hprod_eq ▸ hdet_neg
  have hsum_pos : 0 < μ 0 + μ 1 + μ 2 := hsum_eq ▸ htrace_pos
  have hμ0_pos : 0 < μ 0 := by by_contra hle; have h0 := not_lt.mp hle; linarith
  have hμ1_pos : 0 < μ 1 := by
    by_contra hle
    have h1 := not_lt.mp hle
    have hnn : 0 ≤ μ 0 * (μ 1 * μ 2) :=
      mul_nonneg (le_of_lt hμ0_pos) (mul_nonneg_of_nonpos_of_nonpos h1 (le_trans h21_le h1))
    linarith
  have hμ2_neg : μ 2 < 0 := by nlinarith [mul_pos hμ0_pos hμ1_pos]
  exact ⟨hdet, hdet_neg, htrace_pos, h21_le, h10_le, hμ0_pos, hμ1_pos, hμ2_neg⟩

/-- Linear `S-C-C` stability and complete complex spectrum of the Jacobian at each of the four
index-1 saddles `(σ_s X_s^‡, σ_a X_a^‡, Y^‡)` (`σ_s^2 = 1`, `σ_a^2 = 1`): one nonzero real saddle
pair `± √(-μ₂)` and two nonzero pure imaginary center pairs `± i √(μ₀)`, `± i √(μ₁)`
(Table 1 and Appendix B). -/
theorem index1Saddle_scc_stability {p : DptParameters} (ha : p.IsAdmissible)
    (hs : p.IsSymmetricMass) (hD : 2 * p.G - 1 < p.D) {σs σa : ℝ} (hσs : σs ^ 2 = 1)
    (hσa : σa ^ 2 = 1) :
    let z := index1Saddle p σs σa
    let μ : Fin 3 → ℝ := (hessianV_isHermitian p z).eigenvalues₀
    0 < Real.sqrt (-μ 2) ∧ 0 < Real.sqrt (μ 0) ∧ 0 < Real.sqrt (μ 1) ∧
      (Complex.I * (Real.sqrt (μ 0) : ℝ)).re = 0 ∧
      0 < (Complex.I * (Real.sqrt (μ 0) : ℝ)).im ∧
      (Complex.I * (Real.sqrt (μ 1) : ℝ)).re = 0 ∧
      0 < (Complex.I * (Real.sqrt (μ 1) : ℝ)).im ∧
      ∀ r : ℂ, r ∈ spectrum ℂ ((jacobian3D p z).map (algebraMap ℝ ℂ)) ↔
        r = (Real.sqrt (-μ 2) : ℝ) ∨ r = -((Real.sqrt (-μ 2) : ℝ) : ℂ) ∨
          r = Complex.I * (Real.sqrt (μ 0) : ℝ) ∨ r = -(Complex.I * (Real.sqrt (μ 0) : ℝ)) ∨
          r = Complex.I * (Real.sqrt (μ 1) : ℝ) ∨ r = -(Complex.I * (Real.sqrt (μ 1) : ℝ)) := by
  intro z μ
  obtain ⟨_, _, _, _, _, hμ0, hμ1, hμ2⟩ := hessianV_index1Saddle_eigenvalues ha hD hσs hσa
  have hs0 : 0 < Real.sqrt (μ 0) := Real.sqrt_pos.mpr hμ0
  have hs1 : 0 < Real.sqrt (μ 1) := Real.sqrt_pos.mpr hμ1
  have hs2 : 0 < Real.sqrt (-μ 2) := Real.sqrt_pos.mpr (neg_pos.mpr hμ2)
  refine ⟨hs2, hs0, hs1, by simp, by simpa using hs0, by simp, by simpa using hs1, ?_⟩
  intro r
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot,
    Matrix.charpoly_map, charpoly_jacobian3D_eq_prod_eigenvalues hs z, Fin.prod_univ_three]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Complex.coe_algebraMap, mul_eq_zero]
  have hsq2 : ((Real.sqrt (-μ 2) : ℝ) : ℂ) ^ 2 = (-μ 2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (le_of_lt (neg_pos.mpr hμ2))
  have hsq0 : (Complex.I * (Real.sqrt (μ 0) : ℝ)) ^ 2 = -(μ 0 : ℂ) := by
    have h0 : ((Real.sqrt (μ 0) : ℝ) : ℂ) ^ 2 = (μ 0 : ℂ) := by
      exact_mod_cast Real.sq_sqrt (le_of_lt hμ0)
    rw [mul_pow, Complex.I_sq, h0, neg_one_mul]
  have hsq1 : (Complex.I * (Real.sqrt (μ 1) : ℝ)) ^ 2 = -(μ 1 : ℂ) := by
    have h1 : ((Real.sqrt (μ 1) : ℝ) : ℂ) ^ 2 = (μ 1 : ℂ) := by
      exact_mod_cast Real.sq_sqrt (le_of_lt hμ1)
    rw [mul_pow, Complex.I_sq, h1, neg_one_mul]
  have h0_iff : r ^ 2 + (μ 0 : ℂ) = 0 ↔ r ^ 2 = (Complex.I * (Real.sqrt (μ 0) : ℝ)) ^ 2 := by
    rw [hsq0, add_eq_zero_iff_eq_neg]
  have h1_iff : r ^ 2 + (μ 1 : ℂ) = 0 ↔ r ^ 2 = (Complex.I * (Real.sqrt (μ 1) : ℝ)) ^ 2 := by
    rw [hsq1, add_eq_zero_iff_eq_neg]
  have h2_iff : r ^ 2 + (μ 2 : ℂ) = 0 ↔ r ^ 2 = ((Real.sqrt (-μ 2) : ℝ) : ℂ) ^ 2 := by
    rw [hsq2]; constructor <;> intro h <;> linear_combination h
  have hμ0' : (hessianV_isHermitian p z).eigenvalues₀ (0 : Fin 3) = μ 0 := rfl
  have hμ1' : (hessianV_isHermitian p z).eigenvalues₀ (1 : Fin 3) = μ 1 := rfl
  have hμ2' : (hessianV_isHermitian p z).eigenvalues₀ (2 : Fin 3) = μ 2 := rfl
  rw [hμ0', hμ1', hμ2', h0_iff, h1_iff, h2_iff, sq_eq_sq_iff_eq_or_eq_neg,
    sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg]
  tauto

/-- Non-vacuity check at `benchmarkParameters`: `2 G - 1 < D` (`1 + D - 2 G > 0`), `H.det < 0`,
and `0 < H.trace` at the index-1 saddle. -/
theorem benchmark_index1Saddle_hessian_det_neg :
    let p := benchmarkParameters
    let H := hessianV p (index1Saddle p 1 1)
    2 * p.G - 1 < p.D ∧ 0 < 1 + p.D - 2 * p.G ∧ H.det < 0 ∧ 0 < H.trace := by
  intro p H
  have ha := benchmarkParameters_isAdmissible
  have hD : 2 * p.G - 1 < p.D := by
    simp only [p, benchmarkParameters_G, benchmarkParameters_D]; norm_num
  have h1D : 0 < 1 + p.D - 2 * p.G := by linarith
  have heigs := hessianV_index1Saddle_eigenvalues ha hD (σs := 1) (σa := 1) (by norm_num)
    (by norm_num)
  exact ⟨hD, h1D, heigs.2.1, heigs.2.2.1⟩

/-! ### Canonical Morse Index Classification (`TauCeti.morseIndex`) -/

/-- Configuration-space 3-DOF potential `V(X_s, X_a, Y)` on `EuclideanSpace ℝ (Fin 3)`. -/
def potential3DEuclid (p : DptParameters) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  potential3D p (q 0) (q 1) (q 2)

theorem potential3DEuclid_def (p : DptParameters) (q : EuclideanSpace ℝ (Fin 3)) :
    potential3DEuclid p q = potential3D p (q 0) (q 1) (q 2) := by unfold potential3DEuclid; rfl

@[simp]
theorem potential3DEuclid_apply (p : DptParameters) (q : EuclideanSpace ℝ (Fin 3)) :
    potential3DEuclid p q = potential3D p (q 0) (q 1) (q 2) := by unfold potential3DEuclid; rfl

/-- Configuration-space projection `(X_s, X_a, Y)` of a `PhasePoint` in
`EuclideanSpace ℝ (Fin 3)`. -/
def eqConfig (z : PhasePoint) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![z.Xs, z.Xa, z.Y]

theorem eqConfig_def (z : PhasePoint) :
    eqConfig z = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![z.Xs, z.Xa, z.Y] := by
  cases z; unfold eqConfig; rfl

@[simp]
theorem eqConfig_apply_zero (z : PhasePoint) : eqConfig z 0 = z.Xs := by
  cases z; unfold eqConfig; rfl

@[simp]
theorem eqConfig_apply_one (z : PhasePoint) : eqConfig z 1 = z.Xa := by
  cases z; unfold eqConfig; rfl

@[simp]
theorem eqConfig_apply_two (z : PhasePoint) : eqConfig z 2 = z.Y := by
  cases z; unfold eqConfig; rfl

private abbrev eProj (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i

private theorem hasFDerivAt_coord (i : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) (eProj i) q :=
  (eProj i).hasFDerivAt

private def gradV0 (p : DptParameters) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  4 * (p.alphaBarS * (q 0 ^ 3 - q 0 * p.deltaXs ^ 2) + p.rBar * q 0 * q 1 ^ 2) -
    2 * p.lam * q 0 * (q 2 - p.lam / p.ωY ^ 2 * q 0 ^ 2 - p.lam' / p.ωY ^ 2 * q 1 ^ 2)

private def gradV1 (p : DptParameters) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  4 * (p.alphaBarA * (q 1 ^ 3 - q 1 * p.deltaXa ^ 2) + p.rBar * q 1 * q 0 ^ 2) -
    2 * p.lam' * q 1 * (q 2 - p.lam / p.ωY ^ 2 * q 0 ^ 2 - p.lam' / p.ωY ^ 2 * q 1 ^ 2)

private def gradV2 (p : DptParameters) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  p.ωY ^ 2 * (q 2 - p.lam / p.ωY ^ 2 * q 0 ^ 2 - p.lam' / p.ωY ^ 2 * q 1 ^ 2)

private theorem fderiv_potential3DEuclid (p : DptParameters) (hω : p.ωY ≠ 0) :
    fderiv ℝ (potential3DEuclid p) =
      fun q ↦ gradV0 p q • eProj 0 + gradV1 p q • eProj 1 + gradV2 p q • eProj 2 := by
  ext q v
  have h0 := hasFDerivAt_coord 0 q; have h1 := hasFDerivAt_coord 1 q
  have h2 := hasFDerivAt_coord 2 q
  have htot := ((((((h0.pow 2).sub_const (p.deltaXs ^ 2)).pow 2).const_mul p.alphaBarS).add
    ((((h1.pow 2).sub_const (p.deltaXa ^ 2)).pow 2).const_mul p.alphaBarA)).add
    (((h0.pow 2).mul (h1.pow 2)).const_mul (2 * p.rBar))).add_const p.energyShift |>.add
    (((((h2.sub ((h0.pow 2).const_mul (p.lam / p.ωY ^ 2))).sub
      ((h1.pow 2).const_mul (p.lam' / p.ωY ^ 2))).pow 2).const_mul (p.ωY ^ 2)).const_mul
      (1 / 2))
  have hfun : potential3DEuclid p =
      fun x : EuclideanSpace ℝ (Fin 3) ↦
        (p.alphaBarS * (x 0 ^ 2 - p.deltaXs ^ 2) ^ 2 +
          p.alphaBarA * (x 1 ^ 2 - p.deltaXa ^ 2) ^ 2 +
          2 * p.rBar * (x 0 ^ 2 * x 1 ^ 2) + p.energyShift) +
          (1 / 2) * (p.ωY ^ 2 * (x 2 - p.lam / p.ωY ^ 2 * x 0 ^ 2 -
            p.lam' / p.ωY ^ 2 * x 1 ^ 2) ^ 2) := by
    ext x; simp only [potential3DEuclid_apply, potential3D_def, potential2D_def]; ring
  have hd : HasFDerivAt (potential3DEuclid p)
      (gradV0 p q • eProj 0 + gradV1 p q • eProj 1 + gradV2 p q • eProj 2) q := by
    rw [hfun]
    convert htot using 1
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [gradV0, gradV1, gradV2, add_apply, sub_apply, smul_apply, Pi.sub_apply,
      smul_eq_mul, eProj, PiLp.proj_apply]
    norm_num; field_simp [hω]; ring
  rw [hd.fderiv]

private theorem hasFDerivAt_gradV0 (p : DptParameters) (z : PhasePoint) :
    HasFDerivAt (gradV0 p)
      (hessianV p z 0 0 • eProj 0 + hessianV p z 0 1 • eProj 1 + hessianV p z 0 2 • eProj 2)
      (eqConfig z) := by
  have h0 := hasFDerivAt_coord 0 (eqConfig z); have h1 := hasFDerivAt_coord 1 (eqConfig z)
  have h2 := hasFDerivAt_coord 2 (eqConfig z)
  have hd := (((((h0.pow 3).sub (h0.mul_const (p.deltaXs ^ 2))).const_mul p.alphaBarS).add
    ((h0.mul (h1.pow 2)).const_mul p.rBar)).const_mul 4).sub ((h0.const_mul (2 * p.lam)).mul
      ((h2.sub ((h0.pow 2).const_mul (p.lam / p.ωY ^ 2))).sub
        ((h1.pow 2).const_mul (p.lam' / p.ωY ^ 2))))
  have hfun : gradV0 p = fun x : EuclideanSpace ℝ (Fin 3) ↦
      4 * (p.alphaBarS * (x 0 ^ 3 - x 0 * p.deltaXs ^ 2) + p.rBar * (x 0 * x 1 ^ 2)) -
        2 * p.lam * x 0 * (x 2 - p.lam / p.ωY ^ 2 * x 0 ^ 2 -
          p.lam' / p.ωY ^ 2 * x 1 ^ 2) := by
    ext x; simp only [gradV0]; ring
  rw [hfun]
  convert hd using 1
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [hessianV_00, hessianV_01, hessianV_02, eqConfig_apply_zero, eqConfig_apply_one,
    eqConfig_apply_two, add_apply, sub_apply, smul_apply, Pi.sub_apply, smul_eq_mul,
    eProj, PiLp.proj_apply]
  ring

private theorem hasFDerivAt_gradV1 (p : DptParameters) (z : PhasePoint) :
    HasFDerivAt (gradV1 p)
      (hessianV p z 1 0 • eProj 0 + hessianV p z 1 1 • eProj 1 + hessianV p z 1 2 • eProj 2)
      (eqConfig z) := by
  have h0 := hasFDerivAt_coord 0 (eqConfig z); have h1 := hasFDerivAt_coord 1 (eqConfig z)
  have h2 := hasFDerivAt_coord 2 (eqConfig z)
  have hd := (((((h1.pow 3).sub (h1.mul_const (p.deltaXa ^ 2))).const_mul p.alphaBarA).add
    ((h1.mul (h0.pow 2)).const_mul p.rBar)).const_mul 4).sub ((h1.const_mul (2 * p.lam')).mul
      ((h2.sub ((h0.pow 2).const_mul (p.lam / p.ωY ^ 2))).sub
        ((h1.pow 2).const_mul (p.lam' / p.ωY ^ 2))))
  have hfun : gradV1 p = fun x : EuclideanSpace ℝ (Fin 3) ↦
      4 * (p.alphaBarA * (x 1 ^ 3 - x 1 * p.deltaXa ^ 2) + p.rBar * (x 1 * x 0 ^ 2)) -
        2 * p.lam' * x 1 * (x 2 - p.lam / p.ωY ^ 2 * x 0 ^ 2 -
          p.lam' / p.ωY ^ 2 * x 1 ^ 2) := by
    ext x; simp only [gradV1]; ring
  rw [hfun]
  convert hd using 1
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [hessianV_10, hessianV_01, hessianV_11, hessianV_12, eqConfig_apply_zero,
    eqConfig_apply_one, eqConfig_apply_two, add_apply, sub_apply, smul_apply, Pi.sub_apply,
    smul_eq_mul, eProj, PiLp.proj_apply]
  ring

private theorem hasFDerivAt_gradV2 (p : DptParameters) (hω : p.ωY ≠ 0) (z : PhasePoint) :
    HasFDerivAt (gradV2 p)
      (hessianV p z 2 0 • eProj 0 + hessianV p z 2 1 • eProj 1 + hessianV p z 2 2 • eProj 2)
      (eqConfig z) := by
  have h0 := hasFDerivAt_coord 0 (eqConfig z); have h1 := hasFDerivAt_coord 1 (eqConfig z)
  have h2 := hasFDerivAt_coord 2 (eqConfig z)
  have hd := ((h2.sub ((h0.pow 2).const_mul (p.lam / p.ωY ^ 2))).sub
    ((h1.pow 2).const_mul (p.lam' / p.ωY ^ 2))).const_mul (p.ωY ^ 2)
  have hfun : gradV2 p = fun x : EuclideanSpace ℝ (Fin 3) ↦
      p.ωY ^ 2 * (x 2 - p.lam / p.ωY ^ 2 * x 0 ^ 2 - p.lam' / p.ωY ^ 2 * x 1 ^ 2) := rfl
  rw [hfun]
  convert hd using 1
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [hessianV_20, hessianV_02, hessianV_21, hessianV_12, hessianV_22,
    eqConfig_apply_zero, eqConfig_apply_one, add_apply, sub_apply, smul_apply, smul_eq_mul,
    eProj, PiLp.proj_apply]
  field_simp [hω]; ring

/-- Evaluation of `TauCeti.hessianQuadraticForm (potential3DEuclid p) (eqConfig z)` in terms of
`hessianV p z`. -/
theorem hessianQuadraticForm_potential3DEuclid_apply (p : DptParameters) (hω : p.ωY ≠ 0)
    (z : PhasePoint) (v : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.hessianQuadraticForm (potential3DEuclid p) (eqConfig z) v =
      dotProduct v.ofLp (Matrix.mulVec (hessianV p z) v.ofLp) := by
  have hg := (((hasFDerivAt_gradV0 p z).smul_const (eProj 0)).add
    ((hasFDerivAt_gradV1 p z).smul_const (eProj 1))).add
    ((hasFDerivAt_gradV2 p hω z).smul_const (eProj 2))
  have hfd : fderiv ℝ (fun q ↦ gradV0 p q • eProj 0 + gradV1 p q • eProj 1 +
      gradV2 p q • eProj 2) (eqConfig z) = _ := hg.fderiv
  rw [TauCeti.hessianQuadraticForm_apply, fderiv_potential3DEuclid p hω, hfd]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    eProj, PiLp.proj_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
    hessianV_10, hessianV_20, hessianV_21]
  ring

/-- Equivalence between the Hessian quadratic form of `potential3DEuclid p` at `eqConfig z` and
the matrix quadratic form `(hessianV p z).toQuadraticForm'`. -/
theorem hessianQuadraticForm_potential3DEuclid_equivalent (p : DptParameters) (hω : p.ωY ≠ 0)
    (z : PhasePoint) :
    QuadraticMap.Equivalent (TauCeti.hessianQuadraticForm (potential3DEuclid p) (eqConfig z))
      (hessianV p z).toQuadraticForm' :=
  ⟨{ toLinearEquiv := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
     map_app' := fun v ↦ by
       rw [Matrix.toQuadraticForm'_apply, hessianQuadraticForm_potential3DEuclid_apply p hω z v]
       rfl }⟩

/-- Canonical `TauCeti.morseIndex` of `potential3DEuclid p` at `eqConfig z` equals
`sigNeg (hessianV p z).toQuadraticForm'`. -/
theorem morseIndex_potential3DEuclid_eq_sigNeg_hessianV (p : DptParameters) (hω : p.ωY ≠ 0)
    (z : PhasePoint) :
    TauCeti.morseIndex (potential3DEuclid p) (eqConfig z) =
      sigNeg (hessianV p z).toQuadraticForm' := by
  have heq :
      QuadraticMap.Equivalent (TauCeti.hessianQuadraticForm (potential3DEuclid p) (eqConfig z))
        (hessianV p z).toQuadraticForm' :=
    hessianQuadraticForm_potential3DEuclid_equivalent p hω z
  have hmorse :
      TauCeti.morseIndex (potential3DEuclid p) (eqConfig z) =
        sigNeg (TauCeti.hessianQuadraticForm (potential3DEuclid p) (eqConfig z)) := by
    rw [TauCeti.morseIndex_def]
  rw [hmorse]
  exact heq.sigNeg_eq

private theorem sigNeg_toQuadraticForm'_eq_ncard {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) :
    sigNeg A.toQuadraticForm' = {i : Fin 3 | hA.eigenvalues₀ i < 0}.ncard := by
  let P : Matrix (Fin 3) (Fin 3) ℝ :=
    ((star hA.eigenvectorUnitary : Matrix.unitaryGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
  have hP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp Unitary.isUnit_coe
  have hPconj : P * A * P.transpose = Matrix.diagonal hA.eigenvalues := by
    have hstar : star P = P.transpose := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hspec := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at hspec
    change P * A * star P = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) at hspec
    simpa only [hstar, RCLike.ofReal_real_eq_id, Function.id_comp] using hspec
  have hequiv : QuadraticMap.Equivalent A.toQuadraticForm'
      (QuadraticMap.weightedSumSquares ℝ hA.eigenvalues) := by
    have hiso := (Matrix.isometryEquivCongr hP A).symm
    rw [hPconj, Matrix.toQuadraticForm'_diagonal] at hiso
    exact ⟨hiso⟩
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hequiv]
  let e : Fin 3 ≃ Fin 3 :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))).symm.trans
      (Fin.castOrderIso (Fintype.card_fin 3)).toEquiv
  have hev (i : Fin 3) : hA.eigenvalues i = hA.eigenvalues₀ (e i) := rfl
  refine Set.ncard_congr (fun i _ ↦ e i) ?_ ?_ ?_
  · intro i hi; change hA.eigenvalues₀ (e i) < 0; rw [← hev i]; exact hi
  · intro i j _ _ hij; exact e.injective hij
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    change hA.eigenvalues (e.symm j) < 0
    rw [hev (e.symm j), e.apply_symm_apply]; exact hj

/-- Canonical Morse index of `potential3DEuclid p` at the index-2 saddle `(0, 0, 0)` equals `2`. -/
theorem morseIndex_potential3DEuclid_index2Saddle {p : DptParameters} (ha : p.IsAdmissible) :
    TauCeti.morseIndex (potential3DEuclid p) (eqConfig (index2Saddle p)) = 2 := by
  rw [morseIndex_potential3DEuclid_eq_sigNeg_hessianV p ha.ωY_ne_zero (index2Saddle p)]
  let d : Fin 3 → ℝ :=
    ![-4 * p.alphaBarS * p.deltaXs ^ 2, -4 * p.alphaBarA * p.deltaXa ^ 2, p.ωY ^ 2]
  have hdiag : hessianV p (index2Saddle p) = Matrix.diagonal d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d, hessianV_apply, jacobian3D_apply, index2Saddle_def] <;> ring
  rw [hdiag, Matrix.toQuadraticForm'_diagonal, QuadraticForm.sigNeg_weightedSumSquares]
  have hd0 : d 0 < 0 := by
    dsimp [d]; nlinarith [mul_pos ha.alphaBarS_pos (sq_pos_of_pos ha.deltaXs_pos)]
  have hd1 : d 1 < 0 := by
    dsimp [d]; nlinarith [mul_pos ha.alphaBarA_pos (sq_pos_of_pos ha.deltaXa_pos)]
  have hd2 : 0 ≤ d 2 := by dsimp [d]; have := ha.ωY_pos; positivity
  have hset : {i : Fin 3 | d i < 0} = {0, 1} := by
    ext i; fin_cases i
    · simp [hd0]
    · simp [hd1]
    · simp [not_lt_of_ge hd2]
  rw [hset, Set.ncard_pair (by decide)]

/-- Canonical Morse index of `potential3DEuclid p` at each of the four index-1 saddles equals
`1`. -/
theorem morseIndex_potential3DEuclid_index1Saddle {p : DptParameters} (ha : p.IsAdmissible)
    (hD : 2 * p.G - 1 < p.D) {σs σa : ℝ} (hσs : σs ^ 2 = 1) (hσa : σa ^ 2 = 1) :
    TauCeti.morseIndex (potential3DEuclid p) (eqConfig (index1Saddle p σs σa)) = 1 := by
  rw [morseIndex_potential3DEuclid_eq_sigNeg_hessianV p ha.ωY_ne_zero (index1Saddle p σs σa),
    sigNeg_toQuadraticForm'_eq_ncard (hessianV_isHermitian p (index1Saddle p σs σa))]
  obtain ⟨_, _, _, _, _, hμ0, hμ1, hμ2⟩ := hessianV_index1Saddle_eigenvalues ha hD hσs hσa
  have hset :
      {i : Fin 3 | (hessianV_isHermitian p (index1Saddle p σs σa)).eigenvalues₀ i < 0} = {2} := by
    ext i; fin_cases i <;> simp [hμ0.not_gt, hμ1.not_gt, hμ2]
  rw [hset, Set.ncard_singleton]

private theorem reactantMin_omegaA_pos {p : DptParameters} (ha : p.IsAdmissible) :
    0 < 4 * (p.rBar * p.deltaXs ^ 2 - p.alphaBarA * p.deltaXa ^ 2) := by
  have hM := ha.totalMass_ne_zero; have h1D := ne_of_gt ha.one_sub_D_pos
  have hD1 : -(2 * p.G) < p.D := (abs_lt.mp ha.abs_D_lt).1
  have hid : 4 * (p.rBar * p.deltaXs ^ 2 - p.alphaBarA * p.deltaXa ^ 2) =
      8 * (1 + p.D + 2 * p.G) / (p.totalMass * (1 - p.D)) := by
    simp only [DptParameters.rBar_eq, DptParameters.alphaBarA_eq, ha.deltaXs_sq, ha.deltaXa_sq]
    field_simp [hM, h1D]; ring
  rw [hid]
  exact div_pos (by linarith) (mul_pos ha.totalMass_pos ha.one_sub_D_pos)

private theorem intermediateMin_omegaS_pos {p : DptParameters} (ha : p.IsAdmissible)
    (hD : 2 * p.G - 1 < p.D) :
    0 < 4 * (p.rBar * p.deltaXa ^ 2 - p.alphaBarS * p.deltaXs ^ 2) := by
  have hM := ha.totalMass_ne_zero; have h1D := ne_of_gt ha.one_sub_D_pos
  have hid : 4 * (p.rBar * p.deltaXa ^ 2 - p.alphaBarS * p.deltaXs ^ 2) =
      8 * (1 + p.D - 2 * p.G) / (p.totalMass * (1 - p.D)) := by
    simp only [DptParameters.rBar_eq, DptParameters.alphaBarS_eq, ha.deltaXs_sq, ha.deltaXa_sq]
    field_simp [hM, h1D]; ring
  rw [hid]
  exact div_pos (by linarith) (mul_pos ha.totalMass_pos ha.one_sub_D_pos)

private theorem morseIndex_zero_sAxis {p : DptParameters} (ha : p.IsAdmissible) (z : PhasePoint)
    (hx : z.Xs ^ 2 = p.deltaXs ^ 2) (ha0 : z.Xa = 0)
    (hy : z.Y = p.lam / p.ωY ^ 2 * p.deltaXs ^ 2) :
    TauCeti.morseIndex (potential3DEuclid p) (eqConfig z) = 0 := by
  have hω := ha.ωY_ne_zero
  rw [morseIndex_potential3DEuclid_eq_sigNeg_hessianV p hω z,
    ← QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero]
  intro x
  rw [Matrix.toQuadraticForm'_apply]
  have hid : dotProduct x (Matrix.mulVec (hessianV p z) x) =
      (8 * p.alphaBarS * p.deltaXs ^ 2) * x 0 ^ 2 +
        (4 * (p.rBar * p.deltaXs ^ 2 - p.alphaBarA * p.deltaXa ^ 2)) * x 1 ^ 2 +
        (p.ωY * x 2 - 2 * p.lam * z.Xs / p.ωY * x 0) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hessianV_00, hessianV_01,
      hessianV_02, hessianV_10, hessianV_11, hessianV_12, hessianV_20, hessianV_21,
      hessianV_22, ha0, hy]
    field_simp [hω]; ring_nf; rw [hx]; ring
  rw [hid]
  have := ha.alphaBarS_pos; have := ha.deltaXs_pos; have := reactantMin_omegaA_pos ha
  positivity

private theorem morseIndex_zero_aAxis {p : DptParameters} (ha : p.IsAdmissible)
    (hD : 2 * p.G - 1 < p.D) (z : PhasePoint) (hx0 : z.Xs = 0)
    (hxa : z.Xa ^ 2 = p.deltaXa ^ 2) (hy : z.Y = p.lam' / p.ωY ^ 2 * p.deltaXa ^ 2) :
    TauCeti.morseIndex (potential3DEuclid p) (eqConfig z) = 0 := by
  have hω := ha.ωY_ne_zero
  rw [morseIndex_potential3DEuclid_eq_sigNeg_hessianV p hω z,
    ← QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero]
  intro x
  rw [Matrix.toQuadraticForm'_apply]
  have hid : dotProduct x (Matrix.mulVec (hessianV p z) x) =
      (4 * (p.rBar * p.deltaXa ^ 2 - p.alphaBarS * p.deltaXs ^ 2)) * x 0 ^ 2 +
        (8 * p.alphaBarA * p.deltaXa ^ 2) * x 1 ^ 2 +
        (p.ωY * x 2 - 2 * p.lam' * z.Xa / p.ωY * x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hessianV_00, hessianV_01,
      hessianV_02, hessianV_10, hessianV_11, hessianV_12, hessianV_20, hessianV_21,
      hessianV_22, hx0, hy]
    field_simp [hω]; ring_nf; rw [hxa]; ring
  rw [hid]
  have := ha.alphaBarA_pos; have := ha.deltaXa_pos; have := intermediateMin_omegaS_pos ha hD
  positivity

/-- Canonical Morse index of `potential3DEuclid p` equals `0` at all four minima (`R`, `P`, `I_1`,
and `I_2`) under `p.IsAdmissible` and `2 * p.G - 1 < p.D`. -/
theorem morseIndex_potential3DEuclid_minima {p : DptParameters} (ha : p.IsAdmissible)
    (hD : 2 * p.G - 1 < p.D) :
    TauCeti.morseIndex (potential3DEuclid p) (eqConfig (reactantMin p)) = 0 ∧
      TauCeti.morseIndex (potential3DEuclid p) (eqConfig (productMin p)) = 0 ∧
      TauCeti.morseIndex (potential3DEuclid p) (eqConfig (intermediateMin1 p)) = 0 ∧
      TauCeti.morseIndex (potential3DEuclid p) (eqConfig (intermediateMin2 p)) = 0 :=
  ⟨morseIndex_zero_sAxis ha _ (by simp [reactantMin_def])
      (by simp [reactantMin_def]) (by simp [reactantMin_def]),
    morseIndex_zero_sAxis ha _ (by simp [productMin_def])
      (by simp [productMin_def]) (by simp [productMin_def]),
    morseIndex_zero_aAxis ha hD _ (by simp [intermediateMin1_def])
      (by simp [intermediateMin1_def]) (by simp [intermediateMin1_def]),
    morseIndex_zero_aAxis ha hD _ (by simp [intermediateMin2_def])
      (by simp [intermediateMin2_def]) (by simp [intermediateMin2_def])⟩


end

end

end Papers.arxiv_2108_02398
