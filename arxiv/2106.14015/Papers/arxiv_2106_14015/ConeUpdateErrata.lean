module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Besbes, Yuri Fonseca, Ilan Lobel,
   "Contextual Inverse Optimization: Offline and Online Learning", arXiv:2106.14015 (v1),
   https://arxiv.org/abs/2106.14015. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14015.Defs
public import Papers.arxiv_2106_14015.ProjectedCones
public import Papers.arxiv_2106_14015.ProjectedConesAlgo
public import PaperLib.Optimization.Conic.EllipsoidalCone
public import PaperLib.Optimization.Conic.EllipsoidalConeUpdate

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Erratum 2b: Unscaled Half-Space and Algorithm 4 `ConeUpdate` Containment Disproofs

Compiling genuine-carrier counterexamples (`README.md#formalization-notes` Item 2b) for
`arXiv:2106.14015v1`:

1. `not_lemma_cone_update_general_unscaled`: `p = 3` (`m = 2`) disproof of
   `\label{lemma:cone_update_general}` (`Proof_Appendix.tex:688`).
2. `not_lemma_properties_robust_update_unscaled`: `d = 4, p = 3` unit-sphere disproof of
   `\label{lemma:properties_robust_update}` (`OPL_Section_5.tex:55`).
3. `not_lemma_properties_robust_update_ray_scaled_guard`: `d = 4, p = 3` disproof showing a valid
   `cStar ∈ C(I_{t+1})` with `‖r‖ ≤ η = ε / (2 d)` violates the ray-scaled guard in
   `lemma_properties_robust_update_ray_scaled` and exits the updated cone.
4. `not_projectedConesStep_invariant`: full `d = 4` disproof showing Algorithm 4's
   `projectedConesStep` executes `ConeUpdate` on valid `ProjectedConesState 4` and breaks
   `Π_B(C(I_{t+1})) ⊆ E(diag W', U')`.
-/

public section

namespace Papers.arxiv_2106_14015

open scoped InnerProductSpace RealInnerProductSpace Matrix

section Helpers

private lemma norm_sq_eq_sum_sq {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    ‖x‖ ^ 2 = ∑ i : Fin k, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma diag_inv_fin2 {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) :
    (Matrix.diagonal w)⁻¹ = Matrix.diagonal fun i ↦ (w i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; exact mul_inv_cancel₀ (hw i).ne'

end Helpers

section Errata2b

private lemma coneLiftMatrix_mulVec_coneEigenMatrix_col0 {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ}
    (hN : N.PosDef) (a : Fin m → ℝ) :
    Optimization.coneLiftMatrix N a *ᵥ (Optimization.coneEigenMatrix hN a).col 0 =
      (Optimization.isHermitian_coneLiftMatrix hN.isHermitian a).eigenvaluesInc
          ⟨m, by rw [Fintype.card_fin]; omega⟩ •
        (Optimization.coneEigenMatrix hN a).col 0 := by
  set hM := Optimization.isHermitian_coneLiftMatrix hN.isHermitian a
  set eM : Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1) := Fintype.equivOfCardEq (by simp)
  set v₀ := hM.eigenvectorBasis (eM 0); set s : ℝ := if 0 < v₀.ofLp 0 then 1 else -1
  have hcol : (Optimization.coneEigenMatrix hN a).col 0 = s • v₀.ofLp := by
    ext r; change (Optimization.coneEigenMatrix hN a) r 0 = s * v₀.ofLp r
    rw [Optimization.coneEigenMatrix_def]; simp [eM, v₀, s]
  have heig : hM.eigenvalues (eM 0) =
      hM.eigenvaluesInc ⟨m, by rw [Fintype.card_fin]; omega⟩ := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues,
      eM.symm_apply_apply]
    congr 1; exact Fin.ext (by simp [Fin.val_rev])
  rw [hcol, Matrix.mulVec_smul, hM.mulVec_eigenvectorBasis (eM 0), heig, smul_comm]

private lemma sum_eigenvaluesInc_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian) :
    hA.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ +
      hA.eigenvaluesInc ⟨1, by rw [Fintype.card_fin]; omega⟩ = A.trace := by
  let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := Fintype.equivOfCardEq (Fintype.card_fin 2)
  have htr := hA.trace_eq_sum_eigenvalues; rw [Fin.sum_univ_two] at htr
  simp only [Matrix.IsHermitian.eigenvaluesInc_def]
  have hrev0 : (⟨0, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin 2))).rev =
      ⟨1, by rw [Fintype.card_fin]; omega⟩ := Fin.ext (by simp)
  have hrev1 : (⟨1, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin 2))).rev =
      ⟨0, by rw [Fintype.card_fin]; omega⟩ := Fin.ext (by simp)
  rw [hrev0, hrev1, htr]
  have hcard : ∀ i j : Fin (Fintype.card (Fin 2)), i ≠ j →
      hA.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩ +
        hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ =
      hA.eigenvalues₀ i + hA.eigenvalues₀ j := fun i j hij ↦ by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; simp only [Fintype.card_fin] at hi hj
    interval_cases i <;> interval_cases j <;> simp_all [add_comm]
  exact hcard (e.symm 0) (e.symm 1) (e.symm.injective.ne (by decide))

private lemma abs_lin_lt_of_coneLift_quad {a₀ n₀ μ₂ v₀0 v₀1 c₀ c₁ : ℝ}
    (ha0_lo : 1.26 < a₀) (ha0_hi : a₀ < 1.27)
    (hdiag_lo : -5.9 < a₀ ^ 2 - n₀) (hdiag_hi : a₀ ^ 2 - n₀ < -5.8)
    (hv0_0_pos : 0 < v₀0) (hv0_0_le : v₀0 ≤ 1) (hμ_ge : 1 ≤ μ₂)
    (hrow0 : v₀0 + a₀ * v₀1 = μ₂ * v₀0) (hrow1 : a₀ * v₀0 + (a₀ ^ 2 - n₀) * v₀1 = μ₂ * v₀1)
    (hc1_neg : c₁ ≤ 0) (hc_y1 : c₀ + c₁ * (0.2 / 1.27) < 0.01)
    (hc_y2 : -0.01 < c₀ + c₁ * (0.25 / 1.26)) :
    (v₀0 * c₀ + v₀1 * c₁) ^ 2 < 0.0001 := by
  have hv0_1_ne : v₀1 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, add_zero, mul_zero] at hrow1
    exact (mul_pos (by linarith : 0 < a₀) hv0_0_pos).ne' hrow1
  have hquad : (μ₂ - 1) * (μ₂ - (a₀ ^ 2 - n₀)) = a₀ ^ 2 := by
    refine mul_right_cancel₀ (mul_ne_zero hv0_0_pos.ne' hv0_1_ne) ?_
    calc (μ₂ - 1) * (μ₂ - (a₀ ^ 2 - n₀)) * (v₀0 * v₀1)
        = ((μ₂ - 1) * v₀0) * ((μ₂ - (a₀ ^ 2 - n₀)) * v₀1) := by ring
      _ = (a₀ * v₀1) * (a₀ * v₀0) := by rw [show (μ₂ - 1) * v₀0 = a₀ * v₀1 by linarith,
          show (μ₂ - (a₀ ^ 2 - n₀)) * v₀1 = a₀ * v₀0 by linarith]
      _ = a₀ ^ 2 * (v₀0 * v₀1) := by ring
  have hμ_lo : 1.2 < μ₂ := by
    by_contra hle; push Not at hle
    have hmul := mul_le_mul (by linarith : μ₂ - 1 ≤ 0.2)
      (by linarith : μ₂ - (a₀ ^ 2 - n₀) ≤ 1.2 + 5.9) (by linarith) (by norm_num)
    nlinarith only [hquad, hmul, ha0_lo]
  have hμ_hi : μ₂ < 1.25 := by
    by_contra hle; push Not at hle
    have hmul := mul_le_mul (by linarith : 0.25 ≤ μ₂ - 1)
      (by linarith : 1.25 + 5.8 ≤ μ₂ - (a₀ ^ 2 - n₀)) (by norm_num) (by linarith)
    nlinarith only [hquad, hmul, ha0_lo, ha0_hi]
  have hv1_eq : ((μ₂ - 1) / a₀) * v₀0 = v₀1 := by
    field_simp [show a₀ ≠ 0 by linarith]; linarith
  have hv1_lo : (0.2 / 1.27) * v₀0 < v₀1 := hv1_eq ▸ mul_lt_mul_of_pos_right (by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; nlinarith only [hμ_lo, ha0_hi]) hv0_0_pos
  have hv1_hi : v₀1 < (0.25 / 1.26) * v₀0 := hv1_eq ▸ mul_lt_mul_of_pos_right (by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith only [hμ_hi, ha0_lo]) hv0_0_pos
  have hup : v₀0 * c₀ + v₀1 * c₁ < 0.01 := calc
    v₀0 * c₀ + v₀1 * c₁ ≤ v₀0 * (c₀ + c₁ * (0.2 / 1.27)) := by
      rw [show v₀0 * (c₀ + c₁ * (0.2 / 1.27)) = v₀0 * c₀ + ((0.2 / 1.27) * v₀0) * c₁ by ring]
      linarith [mul_le_mul_of_nonpos_right hv1_lo.le hc1_neg]
    _ < v₀0 * 0.01 := mul_lt_mul_of_pos_left hc_y1 hv0_0_pos
    _ ≤ 0.01 := by linarith
  have hdn : -0.01 < v₀0 * c₀ + v₀1 * c₁ := calc
    (-0.01 : ℝ) ≤ v₀0 * (-0.01) := by linarith
    _ < v₀0 * (c₀ + c₁ * (0.25 / 1.26)) := mul_lt_mul_of_pos_left hc_y2 hv0_0_pos
    _ ≤ v₀0 * c₀ + v₀1 * c₁ := by
      rw [show v₀0 * (c₀ + c₁ * (0.25 / 1.26)) = v₀0 * c₀ + ((0.25 / 1.26) * v₀0) * c₁ by ring]
      linarith [mul_le_mul_of_nonpos_right hv1_hi.le hc1_neg]
  have hsq := pow_lt_pow_left₀ (abs_lt.2 ⟨hdn, hup⟩) (abs_nonneg _) (by norm_num : 2 ≠ 0)
  rw [sq_abs] at hsq; linarith only [hsq]

private lemma not_mem_coneUpdate_16_witness {d₁ c₀ c₁ : ℝ} (hd₁_lo : 399 / 401 ≤ d₁)
    (hd₁_hi : d₁ ≤ 1) (hc_norm : 0.007 < c₀ ^ 2 + c₁ ^ 2) (hc0_nn : 0 ≤ c₀)
    (hc_cone : c₁ ^ 2 / 16 ≤ c₀ ^ 2) (hc1_neg : c₁ ≤ 0)
    (hc_y1 : c₀ + c₁ * (0.2 / 1.27) < 0.01) (hc_y2 : -0.01 < c₀ + c₁ * (0.25 / 1.26)) :
    let w : Fin 2 → ℝ := ![16, 16]; let U : Matrix (Fin 3) (Fin 3) ℝ := 1; let η : ℝ := 1 / 10
    let δ : EuclideanSpace ℝ (Fin 3) := !₂[0, d₁, 0]
    let c : EuclideanSpace ℝ (Fin 3) := !₂[c₀, c₁, 0]
    c ∈ Optimization.ellipsoidalCone (Matrix.diagonal w) U ∧
      c ∉ Optimization.ellipsoidalCone
        (Matrix.diagonal (Optimization.ellipsoidalConeUpdateWeights 2 w U δ η))
        (Optimization.ellipsoidalConeUpdateBasis 2 w U δ η) := by
  intro w U η δ c
  have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hd₁_pos : 0 < d₁ := by linarith
  have hc_mem : c ∈ Optimization.ellipsoidalCone (Matrix.diagonal w) U := by
    rw [Optimization.ellipsoidalCone_one, Optimization.mem_stdEllipsoidalCone_iff,
      diag_inv_fin2 hw]
    simp only [c, w, Fin.tail, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨hc0_nn, ?_⟩; norm_num; linarith [hc_cone]
  have hdir : Optimization.ellipsoidalConeUpdateDir U δ = ![d₁, 0] := by
    ext i; fin_cases i <;> simp [Optimization.ellipsoidalConeUpdateDir_def, U, δ, Fin.tail]
  have hq : Optimization.ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ Optimization.ellipsoidalConeUpdateDir U δ) = 16 * d₁ ^ 2 := by
    rw [hdir]; simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, w]; ring
  have hsqrt : Real.sqrt (Optimization.ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ Optimization.ellipsoidalConeUpdateDir U δ)) = 4 * d₁ := by
    rw [hq, show (16 : ℝ) * d₁ ^ 2 = (4 * d₁) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  set β : ℝ := -(1 / 10 : ℝ) / (4 * d₁)
  have hβ_lo : -1 / 39 < β := by
    rw [show β = -(1 / (40 * d₁)) by simp [β]; ring, neg_div, neg_lt_neg_iff,
      div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hβ_hi : β ≤ -1 / 40 := by
    rw [show β = -(1 / (40 * d₁)) by simp [β]; ring, neg_div, neg_le_neg_iff,
      div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hβ1_ne : (1 : ℝ) + β ≠ 0 := by linarith
  have hβ : Optimization.ellipsoidalConeUpdateDepth w U δ η = β := by
    rw [Optimization.ellipsoidalConeUpdateDepth_def, hsqrt]
  have hb : Optimization.ellipsoidCutStepDir (Matrix.diagonal w)
      (Optimization.ellipsoidalConeUpdateDir U δ) = ![4, 0] := by
    rw [Optimization.ellipsoidCutStepDir_def, hsqrt, hdir]
    ext i; fin_cases i <;> simp [w, Matrix.mulVec_diagonal]; field_simp [hd₁_pos.ne']; norm_num
  set a₀ : ℝ := 4 * (1 + 2 * β) / 3
  have ha : Optimization.ellipsoidalConeUpdateCenter 2 w U δ η = ![a₀, 0] := by
    rw [Optimization.ellipsoidalConeUpdateCenter_def, Optimization.ellipsoidCutCenter_def, hβ, hb]
    ext i; fin_cases i <;> simp [a₀]; ring
  set n₀ : ℝ := (64 / 9) * (1 - β) ^ 2; set n₁ : ℝ := (4 / 3) * (1 - β ^ 2) * 16
  have hN : Optimization.ellipsoidalConeUpdateMatrix 2 w U δ η = Matrix.diagonal ![n₀, n₁] := by
    rw [Optimization.ellipsoidalConeUpdateMatrix_def, Optimization.ellipsoidCutMatrix_of_two_le
      (by norm_num), hβ, hb]
    ext i j; fin_cases i <;> fin_cases j
    · suffices ((2 : ℝ) ^ 2 / ((2 : ℝ) ^ 2 - 1) * (1 - β ^ 2)) *
          (16 - 2 * (1 + 2 * β) / ((2 + 1) * (1 + β)) * (4 * 4)) = n₀ by
        simpa [w, n₀] using this
      dsimp only [n₀]; field_simp [hβ1_ne]; ring
    · simp [w]
    · simp [w]
    · suffices ((2 : ℝ) ^ 2 / ((2 : ℝ) ^ 2 - 1) * (1 - β ^ 2)) * 16 = n₁ by
        simpa [w, n₁] using this
      dsimp only [n₁]; ring
  have hdiag_lin : a₀ ^ 2 - n₀ = -16 / 3 + 64 / 3 * β := by dsimp [a₀, n₀]; ring
  have hN_pd : (Optimization.ellipsoidalConeUpdateMatrix 2 w U δ η).PosDef :=
    Optimization.posDef_ellipsoidalConeUpdateMatrix (by norm_num) hw (by norm_num [η])
      (by rw [hq]; positivity) (by rw [hsqrt]; simp [η]; linarith)
  set N := Optimization.ellipsoidalConeUpdateMatrix 2 w U δ η
  set a := Optimization.ellipsoidalConeUpdateCenter 2 w U δ η
  set V := Optimization.coneEigenMatrix hN_pd a
  set w' := Optimization.ellipsoidalConeUpdateWeights 2 w U δ η
  have hV_eq : Optimization.ellipsoidalConeUpdateBasis 2 w U δ η = V := by
    dsimp only [U]; rw [Optimization.ellipsoidalConeUpdateBasis_eq hN_pd, Matrix.one_mul]
  have hV_orth : Vᵀ * V = 1 := Optimization.coneEigenMatrix_orthogonal hN_pd a
  have hV_mul_orth : V * Vᵀ = 1 := by
    have hd : V.det * V.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hV_orth
    rw [← Matrix.inv_eq_left_inv hV_orth]
    exact Matrix.mul_nonsing_inv V (isUnit_iff_exists_inv.mpr ⟨V.det, hd⟩)
  set v₀ : Fin 3 → ℝ := V.col 0
  set μ₂ : ℝ := (Optimization.isHermitian_coneLiftMatrix hN_pd.isHermitian a).eigenvaluesInc
    ⟨2, by rw [Fintype.card_fin]; omega⟩
  have hv0_eig : Optimization.coneLiftMatrix N a *ᵥ v₀ = μ₂ • v₀ :=
    coneLiftMatrix_mulVec_coneEigenMatrix_col0 hN_pd a
  have hv0_0_le : v₀ 0 ≤ 1 := by
    have hdot : v₀ ⬝ᵥ v₀ = 1 := by
      simpa [v₀, Matrix.mul_apply, dotProduct] using congrFun (congrFun hV_orth 0) 0
    have hsq : (v₀ 0) ^ 2 + (v₀ 1) ^ 2 + (v₀ 2) ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hdot
    nlinarith [sq_nonneg (v₀ 1), sq_nonneg (v₀ 2)]
  have h1s : (1 : Fin 3) = Fin.succ 0 := rfl; have h2s : (2 : Fin 3) = Fin.succ 1 := rfl
  have hm : Optimization.coneLiftMatrix N a 0 0 = 1 ∧
      Optimization.coneLiftMatrix N a 0 1 = a₀ ∧ Optimization.coneLiftMatrix N a 0 2 = 0 ∧
      Optimization.coneLiftMatrix N a 1 0 = a₀ ∧
      Optimization.coneLiftMatrix N a 1 1 = a₀ ^ 2 - n₀ ∧
      Optimization.coneLiftMatrix N a 1 2 = 0 := by
    simp only [Optimization.coneLiftMatrix_def, ha, hN, Matrix.of_apply, h1s, h2s,
      Fin.cases_zero, Fin.cases_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.diagonal_apply_eq]
    refine ⟨trivial, trivial, trivial, trivial, by ring, by simp⟩
  have hrow0 : v₀ 0 + a₀ * v₀ 1 = μ₂ * v₀ 0 := by
    have h0 := congrFun hv0_eig 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hm.1, hm.2.1, hm.2.2.1] at h0
    simpa using h0
  have hrow1 : a₀ * v₀ 0 + (a₀ ^ 2 - n₀) * v₀ 1 = μ₂ * v₀ 1 := by
    have h1 := congrFun hv0_eig 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hm.2.2.2.1, hm.2.2.2.2.1,
      hm.2.2.2.2.2] at h1; simpa using h1
  set y : Fin 3 → ℝ := Vᵀ *ᵥ c.ofLp
  have hy0_eq : y 0 = v₀ 0 * c 0 + v₀ 1 * c 1 := by
    change (∑ i : Fin 3, V i 0 * c.ofLp i) = V 0 0 * c 0 + V 1 0 * c 1
    rw [Fin.sum_univ_three, show c.ofLp 2 = 0 by simp [c], mul_zero, add_zero]
  have hy0_sq : (y 0) ^ 2 < 0.0001 :=
    hy0_eq ▸ abs_lin_lt_of_coneLift_quad (by dsimp [a₀]; linarith)
    (by dsimp [a₀]; linarith) (by rw [hdiag_lin]; linarith) (by rw [hdiag_lin]; linarith)
    (Optimization.coneEigenMatrix_zero_zero_pos hN_pd a) hv0_0_le
    (Optimization.one_le_coneLiftMatrix_eigenvaluesInc_last hN_pd.isHermitian a)
    hrow0 hrow1 (by simp [c, hc1_neg]) (by simpa [c] using hc_y1) (by simpa [c] using hc_y2)
  have hnorm_y : (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 = ‖c‖ ^ 2 := by
    have hdot : y ⬝ᵥ y = c.ofLp ⬝ᵥ c.ofLp := calc
      (Vᵀ *ᵥ c.ofLp) ⬝ᵥ (Vᵀ *ᵥ c.ofLp) = c.ofLp ⬝ᵥ (V *ᵥ (Vᵀ *ᵥ c.ofLp)) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      _ = c.ofLp ⬝ᵥ c.ofLp := by rw [Matrix.mulVec_mulVec, hV_mul_orth, Matrix.one_mulVec]
    have hcn : c.ofLp ⬝ᵥ c.ofLp = ‖c‖ ^ 2 := by rw [norm_sq_eq_sum_sq c]; simp [dotProduct, sq]
    rw [hcn] at hdot; simpa [dotProduct, Fin.sum_univ_three, sq, add_assoc] using hdot
  have hw'_pos : ∀ i : Fin 2, 0 < w' i :=
    Optimization.ellipsoidalConeUpdateWeights_pos (by norm_num) hw (by norm_num [η])
      (by rw [hq]; positivity) (by rw [hsqrt]; simp [η]; linarith)
  have hN_tr : n₀ + n₁ < 29 := by
    have hn0 : n₀ < 7.5 := by dsimp [n₀]; nlinarith only [hβ_lo, hβ_hi]
    have hn1 : n₁ ≤ 64 / 3 := by dsimp [n₁]; nlinarith only [sq_nonneg β]
    linarith
  have hw'_lt : w' 0 < 29 ∧ w' 1 < 29 := by
    have hnt : N.trace = n₀ + n₁ := by
      rw [show N = Matrix.diagonal ![n₀, n₁] from hN, Matrix.trace_diagonal, Fin.sum_univ_two]
      rfl
    have htr : w' 0 + w' 1 = n₀ + n₁ := by
      simpa [w', Optimization.ellipsoidalConeUpdateWeights_def, hnt] using
        sum_eigenvaluesInc_fin_two hN_pd.isHermitian
    exact ⟨by linarith [hw'_pos 1], by linarith [hw'_pos 0]⟩
  refine ⟨hc_mem, fun hc_mem' ↦ ?_⟩
  rw [hV_eq, Optimization.mem_ellipsoidalCone_iff] at hc_mem'
  have hquad := hc_mem'.2; rw [diag_inv_fin2 hw'_pos] at hquad
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Fin.tail] at hquad
  change y 1 * ((w' 0)⁻¹ * y 1) + y 2 * ((w' 1)⁻¹ * y 2) ≤ (y 0) ^ 2 at hquad
  have htail : ∀ (i : Fin 2) (yi : ℝ), yi ^ 2 / 29 ≤ yi * ((w' i)⁻¹ * yi) := fun i yi ↦ by
    rw [show yi * ((w' i)⁻¹ * yi) = (w' i)⁻¹ * yi ^ 2 by ring,
      show yi ^ 2 / 29 = (29 : ℝ)⁻¹ * yi ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (hw'_pos i) (by fin_cases i <;> [exact hw'_lt.1.le; exact hw'_lt.2.le]))
      (sq_nonneg _)
  have hcsq : 0.007 < ‖c‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [c, Fin.sum_univ_three]; linarith
  linarith [hquad, add_le_add (htail 0 (y 1)) (htail 1 (y 2)),
    show (0.0069 : ℝ) < (y 1) ^ 2 + (y 2) ^ 2 by linarith, hy0_sq]

/-- **Erratum 2b (`lemma:cone_update_general`, `Proof_Appendix.tex:688`)**: explicit `p = 3`
(`m = 2`) counterexample showing that intersecting with the unscaled half-space `δ' c ≥ -η` fails
to remain inside the updated ellipsoidal cone. -/
theorem not_lemma_cone_update_general_unscaled :
    let w : Fin 2 → ℝ := ![16, 16]; let U : Matrix (Fin 3) (Fin 3) ℝ := 1; let η : ℝ := 1 / 10
    let δ : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
    let c : EuclideanSpace ℝ (Fin 3) := !₂[1 / 40, -1 / 10, 0]
    (∀ i, 0 < w i) ∧ Uᵀ * U = 1 ∧ 0 ≤ η ∧
      η ≤ Real.sqrt (Optimization.ellipsoidalConeUpdateDir U δ ⬝ᵥ
        (Matrix.diagonal w *ᵥ Optimization.ellipsoidalConeUpdateDir U δ)) / (2 * 2) ∧
      ⟪δ, WithLp.toLp 2 (U.col 0)⟫_ℝ ≤ 0 ∧
      c ∈ Optimization.ellipsoidalCone (Matrix.diagonal w) U ∧ -η ≤ ⟪δ, c⟫_ℝ ∧
      c ∉ Optimization.ellipsoidalCone
        (Matrix.diagonal (Optimization.ellipsoidalConeUpdateWeights 2 w U δ η))
        (Optimization.ellipsoidalConeUpdateBasis 2 w U δ η) := by
  intro w U η δ c
  obtain ⟨hc_mem, hnot⟩ := not_mem_coneUpdate_16_witness (d₁ := 1) (c₀ := 1 / 40) (c₁ := -1 / 10)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hdir : Optimization.ellipsoidalConeUpdateDir U δ = ![1, 0] := by
    ext i; fin_cases i <;> simp [Optimization.ellipsoidalConeUpdateDir_def, U, δ, Fin.tail]
  have hsqrt : Real.sqrt (Optimization.ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ Optimization.ellipsoidalConeUpdateDir U δ)) = 4 := by
    rw [hdir]; norm_num [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, w]
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [w], by simp [U], by norm_num [η],
    by rw [hsqrt]; norm_num [η], ?_, hc_mem, ?_, hnot⟩
  · simp [δ, U, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [η, δ, c, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- **Erratum 2b (`lemma:properties_robust_update`, `OPL_Section_5.tex:55`)**: consistent
`d = 4, p = 3` unit-sphere witness `c⋆ ∈ S^3` with `0 < ⟪δ, c⋆⟫_ℝ` and residual
`‖r‖ = 40 / 401 ≤ η = 1 / 10` whose projection onto `Δ = ℝ^3 × {0}` violates `0 ≤ ⟪δ, Π_Δ(c⋆)⟫`,
satisfies `-η ≤ ⟪Π_Δ(δ), Π_Δ(c⋆)⟫`, lies in `E(16 I_2, I_3)`, and falls outside the updated cone
`E(diag(w'), V)`. -/
theorem not_lemma_properties_robust_update_unscaled :
    let w : Fin 2 → ℝ := ![16, 16]; let U : Matrix (Fin 3) (Fin 3) ℝ := 1; let η : ℝ := 1 / 10
    let cStar : EuclideanSpace ℝ (Fin 4) := !₂[1 / 48, -1 / 12, 0, Real.sqrt (2287 / 2304)]
    let δ : EuclideanSpace ℝ (Fin 4) := !₂[0, 399 / 401, 0, 40 / 401]
    let cProj : EuclideanSpace ℝ (Fin 3) := !₂[cStar 0, cStar 1, cStar 2]
    let δProj : EuclideanSpace ℝ (Fin 3) := !₂[δ 0, δ 1, δ 2]
    cStar ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧ ‖δ‖ = 1 ∧
      ‖δ - !₂[δ 0, δ 1, δ 2, 0]‖ = 40 / 401 ∧ (40 : ℝ) / 401 ≤ η ∧
      0 < ⟪δ, cStar⟫_ℝ ∧ ⟪δ, !₂[cStar 0, cStar 1, cStar 2, 0]⟫_ℝ < 0 ∧
      cProj ∈ Optimization.ellipsoidalCone (Matrix.diagonal w) U ∧ -η ≤ ⟪δProj, cProj⟫_ℝ ∧
      cProj ∉ Optimization.ellipsoidalCone
        (Matrix.diagonal (Optimization.ellipsoidalConeUpdateWeights 2 w U δProj η))
        (Optimization.ellipsoidalConeUpdateBasis 2 w U δProj η) := by
  intro w U η cStar δ cProj δProj
  have hcStar_sq : ‖cStar‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [cStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2287 / 2304)]; norm_num
  have hδ_norm : ‖δ‖ = 1 := by
    have hsq : ‖δ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [δ]; norm_num
    nlinarith [norm_nonneg δ]
  have hr_norm : ‖δ - !₂[δ 0, δ 1, δ 2, 0]‖ = 40 / 401 := by
    have hsq : ‖δ - !₂[δ 0, δ 1, δ 2, 0]‖ ^ 2 = (40 / 401) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [δ]
    nlinarith [norm_nonneg (δ - !₂[δ 0, δ 1, δ 2, 0])]
  have hδcStar : 0 < ⟪δ, cStar⟫_ℝ := by
    have hinner : ⟪δ, cStar⟫_ℝ =
        -(399 / 401) * (1 / 12) + (40 / 401) * Real.sqrt (2287 / 2304) := by
      simp [δ, cStar, PiLp.inner_apply, Fin.sum_univ_four]; ring
    have hsqrt_lb : (333 / 400 : ℝ) < Real.sqrt (2287 / 2304) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 333 / 400)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hinner]; nlinarith
  have hcProj_eq : cProj = !₂[1 / 48, -1 / 12, 0] := by ext i; fin_cases i <;> simp [cProj, cStar]
  have hδProj_eq : δProj = !₂[0, 399 / 401, 0] := by ext i; fin_cases i <;> simp [δProj, δ]
  obtain ⟨hcProj_mem, hnot⟩ := not_mem_coneUpdate_16_witness (d₁ := 399 / 401) (c₀ := 1 / 48)
    (c₁ := -1 / 12) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [← hcProj_eq] at hcProj_mem; rw [← hcProj_eq, ← hδProj_eq] at hnot
  refine ⟨mem_sphere_zero_iff_norm.2 (by nlinarith [norm_nonneg cStar]), hδ_norm, hr_norm,
    by norm_num [η], hδcStar, ?_, hcProj_mem, ?_, hnot⟩
  · simp [δ, cStar, PiLp.inner_apply, Fin.sum_univ_four]; norm_num
  · simp [η, δProj, cProj, δ, cStar, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

private lemma ellipsoidalConeUpdate_eq_of_dir_eq {m : ℕ} {w : Fin m → ℝ}
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {δ₁ δ₂ : EuclideanSpace ℝ (Fin (m + 1))} {η : ℝ}
    (hdir : Optimization.ellipsoidalConeUpdateDir U δ₁ =
      Optimization.ellipsoidalConeUpdateDir U δ₂) :
    Optimization.ellipsoidalConeUpdateWeights m w U δ₁ η =
        Optimization.ellipsoidalConeUpdateWeights m w U δ₂ η ∧
      Optimization.ellipsoidalConeUpdateBasis m w U δ₁ η =
        Optimization.ellipsoidalConeUpdateBasis m w U δ₂ η := by
  have hdepth : Optimization.ellipsoidalConeUpdateDepth w U δ₁ η =
      Optimization.ellipsoidalConeUpdateDepth w U δ₂ η := by
    simp [Optimization.ellipsoidalConeUpdateDepth_def, hdir]
  have hmat : Optimization.ellipsoidalConeUpdateMatrix m w U δ₁ η =
      Optimization.ellipsoidalConeUpdateMatrix m w U δ₂ η := by
    simp [Optimization.ellipsoidalConeUpdateMatrix_def, hdir, hdepth]
  have hcen : Optimization.ellipsoidalConeUpdateCenter m w U δ₁ η =
      Optimization.ellipsoidalConeUpdateCenter m w U δ₂ η := by
    simp [Optimization.ellipsoidalConeUpdateCenter_def, hdir, hdepth]
  refine ⟨funext fun i ↦ ?_, ?_⟩
  · simp [Optimization.ellipsoidalConeUpdateWeights_def, hmat]
  · simp [Optimization.ellipsoidalConeUpdateBasis_def, hmat, hcen]

/-- **Erratum 2b (`lemma:properties_robust_update`, ray-scaled guard failure)**: even when
`cStar ∈ C(I_{t+1})`, `‖r_t^π‖ = 40 / 401 ≤ η = ε / (2 d)`, `ε^2 < uᵀ diag(w) u`, and
`Π_B(cStar) ∈ E(16 I_2, I_3)`, `cStar` violates the ray-scaled guard
`-(η (Uᵀ cProj)₀) ≤ ⟪projVec B δ, cStar⟫_ℝ` needed by `lemma_properties_robust_update_ray_scaled`
and falls outside the updated cone `E(diag(w'), V)`. -/
theorem not_lemma_properties_robust_update_ray_scaled_guard :
    let d : ℕ := 4; let p : ℕ := 3; let ε : ℝ := 4 / 5; let η : ℝ := 1 / 10
    let w : Fin 2 → ℝ := ![16, 16]; let U : Matrix (Fin 3) (Fin 3) ℝ := 1
    let B : Fin 3 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i.castSucc 1
    let cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      ⟨!₂[1 / 48, -1 / 12, 0, Real.sqrt (2287 / 2304)], by
        have hsq : ‖(!₂[(1 : ℝ) / 48, -1 / 12, 0, Real.sqrt (2287 / 2304)] :
            EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2287 / 2304)]
          norm_num
        rw [mem_sphere_zero_iff_norm]
        nlinarith [norm_nonneg (!₂[(1 : ℝ) / 48, -1 / 12, 0, Real.sqrt (2287 / 2304)] :
          EuclideanSpace ℝ (Fin 4))]⟩
    let xPi : EuclideanSpace ℝ (Fin 4) := !₂[0, 399 / 401, 0, 40 / 401]
    let X : Set (EuclideanSpace ℝ (Fin 4)) := {0, xPi}
    let f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := id
    let h_next : OnlineHistory 4 4 1 :=
      { pastFeasible := fun _ ↦ X, pastContext := fun _ ↦ f, pastChosen := fun _ ↦ xPi
        pastOptimal := fun _ ↦ 0, currFeasible := X, currContext := f }
    let δ := effectiveDiff f xPi 0
    let cProj := WithLp.toLp 2 (projCoords B cStar.1)
    let δ_sub := WithLp.toLp 2 (projCoords B δ)
    let u := Optimization.ellipsoidalConeUpdateDir U δ_sub
    η ≤ ε / (2 * d) ∧
      xPi ∈ forwardOptSet (∑ i : Fin p, U.col 0 i • B i) X f ∧
      cStar ∈ onlineKnowledgeSet Set.univ h_next ∧
      ‖δ - projVec B δ‖ ≤ η ∧
      ε ^ 2 < u ⬝ᵥ (Matrix.diagonal w *ᵥ u) ∧
      cProj ∈ Optimization.ellipsoidalCone (Matrix.diagonal w) U ∧
      ¬ (-(η * (Uᵀ *ᵥ cProj.ofLp) 0) ≤ ⟪projVec B δ, cStar.1⟫_ℝ) ∧
      cProj ∉ Optimization.ellipsoidalCone
        (Matrix.diagonal (Optimization.ellipsoidalConeUpdateWeights 2 w U δ_sub η))
        (Optimization.ellipsoidalConeUpdateBasis 2 w U δ_sub η) := by
  intro d p ε η w U B cStar xPi X f h_next δ cProj δ_sub u
  have hxPi_norm : ‖xPi‖ = 1 := by
    have hsq : ‖xPi‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum_sq, Fin.sum_univ_four]; simp [xPi]; norm_num
    nlinarith [norm_nonneg xPi]
  have hδ_eq : δ = xPi := by simp [δ, f, effectiveDiff_def, hxPi_norm]
  have hcProj_eq : cProj = !₂[1 / 48, -1 / 12, 0] := by
    ext i; fin_cases i <;>
      simp [cProj, projCoords_apply, B, cStar, EuclideanSpace.inner_single_left]
  have hδsub_eq : δ_sub = !₂[0, 399 / 401, 0] := by
    ext i; fin_cases i <;>
      simp [δ_sub, hδ_eq, projCoords_apply, B, xPi, EuclideanSpace.inner_single_left]
  have hproj_eq : projVec B δ = !₂[0, 399 / 401, 0, 0] := by
    ext j; rw [projVec_def]
    fin_cases j <;>
      simp [hδ_eq, projCoords_apply, B, xPi, Fin.sum_univ_three, EuclideanSpace.single,
        EuclideanSpace.inner_single_left]
  have hu_eq : u = ![399 / 401, 0] := by
    ext i; fin_cases i <;>
      simp [u, Optimization.ellipsoidalConeUpdateDir_def, U, hδsub_eq]
  have hcStar_inner : 0 < ⟪xPi, cStar.1⟫_ℝ := by
    have hin : ⟪xPi, cStar.1⟫_ℝ =
        -(399 / 401) * (1 / 12) + (40 / 401) * Real.sqrt (2287 / 2304) := by
      simp [xPi, cStar, PiLp.inner_apply, Fin.sum_univ_four]; ring
    have hsqrt_lb : (333 / 400 : ℝ) < Real.sqrt (2287 / 2304) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 333 / 400)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hin]; nlinarith
  obtain ⟨hcProj_mem, hnot⟩ := not_mem_coneUpdate_16_witness (d₁ := 399 / 401) (c₀ := 1 / 48)
    (c₁ := -1 / 12) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [← hcProj_eq] at hcProj_mem; rw [← hcProj_eq, ← hδsub_eq] at hnot
  refine ⟨by norm_num [η, ε, d], ?_, ?_, ?_, ?_, hcProj_mem, ?_, hnot⟩
  · rw [mem_forwardOptSet_iff]; refine ⟨Or.inr rfl, fun y hy ↦ ?_⟩
    have haxis : (∑ i : Fin p, U.col 0 i • B i) = !₂[1, 0, 0, 0] := by
      dsimp only [p]
      ext j; fin_cases j <;>
        simp [U, B, Fin.sum_univ_three, EuclideanSpace.single]
    rw [haxis]
    rcases Set.mem_insert_iff.1 hy with rfl | hy'
    · simp [f, xPi, PiLp.inner_apply, Fin.sum_univ_four]
    · rw [Set.mem_singleton_iff.1 hy']
  · rw [mem_onlineKnowledgeSet_iff]; refine ⟨Set.mem_univ _, fun s y hy ↦ ?_⟩
    rcases Set.mem_insert_iff.1 hy with rfl | hy'
    · exact le_rfl
    · rw [Set.mem_singleton_iff.1 hy']
      simp [h_next, f, hcStar_inner.le]
  · have hr_sq : ‖δ - projVec B δ‖ ^ 2 = (40 / 401) ^ 2 := by
      rw [norm_sq_eq_sum_sq, Fin.sum_univ_four, hproj_eq, hδ_eq]
      simp [xPi]
    have hr_eq : ‖δ - projVec B δ‖ = 40 / 401 := by nlinarith [norm_nonneg (δ - projVec B δ)]
    rw [hr_eq]; norm_num [η]
  · rw [hu_eq]; norm_num [w, ε, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  · have hin : ⟪projVec B δ, cStar.1⟫_ℝ = -(399 / 401) * (1 / 12) := by
      rw [hproj_eq]; simp [cStar, PiLp.inner_apply, Fin.sum_univ_four]; ring
    have hlhs : -(η * (Uᵀ *ᵥ cProj.ofLp) 0) = -(1 / 480 : ℝ) := by
      simp [η, U, hcProj_eq]; norm_num
    rw [hin, hlhs]; linarith

/-- **Erratum 2b (`ProjectedCones`)**: Algorithm 4's
`ConeUpdate` transition breaks the subspace cone-containment invariant `Π_{Δ_t}(C(I_{t+1})) ⊆
E(W_{t+1}, U_{t+1})` even when `η = ε / (2 d)` and every standing hypothesis holds: at `d = 4,
m = 2` (`p = 3`), `ε = 4/5`, `η = 1/10`, starting from a valid active `ProjectedConesState 4`
containing `Π_B(C(I_t))` and `cStar ∈ C(I_{t+1})`, `projectedConesStep` executes `ConeUpdate` and
produces `(W', U')` with `Π_B(cStar) ∉ E(diag W', U')`. -/
theorem not_projectedConesStep_invariant :
    let d : ℕ := 4; let n : ℕ := 4; let ε : ℝ := 4 / 5; let η : ℝ := 1 / 10
    have hd : 2 ≤ d := by decide
    have hε : 0 < ε := by norm_num
    have hη0 : 0 < η := by norm_num
    have hη : η ≤ ε / (2 * d) := by norm_num [η, ε, d]
    let B : Fin 3 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i.castSucc 1
    have hb : Orthonormal ℝ B := by
      rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
        simp [B, EuclideanSpace.inner_single_left]
    have hg_unit : ∀ i, ‖B i‖ = 1 := fun i ↦ hb.1 i
    have hg_span : ∀ i, B i ∈ Submodule.span ℝ (Set.range B) :=
      fun i ↦ Submodule.subset_span ⟨i, rfl⟩
    let w : Fin 2 → ℝ := ![16, 16]
    have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
    let s : ProjectedConesState 4 :=
      { core := .active 2 (by decide) B hb B hg_unit hg_span hb.linearIndependent w hw 1
          (by simp)
        subUpdates := 3, coneUpdates := 0 }
    let xPi : EuclideanSpace ℝ (Fin 4) := !₂[-1 / 2000, 399 / 401, 0, 39 / 401]
    let X : Set (EuclideanSpace ℝ (Fin 4)) := {0, xPi}
    let f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := id
    let cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      ⟨!₂[1 / 48, -1 / 12, 0, Real.sqrt (2287 / 2304)], by
        have hsq : ‖(!₂[(1 : ℝ) / 48, -1 / 12, 0, Real.sqrt (2287 / 2304)] :
            EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2287 / 2304)]
          norm_num
        rw [mem_sphere_zero_iff_norm]
        nlinarith [norm_nonneg (!₂[(1 : ℝ) / 48, -1 / 12, 0, Real.sqrt (2287 / 2304)] :
          EuclideanSpace ℝ (Fin 4))]⟩
    let h_next : OnlineHistory 4 4 1 :=
      { pastFeasible := fun _ ↦ X, pastContext := fun _ ↦ f, pastChosen := fun _ ↦ xPi
        pastOptimal := fun _ ↦ 0, currFeasible := X, currContext := f }
    let s' := projectedConesStep hd ε η hε hη0 hη s f xPi 0
    IsBoundedCompact n X ∧ IsUnitLipschitz f ∧
      xPi ∈ forwardOptSet (projectedConesProxyCost hd s).1 X f ∧
      0 ∈ forwardOptSet cStar.1 X f ∧
      cStar ∈ onlineKnowledgeSet Set.univ h_next ∧
      WithLp.toLp 2 (projCoords B cStar.1) ∈ Optimization.ellipsoidalCone (Matrix.diagonal w) 1 ∧
      match s'.core with
      | .empty => False
      | .active m' _ B' _ _ _ _ _ w' _ rot' _ =>
          m' = 2 ∧ s'.subUpdates = 3 ∧ s'.coneUpdates = 1 ∧
            WithLp.toLp 2 (projCoords B' cStar.1) ∉
              Optimization.ellipsoidalCone (Matrix.diagonal w') rot' := by
  intro d n ε η hd hε hη0 hη B hb hg_unit hg_span w hw s xPi X f cStar h_next s'
  have hxPi_sq_lt : ‖xPi‖ ^ 2 < 1 := by
    rw [norm_sq_eq_sum_sq, Fin.sum_univ_four]; simp [xPi]; norm_num
  have hxPi_sq_gt : (99 / 100 : ℝ) < ‖xPi‖ ^ 2 := by
    rw [norm_sq_eq_sum_sq, Fin.sum_univ_four]; simp [xPi]; norm_num
  have hxPi_sq_gt_d1 : (399 / 401 : ℝ) ^ 2 ≤ ‖xPi‖ ^ 2 := by
    rw [norm_sq_eq_sum_sq, Fin.sum_univ_four]; simp [xPi]; norm_num
  have hxPi_lt : ‖xPi‖ < 1 := by nlinarith [norm_nonneg xPi]
  have hxPi_pos : 0 < ‖xPi‖ := by nlinarith [norm_nonneg xPi]
  have hxPi_ge_d1 : 399 / 401 ≤ ‖xPi‖ := by nlinarith [norm_nonneg xPi]
  have hX : IsBoundedCompact n X := isBoundedCompact_pair (by
    rw [zero_sub, norm_neg]; exact hxPi_lt.le)
  have hf : IsUnitLipschitz f := isUnitLipschitz_iff.2 LipschitzWith.id
  have hcStar_inner : 0 < ⟪xPi, cStar.1⟫_ℝ := by
    have hin : ⟪xPi, cStar.1⟫_ℝ =
        -(1 / 2000) * (1 / 48) - (399 / 401) * (1 / 12) +
          (39 / 401) * Real.sqrt (2287 / 2304) := by
      simp [xPi, cStar, PiLp.inner_apply, Fin.sum_univ_four]; ring
    have hsqrt_lb : (47 / 48 : ℝ) < Real.sqrt (2287 / 2304) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 47 / 48)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hin]; nlinarith
  have hproxy : (projectedConesProxyCost hd s).1 = !₂[1, 0, 0, 0] := by
    dsimp only [s]; rw [projectedConesProxyCost_active]
    ext j; fin_cases j <;> simp [B, Fin.sum_univ_three, EuclideanSpace.single]
  have hxPi_opt : xPi ∈ forwardOptSet (projectedConesProxyCost hd s).1 X f := by
    rw [mem_forwardOptSet_iff]; refine ⟨Or.inr rfl, fun y hy ↦ ?_⟩
    rw [hproxy]
    rcases Set.mem_insert_iff.1 hy with rfl | hy'
    · simp [f, xPi, PiLp.inner_apply, Fin.sum_univ_four]; norm_num
    · rw [Set.mem_singleton_iff.1 hy']
  have hx0_opt : 0 ∈ forwardOptSet cStar.1 X f := by
    rw [mem_forwardOptSet_iff]; refine ⟨Or.inl rfl, fun y hy ↦ ?_⟩
    rcases Set.mem_insert_iff.1 hy with rfl | hy'
    · exact le_rfl
    · rw [Set.mem_singleton_iff.1 hy']; simp [f, hcStar_inner.le]
  have hcStar_mem : cStar ∈ onlineKnowledgeSet Set.univ h_next := by
    rw [mem_onlineKnowledgeSet_iff]; refine ⟨Set.mem_univ _, fun k y hy ↦ ?_⟩
    rcases Set.mem_insert_iff.1 hy with rfl | hy'
    · exact le_rfl
    · rw [Set.mem_singleton_iff.1 hy']; simp [h_next, f, hcStar_inner.le]
  set δ := effectiveDiff f xPi 0
  have hδ_eq : δ = ‖xPi‖⁻¹ • xPi := by simp [δ, f, effectiveDiff_def]
  have hr_le : ‖δ - projVec B δ‖ ≤ η := by
    have hr_eq : δ - projVec B δ = !₂[0, 0, 0, ‖xPi‖⁻¹ * (39 / 401)] := by
      ext j; rw [hδ_eq, projVec_def]
      fin_cases j <;>
        simp [projCoords_apply, B, xPi, Fin.sum_univ_three, EuclideanSpace.single,
          EuclideanSpace.inner_single_left]
    have hr_sq : ‖δ - projVec B δ‖ ^ 2 ≤ η ^ 2 := by
      rw [hr_eq, norm_sq_eq_sum_sq, Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      rw [mul_pow, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
      nlinarith [hxPi_sq_gt, show (39 / 401 : ℝ) ^ 2 ≤ η ^ 2 * (99 / 100) by norm_num [η]]
    nlinarith [norm_nonneg (δ - projVec B δ)]
  set d₁ : ℝ := (399 / 401) / ‖xPi‖
  have hδsub_eq : WithLp.toLp 2 (projCoords B δ) =
      !₂[‖xPi‖⁻¹ * (-1 / 2000), d₁, 0] := by
    ext i; fin_cases i <;>
      simp [hδ_eq, projCoords_apply, B, xPi, d₁, div_eq_inv_mul, EuclideanSpace.inner_single_left,
        mul_comm]
  have hdir_eq : Optimization.ellipsoidalConeUpdateDir (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (WithLp.toLp 2 (projCoords B δ)) = ![d₁, 0] := by
    ext i; fin_cases i <;>
      simp [Optimization.ellipsoidalConeUpdateDir_def, hδsub_eq, Fin.tail]
  have hd₁_lo : 399 / 401 ≤ d₁ := by
    dsimp only [d₁]; rw [le_div_iff₀ hxPi_pos]; nlinarith
  have hd₁_hi : d₁ ≤ 1 := by
    dsimp only [d₁]; rw [div_le_one hxPi_pos]; exact hxPi_ge_d1
  have hq : ε ^ 2 <
      Optimization.ellipsoidalConeUpdateDir (1 : Matrix (Fin 3) (Fin 3) ℝ)
        (WithLp.toLp 2 (projCoords B δ)) ⬝ᵥ
      (Matrix.diagonal w *ᵥ
        Optimization.ellipsoidalConeUpdateDir (1 : Matrix (Fin 3) (Fin 3) ℝ)
          (WithLp.toLp 2 (projCoords B δ))) := by
    rw [hdir_eq]
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, w, mul_zero, add_zero]
    dsimp only [ε]
    nlinarith [hd₁_lo, show (4 / 5 : ℝ) ^ 2 < 16 * (399 / 401 : ℝ) ^ 2 by norm_num]
  obtain ⟨hw', hrot', hs'_eq⟩ := projectedConesStep_active_coneUpdate_eq hd (by decide : 2 + 1 ≤ 4)
    (by decide : 1 ≤ 2) B hb B hg_unit hg_span hb.linearIndependent w hw 1 (by simp) 3 0 ε η hε
    hη0 hη f xPi 0 hr_le hq
  have hcProj_eq : WithLp.toLp 2 (projCoords B cStar.1) = !₂[1 / 48, -1 / 12, 0] := by
    ext i; fin_cases i <;> simp [projCoords_apply, B, cStar, EuclideanSpace.inner_single_left]
  obtain ⟨hcProj_mem, hnot⟩ := not_mem_coneUpdate_16_witness (c₀ := 1 / 48) (c₁ := -1 / 12)
    hd₁_lo hd₁_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hdir2 : Optimization.ellipsoidalConeUpdateDir (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (WithLp.toLp 2 (projCoords B δ)) =
      Optimization.ellipsoidalConeUpdateDir (1 : Matrix (Fin 3) (Fin 3) ℝ) !₂[0, d₁, 0] := by
    rw [hdir_eq]; ext i; fin_cases i <;>
      simp [Optimization.ellipsoidalConeUpdateDir_def, Fin.tail]
  obtain ⟨hw_eq, hrot_eq⟩ := ellipsoidalConeUpdate_eq_of_dir_eq (w := w) (η := η) hdir2
  rw [← hcProj_eq] at hcProj_mem hnot
  refine ⟨hX, hf, hxPi_opt, hx0_opt, hcStar_mem, hcProj_mem, ?_⟩
  change match s'.core with
    | .empty => False
    | .active m' _ B' _ _ _ _ _ w' _ rot' _ =>
        m' = 2 ∧ s'.subUpdates = 3 ∧ s'.coneUpdates = 1 ∧
          WithLp.toLp 2 (projCoords B' cStar.1) ∉
            Optimization.ellipsoidalCone (Matrix.diagonal w') rot'
  dsimp only [s', s]
  rw [hs'_eq]
  dsimp only
  rw [hw_eq, hrot_eq]
  exact ⟨rfl, rfl, rfl, hnot⟩

end Errata2b

end Papers.arxiv_2106_14015
