module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Felipe Suarez, "Riemannian
   Perspective on Matrix Factorization", arXiv:2102.00937 (v1), https://arxiv.org/abs/2102.00937.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00937.StrongConvexitySaddles

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Escaping Directions at Critical Points and Strong-Convexity Witnesses

This module formalizes Corollary 6 (`cor:escaping`) and the remaining errata witnesses for
Corollaries 5–6 from Kwangjun Ahn and Felipe Suarez, *Riemannian Perspective on Matrix
Factorization* (`arXiv:2102.00937v1`), under standard Lean axioms:

1. **Escaping directions at critical points (`Corollary 6`, `cor:escaping`)**:
   - `escapingDirection_criticalPoint` proves that at any critical point $p = [X_{\mathrm{p}}]$,
     $D = U_{\mathrm{p}} \sin(\Theta) = \Delta_{\mathrm{p}} \sin(\Theta)$ lies in
     $T_{X_{\mathrm{p}}}\mathrm{Gr}(m, r)$ and satisfies
     $\mathrm{hess}\, f_{\mathrm{full}}(X_{\mathrm{p}})[D, D] = -\mathrm{Tr}[\sin^2(\Theta)\,\Xi]$,
     which is strictly negative whenever $\theta_{i_0} = \pi / 2$ for some $i_0$ (i.e. $p \ne [U]$).
   - `exists_eq_zero_grassmannHess_fFull_at_global_min` witnesses that at the global minimizer
     $p = [U]$ (a critical point where $\theta_i = 0$ for all $i$), $D = 0$ and
     $\mathrm{hess}\, f_{\mathrm{full}}(X_{\mathrm{p}})[D, D] = 0$, so strict negativity requires
     $p \ne [U]$.
2. **Counterexample for $\sigma_{\min}$ exponent and $(I_m - X X^\top) Y$ term (`Corollary 5`)**:
   - `exists_not_strongconvex_missing_square_and_rep` witnesses on $\mathrm{Gr}(2, 1)$ with
     $\sigma = 1 / 10$ that $\sigma_{\min}(\cos^2\phi - \sin^2\phi)$ lacks the square on
     $\sigma_{\min}$, and that replacing a Stiefel representative $U$ by $-U$ in the same
     equivalence class $[U]$ flips the nonzero inner product
     $\langle \mathrm{grad}\, f_{\mathrm{full}}(Y), (I_2 - Y Y^\top) U \rangle$.

## Source correspondence

- `main.tex`, lines 560–600 (Section 4.2, Corollaries 5–6).

## Formalization notes

- In `Corollary 5` (`main.tex`, lines 560–568), $\mu := \sigma_{\min}(\cos^2\phi - \sin^2\phi)$
  omits the square on $\sigma_{\min}$, and $(I_m - X X^\top) Y$ depends on the sign of the
  Stiefel representative $Y \in [Y]$; see `exists_not_strongconvex_missing_square_and_rep`.
- In `Corollary 6` (`main.tex`, lines 579–588), strict negativity
  $-\mathrm{Tr}(\sin^2(\Theta)\,\Xi) < 0$ at a critical point requires $[X] \ne [U]$ (at least one
  $\theta_{i_0} = \pi / 2$); see `exists_eq_zero_grassmannHess_fFull_at_global_min`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2102_00937

private lemma frobenius_norm_sq_eq_trace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-! ### 1. Escaping Directions at Critical Points and Counterexample Witnesses -/

section SaddlesAndErrata

/-- Escaping direction at a critical point: if $p = [X_{\mathrm{p}}]$ satisfies
$\mathrm{grad}\, f_{\mathrm{full}}(X_{\mathrm{p}}) = 0$ for rank $r > 0$, then:
1. every principal angle $\theta_i(p, [U])$ is $0$ or $\pi / 2$;
2. $D := U_{\mathrm{p}} \sin(\Theta)$ equals $\Delta_{\mathrm{p}} \sin(\Theta)$ and lies in
   $T_{X_{\mathrm{p}}}\mathrm{Gr}(m, r)$;
3. $\mathrm{hess}\, f_{\mathrm{full}}(X_{\mathrm{p}})[D, D] = -\mathrm{Tr}[\sin^2(\Theta)\,\Xi]$;
4. whenever $\theta_{i_0} = \pi / 2$ for some $i_0$ (i.e. $p \ne [U]$),
   $\mathrm{hess}\, f_{\mathrm{full}}(X_{\mathrm{p}})[D, D] < 0$. -/
theorem escapingDirection_criticalPoint {m n r : ℕ} (hr : 0 < r)
    (G : GroundTruthSVD m n r) {p : GrassmannQuot m r} (P : PrincipalAlignment G.U p)
    (hgrad : grassmannGrad (fFull G.matrix) P.Xp = 0) :
    let θ := principalAngle p ⟦G.U⟧
    let D : Matrix (Fin m) (Fin r) ℝ := P.Up.1 * Matrix.diagonal (fun i ↦ Real.sin (θ i))
    (∀ i : Fin r, θ i = 0 ∨ θ i = Real.pi / 2) ∧
      D = P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) ∧
      D ∈ tangentSubspace P.Xp.1 ∧
      grassmannHess (fFull G.matrix) P.Xp D =
        -(Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) * P.xi G.σ).trace ∧
      ((∃ i₀ : Fin r, θ i₀ = Real.pi / 2) → grassmannHess (fFull G.matrix) P.Xp D < 0) := by
  intro θ D
  have hang : ∀ i : Fin r, θ i = 0 ∨ θ i = Real.pi / 2 := by
    intro i
    have hi := grassmannGrad_fFull_eq_zero_imp hr G hgrad i
    rwa [P.mk_Xp] at hi
  have hcos_sin0 : ∀ i : Fin r, Real.cos (θ i) * Real.sin (θ i) = 0 := fun i ↦ by
    rcases hang i with h | h <;> simp [h]
  have hXD : P.Xp.1ᵀ * D = 0 := by
    calc P.Xp.1ᵀ * (P.Up.1 * Matrix.diagonal (fun i ↦ Real.sin (θ i)))
        = (P.Xp.1ᵀ * P.Up.1) * Matrix.diagonal (fun i ↦ Real.sin (θ i)) :=
          (Matrix.mul_assoc _ _ _).symm
      _ = Matrix.diagonal (fun i ↦ Real.cos (θ i) * Real.sin (θ i)) := by
          rw [P.align, Matrix.diagonal_mul_diagonal]
      _ = 0 := by ext i j; by_cases hij : i = j <;> simp [hij, hcos_sin0]
  have hD_tan : D ∈ tangentSubspace P.Xp.1 := mem_tangentSubspace_iff.mpr hXD
  have hD_eq_Δsin : D = P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) := by
    calc D = (1 - P.Xp.1 * P.Xp.1ᵀ) * D := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hXD, Matrix.mul_zero, sub_zero]
      _ = ((1 - P.Xp.1 * P.Xp.1ᵀ) * P.Up.1) * Matrix.diagonal (fun i ↦ Real.sin (θ i)) := by
          simp only [D, Matrix.mul_assoc]
      _ = P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) := by
          rw [P.residual, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
          have hsin_idem :
              (fun i ↦ Real.sin (principalAngle p ⟦G.U⟧ i) * Real.sin (θ i)) =
                fun i ↦ Real.sin (θ i) := funext fun i ↦ by
            change Real.sin (θ i) * Real.sin (θ i) = Real.sin (θ i)
            rcases hang i with h | h <;> rw [h] <;> simp
          rw [hsin_idem]
  have hhess : grassmannHess (fFull G.matrix) P.Xp D =
      -(Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) * P.xi G.σ).trace := by
    rw [grassmannHess_fFull_principalAlignment G P hD_tan]
    change (Matrix.diagonal (fun i ↦ Real.cos (θ i)) * (Dᵀ * D) *
          Matrix.diagonal (fun i ↦ Real.cos (θ i)) * P.xi G.σ).trace -
        (Matrix.diagonal (fun i ↦ Real.sin (θ i)) * (P.Δpᵀ * D) * (Dᵀ * P.Δp) *
          Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.xi G.σ).trace = _
    have h1 : Matrix.diagonal (fun i ↦ Real.cos (θ i)) * (Dᵀ * D) *
        Matrix.diagonal (fun i ↦ Real.cos (θ i)) = 0 := by
      have hDc : D * Matrix.diagonal (fun i ↦ Real.cos (θ i)) = 0 := by
        have hd0 : (fun i ↦ Real.sin (θ i) * Real.cos (θ i)) = 0 :=
          funext fun i ↦ by rw [mul_comm, hcos_sin0 i]; rfl
        calc D * Matrix.diagonal (fun i ↦ Real.cos (θ i))
            = P.Up.1 * Matrix.diagonal (fun i ↦ Real.sin (θ i) * Real.cos (θ i)) := by
              simp only [D, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
          _ = 0 := by rw [hd0]; simp
      calc Matrix.diagonal (fun i ↦ Real.cos (θ i)) * (Dᵀ * D) *
            Matrix.diagonal (fun i ↦ Real.cos (θ i))
          = (D * Matrix.diagonal (fun i ↦ Real.cos (θ i)))ᵀ *
              (D * Matrix.diagonal (fun i ↦ Real.cos (θ i))) := by
            simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = 0 := by rw [hDc, Matrix.transpose_zero, Matrix.zero_mul]
    have hΔpD : P.Δpᵀ * D = Matrix.diagonal (fun i ↦ Real.sin (θ i)) := by
      rw [hD_eq_Δsin, ← Matrix.mul_assoc, P.gram_sin]
    have hDtΔp : Dᵀ * P.Δp = Matrix.diagonal (fun i ↦ Real.sin (θ i)) := by
      rw [← Matrix.transpose_transpose P.Δp, ← Matrix.transpose_mul, hΔpD,
        Matrix.diagonal_transpose]
    have h2 : Matrix.diagonal (fun i ↦ Real.sin (θ i)) * (P.Δpᵀ * D) * (Dᵀ * P.Δp) *
        Matrix.diagonal (fun i ↦ Real.sin (θ i)) =
        Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) := by
      rw [hΔpD, hDtΔp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      rcases hang i with h | h <;> simp [h]
    rw [h1, Matrix.zero_mul, Matrix.trace_zero, zero_sub, h2]
  refine ⟨hang, hD_eq_Δsin, hD_tan, hhess, fun ⟨i₀, hi₀⟩ ↦ ?_⟩
  rw [hhess, neg_lt_zero]
  have htr : (Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) * P.xi G.σ).trace =
      ∑ i : Fin r, Real.sin (θ i) ^ 2 * P.xi G.σ i i := by
    simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  rw [htr]
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have hmin_pos : 0 < sigmaMin G.σ hr := by
    rw [sigmaMin_def]
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hne G.σ
    exact hj ▸ G.σ_pos j
  have hσ_nn : ∀ i : Fin r, 0 ≤ G.σ i := fun i ↦ (G.σ_pos i).le
  have hpos_i0 : 0 < Real.sin (θ i₀) ^ 2 * P.xi G.σ i₀ i₀ := by
    rw [hi₀, Real.sin_pi_div_two, one_pow, one_mul]
    exact lt_of_lt_of_le (sq_pos_of_pos hmin_pos) (P.xi_diag_bounds G.σ hr hσ_nn i₀).1
  have hnn : ∀ i : Fin r, 0 ≤ Real.sin (θ i) ^ 2 * P.xi G.σ i i := fun i ↦
    mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans (P.xi_diag_bounds G.σ hr hσ_nn i).1)
  exact lt_of_lt_of_le hpos_i0
    (Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ i₀))

/-- Witness showing that at the global minimizer $p = [U]$ (which is a critical point),
$D = U_{\mathrm{p}} \sin(\Theta) = 0$ and $\mathrm{hess}\, f_{\mathrm{full}}(X_{\mathrm{p}})[D, D]
= 0$, so strict negativity along $D$ requires $p \ne [U]$. -/
theorem exists_eq_zero_grassmannHess_fFull_at_global_min :
    ∃ (G : GroundTruthSVD 2 2 1) (P : PrincipalAlignment G.U (⟦G.U⟧ : GrassmannQuot 2 1)),
      Antitone G.σ ∧
      grassmannGrad (fFull G.matrix) P.Xp = 0 ∧
      grassmannHess (fFull G.matrix) P.Xp
        (P.Up.1 * Matrix.diagonal
          (fun i ↦ Real.sin (principalAngle (⟦G.U⟧ : GrassmannQuot 2 1) ⟦G.U⟧ i))) = 0 := by
  let U0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hU0 : U0ᵀ * U0 = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [U0, Matrix.mul_apply, Function.swap]
  let U : StiefelElem 2 1 := ⟨U0, hU0⟩
  let G : GroundTruthSVD 2 2 1 := ⟨U, U, ![1], fun _ ↦ by norm_num⟩
  have hant : Antitone G.σ := fun i j _ ↦ by fin_cases i; fin_cases j; rfl
  obtain ⟨P⟩ := PrincipalAlignment.nonempty G.U (⟦G.U⟧ : GrassmannQuot 2 1)
  have h0 : Matrix.diagonal
      (fun i : Fin 1 ↦ Real.sin (principalAngle (⟦G.U⟧ : GrassmannQuot 2 1) ⟦G.U⟧ i)) = 0 := by
    have hf : (fun i : Fin 1 ↦ Real.sin (principalAngle (⟦G.U⟧ : GrassmannQuot 2 1) ⟦G.U⟧ i)) =
        0 := funext fun i ↦ by
      have hp : principalAngle (⟦G.U⟧ : GrassmannQuot 2 1) ⟦G.U⟧ i = 0 :=
        principalAngle_self (⟦G.U⟧ : GrassmannQuot 2 1) i
      rw [hp, Real.sin_zero]; rfl
    rw [hf]; simp
  have hgrad : grassmannGrad (fFull G.matrix) P.Xp = 0 := by
    rw [grassmannGrad_fFull_principalAlignment G P, h0, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.zero_mul, neg_zero]
  have hhess : grassmannHess (fFull G.matrix) P.Xp
      (P.Up.1 * Matrix.diagonal
        (fun i ↦ Real.sin (principalAngle (⟦G.U⟧ : GrassmannQuot 2 1) ⟦G.U⟧ i))) = 0 := by
    rw [h0, Matrix.mul_zero, grassmannHess_fFull G.matrix P.Xp (tangentSubspace P.Xp.1).zero_mem,
      riemHessFullQuad_def]
    simp
  exact ⟨G, P, hant, hgrad, hhess⟩

/-- Witness on $\mathrm{Gr}(2, 1)$ with $\sigma = 1 / 10$ and $\phi = \pi / 8$ demonstrating both
that $\sigma_{\min}(\cos^2\phi - \sin^2\phi)$ exceeds the true strong-convexity constant (missing
the square on $\sigma_{\min}$), and that replacing a Stiefel representative $X$ by $-X \in [X]$
flips the nonzero inner product
$\langle \mathrm{grad}\, f_{\mathrm{full}}(Y), (I_2 - Y Y^\top) X \rangle$. -/
theorem exists_not_strongconvex_missing_square_and_rep :
    ∃ (G : GroundTruthSVD 2 2 1) (X Xneg Y : StiefelElem 2 1),
      Antitone G.σ ∧
      (⟦Xneg⟧ : GrassmannQuot 2 1) = ⟦X⟧ ∧
      (⟦X⟧ : GrassmannQuot 2 1) ∈ geodesicBall ⟦G.U⟧ (Real.pi / 8) ∧
      (⟦Y⟧ : GrassmannQuot 2 1) ∈ geodesicBall ⟦G.U⟧ (Real.pi / 8) ∧
      fFull G.matrix ⟦Y⟧ <
        fFull G.matrix ⟦X⟧ +
          ⟪grassmannGrad (fFull G.matrix) X, (1 - X.1 * X.1ᵀ) * Y.1⟫_ℝ +
          ((sigmaMin G.σ (by norm_num) *
              (Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2)) / 2) *
            arcDist (⟦X⟧ : GrassmannQuot 2 1) ⟦Y⟧ ^ 2 ∧
      ⟪grassmannGrad (fFull G.matrix) Y, (1 - Y.1 * Y.1ᵀ) * Xneg.1⟫_ℝ =
        -⟪grassmannGrad (fFull G.matrix) Y, (1 - Y.1 * Y.1ᵀ) * X.1⟫_ℝ ∧
      ⟪grassmannGrad (fFull G.matrix) Y, (1 - Y.1 * Y.1ᵀ) * X.1⟫_ℝ ≠ 0 := by
  let U0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hU0 : U0ᵀ * U0 = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [U0, Matrix.mul_apply, Function.swap]
  let U : StiefelElem 2 1 := ⟨U0, hU0⟩
  let Uneg : StiefelElem 2 1 :=
    ⟨-U0, by rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hU0]⟩
  have hUneg_eq : (⟦Uneg⟧ : GrassmannQuot 2 1) = ⟦U⟧ := by
    symm
    refine Quotient.sound ((grassmannRel_def U Uneg).mpr ⟨-1, ?_, by simp [U, Uneg]⟩)
    rw [Matrix.mem_orthogonalGroup_iff]
    simp
  let G : GroundTruthSVD 2 2 1 := ⟨U, U, ![1 / 10], fun _ ↦ by norm_num⟩
  have hant : Antitone G.σ := fun i j _ ↦ by fin_cases i; fin_cases j; rfl
  let θ0 : ℝ := 1 / 10
  let Ym : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ if i = 0 then Real.cos θ0 else Real.sin θ0
  have hYm : Ymᵀ * Ym = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Ym, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.one_apply_eq]
    linear_combination Real.cos_sq_add_sin_sq θ0
  let Y : StiefelElem 2 1 := ⟨Ym, hYm⟩
  have hcos_pos : 0 < Real.cos θ0 :=
    Real.cos_pos_of_mem_Ioo ⟨by norm_num [θ0]; linarith only [Real.pi_gt_three],
      by norm_num [θ0]; linarith only [Real.pi_gt_three]⟩
  have hsin_pos : 0 < Real.sin θ0 :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num [θ0])
      (by norm_num [θ0]; linarith only [Real.pi_gt_three])
  have hY_ang : principalAngle (⟦Y⟧ : GrassmannQuot 2 1) ⟦G.U⟧ 0 = θ0 := by
    have hYtU : Y.1ᵀ * G.U.1 = Matrix.diagonal ![Real.cos θ0] := by
      ext i j; fin_cases i; fin_cases j; simp [Y, Ym, G, U, U0, Matrix.mul_apply, Function.swap]
    let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![Real.cos θ0]
    let C := Matrix.CompactSVD.mk (1 : Matrix (Fin 1) (Fin 1) ℝ) ![Real.cos θ0]
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hsvd : C.IsCompactSVD D := by
      refine (Matrix.CompactSVD.isCompactSVD_iff C D).mpr
        ⟨by simp [C], by simp [C], fun i ↦ by fin_cases i; exact hcos_pos.le, ?_⟩
      rw [Matrix.CompactSVD.eval_def]
      simp [C, D]
    have hord : (C.castRank (min_self 1).symm).IsOrderedThinSVD D :=
      ⟨hsvd.castRank (min_self 1).symm, fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩
    have hsv0 : D.singularValue 0 = Real.cos θ0 := by
      simpa [Matrix.singularValue_def, C] using (hord.singularValues_eq ⟨0, by decide⟩).symm
    rw [principalAngle_mk, hYtU]
    change Real.arccos (D.singularValue 0) = θ0
    rw [hsv0, Real.arccos_cos (by norm_num [θ0])
      (by norm_num [θ0]; linarith only [Real.pi_gt_three])]
  have hY_mem : (⟦Y⟧ : GrassmannQuot 2 1) ∈ geodesicBall ⟦G.U⟧ (Real.pi / 8) := by
    intro i
    rw [Subsingleton.elim i 0, hY_ang]
    dsimp only [θ0]; linarith only [Real.pi_gt_three]
  have hgrad0 : grassmannGrad (fFull G.matrix) U = 0 := by
    rw [grassmannGrad_fFull, riemGradFull_def, G.matrix_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [G, U, U0, Matrix.mul_apply, Matrix.diagonal_apply, Function.swap]
  have hfU : fFull G.matrix ⟦U⟧ = 0 := by
    rw [fFull_mk, G.matrix_def]
    have h0 : (1 - U.1 * U.1ᵀ) * (U.1 * Matrix.diagonal G.σ * U.1ᵀ) = 0 := by
      calc (1 - U.1 * U.1ᵀ) * (U.1 * Matrix.diagonal G.σ * U.1ᵀ)
          = ((1 - U.1 * U.1ᵀ) * U.1) * (Matrix.diagonal G.σ * U.1ᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = (U.1 - U.1 * (U.1ᵀ * U.1)) * (Matrix.diagonal G.σ * U.1ᵀ) := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = 0 := by rw [U.2, Matrix.mul_one, sub_self, Matrix.zero_mul]
    rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero]
  have hfY : fFull G.matrix ⟦Y⟧ = (1 / 200 : ℝ) * Real.sin θ0 ^ 2 := by
    rw [fFull_mk, G.matrix_def, frobenius_norm_sq_eq_trace]
    let R : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if j = 0 then
          (if i = 0 then (1 / 10 : ℝ) * Real.sin θ0 ^ 2
           else -(1 / 10 : ℝ) * Real.sin θ0 * Real.cos θ0)
        else 0
    have h1 : (1 - Y.1 * Y.1ᵀ) * (U.1 * Matrix.diagonal G.σ * U.1ᵀ) = R := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, U, U0, Y, Ym, R, Matrix.mul_apply, Matrix.diagonal_apply, Function.swap]
      · linear_combination -(1 / 10 : ℝ) * Real.sin_sq_add_cos_sq θ0
      · ring
    rw [h1]
    simp [R, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (1 / 200 : ℝ) * Real.sin θ0 ^ 2 * Real.sin_sq_add_cos_sq θ0
  have harc_sq : arcDist (⟦U⟧ : GrassmannQuot 2 1) ⟦Y⟧ ^ 2 = θ0 ^ 2 := by
    have hsq := arcDist_sq (⟦U⟧ : GrassmannQuot 2 1) (⟦Y⟧ : GrassmannQuot 2 1)
    have hcomm := principalAngle_comm (⟦U⟧ : GrassmannQuot 2 1) (⟦Y⟧ : GrassmannQuot 2 1) 0
    rw [hsq, Fin.sum_univ_one, hcomm, hY_ang]
  have hsmin : sigmaMin G.σ (by norm_num) = 1 / 10 := by
    rw [sigmaMin_def]; simp [G]
  have hcos_pi8 : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 := by
    have h1 : Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 =
        Real.cos (Real.pi / 4) := by
      have h := Real.cos_two_mul (Real.pi / 8)
      rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] at h
      linarith only [h, Real.sin_sq_add_cos_sq (Real.pi / 8)]
    rw [h1, Real.cos_pi_div_four]
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith only [hsqrt2]
  have hsin_sq : Real.sin θ0 ^ 2 ≤ θ0 ^ 2 :=
    (sq_le_sq₀ hsin_pos.le (by norm_num [θ0])).mpr (Real.sin_le (by norm_num [θ0]))
  have hflip : ⟪grassmannGrad (fFull G.matrix) Y, (1 - Y.1 * Y.1ᵀ) * Uneg.1⟫_ℝ =
      -⟪grassmannGrad (fFull G.matrix) Y, (1 - Y.1 * Y.1ᵀ) * U.1⟫_ℝ := by
    change ⟪grassmannGrad (fFull G.matrix) Y, (1 - Y.1 * Y.1ᵀ) * (-U.1)⟫_ℝ = _
    rw [Matrix.mul_neg, inner_neg_right]
  have hinner_val : ⟪grassmannGrad (fFull G.matrix) Y, (1 - Y.1 * Y.1ᵀ) * U.1⟫_ℝ =
      -(1 / 100 : ℝ) * Real.cos θ0 * Real.sin θ0 ^ 2 := by
    rw [grassmannGrad_fFull, riemGradFull_def, G.matrix_def,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [G, U, U0, Y, Ym, Matrix.neg_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero]
    have hsc := Real.sin_sq_add_cos_sq θ0
    linear_combination (1 / 100 : ℝ) * Real.cos θ0 * (1 - Real.cos θ0 ^ 2) * hsc
  have hinner_ne : ⟪grassmannGrad (fFull G.matrix) Y, (1 - Y.1 * Y.1ᵀ) * U.1⟫_ℝ ≠ 0 := by
    rw [hinner_val]
    have hpos : 0 < (1 / 100 : ℝ) * Real.cos θ0 * Real.sin θ0 ^ 2 := by positivity
    linarith only [hpos]
  refine ⟨G, U, Uneg, Y, hant, hUneg_eq, self_mem_geodesicBall_of_nonneg ⟦G.U⟧ (by positivity),
    hY_mem, ?_, hflip, hinner_ne⟩
  rw [hfU, hgrad0, inner_zero_left, add_zero, zero_add, hfY, harc_sq, hsmin]
  have hθ0_pos : 0 < θ0 ^ 2 := by norm_num [θ0]
  have h1 : (1 / 200 : ℝ) * Real.sin θ0 ^ 2 ≤ (1 / 200 : ℝ) * θ0 ^ 2 :=
    mul_le_mul_of_nonneg_left hsin_sq (by norm_num)
  have h2 : (1 / 200 : ℝ) * θ0 ^ 2 < (1 / 40 : ℝ) * θ0 ^ 2 :=
    mul_lt_mul_of_pos_right (by norm_num) hθ0_pos
  have h3 : (1 / 40 : ℝ) * θ0 ^ 2 ≤
      (1 / 10 * (Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2) / 2) * θ0 ^ 2 := by
    have hc : (1 / 40 : ℝ) ≤
        1 / 10 * (Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2) / 2 := by
      linarith only [hcos_pi8]
    exact mul_le_mul_of_nonneg_right hc hθ0_pos.le
  exact (h1.trans_lt h2).trans_le h3

end SaddlesAndErrata

end Papers.arxiv_2102_00937
