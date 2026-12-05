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

public import Papers.arxiv_2102_00937.RiemannianLandscape

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hessian Landscape and Strong Geodesic Convexity

This module formalizes the Riemannian Hessian bounds and strong geodesic convexity results of
Section 4.2 from Kwangjun Ahn and Felipe Suarez, *Riemannian Perspective on Matrix Factorization*
(`arXiv:2102.00937v1`), under standard Lean axioms:

1. **Hessian landscape (`Corollary 4`, `cor:landscape`)**:
   - `grassmannHess_fFull_ge_of_kappa_le` proves on any representative $X \in \mathrm{St}(m, r)$
     with $[X] \in \mathcal{N}_{[U]}(\phi)$ ($0 \le \phi < \pi / 2$) that
     $\mathrm{hess}\, f_{\mathrm{full}}(X)[\Delta, \Delta] \ge
     (\sigma_{\min}^2 \cos^2\phi - \sigma_{\max}^2 \sin^2\phi)\|\Delta\|_F^2$ for all
     $\Delta \in T_X \mathrm{Gr}(m, r)$.
   - `grassmannHess_fFull_nonneg_of_const_sigma` specializes this bound to $\phi = \pi / 4$ when
     all singular values of $M$ coincide (including $r = 1$), yielding
     $\mathrm{hess}\, f_{\mathrm{full}}(X)[\Delta, \Delta] \ge 0$ across
     $\mathcal{N}_{[U]}(\pi / 4)$.
   - `exists_neg_grassmannHess_fFull_inside_pi_div_four` exhibits an explicit $\mathrm{Gr}(4, 2)$
     counterexample with descending singular values $\sigma = (10, 1)$ and
     $\theta_1 = \theta_2 = \pi / 6 < \pi / 4$ where
     $\mathrm{hess}\, f_{\mathrm{full}}(X)[\Delta, \Delta] = -97 / 4 < 0$.
   - `exists_neg_grassmannHess_fFull_of_gt_pi_div_four` proves unconditionally for arbitrary
     $X \in \mathrm{St}(m, r)$ that whenever $\theta_{i_0}([X], [U]) > \pi / 4$ for some $i_0$,
     there exists $\Delta \in T_X \mathrm{Gr}(m, r)$ with
     $\mathrm{hess}\, f_{\mathrm{full}}(X)[\Delta, \Delta] < 0$.
2. **Strong geodesic convexity (`Corollary 5`, `cor:strongconvex`)**:
   - `fFull_stronglyGeodesicallyConvex_of_kappa` proves $\mu$-strong geodesic convexity along
     shortest geodesics in $\mathcal{N}_{[U]}(\phi)$ with
     $\mu = \sigma_{\min}^2 \cos^2\phi - \sigma_{\max}^2 \sin^2\phi > 0$ whenever
     $\sigma_{\max}\sin\phi < \sigma_{\min}\cos\phi$.
   - `fFull_geodesicallyConvex_pi_div_four_of_iso` proves geodesic convexity on the closed basin
     $\mathcal{N}_{[U]}(\pi / 4)$ when singular values are equal.
   - `exists_not_geodesic_convex_inside_pi_div_four` witnesses the failure of geodesic convexity
     inside $\mathcal{N}_{[U]}(\pi / 4)$ on $\mathrm{Gr}(4, 2)$ with $\sigma = (10, 1)$.

## Source correspondence

- `main.tex`, lines 507–570 (Section 4.2, Corollaries 4–5).

## Formalization notes

- In `Corollary 4` (`main.tex`, lines 508–542), bounding the positive term of `(4.4)` below by
  $\sigma_{\min}^2 \cos^2\phi \|\Delta\|_F^2$ and the negative term above by
  $\sigma_{\max}^2 \sin^2\phi \|\Delta\|_F^2$ yields
  $(\sigma_{\min}^2 \cos^2\phi - \sigma_{\max}^2 \sin^2\phi)\|\Delta\|_F^2$, which requires
  $\tan\phi \le \sigma_{\min} / \sigma_{\max}$ when $r \ge 2$ and $\sigma_{\min} < \sigma_{\max}$;
  see `exists_neg_grassmannHess_fFull_inside_pi_div_four`.
- In `Corollary 5` (`main.tex`, lines 560–568), the strong-convexity modulus omits the square on
  $\sigma_{\min}$ and propagates the condition-number threshold
  $\sigma_{\max}\sin\phi < \sigma_{\min}\cos\phi$ (witnessed by
  `exists_not_geodesic_convex_inside_pi_div_four`), and the displayed inequality writes the
  representative-dependent expression $(I_m - X X^\top)Y$ (or $\Delta_{\mathrm{p}}\sin\Theta$) in
  place of the intrinsic initial velocity $G_{\mathrm{p}}'(0) = \Delta_{\mathrm{p}}\Theta$ (repaired
  in `fFull_stronglyGeodesicallyConvex_of_kappa` and witnessed in `SaddlesAndPartial.lean`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2102_00937

private lemma frobenius_norm_sq_eq_trace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma trace_mul_diagonal_sq {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) (d : Fin r → ℝ) :
    ((A * Matrix.diagonal d)ᵀ * (A * Matrix.diagonal d)).trace =
      ∑ k : Fin r, d k ^ 2 * ∑ i : Fin m, A i k ^ 2 := by
  let B := A * Matrix.diagonal d
  change (Bᵀ * B).trace = _
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [B, Matrix.mul_diagonal]
  ring

/-! ### 1. Hessian Lower Bound Inside the Basin and Negative Directions Outside -/

section HessianLandscape

private theorem grassmannHess_fFull_ge_of_kappa_le_aligned {m n r : ℕ} (hr : 0 < r)
    (G : GroundTruthSVD m n r) {p : GrassmannQuot m r} (P : PrincipalAlignment G.U p)
    {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ < Real.pi / 2)
    (hp : p ∈ geodesicBall ⟦G.U⟧ φ)
    {Δ : Matrix (Fin m) (Fin r) ℝ} (hΔ : Δ ∈ tangentSubspace P.Xp.1) :
    (sigmaMin G.σ hr ^ 2 * Real.cos φ ^ 2 - sigmaMax G.σ hr ^ 2 * Real.sin φ ^ 2) *
        ‖Δ‖ ^ 2 ≤
      grassmannHess (fFull G.matrix) P.Xp Δ := by
  let θ := principalAngle p ⟦G.U⟧
  let K : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal G.σ * P.Q
  have hQ_t_mul : P.Qᵀ * P.Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp P.Q_mem
  have hσ_nn : ∀ i, 0 ≤ G.σ i := fun i ↦ (G.σ_pos i).le
  have hmin_nn : 0 ≤ sigmaMin G.σ hr := (Finset.le_inf'_iff _ _).mpr fun i _ ↦ hσ_nn i
  have hXi : P.xi G.σ = Kᵀ * K := by
    rw [PrincipalAlignment.xi_def]
    have hdiag : Matrix.diagonal (fun i ↦ G.σ i ^ 2) =
        Matrix.diagonal G.σ * Matrix.diagonal G.σ := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; rw [sq]
    rw [hdiag]
    simp only [K, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  let Dcos := Matrix.diagonal (fun i ↦ Real.cos (θ i))
  let Dsin := Matrix.diagonal (fun i ↦ Real.sin (θ i))
  have hDcos_sym : Dcosᵀ = Dcos := Matrix.diagonal_transpose _
  have hDsin_sym : Dsinᵀ = Dsin := Matrix.diagonal_transpose _
  have hcos_pos : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ1.le.trans (by linarith [Real.pi_pos])⟩
  have hsin_nonneg : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos])
  have hterm1 : sigmaMin G.σ hr ^ 2 * Real.cos φ ^ 2 * ‖Δ‖ ^ 2 ≤
      (Dcos * (Δᵀ * Δ) * Dcos * P.xi G.σ).trace := by
    let Y := Δ * Dcos * P.Qᵀ
    have htr : (Dcos * (Δᵀ * Δ) * Dcos * P.xi G.σ).trace =
        ‖Y * Matrix.diagonal G.σ‖ ^ 2 := by
      rw [hXi, frobenius_norm_sq_eq_trace]
      have h1 : (Y * Matrix.diagonal G.σ)ᵀ * (Y * Matrix.diagonal G.σ) =
          Matrix.diagonal G.σ * P.Q * Dcos * (Δᵀ * Δ) * Dcos * P.Qᵀ * Matrix.diagonal G.σ := by
        simp only [Y, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
          hDcos_sym, Matrix.mul_assoc]
      have h2 : K * (Dcos * (Δᵀ * Δ) * Dcos) * Kᵀ =
          (Y * Matrix.diagonal G.σ)ᵀ * (Y * Matrix.diagonal G.σ) := by
        rw [h1]
        simp only [K, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      have hc := Matrix.trace_mul_comm (Dcos * (Δᵀ * Δ) * Dcos) (Kᵀ * K)
      rw [hc, ← h2]
      have hc2 := Matrix.trace_mul_comm Kᵀ (K * (Dcos * (Δᵀ * Δ) * Dcos))
      simpa only [Matrix.mul_assoc] using hc2
    have hsig_low : sigmaMin G.σ hr ^ 2 * ‖Y‖ ^ 2 ≤ ‖Y * Matrix.diagonal G.σ‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, trace_mul_diagonal_sq]
      have hR : (Yᵀ * Y).trace = ∑ k : Fin r, ∑ i : Fin m, Y i k ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      rw [hR, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk : sigmaMin G.σ hr ^ 2 ≤ G.σ k ^ 2 := by
        have hm := sigmaMin_le G.σ hr k
        exact (sq_le_sq₀ hmin_nn (hmin_nn.trans hm)).mpr hm
      exact mul_le_mul_of_nonneg_right hk (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hY_eq : ‖Y‖ ^ 2 = ‖Δ * Dcos‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace]
      calc ((Δ * Dcos * P.Qᵀ)ᵀ * (Δ * Dcos * P.Qᵀ)).trace
          = (P.Q * ((Δ * Dcos)ᵀ * (Δ * Dcos)) * P.Qᵀ).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = ((Δ * Dcos)ᵀ * (Δ * Dcos) * (P.Qᵀ * P.Q)).trace := by
            simpa only [Matrix.mul_assoc] using
              Matrix.trace_mul_comm P.Q ((Δ * Dcos)ᵀ * (Δ * Dcos) * P.Qᵀ)
        _ = ((Δ * Dcos)ᵀ * (Δ * Dcos)).trace := by rw [hQ_t_mul, Matrix.mul_one]
    have hcos_low : Real.cos φ ^ 2 * ‖Δ‖ ^ 2 ≤ ‖Δ * Dcos‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace]
      dsimp only [Dcos]
      rw [trace_mul_diagonal_sq]
      have hR : (Δᵀ * Δ).trace = ∑ k : Fin r, ∑ i : Fin m, Δ i k ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      rw [hR, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk_le : Real.cos φ ≤ Real.cos (θ k) :=
        Real.antitoneOn_cos
          ⟨principalAngle_nonneg _ _ k,
            (principalAngle_le_pi_div_two _ _ k).trans (by linarith [Real.pi_pos])⟩
          ⟨hφ0, hφ1.le.trans (by linarith [Real.pi_pos])⟩ (hp k)
      have hk2 : Real.cos φ ^ 2 ≤ Real.cos (θ k) ^ 2 :=
        (sq_le_sq₀ hcos_pos (hcos_pos.trans hk_le)).mpr hk_le
      exact mul_le_mul_of_nonneg_right hk2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [htr]
    calc sigmaMin G.σ hr ^ 2 * Real.cos φ ^ 2 * ‖Δ‖ ^ 2
        = sigmaMin G.σ hr ^ 2 * (Real.cos φ ^ 2 * ‖Δ‖ ^ 2) := by ring
      _ ≤ sigmaMin G.σ hr ^ 2 * ‖Δ * Dcos‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hcos_low (sq_nonneg _)
      _ = sigmaMin G.σ hr ^ 2 * ‖Y‖ ^ 2 := by rw [hY_eq]
      _ ≤ ‖Y * Matrix.diagonal G.σ‖ ^ 2 := hsig_low
  have hterm2 : (Dsin * (P.Δpᵀ * Δ) * (Δᵀ * P.Δp) * Dsin * P.xi G.σ).trace ≤
      sigmaMax G.σ hr ^ 2 * Real.sin φ ^ 2 * ‖Δ‖ ^ 2 := by
    let Z := Δᵀ * P.Δp * Dsin * P.Qᵀ
    have htr : (Dsin * (P.Δpᵀ * Δ) * (Δᵀ * P.Δp) * Dsin * P.xi G.σ).trace =
        ‖Z * Matrix.diagonal G.σ‖ ^ 2 := by
      rw [hXi, frobenius_norm_sq_eq_trace]
      have h1 : (Z * Matrix.diagonal G.σ)ᵀ * (Z * Matrix.diagonal G.σ) =
          Matrix.diagonal G.σ * P.Q * Dsin * (P.Δpᵀ * Δ) * (Δᵀ * P.Δp) * Dsin * P.Qᵀ *
            Matrix.diagonal G.σ := by
        simp only [Z, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
          hDsin_sym, Matrix.mul_assoc]
      have h2 : K * (Dsin * (P.Δpᵀ * Δ) * (Δᵀ * P.Δp) * Dsin) * Kᵀ =
          (Z * Matrix.diagonal G.σ)ᵀ * (Z * Matrix.diagonal G.σ) := by
        rw [h1]
        simp only [K, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      have hc := Matrix.trace_mul_comm (Dsin * (P.Δpᵀ * Δ) * (Δᵀ * P.Δp) * Dsin) (Kᵀ * K)
      rw [hc, ← h2]
      have hc2 := Matrix.trace_mul_comm Kᵀ (K * (Dsin * (P.Δpᵀ * Δ) * (Δᵀ * P.Δp) * Dsin))
      simpa only [Matrix.mul_assoc] using hc2
    have hsig_up : ‖Z * Matrix.diagonal G.σ‖ ^ 2 ≤ sigmaMax G.σ hr ^ 2 * ‖Z‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, trace_mul_diagonal_sq]
      have hR : (Zᵀ * Z).trace = ∑ k : Fin r, ∑ i : Fin r, Z i k ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      rw [hR, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk : G.σ k ^ 2 ≤ sigmaMax G.σ hr ^ 2 := by
        have hm := le_sigmaMax G.σ hr k
        exact (sq_le_sq₀ (hσ_nn k) ((hσ_nn k).trans hm)).mpr hm
      exact mul_le_mul_of_nonneg_right hk (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hZ_eq : ‖Z‖ ^ 2 = ‖Dsin * P.Δpᵀ * Δ‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace]
      have h1 : (Zᵀ * Z).trace = ((Δᵀ * P.Δp * Dsin)ᵀ * (Δᵀ * P.Δp * Dsin)).trace := by
        calc (Zᵀ * Z).trace
            = (P.Q * ((Δᵀ * P.Δp * Dsin)ᵀ * (Δᵀ * P.Δp * Dsin)) * P.Qᵀ).trace := by
              simp only [Z, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          _ = (((Δᵀ * P.Δp * Dsin)ᵀ * (Δᵀ * P.Δp * Dsin)) * (P.Qᵀ * P.Q)).trace := by
              simpa only [Matrix.mul_assoc] using
                Matrix.trace_mul_comm P.Q ((Δᵀ * P.Δp * Dsin)ᵀ * (Δᵀ * P.Δp * Dsin) * P.Qᵀ)
          _ = ((Δᵀ * P.Δp * Dsin)ᵀ * (Δᵀ * P.Δp * Dsin)).trace := by
              rw [hQ_t_mul, Matrix.mul_one]
      have h2 : ((Δᵀ * P.Δp * Dsin)ᵀ * (Δᵀ * P.Δp * Dsin)).trace =
          ((Dsin * P.Δpᵀ * Δ)ᵀ * (Dsin * P.Δpᵀ * Δ)).trace := by
        have htrans : (Δᵀ * P.Δp * Dsin) = (Dsin * P.Δpᵀ * Δ)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Dsin, Matrix.mul_assoc]
        rw [htrans]
        calc ((Dsin * P.Δpᵀ * Δ)ᵀᵀ * (Dsin * P.Δpᵀ * Δ)ᵀ).trace
            = ((Dsin * P.Δpᵀ * Δ) * (Dsin * P.Δpᵀ * Δ)ᵀ).trace := by
              rw [Matrix.transpose_transpose]
          _ = ((Dsin * P.Δpᵀ * Δ)ᵀ * (Dsin * P.Δpᵀ * Δ)).trace :=
              Matrix.trace_mul_comm _ _
      rw [h1, h2]
    let Dind : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal (fun i ↦ if Real.sin (θ i) = 0 then 0 else 1)
    have hDsin_split : Dsin = Dsin * Dind := by
      dsimp only [Dsin, Dind]
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i; by_cases hs : Real.sin (θ i) = 0 <;> simp [hs]
    have hDind_le : ‖Dind * P.Δpᵀ * Δ‖ ^ 2 ≤ ‖Δ‖ ^ 2 := by
      let Gram := P.Δpᵀ * P.Δp
      have hGram_sin : ∀ i j : Fin r,
          Gram i j * Real.sin (θ j) = if i = j then Real.sin (θ i) else 0 := fun i j ↦ by
        have hgs := congrFun (congrFun P.gram_sin i) j
        change (Gram * Matrix.diagonal (fun k ↦ Real.sin (θ k))) i j =
          Matrix.diagonal (fun k ↦ Real.sin (θ k)) i j at hgs
        simpa [Matrix.mul_diagonal, Matrix.diagonal_apply] using hgs
      have hgram_ind : Dind * Gram * Dind = Dind := by
        ext i j
        simp only [Dind, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply]
        by_cases hij : i = j
        · rw [hij]; simp only [↓reduceIte]
          by_cases hs : Real.sin (θ j) = 0
          · simp [hs]
          · simp only [hs, ↓reduceIte, one_mul, mul_one]
            have hdiag := hGram_sin j j
            simp only [↓reduceIte] at hdiag
            exact mul_right_cancel₀ hs (hdiag.trans (one_mul _).symm)
        · simp only [hij, ↓reduceIte]
          by_cases hsi : Real.sin (θ i) = 0
          · simp [hsi]
          · by_cases hsj : Real.sin (θ j) = 0
            · simp [hsj]
            · simp only [hsi, hsj, ↓reduceIte, one_mul, mul_one]
              have hdiag := hGram_sin i j
              simp only [hij, ↓reduceIte] at hdiag
              exact mul_right_cancel₀ hsj (hdiag.trans (zero_mul _).symm)
      have hDind_idem : Dind * Dind = Dind := by
        dsimp only [Dind]
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i; by_cases hs : Real.sin (θ i) = 0 <;> simp [hs]
      have hDind_sym : Dindᵀ = Dind := Matrix.diagonal_transpose _
      have hdiff_nn : 0 ≤ ‖Δ - P.Δp * (Dind * P.Δpᵀ * Δ)‖ ^ 2 := sq_nonneg _
      have hexp : ‖Δ - P.Δp * (Dind * P.Δpᵀ * Δ)‖ ^ 2 =
          ‖Δ‖ ^ 2 - ‖Dind * P.Δpᵀ * Δ‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace]
        have hP_proj : (P.Δp * (Dind * P.Δpᵀ * Δ))ᵀ * (P.Δp * (Dind * P.Δpᵀ * Δ)) =
            (Dind * P.Δpᵀ * Δ)ᵀ * (Dind * P.Δpᵀ * Δ) := by
          calc (P.Δp * (Dind * P.Δpᵀ * Δ))ᵀ * (P.Δp * (Dind * P.Δpᵀ * Δ))
              = Δᵀ * P.Δp * Dind * Gram * Dind * P.Δpᵀ * Δ := by
                simp only [Gram, Matrix.transpose_mul, Matrix.transpose_transpose, hDind_sym,
                  Matrix.mul_assoc]
            _ = Δᵀ * P.Δp * (Dind * Gram * Dind) * P.Δpᵀ * Δ := by
                simp only [Matrix.mul_assoc]
            _ = Δᵀ * P.Δp * (Dind * Dind) * P.Δpᵀ * Δ := by rw [hgram_ind, hDind_idem]
            _ = (Dind * P.Δpᵀ * Δ)ᵀ * (Dind * P.Δpᵀ * Δ) := by
                simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hDind_sym,
                  Matrix.mul_assoc]
        have hcross : Δᵀ * (P.Δp * (Dind * P.Δpᵀ * Δ)) =
            (Dind * P.Δpᵀ * Δ)ᵀ * (Dind * P.Δpᵀ * Δ) := by
          calc Δᵀ * (P.Δp * (Dind * P.Δpᵀ * Δ))
              = Δᵀ * P.Δp * (Dind * Dind) * P.Δpᵀ * Δ := by
                rw [hDind_idem]; simp only [Matrix.mul_assoc]
            _ = (Dind * P.Δpᵀ * Δ)ᵀ * (Dind * P.Δpᵀ * Δ) := by
                simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hDind_sym,
                  Matrix.mul_assoc]
        have hcrossT : (P.Δp * (Dind * P.Δpᵀ * Δ))ᵀ * Δ =
            (Dind * P.Δpᵀ * Δ)ᵀ * (Dind * P.Δpᵀ * Δ) := by
          calc (P.Δp * (Dind * P.Δpᵀ * Δ))ᵀ * Δ
              = (Δᵀ * (P.Δp * (Dind * P.Δpᵀ * Δ)))ᵀ := by
                simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
            _ = (Dind * P.Δpᵀ * Δ)ᵀ * (Dind * P.Δpᵀ * Δ) := by
                rw [hcross]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
        rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hcross,
          hcrossT, hP_proj]
        simp only [Matrix.trace_sub]
        ring
      linarith
    have hsin_up : ‖Dsin * P.Δpᵀ * Δ‖ ^ 2 ≤ Real.sin φ ^ 2 * ‖Δ‖ ^ 2 := by
      have h1 : ‖Dsin * P.Δpᵀ * Δ‖ ^ 2 = ‖Dsin * (Dind * P.Δpᵀ * Δ)‖ ^ 2 := by
        congr 2; nth_rw 1 [hDsin_split]; simp only [Matrix.mul_assoc]
      rw [h1, frobenius_norm_sq_eq_trace (Dsin * (Dind * P.Δpᵀ * Δ))]
      let W := Dind * P.Δpᵀ * Δ
      have hL : ((Dsin * W)ᵀ * (Dsin * W)).trace =
          ∑ i : Fin r, Real.sin (θ i) ^ 2 * (∑ j : Fin r, W i j ^ 2) := by
        have htrans : Dsin * W = (Wᵀ * Dsin)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hDsin_sym]
        calc ((Dsin * W)ᵀ * (Dsin * W)).trace
            = ((Dsin * W) * (Dsin * W)ᵀ).trace := Matrix.trace_mul_comm _ _
          _ = ((Wᵀ * Dsin)ᵀ * (Wᵀ * Dsin)).trace := by rw [htrans, Matrix.transpose_transpose]
          _ = ∑ i : Fin r, Real.sin (θ i) ^ 2 * (∑ j : Fin r, W i j ^ 2) :=
              trace_mul_diagonal_sq Wᵀ (fun i ↦ Real.sin (θ i))
      have hR : (Wᵀ * W).trace = ∑ i : Fin r, ∑ j : Fin r, W i j ^ 2 := by
        have hr1 : (Wᵀ * W).trace = (W * Wᵀ).trace := Matrix.trace_mul_comm _ _
        rw [hr1]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      rw [hL]
      have hleW : ∑ i : Fin r, Real.sin (θ i) ^ 2 * (∑ j : Fin r, W i j ^ 2) ≤
          Real.sin φ ^ 2 * (Wᵀ * W).trace := by
        rw [hR, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hsin_i : Real.sin (θ i) ≤ Real.sin φ :=
          Real.monotoneOn_sin
            ⟨by linarith [Real.pi_pos, principalAngle_nonneg p ⟦G.U⟧ i],
              principalAngle_le_pi_div_two p ⟦G.U⟧ i⟩
            ⟨by linarith [Real.pi_pos, hφ0], hφ1.le⟩ (hp i)
        have hsin_sq : Real.sin (θ i) ^ 2 ≤ Real.sin φ ^ 2 :=
          (sq_le_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi (principalAngle_nonneg _ _ i)
            ((principalAngle_le_pi_div_two _ _ i).trans (by linarith [Real.pi_pos])))
            hsin_nonneg).mpr hsin_i
        exact mul_le_mul_of_nonneg_right hsin_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hW_norm : (Wᵀ * W).trace = ‖W‖ ^ 2 := (frobenius_norm_sq_eq_trace W).symm
      rw [hW_norm] at hleW
      exact hleW.trans (mul_le_mul_of_nonneg_left hDind_le (sq_nonneg _))
    rw [htr]
    calc ‖Z * Matrix.diagonal G.σ‖ ^ 2
        ≤ sigmaMax G.σ hr ^ 2 * ‖Z‖ ^ 2 := hsig_up
      _ = sigmaMax G.σ hr ^ 2 * ‖Dsin * P.Δpᵀ * Δ‖ ^ 2 := by rw [hZ_eq]
      _ ≤ sigmaMax G.σ hr ^ 2 * (Real.sin φ ^ 2 * ‖Δ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsin_up (sq_nonneg _)
      _ = sigmaMax G.σ hr ^ 2 * Real.sin φ ^ 2 * ‖Δ‖ ^ 2 := by ring
  rw [grassmannHess_fFull_principalAlignment G P hΔ]
  dsimp only [Dcos, Dsin, θ] at hterm1 hterm2
  linarith

/-- Riemannian Hessian lower bound on a geodesic ball $\mathcal{N}_{[U]}(\phi)$: for $0 < r$,
$0 \le \phi < \pi / 2$, any $X \in \mathrm{St}(m, r)$ with $[X] \in \mathcal{N}_{[U]}(\phi)$, and
any tangent direction $\Delta \in T_X \mathrm{Gr}(m, r)$,
$\mathrm{hess}\, f_{\mathrm{full}}(X)[\Delta, \Delta] \ge
(\sigma_{\min}^2 \cos^2\phi - \sigma_{\max}^2 \sin^2\phi)\|\Delta\|_F^2$. -/
theorem grassmannHess_fFull_ge_of_kappa_le {m n r : ℕ} (hr : 0 < r) (G : GroundTruthSVD m n r)
    {X : StiefelElem m r} {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ < Real.pi / 2)
    (hX : (⟦X⟧ : GrassmannQuot m r) ∈ geodesicBall ⟦G.U⟧ φ)
    {Δ : Matrix (Fin m) (Fin r) ℝ} (hΔ : Δ ∈ tangentSubspace X.1) :
    (sigmaMin G.σ hr ^ 2 * Real.cos φ ^ 2 - sigmaMax G.σ hr ^ 2 * Real.sin φ ^ 2) *
        ‖Δ‖ ^ 2 ≤
      grassmannHess (fFull G.matrix) X Δ := by
  let p : GrassmannQuot m r := ⟦X⟧
  obtain ⟨P⟩ := PrincipalAlignment.nonempty G.U p
  obtain ⟨Q, hQ, hPval⟩ := (grassmannRel_def X P.Xp).mp (Quotient.exact P.mk_Xp.symm)
  have hPeq : P.Xp = X.mulOrthogonal hQ := Subtype.ext hPval
  have hΔQ : Δ * Q ∈ tangentSubspace P.Xp.1 := by
    rw [mem_tangentSubspace_iff, hPval, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc X.1ᵀ, mem_tangentSubspace_iff.mp hΔ, Matrix.zero_mul, Matrix.mul_zero]
  have hhess_eq : grassmannHess (fFull G.matrix) P.Xp (Δ * Q) =
      grassmannHess (fFull G.matrix) X Δ := by
    rw [hPeq]
    exact grassmannHess_mul_orthogonal (fFull G.matrix) X Δ hQ
  have hnorm_sq : ‖Δ * Q‖ ^ 2 = ‖Δ‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace]
    have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ
    calc ((Δ * Q)ᵀ * (Δ * Q)).trace
        = (Qᵀ * (Δᵀ * Δ * Q)).trace := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((Δᵀ * Δ) * (Q * Qᵀ)).trace := by
          simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm Qᵀ (Δᵀ * Δ * Q)
      _ = (Δᵀ * Δ).trace := by rw [hQQt, Matrix.mul_one]
  rw [← hhess_eq, ← hnorm_sq]
  exact grassmannHess_fFull_ge_of_kappa_le_aligned hr G P hφ0 hφ1 hX hΔQ

/-- Isotropic and rank-$1$ Hessian non-negativity: when all singular values of $M$ are equal (in
particular for $r = 1$), $\mathrm{hess}\, f_{\mathrm{full}}(X)[\Delta, \Delta] \ge 0$ for all
$X \in \mathrm{St}(m, r)$ with $[X] \in \mathcal{N}_{[U]}(\pi / 4)$ and all
$\Delta \in T_X \mathrm{Gr}(m, r)$. -/
theorem grassmannHess_fFull_nonneg_of_const_sigma {m n r : ℕ} (hr : 0 < r)
    (G : GroundTruthSVD m n r) {σ₀ : ℝ} (hσ : ∀ i : Fin r, G.σ i = σ₀)
    {X : StiefelElem m r} (hX : (⟦X⟧ : GrassmannQuot m r) ∈ geodesicBall ⟦G.U⟧ (Real.pi / 4))
    {Δ : Matrix (Fin m) (Fin r) ℝ} (hΔ : Δ ∈ tangentSubspace X.1) :
    0 ≤ grassmannHess (fFull G.matrix) X Δ := by
  have hge := grassmannHess_fFull_ge_of_kappa_le hr G (by positivity)
    (by linarith [Real.pi_pos]) hX hΔ
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have hmin : sigmaMin G.σ hr = σ₀ := by
    rw [sigmaMin_def]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne G.σ
    exact hi.trans (hσ i)
  have hmax : sigmaMax G.σ hr = σ₀ := by
    rw [sigmaMax_def]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne G.σ
    exact hi.trans (hσ i)
  rw [hmin, hmax, Real.cos_pi_div_four, Real.sin_pi_div_four] at hge
  nlinarith

/-- Counterexample for $r \ge 2$ with distinct singular values showing negative Riemannian Hessian
inside $\mathcal{N}_{[U]}(\pi / 4)$: on $\mathrm{Gr}(4, 2)$ with descending singular values
$\Sigma = \mathrm{diag}(10, 1)$, the point
$X = [\cos(\pi / 6) e_0 + \sin(\pi / 6) e_2,\; \cos(\pi / 6) e_1 + \sin(\pi / 6) e_3]$ satisfies
$\theta_0([X], [U]) = \theta_1([X], [U]) = \pi / 6 < \pi / 4$, yet the tangent matrix
$\Delta = [0,\; -\sin(\pi / 6) e_0 + \cos(\pi / 6) e_2] \in T_X \mathrm{Gr}(4, 2)$ has
$\mathrm{hess}\, f_{\mathrm{full}}(X)[\Delta, \Delta] = -97 / 4 < 0$. -/
theorem exists_neg_grassmannHess_fFull_inside_pi_div_four :
    ∃ (G : GroundTruthSVD 4 4 2) (X : StiefelElem 4 2) (Δ : Matrix (Fin 4) (Fin 2) ℝ),
      Antitone G.σ ∧
      (⟦X⟧ : GrassmannQuot 4 2) ∈ geodesicBall ⟦G.U⟧ (Real.pi / 6) ∧
      Δ ∈ tangentSubspace X.1 ∧
      grassmannHess (fFull G.matrix) X Δ = -(97 / 4 : ℝ) ∧
      grassmannHess (fFull G.matrix) X Δ < 0 := by
  let c : ℝ := Real.cos (Real.pi / 6)
  let s : ℝ := Real.sin (Real.pi / 6)
  have hc_val : c = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hs_val : s = 1 / 2 := Real.sin_pi_div_six
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (Real.pi / 6)
  let Um : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0
  have hU_st : Umᵀ * Um = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Um, Matrix.mul_apply, Function.swap]
  let U : StiefelElem 4 2 := ⟨Um, hU_st⟩
  let σ : Fin 2 → ℝ := ![10, 1]
  let G : GroundTruthSVD 4 4 2 := ⟨U, U, σ, fun i ↦ by fin_cases i <;> norm_num [σ]⟩
  have hant : Antitone G.σ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [G, σ]
  let Xm : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if j = 0 then (if i = 0 then c else if i = 2 then s else 0)
      else (if i = 1 then c else if i = 3 then s else 0)
  have hX_st : Xmᵀ * Xm = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Xm, Matrix.mul_apply, Fin.sum_univ_four, Function.swap]
    · nlinarith [hcs]
    · nlinarith [hcs]
  let X : StiefelElem 4 2 := ⟨Xm, hX_st⟩
  let Δ : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 1 then (if i = 0 then -s else if i = 2 then c else 0) else 0
  have hXΔ : X.1ᵀ * Δ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Xm, Δ, Matrix.mul_apply, Fin.sum_univ_four, Function.swap]; ring
  have hΔ_tan : Δ ∈ tangentSubspace X.1 := mem_tangentSubspace_iff.mpr hXΔ
  have hXtU : X.1ᵀ * U.1 = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, U, Xm, Um, Matrix.mul_apply, Function.swap]
  have hball : (⟦X⟧ : GrassmannQuot 4 2) ∈ geodesicBall ⟦G.U⟧ (Real.pi / 6) := by
    have hc_nn : 0 ≤ c := by rw [hc_val]; positivity
    let C := Matrix.CompactSVD.mk (1 : Matrix (Fin 2) (Fin 2) ℝ) ![c, c]
      (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hsvd : C.IsCompactSVD (X.1ᵀ * U.1) := by
      refine (Matrix.CompactSVD.isCompactSVD_iff C (X.1ᵀ * U.1)).mpr
        ⟨by simp [C], by simp [C], fun i ↦ by fin_cases i <;> exact hc_nn, ?_⟩
      rw [hXtU, Matrix.CompactSVD.eval_def]
      ext i j; fin_cases i <;> fin_cases j <;> simp [C]
    have hord : (C.castRank (min_self 2).symm).IsOrderedThinSVD (X.1ᵀ * U.1) :=
      ⟨hsvd.castRank (min_self 2).symm, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [C]⟩
    intro i; fin_cases i
    · rw [principalAngle_mk]
      have hsv0 : (X.1ᵀ * U.1).singularValue 0 = c := by
        simpa [Matrix.singularValue_def, C] using (hord.singularValues_eq ⟨0, by decide⟩).symm
      rw [hsv0, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    · rw [principalAngle_mk]
      have hsv1 : (X.1ᵀ * U.1).singularValue 1 = c := by
        simpa [Matrix.singularValue_def, C] using (hord.singularValues_eq ⟨1, by decide⟩).symm
      rw [hsv1, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hhess : grassmannHess (fFull G.matrix) X Δ = -(97 / 4 : ℝ) := by
    rw [grassmannHess_fFull G.matrix X hΔ_tan]
    let M2 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![100, 1, 0, 0]
    have hMMt : G.matrix * G.matrixᵀ = M2 := by
      rw [G.matrix_def]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, U, Um, σ, M2, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
          Function.swap];
        norm_num
    have h1 : (X.1ᵀ * G.matrix * G.matrixᵀ * X.1 * (Δᵀ * Δ)).trace = 3 / 4 := by
      have hXMX : X.1ᵀ * M2 * X.1 = Matrix.diagonal ![100 * c ^ 2, c ^ 2] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [X, Xm, M2, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four,
            Function.swap] <;> ring
      have hΔtΔ : Δᵀ * Δ = Matrix.diagonal ![0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Δ, Matrix.mul_apply, Fin.sum_univ_four, Function.swap]
        linear_combination hcs
      have hassoc : X.1ᵀ * G.matrix * G.matrixᵀ * X.1 = X.1ᵀ * M2 * X.1 := by
        rw [Matrix.mul_assoc X.1ᵀ G.matrix, hMMt]
      rw [hassoc, hXMX, hΔtΔ, Matrix.diagonal_mul_diagonal]
      simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply, ↓reduceIte, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_add,
        hc_val]
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have h2 : (Δᵀ * G.matrix * G.matrixᵀ * Δ).trace = 25 := by
      have hΔMΔ : Δᵀ * M2 * Δ = Matrix.diagonal ![0, 100 * s ^ 2] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Δ, M2, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four,
            Function.swap]; ring
      have hassoc : Δᵀ * G.matrix * G.matrixᵀ * Δ = Δᵀ * M2 * Δ := by
        rw [Matrix.mul_assoc Δᵀ G.matrix, hMMt]
      rw [hassoc, hΔMΔ]
      simp [Matrix.trace, Matrix.diag, hs_val]; norm_num
    have hquad : riemHessFullQuad G.matrix X.1 Δ =
        (X.1ᵀ * G.matrix * G.matrixᵀ * X.1 * (Δᵀ * Δ)).trace -
          (Δᵀ * G.matrix * G.matrixᵀ * Δ).trace := by
      have hPsym : (1 - X.1 * X.1ᵀ)ᵀ = 1 - X.1 * X.1ᵀ := by simp [Matrix.transpose_sub]
      have hPΔ : (1 - X.1 * X.1ᵀ) * Δ = Δ := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hXΔ, Matrix.mul_zero, sub_zero]
      have hΔtX : Δᵀ * X.1 = 0 := by
        rw [← Matrix.transpose_transpose X.1, ← Matrix.transpose_mul, hXΔ, Matrix.transpose_zero]
      have ht1 : ((Δ * Δᵀ * G.matrix)ᵀ * ((1 - X.1 * X.1ᵀ) * G.matrix)).trace =
          (Δᵀ * G.matrix * G.matrixᵀ * Δ).trace := by
        have hΔP : Δᵀ * (1 - X.1 * X.1ᵀ) = Δᵀ := by
          calc Δᵀ * (1 - X.1 * X.1ᵀ) = ((1 - X.1 * X.1ᵀ) * Δ)ᵀ := by
                rw [Matrix.transpose_mul, hPsym]
            _ = Δᵀ := by rw [hPΔ]
        calc ((Δ * Δᵀ * G.matrix)ᵀ * ((1 - X.1 * X.1ᵀ) * G.matrix)).trace
            = (G.matrixᵀ * Δ * (Δᵀ * (1 - X.1 * X.1ᵀ)) * G.matrix).trace := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          _ = (G.matrixᵀ * Δ * Δᵀ * G.matrix).trace := by rw [hΔP]
          _ = (Δᵀ * G.matrix * G.matrixᵀ * Δ).trace := by
              have hc := Matrix.trace_mul_comm (G.matrixᵀ * Δ) (Δᵀ * G.matrix)
              simpa only [Matrix.mul_assoc] using hc
      have ht2 : ‖(Δ * X.1ᵀ + X.1 * Δᵀ) * G.matrix‖ ^ 2 =
          (X.1ᵀ * G.matrix * G.matrixᵀ * X.1 * (Δᵀ * Δ)).trace +
            (Δᵀ * G.matrix * G.matrixᵀ * Δ).trace := by
        rw [frobenius_norm_sq_eq_trace]
        have hΔtX' : ∀ Z : Matrix (Fin 2) (Fin 4) ℝ, Δᵀ * (X.1 * Z) = 0 := fun Z ↦ by
          rw [← Matrix.mul_assoc, hΔtX, Matrix.zero_mul]
        have hXΔ' : ∀ Z : Matrix (Fin 2) (Fin 4) ℝ, X.1ᵀ * (Δ * Z) = 0 := fun Z ↦ by
          rw [← Matrix.mul_assoc, hXΔ, Matrix.zero_mul]
        have hXX' : ∀ Z : Matrix (Fin 2) (Fin 4) ℝ, X.1ᵀ * (X.1 * Z) = Z := fun Z ↦ by
          rw [← Matrix.mul_assoc, X.2, Matrix.one_mul]
        have hmid : (X.1 * Δᵀ + Δ * X.1ᵀ) * (Δ * X.1ᵀ + X.1 * Δᵀ) =
            X.1 * (Δᵀ * Δ) * X.1ᵀ + Δ * Δᵀ := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hΔtX', hXΔ', hXX',
            Matrix.mul_zero, add_zero, zero_add]
        have hmul : ((Δ * X.1ᵀ + X.1 * Δᵀ) * G.matrix)ᵀ *
              ((Δ * X.1ᵀ + X.1 * Δᵀ) * G.matrix) =
            G.matrixᵀ * X.1 * (Δᵀ * Δ) * X.1ᵀ * G.matrix + G.matrixᵀ * Δ * Δᵀ * G.matrix := by
          calc ((Δ * X.1ᵀ + X.1 * Δᵀ) * G.matrix)ᵀ * ((Δ * X.1ᵀ + X.1 * Δᵀ) * G.matrix)
              = G.matrixᵀ * ((X.1 * Δᵀ + Δ * X.1ᵀ) * (Δ * X.1ᵀ + X.1 * Δᵀ)) * G.matrix := by
                rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_mul,
                  Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
                  add_comm (Δ * X.1ᵀ)]
                simp only [Matrix.mul_assoc]
            _ = G.matrixᵀ * (X.1 * (Δᵀ * Δ) * X.1ᵀ + Δ * Δᵀ) * G.matrix := by rw [hmid]
            _ = G.matrixᵀ * X.1 * (Δᵀ * Δ) * X.1ᵀ * G.matrix +
                  G.matrixᵀ * Δ * Δᵀ * G.matrix := by
                simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        rw [hmul, Matrix.trace_add]
        have ha : (G.matrixᵀ * X.1 * (Δᵀ * Δ) * X.1ᵀ * G.matrix).trace =
            (X.1ᵀ * G.matrix * G.matrixᵀ * X.1 * (Δᵀ * Δ)).trace := by
          have hc := Matrix.trace_mul_comm (G.matrixᵀ * X.1 * (Δᵀ * Δ)) (X.1ᵀ * G.matrix)
          simpa only [Matrix.mul_assoc] using hc
        have hb : (G.matrixᵀ * Δ * Δᵀ * G.matrix).trace =
            (Δᵀ * G.matrix * G.matrixᵀ * Δ).trace := by
          have hc := Matrix.trace_mul_comm (G.matrixᵀ * Δ) (Δᵀ * G.matrix)
          simpa only [Matrix.mul_assoc] using hc
        rw [ha, hb]
      rw [riemHessFullQuad_def, ht1, ht2]; ring
    rw [hquad, h1, h2]; norm_num
  exact ⟨G, X, Δ, hant, hball, hΔ_tan, hhess, by rw [hhess]; norm_num⟩

/-- Negative Hessian direction outside $\pi / 4$: for any ground truth $M = U \Sigma V^\top$ of
rank $r > 0$ and any $X \in \mathrm{St}(m, r)$, if $\theta_{i_0}([X], [U]) > \pi / 4$ for some
$i_0 \in \mathrm{Fin}\,r$, then there exists $\Delta \in T_X \mathrm{Gr}(m, r)$ along which
$\mathrm{hess}\, f_{\mathrm{full}}(X)[\Delta, \Delta] < 0$. -/
theorem exists_neg_grassmannHess_fFull_of_gt_pi_div_four {m n r : ℕ} (hr : 0 < r)
    (G : GroundTruthSVD m n r) {X : StiefelElem m r}
    {i₀ : Fin r} (hgt : Real.pi / 4 < principalAngle ⟦X⟧ ⟦G.U⟧ i₀) :
    ∃ Δ : Matrix (Fin m) (Fin r) ℝ, Δ ∈ tangentSubspace X.1 ∧
      grassmannHess (fFull G.matrix) X Δ < 0 := by
  let p : GrassmannQuot m r := ⟦X⟧
  obtain ⟨P⟩ := PrincipalAlignment.nonempty G.U p
  let θ := principalAngle p ⟦G.U⟧
  let E : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a b ↦ if a = i₀ ∧ b = i₀ then 1 else 0
  let Δ₀ := P.Δp * E
  have hΔ₀_tan : Δ₀ ∈ tangentSubspace P.Xp.1 := by
    rw [mem_tangentSubspace_iff]
    calc P.Xp.1ᵀ * (P.Δp * E) = (P.Xp.1ᵀ * P.Δp) * E := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [P.tangent, Matrix.zero_mul]
  have hsin_pos : 0 < Real.sin (θ i₀) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hgt])
      ((principalAngle_le_pi_div_two p ⟦G.U⟧ i₀).trans_lt (by linarith [Real.pi_pos]))
  let Gram := P.Δpᵀ * P.Δp
  have hcol_norm : ∀ j : Fin r, Gram j i₀ = if j = i₀ then 1 else 0 := fun j ↦ by
    have hgs := congrFun (congrFun P.gram_sin j) i₀
    change (Gram * Matrix.diagonal (fun k ↦ Real.sin (θ k))) j i₀ =
      Matrix.diagonal (fun k ↦ Real.sin (θ k)) j i₀ at hgs
    simp only [Matrix.mul_diagonal, Matrix.diagonal_apply] at hgs
    by_cases hj : j = i₀
    · rw [hj] at hgs ⊢
      simp only [↓reduceIte] at hgs ⊢
      exact mul_right_cancel₀ hsin_pos.ne' (hgs.trans (one_mul _).symm)
    · simp only [hj, ↓reduceIte] at hgs ⊢
      exact mul_right_cancel₀ hsin_pos.ne' (hgs.trans (zero_mul _).symm)
  have hEt : Eᵀ = E := by
    ext a b
    simp only [E, Matrix.transpose_apply, Matrix.of_apply]
    by_cases ha : a = i₀ <;> by_cases hb : b = i₀ <;> simp [ha, hb]
  have hΔtΔ : Δ₀ᵀ * Δ₀ = E := by
    calc Δ₀ᵀ * Δ₀ = E * Gram * E := by
          simp only [Δ₀, Gram, Matrix.transpose_mul, hEt, Matrix.mul_assoc]
      _ = E := by
          ext a b
          simp only [E, Matrix.mul_apply, Matrix.of_apply]
          by_cases ha : a = i₀ <;> by_cases hb : b = i₀
          · rw [ha, hb]; simp [hcol_norm i₀]
          · simp [hb]
          · simp [ha]
          · simp [ha, hb]
  have hΔpΔ : P.Δpᵀ * Δ₀ = E := by
    calc P.Δpᵀ * Δ₀ = Gram * E := by rw [← Matrix.mul_assoc]
      _ = E := by
          ext a b
          simp only [E, Matrix.mul_apply, Matrix.of_apply]
          by_cases hb : b = i₀
          · rw [hb]; simp [hcol_norm a]
          · simp [hb]
  have hDtΔp : Δ₀ᵀ * P.Δp = E := by
    calc Δ₀ᵀ * P.Δp = (P.Δpᵀ * Δ₀)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = E := by rw [hΔpΔ, hEt]
  have hhess₀ : grassmannHess (fFull G.matrix) P.Xp Δ₀ =
      P.xi G.σ i₀ i₀ * (Real.cos (θ i₀) ^ 2 - Real.sin (θ i₀) ^ 2) := by
    rw [grassmannHess_fFull_principalAlignment G P hΔ₀_tan]
    change (Matrix.diagonal (fun i ↦ Real.cos (θ i)) * (Δ₀ᵀ * Δ₀) *
          Matrix.diagonal (fun i ↦ Real.cos (θ i)) * P.xi G.σ).trace -
        (Matrix.diagonal (fun i ↦ Real.sin (θ i)) * (P.Δpᵀ * Δ₀) * (Δ₀ᵀ * P.Δp) *
          Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.xi G.σ).trace = _
    rw [hΔtΔ, hΔpΔ, hDtΔp]
    have hEE : E * E = E := by
      ext a b; simp only [E, Matrix.mul_apply, Matrix.of_apply]
      by_cases ha : a = i₀ <;> by_cases hb : b = i₀ <;> simp [ha, hb]
    rw [Matrix.mul_assoc (Matrix.diagonal (fun i ↦ Real.sin (θ i))) E E, hEE]
    have hdiagE : ∀ d : Fin r → ℝ,
        Matrix.diagonal d * E * Matrix.diagonal d = (d i₀ ^ 2) • E := fun d ↦ by
      ext a b
      simp only [E, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul]
      by_cases ha : a = i₀ <;> by_cases hb : b = i₀
      · rw [ha, hb]; simp; ring
      · simp [hb]
      · simp [ha]
      · simp [ha, hb]
    have htrE : (E * P.xi G.σ).trace = P.xi G.σ i₀ i₀ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, E, Matrix.of_apply]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single i₀]
        · simp
        · intro k _ hk; simp [hk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro a _ ha; exact Finset.sum_eq_zero fun k _ ↦ by simp [ha]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hdiagE, hdiagE, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      htrE, smul_eq_mul, smul_eq_mul]
    ring
  have hq_pos : 0 < P.xi G.σ i₀ i₀ := by
    have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    have hmin_pos : 0 < sigmaMin G.σ hr := by
      rw [sigmaMin_def]
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hne G.σ
      exact hj ▸ G.σ_pos j
    exact lt_of_lt_of_le (sq_pos_of_pos hmin_pos)
      (P.xi_diag_bounds G.σ hr (fun i ↦ (G.σ_pos i).le) i₀).1
  have hdiff_neg : Real.cos (θ i₀) ^ 2 - Real.sin (θ i₀) ^ 2 < 0 := by
    have hcos_lt : Real.cos (θ i₀) < Real.cos (Real.pi / 4) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos, hgt],
          (principalAngle_le_pi_div_two p ⟦G.U⟧ i₀).trans (by linarith [Real.pi_pos])⟩ hgt
    have hsin_gt : Real.sin (Real.pi / 4) < Real.sin (θ i₀) :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos, hgt],
          principalAngle_le_pi_div_two p ⟦G.U⟧ i₀⟩ hgt
    have hcos_nn : 0 ≤ Real.cos (θ i₀) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, hgt],
          (principalAngle_le_pi_div_two p ⟦G.U⟧ i₀).trans (by linarith [Real.pi_pos])⟩
    have hcs1 := Real.cos_pi_div_four
    have hcs2 := Real.sin_pi_div_four
    nlinarith
  have hneg₀ : grassmannHess (fFull G.matrix) P.Xp Δ₀ < 0 := by
    rw [hhess₀]; exact mul_neg_of_pos_of_neg hq_pos hdiff_neg
  obtain ⟨Q, hQ, hXval⟩ := (grassmannRel_def P.Xp X).mp (Quotient.exact P.mk_Xp)
  have hXeq : X = P.Xp.mulOrthogonal hQ := Subtype.ext hXval
  refine ⟨Δ₀ * Q, ?_, ?_⟩
  · rw [mem_tangentSubspace_iff, hXval, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc P.Xp.1ᵀ, mem_tangentSubspace_iff.mp hΔ₀_tan, Matrix.zero_mul,
      Matrix.mul_zero]
  · rw [hXeq, grassmannHess_mul_orthogonal (fFull G.matrix) P.Xp Δ₀ hQ]
    exact hneg₀

end HessianLandscape

/-! ### 2. Strong Geodesic Convexity and Non-Convexity Witness -/

section StrongConvexity

private lemma geodesicAlignment_curve_derivatives {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {p q : GrassmannQuot m r} (Gs : GeodesicAlignment p q) :
    let θ := principalAngle p q
    let γ' : ℝ → Matrix (Fin m) (Fin r) ℝ := fun t ↦
      -(Gs.Xp.1 * Matrix.diagonal (fun i ↦ θ i * Real.sin (t * θ i))) +
        Gs.Δp * Matrix.diagonal (fun i ↦ θ i * Real.cos (t * θ i))
    (∀ t : ℝ, HasDerivAt (fun s ↦ (Gs.curve s).1) (γ' t) t) ∧
      (∀ t : ℝ, γ' t ∈ tangentSubspace (Gs.curve t).1) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ fFull M ⟦Gs.curve s⟧)
        (((riemGradFull M (Gs.curve t).1)ᵀ * γ' t).trace) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ ((riemGradFull M (Gs.curve s).1)ᵀ * γ' s).trace)
        (riemHessFullQuad M (Gs.curve t).1 (γ' t)) t) := by
  intro θ γ'
  let γ := Gs.curve
  let γ'' : ℝ → Matrix (Fin m) (Fin r) ℝ := fun t ↦
    -((γ t).1 * Matrix.diagonal (fun i ↦ θ i ^ 2))
  have hγ_d : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ s).1) (γ' t) t := fun t ↦
    Gs.hasDerivAt_curve t
  have hγ'_d : ∀ t : ℝ, HasDerivAt γ' (γ'' t) t := fun t ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    simp only [γ', γ'', γ, GeodesicAlignment.curve_val, Matrix.add_apply, Matrix.neg_apply,
      Matrix.mul_diagonal]
    have hθ : HasDerivAt (fun s : ℝ ↦ s * θ j) (θ j) t :=
      ((hasDerivAt_id t).mul_const (θ j)).congr_deriv (one_mul (θ j))
    have hL : HasDerivAt (fun s ↦ -(Gs.Xp.1 i j * (θ j * Real.sin (s * θ j))))
        (-(Gs.Xp.1 i j * (θ j * (Real.cos (t * θ j) * θ j)))) t :=
      ((hθ.sin.const_mul (θ j)).const_mul (Gs.Xp.1 i j)).neg
    have hR : HasDerivAt (fun s ↦ Gs.Δp i j * (θ j * Real.cos (s * θ j)))
        (Gs.Δp i j * (θ j * (-Real.sin (t * θ j) * θ j))) t :=
      (hθ.cos.const_mul (θ j)).const_mul (Gs.Δp i j)
    exact (hL.add hR).congr_deriv (by ring)
  have htan_all : ∀ t : ℝ, γ' t ∈ tangentSubspace (γ t).1 := fun t ↦ by
    rw [mem_tangentSubspace_iff]
    have hΔtX : Gs.Δpᵀ * Gs.Xp.1 = 0 := by
      rw [← Matrix.transpose_transpose Gs.Xp.1, ← Matrix.transpose_mul, Gs.tangent,
        Matrix.transpose_zero]
    let Gram := Gs.Δpᵀ * Gs.Δp
    have hgram : Gram * Matrix.diagonal θ = Matrix.diagonal θ := by
      ext i j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_apply]
      by_cases h0 : θ j = 0
      · simp only [h0, mul_zero, eq_comm (a := (0 : ℝ)), ite_eq_right_iff]
        rintro rfl
        exact h0
      · have hsin_pos : 0 < Real.sin (θ j) :=
          Real.sin_pos_of_pos_of_lt_pi
            (lt_of_le_of_ne (principalAngle_nonneg p q j) (Ne.symm h0))
            ((principalAngle_le_pi_div_two p q j).trans_lt (by linarith [Real.pi_pos]))
        have hgs := congrFun (congrFun Gs.gram_sin i) j
        change (Gram * Matrix.diagonal (fun k ↦ Real.sin (θ k))) i j =
          Matrix.diagonal (fun k ↦ Real.sin (θ k)) i j at hgs
        simp only [Matrix.mul_diagonal, Matrix.diagonal_apply] at hgs
        by_cases hij : i = j
        · rw [hij] at hgs ⊢
          simp only [↓reduceIte] at hgs ⊢
          rw [mul_right_cancel₀ hsin_pos.ne' (hgs.trans (one_mul _).symm), one_mul]
        · simp only [hij, ↓reduceIte] at hgs ⊢
          rw [mul_right_cancel₀ hsin_pos.ne' (hgs.trans (zero_mul _).symm), zero_mul]
    let C := Matrix.diagonal (fun i ↦ Real.cos (t * θ i))
    let S := Matrix.diagonal (fun i ↦ Real.sin (t * θ i))
    let DC := Matrix.diagonal (fun i ↦ θ i * Real.cos (t * θ i))
    let DS := Matrix.diagonal (fun i ↦ θ i * Real.sin (t * θ i))
    have hΔDC : Gram * DC = DC := by
      have hDC : DC = Matrix.diagonal θ * C := by rw [Matrix.diagonal_mul_diagonal]
      rw [hDC, ← Matrix.mul_assoc, hgram]
    calc (γ t).1ᵀ * γ' t
        = (C * Gs.Xp.1ᵀ + S * Gs.Δpᵀ) * (-(Gs.Xp.1 * DS) + Gs.Δp * DC) := by
          simp only [γ, GeodesicAlignment.curve_val, γ', Matrix.transpose_add, Matrix.transpose_mul,
            Matrix.diagonal_transpose]; rfl
      _ = -(C * (Gs.Xp.1ᵀ * Gs.Xp.1) * DS) + C * (Gs.Xp.1ᵀ * Gs.Δp) * DC -
            S * (Gs.Δpᵀ * Gs.Xp.1) * DS + S * (Gram * DC) := by
          simp only [Gram, Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]
          abel
      _ = -(C * DS) + S * DC := by
          simp only [Gs.Xp.2, Gs.tangent, hΔtX, hΔDC, Matrix.mul_one, Matrix.mul_zero,
            Matrix.zero_mul, add_zero, sub_zero]
      _ = 0 := by
          dsimp only [C, S, DC, DS]
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · rw [hij]; simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.neg_apply,
              Matrix.zero_apply]; ring
          · simp [hij]
  have hacc : ∀ t : ℝ, (1 - (γ t).1 * (γ t).1ᵀ) * γ'' t = 0 := fun t ↦ by
    calc (1 - (γ t).1 * (γ t).1ᵀ) * γ'' t
        = -(((1 - (γ t).1 * (γ t).1ᵀ) * (γ t).1) * Matrix.diagonal (fun i ↦ θ i ^ 2)) := by
          simp only [γ'', Matrix.mul_neg, Matrix.mul_assoc]
      _ = 0 := by
          have h0 : (1 - (γ t).1 * (γ t).1ᵀ) * (γ t).1 = 0 := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, (γ t).2, Matrix.mul_one,
              sub_self]
          rw [h0, Matrix.zero_mul, neg_zero]
  exact ⟨hγ_d, htan_all,
    fun t ↦ hasDerivAt_fFull_eq_inner_riemGradFull M γ (hγ_d t),
    fun t ↦ secondDeriv_fFull_along_geodesic M γ γ' (hγ_d t) rfl (hγ'_d t) (htan_all t) (hacc t)⟩

/-- Sharp strong geodesic convexity on $\mathcal{N}_{[U]}(\phi)$: for $0 < r$ and
$0 \le \phi < \pi / 2$ satisfying $\sigma_{\max} \sin\phi < \sigma_{\min} \cos\phi$ (in particular
for any $\phi \in [0, \pi / 4)$ when $r = 1$ or $\sigma_{\min} = \sigma_{\max}$), with
$\mu := \sigma_{\min}^2 \cos^2\phi - \sigma_{\max}^2 \sin^2\phi > 0$, any
$p, q \in \mathcal{N}_{[U]}(\phi)$ and any minimizing `GeodesicAlignment p q` satisfy
$f_{\mathrm{full}}(q) \ge f_{\mathrm{full}}(p) +
\langle \mathrm{grad}\, f_{\mathrm{full}}(G_{\mathrm{p}}(0)), G_{\mathrm{p}}'(0) \rangle +
\frac{\mu}{2} \mathrm{dist}_{\mathrm{a}}(p, q)^2$. -/
theorem fFull_stronglyGeodesicallyConvex_of_kappa {m n r : ℕ} (hr : 0 < r)
    (G : GroundTruthSVD m n r)
    {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ < Real.pi / 2)
    (hκ : sigmaMax G.σ hr * Real.sin φ < sigmaMin G.σ hr * Real.cos φ)
    {p q : GrassmannQuot m r} (hp : p ∈ geodesicBall ⟦G.U⟧ φ)
    (hq : q ∈ geodesicBall ⟦G.U⟧ φ) (Gs : GeodesicAlignment p q) :
    let μ : ℝ := sigmaMin G.σ hr ^ 2 * Real.cos φ ^ 2 - sigmaMax G.σ hr ^ 2 * Real.sin φ ^ 2
    let v₀ : Matrix (Fin m) (Fin r) ℝ := Gs.Δp * Matrix.diagonal (principalAngle p q)
    fFull G.matrix p + ⟪grassmannGrad (fFull G.matrix) Gs.Xp, v₀⟫_ℝ +
        (μ / 2) * arcDist p q ^ 2 ≤
      fFull G.matrix q := by
  intro μ v₀
  have hφ_lt_pi4 : φ < Real.pi / 4 := by
    have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    have hmin_pos : 0 < sigmaMin G.σ hr := by
      rw [sigmaMin_def]; obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne G.σ
      exact hi ▸ G.σ_pos i
    have hmin_le_max : sigmaMin G.σ hr ≤ sigmaMax G.σ hr := by
      let i0 : Fin r := ⟨0, hr⟩
      exact (sigmaMin_le G.σ hr i0).trans (le_sigmaMax G.σ hr i0)
    have hsin_lt_cos : Real.sin φ < Real.cos φ := by
      by_contra hle; push Not at hle
      have hsin_nn : 0 ≤ Real.sin φ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos])
      nlinarith
    by_contra hle; push Not at hle
    have hcos_le : Real.cos φ ≤ Real.cos (Real.pi / 4) :=
      Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨hφ0, hφ1.le.trans (by linarith [Real.pi_pos])⟩ hle
    have hsin_ge : Real.sin (Real.pi / 4) ≤ Real.sin φ :=
      Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos, hφ0], hφ1.le⟩ hle
    rw [Real.cos_pi_div_four] at hcos_le
    rw [Real.sin_pi_div_four] at hsin_ge
    linarith
  let θ := principalAngle p q
  let γ' : ℝ → Matrix (Fin m) (Fin r) ℝ := fun t ↦
    -(Gs.Xp.1 * Matrix.diagonal (fun i ↦ θ i * Real.sin (t * θ i))) +
      Gs.Δp * Matrix.diagonal (fun i ↦ θ i * Real.cos (t * θ i))
  obtain ⟨hγ_d, htan_all, hg_d, hg'_d⟩ := geodesicAlignment_curve_derivatives G.matrix Gs
  let g : ℝ → ℝ := fun t ↦ fFull G.matrix ⟦Gs.curve t⟧
  let g' : ℝ → ℝ := fun t ↦ ((riemGradFull G.matrix (Gs.curve t).1)ᵀ * γ' t).trace
  have hlt_pq : ∀ i : Fin r, principalAngle p q i < Real.pi / 2 :=
    (forall_principalAngle_lt_pi_div_two_of_mem_geodesicBall hφ0 hφ_lt_pi4 hp hq).2
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (⟦Gs.curve t⟧ : GrassmannQuot m r) ∈ geodesicBall ⟦G.U⟧ φ := fun t ht ↦ by
    rw [← shortestGeodesic_eq_mk_curve_of_lt_pi_div_two hlt_pq Gs t]
    exact geodesicBall_isGeodesicallyConvex ⟦G.U⟧ hφ0 hφ_lt_pi4 hp hq ht
  have hspeed : ∀ t : ℝ, ‖γ' t‖ ^ 2 = arcDist p q ^ 2 := fun t ↦ by
    have hd : deriv (fun s ↦ (Gs.curve s).1) t = γ' t := (hγ_d t).deriv
    rw [← hd, Gs.arcDist_curve_and_speed.2.2 t]
  have hhess_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      μ * arcDist p q ^ 2 ≤ riemHessFullQuad G.matrix (Gs.curve t).1 (γ' t) := fun t ht ↦ by
    rw [← grassmannHess_fFull G.matrix (Gs.curve t) (htan_all t), ← hspeed t]
    exact grassmannHess_fFull_ge_of_kappa_le hr G hφ0 hφ1 (hγ_mem t ht) (htan_all t)
  let c : ℝ := μ * arcDist p q ^ 2
  let h : ℝ → ℝ := fun t ↦ g t - g 0 - g' 0 * t - (c / 2) * t ^ 2
  let h' : ℝ → ℝ := fun t ↦ g' t - g' 0 - c * t
  have hh_d : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ g s - g 0) (g' t - 0) t :=
      (hg_d t).sub (hasDerivAt_const t (g 0))
    have h2 : HasDerivAt (fun s ↦ g s - g 0 - g' 0 * s) (g' t - 0 - g' 0 * 1) t :=
      h1.sub ((hasDerivAt_id t).const_mul (g' 0))
    have h3 : HasDerivAt (fun s : ℝ ↦ (c / 2) * s ^ 2) ((c / 2) * (2 * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul (c / 2)
    have h4 : HasDerivAt h (g' t - 0 - g' 0 * 1 - (c / 2) * (2 * t ^ (2 - 1))) t :=
      h2.sub h3
    exact h4.congr_deriv (by dsimp only [h']; ring)
  have hh'_d : ∀ t : ℝ, HasDerivAt h' (riemHessFullQuad G.matrix (Gs.curve t).1 (γ' t) - c) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun s ↦ g' s - g' 0)
          (riemHessFullQuad G.matrix (Gs.curve t).1 (γ' t) - 0) t :=
        (hg'_d t).sub (hasDerivAt_const t (g' 0))
      have h2 : HasDerivAt h'
          (riemHessFullQuad G.matrix (Gs.curve t).1 (γ' t) - 0 - c * 1) t :=
        h1.sub ((hasDerivAt_id t).const_mul c)
      exact h2.congr_deriv (by ring)
  have hh'_mono : MonotoneOn h' (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun t ↦ (hh'_d t).continuousAt))
      (fun t _ ↦ (hh'_d t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hh'_d t).deriv]
    exact sub_nonneg.mpr (hhess_ge t (interior_subset ht))
  have hh'_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h' t := fun t ht ↦ by
    have h0 : h' 0 = 0 := by simp [h']
    rw [← h0]
    exact hh'_mono ⟨le_rfl, zero_le_one⟩ ht ht.1
  have hh_mono : MonotoneOn h (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun t ↦ (hh_d t).continuousAt))
      (fun t _ ↦ (hh_d t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hh_d t).deriv]
        exact hh'_nn t (interior_subset ht)
  have hh1 : 0 ≤ h 1 := by
    have h0 : h 0 = 0 := by simp [h]
    rw [← h0]
    exact hh_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hg0 : g 0 = fFull G.matrix p := by
    simp only [g]; rw [Gs.curve_zero, Gs.mk_Xp]
  have hg1 : g 1 = fFull G.matrix q := by
    simp only [g]; rw [Gs.curve_one, Gs.mk_Yp]
  have hγ'0_eq : γ' 0 = v₀ := by simp [γ', v₀, θ]
  have hg'0 : g' 0 = ⟪grassmannGrad (fFull G.matrix) Gs.Xp, v₀⟫_ℝ := by
    simp only [g', Gs.curve_zero, hγ'0_eq, grassmannGrad_fFull,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  dsimp only [h, c] at hh1
  rw [hg0, hg1, hg'0] at hh1
  linarith

/-- Boundary geodesic convexity at $\phi = \pi / 4$ in the isotropic / rank-$1$ case: when all
singular values of $M$ are equal, $f_{\mathrm{full}}$ is geodesically convex on
$\mathcal{N}_{[U]}(\pi / 4)$ along the boundary minimizing geodesic. -/
theorem fFull_geodesicallyConvex_pi_div_four_of_iso {m n r : ℕ} (hr : 0 < r)
    (G : GroundTruthSVD m n r) {σ₀ : ℝ} (hσ : ∀ i : Fin r, G.σ i = σ₀)
    {p q : GrassmannQuot m r} (hp : p ∈ geodesicBall ⟦G.U⟧ (Real.pi / 4))
    (hq : q ∈ geodesicBall ⟦G.U⟧ (Real.pi / 4)) :
    ∃ Gs : GeodesicAlignment p q,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        fFull G.matrix ⟦Gs.curve t⟧ ≤
          (1 - t) * fFull G.matrix p + t * fFull G.matrix q := by
  obtain ⟨Gs, hGs⟩ := exists_shortestGeodesic_subset_geodesicBall_pi_div_four ⟦G.U⟧ hp hq
  refine ⟨Gs, fun t ht ↦ ?_⟩
  let θ := principalAngle p q
  let γ' : ℝ → Matrix (Fin m) (Fin r) ℝ := fun s ↦
    -(Gs.Xp.1 * Matrix.diagonal (fun i ↦ θ i * Real.sin (s * θ i))) +
      Gs.Δp * Matrix.diagonal (fun i ↦ θ i * Real.cos (s * θ i))
  obtain ⟨_, htan_all, hg_d, hg'_d⟩ := geodesicAlignment_curve_derivatives G.matrix Gs
  let g : ℝ → ℝ := fun s ↦ fFull G.matrix ⟦Gs.curve s⟧
  let g' : ℝ → ℝ := fun s ↦ ((riemGradFull G.matrix (Gs.curve s).1)ᵀ * γ' s).trace
  have hg''_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ riemHessFullQuad G.matrix (Gs.curve s).1 (γ' s) :=
    fun s hs ↦ by
      rw [← grassmannHess_fFull G.matrix (Gs.curve s) (htan_all s)]
      exact grassmannHess_fFull_nonneg_of_const_sigma hr G hσ (hGs s hs) (htan_all s)
  have hEq : deriv g = g' := funext fun u ↦ (hg_d u).deriv
  have hg_conv : ConvexOn ℝ (Set.Icc 0 1) g :=
    convexOn_of_deriv2_nonneg' (convex_Icc 0 1)
      (fun s _ ↦ (hg_d s).differentiableAt.differentiableWithinAt)
      (by rw [hEq]; exact fun s _ ↦ (hg'_d s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hEq, (hg'_d s).deriv]
        exact hg''_nn s hs
  have hconv := hg_conv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hg0 : g 0 = fFull G.matrix p := by simp only [g]; rw [Gs.curve_zero, Gs.mk_Xp]
  have hg1 : g 1 = fFull G.matrix q := by simp only [g]; rw [Gs.curve_one, Gs.mk_Yp]
  simpa only [smul_eq_mul, hg0, hg1, mul_zero, mul_one, zero_add] using hconv

private lemma singularValue_diagonal_one_of_mem_Icc {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (Matrix.diagonal ![1, c]).singularValue 0 = 1 ∧
      (Matrix.diagonal ![1, c]).singularValue 1 = c := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, c]
  let C := Matrix.CompactSVD.mk (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, c]
    (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hsvd : C.IsCompactSVD D := by
    refine (Matrix.CompactSVD.isCompactSVD_iff C D).mpr
      ⟨by simp [C], by simp [C], fun i ↦ by fin_cases i <;> simp [C, hc0], ?_⟩
    rw [Matrix.CompactSVD.eval_def]
    simp [C, D]
  have hord : (C.castRank (min_self 2).symm).IsOrderedThinSVD D :=
    ⟨hsvd.castRank (min_self 2).symm, fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [C]⟩
  exact ⟨by simpa [Matrix.singularValue_def, C] using (hord.singularValues_eq ⟨0, by decide⟩).symm,
    by simpa [Matrix.singularValue_def, C] using (hord.singularValues_eq ⟨1, by decide⟩).symm⟩

private noncomputable def ceUm : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0

private noncomputable def ceU : StiefelElem 4 2 :=
  ⟨ceUm, by ext i j; fin_cases i <;> fin_cases j <;> simp [ceUm, Matrix.mul_apply, Function.swap]⟩

private noncomputable def ceG : GroundTruthSVD 4 4 2 :=
  ⟨ceU, ceU, ![10, 1], fun i ↦ by fin_cases i <;> norm_num⟩

private noncomputable def ceXm : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if j = 0 then
      if i = 0 then Real.cos (Real.pi / 6) else if i = 2 then Real.sin (Real.pi / 6) else 0
    else
      if i = 1 then Real.cos (Real.pi / 6) else if i = 3 then Real.sin (Real.pi / 6) else 0

private noncomputable def ceX : StiefelElem 4 2 :=
  ⟨ceXm, by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ceXm, Matrix.mul_apply, Fin.sum_univ_four, Function.swap]
    · ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
    · ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num⟩

private noncomputable def ceDelta : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if j = 1 then
      if i = 0 then -Real.sin (Real.pi / 6) else if i = 2 then Real.cos (Real.pi / 6) else 0
    else 0

private noncomputable def ceCurve (t : ℝ) : StiefelElem 4 2 :=
  ⟨ceX.1 * Matrix.diagonal ![1, Real.cos t] + ceDelta * Matrix.diagonal ![0, Real.sin t], by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ceX, ceXm, ceDelta, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four,
        Function.swap]
    · ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
    · ring
    · ring
    · ring_nf; rw [Real.sq_sqrt (by norm_num)]; linear_combination Real.cos_sq_add_sin_sq t⟩

private lemma ceCurve_mem_ball {t : ℝ} (ht : t ∈ Set.Icc (-(1 / 10 : ℝ)) (1 / 10)) :
    (⟦ceCurve t⟧ : GrassmannQuot 4 2) ∈ geodesicBall ⟦ceG.U⟧ (Real.pi / 4) := by
  let c : ℝ := Real.cos (Real.pi / 6)
  let s : ℝ := Real.sin (Real.pi / 6)
  have hc_val : c = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hs_val : s = 1 / 2 := Real.sin_pi_div_six
  refine (mem_geodesicBall_iff_forall_colSubspace (ceCurve t) ceG.U (by positivity)
    (by linarith only [Real.pi_pos])).mpr fun x hx ↦ ?_
  rcases hx with ⟨v, rfl⟩
  have hnorm : ‖(ceCurve t).1.toEuclideanLin v‖ = ‖v‖ :=
    norm_toEuclideanLin_of_isOrthonormalCols (ceCurve t).2 v
  rw [hnorm]
  let MUtX : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then c else -s * Real.sin t)
      else (if j = 0 then 0 else c * Real.cos t)
  have hUtX : ceG.U.1ᵀ * (ceCurve t).1 = MUtX := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ceG, ceU, ceUm, ceCurve, ceX, ceXm, ceDelta, MUtX, c, s, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_four, Function.swap]
  have hsq : (Real.cos (Real.pi / 4) * ‖v‖) ^ 2 ≤
      ‖ceG.U.1ᵀ.toEuclideanLin ((ceCurve t).1.toEuclideanLin v)‖ ^ 2 := by
    have hmul : ceG.U.1ᵀ.toEuclideanLin ((ceCurve t).1.toEuclideanLin v) =
        (ceG.U.1ᵀ * (ceCurve t).1).toEuclideanLin v := by
      ext i
      change (ceG.U.1ᵀ *ᵥ ((ceCurve t).1 *ᵥ v.ofLp)) i =
        ((ceG.U.1ᵀ * (ceCurve t).1) *ᵥ v.ofLp) i
      rw [Matrix.mulVec_mulVec]
    rw [hmul, hUtX, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Real.norm_eq_abs, sq_abs, MUtX, Matrix.of_apply, ↓reduceIte, Fin.isValue,
      one_ne_zero]
    have hcos_t : Real.cos (1 / 10 : ℝ) ≤ Real.cos t := by
      rcases le_total 0 t with h0 | h0
      · exact Real.antitoneOn_cos ⟨h0, by linarith only [ht.2, Real.pi_gt_three]⟩
          ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩ ht.2
      · rw [← Real.cos_neg t]
        exact Real.antitoneOn_cos
          ⟨by linarith only [h0], by linarith only [ht.1, Real.pi_gt_three]⟩
          ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩ (by linarith only [ht.1])
    have hsin_t_le : |Real.sin t| ≤ 1 / 10 := Real.abs_sin_le_abs.trans (abs_le.mpr ht)
    have hcos10 : (99 / 100 : ℝ) ≤ Real.cos (1 / 10 : ℝ) := by
      have h1 : 1 - (1 / 10 : ℝ) ^ 2 / 2 ≤ Real.cos (1 / 10 : ℝ) :=
        Real.one_sub_sq_div_two_le_cos (x := (1 / 10 : ℝ))
      linarith only [h1]
    have hc2 : c ^ 2 = 3 / 4 := by
      rw [hc_val, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hcos_pi4 : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hcos_t_sq : (99 / 100 : ℝ) ^ 2 ≤ Real.cos t ^ 2 :=
      (sq_le_sq₀ (by norm_num) (by linarith only [hcos10, hcos_t])).mpr (hcos10.trans hcos_t)
    have hc_le1 : c ≤ 1 := by
      rw [hc_val]
      have h3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith only [h3]
    have hcs_bd : c * (1 / 10 : ℝ) * s ≤ 1 / 20 := by
      rw [hs_val]; linarith only [hc_le1]
    let v0 : ℝ := v.ofLp 0
    let v1 : ℝ := v.ofLp 1
    change (Real.cos (Real.pi / 4) * ‖v‖) ^ 2 ≤
      (c * v0 + -s * Real.sin t * v1) ^ 2 + (0 * v0 + c * Real.cos t * v1) ^ 2
    have h2ab : -2 * (c * Real.sin t * s * (v0 * v1)) ≥
        -(c * (1 / 10 : ℝ) * s) * (v0 ^ 2 + v1 ^ 2) := by
      have h1 : |2 * (v0 * v1)| ≤ v0 ^ 2 + v1 ^ 2 := by
        have ha := sq_nonneg (v0 + v1)
        have hb := sq_nonneg (v0 - v1)
        have ha' : v0 ^ 2 + 2 * (v0 * v1) + v1 ^ 2 = (v0 + v1) ^ 2 := by ring
        have hb' : v0 ^ 2 - 2 * (v0 * v1) + v1 ^ 2 = (v0 - v1) ^ 2 := by ring
        rw [abs_le]
        exact ⟨by linarith only [ha, ha'], by linarith only [hb, hb']⟩
      have hcs_nn : 0 ≤ c * s := by rw [hc_val, hs_val]; positivity
      have hbd : |2 * (c * Real.sin t * s * (v0 * v1))| ≤
          c * (1 / 10 : ℝ) * s * (v0 ^ 2 + v1 ^ 2) := by
        calc |2 * (c * Real.sin t * s * (v0 * v1))|
            = (c * s) * |Real.sin t| * |2 * (v0 * v1)| := by
              rw [show 2 * (c * Real.sin t * s * (v0 * v1)) =
                (c * s) * Real.sin t * (2 * (v0 * v1)) by ring, abs_mul, abs_mul,
                abs_of_nonneg hcs_nn]
          _ ≤ (c * s) * (1 / 10 : ℝ) * (v0 ^ 2 + v1 ^ 2) := by gcongr
          _ = c * (1 / 10 : ℝ) * s * (v0 ^ 2 + v1 ^ 2) := by ring
      have hle := (le_abs_self (2 * (c * Real.sin t * s * (v0 * v1)))).trans hbd
      linarith only [hle]
    have hmid_bd : (c ^ 2 - c * (1 / 10) * s) * v0 ^ 2 +
          (c ^ 2 * Real.cos t ^ 2 - c * (1 / 10) * s) * v1 ^ 2 ≤
        (c * v0 + -s * Real.sin t * v1) ^ 2 + (0 * v0 + c * Real.cos t * v1) ^ 2 := by
      have hnn := sq_nonneg (s * Real.sin t * v1)
      linarith only [h2ab, hnn]
    have hcoeff1 : 1 / 2 ≤ c ^ 2 * Real.cos t ^ 2 - c * (1 / 10 : ℝ) * s := by
      rw [hc2]
      have h99 : (9801 / 10000 : ℝ) ≤ Real.cos t ^ 2 := by
        norm_num at hcos_t_sq; exact hcos_t_sq
      linarith only [h99, hcs_bd]
    have hcoeff0 : 1 / 2 ≤ c ^ 2 - c * (1 / 10 : ℝ) * s := by
      linarith only [hc2, hcs_bd]
    have htot : (Real.cos (Real.pi / 4) * ‖v‖) ^ 2 = (1 / 2 : ℝ) * (v0 ^ 2 + v1 ^ 2) := by
      rw [mul_pow, hcos_pi4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v0, v1, Real.norm_eq_abs, sq_abs]
    rw [htot]
    calc (1 / 2 : ℝ) * (v0 ^ 2 + v1 ^ 2)
        = (1 / 2 : ℝ) * v0 ^ 2 + (1 / 2 : ℝ) * v1 ^ 2 := by ring
      _ ≤ (c ^ 2 - c * (1 / 10) * s) * v0 ^ 2 +
            (c ^ 2 * Real.cos t ^ 2 - c * (1 / 10) * s) * v1 ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hcoeff0 (sq_nonneg v0))
            (mul_le_mul_of_nonneg_right hcoeff1 (sq_nonneg v1))
      _ ≤ (c * v0 + -s * Real.sin t * v1) ^ 2 + (0 * v0 + c * Real.cos t * v1) ^ 2 := hmid_bd
  have hcos_nn : 0 ≤ Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  exact (sq_le_sq₀ (mul_nonneg hcos_nn (norm_nonneg v)) (norm_nonneg _)).mp hsq

private lemma ceCurve_midpoint :
    shortestGeodesic (⟦ceCurve (-(1 / 10 : ℝ))⟧ : GrassmannQuot 4 2)
      ⟦ceCurve (1 / 10 : ℝ)⟧ (1 / 2) = ⟦ceX⟧ := by
  let t0 : ℝ := 1 / 10
  let Xp := ceCurve (-t0)
  let Yp := ceCurve t0
  have hXΔ : ceX.1ᵀ * ceDelta = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ceX, ceXm, ceDelta, Matrix.mul_apply, Fin.sum_univ_four, Function.swap]; ring
  have hΔX : ceDeltaᵀ * ceX.1 = 0 := by
    rw [← Matrix.transpose_zero, ← hXΔ, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hΔΔ : ceDeltaᵀ * ceDelta = Matrix.diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ceDelta, Matrix.mul_apply, Fin.sum_univ_four, Function.swap]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hXp_val : Xp.1 =
      ceX.1 * Matrix.diagonal ![1, Real.cos (-t0)] +
        ceDelta * Matrix.diagonal ![0, Real.sin (-t0)] := rfl
  have hYp_val : Yp.1 =
      ceX.1 * Matrix.diagonal ![1, Real.cos t0] +
        ceDelta * Matrix.diagonal ![0, Real.sin t0] := rfl
  have hXpYp : Xp.1ᵀ * Yp.1 = Matrix.diagonal ![1, Real.cos (2 * t0)] := by
    rw [hXp_val, hYp_val]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ceX.1ᵀ ceX.1, ceX.2,
      ← Matrix.mul_assoc ceX.1ᵀ ceDelta, hXΔ,
      ← Matrix.mul_assoc ceDeltaᵀ ceX.1, hΔX,
      ← Matrix.mul_assoc ceDeltaᵀ ceDelta, hΔΔ]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.diagonal_mul_diagonal]
    have hcos2 : Real.cos (2 * t0) = Real.cos t0 ^ 2 - Real.sin t0 ^ 2 := by
      rw [two_mul, Real.cos_add]; ring
    ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_neg, Real.sin_neg, hcos2]
    ring
  have hang_pq : principalAngle (⟦Xp⟧ : GrassmannQuot 4 2) ⟦Yp⟧ = ![0, 2 * t0] := by
    have hcos_nn : 0 ≤ Real.cos (2 * t0) :=
      Real.cos_nonneg_of_mem_Icc ⟨by norm_num [t0]; linarith only [Real.pi_gt_three],
        by norm_num [t0]; linarith only [Real.pi_gt_three]⟩
    obtain ⟨hsv0, hsv1⟩ := singularValue_diagonal_one_of_mem_Icc hcos_nn (Real.cos_le_one (2 * t0))
    ext i
    rw [principalAngle_mk, hXpYp]
    fin_cases i
    · change Real.arccos ((Matrix.diagonal ![1, Real.cos (2 * t0)]).singularValue 0) = 0
      rw [hsv0, Real.arccos_one]
    · change Real.arccos ((Matrix.diagonal ![1, Real.cos (2 * t0)]).singularValue 1) = 2 * t0
      rw [hsv1, Real.arccos_cos (by norm_num [t0])
        (by norm_num [t0]; linarith only [Real.pi_gt_three])]
  let Δpq : Matrix (Fin 4) (Fin 2) ℝ :=
    ceX.1 * Matrix.diagonal ![0, Real.sin t0] + ceDelta * Matrix.diagonal ![0, Real.cos t0]
  have hΔpq_tan : Xp.1ᵀ * Δpq = 0 := by
    rw [hXp_val]; dsimp only [Δpq]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ceX.1ᵀ ceX.1, ceX.2,
      ← Matrix.mul_assoc ceX.1ᵀ ceDelta, hXΔ,
      ← Matrix.mul_assoc ceDeltaᵀ ceX.1, hΔX,
      ← Matrix.mul_assoc ceDeltaᵀ ceDelta, hΔΔ]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_neg, Real.sin_neg]; ring
  have hΔpq_gram :
      Δpqᵀ * Δpq * Matrix.diagonal
          (fun i ↦ Real.sin (principalAngle (⟦Xp⟧ : GrassmannQuot 4 2) ⟦Yp⟧ i)) =
        Matrix.diagonal
          (fun i ↦ Real.sin (principalAngle (⟦Xp⟧ : GrassmannQuot 4 2) ⟦Yp⟧ i)) := by
    have h1 : Δpqᵀ * Δpq = Matrix.diagonal ![0, 1] := by
      dsimp only [Δpq]
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.diagonal_transpose,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ceX.1ᵀ ceX.1, ceX.2,
        ← Matrix.mul_assoc ceX.1ᵀ ceDelta, hXΔ,
        ← Matrix.mul_assoc ceDeltaᵀ ceX.1, hΔX,
        ← Matrix.mul_assoc ceDeltaᵀ ceDelta, hΔΔ]
      simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp
      linear_combination Real.sin_sq_add_cos_sq t0
    rw [h1, hang_pq, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hΔpq_res : (1 - Xp.1 * Xp.1ᵀ) * Yp.1 =
      Δpq * Matrix.diagonal
        (fun i ↦ Real.sin (principalAngle (⟦Xp⟧ : GrassmannQuot 4 2) ⟦Yp⟧ i)) := by
    have h1 : Yp.1 =
        Xp.1 * Matrix.diagonal
            (fun i ↦ Real.cos (principalAngle (⟦Xp⟧ : GrassmannQuot 4 2) ⟦Yp⟧ i)) +
          Δpq * Matrix.diagonal
            (fun i ↦ Real.sin (principalAngle (⟦Xp⟧ : GrassmannQuot 4 2) ⟦Yp⟧ i)) := by
      rw [hang_pq, hYp_val, hXp_val]; dsimp only [Δpq]
      simp only [Matrix.add_mul, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      have hx : Matrix.diagonal ![1, Real.cos t0] =
          Matrix.diagonal (fun i ↦ ![1, Real.cos (-t0)] i * Real.cos (![0, 2 * t0] i)) +
            Matrix.diagonal (fun i ↦ ![0, Real.sin t0] i * Real.sin (![0, 2 * t0] i)) := by
        have hsub := Real.cos_sub (2 * t0) t0
        rw [show 2 * t0 - t0 = t0 by ring] at hsub
        ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_neg]
        linarith only [hsub]
      have hδ : Matrix.diagonal ![0, Real.sin t0] =
          Matrix.diagonal (fun i ↦ ![0, Real.sin (-t0)] i * Real.cos (![0, 2 * t0] i)) +
            Matrix.diagonal (fun i ↦ ![0, Real.cos t0] i * Real.sin (![0, 2 * t0] i)) := by
        have hsub := Real.sin_sub (2 * t0) t0
        rw [show 2 * t0 - t0 = t0 by ring] at hsub
        ext i j; fin_cases i <;> fin_cases j <;> simp [Real.sin_neg]
        linarith only [hsub]
      rw [hx, hδ, Matrix.mul_add, Matrix.mul_add]
      abel
    rw [h1]
    simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Xp.1ᵀ Xp.1, Xp.2, Matrix.one_mul,
      ← Matrix.mul_assoc Xp.1ᵀ Δpq, hΔpq_tan, Matrix.zero_mul, Matrix.mul_zero]
    abel
  let Gs : GeodesicAlignment (⟦Xp⟧ : GrassmannQuot 4 2) ⟦Yp⟧ :=
    { Xp := Xp
      Yp := Yp
      Δp := Δpq
      mk_Xp := rfl
      mk_Yp := rfl
      align := by rw [hXpYp, hang_pq]; ext i j; fin_cases i <;> fin_cases j <;> simp
      tangent := hΔpq_tan
      residual := hΔpq_res
      gram_sin := hΔpq_gram }
  have hlt : ∀ i : Fin 2, principalAngle (⟦Xp⟧ : GrassmannQuot 4 2) ⟦Yp⟧ i < Real.pi / 2 := by
    rw [hang_pq]; intro i; fin_cases i <;> norm_num [t0] <;> linarith only [Real.pi_gt_three]
  have hcurve : Gs.curve (1 / 2) = ceX := by
    apply Subtype.ext
    rw [Gs.curve_val, hang_pq]
    dsimp only [Gs]
    rw [hXp_val]; dsimp only [Δpq]
    simp only [Matrix.add_mul, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have hx :
        Matrix.diagonal (fun i ↦ ![1, Real.cos (-t0)] i * Real.cos ((1 / 2 : ℝ) * ![0, 2 * t0] i)) +
          Matrix.diagonal (fun i ↦ ![0, Real.sin t0] i * Real.sin ((1 / 2 : ℝ) * ![0, 2 * t0] i)) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_neg]
      linear_combination Real.cos_sq_add_sin_sq t0
    have hδ :
        Matrix.diagonal (fun i ↦ ![0, Real.sin (-t0)] i * Real.cos ((1 / 2 : ℝ) * ![0, 2 * t0] i)) +
          Matrix.diagonal (fun i ↦ ![0, Real.cos t0] i * Real.sin ((1 / 2 : ℝ) * ![0, 2 * t0] i)) =
        (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Real.sin_neg]
      ring
    calc ceX.1 * Matrix.diagonal
            (fun i ↦ ![1, Real.cos (-t0)] i * Real.cos ((1 / 2 : ℝ) * ![0, 2 * t0] i)) +
          ceDelta * Matrix.diagonal
            (fun i ↦ ![0, Real.sin (-t0)] i * Real.cos ((1 / 2 : ℝ) * ![0, 2 * t0] i)) +
          (ceX.1 * Matrix.diagonal
              (fun i ↦ ![0, Real.sin t0] i * Real.sin ((1 / 2 : ℝ) * ![0, 2 * t0] i)) +
            ceDelta * Matrix.diagonal
              (fun i ↦ ![0, Real.cos t0] i * Real.sin ((1 / 2 : ℝ) * ![0, 2 * t0] i)))
        = ceX.1 * (Matrix.diagonal
              (fun i ↦ ![1, Real.cos (-t0)] i * Real.cos ((1 / 2 : ℝ) * ![0, 2 * t0] i)) +
            Matrix.diagonal
              (fun i ↦ ![0, Real.sin t0] i * Real.sin ((1 / 2 : ℝ) * ![0, 2 * t0] i))) +
          ceDelta * (Matrix.diagonal
              (fun i ↦ ![0, Real.sin (-t0)] i * Real.cos ((1 / 2 : ℝ) * ![0, 2 * t0] i)) +
            Matrix.diagonal
              (fun i ↦ ![0, Real.cos t0] i * Real.sin ((1 / 2 : ℝ) * ![0, 2 * t0] i))) := by
          simp only [Matrix.mul_add]; abel
      _ = ceX.1 * (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            ceDelta * (0 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [hx, hδ]
      _ = ceX.1 := by simp
  change shortestGeodesic (⟦Xp⟧ : GrassmannQuot 4 2) ⟦Yp⟧ (1 / 2) = ⟦ceX⟧
  rw [shortestGeodesic_eq_mk_curve_of_lt_pi_div_two hlt Gs (1 / 2), hcurve]

private lemma ceCurve_fFull (t : ℝ) :
    fFull ceG.matrix ⟦ceCurve t⟧ =
      (1 / 2 : ℝ) *
        ((1 - Real.cos (Real.pi / 6) ^ 2 * Real.cos t ^ 2) +
          100 * (1 - Real.sin (Real.pi / 6) ^ 2 * Real.sin t ^ 2 -
            Real.cos (Real.pi / 6) ^ 2)) := by
  let c : ℝ := Real.cos (Real.pi / 6)
  let s : ℝ := Real.sin (Real.pi / 6)
  rw [fFull_mk, frobenius_norm_sq_eq_trace]
  have hP_proj : ((1 - (ceCurve t).1 * (ceCurve t).1ᵀ) * ceG.matrix)ᵀ *
        ((1 - (ceCurve t).1 * (ceCurve t).1ᵀ) * ceG.matrix) =
      ceG.matrixᵀ * ceG.matrix - (ceG.matrixᵀ * (ceCurve t).1) * ((ceCurve t).1ᵀ * ceG.matrix) := by
    have hidem : (1 - (ceCurve t).1 * (ceCurve t).1ᵀ)ᵀ * (1 - (ceCurve t).1 * (ceCurve t).1ᵀ) =
        1 - (ceCurve t).1 * (ceCurve t).1ᵀ := by
      have hsym : ((ceCurve t).1 * (ceCurve t).1ᵀ)ᵀ = (ceCurve t).1 * (ceCurve t).1ᵀ := by simp
      rw [Matrix.transpose_sub, Matrix.transpose_one, hsym, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc (ceCurve t).1ᵀ,
        (ceCurve t).2, Matrix.one_mul]
      abel
    calc ((1 - (ceCurve t).1 * (ceCurve t).1ᵀ) * ceG.matrix)ᵀ *
          ((1 - (ceCurve t).1 * (ceCurve t).1ᵀ) * ceG.matrix)
        = ceG.matrixᵀ *
            ((1 - (ceCurve t).1 * (ceCurve t).1ᵀ)ᵀ *
              (1 - (ceCurve t).1 * (ceCurve t).1ᵀ)) * ceG.matrix := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ceG.matrixᵀ * ceG.matrix -
            (ceG.matrixᵀ * (ceCurve t).1) * ((ceCurve t).1ᵀ * ceG.matrix) := by
          rw [hidem, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
  rw [hP_proj, Matrix.trace_sub]
  have hGG : (ceG.matrixᵀ * ceG.matrix).trace = 101 := by
    rw [ceG.matrix_def]
    simp [ceG, ceU, ceUm, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Fin.sum_univ_four, Function.swap]
    norm_num
  have hGX : ((ceG.matrixᵀ * (ceCurve t).1) * ((ceCurve t).1ᵀ * ceG.matrix)).trace =
      c ^ 2 * Real.cos t ^ 2 + 100 * (s ^ 2 * Real.sin t ^ 2 + c ^ 2) := by
    let MGtX : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 10 * c else -10 * s * Real.sin t)
        else if i = 1 then (if j = 0 then 0 else c * Real.cos t)
        else 0
    have hGtX : ceG.matrixᵀ * (ceCurve t).1 = MGtX := by
      rw [ceG.matrix_def]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ceG, ceU, ceUm, ceCurve, ceX, ceXm, ceDelta, MGtX, c, s, Matrix.mul_apply,
          Matrix.diagonal_apply, Fin.sum_univ_two, Fin.sum_univ_four, Function.swap]; ring
    have hXtG : (ceCurve t).1ᵀ * ceG.matrix = (ceG.matrixᵀ * (ceCurve t).1)ᵀ := by
      simp [Matrix.transpose_mul]
    rw [hXtG, hGtX]
    simp [MGtX, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four]
    ring
  rw [hGG, hGX]; dsimp only [c, s]; ring

/-- Counterexample showing that for $r \ge 2$ with $\sigma_{\min} < \sigma_{\max}$,
$f_{\mathrm{full}}$ fails to be geodesically convex on $\mathcal{N}_{[U]}(\pi / 4)$ along the
shortest geodesic: on $\mathrm{Gr}(4, 2)$ with descending singular values
$\Sigma = \mathrm{diag}(10, 1)$, two symmetric points
$p = [X(-1 / 10)], q = [X(1 / 10)] \in \mathcal{N}_{[U]}(\pi / 4)$ have shortest-geodesic midpoint
$[X(0)]$ with $f_{\mathrm{full}}([X(0)]) > \frac{1}{2}(f_{\mathrm{full}}(p) +
f_{\mathrm{full}}(q))$. -/
theorem exists_not_geodesic_convex_inside_pi_div_four :
    ∃ (G : GroundTruthSVD 4 4 2) (p q : GrassmannQuot 4 2),
      Antitone G.σ ∧
      p ∈ geodesicBall ⟦G.U⟧ (Real.pi / 4) ∧
      q ∈ geodesicBall ⟦G.U⟧ (Real.pi / 4) ∧
      (1 / 2 : ℝ) * (fFull G.matrix p + fFull G.matrix q) <
        fFull G.matrix (shortestGeodesic p q (1 / 2)) := by
  let t0 : ℝ := 1 / 10
  have hant : Antitone ceG.σ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [ceG]
  have hc2 : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
    rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sin (Real.pi / 6) ^ 2 = 1 / 4 := by
    rw [Real.sin_pi_div_six]; norm_num
  have hmid_val : fFull ceG.matrix ⟦ceX⟧ = 101 / 8 := by
    have hX0 : (⟦ceX⟧ : GrassmannQuot 4 2) = ⟦ceCurve 0⟧ := by
      congr 1; apply Subtype.ext
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ceCurve, ceX, ceXm, ceDelta, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hX0, ceCurve_fFull 0, hc2, hs2, Real.cos_zero, Real.sin_zero]
    norm_num
  have hsym_val : fFull ceG.matrix ⟦ceCurve (-t0)⟧ = fFull ceG.matrix ⟦ceCurve t0⟧ := by
    rw [ceCurve_fFull (-t0), ceCurve_fFull t0, Real.cos_neg, Real.sin_neg]
    ring
  have hYp_lt : fFull ceG.matrix ⟦ceCurve t0⟧ < 101 / 8 := by
    rw [ceCurve_fFull t0, hc2, hs2]
    have hsin0 : 0 < Real.sin t0 := Real.sin_pos_of_pos_of_lt_pi (by norm_num [t0])
      (by norm_num [t0]; linarith only [Real.pi_gt_three])
    have hsq_pos : 0 < Real.sin t0 ^ 2 := sq_pos_of_pos hsin0
    have hcos_eq : Real.cos t0 ^ 2 = 1 - Real.sin t0 ^ 2 := by
      linarith only [Real.sin_sq_add_cos_sq t0]
    rw [hcos_eq]
    linarith only [hsq_pos]
  refine ⟨ceG, ⟦ceCurve (-t0)⟧, ⟦ceCurve t0⟧, hant,
    ceCurve_mem_ball (by norm_num [t0]), ceCurve_mem_ball (by norm_num [t0]), ?_⟩
  rw [ceCurve_midpoint, hmid_val, hsym_val]
  linarith only [hYp_lt]

end StrongConvexity

end Papers.arxiv_2102_00937
