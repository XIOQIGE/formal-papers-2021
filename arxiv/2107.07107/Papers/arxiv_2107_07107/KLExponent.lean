/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Huikang Liu, Anthony Man-Cho So,
   "Linear Convergence of a Proximal Alternating Minimization Method with Extrapolation for
   $\ell_1$-Norm Principal Component Analysis", arXiv:2107.07107,
   https://arxiv.org/abs/2107.07107. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07107.LOOCKLExponent
public import Papers.arxiv_2107_07107.PAMeProperties

/-!
# Kurdyka–Łojasiewicz Exponent `1 / 2` for L1-PCA, Two-Block Formulation, and PAMe Potential

This module establishes Theorem 1 (`thm:KL-L1-PCA`) of `arXiv:2107.07107` and extends the
Łojasiewicz exponent `1 / 2` to the PAMe potential function:

1. **Subdifferential nonemptiness (`limitingSubdiff_l1PcaObj_nonempty`,
   `limitingSubdiff_l1PcaBlockObj_nonempty`)**: via quadratic Moreau perturbation minimizers on
   the compact Stiefel manifold for `l1PcaObj`, and directly from the exact block subdifferential
   formula for `l1PcaBlockObj`.
2. **Theorem 1, part 1 (`hasTwoSidedLojasiewiczAt_l1PcaObj`, `kl_l1PcaObj`, `kl_l1PcaObj_of_crit`,
   `exponet-1`)**: expressing `l1PcaObj X` as the finite pointwise infimum over
   `signMatrixSet (Fin n) (Fin K)` of `loocObj (-(X * P))` and applying
   `VariationalAnalysis.hasTwoSidedLojasiewiczAt_iInf_of_forall_mem_active` together with
   `hasTwoSidedLojasiewiczAt_loocObj`.
3. **Theorem 1, part 2 (`hasTwoSidedLojasiewiczAt_l1PcaBlockObj`, `kl_l1PcaBlockObj_of_crit`,
   `exponet-2`)**: neighborhood stabilization of the discrete binary block `P` (`‖P - P_*‖ < 2`)
   and direct application of `kl_loocObj` and `hasTwoSidedLojasiewiczAt_loocObj`.
4. **PAMe potential (`hasTwoSidedLojasiewiczAt_pamePotential`)**: `pamePotential X β` (`β > 0`)
   satisfies `VariationalAnalysis.HasTwoSidedLojasiewiczAt _ C (1 / 2)` at every domain point,
   transporting `l1PcaBlockObj X` across a Frobenius Euclidean equivalence via
   `VariationalAnalysis.hasTwoSidedLojasiewiczAt_add_quad_comp_sub_at`.

All theorems are proved under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open Filter Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

namespace Papers.arxiv_2107_07107

/-! ### 1. Private Frobenius, Lipschitz, and Equivalence Helpers -/

section Helpers

private def frobEquivKL (m r : Type*) [Fintype m] [Fintype r] :
    Matrix m r ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m × r) where
  toLinearEquiv :=
    { toFun := fun A ↦ (EuclideanSpace.equiv (m × r) ℝ).symm (fun p ↦ A p.1 p.2)
      invFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' A := by
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    change (∑ p : m × r, ‖A p.1 p.2‖ ^ 2) = ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ)
    rw [Fintype.sum_prod_type]
    exact Fintype.sum_congr _ _ fun i ↦ Fintype.sum_congr _ _ fun j ↦
      (Real.rpow_natCast ‖A i j‖ 2).symm

private lemma frobenius_real_inner_smul_left_kl {m r : Type*} [Fintype m] [Fintype r]
    (c : ℝ) (A B : Matrix m r ℝ) : ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simpa [conj_trivial] using Matrix.frobenius_inner_smul_left c A B

private lemma frobenius_real_inner_smul_right_kl {m r : Type*} [Fintype m] [Fintype r]
    (c : ℝ) (A B : Matrix m r ℝ) : ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_real_inner_smul_left_kl, real_inner_comm]

private lemma inner_transpose_mul_eq_mul_inner_kl {d n K : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) (P : Matrix (Fin n) (Fin K) ℝ)
    (Q : Matrix (Fin d) (Fin K) ℝ) :
    ⟪P, Xᵀ * Q⟫_ℝ = ⟪X * P, Q⟫_ℝ := by
  have h1 : ⟪P, Xᵀ * Q⟫_ℝ = (Pᵀ * (Xᵀ * Q)).trace := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul P (Xᵀ * Q)
  have h2 : ⟪X * P, Q⟫_ℝ = ((X * P)ᵀ * Q).trace := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul (X * P) Q
  rw [h1, h2, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma abs_l1NormMatrix_sub_le {m r : Type*} [Fintype m] [Fintype r]
    (A B : Matrix m r ℝ) :
    |l1NormMatrix A - l1NormMatrix B| ≤
      (Fintype.card m : ℝ) * (Fintype.card r : ℝ) * ‖A - B‖ := by
  have h1 : |l1NormMatrix A - l1NormMatrix B| ≤ ∑ i : m, ∑ j : r, |A i j - B i j| := by
    rw [l1NormMatrix_apply, l1NormMatrix_apply, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ abs_abs_sub_abs_le_abs_sub _ _)
  have h2 : ∑ i : m, ∑ j : r, |A i j - B i j| ≤
      ∑ _i : m, ∑ _j : r, ‖A - B‖ := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm (A - B) i j
  have h3 : (∑ _i : m, ∑ _j : r, ‖A - B‖) =
      (Fintype.card m : ℝ) * (Fintype.card r : ℝ) * ‖A - B‖ := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  exact h1.trans (h2.trans_eq h3)

private lemma loocObj_eq_fn_kl {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    loocObj A = fun Z : Matrix m n ℝ ↦
      (⟪A, Z⟫_ℝ : EReal) + VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet m n) Z :=
  funext fun Z ↦ loocObj_def A Z

private lemma frobenius_norm_transpose_kl {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  have hsq : ‖Mᵀ‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.sum_comm]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_fst_le_withLp {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (Z : WithLp 2 (E₁ × E₂)) :
    ‖Z.fst‖ ≤ ‖Z‖ := by
  have hsq : ‖Z.fst‖ ^ 2 ≤ ‖Z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma hasTwoSidedLojasiewiczAt_comp_continuousLinearEquiv_of
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {ψ : B → EReal} (f : A ≃L[ℝ] B) {a : A} {θ : ℝ}
    (h : VariationalAnalysis.HasTwoSidedLojasiewiczAt ψ (f a) θ) :
    VariationalAnalysis.HasTwoSidedLojasiewiczAt (ψ ∘ f) a θ := by
  rw [VariationalAnalysis.hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm] at h ⊢
  rcases h with ⟨hθ, hbot, htop, U, hU, η, hη, c, hc, hkl⟩
  let C : ℝ := ‖(f.symm : B →L[ℝ] A)‖ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨hθ, hbot, htop, f ⁻¹' U, (f.continuous.continuousAt (x := a)).preimage_mem_nhds hU,
    η, hη, c / C, div_pos hc hC_pos, fun y hy hybot hytop hpos hlt ζ hζ ↦ ?_⟩
  dsimp only [Function.comp_apply] at hybot hytop hpos hlt ⊢
  set ξ : B →L[ℝ] ℝ := ζ.comp (f.symm : B →L[ℝ] A)
  have hξ_comp : ξ.comp (f : A →L[ℝ] B) = ζ := by ext v; simp [ξ]
  have hξ_mem : ξ ∈ VariationalAnalysis.limitingSubdiff ψ (f y) :=
    (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv f).1
      (by rwa [hξ_comp])
  have h1 := hkl (f y) hy hybot hytop hpos hlt ξ hξ_mem
  have hnorm : ‖ξ‖ ≤ C * ‖ζ‖ := by
    calc ‖ξ‖ ≤ ‖ζ‖ * ‖(f.symm : B →L[ℝ] A)‖ := ζ.opNorm_comp_le (f.symm : B →L[ℝ] A)
      _ = ‖(f.symm : B →L[ℝ] A)‖ * ‖ζ‖ := mul_comm _ _
      _ ≤ C * ‖ζ‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg ζ)
  rw [div_mul_eq_mul_div, div_le_iff₀ hC_pos, mul_comm ‖ζ‖ C]
  exact h1.trans hnorm

end Helpers

/-! ### 2. Nonemptiness of Limiting Subdifferentials -/

section SubdiffNonempty

/-- On `Matrix.stiefelMatrixSet (Fin d) (Fin K)`, the limiting subdifferential of `l1PcaObj X`
is nonempty. -/
theorem limitingSubdiff_l1PcaObj_nonempty {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Q : Matrix (Fin d) (Fin K) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    (VariationalAnalysis.limitingSubdiff (l1PcaObj X) Q).Nonempty := by
  let L : ℝ := (n : ℝ) * (K : ℝ) * Matrix.spectralNorm X
  have hL_nn : 0 ≤ L := mul_nonneg (by positivity) (Matrix.spectralNorm_nonneg X)
  have hLip : ∀ W Y : Matrix (Fin d) (Fin K) ℝ,
      |l1NormMatrix (Xᵀ * W) - l1NormMatrix (Xᵀ * Y)| ≤ L * ‖W - Y‖ := fun W Y ↦ by
    have h1 := abs_l1NormMatrix_sub_le (Xᵀ * W) (Xᵀ * Y)
    simp only [Fintype.card_fin] at h1
    have h2 : ‖Xᵀ * W - Xᵀ * Y‖ ≤ Matrix.spectralNorm X * ‖W - Y‖ := by
      rw [← Matrix.mul_sub]
      simpa [Matrix.spectralNorm_transpose] using
        Matrix.frobenius_norm_mul_le_spectralNorm_mul Xᵀ (W - Y)
    calc |l1NormMatrix (Xᵀ * W) - l1NormMatrix (Xᵀ * Y)|
        ≤ (n : ℝ) * (K : ℝ) * ‖Xᵀ * W - Xᵀ * Y‖ := h1
      _ ≤ (n : ℝ) * (K : ℝ) * (Matrix.spectralNorm X * ‖W - Y‖) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = L * ‖W - Y‖ := by dsimp [L]; ring
  have hcont_l1 : Continuous fun W : Matrix (Fin d) (Fin K) ℝ ↦ l1NormMatrix (Xᵀ * W) :=
    continuous_l1NormMatrix.comp (continuous_const.matrix_mul continuous_id)
  have hex : ∀ k : ℕ, ∃ W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K),
      ∀ Y ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K),
        -l1NormMatrix (Xᵀ * W) + (((k : ℝ) + 1) / 2) * ‖W - Q‖ ^ 2 ≤
          -l1NormMatrix (Xᵀ * Y) + (((k : ℝ) + 1) / 2) * ‖Y - Q‖ ^ 2 := by
    intro k
    let φ : Matrix (Fin d) (Fin K) ℝ → ℝ := fun W ↦
      -l1NormMatrix (Xᵀ * W) + (((k : ℝ) + 1) / 2) * ‖W - Q‖ ^ 2
    have hφ_cont : Continuous φ :=
      hcont_l1.neg.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
    obtain ⟨W, hW_mem, hW_min⟩ :=
      (Matrix.isCompact_stiefelMatrixSet (Fin d) (Fin K)).exists_isMinOn
        ⟨Q, hQ⟩ hφ_cont.continuousOn
    exact ⟨W, hW_mem, fun Y hY ↦ hW_min hY⟩
  choose W hW_mem hW_min using hex
  have hnorm_bound : ∀ k : ℕ, ((k : ℝ) + 1) * ‖W k - Q‖ ≤ 2 * L := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hmin := hW_min k Q hQ
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hmin
    have hsq : (((k : ℝ) + 1) / 2) * ‖W k - Q‖ ^ 2 ≤ L * ‖W k - Q‖ := by
      have hdiff : l1NormMatrix (Xᵀ * W k) - l1NormMatrix (Xᵀ * Q) ≤ L * ‖W k - Q‖ :=
        (le_abs_self _).trans (hLip (W k) Q)
      linarith
    rcases eq_or_lt_of_le (norm_nonneg (W k - Q)) with h0 | hpos
    · rw [← h0, mul_zero]
      exact mul_nonneg (by norm_num) hL_nn
    · have h2 : (((k : ℝ) + 1) / 2) * ‖W k - Q‖ ≤ L := by
        nlinarith [hsq, hpos]
      linarith
  let e_li := frobEquivKL (Fin d) (Fin K)
  let e : Matrix (Fin d) (Fin K) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin d × Fin K) :=
    e_li.toContinuousLinearEquiv
  have he_inner : ∀ A B : Matrix (Fin d) (Fin K) ℝ, ⟪e_li A, e_li B⟫_ℝ = ⟪A, B⟫_ℝ := fun A B ↦ by
    rw [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun i ↦ Fintype.sum_congr _ _ fun j ↦ ?_
    simp [e_li, frobEquivKL, mul_comm]
  have hW_euc_lim : Tendsto (fun k ↦ e (W k)) atTop (𝓝 (e Q)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (show 0 < ε / (2 * L + 1) by positivity)
    refine ⟨K₀, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hdist : dist (e (W k)) (e Q) ≤ 2 * L / ((k : ℝ) + 1) := by
      rw [dist_eq_norm]
      change ‖e_li (W k) - e_li Q‖ ≤ 2 * L / ((k : ℝ) + 1)
      rw [← map_sub, e_li.norm_map]
      exact (le_div_iff₀ hk_pos).2 (by rw [mul_comm]; exact hnorm_bound k)
    have hdiv : 2 * L / ((k : ℝ) + 1) ≤ 2 * L * (1 / ((K₀ : ℝ) + 1)) := by
      rw [div_eq_mul_inv, one_div]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg two_pos.le hL_nn)
      exact inv_anti₀ (by positivity) (by gcongr)
    have hlt : 2 * L * (1 / ((K₀ : ℝ) + 1)) < ε := by
      have hL1 : 0 < 2 * L + 1 := by positivity
      calc 2 * L * (1 / ((K₀ : ℝ) + 1)) ≤ (2 * L + 1) * (1 / ((K₀ : ℝ) + 1)) := by
            gcongr; linarith
        _ < (2 * L + 1) * (ε / (2 * L + 1)) := mul_lt_mul_of_pos_left hK₀ hL1
        _ = ε := mul_div_cancel₀ ε hL1.ne'
    exact (hdist.trans hdiv).trans_lt hlt
  have hval_lim : Tendsto (fun k ↦ (l1PcaObj X (W k)).toReal) atTop (𝓝 (l1PcaObj X Q).toReal) := by
    rw [l1PcaObj_toReal_of_mem X hQ, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (show 0 < ε / (2 * L ^ 2 + 1) by positivity)
    refine ⟨K₀, fun k hk ↦ ?_⟩
    rw [l1PcaObj_toReal_of_mem X (hW_mem k), Real.dist_eq, neg_sub_neg, abs_sub_comm]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : |l1NormMatrix (Xᵀ * W k) - l1NormMatrix (Xᵀ * Q)| ≤
        (2 * L ^ 2) * (1 / ((k : ℝ) + 1)) := by
      have hnb : ‖W k - Q‖ ≤ 2 * L / ((k : ℝ) + 1) :=
        (le_div_iff₀ hk_pos).2 (by rw [mul_comm]; exact hnorm_bound k)
      calc |l1NormMatrix (Xᵀ * W k) - l1NormMatrix (Xᵀ * Q)|
          ≤ L * ‖W k - Q‖ := hLip (W k) Q
        _ ≤ L * (2 * L / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left hnb hL_nn
        _ = (2 * L ^ 2) * (1 / ((k : ℝ) + 1)) := by ring
    have hdiv : (1 / ((k : ℝ) + 1) : ℝ) ≤ 1 / ((K₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    have hL1 : 0 < 2 * L ^ 2 + 1 := by positivity
    calc |l1NormMatrix (Xᵀ * W k) - l1NormMatrix (Xᵀ * Q)|
        ≤ (2 * L ^ 2) * (1 / ((K₀ : ℝ) + 1)) :=
          h1.trans (mul_le_mul_of_nonneg_left hdiv (by positivity))
      _ ≤ (2 * L ^ 2 + 1) * (1 / ((K₀ : ℝ) + 1)) := by gcongr; linarith
      _ < (2 * L ^ 2 + 1) * (ε / (2 * L ^ 2 + 1)) := mul_lt_mul_of_pos_left hK₀ hL1
      _ = ε := mul_div_cancel₀ ε hL1.ne'
  let ξ_euc : ℕ → EuclideanSpace ℝ (Fin d × Fin K) →L[ℝ] ℝ := fun k ↦
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d × Fin K))
      (-((k : ℝ) + 1) • (e (W k) - e Q))
  have hξ_frechet : ∀ k : ℕ,
      ξ_euc k ∈ VariationalAnalysis.frechetSubdiff ((l1PcaObj X) ∘ e.symm) (e (W k)) := by
    intro k
    rw [VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos]
    have hWk_bot : ((l1PcaObj X) ∘ e.symm) (e (W k)) ≠ ⊥ := by
      simp [Function.comp_apply, e.symm_apply_apply]
    have hWk_top : ((l1PcaObj X) ∘ e.symm) (e (W k)) ≠ ⊤ := by
      simpa [Function.comp_apply, e.symm_apply_apply] using (l1PcaObj_ne_top_iff X).2 (hW_mem k)
    refine ⟨hWk_bot, hWk_top, fun ε hε ↦ ?_⟩
    let c : ℝ := (k : ℝ) + 1
    have hc_pos : 0 < c := by positivity
    refine ⟨2 * ε / c, by positivity, fun y hy_lt ↦ ?_⟩
    let Y : Matrix (Fin d) (Fin K) ℝ := e.symm y
    have hy_eq : e Y = y := e.apply_symm_apply y
    have hYW_norm : ‖Y - W k‖ = ‖y - e (W k)‖ := by
      rw [← hy_eq]
      change ‖Y - W k‖ = ‖e_li Y - e_li (W k)‖
      rw [← map_sub, e_li.norm_map]
    rw [← hYW_norm] at hy_lt
    by_cases hY_st : Y ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)
    · have hmin := hW_min k Y hY_st
      have hquad : ‖Y - Q‖ ^ 2 =
          ‖W k - Q‖ ^ 2 + 2 * ⟪W k - Q, Y - W k⟫_ℝ + ‖Y - W k‖ ^ 2 := by
        have hsplit : Y - Q = (W k - Q) + (Y - W k) := by abel
        rw [hsplit, norm_add_sq_real]
      have hinner : ξ_euc k (y - e (W k)) = -(c * ⟪W k - Q, Y - W k⟫_ℝ) := by
        dsimp only [ξ_euc]
        rw [InnerProductSpace.toDual_apply_apply, neg_smul, inner_neg_left, real_inner_smul_left,
          ← hy_eq]
        change -(c * ⟪e_li (W k) - e_li Q, e_li Y - e_li (W k)⟫_ℝ) = _
        rw [← map_sub, ← map_sub, he_inner]
      have heps : (c / 2) * ‖Y - W k‖ ^ 2 ≤ ε * ‖Y - W k‖ := by
        have h1 : (c / 2) * ‖Y - W k‖ ≤ ε := by
          have : ‖Y - W k‖ ≤ 2 * ε / c := hy_lt.le
          have := mul_le_mul_of_nonneg_left this (half_pos hc_pos).le
          calc (c / 2) * ‖Y - W k‖ ≤ (c / 2) * (2 * ε / c) := this
            _ = ε := by field_simp [hc_pos.ne']
        calc (c / 2) * ‖Y - W k‖ ^ 2 = ((c / 2) * ‖Y - W k‖) * ‖Y - W k‖ := by ring
          _ ≤ ε * ‖Y - W k‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      have hineq : (((l1PcaObj X) ∘ e.symm) (e (W k))).toReal + ξ_euc k (y - e (W k)) -
            ε * ‖y - e (W k)‖ ≤ (((l1PcaObj X) ∘ e.symm) y).toReal := by
        simp only [Function.comp_apply, e.symm_apply_apply]
        change (l1PcaObj X (W k)).toReal + ξ_euc k (y - e (W k)) - ε * ‖y - e (W k)‖ ≤
          (l1PcaObj X Y).toReal
        rw [l1PcaObj_toReal_of_mem X (hW_mem k), l1PcaObj_toReal_of_mem X hY_st, hinner,
          ← hYW_norm]
        dsimp only [c] at heps hinner ⊢
        have hquad_scaled : ((k : ℝ) + 1) / 2 * ‖Y - Q‖ ^ 2 =
            ((k : ℝ) + 1) / 2 * ‖W k - Q‖ ^ 2 + ((k : ℝ) + 1) * ⟪W k - Q, Y - W k⟫_ℝ +
              ((k : ℝ) + 1) / 2 * ‖Y - W k‖ ^ 2 := by
          rw [hquad]; ring
        linarith [hmin, hquad_scaled, heps]
      change _ ≤ l1PcaObj X Y
      rw [l1PcaObj_eq_coe_of_mem X hY_st, ← l1PcaObj_toReal_of_mem X hY_st, EReal.coe_le_coe_iff]
      exact hineq
    · have htop : l1PcaObj X Y = ⊤ := by
        simp [l1PcaObj_def, VariationalAnalysis.charIndicator_of_notMem hY_st]
      change _ ≤ l1PcaObj X Y
      rw [htop]
      exact le_top
  have hξ_mem_ball : ∀ k : ℕ,
      ξ_euc k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d × Fin K) →L[ℝ] ℝ) (2 * L) :=
    fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg two_pos.le hL_nn) fun h ↦ ?_
      dsimp only [ξ_euc]
      rw [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply]
      calc |⟪-((k : ℝ) + 1) • (e (W k) - e Q), h⟫_ℝ|
          ≤ ‖-((k : ℝ) + 1) • (e (W k) - e Q)‖ * ‖h‖ := abs_real_inner_le_norm _ _
        _ = (((k : ℝ) + 1) * ‖W k - Q‖) * ‖h‖ := by
            rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
            change (((k : ℝ) + 1) * ‖e_li (W k) - e_li Q‖) * ‖h‖ = _
            rw [← map_sub, e_li.norm_map]
        _ ≤ (2 * L) * ‖h‖ := mul_le_mul_of_nonneg_right (hnorm_bound k) (norm_nonneg h)
  obtain ⟨ξ_star, _, σ, hσ_mono, hσ_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d × Fin K) →L[ℝ] ℝ) (2 * L)).tendsto_subseq
      hξ_mem_ball
  have hW_euc_sub_lim : Tendsto (fun j ↦ e (W (σ j))) atTop (𝓝 (e Q)) :=
    hW_euc_lim.comp hσ_mono.tendsto_atTop
  have hξ_star_mem :
      ξ_star ∈ VariationalAnalysis.limitingSubdiff ((l1PcaObj X) ∘ e.symm) (e Q) := by
    rw [VariationalAnalysis.mem_limitingSubdiff_iff]
    refine ⟨?_, ?_, fun j ↦ e (W (σ j)), ξ_euc ∘ σ, fun j ↦ hξ_frechet (σ j),
      hW_euc_sub_lim, ?_, hσ_lim⟩
    · simp [Function.comp_apply, e.symm_apply_apply]
    · simpa [Function.comp_apply, e.symm_apply_apply] using (l1PcaObj_ne_top_iff X).2 hQ
    · dsimp only [Function.comp_apply]
      rw [e.symm_apply_apply]
      exact (hval_lim.comp hσ_mono.tendsto_atTop).congr fun j ↦ by
        dsimp only [Function.comp_apply]
        rw [e.symm_apply_apply]
  refine ⟨ξ_star.comp (e : Matrix (Fin d) (Fin K) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d × Fin K)), ?_⟩
  have hmem :=
    (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv e).2 hξ_star_mem
  change _ ∈ VariationalAnalysis.limitingSubdiff (fun M ↦ l1PcaObj X (e.symm (e M))) Q at hmem
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hmem
  exact hmem

/-- On `signMatrixSet (Fin n) (Fin K) × Matrix.stiefelMatrixSet (Fin d) (Fin K)`, the limiting
subdifferential of `l1PcaBlockObj X` is nonempty. -/
theorem limitingSubdiff_l1PcaBlockObj_nonempty {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Z : l1PcaBlockSpace n d K} (hP : Z.fst ∈ signMatrixSet (Fin n) (Fin K))
    (hQ : Z.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    (VariationalAnalysis.limitingSubdiff (l1PcaBlockObj X) Z).Nonempty := by
  let ξ : l1PcaBlockSpace n d K →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun W ↦ ⟪-(X * Z.fst), W.snd⟫_ℝ
        map_add' := fun W₁ W₂ ↦ inner_add_right _ W₁.snd W₂.snd
        map_smul' := fun c W ↦ by
          simpa [RingHom.id_apply, smul_eq_mul] using
            frobenius_real_inner_smul_right_kl c _ W.snd }
      ‖X * Z.fst‖
      fun W ↦ by
        calc |⟪-(X * Z.fst), W.snd⟫_ℝ|
            ≤ ‖-(X * Z.fst)‖ * ‖W.snd‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖X * Z.fst‖ * ‖W‖ := by
              rw [norm_neg]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              have hsq : ‖W.snd‖ ^ 2 ≤ ‖W‖ ^ 2 := by
                rw [WithLp.prod_norm_sq_eq_of_L2]
                exact le_add_of_nonneg_left (sq_nonneg _)
              exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  refine ⟨ξ, ?_⟩
  rw [mem_limitingSubdiff_l1PcaBlockObj_iff]
  refine ⟨hP, hQ, Xᵀ * Z.snd, 0, Submodule.zero_mem _, fun dP dQ ↦ ?_⟩
  change ⟪-(X * Z.fst), dQ⟫_ℝ = ⟪-(Xᵀ * Z.snd) + Xᵀ * Z.snd, dP⟫_ℝ + ⟪-(X * Z.fst) + 0, dQ⟫_ℝ
  simp

end SubdiffNonempty

/-! ### 3. Theorem 1 (`thm:KL-L1-PCA`): KL Exponent `1 / 2` for `l1PcaObj` and `l1PcaBlockObj` -/

section Theorem1

/-- Every feasible point `Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)` satisfies
`VariationalAnalysis.HasTwoSidedLojasiewiczAt (l1PcaObj X) Q (1 / 2)`. -/
theorem hasTwoSidedLojasiewiczAt_l1PcaObj {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Q : Matrix (Fin d) (Fin K) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    VariationalAnalysis.HasTwoSidedLojasiewiczAt (l1PcaObj X) Q (1 / 2) := by
  have : Finite (signMatrixSet (Fin n) (Fin K)) :=
    (finite_signMatrixSet (Fin n) (Fin K)).to_subtype
  have : Nonempty (signMatrixSet (Fin n) (Fin K)) :=
    (signMatrixSet_nonempty (Fin n) (Fin K)).to_subtype
  let f : signMatrixSet (Fin n) (Fin K) → Matrix (Fin d) (Fin K) ℝ → EReal :=
    fun P W ↦ loocObj (-(X * P.1)) W
  have hrep : l1PcaObj X = fun W ↦ ⨅ P : signMatrixSet (Fin n) (Fin K), f P W := by
    ext W
    rw [l1PcaObj_eq_iInf]
    refine iInf_congr fun P ↦ ?_
    simp only [f, loocObj_def]
    congr 1
    congr 1
    rw [inner_transpose_mul_eq_mul_inner_kl, inner_neg_left]
  let L : ℝ := (n : ℝ) * (K : ℝ) * Matrix.spectralNorm X
  have hL_nn : 0 ≤ L := mul_nonneg (by positivity) (Matrix.spectralNorm_nonneg X)
  have hLip : ∀ W Y : Matrix (Fin d) (Fin K) ℝ,
      |l1NormMatrix (Xᵀ * W) - l1NormMatrix (Xᵀ * Y)| ≤ L * ‖W - Y‖ := fun W Y ↦ by
    have h1 := abs_l1NormMatrix_sub_le (Xᵀ * W) (Xᵀ * Y)
    simp only [Fintype.card_fin] at h1
    have h2 : ‖Xᵀ * W - Xᵀ * Y‖ ≤ Matrix.spectralNorm X * ‖W - Y‖ := by
      rw [← Matrix.mul_sub]
      simpa [Matrix.spectralNorm_transpose] using
        Matrix.frobenius_norm_mul_le_spectralNorm_mul Xᵀ (W - Y)
    calc |l1NormMatrix (Xᵀ * W) - l1NormMatrix (Xᵀ * Y)|
        ≤ (n : ℝ) * (K : ℝ) * ‖Xᵀ * W - Xᵀ * Y‖ := h1
      _ ≤ (n : ℝ) * (K : ℝ) * (Matrix.spectralNorm X * ‖W - Y‖) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = L * ‖W - Y‖ := by dsimp [L]; ring
  rw [hrep]
  refine VariationalAnalysis.hasTwoSidedLojasiewiczAt_iInf_of_forall_mem_active ?_ ?_
    fun P _ ↦ hasTwoSidedLojasiewiczAt_loocObj (-(X * P.1)) Q hQ
  · intro P
    refine Eventually.of_forall fun y b hb ↦ ?_
    induction b with
    | bot =>
      exact Eventually.of_forall fun z ↦ bot_lt_iff_ne_bot.mpr (loocObj_ne_bot _ z)
    | top =>
      exact absurd hb not_top_lt
    | coe r =>
      rw [Metric.eventually_nhds_iff]
      by_cases hy : y ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)
      · have hlt : r < ⟪-(X * P.1), y⟫_ℝ := by
          have hb' := hb
          dsimp only [f] at hb'
          rw [gt_iff_lt, loocObj_def, VariationalAnalysis.charIndicator_of_mem hy, add_zero,
            EReal.coe_lt_coe_iff] at hb'
          exact hb'
        let δ : ℝ := (⟪-(X * P.1), y⟫_ℝ - r) / (‖X * P.1‖ + 1)
        refine ⟨δ, div_pos (sub_pos.2 hlt) (by positivity), fun {z} hz ↦ ?_⟩
        rw [dist_eq_norm] at hz
        by_cases hz_st : z ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)
        · have hdiff : |⟪-(X * P.1), y⟫_ℝ - ⟪-(X * P.1), z⟫_ℝ| < ⟪-(X * P.1), y⟫_ℝ - r := by
            rw [← inner_sub_right]
            have hcs : |⟪-(X * P.1), y - z⟫_ℝ| ≤ ‖X * P.1‖ * ‖z - y‖ := by
              simpa [norm_neg, norm_sub_rev] using abs_real_inner_le_norm (-(X * P.1)) (y - z)
            have h1 : ‖X * P.1‖ * ‖z - y‖ < (‖X * P.1‖ + 1) * δ := by
              have hle : ‖X * P.1‖ * ‖z - y‖ ≤ (‖X * P.1‖ + 1) * ‖z - y‖ :=
                mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
              exact hle.trans_lt (mul_lt_mul_of_pos_left hz (by positivity))
            have h2 : (‖X * P.1‖ + 1) * δ = ⟪-(X * P.1), y⟫_ℝ - r :=
              mul_div_cancel₀ _ (by positivity)
            linarith
          have hr_lt : r < ⟪-(X * P.1), z⟫_ℝ := by linarith [(le_abs_self _).trans_lt hdiff]
          dsimp only [f]
          rw [gt_iff_lt, loocObj_def, VariationalAnalysis.charIndicator_of_mem hz_st, add_zero,
            EReal.coe_lt_coe_iff]
          exact hr_lt
        · simp [f, loocObj_def, hz_st, EReal.coe_lt_top]
      · have hneq : yᵀ * y - 1 ≠ 0 := fun h0 ↦
          hy (Matrix.mem_stiefelMatrixSet_iff.2 (Matrix.isOrthonormalCols_iff.2 (sub_eq_zero.1 h0)))
        let ε₀ : ℝ := ‖yᵀ * y - 1‖
        have hε₀ : 0 < ε₀ := norm_pos_iff.2 hneq
        let δ : ℝ := min 1 (ε₀ / (2 * ‖y‖ + 2))
        refine ⟨δ, lt_min zero_lt_one (div_pos hε₀ (by positivity)), fun {z} hz ↦ ?_⟩
        rw [dist_eq_norm] at hz
        have hz_not : z ∉ Matrix.stiefelMatrixSet (Fin d) (Fin K) := by
          intro hz_st
          have hztz : zᵀ * z = 1 :=
            Matrix.isOrthonormalCols_iff.1 (Matrix.mem_stiefelMatrixSet_iff.1 hz_st)
          have hsplit : zᵀ * z - yᵀ * y = (z - y)ᵀ * z + yᵀ * (z - y) := by
            rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
            abel
          have hz1 : ‖z‖ ≤ ‖y‖ + 1 := by
            have h1 : ‖z‖ = ‖y + (z - y)‖ := by congr 1; abel
            have h2 : ‖z - y‖ < 1 := hz.trans_le (min_le_left _ _)
            linarith [norm_add_le y (z - y)]
          have hbound : ‖zᵀ * z - yᵀ * y‖ ≤ (2 * ‖y‖ + 1) * ‖z - y‖ := by
            rw [hsplit]
            calc ‖(z - y)ᵀ * z + yᵀ * (z - y)‖
                ≤ ‖(z - y)ᵀ * z‖ + ‖yᵀ * (z - y)‖ := norm_add_le _ _
              _ ≤ ‖(z - y)ᵀ‖ * ‖z‖ + ‖yᵀ‖ * ‖z - y‖ :=
                  add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
              _ = ‖z - y‖ * ‖z‖ + ‖y‖ * ‖z - y‖ := by
                  rw [frobenius_norm_transpose_kl, frobenius_norm_transpose_kl]
              _ ≤ ‖z - y‖ * (‖y‖ + 1) + ‖y‖ * ‖z - y‖ := by gcongr
              _ = (2 * ‖y‖ + 1) * ‖z - y‖ := by ring
          have hlt : ‖zᵀ * z - yᵀ * y‖ < ε₀ := by
            have h1 : (2 * ‖y‖ + 1) * ‖z - y‖ ≤ (2 * ‖y‖ + 2) * ‖z - y‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            have h2 : (2 * ‖y‖ + 2) * ‖z - y‖ < (2 * ‖y‖ + 2) * (ε₀ / (2 * ‖y‖ + 2)) :=
              mul_lt_mul_of_pos_left (hz.trans_le (min_le_right _ _)) (by positivity)
            have h3 : (2 * ‖y‖ + 2) * (ε₀ / (2 * ‖y‖ + 2)) = ε₀ :=
              mul_div_cancel₀ _ (by positivity)
            linarith
          rw [hztz, norm_sub_rev] at hlt
          exact lt_irrefl _ hlt
        simp [f, loocObj_def, hz_not, EReal.coe_lt_top]
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun {W} hW hdist ↦ ?_⟩
    have hW' : l1PcaObj X W ≠ ⊤ := by simpa [hrep] using hW
    have hWQ : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) := (l1PcaObj_ne_top_iff X).1 hW'
    have heqW : (⨅ P : signMatrixSet (Fin n) (Fin K), f P W).toReal = -l1NormMatrix (Xᵀ * W) := by
      simpa [hrep] using l1PcaObj_toReal_of_mem X hWQ
    have heqQ : (⨅ P : signMatrixSet (Fin n) (Fin K), f P Q).toReal = -l1NormMatrix (Xᵀ * Q) := by
      simpa [hrep] using l1PcaObj_toReal_of_mem X hQ
    rw [heqW, heqQ, Real.dist_eq, neg_sub_neg, abs_sub_comm]
    rw [dist_eq_norm] at hdist
    have hL1 : 0 < L + 1 := by linarith
    calc |l1NormMatrix (Xᵀ * W) - l1NormMatrix (Xᵀ * Q)|
        ≤ L * ‖W - Q‖ := hLip W Q
      _ ≤ (L + 1) * ‖W - Q‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist hL1
      _ = ε := mul_div_cancel₀ ε hL1.ne'

/-- Uniform neighborhood KL inequality with exponent `1 / 2` for `l1PcaObj X` at any
`Q_* ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)`. -/
theorem kl_l1PcaObj {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Q_star : Matrix (Fin d) (Fin K) ℝ}
    (hQ_star : Q_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    ∃ ε_l ∈ Set.Ioo (0 : ℝ) 1, ∃ η_l > (0 : ℝ),
      ∀ Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K), ‖Q - Q_star‖ ≤ ε_l →
        η_l * |(l1PcaObj X Q).toReal - (l1PcaObj X Q_star).toReal| ^ (1 / 2 : ℝ) ≤
          Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (l1PcaObj X) Q) := by
  obtain ⟨_, _, _, U, hU, η, hη, c, hc, hkl⟩ :=
    VariationalAnalysis.hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm.1
      (hasTwoSidedLojasiewiczAt_l1PcaObj X hQ_star)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hU
  let L : ℝ := (n : ℝ) * (K : ℝ) * Matrix.spectralNorm X
  have hL_nn : 0 ≤ L := mul_nonneg (by positivity) (Matrix.spectralNorm_nonneg X)
  let δ : ℝ := η / (L + 1)
  have hδ_pos : 0 < δ := div_pos hη (by linarith)
  let ε_l : ℝ := min (1 / 2 : ℝ) (min (r / 2) (δ / 2))
  have hε_pos : 0 < ε_l := lt_min (by norm_num) (lt_min (half_pos hr_pos) (half_pos hδ_pos))
  have hε_lt : ε_l < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨ε_l, ⟨hε_pos, hε_lt⟩, c, hc, fun Q hQ hQ_dist ↦ ?_⟩
  rcases eq_or_lt_of_le (abs_nonneg ((l1PcaObj X Q).toReal - (l1PcaObj X Q_star).toReal)) with
    h0 | hpos
  · rw [← h0, Real.zero_rpow (by norm_num), mul_zero]
    exact Metric.infDist_nonneg
  · have hQ_r : dist Q Q_star < r := by
      rw [dist_eq_norm]
      have hle : ε_l ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hQ_δ : ‖Q - Q_star‖ < δ := by
      have hle : ε_l ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hQU : Q ∈ U := hr_sub hQ_r
    have hval_lt : |(l1PcaObj X Q).toReal - (l1PcaObj X Q_star).toReal| < η := by
      rw [l1PcaObj_toReal_of_mem X hQ, l1PcaObj_toReal_of_mem X hQ_star, neg_sub_neg, abs_sub_comm]
      have h1 : |l1NormMatrix (Xᵀ * Q) - l1NormMatrix (Xᵀ * Q_star)| ≤
          L * ‖Q - Q_star‖ := by
        have h_abs := abs_l1NormMatrix_sub_le (Xᵀ * Q) (Xᵀ * Q_star)
        simp only [Fintype.card_fin] at h_abs
        have h2 : ‖Xᵀ * Q - Xᵀ * Q_star‖ ≤ Matrix.spectralNorm X * ‖Q - Q_star‖ := by
          rw [← Matrix.mul_sub]
          simpa [Matrix.spectralNorm_transpose] using
            Matrix.frobenius_norm_mul_le_spectralNorm_mul Xᵀ (Q - Q_star)
        calc |l1NormMatrix (Xᵀ * Q) - l1NormMatrix (Xᵀ * Q_star)|
            ≤ (n : ℝ) * (K : ℝ) * ‖Xᵀ * Q - Xᵀ * Q_star‖ := h_abs
          _ ≤ (n : ℝ) * (K : ℝ) * (Matrix.spectralNorm X * ‖Q - Q_star‖) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = L * ‖Q - Q_star‖ := by dsimp [L]; ring
      have hL1 : 0 < L + 1 := by linarith
      calc |l1NormMatrix (Xᵀ * Q) - l1NormMatrix (Xᵀ * Q_star)|
          ≤ L * ‖Q - Q_star‖ := h1
        _ ≤ (L + 1) * ‖Q - Q_star‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (L + 1) * δ := mul_lt_mul_of_pos_left hQ_δ hL1
        _ = η := mul_div_cancel₀ η hL1.ne'
    refine (Metric.le_infDist (limitingSubdiff_l1PcaObj_nonempty X hQ)).2 fun ξ hξ ↦ ?_
    rw [dist_zero_left]
    exact hkl Q hQU (l1PcaObj_ne_bot X Q) ((l1PcaObj_ne_top_iff X).2 hQ) hpos hval_lt ξ hξ

/-- **Theorem 1 (`thm:KL-L1-PCA`, equation `exponet-1`)**: at any limiting critical point
`Q_* ∈ St(d, K)` of `l1PcaObj X`, `l1PcaObj X` satisfies the uniform neighborhood KL inequality
with exponent `1 / 2`. -/
theorem kl_l1PcaObj_of_crit {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Q_star : Matrix (Fin d) (Fin K) ℝ}
    (hQ_star_crit : 0 ∈ VariationalAnalysis.limitingSubdiff (l1PcaObj X) Q_star) :
    ∃ ε_l ∈ Set.Ioo (0 : ℝ) 1, ∃ η_l > (0 : ℝ),
      ∀ Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K), ‖Q - Q_star‖ ≤ ε_l →
        η_l * |(l1PcaObj X Q).toReal - (l1PcaObj X Q_star).toReal| ^ (1 / 2 : ℝ) ≤
          Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (l1PcaObj X) Q) :=
  kl_l1PcaObj X ((l1PcaObj_ne_top_iff X).1 (VariationalAnalysis.ne_top_of_mem_limitingSubdiff
    hQ_star_crit))

private lemma loocObj_eq_l1PcaBlockObj_of_fst_eq {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {P_star : Matrix (Fin n) (Fin K) ℝ} (hP_star : P_star ∈ signMatrixSet (Fin n) (Fin K))
    {Z : l1PcaBlockSpace n d K} (hZ_eq : Z.fst = P_star) :
    l1PcaBlockObj X Z = loocObj (-(X * P_star)) Z.snd := by
  rw [l1PcaBlockObj_def, loocObj_def, hZ_eq,
    VariationalAnalysis.charIndicator_of_mem hP_star, add_zero]
  congr 1
  congr 1
  rw [inner_transpose_mul_eq_mul_inner_kl, inner_neg_left]

private def blockInrLI (n d K : ℕ) : Matrix (Fin d) (Fin K) ℝ →ₗᵢ[ℝ] l1PcaBlockSpace n d K where
  toLinearMap :=
    { toFun := fun H ↦ WithLp.toLp 2 (0, H)
      map_add' := fun H₁ H₂ ↦ by rw [← WithLp.toLp_add]; simp
      map_smul' := fun c H ↦ by rw [← WithLp.toLp_smul]; simp }
  norm_map' H := by
    have hsq : ‖(WithLp.toLp 2 (0, H) : l1PcaBlockSpace n d K)‖ ^ 2 = ‖H‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(0 : Matrix (Fin n) (Fin K) ℝ)‖ ^ 2 + ‖H‖ ^ 2 = ‖H‖ ^ 2
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma comp_blockInrLI_mem_limitingSubdiff_loocObj {d n K : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) {P_star : Matrix (Fin n) (Fin K) ℝ}
    {Z : l1PcaBlockSpace n d K} (hZ_eq : Z.fst = P_star) {ξ}
    (hξ : ξ ∈ VariationalAnalysis.limitingSubdiff (l1PcaBlockObj X) Z) :
    ξ.comp (blockInrLI n d K).toContinuousLinearMap ∈
      VariationalAnalysis.limitingSubdiff (loocObj (-(X * P_star))) Z.snd := by
  rw [mem_limitingSubdiff_l1PcaBlockObj_iff] at hξ
  rcases hξ with ⟨_, hQ, _, N_Q, hNQ, hξ_eq⟩
  rw [loocObj_eq_fn_kl, Matrix.mem_limitingSubdiff_linear_add_stiefel_iff]
  refine ⟨hQ, N_Q, hNQ, fun H ↦ ?_⟩
  change ξ (WithLp.toLp 2 (0, H)) = _
  rw [hξ_eq 0 H, hZ_eq, inner_zero_right, zero_add]

/-- Every feasible point `Z` with `Z.fst ∈ B(n, K)` and `Z.snd ∈ St(d, K)` satisfies
`VariationalAnalysis.HasTwoSidedLojasiewiczAt (l1PcaBlockObj X) Z (1 / 2)`. -/
theorem hasTwoSidedLojasiewiczAt_l1PcaBlockObj {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Z : l1PcaBlockSpace n d K} (hP : Z.fst ∈ signMatrixSet (Fin n) (Fin K))
    (hQ : Z.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    VariationalAnalysis.HasTwoSidedLojasiewiczAt (l1PcaBlockObj X) Z (1 / 2) := by
  let A : Matrix (Fin d) (Fin K) ℝ := -(X * Z.fst)
  obtain ⟨_, _, _, U₀, hU₀, η₀, hη₀, c₀, hc₀, hkl₀⟩ :=
    VariationalAnalysis.hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm.1
      (hasTwoSidedLojasiewiczAt_loocObj A Z.snd hQ)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.1 hU₀
  let r : ℝ := min r₀ 1
  have hr_pos : 0 < r := lt_min hr₀_pos zero_lt_one
  let U : Set (l1PcaBlockSpace n d K) := Metric.ball Z r
  have hU_nhds : U ∈ 𝓝 Z := Metric.ball_mem_nhds Z hr_pos
  rw [VariationalAnalysis.hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm]
  refine ⟨⟨by norm_num, by norm_num⟩, l1PcaBlockObj_ne_bot X Z,
    (l1PcaBlockObj_ne_top_iff X).2 ⟨hP, hQ⟩, U, hU_nhds, η₀, hη₀, c₀, hc₀,
    fun W hW _ hW_top hpos hlt ξ hξ ↦ ?_⟩
  obtain ⟨hWP, hWQ⟩ := (l1PcaBlockObj_ne_top_iff X).1 hW_top
  have hW_dist : ‖W - Z‖ < r := by simpa [U, Metric.mem_ball, dist_eq_norm] using hW
  have hfst_eq : W.fst = Z.fst := by
    have hlt1 : ‖W.fst - Z.fst‖ < 2 := by
      have h1 : ‖W.fst - Z.fst‖ ≤ ‖W - Z‖ := norm_fst_le_withLp (W - Z)
      have h2 : r ≤ 1 := min_le_right _ _
      linarith
    exact eq_of_mem_signMatrixSet_of_norm_sub_lt_two hWP hP hlt1
  have hW_snd_U0 : W.snd ∈ U₀ := by
    refine hr₀_sub ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖W.snd - Z.snd‖ ^ 2 ≤ ‖W - Z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hsnd_le : ‖W.snd - Z.snd‖ ≤ ‖W - Z‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact hsnd_le.trans_lt (hW_dist.trans_le (min_le_left _ _))
  have hW_looc : l1PcaBlockObj X W = loocObj A W.snd :=
    loocObj_eq_l1PcaBlockObj_of_fst_eq X hP hfst_eq
  have hZ_looc : l1PcaBlockObj X Z = loocObj A Z.snd :=
    loocObj_eq_l1PcaBlockObj_of_fst_eq X hP rfl
  have hη_mem : ξ.comp (blockInrLI n d K).toContinuousLinearMap ∈
      VariationalAnalysis.limitingSubdiff (loocObj A) W.snd :=
    comp_blockInrLI_mem_limitingSubdiff_loocObj X hfst_eq hξ
  have hbound := hkl₀ W.snd hW_snd_U0 (loocObj_ne_bot A W.snd) ((loocObj_ne_top_iff A W.snd).2 hWQ)
    (by rwa [← hW_looc, ← hZ_looc]) (by rwa [← hW_looc, ← hZ_looc]) _ hη_mem
  have hnorm_le : ‖ξ.comp (blockInrLI n d K).toContinuousLinearMap‖ ≤ ‖ξ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) fun H ↦ ?_
    change |ξ (blockInrLI n d K H)| ≤ ‖ξ‖ * ‖H‖
    rw [← Real.norm_eq_abs, ← (blockInrLI n d K).norm_map H]
    exact ξ.le_opNorm _
  rw [hW_looc, hZ_looc]
  exact hbound.trans hnorm_le

/-- **Theorem 1 (`thm:KL-L1-PCA`, equation `exponet-2`)**: at any limiting critical point
`Z_* ∈ B(n, K) × St(d, K)` of `l1PcaBlockObj X`, `l1PcaBlockObj X` satisfies the uniform
neighborhood KL inequality with exponent `1 / 2`. -/
theorem kl_l1PcaBlockObj_of_crit {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Z_star : l1PcaBlockSpace n d K}
    (hZ_star_crit : 0 ∈ VariationalAnalysis.limitingSubdiff (l1PcaBlockObj X) Z_star) :
    ∃ ε_h ∈ Set.Ioo (0 : ℝ) 1, ∃ η_h > (0 : ℝ),
      ∀ Z : l1PcaBlockSpace n d K,
        Z.fst ∈ signMatrixSet (Fin n) (Fin K) →
        Z.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) →
        ‖Z - Z_star‖ ≤ ε_h →
          η_h * |(l1PcaBlockObj X Z).toReal - (l1PcaBlockObj X Z_star).toReal| ^ (1 / 2 : ℝ) ≤
            Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (l1PcaBlockObj X) Z) := by
  have hcrit := (zero_mem_limitingSubdiff_l1PcaBlockObj_iff X).1 hZ_star_crit
  rcases hcrit with ⟨hP_star, hQ_star, hXP_star⟩
  let A : Matrix (Fin d) (Fin K) ℝ := -(X * Z_star.fst)
  have hQ_looc_crit : 0 ∈ VariationalAnalysis.limitingSubdiff (loocObj A) Z_star.snd := by
    rw [loocObj_eq_fn_kl, Matrix.zero_mem_limitingSubdiff_linear_add_stiefel_iff]
    exact ⟨hQ_star, (Matrix.stiefelCanonicalGrad_eq_zero_iff_mem_stiefelNormalSubspace hQ_star A).2
      ((Matrix.stiefelNormalSubspace Z_star.snd).neg_mem hXP_star)⟩
  obtain ⟨ε_g, ⟨hε_pos, hε_lt⟩, η_g, hη_pos, hkl_looc⟩ := kl_loocObj A
  refine ⟨ε_g, ⟨hε_pos, hε_lt⟩, η_g, hη_pos, fun Z hP hQ hnorm ↦ ?_⟩
  have hfst_eq : Z.fst = Z_star.fst := by
    have h1 : ‖Z.fst - Z_star.fst‖ ≤ ‖Z - Z_star‖ := norm_fst_le_withLp (Z - Z_star)
    have hlt2 : ‖Z.fst - Z_star.fst‖ < 2 := by linarith
    exact eq_of_mem_signMatrixSet_of_norm_sub_lt_two hP hP_star hlt2
  have hsnd_norm : ‖Z.snd - Z_star.snd‖ ≤ ε_g := by
    have hsq : ‖Z.snd - Z_star.snd‖ ^ 2 ≤ ‖Z - Z_star‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans hnorm
  have hW_looc : l1PcaBlockObj X Z = loocObj A Z.snd :=
    loocObj_eq_l1PcaBlockObj_of_fst_eq X hP_star hfst_eq
  have hZ_looc : l1PcaBlockObj X Z_star = loocObj A Z_star.snd :=
    loocObj_eq_l1PcaBlockObj_of_fst_eq X hP_star rfl
  have hlooc_bound := hkl_looc Z.snd hQ Z_star.snd hQ_star hQ_looc_crit hsnd_norm
  rw [hW_looc, hZ_looc]
  refine hlooc_bound.trans ?_
  refine (Metric.le_infDist (limitingSubdiff_l1PcaBlockObj_nonempty X hP hQ)).2 fun ξ hξ ↦ ?_
  rw [dist_zero_left]
  have hη_mem : ξ.comp (blockInrLI n d K).toContinuousLinearMap ∈
      VariationalAnalysis.limitingSubdiff (loocObj A) Z.snd :=
    comp_blockInrLI_mem_limitingSubdiff_loocObj X hfst_eq hξ
  have hinf_le : Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (loocObj A) Z.snd) ≤
      ‖ξ.comp (blockInrLI n d K).toContinuousLinearMap‖ := by
    have hdist := Metric.infDist_le_dist_of_mem (x := 0) hη_mem
    rwa [dist_zero_left] at hdist
  have hnorm_le : ‖ξ.comp (blockInrLI n d K).toContinuousLinearMap‖ ≤ ‖ξ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) fun H ↦ ?_
    change |ξ (blockInrLI n d K H)| ≤ ‖ξ‖ * ‖H‖
    rw [← Real.norm_eq_abs, ← (blockInrLI n d K).norm_map H]
    exact ξ.le_opNorm _
  exact hinf_le.trans hnorm_le

end Theorem1

/-! ### 4. KL Exponent `1 / 2` for the PAMe Potential Function -/

section PotentialKL

private def blockFrobEquiv (n d K : ℕ) :
    l1PcaBlockSpace n d K ≃L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n × Fin K) × EuclideanSpace ℝ (Fin d × Fin K)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Matrix (Fin n) (Fin K) ℝ)
      (Matrix (Fin d) (Fin K) ℝ)).trans
    (((frobEquivKL (Fin n) (Fin K)).toContinuousLinearEquiv.prodCongr
      (frobEquivKL (Fin d) (Fin K)).toContinuousLinearEquiv).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n × Fin K))
        (EuclideanSpace ℝ (Fin d × Fin K))).symm)

private lemma blockFrobEquiv_apply_snd {n d K : ℕ} (Z : l1PcaBlockSpace n d K) :
    (blockFrobEquiv n d K Z).snd = frobEquivKL (Fin d) (Fin K) Z.snd := rfl

private lemma blockFrobEquiv_symm_apply {n d K : ℕ}
    (u : WithLp 2 (EuclideanSpace ℝ (Fin n × Fin K) × EuclideanSpace ℝ (Fin d × Fin K))) :
    (blockFrobEquiv n d K).symm u =
      WithLp.toLp 2 ((frobEquivKL (Fin n) (Fin K)).symm u.fst,
        (frobEquivKL (Fin d) (Fin K)).symm u.snd) := rfl

private def pameEuclEquiv (n d K : ℕ) :
    pamePotentialSpace n d K ≃L[ℝ]
      WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin n × Fin K) × EuclideanSpace ℝ (Fin d × Fin K)) ×
        EuclideanSpace ℝ (Fin d × Fin K)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (l1PcaBlockSpace n d K)
      (Matrix (Fin d) (Fin K) ℝ)).trans
    (((blockFrobEquiv n d K).prodCongr
      (frobEquivKL (Fin d) (Fin K)).toContinuousLinearEquiv).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (WithLp 2 (EuclideanSpace ℝ (Fin n × Fin K) × EuclideanSpace ℝ (Fin d × Fin K)))
        (EuclideanSpace ℝ (Fin d × Fin K))).symm)

private lemma pameEuclEquiv_apply_fst {n d K : ℕ} (C : pamePotentialSpace n d K) :
    (pameEuclEquiv n d K C).fst = blockFrobEquiv n d K C.fst := rfl

private lemma pameEuclEquiv_apply_snd {n d K : ℕ} (C : pamePotentialSpace n d K) :
    (pameEuclEquiv n d K C).snd = frobEquivKL (Fin d) (Fin K) C.snd := rfl

/-- At every point `(P, Q, Q')` in `B(n, K) × St(d, K) × ℝ^{d × K}`, the PAMe potential
`pamePotential X β` (`β > 0`) satisfies
`VariationalAnalysis.HasTwoSidedLojasiewiczAt _ _ (1 / 2)`. -/
theorem hasTwoSidedLojasiewiczAt_pamePotential {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {β : ℝ} (hβ : 0 < β) {C : pamePotentialSpace n d K}
    (hP : C.fst.fst ∈ signMatrixSet (Fin n) (Fin K))
    (hQ : C.fst.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    VariationalAnalysis.HasTwoSidedLojasiewiczAt (pamePotential X β) C (1 / 2) := by
  let H₁ := WithLp 2 (EuclideanSpace ℝ (Fin n × Fin K) × EuclideanSpace ℝ (Fin d × Fin K))
  let H₂ := EuclideanSpace ℝ (Fin d × Fin K)
  let e₁ := blockFrobEquiv n d K
  let e₂ := frobEquivKL (Fin d) (Fin K)
  let e := pameEuclEquiv n d K
  let f : H₁ → EReal := fun u ↦ l1PcaBlockObj X (e₁.symm u)
  let L : H₁ →L[ℝ] H₂ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n × Fin K)) H₂).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n × Fin K)) H₂ :
        H₁ →L[ℝ] EuclideanSpace ℝ (Fin n × Fin K) × H₂)
  let Ψ : WithLp 2 (H₁ × H₂) → EReal :=
    fun w ↦ f w.fst + (((β / 2) * ‖L w.fst - w.snd‖ ^ 2 : ℝ) : EReal)
  have hcomp : pamePotential X β = Ψ ∘ e := by
    ext W
    dsimp only [Function.comp_apply, Ψ, f]
    rw [pamePotential_def]
    have h1 : (e₁.symm (e W).fst) = W.fst := by
      rw [pameEuclEquiv_apply_fst]
      exact e₁.symm_apply_apply W.fst
    have h2 : L (e W).fst - (e W).snd = e₂ (W.fst.snd - W.snd) := by
      change (blockFrobEquiv n d K W.fst).snd - frobEquivKL (Fin d) (Fin K) W.snd =
        frobEquivKL (Fin d) (Fin K) (W.fst.snd - W.snd)
      rw [blockFrobEquiv_apply_snd, map_sub]
    rw [h1, h2, e₂.norm_map]
  have hf_kl : VariationalAnalysis.HasTwoSidedLojasiewiczAt f (e C).fst (1 / 2) := by
    have hC_kl : VariationalAnalysis.HasTwoSidedLojasiewiczAt (l1PcaBlockObj X) C.fst (1 / 2) :=
      hasTwoSidedLojasiewiczAt_l1PcaBlockObj X hP hQ
    have hC_kl' : VariationalAnalysis.HasTwoSidedLojasiewiczAt (l1PcaBlockObj X)
        (e₁.symm (e₁ C.fst)) (1 / 2) := by
      rwa [e₁.symm_apply_apply]
    exact hasTwoSidedLojasiewiczAt_comp_continuousLinearEquiv_of e₁.symm hC_kl'
  have hΨ_kl : VariationalAnalysis.HasTwoSidedLojasiewiczAt Ψ (e C) (1 / 2) := by
    refine VariationalAnalysis.hasTwoSidedLojasiewiczAt_add_quad_comp_sub_at hβ ?_ ?_
      (fun _ ↦ hf_kl)
    · exact l1PcaBlockObj_ne_bot X _
    · dsimp only [f]
      rw [pameEuclEquiv_apply_fst, e₁.symm_apply_apply]
      exact (l1PcaBlockObj_ne_top_iff X).2 ⟨hP, hQ⟩
  rw [hcomp]
  exact hasTwoSidedLojasiewiczAt_comp_continuousLinearEquiv_of e hΨ_kl

end PotentialKL

end Papers.arxiv_2107_07107
