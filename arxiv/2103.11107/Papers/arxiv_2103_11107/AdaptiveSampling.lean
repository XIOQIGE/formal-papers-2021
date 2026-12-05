module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Deshpande, Rameshwar Pratap, "On
   Subspace Approximation and Subset Selection in Fewer Passes by MCMC Sampling",
   arXiv:2103.11107 (v1), https://arxiv.org/abs/2103.11107. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11107.MarkovChain
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Multi-Round $\ell_2$ Adaptive Sampling Guarantees

This module formalizes the single-round and multi-round $\ell_2$ adaptive sampling expectation
bounds, both over the full dataset and over an arbitrary inlier subset, from *On Subspace
Approximation and Subset Selection in Fewer Passes by MCMC Sampling* by Amit Deshpande and
Rameshwar Pratap (`arXiv:2103.11107v1`), proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_11107.adaptiveOneRoundExpect_inlierSubsetErrP_two_le` and
  `Papers.arxiv_2103_11107.adaptiveOneRoundExpect_subsetErrP_two_le`: single-round $\ell_2$
  adaptive sampling expectation bounds over an inlier subset $I \subseteq [n]$ and over the full
  dataset.
* `Papers.arxiv_2103_11107.adaptiveMultiRoundExpect_succ_right` and
  `Papers.arxiv_2103_11107.prop_adaptive_iterations_geom`: right-step composition identity for
  multi-round adaptive expectation and geometric-sum $l$-round $\ell_2$ adaptive sampling bound.
* `Papers.arxiv_2103_11107.adaptiveOneRoundExpect_subsetErrP_two_wiener_le`: sharpened
  single-round $\ell_2$ adaptive sampling expectation bound via spectral Wiener shrinkage weights.
* `Papers.arxiv_2103_11107.prop_adaptive_iterations`,
  `Papers.arxiv_2103_11107.prop_adaptive_iterations_opt`, and
  `Papers.arxiv_2103_11107.adaptiveMultiRoundExpect_inlierSubsetErrP_two_le`: unconditional
  $l$-round $\ell_2$ adaptive sampling expectation bounds over the full dataset and over an
  inlier subset $I \subseteq [n]$.

## Source correspondence

* Section 3.2 (`l_p_subspace.tex`, lines 265–275): `prop_adaptive_iterations`,
  `prop_adaptive_iterations_opt` (together with `card_iteratedBatchUnion_le` in
  `MarkovChain.lean` for $|S_0 \cup T_{1:l}| \le |S_0| + t l$).
* Section 4 (`l_p_subspace_outliers.tex`, lines 11–26):
  `adaptiveOneRoundExpect_inlierSubsetErrP_two_le`,
  `adaptiveMultiRoundExpect_inlierSubsetErrP_two_le`.
-/

public section

namespace Papers.arxiv_2103_11107

open scoped BigOperators RealInnerProductSpace

/-! ### Empirical Moment and Spectral Shrinkage Core -/

private lemma norm_starProjection_le {d : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    ‖(U.starProjection x : EuclideanSpace ℝ (Fin d))‖ ≤ ‖x‖ := by
  have hpyth := pointSubspaceDist_sq_add_norm_starProjection_sq x U
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x)
    (by linarith [sq_nonneg (pointSubspaceDist x U)])

private lemma sum_prod_prob_eq_one {n : ℕ} {p : Fin n → ℝ} (hp : ∑ i : Fin n, p i = 1) (m : ℕ) :
    ∑ B : Fin m → Fin n, ∏ r : Fin m, p (B r) = 1 := by
  have hpi : (Finset.univ : Finset (Fin m → Fin n)) =
      Fintype.piFinset fun _ : Fin m ↦ (Finset.univ : Finset (Fin n)) := by ext B; simp
  rw [hpi, ← Finset.prod_univ_sum]; simp [hp]

private lemma iid_sum_sub_mean_eq_zero {n d : ℕ} (t : ℕ) (p : Fin n → ℝ)
    (hp : ∑ i : Fin n, p i = 1) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    let μ := ∑ i : Fin n, p i • ξ i
    ∑ B : Fin t → Fin n, (∏ r : Fin t, p (B r)) • (∑ s : Fin t, (ξ (B s) - μ)) = 0 := by
  intro μ
  have hsingle : ∑ i : Fin n, p i • (ξ i - μ) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp, one_smul]; exact sub_self μ
  induction t with
  | zero => simp
  | succ t ih =>
    let e := Fin.consEquiv (fun _ : Fin (t + 1) ↦ Fin n)
    rw [Fintype.sum_equiv e.symm _ (fun x ↦
      (∏ r : Fin (t + 1), p (e x r)) • (∑ s : Fin (t + 1), (ξ (e x s) - μ)))
      (fun B ↦ by simp [e]), Fintype.sum_prod_type]
    have hstep : ∀ x : Fin n × (Fin t → Fin n),
        (∏ r : Fin (t + 1), p (e x r)) • (∑ s : Fin (t + 1), (ξ (e x s) - μ)) =
        (p x.1 * ∏ r : Fin t, p (x.2 r)) • (ξ x.1 - μ) +
          p x.1 • ((∏ r : Fin t, p (x.2 r)) • ∑ s : Fin t, (ξ (x.2 s) - μ)) := by
      rintro ⟨i, B⟩; rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, smul_add, mul_smul]
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.smul_sum, ih, smul_zero,
      Finset.sum_const_zero, add_zero]
    have hinner : ∀ i : Fin n, ∑ B : Fin t → Fin n, (p i * ∏ r : Fin t, p (B r)) • (ξ i - μ) =
        (∑ B : Fin t → Fin n, ∏ r : Fin t, p (B r)) • (p i • (ξ i - μ)) := fun i ↦ by
      rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun B _ ↦ by rw [mul_comm, mul_smul]
    simp_rw [hinner, sum_prod_prob_eq_one hp t, one_smul, hsingle]

private lemma iid_sum_norm_sq_sub_mean_eq {n d : ℕ} (t : ℕ) (p : Fin n → ℝ)
    (hp : ∑ i : Fin n, p i = 1) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    let μ := ∑ i : Fin n, p i • ξ i
    ∑ B : Fin t → Fin n, (∏ r : Fin t, p (B r)) * ‖∑ s : Fin t, (ξ (B s) - μ)‖ ^ 2 =
      (t : ℝ) * ∑ i : Fin n, p i * ‖ξ i - μ‖ ^ 2 := by
  intro μ
  induction t with
  | zero => simp
  | succ t ih =>
    let e := Fin.consEquiv (fun _ : Fin (t + 1) ↦ Fin n)
    rw [Fintype.sum_equiv e.symm _ (fun x ↦
      (∏ r : Fin (t + 1), p (e x r)) * ‖∑ s : Fin (t + 1), (ξ (e x s) - μ)‖ ^ 2)
      (fun B ↦ by simp [e]), Fintype.sum_prod_type]
    have hstep : ∀ x : Fin n × (Fin t → Fin n),
        (∏ r : Fin (t + 1), p (e x r)) * ‖∑ s : Fin (t + 1), (ξ (e x s) - μ)‖ ^ 2 =
        (p x.1 * ‖ξ x.1 - μ‖ ^ 2) * (∏ r : Fin t, p (x.2 r)) +
          2 * ⟪p x.1 • (ξ x.1 - μ), (∏ r : Fin t, p (x.2 r)) • ∑ s : Fin t, (ξ (x.2 s) - μ)⟫ +
          p x.1 * ((∏ r : Fin t, p (x.2 r)) * ‖∑ s : Fin t, (ξ (x.2 s) - μ)‖ ^ 2) := by
      rintro ⟨i, B⟩; rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]; ring
    simp_rw [hstep, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, ∑ B : Fin t → Fin n,
        (p i * ‖ξ i - μ‖ ^ 2) * (∏ r : Fin t, p (B r)) = ∑ i : Fin n, p i * ‖ξ i - μ‖ ^ 2 := by
      simp_rw [← Finset.mul_sum, sum_prod_prob_eq_one hp t, mul_one]
    have hzero : ∑ B : Fin t → Fin n, (∏ r : Fin t, p (B r)) • ∑ s : Fin t, (ξ (B s) - μ) = 0 :=
      iid_sum_sub_mean_eq_zero t p hp ξ
    have h2 : ∑ i : Fin n, ∑ B : Fin t → Fin n,
        2 * ⟪p i • (ξ i - μ), (∏ r : Fin t, p (B r)) • ∑ s : Fin t, (ξ (B s) - μ)⟫ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [← Finset.mul_sum, ← inner_sum, hzero, inner_zero_right, mul_zero]
    have h3 : ∑ i : Fin n, ∑ B : Fin t → Fin n,
        p i * ((∏ r : Fin t, p (B r)) * ‖∑ s : Fin t, (ξ (B s) - μ)‖ ^ 2) =
        (t : ℝ) * ∑ i : Fin n, p i * ‖ξ i - μ‖ ^ 2 := by
      simp_rw [← Finset.mul_sum, ih, ← Finset.sum_mul, hp, one_mul]
    rw [h1, h2, h3, Nat.cast_add, Nat.cast_one]; ring

private lemma iid_avg_norm_sq_sub_mean_eq {n d : ℕ} {t : ℕ} (ht : 0 < t) (p : Fin n → ℝ)
    (hp : ∑ i : Fin n, p i = 1) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    let μ := ∑ i : Fin n, p i • ξ i
    ∑ B : Fin t → Fin n,
        (∏ r : Fin t, p (B r)) * ‖((t : ℝ)⁻¹ • ∑ s : Fin t, ξ (B s)) - μ‖ ^ 2 =
      (t : ℝ)⁻¹ * ((∑ i : Fin n, p i * ‖ξ i‖ ^ 2) - ‖μ‖ ^ 2) := by
  intro μ
  have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hnorm : ∀ B : Fin t → Fin n, ‖((t : ℝ)⁻¹ • ∑ s : Fin t, ξ (B s)) - μ‖ ^ 2 =
      ((t : ℝ)⁻¹) ^ 2 * ‖∑ s : Fin t, (ξ (B s) - μ)‖ ^ 2 := fun B ↦ by
    have hdiff : ((t : ℝ)⁻¹ • ∑ s : Fin t, ξ (B s)) - μ =
        (t : ℝ)⁻¹ • ∑ s : Fin t, (ξ (B s) - μ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ ht', one_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hpull : ∑ B : Fin t → Fin n, (∏ r : Fin t, p (B r)) *
        (((t : ℝ)⁻¹) ^ 2 * ‖∑ s : Fin t, (ξ (B s) - μ)‖ ^ 2) =
      ((t : ℝ)⁻¹) ^ 2 *
        ∑ B : Fin t → Fin n, (∏ r : Fin t, p (B r)) * ‖∑ s : Fin t, (ξ (B s) - μ)‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ ↦ by ring
  have hvar : ∑ i : Fin n, p i * ‖ξ i - μ‖ ^ 2 = (∑ i : Fin n, p i * ‖ξ i‖ ^ 2) - ‖μ‖ ^ 2 := by
    have hexp : ∀ i : Fin n,
        p i * ‖ξ i - μ‖ ^ 2 = p i * ‖ξ i‖ ^ 2 - 2 * ⟪p i • ξ i, μ⟫ + p i * ‖μ‖ ^ 2 := fun i ↦ by
      rw [norm_sub_sq_real, inner_smul_left]; simp only [RCLike.conj_to_real]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
      ← Finset.sum_mul, hp, one_mul]
    linarith [real_inner_self_eq_norm_sq μ]
  simp_rw [hnorm]; rw [hpull, iid_sum_norm_sq_sub_mean_eq t p hp ξ, hvar]; field_simp [ht']

private lemma sum_norm_sq_sum_smul_of_ortho {n d r : ℕ}
    (I : Finset (Fin n)) (v : Fin n → EuclideanSpace ℝ (Fin d))
    (e : Fin r → EuclideanSpace ℝ (Fin d)) (lam : Fin r → ℝ)
    (hortho : ∀ l l' : Fin r, ∑ j ∈ I, ⟪v j, e l⟫ * ⟪v j, e l'⟫ = if l = l' then lam l else 0)
    (δ : Fin r → EuclideanSpace ℝ (Fin d)) :
    ∑ j ∈ I, ‖∑ l : Fin r, ⟪v j, e l⟫ • δ l‖ ^ 2 = ∑ l : Fin r, lam l * ‖δ l‖ ^ 2 := by
  have hpt : ∀ j ∈ I, ‖∑ l : Fin r, ⟪v j, e l⟫ • δ l‖ ^ 2 =
      ∑ l : Fin r, ∑ l' : Fin r, (⟪v j, e l⟫ * ⟪v j, e l'⟫) * ⟪δ l, δ l'⟫ := fun j _ ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_sum]; exact Finset.sum_congr rfl fun l' _ ↦ by
      rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun l' _ ↦ by rw [← Finset.sum_mul, hortho l l'])]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    real_inner_self_eq_norm_sq]

private lemma adaptiveOneRound_shrunk_core {n d t : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (ht : 0 < t)
    (I S : Finset (Fin n)) (herr_pos : 0 < subsetErrP 2 X S)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (φ : ℝ → ℝ)
    (hφ : ∀ x, 0 ≤ x → x ≤ subsetErrP 2 X S → 0 ≤ φ x ∧ φ x ≤ 1) :
    let W := Submodule.map (subsetSpan X S)ᗮ.starProjection.toLinearMap V
    ∃ (E' : ℝ) (lam : Fin (Module.finrank ℝ W) → ℝ),
      0 ≤ E' ∧ E' ≤ inlierErrP 2 X I V ∧ (∀ l, 0 ≤ lam l) ∧
      (I = Finset.univ → E' + ∑ l, lam l = subsetErrP 2 X S) ∧
      adaptiveOneRoundExpect 2 X t S (inlierSubsetErrP 2 X I) ≤
        E' + ∑ l, ((1 - φ (lam l)) ^ 2 * lam l +
          ((φ (lam l)) ^ 2 / (t : ℝ)) * (subsetErrP 2 X S - lam l)) := by
  intro W
  have herr : subsetErrP 2 X S ≠ 0 := herr_pos.ne'
  have hn : 0 < n := by
    by_contra hn0; obtain rfl : n = 0 := by omega
    simp [subsetErrP_def, errP_def] at herr
  let E_S : ℝ := subsetErrP 2 X S
  let U := subsetSpan X S
  let u : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ Uᗮ.starProjection (X i)
  have hu_sq : ∀ i : Fin n, ‖u i‖ ^ 2 = pointSubspaceDist (X i) U ^ (2 : ℝ) := fun i ↦ by
    rw [← pointSubspaceDist_eq_norm_starProjection_orthogonal (X i) U, Real.rpow_two]
  have hsum_u : ∑ i : Fin n, ‖u i‖ ^ 2 = E_S := by
    dsimp [E_S]; rw [subsetErrP_def, errP_def]; exact Finset.sum_congr rfl fun i _ ↦ hu_sq i
  let p : Fin n → ℝ := adaptivePointProb 2 X S
  have hp_sum : ∑ i : Fin n, p i = 1 := sum_adaptivePointProb 2 X S hn
  have hp_eq : ∀ i : Fin n, p i = ‖u i‖ ^ 2 / E_S := fun i ↦ by
    dsimp [p, E_S]; rw [adaptivePointProb_of_pos 2 X S i herr_pos, hu_sq i]
  have hp_zero_imp : ∀ i : Fin n, p i = 0 → u i = 0 := fun i hpi ↦ by
    rw [hp_eq i, div_eq_zero_iff] at hpi
    exact hpi.elim (fun h ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp h)) (fun h ↦ (herr h).elim)
  have hp_smul_div : ∀ (i : Fin n) (c : ℝ), p i • ((c / p i) • u i) = c • u i := fun i c ↦ by
    by_cases hpi : p i = 0
    · simp [hp_zero_imp i hpi]
    · rw [smul_smul, mul_div_cancel₀ c hpi]
  have hp_mul_div_sq_le : ∀ (i : Fin n) (c : ℝ),
      p i * ‖(c / p i) • u i‖ ^ 2 ≤ c ^ 2 * E_S := fun i c ↦ by
    by_cases hpi : p i = 0
    · simp only [hp_zero_imp i hpi, smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg (sq_nonneg c) herr_pos.le
    · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
      have hu_eq : ‖u i‖ ^ 2 = p i * E_S := by rw [hp_eq i, div_mul_cancel₀ _ herr]
      rw [hu_eq]; exact le_of_eq (by field_simp [hpi])
  let r := Module.finrank ℝ W
  let vW : Fin n → W := fun i ↦ ⟨W.starProjection (u i), W.starProjection_apply_mem (u i)⟩
  let v : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ W.starProjection (u i)
  have huv_ortho : ∀ (i : Fin n) {w : EuclideanSpace ℝ (Fin d)}, w ∈ W → ⟪u i - v i, w⟫ = 0 :=
    fun i hw ↦ Submodule.starProjection_inner_eq_zero (u i) hw
  have huv_pyth : ∀ i : Fin n, ‖u i - v i‖ ^ 2 + ‖v i‖ ^ 2 = ‖u i‖ ^ 2 := fun i ↦ by
    have h := pointSubspaceDist_sq_add_norm_starProjection_sq (u i) W
    rwa [pointSubspaceDist_eq_norm_sub_starProjection (u i) W] at h
  have huv_le : ∀ i : Fin n, ‖u i - v i‖ ^ 2 ≤ pointSubspaceDist (X i) V ^ (2 : ℝ) := fun i ↦ by
    let wi : EuclideanSpace ℝ (Fin d) := Uᗮ.starProjection (V.starProjection (X i))
    have hwi_mem : wi ∈ W := Submodule.mem_map_of_mem (V.starProjection_apply_mem (X i))
    have h1 : ‖u i - v i‖ ≤ ‖u i - wi‖ := by
      dsimp [v]; rw [← pointSubspaceDist_eq_norm_sub_starProjection (u i) W]
      exact pointSubspaceDist_le_norm_sub (u i) hwi_mem
    have h2 : ‖u i - wi‖ ≤ pointSubspaceDist (X i) V := by
      have hsub : u i - wi = Uᗮ.starProjection (X i - V.starProjection (X i)) := by
        dsimp [u, wi]; rw [map_sub]
      rw [hsub, pointSubspaceDist_eq_norm_sub_starProjection]
      exact norm_starProjection_le Uᗮ (X i - V.starProjection (X i))
    have hle := h1.trans h2
    rw [Real.rpow_two]; exact sq_le_sq.mpr (by
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (pointSubspaceDist_nonneg _ _)])
  let E' : ℝ := ∑ i ∈ I, ‖u i - v i‖ ^ 2
  have hE'_nonneg : 0 ≤ E' := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hE'_le : E' ≤ inlierErrP 2 X I V := by
    rw [inlierErrP_def]; exact Finset.sum_le_sum fun i _ ↦ huv_le i
  let T : W →ₗ[ℝ] W := ∑ i ∈ I, (innerSL ℝ (vW i)).smulRight (vW i)
  have hT_apply : ∀ w : W, T w = ∑ i ∈ I, ⟪vW i, w⟫ • vW i := fun w ↦ by
    simp [T, LinearMap.sum_apply]
  have hT_symm : T.IsSymmetric := fun x y ↦ by
    rw [hT_apply, hT_apply, sum_inner, inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (vW i) x]; ring
  let bW : OrthonormalBasis (Fin r) ℝ W := hT_symm.eigenvectorBasis rfl
  let lam : Fin r → ℝ := hT_symm.eigenvalues rfl
  let e : Fin r → EuclideanSpace ℝ (Fin d) := fun l ↦ (bW l : EuclideanSpace ℝ (Fin d))
  have he_mem : ∀ l : Fin r, e l ∈ W := fun l ↦ (bW l).2
  have he_norm : ∀ l : Fin r, ‖e l‖ = 1 :=
    fun l ↦ (Submodule.norm_coe (bW l)).trans (bW.orthonormal.1 l)
  have hT_eig : ∀ l : Fin r, ∑ i ∈ I, ⟪v i, e l⟫ • v i = lam l • e l := fun l ↦ by
    have heq := congrArg (Subtype.val : W → EuclideanSpace ℝ (Fin d))
      (hT_symm.apply_eigenvectorBasis rfl l)
    rwa [hT_apply, Submodule.coe_sum] at heq
  have hortho : ∀ l l' : Fin r,
      ∑ i ∈ I, ⟪v i, e l⟫ * ⟪v i, e l'⟫ = if l = l' then lam l else 0 := fun l l' ↦ by
    have h1 : ∑ i ∈ I, ⟪v i, e l⟫ * ⟪v i, e l'⟫ = ⟪∑ i ∈ I, ⟪v i, e l⟫ • v i, e l'⟫ := by
      rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]
    have hb : ⟪e l, e l'⟫ = if l = l' then 1 else 0 := orthonormal_iff_ite.mp bW.orthonormal l l'
    rw [h1, hT_eig l, real_inner_smul_left, hb]; split_ifs <;> ring
  have hlam_eq : ∀ l : Fin r, ∑ i ∈ I, ⟪v i, e l⟫ ^ 2 = lam l := fun l ↦ by
    simpa only [↓reduceIte, ← sq] using hortho l l
  have hlam_nonneg : ∀ l : Fin r, 0 ≤ lam l := fun l ↦ by
    rw [← hlam_eq l]; exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hlam_zero_imp : ∀ (l : Fin r) (i : Fin n), i ∈ I → lam l = 0 → ⟪v i, e l⟫ = 0 :=
    fun l i hi h0 ↦ sq_eq_zero_iff.mp (le_antisymm
      ((Finset.single_le_sum (f := fun j ↦ ⟪v j, e l⟫ ^ 2)
        (fun _ _ ↦ sq_nonneg _) hi).trans_eq (by rw [hlam_eq l, h0])) (sq_nonneg _))
  have hv_decomp : ∀ j : Fin n, v j = ∑ l : Fin r, ⟪v j, e l⟫ • e l := fun j ↦ by
    have hrep := bW.sum_repr_symm (bW.repr (vW j))
    rw [LinearIsometryEquiv.symm_apply_apply] at hrep
    have hval := congrArg (Subtype.val : W → EuclideanSpace ℝ (Fin d)) hrep.symm
    rw [Submodule.coe_sum] at hval
    exact hval.trans (Finset.sum_congr rfl fun l _ ↦ by
      rw [Submodule.coe_smul, OrthonormalBasis.repr_apply_apply, real_inner_comm]; rfl)
  have hsum_lam_eq : ∑ l : Fin r, lam l = ∑ j ∈ I, ‖v j‖ ^ 2 := by
    have hq := sum_norm_sq_sum_smul_of_ortho I v e lam hortho e
    have hlhs : ∑ j ∈ I, ‖∑ l : Fin r, ⟪v j, e l⟫ • e l‖ ^ 2 = ∑ j ∈ I, ‖v j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← hv_decomp j]
    have hrhs : ∑ l : Fin r, lam l * ‖e l‖ ^ 2 = ∑ l : Fin r, lam l :=
      Finset.sum_congr rfl fun l _ ↦ by rw [he_norm l, one_pow, mul_one]
    exact (hrhs.symm.trans hq.symm).trans hlhs
  have hE'_add_lam_eq : E' + ∑ l : Fin r, lam l = ∑ i ∈ I, ‖u i‖ ^ 2 := by
    rw [hsum_lam_eq, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ huv_pyth i
  have hE'_add_lam_le : E' + ∑ l : Fin r, lam l ≤ E_S := by
    rw [hE'_add_lam_eq, ← hsum_u]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ ↦ sq_nonneg _
  have hlam_le_ES : ∀ l : Fin r, lam l ≤ E_S := fun l ↦ by
    linarith [Finset.single_le_sum (fun l' _ ↦ hlam_nonneg l') (Finset.mem_univ l)]
  let θ : Fin r → ℝ := fun l ↦ φ (lam l)
  have hθ_nonneg : ∀ l : Fin r, 0 ≤ θ l := fun l ↦ (hφ (lam l) (hlam_nonneg l) (hlam_le_ES l)).1
  have hθ_le_one : ∀ l : Fin r, θ l ≤ 1 := fun l ↦ (hφ (lam l) (hlam_nonneg l) (hlam_le_ES l)).2
  let ξ : Fin r → Fin n → EuclideanSpace ℝ (Fin d) := fun l i ↦
    if i ∈ I then ((⟪v i, e l⟫ / lam l) / p i) • u i else 0
  let e_bar : Fin r → EuclideanSpace ℝ (Fin d) := fun l ↦ ∑ i : Fin n, p i • ξ l i
  have he_bar_eq : ∀ l : Fin r, e_bar l = ∑ i ∈ I, (⟪v i, e l⟫ / lam l) • u i := fun l ↦ by
    dsimp [e_bar, ξ]
    have hfilt : Finset.univ.filter (· ∈ I) = I := by ext i; simp
    simp_rw [smul_ite, smul_zero, ← Finset.sum_filter, hfilt]
    exact Finset.sum_congr rfl fun i _ ↦ hp_smul_div i (⟪v i, e l⟫ / lam l)
  have hξ_second_moment : ∀ l : Fin r,
      lam l * (∑ i : Fin n, p i * ‖ξ l i‖ ^ 2) ≤ E_S := fun l ↦ by
    by_cases hl : lam l = 0
    · rw [hl, zero_mul]; exact herr_pos.le
    · have hpos : 0 < lam l := lt_of_le_of_ne (hlam_nonneg l) (Ne.symm hl)
      have hsum_le : ∑ i : Fin n, p i * ‖ξ l i‖ ^ 2 ≤
          ∑ i ∈ I, (⟪v i, e l⟫ / lam l) ^ 2 * E_S := by
        have hfilt : Finset.univ.filter (· ∈ I) = I := by ext i; simp
        rw [← hfilt, Finset.sum_filter]; refine Finset.sum_le_sum fun i _ ↦ ?_
        dsimp [ξ]; split_ifs with hi
        · exact hp_mul_div_sq_le i (⟪v i, e l⟫ / lam l)
        · simp
      refine (mul_le_mul_of_nonneg_left hsum_le hpos.le).trans_eq ?_
      have hrew : ∑ i ∈ I, (⟪v i, e l⟫ / lam l) ^ 2 * E_S =
          (∑ i ∈ I, ⟪v i, e l⟫ ^ 2) / lam l ^ 2 * E_S := by
        simp_rw [div_pow, ← Finset.sum_mul, ← Finset.sum_div]
      rw [hrew, hlam_eq l]; field_simp [hl]
  let z : Fin r → EuclideanSpace ℝ (Fin d) :=
    fun l ↦ ∑ i ∈ I, (⟪v i, e l⟫ / lam l) • (u i - v i)
  have hz_ortho : ∀ (l : Fin r) {w : EuclideanSpace ℝ (Fin d)}, w ∈ W → ⟪z l, w⟫ = 0 :=
    fun l {_} hw ↦ by
      dsimp [z]; rw [sum_inner]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [real_inner_smul_left, huv_ortho i hw, mul_zero]
  have he_bar_decomp : ∀ l : Fin r, lam l ≠ 0 → e_bar l = e l + z l := fun l hl ↦ by
    have hel : e l = ∑ i ∈ I, (⟪v i, e l⟫ / lam l) • v i := by
      have h1 := congrArg ((lam l)⁻¹ • ·) (hT_eig l)
      rw [smul_smul, inv_mul_cancel₀ hl, one_smul, Finset.smul_sum] at h1
      exact h1.symm.trans (Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, div_eq_inv_mul])
    rw [congrArg (· + z l) hel, he_bar_eq l]; dsimp [z]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_add, add_sub_cancel]
  have he_bar_norm_sq : ∀ l : Fin r, lam l ≠ 0 → 1 ≤ ‖e_bar l‖ ^ 2 := fun l hl ↦ by
    rw [he_bar_decomp l hl]
    have horth_ez : ⟪e l, z l⟫ = 0 := by rw [real_inner_comm]; exact hz_ortho l (he_mem l)
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (e l) (z l) horth_ez, he_norm l,
      mul_one]
    linarith [mul_self_nonneg ‖z l‖]
  let e_hat : Fin r → (Fin t → Fin n) → EuclideanSpace ℝ (Fin d) :=
    fun l B ↦ (t : ℝ)⁻¹ • ∑ s : Fin t, ξ l (B s)
  let v_hat : Fin n → (Fin t → Fin n) → EuclideanSpace ℝ (Fin d) :=
    fun j B ↦ ∑ l : Fin r, (θ l * ⟪v j, e l⟫) • e_hat l B
  let v_bar : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦ ∑ l : Fin r, (θ l * ⟪v j, e l⟫) • e_bar l
  have hu_mem : ∀ (B : Fin t → Fin n) (s : Fin t), u (B s) ∈ subsetSpan X (S ∪ batchSet B) :=
    fun B s ↦ by
      dsimp [u]; rw [Submodule.starProjection_orthogonal_val]
      exact Submodule.sub_mem _
        (mem_subsetSpan_of_mem X (Finset.mem_union_right S ((mem_batchSet_iff B _).mpr ⟨s, rfl⟩)))
        (subsetSpan_mono X Finset.subset_union_left (U.starProjection_apply_mem (X (B s))))
  have hv_hat_mem : ∀ (j : Fin n) (B : Fin t → Fin n), v_hat j B ∈ subsetSpan X (S ∪ batchSet B) :=
    fun j B ↦ Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ <| Submodule.smul_mem _ _ <|
      Submodule.sum_mem _ fun s _ ↦ by
        dsimp [ξ]; split_ifs
        exacts [Submodule.smul_mem _ _ (hu_mem B s), Submodule.zero_mem _]
  have hdist_le_v_hat : ∀ (j : Fin n) (B : Fin t → Fin n),
      pointSubspaceDist (X j) (subsetSpan X (S ∪ batchSet B)) ^ (2 : ℝ) ≤ ‖u j - v_hat j B‖ ^ 2 :=
    fun j B ↦ by
      have hmem := Submodule.add_mem _
        (subsetSpan_mono X Finset.subset_union_left (U.starProjection_apply_mem (X j)))
        (hv_hat_mem j B)
      have hle := pointSubspaceDist_le_norm_sub (X j) hmem
      have hsub : X j - ((U.starProjection (X j) : EuclideanSpace ℝ (Fin d)) + v_hat j B) =
          u j - v_hat j B := by
        dsimp [u]; rw [Submodule.starProjection_orthogonal_val, sub_add_eq_sub_sub]
      rw [hsub] at hle; rw [Real.rpow_two]
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg (pointSubspaceDist_nonneg _ _),
        abs_of_nonneg (norm_nonneg _)])
  have he_hat_mean : ∀ l : Fin r,
      ∑ B : Fin t → Fin n, adaptiveBatchProb 2 X S B • (e_hat l B - e_bar l) = 0 := fun l ↦ by
    have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    have hdiff : ∀ B : Fin t → Fin n,
        e_hat l B - e_bar l = (t : ℝ)⁻¹ • ∑ s : Fin t, (ξ l (B s) - e_bar l) := fun B ↦ by
      dsimp [e_hat]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ ht',
        one_smul]
    simp_rw [hdiff, smul_comm _ (t : ℝ)⁻¹, ← Finset.smul_sum, adaptiveBatchProb_def]
    have hzero := iid_sum_sub_mean_eq_zero t p hp_sum (ξ l)
    dsimp only [p] at hzero; rw [hzero, smul_zero]
  have hv_hat_mean : ∀ j : Fin n,
      ∑ B : Fin t → Fin n, adaptiveBatchProb 2 X S B • (v_hat j B - v_bar j) = 0 := fun j ↦ by
    have hdiff : ∀ B : Fin t → Fin n, adaptiveBatchProb 2 X S B • (v_hat j B - v_bar j) =
        ∑ l : Fin r, (θ l * ⟪v j, e l⟫) •
          (adaptiveBatchProb 2 X S B • (e_hat l B - e_bar l)) := fun B ↦ by
      dsimp [v_hat, v_bar]; rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [← smul_sub, smul_comm]
    simp_rw [hdiff]; rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum, he_hat_mean, smul_zero, Finset.sum_const_zero]
  have hexpect_decomp :
      ∑ B : Fin t → Fin n, adaptiveBatchProb 2 X S B * (∑ j ∈ I, ‖u j - v_hat j B‖ ^ 2) =
        (∑ j ∈ I, ‖u j - v_bar j‖ ^ 2) +
          ∑ B : Fin t → Fin n,
            adaptiveBatchProb 2 X S B * (∑ j ∈ I, ‖v_hat j B - v_bar j‖ ^ 2) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; conv_rhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpt : ∀ B : Fin t → Fin n, adaptiveBatchProb 2 X S B * ‖u j - v_hat j B‖ ^ 2 =
        adaptiveBatchProb 2 X S B * ‖u j - v_bar j‖ ^ 2 -
          2 * ⟪u j - v_bar j, adaptiveBatchProb 2 X S B • (v_hat j B - v_bar j)⟫ +
          adaptiveBatchProb 2 X S B * ‖v_hat j B - v_bar j‖ ^ 2 := fun B ↦ by
      have hsub : u j - v_hat j B = (u j - v_bar j) - (v_hat j B - v_bar j) := by abel
      rw [hsub, norm_sub_sq_real, real_inner_smul_right]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_adaptiveBatchProb 2 X S hn, one_mul, ← Finset.mul_sum, ← inner_sum, hv_hat_mean j,
      inner_zero_right, mul_zero, sub_zero]
  have hbias_le : ∑ j ∈ I, ‖u j - v_bar j‖ ^ 2 ≤ E' + ∑ l : Fin r, (1 - θ l) ^ 2 * lam l := by
    let a_vec : Fin n → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ (u j - v j) - ∑ l : Fin r, ⟪v j, e l⟫ • (θ l • z l)
    let b_vec : Fin n → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ ∑ l : Fin r, ⟪v j, e l⟫ • ((1 - θ l) • e l)
    have hab_eq : ∀ j ∈ I, u j - v_bar j = a_vec j + b_vec j := fun j hj ↦ by
      have hv_bar_rw : v_bar j = ∑ l : Fin r, (θ l * ⟪v j, e l⟫) • (e l + z l) :=
        Finset.sum_congr rfl fun l _ ↦ by
          by_cases hl : lam l = 0
          · simp [hlam_zero_imp l j hj hl]
          · rw [he_bar_decomp l hl]
      have hsum_split : v j - v_bar j = (∑ l : Fin r, ⟪v j, e l⟫ • ((1 - θ l) • e l)) -
          ∑ l : Fin r, ⟪v j, e l⟫ • (θ l • z l) := by
        conv_lhs => arg 1; rw [hv_decomp j]
        rw [hv_bar_rw, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [smul_add, smul_smul, smul_smul, mul_sub, mul_one, mul_comm ⟪v j, e l⟫ (θ l), sub_smul]
        abel
      have hsplit : u j - v_bar j = (u j - v j) + (v j - v_bar j) := by abel
      dsimp [a_vec, b_vec]; rw [hsplit, hsum_split]; abel
    have hb_mem : ∀ j : Fin n, b_vec j ∈ W := fun j ↦
      Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (he_mem l))
    have hab_ortho : ∀ j : Fin n, ⟪a_vec j, b_vec j⟫ = 0 := fun j ↦ by
      dsimp [a_vec]; rw [inner_sub_left, huv_ortho j (hb_mem j), zero_sub, neg_eq_zero, sum_inner]
      exact Finset.sum_eq_zero fun l _ ↦ by
        rw [real_inner_smul_left, real_inner_smul_left, hz_ortho l (hb_mem j), mul_zero, mul_zero]
    have hpyth_sum : ∑ j ∈ I, ‖u j - v_bar j‖ ^ 2 =
        (∑ j ∈ I, ‖a_vec j‖ ^ 2) + ∑ j ∈ I, ‖b_vec j‖ ^ 2 := by
      have hpt : ∀ j ∈ I, ‖u j - v_bar j‖ ^ 2 = ‖a_vec j‖ ^ 2 + ‖b_vec j‖ ^ 2 := fun j hj ↦ by
        rw [hab_eq j hj, sq, sq, sq]
        exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hab_ortho j)
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    have hb_sq : ∑ j ∈ I, ‖b_vec j‖ ^ 2 = ∑ l : Fin r, (1 - θ l) ^ 2 * lam l := by
      dsimp [b_vec]; rw [sum_norm_sq_sum_smul_of_ortho I v e lam hortho (fun l ↦ (1 - θ l) • e l)]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, he_norm l, mul_one, sq_abs, mul_comm]
    have ha_le : ∑ j ∈ I, ‖a_vec j‖ ^ 2 ≤ E' := by
      dsimp [a_vec]
      have hexp : ∑ j ∈ I, ‖(u j - v j) - ∑ l : Fin r, ⟪v j, e l⟫ • (θ l • z l)‖ ^ 2 =
          E' - 2 * (∑ j ∈ I, ⟪u j - v j, ∑ l : Fin r, ⟪v j, e l⟫ • (θ l • z l)⟫) +
            ∑ j ∈ I, ‖∑ l : Fin r, ⟪v j, e l⟫ • (θ l • z l)‖ ^ 2 := by
        rw [Finset.sum_congr rfl (fun j _ ↦ norm_sub_sq_real _ _), Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hquad : ∑ j ∈ I, ‖∑ l : Fin r, ⟪v j, e l⟫ • (θ l • z l)‖ ^ 2 =
          ∑ l : Fin r, (θ l) ^ 2 * lam l * ‖z l‖ ^ 2 :=
        (sum_norm_sq_sum_smul_of_ortho I v e lam hortho (fun l ↦ θ l • z l)).trans
          (Finset.sum_congr rfl fun l _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring)
      have hcross : ∑ j ∈ I, ⟪u j - v j, ∑ l : Fin r, ⟪v j, e l⟫ • (θ l • z l)⟫ =
          ∑ l : Fin r, θ l * lam l * ‖z l‖ ^ 2 := by
        simp_rw [inner_sum, real_inner_smul_right]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hl : lam l = 0
        · have hz0 : z l = 0 := by dsimp [z]; simp [hl]
          simp [hl, hz0]
        · have h1 : ∑ j ∈ I, ⟪v j, e l⟫ * (θ l * ⟪u j - v j, z l⟫) =
              θ l * ⟪∑ j ∈ I, ⟪v j, e l⟫ • (u j - v j), z l⟫ := by
            rw [sum_inner, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left]; ring
          have hlam_z : ∑ j ∈ I, ⟪v j, e l⟫ • (u j - v j) = lam l • z l := by
            dsimp [z]; rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hl]
          rw [h1, hlam_z, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
      have hcomb : E' - 2 * (∑ l : Fin r, θ l * lam l * ‖z l‖ ^ 2) +
            (∑ l : Fin r, (θ l) ^ 2 * lam l * ‖z l‖ ^ 2) =
          E' - ∑ l : Fin r, θ l * (2 - θ l) * lam l * ‖z l‖ ^ 2 := by
        rw [Finset.mul_sum, sub_add, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
      have hnonneg : 0 ≤ ∑ l : Fin r, θ l * (2 - θ l) * lam l * ‖z l‖ ^ 2 :=
        Finset.sum_nonneg fun l _ ↦ mul_nonneg (mul_nonneg
          (mul_nonneg (hθ_nonneg l) (by linarith [hθ_le_one l])) (hlam_nonneg l)) (sq_nonneg _)
      rw [hexp, hquad, hcross, hcomb]; linarith
    rw [hpyth_sum, hb_sq]; exact add_le_add ha_le le_rfl
  have hvar_le : ∑ B : Fin t → Fin n, adaptiveBatchProb 2 X S B *
        (∑ j ∈ I, ‖v_hat j B - v_bar j‖ ^ 2) ≤
      ∑ l : Fin r, ((θ l) ^ 2 / (t : ℝ)) * (E_S - lam l) := by
    have hpt : ∀ B : Fin t → Fin n, ∑ j ∈ I, ‖v_hat j B - v_bar j‖ ^ 2 =
        ∑ l : Fin r, ((θ l) ^ 2 * lam l) * ‖e_hat l B - e_bar l‖ ^ 2 := fun B ↦ by
      have hdiff : ∀ j ∈ I, v_hat j B - v_bar j =
          ∑ l : Fin r, ⟪v j, e l⟫ • (θ l • (e_hat l B - e_bar l)) := fun j _ ↦ by
        dsimp [v_hat, v_bar]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [← smul_sub, mul_comm (θ l), mul_smul]
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hdiff j hj],
        sum_norm_sq_sum_smul_of_ortho I v e lam hortho (fun l ↦ θ l • (e_hat l B - e_bar l))]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    simp_rw [hpt, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun l _ ↦ ?_
    have hswap : ∑ B : Fin t → Fin n,
          adaptiveBatchProb 2 X S B * (((θ l) ^ 2 * lam l) * ‖e_hat l B - e_bar l‖ ^ 2) =
        ((θ l) ^ 2 * lam l) * ∑ B : Fin t → Fin n,
          (∏ r' : Fin t, p (B r')) * ‖e_hat l B - e_bar l‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun B _ ↦ by rw [adaptiveBatchProb_def]; dsimp [p]; ring
    rw [hswap]
    by_cases hl : lam l = 0
    · simp only [hl, mul_zero, zero_mul, sub_zero]; exact mul_nonneg (by positivity) herr_pos.le
    · have hpos : 0 < lam l := lt_of_le_of_ne (hlam_nonneg l) (Ne.symm hl)
      rw [iid_avg_norm_sq_sub_mean_eq ht p hp_sum (ξ l)]
      have hmom : lam l * ((∑ i : Fin n, p i * ‖ξ l i‖ ^ 2) - ‖e_bar l‖ ^ 2) ≤ E_S - lam l := by
        linarith [hξ_second_moment l, mul_le_mul_of_nonneg_left (he_bar_norm_sq l hl) hpos.le]
      have hrew : ((θ l) ^ 2 * lam l) * ((t : ℝ)⁻¹ *
            ((∑ i : Fin n, p i * ‖ξ l i‖ ^ 2) - ‖e_bar l‖ ^ 2)) =
          ((θ l) ^ 2 / (t : ℝ)) * (lam l * ((∑ i : Fin n, p i * ‖ξ l i‖ ^ 2) - ‖e_bar l‖ ^ 2)) := by
        rw [div_eq_mul_inv]; ring
      rw [hrew]; exact mul_le_mul_of_nonneg_left hmom (by positivity)
  refine ⟨E', lam, hE'_nonneg, hE'_le, hlam_nonneg, fun hI ↦ ?_, ?_⟩
  · rw [hE'_add_lam_eq, hI, hsum_u]
  · have hstep1 : adaptiveOneRoundExpect 2 X t S (inlierSubsetErrP 2 X I) ≤
        ∑ B : Fin t → Fin n, adaptiveBatchProb 2 X S B * (∑ j ∈ I, ‖u j - v_hat j B‖ ^ 2) := by
      rw [adaptiveOneRoundExpect_def]; refine Finset.sum_le_sum fun B _ ↦ mul_le_mul_of_nonneg_left
        ?_ (adaptiveBatchProb_nonneg 2 X S B)
      rw [inlierSubsetErrP_def, inlierErrP_def]
      exact Finset.sum_le_sum fun j _ ↦ hdist_le_v_hat j B
    refine (hstep1.trans_eq hexpect_decomp).trans ((add_le_add hbias_le hvar_le).trans_eq ?_)
    rw [add_assoc, ← Finset.sum_add_distrib]

/-! ### Standard Single-Round and Geometric-Sum Adaptive Sampling Bounds -/

/-- Single-round $\ell_2$ adaptive sampling bound over an inlier subset $I \subseteq [n]$:
sampling a batch $B$ of $t > 0$ i.i.d. points from the $\ell_2$ adaptive distribution with
respect to $S$ yields expected inlier squared error at most
$\mathrm{inlierErrP}(2, \mathcal{X}, I, V) + \frac{k}{t} \mathrm{err}_2(\mathcal{X}, S)$ for any
linear subspace $V$ of dimension at most $k$. -/
theorem adaptiveOneRoundExpect_inlierSubsetErrP_two_le {n d k t : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (ht : 0 < t)
    (I S : Finset (Fin n)) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hV : Module.finrank ℝ V ≤ k) :
    adaptiveOneRoundExpect 2 X t S (inlierSubsetErrP 2 X I) ≤
      inlierErrP 2 X I V + ((k : ℝ) / (t : ℝ)) * subsetErrP 2 X S := by
  by_cases herr : subsetErrP 2 X S = 0
  · have hzero : ∀ B : Fin t → Fin n, inlierSubsetErrP 2 X I (S ∪ batchSet B) = 0 := fun B ↦
      le_antisymm ((inlierSubsetErrP_anti (by norm_num) X I Finset.subset_union_left).trans
        ((inlierSubsetErrP_le_subsetErrP 2 X I S).trans_eq herr))
        (inlierSubsetErrP_nonneg 2 X I (S ∪ batchSet B))
    rw [adaptiveOneRoundExpect_def]
    simp only [hzero, mul_zero, Finset.sum_const_zero, herr, add_zero]
    exact inlierErrP_nonneg 2 X I V
  · have herr_pos : 0 < subsetErrP 2 X S :=
      lt_of_le_of_ne (subsetErrP_nonneg 2 X S) (Ne.symm herr)
    obtain ⟨E', lam, -, hE'_le, hlam_nonneg, -, hbound⟩ :=
      adaptiveOneRound_shrunk_core X ht I S herr_pos V (fun _ ↦ 1)
        (fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩)
    let r := Module.finrank ℝ (Submodule.map (subsetSpan X S)ᗮ.starProjection.toLinearMap V)
    have hr_le : r ≤ k :=
      (Submodule.finrank_map_le (subsetSpan X S)ᗮ.starProjection.toLinearMap V).trans hV
    have hsum_le : ∑ l : Fin r,
          ((1 - (1 : ℝ)) ^ 2 * lam l + ((1 : ℝ) ^ 2 / (t : ℝ)) * (subsetErrP 2 X S - lam l)) ≤
        ((k : ℝ) / (t : ℝ)) * subsetErrP 2 X S := by
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 / (t : ℝ)) * subsetErrP 2 X S) fun l _ ↦ ?_).trans
        ?_
      · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
          zero_add, one_pow]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (hlam_nonneg l)) (by positivity)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          show (r : ℝ) * (1 / (t : ℝ) * subsetErrP 2 X S) = ((r : ℝ) / (t : ℝ)) * subsetErrP 2 X S
            by ring]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hr_le) (by positivity)) herr_pos.le
    exact hbound.trans (add_le_add hE'_le hsum_le)

/-- Single-round $\ell_2$ adaptive sampling bound over the full dataset:
sampling a batch $B$ of $t > 0$ i.i.d. points from the $\ell_2$ adaptive distribution with
respect to $S$ yields expected squared error at most
$\mathrm{err}_2(\mathcal{X}, V) + \frac{k}{t} \mathrm{err}_2(\mathcal{X}, S)$ for any linear
subspace $V$ of dimension at most $k$. -/
theorem adaptiveOneRoundExpect_subsetErrP_two_le {n d k t : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (ht : 0 < t)
    (S : Finset (Fin n)) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hV : Module.finrank ℝ V ≤ k) :
    adaptiveOneRoundExpect 2 X t S (subsetErrP 2 X) ≤
      errP 2 X V + ((k : ℝ) / (t : ℝ)) * subsetErrP 2 X S := by
  have huniv : inlierSubsetErrP 2 X Finset.univ = subsetErrP 2 X :=
    funext (inlierSubsetErrP_univ 2 X)
  simpa [huniv, inlierErrP_univ] using
    adaptiveOneRoundExpect_inlierSubsetErrP_two_le X ht Finset.univ S V hV

/-- Right-step composition identity for multi-round adaptive expectation: $(m + 1)$ rounds of
adaptive sampling expectation equal $m$ rounds applied to the single-round expectation functional
`fun S ↦ adaptiveOneRoundExpect p X t S f`. -/
theorem adaptiveMultiRoundExpect_succ_right {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (t m : ℕ) (S₀ : Finset (Fin n))
    (f : Finset (Fin n) → ℝ) :
    adaptiveMultiRoundExpect p X t (m + 1) S₀ f =
      adaptiveMultiRoundExpect p X t m S₀ (fun S ↦ adaptiveOneRoundExpect p X t S f) := by
  induction m generalizing S₀ with
  | zero =>
    rw [Nat.zero_add, adaptiveMultiRoundExpect_succ, adaptiveMultiRoundExpect_zero,
      adaptiveOneRoundExpect_def, adaptiveOneRoundExpect_def]
    exact Finset.sum_congr rfl fun B _ ↦ by rw [adaptiveMultiRoundExpect_zero]
  | succ m ih =>
    rw [adaptiveMultiRoundExpect_succ, adaptiveMultiRoundExpect_succ,
      adaptiveOneRoundExpect_def, adaptiveOneRoundExpect_def]
    exact Finset.sum_congr rfl fun B _ ↦ by rw [ih (S₀ ∪ batchSet B)]

private lemma adaptiveMultiRoundExpect_add_const_mul {n d : ℕ} (p : ℝ) (hn : 0 < n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (t m : ℕ) (S₀ : Finset (Fin n))
    (c a : ℝ) (f : Finset (Fin n) → ℝ) :
    adaptiveMultiRoundExpect p X t m S₀ (fun S ↦ c + a * f S) =
      c + a * adaptiveMultiRoundExpect p X t m S₀ f := by
  rw [adaptiveMultiRoundExpect_eq_sum_trajectory, adaptiveMultiRoundExpect_eq_sum_trajectory]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_adaptiveTrajectoryProb p X t S₀ hn, one_mul, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun B _ ↦ by ring

private lemma adaptiveMultiRoundExpect_eq_zero_of_eq_zero {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (t l : ℕ) (S : Finset (Fin n))
    {f : Finset (Fin n) → ℝ} (hf : ∀ T, f T = 0) :
    adaptiveMultiRoundExpect p X t l S f = 0 := by
  induction l generalizing S with
  | zero => rw [adaptiveMultiRoundExpect_zero]; exact hf S
  | succ l ih => rw [adaptiveMultiRoundExpect_succ, adaptiveOneRoundExpect_def]; simp [ih]

/-- Geometric-sum $l$-round $\ell_2$ adaptive sampling bound: after $l$ rounds of adaptive
sampling adding $t > 0$ i.i.d. points per round starting from $S_0$, the expected $\ell_2$ subset
error is at most $(\sum_{j=0}^{l-1} (k/t)^j) \mathrm{err}_2(\mathcal{X}, V) +
(k/t)^l \mathrm{err}_2(\mathcal{X}, S_0)$ for any linear subspace $V$ of dimension at most $k$. -/
theorem prop_adaptive_iterations_geom {n d k t l : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (ht : 0 < t)
    (S₀ : Finset (Fin n)) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hV : Module.finrank ℝ V ≤ k) :
    adaptiveMultiRoundExpect 2 X t l S₀ (subsetErrP 2 X) ≤
      (∑ j ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ j) * errP 2 X V +
        ((k : ℝ) / (t : ℝ)) ^ l * subsetErrP 2 X S₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [adaptiveMultiRoundExpect_eq_zero_of_eq_zero 2 X t l S₀
      (fun T ↦ by simp [subsetErrP_def, errP_def])]; simp [subsetErrP_def, errP_def]
  · let q : ℝ := (k : ℝ) / (t : ℝ)
    have hq0 : 0 ≤ q := by positivity
    induction l with
    | zero => simp
    | succ l ih =>
      rw [adaptiveMultiRoundExpect_succ_right]
      have h1 := (adaptiveMultiRoundExpect_mono 2 X t l S₀ fun S ↦
        adaptiveOneRoundExpect_subsetErrP_two_le X ht S V hV).trans_eq
        (adaptiveMultiRoundExpect_add_const_mul 2 hn X t l S₀ (errP 2 X V) q (subsetErrP 2 X))
      refine (h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hq0))).trans_eq ?_
      dsimp only [q]
      simp_rw [Finset.sum_range_succ', pow_zero, pow_succ', ← Finset.mul_sum]; ring

/-! ### Wiener-Shrinkage Single-Round Bound and Unconditional Multi-Round Guarantees -/

private lemma wiener_pointwise_bound {t_r lam_l E_S : ℝ}
    (ht : 1 ≤ t_r) (hlam : 0 ≤ lam_l) (hES : 0 < E_S) :
    let D := (t_r - 1) * lam_l + E_S
    let θ := (t_r * lam_l) / D
    (1 - θ) ^ 2 * lam_l + (θ ^ 2 / t_r) * (E_S - lam_l) ≤ (lam_l * E_S) / D := by
  intro D θ
  have ht0 : (0 : ℝ) < t_r := by linarith
  have hD_pos : 0 < D := by linarith [mul_nonneg (show 0 ≤ t_r - 1 by linarith) hlam]
  have hid : (1 - θ) ^ 2 * lam_l + (θ ^ 2 / t_r) * (E_S - lam_l) = (lam_l * (E_S - lam_l)) / D := by
    have ht_ne : t_r ≠ 0 := ht0.ne'; have hD_ne : D ≠ 0 := hD_pos.ne'
    dsimp only [θ]; field_simp; dsimp only [D]; ring
  rw [hid]; exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg lam_l]) hD_pos.le

private lemma wiener_concave_sum_bound {r k : ℕ} (hrk : r ≤ k) (hk1 : 1 ≤ k)
    {a E_S : ℝ} (ha : 0 ≤ a) (hES : 0 < E_S) (lam : Fin r → ℝ) (hlam : ∀ l : Fin r, 0 ≤ lam l) :
    let Δ := ∑ l : Fin r, lam l
    ∑ l : Fin r, (lam l * E_S) / (a * lam l + E_S) ≤
      ((k : ℝ) * Δ * E_S) / (a * Δ + (k : ℝ) * E_S) := by
  intro Δ
  have hΔ : 0 ≤ Δ := Finset.sum_nonneg fun l _ ↦ hlam l
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDk_pos : 0 < a * Δ + (k : ℝ) * E_S := by positivity
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  · have hr_cast_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
    have hr_ne : (r : ℝ) ≠ 0 := hr_cast_pos.ne'
    let μ : ℝ := Δ / (r : ℝ); let D_μ : ℝ := a * μ + E_S
    have hDμ_pos : 0 < D_μ := by linarith [mul_nonneg ha (div_nonneg hΔ hr_cast_pos.le)]
    have htan : ∀ l : Fin r, (lam l * E_S) / (a * lam l + E_S) ≤
        (μ * E_S) / D_μ + (E_S ^ 2 / D_μ ^ 2) * (lam l - μ) := fun l ↦ by
      let D_l : ℝ := a * lam l + E_S
      have hDl_pos : 0 < D_l := by linarith [mul_nonneg ha (hlam l)]
      have hid : ((μ * E_S) / D_μ + (E_S ^ 2 / D_μ ^ 2) * (lam l - μ)) - (lam l * E_S) / D_l =
          (a * E_S ^ 2 * (lam l - μ) ^ 2) / (D_μ ^ 2 * D_l) := by
        have h1 : D_μ ≠ 0 := hDμ_pos.ne'; have h2 : D_l ≠ 0 := hDl_pos.ne'
        field_simp; dsimp only [D_μ, D_l]; ring
      dsimp only [D_l] at hid ⊢; rw [← sub_nonneg, hid]; positivity
    have hsum_zero : ∑ l : Fin r, (lam l - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; dsimp only [μ, Δ]; rw [mul_div_cancel₀ _ hr_ne, sub_self]
    have hDr_pos : 0 < a * Δ + (r : ℝ) * E_S := by positivity
    have hstep1 : ∑ l : Fin r, (lam l * E_S) / (a * lam l + E_S) ≤
        ((r : ℝ) * Δ * E_S) / (a * Δ + (r : ℝ) * E_S) := by
      refine (Finset.sum_le_sum fun l _ ↦ htan l).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_zero, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : D_μ ≠ 0 := hDμ_pos.ne'; have h2 : a * Δ + (r : ℝ) * E_S ≠ 0 := hDr_pos.ne'
      dsimp only [D_μ, μ] at h1 ⊢; field_simp
    refine hstep1.trans ?_
    have hrk_cast : (0 : ℝ) ≤ (k : ℝ) - (r : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hrk)
    have hid : ((k : ℝ) * Δ * E_S) / (a * Δ + (k : ℝ) * E_S) -
          ((r : ℝ) * Δ * E_S) / (a * Δ + (r : ℝ) * E_S) =
        (((k : ℝ) - (r : ℝ)) * a * Δ ^ 2 * E_S) /
          ((a * Δ + (k : ℝ) * E_S) * (a * Δ + (r : ℝ) * E_S)) := by
      have h1 : a * Δ + (k : ℝ) * E_S ≠ 0 := hDk_pos.ne'
      have h2 : a * Δ + (r : ℝ) * E_S ≠ 0 := hDr_pos.ne'
      field_simp; ring
    rw [← sub_nonneg, hid]; positivity

private lemma wiener_rational_poly_bound {k t : ℕ} (hk1 : 1 ≤ k) (hkt : k < t)
    {E' Δ : ℝ} (hE' : 0 ≤ E') (hΔ : 0 ≤ Δ) (hES : 0 < E' + Δ) :
    E' + ((k : ℝ) * Δ * (E' + Δ)) / (((t : ℝ) - 1) * Δ + (k : ℝ) * (E' + Δ)) ≤
      (1 - (k : ℝ) / (t : ℝ)) * (1 + 2 * (k : ℝ) / (t : ℝ)) * E' +
        ((k : ℝ) / (t : ℝ)) * (E' + Δ) := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, k = 1 + b := ⟨k - 1, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, t = 2 + b + a := ⟨t - (2 + b), by omega⟩
  let A : ℝ := (a : ℝ); let B : ℝ := (b : ℝ)
  have hA : 0 ≤ A := Nat.cast_nonneg a; have hB : 0 ≤ B := Nat.cast_nonneg b
  have hk_cast : ((1 + b : ℕ) : ℝ) = 1 + B := by simp [B]
  have ht_cast : ((2 + b + a : ℕ) : ℝ) = 2 + B + A := by push_cast; rfl
  rw [hk_cast, ht_cast]
  let T : ℝ := 2 + B + A; let K : ℝ := 1 + B; let D : ℝ := (T - 1) * Δ + K * (E' + Δ)
  have hT_pos : 0 < T := by positivity
  have hD_pos : 0 < D := by
    dsimp [D]; linarith [mul_nonneg (show 0 ≤ T - 1 by dsimp [T]; linarith) hΔ,
      show 0 < K * (E' + Δ) by positivity]
  have hid : ((1 - K / T) * (1 + 2 * K / T) * E' + (K / T) * (E' + Δ)) -
        (E' + (K * Δ * (E' + Δ)) / D) =
      (2 * (1 + B) ^ 2 * (1 + A) * E' ^ 2 +
        (1 + B) * (2 + 3 * B + 3 * A + 3 * A * B + A ^ 2) * E' * Δ +
        (1 + B) * (2 + B + A) * B * Δ ^ 2) / (T ^ 2 * D) := by
    have hT : T ≠ 0 := hT_pos.ne'; have hD : D ≠ 0 := hD_pos.ne'
    field_simp; dsimp only [T, K, D]; ring
  rw [← sub_nonneg, hid]; positivity

/-- Sharpened single-round $\ell_2$ adaptive sampling bound via spectral Wiener shrinkage:
for $1 \le k < t$, sampling a batch $B$ of $t$ i.i.d. points from the $\ell_2$ adaptive
distribution with respect to $S$ yields expected squared error at most
$(1 - \frac{k}{t})(1 + \frac{2k}{t}) \mathrm{err}_2(\mathcal{X}, V) +
\frac{k}{t} \mathrm{err}_2(\mathcal{X}, S)$ for any linear subspace $V$ of dimension at most $k$. -/
theorem adaptiveOneRoundExpect_subsetErrP_two_wiener_le {n d k t : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hk1 : 1 ≤ k) (hkt : k < t)
    (S : Finset (Fin n)) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hV : Module.finrank ℝ V ≤ k) :
    adaptiveOneRoundExpect 2 X t S (subsetErrP 2 X) ≤
      (1 - (k : ℝ) / (t : ℝ)) * (1 + 2 * (k : ℝ) / (t : ℝ)) * errP 2 X V +
        ((k : ℝ) / (t : ℝ)) * subsetErrP 2 X S := by
  have ht : 0 < t := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 2 ≤ t by omega)
  have h1_sub_pos : 0 < 1 - (k : ℝ) / (t : ℝ) := by
    linarith [(div_lt_one ht_pos).mpr (show (k : ℝ) < (t : ℝ) by exact_mod_cast hkt)]
  have hcoeff_nonneg : 0 ≤ (1 - (k : ℝ) / (t : ℝ)) * (1 + 2 * (k : ℝ) / (t : ℝ)) :=
    mul_nonneg h1_sub_pos.le (by positivity)
  by_cases herr : subsetErrP 2 X S = 0
  · have hzero : ∀ B : Fin t → Fin n, subsetErrP 2 X (S ∪ batchSet B) = 0 := fun B ↦
      le_antisymm ((subsetErrP_anti (by norm_num) X Finset.subset_union_left).trans_eq herr)
        (subsetErrP_nonneg 2 X (S ∪ batchSet B))
    rw [adaptiveOneRoundExpect_def]; simp only [hzero, mul_zero, Finset.sum_const_zero, herr,
      add_zero]; exact mul_nonneg hcoeff_nonneg (errP_nonneg 2 X V)
  · have herr_pos : 0 < subsetErrP 2 X S :=
      lt_of_le_of_ne (subsetErrP_nonneg 2 X S) (Ne.symm herr)
    let E_S : ℝ := subsetErrP 2 X S
    let φ : ℝ → ℝ := fun x ↦ ((t : ℝ) * x) / (((t : ℝ) - 1) * x + E_S)
    have hφ : ∀ x, 0 ≤ x → x ≤ E_S → 0 ≤ φ x ∧ φ x ≤ 1 := fun x hx0 hxle ↦ by
      have hden : 0 < ((t : ℝ) - 1) * x + E_S := by
        dsimp [E_S]; linarith [mul_nonneg (show 0 ≤ (t : ℝ) - 1 by linarith) hx0, herr_pos]
      exact ⟨div_nonneg (mul_nonneg ht_pos.le hx0) hden.le, (div_le_one hden).mpr (by linarith)⟩
    obtain ⟨E', lam, hE'_nonneg, hE'_le, hlam_nonneg, hdecomp, hbound⟩ :=
      adaptiveOneRound_shrunk_core X ht Finset.univ S herr_pos V φ hφ
    rw [funext (inlierSubsetErrP_univ 2 X)] at hbound; rw [inlierErrP_univ] at hE'_le
    let r := Module.finrank ℝ (Submodule.map (subsetSpan X S)ᗮ.starProjection.toLinearMap V)
    have hr_le : r ≤ k :=
      (Submodule.finrank_map_le (subsetSpan X S)ᗮ.starProjection.toLinearMap V).trans hV
    let Δ : ℝ := ∑ l : Fin r, lam l
    have hΔ_nonneg : 0 ≤ Δ := Finset.sum_nonneg fun l _ ↦ hlam_nonneg l
    have hES_eq : E_S = E' + Δ := (hdecomp rfl).symm
    have hsum_θ : ∑ l : Fin r,
          ((1 - φ (lam l)) ^ 2 * lam l + ((φ (lam l)) ^ 2 / (t : ℝ)) * (E_S - lam l)) ≤
        ((k : ℝ) * Δ * E_S) / (((t : ℝ) - 1) * Δ + (k : ℝ) * E_S) :=
      (Finset.sum_le_sum fun l _ ↦
        wiener_pointwise_bound (by linarith) (hlam_nonneg l) herr_pos).trans
        (wiener_concave_sum_bound hr_le hk1 (a := (t : ℝ) - 1) (by linarith) herr_pos
          lam hlam_nonneg)
    have hpoly : E' + ((k : ℝ) * Δ * E_S) / (((t : ℝ) - 1) * Δ + (k : ℝ) * E_S) ≤
        (1 - (k : ℝ) / (t : ℝ)) * (1 + 2 * (k : ℝ) / (t : ℝ)) * E' +
          ((k : ℝ) / (t : ℝ)) * E_S := by
      rw [hES_eq]; exact wiener_rational_poly_bound hk1 hkt hE'_nonneg hΔ_nonneg (hES_eq ▸ herr_pos)
    exact hbound.trans <| (add_le_add le_rfl hsum_θ).trans <| hpoly.trans <|
      add_le_add (mul_le_mul_of_nonneg_left hE'_le hcoeff_nonneg) le_rfl

/-- Unconditional $l$-round $\ell_2$ adaptive sampling bound: after $l$ iterations of adaptive
sampling adding $t > 0$ i.i.d. points per iteration starting from $S_0$, the expected $\ell_2$
subset error is at most $(1 + \frac{2k}{t}) \mathrm{err}_2(\mathcal{X}, V) + (\frac{k}{t})^l
\mathrm{err}_2(\mathcal{X}, S_0)$ for any linear subspace $V$ of dimension at most $k$. -/
theorem prop_adaptive_iterations {n d k t l : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (ht : 0 < t)
    (S₀ : Finset (Fin n)) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hV : Module.finrank ℝ V ≤ k) :
    adaptiveMultiRoundExpect 2 X t l S₀ (subsetErrP 2 X) ≤
      (1 + 2 * (k : ℝ) / (t : ℝ)) * errP 2 X V +
        ((k : ℝ) / (t : ℝ)) ^ l * subsetErrP 2 X S₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [adaptiveMultiRoundExpect_eq_zero_of_eq_zero 2 X t l S₀
      (fun T ↦ by simp [subsetErrP_def, errP_def])]; simp [subsetErrP_def, errP_def]
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hV0 : V = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hV)
      have h1 := adaptiveMultiRoundExpect_subsetErrP_le hn (by norm_num : (0 : ℝ) ≤ 2) X t l S₀
      have h2 : subsetErrP 2 X S₀ ≤ errP 2 X V := by
        rw [subsetErrP_def, hV0]; exact errP_anti (by norm_num) X bot_le
      have hnonneg : 0 ≤ (((0 : ℕ) : ℝ) / (t : ℝ)) ^ l * subsetErrP 2 X S₀ :=
        mul_nonneg (by positivity) (subsetErrP_nonneg 2 X S₀)
      exact (h1.trans h2).trans (by simpa using hnonneg)
    · by_cases htk : t ≤ k
      · have hq1 : 1 ≤ (k : ℝ) / (t : ℝ) :=
          (one_le_div (Nat.cast_pos.mpr ht)).mpr (Nat.cast_le.mpr htk)
        have h1 := adaptiveMultiRoundExpect_subsetErrP_le hn (by norm_num : (0 : ℝ) ≤ 2) X t l S₀
        have h2 : subsetErrP 2 X S₀ ≤ ((k : ℝ) / (t : ℝ)) ^ l * subsetErrP 2 X S₀ := by
          simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hq1) (subsetErrP_nonneg 2 X S₀)
        linarith [mul_nonneg (show 0 ≤ 1 + 2 * (k : ℝ) / (t : ℝ) by positivity)
          (errP_nonneg 2 X V)]
      · have hk1 : 1 ≤ k := hk_pos; have hkt : k < t := Nat.lt_of_not_ge htk
        let C : ℝ := (1 + 2 * (k : ℝ) / (t : ℝ)) * errP 2 X V
        let q : ℝ := (k : ℝ) / (t : ℝ)
        have hq0 : 0 ≤ q := by positivity
        have hC0 : 0 ≤ C := mul_nonneg (by positivity) (errP_nonneg 2 X V)
        induction l with
        | zero => simp only [adaptiveMultiRoundExpect_zero, pow_zero, one_mul]; linarith
        | succ m ih =>
          rw [adaptiveMultiRoundExpect_succ_right]
          have hstep : ∀ S : Finset (Fin n), adaptiveOneRoundExpect 2 X t S (subsetErrP 2 X) ≤
              (1 - q) * C + q * subsetErrP 2 X S := fun S ↦ by
            simpa only [C, q, mul_assoc] using
              adaptiveOneRoundExpect_subsetErrP_two_wiener_le X hk1 hkt S V hV
          have h1 := (adaptiveMultiRoundExpect_mono 2 X t m S₀ hstep).trans_eq
            (adaptiveMultiRoundExpect_add_const_mul 2 hn X t m S₀ ((1 - q) * C) q (subsetErrP 2 X))
          refine (h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hq0))).trans_eq ?_
          dsimp only [C, q]; rw [pow_succ']; ring

/-- Unconditional $l$-round $\ell_2$ adaptive sampling bound against the optimal $k$-dimensional
subspace error: after $l$ iterations of adaptive sampling adding $t > 0$ i.i.d. points per
iteration starting from $S_0$, the expected $\ell_2$ subset error is at most
$(1 + \frac{2k}{t}) \mathrm{optSubspaceErrP}(2, \mathcal{X}, k) +
(\frac{k}{t})^l \mathrm{err}_2(\mathcal{X}, S_0)$. -/
theorem prop_adaptive_iterations_opt {n d k t l : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (ht : 0 < t) (S₀ : Finset (Fin n)) :
    adaptiveMultiRoundExpect 2 X t l S₀ (subsetErrP 2 X) ≤
      (1 + 2 * (k : ℝ) / (t : ℝ)) * optSubspaceErrP 2 X k +
        ((k : ℝ) / (t : ℝ)) ^ l * subsetErrP 2 X S₀ := by
  let A : ℝ := 1 + 2 * (k : ℝ) / (t : ℝ); let B : ℝ := ((k : ℝ) / (t : ℝ)) ^ l * subsetErrP 2 X S₀
  have hA_pos : 0 < A := by positivity
  have hle_inf : (adaptiveMultiRoundExpect 2 X t l S₀ (subsetErrP 2 X) - B) / A ≤
      optSubspaceErrP 2 X k := by
    rw [optSubspaceErrP_def]; refine le_csInf ⟨errP 2 X ⊥, ⊥, by simp, rfl⟩ ?_
    rintro _ ⟨V, hV, rfl⟩; rw [div_le_iff₀ hA_pos]
    have h := prop_adaptive_iterations (l := l) X ht S₀ V hV
    dsimp only [A, B]; linarith
  rw [div_le_iff₀ hA_pos] at hle_inf; dsimp only [A, B] at hle_inf; linarith

/-! ### Multi-Round Inlier Adaptive Sampling Bound -/

/-- Unconditional multi-round $\ell_2$ adaptive sampling bound over an inlier subset
$I \subseteq [n]$: for $t > 0$ and $l \ge 1$, after $l$ rounds of adaptive sampling starting from
$S_0$, the expected inlier $\ell_2$ subset error is at most
$\mathrm{inlierErrP}(2, \mathcal{X}, I, V) + \frac{k}{t}(1 + \frac{2k}{t})
\mathrm{err}_2(\mathcal{X}, V) + (\frac{k}{t})^l \mathrm{err}_2(\mathcal{X}, S_0)$ for any linear
subspace $V$ of dimension at most $k$. -/
theorem adaptiveMultiRoundExpect_inlierSubsetErrP_two_le {n d k t l : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (ht : 0 < t) (hl : 1 ≤ l)
    (I S₀ : Finset (Fin n)) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hV : Module.finrank ℝ V ≤ k) :
    adaptiveMultiRoundExpect 2 X t l S₀ (inlierSubsetErrP 2 X I) ≤
      inlierErrP 2 X I V +
        ((k : ℝ) / (t : ℝ)) * (1 + 2 * (k : ℝ) / (t : ℝ)) * errP 2 X V +
        ((k : ℝ) / (t : ℝ)) ^ l * subsetErrP 2 X S₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [adaptiveMultiRoundExpect_eq_zero_of_eq_zero 2 X t l S₀
      (fun T ↦ by simp [inlierSubsetErrP_def, inlierErrP_def, Subsingleton.elim I ∅])]
    simp [inlierErrP_def, subsetErrP_def, errP_def, Subsingleton.elim I ∅]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
    let q : ℝ := (k : ℝ) / (t : ℝ)
    have hq0 : 0 ≤ q := by positivity
    rw [adaptiveMultiRoundExpect_succ_right]
    have h1 := (adaptiveMultiRoundExpect_mono 2 X t m S₀ fun S ↦
      adaptiveOneRoundExpect_inlierSubsetErrP_two_le X ht I S V hV).trans_eq
      (adaptiveMultiRoundExpect_add_const_mul 2 hn X t m S₀ (inlierErrP 2 X I V) q (subsetErrP 2 X))
    refine (h1.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (prop_adaptive_iterations X ht S₀ V hV) hq0))).trans_eq ?_
    dsimp only [q]; rw [pow_succ']; ring

end Papers.arxiv_2103_11107
