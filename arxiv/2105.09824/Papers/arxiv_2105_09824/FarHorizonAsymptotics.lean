module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Ashwin Renganathan, Jeffrey Larson,
   Stefan M. Wild, "Lookahead Acquisition Functions for Finite-Horizon Time-Dependent Bayesian
   Optimization and Application to Quantum Optimal Control", arXiv:2105.09824 (v1),
   https://arxiv.org/abs/2105.09824. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09824.TheoreticalProperties

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Far-Horizon Asymptotics and Non-Vacuity Witness

Formalization of asymptotic Proposition 4.4 (``), Remark 4.5
(``, ``), and the joint intended-domain non-vacuity
witness from Renganathan, Larson, and Wild (`arXiv:2105.09824v1`) on canonical `PaperLib`
Gaussian process and Bayesian optimization carriers under standard Lean axioms:

* **Proposition 4.4 (`cocompact ℝ`, $|t_{n+1}| \to \infty$)**: `tendsto_twoStepLookaheadAcq_*`,
  `tendsto_acq2LEY_*`, `tendsto_acq2LEI_*`, `tendsto_acq2LUCB_*`, `tendsto_acq2LPI_*`.
* **Remark 4.5 (`atTop`, $T \to +\infty$)**: posterior limits, lookahead limits, and
  `isMaxOn_const_acquisition`.
* **Intended-domain witness**: `exists_intended_domain_lookahead_gp_witness`.
-/

public section

namespace Papers.arxiv_2105_09824

open Filter MeasureTheory Matrix PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped Topology Real Matrix Matrix.Norms.Operator

/-! ### 1. Asymptotic Proposition 4.4 (`cocompact ℝ`) and Remark 4.5 (`atTop`) -/

section FarHorizonAsymptotics

private lemma productSEKernel_self {E : Type*} [SeminormedAddCommGroup E] (θx θt : ℝ)
    (p : E × ℝ) : productSEKernel θx θt p p = 1 := anisoSquaredExpKernel_self 1 θx θt p

private lemma abs_productSEKernel_le_one {E : Type*} [Norm E] [Sub E] (θx θt : ℝ) (p q : E × ℝ) :
    |productSEKernel θx θt p q| ≤ 1 :=
  (abs_of_pos (anisoSquaredExpKernel_pos zero_lt_one θx θt p q)).trans_le
    (anisoSquaredExpKernel_le zero_le_one θx θt p q)

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  have : gaussianPDFReal 0 1 =
      fun γ : ℝ ↦ (√(2 * π * (1 : ℝ)))⁻¹ * Real.exp (-(γ - 0) ^ 2 / (2 * (1 : ℝ))) := by
    ext γ; simp [gaussianPDFReal_def]
  rw [this]; fun_prop

private lemma abs_sSup_image_sub_le {α : Type*} {X : Set α} {f g : α → ℝ} {ε : ℝ}
    (hX : X.Nonempty) (hf : BddAbove (f '' X)) (hg : BddAbove (g '' X))
    (hfg : ∀ x ∈ X, |f x - g x| ≤ ε) : |sSup (f '' X) - sSup (g '' X)| ≤ ε := by
  have hle : ∀ {f₁ f₂ : α → ℝ}, BddAbove (f₂ '' X) → (∀ x ∈ X, f₁ x - f₂ x ≤ ε) →
      sSup (f₁ '' X) - sSup (f₂ '' X) ≤ ε := fun {f₁ f₂} h2 hd ↦ by
    linarith [csSup_le (a := sSup (f₂ '' X) + ε) (hX.image f₁) fun _ ⟨x, hx, h⟩ ↦ by
      rw [← h]; linarith [le_csSup h2 ⟨x, hx, rfl⟩, hd x hx]]
  exact abs_le.mpr
    ⟨by linarith [hle (f₁ := g) hf fun x hx ↦ by linarith [(abs_le.mp (hfg x hx)).1]],
     hle hg fun x hx ↦ (abs_le.mp (hfg x hx)).2⟩

private lemma gpPosteriorMean₀_append_affine {E τ : Type*} {n : ℕ}
    (k : (E × τ) → (E × τ) → ℝ) (z : Fin n → E × τ) (y : Fin n → ℝ)
    (σNoise : ℝ) (pNew pT : E × τ) (μ σ γ : ℝ) :
    gpPosteriorMean₀ k (appendObsPoint z pNew) (appendObsVal y (μ + σ * γ)) σNoise pT =
      gpPosteriorMean₀ k (appendObsPoint z pNew) (appendObsVal y μ) σNoise pT +
        (gpCrossCov k (appendObsPoint z pNew) pT ⬝ᵥ
          ((nuggetMatrix (gpGramMatrix k (appendObsPoint z pNew)) (σNoise ^ 2))⁻¹ *ᵥ
            Pi.single (Fin.last n) σ)) * γ := by
  have hvec : appendObsVal y (μ + σ * γ) = appendObsVal y μ + γ • Pi.single (Fin.last n) σ := by
    ext i; exact Fin.lastCases (by simp [Pi.single_eq_same, mul_comm]) (fun _ ↦ by simp) i
  rw [gpPosteriorMean₀_def, gpPosteriorMean₀_def, hvec, mulVec_add, mulVec_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul, mul_comm γ]

private lemma abs_dotProduct_bounded_le {m : ℕ} {C : ℝ} {u v : Fin m → ℝ}
    (hu : ∀ i, |u i| ≤ C) : |u ⬝ᵥ v| ≤ C * ∑ i : Fin m, |v i| :=
  (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _)).trans_eq
      (Finset.mul_sum _ _ _).symm

private def blockDiagAppend {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases d (fun _ ↦ 0) j)
    (fun i' ↦ Fin.lastCases 0 (fun j' ↦ A i' j') j) i

private lemma blockDiagAppend_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (d₁ d₂ : ℝ) :
    blockDiagAppend A d₁ * blockDiagAppend B d₂ = blockDiagAppend (A * B) (d₁ * d₂) := by
  ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [blockDiagAppend, Matrix.mul_apply, Fin.sum_univ_castSucc]

private lemma blockDiagAppend_one {n : ℕ} :
    blockDiagAppend (1 : Matrix (Fin n) (Fin n) ℝ) 1 = 1 := by
  ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [blockDiagAppend, Matrix.one_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

private lemma blockDiagAppend_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : ℝ)
    (v : Fin n → ℝ) (c : ℝ) :
    blockDiagAppend A d *ᵥ appendObsVal v c = appendObsVal (A *ᵥ v) (d * c) := by
  ext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
    simp [blockDiagAppend, mulVec, dotProduct, Fin.sum_univ_castSucc]

private lemma inv_blockDiagAppend {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {d : ℝ}
    (hA : IsUnit A.det) (hd : d ≠ 0) : (blockDiagAppend A d)⁻¹ = blockDiagAppend A⁻¹ d⁻¹ :=
  Matrix.inv_eq_left_inv <| by
    rw [blockDiagAppend_mul, nonsing_inv_mul _ hA, inv_mul_cancel₀ hd, blockDiagAppend_one]

private lemma isUnit_blockDiagAppend {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {d : ℝ}
    (hA : IsUnit A.det) (hd : d ≠ 0) : IsUnit (blockDiagAppend A d) :=
  isUnit_iff_exists.mpr ⟨blockDiagAppend A⁻¹ d⁻¹,
    by rw [blockDiagAppend_mul, mul_nonsing_inv _ hA, mul_inv_cancel₀ hd, blockDiagAppend_one],
    by rw [blockDiagAppend_mul, nonsing_inv_mul _ hA, inv_mul_cancel₀ hd, blockDiagAppend_one]⟩

private lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |√a - √b| ≤ √|a - b| := by
  have hsq : |√a - √b| ^ 2 ≤ |a - b| := by
    rw [sq_abs]; rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a,
        sub_nonneg.mpr (Real.sqrt_le_sqrt h)]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg b,
        sub_nonneg.mpr (Real.sqrt_le_sqrt h)]
  simpa only [Real.sqrt_sq (abs_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma tendsto_finset_sum_zero {ι : Type*} {l : Filter ℝ} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds (x := (0 : ℝ)) (f := l)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma gpPosteriorStd₀_eq_sqrt {E τ : Type*} {n : ℕ} (k : (E × τ) → (E × τ) → ℝ)
    (z : Fin n → E × τ) (σNoise : ℝ) (p : E × τ) :
    gpPosteriorStd₀ k z σNoise p = √(gpPosteriorVar₀ k z σNoise p) :=
  gpPosteriorStd_apply k z σNoise p

private lemma norm_appendObsVal_le {n : ℕ} (y : Fin n → ℝ) (yNew : ℝ) :
    ‖appendObsVal y yNew‖ ≤ ‖y‖ + |yNew| :=
  (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg y) (abs_nonneg yNew))).mpr <|
    Fin.lastCases (by simp only [appendObsVal_last, Real.norm_eq_abs]; linarith [norm_nonneg y])
      fun j ↦ by
        rw [appendObsVal_castSucc]; linarith [norm_le_pi_norm y j, abs_nonneg yNew]

private lemma abs_gpPosteriorMean₀_productSEKernel_le {E : Type*} [Norm E] [Sub E] {n : ℕ}
    (θx θt : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ) (σNoise : ℝ) (p : E × ℝ) :
    |gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise p| ≤
      ∑ i : Fin n,
        |((nuggetMatrix (gpGramMatrix (productSEKernel θx θt) z) (σNoise ^ 2))⁻¹ *ᵥ y) i| := by
  rw [gpPosteriorMean₀_def]
  simpa only [one_mul] using abs_dotProduct_bounded_le (C := 1)
    (u := gpCrossCov (productSEKernel θx θt) z p)
    (v := (nuggetMatrix (gpGramMatrix (productSEKernel θx θt) z) (σNoise ^ 2))⁻¹ *ᵥ y)
    fun i ↦ by rw [gpCrossCov_apply]; exact abs_productSEKernel_le_one θx θt (z i) p

private lemma gpPosteriorStd₀_productSEKernel_le_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (z : Fin n → E × ℝ) (σNoise : ℝ) (p : E × ℝ) :
    gpPosteriorStd₀ (productSEKernel θx θt) z σNoise p ≤ 1 := by
  rw [gpPosteriorStd₀_eq_sqrt]
  exact (Real.sqrt_le_sqrt ((gpPosteriorVar_le_prior
    (isCovarianceKernel_anisoSquaredExpKernel (V₁ := E) (V₂ := ℝ) zero_le_one hθx hθt)
    z σNoise p).trans_eq (productSEKernel_self θx θt p))).trans_eq Real.sqrt_one

private lemma abs_cdf_gaussianReal_sub_le (a b : ℝ) :
    |cdf (gaussianReal 0 1) a - cdf (gaussianReal 0 1) b| ≤ |a - b| := by
  have hbound : ∀ x ∈ (univ : Set ℝ), ‖gaussianPDFReal 0 1 x‖ ≤ 1 := fun x _ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x), gaussianPDFReal_def]
    have hinv : (√(2 * π * (1 : NNReal)))⁻¹ ≤ 1 :=
      (inv_le_one₀ (by positivity)).mpr <| Real.sqrt_one.symm.trans_le <| Real.sqrt_le_sqrt <| by
        simp only [NNReal.coe_one, mul_one]; linarith [Real.pi_gt_three]
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (1 : NNReal))) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    exact (mul_le_mul hinv hexp (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul 1)
  simpa only [Real.norm_eq_abs, one_mul] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).hasDerivWithinAt)
    hbound convex_univ (mem_univ b) (mem_univ a)

private lemma abs_myopicPI_sub_le {c M : ℝ} (hc : 0 < c) {μ₁ μ₂ σ₁ σ₂ ξ : ℝ}
    (hσ₁ : c ≤ σ₁) (hσ₂ : c ≤ σ₂) (hμ₂ : |μ₂| ≤ M) :
    |myopicPI μ₁ σ₁ ξ - myopicPI μ₂ σ₂ ξ| ≤
      (1 / c) * |μ₁ - μ₂| + ((M + |ξ|) / c ^ 2) * |σ₁ - σ₂| := by
  have hσ₁_pos : 0 < σ₁ := hc.trans_le hσ₁; have hσ₂_pos : 0 < σ₂ := hc.trans_le hσ₂
  rw [myopicPI_def, myopicPI_def]; refine (abs_cdf_gaussianReal_sub_le _ _).trans ?_
  rw [show (μ₁ - ξ) / σ₁ - (μ₂ - ξ) / σ₂ =
    (μ₁ - μ₂) / σ₁ + (μ₂ - ξ) * (σ₂ - σ₁) / (σ₁ * σ₂) by
      field_simp [hσ₁_pos.ne', hσ₂_pos.ne']; ring]
  have h1 : |(μ₁ - μ₂) / σ₁| ≤ (1 / c) * |μ₁ - μ₂| := by
    rw [abs_div, abs_of_pos hσ₁_pos, div_eq_mul_inv, one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hσ₁) (abs_nonneg _)
  have h2 : |(μ₂ - ξ) * (σ₂ - σ₁) / (σ₁ * σ₂)| ≤ ((M + |ξ|) / c ^ 2) * |σ₁ - σ₂| := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hσ₁_pos hσ₂_pos), abs_sub_comm σ₂ σ₁,
      mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right ((abs_sub μ₂ ξ).trans (by linarith)) (by positivity)).trans
        (div_le_div_of_nonneg_left (by linarith [abs_nonneg μ₂, abs_nonneg ξ]) (sq_pos_of_pos hc)
          (by rw [sq]; exact mul_le_mul hσ₁ hσ₂ hc.le hσ₁_pos.le))) (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma lipschitzWith_max_sub_zero (ξ : ℝ) :
    LipschitzWith 1 (fun yVal : ℝ ↦ max (yVal - ξ) 0) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    have haux : ∀ x y : ℝ, max (x - ξ) 0 - max (y - ξ) 0 ≤ |x - y| := fun x y ↦
      sub_le_iff_le_add.mpr <| max_le
        (by linarith [le_max_left (y - ξ) 0, le_abs_self (x - y)])
        (by linarith [le_max_right (y - ξ) 0, abs_nonneg (x - y)])
    exact abs_le.mpr ⟨by rw [abs_sub_comm]; linarith [haux b a], haux a b⟩

private lemma abs_dot_mulVec_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    {bA bu bv : ℝ} (hA : ‖A‖ ≤ bA) (hu : ‖u‖ ≤ bu) (hv : ‖v‖ ≤ bv) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ (m : ℝ) * bu * (bA * bv) := by
  have hdot : |u ⬝ᵥ (A *ᵥ v)| ≤ (m : ℝ) * ‖u‖ * ‖A *ᵥ v‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun _ ↦ ‖u‖ * ‖A *ᵥ v‖) fun i _ ↦ ?_).trans_eq ?_
    · rw [abs_mul]; exact mul_le_mul (norm_le_pi_norm u i)
        (norm_le_pi_norm (A *ᵥ v) i) (abs_nonneg _) (norm_nonneg _)
    · simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  exact hdot.trans <| mul_le_mul (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
    ((Matrix.linfty_opNorm_mulVec A v).trans
      (mul_le_mul hA hv (norm_nonneg _) ((norm_nonneg A).trans hA)))
    (norm_nonneg _) (by have := (norm_nonneg u).trans hu; positivity)

private lemma abs_integral_sSup_value_sub_lt
    {E : Type*} [Norm E] [Sub E] {n : ℕ} {θx θt σNoise : ℝ} {X : Set E} (hX : X.Nonempty)
    (T : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ) (pNew : E × ℝ) (μt σt : ℝ)
    {V : ℝ → ℝ → ℝ} {gLim : E → ℝ} {Cμ A B ε : ℝ} (hCμ : 0 ≤ Cμ)
    (hgLim : BddAbove (gLim '' X))
    (hV_mu : ∀ xT ∈ X, ∀ μ₁ μ₂ : ℝ,
      |V μ₁ (gpPosteriorStd₀ (productSEKernel θx θt) (appendObsPoint z pNew) σNoise (xT, T)) -
        V μ₂ (gpPosteriorStd₀ (productSEKernel θx θt) (appendObsPoint z pNew) σNoise (xT, T))| ≤
        Cμ * |μ₁ - μ₂|)
    (hV_diff : ∀ γ : ℝ, ∀ xT ∈ X,
      |V (gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z pNew)
          (appendObsVal y (μt + σt * γ)) σNoise (xT, T))
        (gpPosteriorStd₀ (productSEKernel θx θt) (appendObsPoint z pNew) σNoise (xT, T)) -
        gLim xT| ≤ A + B * |γ|)
    (hbound : A + B * (∫ γ : ℝ, |γ| * gaussianPDFReal 0 1 γ) < ε) :
    |(∫ γ : ℝ, sSup ((fun xT ↦
        V (gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z pNew)
            (appendObsVal y (μt + σt * γ)) σNoise (xT, T))
          (gpPosteriorStd₀ (productSEKernel θx θt) (appendObsPoint z pNew)
            σNoise (xT, T))) '' X) * gaussianPDFReal 0 1 γ) - sSup (gLim '' X)| < ε := by
  set k := productSEKernel (E := E) θx θt
  set F : ℝ → ℝ := fun γ ↦ sSup ((fun xT ↦
    V (gpPosteriorMean₀ k (appendObsPoint z pNew) (appendObsVal y (μt + σt * γ)) σNoise (xT, T))
      (gpPosteriorStd₀ k (appendObsPoint z pNew) σNoise (xT, T))) '' X)
  have hBdd : ∀ γ : ℝ, BddAbove ((fun xT ↦
      V (gpPosteriorMean₀ k (appendObsPoint z pNew) (appendObsVal y (μt + σt * γ)) σNoise (xT, T))
        (gpPosteriorStd₀ k (appendObsPoint z pNew) σNoise (xT, T))) '' X) := fun γ ↦ by
    obtain ⟨U, hU⟩ := hgLim
    exact ⟨U + (A + B * |γ|), fun _ ⟨xT, hxT, h⟩ ↦
      h ▸ by linarith [hU ⟨xT, hxT, rfl⟩, (le_abs_self _).trans (hV_diff γ xT hxT)]⟩
  set v : Fin (n + 1) → ℝ :=
    (nuggetMatrix (gpGramMatrix k (appendObsPoint z pNew)) (σNoise ^ 2))⁻¹ *ᵥ
      Pi.single (Fin.last n) σt
  let L : NNReal := ⟨Cμ * ∑ i : Fin (n + 1), |v i|,
    mul_nonneg hCμ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)⟩
  have hF_lip : LipschitzWith L F := LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    refine abs_sSup_image_sub_le hX (hBdd γ₁) (hBdd γ₂) fun xT hxT ↦ (hV_mu xT hxT _ _).trans ?_
    rw [gpPosteriorMean₀_append_affine, gpPosteriorMean₀_append_affine,
      add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
    have hdot : |gpCrossCov k (appendObsPoint z pNew) (xT, T) ⬝ᵥ v| ≤
        ∑ i : Fin (n + 1), |v i| := by
      simpa only [one_mul] using abs_dotProduct_bounded_le (C := 1)
        (u := gpCrossCov k (appendObsPoint z pNew) (xT, T)) (v := v)
        fun i ↦ by rw [gpCrossCov_apply]; exact abs_productSEKernel_le_one θx θt _ _
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdot (abs_nonneg _))
      hCμ).trans_eq (mul_assoc _ _ _).symm
  have hdom : Integrable (fun γ : ℝ ↦
      A * gaussianPDFReal 0 1 γ + B * (|γ| * gaussianPDFReal 0 1 γ)) :=
    ((integrable_gaussianPDFReal 0 1).const_mul A).add
      (integrable_abs_mul_gaussianPDFReal_zero_one.const_mul B)
  have hpt : ∀ γ, |(F γ - sSup (gLim '' X)) * gaussianPDFReal 0 1 γ| ≤
      A * gaussianPDFReal 0 1 γ + B * (|γ| * gaussianPDFReal 0 1 γ) := fun γ ↦ by
    rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 γ)]
    linarith [mul_le_mul_of_nonneg_right
      (abs_sSup_image_sub_le hX (hBdd γ) hgLim fun xT hxT ↦ hV_diff γ xT hxT)
      (gaussianPDFReal_nonneg 0 1 γ)]
  have hint_sub : Integrable (fun γ ↦ (F γ - sSup (gLim '' X)) * gaussianPDFReal 0 1 γ) :=
    hdom.mono' ((hF_lip.continuous.sub continuous_const).mul
      continuous_gaussianPDFReal_zero_one).aestronglyMeasurable (ae_of_all _ hpt)
  have hint_c := (integrable_gaussianPDFReal 0 1).const_mul (sSup (gLim '' X))
  have hint_F : Integrable (fun γ ↦ F γ * gaussianPDFReal 0 1 γ) :=
    (hint_sub.add hint_c).congr (ae_of_all _ fun γ ↦ by dsimp; ring)
  rw [show (∫ γ, F γ * gaussianPDFReal 0 1 γ) - sSup (gLim '' X) =
      ∫ γ, (F γ - sSup (gLim '' X)) * gaussianPDFReal 0 1 γ by
    simp_rw [sub_mul]; rw [integral_sub hint_F hint_c, integral_const_mul,
      integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]]
  have hle : |∫ γ, (F γ - sSup (gLim '' X)) * gaussianPDFReal 0 1 γ| ≤
      ∫ γ, (A * gaussianPDFReal 0 1 γ + B * (|γ| * gaussianPDFReal 0 1 γ)) := by
    refine (?_ : |∫ γ, (F γ - sSup (gLim '' X)) * gaussianPDFReal 0 1 γ| ≤ _).trans
      (integral_mono hint_sub.abs hdom hpt)
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun γ ↦ (F γ - sSup (gLim '' X)) * gaussianPDFReal 0 1 γ)
  refine hle.trans_lt ?_
  rw [integral_add ((integrable_gaussianPDFReal 0 1).const_mul A)
      (integrable_abs_mul_gaussianPDFReal_zero_one.const_mul B), integral_const_mul,
    integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero]; linarith

private lemma linfty_opNorm_nuggetMatrix_append_sub_blockDiag_le
    {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    (θx θt σNoise : ℝ) (z : Fin n → E × ℝ) (x : E) (t : ℝ) :
    ‖nuggetMatrix (gpGramMatrix (productSEKernel θx θt) (appendObsPoint z (x, t))) (σNoise ^ 2) -
      blockDiagAppend (nuggetMatrix (gpGramMatrix (productSEKernel θx θt) z) (σNoise ^ 2))
        (1 + σNoise ^ 2)‖ ≤
      ∑ i : Fin n, temporalSEKernel θt (z i).2 t := by
  set D := nuggetMatrix (gpGramMatrix (productSEKernel θx θt) (appendObsPoint z (x, t)))
      (σNoise ^ 2) -
    blockDiagAppend (nuggetMatrix (gpGramMatrix (productSEKernel θx θt) z) (σNoise ^ 2))
      (1 + σNoise ^ 2)
  set b : ℝ := ∑ i : Fin n, temporalSEKernel θt (z i).2 t
  have hb : 0 ≤ b :=
    Finset.sum_nonneg fun i _ ↦ (squaredExpKernel_pos zero_lt_one θt (z i).2 t).le
  have hrow : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), |D i j| ≤ b := fun i ↦ by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · rw [Fin.sum_univ_castSucc, show D (Fin.last n) (Fin.last n) = 0 by
        simp [D, nuggetMatrix_apply, gpGramMatrix_apply, blockDiagAppend], abs_zero, add_zero]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [show D (Fin.last n) j.castSucc = productSEKernel θx θt (x, t) (z j) by
        simp [D, nuggetMatrix_apply, gpGramMatrix_apply, blockDiagAppend,
          Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm],
        show temporalSEKernel θt (z j).2 t = temporalSEKernel θt t (z j).2 by
          simp only [temporalSEKernel_eq_exp]; congr 1; ring]
      exact abs_productSEKernel_le_temporalSEKernel θx θt (x, t) (z j)
    · rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun j _ ↦ by
        simp [D, nuggetMatrix_apply, gpGramMatrix_apply, blockDiagAppend, Matrix.one_apply],
        zero_add, show D i'.castSucc (Fin.last n) = productSEKernel θx θt (z i') (x, t) by
          simp [D, nuggetMatrix_apply, gpGramMatrix_apply, blockDiagAppend,
            Matrix.one_apply_ne (Fin.castSucc_ne_last i')]]
      exact (abs_productSEKernel_le_temporalSEKernel θx θt (z i') (x, t)).trans
        (Finset.single_le_sum (fun j _ ↦ (squaredExpKernel_pos zero_lt_one θt (z j).2 t).le)
          (Finset.mem_univ i'))
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp
    (show ((∑ j : Fin (n + 1), ‖D i j‖₊ : NNReal) : ℝ) ≤ (⟨b, hb⟩ : NNReal) by
      simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hrow i)

private lemma eventually_uniform_inv_nuggetMatrix_cocompact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (z : Fin n → E × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in cocompact ℝ, ∀ x : E,
      ‖(nuggetMatrix (gpGramMatrix (productSEKernel θx θt) (appendObsPoint z (x, t)))
          (σNoise ^ 2))⁻¹ -
        (blockDiagAppend (nuggetMatrix (gpGramMatrix (productSEKernel θx θt) z) (σNoise ^ 2))
          (1 + σNoise ^ 2))⁻¹‖ < ε := by
  let _ : TopologicalSpace (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
  set K := nuggetMatrix (gpGramMatrix (productSEKernel θx θt) z) (σNoise ^ 2)
  set M₀ := blockDiagAppend K (1 + σNoise ^ 2)
  have hk : IsCovarianceKernel (productSEKernel (E := E) θx θt) :=
    isCovarianceKernel_anisoSquaredExpKernel (V₁ := E) (V₂ := ℝ) zero_le_one hθx hθt
  have hM₀_unit : IsUnit M₀ := isUnit_blockDiagAppend
    ((Matrix.isUnit_iff_isUnit_det K).mp (isUnit_nuggetMatrix_gpGramMatrix hk z hσ))
    (by positivity)
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp
    (Matrix.contDiffAt_inv_of_isUnit (𝕜 := ℝ) (m := 1) hM₀_unit).continuousAt ε hε
  have hδ : Tendsto (fun t : ℝ ↦ ∑ i : Fin n, temporalSEKernel θt (z i).2 t)
      (cocompact ℝ) (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ fun i _ ↦
      (tendsto_temporalSEKernel_cocompact hθt (z i).2).congr fun t ↦
        squaredExpKernel_comm 1 θt t (z i).2
  filter_upwards [hδ.eventually (gt_mem_nhds hr_pos)] with t ht x
  simpa only [dist_eq_norm] using hr <| by
    rw [dist_eq_norm]
    exact (linfty_opNorm_nuggetMatrix_append_sub_blockDiag_le θx θt σNoise z x t).trans_lt ht

private lemma abs_quadForm_sub_le {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    {ηVar : ℝ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hA : ‖A‖ ≤ ‖B‖ + 1)
    (huv : ‖u - v‖ ≤ ηVar / (3 * (m : ℝ) * (‖B‖ + 1)))
    (hAB : ‖A - B‖ ≤ ηVar / (3 * (m : ℝ) ^ 2)) (hm : 1 ≤ (m : ℝ)) :
    |u ⬝ᵥ (A *ᵥ u) - v ⬝ᵥ (B *ᵥ v)| ≤ ηVar := by
  have hm_pos : (0 : ℝ) < m := (by linarith); have hB_pos : 0 < ‖B‖ + 1 := by positivity
  rw [show u ⬝ᵥ (A *ᵥ u) - v ⬝ᵥ (B *ᵥ v) =
    (u - v) ⬝ᵥ (A *ᵥ u) + v ⬝ᵥ ((A - B) *ᵥ u) + v ⬝ᵥ (B *ᵥ (u - v)) by
      rw [sub_dotProduct, Matrix.sub_mulVec, dotProduct_sub, mulVec_sub, dotProduct_sub]; ring]
  have h1 : |(u - v) ⬝ᵥ (A *ᵥ u)| ≤ ηVar / 3 :=
    (abs_dot_mulVec_le hA huv hu).trans_eq (by field_simp [hm_pos.ne', hB_pos.ne'])
  have h2 : |v ⬝ᵥ ((A - B) *ᵥ u)| ≤ ηVar / 3 := (abs_dot_mulVec_le hAB hv hu).trans <| by
    have hnn : 0 ≤ ηVar / (3 * (m : ℝ) ^ 2) := (norm_nonneg (A - B)).trans hAB
    rw [mul_one, mul_one]
    exact (mul_le_mul_of_nonneg_right (by nlinarith : (m : ℝ) ≤ (m : ℝ) ^ 2) hnn).trans_eq
      (by field_simp [(by positivity : (m : ℝ) ^ 2 ≠ 0)])
  have h3 : |v ⬝ᵥ (B *ᵥ (u - v))| ≤ ηVar / 3 :=
    (abs_dot_mulVec_le (by linarith : ‖B‖ ≤ ‖B‖ + 1) hv huv).trans_eq
      (by field_simp [hm_pos.ne', hB_pos.ne'])
  linarith [abs_add_le ((u - v) ⬝ᵥ (A *ᵥ u) + v ⬝ᵥ ((A - B) *ᵥ u)) (v ⬝ᵥ (B *ᵥ (u - v))),
    abs_add_le ((u - v) ⬝ᵥ (A *ᵥ u)) (v ⬝ᵥ ((A - B) *ᵥ u))]

private theorem tendsto_lookahead_value_cocompact_master
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (X : Set E) (hX : X.Nonempty) (T : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ) (x : E)
    (V : ℝ → ℝ → ℝ) {Cμ Cσ : ℝ} (hCμ : 0 ≤ Cμ) (hCσ : 0 ≤ Cσ)
    (hV_mu : ∀ μ₁ μ₂ σ : ℝ, √(σNoise ^ 2 / (((n + 1 : ℕ) : ℝ) + σNoise ^ 2)) ≤ σ →
      |V μ₁ σ - V μ₂ σ| ≤ Cμ * |μ₁ - μ₂|)
    (hV_lip : ∀ μ₁ μ₂ σ₁ σ₂ : ℝ,
      √(σNoise ^ 2 / (((n + 1 : ℕ) : ℝ) + σNoise ^ 2)) ≤ σ₁ →
      √(σNoise ^ 2 / (((n + 1 : ℕ) : ℝ) + σNoise ^ 2)) ≤ σ₂ →
      |μ₂| ≤ ∑ i : Fin n,
        |((nuggetMatrix (gpGramMatrix (productSEKernel θx θt) z) (σNoise ^ 2))⁻¹ *ᵥ y) i| →
      |V μ₁ σ₁ - V μ₂ σ₂| ≤ Cμ * |μ₁ - μ₂| + Cσ * |σ₁ - σ₂|) :
    Tendsto
      (fun t : ℝ ↦ ∫ γ : ℝ, sSup ((fun xT ↦
        V (gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x, t))
            (appendObsVal y (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x, t) +
              gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x, t) * γ)) σNoise (xT, T))
          (gpPosteriorStd₀ (productSEKernel θx θt) (appendObsPoint z (x, t))
            σNoise (xT, T))) '' X) * gaussianPDFReal 0 1 γ)
      (cocompact ℝ)
      (𝓝 (sSup ((fun xT ↦
        V (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (xT, T))
          (gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (xT, T))) '' X))) := by
  set k := productSEKernel (E := E) θx θt; set K := nuggetMatrix (gpGramMatrix k z) (σNoise ^ 2)
  set M₀ := blockDiagAppend K (1 + σNoise ^ 2); set Bμ : ℝ := ∑ i : Fin n, |(K⁻¹ *ᵥ y) i|
  set cLower : ℝ := √(σNoise ^ 2 / (((n + 1 : ℕ) : ℝ) + σNoise ^ 2))
  set I₁ : ℝ := ∫ γ : ℝ, |γ| * gaussianPDFReal 0 1 γ
  have hI₁_nn : 0 ≤ I₁ :=
    integral_nonneg fun γ ↦ mul_nonneg (abs_nonneg γ) (gaussianPDFReal_nonneg 0 1 γ)
  have hBμ_nn : 0 ≤ Bμ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hk : IsCovarianceKernel k :=
    isCovarianceKernel_anisoSquaredExpKernel (V₁ := E) (V₂ := ℝ) zero_le_one hθx hθt
  have hM₀_inv : M₀⁻¹ = blockDiagAppend K⁻¹ (1 + σNoise ^ 2)⁻¹ :=
    inv_blockDiagAppend ((Matrix.isUnit_iff_isUnit_det K).mp
      (isUnit_nuggetMatrix_gpGramMatrix hk z hσ)) (by positivity)
  have hσ_ge : ∀ xT : E, cLower ≤ gpPosteriorStd₀ k z σNoise (xT, T) := fun xT ↦ by
    rw [gpPosteriorStd₀_eq_sqrt]
    exact Real.sqrt_le_sqrt <| (div_le_div_of_nonneg_left (sq_nonneg σNoise) (by positivity)
      (by push_cast; linarith)).trans (gpPosteriorVar₀_productSEKernel_ge hθx hθt hσ z (xT, T))
  have hσ1_ge : ∀ t xT, cLower ≤ gpPosteriorStd₀ k (appendObsPoint z (x, t)) σNoise (xT, T) :=
    fun t xT ↦ (gpPosteriorStd₀_eq_sqrt k (appendObsPoint z (x, t)) σNoise (xT, T)).symm ▸
      Real.sqrt_le_sqrt (gpPosteriorVar₀_productSEKernel_ge hθx hθt hσ _ (xT, T))
  have hg0_bdd : BddAbove ((fun xT ↦
      V (gpPosteriorMean₀ k z y σNoise (xT, T)) (gpPosteriorStd₀ k z σNoise (xT, T))) '' X) := by
    refine ⟨|V 0 cLower| + Cμ * Bμ + Cσ * (1 + cLower), ?_⟩
    rintro _ ⟨xT, _, rfl⟩
    have hlip := hV_lip (gpPosteriorMean₀ k z y σNoise (xT, T)) 0
      (gpPosteriorStd₀ k z σNoise (xT, T)) cLower (hσ_ge xT) le_rfl (by simpa using hBμ_nn)
    have h1 : |gpPosteriorMean₀ k z y σNoise (xT, T) - 0| ≤ Bμ := by
      simpa using abs_gpPosteriorMean₀_productSEKernel_le θx θt z y σNoise (xT, T)
    have h2 : |gpPosteriorStd₀ k z σNoise (xT, T) - cLower| ≤ 1 + cLower :=
      (abs_sub _ _).trans <| by
        rw [abs_of_nonneg (gpPosteriorStd_nonneg _ _ _ _), abs_of_nonneg (Real.sqrt_nonneg _)]
        linarith [gpPosteriorStd₀_productSEKernel_le_one hθx hθt z σNoise (xT, T)]
    linarith [le_abs_self (V 0 cLower), (le_abs_self _).trans hlip,
      mul_le_mul_of_nonneg_left h1 hCμ, mul_le_mul_of_nonneg_left h2 hCσ]
  rw [Metric.tendsto_nhds]; intro ε hε
  set scale : ℝ := Cμ * (‖y‖ + Bμ + I₁) + Cσ + 1
  have hscale_pos : 0 < scale := by
    linarith [mul_nonneg hCμ (by linarith [norm_nonneg y] : 0 ≤ ‖y‖ + Bμ + I₁)]
  set η : ℝ := min 1 (ε / (2 * scale))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  set δMat := min 1 (min (η / (2 * ((n + 1 : ℕ) : ℝ))) (η ^ 2 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2)))
  set δT := min (η / (2 * (‖M₀⁻¹‖ + 1))) (η ^ 2 / (3 * ((n + 1 : ℕ) : ℝ) * (‖M₀⁻¹‖ + 1)))
  filter_upwards
    [eventually_uniform_inv_nuggetMatrix_cocompact hθx hθt hσ z
      (lt_min zero_lt_one (lt_min (by positivity) (by positivity)) : 0 < δMat),
     (tendsto_temporalSEKernel_cocompact hθt T).eventually
      (gt_mem_nhds (lt_min (by positivity) (by positivity) : 0 < δT))] with t ht_inv ht_T
  set Mt := nuggetMatrix (gpGramMatrix k (appendObsPoint z (x, t))) (σNoise ^ 2)
  have hMinv_diff : ‖Mt⁻¹ - M₀⁻¹‖ < δMat := ht_inv x
  have hMinv_le : ‖Mt⁻¹‖ ≤ ‖M₀⁻¹‖ + 1 := by
    linarith [norm_sub_norm_le Mt⁻¹ M₀⁻¹, hMinv_diff.le.trans (min_le_left _ _)]
  have hk_ext_diff : ∀ xT : E, gpCrossCov k (appendObsPoint z (x, t)) (xT, T) -
      appendObsVal (gpCrossCov k z (xT, T)) 0 = Pi.single (Fin.last n) (k (x, t) (xT, T)) :=
    fun xT ↦ funext <| Fin.lastCases (by simp [gpCrossCov_apply, Pi.single_eq_same])
      (fun _ ↦ by simp [gpCrossCov_apply])
  have hk_lim_norm : ∀ xT : E, ‖appendObsVal (gpCrossCov k z (xT, T)) 0‖ ≤ 1 := fun xT ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr <| Fin.lastCases (by simp) (fun j ↦ by
      simpa only [appendObsVal_castSucc, gpCrossCov_apply, Real.norm_eq_abs] using
        abs_productSEKernel_le_one θx θt (z j) (xT, T))
  have hk_ext_norm : ∀ xT : E, ‖gpCrossCov k (appendObsPoint z (x, t)) (xT, T)‖ ≤ 1 := fun xT ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      simpa only [gpCrossCov_apply, Real.norm_eq_abs] using abs_productSEKernel_le_one θx θt _ _
  have hmean_diff : ∀ xT : E, ∀ yNew : ℝ,
      |gpPosteriorMean₀ k (appendObsPoint z (x, t)) (appendObsVal y yNew) σNoise (xT, T) -
        gpPosteriorMean₀ k z y σNoise (xT, T)| ≤ η * (‖y‖ + |yNew|) := fun xT yNew ↦ by
    set kExt := gpCrossCov k (appendObsPoint z (x, t)) (xT, T)
    set kLim := appendObsVal (gpCrossCov k z (xT, T)) 0
    set yExt := appendObsVal y yNew
    have hlim_eq : kLim ⬝ᵥ (M₀⁻¹ *ᵥ yExt) = gpPosteriorMean₀ k z y σNoise (xT, T) := by
      rw [hM₀_inv, blockDiagAppend_mulVec, gpPosteriorMean₀_def]
      simp [kLim, dotProduct, Fin.sum_univ_castSucc, K]
    rw [gpPosteriorMean₀_def, ← hlim_eq, show kExt ⬝ᵥ (Mt⁻¹ *ᵥ yExt) - kLim ⬝ᵥ (M₀⁻¹ *ᵥ yExt) =
      (kExt - kLim) ⬝ᵥ (Mt⁻¹ *ᵥ yExt) + kLim ⬝ᵥ ((Mt⁻¹ - M₀⁻¹) *ᵥ yExt) by
        rw [sub_dotProduct, Matrix.sub_mulVec, dotProduct_sub]; ring]
    have h1 : |(kExt - kLim) ⬝ᵥ (Mt⁻¹ *ᵥ yExt)| ≤ (η / 2) * (‖y‖ + |yNew|) := by
      rw [hk_ext_diff xT, show Pi.single (Fin.last n) (k (x, t) (xT, T)) ⬝ᵥ (Mt⁻¹ *ᵥ yExt) =
        k (x, t) (xT, T) * (Mt⁻¹ *ᵥ yExt) (Fin.last n) by
          simp [dotProduct, Fin.sum_univ_castSucc, Pi.single_eq_same], abs_mul]
      have hv_le : |(Mt⁻¹ *ᵥ yExt) (Fin.last n)| ≤ (‖M₀⁻¹‖ + 1) * (‖y‖ + |yNew|) := by
        simpa only [Real.norm_eq_abs] using ((norm_le_pi_norm (Mt⁻¹ *ᵥ yExt) (Fin.last n)).trans
          (Matrix.linfty_opNorm_mulVec Mt⁻¹ yExt)).trans
          (mul_le_mul hMinv_le (norm_appendObsVal_le y yNew) (norm_nonneg _) (by positivity))
      exact (mul_le_mul ((abs_productSEKernel_le_temporalSEKernel θx θt (x, t) (xT, T)).trans
          (ht_T.le.trans (min_le_left _ _))) hv_le (abs_nonneg _) (by positivity)).trans_eq
        (by field_simp [(by positivity : ‖M₀⁻¹‖ + 1 ≠ 0)])
    have h2 : |kLim ⬝ᵥ ((Mt⁻¹ - M₀⁻¹) *ᵥ yExt)| ≤ (η / 2) * (‖y‖ + |yNew|) :=
      (abs_dot_mulVec_le (hMinv_diff.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (hk_lim_norm xT) (norm_appendObsVal_le y yNew)).trans_eq
        (by field_simp [(by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)])
    exact (abs_add_le _ _).trans (by linarith)
  have hstd_diff : ∀ xT : E,
      |gpPosteriorStd₀ k (appendObsPoint z (x, t)) σNoise (xT, T) -
        gpPosteriorStd₀ k z σNoise (xT, T)| ≤ η := fun xT ↦ by
    rw [gpPosteriorStd₀_eq_sqrt, gpPosteriorStd₀_eq_sqrt]
    have hvar : |gpPosteriorVar₀ k (appendObsPoint z (x, t)) σNoise (xT, T) -
        gpPosteriorVar₀ k z σNoise (xT, T)| ≤ η ^ 2 := by
      set kExt := gpCrossCov k (appendObsPoint z (x, t)) (xT, T)
      set kLim := appendObsVal (gpCrossCov k z (xT, T)) 0
      have hlim_eq : kLim ⬝ᵥ (M₀⁻¹ *ᵥ kLim) =
          gpCrossCov k z (xT, T) ⬝ᵥ (K⁻¹ *ᵥ gpCrossCov k z (xT, T)) := by
        rw [hM₀_inv, blockDiagAppend_mulVec]; simp [kLim, dotProduct, Fin.sum_univ_castSucc]
      rw [gpPosteriorVar₀_eq, gpPosteriorVar₀_eq, ← hlim_eq,
        show (k (xT, T) (xT, T) - kExt ⬝ᵥ (Mt⁻¹ *ᵥ kExt)) -
          (k (xT, T) (xT, T) - kLim ⬝ᵥ (M₀⁻¹ *ᵥ kLim)) =
          -(kExt ⬝ᵥ (Mt⁻¹ *ᵥ kExt) - kLim ⬝ᵥ (M₀⁻¹ *ᵥ kLim)) by ring, abs_neg]
      have hk_diff_norm : ‖kExt - kLim‖ ≤ temporalSEKernel θt t T := by
        rw [hk_ext_diff xT, pi_norm_le_iff_of_nonneg (squaredExpKernel_pos zero_lt_one θt t T).le]
        exact Fin.lastCases (by
          simpa only [Pi.single_eq_same, Real.norm_eq_abs] using
            abs_productSEKernel_le_temporalSEKernel θx θt (x, t) (xT, T)) fun j ↦ by
          simpa only [Pi.single_eq_of_ne (Fin.castSucc_ne_last j), norm_zero] using
            (squaredExpKernel_pos zero_lt_one θt t T).le
      exact abs_quadForm_sub_le (hk_ext_norm xT) (hk_lim_norm xT) hMinv_le
        (hk_diff_norm.trans (ht_T.le.trans (min_le_right _ _)))
        (hMinv_diff.le.trans ((min_le_right _ _).trans (min_le_right _ _))) (by norm_cast; omega)
    exact ((abs_sqrt_sub_sqrt_le (gpPosteriorVar_nonneg hk _ hσ _)
      (gpPosteriorVar_nonneg hk _ hσ _)).trans (Real.sqrt_le_sqrt hvar)).trans_eq
      (Real.sqrt_sq hη_pos.le)
  set μt := gpPosteriorMean₀ k z y σNoise (x, t)
  set σt := gpPosteriorStd₀ k z σNoise (x, t)
  rw [Real.dist_eq]
  refine abs_integral_sSup_value_sub_lt hX T z y (x, t) μt σt hCμ hg0_bdd
    (fun xT _ μ₁ μ₂ ↦ hV_mu μ₁ μ₂ _ (hσ1_ge t xT))
    (A := η * (Cμ * (‖y‖ + Bμ) + Cσ)) (B := η * Cμ) (fun γ xT _ ↦ ?_) ?_
  · have hσt_le : |σt| ≤ 1 := by
      rw [abs_of_nonneg (gpPosteriorStd_nonneg _ _ _ _)]
      exact gpPosteriorStd₀_productSEKernel_le_one hθx hθt z σNoise (x, t)
    have hy_le : |μt + σt * γ| ≤ Bμ + |γ| := (abs_add_le _ _).trans <| by
      rw [abs_mul]
      nlinarith [abs_gpPosteriorMean₀_productSEKernel_le θx θt z y σNoise (x, t), abs_nonneg γ]
    have hm := (hmean_diff xT (μt + σt * γ)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hy_le) hη_pos.le)
    exact (hV_lip _ _ _ _ (hσ1_ge t xT) (hσ_ge xT)
      (abs_gpPosteriorMean₀_productSEKernel_le θx θt z y σNoise (xT, T))).trans <| by
      linarith [mul_le_mul_of_nonneg_left hm hCμ, mul_le_mul_of_nonneg_left (hstd_diff xT) hCσ]
  · have h1 : η * scale ≤ ε / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
      hscale_pos.le).trans_eq (by field_simp [hscale_pos.ne'])
    linarith [mul_lt_mul_of_pos_left (by dsimp [scale]; linarith :
      Cμ * (‖y‖ + Bμ + I₁) + Cσ < scale) hη_pos, half_lt_self hε]

/-- **Proposition 4.4 (``) for globally Lipschitz $h$**: as
$|t_{n+1}| \to \infty$, `twoStepLookaheadAcq` converges to
$\sup_{\tilde{\mathbf{x}} \in \mathcal{X}} \upsilon_n(\tilde{\mathbf{x}}, T)$. -/
theorem tendsto_twoStepLookaheadAcq_cocompact_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    {h : ℝ → ℝ} {L : NNReal} (hh : LipschitzWith L h)
    (X : Set E) (hX : X.Nonempty) (T : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ) (x : E) :
    Tendsto (fun t : ℝ ↦ twoStepLookaheadAcq (productSEKernel θx θt) X T σNoise h z y x t)
      (cocompact ℝ) (𝓝 (sSup ((fun xT ↦
        gpValueFunction (productSEKernel θx θt) z y σNoise h (xT, T)) '' X))) := by
  have hI₁_nn : 0 ≤ ∫ γ : ℝ, |γ| * gaussianPDFReal 0 1 γ :=
    integral_nonneg fun γ ↦ mul_nonneg (abs_nonneg γ) (gaussianPDFReal_nonneg 0 1 γ)
  simpa only [twoStepLookaheadAcq_def, maxHorizonValue_def, gpValueFunction_def] using
    tendsto_lookahead_value_cocompact_master hθx hθt hσ X hX T z y x (reparamValueFunction h)
      (Cμ := (L : ℝ)) (Cσ := (L : ℝ) * ∫ γ : ℝ, |γ| * gaussianPDFReal 0 1 γ)
      (NNReal.coe_nonneg L) (mul_nonneg (NNReal.coe_nonneg L) hI₁_nn)
      (fun μ₁ μ₂ σ _ ↦ by
        simpa only [sub_self, abs_zero, zero_mul, add_zero] using
          abs_reparamValueFunction_sub_le hh μ₁ σ μ₂ σ)
      (fun μ₁ μ₂ σ₁ σ₂ _ _ _ ↦ by linarith [abs_reparamValueFunction_sub_le hh μ₁ σ₁ μ₂ σ₂])

/-- **Proposition 4.4 (``) for `2LEY`**: convergence to
$\sup_{\tilde{\mathbf{x}} \in \mathcal{X}} \mu_n(\tilde{\mathbf{x}}, T)$. -/
theorem tendsto_acq2LEY_cocompact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (X : Set E) (hX : X.Nonempty) (T : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ) (x : E) :
    Tendsto (fun t : ℝ ↦ acq2LEY (productSEKernel θx θt) X T σNoise z y x t) (cocompact ℝ)
      (𝓝 (sSup ((fun xT ↦
        gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (xT, T)) '' X))) := by
  have hid : LipschitzWith 1 (fun yVal : ℝ ↦ yVal) := LipschitzWith.id
  simpa only [acq2LEY_def, gpValueFunction_def, reparamValueFunction_id] using
    tendsto_twoStepLookaheadAcq_cocompact_of_lipschitz hθx hθt hσ hid X hX T z y x

/-- **Proposition 4.4 (``) for `2LEI`**: convergence to
$\sup_{\tilde{\mathbf{x}} \in \mathcal{X}} \alpha_{\mathrm{EI}, n}(\tilde{\mathbf{x}}, T; \xi)$.
-/
theorem tendsto_acq2LEI_cocompact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (X : Set E) (hX : X.Nonempty) (T ξ : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ) (x : E) :
    Tendsto (fun t : ℝ ↦ acq2LEI (productSEKernel θx θt) X T σNoise ξ z y x t) (cocompact ℝ)
      (𝓝 (sSup ((fun xT ↦
        myopicEI (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (xT, T))
          (gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (xT, T)) ξ) '' X))) := by
  simpa only [acq2LEI_def, gpValueFunction_def,
    reparamValueFunction_ei _ (gpPosteriorStd_nonneg _ _ _ _)] using
    tendsto_twoStepLookaheadAcq_cocompact_of_lipschitz hθx hθt hσ
      (lipschitzWith_max_sub_zero ξ) X hX T z y x

/-- **Proposition 4.4 (``) for `2LUCB`**: convergence to the horizon supremum
of $\alpha_{\mathrm{UCB}, n}(\tilde{\mathbf{x}}, T; \beta)$. -/
theorem tendsto_acq2LUCB_cocompact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (X : Set E) (hX : X.Nonempty) (T β : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ) (x : E) :
    Tendsto (fun t : ℝ ↦ acq2LUCB (productSEKernel θx θt) X T σNoise β z y x t) (cocompact ℝ)
      (𝓝 (sSup ((fun xT ↦
        myopicUCB (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (xT, T))
          (gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (xT, T)) β) '' X))) := by
  simpa only [acq2LUCB_def] using tendsto_lookahead_value_cocompact_master hθx hθt hσ X hX T z y x
    (fun μ σ ↦ myopicUCB μ σ β) (Cμ := 1) (Cσ := √β) zero_le_one (Real.sqrt_nonneg β)
    (fun μ₁ μ₂ σ _ ↦ by rw [myopicUCB_def, myopicUCB_def, one_mul]; ring_nf; rfl)
    (fun μ₁ μ₂ σ₁ σ₂ _ _ _ ↦ by
      rw [myopicUCB_def, myopicUCB_def, one_mul,
        show μ₁ + √β * σ₁ - (μ₂ + √β * σ₂) = (μ₁ - μ₂) + √β * (σ₁ - σ₂) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg β)]))

/-- **Proposition 4.4 (``) for `2LPI`**: convergence to
$\sup_{\tilde{\mathbf{x}} \in \mathcal{X}} \alpha_{\mathrm{PI}, n}(\tilde{\mathbf{x}}, T; \xi)$.
-/
theorem tendsto_acq2LPI_cocompact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (X : Set E) (hX : X.Nonempty) (T ξ : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ) (x : E) :
    Tendsto (fun t : ℝ ↦ acq2LPI (productSEKernel θx θt) X T σNoise ξ z y x t) (cocompact ℝ)
      (𝓝 (sSup ((fun xT ↦
        myopicPI (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (xT, T))
          (gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (xT, T)) ξ) '' X))) := by
  set cLower : ℝ := √(σNoise ^ 2 / (((n + 1 : ℕ) : ℝ) + σNoise ^ 2))
  set Bμ : ℝ := ∑ i : Fin n,
    |((nuggetMatrix (gpGramMatrix (productSEKernel θx θt) z) (σNoise ^ 2))⁻¹ *ᵥ y) i|
  have hc_pos : 0 < cLower := Real.sqrt_pos.mpr (div_pos (sq_pos_of_ne_zero hσ) (by positivity))
  have hBμ_nn : 0 ≤ Bμ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact (tendsto_lookahead_value_cocompact_master hθx hθt hσ X hX T z y x
    (fun μ σ ↦ myopicPI μ σ ξ) (Cμ := 1 / cLower) (Cσ := (Bμ + |ξ|) / cLower ^ 2)
    (by positivity) (by positivity)
    (fun μ₁ μ₂ σ hσ_ge ↦ by
      simpa only [sub_self, abs_zero, mul_zero, add_zero] using
        abs_myopicPI_sub_le (M := |μ₂|) hc_pos hσ_ge hσ_ge le_rfl)
    (fun μ₁ μ₂ σ₁ σ₂ hσ₁ hσ₂ hμ₂ ↦ abs_myopicPI_sub_le hc_pos hσ₁ hσ₂ hμ₂)).congr fun t ↦
      (acq2LPI_productSEKernel_eq_integral_sup_myopicPI hθx hθt hσ X T ξ z y x t).symm

private lemma tendsto_gpCrossCov_productSEKernel_atTop {E : Type*} [Norm E] [Sub E] {n : ℕ}
    {θx θt : ℝ} (hθt : θt ≠ 0) (z : Fin n → E × ℝ) (xT : E) (i : Fin n) :
    Tendsto (fun T : ℝ ↦ gpCrossCov (productSEKernel θx θt) z (xT, T) i) atTop (𝓝 0) :=
  Tendsto.congr (fun T ↦ by rw [gpCrossCov_apply, productSEKernel_eq_mul]) <| by
    simpa using (tendsto_temporalSEKernel_atTop hθt (z i).2).const_mul
      (spatialSEKernel θx (z i).1 xT)

/-- **Remark 4.5 (``)**: $\mu_n(\tilde{\mathbf{x}}, T) \to 0$. -/
theorem tendsto_gpPosteriorMean₀_productSEKernel_atTop
    {E : Type*} [Norm E] [Sub E] {n : ℕ} {θx θt : ℝ} (hθt : θt ≠ 0)
    (z : Fin n → E × ℝ) (y : Fin n → ℝ) (σNoise : ℝ) (xT : E) :
    Tendsto (fun T : ℝ ↦ gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (xT, T))
      atTop (𝓝 0) := by
  simp only [gpPosteriorMean₀_def, dotProduct]
  exact tendsto_finset_sum_zero Finset.univ fun i _ ↦ by
    simpa using (tendsto_gpCrossCov_productSEKernel_atTop (θx := θx) hθt z xT i).mul_const
      (((nuggetMatrix (gpGramMatrix (productSEKernel θx θt) z) (σNoise ^ 2))⁻¹ *ᵥ y) i)

/-- **Remark 4.5 (``)**: $\sigma_n^2(\tilde{\mathbf{x}}, T) \to 1$. -/
theorem tendsto_gpPosteriorVar₀_productSEKernel_atTop
    {E : Type*} [SeminormedAddCommGroup E] {n : ℕ} {θx θt : ℝ} (hθt : θt ≠ 0)
    (z : Fin n → E × ℝ) (σNoise : ℝ) (xT : E) :
    Tendsto (fun T : ℝ ↦ gpPosteriorVar₀ (productSEKernel θx θt) z σNoise (xT, T))
      atTop (𝓝 1) := by
  have hquad : Tendsto (fun T : ℝ ↦ ∑ i : Fin n,
      gpCrossCov (productSEKernel θx θt) z (xT, T) i *
        ∑ j : Fin n, (nuggetMatrix (gpGramMatrix (productSEKernel θx θt) z) (σNoise ^ 2))⁻¹ i j *
          gpCrossCov (productSEKernel θx θt) z (xT, T) j) atTop (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ fun i _ ↦ by
      simpa using (tendsto_gpCrossCov_productSEKernel_atTop (θx := θx) hθt z xT i).mul <|
        tendsto_finset_sum_zero Finset.univ fun j _ ↦ by
          simpa using (tendsto_gpCrossCov_productSEKernel_atTop (θx := θx) hθt z xT j).const_mul
            ((nuggetMatrix (gpGramMatrix (productSEKernel θx θt) z) (σNoise ^ 2))⁻¹ i j)
  simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hquad).congr fun T ↦ by
    rw [gpPosteriorVar₀_eq, productSEKernel_self]; simp only [dotProduct, mulVec]

/-- **Remark 4.5 (``)**: $\sigma_n(\tilde{\mathbf{x}}, T) \to 1$. -/
theorem tendsto_gpPosteriorStd₀_productSEKernel_atTop
    {E : Type*} [SeminormedAddCommGroup E] {n : ℕ} {θx θt : ℝ} (hθt : θt ≠ 0)
    (z : Fin n → E × ℝ) (σNoise : ℝ) (xT : E) :
    Tendsto (fun T : ℝ ↦ gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (xT, T))
      atTop (𝓝 1) := by
  simpa only [gpPosteriorStd₀_eq_sqrt, Real.sqrt_one] using
    (tendsto_gpPosteriorVar₀_productSEKernel_atTop (θx := θx) hθt z σNoise xT).sqrt

/-- **Remark 4.5 (``)**: $\mu_{n,1}(\tilde{\mathbf{x}}, T) \to 0$. -/
theorem tendsto_gpPosteriorMean₀_append_atTop
    {E : Type*} [Norm E] [Sub E] {n : ℕ} {θx θt : ℝ} (hθt : θt ≠ 0)
    (z : Fin n → E × ℝ) (y : Fin n → ℝ) (pNew : E × ℝ) (yNew σNoise : ℝ) (xT : E) :
    Tendsto (fun T : ℝ ↦ gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z pNew)
      (appendObsVal y yNew) σNoise (xT, T)) atTop (𝓝 0) :=
  tendsto_gpPosteriorMean₀_productSEKernel_atTop hθt _ _ σNoise xT

/-- **Remark 4.5 (``)**:
$\sigma_{n,1}^2(\tilde{\mathbf{x}}, T) \to 1$. -/
theorem tendsto_gpPosteriorVar₀_append_atTop
    {E : Type*} [SeminormedAddCommGroup E] {n : ℕ} {θx θt : ℝ} (hθt : θt ≠ 0)
    (z : Fin n → E × ℝ) (pNew : E × ℝ) (σNoise : ℝ) (xT : E) :
    Tendsto (fun T : ℝ ↦ gpPosteriorVar₀ (productSEKernel θx θt) (appendObsPoint z pNew)
      σNoise (xT, T)) atTop (𝓝 1) :=
  tendsto_gpPosteriorVar₀_productSEKernel_atTop hθt _ σNoise xT

private theorem tendsto_lookahead_value_atTop_master
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (X : Set E) (hX : X.Nonempty) (z : Fin n → E × ℝ) (y : Fin n → ℝ) (x : E) (tNext : ℝ)
    (V : ℝ → ℝ → ℝ) {Cμ Cσ : ℝ} (hCμ : 0 ≤ Cμ) (hCσ : 0 ≤ Cσ)
    (hV_mu : ∀ μ₁ μ₂ σ : ℝ, √(σNoise ^ 2 / (((n + 1 : ℕ) : ℝ) + σNoise ^ 2)) ≤ σ →
      |V μ₁ σ - V μ₂ σ| ≤ Cμ * |μ₁ - μ₂|)
    (hV_zero_one : ∀ μ₁ σ₁ : ℝ, √(σNoise ^ 2 / (((n + 1 : ℕ) : ℝ) + σNoise ^ 2)) ≤ σ₁ →
      |V μ₁ σ₁ - V 0 1| ≤ Cμ * |μ₁| + Cσ * |σ₁ - 1|) :
    Tendsto
      (fun T : ℝ ↦ ∫ γ : ℝ, sSup ((fun xT ↦
        V (gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x, tNext))
            (appendObsVal y (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x, tNext) +
              gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x, tNext) * γ)) σNoise (xT, T))
          (gpPosteriorStd₀ (productSEKernel θx θt) (appendObsPoint z (x, tNext))
            σNoise (xT, T))) '' X) * gaussianPDFReal 0 1 γ)
      atTop (𝓝 (V 0 1)) := by
  set k := productSEKernel (E := E) θx θt; set zExt := appendObsPoint z (x, tNext)
  set M := nuggetMatrix (gpGramMatrix k zExt) (σNoise ^ 2)
  set μt := gpPosteriorMean₀ k z y σNoise (x, tNext)
  set σt := gpPosteriorStd₀ k z σNoise (x, tNext)
  set I₁ : ℝ := ∫ γ : ℝ, |γ| * gaussianPDFReal 0 1 γ
  have hI₁_nn : 0 ≤ I₁ :=
    integral_nonneg fun γ ↦ mul_nonneg (abs_nonneg γ) (gaussianPDFReal_nonneg 0 1 γ)
  have hk := isCovarianceKernel_anisoSquaredExpKernel (V₁ := E) (V₂ := ℝ) zero_le_one hθx hθt
  have hσ1_ge : ∀ T : ℝ, ∀ xT : E, √(σNoise ^ 2 / (((n + 1 : ℕ) : ℝ) + σNoise ^ 2)) ≤
      gpPosteriorStd₀ k zExt σNoise (xT, T) := fun T xT ↦
    (gpPosteriorStd₀_eq_sqrt k zExt σNoise (xT, T)).symm ▸
      Real.sqrt_le_sqrt (gpPosteriorVar₀_productSEKernel_ge hθx hθt hσ zExt (xT, T))
  set δ : ℝ → ℝ := fun T ↦ ∑ i : Fin (n + 1), temporalSEKernel θt (zExt i).2 T
  have hk_norm_le : ∀ T xT, ‖gpCrossCov k zExt (xT, T)‖ ≤ δ T := fun T xT ↦
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦
      (squaredExpKernel_pos zero_lt_one θt (zExt i).2 T).le)).mpr fun i ↦ by
      simpa only [gpCrossCov_apply, Real.norm_eq_abs] using
        (abs_productSEKernel_le_temporalSEKernel θx θt (zExt i) (xT, T)).trans
          (Finset.single_le_sum (fun j _ ↦ (squaredExpKernel_pos zero_lt_one θt (zExt j).2 T).le)
            (Finset.mem_univ i))
  rw [Metric.tendsto_nhds]; intro ε hε
  set B0 : ℝ := ‖y‖ + |μt| + |σt| * I₁; set scale : ℝ := Cμ * B0 + Cσ + 1
  have hscale_pos : 0 < scale := by
    linarith [mul_nonneg hCμ
      (by linarith [norm_nonneg y, abs_nonneg μt, mul_nonneg (abs_nonneg σt) hI₁_nn] : 0 ≤ B0)]
  set η : ℝ := ε / (2 * scale); have hη_pos : 0 < η := div_pos hε (by positivity)
  set cM : ℝ := ((n + 1 : ℕ) : ℝ) * (‖M⁻¹‖ + 1); have hcM_pos : 0 < cM := by positivity
  filter_upwards [(tendsto_finset_sum_zero Finset.univ fun i _ ↦
      tendsto_temporalSEKernel_atTop hθt (zExt i).2).eventually
    (gt_mem_nhds (lt_min (div_pos hη_pos hcM_pos)
      (div_pos hη_pos (Real.sqrt_pos.mpr hcM_pos))))] with T hT
  have hδ_nn : 0 ≤ δ T :=
    Finset.sum_nonneg fun i _ ↦ (squaredExpKernel_pos zero_lt_one θt (zExt i).2 T).le
  have hmean_le : ∀ xT : E, ∀ γ : ℝ,
      |gpPosteriorMean₀ k zExt (appendObsVal y (μt + σt * γ)) σNoise (xT, T)| ≤
        η * (‖y‖ + |μt| + |σt| * |γ|) := fun xT γ ↦ by
    rw [gpPosteriorMean₀_def]
    have hy_le : ‖appendObsVal y (μt + σt * γ)‖ ≤ ‖y‖ + |μt| + |σt| * |γ| :=
      (norm_appendObsVal_le y _).trans <| by rw [← abs_mul]; linarith [abs_add_le μt (σt * γ)]
    have h1 : cM * δ T ≤ η := (mul_le_mul_of_nonneg_left (hT.le.trans (min_le_left _ _))
      hcM_pos.le).trans (by rw [mul_div_cancel₀ _ hcM_pos.ne'])
    exact ((abs_dot_mulVec_le (by linarith : ‖M⁻¹‖ ≤ ‖M⁻¹‖ + 1) (hk_norm_le T xT) hy_le).trans_eq
      (by dsimp [cM]; ring)).trans <| mul_le_mul_of_nonneg_right h1 (by positivity)
  have hstd_le : ∀ xT : E, |gpPosteriorStd₀ k zExt σNoise (xT, T) - 1| ≤ η := fun xT ↦ by
    rw [gpPosteriorStd₀_eq_sqrt, ← Real.sqrt_one]
    refine (abs_sqrt_sub_sqrt_le (gpPosteriorVar_nonneg hk zExt hσ (xT, T)) zero_le_one).trans ?_
    have hvar : |gpPosteriorVar₀ k zExt σNoise (xT, T) - 1| ≤ η ^ 2 := by
      rw [show gpPosteriorVar₀ k zExt σNoise (xT, T) - 1 =
        -(gpCrossCov k zExt (xT, T) ⬝ᵥ (M⁻¹ *ᵥ gpCrossCov k zExt (xT, T))) by
          rw [gpPosteriorVar₀_eq, show k (xT, T) (xT, T) = 1 from productSEKernel_self θx θt _]
          ring, abs_neg]
      have h1 : √cM * δ T ≤ η := (mul_le_mul_of_nonneg_left (hT.le.trans (min_le_right _ _))
        (Real.sqrt_nonneg cM)).trans (by rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hcM_pos).ne'])
      exact ((abs_dot_mulVec_le (by linarith : ‖M⁻¹‖ ≤ ‖M⁻¹‖ + 1) (hk_norm_le T xT)
        (hk_norm_le T xT)).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hcM_pos.le]; dsimp [cM]; ring)).trans
        (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg cM) hδ_nn) h1 2)
    exact (Real.sqrt_le_sqrt hvar).trans_eq (Real.sqrt_sq hη_pos.le)
  rw [Real.dist_eq, show V 0 1 = sSup ((fun _ : E ↦ V 0 1) '' X) by
    rw [hX.image_const, csSup_singleton]]
  refine abs_integral_sSup_value_sub_lt hX T z y (x, tNext) μt σt hCμ
    (by rw [hX.image_const]; exact bddAbove_singleton)
    (fun xT _ μ₁ μ₂ ↦ hV_mu μ₁ μ₂ _ (hσ1_ge T xT))
    (A := η * (Cμ * (‖y‖ + |μt|) + Cσ)) (B := η * Cμ * |σt|)
    (fun γ xT _ ↦ (hV_zero_one _ _ (hσ1_ge T xT)).trans <| by
      linarith [mul_le_mul_of_nonneg_left (hmean_le xT γ) hCμ,
        mul_le_mul_of_nonneg_left (hstd_le xT) hCσ]) ?_
  have h1 : η * scale = ε / 2 := by dsimp [η]; field_simp [hscale_pos.ne']
  have h2 : η * (Cμ * (‖y‖ + |μt|) + Cσ) + η * Cμ * |σt| * I₁ = η * (Cμ * B0 + Cσ) := by
    dsimp [B0]; ring
  linarith [mul_lt_mul_of_pos_left (by dsimp [scale]; linarith : Cμ * B0 + Cσ < scale) hη_pos,
    half_lt_self hε]

/-- **Remark 4.5 (``, ``)**:
as $T \to +\infty$, $\alpha_2(\mathbf{x}, t_{n+1}; T) \to \upsilon(0, 1; h)$. -/
theorem tendsto_twoStepLookaheadAcq_atTop_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    {h : ℝ → ℝ} {L : NNReal} (hh : LipschitzWith L h)
    (X : Set E) (hX : X.Nonempty) (z : Fin n → E × ℝ) (y : Fin n → ℝ) (x : E) (tNext : ℝ) :
    Tendsto (fun T : ℝ ↦ twoStepLookaheadAcq (productSEKernel θx θt) X T σNoise h z y x tNext)
      atTop (𝓝 (reparamValueFunction h 0 1)) := by
  have hI₁_nn : 0 ≤ ∫ γ : ℝ, |γ| * gaussianPDFReal 0 1 γ :=
    integral_nonneg fun γ ↦ mul_nonneg (abs_nonneg γ) (gaussianPDFReal_nonneg 0 1 γ)
  simpa only [twoStepLookaheadAcq_def, maxHorizonValue_def, gpValueFunction_def] using
    tendsto_lookahead_value_atTop_master hθx hθt hσ X hX z y x tNext (reparamValueFunction h)
      (Cμ := (L : ℝ)) (Cσ := (L : ℝ) * ∫ γ : ℝ, |γ| * gaussianPDFReal 0 1 γ)
      (NNReal.coe_nonneg L) (mul_nonneg (NNReal.coe_nonneg L) hI₁_nn)
      (fun μ₁ μ₂ σ _ ↦ by
        simpa only [sub_self, abs_zero, zero_mul, add_zero] using
          abs_reparamValueFunction_sub_le hh μ₁ σ μ₂ σ)
      (fun μ₁ σ₁ _ ↦ by
        have hlip := abs_reparamValueFunction_sub_le hh μ₁ σ₁ 0 1
        simp only [sub_zero] at hlip; linarith)

/-- **Remark 4.5 (``) for `2LEY`**: $\alpha_{\mathrm{2LEY}} \to 0$. -/
theorem tendsto_acq2LEY_atTop
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (X : Set E) (hX : X.Nonempty) (z : Fin n → E × ℝ) (y : Fin n → ℝ) (x : E) (tNext : ℝ) :
    Tendsto (fun T : ℝ ↦ acq2LEY (productSEKernel θx θt) X T σNoise z y x tNext) atTop (𝓝 0) := by
  have hid : LipschitzWith 1 (fun yVal : ℝ ↦ yVal) := LipschitzWith.id
  simpa only [acq2LEY_def, reparamValueFunction_id] using
    tendsto_twoStepLookaheadAcq_atTop_of_lipschitz hθx hθt hσ hid X hX z y x tNext

/-- **Remark 4.5 (``) for `2LEI`**:
$\alpha_{\mathrm{2LEI}}(\mathbf{x}, t_{n+1}; T) \to \alpha_{\mathrm{EI}}(0, 1; \xi)$. -/
theorem tendsto_acq2LEI_atTop
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (X : Set E) (hX : X.Nonempty) (ξ : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ)
    (x : E) (tNext : ℝ) :
    Tendsto (fun T : ℝ ↦ acq2LEI (productSEKernel θx θt) X T σNoise ξ z y x tNext)
      atTop (𝓝 (myopicEI 0 1 ξ)) := by
  simpa only [acq2LEI_def, reparamValueFunction_ei 0 zero_le_one ξ] using
    tendsto_twoStepLookaheadAcq_atTop_of_lipschitz hθx hθt hσ
      (lipschitzWith_max_sub_zero ξ) X hX z y x tNext

/-- **Remark 4.5 (``) for `2LUCB`**:
$\alpha_{\mathrm{2LUCB}}(\mathbf{x}, t_{n+1}; T) \to \sqrt{\beta}$. -/
theorem tendsto_acq2LUCB_atTop
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (X : Set E) (hX : X.Nonempty) (β : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ)
    (x : E) (tNext : ℝ) :
    Tendsto (fun T : ℝ ↦ acq2LUCB (productSEKernel θx θt) X T σNoise β z y x tNext)
      atTop (𝓝 (√β)) := by
  simpa only [acq2LUCB_def, show myopicUCB 0 1 β = √β by rw [myopicUCB_def]; ring] using
    tendsto_lookahead_value_atTop_master hθx hθt hσ X hX z y x tNext
      (fun μ σ ↦ myopicUCB μ σ β) (Cμ := 1) (Cσ := √β) zero_le_one (Real.sqrt_nonneg β)
      (fun μ₁ μ₂ σ _ ↦ by rw [myopicUCB_def, myopicUCB_def, one_mul]; ring_nf; rfl)
      (fun μ₁ σ₁ _ ↦ by
        rw [myopicUCB_def, myopicUCB_def, one_mul,
          show μ₁ + √β * σ₁ - (0 + √β * 1) = μ₁ + √β * (σ₁ - 1) by ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg β)]))

/-- **Remark 4.5 (``) for `2LPI`**:
$\alpha_{\mathrm{2LPI}}(\mathbf{x}, t_{n+1}; T) \to \alpha_{\mathrm{PI}}(0, 1; \xi)$. -/
theorem tendsto_acq2LPI_atTop
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (X : Set E) (hX : X.Nonempty) (ξ : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ)
    (x : E) (tNext : ℝ) :
    Tendsto (fun T : ℝ ↦ acq2LPI (productSEKernel θx θt) X T σNoise ξ z y x tNext)
      atTop (𝓝 (myopicPI 0 1 ξ)) := by
  set cLower : ℝ := √(σNoise ^ 2 / (((n + 1 : ℕ) : ℝ) + σNoise ^ 2))
  have hc_pos : 0 < cLower := Real.sqrt_pos.mpr (div_pos (sq_pos_of_ne_zero hσ) (by positivity))
  have hc_le_one : cLower ≤ 1 := (Real.sqrt_le_sqrt ((div_le_one (by positivity)).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]))).trans_eq Real.sqrt_one
  exact (tendsto_lookahead_value_atTop_master hθx hθt hσ X hX z y x tNext
    (fun μ σ ↦ myopicPI μ σ ξ) (Cμ := 1 / cLower) (Cσ := |ξ| / cLower ^ 2)
    (by positivity) (by positivity)
    (fun μ₁ μ₂ σ hσ_ge ↦ by
      simpa only [sub_self, abs_zero, mul_zero, add_zero] using
        abs_myopicPI_sub_le (M := |μ₂|) hc_pos hσ_ge hσ_ge le_rfl)
    (fun μ₁ σ₁ hσ₁ ↦ by
      simpa only [sub_zero, zero_add] using
        abs_myopicPI_sub_le (M := 0) (μ₂ := 0) hc_pos hσ₁ hc_le_one (by simp))).congr fun T ↦
      (acq2LPI_productSEKernel_eq_integral_sup_myopicPI hθx hθt hσ X T ξ z y x tNext).symm

/-- **Remark 4.5 (``)**: every $\mathbf{x}_0 \in \mathcal{X}$ maximizes
a constant acquisition with zero Fréchet derivative. -/
theorem isMaxOn_const_acquisition {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Set F) (c : ℝ) {x₀ : F} (hx₀ : x₀ ∈ X) :
    x₀ ∈ X ∧ IsMaxOn (fun _ : F ↦ c) X x₀ ∧ fderiv ℝ (fun _ : F ↦ c) x₀ = 0 :=
  ⟨hx₀, fun _ _ ↦ le_rfl, by simp⟩

end FarHorizonAsymptotics

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witness on $[0, 1]^2 \subset \mathbb{R}^2$ ($n = 2$,
$\sigma_\epsilon = \theta_{\mathbf{x}} = \theta_t = 1$, $T = 2$). -/
theorem exists_intended_domain_lookahead_gp_witness :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2))) (θx θt σNoise T tNext : ℝ)
      (z : Fin 2 → EuclideanSpace ℝ (Fin 2) × ℝ) (y : Fin 2 → ℝ),
      X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧
      0 < σNoise ∧ 0 < θx ∧ θt ≠ 0 ∧
      Function.Injective z ∧ (∀ i, (z i).1 ∈ X) ∧ y 0 ≠ y 1 ∧ tNext < T ∧
      (∀ xT, 0 < gpPosteriorVar₀ (productSEKernel θx θt) z σNoise (xT, T)) ∧
      (∃ xStar, IsHorizonMaximizer
        (fun xT tVal ↦ gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (xT, tVal))
        X T xStar) ∧
      ContDiff ℝ 1 (fun xT ↦ gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (xT, T)) := by
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let z : Fin 2 → EuclideanSpace ℝ (Fin 2) × ℝ := ![(0, (0 : ℝ)), (p₁, 1)]
  let y : Fin 2 → ℝ := ![1, -1]
  have hcd : ContDiff ℝ 1 (fun xT : EuclideanSpace ℝ (Fin 2) ↦
      gpPosteriorMean₀ (productSEKernel 1 1) z y 1 (xT, 2)) :=
    (contDiff_gpPosteriorMean₀_productSEKernel 1 1 z y 1 1).comp
      (contDiff_id.prodMk contDiff_const)
  refine ⟨unitCube 2, 1, 1, 1, 2, 1, z, y, unitCube_nonempty 2, isCompact_unitCube 2,
    convex_unitCube 2, zero_lt_one, zero_lt_one, one_ne_zero, ?_, ?_, by norm_num [y],
    by norm_num,
    fun xT ↦ gpPosteriorVar₀_productSEKernel_pos one_ne_zero one_ne_zero one_ne_zero z (xT, 2),
    exists_isHorizonMaximizer_unitCube
      (fun xT tVal ↦ gpPosteriorMean₀ (productSEKernel 1 1) z y 1 (xT, tVal)) 2
      hcd.continuous.continuousOn, hcd⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd (congr_arg Prod.snd hij) (by simp [z])
  · intro i; fin_cases i
    · simp [z]
    · rw [mem_unitCube_iff]; intro j; fin_cases j <;> simp [z, p₁]

end NonVacuityWitness

end Papers.arxiv_2105_09824
