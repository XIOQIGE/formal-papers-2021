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

public import Papers.arxiv_2105_09824.GradientInterchange

/-!
# Knowledge Gradient Equivalence and Exact Zero-Covariance Decoupling

Formalization of Propositions 4.3 and 4.4 (exact decoupling) in Section 4 (``) of
Renganathan, Larson, and Wild (`arXiv:2105.09824v1`) on canonical `PaperLib` Gaussian process
and Bayesian optimization carriers under standard Lean axioms:

* **Proposition 4.3** (``, ``, ``):
  `acqKG` equivalence with `acq2LEY` up to the $\mathbf{x}$-independent constant
  $\sup_{\tilde{\mathbf{x}} \in \mathcal{X}} \mu_n(\tilde{\mathbf{x}}, T)$, including exact
  integrability and unconditional `productSEKernel` specializations.
* **Proposition 4.4 (Exact Decoupling)** (``): exact block-diagonal
  decoupling of the updated GP posterior mean, variance, and two-step lookahead acquisition
  under zero cross-covariance (`gpPosteriorMean₀_append_eq_of_zero_cov`,
  `gpPosteriorVar₀_append_eq_of_zero_cov`, `twoStepLookaheadAcq_eq_sSup_of_zero_cov`).
-/

public section

namespace Papers.arxiv_2105_09824

open Filter MeasureTheory Matrix PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped Topology Real Matrix

/-! ### 1. Proposition 4.3: Equivalence of `2LEY` and Knowledge Gradient -/

section KnowledgeGradientEquivalence

variable {E τ : Type*} {n : ℕ}

private lemma gpPosteriorStd₀_eq_sqrt (k : (E × τ) → (E × τ) → ℝ) (z : Fin n → E × τ)
    (σNoise : ℝ) (p : E × τ) : gpPosteriorStd₀ k z σNoise p = √(gpPosteriorVar₀ k z σNoise p) :=
  gpPosteriorStd_apply k z σNoise p

private lemma abs_productSEKernel_le_one [Norm E] [Sub E] (θx θt : ℝ) (p q : E × ℝ) :
    |productSEKernel θx θt p q| ≤ 1 := by
  rw [abs_of_pos (anisoSquaredExpKernel_pos zero_lt_one θx θt p q)]
  exact anisoSquaredExpKernel_le zero_le_one θx θt p q

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  have h : gaussianPDFReal 0 1 =
      fun γ : ℝ ↦ (√(2 * π * (1 : ℝ)))⁻¹ * Real.exp (-(γ - 0) ^ 2 / (2 * (1 : ℝ))) := by
    ext γ; simp [gaussianPDFReal_def]
  rw [h]; fun_prop

/-- Time-dependent Knowledge Gradient (`KG`) acquisition function (``):
expected incremental gain in maximum target-horizon posterior mean. -/
noncomputable def acqKG
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ) : ℝ :=
  let μ := gpPosteriorMean₀ k z y σNoise (x, tNext)
  let σ := gpPosteriorStd₀ k z σNoise (x, tNext)
  let c := sSup ((fun xT ↦ gpPosteriorMean₀ k z y σNoise (xT, T)) '' X)
  ∫ γ : ℝ, (sSup ((fun xT ↦ gpPosteriorMean₀ k (appendObsPoint z (x, tNext))
    (appendObsVal y (μ + σ * γ)) σNoise (xT, T)) '' X) - c) * gaussianPDFReal 0 1 γ

/-- Unfolding equation for `acqKG`. -/
lemma acqKG_def (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ) :
    acqKG k X T σNoise z y x tNext =
      ∫ γ : ℝ, (sSup ((fun xT ↦ gpPosteriorMean₀ k (appendObsPoint z (x, tNext))
        (appendObsVal y (gpPosteriorMean₀ k z y σNoise (x, tNext) +
          gpPosteriorStd₀ k z σNoise (x, tNext) * γ)) σNoise (xT, T)) '' X) -
        sSup ((fun xT ↦ gpPosteriorMean₀ k z y σNoise (xT, T)) '' X)) *
        gaussianPDFReal 0 1 γ := by rfl

private lemma abs_sSup_image_sub_le {α : Type*} {X : Set α} {f g : α → ℝ} {ε : ℝ}
    (hX : X.Nonempty) (hf : BddAbove (f '' X)) (hg : BddAbove (g '' X))
    (hfg : ∀ x ∈ X, |f x - g x| ≤ ε) : |sSup (f '' X) - sSup (g '' X)| ≤ ε := by
  have hle : ∀ {f₁ f₂ : α → ℝ}, BddAbove (f₂ '' X) → (∀ x ∈ X, f₁ x - f₂ x ≤ ε) →
      sSup (f₁ '' X) - sSup (f₂ '' X) ≤ ε := fun {f₁ f₂} h2 hdiff ↦ by
    linarith [csSup_le (a := sSup (f₂ '' X) + ε) (hX.image f₁) fun _ ⟨x, hx, h⟩ ↦ by
      rw [← h]; linarith [le_csSup h2 ⟨x, hx, rfl⟩, hdiff x hx]]
  exact abs_le.mpr
    ⟨by linarith [hle (f₁ := g) hf fun x hx ↦ by linarith [(abs_le.mp (hfg x hx)).1]],
     hle hg fun x hx ↦ (abs_le.mp (hfg x hx)).2⟩

private lemma gpPosteriorMean₀_append_affine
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
  calc |∑ i : Fin m, u i * v i| ≤ ∑ i : Fin m, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, C * |v i| := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _)
    _ = C * ∑ i : Fin m, |v i| := by rw [← Finset.mul_sum]

/-- For any globally bounded kernel $k$, the maximum updated posterior mean weighted by
$\phi(\gamma)$ is integrable on $\mathbb{R}$. -/
theorem integrable_sup_gpPosteriorMean₀_mul_gaussianPDFReal
    {k : (E × τ) → (E × τ) → ℝ} {C : ℝ} (hkC : ∀ p q, |k p q| ≤ C)
    (X : Set E) (T : τ) (σNoise : ℝ) (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ) :
    Integrable (fun γ : ℝ ↦ sSup ((fun xT ↦ gpPosteriorMean₀ k (appendObsPoint z (x, tNext))
      (appendObsVal y (gpPosteriorMean₀ k z y σNoise (x, tNext) +
        gpPosteriorStd₀ k z σNoise (x, tNext) * γ)) σNoise (xT, T)) '' X) *
      gaussianPDFReal 0 1 γ) := by
  by_cases hX : X.Nonempty
  · set μ := gpPosteriorMean₀ k z y σNoise (x, tNext)
    set σ := gpPosteriorStd₀ k z σNoise (x, tNext)
    set M := (nuggetMatrix (gpGramMatrix k (appendObsPoint z (x, tNext))) (σNoise ^ 2))⁻¹
    set A : E → ℝ := fun xT ↦
      gpCrossCov k (appendObsPoint z (x, tNext)) (xT, T) ⬝ᵥ (M *ᵥ appendObsVal y μ)
    set B : E → ℝ := fun xT ↦
      gpCrossCov k (appendObsPoint z (x, tNext)) (xT, T) ⬝ᵥ (M *ᵥ Pi.single (Fin.last n) σ)
    set CA : ℝ := C * ∑ i : Fin (n + 1), |(M *ᵥ appendObsVal y μ) i|
    set CB : ℝ := C * ∑ i : Fin (n + 1), |(M *ᵥ Pi.single (Fin.last n) σ) i|
    have hA : ∀ xT, |A xT| ≤ CA := fun _ ↦
      abs_dotProduct_bounded_le fun i ↦ by rw [gpCrossCov_apply]; exact hkC _ _
    have hB : ∀ xT, |B xT| ≤ CB := fun _ ↦
      abs_dotProduct_bounded_le fun i ↦ by rw [gpCrossCov_apply]; exact hkC _ _
    have hCB0 : 0 ≤ CB := mul_nonneg ((abs_nonneg _).trans (hkC (x, tNext) (x, tNext)))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    set F : ℝ → ℝ := fun γ ↦ sSup ((fun xT ↦ gpPosteriorMean₀ k (appendObsPoint z (x, tNext))
      (appendObsVal y (μ + σ * γ)) σNoise (xT, T)) '' X)
    have hEq : ∀ xT γ, gpPosteriorMean₀ k (appendObsPoint z (x, tNext))
        (appendObsVal y (μ + σ * γ)) σNoise (xT, T) = A xT + B xT * γ := fun _ _ ↦ by
      rw [gpPosteriorMean₀_append_affine, gpPosteriorMean₀_def]
    have hpt : ∀ xT γ, |A xT + B xT * γ| ≤ CA + CB * |γ| := fun xT γ ↦
      (abs_add_le _ _).trans <| by
        rw [abs_mul]; linarith [hA xT, mul_le_mul_of_nonneg_right (hB xT) (abs_nonneg γ)]
    have hBdd : ∀ γ, BddAbove ((fun xT ↦ A xT + B xT * γ) '' X) := fun γ ↦
      ⟨CA + CB * |γ|, fun _ ⟨xT, _, h⟩ ↦ h ▸ (le_abs_self _).trans (hpt xT γ)⟩
    have hF_lip : LipschitzWith ⟨CB, hCB0⟩ F := LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ by
      simp only [Real.dist_eq, F, hEq]
      refine abs_sSup_image_sub_le hX (hBdd γ₁) (hBdd γ₂) fun xT _ ↦ ?_
      rw [show A xT + B xT * γ₁ - (A xT + B xT * γ₂) = B xT * (γ₁ - γ₂) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (hB xT) (abs_nonneg _)
    have hF_bound : ∀ γ, |F γ| ≤ CA + CB * |γ| := fun γ ↦ by
      simp only [F, hEq]; have ⟨x₀, hx₀⟩ := hX
      exact abs_le.mpr
        ⟨by linarith [le_csSup (hBdd γ) ⟨x₀, hx₀, rfl⟩, (abs_le.mp (hpt x₀ γ)).1],
         csSup_le (hX.image _) fun _ ⟨xT, _, h⟩ ↦ h ▸ (le_abs_self _).trans (hpt xT γ)⟩
    refine (((integrable_gaussianPDFReal 0 1).const_mul CA).add
        (integrable_abs_mul_gaussianPDFReal_zero_one.const_mul CB)).mono'
      (hF_lip.continuous.mul continuous_gaussianPDFReal_zero_one).aestronglyMeasurable
      (ae_of_all _ fun γ ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 γ)]
    linarith [mul_le_mul_of_nonneg_right (hF_bound γ) (gaussianPDFReal_nonneg 0 1 γ)]
  · rw [Set.not_nonempty_iff_eq_empty] at hX; subst hX; simp [Real.sSup_empty]

/-- **Proposition 4.3 (``, ``)**:
`2LEY` equals the Knowledge Gradient plus $\sup_{\tilde{\mathbf{x}} \in \mathcal{X}}
\mu_n(\tilde{\mathbf{x}}, T)$. -/
theorem acq2LEY_eq_acqKG_add_sSup
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ)
    (hint : Integrable (fun γ : ℝ ↦ sSup ((fun xT ↦ gpPosteriorMean₀ k
      (appendObsPoint z (x, tNext)) (appendObsVal y (gpPosteriorMean₀ k z y σNoise (x, tNext) +
        gpPosteriorStd₀ k z σNoise (x, tNext) * γ)) σNoise (xT, T)) '' X) *
      gaussianPDFReal 0 1 γ)) :
    acq2LEY k X T σNoise z y x tNext = acqKG k X T σNoise z y x tNext +
      sSup ((fun xT ↦ gpPosteriorMean₀ k z y σNoise (xT, T)) '' X) := by
  set c := sSup ((fun xT ↦ gpPosteriorMean₀ k z y σNoise (xT, T)) '' X)
  have hsub : acqKG k X T σNoise z y x tNext = acq2LEY k X T σNoise z y x tNext - c := by
    rw [acqKG_def, acq2LEY_eq_integral_sup_gpPosteriorMean₀]; simp_rw [sub_mul]
    rw [integral_sub hint ((integrable_gaussianPDFReal 0 1).const_mul c),
      integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
  linarith

/-- The difference $\alpha_{\mathrm{2LEY}} - \alpha_{\mathrm{KG}}$ equals the
$\mathbf{x}$-independent constant $\sup_{\tilde{\mathbf{x}} \in \mathcal{X}}
\mu_n(\tilde{\mathbf{x}}, T)$. -/
theorem acq2LEY_sub_acqKG_eq_sSup
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ)
    (hint : Integrable (fun γ : ℝ ↦ sSup ((fun xT ↦ gpPosteriorMean₀ k
      (appendObsPoint z (x, tNext)) (appendObsVal y (gpPosteriorMean₀ k z y σNoise (x, tNext) +
        gpPosteriorStd₀ k z σNoise (x, tNext) * γ)) σNoise (xT, T)) '' X) *
      gaussianPDFReal 0 1 γ)) :
    acq2LEY k X T σNoise z y x tNext - acqKG k X T σNoise z y x tNext =
      sSup ((fun xT ↦ gpPosteriorMean₀ k z y σNoise (xT, T)) '' X) := by
  linarith [acq2LEY_eq_acqKG_add_sSup k X T σNoise z y x tNext hint]

/-- **Proposition 4.3 Maximizer Equivalence (``)**:
$\alpha_{\mathrm{2LEY}}$ and $\alpha_{\mathrm{KG}}$ share the exact same maximizers on
$\mathcal{X}$. -/
theorem isMaxOn_acq2LEY_iff_isMaxOn_acqKG
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (tNext : τ) (xStar : E)
    (hint : ∀ x : E, Integrable (fun γ : ℝ ↦ sSup ((fun xT ↦ gpPosteriorMean₀ k
      (appendObsPoint z (x, tNext)) (appendObsVal y (gpPosteriorMean₀ k z y σNoise (x, tNext) +
        gpPosteriorStd₀ k z σNoise (x, tNext) * γ)) σNoise (xT, T)) '' X) *
      gaussianPDFReal 0 1 γ)) :
    IsMaxOn (fun x ↦ acq2LEY k X T σNoise z y x tNext) X xStar ↔
      IsMaxOn (fun x ↦ acqKG k X T σNoise z y x tNext) X xStar := by
  simp only [IsMaxOn, IsMaxFilter, eventually_principal]
  constructor <;> intro h x hx <;>
    linarith [h x hx, acq2LEY_eq_acqKG_add_sSup k X T σNoise z y x tNext (hint x),
      acq2LEY_eq_acqKG_add_sSup k X T σNoise z y xStar tNext (hint xStar)]

/-- Unconditional Proposition 4.3 offset identity for `productSEKernel`. -/
theorem acq2LEY_eq_acqKG_add_sSup_productSEKernel
    [Norm E] [Sub E] (θx θt : ℝ) (X : Set E) (T σNoise : ℝ)
    (z : Fin n → E × ℝ) (y : Fin n → ℝ) (x : E) (tNext : ℝ) :
    acq2LEY (productSEKernel θx θt) X T σNoise z y x tNext =
      acqKG (productSEKernel θx θt) X T σNoise z y x tNext +
        sSup ((fun xT ↦ gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (xT, T)) '' X) :=
  acq2LEY_eq_acqKG_add_sSup (productSEKernel θx θt) X T σNoise z y x tNext <|
    integrable_sup_gpPosteriorMean₀_mul_gaussianPDFReal (C := 1)
      (abs_productSEKernel_le_one θx θt) X T σNoise z y x tNext

/-- Unconditional Proposition 4.3 maximizer equivalence for `productSEKernel`. -/
theorem isMaxOn_acq2LEY_iff_isMaxOn_acqKG_productSEKernel
    [Norm E] [Sub E] (θx θt : ℝ) (X : Set E) (T σNoise : ℝ)
    (z : Fin n → E × ℝ) (y : Fin n → ℝ) (tNext : ℝ) (xStar : E) :
    IsMaxOn (fun x ↦ acq2LEY (productSEKernel θx θt) X T σNoise z y x tNext) X xStar ↔
      IsMaxOn (fun x ↦ acqKG (productSEKernel θx θt) X T σNoise z y x tNext) X xStar :=
  isMaxOn_acq2LEY_iff_isMaxOn_acqKG (productSEKernel θx θt) X T σNoise z y tNext xStar fun x ↦
    integrable_sup_gpPosteriorMean₀_mul_gaussianPDFReal (C := 1)
      (abs_productSEKernel_le_one θx θt) X T σNoise z y x tNext

end KnowledgeGradientEquivalence

/-! ### 2. Proposition 4.4: Exact Block-Diagonal Decoupling -/

section ExactDecoupling

variable {E τ : Type*} {n : ℕ}

private def blockDiagAppend (A : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases d (fun _ ↦ 0) j)
    (fun i' ↦ Fin.lastCases 0 (fun j' ↦ A i' j') j) i

private lemma blockDiagAppend_mul (A B : Matrix (Fin n) (Fin n) ℝ) (d₁ d₂ : ℝ) :
    blockDiagAppend A d₁ * blockDiagAppend B d₂ = blockDiagAppend (A * B) (d₁ * d₂) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [blockDiagAppend, Matrix.mul_apply, Fin.sum_univ_castSucc]

private lemma blockDiagAppend_one : blockDiagAppend (1 : Matrix (Fin n) (Fin n) ℝ) 1 = 1 := by
  ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [blockDiagAppend]
  · simp [blockDiagAppend, Matrix.one_apply_ne (Fin.castSucc_ne_last j').symm]
  · simp [blockDiagAppend, Matrix.one_apply_ne (Fin.castSucc_ne_last i')]
  · by_cases h : i' = j' <;> simp [blockDiagAppend, Matrix.one_apply, h]

private lemma blockDiagAppend_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (d : ℝ)
    (v : Fin n → ℝ) (c : ℝ) :
    blockDiagAppend A d *ᵥ appendObsVal v c = appendObsVal (A *ᵥ v) (d * c) := by
  ext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
    simp [blockDiagAppend, mulVec, dotProduct, Fin.sum_univ_castSucc]

private lemma inv_blockDiagAppend {A : Matrix (Fin n) (Fin n) ℝ} {d : ℝ}
    (hA : IsUnit A.det) (hd : d ≠ 0) :
    (blockDiagAppend A d)⁻¹ = blockDiagAppend A⁻¹ d⁻¹ :=
  Matrix.inv_eq_left_inv <| by
    rw [blockDiagAppend_mul, nonsing_inv_mul _ hA, inv_mul_cancel₀ hd, blockDiagAppend_one]

private lemma nuggetMatrix_gpGramMatrix_append_eq_blockDiagAppend
    {k : (E × τ) → (E × τ) → ℝ} {z : Fin n → E × τ} {pNew : E × τ}
    (hcov₁ : ∀ i : Fin n, k (z i) pNew = 0) (hcov₂ : ∀ i : Fin n, k pNew (z i) = 0)
    (σNoise : ℝ) :
    nuggetMatrix (gpGramMatrix k (appendObsPoint z pNew)) (σNoise ^ 2) =
      blockDiagAppend (nuggetMatrix (gpGramMatrix k z) (σNoise ^ 2))
        (k pNew pNew + σNoise ^ 2) := by
  ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [nuggetMatrix_apply, gpGramMatrix_apply, blockDiagAppend]
  · simp [nuggetMatrix_apply, gpGramMatrix_apply, blockDiagAppend, hcov₂ j',
      Matrix.one_apply_ne (Fin.castSucc_ne_last j').symm]
  · simp [nuggetMatrix_apply, gpGramMatrix_apply, blockDiagAppend, hcov₁ i',
      Matrix.one_apply_ne (Fin.castSucc_ne_last i')]
  · by_cases h : i' = j' <;>
      simp [nuggetMatrix_apply, gpGramMatrix_apply, blockDiagAppend, Matrix.one_apply, h]

/-- **Proposition 4.4 Posterior Mean Decoupling (``)**:
under zero cross-covariance of $p_{n+1}$ with past observations and $p_T$,
$\mu_{n,1}(\tilde{\mathbf{x}}, T) = \mu_n(\tilde{\mathbf{x}}, T)$ for every $y_{n+1}$. -/
theorem gpPosteriorMean₀_append_eq_of_zero_cov
    {k : (E × τ) → (E × τ) → ℝ} {z : Fin n → E × τ} {pNew pT : E × τ} {σNoise : ℝ}
    (hcov₁ : ∀ i : Fin n, k (z i) pNew = 0) (hcov₂ : ∀ i : Fin n, k pNew (z i) = 0)
    (hcovT : k pNew pT = 0) (hK : IsUnit (nuggetMatrix (gpGramMatrix k z) (σNoise ^ 2)).det)
    (hd : k pNew pNew + σNoise ^ 2 ≠ 0) (y : Fin n → ℝ) (yNew : ℝ) :
    gpPosteriorMean₀ k (appendObsPoint z pNew) (appendObsVal y yNew) σNoise pT =
      gpPosteriorMean₀ k z y σNoise pT := by
  rw [gpPosteriorMean₀_def, gpPosteriorMean₀_def,
    nuggetMatrix_gpGramMatrix_append_eq_blockDiagAppend hcov₁ hcov₂ σNoise,
    inv_blockDiagAppend hK hd, blockDiagAppend_mulVec]
  simp [dotProduct, Fin.sum_univ_castSucc, gpCrossCov_apply, hcovT]

/-- **Proposition 4.4 Posterior Variance Decoupling (``)**:
under zero cross-covariance of $p_{n+1}$ with past observations and $p_T$,
$\sigma_{n,1}^2(\tilde{\mathbf{x}}, T) = \sigma_n^2(\tilde{\mathbf{x}}, T)$. -/
theorem gpPosteriorVar₀_append_eq_of_zero_cov
    {k : (E × τ) → (E × τ) → ℝ} {z : Fin n → E × τ} {pNew pT : E × τ} {σNoise : ℝ}
    (hcov₁ : ∀ i : Fin n, k (z i) pNew = 0) (hcov₂ : ∀ i : Fin n, k pNew (z i) = 0)
    (hcovT : k pNew pT = 0) (hK : IsUnit (nuggetMatrix (gpGramMatrix k z) (σNoise ^ 2)).det)
    (hd : k pNew pNew + σNoise ^ 2 ≠ 0) :
    gpPosteriorVar₀ k (appendObsPoint z pNew) σNoise pT = gpPosteriorVar₀ k z σNoise pT := by
  have hkT : gpCrossCov k (appendObsPoint z pNew) pT = appendObsVal (gpCrossCov k z pT) 0 := by
    ext i
    exact Fin.lastCases (by simp [gpCrossCov_apply, hcovT]) (fun _ ↦ by simp [gpCrossCov_apply]) i
  rw [gpPosteriorVar₀_eq, gpPosteriorVar₀_eq, hkT,
    nuggetMatrix_gpGramMatrix_append_eq_blockDiagAppend hcov₁ hcov₂ σNoise,
    inv_blockDiagAppend hK hd, blockDiagAppend_mulVec]
  simp [dotProduct, Fin.sum_univ_castSucc]

/-- **Proposition 4.4 Two-Step Lookahead Exact Decoupling (``)**:
under zero cross-covariance of $(\mathbf{x}, t_{n+1})$ with past observations and horizon points
$(\tilde{\mathbf{x}}, T)$ for $\tilde{\mathbf{x}} \in \mathcal{X}$, the two-step lookahead
acquisition equals $\sup_{\tilde{\mathbf{x}} \in \mathcal{X}} \upsilon_n(\tilde{\mathbf{x}}, T)$.
-/
theorem twoStepLookaheadAcq_eq_sSup_of_zero_cov
    {k : (E × τ) → (E × τ) → ℝ} {z : Fin n → E × τ} {X : Set E} {T tNext : τ}
    {x : E} {σNoise : ℝ} (h : ℝ → ℝ) (y : Fin n → ℝ)
    (hcov₁ : ∀ i : Fin n, k (z i) (x, tNext) = 0) (hcov₂ : ∀ i : Fin n, k (x, tNext) (z i) = 0)
    (hcovT : ∀ xT ∈ X, k (x, tNext) (xT, T) = 0)
    (hK : IsUnit (nuggetMatrix (gpGramMatrix k z) (σNoise ^ 2)).det)
    (hd : k (x, tNext) (x, tNext) + σNoise ^ 2 ≠ 0) :
    twoStepLookaheadAcq k X T σNoise h z y x tNext =
      sSup ((fun xT ↦ gpValueFunction k z y σNoise h (xT, T)) '' X) := by
  have hmax : ∀ yNext : ℝ, maxHorizonValue k X T σNoise h z y x tNext yNext =
      sSup ((fun xT ↦ gpValueFunction k z y σNoise h (xT, T)) '' X) := fun yNext ↦ by
    rw [maxHorizonValue_def]; congr 1; refine image_congr fun xT hxT ↦ ?_
    simp only [gpValueFunction_def, gpPosteriorStd₀_eq_sqrt]
    rw [gpPosteriorMean₀_append_eq_of_zero_cov hcov₁ hcov₂ (hcovT xT hxT) hK hd,
      gpPosteriorVar₀_append_eq_of_zero_cov hcov₁ hcov₂ (hcovT xT hxT) hK hd]
  rw [twoStepLookaheadAcq_def]; simp_rw [hmax]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]

end ExactDecoupling

end Papers.arxiv_2105_09824
