module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v3),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09959.LinearRiskBasic

import PaperLib.Analysis.Matrix.RayleighBound

/-!
# Gelbrich Risk of Linear Portfolio Loss Functions and Worst-Case Moments

Formalization of Section 4.2 (Theorem 5, Corollary 4 repaired, Proposition 6) and their proofs in
Appendix C of Nguyen, Shafiee, Filipović, and Kuhn, *"Mean-Covariance Robust Risk Measurement"*
(`arXiv:2112.09959v3`), proved under standard Lean axioms.

## Main declarations

- `worstCaseRisk_linear_gelbrich`, `worstCaseRisk_linear_wasserstein_gaussian`,
  `worstCaseRisk_linear_wasserstein_generated`,
  `worstCaseRisk_linear_wasserstein_generatedStructural`: **Theorem 5 (`theorem:meanstd`)**.
- `worstCaseMoments_linear_gelbrich`: **Proposition 6 (`prop:WC`)**.
- `exists_minimizer_portfolioLinearGelbrichObj`,
  `existsUnique_minimizer_portfolioLinearGelbrichObj`,
  `tendsto_minimizer_equalWeight`,
  `tendsto_minimizer_gelbrichRisk_equalWeight`: **Corollary 4 (`corol:1/N`, repaired)**.

## Source correspondence

- `theorem:meanstd` (`arxiv.tex:640–648, 1879–1950`): `worstCaseRisk_linear_gelbrich`,
  `worstCaseRisk_linear_wasserstein_gaussian`, `worstCaseRisk_linear_wasserstein_generated`,
  `worstCaseRisk_linear_wasserstein_generatedStructural`.
- `corol:1/N` (`arxiv.tex:671–674, 1965–1971`):
  `exists_minimizer_portfolioLinearGelbrichObj`,
  `existsUnique_minimizer_portfolioLinearGelbrichObj`,
  `tendsto_minimizer_equalWeight`, `tendsto_minimizer_gelbrichRisk_equalWeight`.
- `prop:WC` (`arxiv.tex:679–686, 1974–2011`): `worstCaseMoments_linear_gelbrich`.

## Formalization notes

- **Corollary 4 (`corol:1/N`, `arxiv.tex:671–674, 1965–1971`; see `README.md` Note 6)**: On an
  unbounded closed subset `Ω ⊆ {w | ∑ i, w_i = 1}`, coercivity at finite radius requires
  `ρ > ‖μHat‖ / √(1 + α²)`, and uniqueness of the finite-`ρ` minimizer requires `Convex ℝ Ω`.
  Convergence of every family of minimizers to `(1/n) e` as `ρ → +∞` holds without convexity of
  `Ω`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

section LinearGelbrichRisk

variable {n : ℕ}

private lemma add_smul_one_posDef {SHat : Matrix (Fin n) (Fin n) ℝ}
    (hSHat : SHat.PosSemidef) {c : ℝ} (hc : 0 < c) :
    (SHat + c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]; ext i j
    have hij : SHat i j = SHat j i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hSHat.isHermitian.eq j) i
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, hij]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h1 : 0 ≤ x ⬝ᵥ SHat *ᵥ x := by
      simpa only [star_trivial] using hSHat.dotProduct_mulVec_nonneg x
    have h2 : 0 < x ⬝ᵥ x := by
      by_contra hle
      have h0 : x ⬝ᵥ x ≤ 0 := not_lt.mp hle
      have hnn : 0 ≤ x ⬝ᵥ x := by simpa only [star_trivial] using dotProduct_self_star_nonneg x
      have heq0 : ∑ i, x i * x i = 0 := le_antisymm h0 hnn
      have hx0 : x = 0 := funext fun i ↦ sq_eq_zero_iff.mp (by
        simpa [sq] using (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (x k)).mp heq0
          i (Finset.mem_univ i))
      exact hx hx0
    linarith [mul_pos hc h2]

private lemma structuredChebyshev_linear_bddAbove
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStableAmbiguitySet S)
    (hQ₀ : ∃ Q₀ ∈ S, TauCeti.covMatrix Q₀ ≠ 0)
    {R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hLaw : IsLawInvariantFamily (M2 n) R)
    (hR : ∀ Q ∈ S, IsTranslationInvariantRisk Q (R Q) ∧ IsPosHomogeneousRisk Q (R Q))
    (hbdd : BddAbove (intrinsicStandardRiskSet S R))
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (w : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) '' structuredChebyshevSet S μ S₀) := by
  by_cases hzero : ⟪w, S₀.toEuclideanLin w⟫ = 0
  · refine ⟨-⟪μ, w⟫, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    have hQM2 : Q ∈ M2 n := hS.subset_M2 hQ.1
    have _ := hQM2.1
    have hint_sq : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ⟪w, ξ - μ⟫ ^ 2) Q := by
      have hlp : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ⟪w, ξ - μ⟫) 2 Q := by
        have hfn : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ⟪w, ξ - μ⟫) =
            fun ξ ↦ ⟪w, ξ⟫ - ⟪w, μ⟫ := by ext ξ; rw [inner_sub_right]
        rw [hfn]; exact ((innerSL ℝ w).comp_memLp' hQM2.2).sub (memLp_const _)
      have hm : Integrable (fun ξ ↦ ⟪w, ξ - μ⟫ * ⟪w, ξ - μ⟫) Q := hlp.integrable_mul hlp
      simpa only [sq] using hm
    have hint0 : ∫ ξ, ⟪w, ξ - μ⟫ ^ 2 ∂Q = 0 := by
      have hm := integral_inner_sub_sq_eq_of_mem_M2 hQM2 w
      rwa [hQ.2.1, hQ.2.2, hzero] at hm
    have hae : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ -⟪w, ξ⟫) =ᵐ[Q] fun _ ↦ -⟪μ, w⟫ := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        hint_sq).mp hint0] with ξ hξ
      have h0 : ⟪w, ξ - μ⟫ = 0 := sq_eq_zero_iff.mp hξ
      rw [inner_sub_right] at h0; linarith [real_inner_comm μ w]
    dsimp only
    rw [hLaw Q hQM2 Q hQM2 _ _ (by fun_prop) measurable_const (Measure.map_congr hae)]
    have htr := (hR Q hQ.1).1 (fun _ ↦ 0) (memLp_const _) (-⟪μ, w⟫)
    simp only [zero_add] at htr
    rw [htr, (hR Q hQ.1).2.map_zero, zero_add]
  · have hpos : 0 < ⟪w, S₀.toEuclideanLin w⟫ :=
      lt_of_le_of_ne (inner_posSemidef_nonneg_of_psd hS₀ w) (Ne.symm hzero)
    set s := Real.sqrt ⟪w, S₀.toEuclideanLin w⟫
    have hs : 0 < s := Real.sqrt_pos.mpr hpos
    have himg := image_structuredChebyshevSet_eq_intrinsicStandardRiskSet hS hQ₀ hLaw μ hS₀ hpos
    rcases hbdd with ⟨M, hM⟩
    refine ⟨-⟪μ, w⟫ + s * M, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    have hQM2 : Q ∈ M2 n := hS.subset_M2 hQ.1
    have _ := hQM2.1
    have hfn : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ -⟪w, ξ⟫) =
        fun ξ ↦ s * (-⟪w, ξ - μ⟫ / s) + (-⟪μ, w⟫) := by
      ext ξ; rw [inner_sub_right, real_inner_comm μ w]; field_simp [hs.ne']; ring
    have hlp_in : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ -⟪w, ξ - μ⟫ / s) 2 Q := by
      have hpt : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ -⟪w, ξ - μ⟫ / s) =
          fun ξ ↦ (-s⁻¹) * (⟪w, ξ⟫ - ⟪w, μ⟫) := by
        ext ξ; rw [inner_sub_right]; ring
      rw [hpt]
      exact (((innerSL ℝ w).comp_memLp' hQM2.2).sub (memLp_const _)).const_mul (-s⁻¹)
    dsimp only
    rw [hfn, (hR Q hQ.1).1 _ (hlp_in.const_mul s) (-⟪μ, w⟫), (hR Q hQ.1).2 _ hlp_in s hs.le]
    have hmem_T : R Q (fun ξ ↦ -⟪w, ξ - μ⟫ / s) ∈ intrinsicStandardRiskSet S R := by
      rw [← himg]; exact ⟨Q, hQ, rfl⟩
    nlinarith [hM hmem_T]

/-- **Theorem 5 (`theorem:meanstd`) — Gelbrich risk of linear loss functions**:
if `{R Q}` is a law-invariant family of translation-invariant, positive-homogeneous risk measures
on `M2 n`, `S` is a stable structural ambiguity set containing a non-degenerate distribution, and
its intrinsic standard risk coefficient `α = intrinsicStandardRiskCoeff S R` satisfies `0 ≤ α` (and
boundedness of `intrinsicStandardRiskSet S R`), then for every `ρ ≥ 0`, `μHat ∈ ℝ^n`,
`SHat ∈ S_+^n`, and portfolio `w ∈ ℝ^n`,
`sup_{Q ∈ G_ρ(μHat, SHat)} R_Q(-⟪w, ξ⟫) = -⟪μHat, w⟫ + α √⟪w, SHat w⟫ + ρ √(1 + α²) ‖w‖`. -/
theorem worstCaseRisk_linear_gelbrich
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStableAmbiguitySet S)
    (hQ₀ : ∃ Q₀ ∈ S, TauCeti.covMatrix Q₀ ≠ 0)
    {R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hLaw : IsLawInvariantFamily (M2 n) R)
    (hR : ∀ Q ∈ S, IsTranslationInvariantRisk Q (R Q) ∧ IsPosHomogeneousRisk Q (R Q))
    (hbdd : BddAbove (intrinsicStandardRiskSet S R)) (hα_nn : 0 ≤ intrinsicStandardRiskCoeff S R)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) '' gelbrichAmbiguitySet S ρ μHat SHat) =
      -⟪μHat, w⟫ + intrinsicStandardRiskCoeff S R * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ +
        ρ * Real.sqrt (1 + intrinsicStandardRiskCoeff S R ^ 2) * ‖w‖ := by
  set α := intrinsicStandardRiskCoeff S R
  set target := -⟪μHat, w⟫ + α * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ +
    ρ * Real.sqrt (1 + α ^ 2) * ‖w‖
  have hQ_wit : ∃ Q_wit, Q_wit ∈ gelbrichAmbiguitySet S ρ μHat SHat := by
    obtain ⟨Q_wit, hQ_wit⟩ := nonempty_structuredChebyshevSet_of_stable hS hQ₀ μHat hSHat
    exact ⟨Q_wit, hQ_wit.1, mem_meanCovBall_iff.mpr
      ⟨hQ_wit.2.2 ▸ hSHat, by rw [hQ_wit.2.1, hQ_wit.2.2, gelbrichDist_self μHat hSHat]; exact hρ⟩⟩
  have hmem_risk : ∀ (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ},
      S₀.PosSemidef →
      sSup ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) '' structuredChebyshevSet S μ S₀) =
        -⟪μ, w⟫ + α * Real.sqrt ⟪w, S₀.toEuclideanLin w⟫ := fun μ S₀ hS₀ ↦
    sSup_linear_structuredChebyshevSet hS hQ₀ hLaw hR hbdd μ hS₀ w
  have hub : ∀ Q ∈ gelbrichAmbiguitySet S ρ μHat SHat, R Q (fun ξ ↦ -⟪w, ξ⟫) ≤ target := by
    intro Q ⟨hQS, hS_psd, hgb⟩
    have hmem_C : Q ∈ structuredChebyshevSet S (∫ x, x ∂Q) (TauCeti.covMatrix Q) :=
      ⟨hQS, rfl, rfl⟩
    have hle1 : R Q (fun ξ ↦ -⟪w, ξ⟫) ≤
        -⟪∫ x, x ∂Q, w⟫ + α * Real.sqrt ⟪w, (TauCeti.covMatrix Q).toEuclideanLin w⟫ := by
      rw [← hmem_risk _ hS_psd]
      exact le_csSup (structuredChebyshev_linear_bddAbove hS hQ₀ hLaw hR hbdd _ hS_psd w)
        ⟨Q, hmem_C, rfl⟩
    exact hle1.trans (linear_gelbrich_moment_upper hS_psd hSHat hα_nn hgb w)
  have hle_sup : sSup ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) '' gelbrichAmbiguitySet S ρ μHat SHat) ≤
      target := by
    obtain ⟨Q_wit, hQ_wit⟩ := hQ_wit
    exact csSup_le ⟨_, mem_image_of_mem _ hQ_wit⟩ (by rintro _ ⟨Q, hQ, rfl⟩; exact hub Q hQ)
  refine le_antisymm hle_sup ?_
  by_cases hw : w = 0
  · subst hw
    obtain ⟨Q_wit, hQ_wit⟩ := hQ_wit
    have hle := le_csSup ⟨target, by rintro _ ⟨Q, hQ, rfl⟩; exact hub Q hQ⟩
      (mem_image_of_mem (fun Q ↦ R Q (fun ξ ↦ -⟪(0 : EuclideanSpace ℝ (Fin n)), ξ⟫)) hQ_wit)
    have _ : IsProbabilityMeasure Q_wit := (hS.subset_M2 hQ_wit.1).1
    have h0 : R Q_wit (fun ξ ↦ -⟪(0 : EuclideanSpace ℝ (Fin n)), ξ⟫) = 0 := by
      have hfn : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          -⟪(0 : EuclideanSpace ℝ (Fin n)), ξ⟫) = fun _ ↦ 0 := by ext ξ; simp
      rw [hfn]; exact (hR Q_wit hQ_wit.1).2.map_zero
    have ht0 : target = 0 := by dsimp [target]; simp
    rwa [h0, ← ht0] at hle
  · have : NeZero n := ⟨fun hn0 ↦ hw (by subst hn0; exact Subsingleton.elim w 0)⟩
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hw_cov_nn : 0 ≤ ⟪w, SHat.toEuclideanLin w⟫ := inner_posSemidef_nonneg_of_psd hSHat w
    rcases eq_or_lt_of_le hw_cov_nn with hzero_w | hwS_pos
    · have hzero_w' : ⟪w, SHat.toEuclideanLin w⟫ = 0 := hzero_w.symm
      by_cases hρ0 : ρ = 0
      · subst hρ0
        have hcheb_eq : sSup ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) ''
            structuredChebyshevSet S μHat SHat) = target := by
          rw [hmem_risk μHat hSHat]
          dsimp [target]; rw [hzero_w', Real.sqrt_zero, mul_zero, add_zero, zero_mul,
            zero_mul, add_zero]
        have hsub : structuredChebyshevSet S μHat SHat ⊆ gelbrichAmbiguitySet S 0 μHat SHat := by
          rw [gelbrichAmbiguitySet_zero_eq_structuredChebyshevSet S μHat hSHat]
        rw [← hcheb_eq]
        obtain ⟨Q_c, hQ_c⟩ := nonempty_structuredChebyshevSet_of_stable hS hQ₀ μHat hSHat
        exact csSup_le_csSup ⟨target, by rintro _ ⟨Q, hQ, rfl⟩; exact hub Q hQ⟩
          ⟨_, mem_image_of_mem _ hQ_c⟩ (image_mono hsub)
      · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
        have hG_bdd : BddAbove ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) ''
            gelbrichAmbiguitySet S ρ μHat SHat) :=
          ⟨target, by rintro _ ⟨Q, hQ, rfl⟩; exact hub Q hQ⟩
        let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
        have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
        have happrox : ∀ k : ℕ,
            target - (1 + α) * ‖w‖ * ε k ≤
              sSup ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) '' gelbrichAmbiguitySet S ρ μHat SHat) := by
          intro k
          let r_k : ℝ := min (ρ / 2) (ε k)
          have hrk_pos : 0 < r_k := lt_min (by positivity) (hε_pos k)
          have hrk_le_ρ : r_k ≤ ρ / 2 := min_le_left _ _
          have hrk_le_ε : r_k ≤ ε k := min_le_right _ _
          let δ_k : ℝ := r_k ^ 2 / (4 * (SHat.trace + 1))
          have hS_tr_nn : 0 ≤ SHat.trace := hSHat.trace_nonneg
          have hδk_pos : 0 < δ_k := div_pos (sq_pos_of_pos hrk_pos) (by linarith)
          let SHatk : Matrix (Fin n) (Fin n) ℝ :=
            SHat + (δ_k / (n + 1 : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)
          let ρk : ℝ := ρ - r_k
          have hρk_pos : 0 < ρk := by dsimp [ρk]; linarith
          have hSHatk_pd : SHatk.PosDef := add_smul_one_posDef hSHat (by positivity)
          have hwSk_pos : 0 < ⟪w, SHatk.toEuclideanLin w⟫ := by
            have hmin := Matrix.IsHermitian.minEigenvalue_mul_norm_sq_le_re_inner
              hSHatk_pd.isHermitian w
            rw [RCLike.re_to_real] at hmin
            exact lt_of_lt_of_le (mul_pos (Matrix.PosDef.minEigenvalue_pos hSHatk_pd)
              (sq_pos_of_pos hw_pos)) hmin
          let μk := worstCaseMean μHat α ρk w
          let Sk := worstCaseCov SHatk α ρk w
          obtain ⟨hSk_psd, hgb_k_sq, hwSk_eq⟩ :=
            gelbrichDistSq_worstCase μHat hSHatk_pd.posSemidef hα_nn hρk_pos.le hw hwSk_pos
          have hgb_k : gelbrichDist μk μHat Sk SHatk ≤ ρk := by
            rw [gelbrichDist_def, hgb_k_sq, Real.sqrt_sq hρk_pos.le]
          have hgb_pert : gelbrichDist μHat μHat SHatk SHat ≤ r_k := by
            rw [gelbrichDist_def, Real.sqrt_le_iff]
            refine ⟨hrk_pos.le, ?_⟩
            have hCblk : (Matrix.fromBlocks SHatk SHat SHatᵀ SHat).PosSemidef := by
              have hdecomp : Matrix.fromBlocks SHatk SHat SHatᵀ SHat =
                  Matrix.fromBlocks SHat SHat SHatᵀ SHat +
                    Matrix.fromBlocks ((δ_k / (n + 1 : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ))
                      0 0 0 := by
                ext (i | i) (j | j) <;> simp [SHatk]
              have hSblk : (Matrix.fromBlocks SHat SHat SHatᵀ SHat).PosSemidef := by
                have hfac : Matrix.fromBlocks SHat SHat SHatᵀ SHat =
                    (Matrix.fromBlocks (CFC.sqrt SHat) 0 (CFC.sqrt SHat) 0) *
                      (Matrix.fromBlocks (CFC.sqrt SHat) 0 (CFC.sqrt SHat) 0)ᴴ := by
                  have hlt : (CFC.sqrt SHat)ᵀ = CFC.sqrt SHat :=
                    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg SHat)).isHermitian.eq
                  have hSHat_t : SHatᵀ = SHat := hSHat.isHermitian.eq
                  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
                    Matrix.transpose_zero, Matrix.fromBlocks_multiply]
                  simp [hlt, CFC.sqrt_mul_sqrt_self SHat hSHat.nonneg, hSHat_t]
                rw [hfac]; exact Matrix.posSemidef_self_mul_conjTranspose _
              have hEblk : (Matrix.fromBlocks
                  ((δ_k / (n + 1 : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ))
                  (0 : Matrix (Fin n) (Fin n) ℝ) 0 0).PosSemidef := by
                rw [Matrix.posSemidef_iff_dotProduct_mulVec]
                refine ⟨?_, fun x ↦ ?_⟩
                · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
                  ext (i | i) (j | j) <;>
                    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
                      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
                      smul_eq_mul, Matrix.one_apply, Matrix.zero_apply]
                  · by_cases hij : i = j <;> simp [hij, Ne.symm]
                  all_goals rfl
                · simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Matrix.mulVec,
                    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
                    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
                    zero_mul, Finset.sum_const_zero, add_zero, Matrix.smul_apply,
                    Matrix.one_apply, smul_eq_mul, mul_zero]
                  refine Finset.sum_nonneg fun i _ ↦ ?_
                  calc 0 ≤ (δ_k / (↑n + 1)) * (x (Sum.inl i) * x (Sum.inl i)) :=
                        mul_nonneg (by positivity) (mul_self_nonneg _)
                    _ = x (Sum.inl i) * ∑ j, (δ_k / (↑n + 1) * if i = j then 1 else 0) *
                          x (Sum.inl j) := by
                        rw [Finset.sum_eq_single i
                          (fun j _ hji ↦ by simp [hji.symm])
                          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
                        simp; ring
              rw [hdecomp]; exact hSblk.add hEblk
            have hsdp := MeasureTheory.abs_trace_le_trace_sqrt_of_posSemidef_fromBlocks hCblk
            have htr_le : (CFC.sqrt (CFC.sqrt SHatk * SHat * CFC.sqrt SHatk)).trace ≥ SHat.trace :=
              (le_abs_self SHat.trace).trans hsdp
            have htr_SHatk : SHatk.trace ≤ SHat.trace + δ_k := by
              dsimp [SHatk]; rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
                Fintype.card_fin]
              have hdiv : (n : ℝ) * (δ_k / ((n : ℝ) + 1)) ≤ δ_k := by
                rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                nlinarith [hδk_pos.le]
              linarith
            have hsq_le : gelbrichDistSq μHat μHat SHatk SHat ≤ δ_k := by
              rw [gelbrichDistSq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
              linarith
            refine hsq_le.trans ?_
            dsimp [δ_k]
            have h4 : (4 : ℝ) * (SHat.trace + 1) ≥ 4 := by linarith
            calc r_k ^ 2 / (4 * (SHat.trace + 1)) ≤ r_k ^ 2 / 4 :=
                  div_le_div_of_nonneg_left (sq_nonneg r_k) (by norm_num) h4
              _ ≤ r_k ^ 2 := by nlinarith [sq_nonneg r_k]
          have hgb_le : gelbrichDist μk μHat Sk SHat ≤ ρ :=
            (gelbrichDist_triangle hSk_psd hSHatk_pd.posSemidef hSHat).trans (by linarith)
          have hsub_C : structuredChebyshevSet S μk Sk ⊆ gelbrichAmbiguitySet S ρ μHat SHat :=
            fun Q ⟨hQS, hQm, hQc⟩ ↦
              ⟨hQS, mem_meanCovBall_iff.mpr ⟨hQc ▸ hSk_psd, by rwa [hQm, hQc]⟩⟩
          obtain ⟨Q_witC, hQ_witC⟩ := nonempty_structuredChebyshevSet_of_stable hS hQ₀ μk hSk_psd
          have hC_ne : ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) ''
              structuredChebyshevSet S μk Sk).Nonempty := ⟨_, mem_image_of_mem _ hQ_witC⟩
          have hk_le := (hmem_risk μk hSk_psd).symm.le.trans
            (csSup_le_csSup hG_bdd hC_ne (image_mono hsub_C))
          have h1a : 0 < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
          have hmu_inner : -⟪μk, w⟫ = -⟪μHat, w⟫ + ρk / Real.sqrt (1 + α ^ 2) * ‖w‖ := by
            dsimp only [μk]; rw [worstCaseMean_def]
            rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
              real_inner_self_eq_norm_sq]
            have hw_ne : ‖w‖ ≠ 0 := hw_pos.ne'
            have h1a_ne : Real.sqrt (1 + α ^ 2) ≠ 0 := h1a.ne'
            field_simp; ring
          have hs_inner : Real.sqrt ⟪w, Sk.toEuclideanLin w⟫ =
              Real.sqrt ⟪w, SHatk.toEuclideanLin w⟫ + ρk * α / Real.sqrt (1 + α ^ 2) * ‖w‖ := by
            rw [hwSk_eq, Real.sqrt_sq (by positivity)]
          have hk_eq : -⟪μk, w⟫ + α * Real.sqrt ⟪w, Sk.toEuclideanLin w⟫ =
              -⟪μHat, w⟫ + α * Real.sqrt ⟪w, SHatk.toEuclideanLin w⟫ +
                ρk * Real.sqrt (1 + α ^ 2) * ‖w‖ := by
            rw [hmu_inner, hs_inner]
            have h1a_ne : Real.sqrt (1 + α ^ 2) ≠ 0 := h1a.ne'
            have hnum : ρk * Real.sqrt (1 + α ^ 2) =
                ρk / Real.sqrt (1 + α ^ 2) + α * (ρk * α / Real.sqrt (1 + α ^ 2)) := by
              apply mul_left_cancel₀ h1a_ne
              calc Real.sqrt (1 + α ^ 2) * (ρk * Real.sqrt (1 + α ^ 2))
                  = ρk * (Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + α ^ 2)) := by ring
                _ = ρk * (1 + α ^ 2) := by rw [Real.mul_self_sqrt (by positivity)]
                _ = Real.sqrt (1 + α ^ 2) * (ρk / Real.sqrt (1 + α ^ 2) +
                      α * (ρk * α / Real.sqrt (1 + α ^ 2))) := by field_simp
            rw [hnum]; ring
          have hdiff_rk : target - (-⟪μk, w⟫ + α * Real.sqrt ⟪w, Sk.toEuclideanLin w⟫) ≤
              r_k * Real.sqrt (1 + α ^ 2) * ‖w‖ := by
            rw [hk_eq]
            dsimp [target, ρk]
            have h0le : 0 ≤ α * Real.sqrt ⟪w, SHatk.toEuclideanLin w⟫ :=
              mul_nonneg hα_nn (Real.sqrt_nonneg _)
            rw [hzero_w', Real.sqrt_zero, mul_zero, add_zero]
            linarith
          have h1a_le : Real.sqrt (1 + α ^ 2) ≤ 1 + α := by
            refine Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
          have hrk_w : r_k * Real.sqrt (1 + α ^ 2) * ‖w‖ ≤ (1 + α) * ‖w‖ * ε k := by
            have hrk1 : r_k * Real.sqrt (1 + α ^ 2) ≤ ε k * (1 + α) :=
              mul_le_mul hrk_le_ε h1a_le (Real.sqrt_nonneg (1 + α ^ 2)) (hε_pos k).le
            calc r_k * Real.sqrt (1 + α ^ 2) * ‖w‖
                ≤ (ε k * (1 + α)) * ‖w‖ := mul_le_mul_of_nonneg_right hrk1 hw_pos.le
              _ = (1 + α) * ‖w‖ * ε k := by ring
          linarith
        have htend : Tendsto (fun k : ℕ ↦ target - (1 + α) * ‖w‖ * ε k) atTop (nhds target) := by
          have h1 : Tendsto ε atTop (nhds (0 : ℝ)) := by
            simpa only [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat :
              Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds (0 : ℝ)))
          have h2 : Tendsto (fun k : ℕ ↦ target - (1 + α) * ‖w‖ * ε k) atTop
              (nhds (target - (1 + α) * ‖w‖ * 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.mul h1)
          simpa only [mul_zero, sub_zero] using h2
        have hle_lim : ∀ᶠ k : ℕ in atTop,
            target - (1 + α) * ‖w‖ * ε k ≤
              sSup ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) '' gelbrichAmbiguitySet S ρ μHat SHat) :=
          Eventually.of_forall happrox
        exact le_of_tendsto htend hle_lim
    · obtain ⟨hSStar_psd, hgb_eq, hwSStar_eq⟩ :=
        gelbrichDistSq_worstCase μHat hSHat hα_nn hρ hw hwS_pos
      set μStar := worstCaseMean μHat α ρ w
      set SStar := worstCaseCov SHat α ρ w
      have hgb_le : gelbrichDist μStar μHat SStar SHat ≤ ρ := by
        rw [gelbrichDist_def, hgb_eq, Real.sqrt_sq hρ]
      have htarget_eq : target = -⟪μStar, w⟫ + α * Real.sqrt ⟪w, SStar.toEuclideanLin w⟫ := by
        have h1a : 0 < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hmu_inner : -⟪μStar, w⟫ = -⟪μHat, w⟫ + ρ / Real.sqrt (1 + α ^ 2) * ‖w‖ := by
          dsimp only [μStar]; rw [worstCaseMean_def]
          rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
            real_inner_self_eq_norm_sq]
          have hw_ne : ‖w‖ ≠ 0 := hw_pos.ne'
          have h1a_ne : Real.sqrt (1 + α ^ 2) ≠ 0 := h1a.ne'
          field_simp; ring
        have hs_inner : Real.sqrt ⟪w, SStar.toEuclideanLin w⟫ =
            Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ + ρ * α / Real.sqrt (1 + α ^ 2) * ‖w‖ := by
          rw [hwSStar_eq, Real.sqrt_sq (by positivity)]
        rw [hmu_inner, hs_inner]
        dsimp [target]
        have h1a_ne : Real.sqrt (1 + α ^ 2) ≠ 0 := h1a.ne'
        have hnum : ρ * Real.sqrt (1 + α ^ 2) =
            ρ / Real.sqrt (1 + α ^ 2) + α * (ρ * α / Real.sqrt (1 + α ^ 2)) := by
          apply mul_left_cancel₀ h1a_ne
          calc Real.sqrt (1 + α ^ 2) * (ρ * Real.sqrt (1 + α ^ 2))
              = ρ * (Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + α ^ 2)) := by ring
            _ = ρ * (1 + α ^ 2) := by rw [Real.mul_self_sqrt (by positivity)]
            _ = Real.sqrt (1 + α ^ 2) * (ρ / Real.sqrt (1 + α ^ 2) +
                  α * (ρ * α / Real.sqrt (1 + α ^ 2))) := by field_simp
        rw [hnum]; ring
      have hsub_C : structuredChebyshevSet S μStar SStar ⊆ gelbrichAmbiguitySet S ρ μHat SHat :=
        fun Q ⟨hQS, hQm, hQc⟩ ↦
          ⟨hQS, mem_meanCovBall_iff.mpr ⟨hQc ▸ hSStar_psd, by rwa [hQm, hQc]⟩⟩
      obtain ⟨Q_witC, hQ_witC⟩ := nonempty_structuredChebyshevSet_of_stable hS hQ₀ μStar hSStar_psd
      have hC_ne : ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) ''
          structuredChebyshevSet S μStar SStar).Nonempty := ⟨_, mem_image_of_mem _ hQ_witC⟩
      have hG_bdd : BddAbove ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) ''
          gelbrichAmbiguitySet S ρ μHat SHat) :=
        ⟨target, by rintro _ ⟨Q, hQ, rfl⟩; exact hub Q hQ⟩
      calc target = -⟪μStar, w⟫ + α * Real.sqrt ⟪w, SStar.toEuclideanLin w⟫ := htarget_eq
        _ = sSup ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) '' structuredChebyshevSet S μStar SStar) :=
              (hmem_risk μStar hSStar_psd).symm
        _ ≤ sSup ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) '' gelbrichAmbiguitySet S ρ μHat SHat) :=
              csSup_le_csSup hG_bdd hC_ne (image_mono hsub_C)

/-- **Theorem 5 (`theorem:meanstd`), Wasserstein–Gaussian part**:
if `P_hat` is Gaussian with strictly positive definite covariance matrix `SHat ≻ 0` and
`S = generatedPreStructuralSet P_hat` (`= gaussianAmbiguitySet n`), then the Wasserstein risk
coincides with the Gelbrich risk formula `-⟪μHat, w⟫ + α √⟪w, SHat w⟫ + ρ √(1 + α²) ‖w‖`. -/
theorem worstCaseRisk_linear_wasserstein_generated [NeZero n]
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ gaussianAmbiguitySet n)
    (hSHat : (TauCeti.covMatrix P_hat).PosDef)
    {R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hLaw : IsLawInvariantFamily (M2 n) R)
    (hR : ∀ Q ∈ gaussianAmbiguitySet n,
      IsTranslationInvariantRisk Q (R Q) ∧ IsPosHomogeneousRisk Q (R Q))
    (hbdd : BddAbove (intrinsicStandardRiskSet (gaussianAmbiguitySet n) R))
    (hα_nn : 0 ≤ intrinsicStandardRiskCoeff (gaussianAmbiguitySet n) R)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        wassersteinAmbiguitySet (generatedPreStructuralSet P_hat) ρ P_hat) =
      -⟪∫ x, x ∂P_hat, w⟫ +
        intrinsicStandardRiskCoeff (gaussianAmbiguitySet n) R *
          Real.sqrt ⟪w, (TauCeti.covMatrix P_hat).toEuclideanLin w⟫ +
        ρ * Real.sqrt (1 + intrinsicStandardRiskCoeff (gaussianAmbiguitySet n) R ^ 2) * ‖w‖ := by
  have hP_M2 : P_hat ∈ M2 n := (isStableAmbiguitySet_gaussianAmbiguitySet n).subset_M2 hP
  have hS_eq : generatedPreStructuralSet P_hat = gaussianAmbiguitySet n :=
    generatedPreStructuralSet_eq_gaussianAmbiguitySet hP hSHat
  have hcov_ne : TauCeti.covMatrix P_hat ≠ 0 := by
    intro h0
    let e0 : Fin n → ℝ := Pi.single 0 1
    have he0 : e0 ≠ 0 := fun h ↦ by simpa [e0] using congrFun h 0
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hSHat).2 he0
    rw [h0, Matrix.zero_mulVec, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hQ₀ : ∃ Q₀ ∈ gaussianAmbiguitySet n, TauCeti.covMatrix Q₀ ≠ 0 := ⟨P_hat, hP, hcov_ne⟩
  rw [worstCaseRisk_wasserstein_eq_gelbrich hP_M2 ρ hSHat, hS_eq]
  exact worstCaseRisk_linear_gelbrich (isStableAmbiguitySet_gaussianAmbiguitySet n) hQ₀
    hLaw hR hbdd hα_nn hρ (∫ x, x ∂P_hat) hSHat.posSemidef w

/-- **Theorem 5 (`theorem:meanstd`), Gaussian structural ambiguity set version**:
same exact Wasserstein–Gelbrich coincidence stated directly on `gaussianAmbiguitySet n` when
`P_hat` is Gaussian with `SHat ≻ 0`. -/
theorem worstCaseRisk_linear_wasserstein_gaussian [NeZero n]
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ gaussianAmbiguitySet n)
    (hSHat : (TauCeti.covMatrix P_hat).PosDef)
    {R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hLaw : IsLawInvariantFamily (M2 n) R)
    (hR : ∀ Q ∈ gaussianAmbiguitySet n,
      IsTranslationInvariantRisk Q (R Q) ∧ IsPosHomogeneousRisk Q (R Q))
    (hbdd : BddAbove (intrinsicStandardRiskSet (gaussianAmbiguitySet n) R))
    (hα_nn : 0 ≤ intrinsicStandardRiskCoeff (gaussianAmbiguitySet n) R)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        wassersteinAmbiguitySet (gaussianAmbiguitySet n) ρ P_hat) =
      -⟪∫ x, x ∂P_hat, w⟫ +
        intrinsicStandardRiskCoeff (gaussianAmbiguitySet n) R *
          Real.sqrt ⟪w, (TauCeti.covMatrix P_hat).toEuclideanLin w⟫ +
        ρ * Real.sqrt (1 + intrinsicStandardRiskCoeff (gaussianAmbiguitySet n) R ^ 2) * ‖w‖ := by
  have hS_eq := generatedPreStructuralSet_eq_gaussianAmbiguitySet hP hSHat
  simpa only [hS_eq] using
    worstCaseRisk_linear_wasserstein_generated hP hSHat hLaw hR hbdd hα_nn hρ w

/-- **Theorem 5 (`theorem:meanstd`), iterated structural closure version**:
when `P_hat` is Gaussian with `SHat ≻ 0`, single-step and iterated structural generation both
coincide with `gaussianAmbiguitySet n`, so the Wasserstein–Gelbrich linear risk coincidence also
holds on `generatedStructuralSet P_hat`. -/
theorem worstCaseRisk_linear_wasserstein_generatedStructural [NeZero n]
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ gaussianAmbiguitySet n)
    (hSHat : (TauCeti.covMatrix P_hat).PosDef)
    {R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hLaw : IsLawInvariantFamily (M2 n) R)
    (hR : ∀ Q ∈ gaussianAmbiguitySet n,
      IsTranslationInvariantRisk Q (R Q) ∧ IsPosHomogeneousRisk Q (R Q))
    (hbdd : BddAbove (intrinsicStandardRiskSet (gaussianAmbiguitySet n) R))
    (hα_nn : 0 ≤ intrinsicStandardRiskCoeff (gaussianAmbiguitySet n) R)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        wassersteinAmbiguitySet (generatedStructuralSet P_hat) ρ P_hat) =
      -⟪∫ x, x ∂P_hat, w⟫ +
        intrinsicStandardRiskCoeff (gaussianAmbiguitySet n) R *
          Real.sqrt ⟪w, (TauCeti.covMatrix P_hat).toEuclideanLin w⟫ +
        ρ * Real.sqrt (1 + intrinsicStandardRiskCoeff (gaussianAmbiguitySet n) R ^ 2) * ‖w‖ := by
  have hS_eq := generatedStructuralSet_eq_gaussianAmbiguitySet hP hSHat
  simpa only [hS_eq] using
    worstCaseRisk_linear_wasserstein_gaussian hP hSHat hLaw hR hbdd hα_nn hρ w

/-- **Proposition 6 (`prop:WC`) — Worst-case moments**:
under `0 < α`, `SHat ≻ 0`, `ρ ≥ 0`, and `w ≠ 0`, every distribution `QStar ∈ G_ρ(μHat, SHat)` that
attains the Gelbrich risk `-⟪μHat, w⟫ + α √⟪w, SHat w⟫ + ρ √(1 + α²) ‖w‖` has unique mean
`μStar = μHat - ρ / (√(1 + α²) ‖w‖) • w` (when `ρ = 0`, `μStar = μHat`) and unique covariance
`SStar = (I + c w wᵀ) SHat (I + c w wᵀ)` (`worstCaseCov SHat α ρ w`). -/
theorem worstCaseMoments_linear_gelbrich
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStableAmbiguitySet S)
    (hQ₀ : ∃ Q₀ ∈ S, TauCeti.covMatrix Q₀ ≠ 0)
    {R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hLaw : IsLawInvariantFamily (M2 n) R)
    (hR : ∀ Q ∈ S, IsTranslationInvariantRisk Q (R Q) ∧ IsPosHomogeneousRisk Q (R Q))
    (hbdd : BddAbove (intrinsicStandardRiskSet S R))
    (hα_pos : 0 < intrinsicStandardRiskCoeff S R)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosDef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0)
    {QStar : Measure (EuclideanSpace ℝ (Fin n))}
    (hQStar_mem : QStar ∈ gelbrichAmbiguitySet S ρ μHat SHat)
    (hQStar_att : R QStar (fun ξ ↦ -⟪w, ξ⟫) =
      -⟪μHat, w⟫ + intrinsicStandardRiskCoeff S R * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ +
        ρ * Real.sqrt (1 + intrinsicStandardRiskCoeff S R ^ 2) * ‖w‖) :
    (∫ x, x ∂QStar =
        if ρ = 0 then μHat else worstCaseMean μHat (intrinsicStandardRiskCoeff S R) ρ w) ∧
      TauCeti.covMatrix QStar = worstCaseCov SHat (intrinsicStandardRiskCoeff S R) ρ w := by
  set α := intrinsicStandardRiskCoeff S R
  set μ := ∫ x, x ∂QStar
  set S₀ := TauCeti.covMatrix QStar
  have hS₀ : S₀.PosSemidef := hQStar_mem.2.1
  have hgb : gelbrichDist μ μHat S₀ SHat ≤ ρ := hQStar_mem.2.2
  by_cases hρ0 : ρ = 0
  · subst hρ0
    have h0 : gelbrichDistSq μ μHat S₀ SHat = 0 := by
      have hsq : gelbrichDist μ μHat S₀ SHat ^ 2 ≤ 0 := by
        nlinarith [gelbrichDist_nonneg μ μHat S₀ SHat]
      rw [gelbrichDist_sq hS₀ hSHat.posSemidef] at hsq
      exact le_antisymm hsq (gelbrichDistSq_nonneg hS₀ hSHat.posSemidef)
    obtain ⟨hμ_eq, hS_eq⟩ := eq_of_gelbrichDistSq_eq_zero hS₀ hSHat.posSemidef h0
    refine ⟨by simp [hμ_eq], ?_⟩
    rw [worstCaseCov_def]; simp [hS_eq]
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let u : EuclideanSpace ℝ (Fin n) := (1 / ‖w‖) • w
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_eq_abs, one_div, abs_inv, abs_of_nonneg hw_pos.le]
      exact inv_mul_cancel₀ hw_pos.ne'
    have hw_eq : w = ‖w‖ • u := by
      ext i; simp only [u, PiLp.smul_apply, smul_eq_mul]
      have := hw_pos.ne'; field_simp
    have hdir := directional_bures_upper_and_eq hS₀ hSHat.posSemidef hu
    have hmem_C : QStar ∈ structuredChebyshevSet S μ S₀ := ⟨hQStar_mem.1, rfl, rfl⟩
    have hle_cheb :
        R QStar (fun ξ ↦ -⟪w, ξ⟫) ≤ -⟪μ, w⟫ + α * Real.sqrt ⟪w, S₀.toEuclideanLin w⟫ := by
      rw [← sSup_linear_structuredChebyshevSet hS hQ₀ hLaw hR hbdd μ hS₀ w]
      exact le_csSup (structuredChebyshev_linear_bddAbove hS hQ₀ hLaw hR hbdd μ hS₀ w)
        ⟨QStar, hmem_C, rfl⟩
    have hS₀_u : Real.sqrt ⟪w, S₀.toEuclideanLin w⟫ =
        ‖w‖ * Real.sqrt ⟪u, S₀.toEuclideanLin u⟫ := by
      conv_lhs => rw [hw_eq]
      rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc, ← sq,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw_pos.le]
    have hSHat_u : Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ =
        ‖w‖ * Real.sqrt ⟪u, SHat.toEuclideanLin u⟫ := by
      conv_lhs => rw [hw_eq]
      rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc, ← sq,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw_pos.le]
    set buresSq := S₀.trace + SHat.trace -
      2 * (CFC.sqrt (CFC.sqrt S₀ * SHat * CFC.sqrt S₀)).trace
    have hgb_sq : ‖μ - μHat‖ ^ 2 + buresSq ≤ ρ ^ 2 := by
      have h0 := gelbrichDist_nonneg μ μHat S₀ SHat
      have hsq : gelbrichDistSq μ μHat S₀ SHat ≤ ρ ^ 2 := by
        rw [← gelbrichDist_sq hS₀ hSHat.posSemidef]; nlinarith
      rw [gelbrichDistSq_def] at hsq
      dsimp only [buresSq]; linarith
    have hbures_nn : 0 ≤ buresSq := by
      have h := gelbrichDistSq_nonneg hS₀ hSHat.posSemidef (μ₁ := 0) (μ₂ := 0)
      simpa only [gelbrichDistSq_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add] using h
    have hcs_2d : ‖μ - μHat‖ + α * Real.sqrt buresSq ≤ Real.sqrt (1 + α ^ 2) * ρ := by
      have hsq_diff : 0 ≤ (α * ‖μ - μHat‖ - Real.sqrt buresSq) ^ 2 := sq_nonneg _
      have hbures_sq : Real.sqrt buresSq ^ 2 = buresSq := Real.sq_sqrt hbures_nn
      have hprod_sq : (‖μ - μHat‖ + α * Real.sqrt buresSq) ^ 2 ≤ (1 + α ^ 2) * ρ ^ 2 := by
        nlinarith
      exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hprod_sq)
        (by positivity)
    have hμ_bound : ⟪μHat - μ, w⟫ ≤ ‖μ - μHat‖ * ‖w‖ := by
      rw [norm_sub_rev]; exact real_inner_le_norm (μHat - μ) w
    have h1 : -⟪μ, w⟫ + ⟪μHat, w⟫ = ⟪μHat - μ, w⟫ := by rw [inner_sub_left]; ring
    have hchain_le : -⟪μHat, w⟫ + α * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ +
        ρ * Real.sqrt (1 + α ^ 2) * ‖w‖ ≤ -⟪μ, w⟫ + α * Real.sqrt ⟪w, S₀.toEuclideanLin w⟫ := by
      linarith
    have hS_gap_w : α * ‖w‖ * (Real.sqrt ⟪u, S₀.toEuclideanLin u⟫ -
        Real.sqrt ⟪u, SHat.toEuclideanLin u⟫) ≤ α * ‖w‖ * Real.sqrt buresSq :=
      mul_le_mul_of_nonneg_left hdir.1 (mul_pos hα_pos hw_pos).le
    have hcs_2d_w : ‖w‖ * (‖μ - μHat‖ + α * Real.sqrt buresSq) ≤
        ‖w‖ * (Real.sqrt (1 + α ^ 2) * ρ) :=
      mul_le_mul_of_nonneg_left hcs_2d hw_pos.le
    have hμ_eq_norm : ⟪μHat - μ, w⟫ = ‖μ - μHat‖ * ‖w‖ := by
      have h_eq1 : -⟪μ, w⟫ + α * Real.sqrt ⟪w, S₀.toEuclideanLin w⟫ =
          ⟪μHat - μ, w⟫ - ⟪μHat, w⟫ + α * ‖w‖ * Real.sqrt ⟪u, S₀.toEuclideanLin u⟫ := by
        rw [hS₀_u, ← h1]; ring
      have h_eq2 : -⟪μHat, w⟫ + α * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ =
          -⟪μHat, w⟫ + α * ‖w‖ * Real.sqrt ⟪u, SHat.toEuclideanLin u⟫ := by
        rw [hSHat_u]; ring
      linarith
    have hdir_eq : Real.sqrt ⟪u, S₀.toEuclideanLin u⟫ - Real.sqrt ⟪u, SHat.toEuclideanLin u⟫ =
        Real.sqrt buresSq := by
      have hmul : α * ‖w‖ *
          (Real.sqrt ⟪u, S₀.toEuclideanLin u⟫ - Real.sqrt ⟪u, SHat.toEuclideanLin u⟫) =
          α * ‖w‖ * Real.sqrt buresSq := by
        have h_eq1 : -⟪μ, w⟫ + α * Real.sqrt ⟪w, S₀.toEuclideanLin w⟫ =
            ⟪μHat - μ, w⟫ - ⟪μHat, w⟫ + α * ‖w‖ * Real.sqrt ⟪u, S₀.toEuclideanLin u⟫ := by
          rw [hS₀_u, ← h1]; ring
        have h_eq2 : -⟪μHat, w⟫ + α * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ =
            -⟪μHat, w⟫ + α * ‖w‖ * Real.sqrt ⟪u, SHat.toEuclideanLin u⟫ := by
          rw [hSHat_u]; ring
        linarith
      exact mul_left_cancel₀ (mul_pos hα_pos hw_pos).ne' hmul
    have hcs_eq : ‖μ - μHat‖ + α * Real.sqrt buresSq = Real.sqrt (1 + α ^ 2) * ρ := by
      have hmul : ‖w‖ * (‖μ - μHat‖ + α * Real.sqrt buresSq) =
          ‖w‖ * (Real.sqrt (1 + α ^ 2) * ρ) := by
        have h_eq1 : -⟪μ, w⟫ + α * Real.sqrt ⟪w, S₀.toEuclideanLin w⟫ =
            ⟪μHat - μ, w⟫ - ⟪μHat, w⟫ + α * ‖w‖ * Real.sqrt ⟪u, S₀.toEuclideanLin u⟫ := by
          rw [hS₀_u, ← h1]; ring
        have h_eq2 : -⟪μHat, w⟫ + α * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ =
            -⟪μHat, w⟫ + α * ‖w‖ * Real.sqrt ⟪u, SHat.toEuclideanLin u⟫ := by
          rw [hSHat_u]; ring
        linarith
      exact mul_left_cancel₀ hw_pos.ne' hmul
    have hbures_sq : Real.sqrt buresSq ^ 2 = buresSq := Real.sq_sqrt hbures_nn
    have h1a : 0 < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hcs_gap0 : (α * ‖μ - μHat‖ - Real.sqrt buresSq) ^ 2 = 0 := by
      have hprod_eq : (Real.sqrt (1 + α ^ 2) * ρ) ^ 2 = (1 + α ^ 2) * ρ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hsq_id : (‖μ - μHat‖ + α * Real.sqrt buresSq) ^ 2 +
          (α * ‖μ - μHat‖ - Real.sqrt buresSq) ^ 2 =
          (1 + α ^ 2) * (‖μ - μHat‖ ^ 2 + buresSq) := by
        calc (‖μ - μHat‖ + α * Real.sqrt buresSq) ^ 2 +
              (α * ‖μ - μHat‖ - Real.sqrt buresSq) ^ 2
            = (1 + α ^ 2) * (‖μ - μHat‖ ^ 2 + Real.sqrt buresSq ^ 2) := by ring
          _ = (1 + α ^ 2) * (‖μ - μHat‖ ^ 2 + buresSq) := by rw [hbures_sq]
      have hle_rhs : (1 + α ^ 2) * (‖μ - μHat‖ ^ 2 + buresSq) ≤ (1 + α ^ 2) * ρ ^ 2 :=
        mul_le_mul_of_nonneg_left hgb_sq (by positivity)
      have hsq_lhs : (‖μ - μHat‖ + α * Real.sqrt buresSq) ^ 2 = (1 + α ^ 2) * ρ ^ 2 := by
        rw [hcs_eq, hprod_eq]
      exact le_antisymm (by linarith) (sq_nonneg _)
    have hcs_gap : Real.sqrt buresSq = α * ‖μ - μHat‖ := by linarith [sq_eq_zero_iff.mp hcs_gap0]
    have hμ_norm_eq : ‖μ - μHat‖ = ρ / Real.sqrt (1 + α ^ 2) := by
      have hsum : (1 + α ^ 2) * ‖μ - μHat‖ = Real.sqrt (1 + α ^ 2) * ρ := by
        rw [hcs_gap] at hcs_eq; linarith
      have h1a_sq : Real.sqrt (1 + α ^ 2) ^ 2 = 1 + α ^ 2 := Real.sq_sqrt (by positivity)
      calc ‖μ - μHat‖ = (Real.sqrt (1 + α ^ 2) * ρ) / (1 + α ^ 2) := by
            rw [← hsum]; field_simp
        _ = (Real.sqrt (1 + α ^ 2) * ρ) / (Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + α ^ 2)) := by
            rw [← sq, h1a_sq]
        _ = ρ / Real.sqrt (1 + α ^ 2) := by
            rw [mul_div_mul_left _ _ h1a.ne']
    have hμ_vec_eq : μ = worstCaseMean μHat α ρ w := by
      have h_col : ‖(μHat - μ) - (‖μHat - μ‖ / ‖w‖) • w‖ ^ 2 = 0 := by
        have hmu_rev : ‖μHat - μ‖ = ‖μ - μHat‖ := norm_sub_rev _ _
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (norm_nonneg _) hw_pos.le), mul_pow, hμ_eq_norm, hmu_rev]
        have := hw_pos.ne'; field_simp; ring
      have h_sub : μHat - μ = (‖μHat - μ‖ / ‖w‖) • w :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h_col))
      have hmu_rev : ‖μHat - μ‖ = ‖μ - μHat‖ := norm_sub_rev _ _
      rw [worstCaseMean_def]
      calc μ = μHat - (μHat - μ) := by abel
        _ = μHat - (‖μ - μHat‖ / ‖w‖) • w := by rw [h_sub, hmu_rev]
        _ = μHat - (ρ / (Real.sqrt (1 + α ^ 2) * ‖w‖)) • w := by rw [hμ_norm_eq, div_div]
    have hbures_val : Real.sqrt buresSq = ρ * α / Real.sqrt (1 + α ^ 2) := by
      rw [hcs_gap, hμ_norm_eq]; ring
    have hbures_pos : 0 < Real.sqrt buresSq := by rw [hbures_val]; positivity
    have hS₀_mat := hdir.2 hSHat hbures_pos hdir_eq
    refine ⟨by split_ifs; exact hμ_vec_eq, ?_⟩
    rw [hS₀_mat, worstCaseCov_def]
    dsimp only
    have hc_eq : (Real.sqrt buresSq / Real.sqrt ⟪u, SHat.toEuclideanLin u⟫) •
        Matrix.vecMulVec u.ofLp u.ofLp =
        (ρ * α / (Real.sqrt (1 + α ^ 2) * ‖w‖ * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫)) •
          Matrix.vecMulVec w.ofLp w.ofLp := by
      have : NeZero n := ⟨fun hn0 ↦ hw (by subst hn0; exact Subsingleton.elim w 0)⟩
      have hS_pos : 0 < Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ := by
        rw [Real.sqrt_pos]
        have hmin := Matrix.IsHermitian.minEigenvalue_mul_norm_sq_le_re_inner hSHat.isHermitian w
        rw [RCLike.re_to_real] at hmin
        exact lt_of_lt_of_le (mul_pos (Matrix.PosDef.minEigenvalue_pos hSHat)
          (sq_pos_of_pos hw_pos)) hmin
      have hu_eq : Matrix.vecMulVec u.ofLp u.ofLp =
          (1 / ‖w‖ ^ 2) • Matrix.vecMulVec w.ofLp w.ofLp := by
        ext i j; simp [u, Matrix.vecMulVec_apply]; ring
      rw [hu_eq, smul_smul, hbures_val, hSHat_u]
      congr 1
      have h1 : Real.sqrt ⟪u, SHat.toEuclideanLin u⟫ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hSHat_u; linarith [hS_pos]
      have := hw_pos.ne'; have := h1a.ne'
      field_simp
    rw [hc_eq]

/-- **Corollary 4 (`corol:1/N`), Part 1 — Existence of portfolio minimizer**:
for any closed nonempty `Ω ⊆ {w | ∑ i, w_i = 1}` and `ρ > ‖μHat‖ / √(1 + α²)`, the
regularized Markowitz–Gelbrich objective `portfolioLinearGelbrichObj μHat SHat α ρ` attains its
minimum on `Ω`. -/
theorem exists_minimizer_portfolioLinearGelbrichObj {n : ℕ}
    (μHat : EuclideanSpace ℝ (Fin n)) (SHat : Matrix (Fin n) (Fin n) ℝ)
    {α ρ : ℝ} (hα : 0 ≤ α) (hρ : ‖μHat‖ / Real.sqrt (1 + α ^ 2) < ρ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_closed : IsClosed Ω) (hΩ_ne : Ω.Nonempty) :
    ∃ wStar ∈ Ω, IsMinOn (portfolioLinearGelbrichObj μHat SHat α ρ) Ω wStar := by
  let f := portfolioLinearGelbrichObj μHat SHat α ρ
  have hf_cont : Continuous f := by
    dsimp [f, portfolioLinearGelbrichObj_def]; fun_prop
  let c : ℝ := ρ * Real.sqrt (1 + α ^ 2) - ‖μHat‖
  have h1a : 0 < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hc_pos : 0 < c := by
    dsimp [c]; rw [sub_pos]; exact (div_lt_iff₀ h1a).mp hρ
  have hcoercive : ∀ w : EuclideanSpace ℝ (Fin n), c * ‖w‖ ≤ f w := fun w ↦ by
    dsimp only [f, c]; rw [portfolioLinearGelbrichObj_def]
    have hcs : -⟪μHat, w⟫ ≥ -‖μHat‖ * ‖w‖ := by
      linarith [real_inner_le_norm μHat w]
    have hsqrt_nn : 0 ≤ α * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ :=
      mul_nonneg hα (Real.sqrt_nonneg _)
    linarith
  obtain ⟨w₀, hw₀⟩ := hΩ_ne
  let R₀ : ℝ := max (‖w₀‖) ((f w₀ + 1) / c)
  let K : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ Metric.closedBall 0 R₀
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀).of_isClosed_subset
      (hΩ_closed.inter Metric.isClosed_closedBall) Set.inter_subset_right
  have hw₀K : w₀ ∈ K :=
    ⟨hw₀, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact le_max_left _ _)⟩
  obtain ⟨wStar, hwStar_K, hminK⟩ := hK_compact.exists_isMinOn ⟨w₀, hw₀K⟩ hf_cont.continuousOn
  refine ⟨wStar, hwStar_K.1, fun w hw ↦ ?_⟩
  by_cases hwK : w ∈ K
  · exact hminK hwK
  · have hnorm_gt : R₀ < ‖w‖ := by
      by_contra hle; apply hwK
      exact ⟨hw, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact not_lt.mp hle)⟩
    have h_f0 : f wStar ≤ f w₀ := hminK hw₀K
    have h_fw : f w₀ < f w := by
      have h1 : (f w₀ + 1) / c ≤ R₀ := le_max_right _ _
      have h2 : f w₀ + 1 < c * ‖w‖ := by
        calc f w₀ + 1 = c * ((f w₀ + 1) / c) := by field_simp [hc_pos.ne']
          _ ≤ c * R₀ := mul_le_mul_of_nonneg_left h1 hc_pos.le
          _ < c * ‖w‖ := mul_lt_mul_of_pos_left hnorm_gt hc_pos
      linarith [hcoercive w]
    exact h_f0.trans h_fw.le

/-- **Corollary 4 (`corol:1/N`), Part 2 — Uniqueness on convex `Ω ⊆ {w | ∑ i, w_i = 1}`**:
when `Ω` is also convex and contained in `{w | ∑ i, w_i = 1}`, and `ρ > ‖μHat‖ / √(1 + α²)`,
the minimizer of `portfolioLinearGelbrichObj μHat SHat α ρ` on `Ω` is unique. -/
theorem existsUnique_minimizer_portfolioLinearGelbrichObj {n : ℕ}
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    {α ρ : ℝ} (hα : 0 ≤ α) (hρ : ‖μHat‖ / Real.sqrt (1 + α ^ 2) < ρ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_sum : ∀ w ∈ Ω, ∑ i : Fin n, w i = 1) :
    ∃! wStar : EuclideanSpace ℝ (Fin n),
      wStar ∈ Ω ∧ IsMinOn (portfolioLinearGelbrichObj μHat SHat α ρ) Ω wStar := by
  obtain ⟨wStar, hwStar_Ω, hwStar_min⟩ :=
    exists_minimizer_portfolioLinearGelbrichObj μHat SHat hα hρ hΩ_closed hΩ_ne
  refine ⟨wStar, ⟨hwStar_Ω, hwStar_min⟩, fun w₂ ⟨hw₂_Ω, hw₂_min⟩ ↦ ?_⟩
  by_contra hne
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) hρ
  have h1a : 0 < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hc_pos : 0 < ρ * Real.sqrt (1 + α ^ 2) := mul_pos hρ_pos h1a
  let L : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt SHat
  have hLt : Lᵀ = L := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg SHat)).isHermitian.eq
  have hLL : L * L = SHat := CFC.sqrt_mul_sqrt_self SHat hSHat.nonneg
  have hquad_norm : ∀ x : EuclideanSpace ℝ (Fin n),
      Real.sqrt ⟪x, SHat.toEuclideanLin x⟫ = ‖L.toEuclideanLin x‖ := fun x ↦ by
    have hsq : ‖L.toEuclideanLin x‖ ^ 2 = ⟪x, SHat.toEuclideanLin x⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, hLt, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same, hLL]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  let wMid : EuclideanSpace ℝ (Fin n) := ((1 / 2 : ℝ) • wStar) + ((1 / 2 : ℝ) • w₂)
  have hwMid_Ω : wMid ∈ Ω := hΩ_conv hwStar_Ω hw₂_Ω (by norm_num) (by norm_num) (by norm_num)
  have hnorm_strict : ‖wMid‖ < (1 / 2 : ℝ) * ‖wStar‖ + (1 / 2 : ℝ) * ‖w₂‖ := by
    have hwStar_ne : wStar ≠ 0 := by
      intro h0; have := hΩ_sum wStar hwStar_Ω; rw [h0] at this; simp at this
    have hw₂_ne : w₂ ≠ 0 := by
      intro h0; have := hΩ_sum w₂ hw₂_Ω; rw [h0] at this; simp at this
    have htri : ‖wStar + w₂‖ ≤ ‖wStar‖ + ‖w₂‖ := norm_add_le wStar w₂
    have hlt : ‖wStar + w₂‖ < ‖wStar‖ + ‖w₂‖ := by
      refine lt_of_le_of_ne htri fun heq ↦ hne ?_
      have hsq : ‖wStar + w₂‖ ^ 2 = (‖wStar‖ + ‖w₂‖) ^ 2 := by rw [heq]
      rw [norm_add_sq_real] at hsq
      have hin : ⟪wStar, w₂⟫ = ‖wStar‖ * ‖w₂‖ := by linarith
      have hin_sym : ⟪w₂, wStar⟫ = ‖wStar‖ * ‖w₂‖ := by rw [real_inner_comm, hin]
      have hcol : ‖w₂ - (‖w₂‖ / ‖wStar‖) • wStar‖ ^ 2 = 0 := by
        have h1 : 0 < ‖wStar‖ := norm_pos_iff.mpr hwStar_ne
        rw [norm_sub_sq_real, inner_smul_right, hin_sym, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) h1.le), mul_pow]
        have := h1.ne'; field_simp; ring
      have hw₂_eq : w₂ = (‖w₂‖ / ‖wStar‖) • wStar :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hcol))
      have hsum1 := hΩ_sum wStar hwStar_Ω
      have hsum2 := hΩ_sum w₂ hw₂_Ω
      rw [hw₂_eq] at hsum2
      have hratio : ‖w₂‖ / ‖wStar‖ = 1 := by
        have hsum_smul : (∑ i : Fin n, ((‖w₂‖ / ‖wStar‖) • wStar) i) =
            (‖w₂‖ / ‖wStar‖) * ∑ i : Fin n, wStar i := by
          simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [hsum_smul, hsum1, mul_one] at hsum2; exact hsum2
      rw [hw₂_eq, hratio, one_smul]
    calc ‖wMid‖ = ‖(1 / 2 : ℝ) • (wStar + w₂)‖ := by
          congr 1; dsimp [wMid]; simp only [smul_add]
      _ = (1 / 2 : ℝ) * ‖wStar + w₂‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      _ < (1 / 2 : ℝ) * (‖wStar‖ + ‖w₂‖) := by linarith
      _ = (1 / 2 : ℝ) * ‖wStar‖ + (1 / 2 : ℝ) * ‖w₂‖ := by ring
  have hquad_conv : Real.sqrt ⟪wMid, SHat.toEuclideanLin wMid⟫ ≤
      (1 / 2 : ℝ) * Real.sqrt ⟪wStar, SHat.toEuclideanLin wStar⟫ +
        (1 / 2 : ℝ) * Real.sqrt ⟪w₂, SHat.toEuclideanLin w₂⟫ := by
    rw [hquad_norm wMid, hquad_norm wStar, hquad_norm w₂]
    dsimp [wMid]
    rw [map_add, map_smul, map_smul]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)])
  have hlin_eq : -⟪μHat, wMid⟫ = (1 / 2 : ℝ) * (-⟪μHat, wStar⟫) + (1 / 2 : ℝ) * (-⟪μHat, w₂⟫) := by
    dsimp [wMid]; rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
  have hf_strict : portfolioLinearGelbrichObj μHat SHat α ρ wMid <
      (1 / 2 : ℝ) * portfolioLinearGelbrichObj μHat SHat α ρ wStar +
        (1 / 2 : ℝ) * portfolioLinearGelbrichObj μHat SHat α ρ w₂ := by
    simp only [portfolioLinearGelbrichObj_apply]
    nlinarith [mul_le_mul_of_nonneg_left hquad_conv hα,
      mul_lt_mul_of_pos_left hnorm_strict hc_pos]
  have hf_eq : portfolioLinearGelbrichObj μHat SHat α ρ wStar =
      portfolioLinearGelbrichObj μHat SHat α ρ w₂ :=
    le_antisymm (hwStar_min hw₂_Ω) (hw₂_min hwStar_Ω)
  have hf_mid_ge : portfolioLinearGelbrichObj μHat SHat α ρ wStar ≤
      portfolioLinearGelbrichObj μHat SHat α ρ wMid := hwStar_min hwMid_Ω
  linarith

/-- **Corollary 4 (`corol:1/N`), Part 3 — Convergence to `(1/n) e` as `ρ → +∞`**:
without requiring convexity of `Ω`, if `Ω ⊆ {w | ∑ i, w_i = 1}` contains `equalWeightPortfolio n`,
then any family `wStar ρ ∈ Ω` of `Ω`-minimizers of `portfolioLinearGelbrichObj μHat SHat α ρ`
converges to `equalWeightPortfolio n` as `ρ → +∞`. -/
theorem tendsto_minimizer_equalWeight {n : ℕ} [NeZero n]
    (μHat : EuclideanSpace ℝ (Fin n)) (SHat : Matrix (Fin n) (Fin n) ℝ)
    {α : ℝ} (hα : 0 ≤ α)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (heq_mem : equalWeightPortfolio n ∈ Ω) (hΩ_sum : ∀ w ∈ Ω, ∑ i : Fin n, w i = 1)
    {wStar : ℝ → EuclideanSpace ℝ (Fin n)}
    (hwStar_mem : ∀ᶠ ρ in atTop, wStar ρ ∈ Ω)
    (hwStar_min : ∀ᶠ ρ in atTop, IsMinOn (portfolioLinearGelbrichObj μHat SHat α ρ) Ω (wStar ρ)) :
    Tendsto wStar atTop (nhds (equalWeightPortfolio n)) := by
  let e_n := equalWeightPortfolio n
  have h1a : 0 < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have he_norm_sq : ‖e_n‖ ^ 2 = (1 : ℝ) / n := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [e_n, equalWeightPortfolio_apply, Real.norm_eq_abs, sq_abs, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp
  have he_norm_pos : 0 < ‖e_n‖ := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hsq : 0 < ‖e_n‖ ^ 2 := by rw [he_norm_sq]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (fun h ↦ by simp [← h] at hsq)
  have horth : ∀ w ∈ Ω, ⟪e_n, w - e_n⟫ = 0 := fun w hw ↦ by
    have hsum_w := hΩ_sum w hw
    have hconst : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      field_simp
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, e_n,
      equalWeightPortfolio_apply]
    calc ∑ i : Fin n, (w i - 1 / ↑n) * (1 / ↑n)
        = (∑ i : Fin n, (w i - 1 / ↑n)) * (1 / ↑n) := by rw [Finset.sum_mul]
      _ = (∑ i : Fin n, w i - ∑ _i : Fin n, (1 / ↑n : ℝ)) * (1 / ↑n) := by
            rw [Finset.sum_sub_distrib]
      _ = (1 - 1) * (1 / ↑n) := by rw [hsum_w, hconst]
      _ = 0 := by ring
  have hpythag : ∀ w ∈ Ω, ‖w‖ ^ 2 = ‖e_n‖ ^ 2 + ‖w - e_n‖ ^ 2 := fun w hw ↦ by
    have hsum : w = e_n + (w - e_n) := by abel
    conv_lhs => rw [hsum]
    rw [norm_add_sq_real, horth w hw]; ring
  have hbound_norm : ∀ w : EuclideanSpace ℝ (Fin n),
      |-⟪μHat, w⟫ + α * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫| ≤
        (‖μHat‖ + α * Real.sqrt ‖SHat.toEuclideanLin.toContinuousLinearMap‖) * ‖w‖ := fun w ↦ by
    have h1 : |-⟪μHat, w⟫| ≤ ‖μHat‖ * ‖w‖ := by
      rw [abs_neg]; exact abs_real_inner_le_norm μHat w
    have h2 : ⟪w, SHat.toEuclideanLin w⟫ ≤
        ‖SHat.toEuclideanLin.toContinuousLinearMap‖ * ‖w‖ ^ 2 := by
      calc ⟪w, SHat.toEuclideanLin w⟫ ≤ ‖w‖ * ‖SHat.toEuclideanLin w‖ := real_inner_le_norm _ _
        _ ≤ ‖w‖ * (‖SHat.toEuclideanLin.toContinuousLinearMap‖ * ‖w‖) :=
              mul_le_mul_of_nonneg_left (SHat.toEuclideanLin.toContinuousLinearMap.le_opNorm w)
                (norm_nonneg w)
        _ = ‖SHat.toEuclideanLin.toContinuousLinearMap‖ * ‖w‖ ^ 2 := by ring
    have h3 : Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ ≤
        Real.sqrt ‖SHat.toEuclideanLin.toContinuousLinearMap‖ * ‖w‖ := by
      have hsq := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg w)] at hsq
    have hnn : 0 ≤ α * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ :=
      mul_nonneg hα (Real.sqrt_nonneg _)
    calc |-⟪μHat, w⟫ + α * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫|
        ≤ |-⟪μHat, w⟫| + |α * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫| := abs_add_le _ _
      _ = |-⟪μHat, w⟫| + α * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ := by
          rw [abs_of_nonneg hnn]
      _ ≤ ‖μHat‖ * ‖w‖ + α * (Real.sqrt ‖SHat.toEuclideanLin.toContinuousLinearMap‖ * ‖w‖) := by
          nlinarith
      _ = (‖μHat‖ + α * Real.sqrt ‖SHat.toEuclideanLin.toContinuousLinearMap‖) * ‖w‖ := by ring
  let M_lin : ℝ := ‖μHat‖ + α * Real.sqrt ‖SHat.toEuclideanLin.toContinuousLinearMap‖
  have hnorm_gap : ∀ᶠ ρ : ℝ in atTop,
      ‖wStar ρ‖ - ‖e_n‖ ≤ (M_lin * (‖wStar ρ‖ + ‖e_n‖)) / (ρ * Real.sqrt (1 + α ^ 2)) := by
    filter_upwards [hwStar_mem, hwStar_min, eventually_gt_atTop (0 : ℝ)] with ρ _hwp hmin hρ_pos
    have hmin_e : portfolioLinearGelbrichObj μHat SHat α ρ (wStar ρ) ≤
        portfolioLinearGelbrichObj μHat SHat α ρ e_n := hmin heq_mem
    simp only [portfolioLinearGelbrichObj_apply] at hmin_e
    have hb1 := hbound_norm (wStar ρ)
    have hb2 := hbound_norm e_n
    rw [abs_le] at hb1 hb2
    have h1 : (‖wStar ρ‖ - ‖e_n‖) * (ρ * Real.sqrt (1 + α ^ 2)) ≤ M_lin * (‖wStar ρ‖ + ‖e_n‖) := by
      linarith
    exact (le_div_iff₀ (mul_pos hρ_pos h1a)).mpr h1
  have hwStar_bdd : ∀ᶠ ρ : ℝ in atTop, ‖wStar ρ‖ ≤ 3 * ‖e_n‖ := by
    have hthreshold : ∃ R₁ : ℝ, 0 < R₁ ∧ M_lin < R₁ * Real.sqrt (1 + α ^ 2) / 2 :=
      ⟨2 * (M_lin + 1) / Real.sqrt (1 + α ^ 2), by positivity, by
        have h := h1a.ne'; field_simp; linarith [show 0 ≤ M_lin by positivity]⟩
    rcases hthreshold with ⟨R₁, _hR₁_pos, hR₁⟩
    filter_upwards [hnorm_gap, eventually_ge_atTop R₁] with ρ hgap hρ_ge
    have hdenom : 2 * M_lin < ρ * Real.sqrt (1 + α ^ 2) := by
      have h1 : R₁ * Real.sqrt (1 + α ^ 2) ≤ ρ * Real.sqrt (1 + α ^ 2) :=
        mul_le_mul_of_nonneg_right hρ_ge h1a.le
      linarith
    have hM_nn : 0 ≤ M_lin := by positivity
    have hdenom_pos : 0 < ρ * Real.sqrt (1 + α ^ 2) := lt_of_le_of_lt (by positivity) hdenom
    have hmul := (le_div_iff₀ hdenom_pos).mp hgap
    by_cases hw_le : ‖wStar ρ‖ ≤ ‖e_n‖
    · linarith [norm_nonneg e_n]
    · have hw_pos : 0 ≤ ‖wStar ρ‖ - ‖e_n‖ := sub_nonneg.mpr (le_of_not_ge hw_le)
      rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
      · rw [← hM0, zero_mul] at hmul
        nlinarith [mul_le_mul_of_nonneg_left hdenom_pos.le hw_pos]
      · have hdiff_mul : 2 * M_lin * (‖wStar ρ‖ - ‖e_n‖) ≤
            (‖wStar ρ‖ - ‖e_n‖) * (ρ * Real.sqrt (1 + α ^ 2)) := by
          rw [mul_comm (2 * M_lin) _]
          exact mul_le_mul_of_nonneg_left hdenom.le hw_pos
        have h2M : 2 * M_lin * (‖wStar ρ‖ - ‖e_n‖) ≤ M_lin * (‖wStar ρ‖ + ‖e_n‖) :=
          hdiff_mul.trans hmul
        have hdiv : 2 * (‖wStar ρ‖ - ‖e_n‖) ≤ ‖wStar ρ‖ + ‖e_n‖ := by
          nlinarith
        linarith
  have hdiff_sq_bound : ∀ᶠ ρ : ℝ in atTop,
      ‖wStar ρ - e_n‖ ^ 2 ≤
        ((4 * ‖e_n‖) * (M_lin * (4 * ‖e_n‖)) / Real.sqrt (1 + α ^ 2)) * (1 / ρ) := by
    filter_upwards [hwStar_mem, hnorm_gap, hwStar_bdd, eventually_gt_atTop (0 : ℝ)]
      with ρ hwρ hgap hbdd_norm _hρ_pos
    have hsum_bd : ‖wStar ρ‖ + ‖e_n‖ ≤ 4 * ‖e_n‖ := by linarith
    have hgap' : ‖wStar ρ‖ - ‖e_n‖ ≤ M_lin * (4 * ‖e_n‖) / (ρ * Real.sqrt (1 + α ^ 2)) :=
      hgap.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
        (by positivity))
    have hpy := hpythag (wStar ρ) hwρ
    have hdiff_sq : ‖wStar ρ - e_n‖ ^ 2 = (‖wStar ρ‖ + ‖e_n‖) * (‖wStar ρ‖ - ‖e_n‖) := by
      linarith
    rw [hdiff_sq]
    calc (‖wStar ρ‖ + ‖e_n‖) * (‖wStar ρ‖ - ‖e_n‖)
        ≤ (4 * ‖e_n‖) * (M_lin * (4 * ‖e_n‖) / (ρ * Real.sqrt (1 + α ^ 2))) :=
            mul_le_mul hsum_bd hgap' (by
              have hnn : ‖e_n‖ ≤ ‖wStar ρ‖ := by
                have hpy2 : ‖e_n‖ ^ 2 ≤ ‖wStar ρ‖ ^ 2 := by
                  rw [hpy]; linarith [sq_nonneg ‖wStar ρ - e_n‖]
                exact le_of_sq_le_sq hpy2 (norm_nonneg _)
              linarith) (by positivity)
      _ = ((4 * ‖e_n‖) * (M_lin * (4 * ‖e_n‖)) / Real.sqrt (1 + α ^ 2)) * (1 / ρ) := by
            ring
  have hnorm_tendsto : Tendsto (fun ρ ↦ ‖wStar ρ - e_n‖) atTop (nhds 0) := by
    let C_bd : ℝ := (4 * ‖e_n‖) * (M_lin * (4 * ‖e_n‖)) / Real.sqrt (1 + α ^ 2)
    have h_ub_tendsto : Tendsto (fun ρ : ℝ ↦ C_bd * (1 / ρ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun ρ : ℝ ↦ C_bd * ρ⁻¹) atTop (nhds (C_bd * 0)) :=
        tendsto_const_nhds.mul tendsto_inv_atTop_zero
      simpa only [one_div, mul_zero] using h1
    have hsq_tendsto : Tendsto (fun ρ ↦ ‖wStar ρ - e_n‖ ^ 2) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub_tendsto
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hdiff_sq_bound
    have hsqrt_t := hsq_tendsto.sqrt
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt_t
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact hnorm_tendsto

/-- **Corollary 4 (`corol:1/N`), Wasserstein–Gelbrich risk formulation**:
version expressed directly in terms of minimizers of the worst-case Gelbrich risk over
`gelbrichAmbiguitySet S ρ μHat SHat`. -/
theorem tendsto_minimizer_gelbrichRisk_equalWeight {n : ℕ} [NeZero n]
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStableAmbiguitySet S)
    (hQ₀ : ∃ Q₀ ∈ S, TauCeti.covMatrix Q₀ ≠ 0)
    {R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hLaw : IsLawInvariantFamily (M2 n) R)
    (hR : ∀ Q ∈ S, IsTranslationInvariantRisk Q (R Q) ∧ IsPosHomogeneousRisk Q (R Q))
    (hbdd : BddAbove (intrinsicStandardRiskSet S R))
    (hα_nn : 0 ≤ intrinsicStandardRiskCoeff S R)
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (heq_mem : equalWeightPortfolio n ∈ Ω) (hΩ_sum : ∀ w ∈ Ω, ∑ i : Fin n, w i = 1)
    {wStar : ℝ → EuclideanSpace ℝ (Fin n)}
    (hwStar_mem : ∀ᶠ ρ in atTop, wStar ρ ∈ Ω)
    (hwStar_min : ∀ᶠ ρ in atTop, IsMinOn (fun w ↦ sSup ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) ''
      gelbrichAmbiguitySet S ρ μHat SHat)) Ω (wStar ρ)) :
    Tendsto wStar atTop (nhds (equalWeightPortfolio n)) := by
  refine tendsto_minimizer_equalWeight μHat SHat hα_nn heq_mem hΩ_sum hwStar_mem ?_
  filter_upwards [hwStar_min, eventually_ge_atTop (0 : ℝ)] with ρ hmin hρ
  intro w hw
  have h1 := worstCaseRisk_linear_gelbrich hS hQ₀ hLaw hR hbdd hα_nn hρ μHat hSHat (wStar ρ)
  have h2 := worstCaseRisk_linear_gelbrich hS hQ₀ hLaw hR hbdd hα_nn hρ μHat hSHat w
  have hm := hmin hw
  change sSup ((fun Q ↦ R Q (fun ξ ↦ -⟪wStar ρ, ξ⟫)) '' gelbrichAmbiguitySet S ρ μHat SHat) ≤
    sSup ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) '' gelbrichAmbiguitySet S ρ μHat SHat) at hm
  rw [h1, h2] at hm
  exact hm

end LinearGelbrichRisk

end Papers.arxiv_2112_09959

end
