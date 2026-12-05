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

public import Papers.arxiv_2112_09959.LinearRiskReduction

/-!
# Mahalanobis–Gelbrich Risk Extension

Formalization of Section 4.4 (`sec:extension`) of Nguyen, Shafiee, Filipović, and Kuhn,
*"Mean-Covariance Robust Risk Measurement"* (`arXiv:2112.09959v3`), proved under standard Lean
axioms.

## Main declarations

- `mahalanobisNorm_inv_eq`: dual Mahalanobis norm identity
  `mahalanobisNorm H⁻¹ w = ‖(CFC.sqrt H)⁻¹.toEuclideanLin w‖`.
- `mahalanobisGelbrichDist_le_mahalanobisWassersteinDist2`: Mahalanobis–Gelbrich lower bound on
  the 2-Mahalanobis–Wasserstein distance (generalization of Theorem 1).
- `mahalanobisWassersteinDist2_eq_of_posDef`: tightness of the Mahalanobis–Gelbrich bound for
  pushforwards `(H⁻¹/² A H¹/²) x + b` with `A ∈ S_+^n` (generalization of Theorem 2).
- `worstCaseRisk_linear_mahalanobisGelbrich`: closed-form Mahalanobis–Gelbrich risk
  `-⟪μHat, w⟫ + α √⟪w, SHat w⟫ + ρ √(1 + α²) ‖w‖_{H⁻¹}` (`sec:extension`).

## Source correspondence

- `sec:extension` (`arxiv.tex:807–825`): all declarations in this module.

## Formalization notes

- **Section 4.4 (`sec:extension`, `arxiv.tex:807–825`; see `README.md` Note 10)**: Tightness in
  `mahalanobisWassersteinDist2_eq_of_posDef` uses the `H`-self-adjoint PSD pushforward
  `x ↦ (L⁻¹ * A * L) x + b` (`L = H^(1/2)`, Euclidean `A ∈ S_+^n`) rather than Euclidean
  `A ∈ S_+^n`, reducing to `A` when `H = I`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

section MahalanobisGelbrichExtension

variable {n : ℕ}

private lemma posDef_sqrt_of_posDef {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    (CFC.sqrt H).PosDef := by
  have hpsd : (CFC.sqrt H).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  refine hpsd.posDef_iff_isUnit.mpr ?_
  have hsq : IsUnit (CFC.sqrt H * CFC.sqrt H) := by
    rw [CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]; exact hH.isUnit
  exact isUnit_of_mul_isUnit_left hsq

private lemma cfcSqrt_transpose {M : Matrix (Fin n) (Fin n) ℝ} :
    (CFC.sqrt M)ᵀ = CFC.sqrt M := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq

private lemma cfcSqrt_mul_cfcSqrt_inv {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    CFC.sqrt H * (CFC.sqrt H)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_sqrt_of_posDef hH).isUnit)

private lemma cfcSqrt_inv_mul_cfcSqrt {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    (CFC.sqrt H)⁻¹ * CFC.sqrt H = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_sqrt_of_posDef hH).isUnit)

private lemma cfcSqrt_inv_mul_self_eq_inv {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    (CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹ = H⁻¹ := by
  have hsq : CFC.sqrt H * CFC.sqrt H = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hdetH := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have hL : H * ((CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹) = 1 := by
    have h1 := cfcSqrt_mul_cfcSqrt_inv hH
    calc H * ((CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹)
        = (CFC.sqrt H * CFC.sqrt H) * ((CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹) := by rw [hsq]
      _ = CFC.sqrt H * (CFC.sqrt H * (CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc]
      _ = CFC.sqrt H * (1 * (CFC.sqrt H)⁻¹) := by rw [h1]
      _ = CFC.sqrt H * (CFC.sqrt H)⁻¹ := by rw [Matrix.one_mul]
      _ = 1 := h1
  calc (CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹
      = (H⁻¹ * H) * ((CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹) := by
          rw [Matrix.nonsing_inv_mul H hdetH, Matrix.one_mul]
    _ = H⁻¹ * (H * ((CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹)) := Matrix.mul_assoc _ _ _
    _ = H⁻¹ := by rw [hL, Matrix.mul_one]

private lemma mahalanobisGelbrichDist_sq (H : Matrix (Fin n) (Fin n) ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    mahalanobisGelbrichDist H μ₁ μ₂ S₁ S₂ ^ 2 = mahalanobisGelbrichDistSq H μ₁ μ₂ S₁ S₂ := by
  have hL : (CFC.sqrt H)ᵀ = CFC.sqrt H := cfcSqrt_transpose
  have h1 : (CFC.sqrt H * S₁ * CFC.sqrt H).PosSemidef := by
    have hp := hS₁.mul_mul_conjTranspose_same (CFC.sqrt H)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hL] at hp
  have h2 : (CFC.sqrt H * S₂ * CFC.sqrt H).PosSemidef := by
    have hp := hS₂.mul_mul_conjTranspose_same (CFC.sqrt H)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hL] at hp
  exact Real.sq_sqrt (gelbrichDistSq_nonneg h1 h2)

/-- **Dual Mahalanobis norm identity** (`sec:extension`):
`mahalanobisNorm H⁻¹ w = ‖(CFC.sqrt H)⁻¹.toEuclideanLin w‖` for `H ≻ 0`. -/
lemma mahalanobisNorm_inv_eq {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (w : EuclideanSpace ℝ (Fin n)) :
    mahalanobisNorm H⁻¹ w = ‖(CFC.sqrt H)⁻¹.toEuclideanLin w‖ := by
  have hLpd := posDef_sqrt_of_posDef hH
  have hLt : (CFC.sqrt H)⁻¹ᵀ = (CFC.sqrt H)⁻¹ := hLpd.inv.isHermitian.eq
  have hsq : ‖(CFC.sqrt H)⁻¹.toEuclideanLin w‖ ^ 2 = ⟪w, H⁻¹.toEuclideanLin w⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hLt, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, cfcSqrt_inv_mul_self_eq_inv hH]
  rw [mahalanobisNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **Mahalanobis–Gelbrich bound (Theorem 1 extension, `sec:extension`)**:
for any `H : Matrix (Fin n) (Fin n) ℝ` and `Q₁, Q₂ ∈ M2 n`,
`G_H((μ₁, S₁), (μ₂, S₂)) ≤ W_{2,H}(Q₁, Q₂)`. -/
theorem mahalanobisGelbrichDist_le_mahalanobisWassersteinDist2
    (H : Matrix (Fin n) (Fin n) ℝ)
    {Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin n))} (h₁ : Q₁ ∈ M2 n) (h₂ : Q₂ ∈ M2 n) :
    mahalanobisGelbrichDist H (∫ x, x ∂Q₁) (∫ x, x ∂Q₂)
        (TauCeti.covMatrix Q₁) (TauCeti.covMatrix Q₂) ≤
      mahalanobisWassersteinDist2 H Q₁ Q₂ := by
  let L := CFC.sqrt H
  have hLt : Lᵀ = L := cfcSqrt_transpose
  have h1 : Q₁.map L.toEuclideanLin ∈ M2 n := by
    simpa only [add_zero] using
      affine_map_mem_M2 h₁ L (0 : EuclideanSpace ℝ (Fin n))
  have h2 : Q₂.map L.toEuclideanLin ∈ M2 n := by
    simpa only [add_zero] using
      affine_map_mem_M2 h₂ L (0 : EuclideanSpace ℝ (Fin n))
  have hm₁ : ∫ x, x ∂(Q₁.map L.toEuclideanLin) = L.toEuclideanLin (∫ x, x ∂Q₁) := by
    simpa only [add_zero] using
      integral_id_map_affine_of_mem_M2 h₁ L (0 : EuclideanSpace ℝ (Fin n))
  have hm₂ : ∫ x, x ∂(Q₂.map L.toEuclideanLin) = L.toEuclideanLin (∫ x, x ∂Q₂) := by
    simpa only [add_zero] using
      integral_id_map_affine_of_mem_M2 h₂ L (0 : EuclideanSpace ℝ (Fin n))
  have hc₁ : TauCeti.covMatrix (Q₁.map L.toEuclideanLin) = L * TauCeti.covMatrix Q₁ * L := by
    simpa only [add_zero, hLt] using
      covMatrix_map_affine_of_mem_M2 h₁ L (0 : EuclideanSpace ℝ (Fin n))
  have hc₂ : TauCeti.covMatrix (Q₂.map L.toEuclideanLin) = L * TauCeti.covMatrix Q₂ * L := by
    simpa only [add_zero, hLt] using
      covMatrix_map_affine_of_mem_M2 h₂ L (0 : EuclideanSpace ℝ (Fin n))
  have hgb := gelbrichDist_le_wassersteinDist2 h1 h2
  rw [hm₁, hm₂, hc₁, hc₂] at hgb
  exact hgb

/-- **Mahalanobis–Wasserstein tightness (Theorem 2 extension, `sec:extension`)**:
for any `H ≻ 0`, `Q₁ ∈ M2 n`, PSD matrix `A ∈ S_+^n`, and `b ∈ ℝ^n`, pushing `Q₁` forward by the
whitened PSD affine map `x ↦ (H^(-1/2) * A * H^(1/2)) x + b` yields
`W_{2,H}(Q₁, Q₂) = G_H((μ₁, S₁), (μ₂, S₂))`. -/
theorem mahalanobisWassersteinDist2_eq_of_posDef
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {Q₁ : Measure (EuclideanSpace ℝ (Fin n))} (h₁ : Q₁ ∈ M2 n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (b : EuclideanSpace ℝ (Fin n)) :
    let L := CFC.sqrt H
    let Q₂ := Q₁.map (fun x ↦ (L⁻¹ * A * L).toEuclideanLin x + b)
    mahalanobisWassersteinDist2 H Q₁ Q₂ =
      mahalanobisGelbrichDist H (∫ x, x ∂Q₁) (∫ x, x ∂Q₂)
        (TauCeti.covMatrix Q₁) (TauCeti.covMatrix Q₂) := by
  intro L Q₂
  have hLt : Lᵀ = L := cfcSqrt_transpose
  have hLLinv : L * L⁻¹ = 1 := cfcSqrt_mul_cfcSqrt_inv hH
  have h1 : Q₁.map L.toEuclideanLin ∈ M2 n := by
    simpa only [add_zero] using affine_map_mem_M2 h₁ L (0 : EuclideanSpace ℝ (Fin n))
  have h2 : Q₂ ∈ M2 n := affine_map_mem_M2 h₁ (L⁻¹ * A * L) b
  have hmap : Q₂.map L.toEuclideanLin =
      (Q₁.map L.toEuclideanLin).map (fun y ↦ A.toEuclideanLin y + L.toEuclideanLin b) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext x
    simp only [Function.comp_apply, map_add, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    rw [show L * (L⁻¹ * A * L) = A * L by
      rw [← Matrix.mul_assoc L, ← Matrix.mul_assoc L, hLLinv, Matrix.one_mul]]
  have hm₁ : ∫ x, x ∂(Q₁.map L.toEuclideanLin) = L.toEuclideanLin (∫ x, x ∂Q₁) := by
    simpa only [add_zero] using
      integral_id_map_affine_of_mem_M2 h₁ L (0 : EuclideanSpace ℝ (Fin n))
  have hm₂ : ∫ x, x ∂(Q₂.map L.toEuclideanLin) = L.toEuclideanLin (∫ x, x ∂Q₂) := by
    simpa only [add_zero] using
      integral_id_map_affine_of_mem_M2 h2 L (0 : EuclideanSpace ℝ (Fin n))
  have hc₁ : TauCeti.covMatrix (Q₁.map L.toEuclideanLin) = L * TauCeti.covMatrix Q₁ * L := by
    simpa only [add_zero, hLt] using
      covMatrix_map_affine_of_mem_M2 h₁ L (0 : EuclideanSpace ℝ (Fin n))
  have hc₂ : TauCeti.covMatrix (Q₂.map L.toEuclideanLin) = L * TauCeti.covMatrix Q₂ * L := by
    simpa only [add_zero, hLt] using
      covMatrix_map_affine_of_mem_M2 h2 L (0 : EuclideanSpace ℝ (Fin n))
  have hmw : mahalanobisWassersteinDist2 H Q₁ Q₂ =
      wassersteinDist2 (Q₁.map L.toEuclideanLin) (Q₂.map L.toEuclideanLin) := rfl
  rw [hmw, hmap, wassersteinDist2_affine_posSemidef_eq h1 hA (L.toEuclideanLin b), ← hmap,
    hm₁, hm₂, hc₁, hc₂]
  rfl

/-- **Section 4.4 (`sec:extension`) — Gelbrich risk of linear losses under Mahalanobis–Gelbrich
ambiguity sets**: for any `H ∈ S_{++}^n`, stable structural ambiguity set `S` containing a
non-degenerate distribution, law-invariant translation-invariant positively homogeneous family `R`
with `0 ≤ α < ∞`, `ρ ≥ 0`, `μHat ∈ ℝ^n`, `SHat ∈ S_+^n`, and portfolio `w ∈ ℝ^n`,
`sup_{Q ∈ G_{H,ρ}(μHat, SHat)} R_Q(-⟪w, ξ⟫) = -⟪μHat, w⟫ + α √⟪w, SHat w⟫ + ρ √(1 + α²) ‖w‖_{H⁻¹}`.
-/
theorem worstCaseRisk_linear_mahalanobisGelbrich
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStableAmbiguitySet S)
    (hQ₀ : ∃ Q₀ ∈ S, TauCeti.covMatrix Q₀ ≠ 0)
    {R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hLaw : IsLawInvariantFamily (M2 n) R)
    (hR : ∀ Q ∈ S, IsTranslationInvariantRisk Q (R Q) ∧ IsPosHomogeneousRisk Q (R Q))
    (hbdd : BddAbove (intrinsicStandardRiskSet S R))
    (hα_nn : 0 ≤ intrinsicStandardRiskCoeff S R)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        mahalanobisGelbrichAmbiguitySet S H ρ μHat SHat) =
      -⟪μHat, w⟫ + intrinsicStandardRiskCoeff S R * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ +
        ρ * Real.sqrt (1 + intrinsicStandardRiskCoeff S R ^ 2) * mahalanobisNorm H⁻¹ w := by
  let L : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt H
  have hLpd : L.PosDef := posDef_sqrt_of_posDef hH
  have hLt : Lᵀ = L := cfcSqrt_transpose
  have hLinvt : (L⁻¹)ᵀ = L⁻¹ := hLpd.inv.isHermitian.eq
  have hLLinv : L * L⁻¹ = 1 := cfcSqrt_mul_cfcSqrt_inv hH
  have hLinvL : L⁻¹ * L = 1 := cfcSqrt_inv_mul_cfcSqrt hH
  let μHat' : EuclideanSpace ℝ (Fin n) := L.toEuclideanLin μHat
  let SHat' : Matrix (Fin n) (Fin n) ℝ := L * SHat * L
  let w' : EuclideanSpace ℝ (Fin n) := L⁻¹.toEuclideanLin w
  have hSHat' : SHat'.PosSemidef := by
    have hp := hSHat.mul_mul_conjTranspose_same L
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hLt] at hp
  have hR_map : ∀ (Q : Measure (EuclideanSpace ℝ (Fin n))), Q ∈ S →
      R Q (fun ξ ↦ -⟪w, ξ⟫) = R (Q.map L.toEuclideanLin) (fun η ↦ -⟪w', η⟫) := by
    intro Q hQ
    have hQM2 : Q ∈ M2 n := hS.subset_M2 hQ
    have hQL : Q.map L.toEuclideanLin ∈ S := by
      simpa only [add_zero] using hS.map_affine hQ L (0 : EuclideanSpace ℝ (Fin n))
    have hQL_M2 : Q.map L.toEuclideanLin ∈ M2 n := hS.subset_M2 hQL
    have hcomp : ((fun η : EuclideanSpace ℝ (Fin n) ↦ -⟪w', η⟫) ∘ L.toEuclideanLin) =
        fun ξ ↦ -⟪w, ξ⟫ := by
      ext ξ; simp only [Function.comp_apply, w']
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, hLt, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same, hLLinv, Matrix.toLpLin_one, LinearMap.id_apply]
    have hmap : Q.map (fun ξ ↦ -⟪w, ξ⟫) =
        (Q.map L.toEuclideanLin).map (fun η ↦ -⟪w', η⟫) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop), hcomp]
    exact hLaw Q hQM2 (Q.map L.toEuclideanLin) hQL_M2 _ _ (by fun_prop) (by fun_prop) hmap
  have himg_eq : ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        mahalanobisGelbrichAmbiguitySet S H ρ μHat SHat) =
      ((fun Q' ↦ R Q' (fun η ↦ -⟪w', η⟫)) '' gelbrichAmbiguitySet S ρ μHat' SHat') := by
    ext r; simp only [mem_image]; constructor
    · rintro ⟨Q, ⟨hQS, hMG⟩, rfl⟩
      have hQM2 : Q ∈ M2 n := hS.subset_M2 hQS
      have hSQ : (TauCeti.covMatrix Q).PosSemidef := posSemidef_covMatrix_of_mem_M2 hQM2
      have hc : TauCeti.covMatrix (Q.map L.toEuclideanLin) = L * TauCeti.covMatrix Q * L := by
        simpa only [add_zero, hLt] using covMatrix_map_affine_of_mem_M2 hQM2 L 0
      have hc_psd : (TauCeti.covMatrix (Q.map L.toEuclideanLin)).PosSemidef := by
        rw [hc]
        have hp := hSQ.mul_mul_conjTranspose_same L
        rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hLt] at hp
      refine ⟨Q.map L.toEuclideanLin, ⟨?_, hc_psd, ?_⟩, (hR_map Q hQS).symm⟩
      · simpa only [add_zero] using hS.map_affine hQS L 0
      · have hm : ∫ x, x ∂(Q.map L.toEuclideanLin) = L.toEuclideanLin (∫ x, x ∂Q) := by
          simpa only [add_zero] using integral_id_map_affine_of_mem_M2 hQM2 L 0
        rw [hm, hc]; exact hMG
    · rintro ⟨Q', ⟨hQ'S, _hSQ', hG⟩, rfl⟩
      have hQ'M2 : Q' ∈ M2 n := hS.subset_M2 hQ'S
      let Q := Q'.map L⁻¹.toEuclideanLin
      have hQS : Q ∈ S := by
        simpa only [add_zero] using hS.map_affine hQ'S L⁻¹ (0 : EuclideanSpace ℝ (Fin n))
      have hQM2 : Q ∈ M2 n := hS.subset_M2 hQS
      have hQmap : Q.map L.toEuclideanLin = Q' := by
        dsimp [Q]; rw [Measure.map_map (by fun_prop) (by fun_prop)]
        have hcomp : (L.toEuclideanLin ∘ L⁻¹.toEuclideanLin) = id := by
          ext x; simp [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hLLinv]
        rw [hcomp, Measure.map_id]
      refine ⟨Q, ⟨hQS, ?_⟩, ?_⟩
      · have hm : ∫ x, x ∂Q = L⁻¹.toEuclideanLin (∫ x, x ∂Q') := by
          simpa only [add_zero] using integral_id_map_affine_of_mem_M2 hQ'M2 L⁻¹ 0
        have hc : TauCeti.covMatrix Q = L⁻¹ * TauCeti.covMatrix Q' * L⁻¹ := by
          simpa only [add_zero, hLinvt] using covMatrix_map_affine_of_mem_M2 hQ'M2 L⁻¹ 0
        have hLm : L.toEuclideanLin (∫ x, x ∂Q) = ∫ x, x ∂Q' := by
          rw [hm, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hLLinv,
            Matrix.toLpLin_one, LinearMap.id_apply]
        have hLc : L * TauCeti.covMatrix Q * L = TauCeti.covMatrix Q' := by
          rw [hc]
          calc L * (L⁻¹ * TauCeti.covMatrix Q' * L⁻¹) * L
              = (L * L⁻¹) * TauCeti.covMatrix Q' * (L⁻¹ * L) := by noncomm_ring
            _ = TauCeti.covMatrix Q' := by rw [hLLinv, hLinvL, Matrix.one_mul, Matrix.mul_one]
        change gelbrichDist (L.toEuclideanLin (∫ x, x ∂Q)) μHat'
          (L * TauCeti.covMatrix Q * L) SHat' ≤ ρ
        rwa [hLm, hLc]
      · rw [hR_map Q hQS, hQmap]
  rw [himg_eq, worstCaseRisk_linear_gelbrich hS hQ₀ hLaw hR hbdd hα_nn hρ μHat' hSHat' w']
  have h1 : ⟪μHat', w'⟫ = ⟪μHat, w⟫ := by
    dsimp [μHat', w']
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hLt, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, hLLinv, Matrix.toLpLin_one, LinearMap.id_apply]
  have h2 : ⟪w', SHat'.toEuclideanLin w'⟫ = ⟪w, SHat.toEuclideanLin w⟫ := by
    dsimp [w', SHat']
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      LinearMap.comp_apply, ← LinearMap.adjoint_inner_left,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hLt]
    have hL1 : L.toEuclideanLin (L⁻¹.toEuclideanLin w) = w := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hLLinv, Matrix.toLpLin_one,
        LinearMap.id_apply]
    rw [hL1]
  rw [h1, h2, mahalanobisNorm_inv_eq hH w]

end MahalanobisGelbrichExtension

end Papers.arxiv_2112_09959

end
