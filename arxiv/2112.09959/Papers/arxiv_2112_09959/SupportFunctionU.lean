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

public import Papers.arxiv_2112_09959.SupportFunctionBasic
public import Papers.arxiv_2112_09959.SupportFunctionBlocks

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Support Function of the Mean-Covariance Gelbrich Ball (`U_ρ`)

Formalization of Lemma 2 (`lemma:extremal:support:U`) and Proposition 13 (`proposition:support:U`)
from Appendix A.1 of Nguyen, Shafiee, Filipović, and Kuhn, *"Mean-Covariance Robust Risk
Measurement"* (`arXiv:2112.09959v3`), proved under standard Lean axioms.

## Main declarations

- `existsUnique_foc_supportFunU`: unique Lagrange multiplier `γStar > max(λ_max(Q), 0)` solving
  the first-order optimality condition for `supportFunU`.
- `existsUnique_maximizer_supportFunU`: unique primal maximizer `(μStar, SStar)` and spectral
  lower bound `SStar ⪰ λ_min(SHat) • 1` when `Q ⪰ 0` (`lemma:extremal:support:U`).
- `supportFunU_eq_sInf`: semidefinite / second-order cone dual reformulation of `supportFunU`
  (`proposition:support:U`).

## Source correspondence

- `lemma:extremal:support:U` (Lemma 2, `arxiv.tex:1377–1451`): `existsUnique_foc_supportFunU`,
  `existsUnique_maximizer_supportFunU`.
- `proposition:support:U` (Proposition 13, `arxiv.tex:1260–1375`): `supportFunU_eq_sInf`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

section SupportFunUAndExtremal

variable {n : ℕ}

/-- **Unique first-order optimality multiplier for `supportFunU`** (`lemma:extremal:support:U`):
if `SHat ≻ 0`, `ρ > 0`, `Q` is symmetric, and either `q ≠ 0` or `λ_max(Q) > 0`, then there exists
a unique `γStar > max(λ_max(Q), 0)` solving
`‖q‖² / (4 γStar²) + Tr(SHat (1 - γStar (γStar • 1 - Q)⁻¹)²) = ρ²`. -/
theorem existsUnique_foc_supportFunU [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosDef)
    (q : EuclideanSpace ℝ (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (hqQ : q ≠ 0 ∨
      0 < Matrix.IsHermitian.eigenvalues₀ (Matrix.isHermitian_iff_isSymm.mpr hQ)
        ⟨0, Fintype.card_pos⟩) :
    ∃! γStar : ℝ,
      max (Matrix.IsHermitian.eigenvalues₀ (Matrix.isHermitian_iff_isSymm.mpr hQ)
        ⟨0, Fintype.card_pos⟩) 0 < γStar ∧
        ‖q‖ ^ 2 / (4 * γStar ^ 2) +
          Matrix.trace (SHat * ((1 : Matrix (Fin n) (Fin n) ℝ) -
            γStar • (γStar • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹) ^ 2) = ρ ^ 2 := by
  set hQh : Q.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hQ
  set u := hQh.eigenvectorBasis
  let lamMax : ℝ := Matrix.IsHermitian.eigenvalues₀ hQh ⟨0, Fintype.card_pos⟩
  have hlamMax_eq : lamMax = Matrix.IsHermitian.maxEigenvalue hQh :=
    (Matrix.IsHermitian.maxEigenvalue_def hQh).symm
  let γ₀ : ℝ := max lamMax 0
  let a : Fin n ⊕ Unit → ℝ := fun k ↦ match k with
    | Sum.inl i => hQh.eigenvalues i
    | Sum.inr _ => 0
  let c : Fin n ⊕ Unit → ℝ := fun k ↦ match k with
    | Sum.inl i => ⟪u i, SHat.toEuclideanLin (u i)⟫ * (hQh.eigenvalues i) ^ 2
    | Sum.inr _ => ‖q‖ ^ 2 / 4
  have hd_pos : ∀ i : Fin n, 0 < ⟪u i, SHat.toEuclideanLin (u i)⟫ := fun i ↦ by
    have hmin := Matrix.IsHermitian.minEigenvalue_mul_norm_sq_le_re_inner hSHat.isHermitian (u i)
    rw [u.norm_eq_one i, one_pow, mul_one, RCLike.re_to_real] at hmin
    exact lt_of_lt_of_le (Matrix.PosDef.minEigenvalue_pos hSHat) hmin
  have ha : ∀ k, a k ≤ γ₀ := by
    rintro (i | _)
    · exact (hlamMax_eq ▸ Matrix.IsHermitian.eigenvalues_le_maxEigenvalue hQh i).trans
        (le_max_left _ _)
    · exact le_max_right _ _
  have hc : ∀ k, 0 ≤ c k := by
    rintro (i | _)
    · exact mul_nonneg (hd_pos i).le (sq_nonneg _)
    · positivity
  have hk₀ : ∃ k₀, a k₀ = γ₀ ∧ 0 < c k₀ := by
    by_cases hpos : 0 < lamMax
    · obtain ⟨i₀, hi₀⟩ := (Matrix.IsHermitian.isGreatest_range_eigenvalues_maxEigenvalue hQh).1
      rw [← hlamMax_eq] at hi₀
      exact ⟨Sum.inl i₀, by dsimp [a, γ₀]; rw [hi₀, max_eq_left hpos.le],
        by dsimp [c]; rw [hi₀]; exact mul_pos (hd_pos i₀) (sq_pos_of_pos hpos)⟩
    · have hq_ne : q ≠ 0 := hqQ.resolve_right (by simpa [lamMax] using hpos)
      exact ⟨Sum.inr (), by dsimp [a, γ₀]; exact (max_eq_right (not_lt.mp hpos)).symm,
        by dsimp [c]; exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hq_ne)) (by norm_num)⟩
  have heq_fn : ∀ γ : ℝ, γ₀ < γ →
      (∑ k : Fin n ⊕ Unit, c k / (γ - a k) ^ 2) =
        ‖q‖ ^ 2 / (4 * γ ^ 2) +
          Matrix.trace (SHat * ((1 : Matrix (Fin n) (Fin n) ℝ) -
            γ • (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹) ^ 2) := fun γ hγ ↦ by
    have hγ_max : Matrix.IsHermitian.maxEigenvalue hQh < γ :=
      hlamMax_eq ▸ (le_max_left lamMax 0).trans_lt hγ
    rw [Fintype.sum_sum_type, trace_mul_one_sub_resolvent_sq_eq_sum hQ hγ_max]
    simp only [a, c, Fintype.sum_unique]
    rw [show (‖q‖ ^ 2 / 4) / (γ - 0) ^ 2 = ‖q‖ ^ 2 / (4 * γ ^ 2) by ring, add_comm]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpos : 0 < γ - hQh.eigenvalues i := by
      linarith [Matrix.IsHermitian.eigenvalues_le_maxEigenvalue hQh i]
    change ⟪u i, SHat.toEuclideanLin (u i)⟫ * hQh.eigenvalues i ^ 2 / (γ - hQh.eigenvalues i) ^ 2 =
      ⟪u i, SHat.toEuclideanLin (u i)⟫ * (hQh.eigenvalues i / (γ - hQh.eigenvalues i)) ^ 2
    field_simp [hpos.ne']
  obtain ⟨γStar, ⟨hγStar_gt, hγStar_sum⟩, huniq⟩ :=
    existsUnique_sum_div_sq_eq_of_pole ha hc hk₀ (sq_pos_of_pos hρ)
  exact ⟨γStar, ⟨hγStar_gt, (heq_fn γStar hγStar_gt).symm.trans hγStar_sum⟩,
    fun γ' ⟨h1, h2⟩ ↦ huniq γ' ⟨h1, (heq_fn γ' h1).trans h2⟩⟩

/-- **Unique primal maximizer and spectral lower bound for `supportFunU`**
(`lemma:extremal:support:U`): for the unique root `γStar` of the first-order condition,
`μStar = μHat + (1 / (2 γStar)) • q` and
`SStar = (1 - (1 / γStar) • Q)⁻¹ * SHat * (1 - (1 / γStar) • Q)⁻¹` uniquely solve the maximization
problem defining `supportFunU ρ μHat SHat q Q`, and satisfy `SStar ⪰ λ_min(SHat) • 1` when
`Q ⪰ 0`. -/
theorem existsUnique_maximizer_supportFunU [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosDef)
    (q : EuclideanSpace ℝ (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (hqQ : q ≠ 0 ∨
      0 < Matrix.IsHermitian.eigenvalues₀ (Matrix.isHermitian_iff_isSymm.mpr hQ)
        ⟨0, Fintype.card_pos⟩) :
    ∃! γStar : ℝ,
      max (Matrix.IsHermitian.eigenvalues₀ (Matrix.isHermitian_iff_isSymm.mpr hQ)
        ⟨0, Fintype.card_pos⟩) 0 < γStar ∧
        ‖q‖ ^ 2 / (4 * γStar ^ 2) +
          Matrix.trace (SHat * ((1 : Matrix (Fin n) (Fin n) ℝ) -
            γStar • (γStar • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹) ^ 2) = ρ ^ 2 ∧
        let μStar := μHat + (1 / (2 * γStar)) • q
        let SStar := ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 / γStar) • Q)⁻¹ * SHat *
          ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 / γStar) • Q)⁻¹
        (μStar, SStar) ∈ meanCovBall ρ μHat SHat ∧
          supportFunU ρ μHat SHat q Q =
            ⟪q, μHat⟫ + ‖q‖ ^ 2 / (4 * γStar) + γStar * (ρ ^ 2 - SHat.trace) +
              γStar ^ 2 * Matrix.trace ((γStar • 1 - Q)⁻¹ * SHat) ∧
          (∀ p ∈ meanCovBall ρ μHat SHat,
            ⟪q, p.1⟫ + Matrix.trace (Q * p.2) = supportFunU ρ μHat SHat q Q ↔
              p = (μStar, SStar)) ∧
          (Q.PosSemidef →
            (SStar - Matrix.IsHermitian.minEigenvalue hSHat.isHermitian • 1).PosSemidef) := by
  obtain ⟨γStar, ⟨hγ_gt, hfoc⟩, hγ_uniq⟩ := existsUnique_foc_supportFunU hρ hSHat q hQ hqQ
  set hQh : Q.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hQ
  have hγ0 : 0 < γStar := (le_max_right _ 0).trans_lt hγ_gt
  have hγ_max : Matrix.IsHermitian.maxEigenvalue hQh < γStar := by
    rw [Matrix.IsHermitian.maxEigenvalue_def]; exact (le_max_left _ 0).trans_lt hγ_gt
  set A := γStar • (1 : Matrix (Fin n) (Fin n) ℝ) - Q
  have hA : A.PosDef := resolvent_posDef_of_gt_maxEigenvalue hQ hγ_max
  have hR_eq : ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 / γStar) • Q)⁻¹ = γStar • A⁻¹ :=
    one_sub_inv_smul_inv_eq hQ hγ0 hγ_max
  set R := ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 / γStar) • Q)⁻¹
  have hR_pd : R.PosDef := by rw [hR_eq]; exact hA.inv.smul hγ0
  set μStar := μHat + (1 / (2 * γStar)) • q
  set SStar := R * SHat * R
  have hSStar_psd : SStar.PosSemidef := by
    rw [show SStar = R * SHat * Rᴴ by rw [hR_pd.isHermitian.eq]]
    exact hSHat.posSemidef.mul_mul_conjTranspose_same R
  have hμ_diff : ‖μStar - μHat‖ ^ 2 = ‖q‖ ^ 2 / (4 * γStar ^ 2) := by
    rw [show μStar - μHat = (1 / (2 * γStar)) • q from add_sub_cancel_left μHat _,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have := hγ0.ne'; field_simp; ring
  have hmem_Star : (μStar, SStar) ∈ meanCovBall ρ μHat SHat :=
    (mem_meanCovBall_iff_sq hρ.le).mpr ⟨hSStar_psd, by
      rw [gelbrichDistSq_conj_posSemidef μStar μHat hSHat.posSemidef hR_pd.posSemidef,
        hμ_diff, hR_eq, hfoc]⟩
  set valDual : ℝ := ⟪q, μHat⟫ + ‖q‖ ^ 2 / (4 * γStar) + γStar * (ρ ^ 2 - SHat.trace) +
    γStar ^ 2 * (A⁻¹ * SHat).trace
  have hgap : ∀ {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ},
      (μ, S) ∈ meanCovBall ρ μHat SHat →
      ⟪q, μ⟫ + (Q * S).trace ≤ valDual ∧
        (⟪q, μ⟫ + (Q * S).trace = valDual → μ = μStar ∧ S = SStar) := by
    intro μ S hp
    obtain ⟨hS, hGle⟩ := (mem_meanCovBall_iff_sq hρ.le).mp hp
    obtain ⟨C, hblkC, hCtr⟩ := exists_posSemidef_fromBlocks_gelbrichDistSq hS hSHat.posSemidef
    have hCle : ‖μ - μHat‖ ^ 2 + S.trace + SHat.trace - 2 * C.trace ≤ ρ ^ 2 := by
      rw [gelbrichDistSq_def, ← hCtr] at hGle; exact hGle
    obtain ⟨hschur_nn, hschur_eq⟩ := trace_schur_gap_nonneg_and_eq_zero_iff hQ hγ_max hblkC
    have hvec_id : ⟪q, μHat⟫ + ‖q‖ ^ 2 / (4 * γStar) - (⟪q, μ⟫ - γStar * ‖μ - μHat‖ ^ 2) =
        γStar * ‖μ - μStar‖ ^ 2 := by
      have hsub : μ - μStar = (μ - μHat) - (1 / (2 * γStar)) • q := by dsimp [μStar]; abel
      have hsq : ‖μ - μStar‖ ^ 2 =
          ‖μ - μHat‖ ^ 2 - 2 * ((1 / (2 * γStar)) * ⟪q, μ - μHat⟫) +
            (1 / (2 * γStar)) ^ 2 * ‖q‖ ^ 2 := by
        rw [hsub, norm_sub_sq_real, inner_smul_right, real_inner_comm (μ - μHat) q,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
      rw [hsq, inner_sub_right]; have := hγ0.ne'; field_simp; ring
    have htotal : valDual - (⟪q, μ⟫ + (Q * S).trace) =
        γStar * ‖μ - μStar‖ ^ 2 +
          γStar * (ρ ^ 2 - (‖μ - μHat‖ ^ 2 + S.trace + SHat.trace - 2 * C.trace)) +
          (γStar * S.trace - (Q * S).trace - 2 * γStar * C.trace +
            γStar ^ 2 * (A⁻¹ * SHat).trace) := by dsimp [valDual]; linarith [hvec_id]
    have h1_nn : 0 ≤ γStar * ‖μ - μStar‖ ^ 2 := mul_nonneg hγ0.le (sq_nonneg _)
    have h2_nn : 0 ≤ γStar * (ρ ^ 2 - (‖μ - μHat‖ ^ 2 + S.trace + SHat.trace - 2 * C.trace)) :=
      mul_nonneg hγ0.le (by linarith)
    refine ⟨by linarith, fun heq ↦ ?_⟩
    have h1_zero : γStar * ‖μ - μStar‖ ^ 2 = 0 := by linarith
    have h3_zero : γStar * S.trace - (Q * S).trace - 2 * γStar * C.trace +
        γStar ^ 2 * (A⁻¹ * SHat).trace = 0 := by linarith
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp h1_zero).resolve_left hγ0.ne'))),
      by rw [← hR_eq] at hschur_eq; exact hschur_eq h3_zero⟩
  have hStar_val : ⟪q, μStar⟫ + (Q * SStar).trace = valDual := by
    obtain ⟨hQS, hfoc_expand⟩ := trace_Q_mul_resolvent_conj (SHat := SHat) hQ hγ0 hγ_max
    have hqμ : ⟪q, μStar⟫ = ⟪q, μHat⟫ + ‖q‖ ^ 2 / (2 * γStar) := by
      dsimp [μStar]; rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    rw [hfoc_expand] at hfoc
    have hmul_foc : γStar * (‖q‖ ^ 2 / (4 * γStar ^ 2)) +
        γStar * (SHat.trace - 2 * γStar * (A⁻¹ * SHat).trace +
          γStar ^ 2 * (SHat * A⁻¹ ^ 2).trace) = γStar * ρ ^ 2 := by
      rw [← mul_add, hfoc]
    have hγq : γStar * (‖q‖ ^ 2 / (4 * γStar ^ 2)) = ‖q‖ ^ 2 / (4 * γStar) := by
      have := hγ0.ne'; field_simp
    have hq2 : ‖q‖ ^ 2 / (2 * γStar) = 2 * (‖q‖ ^ 2 / (4 * γStar)) := by ring
    dsimp [valDual]; rw [hqμ, hQS, hq2]; linarith
  have hsup_eq : supportFunU ρ μHat SHat q Q = valDual :=
    le_antisymm (csSup_le ((meanCovBall_nonempty hρ.le μHat hSHat.posSemidef).image _)
      (by rintro _ ⟨⟨μ, S⟩, hp, rfl⟩; exact (hgap hp).1))
      (hStar_val ▸ le_supportFunU_of_mem hρ.le hSHat.posSemidef hmem_Star q Q)
  have hpsd_lb : Q.PosSemidef →
      (SStar - Matrix.IsHermitian.minEigenvalue hSHat.isHermitian • 1).PosSemidef := by
    intro hQpsd
    set lamMin := Matrix.IsHermitian.minEigenvalue hSHat.isHermitian
    have hlamMin_pos : 0 < lamMin := Matrix.PosDef.minEigenvalue_pos hSHat
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hSStar_psd.isHermitian.sub
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul lamMin)), fun x ↦ ?_⟩
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hquad_S : star x ⬝ᵥ ((SStar - lamMin • 1) *ᵥ x) =
        ⟪R.toEuclideanLin v, SHat.toEuclideanLin (R.toEuclideanLin v)⟫ - lamMin * ‖v‖ ^ 2 := by
      have h1 : star x ⬝ᵥ ((SStar - lamMin • 1) *ᵥ x) =
          ⟪v, (SStar - lamMin • 1).toEuclideanLin v⟫ := by
        simp only [v, star_trivial, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Matrix.toLpLin_apply, dotProduct, mul_comm]
      have h2 : (SStar - lamMin • 1).toEuclideanLin v =
          R.toEuclideanLin (SHat.toEuclideanLin (R.toEuclideanLin v)) - lamMin • v := by
        rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, Matrix.toLpLin_one,
          LinearMap.id_apply]
        dsimp [SStar]; rw [Matrix.toLpLin_mul, Matrix.toLpLin_mul]; rfl
      rw [h1, h2, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hR_pd.isHermitian.eq]
    rw [hquad_S, sub_nonneg]
    have hmin_SHat := Matrix.IsHermitian.minEigenvalue_mul_norm_sq_le_re_inner hSHat.isHermitian
      (R.toEuclideanLin v)
    rw [RCLike.re_to_real] at hmin_SHat
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hlamMin_pos.le) hmin_SHat
    set u := hQh.eigenvectorBasis
    have hRu : ∀ i : Fin n,
        R.toEuclideanLin (u i) = (γStar / (γStar - hQh.eigenvalues i)) • u i := fun i ↦ by
      rw [hR_eq, map_smul, LinearMap.smul_apply,
        toEuclideanLin_resolvent_inv_eigenvector hQ hγ_max i, smul_smul, div_eq_mul_inv]
    rw [show ‖v‖ ^ 2 = ∑ i : Fin n, ⟪u i, v⟫ ^ 2 by
      simpa only [Real.norm_eq_abs, sq_abs] using (u.sum_sq_norm_inner_right v).symm,
      show ‖R.toEuclideanLin v‖ ^ 2 =
        ∑ i : Fin n, (γStar / (γStar - hQh.eigenvalues i)) ^ 2 * ⟪u i, v⟫ ^ 2 by
      rw [show ‖R.toEuclideanLin v‖ ^ 2 = ∑ i : Fin n, ⟪u i, R.toEuclideanLin v⟫ ^ 2 by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (u.sum_sq_norm_inner_right (R.toEuclideanLin v)).symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hR_pd.isHermitian.eq, hRu i, inner_smul_left, conj_trivial, mul_pow]]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have heig_nn : 0 ≤ hQh.eigenvalues i := hQh.posSemidef_iff_eigenvalues_nonneg.mp hQpsd i
    have hden_pos : 0 < γStar - hQh.eigenvalues i := by
      linarith [Matrix.IsHermitian.eigenvalues_le_maxEigenvalue hQh i]
    have hge1 : 1 ≤ γStar / (γStar - hQh.eigenvalues i) := (one_le_div hden_pos).mpr (by linarith)
    have hsq1 : 1 ≤ (γStar / (γStar - hQh.eigenvalues i)) ^ 2 := one_le_pow₀ hge1
    nlinarith [sq_nonneg ⟪u i, v⟫]
  refine ⟨γStar, ⟨hγ_gt, hfoc, hmem_Star, hsup_eq, fun p hp ↦ ?_, hpsd_lb⟩,
    fun γ' ⟨h1, h2, _⟩ ↦ hγ_uniq γ' ⟨h1, h2⟩⟩
  rw [hsup_eq]
  exact ⟨fun heq ↦ Prod.ext ((hgap hp).2 heq).1 ((hgap hp).2 heq).2,
    fun hp_eq ↦ by rw [hp_eq]; exact hStar_val⟩

/-- **Tractable conic reformulation of `supportFunU`** (`proposition:support:U`):
for any `0 ≤ ρ`, `μHat ∈ ℝ^n`, `SHat ∈ S_+^n`, `q ∈ ℝ^n`, and symmetric `Q ∈ Sym^n`,
`supportFunU ρ μHat SHat q Q` equals the optimal value of its dual semidefinite/second-order cone
program. -/
theorem supportFunU_eq_sInf {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (q : EuclideanSpace ℝ (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    supportFunU ρ μHat SHat q Q =
      sInf {val : ℝ | ∃ (γ τ : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ),
        0 ≤ γ ∧ 0 ≤ τ ∧ Z.PosSemidef ∧
          (Matrix.fromBlocks (γ • 1 - Q) (γ • CFC.sqrt SHat)
            (γ • CFC.sqrt SHat) Z).PosSemidef ∧
          Real.sqrt (‖q‖ ^ 2 + (τ - γ) ^ 2) ≤ τ + γ ∧
          val = ⟪q, μHat⟫ + τ + γ * (ρ ^ 2 - SHat.trace) + Z.trace} := by
  let DualSet : Set ℝ :=
    {val : ℝ | ∃ (γ τ : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ),
      0 ≤ γ ∧ 0 ≤ τ ∧ Z.PosSemidef ∧
        (Matrix.fromBlocks (γ • 1 - Q) (γ • CFC.sqrt SHat)
          (γ • CFC.sqrt SHat) Z).PosSemidef ∧
        Real.sqrt (‖q‖ ^ 2 + (τ - γ) ^ 2) ≤ τ + γ ∧
        val = ⟪q, μHat⟫ + τ + γ * (ρ ^ 2 - SHat.trace) + Z.trace}
  have hweak : ∀ val ∈ DualSet, supportFunU ρ μHat SHat q Q ≤ val := by
    rintro _ ⟨γ, τ, Z, hγ, hτ, _, hblk, hsoc, rfl⟩
    refine csSup_le ((meanCovBall_nonempty hρ μHat hSHat).image _) ?_
    rintro _ ⟨⟨μ, S⟩, hp, rfl⟩
    obtain ⟨hS, hGle⟩ := (mem_meanCovBall_iff_sq hρ).mp hp
    have hsoc_sq : ‖q‖ ^ 2 ≤ 4 * τ * γ := by have := (Real.sqrt_le_iff.mp hsoc).2; linarith
    have hvec : ⟪q, μ - μHat⟫ ≤ τ + γ * ‖μ - μHat‖ ^ 2 := by
      set d := μ - μHat
      have hnonneg : 0 ≤ τ + γ * ‖d‖ ^ 2 := add_nonneg hτ (mul_nonneg hγ (sq_nonneg _))
      have hdiff_sq : (‖q‖ * ‖d‖) ^ 2 ≤ (τ + γ * ‖d‖ ^ 2) ^ 2 := by
        calc (‖q‖ * ‖d‖) ^ 2 = ‖q‖ ^ 2 * ‖d‖ ^ 2 := mul_pow _ _ 2
          _ ≤ (4 * τ * γ) * ‖d‖ ^ 2 := mul_le_mul_of_nonneg_right hsoc_sq (sq_nonneg _)
          _ ≤ (τ + γ * ‖d‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg (τ - γ * ‖d‖ ^ 2)]
      exact (real_inner_le_norm q d).trans (by nlinarith [norm_nonneg q, norm_nonneg d])
    have hmat := trace_mul_le_of_posSemidef_fromBlocks hS hSHat hblk
    have hqμ : ⟪q, μ⟫ = ⟪q, μHat⟫ + ⟪q, μ - μHat⟫ := by rw [inner_sub_right]; ring
    rw [gelbrichDistSq_def] at hGle
    have hγG := mul_le_mul_of_nonneg_left hGle hγ
    linarith
  by_cases hn : n = 0
  · subst hn
    have h0_mem : (0 : ℝ) ∈ DualSet := by
      refine ⟨0, 0, 0, le_rfl, le_rfl, Matrix.PosSemidef.zero, ?_, ?_, ?_⟩
      · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        exact ⟨by ext (i | i) (j | j) <;> exact Fin.elim0 i, fun x ↦ by
          rw [Subsingleton.elim x 0]; simp⟩
      · rw [Subsingleton.elim q 0]; simp
      · rw [Subsingleton.elim μHat 0]; simp
    have hsup0 : supportFunU ρ μHat SHat q Q = 0 := by
      obtain ⟨p, _, hp_eq⟩ := exists_maximizer_supportFunU hρ μHat hSHat q Q
      rw [← hp_eq, Subsingleton.elim q 0, Subsingleton.elim (Q * p.2) 0]; simp
    exact le_antisymm (le_csInf ⟨0, h0_mem⟩ hweak)
      ((csInf_le ⟨supportFunU ρ μHat SHat q Q, hweak⟩ h0_mem).trans_eq hsup0.symm)
  have : NeZero n := ⟨hn⟩
  set hQh : Q.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hQ
  have hdual_mem_of_gt : ∀ γ : ℝ, 0 < γ → Matrix.IsHermitian.maxEigenvalue hQh < γ →
      ⟪q, μHat⟫ + ‖q‖ ^ 2 / (4 * γ) + γ * (ρ ^ 2 - SHat.trace) +
        γ ^ 2 * Matrix.trace ((γ • 1 - Q)⁻¹ * SHat) ∈ DualSet := by
    intro γ hγ0 hγ_max
    set A := γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q
    set M := CFC.sqrt SHat
    have hA : A.PosDef := resolvent_posDef_of_gt_maxEigenvalue hQ hγ_max
    have hMt : Mᴴ = M := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg SHat)).isHermitian.eq
    let τ : ℝ := ‖q‖ ^ 2 / (4 * γ)
    let Z : Matrix (Fin n) (Fin n) ℝ := γ ^ 2 • (M * A⁻¹ * M)
    have hZpsd : Z.PosSemidef := by
      dsimp [Z]; rw [show M * A⁻¹ * M = M * A⁻¹ * Mᴴ by rw [hMt]]
      exact (hA.inv.posSemidef.mul_mul_conjTranspose_same M).smul (sq_nonneg γ)
    have hZtr : Z.trace = γ ^ 2 * (A⁻¹ * SHat).trace := by
      dsimp [Z]; rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (M * A⁻¹) M,
        ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self SHat hSHat.nonneg,
        Matrix.trace_mul_comm SHat A⁻¹]
    have hsoc : Real.sqrt (‖q‖ ^ 2 + (τ - γ) ^ 2) ≤ τ + γ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        have : ‖q‖ ^ 2 = 4 * τ * γ := by dsimp [τ]; have := hγ0.ne'; field_simp
        linarith⟩
    exact ⟨γ, τ, Z, hγ0.le, div_nonneg (sq_nonneg _) (by positivity), hZpsd,
      dual_block_Z_posSemidef hQ hγ_max, hsoc, by rw [hZtr]⟩
  have hDual_ne : DualSet.Nonempty := by
    let γ₁ : ℝ := max (Matrix.IsHermitian.maxEigenvalue hQh) 0 + 1
    exact ⟨_, hdual_mem_of_gt γ₁
      (by linarith [le_max_right (Matrix.IsHermitian.maxEigenvalue hQh) 0])
      (by linarith [le_max_left (Matrix.IsHermitian.maxEigenvalue hQh) 0])⟩
  refine le_antisymm (le_csInf hDual_ne hweak) ?_
  let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos n⟩ (1 : ℝ))
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, NeZero.pos n⟩) h0
    simp [e₀] at this
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    simp [e₀, Pi.single_apply]
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε_le1 : ∀ k, ε k ≤ 1 := fun k ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  let SHatK : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ SHat + ε k • 1
  let ρK : ℕ → ℝ := fun k ↦ ρ + ε k
  let qK : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ if q = 0 then ε k • e₀ else q
  let C_eig : ℝ := ∑ i : Fin n, |hQh.eigenvalues i|
  have hstep : ∀ k : ℕ, ∃ (μk : EuclideanSpace ℝ (Fin n)) (Sk : Matrix (Fin n) (Fin n) ℝ),
      (μk, Sk) ∈ meanCovBall (ρK k) μHat (SHatK k) ∧
        sInf DualSet ≤
          ⟪q, μk⟫ + (Q * Sk).trace + ε k * (‖μHat‖ + C_eig + (ρ + 1 + Real.sqrt n)) := by
    intro k
    have hρk_pos : 0 < ρK k := by dsimp [ρK]; linarith [hε_pos k]
    have hqK_ne : qK k ≠ 0 := by
      dsimp [qK]; split_ifs with hq0
      · exact smul_ne_zero (hε_pos k).ne' he₀_ne
      · exact hq0
    obtain ⟨γk, ⟨hγk_gt, _, hmem_k, hsup_k, hmax_k, _⟩, _⟩ :=
      existsUnique_maximizer_supportFunU (ρ := ρK k) hρk_pos μHat
        (posDef_add_smul_one hSHat (hε_pos k)) (qK k) hQ (Or.inl hqK_ne)
    set μk := μHat + (1 / (2 * γk)) • qK k
    set Sk := ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 / γk) • Q)⁻¹ * SHatK k *
      ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 / γk) • Q)⁻¹
    have hval_k : ⟪qK k, μk⟫ + (Q * Sk).trace = supportFunU (ρK k) μHat (SHatK k) (qK k) Q :=
      (hmax_k (μk, Sk) hmem_k).mpr rfl
    have hγk0 : 0 < γk := (le_max_right _ 0).trans_lt hγk_gt
    have hγk_max : Matrix.IsHermitian.maxEigenvalue hQh < γk := by
      rw [Matrix.IsHermitian.maxEigenvalue_def]; exact (le_max_left _ 0).trans_lt hγk_gt
    have hd_le : sInf DualSet ≤
        ⟪q, μHat⟫ + ‖q‖ ^ 2 / (4 * γk) + γk * (ρ ^ 2 - SHat.trace) +
          γk ^ 2 * Matrix.trace ((γk • 1 - Q)⁻¹ * SHat) :=
      csInf_le ⟨supportFunU ρ μHat SHat q Q, hweak⟩ (hdual_mem_of_gt γk hγk0 hγk_max)
    have hq_div : ‖q‖ ^ 2 / (4 * γk) ≤ ‖qK k‖ ^ 2 / (4 * γk) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      dsimp [qK]; split_ifs with hq0
      · simp [hq0]
      · exact le_rfl
    have hq_inner_diff : ⟪qK k, μk⟫ - ⟪qK k, μHat⟫ ≤ ⟪q, μk⟫ - ⟪q, μHat⟫ +
        ε k * (ρ + 1 + Real.sqrt n) := by
      rw [← inner_sub_right, ← inner_sub_right]
      dsimp [qK]; split_ifs with hq0
      · rw [hq0, inner_zero_left, zero_add, inner_smul_left, starRingEnd_apply, star_trivial]
        have hcs : ⟪e₀, μk - μHat⟫ ≤ ‖μk - μHat‖ := by
          simpa [he₀_norm] using real_inner_le_norm e₀ (μk - μHat)
        have hdist : ‖μk - μHat‖ ≤ ρ + 1 + Real.sqrt n := by
          obtain ⟨hSk_psd, hGk⟩ := mem_meanCovBall_iff.mp hmem_k
          have htri := gelbrichDist_triangle hSk_psd
            (hSHat.add (Matrix.PosSemidef.one.smul (hε_pos k).le)) hSHat
            (μ₁ := μk) (μ₂ := μHat) (μ₃ := μHat)
          have hdk := gelbrichDist_add_smul_one_le μHat hSHat (hε_pos k).le
          have hsq : ‖μk - μHat‖ ^ 2 ≤ gelbrichDistSq μk μHat Sk SHat := by
            have hbures := gelbrichDistSq_nonneg (μ₁ := μk) (μ₂ := μk) hSk_psd hSHat
            rw [gelbrichDistSq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hbures
            rw [gelbrichDistSq_def]
            linarith
          have hnorm_le : ‖μk - μHat‖ ≤ gelbrichDist μk μHat Sk SHat := by
            rw [gelbrichDist_def]; exact Real.le_sqrt_of_sq_le hsq
          have hrt_le : Real.sqrt (ε k * n) ≤ Real.sqrt n :=
            Real.sqrt_le_sqrt (by nlinarith [hε_le1 k, Nat.cast_nonneg (α := ℝ) n])
          linarith [hε_le1 k]
        nlinarith [hε_pos k]
      · nlinarith [hε_pos k, Real.sqrt_nonneg n]
    have hρ_le : γk * ρ ^ 2 ≤ γk * (ρK k) ^ 2 :=
      mul_le_mul_of_nonneg_left (by dsimp [ρK]; nlinarith [hε_pos k]) hγk0.le
    have hSHat_diff := resolvent_perturbation_bound (SHat := SHat) hQ hγk0 (hε_pos k).le hγk_max
    refine ⟨μk, Sk, hmem_k, ?_⟩
    have hμHat_nn : 0 ≤ ε k * ‖μHat‖ := mul_nonneg (hε_pos k).le (norm_nonneg _)
    linarith
  choose μk Sk hmem_k hbound using hstep
  have hcont_f : Continuous (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
      ⟪q, p.1⟫ + (Q * p.2).trace) := by fun_prop
  obtain ⟨p, hp_mem, hle⟩ := exists_limit_le_of_perturbed hρ μHat hSHat
    (fun k ↦ (hε_pos k).le) hε_le1 tendsto_one_div_add_atTop_nhds_zero_nat hmem_k hcont_f hbound
  exact hle.trans (le_supportFunU_of_mem hρ hSHat hp_mem q Q)

end SupportFunUAndExtremal

end Papers.arxiv_2112_09959

end
