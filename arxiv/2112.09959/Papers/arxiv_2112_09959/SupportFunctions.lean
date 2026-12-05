module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v1),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.YakubovichSLemma
public import Papers.arxiv_2112_09959.SupportFunctionBasic
public import Papers.arxiv_2112_09959.SupportFunctionBlocks
public import Papers.arxiv_2112_09959.SupportFunctionU

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Support Function of the Second-Moment Gelbrich Ball (`V_ρ`)

Formalization of Lemma 3 (`lemma:extremal:support:V`) and Proposition 14 (`proposition:support:V`)
from Appendix A.1 of Nguyen, Shafiee, Filipović, and Kuhn, *"Mean-Covariance Robust Risk
Measurement"* (`arXiv:2112.09959v1`), proved under standard Lean axioms.

## Main declarations

- `existsUnique_foc_supportFunV`: unique multiplier `γStar > λ_max(Q)` solving the first-order
  optimality condition for `supportFunV` when `λ_max(Q) > 0`.
- `existsUnique_maximizer_supportFunV`: unique primal maximizer `(μStar, MStar)` of `supportFunV`
  (`lemma:extremal:support:V`).
- `supportFunV_eq_sInf`, `supportFunV_eq_sInf_nonneg`: tractable semidefinite dual reformulation
  of `supportFunV` (`proposition:support:V`).

## Source correspondence

- `lemma:extremal:support:V` (Lemma 3, `arxiv.tex:1234`): `existsUnique_foc_supportFunV`,
  `existsUnique_maximizer_supportFunV`.
- `proposition:support:V` (Proposition 14, `arxiv.tex:1176`): `supportFunV_eq_sInf`,
  `supportFunV_eq_sInf_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

section SupportFunVAndExtremal

variable {n : ℕ}

private lemma foc_supportFunV_eq_sum [NeZero n] (μHat q : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (SHat : Matrix (Fin n) (Fin n) ℝ)
    {γ : ℝ} (hγ : Matrix.IsHermitian.maxEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hQ) < γ) :
    let hQh := Matrix.isHermitian_iff_isSymm.mpr hQ
    let u := hQh.eigenvectorBasis
    ‖μHat - (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹.toEuclideanLin
        ((1 / 2 : ℝ) • q + γ • μHat)‖ ^ 2 +
      Matrix.trace (SHat * ((1 : Matrix (Fin n) (Fin n) ℝ) -
        γ • (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹) ^ 2) =
      ∑ i : Fin n,
        ((hQh.eigenvalues i * ⟪u i, μHat⟫ + ⟪u i, q⟫ / 2) ^ 2 +
          ⟪u i, SHat.toEuclideanLin (u i)⟫ * (hQh.eigenvalues i) ^ 2) /
          (γ - hQh.eigenvalues i) ^ 2 := by
  intro hQh u
  rw [norm_sub_resolvent_inv_sq_eq_sum hQ hγ μHat q, trace_mul_one_sub_resolvent_sq_eq_sum hQ hγ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (hQh.eigenvalues i * ⟪u i, μHat⟫ + ⟪u i, q⟫ / 2) ^ 2 / (γ - hQh.eigenvalues i) ^ 2 +
      ⟪u i, SHat.toEuclideanLin (u i)⟫ * (hQh.eigenvalues i / (γ - hQh.eigenvalues i)) ^ 2 =
    ((hQh.eigenvalues i * ⟪u i, μHat⟫ + ⟪u i, q⟫ / 2) ^ 2 +
      ⟪u i, SHat.toEuclideanLin (u i)⟫ * (hQh.eigenvalues i) ^ 2) / (γ - hQh.eigenvalues i) ^ 2
  rw [div_pow, ← mul_div_assoc, add_div]

private lemma extremal_supportFunV_of_gt [NeZero n] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (q : EuclideanSpace ℝ (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {γStar : ℝ} (hγ0 : 0 < γStar)
    (hγ_max : Matrix.IsHermitian.maxEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hQ) < γStar)
    (hfoc :
      ‖μHat - (γStar • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹.toEuclideanLin
          ((1 / 2 : ℝ) • q + γStar • μHat)‖ ^ 2 +
        Matrix.trace (SHat * ((1 : Matrix (Fin n) (Fin n) ℝ) -
          γStar • (γStar • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹) ^ 2) = ρ ^ 2) :
    let A := γStar • (1 : Matrix (Fin n) (Fin n) ℝ) - Q
    let b := γStar • μHat + (1 / 2 : ℝ) • q
    let μStar := A⁻¹.toEuclideanLin b
    let SStar := ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 / γStar) • Q)⁻¹ * SHat *
      ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 / γStar) • Q)⁻¹
    let MStar := SStar + Matrix.of (fun i j ↦ μStar i * μStar j)
    (μStar, MStar) ∈ secondMomentBall ρ μHat SHat ∧
      supportFunV ρ μHat SHat q Q =
        γStar * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) +
          γStar ^ 2 * Matrix.trace (A⁻¹ * SHat) + ⟪b, A⁻¹.toEuclideanLin b⟫ ∧
      (∀ p ∈ secondMomentBall ρ μHat SHat,
        ⟪q, p.1⟫ + Matrix.trace (Q * p.2) = supportFunV ρ μHat SHat q Q ↔
          p = (μStar, MStar)) := by
  intro A b μStar SStar MStar
  have hA : A.PosDef := resolvent_posDef_of_gt_maxEigenvalue hQ hγ_max
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hR_eq : ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 / γStar) • Q)⁻¹ = γStar • A⁻¹ :=
    one_sub_inv_smul_inv_eq hQ hγ0 hγ_max
  set R := ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 / γStar) • Q)⁻¹
  have hR_pd : R.PosDef := by rw [hR_eq]; exact hA.inv.smul hγ0
  have hSStar_psd : SStar.PosSemidef := by
    rw [show SStar = R * SHat * Rᴴ by rw [hR_pd.isHermitian.eq]]
    exact hSHat.mul_mul_conjTranspose_same R
  have hMStar_psd : MStar.PosSemidef := hSStar_psd.add (outer_posSemidef μStar)
  have hμStar_eq : μHat - μStar =
      μHat - A⁻¹.toEuclideanLin ((1 / 2 : ℝ) • q + γStar • μHat) := by
    dsimp [μStar, b]; rw [add_comm ((1 / 2 : ℝ) • q)]
  have hmem_Star : (μStar, MStar) ∈ secondMomentBall ρ μHat SHat := by
    rw [mem_secondMomentBall_iff, mem_meanCovBall_iff_sq hρ,
      show MStar - Matrix.of (fun i j ↦ μStar i * μStar j) = SStar from
        add_sub_cancel_right SStar _]
    exact ⟨hMStar_psd, hSStar_psd, by
      rw [gelbrichDistSq_conj_posSemidef μStar μHat hSHat hR_pd.posSemidef, norm_sub_rev,
        hμStar_eq, hR_eq, hfoc]⟩
  set valDual : ℝ := γStar * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) +
    γStar ^ 2 * (A⁻¹ * SHat).trace + ⟪b, A⁻¹.toEuclideanLin b⟫
  have hA_b : A.toEuclideanLin μStar = b := by
    dsimp [μStar]
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, Matrix.mul_nonsing_inv A hAdet,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hgap : ∀ {μ : EuclideanSpace ℝ (Fin n)} {M : Matrix (Fin n) (Fin n) ℝ},
      (μ, M) ∈ secondMomentBall ρ μHat SHat →
      ⟪q, μ⟫ + (Q * M).trace ≤ valDual ∧
        (⟪q, μ⟫ + (Q * M).trace = valDual → μ = μStar ∧ M = MStar) := by
    intro μ M hp
    rw [mem_secondMomentBall_iff, mem_meanCovBall_iff_sq hρ] at hp
    obtain ⟨_, hS, hGle⟩ := hp
    set S := M - Matrix.of (fun i j ↦ μ i * μ j)
    obtain ⟨C, hblkC, hCtr⟩ := exists_posSemidef_fromBlocks_gelbrichDistSq hS hSHat
    have hCle : ‖μ - μHat‖ ^ 2 + S.trace + SHat.trace - 2 * C.trace ≤ ρ ^ 2 := by
      rw [gelbrichDistSq_def, ← hCtr] at hGle; exact hGle
    obtain ⟨hschur_nn, hschur_eq⟩ := trace_schur_gap_nonneg_and_eq_zero_iff hQ hγ_max hblkC
    have hM_eq : M = S + Matrix.of (fun i j ↦ μ i * μ j) := (sub_add_cancel M _).symm
    have hQM : (Q * M).trace = (Q * S).trace + ⟪μ, Q.toEuclideanLin μ⟫ := by
      rw [hM_eq, Matrix.mul_add, Matrix.trace_add, trace_mul_outer hQ μ]
    have hvec_id : ⟪b, A⁻¹.toEuclideanLin b⟫ -
        (⟪q, μ⟫ + ⟪μ, Q.toEuclideanLin μ⟫ - γStar * (‖μ - μHat‖ ^ 2 - ‖μHat‖ ^ 2)) =
        ⟪μ - μStar, A.toEuclideanLin (μ - μStar)⟫ := by
      have hnorm_diff : ‖μ - μHat‖ ^ 2 - ‖μHat‖ ^ 2 = ‖μ‖ ^ 2 - 2 * ⟪μHat, μ⟫ := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sub_left,
          inner_sub_right, inner_sub_right, real_inner_comm μ μHat, real_inner_self_eq_norm_sq]
        ring
      have hAμ : ⟪μ, A.toEuclideanLin μ⟫ = γStar * ‖μ‖ ^ 2 - ⟪μ, Q.toEuclideanLin μ⟫ := by
        dsimp [A]
        rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, Matrix.toLpLin_one,
          LinearMap.id_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hAsym : ⟪μ, A.toEuclideanLin μStar⟫ = ⟪μStar, A.toEuclideanLin μ⟫ := by
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          hA.isHermitian.eq, real_inner_comm]
      have h2b : 2 * ⟪b, μ⟫ = 2 * γStar * ⟪μHat, μ⟫ + ⟪q, μ⟫ := by
        dsimp [b]; rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial,
          conj_trivial]; ring
      have hμb : ⟪μStar, b⟫ = ⟪b, A⁻¹.toEuclideanLin b⟫ := real_inner_comm b μStar
      have hexp : ⟪μ - μStar, A.toEuclideanLin (μ - μStar)⟫ =
          ⟪μ, A.toEuclideanLin μ⟫ - 2 * ⟪b, μ⟫ + ⟪b, A⁻¹.toEuclideanLin b⟫ := by
        rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← hAsym, hA_b, hμb,
          real_inner_comm μ b]; ring
      have hγnorm :
          γStar * (‖μ - μHat‖ ^ 2 - ‖μHat‖ ^ 2) = γStar * ‖μ‖ ^ 2 - 2 * γStar * ⟪μHat, μ⟫ := by
        nlinarith
      linarith
    have htotal : valDual - (⟪q, μ⟫ + (Q * M).trace) =
        ⟪μ - μStar, A.toEuclideanLin (μ - μStar)⟫ +
          γStar * (ρ ^ 2 - (‖μ - μHat‖ ^ 2 + S.trace + SHat.trace - 2 * C.trace)) +
          (γStar * S.trace - (Q * S).trace - 2 * γStar * C.trace +
            γStar ^ 2 * (A⁻¹ * SHat).trace) := by dsimp [valDual]; rw [hQM]; linarith [hvec_id]
    have hquad_eq : ⟪μ - μStar, A.toEuclideanLin (μ - μStar)⟫ =
        star (μ - μStar).ofLp ⬝ᵥ (A *ᵥ (μ - μStar).ofLp) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, star_trivial,
        Matrix.toLpLin_apply, dotProduct, mul_comm]
    have hA_nn : 0 ≤ ⟪μ - μStar, A.toEuclideanLin (μ - μStar)⟫ :=
      hquad_eq ▸ hA.posSemidef.dotProduct_mulVec_nonneg _
    have h2_nn : 0 ≤ γStar * (ρ ^ 2 - (‖μ - μHat‖ ^ 2 + S.trace + SHat.trace - 2 * C.trace)) :=
      mul_nonneg hγ0.le (by linarith)
    refine ⟨by linarith, fun heq ↦ ?_⟩
    have hA_zero : ⟪μ - μStar, A.toEuclideanLin (μ - μStar)⟫ = 0 := by linarith
    have h3_zero : γStar * S.trace - (Q * S).trace - 2 * γStar * C.trace +
        γStar ^ 2 * (A⁻¹ * SHat).trace = 0 := by linarith
    have hμ_eq : μ = μStar := by
      by_contra hne
      have hdiff_ne : (μ - μStar).ofLp ≠ 0 := fun h0 ↦
        hne (sub_eq_zero.mp (by simpa using congrArg (WithLp.toLp 2) h0))
      linarith [(Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hdiff_ne]
    have hS_eq : S = SStar := by rw [← hR_eq] at hschur_eq; exact hschur_eq h3_zero
    exact ⟨hμ_eq, by rw [hM_eq, hS_eq, hμ_eq]⟩
  have hStar_val : ⟪q, μStar⟫ + (Q * MStar).trace = valDual := by
    obtain ⟨hQS, hfoc_expand⟩ := trace_Q_mul_resolvent_conj (SHat := SHat) hQ hγ0 hγ_max
    have hQM : (Q * MStar).trace = (Q * SStar).trace + ⟪μStar, Q.toEuclideanLin μStar⟫ := by
      dsimp [MStar]; rw [Matrix.mul_add, Matrix.trace_add, trace_mul_outer hQ μStar]
    have hnorm_diff : ‖μHat - μStar‖ ^ 2 = ‖μHat‖ ^ 2 + ‖μStar‖ ^ 2 - 2 * ⟪μHat, μStar⟫ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm μStar μHat, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    have hAμ : ⟪μStar, A.toEuclideanLin μStar⟫ =
        γStar * ‖μStar‖ ^ 2 - ⟪μStar, Q.toEuclideanLin μStar⟫ := by
      dsimp [A]
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, Matrix.toLpLin_one,
        LinearMap.id_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hμb : ⟪μStar, b⟫ = γStar * ⟪μHat, μStar⟫ + (1 / 2 : ℝ) * ⟪q, μStar⟫ := by
      dsimp [b]
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm μStar μHat,
        real_inner_comm μStar q]
    have hbb : ⟪b, A⁻¹.toEuclideanLin b⟫ = ⟪μStar, b⟫ := real_inner_comm μStar b
    rw [hfoc_expand, ← hμStar_eq, hnorm_diff] at hfoc
    have hmul_foc := congrArg (fun x ↦ γStar * x) hfoc
    dsimp [valDual]; rw [hQM, hQS]; linarith [congrArg (inner ℝ μStar) hA_b]
  have hsup_eq : supportFunV ρ μHat SHat q Q = valDual :=
    le_antisymm (csSup_le ((secondMomentBall_nonempty hρ μHat hSHat).image _)
      (by rintro _ ⟨⟨μ, M⟩, hp, rfl⟩; exact (hgap hp).1))
      (hStar_val ▸ le_supportFunV_of_mem hρ hSHat hmem_Star q Q)
  refine ⟨hmem_Star, hsup_eq, fun p hp ↦ ?_⟩
  rw [hsup_eq]
  exact ⟨fun heq ↦ Prod.ext ((hgap hp).2 heq).1 ((hgap hp).2 heq).2,
    fun hp_eq ↦ by rw [hp_eq]; exact hStar_val⟩

/-- **Unique first-order optimality multiplier for `supportFunV`** (`lemma:extremal:support:V`):
if `SHat ≻ 0`, `ρ > 0`, `Q` is symmetric, and `λ_max(Q) > 0`, then there exists a unique
`γStar > λ_max(Q)` solving
`‖μHat - (γStar • 1 - Q)⁻¹ (q / 2 + γStar • μHat)‖² + Tr(SHat (1 - γStar (γStar • 1 - Q)⁻¹)²) = ρ²`.
-/
theorem existsUnique_foc_supportFunV [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosDef)
    (q : EuclideanSpace ℝ (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (hlam : 0 < Matrix.IsHermitian.eigenvalues₀ (Matrix.isHermitian_iff_isSymm.mpr hQ)
      ⟨0, Fintype.card_pos⟩) :
    ∃! γStar : ℝ,
      Matrix.IsHermitian.eigenvalues₀ (Matrix.isHermitian_iff_isSymm.mpr hQ)
        ⟨0, Fintype.card_pos⟩ < γStar ∧
        ‖μHat - (γStar • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹.toEuclideanLin
            ((1 / 2 : ℝ) • q + γStar • μHat)‖ ^ 2 +
          Matrix.trace (SHat * ((1 : Matrix (Fin n) (Fin n) ℝ) -
            γStar • (γStar • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹) ^ 2) = ρ ^ 2 := by
  set hQh : Q.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hQ
  set u := hQh.eigenvectorBasis
  let lamMax : ℝ := Matrix.IsHermitian.eigenvalues₀ hQh ⟨0, Fintype.card_pos⟩
  have hlamMax_eq : lamMax = Matrix.IsHermitian.maxEigenvalue hQh :=
    (Matrix.IsHermitian.maxEigenvalue_def hQh).symm
  let c : Fin n → ℝ := fun i ↦
    (hQh.eigenvalues i * ⟪u i, μHat⟫ + ⟪u i, q⟫ / 2) ^ 2 +
      ⟪u i, SHat.toEuclideanLin (u i)⟫ * (hQh.eigenvalues i) ^ 2
  have hd_pos : ∀ i : Fin n, 0 < ⟪u i, SHat.toEuclideanLin (u i)⟫ := fun i ↦ by
    have hmin := Matrix.IsHermitian.minEigenvalue_mul_norm_sq_le_re_inner hSHat.isHermitian (u i)
    rw [u.norm_eq_one i, one_pow, mul_one, RCLike.re_to_real] at hmin
    exact lt_of_lt_of_le (Matrix.PosDef.minEigenvalue_pos hSHat) hmin
  obtain ⟨i₀, hi₀⟩ := (Matrix.IsHermitian.isGreatest_range_eigenvalues_maxEigenvalue hQh).1
  rw [← hlamMax_eq] at hi₀
  have hci₀ : 0 < c i₀ := by
    dsimp [c]; rw [hi₀]
    linarith [sq_nonneg (lamMax * ⟪u i₀, μHat⟫ + ⟪u i₀, q⟫ / 2),
      mul_pos (hd_pos i₀) (sq_pos_of_pos hlam)]
  obtain ⟨γStar, ⟨hγ_gt, hγ_sum⟩, huniq⟩ := existsUnique_sum_div_sq_eq_of_pole (c := c)
    (fun i ↦ hlamMax_eq ▸ Matrix.IsHermitian.eigenvalues_le_maxEigenvalue hQh i)
    (fun i ↦ add_nonneg (sq_nonneg _) (mul_nonneg (hd_pos i).le (sq_nonneg _)))
    ⟨i₀, hi₀, hci₀⟩ (sq_pos_of_pos hρ)
  have heq : ∀ γ : ℝ, lamMax < γ →
      (∑ i : Fin n, c i / (γ - hQh.eigenvalues i) ^ 2) =
        ‖μHat - (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹.toEuclideanLin
            ((1 / 2 : ℝ) • q + γ • μHat)‖ ^ 2 +
          Matrix.trace (SHat * ((1 : Matrix (Fin n) (Fin n) ℝ) -
            γ • (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹) ^ 2) := fun γ hγ ↦ by
    simpa only [c] using (foc_supportFunV_eq_sum μHat q hQ SHat (hlamMax_eq ▸ hγ)).symm
  exact ⟨γStar, ⟨hγ_gt, (heq γStar hγ_gt).symm.trans hγ_sum⟩,
    fun γ' ⟨h1, h2⟩ ↦ huniq γ' ⟨h1, (heq γ' h1).trans h2⟩⟩

/-- **Unique primal maximizer for `supportFunV`** (`lemma:extremal:support:V`):
if `SHat ≻ 0`, `ρ > 0`, `Q` is symmetric, and `λ_max(Q) > 0`, then the unique root
`γStar > λ_max(Q)` of the first-order condition produces the unique maximizer `(μStar, MStar)` of
`supportFunV` on `secondMomentBall ρ μHat SHat`. -/
theorem existsUnique_maximizer_supportFunV [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosDef)
    (q : EuclideanSpace ℝ (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (hlam : 0 < Matrix.IsHermitian.eigenvalues₀ (Matrix.isHermitian_iff_isSymm.mpr hQ)
      ⟨0, Fintype.card_pos⟩) :
    ∃! γStar : ℝ,
      Matrix.IsHermitian.eigenvalues₀ (Matrix.isHermitian_iff_isSymm.mpr hQ)
        ⟨0, Fintype.card_pos⟩ < γStar ∧
        ‖μHat - (γStar • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹.toEuclideanLin
            ((1 / 2 : ℝ) • q + γStar • μHat)‖ ^ 2 +
          Matrix.trace (SHat * ((1 : Matrix (Fin n) (Fin n) ℝ) -
            γStar • (γStar • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹) ^ 2) = ρ ^ 2 ∧
        let μStar := (γStar • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹.toEuclideanLin
          (γStar • μHat + (1 / 2 : ℝ) • q)
        let SStar := ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 / γStar) • Q)⁻¹ * SHat *
          ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 / γStar) • Q)⁻¹
        let MStar := SStar + Matrix.of (fun i j ↦ μStar i * μStar j)
        (μStar, MStar) ∈ secondMomentBall ρ μHat SHat ∧
          supportFunV ρ μHat SHat q Q =
            γStar * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) +
              γStar ^ 2 * Matrix.trace ((γStar • 1 - Q)⁻¹ * SHat) +
              ⟪γStar • μHat + (1 / 2 : ℝ) • q, μStar⟫ ∧
          (∀ p ∈ secondMomentBall ρ μHat SHat,
            ⟪q, p.1⟫ + Matrix.trace (Q * p.2) = supportFunV ρ μHat SHat q Q ↔
              p = (μStar, MStar)) := by
  obtain ⟨γStar, ⟨hγ_gt, hfoc⟩, hγ_uniq⟩ :=
    existsUnique_foc_supportFunV hρ μHat hSHat q hQ hlam
  have hγ_max :
      Matrix.IsHermitian.maxEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hQ) < γStar := by
    rw [Matrix.IsHermitian.maxEigenvalue_def]; exact hγ_gt
  obtain ⟨hmem, hsup, huniq⟩ :=
    extremal_supportFunV_of_gt hρ.le μHat hSHat.posSemidef q hQ (hlam.trans hγ_gt) hγ_max hfoc
  exact ⟨γStar, ⟨hγ_gt, hfoc, hmem, hsup, huniq⟩, fun γ' ⟨h1, h2, _⟩ ↦ hγ_uniq γ' ⟨h1, h2⟩⟩

private lemma supportFunV_eq_sInf_of_posDef_pos [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosDef)
    (q : EuclideanSpace ℝ (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    let hQh := Matrix.isHermitian_iff_isSymm.mpr hQ
    (∃ γ : ℝ, 0 < γ ∧ Matrix.IsHermitian.maxEigenvalue hQh < γ ∧
      ‖μHat - (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹.toEuclideanLin
          ((1 / 2 : ℝ) • q + γ • μHat)‖ ^ 2 +
        Matrix.trace (SHat * ((1 : Matrix (Fin n) (Fin n) ℝ) -
          γ • (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹) ^ 2) = ρ ^ 2) ∨
    (∃ z₀ : ℝ,
      (Matrix.fromBlocks ((0 : ℝ) • 1 - Q) ((0 : ℝ) • CFC.sqrt SHat)
        ((0 : ℝ) • CFC.sqrt SHat) (0 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      (Matrix.homogQuadMatrix ((0 : ℝ) • 1 - Q)
        (fun i ↦ ((0 : ℝ) • μHat + (1 / 2 : ℝ) • q) i) z₀).PosSemidef ∧
      ∃ (μ₀ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ),
        (μ₀, S₀) ∈ meanCovBall ρ μHat SHat ∧
        ⟪q, μ₀⟫ + (Q * (S₀ + Matrix.of (fun i j ↦ μ₀ i * μ₀ j))).trace = z₀) := by
  intro hQh
  by_cases hlam : 0 < Matrix.IsHermitian.maxEigenvalue hQh
  · have hlam0 : 0 < Matrix.IsHermitian.eigenvalues₀ hQh ⟨0, Fintype.card_pos⟩ := by
      rwa [← Matrix.IsHermitian.maxEigenvalue_def]
    obtain ⟨γ, ⟨hγ_gt, hfoc⟩, _⟩ := existsUnique_foc_supportFunV hρ μHat hSHat q hQ hlam0
    exact Or.inl ⟨γ, hlam0.trans hγ_gt, by rwa [Matrix.IsHermitian.maxEigenvalue_def], hfoc⟩
  · push Not at hlam
    set u := hQh.eigenvectorBasis
    let c : Fin n → ℝ := fun i ↦
      (hQh.eigenvalues i * ⟪u i, μHat⟫ + ⟪u i, q⟫ / 2) ^ 2 +
        ⟪u i, SHat.toEuclideanLin (u i)⟫ * (hQh.eigenvalues i) ^ 2
    have hd_pos : ∀ i : Fin n, 0 < ⟪u i, SHat.toEuclideanLin (u i)⟫ := fun i ↦ by
      have hmin := Matrix.IsHermitian.minEigenvalue_mul_norm_sq_le_re_inner hSHat.isHermitian (u i)
      rw [u.norm_eq_one i, one_pow, mul_one, RCLike.re_to_real] at hmin
      exact lt_of_lt_of_le (Matrix.PosDef.minEigenvalue_pos hSHat) hmin
    have ha : ∀ i, hQh.eigenvalues i ≤ 0 := fun i ↦
      (Matrix.IsHermitian.eigenvalues_le_maxEigenvalue hQh i).trans hlam
    have hc : ∀ i, 0 ≤ c i := fun i ↦
      add_nonneg (sq_nonneg _) (mul_nonneg (hd_pos i).le (sq_nonneg _))
    by_cases hpole : ∃ i₀ : Fin n, hQh.eigenvalues i₀ = 0 ∧ ⟪u i₀, q⟫ ≠ 0
    · obtain ⟨i₀, hi₀_eq, hi₀_q⟩ := hpole
      have hci₀ : 0 < c i₀ := by
        dsimp [c]; rw [hi₀_eq, zero_mul, zero_add]
        nlinarith [sq_pos_of_ne_zero (div_ne_zero hi₀_q two_ne_zero), hd_pos i₀]
      obtain ⟨γ, ⟨hγ0, hγ_sum⟩, _⟩ := existsUnique_sum_div_sq_eq_of_pole (c := c) ha hc
        ⟨i₀, hi₀_eq, hci₀⟩ (sq_pos_of_pos hρ)
      exact Or.inl ⟨γ, hγ0, hlam.trans_lt hγ0,
        (foc_supportFunV_eq_sum μHat q hQ SHat (hlam.trans_lt hγ0)).trans hγ_sum⟩
    · push Not at hpole
      let L₀ : ℝ := ∑ i : Fin n,
        if hQh.eigenvalues i = 0 then 0 else c i / (hQh.eigenvalues i) ^ 2
      by_cases hL : ρ ^ 2 < L₀
      · have hsome : ∃ i₀ : Fin n, 0 < c i₀ := by
          by_contra! hle
          have hL0 : L₀ = 0 := Finset.sum_eq_zero fun i _ ↦ by
            split_ifs <;> simp [le_antisymm (hle i) (hc i)]
          linarith [sq_pos_of_pos hρ]
        let s_neg := Finset.univ.filter fun i : Fin n ↦ hQh.eigenvalues i < 0
        have hs_eq : ∀ {γ : ℝ}, 0 < γ →
            ∑ i : Fin n, c i / (γ - hQh.eigenvalues i) ^ 2 =
              ∑ i ∈ s_neg, c i / (γ - hQh.eigenvalues i) ^ 2 := fun {γ} _ ↦ by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i : Fin n ↦ hQh.eigenvalues i < 0)]
          have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ hQh.eigenvalues i < 0),
              c i / (γ - hQh.eigenvalues i) ^ 2 = 0 := Finset.sum_eq_zero fun i hi ↦ by
            have hi0 : hQh.eigenvalues i = 0 :=
              le_antisymm (ha i) (not_lt.mp (Finset.mem_filter.mp hi).2)
            simp [c, hi0, hpole i hi0]
          rw [h0, add_zero]
        have hval_zero : (∑ i ∈ s_neg, c i / ((0 : ℝ) - hQh.eigenvalues i) ^ 2) = L₀ := by
          dsimp [L₀]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i : Fin n ↦ hQh.eigenvalues i < 0)]
          have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ hQh.eigenvalues i < 0),
              (if hQh.eigenvalues i = 0 then 0 else c i / (hQh.eigenvalues i) ^ 2) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              simp [le_antisymm (ha i) (not_lt.mp (Finset.mem_filter.mp hi).2)]
          rw [h0, add_zero]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [(Finset.mem_filter.mp hi).2.ne, ↓reduceIte]; ring
        have hcont0 : ContinuousAt (fun γ : ℝ ↦ ∑ i ∈ s_neg, c i / (γ - hQh.eigenvalues i) ^ 2)
            0 := by
          have hgen : ∀ s : Finset (Fin n), (∀ i ∈ s, hQh.eigenvalues i < 0) →
              ContinuousAt (fun γ : ℝ ↦ ∑ i ∈ s, c i / (γ - hQh.eigenvalues i) ^ 2) 0 := by
            intro s
            refine Finset.induction_on s (fun _ ↦ by simpa using continuousAt_const)
              fun i t hit ih hsub ↦ ?_
            simp only [Finset.sum_insert hit]
            have hi_neg : hQh.eigenvalues i < 0 := hsub i (Finset.mem_insert_self i t)
            refine (continuousAt_const.div ((continuousAt_id.sub continuousAt_const).pow 2)
              (pow_ne_zero 2 (by simp only [Pi.sub_apply, id_eq]; linarith))).add
              (ih fun j hj ↦ hsub j (Finset.mem_insert_of_mem hj))
          exact hgen s_neg fun i hi ↦ (Finset.mem_filter.mp hi).2
        have hev : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            ρ ^ 2 < ∑ i ∈ s_neg, c i / (γ - hQh.eigenvalues i) ^ 2 ∧ 0 < γ :=
          ((hcont0.tendsto.eventually (lt_mem_nhds (by rwa [hval_zero]))).filter_mono
            nhdsWithin_le_nhds).and self_mem_nhdsWithin
        obtain ⟨γ₁, hgt₁, hγ₁0⟩ := hev.exists
        obtain ⟨γ, ⟨hγ0, hγ_sum⟩, _⟩ := existsUnique_sum_div_sq_eq (c := c) ha hc
          ⟨γ₁, hγ₁0, (hs_eq hγ₁0).symm ▸ hgt₁.le⟩ hsome (sq_pos_of_pos hρ)
        exact Or.inl ⟨γ, hγ0, hlam.trans_lt hγ0,
          (foc_supportFunV_eq_sum μHat q hQ SHat (hlam.trans_lt hγ0)).trans hγ_sum⟩
      · push Not at hL
        let z₀ : ℝ := ∑ i : Fin n,
          if hQh.eigenvalues i = 0 then 0 else (⟪u i, q⟫ / 2) ^ 2 / (-hQh.eigenvalues i)
        have hblk_Z0 : (Matrix.fromBlocks ((0 : ℝ) • 1 - Q) ((0 : ℝ) • CFC.sqrt SHat)
            ((0 : ℝ) • CFC.sqrt SHat) (0 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
          rw [zero_smul, zero_sub, zero_smul, Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨by ext (i | i) (j | j) <;> simp [hQ.apply], fun w ↦ ?_⟩
          simp only [dotProduct, star_trivial, Matrix.mulVec, Fintype.sum_sum_type,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.zero_apply, zero_mul, mul_zero,
            Finset.sum_const_zero, add_zero]
          let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ w (Sum.inl i))
          have hv : (∑ x : Fin n, w (Sum.inl x) * ∑ y : Fin n, -Q x y * w (Sum.inl y)) =
              -⟪v, Q.toEuclideanLin v⟫ := by
            simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
              Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_neg, neg_mul,
              Finset.sum_neg_distrib]
            congr 1; exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
          rw [hv, neg_nonneg]
          have hmax := Matrix.IsHermitian.re_inner_le_maxEigenvalue_mul_norm_sq hQh v
          rw [RCLike.re_to_real] at hmax
          exact hmax.trans (mul_nonpos_of_nonpos_of_nonneg hlam (sq_nonneg _))
        have hblk_z0 : (Matrix.homogQuadMatrix ((0 : ℝ) • 1 - Q)
            (fun i ↦ ((0 : ℝ) • μHat + (1 / 2 : ℝ) • q) i) z₀).PosSemidef := by
          simp only [zero_smul, zero_sub, zero_add]
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨(Matrix.isHermitian_iff_isSymm.mpr hQ).neg.isSymm.homogQuadMatrix _ _, fun w ↦ ?_⟩
          let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ w (Sum.inl i))
          let t : ℝ := w (Sum.inr ())
          rw [show w = (fun i ↦ x i) ⊕ᵥ (fun _ : Unit ↦ t) by ext (i | _) <;> rfl,
            star_trivial, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]
          have hquad_negQ : (fun i ↦ x i) ⬝ᵥ (-Q) *ᵥ (fun i ↦ x i) =
              ∑ i : Fin n, (-hQh.eigenvalues i) * ⟪u i, x⟫ ^ 2 := by
            have h1 : (fun i ↦ x i) ⬝ᵥ (-Q) *ᵥ (fun i ↦ x i) = -⟪x, Q.toEuclideanLin x⟫ := by
              simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, neg_mul, mul_neg,
                Finset.sum_neg_distrib, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
                Matrix.toLpLin_apply]
              congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
            have hrepr : x = ∑ i : Fin n, ⟪u i, x⟫ • u i := (u.sum_repr' x).symm
            have hQx : Q.toEuclideanLin x =
                ∑ i : Fin n, (hQh.eigenvalues i * ⟪u i, x⟫) • u i := by
              conv_lhs => rw [hrepr]
              rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis]
              change ⟪u i, x⟫ • (hQh.eigenvalues i • u i) = _
              rw [smul_smul, mul_comm]
            rw [h1, hQx]; nth_rw 1 [hrepr]
            simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial,
              ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hsum_i : ∑ j : Fin n, ⟪u j, x⟫ * ⟪u j, u i⟫ = ⟪u i, x⟫ := by
              simp_rw [u.inner_eq_ite _ i]
              simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
                ↓reduceIte]
            rw [hsum_i]; ring
          have hlin_q : (fun i ↦ ((1 / 2 : ℝ) • q) i) ⬝ᵥ (fun i ↦ x i) =
              ∑ i : Fin n, (⟪u i, q⟫ / 2) * ⟪u i, x⟫ := by
            have h1 : (fun i ↦ ((1 / 2 : ℝ) • q) i) ⬝ᵥ (fun i ↦ x i) = ⟪(1 / 2 : ℝ) • q, x⟫ := by
              simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
                PiLp.smul_apply, smul_eq_mul]
              exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
            rw [h1, inner_smul_left, conj_trivial]
            nth_rw 1 [(u.sum_repr' q).symm]
            simp only [sum_inner, inner_smul_left, conj_trivial, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
          rw [hquad_negQ, hlin_q]
          dsimp [z₀]
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_nonneg fun i _ ↦ ?_
          by_cases hi0 : hQh.eigenvalues i = 0
          · simp [hi0, hpole i hi0]
          · simp only [hi0, ↓reduceIte]
            have hneg : 0 < -hQh.eigenvalues i := by linarith [lt_of_le_of_ne (ha i) hi0]
            have hrt : Real.sqrt (-hQh.eigenvalues i) ^ 2 = -hQh.eigenvalues i :=
              Real.sq_sqrt hneg.le
            have hrt_ne : Real.sqrt (-hQh.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hneg).ne'
            have hsq : (-hQh.eigenvalues i) * ⟪u i, x⟫ ^ 2 +
                2 * t * ((⟪u i, q⟫ / 2) * ⟪u i, x⟫) +
                ((⟪u i, q⟫ / 2) ^ 2 / (-hQh.eigenvalues i)) * t ^ 2 =
                (Real.sqrt (-hQh.eigenvalues i) * ⟪u i, x⟫ +
                  t * (⟪u i, q⟫ / 2) / Real.sqrt (-hQh.eigenvalues i)) ^ 2 := by
              field_simp; rw [hrt]; ring
            rw [hsq]; exact sq_nonneg _
        let μ₀ : EuclideanSpace ℝ (Fin n) := ∑ i : Fin n,
          (if hQh.eigenvalues i = 0 then ⟪u i, μHat⟫
            else (⟪u i, q⟫ / 2) / (-hQh.eigenvalues i)) • u i
        let Pker : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r s ↦
          ∑ i : Fin n, if hQh.eigenvalues i = 0 then u i r * u i s else 0
        have hPker_psd : Pker.PosSemidef := by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨?_, fun x ↦ ?_⟩
          · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
            ext r s; simp only [Pker, Matrix.transpose_apply, Matrix.of_apply]
            exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
          · simp only [dotProduct, star_trivial, Matrix.mulVec, Pker, Matrix.of_apply]
            have hexp : ∑ r : Fin n, x r * ∑ s : Fin n,
                (∑ i : Fin n, if hQh.eigenvalues i = 0 then u i r * u i s else 0) * x s =
                ∑ i : Fin n, if hQh.eigenvalues i = 0 then (∑ r : Fin n, x r * u i r) ^ 2
                  else 0 := by
              calc ∑ r : Fin n, x r * ∑ s : Fin n,
                    (∑ i : Fin n, if hQh.eigenvalues i = 0 then u i r * u i s else 0) * x s
                  = ∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin n,
                      (if hQh.eigenvalues i = 0 then (x r * u i r) * (x s * u i s) else 0) :=
                    Finset.sum_congr rfl fun r _ ↦ by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
                      rw [Finset.sum_mul, Finset.mul_sum]
                      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
                _ = ∑ r : Fin n, ∑ i : Fin n, ∑ s : Fin n,
                      (if hQh.eigenvalues i = 0 then (x r * u i r) * (x s * u i s) else 0) :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                _ = ∑ i : Fin n, ∑ r : Fin n, ∑ s : Fin n,
                      (if hQh.eigenvalues i = 0 then (x r * u i r) * (x s * u i s) else 0) :=
                    Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun i _ ↦ by
                    split_ifs
                    · rw [sq, Finset.sum_mul]
                      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
                    · simp
            rw [hexp]; exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
        have hPker_u : ∀ i : Fin n, Pker.toEuclideanLin (u i) =
            if hQh.eigenvalues i = 0 then u i else 0 := fun i ↦ by
          ext r; simp only [Pker, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
          have hswap : ∑ s : Fin n,
              (∑ j : Fin n, if hQh.eigenvalues j = 0 then u j r * u j s else 0) * u i s =
              ∑ j : Fin n, if hQh.eigenvalues j = 0 then u j r * ∑ s : Fin n, u j s * u i s
                else 0 := by
            calc ∑ s : Fin n,
                  (∑ j : Fin n, if hQh.eigenvalues j = 0 then u j r * u j s else 0) * u i s
                = ∑ s : Fin n, ∑ j : Fin n,
                    (if hQh.eigenvalues j = 0 then u j r * (u j s * u i s) else 0) :=
                  Finset.sum_congr rfl fun s _ ↦ by
                    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
              _ = ∑ j : Fin n, ∑ s : Fin n,
                    (if hQh.eigenvalues j = 0 then u j r * (u j s * u i s) else 0) :=
                  Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun j _ ↦ by
                  split_ifs
                  · exact (Finset.mul_sum _ _ _).symm
                  · simp
          have hcol : ∀ j : Fin n, ∑ s : Fin n, u j s * u i s = if j = i then 1 else 0 := fun j ↦ by
            have h := u.inner_eq_ite j i; rw [PiLp.inner_apply] at h
            simp only [RCLike.inner_apply, conj_trivial] at h
            exact (Finset.sum_congr rfl fun s _ ↦ mul_comm _ _).trans h
          rw [hswap]; simp_rw [hcol, mul_ite, mul_one, mul_zero]
          have hite : ∀ j : Fin n,
              (if hQh.eigenvalues j = 0 then if j = i then (u j).ofLp r else 0 else 0) =
                if j = i then (if hQh.eigenvalues i = 0 then (u i).ofLp r else 0) else 0 :=
            fun j ↦ by
              by_cases hji : j = i
              · subst hji; simp
              · simp [hji]
          simp_rw [hite]; rw [Finset.sum_ite_eq' Finset.univ i]
          simp only [Finset.mem_univ, ↓reduceIte]; split_ifs <;> simp
        let S₀ : Matrix (Fin n) (Fin n) ℝ := Pker * SHat * Pker
        have hS₀_psd : S₀.PosSemidef := by
          rw [show S₀ = Pker * SHat * Pkerᴴ by rw [hPker_psd.isHermitian.eq]]
          exact hSHat.posSemidef.mul_mul_conjTranspose_same Pker
        have hμ₀_i : ∀ i, ⟪u i, μ₀⟫ = if hQh.eigenvalues i = 0 then ⟪u i, μHat⟫
            else (⟪u i, q⟫ / 2) / (-hQh.eigenvalues i) := fun i ↦ by
          dsimp [μ₀]; rw [inner_sum]; simp_rw [inner_smul_right, u.inner_eq_ite i]; simp
        have hG₀ : gelbrichDistSq μ₀ μHat S₀ SHat = L₀ := by
          rw [gelbrichDistSq_conj_posSemidef μ₀ μHat hSHat.posSemidef hPker_psd]
          have hμ_diff : ‖μ₀ - μHat‖ ^ 2 = ∑ i : Fin n, if hQh.eigenvalues i = 0 then 0 else
              (hQh.eigenvalues i * ⟪u i, μHat⟫ + ⟪u i, q⟫ / 2) ^ 2 / (hQh.eigenvalues i) ^ 2 := by
            rw [show ‖μ₀ - μHat‖ ^ 2 = ∑ i : Fin n, ⟪u i, μ₀ - μHat⟫ ^ 2 by
              simpa only [Real.norm_eq_abs, sq_abs] using (u.sum_sq_norm_inner_right _).symm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_sub_right, hμ₀_i i]
            split_ifs with hi0
            · simp
            · rw [show (⟪u i, q⟫ / 2) / (-hQh.eigenvalues i) - ⟪u i, μHat⟫ =
                -(hQh.eigenvalues i * ⟪u i, μHat⟫ + ⟪u i, q⟫ / 2) / hQh.eigenvalues i by
                field_simp; ring, div_pow, neg_sq]
          have htr_S : Matrix.trace (SHat * (1 - Pker) ^ 2) = ∑ i : Fin n,
              if hQh.eigenvalues i = 0 then 0 else
                ⟪u i, SHat.toEuclideanLin (u i)⟫ * (hQh.eigenvalues i) ^ 2 /
                  (hQh.eigenvalues i) ^ 2 := by
            have hP2 : Pker * Pker = Pker := by
              have h1 : ∀ v : EuclideanSpace ℝ (Fin n),
                  Pker.toEuclideanLin (Pker.toEuclideanLin v) = Pker.toEuclideanLin v := fun v ↦ by
                conv_lhs => rw [(u.sum_repr' v).symm]
                conv_rhs => rw [(u.sum_repr' v).symm]
                simp only [map_sum, map_smul, hPker_u]
                exact Finset.sum_congr rfl fun i _ ↦ by split_ifs with hi0 <;> simp [hPker_u i, hi0]
              ext r s
              have he : (Pker * Pker).toEuclideanLin (EuclideanSpace.basisFun (Fin n) ℝ s) =
                  Pker.toEuclideanLin (EuclideanSpace.basisFun (Fin n) ℝ s) := by
                rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, h1]
              simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
                congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v r) he
            have hPsq : (1 - Pker) ^ 2 = 1 - Pker := by rw [sq]; noncomm_ring [hP2]
            rw [hPsq, Matrix.trace_mul_comm, trace_eq_sum_inner_orthonormalBasis u]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hsym : (1 - Pker)ᴴ = 1 - Pker := by
              rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPker_psd.isHermitian.eq]
            rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, ← LinearMap.adjoint_inner_left,
              ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hsym, map_sub, LinearMap.sub_apply,
              Matrix.toLpLin_one, LinearMap.id_apply, hPker_u i]
            split_ifs with hi0
            · simp
            · simp only [sub_zero]; field_simp
          rw [hμ_diff, htr_S, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp [L₀, c]; split_ifs <;> ring
        have hobj₀ : ⟪q, μ₀⟫ + (Q * (S₀ + Matrix.of (fun i j ↦ μ₀ i * μ₀ j))).trace = z₀ := by
          have hQS₀ : (Q * S₀).trace = 0 := by
            rw [Matrix.trace_mul_comm, trace_eq_sum_inner_orthonormalBasis u]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, ← LinearMap.adjoint_inner_left,
              ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hS₀_psd.isHermitian.eq,
              Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis, inner_smul_right]
            have hS₀_u : S₀.toEuclideanLin (u i) =
                (Pker * SHat).toEuclideanLin (Pker.toEuclideanLin (u i)) := by
              dsimp [S₀]; rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
            rw [hS₀_u, hPker_u i]; split_ifs with hi0 <;> simp [hi0]
          have hqμ₀ : ⟪q, μ₀⟫ = ∑ i : Fin n, if hQh.eigenvalues i = 0 then 0 else
              2 * ((⟪u i, q⟫ / 2) ^ 2 / (-hQh.eigenvalues i)) := by
            dsimp [μ₀]; rw [inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_smul_right, real_inner_comm (u i) q]
            split_ifs with hi0
            · rw [hpole i hi0]; ring
            · ring
          have hμQμ₀ : ⟪μ₀, Q.toEuclideanLin μ₀⟫ = ∑ i : Fin n,
              if hQh.eigenvalues i = 0 then 0 else
                -((⟪u i, q⟫ / 2) ^ 2 / (-hQh.eigenvalues i)) := by
            have h1 : Q.toEuclideanLin μ₀ = ∑ i : Fin n,
                (if hQh.eigenvalues i = 0 then 0
                  else hQh.eigenvalues i * ((⟪u i, q⟫ / 2) / (-hQh.eigenvalues i))) • u i := by
              dsimp [μ₀]; rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis]
              change _ • (hQh.eigenvalues i • u i) = _; rw [smul_smul]
              split_ifs with hi0
              · simp [hi0]
              · rw [mul_comm]
            rw [h1, inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_smul_right, real_inner_comm (u i) μ₀, hμ₀_i i]
            split_ifs with hi0
            · simp
            · field_simp
          rw [Matrix.mul_add, Matrix.trace_add, hQS₀, zero_add, trace_mul_outer hQ μ₀, hqμ₀,
            hμQμ₀, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        exact Or.inr ⟨z₀, hblk_Z0, hblk_z0, μ₀, S₀,
          (mem_meanCovBall_iff_sq hρ.le).mpr ⟨hS₀_psd, hG₀.le.trans hL⟩, hobj₀⟩

/-- **Tractable conic reformulation of `supportFunV`** (`proposition:support:V`):
for any `0 ≤ ρ`, `μHat ∈ ℝ^n`, `SHat ∈ S_+^n`, `q ∈ ℝ^n`, and symmetric `Q ∈ Sym^n`,
`supportFunV ρ μHat SHat q Q` equals the optimal value of its dual semidefinite program. -/
theorem supportFunV_eq_sInf {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (q : EuclideanSpace ℝ (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    supportFunV ρ μHat SHat q Q =
      sInf {val : ℝ | ∃ (γ z : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ),
        0 ≤ γ ∧
          (Matrix.fromBlocks (γ • 1 - Q) (γ • CFC.sqrt SHat)
            (γ • CFC.sqrt SHat) Z).PosSemidef ∧
          (Matrix.homogQuadMatrix (γ • 1 - Q)
            (fun i ↦ (γ • μHat + (1 / 2 : ℝ) • q) i) z).PosSemidef ∧
          val = γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + Z.trace + z} := by
  let DualSet : Set ℝ :=
    {val : ℝ | ∃ (γ z : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ),
      0 ≤ γ ∧
        (Matrix.fromBlocks (γ • 1 - Q) (γ • CFC.sqrt SHat) (γ • CFC.sqrt SHat) Z).PosSemidef ∧
        (Matrix.homogQuadMatrix (γ • 1 - Q)
          (fun i ↦ (γ • μHat + (1 / 2 : ℝ) • q) i) z).PosSemidef ∧
        val = γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + Z.trace + z}
  have hweak : ∀ val ∈ DualSet, supportFunV ρ μHat SHat q Q ≤ val := by
    rintro _ ⟨γ, z, Z, hγ, hblkZ, hblk_z, rfl⟩
    refine csSup_le ((secondMomentBall_nonempty hρ μHat hSHat).image _) ?_
    rintro _ ⟨⟨μ, M⟩, hp, rfl⟩; dsimp only
    rw [mem_secondMomentBall_iff, mem_meanCovBall_iff_sq hρ] at hp; obtain ⟨_, hS, hGle⟩ := hp
    set S := M - Matrix.of (fun i j ↦ μ i * μ j)
    have hQM : (Q * M).trace = (Q * S).trace + ⟪μ, Q.toEuclideanLin μ⟫ := by
      rw [show M = S + Matrix.of (fun i j ↦ μ i * μ j) from (sub_add_cancel M _).symm,
        Matrix.mul_add, Matrix.trace_add, trace_mul_outer hQ μ]
    have hmat := trace_mul_le_of_posSemidef_fromBlocks hS hSHat hblkZ
    have hvec_psd := hblk_z.dotProduct_mulVec_nonneg ((-μ.ofLp) ⊕ᵥ fun _ : Unit ↦ (1 : ℝ))
    have hvec_eq : star ((-μ.ofLp) ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ
        Matrix.homogQuadMatrix (γ • 1 - Q) (fun i ↦ (γ • μHat + (1 / 2 : ℝ) • q) i) z *ᵥ
          ((-μ.ofLp) ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) =
        γ * ‖μ‖ ^ 2 - ⟪μ, Q.toEuclideanLin μ⟫ - 2 * γ * ⟪μHat, μ⟫ - ⟪q, μ⟫ + z := by
      rw [star_trivial, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]
      have h1 : (-μ.ofLp) ⬝ᵥ (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q) *ᵥ (-μ.ofLp) =
          γ * ‖μ‖ ^ 2 - ⟪μ, Q.toEuclideanLin μ⟫ := by
        have ha : (-μ.ofLp) ⬝ᵥ (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q) *ᵥ (-μ.ofLp) =
            ⟪-μ, (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q).toEuclideanLin (-μ)⟫ := by
          simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
            Matrix.toLpLin_apply, Pi.neg_apply, Matrix.mulVec]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [ha, map_neg, inner_neg_left, inner_neg_right, neg_neg, map_sub, LinearMap.sub_apply,
          map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply, inner_sub_right,
          inner_smul_right, real_inner_self_eq_norm_sq]
      have h2 : (fun i ↦ (γ • μHat + (1 / 2 : ℝ) • q) i) ⬝ᵥ (-μ.ofLp) =
          -γ * ⟪μHat, μ⟫ - (1 / 2 : ℝ) * ⟪q, μ⟫ := by
        have hb : (fun i ↦ (γ • μHat + (1 / 2 : ℝ) • q) i) ⬝ᵥ (-μ.ofLp) =
            ⟪γ • μHat + (1 / 2 : ℝ) • q, -μ⟫ := by
          simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Pi.neg_apply]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [hb, inner_neg_right, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial,
          conj_trivial]; ring
      rw [h1, h2]; ring
    rw [hvec_eq] at hvec_psd
    have hnorm_diff : ‖μ - μHat‖ ^ 2 - ‖μHat‖ ^ 2 = ‖μ‖ ^ 2 - 2 * ⟪μHat, μ⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sub_left,
        inner_sub_right, inner_sub_right, real_inner_comm μ μHat, real_inner_self_eq_norm_sq]; ring
    rw [gelbrichDistSq_def] at hGle
    have hγG : γ * ‖μ - μHat‖ ^ 2 + γ * S.trace + γ * SHat.trace -
        2 * γ * (CFC.sqrt (CFC.sqrt S * SHat * CFC.sqrt S)).trace ≤ γ * ρ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hGle hγ; linarith
    have hγnorm : γ * ‖μ - μHat‖ ^ 2 - γ * ‖μHat‖ ^ 2 = γ * ‖μ‖ ^ 2 - 2 * γ * ⟪μHat, μ⟫ := by
      nlinarith
    rw [hQM]; linarith
  by_cases hn : n = 0
  · subst hn
    have h0_mem : (0 : ℝ) ∈ DualSet := by
      refine ⟨0, 0, 0, le_rfl, ?_, ?_, by simp [Subsingleton.elim μHat 0]⟩
      · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        exact ⟨by ext (i | i) (j | j) <;> exact Fin.elim0 i,
          fun x ↦ by rw [Subsingleton.elim x 0]; simp⟩
      · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun x ↦ ?_⟩
        · ext (i | _) (j | _)
          · exact Fin.elim0 i
          · exact Fin.elim0 i
          · exact Fin.elim0 j
          · rfl
        · rw [show x = (fun i : Fin 0 ↦ x (Sum.inl i)) ⊕ᵥ (fun _ : Unit ↦ x (Sum.inr ())) by
              ext (i | _) <;> rfl,
            star_trivial, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]
          simp
    have hsup0 : supportFunV ρ μHat SHat q Q = 0 := by
      obtain ⟨p, _, hp_eq⟩ := exists_maximizer_supportFunV hρ μHat hSHat q Q
      rw [← hp_eq, Subsingleton.elim q 0, Subsingleton.elim (Q * p.2) 0]; simp
    exact le_antisymm (le_csInf ⟨0, h0_mem⟩ hweak)
      ((csInf_le ⟨supportFunV ρ μHat SHat q Q, hweak⟩ h0_mem).trans_eq hsup0.symm)
  have : NeZero n := ⟨hn⟩
  set hQh : Q.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hQ
  have hdual_mem_of_gt : ∀ γ : ℝ, 0 < γ → Matrix.IsHermitian.maxEigenvalue hQh < γ →
      γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + γ ^ 2 * Matrix.trace ((γ • 1 - Q)⁻¹ * SHat) +
        ⟪γ • μHat + (1 / 2 : ℝ) • q,
          (γ • 1 - Q)⁻¹.toEuclideanLin (γ • μHat + (1 / 2 : ℝ) • q)⟫ ∈ DualSet := by
    intro γ hγ0 hγ_max
    set A := γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q
    set b := γ • μHat + (1 / 2 : ℝ) • q
    set M := CFC.sqrt SHat
    have hZtr : (γ ^ 2 • (M * A⁻¹ * M)).trace = γ ^ 2 * (A⁻¹ * SHat).trace := by
      rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (M * A⁻¹) M, ← Matrix.mul_assoc,
        CFC.sqrt_mul_sqrt_self SHat hSHat.nonneg, Matrix.trace_mul_comm SHat A⁻¹]
    exact ⟨γ, ⟪b, A⁻¹.toEuclideanLin b⟫, γ ^ 2 • (M * A⁻¹ * M), hγ0.le,
      dual_block_Z_posSemidef hQ hγ_max, dual_homogQuadMatrix_posSemidef hQ hγ_max b,
      by rw [hZtr]⟩
  have hDual_ne : DualSet.Nonempty := by
    let γ₁ : ℝ := max (Matrix.IsHermitian.maxEigenvalue hQh) 0 + 1
    exact ⟨_, hdual_mem_of_gt γ₁
      (by linarith [le_max_right (Matrix.IsHermitian.maxEigenvalue hQh) 0])
      (by linarith [le_max_left (Matrix.IsHermitian.maxEigenvalue hQh) 0])⟩
  refine le_antisymm (le_csInf hDual_ne hweak) ?_
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε_le1 : ∀ k, ε k ≤ 1 := fun k ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  let SHatK : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ SHat + ε k • 1
  let ρK : ℕ → ℝ := fun k ↦ ρ + ε k
  let C_eig : ℝ := ∑ i : Fin n, |hQh.eigenvalues i|
  have hstep : ∀ k : ℕ, ∃ (μk : EuclideanSpace ℝ (Fin n)) (Sk : Matrix (Fin n) (Fin n) ℝ),
      (μk, Sk) ∈ meanCovBall (ρK k) μHat (SHatK k) ∧
        sInf DualSet ≤ ⟪q, μk⟫ + (Q * (Sk + Matrix.of (fun i j ↦ μk i * μk j))).trace +
          ε k * C_eig := by
    intro k
    have hρk_pos : 0 < ρK k := by dsimp [ρK]; linarith [hε_pos k]
    rcases supportFunV_eq_sInf_of_posDef_pos hρk_pos μHat (posDef_add_smul_one hSHat (hε_pos k)) q
        hQ with ⟨γk, hγk0, hγk_max, hfoc⟩ | ⟨z₀, hblk_Z0, hblk_z0, μ₀, S₀, hmem₀, hobj₀⟩
    · obtain ⟨hmem_V, hsup_V, huniq_V⟩ := extremal_supportFunV_of_gt hρk_pos.le μHat
        (posDef_add_smul_one hSHat (hε_pos k)).posSemidef q hQ hγk0 hγk_max hfoc
      set μk := (γk • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹.toEuclideanLin
        (γk • μHat + (1 / 2 : ℝ) • q)
      set Sk := ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 / γk) • Q)⁻¹ * SHatK k *
        ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 / γk) • Q)⁻¹
      set Mk := Sk + Matrix.of (fun i j ↦ μk i * μk j)
      have hmem_U : (μk, Sk) ∈ meanCovBall (ρK k) μHat (SHatK k) := by
        rw [mem_secondMomentBall_iff, add_sub_cancel_right] at hmem_V; exact hmem_V.2
      have hval_k : ⟪q, μk⟫ + (Q * Mk).trace = supportFunV (ρK k) μHat (SHatK k) q Q :=
        (huniq_V (μk, Mk) hmem_V).mpr rfl
      have hd_le := csInf_le ⟨supportFunV ρ μHat SHat q Q, hweak⟩
        (hdual_mem_of_gt γk hγk0 hγk_max)
      have hρ_le : γk * ρ ^ 2 ≤ γk * (ρK k) ^ 2 :=
        mul_le_mul_of_nonneg_left (by dsimp [ρK]; nlinarith [hε_pos k]) hγk0.le
      have hSHat_diff := resolvent_perturbation_bound (SHat := SHat) hQ hγk0 (hε_pos k).le hγk_max
      exact ⟨μk, Sk, hmem_U, by rw [hval_k, hsup_V]; linarith⟩
    · have hz0_mem : z₀ ∈ DualSet := by
        refine ⟨0, z₀, 0, le_rfl, ?_, hblk_z0, by simp⟩
        simpa only [zero_smul] using hblk_Z0
      have hz0_le := csInf_le ⟨supportFunV ρ μHat SHat q Q, hweak⟩ hz0_mem
      have hCeig_nn : 0 ≤ C_eig := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      exact ⟨μ₀, S₀, hmem₀, by rw [hobj₀]; linarith [mul_nonneg (hε_pos k).le hCeig_nn]⟩
  choose μk Sk hmem_k hbound using hstep
  have hcont_f : Continuous (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
      ⟪q, p.1⟫ + (Q * (p.2 + Matrix.of (fun i j ↦ p.1 i * p.1 j))).trace) := by fun_prop
  obtain ⟨⟨μLim, SLim⟩, hp_mem, hle⟩ := exists_limit_le_of_perturbed hρ μHat hSHat
    (fun k ↦ (hε_pos k).le) hε_le1 tendsto_one_div_add_atTop_nhds_zero_nat hmem_k hcont_f hbound
  have hmem_V : (μLim, SLim + Matrix.of (fun i j ↦ μLim i * μLim j)) ∈
      secondMomentBall ρ μHat SHat := by
    rw [mem_secondMomentBall_iff, add_sub_cancel_right]
    exact ⟨hp_mem.1.add (outer_posSemidef μLim), hp_mem⟩
  exact hle.trans (le_supportFunV_of_mem hρ hSHat hmem_V q Q)

/-- Equivalent `sInf` form of `supportFunV_eq_sInf` explicitly recording `Z.PosSemidef` and
`0 ≤ z` (both implied automatically by the block PSD constraints). -/
theorem supportFunV_eq_sInf_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (q : EuclideanSpace ℝ (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    supportFunV ρ μHat SHat q Q =
      sInf {val : ℝ | ∃ (γ z : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ),
        0 ≤ γ ∧ 0 ≤ z ∧ Z.PosSemidef ∧
          (Matrix.fromBlocks (γ • 1 - Q) (γ • CFC.sqrt SHat)
            (γ • CFC.sqrt SHat) Z).PosSemidef ∧
          (Matrix.homogQuadMatrix (γ • 1 - Q)
            (fun i ↦ (γ • μHat + (1 / 2 : ℝ) • q) i) z).PosSemidef ∧
          val = γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + Z.trace + z} := by
  rw [supportFunV_eq_sInf hρ μHat hSHat q hQ]
  congr 1; ext val; simp only [mem_ofPred_eq]; constructor
  · rintro ⟨γ, z, Z, hγ, hblkZ, hblk_z, rfl⟩
    have hz : 0 ≤ z := by
      simpa [star_trivial, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec] using
        hblk_z.dotProduct_mulVec_nonneg ((0 : Fin n → ℝ) ⊕ᵥ fun _ : Unit ↦ (1 : ℝ))
    have hZ : Z.PosSemidef := by convert hblkZ.submatrix Sum.inr using 1; ext i j; simp
    exact ⟨γ, z, Z, hγ, hz, hZ, hblkZ, hblk_z, rfl⟩
  · rintro ⟨γ, z, Z, hγ, _, _, hblkZ, hblk_z, rfl⟩
    exact ⟨γ, z, Z, hγ, hblkZ, hblk_z, rfl⟩

end SupportFunVAndExtremal

end Papers.arxiv_2112_09959

end
