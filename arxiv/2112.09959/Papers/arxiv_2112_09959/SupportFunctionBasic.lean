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

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2112_09959.MomentBallGeometry
public import Papers.arxiv_2112_09959.WassersteinEquivalence

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Support Functions and Spectral Resolvent Identities

Core support function definitions `supportFunU` and `supportFunV` for the mean-covariance ball
`meanCovBall ρ μHat SHat` and second-moment ball `secondMomentBall ρ μHat SHat`, compactness and
attainment lemmas, and spectral resolvent identities needed for Appendix A.1 of Nguyen, Shafiee,
Filipović, and Kuhn, *"Mean-Covariance Robust Risk Measurement"* (`arXiv:2112.09959v3`).

## Main declarations

- `supportFunU`, `supportFunU_def`, `meanCovBall_nonempty`, `bddAbove_image_supportFunU`,
  `le_supportFunU_of_mem`, `exists_maximizer_supportFunU`: support function of `U_ρ(μHat, SHat)`.
- `supportFunV`, `supportFunV_def`, `secondMomentBall_nonempty`, `bddAbove_image_supportFunV`,
  `le_supportFunV_of_mem`, `exists_maximizer_supportFunV`: support function of `V_ρ(μHat, SHat)`.
- `existsUnique_sum_div_sq_eq`, `existsUnique_sum_div_sq_eq_of_pole`: monotone rational equation
  solvers for first-order optimality conditions.
- `resolvent_posDef_of_gt_maxEigenvalue`, `toEuclideanLin_resolvent_inv_eigenvector`,
  `one_sub_inv_smul_inv_eq`, `trace_mul_one_sub_resolvent_sq_eq_sum`,
  `norm_sub_resolvent_inv_sq_eq_sum`: spectral formulas for `(γ • 1 - Q)⁻¹`.

## Source correspondence

- Appendix A.1 (`arxiv.tex:1252–1597`, prerequisites for `lemma:extremal:support:U`,
  `proposition:support:U`, `lemma:extremal:support:V`, `proposition:support:V`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

/-! ### 1. Support Function Definitions and Basic Compactness Properties -/

section SupportFunctionDefs

variable {n : ℕ}

/-- Support function `δ*_{U_ρ(μHat, SHat)}(q, Q)` of the mean-covariance uncertainty ball
`meanCovBall ρ μHat SHat` evaluated at `(q, Q) ∈ ℝ^n × ℝ^{n × n}`. -/
@[expose]
def supportFunU (ρ : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup ((fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
    ⟪q, p.1⟫ + Matrix.trace (Q * p.2)) '' meanCovBall ρ μHat SHat)

/-- Definitional expansion of `supportFunU`. -/
lemma supportFunU_def (ρ : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    supportFunU ρ μHat SHat q Q =
      sSup ((fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
        ⟪q, p.1⟫ + Matrix.trace (Q * p.2)) '' meanCovBall ρ μHat SHat) :=
  rfl

/-- The mean-covariance ball `meanCovBall ρ μHat SHat` is nonempty whenever `0 ≤ ρ` and
`SHat` is positive semidefinite. -/
theorem meanCovBall_nonempty {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef) :
    (meanCovBall ρ μHat SHat).Nonempty :=
  ⟨(μHat, SHat), mem_meanCovBall_iff.mpr ⟨hSHat, by rw [gelbrichDist_self μHat hSHat]; exact hρ⟩⟩

/-- The linear objective image defining `supportFunU` is bounded above when `0 ≤ ρ` and
`SHat` is positive semidefinite. -/
theorem bddAbove_image_supportFunU {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (q : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove ((fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
      ⟪q, p.1⟫ + Matrix.trace (Q * p.2)) '' meanCovBall ρ μHat SHat) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
      ⟪q, p.1⟫ + Matrix.trace (Q * p.2)) := by fun_prop
  exact ((isCompact_meanCovBall hρ μHat hSHat).image hcont).bddAbove

/-- Every feasible moment pair `(μ, S) ∈ meanCovBall ρ μHat SHat` gives a lower bound on
`supportFunU`. -/
theorem le_supportFunU_of_mem {ρ : ℝ} (hρ : 0 ≤ ρ) {μHat μ : EuclideanSpace ℝ (Fin n)}
    {SHat S : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (hp : (μ, S) ∈ meanCovBall ρ μHat SHat) (q : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    ⟪q, μ⟫ + Matrix.trace (Q * S) ≤ supportFunU ρ μHat SHat q Q :=
  le_csSup (bddAbove_image_supportFunU hρ μHat hSHat q Q) ⟨(μ, S), hp, rfl⟩

/-- The supremum defining `supportFunU` is attained on `meanCovBall ρ μHat SHat` whenever `0 ≤ ρ`
and `SHat` is positive semidefinite. -/
theorem exists_maximizer_supportFunU {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (q : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    ∃ p ∈ meanCovBall ρ μHat SHat,
      ⟪q, p.1⟫ + Matrix.trace (Q * p.2) = supportFunU ρ μHat SHat q Q := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
      ⟪q, p.1⟫ + Matrix.trace (Q * p.2)) := by fun_prop
  obtain ⟨p, hp, hmax⟩ := (isCompact_meanCovBall hρ μHat hSHat).exists_isMaxOn
    (meanCovBall_nonempty hρ μHat hSHat) hcont.continuousOn
  refine ⟨p, hp, le_antisymm (le_supportFunU_of_mem hρ hSHat hp q Q) ?_⟩
  refine csSup_le ((meanCovBall_nonempty hρ μHat hSHat).image _) ?_
  rintro _ ⟨p', hp', rfl⟩; exact hmax hp'

/-- Support function `δ*_{V_ρ(μHat, SHat)}(q, Q)` of the second-moment uncertainty ball
`secondMomentBall ρ μHat SHat` evaluated at `(q, Q) ∈ ℝ^n × ℝ^{n × n}`. -/
@[expose]
def supportFunV (ρ : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup ((fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
    ⟪q, p.1⟫ + Matrix.trace (Q * p.2)) '' secondMomentBall ρ μHat SHat)

/-- Definitional expansion of `supportFunV`. -/
lemma supportFunV_def (ρ : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    supportFunV ρ μHat SHat q Q =
      sSup ((fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
        ⟪q, p.1⟫ + Matrix.trace (Q * p.2)) '' secondMomentBall ρ μHat SHat) :=
  rfl

/-- Outer product `v vᵀ` is positive semidefinite. -/
lemma outer_posSemidef (v : EuclideanSpace ℝ (Fin n)) :
    (Matrix.of fun i j ↦ v i * v j).PosSemidef := by
  let w : Matrix (Fin n) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) v
  have hww : w * wᴴ = Matrix.of fun i j ↦ v i * v j := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp [Matrix.mul_apply, Matrix.replicateCol_apply, w]
  rw [← hww]; exact Matrix.posSemidef_self_mul_conjTranspose w

/-- Trace identity `Tr(Q v vᵀ) = ⟪v, Q v⟫` for symmetric `Q`. -/
lemma trace_mul_outer {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (v : EuclideanSpace ℝ (Fin n)) :
    (Q * Matrix.of (fun i j ↦ v i * v j)).trace = ⟪v, Q.toEuclideanLin v⟫ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hQ.apply j i]; ring

/-- The second-moment ball `secondMomentBall ρ μHat SHat` is nonempty whenever `0 ≤ ρ` and
`SHat` is positive semidefinite. -/
theorem secondMomentBall_nonempty {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef) :
    (secondMomentBall ρ μHat SHat).Nonempty := by
  refine ⟨(μHat, SHat + Matrix.of fun i j ↦ μHat i * μHat j), ?_⟩
  rw [mem_secondMomentBall_iff, add_sub_cancel_right]
  exact ⟨hSHat.add (outer_posSemidef μHat),
    mem_meanCovBall_iff.mpr ⟨hSHat, by rw [gelbrichDist_self μHat hSHat]; exact hρ⟩⟩

/-- The linear objective image defining `supportFunV` is bounded above when `0 ≤ ρ` and
`SHat` is positive semidefinite. -/
theorem bddAbove_image_supportFunV {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (q : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove ((fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
      ⟪q, p.1⟫ + Matrix.trace (Q * p.2)) '' secondMomentBall ρ μHat SHat) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
      ⟪q, p.1⟫ + Matrix.trace (Q * p.2)) := by fun_prop
  exact ((isCompact_secondMomentBall hρ μHat hSHat).image hcont).bddAbove

/-- Every feasible pair `(μ, M) ∈ secondMomentBall ρ μHat SHat` gives a lower bound on
`supportFunV`. -/
theorem le_supportFunV_of_mem {ρ : ℝ} (hρ : 0 ≤ ρ) {μHat μ : EuclideanSpace ℝ (Fin n)}
    {SHat M : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (hp : (μ, M) ∈ secondMomentBall ρ μHat SHat) (q : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    ⟪q, μ⟫ + Matrix.trace (Q * M) ≤ supportFunV ρ μHat SHat q Q :=
  le_csSup (bddAbove_image_supportFunV hρ μHat hSHat q Q) ⟨(μ, M), hp, rfl⟩

/-- The supremum defining `supportFunV` is attained on `secondMomentBall ρ μHat SHat` whenever
`0 ≤ ρ` and `SHat` is positive semidefinite. -/
theorem exists_maximizer_supportFunV {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (q : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    ∃ p ∈ secondMomentBall ρ μHat SHat,
      ⟪q, p.1⟫ + Matrix.trace (Q * p.2) = supportFunV ρ μHat SHat q Q := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
      ⟪q, p.1⟫ + Matrix.trace (Q * p.2)) := by fun_prop
  obtain ⟨p, hp, hmax⟩ := (isCompact_secondMomentBall hρ μHat hSHat).exists_isMaxOn
    (secondMomentBall_nonempty hρ μHat hSHat) hcont.continuousOn
  refine ⟨p, hp, le_antisymm (le_supportFunV_of_mem hρ hSHat hp q Q) ?_⟩
  refine csSup_le ((secondMomentBall_nonempty hρ μHat hSHat).image _) ?_
  rintro _ ⟨p', hp', rfl⟩; exact hmax hp'

end SupportFunctionDefs

/-! ### 2. Spectral Resolvent Identities and Monotone Rational Equations -/

section SpectralResolventHelpers

variable {n : ℕ}

/-- Unique root on `(γ₀, ∞)` of a strictly decreasing sum `∑ c k / (γ - a k)^2 = t`. -/
lemma existsUnique_sum_div_sq_eq {κ : Type*} [Fintype κ] {a c : κ → ℝ} {γ₀ t : ℝ}
    (ha : ∀ k, a k ≤ γ₀) (hc : ∀ k, 0 ≤ c k)
    (hlim : ∃ γ₁ : ℝ, γ₀ < γ₁ ∧ t ≤ ∑ k : κ, c k / (γ₁ - a k) ^ 2)
    (hne : ∃ k₀, 0 < c k₀) (ht : 0 < t) :
    ∃! γ : ℝ, γ₀ < γ ∧ (∑ k : κ, c k / (γ - a k) ^ 2) = t := by
  classical
  let g : ℝ → ℝ := fun γ ↦ ∑ k : κ, c k / (γ - a k) ^ 2
  obtain ⟨k₀, hck₀⟩ := hne
  have hanti : ∀ {x y : ℝ}, γ₀ < x → x < y → g y < g x := fun {x y} hx hxy ↦
    Finset.sum_lt_sum (fun k _ ↦
      div_le_div_of_nonneg_left (hc k) (sq_pos_of_pos (by linarith [ha k]))
        (by nlinarith [ha k]))
      ⟨k₀, Finset.mem_univ k₀, div_lt_div_of_pos_left hck₀ (sq_pos_of_pos (by linarith [ha k₀]))
        (by nlinarith [ha k₀])⟩
  obtain ⟨γ₁, hγ₁_gt, hgγ₁⟩ := hlim
  let S_sum : ℝ := ∑ k : κ, c k
  have hS_nn : 0 ≤ S_sum := Finset.sum_nonneg fun k _ ↦ hc k
  let r₂ : ℝ := Real.sqrt (S_sum / t + 1)
  have hr₂ : 0 < r₂ := Real.sqrt_pos.mpr (by positivity)
  let γ₂ : ℝ := max γ₁ (γ₀ + r₂)
  have hgγ₂ : g γ₂ ≤ t := by
    have hr₂_le : γ₀ + r₂ ≤ γ₂ := le_max_right _ _
    have hr₂_sq : S_sum / t + 1 = r₂ ^ 2 := (Real.sq_sqrt (by positivity)).symm
    calc g γ₂ ≤ ∑ k : κ, c k / r₂ ^ 2 := Finset.sum_le_sum fun k _ ↦
          div_le_div_of_nonneg_left (hc k) (sq_pos_of_pos hr₂) (by nlinarith [ha k])
      _ = S_sum / r₂ ^ 2 := (Finset.sum_div _ _ _).symm
      _ ≤ t := by
          rw [div_le_iff₀ (sq_pos_of_pos hr₂), ← hr₂_sq]
          have : (S_sum / t + 1) * t = S_sum + t := by have := ht.ne'; field_simp
          linarith
  have hcont : ContinuousOn g (Set.Icc γ₁ γ₂) := by
    change ContinuousOn (fun x ↦ ∑ k ∈ (Finset.univ : Finset κ), c k / (x - a k) ^ 2) _
    refine Finset.induction_on (Finset.univ : Finset κ) (by simpa using continuousOn_const)
      fun k s hks ih ↦ ?_
    simp only [Finset.sum_insert hks]
    refine (continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2) fun x hx ↦
      pow_ne_zero 2 ?_).add ih
    simp only [Pi.sub_apply, id_eq]
    linarith [hx.1, ha k]
  obtain ⟨γStar, hmem, hval⟩ := intermediate_value_Icc' (le_max_left γ₁ _) hcont ⟨hgγ₂, hgγ₁⟩
  refine ⟨γStar, ⟨lt_of_lt_of_le hγ₁_gt hmem.1, hval⟩, fun γ' ⟨hγ'_gt, hγ'_val⟩ ↦ ?_⟩
  rcases lt_trichotomy γ' γStar with hlt | rfl | hgt
  · exfalso; linarith [hanti hγ'_gt hlt]
  · rfl
  · exfalso; linarith [hanti (lt_of_lt_of_le hγ₁_gt hmem.1) hgt]

/-- Unique root on `(γ₀, ∞)` when a pole at `γ₀` has strictly positive numerator `c k₀ > 0`. -/
lemma existsUnique_sum_div_sq_eq_of_pole {κ : Type*} [Fintype κ] {a c : κ → ℝ}
    {γ₀ t : ℝ} (ha : ∀ k, a k ≤ γ₀) (hc : ∀ k, 0 ≤ c k)
    (hk₀ : ∃ k₀, a k₀ = γ₀ ∧ 0 < c k₀) (ht : 0 < t) :
    ∃! γ : ℝ, γ₀ < γ ∧ (∑ k : κ, c k / (γ - a k) ^ 2) = t := by
  obtain ⟨k₀, hak₀, hck₀⟩ := hk₀
  let r₁ : ℝ := (1 / 2 : ℝ) * Real.sqrt (c k₀ / t)
  have hr₁ : 0 < r₁ := mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hck₀ ht))
  refine existsUnique_sum_div_sq_eq ha hc ⟨γ₀ + r₁, by linarith, ?_⟩ ⟨k₀, hck₀⟩ ht
  have hsq : r₁ ^ 2 = c k₀ / (4 * t) := by
    dsimp [r₁]; rw [mul_pow, Real.sq_sqrt (div_nonneg hck₀.le ht.le)]; ring
  have hterm : c k₀ / (γ₀ + r₁ - a k₀) ^ 2 = 4 * t := by
    rw [show γ₀ + r₁ - a k₀ = r₁ by linarith, hsq]
    have h1 := hck₀.ne'; have h2 := ht.ne'; field_simp
  have hle : c k₀ / (γ₀ + r₁ - a k₀) ^ 2 ≤ ∑ k : κ, c k / (γ₀ + r₁ - a k) ^ 2 :=
    Finset.single_le_sum (f := fun k ↦ c k / (γ₀ + r₁ - a k) ^ 2)
      (fun k _ ↦ div_nonneg (hc k) (sq_nonneg _)) (Finset.mem_univ k₀)
  linarith

/-- Matrix trace expressed as sum of Rayleigh quotients over any orthonormal basis. -/
lemma trace_eq_sum_inner_orthonormalBasis
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    M.trace = ∑ i : Fin n, ⟪u i, M.toEuclideanLin (u i)⟫ := by
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ u i j
  have hUUt : U * Uᵀ = 1 := by
    ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
    have h := u.inner_eq_ite i k; rw [PiLp.inner_apply] at h
    simpa only [U, Matrix.of_apply, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial,
      mul_comm] using h
  have hcol : ∀ j k : Fin n, (∑ i : Fin n, u i j * u i k) = if j = k then 1 else 0 := fun j k ↦ by
    have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUUt
    have hjk := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j k) hUtU
    simpa only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      using hjk
  have hexp : ∀ i : Fin n,
      ⟪u i, M.toEuclideanLin (u i)⟫ = ∑ j : Fin n, ∑ k : Fin n, M j k * (u i j * u i k) := by
    intro i; rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  simp_rw [hexp]; symm
  calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, M j k * (u i j * u i k)
      = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, M j k * (u i j * u i k) := Finset.sum_comm
    _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, M j k * (u i j * u i k) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j : Fin n, ∑ k : Fin n, M j k * (∑ i : Fin n, u i j * u i k) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = M.trace := by simp_rw [hcol]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma toEuclideanLin_resolvent_eigenvector {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQh : Q.IsHermitian) (γ : ℝ) (i : Fin n) :
    (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q).toEuclideanLin (hQh.eigenvectorBasis i) =
      (γ - hQh.eigenvalues i) • hQh.eigenvectorBasis i := by
  have heig : Q.toEuclideanLin (hQh.eigenvectorBasis i) =
      hQh.eigenvalues i • hQh.eigenvectorBasis i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis (hB := hQh) i
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, Matrix.toLpLin_one,
    LinearMap.id_apply, heig, sub_smul]

/-- For symmetric `Q`, the resolvent `γ • 1 - Q` is positive definite whenever `λ_max(Q) < γ`. -/
lemma resolvent_posDef_of_gt_maxEigenvalue [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {γ : ℝ}
    (hγ : Matrix.IsHermitian.maxEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hQ) < γ) :
    (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q).PosDef := by
  set hQh : Q.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hQ
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one.smul γ).sub hQ), fun x hx ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hv_ne : v ≠ 0 := fun h0 ↦ hx (by simpa [v] using congrArg WithLp.ofLp h0)
  have hmax := Matrix.IsHermitian.re_inner_le_maxEigenvalue_mul_norm_sq hQh v
  rw [RCLike.re_to_real] at hmax
  have hquad : star x ⬝ᵥ ((γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q) *ᵥ x) =
      γ * ‖v‖ ^ 2 - ⟪v, Q.toEuclideanLin v⟫ := by
    have h1 : star x ⬝ᵥ ((γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q) *ᵥ x) =
        ⟪v, (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q).toEuclideanLin v⟫ := by
      simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, star_trivial,
        Matrix.toLpLin_apply, dotProduct, mul_comm]
    rw [h1, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, Matrix.toLpLin_one,
      LinearMap.id_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hquad]
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hv_ne)]

/-- Action of the inverse resolvent `(γ • 1 - Q)⁻¹` on eigenvectors of `Q`. -/
lemma toEuclideanLin_resolvent_inv_eigenvector [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {γ : ℝ}
    (hγ : Matrix.IsHermitian.maxEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hQ) < γ)
    (i : Fin n) :
    let hQh := Matrix.isHermitian_iff_isSymm.mpr hQ
    (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹.toEuclideanLin (hQh.eigenvectorBasis i) =
      (γ - hQh.eigenvalues i)⁻¹ • hQh.eigenvectorBasis i := by
  intro hQh
  set A := γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q
  have hAdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (resolvent_posDef_of_gt_maxEigenvalue hQ hγ).isUnit
  have h1 : A⁻¹.toEuclideanLin (A.toEuclideanLin (hQh.eigenvectorBasis i)) =
      hQh.eigenvectorBasis i := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, Matrix.nonsing_inv_mul A hAdet,
      Matrix.toLpLin_one, LinearMap.id_apply]
  rw [toEuclideanLin_resolvent_eigenvector hQh γ i, map_smul] at h1
  have hpos : 0 < γ - hQh.eigenvalues i := by
    linarith [Matrix.IsHermitian.eigenvalues_le_maxEigenvalue hQh i]
  calc A⁻¹.toEuclideanLin (hQh.eigenvectorBasis i)
      = (γ - hQh.eigenvalues i)⁻¹ •
          ((γ - hQh.eigenvalues i) • A⁻¹.toEuclideanLin (hQh.eigenvectorBasis i)) := by
        rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    _ = (γ - hQh.eigenvalues i)⁻¹ • hQh.eigenvectorBasis i := by rw [h1]

/-- Rescaling `(1 - (1 / γ) • Q)⁻¹ = γ • (γ • 1 - Q)⁻¹` for `γ > max(λ_max(Q), 0)`. -/
lemma one_sub_inv_smul_inv_eq [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : Matrix.IsHermitian.maxEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hQ) < γ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 / γ) • Q)⁻¹ =
      γ • (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹ := by
  set A := γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q
  have hAdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (resolvent_posDef_of_gt_maxEigenvalue hQ hγ).isUnit
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, ← Matrix.smul_mul, smul_sub, smul_smul, mul_one_div_cancel hγ0.ne',
    one_smul]
  exact Matrix.mul_nonsing_inv A hAdet

/-- Spectral expansion of `Tr((γ • 1 - Q)⁻¹ * SHat)` in the eigenbasis of `Q`. -/
lemma trace_resolvent_inv_mul_eq_sum [NeZero n] {Q SHat : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {γ : ℝ}
    (hγ : Matrix.IsHermitian.maxEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hQ) < γ) :
    let hQh := Matrix.isHermitian_iff_isSymm.mpr hQ
    let u := hQh.eigenvectorBasis
    Matrix.trace ((γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹ * SHat) =
      ∑ i : Fin n, ⟪u i, SHat.toEuclideanLin (u i)⟫ / (γ - hQh.eigenvalues i) := by
  intro hQh u
  rw [Matrix.trace_mul_comm, trace_eq_sum_inner_orthonormalBasis u]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.toLpLin_mul, LinearMap.comp_apply, toEuclideanLin_resolvent_inv_eigenvector hQ hγ i,
    map_smul, inner_smul_right, div_eq_mul_inv, mul_comm]

/-- Spectral expansion of `Tr(SHat * (1 - γ • (γ • 1 - Q)⁻¹)²)`. -/
lemma trace_mul_one_sub_resolvent_sq_eq_sum [NeZero n]
    {Q SHat : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) {γ : ℝ}
    (hγ : Matrix.IsHermitian.maxEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hQ) < γ) :
    let hQh := Matrix.isHermitian_iff_isSymm.mpr hQ
    let u := hQh.eigenvectorBasis
    Matrix.trace (SHat * ((1 : Matrix (Fin n) (Fin n) ℝ) -
        γ • (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹) ^ 2) =
      ∑ i : Fin n, ⟪u i, SHat.toEuclideanLin (u i)⟫ *
        (hQh.eigenvalues i / (γ - hQh.eigenvalues i)) ^ 2 := by
  intro hQh u
  set A := γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q
  set B := (1 : Matrix (Fin n) (Fin n) ℝ) - γ • A⁻¹
  have hBsym : Bᴴ = B := by
    dsimp [B]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      star_trivial, (resolvent_posDef_of_gt_maxEigenvalue hQ hγ).inv.isHermitian.eq]
  have hBu : ∀ i : Fin n, B.toEuclideanLin (u i) =
      (-hQh.eigenvalues i / (γ - hQh.eigenvalues i)) • u i := fun i ↦ by
    have hpos : 0 < γ - hQh.eigenvalues i := by
      linarith [Matrix.IsHermitian.eigenvalues_le_maxEigenvalue hQh i]
    dsimp [B]
    rw [map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply, map_smul,
      LinearMap.smul_apply, toEuclideanLin_resolvent_inv_eigenvector hQ hγ i, smul_smul]
    nth_rw 1 [← one_smul ℝ (u i)]; rw [← sub_smul]; congr 1
    have hne := hpos.ne'; field_simp; ring
  rw [sq, ← Matrix.mul_assoc, Matrix.trace_mul_comm (SHat * B) B,
    trace_eq_sum_inner_orthonormalBasis u]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : (B * (SHat * B)).toEuclideanLin (u i) =
      B.toEuclideanLin (SHat.toEuclideanLin (B.toEuclideanLin (u i))) := by
    rw [Matrix.toLpLin_mul, Matrix.toLpLin_mul]; rfl
  have hadj : ⟪u i, B.toEuclideanLin (SHat.toEuclideanLin (B.toEuclideanLin (u i)))⟫ =
      ⟪B.toEuclideanLin (u i), SHat.toEuclideanLin (B.toEuclideanLin (u i))⟫ := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hBsym]
  rw [hcomp, hadj, hBu i, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring

/-- Spectral expansion of `‖μHat - (γ • 1 - Q)⁻¹ (q / 2 + γ • μHat)‖²`. -/
lemma norm_sub_resolvent_inv_sq_eq_sum [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) {γ : ℝ}
    (hγ : Matrix.IsHermitian.maxEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hQ) < γ)
    (μHat q : EuclideanSpace ℝ (Fin n)) :
    let hQh := Matrix.isHermitian_iff_isSymm.mpr hQ
    let u := hQh.eigenvectorBasis
    ‖μHat - (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹.toEuclideanLin
      ((1 / 2 : ℝ) • q + γ • μHat)‖ ^ 2 =
      ∑ i : Fin n, (hQh.eigenvalues i * ⟪u i, μHat⟫ + ⟪u i, q⟫ / 2) ^ 2 /
        (γ - hQh.eigenvalues i) ^ 2 := by
  intro hQh u
  set A := γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q
  have hAinv_sym : A⁻¹ᴴ = A⁻¹ := (resolvent_posDef_of_gt_maxEigenvalue hQ hγ).inv.isHermitian.eq
  let w := μHat - A⁻¹.toEuclideanLin ((1 / 2 : ℝ) • q + γ • μHat)
  rw [show ‖w‖ ^ 2 = ∑ i : Fin n, ⟪u i, w⟫ ^ 2 by
    simpa only [Real.norm_eq_abs, sq_abs] using (u.sum_sq_norm_inner_right w).symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hadj : ⟪u i, A⁻¹.toEuclideanLin ((1 / 2 : ℝ) • q + γ • μHat)⟫ =
      ⟪A⁻¹.toEuclideanLin (u i), (1 / 2 : ℝ) • q + γ • μHat⟫ := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hAinv_sym]
  have hw_i : ⟪u i, w⟫ =
      ⟪u i, μHat⟫ - (γ - hQh.eigenvalues i)⁻¹ * ((1 / 2 : ℝ) * ⟪u i, q⟫ + γ * ⟪u i, μHat⟫) := by
    dsimp [w]
    rw [inner_sub_right, hadj, toEuclideanLin_resolvent_inv_eigenvector hQ hγ i,
      inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right, conj_trivial]
  have hpos : 0 < γ - hQh.eigenvalues i := by
    linarith [Matrix.IsHermitian.eigenvalues_le_maxEigenvalue hQh i]
  have hcoord : ⟪u i, w⟫ = -(hQh.eigenvalues i * ⟪u i, μHat⟫ + ⟪u i, q⟫ / 2) /
      (γ - hQh.eigenvalues i) := by
    rw [hw_i]; have hne := hpos.ne'; field_simp; ring
  rw [hcoord, div_pow, neg_sq]

end SpectralResolventHelpers

end Papers.arxiv_2112_09959

end
