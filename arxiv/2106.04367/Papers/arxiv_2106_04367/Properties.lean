module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiwei Xu, Yingzhou Lee, "New discovery of
   a conversion of generalized singular values", arXiv:2106.04367 (v1),
   https://arxiv.org/abs/2106.04367. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_04367.Conversion
public import Papers.arxiv_2106_04367.GSVD

/-!
# Generalized Determinant Equation and Set Characterizations of Generalized Singular Values

This module formalizes the generalized determinant equation
`\det(\beta_i^2 A^H A - \alpha_i^2 B^H B) = 0`, the exact identification
`normalizedGSVSet A B = Set.range (gsvPair hAB)` for every full-column-rank matrix pair `(A, B)`,
the positive-ray scaling equivalence between `unnormalizedGSVSet A B` and `normalizedGSVSet A B`,
and the square-root correspondence with the generalized eigenvalue set of `(Aᴴ * A, Bᴴ * B)` from
Weiwei Xu and Yingzhou Lee, *New discovery of a conversion of generalized singular values*
(`arXiv:2106.04367v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_04367.det_gsv_eq_zero`: generalized determinant equation
  `\det(\beta_i^2 A^H A - \alpha_i^2 B^H B) = 0` for every index `i : Fin n`.
* `Papers.arxiv_2106_04367.gsvPair_mem_normalizedGSVSet`: membership of `gsvPair hAB i` in
  `normalizedGSVSet A B`.
* `Papers.arxiv_2106_04367.normalizedGSVSet_eq_range`: exact set-range equality
  `normalizedGSVSet A B = Set.range (gsvPair hAB)`.
* `Papers.arxiv_2106_04367.mem_unnormalizedGSVSet_iff_exists_pos_smul_normalizedGSVSet`:
  positive-ray characterization showing that `unnormalizedGSVSet A B` consists of all positive
  scalar multiples `t • u` (`t > 0`) of pairs `u ∈ normalizedGSVSet A B`.
* `Papers.arxiv_2106_04367.mem_unnormalizedGSVSet_iff_exists_generalizedEigenvalue`:
  square-root characterization identifying `unnormalizedGSVSet A B` with
  `{(Real.sqrt lam, Real.sqrt mu) | 0 ≤ lam, 0 ≤ mu,`
  `(lam, mu) ∈ generalizedEigenvalueSet (Aᴴ * A) (Bᴴ * B)}`.

## Source correspondence

Corresponds to Section 2 (`Definition 2.2`, `template.tex:29-38`) and Section 3 (`Theorem 3.1`,
`template.tex:66-73`, and `Remark 3.1`, `template.tex:116`) of
`template.tex` (`arXiv:2106.04367v1`).

## Formalization Notes

See `Papers/arxiv_2106_04367/Defs.lean` and `README.md#formalization-notes` regarding the
unit-normalization convention `\alpha^2 + \beta^2 = 1` in Definition 2.2 (`template.tex:37`).
-/

public section

namespace Papers.arxiv_2106_04367

open scoped Matrix ComplexOrder

section DeterminantAndRange

variable {𝕜 : Type*} [RCLike 𝕜] {m p n : ℕ}

private lemma exists_gsv_pencil_diagonalization {A : Matrix (Fin m) (Fin n) 𝕜}
    {B : Matrix (Fin p) (Fin n) 𝕜} (hAB : IsFullColumnRankPair A B) :
    ∃ (R : Matrix (Fin n) (Fin n) 𝕜), IsUnit R ∧
      ∀ (α β : ℝ),
        (β ^ 2 : 𝕜) • (Aᴴ * A) - (α ^ 2 : 𝕜) • (Bᴴ * B) =
          Rᴴ *
            Matrix.diagonal (fun j : Fin n ↦
              ((β ^ 2 : 𝕜) * ((gsvAlpha hAB j ^ 2 : ℝ) : 𝕜) -
                (α ^ 2 : 𝕜) * ((gsvBeta hAB j ^ 2 : ℝ) : 𝕜))) *
            R := by
  obtain ⟨G, _, hα, hβ, _⟩ := exists_gsvd_polar_factorization hAB
  have hU_left : (G.U : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (G.U : Matrix (Fin m) (Fin m) 𝕜) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp G.U.property
  have hV_left : (G.V : Matrix (Fin p) (Fin p) 𝕜)ᴴ * (G.V : Matrix (Fin p) (Fin p) 𝕜) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp G.V.property
  have hA_fac : A = (G.U : Matrix (Fin m) (Fin m) 𝕜) * gsvSigmaA m n (gsvAlpha hAB) * G.R :=
    hα ▸ G.A_eq
  have hB_fac : B = (G.V : Matrix (Fin p) (Fin p) 𝕜) * gsvSigmaB p n (gsvBeta hAB) * G.R :=
    hβ ▸ G.B_eq
  have hα0 : ∀ j : Fin n, m ≤ j.1 → gsvAlpha hAB j = 0 := hα ▸ G.α_eq_zero_of_ge
  have hβ0 : ∀ j : Fin n, j.1 < n - p → gsvBeta hAB j = 0 := hβ ▸ G.β_eq_zero_of_lt
  have hAA :
      Aᴴ * A = G.Rᴴ * Matrix.diagonal (fun j : Fin n ↦ ((gsvAlpha hAB j ^ 2 : ℝ) : 𝕜)) * G.R := by
    calc Aᴴ * A
        = G.Rᴴ * ((gsvSigmaA (𝕜 := 𝕜) m n (gsvAlpha hAB))ᴴ *
            ((G.U : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (G.U : Matrix (Fin m) (Fin m) 𝕜)) *
            gsvSigmaA (𝕜 := 𝕜) m n (gsvAlpha hAB)) * G.R := by
          conv_lhs => rw [hA_fac]
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = G.Rᴴ * Matrix.diagonal (fun j : Fin n ↦ ((gsvAlpha hAB j ^ 2 : ℝ) : 𝕜)) * G.R := by
          rw [hU_left, Matrix.mul_one, conjTranspose_gsvSigmaA_mul_self (gsvAlpha hAB) hα0]
  have hBB :
      Bᴴ * B = G.Rᴴ * Matrix.diagonal (fun j : Fin n ↦ ((gsvBeta hAB j ^ 2 : ℝ) : 𝕜)) * G.R := by
    calc Bᴴ * B
        = G.Rᴴ * ((gsvSigmaB (𝕜 := 𝕜) p n (gsvBeta hAB))ᴴ *
            ((G.V : Matrix (Fin p) (Fin p) 𝕜)ᴴ * (G.V : Matrix (Fin p) (Fin p) 𝕜)) *
            gsvSigmaB (𝕜 := 𝕜) p n (gsvBeta hAB)) * G.R := by
          conv_lhs => rw [hB_fac]
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = G.Rᴴ * Matrix.diagonal (fun j : Fin n ↦ ((gsvBeta hAB j ^ 2 : ℝ) : 𝕜)) * G.R := by
          rw [hV_left, Matrix.mul_one, conjTranspose_gsvSigmaB_mul_self (gsvBeta hAB) hβ0]
  refine ⟨G.R, G.R_isUnit, fun α β ↦ ?_⟩
  rw [hAA, hBB]
  calc (β ^ 2 : 𝕜) •
          (G.Rᴴ * Matrix.diagonal (fun j : Fin n ↦ ((gsvAlpha hAB j ^ 2 : ℝ) : 𝕜)) * G.R) -
          (α ^ 2 : 𝕜) •
            (G.Rᴴ * Matrix.diagonal (fun j : Fin n ↦ ((gsvBeta hAB j ^ 2 : ℝ) : 𝕜)) * G.R)
      = G.Rᴴ * ((β ^ 2 : 𝕜) •
          Matrix.diagonal (fun j : Fin n ↦ ((gsvAlpha hAB j ^ 2 : ℝ) : 𝕜))) * G.R -
          G.Rᴴ * ((α ^ 2 : 𝕜) •
            Matrix.diagonal (fun j : Fin n ↦ ((gsvBeta hAB j ^ 2 : ℝ) : 𝕜))) * G.R := by
        simp only [Matrix.mul_smul, Matrix.smul_mul]
    _ = G.Rᴴ *
          ((β ^ 2 : 𝕜) • Matrix.diagonal (fun j : Fin n ↦ ((gsvAlpha hAB j ^ 2 : ℝ) : 𝕜)) -
            (α ^ 2 : 𝕜) • Matrix.diagonal (fun j : Fin n ↦ ((gsvBeta hAB j ^ 2 : ℝ) : 𝕜))) *
          G.R := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_sub, ← Matrix.sub_mul]
    _ = G.Rᴴ *
          Matrix.diagonal (fun j : Fin n ↦
            ((β ^ 2 : 𝕜) * ((gsvAlpha hAB j ^ 2 : ℝ) : 𝕜) -
              (α ^ 2 : 𝕜) * ((gsvBeta hAB j ^ 2 : ℝ) : 𝕜))) *
          G.R := by
        rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, ← Matrix.diagonal_sub]
        rfl

/-- Generalized singular value determinant equation `\det(\beta_i^2 A^H A - \alpha_i^2 B^H B) = 0`
for every index `i : Fin n` of a full-column-rank pair `(A, B)`. -/
theorem det_gsv_eq_zero {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (i : Fin n) :
    Matrix.det ((gsvBeta hAB i ^ 2 : 𝕜) • (Aᴴ * A) - (gsvAlpha hAB i ^ 2 : 𝕜) • (Bᴴ * B)) = 0 := by
  obtain ⟨R, _, hpencil⟩ := exists_gsv_pencil_diagonalization hAB
  rw [hpencil (gsvAlpha hAB i) (gsvBeta hAB i), Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal]
  have hprod0 :
      (∏ j : Fin n,
        ((gsvBeta hAB i ^ 2 : 𝕜) * ((gsvAlpha hAB j ^ 2 : ℝ) : 𝕜) -
          (gsvAlpha hAB i ^ 2 : 𝕜) * ((gsvBeta hAB j ^ 2 : ℝ) : 𝕜))) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    push_cast
    ring
  rw [hprod0, mul_zero, zero_mul]

/-- Every indexed pair `gsvPair hAB i` belongs to `normalizedGSVSet A B`. -/
theorem gsvPair_mem_normalizedGSVSet {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (i : Fin n) :
    gsvPair hAB i ∈ normalizedGSVSet A B := by
  rw [mem_normalizedGSVSet_iff, gsvPair_fst, gsvPair_snd]
  exact ⟨gsvAlpha_nonneg hAB i, gsvBeta_nonneg hAB i, gsvAlpha_sq_add_gsvBeta_sq hAB i,
    det_gsv_eq_zero hAB i⟩

/-- Exact set-range identification `normalizedGSVSet A B = Set.range (gsvPair hAB)` for every
full-column-rank pair `(A, B)`. -/
theorem normalizedGSVSet_eq_range {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) :
    normalizedGSVSet A B = Set.range (gsvPair hAB) := by
  ext ⟨α, β⟩
  constructor
  · intro hmem
    rw [mem_normalizedGSVSet_iff] at hmem
    rcases hmem with ⟨_, _, hnorm, hdet⟩
    obtain ⟨R, hR_unit, hpencil⟩ := exists_gsv_pencil_diagonalization hAB
    dsimp only at hnorm hdet
    rw [hpencil α β, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
    have hR_det : R.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit |>.ne_zero
    have hRh_det : Rᴴ.det ≠ 0 := by
      rw [Matrix.det_conjTranspose]
      exact star_ne_zero.mpr hR_det
    have hprod :
        (∏ j : Fin n,
          ((β ^ 2 : 𝕜) * ((gsvAlpha hAB j ^ 2 : ℝ) : 𝕜) -
            (α ^ 2 : 𝕜) * ((gsvBeta hAB j ^ 2 : ℝ) : 𝕜))) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_right hR_det)).resolve_left hRh_det
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod
    have hreal_diff : β ^ 2 * gsvAlpha hAB j ^ 2 - α ^ 2 * gsvBeta hAB j ^ 2 = 0 := by
      have hre := congrArg RCLike.re hj
      simpa [sq, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im] using hre
    have hpyth_j := gsvAlpha_sq_add_gsvBeta_sq hAB j
    have hα_sq_eq : α ^ 2 = gsvAlpha hAB j ^ 2 := by nlinarith
    have hβ_sq_eq : β ^ 2 = gsvBeta hAB j ^ 2 := by linarith
    have hα_eq : α = gsvAlpha hAB j := by nlinarith [gsvAlpha_nonneg hAB j]
    have hβ_eq : β = gsvBeta hAB j := by nlinarith [gsvBeta_nonneg hAB j]
    refine ⟨j, ?_⟩
    rw [gsvPair_def]
    exact Prod.ext hα_eq.symm hβ_eq.symm
  · rintro ⟨j, hj⟩
    rw [← hj]
    exact gsvPair_mem_normalizedGSVSet hAB j

end DeterminantAndRange

section HomogeneousAndEigenvalueSets

variable {𝕜 : Type*} [RCLike 𝕜] {m p n : ℕ}

/-- A pair `q : ℝ × ℝ` belongs to `unnormalizedGSVSet A B` if and only if it is a positive scalar
multiple `q = (t * u.1, t * u.2)` (`0 < t`) of a unit-normalized pair `u ∈ normalizedGSVSet A B`. -/
theorem mem_unnormalizedGSVSet_iff_exists_pos_smul_normalizedGSVSet
    {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜} (q : ℝ × ℝ) :
    q ∈ unnormalizedGSVSet A B ↔
      ∃ (t : ℝ) (u : ℝ × ℝ), 0 < t ∧ u ∈ normalizedGSVSet A B ∧ q = (t * u.1, t * u.2) := by
  constructor
  · intro hq
    rw [mem_unnormalizedGSVSet_iff] at hq
    rcases hq with ⟨hq0, hq1, hq2, hdet⟩
    let r2 : ℝ := q.1 ^ 2 + q.2 ^ 2
    have hr2_pos : 0 < r2 := by
      refine lt_of_le_of_ne (by positivity) ?_
      intro hr2_zero
      have h1 : q.1 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
      have h2 : q.2 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
      exact hq0 (Prod.ext h1 h2)
    let t : ℝ := Real.sqrt r2
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hr2_pos
    have ht_sq : t ^ 2 = r2 := Real.sq_sqrt hr2_pos.le
    refine ⟨t, (q.1 / t, q.2 / t), ht_pos, ?_, ?_⟩
    · rw [mem_normalizedGSVSet_iff]
      refine ⟨div_nonneg hq1 ht_pos.le, div_nonneg hq2 ht_pos.le, ?_, ?_⟩
      · dsimp only
        rw [div_pow, div_pow, ← add_div, ht_sq]
        exact div_self hr2_pos.ne'
      · dsimp only
        have hmat :
            (((q.2 / t : ℝ) : 𝕜) ^ 2) • (Aᴴ * A) - (((q.1 / t : ℝ) : 𝕜) ^ 2) • (Bᴴ * B) =
              (((t : 𝕜)⁻¹) ^ 2) •
                ((q.2 ^ 2 : 𝕜) • (Aᴴ * A) - (q.1 ^ 2 : 𝕜) • (Bᴴ * B)) := by
          simp only [div_eq_mul_inv, RCLike.ofReal_mul, RCLike.ofReal_inv, smul_sub, smul_smul]
          congr 1 <;> congr 1 <;> ring
        rw [hmat, Matrix.det_smul, hdet, mul_zero]
    · exact Prod.ext (mul_div_cancel₀ _ ht_pos.ne').symm (mul_div_cancel₀ _ ht_pos.ne').symm
  · rintro ⟨t, u, ht_pos, hu, hq⟩
    rw [mem_normalizedGSVSet_iff] at hu
    rcases hu with ⟨hu1, hu2, hunorm, hudet⟩
    rw [hq, mem_unnormalizedGSVSet_iff]
    refine ⟨?_, mul_nonneg ht_pos.le hu1, mul_nonneg ht_pos.le hu2, ?_⟩
    · intro hzero
      have hu1_zero : u.1 = 0 :=
        (mul_eq_zero.mp (congrArg Prod.fst hzero)).resolve_left ht_pos.ne'
      have hu2_zero : u.2 = 0 :=
        (mul_eq_zero.mp (congrArg Prod.snd hzero)).resolve_left ht_pos.ne'
      rw [hu1_zero, hu2_zero] at hunorm
      norm_num at hunorm
    · dsimp only
      have hmat :
          (((t * u.2 : ℝ) : 𝕜) ^ 2) • (Aᴴ * A) - (((t * u.1 : ℝ) : 𝕜) ^ 2) • (Bᴴ * B) =
            ((t : 𝕜) ^ 2) •
              ((u.2 ^ 2 : 𝕜) • (Aᴴ * A) - (u.1 ^ 2 : 𝕜) • (Bᴴ * B)) := by
        simp only [RCLike.ofReal_mul, mul_pow, smul_sub, smul_smul]
      rw [hmat, Matrix.det_smul, hudet, mul_zero]

/-- A pair `q : ℝ × ℝ` belongs to `unnormalizedGSVSet A B` if and only if `q = (√λ, √μ)` for
nonnegative real numbers `λ, μ ≥ 0` with `(λ, μ) ∈ generalizedEigenvalueSet (Aᴴ * A) (Bᴴ * B)`. -/
theorem mem_unnormalizedGSVSet_iff_exists_generalizedEigenvalue
    {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜} (q : ℝ × ℝ) :
    q ∈ unnormalizedGSVSet A B ↔
      ∃ (lam mu : ℝ), 0 ≤ lam ∧ 0 ≤ mu ∧
        (((lam : 𝕜), (mu : 𝕜)) ∈ generalizedEigenvalueSet (Aᴴ * A) (Bᴴ * B)) ∧
        q = (Real.sqrt lam, Real.sqrt mu) := by
  constructor
  · intro hq
    rw [mem_unnormalizedGSVSet_iff] at hq
    rcases hq with ⟨hq0, hq1, hq2, hdet⟩
    refine ⟨q.1 ^ 2, q.2 ^ 2, sq_nonneg q.1, sq_nonneg q.2, ?_,
      Prod.ext (Real.sqrt_sq hq1).symm (Real.sqrt_sq hq2).symm⟩
    rw [mem_generalizedEigenvalueSet_iff]
    refine ⟨?_, ?_⟩
    · intro hzero
      have h1 : (q.1 ^ 2 : ℝ) = 0 := RCLike.ofReal_eq_zero.mp (congrArg Prod.fst hzero)
      have h2 : (q.2 ^ 2 : ℝ) = 0 := RCLike.ofReal_eq_zero.mp (congrArg Prod.snd hzero)
      exact hq0 (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))
    · simpa only [RCLike.ofReal_pow] using hdet
  · rintro ⟨lam, mu, hlam, hmu, heig, hq⟩
    rw [mem_generalizedEigenvalueSet_iff] at heig
    rcases heig with ⟨hne, hdet⟩
    rw [hq, mem_unnormalizedGSVSet_iff]
    refine ⟨?_, Real.sqrt_nonneg lam, Real.sqrt_nonneg mu, ?_⟩
    · intro hzero
      have h1 : Real.sqrt lam = 0 := congrArg Prod.fst hzero
      have h2 : Real.sqrt mu = 0 := congrArg Prod.snd hzero
      have hlam0 : lam = 0 := by
        calc lam = Real.sqrt lam ^ 2 := (Real.sq_sqrt hlam).symm
          _ = 0 := by rw [h1]; norm_num
      have hmu0 : mu = 0 := by
        calc mu = Real.sqrt mu ^ 2 := (Real.sq_sqrt hmu).symm
          _ = 0 := by rw [h2]; norm_num
      exact hne (Prod.ext (by simp [hlam0]) (by simp [hmu0]))
    · dsimp only
      have hlam_cast : ((Real.sqrt lam : ℝ) : 𝕜) ^ 2 = (lam : 𝕜) := by
        rw [← RCLike.ofReal_pow, Real.sq_sqrt hlam]
      have hmu_cast : ((Real.sqrt mu : ℝ) : 𝕜) ^ 2 = (mu : 𝕜) := by
        rw [← RCLike.ofReal_pow, Real.sq_sqrt hmu]
      rw [hmu_cast, hlam_cast]
      exact hdet

end HomogeneousAndEigenvalueSets

end Papers.arxiv_2106_04367
