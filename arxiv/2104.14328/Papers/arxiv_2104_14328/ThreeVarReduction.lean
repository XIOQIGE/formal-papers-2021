module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doheon Kim, Myeong-Su Lee, Seok-Bae Yun,
   "Entropy production estimate for the ES-BGK model with the correct Prandtl number",
   arXiv:2104.14328, https://arxiv.org/abs/2104.14328, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126323. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14328.OneDimOpt

import PaperLib.Analysis.Real.SymmetricCubicExtremum

/-!
# Three-Variable Entropy Production Reduction for the ES-BGK Model

This module formulates the three-variable eigenvalue optimization problem governing the ES-BGK
entropy-entropy production inequality for $-1/2 \le \nu < 1$ and reduces it to the one-dimensional
variational problem in `OneDimOpt`:

1. Using Barbara's (2005) symmetric cubic extremum theorem (`Real.sum_mul_pair_mem_Icc_barbara` and
   `Real.barbara_lower_triplet` from `PaperLib.Analysis.Real.SymmetricCubicExtremum`), any
   anisotropic positive triple `(θ₁, θ₂, θ₃)` is majorized in `threeVarRatio` by a reduced
   two-equal-eigenvalue triple `(θ₁', θ₂', θ₂')` with `0 < θ₂' < θ₁'`.
2. Using scaling invariance of the numerator and denominator, the two-equal-eigenvalue problem
   reduces to the one-dimensional ratio `oneDimRatio ν x` over `x > 0`, establishing that the
   three-variable supremum equals `optConst ν`.

## Main declarations

- **Core definitions and elementary API**:
  `Papers.arxiv_2104_14328.threeVarNum`, `Papers.arxiv_2104_14328.threeVarDen`,
  `Papers.arxiv_2104_14328.threeVarRatio`, `Papers.arxiv_2104_14328.anisoTripleSet`,
  `Papers.arxiv_2104_14328.twoEqualTripleSet`,
  `threeVarNum_def`, `threeVarDen_def`, `threeVarRatio_def`, `anisoTripleSet_def`,
  `twoEqualTripleSet_def`, `mem_anisoTripleSet`, `mem_twoEqualTripleSet`,
  `twoEqualTripleSet_subset_anisoTripleSet`, `threeVarNum_diag`, `threeVarDen_diag`,
  `threeVarRatio_diag`, `threeVarNum_zero`, `threeVarRatio_zero`, `threeVarNum_one`,
  `threeVarRatio_one`.
- **Positivity, AM–GM, and scaling invariance**:
  `threeVarBlendFactor_pos`, `threeVarDen_pos`, `threeVarNum_nonneg`, `threeVarRatio_nonneg`,
  `threeVarNum_smul`, `threeVarDen_smul`, `threeVarRatio_smul`,
  `threeVarNum_twoEqual_eq_oneDimNum`, `threeVarDen_twoEqual_eq_oneDimDen`,
  `threeVarRatio_twoEqual_eq_oneDimRatio`.
- **Three-to-two and one-dimensional reductions**:
  `threeVarRatio_le_twoEqual_of_aniso`, `image_twoEqual_threeVarRatio_eq_oneDimRatio`,
  `bddAbove_threeVarRatio_twoEqual`, `bddAbove_threeVarRatio_aniso`,
  `sSup_threeVarRatio_aniso_eq_twoEqual`, `sSup_threeVarRatio_aniso_eq_optConst`,
  `threeVarRatio_le_optConst`, `threeVarNum_le_optConst_mul_threeVarDen`,
  `threeVarRatio_benchmark_witness`, `threeVarRatio_distinct_benchmark_witness`.

## Source correspondence

Formalization of `Entropy_production_optimal.tex`:
- Three-variable functional $F_\nu$ (``, lines 174–186, 353–415):
  `threeVarNum`, `threeVarDen`, `threeVarRatio`, `anisoTripleSet`, `twoEqualTripleSet`.
- Barbara symmetric cubic extremum (``, lines 366–400):
  `PaperLib.Analysis.Real.SymmetricCubicExtremum`
  (`Real.sum_mul_pair_mem_Icc_barbara`, `Real.barbara_lower_triplet`).
- Reduction from three to two variables (``, lines 402–445):
  `threeVarRatio_le_twoEqual_of_aniso`, `sSup_threeVarRatio_aniso_eq_twoEqual`.
- Reduction to the one-dimensional supremum (``, ``, lines 359–362,
  453–510): `threeVarNum_twoEqual_eq_oneDimNum`, `threeVarDen_twoEqual_eq_oneDimDen`,
  `threeVarRatio_twoEqual_eq_oneDimRatio`, `image_twoEqual_threeVarRatio_eq_oneDimRatio`,
  `sSup_threeVarRatio_aniso_eq_optConst`, `threeVarRatio_le_optConst`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_14328

/-! ### Core definitions and elementary API -/

/-- Numerator of the three-variable entropy-production ratio for parameter `ν` and eigenvalues
`θ₁`, `θ₂`, `θ₃`. -/
noncomputable def threeVarNum (ν θ₁ θ₂ θ₃ : ℝ) : ℝ :=
  3 * Real.log ((θ₁ + θ₂ + θ₃) / 3) -
    Real.log
      (((1 - ν) * ((θ₁ + θ₂ + θ₃) / 3) + ν * θ₁) *
        ((1 - ν) * ((θ₁ + θ₂ + θ₃) / 3) + ν * θ₂) *
        ((1 - ν) * ((θ₁ + θ₂ + θ₃) / 3) + ν * θ₃))

/-- Denominator of the three-variable entropy-production ratio for eigenvalues
`θ₁`, `θ₂`, `θ₃`. -/
noncomputable def threeVarDen (θ₁ θ₂ θ₃ : ℝ) : ℝ :=
  3 * Real.log ((θ₁ + θ₂ + θ₃) / 3) - Real.log (θ₁ * θ₂ * θ₃)

/-- Three-variable entropy-production ratio `threeVarNum ν θ₁ θ₂ θ₃ / threeVarDen θ₁ θ₂ θ₃`. -/
noncomputable def threeVarRatio (ν θ₁ θ₂ θ₃ : ℝ) : ℝ :=
  threeVarNum ν θ₁ θ₂ θ₃ / threeVarDen θ₁ θ₂ θ₃

/-- Set of anisotropic positive eigenvalue triples `(θ₁, θ₂, θ₃)` with not all three
components equal. -/
def anisoTripleSet : Set (ℝ × ℝ × ℝ) :=
  {t | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2)}

/-- Set of reduced positive triples `(θ₁, θ₂, θ₃)` satisfying `0 < θ₂ < θ₁` and `θ₃ = θ₂`. -/
def twoEqualTripleSet : Set (ℝ × ℝ × ℝ) :=
  {t | 0 < t.2.1 ∧ t.2.1 < t.1 ∧ t.2.2 = t.2.1}

/-- Definitional unfolding of `threeVarNum`. -/
theorem threeVarNum_def (ν θ₁ θ₂ θ₃ : ℝ) :
    threeVarNum ν θ₁ θ₂ θ₃ =
      3 * Real.log ((θ₁ + θ₂ + θ₃) / 3) -
        Real.log
          (((1 - ν) * ((θ₁ + θ₂ + θ₃) / 3) + ν * θ₁) *
            ((1 - ν) * ((θ₁ + θ₂ + θ₃) / 3) + ν * θ₂) *
            ((1 - ν) * ((θ₁ + θ₂ + θ₃) / 3) + ν * θ₃)) := rfl

/-- Definitional unfolding of `threeVarDen`. -/
theorem threeVarDen_def (θ₁ θ₂ θ₃ : ℝ) :
    threeVarDen θ₁ θ₂ θ₃ = 3 * Real.log ((θ₁ + θ₂ + θ₃) / 3) - Real.log (θ₁ * θ₂ * θ₃) := rfl

/-- Definitional unfolding of `threeVarRatio`. -/
theorem threeVarRatio_def (ν θ₁ θ₂ θ₃ : ℝ) :
    threeVarRatio ν θ₁ θ₂ θ₃ = threeVarNum ν θ₁ θ₂ θ₃ / threeVarDen θ₁ θ₂ θ₃ := rfl

/-- Definitional unfolding of `anisoTripleSet`. -/
theorem anisoTripleSet_def :
    anisoTripleSet =
      {t : ℝ × ℝ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2)} := rfl

/-- Definitional unfolding of `twoEqualTripleSet`. -/
theorem twoEqualTripleSet_def :
    twoEqualTripleSet = {t : ℝ × ℝ × ℝ | 0 < t.2.1 ∧ t.2.1 < t.1 ∧ t.2.2 = t.2.1} := rfl

/-- Membership characterization for `anisoTripleSet`. -/
@[simp, grind =]
theorem mem_anisoTripleSet {t : ℝ × ℝ × ℝ} :
    t ∈ anisoTripleSet ↔ 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2) :=
  Iff.rfl

/-- Membership characterization for `twoEqualTripleSet`. -/
@[simp, grind =]
theorem mem_twoEqualTripleSet {t : ℝ × ℝ × ℝ} :
    t ∈ twoEqualTripleSet ↔ 0 < t.2.1 ∧ t.2.1 < t.1 ∧ t.2.2 = t.2.1 :=
  Iff.rfl

/-- Every reduced two-equal triple lies in `anisoTripleSet`. -/
theorem twoEqualTripleSet_subset_anisoTripleSet : twoEqualTripleSet ⊆ anisoTripleSet := by
  intro t ht
  rcases mem_twoEqualTripleSet.mp ht with ⟨h₂, h₁₂, h₂₃⟩
  refine mem_anisoTripleSet.mpr ⟨h₂.trans h₁₂, h₂, h₂₃ ▸ h₂, ?_⟩
  rintro ⟨heq, -⟩
  linarith

private lemma three_mul_log_sub_log_cube (a : ℝ) :
    3 * Real.log a - Real.log (a * a * a) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [Real.log_mul (mul_ne_zero ha ha) ha, Real.log_mul ha ha]
    ring

/-- On the diagonal `(θ, θ, θ)`, the numerator `threeVarNum ν θ θ θ` vanishes. -/
@[simp, grind =]
theorem threeVarNum_diag (ν θ : ℝ) : threeVarNum ν θ θ θ = 0 := by
  rw [threeVarNum_def]
  have hm : (θ + θ + θ) / 3 = θ := by ring
  have hb : (1 - ν) * θ + ν * θ = θ := by ring
  rw [hm, hb, three_mul_log_sub_log_cube]

/-- On the diagonal `(θ, θ, θ)`, the denominator `threeVarDen θ θ θ` vanishes. -/
@[simp, grind =]
theorem threeVarDen_diag (θ : ℝ) : threeVarDen θ θ θ = 0 := by
  rw [threeVarDen_def]
  have hm : (θ + θ + θ) / 3 = θ := by ring
  rw [hm, three_mul_log_sub_log_cube]

/-- On the diagonal `(θ, θ, θ)`, the ratio `threeVarRatio ν θ θ θ` vanishes. -/
@[simp, grind =]
theorem threeVarRatio_diag (ν θ : ℝ) : threeVarRatio ν θ θ θ = 0 := by
  simp [threeVarRatio_def]

/-- At `ν = 0`, the numerator `threeVarNum 0 θ₁ θ₂ θ₃` vanishes identically. -/
@[simp, grind =]
theorem threeVarNum_zero (θ₁ θ₂ θ₃ : ℝ) : threeVarNum 0 θ₁ θ₂ θ₃ = 0 := by
  rw [threeVarNum_def]
  have hb : ∀ a : ℝ, (1 - (0 : ℝ)) * ((θ₁ + θ₂ + θ₃) / 3) + 0 * a = (θ₁ + θ₂ + θ₃) / 3 :=
    fun a ↦ by ring
  rw [hb θ₁, hb θ₂, hb θ₃, three_mul_log_sub_log_cube]

/-- At `ν = 0`, the ratio `threeVarRatio 0 θ₁ θ₂ θ₃` vanishes identically. -/
@[simp, grind =]
theorem threeVarRatio_zero (θ₁ θ₂ θ₃ : ℝ) : threeVarRatio 0 θ₁ θ₂ θ₃ = 0 := by
  simp [threeVarRatio_def]

/-- At `ν = 1`, `threeVarNum 1 θ₁ θ₂ θ₃` coincides with `threeVarDen θ₁ θ₂ θ₃`. -/
theorem threeVarNum_one (θ₁ θ₂ θ₃ : ℝ) :
    threeVarNum 1 θ₁ θ₂ θ₃ = threeVarDen θ₁ θ₂ θ₃ := by
  rw [threeVarNum_def, threeVarDen_def]
  have hb : ∀ a : ℝ, (1 - (1 : ℝ)) * ((θ₁ + θ₂ + θ₃) / 3) + 1 * a = a := fun a ↦ by ring
  rw [hb θ₁, hb θ₂, hb θ₃]

/-! ### Positivity, AM–GM, and scaling invariance -/

private lemma blendFactor_pos {ν a b c : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < (1 - ν) * ((a + b + c) / 3) + ν * a := by
  have hid :
      (1 - ν) * ((a + b + c) / 3) + ν * a = ((1 + 2 * ν) * a + (1 - ν) * (b + c)) / 3 := by
    ring
  rw [hid]
  rcases hν1.eq_or_lt with rfl | hlt
  · nlinarith
  · have h1 : 0 ≤ (1 + 2 * ν) * a := mul_nonneg (by linarith) ha.le
    have h2 : 0 < (1 - ν) * (b + c) := mul_pos (by linarith) (add_pos hb hc)
    linarith

/-- For `-1 / 2 ≤ ν ≤ 1` and `0 < θ₁, θ₂, θ₃`, each blended eigenvalue factor
`(1 - ν) * ((θ₁ + θ₂ + θ₃) / 3) + ν * θᵢ` is strictly positive. -/
theorem threeVarBlendFactor_pos {ν θ₁ θ₂ θ₃ : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    (h₁ : 0 < θ₁) (h₂ : 0 < θ₂) (h₃ : 0 < θ₃) :
    0 < (1 - ν) * ((θ₁ + θ₂ + θ₃) / 3) + ν * θ₁ ∧
      0 < (1 - ν) * ((θ₁ + θ₂ + θ₃) / 3) + ν * θ₂ ∧
      0 < (1 - ν) * ((θ₁ + θ₂ + θ₃) / 3) + ν * θ₃ := by
  refine ⟨blendFactor_pos hν0 hν1 h₁ h₂ h₃, ?_, ?_⟩
  · have heq : θ₁ + θ₂ + θ₃ = θ₂ + θ₁ + θ₃ := by ring
    rw [heq]
    exact blendFactor_pos hν0 hν1 h₂ h₁ h₃
  · have heq : θ₁ + θ₂ + θ₃ = θ₃ + θ₁ + θ₂ := by ring
    rw [heq]
    exact blendFactor_pos hν0 hν1 h₃ h₁ h₂

/-- For any anisotropic positive triple `t ∈ anisoTripleSet`, the denominator
`threeVarDen t.1 t.2.1 t.2.2` is strictly positive. -/
theorem threeVarDen_pos {t : ℝ × ℝ × ℝ} (ht : t ∈ anisoTripleSet) :
    0 < threeVarDen t.1 t.2.1 t.2.2 := by
  rcases mem_anisoTripleSet.mp ht with ⟨h₁, h₂, h₃, hne⟩
  rw [threeVarDen_def, sub_pos]
  have hprod : 0 < t.1 * t.2.1 * t.2.2 := mul_pos (mul_pos h₁ h₂) h₃
  have hlt : t.1 * t.2.1 * t.2.2 < ((t.1 + t.2.1 + t.2.2) / 3) ^ 3 := by
    have hcube : (t.1 + t.2.1 + t.2.2) ^ 3 / 27 = ((t.1 + t.2.1 + t.2.2) / 3) ^ 3 := by ring
    rw [← hcube]
    exact Real.mul_three_lt_add_cube_div_twentySeven h₁ h₂ h₃ hne
  calc
    Real.log (t.1 * t.2.1 * t.2.2) < Real.log (((t.1 + t.2.1 + t.2.2) / 3) ^ 3) :=
      Real.log_lt_log hprod hlt
    _ = 3 * Real.log ((t.1 + t.2.1 + t.2.2) / 3) := by rw [Real.log_pow]; norm_num

/-- At `ν = 1`, `threeVarRatio 1 t.1 t.2.1 t.2.2 = 1` for every `t ∈ anisoTripleSet`. -/
theorem threeVarRatio_one {t : ℝ × ℝ × ℝ} (ht : t ∈ anisoTripleSet) :
    threeVarRatio 1 t.1 t.2.1 t.2.2 = 1 := by
  rw [threeVarRatio_def, threeVarNum_one, div_self (threeVarDen_pos ht).ne']

/-- For `-1 / 2 ≤ ν ≤ 1` and `0 < θ₁, θ₂, θ₃`, the numerator `threeVarNum ν θ₁ θ₂ θ₃` is
nonnegative. -/
theorem threeVarNum_nonneg {ν θ₁ θ₂ θ₃ : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    (h₁ : 0 < θ₁) (h₂ : 0 < θ₂) (h₃ : 0 < θ₃) :
    0 ≤ threeVarNum ν θ₁ θ₂ θ₃ := by
  set b₁ : ℝ := (1 - ν) * ((θ₁ + θ₂ + θ₃) / 3) + ν * θ₁
  set b₂ : ℝ := (1 - ν) * ((θ₁ + θ₂ + θ₃) / 3) + ν * θ₂
  set b₃ : ℝ := (1 - ν) * ((θ₁ + θ₂ + θ₃) / 3) + ν * θ₃
  obtain ⟨hb₁, hb₂, hb₃⟩ := threeVarBlendFactor_pos hν0 hν1 h₁ h₂ h₃
  have hprod : 0 < b₁ * b₂ * b₃ := mul_pos (mul_pos hb₁ hb₂) hb₃
  have hsum : b₁ + b₂ + b₃ = θ₁ + θ₂ + θ₃ := by dsimp only [b₁, b₂, b₃]; ring
  have hle : b₁ * b₂ * b₃ ≤ ((θ₁ + θ₂ + θ₃) / 3) ^ 3 := by
    have hcube : (b₁ + b₂ + b₃) ^ 3 / 27 = ((θ₁ + θ₂ + θ₃) / 3) ^ 3 := by rw [hsum]; ring
    rw [← hcube]
    exact Real.mul_three_le_add_cube_div_twentySeven hb₁.le hb₂.le hb₃.le
  rw [threeVarNum_def, sub_nonneg]
  calc
    Real.log (b₁ * b₂ * b₃) ≤ Real.log (((θ₁ + θ₂ + θ₃) / 3) ^ 3) := Real.log_le_log hprod hle
    _ = 3 * Real.log ((θ₁ + θ₂ + θ₃) / 3) := by rw [Real.log_pow]; norm_num

/-- For `-1 / 2 ≤ ν ≤ 1` and `t ∈ anisoTripleSet`, `threeVarRatio ν t.1 t.2.1 t.2.2` is
nonnegative. -/
theorem threeVarRatio_nonneg {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    {t : ℝ × ℝ × ℝ} (ht : t ∈ anisoTripleSet) :
    0 ≤ threeVarRatio ν t.1 t.2.1 t.2.2 := by
  have ht' := mem_anisoTripleSet.mp ht
  rw [threeVarRatio_def]
  exact div_nonneg (threeVarNum_nonneg hν0 hν1 ht'.1 ht'.2.1 ht'.2.2.1) (threeVarDen_pos ht).le

private lemma three_log_mul_sub_log_cube_mul {k m p : ℝ} (hk : 0 < k) (hm : 0 < m) (hp : 0 < p) :
    3 * Real.log (k * m) - Real.log (k ^ 3 * p) = 3 * Real.log m - Real.log p := by
  have hk3 : 0 < k ^ 3 := pow_pos hk 3
  rw [Real.log_mul hk.ne' hm.ne', Real.log_mul hk3.ne' hp.ne', Real.log_pow]
  norm_num
  ring

/-- Positive scaling invariance of `threeVarNum` for `-1 / 2 ≤ ν ≤ 1` and `0 < θ₁, θ₂, θ₃`. -/
theorem threeVarNum_smul {ν k θ₁ θ₂ θ₃ : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    (hk : 0 < k) (h₁ : 0 < θ₁) (h₂ : 0 < θ₂) (h₃ : 0 < θ₃) :
    threeVarNum ν (k * θ₁) (k * θ₂) (k * θ₃) = threeVarNum ν θ₁ θ₂ θ₃ := by
  set m : ℝ := (θ₁ + θ₂ + θ₃) / 3
  set b₁ : ℝ := (1 - ν) * m + ν * θ₁
  set b₂ : ℝ := (1 - ν) * m + ν * θ₂
  set b₃ : ℝ := (1 - ν) * m + ν * θ₃
  obtain ⟨hb₁, hb₂, hb₃⟩ := threeVarBlendFactor_pos hν0 hν1 h₁ h₂ h₃
  have hm : 0 < m := by positivity
  have hp : 0 < b₁ * b₂ * b₃ := mul_pos (mul_pos hb₁ hb₂) hb₃
  have hmean : (k * θ₁ + k * θ₂ + k * θ₃) / 3 = k * m := by dsimp only [m]; ring
  have hprod :
      ((1 - ν) * ((k * θ₁ + k * θ₂ + k * θ₃) / 3) + ν * (k * θ₁)) *
          ((1 - ν) * ((k * θ₁ + k * θ₂ + k * θ₃) / 3) + ν * (k * θ₂)) *
          ((1 - ν) * ((k * θ₁ + k * θ₂ + k * θ₃) / 3) + ν * (k * θ₃)) =
        k ^ 3 * (b₁ * b₂ * b₃) := by
    dsimp only [b₁, b₂, b₃, m]
    ring
  rw [threeVarNum_def, threeVarNum_def, hprod, hmean]
  exact three_log_mul_sub_log_cube_mul hk hm hp

/-- Positive scaling invariance of `threeVarDen` for `0 < θ₁, θ₂, θ₃`. -/
theorem threeVarDen_smul {k θ₁ θ₂ θ₃ : ℝ} (hk : 0 < k)
    (h₁ : 0 < θ₁) (h₂ : 0 < θ₂) (h₃ : 0 < θ₃) :
    threeVarDen (k * θ₁) (k * θ₂) (k * θ₃) = threeVarDen θ₁ θ₂ θ₃ := by
  have hm : 0 < (θ₁ + θ₂ + θ₃) / 3 := by positivity
  have hp : 0 < θ₁ * θ₂ * θ₃ := mul_pos (mul_pos h₁ h₂) h₃
  have hmean : (k * θ₁ + k * θ₂ + k * θ₃) / 3 = k * ((θ₁ + θ₂ + θ₃) / 3) := by ring
  have hprod : k * θ₁ * (k * θ₂) * (k * θ₃) = k ^ 3 * (θ₁ * θ₂ * θ₃) := by ring
  rw [threeVarDen_def, threeVarDen_def, hmean, hprod]
  exact three_log_mul_sub_log_cube_mul hk hm hp

/-- Positive scaling invariance of `threeVarRatio` for `-1 / 2 ≤ ν ≤ 1` and `0 < θ₁, θ₂, θ₃`. -/
theorem threeVarRatio_smul {ν k θ₁ θ₂ θ₃ : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    (hk : 0 < k) (h₁ : 0 < θ₁) (h₂ : 0 < θ₂) (h₃ : 0 < θ₃) :
    threeVarRatio ν (k * θ₁) (k * θ₂) (k * θ₃) = threeVarRatio ν θ₁ θ₂ θ₃ := by
  rw [threeVarRatio_def, threeVarRatio_def, threeVarNum_smul hν0 hν1 hk h₁ h₂ h₃,
    threeVarDen_smul hk h₁ h₂ h₃]

-- Note: lines 491 and 501 of `Entropy_production_optimal.tex` contain a minor proof typo writing
-- `(1 + 2ν) / 2` in place of `(1 + 2ν) / 3` (whereas lines 126, 489, and 528 use `(1 + 2ν) / 3`).
/-- On two-equal triples `(θ₁, θ₂, θ₂)` with `0 < θ₂ < θ₁` and `-1 / 2 ≤ ν ≤ 1`,
`threeVarNum ν θ₁ θ₂ θ₂` equals `oneDimNum ν (θ₁ / θ₂ - 1)`. -/
theorem threeVarNum_twoEqual_eq_oneDimNum {ν θ₁ θ₂ : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    (h₂ : 0 < θ₂) (h₁₂ : θ₂ < θ₁) :
    threeVarNum ν θ₁ θ₂ θ₂ = oneDimNum ν (θ₁ / θ₂ - 1) := by
  have h₁ : 0 < θ₁ := h₂.trans h₁₂
  set x : ℝ := θ₁ / θ₂ - 1
  have hx : 0 < x := sub_pos.mpr ((one_lt_div h₂).mpr h₁₂)
  have ha : 0 < 1 + (1 + 2 * ν) / 3 * x := by
    have hcoeff : 0 ≤ (1 + 2 * ν) / 3 := by linarith
    positivity
  have hb : 0 < 1 + (1 - ν) / 3 * x := by
    have hcoeff : 0 ≤ (1 - ν) / 3 := by linarith
    positivity
  rw [← threeVarNum_smul hν0 hν1 (inv_pos.mpr h₂) h₁ h₂ h₂, threeVarNum_def, oneDimNum_def]
  have hmean : (θ₂⁻¹ * θ₁ + θ₂⁻¹ * θ₂ + θ₂⁻¹ * θ₂) / 3 = 1 + x / 3 := by
    dsimp only [x]
    field_simp [h₂.ne']
    ring
  have hf1 :
      (1 - ν) * ((θ₂⁻¹ * θ₁ + θ₂⁻¹ * θ₂ + θ₂⁻¹ * θ₂) / 3) + ν * (θ₂⁻¹ * θ₁) =
        1 + (1 + 2 * ν) / 3 * x := by
    dsimp only [x]
    field_simp [h₂.ne']
    ring
  have hf2 :
      (1 - ν) * ((θ₂⁻¹ * θ₁ + θ₂⁻¹ * θ₂ + θ₂⁻¹ * θ₂) / 3) + ν * (θ₂⁻¹ * θ₂) =
        1 + (1 - ν) / 3 * x := by
    dsimp only [x]
    field_simp [h₂.ne']
    ring
  rw [hf1, hf2, hmean, Real.log_mul (mul_pos ha hb).ne' hb.ne', Real.log_mul ha.ne' hb.ne']
  ring

/-- On two-equal triples `(θ₁, θ₂, θ₂)` with `0 < θ₂ < θ₁`, `threeVarDen θ₁ θ₂ θ₂` equals
`oneDimDen (θ₁ / θ₂ - 1)`. -/
theorem threeVarDen_twoEqual_eq_oneDimDen {θ₁ θ₂ : ℝ} (h₂ : 0 < θ₂) (h₁₂ : θ₂ < θ₁) :
    threeVarDen θ₁ θ₂ θ₂ = oneDimDen (θ₁ / θ₂ - 1) := by
  have h₁ : 0 < θ₁ := h₂.trans h₁₂
  rw [← threeVarDen_smul (inv_pos.mpr h₂) h₁ h₂ h₂, threeVarDen_def, oneDimDen_def]
  have hmean : (θ₂⁻¹ * θ₁ + θ₂⁻¹ * θ₂ + θ₂⁻¹ * θ₂) / 3 = 1 + (θ₁ / θ₂ - 1) / 3 := by
    field_simp [h₂.ne']
    ring
  have hprod : θ₂⁻¹ * θ₁ * (θ₂⁻¹ * θ₂) * (θ₂⁻¹ * θ₂) = 1 + (θ₁ / θ₂ - 1) := by
    field_simp [h₂.ne']
    ring
  rw [hmean, hprod]

/-- On two-equal triples `(θ₁, θ₂, θ₂)` with `0 < θ₂ < θ₁` and `-1 / 2 ≤ ν ≤ 1`,
`threeVarRatio ν θ₁ θ₂ θ₂` equals `oneDimRatio ν (θ₁ / θ₂ - 1)`. -/
theorem threeVarRatio_twoEqual_eq_oneDimRatio {ν θ₁ θ₂ : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    (h₂ : 0 < θ₂) (h₁₂ : θ₂ < θ₁) :
    threeVarRatio ν θ₁ θ₂ θ₂ = oneDimRatio ν (θ₁ / θ₂ - 1) := by
  rw [threeVarRatio_def, oneDimRatio_def, threeVarNum_twoEqual_eq_oneDimNum hν0 hν1 h₂ h₁₂,
    threeVarDen_twoEqual_eq_oneDimDen h₂ h₁₂]

/-! ### Barbara three-to-two reduction and reduction to 1D -/

private lemma blendProd_eq_poly (ν a b c : ℝ) :
    ((1 - ν) * ((a + b + c) / 3) + ν * a) *
        ((1 - ν) * ((a + b + c) / 3) + ν * b) *
        ((1 - ν) * ((a + b + c) / 3) + ν * c) =
      (1 - ν) ^ 3 * ((a + b + c) / 3) ^ 3 +
        ν * (1 - ν) ^ 2 * (a + b + c) * ((a + b + c) / 3) ^ 2 +
        ν ^ 2 * (1 - ν) * (a * b + b * c + c * a) * ((a + b + c) / 3) +
        ν ^ 3 * (a * b * c) := by
  ring

/-- For `-1 / 2 ≤ ν < 1`, every anisotropic positive triple `t ∈ anisoTripleSet` is majorized in
`threeVarRatio ν` by a reduced two-equal triple `t' ∈ twoEqualTripleSet`. -/
theorem threeVarRatio_le_twoEqual_of_aniso {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1)
    {t : ℝ × ℝ × ℝ} (ht : t ∈ anisoTripleSet) :
    ∃ t' ∈ twoEqualTripleSet,
      threeVarRatio ν t.1 t.2.1 t.2.2 ≤ threeVarRatio ν t'.1 t'.2.1 t'.2.2 := by
  rcases mem_anisoTripleSet.mp ht with ⟨h₁, h₂, h₃, hne⟩
  set S : ℝ := t.1 + t.2.1 + t.2.2
  set P : ℝ := t.1 * t.2.1 * t.2.2
  have hS : 0 < S := by positivity
  have hP : 0 < P := mul_pos (mul_pos h₁ h₂) h₃
  have hPS : P < S ^ 3 / 27 := Real.mul_three_lt_add_cube_div_twentySeven h₁ h₂ h₃ hne
  have hbar := Real.sum_mul_pair_mem_Icc_barbara hP hS hPS h₁ h₂ h₃ rfl rfl
  have htrip := Real.barbara_lower_triplet hP hS hPS
  set α : ℝ := Real.barbaraLowerRoot (4 * P / S ^ 3)
  set t' : ℝ × ℝ × ℝ := (S * (1 - α), S * α / 2, S * α / 2)
  rcases htrip with ⟨ht1', ht2', ht21', hsum', hprod', hpair'⟩
  have ht' : t' ∈ twoEqualTripleSet := mem_twoEqualTripleSet.mpr ⟨ht2', ht21', rfl⟩
  refine ⟨t', ht', ?_⟩
  have hden_pos : 0 < threeVarDen t.1 t.2.1 t.2.2 := threeVarDen_pos ht
  have hden_eq : threeVarDen t'.1 t'.2.1 t'.2.2 = threeVarDen t.1 t.2.1 t.2.2 := by
    rw [threeVarDen_def, threeVarDen_def]
    change 3 * Real.log ((t'.1 + t'.2.1 + t'.2.2) / 3) - Real.log (t'.1 * t'.2.1 * t'.2.2) =
      3 * Real.log (S / 3) - Real.log P
    rw [hsum', hprod']
  obtain ⟨hb1', hb2', hb3'⟩ := threeVarBlendFactor_pos hν0 hν1.le ht1' ht2' ht2'
  have hprod'_pos :
      0 <
        ((1 - ν) * ((t'.1 + t'.2.1 + t'.2.2) / 3) + ν * t'.1) *
          ((1 - ν) * ((t'.1 + t'.2.1 + t'.2.2) / 3) + ν * t'.2.1) *
          ((1 - ν) * ((t'.1 + t'.2.1 + t'.2.2) / 3) + ν * t'.2.2) :=
    mul_pos (mul_pos hb1' hb2') hb3'
  have hprod_le :
      ((1 - ν) * ((t'.1 + t'.2.1 + t'.2.2) / 3) + ν * t'.1) *
          ((1 - ν) * ((t'.1 + t'.2.1 + t'.2.2) / 3) + ν * t'.2.1) *
          ((1 - ν) * ((t'.1 + t'.2.1 + t'.2.2) / 3) + ν * t'.2.2) ≤
        ((1 - ν) * ((t.1 + t.2.1 + t.2.2) / 3) + ν * t.1) *
          ((1 - ν) * ((t.1 + t.2.1 + t.2.2) / 3) + ν * t.2.1) *
          ((1 - ν) * ((t.1 + t.2.1 + t.2.2) / 3) + ν * t.2.2) := by
    rw [blendProd_eq_poly, blendProd_eq_poly]
    have hdiff :
        ((1 - ν) ^ 3 * ((t.1 + t.2.1 + t.2.2) / 3) ^ 3 +
            ν * (1 - ν) ^ 2 * (t.1 + t.2.1 + t.2.2) * ((t.1 + t.2.1 + t.2.2) / 3) ^ 2 +
            ν ^ 2 * (1 - ν) * (t.1 * t.2.1 + t.2.1 * t.2.2 + t.2.2 * t.1) *
              ((t.1 + t.2.1 + t.2.2) / 3) +
            ν ^ 3 * (t.1 * t.2.1 * t.2.2)) -
          ((1 - ν) ^ 3 * ((t'.1 + t'.2.1 + t'.2.2) / 3) ^ 3 +
            ν * (1 - ν) ^ 2 * (t'.1 + t'.2.1 + t'.2.2) * ((t'.1 + t'.2.1 + t'.2.2) / 3) ^ 2 +
            ν ^ 2 * (1 - ν) * (t'.1 * t'.2.1 + t'.2.1 * t'.2.2 + t'.2.2 * t'.1) *
              ((t'.1 + t'.2.1 + t'.2.2) / 3) +
            ν ^ 3 * (t'.1 * t'.2.1 * t'.2.2)) =
          ν ^ 2 * (1 - ν) * (S / 3) *
            ((t.1 * t.2.1 + t.2.1 * t.2.2 + t.2.2 * t.1) -
              1 / 4 * S ^ 2 * (4 * α - 3 * α ^ 2)) := by
      rw [hsum', hprod', hpair']
      dsimp only [S, P]
      ring
    have hnonneg :
        0 ≤
          ν ^ 2 * (1 - ν) * (S / 3) *
            ((t.1 * t.2.1 + t.2.1 * t.2.2 + t.2.2 * t.1) -
              1 / 4 * S ^ 2 * (4 * α - 3 * α ^ 2)) := by
      have h1 : 0 ≤ 1 - ν := by linarith
      have h2 : 0 ≤ (t.1 * t.2.1 + t.2.1 * t.2.2 + t.2.2 * t.1) -
          1 / 4 * S ^ 2 * (4 * α - 3 * α ^ 2) := sub_nonneg.mpr hbar.1
      positivity
    linarith
  have hnum_le : threeVarNum ν t.1 t.2.1 t.2.2 ≤ threeVarNum ν t'.1 t'.2.1 t'.2.2 := by
    rw [threeVarNum_def, threeVarNum_def]
    have hlog_mean :
        3 * Real.log ((t.1 + t.2.1 + t.2.2) / 3) =
          3 * Real.log ((t'.1 + t'.2.1 + t'.2.2) / 3) := by
      rw [hsum']
    linarith [Real.log_le_log hprod'_pos hprod_le]
  rw [threeVarRatio_def, threeVarRatio_def, hden_eq]
  exact div_le_div_of_nonneg_right hnum_le hden_pos.le

/-- For `-1 / 2 ≤ ν ≤ 1`, the image of `twoEqualTripleSet` under `threeVarRatio ν` coincides
with the image of `(0, ∞)` under `oneDimRatio ν`. -/
theorem image_twoEqual_threeVarRatio_eq_oneDimRatio {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1) :
    (fun t : ℝ × ℝ × ℝ ↦ threeVarRatio ν t.1 t.2.1 t.2.2) '' twoEqualTripleSet =
      oneDimRatio ν '' Set.Ioi 0 := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    dsimp only
    rcases mem_twoEqualTripleSet.mp ht with ⟨h₂, h₁₂, h₂₃⟩
    refine ⟨t.1 / t.2.1 - 1, sub_pos.mpr ((one_lt_div h₂).mpr h₁₂), ?_⟩
    rw [h₂₃, threeVarRatio_twoEqual_eq_oneDimRatio hν0 hν1 h₂ h₁₂]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(1 + x, 1, 1), mem_twoEqualTripleSet.mpr ⟨zero_lt_one, ?_, rfl⟩, ?_⟩
    · dsimp only
      linarith [Set.mem_Ioi.mp hx]
    · dsimp only
      have hx1 : (1 : ℝ) < 1 + x := by linarith [Set.mem_Ioi.mp hx]
      rw [threeVarRatio_twoEqual_eq_oneDimRatio hν0 hν1 zero_lt_one hx1]
      simp

/-- For `-1 / 2 ≤ ν < 1`, `threeVarRatio ν` is bounded above on `twoEqualTripleSet`. -/
theorem bddAbove_threeVarRatio_twoEqual {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1) :
    BddAbove ((fun t : ℝ × ℝ × ℝ ↦ threeVarRatio ν t.1 t.2.1 t.2.2) '' twoEqualTripleSet) := by
  rw [image_twoEqual_threeVarRatio_eq_oneDimRatio hν0 hν1.le]
  exact bddAbove_oneDimRatio hν0 hν1

/-- For `-1 / 2 ≤ ν < 1`, `threeVarRatio ν` is bounded above on `anisoTripleSet`. -/
theorem bddAbove_threeVarRatio_aniso {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1) :
    BddAbove ((fun t : ℝ × ℝ × ℝ ↦ threeVarRatio ν t.1 t.2.1 t.2.2) '' anisoTripleSet) := by
  obtain ⟨M, hM⟩ := bddAbove_threeVarRatio_twoEqual hν0 hν1
  refine ⟨M, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  obtain ⟨t', ht', hle⟩ := threeVarRatio_le_twoEqual_of_aniso hν0 hν1 ht
  exact hle.trans (hM ⟨t', ht', rfl⟩)

/-- For `-1 / 2 ≤ ν < 1`, the supremum of `threeVarRatio ν` over `anisoTripleSet` equals its
supremum over `twoEqualTripleSet`. -/
theorem sSup_threeVarRatio_aniso_eq_twoEqual {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1) :
    sSup ((fun t : ℝ × ℝ × ℝ ↦ threeVarRatio ν t.1 t.2.1 t.2.2) '' anisoTripleSet) =
      sSup ((fun t : ℝ × ℝ × ℝ ↦ threeVarRatio ν t.1 t.2.1 t.2.2) '' twoEqualTripleSet) := by
  have h211_two : ((2 : ℝ), 1, 1) ∈ twoEqualTripleSet :=
    mem_twoEqualTripleSet.mpr ⟨zero_lt_one, one_lt_two, rfl⟩
  have hne_two :
      ((fun t : ℝ × ℝ × ℝ ↦ threeVarRatio ν t.1 t.2.1 t.2.2) '' twoEqualTripleSet).Nonempty :=
    ⟨_, ⟨(2, 1, 1), h211_two, rfl⟩⟩
  have hne_aniso :
      ((fun t : ℝ × ℝ × ℝ ↦ threeVarRatio ν t.1 t.2.1 t.2.2) '' anisoTripleSet).Nonempty :=
    ⟨_, ⟨(2, 1, 1), twoEqualTripleSet_subset_anisoTripleSet h211_two, rfl⟩⟩
  apply le_antisymm
  · refine csSup_le hne_aniso ?_
    rintro y ⟨t, ht, rfl⟩
    obtain ⟨t', ht', hle⟩ := threeVarRatio_le_twoEqual_of_aniso hν0 hν1 ht
    exact hle.trans (le_csSup (bddAbove_threeVarRatio_twoEqual hν0 hν1) ⟨t', ht', rfl⟩)
  · exact csSup_le_csSup (bddAbove_threeVarRatio_aniso hν0 hν1) hne_two
      (Set.image_mono twoEqualTripleSet_subset_anisoTripleSet)

/-- For `-1 / 2 ≤ ν < 1`, the supremum of `threeVarRatio ν` over `anisoTripleSet` equals
`optConst ν`. -/
theorem sSup_threeVarRatio_aniso_eq_optConst {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1) :
    sSup ((fun t : ℝ × ℝ × ℝ ↦ threeVarRatio ν t.1 t.2.1 t.2.2) '' anisoTripleSet) =
      optConst ν := by
  rw [sSup_threeVarRatio_aniso_eq_twoEqual hν0 hν1,
    image_twoEqual_threeVarRatio_eq_oneDimRatio hν0 hν1.le, ← optConst_def]

/-- For `-1 / 2 ≤ ν < 1` and `t ∈ anisoTripleSet`,
`threeVarRatio ν t.1 t.2.1 t.2.2 ≤ optConst ν`. -/
theorem threeVarRatio_le_optConst {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1)
    {t : ℝ × ℝ × ℝ} (ht : t ∈ anisoTripleSet) :
    threeVarRatio ν t.1 t.2.1 t.2.2 ≤ optConst ν := by
  rw [← sSup_threeVarRatio_aniso_eq_optConst hν0 hν1]
  exact le_csSup (bddAbove_threeVarRatio_aniso hν0 hν1) ⟨t, ht, rfl⟩

/-- For `-1 / 2 ≤ ν < 1` and all positive `θ₁, θ₂, θ₃`, the numerator inequality
`threeVarNum ν θ₁ θ₂ θ₃ ≤ optConst ν * threeVarDen θ₁ θ₂ θ₃` holds (including on the diagonal). -/
theorem threeVarNum_le_optConst_mul_threeVarDen {ν θ₁ θ₂ θ₃ : ℝ}
    (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1) (h₁ : 0 < θ₁) (h₂ : 0 < θ₂) (h₃ : 0 < θ₃) :
    threeVarNum ν θ₁ θ₂ θ₃ ≤ optConst ν * threeVarDen θ₁ θ₂ θ₃ := by
  by_cases hdiag : θ₁ = θ₂ ∧ θ₂ = θ₃
  · rcases hdiag with ⟨rfl, rfl⟩
    simp
  · have ht : (θ₁, θ₂, θ₃) ∈ anisoTripleSet :=
      mem_anisoTripleSet.mpr ⟨h₁, h₂, h₃, hdiag⟩
    have hden : 0 < threeVarDen θ₁ θ₂ θ₃ := threeVarDen_pos ht
    have hle : threeVarRatio ν θ₁ θ₂ θ₃ ≤ optConst ν := threeVarRatio_le_optConst hν0 hν1 ht
    rw [threeVarRatio_def, div_le_iff₀ hden] at hle
    exact hle

/-- Concrete non-vacuity benchmark witness on the two-equal anisotropic triple `(2, 1, 1)` at
`ν = -1 / 2`. -/
theorem threeVarRatio_benchmark_witness :
    ((2 : ℝ), 1, 1) ∈ anisoTripleSet ∧
      0 < threeVarDen 2 1 1 ∧
      0 < threeVarRatio (-1 / 2) 2 1 1 ∧
      threeVarRatio (-1 / 2) 2 1 1 < optConst (-1 / 2) := by
  have htwo : ((2 : ℝ), 1, 1) ∈ twoEqualTripleSet :=
    mem_twoEqualTripleSet.mpr ⟨zero_lt_one, one_lt_two, rfl⟩
  have haniso : ((2 : ℝ), 1, 1) ∈ anisoTripleSet :=
    twoEqualTripleSet_subset_anisoTripleSet htwo
  have hden : 0 < threeVarDen 2 1 1 := threeVarDen_pos haniso
  have hred : threeVarRatio (-1 / 2) 2 1 1 = oneDimRatio (-1 / 2) 1 := by
    have h := threeVarRatio_twoEqual_eq_oneDimRatio (ν := -1 / 2) (θ₁ := 2) (θ₂ := 1)
      (by norm_num) (by norm_num) zero_lt_one one_lt_two
    simpa only [div_one, show (2 : ℝ) - 1 = 1 by norm_num] using h
  refine ⟨haniso, hden, ?_, ?_⟩
  · rw [hred]
    exact oneDimRatio_pos (by norm_num) (by norm_num) (by norm_num) zero_lt_one
  · rw [hred, optConst_neg_half]
    exact oneDimRatio_neg_half_lt_half zero_lt_one

/-- Concrete non-vacuity benchmark witness on the strictly distinct anisotropic triple `(1, 2, 3)`
at `ν = -1 / 2`. -/
theorem threeVarRatio_distinct_benchmark_witness :
    ((1 : ℝ), 2, 3) ∈ anisoTripleSet ∧
      0 < threeVarDen 1 2 3 ∧
      0 < threeVarRatio (-1 / 2) 1 2 3 ∧
      threeVarRatio (-1 / 2) 1 2 3 < optConst (-1 / 2) := by
  have haniso : ((1 : ℝ), 2, 3) ∈ anisoTripleSet :=
    mem_anisoTripleSet.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hden : 0 < threeVarDen 1 2 3 := threeVarDen_pos haniso
  have hnum_pos : 0 < threeVarNum (-1 / 2) 1 2 3 := by
    rw [threeVarNum_def, sub_pos]
    have hm : ((1 : ℝ) + 2 + 3) / 3 = 2 := by norm_num
    have hp :
        ((1 - (-1 / 2 : ℝ)) * 2 + (-1 / 2) * 1) *
            ((1 - (-1 / 2 : ℝ)) * 2 + (-1 / 2) * 2) *
            ((1 - (-1 / 2 : ℝ)) * 2 + (-1 / 2) * 3) =
          15 / 2 := by
      norm_num
    rw [hm, hp]
    calc
      Real.log (15 / 2) < Real.log ((2 : ℝ) ^ 3) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      _ = 3 * Real.log 2 := by rw [Real.log_pow]; norm_num
  obtain ⟨t', ht', hle⟩ :=
    threeVarRatio_le_twoEqual_of_aniso (ν := -1 / 2) (by norm_num) (by norm_num) haniso
  rcases mem_twoEqualTripleSet.mp ht' with ⟨ht2, ht12, ht23⟩
  have hred : threeVarRatio (-1 / 2) t'.1 t'.2.1 t'.2.2 =
      oneDimRatio (-1 / 2) (t'.1 / t'.2.1 - 1) := by
    rw [ht23]
    exact threeVarRatio_twoEqual_eq_oneDimRatio (by norm_num) (by norm_num) ht2 ht12
  have hlt_opt : threeVarRatio (-1 / 2) 1 2 3 < optConst (-1 / 2) := by
    rw [optConst_neg_half]
    calc
      threeVarRatio (-1 / 2) 1 2 3 ≤ threeVarRatio (-1 / 2) t'.1 t'.2.1 t'.2.2 := hle
      _ = oneDimRatio (-1 / 2) (t'.1 / t'.2.1 - 1) := hred
      _ < 1 / 2 := oneDimRatio_neg_half_lt_half (sub_pos.mpr ((one_lt_div ht2).mpr ht12))
  refine ⟨haniso, hden, ?_, hlt_opt⟩
  rw [threeVarRatio_def]
  exact div_pos hnum_pos hden

end Papers.arxiv_2104_14328
