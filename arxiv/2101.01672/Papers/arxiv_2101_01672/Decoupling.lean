module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Filoche, Svitlana Mayboroda, Terence
   Tao, "The effective potential of an $M$-matrix", arXiv:2101.01672,
   https://arxiv.org/abs/2101.01672, DOI: https://doi.org/10.1063/5.0042629. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01672.Separation

import Papers.arxiv_2101_01672.DoubleCommutator
import Papers.arxiv_2101_01672.Localization

/-!
# Spectral Decoupling, Eigenvalue Counting, and Double-Well Witnesses for Z-Matrices

Exponential spectral decoupling and cumulative eigenvalue comparison for real symmetric Z-matrices
and nonsingular M-matrices under Agmon well-separation (`arXiv:2101.01672`):

1. **Exponential decoupling of local and global eigenvectors**: under
   `IsWellSeparation A u Ebar S K_part Ω`, local eigenvectors on `Ω ℓ` with `μ ≤ Ebar - δ`
   decouple exponentially into the global `(μ - δ, μ + δ)` eigenspace
   (`norm_sub_globalSpectralProj_sq_le`), and global eigenvectors with `lam ≤ Ebar - δ`
   decouple exponentially into the combined local `(lam - δ, lam + δ)` eigenspace
   (`norm_sub_localSpectralProj_sq_le`) for arbitrary index types `L` and without requiring
   `⋃ ℓ, Ω ℓ = Set.univ`.
2. **Cumulative eigenvalue counting**: two-sided `min`-truncated rank comparison between
   `localEigenvalueCount` and `globalEigenvalueCount`
   (`min_eigenvalueCount_le_and_le`).
3. **Landscape specializations**: `u = landscape A` corollaries for symmetric nonsingular
   M-matrices (`norm_sub_globalSpectralProj_landscape_sq_le`,
   `norm_sub_localSpectralProj_landscape_sq_le`,
   `min_eigenvalueCount_landscape_le_and_le`).
4. **Joint intended-domain non-vacuity witness**: an explicit connected
   (`Matrix.IsBlockIrreducible`) `6 × 6` tridiagonal double-well discrete Schrödinger symmetric
   nonsingular M-matrix satisfying all localization, separation, decoupling, and `2`-state counting
   hypotheses and conclusions (`exists_doubleWell_schrodinger_decoupling_witness`).

## Main declarations

* `norm_sub_globalSpectralProj_sq_le`, `norm_sub_localSpectralProj_sq_le`.
* `min_eigenvalueCount_le_and_le`.
* `norm_sub_globalSpectralProj_landscape_sq_le`,
  `norm_sub_localSpectralProj_landscape_sq_le`,
  `min_eigenvalueCount_landscape_le_and_le`.
* `exists_doubleWell_schrodinger_decoupling_witness`.

## Source correspondence

Corresponds to `Filoche-Mayboroda-Tao-arXiv-v2.tex`:
* `` (``, ``):
  `norm_sub_globalSpectralProj_sq_le`, `norm_sub_localSpectralProj_sq_le`,
  `norm_sub_globalSpectralProj_landscape_sq_le`,
  `norm_sub_localSpectralProj_landscape_sq_le`.
* `` (``):
  `min_eigenvalueCount_le_and_le`, `min_eigenvalueCount_landscape_le_and_le`.
* `` (``, ``, ``, ``,
  `` joint intended-domain witness):
  `exists_doubleWell_schrodinger_decoupling_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_01672

open scoped Function InnerProductSpace Matrix ENNReal NNReal RealInnerProductSpace
open Real Matrix

/-! ### 1. Exponential decoupling of local and global eigenvectors -/

section DecouplingHelpers

private noncomputable def innerBdryFinset {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (M : Set ι) :
    Finset ι := by classical exact Finset.univ.filter (· ∈ innerBoundary A M)

private noncomputable def outerBdryFinset {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (M : Set ι) :
    Finset ι := by classical exact Finset.univ.filter (· ∈ outerBoundary A M)

@[simp] private lemma mem_innerBdryFinset_iff {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {M : Set ι}
    {x : ι} : x ∈ innerBdryFinset A M ↔ x ∈ innerBoundary A M := by classical simp [innerBdryFinset]

@[simp] private lemma mem_outerBdryFinset_iff {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {M : Set ι}
    {x : ι} : x ∈ outerBdryFinset A M ↔ x ∈ outerBoundary A M := by classical simp [outerBdryFinset]

private lemma disjoint_innerBdryFinset_outerBdryFinset {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (M : Set ι) : Disjoint (innerBdryFinset A M) (outerBdryFinset A M) :=
  Finset.disjoint_left.mpr fun _ hx hy ↦
    (mem_outerBoundary_iff.mp (mem_outerBdryFinset_iff.mp hy)).1
      (innerBoundary_subset A M (mem_innerBdryFinset_iff.mp hx))

private lemma mulVec_pos_of_mem_fullBoundary {ι L : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hSymm : A.IsSymm) {u : ι → ℝ} (hu : ∀ i, 0 < u i) {Ebar : ℝ} (hEbar : 0 < Ebar)
    {S : ℝ} {K_part Ω : L → Set ι} (hSep : IsWellSeparation A u Ebar S K_part Ω)
    {ℓ : L} {z : ι} (hz : z ∈ fullBoundary A (Ω ℓ)) :
    0 < (A *ᵥ u) z := by
  have hnot := (hSep.le_agmonSetDist_well_of_mem_fullBoundary hSymm hz).2.2
  have hgt : Ebar < (A *ᵥ u) z / u z := by
    simpa [effectivePotential_apply] using notMem_wellSet_iff.mp hnot
  have hmul : 0 < ((A *ᵥ u) z / u z) * u z := mul_pos (hEbar.trans hgt) (hu z)
  rwa [div_mul_cancel₀ _ (hu z).ne'] at hmul

private lemma toEuclideanLin_restrictMatrix_of_restrictVec_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (M : Set ι) {χ : EuclideanSpace ℝ ι}
    (hχ : restrictVec M χ = χ) :
    toEuclideanLin (restrictMatrix A M) χ = restrictVec M (toEuclideanLin A χ) := by
  classical
  ext x
  by_cases hx : x ∈ M
  · rw [restrictVec_ofLp_of_mem _ hx]
    simp only [ofLp_toLpLin, toLin'_apply, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ M
    · rw [restrictMatrix_apply]; simp [hx, hy]
    · have h0 : χ.ofLp y = 0 := by rw [← hχ, restrictVec_ofLp_of_notMem χ hy]
      simp [h0]
  · rw [restrictVec_ofLp_of_notMem _ hx]
    simp only [ofLp_toLpLin, toLin'_apply, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [restrictMatrix_apply]; simp [hx]

private lemma norm_restrictVec_toEuclideanLin_restrictVec_compl_sq {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (M : Set ι) (v : EuclideanSpace ℝ ι) :
    ‖restrictVec M (toEuclideanLin A (restrictVec Mᶜ v))‖ ^ 2 =
      ∑ x ∈ innerBdryFinset A M, (∑ y ∈ outerBdryFinset A M, A x y * v.ofLp y) ^ 2 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_compl_add_sum (innerBdryFinset A M)]
  have hcompl :
      ∑ x ∈ (innerBdryFinset A M)ᶜ,
        ((restrictVec M (toEuclideanLin A (restrictVec Mᶜ v))).ofLp x) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx_not_in : x ∉ innerBoundary A M :=
      mt mem_innerBdryFinset_iff.mpr (Finset.mem_compl.mp hx)
    have hrx : (restrictVec M (toEuclideanLin A (restrictVec Mᶜ v))).ofLp x = 0 := by
      by_cases hxM : x ∈ M
      · rw [restrictVec_ofLp_of_mem _ hxM]
        simp only [ofLp_toLpLin, toLin'_apply, mulVec, dotProduct]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hyM : y ∈ M
        · simp [hyM]
        · have hAxy : A x y = 0 := by
            by_contra hne; exact hx_not_in (mem_innerBoundary_iff.mpr ⟨hxM, y, hyM, hne⟩)
          rw [hAxy, zero_mul]
      · exact restrictVec_ofLp_of_notMem _ hxM
    rw [hrx, sq, mul_zero]
  rw [hcompl, zero_add]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxM : x ∈ M := (mem_innerBoundary_iff.mp (mem_innerBdryFinset_iff.mp hx)).1
  rw [restrictVec_ofLp_of_mem _ hxM]
  congr 1
  simp only [ofLp_toLpLin, toLin'_apply, mulVec, dotProduct]
  rw [← Finset.sum_compl_add_sum (outerBdryFinset A M)]
  have hzero : ∑ y ∈ (outerBdryFinset A M)ᶜ, A x y * (restrictVec Mᶜ v).ofLp y = 0 := by
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hy_not_out : y ∉ outerBoundary A M :=
      mt mem_outerBdryFinset_iff.mpr (Finset.mem_compl.mp hy)
    by_cases hyM : y ∈ M
    · simp [hyM]
    · have hAxy : A x y = 0 := by
        by_contra hne; exact hy_not_out (mem_outerBoundary_iff.mpr ⟨hyM, x, hxM, hne⟩)
      rw [hAxy, zero_mul]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy_notM : y ∉ M := (mem_outerBoundary_iff.mp (mem_outerBdryFinset_iff.mp hy)).1
  simp [hy_notM]

private lemma norm_toEuclideanLin_sub_smul_sq_of_isLocalEigenvector {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) {M : Set ι} {μ : ℝ}
    {φ : EuclideanSpace ℝ ι} (hφ : IsLocalEigenvector A M μ φ) :
    ‖toEuclideanLin A φ - μ • φ‖ ^ 2 =
      ∑ x ∈ outerBdryFinset A M, (∑ y ∈ innerBdryFinset A M, A x y * φ.ofLp y) ^ 2 := by
  have hr_eq :
      toEuclideanLin A φ - μ • φ = restrictVec Mᶜ (toEuclideanLin A (restrictVec Mᶜᶜ φ)) := by
    rw [compl_compl, (isLocalEigenvector_iff.mp hφ).1]; ext x
    by_cases hxM : x ∈ M
    · simp [hxM, ofLp_toLpLin, toLin'_apply, hφ.mulVec_apply_of_mem hxM]
    · simp [hxM, hφ.ofLp_eq_zero_of_notMem hxM]
  have hin : innerBdryFinset A Mᶜ = outerBdryFinset A M := by
    ext x; simp only [mem_innerBdryFinset_iff, mem_outerBdryFinset_iff, mem_innerBoundary_iff,
      mem_outerBoundary_iff, Set.mem_compl_iff, not_not]
    exact ⟨fun ⟨hx, j, hj, hne⟩ ↦ ⟨hx, j, hj, by rwa [hSymm.apply x j]⟩,
      fun ⟨hx, j, hj, hne⟩ ↦ ⟨hx, j, hj, by rwa [hSymm.apply j x]⟩⟩
  have hout : outerBdryFinset A Mᶜ = innerBdryFinset A M := by
    ext y; simp only [mem_outerBdryFinset_iff, mem_innerBdryFinset_iff, mem_outerBoundary_iff,
      mem_innerBoundary_iff, Set.mem_compl_iff, not_not]
    exact ⟨fun ⟨hy, k, hk, hne⟩ ↦ ⟨hy, k, hk, by rwa [hSymm.apply k y]⟩,
      fun ⟨hy, k, hk, hne⟩ ↦ ⟨hy, k, hk, by rwa [hSymm.apply y k]⟩⟩
  rw [hr_eq, norm_restrictVec_toEuclideanLin_restrictVec_compl_sq, hin, hout]

private lemma norm_restrictMatrix_sub_smul_sq_of_eigenvector {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} {M : Set ι} {lam : ℝ}
    {ψ : EuclideanSpace ℝ ι} (hψ : toEuclideanLin A ψ = lam • ψ) :
    ‖toEuclideanLin (restrictMatrix A M) (restrictVec M ψ) - lam • restrictVec M ψ‖ ^ 2 =
      ∑ x ∈ innerBdryFinset A M, (∑ y ∈ outerBdryFinset A M, A x y * ψ.ofLp y) ^ 2 := by
  have hsplit : restrictVec M ψ - ψ = - restrictVec Mᶜ ψ := by
    ext y; by_cases hy : y ∈ M <;> simp [hy]
  have hr_eq :
      toEuclideanLin (restrictMatrix A M) (restrictVec M ψ) - lam • restrictVec M ψ =
        - restrictVec M (toEuclideanLin A (restrictVec Mᶜ ψ)) := by
    rw [toEuclideanLin_restrictMatrix_of_restrictVec_eq A M (restrictVec_idem M ψ)]
    have hsmul : lam • restrictVec M ψ = restrictVec M (toEuclideanLin A ψ) := by
      rw [hψ]; simp_rw [restrictVec_def]; rw [map_smul]
    rw [hsmul]; simp_rw [restrictVec_def]; rw [← map_sub, ← map_sub]
    simp_rw [← restrictVec_def]; rw [hsplit]; simp_rw [restrictVec_def]; rw [map_neg, map_neg]
  rw [hr_eq, norm_neg, norm_restrictVec_toEuclideanLin_restrictVec_compl_sq]

private lemma err_sq_le_of_schur_and_agmon_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) (hZ : A.IsZMatrix)
    {Wc : ℕ} (hWc : 2 ≤ Wc) (hConn : HasConnectivityAtMost A Wc)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) {E Ebar δ S : ℝ} (hδ : 0 < δ) (hE : E ≤ Ebar - δ)
    (hS : 0 ≤ S) (D : Set ι) {φ : EuclideanSpace ℝ ι} (hφ : IsLocalEigenvector A Dᶜ E φ)
    (B : Finset ι) (hBwell : ∀ k ∈ B, k ∉ wellSet A u Ebar)
    (hBdist : ∀ k ∈ B, ENNReal.ofReal S ≤ agmonSetDist A u Ebar k (wellSet A u Ebar \ D))
    {errSq : ℝ} (herr : δ ^ 2 * errSq ≤ maxEntryAbs A ^ 2 * ∑ y ∈ B, (φ.ofLp y) ^ 2) :
    errSq ≤
      ((Wc : ℝ) ^ 2 / δ ^ 3) * maxEntryAbs A ^ 3 * exp (-(2 * S / sqrt (Wc : ℝ))) * ‖φ‖ ^ 2 := by
  have hWc_ge2 : (2 : ℝ) ≤ Wc := by exact_mod_cast hWc
  have hWc_pos : (0 : ℝ) < Wc := by linarith
  let α : ℝ := sqrt (2 / (Wc : ℝ))
  have hα_pos : 0 < α := sqrt_pos.mpr (div_pos zero_lt_two hWc_pos)
  have htail := sum_sq_le_of_agmonSetDist_ge hSymm hZ hWc hConn hu (by linarith : E < Ebar)
    D hφ hα_pos le_rfl hS B hBwell hBdist
  let Mcut : Set ι := wellSet A u Ebar \ D
  have hfrac_le : (Wc : ℝ) / (2 * (Ebar - E)) ≤ (Wc : ℝ) ^ 2 / δ := by
    calc
      (Wc : ℝ) / (2 * (Ebar - E)) ≤ (Wc : ℝ) / (2 * δ) :=
        div_le_div_of_nonneg_left hWc_pos.le (by positivity) (by linarith)
      _ = ((Wc : ℝ) / 2) / δ := by ring
      _ ≤ (Wc : ℝ) ^ 2 / δ := div_le_div_of_nonneg_right (by nlinarith) hδ.le
  have hexp_le : exp (-(2 * α * S)) ≤ exp (-(2 * S / sqrt (Wc : ℝ))) := by
    refine exp_le_exp.mpr (neg_le_neg ?_)
    have hsqrt_pos : 0 < sqrt (Wc : ℝ) := sqrt_pos.mpr hWc_pos
    have hone_le : (1 : ℝ) ≤ sqrt 2 := le_sqrt_of_sq_le (by norm_num)
    simp only [α, sqrt_div zero_le_two]
    calc
      2 * S / sqrt (Wc : ℝ) = (2 * S) * (1 / sqrt (Wc : ℝ)) := by ring
      _ ≤ (2 * S) * (sqrt 2 / sqrt (Wc : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hone_le hsqrt_pos.le)
            (mul_nonneg zero_le_two hS)
      _ = 2 * (sqrt 2 / sqrt (Wc : ℝ)) * S := by ring
  have hprod1 :
      ((Wc : ℝ) / (2 * (Ebar - E))) * cutMaxEntryAbs A Mcut ≤
        ((Wc : ℝ) ^ 2 / δ) * maxEntryAbs A :=
    mul_le_mul hfrac_le (cutMaxEntryAbs_le_maxEntryAbs A Mcut)
      (cutMaxEntryAbs_nonneg A Mcut) (div_nonneg (sq_nonneg _) hδ.le)
  have hcoeff :
      ((Wc : ℝ) / (2 * (Ebar - E))) * cutMaxEntryAbs A Mcut * exp (-(2 * α * S)) ≤
        ((Wc : ℝ) ^ 2 / δ) * maxEntryAbs A * exp (-(2 * S / sqrt (Wc : ℝ))) :=
    mul_le_mul hprod1 hexp_le (exp_pos _).le
      (mul_nonneg (div_nonneg (sq_nonneg _) hδ.le) (maxEntryAbs_nonneg A))
  have htail' :
      ∑ y ∈ B, (φ.ofLp y) ^ 2 ≤
        ((Wc : ℝ) ^ 2 / δ) * maxEntryAbs A * exp (-(2 * S / sqrt (Wc : ℝ))) * ‖φ‖ ^ 2 :=
    htail.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖φ‖))
  refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos hδ)
  have hδ_ne : δ ≠ 0 := hδ.ne'
  calc
    δ ^ 2 * errSq ≤ maxEntryAbs A ^ 2 * ∑ y ∈ B, (φ.ofLp y) ^ 2 := herr
    _ ≤ maxEntryAbs A ^ 2 *
          (((Wc : ℝ) ^ 2 / δ) * maxEntryAbs A * exp (-(2 * S / sqrt (Wc : ℝ))) * ‖φ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left htail' (sq_nonneg _)
    _ = δ ^ 2 * (((Wc : ℝ) ^ 2 / δ ^ 3) * maxEntryAbs A ^ 3 *
          exp (-(2 * S / sqrt (Wc : ℝ))) * ‖φ‖ ^ 2) := by
        field_simp [hδ_ne]

private lemma mul_norm_restrictVec_sq_le_norm_restrictMatrix_sub_sq {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) (hZ : A.IsZMatrix)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) {Ebar lam δ : ℝ} (hδ : 0 < δ) (hlam : lam ≤ Ebar - δ)
    {R : Set ι} (hR : ∀ i ∈ R, i ∉ wellSet A u Ebar) (ψ : EuclideanSpace ℝ ι) :
    δ ^ 2 * ‖restrictVec R ψ‖ ^ 2 ≤
      ‖toEuclideanLin (restrictMatrix A R) (restrictVec R ψ) - lam • restrictVec R ψ‖ ^ 2 := by
  let χ : EuclideanSpace ℝ ι := restrictVec R ψ
  let w : EuclideanSpace ℝ ι := toEuclideanLin (restrictMatrix A R) χ - lam • χ
  have hEbar_le : Ebar * ‖χ‖ ^ 2 ≤ ⟪toEuclideanLin A χ, χ⟫_ℝ := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (sum_mulVec_div_mul_sq_le_inner hSymm hZ hu χ)
    by_cases hi : i ∈ R
    · have hgt : Ebar < (A *ᵥ u) i / u i := by
        simpa [effectivePotential_apply] using notMem_wellSet_iff.mp (hR i hi)
      exact mul_le_mul_of_nonneg_right hgt.le (sq_nonneg _)
    · simp [χ, restrictVec_ofLp_of_notMem ψ hi]
  have hinner_eq : ⟪toEuclideanLin (restrictMatrix A R) χ, χ⟫_ℝ = ⟪toEuclideanLin A χ, χ⟫_ℝ := by
    rw [toEuclideanLin_restrictMatrix_of_restrictVec_eq A R (restrictVec_idem R ψ),
      PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ R <;> simp [χ, hi]
  have hδ_le_inner : δ * ‖χ‖ ^ 2 ≤ ‖w‖ * ‖χ‖ := by
    have hsub_inner : ⟪w, χ⟫_ℝ = ⟪toEuclideanLin A χ, χ⟫_ℝ - lam * ‖χ‖ ^ 2 := by
      simp only [w, inner_sub_left, hinner_eq, real_inner_smul_left, real_inner_self_eq_norm_sq]
    calc
      δ * ‖χ‖ ^ 2 ≤ (Ebar - lam) * ‖χ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = Ebar * ‖χ‖ ^ 2 - lam * ‖χ‖ ^ 2 := by ring
      _ ≤ ⟪toEuclideanLin A χ, χ⟫_ℝ - lam * ‖χ‖ ^ 2 := sub_le_sub_right hEbar_le _
      _ = ⟪w, χ⟫_ℝ := hsub_inner.symm
      _ ≤ ‖w‖ * ‖χ‖ := real_inner_le_norm w χ
  change δ ^ 2 * ‖χ‖ ^ 2 ≤ ‖w‖ ^ 2
  by_cases hχ0 : ‖χ‖ = 0
  · rw [hχ0]; simp
  · have hχ_pos : 0 < ‖χ‖ := lt_of_le_of_ne (norm_nonneg χ) (Ne.symm hχ0)
    have hδ_norm : δ * ‖χ‖ ≤ ‖w‖ :=
      le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hδ_le_inner) hχ_pos
    calc
      δ ^ 2 * ‖χ‖ ^ 2 = (δ * ‖χ‖) ^ 2 := by ring
      _ ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hδ.le (norm_nonneg χ)) hδ_norm 2

private lemma starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V : Submodule ℝ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h; rfl

private lemma localEigenspace_empty_eq_bot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (mu : ℝ) :
    localEigenspace A ∅ mu = ⊥ := by
  rw [eq_bot_iff]; intro φ hφ; ext i
  exact (mem_localEigenspace_iff.mp hφ).ofLp_eq_zero_of_notMem (Set.notMem_empty i)

end DecouplingHelpers

section DecouplingTheorems

variable {ι L : Type*} [Fintype ι] [DecidableEq ι]

/-- **Local-to-global spectral decoupling**: under `IsWellSeparation A u Ebar S K_part Ω` with
`0 < Ebar`, `2 ≤ Wc`, and `0 < δ`, any local eigenvector `φ` of a symmetric Z-matrix `A` on `Ω ℓ`
with eigenvalue `μ ≤ Ebar - δ` satisfies
`‖φ - globalSpectralProj A (μ - δ) (μ + δ) φ‖ ^ 2 ≤
  (Wc ^ 2 / δ ^ 3) * maxEntryAbs A ^ 3 * exp (-(2 * S / sqrt Wc)) * ‖φ‖ ^ 2`. -/
theorem norm_sub_globalSpectralProj_sq_le {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) (hZ : A.IsZMatrix)
    {Wc : ℕ} (hWc : 2 ≤ Wc) (hConn : HasConnectivityAtMost A Wc) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    {Ebar : ℝ} (hEbar : 0 < Ebar) {S : ℝ} {K_part Ω : L → Set ι}
    (hSep : IsWellSeparation A u Ebar S K_part Ω) {δ : ℝ} (hδ : 0 < δ) {ℓ : L} {μ : ℝ}
    (hμ : μ ≤ Ebar - δ) {φ : EuclideanSpace ℝ ι} (hφ : IsLocalEigenvector A (Ω ℓ) μ φ) :
    ‖φ - globalSpectralProj A (μ - δ) (μ + δ) φ‖ ^ 2 ≤
      ((Wc : ℝ) ^ 2 / δ ^ 3) * maxEntryAbs A ^ 3 * exp (-(2 * S / sqrt (Wc : ℝ))) * ‖φ‖ ^ 2 := by
  have hspec := mul_norm_sub_globalSpectralProj_sq_le (μ := μ) hSymm hδ φ
  have hres_eq : ‖toEuclideanLin A φ - μ • φ‖ ^ 2 = ∑ _u : Unit, ∑ x ∈ outerBdryFinset A (Ω ℓ),
      (∑ y ∈ innerBdryFinset A (Ω ℓ), A x y * φ.ofLp y) ^ 2 := by
    rw [Finset.univ_unique, Finset.sum_singleton]
    exact norm_toEuclideanLin_sub_smul_sq_of_isLocalEigenvector hSymm hφ
  have hT_disj : Pairwise (Disjoint on fun _ : Unit ↦ outerBdryFinset A (Ω ℓ)) :=
    fun a b hne ↦ False.elim (hne (Subsingleton.elim a b))
  have hTS_disj : ∀ _ : Unit, Disjoint (outerBdryFinset A (Ω ℓ)) (innerBdryFinset A (Ω ℓ)) :=
    fun _ ↦ (disjoint_innerBdryFinset_outerBdryFinset A (Ω ℓ)).symm
  have hTu : ∀ _ : Unit, ∀ x ∈ outerBdryFinset A (Ω ℓ), 0 < (A *ᵥ u) x := fun _ _ hx ↦
    mulVec_pos_of_mem_fullBoundary hSymm hu hEbar hSep
      (mem_fullBoundary_iff.mpr (Or.inr (mem_outerBdryFinset_iff.mp hx)))
  have hSu : ∀ _ : Unit, ∀ y ∈ innerBdryFinset A (Ω ℓ), 0 < (A *ᵥ u) y := fun _ _ hy ↦
    mulVec_pos_of_mem_fullBoundary hSymm hu hEbar hSep
      (mem_fullBoundary_iff.mpr (Or.inl (mem_innerBdryFinset_iff.mp hy)))
  have hschur : ‖toEuclideanLin A φ - μ • φ‖ ^ 2 ≤
      maxEntryAbs A ^ 2 * ∑ y ∈ innerBdryFinset A (Ω ℓ), (φ.ofLp y) ^ 2 := by
    have hraw := sum_disjoint_offDiag_mul_sq_le hSymm hZ hu (maxEntryAbs_nonneg A)
      (fun i ↦ abs_apply_le_maxEntryAbs A i i) hT_disj hTS_disj hTu hSu φ.ofLp
    rw [← hres_eq] at hraw; simpa [Finset.univ_unique] using hraw
  have hφ_compl : IsLocalEigenvector A ((Ω ℓ)ᶜ)ᶜ μ φ := by rwa [compl_compl]
  have hBwell : ∀ k ∈ innerBdryFinset A (Ω ℓ), k ∉ wellSet A u Ebar := fun _ hk ↦
    (hSep.le_agmonSetDist_well_of_mem_fullBoundary hSymm
      (mem_fullBoundary_iff.mpr (Or.inl (mem_innerBdryFinset_iff.mp hk)))).2.2
  have hBdist : ∀ k ∈ innerBdryFinset A (Ω ℓ),
      ENNReal.ofReal S ≤ agmonSetDist A u Ebar k (wellSet A u Ebar \ (Ω ℓ)ᶜ) := fun _ hk ↦ by
    rw [hSep.wellSet_diff_compl_nbhd ℓ]
    exact (hSep.le_agmonSetDist_well_of_mem_fullBoundary hSymm
      (mem_fullBoundary_iff.mpr (Or.inl (mem_innerBdryFinset_iff.mp hk)))).1
  exact err_sq_le_of_schur_and_agmon_tail hSymm hZ hWc hConn hu hδ hμ hSep.pos.le
    (Ω ℓ)ᶜ hφ_compl (innerBdryFinset A (Ω ℓ)) hBwell hBdist (hspec.trans hschur)

private lemma norm_sub_localSpectralProj_sq_le_of_finite [Finite L] {A : Matrix ι ι ℝ}
    (hSymm : A.IsSymm) (hZ : A.IsZMatrix) {Wc : ℕ} (hWc : 2 ≤ Wc)
    (hConn : HasConnectivityAtMost A Wc) {u : ι → ℝ} (hu : ∀ i, 0 < u i) {Ebar : ℝ}
    (hEbar : 0 < Ebar) {S : ℝ} {K_part Ω : L → Set ι} (hSep : IsWellSeparation A u Ebar S K_part Ω)
    {δ : ℝ} (hδ : 0 < δ) {lam : ℝ} (hlam : lam ≤ Ebar - δ) {ψ : EuclideanSpace ℝ ι}
    (hψ : toEuclideanLin A ψ = lam • ψ) :
    ‖ψ - localSpectralProj A Ω (lam - δ) (lam + δ) ψ‖ ^ 2 ≤
      ((Wc : ℝ) ^ 2 / δ ^ 3) * maxEntryAbs A ^ 3 * exp (-(2 * S / sqrt (Wc : ℝ))) * ‖ψ‖ ^ 2 := by
  let instFinL : Fintype L := Fintype.ofFinite L
  let R : Set ι := (⋃ ℓ : L, Ω ℓ)ᶜ
  have hR_not_well : ∀ i ∈ R, i ∉ wellSet A u Ebar := fun i hi hwell ↦ by
    rw [← hSep.iUnion_wells, Set.mem_iUnion] at hwell
    obtain ⟨ℓ, hiK⟩ := hwell
    exact hi (Set.mem_iUnion.mpr ⟨ℓ, hSep.well_subset ℓ hiK⟩)
  have hspec :=
    mul_norm_sub_localSpectralProj_sq_le (lam := lam) hSymm hSep.pairwise_disjoint_nbhds hδ ψ
  have hR_bound :=
    mul_norm_restrictVec_sq_le_norm_restrictMatrix_sub_sq hSymm hZ hu hδ hlam hR_not_well ψ
  let M_opt : Option L → Set ι := fun o ↦ o.elim R Ω
  let T_opt : Option L → Finset ι := fun o ↦ innerBdryFinset A (M_opt o)
  let S_opt : Option L → Finset ι := fun o ↦ outerBdryFinset A (M_opt o)
  have hM_disj : Pairwise (Disjoint on M_opt) := by
    rintro (_ | ℓ₁) (_ | ℓ₂) hne
    · exact False.elim (hne rfl)
    · exact Set.disjoint_left.mpr fun x hxR hxΩ ↦ hxR (Set.mem_iUnion.mpr ⟨ℓ₂, hxΩ⟩)
    · exact Set.disjoint_left.mpr fun x hxΩ hxR ↦ hxR (Set.mem_iUnion.mpr ⟨ℓ₁, hxΩ⟩)
    · exact hSep.pairwise_disjoint_nbhds (fun h ↦ hne (congrArg some h))
  have hT_disj : Pairwise (Disjoint on T_opt) := fun o₁ o₂ hne ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Set.disjoint_left.mp (hM_disj hne)
        (innerBoundary_subset A _ (mem_innerBdryFinset_iff.mp hx₁))
        (innerBoundary_subset A _ (mem_innerBdryFinset_iff.mp hx₂))
  have hTS_disj : ∀ o : Option L, Disjoint (T_opt o) (S_opt o) :=
    fun o ↦ disjoint_innerBdryFinset_outerBdryFinset A (M_opt o)
  have hexists_fullBdry :
      ∀ (o : Option L) {z : ι}, z ∈ fullBoundary A (M_opt o) →
        ∃ ℓ : L, z ∈ fullBoundary A (Ω ℓ) := by
    rintro (_ | ℓ) z hz
    · rcases mem_fullBoundary_iff.mp hz with h_in | h_out
      · obtain ⟨hzR, j, hj_notR, hAzj⟩ := mem_innerBoundary_iff.mp h_in
        have hjU : j ∈ ⋃ ℓ : L, Ω ℓ := by by_contra hj_not; exact hj_notR hj_not
        obtain ⟨ℓ, hjΩ⟩ := Set.mem_iUnion.mp hjU
        have hz_notΩ : z ∉ Ω ℓ := fun hzΩ ↦ hzR (Set.mem_iUnion.mpr ⟨ℓ, hzΩ⟩)
        refine ⟨ℓ, mem_fullBoundary_iff.mpr (Or.inr (mem_outerBoundary_iff.mpr
          ⟨hz_notΩ, j, hjΩ, ?_⟩))⟩
        rwa [hSymm.apply z j]
      · obtain ⟨hz_notR, k, hkR, hAkz⟩ := mem_outerBoundary_iff.mp h_out
        have hzU : z ∈ ⋃ ℓ : L, Ω ℓ := by by_contra hz_not; exact hz_notR hz_not
        obtain ⟨ℓ, hzΩ⟩ := Set.mem_iUnion.mp hzU
        have hk_notΩ : k ∉ Ω ℓ := fun hkΩ ↦ hkR (Set.mem_iUnion.mpr ⟨ℓ, hkΩ⟩)
        refine ⟨ℓ, mem_fullBoundary_iff.mpr (Or.inl (mem_innerBoundary_iff.mpr
          ⟨hzΩ, k, hk_notΩ, ?_⟩))⟩
        rwa [hSymm.apply k z]
    · exact ⟨ℓ, hz⟩
  have hTu : ∀ o : Option L, ∀ x ∈ T_opt o, 0 < (A *ᵥ u) x := fun o _ hx ↦ by
    obtain ⟨_, hxB⟩ := hexists_fullBdry o
      (mem_fullBoundary_iff.mpr (Or.inl (mem_innerBdryFinset_iff.mp hx)))
    exact mulVec_pos_of_mem_fullBoundary hSymm hu hEbar hSep hxB
  have hSu : ∀ o : Option L, ∀ y ∈ S_opt o, 0 < (A *ᵥ u) y := fun o _ hy ↦ by
    obtain ⟨_, hyB⟩ := hexists_fullBdry o
      (mem_fullBoundary_iff.mpr (Or.inr (mem_outerBdryFinset_iff.mp hy)))
    exact mulVec_pos_of_mem_fullBoundary hSymm hu hEbar hSep hyB
  have hsum_res_eq :
      (∑ ℓ : L, ‖toEuclideanLin (restrictMatrix A (Ω ℓ)) (restrictVec (Ω ℓ) ψ) -
          lam • restrictVec (Ω ℓ) ψ‖ ^ 2) +
        ‖toEuclideanLin (restrictMatrix A R) (restrictVec R ψ) - lam • restrictVec R ψ‖ ^ 2 =
      ∑ o : Option L, ∑ x ∈ T_opt o, (∑ y ∈ S_opt o, A x y * ψ.ofLp y) ^ 2 := by
    rw [add_comm, Fintype.sum_option]
    congr 1
    · exact norm_restrictMatrix_sub_smul_sq_of_eigenvector hψ
    · exact Finset.sum_congr rfl fun _ _ ↦ norm_restrictMatrix_sub_smul_sq_of_eigenvector hψ
  have hschur := sum_disjoint_offDiag_mul_sq_le hSymm hZ hu (maxEntryAbs_nonneg A)
    (fun i ↦ abs_apply_le_maxEntryAbs A i i) hT_disj hTS_disj hTu hSu ψ.ofLp
  let B : Finset ι := Finset.univ.biUnion S_opt
  have hψ_loc : IsLocalEigenvector A (∅ : Set ι)ᶜ lam ψ := by
    rw [Set.compl_empty]; exact isLocalEigenvector_univ_iff.mpr hψ
  have hBwell : ∀ k ∈ B, k ∉ wellSet A u Ebar := fun _ hk ↦ by
    obtain ⟨o, -, hkS⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨_, hkB⟩ := hexists_fullBdry o
      (mem_fullBoundary_iff.mpr (Or.inr (mem_outerBdryFinset_iff.mp hkS)))
    exact (hSep.le_agmonSetDist_well_of_mem_fullBoundary hSymm hkB).2.2
  have hBdist : ∀ k ∈ B,
      ENNReal.ofReal S ≤ agmonSetDist A u Ebar k (wellSet A u Ebar \ ∅) := fun _ hk ↦ by
    rw [Set.sdiff_empty]
    obtain ⟨o, -, hkS⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨_, hkB⟩ := hexists_fullBdry o
      (mem_fullBoundary_iff.mpr (Or.inr (mem_outerBdryFinset_iff.mp hkS)))
    exact (hSep.le_agmonSetDist_well_of_mem_fullBoundary hSymm hkB).2.1
  have herr :
      δ ^ 2 * ‖ψ - localSpectralProj A Ω (lam - δ) (lam + δ) ψ‖ ^ 2 ≤
        maxEntryAbs A ^ 2 * ∑ y ∈ B, (ψ.ofLp y) ^ 2 :=
    (hspec.trans (add_le_add le_rfl hR_bound)).trans (by rw [hsum_res_eq]; exact hschur)
  exact err_sq_le_of_schur_and_agmon_tail hSymm hZ hWc hConn hu hδ hlam hSep.pos.le
    ∅ hψ_loc B hBwell hBdist herr

/-- **Global-to-local spectral decoupling**: under `IsWellSeparation A u Ebar S K_part Ω` with
`0 < Ebar`, `2 ≤ Wc`, and `0 < δ`, any global eigenvector `ψ` of a symmetric Z-matrix `A` with
eigenvalue `lam ≤ Ebar - δ` satisfies
`‖ψ - localSpectralProj A Ω (lam - δ) (lam + δ) ψ‖ ^ 2 ≤
  (Wc ^ 2 / δ ^ 3) * maxEntryAbs A ^ 3 * exp (-(2 * S / sqrt Wc)) * ‖ψ‖ ^ 2`. -/
theorem norm_sub_localSpectralProj_sq_le {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) (hZ : A.IsZMatrix)
    {Wc : ℕ} (hWc : 2 ≤ Wc) (hConn : HasConnectivityAtMost A Wc) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    {Ebar : ℝ} (hEbar : 0 < Ebar) {S : ℝ} {K_part Ω : L → Set ι}
    (hSep : IsWellSeparation A u Ebar S K_part Ω) {δ : ℝ} (hδ : 0 < δ) {lam : ℝ}
    (hlam : lam ≤ Ebar - δ) {ψ : EuclideanSpace ℝ ι} (hψ : toEuclideanLin A ψ = lam • ψ) :
    ‖ψ - localSpectralProj A Ω (lam - δ) (lam + δ) ψ‖ ^ 2 ≤
      ((Wc : ℝ) ^ 2 / δ ^ 3) * maxEntryAbs A ^ 3 * exp (-(2 * S / sqrt (Wc : ℝ))) * ‖ψ‖ ^ 2 := by
  classical
  let L' : Type _ := {ℓ : L // (Ω ℓ).Nonempty}
  let pick : L' → ι := fun p ↦ p.2.choose
  have hpick_inj : Function.Injective pick := by
    intro p₁ p₂ heq; by_contra hne
    have hm₁ : pick p₁ ∈ Ω p₁.1 := p₁.2.choose_spec
    have hm₂ : pick p₂ ∈ Ω p₂.1 := p₂.2.choose_spec
    rw [← heq] at hm₂
    exact Set.disjoint_left.mp (hSep.pairwise_disjoint_nbhds (Subtype.coe_ne_coe.mpr hne)) hm₁ hm₂
  have hFinL' : Finite L' := Finite.of_injective pick hpick_inj
  let K' : L' → Set ι := fun p ↦ K_part p.1
  let Ω' : L' → Set ι := fun p ↦ Ω p.1
  have hSep' : IsWellSeparation A u Ebar S K' Ω' := by
    rw [isWellSeparation_def]
    refine ⟨hSep.pos, fun p₁ p₂ hne ↦ hSep.pairwise_disjoint_wells (Subtype.coe_ne_coe.mpr hne),
      ?_, fun p ↦ hSep.well_subset p.1,
      fun p₁ p₂ hne ↦ hSep.pairwise_disjoint_nbhds (Subtype.coe_ne_coe.mpr hne),
      fun p ↦ hSep.le_sep_compl p.1, fun p ↦ hSep.le_sep_innerBoundary p.1⟩
    rw [← hSep.iUnion_wells]; ext x; simp only [Set.mem_iUnion, K']
    exact ⟨fun ⟨p, hx⟩ ↦ ⟨p.1, hx⟩, fun ⟨ℓ, hx⟩ ↦ ⟨⟨ℓ, ⟨x, hSep.well_subset ℓ hx⟩⟩, hx⟩⟩
  have hSub_eq : localEigenspaceSubmodule A Ω (lam - δ) (lam + δ) =
      localEigenspaceSubmodule A Ω' (lam - δ) (lam + δ) := by
    rw [localEigenspaceSubmodule_eq_iSup_sSup, localEigenspaceSubmodule_eq_iSup_sSup]
    refine le_antisymm (iSup_le fun ℓ ↦ ?_) (iSup_le fun p ↦ le_iSup_of_le p.1 le_rfl)
    rcases (Ω ℓ).eq_empty_or_nonempty with h_emp | h_ne
    · rw [h_emp]; refine le_trans (sSup_le ?_) bot_le
      rintro _ ⟨mu, -, rfl⟩; rw [localEigenspace_empty_eq_bot]
    · exact le_iSup_of_le (⟨ℓ, h_ne⟩ : L') le_rfl
  have hProj_eq :
      localSpectralProj A Ω (lam - δ) (lam + δ) = localSpectralProj A Ω' (lam - δ) (lam + δ) := by
    rw [localSpectralProj_def, localSpectralProj_def]; exact starProjection_congr hSub_eq
  rw [hProj_eq]
  exact norm_sub_localSpectralProj_sq_le_of_finite hSymm hZ hWc hConn hu hEbar hSep' hδ hlam hψ

end DecouplingTheorems

/-! ### 2. Cumulative eigenvalue counting comparison -/

section EigenvalueCounting

/-- **Two-sided cumulative eigenvalue counting comparison**: under
`IsWellSeparation A u Ebar S K_part Ω` with `0 < Ebar`, `2 ≤ Wc`, `0 < δ`, `mu ≤ Ebar`, and
`(Wc ^ 2 / δ ^ 3) * maxEntryAbs A ^ 3 * Nbar < exp (2 * S / sqrt Wc)`, both
`min Nbar (localEigenvalueCount hSymm Ω (mu - δ)) ≤ globalEigenvalueCount hSymm mu` and
`min Nbar (globalEigenvalueCount hSymm (mu - δ)) ≤ localEigenvalueCount hSymm Ω mu` hold. -/
theorem min_eigenvalueCount_le_and_le {ι L : Type*} [Fintype ι] [DecidableEq ι] [Fintype L]
    {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) (hZ : A.IsZMatrix) {Wc : ℕ} (hWc : 2 ≤ Wc)
    (hConn : HasConnectivityAtMost A Wc) {u : ι → ℝ} (hu : ∀ i, 0 < u i) {Ebar : ℝ}
    (hEbar : 0 < Ebar) {S : ℝ} {K_part Ω : L → Set ι} (hSep : IsWellSeparation A u Ebar S K_part Ω)
    {δ : ℝ} (hδ : 0 < δ) {mu : ℝ} (hmu : mu ≤ Ebar) {Nbar : ℕ}
    (hNbar : ((Wc : ℝ) ^ 2 / δ ^ 3) * maxEntryAbs A ^ 3 * (Nbar : ℝ) <
      exp (2 * S / sqrt (Wc : ℝ))) :
    min Nbar (localEigenvalueCount hSymm Ω (mu - δ)) ≤ globalEigenvalueCount hSymm mu ∧
      min Nbar (globalEigenvalueCount hSymm (mu - δ)) ≤ localEigenvalueCount hSymm Ω mu := by
  let C : ℝ := ((Wc : ℝ) ^ 2 / δ ^ 3) * maxEntryAbs A ^ 3 * exp (-(2 * S / sqrt (Wc : ℝ)))
  have hC_nonneg : 0 ≤ C := mul_nonneg
    (mul_nonneg (div_nonneg (sq_nonneg _) (pow_pos hδ 3).le) (pow_nonneg (maxEntryAbs_nonneg A) 3))
    (exp_pos _).le
  have hNbar_lt : (Nbar : ℝ) * C < 1 := by
    have hmul := mul_lt_mul_of_pos_right hNbar (exp_pos (-(2 * S / sqrt (Wc : ℝ))))
    rw [← exp_add, add_neg_cancel, exp_zero] at hmul
    simpa only [C, mul_comm (Nbar : ℝ), mul_assoc] using hmul
  exact ⟨min_localEigenvalueCount_le_globalEigenvalueCount_of_bound hSymm
      hSep.pairwise_disjoint_nbhds hC_nonneg hNbar_lt fun _ ν hν _ hφ ↦
        norm_sub_globalSpectralProj_sq_le hSymm hZ hWc hConn hu hEbar hSep hδ (by linarith) hφ,
    min_globalEigenvalueCount_le_localEigenvalueCount_of_bound hSymm
      hSep.pairwise_disjoint_nbhds hC_nonneg hNbar_lt fun lam hlam _ hψ ↦
        norm_sub_localSpectralProj_sq_le hSymm hZ hWc hConn hu hEbar hSep hδ (by linarith) hψ⟩

end EigenvalueCounting

/-! ### 3. Localization landscape specializations for symmetric nonsingular M-matrices -/

section LandscapeDecoupling

variable {ι L : Type*} [Fintype ι] [DecidableEq ι]

/-- **Landscape local-to-global spectral decoupling**: specialization of
`norm_sub_globalSpectralProj_sq_le` to a symmetric nonsingular M-matrix `A` with
`u = landscape A`. -/
theorem norm_sub_globalSpectralProj_landscape_sq_le {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hM : A.IsNonsingularMMatrix) {Wc : ℕ} (hWc : 2 ≤ Wc) (hConn : HasConnectivityAtMost A Wc)
    {Ebar : ℝ} (hEbar : 0 < Ebar) {S : ℝ} {K_part Ω : L → Set ι}
    (hSep : IsWellSeparation A (landscape A) Ebar S K_part Ω) {δ : ℝ} (hδ : 0 < δ) {ℓ : L}
    {μ : ℝ} (hμ : μ ≤ Ebar - δ) {φ : EuclideanSpace ℝ ι} (hφ : IsLocalEigenvector A (Ω ℓ) μ φ) :
    ‖φ - globalSpectralProj A (μ - δ) (μ + δ) φ‖ ^ 2 ≤
      ((Wc : ℝ) ^ 2 / δ ^ 3) * maxEntryAbs A ^ 3 * exp (-(2 * S / sqrt (Wc : ℝ))) * ‖φ‖ ^ 2 :=
  norm_sub_globalSpectralProj_sq_le hSymm
    (isStieltjes_of_isNonsingularMMatrix hM hSymm).isZMatrix hWc hConn
    (landscape_pos hSymm hM) hEbar hSep hδ hμ hφ

/-- **Landscape global-to-local spectral decoupling**: specialization of
`norm_sub_localSpectralProj_sq_le` to a symmetric nonsingular M-matrix `A` with
`u = landscape A`. -/
theorem norm_sub_localSpectralProj_landscape_sq_le {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hM : A.IsNonsingularMMatrix) {Wc : ℕ} (hWc : 2 ≤ Wc) (hConn : HasConnectivityAtMost A Wc)
    {Ebar : ℝ} (hEbar : 0 < Ebar) {S : ℝ} {K_part Ω : L → Set ι}
    (hSep : IsWellSeparation A (landscape A) Ebar S K_part Ω) {δ : ℝ} (hδ : 0 < δ) {lam : ℝ}
    (hlam : lam ≤ Ebar - δ) {ψ : EuclideanSpace ℝ ι} (hψ : toEuclideanLin A ψ = lam • ψ) :
    ‖ψ - localSpectralProj A Ω (lam - δ) (lam + δ) ψ‖ ^ 2 ≤
      ((Wc : ℝ) ^ 2 / δ ^ 3) * maxEntryAbs A ^ 3 * exp (-(2 * S / sqrt (Wc : ℝ))) * ‖ψ‖ ^ 2 :=
  norm_sub_localSpectralProj_sq_le hSymm
    (isStieltjes_of_isNonsingularMMatrix hM hSymm).isZMatrix hWc hConn
    (landscape_pos hSymm hM) hEbar hSep hδ hlam hψ

/-- **Landscape cumulative eigenvalue counting comparison**: specialization of
`min_eigenvalueCount_le_and_le` to a symmetric nonsingular M-matrix `A` with
`u = landscape A`. -/
theorem min_eigenvalueCount_landscape_le_and_le [Fintype L] {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hM : A.IsNonsingularMMatrix) {Wc : ℕ} (hWc : 2 ≤ Wc) (hConn : HasConnectivityAtMost A Wc)
    {Ebar : ℝ} (hEbar : 0 < Ebar) {S : ℝ} {K_part Ω : L → Set ι}
    (hSep : IsWellSeparation A (landscape A) Ebar S K_part Ω) {δ : ℝ} (hδ : 0 < δ) {mu : ℝ}
    (hmu : mu ≤ Ebar) {Nbar : ℕ}
    (hNbar : ((Wc : ℝ) ^ 2 / δ ^ 3) * maxEntryAbs A ^ 3 * (Nbar : ℝ) <
      exp (2 * S / sqrt (Wc : ℝ))) :
    min Nbar (localEigenvalueCount hSymm Ω (mu - δ)) ≤ globalEigenvalueCount hSymm mu ∧
      min Nbar (globalEigenvalueCount hSymm (mu - δ)) ≤ localEigenvalueCount hSymm Ω mu :=
  min_eigenvalueCount_le_and_le hSymm
    (isStieltjes_of_isNonsingularMMatrix hM hSymm).isZMatrix hWc hConn
    (landscape_pos hSymm hM) hEbar hSep hδ hmu hNbar

end LandscapeDecoupling

/-! ### 4. Concrete double-well discrete Schrödinger M-matrix witness -/

section DoubleWellWitness

private lemma exists_eigenvalue_le_of_diag_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB : B.IsHermitian) (i₀ : κ) {c : ℝ} (hc : B i₀ i₀ ≤ c) :
    ∃ j : κ, hB.eigenvalues j ≤ c := by
  let b := hB.eigenvectorBasis
  let e : EuclideanSpace ℝ κ := EuclideanSpace.single i₀ (1 : ℝ)
  let coeff : κ → ℝ := fun j ↦ ⟪b j, e⟫_ℝ
  have hrepr : e = ∑ j : κ, coeff j • b j := (b.sum_repr' e).symm
  have hb_eig : ∀ j : κ, toEuclideanLin B (b j) = hB.eigenvalues j • b j := fun j ↦ by
    ext i; exact congrFun (hB.mulVec_eigenvectorBasis j) i
  have he_norm : ∑ j : κ, (coeff j) ^ 2 = 1 := by
    have hsq2 : ‖e‖ ^ 2 = ∑ j : κ, (coeff j) ^ 2 := by
      conv_lhs => rw [hrepr]
      rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [sq]
    simpa [e] using hsq2.symm
  have he_quad : ∑ j : κ, hB.eigenvalues j * (coeff j) ^ 2 = B i₀ i₀ := by
    have hlin : toEuclideanLin B e = ∑ j : κ, (hB.eigenvalues j * coeff j) • b j := by
      conv_lhs => rw [hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hb_eig j, smul_smul, mul_comm]
    have h1 : ⟪toEuclideanLin B e, e⟫_ℝ = ∑ j : κ, hB.eigenvalues j * (coeff j) ^ 2 := by
      rw [hlin]
      conv_lhs => rhs; rw [hrepr]
      rw [b.orthonormal.inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [conj_trivial]; ring
    have h2 : ⟪toEuclideanLin B e, e⟫_ℝ = B i₀ i₀ := by
      simp [e, EuclideanSpace.inner_single_right, ofLp_toLpLin, toLin'_apply, mulVec_single]
    exact h1.symm.trans h2
  by_contra hall; push Not at hall
  obtain ⟨j₀, hj₀_ne⟩ : ∃ j : κ, (coeff j) ^ 2 ≠ 0 := by
    by_contra hzero; push Not at hzero
    have h0 : ∑ j : κ, (coeff j) ^ 2 = 0 := Finset.sum_eq_zero fun j _ ↦ hzero j
    linarith
  have hj₀_pos : 0 < (coeff j₀) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hj₀_ne)
  have hsum_gt : c < ∑ j : κ, hB.eigenvalues j * (coeff j) ^ 2 := by
    calc
      c = c * ∑ j : κ, (coeff j) ^ 2 := by rw [he_norm, mul_one]
      _ = ∑ j : κ, c * (coeff j) ^ 2 := Finset.mul_sum _ _ _
      _ < ∑ j : κ, hB.eigenvalues j * (coeff j) ^ 2 :=
          Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_right (hall j).le (sq_nonneg _))
            ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_right (hall j₀) hj₀_pos⟩
  linarith

private lemma exists_unit_isLocalEigenvector_and_card_ge_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) (M : Set ι) [Fintype ↥M]
    {x₀ : ι} (hx₀ : x₀ ∈ M) {c : ℝ} (hc : A x₀ x₀ ≤ c) :
    (∃ (μ : ℝ) (φ : EuclideanSpace ℝ ι), ‖φ‖ = 1 ∧ μ ≤ c ∧ IsLocalEigenvector A M μ φ) ∧
      1 ≤ (by
        classical
        exact (Finset.univ.filter fun j : ↥M ↦
          (isHermitian_iff_isSymm.mpr
            (hSymm.submatrix (Subtype.val : ↥M → ι))).eigenvalues j ≤ c).card) := by
  classical
  let hSub : (A.submatrix (Subtype.val : ↥M → ι) Subtype.val).IsHermitian :=
    isHermitian_iff_isSymm.mpr (hSymm.submatrix Subtype.val)
  obtain ⟨j, hj⟩ := exists_eigenvalue_le_of_diag_le hSub ⟨x₀, hx₀⟩ hc
  let v : EuclideanSpace ℝ ↥M := hSub.eigenvectorBasis j
  let φ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ if hi : i ∈ M then v.ofLp ⟨i, hi⟩ else 0
  have hφ_rest : restrictVec M φ = φ := by
    ext i; by_cases hi : i ∈ M
    · exact restrictVec_ofLp_of_mem φ hi
    · simp [φ, hi]
  have hmem : ∀ i : ι, i ∈ Finset.univ.filter (· ∈ M) ↔ i ∈ M :=
    fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have hφ_norm : ‖φ‖ = 1 := by
    have hv_sq : ‖v‖ ^ 2 = 1 := by rw [hSub.eigenvectorBasis.orthonormal.1 j, one_pow]
    have hφ_sq : ‖φ‖ ^ 2 = 1 := by
      rw [← hφ_rest, norm_restrictVec_sq, ← hv_sq, EuclideanSpace.real_norm_sq_eq,
        Finset.sum_subtype _ hmem (fun i ↦ (φ.ofLp i) ^ 2)]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [φ, x.2]
    exact (sq_eq_one_iff.mp hφ_sq).resolve_right (by linarith [norm_nonneg φ])
  have hφ_loc : IsLocalEigenvector A M (hSub.eigenvalues j) φ := by
    rw [isLocalEigenvector_iff]
    refine ⟨hφ_rest, ?_⟩
    rw [toEuclideanLin_restrictMatrix_of_restrictVec_eq A M hφ_rest]
    ext i
    by_cases hi : i ∈ M
    · rw [restrictVec_ofLp_of_mem _ hi]
      simp only [ofLp_toLpLin, toLin'_apply, mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ M)]
      have hzero : ∑ k ∈ Finset.univ.filter (· ∉ M), A i k * φ.ofLp k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [φ, (Finset.mem_filter.mp hk).2]
      change (∑ k ∈ Finset.univ.filter (· ∈ M), _) + (∑ k ∈ Finset.univ.filter (· ∉ M), _) = _
      have hsub := @Finset.sum_subtype ι ℝ _ (· ∈ M) ‹Fintype ↥M›
        (Finset.univ.filter (· ∈ M)) hmem (fun k ↦ A i k * φ.ofLp k)
      rw [hzero, add_zero, hsub]
      have hcongr : ∑ x : ↥M, A i x.1 * φ.ofLp x.1 = ∑ x : ↥M, A i x.1 * v.ofLp x :=
        Finset.sum_congr rfl fun x _ ↦ by simp [φ, x.2]
      rw [hcongr]
      simpa [mulVec, dotProduct, φ, hi, v] using congrFun (hSub.mulVec_eigenvectorBasis j) ⟨i, hi⟩
    · simp [φ, hi]
  exact ⟨⟨hSub.eigenvalues j, φ, hφ_norm, hj, hφ_loc⟩,
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩⟩

private noncomputable def doubleWellHop : ℝ := 1 / 10 ^ 8

private noncomputable def doubleWellProfile : Fin 6 → ℝ := ![1, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1]

private noncomputable def doubleWellDiag : Fin 6 → ℝ :=
  ![1 + doubleWellHop / 4, 4 + 5 * doubleWellHop, 4 + 2 * doubleWellHop,
    4 + 2 * doubleWellHop, 4 + 5 * doubleWellHop, 1 + doubleWellHop / 4]

private noncomputable def doubleWellMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ if i = j then doubleWellDiag i
    else if |(i : ℤ) - (j : ℤ)| = 1 then -doubleWellHop else 0

private lemma doubleWellHop_pos : 0 < doubleWellHop := by norm_num [doubleWellHop]

private lemma doubleWell_offDiag_ne_zero_iff {i j : Fin 6} (hij : i ≠ j) :
    doubleWellMatrix i j ≠ 0 ↔ |(i : ℤ) - (j : ℤ)| = 1 := by
  simp only [doubleWellMatrix, of_apply, hij, ↓reduceIte]
  by_cases h : |(i : ℤ) - (j : ℤ)| = 1 <;> simp [h, doubleWellHop_pos.ne']

private lemma doubleWellMatrix_isSymm : doubleWellMatrix.IsSymm := by
  ext i j; simp only [transpose_apply, doubleWellMatrix, of_apply]
  by_cases hij : j = i
  · subst hij; rfl
  · simp only [hij, Ne.symm hij, ↓reduceIte, abs_sub_comm]

private lemma doubleWellMatrix_isZMatrix : doubleWellMatrix.IsZMatrix := by
  refine isZMatrix_iff.mpr fun i j hij ↦ ?_
  simp only [doubleWellMatrix, of_apply, hij, ↓reduceIte]; split_ifs <;> norm_num [doubleWellHop]

private lemma doubleWellMatrix_mulVec_profile :
    doubleWellMatrix *ᵥ doubleWellProfile = fun _ ↦ 1 := by
  ext i; rw [mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases i <;> norm_num [doubleWellMatrix, doubleWellDiag, doubleWellProfile, doubleWellHop]

private lemma doubleWellMatrix_isBlockIrreducible : doubleWellMatrix.IsBlockIrreducible := by
  rw [isBlockIrreducible_iff]; refine ⟨inferInstance, ?_⟩
  rw [isBlockReducible_iff]; rintro ⟨s, ⟨x₀, hx₀⟩, hs_ne, hzero⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Fin 6, y₀ ∉ s := by
    by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
  have hadj : ∀ (a b : Fin 6), a ≠ b → |(a : ℤ) - (b : ℤ)| = 1 → (a ∈ s ↔ b ∈ s) := by
    intro a b hab_ne hab
    have hAab : doubleWellMatrix a b ≠ 0 := (doubleWell_offDiag_ne_zero_iff hab_ne).mpr hab
    have hAba : doubleWellMatrix b a ≠ 0 := by rw [doubleWellMatrix_isSymm.apply a b]; exact hAab
    exact ⟨fun ha ↦ by by_contra hb; exact hAba (hzero b hb a ha),
      fun hb ↦ by by_contra ha; exact hAab (hzero a ha b hb)⟩
  have h01 := hadj 0 1 (by decide) (by decide); have h12 := hadj 1 2 (by decide) (by decide)
  have h23 := hadj 2 3 (by decide) (by decide); have h34 := hadj 3 4 (by decide) (by decide)
  have h45 := hadj 4 5 (by decide) (by decide)
  exact (by fin_cases y₀ <;> tauto : (0 : Fin 6) ∉ s) (by fin_cases x₀ <;> tauto)

private lemma doubleWellMatrix_isNonsingularMMatrix_and_landscape :
    doubleWellMatrix.IsNonsingularMMatrix ∧ landscape doubleWellMatrix = doubleWellProfile := by
  have hu_pos : ∀ i : Fin 6, 0 < doubleWellProfile i := fun i ↦ by
    fin_cases i <;> norm_num [doubleWellProfile]
  have hPos : doubleWellMatrix.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr doubleWellMatrix_isSymm, fun x hx ↦ ?_⟩
    let χ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 x
    have hquad : ⟪toEuclideanLin doubleWellMatrix χ, χ⟫_ℝ = star x ⬝ᵥ doubleWellMatrix *ᵥ x := by
      rw [PiLp.inner_apply]
      simp only [ofLp_toLpLin, toLin'_apply, RCLike.inner_apply, conj_trivial, star_trivial,
        dotProduct, χ]
    have hlow := sum_mulVec_div_mul_sq_le_inner doubleWellMatrix_isSymm doubleWellMatrix_isZMatrix
      hu_pos χ
    rw [doubleWellMatrix_mulVec_profile, hquad] at hlow
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 6, x i ≠ 0 := Function.ne_iff.mp hx
    have hsq_pos : 0 < ∑ i : Fin 6, (x i) ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ i₀))
    have hge_one : ∀ i : Fin 6, 1 ≤ (1 : ℝ) / doubleWellProfile i := fun i ↦ by
      fin_cases i <;> norm_num [doubleWellProfile]
    have hsum_le :
        ∑ i : Fin 6, (x i) ^ 2 ≤ ∑ i : Fin 6, ((1 : ℝ) / doubleWellProfile i) * (χ.ofLp i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        simpa [χ] using mul_le_mul_of_nonneg_right (hge_one i) (sq_nonneg (x i))
    exact hsq_pos.trans_le (hsum_le.trans hlow)
  have hSt := isStieltjes_iff_posDef.mpr ⟨doubleWellMatrix_isZMatrix, hPos⟩
  have hdet : IsUnit doubleWellMatrix.det := (isUnit_iff_isUnit_det _).mp hSt.isUnit
  refine ⟨(isStieltjes_iff_isSymm_and_isNonsingularMMatrix.mp hSt).2, ?_⟩
  rw [landscape_def, ← doubleWellMatrix_mulVec_profile, mulVec_mulVec,
    nonsing_inv_mul _ hdet, one_mulVec]

private lemma doubleWellMatrix_hasConnectivityAtMost_two :
    HasConnectivityAtMost doubleWellMatrix 2 := by
  rw [hasConnectivityAtMost_iff_of_isSymm doubleWellMatrix_isSymm]; intro i
  let nbrs : Fin 6 → Finset (Fin 6) := ![{1}, {0, 2}, {1, 3}, {2, 4}, {3, 5}, {4}]
  have hsub : {j : Fin 6 | j ≠ i ∧ doubleWellMatrix i j ≠ 0} ⊆ (nbrs i : Set (Fin 6)) := by
    intro j ⟨hne, hA⟩
    have habs : |(i : ℤ) - (j : ℤ)| = 1 := (doubleWell_offDiag_ne_zero_iff hne.symm).mp hA
    fin_cases i <;> fin_cases j <;> simp_all [nbrs]
  have hcard : (nbrs i).card ≤ 2 := by fin_cases i <;> decide
  exact (Set.ncard_le_ncard hsub (nbrs i).finite_toSet).trans
    (by rw [Set.ncard_coe_finset]; exact hcard)

private lemma doubleWellMatrix_maxEntryAbs_le_five : maxEntryAbs doubleWellMatrix ≤ 5 := by
  rw [maxEntryAbs_le_iff]; refine ⟨by norm_num, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [doubleWellMatrix, doubleWellDiag, doubleWellHop]

private lemma cut_agmonDist_ge {C : Set (Fin 6)} {w : ℝ≥0∞}
    (hedge : ∀ i j : Fin 6, doubleWellMatrix i j ≠ 0 → ¬ (i ∈ C ↔ j ∈ C) →
      w ≤ agmonEdgeWeight doubleWellMatrix doubleWellProfile 2 i j)
    {x y : Fin 6} (hx : x ∉ C) (hy : y ∈ C) :
    w ≤ agmonDist doubleWellMatrix doubleWellProfile 2 x y := by
  classical
  let d : Fin 6 → Fin 6 → ℝ≥0∞ := fun a b ↦ if (a ∈ C ↔ b ∈ C) then 0 else w
  have hle := le_agmonDist_of_edge_le (A := doubleWellMatrix) (u := doubleWellProfile) (E := 2)
    (d := d) (fun i ↦ by simp [d])
    (fun i j k ↦ by
      by_cases hik : i ∈ C ↔ k ∈ C
      · simp [d, hik]
      · by_cases hij : i ∈ C ↔ j ∈ C
        · simp [d, hij, show ¬ (j ∈ C ↔ k ∈ C) from fun h ↦ hik (hij.trans h)]
        · simp only [d, hik, hij, ↓reduceIte]; exact le_self_add)
    (fun i j hij ↦ by
      by_cases hiff : i ∈ C ↔ j ∈ C
      · simp [d, hiff]
      · simp only [d, hiff, ↓reduceIte]; exact hedge i j hij hiff) x y
  simpa [d, show ¬ (x ∈ C ↔ y ∈ C) from fun h ↦ hx (h.mpr hy)] using hle

private lemma pairwise_bool_of_symm {P : Bool → Bool → Prop} (hsym : ∀ a b, P a b → P b a)
    (h : P false true) : Pairwise P := by
  rintro (_ | _) (_ | _) hne
  · exact False.elim (hne rfl)
  · exact h
  · exact hsym false true h
  · exact False.elim (hne rfl)

private lemma doubleWell_isWellSeparation :
    IsWellSeparation doubleWellMatrix doubleWellProfile 2 (log (1 + sqrt (2 / doubleWellHop)))
      (fun b : Bool ↦ if b then {5} else {0}) (fun b ↦ if b then {3, 4, 5} else {0, 1, 2}) := by
  let S : ℝ := log (1 + sqrt (2 / doubleWellHop))
  let K_part : Bool → Set (Fin 6) := fun b ↦ if b then {5} else {0}
  let Ω : Bool → Set (Fin 6) := fun b ↦ if b then {3, 4, 5} else {0, 1, 2}
  have hS_pos : 0 < S :=
    log_pos (by linarith [sqrt_pos.mpr (div_pos zero_lt_two doubleWellHop_pos)])
  have hv_bar : ∀ i : Fin 6, 1 ≤ i.1 → i.1 ≤ 4 →
      shiftedPotential doubleWellMatrix doubleWellProfile 2 i = 2 := fun i hlo hhi ↦ by
    rw [shiftedPotential_apply, effectivePotential_apply, doubleWellMatrix_mulVec_profile]
    fin_cases i <;> simp_all [doubleWellProfile] <;> norm_num
  have hwell_eq : wellSet doubleWellMatrix doubleWellProfile 2 = {0, 5} := by
    ext i; rw [mem_wellSet_iff, effectivePotential_apply, doubleWellMatrix_mulVec_profile]
    fin_cases i <;> norm_num [doubleWellProfile]
  have hedge_S : ∀ {i j : Fin 6}, 1 ≤ i.1 → i.1 ≤ 4 → 1 ≤ j.1 → j.1 ≤ 4 →
      |(i : ℤ) - (j : ℤ)| = 1 →
      agmonEdgeWeight doubleWellMatrix doubleWellProfile 2 i j = ENNReal.ofReal S := by
    intro i j hi1 hi4 hj1 hj4 habs
    have hij_ne : i ≠ j := fun h ↦ by subst h; norm_num at habs
    have hAij : |doubleWellMatrix i j| = doubleWellHop := by
      simp [doubleWellMatrix, hij_ne, habs, abs_of_pos doubleWellHop_pos]
    rw [agmonEdgeWeight_def, hv_bar i hi1 hi4, hv_bar j hj1 hj4, hAij,
      show sqrt ((2 : ℝ) * 2) = 2 by rw [← sq, sqrt_sq zero_le_two]]
  have hdist_false : ENNReal.ofReal S ≤ agmonDist doubleWellMatrix doubleWellProfile 2 2 0 := by
    refine cut_agmonDist_ge (C := {x : Fin 6 | x.1 ≤ 1}) ?_ (by decide) (by decide)
    intro i j hij hcut
    have habs := (doubleWell_offDiag_ne_zero_iff (fun h ↦ hcut (by subst h; rfl))).mp hij
    have hstep := eq_or_eq_neg_of_abs_eq habs; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hcut
    exact (hedge_S (by omega) (by omega) (by omega) (by omega) habs).ge
  have hdist_true : ENNReal.ofReal S ≤ agmonDist doubleWellMatrix doubleWellProfile 2 3 5 := by
    refine cut_agmonDist_ge (C := {x : Fin 6 | 4 ≤ x.1}) ?_ (by decide) (by decide)
    intro i j hij hcut
    have habs := (doubleWell_offDiag_ne_zero_iff (fun h ↦ hcut (by subst h; rfl))).mp hij
    have hstep := eq_or_eq_neg_of_abs_eq habs; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hcut
    exact (hedge_S (by omega) (by omega) (by omega) (by omega) habs).ge
  have hΩ_false : Ω false = {x : Fin 6 | x.1 ≤ 2} := by ext x; fin_cases x <;> simp [Ω]
  have hΩ_true : Ω true = {x : Fin 6 | 3 ≤ x.1} := by ext x; fin_cases x <;> simp [Ω]
  have hK_sub_Ω : ∀ b, K_part b ⊆ Ω b := fun b ↦ by cases b <;> simp [K_part, hΩ_false, hΩ_true]
  have hSep_in : ∀ b : Bool, ENNReal.ofReal S ≤ agmonSetSep doubleWellMatrix doubleWellProfile 2
      (innerBoundary doubleWellMatrix (Ω b)) (K_part b) := fun b ↦ by
    refine le_agmonSetSep_iff.mpr fun x hx ↦ le_agmonSetDist_iff.mpr fun y hy ↦ ?_
    obtain ⟨hxΩ, j, hjΩ, hAxj⟩ := mem_innerBoundary_iff.mp hx
    have habs := (doubleWell_offDiag_ne_zero_iff (fun h : x = j ↦ hjΩ (h ▸ hxΩ))).mp hAxj
    have hstep := eq_or_eq_neg_of_abs_eq habs
    cases b
    · have hy0 : y = 0 := by simpa [K_part] using hy
      rw [hΩ_false, Set.mem_ofPred_eq] at hxΩ hjΩ
      have hx2 : x = 2 := Fin.ext (by omega)
      subst hx2 hy0; exact hdist_false
    · have hy5 : y = 5 := by simpa [K_part] using hy
      rw [hΩ_true, Set.mem_ofPred_eq] at hxΩ hjΩ
      have hx3 : x = 3 := Fin.ext (by omega)
      subst hx3 hy5; exact hdist_true
  rw [isWellSeparation_def]
  refine ⟨hS_pos, ?_, ?_, hK_sub_Ω, ?_,
    fun b ↦ agmonSetSep_compl_ge_of_innerBoundary_ge doubleWellMatrix_isSymm doubleWellProfile 2
      (hK_sub_Ω b) (hSep_in b), hSep_in⟩
  · refine pairwise_bool_of_symm (fun _ _ h ↦ h.symm) (Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_)
    have h1 : x = 0 := by simpa [K_part] using hx₁
    have h2 : x = 5 := by simpa [K_part] using hx₂
    exact absurd (h1.symm.trans h2) (by decide)
  · rw [hwell_eq]; ext x; simp only [Set.mem_iUnion, Bool.exists_bool]
    change (x ∈ ({0} : Set (Fin 6)) ∨ x ∈ ({5} : Set (Fin 6))) ↔ x ∈ ({0, 5} : Set (Fin 6)); simp
  · refine pairwise_bool_of_symm (fun _ _ h ↦ h.symm) (Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_)
    change x ∈ Ω false at hx₁; change x ∈ Ω true at hx₂
    rw [hΩ_false, Set.mem_ofPred_eq] at hx₁; rw [hΩ_true, Set.mem_ofPred_eq] at hx₂; omega

/-- **Joint intended-domain non-vacuity witness**: there exists an explicit connected
(`Matrix.IsBlockIrreducible`) `6 × 6` tridiagonal discrete Schrödinger symmetric nonsingular
M-matrix `A` of connectivity `2` whose localization landscape `landscape A` induces two nonempty
disjoint potential wells `K_part false = {0}` and `K_part true = {5}` inside `Ω false = {0, 1, 2}`
and `Ω true = {3, 4, 5}` separated by Agmon distance `S > 0`, simultaneously realizing:
1. landscape and global Agmon exponential localization for a low-lying unit global eigenvector,
2. two-well Agmon separation `IsWellSeparation A (landscape A) 2 S K_part Ω`,
3. local-to-global and global-to-local spectral decoupling for unit local eigenvectors in both
   wells and a unit global eigenvector below the barrier `2 - 1 / 2`, and
4. cumulative eigenvalue counting comparison with `Nbar = 2` and at least `2` local and `2` global
   eigenvalues below the barrier. -/
theorem exists_doubleWell_schrodinger_decoupling_witness :
    ∃ (A : Matrix (Fin 6) (Fin 6) ℝ) (S : ℝ) (K_part Ω : Bool → Set (Fin 6)) (hSymm : A.IsSymm),
      A.IsBlockIrreducible ∧ A.IsNonsingularMMatrix ∧ HasConnectivityAtMost A 2 ∧
      K_part false = {0} ∧ K_part true = {5} ∧ Ω false = {0, 1, 2} ∧ Ω true = {3, 4, 5} ∧
      IsWellSeparation A (landscape A) 2 S K_part Ω ∧
      (∀ b : Bool, ∃ (μ : ℝ) (φ : EuclideanSpace ℝ (Fin 6)),
        ‖φ‖ = 1 ∧ μ ≤ 2 - 1 / 2 ∧ IsLocalEigenvector A (Ω b) μ φ ∧
        ‖φ - globalSpectralProj A (μ - 1 / 2) (μ + 1 / 2) φ‖ ^ 2 ≤
          ((2 : ℝ) ^ 2 / (1 / 2 : ℝ) ^ 3) * maxEntryAbs A ^ 3 *
            exp (-(2 * S / sqrt (2 : ℝ))) * ‖φ‖ ^ 2) ∧
      (∃ (lam : ℝ) (ψ : EuclideanSpace ℝ (Fin 6)),
        ‖ψ‖ = 1 ∧ lam ≤ 2 - 1 / 2 ∧ toEuclideanLin A ψ = lam • ψ ∧
        (∑ k : Fin 6, ENNReal.ofReal ((ψ.ofLp k) ^ 2) * agmonExp (2 / sqrt (2 : ℝ))
            (agmonSetDist A (landscape A) lam k (wellSet A (landscape A) lam)) *
          ENNReal.ofReal (max ((landscape A k)⁻¹ - lam) 0) ≤
          ENNReal.ofReal ((2 : ℝ) * maxEntryAbs A)) ∧
        (∑ k : Fin 6, ENNReal.ofReal ((ψ.ofLp k) ^ 2) * agmonExp (2 / sqrt (2 : ℝ))
            (agmonSetDist A (landscape A) lam k (wellSet A (landscape A) lam)) *
          ENNReal.ofReal (shiftedPotential A (landscape A) lam k) ≤
          ENNReal.ofReal ((2 : ℝ) * maxEntryAbs A)) ∧
        ‖ψ - localSpectralProj A Ω (lam - 1 / 2) (lam + 1 / 2) ψ‖ ^ 2 ≤
          ((2 : ℝ) ^ 2 / (1 / 2 : ℝ) ^ 3) * maxEntryAbs A ^ 3 *
            exp (-(2 * S / sqrt (2 : ℝ))) * ‖ψ‖ ^ 2) ∧
      ((2 : ℝ) ^ 2 / (1 / 2 : ℝ) ^ 3) * maxEntryAbs A ^ 3 * (2 : ℝ) <
        exp (2 * S / sqrt (2 : ℝ)) ∧
      2 ≤ localEigenvalueCount hSymm Ω (2 - 1 / 2) ∧ 2 ≤ globalEigenvalueCount hSymm 2 ∧
      min 2 (localEigenvalueCount hSymm Ω (2 - 1 / 2)) ≤ globalEigenvalueCount hSymm 2 ∧
      min 2 (globalEigenvalueCount hSymm (2 - 1 / 2)) ≤ localEigenvalueCount hSymm Ω 2 := by
  classical
  let A : Matrix (Fin 6) (Fin 6) ℝ := doubleWellMatrix
  let hSymm : A.IsSymm := doubleWellMatrix_isSymm
  obtain ⟨hM, hland⟩ := doubleWellMatrix_isNonsingularMMatrix_and_landscape
  have hConn : HasConnectivityAtMost A 2 := doubleWellMatrix_hasConnectivityAtMost_two
  let S : ℝ := log (1 + sqrt (2 / doubleWellHop))
  let K_part : Bool → Set (Fin 6) := fun b ↦ if b then {5} else {0}
  let Ω : Bool → Set (Fin 6) := fun b ↦ if b then {3, 4, 5} else {0, 1, 2}
  have hSep : IsWellSeparation A (landscape A) 2 S K_part Ω := by
    change IsWellSeparation doubleWellMatrix (landscape doubleWellMatrix) 2 S K_part Ω
    rw [hland]; exact doubleWell_isWellSeparation
  have hdiag0 : A 0 0 ≤ 2 - 1 / 2 := by
    norm_num [A, doubleWellMatrix, doubleWellDiag, doubleWellHop]
  have hdiag5 : A 5 5 ≤ 2 - 1 / 2 := by
    norm_num [A, doubleWellMatrix, doubleWellDiag, doubleWellHop]
  have hloc_false :=
    exists_unit_isLocalEigenvector_and_card_ge_one hSymm (Ω false) (x₀ := 0) (by simp [Ω]) hdiag0
  have hloc_true :=
    exists_unit_isLocalEigenvector_and_card_ge_one hSymm (Ω true) (x₀ := 5) (by simp [Ω]) hdiag5
  have hloc_both : ∀ b : Bool, ∃ (μ : ℝ) (φ : EuclideanSpace ℝ (Fin 6)),
      ‖φ‖ = 1 ∧ μ ≤ 2 - 1 / 2 ∧ IsLocalEigenvector A (Ω b) μ φ ∧
      ‖φ - globalSpectralProj A (μ - 1 / 2) (μ + 1 / 2) φ‖ ^ 2 ≤
        ((2 : ℝ) ^ 2 / (1 / 2 : ℝ) ^ 3) * maxEntryAbs A ^ 3 *
          exp (-(2 * S / sqrt (2 : ℝ))) * ‖φ‖ ^ 2 := fun b ↦ by
    obtain ⟨μ, φ, hnorm, hμ, hφ⟩ :
        ∃ (μ : ℝ) (φ : EuclideanSpace ℝ (Fin 6)),
          ‖φ‖ = 1 ∧ μ ≤ 2 - 1 / 2 ∧ IsLocalEigenvector A (Ω b) μ φ := by
      cases b
      · exact hloc_false.1
      · exact hloc_true.1
    exact ⟨μ, φ, hnorm, hμ, hφ, norm_sub_globalSpectralProj_landscape_sq_le hSymm hM le_rfl
      hConn zero_lt_two hSep (by norm_num) hμ hφ⟩
  let hA : A.IsHermitian := isHermitian_iff_isSymm.mpr hSymm
  obtain ⟨j_glob, hj_glob⟩ := exists_eigenvalue_le_of_diag_le hA 0 hdiag0
  let ψ : EuclideanSpace ℝ (Fin 6) := hA.eigenvectorBasis j_glob
  have hψ_norm : ‖ψ‖ = 1 := hA.eigenvectorBasis.orthonormal.1 j_glob
  have hψ_eig : toEuclideanLin A ψ = hA.eigenvalues j_glob • ψ := by
    ext i; exact congrFun (hA.mulVec_eigenvectorBasis j_glob) i
  have hNbar_bound : ((2 : ℝ) ^ 2 / (1 / 2 : ℝ) ^ 3) * maxEntryAbs A ^ 3 * (2 : ℝ) <
      exp (2 * S / sqrt (2 : ℝ)) := by
    have hmax_pow : maxEntryAbs A ^ 3 ≤ 125 :=
      (pow_le_pow_left₀ (maxEntryAbs_nonneg A) doubleWellMatrix_maxEntryAbs_le_five 3).trans_eq
        (by norm_num)
    have hsqrt_ge : (10000 : ℝ) ≤ sqrt (2 / doubleWellHop) :=
      le_sqrt_of_sq_le (by norm_num [doubleWellHop])
    have hexp_S : (10001 : ℝ) ≤ exp S := by
      rw [exp_log (by linarith : 0 < 1 + sqrt (2 / doubleWellHop))]; linarith
    have hone_le : (1 : ℝ) ≤ 2 / sqrt (2 : ℝ) :=
      (one_le_div (sqrt_pos.mpr zero_lt_two)).mpr (sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩)
    have hS_le : S ≤ 2 * S / sqrt (2 : ℝ) := by
      calc S = 1 * S := (one_mul S).symm
        _ ≤ (2 / sqrt (2 : ℝ)) * S := mul_le_mul_of_nonneg_right hone_le hSep.pos.le
        _ = 2 * S / sqrt (2 : ℝ) := by ring
    have hexp_ge : exp S ≤ exp (2 * S / sqrt (2 : ℝ)) := exp_le_exp.mpr hS_le
    linarith
  have hcount := min_eigenvalueCount_landscape_le_and_le hSymm hM le_rfl hConn zero_lt_two hSep
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl hNbar_bound
  have hloc_count_ge : 2 ≤ localEigenvalueCount hSymm Ω (2 - 1 / 2) := by
    rw [localEigenvalueCount_def]; simp only [Fintype.sum_bool]
    exact Nat.add_le_add hloc_true.2 hloc_false.2
  have hglob_count_ge : 2 ≤ globalEigenvalueCount hSymm 2 :=
    (le_min le_rfl hloc_count_ge).trans hcount.1
  exact ⟨A, S, K_part, Ω, hSymm, doubleWellMatrix_isBlockIrreducible, hM, hConn, rfl, rfl, rfl,
    rfl, hSep, hloc_both,
    ⟨hA.eigenvalues j_glob, ψ, hψ_norm, hj_glob, hψ_eig,
      agmon_exponential_localization_landscape hSymm hM le_rfl hConn hψ_norm hψ_eig,
      agmon_exponential_localization_global hSymm
        (isStieltjes_of_isNonsingularMMatrix hM hSymm).isZMatrix le_rfl hConn
        (landscape_pos hSymm hM) hψ_norm hψ_eig,
      norm_sub_localSpectralProj_landscape_sq_le hSymm hM le_rfl hConn zero_lt_two hSep
        (by norm_num) hj_glob hψ_eig⟩,
    hNbar_bound, hloc_count_ge, hglob_count_ge, hcount.1, hcount.2⟩

end DoubleWellWitness

end Papers.arxiv_2101_01672
