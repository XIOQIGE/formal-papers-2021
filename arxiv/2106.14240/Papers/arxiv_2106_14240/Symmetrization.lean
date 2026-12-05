module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed El Maazouz, Ahmed Sani, "New
   copulas and their applications to symmetrizations of bivariate copulas", arXiv:2106.14240,
   https://arxiv.org/abs/2106.14240. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14240.Defs

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Symmetrization and Radial Symmetrization of Bivariate Copulas

This module formalizes the geometric and topological properties of symmetric and radially symmetric
bivariate copulas from Section 2 of El Maazouz and Sani (`arXiv:2106.14240`), proved under
standard Lean axioms:
- basic membership and `C(𝕀², ℝ)` embedding identities for `symmetricSet`,
  `radiallySymmetricSet`, `symmetrize`, and `radialSymmetrize`,
- symmetry and radial symmetry of the Fréchet–Hoeffding bounds `M`, `W` and the independence
  copula `Π`, and asymmetry of the Marshall–Olkin family `C_{α, β}` for `α ≠ β`,
- convexity, uniform-norm closedness, and compactness of `symmetricSet` and
  `radiallySymmetricSet`,
- best uniform-norm approximation (`symmetrize C` and `radialSymmetrize C` as orthogonal/metric
  projections onto `𝒮` and `ℛ`) and distance-to-set characterizations of `asymmetryMeasure` and
  `radialAsymmetryMeasure`, and
- equivariance and idempotence identities for `symmetrize` and `radialSymmetrize` under transpose
  and survival, together with an explicit counterexample to the literal typo
  `(symmetrize C).survival = C.survival`.

## Main declarations

* `Papers.arxiv_2106_14240.frechetUpper_mem_symmetricSet`,
  `Papers.arxiv_2106_14240.frechetLower_mem_symmetricSet`,
  `Papers.arxiv_2106_14240.indep_mem_symmetricSet`,
  `Papers.arxiv_2106_14240.marshallOlkinCopula_not_mem_symmetricSet`: symmetry and asymmetry of
  classical copula families.
* `Papers.arxiv_2106_14240.convex_image_symmetricSet`,
  `Papers.arxiv_2106_14240.isClosed_image_symmetricSet`,
  `Papers.arxiv_2106_14240.convex_image_radiallySymmetricSet`,
  `Papers.arxiv_2106_14240.isClosed_image_radiallySymmetricSet`: convexity and closedness in the
  uniform topology.
* `Papers.arxiv_2106_14240.symmetrize_mem_symmetricSet`,
  `Papers.arxiv_2106_14240.dist_symmetrize_eq`, `Papers.arxiv_2106_14240.dist_symmetrize_le`,
  `Papers.arxiv_2106_14240.radialSymmetrize_mem_radiallySymmetricSet`,
  `Papers.arxiv_2106_14240.dist_radialSymmetrize_eq`,
  `Papers.arxiv_2106_14240.dist_radialSymmetrize_le`: best uniform-norm approximation in
  `symmetricSet` and `radiallySymmetricSet`.
* `Papers.arxiv_2106_14240.symmetrize_swap`,
  `Papers.arxiv_2106_14240.radialSymmetrize_survival`,
  `Papers.arxiv_2106_14240.survival_symmetrize`,
  `Papers.arxiv_2106_14240.swap_radialSymmetrize`,
  `Papers.arxiv_2106_14240.widehat_symmetrize_ne_survival`: equivariance identities and
  counterexample to `(symmetrize C).survival = C.survival`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.14240`), Section 2:
* Example 2.2(1) (`main.tex:271`): `frechetUpper_mem_symmetricSet`,
  `frechetUpper_mem_radiallySymmetricSet`, `frechetLower_mem_symmetricSet`,
  `frechetLower_mem_radiallySymmetricSet`, `indep_mem_symmetricSet`,
  `indep_mem_radiallySymmetricSet`.
* Example 2.2(2) (`main.tex:272`): `marshallOlkinCopula_not_mem_symmetricSet`.
* Proposition 2.3 (`main.tex:284-296`): `convex_image_symmetricSet`,
  `convex_image_radiallySymmetricSet`, `isClosed_image_symmetricSet`,
  `isClosed_image_radiallySymmetricSet`, `isCompact_image_symmetricSet`,
  `isCompact_image_radiallySymmetricSet`.
* Proposition 2.4 (`main.tex:297-313`): `symmetrize_mem_symmetricSet`,
  `radialSymmetrize_mem_radiallySymmetricSet`, `dist_symmetrize_eq`, `dist_symmetrize_le`,
  `dist_radialSymmetrize_eq`, `dist_radialSymmetrize_le`.
* Remark 2.5 (`main.tex:316-321`): `asymmetryMeasure_eq_infDist`,
  `radialAsymmetryMeasure_eq_infDist`.
* Proposition 2.6(1) (`main.tex:330-331`): `symmetrize_swap`, `radialSymmetrize_survival`,
  `survival_symmetrize`, `swap_radialSymmetrize`.

## Formalization Notes

* `main.tex:331` states `\widehat{C_S} = (\widehat{C})`, omitting the subscript `S` on the
  right-hand side (whereas the commented proof at `main.tex:353-357` derives
  `\widehat{C_S} = \widehat{C}_S`). `survival_symmetrize` establishes
  `(symmetrize C).survival = symmetrize C.survival`, and `widehat_symmetrize_ne_survival` exhibits
  an explicit counterexample (via the Marshall–Olkin copula with parameters `1 / 2` and `1 / 4`) to
  `(symmetrize C).survival = C.survival`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2106_14240

/-! ### Basic Characterizations and Continuous-Map Identities -/

/-- A bivariate copula belongs to `symmetricSet` iff it equals its transpose. -/
theorem mem_symmetricSet_iff_swap {C : Copula} : C ∈ symmetricSet ↔ C.swap = C :=
  Copula.isExchangeable_iff

/-- A bivariate copula belongs to `symmetricSet` iff `C v u = C u v` for all `u, v ∈ 𝕀`. -/
theorem mem_symmetricSet_iff_forall {C : Copula} :
    C ∈ symmetricSet ↔ ∀ u v : unitInterval, C v u = C u v :=
  Copula.isExchangeable_iff_forall

/-- A bivariate copula belongs to `radiallySymmetricSet` iff it equals its survival copula. -/
theorem mem_radiallySymmetricSet_iff_survival {C : Copula} :
    C ∈ radiallySymmetricSet ↔ C.survival = C :=
  Copula.isRadiallySymmetric_iff

/-- A bivariate copula belongs to `radiallySymmetricSet` iff `C.survival u v = C u v` for all
`u, v ∈ 𝕀`. -/
theorem mem_radiallySymmetricSet_iff_forall {C : Copula} :
    C ∈ radiallySymmetricSet ↔ ∀ u v : unitInterval, C.survival u v = C u v :=
  Copula.isRadiallySymmetric_iff_forall

/-- In `C(𝕀², ℝ)`, the symmetrized copula `symmetrize C` is `(1 / 2) • (C + C^T)`. -/
theorem toContinuousMap_symmetrize (C : Copula) :
    (symmetrize C).toContinuousMap =
      (1 / 2 : ℝ) • (C.toContinuousMap + C.swap.toContinuousMap) := by
  ext p
  simp only [Copula.toContinuousMap_apply, symmetrize_apply, Copula.swap_apply,
    ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul]
  ring

/-- In `C(𝕀², ℝ)`, the radial symmetrized copula `radialSymmetrize C` is
`(1 / 2) • (C + Ĉ)`. -/
theorem toContinuousMap_radialSymmetrize (C : Copula) :
    (radialSymmetrize C).toContinuousMap =
      (1 / 2 : ℝ) • (C.toContinuousMap + C.survival.toContinuousMap) := by
  ext p
  simp only [Copula.toContinuousMap_apply, radialSymmetrize_apply, ContinuousMap.smul_apply,
    ContinuousMap.add_apply, smul_eq_mul]
  ring

/-- Symmetrization fixes every copula in `symmetricSet`. -/
theorem symmetrize_eq_self_of_mem {C : Copula} (hC : C ∈ symmetricSet) : symmetrize C = C := by
  refine Copula.ext fun u v ↦ ?_
  rw [symmetrize_apply, (mem_symmetricSet_iff_forall.mp hC) u v]
  ring

/-- Radial symmetrization fixes every copula in `radiallySymmetricSet`. -/
theorem radialSymmetrize_eq_self_of_mem {C : Copula} (hC : C ∈ radiallySymmetricSet) :
    radialSymmetrize C = C := by
  refine Copula.ext fun u v ↦ ?_
  rw [radialSymmetrize_apply, (mem_radiallySymmetricSet_iff_forall.mp hC) u v]
  ring

/-! ### Classical Symmetric and Asymmetric Examples -/

/-- The upper Fréchet–Hoeffding bound `M` is symmetric. -/
theorem frechetUpper_mem_symmetricSet : Copula.frechetUpper ∈ symmetricSet :=
  Copula.isExchangeable_frechetUpper

/-- The upper Fréchet–Hoeffding bound `M` is radially symmetric. -/
theorem frechetUpper_mem_radiallySymmetricSet : Copula.frechetUpper ∈ radiallySymmetricSet :=
  Copula.isRadiallySymmetric_frechetUpper

/-- The lower Fréchet–Hoeffding bound `W` is symmetric. -/
theorem frechetLower_mem_symmetricSet : Copula.frechetLower ∈ symmetricSet :=
  Copula.isExchangeable_frechetLower

/-- The lower Fréchet–Hoeffding bound `W` is radially symmetric. -/
theorem frechetLower_mem_radiallySymmetricSet : Copula.frechetLower ∈ radiallySymmetricSet :=
  Copula.isRadiallySymmetric_frechetLower

/-- The independence copula `Π` is symmetric. -/
theorem indep_mem_symmetricSet : Copula.indep ∈ symmetricSet :=
  Copula.isExchangeable_indep

/-- The independence copula `Π` is radially symmetric. -/
theorem indep_mem_radiallySymmetricSet : Copula.indep ∈ radiallySymmetricSet :=
  Copula.isRadiallySymmetric_indep

/-- For distinct parameters `α, β ∈ (0, 1)`, the Marshall–Olkin copula `C_{α, β}` is not
symmetric. -/
theorem marshallOlkinCopula_not_mem_symmetricSet {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hne : α ≠ β) :
    marshallOlkinCopula α β ⟨hα.1.le, hα.2.le⟩ ⟨hβ.1.le, hβ.2.le⟩ ∉ symmetricSet := by
  intro hsym
  let hα' : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
  let hβ' : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ.1.le, hβ.2.le⟩
  let C := marshallOlkinCopula α β hα' hβ'
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_lt : (1 / 2 : ℝ) < 1 := by norm_num
  let u : unitInterval :=
    ⟨(1 / 2 : ℝ) ^ β, Real.rpow_nonneg hhalf_pos.le _,
      Real.rpow_le_one hhalf_pos.le hhalf_lt.le hβ.1.le⟩
  let v : unitInterval :=
    ⟨(1 / 2 : ℝ) ^ α, Real.rpow_nonneg hhalf_pos.le _,
      Real.rpow_le_one hhalf_pos.le hhalf_lt.le hα.1.le⟩
  have heq : C v u = C u v := (mem_symmetricSet_iff_forall.mp hsym) u v
  have hCuv : C u v = (1 / 2 : ℝ) ^ (α + β - α * β) := by
    simp only [C, marshallOlkinCopula_apply, u, v]
    rw [← Real.rpow_mul hhalf_pos.le, ← Real.rpow_add hhalf_pos,
      ← Real.rpow_mul hhalf_pos.le, ← Real.rpow_add hhalf_pos]
    have hexp1 : β * (1 - α) + α = α + β - α * β := by ring
    have hexp2 : β + α * (1 - β) = α + β - α * β := by ring
    rw [hexp1, hexp2, min_self]
  have hCvu : C v u =
      min ((1 / 2 : ℝ) ^ (α - α ^ 2 + β)) ((1 / 2 : ℝ) ^ (α + β - β ^ 2)) := by
    simp only [C, marshallOlkinCopula_apply, u, v]
    rw [← Real.rpow_mul hhalf_pos.le, ← Real.rpow_add hhalf_pos,
      ← Real.rpow_mul hhalf_pos.le, ← Real.rpow_add hhalf_pos]
    have hexp1 : α * (1 - α) + β = α - α ^ 2 + β := by ring
    have hexp2 : α + β * (1 - β) = α + β - β ^ 2 := by ring
    rw [hexp1, hexp2]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hexp_lt : α + β - α * β < α - α ^ 2 + β := by nlinarith [hα.1]
    have hrpow_lt : (1 / 2 : ℝ) ^ (α - α ^ 2 + β) < (1 / 2 : ℝ) ^ (α + β - α * β) :=
      Real.rpow_lt_rpow_of_exponent_gt hhalf_pos hhalf_lt hexp_lt
    have hle : C v u ≤ (1 / 2 : ℝ) ^ (α - α ^ 2 + β) := by
      rw [hCvu]; exact min_le_left _ _
    linarith
  · have hexp_lt : α + β - α * β < α + β - β ^ 2 := by nlinarith [hβ.1]
    have hrpow_lt : (1 / 2 : ℝ) ^ (α + β - β ^ 2) < (1 / 2 : ℝ) ^ (α + β - α * β) :=
      Real.rpow_lt_rpow_of_exponent_gt hhalf_pos hhalf_lt hexp_lt
    have hle : C v u ≤ (1 / 2 : ℝ) ^ (α + β - β ^ 2) := by
      rw [hCvu]; exact min_le_right _ _
    linarith

/-! ### Convexity and Topological Closedness in the Uniform Norm -/

/-- The image of `symmetricSet` in `C(𝕀², ℝ)` is convex. -/
theorem convex_image_symmetricSet : Convex ℝ (Copula.toContinuousMap '' symmetricSet) := by
  rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ a b ha hb hab
  have hb_le : b ≤ 1 := by linarith
  let t : unitInterval := ⟨b, hb, hb_le⟩
  refine ⟨Copula.mix t C₁ C₂, ?_, ?_⟩
  · refine mem_symmetricSet_iff_forall.mpr fun u v ↦ ?_
    simp only [Copula.mix_apply]
    rw [(mem_symmetricSet_iff_forall.mp hC₁) u v, (mem_symmetricSet_iff_forall.mp hC₂) u v]
  · rw [Copula.toContinuousMap_mix]
    have ha_eq : 1 - (t : ℝ) = a := by simp only [t]; linarith
    rw [ha_eq]

/-- The image of `radiallySymmetricSet` in `C(𝕀², ℝ)` is convex. -/
theorem convex_image_radiallySymmetricSet :
    Convex ℝ (Copula.toContinuousMap '' radiallySymmetricSet) := by
  rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ a b ha hb hab
  have hb_le : b ≤ 1 := by linarith
  let t : unitInterval := ⟨b, hb, hb_le⟩
  refine ⟨Copula.mix t C₁ C₂, ?_, ?_⟩
  · refine mem_radiallySymmetricSet_iff_forall.mpr fun u v ↦ ?_
    simp only [Copula.survival_apply, Copula.mix_apply]
    have h1 := (mem_radiallySymmetricSet_iff_forall.mp hC₁) u v
    have h2 := (mem_radiallySymmetricSet_iff_forall.mp hC₂) u v
    simp only [Copula.survival_apply] at h1 h2
    calc (u : ℝ) + v - 1 +
          ((1 - (t : ℝ)) * C₁ (unitInterval.symm u) (unitInterval.symm v) +
            (t : ℝ) * C₂ (unitInterval.symm u) (unitInterval.symm v))
        = (1 - (t : ℝ)) * ((u : ℝ) + v - 1 + C₁ (unitInterval.symm u) (unitInterval.symm v)) +
            (t : ℝ) * ((u : ℝ) + v - 1 + C₂ (unitInterval.symm u) (unitInterval.symm v)) := by
          ring
      _ = (1 - (t : ℝ)) * C₁ u v + (t : ℝ) * C₂ u v := by rw [h1, h2]
  · rw [Copula.toContinuousMap_mix]
    have ha_eq : 1 - (t : ℝ) = a := by simp only [t]; linarith
    rw [ha_eq]

/-- The image of `symmetricSet` in `C(𝕀², ℝ)` is closed in the uniform topology. -/
theorem isClosed_image_symmetricSet : IsClosed (Copula.toContinuousMap '' symmetricSet) := by
  have heq : Copula.toContinuousMap '' symmetricSet =
      Set.range Copula.toContinuousMap ∩
        ⋂ u : unitInterval, ⋂ v : unitInterval,
          {f : C(unitInterval × unitInterval, ℝ) | f (v, u) = f (u, v)} := by
    ext f
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨C, hC, rfl⟩
      refine ⟨⟨C, rfl⟩, fun u v ↦ ?_⟩
      simp only [Copula.toContinuousMap_apply]
      exact (mem_symmetricSet_iff_forall.mp hC) u v
    · rintro ⟨⟨C, rfl⟩, h⟩
      refine ⟨C, mem_symmetricSet_iff_forall.mpr fun u v ↦ ?_, rfl⟩
      simpa only [Copula.toContinuousMap_apply] using h u v
  rw [heq]
  refine Copula.isClosed_range_toContinuousMap.inter
    (isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ ?_)
  exact isClosed_eq (continuous_eval_const (v, u)) (continuous_eval_const (u, v))

/-- The image of `radiallySymmetricSet` in `C(𝕀², ℝ)` is closed in the uniform topology. -/
theorem isClosed_image_radiallySymmetricSet :
    IsClosed (Copula.toContinuousMap '' radiallySymmetricSet) := by
  have heq : Copula.toContinuousMap '' radiallySymmetricSet =
      Set.range Copula.toContinuousMap ∩
        ⋂ u : unitInterval, ⋂ v : unitInterval,
          {f : C(unitInterval × unitInterval, ℝ) |
            (u : ℝ) + v - 1 + f (unitInterval.symm u, unitInterval.symm v) = f (u, v)} := by
    ext f
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨C, hC, rfl⟩
      refine ⟨⟨C, rfl⟩, fun u v ↦ ?_⟩
      simpa only [Copula.toContinuousMap_apply, Copula.survival_apply] using
        (mem_radiallySymmetricSet_iff_forall.mp hC) u v
    · rintro ⟨⟨C, rfl⟩, h⟩
      refine ⟨C, mem_radiallySymmetricSet_iff_forall.mpr fun u v ↦ ?_, rfl⟩
      simpa only [Copula.toContinuousMap_apply, Copula.survival_apply] using h u v
  rw [heq]
  refine Copula.isClosed_range_toContinuousMap.inter
    (isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ ?_)
  refine isClosed_eq (continuous_const.add ?_) (continuous_eval_const (u, v))
  exact continuous_eval_const (unitInterval.symm u, unitInterval.symm v)

/-- The image of `symmetricSet` in `C(𝕀², ℝ)` is compact in the uniform topology. -/
theorem isCompact_image_symmetricSet : IsCompact (Copula.toContinuousMap '' symmetricSet) :=
  Copula.isCompact_range_toContinuousMap.of_isClosed_subset isClosed_image_symmetricSet
    (Set.image_subset_range _ _)

/-- The image of `radiallySymmetricSet` in `C(𝕀², ℝ)` is compact in the uniform topology. -/
theorem isCompact_image_radiallySymmetricSet :
    IsCompact (Copula.toContinuousMap '' radiallySymmetricSet) :=
  Copula.isCompact_range_toContinuousMap.of_isClosed_subset isClosed_image_radiallySymmetricSet
    (Set.image_subset_range _ _)

/-! ### Best Uniform-Norm Approximation and Asymmetry Measures -/

/-- For every copula `C`, the symmetrized copula `symmetrize C` lies in `symmetricSet`. -/
theorem symmetrize_mem_symmetricSet (C : Copula) : symmetrize C ∈ symmetricSet := by
  refine mem_symmetricSet_iff_forall.mpr fun u v ↦ ?_
  simp only [symmetrize_apply]
  ring

/-- For every copula `C`, the radial symmetrized copula `radialSymmetrize C` lies in
`radiallySymmetricSet`. -/
theorem radialSymmetrize_mem_radiallySymmetricSet (C : Copula) :
    radialSymmetrize C ∈ radiallySymmetricSet := by
  refine mem_radiallySymmetricSet_iff_forall.mpr fun u v ↦ ?_
  simp only [radialSymmetrize_apply, Copula.survival_apply, unitInterval.symm_symm,
    unitInterval.coe_symm_eq]
  ring

/-- The asymmetry measure `μ(C)` is nonnegative. -/
theorem asymmetryMeasure_nonneg (C : Copula) : 0 ≤ asymmetryMeasure C :=
  div_nonneg C.nonExchangeability_nonneg (by norm_num)

/-- `asymmetryMeasure C = 0` iff `C ∈ symmetricSet`. -/
theorem asymmetryMeasure_eq_zero_iff {C : Copula} : asymmetryMeasure C = 0 ↔ C ∈ symmetricSet := by
  rw [asymmetryMeasure_def, div_eq_zero_iff, or_iff_left (by norm_num),
    Copula.nonExchangeability_eq_zero_iff, mem_symmetricSet_iff]

/-- The radial asymmetry measure `ν(C)` is nonnegative. -/
theorem radialAsymmetryMeasure_nonneg (C : Copula) : 0 ≤ radialAsymmetryMeasure C :=
  div_nonneg C.radialAsymmetry_nonneg (by norm_num)

/-- `radialAsymmetryMeasure C = 0` iff `C ∈ radiallySymmetricSet`. -/
theorem radialAsymmetryMeasure_eq_zero_iff {C : Copula} :
    radialAsymmetryMeasure C = 0 ↔ C ∈ radiallySymmetricSet := by
  rw [radialAsymmetryMeasure_def, div_eq_zero_iff, or_iff_left (by norm_num),
    Copula.radialAsymmetry_eq_zero_iff, mem_radiallySymmetricSet_iff]

/-- The uniform distance from `C` to `symmetrize C` equals `asymmetryMeasure C`. -/
theorem dist_symmetrize_eq (C : Copula) :
    dist C.toContinuousMap (symmetrize C).toContinuousMap = asymmetryMeasure C := by
  have hdiff : C.toContinuousMap - (symmetrize C).toContinuousMap =
      (1 / 2 : ℝ) • (C.toContinuousMap - C.swap.toContinuousMap) := by
    ext p
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, Copula.toContinuousMap_apply,
      symmetrize_apply, Copula.swap_apply, smul_eq_mul]
    ring
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm,
    ← Copula.nonExchangeability_eq_dist_toContinuousMap, asymmetryMeasure_def]
  ring

/-- `symmetrize C` is a closest element of `symmetricSet` to `C` in the uniform norm. -/
theorem dist_symmetrize_le (C S : Copula) (hS : S ∈ symmetricSet) :
    dist C.toContinuousMap (symmetrize C).toContinuousMap ≤
      dist C.toContinuousMap S.toContinuousMap := by
  have hS_swap : S.swap = S := mem_symmetricSet_iff_swap.mp hS
  have hdist_swap : dist S.toContinuousMap C.swap.toContinuousMap =
      dist C.toContinuousMap S.toContinuousMap := by
    rw [dist_comm, ← Copula.dist_toContinuousMap_swap C S, hS_swap]
  have htri : C.nonExchangeability ≤ 2 * dist C.toContinuousMap S.toContinuousMap := by
    calc C.nonExchangeability
        = dist C.toContinuousMap C.swap.toContinuousMap :=
          Copula.nonExchangeability_eq_dist_toContinuousMap C
      _ ≤ dist C.toContinuousMap S.toContinuousMap +
            dist S.toContinuousMap C.swap.toContinuousMap :=
          dist_triangle _ _ _
      _ = 2 * dist C.toContinuousMap S.toContinuousMap := by rw [hdist_swap]; ring
  rw [dist_symmetrize_eq, asymmetryMeasure_def]
  linarith

/-- The uniform distance from `C` to `radialSymmetrize C` equals `radialAsymmetryMeasure C`. -/
theorem dist_radialSymmetrize_eq (C : Copula) :
    dist C.toContinuousMap (radialSymmetrize C).toContinuousMap = radialAsymmetryMeasure C := by
  have hdiff : C.toContinuousMap - (radialSymmetrize C).toContinuousMap =
      (1 / 2 : ℝ) • (C.toContinuousMap - C.survival.toContinuousMap) := by
    ext p
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, Copula.toContinuousMap_apply,
      radialSymmetrize_apply, smul_eq_mul]
    ring
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm,
    ← Copula.radialAsymmetry_eq_dist_toContinuousMap, radialAsymmetryMeasure_def]
  ring

/-- `radialSymmetrize C` is a closest element of `radiallySymmetricSet` to `C` in the uniform
norm. -/
theorem dist_radialSymmetrize_le (C R : Copula) (hR : R ∈ radiallySymmetricSet) :
    dist C.toContinuousMap (radialSymmetrize C).toContinuousMap ≤
      dist C.toContinuousMap R.toContinuousMap := by
  have hR_surv : R.survival = R := mem_radiallySymmetricSet_iff_survival.mp hR
  have hdist_surv : dist R.toContinuousMap C.survival.toContinuousMap =
      dist C.toContinuousMap R.toContinuousMap := by
    rw [dist_comm, ← Copula.dist_toContinuousMap_survival C R, hR_surv]
  have htri : C.radialAsymmetry ≤ 2 * dist C.toContinuousMap R.toContinuousMap := by
    calc C.radialAsymmetry
        = dist C.toContinuousMap C.survival.toContinuousMap :=
          Copula.radialAsymmetry_eq_dist_toContinuousMap C
      _ ≤ dist C.toContinuousMap R.toContinuousMap +
            dist R.toContinuousMap C.survival.toContinuousMap :=
          dist_triangle _ _ _
      _ = 2 * dist C.toContinuousMap R.toContinuousMap := by rw [hdist_surv]; ring
  rw [dist_radialSymmetrize_eq, radialAsymmetryMeasure_def]
  linarith

/-- `asymmetryMeasure C` equals the uniform-metric distance from `C` to `symmetricSet`. -/
theorem asymmetryMeasure_eq_infDist (C : Copula) :
    Metric.infDist C.toContinuousMap (Copula.toContinuousMap '' symmetricSet) =
      asymmetryMeasure C := by
  apply le_antisymm
  · rw [← dist_symmetrize_eq]
    exact Metric.infDist_le_dist_of_mem ⟨symmetrize C, symmetrize_mem_symmetricSet C, rfl⟩
  · refine (Metric.le_infDist (s := Copula.toContinuousMap '' symmetricSet)
        ⟨(symmetrize C).toContinuousMap, ⟨symmetrize C, symmetrize_mem_symmetricSet C, rfl⟩⟩).mpr ?_
    rintro _ ⟨S, hS, rfl⟩
    rw [← dist_symmetrize_eq]
    exact dist_symmetrize_le C S hS

/-- `radialAsymmetryMeasure C` equals the uniform-metric distance from `C` to
`radiallySymmetricSet`. -/
theorem radialAsymmetryMeasure_eq_infDist (C : Copula) :
    Metric.infDist C.toContinuousMap (Copula.toContinuousMap '' radiallySymmetricSet) =
      radialAsymmetryMeasure C := by
  apply le_antisymm
  · rw [← dist_radialSymmetrize_eq]
    exact Metric.infDist_le_dist_of_mem
      ⟨radialSymmetrize C, radialSymmetrize_mem_radiallySymmetricSet C, rfl⟩
  · refine (Metric.le_infDist (s := Copula.toContinuousMap '' radiallySymmetricSet)
        ⟨(radialSymmetrize C).toContinuousMap,
          ⟨radialSymmetrize C, radialSymmetrize_mem_radiallySymmetricSet C, rfl⟩⟩).mpr ?_
    rintro _ ⟨R, hR, rfl⟩
    rw [← dist_radialSymmetrize_eq]
    exact dist_radialSymmetrize_le C R hR

/-! ### Equivariance Identities and Source Erratum Counterexample -/

/-- Symmetrizing the transpose `C^T` yields `symmetrize C`. -/
theorem symmetrize_swap (C : Copula) : symmetrize C.swap = symmetrize C := by
  refine Copula.ext fun u v ↦ ?_
  simp only [symmetrize_apply, Copula.swap_apply]
  ring

/-- Radial symmetrizing the survival copula `Ĉ` yields `radialSymmetrize C`. -/
theorem radialSymmetrize_survival (C : Copula) :
    radialSymmetrize C.survival = radialSymmetrize C := by
  refine Copula.ext fun u v ↦ ?_
  simp only [radialSymmetrize_apply, Copula.survival_survival]
  ring

/-- The survival copula of `symmetrize C` equals `symmetrize C.survival`. -/
theorem survival_symmetrize (C : Copula) : (symmetrize C).survival = symmetrize C.survival := by
  refine Copula.ext fun u v ↦ ?_
  simp only [Copula.survival_apply, symmetrize_apply]
  ring

/-- The transpose of `radialSymmetrize C` equals `radialSymmetrize C.swap`. -/
theorem swap_radialSymmetrize (C : Copula) :
    (radialSymmetrize C).swap = radialSymmetrize C.swap := by
  refine Copula.ext fun u v ↦ ?_
  simp only [Copula.swap_apply, radialSymmetrize_apply]
  rw [← Copula.swap_apply C.survival, Copula.swap_survival]

/-- Symmetrization is idempotent. -/
theorem symmetrize_idem (C : Copula) : symmetrize (symmetrize C) = symmetrize C :=
  symmetrize_eq_self_of_mem (symmetrize_mem_symmetricSet C)

/-- Radial symmetrization is idempotent. -/
theorem radialSymmetrize_idem (C : Copula) :
    radialSymmetrize (radialSymmetrize C) = radialSymmetrize C :=
  radialSymmetrize_eq_self_of_mem (radialSymmetrize_mem_radiallySymmetricSet C)

/-- `(symmetrize C).survival = C.survival` holds if and only if `C ∈ symmetricSet`. -/
theorem survival_symmetrize_eq_survival_iff {C : Copula} :
    (symmetrize C).survival = C.survival ↔ C ∈ symmetricSet := by
  rw [survival_symmetrize]
  constructor
  · intro h
    refine mem_symmetricSet_iff_forall.mpr fun u v ↦ ?_
    have h1 := congr_arg (fun G : Copula ↦ G (unitInterval.symm u) (unitInterval.symm v)) h
    simp only [symmetrize_apply, Copula.survival_apply, unitInterval.symm_symm] at h1
    linarith
  · intro h
    have hsurv : C.survival ∈ symmetricSet := by
      rw [mem_symmetricSet_iff_swap, Copula.swap_survival, mem_symmetricSet_iff_swap.mp h]
    exact symmetrize_eq_self_of_mem hsurv

/-- Counterexample to the literal equation `\widehat{C_S} = (\widehat{C})`: for the asymmetric
Marshall–Olkin copula `C_{1/2, 1/4}`, `(symmetrize C).survival ≠ C.survival`. -/
theorem widehat_symmetrize_ne_survival : ∃ C : Copula, (symmetrize C).survival ≠ C.survival := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h14 : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨marshallOlkinCopula (1 / 2) (1 / 4) ⟨h12.1.le, h12.2.le⟩ ⟨h14.1.le, h14.2.le⟩, ?_⟩
  rw [ne_eq, survival_symmetrize_eq_survival_iff]
  exact marshallOlkinCopula_not_mem_symmetricSet h12 h14 (by norm_num)

end Papers.arxiv_2106_14240
