module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11718.Defs
public import Papers.arxiv_2107_11718.ShellDisintegration

import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2107_11718.PotentialRegularity

/-!
# Canonical Regular Simplex and Quartic-Quadratic Endpoint ($\alpha = 4, \beta = 2$)

This module constructs the canonical centered unit regular $n$-simplex in $\mathbb{R}^n$ and
establishes the quartic-quadratic endpoint characterization ($\alpha = 4, \beta = 2$) for
`main.tex` (`\eqref{tensor}`, Theorem `\ref{b=2}`(ii)).

## Main declarations

* Canonical centered unit regular $n$-simplex:
  `Papers.«arxiv-2107.11718».centeredUnitSimplexVertices`,
  `Papers.«arxiv-2107.11718».centeredUnitSimplexVertices_dist`,
  `Papers.«arxiv-2107.11718».sum_centeredUnitSimplexVertices`,
  `Papers.«arxiv-2107.11718».norm_sq_centeredUnitSimplexVertices`,
  `Papers.«arxiv-2107.11718».centeredUnitSimplexMeasure`,
  `Papers.«arxiv-2107.11718».isUnitSimplexUniform_centeredUnitSimplexMeasure`,
  `Papers.«arxiv-2107.11718».integral_uniformFinsetDirac`,
  `Papers.«arxiv-2107.11718».isCentered_centeredUnitSimplexMeasure`,
  `Papers.«arxiv-2107.11718».exists_centered_isUnitSimplexUniform`,
  `Papers.«arxiv-2107.11718».centeredUnitSimplexMeasure_ne_sphericalShell`.
* Quartic-quadratic endpoint ($\alpha = 4, \beta = 2$):
  `Papers.«arxiv-2107.11718».HasUniformSecondMomentTensor`,
  `Papers.«arxiv-2107.11718».interactionEnergy_four_two_eq_of_isCentered`,
  `Papers.«arxiv-2107.11718».interactionEnergy_four_two_ge_of_isCentered`,
  `Papers.«arxiv-2107.11718».hasUniformSecondMomentTensor_centeredUnitSimplexMeasure`,
  `Papers.«arxiv-2107.11718».hasUniformSecondMomentTensor_sphericalShell`,
  `Papers.«arxiv-2107.11718».isGlobalMinimizer_centered_four_two_iff`,
  `Papers.«arxiv-2107.11718».isGlobalMinimizer_centered_four_two_iff_support`,
  `Papers.«arxiv-2107.11718».exists_centeredUnitSimplex_and_sphericalShell_four_two_min`,
  `Papers.«arxiv-2107.11718».exists_non_shell_isGlobalMinimizer_centered_four_two`.

## Source correspondence

* `main.tex`:
  - `\eqref{tensor}` and Theorem `\ref{b=2}`(ii) (lines 672–680).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_11718

/-! ### Section 1: Canonical centered unit regular $n$-simplex -/

section CenteredUnitSimplex

private def zeroSumOnesVec (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun _ : Fin (n + 1) ↦ (1 : ℝ)
private lemma zeroSumOnesVec_ne_zero (n : ℕ) : zeroSumOnesVec n ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v 0) h
  simp [zeroSumOnesVec] at h0
private def zeroSumHyperplane (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  (ℝ ∙ zeroSumOnesVec n)ᗮ
private lemma mem_zeroSumHyperplane_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 1))} :
    v ∈ zeroSumHyperplane n ↔ ∑ i : Fin (n + 1), v i = 0 := by
  rw [zeroSumHyperplane, Submodule.mem_orthogonal_singleton_iff_inner_left, PiLp.inner_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · convert h using 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [zeroSumOnesVec]
  · convert h using 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [zeroSumOnesVec]
private lemma finrank_zeroSumHyperplane (n : ℕ) :
    Module.finrank ℝ (zeroSumHyperplane n) = n := by
  refine Submodule.finrank_add_finrank_orthogonal' (K := ℝ ∙ zeroSumOnesVec n) (n := n) ?_
  rw [finrank_span_singleton (zeroSumOnesVec_ne_zero n), finrank_euclideanSpace_fin, add_comm]
private def zeroSumIso (n : ℕ) : zeroSumHyperplane n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (stdOrthonormalBasis ℝ (zeroSumHyperplane n)).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (finrank_zeroSumHyperplane n)))
private def zeroSumProj (n : ℕ) (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single i (1 : ℝ) - ((1 : ℝ) / ((n : ℝ) + 1)) • zeroSumOnesVec n

private lemma zeroSumProj_mem (n : ℕ) (i : Fin (n + 1)) :
    zeroSumProj n i ∈ zeroSumHyperplane n := by
  rw [mem_zeroSumHyperplane_iff]
  simp only [zeroSumProj, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zeroSumOnesVec,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

private lemma sum_zeroSumProj (n : ℕ) : ∑ i : Fin (n + 1), zeroSumProj n i = 0 := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [zeroSumProj, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, zeroSumOnesVec,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, PiLp.zero_apply]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

private lemma norm_zeroSumProj_sub {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    ‖zeroSumProj n i - zeroSumProj n j‖ = Real.sqrt 2 := by
  have hsub : zeroSumProj n i - zeroSumProj n j =
      EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ) := by
    dsimp only [zeroSumProj]; abel
  rw [hsub, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, EuclideanSpace.inner_single_right, PiLp.single_apply,
    hij, hij.symm, ↓reduceIte, RCLike.conj_to_real]
  norm_num

/-- Vertices of the canonical centered unit regular $n$-simplex in $\mathbb{R}^n$, obtained by
scaling an isometric embedding of the zero-sum hyperplane in $\mathbb{R}^{n+1}$ by $1/\sqrt{2}$. -/
def centeredUnitSimplexVertices (n : ℕ) :
    Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
  fun i ↦ (1 / Real.sqrt 2) • zeroSumIso n ⟨zeroSumProj n i, zeroSumProj_mem n i⟩

/-- Distinct vertices of `centeredUnitSimplexVertices n` lie at unit Euclidean distance. -/
theorem centeredUnitSimplexVertices_dist (n : ℕ) {i j : Fin (n + 1)} (hij : i ≠ j) :
    ‖centeredUnitSimplexVertices n i - centeredUnitSimplexVertices n j‖ = 1 := by
  dsimp only [centeredUnitSimplexVertices]
  rw [← smul_sub, ← map_sub (zeroSumIso n), norm_smul,
    Real.norm_of_nonneg (by positivity), (zeroSumIso n).norm_map]
  change (1 / Real.sqrt 2) * ‖zeroSumProj n i - zeroSumProj n j‖ = 1
  rw [norm_zeroSumProj_sub hij, one_div_mul_cancel (Real.sqrt_ne_zero'.mpr zero_lt_two)]

/-- The vertices `centeredUnitSimplexVertices n` sum to `0`. -/
theorem sum_centeredUnitSimplexVertices (n : ℕ) :
    ∑ i : Fin (n + 1), centeredUnitSimplexVertices n i = 0 := by
  dsimp only [centeredUnitSimplexVertices]
  rw [← Finset.smul_sum, ← map_sum (zeroSumIso n)]
  have hsum : (∑ i : Fin (n + 1), (⟨zeroSumProj n i, zeroSumProj_mem n i⟩ :
      zeroSumHyperplane n)) = 0 := by
    ext j; simp [sum_zeroSumProj]
  rw [hsum, map_zero, smul_zero]

/-- Each vertex of `centeredUnitSimplexVertices n` has squared norm `n / (2 * n + 2)`. -/
theorem norm_sq_centeredUnitSimplexVertices (n : ℕ) (i : Fin (n + 1)) :
    ‖centeredUnitSimplexVertices n i‖ ^ 2 = (n : ℝ) / (2 * (n : ℝ) + 2) :=
  norm_sq_eq_of_unitSimplex_sum_eq_zero
    (fun _ _ hij ↦ centeredUnitSimplexVertices_dist n hij)
    (sum_centeredUnitSimplexVertices n) i

/-- Uniform probability measure over `centeredUnitSimplexVertices n`. -/
def centeredUnitSimplexMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ((n + 1 : ℝ≥0∞)⁻¹) • ∑ i : Fin (n + 1), Measure.dirac (centeredUnitSimplexVertices n i)

/-- Definitional expansion of `centeredUnitSimplexMeasure`. -/
theorem centeredUnitSimplexMeasure_def (n : ℕ) :
    centeredUnitSimplexMeasure n =
      ((n + 1 : ℝ≥0∞)⁻¹) • ∑ i : Fin (n + 1), Measure.dirac (centeredUnitSimplexVertices n i) := by
  rw [centeredUnitSimplexMeasure]

/-- `centeredUnitSimplexMeasure n` belongs to $\mathcal{P}_{\Delta^n}$. -/
theorem isUnitSimplexUniform_centeredUnitSimplexMeasure (n : ℕ) :
    IsUnitSimplexUniform (centeredUnitSimplexMeasure n) :=
  isUnitSimplexUniform_iff.mpr
    ⟨centeredUnitSimplexVertices n, fun _ _ hij ↦ centeredUnitSimplexVertices_dist n hij,
      centeredUnitSimplexMeasure_def n⟩

/-- Bochner integral of any function against a uniform average of `m` Dirac masses. -/
theorem integral_uniformFinsetDirac {n m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E) :
    ∫ y, f y ∂(((m : ℝ≥0∞)⁻¹) • ∑ i : Fin m, Measure.dirac (x i)) =
      ((m : ℝ)⁻¹) • ∑ i : Fin m, f (x i) := by
  have hint_sum : ∀ s : Finset (Fin m),
      Integrable f (∑ i ∈ s, Measure.dirac (x i)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]; exact (integrable_dirac (by simp)).add_measure ih
  have heq_sum : ∀ s : Finset (Fin m),
      ∫ y, f y ∂(∑ i ∈ s, Measure.dirac (x i)) = ∑ i ∈ s, f (x i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, integral_add_measure (integrable_dirac (by simp)) (hint_sum s),
        integral_dirac, ih, Finset.sum_insert ha]
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, heq_sum]

/-- `centeredUnitSimplexMeasure n` is a centered probability measure. -/
theorem isCentered_centeredUnitSimplexMeasure (n : ℕ) :
    IsCentered (centeredUnitSimplexMeasure n) := by
  have hunif := isUnitSimplexUniform_centeredUnitSimplexMeasure n
  refine isCentered_iff.mpr ⟨hunif.isProbabilityMeasure,
    hunif.hasCompactSupportMeasure.integrable_norm, ?_⟩
  rw [centeredUnitSimplexMeasure_def, show (n + 1 : ℝ≥0∞) = ((n + 1 : ℕ) : ℝ≥0∞) by push_cast; rfl,
    integral_uniformFinsetDirac, sum_centeredUnitSimplexVertices, smul_zero]

/-- Existence of a centered unit regular $n$-simplex measure in $\mathbb{R}^n$ for every $n$. -/
theorem exists_centered_isUnitSimplexUniform (n : ℕ) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin n)), IsUnitSimplexUniform μ ∧ IsCentered μ :=
  ⟨centeredUnitSimplexMeasure n, isUnitSimplexUniform_centeredUnitSimplexMeasure n,
    isCentered_centeredUnitSimplexMeasure n⟩

/-- Support of `centeredUnitSimplexMeasure n` equals the range of its vertices. -/
theorem support_centeredUnitSimplexMeasure (n : ℕ) :
    (centeredUnitSimplexMeasure n).support = Set.range (centeredUnitSimplexVertices n) := by
  rw [centeredUnitSimplexMeasure_def,
    Measure.support_smul_measure _ _ (ENNReal.inv_ne_zero.mpr (by simp)), ← Measure.sum_fintype]
  ext y; rw [Measure.mem_support_iff_forall]
  refine ⟨fun hy ↦ ?_, fun ⟨i, hi⟩ U hU ↦ ?_⟩
  · by_contra hnot
    have hopen : IsOpen (Set.range (centeredUnitSimplexVertices n))ᶜ :=
      (Set.finite_range _).isClosed.isOpen_compl
    have h0 : Measure.sum (fun i : Fin (n + 1) ↦
        Measure.dirac (centeredUnitSimplexVertices n i))
        (Set.range (centeredUnitSimplexVertices n))ᶜ = 0 := by
      rw [Measure.sum_apply _ hopen.measurableSet]
      simp [Measure.dirac_apply' _ hopen.measurableSet]
    exact (hy _ (hopen.mem_nhds hnot)).ne' h0
  · subst hi
    obtain ⟨V, hVU, hVopen, hVx⟩ := _root_.mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    rw [Measure.sum_apply _ hVopen.measurableSet, tsum_fintype]
    have hpos : (0 : ℝ≥0∞) < Measure.dirac (centeredUnitSimplexVertices n i) V := by
      rw [Measure.dirac_apply' _ hVopen.measurableSet, Set.indicator_of_mem hVx]; exact zero_lt_one
    exact hpos.trans_le (Finset.single_le_sum_of_canonicallyOrdered
      (f := fun b ↦ Measure.dirac (centeredUnitSimplexVertices n b) V) (Finset.mem_univ i))

/-- `centeredUnitSimplexMeasure n` is concentrated on the centered sphere of radius
$\sqrt{n / (2n + 2)}$. -/
theorem centeredUnitSimplexMeasure_compl_sphere_eq_zero (n : ℕ) :
    centeredUnitSimplexMeasure n
      (sphere (0 : EuclideanSpace ℝ (Fin n)) √((n : ℝ) / (2 * (n : ℝ) + 2)))ᶜ = 0 := by
  have hsub : (sphere (0 : EuclideanSpace ℝ (Fin n)) √((n : ℝ) / (2 * (n : ℝ) + 2)))ᶜ ⊆
      (centeredUnitSimplexMeasure n).supportᶜ := by
    rw [support_centeredUnitSimplexMeasure]
    refine compl_subset_compl.mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      norm_sq_centeredUnitSimplexVertices, Real.sq_sqrt (by positivity)]
  exact measure_mono_null hsub Measure.measure_compl_support

/-- For $n \ge 2$, `centeredUnitSimplexMeasure n` is distinct from every centered spherical
shell. -/
theorem centeredUnitSimplexMeasure_ne_sphericalShell (n : ℕ) (hn : 2 ≤ n) (R : ℝ) :
    centeredUnitSimplexMeasure n ≠ sphericalShell n R := by
  have : NeZero n := ⟨by omega⟩
  intro h
  by_cases hR : R = 0
  · subst hR
    have h0 := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin n)) ↦ ν {0}) h
    rw [sphericalShell_zero, Measure.dirac_apply' _ (measurableSet_singleton 0),
      Set.indicator_of_mem (mem_singleton 0), Pi.one_apply] at h0
    have hnot : (0 : EuclideanSpace ℝ (Fin n)) ∉ (centeredUnitSimplexMeasure n).support := by
      rw [support_centeredUnitSimplexMeasure]
      rintro ⟨i, hi⟩
      have hsq := norm_sq_centeredUnitSimplexVertices n i
      rw [hi, norm_zero, sq, zero_mul] at hsq
      linarith [show (0 : ℝ) < (n : ℝ) / (2 * (n : ℝ) + 2) by positivity]
    have hnull : centeredUnitSimplexMeasure n {0} = 0 :=
      measure_mono_null (singleton_subset_iff.mpr hnot) Measure.measure_compl_support
    rw [hnull] at h0; exact zero_ne_one h0
  · set r : ℝ := |R|
    have hr_pos : 0 < r := abs_pos.mpr hR
    have hshell : sphericalShell n R = sphericalShell n r := by
      rcases le_total 0 R with hle | hle
      · rw [show r = R from abs_of_nonneg hle]
      · rw [show r = -R from abs_of_nonpos hle, sphericalShell_neg]
    have hsupp := congrArg Measure.support (h.trans hshell)
    rw [support_centeredUnitSimplexMeasure, support_sphericalShell n hr_pos.le] at hsupp
    have hfin : (sphere (0 : EuclideanSpace ℝ (Fin n)) r).Finite :=
      hsupp ▸ Set.finite_range (centeredUnitSimplexVertices n)
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 (1 : ℝ)
    let e1 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i1 (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
    have he1 : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]
    have he01 : ⟪e0, e1⟫ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_right, hi01.symm]
    have he10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm, he01]
    let γ : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun t ↦ (r * Real.cos t) • e0 + (r * Real.sin t) • e1
    have hγ_mem : MapsTo γ (Ioo 0 Real.pi) (sphere (0 : EuclideanSpace ℝ (Fin n)) r) := by
      intro t _
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) hr_pos.le,
        ← real_inner_self_eq_norm_sq]
      dsimp only [γ]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, he0, he1, one_pow, he01, he10, RCLike.conj_to_real]
      have hcs := Real.cos_sq_add_sin_sq t
      linear_combination r ^ 2 * hcs
    have hγ_inj : InjOn γ (Ioo 0 Real.pi) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i0) heq
      simp only [γ, e0, e1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ↓reduceIte, hi01, mul_one, mul_zero, add_zero] at hcoord
      have hcos : Real.cos t₁ = Real.cos t₂ := mul_left_cancel₀ hr_pos.ne' hcoord
      exact Real.strictAntiOn_cos.injOn ⟨ht₁.1.le, ht₁.2.le⟩ ⟨ht₂.1.le, ht₂.2.le⟩ hcos
    exact ((Set.Ioo_infinite Real.pi_pos).image hγ_inj) (hfin.subset hγ_mem.image_subset)

end CenteredUnitSimplex

/-! ### Section 2: Quartic-quadratic endpoint ($\alpha = 4, \beta = 2$) -/

section QuarticEndpoint

/-- Uniform isotropic second-moment tensor $\int x \otimes x \, d\mu(x) = \frac{1}{2n+2} I_n$. -/
def HasUniformSecondMomentTensor (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ i j : Fin n, ∫ x : EuclideanSpace ℝ (Fin n), x i * x j ∂μ =
    if i = j then (1 : ℝ) / (2 * (n : ℝ) + 2) else 0

/-- Definitional expansion of `HasUniformSecondMomentTensor`. -/
theorem hasUniformSecondMomentTensor_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    HasUniformSecondMomentTensor n μ ↔
      ∀ i j : Fin n, ∫ x : EuclideanSpace ℝ (Fin n), x i * x j ∂μ =
        if i = j then (1 : ℝ) / (2 * (n : ℝ) + 2) else 0 :=
  Iff.rfl

/-- Characterization of `HasUniformSecondMomentTensor`. -/
@[simp, grind =] theorem hasUniformSecondMomentTensor_iff {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    HasUniformSecondMomentTensor n μ ↔
      ∀ i j : Fin n, ∫ x : EuclideanSpace ℝ (Fin n), x i * x j ∂μ =
        if i = j then (1 : ℝ) / (2 * (n : ℝ) + 2) else 0 := Iff.rfl

private lemma coord_sq_le_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    x i ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ i)
private lemma abs_coord_mul_le_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    |x i * x j| ≤ ‖x‖ ^ 2 := by
  rw [abs_mul]
  have h1 := two_mul_le_add_sq |x i| |x j|
  rw [sq_abs, sq_abs] at h1
  linarith [coord_sq_le_norm_sq x i, coord_sq_le_norm_sq x j]
private lemma integrable_coord_mul_of_norm_sq {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (h2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) μ) (i j : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j) μ :=
  h2.mono' (by fun_prop) (.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]; exact abs_coord_mul_le_norm_sq x i j)
private lemma integrable_norm_sq_mul_coord_of_norm_four {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (h4 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 4) μ) (i : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 * x i) μ := by
  have h4' : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ (4 : ℝ)) μ := by
    simpa only [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] using h4
  have h3 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 3) μ := by
    simpa only [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] using
      integrable_norm_rpow_of_le (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4) h4'
  refine h3.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hxi : |x i| ≤ ‖x‖ :=
    abs_le.mpr (abs_le_of_sq_le_sq' (coord_sq_le_norm_sq x i) (norm_nonneg x))
  calc ‖x‖ ^ 2 * |x i| ≤ ‖x‖ ^ 2 * ‖x‖ := mul_le_mul_of_nonneg_left hxi (sq_nonneg _)
    _ = ‖x‖ ^ 3 := by ring
private lemma integral_coord_eq_zero_of_isCentered {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : IsCentered μ) (i : Fin n) :
    ∫ x, x i ∂μ = 0 := by
  have h1 : ∫ x, (EuclideanSpace.proj i) x ∂μ = (EuclideanSpace.proj i) (∫ x, x ∂μ) :=
    (EuclideanSpace.proj i).integral_comp_comm hc.integrable_id
  rwa [hc.integral_eq_zero, map_zero] at h1
private lemma integral_norm_sq_eq_sum_diag {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (h2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) μ) :
    ∫ x, ‖x‖ ^ 2 ∂μ = ∑ i : Fin n, ∫ x, x i * x i ∂μ := by
  simp_rw [EuclideanSpace.real_norm_sq_eq, sq]
  exact integral_finsetSum Finset.univ fun i _ ↦ integrable_coord_mul_of_norm_sq h2 i i

/-- Trace identity: any measure with finite second moment and `HasUniformSecondMomentTensor n μ`
has second moment $\int \|x\|^2\,d\mu(x) = n / (2n + 2)$. -/
theorem HasUniformSecondMomentTensor.integral_norm_sq {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : HasUniformSecondMomentTensor n μ)
    (h2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) μ) :
    ∫ x, ‖x‖ ^ 2 ∂μ = (n : ℝ) / (2 * (n : ℝ) + 2) := by
  rw [integral_norm_sq_eq_sum_diag h2]
  simp_rw [hasUniformSecondMomentTensor_iff.mp h]
  simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exact quartic-quadratic energy formula for centered probability measures with finite fourth
moment at $(\alpha, \beta) = (4, 2)$. -/
theorem interactionEnergy_four_two_eq_of_isCentered {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : IsCentered μ)
    (h4 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 4) μ) :
    interactionEnergy (interactionKernel 4 2) μ =
      (((1 / 4 : ℝ) * (∫ x, ‖x‖ ^ 4 ∂μ + (∫ x, ‖x‖ ^ 2 ∂μ) ^ 2 +
          2 * ∑ i : Fin n, ∑ j : Fin n, (∫ x, x i * x j ∂μ) ^ 2) -
        (1 / 2 : ℝ) * ∫ x, ‖x‖ ^ 2 ∂μ : ℝ) : EReal) := by
  have := hc.isProbabilityMeasure
  have h4_rpow : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ (4 : ℝ)) μ := by
    simpa only [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] using h4
  have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) μ := by
    simpa only [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] using
      integrable_norm_rpow_of_le (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4) h4_rpow
  have hprod_int := integrable_interactionKernel_prod_of_moments
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 4) h4_rpow h4_rpow
  rw [interactionEnergy_of_integrable hprod_int]
  congr 1
  have hcoord_int (i : Fin n) : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) μ := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).integrable_comp hc.integrable_id
  have h4_expand (x y : EuclideanSpace ℝ (Fin n)) :
      ‖x - y‖ ^ 4 =
        ‖x‖ ^ 4 + ‖y‖ ^ 4 + 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) -
          4 * ∑ i : Fin n, (‖x‖ ^ 2 * x i) * y i -
          4 * ∑ i : Fin n, x i * (‖y‖ ^ 2 * y i) +
          4 * ∑ i : Fin n, ∑ j : Fin n, (x i * x j) * (y i * y j) := by
    have h2xy : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ := by rw [norm_sub_sq_real]; ring
    have hinner : ⟪x, y⟫ = ∑ i : Fin n, x i * y i := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    have h4pow : ‖x - y‖ ^ 4 = (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2xy]
    have hsq : ⟪x, y⟫ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (x i * x j) * (y i * y j) := by
      rw [hinner, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hxy1 : ‖x‖ ^ 2 * ⟪x, y⟫ = ∑ i : Fin n, (‖x‖ ^ 2 * x i) * y i := by
      rw [hinner, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hxy2 : ‖y‖ ^ 2 * ⟪x, y⟫ = ∑ i : Fin n, x i * (‖y‖ ^ 2 * y i) := by
      rw [hinner, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    calc ‖x - y‖ ^ 4 = (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫) ^ 2 := h4pow
      _ = ‖x‖ ^ 4 + ‖y‖ ^ 4 + 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) -
            4 * (‖x‖ ^ 2 * ⟪x, y⟫) - 4 * (‖y‖ ^ 2 * ⟪x, y⟫) + 4 * ⟪x, y⟫ ^ 2 := by ring
      _ = _ := by rw [hxy1, hxy2, hsq]
  have h2_expand (x y : EuclideanSpace ℝ (Fin n)) :
      ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ∑ i : Fin n, x i * y i := by
    have hinner : ⟪x, y⟫ = ∑ i : Fin n, x i * y i := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    rw [norm_sub_sq_real, hinner]; ring
  have hk_eq : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      interactionKernel 4 2 (z.1 - z.2)) =
      fun z ↦ (‖z.1 - z.2‖ ^ 4) / 4 - (‖z.1 - z.2‖ ^ 2) / 2 := by
    ext z
    simp only [interactionKernel_apply, powerKernel_apply,
      show (4 : ℝ) = (4 : ℕ) by norm_num, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have i1 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖z.1‖ ^ 4) (μ.prod μ) := h4.comp_fst μ
  have i2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖z.2‖ ^ 4) (μ.prod μ) := h4.comp_snd μ
  have i3 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      2 * (‖z.1‖ ^ 2 * ‖z.2‖ ^ 2)) (μ.prod μ) := (h2.mul_prod h2).const_mul 2
  have i4 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      4 * ∑ i : Fin n, (‖z.1‖ ^ 2 * z.1 i) * z.2 i) (μ.prod μ) :=
    (integrable_finsetSum _ fun i _ ↦
      (integrable_norm_sq_mul_coord_of_norm_four h4 i).mul_prod (hcoord_int i)).const_mul 4
  have i5 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      4 * ∑ i : Fin n, z.1 i * (‖z.2‖ ^ 2 * z.2 i)) (μ.prod μ) :=
    (integrable_finsetSum _ fun i _ ↦
      (hcoord_int i).mul_prod (integrable_norm_sq_mul_coord_of_norm_four h4 i)).const_mul 4
  have i6 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      4 * ∑ i : Fin n, ∑ j : Fin n, (z.1 i * z.1 j) * (z.2 i * z.2 j)) (μ.prod μ) :=
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_coord_mul_of_norm_sq h2 i j).mul_prod
        (integrable_coord_mul_of_norm_sq h2 i j)).const_mul 4
  have j1 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖z.1‖ ^ 2) (μ.prod μ) := h2.comp_fst μ
  have j2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖z.2‖ ^ 2) (μ.prod μ) := h2.comp_snd μ
  have j3 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      2 * ∑ i : Fin n, z.1 i * z.2 i) (μ.prod μ) :=
    (integrable_finsetSum _ fun i _ ↦ (hcoord_int i).mul_prod (hcoord_int i)).const_mul 2
  have hint_4 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖z.1 - z.2‖ ^ 4) (μ.prod μ) := by
    simp_rw [h4_expand]; exact ((((i1.add i2).add i3).sub i4).sub i5).add i6
  have hint_2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖z.1 - z.2‖ ^ 2) (μ.prod μ) := by
    simp_rw [h2_expand]; exact (j1.add j2).sub j3
  have eval_4 : ∫ z, ‖z.1 - z.2‖ ^ 4 ∂(μ.prod μ) =
      2 * ∫ x, ‖x‖ ^ 4 ∂μ + 2 * (∫ x, ‖x‖ ^ 2 ∂μ) ^ 2 +
        4 * ∑ i : Fin n, ∑ j : Fin n, (∫ x, x i * x j ∂μ) ^ 2 := by
    have ha1 := integral_add i1 i2
    have ha2 := integral_add (i1.add i2) i3
    have hs1 := integral_sub ((i1.add i2).add i3) i4
    have hs2 := integral_sub (((i1.add i2).add i3).sub i4) i5
    have ha3 := integral_add ((((i1.add i2).add i3).sub i4).sub i5) i6
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2 hs1 hs2 ha3
    simp_rw [h4_expand]
    rw [ha3, hs2, hs1, ha2, ha1, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul,
      integral_finsetSum _ fun i _ ↦
        (integrable_norm_sq_mul_coord_of_norm_four h4 i).mul_prod (hcoord_int i),
      integral_finsetSum _ fun i _ ↦
        (hcoord_int i).mul_prod (integrable_norm_sq_mul_coord_of_norm_four h4 i),
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (integrable_coord_mul_of_norm_sq h2 i j).mul_prod
          (integrable_coord_mul_of_norm_sq h2 i j)]
    have e1 : ∫ z, ‖z.1‖ ^ 4 ∂(μ.prod μ) = ∫ x, ‖x‖ ^ 4 ∂μ := by
      rw [integral_prod _ i1]; simp [probReal_univ]
    have e2 : ∫ z, ‖z.2‖ ^ 4 ∂(μ.prod μ) = ∫ x, ‖x‖ ^ 4 ∂μ := by
      rw [integral_prod_symm _ i2]; simp [probReal_univ]
    have e3 : ∫ z, ‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 ∂(μ.prod μ) = (∫ x, ‖x‖ ^ 2 ∂μ) ^ 2 := by
      rw [integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
        (g := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) (μ := μ) (ν := μ), sq]
    have e4 (i : Fin n) : ∫ z, (‖z.1‖ ^ 2 * z.1 i) * z.2 i ∂(μ.prod μ) = 0 := by
      rw [integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 * x i)
        (g := fun y : EuclideanSpace ℝ (Fin n) ↦ y i) (μ := μ) (ν := μ),
        integral_coord_eq_zero_of_isCentered hc i, mul_zero]
    have e5 (i : Fin n) : ∫ z, z.1 i * (‖z.2‖ ^ 2 * z.2 i) ∂(μ.prod μ) = 0 := by
      rw [integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x i)
        (g := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 * y i) (μ := μ) (ν := μ),
        integral_coord_eq_zero_of_isCentered hc i, zero_mul]
    have e6 (i : Fin n) :
        ∫ z, ∑ j : Fin n, (z.1 i * z.1 j) * (z.2 i * z.2 j) ∂(μ.prod μ) =
          ∑ j : Fin n, (∫ x, x i * x j ∂μ) ^ 2 := by
      rw [integral_finsetSum _ fun j _ ↦
        (integrable_coord_mul_of_norm_sq h2 i j).mul_prod
          (integrable_coord_mul_of_norm_sq h2 i j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j)
        (g := fun y : EuclideanSpace ℝ (Fin n) ↦ y i * y j) (μ := μ) (ν := μ), sq]
    simp_rw [e1, e2, e3, e4, e5, e6, Finset.sum_const_zero, mul_zero, sub_zero]; ring
  have eval_2 : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(μ.prod μ) = 2 * ∫ x, ‖x‖ ^ 2 ∂μ := by
    have ha := integral_add j1 j2
    have hs := integral_sub (j1.add j2) j3
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha hs
    simp_rw [h2_expand]
    rw [hs, ha, integral_const_mul,
      integral_finsetSum _ fun i _ ↦ (hcoord_int i).mul_prod (hcoord_int i)]
    have f1 : ∫ z, ‖z.1‖ ^ 2 ∂(μ.prod μ) = ∫ x, ‖x‖ ^ 2 ∂μ := by
      rw [integral_prod _ j1]; simp [probReal_univ]
    have f2 : ∫ z, ‖z.2‖ ^ 2 ∂(μ.prod μ) = ∫ x, ‖x‖ ^ 2 ∂μ := by
      rw [integral_prod_symm _ j2]; simp [probReal_univ]
    have f3 (i : Fin n) : ∫ z, z.1 i * z.2 i ∂(μ.prod μ) = 0 := by
      rw [integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x i)
        (g := fun y : EuclideanSpace ℝ (Fin n) ↦ y i) (μ := μ) (ν := μ),
        integral_coord_eq_zero_of_isCentered hc i, mul_zero]
    simp_rw [f1, f2, f3, Finset.sum_const_zero, mul_zero, sub_zero]; ring
  rw [hk_eq, integral_sub (hint_4.div_const 4) (hint_2.div_const 2), integral_div, integral_div,
    eval_4, eval_2]; ring

private lemma quartic_energy_sum_of_squares {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hc : IsCentered μ) (h4 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 4) μ) :
    let Rsq : ℝ := (n : ℝ) / (2 * (n : ℝ) + 2)
    let c : ℝ := (1 : ℝ) / (2 * (n : ℝ) + 2)
    (1 / 4 : ℝ) * (∫ x, ‖x‖ ^ 4 ∂μ + (∫ x, ‖x‖ ^ 2 ∂μ) ^ 2 +
        2 * ∑ i : Fin n, ∑ j : Fin n, (∫ x, x i * x j ∂μ) ^ 2) -
      (1 / 2 : ℝ) * ∫ x, ‖x‖ ^ 2 ∂μ =
    -(n : ℝ) / (8 * ((n : ℝ) + 1)) +
      (1 / 4 : ℝ) * ∫ x, (‖x‖ ^ 2 - Rsq) ^ 2 ∂μ +
      (1 / 4 : ℝ) * (∫ x, ‖x‖ ^ 2 ∂μ - Rsq) ^ 2 +
      (1 / 2 : ℝ) * ∑ i : Fin n, (∫ x, x i * x i ∂μ - c) ^ 2 +
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (∫ x, x i * x j ∂μ) ^ 2 := by
  intro Rsq c
  have := hc.isProbabilityMeasure
  have h4_rpow : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ (4 : ℝ)) μ := by
    simpa only [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] using h4
  have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) μ := by
    simpa only [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] using
      integrable_norm_rpow_of_le (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4) h4_rpow
  have hrad_int : ∫ x, (‖x‖ ^ 2 - Rsq) ^ 2 ∂μ =
      (∫ x, ‖x‖ ^ 4 ∂μ) - 2 * Rsq * (∫ x, ‖x‖ ^ 2 ∂μ) + Rsq ^ 2 := by
    have hpt (x : EuclideanSpace ℝ (Fin n)) :
        (‖x‖ ^ 2 - Rsq) ^ 2 = ‖x‖ ^ 4 - 2 * Rsq * ‖x‖ ^ 2 + Rsq ^ 2 := by ring
    simp_rw [hpt]
    have ha := integral_add (h4.sub (h2.const_mul (2 * Rsq))) (integrable_const (Rsq ^ 2))
    have hs := integral_sub h4 (h2.const_mul (2 * Rsq))
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha hs
    rw [ha, hs, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hdiag_sum : ∑ i : Fin n, (∫ x, x i * x i ∂μ - c) ^ 2 =
      (∑ i : Fin n, (∫ x, x i * x i ∂μ) ^ 2) - 2 * c * (∫ x, ‖x‖ ^ 2 ∂μ) + (n : ℝ) * c ^ 2 := by
    have hpt (i : Fin n) : (∫ x, x i * x i ∂μ - c) ^ 2 =
        (∫ x, x i * x i ∂μ) ^ 2 - 2 * c * (∫ x, x i * x i ∂μ) + c ^ 2 := by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← integral_norm_sq_eq_sum_diag h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hsplit_off : ∑ i : Fin n, ∑ j : Fin n, (∫ x, x i * x j ∂μ) ^ 2 =
      (∑ i : Fin n, (∫ x, x i * x i ∂μ) ^ 2) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (∫ x, x i * x j ∂μ) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.add_sum_erase Finset.univ
      (fun j ↦ (∫ x, x i * x j ∂μ) ^ 2) (Finset.mem_univ i)).symm
  rw [hrad_int, hdiag_sum, hsplit_off]; dsimp only [Rsq, c]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- Sharp lower bound on `interactionEnergy (interactionKernel 4 2)` over all centered probability
measures. -/
theorem interactionEnergy_four_two_ge_of_isCentered (n : ℕ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : IsCentered μ) :
    ((-(n : ℝ) / (8 * ((n : ℝ) + 1)) : ℝ) : EReal) ≤
      interactionEnergy (interactionKernel 4 2) μ := by
  have := hc.isProbabilityMeasure
  by_cases htop : interactionEnergy (interactionKernel 4 2) μ = ⊤
  · rw [htop]; exact le_top
  have hlt : interactionEnergy (interactionKernel 4 2) μ < ⊤ := lt_top_iff_ne_top.mpr htop
  have h4_rpow := integrable_norm_rpow_of_interactionEnergy_lt_top
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 4) hlt
  have h4 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 4) μ := by
    simpa only [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] using h4_rpow
  rw [interactionEnergy_four_two_eq_of_isCentered hc h4, EReal.coe_le_coe_iff,
    quartic_energy_sum_of_squares hc h4]
  have t1 : 0 ≤ (1 / 4 : ℝ) * ∫ x, (‖x‖ ^ 2 - (n : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 ∂μ :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
  have t2 : 0 ≤ (1 / 4 : ℝ) * (∫ x, ‖x‖ ^ 2 ∂μ - (n : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have t3 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n,
      (∫ x, x i * x i ∂μ - (1 : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have t4 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      (∫ x, x i * x j ∂μ) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- `centeredUnitSimplexMeasure n` satisfies `HasUniformSecondMomentTensor n`. -/
theorem hasUniformSecondMomentTensor_centeredUnitSimplexMeasure (n : ℕ) :
    HasUniformSecondMomentTensor n (centeredUnitSimplexMeasure n) := by
  rw [hasUniformSecondMomentTensor_iff]
  intro k l
  rw [centeredUnitSimplexMeasure_def, show (n + 1 : ℝ≥0∞) = ((n + 1 : ℕ) : ℝ≥0∞) by push_cast; rfl,
    integral_uniformFinsetDirac]
  let b : Fin n → EuclideanSpace ℝ (Fin (n + 1)) := fun m ↦
    ((stdOrthonormalBasis ℝ (zeroSumHyperplane n))
      (finCongr (finrank_zeroSumHyperplane n).symm m) : EuclideanSpace ℝ (Fin (n + 1)))
  have hb_orth : Orthonormal ℝ b :=
    (stdOrthonormalBasis ℝ (zeroSumHyperplane n)).orthonormal.comp _
      (finCongr (finrank_zeroSumHyperplane n).symm).injective
  have hb_zero (m : Fin n) : ⟪b m, zeroSumOnesVec n⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp
      (stdOrthonormalBasis ℝ (zeroSumHyperplane n)
        (finCongr (finrank_zeroSumHyperplane n).symm m)).2
  have hcoord (m : Fin n) (i : Fin (n + 1)) :
      centeredUnitSimplexVertices n i m = (1 / Real.sqrt 2) * b m i := by
    dsimp only [centeredUnitSimplexVertices, zeroSumIso, b]
    simp only [PiLp.smul_apply, smul_eq_mul, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.piLpCongrLeft_apply]
    congr 1
    rw [Equiv.piCongrLeft'_apply, finCongr_symm]
    change ((stdOrthonormalBasis ℝ (zeroSumHyperplane n)).repr
      ⟨zeroSumProj n i, zeroSumProj_mem n i⟩)
      (finCongr (finrank_zeroSumHyperplane n).symm m) = b m i
    rw [OrthonormalBasis.repr_apply_apply, Submodule.coe_inner]
    change ⟪b m, zeroSumProj n i⟫ = b m i
    dsimp only [zeroSumProj]
    rw [inner_sub_right, inner_smul_right, hb_zero m, mul_zero, sub_zero,
      EuclideanSpace.inner_single_right]
    simp
  simp_rw [hcoord, smul_eq_mul]
  have hsum : ∑ i : Fin (n + 1), ((1 / Real.sqrt 2) * b k i) * ((1 / Real.sqrt 2) * b l i) =
      (1 / 2 : ℝ) * ⟪b k, b l⟫ := by
    have hterm (i : Fin (n + 1)) :
        ((1 / Real.sqrt 2) * b k i) * ((1 / Real.sqrt 2) * b l i) =
          (1 / 2 : ℝ) * (b l i * b k i) := by
      have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt zero_le_two]
      calc ((1 / Real.sqrt 2) * b k i) * ((1 / Real.sqrt 2) * b l i)
          = ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) * (b l i * b k i) := by ring
        _ = (1 / 2 : ℝ) * (b l i * b k i) := by rw [hsq]
    simp_rw [hterm, ← Finset.mul_sum, PiLp.inner_apply]; rfl
  rw [hsum]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte, real_inner_self_eq_norm_sq, hb_orth.1 k, one_pow, mul_one]
    push_cast
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · simp only [hkl, ↓reduceIte, hb_orth.2 hkl, mul_zero]

private def coordSignFlip {n : ℕ} (i : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun k ↦ if k = i then -x k else x k
  invFun x := WithLp.toLp 2 fun k ↦ if k = i then -x k else x k
  left_inv x := by ext k; dsimp only; split_ifs <;> simp
  right_inv x := by ext k; dsimp only; split_ifs <;> simp
  map_add' x y := by ext k; dsimp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by ext k; dsimp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (if k = i then -x k else x k) ^ 2 = x k ^ 2
    split_ifs <;> ring

private def coordSwapEquiv {n : ℕ} (i j : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun k ↦ x (Equiv.swap i j k)
  invFun x := WithLp.toLp 2 fun k ↦ x (Equiv.swap i j k)
  left_inv x := by ext k; simp
  right_inv x := by ext k; simp
  map_add' x y := by ext k; simp
  map_smul' c x := by ext k; simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    exact Equiv.sum_comp (Equiv.swap i j) fun k ↦ (x k) ^ 2

/-- The centered spherical shell of radius $\sqrt{n / (2n + 2)}$ satisfies
`HasUniformSecondMomentTensor n`. -/
theorem hasUniformSecondMomentTensor_sphericalShell (n : ℕ) [NeZero n] :
    HasUniformSecondMomentTensor n
      (sphericalShell n √((n : ℝ) / (2 * (n : ℝ) + 2))) := by
  let R : ℝ := √((n : ℝ) / (2 * (n : ℝ) + 2))
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := sphericalShell n R
  have hss : IsSphericallySymmetric μ := isSphericallySymmetric_sphericalShell n R
  have hsupp : HasCompactSupportMeasure μ := hasCompactSupportMeasure_sphericalShell n R
  rw [hasUniformSecondMomentTensor_iff]
  intro i j
  by_cases hij : i = j
  · subst hij
    have hswap (k : Fin n) : ∫ x, x k * x k ∂μ = ∫ x, x i * x i ∂μ := by
      conv_lhs => rw [← hss.map_eq (coordSwapEquiv i k)]
      rw [integral_map (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x k * x k)
        (coordSwapEquiv i k).continuous.measurable.aemeasurable (by fun_prop)]
      exact integral_congr_ae (.of_forall fun x ↦ by simp [coordSwapEquiv])
    have hsum : (n : ℝ) * ∫ x, x i * x i ∂μ = ∫ x, ‖x‖ ^ 2 ∂μ := by
      rw [integral_norm_sq_eq_sum_diag (hsupp.integrable_continuous (by fun_prop))]
      simp_rw [hswap]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnorm_sq : ∫ x, ‖x‖ ^ 2 ∂μ = (n : ℝ) / (2 * (n : ℝ) + 2) := by
      have hae : ∀ᵐ x ∂μ, ‖x‖ ^ 2 = (n : ℝ) / (2 * (n : ℝ) + 2) := by
        filter_upwards [mem_ae_iff.mpr (sphericalShell_compl_sphere_eq_zero n
          (Real.sqrt_nonneg _))] with x hx
        rw [mem_sphere_zero_iff_norm.mp hx, Real.sq_sqrt (by positivity)]
      rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    simp only [↓reduceIte]
    have hmul_eq : (n : ℝ) * ((1 : ℝ) / (2 * (n : ℝ) + 2)) = (n : ℝ) / (2 * (n : ℝ) + 2) := by
      ring
    exact mul_left_cancel₀ hn_pos.ne' (hsum.trans (hnorm_sq.trans hmul_eq.symm))
  · simp only [hij, ↓reduceIte]
    change ∫ x, x i * x j ∂μ = 0
    have hflip : ∫ x, x i * x j ∂μ = - ∫ x, x i * x j ∂μ := by
      conv_lhs => rw [← hss.map_eq (coordSignFlip i)]
      rw [integral_map (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j)
        (coordSignFlip i).continuous.measurable.aemeasurable (by fun_prop), ← integral_neg]
      exact integral_congr_ae (.of_forall fun x ↦ by simp [coordSignFlip, Ne.symm hij])
    linarith

private lemma interactionEnergy_four_two_eq_min_of_sphere_and_tensor {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : IsCentered μ)
    (hsphere : μ (sphere (0 : EuclideanSpace ℝ (Fin n)) √((n : ℝ) / (2 * (n : ℝ) + 2)))ᶜ = 0)
    (hten : HasUniformSecondMomentTensor n μ) :
    interactionEnergy (interactionKernel 4 2) μ =
      ((-(n : ℝ) / (8 * ((n : ℝ) + 1)) : ℝ) : EReal) := by
  have := hc.isProbabilityMeasure
  let R : ℝ := √((n : ℝ) / (2 * (n : ℝ) + 2))
  let Rsq : ℝ := (n : ℝ) / (2 * (n : ℝ) + 2)
  let c : ℝ := (1 : ℝ) / (2 * (n : ℝ) + 2)
  have hRsq : R ^ 2 = Rsq := Real.sq_sqrt (by positivity)
  have hsupp : HasCompactSupportMeasure μ :=
    hasCompactSupportMeasure_iff_exists_isCompact.mpr
      ⟨inferInstance, sphere 0 R, isCompact_sphere 0 R, hsphere⟩
  have h4 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 4) μ :=
    hsupp.integrable_continuous (by fun_prop)
  have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) μ :=
    hsupp.integrable_continuous (by fun_prop)
  rw [interactionEnergy_four_two_eq_of_isCentered hc h4, quartic_energy_sum_of_squares hc h4]
  have hae_r : ∀ᵐ x ∂μ, (‖x‖ ^ 2 - Rsq) ^ 2 = 0 := by
    filter_upwards [mem_ae_iff.mpr hsphere] with x hx
    rw [mem_sphere_zero_iff_norm.mp hx, hRsq, sub_self, sq, zero_mul]
  rw [integral_congr_ae hae_r, integral_zero, hten.integral_norm_sq h2]
  have hdiag_0 : ∑ i : Fin n, (∫ x, x i * x i ∂μ - c) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hasUniformSecondMomentTensor_iff.mp hten i i]; simp [c]
  have hoff_0 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (∫ x, x i * x j ∂μ) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
      simp [hasUniformSecondMomentTensor_iff.mp hten i j, Ne.symm (Finset.ne_of_mem_erase hj)]
  rw [hdiag_0, hoff_0]; congr 1; ring

/-- Characterization of centered global minimizers at $(\alpha, \beta) = (4, 2)$: concentration
on the sphere of radius $\sqrt{n / (2n + 2)}$ together with `HasUniformSecondMomentTensor n μ`. -/
theorem isGlobalMinimizer_centered_four_two_iff {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : IsCentered μ) :
    IsGlobalMinimizer (interactionKernel 4 2) {ν | IsCentered ν} μ ↔
      μ (sphere (0 : EuclideanSpace ℝ (Fin n)) √((n : ℝ) / (2 * (n : ℝ) + 2)))ᶜ = 0 ∧
        HasUniformSecondMomentTensor n μ := by
  have := hc.isProbabilityMeasure
  let R : ℝ := √((n : ℝ) / (2 * (n : ℝ) + 2))
  let Rsq : ℝ := (n : ℝ) / (2 * (n : ℝ) + 2)
  let c : ℝ := (1 : ℝ) / (2 * (n : ℝ) + 2)
  have hRsq : R ^ 2 = Rsq := Real.sq_sqrt (by positivity)
  have hmin_val_simp : interactionEnergy (interactionKernel 4 2) (centeredUnitSimplexMeasure n) =
      ((-(n : ℝ) / (8 * ((n : ℝ) + 1)) : ℝ) : EReal) :=
    interactionEnergy_four_two_eq_min_of_sphere_and_tensor (isCentered_centeredUnitSimplexMeasure n)
      (centeredUnitSimplexMeasure_compl_sphere_eq_zero n)
      (hasUniformSecondMomentTensor_centeredUnitSimplexMeasure n)
  constructor
  · intro hmin
    have hle := hmin.le (isCentered_centeredUnitSimplexMeasure n)
    have hge := interactionEnergy_four_two_ge_of_isCentered n hc
    rw [hmin_val_simp] at hle
    have heq : interactionEnergy (interactionKernel 4 2) μ =
        ((-(n : ℝ) / (8 * ((n : ℝ) + 1)) : ℝ) : EReal) := le_antisymm hle hge
    have hlt : interactionEnergy (interactionKernel 4 2) μ < ⊤ := by
      rw [heq]; exact EReal.coe_lt_top _
    have h4 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 4) μ := by
      simpa only [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] using
        integrable_norm_rpow_of_interactionEnergy_lt_top
          (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 4) hlt
    rw [interactionEnergy_four_two_eq_of_isCentered hc h4, EReal.coe_eq_coe_iff,
      quartic_energy_sum_of_squares hc h4] at heq
    have t1 : 0 ≤ (1 / 4 : ℝ) * ∫ x, (‖x‖ ^ 2 - Rsq) ^ 2 ∂μ :=
      mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
    have t2 : 0 ≤ (1 / 4 : ℝ) * (∫ x, ‖x‖ ^ 2 ∂μ - Rsq) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    have t3 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, (∫ x, x i * x i ∂μ - c) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have t4 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (∫ x, x i * x j ∂μ) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have ht1_0 : ∫ x, (‖x‖ ^ 2 - Rsq) ^ 2 ∂μ = 0 := by linarith
    have ht3_0 : ∑ i : Fin n, (∫ x, x i * x i ∂μ - c) ^ 2 = 0 := by linarith
    have ht4_0 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (∫ x, x i * x j ∂μ) ^ 2 = 0 := by linarith
    refine ⟨?_, hasUniformSecondMomentTensor_iff.mpr fun i j ↦ ?_⟩
    · have h4_rpow : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ (4 : ℝ)) μ := by
        simpa only [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] using h4
      have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) μ := by
        simpa only [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] using
          integrable_norm_rpow_of_le (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4) h4_rpow
      have hsq_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ 2 - Rsq) ^ 2) μ := by
        have hpt (x : EuclideanSpace ℝ (Fin n)) :
            (‖x‖ ^ 2 - Rsq) ^ 2 = ‖x‖ ^ 4 - 2 * Rsq * ‖x‖ ^ 2 + Rsq ^ 2 := by ring
        simp_rw [hpt]
        exact (h4.sub (h2.const_mul (2 * Rsq))).add (integrable_const _)
      have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hsq_int).mp
        ht1_0
      rw [Filter.EventuallyEq, ae_iff] at hae
      refine measure_mono_null (fun x hx ↦ ?_) hae
      simp only [mem_compl_iff, mem_sphere_zero_iff_norm] at hx
      change (‖x‖ ^ 2 - Rsq) ^ 2 ≠ 0
      intro h0
      have hnorm_sq : ‖x‖ ^ 2 = R ^ 2 := by
        rw [hRsq]; exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
      exact hx ((sq_eq_sq₀ (norm_nonneg x) (Real.sqrt_nonneg _)).mp hnorm_sq)
    · by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp ht3_0 i (Finset.mem_univ i)))
      · simp only [hij, ↓reduceIte]
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp ht4_0 i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩))
  · rintro ⟨hsphere, hten⟩
    have hE := interactionEnergy_four_two_eq_min_of_sphere_and_tensor hc hsphere hten
    refine isGlobalMinimizer_iff.mpr ⟨hc, fun ν hν ↦ ?_⟩
    rw [hE]; exact interactionEnergy_four_two_ge_of_isCentered n hν

/-- Support-inclusion form of the centered global minimizer characterization at
$(\alpha, \beta) = (4, 2)$. -/
theorem isGlobalMinimizer_centered_four_two_iff_support {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : IsCentered μ) :
    IsGlobalMinimizer (interactionKernel 4 2) {ν | IsCentered ν} μ ↔
      μ.support ⊆ sphere (0 : EuclideanSpace ℝ (Fin n)) √((n : ℝ) / (2 * (n : ℝ) + 2)) ∧
        HasUniformSecondMomentTensor n μ := by
  have := hc.isProbabilityMeasure
  rw [isGlobalMinimizer_centered_four_two_iff hc]
  refine ⟨fun ⟨h0, hten⟩ ↦ ⟨Measure.support_subset_of_isClosed isClosed_sphere h0, hten⟩,
    fun ⟨hsub, hten⟩ ↦ ⟨measure_mono_null (compl_subset_compl.mpr hsub)
      Measure.measure_compl_support, hten⟩⟩

/-- Both `centeredUnitSimplexMeasure n` and `sphericalShell n √(n / (2n + 2))` attain the
centered global minimum energy `-n / (8 * (n + 1))` at $(\alpha, \beta) = (4, 2)$. -/
theorem exists_centeredUnitSimplex_and_sphericalShell_four_two_min (n : ℕ) [NeZero n] :
    IsGlobalMinimizer (interactionKernel 4 2) {ν | IsCentered ν} (centeredUnitSimplexMeasure n) ∧
      IsGlobalMinimizer (interactionKernel 4 2) {ν | IsCentered ν}
        (sphericalShell n √((n : ℝ) / (2 * (n : ℝ) + 2))) ∧
      interactionEnergy (interactionKernel 4 2) (centeredUnitSimplexMeasure n) =
        ((-(n : ℝ) / (8 * ((n : ℝ) + 1)) : ℝ) : EReal) ∧
      interactionEnergy (interactionKernel 4 2)
        (sphericalShell n √((n : ℝ) / (2 * (n : ℝ) + 2))) =
        ((-(n : ℝ) / (8 * ((n : ℝ) + 1)) : ℝ) : EReal) :=
  ⟨(isGlobalMinimizer_centered_four_two_iff (isCentered_centeredUnitSimplexMeasure n)).mpr
      ⟨centeredUnitSimplexMeasure_compl_sphere_eq_zero n,
        hasUniformSecondMomentTensor_centeredUnitSimplexMeasure n⟩,
    (isGlobalMinimizer_centered_four_two_iff (isCentered_sphericalShell n _)).mpr
      ⟨sphericalShell_compl_sphere_eq_zero n (Real.sqrt_nonneg _),
        hasUniformSecondMomentTensor_sphericalShell n⟩,
    interactionEnergy_four_two_eq_min_of_sphere_and_tensor (isCentered_centeredUnitSimplexMeasure n)
      (centeredUnitSimplexMeasure_compl_sphere_eq_zero n)
      (hasUniformSecondMomentTensor_centeredUnitSimplexMeasure n),
    interactionEnergy_four_two_eq_min_of_sphere_and_tensor (isCentered_sphericalShell n _)
      (sphericalShell_compl_sphere_eq_zero n (Real.sqrt_nonneg _))
      (hasUniformSecondMomentTensor_sphericalShell n)⟩

/-- In dimension $n \ge 2$, `centeredUnitSimplexMeasure n` provides a non-shell centered global
minimizer at $(\alpha, \beta) = (4, 2)$. -/
theorem exists_non_shell_isGlobalMinimizer_centered_four_two (n : ℕ) (hn : 2 ≤ n) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
      IsGlobalMinimizer (interactionKernel 4 2) {ν | IsCentered ν} μ ∧
        ∀ R : ℝ, μ ≠ sphericalShell n R := by
  have _ : NeZero n := ⟨by omega⟩
  exact ⟨centeredUnitSimplexMeasure n,
    (exists_centeredUnitSimplex_and_sphericalShell_four_two_min n).1,
    centeredUnitSimplexMeasure_ne_sphericalShell n hn⟩

end QuarticEndpoint

end Papers.arxiv_2107_11718
