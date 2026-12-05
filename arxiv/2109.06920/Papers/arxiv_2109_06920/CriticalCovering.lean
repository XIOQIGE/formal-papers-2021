module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Altavilla, Samuele Mongodi, "Slice
   regular functions as covering maps and global $\star$-roots", arXiv:2109.06920,
   https://arxiv.org/abs/2109.06920, DOI: https://doi.org/10.1007/s12220-022-00945-9. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Papers.arxiv_2109_06920.CriticalDifferential

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2109_06920.CoveringHelpers
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Calculus.Sard.EqualDimension
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Critical Locus, Global Covering Maps, and Non-Degeneracy of Injective Slice Regular Maps

Section 3 (`\label{coversect}`, second part) of A. Altavilla and S. Mongodi, *Slice regular
functions as covering maps and global $\star$-roots* (`arXiv:2109.06920`): critical points
$C_0(f)$, critical values $C(f)$, singular locus $S(f)$, the global covering theorem outside the
singular locus (Theorem 3.4), and non-degeneracy of the real differential for injective slice
regular functions (Corollary 3.5).

## Main declarations

* `Papers.arxiv_2109_06920.criticalPoints`, `Papers.arxiv_2109_06920.criticalValues`,
  `Papers.arxiv_2109_06920.singularLocus`, `Papers.arxiv_2109_06920.IsFiniteMapOn`: critical
  points $C_0(f)$, critical values $C(f)$, singular locus $S(f)$, and finite maps on domains.
* `Papers.arxiv_2109_06920.isOpen_diff_singularLocus`,
  `Papers.arxiv_2109_06920.isOpen_image_diff_singularLocus`,
  `Papers.arxiv_2109_06920.isCoveringMap_restrict_compl_singularLocus`,
  `Papers.arxiv_2109_06920.isCoveringMap_restrict_compl_singularLocus_of_isFiniteMapOn`:
  Theorem 3.4 (`teoremacover`), showing that a proper (in particular, finite) slice regular map
  restricts to a covering map from $U \setminus S(f)$ onto the open set
  $f(U \setminus S(f)) \subseteq \mathbb{H} \setminus C(f)$.
* `Papers.arxiv_2109_06920.isInvertible_fderiv_of_injOn`: Corollary 3.5, proving that every
  injective slice regular function on $\mathrm{axialDomain}(U_0)$ has invertible real Fréchet
  differential at every point (both non-real and real).

## Source correspondence

`main_revised__2_.tex` (`\label{coversect}`): definitions of
$C_0(f)$, $C(f)$, $S(f)$, Theorem `\label{teoremacover}` (Theorem 3.4), and Corollary 3.5.
Formalization notes: None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Quaternion RealInnerProductSpace

namespace Papers.arxiv_2109_06920

/-! ### 1. Critical points, critical values, and singular locus -/

section CriticalLocus

/-- The set of critical points $C_0(f) = \{q \in \mathrm{axialDomain}(U_0) \mid Df_q \text{ is
singular}\}$. -/
def criticalPoints (U₀ : Set ℂ) (f : ℍ → ℍ) : Set ℍ :=
  {q ∈ axialDomain U₀ | ¬ (fderiv ℝ f q).IsInvertible}

/-- Definitional unfolding of `criticalPoints`. -/
theorem criticalPoints_def (U₀ : Set ℂ) (f : ℍ → ℍ) :
    criticalPoints U₀ f = {q ∈ axialDomain U₀ | ¬ (fderiv ℝ f q).IsInvertible} := by
  rfl

@[simp, grind =]
theorem mem_criticalPoints_iff {U₀ : Set ℂ} {f : ℍ → ℍ} {q : ℍ} :
    q ∈ criticalPoints U₀ f ↔ q ∈ axialDomain U₀ ∧ ¬ (fderiv ℝ f q).IsInvertible := by
  rfl

/-- `criticalPoints U₀ f` is a subset of `axialDomain U₀`. -/
theorem criticalPoints_subset_axialDomain (U₀ : Set ℂ) (f : ℍ → ℍ) :
    criticalPoints U₀ f ⊆ axialDomain U₀ :=
  fun _ hq ↦ hq.1

/-- The set of critical values $C(f) = f(C_0(f))$. -/
def criticalValues (U₀ : Set ℂ) (f : ℍ → ℍ) : Set ℍ :=
  f '' criticalPoints U₀ f

/-- Definitional unfolding of `criticalValues`. -/
theorem criticalValues_def (U₀ : Set ℂ) (f : ℍ → ℍ) :
    criticalValues U₀ f = f '' criticalPoints U₀ f := by
  rfl

@[simp, grind =]
theorem mem_criticalValues_iff {U₀ : Set ℂ} {f : ℍ → ℍ} {p : ℍ} :
    p ∈ criticalValues U₀ f ↔ ∃ q ∈ criticalPoints U₀ f, f q = p := by
  rfl

/-- The singular locus $S(f) = \mathrm{axialDomain}(U_0) \cap f^{-1}(C(f))$. -/
def singularLocus (U₀ : Set ℂ) (f : ℍ → ℍ) : Set ℍ :=
  axialDomain U₀ ∩ f ⁻¹' criticalValues U₀ f

/-- Definitional unfolding of `singularLocus`. -/
theorem singularLocus_def (U₀ : Set ℂ) (f : ℍ → ℍ) :
    singularLocus U₀ f = axialDomain U₀ ∩ f ⁻¹' criticalValues U₀ f := by
  rfl

@[simp, grind =]
theorem mem_singularLocus_iff {U₀ : Set ℂ} {f : ℍ → ℍ} {q : ℍ} :
    q ∈ singularLocus U₀ f ↔ q ∈ axialDomain U₀ ∧ f q ∈ criticalValues U₀ f := by
  rfl

/-- Every critical point belongs to the singular locus. -/
theorem criticalPoints_subset_singularLocus (U₀ : Set ℂ) (f : ℍ → ℍ) :
    criticalPoints U₀ f ⊆ singularLocus U₀ f :=
  fun q hq ↦ ⟨hq.1, q, hq, rfl⟩

/-- The singular locus lies inside `axialDomain U₀`. -/
theorem singularLocus_subset_axialDomain (U₀ : Set ℂ) (f : ℍ → ℍ) :
    singularLocus U₀ f ⊆ axialDomain U₀ :=
  inter_subset_left

/-- Outside the singular locus, the real Fréchet derivative is invertible. -/
theorem isInvertible_fderiv_of_mem_diff_singularLocus {U₀ : Set ℂ} {f : ℍ → ℍ} {q : ℍ}
    (hq : q ∈ axialDomain U₀ \ singularLocus U₀ f) : (fderiv ℝ f q).IsInvertible := by
  by_contra hns
  exact hq.2 (criticalPoints_subset_singularLocus U₀ f ⟨hq.1, hns⟩)

/-- The image of $U \setminus S(f)$ avoids all critical values $C(f)$. -/
theorem image_diff_singularLocus_subset_compl_criticalValues (U₀ : Set ℂ) (f : ℍ → ℍ) :
    f '' (axialDomain U₀ \ singularLocus U₀ f) ⊆ (criticalValues U₀ f)ᶜ := by
  rintro p ⟨q, ⟨hqU, hqS⟩, rfl⟩ hpC
  exact hqS ⟨hqU, hpC⟩

/-- A map $f : U \to \mathbb{H}$ is a *finite map* on $U$ if its restriction to $U$ is proper and
every fiber in $U$ is finite. -/
def IsFiniteMapOn (U : Set ℍ) (f : ℍ → ℍ) : Prop :=
  IsProperMap (U.domRestrict f) ∧ ∀ p : ℍ, {q ∈ U | f q = p}.Finite

/-- Definitional unfolding of `IsFiniteMapOn`. -/
theorem isFiniteMapOn_def (U : Set ℍ) (f : ℍ → ℍ) :
    IsFiniteMapOn U f =
      (IsProperMap (U.domRestrict f) ∧ ∀ p : ℍ, {q ∈ U | f q = p}.Finite) := by
  rfl

@[simp, grind =]
theorem isFiniteMapOn_iff {U : Set ℍ} {f : ℍ → ℍ} :
    IsFiniteMapOn U f ↔ IsProperMap (U.domRestrict f) ∧ ∀ p : ℍ, {q ∈ U | f q = p}.Finite := by
  rfl

end CriticalLocus

/-! ### 2. Global covering map outside the singular locus -/

section CoveringTheorem

private lemma isOpen_setOf_isInvertible_quat :
    IsOpen {L : ℍ →L[ℝ] ℍ | L.IsInvertible} := by
  have heq : {L : ℍ →L[ℝ] ℍ | L.IsInvertible} = {L : ℍ →L[ℝ] ℍ | Function.Injective L} := by
    ext L
    rw [mem_ofPred_eq, mem_ofPred_eq, isInvertible_iff_ker_eq_bot, LinearMap.ker_eq_bot]
    rfl
  rw [heq]
  exact ContinuousLinearMap.isOpen_injective

/-- For a proper slice regular map, `criticalValues U₀ (induceSlice F)` is closed in $\mathbb{H}$.
-/
theorem isClosed_criticalValues {U₀ : Set ℂ} (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (hhol : IsHolomorphicStem U₀ F)
    (hprop : IsProperMap ((axialDomain U₀).domRestrict (induceSlice F))) :
    IsClosed (criticalValues U₀ (induceSlice F)) := by
  have hU_open : IsOpen (axialDomain U₀) := isOpen_axialDomain hopen hsym
  have hcd := contDiffOn_one_induceSlice hopen hsym hF hhol
  have hcont_fd : Continuous (fun q : axialDomain U₀ ↦ fderiv ℝ (induceSlice F) q.1) :=
    (hcd.continuousOn_fderiv_of_isOpen hU_open le_rfl).comp_continuous continuous_subtype_val
      fun q ↦ q.2
  have hC₀_closed : IsClosed (Subtype.val ⁻¹' criticalPoints U₀ (induceSlice F) :
      Set (axialDomain U₀)) := by
    have heq : (Subtype.val ⁻¹' criticalPoints U₀ (induceSlice F) : Set (axialDomain U₀)) =
        (fun q : axialDomain U₀ ↦ fderiv ℝ (induceSlice F) q.1) ⁻¹'
          {L : ℍ →L[ℝ] ℍ | L.IsInvertible}ᶜ := by
      ext ⟨q, hq⟩
      simp [hq]
    rw [heq]
    exact isOpen_setOf_isInvertible_quat.isClosed_compl.preimage hcont_fd
  have himg : ((axialDomain U₀).domRestrict (induceSlice F)) ''
      (Subtype.val ⁻¹' criticalPoints U₀ (induceSlice F)) =
      criticalValues U₀ (induceSlice F) := by
    ext p
    constructor
    · rintro ⟨⟨q, hqU⟩, hqC, rfl⟩; exact ⟨q, hqC, rfl⟩
    · rintro ⟨q, hqC, rfl⟩; exact ⟨⟨q, hqC.1⟩, hqC, rfl⟩
  rw [← himg]
  exact hprop.isClosedMap _ hC₀_closed

/-- For a proper slice regular map, $U \setminus S(f)$ is open in $\mathbb{H}$. -/
theorem isOpen_diff_singularLocus {U₀ : Set ℂ} (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (hhol : IsHolomorphicStem U₀ F)
    (hprop : IsProperMap ((axialDomain U₀).domRestrict (induceSlice F))) :
    IsOpen (axialDomain U₀ \ singularLocus U₀ (induceSlice F)) := by
  have hU_open : IsOpen (axialDomain U₀) := isOpen_axialDomain hopen hsym
  have hC_open : IsOpen (criticalValues U₀ (induceSlice F))ᶜ :=
    (isClosed_criticalValues hopen hsym hF hhol hprop).isOpen_compl
  have hcont : ContinuousOn (induceSlice F) (axialDomain U₀) :=
    (contDiffOn_one_induceSlice hopen hsym hF hhol).continuousOn
  have heq : axialDomain U₀ \ singularLocus U₀ (induceSlice F) =
      axialDomain U₀ ∩ (induceSlice F) ⁻¹' (criticalValues U₀ (induceSlice F))ᶜ := by
    ext q
    simp only [Set.mem_sdiff, mem_singularLocus_iff, mem_inter_iff, mem_preimage, mem_compl_iff]
    tauto
  rw [heq]
  exact hcont.isOpen_inter_preimage hU_open hC_open

/-- For a proper slice regular map, $\mathcal{I}(F)$ is a local homeomorphism on
$U \setminus S(f)$ and maps $U \setminus S(f)$ onto an open subset of $\mathbb{H}$. -/
theorem isOpen_image_diff_singularLocus {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hhol : IsHolomorphicStem U₀ F)
    (hprop : IsProperMap ((axialDomain U₀).domRestrict (induceSlice F))) :
    IsOpen (induceSlice F '' (axialDomain U₀ \ singularLocus U₀ (induceSlice F))) := by
  have hW_open := isOpen_diff_singularLocus hopen hsym hF hhol hprop
  have hcd : ContDiffOn ℝ 1 (induceSlice F)
      (axialDomain U₀ \ singularLocus U₀ (induceSlice F)) :=
    (contDiffOn_one_induceSlice hopen hsym hF hhol).mono Set.sdiff_subset
  have hloc := isLocalHomeomorphOn_of_contDiffOn_isInvertible hW_open hcd
    fun _ hq ↦ isInvertible_fderiv_of_mem_diff_singularLocus hq
  exact isOpen_image_of_isLocalHomeomorphOn hW_open hloc

/-- If the slice regular map $\mathcal{I}(F)$ is proper on $U = \mathrm{axialDomain}(U_0)$, then
its restriction from $U \setminus S(f)$ onto $f(U \setminus S(f))$ is a covering map. -/
theorem isCoveringMap_restrict_compl_singularLocus {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hhol : IsHolomorphicStem U₀ F)
    (hprop : IsProperMap ((axialDomain U₀).domRestrict (induceSlice F))) :
    IsCoveringMap
      ((Set.mapsTo_image (induceSlice F)
          (axialDomain U₀ \ singularLocus U₀ (induceSlice F))).restrict
        (induceSlice F)
        (axialDomain U₀ \ singularLocus U₀ (induceSlice F))
        (induceSlice F '' (axialDomain U₀ \ singularLocus U₀ (induceSlice F)))) := by
  set U := axialDomain U₀
  set f := induceSlice F
  set W := U \ singularLocus U₀ f
  set g : U → ℍ := U.domRestrict f
  set C₀ : Set U := Subtype.val ⁻¹' criticalPoints U₀ f
  have hU_open : IsOpen U := isOpen_axialDomain hopen hsym
  have hW_open : IsOpen W := isOpen_diff_singularLocus hopen hsym hF hhol hprop
  have hcd : ContDiffOn ℝ 1 f W :=
    (contDiffOn_one_induceSlice hopen hsym hF hhol).mono Set.sdiff_subset
  have hlocW : IsLocalHomeomorphOn f W :=
    isLocalHomeomorphOn_of_contDiffOn_isInvertible hW_open hcd
      fun _ hq ↦ isInvertible_fderiv_of_mem_diff_singularLocus hq
  have hg_imgC₀ : g '' C₀ = criticalValues U₀ f := by
    ext p
    constructor
    · rintro ⟨⟨q, hqU⟩, hqC, rfl⟩; exact ⟨q, hqC, rfl⟩
    · rintro ⟨q, hqC, rfl⟩; exact ⟨⟨q, hqC.1⟩, hqC, rfl⟩
  have hW_pre : (g ⁻¹' (g '' C₀))ᶜ = Subtype.val ⁻¹' W := by
    ext ⟨q, hqU⟩
    simp only [mem_compl_iff, mem_preimage, hg_imgC₀, Set.mem_sdiff, mem_singularLocus_iff, W, g]
    tauto
  have hg_loc : IsLocalHomeomorphOn g (g ⁻¹' (g '' C₀))ᶜ := by
    rw [hW_pre]
    exact hlocW.comp hU_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      fun _ h ↦ h
  have hcov_raw := isCoveringMap_restrict_compl_saturation (C₀ := C₀) hprop hg_loc
    (Set.mapsTo_image g (g ⁻¹' (g '' C₀))ᶜ)
  have himg_eq : g '' (g ⁻¹' (g '' C₀))ᶜ = f '' W := by
    rw [hW_pre]
    ext p
    constructor
    · rintro ⟨⟨q, hqU⟩, hqW, rfl⟩; exact ⟨q, hqW, rfl⟩
    · rintro ⟨q, hqW, rfl⟩; exact ⟨⟨q, hqW.1⟩, hqW, rfl⟩
  let eDom : W ≃ₜ ↑((g ⁻¹' (g '' C₀))ᶜ) :=
    { toFun := fun q ↦ ⟨⟨q.1, q.2.1⟩, hW_pre.symm ▸ q.2⟩
      invFun := fun q ↦ ⟨q.1.1, Set.mem_preimage.mp (hW_pre ▸ q.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let eCod : ↑(g '' (g ⁻¹' (g '' C₀))ᶜ) ≃ₜ ↑(f '' W) := Homeomorph.setCongr himg_eq
  have hcov_tr := (hcov_raw.comp_homeomorph eDom).homeomorph_comp eCod
  have hfun_eq :
      (Set.mapsTo_image f W).restrict f W (f '' W) =
        eCod ∘ ((Set.mapsTo_image g (g ⁻¹' (g '' C₀))ᶜ).restrict g _ _) ∘ eDom := by
    funext q
    apply Subtype.ext
    rfl
  rwa [← hfun_eq] at hcov_tr

/-- Finite-map form of the global covering theorem: if $\mathcal{I}(F)$ is a finite map on
$U = \mathrm{axialDomain}(U_0)$, then its restriction to $U \setminus S(f)$ is a covering map onto
the open subset $f(U \setminus S(f)) \subseteq \mathbb{H} \setminus C(f)$. -/
theorem isCoveringMap_restrict_compl_singularLocus_of_isFiniteMapOn {U₀ : Set ℂ}
    (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) (hhol : IsHolomorphicStem U₀ F)
    (hfin : IsFiniteMapOn (axialDomain U₀) (induceSlice F)) :
    IsCoveringMap
        ((Set.mapsTo_image (induceSlice F)
          (axialDomain U₀ \ singularLocus U₀ (induceSlice F))).restrict
          (induceSlice F)
          (axialDomain U₀ \ singularLocus U₀ (induceSlice F))
          (induceSlice F '' (axialDomain U₀ \ singularLocus U₀ (induceSlice F)))) ∧
      IsOpen (induceSlice F '' (axialDomain U₀ \ singularLocus U₀ (induceSlice F))) ∧
      induceSlice F '' (axialDomain U₀ \ singularLocus U₀ (induceSlice F)) ⊆
        (criticalValues U₀ (induceSlice F))ᶜ :=
  ⟨isCoveringMap_restrict_compl_singularLocus hopen hsym hF hhol hfin.1,
   isOpen_image_diff_singularLocus hopen hsym hF hhol hfin.1,
   image_diff_singularLocus_subset_compl_criticalValues U₀ (induceSlice F)⟩

end CoveringTheorem

/-! ### 3. Injective slice regular functions have invertible real differential -/

section InjectiveNonDegeneracy

private lemma differentiableAt_induceSlice {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hhol : IsHolomorphicStem U₀ F) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    DifferentiableAt ℝ (induceSlice F) q :=
  ((contDiffOn_one_induceSlice hopen hsym hF hhol).differentiableOn one_ne_zero).differentiableAt
    ((isOpen_axialDomain hopen hsym).mem_nhds hq)

private noncomputable def realProjQuatCLM : ℍ →L[ℝ] ℍ :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ (q.re : ℍ)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun r q ↦ by
        simp only [Quaternion.re_smul, RingHom.id_apply, smul_eq_mul, Quaternion.coe_mul,
          Quaternion.coe_mul_eq_smul] }
    1 (fun q ↦ by
      change ‖(q.re : ℍ)‖ ≤ 1 * ‖q‖
      rw [one_mul, Quaternion.norm_coe, Real.norm_eq_abs]
      have hsq : q.re ^ 2 ≤ ‖q‖ ^ 2 := by
        have hns : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
          rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        linarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg q)))

private lemma addHaar_criticalValues_eq_zero (m : MeasurableSpace ℍ) (hm : @BorelSpace ℍ _ m)
    (ν : @Measure ℍ m) (hν : @Measure.IsAddHaarMeasure ℍ _ _ m ν)
    {U₀ : Set ℂ} (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (hhol : IsHolomorphicStem U₀ F) :
    ν (criticalValues U₀ (induceSlice F)) = 0 := by
  let _ := m; let _ := hm; let _ := hν
  refine TauCeti.addHaar_image_eq_zero_of_not_surjective_fderivWithin ν rfl
    (fun q hq ↦
      (differentiableAt_induceSlice hopen hsym hF hhol hq.1).hasFDerivAt.hasFDerivWithinAt)
    (fun q hq hsurj ↦ hq.2 ?_)
  rw [isInvertible_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  exact LinearMap.injective_iff_surjective.mpr hsurj

private lemma addHaar_image_realAxis_eq_zero (m : MeasurableSpace ℍ) (hm : @BorelSpace ℍ _ m)
    (ν : @Measure ℍ m) (hν : @Measure.IsAddHaarMeasure ℍ _ _ m ν)
    {U₀ : Set ℂ} (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (hhol : IsHolomorphicStem U₀ F) :
    ν (induceSlice F '' {q ∈ axialDomain U₀ | q.im = 0}) = 0 := by
  let _ := m; let _ := hm; let _ := hν
  let S : Set ℍ := {q : ℍ | (q.re : ℂ) ∈ U₀}
  let g : ℍ → ℍ := fun q ↦ induceSlice F (q.re : ℍ)
  have himg : g '' S = induceSlice F '' {q ∈ axialDomain U₀ | q.im = 0} := by
    ext p
    constructor
    · rintro ⟨q, hqS, rfl⟩
      refine ⟨(q.re : ℍ), ⟨?_, by simp⟩, rfl⟩
      exact ⟨(q.re : ℂ), hqS, ⟨0, 1, 0, 0⟩, Quaternion.imI_mem_imaginaryUnitSphere, by simp⟩
    · rintro ⟨q, ⟨hqU, hqim⟩, rfl⟩
      have hq_eq : q = (q.re : ℍ) := by
        conv_lhs => rw [← Quaternion.re_add_im q, hqim, add_zero]
      have hqS : q ∈ S := by
        have hz := (mem_axialDomain_iff_re_norm_im hsym).mp hqU
        have hceq : (⟨q.re, ‖q.im‖⟩ : ℂ) = (q.re : ℂ) := by apply Complex.ext <;> simp [hqim]
        rwa [hceq] at hz
      refine ⟨q, hqS, ?_⟩
      change induceSlice F (q.re : ℍ) = induceSlice F q
      rw [← hq_eq]
  rw [← himg]
  refine TauCeti.addHaar_image_eq_zero_of_not_surjective_fderivWithin ν rfl
    (f' := fun q ↦ (fderiv ℝ (induceSlice F) (q.re : ℍ)).comp realProjQuatCLM)
    (fun q hq ↦ ?_) (fun q _ hsurj ↦ ?_)
  · have hqU : (q.re : ℍ) ∈ axialDomain U₀ :=
      ⟨(q.re : ℂ), hq, ⟨0, 1, 0, 0⟩, Quaternion.imI_mem_imaginaryUnitSphere, by simp⟩
    have hf := (differentiableAt_induceSlice hopen hsym hF hhol hqU).hasFDerivAt
    exact (hf.comp q realProjQuatCLM.hasFDerivAt).hasFDerivWithinAt
  · have hinj : Function.Injective
        (((fderiv ℝ (induceSlice F) (q.re : ℍ)).comp realProjQuatCLM).toLinearMap) :=
      LinearMap.injective_iff_surjective.mpr hsurj
    have h0 : ((fderiv ℝ (induceSlice F) (q.re : ℍ)).comp realProjQuatCLM) ⟨0, 1, 0, 0⟩ =
        ((fderiv ℝ (induceSlice F) (q.re : ℍ)).comp realProjQuatCLM) 0 := by
      simp [realProjQuatCLM]
    have hne : (⟨0, 1, 0, 0⟩ : ℍ) ≠ 0 :=
      Quaternion.ne_zero_of_mem_imaginaryUnitSphere Quaternion.imI_mem_imaginaryUnitSphere
    exact hne (hinj h0)

private lemma tendstoUniformlyOn_phiZq_comp {U₀ : Set ℂ}
    {F : ℂ → ℍ[ℂ]} (hhol : IsHolomorphicStem U₀ F) {K : Set ℂ}
    (hK_comp : IsCompact K) (hK_sub : K ⊆ U₀) (p₀ : ℍ) :
    TendstoUniformlyOn (fun p' z ↦ phiZq p' (F z)) (fun z ↦ phiZq p₀ (F z)) (𝓝 p₀) K := by
  have hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) K :=
    (hhol.continuousOn).mono hK_sub
  obtain ⟨M, hM_pos, hM⟩ : ∃ M > 0, ∀ z ∈ K, ‖phiLinearEquiv (F z)‖ ≤ M := by
    by_cases hKe : K.Nonempty
    · obtain ⟨z₀, _, hz₀_max⟩ := hK_comp.exists_isMaxOn hKe hF_cont.norm
      exact ⟨‖phiLinearEquiv (F z₀)‖ + 1, by positivity, fun z hz ↦
        (hz₀_max hz).trans (by linarith)⟩
    · rw [not_nonempty_iff_eq_empty] at hKe
      exact ⟨1, zero_lt_one, fun _ hz ↦ (hKe ▸ hz).elim⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set C : ℝ := 4 * (2 * M + 2 * ‖p₀‖ + 1)
  have hC_pos : 0 < C := by positivity
  set δ : ℝ := min 1 (ε / C)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hC_pos)
  filter_upwards [Metric.ball_mem_nhds p₀ hδ_pos] with p' hp' z hz
  have hdist_lt : ‖p₀ - p'‖ < δ := by
    rw [← dist_eq_norm, dist_comm]; exact Metric.mem_ball.mp hp'
  have hdist_lt1 : ‖p₀ - p'‖ < 1 := lt_of_lt_of_le hdist_lt (min_le_left _ _)
  have hdist_ltε : ‖p₀ - p'‖ < ε / C := lt_of_lt_of_le hdist_lt (min_le_right _ _)
  have hp'_le : ‖p'‖ ≤ ‖p₀‖ + 1 := by
    have htri := norm_sub_le p₀ (p₀ - p')
    rw [sub_sub_cancel] at htri
    linarith
  have hcoord_le (q : ℍ) (h : Fin 4) : ‖phiLinearEquiv (Quaternion.toComplex q) h‖ ≤ ‖q‖ := by
    have hns : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = ‖q‖ ^ 2 := by
      simpa only [← sq] using
        (Quaternion.normSq_def' q).symm.trans (Quaternion.normSq_eq_norm_mul_self q)
    have hle (x : ℝ) (hx : x ^ 2 ≤ ‖q‖ ^ 2) : ‖(x : ℂ)‖ ≤ ‖q‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hx (norm_nonneg q))
    fin_cases h
    · simpa using hle q.re (by linarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK])
    · simpa using hle q.imI (by linarith [sq_nonneg q.re, sq_nonneg q.imJ, sq_nonneg q.imK])
    · simpa using hle q.imJ (by linarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imK])
    · simpa using hle q.imK (by linarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ])
  rw [dist_eq_norm, phiZq_apply, phiZq_apply, ← Finset.sum_sub_distrib]
  have hterm_le (h : Fin 4) :
      ‖(phiLinearEquiv (F z) h - phiLinearEquiv (Quaternion.toComplex p₀) h) ^ 2 -
        (phiLinearEquiv (F z) h - phiLinearEquiv (Quaternion.toComplex p') h) ^ 2‖ ≤
      ‖p₀ - p'‖ * (2 * M + 2 * ‖p₀‖ + 1) := by
    have hfac : (phiLinearEquiv (F z) h - phiLinearEquiv (Quaternion.toComplex p₀) h) ^ 2 -
        (phiLinearEquiv (F z) h - phiLinearEquiv (Quaternion.toComplex p') h) ^ 2 =
        phiLinearEquiv (Quaternion.toComplex (p' - p₀)) h *
          (2 * phiLinearEquiv (F z) h - phiLinearEquiv (Quaternion.toComplex p₀) h -
            phiLinearEquiv (Quaternion.toComplex p') h) := by
      rw [map_sub, map_sub, Pi.sub_apply]; ring
    rw [hfac, norm_mul]
    have h1 : ‖phiLinearEquiv (Quaternion.toComplex (p' - p₀)) h‖ ≤ ‖p₀ - p'‖ := by
      simpa only [norm_sub_rev] using hcoord_le (p' - p₀) h
    have h2 : ‖2 * phiLinearEquiv (F z) h - phiLinearEquiv (Quaternion.toComplex p₀) h -
        phiLinearEquiv (Quaternion.toComplex p') h‖ ≤ 2 * M + 2 * ‖p₀‖ + 1 := by
      have hFz : ‖phiLinearEquiv (F z) h‖ ≤ M := (norm_le_pi_norm _ h).trans (hM z hz)
      calc ‖2 * phiLinearEquiv (F z) h - phiLinearEquiv (Quaternion.toComplex p₀) h -
              phiLinearEquiv (Quaternion.toComplex p') h‖
          ≤ ‖2 * phiLinearEquiv (F z) h - phiLinearEquiv (Quaternion.toComplex p₀) h‖ +
              ‖phiLinearEquiv (Quaternion.toComplex p') h‖ := norm_sub_le _ _
        _ ≤ ‖2 * phiLinearEquiv (F z) h‖ + ‖phiLinearEquiv (Quaternion.toComplex p₀) h‖ +
              ‖phiLinearEquiv (Quaternion.toComplex p') h‖ := by gcongr; exact norm_sub_le _ _
        _ = 2 * ‖phiLinearEquiv (F z) h‖ + ‖phiLinearEquiv (Quaternion.toComplex p₀) h‖ +
              ‖phiLinearEquiv (Quaternion.toComplex p') h‖ := by
              rw [norm_mul, Complex.norm_ofNat]
        _ ≤ 2 * M + ‖p₀‖ + ‖p'‖ := by
              linarith [hFz, hcoord_le p₀ h, hcoord_le p' h]
        _ ≤ 2 * M + 2 * ‖p₀‖ + 1 := by linarith
    exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
  calc ‖∑ h : Fin 4, ((phiLinearEquiv (F z) h - phiLinearEquiv (Quaternion.toComplex p₀) h) ^ 2 -
          (phiLinearEquiv (F z) h - phiLinearEquiv (Quaternion.toComplex p') h) ^ 2)‖
      ≤ ∑ h : Fin 4, ‖(phiLinearEquiv (F z) h - phiLinearEquiv (Quaternion.toComplex p₀) h) ^ 2 -
          (phiLinearEquiv (F z) h - phiLinearEquiv (Quaternion.toComplex p') h) ^ 2‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _h : Fin 4, (‖p₀ - p'‖ * (2 * M + 2 * ‖p₀‖ + 1)) :=
        Finset.sum_le_sum fun h _ ↦ hterm_le h
    _ = ‖p₀ - p'‖ * C := by simp [C]; ring
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hdist_ltε hC_pos
    _ = ε := div_mul_cancel₀ ε hC_pos.ne'

private lemma sliceEvalC_ne_of_ne_same_halfPlane {w₁ w₂ : ℂ} (hne : w₁ ≠ w₂)
    (hsign : 0 < w₁.im * w₂.im) {J₁ J₂ : ℍ}
    (hJ₁ : J₁ ∈ Quaternion.imaginaryUnitSphere) (hJ₂ : J₂ ∈ Quaternion.imaginaryUnitSphere) :
    sliceEvalC w₁ J₁ ≠ sliceEvalC w₂ J₂ := by
  intro heq
  have hre : w₁.re = w₂.re := by
    have h := congrArg QuaternionAlgebra.re heq
    simpa only [sliceEvalC_eq_sliceEmbed, Quaternion.re_sliceEmbed hJ₁,
      Quaternion.re_sliceEmbed hJ₂] using h
  have habs : |w₁.im| = |w₂.im| := by
    have h := congrArg (fun q : ℍ ↦ ‖q.im‖) heq
    simp only [sliceEvalC_eq_sliceEmbed, Quaternion.im_sliceEmbed hJ₁,
      Quaternion.im_sliceEmbed hJ₂, norm_smul, hJ₁.2, hJ₂.2, mul_one, Real.norm_eq_abs] at h
    exact h
  have him : w₁.im = w₂.im := by
    rcases abs_eq_abs.mp habs with h | h
    · exact h
    · exfalso; rw [h] at hsign; nlinarith [sq_nonneg w₂.im]
  exact hne (Complex.ext hre him)

private lemma exists_mem_ball_notMem_null {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (ν : Measure E) [ν.IsOpenPosMeasure] {p₀ : E} {ε : ℝ} (hε : 0 < ε)
    {N : Set E} (hN : ν N = 0) : ∃ p' ∈ ball p₀ ε, p' ∉ N := by
  by_contra hall
  push Not at hall
  have hsub : ball p₀ ε ⊆ N := hall
  have hzero : ν (ball p₀ ε) = 0 := measure_mono_null hsub hN
  exact (Metric.measure_ball_pos ν p₀ hε).ne' hzero

private lemma finsum_ball_eq_single_at_center {g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hg_an : AnalyticOnNhd ℂ g (closedBall c r))
    (hne : ∀ w ∈ closedBall c r, w ≠ c → g w ≠ 0) :
    (∑ᶠ w ∈ ball c r, analyticOrderNatAt g w) = analyticOrderNatAt g c := by
  have hzero : ∀ w : ℂ, w ≠ c → (∑ᶠ (_ : w ∈ ball c r), analyticOrderNatAt g w) = 0 := by
    intro w hw
    by_cases hmem : w ∈ ball c r
    · have hord0 : analyticOrderAt g w = 0 :=
        (hg_an w (ball_subset_closedBall hmem)).analyticOrderAt_eq_zero.mpr
          (hne w (ball_subset_closedBall hmem) hw)
      simp only [hmem, finsum_true, analyticOrderNatAt, hord0, ENat.toNat_zero]
    · simp [hmem]
  rw [finsum_eq_single _ c hzero]
  simp [Metric.mem_ball_self hr]

private lemma analyticOrderAt_phiZq_ge_four_of_real_crit {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hhol : IsHolomorphicStem U₀ F) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ U₀)
    (hcrit : ¬ (fderiv ℝ (induceSlice F) (x₀ : ℍ)).IsInvertible) :
    (4 : ℕ∞) ≤ analyticOrderAt (fun ζ ↦ phiZq (induceSlice F (x₀ : ℍ)) (F ζ)) (x₀ : ℂ) := by
  have hsd0 : stemDeriv F (x₀ : ℂ) = 0 :=
    (not_isInvertible_fderiv_induceSlice_ofReal_iff_stemDeriv hopen hsym hF hhol hx₀).mp hcrit
  set p₀ := induceSlice F (x₀ : ℍ)
  have hFx₀ : F (x₀ : ℂ) = Quaternion.toComplex p₀ := by
    have him0 := imagPart_eq_zero_of_isStemFunction_ofReal hF hx₀
    have hre : (F (x₀ : ℂ)).realPart = p₀ := by
      have hI₀ := Quaternion.imI_mem_imaginaryUnitSphere
      have h := induceSlice_sliceEvalC hF hx₀ hI₀
      rw [sliceEvalC_eq_sliceEmbed, Quaternion.sliceEmbed_coe_real, biquatEval_def, him0,
        mul_zero, add_zero] at h
      exact h.symm
    exact Quaternion.ext_realPart_imagPart (by rw [hre, Quaternion.realPart_toComplex])
      (by rw [him0, Quaternion.imagPart_toComplex])
  have hdiff : DifferentiableAt ℂ (fun ζ ↦ phiLinearEquiv (F ζ)) (x₀ : ℂ) :=
    hhol.differentiableAt (hopen.mem_nhds hx₀)
  have hterm_ge (h : Fin 4) :
      (4 : ℕ∞) ≤ analyticOrderAt
        (fun ζ ↦ (phiLinearEquiv (F ζ) h - phiLinearEquiv (Quaternion.toComplex p₀) h) ^ 2)
        (x₀ : ℂ) := by
    let u : ℂ → ℂ := fun ζ ↦ phiLinearEquiv (F ζ) h - phiLinearEquiv (Quaternion.toComplex p₀) h
    have hu_an : AnalyticAt ℂ u (x₀ : ℂ) :=
      ((differentiableOn_pi.mp hhol h).fun_sub (differentiableOn_const _)).analyticOnNhd hopen _
        hx₀
    have hu0 : u (x₀ : ℂ) = 0 := by simp [u, hFx₀]
    have hdu0 : deriv u (x₀ : ℂ) = 0 := by
      have h1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) h).hasFDerivAt
        (x := phiLinearEquiv (F (x₀ : ℂ)))).comp_hasDerivAt (x₀ : ℂ) hdiff.hasDerivAt
      have h2 : HasDerivAt u (phiLinearEquiv (stemDeriv F (x₀ : ℂ)) h) (x₀ : ℂ) := by
        have h2' := h1.sub_const (phiLinearEquiv (Quaternion.toComplex p₀) h)
        rw [ContinuousLinearMap.proj_apply, ← phiLinearEquiv_stemDeriv] at h2'
        exact h2'
      rw [h2.deriv, hsd0, map_zero, Pi.zero_apply]
    have hu_ge2 : (2 : ℕ∞) ≤ analyticOrderAt u (x₀ : ℂ) := by
      have hsub : (fun ζ ↦ u ζ - u (x₀ : ℂ)) = u := by funext ζ; simp [hu0]
      have hne0 : analyticOrderAt u (x₀ : ℂ) ≠ 0 := by
        rw [ne_eq, hu_an.analyticOrderAt_eq_zero, not_not]; exact hu0
      have hiff : analyticOrderAt u (x₀ : ℂ) = 1 ↔ deriv u (x₀ : ℂ) ≠ 0 := by
        simpa only [hsub] using hu_an.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero
      have hne1 : analyticOrderAt u (x₀ : ℂ) ≠ 1 := fun h1 ↦ hiff.mp h1 hdu0
      rcases eq_or_ne (analyticOrderAt u (x₀ : ℂ)) ⊤ with htop | hntop
      · rw [htop]; exact le_top
      · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hntop
        rw [← hn] at hne0 hne1 ⊢
        have hn0 : n ≠ 0 := by exact_mod_cast hne0
        have hn1 : n ≠ 1 := by exact_mod_cast hne1
        exact_mod_cast (by omega : 2 ≤ n)
    have hpow : analyticOrderAt (u ^ 2) (x₀ : ℂ) = 2 • analyticOrderAt u (x₀ : ℂ) :=
      analyticOrderAt_pow hu_an 2
    change (4 : ℕ∞) ≤ analyticOrderAt (u ^ 2) (x₀ : ℂ)
    rw [hpow, two_smul]
    exact le_trans (by norm_num : (4 : ℕ∞) ≤ 2 + 2) (add_le_add hu_ge2 hu_ge2)
  have hsum_eq : (fun ζ ↦ phiZq p₀ (F ζ)) =
      ((fun ζ ↦ (phiLinearEquiv (F ζ) 0 - phiLinearEquiv (Quaternion.toComplex p₀) 0) ^ 2) +
       (fun ζ ↦ (phiLinearEquiv (F ζ) 1 - phiLinearEquiv (Quaternion.toComplex p₀) 1) ^ 2)) +
      ((fun ζ ↦ (phiLinearEquiv (F ζ) 2 - phiLinearEquiv (Quaternion.toComplex p₀) 2) ^ 2) +
       (fun ζ ↦ (phiLinearEquiv (F ζ) 3 - phiLinearEquiv (Quaternion.toComplex p₀) 3) ^ 2)) := by
    funext ζ
    rw [phiZq_apply, Fin.sum_univ_four]
    simp only [Pi.add_apply]
    ring
  rw [hsum_eq]
  exact le_trans (le_min (le_trans (le_min (hterm_ge 0) (hterm_ge 1)) le_analyticOrderAt_add)
    (le_trans (le_min (hterm_ge 2) (hterm_ge 3)) le_analyticOrderAt_add)) le_analyticOrderAt_add

/-- If a slice regular function $\mathcal{I}(F)$ is injective on $\mathrm{axialDomain}(U_0)$, then
its real Fréchet differential is invertible at every point of $\mathrm{axialDomain}(U_0)$ (both
non-real and real). -/
theorem isInvertible_fderiv_of_injOn {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hhol : IsHolomorphicStem U₀ F)
    (hinj : Set.InjOn (induceSlice F) (axialDomain U₀))
    {q₀ : ℍ} (hq₀ : q₀ ∈ axialDomain U₀) :
    (fderiv ℝ (induceSlice F) q₀).IsInvertible := by
  classical
  let m : MeasurableSpace ℍ := borel ℍ
  let hm : @BorelSpace ℍ _ m := ⟨rfl⟩
  let _ := m; let _ := hm
  let ν : Measure ℍ := Measure.addHaar
  have hν : ν.IsAddHaarMeasure := inferInstance
  by_contra hcrit
  obtain ⟨z₀, hz₀, I₀, hI₀, rfl⟩ := hq₀
  set f := induceSlice F
  set p₀ := f (sliceEvalC z₀ I₀)
  by_cases hzim : z₀.im ≠ 0
  · -- Non-real case: split on `(F z₀).imagPart = 0` vs `≠ 0`
    by_cases hF1 : (F z₀).imagPart = 0
    · -- Subcase 1: `f` takes the same value at `sliceEvalC z₀ I₀` and `sliceEvalC z₀ (-I₀)`
      have hnI₀ : -I₀ ∈ Quaternion.imaginaryUnitSphere :=
        Quaternion.neg_mem_imaginaryUnitSphere_iff.mpr hI₀
      have hmem1 : sliceEvalC z₀ I₀ ∈ axialDomain U₀ := ⟨z₀, hz₀, I₀, hI₀, rfl⟩
      have hmem2 : sliceEvalC z₀ (-I₀) ∈ axialDomain U₀ := ⟨z₀, hz₀, -I₀, hnI₀, rfl⟩
      have hval : f (sliceEvalC z₀ I₀) = f (sliceEvalC z₀ (-I₀)) := by
        simp only [f, induceSlice_sliceEvalC hF hz₀ hI₀, induceSlice_sliceEvalC hF hz₀ hnI₀,
          biquatEval_def, hF1, mul_zero]
      have heq := hinj hmem1 hmem2 hval
      have him_eq := congrArg Quaternion.im heq
      simp only [sliceEvalC_eq_sliceEmbed, Quaternion.im_sliceEmbed hI₀,
        Quaternion.im_sliceEmbed hnI₀, smul_neg] at him_eq
      have h2 : (2 * z₀.im) • I₀ = 0 := by
        rw [mul_smul, two_smul]
        exact eq_neg_iff_add_eq_zero.mp him_eq
      rcases smul_eq_zero.mp h2 with h2z | hI0
      · exact hzim (by linarith)
      · exact Quaternion.ne_zero_of_mem_imaginaryUnitSphere hI₀ hI0
    · -- Subcase 2: `z₀.im ≠ 0` and `(F z₀).imagPart ≠ 0`
      set g : ℂ → ℂ := fun ζ ↦ phiZq p₀ (F ζ)
      have hord_gt1 : (1 : ℕ∞) < analyticOrderAt g z₀ :=
        (not_isInvertible_fderiv_iff_analyticOrder_gt_one hopen hsym hF hhol hz₀ hzim hI₀).mp hcrit
      have hg_an : AnalyticOnNhd ℂ g U₀ := analyticOnNhd_phiZq_comp hopen hhol p₀
      rcases eq_or_ne (analyticOrderAt g z₀) ⊤ with htop | hntop
      · -- Subcase 2a: `g` vanishes identically near `z₀`
        have hev0 : ∀ᶠ w in 𝓝 z₀, g w = 0 := analyticOrderAt_eq_top.mp htop
        have hopen_half : IsOpen {w : ℂ | 0 < w.im * z₀.im} :=
          isOpen_lt continuous_const (Complex.continuous_im.mul continuous_const)
        have hnhds : U₀ ∩ {w : ℂ | 0 < w.im * z₀.im} ∩ {w : ℂ | g w = 0} ∈ 𝓝 z₀ :=
          Filter.inter_mem
            (Filter.inter_mem (hopen.mem_nhds hz₀)
              (hopen_half.mem_nhds (mul_self_pos.mpr hzim)))
            hev0
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
        set w : ℂ := z₀ + ((r / 2 : ℝ) : ℂ)
        have hw_ball : w ∈ ball z₀ r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (by positivity)]
          linarith
        obtain ⟨⟨hwU, hw_sign⟩, hw_zero⟩ := hr_sub hw_ball
        have hw_ne : w ≠ z₀ := by
          intro heq
          have h0 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination heq
          have hr2 : r / 2 = 0 := Complex.ofReal_eq_zero.mp h0
          linarith
        obtain ⟨J, hJ, hFJ⟩ :=
          mem_coneZq_iff.mp ((mem_coneZq_iff_phiZq_eq_zero p₀ (F w)).mpr hw_zero)
        have hval : f (sliceEvalC w J) = f (sliceEvalC z₀ I₀) := by
          change induceSlice F (sliceEvalC w J) = p₀
          rw [induceSlice_sliceEvalC hF hwU hJ, hFJ]
        have hpt_eq := hinj ⟨w, hwU, J, hJ, rfl⟩ ⟨z₀, hz₀, I₀, hI₀, rfl⟩ hval
        exact sliceEvalC_ne_of_ne_same_halfPlane hw_ne hw_sign hJ hI₀ hpt_eq
      · -- Subcase 2b: isolated zero of order `m ≥ 2`, apply Hurwitz + Sard
        set k₀ := analyticOrderNatAt g z₀
        have hk₀_eq : analyticOrderAt g z₀ = k₀ := (ENat.natCast_toNat hntop).symm
        have hk₀_ge2 : 2 ≤ k₀ := by
          have : (1 : ℕ∞) < (k₀ : ℕ∞) := hk₀_eq ▸ hord_gt1
          exact_mod_cast this
        have hisol : ∀ᶠ w in 𝓝[≠] z₀, g w ≠ 0 :=
          (hg_an z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero.resolve_left
            (fun h ↦ hntop (analyticOrderAt_eq_top.mpr h))
        have hopen_half : IsOpen {w : ℂ | 0 < w.im * z₀.im} :=
          isOpen_lt continuous_const (Complex.continuous_im.mul continuous_const)
        obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp
          (Filter.inter_mem (hopen.mem_nhds hz₀) (hopen_half.mem_nhds (mul_self_pos.mpr hzim)))
        obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp hisol
        set r : ℝ := min (r₀ / 2) (r₁ / 2)
        have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
        have hcb_sub : closedBall z₀ r ⊆ U₀ ∩ {w : ℂ | 0 < w.im * z₀.im} :=
          (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith))).trans
            hr₀_sub
        have hcb_U : closedBall z₀ r ⊆ U₀ := hcb_sub.trans inter_subset_left
        have hne_punct : ∀ w ∈ closedBall z₀ r, w ≠ z₀ → g w ≠ 0 := fun w hw hne ↦
          hr₁_sub ⟨Metric.closedBall_subset_ball
            (lt_of_le_of_lt (min_le_right _ _) (by linarith)) hw, hne⟩
        have hne_sph : ∀ w ∈ sphere z₀ r, g w ≠ 0 := fun w hw ↦
          hne_punct w (sphere_subset_closedBall hw) (by
            intro heq; rw [heq, mem_sphere_iff_norm, sub_self, norm_zero] at hw; linarith)
        have hsum_g : (∑ᶠ w ∈ ball z₀ r, analyticOrderNatAt g w) = k₀ :=
          finsum_ball_eq_single_at_center hr_pos (hg_an.mono hcb_U) hne_punct
        have hhurw := TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
          (l := 𝓝 p₀) (c := z₀) (r := r) (F := fun p' ζ ↦ phiZq p' (F ζ)) (g := g)
          (hg_an.mono hcb_U)
          (Filter.Eventually.of_forall fun p' ↦
            (analyticOnNhd_phiZq_comp hopen hhol p').mono hcb_U)
          (tendstoUniformlyOn_phiZq_comp hhol (isCompact_sphere z₀ r)
            (sphere_subset_closedBall.trans hcb_U) p₀)
          hne_sph
        obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp hhurw
        obtain ⟨p', hp'_ball, hp'_ncrit⟩ := exists_mem_ball_notMem_null ν hε_pos
          (addHaar_criticalValues_eq_zero m hm ν hν hopen hsym hF hhol)
        have hsum_p' : (∑ᶠ w ∈ ball z₀ r, analyticOrderNatAt (fun ζ ↦ phiZq p' (F ζ)) w) = k₀ :=
          (hε hp'_ball).trans hsum_g
        have hnot_all_zero : ∃ a ∈ closedBall z₀ r, phiZq p' (F a) ≠ 0 := by
          by_contra hall
          push Not at hall
          have hzero : (∑ᶠ w ∈ ball z₀ r, analyticOrderNatAt (fun ζ ↦ phiZq p' (F ζ)) w) = 0 := by
            refine finsum_eq_zero_of_forall_eq_zero fun w ↦ ?_
            by_cases hw : w ∈ ball z₀ r
            · have hev : (fun ζ ↦ phiZq p' (F ζ)) =ᶠ[𝓝 w] 0 := by
                filter_upwards [isOpen_ball.mem_nhds hw] with ζ hζ
                exact hall ζ (ball_subset_closedBall hζ)
              have htop' : analyticOrderAt (fun ζ ↦ phiZq p' (F ζ)) w = ⊤ :=
                analyticOrderAt_eq_top.mpr hev
              simp only [hw, finsum_true, analyticOrderNatAt, htop', ENat.toNat_top]
            · simp [hw]
          omega
        obtain ⟨a, ha_cb, ha_ne⟩ := hnot_all_zero
        obtain ⟨S, hS_mem, hS_sum⟩ :=
          ((analyticOnNhd_phiZq_comp hopen hhol p').mono
            hcb_U).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum ha_cb ha_ne
        have hord_one : ∀ w ∈ S, analyticOrderNatAt (fun ζ ↦ phiZq p' (F ζ)) w = 1 := by
          intro w hwS
          obtain ⟨hw_ball, hw_zero⟩ := (hS_mem w).mp hwS
          obtain ⟨hwU, hw_sign⟩ := hcb_sub (ball_subset_closedBall hw_ball)
          have hwim : w.im ≠ 0 := fun h0 ↦ by
            change 0 < w.im * z₀.im at hw_sign
            rw [h0, zero_mul] at hw_sign; exact lt_irrefl 0 hw_sign
          obtain ⟨J, hJ, hFJ⟩ :=
            mem_coneZq_iff.mp ((mem_coneZq_iff_phiZq_eq_zero p' (F w)).mpr hw_zero)
          have hfp' : f (sliceEvalC w J) = p' := by
            change induceSlice F (sliceEvalC w J) = p'
            rw [induceSlice_sliceEvalC hF hwU hJ, hFJ]
          have hinv : (fderiv ℝ f (sliceEvalC w J)).IsInvertible := by
            by_contra hns
            exact hp'_ncrit ⟨sliceEvalC w J, ⟨⟨w, hwU, J, hJ, rfl⟩, hns⟩, hfp'⟩
          have hnot_gt : ¬ (1 : ℕ∞) < analyticOrderAt (fun ζ ↦ phiZq p' (F ζ)) w := by
            rw [← hfp']
            exact mt (not_isInvertible_fderiv_iff_analyticOrder_gt_one hopen hsym hF hhol hwU
              hwim hJ).mpr (not_not.mpr hinv)
          have hne0 : analyticOrderAt (fun ζ ↦ phiZq p' (F ζ)) w ≠ 0 := by
            rw [ne_eq, (analyticOnNhd_phiZq_comp hopen hhol p' w hwU).analyticOrderAt_eq_zero,
              not_not]
            exact hw_zero
          have hntop' : analyticOrderAt (fun ζ ↦ phiZq p' (F ζ)) w ≠ ⊤ := fun ht ↦
            hnot_gt (by rw [ht]; exact ENat.natCast_lt_top 1)
          obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hntop'
          have hk0 : k ≠ 0 := by rw [← hk] at hne0; exact_mod_cast hne0
          have hk_le : k ≤ 1 := by
            rw [← hk] at hnot_gt
            exact Nat.le_of_not_lt (fun hlt ↦ hnot_gt (by exact_mod_cast hlt))
          have hk1 : k = 1 := by omega
          simp only [analyticOrderNatAt, ← hk, hk1, ENat.toNat_natCast]
        have hScard : S.card = k₀ := by
          have h1 : ∑ w ∈ S, analyticOrderNatAt (fun ζ ↦ phiZq p' (F ζ)) w = S.card := by
            rw [Finset.sum_congr rfl fun w hw ↦ hord_one w hw, Finset.sum_const, smul_eq_mul,
              mul_one]
          linarith [hS_sum, hsum_p']
        obtain ⟨w₁, hw₁S, w₂, hw₂S, hw_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        obtain ⟨hw₁_ball, hw₁_zero⟩ := (hS_mem w₁).mp hw₁S
        obtain ⟨hw₂_ball, hw₂_zero⟩ := (hS_mem w₂).mp hw₂S
        obtain ⟨hw₁U, hw₁_sign⟩ := hcb_sub (ball_subset_closedBall hw₁_ball)
        obtain ⟨hw₂U, hw₂_sign⟩ := hcb_sub (ball_subset_closedBall hw₂_ball)
        have hsign12 : 0 < w₁.im * w₂.im := by
          have hprod : 0 < (w₁.im * z₀.im) * (w₂.im * z₀.im) := mul_pos hw₁_sign hw₂_sign
          have hsq : 0 < z₀.im * z₀.im := mul_self_pos.mpr hzim
          have heq : (w₁.im * z₀.im) * (w₂.im * z₀.im) = (w₁.im * w₂.im) * (z₀.im * z₀.im) := by
            ring
          rw [heq] at hprod
          exact pos_of_mul_pos_left hprod hsq.le
        obtain ⟨J₁, hJ₁, hFJ₁⟩ :=
          mem_coneZq_iff.mp ((mem_coneZq_iff_phiZq_eq_zero p' (F w₁)).mpr hw₁_zero)
        obtain ⟨J₂, hJ₂, hFJ₂⟩ :=
          mem_coneZq_iff.mp ((mem_coneZq_iff_phiZq_eq_zero p' (F w₂)).mpr hw₂_zero)
        have hval : f (sliceEvalC w₁ J₁) = f (sliceEvalC w₂ J₂) := by
          change induceSlice F (sliceEvalC w₁ J₁) = induceSlice F (sliceEvalC w₂ J₂)
          rw [induceSlice_sliceEvalC hF hw₁U hJ₁, induceSlice_sliceEvalC hF hw₂U hJ₂, hFJ₁, hFJ₂]
        exact sliceEvalC_ne_of_ne_same_halfPlane hw_ne hsign12 hJ₁ hJ₂
          (hinj ⟨w₁, hw₁U, J₁, hJ₁, rfl⟩ ⟨w₂, hw₂U, J₂, hJ₂, rfl⟩ hval)
  · -- Subcase 3: real point `z₀.im = 0`, i.e. `q₀ = (x₀ : ℍ)`
    push Not at hzim
    set x₀ : ℝ := z₀.re
    have hz₀_eq : z₀ = (x₀ : ℂ) := Complex.ext rfl hzim
    have hq₀_eq : sliceEvalC z₀ I₀ = (x₀ : ℍ) := by
      rw [hz₀_eq, sliceEvalC_eq_sliceEmbed, Quaternion.sliceEmbed_coe_real]
    have hx₀ : (x₀ : ℂ) ∈ U₀ := hz₀_eq ▸ hz₀
    rw [hq₀_eq] at hcrit
    set g : ℂ → ℂ := fun ζ ↦ phiZq (f (x₀ : ℍ)) (F ζ)
    have hord_ge4 : (4 : ℕ∞) ≤ analyticOrderAt g (x₀ : ℂ) :=
      analyticOrderAt_phiZq_ge_four_of_real_crit hopen hsym hF hhol hx₀ hcrit
    have hg_an : AnalyticOnNhd ℂ g U₀ := analyticOnNhd_phiZq_comp hopen hhol (f (x₀ : ℍ))
    rcases eq_or_ne (analyticOrderAt g (x₀ : ℂ)) ⊤ with htop | hntop
    · -- Subcase 3a: `g` vanishes identically near `x₀`
      have hev0 : ∀ᶠ w in 𝓝 (x₀ : ℂ), g w = 0 := analyticOrderAt_eq_top.mp htop
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem (hopen.mem_nhds hx₀) hev0)
      set w : ℂ := (x₀ : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I
      have hw_ball : w ∈ ball (x₀ : ℂ) r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith
      obtain ⟨hwU, hw_zero⟩ := hr_sub hw_ball
      obtain ⟨J, hJ, hFJ⟩ :=
        mem_coneZq_iff.mp ((mem_coneZq_iff_phiZq_eq_zero (f (x₀ : ℍ)) (F w)).mpr hw_zero)
      have hval : f (sliceEvalC w J) = f (x₀ : ℍ) := by
        change induceSlice F (sliceEvalC w J) = f (x₀ : ℍ)
        rw [induceSlice_sliceEvalC hF hwU hJ, hFJ]
      have hmem_x₀ : (x₀ : ℍ) ∈ axialDomain U₀ :=
        ⟨(x₀ : ℂ), hx₀, I₀, hI₀, by simp⟩
      have hpt_eq := hinj ⟨w, hwU, J, hJ, rfl⟩ hmem_x₀ hval
      have him_eq := congrArg Quaternion.im hpt_eq
      simp only [sliceEvalC_eq_sliceEmbed, Quaternion.im_sliceEmbed hJ, Quaternion.im_coe] at him_eq
      have hwim : w.im = r / 2 := by simp [w]
      rw [hwim] at him_eq
      rcases smul_eq_zero.mp him_eq with hr2 | hJ0
      · linarith
      · exact Quaternion.ne_zero_of_mem_imaginaryUnitSphere hJ hJ0
    · -- Subcase 3b: isolated zero of order `M ≥ 4`, apply Hurwitz + Sard + conjugation pairing
      set M := analyticOrderNatAt g (x₀ : ℂ)
      have hM_eq : analyticOrderAt g (x₀ : ℂ) = M := (ENat.natCast_toNat hntop).symm
      have hM_ge4 : 4 ≤ M := by
        have : (4 : ℕ∞) ≤ (M : ℕ∞) := hM_eq ▸ hord_ge4
        exact_mod_cast this
      have hisol : ∀ᶠ w in 𝓝[≠] (x₀ : ℂ), g w ≠ 0 :=
        (hg_an (x₀ : ℂ) hx₀).eventually_eq_zero_or_eventually_ne_zero.resolve_left
          (fun h ↦ hntop (analyticOrderAt_eq_top.mpr h))
      obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hx₀)
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp hisol
      set r : ℝ := min (r₀ / 2) (r₁ / 2)
      have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
      have hcb_U : closedBall (x₀ : ℂ) r ⊆ U₀ :=
        (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith))).trans
          hr₀_sub
      have hne_punct : ∀ w ∈ closedBall (x₀ : ℂ) r, w ≠ (x₀ : ℂ) → g w ≠ 0 := fun w hw hne ↦
        hr₁_sub ⟨Metric.closedBall_subset_ball
          (lt_of_le_of_lt (min_le_right _ _) (by linarith)) hw, hne⟩
      have hne_sph : ∀ w ∈ sphere (x₀ : ℂ) r, g w ≠ 0 := fun w hw ↦
        hne_punct w (sphere_subset_closedBall hw) (by
          intro heq; rw [heq, mem_sphere_iff_norm, sub_self, norm_zero] at hw; linarith)
      have hsum_g : (∑ᶠ w ∈ ball (x₀ : ℂ) r, analyticOrderNatAt g w) = M :=
        finsum_ball_eq_single_at_center hr_pos (hg_an.mono hcb_U) hne_punct
      have hhurw := TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
        (l := 𝓝 (f (x₀ : ℍ))) (c := (x₀ : ℂ)) (r := r) (F := fun p' ζ ↦ phiZq p' (F ζ)) (g := g)
        (hg_an.mono hcb_U)
        (Filter.Eventually.of_forall fun p' ↦
          (analyticOnNhd_phiZq_comp hopen hhol p').mono hcb_U)
        (tendstoUniformlyOn_phiZq_comp hhol (isCompact_sphere (x₀ : ℂ) r)
          (sphere_subset_closedBall.trans hcb_U) (f (x₀ : ℍ)))
        hne_sph
      obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp hhurw
      have hnull_union :
          ν (criticalValues U₀ f ∪ f '' {q ∈ axialDomain U₀ | q.im = 0}) = 0 :=
        measure_union_null (addHaar_criticalValues_eq_zero m hm ν hν hopen hsym hF hhol)
          (addHaar_image_realAxis_eq_zero m hm ν hν hopen hsym hF hhol)
      obtain ⟨p', hp'_ball, hp'_good⟩ := exists_mem_ball_notMem_null ν hε_pos hnull_union
      have hp'_ncrit : p' ∉ criticalValues U₀ f := fun h ↦ hp'_good (Or.inl h)
      have hp'_nreal : p' ∉ f '' {q ∈ axialDomain U₀ | q.im = 0} := fun h ↦ hp'_good (Or.inr h)
      have hsum_p' : (∑ᶠ w ∈ ball (x₀ : ℂ) r, analyticOrderNatAt (fun ζ ↦ phiZq p' (F ζ)) w) = M :=
        (hε hp'_ball).trans hsum_g
      have hnot_all_zero : ∃ a ∈ closedBall (x₀ : ℂ) r, phiZq p' (F a) ≠ 0 := by
        by_contra hall
        push Not at hall
        have hzero : (∑ᶠ w ∈ ball (x₀ : ℂ) r,
            analyticOrderNatAt (fun ζ ↦ phiZq p' (F ζ)) w) = 0 := by
          refine finsum_eq_zero_of_forall_eq_zero fun w ↦ ?_
          by_cases hw : w ∈ ball (x₀ : ℂ) r
          · have hev : (fun ζ ↦ phiZq p' (F ζ)) =ᶠ[𝓝 w] 0 := by
              filter_upwards [isOpen_ball.mem_nhds hw] with ζ hζ
              exact hall ζ (ball_subset_closedBall hζ)
            have htop' : analyticOrderAt (fun ζ ↦ phiZq p' (F ζ)) w = ⊤ :=
              analyticOrderAt_eq_top.mpr hev
            simp only [hw, finsum_true, analyticOrderNatAt, htop', ENat.toNat_top]
          · simp [hw]
        omega
      obtain ⟨a, ha_cb, ha_ne⟩ := hnot_all_zero
      obtain ⟨S, hS_mem, hS_sum⟩ :=
        ((analyticOnNhd_phiZq_comp hopen hhol p').mono
          hcb_U).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum ha_cb ha_ne
      have hw_im_ne : ∀ w ∈ S, w.im ≠ 0 := by
        intro w hwS hwim
        obtain ⟨hw_ball, hw_zero⟩ := (hS_mem w).mp hwS
        have hwU : w ∈ U₀ := hcb_U (ball_subset_closedBall hw_ball)
        have hw_eq : w = (w.re : ℂ) := Complex.ext rfl hwim
        have hF_im0 : (F w).imagPart = 0 :=
          hw_eq ▸ imagPart_eq_zero_of_isStemFunction_ofReal hF (hw_eq ▸ hwU)
        have hF_re : (F w).realPart = p' :=
          (mem_coneZq_iff_realPart_eq_of_imagPart_eq_zero hF_im0).mp
            ((mem_coneZq_iff_phiZq_eq_zero p' (F w)).mpr hw_zero)
        have hfp' : f (w.re : ℍ) = p' := by
          have h := induceSlice_sliceEvalC hF hwU Quaternion.imI_mem_imaginaryUnitSphere
          rw [hw_eq, sliceEvalC_eq_sliceEmbed, Quaternion.sliceEmbed_coe_real, ← hw_eq,
            biquatEval_def, hF_im0, mul_zero, add_zero, hF_re] at h
          exact h
        exact hp'_nreal ⟨(w.re : ℍ), ⟨⟨(w.re : ℂ), hw_eq ▸ hwU, ⟨0, 1, 0, 0⟩,
          Quaternion.imI_mem_imaginaryUnitSphere, by simp⟩, by simp⟩, hfp'⟩
      have hord_one : ∀ w ∈ S, analyticOrderNatAt (fun ζ ↦ phiZq p' (F ζ)) w = 1 := by
        intro w hwS
        obtain ⟨hw_ball, hw_zero⟩ := (hS_mem w).mp hwS
        have hwU : w ∈ U₀ := hcb_U (ball_subset_closedBall hw_ball)
        have hwim : w.im ≠ 0 := hw_im_ne w hwS
        obtain ⟨J, hJ, hFJ⟩ :=
          mem_coneZq_iff.mp ((mem_coneZq_iff_phiZq_eq_zero p' (F w)).mpr hw_zero)
        have hfp' : f (sliceEvalC w J) = p' := by
          change induceSlice F (sliceEvalC w J) = p'
          rw [induceSlice_sliceEvalC hF hwU hJ, hFJ]
        have hinv : (fderiv ℝ f (sliceEvalC w J)).IsInvertible := by
          by_contra hns
          exact hp'_ncrit ⟨sliceEvalC w J, ⟨⟨w, hwU, J, hJ, rfl⟩, hns⟩, hfp'⟩
        have hnot_gt : ¬ (1 : ℕ∞) < analyticOrderAt (fun ζ ↦ phiZq p' (F ζ)) w := by
          rw [← hfp']
          exact mt (not_isInvertible_fderiv_iff_analyticOrder_gt_one hopen hsym hF hhol hwU
            hwim hJ).mpr (not_not.mpr hinv)
        have hne0 : analyticOrderAt (fun ζ ↦ phiZq p' (F ζ)) w ≠ 0 := by
          rw [ne_eq, (analyticOnNhd_phiZq_comp hopen hhol p' w hwU).analyticOrderAt_eq_zero,
            not_not]
          exact hw_zero
        have hntop' : analyticOrderAt (fun ζ ↦ phiZq p' (F ζ)) w ≠ ⊤ := fun ht ↦
          hnot_gt (by rw [ht]; exact ENat.natCast_lt_top 1)
        obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hntop'
        have hk0 : k ≠ 0 := by rw [← hk] at hne0; exact_mod_cast hne0
        have hk_le : k ≤ 1 := by
          rw [← hk] at hnot_gt
          exact Nat.le_of_not_lt (fun hlt ↦ hnot_gt (by exact_mod_cast hlt))
        have hk1 : k = 1 := by omega
        simp only [analyticOrderNatAt, ← hk, hk1, ENat.toNat_natCast]
      have hScard : S.card = M := by
        have h1 : ∑ w ∈ S, analyticOrderNatAt (fun ζ ↦ phiZq p' (F ζ)) w = S.card := by
          rw [Finset.sum_congr rfl fun w hw ↦ hord_one w hw, Finset.sum_const, smul_eq_mul,
            mul_one]
        linarith [hS_sum, hsum_p']
      have hS_star : ∀ w ∈ S, star w ∈ S := by
        intro w hwS
        obtain ⟨hw_ball, hw_zero⟩ := (hS_mem w).mp hwS
        have hwU : w ∈ U₀ := hcb_U (ball_subset_closedBall hw_ball)
        refine (hS_mem (star w)).mpr ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm] at hw_ball ⊢
          have hst : star w - (x₀ : ℂ) = star (w - (x₀ : ℂ)) := by simp
          rwa [hst, norm_star]
        · rw [hF hwU, phiZq_complexConj, hw_zero, star_zero]
      set Spos := S.filter fun w : ℂ ↦ 0 < w.im
      set Sneg := S.filter fun w : ℂ ↦ w.im < 0
      have hcard_eq : Spos.card = Sneg.card := by
        refine Finset.card_bij (fun w _ ↦ star w) ?_ ?_ ?_
        · intro w hw
          rw [Finset.mem_filter] at hw ⊢
          exact ⟨hS_star w hw.1, by simp [hw.2]⟩
        · intro w₁ _ w₂ _ h; exact star_injective h
        · intro w hw
          rw [Finset.mem_filter] at hw
          exact ⟨star w, Finset.mem_filter.mpr ⟨hS_star w hw.1, by simp [hw.2]⟩, star_star w⟩
      have hcard_sum : S.card = Spos.card + Sneg.card := by
        have hdisj : Disjoint Spos Sneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
        have hunion : Spos ∪ Sneg = S := by
          ext w
          simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [h, h]
          · intro hwS
            rcases lt_or_gt_of_ne (hw_im_ne w hwS) with hneg | hpos
            · exact Or.inr ⟨hwS, hneg⟩
            · exact Or.inl ⟨hwS, hpos⟩
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hpos_ge2 : 1 < Spos.card := by omega
      obtain ⟨w₁, hw₁p, w₂, hw₂p, hw_ne⟩ := Finset.one_lt_card.mp hpos_ge2
      rw [Finset.mem_filter] at hw₁p hw₂p
      obtain ⟨hw₁_ball, hw₁_zero⟩ := (hS_mem w₁).mp hw₁p.1
      obtain ⟨hw₂_ball, hw₂_zero⟩ := (hS_mem w₂).mp hw₂p.1
      have hw₁U : w₁ ∈ U₀ := hcb_U (ball_subset_closedBall hw₁_ball)
      have hw₂U : w₂ ∈ U₀ := hcb_U (ball_subset_closedBall hw₂_ball)
      obtain ⟨J₁, hJ₁, hFJ₁⟩ :=
        mem_coneZq_iff.mp ((mem_coneZq_iff_phiZq_eq_zero p' (F w₁)).mpr hw₁_zero)
      obtain ⟨J₂, hJ₂, hFJ₂⟩ :=
        mem_coneZq_iff.mp ((mem_coneZq_iff_phiZq_eq_zero p' (F w₂)).mpr hw₂_zero)
      have hval : f (sliceEvalC w₁ J₁) = f (sliceEvalC w₂ J₂) := by
        change induceSlice F (sliceEvalC w₁ J₁) = induceSlice F (sliceEvalC w₂ J₂)
        rw [induceSlice_sliceEvalC hF hw₁U hJ₁, induceSlice_sliceEvalC hF hw₂U hJ₂, hFJ₁, hFJ₂]
      exact sliceEvalC_ne_of_ne_same_halfPlane hw_ne (mul_pos hw₁p.2 hw₂p.2) hJ₁ hJ₂
        (hinj ⟨w₁, hw₁U, J₁, hJ₁, rfl⟩ ⟨w₂, hw₂U, J₂, hJ₂, rfl⟩ hval)

end InjectiveNonDegeneracy

end Papers.arxiv_2109_06920
