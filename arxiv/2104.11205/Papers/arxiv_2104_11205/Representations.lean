module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efe A. Ok, Nik Weaver, "Lipschitz Bernoulli
   utility functions", arXiv:2104.11205, https://arxiv.org/abs/2104.11205, DOI:
   https://doi.org/10.1287/moor.2022.1270. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11205.LipschitzUtilities
public import Papers.arxiv_2104_11205.AffineCore
public import Papers.arxiv_2104_11205.Maximization
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual

/-!
# Sections 4.4–4.6: Uniqueness, Proper Representations, and Impossibility

Formalizes Sections 4.4–4.6 of Ok & Weaver, *Lipschitz Bernoulli utility functions*
(`arXiv:2104.11205v1`, lines 1117–1289) under standard Lean axioms:

1. **Section 4.4 (`main.tex:1117-1189`)**:
   - Positive affine and constant-function invariance of Lipschitz multi-utilities
     (`isLipschitzMultiUtility_pos_affine_invariant`, `isLipZeroMultiUtility_insert_zero`,
     `isLipZeroMultiUtility_unitSphere`).
   - The maximal multi-utility cone `maximalLipZeroCone` (convex, weak*-closed, sandwich property
     `isLipZeroMultiUtility_of_subset_between`).
   - Corollary 4.8:
     `exists_weakStarClosed_convex_unitBall_multiUtility_iff` and its weak*-compact corollary
     `exists_weakStarCompact_convex_unitBall_multiUtility_iff`.
   - The KR-weak* topology (`krPairing`, `KRWeakStar`, `toKRWeakStar`,
     `krWeakStar_eq_weakStar_on_isBounded`, `krWeakStarClosedConvexCone`) and Theorem 4.9
     (`same_preorder_iff_eq_krWeakStarClosedConvexCone`).
2. **Section 4.5 (`main.tex:1191-1244`)**:
   - Strict monotonicity `IsStrictlyIncreasingOn` (reusing `IsStrictlyIncreasingLipZero` from
     `Papers.arxiv_2104_11205.Maximization`) and proper multi-utilities
     `IsProperLipZeroMultiUtility`, closed under `convexHull ℝ`
     (`isProperLipZeroMultiUtility_convexHull`).
   - Theorem 4.10: `exists_convex_proper_lipZeroMultiUtility_iff`.
3. **Section 4.6 (`main.tex:1246-1288`)**:
   - Proposition 4.11: `total_of_strictlyIncreasing_weakStarCompact`, showing that any preorder on
     `Δ₁(X)` with nonempty strict part admitting a weak*-compact proper `LipZero X e`
     multi-utility must be total.
- **Source discrepancies**: None.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open OptimalTransport (LipZero ArensEellsSpace)
open TauCeti (WassersteinSpace)
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2104_11205

/-! ### 1. Section 4.4: Invariance, Maximal Cone, and Corollary 4.8 (`main.tex:1117-1157`) -/

section UniquenessInvariance

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

omit [OpensMeasurableSpace X] in
/-- Positive affine transformations preserve expected-utility comparisons on `Δ₁(X)`. -/
theorem integral_pos_affine_ge_iff {p q : WassersteinSpace 1 X} {u : X → ℝ}
    (hp : Integrable u (deltaOneMeasure p)) (hq : Integrable u (deltaOneMeasure q))
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ x, (a * u x + b) ∂(deltaOneMeasure p) ≥ ∫ x, (a * u x + b) ∂(deltaOneMeasure q) ↔
      ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q) := by
  have hpeq : ∫ x, (a * u x + b) ∂(deltaOneMeasure p) =
      a * (∫ x, u x ∂(deltaOneMeasure p)) + b := by
    rw [integral_add (hp.const_mul a) (integrable_const b), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hqeq : ∫ x, (a * u x + b) ∂(deltaOneMeasure q) =
      a * (∫ x, u x ∂(deltaOneMeasure q)) + b := by
    rw [integral_add (hq.const_mul a) (integrable_const b), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hpeq, hqeq]
  constructor
  · intro h
    have hmul : a * ∫ x, u x ∂(deltaOneMeasure q) ≤ a * ∫ x, u x ∂(deltaOneMeasure p) := by
      linarith
    exact le_of_mul_le_mul_left hmul ha
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h ha.le
    linarith

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma lipschitzWith_pos_affine {u : X → ℝ} {K : ℝ≥0} (hK : LipschitzWith K u)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    LipschitzWith (Real.toNNReal a * K) (fun x ↦ a * u x + b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, show (a * u x + b) - (a * u y + b) = a * (u x - u y) by ring,
    abs_mul, abs_of_pos ha, NNReal.coe_mul, Real.coe_toNNReal a ha.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hK.dist_le_mul x y) ha.le

/-- Replacing every utility in a Lipschitz multi-utility by a positive affine transformation
preserves the represented preorder. -/
theorem isLipschitzMultiUtility_pos_affine_invariant
    {r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop} {𝒰 : Set (X → ℝ)}
    (a b : (X → ℝ) → ℝ) (ha : ∀ u ∈ 𝒰, 0 < a u) :
    IsLipschitzMultiUtility r ((fun u x ↦ a u * u x + b u) '' 𝒰) ↔
      IsLipschitzMultiUtility r 𝒰 := by
  rw [isLipschitzMultiUtility_iff, isLipschitzMultiUtility_iff]
  constructor
  · rintro ⟨hlip, hrep⟩
    have hlip' : ∀ u ∈ 𝒰, ∃ K : ℝ≥0, LipschitzWith K u := by
      intro u hu
      obtain ⟨K, hK⟩ := hlip _ ⟨u, hu, rfl⟩
      have hau : 0 < a u := ha u hu
      have hrec : u = fun x ↦ (a u)⁻¹ * (a u * u x + b u) + (-(a u)⁻¹ * b u) := by
        ext x; field_simp [hau.ne']; ring
      rw [hrec]
      exact ⟨_, lipschitzWith_pos_affine hK (inv_pos.2 hau) _⟩
    refine ⟨hlip', fun p q ↦ ?_⟩
    rw [hrep p q]
    constructor
    · intro h u hu
      obtain ⟨K, hK⟩ := hlip' u hu
      exact (integral_pos_affine_ge_iff (integrable_of_lipschitzWith p hK)
        (integrable_of_lipschitzWith q hK) (ha u hu) (b u)).1 (h _ ⟨u, hu, rfl⟩)
    · rintro h _ ⟨u, hu, rfl⟩
      obtain ⟨K, hK⟩ := hlip' u hu
      exact (integral_pos_affine_ge_iff (integrable_of_lipschitzWith p hK)
        (integrable_of_lipschitzWith q hK) (ha u hu) (b u)).2 (h u hu)
  · rintro ⟨hlip, hrep⟩
    refine ⟨?_, fun p q ↦ ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨K, hK⟩ := hlip u hu
      exact ⟨_, lipschitzWith_pos_affine hK (ha u hu) (b u)⟩
    · rw [hrep p q]
      constructor
      · rintro h _ ⟨u, hu, rfl⟩
        obtain ⟨K, hK⟩ := hlip u hu
        exact (integral_pos_affine_ge_iff (integrable_of_lipschitzWith p hK)
          (integrable_of_lipschitzWith q hK) (ha u hu) (b u)).2 (h u hu)
      · intro h u hu
        obtain ⟨K, hK⟩ := hlip u hu
        exact (integral_pos_affine_ge_iff (integrable_of_lipschitzWith p hK)
          (integrable_of_lipschitzWith q hK) (ha u hu) (b u)).1 (h _ ⟨u, hu, rfl⟩)

/-- Inserting a constant function into a Lipschitz multi-utility does not alter the induced
preorder. -/
theorem isLipschitzMultiUtility_insert_const
    {r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop} {𝒰 : Set (X → ℝ)} (c : ℝ) :
    IsLipschitzMultiUtility r (insert (fun _ : X ↦ c) 𝒰) ↔ IsLipschitzMultiUtility r 𝒰 := by
  rw [isLipschitzMultiUtility_iff, isLipschitzMultiUtility_iff]
  constructor
  · rintro ⟨hlip, hrep⟩
    refine ⟨fun u hu ↦ hlip u (mem_insert_of_mem _ hu), fun p q ↦ ?_⟩
    rw [hrep p q]
    refine ⟨fun h u hu ↦ h u (mem_insert_of_mem _ hu), fun h u hu ↦ ?_⟩
    rcases mem_insert_iff.1 hu with rfl | hu'
    · simp [integral_const, probReal_univ]
    · exact h u hu'
  · rintro ⟨hlip, hrep⟩
    refine ⟨fun u hu ↦ ?_, fun p q ↦ ?_⟩
    · rcases mem_insert_iff.1 hu with rfl | hu'
      · exact ⟨0, LipschitzWith.const c⟩
      · exact hlip u hu'
    · rw [hrep p q]
      refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ h u (mem_insert_of_mem _ hu)⟩
      rcases mem_insert_iff.1 hu with rfl | hu'
      · simp [integral_const, probReal_univ]
      · exact h u hu'

omit [OpensMeasurableSpace X] in
/-- Inserting `0` into a `LipZero X e` multi-utility does not alter the induced preorder. -/
theorem isLipZeroMultiUtility_insert_zero {e : X}
    {r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop} {𝒰 : Set (LipZero X e)} :
    IsLipZeroMultiUtility r (insert (0 : LipZero X e) 𝒰) ↔ IsLipZeroMultiUtility r 𝒰 := by
  rw [isLipZeroMultiUtility_iff, isLipZeroMultiUtility_iff]
  refine forall₂_congr fun p q ↦ iff_congr Iff.rfl ⟨fun h u hu ↦ h u (mem_insert_of_mem _ hu),
    fun h u hu ↦ ?_⟩
  rcases mem_insert_iff.1 hu with rfl | hu'
  · simp
  · exact h u hu'

omit [OpensMeasurableSpace X] in
/-- Removing `0` from a `LipZero X e` multi-utility does not alter the induced preorder. -/
theorem isLipZeroMultiUtility_erase_zero {e : X}
    {r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop} {𝒰 : Set (LipZero X e)} :
    IsLipZeroMultiUtility r (𝒰 \ {0}) ↔ IsLipZeroMultiUtility r 𝒰 := by
  rw [isLipZeroMultiUtility_iff, isLipZeroMultiUtility_iff]
  refine forall₂_congr fun p q ↦ iff_congr Iff.rfl ⟨fun h u hu ↦ ?_,
    fun h u hu ↦ h u hu.1⟩
  by_cases hu0 : u = 0
  · subst hu0; simp
  · exact h u ⟨hu, hu0⟩

/-- Normalizing nonzero elements of `𝒰 ⊆ LipZero X e` onto the unit sphere of `LipZero X e`
preserves the induced preorder. -/
theorem isLipZeroMultiUtility_unitSphere {e : X}
    {r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop} {𝒰 : Set (LipZero X e)} :
    IsLipZeroMultiUtility r ((fun u : LipZero X e ↦ ‖u‖⁻¹ • u) '' (𝒰 \ {0})) ↔
      IsLipZeroMultiUtility r 𝒰 := by
  rw [← isLipZeroMultiUtility_erase_zero (𝒰 := 𝒰)]
  rw [isLipZeroMultiUtility_iff, isLipZeroMultiUtility_iff]
  refine forall₂_congr fun p q ↦ iff_congr Iff.rfl ?_
  have hscale (u : LipZero X e) (hu0 : u ≠ 0) :
      ∫ x, (‖u‖⁻¹ • u) x ∂(deltaOneMeasure p) ≥ ∫ x, (‖u‖⁻¹ • u) x ∂(deltaOneMeasure q) ↔
        ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q) := by
    have hpos : 0 < ‖u‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hu0)
    have h1 := integral_pos_affine_ge_iff
      (integrable_of_lipschitzWith p u.lipschitzWith_lipschitzConst)
      (integrable_of_lipschitzWith q u.lipschitzWith_lipschitzConst) hpos 0
    simpa only [add_zero, LipZero.smul_apply, smul_eq_mul] using h1
  constructor
  · intro h u hu
    exact (hscale u hu.2).1 (h _ ⟨u, hu, rfl⟩)
  · rintro h _ ⟨u, hu, rfl⟩
    exact (hscale u hu.2).2 (h u hu)

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- The unit-sphere normalization of `𝒰 \ {0}` lies in the unit sphere of `LipZero X e`. -/
theorem unitSphere_image_subset_sphere {e : X} (𝒰 : Set (LipZero X e)) :
    (fun u : LipZero X e ↦ ‖u‖⁻¹ • u) '' (𝒰 \ {0}) ⊆ Metric.sphere (0 : LipZero X e) 1 := by
  rintro _ ⟨u, hu, rfl⟩
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (norm_pos_iff.2 hu.2)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hu.2)]

/-- The maximal `LipZero X e` multi-utility cone associated with a relation `r` on `Δ₁(X)`:
all `u ∈ LipZero X e` satisfying `∫ u dp ≥ ∫ u dq` whenever `r p q`. -/
def maximalLipZeroCone (e : X)
    (r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop) : Set (LipZero X e) :=
  {u | ∀ p q : WassersteinSpace 1 X, r p q →
    ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q)}

omit [OpensMeasurableSpace X] in
theorem maximalLipZeroCone_def (e : X)
    (r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop) :
    maximalLipZeroCone e r =
      {u | ∀ p q : WassersteinSpace 1 X, r p q →
        ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q)} := by
  rw [maximalLipZeroCone]

omit [OpensMeasurableSpace X] in
@[simp]
theorem mem_maximalLipZeroCone_iff (e : X)
    (r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop) (u : LipZero X e) :
    u ∈ maximalLipZeroCone e r ↔
      ∀ p q : WassersteinSpace 1 X, r p q →
        ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q) := by
  rw [maximalLipZeroCone_def]
  rfl

omit [OpensMeasurableSpace X] in
theorem zero_mem_maximalLipZeroCone (e : X)
    (r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop) :
    (0 : LipZero X e) ∈ maximalLipZeroCone e r := by
  rw [mem_maximalLipZeroCone_iff]
  intro p q _
  simp

theorem add_mem_maximalLipZeroCone {e : X}
    {r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop} {u v : LipZero X e}
    (hu : u ∈ maximalLipZeroCone e r) (hv : v ∈ maximalLipZeroCone e r) :
    u + v ∈ maximalLipZeroCone e r := by
  rw [mem_maximalLipZeroCone_iff] at hu hv ⊢
  intro p q hpq
  have h1 := krIntegral_pDiffKR_lipZero p q (u + v)
  have h2 := krIntegral_pDiffKR_lipZero p q u
  have h3 := krIntegral_pDiffKR_lipZero p q v
  have hadd := krIntegral_lipZero_add (pDiffKR p q) u v
  linarith [hu p q hpq, hv p q hpq]

theorem smul_mem_maximalLipZeroCone {e : X}
    {r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop} {c : ℝ} (hc : 0 ≤ c)
    {u : LipZero X e} (hu : u ∈ maximalLipZeroCone e r) :
    c • u ∈ maximalLipZeroCone e r := by
  rw [mem_maximalLipZeroCone_iff] at hu ⊢
  intro p q hpq
  have h1 := krIntegral_pDiffKR_lipZero p q (c • u)
  have h2 := krIntegral_pDiffKR_lipZero p q u
  have hsm := krIntegral_lipZero_smul (pDiffKR p q) c u
  rw [h2] at hsm
  have hle : 0 ≤ c * (∫ x, u x ∂(deltaOneMeasure p) - ∫ x, u x ∂(deltaOneMeasure q)) :=
    mul_nonneg hc (sub_nonneg.2 (hu p q hpq))
  linarith

/-- The maximal `LipZero X e` cone for `r` is convex. -/
theorem convex_maximalLipZeroCone (e : X)
    (r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop) :
    Convex ℝ (maximalLipZeroCone e r) := by
  intro u hu v hv a b ha hb _
  exact add_mem_maximalLipZeroCone (smul_mem_maximalLipZeroCone ha hu)
    (smul_mem_maximalLipZeroCone hb hv)

omit [OpensMeasurableSpace X] in
/-- Any family `𝒱` sandwiched between a `LipZero X e` multi-utility `𝒰` and
`maximalLipZeroCone e r` represents the same preorder `r`. -/
theorem isLipZeroMultiUtility_of_subset_between {e : X}
    {r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop} {𝒰 𝒱 : Set (LipZero X e)}
    (h𝒰 : IsLipZeroMultiUtility r 𝒰) (hsub₁ : 𝒰 ⊆ 𝒱)
    (hsub₂ : 𝒱 ⊆ maximalLipZeroCone e r) :
    IsLipZeroMultiUtility r 𝒱 := by
  rw [isLipZeroMultiUtility_iff] at h𝒰 ⊢
  intro p q
  constructor
  · intro hpq v hv
    exact (mem_maximalLipZeroCone_iff e r v).1 (hsub₂ hv) p q hpq
  · intro h
    exact (h𝒰 p q).2 fun u hu ↦ h u (hsub₁ hu)

end UniquenessInvariance

section Corollary4_8

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- The maximal `LipZero X e` cone for `r` is weak*-closed. -/
theorem isClosed_weakDual_maximalLipZeroCone (e : X)
    (r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop) :
    IsClosed (lipZeroToWeakDual e '' maximalLipZeroCone e r) := by
  have heq : lipZeroToWeakDual e '' maximalLipZeroCone e r =
      ⋂ (p : WassersteinSpace 1 X) (q : WassersteinSpace 1 X) (_ : r p q),
        {Ψ : WeakDual ℝ (ArensEellsSpace X) | 0 ≤ Ψ (krToArensEells X (pDiffKR p q))} := by
    ext Ψ
    simp only [mem_image, mem_maximalLipZeroCone_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩ p q hpq
      rw [lipZeroToWeakDual_apply, arensEellsDualEquiv_symm_krToArensEells,
        krIntegral_pDiffKR_lipZero]
      exact sub_nonneg.2 (hu p q hpq)
    · intro h
      refine ⟨(lipZeroToWeakDual e).symm Ψ, ?_, (lipZeroToWeakDual e).apply_symm_apply Ψ⟩
      intro p q hpq
      have hψ := h p q hpq
      have heval : Ψ (krToArensEells X (pDiffKR p q)) =
          ∫ x, ((lipZeroToWeakDual e).symm Ψ) x ∂(deltaOneMeasure p) -
            ∫ x, ((lipZeroToWeakDual e).symm Ψ) x ∂(deltaOneMeasure q) := by
        conv_lhs => rw [← (lipZeroToWeakDual e).apply_symm_apply Ψ]
        rw [lipZeroToWeakDual_apply, arensEellsDualEquiv_symm_krToArensEells,
          krIntegral_pDiffKR_lipZero]
      linarith
  rw [heq]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (WeakDual.eval_continuous _)

/-- **Unit-ball weak*-closed convex multi-utility characterization**: a preorder `r` on `Δ₁(X)` is
Lipschitz and affine iff it admits a nonempty, weak*-closed, convex `LipZero X e` Bernoulli
multi-utility contained in the closed unit ball of `LipZero X e`. -/
theorem exists_weakStarClosed_convex_unitBall_multiUtility_iff (e : X)
    {r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (WassersteinSpace 1 X) r) :
    (IsLipschitzPreorder r ∧ IsAffinePreorder r) ↔
      ∃ 𝒰 : Set (LipZero X e), 𝒰.Nonempty ∧ IsClosed (lipZeroToWeakDual e '' 𝒰) ∧
        Convex ℝ 𝒰 ∧ 𝒰 ⊆ Metric.closedBall 0 1 ∧ IsLipZeroMultiUtility r 𝒰 := by
  constructor
  · intro h
    obtain ⟨𝒰₀, h𝒰₀⟩ := (expected_lipschitz_multi_utility_lipZero_iff e hpre).1 h
    let 𝒰₁ : Set (LipZero X e) := (fun u : LipZero X e ↦ ‖u‖⁻¹ • u) '' (𝒰₀ \ {0})
    have h𝒰₁ : IsLipZeroMultiUtility r 𝒰₁ :=
      (isLipZeroMultiUtility_unitSphere (𝒰 := 𝒰₀)).2 h𝒰₀
    let 𝒰 : Set (LipZero X e) := maximalLipZeroCone e r ∩ Metric.closedBall 0 1
    refine ⟨𝒰, ⟨0, zero_mem_maximalLipZeroCone e r, by simp⟩, ?_, ?_, inter_subset_right, ?_⟩
    · have himg : lipZeroToWeakDual e '' 𝒰 =
          (lipZeroToWeakDual e '' maximalLipZeroCone e r) ∩
            (lipZeroToWeakDual e '' Metric.closedBall (0 : LipZero X e) 1) :=
        Set.image_inter (lipZeroToWeakDual e).injective
      rw [himg]
      refine (isClosed_weakDual_maximalLipZeroCone e r).inter ?_
      rw [lipZeroToWeakDual_image_closedBall]
      exact WeakDual.isClosed_closedBall _ _
    · exact (convex_maximalLipZeroCone e r).inter (convex_closedBall 0 1)
    · refine isLipZeroMultiUtility_of_subset_between h𝒰₁ ?_ inter_subset_left
      intro u hu
      refine ⟨?_, Metric.sphere_subset_closedBall (unitSphere_image_subset_sphere 𝒰₀ hu)⟩
      rw [mem_maximalLipZeroCone_iff]
      intro p q hpq
      exact ((isLipZeroMultiUtility_iff r 𝒰₁).1 h𝒰₁ p q).1 hpq u hu
  · rintro ⟨𝒰, -, -, -, -, h𝒰⟩
    exact (expected_lipschitz_multi_utility_lipZero_iff e hpre).2 ⟨𝒰, h𝒰⟩

/-- **Unit-ball weak*-compact convex multi-utility characterization**: a preorder `r` on `Δ₁(X)`
is Lipschitz and affine iff it admits a nonempty, weak*-compact, convex `LipZero X e` Bernoulli
multi-utility contained in the closed unit ball of `LipZero X e`. -/
theorem exists_weakStarCompact_convex_unitBall_multiUtility_iff (e : X)
    {r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (WassersteinSpace 1 X) r) :
    (IsLipschitzPreorder r ∧ IsAffinePreorder r) ↔
      ∃ 𝒰 : Set (LipZero X e), 𝒰.Nonempty ∧ IsWeakStarCompactLipZero e 𝒰 ∧
        Convex ℝ 𝒰 ∧ 𝒰 ⊆ Metric.closedBall 0 1 ∧ IsLipZeroMultiUtility r 𝒰 := by
  constructor
  · intro h
    obtain ⟨𝒰, hne, hcl, hconv, hball, hrep⟩ :=
      (exists_weakStarClosed_convex_unitBall_multiUtility_iff e hpre).1 h
    refine ⟨𝒰, hne, ?_, hconv, hball, hrep⟩
    rw [isWeakStarCompactLipZero_iff]
    exact isCompact_of_isBounded_of_isClosed_weakDual e
      (Metric.isBounded_closedBall.subset hball) hcl
  · rintro ⟨𝒰, -, -, -, -, h𝒰⟩
    exact (expected_lipschitz_multi_utility_lipZero_iff e hpre).2 ⟨𝒰, h𝒰⟩

end Corollary4_8

/-! ### 2. Section 4.4: KR-Weak* Topology and Theorem 4.9 (`main.tex:1159-1189`) -/

section KRPairing

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The canonical bilinear duality pairing `⟨u, μ⟩ = ∫ u dμ` between `LipZero X e` and
`KRSpace X`. -/
def krPairing (e : X) : LipZero X e →ₗ[ℝ] KRSpace X →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun (u : LipZero X e) (μ : KRSpace X) ↦ krIntegral μ u)
    (fun u v μ ↦ krIntegral_lipZero_add μ u v)
    (fun c u μ ↦ krIntegral_lipZero_smul μ c u)
    (fun u μ ν ↦ krIntegral_add_lipZero μ ν u)
    (fun c u μ ↦ krIntegral_smul_lipZero c μ u)

theorem krPairing_def (e : X) :
    krPairing e = LinearMap.mk₂ ℝ (fun (u : LipZero X e) (μ : KRSpace X) ↦ krIntegral μ u)
      (fun u v μ ↦ krIntegral_lipZero_add μ u v)
      (fun c u μ ↦ krIntegral_lipZero_smul μ c u)
      (fun u μ ν ↦ krIntegral_add_lipZero μ ν u)
      (fun c u μ ↦ krIntegral_smul_lipZero c μ u) := by
  rw [krPairing]

@[simp]
theorem krPairing_apply (e : X) (u : LipZero X e) (μ : KRSpace X) :
    krPairing e u μ = krIntegral μ u := by
  rw [krPairing_def]
  rfl

theorem krPairing_separatingLeft (e : X) : (krPairing e).SeparatingLeft := by
  intro u hu
  refine DFunLike.ext u 0 fun x ↦ ?_
  have hx := hu (pDiffKR (diracDeltaOne x) (diracDeltaOne e))
  rw [krPairing_apply, krIntegral_pDiffKR_lipZero, integral_diracDeltaOne,
    integral_diracDeltaOne, LipZero.apply_basepoint, sub_zero] at hx
  simpa only [LipZero.zero_apply] using hx

theorem krPairing_injective (e : X) : Function.Injective (krPairing e) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  exact krPairing_separatingLeft e u fun μ ↦ by
    have h0 : krPairing e u = 0 := LinearMap.mem_ker.1 hu
    simpa using DFunLike.congr_fun h0 μ

theorem krPairing_separatingRight (e : X) : (krPairing e).SeparatingRight := by
  intro μ hμ
  refine eq_zero_of_krNorm_eq_zero ?_
  rw [krNorm_eq_iSup_lipZero e μ]
  have hset : {r : ℝ | ∃ f : LipZero X e, ‖f‖ ≤ 1 ∧ |krIntegral μ f| = r} = {0} := by
    ext r
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨f, -, rfl⟩
      have hf := hμ f
      rw [krPairing_apply] at hf
      simp [hf]
    · rintro rfl
      refine ⟨0, by simp, ?_⟩
      have h0 : krIntegral μ (0 : LipZero X e) = 0 := by
        change krIntegral μ (fun _ ↦ 0) = 0
        exact krIntegral_zero_right μ
      simp [h0]
  rw [hset, csSup_singleton]

end KRPairing

/-- `LipZero X e` endowed with the KR-weak* topology `σ(LipZero X e, KRSpace X)`. -/
abbrev KRWeakStar (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (e : X) :
    Type _ :=
  WeakBilin (krPairing e)

section KRWeakStarTopology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Canonical linear equivalence `LipZero X e ≃ₗ[ℝ] KRWeakStar X e`. -/
def toKRWeakStar (e : X) : LipZero X e ≃ₗ[ℝ] KRWeakStar X e :=
  LinearEquiv.refl ℝ (LipZero X e)

theorem toKRWeakStar_def (e : X) (u : LipZero X e) :
    toKRWeakStar e u = (LinearEquiv.refl ℝ (LipZero X e) u : KRWeakStar X e) := by
  rw [toKRWeakStar]
  rfl

@[simp]
theorem krPairing_toKRWeakStar (e : X) (u : LipZero X e) (μ : KRSpace X) :
    krPairing e (toKRWeakStar e u) μ = krIntegral μ u := by
  rw [toKRWeakStar_def]
  exact krPairing_apply e u μ

/-- On any norm-bounded family in `LipZero X e`, convergence in `KRWeakStar X e` coincides with
weak* convergence via `lipZeroToWeakDual e` (and with pointwise convergence). -/
theorem tendsto_toKRWeakStar_iff_tendsto_lipZeroToWeakDual [SecondCountableTopology X]
    {ι : Type*} {L : Filter ι} (e : X) {f : ι → LipZero X e} {g : LipZero X e} {R : ℝ}
    (hf_bdd : ∀ᶠ i in L, ‖f i‖ ≤ R) (hg_bdd : ‖g‖ ≤ R) :
    Tendsto (fun i ↦ toKRWeakStar e (f i)) L (𝓝 (toKRWeakStar e g)) ↔
      Tendsto (fun i ↦ lipZeroToWeakDual e (f i)) L (𝓝 (lipZeroToWeakDual e g)) := by
  have h1 : Tendsto (fun i ↦ toKRWeakStar e (f i)) L (𝓝 (toKRWeakStar e g)) ↔
      ∀ μ : KRSpace X,
        Tendsto (fun i ↦ krPairing e (toKRWeakStar e (f i)) μ) L
          (𝓝 (krPairing e (toKRWeakStar e g) μ)) :=
    WeakBilin.tendsto_iff_forall_eval_tendsto (B := krPairing e) (krPairing_injective e)
  rw [h1, tendsto_lipZeroToWeakDual_iff_forall_tendsto e hf_bdd hg_bdd,
    ← tendsto_krIntegral_iff_forall_tendsto e hf_bdd hg_bdd]
  simp only [krPairing_toKRWeakStar]

/-- On any norm-bounded subset `B ⊆ LipZero X e`, the subspace KR-weak* topology coincides with
the subspace weak* topology induced by `lipZeroToWeakDual e`. -/
theorem krWeakStar_eq_weakStar_on_isBounded [SecondCountableTopology X] (e : X)
    {B : Set (LipZero X e)} (hB : Bornology.IsBounded B) :
    TopologicalSpace.induced (fun f : B ↦ toKRWeakStar e f.1) inferInstance =
      TopologicalSpace.induced (fun f : B ↦ lipZeroToWeakDual e f.1) inferInstance := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : LipZero X e)).1 hB
  have hB_norm : ∀ f : B, ‖f.1‖ ≤ R := fun f ↦ by simpa [dist_zero_right] using hR f.2
  refine TopologicalSpace.ext_nhds fun g ↦ le_antisymm ?_ ?_
  · conv_lhs => rw [nhds_induced]
    conv_rhs => rw [nhds_induced]
    rw [← Filter.tendsto_iff_comap]
    exact (tendsto_toKRWeakStar_iff_tendsto_lipZeroToWeakDual e
      (.of_forall hB_norm) (hB_norm g)).1 Filter.tendsto_comap
  · conv_lhs => rw [nhds_induced]
    conv_rhs => rw [nhds_induced]
    rw [← Filter.tendsto_iff_comap]
    exact (tendsto_toKRWeakStar_iff_tendsto_lipZeroToWeakDual e
      (.of_forall hB_norm) (hB_norm g)).2 Filter.tendsto_comap

/-- The KR-weak* closed (pointed) convex cone generated by `𝒲 ⊆ LipZero X e`. Including `0`
ensures the cone generated by `∅` equals `{0}`, matching the trivial preorder induced by `∅`
and `{0}`. -/
def krWeakStarClosedConvexCone (e : X) (𝒲 : Set (LipZero X e)) : Set (LipZero X e) :=
  toKRWeakStar e ⁻¹'
    closure (toKRWeakStar e ''
      (ConvexCone.hull ℝ (insert (0 : LipZero X e) 𝒲) : Set (LipZero X e)))

theorem krWeakStarClosedConvexCone_def (e : X) (𝒲 : Set (LipZero X e)) :
    krWeakStarClosedConvexCone e 𝒲 =
      toKRWeakStar e ⁻¹'
        closure (toKRWeakStar e ''
          (ConvexCone.hull ℝ (insert (0 : LipZero X e) 𝒲) : Set (LipZero X e))) := by
  rw [krWeakStarClosedConvexCone]

theorem subset_krWeakStarClosedConvexCone (e : X) (𝒲 : Set (LipZero X e)) :
    𝒲 ⊆ krWeakStarClosedConvexCone e 𝒲 := by
  intro u hu
  rw [krWeakStarClosedConvexCone_def, mem_preimage]
  refine subset_closure ⟨u, ?_, rfl⟩
  exact ConvexCone.subset_hull (mem_insert_of_mem _ hu)

theorem zero_mem_krWeakStarClosedConvexCone (e : X) (𝒲 : Set (LipZero X e)) :
    (0 : LipZero X e) ∈ krWeakStarClosedConvexCone e 𝒲 := by
  rw [krWeakStarClosedConvexCone_def, mem_preimage]
  refine subset_closure ⟨0, ?_, rfl⟩
  exact ConvexCone.subset_hull (mem_insert 0 𝒲)

theorem isClosed_image_krWeakStarClosedConvexCone (e : X) (𝒲 : Set (LipZero X e)) :
    IsClosed (toKRWeakStar e '' krWeakStarClosedConvexCone e 𝒲) := by
  rw [krWeakStarClosedConvexCone_def, Set.image_preimage_eq _ (toKRWeakStar e).surjective]
  exact isClosed_closure

theorem convex_image_krWeakStarClosedConvexCone (e : X) (𝒲 : Set (LipZero X e)) :
    Convex ℝ (toKRWeakStar e '' krWeakStarClosedConvexCone e 𝒲) := by
  rw [krWeakStarClosedConvexCone_def, Set.image_preimage_eq _ (toKRWeakStar e).surjective]
  refine Convex.closure ?_
  exact (ConvexCone.convex _).linear_image (toKRWeakStar e).toLinearMap

theorem smul_mem_image_krWeakStarClosedConvexCone (e : X) (𝒲 : Set (LipZero X e))
    {c : ℝ} (hc : 0 ≤ c) {y : KRWeakStar X e}
    (hy : y ∈ toKRWeakStar e '' krWeakStarClosedConvexCone e 𝒲) :
    c • y ∈ toKRWeakStar e '' krWeakStarClosedConvexCone e 𝒲 := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [zero_smul]
    exact ⟨0, zero_mem_krWeakStarClosedConvexCone e 𝒲, map_zero _⟩
  · rw [krWeakStarClosedConvexCone_def,
      Set.image_preimage_eq _ (toKRWeakStar e).surjective] at hy ⊢
    let S : Set (KRWeakStar X e) :=
      toKRWeakStar e '' (ConvexCone.hull ℝ (insert (0 : LipZero X e) 𝒲) : Set (LipZero X e))
    have hcont : Continuous fun z : KRWeakStar X e ↦ c • z :=
      continuous_const_smul c
    have hsub : (fun z : KRWeakStar X e ↦ c • z) '' S ⊆ S := by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨c • u, (ConvexCone.hull ℝ (insert (0 : LipZero X e) 𝒲)).smul_mem hc_pos hu, ?_⟩
      rw [map_smul]
    exact (image_closure_subset_closure_image hcont) ⟨y, hy, rfl⟩ |>
      closure_mono hsub

private lemma krWeakStarClosedConvexCone_same_preorder (e : X) (𝒲 : Set (LipZero X e))
    (p q : WassersteinSpace 1 X) :
    (∀ u ∈ krWeakStarClosedConvexCone e 𝒲,
      ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q)) ↔
    (∀ u ∈ 𝒲, ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q)) := by
  constructor
  · intro h u hu
    exact h u (subset_krWeakStarClosedConvexCone e 𝒲 hu)
  · intro h u hu
    let C : ConvexCone ℝ (LipZero X e) :=
      { carrier := {w : LipZero X e | 0 ≤ krIntegral (pDiffKR p q) w}
        smul_mem' := fun c hc w hw ↦ by
          change 0 ≤ krIntegral (pDiffKR p q) ⇑(c • w)
          rw [krIntegral_lipZero_smul]
          exact mul_nonneg hc.le hw
        add_mem' := fun w₁ hw₁ w₂ hw₂ ↦ by
          change 0 ≤ krIntegral (pDiffKR p q) ⇑(w₁ + w₂)
          rw [krIntegral_lipZero_add]
          exact add_nonneg hw₁ hw₂ }
    have hsub_hull : ConvexCone.hull ℝ (insert (0 : LipZero X e) 𝒲) ≤ C := by
      rw [ConvexCone.hull_le_iff]
      intro w hw
      rcases mem_insert_iff.1 hw with rfl | hw'
      · change 0 ≤ krIntegral (pDiffKR p q) (0 : LipZero X e)
        rw [krIntegral_pDiffKR_lipZero]
        simp
      · change 0 ≤ krIntegral (pDiffKR p q) w
        rw [krIntegral_pDiffKR_lipZero]
        exact sub_nonneg.2 (h w hw')
    let K : Set (KRWeakStar X e) :=
      {z : KRWeakStar X e | 0 ≤ krPairing e z (pDiffKR p q)}
    have hK_closed : IsClosed K :=
      isClosed_le continuous_const (WeakBilin.eval_continuous (krPairing e) (pDiffKR p q))
    have hsub_K : toKRWeakStar e ''
        (ConvexCone.hull ℝ (insert (0 : LipZero X e) 𝒲) : Set (LipZero X e)) ⊆ K := by
      rintro _ ⟨w, hw, rfl⟩
      change 0 ≤ krPairing e (toKRWeakStar e w) (pDiffKR p q)
      rw [krPairing_toKRWeakStar]
      exact hsub_hull hw
    have huK : toKRWeakStar e u ∈ K := by
      rw [krWeakStarClosedConvexCone_def, mem_preimage] at hu
      exact hK_closed.closure_subset_iff.2 hsub_K hu
    change 0 ≤ krPairing e (toKRWeakStar e u) (pDiffKR p q) at huK
    rw [krPairing_toKRWeakStar, krIntegral_pDiffKR_lipZero] at huK
    linarith

private lemma subset_krWeakStarClosedConvexCone_of_same_preorder (e : X)
    {𝒰 𝒱 : Set (LipZero X e)}
    (hsame : ∀ p q : WassersteinSpace 1 X,
      (∀ u ∈ 𝒰, ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q)) ↔
      (∀ v ∈ 𝒱, ∫ x, v x ∂(deltaOneMeasure p) ≥ ∫ x, v x ∂(deltaOneMeasure q))) :
    krWeakStarClosedConvexCone e 𝒰 ⊆ krWeakStarClosedConvexCone e 𝒱 := by
  intro u₀ hu₀
  by_contra hu₀_not
  have hnot_img : toKRWeakStar e u₀ ∉ toKRWeakStar e '' krWeakStarClosedConvexCone e 𝒱 := by
    rintro ⟨v, hv, hveq⟩
    exact hu₀_not ((toKRWeakStar e).injective hveq ▸ hv)
  obtain ⟨Ψ, c, hΨ_lt, hΨ_gt⟩ := geometric_hahn_banach_closed_point
    (convex_image_krWeakStarClosedConvexCone e 𝒱)
    (isClosed_image_krWeakStarClosedConvexCone e 𝒱) hnot_img
  have hc_pos : 0 < c := by
    have h0 := hΨ_lt 0 ⟨0, zero_mem_krWeakStarClosedConvexCone e 𝒱, map_zero _⟩
    rwa [map_zero] at h0
  have hΨ_nonpos : ∀ y ∈ toKRWeakStar e '' krWeakStarClosedConvexCone e 𝒱, Ψ y ≤ 0 := by
    intro y hy
    have hle (n : ℕ) (hn : 1 ≤ n) : Ψ y ≤ c / (n : ℝ) := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hny := smul_mem_image_krWeakStarClosedConvexCone e 𝒱 hn_pos.le hy
      have hcn := hΨ_lt ((n : ℝ) • y) hny
      rw [map_smul, smul_eq_mul] at hcn
      rw [le_div_iff₀' hn_pos]
      linarith
    have hlim : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (eventually_atTop.2 ⟨1, fun n hn ↦ hle n hn⟩)
  let Φ : StrongDual ℝ (KRWeakStar X e) := -Ψ
  let μ : KRSpace X := ((krPairing e).rightDualEquiv (krPairing_separatingRight e)).symm Φ
  have hΦ_eq (u : LipZero X e) : Φ (toKRWeakStar e u) = krIntegral μ u := by
    have heq := ((krPairing e).rightDualEquiv (krPairing_separatingRight e)).apply_symm_apply Φ
    have h1 := DFunLike.congr_fun heq (toKRWeakStar e u)
    rw [← h1]
    change krPairing e (toKRWeakStar e u) μ = krIntegral μ u
    exact krPairing_toKRWeakStar e u μ
  have : Nonempty X := ⟨e⟩
  obtain ⟨α, p, q, hα0, hμ⟩ := exists_nonneg_smul_pDiffKR μ
  have hΦ_u₀_neg : Φ (toKRWeakStar e u₀) < 0 := by
    change -(Ψ (toKRWeakStar e u₀)) < 0
    linarith
  have hα_pos : 0 < α := by
    rcases hα0.eq_or_lt with rfl | hpos
    · rw [hΦ_eq u₀, hμ, zero_smul, krIntegral_zero_left] at hΦ_u₀_neg
      exact False.elim (lt_irrefl 0 hΦ_u₀_neg)
    · exact hpos
  have h𝒱_pq : ∀ v ∈ 𝒱, ∫ x, v x ∂(deltaOneMeasure p) ≥ ∫ x, v x ∂(deltaOneMeasure q) := by
    intro v hv
    have hv_img : toKRWeakStar e v ∈ toKRWeakStar e '' krWeakStarClosedConvexCone e 𝒱 :=
      ⟨v, subset_krWeakStarClosedConvexCone e 𝒱 hv, rfl⟩
    have h0 : 0 ≤ Φ (toKRWeakStar e v) := by
      change 0 ≤ -(Ψ (toKRWeakStar e v))
      linarith [hΨ_nonpos _ hv_img]
    rw [hΦ_eq v, hμ, krIntegral_smul_lipZero, krIntegral_pDiffKR_lipZero] at h0
    have hsub : 0 ≤ ∫ x, v x ∂(deltaOneMeasure p) - ∫ x, v x ∂(deltaOneMeasure q) :=
      nonneg_of_mul_nonneg_right h0 hα_pos
    linarith
  have h𝒰_pq : ∀ u ∈ 𝒰, ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q) :=
    (hsame p q).2 h𝒱_pq
  have hu₀_ge : ∫ x, u₀ x ∂(deltaOneMeasure p) ≥ ∫ x, u₀ x ∂(deltaOneMeasure q) :=
    ((krWeakStarClosedConvexCone_same_preorder e 𝒰 p q).2 h𝒰_pq) u₀ hu₀
  rw [hΦ_eq u₀, hμ, krIntegral_smul_lipZero, krIntegral_pDiffKR_lipZero] at hΦ_u₀_neg
  have hprod : 0 ≤ α * (∫ x, u₀ x ∂(deltaOneMeasure p) - ∫ x, u₀ x ∂(deltaOneMeasure q)) :=
    mul_nonneg hα0 (sub_nonneg.2 hu₀_ge)
  linarith

/-- **KR-weak* cone uniqueness theorem**: two subsets `𝒰, 𝒱 ⊆ LipZero X e` represent the same
preorder on `Δ₁(X)` iff they generate the same KR-weak* closed convex cone. -/
theorem same_preorder_iff_eq_krWeakStarClosedConvexCone (e : X) (𝒰 𝒱 : Set (LipZero X e)) :
    (∀ p q : WassersteinSpace 1 X,
      (∀ u ∈ 𝒰, ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q)) ↔
      (∀ v ∈ 𝒱, ∫ x, v x ∂(deltaOneMeasure p) ≥ ∫ x, v x ∂(deltaOneMeasure q))) ↔
    krWeakStarClosedConvexCone e 𝒰 = krWeakStarClosedConvexCone e 𝒱 := by
  constructor
  · intro hsame
    refine subset_antisymm
      (subset_krWeakStarClosedConvexCone_of_same_preorder e hsame)
      (subset_krWeakStarClosedConvexCone_of_same_preorder e fun p q ↦ (hsame p q).symm)
  · intro heq p q
    rw [← krWeakStarClosedConvexCone_same_preorder e 𝒰 p q,
      ← krWeakStarClosedConvexCone_same_preorder e 𝒱 p q, heq]

end KRWeakStarTopology

/-! ### 3. Section 4.5: Proper Representations and Theorem 4.10 (`main.tex:1191-1244`) -/

section ProperRepresentation

section ProperDefs

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A family `𝒰 : Set (X → ℝ)` is strictly `r`-increasing on `S ⊆ Δ(X)` if `StrictPart r p q`
for `p, q ∈ S` implies `∫ u dp > ∫ u dq` for all `u ∈ 𝒰`. -/
def IsStrictlyIncreasingOn (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) (𝒰 : Set (X → ℝ)) : Prop :=
  ∀ ⦃p q : ProbabilityMeasure X⦄, p ∈ S → q ∈ S → StrictPart r p q →
    ∀ u ∈ 𝒰, ∫ x, u x ∂(p : Measure X) > ∫ x, u x ∂(q : Measure X)

omit [MetricSpace X] in
theorem isStrictlyIncreasingOn_def (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) (𝒰 : Set (X → ℝ)) :
    IsStrictlyIncreasingOn S r 𝒰 =
      (∀ ⦃p q : ProbabilityMeasure X⦄, p ∈ S → q ∈ S → StrictPart r p q →
        ∀ u ∈ 𝒰, ∫ x, u x ∂(p : Measure X) > ∫ x, u x ∂(q : Measure X)) := by
  rw [IsStrictlyIncreasingOn]

omit [MetricSpace X] in
@[simp]
theorem isStrictlyIncreasingOn_iff (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) (𝒰 : Set (X → ℝ)) :
    IsStrictlyIncreasingOn S r 𝒰 ↔
      ∀ ⦃p q : ProbabilityMeasure X⦄, p ∈ S → q ∈ S → StrictPart r p q →
        ∀ u ∈ 𝒰, ∫ x, u x ∂(p : Measure X) > ∫ x, u x ∂(q : Measure X) := by
  rw [IsStrictlyIncreasingOn]

/-- A family `𝒱 ⊆ LipZero X e` is a proper `LipZero X e` Bernoulli multi-utility for `r` if it
represents `r` (`IsLipZeroMultiUtility r 𝒱`) and is strictly `r`-increasing
(`IsStrictlyIncreasingLipZero r 𝒱`). -/
def IsProperLipZeroMultiUtility {e : X}
    (r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop) (𝒱 : Set (LipZero X e)) : Prop :=
  IsLipZeroMultiUtility r 𝒱 ∧ IsStrictlyIncreasingLipZero r 𝒱

theorem isProperLipZeroMultiUtility_def {e : X}
    (r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop) (𝒱 : Set (LipZero X e)) :
    IsProperLipZeroMultiUtility r 𝒱 =
      (IsLipZeroMultiUtility r 𝒱 ∧ IsStrictlyIncreasingLipZero r 𝒱) := by
  rw [IsProperLipZeroMultiUtility]

@[simp]
theorem isProperLipZeroMultiUtility_iff {e : X}
    (r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop) (𝒱 : Set (LipZero X e)) :
    IsProperLipZeroMultiUtility r 𝒱 ↔
      IsLipZeroMultiUtility r 𝒱 ∧ IsStrictlyIncreasingLipZero r 𝒱 := by
  rw [IsProperLipZeroMultiUtility]

/-- The convex hull of any proper `LipZero X e` multi-utility is again a proper `LipZero X e`
multi-utility. -/
theorem isProperLipZeroMultiUtility_convexHull [OpensMeasurableSpace X] {e : X}
    {r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop} {𝒱 : Set (LipZero X e)}
    (h𝒱 : IsProperLipZeroMultiUtility r 𝒱) :
    IsProperLipZeroMultiUtility r (convexHull ℝ 𝒱) := by
  rw [isProperLipZeroMultiUtility_iff] at h𝒱 ⊢
  obtain ⟨hrep, hinc⟩ := h𝒱
  constructor
  · refine isLipZeroMultiUtility_of_subset_between hrep (subset_convexHull ℝ 𝒱) ?_
    refine convexHull_min (fun v hv ↦ ?_) (convex_maximalLipZeroCone e r)
    rw [mem_maximalLipZeroCone_iff]
    intro p q hpq
    exact ((isLipZeroMultiUtility_iff r 𝒱).1 hrep p q).1 hpq v hv
  · rw [isStrictlyIncreasingLipZero_iff] at hinc ⊢
    intro p q hpq
    let S : Set (LipZero X e) :=
      {u : LipZero X e | ∫ x, u x ∂(deltaOneMeasure p) > ∫ x, u x ∂(deltaOneMeasure q)}
    have hS_conv : Convex ℝ S := by
      intro u₁ hu₁ u₂ hu₂ a b ha hb hab
      change ∫ x, u₁ x ∂(deltaOneMeasure p) > ∫ x, u₁ x ∂(deltaOneMeasure q) at hu₁
      change ∫ x, u₂ x ∂(deltaOneMeasure p) > ∫ x, u₂ x ∂(deltaOneMeasure q) at hu₂
      change ∫ x, (a • u₁ + b • u₂) x ∂(deltaOneMeasure p) >
        ∫ x, (a • u₁ + b • u₂) x ∂(deltaOneMeasure q)
      have h1 := krIntegral_pDiffKR_lipZero p q (a • u₁ + b • u₂)
      have h2 := krIntegral_pDiffKR_lipZero p q u₁
      have h3 := krIntegral_pDiffKR_lipZero p q u₂
      have hlin : krIntegral (pDiffKR p q) ⇑(a • u₁ + b • u₂) =
          a * krIntegral (pDiffKR p q) u₁ + b * krIntegral (pDiffKR p q) u₂ := by
        rw [krIntegral_lipZero_add, krIntegral_lipZero_smul, krIntegral_lipZero_smul]
      have hd₁ : 0 < krIntegral (pDiffKR p q) u₁ := by linarith
      have hd₂ : 0 < krIntegral (pDiffKR p q) u₂ := by linarith
      have hpos : 0 < a * krIntegral (pDiffKR p q) u₁ + b * krIntegral (pDiffKR p q) u₂ := by
        rcases ha.eq_or_lt with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · nlinarith
      linarith
    have hsub : convexHull ℝ 𝒱 ⊆ S := convexHull_min (fun v hv ↦ hinc p q hpq v hv) hS_conv
    intro v hv
    exact hsub hv

end ProperDefs

section Theorem4_10

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Proper expected Lipschitz multi-utility theorem**: a preorder `r` on `Δ₁(X)` is
Lipschitz and affine iff it admits a nonempty convex proper `LipZero X e` Bernoulli
multi-utility. -/
theorem exists_convex_proper_lipZeroMultiUtility_iff (e : X)
    {r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (WassersteinSpace 1 X) r) :
    (IsLipschitzPreorder r ∧ IsAffinePreorder r) ↔
      ∃ 𝒱 : Set (LipZero X e), 𝒱.Nonempty ∧ Convex ℝ 𝒱 ∧ IsProperLipZeroMultiUtility r 𝒱 := by
  constructor
  · intro h
    obtain ⟨𝒰, h𝒰_ne, h𝒰_cl, -, h𝒰_ball, h𝒰_rep⟩ :=
      (exists_weakStarClosed_convex_unitBall_multiUtility_iff e hpre).1 h
    have h𝒰_bdd : Bornology.IsBounded 𝒰 := Metric.isBounded_closedBall.subset h𝒰_ball
    have : TopologicalSpace.SeparableSpace (lipZeroToWeakDual e '' 𝒰) :=
      separableSpace_of_isBounded_of_isClosed_weakDual e h𝒰_bdd h𝒰_cl
    have : Nonempty (lipZeroToWeakDual e '' 𝒰) :=
      let ⟨w, hw⟩ := h𝒰_ne
      ⟨⟨lipZeroToWeakDual e w, w, hw, rfl⟩⟩
    let d : ℕ → (lipZeroToWeakDual e '' 𝒰) :=
      TopologicalSpace.denseSeq (lipZeroToWeakDual e '' 𝒰)
    let u : ℕ → LipZero X e := fun n ↦ (lipZeroToWeakDual e).symm (d n).1
    have hu_mem (n : ℕ) : u n ∈ 𝒰 := by
      rcases (d n).2 with ⟨w, hw, hweq⟩
      have heq : u n = w := by
        dsimp [u]
        rw [← hweq, (lipZeroToWeakDual e).symm_apply_apply]
      exact heq ▸ hw
    have hu_norm (n : ℕ) : ‖u n‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using h𝒰_ball (hu_mem n)
    have hgeom : Summable (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1)) := by
      simpa only [one_div, Function.comp_def] using
        summable_geometric_two.comp_injective Nat.succ_injective
    have hsumm : Summable (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ (n + 1)) • u n) := by
      refine Summable.of_norm_bounded hgeom fun n ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc ((2 : ℝ)⁻¹) ^ (n + 1) * ‖u n‖
          ≤ ((2 : ℝ)⁻¹) ^ (n + 1) * 1 := mul_le_mul_of_nonneg_left (hu_norm n) (by positivity)
        _ = ((2 : ℝ)⁻¹) ^ (n + 1) := mul_one _
    let v : LipZero X e := ∑' n : ℕ, ((2 : ℝ)⁻¹ ^ (n + 1)) • u n
    have hv_kr (p q : WassersteinSpace 1 X) :
        krIntegral (pDiffKR p q) v =
          ∑' n : ℕ, ((2 : ℝ)⁻¹ ^ (n + 1)) * krIntegral (pDiffKR p q) (u n) := by
      let Φ : StrongDual ℝ (LipZero X e) :=
        OptimalTransport.toLipZeroDual X e (krToArensEells X (pDiffKR p q))
      have hΦ_apply (f : LipZero X e) : Φ f = krIntegral (pDiffKR p q) f := by
        rw [OptimalTransport.toLipZeroDual_apply, arensEellsDualEquiv_symm_krToArensEells]
      rw [← hΦ_apply v, Φ.map_tsum hsumm]
      congr 1
      ext n
      rw [map_smul, smul_eq_mul, hΦ_apply]
    have hv_nonneg {p q : WassersteinSpace 1 X} (hpq : r p q) :
        0 ≤ krIntegral (pDiffKR p q) v := by
      rw [hv_kr p q]
      refine tsum_nonneg fun n ↦ mul_nonneg (by positivity) ?_
      rw [krIntegral_pDiffKR_lipZero]
      exact sub_nonneg.2 (((isLipZeroMultiUtility_iff r 𝒰).1 h𝒰_rep p q).1 hpq (u n) (hu_mem n))
    have hv_pos {p q : WassersteinSpace 1 X} (hpq : StrictPart r p q) :
        0 < krIntegral (pDiffKR p q) v := by
      obtain ⟨hge, hnot⟩ := (strictPart_apply r p q).1 hpq
      rw [isLipZeroMultiUtility_iff] at h𝒰_rep
      rw [h𝒰_rep q p] at hnot
      push Not at hnot
      obtain ⟨w₀, hw₀𝒰, hw₀_lt⟩ := hnot
      let U : Set (lipZeroToWeakDual e '' 𝒰) :=
        {y | 0 < y.1 (krToArensEells X (pDiffKR p q))}
      have hU_open : IsOpen U :=
        isOpen_lt continuous_const ((WeakDual.eval_continuous _).comp continuous_subtype_val)
      have hU_ne : U.Nonempty := by
        refine ⟨⟨lipZeroToWeakDual e w₀, w₀, hw₀𝒰, rfl⟩, ?_⟩
        change 0 < lipZeroToWeakDual e w₀ (krToArensEells X (pDiffKR p q))
        rw [lipZeroToWeakDual_apply, arensEellsDualEquiv_symm_krToArensEells,
          krIntegral_pDiffKR_lipZero]
        linarith
      obtain ⟨n₀, hn₀U⟩ :=
        (TopologicalSpace.denseRange_denseSeq (lipZeroToWeakDual e '' 𝒰)).exists_mem_open
          hU_open hU_ne
      have hn₀_pos : 0 < krIntegral (pDiffKR p q) (u n₀) := by
        change 0 < (d n₀).1 (krToArensEells X (pDiffKR p q)) at hn₀U
        have heq : (d n₀).1 (krToArensEells X (pDiffKR p q)) =
            krIntegral (pDiffKR p q) (u n₀) := by
          dsimp [u]
          conv_lhs => rw [← (lipZeroToWeakDual e).apply_symm_apply (d n₀).1]
          rw [lipZeroToWeakDual_apply, arensEellsDualEquiv_symm_krToArensEells]
        linarith
      let Φ : StrongDual ℝ (LipZero X e) :=
        OptimalTransport.toLipZeroDual X e (krToArensEells X (pDiffKR p q))
      have hsumm_real :
          Summable (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ (n + 1)) * krIntegral (pDiffKR p q) (u n)) := by
        have hcomp := hsumm.map Φ Φ.continuous
        refine hcomp.congr fun n ↦ ?_
        change Φ (((2 : ℝ)⁻¹ ^ (n + 1)) • u n) = _
        rw [map_smul, smul_eq_mul, OptimalTransport.toLipZeroDual_apply,
          arensEellsDualEquiv_symm_krToArensEells]
      have hterm_nonneg (n : ℕ) :
          0 ≤ ((2 : ℝ)⁻¹ ^ (n + 1)) * krIntegral (pDiffKR p q) (u n) := by
        refine mul_nonneg (by positivity) ?_
        rw [krIntegral_pDiffKR_lipZero]
        exact sub_nonneg.2 ((h𝒰_rep p q).1 hge (u n) (hu_mem n))
      have hterm_pos :
          0 < ((2 : ℝ)⁻¹ ^ (n₀ + 1)) * krIntegral (pDiffKR p q) (u n₀) :=
        mul_pos (by positivity) hn₀_pos
      rw [hv_kr p q]
      exact hterm_pos.trans_le (hsumm_real.le_tsum n₀ fun n _ ↦ hterm_nonneg n)
    let 𝒱₀ : Set (LipZero X e) :=
      {f | ∃ w ∈ 𝒰, ∃ n : ℕ, f = w + ((n : ℝ) + 1)⁻¹ • v}
    have h𝒱₀_ne : 𝒱₀.Nonempty :=
      let ⟨w, hw⟩ := h𝒰_ne
      ⟨w + ((0 : ℕ) + 1 : ℝ)⁻¹ • v, w, hw, 0, rfl⟩
    have h𝒱₀_proper : IsProperLipZeroMultiUtility r 𝒱₀ := by
      rw [isProperLipZeroMultiUtility_iff, isLipZeroMultiUtility_iff,
        isStrictlyIncreasingLipZero_iff]
      refine ⟨fun p q ↦ ⟨?_, ?_⟩, fun p q hpq f hf ↦ ?_⟩
      · rintro hpq _ ⟨w, hw, n, rfl⟩
        have h1 := krIntegral_pDiffKR_lipZero p q (w + ((n : ℝ) + 1)⁻¹ • v)
        have h2 := krIntegral_lipZero_add (pDiffKR p q) w (((n : ℝ) + 1)⁻¹ • v)
        have h3 := krIntegral_lipZero_smul (pDiffKR p q) ((n : ℝ) + 1)⁻¹ v
        have hw_ge := ((isLipZeroMultiUtility_iff r 𝒰).1 h𝒰_rep p q).1 hpq w hw
        have hw_kr : 0 ≤ krIntegral (pDiffKR p q) w := by
          rw [krIntegral_pDiffKR_lipZero]; linarith
        have hv_ge := hv_nonneg hpq
        have hpos : 0 ≤ ((n : ℝ) + 1)⁻¹ * krIntegral (pDiffKR p q) v :=
          mul_nonneg (by positivity) hv_ge
        linarith
      · intro hall
        by_contra hnpq
        rw [isLipZeroMultiUtility_iff] at h𝒰_rep
        rw [h𝒰_rep p q] at hnpq
        push Not at hnpq
        obtain ⟨w, hw𝒰, hw_lt⟩ := hnpq
        have hw_neg : krIntegral (pDiffKR p q) w < 0 := by
          rw [krIntegral_pDiffKR_lipZero]; linarith
        have hpos_neg : 0 < -krIntegral (pDiffKR p q) w := neg_pos.2 hw_neg
        obtain ⟨n, hn⟩ :=
          exists_nat_gt (|krIntegral (pDiffKR p q) v| / (-krIntegral (pDiffKR p q) w))
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hdiv :
            |krIntegral (pDiffKR p q) v| / ((n : ℝ) + 1) < -krIntegral (pDiffKR p q) w := by
          rw [div_lt_iff₀ hn1]
          have hlt :
              |krIntegral (pDiffKR p q) v| / (-krIntegral (pDiffKR p q) w) < (n : ℝ) + 1 :=
            hn.trans (lt_add_one _)
          exact (div_lt_iff₀ hpos_neg).1 hlt |> fun h ↦ by linarith
        have hge := hall (w + ((n : ℝ) + 1)⁻¹ • v) ⟨w, hw𝒰, n, rfl⟩
        have hkr_ge : 0 ≤ krIntegral (pDiffKR p q) ⇑(w + ((n : ℝ) + 1)⁻¹ • v) := by
          rw [krIntegral_pDiffKR_lipZero]; linarith
        rw [krIntegral_lipZero_add, krIntegral_lipZero_smul] at hkr_ge
        have hle_abs : ((n : ℝ) + 1)⁻¹ * krIntegral (pDiffKR p q) v ≤
            |krIntegral (pDiffKR p q) v| / ((n : ℝ) + 1) := by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        linarith
      · rcases hf with ⟨w, hw𝒰, n, rfl⟩
        have h1 := krIntegral_pDiffKR_lipZero p q (w + ((n : ℝ) + 1)⁻¹ • v)
        have h2 := krIntegral_lipZero_add (pDiffKR p q) w (((n : ℝ) + 1)⁻¹ • v)
        have h3 := krIntegral_lipZero_smul (pDiffKR p q) ((n : ℝ) + 1)⁻¹ v
        have hw_ge :=
          ((isLipZeroMultiUtility_iff r 𝒰).1 h𝒰_rep p q).1
            ((strictPart_apply r p q).1 hpq).1 w hw𝒰
        have hw_kr : 0 ≤ krIntegral (pDiffKR p q) w := by
          rw [krIntegral_pDiffKR_lipZero]; linarith
        have hv_gt : 0 < ((n : ℝ) + 1)⁻¹ * krIntegral (pDiffKR p q) v :=
          mul_pos (by positivity) (hv_pos hpq)
        linarith
    exact ⟨convexHull ℝ 𝒱₀, h𝒱₀_ne.mono (subset_convexHull ℝ 𝒱₀), convex_convexHull ℝ 𝒱₀,
      isProperLipZeroMultiUtility_convexHull h𝒱₀_proper⟩
  · rintro ⟨𝒱, -, -, h𝒱⟩
    rw [isProperLipZeroMultiUtility_iff] at h𝒱
    exact (expected_lipschitz_multi_utility_lipZero_iff e hpre).2 ⟨𝒱, h𝒱.1⟩

end Theorem4_10

end ProperRepresentation

/-! ### 4. Section 4.6: Impossibility Theorem (Proposition 4.11, `main.tex:1246-1288`) -/

section Impossibility

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

private lemma isOpen_strictUpperContour_of_proper_weakStarCompact (e : X)
    {r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop} {𝒰 : Set (LipZero X e)}
    (h𝒰 : IsProperLipZeroMultiUtility r 𝒰) (hcomp : IsWeakStarCompactLipZero e 𝒰)
    (h𝒰_ne : 𝒰.Nonempty) (q : WassersteinSpace 1 X) :
    @IsOpen (WassersteinSpace 1 X) (w1Topology X)
      {p : WassersteinSpace 1 X | StrictPart r p q} := by
  let _instM : MetricSpace (WassersteinSpace 1 X) := w1MetricSpace X
  obtain ⟨M, hM0, hM⟩ := isBounded_of_isWeakStarCompactLipZero e hcomp
  rw [isWeakStarCompactLipZero_iff] at hcomp
  rw [isProperLipZeroMultiUtility_iff, isLipZeroMultiUtility_iff,
    isStrictlyIncreasingLipZero_iff] at h𝒰
  obtain ⟨hrep, hinc⟩ := h𝒰
  rw [Metric.isOpen_iff]
  intro p hpq
  let φ : WeakDual ℝ (ArensEellsSpace X) → ℝ := fun Ψ ↦ Ψ (krToArensEells X (pDiffKR p q))
  have hφ_cont : Continuous φ := WeakDual.eval_continuous _
  obtain ⟨Ψ₀, hΨ₀K, hΨ₀_min⟩ := hcomp.exists_isMinOn (h𝒰_ne.image _) hφ_cont.continuousOn
  rcases hΨ₀K with ⟨u₀, hu₀𝒰, rfl⟩
  set ε : ℝ := krIntegral (pDiffKR p q) u₀
  have hε_pos : 0 < ε := by
    dsimp [ε]
    rw [krIntegral_pDiffKR_lipZero]
    exact sub_pos.2 (hinc p q hpq u₀ hu₀𝒰)
  have hM1_pos : 0 < M + 1 := by linarith
  refine ⟨ε / (M + 1), div_pos hε_pos hM1_pos, fun p' hp' ↦ ?_⟩
  rw [Metric.mem_ball] at hp'
  have hw1 : w1Dist p' p < ε / (M + 1) := by
    simpa [dist_w1MetricSpace_eq] using hp'
  have hall_pos : ∀ u ∈ 𝒰,
      ∫ x, u x ∂(deltaOneMeasure p') > ∫ x, u x ∂(deltaOneMeasure q) := by
    intro u hu
    have hmin : ε ≤ krIntegral (pDiffKR p q) u := by
      have hle := hΨ₀_min ⟨u, hu, rfl⟩
      dsimp [φ] at hle
      simpa [ε, lipZeroToWeakDual_apply, arensEellsDualEquiv_symm_krToArensEells] using hle
    have hdiff : krIntegral (pDiffKR p' q) u =
        krIntegral (pDiffKR p' p) u + krIntegral (pDiffKR p q) u := by
      rw [← krIntegral_add_lipZero, pDiffKR_add_pDiffKR]
    have hbd : |krIntegral (pDiffKR p' p) u| < ε := by
      calc |krIntegral (pDiffKR p' p) u|
          ≤ ‖u‖ * krNorm (pDiffKR p' p) := abs_krIntegral_lipZero_le _ u
        _ = ‖u‖ * w1Dist p' p := by rw [krNorm_pDiffKR_eq_w1Dist]
        _ ≤ M * w1Dist p' p := mul_le_mul_of_nonneg_right (hM u hu) (w1Dist_nonneg p' p)
        _ ≤ (M + 1) * w1Dist p' p :=
            mul_le_mul_of_nonneg_right (by linarith) (w1Dist_nonneg p' p)
        _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hw1 hM1_pos
        _ = ε := mul_div_cancel₀ ε hM1_pos.ne'
    have hneg : -ε < krIntegral (pDiffKR p' p) u := (abs_lt.1 hbd).1
    have hpos : 0 < krIntegral (pDiffKR p' q) u := by linarith
    rw [krIntegral_pDiffKR_lipZero] at hpos
    linarith
  rw [mem_ofPred_eq, strictPart_apply]
  refine ⟨(hrep p' q).2 fun u hu ↦ (hall_pos u hu).le, fun hqp' ↦ ?_⟩
  have hge := (hrep q p').1 hqp' u₀ hu₀𝒰
  linarith [hall_pos u₀ hu₀𝒰]

/-- **Completeness under weak*-compact proper representations**: if a preorder `r` on `Δ₁(X)`
has nonempty strict part and admits a `LipZero X e` multi-utility that is both strictly
`r`-increasing (proper) and weak*-compact, then `r` must be total. -/
theorem total_of_strictlyIncreasing_weakStarCompact (e : X)
    {r : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop}
    (hstrict : ∃ a b : WassersteinSpace 1 X, StrictPart r a b)
    {𝒰 : Set (LipZero X e)}
    (h𝒰 : IsProperLipZeroMultiUtility r 𝒰) (hcomp : IsWeakStarCompactLipZero e 𝒰) :
    Std.Total r := by
  have hlip : IsLipschitzMultiUtility r ((fun u : LipZero X e ↦ (u : X → ℝ)) '' 𝒰) :=
    (isLipZeroMultiUtility_iff_isLipschitzMultiUtility r 𝒰).1
      ((isProperLipZeroMultiUtility_iff r 𝒰).1 h𝒰).1
  have hpre : IsPreorder (WassersteinSpace 1 X) r := hlip.isPreorder
  have hcont : IsW1ContinuousPreorder r := isW1ContinuousPreorder_of_isLipschitzMultiUtility hlip
  have h𝒰_ne : 𝒰.Nonempty := by
    obtain ⟨a, b, hab⟩ := hstrict
    have hnba := ((strictPart_apply r a b).1 hab).2
    have hrep := ((isProperLipZeroMultiUtility_iff r 𝒰).1 h𝒰).1
    rw [isLipZeroMultiUtility_iff] at hrep
    rw [hrep b a] at hnba
    push Not at hnba
    obtain ⟨u, hu, -⟩ := hnba
    exact ⟨u, hu⟩
  have hopen_gt : ∀ q : WassersteinSpace 1 X,
      @IsOpen (WassersteinSpace 1 X) (w1Topology X)
        {p : WassersteinSpace 1 X | StrictPart r p q} :=
    isOpen_strictUpperContour_of_proper_weakStarCompact e h𝒰 hcomp h𝒰_ne
  let rOp : WassersteinSpace 1 X → WassersteinSpace 1 X → Prop := fun p q ↦ r q p
  let 𝒰Neg : Set (LipZero X e) := Neg.neg '' 𝒰
  have h𝒰Neg : IsProperLipZeroMultiUtility rOp 𝒰Neg := by
    rw [isProperLipZeroMultiUtility_iff] at h𝒰 ⊢
    rw [isLipZeroMultiUtility_iff, isStrictlyIncreasingLipZero_iff] at h𝒰 ⊢
    refine ⟨fun p q ↦ ?_, fun p q hpq v hv ↦ ?_⟩
    · rw [show rOp p q ↔ r q p from Iff.rfl, h𝒰.1 q p]
      constructor
      · rintro h _ ⟨u, hu, rfl⟩
        have hneg (m : WassersteinSpace 1 X) :
            ∫ x, (-u) x ∂(deltaOneMeasure m) = -∫ x, u x ∂(deltaOneMeasure m) := by
          simpa only [LipZero.neg_apply] using integral_neg (fun x ↦ u x)
        rw [hneg p, hneg q]
        linarith [h u hu]
      · intro h u hu
        have h1 := h (-u) ⟨u, hu, rfl⟩
        have hneg (m : WassersteinSpace 1 X) :
            ∫ x, (-u) x ∂(deltaOneMeasure m) = -∫ x, u x ∂(deltaOneMeasure m) := by
          simpa only [LipZero.neg_apply] using integral_neg (fun x ↦ u x)
        rw [hneg p, hneg q] at h1
        linarith
    · rcases hv with ⟨u, hu, rfl⟩
      have hpq' : StrictPart r q p :=
        (strictPart_apply r q p).2 ((strictPart_apply rOp p q).1 hpq)
      have hgt := h𝒰.2 q p hpq' u hu
      have hneg (m : WassersteinSpace 1 X) :
          ∫ x, (-u) x ∂(deltaOneMeasure m) = -∫ x, u x ∂(deltaOneMeasure m) := by
        simpa only [LipZero.neg_apply] using integral_neg (fun x ↦ u x)
      rw [hneg p, hneg q]
      linarith
  have hcompNeg : IsWeakStarCompactLipZero e 𝒰Neg := by
    rw [isWeakStarCompactLipZero_iff] at hcomp ⊢
    have himg : lipZeroToWeakDual e '' 𝒰Neg =
        Neg.neg '' (lipZeroToWeakDual e '' 𝒰) := by
      ext Ψ
      simp only [𝒰Neg, mem_image, exists_exists_and_eq_and, map_neg]
    rw [himg]
    exact hcomp.image continuous_neg
  have hopen_lt : ∀ q : WassersteinSpace 1 X,
      @IsOpen (WassersteinSpace 1 X) (w1Topology X)
        {p : WassersteinSpace 1 X | StrictPart r q p} := fun q ↦ by
    have h := isOpen_strictUpperContour_of_proper_weakStarCompact e h𝒰Neg hcompNeg
      (h𝒰_ne.image _) q
    simpa only [strictPart_apply, rOp] using h
  have : Nonempty X := ⟨e⟩
  let _instT : TopologicalSpace (WassersteinSpace 1 X) := w1Topology X
  have _instC : ConnectedSpace (WassersteinSpace 1 X) := connectedSpace_deltaOne
  exact schmeidler_total_of_connected hpre ((isW1ContinuousPreorder_iff r).1 hcont)
    hstrict hopen_gt hopen_lt

end Impossibility

attribute [nolint defsWithUnderscore]
  IsProperLipZeroMultiUtility IsStrictlyIncreasingOn KRWeakStar krPairing
  krWeakStarClosedConvexCone maximalLipZeroCone toKRWeakStar

end Papers.arxiv_2104_11205
