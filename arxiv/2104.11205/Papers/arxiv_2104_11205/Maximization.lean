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

public import Papers.arxiv_2104_11205.KantorovichRubinstein
public import Papers.arxiv_2104_11205.Preorders
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Section 5: Maximization of Lipschitz Affine Preorders

Formalizes Section 5 (`main.tex`, lines 1408–1483) of Ok & Weaver,
*Lipschitz Bernoulli utility functions* (`arXiv:2104.11205v1`) under standard Lean axioms:

1. **Definitions (`main.tex:1414-1433`)**: `IsWeakStarCompactLipZero`,
   `IsStrictlyIncreasingLipZero`, `maxSet`, and `argMaxSet` together with their `_def` and
   `@[simp]` membership/iff APIs.
2. **Phelps Proposition 1.1 barycenter lemma (`main.tex:1439-1459`)**:
   - `isBounded_of_isWeakStarCompactLipZero` via Banach–Steinhaus on
     `OptimalTransport.ArensEellsSpace X`.
   - `existsUnique_barycenter_lipZero`, `barycenter_integral_eq`, and eq. (21)
     (`biUnion_argMaxSet_eq_biUnion_probMeasure`).
3. **Counterexamples to literal Proposition 5.1 (`maximization_nonconvex_counterexample`,
   `maximization_empty_utility_counterexample`)**: explicit witnesses showing why convexity of
   `P` and nonemptiness of `𝒰` are required for the upper maximizer inclusion.
4. **Repaired Proposition 5.1 (`maximization_repaired`)**: `biUnion_argMaxSet_subset_maxSet`
   (unconditional on convexity of `P`), `maxSet_subset_biUnion_argMaxSet` (under
   `IsDeltaOneConvex P` and `𝒰.Nonempty`), and the combined sandwich inclusion.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open OptimalTransport (LipZero ArensEellsSpace)
open TauCeti (WassersteinSpace)
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2104_11205

/-! ### 1. Definitions (`main.tex:1414-1433`) -/

section Defs

/-- A subset `𝒰 ⊆ LipZero X e` is weak*-compact if its image under `lipZeroToWeakDual e` is
compact in `WeakDual ℝ (ArensEellsSpace X)`. -/
def IsWeakStarCompactLipZero {X : Type*} [MetricSpace X] (e : X)
    (𝒰 : Set (OptimalTransport.LipZero X e)) : Prop :=
  IsCompact (lipZeroToWeakDual e '' 𝒰)

theorem isWeakStarCompactLipZero_def {X : Type*} [MetricSpace X] (e : X)
    (𝒰 : Set (OptimalTransport.LipZero X e)) :
    IsWeakStarCompactLipZero e 𝒰 = IsCompact (lipZeroToWeakDual e '' 𝒰) := by
  rw [IsWeakStarCompactLipZero]

@[simp]
theorem isWeakStarCompactLipZero_iff {X : Type*} [MetricSpace X] (e : X)
    (𝒰 : Set (OptimalTransport.LipZero X e)) :
    IsWeakStarCompactLipZero e 𝒰 ↔ IsCompact (lipZeroToWeakDual e '' 𝒰) := by
  rw [IsWeakStarCompactLipZero]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A set `𝒱 ⊆ LipZero X e` is strictly `r`-increasing if `StrictPart r p q` implies
`∫ v dp > ∫ v dq` for every `v ∈ 𝒱`. -/
def IsStrictlyIncreasingLipZero {e : X}
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop)
    (𝒱 : Set (OptimalTransport.LipZero X e)) : Prop :=
  ∀ p q, StrictPart r p q → ∀ v ∈ 𝒱,
    ∫ x, v x ∂(deltaOneMeasure p) > ∫ x, v x ∂(deltaOneMeasure q)

theorem isStrictlyIncreasingLipZero_def {e : X}
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop)
    (𝒱 : Set (OptimalTransport.LipZero X e)) :
    IsStrictlyIncreasingLipZero r 𝒱 =
      (∀ p q, StrictPart r p q → ∀ v ∈ 𝒱,
        ∫ x, v x ∂(deltaOneMeasure p) > ∫ x, v x ∂(deltaOneMeasure q)) := by
  rw [IsStrictlyIncreasingLipZero]

@[simp]
theorem isStrictlyIncreasingLipZero_iff {e : X}
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop)
    (𝒱 : Set (OptimalTransport.LipZero X e)) :
    IsStrictlyIncreasingLipZero r 𝒱 ↔
      ∀ p q, StrictPart r p q → ∀ v ∈ 𝒱,
        ∫ x, v x ∂(deltaOneMeasure p) > ∫ x, v x ∂(deltaOneMeasure q) := by
  rw [IsStrictlyIncreasingLipZero]

/-- The set `MAX(P, r)` of `r`-maximal lotteries in `P ⊆ Δ₁(X)`. -/
def maxSet (P : Set (TauCeti.WassersteinSpace 1 X))
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    Set (TauCeti.WassersteinSpace 1 X) :=
  {p ∈ P | ∀ q ∈ P, ¬ StrictPart r q p}

theorem maxSet_def (P : Set (TauCeti.WassersteinSpace 1 X))
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    maxSet P r = {p ∈ P | ∀ q ∈ P, ¬ StrictPart r q p} := by
  rw [maxSet]

@[simp]
theorem mem_maxSet_iff (P : Set (TauCeti.WassersteinSpace 1 X))
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop)
    (p : TauCeti.WassersteinSpace 1 X) :
    p ∈ maxSet P r ↔ p ∈ P ∧ ∀ q ∈ P, ¬ StrictPart r q p := by
  rw [maxSet]
  rfl

/-- The set `argmax_{p ∈ P} ∫ u dp` of maximizers of expected utility `u` over `P ⊆ Δ₁(X)`. -/
def argMaxSet (P : Set (TauCeti.WassersteinSpace 1 X)) (u : X → ℝ) :
    Set (TauCeti.WassersteinSpace 1 X) :=
  {p ∈ P | ∀ q ∈ P, ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q)}

theorem argMaxSet_def (P : Set (TauCeti.WassersteinSpace 1 X)) (u : X → ℝ) :
    argMaxSet P u =
      {p ∈ P | ∀ q ∈ P, ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q)} := by
  rw [argMaxSet]

@[simp]
theorem mem_argMaxSet_iff (P : Set (TauCeti.WassersteinSpace 1 X)) (u : X → ℝ)
    (p : TauCeti.WassersteinSpace 1 X) :
    p ∈ argMaxSet P u ↔
      p ∈ P ∧ ∀ q ∈ P, ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q) := by
  rw [argMaxSet]
  rfl

end Defs

/-! ### 2. Phelps Proposition 1.1 Barycenter Lemma (`main.tex:1439-1459`) -/

section PhelpsBarycenter

private lemma topDualPairing_separatingRight (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : (topDualPairing ℝ E).SeparatingRight := by
  intro μ hμ
  by_contra hne
  obtain ⟨φ, _, hφμ⟩ := exists_dual_vector'' ℝ μ
  have h0 := hμ φ
  change φ μ = 0 at h0
  rw [h0] at hφμ
  exact norm_ne_zero_iff.2 hne hφμ.symm

/-- Every weak*-compact subset `𝒰 ⊆ LipZero X e` is uniformly norm-bounded, by the
Banach–Steinhaus uniform boundedness principle on the Banach space `ArensEellsSpace X`. -/
theorem isBounded_of_isWeakStarCompactLipZero {X : Type*} [MetricSpace X] (e : X)
    {𝒰 : Set (OptimalTransport.LipZero X e)} (hcomp : IsWeakStarCompactLipZero e 𝒰) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ 𝒰, ‖u‖ ≤ M := by
  rw [isWeakStarCompactLipZero_iff] at hcomp
  let g : 𝒰 → StrongDual ℝ (ArensEellsSpace X) :=
    fun v ↦ (OptimalTransport.arensEellsDualEquiv X e).symm v.1
  have hpt : ∀ μ : ArensEellsSpace X, ∃ C : ℝ, ∀ v : 𝒰, ‖g v μ‖ ≤ C := by
    intro μ
    let φ : WeakDual ℝ (ArensEellsSpace X) → ℝ := fun Ψ ↦ ‖Ψ μ‖
    have hφ : Continuous φ := (WeakDual.eval_continuous μ).norm
    have hcomp_img : IsCompact (φ '' (lipZeroToWeakDual e '' 𝒰)) := hcomp.image hφ
    rcases (φ '' (lipZeroToWeakDual e '' 𝒰)).eq_empty_or_nonempty with hemp | _
    · refine ⟨0, fun v ↦ ?_⟩
      have hmem : φ (lipZeroToWeakDual e v.1) ∈ φ '' (lipZeroToWeakDual e '' 𝒰) :=
        ⟨lipZeroToWeakDual e v.1, ⟨v.1, v.2, rfl⟩, rfl⟩
      rw [hemp] at hmem
      exact False.elim hmem
    · obtain ⟨C, hC⟩ := hcomp_img.bddAbove
      refine ⟨C, fun v ↦ hC ?_⟩
      refine ⟨lipZeroToWeakDual e v.1, ⟨v.1, v.2, rfl⟩, ?_⟩
      simp [φ, g, lipZeroToWeakDual_apply]
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine ⟨max C 0, le_max_right C 0, fun u hu ↦ ?_⟩
  have h1 : ‖g ⟨u, hu⟩‖ ≤ C := hC ⟨u, hu⟩
  have hnorm : ‖g ⟨u, hu⟩‖ = ‖u‖ :=
    (OptimalTransport.arensEellsDualEquiv X e).symm.norm_map u
  exact hnorm ▸ h1.trans (le_max_left C 0)

/-- **Phelps's barycenter theorem**: every Borel probability measure `σ` on a convex weak*-compact
subset `𝒰 ⊆ LipZero X e` (equipped with the relative weak* topology and its Borel σ-algebra)
has a unique weak* barycenter `u ∈ 𝒰`. -/
theorem existsUnique_barycenter_lipZero {X : Type*} [MetricSpace X] (e : X)
    {𝒰 : Set (OptimalTransport.LipZero X e)} (hconv : Convex ℝ 𝒰)
    (hcomp : IsWeakStarCompactLipZero e 𝒰) :
    let _tU : TopologicalSpace 𝒰 :=
      TopologicalSpace.induced (fun v : 𝒰 ↦ lipZeroToWeakDual e v.1) inferInstance
    let _mU : MeasurableSpace 𝒰 := @borel 𝒰 _tU
    ∀ σ : ProbabilityMeasure 𝒰,
      ∃! u : OptimalTransport.LipZero X e, u ∈ 𝒰 ∧
        ∀ μ : OptimalTransport.ArensEellsSpace X,
          lipZeroToWeakDual e u μ = ∫ v : 𝒰, lipZeroToWeakDual e v.1 μ ∂(σ : Measure 𝒰) := by
  intro _tU _mU σ
  let _ : BorelSpace 𝒰 := ⟨rfl⟩
  obtain ⟨M, hM0, hM⟩ := isBounded_of_isWeakStarCompactLipZero e hcomp
  have hcont_eval (μ : ArensEellsSpace X) :
      Continuous fun v : 𝒰 ↦ lipZeroToWeakDual e v.1 μ :=
    (WeakDual.eval_continuous μ).comp continuous_induced_dom
  have hint_eval (μ : ArensEellsSpace X) :
      Integrable (fun v : 𝒰 ↦ lipZeroToWeakDual e v.1 μ) (σ : Measure 𝒰) := by
    refine (integrable_const (M * ‖μ‖)).mono' (hcont_eval μ).measurable.aestronglyMeasurable
      (.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, lipZeroToWeakDual_apply, ← Real.norm_eq_abs]
    calc ‖(OptimalTransport.arensEellsDualEquiv X e).symm v.1 μ‖
        ≤ ‖(OptimalTransport.arensEellsDualEquiv X e).symm v.1‖ * ‖μ‖ :=
          ContinuousLinearMap.le_opNorm _ μ
      _ = ‖v.1‖ * ‖μ‖ := by rw [(OptimalTransport.arensEellsDualEquiv X e).symm.norm_map]
      _ ≤ M * ‖μ‖ := mul_le_mul_of_nonneg_right (hM v.1 v.2) (norm_nonneg μ)
  let Φ : StrongDual ℝ (ArensEellsSpace X) :=
    LinearMap.mkContinuous
      { toFun := fun μ ↦ ∫ v : 𝒰, lipZeroToWeakDual e v.1 μ ∂(σ : Measure 𝒰)
        map_add' := fun μ₁ μ₂ ↦ by
          have heq : (fun v : 𝒰 ↦ lipZeroToWeakDual e v.1 (μ₁ + μ₂)) =
              fun v : 𝒰 ↦ lipZeroToWeakDual e v.1 μ₁ + lipZeroToWeakDual e v.1 μ₂ := by
            ext v
            rw [lipZeroToWeakDual_apply, lipZeroToWeakDual_apply, lipZeroToWeakDual_apply,
              map_add]
          rw [heq]
          exact integral_add (hint_eval μ₁) (hint_eval μ₂)
        map_smul' := fun c μ ↦ by
          have heq : (fun v : 𝒰 ↦ lipZeroToWeakDual e v.1 (c • μ)) =
              fun v : 𝒰 ↦ c * lipZeroToWeakDual e v.1 μ := by
            ext v
            rw [lipZeroToWeakDual_apply, lipZeroToWeakDual_apply, map_smul, smul_eq_mul]
          rw [heq]
          exact integral_const_mul c _ }
      M fun μ ↦ by
        change |∫ v : 𝒰, lipZeroToWeakDual e v.1 μ ∂(σ : Measure 𝒰)| ≤ M * ‖μ‖
        calc |∫ v : 𝒰, lipZeroToWeakDual e v.1 μ ∂(σ : Measure 𝒰)|
            = ‖∫ v : 𝒰, lipZeroToWeakDual e v.1 μ ∂(σ : Measure 𝒰)‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ v : 𝒰, ‖lipZeroToWeakDual e v.1 μ‖ ∂(σ : Measure 𝒰) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ : 𝒰, M * ‖μ‖ ∂(σ : Measure 𝒰) := by
              refine integral_mono (hint_eval μ).norm (integrable_const _) fun v ↦ ?_
              rw [Real.norm_eq_abs, lipZeroToWeakDual_apply, ← Real.norm_eq_abs]
              calc ‖(OptimalTransport.arensEellsDualEquiv X e).symm v.1 μ‖
                  ≤ ‖(OptimalTransport.arensEellsDualEquiv X e).symm v.1‖ * ‖μ‖ :=
                    ContinuousLinearMap.le_opNorm _ μ
                _ = ‖v.1‖ * ‖μ‖ := by
                    rw [(OptimalTransport.arensEellsDualEquiv X e).symm.norm_map]
                _ ≤ M * ‖μ‖ := mul_le_mul_of_nonneg_right (hM v.1 v.2) (norm_nonneg μ)
          _ = M * ‖μ‖ := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  let ψ : WeakDual ℝ (ArensEellsSpace X) := StrongDual.toWeakDual Φ
  let u : OptimalTransport.LipZero X e := (lipZeroToWeakDual e).symm ψ
  have hu_eq : ∀ μ : ArensEellsSpace X,
      lipZeroToWeakDual e u μ = ∫ v : 𝒰, lipZeroToWeakDual e v.1 μ ∂(σ : Measure 𝒰) := fun μ ↦ by
    rw [(lipZeroToWeakDual e).apply_symm_apply ψ]
    rfl
  have hu_mem : u ∈ 𝒰 := by
    by_contra hu_not
    let K : Set (WeakDual ℝ (ArensEellsSpace X)) := lipZeroToWeakDual e '' 𝒰
    have hK_conv : Convex ℝ K := hconv.linear_image (lipZeroToWeakDual e).toLinearMap
    have hK_closed : IsClosed K := ((isWeakStarCompactLipZero_iff e 𝒰).1 hcomp).isClosed
    have hψ_not : ψ ∉ K := by
      rintro ⟨w, hw, heq⟩
      have hwu : w = u := (lipZeroToWeakDual e).injective
        (by rw [heq, (lipZeroToWeakDual e).apply_symm_apply ψ])
      exact hu_not (hwu ▸ hw)
    let _lc : LocallyConvexSpace ℝ (WeakDual ℝ (ArensEellsSpace X)) :=
      WeakBilin.locallyConvexSpace
    obtain ⟨L, c, hKc, hcψ⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hψ_not
    let E := LinearMap.rightDualEquiv (topDualPairing ℝ (ArensEellsSpace X))
      (topDualPairing_separatingRight (ArensEellsSpace X))
    let μ₀ : ArensEellsSpace X := E.symm L
    have hL_apply (φ : WeakDual ℝ (ArensEellsSpace X)) : L φ = φ μ₀ := by
      have hL : E μ₀ = L := E.apply_symm_apply L
      rw [← hL]
      rfl
    have h_lt (v : 𝒰) : lipZeroToWeakDual e v.1 μ₀ < c := by
      rw [← hL_apply]
      exact hKc _ ⟨v.1, v.2, rfl⟩
    have hc_lt : c < ∫ v : 𝒰, lipZeroToWeakDual e v.1 μ₀ ∂(σ : Measure 𝒰) := by
      have h1 : c < L ψ := hcψ
      rw [hL_apply] at h1
      exact h1
    have h_le : ∫ v : 𝒰, lipZeroToWeakDual e v.1 μ₀ ∂(σ : Measure 𝒰) ≤ c := by
      calc ∫ v : 𝒰, lipZeroToWeakDual e v.1 μ₀ ∂(σ : Measure 𝒰)
          ≤ ∫ _ : 𝒰, c ∂(σ : Measure 𝒰) :=
            integral_mono (hint_eval μ₀) (integrable_const c) fun v ↦ (h_lt v).le
        _ = c := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  refine ⟨u, ⟨hu_mem, hu_eq⟩, fun u' ⟨_, hu'_eq⟩ ↦ ?_⟩
  apply (lipZeroToWeakDual e).injective
  refine DFunLike.ext _ _ fun μ ↦ ?_
  exact (hu'_eq μ).trans (hu_eq μ).symm

private lemma lipZeroToWeakDual_krToArensEells_pDiffKR_dirac
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (e : X) (w : OptimalTransport.LipZero X e) (p : TauCeti.WassersteinSpace 1 X) :
    lipZeroToWeakDual e w (krToArensEells X (pDiffKR p (diracDeltaOne e))) =
      ∫ x, w x ∂(deltaOneMeasure p) := by
  rw [lipZeroToWeakDual_apply, arensEellsDualEquiv_symm_krToArensEells,
    krIntegral_pDiffKR_lipZero, integral_diracDeltaOne, OptimalTransport.LipZero.apply_basepoint,
    sub_zero]

/-- Evaluating the Phelps barycenter formula at `krToArensEells (pDiffKR p (diracDeltaOne e))`
yields the expected utility barycenter identity `∫ u dp = ∫_𝒰 (∫ v dp) dσ`. -/
theorem barycenter_integral_eq
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (e : X) {𝒰 : Set (OptimalTransport.LipZero X e)} :
    let _tU : TopologicalSpace 𝒰 :=
      TopologicalSpace.induced (fun v : 𝒰 ↦ lipZeroToWeakDual e v.1) inferInstance
    let _mU : MeasurableSpace 𝒰 := @borel 𝒰 _tU
    ∀ (σ : ProbabilityMeasure 𝒰) (u : OptimalTransport.LipZero X e),
      (∀ μ : OptimalTransport.ArensEellsSpace X,
        lipZeroToWeakDual e u μ = ∫ v : 𝒰, lipZeroToWeakDual e v.1 μ ∂(σ : Measure 𝒰)) →
      ∀ p : TauCeti.WassersteinSpace 1 X,
        ∫ x, u x ∂(deltaOneMeasure p) =
          ∫ v : 𝒰, (∫ x, v.1 x ∂(deltaOneMeasure p)) ∂(σ : Measure 𝒰) := by
  intro _tU _mU σ u hu p
  rw [← lipZeroToWeakDual_krToArensEells_pDiffKR_dirac e u p,
    hu (krToArensEells X (pDiffKR p (diracDeltaOne e)))]
  congr 1
  ext v
  exact lipZeroToWeakDual_krToArensEells_pDiffKR_dirac e v.1 p

/-- Maximizing a single utility `u ∈ 𝒰` over `P` agrees with maximizing the `σ`-average expected
utility over all Borel probability measures `σ ∈ Δ(𝒰)`. -/
theorem biUnion_argMaxSet_eq_biUnion_probMeasure
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (e : X) {𝒰 : Set (OptimalTransport.LipZero X e)} (hconv : Convex ℝ 𝒰)
    (hcomp : IsWeakStarCompactLipZero e 𝒰) (P : Set (TauCeti.WassersteinSpace 1 X)) :
    let _tU : TopologicalSpace 𝒰 :=
      TopologicalSpace.induced (fun v : 𝒰 ↦ lipZeroToWeakDual e v.1) inferInstance
    let _mU : MeasurableSpace 𝒰 := @borel 𝒰 _tU
    (⋃ u ∈ 𝒰, argMaxSet P (fun x ↦ u x)) =
      ⋃ σ : ProbabilityMeasure 𝒰,
        {p ∈ P | ∀ q ∈ P,
          ∫ v : 𝒰, (∫ x, v.1 x ∂(deltaOneMeasure p)) ∂(σ : Measure 𝒰) ≥
            ∫ v : 𝒰, (∫ x, v.1 x ∂(deltaOneMeasure q)) ∂(σ : Measure 𝒰)} := by
  intro _tU _mU
  let _ : BorelSpace 𝒰 := ⟨rfl⟩
  have h_inj : Function.Injective fun v : 𝒰 ↦ lipZeroToWeakDual e v.1 := fun v₁ v₂ h ↦
    Subtype.ext ((lipZeroToWeakDual e).injective h)
  have h_emb : Topology.IsEmbedding fun v : 𝒰 ↦ lipZeroToWeakDual e v.1 :=
    ⟨⟨rfl⟩, h_inj⟩
  let _t2 : T2Space 𝒰 := h_emb.t2Space
  let _msc : MeasurableSingletonClass 𝒰 := inferInstance
  ext p
  constructor
  · intro hp
    simp only [mem_iUnion, mem_argMaxSet_iff, exists_prop] at hp
    obtain ⟨u, hu, hpP, hpmax⟩ := hp
    refine mem_iUnion.2 ⟨diracProba ⟨u, hu⟩, hpP, fun q hq ↦ ?_⟩
    have h_eval (m : TauCeti.WassersteinSpace 1 X) :
        ∫ v : 𝒰, (∫ x, v.1 x ∂(deltaOneMeasure m))
          ∂((diracProba (⟨u, hu⟩ : 𝒰) : ProbabilityMeasure 𝒰) : Measure 𝒰) =
          ∫ x, u x ∂(deltaOneMeasure m) := by
      have hcoe : ((diracProba (⟨u, hu⟩ : 𝒰) : ProbabilityMeasure 𝒰) : Measure 𝒰) =
          Measure.dirac ⟨u, hu⟩ := rfl
      rw [hcoe, integral_dirac]
    rw [h_eval p, h_eval q]
    exact hpmax q hq
  · intro hp
    obtain ⟨σ, hpσ⟩ := mem_iUnion.1 hp
    rcases hpσ with ⟨hpP, hpmax⟩
    obtain ⟨u, ⟨hu, hu_eq⟩, _⟩ := existsUnique_barycenter_lipZero e hconv hcomp σ
    have h_eq := barycenter_integral_eq e σ u hu_eq
    simp only [mem_iUnion, mem_argMaxSet_iff, exists_prop]
    refine ⟨u, hu, hpP, fun q hq ↦ ?_⟩
    rw [h_eq p, h_eq q]
    exact hpmax q hq

end PhelpsBarycenter

/-! ### 3. Counterexamples to Literal Proposition 5.1 -/

section CounterexampleProp5_1

private lemma exists_lipZero_fin3_indicator (k : Fin 3) (hk : k ≠ 0) :
    let _inst : MetricSpace (Fin 3) := discreteMetricSpace (Fin 3)
    ∃ u : OptimalTransport.LipZero (Fin 3) 0,
      ∀ x : Fin 3, u x = if x = k then 1 else 0 := by
  let _inst : MetricSpace (Fin 3) := discreteMetricSpace (Fin 3)
  refine ⟨⟨fun x ↦ if x = k then 1 else 0, ⟨1, ?_⟩, ?_⟩, fun _ ↦ rfl⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, discreteMetricSpace_dist]
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp only [hxy, ↓reduceIte]
      split_ifs <;> norm_num
  · simp [hk.symm]

private lemma integral_fin3_comb {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {e : X} (u₁ u₂ : OptimalTransport.LipZero X e)
    (p : TauCeti.WassersteinSpace 1 X) (t : ℝ) :
    ∫ x, ((1 - t) • u₁ + t • u₂) x ∂(deltaOneMeasure p) =
      (1 - t) * ∫ x, u₁ x ∂(deltaOneMeasure p) +
        t * ∫ x, u₂ x ∂(deltaOneMeasure p) := by
  have h1 : Integrable (fun x ↦ u₁ x) (deltaOneMeasure p) :=
    integrable_of_lipschitzWith p u₁.lipschitzWith_lipschitzConst
  have h2 : Integrable (fun x ↦ u₂ x) (deltaOneMeasure p) :=
    integrable_of_lipschitzWith p u₂.lipschitzWith_lipschitzConst
  have heq : (fun x : X ↦ ((1 - t) • u₁ + t • u₂) x) =
      fun x ↦ (1 - t) * u₁ x + t * u₂ x := by
    ext x
    simp
  rw [heq, integral_add (h1.const_mul (1 - t)) (h2.const_mul t), integral_const_mul,
    integral_const_mul]

/-- Counterexample showing that expected-utility maximizer coverage of `maxSet P r` fails when
the choice set `P` is not convex: on `X = Fin 3` with the discrete metric and basepoint `0`,
there exist a preorder `r`, nonempty convex `LipZero (Fin 3) 0` multi-utilities `𝒰` (weak*
compact) and `𝒱` (strictly `r`-increasing), a three-point set `P`, and `pStar ∈ maxSet P r` such
that `pStar ∉ ⋃ u ∈ 𝒰, argMaxSet P u`. -/
theorem maximization_nonconvex_counterexample :
    let _inst : MetricSpace (Fin 3) := discreteMetricSpace (Fin 3)
    ∃ (r : TauCeti.WassersteinSpace 1 (Fin 3) → TauCeti.WassersteinSpace 1 (Fin 3) → Prop)
      (𝒰 𝒱 : Set (OptimalTransport.LipZero (Fin 3) 0))
      (P : Set (TauCeti.WassersteinSpace 1 (Fin 3)))
      (pStar : TauCeti.WassersteinSpace 1 (Fin 3)),
      IsPreorder (TauCeti.WassersteinSpace 1 (Fin 3)) r ∧
        IsLipZeroMultiUtility r 𝒰 ∧ IsLipZeroMultiUtility r 𝒱 ∧
        Convex ℝ 𝒰 ∧ Convex ℝ 𝒱 ∧
        IsWeakStarCompactLipZero (0 : Fin 3) 𝒰 ∧
        IsStrictlyIncreasingLipZero r 𝒱 ∧
        𝒰.Nonempty ∧ 𝒱.Nonempty ∧
        pStar ∈ maxSet P r ∧
        pStar ∉ ⋃ u ∈ 𝒰, argMaxSet P (fun x ↦ u x) := by
  let _inst : MetricSpace (Fin 3) := discreteMetricSpace (Fin 3)
  obtain ⟨u₁, hu₁⟩ := exists_lipZero_fin3_indicator 1 (by decide)
  obtain ⟨u₂, hu₂⟩ := exists_lipZero_fin3_indicator 2 (by decide)
  have hcomb_int := integral_fin3_comb u₁ u₂
  let 𝒰 : Set (OptimalTransport.LipZero (Fin 3) 0) := convexHull ℝ ({u₁, u₂} : Set _)
  let 𝒱 : Set (OptimalTransport.LipZero (Fin 3) 0) :=
    {u | ∃ t ∈ Set.Ioo (0 : ℝ) 1, u = (1 - t) • u₁ + t • u₂}
  let r : TauCeti.WassersteinSpace 1 (Fin 3) → TauCeti.WassersteinSpace 1 (Fin 3) → Prop :=
    fun p q ↦ ∀ u ∈ 𝒰, ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q)
  have h𝒰_eq : 𝒰 = (fun t : ℝ ↦ (1 - t) • u₁ + t • u₂) '' Set.Icc (0 : ℝ) 1 := by
    dsimp [𝒰]
    rw [convexHull_pair, segment_eq_image ℝ u₁ u₂]
  have hu₁_mem : u₁ ∈ 𝒰 := subset_convexHull ℝ _ (by simp)
  have hu₂_mem : u₂ ∈ 𝒰 := subset_convexHull ℝ _ (by simp)
  have h𝒱_sub : 𝒱 ⊆ 𝒰 := by
    rintro _ ⟨t, ht, rfl⟩
    rw [h𝒰_eq]
    exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  have hr_pre : IsPreorder (TauCeti.WassersteinSpace 1 (Fin 3)) r :=
    { refl := fun p _ _ ↦ le_rfl,
      trans := fun p q s hpq hqs u hu ↦ le_trans (hqs u hu) (hpq u hu) }
  have hr_𝒰 : IsLipZeroMultiUtility r 𝒰 := by
    rw [isLipZeroMultiUtility_iff]
    intro p q
    exact Iff.rfl
  have hr_iff_pair (p q : TauCeti.WassersteinSpace 1 (Fin 3)) :
      r p q ↔
        ∫ x, u₁ x ∂(deltaOneMeasure p) ≥ ∫ x, u₁ x ∂(deltaOneMeasure q) ∧
        ∫ x, u₂ x ∂(deltaOneMeasure p) ≥ ∫ x, u₂ x ∂(deltaOneMeasure q) := by
    refine ⟨fun h ↦ ⟨h u₁ hu₁_mem, h u₂ hu₂_mem⟩, fun ⟨h1, h2⟩ u hu ↦ ?_⟩
    rw [h𝒰_eq] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    rw [hcomb_int p t, hcomb_int q t]
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have ht0 : 0 ≤ t := ht.1
    nlinarith
  have hr_𝒱 : IsLipZeroMultiUtility r 𝒱 := by
    rw [isLipZeroMultiUtility_iff]
    intro p q
    refine ⟨fun h v hv ↦ h v (h𝒱_sub hv), fun h ↦ (hr_iff_pair p q).2 ⟨?_, ?_⟩⟩
    · by_contra hlt
      push Not at hlt
      let d₁ : ℝ := ∫ x, u₁ x ∂(deltaOneMeasure q) - ∫ x, u₁ x ∂(deltaOneMeasure p)
      let d₂ : ℝ := |∫ x, u₂ x ∂(deltaOneMeasure p) - ∫ x, u₂ x ∂(deltaOneMeasure q)| + 1
      have hd₁ : 0 < d₁ := sub_pos.2 hlt
      have hd₂ : 0 < d₂ := by positivity
      let t : ℝ := d₁ / (2 * (d₁ + d₂))
      have ht0 : 0 < t := by positivity
      have ht1 : t < 1 := by
        dsimp [t]
        rw [div_lt_one (by positivity)]
        linarith
      have hv_mem : (1 - t) • u₁ + t • u₂ ∈ 𝒱 := ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hv_ge := h _ hv_mem
      rw [hcomb_int p t, hcomb_int q t] at hv_ge
      have hdiff2 : ∫ x, u₂ x ∂(deltaOneMeasure p) - ∫ x, u₂ x ∂(deltaOneMeasure q) < d₂ := by
        dsimp [d₂]
        linarith [le_abs_self (∫ x, u₂ x ∂(deltaOneMeasure p) - ∫ x, u₂ x ∂(deltaOneMeasure q))]
      have hmul : t * (d₁ + d₂) = d₁ / 2 := by
        dsimp [t]
        field_simp [(add_pos hd₁ hd₂).ne']
      have hcomb : (1 - t) * (-d₁) + t * d₂ = t * (d₁ + d₂) - d₁ := by ring
      nlinarith
    · by_contra hlt
      push Not at hlt
      let d₂ : ℝ := ∫ x, u₂ x ∂(deltaOneMeasure q) - ∫ x, u₂ x ∂(deltaOneMeasure p)
      let d₁ : ℝ := |∫ x, u₁ x ∂(deltaOneMeasure p) - ∫ x, u₁ x ∂(deltaOneMeasure q)| + 1
      have hd₁ : 0 < d₁ := by positivity
      have hd₂ : 0 < d₂ := sub_pos.2 hlt
      let s : ℝ := d₂ / (2 * (d₁ + d₂))
      have hs0 : 0 < s := by positivity
      have hs1 : s < 1 := by
        dsimp [s]
        rw [div_lt_one (by positivity)]
        linarith
      let t : ℝ := 1 - s
      have ht0 : 0 < t := sub_pos.2 hs1
      have ht1 : t < 1 := sub_lt_self 1 hs0
      have hv_mem : (1 - t) • u₁ + t • u₂ ∈ 𝒱 := ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hv_ge := h _ hv_mem
      rw [hcomb_int p t, hcomb_int q t] at hv_ge
      have h1t : 1 - t = s := by dsimp [t]; ring
      have hdiff1 : ∫ x, u₁ x ∂(deltaOneMeasure p) - ∫ x, u₁ x ∂(deltaOneMeasure q) < d₁ := by
        dsimp [d₁]
        linarith [le_abs_self (∫ x, u₁ x ∂(deltaOneMeasure p) - ∫ x, u₁ x ∂(deltaOneMeasure q))]
      have hmul : s * (d₁ + d₂) = d₂ / 2 := by
        dsimp [s]
        field_simp [(add_pos hd₁ hd₂).ne']
      have hcomb : s * d₁ + (1 - s) * (-d₂) = s * (d₁ + d₂) - d₂ := by ring
      rw [h1t] at hv_ge
      nlinarith
  have h𝒰_conv : Convex ℝ 𝒰 := convex_convexHull ℝ _
  have h𝒱_conv : Convex ℝ 𝒱 := by
    rw [convex_iff_forall_pos]
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
    refine ⟨a * t₁ + b * t₂, ⟨by nlinarith [ht₁.1, ht₂.1], ?_⟩, ?_⟩
    · have h1 : 1 - (a * t₁ + b * t₂) = a * (1 - t₁) + b * (1 - t₂) := by
        calc 1 - (a * t₁ + b * t₂) = (a + b) - (a * t₁ + b * t₂) := by rw [hab]
          _ = a * (1 - t₁) + b * (1 - t₂) := by ring
      have hpos : 0 < a * (1 - t₁) + b * (1 - t₂) := by nlinarith [ht₁.2, ht₂.2]
      linarith
    · rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      have h1 : a * (1 - t₁) + b * (1 - t₂) = 1 - (a * t₁ + b * t₂) := by
        calc a * (1 - t₁) + b * (1 - t₂) = (a + b) - (a * t₁ + b * t₂) := by ring
          _ = 1 - (a * t₁ + b * t₂) := by rw [hab]
      rw [add_add_add_comm, ← add_smul, ← add_smul, h1]
  have h𝒰_comp : IsWeakStarCompactLipZero (0 : Fin 3) 𝒰 := by
    rw [isWeakStarCompactLipZero_iff, h𝒰_eq]
    have himg : lipZeroToWeakDual (0 : Fin 3) ''
        ((fun t : ℝ ↦ (1 - t) • u₁ + t • u₂) '' Set.Icc (0 : ℝ) 1) =
        (fun t : ℝ ↦
          (1 - t) • lipZeroToWeakDual (0 : Fin 3) u₁ +
            t • lipZeroToWeakDual (0 : Fin 3) u₂) '' Set.Icc (0 : ℝ) 1 := by
      ext Ψ
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        refine ⟨t, ht, ?_⟩
        simp only [map_add, map_smul]
      · rintro ⟨t, ht, rfl⟩
        refine ⟨(1 - t) • u₁ + t • u₂, ⟨t, ht, rfl⟩, ?_⟩
        simp only [map_add, map_smul]
    rw [himg]
    have hcont : Continuous fun t : ℝ ↦
        (1 - t) • lipZeroToWeakDual (0 : Fin 3) u₁ +
          t • lipZeroToWeakDual (0 : Fin 3) u₂ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact isCompact_Icc.image hcont
  have h𝒱_inc : IsStrictlyIncreasingLipZero r 𝒱 := by
    rw [isStrictlyIncreasingLipZero_iff]
    rintro p q hpq _ ⟨t, ht, rfl⟩
    rw [strictPart_apply, hr_iff_pair p q, hr_iff_pair q p] at hpq
    rcases hpq with ⟨⟨hp1, hp2⟩, hnot⟩
    have hstrict : ∫ x, u₁ x ∂(deltaOneMeasure p) > ∫ x, u₁ x ∂(deltaOneMeasure q) ∨
        ∫ x, u₂ x ∂(deltaOneMeasure p) > ∫ x, u₂ x ∂(deltaOneMeasure q) := by
      by_contra hcon
      push Not at hcon
      exact hnot ⟨hcon.1, hcon.2⟩
    rw [hcomb_int p t, hcomb_int q t]
    have h1t : 0 < 1 - t := sub_pos.2 ht.2
    have ht0 : 0 < t := ht.1
    rcases hstrict with h1 | h2 <;> nlinarith
  let νStar : Measure (Fin 3) := ∑ i : Fin 3, (3 : ℝ≥0∞)⁻¹ • Measure.dirac i
  have hνStar_prob : IsProbabilityMeasure νStar := ⟨by
    dsimp [νStar]
    rw [Fin.sum_univ_three, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
      measure_univ, measure_univ, measure_univ, smul_eq_mul, mul_one]
    calc (3 : ℝ≥0∞)⁻¹ + 3⁻¹ + 3⁻¹ = (1 + 1 + 1 : ℝ≥0∞) * 3⁻¹ := by ring
      _ = 3 * (3 : ℝ≥0∞)⁻¹ := by norm_num
      _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
  have hbdd : BoundedSpace (Fin 3) := ⟨Metric.isBounded_iff.2 ⟨1, fun x _ y _ ↦ by
    rw [discreteMetricSpace_dist]
    split_ifs <;> norm_num⟩⟩
  let pStar : TauCeti.WassersteinSpace 1 (Fin 3) :=
    TauCeti.WassersteinSpace.mk ⟨νStar, hνStar_prob⟩
      (TauCeti.hasFiniteMoment_of_boundedSpace νStar)
  have hpStar_int (f : Fin 3 → ℝ) :
      ∫ x, f x ∂(deltaOneMeasure pStar) = (3 : ℝ)⁻¹ * (f 0 + f 1 + f 2) := by
    have hmeas : deltaOneMeasure pStar = νStar :=
      congrArg Subtype.val
        (TauCeti.WassersteinSpace.coe_mk (⟨νStar, hνStar_prob⟩ : ProbabilityMeasure (Fin 3))
          (TauCeti.hasFiniteMoment_of_boundedSpace νStar))
    rw [hmeas]
    dsimp [νStar]
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        Integrable f ((3 : ℝ≥0∞)⁻¹ • Measure.dirac i) := fun i _ ↦
      ((integrable_dirac
        (by rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_lt_top)).smul_measure
        (by norm_num))
    rw [integral_finsetSum_measure hint]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, Fin.sum_univ_three]
    ring
  have hpStar_u₁ : ∫ x, u₁ x ∂(deltaOneMeasure pStar) = 1 / 3 := by
    rw [hpStar_int, hu₁ 0, hu₁ 1, hu₁ 2]
    norm_num
  have hpStar_u₂ : ∫ x, u₂ x ∂(deltaOneMeasure pStar) = 1 / 3 := by
    rw [hpStar_int, hu₂ 0, hu₂ 1, hu₂ 2]
    norm_num
  let p₁ : TauCeti.WassersteinSpace 1 (Fin 3) := diracDeltaOne 1
  let p₂ : TauCeti.WassersteinSpace 1 (Fin 3) := diracDeltaOne 2
  have hp₁_u₁ : ∫ x, u₁ x ∂(deltaOneMeasure p₁) = 1 := by
    rw [integral_diracDeltaOne, hu₁ 1]
    simp
  have hp₁_u₂ : ∫ x, u₂ x ∂(deltaOneMeasure p₁) = 0 := by
    rw [integral_diracDeltaOne, hu₂ 1]
    simp
  have hp₂_u₁ : ∫ x, u₁ x ∂(deltaOneMeasure p₂) = 0 := by
    rw [integral_diracDeltaOne, hu₁ 2]
    simp
  have hp₂_u₂ : ∫ x, u₂ x ∂(deltaOneMeasure p₂) = 1 := by
    rw [integral_diracDeltaOne, hu₂ 2]
    simp
  let P : Set (TauCeti.WassersteinSpace 1 (Fin 3)) := {p₁, p₂, pStar}
  refine ⟨r, 𝒰, 𝒱, P, pStar, hr_pre, hr_𝒰, hr_𝒱, h𝒰_conv, h𝒱_conv, h𝒰_comp, h𝒱_inc,
    ⟨u₁, hu₁_mem⟩, ⟨(1 - 1 / 2) • u₁ + (1 / 2 : ℝ) • u₂, 1 / 2, by norm_num, rfl⟩, ?_, ?_⟩
  · rw [mem_maxSet_iff]
    refine ⟨by simp [P], fun q hq ↦ ?_⟩
    simp only [P, mem_insert_iff, mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · rw [strictPart_apply, hr_iff_pair]
      intro ⟨⟨_, h2⟩, _⟩
      linarith [hp₁_u₂, hpStar_u₂]
    · rw [strictPart_apply, hr_iff_pair]
      intro ⟨⟨h1, _⟩, _⟩
      linarith [hp₂_u₁, hpStar_u₁]
    · exact StrictPart.irrefl pStar
  · simp only [mem_iUnion, mem_argMaxSet_iff, exists_prop, not_exists, not_and]
    intro u hu _ hmax
    rw [h𝒰_eq] at hu
    obtain ⟨t, _, rfl⟩ := hu
    have hge1 := hmax p₁ (by simp [P])
    have hge2 := hmax p₂ (by simp [P])
    rw [hcomb_int pStar t, hpStar_u₁, hpStar_u₂] at hge1 hge2
    rw [hcomb_int p₁ t, hp₁_u₁, hp₁_u₂] at hge1
    rw [hcomb_int p₂ t, hp₂_u₁, hp₂_u₂] at hge2
    linarith

/-- Explicit negation on `Fin 3` with the discrete metric of the unconvexified `∀` maximizer
inclusion, even assuming `IsAffinePreorder r`, `𝒰.Nonempty`, `𝒱.Nonempty`, and `P.Nonempty`. -/
theorem not_maximization_literal :
    let _inst : MetricSpace (Fin 3) := discreteMetricSpace (Fin 3)
    ¬ ∀ (r : TauCeti.WassersteinSpace 1 (Fin 3) → TauCeti.WassersteinSpace 1 (Fin 3) → Prop),
      IsPreorder (TauCeti.WassersteinSpace 1 (Fin 3)) r → IsAffinePreorder r →
      ∀ (𝒰 𝒱 : Set (OptimalTransport.LipZero (Fin 3) 0)),
        IsLipZeroMultiUtility r 𝒰 → IsLipZeroMultiUtility r 𝒱 →
        Convex ℝ 𝒰 → Convex ℝ 𝒱 →
        IsWeakStarCompactLipZero (0 : Fin 3) 𝒰 →
        IsStrictlyIncreasingLipZero r 𝒱 →
        𝒰.Nonempty → 𝒱.Nonempty →
        ∀ P : Set (TauCeti.WassersteinSpace 1 (Fin 3)), P.Nonempty →
          maxSet P r ⊆ ⋃ u ∈ 𝒰, argMaxSet P (fun x ↦ u x) := by
  intro _inst H
  obtain ⟨r, 𝒰, 𝒱, P, pStar, hpre, h𝒰, h𝒱, hconvU, hconvV, hcomp, hinc, hUne, hVne, hmax, hnot⟩ :=
    maximization_nonconvex_counterexample
  have haff : IsAffinePreorder r :=
    ((isLipZeroMultiUtility_iff_isLipschitzMultiUtility r 𝒰).1 h𝒰).isAffinePreorder
  have hpP : pStar ∈ P := ((mem_maxSet_iff P r pStar).1 hmax).1
  exact hnot (H r hpre haff 𝒰 𝒱 h𝒰 h𝒱 hconvU hconvV hcomp hinc hUne hVne P ⟨pStar, hpP⟩ hmax)

/-- Counterexample showing that `𝒰.Nonempty` is also required for the upper inclusion in
Proposition 5.1 even when `P` is convex and nonempty: with `𝒰 = ∅` (inducing total indifference),
every element of `P` is maximal while `⋃ u ∈ ∅, argMaxSet P u = ∅`. -/
theorem maximization_empty_utility_counterexample :
    let _inst : MetricSpace (Fin 3) := discreteMetricSpace (Fin 3)
    ∃ (r : TauCeti.WassersteinSpace 1 (Fin 3) → TauCeti.WassersteinSpace 1 (Fin 3) → Prop)
      (𝒰 𝒱 : Set (OptimalTransport.LipZero (Fin 3) 0))
      (P : Set (TauCeti.WassersteinSpace 1 (Fin 3)))
      (pStar : TauCeti.WassersteinSpace 1 (Fin 3)),
      IsPreorder (TauCeti.WassersteinSpace 1 (Fin 3)) r ∧
        IsAffinePreorder r ∧
        IsLipZeroMultiUtility r 𝒰 ∧ IsLipZeroMultiUtility r 𝒱 ∧
        Convex ℝ 𝒰 ∧ Convex ℝ 𝒱 ∧
        IsWeakStarCompactLipZero (0 : Fin 3) 𝒰 ∧
        IsStrictlyIncreasingLipZero r 𝒱 ∧
        IsDeltaOneConvex P ∧ P.Nonempty ∧
        pStar ∈ maxSet P r ∧
        pStar ∉ ⋃ u ∈ 𝒰, argMaxSet P (fun x ↦ u x) := by
  let _inst : MetricSpace (Fin 3) := discreteMetricSpace (Fin 3)
  let r : TauCeti.WassersteinSpace 1 (Fin 3) → TauCeti.WassersteinSpace 1 (Fin 3) → Prop :=
    fun _ _ ↦ True
  let 𝒰 : Set (OptimalTransport.LipZero (Fin 3) 0) := ∅
  let 𝒱 : Set (OptimalTransport.LipZero (Fin 3) 0) := ∅
  let P : Set (TauCeti.WassersteinSpace 1 (Fin 3)) := Set.univ
  let pStar : TauCeti.WassersteinSpace 1 (Fin 3) := diracDeltaOne 0
  refine ⟨r, 𝒰, 𝒱, P, pStar,
    { refl := fun _ ↦ trivial, trans := fun _ _ _ _ _ ↦ trivial },
    ?_, ?_, ?_, convex_empty, convex_empty, ?_, ?_, univ_isDeltaOneConvex,
    ⟨pStar, mem_univ _⟩, ?_, ?_⟩
  · rw [isAffinePreorder_iff]
    intro _ _ _ _ _ _
    exact Iff.rfl
  · rw [isLipZeroMultiUtility_iff]
    intro _ _
    simp [r, 𝒰]
  · rw [isLipZeroMultiUtility_iff]
    intro _ _
    simp [r, 𝒱]
  · rw [isWeakStarCompactLipZero_iff]
    simp [𝒰]
  · rw [isStrictlyIncreasingLipZero_iff]
    intro p q hpq
    exact False.elim (((strictPart_apply r p q).1 hpq).2 trivial)
  · rw [mem_maxSet_iff]
    exact ⟨mem_univ _, fun q _ hqp ↦ ((strictPart_apply r q pStar).1 hqp).2 trivial⟩
  · simp [𝒰]

end CounterexampleProp5_1

/-! ### 4. Repaired Proposition 5.1 (`maximization_repaired`, `main.tex:1422-1478`) -/

section RepairedProp5_1

/-- Unconditional first maximizer inclusion: maximizing any strictly `r`-increasing utility
`v ∈ 𝒱` over `P` yields an `r`-maximal element of `P`. -/
theorem biUnion_argMaxSet_subset_maxSet {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {e : X} {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    {𝒱 : Set (OptimalTransport.LipZero X e)} (h𝒱 : IsStrictlyIncreasingLipZero r 𝒱)
    (P : Set (TauCeti.WassersteinSpace 1 X)) :
    (⋃ v ∈ 𝒱, argMaxSet P (fun x ↦ v x)) ⊆ maxSet P r := by
  intro p hp
  simp only [mem_iUnion, mem_argMaxSet_iff, exists_prop] at hp
  obtain ⟨v, hv, hpP, hpmax⟩ := hp
  rw [mem_maxSet_iff]
  refine ⟨hpP, fun q hq hqp ↦ ?_⟩
  have hgt : ∫ x, v x ∂(deltaOneMeasure q) > ∫ x, v x ∂(deltaOneMeasure p) :=
    (isStrictlyIncreasingLipZero_iff r 𝒱).1 h𝒱 q p hqp v hv
  have hge := hpmax q hq
  linarith

/-- When `P` is convex (`IsDeltaOneConvex P`) and `𝒰` is nonempty, convex, and weak*-compact,
every `r`-maximal lottery `p* ∈ maxSet P r` maximizes at least one utility `u ∈ 𝒰` over `P`. -/
theorem maxSet_subset_biUnion_argMaxSet
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (e : X) {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    {𝒰 : Set (OptimalTransport.LipZero X e)}
    (h𝒰 : IsLipZeroMultiUtility r 𝒰) (hconv : Convex ℝ 𝒰)
    (hcomp : IsWeakStarCompactLipZero e 𝒰) (h𝒰ne : 𝒰.Nonempty)
    {P : Set (TauCeti.WassersteinSpace 1 X)} (hP : IsDeltaOneConvex P) :
    maxSet P r ⊆ ⋃ u ∈ 𝒰, argMaxSet P (fun x ↦ u x) := by
  intro pStar hpStar
  rw [mem_maxSet_iff] at hpStar
  rcases hpStar with ⟨hpStarP, hpStarMax⟩
  obtain ⟨R, _, hR⟩ := isBounded_of_isWeakStarCompactLipZero e hcomp
  let _tU : TopologicalSpace 𝒰 :=
    TopologicalSpace.induced (fun v : 𝒰 ↦ lipZeroToWeakDual e v.1) inferInstance
  let Kimg : Set (WeakDual ℝ (ArensEellsSpace X)) := lipZeroToWeakDual e '' 𝒰
  let _mImg : MetricSpace Kimg := metricSpaceOfWeakStarCompact e R hR
  have hmImg_top : _mImg.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace Kimg) :=
    metricSpaceOfWeakStarCompact_toTopologicalSpace e R hR
  let _mImg' : MetricSpace Kimg := _mImg.replaceTopology hmImg_top.symm
  let ι : 𝒰 → Kimg := fun v ↦ ⟨lipZeroToWeakDual e v.1, ⟨v.1, v.2, rfl⟩⟩
  have hι_inj : Function.Injective ι := fun v₁ v₂ h ↦
    Subtype.ext ((lipZeroToWeakDual e).injective (congrArg Subtype.val h))
  have hι_ind : @Topology.IsInducing 𝒰 Kimg _tU _mImg'.toUniformSpace.toTopologicalSpace ι := by
    refine ⟨?_⟩
    change _tU = TopologicalSpace.induced ι (TopologicalSpace.induced Subtype.val inferInstance)
    rw [induced_compose]
    rfl
  have hι_emb : @Topology.IsEmbedding 𝒰 Kimg _tU _mImg'.toUniformSpace.toTopologicalSpace ι :=
    ⟨hι_ind, hι_inj⟩
  let _mU_metric : MetricSpace 𝒰 :=
    @Topology.IsEmbedding.comapMetricSpace 𝒰 Kimg _tU _mImg' ι hι_emb
  have hU_comp : IsCompact (Set.univ : Set 𝒰) :=
    hι_emb.isCompact_iff.2 (by
      have him : ι '' Set.univ = Set.univ := Set.eq_univ_iff_forall.2 fun ⟨_, w, hw, heq⟩ ↦
        ⟨⟨w, hw⟩, mem_univ _, Subtype.ext heq⟩
      rw [him]
      have hcomp_img : IsCompact (Set.univ : Set Kimg) :=
        (isCompact_iff_compactSpace.1 ((isWeakStarCompactLipZero_iff e 𝒰).1 hcomp)).isCompact_univ
      exact hcomp_img)
  let _compU : CompactSpace 𝒰 := isCompact_univ_iff.1 hU_comp
  let _mU : MeasurableSpace 𝒰 := @borel 𝒰 _tU
  let _borelU : BorelSpace 𝒰 := ⟨rfl⟩
  have hcont_int (q : TauCeti.WassersteinSpace 1 X) :
      Continuous fun v : 𝒰 ↦ ∫ x, v.1 x ∂(deltaOneMeasure q) := by
    have heq : (fun v : 𝒰 ↦ ∫ x, v.1 x ∂(deltaOneMeasure q)) =
        fun v : 𝒰 ↦ lipZeroToWeakDual e v.1 (krToArensEells X (pDiffKR q (diracDeltaOne e))) :=
      funext fun v ↦ (lipZeroToWeakDual_krToArensEells_pDiffKR_dirac e v.1 q).symm
    rw [heq]
    exact (WeakDual.eval_continuous _).comp continuous_induced_dom
  let ζ (p : TauCeti.WassersteinSpace 1 X) : C(𝒰, ℝ) :=
    ⟨fun v ↦ ∫ x, v.1 x ∂(deltaOneMeasure p) - ∫ x, v.1 x ∂(deltaOneMeasure pStar),
      (hcont_int p).sub (hcont_int pStar)⟩
  let C_set : Set C(𝒰, ℝ) := ζ '' P
  have h0_mem : (0 : C(𝒰, ℝ)) ∈ C_set := by
    refine ⟨pStar, hpStarP, ?_⟩
    ext v
    simp [ζ]
  have hC_conv : Convex ℝ C_set := by
    rw [convex_iff_forall_pos]
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ a b ha hb hab
    have hb1 : b ≤ 1 := by linarith
    refine ⟨mix p₁ p₂ hb.le hb1, (isDeltaOneConvex_iff P).1 hP hp₁ hp₂ hb.le hb1, ?_⟩
    ext v
    have hi₁ := integrable_of_lipschitzWith p₁ v.1.lipschitzWith_lipschitzConst
    have hi₂ := integrable_of_lipschitzWith p₂ v.1.lipschitzWith_lipschitzConst
    change ∫ x, v.1 x ∂(deltaOneMeasure (mix p₁ p₂ hb.le hb1)) -
        ∫ x, v.1 x ∂(deltaOneMeasure pStar) =
      a * (∫ x, v.1 x ∂(deltaOneMeasure p₁) - ∫ x, v.1 x ∂(deltaOneMeasure pStar)) +
        b * (∫ x, v.1 x ∂(deltaOneMeasure p₂) - ∫ x, v.1 x ∂(deltaOneMeasure pStar))
    have hmul : a * ∫ x, v.1 x ∂(deltaOneMeasure pStar) +
        b * ∫ x, v.1 x ∂(deltaOneMeasure pStar) =
        ∫ x, v.1 x ∂(deltaOneMeasure pStar) := by
      calc a * ∫ x, v.1 x ∂(deltaOneMeasure pStar) +
            b * ∫ x, v.1 x ∂(deltaOneMeasure pStar)
          = (a + b) * ∫ x, v.1 x ∂(deltaOneMeasure pStar) := by ring
        _ = 1 * ∫ x, v.1 x ∂(deltaOneMeasure pStar) := by rw [hab]
        _ = ∫ x, v.1 x ∂(deltaOneMeasure pStar) := one_mul _
    rw [integral_mix p₁ p₂ hb.le hb1 hi₁ hi₂, show 1 - b = a by linarith]
    linarith
  let K_pos : Set C(𝒰, ℝ) := {f : C(𝒰, ℝ) | ∀ v : 𝒰, 0 < f v}
  have hK_conv : Convex ℝ K_pos := by
    rw [convex_iff_forall_pos]
    intro f hf g hg a b ha hb _ v
    exact add_pos (mul_pos ha (hf v)) (mul_pos hb (hg v))
  have hK_open : IsOpen K_pos := by
    rw [Metric.isOpen_iff]
    intro f hf
    obtain ⟨v₀, -, hv₀⟩ := isCompact_univ.exists_isMinOn
      ⟨⟨h𝒰ne.some, h𝒰ne.some_mem⟩, mem_univ _⟩ f.continuous.continuousOn
    refine ⟨f v₀, hf v₀, fun g hg v ↦ ?_⟩
    have hvg : dist (g v) (f v) < f v₀ :=
      (ContinuousMap.dist_apply_le_dist v).trans_lt (Metric.mem_ball.1 hg)
    rw [Real.dist_eq, abs_lt] at hvg
    have hmin : f v₀ ≤ f v := hv₀ (mem_univ v)
    linarith
  have hdisj : Disjoint K_pos C_set := by
    rw [Set.disjoint_left]
    rintro _ hf ⟨p, hpP, rfl⟩
    have hpos : ∀ u ∈ 𝒰, ∫ x, u x ∂(deltaOneMeasure p) > ∫ x, u x ∂(deltaOneMeasure pStar) :=
      fun u hu ↦ sub_pos.1 (hf ⟨u, hu⟩)
    have hrp : r p pStar := (isLipZeroMultiUtility_iff r 𝒰).1 h𝒰 p pStar |>.2
      fun u hu ↦ (hpos u hu).le
    obtain ⟨u₀, hu₀⟩ := h𝒰ne
    have hnot : ¬ r pStar p := fun hle ↦ by
      have hge := ((isLipZeroMultiUtility_iff r 𝒰).1 h𝒰 pStar p).1 hle u₀ hu₀
      exact (hpos u₀ hu₀).not_ge hge
    exact hpStarMax p hpP ((strictPart_apply r p pStar).2 ⟨hrp, hnot⟩)
  obtain ⟨F, c, hFc_lt, hc_le⟩ := geometric_hahn_banach_open hK_conv hK_open hC_conv hdisj
  have hc_nonpos : c ≤ 0 := by simpa using hc_le 0 h0_mem
  have hc_nonneg : 0 ≤ c := by
    have hle : ∀ n : ℕ, (((n : ℝ) + 1)⁻¹) * F 1 < c := fun n ↦ by
      have hn_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have hmem : (((n : ℝ) + 1)⁻¹ • (1 : C(𝒰, ℝ))) ∈ K_pos := fun _ ↦ by
        change 0 < ((n : ℝ) + 1)⁻¹ * (1 : ℝ)
        simpa using hn_pos
      simpa [map_smul, smul_eq_mul] using hFc_lt _ hmem
    have hnat1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    have hlim : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) * F 1) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hnat1).mul_const (F 1)
    exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds
      (Eventually.of_forall fun n ↦ (hle n).le)
  have hc0 : c = 0 := le_antisymm hc_nonpos hc_nonneg
  let G : StrongDual ℝ C(𝒰, ℝ) := -F
  have hG_one_pos : 0 < G 1 := by
    have h1 : (1 : C(𝒰, ℝ)) ∈ K_pos := fun _ ↦ zero_lt_one
    have hlt := hFc_lt 1 h1
    rw [hc0] at hlt
    change 0 < -(F 1)
    linarith
  have hG_nonneg : ∀ f : C(𝒰, ℝ), 0 ≤ f → 0 ≤ G f := by
    intro f hf
    have hlt : ∀ n : ℕ, 0 < G f + (((n : ℝ) + 1)⁻¹) * G 1 := fun n ↦ by
      have hn_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have hmem : f + ((n : ℝ) + 1)⁻¹ • (1 : C(𝒰, ℝ)) ∈ K_pos := fun v ↦ by
        change 0 < f v + ((n : ℝ) + 1)⁻¹ * (1 : ℝ)
        rw [mul_one]
        exact add_pos_of_nonneg_of_pos (hf v) hn_pos
      have hF := hFc_lt _ hmem
      rw [hc0, map_add, map_smul, smul_eq_mul] at hF
      change 0 < -(F f) + ((n : ℝ) + 1)⁻¹ * (-(F 1))
      linarith
    have hnat1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    have hlim : Tendsto (fun n : ℕ ↦ G f + (((n : ℝ) + 1)⁻¹) * G 1) atTop (𝓝 (G f)) := by
      simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp hnat1).mul_const (G 1))
    exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (hlt n).le)
  let H : StrongDual ℝ C(𝒰, ℝ) := (G 1)⁻¹ • G
  have hH_one : H 1 = 1 := by
    change (G 1)⁻¹ * G 1 = 1
    exact inv_mul_cancel₀ hG_one_pos.ne'
  have hH_nonneg : ∀ f : C(𝒰, ℝ), 0 ≤ f → 0 ≤ H f := fun f hf ↦ by
    change 0 ≤ (G 1)⁻¹ * G f
    exact mul_nonneg (inv_nonneg.2 hG_one_pos.le) (hG_nonneg f hf)
  have hH_ζ : ∀ p ∈ P, H (ζ p) ≤ 0 := fun p hp ↦ by
    change (G 1)⁻¹ * (-(F (ζ p))) ≤ 0
    have hFp := hc_le (ζ p) ⟨p, hp, rfl⟩
    rw [hc0] at hFp
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hG_one_pos.le) (neg_nonpos.2 hFp)
  let μ : MeasureTheory.RadonSignedMeasure 𝒰 := MeasureTheory.signedRieszMarkovEquiv H
  have hμ_nonneg : 0 ≤ μ := (MeasureTheory.signedRieszMarkovEquiv_nonneg_iff H).2 hH_nonneg
  let ν : Measure 𝒰 := μ.toSignedMeasure.toJordanDecomposition.posPart
  have hneg0 : μ.toSignedMeasure.toJordanDecomposition.negPart = 0 :=
    MeasureTheory.RadonSignedMeasure.negPart_eq_zero_of_nonneg hμ_nonneg
  have hH_int (f : C(𝒰, ℝ)) : H f = ∫ v : 𝒰, f v ∂ν := by
    have h := MeasureTheory.signedRieszMarkovEquiv_apply_integral H f
    change H f = ∫ v : 𝒰, f v ∂ν -
      ∫ v : 𝒰, f v ∂μ.toSignedMeasure.toJordanDecomposition.negPart at h
    rwa [hneg0, integral_zero_measure, sub_zero] at h
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    have hreal : ν.real Set.univ = 1 := by
      have h1 := hH_int 1
      rw [hH_one, show (fun v : 𝒰 ↦ (1 : C(𝒰, ℝ)) v) = fun _ ↦ (1 : ℝ) from rfl,
        integral_const, smul_eq_mul, mul_one] at h1
      exact h1.symm
    have hne : ν Set.univ ≠ ∞ := measure_ne_top ν Set.univ
    rw [← ENNReal.ofReal_toReal hne, ← measureReal_def, hreal, ENNReal.ofReal_one]⟩
  let σ : ProbabilityMeasure 𝒰 := ⟨ν, hν_prob⟩
  obtain ⟨u, ⟨hu_mem, hu_eq⟩, _⟩ := existsUnique_barycenter_lipZero e hconv hcomp σ
  have h_bary := barycenter_integral_eq e σ u hu_eq
  simp only [mem_iUnion, mem_argMaxSet_iff, exists_prop]
  refine ⟨u, hu_mem, hpStarP, fun p hpP ↦ ?_⟩
  have hζp : ∫ v : 𝒰, ζ p v ∂(σ : Measure 𝒰) ≤ 0 := by
    simpa [σ, hH_int (ζ p)] using hH_ζ p hpP
  have hi_p : Integrable (fun v : 𝒰 ↦ ∫ x, v.1 x ∂(deltaOneMeasure p)) (σ : Measure 𝒰) :=
    (ContinuousMap.equivBoundedOfCompact 𝒰 ℝ
      ⟨fun v ↦ ∫ x, v.1 x ∂(deltaOneMeasure p), hcont_int p⟩).integrable _
  have hi_pStar :
      Integrable (fun v : 𝒰 ↦ ∫ x, v.1 x ∂(deltaOneMeasure pStar)) (σ : Measure 𝒰) :=
    (ContinuousMap.equivBoundedOfCompact 𝒰 ℝ
      ⟨fun v ↦ ∫ x, v.1 x ∂(deltaOneMeasure pStar), hcont_int pStar⟩).integrable _
  have hsub_int :
      ∫ v : 𝒰, ζ p v ∂(σ : Measure 𝒰) =
        ∫ v : 𝒰, (∫ x, v.1 x ∂(deltaOneMeasure p)) ∂(σ : Measure 𝒰) -
          ∫ v : 𝒰, (∫ x, v.1 x ∂(deltaOneMeasure pStar)) ∂(σ : Measure 𝒰) :=
    integral_sub hi_p hi_pStar
  rw [hsub_int] at hζp
  rw [h_bary pStar, h_bary p]
  linarith

/-- **Convex-domain expected-utility maximizer characterization**: for a convex, weak*-compact,
nonempty `LipZero X e` multi-utility `𝒰`, a strictly `r`-increasing `LipZero X e` family `𝒱`, and
any **convex** subset `P ⊆ Δ₁(X)` (`IsDeltaOneConvex P`), the maximal set `maxSet P r` is
sandwiched between the unions of expected-utility maximizers over `𝒱` and over `𝒰`. -/
theorem maximization_repaired
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (e : X) {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    {𝒰 𝒱 : Set (OptimalTransport.LipZero X e)}
    (h𝒰 : IsLipZeroMultiUtility r 𝒰) (hconv : Convex ℝ 𝒰)
    (hcomp : IsWeakStarCompactLipZero e 𝒰) (h𝒰ne : 𝒰.Nonempty)
    (h𝒱_inc : IsStrictlyIncreasingLipZero r 𝒱)
    {P : Set (TauCeti.WassersteinSpace 1 X)} (hP : IsDeltaOneConvex P) :
    (⋃ v ∈ 𝒱, argMaxSet P (fun x ↦ v x)) ⊆ maxSet P r ∧
      maxSet P r ⊆ ⋃ u ∈ 𝒰, argMaxSet P (fun x ↦ u x) :=
  ⟨biUnion_argMaxSet_subset_maxSet h𝒱_inc P,
   maxSet_subset_biUnion_argMaxSet e h𝒰 hconv hcomp h𝒰ne hP⟩

end RepairedProp5_1

attribute [nolint defsWithUnderscore]
  IsStrictlyIncreasingLipZero IsWeakStarCompactLipZero argMaxSet maxSet

end Papers.arxiv_2104_11205
