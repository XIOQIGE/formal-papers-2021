module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dongyang Chen, Tomasz Kania, and Yingbin Ruan,
"Quantifying shrinking and boundedly complete bases",
arXiv:2104.06497 (v1), https://arxiv.org/abs/2104.06497.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Analysis.Noncompactness.Separability
public import Papers.arxiv_2104_06497.BasisGeometry
public import Papers.arxiv_2104_06497.C0SummingBasis
public import Papers.arxiv_2104_06497.EmbeddingModuli
public import Papers.arxiv_2104_06497.LpOneDistortion
public import TauCeti.Analysis.Normed.Lp.Basis

import TauCeti.Analysis.Normed.Lp.Dual

/-!
# Core Quantification of Shrinking Schauder Bases (Section 3)

This module formalizes Definition 3.1, Example 3.2(1)–(2), Theorem 3.3, and Theorem 3.4 in
Section 3 of Chen, Kania, and Ruan, *Quantifying shrinking and boundedly complete bases*
(`arXiv:2104.06497v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Shrinking modulus `sh((x_n))` (Definition 3.1)**: for a real normed space `X` with a Schauder
   basis `b`, we define `shrinkingModulus b` as `sup_{f ∈ B_{X^*}} limsup_n ‖f|_{[x_i : i ≥ n]}‖`,
   show that `limsup_n ‖f‖_n = d(f, V)` where `V = coordSpan b`, establish boundedness above of
   the defining set (`bddAbove_shrinkingModulus_set`), prove `0 ≤ sh ≤ 1`, and characterize
   `shrinkingModulus b = 0 ↔ b.IsShrinking`.
2. **Canonical non-shrinking sequence spaces (Example 3.2(1)–(2))**: we compute
   `shrinkingModulus = 1` for the standard unit vector basis of `ℓ^1(ℕ, ℝ)` and for the summing
   basis `c0SummingBasis` of `C₀(ℕ, ℝ)`.
3. **Hausdorff comparison (Theorem 3.3)**: we prove the two-sided comparison
   `sh ≤ d̂(B_{X^*}, V) ≤ (K + 1) sh` and bound the dual non-separability modulus by
   `sep(B_{X^*}) ≤ d̂(B_{X^*}, V)`.
4. **Non-separability and `ℓ_1`-embedding chain (Theorem 3.4)**: we prove
   `α_{ℓ_1}(X) ≤ sep(B_{X^*})` for every real normed space `X` and combine it with the Hausdorff
   bound to yield `α_{ℓ_1}(X) ≤ sep(B_{X^*}) ≤ d̂(B_{X^*}, V)`.

## Main declarations

* `Papers.«arxiv-2104.06497».shrinkingModulus`,
  `Papers.«arxiv-2104.06497».shrinkingModulus_def`,
  `Papers.«arxiv-2104.06497».limsup_tailDualNorm_eq_infDist`,
  `Papers.«arxiv-2104.06497».bddAbove_shrinkingModulus_set`,
  `Papers.«arxiv-2104.06497».shrinkingModulus_nonneg`,
  `Papers.«arxiv-2104.06497».shrinkingModulus_le_one`,
  `Papers.«arxiv-2104.06497».shrinkingModulus_eq_zero_iff`.
* `Papers.«arxiv-2104.06497».shrinkingModulus_lp_one_basis`,
  `Papers.«arxiv-2104.06497».shrinkingModulus_c0_summingBasis`.
* `Papers.«arxiv-2104.06497».shrinkingModulus_le_directedHausdorffDist`,
  `Papers.«arxiv-2104.06497».directedHausdorffDist_le_add_one_mul_shrinkingModulus`,
  `Papers.«arxiv-2104.06497».shrinkingModulus_directedHausdorffDist_bounds`,
  `Papers.«arxiv-2104.06497».nonseparability_strongDual_le_directedHausdorffDist`.
* `Papers.«arxiv-2104.06497».isoEmbedMeasure_lp_one_le_nonseparability_strongDual`,
  `Papers.«arxiv-2104.06497».isoEmbedMeasure_lp_one_nonseparability_bounds`.

## Source correspondence

* `arXiv:2104.06497v1`, Section 3 (`\label{sec:shrinking}`, Definition 3.1):
  `shrinkingModulus`, `shrinkingModulus_def`, `limsup_tailDualNorm_eq_infDist`,
  `bddAbove_shrinkingModulus_set`, `shrinkingModulus_nonneg`, `shrinkingModulus_le_one`,
  `shrinkingModulus_eq_zero_iff`.
* `arXiv:2104.06497v1`, Section 3, Example 3.2(1)–(2) (`\label{1:ex1}`, `\label{1:ex2}`):
  `shrinkingModulus_lp_one_basis`, `shrinkingModulus_c0_summingBasis`.
* `arXiv:2104.06497v1`, Section 3, Theorem 3.3 (`\label{2.1}`):
  `shrinkingModulus_le_directedHausdorffDist`,
  `directedHausdorffDist_le_add_one_mul_shrinkingModulus`,
  `shrinkingModulus_directedHausdorffDist_bounds`.
* `arXiv:2104.06497v1`, Section 3, Theorem 3.4 (`\label{2.2}`):
  `isoEmbedMeasure_lp_one_le_nonseparability_strongDual`,
  `nonseparability_strongDual_le_directedHausdorffDist`,
  `isoEmbedMeasure_lp_one_nonseparability_bounds`.
-/

public section

namespace Papers.arxiv_2104_06497

noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal Pointwise lp ZeroAtInfty

/-! ### Definition and Basic Properties of the Shrinking Modulus -/

section DefinitionAndBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (b : SchauderBasis ℝ X)

/-- The **shrinking modulus** `sh((x_n))` of a Schauder basis `b` of a real normed space `X`,
defined as the supremum over `f ∈ B_{X^*}` of `limsup_n ‖f|_{[x_i : i ≥ n]}‖`. -/
def shrinkingModulus : ℝ :=
  sSup ((fun f : StrongDual ℝ X ↦ Filter.limsup (tailDualNorm b f) Filter.atTop) ''
    Metric.closedBall 0 1)

/-- Definitional unfolding of `shrinkingModulus`. -/
theorem shrinkingModulus_def :
    shrinkingModulus b =
      sSup ((fun f : StrongDual ℝ X ↦ Filter.limsup (tailDualNorm b f) Filter.atTop) ''
        Metric.closedBall 0 1) := by
  rfl

/-- For every continuous linear functional `f`, the limit superior of its tail dual norms equals
its distance to the closed coordinate span `coordSpan b`. -/
theorem limsup_tailDualNorm_eq_infDist (f : StrongDual ℝ X) :
    Filter.limsup (tailDualNorm b f) Filter.atTop =
      Metric.infDist f (coordSpan b : Set (StrongDual ℝ X)) :=
  (tendsto_tailDualNorm_infDist_coordSpan b f).limsup_eq

private lemma limsup_tailDualNorm_nonneg (f : StrongDual ℝ X) :
    0 ≤ Filter.limsup (tailDualNorm b f) Filter.atTop := by
  rw [limsup_tailDualNorm_eq_infDist b]
  exact Metric.infDist_nonneg

private lemma limsup_tailDualNorm_le_norm (f : StrongDual ℝ X) :
    Filter.limsup (tailDualNorm b f) Filter.atTop ≤ ‖f‖ := by
  rw [limsup_tailDualNorm_eq_infDist b]
  exact (Metric.infDist_le_dist_of_mem (coordSpan b).zero_mem).trans_eq (dist_zero_right f)

/-- Boundedness above of the defining image set of `shrinkingModulus b` over the dual closed
unit ball. -/
theorem bddAbove_shrinkingModulus_set :
    BddAbove ((fun f : StrongDual ℝ X ↦ Filter.limsup (tailDualNorm b f) Filter.atTop) ''
      Metric.closedBall 0 1) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hf
  exact (limsup_tailDualNorm_le_norm b f).trans hf

/-- Nonnegativity of `shrinkingModulus`. -/
theorem shrinkingModulus_nonneg : 0 ≤ shrinkingModulus b :=
  Real.sSup_nonneg fun _ ⟨f, _, hf⟩ ↦ hf ▸ limsup_tailDualNorm_nonneg b f

/-- Upper bound `sh((x_n)) ≤ 1` for `shrinkingModulus`. -/
theorem shrinkingModulus_le_one : shrinkingModulus b ≤ 1 := by
  rw [shrinkingModulus_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨f, hf, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hf
  exact (limsup_tailDualNorm_le_norm b f).trans hf

/-- Characterization of shrinking Schauder bases: `shrinkingModulus b = 0 ↔ b.IsShrinking`. -/
theorem shrinkingModulus_eq_zero_iff : shrinkingModulus b = 0 ↔ b.IsShrinking := by
  have hV_closed : IsClosed (coordSpan b : Set (StrongDual ℝ X)) :=
    Submodule.isClosed_topologicalClosure _
  have hV_ne : (coordSpan b : Set (StrongDual ℝ X)).Nonempty := ⟨0, (coordSpan b).zero_mem⟩
  rw [b.isShrinking_iff, ← coordSpan_def b, Submodule.eq_top_iff']
  constructor
  · intro h0 f
    rcases eq_or_ne f 0 with rfl | hf0
    · exact (coordSpan b).zero_mem
    · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      let g : StrongDual ℝ X := (‖f‖)⁻¹ • f
      have hg_ball : g ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hf_pos), inv_mul_cancel₀ hf_pos.ne']
      have hsup_le :
          Filter.limsup (tailDualNorm b g) Filter.atTop ≤ shrinkingModulus b := by
        rw [shrinkingModulus_def]
        exact le_csSup (bddAbove_shrinkingModulus_set b) ⟨g, hg_ball, rfl⟩
      have hinf0 : Metric.infDist g (coordSpan b : Set (StrongDual ℝ X)) = 0 := by
        rw [← limsup_tailDualNorm_eq_infDist b]
        exact le_antisymm (hsup_le.trans_eq h0) (limsup_tailDualNorm_nonneg b g)
      have hg_mem : g ∈ coordSpan b :=
        (hV_closed.mem_iff_infDist_zero hV_ne).mpr hinf0
      have hf_eq : f = ‖f‖ • g := by
        simp only [g, smul_smul, mul_inv_cancel₀ hf_pos.ne', one_smul]
      rw [hf_eq]
      exact (coordSpan b).smul_mem ‖f‖ hg_mem
  · intro htop
    refine le_antisymm ?_ (shrinkingModulus_nonneg b)
    rw [shrinkingModulus_def]
    refine Real.sSup_le ?_ le_rfl
    rintro _ ⟨f, _, rfl⟩
    dsimp only
    rw [limsup_tailDualNorm_eq_infDist b]
    exact (Metric.infDist_zero_of_mem (htop f)).le

end DefinitionAndBounds

/-! ### Canonical Sequence-Space Examples -/

section Examples

private lemma shrinkingModulus_eq_one_of_forall_apply_eq_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (b : SchauderBasis ℝ X) (hb : ∀ n, ‖b n‖ ≤ 1)
    (f : StrongDual ℝ X) (hf_norm : ‖f‖ ≤ 1) (hf_one : ∀ n, f (b n) = 1) :
    shrinkingModulus b = 1 := by
  refine le_antisymm (shrinkingModulus_le_one b) ?_
  have htail (n : ℕ) : tailDualNorm b f n = 1 := by
    refine le_antisymm ((tailDualNorm_le_norm b f n).trans hf_norm) ?_
    have hmem : b n ∈ tailSpan b n := by
      rw [tailSpan_def]
      exact Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨n, show n ≤ n from le_rfl, rfl⟩)
    have hval : (1 : ℝ) = ‖(f.comp (tailSpan b n).subtypeL) ⟨b n, hmem⟩‖ := by
      simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hf_one n, norm_one]
    calc (1 : ℝ) = ‖(f.comp (tailSpan b n).subtypeL) ⟨b n, hmem⟩‖ := hval
      _ ≤ ‖f.comp (tailSpan b n).subtypeL‖ * ‖(⟨b n, hmem⟩ : tailSpan b n)‖ :=
          (f.comp (tailSpan b n).subtypeL).le_opNorm _
      _ = tailDualNorm b f n * ‖(⟨b n, hmem⟩ : tailSpan b n)‖ := by
          rw [tailDualNorm_def]
      _ ≤ tailDualNorm b f n * 1 :=
          mul_le_mul_of_nonneg_left (hb n) (tailDualNorm_nonneg b f n)
      _ = tailDualNorm b f n := mul_one _
  have hlim : Filter.limsup (tailDualNorm b f) Filter.atTop = 1 := by
    have hfun : tailDualNorm b f = fun _ ↦ 1 := funext htail
    rw [hfun, Filter.limsup_const]
  have hf_ball : f ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  calc (1 : ℝ) = Filter.limsup (tailDualNorm b f) Filter.atTop := hlim.symm
    _ ≤ shrinkingModulus b := by
        rw [shrinkingModulus_def]
        exact le_csSup (bddAbove_shrinkingModulus_set b) ⟨f, hf_ball, rfl⟩

/-- The canonical unit vector basis of `ℓ^1(ℕ, ℝ)` has shrinking modulus `1`. -/
theorem shrinkingModulus_lp_one_basis :
    shrinkingModulus
      ((lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 1)
        ENNReal.one_ne_top).toSchauderBasis) = 1 := by
  let b :=
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 1) ENNReal.one_ne_top).toSchauderBasis
  let f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top 1
  have hb (n : ℕ) : ‖b n‖ ≤ 1 := by
    dsimp only [b]
    rw [UnconditionalSchauderBasis.coe_toSchauderBasis, lp.unconditionalBasis_apply,
      lp.norm_single zero_lt_one, norm_one]
  have hf_norm : ‖f‖ ≤ 1 := by
    dsimp only [f]
    rw [(lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top).norm_map]
    exact lp.norm_le_of_forall_le zero_le_one fun n ↦ by
      rw [lp.infty_coeFn_one, Pi.one_apply, norm_one]
  have hf_one (n : ℕ) : f (b n) = 1 := by
    dsimp only [f, b]
    rw [UnconditionalSchauderBasis.coe_toSchauderBasis, lp.unconditionalBasis_apply,
      lp.dualEquiv_apply_single, lp.infty_coeFn_one, Pi.one_apply, mul_one]
  exact shrinkingModulus_eq_one_of_forall_apply_eq_one b hb f hf_norm hf_one

/-- The summing basis `c0SummingBasis` of `C₀(ℕ, ℝ)` has shrinking modulus `1`. -/
theorem shrinkingModulus_c0_summingBasis :
    shrinkingModulus c0SummingBasis = 1 := by
  let f : StrongDual ℝ C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.evalCLM ℝ 0
  have hb (n : ℕ) : ‖c0SummingBasis n‖ ≤ 1 := by
    rw [c0SummingBasis_apply, norm_c0SummingVec]
  have hf_norm : ‖f‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]
      dsimp only [f]
      rw [ZeroAtInftyContinuousMap.evalCLM_apply]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm x 0
  have hf_one (n : ℕ) : f (c0SummingBasis n) = 1 := by
    dsimp only [f]
    rw [ZeroAtInftyContinuousMap.evalCLM_apply, c0SummingBasis_apply, c0SummingVec_apply]
    simp
  exact shrinkingModulus_eq_one_of_forall_apply_eq_one c0SummingBasis hb f hf_norm hf_one

end Examples

/-! ### Directed Hausdorff Distance and Dual Non-Separability Bounds -/

section HausdorffAndSeparability

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma shrinkingModulus_eq_directedHausdorffDist (b : SchauderBasis ℝ X) :
    shrinkingModulus b =
      Metric.directedHausdorffDist (Metric.closedBall (0 : StrongDual ℝ X) 1)
        (coordSpan b : Set (StrongDual ℝ X)) := by
  rw [shrinkingModulus_def, Metric.directedHausdorffDist_def]
  congr 1
  ext r
  simp only [Set.mem_image, limsup_tailDualNorm_eq_infDist b]

/-- Lower directed-Hausdorff bound for the shrinking modulus:
`shrinkingModulus b ≤ d̂(B_{X^*}, coordSpan b)`. -/
theorem shrinkingModulus_le_directedHausdorffDist (b : SchauderBasis ℝ X) :
    shrinkingModulus b ≤
      Metric.directedHausdorffDist (Metric.closedBall (0 : StrongDual ℝ X) 1)
        (coordSpan b : Set (StrongDual ℝ X)) :=
  (shrinkingModulus_eq_directedHausdorffDist b).le

/-- Upper directed-Hausdorff bound for the shrinking modulus:
`d̂(B_{X^*}, coordSpan b) ≤ (basisConstant b + 1) * shrinkingModulus b`. -/
theorem directedHausdorffDist_le_add_one_mul_shrinkingModulus [CompleteSpace X]
    (b : SchauderBasis ℝ X) :
    Metric.directedHausdorffDist (Metric.closedBall (0 : StrongDual ℝ X) 1)
        (coordSpan b : Set (StrongDual ℝ X)) ≤
      (basisConstant b + 1) * shrinkingModulus b := by
  rw [← shrinkingModulus_eq_directedHausdorffDist b]
  have hK : 1 ≤ basisConstant b + 1 := by linarith [one_le_basisConstant b]
  calc shrinkingModulus b = 1 * shrinkingModulus b := (one_mul _).symm
    _ ≤ (basisConstant b + 1) * shrinkingModulus b :=
        mul_le_mul_of_nonneg_right hK (shrinkingModulus_nonneg b)

/-- Quantitative two-sided comparison between `shrinkingModulus b` and the directed Hausdorff
distance `d̂(B_{X^*}, coordSpan b)`. -/
theorem shrinkingModulus_directedHausdorffDist_bounds [CompleteSpace X]
    (b : SchauderBasis ℝ X) :
    shrinkingModulus b ≤
        Metric.directedHausdorffDist (Metric.closedBall (0 : StrongDual ℝ X) 1)
          (coordSpan b : Set (StrongDual ℝ X)) ∧
      Metric.directedHausdorffDist (Metric.closedBall (0 : StrongDual ℝ X) 1)
          (coordSpan b : Set (StrongDual ℝ X)) ≤
        (basisConstant b + 1) * shrinkingModulus b :=
  ⟨shrinkingModulus_le_directedHausdorffDist b,
    directedHausdorffDist_le_add_one_mul_shrinkingModulus b⟩

/-- For any Schauder basis `b` of `X`, the measure of non-separability of the dual unit ball is
bounded above by the directed Hausdorff distance `d̂(B_{X^*}, coordSpan b)`. -/
theorem nonseparability_strongDual_le_directedHausdorffDist (b : SchauderBasis ℝ X) :
    Metric.nonseparability (Metric.closedBall (0 : StrongDual ℝ X) 1) ≤
      Metric.directedHausdorffDist (Metric.closedBall (0 : StrongDual ℝ X) 1)
        (coordSpan b : Set (StrongDual ℝ X)) := by
  have hsep : TopologicalSpace.IsSeparable (coordSpan b : Set (StrongDual ℝ X)) := by
    rw [coordSpan_def, Submodule.topologicalClosure_coe]
    exact (Set.countable_range b.coord).isSeparable.span.closure
  exact Metric.nonseparability_le_directedHausdorffDist_of_isSeparable
    Metric.isBounded_closedBall hsep ⟨0, (coordSpan b).zero_mem⟩

end HausdorffAndSeparability

/-! ### `ℓ_1` Embedding Measure and Non-Separability Chain -/

section LpOneNonseparability

/-- For every real normed space `X`, the `ℓ_1` isomorphic-embedding modulus is at most the measure
of non-separability of the closed unit ball of `StrongDual ℝ X`:
`α_{ℓ_1}(X) ≤ sep(B_{X^*})`. -/
theorem isoEmbedMeasure_lp_one_le_nonseparability_strongDual
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X ≤
      Metric.nonseparability (Metric.closedBall (0 : StrongDual ℝ X) 1) := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1) := nontrivial_lp_one_real
  by_contra! hlt
  set α : ℝ := isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X
  set s : ℝ := Metric.nonseparability (Metric.closedBall (0 : StrongDual ℝ X) 1)
  have hs0 : 0 ≤ s := Metric.nonseparability_nonneg _
  set c : ℝ := (s + α) / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hc_lt : c < α := by dsimp only [c]; linarith
  obtain ⟨T, hT1, hT_low⟩ := exists_op_bounds_of_lt_isoEmbedMeasure hc_pos hc_lt
  let D : lp (fun _ : ℕ ↦ ℝ) ∞ ≃ₗᵢ[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top
  let S : StrongDual ℝ X →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞ :=
    D.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.precomp ℝ T)
  have hS1 : ‖S‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, D.symm.norm_map,
      ContinuousLinearMap.precomp_apply]
    exact (f.opNorm_comp_le T).trans
      ((mul_le_mul_of_nonneg_left hT1 (norm_nonneg f)).trans_eq (mul_one _))
  let U : Set (lp (fun _ : ℕ ↦ ℝ) ∞) := {θ | ∀ n, ‖(θ : ℕ → ℝ) n‖ = 1}
  have hU_sub : U ⊆ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 := fun θ hθ ↦ by
    rw [mem_closedBall_zero_iff]
    exact lp.norm_le_of_forall_le zero_le_one fun n ↦ (hθ n).le
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_closedBall.subset hU_sub
  have hT_inj : Function.Injective T.toLinearMap := fun z₁ z₂ hz ↦ by
    have hsub : T (z₁ - z₂) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hz
    have h0 : c * ‖z₁ - z₂‖ ≤ 0 := by simpa only [hsub, norm_zero] using hT_low (z₁ - z₂)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h0 hc_pos))
  let M : Submodule ℝ X := LinearMap.range T.toLinearMap
  let e_lin : lp (fun _ : ℕ ↦ ℝ) 1 ≃ₗ[ℝ] M := LinearEquiv.ofInjective T.toLinearMap hT_inj
  have hcU_sub : c • U ⊆ S '' Metric.closedBall (0 : StrongDual ℝ X) 1 := by
    rintro _ ⟨θ, hθ, rfl⟩
    let g : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := D (c • θ)
    have hg_norm : ‖g‖ ≤ c := by
      rw [D.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      have hθ1 : ‖θ‖ ≤ 1 := by
        simpa only [mem_closedBall_zero_iff] using hU_sub hθ
      exact (mul_le_mul_of_nonneg_left hθ1 hc_pos.le).trans_eq (mul_one c)
    let φ₀_lin : M →ₗ[ℝ] ℝ := g.toLinearMap.comp e_lin.symm.toLinearMap
    let φ₀ : StrongDual ℝ M := φ₀_lin.mkContinuous 1 fun m ↦ by
      rw [one_mul]
      let z : lp (fun _ : ℕ ↦ ℝ) 1 := e_lin.symm m
      have hTz : T z = (m : X) := congrArg Subtype.val (e_lin.apply_symm_apply m)
      have hm_norm : c * ‖z‖ ≤ ‖m‖ := by
        calc c * ‖z‖ ≤ ‖T z‖ := hT_low z
          _ = ‖(m : X)‖ := by rw [hTz]
          _ = ‖m‖ := Submodule.norm_coe m
      calc ‖φ₀_lin m‖ = ‖g z‖ := rfl
        _ ≤ ‖g‖ * ‖z‖ := g.le_opNorm z
        _ ≤ c * ‖z‖ := mul_le_mul_of_nonneg_right hg_norm (norm_nonneg z)
        _ ≤ ‖m‖ := hm_norm
    have hφ₀_norm : ‖φ₀‖ ≤ 1 := φ₀_lin.mkContinuous_norm_le zero_le_one _
    obtain ⟨f, hf_ext, hf_norm⟩ := exists_extension_norm_eq M φ₀
    refine ⟨f, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, hf_norm]
      exact hφ₀_norm
    · have hfT : f.comp T = D (c • θ) := by
        ext z
        have hm : (⟨T z, ⟨z, rfl⟩⟩ : M) = e_lin z := rfl
        have h1 : f (T z) = φ₀ ⟨T z, ⟨z, rfl⟩⟩ := hf_ext ⟨T z, ⟨z, rfl⟩⟩
        rw [ContinuousLinearMap.comp_apply, h1]
        change φ₀_lin (e_lin z) = g z
        simp [φ₀_lin]
      change D.symm (f.comp T) = c • θ
      rw [hfT, D.symm_apply_apply]
  have hS_bdd : Bornology.IsBounded (S '' Metric.closedBall (0 : StrongDual ℝ X) 1) :=
    S.lipschitzWith.isBounded_image Metric.isBounded_closedBall
  have hc_le : c ≤ s := calc
    c = c * 1 := (mul_one c).symm
    _ = ‖c‖ * Metric.nonseparability U := by
        rw [Real.norm_eq_abs, abs_of_pos hc_pos, lp.nonseparability_unitSphereCoord_eq_one]
    _ = Metric.nonseparability (c • U) := (Metric.nonseparability_smul c hU_bdd).symm
    _ ≤ Metric.nonseparability (S '' Metric.closedBall (0 : StrongDual ℝ X) 1) :=
        Metric.nonseparability_mono hcU_sub hS_bdd
    _ ≤ ‖S‖ * Metric.nonseparability (Metric.closedBall (0 : StrongDual ℝ X) 1) :=
        S.nonseparability_image_le Metric.isBounded_closedBall
    _ ≤ 1 * s := mul_le_mul_of_nonneg_right hS1 hs0
    _ = s := one_mul s
  dsimp only [c] at hc_lt hc_le
  linarith

end LpOneNonseparability

section NonseparabilityBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (b : SchauderBasis ℝ X)

/-- Combined quantitative bounds `α_{ℓ_1}(X) ≤ sep(B_{X^*}) ≤ d̂(B_{X^*}, coordSpan b)` for a
real normed space `X` with a Schauder basis `b`. -/
theorem isoEmbedMeasure_lp_one_nonseparability_bounds :
    isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X ≤
        Metric.nonseparability (Metric.closedBall (0 : StrongDual ℝ X) 1) ∧
      Metric.nonseparability (Metric.closedBall (0 : StrongDual ℝ X) 1) ≤
        Metric.directedHausdorffDist (Metric.closedBall (0 : StrongDual ℝ X) 1)
          (coordSpan b : Set (StrongDual ℝ X)) :=
  ⟨isoEmbedMeasure_lp_one_le_nonseparability_strongDual,
    nonseparability_strongDual_le_directedHausdorffDist b⟩

end NonseparabilityBounds

end

end Papers.arxiv_2104_06497
