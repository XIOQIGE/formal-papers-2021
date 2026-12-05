module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amra Rekić-Vuković, Nermin Okičić,
   "Another look at the continuity of moduli of noncompact convexity", arXiv:2111.12407v1,
   https://arxiv.org/abs/2111.12407. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Noncompactness.ConvexityModulus

/-!
# Minimal-Set Modulus and Characteristic of Noncompact Convexity

This module formalizes the general Banach- and normed-space theory of Section 2 of Amra
Rekić-Vuković and Nermin Okičić, *"Another look at the continuity of moduli of noncompact
convexity"* (`arXiv:2111.12407v1`):

* **Definition 2.1 & Equation (2.1)** (lines 67–75): the minimal-set modulus of noncompact
  convexity `minimalNoncompactConvexityModulus` (`Δ'_{E,φ}`) defined via `φ`-minimal subsets of the
  closed unit ball, its lower-bound characterization and monotonicity API, and the general
  inequality `modulus_le_minimalModulus` (`Δ_{E,φ}(ε) ≤ Δ'_{E,φ}(ε)`).
* **Theorems 2.2–2.3 & Lemma 2.4** (lines 77–140): equality `Δ'_{E,φ}(ε) = Δ_{E,φ}(ε)` for strictly
  minimalizable measures of noncompactness (`minimalModulus_eq_modulus_of_isStrictlyMinimalizable`),
  for minimalizable measures of noncompactness (`modulus_eq_minimalModulus_of_isMinimalizable`), and
  for the Hausdorff measure `χ` on separable real normed spaces
  (`hausdorffModulus_eq_minimalModulus_of_separableSpace`).
* **Equations (2.4)–(2.9), Lemmas 2.5–2.6, and Theorem 2.8** (lines 142–235): comparison chains
  across Clarkson's modulus `δ_E` (`TauCeti.modulusOfConvexity`) and the Kuratowski (`α`),
  Istrăţescu (`β`), and Hausdorff (`χ`) moduli and minimal-set moduli, equality
  `Δ_{E,α}(ε) = Δ_{E,β}(ε)` when `α` is minimalizable
  (`kuratowskiModulus_eq_istratescuModulus_of_isMinimalizable`), and its contrapositive criterion
  for non-minimalizability of `α` (`not_isMinimalizable_kuratowski_of_modulus_ne`).
* **Characteristics of convexity and noncompact convexity** (lines 244–249):
  `minimalNoncompactConvexityCharacteristic` (`ε'_φ(E)`), `clarksonCharacteristic` (`ε_0(E)`),
  the unconditional inequality `minimalCharacteristic_le_characteristic` (`ε'_φ(E) ≤ ε_φ(E)`), and
  the comparison chain `minimalCharacteristic_comparison_chain`
  (`ε'_χ(E) ≤ ε'_α(E) ≤ ε'_β(E) ≤ ε_0(E)`).

## Main declarations

* `Papers.arxiv_2111_12407.minimalNoncompactConvexityModulus`,
  `Papers.arxiv_2111_12407.minimalNoncompactConvexityCharacteristic`,
  `Papers.arxiv_2111_12407.clarksonCharacteristic`.
* `Papers.arxiv_2111_12407.modulus_le_minimalModulus`,
  `Papers.arxiv_2111_12407.minimalModulus_eq_modulus_of_isStrictlyMinimalizable`,
  `Papers.arxiv_2111_12407.modulus_eq_minimalModulus_of_isMinimalizable`,
  `Papers.arxiv_2111_12407.hausdorffModulus_eq_minimalModulus_of_separableSpace`.
* `Papers.arxiv_2111_12407.modulus_comparison_chain`,
  `Papers.arxiv_2111_12407.kuratowskiModulus_le_minimalIstratescu_le_minimalHausdorff`,
  `Papers.arxiv_2111_12407.minimalIstratescuModulus_le_minimalKuratowskiModulus`,
  `Papers.arxiv_2111_12407.minimalModulus_chain_of_isMinimalizable_kuratowski`,
  `Papers.arxiv_2111_12407.minimalKuratowskiModulus_le_minimalHausdorffModulus`,
  `Papers.arxiv_2111_12407.minimalModulus_comparison_chain`,
  `Papers.arxiv_2111_12407.kuratowskiModulus_eq_istratescuModulus_of_isMinimalizable`,
  `Papers.arxiv_2111_12407.not_isMinimalizable_kuratowski_of_modulus_ne`.
* `Papers.arxiv_2111_12407.minimalCharacteristic_le_characteristic`,
  `Papers.arxiv_2111_12407.minimalCharacteristic_comparison_chain`.

## Source correspondence

* Section 2 of `arXiv:2111.12407v1`: Definition 2.1 (lines 67–70), Equation (2.1) (lines 73–75),
  Theorem 2.2 & Equation (2.2) (lines 77–93), Theorem 2.3 & Equation (2.3) (lines 95–114),
  Lemma 2.4 (lines 126–140), Equation (2.4) & display (lines 142–147), Lemma 2.5 (lines 149–160),
  Equation (2.5) (lines 162–165), Lemma 2.6 & Equations (2.6)–(2.7) (lines 167–193), Equation (2.8)
  (lines 195–200), Theorem 2.8 & Equation (2.9) (lines 220–235), and characteristics (lines
  244–249).

## Formalization Notes

None in the general abstract normed-space theorems of this module; see
`README.md#formalization-notes` for sequence-space and continuity errata.
-/

@[expose] public section

namespace Papers.arxiv_2111_12407

open Set Metric Bornology

section DefinitionsAndAPI

/-- Minimal-set modulus of noncompact convexity `Δ'_{E,φ}(ε)` of a real normed space `E` with
respect to a functional `φ : Set E → ℝ`, defined as the infimal convex-hull distance deficit
`1 - infDist 0 (convexHull ℝ A)` over `φ`-minimal subsets `A ⊆ closedBall 0 1` satisfying `ε < φ A`
(capped at `1`). -/
noncomputable def minimalNoncompactConvexityModulus (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Set E → ℝ) (ε : ℝ) : ℝ :=
  sInf (insert 1 {d : ℝ | ∃ A ⊆ Metric.closedBall (0 : E) 1,
    Metric.IsMinimalFor φ A ∧ ε < φ A ∧ d = 1 - Metric.infDist 0 (convexHull ℝ A)})

/-- Definitional unfolding of `minimalNoncompactConvexityModulus`. -/
lemma minimalNoncompactConvexityModulus_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Set E → ℝ) (ε : ℝ) :
    minimalNoncompactConvexityModulus E φ ε =
      sInf (insert 1 {d : ℝ | ∃ A ⊆ Metric.closedBall (0 : E) 1,
        Metric.IsMinimalFor φ A ∧ ε < φ A ∧ d = 1 - Metric.infDist 0 (convexHull ℝ A)}) :=
  rfl

/-- Characteristic of noncompact convexity `ε'_φ(E)` associated with
`minimalNoncompactConvexityModulus` on `[0, φ (closedBall 0 1)]`. -/
noncomputable def minimalNoncompactConvexityCharacteristic (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Set E → ℝ) : ℝ :=
  sSup (insert 0 {ε : ℝ | ε ∈ Set.Icc 0 (φ (Metric.closedBall (0 : E) 1)) ∧
    minimalNoncompactConvexityModulus E φ ε = 0})

/-- Definitional unfolding of `minimalNoncompactConvexityCharacteristic`. -/
lemma minimalNoncompactConvexityCharacteristic_def (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Set E → ℝ) :
    minimalNoncompactConvexityCharacteristic E φ =
      sSup (insert 0 {ε : ℝ | ε ∈ Set.Icc 0 (φ (Metric.closedBall (0 : E) 1)) ∧
        minimalNoncompactConvexityModulus E φ ε = 0}) :=
  rfl

/-- Classical Clarkson characteristic of convexity `ε_0(E) = sup {ε ≥ 0 | δ_E(ε) = 0}` associated
with `TauCeti.modulusOfConvexity`. -/
noncomputable def clarksonCharacteristic (E : Type*) [SeminormedAddCommGroup E] : ℝ :=
  sSup (insert 0 {ε : ℝ | 0 ≤ ε ∧ TauCeti.modulusOfConvexity E ε = 0})

/-- Definitional unfolding of `clarksonCharacteristic`. -/
lemma clarksonCharacteristic_def (E : Type*) [SeminormedAddCommGroup E] :
    clarksonCharacteristic E =
      sSup (insert 0 {ε : ℝ | 0 ≤ ε ∧ TauCeti.modulusOfConvexity E ε = 0}) :=
  rfl

private lemma infDist_convexHull_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hA : A ⊆ Metric.closedBall (0 : E) 1) :
    Metric.infDist 0 (convexHull ℝ A) ≤ 1 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · exact (Metric.infDist_le_dist_of_mem (subset_convexHull ℝ A ha)).trans
      (by simpa [dist_zero_left] using hA ha)

private lemma minimalNoncompactConvexityModulus_bddBelow (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Set E → ℝ) (ε : ℝ) :
    BddBelow (insert 1 {d : ℝ | ∃ A ⊆ Metric.closedBall (0 : E) 1,
      Metric.IsMinimalFor φ A ∧ ε < φ A ∧ d = 1 - Metric.infDist 0 (convexHull ℝ A)}) := by
  refine ⟨0, ?_⟩
  rintro d (rfl | ⟨A, hA, -, -, rfl⟩)
  · exact zero_le_one
  · exact sub_nonneg.mpr (infDist_convexHull_le_one hA)

/-- Characterization of lower bounds for `minimalNoncompactConvexityModulus`. -/
theorem le_minimalNoncompactConvexityModulus_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : Set E → ℝ} {ε a : ℝ} :
    a ≤ minimalNoncompactConvexityModulus E φ ε ↔ a ≤ 1 ∧
      ∀ A ⊆ Metric.closedBall (0 : E) 1, Metric.IsMinimalFor φ A → ε < φ A →
        a ≤ 1 - Metric.infDist 0 (convexHull ℝ A) := by
  rw [minimalNoncompactConvexityModulus_def,
    le_csInf_iff (minimalNoncompactConvexityModulus_bddBelow E φ ε) (insert_nonempty _ _)]
  constructor
  · intro h
    exact ⟨h 1 (mem_insert _ _), fun A hA hmin hφ ↦
      h _ (mem_insert_of_mem _ ⟨A, hA, hmin, hφ, rfl⟩)⟩
  · rintro ⟨ha, h⟩ d (rfl | ⟨A, hA, hmin, hφ, rfl⟩)
    exacts [ha, h A hA hmin hφ]

/-- `minimalNoncompactConvexityModulus` is nonnegative. -/
theorem minimalNoncompactConvexityModulus_nonneg (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Set E → ℝ) (ε : ℝ) :
    0 ≤ minimalNoncompactConvexityModulus E φ ε :=
  le_minimalNoncompactConvexityModulus_iff.mpr
    ⟨zero_le_one, fun _ hA _ _ ↦ sub_nonneg.mpr (infDist_convexHull_le_one hA)⟩

/-- `minimalNoncompactConvexityModulus` is at most `1`. -/
theorem minimalNoncompactConvexityModulus_le_one (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Set E → ℝ) (ε : ℝ) :
    minimalNoncompactConvexityModulus E φ ε ≤ 1 :=
  (le_minimalNoncompactConvexityModulus_iff.mp le_rfl).1

/-- Upper bound for `minimalNoncompactConvexityModulus` from any `φ`-minimal admissible subset of
the closed unit ball. -/
theorem minimalNoncompactConvexityModulus_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Set E → ℝ} {ε : ℝ} {A : Set E} (hA : A ⊆ Metric.closedBall (0 : E) 1)
    (hmin : Metric.IsMinimalFor φ A) (hφ : ε < φ A) :
    minimalNoncompactConvexityModulus E φ ε ≤ 1 - Metric.infDist 0 (convexHull ℝ A) :=
  (le_minimalNoncompactConvexityModulus_iff.mp le_rfl).2 A hA hmin hφ

/-- `minimalNoncompactConvexityModulus` is monotone in `ε`. -/
theorem monotone_minimalNoncompactConvexityModulus (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Set E → ℝ) :
    Monotone (minimalNoncompactConvexityModulus E φ) := fun ε₁ _ hε ↦
  le_minimalNoncompactConvexityModulus_iff.mpr
    ⟨minimalNoncompactConvexityModulus_le_one E φ ε₁,
      fun _ hA hmin hφ ↦ minimalNoncompactConvexityModulus_le hA hmin (hε.trans_lt hφ)⟩

/-- `minimalNoncompactConvexityCharacteristic` is nonnegative. -/
theorem minimalNoncompactConvexityCharacteristic_nonneg (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Set E → ℝ) :
    0 ≤ minimalNoncompactConvexityCharacteristic E φ := by
  refine Real.sSup_nonneg ?_
  rintro ε (rfl | ⟨hε, -⟩)
  exacts [le_rfl, hε.1]

/-- `minimalNoncompactConvexityCharacteristic` is bounded above by
`max 0 (φ (closedBall 0 1))`. -/
theorem minimalNoncompactConvexityCharacteristic_le_closedBall (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Set E → ℝ) :
    minimalNoncompactConvexityCharacteristic E φ ≤
      max 0 (φ (Metric.closedBall (0 : E) 1)) := by
  refine csSup_le (insert_nonempty 0 _) ?_
  rintro ε (rfl | ⟨hε, -⟩)
  exacts [le_max_left _ _, hε.2.trans (le_max_right _ _)]

private lemma one_sub_infDist_convexHull_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B A : Set E} (hBA : B ⊆ A) (hBne : B.Nonempty) :
    1 - Metric.infDist 0 (convexHull ℝ B) ≤ 1 - Metric.infDist 0 (convexHull ℝ A) :=
  sub_le_sub_left
    (Metric.infDist_le_infDist_of_subset (convexHull_mono hBA) hBne.convexHull) 1

private lemma infinite_of_pos_mnc {X : Type*} [TopologicalSpace X] [Bornology X] [R1Space X]
    {φ : Set X → ℝ} [Metric.IsTopologicalMNC φ] {A : Set X}
    (hA : IsBounded A) (hpos : 0 < φ A) : A.Infinite := fun hfin ↦
  hpos.ne' ((Metric.IsTopologicalMNC.eq_zero_iff (φ := φ) A hA).mpr
    hfin.isCompact.closure)

end DefinitionsAndAPI

section MinimalizabilityAndEquality

/-- For any functional `φ : Set E → ℝ` and `ε : ℝ`, the classical modulus of noncompact convexity
is bounded above by the minimal-set modulus: `Δ_{E,φ}(ε) ≤ Δ'_{E,φ}(ε)`. -/
theorem modulus_le_minimalModulus (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Set E → ℝ) (ε : ℝ) :
    NormedSpace.noncompactConvexityModulus E φ ε ≤
      minimalNoncompactConvexityModulus E φ ε :=
  le_minimalNoncompactConvexityModulus_iff.mpr
    ⟨NormedSpace.noncompactConvexityModulus_le_one E φ ε,
      fun _ hA _ hφ ↦ NormedSpace.noncompactConvexityModulus_le hA hφ⟩

/-- If `φ` is a strictly minimalizable measure of noncompactness on `E`, then
`Δ'_{E,φ}(ε) = Δ_{E,φ}(ε)` for all `ε ≥ 0`. -/
theorem minimalModulus_eq_modulus_of_isStrictlyMinimalizable
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Set E → ℝ}
    [Metric.IsTopologicalMNC φ] (hmin : Metric.IsStrictlyMinimalizable φ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    minimalNoncompactConvexityModulus E φ ε =
      NormedSpace.noncompactConvexityModulus E φ ε := by
  refine le_antisymm ?_ (modulus_le_minimalModulus E φ ε)
  refine NormedSpace.le_noncompactConvexityModulus_iff.mpr
    ⟨minimalNoncompactConvexityModulus_le_one E φ ε, fun A hA hφA ↦ ?_⟩
  have hAbdd : IsBounded A := isBounded_closedBall.subset hA
  have hAinf : A.Infinite := infinite_of_pos_mnc hAbdd (hε.trans_lt hφA)
  obtain ⟨B, hBA, hBmin, hBφ⟩ := hmin A hAinf hAbdd
  exact (minimalNoncompactConvexityModulus_le (hBA.trans hA) hBmin (hBφ.symm ▸ hφA)).trans
    (one_sub_infDist_convexHull_mono hBA hBmin.1.nonempty)

/-- If `φ` is a minimalizable measure of noncompactness on `E`, then `Δ_{E,φ}(ε) = Δ'_{E,φ}(ε)`
for all `ε ≥ 0`. -/
theorem modulus_eq_minimalModulus_of_isMinimalizable
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Set E → ℝ}
    [Metric.IsTopologicalMNC φ] (hmin : Metric.IsMinimalizable φ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    NormedSpace.noncompactConvexityModulus E φ ε =
      minimalNoncompactConvexityModulus E φ ε := by
  refine le_antisymm (modulus_le_minimalModulus E φ ε) ?_
  refine NormedSpace.le_noncompactConvexityModulus_iff.mpr
    ⟨minimalNoncompactConvexityModulus_le_one E φ ε, fun A hA hφA ↦ ?_⟩
  have hAbdd : IsBounded A := isBounded_closedBall.subset hA
  have hAinf : A.Infinite := infinite_of_pos_mnc hAbdd (hε.trans_lt hφA)
  obtain ⟨B, hBA, hBmin, hBφ⟩ :=
    hmin A hAinf hAbdd ((φ A - ε) / 2) (half_pos (sub_pos.mpr hφA))
  exact (minimalNoncompactConvexityModulus_le (hBA.trans hA) hBmin (by linarith)).trans
    (one_sub_infDist_convexHull_mono hBA hBmin.1.nonempty)

/-- On a separable real normed space `E`, `Δ_{E,χ}(ε) = Δ'_{E,χ}(ε)` for all `ε ≥ 0`. -/
theorem hausdorffModulus_eq_minimalModulus_of_separableSpace
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    {ε : ℝ} (hε : 0 ≤ ε) :
    NormedSpace.noncompactConvexityModulus E Metric.hausdorffNoncompactness ε =
      minimalNoncompactConvexityModulus E Metric.hausdorffNoncompactness ε := by
  refine le_antisymm (modulus_le_minimalModulus E _ ε) ?_
  refine NormedSpace.le_noncompactConvexityModulus_iff.mpr
    ⟨minimalNoncompactConvexityModulus_le_one E _ ε, fun A hA hφA ↦ ?_⟩
  have hAbdd : IsBounded A := isBounded_closedBall.subset hA
  have hAinf : A.Infinite := fun hfin ↦ by
    rw [(Metric.hausdorffNoncompactness_eq_zero_iff hAbdd).mpr hfin.isCompact.totallyBounded]
      at hφA
    linarith
  obtain ⟨B, hBA, hBmin, hBeq⟩ :=
    Metric.isStrictlyMinimalizable_hausdorffNoncompactness A hAinf hAbdd
  exact (minimalNoncompactConvexityModulus_le (hBA.trans hA) hBmin (hBeq.symm ▸ hφA)).trans
    (one_sub_infDist_convexHull_mono hBA hBmin.1.nonempty)

end MinimalizabilityAndEquality

section ComparisonChains

/-- Classical comparison chain `δ_E(ε) ≤ Δ_{E,α}(ε) ≤ Δ_{E,β}(ε) ≤ Δ_{E,χ}(ε)`. -/
theorem modulus_comparison_chain (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ) :
    TauCeti.modulusOfConvexity E ε ≤
        NormedSpace.noncompactConvexityModulus E Metric.kuratowskiMeasure ε ∧
      NormedSpace.noncompactConvexityModulus E Metric.kuratowskiMeasure ε ≤
        NormedSpace.noncompactConvexityModulus E Metric.istratescuNoncompactness ε ∧
      NormedSpace.noncompactConvexityModulus E Metric.istratescuNoncompactness ε ≤
        NormedSpace.noncompactConvexityModulus E Metric.hausdorffNoncompactness ε :=
  ⟨NormedSpace.modulusOfConvexity_le_noncompactConvexityModulus_kuratowski E ε,
    NormedSpace.noncompactConvexityModulus_kuratowski_le_istratescu E ε,
    NormedSpace.noncompactConvexityModulus_istratescu_le_hausdorff E ε⟩

/-- On a Banach space `E`, `Δ_{E,α}(ε) ≤ Δ'_{E,β}(ε) ≤ Δ'_{E,χ}(ε)` for all `ε ≥ 0`. -/
theorem kuratowskiModulus_le_minimalIstratescu_le_minimalHausdorff
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ε : ℝ} (hε : 0 ≤ ε) :
    NormedSpace.noncompactConvexityModulus E Metric.kuratowskiMeasure ε ≤
        minimalNoncompactConvexityModulus E Metric.istratescuNoncompactness ε ∧
      minimalNoncompactConvexityModulus E Metric.istratescuNoncompactness ε ≤
        minimalNoncompactConvexityModulus E Metric.hausdorffNoncompactness ε := by
  have hβ_eq : NormedSpace.noncompactConvexityModulus E Metric.istratescuNoncompactness ε =
      minimalNoncompactConvexityModulus E Metric.istratescuNoncompactness ε :=
    modulus_eq_minimalModulus_of_isMinimalizable E
      Metric.isMinimalizable_istratescuNoncompactness hε
  exact ⟨(NormedSpace.noncompactConvexityModulus_kuratowski_le_istratescu E ε).trans_eq hβ_eq,
    hβ_eq.symm.trans_le ((NormedSpace.noncompactConvexityModulus_istratescu_le_hausdorff E ε).trans
      (modulus_le_minimalModulus E Metric.hausdorffNoncompactness ε))⟩

/-- For every real normed space `E` and `ε : ℝ`, `Δ'_{E,β}(ε) ≤ Δ'_{E,α}(ε)`. -/
theorem minimalIstratescuModulus_le_minimalKuratowskiModulus
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ) :
    minimalNoncompactConvexityModulus E Metric.istratescuNoncompactness ε ≤
      minimalNoncompactConvexityModulus E Metric.kuratowskiMeasure ε := by
  refine le_minimalNoncompactConvexityModulus_iff.mpr
    ⟨minimalNoncompactConvexityModulus_le_one E _ ε, fun A hA hAmin hαA ↦ ?_⟩
  obtain ⟨hBmin, heq⟩ :=
    Metric.isMinimalFor_istratescu_of_kuratowskiMeasure (isBounded_closedBall.subset hA) hAmin
  exact minimalNoncompactConvexityModulus_le hA hBmin (heq.symm ▸ hαA)

/-- For every real normed space `E` and `ε : ℝ`, `Δ'_{E,α}(ε) ≤ Δ'_{E,χ}(ε)`. -/
theorem minimalKuratowskiModulus_le_minimalHausdorffModulus
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ) :
    minimalNoncompactConvexityModulus E Metric.kuratowskiMeasure ε ≤
      minimalNoncompactConvexityModulus E Metric.hausdorffNoncompactness ε := by
  refine le_minimalNoncompactConvexityModulus_iff.mpr
    ⟨minimalNoncompactConvexityModulus_le_one E _ ε, fun A hA hAmin hχA ↦ ?_⟩
  have hAbdd : IsBounded A := isBounded_closedBall.subset hA
  obtain ⟨B, hBA, hBmin⟩ := Metric.exists_isMinimalFor_kuratowskiMeasure hAmin.1 hAbdd
  have hBbdd : IsBounded B := hAbdd.subset hBA
  have hχB : Metric.hausdorffNoncompactness B = Metric.hausdorffNoncompactness A :=
    hAmin.2.2 B hBA hBmin.1
  have hαB : ε < Metric.kuratowskiMeasure B :=
    (hχB ▸ hχA).trans_le ((Metric.hausdorffNoncompactness_le_istratescuNoncompactness hBbdd).trans
      (Metric.istratescuNoncompactness_le_kuratowskiMeasure hBbdd))
  exact (minimalNoncompactConvexityModulus_le (hBA.trans hA) hBmin hαB).trans
    (one_sub_infDist_convexHull_mono hBA hBmin.1.nonempty)

/-- On a Banach space where `α` is minimalizable, `Δ'_{E,β}(ε) = Δ'_{E,α}(ε) ≤ Δ'_{E,χ}(ε)` for
all `ε ≥ 0`. -/
theorem minimalModulus_chain_of_isMinimalizable_kuratowski
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hmin : Metric.IsMinimalizable (Metric.kuratowskiMeasure : Set E → ℝ))
    {ε : ℝ} (hε : 0 ≤ ε) :
    minimalNoncompactConvexityModulus E Metric.istratescuNoncompactness ε =
        minimalNoncompactConvexityModulus E Metric.kuratowskiMeasure ε ∧
      minimalNoncompactConvexityModulus E Metric.kuratowskiMeasure ε ≤
        minimalNoncompactConvexityModulus E Metric.hausdorffNoncompactness ε := by
  refine ⟨le_antisymm (minimalIstratescuModulus_le_minimalKuratowskiModulus E ε) ?_,
    minimalKuratowskiModulus_le_minimalHausdorffModulus E ε⟩
  rw [← modulus_eq_minimalModulus_of_isMinimalizable E hmin hε,
    ← modulus_eq_minimalModulus_of_isMinimalizable E
      Metric.isMinimalizable_istratescuNoncompactness hε]
  exact NormedSpace.noncompactConvexityModulus_kuratowski_le_istratescu E ε

/-- Minimal-set modulus comparison chain
`δ_E(ε) ≤ Δ'_{E,β}(ε) ≤ Δ'_{E,α}(ε) ≤ Δ'_{E,χ}(ε)`. -/
theorem minimalModulus_comparison_chain
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ) :
    TauCeti.modulusOfConvexity E ε ≤
        minimalNoncompactConvexityModulus E Metric.istratescuNoncompactness ε ∧
      minimalNoncompactConvexityModulus E Metric.istratescuNoncompactness ε ≤
        minimalNoncompactConvexityModulus E Metric.kuratowskiMeasure ε ∧
      minimalNoncompactConvexityModulus E Metric.kuratowskiMeasure ε ≤
        minimalNoncompactConvexityModulus E Metric.hausdorffNoncompactness ε :=
  ⟨(NormedSpace.modulusOfConvexity_le_noncompactConvexityModulus_kuratowski E ε).trans
      ((NormedSpace.noncompactConvexityModulus_kuratowski_le_istratescu E ε).trans
        (modulus_le_minimalModulus E Metric.istratescuNoncompactness ε)),
    minimalIstratescuModulus_le_minimalKuratowskiModulus E ε,
    minimalKuratowskiModulus_le_minimalHausdorffModulus E ε⟩

/-- If `α` is minimalizable on a Banach space `E`, then `Δ_{E,α}(ε) = Δ_{E,β}(ε)` for all
`ε ≥ 0`. -/
theorem kuratowskiModulus_eq_istratescuModulus_of_isMinimalizable
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hmin : Metric.IsMinimalizable (Metric.kuratowskiMeasure : Set E → ℝ))
    {ε : ℝ} (hε : 0 ≤ ε) :
    NormedSpace.noncompactConvexityModulus E Metric.kuratowskiMeasure ε =
      NormedSpace.noncompactConvexityModulus E Metric.istratescuNoncompactness ε := by
  refine le_antisymm (NormedSpace.noncompactConvexityModulus_kuratowski_le_istratescu E ε) ?_
  calc NormedSpace.noncompactConvexityModulus E Metric.istratescuNoncompactness ε
      = minimalNoncompactConvexityModulus E Metric.istratescuNoncompactness ε :=
        modulus_eq_minimalModulus_of_isMinimalizable E
          Metric.isMinimalizable_istratescuNoncompactness hε
    _ ≤ minimalNoncompactConvexityModulus E Metric.kuratowskiMeasure ε :=
        minimalIstratescuModulus_le_minimalKuratowskiModulus E ε
    _ = NormedSpace.noncompactConvexityModulus E Metric.kuratowskiMeasure ε :=
        (modulus_eq_minimalModulus_of_isMinimalizable E hmin hε).symm

/-- If `Δ_{E,α}(ε) ≠ Δ_{E,β}(ε)` for some `ε ≥ 0` on a Banach space `E`, then `α` is neither
minimalizable nor strictly minimalizable on `E`. -/
theorem not_isMinimalizable_kuratowski_of_modulus_ne
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ε : ℝ} (hε : 0 ≤ ε)
    (hne : NormedSpace.noncompactConvexityModulus E Metric.kuratowskiMeasure ε ≠
      NormedSpace.noncompactConvexityModulus E Metric.istratescuNoncompactness ε) :
    ¬ Metric.IsMinimalizable (Metric.kuratowskiMeasure : Set E → ℝ) ∧
      ¬ Metric.IsStrictlyMinimalizable (Metric.kuratowskiMeasure : Set E → ℝ) := by
  have hnot : ¬ Metric.IsMinimalizable (Metric.kuratowskiMeasure : Set E → ℝ) :=
    fun hmin ↦ hne (kuratowskiModulus_eq_istratescuModulus_of_isMinimalizable E hmin hε)
  exact ⟨hnot, fun hs ↦ hnot hs.toIsMinimalizable⟩

end ComparisonChains

section Characteristics

private lemma clarksonCharacteristic_bddAbove (E : Type*) [SeminormedAddCommGroup E] :
    BddAbove (insert (0 : ℝ) {ε : ℝ | 0 ≤ ε ∧ TauCeti.modulusOfConvexity E ε = 0}) := by
  refine bddAbove_insert.mpr ⟨2, fun ε ⟨_, h0⟩ ↦ ?_⟩
  by_contra! hgt
  have h1 := TauCeti.modulusOfConvexity_eq_one_of_two_lt (E := E) hgt
  linarith

private lemma characteristic_bddAbove (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Set E → ℝ) :
    BddAbove (insert (0 : ℝ) {ε : ℝ | ε ∈ Set.Icc 0 (φ (Metric.closedBall (0 : E) 1)) ∧
      NormedSpace.noncompactConvexityModulus E φ ε = 0}) :=
  bddAbove_insert.mpr ⟨max 0 (φ (Metric.closedBall (0 : E) 1)),
    fun _ ⟨hε, _⟩ ↦ hε.2.trans (le_max_right _ _)⟩

private lemma minimalCharacteristic_bddAbove (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Set E → ℝ) :
    BddAbove (insert (0 : ℝ) {ε : ℝ | ε ∈ Set.Icc 0 (φ (Metric.closedBall (0 : E) 1)) ∧
      minimalNoncompactConvexityModulus E φ ε = 0}) :=
  bddAbove_insert.mpr ⟨max 0 (φ (Metric.closedBall (0 : E) 1)),
    fun _ ⟨hε, _⟩ ↦ hε.2.trans (le_max_right _ _)⟩

/-- For every real normed space `E` and functional `φ : Set E → ℝ`,
`ε'_φ(E) ≤ ε_φ(E)`. -/
theorem minimalCharacteristic_le_characteristic (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Set E → ℝ) :
    minimalNoncompactConvexityCharacteristic E φ ≤
      NormedSpace.noncompactConvexityCharacteristic E φ := by
  refine csSup_le_csSup (characteristic_bddAbove E φ) (insert_nonempty 0 _) ?_
  rintro ε (rfl | ⟨hε, h0⟩)
  · exact mem_insert 0 _
  · exact Or.inr ⟨hε, le_antisymm
      ((modulus_le_minimalModulus E φ ε).trans h0.le)
      (NormedSpace.noncompactConvexityModulus_nonneg E φ ε)⟩

/-- Characteristic comparison chain `ε'_χ(E) ≤ ε'_α(E) ≤ ε'_β(E) ≤ ε_0(E)`. -/
theorem minimalCharacteristic_comparison_chain (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    minimalNoncompactConvexityCharacteristic E Metric.hausdorffNoncompactness ≤
        minimalNoncompactConvexityCharacteristic E Metric.kuratowskiMeasure ∧
      minimalNoncompactConvexityCharacteristic E Metric.kuratowskiMeasure ≤
        minimalNoncompactConvexityCharacteristic E Metric.istratescuNoncompactness ∧
      minimalNoncompactConvexityCharacteristic E Metric.istratescuNoncompactness ≤
        clarksonCharacteristic E := by
  have hχ_le_α : Metric.hausdorffNoncompactness (Metric.closedBall (0 : E) 1) ≤
      Metric.kuratowskiMeasure (Metric.closedBall (0 : E) 1) :=
    (Metric.hausdorffNoncompactness_le_istratescuNoncompactness Metric.isBounded_closedBall).trans
      (Metric.istratescuNoncompactness_le_kuratowskiMeasure Metric.isBounded_closedBall)
  refine ⟨?_, ?_, ?_⟩
  · refine csSup_le_csSup (minimalCharacteristic_bddAbove E Metric.kuratowskiMeasure)
      (insert_nonempty 0 _) ?_
    rintro ε (rfl | ⟨hε, hχ0⟩)
    · exact mem_insert 0 _
    · exact Or.inr ⟨⟨hε.1, hε.2.trans hχ_le_α⟩, le_antisymm
        ((minimalKuratowskiModulus_le_minimalHausdorffModulus E ε).trans hχ0.le)
        (minimalNoncompactConvexityModulus_nonneg E _ ε)⟩
  · refine csSup_le_csSup (minimalCharacteristic_bddAbove E Metric.istratescuNoncompactness)
      (insert_nonempty 0 _) ?_
    rintro ε (rfl | ⟨hε, hα0⟩)
    · exact mem_insert 0 _
    · have hβ0 : minimalNoncompactConvexityModulus E Metric.istratescuNoncompactness ε = 0 :=
        le_antisymm
          ((minimalIstratescuModulus_le_minimalKuratowskiModulus E ε).trans hα0.le)
          (minimalNoncompactConvexityModulus_nonneg E _ ε)
      have hε_le_β : ε ≤ Metric.istratescuNoncompactness (Metric.closedBall (0 : E) 1) := by
        by_contra! hgt
        have h1 : minimalNoncompactConvexityModulus E Metric.istratescuNoncompactness ε = 1 :=
          le_antisymm (minimalNoncompactConvexityModulus_le_one E _ ε)
            (le_minimalNoncompactConvexityModulus_iff.mpr
              ⟨le_rfl, fun A hA _ hφA ↦ False.elim (hgt.not_ge
                ((Metric.istratescuNoncompactness_mono hA Metric.isBounded_closedBall).trans'
                  hφA.le))⟩)
        linarith
      exact Or.inr ⟨⟨hε.1, hε_le_β⟩, hβ0⟩
  · refine csSup_le_csSup (clarksonCharacteristic_bddAbove E) (insert_nonempty 0 _) ?_
    rintro ε (rfl | ⟨hε, hβ0⟩)
    · exact mem_insert 0 _
    · exact Or.inr ⟨hε.1, le_antisymm
        (((minimalModulus_comparison_chain E ε).1).trans hβ0.le)
        (TauCeti.modulusOfConvexity_nonneg E ε)⟩

end Characteristics

end Papers.arxiv_2111_12407
