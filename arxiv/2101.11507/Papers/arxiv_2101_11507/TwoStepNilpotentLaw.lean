module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Abdollahi, Meisam Soleimani
   Malekan, "Compact groups with a set of positive Haar measure satisfying a nilpotent law",
   arXiv:2101.11507v1, https://arxiv.org/abs/2101.11507, DOI:
   https://doi.org/10.1017/S0305004121000542. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

import Papers.arxiv_2101_11507.CommutatorCalculus
public import Papers.arxiv_2101_11507.HeisenbergWitness

/-!
# Compact Groups with Positive-Measure Two-Step Nilpotent Law Locus

This module completes the formalization of Alireza Abdollahi and Meisam Soleimani Malekan,
*Compact groups with a set of positive Haar measure satisfying a nilpotent law*
(`arXiv:2101.11507v1`, `main.tex`). All results are proved under
standard Lean axioms.

Combining the twelve-translate triple-commutator cancellation theorem and two-step nilpotent
subgroup closure principle from `Papers.«arxiv-2101.11507».CommutatorCalculus`, the simultaneous
right-translate Haar overlap theorem on compact groups from
`PaperLib.MeasureTheory.Group.MultiTranslate`, and the intended-domain Heisenberg and indiscrete
witnesses from `Papers.«arxiv-2101.11507».HeisenbergWitness`, we establish:

1. **Right multi-translate Haar overlap on compact Borel groups**: if `A` is a Borel measurable
   subset of a compact Borel topological group `G` with `0 < μ A` for any Haar measure `μ` (and in
   particular for `MeasureTheory.Measure.haarProbMeasure G`), then for every `k : ℕ` there exists a
   symmetric open identity neighborhood `U = U⁻¹` in `G` such that
   `0 < Measure.haarProbMeasure G (A ∩ ⋂ i : Fin k, A * {u i})` for all `u : Fin k → G` in `U`.
2. **Canonical `G × G × G` two-step nilpotent locus and coordinate isomorphism**: the product locus
   `Papers.«arxiv-2101.11507».twoStepNilpotentLocus G =
   {p : G × G × G | [[p.1, p.2.1], p.2.2] = 1}`, its closedness and Borel measurability in Hausdorff
   topological groups, and the topological group isomorphism
   `Papers.«arxiv-2101.11507».finThreeContinuousMulEquiv G : (Fin 3 → G) ≃ₜ* G × G × G`
   identifying `TopologicalGroup.nilpotentLawLocus G 2` with
   `Papers.«arxiv-2101.11507».twoStepNilpotentLocus G` in normalized Haar probability measure.
3. **Positive resolution of the Martino–Tointon–Valiunas–Ventura nilpotent law question at
   `k = 2`**: every compact Hausdorff topological group `G` whose `2`-step nilpotent law locus has
   strictly positive Haar measure admits an open subgroup `H ≤ G` that is nilpotent of nilpotency
   class at most `2` (see
`Papers.«arxiv-2101.11507».exists_isOpen_nilpotent_class_le_two_subgroup_of_haarProbMeasure_pos`,
   `Papers.«arxiv-2101.11507».exists_isOpen_nilpotent_class_le_two_subgroup_of_haar_pos`,
   `Papers.«arxiv-2101.11507».nilpotentLawQuestionFor_two`,
   `Papers.«arxiv-2101.11507».nilpotentLawQuestion_two`),
   together with commutator-convention invariance for `⁅⁅p.1, p.2.1⁆, p.2.2⁆ = 1`.
4. **Joint intended-domain non-vacuity and Hausdorff sharpness on `G × G × G`**: joint verification
   on `Papers.«arxiv-2101.11507».TwoStepCompactWitnessGroup` (infinite, non-profinite,
   non-nilpotent, zero `1`-step Haar measure, positive `2`-step Haar measure, proper open
   non-abelian subgroup of exact nilpotency class `2`) and sharpness of `[T2Space G]` on
   `Papers.«arxiv-2101.11507».IndiscreteGL2F2`.

## Main declarations

All declarations in this module live in `namespace Papers.«arxiv-2101.11507»`:

- Right-translate normalized Haar probability overlap on compact Borel groups:
`Papers.«arxiv-2101.11507».exists_isOpen_haarProbMeasure_inter_iInter_mul_singleton_pos_of_haar_pos`
  and `Papers.«arxiv-2101.11507».exists_isOpen_haarProbMeasure_inter_iInter_mul_singleton_pos`.
- `Papers.«arxiv-2101.11507».twoStepNilpotentLocus`,
  `Papers.«arxiv-2101.11507».twoStepNilpotentLocus_def`,
  `Papers.«arxiv-2101.11507».mem_twoStepNilpotentLocus_iff`,
  `Papers.«arxiv-2101.11507».isClosed_twoStepNilpotentLocus`,
  `Papers.«arxiv-2101.11507».measurableSet_twoStepNilpotentLocus`: the `G × G × G` `2`-step
  nilpotent locus and its topological/Borel regularity.
- `Papers.«arxiv-2101.11507».finThreeContinuousMulEquiv`,
  `Papers.«arxiv-2101.11507».preimage_finThreeContinuousMulEquiv_twoStepNilpotentLocus`,
  `Papers.«arxiv-2101.11507».haarProbMeasure_nilpotentLawLocus_two_eq`: coordinate topological
  group isomorphism `(Fin 3 → G) ≃ₜ* G × G × G` and `haarProbMeasure` preservation on `2`-step
  loci.
- `Papers.«arxiv-2101.11507».exists_isOpen_nilpotent_class_le_two_subgroup_of_haarProbMeasure_pos`,
  `Papers.«arxiv-2101.11507».exists_isOpen_nilpotent_class_le_two_subgroup_of_haar_pos`,
  `Papers.«arxiv-2101.11507».nilpotentLawQuestionFor_two`,
  `Papers.«arxiv-2101.11507».nilpotentLawQuestion_two`: main `2`-step nilpotent compact group
  theorem and unconditional `k = 2` resolution of the nilpotent law question.
- `Papers.«arxiv-2101.11507».haarProbMeasure_bracket_twoStepLocus_eq` and
  `exists_isOpen_nilpotent_class_le_two_subgroup_of_bracket_haarProbMeasure_pos` (in
  `Papers.«arxiv-2101.11507»`): invariance of `haarProbMeasure` and the main theorem under
  Mathlib's commutator convention `⁅a, b⁆ = a * b * a⁻¹ * b⁻¹`.
- `Papers.«arxiv-2101.11507».twoStepCompactWitnessGroup_joint_nonvacuity` and
  `Papers.«arxiv-2101.11507».indiscreteGL2F2_twoStepNilpotentLocus_pos_and_no_open_nilpotent`:
  joint intended-domain non-vacuity and `[T2Space G]` sharpness on `G × G × G`.

## Source correspondence

- `main.tex` (`arXiv:2101.11507v1`), Section 1 (`lines 65–75`,
  Question 1.1):
  - Positive answer to Question 1.1 at `k = 2`:
    `Papers.«arxiv-2101.11507».nilpotentLawQuestionFor_two`,
    `Papers.«arxiv-2101.11507».nilpotentLawQuestion_two`.
  - Separation from `k = 1` and profinite (`TotallyDisconnectedSpace`) cases (`lines 71–75`):
    `Papers.«arxiv-2101.11507».twoStepCompactWitnessGroup_joint_nonvacuity`.
  - Sharpness of the standing Hausdorff convention (`line 65`) on `G × G × G`:
    `Papers.«arxiv-2101.11507».indiscreteGL2F2_twoStepNilpotentLocus_pos_and_no_open_nilpotent`.
- `main.tex` (`arXiv:2101.11507v1`), Section 3 (`lines 120–137`,
  Theorem 3.1):
  - Right multi-translate Haar overlap theorem on compact groups:
`Papers.«arxiv-2101.11507».exists_isOpen_haarProbMeasure_inter_iInter_mul_singleton_pos_of_haar_pos`
    and `Papers.«arxiv-2101.11507».exists_isOpen_haarProbMeasure_inter_iInter_mul_singleton_pos`.
- `main.tex` (`arXiv:2101.11507v1`), Section 3 (`lines 139–158`,
  Theorem 3.2):
  - Product `2`-step nilpotent locus `𝒩₂(G) ⊆ G × G × G` and bridge to `G³ = (Fin 3 → G)`:
    `Papers.«arxiv-2101.11507».twoStepNilpotentLocus`,
    `Papers.«arxiv-2101.11507».twoStepNilpotentLocus_def`,
    `Papers.«arxiv-2101.11507».mem_twoStepNilpotentLocus_iff`,
    `Papers.«arxiv-2101.11507».isClosed_twoStepNilpotentLocus`,
    `Papers.«arxiv-2101.11507».measurableSet_twoStepNilpotentLocus`,
    `Papers.«arxiv-2101.11507».finThreeContinuousMulEquiv`,
    `Papers.«arxiv-2101.11507».preimage_finThreeContinuousMulEquiv_twoStepNilpotentLocus`,
    `Papers.«arxiv-2101.11507».haarProbMeasure_nilpotentLawLocus_two_eq`.
  - Main open `2`-step nilpotent subgroup theorem and commutator-convention invariance:
  `Papers.«arxiv-2101.11507».exists_isOpen_nilpotent_class_le_two_subgroup_of_haarProbMeasure_pos`,
    `Papers.«arxiv-2101.11507».exists_isOpen_nilpotent_class_le_two_subgroup_of_haar_pos`,
    `Papers.«arxiv-2101.11507».haarProbMeasure_bracket_twoStepLocus_eq`, and
    `exists_isOpen_nilpotent_class_le_two_subgroup_of_bracket_haarProbMeasure_pos` (in
    `Papers.«arxiv-2101.11507»`).
-/

public section

namespace Papers.arxiv_2101_11507

open MeasureTheory TopologicalGroup
open scoped commutatorElement Pointwise Topology

/-! ### 1. Right multi-translate Haar overlap on compact Borel groups -/

section CompactRightMultiTranslate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Right multi-translate Haar overlap on compact Borel groups**: if `A` is a measurable subset
of a compact Borel topological group `G` with `0 < μ A` for a Haar measure `μ`, then for every
`k : ℕ` there exists a symmetric open neighborhood `U` of `1` (`1 ∈ U`, `IsOpen U`, `U⁻¹ = U`) such
that `0 < Measure.haarProbMeasure G (A ∩ ⋂ i : Fin k, A * {u i})` for all `u : Fin k → G` taking
values in `U`. -/
theorem exists_isOpen_haarProbMeasure_inter_iInter_mul_singleton_pos_of_haar_pos
    (μ : Measure G) [μ.IsHaarMeasure] {A : Set G} (hA : MeasurableSet A) (hApos : 0 < μ A)
    (k : ℕ) :
    ∃ U : Set G, (1 : G) ∈ U ∧ IsOpen U ∧ U⁻¹ = U ∧
      ∀ u : Fin k → G, (∀ i, u i ∈ U) →
        0 < Measure.haarProbMeasure G (A ∩ ⋂ i : Fin k, A * {u i}) :=
  exists_isOpen_symm_haar_inter_iInter_mul_singleton_pos (Measure.haarProbMeasure G)
    hA.nullMeasurableSet ((Measure.haar_pos_iff_haarProbMeasure_pos μ A).mp hApos) k

/-- **Right multi-translate normalized Haar overlap on compact Borel groups**: if `A` is a
measurable subset of `G` with `0 < Measure.haarProbMeasure G A`, then for every `k : ℕ` there
exists a symmetric open neighborhood `U` of `1` (`1 ∈ U`, `IsOpen U`, `U⁻¹ = U`) such that
`0 < Measure.haarProbMeasure G (A ∩ ⋂ i : Fin k, A * {u i})` for all `u : Fin k → G` in `U`. -/
theorem exists_isOpen_haarProbMeasure_inter_iInter_mul_singleton_pos
    {A : Set G} (hA : MeasurableSet A) (hApos : 0 < Measure.haarProbMeasure G A) (k : ℕ) :
    ∃ U : Set G, (1 : G) ∈ U ∧ IsOpen U ∧ U⁻¹ = U ∧
      ∀ u : Fin k → G, (∀ i, u i ∈ U) →
        0 < Measure.haarProbMeasure G (A ∩ ⋂ i : Fin k, A * {u i}) :=
  exists_isOpen_haarProbMeasure_inter_iInter_mul_singleton_pos_of_haar_pos
    (Measure.haarProbMeasure G) hA hApos k

end CompactRightMultiTranslate

/-! ### 2. Canonical `G × G × G` two-step nilpotent locus and coordinate isomorphism -/

section TwoStepNilpotentLocus

/-- The `2`-step nilpotent law locus in `G × G × G`, consisting of all triples `(x₁, (x₂, x₃))`
whose left-normed triple commutator `Group.invComm (Group.invComm x₁ x₂) x₃` equals `1`. -/
def twoStepNilpotentLocus (G : Type*) [Group G] : Set (G × G × G) :=
  {p : G × G × G | Group.invComm (Group.invComm p.1 p.2.1) p.2.2 = 1}

/-- Definitional equation for `Papers.«arxiv-2101.11507».twoStepNilpotentLocus`. -/
theorem twoStepNilpotentLocus_def (G : Type*) [Group G] :
    twoStepNilpotentLocus G =
      {p : G × G × G | Group.invComm (Group.invComm p.1 p.2.1) p.2.2 = 1} := by
  rfl

/-- Membership in `Papers.«arxiv-2101.11507».twoStepNilpotentLocus G` holds iff
`Group.invComm (Group.invComm p.1 p.2.1) p.2.2 = 1`. -/
@[simp, grind =]
theorem mem_twoStepNilpotentLocus_iff {G : Type*} [Group G] {p : G × G × G} :
    p ∈ twoStepNilpotentLocus G ↔ Group.invComm (Group.invComm p.1 p.2.1) p.2.2 = 1 :=
  Iff.rfl

/-- In a Hausdorff topological group `G`, `Papers.«arxiv-2101.11507».twoStepNilpotentLocus G` is
closed in `G × G × G`. -/
theorem isClosed_twoStepNilpotentLocus (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] :
    IsClosed (twoStepNilpotentLocus G) := by
  rw [twoStepNilpotentLocus_def]
  exact isClosed_singleton.preimage
    (continuous_invComm
      (continuous_invComm continuous_fst (continuous_fst.comp continuous_snd))
      (continuous_snd.comp continuous_snd))

/-- In a Hausdorff topological group `G`, `Papers.«arxiv-2101.11507».twoStepNilpotentLocus G` is
Borel measurable in `(G × G × G, borel (G × G × G))`. -/
theorem measurableSet_twoStepNilpotentLocus (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] :
    @MeasurableSet (G × G × G) (borel (G × G × G)) (twoStepNilpotentLocus G) := by
  let mP : MeasurableSpace (G × G × G) := borel (G × G × G)
  have hB : BorelSpace (G × G × G) := ⟨rfl⟩
  exact (isClosed_twoStepNilpotentLocus G).measurableSet

/-- Canonical topological group isomorphism `(Fin 3 → G) ≃ₜ* G × G × G` sending `x` to
`(x 0, (x 1, x 2))`. -/
def finThreeContinuousMulEquiv (G : Type*) [Group G] [TopologicalSpace G] :
    (Fin 3 → G) ≃ₜ* G × G × G where
  toFun (x : Fin 3 → G) := (x 0, (x 1, x 2))
  invFun (p : G × G × G) := Fin.cases p.1 (Fin.cases p.2.1 (fun _ ↦ p.2.2))
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    ext <;> rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
  continuous_invFun := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd

/-- Forward evaluation formula for `Papers.«arxiv-2101.11507».finThreeContinuousMulEquiv`. -/
@[simp, grind =]
theorem finThreeContinuousMulEquiv_apply {G : Type*} [Group G] [TopologicalSpace G]
    (x : Fin 3 → G) :
    finThreeContinuousMulEquiv G x = (x 0, (x 1, x 2)) := by
  rfl

/-- Coordinate `0` evaluation formula for
`(Papers.«arxiv-2101.11507».finThreeContinuousMulEquiv G).symm`. -/
@[simp, grind =]
theorem finThreeContinuousMulEquiv_symm_apply_zero {G : Type*} [Group G] [TopologicalSpace G]
    (p : G × G × G) :
    (finThreeContinuousMulEquiv G).symm p 0 = p.1 := by
  rfl

/-- Coordinate `1` evaluation formula for
`(Papers.«arxiv-2101.11507».finThreeContinuousMulEquiv G).symm`. -/
@[simp, grind =]
theorem finThreeContinuousMulEquiv_symm_apply_one {G : Type*} [Group G] [TopologicalSpace G]
    (p : G × G × G) :
    (finThreeContinuousMulEquiv G).symm p 1 = p.2.1 := by
  rfl

/-- Coordinate `2` evaluation formula for
`(Papers.«arxiv-2101.11507».finThreeContinuousMulEquiv G).symm`. -/
@[simp, grind =]
theorem finThreeContinuousMulEquiv_symm_apply_two {G : Type*} [Group G] [TopologicalSpace G]
    (p : G × G × G) :
    (finThreeContinuousMulEquiv G).symm p 2 = p.2.2 := by
  rfl

/-- Pulling back `Papers.«arxiv-2101.11507».twoStepNilpotentLocus G` along
`Papers.«arxiv-2101.11507».finThreeContinuousMulEquiv G` recovers
`TopologicalGroup.nilpotentLawLocus G 2`. -/
@[simp, grind =]
theorem preimage_finThreeContinuousMulEquiv_twoStepNilpotentLocus (G : Type*) [Group G]
    [TopologicalSpace G] :
    finThreeContinuousMulEquiv G ⁻¹' twoStepNilpotentLocus G = nilpotentLawLocus G 2 := by
  ext x
  rw [Set.mem_preimage, mem_twoStepNilpotentLocus_iff, finThreeContinuousMulEquiv_apply,
    mem_nilpotentLawLocus_iff, Group.leftIteratedInvComm_two]

/-- On any compact topological group `G`, the normalized Haar probability measure of
`TopologicalGroup.nilpotentLawLocus G 2` in `Fin 3 → G` equals that of
`Papers.«arxiv-2101.11507».twoStepNilpotentLocus G` in `G × G × G`. -/
theorem haarProbMeasure_nilpotentLawLocus_two_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] :
    haarProbMeasure (Fin 3 → G) (nilpotentLawLocus G 2) =
      haarProbMeasure (G × G × G) (twoStepNilpotentLocus G) := by
  rw [← preimage_finThreeContinuousMulEquiv_twoStepNilpotentLocus,
    haarProbMeasure_preimage_continuousMulEquiv]

end TwoStepNilpotentLocus

/-! ### 3. Main 2-step nilpotent compact group theorem and `k = 2` nilpotent law question -/

section MainTheorem

universe u

private lemma invComm_invComm_mul_eq_one_of_mem_mul_singleton_inv {G : Type*} [Group G]
    {x y : G × G × G}
    (h : x ∈ twoStepNilpotentLocus G * {y⁻¹}) :
    Group.invComm (Group.invComm (x.1 * y.1) (x.2.1 * y.2.1)) (x.2.2 * y.2.2) = 1 := by
  rcases h with ⟨z, hz, _, rfl, heq⟩
  have hzy : z = x * y := eq_mul_of_mul_inv_eq heq
  subst hzy
  simpa only [mem_twoStepNilpotentLocus_iff, Prod.fst_mul, Prod.snd_mul] using hz

/-- **Compact groups with positive-measure `2`-step nilpotent law locus (`haarProbMeasure` form)**:
if `G` is a compact Hausdorff topological group and
`Papers.«arxiv-2101.11507».twoStepNilpotentLocus G` has strictly positive normalized Haar
probability measure in `G × G × G`, then `G` admits an open subgroup `H ≤ G` that is nilpotent of
nilpotency class at most `2`. -/
theorem exists_isOpen_nilpotent_class_le_two_subgroup_of_haarProbMeasure_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G]
    (hpos : 0 < haarProbMeasure (G × G × G) (twoStepNilpotentLocus G)) :
    ∃ H : Subgroup G,
      IsOpen (H : Set G) ∧ Group.IsNilpotent H ∧ Group.nilpotencyClass H ≤ 2 := by
  set X : Set (G × G × G) := twoStepNilpotentLocus G
  obtain ⟨W, h1W, hWo, _, hWpos⟩ :=
    exists_isOpen_symm_haarProbMeasure_inter_iInter_mul_singleton_pos_of_isClosed
      (isClosed_twoStepNilpotentLocus G) hpos 11
  have hWnhds : W ∈ 𝓝 ((1 : G), ((1 : G), (1 : G))) := hWo.mem_nhds h1W
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hWnhds
  rcases hWnhds with ⟨V₁, hV₁, V₂₃, hV₂₃, hV₁₂₃⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hV₂₃
  rcases hV₂₃ with ⟨V₂, hV₂, V₃, hV₃, hV₂₃_sub⟩
  obtain ⟨U, h1U, hUo, hUsymm, hUV⟩ :=
    exists_isOpen_symm_nhds_one_subset (Filter.inter_mem hV₁ (Filter.inter_mem hV₂ hV₃))
  have hUV₁ : U ⊆ V₁ := hUV.trans Set.inter_subset_left
  have hUV₂ : U ⊆ V₂ := hUV.trans (Set.inter_subset_right.trans Set.inter_subset_left)
  have hUV₃ : U ⊆ V₃ := hUV.trans (Set.inter_subset_right.trans Set.inter_subset_right)
  have hUUUW : U ×ˢ (U ×ˢ U) ⊆ W :=
    (Set.prod_mono hUV₁ ((Set.prod_mono hUV₂ hUV₃).trans hV₂₃_sub)).trans hV₁₂₃
  have hUinv : ∀ {g : G}, g ∈ U → g⁻¹ ∈ U := fun {g} hg ↦ by
    rw [← hUsymm]
    exact Set.inv_mem_inv.mpr hg
  have hUtriple : ∀ g₁ ∈ U, ∀ g₂ ∈ U, ∀ g₃ ∈ U, Group.invComm (Group.invComm g₁ g₂) g₃ = 1 := by
    intro g₁ hg₁ g₂ hg₂ g₃ hg₃
    let s : Fin 11 → G × G × G
      | 0 => (g₁, (g₂, g₃))
      | 1 => (g₁, (g₂, 1))
      | 2 => (g₁, (1, g₂))
      | 3 => (g₁, (1, 1))
      | 4 => (g₁, (1, g₃))
      | 5 => (1, (1, g₁))
      | 6 => (1, (g₂, g₁))
      | 7 => (1, (g₂, 1))
      | 8 => (1, (1, g₂))
      | 9 => (1, (g₂, g₃))
      | 10 => (1, (1, g₃))
    let u : Fin 11 → G × G × G := fun i ↦ (s i)⁻¹
    have hsU : ∀ i : Fin 11, s i ∈ U ×ˢ (U ×ˢ U) := fun i ↦ by
      fin_cases i
      · exact ⟨hg₁, hg₂, hg₃⟩
      · exact ⟨hg₁, hg₂, h1U⟩
      · exact ⟨hg₁, h1U, hg₂⟩
      · exact ⟨hg₁, h1U, h1U⟩
      · exact ⟨hg₁, h1U, hg₃⟩
      · exact ⟨h1U, h1U, hg₁⟩
      · exact ⟨h1U, hg₂, hg₁⟩
      · exact ⟨h1U, hg₂, h1U⟩
      · exact ⟨h1U, h1U, hg₂⟩
      · exact ⟨h1U, hg₂, hg₃⟩
      · exact ⟨h1U, h1U, hg₃⟩
    have huW : ∀ i : Fin 11, u i ∈ W := fun i ↦ by
      rcases hsU i with ⟨ha, hb, hc⟩
      exact hUUUW ⟨hUinv ha, hUinv hb, hUinv hc⟩
    have hinter_pos := hWpos u huW
    have hne : (X ∩ ⋂ i : Fin 11, X * {u i}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, haarProbMeasure_empty] at hinter_pos
      exact lt_irrefl 0 hinter_pos
    rcases hne with ⟨x, hxX, hxInter⟩
    rw [Set.mem_iInter] at hxInter
    have hshift : ∀ i : Fin 11,
        Group.invComm (Group.invComm (x.1 * (s i).1) (x.2.1 * (s i).2.1))
          (x.2.2 * (s i).2.2) = 1 :=
      fun i ↦ invComm_invComm_mul_eq_one_of_mem_mul_singleton_inv (hxInter i)
    exact invComm_invComm_eq_one_of_twelve_translates
      (mem_twoStepNilpotentLocus_iff.mp hxX)
      (hshift 0)
      (by simpa only [s, mul_one] using hshift 1)
      (by simpa only [s, mul_one] using hshift 2)
      (by simpa only [s, mul_one] using hshift 3)
      (by simpa only [s, mul_one] using hshift 4)
      (by simpa only [s, mul_one] using hshift 5)
      (by simpa only [s, mul_one] using hshift 6)
      (by simpa only [s, mul_one] using hshift 7)
      (by simpa only [s, mul_one] using hshift 8)
      (by simpa only [s, mul_one] using hshift 9)
      (by simpa only [s, mul_one] using hshift 10)
  rcases isNilpotent_and_nilpotencyClass_le_two_closure_of_forall_invComm_eq_one hUtriple
    with ⟨hHnil, hHcl⟩
  refine ⟨Subgroup.closure U, ?_, hHnil, hHcl⟩
  exact (Subgroup.closure U).isOpen_of_mem_nhds (g := 1)
    (Filter.mem_of_superset (hUo.mem_nhds h1U) Subgroup.subset_closure)

/-- **Compact groups with positive-measure `2`-step nilpotent law locus (general Haar measure
form)**: for any Borel Haar measure `μ` on `G × G × G` over a compact Hausdorff topological group
`G`, if `0 < μ (Papers.«arxiv-2101.11507».twoStepNilpotentLocus G)`, then `G` admits an open
subgroup `H ≤ G` that is nilpotent of nilpotency class at most `2`. -/
theorem exists_isOpen_nilpotent_class_le_two_subgroup_of_haar_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [MeasurableSpace (G × G × G)] [BorelSpace (G × G × G)]
    (μ : Measure (G × G × G)) [μ.IsHaarMeasure]
    (hpos : 0 < μ (twoStepNilpotentLocus G)) :
    ∃ H : Subgroup G,
      IsOpen (H : Set G) ∧ Group.IsNilpotent H ∧ Group.nilpotencyClass H ≤ 2 :=
  exists_isOpen_nilpotent_class_le_two_subgroup_of_haarProbMeasure_pos
    ((haar_pos_iff_haarProbMeasure_pos μ _).mp hpos)

/-- **Unconditional `k = 2` theorem (`NilpotentLawQuestionFor G 2`)**: for every compact Hausdorff
topological group `G`, if `TopologicalGroup.nilpotentLawLocus G 2` has strictly positive normalized
Haar probability measure in `Fin 3 → G`, then `G` admits an open subgroup that is nilpotent of
nilpotency class at most `2`. -/
theorem nilpotentLawQuestionFor_two (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    NilpotentLawQuestionFor G 2 := by
  rw [nilpotentLawQuestionFor_iff, haarProbMeasure_nilpotentLawLocus_two_eq]
  exact exists_isOpen_nilpotent_class_le_two_subgroup_of_haarProbMeasure_pos

/-- **Unconditional global `k = 2` theorem (`NilpotentLawQuestion 2`)**: the
Martino–Tointon–Valiunas–Ventura nilpotent law question holds unconditionally at step `k = 2`
across all compact Hausdorff topological groups. -/
theorem nilpotentLawQuestion_two : NilpotentLawQuestion.{u} 2 :=
  (nilpotentLawQuestion_iff 2).mpr fun G _ _ _ _ _ ↦ nilpotentLawQuestionFor_two G

private lemma bracket_eq_one_iff_commute {G : Type*} [Group G] {a b : G} :
    ⁅a, b⁆ = 1 ↔ Commute a b := by
  rw [commutatorElement_def, Commute, SemiconjBy]
  constructor <;> intro h
  · calc
      a * b = a * b * a⁻¹ * b⁻¹ * b * a := by group
      _ = 1 * b * a := by rw [h]
      _ = b * a := by group
  · calc
      a * b * a⁻¹ * b⁻¹ = (a * b) * a⁻¹ * b⁻¹ := by group
      _ = (b * a) * a⁻¹ * b⁻¹ := by rw [h]
      _ = 1 := by group

/-- **Commutator-convention invariance of `haarProbMeasure` on the `2`-step locus**: on any compact
topological group `G`, the locus `{p : G × G × G | ⁅⁅p.1, p.2.1⁆, p.2.2⁆ = 1}` defined via
`⁅a, b⁆ = a * b * a⁻¹ * b⁻¹` is the group-inverse image of
`Papers.«arxiv-2101.11507».twoStepNilpotentLocus G` and therefore has the same normalized Haar
probability measure on `G × G × G`. -/
theorem haarProbMeasure_bracket_twoStepLocus_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] :
    haarProbMeasure (G × G × G) {p : G × G × G | ⁅⁅p.1, p.2.1⁆, p.2.2⁆ = 1} =
      haarProbMeasure (G × G × G) (twoStepNilpotentLocus G) := by
  have hset : {p : G × G × G | ⁅⁅p.1, p.2.1⁆, p.2.2⁆ = 1} = (twoStepNilpotentLocus G)⁻¹ := by
    ext ⟨x₁, x₂, x₃⟩
    have hcomm : Group.invComm x₁⁻¹ x₂⁻¹ = ⁅x₁, x₂⁆ := by
      rw [Group.invComm_def, commutatorElement_def]
      group
    simp only [Set.mem_ofPred_eq, Set.mem_inv, Prod.inv_mk, mem_twoStepNilpotentLocus_iff, hcomm,
      Group.invComm_eq_one_iff, Commute.inv_right_iff, bracket_eq_one_iff_commute]
  rw [hset, haarProbMeasure_inv]

/-- **Main `2`-step nilpotent compact group theorem under the `⁅a, b⁆ = a * b * a⁻¹ * b⁻¹`
commutator convention**: if `{p : G × G × G | ⁅⁅p.1, p.2.1⁆, p.2.2⁆ = 1}` has strictly positive
normalized Haar probability measure on `G × G × G` in a compact Hausdorff topological group `G`,
then `G` admits an open subgroup `H ≤ G` that is nilpotent of nilpotency class at most `2`. -/
theorem exists_isOpen_nilpotent_class_le_two_subgroup_of_bracket_haarProbMeasure_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G]
    (hpos : 0 < haarProbMeasure (G × G × G) {p : G × G × G | ⁅⁅p.1, p.2.1⁆, p.2.2⁆ = 1}) :
    ∃ H : Subgroup G,
      IsOpen (H : Set G) ∧ Group.IsNilpotent H ∧ Group.nilpotencyClass H ≤ 2 := by
  rw [haarProbMeasure_bracket_twoStepLocus_eq] at hpos
  exact exists_isOpen_nilpotent_class_le_two_subgroup_of_haarProbMeasure_pos hpos

end MainTheorem

/-! ### 4. Joint intended-domain non-vacuity and Hausdorff sharpness on `G × G × G` -/

section NonVacuityAndSharpness

/-- **Joint intended-domain non-vacuity for `TwoStepCompactWitnessGroup`**: the compact Hausdorff
group `Papers.«arxiv-2101.11507».TwoStepCompactWitnessGroup` simultaneously satisfies:
1. it is infinite, not totally disconnected (hence not profinite), and not nilpotent;
2. its `1`-step commuting-pair locus has normalized Haar probability measure `0` in
   `Fin 2 → TwoStepCompactWitnessGroup`;
3. its `2`-step nilpotent law locus has strictly positive normalized Haar probability measure both
   in `TwoStepCompactWitnessGroup × TwoStepCompactWitnessGroup × TwoStepCompactWitnessGroup` and in
   `Fin 3 → TwoStepCompactWitnessGroup`;
4. the `2`-step compact group theorem produces a proper (`H < ⊤`), open, nilpotent, non-commutative
   subgroup `H` of exact nilpotency class `2`. -/
theorem twoStepCompactWitnessGroup_joint_nonvacuity :
    Infinite TwoStepCompactWitnessGroup ∧
    ¬ TotallyDisconnectedSpace TwoStepCompactWitnessGroup ∧
    ¬ Group.IsNilpotent TwoStepCompactWitnessGroup ∧
    haarProbMeasure (Fin 2 → TwoStepCompactWitnessGroup)
      (nilpotentLawLocus TwoStepCompactWitnessGroup 1) = 0 ∧
    0 < haarProbMeasure
      (TwoStepCompactWitnessGroup × TwoStepCompactWitnessGroup × TwoStepCompactWitnessGroup)
      (twoStepNilpotentLocus TwoStepCompactWitnessGroup) ∧
    0 < haarProbMeasure (Fin 3 → TwoStepCompactWitnessGroup)
      (nilpotentLawLocus TwoStepCompactWitnessGroup 2) ∧
    ∃ H : Subgroup TwoStepCompactWitnessGroup,
      H < ⊤ ∧ IsOpen (H : Set TwoStepCompactWitnessGroup) ∧ Group.IsNilpotent H ∧
        ¬ IsMulCommutative H ∧ Group.nilpotencyClass H = 2 := by
  have hpos_fin :
      0 < haarProbMeasure (Fin 3 → TwoStepCompactWitnessGroup)
        (nilpotentLawLocus TwoStepCompactWitnessGroup 2) :=
    haarProbMeasure_nilpotentLawLocus_two_twoStepCompactWitnessGroup_pos
  have hpos_prod :
      0 < haarProbMeasure
        (TwoStepCompactWitnessGroup × TwoStepCompactWitnessGroup × TwoStepCompactWitnessGroup)
        (twoStepNilpotentLocus TwoStepCompactWitnessGroup) := by
    rwa [← haarProbMeasure_nilpotentLawLocus_two_eq]
  obtain ⟨H, hHo, hHnil, hHcl_le⟩ :=
    exists_isOpen_nilpotent_class_le_two_subgroup_of_haarProbMeasure_pos hpos_prod
  have hHproper : H < ⊤ :=
    lt_top_iff_ne_top.mpr fun htop ↦
      not_isNilpotent_twoStepCompactWitnessGroup (Group.isNilpotent_top.mp (htop ▸ hHnil))
  have hHnotComm : ¬ IsMulCommutative H :=
    not_isMulCommutative_of_isOpen_subgroup_twoStepCompactWitnessGroup H hHo
  have hHnotLe1 : ¬ Group.nilpotencyClass H ≤ 1 := fun hle1 ↦
    hHnotComm (@Group.IsNilpotent.nilpotencyClass_le_one_iff H _ hHnil |>.mp hle1)
  refine ⟨inferInstance, not_totallyDisconnectedSpace_twoStepCompactWitnessGroup,
    not_isNilpotent_twoStepCompactWitnessGroup,
    haarProbMeasure_nilpotentLawLocus_one_twoStepCompactWitnessGroup_eq_zero,
    hpos_prod, hpos_fin, H, hHproper, hHo, hHnil, hHnotComm, ?_⟩
  omega

/-- **Sharpness of `[T2Space G]` for the `G × G × G` `2`-step nilpotent compact group theorem**:
the compact topological group `Papers.«arxiv-2101.11507».IndiscreteGL2F2` fails `[T2Space]`, has
strictly positive normalized Haar probability measure on
`Papers.«arxiv-2101.11507».twoStepNilpotentLocus IndiscreteGL2F2` inside
`IndiscreteGL2F2 × IndiscreteGL2F2 × IndiscreteGL2F2`, yet admits no open nilpotent subgroup. -/
theorem indiscreteGL2F2_twoStepNilpotentLocus_pos_and_no_open_nilpotent :
    ¬ T2Space IndiscreteGL2F2 ∧
    0 < haarProbMeasure (IndiscreteGL2F2 × IndiscreteGL2F2 × IndiscreteGL2F2)
      (twoStepNilpotentLocus IndiscreteGL2F2) ∧
    ¬ ∃ H : Subgroup IndiscreteGL2F2,
      IsOpen (H : Set IndiscreteGL2F2) ∧ Group.IsNilpotent H := by
  refine ⟨not_t2Space_indiscreteGL2F2, ?_,
    not_exists_isOpen_isNilpotent_subgroup_indiscreteGL2F2⟩
  rw [← haarProbMeasure_nilpotentLawLocus_two_eq]
  exact haarProbMeasure_nilpotentLawLocus_two_indiscreteGL2F2_pos

end NonVacuityAndSharpness

end Papers.arxiv_2101_11507
