module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JOZEF BOBOK, JERNEJ ČINČ, PIOTR OPROCHA,
   SERGE TROUBETZKOY, "S-limit shadowing is generic for continuous Lebesgue measure-preserving
   circle maps", arXiv:2104.03999, https://arxiv.org/abs/2104.03999, DOI:
   https://doi.org/10.1017/etds.2021.112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03999.GenericSLimitShadowing

/-!
# Formalized Results Inventory for `arXiv:2104.03999`

Complete index of the formalization of Jozef Bobok, Jernej Činč, Piotr Oprocha, and Serge
Troubetzkoy, *S-Limit shadowing is generic for continuous Lebesgue measure preserving circle maps*
(`main.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Shadowing Definitions & Implications (Section 2.1, Definition 6, Remark 7)**:
  - `Dynamics.IsPseudoOrbit`, `Dynamics.IsPeriodicPseudoOrbit`,
    `Dynamics.IsAsymptoticPseudoOrbit`, `Dynamics.IsAsymptoticDeltaPseudoOrbit`.
  - `Dynamics.HasShadowingProperty`, `Dynamics.HasPeriodicShadowing`,
    `Dynamics.HasLimitShadowing`, `Dynamics.HasSLimitShadowing`.
  - `Dynamics.HasSLimitShadowing.hasShadowingProperty`,
    `Dynamics.HasSLimitShadowing.hasLimitShadowing`,
    `Papers.arxiv_2104_03999.hasShadowingProperty_of_hasSLimitShadowing`,
    `Papers.arxiv_2104_03999.hasLimitShadowing_of_hasSLimitShadowing`.
- **Lebesgue Measure-Preserving Circle Maps (Section 2.2)**:
  - Remark 8: `Papers.arxiv_2104_03999.surjective_iff_liftRep_image_Ico`.
  - Lemma 9: `Papers.arxiv_2104_03999.isClosed_circleLMP`,
    `Papers.arxiv_2104_03999.completeSpace_circleLMP`,
    `Papers.arxiv_2104_03999.isClosed_circleEuclideanLMP`,
    `Papers.arxiv_2104_03999.completeSpace_circleEuclideanLMP`.
  - Lemma 10: `Papers.arxiv_2104_03999.measurePreserving_circleMap_iff_liftRep`,
    `Papers.arxiv_2104_03999.isCircleLMPLift_iff_liftRep`.
  - Lemma 11:
    `Papers.arxiv_2104_03999.measurePreserving_liftRep_iff_slope_sum_eq_one`,
    `Papers.arxiv_2104_03999.measurePreserving_intervalMap_iff_slope_sum_eq_one`,
    `Papers.arxiv_2104_03999.measurePreserving_intervalMap_iff_deriv_sum_eq_one`.
- **Special Families & Outer Homeomorphism (Section 3.2)**:
  - Lemma 12:
    `Papers.arxiv_2104_03999.dense_inTildeF0`.
  - Lemma 13 (items `(i)–(viii)`):
    `Papers.arxiv_2104_03999.InTildeF0.measurePreserving_liftRep_hCompLift`,
    `Papers.arxiv_2104_03999.InTildeF0.liftRep_hCompLift_preimage_zero`,
    `Papers.arxiv_2104_03999.InTildeF0.isPiecewiseAffineLift_hCompLift`,
    `Papers.arxiv_2104_03999.InTildeF0.tendsto_hCompLift_one_left`,
    `Papers.arxiv_2104_03999.InTildeF0.isCircleLMPLift_hCompLift`,
    `Papers.arxiv_2104_03999.InTildeF0.nonDiffSet_hCompLift_subset`,
    `Papers.arxiv_2104_03999.InTildeF0.hCompLift_rat_of_mem_nonDiffSet`,
    `Papers.arxiv_2104_03999.InTildeF0.hCompLift_image_nonDiffSet_disjoint`,
    `Papers.arxiv_2104_03999.InTildeF0.circle_image_nonDiffSet_disjoint`,
    `Papers.arxiv_2104_03999.InTildeF0.hCompLift_rat_of_mem_qPiSet`.
  - Lemma 14: `Papers.arxiv_2104_03999.exists_inC0LMP_dist_lt`,
    `Papers.arxiv_2104_03999.dense_inC0LMP`.
  - Lemma 16 ($\lambda$-equivalence):
    `Papers.arxiv_2104_03999.lambdaEquivOn_orientAffineMap_comp`,
    `Papers.arxiv_2104_03999.lambdaEquivOn_Ico_orientAffineMap_comp`.
  - Special maps $\beta[2n+1,\bar x]$ & $\Psi[\varepsilon,a',d,e,h']$ and Lemma 17:
    `Papers.arxiv_2104_03999.measurePreserving_betaLapsMap`,
    `Papers.arxiv_2104_03999.measurePreserving_psiMap`.
- **Partitions, Two-Stage Perturbations & Tracing (Sections 3.3–3.4)**:
  - `Papers.arxiv_2104_03999.exists_beta_perturbation_of_isNicePALift`,
    `Papers.arxiv_2104_03999.exists_specialPerturbation_of_isNicePALift`.
  - Lemma 18: `Papers.arxiv_2104_03999.exists_tracing_of_isPseudoOrbit`,
    `Papers.arxiv_2104_03999.exists_tracing_of_isPseudoOrbit_chordal`.
- **Main Genericity Results & Open Question (Section 1, Sections 3.4 & 4)**:
  - **Theorem 1**:
    `Papers.arxiv_2104_03999.isGeneric_sLimitShadowing_circleLMP`,
    `Papers.arxiv_2104_03999.isGeneric_sLimitShadowing_circleEuclideanLMP`.
  - **Corollary 2**:
    `Papers.arxiv_2104_03999.isGeneric_limitShadowing_circleLMP`,
    `Papers.arxiv_2104_03999.isGeneric_periodicShadowing_circleLMP`,
    `Papers.arxiv_2104_03999.isGeneric_shadowing_circleLMP`,
    `Papers.arxiv_2104_03999.isGeneric_limitShadowing_circleEuclideanLMP`,
    `Papers.arxiv_2104_03999.isGeneric_periodicShadowing_circleEuclideanLMP`,
    `Papers.arxiv_2104_03999.isGeneric_shadowing_circleEuclideanLMP`.
  - **Theorem 3**:
    `Papers.arxiv_2104_03999.isGeneric_sLimitShadowing_circleMap`,
    `Papers.arxiv_2104_03999.isGeneric_sLimitShadowing_circleEuclideanMap`.
  - **Corollary 4**:
    `Papers.arxiv_2104_03999.isGeneric_limitShadowing_circleMap`,
    `Papers.arxiv_2104_03999.isGeneric_limitShadowing_circleEuclideanMap`.
  - **Question A**:
    `Papers.arxiv_2104_03999.IntervalLMPGenericSLimitQuestion`.

## Source correspondence

- `main.tex` (1,212 lines; full inventory above).
-/

public section

namespace Papers.arxiv_2104_03999

open Dynamics MeasureTheory Set
open scoped unitInterval

/-- Lemma 18 (chordal uniform metric $\rho$ statement): for every `τ : CircleLMP` with
`chordalUniformDist τ.1 θ < δ`, every `δ`-pseudo-orbit for `τ.1` is `ε`-shadowed by a genuine
orbit of `τ.1`. -/
theorem exists_tracing_of_isPseudoOrbit_chordal {θ : CircleMap} {τ : CircleLMP}
    {P : MarkedCirclePartition} {ε η δ : ℝ}
    (hcond : SatisfiesPerturbationConditions θ P ε η δ)
    (hτ : chordalUniformDist τ.1 θ < δ) {x : ℕ → UnitAddCircle}
    (hx : IsPseudoOrbit (τ.1 : UnitAddCircle → UnitAddCircle) δ x) :
    ∃ z : UnitAddCircle, Shadows (τ.1 : UnitAddCircle → UnitAddCircle) ε x z := by
  have h4 : 4 * dist τ.1 θ ≤ chordalUniformDist τ.1 θ := by
    simpa only [chordalUniformDist_def] using four_mul_dist_le_dist_circleConj τ.1 θ
  have hdist : dist τ.1 θ < δ := by linarith [hcond.delta_pos]
  exact exists_tracing_of_isPseudoOrbit hcond hdist hx

/-- Lemma 13 `(ii)` (set preimage form on `[0, 1)`): `(liftRep (hCompLift F))⁻¹({0}) =
(liftRep F)⁻¹({0})` inside `[0, 1)`. -/
theorem InTildeF0.liftRep_hCompLift_preimage_zero {F : ℝ → ℝ} (hF : InTildeF0 F) :
    liftRep (hCompLift F) ⁻¹' {0} ∩ Set.Ico (0 : ℝ) 1 =
      liftRep F ⁻¹' {0} ∩ Set.Ico (0 : ℝ) 1 := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    hF.liftRep_hCompLift_eq_zero_iff x]

/-- Explicit parameter non-vacuity witness for `PsiParams` (`Eq. e:5`). -/
theorem psiParams_witness : PsiParams (1 / 6) (1 / 10) (1 / 4) (13 / 20) (9 / 10) :=
  psiParams_iff.mpr (by norm_num)

/-- Concrete `IntervalLMP` inhabitant witnessing `psiLMP` (Lemma 17). -/
noncomputable def psiLMP_witness : IntervalLMP :=
  psiLMP psiParams_witness

/-- Non-vacuity witness for `MarkedCirclePartition`, `MarkedPartitionInQPi`,
`SatisfiesPerturbationConditions`, `InTildeF0`, and `InC0LMP` on a non-degenerate
measure-preserving circle map perturbing `ContinuousMap.id UnitAddCircle`. -/
theorem exists_markedCirclePartition_perturbation_witness :
    ∃ (θ : CircleMap) (Q : MarkedCirclePartition) (η δ : ℝ),
      MeasurePreserving θ volume volume ∧
      SatisfiesPerturbationConditions θ Q 1 η δ ∧
      MarkedPartitionInQPi Q := by
  obtain ⟨g, hg_in, -⟩ :=
    exists_inC0LMP_dist_lt ⟨ContinuousMap.id UnitAddCircle, MeasurePreserving.id volume⟩ one_pos
  obtain ⟨G, hG_lam0, hG_lift⟩ := inC0LMP_iff.mp hg_in
  obtain ⟨F, hF0, rfl⟩ := inTildeFLambda0_iff.mp hG_lam0
  obtain ⟨θ, _, Q, η, δ, hmp_imp, _, hcond, hQ_qPi, -⟩ :=
    exists_specialPerturbation_of_isNicePALift hG_lift hF0.isNicePALift_hCompLift one_pos one_pos
      none fun _ h ↦ by cases h
  exact ⟨θ, Q, η, δ, hmp_imp g.2, hcond, hQ_qPi⟩

end Papers.arxiv_2104_03999
