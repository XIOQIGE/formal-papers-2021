module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02686.ToricWallEquations

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue

/-!
# Semi-Chambers, Wall-Crossing, and Theorem A

Formalization under standard Lean axioms of Section 5.3.2 (`The main results`, Lemma 5.15
through Theorem 5.23) together with Theorem A (`\label{thmA}`, §1.1) of Chi-yu Cheng,
*Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`).

## Main declarations

- **Proper segment intersection & ample cone convexity**:
  `convex_ampleCone`, `segment_subset_ampleCone`, `IntersectsProperly`, `intersectsProperly_def`,
  `intersectsProperly_iff`, `intersectsProperly_comm`, `IntersectsProperly.symm`,
  `IntersectsProperly.of_mem_segment`.
- **Local constancy on semi-chambers (§5.3.2, Lemmas 5.15–5.16, Prop. 5.17, Thm. 5.18)**:
  `lemma_local_constant_WPS`, `semiChamberCandidateEquiv`, `local_constant_WPS`,
  `last_before_AffineVIIT`, `toric_vsit_decomposition_ample_cone`.
- **Segment constancy & wall-crossing (§5.3.2, Lemmas 5.19–5.20, Thms. 5.21–5.22)**:
  `local_constant_for_a_segment`, `decision_making_involves_type_one_walls`,
  `type_one_wall_captures_type_one_variation`, `type_two_variation_crosses_type_two_walls`.
- **Main summary theorems (§5.3.2 Thm. 5.23 & §1.1 Thm. A)**:
  `theorem_5_23`, `theorem_A_ample`, `theorem_A`.

## Source correspondence

`main.tex` (`arXiv:2102.02686v1`):
- §5.3.2 (lines 1157–1333): Lemma 5.15 (`\label{lemma_local_constant_WPS}`), Lemma 5.16
  (`\label{local_constant_WPS}`), Proposition 5.17 (`\label{last_before_AffineVIIT}`),
  Theorem 5.18 (`\label{Toric_VSIT_decomposition_ample_cone}`), Lemma 5.19
  (`\label{local_constant_for_a_segment}`), Lemma 5.20
  (`\label{decision_making_involves_type_one_walls}`), Theorem 5.21
  (`\label{type_one_wall_captures_type_one_variation}`), Theorem 5.22
  (`\label{type_two_variation_crosses_type_two_walls}`), and Theorem 5.23.
- §1.1 (lines 143–156): Theorem A (`\label{thmA}`). Non-convexity of a semi-chamber is formalized
  separately on the threefold blowup example in §7.2 (`ThreefoldBlowupNonconvex.lean`).

## Formalization notes

None on the theorem statements (proofs of Lemma 5.15(3) and Lemma 5.19(1) require nonpositive
inequalities $\nu_\rho(D) \le 0$ and the boundary case $\ker \nu_\rho \cap \mathrm{Amp} =
\mathrm{Amp}$, since $\sigma_S$ is defined by $\ge 0$ and $\nu_\rho \equiv 0$ whenever
$\rho \in Z$).
-/

public section

namespace Papers.arxiv_2102_02686

open Set Filter Topology TauCeti TauCeti.Toric
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Ample Cone Convexity, Proper Segment Intersection, and IVT Helpers -/

section ProperSegmentIntersection

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- `ampleCone Φ` is convex as the interior of the convex cone `nefCone Φ`. -/
theorem convex_ampleCone (Φ : Fan i) : Convex ℝ (ampleCone Φ) := by
  let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ)
  let _ := ModuleTopology.continuousSMul ℝ (PicardReal Φ)
  rw [ampleCone_def]; exact (nefCone Φ).convex.interior

/-- Every closed segment joining two `ℝ`-ample classes remains inside `ampleCone Φ`. -/
theorem segment_subset_ampleCone {Φ : Fan i} {D D' : PicardReal Φ} (hD : D ∈ ampleCone Φ)
    (hD' : D' ∈ ampleCone Φ) : segment ℝ D D' ⊆ ampleCone Φ :=
  (convex_ampleCone Φ).segment_subset hD hD'

/-- A wall (or subset) `H ⊆ PicardReal Φ` *intersects the segment `segment ℝ D D'` properly*
when `H` meets `segment ℝ D D'` yet does not contain the entire segment. -/
def IntersectsProperly (Φ : Fan i) (H : Set (PicardReal Φ)) (D D' : PicardReal Φ) : Prop :=
  (H ∩ segment ℝ D D').Nonempty ∧ ¬ segment ℝ D D' ⊆ H
theorem intersectsProperly_def (Φ : Fan i) (H : Set (PicardReal Φ)) (D D' : PicardReal Φ) :
    IntersectsProperly Φ H D D' = ((H ∩ segment ℝ D D').Nonempty ∧ ¬ segment ℝ D D' ⊆ H) := by
  delta IntersectsProperly; rfl
@[simp, grind =]
theorem intersectsProperly_iff {Φ : Fan i} {H : Set (PicardReal Φ)} {D D' : PicardReal Φ} :
    IntersectsProperly Φ H D D' ↔ (H ∩ segment ℝ D D').Nonempty ∧ ¬ segment ℝ D D' ⊆ H := by
  delta IntersectsProperly; rfl
theorem intersectsProperly_comm (Φ : Fan i) (H : Set (PicardReal Φ)) (D D' : PicardReal Φ) :
    IntersectsProperly Φ H D D' ↔ IntersectsProperly Φ H D' D := by
  rw [intersectsProperly_iff, intersectsProperly_iff, segment_symm]
theorem IntersectsProperly.symm {Φ : Fan i} {H : Set (PicardReal Φ)} {D D' : PicardReal Φ}
    (h : IntersectsProperly Φ H D D') : IntersectsProperly Φ H D' D :=
  (intersectsProperly_comm Φ H D D').mp h
theorem IntersectsProperly.of_mem_segment {Φ : Fan i} {H : Set (PicardReal Φ)}
    {D D' D₁ D₂ : PicardReal Φ} (h₁ : D₁ ∈ segment ℝ D D') (h₂ : D₂ ∈ segment ℝ D D')
    (h : IntersectsProperly Φ H D₁ D₂) : IntersectsProperly Φ H D D' := by
  have hsub := (convex_segment D D').segment_subset h₁ h₂
  rw [intersectsProperly_iff] at h ⊢
  exact ⟨h.1.mono (Set.inter_subset_inter_right H hsub), fun hDH ↦ h.2 (hsub.trans hDH)⟩
theorem IntersectsProperly.of_mem_segment_right {Φ : Fan i} {H : Set (PicardReal Φ)}
    {D D' D'' : PicardReal Φ} (hD'' : D'' ∈ segment ℝ D D')
    (h : IntersectsProperly Φ H D D'') : IntersectsProperly Φ H D D' :=
  h.of_mem_segment (left_mem_segment ℝ D D') hD''
theorem IntersectsProperly.of_mem_segment_left {Φ : Fan i} {H : Set (PicardReal Φ)}
    {D D' D'' : PicardReal Φ} (hD'' : D'' ∈ segment ℝ D D')
    (h : IntersectsProperly Φ H D'' D') : IntersectsProperly Φ H D D' :=
  h.of_mem_segment hD'' (right_mem_segment ℝ D D')
private theorem continuous_segment_param (Φ : Fan i) (D D' : PicardReal Φ) :
    Continuous fun t : ℝ ↦ (1 - t) • D + t • D' := by
  let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ)
  let _ := ModuleTopology.continuousSMul ℝ (PicardReal Φ); fun_prop
private theorem segment_param_mem_segment {Φ : Fan i} {D D' : PicardReal Φ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) • D + t • D' ∈ segment ℝ D D' :=
  ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, rfl⟩
private theorem exists_zero_on_segment_of_neg_of_nonneg {Φ : Fan i} {f : PicardReal Φ → ℝ}
    (hf : Continuous f) {D D' : PicardReal Φ} (hD : f D < 0) (hD' : 0 ≤ f D') :
    ∃ D₀ ∈ segment ℝ D D', f D₀ = 0 :=
  let γ : ℝ → PicardReal Φ := fun t ↦ (1 - t) • D + t • D'
  let ⟨t, ht, ht0⟩ := intermediate_value_Icc zero_le_one
    (hf.comp (continuous_segment_param Φ D D')).continuousOn
    ⟨by simpa [γ] using hD.le, by simpa [γ] using hD'⟩
  ⟨γ t, segment_param_mem_segment ht, ht0⟩
private theorem exists_zero_on_segment_of_pos_of_nonpos {Φ : Fan i} {f : PicardReal Φ → ℝ}
    (hf : Continuous f) {D D' : PicardReal Φ} (hD : 0 < f D) (hD' : f D' ≤ 0) :
    ∃ D₀ ∈ segment ℝ D D', f D₀ = 0 :=
  let ⟨D₀, hD₀, hf0⟩ :=
    exists_zero_on_segment_of_neg_of_nonneg hf.neg (neg_lt_zero.mpr hD) (neg_nonneg.mpr hD')
  ⟨D₀, hD₀, neg_eq_zero.mp hf0⟩
private theorem exists_zero_on_segment_of_nonpos_of_pos {Φ : Fan i} {f : PicardReal Φ → ℝ}
    (hf : Continuous f) {D D' : PicardReal Φ} (hD : f D ≤ 0) (hD' : 0 < f D') :
    ∃ D₀ ∈ segment ℝ D D', f D₀ = 0 :=
  let ⟨D₀, hD₀, hf0⟩ := exists_zero_on_segment_of_pos_of_nonpos hf hD' hD
  ⟨D₀, segment_symm ℝ D D' ▸ hD₀, hf0⟩
private theorem rAmpleStateWorstCochar_norm_le {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) {S : Finset Φ.Ray}
    (hS : S ∈ unstableStateFinset Φ) {v' : OneParamEuclidean Φ}
    (hv' : v' ∈ toricCandidateFinset Φ D S) :
    ‖v'‖ ≤ ‖rAmpleStateWorstCochar Φ hproj D hD hS‖ := by
  have hxS := stateIndicator_mem_coxIrrelevantLocus_iff.mpr hS
  rw [← rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD hxS hS (pointState_stateIndicator S)]
  exact (kempf_ext_to_R_ample hproj hD hxS).2.2.2.2.1 v'
    (by rwa [toricPointCandidateFinset_def, pointState_stateIndicator])
private theorem rAmpleStateWorstCochar_norm_lt {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) {S : Finset Φ.Ray}
    (hS : S ∈ unstableStateFinset Φ) {v' : OneParamEuclidean Φ}
    (hv' : v' ∈ toricCandidateFinset Φ D S)
    (hne : v' ≠ rAmpleStateWorstCochar Φ hproj D hD hS) :
    ‖v'‖ < ‖rAmpleStateWorstCochar Φ hproj D hD hS‖ := by
  have hxS := stateIndicator_mem_coxIrrelevantLocus_iff.mpr hS
  rw [← rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD hxS hS (pointState_stateIndicator S)]
    at hne ⊢
  exact (kempf_ext_to_R_ample hproj hD hxS).2.2.2.2.2.1 v'
    (by rwa [toricPointCandidateFinset_def, pointState_stateIndicator]) hne
private theorem eq_rAmpleStateWorstCochar_of_forall_norm_le {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {D : PicardReal Φ} (hD : D ∈ ampleCone Φ)
    {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ) {v : OneParamEuclidean Φ}
    (hv : v ∈ toricCandidateFinset Φ D S) (hmax : ∀ v' ∈ toricCandidateFinset Φ D S, ‖v'‖ ≤ ‖v‖) :
    v = rAmpleStateWorstCochar Φ hproj D hD hS := by_contra fun hne ↦
  (lt_of_le_of_lt (hmax _ (rAmpleStateWorstCochar_mem_toricCandidateFinset hproj hD hS))
    (rAmpleStateWorstCochar_norm_lt hproj hD hS hv hne)).false
private theorem eq_rAmpleStateWorstCochar_of_norm_eq {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {D : PicardReal Φ} (hD : D ∈ ampleCone Φ)
    {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ) {v : OneParamEuclidean Φ}
    (hv : v ∈ toricCandidateFinset Φ D S) (heq : ‖v‖ = ‖rAmpleStateWorstCochar Φ hproj D hD hS‖) :
    v = rAmpleStateWorstCochar Φ hproj D hD hS :=
  by_contra fun hne ↦ (rAmpleStateWorstCochar_norm_lt hproj hD hS hv hne).ne heq
private theorem neg_orthProj_mem_toricCandidateFinset_iff_forall_le {Φ : Fan i}
    (D : PicardReal Φ) {S Z : Finset Φ.Ray} (hZS : Z ⊆ S) :
    -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) ∈ toricCandidateFinset Φ D S ↔
      ∀ ρ ∈ S, wallTypeOneFunctional Φ Z ρ D ≤ 0 := by
  rw [mem_toricCandidateFinset_iff]
  refine ⟨fun ⟨_, _, _, hcone⟩ ρ hρ ↦ ?_, fun h ↦ ⟨Z, hZS, rfl, mem_toricStateCone_iff.mpr
    fun ρ hρ ↦ ?_⟩⟩
  · have hle := (mem_toricStateCone_iff.mp hcone) ρ hρ
    rw [wallTypeOneFunctional_apply]; exact neg_nonneg.mp hle
  · have := h ρ hρ; rw [wallTypeOneFunctional_apply] at this; exact neg_nonneg.mpr this

end ProperSegmentIntersection

/-! ### 2. Local Constancy on Semi-Chambers (Lemmas 5.15–5.16, Prop. 5.17, Thm. 5.18) -/

section SemiChamberConstancy

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- **Lemma 5.15(1)**: if `D_a` lies in a semi-chamber `S₀` and two projections
`Proj_{W_Z} χ_{D_a}^*` and `Proj_{W_{Z'}} χ_{D_a}^*` coincide at `D_a` for
`Z, Z' ∈ unstableStateFinset Φ`, then they coincide at every `D ∈ ampleCone Φ`. -/
theorem orthProj_eq_forall_ampleCone_of_mem_semiChamber {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {S₀ : Set (PicardReal Φ)} (hS₀ : IsSemiChamber Φ S₀)
    {D_a : PicardReal Φ} (ha : D_a ∈ S₀) {Z Z' : Finset Φ.Ray}
    (hZ : Z ∈ unstableStateFinset Φ) (hZ' : Z' ∈ unstableStateFinset Φ)
    (heq : orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_a) =
      orthProj (toricStateSubspace Φ Z') (picardRieszDual Φ D_a))
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) :
    orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) =
      orthProj (toricStateSubspace Φ Z') (picardRieszDual Φ D) := by
  have ha_mem := mem_toricProjEqualLocus_iff.mpr ⟨hS₀.subset_ampleCone ha, heq⟩
  rcases (walls_contain_all_critical_points hproj hZ hZ').1 ⟨D_a, ha_mem⟩ with
    hamp | ⟨ℱ, ⟨H, hHℱ⟩, hH_w, hH_eq⟩
  · exact (mem_toricProjEqualLocus_iff.mp (hamp.symm ▸ hD)).2
  · exact False.elim <| Set.disjoint_left.mp
      (hS₀.disjoint_isWall ((isWall_def Φ H).mpr (Or.inl (hH_w H hHℱ)))) ha
      (Set.mem_iInter₂.mp (hH_eq ▸ ha_mem) H hHℱ)

/-- **Lemma 5.15(1)** equivalence between two divisors in the same semi-chamber. -/
theorem orthProj_eq_iff_of_mem_semiChamber {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {S₀ : Set (PicardReal Φ)} (hS₀ : IsSemiChamber Φ S₀) {D_a D_b : PicardReal Φ}
    (ha : D_a ∈ S₀) (hb : D_b ∈ S₀) {Z Z' : Finset Φ.Ray}
    (hZ : Z ∈ unstableStateFinset Φ) (hZ' : Z' ∈ unstableStateFinset Φ) :
    orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_a) =
        orthProj (toricStateSubspace Φ Z') (picardRieszDual Φ D_a) ↔
      orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_b) =
        orthProj (toricStateSubspace Φ Z') (picardRieszDual Φ D_b) :=
  ⟨fun h ↦ orthProj_eq_forall_ampleCone_of_mem_semiChamber hproj hS₀ ha hZ hZ' h
      (hS₀.subset_ampleCone hb),
    fun h ↦ orthProj_eq_forall_ampleCone_of_mem_semiChamber hproj hS₀ hb hZ hZ' h
      (hS₀.subset_ampleCone ha)⟩
private theorem norm_orthProj_lt_imp_of_mem_semiChamber {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {S₀ : Set (PicardReal Φ)} (hS₀ : IsSemiChamber Φ S₀)
    {D_a D_b : PicardReal Φ} (ha : D_a ∈ S₀) (hb : D_b ∈ S₀) {Z Z' : Finset Φ.Ray}
    (hZ : Z ∈ unstableStateFinset Φ) (hZ' : Z' ∈ unstableStateFinset Φ)
    (hlt : ‖orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_a)‖ <
      ‖orthProj (toricStateSubspace Φ Z') (picardRieszDual Φ D_a)‖) :
    ‖orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_b)‖ <
      ‖orthProj (toricStateSubspace Φ Z') (picardRieszDual Φ D_b)‖ := by
  have ha_amp := hS₀.subset_ampleCone ha; have hb_amp := hS₀.subset_ampleCone hb
  by_cases hcomp : toricStateSubspace Φ Z ≤ toricStateSubspace Φ Z' ∨
      toricStateSubspace Φ Z' ≤ toricStateSubspace Φ Z
  · have hle_sub : toricStateSubspace Φ Z ≤ toricStateSubspace Φ Z' := hcomp.elim id fun hZ'Z ↦ by
      have := (orthProj_of_le hZ'Z (picardRieszDual Φ D_a)).symm ▸
        norm_orthProj_le (toricStateSubspace Φ Z') (orthProj (toricStateSubspace Φ Z)
          (picardRieszDual Φ D_a))
      linarith
    have hle_b : ‖orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_b)‖ ≤
        ‖orthProj (toricStateSubspace Φ Z') (picardRieszDual Φ D_b)‖ := by
      rw [← orthProj_of_le hle_sub (picardRieszDual Φ D_b)]; exact norm_orthProj_le _ _
    refine lt_of_le_of_ne hle_b fun heq_norm ↦ ?_
    have hb_mem := mem_toricProjNormEqualLocus_iff.mpr ⟨hb_amp, heq_norm⟩
    rw [toricProjNormEqualLocus_eq_toricProjEqualLocus_of_le Φ (.inl hle_sub)] at hb_mem
    exact hlt.ne (congrArg norm ((orthProj_eq_iff_of_mem_semiChamber hproj hS₀ ha hb hZ hZ').mpr
      (mem_toricProjEqualLocus_iff.mp hb_mem).2))
  · push Not at hcomp
    have hQ_neg_a : wallQuadraticForm Φ Z Z' D_a < 0 := by
      rw [wallQuadraticForm_apply]
      nlinarith [norm_nonneg (orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_a)),
        norm_nonneg (orthProj (toricStateSubspace Φ Z') (picardRieszDual Φ D_a))]
    have hQ_neg_b : wallQuadraticForm Φ Z Z' D_b < 0 := by
      by_cases hne : (toricProjNormEqualLocus Φ Z Z').Nonempty
      · have hss : toricProjNormEqualLocus Φ Z Z' ⊂ ampleCone Φ :=
          ssubset_iff_subset_ne.mpr ⟨toricProjNormEqualLocus_subset_ampleCone Φ Z Z',
            fun hEq ↦ hlt.ne (mem_toricProjNormEqualLocus_iff.mp (hEq.symm ▸ ha_amp)).2⟩
        rcases hS₀.same_sign_typeTwo
            (isTypeTwoWallPair_iff.mpr ⟨hZ, hZ', hcomp.1, hcomp.2, hne, hss⟩) ha hb with
          ⟨hp, _⟩ | ⟨_, hn⟩
        · exact False.elim (hQ_neg_a.not_gt hp)
        · exact hn
      · by_contra! hge
        obtain ⟨D₀, hD₀_seg, hD₀_zero⟩ := exists_zero_on_segment_of_neg_of_nonneg
          (continuous_wallQuadraticForm Φ Z Z') hQ_neg_a hge
        exact hne ⟨D₀, (Set.ext_iff.mp
          (toricProjNormEqualLocus_eq_zeroLocus_inter_ampleCone Φ Z Z') D₀).mpr
          ⟨hD₀_zero, segment_subset_ampleCone ha_amp hb_amp hD₀_seg⟩⟩
    rw [wallQuadraticForm_apply] at hQ_neg_b
    nlinarith [norm_nonneg (orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_b)),
      norm_nonneg (orthProj (toricStateSubspace Φ Z') (picardRieszDual Φ D_b))]

/-- **Lemma 5.15(2)**: strict norm ordering among projections on `unstableStateFinset Φ` is
constant within a semi-chamber. -/
theorem norm_orthProj_lt_iff_of_mem_semiChamber {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {S₀ : Set (PicardReal Φ)} (hS₀ : IsSemiChamber Φ S₀) {D_a D_b : PicardReal Φ}
    (ha : D_a ∈ S₀) (hb : D_b ∈ S₀) {Z Z' : Finset Φ.Ray}
    (hZ : Z ∈ unstableStateFinset Φ) (hZ' : Z' ∈ unstableStateFinset Φ) :
    ‖orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_a)‖ <
        ‖orthProj (toricStateSubspace Φ Z') (picardRieszDual Φ D_a)‖ ↔
      ‖orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_b)‖ <
        ‖orthProj (toricStateSubspace Φ Z') (picardRieszDual Φ D_b)‖ :=
  ⟨norm_orthProj_lt_imp_of_mem_semiChamber hproj hS₀ ha hb hZ hZ',
    norm_orthProj_lt_imp_of_mem_semiChamber hproj hS₀ hb ha hZ hZ'⟩
private theorem wallTypeOneFunctional_nonpos_iff_of_mem_semiChamber {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {S₀ : Set (PicardReal Φ)} (hS₀ : IsSemiChamber Φ S₀)
    {D_a D_b : PicardReal Φ} (ha : D_a ∈ S₀) (hb : D_b ∈ S₀) {Z : Finset Φ.Ray}
    (hZ : Z ∈ unstableStateFinset Φ) {ρ : Φ.Ray}
    (hρ : ({ρ} : Finset Φ.Ray) ∈ unstableStateFinset Φ) :
    wallTypeOneFunctional Φ Z ρ D_a ≤ 0 ↔ wallTypeOneFunctional Φ Z ρ D_b ≤ 0 := by
  have ha_amp := hS₀.subset_ampleCone ha; have hb_amp := hS₀.subset_ampleCone hb
  let H := toricProjEqualLocus Φ Z (insert ρ Z)
  by_cases hamp : H = ampleCone Φ
  · have h0 {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) : wallTypeOneFunctional Φ Z ρ D = 0 := by
      have hDH : D ∈ H := hamp.symm ▸ hD; dsimp only [H] at hDH
      rw [toricProjEqualLocus_insert_eq_ker_inter_ampleCone] at hDH; exact hDH.1
    simp [h0 ha_amp, h0 hb_amp]
  · by_cases hne : H.Nonempty
    · have hrem := (remark_on_walls hproj).1 hZ hρ hne hamp
      have hss : H ⊂ ampleCone Φ :=
        ssubset_iff_subset_ne.mpr ⟨toricProjEqualLocus_subset_ampleCone Φ Z (insert ρ Z), hamp⟩
      rcases hS₀.same_sign_typeOne
          (isTypeOneWallPair_iff.mpr ⟨hZ, hρ, hrem.1, hne, hss⟩) ha hb with
        ⟨ha_pos, hb_pos⟩ | ⟨ha_neg, hb_neg⟩
      · exact ⟨fun h ↦ False.elim (h.not_gt ha_pos), fun h ↦ False.elim (h.not_gt hb_pos)⟩
      · exact ⟨fun _ ↦ hb_neg.le, fun _ ↦ ha_neg.le⟩
    · have h_aux {D₁ D₂ : PicardReal Φ} (h₁ : D₁ ∈ ampleCone Φ) (h₂ : D₂ ∈ ampleCone Φ)
          (hle : wallTypeOneFunctional Φ Z ρ D₁ ≤ 0) : wallTypeOneFunctional Φ Z ρ D₂ ≤ 0 := by
        by_contra! hgt
        obtain ⟨D₀, hD₀_seg, hD₀_zero⟩ := exists_zero_on_segment_of_nonpos_of_pos
          (continuous_wallTypeOneFunctional Φ Z ρ) hle hgt
        exact hne ⟨D₀, (Set.ext_iff.mp
          (toricProjEqualLocus_insert_eq_ker_inter_ampleCone Φ Z ρ) D₀).mpr
          ⟨hD₀_zero, segment_subset_ampleCone h₁ h₂ hD₀_seg⟩⟩
      exact ⟨h_aux ha_amp hb_amp, h_aux hb_amp ha_amp⟩

/-- **Lemma 5.15(3)**: membership `-Proj_{W_Z} χ_D^* ∈ Λ^D_S` is constant across a
semi-chamber. -/
theorem neg_orthProj_mem_toricCandidateFinset_iff_of_mem_semiChamber {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {S₀ : Set (PicardReal Φ)} (hS₀ : IsSemiChamber Φ S₀)
    {D_a D_b : PicardReal Φ} (ha : D_a ∈ S₀) (hb : D_b ∈ S₀) {S Z : Finset Φ.Ray}
    (hS : S ∈ unstableStateFinset Φ) (hZS : Z ⊆ S) :
    -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_a) ∈
        toricCandidateFinset Φ D_a S ↔
      -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_b) ∈
        toricCandidateFinset Φ D_b S := by
  have hZ := unstableStateFinset_mono hZS hS
  rw [neg_orthProj_mem_toricCandidateFinset_iff_forall_le D_a hZS,
    neg_orthProj_mem_toricCandidateFinset_iff_forall_le D_b hZS]
  exact forall₂_congr fun ρ hρ ↦ wallTypeOneFunctional_nonpos_iff_of_mem_semiChamber hproj hS₀
    ha hb hZ (unstableStateFinset_mono (Finset.singleton_subset_iff.mpr hρ) hS)

/-- **Lemma 5.15 (`\label{lemma_local_constant_WPS}`)**: local constancy of projection
equalities, norm inequalities, and candidate memberships inside any semi-chamber. -/
theorem lemma_local_constant_WPS {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {S₀ : Set (PicardReal Φ)} (hS₀ : IsSemiChamber Φ S₀) {D_a D_b : PicardReal Φ}
    (ha : D_a ∈ S₀) (hb : D_b ∈ S₀) :
    (∀ Z ∈ unstableStateFinset Φ, ∀ Z' ∈ unstableStateFinset Φ,
      (orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_a) =
        orthProj (toricStateSubspace Φ Z') (picardRieszDual Φ D_a) →
        ∀ D ∈ ampleCone Φ, orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) =
          orthProj (toricStateSubspace Φ Z') (picardRieszDual Φ D)) ∧
      (orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_a) =
          orthProj (toricStateSubspace Φ Z') (picardRieszDual Φ D_a) ↔
        orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_b) =
          orthProj (toricStateSubspace Φ Z') (picardRieszDual Φ D_b))) ∧
    (∀ Z ∈ unstableStateFinset Φ, ∀ Z' ∈ unstableStateFinset Φ,
      ‖orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_a)‖ <
          ‖orthProj (toricStateSubspace Φ Z') (picardRieszDual Φ D_a)‖ ↔
        ‖orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_b)‖ <
          ‖orthProj (toricStateSubspace Φ Z') (picardRieszDual Φ D_b)‖) ∧
    (∀ S ∈ unstableStateFinset Φ, ∀ Z ⊆ S,
      -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_a) ∈
          toricCandidateFinset Φ D_a S ↔
        -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_b) ∈
          toricCandidateFinset Φ D_b S) :=
  ⟨fun _ hZ _ hZ' ↦ ⟨fun heq _ hD ↦
      orthProj_eq_forall_ampleCone_of_mem_semiChamber hproj hS₀ ha hZ hZ' heq hD,
      orthProj_eq_iff_of_mem_semiChamber hproj hS₀ ha hb hZ hZ'⟩,
    fun _ hZ _ hZ' ↦ norm_orthProj_lt_iff_of_mem_semiChamber hproj hS₀ ha hb hZ hZ',
    fun _ hS _ hZS ↦
      neg_orthProj_mem_toricCandidateFinset_iff_of_mem_semiChamber hproj hS₀ ha hb hS hZS⟩
private theorem exists_toricCandidate_union_rep {Φ : Fan i} {D : PicardReal Φ}
    {v : OneParamEuclidean Φ} (hv : v ∈ ⋃ S ∈ unstableStateFinset Φ,
      (toricCandidateFinset Φ D S : Set (OneParamEuclidean Φ))) :
    ∃ S ∈ unstableStateFinset Φ, ∃ Z ⊆ S,
      -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) = v ∧
      -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) ∈ toricCandidateFinset Φ D S := by
  obtain ⟨S, hS, hvS⟩ := Set.mem_iUnion₂.mp hv
  obtain ⟨Z, hZS, hZ_eq, hcone⟩ := mem_toricCandidateFinset_iff.mp (Finset.mem_coe.mp hvS)
  exact ⟨S, hS, Z, hZS, hZ_eq, mem_toricCandidateFinset_iff.mpr ⟨Z, hZS, rfl, hZ_eq ▸ hcone⟩⟩

private noncomputable def semiChamberCandidateFwd {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {S₀ : Set (PicardReal Φ)} (hS₀ : IsSemiChamber Φ S₀) {D₁ D₂ : PicardReal Φ}
    (h₁ : D₁ ∈ S₀) (h₂ : D₂ ∈ S₀)
    (v : ↥(⋃ S ∈ unstableStateFinset Φ,
      (toricCandidateFinset Φ D₁ S : Set (OneParamEuclidean Φ)))) :
    ↥(⋃ S ∈ unstableStateFinset Φ,
      (toricCandidateFinset Φ D₂ S : Set (OneParamEuclidean Φ))) :=
  let hS := exists_toricCandidate_union_rep v.2
  let hZ := hS.choose_spec.2
  ⟨-orthProj (toricStateSubspace Φ hZ.choose) (picardRieszDual Φ D₂),
    Set.mem_iUnion₂.mpr ⟨hS.choose, hS.choose_spec.1, Finset.mem_coe.mpr
      ((neg_orthProj_mem_toricCandidateFinset_iff_of_mem_semiChamber hproj hS₀ h₁ h₂
        hS.choose_spec.1 hZ.choose_spec.1).mp hZ.choose_spec.2.2)⟩⟩
private theorem semiChamberCandidateFwd_val {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {S₀ : Set (PicardReal Φ)} (hS₀ : IsSemiChamber Φ S₀) {D₁ D₂ : PicardReal Φ}
    (h₁ : D₁ ∈ S₀) (h₂ : D₂ ∈ S₀)
    (v : ↥(⋃ S ∈ unstableStateFinset Φ,
      (toricCandidateFinset Φ D₁ S : Set (OneParamEuclidean Φ))))
    {Z : Finset Φ.Ray} (hZ : Z ∈ unstableStateFinset Φ)
    (hvZ : -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D₁) = v.1) :
    (semiChamberCandidateFwd hproj hS₀ h₁ h₂ v).1 =
      -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D₂) := by
  dsimp only [semiChamberCandidateFwd]
  have hS := exists_toricCandidate_union_rep v.2
  have hZ₁ := unstableStateFinset_mono hS.choose_spec.2.choose_spec.1 hS.choose_spec.1
  exact congrArg Neg.neg ((orthProj_eq_iff_of_mem_semiChamber hproj hS₀ h₁ h₂ hZ₁ hZ).mp
    (neg_inj.mp (hS.choose_spec.2.choose_spec.2.1.trans hvZ.symm)))

/-- Explicit bijection `Ξ : ⋃_{S ∈ L} Λ^{D_a}_S ≃ ⋃_{S ∈ L} Λ^{D_b}_S` attached to two divisors
`D_a, D_b` in the same semi-chamber (`\label{local_constant_WPS}`). -/
noncomputable def semiChamberCandidateEquiv {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {S₀ : Set (PicardReal Φ)} (hS₀ : IsSemiChamber Φ S₀) {D_a D_b : PicardReal Φ}
    (ha : D_a ∈ S₀) (hb : D_b ∈ S₀) :
    ↥(⋃ S ∈ unstableStateFinset Φ, (toricCandidateFinset Φ D_a S : Set (OneParamEuclidean Φ))) ≃
      ↥(⋃ S ∈ unstableStateFinset Φ,
        (toricCandidateFinset Φ D_b S : Set (OneParamEuclidean Φ))) where
  toFun := semiChamberCandidateFwd hproj hS₀ ha hb
  invFun := semiChamberCandidateFwd hproj hS₀ hb ha
  left_inv v := by
    obtain ⟨S, hS, Z, hZS, hZ_eq, -⟩ := exists_toricCandidate_union_rep v.2
    have hZ := unstableStateFinset_mono hZS hS
    exact Subtype.ext ((semiChamberCandidateFwd_val hproj hS₀ hb ha _ hZ
      (semiChamberCandidateFwd_val hproj hS₀ ha hb v hZ hZ_eq).symm).trans hZ_eq)
  right_inv v := by
    obtain ⟨S, hS, Z, hZS, hZ_eq, -⟩ := exists_toricCandidate_union_rep v.2
    have hZ := unstableStateFinset_mono hZS hS
    exact Subtype.ext ((semiChamberCandidateFwd_val hproj hS₀ ha hb _ hZ
      (semiChamberCandidateFwd_val hproj hS₀ hb ha v hZ hZ_eq).symm).trans hZ_eq)
theorem semiChamberCandidateEquiv_apply {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {S₀ : Set (PicardReal Φ)} (hS₀ : IsSemiChamber Φ S₀) {D_a D_b : PicardReal Φ}
    (ha : D_a ∈ S₀) (hb : D_b ∈ S₀) {v : ↥(⋃ S ∈ unstableStateFinset Φ,
      (toricCandidateFinset Φ D_a S : Set (OneParamEuclidean Φ)))}
    {Z : Finset Φ.Ray} (hZ : Z ∈ unstableStateFinset Φ)
    (hvZ : -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_a) = v.1) :
    (semiChamberCandidateEquiv hproj hS₀ ha hb v).1 =
      -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_b) :=
  semiChamberCandidateFwd_val hproj hS₀ ha hb v hZ hvZ
theorem semiChamberCandidateEquiv_norm_lt_iff {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {S₀ : Set (PicardReal Φ)} (hS₀ : IsSemiChamber Φ S₀) {D_a D_b : PicardReal Φ}
    (ha : D_a ∈ S₀) (hb : D_b ∈ S₀) (v₁ v₂ : ↥(⋃ S ∈ unstableStateFinset Φ,
      (toricCandidateFinset Φ D_a S : Set (OneParamEuclidean Φ)))) :
    ‖(semiChamberCandidateEquiv hproj hS₀ ha hb v₁).1‖ <
        ‖(semiChamberCandidateEquiv hproj hS₀ ha hb v₂).1‖ ↔ ‖v₁.1‖ < ‖v₂.1‖ := by
  obtain ⟨S₁, hS₁, Z₁, hZ₁S, hZ₁_eq, -⟩ := exists_toricCandidate_union_rep v₁.2
  obtain ⟨S₂, hS₂, Z₂, hZ₂S, hZ₂_eq, -⟩ := exists_toricCandidate_union_rep v₂.2
  rw [semiChamberCandidateEquiv_apply hproj hS₀ ha hb (unstableStateFinset_mono hZ₁S hS₁) hZ₁_eq,
    semiChamberCandidateEquiv_apply hproj hS₀ ha hb (unstableStateFinset_mono hZ₂S hS₂) hZ₂_eq,
    ← hZ₁_eq, ← hZ₂_eq]
  simpa only [norm_neg] using (norm_orthProj_lt_iff_of_mem_semiChamber hproj hS₀ ha hb
    (unstableStateFinset_mono hZ₁S hS₁) (unstableStateFinset_mono hZ₂S hS₂)).symm
theorem semiChamberCandidateEquiv_mem_subcollection_iff {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {S₀ : Set (PicardReal Φ)} (hS₀ : IsSemiChamber Φ S₀)
    {D_a D_b : PicardReal Φ} (ha : D_a ∈ S₀) (hb : D_b ∈ S₀)
    {ℱ : Set (Finset Φ.Ray)} (hℱ : ℱ ⊆ (unstableStateFinset Φ : Set (Finset Φ.Ray)))
    (v : ↥(⋃ S ∈ unstableStateFinset Φ,
      (toricCandidateFinset Φ D_a S : Set (OneParamEuclidean Φ)))) :
    v.1 ∈ (⋃ S ∈ ℱ, (toricCandidateFinset Φ D_a S : Set (OneParamEuclidean Φ))) ↔
      (semiChamberCandidateEquiv hproj hS₀ ha hb v).1 ∈
        (⋃ S ∈ ℱ, (toricCandidateFinset Φ D_b S : Set (OneParamEuclidean Φ))) := by
  simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]
  refine ⟨fun ⟨S, hSℱ, hvS⟩ ↦ ?_, fun ⟨S, hSℱ, hvS⟩ ↦ ?_⟩
  · obtain ⟨Z, hZS, hZ_eq, hcone⟩ := mem_toricCandidateFinset_iff.mp hvS
    rw [semiChamberCandidateEquiv_apply hproj hS₀ ha hb
      (unstableStateFinset_mono hZS (hℱ hSℱ)) hZ_eq]
    exact ⟨S, hSℱ, (neg_orthProj_mem_toricCandidateFinset_iff_of_mem_semiChamber hproj hS₀ ha hb
      (hℱ hSℱ) hZS).mp (mem_toricCandidateFinset_iff.mpr ⟨Z, hZS, rfl, hZ_eq ▸ hcone⟩)⟩
  · obtain ⟨Z, hZS, hZ_eq, hcone⟩ := mem_toricCandidateFinset_iff.mp hvS
    obtain ⟨S₁, hS₁, Z₁, hZ₁S, hZ₁_eq, -⟩ := exists_toricCandidate_union_rep v.2
    have hZ₁ := unstableStateFinset_mono hZ₁S hS₁
    have hZ := unstableStateFinset_mono hZS (hℱ hSℱ)
    have hvb := (semiChamberCandidateEquiv_apply hproj hS₀ ha hb hZ₁ hZ₁_eq).symm.trans hZ_eq.symm
    have hva := congrArg Neg.neg ((orthProj_eq_iff_of_mem_semiChamber hproj hS₀ ha hb hZ₁ hZ).mpr
      (neg_inj.mp hvb))
    exact ⟨S, hSℱ, (hZ₁_eq.symm.trans hva) ▸
      (neg_orthProj_mem_toricCandidateFinset_iff_of_mem_semiChamber hproj hS₀ ha hb (hℱ hSℱ)
        hZS).mpr (mem_toricCandidateFinset_iff.mpr ⟨Z, hZS, rfl, hZ_eq ▸ hcone⟩)⟩

/-- Restricted norm-order-preserving bijection `⋃_{S ∈ ℱ} Λ^{D_a}_S ≃ ⋃_{S ∈ ℱ} Λ^{D_b}_S` for
any subcollection `ℱ ⊆ L` (`\label{local_constant_WPS}`). -/
noncomputable def semiChamberCandidateSubcollectionEquiv {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {S₀ : Set (PicardReal Φ)} (hS₀ : IsSemiChamber Φ S₀)
    {D_a D_b : PicardReal Φ} (ha : D_a ∈ S₀) (hb : D_b ∈ S₀)
    {ℱ : Set (Finset Φ.Ray)} (hℱ : ℱ ⊆ (unstableStateFinset Φ : Set (Finset Φ.Ray))) :
    ↥(⋃ S ∈ ℱ, (toricCandidateFinset Φ D_a S : Set (OneParamEuclidean Φ))) ≃
      ↥(⋃ S ∈ ℱ, (toricCandidateFinset Φ D_b S : Set (OneParamEuclidean Φ))) :=
  let hsub (D : PicardReal Φ) :
      (⋃ S ∈ ℱ, (toricCandidateFinset Φ D S : Set (OneParamEuclidean Φ))) ⊆
      (⋃ S ∈ unstableStateFinset Φ, (toricCandidateFinset Φ D S : Set (OneParamEuclidean Φ))) :=
    Set.iUnion₂_mono' fun S hS ↦ ⟨S, hℱ hS, Set.Subset.rfl⟩
  let Ξ := semiChamberCandidateEquiv hproj hS₀ ha hb
  { toFun := fun v ↦ ⟨(Ξ ⟨v.1, hsub D_a v.2⟩).1,
      (semiChamberCandidateEquiv_mem_subcollection_iff hproj hS₀ ha hb hℱ _).mp v.2⟩
    invFun := fun w ↦ ⟨(Ξ.symm ⟨w.1, hsub D_b w.2⟩).1,
      (semiChamberCandidateEquiv_mem_subcollection_iff hproj hS₀ ha hb hℱ
        (Ξ.symm ⟨w.1, hsub D_b w.2⟩)).mpr <| by
        have hap : (semiChamberCandidateEquiv hproj hS₀ ha hb
            (Ξ.symm ⟨w.1, hsub D_b w.2⟩)).1 = w.1 :=
          congrArg Subtype.val (Ξ.apply_symm_apply ⟨w.1, hsub D_b w.2⟩)
        rw [hap]; exact w.2⟩
    left_inv := fun v ↦ Subtype.ext <| by
      change (Ξ.symm (Ξ ⟨v.1, hsub D_a v.2⟩)).1 = v.1
      rw [Ξ.symm_apply_apply]
    right_inv := fun w ↦ Subtype.ext <| by
      change (Ξ (Ξ.symm ⟨w.1, hsub D_b w.2⟩)).1 = w.1
      rw [Ξ.apply_symm_apply] }

/-- **Lemma 5.16 (`\label{local_constant_WPS}`)**: order-preserving bijection `Ξ` between
candidate sets `⋃_{S ∈ L} Λ^{D_a}_S` and `⋃_{S ∈ L} Λ^{D_b}_S` for `D_a, D_b` in the same
semi-chamber, sending `-Proj_{W_Z} χ_{D_a}^* ↦ -Proj_{W_Z} χ_{D_b}^*` and restricting to any
subcollection `ℱ ⊆ L`. -/
theorem local_constant_WPS {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {S₀ : Set (PicardReal Φ)} (hS₀ : IsSemiChamber Φ S₀) {D_a D_b : PicardReal Φ}
    (ha : D_a ∈ S₀) (hb : D_b ∈ S₀) :
    ∃ Ξ : ↥(⋃ S ∈ unstableStateFinset Φ, (toricCandidateFinset Φ D_a S : Set _)) ≃
        ↥(⋃ S ∈ unstableStateFinset Φ, (toricCandidateFinset Φ D_b S : Set _)),
      (∀ S ∈ unstableStateFinset Φ, ∀ Z ⊆ S,
        ∀ (_ : -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_a) ∈
          toricCandidateFinset Φ D_a S),
        ∀ hv_u : -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_a) ∈
          ⋃ S' ∈ unstableStateFinset Φ, (toricCandidateFinset Φ D_a S' : Set _),
          (Ξ ⟨_, hv_u⟩).1 = -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_b)) ∧
      (∀ v₁ v₂, ‖(Ξ v₁).1‖ < ‖(Ξ v₂).1‖ ↔ ‖v₁.1‖ < ‖v₂.1‖) ∧
      (∀ ℱ ⊆ (unstableStateFinset Φ : Set (Finset Φ.Ray)),
        ∀ v, v.1 ∈ (⋃ S ∈ ℱ, (toricCandidateFinset Φ D_a S : Set (OneParamEuclidean Φ))) ↔
          (Ξ v).1 ∈ (⋃ S ∈ ℱ, (toricCandidateFinset Φ D_b S : Set (OneParamEuclidean Φ)))) :=
  ⟨semiChamberCandidateEquiv hproj hS₀ ha hb,
    fun _ hS _ hZS _ _ ↦ semiChamberCandidateEquiv_apply hproj hS₀ ha hb
      (unstableStateFinset_mono hZS hS) rfl,
    semiChamberCandidateEquiv_norm_lt_iff hproj hS₀ ha hb,
    fun _ hℱ v ↦ semiChamberCandidateEquiv_mem_subcollection_iff hproj hS₀ ha hb hℱ v⟩

/-- **Proposition 5.17 (`\label{last_before_AffineVIIT}`)**: for `D_a, D_b` in the same
semi-chamber, `S ∈ L`, and `Z ⊆ S`, `λ^{D_a}_S = -Proj_{W_Z} χ_{D_a}^*` iff
`λ^{D_b}_S = -Proj_{W_Z} χ_{D_b}^*`. -/
theorem last_before_AffineVIIT {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {S₀ : Set (PicardReal Φ)} (hS₀ : IsSemiChamber Φ S₀) {D_a D_b : PicardReal Φ}
    (ha : D_a ∈ S₀) (hb : D_b ∈ S₀) {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ)
    {Z : Finset Φ.Ray} (hZS : Z ⊆ S) :
    rAmpleStateWorstCochar Φ hproj D_a (hS₀.subset_ampleCone ha) hS =
        -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_a) ↔
      rAmpleStateWorstCochar Φ hproj D_b (hS₀.subset_ampleCone hb) hS =
        -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_b) := by
  have aux {D₁ D₂ : PicardReal Φ} (h₁ : D₁ ∈ S₀) (h₂ : D₂ ∈ S₀)
      (h : rAmpleStateWorstCochar Φ hproj D₁ (hS₀.subset_ampleCone h₁) hS =
        -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D₁)) :
      rAmpleStateWorstCochar Φ hproj D₂ (hS₀.subset_ampleCone h₂) hS =
        -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D₂) := by
    refine (eq_rAmpleStateWorstCochar_of_forall_norm_le hproj (hS₀.subset_ampleCone h₂) hS
      ((neg_orthProj_mem_toricCandidateFinset_iff_of_mem_semiChamber hproj hS₀ h₁ h₂ hS hZS).mp
        (h ▸ rAmpleStateWorstCochar_mem_toricCandidateFinset hproj (hS₀.subset_ampleCone h₁) hS))
      fun v' hv' ↦ ?_).symm
    obtain ⟨Z', hZ'S, hZ'_eq, -⟩ := mem_toricCandidateFinset_iff.mp hv'
    have hle₁ := rAmpleStateWorstCochar_norm_le hproj (hS₀.subset_ampleCone h₁) hS
      ((neg_orthProj_mem_toricCandidateFinset_iff_of_mem_semiChamber hproj hS₀ h₁ h₂ hS hZ'S).mpr
        (hZ'_eq ▸ hv'))
    rw [h, norm_neg, norm_neg] at hle₁; by_contra! hlt₂
    rw [← hZ'_eq, norm_neg, norm_neg] at hlt₂
    linarith [(norm_orthProj_lt_iff_of_mem_semiChamber hproj hS₀ h₁ h₂
      (unstableStateFinset_mono hZS hS) (unstableStateFinset_mono hZ'S hS)).mpr hlt₂]
  exact ⟨aux ha hb, aux hb ha⟩
private theorem rAmple_preservesStrata_of_stateWorstCochar {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {D D' : PicardReal Φ}
    (hD : D ∈ ampleCone Φ) (hD' : D' ∈ ampleCone Φ)
    (heq : ∀ (S₁ S₂ : Finset Φ.Ray) (h₁ : S₁ ∈ unstableStateFinset Φ)
      (h₂ : S₂ ∈ unstableStateFinset Φ),
      rAmpleStateWorstCochar Φ hproj D hD h₁ = rAmpleStateWorstCochar Φ hproj D hD h₂ ↔
        rAmpleStateWorstCochar Φ hproj D' hD' h₁ = rAmpleStateWorstCochar Φ hproj D' hD' h₂) :
    ∃ (eFin : rAmpleFinset Φ hproj D hD ≃ rAmpleFinset Φ hproj D' hD'),
      @Stratification.PreservesStrata (Φ.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _
        (rAmpleHesselinkStratification Φ hproj D hD)
        (rAmpleHesselinkStratification Φ hproj D' hD') eFin.optionCongr ∧
      ∀ (S : Finset Φ.Ray) (hS : S ∈ unstableStateFinset Φ) (v : rAmpleFinset Φ hproj D hD),
        rAmpleStateWorstCochar Φ hproj D hD hS = v.1 →
        (eFin v).1 = rAmpleStateWorstCochar Φ hproj D' hD' hS := by
  classical
  let f : rAmpleFinset Φ hproj D hD → rAmpleFinset Φ hproj D' hD' := fun v ↦
    let hex := mem_rAmpleFinset_iff.mp v.2
    ⟨rAmpleStateWorstCochar Φ hproj D' hD' hex.choose_spec.1,
      mem_rAmpleFinset_iff.mpr ⟨hex.choose, hex.choose_spec.1, rfl⟩⟩
  have hf_state {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ)
      {v : rAmpleFinset Φ hproj D hD} (hv : rAmpleStateWorstCochar Φ hproj D hD hS = v.1) :
      (f v).1 = rAmpleStateWorstCochar Φ hproj D' hD' hS := by
    dsimp only [f]; set hex := mem_rAmpleFinset_iff.mp v.2
    exact (heq hex.choose S hex.choose_spec.1 hS).mp (hex.choose_spec.2.trans hv.symm)
  refine ⟨Equiv.ofBijective f ⟨fun v₁ v₂ h12 ↦ ?_, fun w ↦ ?_⟩, fun o ↦ ?_, fun _ ↦ hf_state⟩
  · obtain ⟨S₁, hS₁, hv₁⟩ := mem_rAmpleFinset_iff.mp v₁.2
    obtain ⟨S₂, hS₂, hv₂⟩ := mem_rAmpleFinset_iff.mp v₂.2
    exact Subtype.ext (hv₁.symm.trans (((heq S₁ S₂ hS₁ hS₂).mpr ((hf_state hS₁ hv₁).symm.trans
      ((congrArg Subtype.val h12).trans (hf_state hS₂ hv₂)))).trans hv₂))
  · obtain ⟨S, hS, hw⟩ := mem_rAmpleFinset_iff.mp w.2
    exact ⟨⟨rAmpleStateWorstCochar Φ hproj D hD hS, mem_rAmpleFinset_iff.mpr ⟨S, hS, rfl⟩⟩,
      Subtype.ext ((hf_state hS rfl).trans hw)⟩
  · rcases o with _ | v
    · simp [rAmpleHesselinkStratification_stratum_none]
    · simp only [Equiv.optionCongr_apply, Option.map_some,
        rAmpleHesselinkStratification_stratum_some]
      ext x; simp only [mem_rAmpleStratum_iff]
      refine ⟨fun ⟨hx, hxw⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hxv⟩ ↦ ⟨hx, ?_⟩⟩ <;>
        have hS := mem_coxIrrelevantLocus_iff_pointState_mem.mp hx
      · obtain ⟨Sᵥ, hSᵥ, hvᵥ⟩ := mem_rAmpleFinset_iff.mp v.2
        exact (rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD hx hS rfl).trans (((heq _ Sᵥ
          hS hSᵥ).mpr (((rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD' hx hS
          rfl).symm.trans hxw).trans (hf_state hSᵥ hvᵥ))).trans hvᵥ)
      · exact (rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD' hx hS rfl).trans (hf_state hS
          ((rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD hx hS rfl).symm.trans hxv)).symm

/-- **Theorem 5.18 (`\label{Toric_VSIT_decomposition_ample_cone}`)**: any two `ℝ`-ample classes
`D_a, D_b` lying in the same semi-chamber are SIT-equivalent. -/
theorem toric_vsit_decomposition_ample_cone {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {S₀ : Set (PicardReal Φ)} (hS₀ : IsSemiChamber Φ S₀) {D_a D_b : PicardReal Φ}
    (ha : D_a ∈ S₀) (hb : D_b ∈ S₀) :
    AreRampleSITEquivalent Φ hproj (hS₀.subset_ampleCone ha) (hS₀.subset_ampleCone hb) := by
  have ha_amp := hS₀.subset_ampleCone ha; have hb_amp := hS₀.subset_ampleCone hb
  have hrep (S : Finset Φ.Ray) (hS : S ∈ unstableStateFinset Φ) : ∃ Z ⊆ S,
      rAmpleStateWorstCochar Φ hproj D_a ha_amp hS =
        -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_a) ∧
      rAmpleStateWorstCochar Φ hproj D_b hb_amp hS =
        -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D_b) := by
    obtain ⟨Z, hZS, hZ_eq, -⟩ := mem_toricCandidateFinset_iff.mp
      (rAmpleStateWorstCochar_mem_toricCandidateFinset hproj ha_amp hS)
    exact ⟨Z, hZS, hZ_eq.symm, (last_before_AffineVIIT hproj hS₀ ha hb hS hZS).mp hZ_eq.symm⟩
  obtain ⟨eFin, hstr, heFin⟩ := rAmple_preservesStrata_of_stateWorstCochar hproj ha_amp hb_amp
    fun S₁ S₂ h₁ h₂ ↦ by
      obtain ⟨Z₁, hZ₁S, h1a, h1b⟩ := hrep S₁ h₁; obtain ⟨Z₂, hZ₂S, h2a, h2b⟩ := hrep S₂ h₂
      rw [h1a, h2a, h1b, h2b, neg_inj, neg_inj]
      exact orthProj_eq_iff_of_mem_semiChamber hproj hS₀ ha hb
        (unstableStateFinset_mono hZ₁S h₁) (unstableStateFinset_mono hZ₂S h₂)
  rw [areRampleSITEquivalent_iff]; refine ⟨eFin.optionCongr, hstr, fun a a' ↦ ?_⟩
  rcases a with _ | v <;> rcases a' with _ | v' <;> simp only [Equiv.optionCongr_apply,
    Option.map_none, Option.map_some, rAmpleHesselinkStratification_lt_apply, rAmpleStrataLt_none,
    rAmpleStrataLt_none_some, rAmpleStrataLt_some_some]
  obtain ⟨S, hS, hv⟩ := mem_rAmpleFinset_iff.mp v.2
  obtain ⟨S', hS', hv'⟩ := mem_rAmpleFinset_iff.mp v'.2
  rw [heFin S hS v hv, heFin S' hS' v' hv', ← hv, ← hv']
  obtain ⟨Z, hZS, hZa, hZb⟩ := hrep S hS; obtain ⟨Z', hZ'S, hZ'a, hZ'b⟩ := hrep S' hS'
  rw [hZa, hZ'a, hZb, hZ'b, norm_neg, norm_neg, norm_neg, norm_neg]
  exact (norm_orthProj_lt_iff_of_mem_semiChamber hproj hS₀ ha hb
    (unstableStateFinset_mono hZ'S hS') (unstableStateFinset_mono hZS hS)).symm

end SemiChamberConstancy

/-! ### 3. Segment Constancy and Wall-Crossing (Lemmas 5.19–5.20, Theorems 5.21–5.22) -/

section SegmentAndWallCrossing

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- **Lemma 5.19(1)**: if no type-one wall intersects `segment ℝ D D'` properly, then for every
`D'' ∈ segment ℝ D D'`, `S ∈ L`, and `Z ⊆ S`, membership `-Proj_{W_Z} χ^* ∈ Λ_S` agrees at `D`
and `D''`. -/
theorem mem_toricCandidateFinset_iff_of_no_typeOne_segment {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {D D' : PicardReal Φ}
    (hD : D ∈ ampleCone Φ) (hD' : D' ∈ ampleCone Φ)
    (hno : ∀ H : Set (PicardReal Φ), IsTypeOneWall Φ H → ¬ IntersectsProperly Φ H D D')
    {D'' : PicardReal Φ} (hD'' : D'' ∈ segment ℝ D D')
    {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ) {Z : Finset Φ.Ray} (hZS : Z ⊆ S) :
    -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) ∈
        toricCandidateFinset Φ D S ↔
      -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D'') ∈
        toricCandidateFinset Φ D'' S := by
  have hZ := unstableStateFinset_mono hZS hS; have hseg_amp := segment_subset_ampleCone hD hD'
  rw [neg_orthProj_mem_toricCandidateFinset_iff_forall_le D hZS,
    neg_orthProj_mem_toricCandidateFinset_iff_forall_le D'' hZS]
  refine forall₂_congr fun ρ hρ ↦ ?_
  have hρ_mem := unstableStateFinset_mono (Finset.singleton_subset_iff.mpr hρ) hS
  let H := toricProjEqualLocus Φ Z (insert ρ Z)
  by_cases hsub : segment ℝ D D' ⊆ H
  · have hD_H := hsub (left_mem_segment ℝ D D'); have hD''_H := hsub hD''
    dsimp only [H] at hD_H hD''_H
    rw [toricProjEqualLocus_insert_eq_ker_inter_ampleCone] at hD_H hD''_H
    rw [show wallTypeOneFunctional Φ Z ρ D = 0 from hD_H.1,
      show wallTypeOneFunctional Φ Z ρ D'' = 0 from hD''_H.1]
  · have hdisj : ∀ D₀ ∈ segment ℝ D D', wallTypeOneFunctional Φ Z ρ D₀ ≠ 0 := fun D₀ hD₀ h0 ↦ by
      have hD₀_H : D₀ ∈ H := (Set.ext_iff.mp
        (toricProjEqualLocus_insert_eq_ker_inter_ampleCone Φ Z ρ) D₀).mpr ⟨h0, hseg_amp hD₀⟩
      have hwall := ((remark_on_walls hproj).1 hZ hρ_mem ⟨D₀, hD₀_H⟩ fun hEq ↦
        hsub (show segment ℝ D D' ⊆ H by rw [show H = ampleCone Φ from hEq]; exact hseg_amp)).2.2
      exact hno H hwall ⟨⟨D₀, hD₀_H, hD₀⟩, hsub⟩
    have hsub_seg := (convex_segment D D').segment_subset (left_mem_segment ℝ D D') hD''
    refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩ <;> by_contra! hpos
    · exact hdisj _ (hsub_seg (exists_zero_on_segment_of_nonpos_of_pos
        (continuous_wallTypeOneFunctional Φ Z ρ) hle hpos).choose_spec.1)
        (exists_zero_on_segment_of_nonpos_of_pos
          (continuous_wallTypeOneFunctional Φ Z ρ) hle hpos).choose_spec.2
    · exact hdisj _ (hsub_seg (exists_zero_on_segment_of_pos_of_nonpos
        (continuous_wallTypeOneFunctional Φ Z ρ) hpos hle).choose_spec.1)
        (exists_zero_on_segment_of_pos_of_nonpos
          (continuous_wallTypeOneFunctional Φ Z ρ) hpos hle).choose_spec.2

/-- **Lemma 5.19(2)** (unrestricted over `Z₁, Z₂ ∈ unstableStateFinset Φ`): if no type-one wall
intersects `segment ℝ D D'` properly, then projection equalities persist across the entire
segment `segment ℝ D D'`. -/
theorem orthProj_eq_iff_of_no_typeOne_segment {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D D' : PicardReal Φ} (hD : D ∈ ampleCone Φ) (hD' : D' ∈ ampleCone Φ)
    (hno : ∀ H : Set (PicardReal Φ), IsTypeOneWall Φ H → ¬ IntersectsProperly Φ H D D')
    {D'' : PicardReal Φ} (hD'' : D'' ∈ segment ℝ D D')
    {Z₁ Z₂ : Finset Φ.Ray} (hZ₁ : Z₁ ∈ unstableStateFinset Φ) (hZ₂ : Z₂ ∈ unstableStateFinset Φ) :
    orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D) =
        orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D) ↔
      orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D'') =
        orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D'') := by
  have hseg_amp := segment_subset_ampleCone hD hD'
  have aux {D₁ D₂ : PicardReal Φ} (h₁ : D₁ ∈ segment ℝ D D') (h₂ : D₂ ∈ segment ℝ D D')
      (heq : orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D₁) =
        orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D₁)) :
      orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D₂) =
        orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D₂) := by
    have h₁_mem := mem_toricProjEqualLocus_iff.mpr ⟨hseg_amp h₁, heq⟩
    rcases (walls_contain_all_critical_points hproj hZ₁ hZ₂).1 ⟨D₁, h₁_mem⟩ with
      hamp | ⟨ℱ, _, hℱw, hℱeq⟩
    · exact (mem_toricProjEqualLocus_iff.mp (hamp.symm ▸ hseg_amp h₂)).2
    · refine (mem_toricProjEqualLocus_iff.mp (hℱeq ▸ Set.mem_iInter₂.mpr fun H hHℱ ↦ ?_)).2
      by_contra hnot
      exact hno H (hℱw H hHℱ)
        ⟨⟨D₁, Set.mem_iInter₂.mp (hℱeq ▸ h₁_mem) H hHℱ, h₁⟩, fun hsub ↦ hnot (hsub h₂)⟩
  exact ⟨aux (left_mem_segment ℝ D D') hD'', aux hD'' (left_mem_segment ℝ D D')⟩

private noncomputable def segmentCandidateFwd {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D D' : PicardReal Φ} (hD : D ∈ ampleCone Φ) (hD' : D' ∈ ampleCone Φ)
    (hno : ∀ H : Set (PicardReal Φ), IsTypeOneWall Φ H → ¬ IntersectsProperly Φ H D D')
    {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ)
    {D₀ D₁ : PicardReal Φ} (h₀ : D₀ ∈ segment ℝ D D') (h₁ : D₁ ∈ segment ℝ D D')
    (v : ↥(toricCandidateFinset Φ D₀ S : Set (OneParamEuclidean Φ))) :
    ↥(toricCandidateFinset Φ D₁ S : Set (OneParamEuclidean Φ)) :=
  let r := mem_toricCandidateFinset_iff.mp (Finset.mem_coe.mp v.2)
  ⟨-orthProj (toricStateSubspace Φ r.choose) (picardRieszDual Φ D₁), Finset.mem_coe.mpr
    ((mem_toricCandidateFinset_iff_of_no_typeOne_segment hproj hD hD' hno h₁ hS
      r.choose_spec.1).mp ((mem_toricCandidateFinset_iff_of_no_typeOne_segment hproj hD hD' hno
        h₀ hS r.choose_spec.1).mpr (mem_toricCandidateFinset_iff.mpr
          ⟨r.choose, r.choose_spec.1, rfl, r.choose_spec.2.1.symm ▸ r.choose_spec.2.2⟩)))⟩
private theorem segmentCandidateFwd_val {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D D' : PicardReal Φ} (hD : D ∈ ampleCone Φ) (hD' : D' ∈ ampleCone Φ)
    (hno : ∀ H : Set (PicardReal Φ), IsTypeOneWall Φ H → ¬ IntersectsProperly Φ H D D')
    {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ)
    {D₀ D₁ : PicardReal Φ} (h₀ : D₀ ∈ segment ℝ D D') (h₁ : D₁ ∈ segment ℝ D D')
    (v : ↥(toricCandidateFinset Φ D₀ S : Set (OneParamEuclidean Φ))) {Z : Finset Φ.Ray}
    (hZS : Z ⊆ S) (hvZ : -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D₀) = v.1) :
    (segmentCandidateFwd hproj hD hD' hno hS h₀ h₁ v).1 =
      -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D₁) := by
  dsimp only [segmentCandidateFwd]
  have r := mem_toricCandidateFinset_iff.mp (Finset.mem_coe.mp v.2)
  have hZ₁ := unstableStateFinset_mono r.choose_spec.1 hS
  have hZ₂ := unstableStateFinset_mono hZS hS
  exact congrArg Neg.neg ((orthProj_eq_iff_of_no_typeOne_segment hproj hD hD' hno h₁ hZ₁ hZ₂).mp
    ((orthProj_eq_iff_of_no_typeOne_segment hproj hD hD' hno h₀ hZ₁ hZ₂).mpr
      (neg_inj.mp (r.choose_spec.2.1.trans hvZ.symm))))

/-- Explicit candidate bijection `Ψ_S : Λ^D_S ≃ Λ^{D''}_S` along a segment `segment ℝ D D'`
crossing no type-one walls properly (`\label{local_constant_for_a_segment}`). -/
noncomputable def segmentCandidateEquiv {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D D' : PicardReal Φ} (hD : D ∈ ampleCone Φ) (hD' : D' ∈ ampleCone Φ)
    (hno : ∀ H : Set (PicardReal Φ), IsTypeOneWall Φ H → ¬ IntersectsProperly Φ H D D')
    {D'' : PicardReal Φ} (hD'' : D'' ∈ segment ℝ D D')
    {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ) :
    ↥(toricCandidateFinset Φ D S : Set (OneParamEuclidean Φ)) ≃
      ↥(toricCandidateFinset Φ D'' S : Set (OneParamEuclidean Φ)) where
  toFun := segmentCandidateFwd hproj hD hD' hno hS (left_mem_segment ℝ D D') hD''
  invFun := segmentCandidateFwd hproj hD hD' hno hS hD'' (left_mem_segment ℝ D D')
  left_inv v := by
    obtain ⟨Z, hZS, hZ_eq, -⟩ := mem_toricCandidateFinset_iff.mp (Finset.mem_coe.mp v.2)
    exact Subtype.ext ((segmentCandidateFwd_val hproj hD hD' hno hS hD'' (left_mem_segment ℝ D D')
      _ hZS (segmentCandidateFwd_val hproj hD hD' hno hS (left_mem_segment ℝ D D') hD'' v hZS
        hZ_eq).symm).trans hZ_eq)
  right_inv w := by
    obtain ⟨Z, hZS, hZ_eq, -⟩ := mem_toricCandidateFinset_iff.mp (Finset.mem_coe.mp w.2)
    exact Subtype.ext ((segmentCandidateFwd_val hproj hD hD' hno hS (left_mem_segment ℝ D D') hD''
      _ hZS (segmentCandidateFwd_val hproj hD hD' hno hS hD'' (left_mem_segment ℝ D D') w hZS
        hZ_eq).symm).trans hZ_eq)
theorem segmentCandidateEquiv_apply {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D D' : PicardReal Φ} (hD : D ∈ ampleCone Φ) (hD' : D' ∈ ampleCone Φ)
    (hno : ∀ H : Set (PicardReal Φ), IsTypeOneWall Φ H → ¬ IntersectsProperly Φ H D D')
    {D'' : PicardReal Φ} (hD'' : D'' ∈ segment ℝ D D')
    {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ)
    {v : ↥(toricCandidateFinset Φ D S : Set (OneParamEuclidean Φ))}
    {Z : Finset Φ.Ray} (hZS : Z ⊆ S)
    (hvZ : -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) = v.1) :
    (segmentCandidateEquiv hproj hD hD' hno hD'' hS v).1 =
      -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D'') :=
  segmentCandidateFwd_val hproj hD hD' hno hS (left_mem_segment ℝ D D') hD'' v hZS hvZ

/-- **Lemma 5.19 (`\label{local_constant_for_a_segment}`)**: if `segment ℝ D D'` intersects no
type-one walls properly, then for every `D'' ∈ segment ℝ D D'` and `S ∈ L`, (1) candidate
memberships agree at `D` and `D''`, (2) projection equalities agree at `D` and `D''` for all
`Z₁, Z₂ ∈ L`, and (3) `Ψ_S : Λ^D_S ≃ Λ^{D''}_S` is a well-defined bijection sending
`-Proj_{W_Z} χ_D^* ↦ -Proj_{W_Z} χ_{D''}^*`. -/
theorem local_constant_for_a_segment {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D D' : PicardReal Φ} (hD : D ∈ ampleCone Φ) (hD' : D' ∈ ampleCone Φ)
    (hno : ∀ H : Set (PicardReal Φ), IsTypeOneWall Φ H → ¬ IntersectsProperly Φ H D D')
    {D'' : PicardReal Φ} (hD'' : D'' ∈ segment ℝ D D') :
    (∀ S ∈ unstableStateFinset Φ, ∀ Z ⊆ S,
      -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) ∈ toricCandidateFinset Φ D S ↔
        -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D'') ∈
          toricCandidateFinset Φ D'' S) ∧
    (∀ Z₁ ∈ unstableStateFinset Φ, ∀ Z₂ ∈ unstableStateFinset Φ,
      -orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D) =
          -orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D) ↔
        -orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D'') =
          -orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D'')) ∧
    (∀ (S : Finset Φ.Ray) (_ : S ∈ unstableStateFinset Φ),
      ∃ Ψ : ↥(toricCandidateFinset Φ D S : Set (OneParamEuclidean Φ)) ≃
          ↥(toricCandidateFinset Φ D'' S : Set (OneParamEuclidean Φ)),
        ∀ Z ⊆ S, ∀ hmem : -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) ∈
          toricCandidateFinset Φ D S,
          (Ψ ⟨_, hmem⟩).1 = -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D'')) :=
  ⟨fun _ hS _ hZS ↦
      mem_toricCandidateFinset_iff_of_no_typeOne_segment hproj hD hD' hno hD'' hS hZS,
    fun _ hZ₁ _ hZ₂ ↦ by
      simp only [neg_inj]
      exact orthProj_eq_iff_of_no_typeOne_segment hproj hD hD' hno hD'' hZ₁ hZ₂,
    fun _ hS ↦ ⟨segmentCandidateEquiv hproj hD hD' hno hD'' hS,
      fun _ hZS _ ↦ segmentCandidateEquiv_apply hproj hD hD' hno hD'' hS hZS rfl⟩⟩
private theorem finite_roots_wallQuadraticForm_on_line {Φ : Fan i} (Z₁ Z₂ : Finset Φ.Ray)
    {D D' : PicardReal Φ} (hpos : 0 < wallQuadraticForm Φ Z₁ Z₂ D) :
    {t : ℝ | wallQuadraticForm Φ Z₁ Z₂ ((1 - t) • D + t • D') = 0}.Finite := by
  let B := wallBilinearForm Φ Z₁ Z₂; let Q := wallQuadraticForm Φ Z₁ Z₂
  let p : Polynomial ℝ := Polynomial.C (B D D) +
    Polynomial.C (B D (D' - D) + B (D' - D) D) * Polynomial.X +
    Polynomial.C (B (D' - D) (D' - D)) * Polynomial.X ^ 2
  have hp_ne : p ≠ 0 := fun hp0 ↦ by
    have hc := congrArg (fun q : Polynomial ℝ ↦ q.coeff 0) hp0
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_zero,
      add_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte,
      mul_zero, Polynomial.coeff_zero] at hc
    have hc₀ : B D D = Q D := by
      simp only [Q, B, wallQuadraticForm_apply, wallBilinearForm_apply,
        real_inner_self_eq_norm_sq]
    linarith [hpos, hc₀]
  have heval (t : ℝ) : Q ((1 - t) • D + t • D') = p.eval t := by
    have hline : (1 - t) • D + t • D' = D + t • (D' - D) := by module
    have hQ_eq (v : PicardReal Φ) : Q v = B v v := by
      simp [Q, B, wallQuadraticForm_apply, wallBilinearForm_apply]
    rw [hline, hQ_eq]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, p,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_pow]; ring
  exact (p.roots.toFinset.finite_toSet).subset fun t ht ↦ by
    rwa [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne,
      Polynomial.IsRoot.def, ← heval]

/-- **Lemma 5.20 (`\label{decision_making_involves_type_one_walls}`)**: if `λ^D_S` and `λ^{D'}_S`
are realized by distinct projections `-Proj_{W_{Z₁}} χ^*` and `-Proj_{W_{Z₂}} χ^*` at `D` and `D'`
(each different from the other at its endpoint), then `segment ℝ D D'` intersects a type-one wall
properly. -/
theorem decision_making_involves_type_one_walls {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D D' : PicardReal Φ} (hD : D ∈ ampleCone Φ) (hD' : D' ∈ ampleCone Φ)
    {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ)
    {Z₁ Z₂ : Finset Φ.Ray} (hZ₁ : Z₁ ⊆ S) (hZ₂ : Z₂ ⊆ S)
    (h1 : rAmpleStateWorstCochar Φ hproj D hD hS =
      -orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D))
    (h1_ne : rAmpleStateWorstCochar Φ hproj D hD hS ≠
      -orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D))
    (h2 : rAmpleStateWorstCochar Φ hproj D' hD' hS =
      -orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D'))
    (h2_ne : rAmpleStateWorstCochar Φ hproj D' hD' hS ≠
      -orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D')) :
    ∃ H : Set (PicardReal Φ), IsTypeOneWall Φ H ∧ IntersectsProperly Φ H D D' := by
  classical
  by_contra hno; push Not at hno
  have hseg_amp := segment_subset_ampleCone hD hD'
  have hmem₁_D : -orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D) ∈
      toricCandidateFinset Φ D S :=
    h1 ▸ rAmpleStateWorstCochar_mem_toricCandidateFinset hproj hD hS
  have hmem₂_D' : -orthProj (toricStateSubspace Φ Z₂) (picardRieszDual Φ D') ∈
      toricCandidateFinset Φ D' S :=
    h2 ▸ rAmpleStateWorstCochar_mem_toricCandidateFinset hproj hD' hS
  have hmem_seg {Z : Finset Φ.Ray} (hZS : Z ⊆ S) {D₀} (hD₀ : D₀ ∈ segment ℝ D D') :=
    mem_toricCandidateFinset_iff_of_no_typeOne_segment hproj hD hD' hno hD₀ hS hZS
  have hmem₂_D := (hmem_seg hZ₂ (right_mem_segment ℝ D D')).mpr hmem₂_D'
  have hmem₁_D' := (hmem_seg hZ₁ (right_mem_segment ℝ D D')).mp hmem₁_D
  have hnot_le {Za Zb : Finset Φ.Ray} {Da} (ha : Da ∈ ampleCone Φ)
      (hZa : rAmpleStateWorstCochar Φ hproj Da ha hS =
        -orthProj (toricStateSubspace Φ Za) (picardRieszDual Φ Da))
      (hne : rAmpleStateWorstCochar Φ hproj Da ha hS ≠
        -orthProj (toricStateSubspace Φ Zb) (picardRieszDual Φ Da))
      (hmb : -orthProj (toricStateSubspace Φ Zb) (picardRieszDual Φ Da) ∈
        toricCandidateFinset Φ Da S) :
      ¬ toricStateSubspace Φ Za ≤ toricStateSubspace Φ Zb := fun hle ↦ by
    have hnorm : ‖orthProj (toricStateSubspace Φ Za) (picardRieszDual Φ Da)‖ ≤
        ‖orthProj (toricStateSubspace Φ Zb) (picardRieszDual Φ Da)‖ := by
      rw [← orthProj_of_le hle (picardRieszDual Φ Da)]; exact norm_orthProj_le _ _
    have hlt := rAmpleStateWorstCochar_norm_lt hproj ha hS hmb hne.symm
    rw [hZa, norm_neg, norm_neg] at hlt; linarith
  have hQ_pos {Za Zb : Finset Φ.Ray} {Da} (hlt :
      ‖orthProj (toricStateSubspace Φ Zb) (picardRieszDual Φ Da)‖ <
        ‖orthProj (toricStateSubspace Φ Za) (picardRieszDual Φ Da)‖) :
      0 < wallQuadraticForm Φ Za Zb Da := by
    rw [wallQuadraticForm_apply]
    nlinarith [norm_nonneg (orthProj (toricStateSubspace Φ Za) (picardRieszDual Φ Da)),
      norm_nonneg (orthProj (toricStateSubspace Φ Zb) (picardRieszDual Φ Da))]
  let ℐ : Finset (Finset Φ.Ray) := S.powerset.filter fun Z ↦
    -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) ∈ toricCandidateFinset Φ D S ∧
    -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) ≠
      -orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D) ∧
    ¬ toricStateSubspace Φ Z ≤ toricStateSubspace Φ Z₁ ∧
    ¬ toricStateSubspace Φ Z₁ ≤ toricStateSubspace Φ Z
  have hZ₂_ℐ : Z₂ ∈ ℐ := by
    simp only [ℐ, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hZ₂, hmem₂_D, fun e ↦ h1_ne (h1.trans e.symm),
      hnot_le hD' h2 h2_ne hmem₁_D', hnot_le hD h1 h1_ne hmem₂_D⟩
  have hQ_pos_D (Z) (hZ : Z ∈ ℐ) : 0 < wallQuadraticForm Φ Z₁ Z D := by
    simp only [ℐ, Finset.mem_filter, Finset.mem_powerset] at hZ
    have hlt := rAmpleStateWorstCochar_norm_lt hproj hD hS hZ.2.1 fun e ↦ hZ.2.2.1 (e.trans h1)
    rw [h1, norm_neg, norm_neg] at hlt; exact hQ_pos hlt
  let γ : ℝ → PicardReal Φ := fun t ↦ (1 - t) • D + t • D'
  let A : Set ℝ := ⋃ Z ∈ ℐ, {t ∈ Icc (0 : ℝ) 1 | wallQuadraticForm Φ Z₁ Z (γ t) = 0}
  have hA_fin : A.Finite := ℐ.finite_toSet.biUnion fun Z hZ ↦
    (finite_roots_wallQuadraticForm_on_line Z₁ Z (hQ_pos_D Z hZ)).subset fun _ h ↦ h.2
  have hQ₂_D' : wallQuadraticForm Φ Z₁ Z₂ D' < 0 := by
    have hlt := rAmpleStateWorstCochar_norm_lt hproj hD' hS hmem₁_D' h2_ne.symm
    rw [h2, norm_neg, norm_neg] at hlt
    have := hQ_pos hlt; rw [wallQuadraticForm_apply] at this ⊢; linarith
  have hA_ne : A.Nonempty := by
    obtain ⟨t₀, ht₀, hz⟩ := intermediate_value_Icc' zero_le_one
      ((continuous_wallQuadraticForm Φ Z₁ Z₂).comp (continuous_segment_param Φ D D')).continuousOn
      ⟨by change wallQuadraticForm Φ Z₁ Z₂ (γ 1) ≤ 0
          rw [show γ 1 = D' by simp [γ]]; exact hQ₂_D'.le,
       by change 0 ≤ wallQuadraticForm Φ Z₁ Z₂ (γ 0)
          rw [show γ 0 = D by simp [γ]]; exact (hQ_pos_D Z₂ hZ₂_ℐ).le⟩
    exact ⟨t₀, Set.mem_iUnion₂.mpr ⟨Z₂, hZ₂_ℐ, ht₀, hz⟩⟩
  let t_a : ℝ := hA_fin.toFinset.min' (hA_fin.toFinset_nonempty.mpr hA_ne)
  obtain ⟨Z_k, hZ_k_ℐ, ht_a_Icc, hQ_k_zero⟩ :=
    Set.mem_iUnion₂.mp (hA_fin.mem_toFinset.mp (Finset.min'_mem _ _))
  have ht_a_pos : 0 < t_a := lt_of_le_of_ne ht_a_Icc.1 fun h0 ↦ by
    change wallQuadraticForm Φ Z₁ Z_k (γ t_a) = 0 at hQ_k_zero
    rw [← h0, show γ 0 = D by simp [γ]] at hQ_k_zero; linarith [hQ_pos_D Z_k hZ_k_ℐ]
  have hγ_best (t : ℝ) (ht : t ∈ Ico 0 t_a) :
      let ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans ht_a_Icc.2⟩
      rAmpleStateWorstCochar Φ hproj (γ t) (hseg_amp (segment_param_mem_segment ht_Icc)) hS =
        -orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ (γ t)) := by
    intro ht_Icc; have hγt := segment_param_mem_segment (Φ := Φ) (D := D) (D' := D') ht_Icc
    refine (eq_rAmpleStateWorstCochar_of_forall_norm_le hproj (hseg_amp hγt) hS
      ((hmem_seg hZ₁ hγt).mp hmem₁_D) fun v hv ↦ ?_).symm
    obtain ⟨Z, hZS, hZ_eq, -⟩ := mem_toricCandidateFinset_iff.mp hv
    have hZ_D := (hmem_seg hZS hγt).mpr (hZ_eq ▸ hv); rw [← hZ_eq, norm_neg, norm_neg]
    by_cases hZ_eq_D : -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) =
        -orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D)
    · rw [(orthProj_eq_iff_of_no_typeOne_segment hproj hD hD' hno hγt
        (unstableStateFinset_mono hZS hS)
        (unstableStateFinset_mono hZ₁ hS)).mp (neg_inj.mp hZ_eq_D)]
    · by_cases hZ_le : toricStateSubspace Φ Z ≤ toricStateSubspace Φ Z₁
      · rw [← orthProj_of_le hZ_le]; exact norm_orthProj_le _ _
      · by_cases h₁_le : toricStateSubspace Φ Z₁ ≤ toricStateSubspace Φ Z
        · exact absurd h₁_le (hnot_le hD h1 (by rw [h1]; exact Ne.symm hZ_eq_D) hZ_D)
        · have hZ_ℐ : Z ∈ ℐ := by
            simp only [ℐ, Finset.mem_filter, Finset.mem_powerset]
            exact ⟨hZS, hZ_D, hZ_eq_D, hZ_le, h₁_le⟩
          have hQ_pos_t : 0 < wallQuadraticForm Φ Z₁ Z (γ t) := by
            by_contra! hnp
            obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1 ((continuous_wallQuadraticForm
              Φ Z₁ Z).comp (continuous_segment_param Φ D D')).continuousOn
              ⟨hnp, by change 0 ≤ wallQuadraticForm Φ Z₁ Z (γ 0)
                       rw [show γ 0 = D by simp [γ]]; exact (hQ_pos_D Z hZ_ℐ).le⟩
            exact (Finset.min'_le _ s (hA_fin.mem_toFinset.mpr (Set.mem_iUnion₂.mpr
              ⟨Z, hZ_ℐ, ⟨hs.1, hs.2.trans (ht.2.le.trans ht_a_Icc.2)⟩, hs0⟩))).not_gt
              (hs.2.trans_lt ht.2)
          rw [wallQuadraticForm_apply] at hQ_pos_t
          nlinarith [norm_nonneg (orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ (γ t))),
            norm_nonneg (orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ (γ t)))]
  let D_a := γ t_a; have hD_a_seg : D_a ∈ segment ℝ D D' := segment_param_mem_segment ht_a_Icc
  have hD_a_amp : D_a ∈ ampleCone Φ := hseg_amp hD_a_seg
  have hD_a_best : rAmpleStateWorstCochar Φ hproj D_a hD_a_amp hS =
      -orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ D_a) := by
    by_contra hne_a
    obtain ⟨Z_j, hZ_j_S, hZ_j_eq, -⟩ := mem_toricCandidateFinset_iff.mp
      (rAmpleStateWorstCochar_mem_toricCandidateFinset hproj hD_a_amp hS)
    have hlt_a := rAmpleStateWorstCochar_norm_lt hproj hD_a_amp hS
      ((hmem_seg hZ₁ hD_a_seg).mp hmem₁_D) (Ne.symm hne_a)
    rw [← hZ_j_eq, norm_neg, norm_neg] at hlt_a
    have hQ_neg_a : wallQuadraticForm Φ Z₁ Z_j (γ t_a) < 0 := by
      have := hQ_pos hlt_a; rw [wallQuadraticForm_apply] at this ⊢; linarith
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (((continuous_wallQuadraticForm Φ Z₁ Z_j).comp
      (continuous_segment_param Φ D D')).continuousAt.eventually_lt continuousAt_const hQ_neg_a)
    let t_b : ℝ := max (t_a / 2) (t_a - ε / 2)
    have ht_b_Ico : t_b ∈ Ico 0 t_a := ⟨le_max_of_le_left (half_pos ht_a_pos).le,
      max_lt (half_lt_self ht_a_pos) (sub_lt_self t_a (half_pos hε))⟩
    have hQ_neg_b : wallQuadraticForm Φ Z₁ Z_j (γ t_b) < 0 := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht_b_Ico.2), neg_sub]
      linarith [le_max_right (t_a / 2) (t_a - ε / 2)])
    have hγ_b_seg : γ t_b ∈ segment ℝ D D' := segment_param_mem_segment (Φ := Φ) (D := D)
      (D' := D') ⟨ht_b_Ico.1, ht_b_Ico.2.le.trans ht_a_Icc.2⟩
    have hle_b := rAmpleStateWorstCochar_norm_le hproj (hseg_amp hγ_b_seg) hS
      ((hmem_seg hZ_j_S hγ_b_seg).mp ((hmem_seg hZ_j_S hD_a_seg).mpr
        (hZ_j_eq ▸ rAmpleStateWorstCochar_mem_toricCandidateFinset hproj hD_a_amp hS)))
    rw [hγ_best t_b ht_b_Ico, norm_neg, norm_neg] at hle_b
    rw [wallQuadraticForm_apply] at hQ_neg_b
    nlinarith [norm_nonneg (orthProj (toricStateSubspace Φ Z₁) (picardRieszDual Φ (γ t_b))),
      norm_nonneg (orthProj (toricStateSubspace Φ Z_j) (picardRieszDual Φ (γ t_b)))]
  simp only [ℐ, Finset.mem_filter, Finset.mem_powerset] at hZ_k_ℐ
  have hnorm_k_a : ‖-orthProj (toricStateSubspace Φ Z_k) (picardRieszDual Φ D_a)‖ =
      ‖rAmpleStateWorstCochar Φ hproj D_a hD_a_amp hS‖ := by
    rw [hD_a_best, norm_neg, norm_neg]; rw [wallQuadraticForm_apply, sub_eq_zero] at hQ_k_zero
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hQ_k_zero.symm
  have heq_a := eq_rAmpleStateWorstCochar_of_norm_eq hproj hD_a_amp hS
    ((hmem_seg hZ_k_ℐ.1 hD_a_seg).mp hZ_k_ℐ.2.1) hnorm_k_a
  rw [hD_a_best, neg_inj] at heq_a
  exact hZ_k_ℐ.2.2.1 (congrArg Neg.neg ((orthProj_eq_iff_of_no_typeOne_segment hproj hD hD' hno
    hD_a_seg (unstableStateFinset_mono hZ_k_ℐ.1 hS) (unstableStateFinset_mono hZ₁ hS)).mpr heq_a))
private theorem rAmpleStateWorstCochar_eq_neg_orthProj_iff_of_no_typeOne_segment {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {D D' : PicardReal Φ}
    (hD : D ∈ ampleCone Φ) (hD' : D' ∈ ampleCone Φ)
    (hno : ∀ H : Set (PicardReal Φ), IsTypeOneWall Φ H → ¬ IntersectsProperly Φ H D D')
    {D'' : PicardReal Φ} (hD'' : D'' ∈ segment ℝ D D')
    {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ) {Z : Finset Φ.Ray} (hZS : Z ⊆ S) :
    rAmpleStateWorstCochar Φ hproj D hD hS =
        -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) ↔
      rAmpleStateWorstCochar Φ hproj D'' (segment_subset_ampleCone hD hD' hD'') hS =
        -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D'') := by
  have hD''_amp := segment_subset_ampleCone hD hD' hD''
  have hno'' : ∀ H, IsTypeOneWall Φ H → ¬ IntersectsProperly Φ H D D'' :=
    fun H hH hp ↦ hno H hH (hp.of_mem_segment_right hD'')
  have aux {D₁ D₂ : PicardReal Φ} (h₁ : D₁ ∈ ampleCone Φ) (h₂ : D₂ ∈ ampleCone Φ)
      (hno₁₂ : ∀ H, IsTypeOneWall Φ H → ¬ IntersectsProperly Φ H D₁ D₂)
      (h_eq : rAmpleStateWorstCochar Φ hproj D₁ h₁ hS =
        -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D₁)) :
      rAmpleStateWorstCochar Φ hproj D₂ h₂ hS =
        -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D₂) := by
    obtain ⟨Z', hZ'S, hZ'_eq, -⟩ := mem_toricCandidateFinset_iff.mp
      (rAmpleStateWorstCochar_mem_toricCandidateFinset hproj h₂ hS)
    by_contra hne
    have hne₁ : rAmpleStateWorstCochar Φ hproj D₁ h₁ hS ≠
        -orthProj (toricStateSubspace Φ Z') (picardRieszDual Φ D₁) := fun heq₁ ↦ hne <|
      hZ'_eq.symm.trans (congrArg Neg.neg ((orthProj_eq_iff_of_no_typeOne_segment hproj h₁ h₂
        hno₁₂ (right_mem_segment ℝ D₁ D₂) (unstableStateFinset_mono hZS hS)
        (unstableStateFinset_mono hZ'S hS)).mp (neg_inj.mp (h_eq.symm.trans heq₁))).symm)
    obtain ⟨H, hH, hprop⟩ := decision_making_involves_type_one_walls hproj h₁ h₂ hS hZS hZ'S
      h_eq hne₁ hZ'_eq.symm hne
    exact hno₁₂ H hH hprop
  exact ⟨aux hD hD''_amp hno'', aux hD''_amp hD (fun H hH hp ↦ hno'' H hH hp.symm)⟩

/-- Witnessing a type-one variation from a pair of unstable states `S₁, S₂ ∈ L` merged at `D'`
and separated at `D` (used in Theorem 5.22). -/
theorem hasTypeOneVariation_of_stateWorstCochar_ne_eq {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {D D' : PicardReal Φ}
    (hD : D ∈ ampleCone Φ) (hD' : D' ∈ ampleCone Φ)
    {S₁ S₂ : Finset Φ.Ray} (hS₁ : S₁ ∈ unstableStateFinset Φ)
    (hS₂ : S₂ ∈ unstableStateFinset Φ)
    (hne : rAmpleStateWorstCochar Φ hproj D hD hS₁ ≠
      rAmpleStateWorstCochar Φ hproj D hD hS₂)
    (heq : rAmpleStateWorstCochar Φ hproj D' hD' hS₁ =
      rAmpleStateWorstCochar Φ hproj D' hD' hS₂) :
    @Stratification.HasTypeOneVariation (Φ.Ray → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _
      (rAmpleHesselinkStratification Φ hproj D hD)
      (rAmpleHesselinkStratification Φ hproj D' hD') := by
  let _ : TopologicalSpace (Φ.Ray → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray
  rintro ⟨Ψ, hΨ⟩
  have hx₁ := stateIndicator_mem_coxIrrelevantLocus_iff.mpr hS₁
  have hx₂ := stateIndicator_mem_coxIrrelevantLocus_iff.mpr hS₂
  let v : rAmpleFinset Φ hproj D' hD' :=
    ⟨rAmpleStateWorstCochar Φ hproj D' hD' hS₁, mem_rAmpleFinset_iff.mpr ⟨S₁, hS₁, rfl⟩⟩
  have hstr := hΨ (Ψ.symm (some v)); rw [Equiv.apply_symm_apply] at hstr
  have hx₁_D' : stateIndicator S₁ ∈
      (rAmpleHesselinkStratification Φ hproj D hD).stratum (Ψ.symm (some v)) := by
    rw [← hstr, rAmpleHesselinkStratification_stratum_some, mem_rAmpleStratum_iff]
    exact ⟨hx₁, rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD' hx₁ hS₁
      (pointState_stateIndicator S₁)⟩
  have hx₂_D' : stateIndicator S₂ ∈
      (rAmpleHesselinkStratification Φ hproj D hD).stratum (Ψ.symm (some v)) := by
    rw [← hstr, rAmpleHesselinkStratification_stratum_some, mem_rAmpleStratum_iff]
    exact ⟨hx₂, (rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD' hx₂ hS₂
      (pointState_stateIndicator S₂)).trans heq.symm⟩
  rcases hΨv : Ψ.symm (some v) with _ | u
  · rw [hΨv, rAmpleHesselinkStratification_stratum_none] at hx₁_D'; exact hx₁_D' hx₁
  · rw [hΨv, rAmpleHesselinkStratification_stratum_some, mem_rAmpleStratum_iff] at hx₁_D' hx₂_D'
    obtain ⟨hx1', h1⟩ := hx₁_D'; obtain ⟨hx2', h2⟩ := hx₂_D'
    rw [rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD hx1' hS₁
      (pointState_stateIndicator S₁)] at h1
    rw [rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD hx2' hS₂
      (pointState_stateIndicator S₂)] at h2
    exact hne (h1.trans h2.symm)

/-- **Theorem 5.21 (`\label{type_one_wall_captures_type_one_variation}`)**: if the Hesselink
stratifications induced by `D, D' ∈ ampleCone Φ` undergo a type-one variation, then
`segment ℝ D D'` intersects a type-one wall properly. -/
theorem type_one_wall_captures_type_one_variation {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D D' : PicardReal Φ} (hD : D ∈ ampleCone Φ) (hD' : D' ∈ ampleCone Φ)
    (hvar : @Stratification.HasTypeOneVariation (Φ.Ray → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _
      (rAmpleHesselinkStratification Φ hproj D hD)
      (rAmpleHesselinkStratification Φ hproj D' hD')) :
    ∃ H : Set (PicardReal Φ), IsTypeOneWall Φ H ∧ IntersectsProperly Φ H D D' := by
  by_contra hno; push Not at hno
  have hrep (S : Finset Φ.Ray) (hS : S ∈ unstableStateFinset Φ) : ∃ Z ⊆ S,
      rAmpleStateWorstCochar Φ hproj D hD hS =
        -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) ∧
      rAmpleStateWorstCochar Φ hproj D' hD' hS =
        -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D') := by
    obtain ⟨Z, hZS, hZ_eq, -⟩ := mem_toricCandidateFinset_iff.mp
      (rAmpleStateWorstCochar_mem_toricCandidateFinset hproj hD hS)
    exact ⟨Z, hZS, hZ_eq.symm, (rAmpleStateWorstCochar_eq_neg_orthProj_iff_of_no_typeOne_segment
      hproj hD hD' hno (right_mem_segment ℝ D D') hS hZS).mp hZ_eq.symm⟩
  obtain ⟨eFin, hstr, -⟩ := rAmple_preservesStrata_of_stateWorstCochar hproj hD hD'
    fun S₁ S₂ h₁ h₂ ↦ by
      obtain ⟨Z₁, hZ₁S, h1a, h1b⟩ := hrep S₁ h₁; obtain ⟨Z₂, hZ₂S, h2a, h2b⟩ := hrep S₂ h₂
      rw [h1a, h2a, h1b, h2b, neg_inj, neg_inj]
      exact orthProj_eq_iff_of_no_typeOne_segment hproj hD hD' hno
        (right_mem_segment ℝ D D') (unstableStateFinset_mono hZ₁S h₁)
        (unstableStateFinset_mono hZ₂S h₂)
  exact hvar ⟨eFin.optionCongr, hstr⟩
private theorem exists_state_inversion_of_hasTypeTwoVariation {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {D D' : PicardReal Φ}
    (hD : D ∈ ampleCone Φ) (hD' : D' ∈ ampleCone Φ)
    (hvar : @Stratification.HasTypeTwoVariation (Φ.Ray → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _
      (rAmpleHesselinkStratification Φ hproj D hD)
      (rAmpleHesselinkStratification Φ hproj D' hD')) :
    ∃ (S₁ S₂ : Finset Φ.Ray) (hS₁ : S₁ ∈ unstableStateFinset Φ)
      (hS₂ : S₂ ∈ unstableStateFinset Φ),
      (‖rAmpleStateWorstCochar Φ hproj D hD hS₁‖ < ‖rAmpleStateWorstCochar Φ hproj D hD hS₂‖ ∧
        ‖rAmpleStateWorstCochar Φ hproj D' hD' hS₂‖ ≤
          ‖rAmpleStateWorstCochar Φ hproj D' hD' hS₁‖) ∨
      (‖rAmpleStateWorstCochar Φ hproj D' hD' hS₁‖ < ‖rAmpleStateWorstCochar Φ hproj D' hD' hS₂‖ ∧
        ‖rAmpleStateWorstCochar Φ hproj D hD hS₂‖ ≤
          ‖rAmpleStateWorstCochar Φ hproj D hD hS₁‖) := by
  let _ : TopologicalSpace (Φ.Ray → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray
  have hne_strata (v : rAmpleFinset Φ hproj D hD) :
      ((rAmpleHesselinkStratification Φ hproj D hD).stratum (some v)).Nonempty :=
    (rAmpleHesselinkStratification_stratum_some Φ hproj D hD v).symm ▸
      rAmpleStratum_nonempty_iff_mem_rAmpleFinset.mpr v.2
  have hempty : ∀ a₁ a₂ : Option (rAmpleFinset Φ hproj D hD),
      (rAmpleHesselinkStratification Φ hproj D hD).stratum a₁ = ∅ →
      (rAmpleHesselinkStratification Φ hproj D hD).stratum a₂ = ∅ → a₁ = a₂ := by
    rintro (_ | v₁) (_ | v₂) h₁ h₂
    exacts [rfl, ((hne_strata v₂).ne_empty h₂).elim, ((hne_strata v₁).ne_empty h₁).elim,
      ((hne_strata v₁).ne_empty h₁).elim]
  obtain ⟨Ψ, hΨ_str, hΨ_not_ord⟩ :=
    (Stratification.hasTypeTwoVariation_iff_exists_not_order_of_subsingleton_empty hempty).mp hvar
  have h1_nmem : (fun _ : Φ.Ray ↦ (1 : ℂ)) ∉ coxIrrelevantLocus Φ := by
    rw [coxIrrelevantLocus_eq_iUnion_primitiveCollection]
    simp only [Set.mem_iUnion, mem_primitiveCollectionLocus_iff, exists_prop]
    rintro ⟨C, hC, hC1⟩; rcases C.eq_empty_or_nonempty with rfl | ⟨ρ, hρ⟩
    · obtain ⟨w, hw, -⟩ := (Fan.isComplete_iff Φ).mp hproj.isComplete (0 : V)
      exact ((Φ.isPrimitiveCollection_def ∅).mp hC).1 ⟨w, hw, fun _ hρ ↦ absurd hρ (by simp)⟩
    · exact one_ne_zero (hC1 ρ hρ)
  have hΨ_none : Ψ none = none := by
    cases h : Ψ none with
    | none => rfl
    | some w =>
      have hstr := hΨ_str none
      rw [h, rAmpleHesselinkStratification_stratum_some,
        rAmpleHesselinkStratification_stratum_none] at hstr
      exact (h1_nmem ((hstr ▸ rAmpleStratum_subset_coxIrrelevantLocus Φ hproj D' hD' w.1)
        h1_nmem)).elim
  push Not at hΨ_not_ord; obtain ⟨a, a', hnot_iff⟩ := hΨ_not_ord
  have hsome_of (u : rAmpleFinset Φ hproj D hD) : ∃ u', Ψ (some u) = some u' := by
    cases h : Ψ (some u) with
    | none => exact absurd (Ψ.injective (h.trans hΨ_none.symm)) (by simp)
    | some u' => exact ⟨u', rfl⟩
  have hsome : ∃ u v : rAmpleFinset Φ hproj D hD, a' = some u ∧ a = some v := by
    rcases a with _ | v <;> rcases a' with _ | u
    · simp [hΨ_none] at hnot_iff
    · obtain ⟨u', hu'⟩ := hsome_of u; simp [hΨ_none, hu'] at hnot_iff
    · obtain ⟨v', hv'⟩ := hsome_of v; simp [hΨ_none, hv'] at hnot_iff
    · exact ⟨u, v, rfl, rfl⟩
  obtain ⟨u, v, rfl, rfl⟩ := hsome
  obtain ⟨u', hu'⟩ := hsome_of u; obtain ⟨v', hv'⟩ := hsome_of v
  obtain ⟨x₁, hx₁⟩ := hne_strata u; obtain ⟨x₂, hx₂⟩ := hne_strata v
  have hx₁' := hx₁; have hx₂' := hx₂
  rw [← hΨ_str (some u), hu', rAmpleHesselinkStratification_stratum_some,
    mem_rAmpleStratum_iff] at hx₁'
  rw [← hΨ_str (some v), hv', rAmpleHesselinkStratification_stratum_some,
    mem_rAmpleStratum_iff] at hx₂'
  rw [rAmpleHesselinkStratification_stratum_some, mem_rAmpleStratum_iff] at hx₁ hx₂
  have hS₁ := mem_coxIrrelevantLocus_iff_pointState_mem.mp hx₁.1
  have hS₂ := mem_coxIrrelevantLocus_iff_pointState_mem.mp hx₂.1
  rw [hu', hv', rAmpleHesselinkStratification_lt_apply, rAmpleHesselinkStratification_lt_apply,
    rAmpleStrataLt_some_some, rAmpleStrataLt_some_some] at hnot_iff
  refine ⟨pointState x₁, pointState x₂, hS₁, hS₂, ?_⟩
  rw [(rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD hx₁.1 hS₁ rfl).symm.trans hx₁.2,
    (rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD hx₂.1 hS₂ rfl).symm.trans hx₂.2,
    (rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD' hx₁'.1 hS₁ rfl).symm.trans hx₁'.2,
    (rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD' hx₂'.1 hS₂ rfl).symm.trans hx₂'.2]
  exact hnot_iff.elim (fun ⟨hlt2, hge1⟩ ↦ Or.inr ⟨hlt2, not_lt.mp hge1⟩)
    fun ⟨hge2, hlt1⟩ ↦ Or.inl ⟨hlt1, not_lt.mp hge2⟩
private theorem type_two_variation_crosses_type_two_walls_oriented {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {D D' : PicardReal Φ}
    (hD : D ∈ ampleCone Φ) (hD' : D' ∈ ampleCone Φ)
    (hno : ∀ H : Set (PicardReal Φ), IsTypeOneWall Φ H → ¬ IntersectsProperly Φ H D D')
    {S₁ S₂ : Finset Φ.Ray} (hS₁ : S₁ ∈ unstableStateFinset Φ)
    (hS₂ : S₂ ∈ unstableStateFinset Φ)
    (h_lt : ‖rAmpleStateWorstCochar Φ hproj D hD hS₁‖ <
      ‖rAmpleStateWorstCochar Φ hproj D hD hS₂‖)
    (h_ge : ‖rAmpleStateWorstCochar Φ hproj D' hD' hS₂‖ ≤
      ‖rAmpleStateWorstCochar Φ hproj D' hD' hS₁‖) :
    ∃ H : Set (PicardReal Φ), IsTypeTwoWall Φ H ∧ IntersectsProperly Φ H D D' := by
  have hseg_amp := segment_subset_ampleCone hD hD'
  let γ : ℝ → PicardReal Φ := fun t ↦ (1 - t) • D + t • D'
  let g : ℝ → ℝ := fun t ↦ ‖rAmpleStateWorstCocharMap Φ hproj hS₁ (γ t)‖ -
    ‖rAmpleStateWorstCocharMap Φ hproj hS₂ (γ t)‖
  have hmap : MapsTo γ (Icc 0 1) (ampleCone Φ) :=
    fun _ ht ↦ hseg_amp (segment_param_mem_segment ht)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    ((decision_making_state hproj hS₁).comp
      (continuous_segment_param Φ D D').continuousOn hmap).norm.sub
      ((decision_making_state hproj hS₂).comp
        (continuous_segment_param Φ D D').continuousOn hmap).norm
  have hg0 : g 0 < 0 := by simpa only [g, show γ 0 = D by simp [γ],
    rAmpleStateWorstCocharMap_apply_of_mem hproj hS₁ hD,
    rAmpleStateWorstCocharMap_apply_of_mem hproj hS₂ hD, sub_lt_zero] using h_lt
  have hg1 : 0 ≤ g 1 := by simpa only [g, show γ 1 = D' by simp [γ],
    rAmpleStateWorstCocharMap_apply_of_mem hproj hS₁ hD',
    rAmpleStateWorstCocharMap_apply_of_mem hproj hS₂ hD', sub_nonneg] using h_ge
  obtain ⟨t'', ht''_Icc, ht''_zero⟩ := intermediate_value_Icc zero_le_one hg_cont ⟨hg0.le, hg1⟩
  let D'' := γ t''; have hD''_seg : D'' ∈ segment ℝ D D' := segment_param_mem_segment ht''_Icc
  have hD''_amp : D'' ∈ ampleCone Φ := hseg_amp hD''_seg
  have hnorm_eq'' : ‖rAmpleStateWorstCochar Φ hproj D'' hD''_amp hS₁‖ =
      ‖rAmpleStateWorstCochar Φ hproj D'' hD''_amp hS₂‖ := by
    dsimp only [g] at ht''_zero; rwa [rAmpleStateWorstCocharMap_apply_of_mem hproj hS₁ hD''_amp,
      rAmpleStateWorstCocharMap_apply_of_mem hproj hS₂ hD''_amp, sub_eq_zero] at ht''_zero
  obtain ⟨Z₁'', hZ₁''_S, hZ₁''_eq, -⟩ := mem_toricCandidateFinset_iff.mp
    (rAmpleStateWorstCochar_mem_toricCandidateFinset hproj hD''_amp hS₁)
  obtain ⟨Z₂'', hZ₂''_S, hZ₂''_eq, -⟩ := mem_toricCandidateFinset_iff.mp
    (rAmpleStateWorstCochar_mem_toricCandidateFinset hproj hD''_amp hS₂)
  have hproj_norm'' : ‖orthProj (toricStateSubspace Φ Z₁'') (picardRieszDual Φ D'')‖ =
      ‖orthProj (toricStateSubspace Φ Z₂'') (picardRieszDual Φ D'')‖ := by
    rw [← norm_neg (orthProj (toricStateSubspace Φ Z₁'') _), hZ₁''_eq,
      ← norm_neg (orthProj (toricStateSubspace Φ Z₂'') _), hZ₂''_eq, hnorm_eq'']
  have hnot_comp : ¬ toricStateSubspace Φ Z₁'' ≤ toricStateSubspace Φ Z₂'' ∧
      ¬ toricStateSubspace Φ Z₂'' ≤ toricStateSubspace Φ Z₁'' := by
    by_contra hcomp
    have hcomp' : toricStateSubspace Φ Z₁'' ≤ toricStateSubspace Φ Z₂'' ∨
        toricStateSubspace Φ Z₂'' ≤ toricStateSubspace Φ Z₁'' := by
      by_contra hnot; push Not at hnot; exact hcomp hnot
    have heq_proj'' : orthProj (toricStateSubspace Φ Z₁'') (picardRieszDual Φ D'') =
        orthProj (toricStateSubspace Φ Z₂'') (picardRieszDual Φ D'') := by
      have hmem := mem_toricProjNormEqualLocus_iff.mpr ⟨hD''_amp, hproj_norm''⟩
      rw [toricProjNormEqualLocus_eq_toricProjEqualLocus_of_le Φ hcomp'] at hmem
      exact (mem_toricProjEqualLocus_iff.mp hmem).2
    obtain ⟨H, hH, hprop⟩ := type_one_wall_captures_type_one_variation hproj hD hD''_amp
      (hasTypeOneVariation_of_stateWorstCochar_ne_eq hproj hD hD''_amp hS₁ hS₂
        (fun heq ↦ h_lt.ne (congrArg norm heq))
        (hZ₁''_eq.symm.trans ((congrArg Neg.neg heq_proj'').trans hZ₂''_eq)))
    exact hno H hH (hprop.of_mem_segment_right hD''_seg)
  have hD_eq₁ := (rAmpleStateWorstCochar_eq_neg_orthProj_iff_of_no_typeOne_segment
    hproj hD hD' hno hD''_seg hS₁ hZ₁''_S).mpr hZ₁''_eq.symm
  have hD_eq₂ := (rAmpleStateWorstCochar_eq_neg_orthProj_iff_of_no_typeOne_segment
    hproj hD hD' hno hD''_seg hS₂ hZ₂''_S).mpr hZ₂''_eq.symm
  let H := toricProjNormEqualLocus Φ Z₁'' Z₂''
  have hD''_H : D'' ∈ H := mem_toricProjNormEqualLocus_iff.mpr ⟨hD''_amp, hproj_norm''⟩
  have hD_not_H : D ∉ H := fun hDH ↦ h_lt.ne <| by
    have h := (mem_toricProjNormEqualLocus_iff.mp hDH).2
    rwa [← norm_neg, ← hD_eq₁, ← norm_neg (orthProj (toricStateSubspace Φ Z₂'') _), ← hD_eq₂] at h
  exact ⟨H, (isTypeTwoWall_def Φ H).mpr ⟨⟨D'', hD''_H⟩, ssubset_iff_subset_ne.mpr
    ⟨toricProjNormEqualLocus_subset_ampleCone Φ Z₁'' Z₂'', fun hEq ↦ hD_not_H (hEq.symm ▸ hD)⟩,
    Z₁'', Z₂'', unstableStateFinset_mono hZ₁''_S hS₁, unstableStateFinset_mono hZ₂''_S hS₂,
    hnot_comp.1, hnot_comp.2, rfl⟩,
    ⟨⟨D'', hD''_H, hD''_seg⟩, fun hsub ↦ hD_not_H (hsub (left_mem_segment ℝ D D'))⟩⟩

/-- **Theorem 5.22 (`\label{type_two_variation_crosses_type_two_walls}`)**: if
`D, D' ∈ ampleCone Φ` undergo a type-two variation and `segment ℝ D D'` intersects no type-one
walls properly, then `segment ℝ D D'` intersects a type-two wall properly. -/
theorem type_two_variation_crosses_type_two_walls {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D D' : PicardReal Φ} (hD : D ∈ ampleCone Φ) (hD' : D' ∈ ampleCone Φ)
    (hvar : @Stratification.HasTypeTwoVariation (Φ.Ray → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _
      (rAmpleHesselinkStratification Φ hproj D hD)
      (rAmpleHesselinkStratification Φ hproj D' hD'))
    (hno : ∀ H : Set (PicardReal Φ), IsTypeOneWall Φ H → ¬ IntersectsProperly Φ H D D') :
    ∃ H : Set (PicardReal Φ), IsTypeTwoWall Φ H ∧ IntersectsProperly Φ H D D' := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hinv⟩ :=
    exists_state_inversion_of_hasTypeTwoVariation hproj hD hD' hvar
  rcases hinv with ⟨hlt, hge⟩ | ⟨hlt, hge⟩
  · exact type_two_variation_crosses_type_two_walls_oriented hproj hD hD' hno hS₁ hS₂ hlt hge
  · obtain ⟨H, hH, hprop⟩ := type_two_variation_crosses_type_two_walls_oriented hproj hD' hD
      (fun H hH hp ↦ hno H hH hp.symm) hS₁ hS₂ hlt hge
    exact ⟨H, hH, hprop.symm⟩

end SegmentAndWallCrossing

/-! ### 4. Theorem 5.23 and Theorem A (`\label{thmA}`) -/

section MainTheoremA

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
private theorem hasTypeOneVariation_congr {Y : Type*} [TopologicalSpace Y] {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : Type*}
    {S₁ : Stratification Y 𝒜₁} {S₂ : Stratification Y 𝒜₂}
    {T₁ : Stratification Y ℬ₁} {T₂ : Stratification Y ℬ₂}
    (e₁ : S₁.Equivalent T₁) (e₂ : S₂.Equivalent T₂) :
    S₁.HasTypeOneVariation S₂ ↔ T₁.HasTypeOneVariation T₂ := by
  obtain ⟨Φ₁, hstr₁, -⟩ := e₁; obtain ⟨Φ₂, hstr₂, -⟩ := e₂
  rw [Stratification.hasTypeOneVariation_iff, Stratification.hasTypeOneVariation_iff]
  exact not_congr
    ⟨fun ⟨Ψ, hΨ⟩ ↦ ⟨(Φ₁.symm.trans Ψ).trans Φ₂, (hstr₁.symm.trans hΨ).trans hstr₂⟩,
     fun ⟨Ψ, hΨ⟩ ↦ ⟨(Φ₁.trans Ψ).trans Φ₂.symm, (hstr₁.trans hΨ).trans hstr₂.symm⟩⟩
private theorem hasTypeTwoVariation_congr {Y : Type*} [TopologicalSpace Y] {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : Type*}
    {S₁ : Stratification Y 𝒜₁} {S₂ : Stratification Y 𝒜₂}
    {T₁ : Stratification Y ℬ₁} {T₂ : Stratification Y ℬ₂}
    (e₁ : S₁.Equivalent T₁) (e₂ : S₂.Equivalent T₂) :
    S₁.HasTypeTwoVariation S₂ ↔ T₁.HasTypeTwoVariation T₂ := by
  have heq : S₁.Equivalent S₂ ↔ T₁.Equivalent T₂ :=
    ⟨fun h ↦ e₁.symm.trans (h.trans e₂), fun h ↦ e₁.trans (h.trans e₂.symm)⟩
  have h1 := hasTypeOneVariation_congr e₁ e₂
  rw [Stratification.hasTypeOneVariation_iff, Stratification.hasTypeOneVariation_iff] at h1
  rw [Stratification.hasTypeTwoVariation_iff, Stratification.hasTypeTwoVariation_iff, heq]; tauto

/-- **Theorem 5.23 (`\label{thmA}`, `ℝ`-ample summary)**: complete characterization of walls,
wall-crossing variations, semi-chambers, and local constancy of Hesselink stratifications on
`ampleCone Φ` for any projective toric fan `Φ`. -/
theorem theorem_5_23 {Φ : Fan i} (hproj : IsProjectiveToricFan Φ) :
    {H : Set (PicardReal Φ) | IsWall Φ H}.Finite ∧
    ((∀ H, IsTypeOneWall Φ H → ∃ (Z : Finset Φ.Ray) (ρ : Φ.Ray),
      H = (LinearMap.ker (wallTypeOneFunctional Φ Z ρ) : Set (PicardReal Φ)) ∩ ampleCone Φ ∧
      wallTypeOneFunctional Φ Z ρ ≠ 0 ∧
      Module.finrank ℝ (Submodule.span ℝ H) + 1 = Module.finrank ℝ (PicardReal Φ) ∧
      IsEmbeddedCodimOneSubmanifold Φ ⟨ampleCone Φ, isOpen_ampleCone Φ⟩ H ∧
      (∃ c : Φ.Ray → ℚ, ∀ (D : PicardReal Φ) (a : Φ.Ray → ℝ),
        picardToClassReal Φ D = ∑ ν : Φ.Ray, a ν • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ν) →
        (D ∈ H ↔ D ∈ ampleCone Φ ∧ ∑ ν : Φ.Ray, (c ν : ℝ) * a ν = 0))) ∧
     (∀ H', IsTypeTwoWall Φ H' → ∃ (Z₁ Z₂ : Finset Φ.Ray),
      let Q := wallQuadraticForm Φ Z₁ Z₂
      H' = {D : PicardReal Φ | Q D = 0} ∩ ampleCone Φ ∧ Q ≠ 0 ∧
      ((sigPos Q = 0 ∨ sigNeg Q = 0) →
        {D : PicardReal Φ | Q D = 0} = (Q.radical : Set (PicardReal Φ)) ∧
        Module.finrank ℝ (Submodule.span ℝ H') + 1 ≤ Module.finrank ℝ (PicardReal Φ)) ∧
      ((0 < sigPos Q ∧ 0 < sigNeg Q) →
        Module.finrank ℝ Q.radical + 2 ≤ Module.finrank ℝ (PicardReal Φ) ∧
        (H' \ (Q.radical : Set (PicardReal Φ))).Nonempty ∧
        IsEmbeddedCodimOneSubmanifold Φ ⟨(Q.radical : Set (PicardReal Φ))ᶜ,
          let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ)
          (Q.radical.isClosed_of_isModuleTopology).isOpen_compl⟩
          {D : PicardReal Φ | Q D = 0}) ∧
      (Φ.IsSimplicial → 0 < sigPos Q ∧ 0 < sigNeg Q) ∧
      (∃ c : Φ.Ray → Φ.Ray → ℚ, ∀ (D : PicardReal Φ) (a : Φ.Ray → ℝ),
        picardToClassReal Φ D = ∑ ν : Φ.Ray, a ν • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ν) →
        (D ∈ H' ↔ D ∈ ampleCone Φ ∧
          ∑ ν₁ : Φ.Ray, ∑ ν₂ : Φ.Ray, (c ν₁ ν₂ : ℝ) * (a ν₁ * a ν₂) = 0)))) ∧
    (∀ {D D' : PicardReal Φ} (hD : D ∈ ampleCone Φ) (hD' : D' ∈ ampleCone Φ),
      @Stratification.HasTypeOneVariation (Φ.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _
        (rAmpleHesselinkStratification Φ hproj D hD)
        (rAmpleHesselinkStratification Φ hproj D' hD') →
      ∃ H : Set (PicardReal Φ), IsTypeOneWall Φ H ∧ IntersectsProperly Φ H D D') ∧
    (∀ {D D' : PicardReal Φ} (hD : D ∈ ampleCone Φ) (hD' : D' ∈ ampleCone Φ),
      @Stratification.HasTypeTwoVariation (Φ.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _
        (rAmpleHesselinkStratification Φ hproj D hD)
        (rAmpleHesselinkStratification Φ hproj D' hD') →
      (∀ H : Set (PicardReal Φ), IsTypeOneWall Φ H → ¬ IntersectsProperly Φ H D D') →
      ∃ H : Set (PicardReal Φ), IsTypeTwoWall Φ H ∧ IntersectsProperly Φ H D D') ∧
    {S : Set (PicardReal Φ) | IsSemiChamber Φ S}.Finite ∧
    ampleCone Φ = (⋃₀ {H : Set (PicardReal Φ) | IsWall Φ H}) ∪
      (⋃₀ {S : Set (PicardReal Φ) | IsSemiChamber Φ S}) ∧
    (∀ S, IsSemiChamber Φ S →
      IsOpen S ∧ S.Nonempty ∧ S ⊆ ampleCone Φ ∧ ∀ c : ℝ, 0 < c → ∀ D ∈ S, c • D ∈ S) ∧
    (∀ {S₀ : Set (PicardReal Φ)} (hS₀ : IsSemiChamber Φ S₀) {D_a D_b : PicardReal Φ}
      (ha : D_a ∈ S₀) (hb : D_b ∈ S₀),
      AreRampleSITEquivalent Φ hproj (hS₀.subset_ampleCone ha) (hS₀.subset_ampleCone hb)) :=
  ⟨finite_isWall Φ, struct_walls,
    fun hD hD' hvar ↦ type_one_wall_captures_type_one_variation hproj hD hD' hvar,
    fun hD hD' hvar hno ↦ type_two_variation_crosses_type_two_walls hproj hD hD' hvar hno,
    finite_isSemiChamber Φ, ampleCone_eq_sUnion_walls_union_semiChambers Φ,
    fun _ hS ↦ ⟨hS.isOpen, hS.nonempty, hS.subset_ampleCone, fun _ hc _ hD ↦ hS.smul_mem hc hD⟩,
    fun hS₀ _ _ ha hb ↦ toric_vsit_decomposition_ample_cone hproj hS₀ ha hb⟩

/-- Specialization of **Theorem A (`\label{thmA}`, §1.1 lines 143–156)** to integral ample Picard
divisors `p, p' : Φ.ToricPicardGroup` and their diagonalizable Hesselink stratifications. -/
theorem theorem_A_ample {Φ : Fan i} (hproj : IsProjectiveToricFan Φ) :
    (∀ {p p' : Φ.ToricPicardGroup}, IsAmplePicardClass Φ p → IsAmplePicardClass Φ p' →
      @Stratification.HasTypeOneVariation (Φ.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _
        (diagHesselinkStratification (isIntegralLattice_oneParamToEuclidean Φ)
          (oneParamToEuclidean_inner_int Φ) Φ.coxRayWeight (Φ.picardToClassGroupHom p))
        (diagHesselinkStratification (isIntegralLattice_oneParamToEuclidean Φ)
          (oneParamToEuclidean_inner_int Φ) Φ.coxRayWeight (Φ.picardToClassGroupHom p')) →
      ∃ H : Set (PicardReal Φ), IsTypeOneWall Φ H ∧
        IntersectsProperly Φ H (picardToReal Φ p) (picardToReal Φ p')) ∧
    (∀ {p p' : Φ.ToricPicardGroup}, IsAmplePicardClass Φ p → IsAmplePicardClass Φ p' →
      @Stratification.HasTypeTwoVariation (Φ.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _
        (diagHesselinkStratification (isIntegralLattice_oneParamToEuclidean Φ)
          (oneParamToEuclidean_inner_int Φ) Φ.coxRayWeight (Φ.picardToClassGroupHom p))
        (diagHesselinkStratification (isIntegralLattice_oneParamToEuclidean Φ)
          (oneParamToEuclidean_inner_int Φ) Φ.coxRayWeight (Φ.picardToClassGroupHom p')) →
      (∀ H : Set (PicardReal Φ), IsTypeOneWall Φ H →
        ¬ IntersectsProperly Φ H (picardToReal Φ p) (picardToReal Φ p')) →
      ∃ H : Set (PicardReal Φ), IsTypeTwoWall Φ H ∧
        IntersectsProperly Φ H (picardToReal Φ p) (picardToReal Φ p')) ∧
    (∀ {S₀ : Set (PicardReal Φ)}, IsSemiChamber Φ S₀ →
      ∀ {p p' : Φ.ToricPicardGroup}, IsAmplePicardClass Φ p → IsAmplePicardClass Φ p' →
      picardToReal Φ p ∈ S₀ → picardToReal Φ p' ∈ S₀ →
      AreSITEquivalent (isIntegralLattice_oneParamToEuclidean Φ)
        (oneParamToEuclidean_inner_int Φ) Φ.coxRayWeight
        (Φ.picardToClassGroupHom p) (Φ.picardToClassGroupHom p')) := by
  let _ : TopologicalSpace (Φ.Ray → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray
  refine ⟨fun {p p'} hp hp' hvar ↦ ?_, fun {p p'} hp hp' hvar hno ↦ ?_,
    fun {S₀} hS₀ {p p'} hp hp' hpa hpb ↦ ?_⟩
  · exact type_one_wall_captures_type_one_variation hproj
      ((isAmplePicardClass_iff_mem_ampleCone hproj _).mp hp)
      ((isAmplePicardClass_iff_mem_ampleCone hproj _).mp hp')
      ((hasTypeOneVariation_congr (rAmpleHesselinkStratification_equivalent_diag hproj hp)
        (rAmpleHesselinkStratification_equivalent_diag hproj hp')).mpr hvar)
  · exact type_two_variation_crosses_type_two_walls hproj
      ((isAmplePicardClass_iff_mem_ampleCone hproj _).mp hp)
      ((isAmplePicardClass_iff_mem_ampleCone hproj _).mp hp')
      ((hasTypeTwoVariation_congr (rAmpleHesselinkStratification_equivalent_diag hproj hp)
        (rAmpleHesselinkStratification_equivalent_diag hproj hp')).mpr hvar) hno
  · exact (areRampleSITEquivalent_picardToReal_iff_areSITEquivalent hproj hp hp').mp
      (toric_vsit_decomposition_ample_cone hproj hS₀ hpa hpb)

/-- **Theorem A (`\label{thmA}`, §1.1 lines 143–156 & §5.3.2 Theorem 5.23)**: walls,
rationality, wall-crossing capture of type-one and type-two variations, semi-chamber
decomposition, open-cone structure, and constancy of Hesselink stratifications on each
semi-chamber (both for `ℝ`-ample classes and for integral ample Picard divisors). -/
theorem theorem_A {Φ : Fan i} (hproj : IsProjectiveToricFan Φ) :
    {H : Set (PicardReal Φ) | IsWall Φ H}.Finite ∧
    ((∀ H, IsTypeOneWall Φ H → ∃ (Z : Finset Φ.Ray) (ρ : Φ.Ray),
      H = (LinearMap.ker (wallTypeOneFunctional Φ Z ρ) : Set (PicardReal Φ)) ∩ ampleCone Φ ∧
      wallTypeOneFunctional Φ Z ρ ≠ 0 ∧
      Module.finrank ℝ (Submodule.span ℝ H) + 1 = Module.finrank ℝ (PicardReal Φ) ∧
      IsEmbeddedCodimOneSubmanifold Φ ⟨ampleCone Φ, isOpen_ampleCone Φ⟩ H ∧
      (∃ c : Φ.Ray → ℚ, ∀ (D : PicardReal Φ) (a : Φ.Ray → ℝ),
        picardToClassReal Φ D = ∑ ν : Φ.Ray, a ν • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ν) →
        (D ∈ H ↔ D ∈ ampleCone Φ ∧ ∑ ν : Φ.Ray, (c ν : ℝ) * a ν = 0))) ∧
     (∀ H', IsTypeTwoWall Φ H' → ∃ (Z₁ Z₂ : Finset Φ.Ray),
      let Q := wallQuadraticForm Φ Z₁ Z₂
      H' = {D : PicardReal Φ | Q D = 0} ∩ ampleCone Φ ∧ Q ≠ 0 ∧
      ((sigPos Q = 0 ∨ sigNeg Q = 0) →
        {D : PicardReal Φ | Q D = 0} = (Q.radical : Set (PicardReal Φ)) ∧
        Module.finrank ℝ (Submodule.span ℝ H') + 1 ≤ Module.finrank ℝ (PicardReal Φ)) ∧
      ((0 < sigPos Q ∧ 0 < sigNeg Q) →
        Module.finrank ℝ Q.radical + 2 ≤ Module.finrank ℝ (PicardReal Φ) ∧
        (H' \ (Q.radical : Set (PicardReal Φ))).Nonempty ∧
        IsEmbeddedCodimOneSubmanifold Φ ⟨(Q.radical : Set (PicardReal Φ))ᶜ,
          let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ)
          (Q.radical.isClosed_of_isModuleTopology).isOpen_compl⟩
          {D : PicardReal Φ | Q D = 0}) ∧
      (Φ.IsSimplicial → 0 < sigPos Q ∧ 0 < sigNeg Q) ∧
      (∃ c : Φ.Ray → Φ.Ray → ℚ, ∀ (D : PicardReal Φ) (a : Φ.Ray → ℝ),
        picardToClassReal Φ D = ∑ ν : Φ.Ray, a ν • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ν) →
        (D ∈ H' ↔ D ∈ ampleCone Φ ∧
          ∑ ν₁ : Φ.Ray, ∑ ν₂ : Φ.Ray, (c ν₁ ν₂ : ℝ) * (a ν₁ * a ν₂) = 0)))) ∧
    (∀ {D D' : PicardReal Φ} (hD : D ∈ ampleCone Φ) (hD' : D' ∈ ampleCone Φ),
      @Stratification.HasTypeOneVariation (Φ.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _
        (rAmpleHesselinkStratification Φ hproj D hD)
        (rAmpleHesselinkStratification Φ hproj D' hD') →
      ∃ H : Set (PicardReal Φ), IsTypeOneWall Φ H ∧ IntersectsProperly Φ H D D') ∧
    (∀ {D D' : PicardReal Φ} (hD : D ∈ ampleCone Φ) (hD' : D' ∈ ampleCone Φ),
      @Stratification.HasTypeTwoVariation (Φ.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _
        (rAmpleHesselinkStratification Φ hproj D hD)
        (rAmpleHesselinkStratification Φ hproj D' hD') →
      (∀ H : Set (PicardReal Φ), IsTypeOneWall Φ H → ¬ IntersectsProperly Φ H D D') →
      ∃ H : Set (PicardReal Φ), IsTypeTwoWall Φ H ∧ IntersectsProperly Φ H D D') ∧
    {S : Set (PicardReal Φ) | IsSemiChamber Φ S}.Finite ∧
    ampleCone Φ = (⋃₀ {H : Set (PicardReal Φ) | IsWall Φ H}) ∪
      (⋃₀ {S : Set (PicardReal Φ) | IsSemiChamber Φ S}) ∧
    (∀ S, IsSemiChamber Φ S →
      IsOpen S ∧ S.Nonempty ∧ S ⊆ ampleCone Φ ∧ ∀ c : ℝ, 0 < c → ∀ D ∈ S, c • D ∈ S) ∧
    (∀ {S₀ : Set (PicardReal Φ)} (hS₀ : IsSemiChamber Φ S₀) {D_a D_b : PicardReal Φ}
      (ha : D_a ∈ S₀) (hb : D_b ∈ S₀),
      AreRampleSITEquivalent Φ hproj (hS₀.subset_ampleCone ha) (hS₀.subset_ampleCone hb)) ∧
    (∀ {p p' : Φ.ToricPicardGroup}, IsAmplePicardClass Φ p → IsAmplePicardClass Φ p' →
      @Stratification.HasTypeOneVariation (Φ.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _
        (diagHesselinkStratification (isIntegralLattice_oneParamToEuclidean Φ)
          (oneParamToEuclidean_inner_int Φ) Φ.coxRayWeight (Φ.picardToClassGroupHom p))
        (diagHesselinkStratification (isIntegralLattice_oneParamToEuclidean Φ)
          (oneParamToEuclidean_inner_int Φ) Φ.coxRayWeight (Φ.picardToClassGroupHom p')) →
      ∃ H : Set (PicardReal Φ), IsTypeOneWall Φ H ∧
        IntersectsProperly Φ H (picardToReal Φ p) (picardToReal Φ p')) ∧
    (∀ {p p' : Φ.ToricPicardGroup}, IsAmplePicardClass Φ p → IsAmplePicardClass Φ p' →
      @Stratification.HasTypeTwoVariation (Φ.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _
        (diagHesselinkStratification (isIntegralLattice_oneParamToEuclidean Φ)
          (oneParamToEuclidean_inner_int Φ) Φ.coxRayWeight (Φ.picardToClassGroupHom p))
        (diagHesselinkStratification (isIntegralLattice_oneParamToEuclidean Φ)
          (oneParamToEuclidean_inner_int Φ) Φ.coxRayWeight (Φ.picardToClassGroupHom p')) →
      (∀ H : Set (PicardReal Φ), IsTypeOneWall Φ H →
        ¬ IntersectsProperly Φ H (picardToReal Φ p) (picardToReal Φ p')) →
      ∃ H : Set (PicardReal Φ), IsTypeTwoWall Φ H ∧
        IntersectsProperly Φ H (picardToReal Φ p) (picardToReal Φ p')) ∧
    (∀ {S₀ : Set (PicardReal Φ)}, IsSemiChamber Φ S₀ →
      ∀ {p p' : Φ.ToricPicardGroup}, IsAmplePicardClass Φ p → IsAmplePicardClass Φ p' →
      picardToReal Φ p ∈ S₀ → picardToReal Φ p' ∈ S₀ →
      AreSITEquivalent (isIntegralLattice_oneParamToEuclidean Φ)
        (oneParamToEuclidean_inner_int Φ) Φ.coxRayWeight
        (Φ.picardToClassGroupHom p) (Φ.picardToClassGroupHom p')) :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := theorem_5_23 hproj
  let ⟨h9, h10, h11⟩ := theorem_A_ample hproj
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

end MainTheoremA

end Papers.arxiv_2102_02686
