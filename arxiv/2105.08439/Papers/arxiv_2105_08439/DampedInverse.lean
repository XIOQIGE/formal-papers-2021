module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Kalosha, Alexander Zuyev, "Asymptotic
   Stabilization of a Flexible Beam with an Attached Mass", arXiv:2105.08439,
   https://arxiv.org/abs/2105.08439, DOI: https://doi.org/10.1007/s11253-022-02012-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08439.Defs
public import Papers.arxiv_2105_08439.IntegrationByParts
public import Papers.arxiv_2105_08439.InverseOperator
public import Papers.arxiv_2105_08439.Operators
public import Papers.arxiv_2105_08439.StateSpace

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Closed-Loop Bounded Inverse `\tilde{A}⁻¹` and Closedness of `\tilde{A}` (Lemma 1)

This module constructs the bounded linear inverse `dampedBeamInvCLM : X₀ →L[ℝ] X₀` (`\tilde{A}⁻¹`)
of the closed-loop beam-shaker operator `\tilde{A} = A + K` via Fredholm index-`0` invertibility
of the finite-rank perturbation `I + K A⁻¹`, and deduces closedness of `\tilde{A}` in `X₀ × X₀`
(`arXiv:2105.08439`, Lemma 1, ``).

## Main declarations

* `Papers.arxiv_2105_08439.dampedBeamInvCLM`: bounded linear inverse `\tilde{A}⁻¹ : X₀ →L[ℝ] X₀`.
* `Papers.arxiv_2105_08439.dampedBeamInvCLM_mem_domain`,
  `Papers.arxiv_2105_08439.dampedBeamOp_dampedBeamInvCLM`,
  `Papers.arxiv_2105_08439.dampedBeamInvCLM_dampedBeamOp`,
  `Papers.arxiv_2105_08439.dampedBeamOp_bijective`: domain mapping and bijectivity of `\tilde{A}`.
* `Papers.arxiv_2105_08439.isClosed_graph_dampedBeamOp`: Lemma 1 (``), closedness of
  the graph of `\tilde{A}` in `X₀ × X₀`.

## Source correspondence

* `Asymptotic.tex`:
  * Lemma 1 (``, `lines 230–319`): `dampedBeamInvCLM`, `dampedBeamOp_bijective`,
    `isClosed_graph_dampedBeamOp`.

## Formalization Notes

None.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2105_08439

open TauCeti

public section

/-! ### Section 1: Finite-rank Fredholm invertibility of `I + K A⁻¹` and Lemma 1 -/

section DampedInverse

variable {k : ℕ} (P : BeamShaker k)

private def feedbackForceBasisVec : BeamStateSpace P :=
  ⟨⟨0, 0, 0, 1⟩, (mem_compatibilitySubmodule_iff P _).mpr (by simp [map_zero])⟩

private def feedbackActuatorBasisVec (j : Fin k) : BeamStateSpace P :=
  ⟨⟨0, P.secondDerivLp j, 0, 0⟩, (mem_compatibilitySubmodule_iff P _).mpr (by simp [map_zero])⟩

private def feedbackComposeInvCLM : BeamStateSpace P →L[ℝ] BeamStateSpace P :=
  (beamFeedbackCLM P).comp (undampedBeamInvCLM P)

private lemma sum_ambient_u (s : Finset (Fin k)) (f : Fin k → BeamAmbientSpace P) :
    (∑ j ∈ s, f j).u = ∑ j ∈ s, (f j).u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_ambient_v (s : Finset (Fin k)) (f : Fin k → BeamAmbientSpace P) :
    (∑ j ∈ s, f j).v = ∑ j ∈ s, (f j).v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_ambient_p (s : Finset (Fin k)) (f : Fin k → BeamAmbientSpace P) :
    (∑ j ∈ s, f j).p = ∑ j ∈ s, (f j).p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_ambient_q (s : Finset (Fin k)) (f : Fin k → BeamAmbientSpace P) :
    (∑ j ∈ s, f j).q = ∑ j ∈ s, (f j).q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem hasFiniteRange_feedbackComposeInvCLM :
    (feedbackComposeInvCLM P : BeamStateSpace P →ₗ[ℝ] BeamStateSpace P).HasFiniteRange := by
  let S : Set (BeamStateSpace P) :=
    {feedbackForceBasisVec P} ∪ Set.range (feedbackActuatorBasisVec P)
  have hS_fin : S.Finite := (Set.finite_singleton _).union (Set.finite_range _)
  have hrange_le : LinearMap.range (feedbackComposeInvCLM P :
      BeamStateSpace P →ₗ[ℝ] BeamStateSpace P) ≤ Submodule.span ℝ S := by
    rintro _ ⟨η, rfl⟩
    let ξ := undampedBeamInvCLM P η
    have hfb : (feedbackComposeInvCLM P η).1 = (beamFeedbackCLM P ξ).1 := rfl
    have hdecomp : feedbackComposeInvCLM P η =
        (-(P.alpha0 / P.m) * ξ.1.q) • feedbackForceBasisVec P +
          ∑ j : Fin k, (-(P.alpha j / P.rho) *
            ∫ x in Ioo 0 P.l, P.secondDeriv j x * ξ.1.v x) • feedbackActuatorBasisVec P j := by
      apply Subtype.ext
      apply BeamAmbientSpace.ext
      · rw [hfb, beamFeedbackCLM_apply_u, Submodule.coe_add, BeamAmbientSpace.u_add,
          Submodule.coe_smul, BeamAmbientSpace.u_smul, Submodule.coe_sum, sum_ambient_u]
        simp [feedbackForceBasisVec, feedbackActuatorBasisVec]
      · rw [hfb, beamFeedbackCLM_apply_v, Submodule.coe_add, BeamAmbientSpace.v_add,
          Submodule.coe_smul, BeamAmbientSpace.v_smul, Submodule.coe_sum, sum_ambient_v]
        simp [feedbackForceBasisVec, feedbackActuatorBasisVec]
      · rw [hfb, beamFeedbackCLM_apply_p, Submodule.coe_add, BeamAmbientSpace.p_add,
          Submodule.coe_smul, BeamAmbientSpace.p_smul, Submodule.coe_sum, sum_ambient_p]
        simp [feedbackForceBasisVec, feedbackActuatorBasisVec]
      · rw [hfb, beamFeedbackCLM_apply_q, Submodule.coe_add, BeamAmbientSpace.q_add,
          Submodule.coe_smul, BeamAmbientSpace.q_smul, Submodule.coe_sum, sum_ambient_q]
        simp [feedbackForceBasisVec, feedbackActuatorBasisVec]
    change feedbackComposeInvCLM P η ∈ Submodule.span ℝ S
    rw [hdecomp]
    refine Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩)))
  have hspan_fd : FiniteDimensional ℝ (Submodule.span ℝ S) :=
    FiniteDimensional.span_of_finite ℝ hS_fin
  exact (Submodule.fg_iff_finiteDimensional _).mpr (Submodule.finiteDimensional_of_le hrange_le)

private theorem isInvertible_one_add_feedbackComposeInvCLM :
    (1 + feedbackComposeInvCLM P).IsInvertible := by
  have hcomp : IsCompactOperator (feedbackComposeInvCLM P) :=
    (hasFiniteRange_feedbackComposeInvCLM P).isCompactOperator
  have hfred : (1 + feedbackComposeInvCLM P).IsFredholm := TauCeti.isFredholm_one_add hcomp
  have hidx : (1 + feedbackComposeInvCLM P).index = 0 :=
    ContinuousLinearMap.index_one_add_eq_zero hcomp
  refine hfred.isInvertible_of_injective_of_index_eq_zero ?_ hidx
  intro y₁ y₂ hy
  let y := y₁ - y₂
  have hy0 : (1 + feedbackComposeInvCLM P) y = 0 := by
    dsimp only [y]
    rw [map_sub, hy, sub_self]
  let ξ : (dampedBeamOp P).domain :=
    ⟨undampedBeamInvCLM P y, (dampedBeamOp_domain P).symm ▸ undampedBeamInvCLM_mem_domain P y⟩
  have hd : dampedBeamOp P ξ = 0 := by
    rw [dampedBeamOp_apply P ξ]
    have hA : undampedBeamOp P (toUndampedDomain P ξ) = y :=
      undampedBeamOp_undampedBeamInvCLM P y
    rw [hA, add_comm]
    exact hy0
  have hξ0 : ξ = 0 := dampedBeamOp_injective P (hd.trans (dampedBeamOp P).map_zero.symm)
  have hinv0 : undampedBeamInvCLM P y = 0 := congrArg Subtype.val hξ0
  have hy_eq := undampedBeamOp_undampedBeamInvCLM P y
  have hdom : (⟨undampedBeamInvCLM P y,
      (undampedBeamOp_domain P).symm ▸ undampedBeamInvCLM_mem_domain P y⟩ :
      (undampedBeamOp P).domain) = 0 := Subtype.ext hinv0
  rw [hdom, (undampedBeamOp P).map_zero] at hy_eq
  exact sub_eq_zero.mp hy_eq.symm

/-- Bounded linear inverse `\tilde{A}⁻¹ : X₀ →L[ℝ] X₀` of the closed-loop operator `\tilde{A}`. -/
def dampedBeamInvCLM : BeamStateSpace P →L[ℝ] BeamStateSpace P :=
  (undampedBeamInvCLM P).comp
    ((isInvertible_one_add_feedbackComposeInvCLM P).choose.symm :
      BeamStateSpace P ≃L[ℝ] BeamStateSpace P).toContinuousLinearMap

/-- Every vector `\tilde{A}⁻¹ η` lies in `beamDomain P = D(\tilde{A})`. -/
theorem dampedBeamInvCLM_mem_domain (η : BeamStateSpace P) :
    dampedBeamInvCLM P η ∈ beamDomain P :=
  undampedBeamInvCLM_mem_domain P _

/-- Right-inverse property `\tilde{A} (\tilde{A}⁻¹ η) = η` for all `η ∈ X₀`. -/
theorem dampedBeamOp_dampedBeamInvCLM (η : BeamStateSpace P) :
    dampedBeamOp P ⟨dampedBeamInvCLM P η,
      (dampedBeamOp_domain P).symm ▸ dampedBeamInvCLM_mem_domain P η⟩ = η := by
  let e := (isInvertible_one_add_feedbackComposeInvCLM P).choose
  have he : (e : BeamStateSpace P →L[ℝ] BeamStateSpace P) = 1 + feedbackComposeInvCLM P :=
    (isInvertible_one_add_feedbackComposeInvCLM P).choose_spec
  let ξ : (dampedBeamOp P).domain :=
    ⟨dampedBeamInvCLM P η, (dampedBeamOp_domain P).symm ▸ dampedBeamInvCLM_mem_domain P η⟩
  change dampedBeamOp P ξ = η
  rw [dampedBeamOp_apply P ξ]
  have hA : undampedBeamOp P (toUndampedDomain P ξ) = e.symm η :=
    undampedBeamOp_undampedBeamInvCLM P (e.symm η)
  rw [hA, add_comm]
  change (1 + feedbackComposeInvCLM P) (e.symm η) = η
  rw [← he]
  exact e.apply_symm_apply η

/-- Left-inverse property `\tilde{A}⁻¹ (\tilde{A} ξ) = ξ` for all `ξ ∈ D(\tilde{A})`. -/
theorem dampedBeamInvCLM_dampedBeamOp (ξ : (dampedBeamOp P).domain) :
    dampedBeamInvCLM P (dampedBeamOp P ξ) = (ξ : BeamStateSpace P) := by
  have hright := dampedBeamOp_dampedBeamInvCLM P (dampedBeamOp P ξ)
  exact congrArg Subtype.val (dampedBeamOp_injective P hright)

/-- Factorization `\tilde{A}⁻¹ = A⁻¹ ∘ (I - K \tilde{A}⁻¹)` for compactness transfer from
`A⁻¹` to `\tilde{A}⁻¹`. -/
theorem dampedBeamInvCLM_eq_undamped_comp :
    dampedBeamInvCLM P = (undampedBeamInvCLM P).comp
      (ContinuousLinearMap.id ℝ (BeamStateSpace P) -
        (beamFeedbackCLM P).comp (dampedBeamInvCLM P)) := by
  apply ContinuousLinearMap.ext
  intro η
  have h1 : undampedBeamOp P ⟨dampedBeamInvCLM P η,
      (undampedBeamOp_domain P).symm ▸ dampedBeamInvCLM_mem_domain P η⟩ =
      η - beamFeedbackCLM P (dampedBeamInvCLM P η) := by
    let ξ : (dampedBeamOp P).domain :=
      ⟨dampedBeamInvCLM P η, (dampedBeamOp_domain P).symm ▸ dampedBeamInvCLM_mem_domain P η⟩
    have hd := dampedBeamOp_dampedBeamInvCLM P η
    change dampedBeamOp P ξ = η at hd
    rw [dampedBeamOp_apply P ξ] at hd
    exact eq_sub_of_add_eq' hd
  have h2 := congrArg (undampedBeamInvCLM P) h1
  rw [undampedBeamInvCLM_undampedBeamOp] at h2
  exact h2

/-- **Lemma 1 (``, bijectivity form):** `\tilde{A} : D(\tilde{A}) → X₀` is
bijective with bounded inverse `dampedBeamInvCLM P`. -/
theorem dampedBeamOp_bijective : Function.Bijective (dampedBeamOp P) :=
  ⟨dampedBeamOp_injective P, fun η ↦ ⟨⟨dampedBeamInvCLM P η,
    (dampedBeamOp_domain P).symm ▸ dampedBeamInvCLM_mem_domain P η⟩,
    dampedBeamOp_dampedBeamInvCLM P η⟩⟩

/-- **Lemma 1 (``):** The closed-loop differential operator
`\tilde{A} : D(\tilde{A}) → X₀` has closed graph in `X₀ × X₀`. -/
theorem isClosed_graph_dampedBeamOp :
    IsClosed {p : BeamStateSpace P × BeamStateSpace P |
      ∃ h : p.1 ∈ (dampedBeamOp P).domain, dampedBeamOp P ⟨p.1, h⟩ = p.2} := by
  have heq : {p : BeamStateSpace P × BeamStateSpace P |
      ∃ h : p.1 ∈ (dampedBeamOp P).domain, dampedBeamOp P ⟨p.1, h⟩ = p.2} =
      {p : BeamStateSpace P × BeamStateSpace P | dampedBeamInvCLM P p.2 = p.1} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hxy⟩
      rw [← hxy]
      exact dampedBeamInvCLM_dampedBeamOp P ⟨x, hx⟩
    · intro hxy
      refine ⟨(dampedBeamOp_domain P).symm ▸ hxy ▸ dampedBeamInvCLM_mem_domain P y, ?_⟩
      have h := dampedBeamOp_dampedBeamInvCLM P y
      have hdom : (⟨x, (dampedBeamOp_domain P).symm ▸ hxy ▸ dampedBeamInvCLM_mem_domain P y⟩ :
          (dampedBeamOp P).domain) =
          ⟨dampedBeamInvCLM P y, (dampedBeamOp_domain P).symm ▸
            dampedBeamInvCLM_mem_domain P y⟩ := Subtype.ext hxy.symm
      rw [hdom]; exact h
  rw [heq]
  exact isClosed_eq ((dampedBeamInvCLM P).continuous.comp continuous_snd) continuous_fst

end DampedInverse

end

end Papers.arxiv_2105_08439

end
