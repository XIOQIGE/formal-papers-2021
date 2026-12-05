module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gane Samb Lo, Mohammad Ahsanullah, and
   Aladji Babacar Niang, "Simultaneous Joint Lower and Upper record values Probability Laws for
   Absolutely Continuous or Discrete Data", arXiv:2109.04577 (v1),
   https://arxiv.org/abs/2109.04577.
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Mathlib.Logic.Equiv.Nat
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2109_04577.DiscreteJointLaws
public import Papers.arxiv_2109_04577.DiscreteMarginals

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Probability.Independence.InfinitePi

/-!
# Discrete Joint Lower and Upper Record Marginal Probability Laws

For an independent and identically distributed real sequence `Y : ℕ → Ω → ℝ` with discrete common
law `p.toMeasure` (`p : PMF ℝ`), this module combines the simultaneous discrete joint record laws
for `jointRecordVec2` and `jointRecordVec3` with the `tsum` marginalization identities to establish
the exact probability mass laws `P.real {ω | ... = ...} = discrete*PMF p ...` and total-mass
normalizations (`HasSum · 1`) for all six sub-vectors of simultaneous discrete lower and upper
record values, both on the finite-record event and almost surely when record times are finite.

In addition, we construct an explicit bilateral integer-supported probability mass function
`bilateralIntPMF : PMF ℝ` supported on `Set.range (Int.cast : ℤ → ℝ)` and prove on the canonical
infinite product probability space `Ω = ℕ → ℝ` with `P = Measure.infinitePi (fun _ ↦ ...)` that
all hypotheses of the discrete joint laws and corollaries are simultaneously satisfied with
strictly positive joint and marginal probability masses at concrete integer tuples under standard
Lean axioms.

## Main declarations

- `probReal_mem_and_fst_symm_eq_tsum`, `probReal_fst_symm_eq_tsum`: countable-fiber marginalization
  of real-valued probabilities along product equivalences.
- `probReal_initial_upperRecordVal_one_eq_of_lt_top`,
  `probReal_initial_upperRecordVal_one_eq_discreteInitialUpper2PMF`,
  `hasSum_discreteInitialUpper2PMF`,
  `probReal_lowerRecordVal_one_upperRecordVal_one_eq_of_lt_top`,
  `probReal_lowerRecordVal_one_upperRecordVal_one_eq_discreteLower2Upper2PMF`,
  `hasSum_discreteLower2Upper2PMF`.
- `probReal_initial_upperRecordVal_one_two_eq_of_lt_top`,
  `probReal_initial_upperRecordVal_one_two_eq_discreteInitialUpper2Upper3PMF`,
  `hasSum_discreteInitialUpper2Upper3PMF`,
  `probReal_lowerRecordVal_one_upperRecordVal_one_eq_of_two_lt_top`,
  `probReal_lowerRecordVal_one_upperRecordVal_two_eq_of_lt_top`,
  `probReal_lowerRecordVal_one_upperRecordVal_two_eq_discreteLower2Upper3PMF`,
  `hasSum_discreteLower2Upper3PMF`,
  `probReal_lowerRecordVal_two_upperRecordVal_one_eq_of_lt_top`,
  `probReal_lowerRecordVal_two_upperRecordVal_one_eq_discreteLower3Upper2PMF`,
  `hasSum_discreteLower3Upper2PMF`,
  `probReal_lowerRecordVal_two_upperRecordVal_two_eq_of_lt_top`,
  `probReal_lowerRecordVal_two_upperRecordVal_two_eq_discreteLower3Upper3PMF`,
  `hasSum_discreteLower3Upper3PMF`.
- `bilateralIntPMF`, `bilateralIntPMF_apply`, `bilateralIntPMF_intCast`, `support_bilateralIntPMF`,
  `bilateralIntPMF_of_notMem_range`, `intCast_mem_support_bilateralIntPMF`,
  `forall_support_bilateralIntPMF_cdf_lt_one`, `forall_support_bilateralIntPMF_strictCdf_pos`,
  `discreteJointRecordPMF2_bilateralIntPMF_pos`, `discreteJointRecordPMF3_bilateralIntPMF_pos`,
  `discreteMarginalPMFs_bilateralIntPMF_pos`, `bilateralInt_infinitePi_iid_finite_records`,
  `exists_discrete_iid_with_finite_records_and_pos_pmf`.

## Source correspondence

- Section 3.1.2 `(i)` and Corollary 5:
  `probReal_initial_upperRecordVal_one_eq_of_lt_top`,
  `probReal_initial_upperRecordVal_one_eq_discreteInitialUpper2PMF`,
  `hasSum_discreteInitialUpper2PMF`,
  `probReal_lowerRecordVal_one_upperRecordVal_one_eq_of_lt_top`,
  `probReal_lowerRecordVal_one_upperRecordVal_one_eq_discreteLower2Upper2PMF`,
  `hasSum_discreteLower2Upper2PMF`.
- Section 3.2.2 `(i)`–`(ii)`:
  `probReal_initial_upperRecordVal_one_two_eq_of_lt_top`,
  `probReal_initial_upperRecordVal_one_two_eq_discreteInitialUpper2Upper3PMF`,
  `hasSum_discreteInitialUpper2Upper3PMF`,
  `probReal_lowerRecordVal_one_upperRecordVal_one_eq_of_two_lt_top`.
- Corollaries 6–8:
  `probReal_lowerRecordVal_one_upperRecordVal_two_eq_of_lt_top`,
  `probReal_lowerRecordVal_one_upperRecordVal_two_eq_discreteLower2Upper3PMF`,
  `hasSum_discreteLower2Upper3PMF`,
  `probReal_lowerRecordVal_two_upperRecordVal_one_eq_of_lt_top`,
  `probReal_lowerRecordVal_two_upperRecordVal_one_eq_discreteLower3Upper2PMF`,
  `hasSum_discreteLower3Upper2PMF`,
  `probReal_lowerRecordVal_two_upperRecordVal_two_eq_of_lt_top`,
  `probReal_lowerRecordVal_two_upperRecordVal_two_eq_discreteLower3Upper3PMF`,
  `hasSum_discreteLower3Upper3PMF`.
- Intended-domain non-vacuity for Propositions 3–4 and Corollaries 5–8:
  `bilateralIntPMF`, `support_bilateralIntPMF`, `forall_support_bilateralIntPMF_cdf_lt_one`,
  `forall_support_bilateralIntPMF_strictCdf_pos`, `bilateralInt_infinitePi_iid_finite_records`,
  `exists_discrete_iid_with_finite_records_and_pos_pmf`.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_04577

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Countable-Fiber Marginalization Along Product Equivalences -/

section CountableFiberMarginalization

/-- Countable-fiber marginalization of real-valued probabilities along a product equivalence
`e : α × β ≃ E` for a measurable random variable `Z : Ω → E` almost surely taking values in a
countable set `S ⊆ E` on a measurable event `F`. -/
theorem probReal_mem_and_fst_symm_eq_tsum
    {Ω E α β : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Set Ω} (hFm : MeasurableSet F)
    {Z : Ω → E} (hZm : Measurable Z) {S : Set E} (hSc : S.Countable)
    (hae : ∀ᵐ ω ∂P, ω ∈ F → Z ω ∈ S) (e : α × β ≃ E) (a : α) :
    P.real {ω | ω ∈ F ∧ (e.symm (Z ω)).1 = a} =
      ∑' b : β, P.real {ω | ω ∈ F ∧ Z ω = e (a, b)} := by
  let T : Set β := {b : β | e (a, b) ∈ S}
  have hinj : Injective (fun b : β ↦ e (a, b)) :=
    fun b₁ b₂ h ↦ (Prod.mk.inj (e.injective h)).2
  have hTc : T.Countable := hSc.preimage hinj
  have hcnt : Countable T := hTc.to_subtype
  let A : T → Set Ω := fun q ↦ {ω | ω ∈ F ∧ Z ω = e (a, q.1)}
  have hAm (q : T) : MeasurableSet (A q) := hFm.inter (hZm (measurableSet_singleton _))
  have hAdis : Pairwise (Disjoint on A) := fun q₁ q₂ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (Subtype.ext (hinj (h₁.2.symm.trans h₂.2)))
  have hcongr : {ω | ω ∈ F ∧ (e.symm (Z ω)).1 = a} =ᵐ[P] ⋃ q : T, A q := by
    filter_upwards [hae] with ω hω
    simp only [A, mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨hF, ha_eq⟩ ↦ ?_, fun ⟨_, hF, hZ⟩ ↦ ⟨hF, by rw [hZ, e.symm_apply_apply]⟩⟩
    have heZ : e (a, (e.symm (Z ω)).2) = Z ω := by
      rw [← ha_eq, Prod.mk.eta, e.apply_symm_apply]
    have hbT : (e.symm (Z ω)).2 ∈ T := by
      change e (a, (e.symm (Z ω)).2) ∈ S; rw [heZ]; exact hω hF
    exact ⟨⟨(e.symm (Z ω)).2, hbT⟩, hF, heZ.symm⟩
  have hsupp : Function.support (fun b : β ↦ P.real {ω | ω ∈ F ∧ Z ω = e (a, b)}) ⊆ T := by
    intro b hb
    by_contra hbT
    apply hb
    have hnot : ∀ᵐ ω ∂P, ω ∉ {ω | ω ∈ F ∧ Z ω = e (a, b)} :=
      hae.mono fun ω hω ⟨hF, hZ⟩ ↦ hbT (show e (a, b) ∈ S from hZ ▸ hω hF)
    have h0 : P {ω | ω ∈ F ∧ Z ω = e (a, b)} = 0 := by simpa [ae_iff] using hnot
    dsimp only
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  rw [measureReal_congr hcongr, measureReal_def, measure_iUnion hAdis hAm,
    ENNReal.tsum_toReal_eq fun q ↦ measure_ne_top P (A q)]
  simp_rw [← measureReal_def]
  exact tsum_subtype_eq_of_support_subset hsupp

/-- Countable-fiber marginalization of `P.real {ω | (e.symm (Z ω)).1 = a}` over `β` when a
measurable random variable `Z : Ω → E` almost surely takes values in a countable set `S ⊆ E`. -/
theorem probReal_fst_symm_eq_tsum
    {Ω E α β : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → E} (hZm : Measurable Z)
    {S : Set E} (hSc : S.Countable) (hae : ∀ᵐ ω ∂P, Z ω ∈ S) (e : α × β ≃ E) (a : α) :
    P.real {ω | (e.symm (Z ω)).1 = a} = ∑' b : β, P.real {ω | Z ω = e (a, b)} := by
  simpa using probReal_mem_and_fst_symm_eq_tsum MeasurableSet.univ hZm hSc
    (hae.mono fun _ h _ ↦ h) e a

private lemma exists_measurable_iIndepFun_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ} {μ : Measure ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    ∃ Y' : ℕ → Ω → ℝ, (∀ n, Measurable (Y' n)) ∧ iIndepFun Y' P ∧
      (∀ n, HasLaw (Y' n) μ P) ∧ (∀ᵐ ω ∂P, ∀ n, Y n ω = Y' n ω) :=
  ⟨fun n ↦ (hlaw n).aemeasurable.mk (Y n), fun n ↦ (hlaw n).aemeasurable.measurable_mk,
    hindep.congr fun n ↦ (hlaw n).aemeasurable.ae_eq_mk,
    fun n ↦ (hlaw n).congr (hlaw n).aemeasurable.ae_eq_mk.symm,
    ae_all_iff.mpr fun n ↦ (hlaw n).aemeasurable.ae_eq_mk⟩

private lemma ae_forall_mem_support_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ} {p : PMF ℝ}
    (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P) : ∀ᵐ ω ∂P, ∀ n : ℕ, Y n ω ∈ p.support := by
  refine ae_all_iff.mpr fun n ↦ ?_
  have hsc : MeasurableSet (p.support)ᶜ := p.support_countable.measurableSet.compl
  rw [ae_iff]; change P ((Y n) ⁻¹' (p.support)ᶜ) = 0
  rw [← Measure.map_apply_of_aemeasurable (hlaw n).aemeasurable hsc, (hlaw n).map_eq]
  exact (p.toMeasure_apply_eq_zero_iff hsc).mpr disjoint_compl_right

private lemma probReal_jointRecordVec2_marginal_of_lt_top
    {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {p : PMF ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (e : α × β ≃ ℝ × ℝ × ℝ) (a : α) :
    P.real {ω | upperRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
      (e.symm (jointRecordVec2 (fun m ↦ Y m ω))).1 = a} =
    ∑' b : β, discreteJointRecordPMF2 p (e (a, b)).1 (e (a, b)).2.1 (e (a, b)).2.2 := by
  obtain ⟨Y', hY'm, hindep', hlaw', hae⟩ := exists_measurable_iIndepFun_hasLaw hindep hlaw
  let F' : Set Ω := {ω | upperRecordTime (fun m ↦ Y' m ω) 1 < ⊤ ∧
    lowerRecordTime (fun m ↦ Y' m ω) 1 < ⊤}
  have hF'm : MeasurableSet F' :=
    (measurableSet_upperRecordTime_lt_top hY'm 1).inter
      (measurableSet_lowerRecordTime_lt_top hY'm 1)
  have hcongr : {ω | upperRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
        lowerRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
        (e.symm (jointRecordVec2 (fun m ↦ Y m ω))).1 = a} =ᵐ[P]
      {ω | ω ∈ F' ∧ (e.symm (jointRecordVec2 (fun m ↦ Y' m ω))).1 = a} :=
    hae.mono fun ω hω ↦ by simp [F', funext hω, and_assoc]
  have hae_S : ∀ᵐ ω ∂P, ω ∈ F' →
      jointRecordVec2 (fun m ↦ Y' m ω) ∈ p.support ×ˢ p.support ×ˢ p.support := by
    filter_upwards [ae_forall_mem_support_of_hasLaw hlaw'] with ω hωs ⟨hu, hl⟩
    obtain ⟨mu, hmu⟩ := ENat.ne_top_iff_exists.mp hu.ne
    obtain ⟨ml, hml⟩ := ENat.ne_top_iff_exists.mp hl.ne
    rw [jointRecordVec2_def]
    exact ⟨hωs 0, (lowerRecordVal_of_eq_coe hml.symm).symm ▸ hωs ml,
      (upperRecordVal_of_eq_coe hmu.symm).symm ▸ hωs mu⟩
  rw [measureReal_congr hcongr, probReal_mem_and_fst_symm_eq_tsum hF'm
    (measurable_jointRecordVec2 hY'm)
    (p.support_countable.prod (p.support_countable.prod p.support_countable)) hae_S e a]
  refine tsum_congr fun b ↦ ?_
  simpa only [F', mem_ofPred_eq, and_assoc] using
    probReal_jointRecordVec2_eq_of_lt_top hindep' hlaw'
      (e (a, b)).1 (e (a, b)).2.1 (e (a, b)).2.2

private lemma probReal_jointRecordVec3_marginal_of_lt_top
    {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {p : PMF ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (e : α × β ≃ ℝ × ℝ × ℝ × ℝ × ℝ) (a : α) :
    P.real {ω | upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      (e.symm (jointRecordVec3 (fun m ↦ Y m ω))).1 = a} =
    ∑' b : β, discreteJointRecordPMF3 p (e (a, b)).1 (e (a, b)).2.1
      (e (a, b)).2.2.1 (e (a, b)).2.2.2.1 (e (a, b)).2.2.2.2 := by
  obtain ⟨Y', hY'm, hindep', hlaw', hae⟩ := exists_measurable_iIndepFun_hasLaw hindep hlaw
  let F' : Set Ω := {ω | upperRecordTime (fun m ↦ Y' m ω) 2 < ⊤ ∧
    lowerRecordTime (fun m ↦ Y' m ω) 2 < ⊤}
  have hF'm : MeasurableSet F' :=
    (measurableSet_upperRecordTime_lt_top hY'm 2).inter
      (measurableSet_lowerRecordTime_lt_top hY'm 2)
  have hcongr : {ω | upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
        lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
        (e.symm (jointRecordVec3 (fun m ↦ Y m ω))).1 = a} =ᵐ[P]
      {ω | ω ∈ F' ∧ (e.symm (jointRecordVec3 (fun m ↦ Y' m ω))).1 = a} :=
    hae.mono fun ω hω ↦ by simp [F', funext hω, and_assoc]
  have hae_S : ∀ᵐ ω ∂P, ω ∈ F' →
      jointRecordVec3 (fun m ↦ Y' m ω) ∈
        p.support ×ˢ p.support ×ˢ p.support ×ˢ p.support ×ˢ p.support := by
    filter_upwards [ae_forall_mem_support_of_hasLaw hlaw'] with ω hωs ⟨hu₂, hl₂⟩
    obtain ⟨mu₁, hmu₁⟩ := ENat.ne_top_iff_exists.mp
      (upperRecordTime_lt_top_of_le (by decide : 1 ≤ 2) hu₂).ne
    obtain ⟨mu₂, hmu₂⟩ := ENat.ne_top_iff_exists.mp hu₂.ne
    obtain ⟨ml₁, hml₁⟩ := ENat.ne_top_iff_exists.mp
      (lowerRecordTime_lt_top_of_le (by decide : 1 ≤ 2) hl₂).ne
    obtain ⟨ml₂, hml₂⟩ := ENat.ne_top_iff_exists.mp hl₂.ne
    rw [jointRecordVec3_def]
    exact ⟨hωs 0, (lowerRecordVal_of_eq_coe hml₁.symm).symm ▸ hωs ml₁,
      (lowerRecordVal_of_eq_coe hml₂.symm).symm ▸ hωs ml₂,
      (upperRecordVal_of_eq_coe hmu₁.symm).symm ▸ hωs mu₁,
      (upperRecordVal_of_eq_coe hmu₂.symm).symm ▸ hωs mu₂⟩
  rw [measureReal_congr hcongr, probReal_mem_and_fst_symm_eq_tsum hF'm
    (measurable_jointRecordVec3 hY'm)
    (p.support_countable.prod (p.support_countable.prod
      (p.support_countable.prod (p.support_countable.prod p.support_countable)))) hae_S e a]
  refine tsum_congr fun b ↦ ?_
  simpa only [F', mem_ofPred_eq, and_assoc] using
    probReal_jointRecordVec3_eq_of_lt_top hindep' hlaw'
      (e (a, b)).1 (e (a, b)).2.1 (e (a, b)).2.2.1 (e (a, b)).2.2.2.1 (e (a, b)).2.2.2.2

private lemma hasSum_marginal_of_equiv {E α β : Type*} {f : E → ℝ} {g : α → ℝ}
    (hf : HasSum f 1) (e : α × β ≃ E) (hsum : ∀ a, Summable (fun b ↦ f (e (a, b))))
    (htsum : ∀ a, (∑' b, f (e (a, b))) = g a) : HasSum g 1 :=
  (e.hasSum_iff.mpr hf).prod_fiberwise fun a ↦ (hsum a).hasSum_iff.mpr (htsum a)

private def equivInitialUpper2 : (ℝ × ℝ) × ℝ ≃ ℝ × ℝ × ℝ where
  toFun q := (q.1.1, q.2, q.1.2)
  invFun z := ((z.1, z.2.2), z.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private def equivLower2Upper2 : (ℝ × ℝ) × ℝ ≃ ℝ × ℝ × ℝ where
  toFun q := (q.2, q.1.1, q.1.2)
  invFun z := ((z.2.1, z.2.2), z.1)
  left_inv _ := rfl
  right_inv _ := rfl

private def equivInitialUpper2Upper3 : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ≃ ℝ × ℝ × ℝ × ℝ × ℝ where
  toFun q := (q.1.1, q.2.1, q.2.2, q.1.2.1, q.1.2.2)
  invFun z := ((z.1, z.2.2.2.1, z.2.2.2.2), (z.2.1, z.2.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

private def equivLower2Upper2From3 : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ≃ ℝ × ℝ × ℝ × ℝ × ℝ where
  toFun q := (q.2.1, q.1.1, q.2.2.1, q.1.2, q.2.2.2)
  invFun z := ((z.2.1, z.2.2.2.1), (z.1, z.2.2.1, z.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def equivLower2Upper3 : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ≃ ℝ × ℝ × ℝ × ℝ × ℝ where
  toFun q := (q.2.1, q.1.1, q.2.2.1, q.2.2.2, q.1.2)
  invFun z := ((z.2.1, z.2.2.2.2), (z.1, z.2.2.1, z.2.2.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

private def equivLower3Upper2 : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ≃ ℝ × ℝ × ℝ × ℝ × ℝ where
  toFun q := (q.2.1, q.2.2.1, q.1.1, q.1.2, q.2.2.2)
  invFun z := ((z.2.2.1, z.2.2.2.1), (z.1, z.2.1, z.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def equivLower3Upper3 : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ≃ ℝ × ℝ × ℝ × ℝ × ℝ where
  toFun q := (q.2.1, q.2.2.1, q.1.1, q.2.2.2, q.1.2)
  invFun z := ((z.2.2.1, z.2.2.2.2), (z.1, z.2.1, z.2.2.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

end CountableFiberMarginalization

/-! ### 2. Marginal Laws from Two Simultaneous Discrete Records (`n = 2`, Section 3.1.2) -/

section DiscreteCorollaries2
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ} {p : PMF ℝ}

/-- Joint probability law of `(Y 0, upperRecordVal Y 1)` on the event where both second strong
record times are finite, assuming `0 < strictCdf p.toMeasure y₁` when `y₁ ∈ p.support`. -/
theorem probReal_initial_upperRecordVal_one_eq_of_lt_top
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    {y₁ : ℝ} (hy₁ : y₁ ∈ p.support → 0 < strictCdf p.toMeasure y₁) (y₃ : ℝ) :
    P.real {ω | upperRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
      (Y 0 ω, upperRecordVal (fun m ↦ Y m ω) 1) = (y₁, y₃)} =
    discreteInitialUpper2PMF p y₁ y₃ := by
  have h := probReal_jointRecordVec2_marginal_of_lt_top hindep hlaw equivInitialUpper2 (y₁, y₃)
  simpa only [equivInitialUpper2, jointRecordVec2_def, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    tsum_discreteJointRecordPMF2_snd hy₁ y₃] using h

/-- Joint probability mass law of `(Y 0, upperRecordVal Y 1)` when both second strong record times
are almost surely finite. -/
theorem probReal_initial_upperRecordVal_one_eq_discreteInitialUpper2PMF
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hfin : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 1 < ⊤) (y₁ y₃ : ℝ) :
    P.real {ω | (Y 0 ω, upperRecordVal (fun m ↦ Y m ω) 1) = (y₁, y₃)} =
      discreteInitialUpper2PMF p y₁ y₃ := by
  have hsupp := (ae_upper_and_lower_recordTime_one_lt_top_iff hindep hlaw).mp hfin
  have hcongr : {ω | (Y 0 ω, upperRecordVal (fun m ↦ Y m ω) 1) = (y₁, y₃)} =ᵐ[P]
      {ω | upperRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧ lowerRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
        (Y 0 ω, upperRecordVal (fun m ↦ Y m ω) 1) = (y₁, y₃)} :=
    hfin.mono fun _ ⟨hu, hl⟩ ↦ by simp [hu, hl]
  rw [measureReal_congr hcongr]
  exact probReal_initial_upperRecordVal_one_eq_of_lt_top hindep hlaw
    (fun hy₁ ↦ (hsupp y₁ hy₁).1) y₃

/-- Total-mass normalization `HasSum (fun q ↦ discreteInitialUpper2PMF p q.1 q.2) 1` when both
second strong record times are almost surely finite. -/
theorem hasSum_discreteInitialUpper2PMF
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hfin : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 1 < ⊤) :
    HasSum (fun q : ℝ × ℝ ↦ discreteInitialUpper2PMF p q.1 q.2) 1 := by
  have hsupp := (ae_upper_and_lower_recordTime_one_lt_top_iff hindep hlaw).mp hfin
  exact hasSum_marginal_of_equiv (hasSum_discreteJointRecordPMF2 hindep hlaw hfin)
    equivInitialUpper2 (fun q ↦ summable_discreteJointRecordPMF2_snd p q.1 q.2)
    (fun q ↦ tsum_discreteJointRecordPMF2_snd (fun hq ↦ (hsupp q.1 hq).1) q.2)

/-- Unconditional joint probability law of `(lowerRecordVal Y 1, upperRecordVal Y 1)` on the event
where both second strong record times are finite, valid for every `p : PMF ℝ`. -/
theorem probReal_lowerRecordVal_one_upperRecordVal_one_eq_of_lt_top
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P) (y z : ℝ) :
    P.real {ω | upperRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
      (lowerRecordVal (fun m ↦ Y m ω) 1, upperRecordVal (fun m ↦ Y m ω) 1) = (y, z)} =
    discreteLower2Upper2PMF p y z := by
  have h := probReal_jointRecordVec2_marginal_of_lt_top hindep hlaw equivLower2Upper2 (y, z)
  simpa only [equivLower2Upper2, jointRecordVec2_def, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    tsum_discreteJointRecordPMF2_fst p y z] using h

/-- **Simultaneous discrete joint law of `(lowerRecordVal Y 1, upperRecordVal Y 1)`**: when both
second strong record times are almost surely finite, `(Y_{(2)}, Y^{(2)})` has probability mass
function `discreteLower2Upper2PMF p`. -/
theorem probReal_lowerRecordVal_one_upperRecordVal_one_eq_discreteLower2Upper2PMF
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hfin : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 1 < ⊤) (y z : ℝ) :
    P.real {ω | (lowerRecordVal (fun m ↦ Y m ω) 1,
        upperRecordVal (fun m ↦ Y m ω) 1) = (y, z)} =
      discreteLower2Upper2PMF p y z := by
  have hcongr : {ω | (lowerRecordVal (fun m ↦ Y m ω) 1,
        upperRecordVal (fun m ↦ Y m ω) 1) = (y, z)} =ᵐ[P]
      {ω | upperRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧ lowerRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
        (lowerRecordVal (fun m ↦ Y m ω) 1, upperRecordVal (fun m ↦ Y m ω) 1) = (y, z)} :=
    hfin.mono fun _ ⟨hu, hl⟩ ↦ by simp [hu, hl]
  rw [measureReal_congr hcongr]
  exact probReal_lowerRecordVal_one_upperRecordVal_one_eq_of_lt_top hindep hlaw y z

/-- Total-mass normalization `HasSum (fun q ↦ discreteLower2Upper2PMF p q.1 q.2) 1` when both
second strong record times are almost surely finite. -/
theorem hasSum_discreteLower2Upper2PMF
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hfin : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 1 < ⊤) :
    HasSum (fun q : ℝ × ℝ ↦ discreteLower2Upper2PMF p q.1 q.2) 1 :=
  hasSum_marginal_of_equiv (hasSum_discreteJointRecordPMF2 hindep hlaw hfin) equivLower2Upper2
    (fun q ↦ summable_discreteJointRecordPMF2_fst p q.1 q.2)
    (fun q ↦ tsum_discreteJointRecordPMF2_fst p q.1 q.2)

end DiscreteCorollaries2

/-! ### 3. Marginal Laws from Three Simultaneous Discrete Records (`n = 3`, Section 3.2.2) -/

section DiscreteCorollaries3
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ} {p : PMF ℝ}

omit [IsProbabilityMeasure P] in
private lemma forall_support_bounds_of_ae_recordTime_two_lt_top
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hfin : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤) :
    ∀ y ∈ p.support, 0 < strictCdf p.toMeasure y ∧ cdf p.toMeasure y < 1 := by
  refine (ae_upper_and_lower_recordTime_one_lt_top_iff hindep hlaw).mp ?_
  exact hfin.mono fun _ ⟨hu, hl⟩ ↦
    ⟨upperRecordTime_lt_top_of_le (by decide : 1 ≤ 2) hu,
     lowerRecordTime_lt_top_of_le (by decide : 1 ≤ 2) hl⟩

/-- Joint probability law of `(Y 0, upperRecordVal Y 1, upperRecordVal Y 2)` on the event where
both third strong record times are finite, assuming `0 < strictCdf p.toMeasure t` on `p.support`. -/
theorem probReal_initial_upperRecordVal_one_two_eq_of_lt_top
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hlo : ∀ t ∈ p.support, 0 < strictCdf p.toMeasure t) (x z₁ z₂ : ℝ) :
    P.real {ω | upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      (Y 0 ω, upperRecordVal (fun m ↦ Y m ω) 1,
        upperRecordVal (fun m ↦ Y m ω) 2) = (x, z₁, z₂)} =
    discreteInitialUpper2Upper3PMF p x z₁ z₂ := by
  have h := probReal_jointRecordVec3_marginal_of_lt_top hindep hlaw equivInitialUpper2Upper3
    (x, z₁, z₂)
  simpa only [equivInitialUpper2Upper3, jointRecordVec3_def, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk, tsum_discreteJointRecordPMF3_lower23 hlo x z₁ z₂] using h

/-- Joint probability mass law of `(Y 0, upperRecordVal Y 1, upperRecordVal Y 2)` when both third
strong record times are almost surely finite. -/
theorem probReal_initial_upperRecordVal_one_two_eq_discreteInitialUpper2Upper3PMF
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hfin : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤) (x z₁ z₂ : ℝ) :
    P.real {ω | (Y 0 ω, upperRecordVal (fun m ↦ Y m ω) 1,
        upperRecordVal (fun m ↦ Y m ω) 2) = (x, z₁, z₂)} =
      discreteInitialUpper2Upper3PMF p x z₁ z₂ := by
  have hsupp := forall_support_bounds_of_ae_recordTime_two_lt_top hindep hlaw hfin
  have hcongr : {ω | (Y 0 ω, upperRecordVal (fun m ↦ Y m ω) 1,
        upperRecordVal (fun m ↦ Y m ω) 2) = (x, z₁, z₂)} =ᵐ[P]
      {ω | upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧ lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
        (Y 0 ω, upperRecordVal (fun m ↦ Y m ω) 1,
          upperRecordVal (fun m ↦ Y m ω) 2) = (x, z₁, z₂)} :=
    hfin.mono fun _ ⟨hu, hl⟩ ↦ by simp [hu, hl]
  rw [measureReal_congr hcongr]
  exact probReal_initial_upperRecordVal_one_two_eq_of_lt_top hindep hlaw
    (fun t ht ↦ (hsupp t ht).1) x z₁ z₂

/-- Total-mass normalization
`HasSum (fun q ↦ discreteInitialUpper2Upper3PMF p q.1 q.2.1 q.2.2) 1` when both third strong record
times are almost surely finite. -/
theorem hasSum_discreteInitialUpper2Upper3PMF
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hfin : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤) :
    HasSum (fun q : ℝ × ℝ × ℝ ↦ discreteInitialUpper2Upper3PMF p q.1 q.2.1 q.2.2) 1 := by
  have hsupp := forall_support_bounds_of_ae_recordTime_two_lt_top hindep hlaw hfin
  exact hasSum_marginal_of_equiv (hasSum_discreteJointRecordPMF3 hindep hlaw hfin)
    equivInitialUpper2Upper3
    (fun q ↦ summable_discreteJointRecordPMF3_lower23 p q.1 q.2.1 q.2.2)
    (fun q ↦ tsum_discreteJointRecordPMF3_lower23 (fun t ht ↦ (hsupp t ht).1) q.1 q.2.1 q.2.2)

/-- Consistency recovery of the `(lowerRecordVal Y 1, upperRecordVal Y 1)` law by marginalizing the
five-component discrete record vector `jointRecordVec3` on the finite third-record event. -/
theorem probReal_lowerRecordVal_one_upperRecordVal_one_eq_of_two_lt_top
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P) {y₁ z₁ : ℝ}
    (hy₁ : y₁ ∈ p.support → 0 < strictCdf p.toMeasure y₁)
    (hz₁ : z₁ ∈ p.support → cdf p.toMeasure z₁ < 1) :
    P.real {ω | upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      (lowerRecordVal (fun m ↦ Y m ω) 1, upperRecordVal (fun m ↦ Y m ω) 1) = (y₁, z₁)} =
    discreteLower2Upper2PMF p y₁ z₁ := by
  have h := probReal_jointRecordVec3_marginal_of_lt_top hindep hlaw equivLower2Upper2From3 (y₁, z₁)
  simpa only [equivLower2Upper2From3, jointRecordVec3_def, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    tsum_discreteJointRecordPMF3_lower2_upper2 hy₁ hz₁] using h

/-- Joint probability law of `(lowerRecordVal Y 1, upperRecordVal Y 2)` on the event where both
third strong record times are finite, assuming `0 < strictCdf p.toMeasure y₁` when
`y₁ ∈ p.support`. -/
theorem probReal_lowerRecordVal_one_upperRecordVal_two_eq_of_lt_top
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    {y₁ : ℝ} (hy₁ : y₁ ∈ p.support → 0 < strictCdf p.toMeasure y₁) (z₂ : ℝ) :
    P.real {ω | upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      (lowerRecordVal (fun m ↦ Y m ω) 1, upperRecordVal (fun m ↦ Y m ω) 2) = (y₁, z₂)} =
    discreteLower2Upper3PMF p y₁ z₂ := by
  have h := probReal_jointRecordVec3_marginal_of_lt_top hindep hlaw equivLower2Upper3 (y₁, z₂)
  simpa only [equivLower2Upper3, jointRecordVec3_def, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    tsum_discreteJointRecordPMF3_lower2_upper3 hy₁ z₂] using h

/-- **Simultaneous discrete joint law of `(lowerRecordVal Y 1, upperRecordVal Y 2)`**: when both
third strong record times are almost surely finite, `(Y_{(2)}, Y^{(3)})` has probability mass
function `discreteLower2Upper3PMF p`. -/
theorem probReal_lowerRecordVal_one_upperRecordVal_two_eq_discreteLower2Upper3PMF
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hfin : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤) (y₁ z₂ : ℝ) :
    P.real {ω | (lowerRecordVal (fun m ↦ Y m ω) 1,
        upperRecordVal (fun m ↦ Y m ω) 2) = (y₁, z₂)} =
      discreteLower2Upper3PMF p y₁ z₂ := by
  have hsupp := forall_support_bounds_of_ae_recordTime_two_lt_top hindep hlaw hfin
  have hcongr : {ω | (lowerRecordVal (fun m ↦ Y m ω) 1,
        upperRecordVal (fun m ↦ Y m ω) 2) = (y₁, z₂)} =ᵐ[P]
      {ω | upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧ lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
        (lowerRecordVal (fun m ↦ Y m ω) 1, upperRecordVal (fun m ↦ Y m ω) 2) = (y₁, z₂)} :=
    hfin.mono fun _ ⟨hu, hl⟩ ↦ by simp [hu, hl]
  rw [measureReal_congr hcongr]
  exact probReal_lowerRecordVal_one_upperRecordVal_two_eq_of_lt_top hindep hlaw
    (fun hy₁ ↦ (hsupp y₁ hy₁).1) z₂

/-- Total-mass normalization `HasSum (fun q ↦ discreteLower2Upper3PMF p q.1 q.2) 1` when both third
strong record times are almost surely finite. -/
theorem hasSum_discreteLower2Upper3PMF
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hfin : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤) :
    HasSum (fun q : ℝ × ℝ ↦ discreteLower2Upper3PMF p q.1 q.2) 1 := by
  have hsupp := forall_support_bounds_of_ae_recordTime_two_lt_top hindep hlaw hfin
  exact hasSum_marginal_of_equiv (hasSum_discreteJointRecordPMF3 hindep hlaw hfin) equivLower2Upper3
    (fun q ↦ summable_discreteJointRecordPMF3_lower2_upper3 p q.1 q.2)
    (fun q ↦ tsum_discreteJointRecordPMF3_lower2_upper3 (fun hq ↦ (hsupp q.1 hq).1) q.2)

/-- Joint probability law of `(lowerRecordVal Y 2, upperRecordVal Y 1)` on the event where both
third strong record times are finite, assuming `cdf p.toMeasure z₁ < 1` when `z₁ ∈ p.support`. -/
theorem probReal_lowerRecordVal_two_upperRecordVal_one_eq_of_lt_top
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (y₂ : ℝ) {z₁ : ℝ} (hz₁ : z₁ ∈ p.support → cdf p.toMeasure z₁ < 1) :
    P.real {ω | upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      (lowerRecordVal (fun m ↦ Y m ω) 2, upperRecordVal (fun m ↦ Y m ω) 1) = (y₂, z₁)} =
    discreteLower3Upper2PMF p y₂ z₁ := by
  have h := probReal_jointRecordVec3_marginal_of_lt_top hindep hlaw equivLower3Upper2 (y₂, z₁)
  simpa only [equivLower3Upper2, jointRecordVec3_def, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    tsum_discreteJointRecordPMF3_lower3_upper2 y₂ hz₁] using h

/-- **Simultaneous discrete joint law of `(lowerRecordVal Y 2, upperRecordVal Y 1)`**: when both
third strong record times are almost surely finite, `(Y_{(3)}, Y^{(2)})` has probability mass
function `discreteLower3Upper2PMF p`. -/
theorem probReal_lowerRecordVal_two_upperRecordVal_one_eq_discreteLower3Upper2PMF
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hfin : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤) (y₂ z₁ : ℝ) :
    P.real {ω | (lowerRecordVal (fun m ↦ Y m ω) 2,
        upperRecordVal (fun m ↦ Y m ω) 1) = (y₂, z₁)} =
      discreteLower3Upper2PMF p y₂ z₁ := by
  have hsupp := forall_support_bounds_of_ae_recordTime_two_lt_top hindep hlaw hfin
  have hcongr : {ω | (lowerRecordVal (fun m ↦ Y m ω) 2,
        upperRecordVal (fun m ↦ Y m ω) 1) = (y₂, z₁)} =ᵐ[P]
      {ω | upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧ lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
        (lowerRecordVal (fun m ↦ Y m ω) 2, upperRecordVal (fun m ↦ Y m ω) 1) = (y₂, z₁)} :=
    hfin.mono fun _ ⟨hu, hl⟩ ↦ by simp [hu, hl]
  rw [measureReal_congr hcongr]
  exact probReal_lowerRecordVal_two_upperRecordVal_one_eq_of_lt_top hindep hlaw y₂
    (fun hz₁ ↦ (hsupp z₁ hz₁).2)

/-- Total-mass normalization `HasSum (fun q ↦ discreteLower3Upper2PMF p q.1 q.2) 1` when both third
strong record times are almost surely finite. -/
theorem hasSum_discreteLower3Upper2PMF
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hfin : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤) :
    HasSum (fun q : ℝ × ℝ ↦ discreteLower3Upper2PMF p q.1 q.2) 1 := by
  have hsupp := forall_support_bounds_of_ae_recordTime_two_lt_top hindep hlaw hfin
  exact hasSum_marginal_of_equiv (hasSum_discreteJointRecordPMF3 hindep hlaw hfin) equivLower3Upper2
    (fun q ↦ summable_discreteJointRecordPMF3_lower3_upper2 p q.1 q.2)
    (fun q ↦ tsum_discreteJointRecordPMF3_lower3_upper2 q.1 (fun hq ↦ (hsupp q.2 hq).2))

/-- Unconditional joint probability law of `(lowerRecordVal Y 2, upperRecordVal Y 2)` on the event
where both third strong record times are finite, valid for every `p : PMF ℝ`. -/
theorem probReal_lowerRecordVal_two_upperRecordVal_two_eq_of_lt_top
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P) (y₂ z₂ : ℝ) :
    P.real {ω | upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      (lowerRecordVal (fun m ↦ Y m ω) 2, upperRecordVal (fun m ↦ Y m ω) 2) = (y₂, z₂)} =
    discreteLower3Upper3PMF p y₂ z₂ := by
  have h := probReal_jointRecordVec3_marginal_of_lt_top hindep hlaw equivLower3Upper3 (y₂, z₂)
  simpa only [equivLower3Upper3, jointRecordVec3_def, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    tsum_discreteJointRecordPMF3_lower3_upper3 p y₂ z₂] using h

/-- **Simultaneous discrete joint law of `(lowerRecordVal Y 2, upperRecordVal Y 2)`**: when both
third strong record times are almost surely finite, `(Y_{(3)}, Y^{(3)})` has probability mass
function `discreteLower3Upper3PMF p`. -/
theorem probReal_lowerRecordVal_two_upperRecordVal_two_eq_discreteLower3Upper3PMF
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hfin : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤) (y₂ z₂ : ℝ) :
    P.real {ω | (lowerRecordVal (fun m ↦ Y m ω) 2,
        upperRecordVal (fun m ↦ Y m ω) 2) = (y₂, z₂)} =
      discreteLower3Upper3PMF p y₂ z₂ := by
  have hcongr : {ω | (lowerRecordVal (fun m ↦ Y m ω) 2,
        upperRecordVal (fun m ↦ Y m ω) 2) = (y₂, z₂)} =ᵐ[P]
      {ω | upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧ lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
        (lowerRecordVal (fun m ↦ Y m ω) 2, upperRecordVal (fun m ↦ Y m ω) 2) = (y₂, z₂)} :=
    hfin.mono fun _ ⟨hu, hl⟩ ↦ by simp [hu, hl]
  rw [measureReal_congr hcongr]
  exact probReal_lowerRecordVal_two_upperRecordVal_two_eq_of_lt_top hindep hlaw y₂ z₂

/-- Total-mass normalization `HasSum (fun q ↦ discreteLower3Upper3PMF p q.1 q.2) 1` when both third
strong record times are almost surely finite. -/
theorem hasSum_discreteLower3Upper3PMF
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hfin : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤) :
    HasSum (fun q : ℝ × ℝ ↦ discreteLower3Upper3PMF p q.1 q.2) 1 :=
  hasSum_marginal_of_equiv (hasSum_discreteJointRecordPMF3 hindep hlaw hfin) equivLower3Upper3
    (fun q ↦ summable_discreteJointRecordPMF3_lower3_upper3 p q.1 q.2)
    (fun q ↦ tsum_discreteJointRecordPMF3_lower3_upper3 p q.1 q.2)

end DiscreteCorollaries3

/-! ### 4. Concrete Bilateral Integer-Supported `PMF ℝ` and Intended-Domain Witness -/

section BilateralIntWitness

private lemma tsum_geometric_two_ne_zero : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n) ≠ 0 := by
  rw [ENNReal.tsum_geometric_two]; norm_num

private lemma tsum_geometric_two_ne_top : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n) ≠ ⊤ := by
  rw [ENNReal.tsum_geometric_two]; exact ENNReal.ofNat_ne_top

/-- Explicit bilateral discrete probability mass function on `ℝ` obtained by normalizing the
geometric weights `n ↦ (2⁻¹ : ℝ≥0∞) ^ n` on `ℕ` and mapping along
`(Int.cast : ℤ → ℝ) ∘ Equiv.intEquivNat.symm`, with support equal to `Set.range (Int.cast : ℤ → ℝ)`.
-/
def bilateralIntPMF : PMF ℝ :=
  (PMF.normalize (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ n)
    tsum_geometric_two_ne_zero tsum_geometric_two_ne_top).map
    ((Int.cast : ℤ → ℝ) ∘ Equiv.intEquivNat.symm)

/-- Pointwise evaluation formula for `bilateralIntPMF` at any `x : ℝ`. -/
theorem bilateralIntPMF_apply (x : ℝ) :
    bilateralIntPMF x =
      ∑' k : ℤ, if x = (k : ℝ) then (2⁻¹ : ℝ≥0∞) ^ (Equiv.intEquivNat k + 1) else 0 := by
  classical
  rw [bilateralIntPMF, PMF.map_apply, ← Equiv.tsum_eq Equiv.intEquivNat]
  refine tsum_congr fun k ↦ ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply, PMF.normalize_apply,
    ENNReal.tsum_geometric_two, ← pow_succ]

/-- Exact geometric mass `(2⁻¹ : ℝ≥0∞) ^ (Equiv.intEquivNat k + 1)` of `bilateralIntPMF` at every
integer cast `(k : ℝ)`. -/
@[simp, grind =]
theorem bilateralIntPMF_intCast (k : ℤ) :
    bilateralIntPMF (k : ℝ) = (2⁻¹ : ℝ≥0∞) ^ (Equiv.intEquivNat k + 1) := by
  classical
  rw [bilateralIntPMF_apply]
  have heq : (fun j : ℤ ↦
      if (k : ℝ) = (j : ℝ) then (2⁻¹ : ℝ≥0∞) ^ (Equiv.intEquivNat j + 1) else 0) =
      fun j : ℤ ↦ if j = k then (2⁻¹ : ℝ≥0∞) ^ (Equiv.intEquivNat j + 1) else 0 := by
    ext j; simp [Int.cast_inj, eq_comm]
  rw [heq, tsum_ite_eq]

/-- Exact support `bilateralIntPMF.support = Set.range (Int.cast : ℤ → ℝ)`. -/
theorem support_bilateralIntPMF : bilateralIntPMF.support = Set.range (Int.cast : ℤ → ℝ) := by
  rw [bilateralIntPMF, PMF.support_map, PMF.support_normalize]
  have hsupp : Function.support (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ n) = univ := by
    ext n; simp only [Function.mem_support, mem_univ, iff_true]
    exact pow_ne_zero n (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
  rw [hsupp, image_univ, range_comp, Equiv.range_eq_univ, image_univ]

/-- Every non-integer real number has zero mass under `bilateralIntPMF`. -/
theorem bilateralIntPMF_of_notMem_range {x : ℝ} (hx : x ∉ Set.range (Int.cast : ℤ → ℝ)) :
    bilateralIntPMF x = 0 :=
  (bilateralIntPMF.apply_eq_zero_iff x).mpr (support_bilateralIntPMF ▸ hx)

/-- Every integer cast `(k : ℝ)` belongs to `bilateralIntPMF.support`. -/
theorem intCast_mem_support_bilateralIntPMF (k : ℤ) : (k : ℝ) ∈ bilateralIntPMF.support := by
  rw [support_bilateralIntPMF]; exact mem_range_self k

/-- At every atom `y ∈ bilateralIntPMF.support`, `cdf bilateralIntPMF.toMeasure y < 1`. -/
theorem forall_support_bilateralIntPMF_cdf_lt_one :
    ∀ y ∈ bilateralIntPMF.support, cdf bilateralIntPMF.toMeasure y < 1 := by
  intro y hy
  rw [support_bilateralIntPMF] at hy
  obtain ⟨k, rfl⟩ := hy
  exact cdf_lt_one_of_mem_support_of_lt (intCast_mem_support_bilateralIntPMF (k + 1))
    (by exact_mod_cast Int.lt_succ k)

/-- At every atom `y ∈ bilateralIntPMF.support`, `0 < strictCdf bilateralIntPMF.toMeasure y`. -/
theorem forall_support_bilateralIntPMF_strictCdf_pos :
    ∀ y ∈ bilateralIntPMF.support, 0 < strictCdf bilateralIntPMF.toMeasure y := by
  intro y hy
  rw [support_bilateralIntPMF] at hy
  obtain ⟨k, rfl⟩ := hy
  exact strictCdf_pos_of_mem_support_of_lt (intCast_mem_support_bilateralIntPMF (k - 1))
    (by exact_mod_cast sub_one_lt k)

private lemma toReal_bilateralIntPMF_intCast_pos (k : ℤ) :
    0 < (bilateralIntPMF (k : ℝ)).toReal :=
  ENNReal.toReal_pos
    ((bilateralIntPMF.mem_support_iff (k : ℝ)).mp (intCast_mem_support_bilateralIntPMF k))
    (bilateralIntPMF.apply_ne_top (k : ℝ))

/-- Strict positivity `0 < discreteJointRecordPMF2 bilateralIntPMF 0 (-1) 1` at the concrete
integer triple `(0, -1, 1)`. -/
theorem discreteJointRecordPMF2_bilateralIntPMF_pos :
    0 < discreteJointRecordPMF2 bilateralIntPMF 0 (-1) 1 := by
  have h0 : (0 : ℝ) ∈ bilateralIntPMF.support := by
    simpa using intCast_mem_support_bilateralIntPMF 0
  have hm1 : (-1 : ℝ) ∈ bilateralIntPMF.support := by
    simpa using intCast_mem_support_bilateralIntPMF (-1)
  have hp1 : (1 : ℝ) ∈ bilateralIntPMF.support := by
    simpa using intCast_mem_support_bilateralIntPMF 1
  have hcond : (0 : ℝ) ∈ bilateralIntPMF.support ∧ (-1 : ℝ) ∈ bilateralIntPMF.support ∧
      (1 : ℝ) ∈ bilateralIntPMF.support ∧ (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 :=
    ⟨h0, hm1, hp1, by norm_num, by norm_num⟩
  rw [discreteJointRecordPMF2_def]; classical
  rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hcond).elim]
  have p0 : 0 < (bilateralIntPMF 0).toReal := by simpa using toReal_bilateralIntPMF_intCast_pos 0
  have pm1 : 0 < (bilateralIntPMF (-1)).toReal := by
    simpa using toReal_bilateralIntPMF_intCast_pos (-1)
  have pp1 : 0 < (bilateralIntPMF 1).toReal := by simpa using toReal_bilateralIntPMF_intCast_pos 1
  have hs0 := forall_support_bilateralIntPMF_strictCdf_pos 0 h0
  have hc0 : 0 < 1 - cdf bilateralIntPMF.toMeasure 0 :=
    sub_pos.mpr (forall_support_bilateralIntPMF_cdf_lt_one 0 h0)
  positivity

/-- Strict positivity `0 < discreteJointRecordPMF3 bilateralIntPMF 0 (-1) (-2) 1 2` at the concrete
integer five-tuple `(0, -1, -2, 1, 2)`. -/
theorem discreteJointRecordPMF3_bilateralIntPMF_pos :
    0 < discreteJointRecordPMF3 bilateralIntPMF 0 (-1) (-2) 1 2 := by
  have h0 : (0 : ℝ) ∈ bilateralIntPMF.support := by
    simpa using intCast_mem_support_bilateralIntPMF 0
  have hm1 : (-1 : ℝ) ∈ bilateralIntPMF.support := by
    simpa using intCast_mem_support_bilateralIntPMF (-1)
  have hm2 : (-2 : ℝ) ∈ bilateralIntPMF.support := by
    simpa using intCast_mem_support_bilateralIntPMF (-2)
  have hp1 : (1 : ℝ) ∈ bilateralIntPMF.support := by
    simpa using intCast_mem_support_bilateralIntPMF 1
  have hp2 : (2 : ℝ) ∈ bilateralIntPMF.support := by
    simpa using intCast_mem_support_bilateralIntPMF 2
  have hcond : (0 : ℝ) ∈ bilateralIntPMF.support ∧ (-1 : ℝ) ∈ bilateralIntPMF.support ∧
      (-2 : ℝ) ∈ bilateralIntPMF.support ∧ (1 : ℝ) ∈ bilateralIntPMF.support ∧
      (2 : ℝ) ∈ bilateralIntPMF.support ∧
      (-2 : ℝ) < -1 ∧ (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 :=
    ⟨h0, hm1, hm2, hp1, hp2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [discreteJointRecordPMF3_def]; classical
  rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hcond).elim]
  have p0 : 0 < (bilateralIntPMF 0).toReal := by simpa using toReal_bilateralIntPMF_intCast_pos 0
  have pm1 : 0 < (bilateralIntPMF (-1)).toReal := by
    simpa using toReal_bilateralIntPMF_intCast_pos (-1)
  have pm2 : 0 < (bilateralIntPMF (-2)).toReal := by
    simpa using toReal_bilateralIntPMF_intCast_pos (-2)
  have pp1 : 0 < (bilateralIntPMF 1).toReal := by simpa using toReal_bilateralIntPMF_intCast_pos 1
  have pp2 : 0 < (bilateralIntPMF 2).toReal := by simpa using toReal_bilateralIntPMF_intCast_pos 2
  have hsm1 := forall_support_bilateralIntPMF_strictCdf_pos (-1) hm1
  have hs0 := forall_support_bilateralIntPMF_strictCdf_pos 0 h0
  have hc0 : 0 < 1 - cdf bilateralIntPMF.toMeasure 0 :=
    sub_pos.mpr (forall_support_bilateralIntPMF_cdf_lt_one 0 h0)
  have hc1 : 0 < 1 - cdf bilateralIntPMF.toMeasure 1 :=
    sub_pos.mpr (forall_support_bilateralIntPMF_cdf_lt_one 1 hp1)
  rw [discreteRecordKernel3_eq_inv_prod hsm1
    (monotone_strictCdf bilateralIntPMF.toMeasure (by norm_num))
    (monotone_cdf bilateralIntPMF.toMeasure (by norm_num))
    (forall_support_bilateralIntPMF_cdf_lt_one 1 hp1)]
  positivity

/-- Strict positivity of all six discrete marginal record probability mass functions for
`bilateralIntPMF` at concrete integer tuples. -/
theorem discreteMarginalPMFs_bilateralIntPMF_pos :
    0 < discreteInitialUpper2PMF bilateralIntPMF 0 1 ∧
      0 < discreteLower2Upper2PMF bilateralIntPMF (-1) 1 ∧
      0 < discreteInitialUpper2Upper3PMF bilateralIntPMF 0 1 2 ∧
      0 < discreteLower2Upper3PMF bilateralIntPMF (-1) 2 ∧
      0 < discreteLower3Upper2PMF bilateralIntPMF (-2) 1 ∧
      0 < discreteLower3Upper3PMF bilateralIntPMF (-2) 2 := by
  have hp2 := discreteJointRecordPMF2_bilateralIntPMF_pos
  have hp3 := discreteJointRecordPMF3_bilateralIntPMF_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← tsum_discreteJointRecordPMF2_snd
      (fun h ↦ forall_support_bilateralIntPMF_strictCdf_pos 0 h) 1]
    exact hp2.trans_le ((summable_discreteJointRecordPMF2_snd bilateralIntPMF 0 1).le_tsum (-1)
      fun y _ ↦ discreteJointRecordPMF2_nonneg bilateralIntPMF 0 y 1)
  · rw [← tsum_discreteJointRecordPMF2_fst bilateralIntPMF (-1) 1]
    exact hp2.trans_le ((summable_discreteJointRecordPMF2_fst bilateralIntPMF (-1) 1).le_tsum 0
      fun y _ ↦ discreteJointRecordPMF2_nonneg bilateralIntPMF y (-1) 1)
  · rw [← tsum_discreteJointRecordPMF3_lower23 forall_support_bilateralIntPMF_strictCdf_pos 0 1 2]
    exact hp3.trans_le
      ((summable_discreteJointRecordPMF3_lower23 bilateralIntPMF 0 1 2).le_tsum (-1, -2)
        fun q _ ↦ discreteJointRecordPMF3_nonneg bilateralIntPMF 0 q.1 q.2 1 2)
  · rw [← tsum_discreteJointRecordPMF3_lower2_upper3
      (fun h ↦ forall_support_bilateralIntPMF_strictCdf_pos (-1) h) 2]
    exact hp3.trans_le
      ((summable_discreteJointRecordPMF3_lower2_upper3 bilateralIntPMF (-1) 2).le_tsum (0, -2, 1)
        fun q _ ↦ discreteJointRecordPMF3_nonneg bilateralIntPMF q.1 (-1) q.2.1 q.2.2 2)
  · rw [← tsum_discreteJointRecordPMF3_lower3_upper2 (-2)
      (fun h ↦ forall_support_bilateralIntPMF_cdf_lt_one 1 h)]
    exact hp3.trans_le
      ((summable_discreteJointRecordPMF3_lower3_upper2 bilateralIntPMF (-2) 1).le_tsum (0, -1, 2)
        fun q _ ↦ discreteJointRecordPMF3_nonneg bilateralIntPMF q.1 q.2.1 (-2) 1 q.2.2)
  · rw [← tsum_discreteJointRecordPMF3_lower3_upper3 bilateralIntPMF (-2) 2]
    exact hp3.trans_le
      ((summable_discreteJointRecordPMF3_lower3_upper3 bilateralIntPMF (-2) 2).le_tsum (0, -1, 1)
        fun q _ ↦ discreteJointRecordPMF3_nonneg bilateralIntPMF q.1 q.2.1 (-2) q.2.2 2)

/-- On the canonical infinite product space `Ω = ℕ → ℝ` equipped with
`P = Measure.infinitePi (fun _ : ℕ ↦ bilateralIntPMF.toMeasure)`, the coordinate process
`Y n ω = ω n` is i.i.d. with law `bilateralIntPMF.toMeasure`, has almost surely finite upper and
lower strong record times of every rank `k : ℕ`, and attains strictly positive probabilities at
concrete integer record tuples. -/
theorem bilateralInt_infinitePi_iid_finite_records :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ bilateralIntPMF.toMeasure)
    let Y : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    iIndepFun Y P ∧
      (∀ n, HasLaw (Y n) bilateralIntPMF.toMeasure P) ∧
      (∀ k, ∀ᵐ ω ∂P,
        upperRecordTime (fun m ↦ Y m ω) k < ⊤ ∧
          lowerRecordTime (fun m ↦ Y m ω) k < ⊤) ∧
      0 < P.real {ω | jointRecordVec2 (fun m ↦ Y m ω) = (0, -1, 1)} ∧
      0 < P.real {ω | jointRecordVec3 (fun m ↦ Y m ω) = (0, -1, -2, 1, 2)} ∧
      0 < P.real {ω | (lowerRecordVal (fun m ↦ Y m ω) 1,
          upperRecordVal (fun m ↦ Y m ω) 1) = (-1, 1)} ∧
      0 < P.real {ω | (lowerRecordVal (fun m ↦ Y m ω) 1,
          upperRecordVal (fun m ↦ Y m ω) 2) = (-1, 2)} ∧
      0 < P.real {ω | (lowerRecordVal (fun m ↦ Y m ω) 2,
          upperRecordVal (fun m ↦ Y m ω) 1) = (-2, 1)} ∧
      0 < P.real {ω | (lowerRecordVal (fun m ↦ Y m ω) 2,
          upperRecordVal (fun m ↦ Y m ω) 2) = (-2, 2)} := by
  dsimp only
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ bilateralIntPMF.toMeasure)
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hindep : iIndepFun Y P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ bilateralIntPMF.toMeasure)
  have hlaw : ∀ n, HasLaw (Y n) bilateralIntPMF.toMeasure P := fun n ↦
    ⟨(measurable_pi_apply n).aemeasurable,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ bilateralIntPMF.toMeasure) n⟩
  have hfin : ∀ k, ∀ᵐ ω ∂P,
      upperRecordTime (fun m ↦ Y m ω) k < ⊤ ∧ lowerRecordTime (fun m ↦ Y m ω) k < ⊤ := fun k ↦
    (ae_upperRecordTime_lt_top_of_forall_support_cdf_lt_one hindep hlaw
      forall_support_bilateralIntPMF_cdf_lt_one k).and
      (ae_lowerRecordTime_lt_top_of_forall_support_strictCdf_pos hindep hlaw
        forall_support_bilateralIntPMF_strictCdf_pos k)
  obtain ⟨_, hm1, _, hm2, hm3, hm4⟩ := discreteMarginalPMFs_bilateralIntPMF_pos
  refine ⟨hindep, hlaw, hfin, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [probReal_jointRecordVec2_eq_discreteJointRecordPMF2 hindep hlaw (hfin 1)]
    exact discreteJointRecordPMF2_bilateralIntPMF_pos
  · rw [probReal_jointRecordVec3_eq_discreteJointRecordPMF3 hindep hlaw (hfin 2)]
    exact discreteJointRecordPMF3_bilateralIntPMF_pos
  · rw [probReal_lowerRecordVal_one_upperRecordVal_one_eq_discreteLower2Upper2PMF
      hindep hlaw (hfin 1)]
    exact hm1
  · rw [probReal_lowerRecordVal_one_upperRecordVal_two_eq_discreteLower2Upper3PMF
      hindep hlaw (hfin 2)]
    exact hm2
  · rw [probReal_lowerRecordVal_two_upperRecordVal_one_eq_discreteLower3Upper2PMF
      hindep hlaw (hfin 2)]
    exact hm3
  · rw [probReal_lowerRecordVal_two_upperRecordVal_two_eq_discreteLower3Upper3PMF
      hindep hlaw (hfin 2)]
    exact hm4

/-- Combined intended-domain non-vacuity witness on `Ω = ℕ → ℝ` demonstrating simultaneous
satisfiability of all discrete i.i.d., almost-sure record-finiteness, and strict mass-positivity
conditions. -/
theorem exists_discrete_iid_with_finite_records_and_pos_pmf :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (Y : ℕ → (ℕ → ℝ) → ℝ),
      iIndepFun Y P ∧
        (∀ n, HasLaw (Y n) bilateralIntPMF.toMeasure P) ∧
        (∀ k, ∀ᵐ ω ∂P,
          upperRecordTime (fun m ↦ Y m ω) k < ⊤ ∧
            lowerRecordTime (fun m ↦ Y m ω) k < ⊤) ∧
        0 < discreteJointRecordPMF2 bilateralIntPMF 0 (-1) 1 ∧
        0 < discreteJointRecordPMF3 bilateralIntPMF 0 (-1) (-2) 1 2 := by
  obtain ⟨hindep, hlaw, hfin, -⟩ := bilateralInt_infinitePi_iid_finite_records
  exact ⟨Measure.infinitePi (fun _ : ℕ ↦ bilateralIntPMF.toMeasure), inferInstance,
    fun n ω ↦ ω n, hindep, hlaw, hfin,
    discreteJointRecordPMF2_bilateralIntPMF_pos, discreteJointRecordPMF3_bilateralIntPMF_pos⟩

end BilateralIntWitness

end Papers.arxiv_2109_04577
