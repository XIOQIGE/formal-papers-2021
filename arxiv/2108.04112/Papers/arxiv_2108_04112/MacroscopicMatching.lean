module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.Model

import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Disjoint-Set Connection Bounds for the Compartment Configuration Model

This module formalizes the non-asymptotic disjoint-set connection bounds and torus ball
cardinality identities for the compartment configuration model of Ivan Kryven and Rik Versendaal,
*Giant component in the configuration model under geometric constraints* (`arXiv:2108.04112`), under
standard Lean axioms:

1. **Sequential potential-function connection bounds**: exact strong-induction supermartingale
   bounds on `sequentialMatchingPMF` for disjoint half-edge sets in a single allowed compartment
   pair (`sequentialMatchingPMF_no_pair_le_exp`) and across all compartments simultaneously
   (`sequentialMatchingPMF_no_global_pair_le_exp`, `compartmentModelMeasure_no_edge_global_le_exp`).
2. **Radius-1 torus ball counts and vertex-set connection lemma (Lemma 4.7)**: exact and upper-bound
   cardinalities `torusBall_one_card_le` and `torusBall_one_card_eq`, together with
   `exists_connection_disjoint_sets` (exponential decay of the non-connection probability between
   disjoint degree-at-least-1 subsets in allowed neighbor compartments) and
   `not_connection_self_singleton_of_deg_one`.

## Main declarations

- `Papers.arxiv_2108_04112.sequentialMatchingPMF_no_pair_le_exp`
- `Papers.arxiv_2108_04112.sequentialMatchingPMF_no_global_pair_le_exp`
- `Papers.arxiv_2108_04112.compartmentModelMeasure_no_edge_global_le_exp`
- `Papers.arxiv_2108_04112.torusBall_one_card_le`,
  `Papers.arxiv_2108_04112.torusBall_one_card_eq`
- `Papers.arxiv_2108_04112.exists_connection_disjoint_sets`
- `Papers.arxiv_2108_04112.not_connection_self_singleton_of_deg_one`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 4):
- Lemma 4.7 (``, L1421–1429):
  `exists_connection_disjoint_sets`, `sequentialMatchingPMF_no_pair_le_exp`,
  `not_connection_self_singleton_of_deg_one`.
- Cross-compartment merging bound in Proposition 4.9 (L1610–1614):
  `sequentialMatchingPMF_no_global_pair_le_exp`,
  `compartmentModelMeasure_no_edge_global_le_exp`, `torusBall_one_card_le`,
  `torusBall_one_card_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_04112

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal Sym2

/-! ### 1. Stepwise PMF support, expectation, and elementary exponential bounds -/

private lemma sequentialMatchingPMF_support_spec {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} :
    ∀ (n : ℕ) (U : Finset (SimpleGraph.HalfEdge deg)), #U = n →
      ∀ {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)},
        σ ∈ (sequentialMatchingPMF U).support →
          Function.Involutive σ ∧ (∀ h, h ∉ U → σ h = h) ∧
            (∀ h, σ h ≠ h → AreAllowedCompartments h.1.1 (σ h).1.1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hcard σ hσ
    by_cases hne : (allowedPairFinset U).Nonempty
    · rw [sequentialMatchingPMF_of_nonempty hne, PMF.mem_support_bind_iff] at hσ
      rcases hσ with ⟨e, he_supp, hσ_map⟩
      have he := (mem_support_uniformFinsetPMF hne).mp he_supp
      rw [PMF.mem_support_map_iff] at hσ_map
      rcases hσ_map with ⟨τ, hτ_supp, rfl⟩
      have hlt : #(U.filter (· ∉ e)) < n :=
        hcard ▸ card_filter_notMem_lt_of_mem_allowedPairFinset he
      obtain ⟨hτ_inv, hτ_fix, hτ_allow⟩ := ih _ hlt _ rfl hτ_supp
      rcases mem_allowedPairFinset.mp he with ⟨a, haU, b, hbU, hab, rfl⟩
      rw [areAllowedHalfEdges_iff] at hab
      have ha_fix : τ a = a := hτ_fix a (by simp)
      have hb_fix : τ b = b := hτ_fix b (by simp)
      have hτ_out : ∀ x, x ∉ s(a, b) → τ x ∉ s(a, b) := by
        intro x hx hmem
        rcases Sym2.mem_iff.mp hmem with h | h
        · have h' := congrArg τ h
          rw [hτ_inv x, ha_fix] at h'
          exact hx (Sym2.mem_iff.mpr (Or.inl h'))
        · have h' := congrArg τ h
          rw [hτ_inv x, hb_fix] at h'
          exact hx (Sym2.mem_iff.mpr (Or.inr h'))
      have hact_a : (sym2Swap s(a, b) * τ) a = b := by simp [ha_fix]
      have hact_b : (sym2Swap s(a, b) * τ) b = a := by simp [hb_fix]
      have hact_out : ∀ x, x ∉ s(a, b) → (sym2Swap s(a, b) * τ) x = τ x :=
        fun x hx ↦ sym2Swap_apply_of_notMem (hτ_out x hx)
      refine ⟨fun x ↦ ?_, fun x hxU ↦ ?_, fun x hx_ne ↦ ?_⟩
      · by_cases hx : x ∈ s(a, b)
        · rcases Sym2.mem_iff.mp hx with rfl | rfl
          · rw [hact_a, hact_b]
          · rw [hact_b, hact_a]
        · rw [hact_out x hx, hact_out (τ x) (hτ_out x hx), hτ_inv x]
      · have hxe : x ∉ s(a, b) := by
          rw [Sym2.mem_iff, not_or]
          exact ⟨fun h ↦ hxU (h ▸ haU), fun h ↦ hxU (h ▸ hbU)⟩
        rw [hact_out x hxe]; exact hτ_fix x (by simp [hxU])
      · by_cases hx : x ∈ s(a, b)
        · rcases Sym2.mem_iff.mp hx with rfl | rfl
          · rw [hact_a]; exact hab.2
          · rw [hact_b]; exact hab.2.symm
        · rw [hact_out x hx] at hx_ne ⊢; exact hτ_allow x hx_ne
    · rw [sequentialMatchingPMF_of_not_nonempty hne, PMF.mem_support_pure_iff] at hσ
      subst hσ
      exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ h ↦ (h rfl).elim⟩

private lemma pmf_measureReal_le_one {α : Type*} [MeasurableSpace α] (p : PMF α) (A : Set α) :
    p.toMeasure.real A ≤ 1 := by
  have : IsProbabilityMeasure p.toMeasure := inferInstance
  exact (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ

private lemma pmf_measureReal_mono_support {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) {A B : Set α}
    (h : ∀ x ∈ p.support, x ∈ A → x ∈ B) :
    p.toMeasure.real A ≤ p.toMeasure.real B := by
  refine ENNReal.toReal_mono (measure_ne_top p.toMeasure B) ?_
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
    PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hx : x ∈ p.support
  · by_cases hA : x ∈ A
    · simp [Set.indicator_of_mem hA, Set.indicator_of_mem (h x hx hA)]
    · simp [Set.indicator_of_notMem hA]
  · rw [PMF.mem_support_iff, not_not] at hx
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hx, hA, hB]

private lemma sequentialMatchingPMF_real_of_nonempty {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} {U : Finset (SimpleGraph.HalfEdge deg)}
    (hne : (allowedPairFinset U).Nonempty) (S : Set (Equiv.Perm (SimpleGraph.HalfEdge deg))) :
    (sequentialMatchingPMF U).toMeasure.real S =
      (#(allowedPairFinset U) : ℝ)⁻¹ *
        ∑ e ∈ allowedPairFinset U,
          (sequentialMatchingPMF (U.filter (· ∉ e))).toMeasure.real
            ((fun τ ↦ sym2Swap e * τ) ⁻¹' S) := by
  rw [Measure.real, sequentialMatchingPMF_of_nonempty hne,
    PMF.toMeasure_bind_apply _ _ _ MeasurableSet.of_discrete]
  have htsum :
      ∑' e : Sym2 (SimpleGraph.HalfEdge deg),
        uniformFinsetPMF (allowedPairFinset U) hne e *
          ((sequentialMatchingPMF (U.filter (· ∉ e))).map (fun τ ↦ sym2Swap e * τ)).toMeasure S =
        ∑ e ∈ allowedPairFinset U, (#(allowedPairFinset U) : ℝ≥0∞)⁻¹ *
          (sequentialMatchingPMF (U.filter (· ∉ e))).toMeasure
            ((fun τ ↦ sym2Swap e * τ) ⁻¹' S) := by
    rw [tsum_eq_sum (s := allowedPairFinset U)]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [uniformFinsetPMF_apply, ite_eq_left_iff.mpr fun h ↦ (h he).elim,
        ← PMF.toMeasure_map _ _ Measurable.of_discrete,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    · intro e he; simp [uniformFinsetPMF_apply, he]
  rw [htsum, ← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rfl

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have hexp := Real.exp_le_one_add_add_sq_div_of_le (c := 1) hx1 zero_le_one (by norm_num)
  norm_num at hexp
  have hsq : x ^ 2 ≤ x := by nlinarith
  linarith

private lemma exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hexp :=
    Real.exp_le_one_add_add_sq_div_of_le (c := 1) (abs_le.mp hx).2 zero_le_one (by norm_num)
  norm_num at hexp
  nlinarith [sq_nonneg x]

/-! ### 2. Potential-function disjoint stub-set bounds and Lemma 4.7 -/

private lemma card_filter_mem_sym2_le_two {α : Type*} [DecidableEq α] (S : Finset α)
    (e : Sym2 α) :
    #(S.filter (· ∈ e)) ≤ 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have hsub : S.filter (· ∈ s(u, v)) ⊆ ({u, v} : Finset α) := fun x hx ↦ by
      rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hx).2 with rfl | rfl <;> simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma step_avoid_subset_support {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {U S_A S_B : Finset (SimpleGraph.HalfEdge deg)} {e : Sym2 (SimpleGraph.HalfEdge deg)}
    (he : e ∈ allowedPairFinset U) :
    ∀ τ ∈ (sequentialMatchingPMF (U.filter (· ∉ e))).support,
      τ ∈ (fun τ ↦ sym2Swap e * τ) ⁻¹' {σ | ∀ h₁ ∈ U ∩ S_A, σ h₁ ∉ U ∩ S_B} →
        τ ∈ {τ | ∀ h₁ ∈ (U.filter (· ∉ e)) ∩ S_A, τ h₁ ∉ (U.filter (· ∉ e)) ∩ S_B} := by
  intro τ hτ_supp hσ h₁ hh₁ hτh₁
  rcases mem_allowedPairFinset.mp he with ⟨a, -, b, -, -, rfl⟩
  obtain ⟨hτ_inv, hτ_fix, -⟩ := sequentialMatchingPMF_support_spec _ _ rfl hτ_supp
  have ha_fix : τ a = a := hτ_fix a (by simp)
  have hb_fix : τ b = b := hτ_fix b (by simp)
  have hh₁e : h₁ ∉ s(a, b) := (Finset.mem_filter.mp (Finset.mem_inter.mp hh₁).1).2
  have hτ_out : τ h₁ ∉ s(a, b) := fun hmem ↦ by
    rw [Sym2.mem_iff] at hh₁e hmem
    rcases hmem with h | h
    · exact hh₁e (Or.inl (by simpa [hτ_inv h₁, ha_fix] using congrArg τ h))
    · exact hh₁e (Or.inr (by simpa [hτ_inv h₁, hb_fix] using congrArg τ h))
  have hact : (sym2Swap s(a, b) * τ) h₁ = τ h₁ :=
    sym2Swap_apply_of_notMem hτ_out
  exact hσ h₁ (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hh₁).1).1,
    (Finset.mem_inter.mp hh₁).2⟩) (hact ▸ Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hτh₁).1).1, (Finset.mem_inter.mp hτh₁).2⟩)

private lemma step_avoid_cross_zero {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {U S_A S_B : Finset (SimpleGraph.HalfEdge deg)} (hdisj : Disjoint S_A S_B)
    {e : Sym2 (SimpleGraph.HalfEdge deg)} (he : e ∈ allowedPairFinset U)
    (hA : ∃ h₁ ∈ U ∩ S_A, h₁ ∈ e) (hB : ∃ h₂ ∈ U ∩ S_B, h₂ ∈ e) :
    (sequentialMatchingPMF (U.filter (· ∉ e))).toMeasure.real
      ((fun τ ↦ sym2Swap e * τ) ⁻¹' {σ | ∀ h₁ ∈ U ∩ S_A, σ h₁ ∉ U ∩ S_B}) = 0 := by
  rcases mem_allowedPairFinset.mp he with ⟨a, -, b, -, -, rfl⟩
  rcases hA with ⟨h₁, hh₁, hh₁e⟩; rcases hB with ⟨h₂, hh₂, hh₂e⟩
  have hne12 : h₁ ≠ h₂ := fun heq ↦ Finset.disjoint_left.mp hdisj
    (Finset.mem_inter.mp hh₁).2 (heq ▸ (Finset.mem_inter.mp hh₂).2)
  have hzero : ∀ τ ∈ (sequentialMatchingPMF (U.filter (· ∉ s(a, b)))).support,
      τ ∉ (fun τ ↦ sym2Swap s(a, b) * τ) ⁻¹' {σ | ∀ h ∈ U ∩ S_A, σ h ∉ U ∩ S_B} := by
    intro τ hτ_supp hσ
    have hτ_fix := (sequentialMatchingPMF_support_spec _ _ rfl hτ_supp).2.1
    have hact_a : (sym2Swap s(a, b) * τ) a = b := by simp [hτ_fix a (by simp)]
    have hact_b : (sym2Swap s(a, b) * τ) b = a := by simp [hτ_fix b (by simp)]
    rcases Sym2.mem_iff.mp hh₁e with rfl | rfl <;> rcases Sym2.mem_iff.mp hh₂e with rfl | rfl
    · exact hne12 rfl
    · exact hσ _ hh₁ (hact_a.symm ▸ hh₂)
    · exact hσ _ hh₁ (hact_b.symm ▸ hh₂)
    · exact hne12 rfl
  refine le_antisymm ?_ measureReal_nonneg
  simpa using pmf_measureReal_mono_support (sequentialMatchingPMF (U.filter (· ∉ s(a, b))))
    (B := (∅ : Set _)) fun τ hτ hmem ↦ (hzero τ hτ hmem).elim

private lemma sequentialMatchingPMF_no_cross_of_potential {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} {S_A S_B : Finset (SimpleGraph.HalfEdge deg)}
    (hdisj : Disjoint S_A S_B) {M : ℕ} (hM_pos : 0 < M)
    (Good : Finset (SimpleGraph.HalfEdge deg) → Prop)
    (Φ : Finset (SimpleGraph.HalfEdge deg) → ℕ)
    (wA wB : Finset (SimpleGraph.HalfEdge deg) → Sym2 (SimpleGraph.HalfEdge deg) → ℕ)
    (hGood_step : ∀ U e, Good U → e ∈ allowedPairFinset U → Good (U.filter (· ∉ e)))
    (hcross : ∀ U, Good U → 0 < Φ U →
      Φ U ≤ #((allowedPairFinset U).filter (fun e ↦
        (∃ h₁ ∈ U ∩ S_A, h₁ ∈ e) ∧ (∃ h₂ ∈ U ∩ S_B, h₂ ∈ e))))
    (hstepA : ∀ U e, Good U → e ∈ allowedPairFinset U →
      (∃ h₁ ∈ U ∩ S_A, h₁ ∈ e) → ¬ (∃ h₂ ∈ U ∩ S_B, h₂ ∈ e) →
      Φ U ≤ Φ (U.filter (· ∉ e)) + wA U e ∧ wA U e ≤ 2 * M)
    (hstepB : ∀ U e, Good U → e ∈ allowedPairFinset U →
      ¬ (∃ h₁ ∈ U ∩ S_A, h₁ ∈ e) → (∃ h₂ ∈ U ∩ S_B, h₂ ∈ e) →
      Φ U ≤ Φ (U.filter (· ∉ e)) + wB U e ∧ wB U e ≤ 2 * M)
    (hstep0 : ∀ U e, Good U → e ∈ allowedPairFinset U →
      ¬ (∃ h₁ ∈ U ∩ S_A, h₁ ∈ e) → ¬ (∃ h₂ ∈ U ∩ S_B, h₂ ∈ e) → Φ U ≤ Φ (U.filter (· ∉ e)))
    (hsumA : ∀ U, Good U →
      ∑ e ∈ (allowedPairFinset U).filter (fun e ↦ ∃ h₁ ∈ U ∩ S_A, h₁ ∈ e), wA U e ≤ 2 * M * Φ U)
    (hsumB : ∀ U, Good U →
      ∑ e ∈ (allowedPairFinset U).filter (fun e ↦ ∃ h₂ ∈ U ∩ S_B, h₂ ∈ e), wB U e ≤ 2 * M * Φ U) :
    ∀ (n : ℕ) (U : Finset (SimpleGraph.HalfEdge deg)), #U = n → Good U →
      (sequentialMatchingPMF U).toMeasure.real {σ | ∀ h₁ ∈ U ∩ S_A, σ h₁ ∉ U ∩ S_B} ≤
        Real.exp (-((Φ U : ℕ) : ℝ) / (8 * (M : ℝ))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hcard hGood
    by_cases hΦ0 : Φ U = 0
    · simp only [hΦ0, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero]
      exact pmf_measureReal_le_one _ _
    have hΦ_pos : 0 < Φ U := Nat.pos_of_ne_zero hΦ0
    let pA : Sym2 (SimpleGraph.HalfEdge deg) → Prop := fun e ↦ ∃ h₁ ∈ U ∩ S_A, h₁ ∈ e
    let pB : Sym2 (SimpleGraph.HalfEdge deg) → Prop := fun e ↦ ∃ h₂ ∈ U ∩ S_B, h₂ ∈ e
    let E_AB := (allowedPairFinset U).filter (fun e ↦ pA e ∧ pB e)
    have hE_AB : Φ U ≤ #E_AB := hcross U hGood hΦ_pos
    have hne : (allowedPairFinset U).Nonempty := by
      obtain ⟨e, he⟩ := Finset.card_pos.mp (lt_of_lt_of_le hΦ_pos hE_AB)
      exact ⟨e, (Finset.mem_filter.mp he).1⟩
    let f : ℝ := Real.exp (-((Φ U : ℕ) : ℝ) / (8 * (M : ℝ)))
    have hf_nonneg : 0 ≤ f := (Real.exp_pos _).le
    have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    let g : Sym2 (SimpleGraph.HalfEdge deg) → ℝ := fun e ↦
      if pA e ∧ pB e then 0
      else if pA e then f * Real.exp ((wA U e : ℝ) / (8 * (M : ℝ)))
      else if pB e then f * Real.exp ((wB U e : ℝ) / (8 * (M : ℝ)))
      else f
    have hterm : ∀ e ∈ allowedPairFinset U,
        (sequentialMatchingPMF (U.filter (· ∉ e))).toMeasure.real
          ((fun τ ↦ sym2Swap e * τ) ⁻¹' {σ | ∀ h₁ ∈ U ∩ S_A, σ h₁ ∉ U ∩ S_B}) ≤ g e := by
      intro e he
      let U' := U.filter (· ∉ e)
      have hlt : #U' < n := hcard ▸ card_filter_notMem_lt_of_mem_allowedPairFinset he
      by_cases hpAB : pA e ∧ pB e
      · simp only [g, ite_eq_left_iff.mpr fun h ↦ (h hpAB).elim]
        rw [step_avoid_cross_zero hdisj he hpAB.1 hpAB.2]
      · have hstep := pmf_measureReal_mono_support (sequentialMatchingPMF U')
          (step_avoid_subset_support (S_A := S_A) (S_B := S_B) he)
        have hle := hstep.trans (ih #U' hlt U' rfl (hGood_step U e hGood he))
        simp only [g, ite_eq_right_iff.mpr fun h ↦ (hpAB h).elim]
        by_cases hpA : pA e
        · have hnotB : ¬ pB e := fun h ↦ hpAB ⟨hpA, h⟩
          obtain ⟨hsub, _⟩ := hstepA U e hGood he hpA hnotB
          rw [ite_eq_left_iff.mpr fun h ↦ (h hpA).elim]
          refine hle.trans ?_
          rw [← Real.exp_add, ← add_div]
          refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
          have : (Φ U : ℝ) ≤ (Φ U' : ℝ) + (wA U e : ℝ) := by exact_mod_cast hsub
          linarith
        · rw [ite_eq_right_iff.mpr fun h ↦ (hpA h).elim]
          by_cases hpB : pB e
          · obtain ⟨hsub, _⟩ := hstepB U e hGood he hpA hpB
            rw [ite_eq_left_iff.mpr fun h ↦ (h hpB).elim]
            refine hle.trans ?_
            rw [← Real.exp_add, ← add_div]
            refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
            have : (Φ U : ℝ) ≤ (Φ U' : ℝ) + (wB U e : ℝ) := by exact_mod_cast hsub
            linarith
          · rw [ite_eq_right_iff.mpr fun h ↦ (hpB h).elim]
            refine hle.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity)))
            have : (Φ U : ℝ) ≤ (Φ U' : ℝ) := by exact_mod_cast hstep0 U e hGood he hpA hpB
            linarith
    have hpt : ∀ e ∈ allowedPairFinset U,
        g e ≤ f * (1 - (if pA e ∧ pB e then (1 : ℝ) else 0) +
          (if pA e then (wA U e : ℝ) / (4 * (M : ℝ)) else 0) +
          (if pB e then (wB U e : ℝ) / (4 * (M : ℝ)) else 0)) := by
      intro e he
      by_cases hpAB : pA e ∧ pB e
      · simp only [g, ite_eq_left_iff.mpr fun h ↦ (h hpAB).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hpAB.1).elim, ite_eq_left_iff.mpr fun h ↦ (h hpAB.2).elim]
        nlinarith [show (0 : ℝ) ≤ (wA U e : ℝ) / (4 * (M : ℝ)) by positivity,
          show (0 : ℝ) ≤ (wB U e : ℝ) / (4 * (M : ℝ)) by positivity]
      · by_cases hpA : pA e
        · have hnotB : ¬ pB e := fun h ↦ hpAB ⟨hpA, h⟩
          have hw1 : (wA U e : ℝ) / (8 * (M : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr
            (by exact_mod_cast (hstepA U e hGood he hpA hnotB).2.trans (by omega : 2 * M ≤ 8 * M))
          have hexp := exp_sub_one_le_two_mul (by positivity) hw1
          have hmul : 2 * ((wA U e : ℝ) / (8 * (M : ℝ))) = (wA U e : ℝ) / (4 * (M : ℝ)) := by ring
          simp only [g, ite_eq_right_iff.mpr fun h ↦ (hpAB h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hpA).elim, ite_eq_right_iff.mpr fun h ↦ (hnotB h).elim]
          exact mul_le_mul_of_nonneg_left (by linarith) hf_nonneg
        · by_cases hpB : pB e
          · have hw1 : (wB U e : ℝ) / (8 * (M : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr
              (by exact_mod_cast (hstepB U e hGood he hpA hpB).2.trans (by omega : 2 * M ≤ 8 * M))
            have hexp := exp_sub_one_le_two_mul (by positivity) hw1
            have hmul : 2 * ((wB U e : ℝ) / (8 * (M : ℝ))) = (wB U e : ℝ) / (4 * (M : ℝ)) := by
              ring
            simp only [g, ite_eq_right_iff.mpr fun h ↦ (hpAB h).elim,
              ite_eq_right_iff.mpr fun h ↦ (hpA h).elim, ite_eq_left_iff.mpr fun h ↦ (h hpB).elim]
            exact mul_le_mul_of_nonneg_left (by linarith) hf_nonneg
          · simp only [g, ite_eq_right_iff.mpr fun h ↦ (hpAB h).elim,
              ite_eq_right_iff.mpr fun h ↦ (hpA h).elim, ite_eq_right_iff.mpr fun h ↦ (hpB h).elim]
            linarith
    have hsumA_le :
        ∑ e ∈ (allowedPairFinset U).filter pA, (wA U e : ℝ) / (4 * (M : ℝ)) ≤ (Φ U : ℝ) / 2 := by
      have hreal : (∑ e ∈ (allowedPairFinset U).filter pA, (wA U e : ℝ)) ≤
          2 * (M : ℝ) * (Φ U : ℝ) := by exact_mod_cast hsumA U hGood
      rw [← Finset.sum_div]
      calc
        _ ≤ (2 * (M : ℝ) * (Φ U : ℝ)) / (4 * (M : ℝ)) := div_le_div_of_nonneg_right hreal
          (by positivity)
        _ = (Φ U : ℝ) / 2 := by field_simp [hM_real.ne']; norm_num
    have hsumB_le :
        ∑ e ∈ (allowedPairFinset U).filter pB, (wB U e : ℝ) / (4 * (M : ℝ)) ≤ (Φ U : ℝ) / 2 := by
      have hreal : (∑ e ∈ (allowedPairFinset U).filter pB, (wB U e : ℝ)) ≤
          2 * (M : ℝ) * (Φ U : ℝ) := by exact_mod_cast hsumB U hGood
      rw [← Finset.sum_div]
      calc
        _ ≤ (2 * (M : ℝ) * (Φ U : ℝ)) / (4 * (M : ℝ)) := div_le_div_of_nonneg_right hreal
          (by positivity)
        _ = (Φ U : ℝ) / 2 := by field_simp [hM_real.ne']; norm_num
    have hsum_g : ∑ e ∈ allowedPairFinset U, g e ≤ f * (#(allowedPairFinset U) : ℝ) := by
      calc
        ∑ e ∈ allowedPairFinset U, g e
          ≤ ∑ e ∈ allowedPairFinset U,
              f * (1 - (if pA e ∧ pB e then (1 : ℝ) else 0) +
                (if pA e then (wA U e : ℝ) / (4 * (M : ℝ)) else 0) +
                (if pB e then (wB U e : ℝ) / (4 * (M : ℝ)) else 0)) := Finset.sum_le_sum hpt
        _ = f * ((#(allowedPairFinset U) : ℝ) - (#E_AB : ℝ) +
              (∑ e ∈ (allowedPairFinset U).filter pA, (wA U e : ℝ) / (4 * (M : ℝ))) +
              (∑ e ∈ (allowedPairFinset U).filter pB, (wB U e : ℝ) / (4 * (M : ℝ)))) := by
            rw [← Finset.mul_sum]; congr 1
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              nsmul_eq_mul, mul_one, Finset.sum_ite, E_AB]; ring
        _ ≤ f * (#(allowedPairFinset U) : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ hf_nonneg
            have h1 : (Φ U : ℝ) ≤ (#E_AB : ℝ) := by exact_mod_cast hE_AB
            linarith
    have hW_pos : (0 : ℝ) < (#(allowedPairFinset U) : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    rw [sequentialMatchingPMF_real_of_nonempty hne]
    calc
      _ ≤ (#(allowedPairFinset U) : ℝ)⁻¹ * ∑ e ∈ allowedPairFinset U, g e :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ ≤ (#(allowedPairFinset U) : ℝ)⁻¹ * (f * (#(allowedPairFinset U) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_g (by positivity)
      _ = f := by field_simp [hW_pos.ne']

/-- Non-asymptotic sequential connection bound for two disjoint half-edge sets `S_A`, `S_B` lying
in allowed compartments `i` and `j`: if at most `M` stubs in `U` lie in compartments allowed from
`i` and from `j`, then the probability that `sequentialMatchingPMF U` creates no edge between
`U ∩ S_A` and `U ∩ S_B` is at most
`Real.exp (- ((#(U ∩ S_A) * #(U ∩ S_B) : ℕ) : ℝ) / (8 * M))`. -/
theorem sequentialMatchingPMF_no_pair_le_exp {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} {U S_A S_B : Finset (SimpleGraph.HalfEdge deg)}
    (hdisj : Disjoint S_A S_B) {i j : CompartmentIdx d k} (hij : AreAllowedCompartments i j)
    (hA : ∀ h ∈ S_A, h.1.1 = i) (hB : ∀ h ∈ S_B, h.1.1 = j) {M : ℕ} (hM_pos : 0 < M)
    (hMi : #(U.filter (fun h ↦ AreAllowedCompartments i h.1.1)) ≤ M)
    (hMj : #(U.filter (fun h ↦ AreAllowedCompartments j h.1.1)) ≤ M) :
    (sequentialMatchingPMF U).toMeasure.real {σ | ∀ h₁ ∈ U ∩ S_A, σ h₁ ∉ U ∩ S_B} ≤
      Real.exp (-((#(U ∩ S_A) * #(U ∩ S_B) : ℕ) : ℝ) / (8 * (M : ℝ))) := by
  let Good : Finset (SimpleGraph.HalfEdge deg) → Prop := fun V ↦
    #(V.filter (fun h ↦ AreAllowedCompartments i h.1.1)) ≤ M ∧
      #(V.filter (fun h ↦ AreAllowedCompartments j h.1.1)) ≤ M
  let Φ : Finset (SimpleGraph.HalfEdge deg) → ℕ := fun V ↦ #(V ∩ S_A) * #(V ∩ S_B)
  have hdisj_eq : ∀ (V S : Finset (SimpleGraph.HalfEdge deg))
      (e : Sym2 (SimpleGraph.HalfEdge deg)),
      (¬ ∃ h ∈ V ∩ S, h ∈ e) → (V.filter (· ∉ e)) ∩ S = V ∩ S := by
    intro V S e hno; ext x; simp only [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨hx.1.1, hx.2⟩, fun hx ↦ ⟨⟨hx.1, fun hxe ↦ hno ⟨x, Finset.mem_inter.mpr hx,
      hxe⟩⟩, hx.2⟩⟩
  have hsub_ge : ∀ (V S : Finset (SimpleGraph.HalfEdge deg))
      (e : Sym2 (SimpleGraph.HalfEdge deg)), #(V ∩ S) ≤ #((V.filter (· ∉ e)) ∩ S) + 2 := by
    intro V S e
    have hpart := (Finset.card_filter_add_card_filter_not (s := V ∩ S) (· ∉ e)).symm
    have h1 : (V ∩ S).filter (· ∉ e) = (V.filter (· ∉ e)) ∩ S := by
      ext x; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
    have h2 : {a ∈ V ∩ S | ¬ a ∉ e} = (V ∩ S).filter (· ∈ e) := by ext x; simp
    rw [h1, h2] at hpart; linarith [card_filter_mem_sym2_le_two (V ∩ S) e]
  have htouch : ∀ (V S : Finset (SimpleGraph.HalfEdge deg)) (c : CompartmentIdx d k),
      (∀ h ∈ S, h.1.1 = c) →
      #(V.filter (fun h ↦ AreAllowedCompartments c h.1.1)) ≤ M →
      #((allowedPairFinset V).filter (fun e ↦ ∃ h ∈ V ∩ S, h ∈ e)) ≤ #(V ∩ S) * M := by
    intro V S c hS hMc
    let f : SimpleGraph.HalfEdge deg → Finset (Sym2 (SimpleGraph.HalfEdge deg)) :=
      fun h ↦ (V.filter (fun h' ↦ AreAllowedHalfEdges h h')).image (fun h' ↦ s(h, h'))
    have hsub : (allowedPairFinset V).filter (fun e ↦ ∃ h ∈ V ∩ S, h ∈ e) ⊆ (V ∩ S).biUnion f := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨he_all, h, hhVS, hhe⟩
      rcases mem_allowedPairFinset.mp he_all with ⟨h₁, hh₁, h₂, hh₂, hall, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨h, hhVS, Finset.mem_image.mpr ?_⟩
      rcases Sym2.mem_iff.mp hhe with rfl | rfl
      · exact ⟨h₂, Finset.mem_filter.mpr ⟨hh₂, hall⟩, rfl⟩
      · exact ⟨h₁, Finset.mem_filter.mpr ⟨hh₁, hall.symm⟩, Sym2.eq_swap⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc
      ∑ h ∈ V ∩ S, #(f h) ≤ ∑ _h ∈ V ∩ S, M := Finset.sum_le_sum fun h hh ↦ by
        have hcomp : h.1.1 = c := hS h (Finset.mem_inter.mp hh).2
        exact Finset.card_image_le.trans ((Finset.card_le_card fun h' hh' ↦ by
          rw [Finset.mem_filter] at hh' ⊢
          exact ⟨hh'.1, hcomp ▸ (areAllowedHalfEdges_iff.mp hh'.2).2⟩).trans hMc)
      _ = #(V ∩ S) * M := by simp [Finset.sum_const]
  refine sequentialMatchingPMF_no_cross_of_potential hdisj hM_pos Good Φ
    (fun V _ ↦ 2 * #(V ∩ S_B)) (fun V _ ↦ 2 * #(V ∩ S_A))
    (fun V e hV _ ↦ ⟨(Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.filter_subset _ V))).trans hV.1, (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.filter_subset _ V))).trans hV.2⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ #U U rfl ⟨hMi, hMj⟩
  · intro V _ _
    dsimp only [Φ]
    rw [← Finset.card_product (V ∩ S_A) (V ∩ S_B)]
    refine (Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_).le
    · rintro ⟨h₁, h₂⟩ hp
      rw [Finset.mem_product] at hp
      have h₁A := (Finset.mem_inter.mp hp.1).2; have h₂B := (Finset.mem_inter.mp hp.2).2
      have hne : h₁ ≠ h₂ := fun heq ↦ Finset.disjoint_left.mp hdisj h₁A (heq ▸ h₂B)
      exact Finset.mem_filter.mpr ⟨mk_mem_allowedPairFinset.mpr ⟨(Finset.mem_inter.mp hp.1).1,
        (Finset.mem_inter.mp hp.2).1, areAllowedHalfEdges_iff.mpr ⟨hne,
        (hA h₁ h₁A).symm ▸ (hB h₂ h₂B).symm ▸ hij⟩⟩, ⟨h₁, hp.1, Sym2.mem_mk_left _ _⟩,
        ⟨h₂, hp.2, Sym2.mem_mk_right _ _⟩⟩
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      rw [Finset.mem_product] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨hab, rfl⟩
      · rfl
      · exact (Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hp₁.1).2
          (hab ▸ (Finset.mem_inter.mp hp₂.2).2)).elim
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨he_all, ⟨h₁, hh₁, h₁e⟩, ⟨h₂, hh₂, h₂e⟩⟩
      have hne : h₁ ≠ h₂ := fun heq ↦ Finset.disjoint_left.mp hdisj
        (Finset.mem_inter.mp hh₁).2 (heq ▸ (Finset.mem_inter.mp hh₂).2)
      refine ⟨(h₁, h₂), Finset.mem_product.mpr ⟨hh₁, hh₂⟩, ?_⟩
      rcases mem_allowedPairFinset.mp he_all with ⟨x, -, y, -, -, rfl⟩
      rcases Sym2.mem_iff.mp h₁e with rfl | rfl <;> rcases Sym2.mem_iff.mp h₂e with rfl | rfl
      · exact (hne rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hne rfl).elim
  · intro V e hV _ _ hnotB
    have hbM : #(V ∩ S_B) ≤ M := (Finset.card_le_card fun h hh ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_inter.mp hh).1, (hB h (Finset.mem_inter.mp hh).2) ▸
        areAllowedCompartments_refl j⟩).trans hV.2
    refine ⟨?_, Nat.mul_le_mul_left 2 hbM⟩
    simpa [Φ, hdisj_eq V S_B e hnotB, Nat.add_mul] using
      Nat.mul_le_mul_right #(V ∩ S_B) (hsub_ge V S_A e)
  · intro V e hV _ hnotA _
    have haM : #(V ∩ S_A) ≤ M := (Finset.card_le_card fun h hh ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_inter.mp hh).1, (hA h (Finset.mem_inter.mp hh).2) ▸
        areAllowedCompartments_refl i⟩).trans hV.1
    refine ⟨?_, Nat.mul_le_mul_left 2 haM⟩
    simpa [Φ, hdisj_eq V S_A e hnotA, Nat.mul_add, mul_comm #(V ∩ S_A) 2] using
      Nat.mul_le_mul_left #(V ∩ S_A) (hsub_ge V S_B e)
  · intro V e _ _ hnotA hnotB
    simp [Φ, hdisj_eq V S_A e hnotA, hdisj_eq V S_B e hnotB]
  · intro V hV
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (Nat.mul_le_mul_right _ (htouch V S_A i hA hV.1)).trans_eq (by simp [Φ]; ring)
  · intro V hV
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (Nat.mul_le_mul_right _ (htouch V S_B j hB hV.2)).trans_eq (by simp [Φ]; ring)

/-! ### 2B. Global multi-compartment potential bound and Lemma 4.7 -/

private noncomputable def crossCompPotential {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (U S_A S_B : Finset (SimpleGraph.HalfEdge deg)) : ℕ :=
  ∑ i : CompartmentIdx d k,
    #(U.filter (fun h ↦ h ∈ S_A ∧ h.1.1 = i)) * #(U.filter (fun h ↦ h ∈ S_B ∧ h.1.1 = i))

private noncomputable def touchWeight {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (U S_target S_partner : Finset (SimpleGraph.HalfEdge deg))
    (e : Sym2 (SimpleGraph.HalfEdge deg)) : ℕ :=
  ∑ h ∈ (U ∩ S_target).filter (· ∈ e), #(U.filter (fun h' ↦ h' ∈ S_partner ∧ h'.1.1 = h.1.1))

private lemma crossCompPotential_sub_of_disjoint {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (U S_A S_B : Finset (SimpleGraph.HalfEdge deg))
    {e : Sym2 (SimpleGraph.HalfEdge deg)} (hnoB : ¬ ∃ h₂ ∈ U ∩ S_B, h₂ ∈ e) :
    crossCompPotential U S_A S_B =
      crossCompPotential (U.filter (· ∉ e)) S_A S_B + touchWeight U S_A S_B e := by
  let U' := U.filter (· ∉ e)
  have hb_eq : ∀ i : CompartmentIdx d k,
      #(U'.filter (fun h ↦ h ∈ S_B ∧ h.1.1 = i)) =
        #(U.filter (fun h ↦ h ∈ S_B ∧ h.1.1 = i)) := by
    intro i; congr 1; ext h; simp only [U', Finset.mem_filter]
    exact ⟨fun ⟨⟨hU, _⟩, hB, hi⟩ ↦ ⟨hU, hB, hi⟩,
      fun ⟨hU, hB, hi⟩ ↦ ⟨⟨hU, fun hhe ↦ hnoB ⟨h, Finset.mem_inter.mpr ⟨hU, hB⟩, hhe⟩⟩, hB, hi⟩⟩
  have ha_eq : ∀ i : CompartmentIdx d k,
      #(U.filter (fun h ↦ h ∈ S_A ∧ h.1.1 = i)) =
        #(U'.filter (fun h ↦ h ∈ S_A ∧ h.1.1 = i)) +
          #((U ∩ S_A).filter (fun h ↦ h ∈ e ∧ h.1.1 = i)) := by
    intro i
    rw [← Finset.card_filter_add_card_filter_not (s := U.filter (fun h ↦ h ∈ S_A ∧ h.1.1 = i))
      (· ∉ e)]
    congr 1
    · congr 1; ext h; simp [U']; tauto
    · congr 1; ext h; simp; tauto
  calc
    crossCompPotential U S_A S_B
      = ∑ i, (#(U'.filter (fun h ↦ h ∈ S_A ∧ h.1.1 = i)) +
          #((U ∩ S_A).filter (fun h ↦ h ∈ e ∧ h.1.1 = i))) *
            #(U'.filter (fun h ↦ h ∈ S_B ∧ h.1.1 = i)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [ha_eq i, hb_eq i]
    _ = crossCompPotential U' S_A S_B + ∑ i, #((U ∩ S_A).filter (fun h ↦ h ∈ e ∧ h.1.1 = i)) *
          #(U.filter (fun h ↦ h ∈ S_B ∧ h.1.1 = i)) := by
        simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hb_eq i]
    _ = crossCompPotential U' S_A S_B + touchWeight U S_A S_B e := by
        congr 1
        rw [touchWeight, ← Finset.sum_fiberwise_of_maps_to
          (g := fun h : SimpleGraph.HalfEdge deg ↦ h.1.1) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfilt : ((U ∩ S_A).filter (· ∈ e)).filter (fun h ↦ h.1.1 = i) =
            (U ∩ S_A).filter (fun h ↦ h ∈ e ∧ h.1.1 = i) := by
          ext h; simp [Finset.mem_filter]; tauto
        rw [hfilt, Finset.sum_congr rfl fun h hh ↦ by rw [(Finset.mem_filter.mp hh).2.2],
          Finset.sum_const, smul_eq_mul]

private lemma sum_touchWeight_le {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (U S_target S_partner : Finset (SimpleGraph.HalfEdge deg))
    (E : Finset (Sym2 (SimpleGraph.HalfEdge deg))) (hE : E ⊆ allowedPairFinset U) {M : ℕ}
    (hM : ∀ i : CompartmentIdx d k, #(U.filter (fun h ↦ AreAllowedCompartments i h.1.1)) ≤ M) :
    ∑ e ∈ E, touchWeight U S_target S_partner e ≤
      M * crossCompPotential U S_target S_partner := by
  let b : SimpleGraph.HalfEdge deg → ℕ :=
    fun h ↦ #(U.filter (fun h' ↦ h' ∈ S_partner ∧ h'.1.1 = h.1.1))
  have hswap : ∑ e ∈ E, touchWeight U S_target S_partner e =
      ∑ h ∈ U ∩ S_target, #(E.filter (fun e ↦ h ∈ e)) * b h := by
    trans ∑ e ∈ E, ∑ h ∈ U ∩ S_target, if h ∈ e then b h else 0
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [touchWeight, Finset.sum_filter]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun h _ ↦ by simp [Finset.sum_ite, Finset.sum_const]
  have hdeg_h : ∀ h ∈ U ∩ S_target, #(E.filter (fun e ↦ h ∈ e)) ≤ M := fun h _ ↦ by
    have hsub : E.filter (fun e ↦ h ∈ e) ⊆
        (U.filter (fun h' ↦ AreAllowedCompartments h.1.1 h'.1.1)).image (fun h' ↦ s(h, h')) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, hhe⟩
      rcases mem_allowedPairFinset.mp (hE heE) with ⟨h₁, hh₁, h₂, hh₂, hall, rfl⟩
      rcases Sym2.mem_iff.mp hhe with rfl | rfl
      · exact Finset.mem_image.mpr ⟨h₂, Finset.mem_filter.mpr ⟨hh₂,
          (areAllowedHalfEdges_iff.mp hall).2⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨h₁, Finset.mem_filter.mpr ⟨hh₁,
          (areAllowedHalfEdges_iff.mp hall.symm).2⟩, Sym2.eq_swap⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hM h.1.1))
  calc
    ∑ e ∈ E, touchWeight U S_target S_partner e
      = ∑ h ∈ U ∩ S_target, #(E.filter (fun e ↦ h ∈ e)) * b h := hswap
    _ ≤ ∑ h ∈ U ∩ S_target, M * b h :=
        Finset.sum_le_sum fun h hh ↦ Nat.mul_le_mul_right _ (hdeg_h h hh)
    _ = M * ∑ h ∈ U ∩ S_target, b h := (Finset.mul_sum _ _ _).symm
    _ = M * crossCompPotential U S_target S_partner := by
        congr 1
        rw [crossCompPotential, ← Finset.sum_fiberwise_of_maps_to
          (g := fun h : SimpleGraph.HalfEdge deg ↦ h.1.1) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfilt : (U ∩ S_target).filter (fun h ↦ h.1.1 = i) =
            U.filter (fun h ↦ h ∈ S_target ∧ h.1.1 = i) := by
          ext h; simp [Finset.mem_filter, Finset.mem_inter]; tauto
        have hconst : ∑ h ∈ U.filter (fun h ↦ h ∈ S_target ∧ h.1.1 = i), b h =
            ∑ _h ∈ U.filter (fun h ↦ h ∈ S_target ∧ h.1.1 = i),
              #(U.filter (fun h' ↦ h' ∈ S_partner ∧ h'.1.1 = i)) :=
          Finset.sum_congr rfl fun h hh ↦ by simp [b, (Finset.mem_filter.mp hh).2.2]
        rw [hfilt, hconst, Finset.sum_const, smul_eq_mul]

/-- Non-asymptotic global multi-compartment sequential connection bound for arbitrary disjoint
half-edge sets `S_A`, `S_B`: summing intra-compartment cross-pair counts across all compartments
gives an exponential upper bound on the probability that no edge joins `U ∩ S_A` to `U ∩ S_B`. -/
theorem sequentialMatchingPMF_no_global_pair_le_exp {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {U S_A S_B : Finset (SimpleGraph.HalfEdge deg)}
    (hdisj : Disjoint S_A S_B) {M : ℕ} (hM_pos : 0 < M)
    (hM : ∀ i : CompartmentIdx d k, #(U.filter (fun h ↦ AreAllowedCompartments i h.1.1)) ≤ M) :
    (sequentialMatchingPMF U).toMeasure.real {σ | ∀ h₁ ∈ U ∩ S_A, σ h₁ ∉ U ∩ S_B} ≤
      Real.exp (-((∑ i : CompartmentIdx d k,
        #(U.filter (fun h ↦ h ∈ S_A ∧ h.1.1 = i)) *
          #(U.filter (fun h ↦ h ∈ S_B ∧ h.1.1 = i)) : ℕ) : ℝ) / (8 * (M : ℝ))) := by
  let Good : Finset (SimpleGraph.HalfEdge deg) → Prop := fun V ↦
    ∀ i : CompartmentIdx d k, #(V.filter (fun h ↦ AreAllowedCompartments i h.1.1)) ≤ M
  let Φ : Finset (SimpleGraph.HalfEdge deg) → ℕ := fun V ↦ crossCompPotential V S_A S_B
  have htw_le : ∀ V S₁ S₂ e, Good V → touchWeight V S₁ S₂ e ≤ 2 * M := fun V S₁ S₂ e hV ↦ by
    calc
      touchWeight V S₁ S₂ e ≤ ∑ _h ∈ (V ∩ S₁).filter (· ∈ e), M := Finset.sum_le_sum fun h _ ↦
        (Finset.card_le_card fun h' hh' ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hh').1, (Finset.mem_filter.mp hh').2.2 ▸
            areAllowedCompartments_refl h.1.1⟩).trans (hV h.1.1)
      _ = #((V ∩ S₁).filter (· ∈ e)) * M := by simp [Finset.sum_const]
      _ ≤ 2 * M := Nat.mul_le_mul_right M (card_filter_mem_sym2_le_two _ e)
  have hsymm : ∀ V, crossCompPotential V S_B S_A = Φ V := fun V ↦
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine sequentialMatchingPMF_no_cross_of_potential hdisj hM_pos Good Φ
    (fun V e ↦ touchWeight V S_A S_B e) (fun V e ↦ touchWeight V S_B S_A e)
    (fun V e hV _ i ↦ (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.filter_subset _ V))).trans (hV i))
    ?_ ?_ ?_ ?_ ?_ ?_ #U U rfl hM
  · intro V _ _
    let T := (Finset.univ : Finset (CompartmentIdx d k)).sigma fun i ↦
      (V.filter (fun h ↦ h ∈ S_A ∧ h.1.1 = i)) ×ˢ (V.filter (fun h ↦ h ∈ S_B ∧ h.1.1 = i))
    have hT : #T = Φ V := by simp [T, Φ, crossCompPotential]
    rw [← hT]
    refine Finset.card_le_card_of_injOn (fun x ↦ s(x.2.1, x.2.2)) ?_ ?_
    · rintro ⟨i, h₁, h₂⟩ hx
      simp only [T, Finset.coe_sigma, Finset.mem_coe, Finset.mem_univ, true_and,
        Finset.mem_product, Finset.mem_filter, Set.mem_sigma_iff] at hx
      have hne : h₁ ≠ h₂ := fun heq ↦ Finset.disjoint_left.mp hdisj hx.1.2.1 (heq ▸ hx.2.2.1)
      simp only [Finset.mem_coe, Finset.mem_filter, mk_mem_allowedPairFinset, Finset.mem_inter]
      exact ⟨⟨hx.1.1, hx.2.1, areAllowedHalfEdges_iff.mpr
        ⟨hne, hx.1.2.2.symm ▸ hx.2.2.2.symm ▸ areAllowedCompartments_refl i⟩⟩,
        ⟨h₁, ⟨hx.1.1, hx.1.2.1⟩, Sym2.mem_mk_left _ _⟩,
        ⟨h₂, ⟨hx.2.1, hx.2.2.1⟩, Sym2.mem_mk_right _ _⟩⟩
    · rintro ⟨i, a₁, b₁⟩ hx₁ ⟨j, a₂, b₂⟩ hx₂ heq
      simp only [T, Finset.coe_sigma, Finset.mem_coe, Finset.mem_univ, true_and,
        Finset.mem_product, Finset.mem_filter, Set.mem_sigma_iff] at hx₁ hx₂
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨hab, rfl⟩
      · have hij : i = j := hx₁.1.2.2.symm.trans hx₂.1.2.2; subst hij; rfl
      · exfalso
        have ha₁ : a₁ ∈ S_A := hx₁.1.2.1
        have hb₂ : b₂ ∈ S_B := hx₂.2.2.1
        have ha_eq : a₁ = b₂ := hab
        exact Finset.disjoint_left.mp hdisj ha₁ (ha_eq ▸ hb₂)
  · intro V e hV _ _ hnotB
    exact ⟨(crossCompPotential_sub_of_disjoint V S_A S_B hnotB).le, htw_le V S_A S_B e hV⟩
  · intro V e hV _ hnotA _
    have hsub := crossCompPotential_sub_of_disjoint V S_B S_A hnotA
    rw [hsymm, hsymm] at hsub
    exact ⟨hsub.le, htw_le V S_B S_A e hV⟩
  · intro V e _ _ hnotA hnotB
    have hsub := crossCompPotential_sub_of_disjoint V S_A S_B hnotB
    have htw0 : touchWeight V S_A S_B e = 0 := Finset.sum_eq_zero fun h hh ↦
      (hnotA ⟨h, (Finset.mem_filter.mp hh).1, (Finset.mem_filter.mp hh).2⟩).elim
    change Φ V ≤ Φ (V.filter (· ∉ e))
    rw [show Φ V = crossCompPotential V S_A S_B by rfl, hsub, htw0, add_zero]
  · intro V hV
    exact (sum_touchWeight_le V S_A S_B
      ((allowedPairFinset V).filter (fun e ↦ ∃ h₁ ∈ V ∩ S_A, h₁ ∈ e))
      (Finset.filter_subset _ _) hV).trans (Nat.mul_le_mul_right _ (by omega))
  · intro V hV
    have h := sum_touchWeight_le V S_B S_A
      ((allowedPairFinset V).filter (fun e ↦ ∃ h₂ ∈ V ∩ S_B, h₂ ∈ e))
      (Finset.filter_subset _ _) hV
    rw [hsymm] at h
    exact h.trans (Nat.mul_le_mul_right _ (by omega))

private lemma no_adj_subset_no_halfEdge {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {A B : Finset (CompartmentVertex d k m)}
    (hdisj : Disjoint A B) :
    ∀ σ ∈ (sequentialMatchingPMF (Finset.univ : Finset (SimpleGraph.HalfEdge deg))).support,
      σ ∈ {σ | ¬ ∃ x ∈ A, ∃ y ∈ B, (toCompartmentGraph σ).Adj x y} →
        σ ∈ {σ | ∀ h₁ ∈ Finset.univ ∩ Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦
          h.1 ∈ A), σ h₁ ∉ Finset.univ ∩ Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦
            h.1 ∈ B)} := by
  intro σ hσ hno h₁ hh₁ hσh₁
  rw [Finset.univ_inter, Finset.mem_filter] at hh₁ hσh₁
  have hinv := (sequentialMatchingPMF_support_spec _ _ rfl hσ).1
  have hne : h₁ ≠ σ h₁ := fun heq ↦ Finset.disjoint_left.mp hdisj hh₁.2 (heq ▸ hσh₁.2)
  exact hno ⟨h₁.1, hh₁.2, (σ h₁).1, hσh₁.2,
    (toCompartmentGraph_adj σ _ _).mpr ⟨h₁, σ h₁, hne, rfl, hinv h₁, rfl, rfl⟩⟩

private lemma card_compartment_vertex_le_halfEdge {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (A : Finset (CompartmentVertex d k m))
    (hdeg : ∀ x ∈ A, 1 ≤ deg x) (i : CompartmentIdx d k) :
    #(A.filter (fun x ↦ x.1 = i)) ≤
      #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1 ∈ A ∧ h.1.1 = i)) := by
  rw [← Finset.card_attach (s := A.filter (fun x ↦ x.1 = i))]
  refine Finset.card_le_card_of_injOn
    (fun x ↦ (⟨x.1, ⟨0, hdeg x.1 (Finset.mem_filter.mp x.2).1⟩⟩ : SimpleGraph.HalfEdge deg))
    (fun x _ ↦ by have hx := Finset.mem_filter.mp x.2; simp [hx.1, hx.2])
    (fun _ _ _ _ heq ↦ Subtype.ext (congrArg Sigma.fst heq))

/-- Global multi-compartment non-connection bound on `compartmentModelMeasure deg`: for arbitrary
disjoint vertex sets `A, B` of degree-at-least-1 vertices, if at most `M` stubs across the whole
model lie within allowed compartments of any single compartment, then the probability of having no
edge between `A` and `B` is at most
`Real.exp (- ((∑ i, #(A ∩ C_i) * #(B ∩ C_i) : ℕ) : ℝ) / (8 * M))`. -/
theorem compartmentModelMeasure_no_edge_global_le_exp {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {A B : Finset (CompartmentVertex d k m)}
    (hdisj : Disjoint A B) (hdegA : ∀ x ∈ A, 1 ≤ deg x) (hdegB : ∀ y ∈ B, 1 ≤ deg y)
    {M : ℕ} (hM_pos : 0 < M)
    (hM : ∀ i : CompartmentIdx d k,
      #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦
        AreAllowedCompartments i h.1.1)) ≤ M) :
    (compartmentModelMeasure deg).real
        {σ | ¬ ∃ x ∈ A, ∃ y ∈ B, (toCompartmentGraph σ).Adj x y} ≤
      Real.exp (-((∑ i : CompartmentIdx d k,
        #(A ∩ compartmentFinset d k m i) * #(B ∩ compartmentFinset d k m i) : ℕ) : ℝ) /
        (8 * (M : ℝ))) := by
  let S_A := Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1 ∈ A)
  let S_B := Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1 ∈ B)
  have hS_disj : Disjoint S_A S_B := Finset.disjoint_left.mpr fun h hA hB ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2
  have hprob :
      (compartmentModelMeasure deg).real
          {σ | ¬ ∃ x ∈ A, ∃ y ∈ B, (toCompartmentGraph σ).Adj x y} ≤
        (sequentialMatchingPMF Finset.univ).toMeasure.real
          {σ | ∀ h₁ ∈ Finset.univ ∩ S_A, σ h₁ ∉ Finset.univ ∩ S_B} := by
    rw [compartmentModelMeasure_def, compartmentModelPMF_def]
    exact pmf_measureReal_mono_support (sequentialMatchingPMF Finset.univ)
      (no_adj_subset_no_halfEdge hdisj)
  refine (hprob.trans (sequentialMatchingPMF_no_global_pair_le_exp hS_disj hM_pos hM)).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)))
  exact_mod_cast Finset.sum_le_sum fun i _ ↦ by
    have hAi : A ∩ compartmentFinset d k m i = A.filter (fun x ↦ x.1 = i) := by
      ext x; simp [mem_compartmentFinset]
    have hBi : B ∩ compartmentFinset d k m i = B.filter (fun x ↦ x.1 = i) := by
      ext x; simp [mem_compartmentFinset]
    have hSAi : Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h ∈ S_A ∧ h.1.1 = i) =
        Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1 ∈ A ∧ h.1.1 = i) := by
      ext h; simp [S_A]
    have hSBi : Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h ∈ S_B ∧ h.1.1 = i) =
        Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1 ∈ B ∧ h.1.1 = i) := by
      ext h; simp [S_B]
    rw [hAi, hBi, hSAi, hSBi]
    exact Nat.mul_le_mul (card_compartment_vertex_le_halfEdge A hdegA i)
      (card_compartment_vertex_le_halfEdge B hdegB i)

private lemma torusBall_zero_one_subset (d k : ℕ) [NeZero k] :
    ProbabilityTheory.torusBall (0 : CompartmentIdx d k) 1 ⊆
      insert 0 (Finset.univ.biUnion fun r : Fin d ↦
        ({Function.update (0 : CompartmentIdx d k) r (1 : ZMod k),
          Function.update (0 : CompartmentIdx d k) r (-1 : ZMod k)} :
          Finset (CompartmentIdx d k))) := by
  intro v hv
  rw [ProbabilityTheory.mem_torusBall, ProbabilityTheory.torusLeeDist_def] at hv
  by_cases hv0 : v = 0
  · subst hv0; simp
  · obtain ⟨r, hr⟩ : ∃ r : Fin d, v r ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (funext h)
    have hcoord_pos : 1 ≤ ProbabilityTheory.torusCoordDist k 0 (v r) := Nat.succ_le_iff.mpr
      (Nat.pos_of_ne_zero fun hz ↦ hr ((ProbabilityTheory.torusCoordDist_eq_zero_iff k).mp hz).symm)
    have hcoord_eq : ProbabilityTheory.torusCoordDist k 0 (v r) = 1 := le_antisymm
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)).trans hv) hcoord_pos
    have hother : ∀ r' : Fin d, r' ≠ r → v r' = 0 := fun r' hr' ↦ by
      have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
        (fun j ↦ ProbabilityTheory.torusCoordDist k 0 (v j)) (Finset.mem_univ r)
      have hle := Finset.single_le_sum
        (f := fun j : Fin d ↦ ProbabilityTheory.torusCoordDist k 0 (v j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hr', Finset.mem_univ r'⟩)
      have hsum_le : ProbabilityTheory.torusCoordDist k 0 (v r) +
          ProbabilityTheory.torusCoordDist k 0 (v r') ≤ 1 := by
        calc
          ProbabilityTheory.torusCoordDist k 0 (v r) +
              ProbabilityTheory.torusCoordDist k 0 (v r')
            ≤ ProbabilityTheory.torusCoordDist k 0 (v r) +
                ∑ x ∈ (Finset.univ : Finset (Fin d)).erase r,
                  ProbabilityTheory.torusCoordDist k 0 (v x) := Nat.add_le_add_left hle _
          _ = ∑ j : Fin d, ProbabilityTheory.torusCoordDist k 0 (v j) := hadd
          _ ≤ 1 := hv
      have hz : ProbabilityTheory.torusCoordDist k 0 (v r') = 0 := by omega
      exact ((ProbabilityTheory.torusCoordDist_eq_zero_iff k).mp hz).symm
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩)
    rw [ProbabilityTheory.torusCoordDist_def, zero_sub, sub_zero] at hcoord_eq
    rcases min_eq_iff.mp hcoord_eq with ⟨h1, _⟩ | ⟨h2, _⟩
    · have hm1 : v r = -1 := by
        have := ZMod.natCast_zmod_val (-v r); rw [h1, Nat.cast_one] at this
        exact neg_eq_iff_eq_neg.mp this.symm
      exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by
        ext j; by_cases hj : j = r <;> simp [hj, hm1, hother]))
    · have h1' : v r = 1 := by
        have := ZMod.natCast_zmod_val (v r); rw [h2, Nat.cast_one] at this; exact this.symm
      convert Finset.mem_insert_self _ _ using 1
      ext j; by_cases hj : j = r <;> simp [hj, h1', hother]

private lemma card_torusBall_eq_zero (d k : ℕ) [NeZero k] (i : CompartmentIdx d k) :
    #(ProbabilityTheory.torusBall i 1) =
      #(ProbabilityTheory.torusBall (0 : CompartmentIdx d k) 1) := by
  refine Finset.card_bij (fun j _ ↦ j - i) ?_ (fun _ _ _ _ heq ↦ sub_left_injective heq) ?_
  · intro j hj; rw [ProbabilityTheory.mem_torusBall] at hj ⊢
    rwa [← ProbabilityTheory.torusDist_eq_zero_sub]
  · intro v hv; refine ⟨v + i, ?_, add_sub_cancel_right v i⟩
    rw [ProbabilityTheory.mem_torusBall, ProbabilityTheory.torusDist_eq_zero_sub,
      add_sub_cancel_right]
    exact ProbabilityTheory.mem_torusBall.mp hv

/-- Every radius-1 torus ball has cardinality at most `2 * d + 1`. -/
theorem torusBall_one_card_le (d k : ℕ) [NeZero k] (i : CompartmentIdx d k) :
    #(ProbabilityTheory.torusBall i 1) ≤ 2 * d + 1 := by
  rw [card_torusBall_eq_zero]
  refine (Finset.card_le_card (torusBall_zero_one_subset d k)).trans ?_
  calc
    _ ≤ #(Finset.univ.biUnion fun r : Fin d ↦
          ({Function.update (0 : CompartmentIdx d k) r (1 : ZMod k),
            Function.update (0 : CompartmentIdx d k) r (-1 : ZMod k)} :
            Finset (CompartmentIdx d k))) + 1 := Finset.card_insert_le _ _
    _ ≤ (∑ _r : Fin d, 2) + 1 :=
        Nat.add_le_add_right (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two)) 1
    _ = 2 * d + 1 := by simp [Finset.sum_const]; ring

/-- When `3 ≤ k`, every radius-1 torus ball on `(ZMod k)^d` has exact cardinality `2 * d + 1`. -/
theorem torusBall_one_card_eq {d k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : CompartmentIdx d k) :
    #(ProbabilityTheory.torusBall i 1) = 2 * d + 1 := by
  rw [card_torusBall_eq_zero]
  have : Fact (1 < k) := ⟨by omega⟩
  have h1_ne_0 : (1 : ZMod k) ≠ 0 := fun h ↦ by
    have := congrArg ZMod.val h; rw [ZMod.val_one, ZMod.val_zero] at this; omega
  have hm1_ne_0 : (-1 : ZMod k) ≠ 0 := neg_ne_zero.mpr h1_ne_0
  have h1_ne_m1 : (1 : ZMod k) ≠ (-1 : ZMod k) := fun h ↦ by
    have h2 : ((2 : ℕ) : ZMod k) = 0 := by
      have hsum : (1 : ZMod k) + 1 = 0 := eq_neg_iff_add_eq_zero.mp h
      norm_num at hsum; exact hsum
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by omega) h2; omega
  have hneg1_val : (-1 : ZMod k).val = k - 1 := by
    rw [ZMod.neg_val', ZMod.val_one, Nat.mod_eq_of_lt (by omega)]
  have hdist1 : ProbabilityTheory.torusCoordDist k 0 (1 : ZMod k) = 1 := by
    rw [ProbabilityTheory.torusCoordDist_def, zero_sub, sub_zero, ZMod.val_one, hneg1_val]
    exact min_eq_right (by omega)
  have hdistm1 : ProbabilityTheory.torusCoordDist k 0 (-1 : ZMod k) = 1 := by
    rw [ProbabilityTheory.torusCoordDist_def, zero_sub, sub_zero, neg_neg, ZMod.val_one,
      hneg1_val]
    exact min_eq_left (by omega)
  have heq_set :
      ProbabilityTheory.torusBall (0 : CompartmentIdx d k) 1 =
        insert 0 (Finset.univ.biUnion fun r : Fin d ↦
          ({Function.update (0 : CompartmentIdx d k) r (1 : ZMod k),
            Function.update (0 : CompartmentIdx d k) r (-1 : ZMod k)} :
            Finset (CompartmentIdx d k))) := by
    refine Finset.Subset.antisymm (torusBall_zero_one_subset d k) fun v hv ↦ ?_
    rw [Finset.mem_insert, Finset.mem_biUnion] at hv
    rcases hv with rfl | ⟨r, -, hr⟩
    · simp [ProbabilityTheory.mem_torusBall]
    · rw [ProbabilityTheory.mem_torusBall, ProbabilityTheory.torusLeeDist_def]
      rcases Finset.mem_insert.mp hr with rfl | hr2
      · rw [Finset.sum_eq_single r (fun r' _ hr' ↦ by simp [hr']) (by simp)]; simp [hdist1]
      · rw [Finset.mem_singleton.mp hr2,
          Finset.sum_eq_single r (fun r' _ hr' ↦ by simp [hr']) (by simp)]; simp [hdistm1]
  have hpair : ∀ r : Fin d,
      #({Function.update (0 : CompartmentIdx d k) r (1 : ZMod k),
        Function.update (0 : CompartmentIdx d k) r (-1 : ZMod k)} :
        Finset (CompartmentIdx d k)) = 2 := fun r ↦
    Finset.card_pair fun h ↦ h1_ne_m1 (by have h' := congrFun h r; simpa using h')
  rw [heq_set, Finset.card_insert_of_notMem, Finset.card_biUnion]
  · simp_rw [hpair]; simp [Finset.sum_const]; ring
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    have hv₁r₂ : v r₂ = 0 := by
      rcases Finset.mem_insert.mp hv₁ with rfl | hmem
      · simp [hne.symm]
      · rw [Finset.mem_singleton.mp hmem]; simp [hne.symm]
    rcases Finset.mem_insert.mp hv₂ with rfl | hmem
    · exact h1_ne_0 (by simpa using hv₁r₂.symm)
    · rw [Finset.mem_singleton.mp hmem] at hv₁r₂; exact hm1_ne_0 (by simpa using hv₁r₂.symm)
  · intro h0; rcases Finset.mem_biUnion.mp h0 with ⟨r, -, hr⟩
    rcases Finset.mem_insert.mp hr with h1 | h2
    · exact h1_ne_0 (by simpa using congrFun h1 r)
    · exact hm1_ne_0 (by simpa using congrFun (Finset.mem_singleton.mp h2) r)

/-- Lemma 4.7 (``): under uniform degree convergence with
positive finite mean, there exists `C > 0` such that eventually for all allowed compartment pairs
`(i, j)` and all disjoint vertex subsets `A ⊆ C_i`, `B ⊆ C_j` whose vertices have degree at least
`1`, the non-connection probability in `compartmentModelMeasure (deg n)` is at most
`Real.exp (-C * (#A : ℝ) * (#B : ℝ) / (m n : ℝ))`. -/
theorem exists_connection_disjoint_sets {d : ℕ} {k m : ℕ → ℕ} [∀ n, NeZero (k n)]
    {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    (hconv : ConvergentDegreeSeq k m deg D) (_hInt : Integrable (fun r : ℕ ↦ (r : ℝ)) D)
    (hmean : 0 < ∫ r : ℕ, (r : ℝ) ∂D) :
    ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (i j : CompartmentIdx d (k n)), AreAllowedCompartments i j →
        ∀ (A B : Finset (CompartmentVertex d (k n) (m n))),
          A ⊆ compartmentFinset d (k n) (m n) i → B ⊆ compartmentFinset d (k n) (m n) j →
          Disjoint A B → (∀ x ∈ A, 1 ≤ deg n x) → (∀ y ∈ B, 1 ≤ deg n y) →
            (compartmentModelMeasure (deg n)).real
                {σ | ¬ ∃ x ∈ A, ∃ y ∈ B, (toCompartmentGraph σ).Adj x y} ≤
              Real.exp (-C * (#A : ℝ) * (#B : ℝ) / (m n : ℝ)) := by
  let μD := ∫ r : ℕ, (r : ℝ) ∂D
  let C : ℝ := 1 / (8 * (2 * (2 * (d : ℝ) + 1) * μD + 1))
  obtain ⟨N, hN⟩ := (convergentDegreeSeq_iff.mp hconv).2 (μD / 4) (by positivity)
  refine ⟨C, by positivity, Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
  have hm_pos : 0 < m n := by
    by_contra hm0
    have hm_eq : m n = 0 := Nat.eq_zero_of_not_pos hm0
    have := abs_lt.mp (hN n hn 0)
    simp only [hm_eq, Nat.cast_zero, div_zero, zero_sub] at this; linarith
  have hm_real : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr hm_pos
  have hdeg_le : ∀ i : CompartmentIdx d (k n),
      (∑ x ∈ compartmentFinset d (k n) (m n) i, (deg n x : ℝ)) ≤ 2 * μD * (m n : ℝ) := fun i ↦ by
    have hdiv : halfTotalDeg (deg n) i / (m n : ℝ) ≤ μD := by linarith [(abs_lt.mp (hN n hn i)).2]
    have hhalf := mul_le_mul_of_nonneg_right hdiv hm_real.le
    rw [div_mul_cancel₀ _ hm_real.ne', halfTotalDeg_def] at hhalf; linarith
  intro i j hij A B hA hB hdisj hdegA hdegB
  let S_A := Finset.univ.filter (fun h : SimpleGraph.HalfEdge (deg n) ↦ h.1 ∈ A)
  let S_B := Finset.univ.filter (fun h : SimpleGraph.HalfEdge (deg n) ↦ h.1 ∈ B)
  have hS_disj : Disjoint S_A S_B := Finset.disjoint_left.mpr fun h h1 h2 ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  let M := Nat.floor (2 * ((2 * (d : ℝ) + 1) * μD) * (m n : ℝ)) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_ball : ∀ c : CompartmentIdx d (k n),
      #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge (deg n) ↦
        AreAllowedCompartments c h.1.1)) ≤ M := fun c ↦ by
    have hpart : #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge (deg n) ↦
        AreAllowedCompartments c h.1.1)) = ∑ r ∈ ProbabilityTheory.torusBall c 1,
        #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge (deg n) ↦ h.1.1 = r)) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext h; simp
      · intro r₁ _ r₂ _ hne; refine Finset.disjoint_left.mpr fun h h1 h2 ↦ hne ?_
        rw [Finset.mem_filter] at h1 h2; exact h1.2.symm.trans h2.2
    have hcomp_card : ∀ r : CompartmentIdx d (k n),
        (#(Finset.univ.filter (fun h : SimpleGraph.HalfEdge (deg n) ↦ h.1.1 = r)) : ℝ) =
          ∑ x ∈ compartmentFinset d (k n) (m n) r, (deg n x : ℝ) := fun r ↦ by
      have hbij : #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge (deg n) ↦ h.1.1 = r)) =
          #((compartmentFinset d (k n) (m n) r).sigma
            (fun x ↦ (Finset.univ : Finset (Fin (deg n x))))) :=
        Finset.card_bij (fun h _ ↦ ⟨h.1, h.2⟩)
          (fun h hh ↦ Finset.mem_sigma.mpr ⟨mem_compartmentFinset.mpr (Finset.mem_filter.mp hh).2,
            Finset.mem_univ _⟩) (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ h)
          (fun ⟨x, t⟩ hx ↦ ⟨⟨x, t⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            mem_compartmentFinset.mp (Finset.mem_sigma.mp hx).1⟩, rfl⟩)
      exact_mod_cast (by rw [hbij, Finset.card_sigma]; simp :
        #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge (deg n) ↦ h.1.1 = r)) =
          ∑ x ∈ compartmentFinset d (k n) (m n) r, deg n x)
    have hle_real : (#(Finset.univ.filter (fun h : SimpleGraph.HalfEdge (deg n) ↦
        AreAllowedCompartments c h.1.1)) : ℝ) ≤ 2 * ((2 * (d : ℝ) + 1) * μD) * (m n : ℝ) := by
      rw [hpart]; push_cast
      calc
        ∑ r ∈ ProbabilityTheory.torusBall c 1,
            (#(Finset.univ.filter (fun h : SimpleGraph.HalfEdge (deg n) ↦ h.1.1 = r)) : ℝ)
          = ∑ r ∈ ProbabilityTheory.torusBall c 1,
              ∑ x ∈ compartmentFinset d (k n) (m n) r, (deg n x : ℝ) :=
            Finset.sum_congr rfl fun r _ ↦ hcomp_card r
        _ ≤ ∑ _r ∈ ProbabilityTheory.torusBall c 1, 2 * μD * (m n : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ hdeg_le r
        _ ≤ (2 * (d : ℝ) + 1) * (2 * μD * (m n : ℝ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast torusBall_one_card_le d (k n) c) (by positivity)
        _ = 2 * ((2 * (d : ℝ) + 1) * μD) * (m n : ℝ) := by ring
    have hlt_real : (#(Finset.univ.filter (fun h : SimpleGraph.HalfEdge (deg n) ↦
        AreAllowedCompartments c h.1.1)) : ℝ) < (M : ℝ) := by
      push_cast [M]
      exact hle_real.trans_lt (Nat.lt_floor_add_one _)
    exact Nat.le_of_lt (Nat.cast_lt.mp hlt_real)
  have hprob :
      (compartmentModelMeasure (deg n)).real
          {σ | ¬ ∃ x ∈ A, ∃ y ∈ B, (toCompartmentGraph σ).Adj x y} ≤
        (sequentialMatchingPMF Finset.univ).toMeasure.real
          {σ | ∀ h₁ ∈ Finset.univ ∩ S_A, σ h₁ ∉ Finset.univ ∩ S_B} := by
    rw [compartmentModelMeasure_def, compartmentModelPMF_def]
    exact pmf_measureReal_mono_support (sequentialMatchingPMF Finset.univ)
      (no_adj_subset_no_halfEdge hdisj)
  have hbound := sequentialMatchingPMF_no_pair_le_exp hS_disj hij
    (fun h hh ↦ mem_compartmentFinset.mp (hA (Finset.mem_filter.mp hh).2))
    (fun h hh ↦ mem_compartmentFinset.mp (hB (Finset.mem_filter.mp hh).2))
    hM_pos (hM_ball i) (hM_ball j)
  have hA_le_SA : #A ≤ #(Finset.univ ∩ S_A) := by
    rw [Finset.univ_inter, ← Finset.card_attach (s := A)]
    exact Finset.card_le_card_of_injOn
      (fun x ↦ (⟨x.1, ⟨0, hdegA x.1 x.2⟩⟩ : SimpleGraph.HalfEdge (deg n)))
      (fun x _ ↦ by simp [S_A, x.2]) (fun _ _ _ _ heq ↦ Subtype.ext (congrArg Sigma.fst heq))
  have hB_le_SB : #B ≤ #(Finset.univ ∩ S_B) := by
    rw [Finset.univ_inter, ← Finset.card_attach (s := B)]
    exact Finset.card_le_card_of_injOn
      (fun y ↦ (⟨y.1, ⟨0, hdegB y.1 y.2⟩⟩ : SimpleGraph.HalfEdge (deg n)))
      (fun y _ ↦ by simp [S_B, y.2]) (fun _ _ _ _ heq ↦ Subtype.ext (congrArg Sigma.fst heq))
  have hM_real_le : (M : ℝ) ≤ (2 * (2 * (d : ℝ) + 1) * μD + 1) * (m n : ℝ) := by
    have hfl := Nat.floor_le (a := 2 * ((2 * (d : ℝ) + 1) * μD) * (m n : ℝ)) (by positivity)
    have h1 : (1 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hm_pos
    push_cast [M]; nlinarith
  refine (hprob.trans hbound).trans (Real.exp_le_exp.mpr ?_)
  have hmul_AB : (#A : ℝ) * (#B : ℝ) ≤ (#(Finset.univ ∩ S_A) : ℝ) * (#(Finset.univ ∩ S_B) : ℝ) :=
    mul_le_mul (Nat.cast_le.mpr hA_le_SA) (Nat.cast_le.mpr hB_le_SB) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)
  have hinv_le : (8 * (2 * (2 * (d : ℝ) + 1) * μD + 1) * (m n : ℝ))⁻¹ ≤ (8 * (M : ℝ))⁻¹ :=
    inv_anti₀ (by positivity) (by linarith)
  have hC_eq : C * (#A : ℝ) * (#B : ℝ) / (m n : ℝ) =
      (#A : ℝ) * (#B : ℝ) * (8 * (2 * (2 * (d : ℝ) + 1) * μD + 1) * (m n : ℝ))⁻¹ := by
    simp only [C]; field_simp [hm_real.ne']
  have hfin : C * (#A : ℝ) * (#B : ℝ) / (m n : ℝ) ≤
      ((#(Finset.univ ∩ S_A) * #(Finset.univ ∩ S_B) : ℕ) : ℝ) / (8 * (M : ℝ)) := by
    rw [hC_eq, Nat.cast_mul, div_eq_mul_inv]
    exact mul_le_mul hmul_AB hinv_le (by positivity) (by positivity)
  rw [show -((#(Finset.univ ∩ S_A) * #(Finset.univ ∩ S_B) : ℕ) : ℝ) / (8 * (M : ℝ)) =
      -((( #(Finset.univ ∩ S_A) * #(Finset.univ ∩ S_B) : ℕ) : ℝ) / (8 * (M : ℝ))) by ring,
    show -C * (#A : ℝ) * (#B : ℝ) / (m n : ℝ) = -(C * (#A : ℝ) * (#B : ℝ) / (m n : ℝ)) by ring]
  exact neg_le_neg hfin

/-- Disjointness of `A` and `B` is essential in `exists_connection_disjoint_sets` when `i = j`:
for a singleton `{v}` with `deg v = 1`, no self-loop can occur at `v`, so the non-connection
probability between `{v}` and `{v}` equals `1` regardless of `C > 0` and `m`. -/
theorem not_connection_self_singleton_of_deg_one {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (v : CompartmentVertex d k m) (hdeg : deg v = 1) :
    (compartmentModelMeasure deg).real
        {σ | ¬ ∃ x ∈ ({v} : Finset (CompartmentVertex d k m)),
          ∃ y ∈ ({v} : Finset (CompartmentVertex d k m)), (toCompartmentGraph σ).Adj x y} = 1 := by
  have huniv :
      {σ : Equiv.Perm (SimpleGraph.HalfEdge deg) |
        ¬ ∃ x ∈ ({v} : Finset (CompartmentVertex d k m)),
          ∃ y ∈ ({v} : Finset (CompartmentVertex d k m)), (toCompartmentGraph σ).Adj x y} =
        Set.univ := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton, exists_eq_left, Set.mem_univ, iff_true]
    intro hadj
    rcases (toCompartmentGraph_adj σ v v).mp hadj with ⟨⟨x₁, t₁⟩, ⟨x₂, t₂⟩, hne, -, -, hx₁, hx₂⟩
    dsimp only at hx₁ hx₂
    cases hx₁; cases hx₂
    have : Subsingleton (Fin (deg v)) := by rw [hdeg]; infer_instance
    exact hne (congrArg (Sigma.mk v) (Subsingleton.elim t₁ t₂))
  rw [huniv, probReal_univ]

end Papers.arxiv_2108_04112
