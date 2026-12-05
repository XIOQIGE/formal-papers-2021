module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Zhdanok and Anna Khuruma (A. I. Zhdanok, A. K. Khuruma), "Decompositions of finitely
additive Markov chains and invariant measures in discrete space", arXiv:2105.10418 (v2),
https://arxiv.org/abs/2105.10418. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.MeasureTheory.Measure.FinitelyAdditive.Charge
public import PaperLib.MeasureTheory.Measure.FinitelyAdditive.DiscreteUlam
public import PaperLib.MeasureTheory.Measure.FinitelyAdditive.Integral
public import PaperLib.MeasureTheory.Measure.FinitelyAdditive.MarkovKernel
public import Papers.arxiv_2105_10418.DiscreteKernels

/-!
# Invariant Measures and Combined Markov Chains on Discrete Spaces (Section 4)

Formalizes Section 4 of A. I. Zhdanok and A. K. Khuruma, *Decompositions of finitely additive
Markov chains and invariant measures in discrete space* (`arXiv:2105.10418v2`, compiled source
`zai_hak_arXiv_5_v2.tex`).

## Main declarations

- `Papers.arxiv_2105_10418.theorem_4_1_exists_invariant_prob_charge`,
  `theorem_4_2_pfa_kernel_invariant`: existence of invariant probability charges in `S_{ba}` and
  characterization `Δ_{ba} = Δ_{pfa} ≠ ∅`, `Δ_{ca} = ∅` for purely finitely additive kernels.
- `Papers.arxiv_2105_10418.IsCombined`, `IsNonDegenerateCombined`, `IsDegenerateCombined`,
  `isDegenerateCombined_iff_not_nonDegenerate`, `IsCombined.norm_caPart_chargeOp_eq`,
  `IsCombined.norm_pfaPart_chargeOp_eq`, `IsNonDegenerateCombined.normalizedCaKernel`,
  `IsNonDegenerateCombined.normalizedPfaKernel`, `IsNonDegenerateCombined.chargeOp_eq_convex`:
  combined kernels, non-degeneracy/degeneracy, operator norms, and normalized decompositions.
- `Papers.arxiv_2105_10418.theorem_4_3_combined_no_ca_invariant`,
  `theorem_4_4_combined_parts_not_invariant`,
  `theorem_4_4_combined_parts_not_invariant_of_caPart_ne`, `nat_joint_witness_theorem_4_4`:
  absence of countably additive invariant charges, non-invariance of component parts, and joint
  non-vacuity witness on `(ℕ, ⊤)` under standard Lean axioms.
- `Papers.arxiv_2105_10418.example41Kernel`, `example41Invariant`,
  `example41Kernel_transition_probs`, `example41Kernel_properties`, `example41Kernel_deltaCa_empty`,
  `example41Kernel_erratum_witness`, `example42Kernel`, `example42Kernel_transition_probs`,
  `example42Kernel_properties`: concrete non-degenerate combined chains on `([0, 1], ⊤)` using
  `etaNearZero`.

## Source correspondence

- `Theorem 4.1` (`zai_hak_arXiv_5_v2.tex:607-610`): `theorem_4_1_exists_invariant_prob_charge`.
- `Theorem 4.2` (lines 620–622): `theorem_4_2_pfa_kernel_invariant`.
- `Definition 4.1` and `Definition 4.2` (lines 636–659): `IsCombined`,
  `IsNonDegenerateCombined`, `IsDegenerateCombined`, `isDegenerateCombined_def`,
  `isDegenerateCombined_iff_not_nonDegenerate`, `IsCombined.norm_caPart_chargeOp_eq`,
  `IsCombined.norm_pfaPart_chargeOp_eq`, `IsNonDegenerateCombined.normalizedCaKernel`,
  `IsNonDegenerateCombined.normalizedPfaKernel`, `IsNonDegenerateCombined.chargeOp_eq_convex`.
- `Theorem 4.3` (lines 663–665): `theorem_4_3_combined_no_ca_invariant`.
- `Theorem 4.4` (lines 675–679): `theorem_4_4_combined_parts_not_invariant`,
  `theorem_4_4_combined_parts_not_invariant_of_caPart_ne`, `nat_joint_witness_theorem_4_4`.
- `Example 4.1` (lines 697–743, Figure 1): `example41Kernel`, `example41Invariant`,
  `example41Kernel_isCombined`, `example41Kernel_transition_probs`, `example41Kernel_properties`,
  `example41Kernel_deltaCa_empty`, `example41Kernel_erratum_witness`.
- `Example 4.2` (lines 747–770, Figure 2): `example42Kernel`, `example42Kernel_isCombined`,
  `example42Kernel_transition_probs`, `example42Kernel_properties`.

## Formalization Notes

In `Example 4.1` (`zai_hak_arXiv_5_v2.tex`, line 743), the text states `A μ_{ca} = μ ≠ μ_{ca}` and
`A μ_{pfa} = μ ≠ μ_{pfa}` for `μ = (1/2) δ₀ + (1/2) η`. Because `μ_{ca}(X) = μ_{pfa}(X) = 1/2`,
linearity of `A` actually yields `A μ_{ca} = (1/2) μ ≠ μ` and `A μ_{pfa} = (1/2) μ ≠ μ` (though
`A μ_{ca} ≠ μ_{ca}` and `A μ_{pfa} ≠ μ_{pfa}` remain valid); see `example41Kernel_erratum_witness`
and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_10418

open MeasureTheory PaperLib.MeasureTheory Set

section GeneralAndPfaInvariants

/-- Zhdanok's existence theorem: every finitely additive Markov kernel `P` on a nonempty measurable
space `(X, Σ)` admits an invariant finitely additive probability charge `μ ∈ S_{ba}`, so
`Δ_{ba} ≠ ∅`. -/
theorem theorem_4_1_exists_invariant_prob_charge {X : Type*} [MeasurableSpace X] [Nonempty X]
    {P : FinitelyAdditiveSubMarkovKernel X} (hP : P.IsMarkov) :
    (DeltaBa P).Nonempty ∧ ∃ μ ∈ Sba X, P.chargeOp μ = μ :=
  sidak_deltaBa_nonempty hP

/-- For a purely finitely additive Markov kernel `P` on a nonempty Ulam-nonmeasurable discrete
space `(X, Σ_d)`, `Δ_{ba} = Δ_{pfa} ≠ ∅`, `Δ_{ca} = ∅`, and `P` admits a purely finitely additive
invariant probability charge in `S_{ba}`. -/
theorem theorem_4_2_pfa_kernel_invariant {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [Nonempty X] (hX : IsUlamNonmeasurable X)
    {P : FinitelyAdditiveSubMarkovKernel X} (hP : P.IsMarkov)
    (hPpfa : P.IsPurelyFinitelyAdditive) :
    (DeltaBa P).Nonempty ∧ DeltaBa P = DeltaPfa P ∧ DeltaCa P = ∅ ∧
      ∃ μ ∈ Sba X, μ.IsPurelyFinitelyAdditive ∧ P.chargeOp μ = μ := by
  obtain ⟨hΔ, μ, hμS, hμinv⟩ := theorem_4_1_exists_invariant_prob_charge hP
  have hba_eq : DeltaBa P = DeltaPfa P := Set.ext fun ν ↦ by
    refine ⟨fun hν ↦ ?_, fun hν ↦ DeltaPfa.subset_DeltaBa hν⟩
    have hν' := mem_DeltaBa.1 hν
    have hνV := mem_Vba.1 hν'.1
    have hpfa : ν.IsPurelyFinitelyAdditive := by
      rw [← hν'.2.2]
      exact theorem_3_5_pfa_chargeOp_mem_pfa hX hPpfa ν
    exact mem_DeltaPfa.2 ⟨mem_Vpfa.2 ⟨hνV.1, hpfa, hνV.2⟩, hν'.2⟩
  have hca_empty : DeltaCa P = ∅ := Set.eq_empty_iff_forall_notMem.2 fun ν hν ↦ by
    have hν' := mem_DeltaCa.1 hν
    have hνV := mem_Vca.1 hν'.1
    have hpfa : ν.IsPurelyFinitelyAdditive := by
      rw [← hν'.2.2]
      exact theorem_3_5_pfa_chargeOp_mem_pfa hX hPpfa ν
    exact hν'.2.1 (BoundedCharge.eq_zero_of_isCountablyAdditive_of_isPurelyFinitelyAdditive
      hνV.2.1 hpfa)
  have hμpfa : μ.IsPurelyFinitelyAdditive := by
    rw [← hμinv]
    exact theorem_3_5_pfa_chargeOp_mem_pfa hX hPpfa μ
  exact ⟨hΔ, hba_eq, hca_empty, μ, hμS, hμpfa, hμinv⟩

end GeneralAndPfaInvariants

section CombinedMarkovChains

variable {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- A finitely additive kernel `P` on `(X, Σ_d)` is *combined* with weights `(q₁, q₂)` if
`0 ≤ q₁, q₂`, `q₁ + q₂ = 1`, `P.caPart x Set.univ = q₁`, and `P.pfaPart x Set.univ = q₂` for
every `x : X`. -/
def IsCombined (P : FinitelyAdditiveSubMarkovKernel X) (q₁ q₂ : ℝ) : Prop :=
  0 ≤ q₁ ∧ 0 ≤ q₂ ∧ q₁ + q₂ = 1 ∧
    (∀ x : X, P.caPart x Set.univ = q₁) ∧ (∀ x : X, P.pfaPart x Set.univ = q₂)

theorem isCombined_def (P : FinitelyAdditiveSubMarkovKernel X) (q₁ q₂ : ℝ) :
    IsCombined P q₁ q₂ ↔ 0 ≤ q₁ ∧ 0 ≤ q₂ ∧ q₁ + q₂ = 1 ∧
      (∀ x : X, P.caPart x Set.univ = q₁) ∧ (∀ x : X, P.pfaPart x Set.univ = q₂) :=
  Iff.rfl

/-- A combined kernel `P` with weights `(q₁, q₂)` is *non-degenerate* if `0 < q₁` and
`0 < q₂`. -/
def IsNonDegenerateCombined (P : FinitelyAdditiveSubMarkovKernel X) (q₁ q₂ : ℝ) : Prop :=
  IsCombined P q₁ q₂ ∧ 0 < q₁ ∧ 0 < q₂

theorem isNonDegenerateCombined_def (P : FinitelyAdditiveSubMarkovKernel X) (q₁ q₂ : ℝ) :
    IsNonDegenerateCombined P q₁ q₂ ↔ IsCombined P q₁ q₂ ∧ 0 < q₁ ∧ 0 < q₂ :=
  Iff.rfl

/-- A combined kernel `P` with weights `(q₁, q₂)` is *degenerate* if `q₁ = 0` or `q₂ = 0`. -/
def IsDegenerateCombined (P : FinitelyAdditiveSubMarkovKernel X) (q₁ q₂ : ℝ) : Prop :=
  IsCombined P q₁ q₂ ∧ (q₁ = 0 ∨ q₂ = 0)

theorem isDegenerateCombined_def (P : FinitelyAdditiveSubMarkovKernel X) (q₁ q₂ : ℝ) :
    IsDegenerateCombined P q₁ q₂ ↔ IsCombined P q₁ q₂ ∧ (q₁ = 0 ∨ q₂ = 0) :=
  Iff.rfl

theorem isDegenerateCombined_iff_not_nonDegenerate
    {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ} (h : IsCombined P q₁ q₂) :
    IsDegenerateCombined P q₁ q₂ ↔ ¬ IsNonDegenerateCombined P q₁ q₂ := by
  constructor
  · rintro ⟨_, rfl | rfl⟩ ⟨_, h1, h2⟩
    · exact lt_irrefl 0 h1
    · exact lt_irrefl 0 h2
  · intro hnot
    refine ⟨h, ?_⟩
    rcases lt_or_eq_of_le h.1 with h1 | h1
    · rcases lt_or_eq_of_le h.2.1 with h2 | h2
      · exact absurd ⟨h, h1, h2⟩ hnot
      · exact Or.inr h2.symm
    · exact Or.inl h1.symm

theorem IsNonDegenerateCombined.q1_lt_one {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ}
    (h : IsNonDegenerateCombined P q₁ q₂) : q₁ < 1 := by
  linarith [h.1.2.2.1, h.2.2]

theorem IsNonDegenerateCombined.q2_lt_one {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ}
    (h : IsNonDegenerateCombined P q₁ q₂) : q₂ < 1 := by
  linarith [h.1.2.2.1, h.2.1]

theorem IsCombined.isMarkov {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ}
    (h : IsCombined P q₁ q₂) : P.IsMarkov :=
  (FinitelyAdditiveSubMarkovKernel.isMarkov_def P).2 fun x ↦ by
    rw [← P.caPart_add_pfaPart_apply x, add_apply, h.2.2.2.1 x, h.2.2.2.2 x, h.2.2.1]

theorem IsCombined.caPart_chargeOp_apply_univ {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ}
    (h : IsCombined P q₁ q₂) (μ : BoundedCharge X) :
    P.caPart.chargeOp μ Set.univ = q₁ * μ Set.univ := by
  rw [P.caPart.chargeOp_apply μ MeasurableSet.univ]
  have hfn : P.caPart.toBoundedBorelMap Set.univ MeasurableSet.univ =
      BoundedBorelMap.const q₁ := by
    ext x
    rw [FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply, BoundedBorelMap.const_apply,
      h.2.2.2.1 x]
  rw [hfn, BoundedCharge.integral_const]

theorem IsCombined.pfaPart_chargeOp_apply_univ {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ}
    (h : IsCombined P q₁ q₂) (μ : BoundedCharge X) :
    P.pfaPart.chargeOp μ Set.univ = q₂ * μ Set.univ := by
  rw [P.pfaPart.chargeOp_apply μ MeasurableSet.univ]
  have hfn : P.pfaPart.toBoundedBorelMap Set.univ MeasurableSet.univ =
      BoundedBorelMap.const q₂ := by
    ext x
    rw [FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply, BoundedBorelMap.const_apply,
      h.2.2.2.2 x]
  rw [hfn, BoundedCharge.integral_const]

theorem IsCombined.norm_caPart_chargeOp_apply_of_nonneg {P : FinitelyAdditiveSubMarkovKernel X}
    {q₁ q₂ : ℝ} (h : IsCombined P q₁ q₂) {μ : BoundedCharge X} (hμ : 0 ≤ μ) :
    ‖P.caPart.chargeOp μ‖ = q₁ * ‖μ‖ := by
  rw [BoundedCharge.norm_eq_apply_univ_of_nonneg (P.caPart.chargeOp_nonneg hμ),
    BoundedCharge.norm_eq_apply_univ_of_nonneg hμ, h.caPart_chargeOp_apply_univ]

theorem IsCombined.norm_pfaPart_chargeOp_apply_of_nonneg {P : FinitelyAdditiveSubMarkovKernel X}
    {q₁ q₂ : ℝ} (h : IsCombined P q₁ q₂) {μ : BoundedCharge X} (hμ : 0 ≤ μ) :
    ‖P.pfaPart.chargeOp μ‖ = q₂ * ‖μ‖ := by
  rw [BoundedCharge.norm_eq_apply_univ_of_nonneg (P.pfaPart.chargeOp_nonneg hμ),
    BoundedCharge.norm_eq_apply_univ_of_nonneg hμ, h.pfaPart_chargeOp_apply_univ]

theorem IsCombined.norm_caPart_chargeOp_eq [Nonempty X] {P : FinitelyAdditiveSubMarkovKernel X}
    {q₁ q₂ : ℝ} (h : IsCombined P q₁ q₂) : ‖P.caPart.chargeOp‖ = q₁ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ h.1 fun μ ↦ ?_
    calc ‖P.caPart.chargeOp μ‖
        = ‖P.caPart.chargeOp μ.posPart - P.caPart.chargeOp μ.negPart‖ := by
            rw [← map_sub, BoundedCharge.posPart_sub_negPart]
      _ ≤ ‖P.caPart.chargeOp μ.posPart‖ + ‖P.caPart.chargeOp μ.negPart‖ := norm_sub_le _ _
      _ = q₁ * ‖μ.posPart‖ + q₁ * ‖μ.negPart‖ := by
            rw [h.norm_caPart_chargeOp_apply_of_nonneg (BoundedCharge.posPart_nonneg μ),
              h.norm_caPart_chargeOp_apply_of_nonneg (BoundedCharge.negPart_nonneg μ)]
      _ = q₁ * ‖μ‖ := by
            rw [BoundedCharge.norm_eq_apply_univ_of_nonneg (BoundedCharge.posPart_nonneg μ),
              BoundedCharge.norm_eq_apply_univ_of_nonneg (BoundedCharge.negPart_nonneg μ),
              ← mul_add, ← add_apply, ← BoundedCharge.totalVariation_def, ← BoundedCharge.norm_def]
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    have hd : ‖P.caPart.chargeOp (BoundedCharge.dirac x₀)‖ = q₁ := by
      rw [h.norm_caPart_chargeOp_apply_of_nonneg (BoundedCharge.dirac_nonneg x₀),
        BoundedCharge.norm_dirac, mul_one]
    calc q₁ = ‖P.caPart.chargeOp (BoundedCharge.dirac x₀)‖ := hd.symm
      _ ≤ ‖P.caPart.chargeOp‖ * ‖BoundedCharge.dirac x₀‖ := P.caPart.chargeOp.le_opNorm _
      _ = ‖P.caPart.chargeOp‖ := by rw [BoundedCharge.norm_dirac, mul_one]

theorem IsCombined.norm_pfaPart_chargeOp_eq [Nonempty X] {P : FinitelyAdditiveSubMarkovKernel X}
    {q₁ q₂ : ℝ} (h : IsCombined P q₁ q₂) : ‖P.pfaPart.chargeOp‖ = q₂ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ h.2.1 fun μ ↦ ?_
    calc ‖P.pfaPart.chargeOp μ‖
        = ‖P.pfaPart.chargeOp μ.posPart - P.pfaPart.chargeOp μ.negPart‖ := by
            rw [← map_sub, BoundedCharge.posPart_sub_negPart]
      _ ≤ ‖P.pfaPart.chargeOp μ.posPart‖ + ‖P.pfaPart.chargeOp μ.negPart‖ := norm_sub_le _ _
      _ = q₂ * ‖μ.posPart‖ + q₂ * ‖μ.negPart‖ := by
            rw [h.norm_pfaPart_chargeOp_apply_of_nonneg (BoundedCharge.posPart_nonneg μ),
              h.norm_pfaPart_chargeOp_apply_of_nonneg (BoundedCharge.negPart_nonneg μ)]
      _ = q₂ * ‖μ‖ := by
            rw [BoundedCharge.norm_eq_apply_univ_of_nonneg (BoundedCharge.posPart_nonneg μ),
              BoundedCharge.norm_eq_apply_univ_of_nonneg (BoundedCharge.negPart_nonneg μ),
              ← mul_add, ← add_apply, ← BoundedCharge.totalVariation_def, ← BoundedCharge.norm_def]
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    have hd : ‖P.pfaPart.chargeOp (BoundedCharge.dirac x₀)‖ = q₂ := by
      rw [h.norm_pfaPart_chargeOp_apply_of_nonneg (BoundedCharge.dirac_nonneg x₀),
        BoundedCharge.norm_dirac, mul_one]
    calc q₂ = ‖P.pfaPart.chargeOp (BoundedCharge.dirac x₀)‖ := hd.symm
      _ ≤ ‖P.pfaPart.chargeOp‖ * ‖BoundedCharge.dirac x₀‖ := P.pfaPart.chargeOp.le_opNorm _
      _ = ‖P.pfaPart.chargeOp‖ := by rw [BoundedCharge.norm_dirac, mul_one]

/-- The normalized countably additive Markov kernel `P̃_{ca}(x, E) = q₁⁻¹ P_{ca}(x, E)` of a
non-degenerate combined kernel `P`. -/
def IsNonDegenerateCombined.normalizedCaKernel {P : FinitelyAdditiveSubMarkovKernel X}
    {q₁ q₂ : ℝ} (h : IsNonDegenerateCombined P q₁ q₂) : FinitelyAdditiveSubMarkovKernel X where
  toFun x := q₁⁻¹ • P.caPart x
  nonneg' x := smul_nonneg (inv_nonneg.2 h.2.1.le) (P.caPart.nonneg x)
  apply_univ_le_one' x := by
    rw [smul_apply, smul_eq_mul, h.1.2.2.2.1 x, inv_mul_cancel₀ h.2.1.ne']
  measurable_apply' _ _ := Measurable.of_discrete

/-- The normalized purely finitely additive Markov kernel `P̃_{pfa}(x, E) = q₂⁻¹ P_{pfa}(x, E)`
of a non-degenerate combined kernel `P`. -/
def IsNonDegenerateCombined.normalizedPfaKernel {P : FinitelyAdditiveSubMarkovKernel X}
    {q₁ q₂ : ℝ} (h : IsNonDegenerateCombined P q₁ q₂) : FinitelyAdditiveSubMarkovKernel X where
  toFun x := q₂⁻¹ • P.pfaPart x
  nonneg' x := smul_nonneg (inv_nonneg.2 h.2.2.le) (P.pfaPart.nonneg x)
  apply_univ_le_one' x := by
    rw [smul_apply, smul_eq_mul, h.1.2.2.2.2 x, inv_mul_cancel₀ h.2.2.ne']
  measurable_apply' _ _ := Measurable.of_discrete

theorem IsNonDegenerateCombined.normalizedCaKernel_isMarkov
    {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ} (h : IsNonDegenerateCombined P q₁ q₂) :
    h.normalizedCaKernel.IsMarkov :=
  (FinitelyAdditiveSubMarkovKernel.isMarkov_def _).2 fun x ↦ by
    change (q₁⁻¹ • P.caPart x) Set.univ = 1
    rw [smul_apply, smul_eq_mul, h.1.2.2.2.1 x, inv_mul_cancel₀ h.2.1.ne']

theorem IsNonDegenerateCombined.normalizedPfaKernel_isMarkov
    {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ} (h : IsNonDegenerateCombined P q₁ q₂) :
    h.normalizedPfaKernel.IsMarkov :=
  (FinitelyAdditiveSubMarkovKernel.isMarkov_def _).2 fun x ↦ by
    change (q₂⁻¹ • P.pfaPart x) Set.univ = 1
    rw [smul_apply, smul_eq_mul, h.1.2.2.2.2 x, inv_mul_cancel₀ h.2.2.ne']

theorem IsNonDegenerateCombined.normalizedCaKernel_isCountablyAdditive
    {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ} (h : IsNonDegenerateCombined P q₁ q₂) :
    h.normalizedCaKernel.IsCountablyAdditive :=
  (FinitelyAdditiveSubMarkovKernel.isCountablyAdditive_def _).2 fun x ↦ by
    change (q₁⁻¹ • P.caPart x).IsCountablyAdditive
    exact ((FinitelyAdditiveSubMarkovKernel.isCountablyAdditive_def _).1
      P.isCountablyAdditive_caPart x).smul

theorem IsNonDegenerateCombined.normalizedPfaKernel_isPurelyFinitelyAdditive
    {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ} (h : IsNonDegenerateCombined P q₁ q₂) :
    h.normalizedPfaKernel.IsPurelyFinitelyAdditive :=
  (FinitelyAdditiveSubMarkovKernel.isPurelyFinitelyAdditive_def _).2 fun x ↦ by
    change (q₂⁻¹ • P.pfaPart x).IsPurelyFinitelyAdditive
    exact ((FinitelyAdditiveSubMarkovKernel.isPurelyFinitelyAdditive_def _).1
      P.isPurelyFinitelyAdditive_pfaPart x).smul

theorem IsNonDegenerateCombined.chargeOp_eq_convex {P : FinitelyAdditiveSubMarkovKernel X}
    {q₁ q₂ : ℝ} (h : IsNonDegenerateCombined P q₁ q₂) :
    P.chargeOp = q₁ • h.normalizedCaKernel.chargeOp + q₂ • h.normalizedPfaKernel.chargeOp := by
  refine ContinuousLinearMap.ext fun μ ↦ BoundedCharge.ext fun s hs ↦ ?_
  rw [P.chargeOp_eq_caPart_add_pfaPart, add_apply, add_apply, add_apply, add_apply, smul_apply,
    smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  rw [P.caPart.chargeOp_apply μ hs, h.normalizedCaKernel.chargeOp_apply μ hs,
    P.pfaPart.chargeOp_apply μ hs, h.normalizedPfaKernel.chargeOp_apply μ hs]
  have hfn1 : P.caPart.toBoundedBorelMap s hs =
      q₁ • h.normalizedCaKernel.toBoundedBorelMap s hs := by
    ext x
    rw [FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply, BoundedBorelMap.smul_apply,
      smul_eq_mul, FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply]
    change P.caPart x s = q₁ * (q₁⁻¹ • P.caPart x) s
    rw [smul_apply, smul_eq_mul, mul_inv_cancel_left₀ h.2.1.ne']
  have hfn2 : P.pfaPart.toBoundedBorelMap s hs =
      q₂ • h.normalizedPfaKernel.toBoundedBorelMap s hs := by
    ext x
    rw [FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply, BoundedBorelMap.smul_apply,
      smul_eq_mul, FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply]
    change P.pfaPart x s = q₂ * (q₂⁻¹ • P.pfaPart x) s
    rw [smul_apply, smul_eq_mul, mul_inv_cancel_left₀ h.2.2.ne']
  rw [hfn1, hfn2, BoundedCharge.integral_smul, BoundedCharge.integral_smul]

/-- A non-degenerate combined Markov chain on an Ulam-nonmeasurable discrete space `(X, Σ_d)`
admits no nonzero countably additive invariant charge: `Δ_{ca} = ∅`. -/
theorem theorem_4_3_combined_no_ca_invariant (hX : IsUlamNonmeasurable X)
    {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ} (h : IsNonDegenerateCombined P q₁ q₂) :
    DeltaCa P = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun μ hμ ↦ ?_
  rcases mem_DeltaCa.1 hμ with ⟨hμV, hμne, hμinv⟩
  rcases mem_Vca.1 hμV with ⟨hμ0, hμca, _⟩
  have hμ_univ_pos : 0 < μ Set.univ := by
    have hnorm_pos : 0 < ‖μ‖ := norm_pos_iff.2 hμne
    rwa [BoundedCharge.norm_eq_apply_univ_of_nonneg hμ0] at hnorm_pos
  have hsplit : P.caPart.chargeOp μ + P.pfaPart.chargeOp μ = μ := by
    calc P.caPart.chargeOp μ + P.pfaPart.chargeOp μ
        = (P.caPart.chargeOp + P.pfaPart.chargeOp) μ := rfl
      _ = P.chargeOp μ := by rw [← P.chargeOp_eq_caPart_add_pfaPart]
      _ = μ := hμinv
  have hca_ca : (P.caPart.chargeOp μ).IsCountablyAdditive :=
    P.caPart.isCountablyAdditive_chargeOp P.isCountablyAdditive_caPart hμca
  have hpfa_pfa : (P.pfaPart.chargeOp μ).IsPurelyFinitelyAdditive :=
    theorem_3_5_pfa_chargeOp_mem_pfa hX P.isPurelyFinitelyAdditive_pfaPart μ
  have huniq := BoundedCharge.eq_caPart_and_pfaPart hsplit hca_ca hpfa_pfa
  have hpfa_zero : μ.pfaPart = 0 := BoundedCharge.pfaPart_eq_zero_of_isCountablyAdditive hμca
  have hpfa_op_zero : P.pfaPart.chargeOp μ = 0 := by rw [huniq.2, hpfa_zero]
  have hmass := congrArg (fun τ : BoundedCharge X ↦ τ Set.univ) hpfa_op_zero
  rw [h.1.pfaPart_chargeOp_apply_univ μ, zero_apply] at hmass
  have hpos : 0 < q₂ * μ Set.univ := mul_pos h.2.2 hμ_univ_pos
  linarith

/-- If `P` is a non-degenerate combined Markov kernel on an Ulam-nonmeasurable discrete space
`(X, Σ_d)` and `μ ∈ S_{ba}` is invariant with `μ.caPart ≠ 0` and `μ.pfaPart ≠ 0`, then neither
`μ.caPart` nor `μ.pfaPart` is individually `P.chargeOp`-invariant. -/
theorem theorem_4_4_combined_parts_not_invariant (hX : IsUlamNonmeasurable X)
    {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ} (h : IsNonDegenerateCombined P q₁ q₂)
    {μ : BoundedCharge X} (hμS : μ ∈ Sba X) (hμinv : P.chargeOp μ = μ)
    (hca_ne : μ.caPart ≠ 0) (hpfa_ne : μ.pfaPart ≠ 0) :
    P.chargeOp μ.caPart ≠ μ.caPart ∧ P.chargeOp μ.pfaPart ≠ μ.pfaPart := by
  have hμS' := mem_Sba.1 hμS
  have hpfa_pos : 0 < μ.pfaPart Set.univ := by
    rw [← BoundedCharge.norm_eq_apply_univ_of_nonneg
      (BoundedCharge.pfaPart_nonneg_of_nonneg hμS'.1)]
    exact norm_pos_iff.2 hpfa_ne
  have hca_not_inv : P.chargeOp μ.caPart ≠ μ.caPart := by
    intro hinv_ca
    have hsum : μ.caPart Set.univ + μ.pfaPart Set.univ = 1 := by
      rw [← add_apply, BoundedCharge.caPart_add_pfaPart, hμS'.2]
    have hmem : μ.caPart ∈ DeltaCa P :=
      mem_DeltaCa.2 ⟨mem_Vca.2 ⟨BoundedCharge.caPart_nonneg_of_nonneg hμS'.1,
        BoundedCharge.isCountablyAdditive_caPart μ, by linarith⟩, hca_ne, hinv_ca⟩
    rw [theorem_4_3_combined_no_ca_invariant hX h] at hmem
    exact hmem
  have hpfa_not_inv : P.chargeOp μ.pfaPart ≠ μ.pfaPart := by
    intro hinv_pfa
    have htot : P.chargeOp μ.caPart + P.chargeOp μ.pfaPart = μ.caPart + μ.pfaPart := by
      rw [← map_add P.chargeOp, BoundedCharge.caPart_add_pfaPart, hμinv]
    rw [hinv_pfa] at htot
    exact hca_not_inv (add_right_cancel htot)
  exact ⟨hca_not_inv, hpfa_not_inv⟩

/-- Sharpness variant of `Theorem 4.4`: for a non-degenerate combined Markov kernel on an
Ulam-nonmeasurable discrete space, `μ ∈ S_{ba}` with `P.chargeOp μ = μ` and `μ.caPart ≠ 0`
automatically satisfies `μ.pfaPart ≠ 0` (by `Theorem 4.3`), so `hpfa_ne` is redundant. -/
theorem theorem_4_4_combined_parts_not_invariant_of_caPart_ne (hX : IsUlamNonmeasurable X)
    {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ} (h : IsNonDegenerateCombined P q₁ q₂)
    {μ : BoundedCharge X} (hμS : μ ∈ Sba X) (hμinv : P.chargeOp μ = μ)
    (hca_ne : μ.caPart ≠ 0) :
    P.chargeOp μ.caPart ≠ μ.caPart ∧ P.chargeOp μ.pfaPart ≠ μ.pfaPart := by
  have hpfa_ne : μ.pfaPart ≠ 0 := by
    intro hpfa0
    have hμ_eq : μ = μ.caPart := by
      conv_lhs => rw [← BoundedCharge.caPart_add_pfaPart μ, hpfa0, add_zero]
    have hμS' := mem_Sba.1 hμS
    have hca : μ.IsCountablyAdditive := by
      rw [hμ_eq]
      exact BoundedCharge.isCountablyAdditive_caPart μ
    have hne : μ ≠ 0 := by rw [hμ_eq]; exact hca_ne
    have hmem : μ ∈ DeltaCa P :=
      mem_DeltaCa.2 ⟨mem_Vca.2 ⟨hμS'.1, hca, hμS'.2.le⟩, hne, hμinv⟩
    rw [theorem_4_3_combined_no_ca_invariant hX h] at hmem
    exact hmem
  exact theorem_4_4_combined_parts_not_invariant hX h hμS hμinv hca_ne hpfa_ne

end CombinedMarkovChains

section Section4Examples

attribute [local instance] discreteIccMeasurableSpace

/-- The origin `0 ∈ [0, 1]`. -/
def zeroIcc : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩

private lemma split_half_dirac_add_eta (x : Set.Icc (0 : ℝ) 1) :
    ((1 / 2 : ℝ) • BoundedCharge.dirac x + (1 / 2 : ℝ) • etaNearZero).caPart =
      (1 / 2 : ℝ) • BoundedCharge.dirac x ∧
    ((1 / 2 : ℝ) • BoundedCharge.dirac x + (1 / 2 : ℝ) • etaNearZero).pfaPart =
      (1 / 2 : ℝ) • etaNearZero := by
  have heq := BoundedCharge.eq_caPart_and_pfaPart
    (μ := (1 / 2 : ℝ) • BoundedCharge.dirac x + (1 / 2 : ℝ) • etaNearZero) rfl
    (BoundedCharge.isCountablyAdditive_dirac x).smul
    (mem_Spfa.1 etaNearZero_mem_Spfa).2.1.smul
  exact ⟨heq.1.symm, heq.2.symm⟩

/-- Combined kernel on `([0, 1], Σ_d)` defined by `P x = (1/2) δ₀ + (1/2) η`. -/
def example41Kernel : FinitelyAdditiveSubMarkovKernel (Set.Icc (0 : ℝ) 1) where
  toFun _ := (1 / 2 : ℝ) • BoundedCharge.dirac zeroIcc + (1 / 2 : ℝ) • etaNearZero
  nonneg' _ := add_nonneg (smul_nonneg (by norm_num) (BoundedCharge.dirac_nonneg zeroIcc))
    (smul_nonneg (by norm_num) (mem_Spfa.1 etaNearZero_mem_Spfa).1)
  apply_univ_le_one' _ := by
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      BoundedCharge.dirac_apply_of_mem zeroIcc MeasurableSet.univ (Set.mem_univ zeroIcc),
      (mem_Spfa.1 etaNearZero_mem_Spfa).2.2]
    norm_num
  measurable_apply' _ _ := Measurable.of_discrete

@[simp]
theorem example41Kernel_apply (x : Set.Icc (0 : ℝ) 1) :
    example41Kernel x = (1 / 2 : ℝ) • BoundedCharge.dirac zeroIcc + (1 / 2 : ℝ) • etaNearZero := by
  rfl

/-- The unique invariant probability charge `μ* = (1/2) δ₀ + (1/2) η` for `example41Kernel`. -/
def example41Invariant : BoundedCharge (Set.Icc (0 : ℝ) 1) :=
  (1 / 2 : ℝ) • BoundedCharge.dirac zeroIcc + (1 / 2 : ℝ) • etaNearZero

theorem example41Kernel_isCombined :
    IsNonDegenerateCombined example41Kernel (1 / 2) (1 / 2) := by
  have hSpfa := mem_Spfa.1 etaNearZero_mem_Spfa
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun x ↦ ?_, fun x ↦ ?_⟩,
    by norm_num, by norm_num⟩
  · rw [example41Kernel.caPart_apply, example41Kernel_apply,
      (split_half_dirac_add_eta zeroIcc).1, smul_apply, smul_eq_mul,
      BoundedCharge.dirac_apply_of_mem zeroIcc MeasurableSet.univ (Set.mem_univ zeroIcc), mul_one]
  · rw [example41Kernel.pfaPart_apply, example41Kernel_apply,
      (split_half_dirac_add_eta zeroIcc).2, smul_apply, smul_eq_mul, hSpfa.2.2, mul_one]

/-- Transition probabilities for `example41Kernel` (Figure 1, `arXiv:2105.10418v2`, lines
709–711): from any `x ∈ [0, 1]`, the chain moves to `{0}` with probability `1/2` and to `(0, ε)`
with probability `1/2` for every `ε > 0`. -/
theorem example41Kernel_transition_probs :
    (∀ x : Set.Icc (0 : ℝ) 1, example41Kernel x {zeroIcc} = 1 / 2) ∧
      (∀ (x : Set.Icc (0 : ℝ) 1) {ε : ℝ}, 0 < ε →
        example41Kernel.pfaPart x {y : Set.Icc (0 : ℝ) 1 | 0 < y.1 ∧ y.1 < ε} = 1 / 2 ∧
          example41Kernel x {y : Set.Icc (0 : ℝ) 1 | 0 < y.1 ∧ y.1 < ε} = 1 / 2) := by
  refine ⟨fun x ↦ ?_, fun x ε hε ↦ ⟨?_, ?_⟩⟩
  · rw [example41Kernel_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      BoundedCharge.dirac_apply_of_mem zeroIcc MeasurableSet.of_discrete
        (Set.mem_singleton zeroIcc),
      etaNearZero_apply_singleton zeroIcc]
    norm_num
  · rw [example41Kernel.pfaPart_apply, example41Kernel_apply,
      (split_half_dirac_add_eta zeroIcc).2, smul_apply, smul_eq_mul, etaNearZero_apply_Ioo hε,
      mul_one]
  · have hnot : zeroIcc ∉ {y : Set.Icc (0 : ℝ) 1 | 0 < y.1 ∧ y.1 < ε} := fun hmem ↦
      lt_irrefl (0 : ℝ) hmem.1
    rw [example41Kernel_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      BoundedCharge.dirac_apply_of_notMem zeroIcc hnot, etaNearZero_apply_Ioo hε]
    norm_num

theorem example41Kernel_chargeOp_eq (μ : BoundedCharge (Set.Icc (0 : ℝ) 1)) :
    example41Kernel.chargeOp μ = μ Set.univ • example41Invariant := by
  refine BoundedCharge.ext fun s hs ↦ ?_
  rw [example41Kernel.chargeOp_apply μ hs, smul_apply, smul_eq_mul]
  have hfn : example41Kernel.toBoundedBorelMap s hs =
      BoundedBorelMap.const (example41Invariant s) := by
    ext x
    rw [FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply, BoundedBorelMap.const_apply]
    rfl
  rw [hfn, BoundedCharge.integral_const]
  ring

theorem example41Kernel_properties :
    example41Invariant ∈ Sba (Set.Icc (0 : ℝ) 1) ∧
      (∀ μ ∈ Sba (Set.Icc (0 : ℝ) 1), example41Kernel.chargeOp μ = example41Invariant) ∧
      (∀ μ ∈ Sba (Set.Icc (0 : ℝ) 1), example41Kernel.chargeOp μ = μ ↔ μ = example41Invariant) ∧
      example41Invariant.caPart = (1 / 2 : ℝ) • BoundedCharge.dirac zeroIcc ∧
      example41Invariant.pfaPart = (1 / 2 : ℝ) • etaNearZero ∧
      example41Invariant.caPart ≠ 0 ∧ example41Invariant.pfaPart ≠ 0 ∧
      example41Kernel.chargeOp example41Invariant.caPart = (1 / 2 : ℝ) • example41Invariant ∧
      example41Kernel.chargeOp example41Invariant.pfaPart = (1 / 2 : ℝ) • example41Invariant ∧
      example41Kernel.chargeOp example41Invariant.caPart ≠ example41Invariant.caPart ∧
      example41Kernel.chargeOp example41Invariant.pfaPart ≠ example41Invariant.pfaPart := by
  have hSpfa := mem_Spfa.1 etaNearZero_mem_Spfa
  have hS : example41Invariant ∈ Sba (Set.Icc (0 : ℝ) 1) := by
    rw [mem_Sba]
    refine ⟨add_nonneg (smul_nonneg (by norm_num) (BoundedCharge.dirac_nonneg zeroIcc))
      (smul_nonneg (by norm_num) hSpfa.1), ?_⟩
    change ((1 / 2 : ℝ) • BoundedCharge.dirac zeroIcc + (1 / 2 : ℝ) • etaNearZero) Set.univ = 1
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      BoundedCharge.dirac_apply_of_mem zeroIcc MeasurableSet.univ (Set.mem_univ zeroIcc), hSpfa.2.2]
    norm_num
  have hA_Sba : ∀ μ ∈ Sba (Set.Icc (0 : ℝ) 1), example41Kernel.chargeOp μ = example41Invariant :=
    fun μ hμ ↦ by rw [example41Kernel_chargeOp_eq, (mem_Sba.1 hμ).2, one_smul]
  have huniq : ∀ μ ∈ Sba (Set.Icc (0 : ℝ) 1),
      example41Kernel.chargeOp μ = μ ↔ μ = example41Invariant := fun μ hμ ↦ by
    rw [hA_Sba μ hμ]; exact eq_comm
  have hparts : example41Invariant.caPart = (1 / 2 : ℝ) • BoundedCharge.dirac zeroIcc ∧
      example41Invariant.pfaPart = (1 / 2 : ℝ) • etaNearZero := by
    have heq := BoundedCharge.eq_caPart_and_pfaPart (μ := example41Invariant) rfl
      (BoundedCharge.isCountablyAdditive_dirac zeroIcc).smul hSpfa.2.1.smul
    exact ⟨heq.1.symm, heq.2.symm⟩
  have hca_ne : example41Invariant.caPart ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun τ : BoundedCharge (Set.Icc (0 : ℝ) 1) ↦ τ Set.univ) h0
    rw [hparts.1, smul_apply, smul_eq_mul,
      BoundedCharge.dirac_apply_of_mem zeroIcc MeasurableSet.univ (Set.mem_univ zeroIcc),
      zero_apply] at h
    norm_num at h
  have hpfa_ne : example41Invariant.pfaPart ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun τ : BoundedCharge (Set.Icc (0 : ℝ) 1) ↦ τ Set.univ) h0
    rw [hparts.2, smul_apply, smul_eq_mul, hSpfa.2.2, zero_apply] at h
    norm_num at h
  have hAca : example41Kernel.chargeOp example41Invariant.caPart =
      (1 / 2 : ℝ) • example41Invariant := by
    rw [example41Kernel_chargeOp_eq, hparts.1, smul_apply, smul_eq_mul,
      BoundedCharge.dirac_apply_of_mem zeroIcc MeasurableSet.univ (Set.mem_univ zeroIcc), mul_one]
  have hApfa : example41Kernel.chargeOp example41Invariant.pfaPart =
      (1 / 2 : ℝ) • example41Invariant := by
    rw [example41Kernel_chargeOp_eq, hparts.2, smul_apply, smul_eq_mul, hSpfa.2.2, mul_one]
  have hca_diff : example41Kernel.chargeOp example41Invariant.caPart ≠ example41Invariant.caPart :=
    fun heq ↦ by
      have h := congrArg (fun τ : BoundedCharge (Set.Icc (0 : ℝ) 1) ↦ τ {zeroIcc}) heq
      rw [hAca, hparts.1] at h
      simp only [example41Invariant, smul_apply, add_apply, smul_eq_mul,
        BoundedCharge.dirac_apply_of_mem zeroIcc MeasurableSet.of_discrete (Set.mem_singleton _),
        etaNearZero_apply_singleton] at h
      norm_num at h
  have hpfa_diff :
      example41Kernel.chargeOp example41Invariant.pfaPart ≠ example41Invariant.pfaPart :=
    fun heq ↦ by
      have h := congrArg (fun τ : BoundedCharge (Set.Icc (0 : ℝ) 1) ↦ τ {zeroIcc}) heq
      rw [hApfa, hparts.2] at h
      simp only [example41Invariant, smul_apply, add_apply, smul_eq_mul,
        BoundedCharge.dirac_apply_of_mem zeroIcc MeasurableSet.of_discrete (Set.mem_singleton _),
        etaNearZero_apply_singleton] at h
      norm_num at h
  exact ⟨hS, hA_Sba, huniq, hparts.1, hparts.2, hca_ne, hpfa_ne, hAca, hApfa, hca_diff, hpfa_diff⟩

/-- For `example41Kernel`, `Δ_{ca} = ∅` unconditionally under standard Lean axioms (`Theorem 4.3`
illustrated on Example 4.1, `arXiv:2105.10418v2`, line 743). -/
theorem example41Kernel_deltaCa_empty : DeltaCa example41Kernel = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun μ hμ ↦ ?_
  rcases mem_DeltaCa.1 hμ with ⟨hμV, hμne, hμinv⟩
  rcases mem_Vca.1 hμV with ⟨hμ0, hμca, _⟩
  have hμ_univ_pos : 0 < μ Set.univ := by
    have hnp : 0 < ‖μ‖ := norm_pos_iff.2 hμne
    rwa [BoundedCharge.norm_eq_apply_univ_of_nonneg hμ0] at hnp
  have hμ_eq : μ = μ Set.univ • example41Invariant :=
    hμinv.symm.trans (example41Kernel_chargeOp_eq μ)
  have hpfa_zero : μ.pfaPart = 0 :=
    BoundedCharge.pfaPart_eq_zero_of_isCountablyAdditive hμca
  have hpfa_ne : μ.pfaPart ≠ 0 := by
    rw [hμ_eq, BoundedCharge.pfaPart_smul]
    exact smul_ne_zero hμ_univ_pos.ne' example41Kernel_properties.2.2.2.2.2.2.1
  exact hpfa_ne hpfa_zero

/-- Erratum counterexample witness (`arXiv:2105.10418v2`, line 743): the text states
`A μ_{ca} = μ ≠ μ_{ca}` and `A μ_{pfa} = μ ≠ μ_{pfa}` for `μ = example41Invariant`, whereas
`A μ_{ca} = (1/2) μ ≠ μ` and `A μ_{pfa} = (1/2) μ ≠ μ`. -/
theorem example41Kernel_erratum_witness :
    example41Kernel.chargeOp example41Invariant.caPart ≠ example41Invariant ∧
      example41Kernel.chargeOp example41Invariant.pfaPart ≠ example41Invariant := by
  have hp := example41Kernel_properties
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (fun τ : BoundedCharge (Set.Icc (0 : ℝ) 1) ↦ τ Set.univ)
      (hp.2.2.2.2.2.2.2.1.symm.trans h)
    rw [smul_apply, smul_eq_mul, (mem_Sba.1 hp.1).2] at h1
    norm_num at h1
  · have h1 := congrArg (fun τ : BoundedCharge (Set.Icc (0 : ℝ) 1) ↦ τ Set.univ)
      (hp.2.2.2.2.2.2.2.2.1.symm.trans h)
    rw [smul_apply, smul_eq_mul, (mem_Sba.1 hp.1).2] at h1
    norm_num at h1

/-- Combined kernel on `([0, 1], Σ_d)` defined by `P x = (1/2) δ_x + (1/2) η`. -/
def example42Kernel : FinitelyAdditiveSubMarkovKernel (Set.Icc (0 : ℝ) 1) where
  toFun x := (1 / 2 : ℝ) • BoundedCharge.dirac x + (1 / 2 : ℝ) • etaNearZero
  nonneg' x := add_nonneg (smul_nonneg (by norm_num) (BoundedCharge.dirac_nonneg x))
    (smul_nonneg (by norm_num) (mem_Spfa.1 etaNearZero_mem_Spfa).1)
  apply_univ_le_one' x := by
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      BoundedCharge.dirac_apply_of_mem x MeasurableSet.univ (Set.mem_univ x),
      (mem_Spfa.1 etaNearZero_mem_Spfa).2.2]
    norm_num
  measurable_apply' _ _ := Measurable.of_discrete

@[simp]
theorem example42Kernel_apply (x : Set.Icc (0 : ℝ) 1) :
    example42Kernel x = (1 / 2 : ℝ) • BoundedCharge.dirac x + (1 / 2 : ℝ) • etaNearZero := by
  rfl

theorem example42Kernel_isCombined :
    IsNonDegenerateCombined example42Kernel (1 / 2) (1 / 2) := by
  have hSpfa := mem_Spfa.1 etaNearZero_mem_Spfa
  have hsplit (x : Set.Icc (0 : ℝ) 1) :
      example42Kernel.caPart x = (1 / 2 : ℝ) • BoundedCharge.dirac x ∧
        example42Kernel.pfaPart x = (1 / 2 : ℝ) • etaNearZero := by
    rw [FinitelyAdditiveSubMarkovKernel.caPart_apply, FinitelyAdditiveSubMarkovKernel.pfaPart_apply]
    have hsum : (1 / 2 : ℝ) • BoundedCharge.dirac x + (1 / 2 : ℝ) • etaNearZero =
        example42Kernel x := rfl
    have heq := BoundedCharge.eq_caPart_and_pfaPart hsum
      (BoundedCharge.isCountablyAdditive_dirac x).smul hSpfa.2.1.smul
    exact ⟨heq.1.symm, heq.2.symm⟩
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun x ↦ ?_, fun x ↦ ?_⟩,
    by norm_num, by norm_num⟩
  · rw [(hsplit x).1, smul_apply, smul_eq_mul,
      BoundedCharge.dirac_apply_of_mem x MeasurableSet.univ (Set.mem_univ x), mul_one]
  · rw [(hsplit x).2, smul_apply, smul_eq_mul, hSpfa.2.2, mul_one]

/-- Transition probabilities for `example42Kernel` (Figure 2, `arXiv:2105.10418v2`, lines
752–754): from any `x ∈ [0, 1]`, the chain stays at `{x}` with probability `1/2`, and its purely
finitely additive part assigns `P_{pfa}(x, (0, ε)) = 1/2` for every `ε > 0`. -/
theorem example42Kernel_transition_probs :
    (∀ x : Set.Icc (0 : ℝ) 1, example42Kernel x {x} = 1 / 2) ∧
      (∀ (x : Set.Icc (0 : ℝ) 1) {ε : ℝ}, 0 < ε →
        example42Kernel.pfaPart x {y : Set.Icc (0 : ℝ) 1 | 0 < y.1 ∧ y.1 < ε} = 1 / 2) := by
  have hSpfa := mem_Spfa.1 etaNearZero_mem_Spfa
  have hpfa_eq (x : Set.Icc (0 : ℝ) 1) :
      example42Kernel.pfaPart x = (1 / 2 : ℝ) • etaNearZero := by
    rw [FinitelyAdditiveSubMarkovKernel.pfaPart_apply]
    have hsum : (1 / 2 : ℝ) • BoundedCharge.dirac x + (1 / 2 : ℝ) • etaNearZero =
        example42Kernel x := rfl
    exact (BoundedCharge.eq_caPart_and_pfaPart hsum
      (BoundedCharge.isCountablyAdditive_dirac x).smul hSpfa.2.1.smul).2.symm
  refine ⟨fun x ↦ ?_, fun x ε hε ↦ ?_⟩
  · rw [example42Kernel_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      BoundedCharge.dirac_apply_of_mem x MeasurableSet.of_discrete (Set.mem_singleton x),
      etaNearZero_apply_singleton x]
    norm_num
  · rw [hpfa_eq x, smul_apply, smul_eq_mul, etaNearZero_apply_Ioo hε, mul_one]

theorem example42Kernel_chargeOp_eq (μ : BoundedCharge (Set.Icc (0 : ℝ) 1)) :
    example42Kernel.chargeOp μ = (1 / 2 : ℝ) • μ + ((1 / 2 : ℝ) * μ Set.univ) • etaNearZero := by
  refine BoundedCharge.ext fun s hs ↦ ?_
  rw [example42Kernel.chargeOp_apply μ hs, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul]
  have hfn : example42Kernel.toBoundedBorelMap s hs =
      (1 / 2 : ℝ) • BoundedBorelMap.indicator s hs +
        BoundedBorelMap.const ((1 / 2 : ℝ) * etaNearZero s) := by
    ext x
    rw [FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply, BoundedBorelMap.add_apply,
      BoundedBorelMap.smul_apply, smul_eq_mul, BoundedBorelMap.indicator_apply,
      BoundedBorelMap.const_apply]
    change ((1 / 2 : ℝ) • BoundedCharge.dirac x + (1 / 2 : ℝ) • etaNearZero) s = _
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      BoundedCharge.dirac_apply x hs]
  rw [hfn, BoundedCharge.integral_add, BoundedCharge.integral_smul,
    BoundedCharge.integral_indicator, BoundedCharge.integral_const]
  ring

/-- Properties of `example42Kernel`: `A μ = (1/2) μ + (1/2) η` on `S_{ba}`, `η` is the unique
invariant probability charge, `Δ_{ba} = Δ_{pfa} ≠ ∅`, and `Δ_{ca} = ∅` (proved in Lean with
standard axioms without the continuum hypothesis). -/
theorem example42Kernel_properties :
    (∀ μ ∈ Sba (Set.Icc (0 : ℝ) 1),
      example42Kernel.chargeOp μ = (1 / 2 : ℝ) • μ + (1 / 2 : ℝ) • etaNearZero) ∧
      (∀ μ ∈ Sba (Set.Icc (0 : ℝ) 1), example42Kernel.chargeOp μ = μ ↔ μ = etaNearZero) ∧
      DeltaBa example42Kernel = DeltaPfa example42Kernel ∧
      etaNearZero ∈ DeltaPfa example42Kernel ∧
      DeltaCa example42Kernel = ∅ := by
  have hSpfa := mem_Spfa.1 etaNearZero_mem_Spfa
  have hA_Sba : ∀ μ ∈ Sba (Set.Icc (0 : ℝ) 1),
      example42Kernel.chargeOp μ = (1 / 2 : ℝ) • μ + (1 / 2 : ℝ) • etaNearZero := fun μ hμ ↦ by
    rw [example42Kernel_chargeOp_eq μ, (mem_Sba.1 hμ).2, mul_one]
  have huniq : ∀ μ ∈ Sba (Set.Icc (0 : ℝ) 1),
      example42Kernel.chargeOp μ = μ ↔ μ = etaNearZero := fun μ hμ ↦ by
    rw [hA_Sba μ hμ]
    constructor
    · intro h
      refine BoundedCharge.ext fun s hs ↦ ?_
      have hs_eq := congrArg (fun τ : BoundedCharge (Set.Icc (0 : ℝ) 1) ↦ τ s) h
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at hs_eq
      linarith
    · rintro rfl
      refine BoundedCharge.ext fun s hs ↦ ?_
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
  have heta_inv : example42Kernel.chargeOp etaNearZero = etaNearZero :=
    (huniq etaNearZero (Spfa.subset_Sba etaNearZero_mem_Spfa)).2 rfl
  have heta_ne : etaNearZero ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun τ : BoundedCharge (Set.Icc (0 : ℝ) 1) ↦ τ Set.univ) h0
    rw [hSpfa.2.2, zero_apply] at h1
    norm_num at h1
  have heta_mem : etaNearZero ∈ DeltaPfa example42Kernel :=
    mem_DeltaPfa.2 ⟨Spfa.subset_Vpfa etaNearZero_mem_Spfa, heta_ne, heta_inv⟩
  have hba_eq : DeltaBa example42Kernel = DeltaPfa example42Kernel := by
    refine Set.ext fun μ ↦ ⟨fun hμ ↦ ?_, fun hμ ↦ DeltaPfa.subset_DeltaBa hμ⟩
    have hμ' := mem_DeltaBa.1 hμ
    have hμV := mem_Vba.1 hμ'.1
    have hμ_univ_pos : 0 < μ Set.univ := by
      have hnp : 0 < ‖μ‖ := norm_pos_iff.2 hμ'.2.1
      rwa [BoundedCharge.norm_eq_apply_univ_of_nonneg hμV.1] at hnp
    let ν : BoundedCharge (Set.Icc (0 : ℝ) 1) := (μ Set.univ)⁻¹ • μ
    have hνS : ν ∈ Sba (Set.Icc (0 : ℝ) 1) := mem_Sba.2
      ⟨smul_nonneg (inv_nonneg.2 hμ_univ_pos.le) hμV.1,
        by rw [smul_apply, smul_eq_mul, inv_mul_cancel₀ hμ_univ_pos.ne']⟩
    have hνinv : example42Kernel.chargeOp ν = ν := by
      rw [map_smul, hμ'.2.2]
    have hν_eq : ν = etaNearZero := (huniq ν hνS).1 hνinv
    have hμ_eq : μ = μ Set.univ • etaNearZero := by
      rw [← hν_eq, smul_smul, mul_inv_cancel₀ hμ_univ_pos.ne', one_smul]
    have hμpfa : μ.IsPurelyFinitelyAdditive := by
      rw [hμ_eq]
      exact hSpfa.2.1.smul
    exact mem_DeltaPfa.2 ⟨mem_Vpfa.2 ⟨hμV.1, hμpfa, hμV.2⟩, hμ'.2⟩
  have hca_empty : DeltaCa example42Kernel = ∅ := Set.eq_empty_iff_forall_notMem.2 fun μ hμ ↦ by
    have hba := mem_DeltaPfa.1 (hba_eq ▸ DeltaCa.subset_DeltaBa hμ)
    have hμV := mem_Vca.1 (mem_DeltaCa.1 hμ).1
    have hbaV := mem_Vpfa.1 hba.1
    exact hba.2.1 (BoundedCharge.eq_zero_of_isCountablyAdditive_of_isPurelyFinitelyAdditive
      hμV.2.1 hbaV.2.1)
  exact ⟨hA_Sba, huniq, hba_eq, heta_mem, hca_empty⟩

end Section4Examples

/-- Joint non-vacuity witness on `(ℕ, ⊤)` under standard Lean axioms:
`P x = (1/2) δ₀ + (1/2) η_ℕ` and `μ = (1/2) δ₀ + (1/2) η_ℕ` satisfy `IsUlamNonmeasurable ℕ`,
`IsNonDegenerateCombined P (1/2) (1/2)`, `μ ∈ S_{ba}`, `P.chargeOp μ = μ`, `μ.caPart ≠ 0`, and
`μ.pfaPart ≠ 0`, confirming unconditional non-vacuity of `Theorem 4.3` and `Theorem 4.4`. -/
theorem nat_joint_witness_theorem_4_4 :
    ∃ (P : FinitelyAdditiveSubMarkovKernel ℕ) (μ : BoundedCharge ℕ),
      IsUlamNonmeasurable ℕ ∧ IsNonDegenerateCombined P (1 / 2) (1 / 2) ∧
        μ ∈ Sba ℕ ∧ P.chargeOp μ = μ ∧ μ.caPart ≠ 0 ∧ μ.pfaPart ≠ 0 := by
  let η : BoundedCharge ℕ := BoundedCharge.ofUltrafilter (Filter.hyperfilter ℕ)
  have hη0 : 0 ≤ η := BoundedCharge.ofUltrafilter_nonneg _
  have hη1 : η Set.univ = 1 := BoundedCharge.ofUltrafilter_univ _
  have hηpfa : η.IsPurelyFinitelyAdditive :=
    BoundedCharge.isPurelyFinitelyAdditive_ofUltrafilter_hyperfilter_nat
  let μ : BoundedCharge ℕ := (1 / 2 : ℝ) • BoundedCharge.dirac 0 + (1 / 2 : ℝ) • η
  have hμ1 : μ Set.univ = 1 := by
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      BoundedCharge.dirac_apply_of_mem 0 MeasurableSet.univ (Set.mem_univ 0), hη1]
    norm_num
  let P : FinitelyAdditiveSubMarkovKernel ℕ :=
    { toFun := fun _ ↦ μ
      nonneg' := fun _ ↦ add_nonneg (smul_nonneg (by norm_num) (BoundedCharge.dirac_nonneg 0))
        (smul_nonneg (by norm_num) hη0)
      apply_univ_le_one' := fun _ ↦ hμ1.le
      measurable_apply' := fun _ _ ↦ Measurable.of_discrete }
  have hsplit := BoundedCharge.eq_caPart_and_pfaPart (μ := μ) rfl
    (BoundedCharge.isCountablyAdditive_dirac 0).smul hηpfa.smul
  have hcomb : IsNonDegenerateCombined P (1 / 2) (1 / 2) := by
    refine ⟨⟨by norm_num, by norm_num, by norm_num, fun x ↦ ?_, fun x ↦ ?_⟩,
      by norm_num, by norm_num⟩
    · have hPx : P x = μ := rfl
      rw [P.caPart_apply, hPx, ← hsplit.1, smul_apply, smul_eq_mul,
        BoundedCharge.dirac_apply_of_mem 0 MeasurableSet.univ (Set.mem_univ 0), mul_one]
    · have hPx : P x = μ := rfl
      rw [P.pfaPart_apply, hPx, ← hsplit.2, smul_apply, smul_eq_mul, hη1, mul_one]
  have hμinv : P.chargeOp μ = μ := by
    refine BoundedCharge.ext fun s hs ↦ ?_
    rw [P.chargeOp_apply μ hs]
    have hfn : P.toBoundedBorelMap s hs = BoundedBorelMap.const (μ s) := by
      ext x
      rw [FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply, BoundedBorelMap.const_apply]
      rfl
    rw [hfn, BoundedCharge.integral_const, hμ1, mul_one]
  have hca_ne : μ.caPart ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun τ : BoundedCharge ℕ ↦ τ Set.univ) (hsplit.1.trans h0)
    rw [smul_apply, smul_eq_mul,
      BoundedCharge.dirac_apply_of_mem 0 MeasurableSet.univ (Set.mem_univ 0), zero_apply] at h1
    norm_num at h1
  have hpfa_ne : μ.pfaPart ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun τ : BoundedCharge ℕ ↦ τ Set.univ) (hsplit.2.trans h0)
    rw [smul_apply, smul_eq_mul, hη1, zero_apply] at h1
    norm_num at h1
  exact ⟨P, μ, isUlamNonmeasurable_nat, hcomb, mem_Sba.2 ⟨P.nonneg 0, hμ1⟩, hμinv, hca_ne, hpfa_ne⟩

end Papers.arxiv_2105_10418

end
