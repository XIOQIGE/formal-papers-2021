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
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2105_10418.InvariantMeasures

/-!
# Asymptotic Behavior of Decomposition Norms under `(H₁)` and `(H₂)` (Section 5)

Formalizes Section 5 of A. I. Zhdanok and A. K. Khuruma, *Decompositions of finitely additive
Markov chains and invariant measures in discrete space* (`arXiv:2105.10418v2`, compiled source
`zai_hak_arXiv_5_v2.tex`).

## Main declarations

- `Papers.arxiv_2105_10418.ConditionH1`, `ConditionH2`: conditions `(H₁)`
  (`A_{ca}(V_{pfa}) ⊆ V_{ca}`) and `(H₂)` (`A_{ca}(V_{pfa}) ⊆ V_{pfa}`).
- `Papers.arxiv_2105_10418.comment_5_1_iterated_part_ne_part_iterated`: non-commutativity of
  Yosida–Hewitt projection and Markov iteration in general.
- `Papers.arxiv_2105_10418.theorem_5_1_norm_asymptotics_H1`,
  `comment_5_2_norms_independent_of_initial`, `corollary_5_1_invariant_component_norms_H1`:
  component norm stabilization under `(H₁)`, independence from initial component norms, and
  `Δ_{ca} = Δ_{pfa} = ∅`.
- `Papers.arxiv_2105_10418.theorem_5_2_norm_asymptotics_H2`,
  `comment_5_3_linear_dependence_on_initial`, `corollary_5_2_uniform_exponential_convergence_H2`,
  `corollary_5_3_invariant_purely_pfa_H2`: geometric decay under `(H₂)`, linear dependence on
  initial component norms, uniform exponential convergence, and `Δ_{ba} = Δ_{pfa} ≠ ∅`,
  `Δ_{ca} = ∅`.
- `Papers.arxiv_2105_10418.example41Kernel_satisfies_H1`, `example42Kernel_satisfies_H2`,
  `nat_joint_witness_H1`, `nat_joint_witness_H2`: constructive `(H₁)`/`(H₂)` verification and
  joint non-vacuity witnesses on `(ℕ, ⊤)` under standard Lean axioms.

## Source correspondence

- `Comment 5.1` (`zai_hak_arXiv_5_v2.tex:798-800`): `comment_5_1_iterated_part_ne_part_iterated`.
- Condition `(H₁)` (lines 829–830): `ConditionH1`, `conditionH1_def`.
- `Theorem 5.1` (lines 834–850): `theorem_5_1_norm_asymptotics_H1`.
- `Comment 5.2` (lines 905–907): `comment_5_2_norms_independent_of_initial`.
- `Corollary 5.1` (lines 910–917): `corollary_5_1_invariant_component_norms_H1`.
- Condition `(H₂)` (lines 930–931): `ConditionH2`, `conditionH2_def`.
- `Theorem 5.2` (lines 935–938): `theorem_5_2_norm_asymptotics_H2`.
- `Comment 5.3` (lines 1007–1009): `comment_5_3_linear_dependence_on_initial`.
- `Corollary 5.2` (lines 1024–1027): `corollary_5_2_uniform_exponential_convergence_H2`.
- `Corollary 5.3` (lines 1029–1034): `corollary_5_3_invariant_purely_pfa_H2`.
- Examples and non-vacuity (`Example 4.1`, `Example 4.2`): `example41Kernel_satisfies_H1`,
  `example42Kernel_satisfies_H2`, `nat_joint_witness_H1`, `nat_joint_witness_H2`.

## Formalization Notes

None in Section 5. (Purely typographical artifacts in `zai_hak_arXiv_5_v2.tex`—`q]_{2}` at line
857 and the stray `A` in `A\mu^{n+1}_{pfa}` at line 879—do not affect the mathematical statements.)
-/

public section

noncomputable section

namespace Papers.arxiv_2105_10418

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped Topology

section ConditionsAndHelpers

variable {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Condition `(H₁)`: `A_{ca}(V_{pfa}) ⊆ V_{ca}`, i.e. `P.caPart.chargeOp` maps every charge in
`V_{pfa}` into `V_{ca}`. -/
def ConditionH1 (P : FinitelyAdditiveSubMarkovKernel X) : Prop :=
  ∀ μ ∈ Vpfa X, P.caPart.chargeOp μ ∈ Vca X

theorem conditionH1_def (P : FinitelyAdditiveSubMarkovKernel X) :
    ConditionH1 P ↔ ∀ μ ∈ Vpfa X, P.caPart.chargeOp μ ∈ Vca X :=
  Iff.rfl

/-- Condition `(H₂)`: `A_{ca}(V_{pfa}) ⊆ V_{pfa}`, i.e. `P.caPart.chargeOp` maps every charge in
`V_{pfa}` into `V_{pfa}`. -/
def ConditionH2 (P : FinitelyAdditiveSubMarkovKernel X) : Prop :=
  ∀ μ ∈ Vpfa X, P.caPart.chargeOp μ ∈ Vpfa X

theorem conditionH2_def (P : FinitelyAdditiveSubMarkovKernel X) :
    ConditionH2 P ↔ ∀ μ ∈ Vpfa X, P.caPart.chargeOp μ ∈ Vpfa X :=
  Iff.rfl

private lemma caPart_mem_Vca_of_mem_Sba {μ : BoundedCharge X} (hμ : μ ∈ Sba X) :
    μ.caPart ∈ Vca X := by
  have hμ' := mem_Sba.1 hμ
  exact mem_Vca.2 ⟨BoundedCharge.caPart_nonneg_of_nonneg hμ'.1,
    BoundedCharge.isCountablyAdditive_caPart μ,
    ((BoundedCharge.caPart_le_of_nonneg hμ'.1) Set.univ .of_discrete).trans_eq hμ'.2⟩

private lemma pfaPart_mem_Vpfa_of_mem_Sba {μ : BoundedCharge X} (hμ : μ ∈ Sba X) :
    μ.pfaPart ∈ Vpfa X := by
  have hμ' := mem_Sba.1 hμ
  exact mem_Vpfa.2 ⟨BoundedCharge.pfaPart_nonneg_of_nonneg hμ'.1,
    BoundedCharge.isPurelyFinitelyAdditive_pfaPart μ,
    ((BoundedCharge.pfaPart_le_of_nonneg hμ'.1) Set.univ .of_discrete).trans_eq hμ'.2⟩

omit [DiscreteMeasurableSpace X] in
private lemma norm_parts_sum_eq_one_of_mem_Sba {μ : BoundedCharge X} (hμ : μ ∈ Sba X) :
    μ.caPart Set.univ + μ.pfaPart Set.univ = 1 := by
  rw [← add_apply, BoundedCharge.caPart_add_pfaPart, (mem_Sba.1 hμ).2]

private lemma caPart_chargeOp_step_of_H1 (hX : IsUlamNonmeasurable X)
    {P : FinitelyAdditiveSubMarkovKernel X} (hH1 : ConditionH1 P)
    {μ : BoundedCharge X} (hμ : μ ∈ Sba X) :
    (P.chargeOp μ).caPart = P.caPart.chargeOp μ := by
  have h1 : (P.caPart.chargeOp μ.caPart + P.caPart.chargeOp μ.pfaPart).IsCountablyAdditive :=
    (P.caPart.isCountablyAdditive_chargeOp P.isCountablyAdditive_caPart
      (BoundedCharge.isCountablyAdditive_caPart μ)).add
      (mem_Vca.1 (hH1 μ.pfaPart (pfaPart_mem_Vpfa_of_mem_Sba hμ))).2.1
  have h2 : (P.pfaPart.chargeOp μ.caPart + P.pfaPart.chargeOp μ.pfaPart).IsPurelyFinitelyAdditive :=
    (theorem_3_5_pfa_chargeOp_mem_pfa hX P.isPurelyFinitelyAdditive_pfaPart μ.caPart).add
      (theorem_3_5_pfa_chargeOp_mem_pfa hX P.isPurelyFinitelyAdditive_pfaPart μ.pfaPart)
  have hsum : (P.caPart.chargeOp μ.caPart + P.caPart.chargeOp μ.pfaPart) +
      (P.pfaPart.chargeOp μ.caPart + P.pfaPart.chargeOp μ.pfaPart) = P.chargeOp μ := by
    calc (P.caPart.chargeOp μ.caPart + P.caPart.chargeOp μ.pfaPart) +
          (P.pfaPart.chargeOp μ.caPart + P.pfaPart.chargeOp μ.pfaPart)
        = P.caPart.chargeOp (μ.caPart + μ.pfaPart) +
            P.pfaPart.chargeOp (μ.caPart + μ.pfaPart) := by rw [← map_add, ← map_add]
      _ = (P.caPart.chargeOp + P.pfaPart.chargeOp) μ := by
            rw [BoundedCharge.caPart_add_pfaPart]; rfl
      _ = P.chargeOp μ := by rw [← P.chargeOp_eq_caPart_add_pfaPart]
  have huniq := BoundedCharge.eq_caPart_and_pfaPart hsum h1 h2
  rw [← huniq.1, ← map_add, BoundedCharge.caPart_add_pfaPart]

private lemma caPart_chargeOp_step_of_H2 (hX : IsUlamNonmeasurable X)
    {P : FinitelyAdditiveSubMarkovKernel X} (hH2 : ConditionH2 P)
    {μ : BoundedCharge X} (hμ : μ ∈ Sba X) :
    (P.chargeOp μ).caPart = P.caPart.chargeOp μ.caPart := by
  have h1 : (P.caPart.chargeOp μ.caPart).IsCountablyAdditive :=
    P.caPart.isCountablyAdditive_chargeOp P.isCountablyAdditive_caPart
      (BoundedCharge.isCountablyAdditive_caPart μ)
  have h2 : (P.caPart.chargeOp μ.pfaPart + P.pfaPart.chargeOp μ).IsPurelyFinitelyAdditive :=
    (mem_Vpfa.1 (hH2 μ.pfaPart (pfaPart_mem_Vpfa_of_mem_Sba hμ))).2.1.add
      (theorem_3_5_pfa_chargeOp_mem_pfa hX P.isPurelyFinitelyAdditive_pfaPart μ)
  have hsum : P.caPart.chargeOp μ.caPart +
      (P.caPart.chargeOp μ.pfaPart + P.pfaPart.chargeOp μ) = P.chargeOp μ := by
    calc P.caPart.chargeOp μ.caPart +
          (P.caPart.chargeOp μ.pfaPart + P.pfaPart.chargeOp μ)
        = (P.caPart.chargeOp μ.caPart + P.caPart.chargeOp μ.pfaPart) +
            P.pfaPart.chargeOp μ := by abel
      _ = P.caPart.chargeOp (μ.caPart + μ.pfaPart) + P.pfaPart.chargeOp μ := by rw [← map_add]
      _ = (P.caPart.chargeOp + P.pfaPart.chargeOp) μ := by
            rw [BoundedCharge.caPart_add_pfaPart]; rfl
      _ = P.chargeOp μ := by rw [← P.chargeOp_eq_caPart_add_pfaPart]
  exact (BoundedCharge.eq_caPart_and_pfaPart hsum h1 h2).1.symm

end ConditionsAndHelpers

section TheoremsAndCorollaries

variable {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]

section Comment51

attribute [local instance] discreteIccMeasurableSpace

/-- Non-commutativity of Yosida–Hewitt projection and Markov iteration in general: on
`example41Kernel` with initial charge `etaNearZero`,
`(markovSeq example41Kernel etaNearZero n).caPart ≠ markovSeq example41Kernel etaNearZero.caPart n`
for every `1 ≤ n`. -/
theorem comment_5_1_iterated_part_ne_part_iterated :
    ∀ n : ℕ, 1 ≤ n →
      (markovSeq example41Kernel etaNearZero n).caPart ≠
        markovSeq example41Kernel etaNearZero.caPart n := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  have hseq_eta : ∀ m : ℕ, 1 ≤ m →
      markovSeq example41Kernel etaNearZero m = example41Invariant := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · rw [markovSeq_succ, markovSeq_zero]
        exact example41Kernel_properties.2.1 etaNearZero (Spfa.subset_Sba etaNearZero_mem_Spfa)
      · rw [markovSeq_succ, ih hmpos]
        exact example41Kernel_properties.2.1 example41Invariant example41Kernel_properties.1
  have hca_zero : etaNearZero.caPart = 0 :=
    BoundedCharge.caPart_eq_zero_of_isPurelyFinitelyAdditive (mem_Spfa.1 etaNearZero_mem_Spfa).2.1
  have hLHS : (markovSeq example41Kernel etaNearZero (k + 1)).caPart =
      example41Invariant.caPart := by
    rw [hseq_eta (k + 1) (Nat.succ_pos k)]
  have hzero_seq : ∀ m : ℕ, markovSeq example41Kernel 0 m = 0 := by
    intro m
    induction m with
    | zero => exact markovSeq_zero _ _
    | succ m ih => rw [markovSeq_succ, ih, map_zero]
  have hRHS : markovSeq example41Kernel etaNearZero.caPart (k + 1) = 0 := by
    rw [hca_zero, hzero_seq]
  rw [hLHS, hRHS]
  exact example41Kernel_properties.2.2.2.2.2.1

end Comment51

/-- Norm stabilization under `(H₁)`: for a non-degenerate combined Markov chain on an
Ulam-nonmeasurable discrete space satisfying `(H₁)`, every initial probability charge `μ₁ ∈ S_{ba}`
and every `1 ≤ n` satisfy `‖(A^n μ₁).caPart‖ = (A^n μ₁).caPart(X) = q₁` and
`‖(A^n μ₁).pfaPart‖ = (A^n μ₁).pfaPart(X) = q₂`. -/
theorem theorem_5_1_norm_asymptotics_H1 (hX : IsUlamNonmeasurable X)
    {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ} (hcomb : IsNonDegenerateCombined P q₁ q₂)
    (hH1 : ConditionH1 P) {μ₁ : BoundedCharge X} (hμ₁ : μ₁ ∈ Sba X) {n : ℕ} (hn : 1 ≤ n) :
    let μ := markovSeq P μ₁ n
    ‖μ.caPart‖ = μ.caPart Set.univ ∧ μ.caPart Set.univ = q₁ ∧
      ‖μ.pfaPart‖ = μ.pfaPart Set.univ ∧ μ.pfaPart Set.univ = q₂ := by
  have hcomb' := (isNonDegenerateCombined_def P q₁ q₂).1 hcomb
  have hcombI := (isCombined_def P q₁ q₂).1 hcomb'.1
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  have hμkS : markovSeq P μ₁ k ∈ Sba X := markovSeq_mem_Sba hcomb'.1.isMarkov hμ₁ k
  have hμS : markovSeq P μ₁ (k + 1) ∈ Sba X := markovSeq_mem_Sba hcomb'.1.isMarkov hμ₁ (k + 1)
  have hca_eq : (markovSeq P μ₁ (k + 1)).caPart = P.caPart.chargeOp (markovSeq P μ₁ k) := by
    rw [markovSeq_succ]
    exact caPart_chargeOp_step_of_H1 hX hH1 hμkS
  have hca_univ : (markovSeq P μ₁ (k + 1)).caPart Set.univ = q₁ := by
    rw [hca_eq, hcomb'.1.caPart_chargeOp_apply_univ, (mem_Sba.1 hμkS).2, mul_one]
  have hpfa_univ : (markovSeq P μ₁ (k + 1)).pfaPart Set.univ = q₂ := by
    have hsum := norm_parts_sum_eq_one_of_mem_Sba hμS
    linarith [hcombI.2.2.1]
  have hca_norm : ‖(markovSeq P μ₁ (k + 1)).caPart‖ =
      (markovSeq P μ₁ (k + 1)).caPart Set.univ :=
    BoundedCharge.norm_eq_apply_univ_of_nonneg
      (BoundedCharge.caPart_nonneg_of_nonneg (mem_Sba.1 hμS).1)
  have hpfa_norm : ‖(markovSeq P μ₁ (k + 1)).pfaPart‖ =
      (markovSeq P μ₁ (k + 1)).pfaPart Set.univ :=
    BoundedCharge.norm_eq_apply_univ_of_nonneg
      (BoundedCharge.pfaPart_nonneg_of_nonneg (mem_Sba.1 hμS).1)
  exact ⟨hca_norm, hca_univ, hpfa_norm, hpfa_univ⟩

/-- Comment 5.2: under `(H₁)` for a non-degenerate combined Markov chain on an Ulam-nonmeasurable
discrete space, for any two initial probability charges `μ₁, ν₁ ∈ S_{ba}` and every `1 ≤ n`,
the `ca`- and `pfa`-component norms and total masses at step `n` coincide:
`‖(A^n μ₁).caPart‖ = ‖(A^n ν₁).caPart‖`, `(A^n μ₁).caPart(X) = (A^n ν₁).caPart(X)`,
`‖(A^n μ₁).pfaPart‖ = ‖(A^n ν₁).pfaPart‖`, and `(A^n μ₁).pfaPart(X) = (A^n ν₁).pfaPart(X)`. -/
theorem comment_5_2_norms_independent_of_initial (hX : IsUlamNonmeasurable X)
    {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ} (hcomb : IsNonDegenerateCombined P q₁ q₂)
    (hH1 : ConditionH1 P) {μ₁ ν₁ : BoundedCharge X} (hμ₁ : μ₁ ∈ Sba X) (hν₁ : ν₁ ∈ Sba X)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖(markovSeq P μ₁ n).caPart‖ = ‖(markovSeq P ν₁ n).caPart‖ ∧
      (markovSeq P μ₁ n).caPart Set.univ = (markovSeq P ν₁ n).caPart Set.univ ∧
      ‖(markovSeq P μ₁ n).pfaPart‖ = ‖(markovSeq P ν₁ n).pfaPart‖ ∧
      (markovSeq P μ₁ n).pfaPart Set.univ = (markovSeq P ν₁ n).pfaPart Set.univ := by
  have hμ := theorem_5_1_norm_asymptotics_H1 hX hcomb hH1 hμ₁ hn
  have hν := theorem_5_1_norm_asymptotics_H1 hX hcomb hH1 hν₁ hn
  exact ⟨(hμ.1.trans hμ.2.1).trans (hν.1.trans hν.2.1).symm,
    hμ.2.1.trans hν.2.1.symm,
    (hμ.2.2.1.trans hμ.2.2.2).trans (hν.2.2.1.trans hν.2.2.2).symm,
    hμ.2.2.2.trans hν.2.2.2.symm⟩

/-- Under non-degenerate combined `(H₁)` on a nonempty Ulam-nonmeasurable discrete space, invariant
probability charges exist in `S_{ba}`, every invariant `μ* ∈ S_{ba}` satisfies `‖μ*.caPart‖ = q₁`
and `‖μ*.pfaPart‖ = q₂`, and `Δ_{ca} = Δ_{pfa} = ∅`. -/
theorem corollary_5_1_invariant_component_norms_H1 [Nonempty X] (hX : IsUlamNonmeasurable X)
    {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ} (hcomb : IsNonDegenerateCombined P q₁ q₂)
    (hH1 : ConditionH1 P) :
    (∃ μStar ∈ Sba X, P.chargeOp μStar = μStar) ∧
      (∀ μStar ∈ Sba X, P.chargeOp μStar = μStar →
        ‖μStar.caPart‖ = q₁ ∧ μStar.caPart Set.univ = q₁ ∧
          ‖μStar.pfaPart‖ = q₂ ∧ μStar.pfaPart Set.univ = q₂) ∧
      DeltaCa P = ∅ ∧ DeltaPfa P = ∅ := by
  have hcomb' := (isNonDegenerateCombined_def P q₁ q₂).1 hcomb
  obtain ⟨_, hex⟩ := theorem_4_1_exists_invariant_prob_charge hcomb'.1.isMarkov
  have hfixed : ∀ μStar ∈ Sba X, P.chargeOp μStar = μStar →
      ‖μStar.caPart‖ = q₁ ∧ μStar.caPart Set.univ = q₁ ∧
        ‖μStar.pfaPart‖ = q₂ ∧ μStar.pfaPart Set.univ = q₂ := by
    intro μStar hμS hinv
    have hseq1 : markovSeq P μStar 1 = μStar := by rw [markovSeq_succ, markovSeq_zero, hinv]
    have h51 := theorem_5_1_norm_asymptotics_H1 hX hcomb hH1 hμS (n := 1) le_rfl
    rw [hseq1] at h51
    exact ⟨h51.1.trans h51.2.1, h51.2.1, h51.2.2.1.trans h51.2.2.2, h51.2.2.2⟩
  have hca_empty : DeltaCa P = ∅ := theorem_4_3_combined_no_ca_invariant hX hcomb
  have hpfa_empty : DeltaPfa P = ∅ := Set.eq_empty_iff_forall_notMem.2 fun μ hμ ↦ by
    have hμ' := mem_DeltaPfa.1 hμ
    have hμV := mem_Vpfa.1 hμ'.1
    have hμ_univ_pos : 0 < μ Set.univ := by
      have hnp : 0 < ‖μ‖ := norm_pos_iff.2 hμ'.2.1
      rwa [BoundedCharge.norm_eq_apply_univ_of_nonneg hμV.1] at hnp
    let ν : BoundedCharge X := (μ Set.univ)⁻¹ • μ
    have hνS : ν ∈ Sba X := mem_Sba.2
      ⟨smul_nonneg (inv_nonneg.2 hμ_univ_pos.le) hμV.1,
        by rw [smul_apply, smul_eq_mul, inv_mul_cancel₀ hμ_univ_pos.ne']⟩
    have hνinv : P.chargeOp ν = ν := by rw [map_smul, hμ'.2.2]
    have hνca : ν.caPart = 0 :=
      BoundedCharge.caPart_eq_zero_of_isPurelyFinitelyAdditive hμV.2.1.smul
    have hq1 := (hfixed ν hνS hνinv).2.1
    rw [hνca, zero_apply] at hq1
    linarith [hcomb'.2.1]
  exact ⟨hex, hfixed, hca_empty, hpfa_empty⟩

/-- Geometric decay of the `ca`-component norm under `(H₂)`: for a non-degenerate combined Markov
chain on an Ulam-nonmeasurable discrete space satisfying `(H₂)`, every initial probability charge
`μ₁ ∈ S_{ba}` and every `n : ℕ` satisfy
`‖(A^n μ₁).caPart‖ = (A^n μ₁).caPart(X) = q₁^n ‖μ₁.caPart‖` and
`‖(A^n μ₁).pfaPart‖ = (A^n μ₁).pfaPart(X) = 1 - q₁^n ‖μ₁.caPart‖`. -/
theorem theorem_5_2_norm_asymptotics_H2 (hX : IsUlamNonmeasurable X)
    {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ} (hcomb : IsNonDegenerateCombined P q₁ q₂)
    (hH2 : ConditionH2 P) {μ₁ : BoundedCharge X} (hμ₁ : μ₁ ∈ Sba X) (n : ℕ) :
    let μ := markovSeq P μ₁ n
    ‖μ.caPart‖ = μ.caPart Set.univ ∧
      μ.caPart Set.univ = q₁ ^ n * μ₁.caPart Set.univ ∧
      q₁ ^ n * μ₁.caPart Set.univ = q₁ ^ n * ‖μ₁.caPart‖ ∧
      ‖μ.pfaPart‖ = μ.pfaPart Set.univ ∧
      μ.pfaPart Set.univ = 1 - q₁ ^ n * ‖μ₁.caPart‖ := by
  have hcomb' := (isNonDegenerateCombined_def P q₁ q₂).1 hcomb
  have hμ₁' := mem_Sba.1 hμ₁
  have hμnS : ∀ m : ℕ, markovSeq P μ₁ m ∈ Sba X := markovSeq_mem_Sba hcomb'.1.isMarkov hμ₁
  have hca_univ : ∀ m : ℕ, (markovSeq P μ₁ m).caPart Set.univ = q₁ ^ m * μ₁.caPart Set.univ := by
    intro m
    induction m with
    | zero => simp [markovSeq_zero]
    | succ m ih =>
      rw [markovSeq_succ, caPart_chargeOp_step_of_H2 hX hH2 (hμnS m),
        hcomb'.1.caPart_chargeOp_apply_univ, ih, pow_succ']
      ring
  have hμ₁_ca_norm : μ₁.caPart Set.univ = ‖μ₁.caPart‖ :=
    (BoundedCharge.norm_eq_apply_univ_of_nonneg (BoundedCharge.caPart_nonneg_of_nonneg hμ₁'.1)).symm
  have hca_norm : ‖(markovSeq P μ₁ n).caPart‖ = (markovSeq P μ₁ n).caPart Set.univ :=
    BoundedCharge.norm_eq_apply_univ_of_nonneg
      (BoundedCharge.caPart_nonneg_of_nonneg (mem_Sba.1 (hμnS n)).1)
  have hpfa_norm : ‖(markovSeq P μ₁ n).pfaPart‖ = (markovSeq P μ₁ n).pfaPart Set.univ :=
    BoundedCharge.norm_eq_apply_univ_of_nonneg
      (BoundedCharge.pfaPart_nonneg_of_nonneg (mem_Sba.1 (hμnS n)).1)
  have hpfa_univ : (markovSeq P μ₁ n).pfaPart Set.univ = 1 - q₁ ^ n * ‖μ₁.caPart‖ := by
    have hsum := norm_parts_sum_eq_one_of_mem_Sba (hμnS n)
    rw [hca_univ n, hμ₁_ca_norm] at hsum
    linarith
  exact ⟨hca_norm, hca_univ n, by rw [hμ₁_ca_norm], hpfa_norm, hpfa_univ⟩

/-- Comment 5.3: unlike Theorem 5.1, under `(H₂)` the component norms of `A^n μ₁` depend linearly
on the component norms of the initial probability charge `μ₁ ∈ S_{ba}`:
`‖(A^n μ₁).caPart‖ = q₁^n ‖μ₁.caPart‖` and
`‖(A^n μ₁).pfaPart‖ = (1 - q₁^n) + q₁^n ‖μ₁.pfaPart‖`. -/
theorem comment_5_3_linear_dependence_on_initial (hX : IsUlamNonmeasurable X)
    {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ} (hcomb : IsNonDegenerateCombined P q₁ q₂)
    (hH2 : ConditionH2 P) {μ₁ : BoundedCharge X} (hμ₁ : μ₁ ∈ Sba X) (n : ℕ) :
    ‖(markovSeq P μ₁ n).caPart‖ = q₁ ^ n * ‖μ₁.caPart‖ ∧
      ‖(markovSeq P μ₁ n).pfaPart‖ = (1 - q₁ ^ n) + q₁ ^ n * ‖μ₁.pfaPart‖ := by
  have hμ₁' := mem_Sba.1 hμ₁
  have h52 := theorem_5_2_norm_asymptotics_H2 hX hcomb hH2 hμ₁ n
  have hca_norm : ‖μ₁.caPart‖ = μ₁.caPart Set.univ :=
    BoundedCharge.norm_eq_apply_univ_of_nonneg (BoundedCharge.caPart_nonneg_of_nonneg hμ₁'.1)
  have hpfa_norm : ‖μ₁.pfaPart‖ = μ₁.pfaPart Set.univ :=
    BoundedCharge.norm_eq_apply_univ_of_nonneg (BoundedCharge.pfaPart_nonneg_of_nonneg hμ₁'.1)
  have hsum : ‖μ₁.caPart‖ + ‖μ₁.pfaPart‖ = 1 := by
    rw [hca_norm, hpfa_norm]
    exact norm_parts_sum_eq_one_of_mem_Sba hμ₁
  refine ⟨h52.1.trans (h52.2.1.trans h52.2.2.1), ?_⟩
  rw [h52.2.2.2.1, h52.2.2.2.2, show ‖μ₁.caPart‖ = 1 - ‖μ₁.pfaPart‖ by linarith]
  ring

/-- Under non-degenerate combined `(H₂)` on an Ulam-nonmeasurable discrete space,
`‖(A^n μ₁).caPart‖ → 0` and `‖(A^n μ₁).pfaPart‖ → 1` as `n → ∞`, uniformly over `μ₁ ∈ S_{ba}`
with exponential rate `q₁ ∈ (0, 1)`. -/
theorem corollary_5_2_uniform_exponential_convergence_H2 (hX : IsUlamNonmeasurable X)
    {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ} (hcomb : IsNonDegenerateCombined P q₁ q₂)
    (hH2 : ConditionH2 P) :
    (∀ n : ℕ, ∀ μ₁ ∈ Sba X,
      |‖(markovSeq P μ₁ n).caPart‖ - 0| ≤ q₁ ^ n ∧
        |‖(markovSeq P μ₁ n).pfaPart‖ - 1| ≤ q₁ ^ n) ∧
      TendstoUniformlyOn (fun n (μ₁ : BoundedCharge X) ↦ ‖(markovSeq P μ₁ n).caPart‖)
        (fun _ ↦ (0 : ℝ)) atTop (Sba X) ∧
      TendstoUniformlyOn (fun n (μ₁ : BoundedCharge X) ↦ ‖(markovSeq P μ₁ n).pfaPart‖)
        (fun _ ↦ (1 : ℝ)) atTop (Sba X) ∧
      (∀ μ₁ ∈ Sba X,
        Tendsto (fun n ↦ ‖(markovSeq P μ₁ n).caPart‖) atTop (nhds 0) ∧
          Tendsto (fun n ↦ ‖(markovSeq P μ₁ n).pfaPart‖) atTop (nhds 1)) := by
  have hcomb' := (isNonDegenerateCombined_def P q₁ q₂).1 hcomb
  have hbound : ∀ n : ℕ, ∀ μ₁ ∈ Sba X,
      |‖(markovSeq P μ₁ n).caPart‖ - 0| ≤ q₁ ^ n ∧
        |‖(markovSeq P μ₁ n).pfaPart‖ - 1| ≤ q₁ ^ n := by
    intro n μ₁ hμ₁
    have hμ₁' := mem_Sba.1 hμ₁
    have h52 := theorem_5_2_norm_asymptotics_H2 hX hcomb hH2 hμ₁ n
    have hca_le1 : ‖μ₁.caPart‖ ≤ 1 := by
      rw [BoundedCharge.norm_eq_apply_univ_of_nonneg (BoundedCharge.caPart_nonneg_of_nonneg hμ₁'.1)]
      exact ((BoundedCharge.caPart_le_of_nonneg hμ₁'.1) Set.univ .of_discrete).trans_eq hμ₁'.2
    have hca_nonneg : 0 ≤ ‖μ₁.caPart‖ := norm_nonneg _
    have hqn_nonneg : 0 ≤ q₁ ^ n := pow_nonneg hcomb'.2.1.le n
    have hmul_le : q₁ ^ n * ‖μ₁.caPart‖ ≤ q₁ ^ n := by
      simpa using mul_le_mul_of_nonneg_left hca_le1 hqn_nonneg
    have hmul_nonneg : 0 ≤ q₁ ^ n * ‖μ₁.caPart‖ := mul_nonneg hqn_nonneg hca_nonneg
    refine ⟨?_, ?_⟩
    · rw [sub_zero, abs_of_nonneg (norm_nonneg _), h52.1, h52.2.1, h52.2.2.1]
      exact hmul_le
    · rw [h52.2.2.2.1, h52.2.2.2.2]
      have hsub : (1 - q₁ ^ n * ‖μ₁.caPart‖) - 1 = -(q₁ ^ n * ‖μ₁.caPart‖) := by ring
      rw [hsub, abs_neg, abs_of_nonneg hmul_nonneg]
      exact hmul_le
  have htend_q1 : Tendsto (fun n : ℕ ↦ q₁ ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hcomb'.2.1.le hcomb.q1_lt_one
  have hunif_ca :
      TendstoUniformlyOn (fun n (μ₁ : BoundedCharge X) ↦ ‖(markovSeq P μ₁ n).caPart‖)
        (fun _ ↦ (0 : ℝ)) atTop (Sba X) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend_q1 ε hε
    refine eventually_atTop.2 ⟨N, fun n hn μ₁ hμ₁ ↦ ?_⟩
    have hlt : q₁ ^ n < ε := (le_abs_self (q₁ ^ n)).trans_lt <| by
      rw [← sub_zero (q₁ ^ n), ← Real.dist_eq]
      exact hN n hn
    rw [Real.dist_eq, abs_sub_comm]
    exact (hbound n μ₁ hμ₁).1.trans_lt hlt
  have hunif_pfa :
      TendstoUniformlyOn (fun n (μ₁ : BoundedCharge X) ↦ ‖(markovSeq P μ₁ n).pfaPart‖)
        (fun _ ↦ (1 : ℝ)) atTop (Sba X) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend_q1 ε hε
    refine eventually_atTop.2 ⟨N, fun n hn μ₁ hμ₁ ↦ ?_⟩
    have hlt : q₁ ^ n < ε := (le_abs_self (q₁ ^ n)).trans_lt <| by
      rw [← sub_zero (q₁ ^ n), ← Real.dist_eq]
      exact hN n hn
    rw [Real.dist_eq, abs_sub_comm]
    exact (hbound n μ₁ hμ₁).2.trans_lt hlt
  refine ⟨hbound, hunif_ca, hunif_pfa, fun μ₁ hμ₁ ↦ ⟨?_, ?_⟩⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hbound n μ₁ hμ₁).1) htend_q1
  · refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hbound n μ₁ hμ₁).2) htend_q1

/-- Under non-degenerate combined `(H₂)` on a nonempty Ulam-nonmeasurable discrete space, all
invariant finitely additive charges of `P` are purely finitely additive: `Δ_{ba} = Δ_{pfa} ≠ ∅`
and `Δ_{ca} = ∅`. -/
theorem corollary_5_3_invariant_purely_pfa_H2 [Nonempty X] (hX : IsUlamNonmeasurable X)
    {P : FinitelyAdditiveSubMarkovKernel X} {q₁ q₂ : ℝ} (hcomb : IsNonDegenerateCombined P q₁ q₂)
    (hH2 : ConditionH2 P) :
    (DeltaBa P).Nonempty ∧ DeltaBa P = DeltaPfa P ∧ DeltaCa P = ∅ := by
  have hcomb' := (isNonDegenerateCombined_def P q₁ q₂).1 hcomb
  obtain ⟨hΔ, _⟩ := theorem_4_1_exists_invariant_prob_charge hcomb'.1.isMarkov
  have hba_eq : DeltaBa P = DeltaPfa P := by
    refine Set.ext fun μ ↦ ⟨fun hμ ↦ ?_, fun hμ ↦ DeltaPfa.subset_DeltaBa hμ⟩
    have hμ' := mem_DeltaBa.1 hμ
    have hμV := mem_Vba.1 hμ'.1
    have hμ_univ_pos : 0 < μ Set.univ := by
      have hnp : 0 < ‖μ‖ := norm_pos_iff.2 hμ'.2.1
      rwa [BoundedCharge.norm_eq_apply_univ_of_nonneg hμV.1] at hnp
    let ν : BoundedCharge X := (μ Set.univ)⁻¹ • μ
    have hνS : ν ∈ Sba X := mem_Sba.2
      ⟨smul_nonneg (inv_nonneg.2 hμ_univ_pos.le) hμV.1,
        by rw [smul_apply, smul_eq_mul, inv_mul_cancel₀ hμ_univ_pos.ne']⟩
    have hνinv : P.chargeOp ν = ν := by rw [map_smul, hμ'.2.2]
    have hseq1 : markovSeq P ν 1 = ν := by rw [markovSeq_succ, markovSeq_zero, hνinv]
    have h52 := theorem_5_2_norm_asymptotics_H2 hX hcomb hH2 hνS 1
    rw [hseq1, pow_one] at h52
    have hca_zero_univ : ν.caPart Set.univ = 0 := by
      have hmul : (1 - q₁) * ν.caPart Set.univ = 0 := by linarith [h52.2.1]
      have hne : 1 - q₁ ≠ 0 := by linarith [hcomb.q1_lt_one]
      exact (mul_eq_zero.1 hmul).resolve_left hne
    have hνca0 : ν.caPart = 0 := by
      rw [← norm_eq_zero,
        BoundedCharge.norm_eq_apply_univ_of_nonneg
          (BoundedCharge.caPart_nonneg_of_nonneg (mem_Sba.1 hνS).1),
        hca_zero_univ]
    have hμca0 : μ.caPart = 0 := by
      have hμeq : μ = μ Set.univ • ν := by
        rw [smul_smul, mul_inv_cancel₀ hμ_univ_pos.ne', one_smul]
      rw [hμeq, BoundedCharge.caPart_smul, hνca0, smul_zero]
    have hμpfa : μ.IsPurelyFinitelyAdditive := by
      rw [← BoundedCharge.caPart_add_pfaPart μ, hμca0, zero_add]
      exact BoundedCharge.isPurelyFinitelyAdditive_pfaPart μ
    exact mem_DeltaPfa.2 ⟨mem_Vpfa.2 ⟨hμV.1, hμpfa, hμV.2⟩, hμ'.2⟩
  exact ⟨hΔ, hba_eq, theorem_4_3_combined_no_ca_invariant hX hcomb⟩

end TheoremsAndCorollaries

section ExampleWitnessesH1H2

attribute [local instance] discreteIccMeasurableSpace

/-- `example41Kernel` satisfies condition `(H₁)` unconditionally on `([0, 1], Σ_d)`. -/
theorem example41Kernel_satisfies_H1 : ConditionH1 example41Kernel := by
  intro μ hμ
  have hSpfa := mem_Spfa.1 etaNearZero_mem_Spfa
  have hsplit (x : Set.Icc (0 : ℝ) 1) :
      example41Kernel.caPart x = (1 / 2 : ℝ) • BoundedCharge.dirac zeroIcc := by
    rw [FinitelyAdditiveSubMarkovKernel.caPart_apply]
    have hsum : (1 / 2 : ℝ) • BoundedCharge.dirac zeroIcc +
        (1 / 2 : ℝ) • etaNearZero = example41Kernel x := (example41Kernel_apply x).symm
    exact (BoundedCharge.eq_caPart_and_pfaPart hsum
      (BoundedCharge.isCountablyAdditive_dirac _).smul hSpfa.2.1.smul).1.symm
  have hca_eq : example41Kernel.caPart.chargeOp μ =
      ((1 / 2 : ℝ) * μ Set.univ) • BoundedCharge.dirac zeroIcc := by
    refine BoundedCharge.ext fun s hs ↦ ?_
    rw [example41Kernel.caPart.chargeOp_apply μ hs, smul_apply, smul_eq_mul]
    have hfn : example41Kernel.caPart.toBoundedBorelMap s hs =
        BoundedBorelMap.const ((1 / 2 : ℝ) * BoundedCharge.dirac zeroIcc s) := by
      ext x
      rw [FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply, BoundedBorelMap.const_apply,
        hsplit x, smul_apply, smul_eq_mul]
    rw [hfn, BoundedCharge.integral_const]
    ring
  have hμ' := mem_Vpfa.1 hμ
  rw [hca_eq]
  refine mem_Vca.2 ⟨smul_nonneg (mul_nonneg (by norm_num) (BoundedCharge.nonneg_apply hμ'.1 _))
    (BoundedCharge.dirac_nonneg _),
    (BoundedCharge.isCountablyAdditive_dirac _).smul, ?_⟩
  rw [smul_apply, smul_eq_mul,
    BoundedCharge.dirac_apply_of_mem _ MeasurableSet.univ (Set.mem_univ _), mul_one]
  linarith [hμ'.2.2]

/-- `example42Kernel` satisfies condition `(H₂)` unconditionally on `([0, 1], Σ_d)`. -/
theorem example42Kernel_satisfies_H2 : ConditionH2 example42Kernel := by
  intro μ hμ
  have hμ' := mem_Vpfa.1 hμ
  have hSpfa := mem_Spfa.1 etaNearZero_mem_Spfa
  have hsplit (x : Set.Icc (0 : ℝ) 1) :
      example42Kernel.caPart x = (1 / 2 : ℝ) • BoundedCharge.dirac x := by
    rw [FinitelyAdditiveSubMarkovKernel.caPart_apply]
    have hsum : (1 / 2 : ℝ) • BoundedCharge.dirac x +
        (1 / 2 : ℝ) • etaNearZero = example42Kernel x := (example42Kernel_apply x).symm
    exact (BoundedCharge.eq_caPart_and_pfaPart hsum
      (BoundedCharge.isCountablyAdditive_dirac x).smul hSpfa.2.1.smul).1.symm
  have hca_eq : example42Kernel.caPart.chargeOp μ = (1 / 2 : ℝ) • μ := by
    refine BoundedCharge.ext fun s hs ↦ ?_
    rw [example42Kernel.caPart.chargeOp_apply μ hs, smul_apply, smul_eq_mul]
    have hfn : example42Kernel.caPart.toBoundedBorelMap s hs =
        (1 / 2 : ℝ) • BoundedBorelMap.indicator s hs := by
      ext x
      rw [FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply, hsplit x, smul_apply,
        smul_eq_mul, BoundedBorelMap.smul_apply, smul_eq_mul, BoundedBorelMap.indicator_apply,
        BoundedCharge.dirac_apply x hs]
    rw [hfn, BoundedCharge.integral_smul, BoundedCharge.integral_indicator]
  rw [hca_eq]
  refine mem_Vpfa.2 ⟨smul_nonneg (by norm_num) hμ'.1, hμ'.2.1.smul, ?_⟩
  rw [smul_apply, smul_eq_mul]
  linarith [hμ'.2.2]

/-- Joint non-vacuity witness on `(ℕ, ⊤)` under standard Lean axioms:
`P x = (1/2) δ₀ + (1/2) η_ℕ` satisfies `IsUlamNonmeasurable ℕ`, `IsNonDegenerateCombined P (1/2)
(1/2)`, and `ConditionH1 P`. -/
theorem nat_joint_witness_H1 :
    ∃ P : FinitelyAdditiveSubMarkovKernel ℕ,
      IsUlamNonmeasurable ℕ ∧ IsNonDegenerateCombined P (1 / 2) (1 / 2) ∧ ConditionH1 P := by
  let η : BoundedCharge ℕ := BoundedCharge.ofUltrafilter (Filter.hyperfilter ℕ)
  have hηpfa : η.IsPurelyFinitelyAdditive :=
    BoundedCharge.isPurelyFinitelyAdditive_ofUltrafilter_hyperfilter_nat
  let P : FinitelyAdditiveSubMarkovKernel ℕ :=
    { toFun := fun _ ↦ (1 / 2 : ℝ) • BoundedCharge.dirac 0 + (1 / 2 : ℝ) • η
      nonneg' := fun _ ↦ add_nonneg (smul_nonneg (by norm_num) (BoundedCharge.dirac_nonneg 0))
        (smul_nonneg (by norm_num) (BoundedCharge.ofUltrafilter_nonneg _))
      apply_univ_le_one' := fun _ ↦ by
        rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          BoundedCharge.dirac_apply_of_mem 0 MeasurableSet.univ (Set.mem_univ 0),
          BoundedCharge.ofUltrafilter_univ]
        norm_num
      measurable_apply' := fun _ _ ↦ Measurable.of_discrete }
  have hsplit (x : ℕ) :
      P.caPart x = (1 / 2 : ℝ) • BoundedCharge.dirac 0 ∧ P.pfaPart x = (1 / 2 : ℝ) • η := by
    rw [FinitelyAdditiveSubMarkovKernel.caPart_apply, FinitelyAdditiveSubMarkovKernel.pfaPart_apply]
    have hsum : (1 / 2 : ℝ) • BoundedCharge.dirac (0 : ℕ) + (1 / 2 : ℝ) • η = P x := rfl
    have heq := BoundedCharge.eq_caPart_and_pfaPart hsum
      (BoundedCharge.isCountablyAdditive_dirac 0).smul hηpfa.smul
    exact ⟨heq.1.symm, heq.2.symm⟩
  refine ⟨P, isUlamNonmeasurable_nat,
    (isNonDegenerateCombined_def P (1 / 2) (1 / 2)).2
      ⟨(isCombined_def P (1 / 2) (1 / 2)).2
        ⟨by norm_num, by norm_num, by norm_num, fun x ↦ ?_, fun x ↦ ?_⟩,
        by norm_num, by norm_num⟩,
    fun μ hμ ↦ ?_⟩
  · rw [(hsplit x).1, smul_apply, smul_eq_mul,
      BoundedCharge.dirac_apply_of_mem 0 MeasurableSet.univ (Set.mem_univ 0), mul_one]
  · rw [(hsplit x).2, smul_apply, smul_eq_mul, BoundedCharge.ofUltrafilter_univ, mul_one]
  · have hμ' := mem_Vpfa.1 hμ
    have hca_eq : P.caPart.chargeOp μ =
        ((1 / 2 : ℝ) * μ Set.univ) • BoundedCharge.dirac 0 := by
      refine BoundedCharge.ext fun s hs ↦ ?_
      rw [P.caPart.chargeOp_apply μ hs, smul_apply, smul_eq_mul]
      have hfn : P.caPart.toBoundedBorelMap s hs =
          BoundedBorelMap.const ((1 / 2 : ℝ) * BoundedCharge.dirac (0 : ℕ) s) := by
        ext x
        rw [FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply, BoundedBorelMap.const_apply,
          (hsplit x).1, smul_apply, smul_eq_mul]
      rw [hfn, BoundedCharge.integral_const]
      ring
    rw [hca_eq]
    refine mem_Vca.2 ⟨smul_nonneg (mul_nonneg (by norm_num) (BoundedCharge.nonneg_apply hμ'.1 _))
      (BoundedCharge.dirac_nonneg 0), (BoundedCharge.isCountablyAdditive_dirac 0).smul, ?_⟩
    rw [smul_apply, smul_eq_mul,
      BoundedCharge.dirac_apply_of_mem 0 MeasurableSet.univ (Set.mem_univ 0), mul_one]
    linarith [hμ'.2.2]

/-- Joint non-vacuity witness on `(ℕ, ⊤)` under standard Lean axioms:
`P x = (1/2) δ_x + (1/2) η_ℕ` satisfies `IsUlamNonmeasurable ℕ`, `IsNonDegenerateCombined P (1/2)
(1/2)`, and `ConditionH2 P`. -/
theorem nat_joint_witness_H2 :
    ∃ P : FinitelyAdditiveSubMarkovKernel ℕ,
      IsUlamNonmeasurable ℕ ∧ IsNonDegenerateCombined P (1 / 2) (1 / 2) ∧ ConditionH2 P := by
  let η : BoundedCharge ℕ := BoundedCharge.ofUltrafilter (Filter.hyperfilter ℕ)
  have hηpfa : η.IsPurelyFinitelyAdditive :=
    BoundedCharge.isPurelyFinitelyAdditive_ofUltrafilter_hyperfilter_nat
  let P : FinitelyAdditiveSubMarkovKernel ℕ :=
    { toFun := fun x ↦ (1 / 2 : ℝ) • BoundedCharge.dirac x + (1 / 2 : ℝ) • η
      nonneg' := fun x ↦ add_nonneg (smul_nonneg (by norm_num) (BoundedCharge.dirac_nonneg x))
        (smul_nonneg (by norm_num) (BoundedCharge.ofUltrafilter_nonneg _))
      apply_univ_le_one' := fun x ↦ by
        rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          BoundedCharge.dirac_apply_of_mem x MeasurableSet.univ (Set.mem_univ x),
          BoundedCharge.ofUltrafilter_univ]
        norm_num
      measurable_apply' := fun _ _ ↦ Measurable.of_discrete }
  have hsplit (x : ℕ) :
      P.caPart x = (1 / 2 : ℝ) • BoundedCharge.dirac x ∧ P.pfaPart x = (1 / 2 : ℝ) • η := by
    rw [FinitelyAdditiveSubMarkovKernel.caPart_apply, FinitelyAdditiveSubMarkovKernel.pfaPart_apply]
    have hsum : (1 / 2 : ℝ) • BoundedCharge.dirac x + (1 / 2 : ℝ) • η = P x := rfl
    have heq := BoundedCharge.eq_caPart_and_pfaPart hsum
      (BoundedCharge.isCountablyAdditive_dirac x).smul hηpfa.smul
    exact ⟨heq.1.symm, heq.2.symm⟩
  refine ⟨P, isUlamNonmeasurable_nat,
    (isNonDegenerateCombined_def P (1 / 2) (1 / 2)).2
      ⟨(isCombined_def P (1 / 2) (1 / 2)).2
        ⟨by norm_num, by norm_num, by norm_num, fun x ↦ ?_, fun x ↦ ?_⟩,
        by norm_num, by norm_num⟩,
    fun μ hμ ↦ ?_⟩
  · rw [(hsplit x).1, smul_apply, smul_eq_mul,
      BoundedCharge.dirac_apply_of_mem x MeasurableSet.univ (Set.mem_univ x), mul_one]
  · rw [(hsplit x).2, smul_apply, smul_eq_mul, BoundedCharge.ofUltrafilter_univ, mul_one]
  · have hμ' := mem_Vpfa.1 hμ
    have hca_eq : P.caPart.chargeOp μ = (1 / 2 : ℝ) • μ := by
      refine BoundedCharge.ext fun s hs ↦ ?_
      rw [P.caPart.chargeOp_apply μ hs, smul_apply, smul_eq_mul]
      have hfn : P.caPart.toBoundedBorelMap s hs =
          (1 / 2 : ℝ) • BoundedBorelMap.indicator s hs := by
        ext x
        rw [FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply, (hsplit x).1, smul_apply,
          smul_eq_mul, BoundedBorelMap.smul_apply, smul_eq_mul, BoundedBorelMap.indicator_apply,
          BoundedCharge.dirac_apply x hs]
      rw [hfn, BoundedCharge.integral_smul, BoundedCharge.integral_indicator]
    rw [hca_eq]
    refine mem_Vpfa.2 ⟨smul_nonneg (by norm_num) hμ'.1, hμ'.2.1.smul, ?_⟩
    rw [smul_apply, smul_eq_mul]
    linarith [hμ'.2.2]

end ExampleWitnessesH1H2

end Papers.arxiv_2105_10418

end
