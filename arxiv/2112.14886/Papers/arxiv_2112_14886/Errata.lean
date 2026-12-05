module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Taekyun Kim, Dae San Kim, Hyunseok Lee, and Seong-Ho Park, "Dimorphic properties of Bernoulli
random variable", arXiv:2112.14886 (v1), https://arxiv.org/abs/2112.14886. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2112_14886.FourierIdentities

/-!
# Source Discrepancy Witnesses and Sharp Repairs (`arXiv:2112.14886v1`)

This module records compiling counterexamples on genuine canonical probability spaces and sharp
repaired theorems for the two statement discrepancies in Taekyun Kim, Dae San Kim, Hyunseok Lee,
and Seong-Ho Park, *Dimorphic properties of Bernoulli random variable* (`arXiv:2112.14886v1`,
`main.tex`).

All paper-specific definitions and theorems live in `namespace Papers.arxiv_2112_14886`.

## Main declarations

- `Papers.arxiv_2112_14886.erratum1_eq7_counterexample`: counterexample to the finite upper
  summation bound $i \le n$ in Section 1 `\eqref{7}` (line 112), constructed on the paper's own
  Bernoulli sum $Y_2$ supported on $\{1, 2\} \subseteq \{1, 2, \dots\}$.
- `Papers.arxiv_2112_14886.eq7_repaired_tsum`: sharp repaired moment formula
  $E[X^n] = \sum_{j=0}^{\infty} (j + 1)^n P(X = j + 1)$ over all positive integer values.
- `Papers.arxiv_2112_14886.erratum2_thm4_missing_expectation_counterexample`: pointwise
  counterexample to `\eqref{28}` (lines 274–275), Theorem 4 (line 281), and the Conclusion
  display (line 294) when the expectation operator $E$ is omitted inside the $\theta$-integral,
  using $n = 1, l = 1, \alpha = 1, \lambda = 1/2$ on `canonicalJointMeasure 1 (1 / 2) 1`.
- `Papers.arxiv_2112_14886.erratum2_eq28_and_thm4_repaired`: sharp repaired forms restoring the
  expectation $E[\exp(i\theta(Z_{n,\lambda}(\alpha) - l))]$.

## Source correspondence

- Section 1 `\eqref{7}` (`main.tex:112`):
  `erratum1_eq7_counterexample`, `eq7_repaired_tsum`.
- Section 3 `\eqref{28}`, Theorem 4, and Section 4 (`main.tex:274-275, 281, 294`):
  `erratum2_thm4_missing_expectation_counterexample`, `erratum2_eq28_and_thm4_repaired`.

## Formalization Notes

Documents both source discrepancies with explicit counterexamples and repaired formulations; see
`README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval ProbabilityTheory

namespace Papers.arxiv_2112_14886

/-! ### Erratum 1: Upper summation limit in `\eqref{7}` -/

/-- Counterexample to Section 1 `\eqref{7}` of `arXiv:2112.14886v1` (`main.tex:112`): on the
canonical probability space `canonicalJointMeasure 1 (1 / 2) 2`, the paper's random variable
$Y_2 = X_1 + X_2$ is supported almost surely on $\{1, 2, \dots\}$ with total mass $1$, yet at
exponent $m = 1$, $E[Y_2^1] = 3/2 \neq 1/2 = \sum_{i=1}^{1} i^1 P(Y_2 = i)$. -/
theorem erratum1_eq7_counterexample :
    let P := canonicalJointMeasure (1 : ℝ) (1 / 2) 2
    let Y₂ := bernoulliPartialSum (canonicalHarmonicVar 2) 2
    IsProbabilityMeasure P ∧
      (∀ᵐ ω ∂P, 1 ≤ Y₂ ω) ∧
      (∑' j : ℕ, P.real (Y₂ ⁻¹' {j + 1}) = 1) ∧
      (∫ ω, (Y₂ ω : ℝ) ^ 1 ∂P = 3 / 2) ∧
      (∑ i ∈ Finset.Icc (1 : ℕ) 1, (i : ℝ) ^ 1 * P.real (Y₂ ⁻¹' {i}) = 1 / 2) ∧
      (∫ ω, (Y₂ ω : ℝ) ^ 1 ∂P ≠
        ∑ i ∈ Finset.Icc (1 : ℕ) 1, (i : ℝ) ^ 1 * P.real (Y₂ ⁻¹' {i})) := by
  dsimp only
  let P := canonicalJointMeasure (1 : ℝ) (1 / 2) 2
  let Y₂ := bernoulliPartialSum (canonicalHarmonicVar 2) 2
  let p : Finset.Icc 1 2 → unitInterval := fun j ↦ harmonicSuccessProb j.1
  have hIX := iIndepFun_canonicalHarmonicVar (1 : ℝ) (1 / 2) 2
  have hX : ∀ j ∈ Finset.Icc 1 2,
      HasLaw (canonicalHarmonicVar 2 j) Ber((1 : ℕ), 0, harmonicSuccessProb j) P :=
    fun _ hj ↦ hasLaw_canonicalHarmonicVar 1 (1 / 2) 2 hj
  have hlaw : HasLaw Y₂ (TauCeti.Probability.poissonBinomialMeasure p) P :=
    hasLaw_harmonicSum hIX hX
  have hmass : ∀ k : ℕ, P.real (Y₂ ⁻¹' {k}) =
      ∑ s ∈ Finset.univ.powersetCard k,
        (TauCeti.Probability.poissonBinomialWeight p s : ℝ) := fun k ↦ by
    rw [measureReal_def,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton k),
      hlaw.map_eq, ← measureReal_def, TauCeti.Probability.poissonBinomialMeasure_real_singleton]
  have hp1 : p ⟨1, by simp⟩ = 1 := Subtype.ext (by simp [p])
  have hp2 : (p ⟨2, by simp⟩ : ℝ) = 1 / 2 := by simp [p]
  have hp2s : ((σ (p ⟨2, by simp⟩) : unitInterval) : ℝ) = 1 / 2 := by
    simp only [unitInterval.coe_symm_eq, hp2]; norm_num
  have hzero0 : P (Y₂ ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
      hlaw.map_eq]
    by_contra hne
    have hcond := (TauCeti.Probability.poissonBinomialMeasure_singleton_ne_zero_iff p 0).mp hne
    have hmem : (⟨1, by simp⟩ : Finset.Icc 1 2) ∈ Finset.univ.filter fun i ↦ p i = 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩
    have hpos : 0 < (Finset.univ.filter fun i ↦ p i = 1).card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  have hae1 : ∀ᵐ ω ∂P, 1 ≤ Y₂ ω := by
    refine (ae_iff.mpr ?_).mono fun ω hω ↦ Nat.one_le_iff_ne_zero.mpr hω
    simpa [Set.preimage, Set.mem_singleton_iff] using hzero0
  have hzero_ge3 : ∀ k : ℕ, 3 ≤ k → P.real (Y₂ ⁻¹' {k}) = 0 := fun k hk ↦ by
    rw [measureReal_def,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton k),
      hlaw.map_eq]
    have hcard : Fintype.card (↥(Finset.Icc 1 2)) = 2 := by simp
    rw [TauCeti.Probability.poissonBinomialMeasure_singleton_eq_zero p (by omega),
      ENNReal.toReal_zero]
  have h1 : P.real (Y₂ ⁻¹' {1}) = 1 / 2 := by
    rw [hmass 1]
    have hsub1 : ({⟨1, by simp⟩} : Finset (Finset.Icc 1 2)) ∈ Finset.univ.powersetCard 1 := by
      simp
    have hsub2 : ({⟨2, by simp⟩} : Finset (Finset.Icc 1 2)) ∈ Finset.univ.powersetCard 1 := by
      simp
    have hw :
        (∑ s ∈ Finset.univ.powersetCard 1,
          (TauCeti.Probability.poissonBinomialWeight p s : ℝ)) =
        (TauCeti.Probability.poissonBinomialWeight p {⟨1, by simp⟩} : ℝ) +
          (TauCeti.Probability.poissonBinomialWeight p {⟨2, by simp⟩} : ℝ) := by
      have hcard1 : (Finset.univ.powersetCard 1 : Finset (Finset (Finset.Icc 1 2))).card = 2 := by
        simp
      have hdisj :
          ({⟨1, by simp⟩} : Finset (Finset.Icc 1 2)) ≠ {⟨2, by simp⟩} := by
        intro heq
        have h1mem : (⟨1, by simp⟩ : Finset.Icc 1 2) ∈ ({⟨2, by simp⟩} : Finset (Finset.Icc 1 2)) :=
          heq ▸ Finset.mem_singleton_self _
        simp at h1mem
      have hpair :
          Finset.univ.powersetCard 1 =
            ({{⟨1, by simp⟩}, {⟨2, by simp⟩}} : Finset (Finset (Finset.Icc 1 2))) := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro s hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl <;> assumption
        · rw [hcard1, Finset.card_pair hdisj]
      rw [hpair, Finset.sum_pair hdisj]
    rw [hw]
    have hcompl1 :
        ({⟨1, by simp⟩}ᶜ : Finset (Finset.Icc 1 2)) = {⟨2, by simp⟩} := by
      ext x
      rcases x with ⟨x, hx⟩
      simp only [Finset.mem_compl, Finset.mem_singleton, Subtype.mk.injEq]
      simp only [Finset.mem_Icc] at hx
      omega
    have hcompl2 :
        ({⟨2, by simp⟩}ᶜ : Finset (Finset.Icc 1 2)) = {⟨1, by simp⟩} := by
      ext x
      rcases x with ⟨x, hx⟩
      simp only [Finset.mem_compl, Finset.mem_singleton, Subtype.mk.injEq]
      simp only [Finset.mem_Icc] at hx
      omega
    simp only [TauCeti.Probability.poissonBinomialWeight_def, NNReal.coe_mul,
      unitInterval.coe_toNNReal, Finset.prod_singleton, hcompl1, hcompl2, hp1, hp2s]
    have hsig1 : ((σ (1 : unitInterval) : unitInterval) : ℝ) = 0 := by simp
    have h1r : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [hsig1, h1r]
    ring
  have h2 : P.real (Y₂ ⁻¹' {2}) = 1 / 2 := by
    rw [hmass 2]
    have huniv :
        (Finset.univ.powersetCard 2 : Finset (Finset (Finset.Icc 1 2))) = {Finset.univ} := by
      have hcard : Fintype.card (↥(Finset.Icc 1 2)) = 2 := by simp
      rw [← hcard]
      exact Finset.powersetCard_self Finset.univ
    rw [huniv, Finset.sum_singleton]
    have hcompl : (Finset.univᶜ : Finset (Finset.Icc 1 2)) = ∅ := Finset.compl_univ
    simp only [TauCeti.Probability.poissonBinomialWeight_def, NNReal.coe_prod,
      unitInterval.coe_toNNReal, hcompl, Finset.prod_empty, mul_one]
    have hprod_eq :
        ∏ i : Finset.Icc 1 2, (p i : ℝ) =
          (p ⟨1, by simp⟩ : ℝ) * (p ⟨2, by simp⟩ : ℝ) := by
      have hpair :
          (Finset.univ : Finset (Finset.Icc 1 2)) = {⟨1, by simp⟩, ⟨2, by simp⟩} := by
        ext x
        rcases x with ⟨x, hx⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        simp only [Finset.mem_Icc] at hx
        omega
      have hne : (⟨1, by simp⟩ : Finset.Icc 1 2) ≠ ⟨2, by simp⟩ := by simp
      rw [hpair, Finset.prod_pair hne]
    have h1r : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [hprod_eq, hp1, h1r, hp2]
    ring
  have htsum1 : ∑' j : ℕ, P.real (Y₂ ⁻¹' {j + 1}) = 1 := by
    have hsupp : ∀ j : ℕ, j ∉ Finset.range 2 → P.real (Y₂ ⁻¹' {j + 1}) = 0 := by
      intro j hj
      rw [Finset.mem_range, not_lt] at hj
      exact hzero_ge3 (j + 1) (by omega)
    rw [tsum_eq_sum hsupp, Finset.sum_range_succ, Finset.sum_range_one, h1, h2]
    norm_num
  have hint_exp : ∫ ω, (Y₂ ω : ℝ) ^ 1 ∂P = 3 / 2 := by
    simpa only [pow_one] using exists_canonical_dimorphic_witness.2.1
  have htrunc : ∑ i ∈ Finset.Icc (1 : ℕ) 1, (i : ℝ) ^ 1 * P.real (Y₂ ⁻¹' {i}) = 1 / 2 := by
    rw [Finset.Icc_self, Finset.sum_singleton, h1]
    norm_num
  refine ⟨inferInstance, hae1, htsum1, hint_exp, htrunc, ?_⟩
  rw [hint_exp, htrunc]
  norm_num

/-- Sharp repaired form of `\eqref{7}`: for any measure `P` (in particular, a probability measure)
and measurable random variable $X : \Omega \to \mathbb{N}$ supported almost surely on
$\{1, 2, \dots\}$ with finite $n$-th moment,
$E[X^n] = \sum_{j=0}^{\infty} (j + 1)^n P(X = j + 1)$. -/
theorem eq7_repaired_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ}
    (hmeas : AEMeasurable X P) (hne : ∀ᵐ ω ∂P, 1 ≤ X ω) (n : ℕ)
    (hint : Integrable (fun ω ↦ (X ω : ℝ) ^ n) P) :
    ∫ ω, (X ω : ℝ) ^ n ∂P = ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ n * P.real (X ⁻¹' {j + 1}) := by
  let μ := P.map X
  have hmap_int : Integrable (fun k : ℕ ↦ (k : ℝ) ^ n) μ :=
    (integrable_map_measure
      (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ) ^ n)).aestronglyMeasurable
      hmeas).mpr hint
  have hint_eq : ∫ ω, (X ω : ℝ) ^ n ∂P = ∫ k : ℕ, (k : ℝ) ^ n ∂μ :=
    (integral_map hmeas
      (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ) ^ n)).aestronglyMeasurable).symm
  rw [hint_eq]
  have hdirac :
      Integrable (fun k : ℕ ↦ (k : ℝ) ^ n) (Measure.sum fun k : ℕ ↦ μ {k} • Measure.dirac k) := by
    rwa [Measure.sum_smul_dirac μ]
  have hhas := hasSum_integral_measure hdirac
  rw [Measure.sum_smul_dirac μ] at hhas
  have hsum :
      HasSum (fun k : ℕ ↦ (k : ℝ) ^ n * P.real (X ⁻¹' {k})) (∫ k : ℕ, (k : ℝ) ^ n ∂μ) := by
    refine hhas.congr_fun fun k ↦ ?_
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, ← measureReal_def,
      show μ.real {k} = P.real (X ⁻¹' {k}) from by
        simp only [μ, measureReal_def,
          Measure.map_apply_of_aemeasurable hmeas (measurableSet_singleton k)],
      mul_comm]
  have hzero0 : P.real (X ⁻¹' {0}) = 0 := by
    rw [measureReal_def]
    have hp0 : P (X ⁻¹' {0}) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hne)
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
      simp [hω]
    rw [hp0, ENNReal.toReal_zero]
  have htsum_full := hsum.tsum_eq.symm
  rw [htsum_full, hsum.summable.tsum_eq_zero_add, hzero0, mul_zero, zero_add]

/-! ### Erratum 2: Missing expectation operator in `\eqref{28}` and Theorem 4 -/

/-- Counterexample to `\eqref{28}` (`main.tex:274-275`), Theorem 4 (`main.tex:281`), and the
Conclusion (`main.tex:294`) of `arXiv:2112.14886v1` when the expectation operator $E$ is omitted
inside the $\theta$-integral: at $n = 1, l = 1, \alpha = 1, \lambda = 1/2$, all theorem
hypotheses hold on `canonicalJointMeasure 1 (1 / 2) 1`, the right-hand side evaluates to $2/3$,
and yet for **every** sample point $\omega$, the un-averaged contour integral takes values in
$\{0, 1\}$ and therefore never equals $2/3$. -/
theorem erratum2_thm4_missing_expectation_counterexample :
    let P := canonicalJointMeasure (1 : ℝ) (1 / 2) 1
    let Z₁ := bernoulliPartialSum (canonicalDeformedVar 1) 1
    IsProbabilityMeasure P ∧
      ((1 : ℕ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1) ∧
      ((((-1 : ℝ) ^ (1 - 1) * ((1 : ℝ) ^ (1 + 1) / (1 / 2 : ℝ) ^ (1 + 1)) *
          (Real.Gamma ((1 : ℝ) / (1 / 2)) / Real.Gamma ((1 : ℝ) + (1 : ℝ) / (1 / 2) + 1)) *
            ∑ m ∈ Finset.Icc 1 1,
              degenerateStirlingSecond (1 / 2 : ℝ) 2 (m + 1) *
                (Nat.signedStirlingFirst (m + 1) 2 : ℝ) : ℝ) : ℂ) = (2 / 3 : ℂ)) ∧
      (∀ ω, ((1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (θ : ℂ) * ((Z₁ ω : ℤ) - (1 : ℤ)))) =
        if Z₁ ω = 1 then (1 : ℂ) else 0) ∧
      (∀ ω, ((1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (θ : ℂ) * ((Z₁ ω : ℤ) - (1 : ℤ)))) ≠ (2 / 3 : ℂ)) ∧
      P.real {ω | Z₁ ω = 1} = 2 / 3 := by
  dsimp only
  let P := canonicalJointMeasure (1 : ℝ) (1 / 2) 1
  let Z₁ := bernoulliPartialSum (canonicalDeformedVar 1) 1
  have hIZ := iIndepFun_canonicalDeformedVar (1 : ℝ) (1 / 2) 1
  have hZ : ∀ j ∈ Finset.Icc 1 1,
      HasLaw (canonicalDeformedVar 1 j) Ber((1 : ℕ), 0, deformedSuccessProb 1 (1 / 2) j) P :=
    fun _ hj ↦ hasLaw_canonicalDeformedVar 1 (1 / 2) 1 hj
  have hrhs :
      ((((-1 : ℝ) ^ (1 - 1) * ((1 : ℝ) ^ (1 + 1) / (1 / 2 : ℝ) ^ (1 + 1)) *
          (Real.Gamma ((1 : ℝ) / (1 / 2)) / Real.Gamma ((1 : ℝ) + (1 : ℝ) / (1 / 2) + 1)) *
            ∑ m ∈ Finset.Icc 1 1,
              degenerateStirlingSecond (1 / 2 : ℝ) 2 (m + 1) *
                (Nat.signedStirlingFirst (m + 1) 2 : ℝ) : ℝ) : ℂ) = (2 / 3 : ℂ)) := by
    have hgam1 : Real.Gamma ((1 : ℝ) / (1 / 2)) = 1 := by norm_num
    have hgam2 : Real.Gamma ((1 : ℝ) + (1 : ℝ) / (1 / 2) + 1) = 6 := by
      rw [show (1 : ℝ) + (1 : ℝ) / (1 / 2) + 1 = ((3 : ℕ) : ℝ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial 3]
      norm_num [Nat.factorial]
    rw [Finset.Icc_self, Finset.sum_singleton, degenerateStirlingSecond_self,
      Nat.signedStirlingFirst_self, hgam1, hgam2]
    norm_num
  have hpt : ∀ ω, ((1 / (2 * Real.pi : ℂ)) *
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (θ : ℂ) * ((Z₁ ω : ℤ) - (1 : ℤ)))) =
      if Z₁ ω = 1 then (1 : ℂ) else 0 := by
    intro ω
    have heq := integral_exp_I_mul_int_eq ((Z₁ ω : ℤ) - 1)
    have hcongr :
        (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ) * ((Z₁ ω : ℤ) - (1 : ℤ)))) =
          fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ) * (((Z₁ ω : ℤ) - 1 : ℤ) : ℂ)) := by
      funext θ
      simp
    simp_rw [hcongr]
    rw [heq]
    by_cases h1 : Z₁ ω = 1
    · simp [h1]
    · have hne : (Z₁ ω : ℤ) - 1 ≠ 0 := by omega
      simp [h1, hne]
  have hneq : ∀ ω, ((1 / (2 * Real.pi : ℂ)) *
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (θ : ℂ) * ((Z₁ ω : ℤ) - (1 : ℤ)))) ≠ (2 / 3 : ℂ) := by
    intro ω
    rw [hpt ω]
    split_ifs <;> norm_num
  have hprob : P.real {ω | Z₁ ω = 1} = 2 / 3 := by
    have h4 := theorem4_fourier_integral_eq_gamma_ratio_mul_stirling_sum (n := 1) (l := 1)
      (by omega) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2) hIZ hZ
    have hp := fourier_integral_eq_prob 1 1 hIZ hZ
    simp only [Int.cast_natCast, Nat.cast_one, Int.cast_one] at h4 hp
    have hrhs' := hrhs
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num] at hrhs'
    have hceq : (P.real {ω | Z₁ ω = 1} : ℂ) = ((2 / 3 : ℝ) : ℂ) := by
      rw [← hp, h4]
      simpa using hrhs'
    exact_mod_cast hceq
  exact ⟨inferInstance, ⟨le_rfl, zero_lt_one, by norm_num, by norm_num⟩, hrhs, hpt, hneq, hprob⟩

/-- Sharp repaired form of `\eqref{28}` and Theorem 4 with the intended expectation $E[\cdot]$
restored inside the $\theta$-integral. -/
theorem erratum2_eq28_and_thm4_repaired {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zc : ℕ → Ω → ℕ} {n l : ℕ} (hl : l ≤ n) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hindepZ : iIndepFun (fun j : Finset.Icc 1 n ↦ Zc j.1) P)
    (hZ : ∀ j ∈ Finset.Icc 1 n, HasLaw (Zc j) Ber((1 : ℕ), 0, deformedSuccessProb α lam j) P) :
    ((∑ m ∈ Finset.Icc l n,
        degenerateStirlingSecond lam (n + 1) (m + 1) *
          (Nat.signedStirlingFirst (m + 1) (l + 1) : ℝ) : ℝ) : ℂ) =
      (((-1 : ℝ) ^ (n - l) * lam ^ (n + 1) *
          (Real.Gamma ((n : ℝ) + α / lam + 1) / (α ^ (l + 1) * Real.Gamma (α / lam))) : ℝ) : ℂ) *
        ((1 / (2 * Real.pi : ℂ)) *
          ∫ θ in (-Real.pi)..Real.pi,
            ∫ ω, Complex.exp (Complex.I * (θ : ℂ) *
              ((bernoulliPartialSum Zc n ω : ℤ) - (l : ℤ))) ∂P) ∧
      ((1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∫ ω, Complex.exp (Complex.I * (θ : ℂ) *
            ((bernoulliPartialSum Zc n ω : ℤ) - (l : ℤ))) ∂P) =
      (((-1 : ℝ) ^ (n - l) * (α ^ (l + 1) / lam ^ (n + 1)) *
          (Real.Gamma (α / lam) / Real.Gamma ((n : ℝ) + α / lam + 1)) *
            ∑ m ∈ Finset.Icc l n,
              degenerateStirlingSecond lam (n + 1) (m + 1) *
                (Nat.signedStirlingFirst (m + 1) (l + 1) : ℝ) : ℝ) : ℂ) :=
  ⟨stirling_sum_eq_gamma_ratio_mul_fourier hl hα hlam hindepZ hZ,
    theorem4_fourier_integral_eq_gamma_ratio_mul_stirling_sum hl hα hlam hindepZ hZ⟩

end Papers.arxiv_2112_14886
