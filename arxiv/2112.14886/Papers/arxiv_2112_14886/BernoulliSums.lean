module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Taekyun Kim, Dae San Kim, Hyunseok Lee, and Seong-Ho Park, "Dimorphic properties of Bernoulli
random variable", arXiv:2112.14886 (v1), https://arxiv.org/abs/2112.14886. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import TauCeti.Probability.Distributions.PoissonBinomial.Moments

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Independent Bernoulli Sums and Dimorphic Generating Identities (`arXiv:2112.14886` §§1–2)

This module formalizes the two families of mutually independent Bernoulli random variables and
their partial sums studied in Sections 1 and 2 of Taekyun Kim, Dae San Kim, Hyunseok Lee, and
Seong-Ho Park, *Dimorphic properties of Bernoulli random variable* (`arXiv:2112.14886v1`,
`main.tex`), together with their Poisson-binomial laws, means,
variances, generating functions, and canonical product-space instantiations.

All paper-specific definitions and theorems live in `namespace Papers.arxiv_2112_14886`.

## Main declarations

- `Papers.arxiv_2112_14886.harmonicSuccessProb`,
  `Papers.arxiv_2112_14886.deformedSuccessProb`,
  `Papers.arxiv_2112_14886.bernoulliPartialSum`: success probabilities $1/j$ and
  $\alpha / (\alpha + \lambda j)$ in `unitInterval` and partial sums $Y_n$ and
  $Z_{n,\lambda}(\alpha)$.
- `Papers.arxiv_2112_14886.hasLaw_bernoulliPartialSum`,
  `Papers.arxiv_2112_14886.hasLaw_harmonicSum`,
  `Papers.arxiv_2112_14886.hasLaw_deformedSum`: identification of $Y_n$ and
  $Z_{n,\lambda}(\alpha)$ with `TauCeti.Probability.poissonBinomialMeasure`.
- `Papers.arxiv_2112_14886.integral_harmonicSum`,
  `Papers.arxiv_2112_14886.variance_harmonicSum`: mean and variance of $Y_n$.
- `Papers.arxiv_2112_14886.integral_deformedSum`,
  `Papers.arxiv_2112_14886.variance_deformedSum`,
  `Papers.arxiv_2112_14886.lemma1_deformedSum_mean_and_variance`: mean and variance
  of $Z_{n,\lambda}(\alpha)$.
- `Papers.arxiv_2112_14886.integral_one_add_div_pow_harmonicBernoulli`,
  `Papers.arxiv_2112_14886.integral_one_add_div_pow_harmonicSum`,
  `Papers.arxiv_2112_14886.integral_pow_deformedBernoulli`,
  `Papers.arxiv_2112_14886.integral_pow_deformedSum`: generating-function identities.
- `Papers.arxiv_2112_14886.theorem2_dimorphic`,
  `Papers.arxiv_2112_14886.theorem2_dimorphic_complex`: the dimorphic property
  $E[(1 + \alpha / \lambda)^{Y_n}] E[z^{Z_{n,\lambda}(\alpha)}] =
  E[(1 + \alpha z / \lambda)^{Y_n}]$ over $\mathbb{R}$ and $\mathbb{C}$.

## Source correspondence

- Eqs. (8)–(11): `harmonicSuccessProb`, `bernoulliPartialSum`,
  `hasLaw_harmonicSum`, `integral_harmonicSum`, `variance_harmonicSum`.
- Eqs. (12)–(15) & Lemma 1: `deformedSuccessProb`, `hasLaw_deformedSum`,
  `integral_deformedSum`, `variance_deformedSum`, `lemma1_deformedSum_mean_and_variance`.
- Eqs. (16)–(22) & Theorem 2: `integral_one_add_div_pow_harmonicBernoulli`,
  `integral_one_add_div_pow_harmonicSum`, `integral_pow_deformedBernoulli`,
  `integral_pow_deformedSum`, `theorem2_dimorphic`, `theorem2_dimorphic_complex`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval ProbabilityTheory

namespace Papers.arxiv_2112_14886

/-! ### Success probabilities and partial sums -/

/-- Success probability $1 / j \in [0, 1]$ for $j \ge 1$ (totalized as $0$ at $j = 0$). -/
def harmonicSuccessProb (j : ℕ) : unitInterval :=
  ⟨(j : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg j), by
    rcases j with _ | j
    · norm_num
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos j)⟩

/-- Evaluation of `harmonicSuccessProb` coerced to $\mathbb{R}$. -/
@[simp, grind =] theorem coe_harmonicSuccessProb (j : ℕ) :
    (harmonicSuccessProb j : ℝ) = (j : ℝ)⁻¹ := by rfl

/-- For $j \ge 1$, the coercion of `harmonicSuccessProb j` to $\mathbb{R}$ equals $1 / j$. -/
theorem coe_harmonicSuccessProb_eq_div {j : ℕ} (hj : 1 ≤ j) :
    (harmonicSuccessProb j : ℝ) = 1 / (j : ℝ) := by
  have _ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [coe_harmonicSuccessProb, inv_eq_one_div]

/-- Success probability $\alpha / (\alpha + \lambda j) \in [0, 1]$ clamped to the unit
interval outside the intended domain $\alpha \ge 0, \lambda > 0, j \ge 1$. -/
def deformedSuccessProb (α lam : ℝ) (j : ℕ) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (α / (α + lam * j))

/-- Unfolding identity for `deformedSuccessProb`. -/
theorem deformedSuccessProb_def (α lam : ℝ) (j : ℕ) :
    (deformedSuccessProb α lam j : ℝ) = Set.projIcc (0 : ℝ) 1 zero_le_one (α / (α + lam * j)) := by
  rfl

/-- For $\alpha \ge 0$, $\lambda > 0$, and $j \ge 1$, `deformedSuccessProb α lam j` equals
$\alpha / (\alpha + \lambda j)$. -/
theorem coe_deformedSuccessProb {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) {j : ℕ} (hj : 1 ≤ j) :
    (deformedSuccessProb α lam j : ℝ) = α / (α + lam * j) := by
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hden : 0 < α + lam * j := by positivity
  have hmem : α / (α + lam * j) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hα hden.le, (div_le_one hden).mpr (by linarith [mul_pos hlam hjpos])⟩
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (α / (α + lam * j)) =
      ⟨α / (α + lam * j), hmem⟩ :=
    Set.projIcc_of_mem zero_le_one hmem
  rw [deformedSuccessProb, hproj]

/-- Partial sum $\sum_{j=1}^{n} X_j$ of the first $n$ trials of a sequence of $\mathbb{N}$-valued
random variables. -/
def bernoulliPartialSum {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℕ :=
  ∑ j ∈ Finset.Icc 1 n, X j ω

/-- Definitional expansion of `bernoulliPartialSum`. -/
theorem bernoulliPartialSum_def {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    bernoulliPartialSum X n ω = ∑ j ∈ Finset.Icc 1 n, X j ω := by rfl

@[simp, grind =] theorem bernoulliPartialSum_zero {Ω : Type*} (X : ℕ → Ω → ℕ) (ω : Ω) :
    bernoulliPartialSum X 0 ω = 0 := by
  simp [bernoulliPartialSum_def]

/-- Recurrence $S_{n+1} = S_n + X_{n+1}$ for `bernoulliPartialSum`. -/
theorem bernoulliPartialSum_succ {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    bernoulliPartialSum X (n + 1) ω = bernoulliPartialSum X n ω + X (n + 1) ω := by
  rw [bernoulliPartialSum_def, bernoulliPartialSum_def, Finset.sum_Icc_succ_top (by omega)]

/-! ### Poisson-binomial laws, means, and variances -/

private lemma bernoulliPartialSum_eq_coe_sum {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) :
    bernoulliPartialSum X n = fun ω ↦ ∑ j : Finset.Icc 1 n, X j.1 ω := by
  funext ω
  rw [bernoulliPartialSum_def]
  exact (Finset.sum_coe_sort (Finset.Icc 1 n) fun j ↦ X j ω).symm

/-- For independent Bernoulli trials $(W_j)_{1 \le j \le n}$ with success probabilities $p_j$,
the partial sum $\sum_{j=1}^{n} W_j$ has the Poisson-binomial law. -/
theorem hasLaw_bernoulliPartialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℕ → Ω → ℕ} {n : ℕ} {p : ℕ → unitInterval}
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ W j.1) P)
    (hW : ∀ j ∈ Finset.Icc 1 n, HasLaw (W j) Ber((1 : ℕ), 0, p j) P) :
    HasLaw (bernoulliPartialSum W n)
      (TauCeti.Probability.poissonBinomialMeasure fun j : Finset.Icc 1 n ↦ p j.1) P := by
  rw [bernoulliPartialSum_eq_coe_sum]
  exact hindep.hasLaw_sum_poissonBinomialMeasure fun j ↦ hW j.1 j.2

/-- For independent Bernoulli trials $(X_j)_{1 \le j \le n}$ with success probabilities $1/j$,
the partial sum $Y_n$ has the Poisson-binomial law. -/
theorem hasLaw_harmonicSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℕ} {n : ℕ}
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ X j.1) P)
    (hX : ∀ j ∈ Finset.Icc 1 n, HasLaw (X j) Ber((1 : ℕ), 0, harmonicSuccessProb j) P) :
    HasLaw (bernoulliPartialSum X n)
      (TauCeti.Probability.poissonBinomialMeasure fun j : Finset.Icc 1 n ↦
        harmonicSuccessProb j.1) P :=
  hasLaw_bernoulliPartialSum hindep hX

/-- For independent Bernoulli trials $(X_{j,\lambda}(\alpha))_{1 \le j \le n}$ with success
probabilities $\alpha / (\alpha + \lambda j)$, the partial sum $Z_{n,\lambda}(\alpha)$ has the
Poisson-binomial law. -/
theorem hasLaw_deformedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zc : ℕ → Ω → ℕ} {n : ℕ} {α lam : ℝ}
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ Zc j.1) P)
    (hZ : ∀ j ∈ Finset.Icc 1 n, HasLaw (Zc j) Ber((1 : ℕ), 0, deformedSuccessProb α lam j) P) :
    HasLaw (bernoulliPartialSum Zc n)
      (TauCeti.Probability.poissonBinomialMeasure fun j : Finset.Icc 1 n ↦
        deformedSuccessProb α lam j.1) P :=
  hasLaw_bernoulliPartialSum hindep hZ

/-- Almost surely, a sum of $n$ Bernoulli random variables takes integer values in $[0, n]$. -/
theorem ae_bernoulliPartialSum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℕ → Ω → ℕ} {n : ℕ} {p : ℕ → unitInterval}
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ W j.1) P)
    (hW : ∀ j ∈ Finset.Icc 1 n, HasLaw (W j) Ber((1 : ℕ), 0, p j) P) :
    ∀ᵐ ω ∂P, bernoulliPartialSum W n ω ≤ n := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hlaw := hasLaw_bernoulliPartialSum hindep hW
  have hcard : Fintype.card (↥(Finset.Icc 1 n)) = n := by
    simp only [Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel]
  have hm1 : (P.map (bernoulliPartialSum W n)) (Set.Iic n) = 1 := by
    rw [hlaw.map_eq]
    simpa [hcard] using
      TauCeti.Probability.poissonBinomialMeasure_Iic_card (fun j : Finset.Icc 1 n ↦ p j.1)
  have hm_compl : P (bernoulliPartialSum W n ⁻¹' (Set.Iic n)ᶜ) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic.compl,
      prob_compl_eq_zero_iff measurableSet_Iic, hm1]
  exact ae_iff.mpr hm_compl

/-- Section 1 mean formula `\eqref{10}`: $\mu_n = E[Y_n] = \sum_{j=1}^{n} \frac{1}{j}$. -/
theorem integral_harmonicSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℕ} {n : ℕ}
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ X j.1) P)
    (hX : ∀ j ∈ Finset.Icc 1 n, HasLaw (X j) Ber((1 : ℕ), 0, harmonicSuccessProb j) P) :
    ∫ ω, (bernoulliPartialSum X n ω : ℝ) ∂P = ∑ j ∈ Finset.Icc 1 n, 1 / (j : ℝ) := by
  have hcast : HasLaw (fun ω ↦ (bernoulliPartialSum X n ω : ℝ))
      ((TauCeti.Probability.poissonBinomialMeasure fun j : Finset.Icc 1 n ↦
        harmonicSuccessProb j.1).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).comp
      (hasLaw_harmonicSum hindep hX)
  rw [hcast.integral_eq, TauCeti.Probability.integral_id_map_cast_poissonBinomialMeasure,
    Finset.sum_coe_sort (Finset.Icc 1 n) fun j ↦ (harmonicSuccessProb j : ℝ)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact coe_harmonicSuccessProb_eq_div (Finset.mem_Icc.mp hj).1

/-- Section 1 variance formula `\eqref{11}`:
$\sigma_n^2 = \mathrm{Var}(Y_n) = \sum_{j=1}^{n} \frac{1}{j}\left(1 - \frac{1}{j}\right)$. -/
theorem variance_harmonicSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℕ} {n : ℕ}
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ X j.1) P)
    (hX : ∀ j ∈ Finset.Icc 1 n, HasLaw (X j) Ber((1 : ℕ), 0, harmonicSuccessProb j) P) :
    Var[fun ω ↦ (bernoulliPartialSum X n ω : ℝ); P] =
      ∑ j ∈ Finset.Icc 1 n, (1 / (j : ℝ)) * (1 - 1 / (j : ℝ)) := by
  have hcast : HasLaw (fun ω ↦ (bernoulliPartialSum X n ω : ℝ))
      ((TauCeti.Probability.poissonBinomialMeasure fun j : Finset.Icc 1 n ↦
        harmonicSuccessProb j.1).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).comp
      (hasLaw_harmonicSum hindep hX)
  rw [hcast.variance_eq, TauCeti.Probability.variance_id_map_cast_poissonBinomialMeasure,
    Finset.sum_coe_sort (Finset.Icc 1 n) fun j ↦
      (harmonicSuccessProb j : ℝ) * (1 - (harmonicSuccessProb j : ℝ))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [coe_harmonicSuccessProb_eq_div (Finset.mem_Icc.mp hj).1]

/-- Mean formula `\eqref{14}`:
$\mu_{n, \lambda}(\alpha) = E[Z_{n, \lambda}(\alpha)] =
\sum_{j=1}^{n} \frac{\alpha}{\alpha + \lambda j}$. -/
theorem integral_deformedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zc : ℕ → Ω → ℕ} {n : ℕ} {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ Zc j.1) P)
    (hZ : ∀ j ∈ Finset.Icc 1 n, HasLaw (Zc j) Ber((1 : ℕ), 0, deformedSuccessProb α lam j) P) :
    ∫ ω, (bernoulliPartialSum Zc n ω : ℝ) ∂P =
      ∑ j ∈ Finset.Icc 1 n, α / (α + lam * (j : ℝ)) := by
  have hcast : HasLaw (fun ω ↦ (bernoulliPartialSum Zc n ω : ℝ))
      ((TauCeti.Probability.poissonBinomialMeasure fun j : Finset.Icc 1 n ↦
        deformedSuccessProb α lam j.1).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).comp
      (hasLaw_deformedSum hindep hZ)
  rw [hcast.integral_eq, TauCeti.Probability.integral_id_map_cast_poissonBinomialMeasure,
    Finset.sum_coe_sort (Finset.Icc 1 n) fun j ↦ (deformedSuccessProb α lam j : ℝ)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact coe_deformedSuccessProb hα.le hlam (Finset.mem_Icc.mp hj).1

/-- Variance formula `\eqref{15}`:
$\sigma_{n, \lambda}^2(\alpha) = \mathrm{Var}(Z_{n, \lambda}(\alpha)) =
\sum_{j=1}^{n} \frac{\alpha}{\alpha + \lambda j}
\left(1 - \frac{\alpha}{\alpha + \lambda j}\right)$. -/
theorem variance_deformedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zc : ℕ → Ω → ℕ} {n : ℕ} {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ Zc j.1) P)
    (hZ : ∀ j ∈ Finset.Icc 1 n, HasLaw (Zc j) Ber((1 : ℕ), 0, deformedSuccessProb α lam j) P) :
    Var[fun ω ↦ (bernoulliPartialSum Zc n ω : ℝ); P] =
      ∑ j ∈ Finset.Icc 1 n, (α / (α + lam * (j : ℝ))) * (1 - α / (α + lam * (j : ℝ))) := by
  have hcast : HasLaw (fun ω ↦ (bernoulliPartialSum Zc n ω : ℝ))
      ((TauCeti.Probability.poissonBinomialMeasure fun j : Finset.Icc 1 n ↦
        deformedSuccessProb α lam j.1).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).comp
      (hasLaw_deformedSum hindep hZ)
  rw [hcast.variance_eq, TauCeti.Probability.variance_id_map_cast_poissonBinomialMeasure,
    Finset.sum_coe_sort (Finset.Icc 1 n) fun j ↦
      (deformedSuccessProb α lam j : ℝ) * (1 - (deformedSuccessProb α lam j : ℝ))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [coe_deformedSuccessProb hα.le hlam (Finset.mem_Icc.mp hj).1]

/-- **Lemma 1** (`arXiv:2112.14886`, Section 2): mean and variance of $Z_{n, \lambda}(\alpha)$
for arbitrary $n \in \mathbb{N}$, $\alpha > 0$, and $\lambda > 0$ (generalizing $n \ge 1$ and
$\lambda \in (0, 1)$). -/
theorem lemma1_deformedSum_mean_and_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zc : ℕ → Ω → ℕ} {n : ℕ} {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ Zc j.1) P)
    (hZ : ∀ j ∈ Finset.Icc 1 n, HasLaw (Zc j) Ber((1 : ℕ), 0, deformedSuccessProb α lam j) P) :
    ∫ ω, (bernoulliPartialSum Zc n ω : ℝ) ∂P =
        ∑ j ∈ Finset.Icc 1 n, α / (α + lam * (j : ℝ)) ∧
      Var[fun ω ↦ (bernoulliPartialSum Zc n ω : ℝ); P] =
        ∑ j ∈ Finset.Icc 1 n, (α / (α + lam * (j : ℝ))) * (1 - α / (α + lam * (j : ℝ))) :=
  ⟨integral_deformedSum hα hlam hindep hZ, variance_deformedSum hα hlam hindep hZ⟩

/-! ### Generating functions and Theorem 2 (dimorphic property) -/

/-- General expectation $E[w^W] = (1 - p) + p w$ for an $\mathbb{N}$-valued Bernoulli random
variable $W \sim \mathrm{Bernoulli}(p)$ and any scalar $w$ in $\mathbb{R}$ or $\mathbb{C}$. -/
theorem integral_pow_bernoulli_of_hasLaw {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℕ} {p : unitInterval} (hW : HasLaw W Ber((1 : ℕ), 0, p) P)
    (w : 𝕜) :
    ∫ ω, w ^ W ω ∂P = 1 - algebraMap ℝ 𝕜 (p : ℝ) + algebraMap ℝ 𝕜 (p : ℝ) * w := by
  have _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  rw [← integral_map hW.aemeasurable
      (Measurable.of_discrete (f := fun k : ℕ ↦ w ^ k)).aestronglyMeasurable,
    hW.map_eq, integral_bernoulliMeasure]
  simp only [pow_one, pow_zero, RCLike.real_smul_eq_coe_mul, mul_one, map_sub, map_one]
  ring

/-- Multiplicative generating identity $E[w^{S_n}] = \prod_{j=1}^{n} (1 - p_j + p_j w)$ for a
finite sum of independent Bernoulli random variables over $\mathbb{R}$ or $\mathbb{C}$. -/
theorem integral_pow_bernoulliPartialSum_of_hasLaw {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℕ → Ω → ℕ} {n : ℕ} {p : ℕ → unitInterval}
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ W j.1) P)
    (hW : ∀ j ∈ Finset.Icc 1 n, HasLaw (W j) Ber((1 : ℕ), 0, p j) P) (w : 𝕜) :
    ∫ ω, w ^ bernoulliPartialSum W n ω ∂P =
      ∏ j ∈ Finset.Icc 1 n, (1 - algebraMap ℝ 𝕜 (p j : ℝ) + algebraMap ℝ 𝕜 (p j : ℝ) * w) := by
  have hprod :
      ∫ ω, w ^ bernoulliPartialSum W n ω ∂P =
        ∫ ω, ∏ j : Finset.Icc 1 n, w ^ W j.1 ω ∂P := by
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp only
    rw [bernoulliPartialSum_def, ← Finset.sum_coe_sort (Finset.Icc 1 n) fun j ↦ W j ω,
      Finset.prod_pow_eq_pow_sum]
  rw [hprod, hindep.integral_fun_prod_comp (fun j ↦ (hW j.1 j.2).aemeasurable)
      (fun _ ↦ (Measurable.of_discrete (f := fun k : ℕ ↦ w ^ k)).aestronglyMeasurable)]
  rw [← Finset.prod_coe_sort (Finset.Icc 1 n) fun j ↦
    (1 - algebraMap ℝ 𝕜 (p j : ℝ) + algebraMap ℝ 𝕜 (p j : ℝ) * w)]
  refine Fintype.prod_congr _ _ fun j ↦ ?_
  exact integral_pow_bernoulli_of_hasLaw (hW j.1 j.2) w

/-- Identity `\eqref{16}` over $\mathbb{C}$:
$E[(1 + z / \lambda)^{X_j}] = 1 + z / (\lambda j)$ for $j \ge 1$ and $\lambda \neq 0$. -/
theorem integral_one_add_div_pow_harmonicBernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Xj : Ω → ℕ} {j : ℕ} (hj : 1 ≤ j) {lam : ℝ} (hlam : lam ≠ 0)
    (hX : HasLaw Xj Ber((1 : ℕ), 0, harmonicSuccessProb j) P) (z : ℂ) :
    ∫ ω, (1 + z / (lam : ℂ)) ^ Xj ω ∂P = 1 + z / ((lam : ℂ) * (j : ℂ)) := by
  rw [integral_pow_bernoulli_of_hasLaw hX, coe_harmonicSuccessProb_eq_div hj]
  have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  simp only [Complex.coe_algebraMap, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_natCast]
  field_simp [hj0, hlam0]
  ring

/-- Identity `\eqref{16}` over $\mathbb{R}$:
$E[(1 + z / \lambda)^{X_j}] = 1 + z / (\lambda j)$ for $j \ge 1$ and $\lambda \neq 0$. -/
theorem integral_one_add_div_pow_harmonicBernoulli_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Xj : Ω → ℕ} {j : ℕ} (hj : 1 ≤ j) {lam : ℝ} (hlam : lam ≠ 0)
    (hX : HasLaw Xj Ber((1 : ℕ), 0, harmonicSuccessProb j) P) (z : ℝ) :
    ∫ ω, (1 + z / lam) ^ Xj ω ∂P = 1 + z / (lam * (j : ℝ)) := by
  rw [integral_pow_bernoulli_of_hasLaw hX, coe_harmonicSuccessProb_eq_div hj]
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  field_simp [hj0, hlam]
  ring

/-- Identity `\eqref{17}` over $\mathbb{C}$:
$E[(1 + z / \lambda)^{Y_n}] = \prod_{j=1}^{n} (1 + z / (\lambda j))$ for $\lambda \neq 0$. -/
theorem integral_one_add_div_pow_harmonicSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℕ} {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ X j.1) P)
    (hX : ∀ j ∈ Finset.Icc 1 n, HasLaw (X j) Ber((1 : ℕ), 0, harmonicSuccessProb j) P)
    (z : ℂ) :
    ∫ ω, (1 + z / (lam : ℂ)) ^ bernoulliPartialSum X n ω ∂P =
      ∏ j ∈ Finset.Icc 1 n, (1 + z / ((lam : ℂ) * (j : ℂ))) := by
  rw [integral_pow_bernoulliPartialSum_of_hasLaw hindep hX]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [coe_harmonicSuccessProb_eq_div hj1]
  have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  simp only [Complex.coe_algebraMap, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_natCast]
  field_simp [hj0, hlam0]
  ring

/-- Identity `\eqref{17}` over $\mathbb{R}$:
$E[(1 + z / \lambda)^{Y_n}] = \prod_{j=1}^{n} (1 + z / (\lambda j))$ for $\lambda \neq 0$. -/
theorem integral_one_add_div_pow_harmonicSum_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℕ} {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ X j.1) P)
    (hX : ∀ j ∈ Finset.Icc 1 n, HasLaw (X j) Ber((1 : ℕ), 0, harmonicSuccessProb j) P)
    (z : ℝ) :
    ∫ ω, (1 + z / lam) ^ bernoulliPartialSum X n ω ∂P =
      ∏ j ∈ Finset.Icc 1 n, (1 + z / (lam * (j : ℝ))) := by
  rw [integral_pow_bernoulliPartialSum_of_hasLaw hindep hX]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [coe_harmonicSuccessProb_eq_div hj1]
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  field_simp [hj0, hlam]
  ring

/-- Identity `\eqref{19}` over $\mathbb{C}$:
$E[z^{X_{j,\lambda}(\alpha)}] = \frac{\alpha z + \lambda j}{\alpha + \lambda j}$. -/
theorem integral_pow_deformedBernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zj : Ω → ℕ} {j : ℕ} (hj : 1 ≤ j) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hZ : HasLaw Zj Ber((1 : ℕ), 0, deformedSuccessProb α lam j) P) (z : ℂ) :
    ∫ ω, z ^ Zj ω ∂P =
      ((α : ℂ) * z + (lam : ℂ) * (j : ℂ)) / ((α : ℂ) + (lam : ℂ) * (j : ℂ)) := by
  rw [integral_pow_bernoulli_of_hasLaw hZ, coe_deformedSuccessProb hα.le hlam hj]
  have hden : (α : ℂ) + (lam : ℂ) * (j : ℂ) ≠ 0 := by
    have : 0 < α + lam * j := by positivity
    exact_mod_cast this.ne'
  simp only [Complex.coe_algebraMap, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  field_simp [hden]
  ring

/-- Identity `\eqref{19}` over $\mathbb{R}$:
$E[z^{X_{j,\lambda}(\alpha)}] = \frac{\alpha z + \lambda j}{\alpha + \lambda j}$. -/
theorem integral_pow_deformedBernoulli_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zj : Ω → ℕ} {j : ℕ} (hj : 1 ≤ j) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hZ : HasLaw Zj Ber((1 : ℕ), 0, deformedSuccessProb α lam j) P) (z : ℝ) :
    ∫ ω, z ^ Zj ω ∂P = (α * z + lam * (j : ℝ)) / (α + lam * (j : ℝ)) := by
  rw [integral_pow_bernoulli_of_hasLaw hZ, coe_deformedSuccessProb hα.le hlam hj]
  have hden : α + lam * (j : ℝ) ≠ 0 := (by positivity : 0 < α + lam * (j : ℝ)).ne'
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  field_simp [hden]
  ring

/-- Identity `\eqref{20}` over $\mathbb{C}$:
$E[z^{Z_{n,\lambda}(\alpha)}] = \prod_{j=1}^{n} \frac{\alpha z + \lambda j}{\alpha + \lambda j}$. -/
theorem integral_pow_deformedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zc : ℕ → Ω → ℕ} {n : ℕ} {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ Zc j.1) P)
    (hZ : ∀ j ∈ Finset.Icc 1 n, HasLaw (Zc j) Ber((1 : ℕ), 0, deformedSuccessProb α lam j) P)
    (z : ℂ) :
    ∫ ω, z ^ bernoulliPartialSum Zc n ω ∂P =
      ∏ j ∈ Finset.Icc 1 n,
        (((α : ℂ) * z + (lam : ℂ) * (j : ℂ)) / ((α : ℂ) + (lam : ℂ) * (j : ℂ))) := by
  rw [integral_pow_bernoulliPartialSum_of_hasLaw hindep hZ]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [coe_deformedSuccessProb hα.le hlam hj1]
  have hden : (α : ℂ) + (lam : ℂ) * (j : ℂ) ≠ 0 := by
    have : 0 < α + lam * j := by positivity
    exact_mod_cast this.ne'
  simp only [Complex.coe_algebraMap, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  field_simp [hden]
  ring

/-- Identity `\eqref{20}` over $\mathbb{R}$:
$E[z^{Z_{n,\lambda}(\alpha)}] = \prod_{j=1}^{n} \frac{\alpha z + \lambda j}{\alpha + \lambda j}$. -/
theorem integral_pow_deformedSum_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zc : ℕ → Ω → ℕ} {n : ℕ} {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ Zc j.1) P)
    (hZ : ∀ j ∈ Finset.Icc 1 n, HasLaw (Zc j) Ber((1 : ℕ), 0, deformedSuccessProb α lam j) P)
    (z : ℝ) :
    ∫ ω, z ^ bernoulliPartialSum Zc n ω ∂P =
      ∏ j ∈ Finset.Icc 1 n, ((α * z + lam * (j : ℝ)) / (α + lam * (j : ℝ))) := by
  rw [integral_pow_bernoulliPartialSum_of_hasLaw hindep hZ]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [coe_deformedSuccessProb hα.le hlam hj1]
  have hden : α + lam * (j : ℝ) ≠ 0 := (by positivity : 0 < α + lam * (j : ℝ)).ne'
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  field_simp [hden]
  ring

/-- **Theorem 2** (`arXiv:2112.14886`, complex version):
$E[(1 + \alpha / \lambda)^{Y_n}]\, E[z^{Z_{n,\lambda}(\alpha)}] =
E[(1 + \alpha z / \lambda)^{Y_n}]$ for every $n \in \mathbb{N}$, $\alpha > 0$, $\lambda > 0$,
and $z \in \mathbb{C}$ (generalizing $\lambda \in (0, 1)$ and allowing independent probability
spaces). -/
theorem theorem2_dimorphic_complex {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : ℕ → Ω₁ → ℕ} {Zc : ℕ → Ω₂ → ℕ}
    (n : ℕ) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hindepX : iIndepFun (fun j : Finset.Icc 1 n ↦ X j.1) P₁)
    (hX : ∀ j ∈ Finset.Icc 1 n, HasLaw (X j) Ber((1 : ℕ), 0, harmonicSuccessProb j) P₁)
    (hindepZ : iIndepFun (fun j : Finset.Icc 1 n ↦ Zc j.1) P₂)
    (hZ : ∀ j ∈ Finset.Icc 1 n, HasLaw (Zc j) Ber((1 : ℕ), 0, deformedSuccessProb α lam j) P₂)
    (z : ℂ) :
    (∫ ω₁, (1 + (α : ℂ) / (lam : ℂ)) ^ bernoulliPartialSum X n ω₁ ∂P₁) *
        (∫ ω₂, z ^ bernoulliPartialSum Zc n ω₂ ∂P₂) =
      ∫ ω₁, (1 + (α : ℂ) * z / (lam : ℂ)) ^ bernoulliPartialSum X n ω₁ ∂P₁ := by
  rw [integral_one_add_div_pow_harmonicSum hlam.ne' hindepX hX (α : ℂ),
    integral_pow_deformedSum hα hlam hindepZ hZ z,
    show (1 + (α : ℂ) * z / (lam : ℂ)) = 1 + ((α : ℂ) * z) / (lam : ℂ) by rfl,
    integral_one_add_div_pow_harmonicSum hlam.ne' hindepX hX ((α : ℂ) * z),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hden : (α : ℂ) + (lam : ℂ) * (j : ℂ) ≠ 0 := by
    have : 0 < α + lam * j := by positivity
    exact_mod_cast this.ne'
  field_simp [hj0, hlam0, hden]
  ring

/-- **Theorem 2** (`arXiv:2112.14886`, real version):
$E[(1 + \alpha / \lambda)^{Y_n}]\, E[z^{Z_{n,\lambda}(\alpha)}] =
E[(1 + \alpha z / \lambda)^{Y_n}]$ for every $n \in \mathbb{N}$, $\alpha > 0$, $\lambda > 0$,
and $z \in \mathbb{R}$ (generalizing $\lambda \in (0, 1)$ and allowing independent probability
spaces). -/
theorem theorem2_dimorphic {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : ℕ → Ω₁ → ℕ} {Zc : ℕ → Ω₂ → ℕ}
    (n : ℕ) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hindepX : iIndepFun (fun j : Finset.Icc 1 n ↦ X j.1) P₁)
    (hX : ∀ j ∈ Finset.Icc 1 n, HasLaw (X j) Ber((1 : ℕ), 0, harmonicSuccessProb j) P₁)
    (hindepZ : iIndepFun (fun j : Finset.Icc 1 n ↦ Zc j.1) P₂)
    (hZ : ∀ j ∈ Finset.Icc 1 n, HasLaw (Zc j) Ber((1 : ℕ), 0, deformedSuccessProb α lam j) P₂)
    (z : ℝ) :
    (∫ ω₁, (1 + α / lam) ^ bernoulliPartialSum X n ω₁ ∂P₁) *
        (∫ ω₂, z ^ bernoulliPartialSum Zc n ω₂ ∂P₂) =
      ∫ ω₁, (1 + α * z / lam) ^ bernoulliPartialSum X n ω₁ ∂P₁ := by
  rw [integral_one_add_div_pow_harmonicSum_real hlam.ne' hindepX hX α,
    integral_pow_deformedSum_real hα hlam hindepZ hZ z,
    integral_one_add_div_pow_harmonicSum_real hlam.ne' hindepX hX (α * z),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : α + lam * (j : ℝ) ≠ 0 := (by positivity : 0 < α + lam * (j : ℝ)).ne'
  field_simp [hj0, hlam.ne', hden]
  ring

end Papers.arxiv_2112_14886
