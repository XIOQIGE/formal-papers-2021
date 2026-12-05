module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: González, M., Martín-Chávez, P., del
   Puerto, I, "Diffusion approximation of controlled branching processes using limit theorems
   for random step processes", arXiv:2112.09887, https://arxiv.org/abs/2112.09887, DOI:
   https://doi.org/10.1080/15326349.2022.2066131. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2112_09887.Moments

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# First and Second Moment Asymptotics for Critical CBPs (Proposition 2.1)

This module proves Proposition 2.1 (`\label{momentos}`, eqs. (5)–(6)) from Section 2 of
González, Martín-Chávez, and del Puerto
(`arXiv:2112.09887`, *Stochastic Models* 39(1), 2023, 232–248) under standard Lean axioms:

1. **Square-integrability and conditional moments of critical CBPs**:
   `IsCriticalCBP.memLp_genReal`, `IsCriticalCBP.condExp_genReal_succ`,
   `IsCriticalCBP.condExp_genReal_succ_eq_add_alpha`,
   `IsCriticalCBP.condExp_sq_sub_condExp_genReal_succ`.
2. **Exact linear mean (`\label{espe}`, eq. (5))**:
   `IsCriticalCBP.integral_genReal_eq`: $E[Z_k] = E[Z_0] + k \alpha$.
3. **Linear bound on expected conditional variance (`\label{varcond}`, eq. (6))**:
   `IsCriticalCBP.exists_linear_bound_integral_condVar`:
   $E[\mathrm{Var}[Z_k \mid \mathcal{F}_{k-1}]] \le M_1 + M_2(k - 1)$ for $k \ge 1$.
4. **Law of total variance, quadratic variance bound, and $O(k)$ / $O(k^2)$ asymptotics**:
   `IsCriticalCBP.variance_genReal_succ_eq`,
   `IsCriticalCBP.exists_quadratic_bound_variance_genReal`,
   `IsCriticalCBP.isBigO_integral_genReal`, and
   `IsCriticalCBP.isBigO_integral_genReal_sq`.

## Main declarations

* `Papers.arxiv_2112_09887.IsCriticalCBP.memLp_genReal`: $Z_n \in L^2(P)$ for all $n$.
* `Papers.arxiv_2112_09887.IsCriticalCBP.integral_genReal_eq`:
  eq. (5), $E[Z_k] = E[Z_0] + k\alpha$.
* `Papers.arxiv_2112_09887.IsCriticalCBP.exists_linear_bound_integral_condVar`:
  eq. (6).
* `Papers.arxiv_2112_09887.IsCriticalCBP.exists_quadratic_bound_variance_genReal`:
  $\mathrm{Var}[Z_k] \le k M_1 + \frac{1}{2}M_2 k(k-1) + \mathrm{Var}[Z_0]$.
* `Papers.arxiv_2112_09887.IsCriticalCBP.isBigO_integral_genReal` and
  `Papers.arxiv_2112_09887.IsCriticalCBP.isBigO_integral_genReal_sq`:
  $E[Z_k] = O(k)$ and $E[Z_k^2] = O(k^2)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09887`):
* Section 2, Proposition 2.1 (`\label{momentos}`, eqs. (5)–(6)):
  `IsCriticalCBP.integral_genReal_eq`, `IsCriticalCBP.exists_linear_bound_integral_condVar`,
  `IsCriticalCBP.exists_quadratic_bound_variance_genReal`, `IsCriticalCBP.isBigO_integral_genReal`,
  `IsCriticalCBP.isBigO_integral_genReal_sq`.

## Formalization notes

In `main.tex` (`arXiv:2112.09887`, proof of Proposition 2.1, eq. (6)), the
constant $M_1$ omits the $+ m^{-1} \sigma^2 \alpha$ term arising from
$E[\varepsilon(Z_{k-1})] = m^{-1}(E[Z_0] + k\alpha)$ at $k = 1$; we prove eq. (6) with the
corrected constant $a_1 = m^{-1} \sigma^2 (E[Z_0] + \alpha)$ and record the details in
`Papers/arxiv_2112_09887/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2112_09887

namespace Papers.arxiv_2112_09887

namespace IsCriticalCBP

open ControlledBranchingProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {cbp : ControlledBranchingProcess Ω P}

private lemma integrable_controlMean_of_memLp (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] {n : ℕ} (hmem : MemLp (cbp.genReal n) 2 P) :
    Integrable (fun ω ↦ cbp.controlMean (cbp.gen n ω)) P := by
  have heq : (fun ω ↦ cbp.controlMean (cbp.gen n ω)) =
      fun ω ↦ (cbp.genReal n ω + hcrit.α) * cbp.offspringMean⁻¹ := by
    ext ω
    rw [hcrit.controlMean_eq, genReal_def]
  rw [heq]
  exact ((hmem.integrable one_le_two).add (integrable_const _)).mul_const _

private lemma integrable_controlVar_of_memLp (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] {n : ℕ} (hmem : MemLp (cbp.genReal n) 2 P) :
    Integrable (fun ω ↦ cbp.controlVar (cbp.gen n ω)) P := by
  obtain ⟨C, _, hC⟩ := hcrit.exists_controlVar_le_linear
  have hmeas : Measurable (fun ω ↦ cbp.controlVar (cbp.gen n ω)) :=
    (measurable_from_top : Measurable cbp.controlVar).comp (cbp.measurable_gen n)
  refine Integrable.mono'
    (((hmem.integrable one_le_two).const_mul C).add (integrable_const (cbp.controlVar 0)))
    hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (cbp.controlVar_nonneg _)]
  simp only [Pi.add_apply]
  rcases eq_or_ne (cbp.gen n ω) 0 with h0 | hne
  · simp [h0, genReal_def]
  · have hle := hC (cbp.gen n ω) (Nat.one_le_iff_ne_zero.mpr hne)
    rw [← genReal_def] at hle
    linarith [cbp.controlVar_nonneg 0]

private lemma integrable_controlMean_sq_of_memLp (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] {n : ℕ} (hmem : MemLp (cbp.genReal n) 2 P) :
    Integrable (fun ω ↦ (cbp.controlMean (cbp.gen n ω)) ^ 2) P := by
  have heq : (fun ω ↦ (cbp.controlMean (cbp.gen n ω)) ^ 2) =
      fun ω ↦ ((cbp.genReal n ω + hcrit.α) * cbp.offspringMean⁻¹) ^ 2 := by
    ext ω
    rw [hcrit.controlMean_eq, genReal_def]
  rw [heq]
  exact ((hmem.add (memLp_const _)).mul_const _).integrable_sq

/-- Every generation size $Z_n$ of a critical CBP with $E[Z_0^2] < \infty$ belongs to $L^2(P)$. -/
theorem memLp_genReal (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P] :
    ∀ n : ℕ, MemLp (cbp.genReal n) 2 P
  | 0 => cbp.memLp_initPop
  | n + 1 => by
      have ih := hcrit.memLp_genReal n
      exact (cbp.condExp_sq_sub_condExp_genReal_succ_of_integrable n
        (hcrit.integrable_controlMean_of_memLp ih)
        (hcrit.integrable_controlVar_of_memLp ih)
        (hcrit.integrable_controlMean_sq_of_memLp ih)).1

/-- Conditional expectation formula (`\label{esperanza}`, eq. (2)) for a critical CBP:
$E[Z_{n+1} \mid \mathcal{F}_n] = m \varepsilon(Z_n)$ almost surely. -/
theorem condExp_genReal_succ (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P] (n : ℕ) :
    P[cbp.genReal (n + 1) | cbp.natFiltration n] =ᵐ[P]
      fun ω ↦ cbp.offspringMean * cbp.controlMean (cbp.gen n ω) :=
  (cbp.condExp_genReal_succ_of_integrable n
    (hcrit.integrable_controlMean_of_memLp (hcrit.memLp_genReal n))).2

/-- Conditional expectation formula in drift form:
$E[Z_{n+1} \mid \mathcal{F}_n] = Z_n + \alpha$ almost surely. -/
theorem condExp_genReal_succ_eq_add_alpha (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (n : ℕ) :
    P[cbp.genReal (n + 1) | cbp.natFiltration n] =ᵐ[P]
      fun ω ↦ cbp.genReal n ω + hcrit.α := by
  filter_upwards [hcrit.condExp_genReal_succ n] with ω hω
  rw [hω, hcrit.controlMean_eq, genReal_def, mul_comm cbp.offspringMean, mul_assoc,
    inv_mul_cancel₀ hcrit.offspringMean_pos.ne', mul_one]

/-- Conditional variance formula (`\label{varianza}`, eq. (3)) for a critical CBP:
$\mathrm{Var}[Z_{n+1} \mid \mathcal{F}_n] = \sigma^2 \varepsilon(Z_n) + m^2 \nu^2(Z_n)$ almost
surely. -/
theorem condExp_sq_sub_condExp_genReal_succ (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (n : ℕ) :
    P[(fun ω ↦ (cbp.genReal (n + 1) ω - cbp.offspringMean * cbp.controlMean (cbp.gen n ω)) ^ 2) |
      cbp.natFiltration n] =ᵐ[P]
      fun ω ↦ cbp.offspringVar * cbp.controlMean (cbp.gen n ω) +
        cbp.offspringMean ^ 2 * cbp.controlVar (cbp.gen n ω) :=
  (cbp.condExp_sq_sub_condExp_genReal_succ_of_integrable n
    (hcrit.integrable_controlMean_of_memLp (hcrit.memLp_genReal n))
    (hcrit.integrable_controlVar_of_memLp (hcrit.memLp_genReal n))
    (hcrit.integrable_controlMean_sq_of_memLp (hcrit.memLp_genReal n))).2

/-- **Proposition 2.1 (`\label{espe}`, eq. (5))**: exact linear mean formula
$E[Z_k] = E[Z_0] + k \alpha$ for all $k \ge 0$. -/
theorem integral_genReal_eq (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P] :
    ∀ k : ℕ, ∫ ω, cbp.genReal k ω ∂P = (∫ ω, cbp.genReal 0 ω ∂P) + (k : ℝ) * hcrit.α
  | 0 => by simp
  | k + 1 => by
      have ih := hcrit.integral_genReal_eq k
      have hce := integral_condExp (μ := P) (m := cbp.natFiltration k) (f := cbp.genReal (k + 1))
        (cbp.natFiltration.le k)
      rw [← hce, integral_congr_ae (hcrit.condExp_genReal_succ_eq_add_alpha k),
        integral_add ((hcrit.memLp_genReal k).integrable one_le_two) (integrable_const _),
        integral_const, probReal_univ, one_smul, ih]
      push_cast
      ring

/-- **Proposition 2.1 (`\label{varcond}`, eq. (6))**: linear upper bound
$E[\mathrm{Var}[Z_k \mid \mathcal{F}_{k-1}]] \le M_1 + M_2 (k - 1)$ for all $k \ge 1$ with
explicit constants $M_1, M_2 \ge 0$. -/
theorem exists_linear_bound_integral_condVar (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] :
    ∃ (M₁ M₂ : ℝ), 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ∀ k : ℕ, 1 ≤ k →
      ∫ ω, (cbp.genReal k ω - cbp.offspringMean * cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2 ∂P ≤
        M₁ + M₂ * ((k - 1 : ℕ) : ℝ) := by
  obtain ⟨C, _, hC⟩ := hcrit.exists_controlVar_le_linear
  let ez0 : ℝ := ∫ ω, cbp.genReal 0 ω ∂P
  let a₁ : ℝ := cbp.offspringMean⁻¹ * cbp.offspringVar * (ez0 + hcrit.α)
  let b₁ : ℝ := C * cbp.offspringMean ^ 2 * ez0
  let c₁ : ℝ := cbp.offspringMean ^ 2 * cbp.controlVar 0
  let M₁ : ℝ := 3 * max a₁ (max b₁ c₁)
  let a₂ : ℝ := cbp.offspringMean⁻¹ * cbp.offspringVar * hcrit.α
  let b₂ : ℝ := cbp.offspringMean ^ 2 * C * hcrit.α
  let M₂ : ℝ := 2 * max a₂ b₂
  have hc₁_nn : 0 ≤ c₁ := mul_nonneg (sq_nonneg _) (cbp.controlVar_nonneg 0)
  have ha₂_nn : 0 ≤ a₂ :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr cbp.offspringMean_nonneg) cbp.offspringVar_nonneg)
      hcrit.α_pos.le
  have hM₁_nn : 0 ≤ M₁ := by
    have h0 : 0 ≤ max a₁ (max b₁ c₁) :=
      le_trans hc₁_nn (le_trans (le_max_right b₁ c₁) (le_max_right a₁ (max b₁ c₁)))
    dsimp only [M₁]
    linarith
  have hM₂_nn : 0 ≤ M₂ := by
    have h0 : 0 ≤ max a₂ b₂ := le_trans ha₂_nn (le_max_left a₂ b₂)
    dsimp only [M₂]
    linarith
  refine ⟨M₁, M₂, hM₁_nn, hM₂_nn, fun k hk ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hce := integral_condExp (μ := P) (m := cbp.natFiltration r)
    (f := fun ω ↦ (cbp.genReal (r + 1) ω - cbp.offspringMean * cbp.controlMean (cbp.gen r ω)) ^ 2)
    (cbp.natFiltration.le r)
  rw [← hce, integral_congr_ae (hcrit.condExp_sq_sub_condExp_genReal_succ r)]
  have hint_ε := hcrit.integrable_controlMean_of_memLp (hcrit.memLp_genReal r)
  have hint_ν := hcrit.integrable_controlVar_of_memLp (hcrit.memLp_genReal r)
  rw [integral_add (hint_ε.const_mul _) (hint_ν.const_mul _), integral_const_mul,
    integral_const_mul]
  have h_int_ε : ∫ ω, cbp.controlMean (cbp.gen r ω) ∂P =
      cbp.offspringMean⁻¹ * (ez0 + hcrit.α + (r : ℝ) * hcrit.α) := by
    have heq : (fun ω ↦ cbp.controlMean (cbp.gen r ω)) =
        fun ω ↦ (cbp.genReal r ω + hcrit.α) * cbp.offspringMean⁻¹ := by
      ext ω; rw [hcrit.controlMean_eq, genReal_def]
    rw [heq, integral_mul_const,
      integral_add ((hcrit.memLp_genReal r).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul, hcrit.integral_genReal_eq r]
    dsimp only [ez0]
    ring
  have h_int_ν : ∫ ω, cbp.controlVar (cbp.gen r ω) ∂P ≤
      C * (ez0 + (r : ℝ) * hcrit.α) + cbp.controlVar 0 := by
    have hpt : ∀ ω, cbp.controlVar (cbp.gen r ω) ≤
        C * cbp.genReal r ω + cbp.controlVar 0 := fun ω ↦ by
      rcases eq_or_ne (cbp.gen r ω) 0 with h0 | hne
      · simp [h0, genReal_def]
      · have hle := hC (cbp.gen r ω) (Nat.one_le_iff_ne_zero.mpr hne)
        rw [← genReal_def] at hle
        linarith [cbp.controlVar_nonneg 0]
    calc ∫ ω, cbp.controlVar (cbp.gen r ω) ∂P
        ≤ ∫ ω, (C * cbp.genReal r ω + cbp.controlVar 0) ∂P :=
          integral_mono hint_ν
            ((((hcrit.memLp_genReal r).integrable one_le_two).const_mul C).add
              (integrable_const _)) hpt
      _ = C * (ez0 + (r : ℝ) * hcrit.α) + cbp.controlVar 0 := by
          rw [integral_add (((hcrit.memLp_genReal r).integrable one_le_two).const_mul C)
              (integrable_const _),
            integral_const_mul, integral_const, probReal_univ, one_smul,
            hcrit.integral_genReal_eq r]
  have h_le_sum : cbp.offspringVar * ∫ ω, cbp.controlMean (cbp.gen r ω) ∂P +
      cbp.offspringMean ^ 2 * ∫ ω, cbp.controlVar (cbp.gen r ω) ∂P ≤
      (a₁ + b₁ + c₁) + (a₂ + b₂) * (r : ℝ) := by
    rw [h_int_ε]
    dsimp only [a₁, b₁, c₁, a₂, b₂]
    nlinarith [sq_nonneg cbp.offspringMean]
  have hm1_a : a₁ ≤ M₁ / 3 := by
    dsimp only [M₁]; linarith [le_max_left a₁ (max b₁ c₁)]
  have hm1_b : b₁ ≤ M₁ / 3 := by
    dsimp only [M₁]; linarith [le_trans (le_max_left b₁ c₁) (le_max_right a₁ (max b₁ c₁))]
  have hm1_c : c₁ ≤ M₁ / 3 := by
    dsimp only [M₁]; linarith [le_trans (le_max_right b₁ c₁) (le_max_right a₁ (max b₁ c₁))]
  have hm2_a : a₂ ≤ M₂ / 2 := by
    dsimp only [M₂]; linarith [le_max_left a₂ b₂]
  have hm2_b : b₂ ≤ M₂ / 2 := by
    dsimp only [M₂]; linarith [le_max_right a₂ b₂]
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  nlinarith

/-- Law of total variance step for a critical CBP:
$\mathrm{Var}[Z_{r+1}] = E[\mathrm{Var}[Z_{r+1} \mid \mathcal{F}_r]] + \mathrm{Var}[Z_r]$. -/
theorem variance_genReal_succ_eq (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P] (r : ℕ) :
    variance (cbp.genReal (r + 1)) P =
      ∫ ω, (cbp.genReal (r + 1) ω - cbp.offspringMean * cbp.controlMean (cbp.gen r ω)) ^ 2 ∂P +
        variance (cbp.genReal r) P := by
  have hmem_succ := hcrit.memLp_genReal (r + 1)
  have hmem_r := hcrit.memLp_genReal r
  have hae_succ : AEMeasurable (cbp.genReal (r + 1)) P :=
    (cbp.measurable_genReal (r + 1)).aemeasurable
  have hae_r : AEMeasurable (cbp.genReal r) P :=
    (cbp.measurable_genReal r).aemeasurable
  rw [variance_eq_integral hae_succ, variance_eq_integral hae_r,
    hcrit.integral_genReal_eq (r + 1), hcrit.integral_genReal_eq r]
  have h_center_eq : ∀ ω,
      cbp.genReal (r + 1) ω - ((∫ x, cbp.genReal 0 x ∂P) + (((r + 1 : ℕ) : ℝ)) * hcrit.α) =
      (cbp.genReal (r + 1) ω - cbp.offspringMean * cbp.controlMean (cbp.gen r ω)) +
        (cbp.genReal r ω - ((∫ x, cbp.genReal 0 x ∂P) + (r : ℝ) * hcrit.α)) := fun ω ↦ by
    rw [hcrit.controlMean_eq, genReal_def, mul_comm cbp.offspringMean, mul_assoc,
      inv_mul_cancel₀ hcrit.offspringMean_pos.ne', mul_one]
    simp only [genReal_def, Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [h_center_eq]
  have h_diff1 : MemLp (fun ω ↦ cbp.genReal (r + 1) ω -
      cbp.offspringMean * cbp.controlMean (cbp.gen r ω)) 2 P := by
    have heq : (fun ω ↦ cbp.genReal (r + 1) ω -
        cbp.offspringMean * cbp.controlMean (cbp.gen r ω)) =
        fun ω ↦ cbp.genReal (r + 1) ω - (cbp.genReal r ω + hcrit.α) := by
      ext ω
      rw [hcrit.controlMean_eq, genReal_def, mul_comm cbp.offspringMean, mul_assoc,
        inv_mul_cancel₀ hcrit.offspringMean_pos.ne', mul_one]
      simp only [genReal_def]
    rw [heq]
    exact hmem_succ.sub (hmem_r.add (memLp_const _))
  have h_diff2 : MemLp
      (fun ω ↦ cbp.genReal r ω - ((∫ x, cbp.genReal 0 x ∂P) + (r : ℝ) * hcrit.α)) 2 P :=
    hmem_r.sub (memLp_const _)
  have h_sq_expand : ∀ ω,
      ((cbp.genReal (r + 1) ω - cbp.offspringMean * cbp.controlMean (cbp.gen r ω)) +
        (cbp.genReal r ω - ((∫ x, cbp.genReal 0 x ∂P) + (r : ℝ) * hcrit.α))) ^ 2 =
      ((cbp.genReal (r + 1) ω - cbp.offspringMean * cbp.controlMean (cbp.gen r ω)) ^ 2 +
        (cbp.genReal r ω - ((∫ x, cbp.genReal 0 x ∂P) + (r : ℝ) * hcrit.α)) ^ 2) +
        2 * ((cbp.genReal r ω - ((∫ x, cbp.genReal 0 x ∂P) + (r : ℝ) * hcrit.α)) *
          (cbp.genReal (r + 1) ω -
            cbp.offspringMean * cbp.controlMean (cbp.gen r ω))) := fun _ ↦ by ring
  simp_rw [h_sq_expand]
  have hcross_int : Integrable (fun ω ↦
      (cbp.genReal r ω - ((∫ x, cbp.genReal 0 x ∂P) + (r : ℝ) * hcrit.α)) *
        (cbp.genReal (r + 1) ω - cbp.offspringMean * cbp.controlMean (cbp.gen r ω))) P :=
    h_diff2.integrable_mul h_diff1
  have hsum_sq_int : Integrable (fun ω ↦
      (cbp.genReal (r + 1) ω - cbp.offspringMean * cbp.controlMean (cbp.gen r ω)) ^ 2 +
        (cbp.genReal r ω - ((∫ x, cbp.genReal 0 x ∂P) + (r : ℝ) * hcrit.α)) ^ 2) P :=
    h_diff1.integrable_sq.add h_diff2.integrable_sq
  rw [integral_add hsum_sq_int (hcross_int.const_mul 2),
    integral_add h_diff1.integrable_sq h_diff2.integrable_sq, integral_const_mul]
  have h_orth : ∫ ω, (cbp.genReal r ω - ((∫ x, cbp.genReal 0 x ∂P) + (r : ℝ) * hcrit.α)) *
      (cbp.genReal (r + 1) ω - cbp.offspringMean * cbp.controlMean (cbp.gen r ω)) ∂P = 0 := by
    have hmeas_pre : StronglyMeasurable[cbp.natFiltration r]
        (fun ω ↦ cbp.genReal r ω - ((∫ x, cbp.genReal 0 x ∂P) + (r : ℝ) * hcrit.α)) :=
      ((cbp.measurable_genReal_natFiltration r).sub measurable_const).stronglyMeasurable
    have hce_pull := condExp_mul_of_stronglyMeasurable_left hmeas_pre hcross_int
      (h_diff1.integrable one_le_two)
    have hce_zero : P[(fun ω ↦ cbp.genReal (r + 1) ω -
        cbp.offspringMean * cbp.controlMean (cbp.gen r ω)) | cbp.natFiltration r] =ᵐ[P] 0 := by
      have hmeas_ε : Measurable[cbp.natFiltration r] (fun ω ↦ cbp.controlMean (cbp.gen r ω)) :=
        (measurable_from_top : Measurable cbp.controlMean).comp
          (cbp.measurable_gen_natFiltration r)
      have hmeas_g : StronglyMeasurable[cbp.natFiltration r]
          (fun ω ↦ cbp.offspringMean * cbp.controlMean (cbp.gen r ω)) :=
        (measurable_const.mul hmeas_ε).stronglyMeasurable
      have hint_g : Integrable (fun ω ↦ cbp.offspringMean * cbp.controlMean (cbp.gen r ω)) P :=
        (hcrit.integrable_controlMean_of_memLp hmem_r).const_mul _
      filter_upwards [condExp_sub (hmem_succ.integrable one_le_two) hint_g (cbp.natFiltration r),
        hcrit.condExp_genReal_succ r,
        (condExp_of_stronglyMeasurable (cbp.natFiltration.le r) hmeas_g hint_g).eventuallyEq] with
        ω h1 h2 h3
      change P[cbp.genReal (r + 1) -
          (fun ω' ↦ cbp.offspringMean * cbp.controlMean (cbp.gen r ω')) |
          cbp.natFiltration r] ω = 0
      rw [h1, Pi.sub_apply, h2, h3, sub_self]
    rw [← integral_condExp (cbp.natFiltration.le r)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hce_pull, hce_zero] with ω h1 h2
    change P[(fun ω' ↦ cbp.genReal r ω' - ((∫ x, cbp.genReal 0 x ∂P) + (r : ℝ) * hcrit.α)) *
        (fun ω' ↦ cbp.genReal (r + 1) ω' - cbp.offspringMean * cbp.controlMean (cbp.gen r ω')) |
        cbp.natFiltration r] ω = 0
    rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
  rw [h_orth]
  ring

/-- **Proposition 2.1 (quadratic variance bound)**:
$\mathrm{Var}[Z_k] \le k M_1 + \frac{1}{2} M_2 k(k-1) + \mathrm{Var}[Z_0]$ for all $k \ge 0$. -/
theorem exists_quadratic_bound_variance_genReal (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] :
    ∃ (M₁ M₂ : ℝ), 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ∀ k : ℕ,
      variance (cbp.genReal k) P ≤
        (k : ℝ) * M₁ + (1 / 2 : ℝ) * M₂ * (k : ℝ) * ((k : ℝ) - 1) +
          variance (cbp.genReal 0) P := by
  obtain ⟨M₁, M₂, hM₁, hM₂, hlin⟩ := hcrit.exists_linear_bound_integral_condVar
  refine ⟨M₁, M₂, hM₁, hM₂, fun k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ r ih =>
      rw [hcrit.variance_genReal_succ_eq r]
      have hstep := hlin (r + 1) (Nat.le_add_left 1 r)
      simp only [Nat.add_sub_cancel] at hstep
      push_cast
      linarith

/-- **Proposition 2.1 (`\label{momentos}`, first moment)**: $E[Z_k] = O(k)$ as $k \to \infty$. -/
theorem isBigO_integral_genReal (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P] :
    (fun k : ℕ ↦ ∫ ω, cbp.genReal k ω ∂P) =O[atTop] fun k : ℕ ↦ (k : ℝ) := by
  let ez0 : ℝ := ∫ ω, cbp.genReal 0 ω ∂P
  refine IsBigO.of_bound (|ez0| + hcrit.α) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ cbp.genReal_nonneg k _),
    Real.norm_of_nonneg hk_nn, hcrit.integral_genReal_eq k]
  change ez0 + (k : ℝ) * hcrit.α ≤ (|ez0| + hcrit.α) * (k : ℝ)
  have h1 : ez0 ≤ |ez0| * (k : ℝ) :=
    (le_abs_self ez0).trans (le_mul_of_one_le_right (abs_nonneg _) hk_ge_one)
  nlinarith [hcrit.α_pos]

/-- **Proposition 2.1 (`\label{momentos}`, second moment)**: $E[Z_k^2] = O(k^2)$ as
$k \to \infty$. -/
theorem isBigO_integral_genReal_sq (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P] :
    (fun k : ℕ ↦ ∫ ω, (cbp.genReal k ω) ^ 2 ∂P) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ 2 := by
  obtain ⟨M₁, M₂, hM₁, hM₂, hquad⟩ := hcrit.exists_quadratic_bound_variance_genReal
  let ez0 : ℝ := ∫ ω, cbp.genReal 0 ω ∂P
  let v0 : ℝ := variance (cbp.genReal 0) P
  have hv0_nn : 0 ≤ v0 := variance_nonneg _ _
  let C : ℝ := M₁ + (1 / 2 : ℝ) * M₂ + v0 + (|ez0| + hcrit.α) ^ 2
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk2_ge_one : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hmem := hcrit.memLp_genReal k
  have hae_k : AEMeasurable (cbp.genReal k) P := (cbp.measurable_genReal k).aemeasurable
  have hvar := variance_eq_integral hae_k (μ := P)
  have hsq_id : ∀ ω, (cbp.genReal k ω) ^ 2 =
      (cbp.genReal k ω - ∫ x, cbp.genReal k x ∂P) ^ 2 +
        2 * (∫ x, cbp.genReal k x ∂P) * cbp.genReal k ω -
        (∫ x, cbp.genReal k x ∂P) ^ 2 := fun _ ↦ by ring
  have h_e2 : ∫ ω, (cbp.genReal k ω) ^ 2 ∂P =
      variance (cbp.genReal k) P + (∫ ω, cbp.genReal k ω ∂P) ^ 2 := by
    have h12 : Integrable (fun ω ↦ (cbp.genReal k ω - ∫ x, cbp.genReal k x ∂P) ^ 2 +
        2 * (∫ x, cbp.genReal k x ∂P) * cbp.genReal k ω) P :=
      ((hmem.sub (memLp_const _)).integrable_sq).add ((hmem.integrable one_le_two).const_mul _)
    simp_rw [hsq_id]
    rw [integral_sub h12 (integrable_const _),
      integral_add (f := fun ω ↦ (cbp.genReal k ω - ∫ x, cbp.genReal k x ∂P) ^ 2)
        (g := fun ω ↦ 2 * (∫ x, cbp.genReal k x ∂P) * cbp.genReal k ω)
        (hmem.sub (memLp_const _)).integrable_sq
        ((hmem.integrable one_le_two).const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, ← hvar]
    ring
  have h_mean_le : ∫ ω, cbp.genReal k ω ∂P ≤ (|ez0| + hcrit.α) * (k : ℝ) := by
    rw [hcrit.integral_genReal_eq k]
    have h1 : ez0 ≤ |ez0| * (k : ℝ) :=
      (le_abs_self ez0).trans (le_mul_of_one_le_right (abs_nonneg _) hk_ge_one)
    change ez0 + (k : ℝ) * hcrit.α ≤ (|ez0| + hcrit.α) * (k : ℝ)
    nlinarith [hcrit.α_pos]
  have h_mean_nn : 0 ≤ ∫ ω, cbp.genReal k ω ∂P :=
    integral_nonneg fun _ ↦ cbp.genReal_nonneg k _
  have h_var_le : variance (cbp.genReal k) P ≤ (M₁ + (1 / 2 : ℝ) * M₂ + v0) * (k : ℝ) ^ 2 := by
    have hq := hquad k
    have hk_le_k2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hprod_le : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hv0_le : v0 ≤ v0 * (k : ℝ) ^ 2 := le_mul_of_one_le_right hv0_nn hk2_ge_one
    dsimp only [v0] at hv0_le
    nlinarith
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _),
    h_e2]
  have h_mean_sq_le : (∫ ω, cbp.genReal k ω ∂P) ^ 2 ≤ (|ez0| + hcrit.α) ^ 2 * (k : ℝ) ^ 2 := by
    calc (∫ ω, cbp.genReal k ω ∂P) ^ 2
        ≤ ((|ez0| + hcrit.α) * (k : ℝ)) ^ 2 := pow_le_pow_left₀ h_mean_nn h_mean_le 2
      _ = (|ez0| + hcrit.α) ^ 2 * (k : ℝ) ^ 2 := by ring
  dsimp only [C]
  nlinarith

/-- **Formalization note counterexample (`arXiv:2112.09887`, Section 2, Proof of Proposition 2.1,
eq. (6) `\label{varcond}`)**: the source defines
$M_1 = 3\max\{m^{-1}\sigma^2 E[Z_0], C m^2 E[Z_0], m^2\nu^2(0)\}$, which vanishes when $Z_0 = 0$
a.s. and $\nu^2(0) = 0$, whereas for any critical CBP with $m > 0$, $\sigma^2 > 0$, and
$\alpha > 0$, $E[\mathrm{Var}[Z_1 \mid \mathcal{F}_0]] = m^{-1}\sigma^2 (E[Z_0] + \alpha) +
m^2 E[\nu^2(Z_0)] \ge m^{-1}\sigma^2\alpha > 0$. -/
theorem not_source_M1_bound_at_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (cbp : ControlledBranchingProcess Ω P) (_ : IsCriticalCBP cbp),
      ∀ C : ℝ,
        let M₁_source := 3 * max
          (cbp.offspringMean⁻¹ * cbp.offspringVar * ∫ ω, cbp.genReal 0 ω ∂P)
          (max (C * cbp.offspringMean ^ 2 * ∫ ω, cbp.genReal 0 ω ∂P)
            (cbp.offspringMean ^ 2 * cbp.controlVar 0))
        M₁_source <
          ∫ ω, (cbp.genReal 1 ω - cbp.offspringMean * cbp.controlMean (cbp.gen 0 ω)) ^ 2 ∂P := by
  obtain ⟨Ω, mΩ, P, hprob, cbp, ⟨hcrit⟩, hm, hσ, _⟩ := exists_nontrivial_criticalCBP
  let c : (i : CBPIngredientIdx) → CBPIngredientVal i := fun
    | Sum.inl _ => (0 : ℕ)
    | Sum.inr (Sum.inl _) => fun k ↦ k + 1
    | Sum.inr (Sum.inr ()) => (0 : ℕ)
  let f : (i : CBPIngredientIdx) → Ω → CBPIngredientVal i := fun i ω ↦
    match i with
    | Sum.inl (n, j) => cbp.offspring n j ω
    | Sum.inr (Sum.inl _) => fun k ↦ k + 1
    | Sum.inr (Sum.inr ()) => (0 : ℕ)
  have hf_indep : iIndepFun (β := CBPIngredientVal) f P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s S hS
    by_cases h_empty : ∃ i ∈ s, (∀ p, i ≠ Sum.inl p) ∧ c i ∉ S i
    · obtain ⟨i₀, hi₀s, hi₀_nr, hi₀_not⟩ := h_empty
      have hpre : f i₀ ⁻¹' S i₀ = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rcases i₀ with ⟨n, j⟩ | ⟨n | ⟨⟩⟩
        · exact absurd rfl (hi₀_nr (n, j))
        · exact hi₀_not
        · exact hi₀_not
      have hinter : (⋂ i ∈ s, f i ⁻¹' S i) = ∅ :=
        Set.eq_empty_of_subset_empty fun ω hω ↦ by
          have := Set.mem_iInter₂.mp hω i₀ hi₀s
          rwa [hpre] at this
      rw [hinter, measure_empty, Finset.prod_eq_zero hi₀s (by rw [hpre, measure_empty])]
    · push Not at h_empty
      have huniv : ∀ i ∈ s, (∀ p, i ≠ Sum.inl p) → f i ⁻¹' S i = Set.univ := by
        intro i his hi_nr
        have hci := h_empty i his hi_nr
        ext ω
        simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        rcases i with ⟨n, j⟩ | ⟨n | ⟨⟩⟩
        · exact absurd rfl (hi_nr (n, j))
        · exact hci
        · exact hci
      let pL : CBPIngredientIdx → Prop := fun x ↦ ∃ p, x = Sum.inl p
      let : DecidablePred pL := Classical.decPred pL
      let sL := s.filter pL
      have hinter_eq : (⋂ i ∈ s, f i ⁻¹' S i) = ⋂ i ∈ sL, f i ⁻¹' S i := by
        ext ω; simp only [sL, pL, Finset.mem_filter, Set.mem_iInter, and_imp]
        refine ⟨fun h i his _ ↦ h i his, fun h i his ↦ ?_⟩
        rcases i with ⟨n, j⟩ | idx
        · exact h (Sum.inl (n, j)) his ⟨(n, j), rfl⟩
        · rw [huniv (Sum.inr idx) his (by intro p; simp)]
          trivial
      have hprod_eq : ∏ i ∈ s, P (f i ⁻¹' S i) = ∏ i ∈ sL, P (f i ⁻¹' S i) := by
        rw [← Finset.prod_filter_mul_prod_filter_not s pL]
        have h1 : ∏ i ∈ s.filter (fun x ↦ ¬pL x), P (f i ⁻¹' S i) = 1 := by
          refine Finset.prod_eq_one fun i hi ↦ ?_
          rw [Finset.mem_filter] at hi
          rw [huniv i hi.1 (fun p hp ↦ hi.2 ⟨p, hp⟩), measure_univ]
        rw [h1, mul_one]
      rw [hinter_eq, hprod_eq]
      have hcbp := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp cbp.iIndep) sL
        (fun i hi ↦ hS i (Finset.mem_of_mem_filter i hi))
      have h_eq_pre : ∀ i ∈ sL, f i ⁻¹' S i = cbp.ingredient i ⁻¹' S i := by
        intro i hi
        rcases i with ⟨n, j⟩ | idx
        · rfl
        · simp [sL, pL] at hi
      have h_inter_cbp : (⋂ i ∈ sL, f i ⁻¹' S i) = ⋂ i ∈ sL, cbp.ingredient i ⁻¹' S i :=
        Set.iInter₂_congr h_eq_pre
      have h_prod_cbp : ∏ i ∈ sL, P (f i ⁻¹' S i) = ∏ i ∈ sL, P (cbp.ingredient i ⁻¹' S i) :=
        Finset.prod_congr rfl fun i hi ↦ congrArg P (h_eq_pre i hi)
      rw [h_inter_cbp, h_prod_cbp]
      exact hcbp
  let cbp₀ : ControlledBranchingProcess Ω P :=
    { offspring := cbp.offspring
      control := fun _ k _ ↦ k + 1
      initPop := fun _ ↦ 0
      measurable_offspring := cbp.measurable_offspring
      measurable_control := fun _ _ ↦ measurable_const
      measurable_initPop := measurable_const
      iIndep := hf_indep
      identDistrib_offspring := cbp.identDistrib_offspring
      identDistrib_control := fun _ _ ↦ IdentDistrib.refl measurable_const.aemeasurable
      memLp_offspring := cbp.memLp_offspring
      memLp_control := fun k ↦ memLp_const ((k + 1 : ℕ) : ℝ)
      memLp_initPop := by simp }
  have hm₀ : cbp₀.offspringMean = 1 := hm
  have hσ₀ : cbp₀.offspringVar = 1 := hσ
  have hε₀ : ∀ k : ℕ, cbp₀.controlMean k = (k : ℝ) + 1 := fun k ↦ by
    simp [controlMean, cbp₀]
  have hν₀ : ∀ k : ℕ, cbp₀.controlVar k = 0 := fun k ↦ by
    simp [controlVar, cbp₀, variance_eq_integral measurable_const.aemeasurable]
  have hcrit₀ : IsCriticalCBP cbp₀ :=
    { α := 1
      α_pos := zero_lt_one
      meanGrowthRate_eq := fun k hk ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
        simp only [meanGrowthRate, hm₀, hε₀ k]
        rw [one_mul, add_mul, mul_inv_cancel₀ hk_pos.ne', mul_one]
        ring
      controlMean_zero := by rw [hε₀ 0, hm₀]; norm_num
      β := 0
      β_lt_one := zero_lt_one
      controlVar_isBigO := IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ by
        simp [hν₀ k]) }
  refine ⟨Ω, mΩ, P, hprob, cbp₀, hcrit₀, fun C ↦ ?_⟩
  have hce := integral_condExp (μ := P) (m := cbp₀.natFiltration 0)
    (f := fun ω ↦ (cbp₀.genReal 1 ω - cbp₀.offspringMean * cbp₀.controlMean (cbp₀.gen 0 ω)) ^ 2)
    (cbp₀.natFiltration.le 0)
  rw [← hce, integral_congr_ae (hcrit₀.condExp_sq_sub_condExp_genReal_succ 0)]
  have hint_ε := hcrit₀.integrable_controlMean_of_memLp (hcrit₀.memLp_genReal 0)
  have hint_ν := hcrit₀.integrable_controlVar_of_memLp (hcrit₀.memLp_genReal 0)
  rw [integral_add (hint_ε.const_mul _) (hint_ν.const_mul _), integral_const_mul,
    integral_const_mul]
  have h_ε_pos : 0 < ∫ ω, cbp₀.controlMean (cbp₀.gen 0 ω) ∂P := by
    have heq : (fun ω ↦ cbp₀.controlMean (cbp₀.gen 0 ω)) =
        fun ω ↦ (cbp₀.genReal 0 ω + hcrit₀.α) * cbp₀.offspringMean⁻¹ := by
      ext ω; rw [hcrit₀.controlMean_eq, genReal_def]
    rw [heq, integral_mul_const,
      integral_add ((hcrit₀.memLp_genReal 0).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    have h0 : 0 ≤ ∫ ω, cbp₀.genReal 0 ω ∂P :=
      integral_nonneg (f := cbp₀.genReal 0) fun ω ↦ cbp₀.genReal_nonneg 0 ω
    exact mul_pos (by linarith [hcrit₀.α_pos]) (inv_pos.mpr hcrit₀.offspringMean_pos)
  have h_ν_nn : 0 ≤ ∫ ω, cbp₀.controlVar (cbp₀.gen 0 ω) ∂P :=
    integral_nonneg (f := fun ω ↦ cbp₀.controlVar (cbp₀.gen 0 ω)) fun ω ↦ cbp₀.controlVar_nonneg _
  have h_rhs_pos : 0 < cbp₀.offspringVar * ∫ ω, cbp₀.controlMean (cbp₀.gen 0 ω) ∂P +
      cbp₀.offspringMean ^ 2 * ∫ ω, cbp₀.controlVar (cbp₀.gen 0 ω) ∂P := by
    nlinarith [sq_nonneg cbp₀.offspringMean, hσ₀]
  have hz0 : ∫ ω, cbp₀.genReal 0 ω ∂P = 0 := by
    simp [cbp₀, genReal_def]
  have hν0 : cbp₀.controlVar 0 = 0 := hν₀ 0
  dsimp only
  rw [hz0, hν0, mul_zero, mul_zero, mul_zero, max_self, max_self, mul_zero]
  exact h_rhs_pos

end IsCriticalCBP

end Papers.arxiv_2112_09887
