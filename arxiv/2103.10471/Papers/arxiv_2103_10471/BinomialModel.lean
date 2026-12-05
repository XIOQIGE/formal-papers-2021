module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emad-Eldin AA Aly, Nadjib Bouzar,
   "Stationary underdispersed INAR(1) models based on the backward approach",
   arXiv:2103.10471 (v1), https://arxiv.org/abs/2103.10471. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10471.BernoulliModel

import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Stationary INAR(1) Model with Binomial($m, p$) Innovations (Section 5)

Formalization of Section 5 (`main.tex` lines 839–1022) of Emad-Eldin A. A. Aly and Nadjib Bouzar,
*Stationary underdispersed INAR(1) models based on the backward approach* (`arXiv:2103.10471v1`),
under standard Lean axioms.

## Main declarations

- **Theorem 6 (`\label{pmf_Bin}`, `\label{Bin1}`, `\label{Bin2}`, `\label{pcpd_3}`)**:
  `backwardStationaryLaw_binomial_eq_convolutionPower`,
  `backwardStationaryLaw_binomial_real_singleton`,
  `integrableExpSet_id_map_cast_backwardStationaryLaw_binomial`,
  `pgf_backwardStationaryLaw_binomial_eq_pow`,
  `pgf_backwardStationaryLaw_binomial_eq_pow_one_add_tsum`,
  `pgf_backwardStationaryLaw_binomial_eq_exp_neg_mul_bernLogPGF`,
  `pgf_backwardStationaryLaw_binomial_eq_exp`, `isPCPD_backwardStationaryLaw_binomial`,
  `isPCPD_backwardStationaryLaw_binomial_printed_counterexample`.
- **Properties (`\label{TranBin}`–`\label{cum_Bin}`)**:
  `inar1Kernel_binomial_real_singleton_of_lt`, `inar1Kernel_binomial_real_singleton_sum`,
  `inar1Kernel_binomial_real_singleton`, `inar1Kernel_binomial_real_singleton_of_le`,
  `inar1Kernel_binomial_pow_apply`, `pgf_inar1Kernel_binomial_pow_apply`,
  `countMean_backwardStationaryLaw_binomial`, `countVariance_backwardStationaryLaw_binomial`,
  `dispersionIndex_backwardStationaryLaw_binomial`,
  `isUnderdispersed_backwardStationaryLaw_binomial`, `analyticOnNhd_bernLogPGF`,
  `iteratedDeriv_bernLogPGF`, `iteratedDeriv_bernLogPGF_one`,
  `iteratedDeriv_pgf_backwardStationaryLaw_binomial_rec`,
  `factorialMoment_backwardStationaryLaw_binomial_rec`,
  `factorialMoment_backwardStationaryLaw_binomial_r_one`,
  `factorialMoment_backwardStationaryLaw_binomial_r_two`,
  `moment_backwardStationaryLaw_binomial`,
  `hasSum_log_pgf_one_add_backwardStationaryLaw_binomial`,
  `factorialCumulant_backwardStationaryLaw_binomial`,
  `countCumulant_backwardStationaryLaw_binomial`,
  `countCumulant_backwardStationaryLaw_binomial_range`.

## Source correspondence

- `main.tex` (`arXiv:2103.10471v1`, Section 5, lines 839–1022):
  - Theorem 6 (`\label{pmf_Bin}`, `\label{Bin1}`, `\label{Bin2}`, `\label{pcpd_3}`, lines
    845–886).
  - Transitions, conditional law, and moments (`\label{TranBin}`, lines 888–917).
  - Derivative recursions and cumulants (`\label{log_Bern}`, `\label{derive_phi}`,
    `\label{phi at 1}`, `\label{derive_varphi}`, `\label{fact_mom_Bin}`, `\label{facmom_Bin}`,
    `\label{fact_cum_Bin}`, `\label{cum_Bin}`, lines 919–1022).

## Formalization notes

- `\label{pcpd_3}` (`main.tex` lines 879–881): printed $a_n(p, \alpha)$ divides by
  $\lambda = m \sum_{n=1}^\infty p^n/(n(1 - \alpha^n))$ without the numerator factor $m$, so
  $\sum_{n=1}^\infty a_n = 1/m \ne 1$ for $m \ge 2$ (disproved at $m = 2$ by
  `isPCPD_backwardStationaryLaw_binomial_printed_counterexample` and repaired in
  `isPCPD_backwardStationaryLaw_binomial`).
- `\label{TranBin}` (line 894) writes $\overline{p}^{m-k}$, which for $m < k \le l + m$ denotes the
  integer power $(1 - p)^{(m : \mathbb{Z}) - (k : \mathbb{Z})}$.
- `\label{cum_Bin}` (line 1019) starts the printed sum at $j = 0$, where $S(r, 0) = 0$ for
  $r \ge 1$ makes the $j = 0$ term vanish.
- Lines 919 and 929 write $(\mu_{[r]}, n \ge 1)$ for $r \ge 1$; line 947 writes
  $\sum_{n=0}^\infty$ for $\sum_{n=1}^\infty$; line 1003 has a stray period before `(1 - α^r)`.
-/

public section

namespace Papers.arxiv_2103_10471

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### Stationary Binomial($m, p$) INAR(1) model: Theorem 6 and properties (Section 5) -/

section BinomialModel

/-- **Theorem 6(1)** (`\label{pmf_Bin}` measure equality): the stationary `Binomial(m, p)` INAR(1)
law is the $m$-fold convolution power of the stationary `Bernoulli(p)` INAR(1) law. -/
theorem backwardStationaryLaw_binomial_eq_convolutionPower (m : ℕ) {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩) =
      (backwardStationaryLaw α
        (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)).convolutionPower m := by
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  have _ : IsProbabilityMeasure (backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp⟩)) :=
    isProbabilityMeasure_backwardStationaryLaw hα0 hα1 _ (integrable_binomial _)
  have _ : IsProbabilityMeasure (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp⟩)) :=
    isProbabilityMeasure_backwardStationaryLaw hα0 hα1 _ (integrable_binomial _)
  obtain ⟨_, hunif1, _, _⟩ := theorem_1_backwardStationaryLaw hα0 hα1
    (ProbabilityTheory.binomial 1 ⟨p, hp⟩) (integrable_binomial _)
  obtain ⟨_, hunifm, _, _⟩ := theorem_1_backwardStationaryLaw hα0 hα1
    (ProbabilityTheory.binomial m ⟨p, hp⟩) (integrable_binomial _)
  refine measure_eq_of_pgf_eqOn fun z hz ↦ ?_
  have hz_Icc : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨hz.1.le, hz.2.le⟩
  have hz1 : |z| ≤ 1 := abs_le.mpr hz_Icc
  have ht1 := (hunif1.tendsto_at hz_Icc).pow m
  have htm := hunifm.tendsto_at hz_Icc
  have hpow_eq : ∀ k : ℕ, pgf id (kStepInnovationLaw α (ProbabilityTheory.binomial m ⟨p, hp⟩) k) z =
      (pgf id (kStepInnovationLaw α (ProbabilityTheory.binomial 1 ⟨p, hp⟩) k) z) ^ m := fun k ↦ by
    have _ : IsProbabilityMeasure (kempPoissonianBinomialMeasure k α p) :=
      isProbabilityMeasure_kempPoissonianBinomialMeasure k hα hp
    rw [kStepInnovationLaw_binomial m hα hp k, kStepInnovationLaw_binomial_one hα hp k,
      Measure.pgf_convolutionPower_of_abs_le_one _ m hz1]
  simp_rw [hpow_eq] at htm
  rw [Measure.pgf_convolutionPower_of_abs_le_one _ m hz1]
  exact tendsto_nhds_unique htm ht1

/-- **Theorem 6(1)** (`\label{pmf_Bin}` PMF): singleton masses of `ν_Bin` equal those of
`ν_Bern ∗^[m]`. -/
theorem backwardStationaryLaw_binomial_real_singleton (m : ℕ) {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) :
    (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)).real {r} =
      ((backwardStationaryLaw α
        (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)).convolutionPower m).real {r} := by
  rw [backwardStationaryLaw_binomial_eq_convolutionPower m hα0 hα1 hp0 hp1]

/-- Global exponential integrability of the real cast of
`backwardStationaryLaw α (binomial m ⟨p, hp⟩)`:
`integrableExpSet id (ν_Bin.map Nat.cast) = Set.univ`. -/
@[simp, grind =]
theorem integrableExpSet_id_map_cast_backwardStationaryLaw_binomial (m : ℕ) {α p : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    integrableExpSet id ((backwardStationaryLaw α
      (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)).map (Nat.cast : ℕ → ℝ)) = Set.univ := by
  rw [backwardStationaryLaw_binomial_eq_convolutionPower m hα0 hα1 hp0 hp1]
  let ν1 := backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)
  have _ : IsProbabilityMeasure ν1 :=
    isProbabilityMeasure_backwardStationaryLaw hα0 hα1 _ (integrable_binomial _)
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true, id_eq]
  rw [(MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff]
  have h1 : Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) ν1 := by
    have ht_mem : t ∈ integrableExpSet id (ν1.map (Nat.cast : ℕ → ℝ)) := by
      rw [integrableExpSet_id_map_cast_backwardStationaryLaw_binomial_one hα0 hα1 hp0 hp1]; trivial
    simpa [integrableExpSet, Function.comp_def] using
      (integrable_map_measure (f := (Nat.cast : ℕ → ℝ)) (by fun_prop) (by fun_prop)).1 ht_mem
  induction m with
  | zero => rw [Measure.convolutionPower_zero]; exact integrable_dirac (by simp)
  | succ m ih =>
    have _ : IsProbabilityMeasure (ν1.convolutionPower m) := inferInstance
    rw [Measure.convolutionPower_succ, Measure.conv,
      integrable_map_measure .of_discrete .of_discrete]
    have heq : (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) ∘ (fun q : ℕ × ℕ ↦ q.1 + q.2) =
        fun q : ℕ × ℕ ↦ Real.exp (t * (q.1 : ℝ)) * Real.exp (t * (q.2 : ℝ)) := by
      ext ⟨a, b⟩; simp [mul_add, Real.exp_add]
    exact (heq ▸ ih.mul_prod h1 :
      Integrable ((fun k : ℕ ↦ Real.exp (t * (k : ℝ))) ∘ (fun q : ℕ × ℕ ↦ q.1 + q.2))
        ((ν1.convolutionPower m).prod ν1))

/-- **Theorem 6(2)** (`\label{Bin1}` power form): `pgf id ν_Bin z = (pgf id ν_Bern z) ^ m` for
all `z : ℝ`. -/
theorem pgf_backwardStationaryLaw_binomial_eq_pow (m : ℕ) {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (z : ℝ) :
    pgf id (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) z =
      (pgf id (backwardStationaryLaw α
        (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) z) ^ m := by
  let ν1 := backwardStationaryLaw α (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)
  let νm := backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)
  have _ : IsProbabilityMeasure ν1 :=
    isProbabilityMeasure_backwardStationaryLaw hα0 hα1 _ (integrable_binomial _)
  have _ : IsProbabilityMeasure νm :=
    isProbabilityMeasure_backwardStationaryLaw hα0 hα1 _ (integrable_binomial _)
  have han1 := analyticOnNhd_pgf_of_integrableExpSet_eq_univ
    (integrableExpSet_id_map_cast_backwardStationaryLaw_binomial_one hα0 hα1 hp0 hp1)
  have hanm := analyticOnNhd_pgf_of_integrableExpSet_eq_univ
    (integrableExpSet_id_map_cast_backwardStationaryLaw_binomial m hα0 hα1 hp0 hp1)
  have hev : pgf id νm =ᶠ[𝓝 (0 : ℝ)] fun w ↦ (pgf id ν1 w) ^ m := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (-1) 1)]
      with w hw
    dsimp only [νm, ν1]
    rw [backwardStationaryLaw_binomial_eq_convolutionPower m hα0 hα1 hp0 hp1,
      Measure.pgf_convolutionPower_of_abs_le_one _ m (abs_le.mpr ⟨hw.1.le, hw.2.le⟩)]
  exact congrFun (hanm.eq_of_eventuallyEq (han1.pow m) hev) z

/-- **Theorem 6(2)** (`\label{Bin1}` series form): valid for all `z : ℝ`. -/
theorem pgf_backwardStationaryLaw_binomial_eq_pow_one_add_tsum (m : ℕ) {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) (z : ℝ) :
    pgf id (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) z =
      (1 + ∑' n : ℕ, p ^ (n + 1) * (z - 1) ^ (n + 1) * α ^ ((n + 1).choose 2) /
        ∏ l ∈ Finset.Icc 1 (n + 1), (1 - α ^ l)) ^ m := by
  rw [pgf_backwardStationaryLaw_binomial_eq_pow m hα0 hα1 hp0 hp1 z,
    pgf_backwardStationaryLaw_binomial_one_eq_one_add_tsum hα0 hα1 hp0 hp1 z]

/-- **Theorem 6(2)** (`\label{Bin2}` via `bernLogPGF`):
`pgf id ν_Bin z = exp (-m * bernLogPGF α p z)` for `|1 - z| < p⁻¹`. -/
theorem pgf_backwardStationaryLaw_binomial_eq_exp_neg_mul_bernLogPGF (m : ℕ) {α p : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) {z : ℝ} (hz : |1 - z| < p⁻¹) :
    pgf id (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) z =
      Real.exp (-(m : ℝ) * bernLogPGF α p z) := by
  rw [pgf_backwardStationaryLaw_binomial_eq_pow m hα0 hα1 hp0 hp1 z,
    pgf_backwardStationaryLaw_binomial_one_eq_exp_neg_bernLogPGF hα0 hα1 hp0 hp1 hz,
    ← Real.exp_nat_mul]
  congr 1; ring

/-- **Theorem 6(2)** (`\label{Bin2}`): explicit exponential representation for `z ∈ [0, 1]`. -/
theorem pgf_backwardStationaryLaw_binomial_eq_exp (m : ℕ) {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    pgf id (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) z =
      Real.exp (-(m : ℝ) * ∑' n : ℕ, (p ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (1 - α ^ (n + 1)))) *
        (1 - z) ^ (n + 1)) := by
  have hz_abs : |1 - z| < p⁻¹ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]
    exact (by linarith [hz.1] : 1 - z ≤ 1).trans_lt ((one_lt_inv₀ hp0).mpr hp1)
  rw [pgf_backwardStationaryLaw_binomial_eq_exp_neg_mul_bernLogPGF m hα0 hα1 hp0 hp1 hz_abs,
    bernLogPGF_def]

/-- **Theorem 6(3)** (`\label{pcpd_3}`): when `1 ≤ m` and `p < 1 / 2`, the stationary
`Binomial(m, p)` INAR(1) law is `PCPD(m * bernPCPDLam α p, bernPCPDWeight α p)`. -/
theorem isPCPD_backwardStationaryLaw_binomial {m : ℕ} (hm : 1 ≤ m) {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    IsPCPD (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, by linarith⟩))
      ((m : ℝ) * bernPCPDLam α p) (bernPCPDWeight α p) := by
  obtain ⟨hlam, habs, hhas, hpgf⟩ :=
    isPCPD_backwardStationaryLaw_binomial_one hα0 hα1 hp0 hp_half
  refine ⟨mul_pos (Nat.cast_pos.mpr hm) hlam, habs, hhas, fun z hz ↦ ?_⟩
  rw [pgf_backwardStationaryLaw_binomial_eq_pow m hα0 hα1 hp0 (by linarith) z, hpgf z hz,
    ← Real.exp_nat_mul]
  congr 1; ring

/-- Counterexample (`main.tex` lines 879–881, `\label{pcpd_3}`) at `m = 2`, `α = 1 / 2`,
`p = 1 / 4`: dividing `a_n` by `λ = 2 * bernPCPDLam (1 / 2) (1 / 4)` without the numerator factor
`m = 2` causes the weights to sum to `1 / 2 ≠ 1` and fail `IsPCPD`. -/
theorem isPCPD_backwardStationaryLaw_binomial_printed_counterexample :
    let ν := backwardStationaryLaw (1 / 2)
      (ProbabilityTheory.binomial 2 ⟨1 / 4, by norm_num, by norm_num⟩)
    let lam : ℝ := (2 : ℝ) * ∑' n : ℕ,
      (1 / 4 : ℝ) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (1 - (1 / 2 : ℝ) ^ (n + 1)))
    let a : ℕ → ℝ := fun n ↦ ((-1 : ℝ) ^ (n + 1) / lam) *
      ∑' m : ℕ, ((n + m).choose n : ℝ) *
        ((1 / 4 : ℝ) ^ (n + m) / (((n + m : ℕ) : ℝ) * (1 - (1 / 2 : ℝ) ^ (n + m))))
    ¬ HasSum (fun k : ℕ ↦ a (k + 1)) 1 ∧ ¬ IsPCPD ν lam a := by
  intro ν lam a
  have hlam : lam = 2 * bernPCPDLam (1 / 2) (1 / 4) := by rw [bernPCPDLam_def]
  have ha_eq : ∀ k : ℕ, a (k + 1) = (1 / 2 : ℝ) * bernPCPDWeight (1 / 2) (1 / 4) (k + 1) := by
    intro k
    dsimp only [a]
    rw [hlam, bernPCPDWeight_succ]
    ring
  obtain ⟨_, _, hhas, _⟩ := isPCPD_backwardStationaryLaw_binomial_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  have hhalf : HasSum (fun k : ℕ ↦ a (k + 1)) (1 / 2) := by
    simpa [ha_eq, mul_one] using hhas.mul_left (1 / 2 : ℝ)
  have hnot : ¬ HasSum (fun k : ℕ ↦ a (k + 1)) 1 := fun h1 ↦ by
    have h := hhalf.unique h1
    norm_num at h
  exact ⟨hnot, fun hpcpd ↦ hnot ((isPCPD_iff ν lam a).mp hpcpd).2.2.1⟩

/-! #### Additional properties of the stationary Binomial($m, p$) INAR(1) model -/

/-- Vanishing of the 1-step transition probability for `l + m < k` (Section 5). -/
theorem inar1Kernel_binomial_real_singleton_of_lt (m : ℕ) {α p : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {l k : ℕ} (hlmk : l + m < k) :
    (inar1Kernel α (ProbabilityTheory.binomial m ⟨p, hp⟩) l).real {k} = 0 := by
  rw [inar1Kernel_real_singleton hα _ l k]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjl : j ≤ l := (Finset.mem_Iic.mp hj).trans (min_le_left l k)
  rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (by omega : m < k - j)]; simp

/-- Division-free 1-step transition probability formula for `Binomial(m, p)` innovations, valid
for all `l, k : ℕ`. -/
theorem inar1Kernel_binomial_real_singleton_sum (m : ℕ) {α p : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (l k : ℕ) :
    (inar1Kernel α (ProbabilityTheory.binomial m ⟨p, hp⟩) l).real {k} =
      ∑ j ∈ Finset.Icc (k - m) (min l k),
        (l.choose j : ℝ) * (m.choose (k - j) : ℝ) * α ^ j * (1 - α) ^ (l - j) *
          p ^ (k - j) * (1 - p) ^ (m - (k - j)) := by
  rw [inar1Kernel_real_singleton hα _ l k]
  have hsub : Finset.Icc (k - m) (min l k) ⊆ Finset.Iic (min l k) := fun j hj ↦
    Finset.mem_Iic.mpr (Finset.mem_Icc.mp hj).2
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [binomial_real_singleton]; ring
  · intro j hj hnot
    rw [Finset.mem_Iic] at hj; rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (by omega : m < k - j)]; simp
    · exact absurd hj (not_le_of_gt hgt)

/-- **1-step transition probability (`\label{TranBin}`, line 894)**: exact formula for
`P(X_t = k | X_{t-1} = l)` with `Binomial(m, p)` innovations (using integer power `(m : ℤ) - k`
so `m < k ≤ l + m` is handled faithfully). -/
theorem inar1Kernel_binomial_real_singleton (m : ℕ) {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (l k : ℕ) :
    (inar1Kernel α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩) l).real {k} =
      p ^ k * (1 - p) ^ ((m : ℤ) - (k : ℤ)) * (1 - α) ^ l *
        ∑ j ∈ Finset.Icc (k - m) (min l k),
          (l.choose j : ℝ) * (m.choose (k - j) : ℝ) *
            (α * (1 - p) / (p * (1 - α))) ^ j := by
  rw [inar1Kernel_binomial_real_singleton_sum m ⟨hα0.le, hα1.le⟩ ⟨hp0.le, hp1.le⟩ l k,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj_km, hj_min⟩ := Finset.mem_Icc.mp hj
  have hjl : j ≤ l := hj_min.trans (min_le_left l k)
  have hjk : j ≤ k := hj_min.trans (min_le_right l k)
  have hkj_m : k - j ≤ m := by omega
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hp_z : p ^ k * (p ^ j)⁻¹ = p ^ (k - j) := by
    rw [← zpow_natCast p k, ← zpow_natCast p j, ← zpow_neg, ← zpow_add₀ hp0.ne',
      show (k : ℤ) + -(j : ℤ) = ((k - j : ℕ) : ℤ) by omega, zpow_natCast]
  have h1α_z : (1 - α) ^ l * ((1 - α) ^ j)⁻¹ = (1 - α) ^ (l - j) := by
    rw [← zpow_natCast (1 - α) l, ← zpow_natCast (1 - α) j, ← zpow_neg, ← zpow_add₀ h1α,
      show (l : ℤ) + -(j : ℤ) = ((l - j : ℕ) : ℤ) by omega, zpow_natCast]
  have h1p_z : (1 - p) ^ ((m : ℤ) - (k : ℤ)) * (1 - p) ^ j = (1 - p) ^ (m - (k - j)) := by
    rw [← zpow_natCast (1 - p) j, ← zpow_add₀ h1p,
      show (m : ℤ) - (k : ℤ) + (j : ℤ) = ((m - (k - j) : ℕ) : ℤ) by omega, zpow_natCast]
  rw [div_pow, mul_pow, mul_pow, div_eq_mul_inv, mul_inv]
  symm
  calc p ^ k * (1 - p) ^ ((m : ℤ) - (k : ℤ)) * (1 - α) ^ l *
        ((l.choose j : ℝ) * (m.choose (k - j) : ℝ) *
          (α ^ j * (1 - p) ^ j * ((p ^ j)⁻¹ * ((1 - α) ^ j)⁻¹)))
      = (l.choose j : ℝ) * (m.choose (k - j) : ℝ) * α ^ j *
          ((1 - α) ^ l * ((1 - α) ^ j)⁻¹) * (p ^ k * (p ^ j)⁻¹) *
          ((1 - p) ^ ((m : ℤ) - (k : ℤ)) * (1 - p) ^ j) := by ring
    _ = (l.choose j : ℝ) * (m.choose (k - j) : ℝ) * α ^ j * (1 - α) ^ (l - j) *
          p ^ (k - j) * (1 - p) ^ (m - (k - j)) := by rw [h1α_z, hp_z, h1p_z]

/-- Specialization of `\label{TranBin}` for `k ≤ m`, using natural-number exponent `m - k`. -/
theorem inar1Kernel_binomial_real_singleton_of_le (m : ℕ) {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (l : ℕ) {k : ℕ} (hkm : k ≤ m) :
    (inar1Kernel α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩) l).real {k} =
      p ^ k * (1 - p) ^ (m - k) * (1 - α) ^ l *
        ∑ j ∈ Finset.Icc 0 (min l k),
          (l.choose j : ℝ) * (m.choose (k - j) : ℝ) *
            (α * (1 - p) / (p * (1 - α))) ^ j := by
  rw [inar1Kernel_binomial_real_singleton m hα0 hα1 hp0 hp1 l k,
    show k - m = 0 by omega, show (m : ℤ) - (k : ℤ) = ((m - k : ℕ) : ℤ) by omega, zpow_natCast]

/-- $k$-step conditional distribution of the `Binomial(m, p)` INAR(1) chain given `X_t = n`
(Section 5, lines 906–909). -/
theorem inar1Kernel_binomial_pow_apply (m : ℕ) {α p : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (k n : ℕ) :
    ((inar1Kernel α (ProbabilityTheory.binomial m ⟨p, hp⟩)) ^ k) n =
      (binomialThinKernel (α ^ k) n) ∗
        (kempPoissonianBinomialMeasure k α p).convolutionPower m := by
  rw [inar1Kernel_pow_apply hα _ k n, kStepInnovationLaw_binomial m hα hp k]

/-- $k$-step conditional PGF of the `Binomial(m, p)` INAR(1) chain given `X_t = n`
(Section 5, lines 903–905). -/
theorem pgf_inar1Kernel_binomial_pow_apply (m : ℕ) {α p : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (k n : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    pgf id (((inar1Kernel α (ProbabilityTheory.binomial m ⟨p, hp⟩)) ^ k) n) z =
      (1 - α ^ k + α ^ k * z) ^ n *
        (∏ i ∈ Finset.range k, (1 - p * α ^ i * (1 - z))) ^ m := by
  rw [pgf_inar1Kernel_pow_apply hα _ k n hz]
  congr 1; rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [pgf_binomial]; dsimp only; congr 1; ring

/-- Mean of the stationary `Binomial(m, p)` INAR(1) law (Section 5, line 914):
`μ_X = m p / (1 - α)`. -/
theorem countMean_backwardStationaryLaw_binomial (m : ℕ) {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    countMean (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) =
      (m : ℝ) * p / (1 - α) := by
  rw [(remark_3_mean_variance_underdispersed hα0 hα1 _ (integrable_binomial _)).1,
    countMean_binomial m ⟨hp0.le, hp1.le⟩]

/-- Variance of the stationary `Binomial(m, p)` INAR(1) law (Section 5, line 914):
`σ_X^2 = m p (1 + α - p) / (1 - α^2)`. -/
theorem countVariance_backwardStationaryLaw_binomial (m : ℕ) {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    countVariance (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) =
      (m : ℝ) * p * (1 + α - p) / (1 - α ^ 2) := by
  rw [(remark_3_mean_variance_underdispersed hα0 hα1 _ (integrable_binomial _)).2.1,
    countVariance_binomial m ⟨hp0.le, hp1.le⟩, countMean_binomial m ⟨hp0.le, hp1.le⟩]
  ring_nf

/-- Dispersion index of the stationary `Binomial(m, p)` INAR(1) law for `1 ≤ m` (line 915):
`I_X = 1 - p / (1 + α)`. -/
theorem dispersionIndex_backwardStationaryLaw_binomial {m : ℕ} (hm : 1 ≤ m) {α p : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    dispersionIndex (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) =
      1 - p / (1 + α) := by
  rw [dispersionIndex_def, countVariance_backwardStationaryLaw_binomial m hα0 hα1 hp0 hp1,
    countMean_backwardStationaryLaw_binomial m hα0 hα1 hp0 hp1]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have h1pα : 1 + α ≠ 0 := by linarith
  rw [show 1 - α ^ 2 = (1 - α) * (1 + α) by ring]; field_simp

/-- Strict underdispersion of the stationary `Binomial(m, p)` INAR(1) law for `1 ≤ m` (line 917). -/
theorem isUnderdispersed_backwardStationaryLaw_binomial {m : ℕ} (hm : 1 ≤ m) {α p : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    IsUnderdispersed
      (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) :=
  (remark_3_mean_variance_underdispersed hα0 hα1 _ (integrable_binomial _)).2.2.mpr
    (isUnderdispersed_binomial hm hp0 hp1)

private noncomputable def bernLogPGFCoeff (α p : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else p ^ n / ((n : ℝ) * (1 - α ^ n))

private lemma le_radius_bernLogPGFCoeff {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p) :
    ENNReal.ofReal p⁻¹ ≤ (FormalMultilinearSeries.ofScalars ℝ (bernLogPGFCoeff α p)).radius := by
  set S := FormalMultilinearSeries.ofScalars ℝ (bernLogPGFCoeff α p)
  rcases eq_or_ne S.radius ⊤ with htop | hne
  · rw [htop]; exact le_top
  · rw [ENNReal.ofReal_le_iff_le_toReal hne]
    by_contra hlt
    push Not at hlt
    have hR_nn : 0 ≤ S.radius.toReal := ENNReal.toReal_nonneg
    have hr_nn : 0 ≤ (S.radius.toReal + p⁻¹) / 2 := by positivity
    let r_mid : ℝ≥0 := ⟨(S.radius.toReal + p⁻¹) / 2, hr_nn⟩
    have hr_coe : (r_mid : ℝ) = (S.radius.toReal + p⁻¹) / 2 := rfl
    have hr_lt : (r_mid : ℝ) < p⁻¹ := by rw [hr_coe]; linarith
    have hr_gt : S.radius.toReal < (r_mid : ℝ) := by rw [hr_coe]; linarith
    have hr_pos : 0 < (r_mid : ℝ) := by rw [hr_coe]; linarith [inv_pos.mpr hp0]
    have hrad_mid : (r_mid : ℝ≥0∞) ≤ S.radius := by
      refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
      have hr' := summable_bernLogPGF_term hα0 hα1 hp0 (z := 1 - (r_mid : ℝ)) (by
        simpa only [sub_sub_cancel, abs_of_nonneg r_mid.coe_nonneg] using hr_lt)
      have hr0 : Summable fun n : ℕ ↦ ‖S (n + 1)‖ * (r_mid : ℝ) ^ (n + 1) := by
        refine hr'.congr fun n ↦ ?_
        simp only [S, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, bernLogPGFCoeff,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_sub_cancel]
        have h1α : 0 < 1 - α ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (Nat.succ_ne_zero n))
        rw [abs_of_nonneg (by positivity)]
      exact (summable_nat_add_iff 1).mp hr0
    have hlt_enn : S.radius < (r_mid : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hr_gt
    exact hlt_enn.not_ge hrad_mid

private lemma hasFPowerSeriesOnBall_bernLogPGF_one_sub {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) :
    HasFPowerSeriesOnBall (fun u : ℝ ↦ bernLogPGF α p (1 - u))
      (FormalMultilinearSeries.ofScalars ℝ (bernLogPGFCoeff α p)) 0 (ENNReal.ofReal p⁻¹) := by
  have hle_rad := le_radius_bernLogPGFCoeff hα0 hα1 hp0
  have hr_pos : 0 < ENNReal.ofReal p⁻¹ := ENNReal.ofReal_pos.mpr (inv_pos.mpr hp0)
  have hball := ((FormalMultilinearSeries.ofScalars ℝ (bernLogPGFCoeff α p)).hasFPowerSeriesOnBall
    (hr_pos.trans_le hle_rad)).mono hr_pos hle_rad
  refine hball.congr fun u hu ↦ ?_
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hp0)] at hu
  have hsum_u := (FormalMultilinearSeries.ofScalars ℝ (bernLogPGFCoeff α p)).hasSum
    (Metric.mem_eball.mpr (lt_of_lt_of_le (by
      rwa [edist_zero_right, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hp0)]) hle_rad))
  have hs_term : Summable fun n : ℕ ↦ bernLogPGFCoeff α p (n + 1) * u ^ (n + 1) := by
    simpa [bernLogPGFCoeff] using
      summable_bernLogPGF_term hα0 hα1 hp0 (z := 1 - u) (by simpa using hu)
  have hsum_all : HasSum (fun n : ℕ ↦ bernLogPGFCoeff α p n * u ^ n) (bernLogPGF α p (1 - u)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, bernLogPGFCoeff, ↓reduceIte, zero_mul, sub_zero]
    rw [bernLogPGF_def]; simpa [bernLogPGFCoeff] using hs_term.hasSum
  exact (hsum_u.congr_fun fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]).unique hsum_all

/-- Analyticity of `bernLogPGF α p` on `(1 - p⁻¹, 1 + p⁻¹)`. -/
theorem analyticOnNhd_bernLogPGF {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p) :
    AnalyticOnNhd ℝ (bernLogPGF α p) (Set.Ioo (1 - p⁻¹) (1 + p⁻¹)) := by
  have han := (hasFPowerSeriesOnBall_bernLogPGF_one_sub hα0 hα1 hp0).analyticOnNhd
  intro z hz
  have hsub : 1 - z ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal p⁻¹) := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hp0), abs_lt]
    exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hcomp : AnalyticAt ℝ (fun w : ℝ ↦ bernLogPGF α p (1 - (1 - w))) z :=
    (han (1 - z) hsub).comp (analyticAt_const.sub analyticAt_id)
  exact hcomp.congr (Eventually.of_forall fun w ↦ by simp)

/-- **$r$-th derivative of `φ(z) = bernLogPGF α p z` (`\label{derive_phi}`, line 953)** for `1 ≤ r`
and `z ∈ (1 - p⁻¹, 1 + p⁻¹)` (which contains `(0, 1)` and `[0, 1]`):
`φ^{(r)}(z) = (-1)^r ∑_{k=0}^\infty (p^{k+r} / (1 - α^{k+r})) ((k+r-1)! / k!) (1 - z)^k`. -/
theorem iteratedDeriv_bernLogPGF {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p)
    {r : ℕ} (hr : 1 ≤ r) {z : ℝ} (hz : z ∈ Set.Ioo (1 - p⁻¹) (1 + p⁻¹)) :
    iteratedDeriv r (bernLogPGF α p) z =
      (-1 : ℝ) ^ r * ∑' k : ℕ, (p ^ (k + r) / (1 - α ^ (k + r))) *
        (((k + r - 1).factorial : ℝ) / (k.factorial : ℝ)) * (1 - z) ^ k := by
  have h1 : bernLogPGF α p = fun w ↦ (fun u ↦ bernLogPGF α p (1 - u)) (1 - w) := by
    ext w; simp
  have hcomp : iteratedDeriv r (bernLogPGF α p) z =
      (-1 : ℝ) ^ r * iteratedDeriv r (fun u : ℝ ↦ bernLogPGF α p (1 - u)) (1 - z) := by
    conv_lhs => rw [h1]
    rw [congrFun (iteratedDeriv_comp_const_sub r (fun u ↦ bernLogPGF α p (1 - u)) 1) z, smul_eq_mul]
  have hz_abs : |1 - z| < p⁻¹ := abs_lt.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hz_ball : ‖1 - z‖ₑ < ENNReal.ofReal p⁻¹ := by
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hp0)]
  have hfps := hasFPowerSeriesOnBall_bernLogPGF_one_sub hα0 hα1 hp0
  rw [hcomp, hfps.iteratedDeriv_eq_tsum_descFactorial_mul_pow hz_ball r]
  congr 1
  have hterm_shift : ∀ k : ℕ,
      ((k + r).descFactorial r : ℝ) * bernLogPGFCoeff α p (k + r) * (1 - z) ^ (k + r - r) =
      (p ^ (k + r) / (1 - α ^ (k + r))) * (((k + r - 1).factorial : ℝ) / (k.factorial : ℝ)) *
        (1 - z) ^ k := fun k ↦ by
    have hkr_ne : k + r ≠ 0 := by omega
    have hfac_nat : (k + r).descFactorial r * k.factorial = (k + r) * (k + r - 1).factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      have hcm := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ k + r)
      rw [Nat.add_sub_cancel_right] at hcm
      calc r.factorial * (k + r).choose r * k.factorial
          = (k + r).choose r * r.factorial * k.factorial := by ring
        _ = (k + r).factorial := hcm
        _ = (k + r) * (k + r - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    have hkr_real : ((k + r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkr_ne
    have hfac_real : ((k + r).descFactorial r : ℝ) / ((k + r : ℕ) : ℝ) =
        ((k + r - 1).factorial : ℝ) / (k.factorial : ℝ) := by
      have hk_fac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
      rw [div_eq_div_iff hkr_real hk_fac]
      exact_mod_cast hfac_nat.trans (mul_comm _ _)
    have h1α : 1 - α ^ (k + r) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hα0.le hα1 hkr_ne)).ne'
    simp only [bernLogPGFCoeff, hkr_ne, ↓reduceIte, Nat.add_sub_cancel]
    calc ((k + r).descFactorial r : ℝ) * (p ^ (k + r) / (((k + r : ℕ) : ℝ) * (1 - α ^ (k + r)))) *
          (1 - z) ^ k
        = (p ^ (k + r) / (1 - α ^ (k + r))) *
            (((k + r).descFactorial r : ℝ) / ((k + r : ℕ) : ℝ)) * (1 - z) ^ k := by
          field_simp
      _ = (p ^ (k + r) / (1 - α ^ (k + r))) * (((k + r - 1).factorial : ℝ) / (k.factorial : ℝ)) *
            (1 - z) ^ k := by rw [hfac_real]
  have hs_shift : Summable fun k : ℕ ↦
      ((k + r).descFactorial r : ℝ) * bernLogPGFCoeff α p (k + r) * (1 - z) ^ (k + r - r) := by
    have hpz_norm : ‖p * |1 - z|‖ < 1 := by
      rw [Real.norm_of_nonneg (mul_nonneg hp0.le (abs_nonneg _))]
      have := mul_lt_mul_of_pos_left hz_abs hp0; rwa [mul_inv_cancel₀ hp0.ne'] at this
    have hpoly_sum : Summable fun k : ℕ ↦ ((k + r : ℕ) : ℝ) ^ r * (p * |1 - z|) ^ k := by
      have hsum_j : ∀ j ∈ Finset.range (r + 1), Summable fun k : ℕ ↦
          ((r.choose j : ℝ) * (r : ℝ) ^ (r - j)) * ((k : ℝ) ^ j * (p * |1 - z|) ^ k) :=
        fun j _ ↦ (summable_pow_mul_geometric_of_norm_lt_one j hpz_norm).mul_left _
      refine (summable_sum hsum_j).congr fun k ↦ ?_
      push_cast; rw [add_pow (k : ℝ) (r : ℝ) r, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    refine (hpoly_sum.mul_left (p ^ r * (1 - α)⁻¹)).of_norm_bounded fun k ↦ ?_
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
    have h1α_kr : 1 - α ≤ 1 - α ^ (k + r) := by
      have hpow := pow_le_pow_of_le_one hα0.le hα1.le (by omega : 1 ≤ k + r)
      rw [pow_one] at hpow; linarith
    have hdesc_le : ((k + r).descFactorial r : ℝ) ≤ ((k + r : ℕ) : ℝ) ^ r := by
      exact_mod_cast Nat.descFactorial_le_pow (k + r) r
    have hkr_ge1 : (1 : ℝ) ≤ ((k + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + r)
    have hkr_ne : k + r ≠ 0 := by omega
    simp only [bernLogPGFCoeff, hkr_ne, ↓reduceIte, Nat.add_sub_cancel]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hp0,
      abs_of_pos (mul_pos (by positivity) (sub_pos.mpr (pow_lt_one₀ hα0.le hα1 hkr_ne)))]
    have hden_ge : 1 - α ≤ ((k + r : ℕ) : ℝ) * (1 - α ^ (k + r)) :=
      (one_mul (1 - α)).symm.le.trans (mul_le_mul hkr_ge1 h1α_kr h1α_pos.le (by positivity))
    have hdiv_le : p ^ (k + r) / (((k + r : ℕ) : ℝ) * (1 - α ^ (k + r))) ≤
        p ^ (k + r) / (1 - α) :=
      div_le_div_of_nonneg_left (pow_nonneg hp0.le _) h1α_pos hden_ge
    have hmul_le : ((k + r).descFactorial r : ℝ) *
          (p ^ (k + r) / (((k + r : ℕ) : ℝ) * (1 - α ^ (k + r)))) ≤
        ((k + r : ℕ) : ℝ) ^ r * (p ^ (k + r) / (1 - α)) :=
      mul_le_mul hdesc_le hdiv_le
        (div_nonneg (pow_nonneg hp0.le _) (mul_nonneg (by positivity) (h1α_pos.le.trans h1α_kr)))
        (by positivity)
    calc ((k + r).descFactorial r : ℝ) * (p ^ (k + r) / (((k + r : ℕ) : ℝ) * (1 - α ^ (k + r)))) *
          |1 - z| ^ k
        ≤ ((k + r : ℕ) : ℝ) ^ r * (p ^ (k + r) / (1 - α)) * |1 - z| ^ k :=
          mul_le_mul_of_nonneg_right hmul_le (pow_nonneg (abs_nonneg _) _)
      _ = p ^ r * (1 - α)⁻¹ * (((k + r : ℕ) : ℝ) ^ r * (p * |1 - z|) ^ k) := by
          rw [div_eq_mul_inv, add_comm k r, pow_add, mul_pow]; ring
  have hs_all : Summable fun n : ℕ ↦
      (n.descFactorial r : ℝ) * bernLogPGFCoeff α p n * (1 - z) ^ (n - r) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦
      (n.descFactorial r : ℝ) * bernLogPGFCoeff α p n * (1 - z) ^ (n - r)) r).mp hs_shift
  rw [← hs_all.sum_add_tsum_nat_add r]
  have hzero : ∑ n ∈ Finset.range r,
      (n.descFactorial r : ℝ) * bernLogPGFCoeff α p n * (1 - z) ^ (n - r) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hn)]; simp
  rw [hzero, zero_add]
  exact tsum_congr hterm_shift

/-- Evaluation of `φ^{(r)}(1)` (`\label{phi at 1}`, line 962) for `1 ≤ r`:
`φ^{(r)}(1) = (-1)^r (r - 1)! p^r / (1 - α^r)`. -/
theorem iteratedDeriv_bernLogPGF_one {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p)
    (hp1 : p < 1) {r : ℕ} (hr : 1 ≤ r) :
    iteratedDeriv r (bernLogPGF α p) 1 =
      (-1 : ℝ) ^ r * ((r - 1).factorial : ℝ) * p ^ r / (1 - α ^ r) := by
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 - p⁻¹) (1 + p⁻¹) := by
    have h1p : (1 : ℝ) < p⁻¹ := (one_lt_inv₀ hp0).mpr hp1; exact ⟨by linarith, by linarith⟩
  rw [iteratedDeriv_bernLogPGF hα0 hα1 hp0 hr h1_mem, sub_self, tsum_eq_single 0]
  · simp; ring
  · intro k hk; simp [zero_pow hk]

/-- **Leibniz recursion for `φ_X^{(r)}(z)` (`\label{derive_varphi}`, line 974)** for `1 ≤ r` and
`z ∈ (1 - p⁻¹, 1 + p⁻¹)` (including `z ∈ [0, 1]`). -/
theorem iteratedDeriv_pgf_backwardStationaryLaw_binomial_rec (m : ℕ) {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) {r : ℕ} (hr : 1 ≤ r) {z : ℝ}
    (hz : z ∈ Set.Ioo (1 - p⁻¹) (1 + p⁻¹)) :
    iteratedDeriv r (pgf id (backwardStationaryLaw α
        (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩))) z =
      -(m : ℝ) * ∑ j ∈ Finset.range r, ((r - 1).choose j : ℝ) *
        iteratedDeriv j (pgf id (backwardStationaryLaw α
          (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩))) z *
        iteratedDeriv (r - j) (bernLogPGF α p) z := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  let νm := backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)
  let U : Set ℝ := Set.Ioo (1 - p⁻¹) (1 + p⁻¹)
  have h_eq : ∀ w ∈ U, pgf id νm w = Real.exp (-(m : ℝ) * bernLogPGF α p w) := fun w hw ↦
    pgf_backwardStationaryLaw_binomial_eq_exp_neg_mul_bernLogPGF m hα0 hα1 hp0 hp1
      (abs_lt.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩)
  have han_phi : AnalyticOnNhd ℝ (bernLogPGF α p) U := analyticOnNhd_bernLogPGF hα0 hα1 hp0
  have han_pgf : AnalyticOnNhd ℝ (pgf id νm) Set.univ :=
    analyticOnNhd_pgf_of_integrableExpSet_eq_univ
      (integrableExpSet_id_map_cast_backwardStationaryLaw_binomial m hα0 hα1 hp0 hp1)
  have hev_deriv : deriv (pgf id νm) =ᶠ[𝓝 z]
      fun w ↦ -(m : ℝ) * (pgf id νm w * deriv (bernLogPGF α p) w) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
    have h_exp : HasDerivAt (fun u ↦ Real.exp (-(m : ℝ) * bernLogPGF α p u))
        (Real.exp (-(m : ℝ) * bernLogPGF α p w) * (-(m : ℝ) * deriv (bernLogPGF α p) w)) w :=
      ((han_phi w hw).differentiableAt.hasDerivAt.const_mul (-(m : ℝ))).exp
    have hev_w : pgf id νm =ᶠ[𝓝 w] fun u ↦ Real.exp (-(m : ℝ) * bernLogPGF α p u) := by
      filter_upwards [isOpen_Ioo.mem_nhds hw] with u hu; exact h_eq u hu
    rw [hev_w.deriv_eq, h_exp.deriv, ← h_eq w hw]; ring
  have hcd_pgf : ContDiffAt ℝ s (pgf id νm) z := (han_pgf z (Set.mem_univ z)).contDiffAt
  have hcd_dphi : ContDiffAt ℝ s (deriv (bernLogPGF α p)) z := by
    have hd : AnalyticOnNhd ℝ (deriv (bernLogPGF α p)) U := by
      simpa only [Function.iterate_one] using han_phi.iterated_deriv 1
    exact (hd z hz).contDiffAt
  rw [show s + 1 - 1 = s by omega, iteratedDeriv_succ', hev_deriv.iteratedDeriv_eq,
    iteratedDeriv_const_mul_field]
  change -(m : ℝ) * iteratedDeriv s (pgf id νm * deriv (bernLogPGF α p)) z = _
  rw [iteratedDeriv_mul hcd_pgf hcd_dphi]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← iteratedDeriv_succ', show s - j + 1 = s + 1 - j by omega]

/-- **Factorial moment recursion (`\label{fact_mom_Bin}`, line 983)** for `1 ≤ r`:
`μ_{[r]} = -m ∑_{j=0}^{r-1} \binom{r-1}{j} μ_{[j]} φ^{(r-j)}(1)`. -/
theorem factorialMoment_backwardStationaryLaw_binomial_rec (m : ℕ) {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) {r : ℕ} (hr : 1 ≤ r) :
    factorialMoment (fun k : ℕ ↦ (k : ℝ)) r
        (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) =
      -(m : ℝ) * ∑ j ∈ Finset.range r, ((r - 1).choose j : ℝ) *
        factorialMoment (fun k : ℕ ↦ (k : ℝ)) j
          (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) *
        iteratedDeriv (r - j) (bernLogPGF α p) 1 := by
  let νm := backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)
  have hmem : (1 : ℝ) ∈ integrableExpSet id (νm.map (Nat.cast : ℕ → ℝ)) := by
    rw [integrableExpSet_id_map_cast_backwardStationaryLaw_binomial m hα0 hα1 hp0 hp1]; trivial
  have hint : Integrable (fun k : ℕ ↦ Real.exp ((1 : ℝ) * (k : ℝ))) νm := by
    simpa [integrableExpSet, Function.comp_def] using
      (integrable_map_measure (f := (Nat.cast : ℕ → ℝ)) (by fun_prop) (by fun_prop)).1 hmem
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 - p⁻¹) (1 + p⁻¹) := by
    have h1p : (1 : ℝ) < p⁻¹ := (one_lt_inv₀ hp0).mpr hp1; exact ⟨by linarith, by linarith⟩
  rw [factorialMoment_natCast, ← iteratedDeriv_pgf_one zero_lt_one hint r,
    iteratedDeriv_pgf_backwardStationaryLaw_binomial_rec m hα0 hα1 hp0 hp1 hr h1_mem]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [iteratedDeriv_pgf_one zero_lt_one hint j, ← factorialMoment_natCast]

/-- Explicit first factorial moment (`\label{facmom_Bin}`, line 990): `μ_{[1]} = m p / (1 - α)`. -/
theorem factorialMoment_backwardStationaryLaw_binomial_r_one (m : ℕ) {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    factorialMoment (fun k : ℕ ↦ (k : ℝ)) 1
        (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) =
      (m : ℝ) * p / (1 - α) := by
  have _ : IsProbabilityMeasure
      (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) :=
    isProbabilityMeasure_backwardStationaryLaw hα0 hα1 _ (integrable_binomial _)
  rw [factorialMoment_backwardStationaryLaw_binomial_rec m hα0 hα1 hp0 hp1 le_rfl,
    Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
    factorialMoment_zero_right, probReal_univ, Nat.sub_zero,
    iteratedDeriv_bernLogPGF_one hα0 hα1 hp0 hp1 le_rfl]
  simp; ring

/-- Explicit second factorial moment (`\label{facmom_Bin}`, line 991):
`μ_{[2]} = m ((m + 1) α + m - 1) p^2 / ((1 - α)(1 - α^2))`. -/
theorem factorialMoment_backwardStationaryLaw_binomial_r_two (m : ℕ) {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    factorialMoment (fun k : ℕ ↦ (k : ℝ)) 2
        (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) =
      (m : ℝ) * (((m : ℝ) + 1) * α + (m : ℝ) - 1) * p ^ 2 / ((1 - α) * (1 - α ^ 2)) := by
  have _ : IsProbabilityMeasure
      (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) :=
    isProbabilityMeasure_backwardStationaryLaw hα0 hα1 _ (integrable_binomial _)
  rw [factorialMoment_backwardStationaryLaw_binomial_rec m hα0 hα1 hp0 hp1 (by decide),
    Finset.sum_range_succ, Finset.sum_range_one, show 2 - 0 = 2 by decide, show 2 - 1 = 1 by decide]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul,
    factorialMoment_zero_right, probReal_univ,
    factorialMoment_backwardStationaryLaw_binomial_r_one m hα0 hα1 hp0 hp1]
  rw [iteratedDeriv_bernLogPGF_one hα0 hα1 hp0 hp1 (by decide),
    iteratedDeriv_bernLogPGF_one hα0 hα1 hp0 hp1 le_rfl]
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have h1α2 : 1 - α ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (by decide))).ne'
  norm_num; field_simp; ring

/-- Raw moments of the stationary `Binomial(m, p)` INAR(1) law (Section 5, lines 996–998) for
`1 ≤ r`. -/
theorem moment_backwardStationaryLaw_binomial (m : ℕ) {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) {r : ℕ} (hr : 1 ≤ r) :
    moment (fun k : ℕ ↦ (k : ℝ)) r
        (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) =
      ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) *
        factorialMoment (fun k : ℕ ↦ (k : ℝ)) j
          (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) := by
  have _ : IsProbabilityMeasure
      (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) :=
    isProbabilityMeasure_backwardStationaryLaw hα0 hα1 _ (integrable_binomial _)
  exact moment_natCast_eq_sum_stirlingSecond_factorialMoment hr
    (integrable_pow_backwardStationaryLaw hα0 hα1 _ hr (integrable_binomial _))

/-- FCGF series representation (Section 5, lines 1001–1004) for `Binomial(m, p)` innovations,
valid on the open disk `|t| < p⁻¹`. -/
theorem hasSum_log_pgf_one_add_backwardStationaryLaw_binomial (m : ℕ) {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) {t : ℝ} (ht : |t| < p⁻¹) :
    HasSum (fun n : ℕ ↦
        (m : ℝ) * (((-1 : ℝ) ^ (n + 2) * (n.factorial : ℝ) * p ^ (n + 1) / (1 - α ^ (n + 1))) *
          (t ^ (n + 1) / ((n + 1).factorial : ℝ))))
      (Real.log (pgf id (backwardStationaryLaw α
        (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) (1 + t))) := by
  have h1 := (hasSum_log_pgf_one_add_backwardStationaryLaw_binomial_one hα0 hα1 hp0 hp1 ht).mul_left
    (m : ℝ)
  have hpos : 0 < pgf id (backwardStationaryLaw α
      (ProbabilityTheory.binomial 1 ⟨p, hp0.le, hp1.le⟩)) (1 + t) := by
    have hz : |1 - (1 + t)| < p⁻¹ := by simpa [abs_neg] using ht
    rw [pgf_backwardStationaryLaw_binomial_one_eq_exp_neg_bernLogPGF hα0 hα1 hp0 hp1 hz]
    exact Real.exp_pos _
  rw [pgf_backwardStationaryLaw_binomial_eq_pow m hα0 hα1 hp0 hp1 (1 + t), Real.log_pow]
  exact h1

/-- Factorial cumulants (`\label{fact_cum_Bin}`, line 1011) of the stationary `Binomial(m, p)`
INAR(1) law for `1 ≤ r`: `κ_{[r]} = (-1)^{r+1} m (r - 1)! p^r / (1 - α^r)`. -/
theorem factorialCumulant_backwardStationaryLaw_binomial (m : ℕ) {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) {r : ℕ} (hr : 1 ≤ r) :
    factorialCumulant
        (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) r =
      (-1 : ℝ) ^ (r + 1) * (m : ℝ) * ((r - 1).factorial : ℝ) * p ^ r / (1 - α ^ r) := by
  rw [(theorem_2_factorialCumulant_and_countCumulant hα0 hα1 _ hr (integrable_binomial _)).2.1,
    factorialCumulant_binomial m hp0 hp1 hr]

/-- Cumulants (`\label{cum_Bin}`, line 1019) of the stationary `Binomial(m, p)` INAR(1) law for
`1 ≤ r`, indexed over `Finset.Icc 1 r`. -/
theorem countCumulant_backwardStationaryLaw_binomial (m : ℕ) {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) {r : ℕ} (hr : 1 ≤ r) :
    countCumulant (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) r =
      (m : ℝ) * ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) *
        ((-1 : ℝ) ^ (j + 1) * ((j - 1).factorial : ℝ) * p ^ j / (1 - α ^ j)) := by
  rw [(theorem_2_factorialCumulant_and_countCumulant hα0 hα1 _ hr (integrable_binomial _)).2.2,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [factorialCumulant_binomial m hp0 hp1 (Finset.mem_Icc.mp hj).1]; ring

/-- Printed `j = 0 .. r` indexing of `\label{cum_Bin}` (line 1019), equivalent since
`Nat.stirlingSecond r 0 = 0` for `1 ≤ r`. -/
theorem countCumulant_backwardStationaryLaw_binomial_range (m : ℕ) {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) {r : ℕ} (hr : 1 ≤ r) :
    countCumulant (backwardStationaryLaw α (ProbabilityTheory.binomial m ⟨p, hp0.le, hp1.le⟩)) r =
      (m : ℝ) * ∑ j ∈ Finset.range (r + 1), (Nat.stirlingSecond r j : ℝ) *
        ((-1 : ℝ) ^ (j + 1) * ((j - 1).factorial : ℝ) * p ^ j / (1 - α ^ j)) := by
  rw [countCumulant_backwardStationaryLaw_binomial m hα0 hα1 hp0 hp1 hr, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos r), stirlingSecond_of_one_le_zero hr,
    Nat.cast_zero, zero_mul, zero_add]
  rfl

end BinomialModel

end Papers.arxiv_2103_10471
