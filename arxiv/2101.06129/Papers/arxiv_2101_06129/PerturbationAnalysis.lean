module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Siew, Kun Guo, Desmond Cai, Lingxiang
   Li, Tony Q. S. Quek, "Let's Share VMs: Optimal Placement and Pricing across Base Stations in
   MEC Systems", arXiv:2101.06129 (v1), https://arxiv.org/abs/2101.06129. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Sigma
public import Papers.arxiv_2101_06129.MarkovPlacement

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantized Perturbation Analysis of `cMAP`

Formalizes the quantized revenue perturbation model and optimality-gap guarantees for `cMAP`
(Section VI-B) under standard Lean axioms:

1. **Quantized Perturbation CTMC**: expands each configuration `v` into `2 * a v + 1` states
   `(v, n)` with `n ∈ [-a v, a v]`, error `(n / a v) * ψ v`, probability weights `ρ v n`, rate
   kernel `perturbedRateKernel`, and conservative Markov generator `perturbedGenerator`.
2. **Stationary Distribution, Detailed Balance, Ergodicity & Lumping**: proves detailed balance
   and global balance for `perturbedDist`, total-variation convergence of the perturbed CTMC when
   `ρ > 0` and the underlying migration graph is connected and nontrivial (`2 ≤ K`, `1 ≤ V`), and
   computes the exact lumped distribution `perturbedLumpedDist` (`σ_v exp(β Φ_v) / ∑ σ exp(β Φ)`).
3. **Total Variation & Repaired Revenue-Gap Bounds**: proves the size-independent bound
   `tvDistVec π^* π̄ ≤ 1 - Real.exp (-2 * β * ψMax)` and establishes both the true-revenue
   optimality gap (`≤ ΦMax * (1 - Real.exp (-2 * β * ψMax))`) and the repaired perturbed-revenue
   bounds (`≤ 2 * ΦMax * (1 - Real.exp (-2 * β * ψMax)) + ψMax`) in expected and pointwise forms.

## Main declarations

- `Papers.arxiv_2101_06129.QuantizedErrorIndex`, `Papers.arxiv_2101_06129.PerturbedState`,
  `Papers.arxiv_2101_06129.perturbedConfigVal`,
  `Papers.arxiv_2101_06129.perturbedRateKernel`, `Papers.arxiv_2101_06129.perturbedGenerator`,
  `Papers.arxiv_2101_06129.perturbedDist`,
  `Papers.arxiv_2101_06129.isMarkovGenerator_perturbedGenerator`,
  `Papers.arxiv_2101_06129.perturbedGenerator_detailedBalance`,
  `Papers.arxiv_2101_06129.isCTMCGlobalBalance_perturbedDist`,
  `Papers.arxiv_2101_06129.tendsto_perturbedGenerator_ctmcMaxTvDist`: expanded perturbation
  CTMC, detailed balance, global balance, and TV mixing.
- `Papers.arxiv_2101_06129.perturbedWeightFactor`,
  `Papers.arxiv_2101_06129.perturbedLumpedDist`,
  `Papers.arxiv_2101_06129.perturbedLumpedDist_eq`: exact marginal stationary distribution over
  placement configurations.
- `Papers.arxiv_2101_06129.tvDistVec_softmax_reweighted_le`,
  `Papers.arxiv_2101_06129.tvDistVec_mapStationaryDist_perturbedLumpedDist_le`: TV perturbation
  bound `1 - Real.exp (-2 * β * ψMax)`.
- `Papers.arxiv_2101_06129.abs_expected_true_rev_sub_le`,
  `Papers.arxiv_2101_06129.abs_expected_perturbed_rev_sub_le`,
  `Papers.arxiv_2101_06129.abs_pointwise_perturbed_rev_sub_le`,
  `Papers.arxiv_2101_06129.abs_expected_true_rev_sub_mapStationaryDist_le`,
  `Papers.arxiv_2101_06129.abs_expected_perturbed_rev_sub_mapStationaryDist_le`,
  `Papers.arxiv_2101_06129.abs_expected_perturbed_rev_sub_mapStationaryDist_le_two_mul`,
  `Papers.arxiv_2101_06129.abs_pointwise_perturbed_rev_sub_mapStationaryDist_le_two_mul`,
  `Papers.arxiv_2101_06129.tendsto_perturbedGenerator_mec_ctmcMaxTvDist`,
  `Papers.arxiv_2101_06129.sectionVISimNetwork_perturbation_witness`: true and repaired
  revenue-gap bounds, `MECNetwork` specialization, and concrete Section VII-A witness.

## Source correspondence

- `main.tex` (`arXiv:2101.06129v1`, Subsection VI-B
  ``):
  - Quantized CTMC, detailed balance, and stationary distribution (Equations (18)–(21)):
    `PerturbedState`, `perturbedConfigVal`, `perturbedRateKernel`, `perturbedGenerator`,
    `perturbedDist`, `perturbedGenerator_detailedBalance`, `isCTMCGlobalBalance_perturbedDist`.
  - Lumped distribution (Equation (22), ``): `perturbedWeightFactor`,
    `perturbedLumpedDist`, `perturbedLumpedDist_eq`.
  - Total variation bound (Equations (23)–(24)): `tvDistVec_softmax_reweighted_le`,
    `tvDistVec_mapStationaryDist_perturbedLumpedDist_le`.
  - Revenue gap bounds (Equation (25)): `abs_expected_true_rev_sub_le`,
    `abs_expected_perturbed_rev_sub_le`, `abs_pointwise_perturbed_rev_sub_le`,
    `abs_expected_true_rev_sub_mapStationaryDist_le`,
    `abs_expected_perturbed_rev_sub_mapStationaryDist_le`,
    `abs_expected_perturbed_rev_sub_mapStationaryDist_le_two_mul`,
    `abs_pointwise_perturbed_rev_sub_mapStationaryDist_le_two_mul`.

## Formalization Notes

- Equation (25) (`main.tex:821–823`) writes `|\pi^*_{\mathbf{v}} \Phi^*_{\mathbf{v}} -
  \overline{\pi}_{\mathbf{v}} \overline{\Phi}_{\mathbf{v}}| \le 2 \Phi_{\max} (1 - \exp(-2\beta
  \psi_{\max}))`, omitting the additive perturbation term `+\psi_{\max}` when comparing against
  perturbed revenues `\overline{\Phi}_{\mathbf{v}}` (the unperturbed-revenue difference `|\sum
  \pi^*_{\mathbf{v}} \Phi^*_{\mathbf{v}} - \sum \overline{\pi}_{\mathbf{v}} \Phi^*_{\mathbf{v}}|`
  holds without `+\psi_{\max}`, while the perturbed-revenue forms require `+\psi_{\max}`). See
  `Errata.lean` for compiling counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2101_06129

open scoped BigOperators Matrix
open Finset

section PerturbationModel

variable {V : Type*}

/-- Quantized error index type `↥(Finset.Icc (-(a : ℤ)) (a : ℤ))` of cardinality `2 * a + 1`. -/
abbrev QuantizedErrorIndex (a : ℕ) : Type :=
  ↥(Finset.Icc (-(a : ℤ)) (a : ℤ))

/-- Nonemptiness of `QuantizedErrorIndex a`, witnessed by `0`. -/
scoped instance instNonemptyQuantizedErrorIndex (a : ℕ) : Nonempty (QuantizedErrorIndex a) :=
  ⟨⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩

/-- Canonical `Fintype` cardinality of `QuantizedErrorIndex a` equals `2 * a + 1`. -/
lemma card_quantizedErrorIndex (a : ℕ) :
    Fintype.card (QuantizedErrorIndex a) = 2 * a + 1 := by
  rw [Fintype.card_coe, Int.card_Icc]
  omega

/-- Expanded state space `(v : V) × QuantizedErrorIndex (a v)` of the perturbed CTMC. -/
abbrev PerturbedState (V : Type*) (a : V → ℕ) : Type _ :=
  (v : V) × QuantizedErrorIndex (a v)

/-- Perturbed configuration revenue `Φ v + (n / a v) * ψ v` at expanded state `x = ⟨v, n⟩`. -/
noncomputable def perturbedConfigVal (Φ : V → ℝ) (a : V → ℕ) (ψ : V → ℝ)
    (x : PerturbedState V a) : ℝ :=
  Φ x.1 + ((x.2.1 : ℝ) / (a x.1 : ℝ)) * ψ x.1

/-- Definitional expansion of `perturbedConfigVal`. -/
lemma perturbedConfigVal_def (Φ : V → ℝ) (a : V → ℕ) (ψ : V → ℝ) (x : PerturbedState V a) :
    perturbedConfigVal Φ a ψ x = Φ x.1 + ((x.2.1 : ℝ) / (a x.1 : ℝ)) * ψ x.1 :=
  rfl

/-- Perturbation error bound: `|perturbedConfigVal Φ a ψ x - Φ x.1| ≤ ψ x.1` when `0 < a x.1`
and `0 ≤ ψ x.1`. -/
lemma abs_perturbedConfigVal_sub_le (Φ : V → ℝ) (a : V → ℕ) (ψ : V → ℝ)
    (ha : ∀ v, 0 < a v) (hψ : ∀ v, 0 ≤ ψ v) (x : PerturbedState V a) :
    |perturbedConfigVal Φ a ψ x - Φ x.1| ≤ ψ x.1 := by
  rw [perturbedConfigVal_def, add_sub_cancel_left, abs_mul, abs_of_nonneg (hψ x.1)]
  have ha_pos : (0 : ℝ) < (a x.1 : ℝ) := Nat.cast_pos.mpr (ha x.1)
  have hx := Finset.mem_Icc.mp x.2.2
  have h1 : -(a x.1 : ℝ) ≤ (x.2.1 : ℝ) := by exact_mod_cast hx.1
  have h2 : (x.2.1 : ℝ) ≤ (a x.1 : ℝ) := by exact_mod_cast hx.2
  have hfrac : |(x.2.1 : ℝ) / (a x.1 : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos ha_pos, div_le_one ha_pos]
    exact abs_le.mpr ⟨h1, h2⟩
  calc |(x.2.1 : ℝ) / (a x.1 : ℝ)| * ψ x.1 ≤ 1 * ψ x.1 :=
        mul_le_mul_of_nonneg_right hfrac (hψ x.1)
    _ = ψ x.1 := one_mul _

/-- Transition rate kernel on `PerturbedState V a` along symmetric adjacency relation `adj`:
`exp ((1 / 2) * β * (Φ*_{y} - Φ*_{x})) * ρ y.1 y.2.1` when `adj x.1 y.1`, and `0` otherwise. -/
noncomputable def perturbedRateKernel (adj : V → V → Prop) (Φ : V → ℝ) (a : V → ℕ)
    (ψ : V → ℝ) (ρ : V → ℤ → ℝ) (β : ℝ) (x y : PerturbedState V a) : ℝ :=
  @ite _ (adj x.1 y.1) (Classical.propDecidable _)
    (Real.exp ((1 / 2 : ℝ) * β *
      (perturbedConfigVal Φ a ψ y - perturbedConfigVal Φ a ψ x)) * ρ y.1 y.2.1)
    0

/-- Definitional expansion of `perturbedRateKernel`. -/
lemma perturbedRateKernel_def (adj : V → V → Prop) (Φ : V → ℝ) (a : V → ℕ)
    (ψ : V → ℝ) (ρ : V → ℤ → ℝ) (β : ℝ) (x y : PerturbedState V a) :
    perturbedRateKernel adj Φ a ψ ρ β x y =
      @ite _ (adj x.1 y.1) (Classical.propDecidable _)
        (Real.exp ((1 / 2 : ℝ) * β *
          (perturbedConfigVal Φ a ψ y - perturbedConfigVal Φ a ψ x)) * ρ y.1 y.2.1)
        0 :=
  rfl

/-- Evaluation of `perturbedRateKernel` on adjacent states. -/
@[simp, grind =]
lemma perturbedRateKernel_of_adj {adj : V → V → Prop} (Φ : V → ℝ) (a : V → ℕ)
    (ψ : V → ℝ) (ρ : V → ℤ → ℝ) (β : ℝ) {x y : PerturbedState V a} (h : adj x.1 y.1) :
    perturbedRateKernel adj Φ a ψ ρ β x y =
      Real.exp ((1 / 2 : ℝ) * β *
        (perturbedConfigVal Φ a ψ y - perturbedConfigVal Φ a ψ x)) * ρ y.1 y.2.1 := by
  classical
  dsimp only [perturbedRateKernel]
  split_ifs
  rfl

/-- Vanishing of `perturbedRateKernel` on non-adjacent states. -/
@[simp, grind =]
lemma perturbedRateKernel_of_not_adj {adj : V → V → Prop} (Φ : V → ℝ) (a : V → ℕ)
    (ψ : V → ℝ) (ρ : V → ℤ → ℝ) (β : ℝ) {x y : PerturbedState V a} (h : ¬ adj x.1 y.1) :
    perturbedRateKernel adj Φ a ψ ρ β x y = 0 := by
  classical
  dsimp only [perturbedRateKernel]
  split_ifs
  rfl

/-- `perturbedRateKernel` is entrywise nonnegative whenever `ρ` is nonnegative on `[-a v, a v]`. -/
lemma perturbedRateKernel_nonneg (adj : V → V → Prop) (Φ : V → ℝ) (a : V → ℕ)
    (ψ : V → ℝ) {ρ : V → ℤ → ℝ}
    (hρ : ∀ v n, -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 ≤ ρ v n) (β : ℝ)
    (x y : PerturbedState V a) : 0 ≤ perturbedRateKernel adj Φ a ψ ρ β x y := by
  by_cases h : adj x.1 y.1
  · rw [perturbedRateKernel_of_adj Φ a ψ ρ β h]
    have hy := Finset.mem_Icc.mp y.2.2
    exact mul_nonneg (Real.exp_pos _).le (hρ y.1 y.2.1 hy.1 hy.2)
  · rw [perturbedRateKernel_of_not_adj Φ a ψ ρ β h]

/-- Conservative Markov generator `Q` of the quantized perturbation CTMC. -/
noncomputable def perturbedGenerator [Fintype V] [DecidableEq V] (adj : V → V → Prop) (Φ : V → ℝ)
    (a : V → ℕ) (ψ : V → ℝ) (ρ : V → ℤ → ℝ) (β : ℝ) :
    Matrix (PerturbedState V a) (PerturbedState V a) ℝ :=
  ProbabilityTheory.stdRateMatrix (perturbedRateKernel adj Φ a ψ ρ β)

/-- Definitional expansion of `perturbedGenerator`. -/
lemma perturbedGenerator_def [Fintype V] [DecidableEq V] (adj : V → V → Prop) (Φ : V → ℝ)
    (a : V → ℕ) (ψ : V → ℝ) (ρ : V → ℤ → ℝ) (β : ℝ) :
    perturbedGenerator adj Φ a ψ ρ β =
      ProbabilityTheory.stdRateMatrix (perturbedRateKernel adj Φ a ψ ρ β) :=
  rfl

/-- Off-diagonal evaluation of `perturbedGenerator`. -/
@[simp, grind =]
lemma perturbedGenerator_of_ne [Fintype V] [DecidableEq V] (adj : V → V → Prop) (Φ : V → ℝ)
    (a : V → ℕ) (ψ : V → ℝ) (ρ : V → ℤ → ℝ) (β : ℝ) {x y : PerturbedState V a} (h : x ≠ y) :
    perturbedGenerator adj Φ a ψ ρ β x y = perturbedRateKernel adj Φ a ψ ρ β x y :=
  ProbabilityTheory.stdRateMatrix_of_ne (perturbedRateKernel adj Φ a ψ ρ β) h

/-- `perturbedGenerator` is a valid conservative Markov generator whenever `ρ` is nonnegative on
`[-a v, a v]`. -/
theorem isMarkovGenerator_perturbedGenerator [Fintype V] [DecidableEq V] (adj : V → V → Prop)
    (Φ : V → ℝ) (a : V → ℕ) (ψ : V → ℝ) {ρ : V → ℤ → ℝ}
    (hρ : ∀ v n, -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 ≤ ρ v n) (β : ℝ) :
    (perturbedGenerator adj Φ a ψ ρ β).IsMarkovGenerator :=
  ProbabilityTheory.isMarkovGenerator_stdRateMatrix (perturbedRateKernel_nonneg adj Φ a ψ hρ β)

/-- Stationary distribution `π_{v_n}` of the quantized perturbation CTMC. -/
noncomputable def perturbedDist [Fintype V] (Φ : V → ℝ) (a : V → ℕ) (ψ : V → ℝ)
    (ρ : V → ℤ → ℝ) (β : ℝ) (x : PerturbedState V a) : ℝ :=
  (Real.exp (β * perturbedConfigVal Φ a ψ x) * ρ x.1 x.2.1) /
    ∑ y : PerturbedState V a, Real.exp (β * perturbedConfigVal Φ a ψ y) * ρ y.1 y.2.1

/-- Definitional expansion of `perturbedDist`. -/
lemma perturbedDist_def [Fintype V] (Φ : V → ℝ) (a : V → ℕ) (ψ : V → ℝ)
    (ρ : V → ℤ → ℝ) (β : ℝ) (x : PerturbedState V a) :
    perturbedDist Φ a ψ ρ β x =
      (Real.exp (β * perturbedConfigVal Φ a ψ x) * ρ x.1 x.2.1) /
        ∑ y : PerturbedState V a, Real.exp (β * perturbedConfigVal Φ a ψ y) * ρ y.1 y.2.1 :=
  rfl

private lemma sum_quantized_eq_sum_Icc (a : ℕ) (f : ℤ → ℝ) :
    ∑ n : QuantizedErrorIndex a, f n.1 = ∑ n ∈ Finset.Icc (-(a : ℤ)) (a : ℤ), f n :=
  Finset.sum_coe_sort (Finset.Icc (-(a : ℤ)) (a : ℤ)) f

private lemma perturbedDist_denom_pos [Fintype V] [Nonempty V] (Φ : V → ℝ) (a : V → ℕ)
    (ψ : V → ℝ) {ρ : V → ℤ → ℝ}
    (hρ_nn : ∀ v n, -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 ≤ ρ v n)
    (hρ_sum : ∀ v, ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n = 1) (β : ℝ) :
    0 < ∑ y : PerturbedState V a, Real.exp (β * perturbedConfigVal Φ a ψ y) * ρ y.1 y.2.1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsum : ∑ n : QuantizedErrorIndex (a v₀), ρ v₀ n.1 = 1 := by
    rw [sum_quantized_eq_sum_Icc, hρ_sum v₀]
  have hne_zero : ∃ n₀ : QuantizedErrorIndex (a v₀), ρ v₀ n₀.1 ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∑ n : QuantizedErrorIndex (a v₀), ρ v₀ n.1 = 0 :=
      Finset.sum_eq_zero fun n _ ↦ h n
    linarith
  obtain ⟨n₀, hn₀⟩ := hne_zero
  have hn₀_icc := Finset.mem_Icc.mp n₀.2
  have hpos : 0 < ρ v₀ n₀.1 := lt_of_le_of_ne (hρ_nn v₀ n₀.1 hn₀_icc.1 hn₀_icc.2) (Ne.symm hn₀)
  refine Finset.sum_pos' (fun y _ ↦ ?_)
    ⟨⟨v₀, n₀⟩, Finset.mem_univ _, mul_pos (Real.exp_pos _) hpos⟩
  have hy := Finset.mem_Icc.mp y.2.2
  exact mul_nonneg (Real.exp_pos _).le (hρ_nn y.1 y.2.1 hy.1 hy.2)

/-- `perturbedDist` is a valid probability distribution on `PerturbedState V a`. -/
theorem isProbDist_perturbedDist [Fintype V] [Nonempty V] (Φ : V → ℝ) (a : V → ℕ) (ψ : V → ℝ)
    {ρ : V → ℤ → ℝ}
    (hρ_nn : ∀ v n, -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 ≤ ρ v n)
    (hρ_sum : ∀ v, ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n = 1) (β : ℝ) :
    ProbabilityTheory.IsProbDist (perturbedDist Φ a ψ ρ β) := by
  have hZ := perturbedDist_denom_pos Φ a ψ hρ_nn hρ_sum β
  refine ⟨fun x ↦ ?_, ?_⟩
  · have hx := Finset.mem_Icc.mp x.2.2
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hρ_nn x.1 x.2.1 hx.1 hx.2)) hZ.le
  · simp_rw [perturbedDist_def, ← Finset.sum_div]
    exact div_self hZ.ne'

/-- Detailed balance for the quantized perturbation CTMC under any symmetric adjacency `adj`. -/
theorem perturbedGenerator_detailedBalance [Fintype V] [DecidableEq V] {adj : V → V → Prop}
    (hadj : ∀ u w, adj u w → adj w u) (Φ : V → ℝ) (a : V → ℕ) (ψ : V → ℝ)
    (ρ : V → ℤ → ℝ) (β : ℝ) (x y : PerturbedState V a) :
    perturbedDist Φ a ψ ρ β x * perturbedGenerator adj Φ a ψ ρ β x y =
      perturbedDist Φ a ψ ρ β y * perturbedGenerator adj Φ a ψ ρ β y x := by
  by_cases hne : x = y
  · subst hne; rfl
  · rw [perturbedGenerator_of_ne adj Φ a ψ ρ β hne,
      perturbedGenerator_of_ne adj Φ a ψ ρ β (Ne.symm hne)]
    by_cases h : adj x.1 y.1
    · have h' : adj y.1 x.1 := hadj x.1 y.1 h
      rw [perturbedRateKernel_of_adj Φ a ψ ρ β h, perturbedRateKernel_of_adj Φ a ψ ρ β h',
        perturbedDist_def, perturbedDist_def]
      simp_rw [div_mul_eq_mul_div]
      congr 1
      rw [mul_mul_mul_comm, mul_mul_mul_comm (Real.exp (β * perturbedConfigVal Φ a ψ y)),
        ← Real.exp_add, ← Real.exp_add]
      have harg :
          β * perturbedConfigVal Φ a ψ x +
            1 * β * (perturbedConfigVal Φ a ψ y - perturbedConfigVal Φ a ψ x) / 2 =
          β * perturbedConfigVal Φ a ψ y +
            1 * β * (perturbedConfigVal Φ a ψ x - perturbedConfigVal Φ a ψ y) / 2 := by ring
      rw [harg, mul_comm (ρ x.1 x.2.1)]
    · have h' : ¬ adj y.1 x.1 := fun hs ↦ h (hadj y.1 x.1 hs)
      rw [perturbedRateKernel_of_not_adj Φ a ψ ρ β h,
        perturbedRateKernel_of_not_adj Φ a ψ ρ β h', mul_zero, mul_zero]

/-- Left annihilation `perturbedDist Φ a ψ ρ β ᵥ* perturbedGenerator adj Φ a ψ ρ β = 0`. -/
theorem perturbedDist_vecMul_perturbedGenerator_eq_zero [Fintype V] [DecidableEq V]
    {adj : V → V → Prop} (hadj : ∀ u w, adj u w → adj w u) (Φ : V → ℝ) (a : V → ℕ) (ψ : V → ℝ)
    {ρ : V → ℤ → ℝ}
    (hρ : ∀ v n, -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 ≤ ρ v n) (β : ℝ) :
    perturbedDist Φ a ψ ρ β ᵥ* perturbedGenerator adj Φ a ψ ρ β = 0 := by
  ext y
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  calc
    ∑ x : PerturbedState V a,
        perturbedDist Φ a ψ ρ β x * perturbedGenerator adj Φ a ψ ρ β x y
      = ∑ x : PerturbedState V a,
          perturbedDist Φ a ψ ρ β y * perturbedGenerator adj Φ a ψ ρ β y x :=
        Finset.sum_congr rfl fun x _ ↦ perturbedGenerator_detailedBalance hadj Φ a ψ ρ β x y
    _ = perturbedDist Φ a ψ ρ β y *
          ∑ x : PerturbedState V a, perturbedGenerator adj Φ a ψ ρ β y x :=
        (Finset.mul_sum _ _ _).symm
    _ = 0 := by
        rw [(isMarkovGenerator_perturbedGenerator adj Φ a ψ hρ β).row_sum y, mul_zero]

/-- Continuous-time global balance for the quantized perturbation CTMC. -/
theorem isCTMCGlobalBalance_perturbedDist [Fintype V] [DecidableEq V] [Nonempty V]
    {adj : V → V → Prop} (hadj : ∀ u w, adj u w → adj w u) (Φ : V → ℝ) (a : V → ℕ) (ψ : V → ℝ)
    {ρ : V → ℤ → ℝ}
    (hρ_nn : ∀ v n, -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 ≤ ρ v n)
    (hρ_sum : ∀ v, ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n = 1) (β : ℝ) :
    ProbabilityTheory.IsCTMCGlobalBalance (perturbedGenerator adj Φ a ψ ρ β)
      (perturbedDist Φ a ψ ρ β) :=
  (ProbabilityTheory.isCTMCGlobalBalance_iff_vecMul_eq_zero
    (isMarkovGenerator_perturbedGenerator adj Φ a ψ hρ_nn β).row_sum _).mpr
    ⟨isProbDist_perturbedDist Φ a ψ hρ_nn hρ_sum β,
      perturbedDist_vecMul_perturbedGenerator_eq_zero hadj Φ a ψ hρ_nn β⟩

private lemma pow_apply_pos_of_chain {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : ∀ x y, 0 ≤ P x y) (g : ℕ → S) :
    ∀ n : ℕ, (∀ t < n, 0 < P (g t) (g (t + 1))) → 0 < (P ^ n) (g 0) (g n)
  | 0, _ => by simp
  | n + 1, hchain => by
    have hn : 0 < (P ^ n) (g 0) (g n) :=
      pow_apply_pos_of_chain hP g n fun t ht ↦ hchain t (Nat.lt_succ_of_lt ht)
    have hlast : 0 < P (g n) (g (n + 1)) := hchain n (Nat.lt_succ_self n)
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_pos'
      (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hP n (g 0) z) (hP z (g (n + 1))))
      ⟨g n, Finset.mem_univ (g n), mul_pos hn hlast⟩

private lemma pow_diag_pos_of_diag_pos {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : ∀ x y, 0 ≤ P x y) (hdiag : ∀ x, 0 < P x x) (x : S) :
    ∀ n : ℕ, 0 < (P ^ n) x x
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_pos'
      (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hP n x z) (hP z x))
      ⟨x, Finset.mem_univ x, mul_pos (pow_diag_pos_of_diag_pos hP hdiag x n) (hdiag x)⟩

private lemma exists_reflTransGen_path {adj : V → V → Prop} {u w : V}
    (hrt : Relation.ReflTransGen adj u w) :
    ∃ (g : ℕ → V) (N : ℕ), g 0 = u ∧ g N = w ∧ ∀ t < N, adj (g t) (g (t + 1)) := by
  induction hrt with
  | refl => exact ⟨fun _ ↦ u, 0, rfl, rfl, fun t ht ↦ (Nat.not_lt_zero t ht).elim⟩
  | @tail b c _ hbc ih =>
      obtain ⟨g, N, hg0, hgN, hstep⟩ := ih
      refine ⟨fun t ↦ if t ≤ N then g t else c, N + 1, by simp [hg0], by simp, fun t ht ↦ ?_⟩
      by_cases htn : t < N
      · have h1 : t ≤ N := htn.le
        have h2 : t + 1 ≤ N := htn
        simpa [h1, h2] using hstep t htn
      · have hteq : t = N := by omega
        subst hteq
        simpa [hgN] using hbc

private lemma exists_adj_chain_of_reflTransGen {adj : V → V → Prop}
    (hadj : ∀ u w, adj u w → adj w u) (hconn : ∀ u w : V, Relation.ReflTransGen adj u w)
    (hdeg : ∀ v : V, ∃ w : V, adj v w) :
    ∀ u w : V, ∃ (g : ℕ → V) (N : ℕ),
      1 ≤ N ∧ g 0 = u ∧ g N = w ∧ ∀ t < N, adj (g t) (g (t + 1)) := by
  intro u w
  by_cases heq : u = w
  · subst heq
    obtain ⟨z, huz⟩ := hdeg u
    refine ⟨fun t ↦ if t = 1 then z else u, 2, by omega, rfl, rfl, fun t ht ↦ ?_⟩
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · simpa using huz
    · simpa using hadj u z huz
  · obtain ⟨g, N, hg0, hgN, hstep⟩ := exists_reflTransGen_path (hconn u w)
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with rfl | hpos
      · exact False.elim (heq (hg0.symm.trans hgN))
      · exact hpos
    exact ⟨g, N, hN, hg0, hgN, hstep⟩

/-- Total-variation convergence of the quantized perturbation CTMC to `perturbedDist` whenever `ρ`
is strictly positive on quantized levels, `adj` is symmetric, irreflexive, connected, and every
state has a neighbor. -/
theorem tendsto_perturbedGenerator_ctmcMaxTvDist [Fintype V] [DecidableEq V] [Nonempty V]
    {adj : V → V → Prop} (hadj : ∀ u w, adj u w → adj w u) (hirr : ∀ v : V, ¬ adj v v)
    (hconn : ∀ u w : V, Relation.ReflTransGen adj u w) (hdeg : ∀ v : V, ∃ w : V, adj v w)
    (Φ : V → ℝ) (a : V → ℕ) (ψ : V → ℝ) {ρ : V → ℤ → ℝ}
    (hρ_pos : ∀ v n, -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 < ρ v n)
    (hρ_sum : ∀ v, ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n = 1) (β : ℝ) :
    Filter.Tendsto
      ((perturbedGenerator adj Φ a ψ ρ β).ctmcMaxTvDist (perturbedDist Φ a ψ ρ β))
      Filter.atTop (nhds 0) := by
  have hρ_nn : ∀ v n, -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 ≤ ρ v n :=
    fun v n h1 h2 ↦ (hρ_pos v n h1 h2).le
  let _ : Nonempty (PerturbedState V a) :=
    ⟨⟨Classical.arbitrary V, Classical.arbitrary (QuantizedErrorIndex (a (Classical.arbitrary V)))⟩⟩
  set Q := perturbedGenerator adj Φ a ψ ρ β
  let Λ : ℝ := Matrix.maxDepartureRate Q + 1
  have hΛ_gt : Matrix.maxDepartureRate Q < Λ := lt_add_one _
  have hQ : Q.IsMarkovGenerator := isMarkovGenerator_perturbedGenerator adj Φ a ψ hρ_nn β
  have hΛ0 : 0 < Λ := (Matrix.maxDepartureRate_nonneg hQ.isMetzler).trans_lt hΛ_gt
  have hdep : ∀ x, Matrix.departureRate Q x < Λ := fun x ↦
    (Matrix.departureRate_le_maxDepartureRate Q x).trans_lt hΛ_gt
  set P := Matrix.uniformizedChain Q Λ
  have hP_nonneg : ∀ x y, 0 ≤ P x y :=
    (Matrix.isStochasticMatrix_uniformizedChain hQ hΛ0 fun x ↦ (hdep x).le).nonneg
  have hP_diag (x : PerturbedState V a) : 0 < P x x := by
    dsimp only [P]
    rw [Matrix.uniformizedChain_diag, hQ.diag_eq_neg_departureRate x]
    have hdiv : Matrix.departureRate Q x / Λ < 1 := (div_lt_one hΛ0).mpr (hdep x)
    linarith [show Λ⁻¹ * -Matrix.departureRate Q x = -(Matrix.departureRate Q x / Λ) by ring]
  have hP_step {x y : PerturbedState V a} (hadj_xy : adj x.1 y.1) : 0 < P x y := by
    have hne : x ≠ y := fun heq ↦ hirr x.1 (congrArg Sigma.fst heq ▸ hadj_xy)
    dsimp only [P]
    rw [Matrix.uniformizedChain_of_ne Q Λ hne]
    dsimp only [Q]
    rw [perturbedGenerator_of_ne adj Φ a ψ ρ β hne, perturbedRateKernel_of_adj Φ a ψ ρ β hadj_xy]
    have hy := Finset.mem_Icc.mp y.2.2
    exact mul_pos (inv_pos.mpr hΛ0) (mul_pos (Real.exp_pos _) (hρ_pos y.1 y.2.1 hy.1 hy.2))
  have hIrr : P.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hP_nonneg]
    intro x y
    obtain ⟨g, N, hN, hg0, hgN, hg_step⟩ :=
      exists_adj_chain_of_reflTransGen hadj hconn hdeg x.1 y.1
    let zeroIdx : ∀ v : V, QuantizedErrorIndex (a v) :=
      fun v ↦ ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let G : ℕ → PerturbedState V a := fun t ↦
      if t = 0 then x else if t = N then y else ⟨g t, zeroIdx (g t)⟩
    have hG0 : G 0 = x := by simp [G]
    have hGN : G N = y := by simp [G, show N ≠ 0 by omega]
    have hG_fst : ∀ t : ℕ, (G t).1 = g t := fun t ↦ by
      dsimp only [G]
      split_ifs with ht0 htN
      · subst ht0; exact hg0.symm
      · subst htN; exact hgN.symm
      · rfl
    have hG_pos : ∀ t < N, 0 < P (G t) (G (t + 1)) := fun t ht ↦ by
      refine hP_step ?_
      rw [hG_fst t, hG_fst (t + 1)]
      exact hg_step t ht
    have hpow : 0 < (P ^ N) x y := by
      rw [← hG0, ← hGN]
      exact pow_apply_pos_of_chain hP_nonneg G N hG_pos
    exact ⟨N, hN, hpow⟩
  have hAp : P.IsAperiodic :=
    fun x ↦ ⟨0, fun k _ ↦ pow_diag_pos_of_diag_pos hP_nonneg hP_diag x k⟩
  have hPrim : P.IsPrimitive :=
    (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hIrr, hAp⟩
  exact Matrix.tendsto_ctmcMaxTvDist_of_isPrimitive hQ hΛ0 (fun x ↦ (hdep x).le) hPrim
    (perturbedDist_vecMul_perturbedGenerator_eq_zero hadj Φ a ψ hρ_nn β)
    (isProbDist_perturbedDist Φ a ψ hρ_nn hρ_sum β)

/-! ### 2. Marginal Stationary Distribution (`perturbedLumpedDist`) -/

/-- Exponentially weighted perturbation factor
`σ v = ∑ n ∈ [-a v, a v], ρ v n * exp (β * (n / a v) * ψ v)` for the lumped distribution. -/
noncomputable def perturbedWeightFactor (a : V → ℕ) (ψ : V → ℝ)
    (ρ : V → ℤ → ℝ) (β : ℝ) (v : V) : ℝ :=
  ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ),
    ρ v n * Real.exp (β * ((n : ℝ) / (a v : ℝ)) * ψ v)

/-- Definitional expansion of `perturbedWeightFactor`. -/
lemma perturbedWeightFactor_def (a : V → ℕ) (ψ : V → ℝ) (ρ : V → ℤ → ℝ) (β : ℝ) (v : V) :
    perturbedWeightFactor a ψ ρ β v = ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ),
      ρ v n * Real.exp (β * ((n : ℝ) / (a v : ℝ)) * ψ v) :=
  rfl

/-- `perturbedWeightFactor a ψ ρ β v` is strictly positive whenever `ρ v` is a probability
distribution on `[-a v, a v]`. -/
lemma perturbedWeightFactor_pos (a : V → ℕ) (ψ : V → ℝ) {ρ : V → ℤ → ℝ}
    (hρ_nn : ∀ v n, -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 ≤ ρ v n)
    (hρ_sum : ∀ v, ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n = 1) (β : ℝ) (v : V) :
    0 < perturbedWeightFactor a ψ ρ β v := by
  have hne : ∃ n₀ ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n₀ ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ h n hn
    linarith [hρ_sum v]
  obtain ⟨n₀, hn₀_mem, hn₀_ne⟩ := hne
  have hn₀_icc := Finset.mem_Icc.mp hn₀_mem
  have hpos : 0 < ρ v n₀ := lt_of_le_of_ne (hρ_nn v n₀ hn₀_icc.1 hn₀_icc.2) (Ne.symm hn₀_ne)
  refine Finset.sum_pos' (fun n hn ↦ ?_) ⟨n₀, hn₀_mem, mul_pos hpos (Real.exp_pos _)⟩
  have hnicc := Finset.mem_Icc.mp hn
  exact mul_nonneg (hρ_nn v n hnicc.1 hnicc.2) (Real.exp_pos _).le

/-- Two-sided bound `exp (-(β * ψMax)) ≤ perturbedWeightFactor a ψ ρ β v ≤ exp (β * ψMax)`. -/
lemma perturbedWeightFactor_bounds (a : V → ℕ) (ψ : V → ℝ) {ρ : V → ℤ → ℝ}
    {β ψMax : ℝ} (ha : ∀ v, 0 < a v) (hψ_nn : ∀ v, 0 ≤ ψ v) (hψ_le : ∀ v, ψ v ≤ ψMax)
    (hρ_nn : ∀ v n, -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 ≤ ρ v n)
    (hρ_sum : ∀ v, ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n = 1)
    (hβ : 0 ≤ β) (v : V) :
    Real.exp (-(β * ψMax)) ≤ perturbedWeightFactor a ψ ρ β v ∧
      perturbedWeightFactor a ψ ρ β v ≤ Real.exp (β * ψMax) := by
  have ha_pos : (0 : ℝ) < (a v : ℝ) := Nat.cast_pos.mpr (ha v)
  have hβψ : 0 ≤ β * ψ v := mul_nonneg hβ (hψ_nn v)
  have hexp_bounds : ∀ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ),
      Real.exp (-(β * ψMax)) ≤ Real.exp (β * ((n : ℝ) / (a v : ℝ)) * ψ v) ∧
        Real.exp (β * ((n : ℝ) / (a v : ℝ)) * ψ v) ≤ Real.exp (β * ψMax) := by
    intro n hn_mem
    have hn := Finset.mem_Icc.mp hn_mem
    have hn1 : -(a v : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hn2 : (n : ℝ) ≤ (a v : ℝ) := by exact_mod_cast hn.2
    have hdiv1 : -1 ≤ (n : ℝ) / (a v : ℝ) := by rw [le_div_iff₀ ha_pos]; linarith
    have hdiv2 : (n : ℝ) / (a v : ℝ) ≤ 1 := by rw [div_le_iff₀ ha_pos]; linarith
    have h1 : -(β * ψMax) ≤ β * ((n : ℝ) / (a v : ℝ)) * ψ v := by
      have hmid : -(β * ψ v) ≤ (β * ψ v) * ((n : ℝ) / (a v : ℝ)) := by nlinarith
      have hmax : -(β * ψMax) ≤ -(β * ψ v) := by nlinarith [hψ_le v]
      linarith [show β * ((n : ℝ) / (a v : ℝ)) * ψ v = (β * ψ v) * ((n : ℝ) / (a v : ℝ)) by ring]
    have h2 : β * ((n : ℝ) / (a v : ℝ)) * ψ v ≤ β * ψMax := by
      have hmid : (β * ψ v) * ((n : ℝ) / (a v : ℝ)) ≤ β * ψ v := by nlinarith
      have hmax : β * ψ v ≤ β * ψMax := by nlinarith [hψ_le v]
      linarith [show β * ((n : ℝ) / (a v : ℝ)) * ψ v = (β * ψ v) * ((n : ℝ) / (a v : ℝ)) by ring]
    exact ⟨Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2⟩
  refine ⟨?_, ?_⟩
  · calc Real.exp (-(β * ψMax))
        = (∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n) * Real.exp (-(β * ψMax)) := by
          rw [hρ_sum v, one_mul]
      _ = ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n * Real.exp (-(β * ψMax)) :=
          Finset.sum_mul _ _ _
      _ ≤ perturbedWeightFactor a ψ ρ β v :=
          Finset.sum_le_sum fun n hn ↦
            let hnicc := Finset.mem_Icc.mp hn
            mul_le_mul_of_nonneg_left (hexp_bounds n hn).1 (hρ_nn v n hnicc.1 hnicc.2)
  · calc perturbedWeightFactor a ψ ρ β v
        ≤ ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n * Real.exp (β * ψMax) :=
          Finset.sum_le_sum fun n hn ↦
            let hnicc := Finset.mem_Icc.mp hn
            mul_le_mul_of_nonneg_left (hexp_bounds n hn).2 (hρ_nn v n hnicc.1 hnicc.2)
      _ = (∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n) * Real.exp (β * ψMax) :=
          (Finset.sum_mul _ _ _).symm
      _ = Real.exp (β * ψMax) := by rw [hρ_sum v, one_mul]

/-- Marginal (lumped) stationary distribution `π̄_v = ∑_{n=-a_v}^{a_v} π_{v_n}` of the perturbed
CTMC over configurations `V`. -/
noncomputable def perturbedLumpedDist [Fintype V] [DecidableEq V] (Φ : V → ℝ) (a : V → ℕ)
    (ψ : V → ℝ) (ρ : V → ℤ → ℝ) (β : ℝ) : V → ℝ :=
  ProbabilityTheory.lumpedDist (perturbedDist Φ a ψ ρ β) Sigma.fst

/-- Definitional expansion of `perturbedLumpedDist`. -/
lemma perturbedLumpedDist_def [Fintype V] [DecidableEq V] (Φ : V → ℝ) (a : V → ℕ) (ψ : V → ℝ)
    (ρ : V → ℤ → ℝ) (β : ℝ) :
    perturbedLumpedDist Φ a ψ ρ β =
      ProbabilityTheory.lumpedDist (perturbedDist Φ a ψ ρ β) Sigma.fst :=
  rfl

/-- `perturbedLumpedDist` is a valid probability distribution on `V`. -/
theorem isProbDist_perturbedLumpedDist [Fintype V] [DecidableEq V] [Nonempty V] (Φ : V → ℝ)
    (a : V → ℕ) (ψ : V → ℝ) {ρ : V → ℤ → ℝ}
    (hρ_nn : ∀ v n, -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 ≤ ρ v n)
    (hρ_sum : ∀ v, ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n = 1) (β : ℝ) :
    ProbabilityTheory.IsProbDist (perturbedLumpedDist Φ a ψ ρ β) :=
  ProbabilityTheory.isProbWeight_lumpedDist (isProbDist_perturbedDist Φ a ψ hρ_nn hρ_sum β)
    Sigma.fst

private lemma sum_fiber_sigma_fst [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ w, Fintype (α w)] (f : (w : V) × α w → ℝ) (v : V) :
    ∑ x ∈ Finset.univ.filter (fun x : (w : V) × α w ↦ x.1 = v), f x = ∑ y : α v, f ⟨v, y⟩ := by
  rw [Finset.sum_filter, Fintype.sum_sigma]
  have hinner : ∀ x : V,
      (∑ y : α x, if x = v then f ⟨x, y⟩ else 0) = if x = v then ∑ y : α x, f ⟨x, y⟩ else 0 := by
    intro x
    split_ifs <;> simp
  simp [hinner]

private lemma sum_perturbed_fiber (Φ : V → ℝ) (a : V → ℕ) (ψ : V → ℝ)
    (ρ : V → ℤ → ℝ) (β : ℝ) (w : V) :
    ∑ y : QuantizedErrorIndex (a w),
        Real.exp (β * perturbedConfigVal Φ a ψ ⟨w, y⟩) * ρ w y.1 =
      perturbedWeightFactor a ψ ρ β w * Real.exp (β * Φ w) := by
  have hterm : ∀ y : QuantizedErrorIndex (a w),
      Real.exp (β * perturbedConfigVal Φ a ψ ⟨w, y⟩) * ρ w y.1 =
        (ρ w y.1 * Real.exp (β * ((y.1 : ℝ) / (a w : ℝ)) * ψ w)) * Real.exp (β * Φ w) := by
    intro y
    rw [perturbedConfigVal_def]
    have harg : β * (Φ w + ((y.1 : ℝ) / (a w : ℝ)) * ψ w) =
        β * ((y.1 : ℝ) / (a w : ℝ)) * ψ w + β * Φ w := by ring
    rw [harg, Real.exp_add]
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  rw [sum_quantized_eq_sum_Icc (a w)
      (fun n ↦ ρ w n * Real.exp (β * ((n : ℝ) / (a w : ℝ)) * ψ w)),
    perturbedWeightFactor_def]

/-- Exact marginal stationary distribution formula:
`perturbedLumpedDist Φ a ψ ρ β v = σ_v exp (β Φ_v) / ∑ w, σ_w exp (β Φ_w)`. -/
theorem perturbedLumpedDist_eq [Fintype V] [DecidableEq V] (Φ : V → ℝ) (a : V → ℕ) (ψ : V → ℝ)
    (ρ : V → ℤ → ℝ) (β : ℝ) (v : V) :
    perturbedLumpedDist Φ a ψ ρ β v =
      (perturbedWeightFactor a ψ ρ β v * Real.exp (β * Φ v)) /
        ∑ w : V, perturbedWeightFactor a ψ ρ β w * Real.exp (β * Φ w) := by
  rw [perturbedLumpedDist_def, ProbabilityTheory.lumpedDist_apply]
  simp_rw [perturbedDist_def, ← Finset.sum_div]
  rw [sum_fiber_sigma_fst (fun x ↦ Real.exp (β * perturbedConfigVal Φ a ψ x) * ρ x.1 x.2.1) v,
    Fintype.sum_sigma]
  congr 1
  · exact sum_perturbed_fiber Φ a ψ ρ β v
  · exact Finset.sum_congr rfl fun w _ ↦ sum_perturbed_fiber Φ a ψ ρ β w

/-! ### 3. Total-Variation and Repaired Revenue-Gap Bounds (Equations (24)–(25)) -/

/-- General size-independent total-variation bound between a Gibbs–Boltzmann distribution
`Finset.univ.softmax f` and its factor-reweighted version `σ v * exp (f v) / ∑ w, σ w * exp (f w)`
whenever `exp (-c) ≤ σ v ≤ exp c` (`0 ≤ c`). -/
theorem tvDistVec_softmax_reweighted_le [Fintype V] [Nonempty V] (f σ : V → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hσ : ∀ v, Real.exp (-c) ≤ σ v ∧ σ v ≤ Real.exp c) :
    ProbabilityTheory.tvDistVec (Finset.univ.softmax f)
      (fun v ↦ (σ v * Real.exp (f v)) / ∑ w : V, σ w * Real.exp (f w)) ≤
      1 - Real.exp (-2 * c) := by
  let π₁ : V → ℝ := Finset.univ.softmax f
  let Z₁ : ℝ := ∑ w : V, Real.exp (f w)
  let Z₂ : ℝ := ∑ w : V, σ w * Real.exp (f w)
  let π₂ : V → ℝ := fun v ↦ (σ v * Real.exp (f v)) / Z₂
  have hZ₁_pos : 0 < Z₁ := Finset.sum_exp_pos Finset.univ_nonempty f
  have hσ_pos : ∀ w, 0 < σ w := fun w ↦ (Real.exp_pos (-c)).trans_le (hσ w).1
  have hZ₂_pos : 0 < Z₂ := Finset.sum_pos'
    (fun w _ ↦ mul_nonneg (hσ_pos w).le (Real.exp_pos _).le)
    ⟨Classical.arbitrary V, Finset.mem_univ _, mul_pos (hσ_pos _) (Real.exp_pos _)⟩
  have hZ₂_le : Z₂ ≤ Real.exp c * Z₁ := by
    calc Z₂ = ∑ w : V, σ w * Real.exp (f w) := rfl
      _ ≤ ∑ w : V, Real.exp c * Real.exp (f w) :=
          Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right (hσ w).2 (Real.exp_pos _).le
      _ = Real.exp c * Z₁ := (Finset.mul_sum _ _ _).symm
  have hZ₂_ge : Real.exp (-c) * Z₁ ≤ Z₂ := by
    calc Real.exp (-c) * Z₁ = ∑ w : V, Real.exp (-c) * Real.exp (f w) := Finset.mul_sum _ _ _
      _ ≤ ∑ w : V, σ w * Real.exp (f w) :=
          Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right (hσ w).1 (Real.exp_pos _).le
  have hexp_mul₁ : Real.exp (-2 * c) * Real.exp c = Real.exp (-c) := by
    rw [← Real.exp_add]; congr 1; ring
  have hπ₁_nn : ∀ v, 0 ≤ π₁ v := Finset.softmax_nonneg Finset.univ f
  have hπ₂_nn : ∀ v, 0 ≤ π₂ v := fun v ↦
    div_nonneg (mul_nonneg (hσ_pos v).le (Real.exp_pos _).le) hZ₂_pos.le
  have hπ₁_sum : ∑ v : V, π₁ v = 1 := Finset.sum_softmax Finset.univ_nonempty f
  have hπ₂_sum : ∑ v : V, π₂ v = 1 := by
    dsimp only [π₂]
    rw [← Finset.sum_div]
    exact div_self hZ₂_pos.ne'
  have hlower₁ : ∀ v : V, Real.exp (-2 * c) * π₁ v ≤ π₂ v := by
    intro v
    dsimp only [π₁, π₂]
    rw [Finset.softmax_apply]
    change Real.exp (-2 * c) * (Real.exp (f v) / Z₁) ≤ σ v * Real.exp (f v) / Z₂
    rw [← mul_div_assoc, div_le_div_iff₀ hZ₁_pos hZ₂_pos]
    have hZ_cmp : Real.exp (-2 * c) * Z₂ ≤ σ v * Z₁ := by
      calc Real.exp (-2 * c) * Z₂ ≤ Real.exp (-2 * c) * (Real.exp c * Z₁) :=
            mul_le_mul_of_nonneg_left hZ₂_le (Real.exp_pos _).le
        _ = Real.exp (-c) * Z₁ := by rw [← mul_assoc, hexp_mul₁]
        _ ≤ σ v * Z₁ := mul_le_mul_of_nonneg_right (hσ v).1 hZ₁_pos.le
    calc Real.exp (-2 * c) * Real.exp (f v) * Z₂
        = Real.exp (f v) * (Real.exp (-2 * c) * Z₂) := by ring
      _ ≤ Real.exp (f v) * (σ v * Z₁) := mul_le_mul_of_nonneg_left hZ_cmp (Real.exp_pos _).le
      _ = σ v * Real.exp (f v) * Z₁ := by ring
  have hlower₂ : ∀ v : V, Real.exp (-2 * c) * π₂ v ≤ π₁ v := by
    intro v
    dsimp only [π₁, π₂]
    rw [Finset.softmax_apply]
    change Real.exp (-2 * c) * (σ v * Real.exp (f v) / Z₂) ≤ Real.exp (f v) / Z₁
    rw [← mul_div_assoc, div_le_div_iff₀ hZ₂_pos hZ₁_pos]
    have hZ_cmp : Real.exp (-2 * c) * σ v * Z₁ ≤ Z₂ := by
      calc Real.exp (-2 * c) * σ v * Z₁ ≤ Real.exp (-2 * c) * Real.exp c * Z₁ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hσ v).2 (Real.exp_pos _).le) hZ₁_pos.le
        _ = Real.exp (-c) * Z₁ := by rw [hexp_mul₁]
        _ ≤ Z₂ := hZ₂_ge
    calc Real.exp (-2 * c) * (σ v * Real.exp (f v)) * Z₁
        = Real.exp (f v) * (Real.exp (-2 * c) * σ v * Z₁) := by ring
      _ ≤ Real.exp (f v) * Z₂ := mul_le_mul_of_nonneg_left hZ_cmp (Real.exp_pos _).le
  have hexp_le_one : Real.exp (-2 * c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hrhs_nn : 0 ≤ 1 - Real.exp (-2 * c) := sub_nonneg.mpr hexp_le_one
  change ProbabilityTheory.tvDistVec π₁ π₂ ≤ 1 - Real.exp (-2 * c)
  rw [ProbabilityTheory.tvDistVec_eq_sup' (by rw [hπ₁_sum, hπ₂_sum])]
  refine Finset.sup'_le _ _ fun A _ ↦ abs_le.mpr ⟨?_, ?_⟩
  · have hA : ∑ v ∈ A, (π₂ v - π₁ v) ≤ 1 - Real.exp (-2 * c) := by
      calc ∑ v ∈ A, (π₂ v - π₁ v)
          ≤ ∑ v ∈ A, (1 - Real.exp (-2 * c)) * π₂ v :=
            Finset.sum_le_sum fun v _ ↦ by linarith [hlower₂ v]
        _ = (1 - Real.exp (-2 * c)) * ∑ v ∈ A, π₂ v := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 - Real.exp (-2 * c)) * ∑ v : V, π₂ v :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg hπ₂_nn) hrhs_nn
        _ = 1 - Real.exp (-2 * c) := by rw [hπ₂_sum, mul_one]
    linarith [show ∑ v ∈ A, (π₁ v - π₂ v) = -∑ v ∈ A, (π₂ v - π₁ v) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  · calc ∑ v ∈ A, (π₁ v - π₂ v)
        ≤ ∑ v ∈ A, (1 - Real.exp (-2 * c)) * π₁ v :=
          Finset.sum_le_sum fun v _ ↦ by linarith [hlower₁ v]
      _ = (1 - Real.exp (-2 * c)) * ∑ v ∈ A, π₁ v := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 - Real.exp (-2 * c)) * ∑ v : V, π₁ v :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg hπ₁_nn) hrhs_nn
      _ = 1 - Real.exp (-2 * c) := by rw [hπ₁_sum, mul_one]

private lemma mapStationaryDist_coe_eq_univ_softmax {K : ℕ} (net : MECNetwork K) (β : ℝ)
    (v : VmConfig K net.totalVMs) :
    (Finset.univ : Finset (VmConfig K net.totalVMs)).softmax
      (fun w ↦ β * npOptRev net w.1) v = mapStationaryDist net β v.1 := by
  rw [Finset.softmax_apply, mapStationaryDist_apply]
  congr 1
  exact Finset.sum_coe_sort (vmConfigFinset K net.totalVMs)
    (fun w ↦ Real.exp (β * npOptRev net w))

/-- Size-independent total-variation perturbation bound on `MECNetwork`:
`d_TV (π^*, π̄) ≤ 1 - exp (-2 * β * ψMax)`. -/
theorem tvDistVec_mapStationaryDist_perturbedLumpedDist_le {K : ℕ} (net : MECNetwork K)
    (hK : 0 < K) (a : VmConfig K net.totalVMs → ℕ) (ψ : VmConfig K net.totalVMs → ℝ)
    {ρ : VmConfig K net.totalVMs → ℤ → ℝ} {β ψMax : ℝ}
    (ha : ∀ v, 0 < a v) (hψ_nn : ∀ v, 0 ≤ ψ v) (hψ_le : ∀ v, ψ v ≤ ψMax)
    (hρ_nn : ∀ v n, -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 ≤ ρ v n)
    (hρ_sum : ∀ v, ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n = 1) (hβ : 0 ≤ β) :
    ProbabilityTheory.tvDistVec
      (fun v : VmConfig K net.totalVMs ↦ mapStationaryDist net β v.1)
      (perturbedLumpedDist (fun v ↦ npOptRev net v.1) a ψ ρ β) ≤
      1 - Real.exp (-2 * β * ψMax) := by
  let _ : Nonempty (VmConfig K net.totalVMs) :=
    (vmConfigFinset_nonempty K net.totalVMs hK).to_subtype
  have hσ := fun v ↦ perturbedWeightFactor_bounds a ψ ha hψ_nn hψ_le hρ_nn hρ_sum hβ v
  have hψMax : 0 ≤ ψMax := (hψ_nn (Classical.arbitrary _)).trans (hψ_le _)
  have h1 : (fun v : VmConfig K net.totalVMs ↦ mapStationaryDist net β v.1) =
      Finset.univ.softmax (fun w ↦ β * npOptRev net w.1) :=
    funext fun v ↦ (mapStationaryDist_coe_eq_univ_softmax net β v).symm
  have h2 : perturbedLumpedDist (fun v ↦ npOptRev net v.1) a ψ ρ β =
      fun v ↦ (perturbedWeightFactor a ψ ρ β v * Real.exp (β * npOptRev net v.1)) /
        ∑ w : VmConfig K net.totalVMs,
          perturbedWeightFactor a ψ ρ β w * Real.exp (β * npOptRev net w.1) :=
    funext fun v ↦ perturbedLumpedDist_eq _ a ψ ρ β v
  rw [h1, h2]
  simpa only [neg_mul, mul_assoc] using tvDistVec_softmax_reweighted_le
    (fun w : VmConfig K net.totalVMs ↦ β * npOptRev net w.1)
    (perturbedWeightFactor a ψ ρ β) (mul_nonneg hβ hψMax) hσ

/-- Expected true-revenue gap bound between two probability distributions:
`|∑ v, π₁ v * Φ v - ∑ v, π₂ v * Φ v| ≤ ΦMax * tvDistVec π₁ π₂` whenever `0 ≤ Φ v ≤ ΦMax`. -/
theorem abs_expected_true_rev_sub_le [Fintype V] [Nonempty V] {π₁ π₂ Φ : V → ℝ}
    (hπ₁ : ProbabilityTheory.IsProbDist π₁) (hπ₂ : ProbabilityTheory.IsProbDist π₂)
    {ΦMax : ℝ} (hΦ_nn : ∀ v, 0 ≤ Φ v) (hΦ_le : ∀ v, Φ v ≤ ΦMax) :
    |∑ v : V, π₁ v * Φ v - ∑ v : V, π₂ v * Φ v| ≤
      ΦMax * ProbabilityTheory.tvDistVec π₁ π₂ := by
  classical
  have hone_side : ∀ {p q : V → ℝ}, ProbabilityTheory.IsProbDist p →
      ProbabilityTheory.IsProbDist q →
      ∑ v : V, p v * Φ v - ∑ v : V, q v * Φ v ≤ ΦMax * ProbabilityTheory.tvDistVec p q := by
    intro p q hp hq
    let A := Finset.univ.filter (fun v : V ↦ q v ≤ p v)
    have hsplit : ∑ v : V, (p v - q v) * Φ v =
        ∑ v ∈ A, (p v - q v) * Φ v + ∑ v ∈ Finset.univ \ A, (p v - q v) * Φ v := by
      rw [← Finset.sum_sdiff (Finset.subset_univ A), add_comm]
    have hA : ∑ v ∈ A, (p v - q v) * Φ v ≤ ΦMax * ProbabilityTheory.tvDistVec p q := by
      have hΦMax_nn : 0 ≤ ΦMax := (hΦ_nn (Classical.arbitrary V)).trans (hΦ_le _)
      calc ∑ v ∈ A, (p v - q v) * Φ v
          ≤ ∑ v ∈ A, (p v - q v) * ΦMax := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have hle : q v ≤ p v := (Finset.mem_filter.mp hv).2
            exact mul_le_mul_of_nonneg_left (hΦ_le v) (sub_nonneg.mpr hle)
        _ = (∑ v ∈ A, (p v - q v)) * ΦMax := (Finset.sum_mul _ _ _).symm
        _ = ΦMax * ∑ v ∈ A, (p v - q v) := mul_comm _ _
        _ ≤ ΦMax * |∑ v ∈ A, (p v - q v)| := mul_le_mul_of_nonneg_left (le_abs_self _) hΦMax_nn
        _ ≤ ΦMax * ProbabilityTheory.tvDistVec p q :=
            mul_le_mul_of_nonneg_left
              (ProbabilityTheory.abs_sum_sub_le_tvDistVec (by rw [hp.2, hq.2]) A) hΦMax_nn
    have hB : ∑ v ∈ Finset.univ \ A, (p v - q v) * Φ v ≤ 0 := by
      refine Finset.sum_nonpos fun v hv ↦ ?_
      have hnot : ¬ q v ≤ p v := fun h ↦ (Finset.mem_sdiff.mp hv).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (lt_of_not_ge hnot).le) (hΦ_nn v)
    have hdiff : ∑ v : V, p v * Φ v - ∑ v : V, q v * Φ v = ∑ v : V, (p v - q v) * Φ v := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    linarith [hdiff, hsplit, hA, hB]
  rw [abs_sub_le_iff]
  refine ⟨hone_side hπ₁ hπ₂, ?_⟩
  rw [ProbabilityTheory.tvDistVec_comm]
  exact hone_side hπ₂ hπ₁

/-- Repaired expected perturbed-revenue gap bound with `+ ψMax`:
comparing the true expected revenue under `π₁` against the perturbed expected revenue under the
expanded stationary distribution `perturbedDist Φ a ψ ρ β` incurs at most
`ΦMax * tvDistVec π₁ π̄ + ψMax` (specializing `π₁ = mapStationaryDist` yields the
`2 * ΦMax * (1 - exp (-2 * β * ψMax)) + ψMax` bound in
`abs_expected_perturbed_rev_sub_mapStationaryDist_le_two_mul`). -/
theorem abs_expected_perturbed_rev_sub_le [Fintype V] [DecidableEq V] [Nonempty V] {π₁ : V → ℝ}
    (Φ : V → ℝ) (a : V → ℕ) (ψ : V → ℝ) {ρ : V → ℤ → ℝ} {β ΦMax ψMax : ℝ}
    (hπ₁ : ProbabilityTheory.IsProbDist π₁)
    (ha : ∀ v, 0 < a v) (hψ_nn : ∀ v, 0 ≤ ψ v) (hψ_le : ∀ v, ψ v ≤ ψMax)
    (hΦ_nn : ∀ v, 0 ≤ Φ v) (hΦ_le : ∀ v, Φ v ≤ ΦMax)
    (hρ_nn : ∀ v n, -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 ≤ ρ v n)
    (hρ_sum : ∀ v, ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n = 1) :
    |∑ v : V, π₁ v * Φ v -
        ∑ x : PerturbedState V a,
          perturbedDist Φ a ψ ρ β x * perturbedConfigVal Φ a ψ x| ≤
      ΦMax * ProbabilityTheory.tvDistVec π₁ (perturbedLumpedDist Φ a ψ ρ β) + ψMax := by
  let π := perturbedDist Φ a ψ ρ β
  let piBar := perturbedLumpedDist Φ a ψ ρ β
  have hπ_prob : ProbabilityTheory.IsProbDist π := isProbDist_perturbedDist Φ a ψ hρ_nn hρ_sum β
  have hpiBar_prob : ProbabilityTheory.IsProbDist piBar :=
    isProbDist_perturbedLumpedDist Φ a ψ hρ_nn hρ_sum β
  have hlump_exp : ∑ x : PerturbedState V a, π x * Φ x.1 = ∑ v : V, piBar v * Φ v := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [piBar]
    rw [perturbedLumpedDist_def, ProbabilityTheory.lumpedDist_apply,
      sum_fiber_sigma_fst (fun x ↦ π x) v, Finset.sum_mul]
  have herr_exp :
      |∑ x : PerturbedState V a, π x * Φ x.1 -
          ∑ x : PerturbedState V a, π x * perturbedConfigVal Φ a ψ x| ≤ ψMax := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ x : PerturbedState V a, (π x * Φ x.1 - π x * perturbedConfigVal Φ a ψ x)|
        ≤ ∑ x : PerturbedState V a, |π x * Φ x.1 - π x * perturbedConfigVal Φ a ψ x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : PerturbedState V a, π x * ψMax := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hπ_prob.1 x), abs_sub_comm]
          exact mul_le_mul_of_nonneg_left
            ((abs_perturbedConfigVal_sub_le Φ a ψ ha hψ_nn x).trans (hψ_le x.1)) (hπ_prob.1 x)
      _ = (∑ x : PerturbedState V a, π x) * ψMax := (Finset.sum_mul _ _ _).symm
      _ = ψMax := by rw [hπ_prob.2, one_mul]
  have htrue := abs_expected_true_rev_sub_le hπ₁ hpiBar_prob hΦ_nn hΦ_le
  have htri := abs_sub_le (∑ v : V, π₁ v * Φ v) (∑ v : V, piBar v * Φ v)
    (∑ x : PerturbedState V a, π x * perturbedConfigVal Φ a ψ x)
  rw [← hlump_exp] at htrue htri
  linarith

/-- Repaired pointwise perturbed-revenue gap bound with `+ ψMax`:
for every configuration `v : V`, `|π₁ v * Φ v - π₂ v * phiBar v| ≤ ΦMax * tvDistVec π₁ π₂ + ψMax`
whenever `|Φ v| ≤ ΦMax` and `|phiBar v - Φ v| ≤ ψMax`. -/
theorem abs_pointwise_perturbed_rev_sub_le [Fintype V] {π₁ π₂ Φ phiBar : V → ℝ}
    (hπ₁ : ProbabilityTheory.IsProbDist π₁) (hπ₂ : ProbabilityTheory.IsProbDist π₂)
    {ΦMax ψMax : ℝ} (hΦ : ∀ v, |Φ v| ≤ ΦMax) (hphiBar : ∀ v, |phiBar v - Φ v| ≤ ψMax) (v : V) :
    |π₁ v * Φ v - π₂ v * phiBar v| ≤ ΦMax * ProbabilityTheory.tvDistVec π₁ π₂ + ψMax := by
  have hdiff : |π₁ v - π₂ v| ≤ ProbabilityTheory.tvDistVec π₁ π₂ := by
    have hsum := @ProbabilityTheory.abs_sum_sub_le_tvDistVec V _ π₁ π₂
      (hπ₁.2.trans hπ₂.2.symm) ({v} : Finset V)
    simpa only [Finset.sum_singleton] using hsum
  have hπ₂_le : π₂ v ≤ 1 := by
    have hle := Finset.single_le_sum (fun w _ ↦ hπ₂.1 w) (Finset.mem_univ v)
    linarith [hπ₂.2]
  have hid : π₁ v * Φ v - π₂ v * phiBar v = (π₁ v - π₂ v) * Φ v + π₂ v * (Φ v - phiBar v) := by
    ring
  calc |π₁ v * Φ v - π₂ v * phiBar v|
      = |(π₁ v - π₂ v) * Φ v + π₂ v * (Φ v - phiBar v)| := by rw [hid]
    _ ≤ |(π₁ v - π₂ v) * Φ v| + |π₂ v * (Φ v - phiBar v)| := abs_add_le _ _
    _ = |π₁ v - π₂ v| * |Φ v| + π₂ v * |Φ v - phiBar v| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hπ₂.1 v)]
    _ ≤ ProbabilityTheory.tvDistVec π₁ π₂ * ΦMax + 1 * ψMax := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul hdiff (hΦ v) (abs_nonneg _) (ProbabilityTheory.tvDistVec_nonneg _ _)
        · rw [abs_sub_comm]
          exact mul_le_mul hπ₂_le (hphiBar v) (abs_nonneg _) zero_le_one
    _ = ΦMax * ProbabilityTheory.tvDistVec π₁ π₂ + ψMax := by ring

private lemma isProbDist_mapStationaryDist_coe {K : ℕ} (net : MECNetwork K) (hK : 0 < K) (β : ℝ) :
    ProbabilityTheory.IsProbDist
      (fun v : VmConfig K net.totalVMs ↦ mapStationaryDist net β v.1) := by
  refine ⟨fun v ↦ mapStationaryDist_nonneg net β v.1, ?_⟩
  rw [Finset.sum_coe_sort (vmConfigFinset K net.totalVMs) (mapStationaryDist net β)]
  exact sum_mapStationaryDist net hK β

/-- Expected true-revenue perturbation bound on `MECNetwork`:
`|∑ v, mapStationaryDist net β v.1 * npOptRev net v.1 - ∑ v, perturbedLumpedDist ... v * npOptRev|`
is at most `vpOptRev net hK * (1 - exp (-2 * β * ψMax))`. -/
theorem abs_expected_true_rev_sub_mapStationaryDist_le {K : ℕ} (net : MECNetwork K)
    (hK : 0 < K) (a : VmConfig K net.totalVMs → ℕ) (ψ : VmConfig K net.totalVMs → ℝ)
    {ρ : VmConfig K net.totalVMs → ℤ → ℝ} {β ψMax : ℝ}
    (ha : ∀ v, 0 < a v) (hψ_nn : ∀ v, 0 ≤ ψ v) (hψ_le : ∀ v, ψ v ≤ ψMax)
    (hρ_nn : ∀ v n, -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 ≤ ρ v n)
    (hρ_sum : ∀ v, ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n = 1) (hβ : 0 ≤ β) :
    |∑ v : VmConfig K net.totalVMs, mapStationaryDist net β v.1 * npOptRev net v.1 -
        ∑ v : VmConfig K net.totalVMs,
          perturbedLumpedDist (fun v ↦ npOptRev net v.1) a ψ ρ β v * npOptRev net v.1| ≤
      vpOptRev net hK * (1 - Real.exp (-2 * β * ψMax)) := by
  classical
  have hne : Nonempty (VmConfig K net.totalVMs) :=
    (vmConfigFinset_nonempty K net.totalVMs hK).to_subtype
  let v₀ : VmConfig K net.totalVMs := Classical.choice hne
  have hπ₁ := isProbDist_mapStationaryDist_coe net hK β
  have hπ₂ := isProbDist_perturbedLumpedDist (fun v ↦ npOptRev net v.1) a ψ hρ_nn hρ_sum β
  have hΦ_nn : ∀ v : VmConfig K net.totalVMs, 0 ≤ npOptRev net v.1 :=
    fun v ↦ npOptRev_nonneg net v.1
  have hΦ_le : ∀ v : VmConfig K net.totalVMs, npOptRev net v.1 ≤ vpOptRev net hK :=
    fun v ↦ npOptRev_le_vpOptRev net hK v.2
  have hΦMax_nn : 0 ≤ vpOptRev net hK := (hΦ_nn v₀).trans (hΦ_le v₀)
  exact (abs_expected_true_rev_sub_le hπ₁ hπ₂ hΦ_nn hΦ_le).trans
    (mul_le_mul_of_nonneg_left
      (tvDistVec_mapStationaryDist_perturbedLumpedDist_le net hK a ψ ha hψ_nn hψ_le hρ_nn hρ_sum hβ)
      hΦMax_nn)

/-- Repaired expected perturbed-revenue gap bound on `MECNetwork` with `+ ψMax`:
`|∑ v, mapStationaryDist net β v.1 * npOptRev net v.1 - ∑ x, perturbedDist * perturbedConfigVal|`
is at most `vpOptRev net hK * (1 - exp (-2 * β * ψMax)) + ψMax`. -/
theorem abs_expected_perturbed_rev_sub_mapStationaryDist_le {K : ℕ} (net : MECNetwork K)
    (hK : 0 < K) (a : VmConfig K net.totalVMs → ℕ) (ψ : VmConfig K net.totalVMs → ℝ)
    {ρ : VmConfig K net.totalVMs → ℤ → ℝ} {β ψMax : ℝ}
    (ha : ∀ v, 0 < a v) (hψ_nn : ∀ v, 0 ≤ ψ v) (hψ_le : ∀ v, ψ v ≤ ψMax)
    (hρ_nn : ∀ v n, -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 ≤ ρ v n)
    (hρ_sum : ∀ v, ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n = 1) (hβ : 0 ≤ β) :
    |∑ v : VmConfig K net.totalVMs, mapStationaryDist net β v.1 * npOptRev net v.1 -
        ∑ x : PerturbedState (VmConfig K net.totalVMs) a,
          perturbedDist (fun v ↦ npOptRev net v.1) a ψ ρ β x *
            perturbedConfigVal (fun v ↦ npOptRev net v.1) a ψ x| ≤
      vpOptRev net hK * (1 - Real.exp (-2 * β * ψMax)) + ψMax := by
  classical
  have hne : Nonempty (VmConfig K net.totalVMs) :=
    (vmConfigFinset_nonempty K net.totalVMs hK).to_subtype
  let v₀ : VmConfig K net.totalVMs := Classical.choice hne
  have hπ₁ := isProbDist_mapStationaryDist_coe net hK β
  have hΦ_nn : ∀ v : VmConfig K net.totalVMs, 0 ≤ npOptRev net v.1 :=
    fun v ↦ npOptRev_nonneg net v.1
  have hΦ_le : ∀ v : VmConfig K net.totalVMs, npOptRev net v.1 ≤ vpOptRev net hK :=
    fun v ↦ npOptRev_le_vpOptRev net hK v.2
  have hΦMax_nn : 0 ≤ vpOptRev net hK := (hΦ_nn v₀).trans (hΦ_le v₀)
  have hstep1 := @abs_expected_perturbed_rev_sub_le (VmConfig K net.totalVMs) _ _ _ _
    (fun v ↦ npOptRev net v.1) a ψ ρ β (vpOptRev net hK) ψMax
    hπ₁ ha hψ_nn hψ_le hΦ_nn hΦ_le hρ_nn hρ_sum
  have htv :=
    tvDistVec_mapStationaryDist_perturbedLumpedDist_le net hK a ψ ha hψ_nn hψ_le hρ_nn hρ_sum hβ
  have hstep2 :
      vpOptRev net hK *
        ProbabilityTheory.tvDistVec
          (fun v : VmConfig K net.totalVMs ↦ mapStationaryDist net β v.1)
          (perturbedLumpedDist (fun v ↦ npOptRev net v.1) a ψ ρ β) + ψMax ≤
      vpOptRev net hK * (1 - Real.exp (-2 * β * ψMax)) + ψMax :=
    add_le_add_left (mul_le_mul_of_nonneg_left htv hΦMax_nn) _
  exact hstep1.trans hstep2

/-- Repaired expected perturbed-revenue gap bound on `MECNetwork` in `2 * ΦMax` form with
`+ ψMax`. -/
theorem abs_expected_perturbed_rev_sub_mapStationaryDist_le_two_mul {K : ℕ} (net : MECNetwork K)
    (hK : 0 < K) (a : VmConfig K net.totalVMs → ℕ) (ψ : VmConfig K net.totalVMs → ℝ)
    {ρ : VmConfig K net.totalVMs → ℤ → ℝ} {β ψMax : ℝ}
    (ha : ∀ v, 0 < a v) (hψ_nn : ∀ v, 0 ≤ ψ v) (hψ_le : ∀ v, ψ v ≤ ψMax)
    (hρ_nn : ∀ v n, -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 ≤ ρ v n)
    (hρ_sum : ∀ v, ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n = 1) (hβ : 0 ≤ β) :
    |∑ v : VmConfig K net.totalVMs, mapStationaryDist net β v.1 * npOptRev net v.1 -
        ∑ x : PerturbedState (VmConfig K net.totalVMs) a,
          perturbedDist (fun v ↦ npOptRev net v.1) a ψ ρ β x *
            perturbedConfigVal (fun v ↦ npOptRev net v.1) a ψ x| ≤
      2 * vpOptRev net hK * (1 - Real.exp (-2 * β * ψMax)) + ψMax := by
  have hne : Nonempty (VmConfig K net.totalVMs) :=
    (vmConfigFinset_nonempty K net.totalVMs hK).to_subtype
  let v₀ : VmConfig K net.totalVMs := Classical.choice hne
  have hΦMax_nn : 0 ≤ vpOptRev net hK :=
    (npOptRev_nonneg net v₀.1).trans (npOptRev_le_vpOptRev net hK v₀.2)
  have hψMax : 0 ≤ ψMax := (hψ_nn v₀).trans (hψ_le v₀)
  have h1m_nn : 0 ≤ 1 - Real.exp (-2 * β * ψMax) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hbase := abs_expected_perturbed_rev_sub_mapStationaryDist_le net hK a ψ
    ha hψ_nn hψ_le hρ_nn hρ_sum hβ
  have hmul_nn : 0 ≤ vpOptRev net hK * (1 - Real.exp (-2 * β * ψMax)) :=
    mul_nonneg hΦMax_nn h1m_nn
  linarith [show 2 * vpOptRev net hK * (1 - Real.exp (-2 * β * ψMax)) =
    2 * (vpOptRev net hK * (1 - Real.exp (-2 * β * ψMax))) by ring]

/-- Repaired pointwise perturbed-revenue gap bound on `MECNetwork` in `2 * ΦMax` form with
`+ ψMax` (repaired Equation (25)): for every configuration `v : VmConfig K net.totalVMs`,
`|mapStationaryDist net β v.1 * npOptRev net v.1 -
  perturbedLumpedDist (fun w ↦ npOptRev net w.1) a ψ ρ β v * phiBar v| ≤
2 * vpOptRev net hK * (1 - Real.exp (-2 * β * ψMax)) + ψMax`
whenever `|phiBar v - npOptRev net v.1| ≤ ψMax` for all `v`. -/
theorem abs_pointwise_perturbed_rev_sub_mapStationaryDist_le_two_mul {K : ℕ}
    (net : MECNetwork K) (hK : 0 < K) (a : VmConfig K net.totalVMs → ℕ)
    (ψ : VmConfig K net.totalVMs → ℝ) {ρ : VmConfig K net.totalVMs → ℤ → ℝ}
    {β ψMax : ℝ} (phiBar : VmConfig K net.totalVMs → ℝ)
    (ha : ∀ v, 0 < a v) (hψ_nn : ∀ v, 0 ≤ ψ v) (hψ_le : ∀ v, ψ v ≤ ψMax)
    (hρ_nn : ∀ v n, -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 ≤ ρ v n)
    (hρ_sum : ∀ v, ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n = 1) (hβ : 0 ≤ β)
    (hphiBar : ∀ v, |phiBar v - npOptRev net v.1| ≤ ψMax)
    (v : VmConfig K net.totalVMs) :
    |mapStationaryDist net β v.1 * npOptRev net v.1 -
        perturbedLumpedDist (fun w ↦ npOptRev net w.1) a ψ ρ β v * phiBar v| ≤
      2 * vpOptRev net hK * (1 - Real.exp (-2 * β * ψMax)) + ψMax := by
  let _ : Nonempty (VmConfig K net.totalVMs) := ⟨v⟩
  have hπ₁ := isProbDist_mapStationaryDist_coe net hK β
  have hπ₂ := isProbDist_perturbedLumpedDist (fun w ↦ npOptRev net w.1) a ψ hρ_nn hρ_sum β
  have hΦ : ∀ w : VmConfig K net.totalVMs, |npOptRev net w.1| ≤ vpOptRev net hK := fun w ↦
    (abs_of_nonneg (npOptRev_nonneg net w.1)).symm ▸ npOptRev_le_vpOptRev net hK w.2
  have hΦMax_nn : 0 ≤ vpOptRev net hK := (abs_nonneg _).trans (hΦ v)
  have hψMax : 0 ≤ ψMax := (hψ_nn v).trans (hψ_le v)
  have h1m_nn : 0 ≤ 1 - Real.exp (-2 * β * ψMax) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hpt := abs_pointwise_perturbed_rev_sub_le hπ₁ hπ₂ hΦ hphiBar v
  have htv :=
    tvDistVec_mapStationaryDist_perturbedLumpedDist_le net hK a ψ ha hψ_nn hψ_le hρ_nn hρ_sum hβ
  have hmul_le :
      vpOptRev net hK *
        ProbabilityTheory.tvDistVec
          (fun w : VmConfig K net.totalVMs ↦ mapStationaryDist net β w.1)
          (perturbedLumpedDist (fun w ↦ npOptRev net w.1) a ψ ρ β) ≤
      vpOptRev net hK * (1 - Real.exp (-2 * β * ψMax)) :=
    mul_le_mul_of_nonneg_left htv hΦMax_nn
  have hmul_nn : 0 ≤ vpOptRev net hK * (1 - Real.exp (-2 * β * ψMax)) :=
    mul_nonneg hΦMax_nn h1m_nn
  linarith [show 2 * vpOptRev net hK * (1 - Real.exp (-2 * β * ψMax)) =
    2 * (vpOptRev net hK * (1 - Real.exp (-2 * β * ψMax))) by ring]

/-! ### 4. `MECNetwork` Perturbation Specialization and Section VII-A Witness -/

private lemma reflTransGen_isSingleVMMigration {K V : ℕ} (u w : VmConfig K V) :
    Relation.ReflTransGen (fun x y : VmConfig K V ↦ IsSingleVMMigration x.1 y.1) u w := by
  obtain ⟨f, N, hf0, hfN, hf_mem, hf_step⟩ := exists_singleVMMigration_chain u.2 w.2
  have hreach : ∀ k ≤ N,
      Relation.ReflTransGen (fun x y : VmConfig K V ↦ IsSingleVMMigration x.1 y.1)
        u ⟨f k, hf_mem k⟩ := by
    intro k hk
    induction k with
    | zero =>
        have heq : u = ⟨f 0, hf_mem 0⟩ := Subtype.ext hf0.symm
        rw [← heq]
    | succ k ih =>
        refine Relation.ReflTransGen.tail (ih (Nat.le_of_succ_le hk)) (hf_step k hk)
  have hw : (⟨f N, hf_mem N⟩ : VmConfig K V) = w := Subtype.ext hfN
  have hgoal := hreach N le_rfl
  rwa [hw] at hgoal

private lemma exists_isSingleVMMigration_neighbor {K V : ℕ} (hK : 2 ≤ K) (hV : 1 ≤ V)
    (u : VmConfig K V) :
    ∃ w : VmConfig K V, IsSingleVMMigration u.1 w.1 := by
  have hsum : ∑ k : Fin K, u.1 k = V := mem_vmConfigFinset.mp u.2
  have hk₁_ex : ∃ k₁ : Fin K, 0 < u.1 k₁ := by
    by_contra hno
    push Not at hno
    have h0 : ∑ k : Fin K, u.1 k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Nat.eq_zero_of_le_zero (hno k)
    rw [h0] at hsum
    exact Nat.not_lt.mpr hV (hsum ▸ Nat.zero_lt_one)
  obtain ⟨k₁, hk₁⟩ := hk₁_ex
  let k₂ : Fin K := ⟨(k₁.val + 1) % K, Nat.mod_lt _ (by omega)⟩
  have hk12 : k₁ ≠ k₂ := by
    intro heq
    have hval : k₁.val = (k₁.val + 1) % K := congrArg Fin.val heq
    have hk1_lt : k₁.val < K := k₁.isLt
    rcases lt_or_ge (k₁.val + 1) K with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hmod : (k₁.val + 1) % K = 0 := by
        have : k₁.val + 1 = K := by omega
        rw [this, Nat.mod_self]
      rw [hmod] at hval
      omega
  let wv : Fin K → ℕ := Function.update (Function.update u.1 k₁ (u.1 k₁ - 1)) k₂ (u.1 k₂ + 1)
  have hmig : IsSingleVMMigration u.1 wv := ⟨k₁, k₂, hk12, hk₁, rfl⟩
  exact ⟨⟨wv, hmig.mem_vmConfigFinset u.2⟩, hmig⟩

/-- Total-variation convergence of the quantized perturbation CTMC on `VmConfig K net.totalVMs`
with single-VM migration adjacency whenever `2 ≤ K`, `1 ≤ net.totalVMs`, and `ρ` is strictly
positive on `[-a v, a v]`. -/
theorem tendsto_perturbedGenerator_mec_ctmcMaxTvDist {K : ℕ} (net : MECNetwork K)
    (hK : 2 ≤ K) (hV : 1 ≤ net.totalVMs) (a : VmConfig K net.totalVMs → ℕ)
    (ψ : VmConfig K net.totalVMs → ℝ) {ρ : VmConfig K net.totalVMs → ℤ → ℝ}
    (hρ_pos : ∀ v n, -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 < ρ v n)
    (hρ_sum : ∀ v, ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n = 1) (β : ℝ) :
    Filter.Tendsto
      ((perturbedGenerator (fun u w : VmConfig K net.totalVMs ↦ IsSingleVMMigration u.1 w.1)
        (fun v ↦ npOptRev net v.1) a ψ ρ β).ctmcMaxTvDist
        (perturbedDist (fun v ↦ npOptRev net v.1) a ψ ρ β))
      Filter.atTop (nhds 0) := by
  have : Nonempty (VmConfig K net.totalVMs) :=
    (vmConfigFinset_nonempty K net.totalVMs (by omega)).to_subtype
  convert tendsto_perturbedGenerator_ctmcMaxTvDist
    (fun _ _ h ↦ h.symm)
    (fun _ h ↦ h.ne rfl)
    reflTransGen_isSingleVMMigration
    (exists_isSingleVMMigration_neighbor hK hV)
    (fun v ↦ npOptRev net v.1) a ψ hρ_pos hρ_sum β

/-- Non-vacuity witness on `sectionVISimNetwork` (`K = 5`, `V = 10`, `a = 1`, `ψ = 1 / 4`,
uniform error weights `ρ = 1 / 3`, `β = 10`): establishes CTMC TV mixing, the size-independent
TV bound `1 - exp (-5)`, and both true and repaired perturbed revenue-gap bounds. -/
theorem sectionVISimNetwork_perturbation_witness :
    let Vcfg := VmConfig 5 sectionVISimNetwork.totalVMs
    let Φ : Vcfg → ℝ := fun v ↦ npOptRev sectionVISimNetwork v.1
    let a : Vcfg → ℕ := fun _ ↦ 1
    let ψ : Vcfg → ℝ := fun _ ↦ 1 / 4
    let ρ : Vcfg → ℤ → ℝ := fun _ _ ↦ 1 / 3
    let β : ℝ := 10
    let ψMax : ℝ := 1 / 4
    let ΦMax : ℝ := vpOptRev sectionVISimNetwork (by omega)
    let πStar : Vcfg → ℝ := fun v ↦ mapStationaryDist sectionVISimNetwork β v.1
    let piBar := perturbedLumpedDist Φ a ψ ρ β
    Filter.Tendsto
        ((perturbedGenerator (fun u w : Vcfg ↦ IsSingleVMMigration u.1 w.1) Φ a ψ ρ β).ctmcMaxTvDist
          (perturbedDist Φ a ψ ρ β))
        Filter.atTop (nhds 0) ∧
      ProbabilityTheory.tvDistVec πStar piBar ≤ 1 - Real.exp (-2 * β * ψMax) ∧
      |∑ v : Vcfg, πStar v * Φ v - ∑ v : Vcfg, piBar v * Φ v| ≤
        ΦMax * (1 - Real.exp (-2 * β * ψMax)) ∧
      |∑ v : Vcfg, πStar v * Φ v -
          ∑ x : PerturbedState Vcfg a, perturbedDist Φ a ψ ρ β x * perturbedConfigVal Φ a ψ x| ≤
        2 * ΦMax * (1 - Real.exp (-2 * β * ψMax)) + ψMax := by
  dsimp only
  let Vcfg := VmConfig 5 sectionVISimNetwork.totalVMs
  let Φ : Vcfg → ℝ := fun v ↦ npOptRev sectionVISimNetwork v.1
  let a : Vcfg → ℕ := fun _ ↦ 1
  let ψ : Vcfg → ℝ := fun _ ↦ 1 / 4
  let ρ : Vcfg → ℤ → ℝ := fun _ _ ↦ 1 / 3
  let β : ℝ := 10
  let ψMax : ℝ := 1 / 4
  let ΦMax : ℝ := vpOptRev sectionVISimNetwork (by omega)
  let πStar : Vcfg → ℝ := fun v ↦ mapStationaryDist sectionVISimNetwork β v.1
  let piBar := perturbedLumpedDist Φ a ψ ρ β
  let _ : Nonempty Vcfg :=
    (vmConfigFinset_nonempty 5 sectionVISimNetwork.totalVMs (by omega)).to_subtype
  have ha : ∀ v : Vcfg, 0 < a v := fun _ ↦ by norm_num [a]
  have hψ_nn : ∀ v : Vcfg, 0 ≤ ψ v := fun _ ↦ by norm_num [ψ]
  have hψ_le : ∀ v : Vcfg, ψ v ≤ ψMax := fun _ ↦ by norm_num [ψ, ψMax]
  have hρ_pos : ∀ (v : Vcfg) (n : ℤ), -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 < ρ v n :=
    fun _ _ _ _ ↦ by norm_num [ρ]
  have hρ_nn : ∀ (v : Vcfg) (n : ℤ), -(a v : ℤ) ≤ n → n ≤ (a v : ℤ) → 0 ≤ ρ v n :=
    fun v n h1 h2 ↦ (hρ_pos v n h1 h2).le
  have hρ_sum : ∀ v : Vcfg, ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n = 1 := by
    intro v
    have ha1 : (a v : ℤ) = 1 := rfl
    rw [ha1]
    norm_num [ρ]
  have hV : 1 ≤ sectionVISimNetwork.totalVMs := by rw [sectionVISimNetwork_totalVMs]; omega
  have htv := tvDistVec_mapStationaryDist_perturbedLumpedDist_le sectionVISimNetwork (by omega)
    a ψ ha hψ_nn hψ_le hρ_nn hρ_sum (by norm_num [β] : 0 ≤ β)
  have hπStar_prob : ProbabilityTheory.IsProbDist πStar :=
    ⟨fun v ↦ mapStationaryDist_nonneg sectionVISimNetwork β v.1, by
      rw [Finset.sum_coe_sort (vmConfigFinset 5 sectionVISimNetwork.totalVMs)
        (mapStationaryDist sectionVISimNetwork β)]
      exact sum_mapStationaryDist sectionVISimNetwork (by omega) β⟩
  have hpiBar_prob : ProbabilityTheory.IsProbDist piBar :=
    isProbDist_perturbedLumpedDist Φ a ψ hρ_nn hρ_sum β
  have hΦ_nn : ∀ v : Vcfg, 0 ≤ Φ v := fun v ↦ npOptRev_nonneg sectionVISimNetwork v.1
  have hΦ_le : ∀ v : Vcfg, Φ v ≤ ΦMax :=
    fun v ↦ npOptRev_le_vpOptRev sectionVISimNetwork (by omega) v.2
  have htrue := (abs_expected_true_rev_sub_le hπStar_prob hpiBar_prob hΦ_nn hΦ_le).trans
    (mul_le_mul_of_nonneg_left htv
      ((hΦ_nn (Classical.arbitrary Vcfg)).trans (hΦ_le _)))
  have hpert :
      |∑ v : Vcfg, πStar v * Φ v -
          ∑ x : PerturbedState Vcfg a, perturbedDist Φ a ψ ρ β x * perturbedConfigVal Φ a ψ x| ≤
        2 * ΦMax * (1 - Real.exp (-2 * β * ψMax)) + ψMax := by
    have hmul_nn : 0 ≤ ΦMax * (1 - Real.exp (-2 * β * ψMax)) :=
      mul_nonneg ((hΦ_nn (Classical.arbitrary Vcfg)).trans (hΦ_le _))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num [β, ψMax])))
    have hstep0 := abs_expected_perturbed_rev_sub_le (β := β) Φ a ψ hπStar_prob ha hψ_nn hψ_le
      hΦ_nn hΦ_le hρ_nn hρ_sum
    have hstep1 : ΦMax * ProbabilityTheory.tvDistVec πStar piBar + ψMax ≤
        ΦMax * (1 - Real.exp (-2 * β * ψMax)) + ψMax :=
      add_le_add_left (mul_le_mul_of_nonneg_left htv
        ((hΦ_nn (Classical.arbitrary Vcfg)).trans (hΦ_le _))) _
    linarith
  exact ⟨tendsto_perturbedGenerator_mec_ctmcMaxTvDist sectionVISimNetwork (by omega) hV
    a ψ hρ_pos hρ_sum β, htv, htrue, hpert⟩

end PerturbationModel

end Papers.arxiv_2101_06129
