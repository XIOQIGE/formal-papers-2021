module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Italo Atzeni, Mari
   Kobayashi, David Gesbert, "D2D-Aided Multi-Antenna Multicasting under Generalized CSIT",
   arXiv:2102.01624 (v1), https://arxiv.org/abs/2102.01624. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01624.ConditionalSuccessReduction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Finite-$K$ Bernstein-Chebyshev Relay Concentration (`arXiv:2102.01624v1`, Section 4)

Expected D2D relay gains, single-link dominance ratios, individual Phase-2 outage hazards, and
finite-$K$ Bernstein-Chebyshev concentration bounds around `detJointSuccessProb`, formalized under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2102.01624».expectedRelayGain`, `Papers.«arxiv-2102.01624».maxRelayLinkRatio`,
  `Papers.«arxiv-2102.01624».maxPhaseTwoHazard`,
  `Papers.«arxiv-2102.01624».detJointSuccessProb_eq_exp_sum`: expected D2D relay power, worst-case
  single-link dominance ratio, worst-case Phase-2 hazard, and exponential representation.
- `Papers.«arxiv-2102.01624».prob_abs_condJointSuccessProb_sub_detJointSuccessProb_ge_le`,
  `Papers.«arxiv-2102.01624».abs_statJointSuccessProb_sub_detJointSuccessProb_le`: quantitative
  finite-$K$ deviation probability and expectation error bounds.

## Source correspondence

- Section 4 (`\label{sec:statCSI}`, `\label{eq:pjoint2}`, `\eqref{eq:pjoint2_K}`):
  `expectedRelayGain`, `maxRelayLinkRatio`, `maxPhaseTwoHazard`, `detJointSuccessProb_eq_exp_sum`,
  `prob_abs_condJointSuccessProb_sub_detJointSuccessProb_ge_le`,
  `abs_statJointSuccessProb_sub_detJointSuccessProb_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder Matrix NNReal Topology

namespace Papers.arxiv_2102_01624

/-! ### 3. Bernstein-Chebyshev Concentration and Deterministic Equivalent -/

section DeterministicEquivalent

/-- Expected second-phase D2D relay channel power
$\bar{D}_k = \sum_{j \in \mathcal{K} \setminus \{k\}} \mathrm{P}_{j,1}(r, \mathbf{\Gamma})
\gamma_{jk} \xi_j$ at user `k`. -/
noncomputable def expectedRelayGain {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) (k : Fin K) : ℝ :=
  ∑ j ∈ Finset.univ.erase k, statPhaseOneProb ξ₀ (γ j) (aGa j) r * γd2d j k * ξ j

/-- Definitional unfolding of `expectedRelayGain`. -/
theorem expectedRelayGain_def {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) (k : Fin K) :
    expectedRelayGain ξ₀ γ aGa γd2d ξ r k =
      ∑ j ∈ Finset.univ.erase k, statPhaseOneProb ξ₀ (γ j) (aGa j) r * γd2d j k * ξ j := by rfl

/-- Nonnegativity of `expectedRelayGain` under nonnegative D2D gains and relay powers. -/
theorem expectedRelayGain_nonneg {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    {γd2d : Fin K → Fin K → ℝ} {ξ : Fin K → ℝ} (hγd2d : ∀ j k, 0 ≤ γd2d j k)
    (hξ : ∀ j, 0 ≤ ξ j) (r : ℝ) (k : Fin K) :
    0 ≤ expectedRelayGain ξ₀ γ aGa γd2d ξ r k :=
  Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (statPhaseOneProb_mem_Icc ξ₀ (γ j) (aGa j) r).1 (hγd2d j k)) (hξ j)

/-- Worst-case ratio $\max_{k,\, j \ne k} \frac{\gamma_{jk} \xi_j}{\bar{D}_k}$ measuring the
maximum relative contribution of any single D2D link to the expected relay power. -/
noncomputable def maxRelayLinkRatio {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) : ℝ :=
  Finset.univ.fold max (0 : ℝ) fun k ↦
    (Finset.univ.erase k).fold max (0 : ℝ) fun j ↦
      (γd2d j k * ξ j) / expectedRelayGain ξ₀ γ aGa γd2d ξ r k

/-- Definitional unfolding of `maxRelayLinkRatio`. -/
theorem maxRelayLinkRatio_def {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) :
    maxRelayLinkRatio ξ₀ γ aGa γd2d ξ r =
      Finset.univ.fold max (0 : ℝ) fun k ↦
        (Finset.univ.erase k).fold max (0 : ℝ) fun j ↦
          (γd2d j k * ξ j) / expectedRelayGain ξ₀ γ aGa γd2d ξ r k := by rfl

/-- `maxRelayLinkRatio` is always nonnegative. -/
theorem maxRelayLinkRatio_nonneg {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) :
    0 ≤ maxRelayLinkRatio ξ₀ γ aGa γd2d ξ r := by
  rw [maxRelayLinkRatio_def, Finset.le_fold_max]
  exact Or.inl le_rfl

/-- Every off-diagonal link weight `γd2d j k * ξ j` (`j ≠ k`) is bounded by
`maxRelayLinkRatio * expectedRelayGain k` when `expectedRelayGain k > 0`. -/
theorem mul_le_maxRelayLinkRatio_mul {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) {j k : Fin K} (hjk : j ≠ k)
    (hD : 0 < expectedRelayGain ξ₀ γ aGa γd2d ξ r k) :
    γd2d j k * ξ j ≤
      maxRelayLinkRatio ξ₀ γ aGa γd2d ξ r * expectedRelayGain ξ₀ γ aGa γd2d ξ r k := by
  rw [← div_le_iff₀ hD, maxRelayLinkRatio_def, Finset.le_fold_max]
  refine Or.inr ⟨k, Finset.mem_univ k, ?_⟩
  rw [Finset.le_fold_max]
  exact Or.inr ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩, le_rfl⟩

/-- Worst-case individual second-phase outage hazard
$\max_{k \in \mathcal{K}} \frac{2^r - 1}{\bar{D}_k}$. -/
noncomputable def maxPhaseTwoHazard {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) : ℝ :=
  Finset.univ.fold max (0 : ℝ) fun k ↦
    (2 ^ r - 1) / expectedRelayGain ξ₀ γ aGa γd2d ξ r k

/-- Definitional unfolding of `maxPhaseTwoHazard`. -/
theorem maxPhaseTwoHazard_def {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) :
    maxPhaseTwoHazard ξ₀ γ aGa γd2d ξ r =
      Finset.univ.fold max (0 : ℝ) fun k ↦
        (2 ^ r - 1) / expectedRelayGain ξ₀ γ aGa γd2d ξ r k := by rfl

/-- `maxPhaseTwoHazard` is always nonnegative. -/
theorem maxPhaseTwoHazard_nonneg {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) :
    0 ≤ maxPhaseTwoHazard ξ₀ γ aGa γd2d ξ r := by
  rw [maxPhaseTwoHazard_def, Finset.le_fold_max]
  exact Or.inl le_rfl

/-- Every user's individual hazard `(2 ^ r - 1) / expectedRelayGain k` is bounded by
`maxPhaseTwoHazard`. -/
theorem div_le_maxPhaseTwoHazard {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) (k : Fin K) :
    (2 ^ r - 1) / expectedRelayGain ξ₀ γ aGa γd2d ξ r k ≤
      maxPhaseTwoHazard ξ₀ γ aGa γd2d ξ r := by
  rw [maxPhaseTwoHazard_def, Finset.le_fold_max]
  exact Or.inr ⟨k, Finset.mem_univ k, le_rfl⟩

/-- Exponential-sum representation of `detJointSuccessProb` when `0 < r` and every user has
positive expected D2D relay power. -/
theorem detJointSuccessProb_eq_exp_sum {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) {r : ℝ} (hr : 0 < r)
    (hD : ∀ k : Fin K, 0 < expectedRelayGain ξ₀ γ aGa γd2d ξ r k) :
    detJointSuccessProb ξ₀ γ aGa γd2d ξ r =
      Real.exp (-∑ k : Fin K, ((2 ^ r - 1) * (1 - statPhaseOneProb ξ₀ (γ k) (aGa k) r)) /
        expectedRelayGain ξ₀ γ aGa γd2d ξ r k) := by
  rw [detJointSuccessProb_def, ite_eq_right (not_le.mpr hr)]
  dsimp only
  have hnotbad : ¬ ∃ k : Fin K, statPhaseOneProb ξ₀ (γ k) (aGa k) r < 1 ∧
      (∑ j ∈ Finset.univ.erase k, statPhaseOneProb ξ₀ (γ j) (aGa j) r * γd2d j k * ξ j) ≤ 0 := by
    rintro ⟨k, _, hkD⟩
    exact absurd (hD k) (not_lt.mpr hkD)
  rw [ite_eq_right hnotbad]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← expectedRelayGain_def]
  split_ifs with hp1
  · simp [hp1]
  · rfl

private lemma abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog hle : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this hy hx (le_of_not_ge hle)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hle))),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  have h1 : 1 - (y - x) ≤ Real.exp (-(y - x)) := by linarith [Real.add_one_le_exp (-(y - x))]
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-x)).le
  have hexp : Real.exp (-x) * Real.exp (-(y - x)) = Real.exp (-y) := by rw [← Real.exp_add]; ring_nf
  have hle1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  nlinarith [Real.exp_pos (-x)]

private lemma bernoulli_mgf_le {K : ℕ} {ξ₀ : ℝ} {γ aGa : Fin K → ℝ}
    (hξ₀ : 0 ≤ ξ₀) (hγ : ∀ j, 0 ≤ γ j) (ha : ∀ j, 0 ≤ aGa j) (r : ℝ)
    (j : Fin K) {u : ℝ} (hu : |u| ≤ 1) :
    ∫ η, Real.exp (u * (statZ1 ξ₀ γ aGa r η j - statPhaseOneProb ξ₀ (γ j) (aGa j) r))
      ∂stdComplexGaussianMeasure (Fin K) ≤
      Real.exp (u ^ 2 * statPhaseOneProb ξ₀ (γ j) (aGa j) r) := by
  let μ := stdComplexGaussianMeasure (Fin K)
  let Z : (Fin K → ℂ) → ℝ := fun η ↦ statZ1 ξ₀ γ aGa r η j
  let p : ℝ := statPhaseOneProb ξ₀ (γ j) (aGa j) r
  have hp_mem : p ∈ Icc 0 1 := statPhaseOneProb_mem_Icc ξ₀ (γ j) (aGa j) r
  have h1_eq : Real.exp (u * (1 - p)) = Real.exp (-u * p) * Real.exp u := by
    rw [← Real.exp_add]; ring_nf
  have hfun : (fun η ↦ Real.exp (u * (Z η - p))) =
      fun η ↦ Real.exp (u * (1 - p)) * Z η + Real.exp (-u * p) * (1 - Z η) := by
    ext η
    rcases statZ1_zero_or_one ξ₀ γ aGa r η j with h0 | h1
    · simp [Z, h0]
    · simp [Z, h1]
  have hZ_int : Integrable Z μ :=
    (integrable_const (1 : ℝ)).mono' (measurable_statZ1 ξ₀ γ aGa r j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η ↦ by
        have h := statZ1_mem_Icc ξ₀ γ aGa r η j
        rw [Real.norm_of_nonneg h.1]; exact h.2)
  have hint_eq : ∫ η, Real.exp (u * (Z η - p)) ∂μ =
      Real.exp (-u * p) * (p * Real.exp u + (1 - p)) := by
    have hadd := integral_add (hZ_int.const_mul (Real.exp (u * (1 - p))))
      (((integrable_const (μ := μ) 1).sub hZ_int).const_mul (Real.exp (-u * p)))
    rw [hfun]
    calc ∫ η, Real.exp (u * (1 - p)) * Z η + Real.exp (-u * p) * (1 - Z η) ∂μ
        = ∫ η, Real.exp (u * (1 - p)) * Z η ∂μ +
            ∫ η, Real.exp (-u * p) * (1 - Z η) ∂μ := hadd
      _ = Real.exp (u * (1 - p)) * (∫ η, Z η ∂μ) +
            Real.exp (-u * p) * ∫ η, (1 - Z η) ∂μ := by
          rw [integral_const_mul, integral_const_mul]
      _ = Real.exp (-u * p) * (p * Real.exp u + (1 - p)) := by
          have hZ_int' : ∫ η, Z η ∂μ = p := integral_statZ1_eq_statPhaseOneProb j hξ₀ hγ ha r
          rw [integral_sub (integrable_const 1) hZ_int, integral_const, hZ_int']
          simp [measureReal_def, h1_eq]; ring
  rw [hint_eq]
  have hexp_sq : Real.exp u ≤ 1 + u + u ^ 2 := by
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hu)).2]
  have h1 : p * Real.exp u + (1 - p) ≤ 1 + p * u + p * u ^ 2 := by nlinarith [hp_mem.1]
  have h2 : 1 + p * u + p * u ^ 2 ≤ Real.exp (p * u + p * u ^ 2) := by
    linarith [Real.add_one_le_exp (p * u + p * u ^ 2)]
  calc Real.exp (-u * p) * (p * Real.exp u + (1 - p))
      ≤ Real.exp (-u * p) * Real.exp (p * u + p * u ^ 2) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le
    _ = Real.exp (u ^ 2 * p) := by rw [← Real.exp_add]; ring_nf

private lemma relay_sum_mgf_le {K : ℕ} {ξ₀ : ℝ} {γ aGa : Fin K → ℝ}
    (hξ₀ : 0 ≤ ξ₀) (hγ : ∀ j, 0 ≤ γ j) (ha : ∀ j, 0 ≤ aGa j) (r : ℝ)
    (k : Fin K) {w : Fin K → ℝ}
    {t : ℝ} (ht : ∀ j ∈ Finset.univ.erase k, |t * w j| ≤ 1) :
    ∫ η, Real.exp (t * ∑ j ∈ Finset.univ.erase k,
        w j * (statZ1 ξ₀ γ aGa r η j - statPhaseOneProb ξ₀ (γ j) (aGa j) r))
      ∂stdComplexGaussianMeasure (Fin K) ≤
      Real.exp (t ^ 2 * ∑ j ∈ Finset.univ.erase k,
        w j ^ 2 * statPhaseOneProb ξ₀ (γ j) (aGa j) r) := by
  let μ := stdComplexGaussianMeasure (Fin K)
  let p : Fin K → ℝ := fun j ↦ statPhaseOneProb ξ₀ (γ j) (aGa j) r
  let g : Fin K → ℝ → ℝ := fun j z ↦
    if j = k then 1 else Real.exp ((t * w j) * (z - p j))
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦ by
    dsimp only [g]; by_cases hjk : j = k
    · simp only [ite_eq_left hjk]; exact measurable_const
    · simp only [ite_eq_right hjk]; fun_prop
  have hind : iIndepFun (fun j (η : Fin K → ℂ) ↦ g j (statZ1 ξ₀ γ aGa r η j)) μ :=
    (iIndepFun_statZ1 ξ₀ γ aGa r).comp g hg_meas
  have haes : ∀ j, AEStronglyMeasurable (fun η : Fin K → ℂ ↦ g j (statZ1 ξ₀ γ aGa r η j)) μ :=
    fun j ↦ ((hg_meas j).comp (measurable_statZ1 ξ₀ γ aGa r j)).aestronglyMeasurable
  have hprod_eq (η : Fin K → ℂ) :
      Real.exp (t * ∑ j ∈ Finset.univ.erase k, w j * (statZ1 ξ₀ γ aGa r η j - p j)) =
        ∏ j : Fin K, g j (statZ1 ξ₀ γ aGa r η j) := by
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ k)]
    have hk1 : g k (statZ1 ξ₀ γ aGa r η k) = 1 := by simp [g]
    rw [hk1, mul_one]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp only [g, ite_eq_right (Finset.mem_erase.mp hj).1]; ring_nf
  rw [show (fun η : Fin K → ℂ ↦
      Real.exp (t * ∑ j ∈ Finset.univ.erase k, w j * (statZ1 ξ₀ γ aGa r η j - p j))) =
      fun η ↦ ∏ j : Fin K, g j (statZ1 ξ₀ γ aGa r η j) from funext hprod_eq]
  rw [hind.integral_fun_prod_eq_prod_integral haes,
    ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ k)]
  have hk_int : ∫ η, g k (statZ1 ξ₀ γ aGa r η k) ∂μ = 1 := by
    have hgk : (fun η ↦ g k (statZ1 ξ₀ γ aGa r η k)) = fun _ ↦ (1 : ℝ) := by
      ext η; dsimp only [g]; rw [ite_eq_left rfl]
    rw [hgk, integral_const]; simp
  rw [hk_int, mul_one]
  calc (∏ j ∈ Finset.univ.erase k, ∫ η, g j (statZ1 ξ₀ γ aGa r η j) ∂μ)
      ≤ ∏ j ∈ Finset.univ.erase k, Real.exp ((t * w j) ^ 2 * p j) :=
        Finset.prod_le_prod₀
          (fun j hj ↦ integral_nonneg fun η ↦ by
            simp only [g, ite_eq_right (Finset.mem_erase.mp hj).1]; exact (Real.exp_pos _).le)
          (fun j hj ↦ by
            simp only [g, ite_eq_right (Finset.mem_erase.mp hj).1]
            exact bernoulli_mgf_le hξ₀ hγ ha r j (ht j hj))
    _ = Real.exp (t ^ 2 * ∑ j ∈ Finset.univ.erase k, w j ^ 2 * p j) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma prob_relayGain_deviation_le_single {K : ℕ} {ξ₀ : ℝ} {γ aGa : Fin K → ℝ}
    {γd2d : Fin K → Fin K → ℝ} {ξ : Fin K → ℝ}
    (hξ₀ : 0 ≤ ξ₀) (hγ : ∀ j, 0 ≤ γ j) (ha : ∀ j, 0 ≤ aGa j)
    (hγd2d : ∀ j k, 0 ≤ γd2d j k) (hξ : ∀ j, 0 ≤ ξ j) (r : ℝ)
    (k : Fin K) (hDk : 0 < expectedRelayGain ξ₀ γ aGa γd2d ξ r k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (stdComplexGaussianMeasure (Fin K)).real
        {η | ε * expectedRelayGain ξ₀ γ aGa γd2d ξ r k ≤
          |(∑ j ∈ Finset.univ.erase k, statZ1 ξ₀ γ aGa r η j * γd2d j k * ξ j) -
            expectedRelayGain ξ₀ γ aGa γd2d ξ r k|} ≤
      2 * Real.exp (-((ε ^ 2) / (4 * maxRelayLinkRatio ξ₀ γ aGa γd2d ξ r))) := by
  let μ := stdComplexGaussianMeasure (Fin K)
  let Dbar := expectedRelayGain ξ₀ γ aGa γd2d ξ r k
  let R := maxRelayLinkRatio ξ₀ γ aGa γd2d ξ r
  let w : Fin K → ℝ := fun j ↦ γd2d j k * ξ j
  have hw0 : ∀ j, 0 ≤ w j := fun j ↦ mul_nonneg (hγd2d j k) (hξ j)
  let Δ : (Fin K → ℂ) → ℝ := fun η ↦
    ∑ j ∈ Finset.univ.erase k,
      w j * (statZ1 ξ₀ γ aGa r η j - statPhaseOneProb ξ₀ (γ j) (aGa j) r)
  have hΔ_eq (η : Fin K → ℂ) :
      (∑ j ∈ Finset.univ.erase k, statZ1 ξ₀ γ aGa r η j * γd2d j k * ξ j) - Dbar = Δ η := by
    change _ - expectedRelayGain ξ₀ γ aGa γd2d ξ r k = _
    rw [expectedRelayGain_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [w]; ring
  rcases eq_or_lt_of_le (maxRelayLinkRatio_nonneg ξ₀ γ aGa γd2d ξ r) with hR0 | hR_pos
  · have hDbar0 : Dbar = 0 := by
      change expectedRelayGain ξ₀ γ aGa γd2d ξ r k = 0; rw [expectedRelayGain_def]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hle := mul_le_maxRelayLinkRatio_mul ξ₀ γ aGa γd2d ξ r (Finset.mem_erase.mp hj).1 hDk
      have hj0 : w j = 0 := le_antisymm (by simpa [w, ← hR0] using hle) (hw0 j)
      calc statPhaseOneProb ξ₀ (γ j) (aGa j) r * γd2d j k * ξ j
          = statPhaseOneProb ξ₀ (γ j) (aGa j) r * w j := by dsimp [w]; ring
        _ = 0 := by rw [hj0, mul_zero]
    exact absurd hDbar0 hDk.ne'
  · have hR_pos' : 0 < R := hR_pos
    let t : ℝ := ε / (2 * R * Dbar)
    have ht_pos : 0 < t := div_pos hε0 (mul_pos (mul_pos two_pos hR_pos') hDk)
    have ht_bound : ∀ j ∈ Finset.univ.erase k, |t * w j| ≤ 1 := fun j hj ↦ by
      rw [abs_of_nonneg (mul_nonneg ht_pos.le (hw0 j))]
      have hw_le := mul_le_maxRelayLinkRatio_mul ξ₀ γ aGa γd2d ξ r (Finset.mem_erase.mp hj).1 hDk
      have hDb0 : Dbar ≠ 0 := hDk.ne'
      calc t * w j ≤ t * (R * Dbar) := mul_le_mul_of_nonneg_left hw_le ht_pos.le
        _ = ε / 2 := by dsimp [t]; field_simp [hR_pos'.ne', hDb0]
        _ ≤ 1 := by linarith
    have hvar_sum : ∑ j ∈ Finset.univ.erase k,
        w j ^ 2 * statPhaseOneProb ξ₀ (γ j) (aGa j) r ≤ R * Dbar ^ 2 := by
      calc ∑ j ∈ Finset.univ.erase k, w j ^ 2 * statPhaseOneProb ξ₀ (γ j) (aGa j) r
          ≤ ∑ j ∈ Finset.univ.erase k,
              (R * Dbar) * (statPhaseOneProb ξ₀ (γ j) (aGa j) r * w j) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hw_le := mul_le_maxRelayLinkRatio_mul ξ₀ γ aGa γd2d ξ r
              (Finset.mem_erase.mp hj).1 hDk
            have hp0 := (statPhaseOneProb_mem_Icc ξ₀ (γ j) (aGa j) r).1
            calc w j ^ 2 * statPhaseOneProb ξ₀ (γ j) (aGa j) r
                = w j * (statPhaseOneProb ξ₀ (γ j) (aGa j) r * w j) := by ring
              _ ≤ (R * Dbar) * (statPhaseOneProb ξ₀ (γ j) (aGa j) r * w j) :=
                  mul_le_mul_of_nonneg_right hw_le (mul_nonneg hp0 (hw0 j))
        _ = (R * Dbar) * Dbar := by
            rw [← Finset.mul_sum]; congr 1
            change _ = expectedRelayGain ξ₀ γ aGa γd2d ξ r k; rw [expectedRelayGain_def]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [w]; ring
        _ = R * Dbar ^ 2 := by ring
    have htail (s : ℝ) (hs : |s| = 1) :
        μ.real {η | ε * Dbar ≤ s * Δ η} ≤ Real.exp (-((ε ^ 2) / (4 * R))) := by
      have hts_bound : ∀ j ∈ Finset.univ.erase k, |(s * t) * w j| ≤ 1 := fun j hj ↦ by
        rw [mul_assoc, abs_mul, hs, one_mul]; exact ht_bound j hj
      let f : (Fin K → ℂ) → ℝ := fun η ↦ Real.exp ((s * t) * Δ η)
      have hf_meas : Measurable f := Real.measurable_exp.comp (measurable_const.mul
        (Finset.measurable_sum _ fun j _ ↦
          measurable_const.mul ((measurable_statZ1 ξ₀ γ aGa r j).sub measurable_const)))
      have hf_bdd : ∀ η, ‖f η‖ ≤ Real.exp (t * ∑ j ∈ Finset.univ.erase k, w j) := fun η ↦ by
        dsimp only [f]; rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        calc (s * t) * Δ η ≤ |(s * t) * Δ η| := le_abs_self _
          _ = t * |Δ η| := by rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos ht_pos]
          _ ≤ t * ∑ j ∈ Finset.univ.erase k, w j := by
              refine mul_le_mul_of_nonneg_left
                ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)) ht_pos.le
              rw [abs_mul, abs_of_nonneg (hw0 j)]
              have hz := statZ1_mem_Icc ξ₀ γ aGa r η j
              have hp := statPhaseOneProb_mem_Icc ξ₀ (γ j) (aGa j) r
              exact mul_le_of_le_one_right (hw0 j)
                (abs_le.mpr ⟨by linarith [hz.1, hp.2], by linarith [hz.2, hp.1]⟩)
      have hf_int : Integrable f μ :=
        (integrable_const _).mono' hf_meas.aestronglyMeasurable (Filter.Eventually.of_forall hf_bdd)
      have hset_sub : {η | ε * Dbar ≤ s * Δ η} ⊆
          {η | Real.exp (t * (ε * Dbar)) ≤ f η} := fun η hη ↦ by
        dsimp only [f, mem_ofPred_eq] at hη ⊢; rw [Real.exp_le_exp]
        calc t * (ε * Dbar) ≤ t * (s * Δ η) := mul_le_mul_of_nonneg_left hη ht_pos.le
          _ = (s * t) * Δ η := by ring
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun η ↦ (Real.exp_pos _).le) hf_int
        (Real.exp (t * (ε * Dbar)))
      have hmgf := relay_sum_mgf_le hξ₀ hγ ha r k hts_bound
      rw [show (s * t) ^ 2 = t ^ 2 by rw [mul_pow, ← sq_abs s, hs, one_pow, one_mul]] at hmgf
      have hint_le : ∫ η, f η ∂μ ≤ Real.exp (t ^ 2 * (R * Dbar ^ 2)) :=
        hmgf.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvar_sum (sq_nonneg t)))
      have hexp_pos : 0 < Real.exp (t * (ε * Dbar)) := Real.exp_pos _
      have hDb0 : Dbar ≠ 0 := hDk.ne'
      calc μ.real {η | ε * Dbar ≤ s * Δ η}
          ≤ μ.real {η | Real.exp (t * (ε * Dbar)) ≤ f η} := measureReal_mono hset_sub
        _ ≤ (∫ η, f η ∂μ) / Real.exp (t * (ε * Dbar)) := by
            rw [le_div_iff₀ hexp_pos, mul_comm]; exact hmarkov
        _ ≤ Real.exp (t ^ 2 * (R * Dbar ^ 2)) / Real.exp (t * (ε * Dbar)) :=
            div_le_div_of_nonneg_right hint_le hexp_pos.le
        _ = Real.exp (t ^ 2 * (R * Dbar ^ 2) - t * (ε * Dbar)) := (Real.exp_sub _ _).symm
        _ = Real.exp (-((ε ^ 2) / (4 * R))) := by
            congr 1; dsimp [t]; field_simp [hR_pos'.ne', hDb0]; ring
    have hunion : {η | ε * Dbar ≤ |(∑ j ∈ Finset.univ.erase k,
          statZ1 ξ₀ γ aGa r η j * γd2d j k * ξ j) - Dbar|} ⊆
        {η | ε * Dbar ≤ (1 : ℝ) * Δ η} ∪ {η | ε * Dbar ≤ (-1 : ℝ) * Δ η} := fun η hη ↦ by
      simp only [mem_ofPred_eq, hΔ_eq, le_abs] at hη
      rcases hη with h1 | h2
      · exact Or.inl (by simpa using h1)
      · exact Or.inr (by simpa using h2)
    calc μ.real {η | ε * Dbar ≤ |(∑ j ∈ Finset.univ.erase k,
            statZ1 ξ₀ γ aGa r η j * γd2d j k * ξ j) - Dbar|}
        ≤ μ.real ({η | ε * Dbar ≤ (1 : ℝ) * Δ η} ∪ {η | ε * Dbar ≤ (-1 : ℝ) * Δ η}) :=
          measureReal_mono hunion
      _ ≤ μ.real {η | ε * Dbar ≤ (1 : ℝ) * Δ η} + μ.real {η | ε * Dbar ≤ (-1 : ℝ) * Δ η} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-((ε ^ 2) / (4 * R))) + Real.exp (-((ε ^ 2) / (4 * R))) :=
          add_le_add (htail 1 (by norm_num)) (htail (-1) (by norm_num))
      _ = 2 * Real.exp (-((ε ^ 2) / (4 * R))) := by ring

private lemma prob_exists_relayGain_deviation_le {K : ℕ} {ξ₀ : ℝ} {γ aGa : Fin K → ℝ}
    {γd2d : Fin K → Fin K → ℝ} {ξ : Fin K → ℝ}
    (hξ₀ : 0 ≤ ξ₀) (hγ : ∀ j, 0 ≤ γ j) (ha : ∀ j, 0 ≤ aGa j)
    (hγd2d : ∀ j k, 0 ≤ γd2d j k) (hξ : ∀ j, 0 ≤ ξ j) (r : ℝ)
    (hD : ∀ k : Fin K, 0 < expectedRelayGain ξ₀ γ aGa γd2d ξ r k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (stdComplexGaussianMeasure (Fin K)).real
        {η | ∃ k : Fin K, ε * expectedRelayGain ξ₀ γ aGa γd2d ξ r k ≤
          |(∑ j ∈ Finset.univ.erase k, statZ1 ξ₀ γ aGa r η j * γd2d j k * ξ j) -
            expectedRelayGain ξ₀ γ aGa γd2d ξ r k|} ≤
      2 * (K : ℝ) * Real.exp (-((ε ^ 2) / (4 * maxRelayLinkRatio ξ₀ γ aGa γd2d ξ r))) := by
  let μ := stdComplexGaussianMeasure (Fin K)
  let A : Fin K → Set (Fin K → ℂ) := fun k ↦
    {η | ε * expectedRelayGain ξ₀ γ aGa γd2d ξ r k ≤
      |(∑ j ∈ Finset.univ.erase k, statZ1 ξ₀ γ aGa r η j * γd2d j k * ξ j) -
        expectedRelayGain ξ₀ γ aGa γd2d ξ r k|}
  have heq : {η | ∃ k : Fin K, η ∈ A k} = ⋃ k ∈ Finset.univ, A k := by ext η; simp
  calc μ.real {η | ∃ k : Fin K, η ∈ A k}
      = μ.real (⋃ k ∈ Finset.univ, A k) := by rw [heq]
    _ ≤ ∑ k ∈ Finset.univ, μ.real (A k) := measureReal_biUnion_finset_le Finset.univ A
    _ ≤ ∑ _k ∈ Finset.univ,
        (2 * Real.exp (-((ε ^ 2) / (4 * maxRelayLinkRatio ξ₀ γ aGa γd2d ξ r)))) :=
      Finset.sum_le_sum fun k _ ↦
        prob_relayGain_deviation_le_single hξ₀ hγ ha hγd2d hξ r k (hD k) hε0 hε1
    _ = 2 * (K : ℝ) * Real.exp (-((ε ^ 2) / (4 * maxRelayLinkRatio ξ₀ γ aGa γd2d ξ r))) := by
      simp; ring

private lemma prob_weighted_nonrelay_sum_deviation_le {K : ℕ} {ξ₀ : ℝ} {γ aGa : Fin K → ℝ}
    (hξ₀ : 0 ≤ ξ₀) (hγ : ∀ j, 0 ≤ γ j) (ha : ∀ j, 0 ≤ aGa j) (r : ℝ)
    {w : Fin K → ℝ} (hw0 : ∀ k, 0 ≤ w k) {W : ℝ} (hW : ∀ k, w k ≤ W)
    {c : ℝ} (hc : 0 < c) :
    (stdComplexGaussianMeasure (Fin K)).real
        {η | c ≤ |(∑ k : Fin K, w k * (1 - statZ1 ξ₀ γ aGa r η k)) -
          (∑ k : Fin K, w k * (1 - statPhaseOneProb ξ₀ (γ k) (aGa k) r))|} ≤
      W * (∑ k : Fin K, w k * (1 - statPhaseOneProb ξ₀ (γ k) (aGa k) r)) / c ^ 2 := by
  let μ := stdComplexGaussianMeasure (Fin K)
  let p : Fin K → ℝ := fun k ↦ statPhaseOneProb ξ₀ (γ k) (aGa k) r
  let X : Fin K → (Fin K → ℂ) → ℝ := fun k η ↦ w k * (1 - statZ1 ξ₀ γ aGa r η k)
  have hZ_int (k : Fin K) : Integrable (fun η ↦ statZ1 ξ₀ γ aGa r η k) μ :=
    (integrable_const (1 : ℝ)).mono' (measurable_statZ1 ξ₀ γ aGa r k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η ↦ by
        have hz := statZ1_mem_Icc ξ₀ γ aGa r η k
        rw [Real.norm_of_nonneg hz.1]; exact hz.2)
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦
    measurable_const.mul (measurable_const.sub (measurable_statZ1 ξ₀ γ aGa r k))
  have hX_memLp : ∀ k, MemLp (X k) 2 μ := fun k ↦
    MemLp.of_bound (hX_meas k).aestronglyMeasurable (w k) (Filter.Eventually.of_forall fun η ↦ by
      have hz := statZ1_mem_Icc ξ₀ γ aGa r η k
      rw [Real.norm_of_nonneg (mul_nonneg (hw0 k) (sub_nonneg.mpr hz.2))]
      exact mul_le_of_le_one_right (hw0 k) (sub_le_self 1 hz.1))
  have hind_X : iIndepFun X μ :=
    (iIndepFun_statZ1 ξ₀ γ aGa r).comp (fun k z ↦ w k * (1 - z)) fun _ ↦ by fun_prop
  have hEX (k : Fin K) : μ[X k] = w k * (1 - p k) := by
    dsimp only [X]
    rw [integral_const_mul, integral_sub (integrable_const 1) (hZ_int k),
      integral_const, integral_statZ1_eq_statPhaseOneProb k hξ₀ hγ ha r]
    simp [measureReal_def, p]
  have hvar_k (k : Fin K) : Var[X k; μ] ≤ W * (w k * (1 - p k)) := by
    rw [variance_eq_sub (hX_memLp k), hEX k]
    have hsq_eq : X k ^ 2 = fun η ↦ w k * X k η := by
      ext η; rcases statZ1_zero_or_one ξ₀ γ aGa r η k with h0 | h1
      · simp [X, h0, sq]
      · simp [X, h1]
    have hEX2 : μ[X k ^ 2] = w k ^ 2 * (1 - p k) := by
      rw [hsq_eq, integral_const_mul, hEX k]; ring
    rw [hEX2]
    have h1p : 0 ≤ w k * (1 - p k) :=
      mul_nonneg (hw0 k) (sub_nonneg.mpr (statPhaseOneProb_mem_Icc ξ₀ (γ k) (aGa k) r).2)
    calc w k ^ 2 * (1 - p k) - (w k * (1 - p k)) ^ 2
        ≤ w k ^ 2 * (1 - p k) := sub_le_self _ (sq_nonneg _)
      _ = w k * (w k * (1 - p k)) := by ring
      _ ≤ W * (w k * (1 - p k)) := mul_le_mul_of_nonneg_right (hW k) h1p
  let S : (Fin K → ℂ) → ℝ := fun η ↦ ∑ k : Fin K, X k η
  have hS_memLp : MemLp S 2 μ := memLp_finsetSum Finset.univ fun k _ ↦ hX_memLp k
  have hES : μ[S] = ∑ k : Fin K, w k * (1 - p k) := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hX_memLp k).integrable one_le_two]
    exact Finset.sum_congr rfl fun k _ ↦ hEX k
  have hvar_S : Var[S; μ] ≤ W * ∑ k : Fin K, w k * (1 - p k) := by
    rw [variance_fun_sum hX_memLp, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · rw [covariance_self (hX_meas k).aemeasurable]; exact hvar_k k
    · intro j _ hjk; exact (hind_X.indepFun hjk.symm).covariance_eq_zero (hX_memLp k) (hX_memLp j)
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hcheb := meas_ge_le_variance_div_sq hS_memLp hc
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rw [← measureReal_def, ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg c))]
    at hreal
  simpa only [S, hES] using hreal.trans (div_le_div_of_nonneg_right hvar_S (sq_nonneg c))

/-- Quantitative finite-$K$ concentration bound on the deviation of `condJointSuccessProb` from
its deterministic equivalent `detJointSuccessProb`. -/
theorem prob_abs_condJointSuccessProb_sub_detJointSuccessProb_ge_le
    {K : ℕ} {ξ₀ : ℝ} {γ aGa : Fin K → ℝ} {γd2d : Fin K → Fin K → ℝ} {ξ : Fin K → ℝ}
    (hξ₀ : 0 ≤ ξ₀) (hγ : ∀ k, 0 ≤ γ k) (ha : ∀ k, 0 ≤ aGa k)
    (hγd2d : ∀ j k, 0 ≤ γd2d j k) (hξ : ∀ j, 0 ≤ ξ j)
    {r : ℝ} (hr : 0 < r)
    (hD : ∀ k : Fin K, 0 < expectedRelayGain ξ₀ γ aGa γd2d ξ r k)
    {δ : ℝ} (hδ : 0 < δ) :
    let δ₀ := min δ 1
    let M := 4 * Real.log (4 / δ₀)
    let ε := min (1 / 2) (δ₀ / (8 * (M + 1)))
    (stdComplexGaussianMeasure (Fin K)).real
        {η | δ ≤ |condJointSuccessProb ξ₀ γ aGa γd2d ξ r η -
          detJointSuccessProb ξ₀ γ aGa γd2d ξ r|} ≤
      2 * (K : ℝ) * Real.exp (-((ε ^ 2) / (4 * maxRelayLinkRatio ξ₀ γ aGa γd2d ξ r))) +
        16 * maxPhaseTwoHazard ξ₀ γ aGa γd2d ξ r * M / δ₀ ^ 2 := by
  intro δ₀ M ε
  let μ := stdComplexGaussianMeasure (Fin K)
  let p : Fin K → ℝ := fun k ↦ statPhaseOneProb ξ₀ (γ k) (aGa k) r
  let Dbar : Fin K → ℝ := fun k ↦ expectedRelayGain ξ₀ γ aGa γd2d ξ r k
  let D : (Fin K → ℂ) → Fin K → ℝ := fun η k ↦
    ∑ j ∈ Finset.univ.erase k, statZ1 ξ₀ γ aGa r η j * γd2d j k * ξ j
  let w0 : Fin K → ℝ := fun k ↦ ((2 : ℝ) ^ r - 1) / Dbar k
  have hw0_nonneg (k : Fin K) : 0 ≤ w0 k :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hr.le)) (hD k).le
  let Xbar : ℝ := ∑ k : Fin K, w0 k * (1 - p k)
  have hXbar_nonneg : 0 ≤ Xbar :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hw0_nonneg k) (sub_nonneg.mpr (statPhaseOneProb_mem_Icc ξ₀ (γ k) (aGa k) r).2)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ zero_lt_one
  have hδ₀_le_one : δ₀ ≤ 1 := min_le_right δ 1
  have hδ₀_le_δ : δ₀ ≤ δ := min_le_left δ 1
  have h4le : (4 : ℝ) ≤ 4 / δ₀ := by rw [le_div_iff₀ hδ₀_pos]; linarith
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  have hlog_gt1 : 1 < Real.log (4 / δ₀) := hlog4.trans_le (Real.log_le_log (by norm_num) h4le)
  have hM_pos : 0 < M := mul_pos (by norm_num) (zero_lt_one.trans hlog_gt1)
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ₀_pos (by positivity))
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  let E₁ : Set (Fin K → ℂ) := {η | ∃ k : Fin K, ε * Dbar k ≤ |D η k - Dbar k|}
  have hP_E₁ : μ.real E₁ ≤
      2 * (K : ℝ) * Real.exp (-((ε ^ 2) / (4 * maxRelayLinkRatio ξ₀ γ aGa γd2d ξ r))) :=
    prob_exists_relayGain_deviation_le hξ₀ hγ ha hγd2d hξ r hD hε_pos (hε_half.trans (by norm_num))
  have hD_dev_of_not_E₁ {η : Fin K → ℂ} (hη : η ∉ E₁) (k : Fin K) :
      |D η k - Dbar k| < ε * Dbar k := by
    rw [mem_ofPred_eq, not_exists] at hη; exact lt_of_not_ge (hη k)
  have hD_pos_of_not_E₁ {η : Fin K → ℂ} (hη : η ∉ E₁) (k : Fin K) :
      0 < D η k ∧ (1 / 2 : ℝ) * Dbar k ≤ D η k ∧ D η k ≤ 2 * Dbar k := by
    have hk := hD_dev_of_not_E₁ hη k
    have hlow : (1 - ε) * Dbar k ≤ D η k := by linarith [(abs_lt.mp hk).1]
    have h12 : (1 / 2 : ℝ) * Dbar k ≤ D η k := by nlinarith [hD k, hε_half]
    have hup : D η k ≤ 2 * Dbar k := by nlinarith [(abs_lt.mp hk).2, hD k, hε_half]
    exact ⟨by nlinarith [hD k], h12, hup⟩
  have hcond_eq {η : Fin K → ℂ} (hη : η ∉ E₁) :
      condJointSuccessProb ξ₀ γ aGa γd2d ξ r η =
        Real.exp (-∑ k : Fin K, ((2 ^ r - 1) * (1 - statZ1 ξ₀ γ aGa r η k)) / D η k) := by
    refine condJointSuccessProb_eq_exp_sum_z1 ξ₀ γ aGa γd2d ξ hr η fun k _ ↦ ?_
    have hD_same : ∑ j ∈ (statRelaySet ξ₀ γ aGa r η).erase k, γd2d j k * ξ j = D η k := by
      have hU : (statRelaySet ξ₀ γ aGa r η).erase k =
          (Finset.univ.erase k).filter
            fun j ↦ r ≤ Real.logb 2 (1 + ξ₀ * γ j * ‖η j‖ ^ 2 * aGa j) := by
        ext j; simp [Finset.mem_erase, mem_statRelaySet_iff, and_comm]
      rw [hU, Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [statZ1_def]; split_ifs <;> simp
    rw [hD_same]; exact (hD_pos_of_not_E₁ hη k).1
  have hdet_eq : detJointSuccessProb ξ₀ γ aGa γd2d ξ r = Real.exp (-Xbar) := by
    rw [detJointSuccessProb_eq_exp_sum ξ₀ γ aGa γd2d ξ hr hD]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [w0, Dbar]; ring
  let s_scale : ℝ := if Xbar ≤ M then 1 else M / Xbar
  have hs_pos : 0 < s_scale := by
    dsimp [s_scale]; split_ifs with hXM
    · exact zero_lt_one
    · exact div_pos hM_pos (hM_pos.trans (lt_of_not_ge hXM))
  have hs_le_one : s_scale ≤ 1 := by
    dsimp [s_scale]; split_ifs with hXM
    · exact le_rfl
    · exact div_le_one_of_le₀ (le_of_not_ge hXM) hXbar_nonneg
  let ws : Fin K → ℝ := fun k ↦ s_scale * w0 k
  have hws_nonneg (k : Fin K) : 0 ≤ ws k := mul_nonneg hs_pos.le (hw0_nonneg k)
  have hws_le_H (k : Fin K) : ws k ≤ maxPhaseTwoHazard ξ₀ γ aGa γd2d ξ r :=
    (mul_le_of_le_one_left (hw0_nonneg k) hs_le_one).trans
      (div_le_maxPhaseTwoHazard ξ₀ γ aGa γd2d ξ r k)
  have hws_sum_le : ∑ k : Fin K, ws k * (1 - p k) ≤ M := by
    have hpull : ∑ k : Fin K, ws k * (1 - p k) = s_scale * Xbar := by
      dsimp [ws, Xbar]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpull]; dsimp [s_scale]; split_ifs with hXM
    · rw [one_mul]; exact hXM
    · rw [div_mul_cancel₀ _ (hM_pos.trans (lt_of_not_ge hXM)).ne']
  let E₂ : Set (Fin K → ℂ) :=
    {η | δ₀ / 4 ≤ |(∑ k : Fin K, ws k * (1 - statZ1 ξ₀ γ aGa r η k)) -
      (∑ k : Fin K, ws k * (1 - p k))|}
  have hP_E₂ : μ.real E₂ ≤ 16 * maxPhaseTwoHazard ξ₀ γ aGa γd2d ξ r * M / δ₀ ^ 2 := by
    have hcheb := prob_weighted_nonrelay_sum_deviation_le hξ₀ hγ ha r hws_nonneg hws_le_H
      (by positivity : 0 < δ₀ / 4)
    have hH0 := maxPhaseTwoHazard_nonneg ξ₀ γ aGa γd2d ξ r
    calc μ.real E₂
        ≤ maxPhaseTwoHazard ξ₀ γ aGa γd2d ξ r *
            (∑ k : Fin K, ws k * (1 - p k)) / (δ₀ / 4) ^ 2 := hcheb
      _ ≤ maxPhaseTwoHazard ξ₀ γ aGa γd2d ξ r * M / (δ₀ / 4) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hws_sum_le hH0) (sq_nonneg _)
      _ = 16 * maxPhaseTwoHazard ξ₀ γ aGa γd2d ξ r * M / δ₀ ^ 2 := by
          field_simp [hδ₀_pos.ne']; ring
  have hsub : {η | δ ≤ |condJointSuccessProb ξ₀ γ aGa γd2d ξ r η -
      detJointSuccessProb ξ₀ γ aGa γd2d ξ r|} ⊆ E₁ ∪ E₂ := by
    intro η hη; by_contra hnot; rw [mem_union, not_or] at hnot
    rcases hnot with ⟨hnot1, hnot2⟩
    have hlt2 : |(∑ k : Fin K, ws k * (1 - statZ1 ξ₀ γ aGa r η k)) -
        (∑ k : Fin K, ws k * (1 - p k))| < δ₀ / 4 := not_le.mp hnot2
    let S0 : ℝ := ∑ k : Fin K, w0 k * (1 - statZ1 ξ₀ γ aGa r η k)
    have hS0_nonneg : 0 ≤ S0 := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hw0_nonneg k) (sub_nonneg.mpr (statZ1_mem_Icc ξ₀ γ aGa r η k).2)
    let Xη : ℝ := ∑ k : Fin K, ((2 ^ r - 1) * (1 - statZ1 ξ₀ γ aGa r η k)) / D η k
    have hXη_nonneg : 0 ≤ Xη := Finset.sum_nonneg fun k _ ↦
      div_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hr.le))
        (sub_nonneg.mpr (statZ1_mem_Icc ξ₀ γ aGa r η k).2)) (hD_pos_of_not_E₁ hnot1 k).1.le
    have hdiff_lt : |condJointSuccessProb ξ₀ γ aGa γd2d ξ r η -
        detJointSuccessProb ξ₀ γ aGa γd2d ξ r| < δ₀ := by
      rw [hcond_eq hnot1, hdet_eq]
      by_cases hXM : Xbar ≤ M
      · have hs1 : s_scale = 1 := ite_eq_left hXM
        have hws_eq : ws = w0 := by ext k; simp [ws, hs1]
        rw [hws_eq] at hlt2
        have hS0_lt : S0 < M + 1 := by
          have habs := (abs_lt.mp hlt2).2
          change S0 - Xbar < δ₀ / 4 at habs; linarith
        have hXη_diff : |Xη - S0| ≤ 2 * ε * S0 := by
          have heq : Xη - S0 = ∑ k : Fin K,
              (w0 k * (1 - statZ1 ξ₀ γ aGa r η k)) * ((Dbar k - D η k) / D η k) := by
            dsimp [Xη, S0, w0]; rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hDk_pos := (hD_pos_of_not_E₁ hnot1 k).1
            have hDb0 : Dbar k ≠ 0 := (hD k).ne'
            change ((2 ^ r - 1) * (1 - statZ1 ξ₀ γ aGa r η k)) / D η k -
                ((2 ^ r - 1) / Dbar k) * (1 - statZ1 ξ₀ γ aGa r η k) =
              ((2 ^ r - 1) / Dbar k * (1 - statZ1 ξ₀ γ aGa r η k)) * ((Dbar k - D η k) / D η k)
            field_simp [hDk_pos.ne', hDb0]
          rw [heq, Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          have hterm0 : 0 ≤ w0 k * (1 - statZ1 ξ₀ γ aGa r η k) :=
            mul_nonneg (hw0_nonneg k) (sub_nonneg.mpr (statZ1_mem_Icc ξ₀ γ aGa r η k).2)
          rw [abs_mul, abs_of_nonneg hterm0]
          calc (w0 k * (1 - statZ1 ξ₀ γ aGa r η k)) * |(Dbar k - D η k) / D η k|
              ≤ (w0 k * (1 - statZ1 ξ₀ γ aGa r η k)) * (2 * ε) := by
                refine mul_le_mul_of_nonneg_left ?_ hterm0
                have hk_dev := hD_dev_of_not_E₁ hnot1 k
                obtain ⟨hDk_pos, h12, _⟩ := hD_pos_of_not_E₁ hnot1 k
                rw [abs_div, abs_of_pos hDk_pos, abs_sub_comm, div_le_iff₀ hDk_pos]
                nlinarith [hk_dev.le, hD k]
            _ = 2 * ε * (w0 k * (1 - statZ1 ξ₀ γ aGa r η k)) := by ring
        have h2εS0 : 2 * ε * S0 ≤ δ₀ / 4 := by
          calc 2 * ε * S0 ≤ 2 * (δ₀ / (8 * (M + 1))) * (M + 1) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right _ _) two_pos.le)
                  hS0_lt.le hS0_nonneg (by positivity)
            _ = δ₀ / 4 := by field_simp [(by positivity : (0 : ℝ) < M + 1).ne']; ring
        have htot : |Xη - Xbar| < δ₀ / 2 := by
          calc |Xη - Xbar| ≤ |Xη - S0| + |S0 - Xbar| := abs_sub_le Xη S0 Xbar
            _ < δ₀ / 4 + δ₀ / 4 := add_lt_add_of_le_of_lt (hXη_diff.trans h2εS0) hlt2
            _ = δ₀ / 2 := by ring
        calc |Real.exp (-Xη) - Real.exp (-Xbar)|
            ≤ |Xη - Xbar| := abs_exp_neg_sub_exp_neg_le hXη_nonneg hXbar_nonneg
          _ < δ₀ / 2 := htot
          _ < δ₀ := by linarith
      · have hM_lt_Xbar : M < Xbar := lt_of_not_ge hXM
        have hs_eq : s_scale = M / Xbar := ite_eq_right hXM
        have hws_sum_eq : ∑ k : Fin K, ws k * (1 - p k) = M := by
          have hpull : ∑ k : Fin K, ws k * (1 - p k) = s_scale * Xbar := by
            dsimp [ws, Xbar]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hpull, hs_eq, div_mul_cancel₀ M (hM_pos.trans hM_lt_Xbar).ne']
        rw [hws_sum_eq] at hlt2
        have hws_S_ge : M - δ₀ / 4 < ∑ k : Fin K, ws k * (1 - statZ1 ξ₀ γ aGa r η k) := by
          linarith [(abs_lt.mp hlt2).1]
        have hS0_ge : M - δ₀ / 4 < S0 := by
          refine hws_S_ge.trans_le (Finset.sum_le_sum fun k _ ↦ ?_)
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_left (hw0_nonneg k) hs_le_one)
            (sub_nonneg.mpr (statZ1_mem_Icc ξ₀ γ aGa r η k).2)
        have hXη_ge : (1 / 2) * S0 ≤ Xη := by
          dsimp [S0, Xη, w0]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
          obtain ⟨hDk_pos, _, hDk_le⟩ := hD_pos_of_not_E₁ hnot1 k
          have hnum0 : 0 ≤ ((2 : ℝ) ^ r - 1) * (1 - statZ1 ξ₀ γ aGa r η k) :=
            mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hr.le))
              (sub_nonneg.mpr (statZ1_mem_Icc ξ₀ γ aGa r η k).2)
          calc (1 / 2) * (((2 : ℝ) ^ r - 1) / Dbar k * (1 - statZ1 ξ₀ γ aGa r η k))
              = (((2 : ℝ) ^ r - 1) * (1 - statZ1 ξ₀ γ aGa r η k)) / (2 * Dbar k) := by ring
            _ ≤ (((2 : ℝ) ^ r - 1) * (1 - statZ1 ξ₀ γ aGa r η k)) / D η k :=
                div_le_div_of_nonneg_left hnum0 hDk_pos hDk_le
        have hXη_gt_log : Real.log (4 / δ₀) < Xη := by
          have h12_S0 : (1 / 2) * (M - δ₀ / 4) < Xη := by linarith
          dsimp [M] at h12_S0
          linarith
        have hexp_Xη : Real.exp (-Xη) < δ₀ / 4 := by
          calc Real.exp (-Xη) < Real.exp (-Real.log (4 / δ₀)) :=
                Real.exp_lt_exp.mpr (neg_lt_neg hXη_gt_log)
            _ = (4 / δ₀)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
            _ = δ₀ / 4 := by field_simp [hδ₀_pos.ne']
        have hexp_Xbar : Real.exp (-Xbar) < δ₀ / 4 := by
          have hXbar_gt : Real.log (4 / δ₀) < Xbar := by dsimp [M] at hM_lt_Xbar; linarith
          calc Real.exp (-Xbar) < Real.exp (-Real.log (4 / δ₀)) :=
                Real.exp_lt_exp.mpr (neg_lt_neg hXbar_gt)
            _ = (4 / δ₀)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
            _ = δ₀ / 4 := by field_simp [hδ₀_pos.ne']
        have habs_le : |Real.exp (-Xη) - Real.exp (-Xbar)| ≤
            Real.exp (-Xη) + Real.exp (-Xbar) :=
          abs_le.mpr ⟨by linarith [(Real.exp_pos (-Xη)).le, (Real.exp_pos (-Xbar)).le],
            by linarith [(Real.exp_pos (-Xη)).le, (Real.exp_pos (-Xbar)).le]⟩
        linarith
    have hge : δ ≤ |condJointSuccessProb ξ₀ γ aGa γd2d ξ r η -
        detJointSuccessProb ξ₀ γ aGa γd2d ξ r| := hη
    linarith
  calc μ.real {η | δ ≤ |condJointSuccessProb ξ₀ γ aGa γd2d ξ r η -
          detJointSuccessProb ξ₀ γ aGa γd2d ξ r|}
      ≤ μ.real (E₁ ∪ E₂) := measureReal_mono hsub
    _ ≤ μ.real E₁ + μ.real E₂ := measureReal_union_le E₁ E₂
    _ ≤ 2 * (K : ℝ) * Real.exp (-((ε ^ 2) / (4 * maxRelayLinkRatio ξ₀ γ aGa γd2d ξ r))) +
          16 * maxPhaseTwoHazard ξ₀ γ aGa γd2d ξ r * M / δ₀ ^ 2 := add_le_add hP_E₁ hP_E₂

/-- Tail-probability bound bounding the expectation error
`|statJointSuccessProb - detJointSuccessProb|` by `δ` plus the tail probability at level `δ`. -/
theorem abs_statJointSuccessProb_sub_detJointSuccessProb_le
    {K : ℕ} {ξ₀ : ℝ} {γ aGa : Fin K → ℝ} {γd2d : Fin K → Fin K → ℝ} {ξ : Fin K → ℝ}
    (hξ₀ : 0 ≤ ξ₀) (hγ : ∀ k, 0 ≤ γ k) (ha : ∀ k, 0 ≤ aGa k)
    (hγd2d : ∀ j k, 0 ≤ γd2d j k) (hξ : ∀ j, 0 ≤ ξ j) (r : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    |statJointSuccessProb ξ₀ γ aGa γd2d ξ r - detJointSuccessProb ξ₀ γ aGa γd2d ξ r| ≤
      δ + (stdComplexGaussianMeasure (Fin K)).real
        {η | δ ≤ |condJointSuccessProb ξ₀ γ aGa γd2d ξ r η -
          detJointSuccessProb ξ₀ γ aGa γd2d ξ r|} := by
  let μ := stdComplexGaussianMeasure (Fin K)
  let Y : (Fin K → ℂ) → ℝ := fun η ↦
    |condJointSuccessProb ξ₀ γ aGa γd2d ξ r η - detJointSuccessProb ξ₀ γ aGa γd2d ξ r|
  have hY_meas : Measurable Y :=
    continuous_abs.measurable.comp ((measurable_condJointSuccessProb ξ₀ γ aGa γd2d ξ r).sub
      measurable_const)
  have hY_le_one (η : Fin K → ℂ) : Y η ≤ 1 := by
    have hc := condJointSuccessProb_mem_Icc (ξ₀ := ξ₀) (γ := γ) (aGa := aGa) hγd2d hξ r η
    have hd := detJointSuccessProb_mem_Icc ξ₀ γ aGa γd2d ξ r
    exact abs_le.mpr ⟨by linarith [hc.1, hd.2], by linarith [hc.2, hd.1]⟩
  have hY_int : Integrable Y μ :=
    (integrable_const (1 : ℝ)).mono' hY_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun η ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hY_le_one η)
  let A : Set (Fin K → ℂ) := {η | δ ≤ Y η}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const hY_meas
  have hpoint (η : Fin K → ℂ) : Y η ≤ δ + A.indicator (1 : (Fin K → ℂ) → ℝ) η := by
    by_cases hη : η ∈ A
    · rw [Set.indicator_of_mem hη]; simp; linarith [hY_le_one η]
    · rw [Set.indicator_of_notMem hη, add_zero]; exact (not_le.mp hη).le
  have hcond_int : Integrable (condJointSuccessProb ξ₀ γ aGa γd2d ξ r) μ :=
    (integrable_const (1 : ℝ)).mono'
      (measurable_condJointSuccessProb ξ₀ γ aGa γd2d ξ r).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η ↦ by
        have hc := condJointSuccessProb_mem_Icc (ξ₀ := ξ₀) (γ := γ) (aGa := aGa) hγd2d hξ r η
        rw [Real.norm_of_nonneg hc.1]; exact hc.2)
  have hdiff_eq : statJointSuccessProb ξ₀ γ aGa γd2d ξ r -
      detJointSuccessProb ξ₀ γ aGa γd2d ξ r =
      ∫ η, (condJointSuccessProb ξ₀ γ aGa γd2d ξ r η -
        detJointSuccessProb ξ₀ γ aGa γd2d ξ r) ∂μ := by
    rw [statJointSuccessProb_eq_integral_condJointSuccessProb hξ₀ hγ ha hγd2d hξ r]
    change ∫ η, condJointSuccessProb ξ₀ γ aGa γd2d ξ r η ∂μ -
        detJointSuccessProb ξ₀ γ aGa γd2d ξ r = _
    rw [integral_sub hcond_int (integrable_const _), integral_const]
    simp [measureReal_def]
  rw [hdiff_eq]
  calc |∫ η, (condJointSuccessProb ξ₀ γ aGa γd2d ξ r η -
          detJointSuccessProb ξ₀ γ aGa γd2d ξ r) ∂μ|
      ≤ ∫ η, Y η ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ η, (δ + A.indicator (1 : (Fin K → ℂ) → ℝ) η) ∂μ :=
        integral_mono hY_int ((integrable_const δ).add ((integrable_const 1).indicator hA_meas))
          hpoint
    _ = δ + μ.real A := by
        have hadd := integral_add (integrable_const (μ := μ) δ)
          ((integrable_const (1 : ℝ)).indicator hA_meas)
        calc ∫ η, (δ + A.indicator (1 : (Fin K → ℂ) → ℝ) η) ∂μ
            = ∫ η, δ ∂μ + ∫ η, A.indicator (1 : (Fin K → ℂ) → ℝ) η ∂μ := hadd
          _ = δ + μ.real A := by
            rw [integral_const, integral_indicator_one hA_meas]
            simp [measureReal_def]


end DeterministicEquivalent

end Papers.arxiv_2102_01624
