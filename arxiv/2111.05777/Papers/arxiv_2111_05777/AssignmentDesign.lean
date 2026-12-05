module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Cardinaels, Sem Borst, Johan S. H.
   van Leeuwaarden, "Power-of-two sampling in redundancy systems: the impact of assignment
   constraints", arXiv:2111.05777, https://arxiv.org/abs/2111.05777. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05777.LightTraffic

import Mathlib.Tactic.FinCases

/-!
# Coefficient-Ratio Stochastic Dominance, Birth-Death Representation, and Assignment Design

This module formalizes Remark 4 and Appendix B, the surrogate
birth-and-death stationary product form, and Section 4.1 binary job-type assignment design
optimization and Remark 6 infeasibility counterexample for parallel-server redundancy systems
(`arXiv:2111.05777v2`), verified under standard Lean axioms.

## Main declarations

* `alphaCoeff_div_le_of_ratio_le`, `alphaCoeff_le_of_ratio_le`,
  `stochastic_dominance_of_alphaCoeff_ratio_le`: consecutive occupancy-ratio telescoping and global
  first-order stochastic dominance $Q(P') \le_{\mathrm{st}} Q(P)$.
* `bdEffectiveDeathRate`, `cocQueuePMF_eq_bdEffectiveDeathRate_prod`: surrogate birth-and-death
  effective death rates $\mu \alpha_{q-1}(P) / \alpha_q(P)$ and stationary product formula.
* `IsBinaryJobAssignment`, `assignmentPolicy`, `isProbDist_assignmentPolicy`,
  `IsFeasibleJobAssignment`, `isFeasibleJobAssignment_iff_isCocStable`,
  `exists_isMinOn_alphaCoeff_two_assignment`, `exists_isFeasibleJobAssignment_four_two`,
  `not_exists_isFeasibleJobAssignment_four_two`: binary job-type assignment optimization,
  non-vacuity on $N = 4$ servers, and the four-server infeasibility counterexample.

## Source correspondence

Source file: `redundancy_systems_light_traffic_arxiv.tex`
(`arXiv:2111.05777v2`):

* Subsection 3.2 Remark 4 & Appendix B: `alphaCoeff_div_le_of_ratio_le`,
  `alphaCoeff_le_of_ratio_le`,
  `stochastic_dominance_of_alphaCoeff_ratio_le`, `bdEffectiveDeathRate`,
  `cocQueuePMF_eq_bdEffectiveDeathRate_prod`.
* Subsection 4.1 & Remark 6:
  `IsBinaryJobAssignment`, `assignmentPolicy`, `isProbDist_assignmentPolicy`,
  `IsFeasibleJobAssignment`, `isFeasibleJobAssignment_iff_isCocStable`,
  `exists_isMinOn_alphaCoeff_two_assignment`, `exists_isFeasibleJobAssignment_four_two`,
  `not_exists_isFeasibleJobAssignment_four_two`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2111_05777

/-! ### 3. Consecutive Ratio Dominance, Global Stochastic Dominance, and Birth-Death Form -/

section RatioDominanceAndBirthDeath

/-- Consecutive occupancy-ratio dominance telescopes across all index pairs $l \le k$: if
$\alpha_{q-1}(P) / \alpha_q(P) \le \alpha_{q-1}(P') / \alpha_q(P')$ for all $q \ge 1$, then
$\alpha_l(P) / \alpha_k(P) \le \alpha_l(P') / \alpha_k(P')$ whenever $l \le k$. -/
theorem alphaCoeff_div_le_of_ratio_le {N : ℕ} {P' P : ServerPair N → ℝ}
    (hP' : IsProbDist P') (hP : IsProbDist P)
    (hratio : ∀ q : ℕ, 1 ≤ q →
      alphaCoeff N P (q - 1) / alphaCoeff N P q ≤ alphaCoeff N P' (q - 1) / alphaCoeff N P' q)
    {l k : ℕ} (hlk : l ≤ k) :
    alphaCoeff N P l / alphaCoeff N P k ≤ alphaCoeff N P' l / alphaCoeff N P' k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlk
  clear hlk
  induction d with
  | zero =>
    simp [div_self (alphaCoeff_pos hP l).ne', div_self (alphaCoeff_pos hP' l).ne']
  | succ d ih =>
    have hstep := hratio (l + d + 1) (Nat.le_add_left 1 (l + d))
    simp only [Nat.add_sub_cancel] at hstep
    have hmul_P : alphaCoeff N P l / alphaCoeff N P (l + (d + 1)) =
        (alphaCoeff N P l / alphaCoeff N P (l + d)) *
          (alphaCoeff N P (l + d) / alphaCoeff N P (l + d + 1)) := by
      rw [← Nat.add_assoc, div_mul_div_cancel₀ (alphaCoeff_pos hP (l + d)).ne']
    have hmul_P' : alphaCoeff N P' l / alphaCoeff N P' (l + (d + 1)) =
        (alphaCoeff N P' l / alphaCoeff N P' (l + d)) *
          (alphaCoeff N P' (l + d) / alphaCoeff N P' (l + d + 1)) := by
      rw [← Nat.add_assoc, div_mul_div_cancel₀ (alphaCoeff_pos hP' (l + d)).ne']
    rw [hmul_P, hmul_P']
    exact mul_le_mul ih hstep
      (div_nonneg (alphaCoeff_pos hP (l + d)).le (alphaCoeff_pos hP (l + d + 1)).le)
      (div_nonneg (alphaCoeff_pos hP' l).le (alphaCoeff_pos hP' (l + d)).le)

/-- Consecutive occupancy-ratio dominance implies pointwise coefficient dominance
$\alpha_q(P') \le \alpha_q(P)$ for every $q \in \mathbb{N}$. -/
theorem alphaCoeff_le_of_ratio_le {N : ℕ} {P' P : ServerPair N → ℝ}
    (hP' : IsProbDist P') (hP : IsProbDist P)
    (hratio : ∀ q : ℕ, 1 ≤ q →
      alphaCoeff N P (q - 1) / alphaCoeff N P q ≤ alphaCoeff N P' (q - 1) / alphaCoeff N P' q)
    (q : ℕ) :
    alphaCoeff N P' q ≤ alphaCoeff N P q := by
  have h0 := alphaCoeff_div_le_of_ratio_le hP' hP hratio (Nat.zero_le q)
  simp only [alphaCoeff_zero] at h0
  exact (one_div_le_one_div (alphaCoeff_pos hP q) (alphaCoeff_pos hP' q)).mp h0

/-- Global first-order stochastic dominance $Q(P') \le_{\mathrm{st}} Q(P)$ under consecutive
occupancy-ratio dominance: if $\alpha_{q-1}(P) / \alpha_q(P) \le \alpha_{q-1}(P') / \alpha_q(P')$
holds for all $q \ge 1$, then `cocQueueMeasure N lam mu P'` is stochastically dominated by
`cocQueueMeasure N lam mu P` at every common stable load $(\lambda, \mu)$. -/
theorem stochastic_dominance_of_alphaCoeff_ratio_le {N : ℕ} {lam mu : ℝ}
    {P' P : ServerPair N → ℝ} (hP' : IsProbDist P') (hP : IsProbDist P)
    (hStab' : IsCocStable N lam mu P') (hStab : IsCocStable N lam mu P)
    (hratio : ∀ q : ℕ, 1 ≤ q →
      alphaCoeff N P (q - 1) / alphaCoeff N P q ≤ alphaCoeff N P' (q - 1) / alphaCoeff N P' q) :
    IsStochasticallyDominated
      (cocQueueMeasure N lam mu P' hP' hStab')
      (cocQueueMeasure N lam mu P hP hStab) := by
  rw [cocQueueMeasure_def, cocQueueMeasure_def, isStochasticallyDominated_pmf_nat_iff]
  intro q
  rw [← cocQueueMeasure_def, ← cocQueueMeasure_def, cocQueueMeasure_Ici_toReal,
    cocQueueMeasure_Ici_toReal, cocTailProb_def, cocTailProb_def]
  let x : ℝ := (N : ℝ) * lam / mu
  have hx_nn : 0 ≤ x :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg N) hStab.lam_pos.le) hStab.mu_pos.le
  let a : ℕ → ℝ := fun n ↦ alphaCoeff N P n * x ^ n
  let b : ℕ → ℝ := fun n ↦ alphaCoeff N P' n * x ^ n
  have ha_sum : Summable a := summable_alphaCoeff_mul_pow hP hStab
  have hb_sum : Summable b := summable_alphaCoeff_mul_pow hP' hStab'
  have ha_shift : Summable (fun k : ℕ ↦ a (q + k)) := ha_sum.comp_injective (add_right_injective q)
  have hb_shift : Summable (fun k : ℕ ↦ b (q + k)) := hb_sum.comp_injective (add_right_injective q)
  have ha_pos : 0 < ∑' n : ℕ, a n := by
    change 0 < ∑' n : ℕ, alphaCoeff N P n * ((N : ℝ) * lam / mu) ^ n
    rw [← tsum_cocUnnormWeight_eq_tsum_alphaCoeff hP hStab]
    exact tsum_cocUnnormWeight_pos hP hStab
  have hb_pos : 0 < ∑' n : ℕ, b n := by
    change 0 < ∑' n : ℕ, alphaCoeff N P' n * ((N : ℝ) * lam / mu) ^ n
    rw [← tsum_cocUnnormWeight_eq_tsum_alphaCoeff hP' hStab']
    exact tsum_cocUnnormWeight_pos hP' hStab'
  change (∑' k : ℕ, b (q + k)) / (∑' l : ℕ, b l) ≤ (∑' k : ℕ, a (q + k)) / (∑' l : ℕ, a l)
  rw [div_le_div_iff₀ hb_pos ha_pos]
  have ha_split : (∑' l : ℕ, a l) = (∑ l ∈ Finset.range q, a l) + ∑' k : ℕ, a (q + k) := by
    rw [← ha_sum.sum_add_tsum_nat_add q]
    congr 1
    exact tsum_congr fun k ↦ by rw [Nat.add_comm]
  have hb_split : (∑' l : ℕ, b l) = (∑ l ∈ Finset.range q, b l) + ∑' k : ℕ, b (q + k) := by
    rw [← hb_sum.sum_add_tsum_nat_add q]
    congr 1
    exact tsum_congr fun k ↦ by rw [Nat.add_comm]
  have hcross : (∑' k : ℕ, b (q + k)) * (∑ l ∈ Finset.range q, a l) ≤
      (∑' k : ℕ, a (q + k)) * (∑ l ∈ Finset.range q, b l) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    rw [← tsum_mul_right, ← tsum_mul_right]
    refine (hb_shift.mul_right (a l)).tsum_le_tsum (fun k ↦ ?_) (ha_shift.mul_right (b l))
    have hlk : l ≤ q + k :=
      Nat.le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hl) (Nat.le_add_right q k))
    have hdiv := alphaCoeff_div_le_of_ratio_le hP' hP hratio hlk
    rw [div_le_div_iff₀ (alphaCoeff_pos hP (q + k)) (alphaCoeff_pos hP' (q + k))] at hdiv
    have hpow_nn : 0 ≤ x ^ (q + k) * x ^ l := mul_nonneg (pow_nonneg hx_nn _) (pow_nonneg hx_nn _)
    calc b (q + k) * a l
        = (alphaCoeff N P l * alphaCoeff N P' (q + k)) * (x ^ (q + k) * x ^ l) := by
          simp only [a, b]; ring
      _ ≤ (alphaCoeff N P' l * alphaCoeff N P (q + k)) * (x ^ (q + k) * x ^ l) :=
          mul_le_mul_of_nonneg_right hdiv hpow_nn
      _ = a (q + k) * b l := by simp only [a, b]; ring
  rw [ha_split, hb_split]
  linarith [mul_comm (∑' k : ℕ, b (q + k)) (∑' k : ℕ, a (q + k))]

/-- Effective state-$q$ death rate $\mu \frac{\alpha_{q-1}(P)}{\alpha_q(P)}$ of the surrogate
birth-and-death process sharing the stationary queue-length distribution of $Q_\lambda(P)$. -/
noncomputable def bdEffectiveDeathRate (N : ℕ) (mu : ℝ) (P : ServerPair N → ℝ) (q : ℕ) : ℝ :=
  mu * (alphaCoeff N P (q - 1) / alphaCoeff N P q)

/-- Definitional unfolding of `bdEffectiveDeathRate`. -/
theorem bdEffectiveDeathRate_def (N : ℕ) (mu : ℝ) (P : ServerPair N → ℝ) (q : ℕ) :
    bdEffectiveDeathRate N mu P q = mu * (alphaCoeff N P (q - 1) / alphaCoeff N P q) := by rfl

@[simp, grind =]
theorem bdEffectiveDeathRate_zero (N : ℕ) (mu : ℝ) (P : ServerPair N → ℝ) :
    bdEffectiveDeathRate N mu P 0 = mu := by simp [bdEffectiveDeathRate_def]

/-- At queue length $q = 1$, the effective birth-and-death departure rate equals $2\mu$ for every
edge selection probability distribution $P$. -/
theorem bdEffectiveDeathRate_one {N : ℕ} (mu : ℝ) {P : ServerPair N → ℝ} (hP : IsProbDist P) :
    bdEffectiveDeathRate N mu P 1 = 2 * mu := by
  rw [bdEffectiveDeathRate_def, Nat.sub_self, alphaCoeff_zero, alphaCoeff_one hP]
  ring

/-- For $\mu > 0$ and any probability distribution $P$, every effective death rate
`bdEffectiveDeathRate N mu P q` is strictly positive. -/
theorem bdEffectiveDeathRate_pos {N : ℕ} {mu : ℝ} (hmu : 0 < mu) {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (q : ℕ) :
    0 < bdEffectiveDeathRate N mu P q :=
  mul_pos hmu (div_pos (alphaCoeff_pos hP (q - 1)) (alphaCoeff_pos hP q))

/-- Ordering of `bdEffectiveDeathRate` for $\mu > 0$ is equivalent to ordering of the consecutive
occupancy ratios $\alpha_{q-1} / \alpha_q$. -/
theorem bdEffectiveDeathRate_le_iff {N : ℕ} {mu : ℝ} (hmu : 0 < mu)
    (P P' : ServerPair N → ℝ) (q : ℕ) :
    bdEffectiveDeathRate N mu P q ≤ bdEffectiveDeathRate N mu P' q ↔
      alphaCoeff N P (q - 1) / alphaCoeff N P q ≤ alphaCoeff N P' (q - 1) / alphaCoeff N P' q := by
  rw [bdEffectiveDeathRate_def, bdEffectiveDeathRate_def, mul_le_mul_iff_right₀ hmu]

/-- Birth-and-death stationary product formula: the stationary queue-length probability
`(cocQueuePMF N lam mu P hP hStab q).toReal` equals that of a birth-and-death process with
constant arrival rate $N\lambda$ and state-$i$ death rate `bdEffectiveDeathRate N mu P i`. -/
theorem cocQueuePMF_eq_bdEffectiveDeathRate_prod {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (q : ℕ) :
    (cocQueuePMF N lam mu P hP hStab 0).toReal *
        (∏ i ∈ Finset.Icc 1 q, ((N : ℝ) * lam / bdEffectiveDeathRate N mu P i)) =
      (cocQueuePMF N lam mu P hP hStab q).toReal := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 q), ← mul_assoc, ih,
      cocQueuePMF_apply_toReal_eq_zero_mul_alphaCoeff N hP hStab q,
      cocQueuePMF_apply_toReal_eq_zero_mul_alphaCoeff N hP hStab (q + 1),
      bdEffectiveDeathRate_def, Nat.add_sub_cancel]
    have hmu_ne : mu ≠ 0 := hStab.mu_pos.ne'
    have hq_ne : alphaCoeff N P q ≠ 0 := (alphaCoeff_pos hP q).ne'
    have hq1_ne : alphaCoeff N P (q + 1) ≠ 0 := (alphaCoeff_pos hP (q + 1)).ne'
    rw [pow_succ]
    field_simp [hmu_ne, hq_ne, hq1_ne]

end RatioDominanceAndBirthDeath

/-! ### 4. Binary Job-Type Assignment Design Optimization and Remark 6 Counterexample -/

section JobAssignmentDesign

/-- A binary job-type assignment matrix $x \in \{0, 1\}^{\mathcal{E} \times K}$ assigning each of
the $K$ job types to a single unordered server pair ($\sum_{e \in \mathcal{E}} x_{e,k} = 1$). -/
def IsBinaryJobAssignment {N K : ℕ} (x : ServerPair N → Fin K → ℝ) : Prop :=
  (∀ e k, x e k = 0 ∨ x e k = 1) ∧ ∀ k : Fin K, ∑ e : ServerPair N, x e k = 1

/-- Definitional unfolding of `IsBinaryJobAssignment`. -/
theorem isBinaryJobAssignment_def {N K : ℕ} (x : ServerPair N → Fin K → ℝ) :
    IsBinaryJobAssignment x =
      ((∀ e k, x e k = 0 ∨ x e k = 1) ∧ ∀ k : Fin K, ∑ e : ServerPair N, x e k = 1) := by rfl

@[simp, grind =]
theorem isBinaryJobAssignment_iff {N K : ℕ} {x : ServerPair N → Fin K → ℝ} :
    IsBinaryJobAssignment x ↔
      (∀ e k, x e k = 0 ∨ x e k = 1) ∧ ∀ k : Fin K, ∑ e : ServerPair N, x e k = 1 := by rfl

/-- Every entry of a binary job assignment matrix is nonnegative. -/
theorem IsBinaryJobAssignment.nonneg {N K : ℕ} {x : ServerPair N → Fin K → ℝ}
    (hx : IsBinaryJobAssignment x) (e : ServerPair N) (k : Fin K) : 0 ≤ x e k := by
  rcases hx.1 e k with h0 | h1 <;> linarith

/-- Every entry of a binary job assignment matrix is at most $1$. -/
theorem IsBinaryJobAssignment.le_one {N K : ℕ} {x : ServerPair N → Fin K → ℝ}
    (hx : IsBinaryJobAssignment x) (e : ServerPair N) (k : Fin K) : x e k ≤ 1 := by
  rcases hx.1 e k with h0 | h1 <;> linarith

/-- Under `IsBinaryJobAssignment x`, each job type $k$ is assigned to a unique server pair
$e \in \mathcal{E}$ with $x_{e,k} = 1$. -/
theorem IsBinaryJobAssignment.existsUnique_edge {N K : ℕ} {x : ServerPair N → Fin K → ℝ}
    (hx : IsBinaryJobAssignment x) (k : Fin K) :
    ∃! e : ServerPair N, x e k = 1 := by
  have hex : ∃ e : ServerPair N, x e k = 1 := by
    by_contra! hall
    have hzero : ∀ e : ServerPair N, x e k = 0 := fun e ↦
      (hx.1 e k).resolve_right (hall e)
    have hsum : (∑ e : ServerPair N, x e k) = 0 := Finset.sum_eq_zero fun e _ ↦ hzero e
    linarith [hx.2 k]
  obtain ⟨e₀, he₀⟩ := hex
  refine ⟨e₀, he₀, fun e₁ he₁ ↦ ?_⟩
  by_contra hne
  have hle : x e₁ k + x e₀ k ≤ ∑ e : ServerPair N, x e k :=
    Finset.add_le_sum (fun e _ ↦ hx.nonneg e k) (Finset.mem_univ e₁) (Finset.mem_univ e₀) hne
  linarith [hx.2 k]

/-- Edge selection policy $P(x)_e = \frac{1}{N\lambda} \sum_{k=1}^K \lambda_k x_{e,k}$ induced by
job-type arrival rates `jobRate` and an assignment matrix `x`. -/
noncomputable def assignmentPolicy {N K : ℕ} (lam : ℝ) (jobRate : Fin K → ℝ)
    (x : ServerPair N → Fin K → ℝ) : ServerPair N → ℝ :=
  fun e ↦ ((N : ℝ) * lam)⁻¹ * ∑ k : Fin K, jobRate k * x e k

/-- Definitional unfolding of `assignmentPolicy`. -/
theorem assignmentPolicy_def {N K : ℕ} (lam : ℝ) (jobRate : Fin K → ℝ)
    (x : ServerPair N → Fin K → ℝ) :
    assignmentPolicy lam jobRate x =
      fun e ↦ ((N : ℝ) * lam)⁻¹ * ∑ k : Fin K, jobRate k * x e k := by rfl

@[simp, grind =]
theorem assignmentPolicy_apply {N K : ℕ} (lam : ℝ) (jobRate : Fin K → ℝ)
    (x : ServerPair N → Fin K → ℝ) (e : ServerPair N) :
    assignmentPolicy lam jobRate x e =
      ((N : ℝ) * lam)⁻¹ * ∑ k : Fin K, jobRate k * x e k := by rfl

/-- Aggregate arrival rate into any subset $I \subseteq \mathcal{E}$ under
`assignmentPolicy lam jobRate x` equals $\sum_{k=1}^K \lambda_k \sum_{e \in I} x_{e,k}$ whenever
$N > 0$ and $\lambda > 0$. -/
theorem mul_lam_sum_assignmentPolicy {N K : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : 0 < lam)
    (jobRate : Fin K → ℝ) (x : ServerPair N → Fin K → ℝ) (I : Finset (ServerPair N)) :
    (N : ℝ) * lam * (∑ e ∈ I, assignmentPolicy lam jobRate x e) =
      ∑ k : Fin K, jobRate k * (∑ e ∈ I, x e k) := by
  have hNlam_ne : (N : ℝ) * lam ≠ 0 := (mul_pos (Nat.cast_pos.mpr hN) hlam).ne'
  simp_rw [assignmentPolicy_apply, ← Finset.mul_sum]
  rw [← mul_assoc, mul_inv_cancel₀ hNlam_ne, one_mul, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum I (fun e ↦ x e k) (jobRate k)).symm

/-- When $N > 0$, $\lambda > 0$, job-type arrival rates `jobRate` are nonnegative and sum to
$N\lambda$, and `IsBinaryJobAssignment x` holds, `assignmentPolicy lam jobRate x` is a probability
distribution on `ServerPair N`. -/
theorem isProbDist_assignmentPolicy {N K : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : 0 < lam)
    {jobRate : Fin K → ℝ} (hrate_nn : ∀ k, 0 ≤ jobRate k)
    (hrate_sum : ∑ k : Fin K, jobRate k = (N : ℝ) * lam)
    {x : ServerPair N → Fin K → ℝ} (hx : IsBinaryJobAssignment x) :
    IsProbDist (assignmentPolicy lam jobRate x) := by
  rw [isProbDist_iff]
  have hNlam_pos : 0 < (N : ℝ) * lam := mul_pos (Nat.cast_pos.mpr hN) hlam
  refine ⟨fun e ↦ ?_, ?_⟩
  · rw [assignmentPolicy_apply]
    exact mul_nonneg (inv_nonneg.mpr hNlam_pos.le)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hrate_nn k) (hx.nonneg e k))
  · have htot := mul_lam_sum_assignmentPolicy hN hlam jobRate x Finset.univ
    simp_rw [hx.2, mul_one] at htot
    rw [hrate_sum] at htot
    exact mul_left_cancel₀ hNlam_pos.ne' (htot.trans (mul_one _).symm)

/-- Feasibility predicate for the light-traffic job-type assignment design problem: positive rates
$\lambda, \mu > 0$, binary single-edge assignment `IsBinaryJobAssignment x`, and subset stability
$\sum_{k=1}^K \lambda_k \sum_{e \in I} x_{e,k} < \mu |\bigcup_{e \in I} e|$ for every nonempty
subset $I \subseteq \mathcal{E}$. -/
def IsFeasibleJobAssignment {N K : ℕ} (lam mu : ℝ) (jobRate : Fin K → ℝ)
    (x : ServerPair N → Fin K → ℝ) : Prop :=
  0 < lam ∧ 0 < mu ∧ IsBinaryJobAssignment x ∧
    ∀ I : Finset (ServerPair N), I.Nonempty →
      ∑ k : Fin K, jobRate k * (∑ e ∈ I, x e k) < mu * ((coveredEdgeSet I).card : ℝ)

/-- Definitional unfolding of `IsFeasibleJobAssignment`. -/
theorem isFeasibleJobAssignment_def {N K : ℕ} (lam mu : ℝ) (jobRate : Fin K → ℝ)
    (x : ServerPair N → Fin K → ℝ) :
    IsFeasibleJobAssignment lam mu jobRate x =
      (0 < lam ∧ 0 < mu ∧ IsBinaryJobAssignment x ∧
        ∀ I : Finset (ServerPair N), I.Nonempty →
          ∑ k : Fin K, jobRate k * (∑ e ∈ I, x e k) < mu * ((coveredEdgeSet I).card : ℝ)) := by rfl

@[simp, grind =]
theorem isFeasibleJobAssignment_iff {N K : ℕ} {lam mu : ℝ} {jobRate : Fin K → ℝ}
    {x : ServerPair N → Fin K → ℝ} :
    IsFeasibleJobAssignment lam mu jobRate x ↔
      0 < lam ∧ 0 < mu ∧ IsBinaryJobAssignment x ∧
        ∀ I : Finset (ServerPair N), I.Nonempty →
          ∑ k : Fin K, jobRate k * (∑ e ∈ I, x e k) < mu * ((coveredEdgeSet I).card : ℝ) := by rfl

/-- For any binary assignment `x` under nonnegative job-type arrival rates summing to $N\lambda$
($N > 0$), `IsFeasibleJobAssignment lam mu jobRate x` holds if and only if the induced edge
selection policy `assignmentPolicy lam jobRate x` satisfies `IsCocStable N lam mu`. -/
theorem isFeasibleJobAssignment_iff_isCocStable {N K : ℕ} (hN : 0 < N) {lam mu : ℝ}
    {jobRate : Fin K → ℝ} (hrate_nn : ∀ k, 0 ≤ jobRate k)
    (hrate_sum : ∑ k : Fin K, jobRate k = (N : ℝ) * lam)
    {x : ServerPair N → Fin K → ℝ} (hx : IsBinaryJobAssignment x) :
    IsFeasibleJobAssignment lam mu jobRate x ↔
      IsCocStable N lam mu (assignmentPolicy lam jobRate x) := by
  constructor
  · rintro ⟨hlam, hmu, _, hsub⟩
    have hP := isProbDist_assignmentPolicy hN hlam hrate_nn hrate_sum hx
    rw [isCocStable_iff_forall_nonempty hP]
    refine ⟨hlam, hmu, fun I hI ↦ ?_⟩
    rw [mul_lam_sum_assignmentPolicy hN hlam jobRate x I]
    exact hsub I hI
  · intro hStab
    have hlam : 0 < lam := hStab.lam_pos
    have hmu : 0 < mu := hStab.mu_pos
    have hP := isProbDist_assignmentPolicy hN hlam hrate_nn hrate_sum hx
    rw [isCocStable_iff_forall_nonempty hP] at hStab
    refine ⟨hlam, hmu, hx, fun I hI ↦ ?_⟩
    rw [← mul_lam_sum_assignmentPolicy hN hlam jobRate x I]
    exact hStab.2.2 I hI

private lemma finite_setOf_isBinaryJobAssignment (N K : ℕ) :
    ({x : ServerPair N → Fin K → ℝ | IsBinaryJobAssignment x}).Finite := by
  have h01 : ({(0 : ℝ), 1} : Set ℝ).Finite := Set.toFinite _
  have hgrid : (Set.pi Set.univ fun _ : ServerPair N ↦
      Set.pi Set.univ fun _ : Fin K ↦ ({(0 : ℝ), 1} : Set ℝ)).Finite :=
    Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ h01
  refine hgrid.subset fun x hx e _ k _ ↦ ?_
  simpa using hx.1 e k

/-- Whenever at least one feasible binary job assignment exists, the $\alpha_2$ design objective
`x ↦ alphaCoeff N (assignmentPolicy lam jobRate x) 2` attains its global minimum over the finite
set of feasible assignments. -/
theorem exists_isMinOn_alphaCoeff_two_assignment {N K : ℕ} {lam mu : ℝ} {jobRate : Fin K → ℝ}
    (hfeas : {x : ServerPair N → Fin K → ℝ | IsFeasibleJobAssignment lam mu jobRate x}.Nonempty) :
    ∃ x₀ : ServerPair N → Fin K → ℝ,
      IsFeasibleJobAssignment lam mu jobRate x₀ ∧
        IsMinOn (fun x ↦ alphaCoeff N (assignmentPolicy lam jobRate x) 2)
          {x | IsFeasibleJobAssignment lam mu jobRate x} x₀ := by
  have hfin :
      ({x : ServerPair N → Fin K → ℝ | IsFeasibleJobAssignment lam mu jobRate x}).Finite :=
    (finite_setOf_isBinaryJobAssignment N K).subset fun _ hx ↦ hx.2.2.1
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image hfin.toFinset
    (fun x ↦ alphaCoeff N (assignmentPolicy lam jobRate x) 2) (hfin.toFinset_nonempty.mpr hfeas)
  exact ⟨x₀, hfin.mem_toFinset.mp hx₀, fun x hx ↦ hmin x (hfin.mem_toFinset.mpr hx)⟩

/-- Four-server, two-job-type infeasibility counterexample: for any $\mu > 0$ and
$\delta \in (0, 1)$, the positive arrival-rate vector $\lambda_1 = (2 + \delta)\mu$,
$\lambda_2 = (2 - 2\delta)\mu$ with per-server average $\lambda = \frac{4 - \delta}{4}\mu$
satisfies $0 < \lambda < \mu$ and $\lambda_1 + \lambda_2 = 4\lambda$, yet admits no feasible
binary job assignment on $4$ servers. -/
theorem not_exists_isFeasibleJobAssignment_four_two {mu δ : ℝ} (hmu : 0 < mu)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let jobRate : Fin 2 → ℝ := ![(2 + δ) * mu, (2 - 2 * δ) * mu]
    let lam : ℝ := (4 - δ) / 4 * mu
    0 < lam ∧ lam < mu ∧ (∑ k : Fin 2, jobRate k = 4 * lam) ∧ (∀ k : Fin 2, 0 < jobRate k) ∧
      ¬ ∃ x : ServerPair 4 → Fin 2 → ℝ, IsFeasibleJobAssignment lam mu jobRate x := by
  intro jobRate lam
  rcases hδ with ⟨hδ0, hδ1⟩
  have hlam_pos : 0 < lam := mul_pos (by linarith) hmu
  have hlam_lt : lam < mu := by
    have hlt1 : (4 - δ) / 4 < 1 := by linarith
    calc lam = (4 - δ) / 4 * mu := rfl
      _ < 1 * mu := mul_lt_mul_of_pos_right hlt1 hmu
      _ = mu := one_mul mu
  have hsum : ∑ k : Fin 2, jobRate k = 4 * lam := by
    rw [Fin.sum_univ_two]
    simp only [jobRate, lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hpos_all : ∀ k : Fin 2, 0 < jobRate k := by
    rw [Fin.forall_fin_two]
    exact ⟨mul_pos (by linarith) hmu, mul_pos (by linarith) hmu⟩
  refine ⟨hlam_pos, hlam_lt, hsum, hpos_all, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨_, _, hbin, hsub⟩ := hx
  obtain ⟨e₀, he₀, _⟩ := hbin.existsUnique_edge 0
  have hI := hsub {e₀} (Finset.singleton_nonempty e₀)
  have hcov : (coveredEdgeSet ({e₀} : Finset (ServerPair 4))).card = 2 := by
    rw [coveredEdgeSet_def, Finset.singleton_biUnion, card_pairServers]
  rw [hcov, Fin.sum_univ_two, Finset.sum_singleton, Finset.sum_singleton, he₀, mul_one] at hI
  simp only [jobRate, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] at hI
  have hx1_nn : 0 ≤ (2 - 2 * δ) * mu * x e₀ 1 :=
    mul_nonneg (hpos_all 1).le (hbin.nonneg e₀ 1)
  have hδmu_pos : 0 < δ * mu := mul_pos hδ0 hmu
  linarith


/-- Concrete intended-domain non-vacuity witness on $N = 4$ servers with $K = 2$ job types:
for any $0 < \lambda < \mu$ and balanced job-type arrival rates $\lambda_1 = \lambda_2 = 2\lambda$,
routing job type $0$ to $\{0, 1\}$ and job type $1$ to $\{2, 3\}$ yields a feasible stable binary
job assignment across the entire load interval $\lambda \in (0, \mu)$. -/
theorem exists_isFeasibleJobAssignment_four_two {lam mu : ℝ} (hlam : 0 < lam) (hlt : lam < mu) :
    let jobRate : Fin 2 → ℝ := ![2 * lam, 2 * lam]
    (∑ k : Fin 2, jobRate k = 4 * lam) ∧
      ∃ x : ServerPair 4 → Fin 2 → ℝ, IsFeasibleJobAssignment lam mu jobRate x := by
  intro jobRate
  have hmu : 0 < mu := hlam.trans hlt
  have hsum : ∑ k : Fin 2, jobRate k = 4 * lam := by
    rw [Fin.sum_univ_two]
    simp only [jobRate, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨hsum, ?_⟩
  classical
  let e01 : ServerPair 4 := mkServerPair 0 1 (by decide)
  let e23 : ServerPair 4 := mkServerPair 2 3 (by decide)
  let x : ServerPair 4 → Fin 2 → ℝ := fun e k ↦
    if k = 0 then (if e = e01 then 1 else 0) else (if e = e23 then 1 else 0)
  have hbin : IsBinaryJobAssignment x := by
    refine ⟨fun e k ↦ ?_, fun k ↦ ?_⟩
    · by_cases hk : k = 0 <;> simp only [x, hk, ↓reduceIte] <;> split_ifs <;> simp
    · by_cases hk : k = 0 <;> simp [x, hk]
  refine ⟨x, hlam, hmu, hbin, fun I hI ↦ ?_⟩
  rw [Fin.sum_univ_two]
  simp only [jobRate, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hs0 : ∑ e ∈ I, x e 0 = if e01 ∈ I then 1 else 0 := by
    simp only [x, ↓reduceIte, Finset.sum_ite_eq']
  have hs1 : ∑ e ∈ I, x e 1 = if e23 ∈ I then 1 else 0 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [x, h10, ↓reduceIte, Finset.sum_ite_eq']
  rw [hs0, hs1]
  by_cases h0 : e01 ∈ I <;> by_cases h1 : e23 ∈ I
  · have hcov4 : 4 ≤ (coveredEdgeSet I).card := by
      have hsub : ({0, 1, 2, 3} : Finset (Fin 4)) ⊆ coveredEdgeSet I := by
        intro v _
        rw [mem_coveredEdgeSet_iff]
        fin_cases v
        · exact ⟨e01, h0, by simp [e01]⟩
        · exact ⟨e01, h0, by simp [e01]⟩
        · exact ⟨e23, h1, by simp [e23]⟩
        · exact ⟨e23, h1, by simp [e23]⟩
      calc 4 = ({0, 1, 2, 3} : Finset (Fin 4)).card := by decide
        _ ≤ (coveredEdgeSet I).card := Finset.card_le_card hsub
    have hcov4' : (4 : ℝ) ≤ ((coveredEdgeSet I).card : ℝ) := by exact_mod_cast hcov4
    simp only [h0, h1, ↓reduceIte]
    calc 2 * lam * 1 + 2 * lam * 1 = 4 * lam := by ring
      _ < 4 * mu := by linarith
      _ ≤ mu * ((coveredEdgeSet I).card : ℝ) := by nlinarith
  · have hcov2 : (2 : ℝ) ≤ ((coveredEdgeSet I).card : ℝ) := by
      exact_mod_cast two_le_card_coveredEdgeSet hI
    simp only [h0, h1, ↓reduceIte]
    calc 2 * lam * 1 + 2 * lam * 0 = 2 * lam := by ring
      _ < 2 * mu := by linarith
      _ ≤ mu * ((coveredEdgeSet I).card : ℝ) := by nlinarith
  · have hcov2 : (2 : ℝ) ≤ ((coveredEdgeSet I).card : ℝ) := by
      exact_mod_cast two_le_card_coveredEdgeSet hI
    simp only [h0, h1, ↓reduceIte]
    calc 2 * lam * 0 + 2 * lam * 1 = 2 * lam := by ring
      _ < 2 * mu := by linarith
      _ ≤ mu * ((coveredEdgeSet I).card : ℝ) := by nlinarith
  · have hpos : 0 < mu * ((coveredEdgeSet I).card : ℝ) := mul_pos hmu
      (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_card_coveredEdgeSet hI))
    simp only [h0, h1, ↓reduceIte]
    linarith

end JobAssignmentDesign


end Papers.arxiv_2111_05777
