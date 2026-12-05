module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jixiang Zhang, Yinfei Xu, "On Age of
   Information for Discrete Time Status Updating System With Ber/G/1/1 Queues", arXiv:2109.00246
   (v1), https://arxiv.org/abs/2109.00246. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00246.BalanceEquations

/-!
# Explicit AoI Distribution and Mean AoI for the Discrete-Time Ber/Geo/1/1 Queue

This module formalizes the geometric service specialization of the $\mathrm{Ber/G/1/1}$ Age of
Information (AoI) analysis from Jixiang Zhang and Yinfei Xu, *On Age of Information for Discrete
Time Status Updating System With Ber/G/1/1 Queues* (`arXiv:2109.00246v1`), covering Section III-B,
Section IV, Appendix B, and Appendix C. Because the geometric service law is memoryless, the
paper's literal transition kernel and the physical $\mathrm{Ber/G/1/1}$ kernel coincide identically
here (proved in `TrueBerG11Process.lean`), so Theorem 3, Corollary 2, Equation (13), and Corollary 3
hold verbatim for the physical $\mathrm{Ber/Geo/1/1}$ queue.

## Main declarations

- `geoServiceProb`: geometric packet service time distribution $\Pr\{B = k\} = (1 - \gamma)^{k - 1}
  \gamma$ ($k \ge 1$), together with tail sum `serviceTail_geoServiceProb`, conditional transition
  probabilities, and specialization of `berG11NormDenom` and `berG11AuxF`.
- `berGeo11Stationary`, `berG11Stationary_geoServiceProb_eq`,
  `berGeo11Stationary_isStationaryDistribution`: explicit closed-form stationary probabilities
  $\pi_{(n, m)}$ for the $\mathrm{Ber/Geo/1/1}$ queue, their derivation from the general
  $\mathrm{Ber/G/1/1}$ formula, summability to $1$, and direct balance-equation verification.
- `berGeo11AoIPMF`, `berGeo11AoICDF`, `berG11AoIPMF_geoServiceProb_eq`,
  `berG11AoICDF_geoServiceProb_eq`: explicit stationary PMF and CDF of the discrete AoI, with
  nonnegativity, unit total mass, and limit $1$.
- `berGeo11MarginalPacketAge`, `berGeo11NotIdleProb`, `berGeo11_cond_packetAge_eq_geoServiceProb`:
  marginal distribution of the in-system packet age $M$ and recovery of the geometric service law
  upon conditioning on a non-idle server.
- `discreteTrafficIntensity`, `mm11ContinuousMeanAoI`, `mm11ContinuousMeanAoI_of_rho`,
  `berGeo11MeanAoIFormula`, `stationaryMeanAoI_berGeo11AoIPMF`,
  `tendsto_berGeo11MeanAoIFormula_scaled`, `tendsto_berGeo11MeanAoIFormula_normalized`:
  closed-form stationary mean discrete AoI, its continuous-time $\mathrm{M/M/1/1}$ limit, strict
  comparison with continuous AoI, and Section IV numerical benchmark checks.

## Source correspondence

- Section III-B, Equation (10): `geoServiceProb`, `serviceTail_geoServiceProb`,
  `berG11NormDenom_geoServiceProb`, `berG11AuxF_geoServiceProb`.
- Section III-B, Theorem 3 and Appendix B: `berGeo11Stationary`,
  `berG11Stationary_geoServiceProb_eq`, `berGeo11Stationary_hasSum_one`,
  `berGeo11Stationary_isStationaryDistribution`,
  `berG11Stationary_isStationaryDistribution_geoServiceProb`.
- Section III-B, Corollary 2: `berGeo11AoIPMF`, `berGeo11AoICDF`,
  `berGeo11AoIPMF_eq_sum_stationary`, `berG11AoIPMF_geoServiceProb_eq`, `berGeo11AoICDF_eq_sum`,
  `berG11AoICDF_geoServiceProb_eq`, `hasSum_berGeo11AoIPMF`, `tendsto_berGeo11AoICDF`.
- Section III-B, Equation (13) and lines 855–877: `berGeo11MarginalPacketAge`,
  `berGeo11NotIdleProb`, `berGeo11MarginalPacketAge_eq`, `berGeo11NotIdleProb_eq`,
  `berGeo11_cond_packetAge_eq_geoServiceProb`.
- Section III-B, Corollary 3, Equation (14), and Appendix C: `discreteTrafficIntensity`,
  `mm11ContinuousMeanAoI`, `mm11ContinuousMeanAoI_of_rho`, `berGeo11MeanAoIFormula`,
  `stationaryMeanAoI_berGeo11AoIPMF`, `stationaryMeanAoI_berG11AoIPMF_geoServiceProb`,
  `tendsto_berGeo11MeanAoIFormula_scaled`, `tendsto_berGeo11MeanAoIFormula_normalized`.
- Section IV and Figure 3: `berGeo11MeanAoIFormula_lt_mm11ContinuousMeanAoI`,
  `berGeo11Stationary_benchmark_isStationaryDistribution`, `berG11Kernel_benchmark_isMarkovKernel`,
  `berGeo11MeanAoIFormula_benchmark_one`, `berGeo11MeanAoIFormula_benchmark_two`,
  `berGeo11AoIPMF_benchmark_one_at_one`, `berGeo11AoIPMF_benchmark_two_at_one`.
-/

public section

namespace Papers.arxiv_2109_00246

open Filter Topology BigOperators

/-! ## Section III-B: Geometric Service Distribution and Auxiliary Sequences -/

/-- Geometric service time probability distribution
$\Pr\{B = k\} = (1 - \gamma)^{k - 1} \gamma$ for $k \ge 1$ and $0$ for $k = 0$. -/
def geoServiceProb (γ : ℝ) (k : ℕ) : ℝ :=
  if 1 ≤ k then (1 - γ) ^ (k - 1) * γ else 0

theorem geoServiceProb_def (γ : ℝ) (k : ℕ) :
    geoServiceProb γ k = if 1 ≤ k then (1 - γ) ^ (k - 1) * γ else 0 := by rfl

@[simp, grind =]
theorem geoServiceProb_zero (γ : ℝ) : geoServiceProb γ 0 = 0 := by simp [geoServiceProb]

@[simp, grind =]
theorem geoServiceProb_succ (γ : ℝ) (k : ℕ) :
    geoServiceProb γ (k + 1) = (1 - γ) ^ k * γ := by simp [geoServiceProb]

theorem geoServiceProb_of_one_le (γ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    geoServiceProb γ k = (1 - γ) ^ (k - 1) * γ := by simp [geoServiceProb, hk]

theorem geoServiceProb_one (γ : ℝ) : geoServiceProb γ 1 = γ := by simp [geoServiceProb]

theorem geoServiceProb_eq_interarrivalProb (γ : ℝ) :
    geoServiceProb γ = interarrivalProb γ := by
  ext k; rw [geoServiceProb_def, interarrivalProb_def]

theorem geoServiceProb_nonneg {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    0 ≤ geoServiceProb γ k := by
  rw [geoServiceProb_eq_interarrivalProb]
  exact interarrivalProb_nonneg hγ0 hγ1 k

/-- The geometric service time distribution sums to $1$ for any $\gamma \in (0, 1]$. -/
theorem hasSum_geoServiceProb {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    HasSum (geoServiceProb γ) 1 := by
  rw [geoServiceProb_eq_interarrivalProb]
  exact hasSum_interarrivalProb hγ0 hγ1

theorem summable_geoServiceProb {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    Summable (geoServiceProb γ) :=
  (hasSum_geoServiceProb hγ0 hγ1).summable

theorem tsum_geoServiceProb {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑' k : ℕ, geoServiceProb γ k) = 1 :=
  (hasSum_geoServiceProb hγ0 hγ1).tsum_eq

theorem tsum_geoServiceProb_shift {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑' k : ℕ, geoServiceProb γ (k + 1)) = 1 := by
  have h := hasSum_geoServiceProb hγ0 hγ1
  rw [← hasSum_nat_add_iff' 1] at h
  simpa using h.tsum_eq

/-- For the geometric service law with parameter $\gamma \in (0, 1]$, the tail probability
satisfies $\Pr\{B > m\} = (1 - \gamma)^m$ for all $m \ge 0$. -/
theorem serviceTail_geoServiceProb {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (m : ℕ) :
    serviceTail (geoServiceProb γ) m = (1 - γ) ^ m := by
  rw [serviceTail_def]
  have hgeom : HasSum (fun k : ℕ ↦ (1 - γ) ^ k) γ⁻¹ := by
    simpa only [sub_sub_cancel] using hasSum_geometric_of_lt_one (sub_nonneg.mpr hγ1)
      (sub_lt_self 1 hγ0)
  have hmul : HasSum (fun k : ℕ ↦ ((1 - γ) ^ m * γ) * (1 - γ) ^ k)
      (((1 - γ) ^ m * γ) * γ⁻¹) := hgeom.mul_left ((1 - γ) ^ m * γ)
  have hfun : (fun k : ℕ ↦ geoServiceProb γ (m + 1 + k)) =
      fun k : ℕ ↦ ((1 - γ) ^ m * γ) * (1 - γ) ^ k := by
    ext k
    have hadd : m + 1 + k = (m + k) + 1 := by omega
    rw [hadd, geoServiceProb_succ, pow_add]
    ring
  rw [hfun, hmul.tsum_eq, mul_assoc, mul_inv_cancel₀ (ne_of_gt hγ0), mul_one]

theorem hasSum_serviceTail_geoServiceProb {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    HasSum (fun m : ℕ ↦ serviceTail (geoServiceProb γ) m) γ⁻¹ := by
  have hfun : (fun m : ℕ ↦ serviceTail (geoServiceProb γ) m) = fun m : ℕ ↦ (1 - γ) ^ m :=
    funext (serviceTail_geoServiceProb hγ0 hγ1)
  rw [hfun]
  simpa only [sub_sub_cancel] using hasSum_geometric_of_lt_one (sub_nonneg.mpr hγ1)
    (sub_lt_self 1 hγ0)

theorem summable_serviceTail_geoServiceProb {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    Summable (fun m : ℕ ↦ serviceTail (geoServiceProb γ) m) :=
  (hasSum_serviceTail_geoServiceProb hγ0 hγ1).summable

theorem tsum_serviceTail_geoServiceProb {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑' m : ℕ, serviceTail (geoServiceProb γ) m) = γ⁻¹ :=
  (hasSum_serviceTail_geoServiceProb hγ0 hγ1).tsum_eq

theorem condServiceContProb_geoServiceProb {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {m : ℕ}
    (hm : 1 ≤ m) :
    condServiceContProb (geoServiceProb γ) m = 1 - γ := by
  rw [condServiceContProb_def, serviceTail_geoServiceProb hγ0 (le_of_lt hγ1) m,
    serviceTail_geoServiceProb hγ0 (le_of_lt hγ1) (m - 1)]
  have hm1 : (1 - γ) ^ m = (1 - γ) ^ (m - 1) * (1 - γ) := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have hne : (1 - γ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt hγ1))
  rw [hm1, mul_div_cancel_left₀ _ hne]

theorem condServiceCompProb_geoServiceProb {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {m : ℕ}
    (hm : 1 ≤ m) :
    condServiceCompProb (geoServiceProb γ) m = γ := by
  rw [condServiceCompProb_def, geoServiceProb_of_one_le γ hm,
    serviceTail_geoServiceProb hγ0 (le_of_lt hγ1) (m - 1)]
  have hne : (1 - γ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt hγ1))
  rw [mul_div_cancel_left₀ _ hne]

/-- Normalization denominator of the $\mathrm{Ber/Geo/1/1}$ stationary distribution:
$1 + p (1 - \gamma) \sum_{m = 0}^{\infty} (1 - \gamma)^m = \frac{p + \gamma - p \gamma}{\gamma}$.
-/
theorem berG11NormDenom_geoServiceProb (p : ℝ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    berG11NormDenom p (geoServiceProb γ) = (p + γ - p * γ) / γ := by
  rw [berG11NormDenom_def, geoServiceProb_one, tsum_serviceTail_geoServiceProb hγ0 hγ1]
  have hγne : γ ≠ 0 := ne_of_gt hγ0
  field_simp
  ring

private theorem sum_range_sub_mul_pow (a b : ℝ) :
    ∀ n : ℕ, (a - b) * ∑ j ∈ Finset.range n, a ^ j * b ^ (n - 1 - j) =
      if 1 ≤ n then a ^ n - b ^ n else 0
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have ih := sum_range_sub_mul_pow a b (n + 1)
    simp only [Nat.le_add_left, ↓reduceIte] at ih
    simp only [Nat.le_add_left, ↓reduceIte]
    have hdrop : n + 2 - 1 = n + 1 := rfl
    have hsub1 : n + 1 - 1 = n := rfl
    rw [hsub1] at ih
    rw [hdrop, Finset.sum_range_succ]
    have hsplit : (∑ j ∈ Finset.range (n + 1), a ^ j * b ^ (n + 1 - j)) =
        b * ∑ j ∈ Finset.range (n + 1), a ^ j * b ^ (n - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hexp : n + 1 - j = (n - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have htop : n + 1 - (n + 1) = 0 := Nat.sub_self _
    rw [hsplit, htop, pow_zero, mul_one, mul_add, ← mul_assoc,
      mul_comm (a - b) b, mul_assoc, ih]
    ring

/-- Explicit closed form for the auxiliary sequence $F(p, n)$ under geometric service with
parameter $\gamma \in (0, 1]$ and $p \ne \gamma$:
$F(p, n) = \frac{(1 - p)^n - (1 - \gamma)^n}{\gamma - p}$ for all $n \ge 1$. -/
theorem berG11AuxF_geoServiceProb {p γ : ℝ} (hγ0 : 0 < γ) (hne : p ≠ γ) {n : ℕ} (hn : 1 ≤ n) :
    berG11AuxF p (geoServiceProb γ) n = ((1 - p) ^ n - (1 - γ) ^ n) / (γ - p) := by
  have hγne : γ ≠ 0 := ne_of_gt hγ0
  have hdiff : γ - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rw [berG11AuxF_of_one_le p (geoServiceProb γ) hn, geoServiceProb_one]
  have hsum : ((1 - γ) / γ) *
        ∑ j ∈ Finset.range (n - 1), (1 - p) ^ j * geoServiceProb γ (n - 1 - j) =
      ∑ j ∈ Finset.range (n - 1), (1 - p) ^ j * (1 - γ) ^ (n - 1 - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    have hjn : j < n - 1 := Finset.mem_range.mp hj
    have h1 : 1 ≤ n - 1 - j := by omega
    rw [geoServiceProb_of_one_le γ h1]
    have hexp : n - 1 - j = (n - 1 - j - 1) + 1 := by omega
    conv_rhs => rw [hexp, pow_succ]
    field_simp
  rw [hsum]
  have hcomb : (1 - p) ^ (n - 1) +
        ∑ j ∈ Finset.range (n - 1), (1 - p) ^ j * (1 - γ) ^ (n - 1 - j) =
      ∑ j ∈ Finset.range n, (1 - p) ^ j * (1 - γ) ^ (n - 1 - j) := by
    have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    conv_rhs => rw [← hn1, Finset.sum_range_succ, hn1]
    rw [Nat.sub_self, pow_zero, mul_one, add_comm]
  rw [hcomb]
  have hgeom := sum_range_sub_mul_pow (1 - p) (1 - γ) n
  simp only [hn, ↓reduceIte] at hgeom
  have hsub : (1 - p) - (1 - γ) = γ - p := by ring
  rw [hsub] at hgeom
  exact (eq_div_iff hdiff).mpr (by rw [mul_comm]; exact hgeom)

/-! ## Section III-B: Closed-Form Stationary Distribution (Theorem 3) -/

private theorem denom_pos_of_lt {p γ : ℝ} (hp0 : 0 ≤ p) (hpg : p < γ) (hγ1 : γ ≤ 1) :
    0 < p + γ - p * γ := by
  have h1 : 0 ≤ p * (1 - γ) := mul_nonneg hp0 (sub_nonneg.mpr hγ1)
  have hγ0 : 0 < γ := lt_of_le_of_lt hp0 hpg
  linarith

/-- Explicit closed-form stationary age-state probability $\pi_{(n, m)}$ for the
$\mathrm{Ber/Geo/1/1}$ queue:
$\pi_{(n, 0)} = \frac{p \gamma^2 ((1 - p)^n - (1 - \gamma)^n)}{(p + \gamma - p \gamma)
(\gamma - p)}$ for $n \ge 1$,
$\pi_{(n, m)} = \frac{(p \gamma)^2 ((1 - p)^{n - m} (1 - \gamma)^m - (1 - \gamma)^n)}
{(p + \gamma - p \gamma)(\gamma - p)}$ for $n > m \ge 1$,
and $0$ otherwise. -/
noncomputable def berGeo11Stationary (p γ : ℝ) (n m : ℕ) : ℝ :=
  if m < n then
    if m = 0 then
      (p * γ ^ 2 * ((1 - p) ^ n - (1 - γ) ^ n)) / ((p + γ - p * γ) * (γ - p))
    else
      ((p * γ) ^ 2 * ((1 - p) ^ (n - m) * (1 - γ) ^ m - (1 - γ) ^ n)) /
        ((p + γ - p * γ) * (γ - p))
  else 0

theorem berGeo11Stationary_def (p γ : ℝ) (n m : ℕ) :
    berGeo11Stationary p γ n m =
      if m < n then
        if m = 0 then
          (p * γ ^ 2 * ((1 - p) ^ n - (1 - γ) ^ n)) / ((p + γ - p * γ) * (γ - p))
        else
          ((p * γ) ^ 2 * ((1 - p) ^ (n - m) * (1 - γ) ^ m - (1 - γ) ^ n)) /
            ((p + γ - p * γ) * (γ - p))
      else 0 := by rfl

@[simp, grind =]
theorem berGeo11Stationary_zero_of_one_le (p γ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    berGeo11Stationary p γ n 0 =
      (p * γ ^ 2 * ((1 - p) ^ n - (1 - γ) ^ n)) / ((p + γ - p * γ) * (γ - p)) := by
  have hn0 : 0 < n := hn
  simp [berGeo11Stationary, hn0]

@[simp, grind =]
theorem berGeo11Stationary_of_pos_of_lt (p γ : ℝ) {n m : ℕ} (hm : 0 < m) (hmn : m < n) :
    berGeo11Stationary p γ n m =
      ((p * γ) ^ 2 * ((1 - p) ^ (n - m) * (1 - γ) ^ m - (1 - γ) ^ n)) /
        ((p + γ - p * γ) * (γ - p)) := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  simp [berGeo11Stationary, hmn, hm0]

@[simp, grind =]
theorem berGeo11Stationary_eq_zero_of_le (p γ : ℝ) {n m : ℕ} (hnm : n ≤ m) :
    berGeo11Stationary p γ n m = 0 := by
  have hnot : ¬m < n := Nat.not_lt.mpr hnm
  simp [berGeo11Stationary, hnot]

/-- Specialization of the general $\mathrm{Ber/G/1/1}$ stationary formula to geometric service
times yields `berGeo11Stationary p γ n m` for all $0 < p < \gamma \le 1$. -/
theorem berG11Stationary_geoServiceProb_eq {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1)
    (n m : ℕ) :
    berG11Stationary p (geoServiceProb γ) n m = berGeo11Stationary p γ n m := by
  have hγ0 : 0 < γ := lt_trans hp0 hpg
  have hne : p ≠ γ := ne_of_lt hpg
  have hdiff : γ - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpg)
  have hden : p + γ - p * γ ≠ 0 := ne_of_gt (denom_pos_of_lt (le_of_lt hp0) hpg hγ1)
  have hγne : γ ≠ 0 := ne_of_gt hγ0
  rcases le_or_gt n m with hnm | hmn
  · rw [berG11Stationary_eq_zero_of_le p (geoServiceProb γ) hnm,
      berGeo11Stationary_eq_zero_of_le p γ hnm]
  · rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · have hn1 : 1 ≤ n := hmn
      rw [berG11Stationary_zero_of_one_le p (geoServiceProb γ) hn1,
        berGeo11Stationary_zero_of_one_le p γ hn1, geoServiceProb_one,
        berG11AuxF_geoServiceProb hγ0 hne hn1, berG11NormDenom_geoServiceProb p hγ0 hγ1]
      field_simp
    · have hnm1 : 1 ≤ n - m := by omega
      have hpow : (1 - γ) ^ n = (1 - γ) ^ (n - m) * (1 - γ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hmn)]
      have hm1 : (1 - γ) * (1 - γ) ^ (m - 1) = (1 - γ) ^ m := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      rw [berG11Stationary_of_pos_of_lt p (geoServiceProb γ) hm hmn,
        berGeo11Stationary_of_pos_of_lt p γ hm hmn, geoServiceProb_one,
        berG11AuxF_geoServiceProb hγ0 hne hnm1,
        serviceTail_geoServiceProb hγ0 hγ1 (m - 1),
        berG11NormDenom_geoServiceProb p hγ0 hγ1]
      have hnum : p ^ 2 * γ * (1 - γ) * (((1 - p) ^ (n - m) - (1 - γ) ^ (n - m)) / (γ - p)) *
            (1 - γ) ^ (m - 1) =
          p ^ 2 * γ * (((1 - p) ^ (n - m) - (1 - γ) ^ (n - m)) *
            ((1 - γ) * (1 - γ) ^ (m - 1))) / (γ - p) := by ring
      rw [hnum, hm1, sub_mul, ← hpow]
      field_simp

theorem berGeo11Stationary_nonneg {p γ : ℝ} (hp0 : 0 ≤ p) (hpg : p < γ) (hγ1 : γ ≤ 1)
    (n m : ℕ) :
    0 ≤ berGeo11Stationary p γ n m := by
  have hden : 0 < (p + γ - p * γ) * (γ - p) :=
    mul_pos (denom_pos_of_lt hp0 hpg hγ1) (sub_pos.mpr hpg)
  have hγ0 : 0 ≤ γ := le_trans hp0 (le_of_lt hpg)
  have hb0 : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have hba : 1 - γ ≤ 1 - p := by linarith
  rcases le_or_gt n m with hnm | hmn
  · rw [berGeo11Stationary_eq_zero_of_le p γ hnm]
  · rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · rw [berGeo11Stationary_zero_of_one_le p γ hmn]
      refine div_nonneg (mul_nonneg (mul_nonneg hp0 (sq_nonneg γ)) ?_) (le_of_lt hden)
      exact sub_nonneg.mpr (pow_le_pow_left₀ hb0 hba n)
    · rw [berGeo11Stationary_of_pos_of_lt p γ hm hmn]
      have hpow : (1 - γ) ^ n = (1 - γ) ^ (n - m) * (1 - γ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hmn)]
      rw [hpow, ← sub_mul]
      refine div_nonneg (mul_nonneg (sq_nonneg (p * γ)) ?_) (le_of_lt hden)
      exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb0 hba (n - m))) (pow_nonneg hb0 m)

theorem berGeo11Stationary_zero_pos {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < berGeo11Stationary p γ n 0 := by
  have hγ0 : 0 < γ := lt_trans hp0 hpg
  have hden : 0 < (p + γ - p * γ) * (γ - p) :=
    mul_pos (denom_pos_of_lt (le_of_lt hp0) hpg hγ1) (sub_pos.mpr hpg)
  have hb0 : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have hba : 1 - γ < 1 - p := by linarith
  rw [berGeo11Stationary_zero_of_one_le p γ hn]
  refine div_pos (mul_pos (mul_pos hp0 (sq_pos_of_pos hγ0)) ?_) hden
  exact sub_pos.mpr (pow_lt_pow_left₀ hba hb0 (Nat.one_le_iff_ne_zero.mp hn))

theorem berGeo11Stationary_pos {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ < 1)
    {n m : ℕ} (hmn : m < n) :
    0 < berGeo11Stationary p γ n m := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · exact berGeo11Stationary_zero_pos hp0 hpg (le_of_lt hγ1) hmn
  · have hγ0 : 0 < γ := lt_trans hp0 hpg
    have hden : 0 < (p + γ - p * γ) * (γ - p) :=
      mul_pos (denom_pos_of_lt (le_of_lt hp0) hpg (le_of_lt hγ1)) (sub_pos.mpr hpg)
    have hb0 : 0 < 1 - γ := sub_pos.mpr hγ1
    have hba : 1 - γ < 1 - p := by linarith
    rw [berGeo11Stationary_of_pos_of_lt p γ hm hmn]
    have hpow : (1 - γ) ^ n = (1 - γ) ^ (n - m) * (1 - γ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hmn)]
    rw [hpow, ← sub_mul]
    have hnm : n - m ≠ 0 := by omega
    refine div_pos (mul_pos (sq_pos_of_pos (mul_pos hp0 hγ0)) ?_) hden
    exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ hba (le_of_lt hb0) hnm)) (pow_pos hb0 m)

private theorem hasSum_pow_succ_sub_pow_succ {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ)
    (hγ1 : γ ≤ 1) :
    HasSum (fun k : ℕ ↦ (1 - p) ^ (k + 1) - (1 - γ) ^ (k + 1)) ((γ - p) / (p * γ)) := by
  have hγ0 : 0 < γ := lt_trans hp0 hpg
  have hp1 : p < 1 := lt_of_lt_of_le hpg hγ1
  have hp_geom : HasSum (fun k : ℕ ↦ (1 - p) * (1 - p) ^ k) ((1 - p) * p⁻¹) := by
    simpa only [sub_sub_cancel] using
      (hasSum_geometric_of_lt_one (sub_nonneg.mpr (le_of_lt hp1)) (sub_lt_self 1 hp0)).mul_left
        (1 - p)
  have hγ_geom : HasSum (fun k : ℕ ↦ (1 - γ) * (1 - γ) ^ k) ((1 - γ) * γ⁻¹) := by
    simpa only [sub_sub_cancel] using
      (hasSum_geometric_of_lt_one (sub_nonneg.mpr hγ1) (sub_lt_self 1 hγ0)).mul_left (1 - γ)
  have hsub_fun : (fun k : ℕ ↦ (1 - p) ^ (k + 1) - (1 - γ) ^ (k + 1)) =
      fun k : ℕ ↦ (1 - p) * (1 - p) ^ k - (1 - γ) * (1 - γ) ^ k :=
    funext (fun k ↦ by rw [pow_succ', pow_succ'])
  rw [hsub_fun]
  have hsub := hp_geom.sub hγ_geom
  have hval : (1 - p) * p⁻¹ - (1 - γ) * γ⁻¹ = (γ - p) / (p * γ) := by
    have hpne : p ≠ 0 := ne_of_gt hp0
    have hγne : γ ≠ 0 := ne_of_gt hγ0
    field_simp
    ring
  rwa [hval] at hsub

theorem hasSum_berGeo11Stationary_idle {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) :
    HasSum (fun k : ℕ ↦ berGeo11Stationary p γ (k + 1) 0) (γ / (p + γ - p * γ)) := by
  have hγ0 : 0 < γ := lt_trans hp0 hpg
  have hdiff : γ - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpg)
  have hden : p + γ - p * γ ≠ 0 := ne_of_gt (denom_pos_of_lt (le_of_lt hp0) hpg hγ1)
  have hpne : p ≠ 0 := ne_of_gt hp0
  have hγne : γ ≠ 0 := ne_of_gt hγ0
  let c : ℝ := p * γ ^ 2 / ((p + γ - p * γ) * (γ - p))
  have hfun : (fun k : ℕ ↦ berGeo11Stationary p γ (k + 1) 0) =
      fun k : ℕ ↦ c * ((1 - p) ^ (k + 1) - (1 - γ) ^ (k + 1)) := by
    ext k
    rw [berGeo11Stationary_zero_of_one_le p γ (Nat.le_add_left 1 k)]
    dsimp [c]; ring
  rw [hfun]
  have hmul := (hasSum_pow_succ_sub_pow_succ hp0 hpg hγ1).mul_left c
  have hval : c * ((γ - p) / (p * γ)) = γ / (p + γ - p * γ) := by
    dsimp [c]; field_simp
  rwa [hval] at hmul

theorem hasSum_berGeo11Stationary_busy {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ berGeo11Stationary p γ (m + 1 + k) m)
      ((p * γ / (p + γ - p * γ)) * (1 - γ) ^ m) := by
  have hγ0 : 0 < γ := lt_trans hp0 hpg
  have hdiff : γ - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpg)
  have hden : p + γ - p * γ ≠ 0 := ne_of_gt (denom_pos_of_lt (le_of_lt hp0) hpg hγ1)
  have hpne : p ≠ 0 := ne_of_gt hp0
  have hγne : γ ≠ 0 := ne_of_gt hγ0
  let c : ℝ := (p * γ) ^ 2 * (1 - γ) ^ m / ((p + γ - p * γ) * (γ - p))
  have hfun : (fun k : ℕ ↦ berGeo11Stationary p γ (m + 1 + k) m) =
      fun k : ℕ ↦ c * ((1 - p) ^ (k + 1) - (1 - γ) ^ (k + 1)) := by
    ext k
    have hm0 : 0 < m := hm
    have hmn : m < m + 1 + k := by omega
    rw [berGeo11Stationary_of_pos_of_lt p γ hm0 hmn]
    have hsub : m + 1 + k - m = k + 1 := by omega
    have hpow : (1 - γ) ^ (m + 1 + k) = (1 - γ) ^ m * (1 - γ) ^ (k + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hsub, hpow]
    dsimp [c]; ring
  rw [hfun]
  have hmul := (hasSum_pow_succ_sub_pow_succ hp0 hpg hγ1).mul_left c
  have hval : c * ((γ - p) / (p * γ)) = (p * γ / (p + γ - p * γ)) * (1 - γ) ^ m := by
    dsimp [c]; field_simp
  rwa [hval] at hmul

/-- Total stationary mass of `berGeo11Stationary p γ` over $\mathbb{N}^2$ equals $1$ for all
$0 < p < \gamma \le 1$. -/
theorem berGeo11Stationary_hasSum_one {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) :
    HasSum (fun s : ℕ × ℕ ↦ berGeo11Stationary p γ s.1 s.2) 1 := by
  have hγ0 : 0 < γ := lt_trans hp0 hpg
  have hden : p + γ - p * γ ≠ 0 := ne_of_gt (denom_pos_of_lt (le_of_lt hp0) hpg hγ1)
  have hγne : γ ≠ 0 := ne_of_gt hγ0
  let φ : ℕ × ℕ → ℕ × ℕ := fun mk ↦ (mk.1 + 1 + mk.2, mk.1)
  have hφinj : Function.Injective φ := by
    intro ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ h
    have hm : m₁ = m₂ := congrArg Prod.snd h
    subst hm
    have hk : m₁ + 1 + k₁ = m₁ + 1 + k₂ := congrArg Prod.fst h
    exact Prod.ext rfl (by omega)
  rw [← hφinj.hasSum_iff]
  · let g : ℕ × ℕ → ℝ := fun mk ↦ berGeo11Stationary p γ (mk.1 + 1 + mk.2) mk.1
    let col : ℕ → ℝ := fun m ↦
      if m = 0 then γ / (p + γ - p * γ) else (p * γ / (p + γ - p * γ)) * (1 - γ) ^ m
    have hcol : ∀ m : ℕ, HasSum (fun k : ℕ ↦ g (m, k)) (col m) := by
      intro m
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
      · have hcomm : (fun k : ℕ ↦ g (0, k)) = fun k : ℕ ↦ berGeo11Stationary p γ (k + 1) 0 := by
          ext k; dsimp [g]; congr 1; omega
        rw [hcomm]
        simpa [col] using hasSum_berGeo11Stationary_idle hp0 hpg hγ1
      · have hm0 : m ≠ 0 := Nat.ne_of_gt hm
        simpa [g, col, hm0] using hasSum_berGeo11Stationary_busy hp0 hpg hγ1 hm
    have hcol_sum : HasSum col 1 := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one]
      have h0 : col 0 = γ / (p + γ - p * γ) := by simp [col]
      rw [h0]
      have hshift : (fun m : ℕ ↦ col (m + 1)) =
          fun m : ℕ ↦ (p * γ / (p + γ - p * γ) * (1 - γ)) * (1 - γ) ^ m := by
        ext m; simp [col, pow_succ']; ring
      rw [hshift]
      have hgeom : HasSum (fun m : ℕ ↦ (1 - γ) ^ m) γ⁻¹ := by
        simpa only [sub_sub_cancel] using hasSum_geometric_of_lt_one (sub_nonneg.mpr hγ1)
          (sub_lt_self 1 hγ0)
      have hmul := hgeom.mul_left (p * γ / (p + γ - p * γ) * (1 - γ))
      have hval : p * γ / (p + γ - p * γ) * (1 - γ) * γ⁻¹ = 1 - γ / (p + γ - p * γ) := by
        field_simp; ring
      rwa [hval] at hmul
    have hg_nonneg : ∀ mk : ℕ × ℕ, 0 ≤ g mk :=
      fun mk ↦ berGeo11Stationary_nonneg (le_of_lt hp0) hpg hγ1 (mk.1 + 1 + mk.2) mk.1
    have hsumm : Summable g := by
      refine (summable_prod_of_nonneg hg_nonneg).2 ⟨fun m ↦ (hcol m).summable, ?_⟩
      have htsum_eq : (fun m : ℕ ↦ ∑' k : ℕ, g (m, k)) = col := funext (fun m ↦ (hcol m).tsum_eq)
      rw [htsum_eq]
      exact hcol_sum.summable
    have hfib := hsumm.hasSum.prod_fiberwise hcol
    have heq : ∑' mk : ℕ × ℕ, g mk = 1 := hfib.unique hcol_sum
    have hcomp : ((fun s : ℕ × ℕ ↦ berGeo11Stationary p γ s.1 s.2) ∘ φ) = g := rfl
    rw [hcomp, ← heq]
    exact hsumm.hasSum
  · intro ⟨n, m⟩ hmem
    have hnm : n ≤ m := by
      by_contra hlt
      have hmn : m < n := Nat.lt_of_not_le hlt
      exact hmem ⟨(m, n - m - 1), Prod.ext (by dsimp [φ]; omega) rfl⟩
    exact berGeo11Stationary_eq_zero_of_le p γ hnm

theorem tsum_berGeo11Stationary_eq_one {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) :
    (∑' s : ℕ × ℕ, berGeo11Stationary p γ s.1 s.2) = 1 :=
  (berGeo11Stationary_hasSum_one hp0 hpg hγ1).tsum_eq

/-- Direct balance-equation verification: `berGeo11Stationary p γ` satisfies
`IsStationaryDistribution p (geoServiceProb γ)` for all $0 < p < \gamma \le 1$. -/
theorem berGeo11Stationary_isStationaryDistribution {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ)
    (hγ1 : γ ≤ 1) :
    IsStationaryDistribution p (geoServiceProb γ) (berGeo11Stationary p γ) := by
  have hγ0 : 0 < γ := lt_trans hp0 hpg
  have hden : p + γ - p * γ ≠ 0 := ne_of_gt (denom_pos_of_lt (le_of_lt hp0) hpg hγ1)
  have hdiff : γ - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpg)
  have hsum_idle : Summable (fun k : ℕ ↦ berGeo11Stationary p γ (k + 1) 0) :=
    (hasSum_berGeo11Stationary_idle hp0 hpg hγ1).summable
  have hsum_comp : ∀ n : ℕ, 2 ≤ n → Summable (fun k : ℕ ↦ berGeo11Stationary p γ (n + k) (n - 1)) :=
    fun n hn ↦ by
      have hm : 1 ≤ n - 1 := by omega
      have hfun : (fun k : ℕ ↦ berGeo11Stationary p γ (n + k) (n - 1)) =
          fun k : ℕ ↦ berGeo11Stationary p γ (n - 1 + 1 + k) (n - 1) := by
        ext k; congr 1; omega
      rw [hfun]
      exact (hasSum_berGeo11Stationary_busy hp0 hpg hγ1 hm).summable
  rw [isStationaryDistribution_iff_balance_equations p (geoServiceProb γ)
    (berGeo11Stationary p γ) hsum_idle hsum_comp]
  refine ⟨fun n m hnm ↦ berGeo11Stationary_eq_zero_of_le p γ hnm, ?_, ?_, ?_, ?_⟩
  · intro n m hm hmn
    have hm1 : 1 ≤ m - 1 := by omega
    have hmn1 : m - 1 < n - 1 := by omega
    have hm0 : 0 < m := by omega
    have hm1pos : 0 < m - 1 := hm1
    have hsub : n - 1 - (m - 1) = n - m := by omega
    rcases eq_or_lt_of_le hγ1 with rfl | hγlt
    · rw [berGeo11Stationary_of_pos_of_lt p 1 hm0 hmn,
        berGeo11Stationary_of_pos_of_lt p 1 hm1pos hmn1]
      have hmne : m ≠ 0 := by omega
      have hm1ne : m - 1 ≠ 0 := by omega
      have hnne : n ≠ 0 := by omega
      have hn1ne : n - 1 ≠ 0 := by omega
      simp [hmne, hm1ne, hnne, hn1ne]
    · rw [berGeo11Stationary_of_pos_of_lt p γ hm0 hmn,
        berGeo11Stationary_of_pos_of_lt p γ hm1pos hmn1,
        condServiceContProb_geoServiceProb hγ0 hγlt hm1, hsub]
      have hpow_m : (1 - γ) ^ m = (1 - γ) ^ (m - 1) * (1 - γ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hpow_n : (1 - γ) ^ n = (1 - γ) ^ (n - 1) * (1 - γ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hpow_m, hpow_n]
      ring
  · intro n hn
    have hn1 : 1 ≤ n - 1 := by omega
    have h1n : 1 < n := hn
    rw [berGeo11Stationary_of_pos_of_lt p γ Nat.zero_lt_one h1n,
      berGeo11Stationary_zero_of_one_le p γ hn1,
      serviceTail_geoServiceProb hγ0 hγ1 1]
    have hpow_n : (1 - γ) ^ n = (1 - γ) ^ (n - 1) * (1 - γ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow_n]
    simp only [pow_one]
    ring
  · intro n hn
    have hn1 : 1 ≤ n - 1 := by omega
    have hn0 : 1 ≤ n := by omega
    rcases eq_or_lt_of_le hγ1 with rfl | hγlt
    · have hzero : ∀ k : ℕ, berGeo11Stationary p 1 (n + k) (n - 1) = 0 := fun k ↦ by
        have hm1 : 0 < n - 1 := hn1
        have hmk : n - 1 < n + k := by omega
        rw [berGeo11Stationary_of_pos_of_lt p 1 hm1 hmk]
        have hmne : n - 1 ≠ 0 := by omega
        have hnkne : n + k ≠ 0 := by omega
        have hz1 : (1 - (1 : ℝ)) ^ (n - 1) = 0 := by rw [sub_self, zero_pow hmne]
        have hz2 : (1 - (1 : ℝ)) ^ (n + k) = 0 := by rw [sub_self, zero_pow hnkne]
        rw [hz1, hz2]
        ring
      simp only [hzero, tsum_zero, zero_mul, add_zero]
      rw [berGeo11Stationary_zero_of_one_le p 1 hn0,
        berGeo11Stationary_zero_of_one_le p 1 hn1]
      have hnne : n ≠ 0 := by omega
      have hn1ne : n - 1 ≠ 0 := by omega
      have hz1 : (1 - (1 : ℝ)) ^ n = 0 := by rw [sub_self, zero_pow hnne]
      have hz2 : (1 - (1 : ℝ)) ^ (n - 1) = 0 := by rw [sub_self, zero_pow hn1ne]
      have hpow_p : (1 - p) ^ n = (1 - p) ^ (n - 1) * (1 - p) := by
        rw [← pow_succ, Nat.sub_add_cancel hn0]
      rw [hz1, hz2, hpow_p]
      ring
    · have hfun : (fun k : ℕ ↦ berGeo11Stationary p γ (n + k) (n - 1)) =
          fun k : ℕ ↦ berGeo11Stationary p γ (n - 1 + 1 + k) (n - 1) := by
        ext k; congr 1; omega
      rw [hfun, (hasSum_berGeo11Stationary_busy hp0 hpg hγ1 hn1).tsum_eq,
        condServiceCompProb_geoServiceProb hγ0 hγlt hn1,
        berGeo11Stationary_zero_of_one_le p γ hn0,
        berGeo11Stationary_zero_of_one_le p γ hn1]
      have hpow_p : (1 - p) ^ n = (1 - p) ^ (n - 1) * (1 - p) := by
        rw [← pow_succ, Nat.sub_add_cancel hn0]
      have hpow_g : (1 - γ) ^ n = (1 - γ) ^ (n - 1) * (1 - γ) := by
        rw [← pow_succ, Nat.sub_add_cancel hn0]
      rw [hpow_p, hpow_g]
      field_simp
      ring
  · rw [berGeo11Stationary_zero_of_one_le p γ le_rfl,
      (hasSum_berGeo11Stationary_idle hp0 hpg hγ1).tsum_eq, geoServiceProb_one]
    field_simp
    ring

/-- The closed-form `berG11Stationary p (geoServiceProb γ)` satisfies
`IsStationaryDistribution p (geoServiceProb γ)` for all $0 < p < \gamma \le 1$. -/
theorem berG11Stationary_isStationaryDistribution_geoServiceProb {p γ : ℝ} (hp0 : 0 < p)
    (hpg : p < γ) (hγ1 : γ ≤ 1) :
    IsStationaryDistribution p (geoServiceProb γ) (berG11Stationary p (geoServiceProb γ)) := by
  have hfun : berG11Stationary p (geoServiceProb γ) = berGeo11Stationary p γ := by
    ext n m; exact berG11Stationary_geoServiceProb_eq hp0 hpg hγ1 n m
  rw [hfun]
  exact berGeo11Stationary_isStationaryDistribution hp0 hpg hγ1

/-! ## Section III-B: Stationary AoI PMF, CDF, and Marginal Packet-Age Law (Corollary 2) -/

/-- Explicit closed-form stationary Age of Information probability mass function $\Pr\{\Delta = n\}$
for the $\mathrm{Ber/Geo/1/1}$ queue:
$\frac{p (1 - p) \gamma^3 ((1 - p)^n - (1 - \gamma)^n)}{(p + \gamma - p \gamma)(\gamma - p)^2}
- \frac{(p \gamma)^2 n (1 - \gamma)^n}{(p + \gamma - p \gamma)(\gamma - p)}$ for $n \ge 1$ and $0$
for $n = 0$. -/
noncomputable def berGeo11AoIPMF (p γ : ℝ) (n : ℕ) : ℝ :=
  if 1 ≤ n then
    (p * (1 - p) * γ ^ 3 * ((1 - p) ^ n - (1 - γ) ^ n)) /
      ((p + γ - p * γ) * (γ - p) ^ 2) -
      ((p * γ) ^ 2 * (n : ℝ) * (1 - γ) ^ n) / ((p + γ - p * γ) * (γ - p))
  else 0

theorem berGeo11AoIPMF_def (p γ : ℝ) (n : ℕ) :
    berGeo11AoIPMF p γ n =
      if 1 ≤ n then
        (p * (1 - p) * γ ^ 3 * ((1 - p) ^ n - (1 - γ) ^ n)) /
          ((p + γ - p * γ) * (γ - p) ^ 2) -
          ((p * γ) ^ 2 * (n : ℝ) * (1 - γ) ^ n) / ((p + γ - p * γ) * (γ - p))
      else 0 := by rfl

@[simp, grind =]
theorem berGeo11AoIPMF_zero (p γ : ℝ) : berGeo11AoIPMF p γ 0 = 0 := by simp [berGeo11AoIPMF]

@[simp, grind =]
theorem berGeo11AoIPMF_of_one_le (p γ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    berGeo11AoIPMF p γ n =
      (p * (1 - p) * γ ^ 3 * ((1 - p) ^ n - (1 - γ) ^ n)) /
        ((p + γ - p * γ) * (γ - p) ^ 2) -
        ((p * γ) ^ 2 * (n : ℝ) * (1 - γ) ^ n) / ((p + γ - p * γ) * (γ - p)) := by
  simp [berGeo11AoIPMF, hn]

/-- Explicit closed-form stationary Age of Information cumulative distribution function
$\Pr\{\Delta \le k\}$ for the $\mathrm{Ber/Geo/1/1}$ queue ($k \ge 1$, and $0$ for $k = 0$). -/
noncomputable def berGeo11AoICDF (p γ : ℝ) (k : ℕ) : ℝ :=
  if 1 ≤ k then
    1 - ((1 - p) * γ ^ 2 * ((1 - p) ^ (k + 1) * γ - p * (1 - γ) ^ (k + 1))) /
      ((p + γ - p * γ) * (γ - p) ^ 2) +
      (p ^ 2 * (1 + (k : ℝ) * γ) * (1 - γ) ^ (k + 1)) / ((p + γ - p * γ) * (γ - p))
  else 0

theorem berGeo11AoICDF_def (p γ : ℝ) (k : ℕ) :
    berGeo11AoICDF p γ k =
      if 1 ≤ k then
        1 - ((1 - p) * γ ^ 2 * ((1 - p) ^ (k + 1) * γ - p * (1 - γ) ^ (k + 1))) /
          ((p + γ - p * γ) * (γ - p) ^ 2) +
          (p ^ 2 * (1 + (k : ℝ) * γ) * (1 - γ) ^ (k + 1)) / ((p + γ - p * γ) * (γ - p))
      else 0 := by rfl

@[simp, grind =]
theorem berGeo11AoICDF_zero (p γ : ℝ) : berGeo11AoICDF p γ 0 = 0 := by simp [berGeo11AoICDF]

@[simp, grind =]
theorem berGeo11AoICDF_of_one_le (p γ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    berGeo11AoICDF p γ k =
      1 - ((1 - p) * γ ^ 2 * ((1 - p) ^ (k + 1) * γ - p * (1 - γ) ^ (k + 1))) /
        ((p + γ - p * γ) * (γ - p) ^ 2) +
        (p ^ 2 * (1 + (k : ℝ) * γ) * (1 - γ) ^ (k + 1)) / ((p + γ - p * γ) * (γ - p)) := by
  simp [berGeo11AoICDF, hk]

private theorem sum_ico_one_pow_mul_pow (a b : ℝ) :
    ∀ n : ℕ, 1 ≤ n →
      (a - b) * ∑ m ∈ Finset.Ico 1 n, a ^ (n - m) * b ^ m = a ^ n * b - a * b ^ n
  | 0, hn => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := sum_ico_one_pow_mul_pow a b (n + 1) (Nat.le_add_left 1 n)
    have hsplit : ∑ m ∈ Finset.Ico 1 (n + 2), a ^ (n + 2 - m) * b ^ m =
        a * (∑ m ∈ Finset.Ico 1 (n + 1), a ^ (n + 1 - m) * b ^ m) + a * b ^ (n + 1) := by
      rw [Finset.sum_Ico_succ_top (Nat.le_add_left 1 n), Finset.mul_sum]
      have htop : n + 2 - (n + 1) = 1 := by omega
      rw [htop, pow_one]
      congr 1
      refine Finset.sum_congr rfl (fun m hm ↦ ?_)
      have hmn : m ≤ n := by
        have := Finset.mem_Ico.mp hm
        omega
      have hexp : n + 2 - m = (n + 1 - m) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hsplit, mul_add, ← mul_assoc, mul_comm (a - b) a, mul_assoc, ih]
    ring

/-- Marginalizing `berGeo11Stationary p γ n m` over $0 \le m < n$ yields `berGeo11AoIPMF p γ n`. -/
theorem berGeo11AoIPMF_eq_sum_stationary {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ Finset.range n, berGeo11Stationary p γ n m) = berGeo11AoIPMF p γ n := by
  have hden : p + γ - p * γ ≠ 0 := ne_of_gt (denom_pos_of_lt (le_of_lt hp0) hpg hγ1)
  have hdiff : γ - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpg)
  rw [berGeo11AoIPMF_of_one_le p γ hn]
  have hsplit : ∑ m ∈ Finset.range n, berGeo11Stationary p γ n m =
      berGeo11Stationary p γ n 0 + ∑ m ∈ Finset.Ico 1 n, berGeo11Stationary p γ n m := by
    have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
  rw [hsplit, berGeo11Stationary_zero_of_one_le p γ hn]
  have hico : ∑ m ∈ Finset.Ico 1 n, berGeo11Stationary p γ n m =
      ((p * γ) ^ 2 / ((p + γ - p * γ) * (γ - p))) *
        ((∑ m ∈ Finset.Ico 1 n, (1 - p) ^ (n - m) * (1 - γ) ^ m) -
          ((n - 1 : ℕ) : ℝ) * (1 - γ) ^ n) := by
    have hterm : ∑ m ∈ Finset.Ico 1 n, berGeo11Stationary p γ n m =
        ∑ m ∈ Finset.Ico 1 n, ((p * γ) ^ 2 / ((p + γ - p * γ) * (γ - p))) *
          ((1 - p) ^ (n - m) * (1 - γ) ^ m - (1 - γ) ^ n) := by
      refine Finset.sum_congr rfl (fun m hm ↦ ?_)
      have hm1 : 0 < m := (Finset.mem_Ico.mp hm).1
      have hmn : m < n := (Finset.mem_Ico.mp hm).2
      rw [berGeo11Stationary_of_pos_of_lt p γ hm1 hmn]
      ring
    rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul]
  rw [hico]
  have hgeom := sum_ico_one_pow_mul_pow (1 - p) (1 - γ) n hn
  have hsub : (1 - p) - (1 - γ) = γ - p := by ring
  rw [hsub] at hgeom
  have hsum_eq : ∑ m ∈ Finset.Ico 1 n, (1 - p) ^ (n - m) * (1 - γ) ^ m =
      ((1 - p) ^ n * (1 - γ) - (1 - p) * (1 - γ) ^ n) / (γ - p) :=
    (eq_div_iff hdiff).mpr (by rw [mul_comm]; exact hgeom)
  rw [hsum_eq, Nat.cast_sub hn, Nat.cast_one]
  field_simp
  ring

/-- Specialization of `berG11AoIPMF` to geometric service times yields `berGeo11AoIPMF p γ n`
for all $0 < p < \gamma \le 1$ and all $n \in \mathbb{N}$. -/
theorem berG11AoIPMF_geoServiceProb_eq {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1)
    (n : ℕ) :
    berG11AoIPMF p (geoServiceProb γ) n = berGeo11AoIPMF p γ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [berG11AoIPMF_def]
    have hcongr : ∑ m ∈ Finset.range n, berG11Stationary p (geoServiceProb γ) n m =
        ∑ m ∈ Finset.range n, berGeo11Stationary p γ n m :=
      Finset.sum_congr rfl (fun m _ ↦ berG11Stationary_geoServiceProb_eq hp0 hpg hγ1 n m)
    rw [hcongr, berGeo11AoIPMF_eq_sum_stationary hp0 hpg hγ1 hn]

private noncomputable def berGeo11AoICDFRaw (p γ : ℝ) (k : ℕ) : ℝ :=
  1 - ((1 - p) * γ ^ 2 * ((1 - p) ^ (k + 1) * γ - p * (1 - γ) ^ (k + 1))) /
    ((p + γ - p * γ) * (γ - p) ^ 2) +
    (p ^ 2 * (1 + (k : ℝ) * γ) * (1 - γ) ^ (k + 1)) / ((p + γ - p * γ) * (γ - p))

private theorem berGeo11AoICDFRaw_zero {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) :
    berGeo11AoICDFRaw p γ 0 = 0 := by
  have hden : p + γ - p * γ ≠ 0 := ne_of_gt (denom_pos_of_lt (le_of_lt hp0) hpg hγ1)
  have hdiff : γ - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpg)
  dsimp [berGeo11AoICDFRaw]
  field_simp
  ring

private theorem berGeo11AoICDFRaw_succ_sub {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1)
    (k : ℕ) :
    berGeo11AoICDFRaw p γ (k + 1) - berGeo11AoICDFRaw p γ k = berGeo11AoIPMF p γ (k + 1) := by
  have hden : p + γ - p * γ ≠ 0 := ne_of_gt (denom_pos_of_lt (le_of_lt hp0) hpg hγ1)
  have hdiff : γ - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpg)
  rw [berGeo11AoIPMF_of_one_le p γ (Nat.le_add_left 1 k)]
  dsimp [berGeo11AoICDFRaw]
  push_cast
  rw [pow_succ (1 - p) (k + 1), pow_succ (1 - γ) (k + 1)]
  field_simp
  ring

/-- Partial sums of `berGeo11AoIPMF p γ` over $1 \le n \le k$ equal `berGeo11AoICDF p γ k`. -/
theorem berGeo11AoICDF_eq_sum {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    (∑ n ∈ Finset.Icc 1 k, berGeo11AoIPMF p γ n) = berGeo11AoICDF p γ k := by
  have hraw : ∀ m : ℕ, (∑ n ∈ Finset.Icc 1 m, berGeo11AoIPMF p γ n) = berGeo11AoICDFRaw p γ m := by
    intro m
    induction m with
    | zero => simp [berGeo11AoICDFRaw_zero hp0 hpg hγ1]
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp), ih, ← berGeo11AoICDFRaw_succ_sub hp0 hpg hγ1 m]
      ring
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [hraw k, berGeo11AoICDF_of_one_le p γ hk]; rfl

/-- Specialization of `berG11AoICDF` to geometric service times yields `berGeo11AoICDF p γ k`
for all $0 < p < \gamma \le 1$ and all $k \in \mathbb{N}$. -/
theorem berG11AoICDF_geoServiceProb_eq {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1)
    (k : ℕ) :
    berG11AoICDF p (geoServiceProb γ) k = berGeo11AoICDF p γ k := by
  rw [berG11AoICDF_def]
  have hcongr : ∑ n ∈ Finset.Icc 1 k, berG11AoIPMF p (geoServiceProb γ) n =
      ∑ n ∈ Finset.Icc 1 k, berGeo11AoIPMF p γ n :=
    Finset.sum_congr rfl (fun n _ ↦ berG11AoIPMF_geoServiceProb_eq hp0 hpg hγ1 n)
  rw [hcongr, berGeo11AoICDF_eq_sum hp0 hpg hγ1 k]

theorem berGeo11AoIPMF_nonneg {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) (n : ℕ) :
    0 ≤ berGeo11AoIPMF p γ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← berGeo11AoIPMF_eq_sum_stationary hp0 hpg hγ1 hn]
    exact Finset.sum_nonneg (fun m _ ↦ berGeo11Stationary_nonneg (le_of_lt hp0) hpg hγ1 n m)

theorem berGeo11AoIPMF_pos {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) {n : ℕ}
    (hn : 1 ≤ n) :
    0 < berGeo11AoIPMF p γ n := by
  rw [← berGeo11AoIPMF_eq_sum_stationary hp0 hpg hγ1 hn]
  have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
  rw [← Finset.add_sum_erase (Finset.range n) (fun m ↦ berGeo11Stationary p γ n m) h0mem]
  have h0pos : 0 < berGeo11Stationary p γ n 0 := berGeo11Stationary_zero_pos hp0 hpg hγ1 hn
  have hrest : 0 ≤ ∑ m ∈ (Finset.range n).erase 0, berGeo11Stationary p γ n m :=
    Finset.sum_nonneg (fun m _ ↦ berGeo11Stationary_nonneg (le_of_lt hp0) hpg hγ1 n m)
  linarith

/-- The stationary AoI cumulative distribution function `berGeo11AoICDF p γ` converges to $1$ as
$k \to \infty$ for all $0 < p < \gamma \le 1$. -/
theorem tendsto_berGeo11AoICDF {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) :
    Tendsto (berGeo11AoICDF p γ) atTop (nhds 1) := by
  have hγ0 : 0 < γ := lt_trans hp0 hpg
  have hp1 : p < 1 := lt_of_lt_of_le hpg hγ1
  have h_p : Tendsto (fun k : ℕ ↦ (1 - p) ^ (k + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (le_of_lt hp1))
      (sub_lt_self 1 hp0)).comp (tendsto_add_atTop_nat 1)
  have h_g : Tendsto (fun k : ℕ ↦ (1 - γ) ^ (k + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hγ1)
      (sub_lt_self 1 hγ0)).comp (tendsto_add_atTop_nat 1)
  have h_kg : Tendsto (fun k : ℕ ↦ (k : ℝ) * (1 - γ) ^ (k + 1)) atTop (nhds 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) * (1 - γ) ^ k) * (1 - γ)) atTop (nhds (0 * (1 - γ))) :=
      (tendsto_self_mul_const_pow_of_lt_one (sub_nonneg.mpr hγ1) (sub_lt_self 1 hγ0)).mul_const _
    rw [zero_mul] at h0
    refine h0.congr (fun k ↦ ?_)
    rw [pow_succ]; ring
  have hraw : Tendsto (berGeo11AoICDFRaw p γ) atTop (nhds 1) := by
    let A : ℝ := (1 - p) * γ ^ 2 / ((p + γ - p * γ) * (γ - p) ^ 2)
    let B : ℝ := p ^ 2 / ((p + γ - p * γ) * (γ - p))
    have hfun : berGeo11AoICDFRaw p γ =
        fun k : ℕ ↦ 1 - A * ((1 - p) ^ (k + 1) * γ - p * (1 - γ) ^ (k + 1)) +
          B * ((1 - γ) ^ (k + 1) + γ * ((k : ℝ) * (1 - γ) ^ (k + 1))) := by
      ext k; dsimp [berGeo11AoICDFRaw, A, B]; ring
    rw [hfun]
    have h1 : Tendsto (fun k : ℕ ↦ 1 - A * ((1 - p) ^ (k + 1) * γ - p * (1 - γ) ^ (k + 1)))
        atTop (nhds (1 - A * (0 * γ - p * 0))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul
        ((h_p.mul_const γ).sub (tendsto_const_nhds.mul h_g)))
    have h2 : Tendsto (fun k : ℕ ↦ B * ((1 - γ) ^ (k + 1) + γ * ((k : ℝ) * (1 - γ) ^ (k + 1))))
        atTop (nhds (B * (0 + γ * 0))) :=
      tendsto_const_nhds.mul (h_g.add (tendsto_const_nhds.mul h_kg))
    have h12 := h1.add h2
    have hlim : 1 - A * (0 * γ - p * 0) + B * (0 + γ * 0) = 1 := by ring
    rwa [hlim] at h12
  refine hraw.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (berGeo11AoICDF_of_one_le p γ hk).symm

/-- The stationary AoI PMF `berGeo11AoIPMF p γ` sums to $1$ for all $0 < p < \gamma \le 1$. -/
theorem hasSum_berGeo11AoIPMF {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) :
    HasSum (berGeo11AoIPMF p γ) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (berGeo11AoIPMF_nonneg hp0 hpg hγ1)]
  have hpart : ∀ k : ℕ,
      ∑ n ∈ Finset.range (k + 1), berGeo11AoIPMF p γ n = berGeo11AoICDF p γ k := by
    intro k
    have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp), berGeo11AoIPMF_zero, zero_add]
    exact berGeo11AoICDF_eq_sum hp0 hpg hγ1 k
  have hshift : Tendsto (fun k : ℕ ↦ ∑ n ∈ Finset.range (k + 1), berGeo11AoIPMF p γ n)
      atTop (nhds 1) := by
    simp only [hpart]
    exact tendsto_berGeo11AoICDF hp0 hpg hγ1
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

theorem summable_berGeo11AoIPMF {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) :
    Summable (berGeo11AoIPMF p γ) :=
  (hasSum_berGeo11AoIPMF hp0 hpg hγ1).summable

theorem tsum_berGeo11AoIPMF {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) :
    (∑' n : ℕ, berGeo11AoIPMF p γ n) = 1 :=
  (hasSum_berGeo11AoIPMF hp0 hpg hγ1).tsum_eq

/-- Stationary marginal AoI distribution of the $\mathrm{Ber/Geo/1/1}$ queue packaged as a
`PMF ℕ`. -/
noncomputable def berGeo11AoIDist (p γ : ℝ) (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) : PMF ℕ :=
  pmfOfReal (berGeo11AoIPMF p γ)
    (berGeo11AoIPMF_nonneg hp0 hpg hγ1)
    (hasSum_berGeo11AoIPMF hp0 hpg hγ1)

@[simp, grind =]
theorem berGeo11AoIDist_apply (p γ : ℝ) (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) (n : ℕ) :
    berGeo11AoIDist p γ hp0 hpg hγ1 n = ENNReal.ofReal (berGeo11AoIPMF p γ n) :=
  pmfOfReal_apply _ _ _ n

/-- Nonnegativity of the stationary AoI cumulative distribution `berGeo11AoICDF p γ k`. -/
theorem berGeo11AoICDF_nonneg {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    0 ≤ berGeo11AoICDF p γ k := by
  rw [← berGeo11AoICDF_eq_sum hp0 hpg hγ1 k]
  exact Finset.sum_nonneg (fun n _ ↦ berGeo11AoIPMF_nonneg hp0 hpg hγ1 n)

/-- Monotonicity of the stationary AoI cumulative distribution $k \mapsto \Pr\{\Delta \le k\}$. -/
theorem berGeo11AoICDF_mono {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) :
    Monotone (berGeo11AoICDF p γ) := by
  intro a b hab
  rw [← berGeo11AoICDF_eq_sum hp0 hpg hγ1 a, ← berGeo11AoICDF_eq_sum hp0 hpg hγ1 b]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
    (fun n _ _ ↦ berGeo11AoIPMF_nonneg hp0 hpg hγ1 n)

/-- Upper bound $\Pr\{\Delta \le k\} \le 1$ for the stationary AoI cumulative distribution. -/
theorem berGeo11AoICDF_le_one {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    berGeo11AoICDF p γ k ≤ 1 := by
  rw [← berGeo11AoICDF_eq_sum hp0 hpg hγ1 k, ← tsum_berGeo11AoIPMF hp0 hpg hγ1]
  exact (summable_berGeo11AoIPMF hp0 hpg hγ1).sum_le_tsum (Finset.Icc 1 k)
    (fun n _ ↦ berGeo11AoIPMF_nonneg hp0 hpg hγ1 n)

/-- Marginal stationary probability $\Pr\{M = m\} = \sum_{n = m + 1}^{\infty} \pi_{(n, m)}$ of
observing an in-system packet of age $m$ in the $\mathrm{Ber/Geo/1/1}$ queue. -/
noncomputable def berGeo11MarginalPacketAge (p γ : ℝ) (m : ℕ) : ℝ :=
  ∑' n : ℕ, berGeo11Stationary p γ (m + 1 + n) m

theorem berGeo11MarginalPacketAge_def (p γ : ℝ) (m : ℕ) :
    berGeo11MarginalPacketAge p γ m = ∑' n : ℕ, berGeo11Stationary p γ (m + 1 + n) m := by rfl

/-- Marginal probability of an idle server ($m = 0$) in the $\mathrm{Ber/Geo/1/1}$ queue:
$\Pr\{M = 0\} = \frac{\gamma}{p + \gamma - p \gamma}$. -/
theorem berGeo11MarginalPacketAge_zero {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) :
    berGeo11MarginalPacketAge p γ 0 = γ / (p + γ - p * γ) := by
  rw [berGeo11MarginalPacketAge_def]
  have hfun : (fun n : ℕ ↦ berGeo11Stationary p γ (0 + 1 + n) 0) =
      fun n : ℕ ↦ berGeo11Stationary p γ (n + 1) 0 := by
    ext n; congr 1; omega
  rw [hfun]
  exact (hasSum_berGeo11Stationary_idle hp0 hpg hγ1).tsum_eq

/-- Marginal probability of observing an in-system packet of age $m \ge 1$ in the
$\mathrm{Ber/Geo/1/1}$ queue:
$\Pr\{M = m\} = \frac{p \gamma}{p + \gamma - p \gamma} (1 - \gamma)^m$. -/
theorem berGeo11MarginalPacketAge_eq {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    berGeo11MarginalPacketAge p γ m = (p * γ / (p + γ - p * γ)) * (1 - γ) ^ m := by
  rw [berGeo11MarginalPacketAge_def]
  exact (hasSum_berGeo11Stationary_busy hp0 hpg hγ1 hm).tsum_eq

/-- Stationary probability that the $\mathrm{Ber/Geo/1/1}$ server is busy (not idle):
$1 - \sum_{n = 1}^{\infty} \pi_{(n, 0)}$. -/
noncomputable def berGeo11NotIdleProb (p γ : ℝ) : ℝ :=
  1 - ∑' k : ℕ, berGeo11Stationary p γ (k + 1) 0

theorem berGeo11NotIdleProb_def (p γ : ℝ) :
    berGeo11NotIdleProb p γ = 1 - ∑' k : ℕ, berGeo11Stationary p γ (k + 1) 0 := by rfl

theorem berGeo11NotIdleProb_eq {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) :
    berGeo11NotIdleProb p γ = p * (1 - γ) / (p + γ - p * γ) := by
  have hden : p + γ - p * γ ≠ 0 := ne_of_gt (denom_pos_of_lt (le_of_lt hp0) hpg hγ1)
  rw [berGeo11NotIdleProb_def, (hasSum_berGeo11Stationary_idle hp0 hpg hγ1).tsum_eq]
  exact (eq_div_iff hden).mpr (by rw [sub_mul, one_mul, div_mul_cancel₀ _ hden]; ring)

/-- Total stationary probability of non-idle states ($m \ge 1$) equals `berGeo11NotIdleProb p γ`:
$1 - \sum_{k = 1}^{\infty} \pi_{(k, 0)} = \sum_{m = 1}^{\infty} \Pr\{M = m\}$. -/
theorem berGeo11NotIdleProb_eq_tsum_marginalPacketAge {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ)
    (hγ1 : γ ≤ 1) :
    berGeo11NotIdleProb p γ = ∑' m : ℕ, berGeo11MarginalPacketAge p γ (m + 1) := by
  have hγ0 : 0 < γ := lt_trans hp0 hpg
  have hγne : γ ≠ 0 := ne_of_gt hγ0
  have hfun : (fun m : ℕ ↦ berGeo11MarginalPacketAge p γ (m + 1)) =
      fun m : ℕ ↦ ((p * γ / (p + γ - p * γ)) * (1 - γ)) * (1 - γ) ^ m := by
    ext m
    rw [berGeo11MarginalPacketAge_def,
      (hasSum_berGeo11Stationary_busy hp0 hpg hγ1 (Nat.le_add_left 1 m)).tsum_eq, pow_succ]
    ring
  have hgeom : HasSum (fun m : ℕ ↦ (1 - γ) ^ m) γ⁻¹ := by
    simpa only [sub_sub_cancel] using hasSum_geometric_of_lt_one (sub_nonneg.mpr hγ1)
      (sub_lt_self 1 hγ0)
  have hmul := hgeom.mul_left ((p * γ / (p + γ - p * γ)) * (1 - γ))
  have hval : (p * γ / (p + γ - p * γ)) * (1 - γ) * γ⁻¹ =
      p * (1 - γ) / (p + γ - p * γ) := by
    field_simp
  rw [hfun, hmul.tsum_eq, hval, berGeo11NotIdleProb_eq hp0 hpg hγ1]

/-- Conditioning the marginal packet-age probability $\Pr\{M = m\}$ ($m \ge 1$) on the non-idle
event recovers the geometric service law $(1 - \gamma)^{m - 1} \gamma$ whenever
$0 < p < \gamma < 1$. -/
theorem berGeo11_cond_packetAge_eq_geoServiceProb {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ)
    (hγ1 : γ < 1) {m : ℕ} (hm : 1 ≤ m) :
    berGeo11MarginalPacketAge p γ m / berGeo11NotIdleProb p γ = geoServiceProb γ m := by
  have hden : p + γ - p * γ ≠ 0 := ne_of_gt (denom_pos_of_lt (le_of_lt hp0) hpg (le_of_lt hγ1))
  have hpne : p ≠ 0 := ne_of_gt hp0
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ1)
  rw [berGeo11MarginalPacketAge_eq hp0 hpg (le_of_lt hγ1) hm,
    berGeo11NotIdleProb_eq hp0 hpg (le_of_lt hγ1), geoServiceProb_of_one_le γ hm]
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  conv_lhs => rw [hm_eq, pow_succ]
  field_simp

/-! ## Section III-B & IV: Mean Discrete AoI, Continuous Limit, and Numerical Benchmarks -/

/-- Discrete traffic intensity $\rho_d = p / \gamma$ of the $\mathrm{Ber/Geo/1/1}$ queue. -/
noncomputable def discreteTrafficIntensity (p γ : ℝ) : ℝ := p / γ

theorem discreteTrafficIntensity_def (p γ : ℝ) :
    discreteTrafficIntensity p γ = p / γ := by rfl

/-- Continuous-time limiting average Age of Information for the $\mathrm{M/M/1/1}$ queue:
$\overline{\Delta}_{\mathrm{M/M/1/1}} =
\frac{1}{\mu} \left(1 + \frac{1}{\rho} + \frac{\rho}{1 + \rho}\right)$
with traffic intensity $\rho = \lambda / \mu$. -/
noncomputable def mm11ContinuousMeanAoI (lam mu : ℝ) : ℝ :=
  (1 / mu) * (1 + 1 / (lam / mu) + (lam / mu) / (1 + lam / mu))

theorem mm11ContinuousMeanAoI_def (lam mu : ℝ) :
    mm11ContinuousMeanAoI lam mu =
      (1 / mu) * (1 + 1 / (lam / mu) + (lam / mu) / (1 + lam / mu)) := by rfl

/-- Continuous-time limiting average Age of Information for the $\mathrm{M/M/1/1}$ queue expressed
in terms of service rate $\mu$ and traffic intensity $\rho = \lambda / \mu$:
$\overline{\Delta}_{\mathrm{M/M/1/1}} =
\frac{1}{\mu} \left(1 + \frac{1}{\rho} + \frac{\rho}{1 + \rho}\right)$. -/
noncomputable def mm11ContinuousMeanAoI_of_rho (mu rho : ℝ) : ℝ :=
  (1 / mu) * (1 + 1 / rho + rho / (1 + rho))

theorem mm11ContinuousMeanAoI_of_rho_def (mu rho : ℝ) :
    mm11ContinuousMeanAoI_of_rho mu rho = (1 / mu) * (1 + 1 / rho + rho / (1 + rho)) := by rfl

theorem mm11ContinuousMeanAoI_eq_of_rho (lam mu : ℝ) :
    mm11ContinuousMeanAoI lam mu = mm11ContinuousMeanAoI_of_rho mu (lam / mu) := by rfl

theorem mm11ContinuousMeanAoI_mul_eq_of_rho {mu : ℝ} (hmu : mu ≠ 0) (rho : ℝ) :
    mm11ContinuousMeanAoI (rho * mu) mu = mm11ContinuousMeanAoI_of_rho mu rho := by
  rw [mm11ContinuousMeanAoI_eq_of_rho, mul_div_cancel_right₀ rho hmu]

/-- Closed-form limiting time-average discrete AoI for the $\mathrm{Ber/Geo/1/1}$ queue:
$\overline{\Delta}^{(d)}_{\mathrm{Ber/Geo/1/1}} =
\frac{1}{\gamma} \left((1 - \gamma) + \frac{1}{\rho_d} +
\frac{\rho_d}{\frac{1}{1 - \gamma} + \rho_d}\right)$
with $\rho_d = p / \gamma$. -/
noncomputable def berGeo11MeanAoIFormula (p γ : ℝ) : ℝ :=
  (1 / γ) * ((1 - γ) + 1 / (p / γ) + (p / γ) / (1 / (1 - γ) + p / γ))

theorem berGeo11MeanAoIFormula_def (p γ : ℝ) :
    berGeo11MeanAoIFormula p γ =
      (1 / γ) * ((1 - γ) + 1 / (p / γ) + (p / γ) / (1 / (1 - γ) + p / γ)) := by rfl

private theorem sum_range_nat_add_one :
    ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) =
      ((n + 1 : ℝ) * (n + 2 : ℝ)) / 2
  | 0 => by norm_num
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_nat_add_one n]
    push_cast
    ring

private theorem summable_norm_pow_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun n : ℕ ↦ ‖x ^ n‖) := by
  have hfun : (fun n : ℕ ↦ ‖x ^ n‖) = fun n : ℕ ↦ x ^ n :=
    funext (fun n ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0 n)])
  rw [hfun]
  exact (hasSum_geometric_of_lt_one hx0 hx1).summable

private theorem hasSum_nat_add_one_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * x ^ n) ((1 - x) ^ 2)⁻¹ := by
  have hxne : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx1)
  have hf : HasSum (fun n : ℕ ↦ x ^ n) (1 - x)⁻¹ := hasSum_geometric_of_lt_one hx0 hx1
  have hf_norm := summable_norm_pow_of_nonneg hx0 hx1
  have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hf_norm
  rw [hf.tsum_eq] at hprod
  have hsum : (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), x ^ k * x ^ (n - k)) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * x ^ n := by
    ext n
    have hconst : ∑ k ∈ Finset.range (n + 1), x ^ k * x ^ (n - k) =
        ∑ _k ∈ Finset.range (n + 1), x ^ n := by
      refine Finset.sum_congr rfl (fun k hk ↦ ?_)
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum] at hprod
  have hval : (1 - x)⁻¹ * (1 - x)⁻¹ = ((1 - x) ^ 2)⁻¹ := by field_simp
  rwa [hval] at hprod

private theorem hasSum_nat_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * x ^ n) (x / (1 - x) ^ 2) := by
  have hxne : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx1)
  have hmul := (hasSum_nat_add_one_mul_pow hx0 hx1).mul_left x
  have hshift : (fun n : ℕ ↦ x * (((n + 1 : ℕ) : ℝ) * x ^ n)) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * x ^ (n + 1) := by
    ext n; rw [pow_succ']; ring
  rw [hshift] at hmul
  rw [← hasSum_nat_add_iff' 1]
  have hzero : ((0 : ℕ) : ℝ) * x ^ 0 = 0 := by norm_num
  simp only [Finset.sum_range_one, hzero, sub_zero]
  have hval : x * ((1 - x) ^ 2)⁻¹ = x / (1 - x) ^ 2 := by field_simp
  rwa [hval] at hmul

private theorem hasSum_nat_sq_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * x ^ n) (x * (1 + x) / (1 - x) ^ 3) := by
  have hxne : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx1)
  have hf : HasSum (fun n : ℕ ↦ x ^ n) (1 - x)⁻¹ := hasSum_geometric_of_lt_one hx0 hx1
  have hf_norm := summable_norm_pow_of_nonneg hx0 hx1
  have hg := hasSum_nat_add_one_mul_pow hx0 hx1
  have hg_norm : Summable (fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℝ) * x ^ n‖) := by
    have hfun : (fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℝ) * x ^ n‖) =
        fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * x ^ n :=
      funext (fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 n))])
    rw [hfun]
    exact hg.summable
  have hprod2 := hasSum_sum_range_mul_of_summable_norm hg_norm hf_norm
  rw [hg.tsum_eq, hf.tsum_eq] at hprod2
  have hsum2 : (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        (((k + 1 : ℕ) : ℝ) * x ^ k) * x ^ (n - k)) =
      fun n : ℕ ↦ (((n + 1 : ℝ) * (n + 2 : ℝ)) / 2) * x ^ n := by
    ext n
    have hconst : ∑ k ∈ Finset.range (n + 1), (((k + 1 : ℕ) : ℝ) * x ^ k) * x ^ (n - k) =
        ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) * x ^ n := by
      refine Finset.sum_congr rfl (fun k hk ↦ ?_)
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hkn]
    rw [hconst, ← Finset.sum_mul, sum_range_nat_add_one n]
  rw [hsum2] at hprod2
  have hmul2 := hprod2.mul_left (2 * x)
  have hlin : (fun n : ℕ ↦ 2 * x * ((((n + 1 : ℝ) * (n + 2 : ℝ)) / 2) * x ^ n)) =
      fun n : ℕ ↦ ((n + 1 : ℝ) * (n + 2 : ℝ)) * x ^ (n + 1) := by
    ext n; rw [pow_succ']; ring
  rw [hlin] at hmul2
  have hmul1 : HasSum (fun n : ℕ ↦ ((n + 1 : ℝ)) * x ^ (n + 1)) (x / (1 - x) ^ 2) := by
    have h := (hasSum_nat_add_iff' 1).mpr (hasSum_nat_mul_pow hx0 hx1)
    have hzero : ((0 : ℕ) : ℝ) * x ^ 0 = 0 := by norm_num
    simp only [Finset.sum_range_one, hzero, sub_zero] at h
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hsub := hmul2.sub hmul1
  have hsq : (fun n : ℕ ↦ ((n + 1 : ℝ) * (n + 2 : ℝ)) * x ^ (n + 1) -
        ((n + 1 : ℝ)) * x ^ (n + 1)) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ (n + 1) := by
    ext n; push_cast; ring
  rw [hsq] at hsub
  rw [← hasSum_nat_add_iff' 1]
  have hzero2 : ((0 : ℕ) : ℝ) ^ 2 * x ^ 0 = 0 := by norm_num
  simp only [Finset.sum_range_one, hzero2, sub_zero]
  have hval : 2 * x * (((1 - x) ^ 2)⁻¹ * (1 - x)⁻¹) - x / (1 - x) ^ 2 =
      x * (1 + x) / (1 - x) ^ 3 := by
    field_simp
    ring
  rwa [hval] at hsub

/-- Summability and exact value of $\sum_{n = 1}^{\infty} n \Pr\{\Delta = n\}$ for the
$\mathrm{Ber/Geo/1/1}$ queue when $0 < p < \gamma \le 1$. -/
theorem hasSum_mul_berGeo11AoIPMF {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * berGeo11AoIPMF p γ n)
      ((1 / γ) * ((1 - γ) + 1 / (p / γ) +
        ((1 - γ) * (p / γ)) / (1 + (1 - γ) * (p / γ)))) := by
  have hγ0 : 0 < γ := lt_trans hp0 hpg
  have hp1 : p < 1 := lt_of_lt_of_le hpg hγ1
  have hden : p + γ - p * γ ≠ 0 := ne_of_gt (denom_pos_of_lt (le_of_lt hp0) hpg hγ1)
  have hdiff : γ - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpg)
  have hpne : p ≠ 0 := ne_of_gt hp0
  have hγne : γ ≠ 0 := ne_of_gt hγ0
  have hρden : 1 + (1 - γ) * (p / γ) ≠ 0 := by
    have hnonneg : 0 ≤ (1 - γ) * (p / γ) :=
      mul_nonneg (sub_nonneg.mpr hγ1) (div_nonneg (le_of_lt hp0) (le_of_lt hγ0))
    linarith
  let c₁ : ℝ := p * (1 - p) * γ ^ 3 / ((p + γ - p * γ) * (γ - p) ^ 2)
  let c₂ : ℝ := (p * γ) ^ 2 / ((p + γ - p * γ) * (γ - p))
  have hfun : (fun n : ℕ ↦ (n : ℝ) * berGeo11AoIPMF p γ n) =
      fun n : ℕ ↦ c₁ * ((n : ℝ) * (1 - p) ^ n - (n : ℝ) * (1 - γ) ^ n) -
        c₂ * ((n : ℝ) ^ 2 * (1 - γ) ^ n) := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [berGeo11AoIPMF_of_one_le p γ hn]
      dsimp [c₁, c₂]
      ring
  rw [hfun]
  have hp_sum := hasSum_nat_mul_pow (sub_nonneg.mpr (le_of_lt hp1)) (sub_lt_self 1 hp0)
  have hγ_sum := hasSum_nat_mul_pow (sub_nonneg.mpr hγ1) (sub_lt_self 1 hγ0)
  have hγ_sq := hasSum_nat_sq_mul_pow (sub_nonneg.mpr hγ1) (sub_lt_self 1 hγ0)
  have h1 : HasSum (fun n : ℕ ↦ c₁ * ((n : ℝ) * (1 - p) ^ n - (n : ℝ) * (1 - γ) ^ n))
      (c₁ * ((1 - p) / p ^ 2 - (1 - γ) / γ ^ 2)) := by
    simpa only [sub_sub_cancel] using (hp_sum.sub hγ_sum).mul_left c₁
  have h2 : HasSum (fun n : ℕ ↦ c₂ * ((n : ℝ) ^ 2 * (1 - γ) ^ n))
      (c₂ * ((1 - γ) * (2 - γ) / γ ^ 3)) := by
    have h1x : 1 + (1 - γ) = 2 - γ := by ring
    have h1sub : 1 - (1 - γ) = γ := by ring
    rw [h1x, h1sub] at hγ_sq
    exact hγ_sq.mul_left c₂
  have htot := h1.sub h2
  have hval : c₁ * ((1 - p) / p ^ 2 - (1 - γ) / γ ^ 2) - c₂ * ((1 - γ) * (2 - γ) / γ ^ 3) =
      (1 / γ) * ((1 - γ) + 1 / (p / γ) + ((1 - γ) * (p / γ)) / (1 + (1 - γ) * (p / γ))) := by
    dsimp [c₁, c₂]
    field_simp
    ring
  rwa [hval] at htot

/-- General closed-form stationary mean discrete AoI for $0 < p < \gamma \le 1$, valid including
the deterministic-service boundary $\gamma = 1$. -/
theorem stationaryMeanAoI_berGeo11AoIPMF_of_le_one {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ)
    (hγ1 : γ ≤ 1) :
    stationaryMeanAoI (berGeo11AoIPMF p γ) =
      (1 / γ) * ((1 - γ) + 1 / (p / γ) + ((1 - γ) * (p / γ)) / (1 + (1 - γ) * (p / γ))) := by
  rw [stationaryMeanAoI_eq_tsum]
  exact (hasSum_mul_berGeo11AoIPMF hp0 hpg hγ1).tsum_eq

@[simp]
theorem stationaryMeanAoI_berGeo11AoIPMF_at_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    stationaryMeanAoI (berGeo11AoIPMF p 1) = 1 / p := by
  rw [stationaryMeanAoI_berGeo11AoIPMF_of_le_one hp0 hp1 le_rfl]
  simp

/-- For $0 < p < \gamma < 1$, the stationary mean discrete AoI of the $\mathrm{Ber/Geo/1/1}$ queue
equals `berGeo11MeanAoIFormula p γ`. -/
theorem stationaryMeanAoI_berGeo11AoIPMF {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ < 1) :
    stationaryMeanAoI (berGeo11AoIPMF p γ) = berGeo11MeanAoIFormula p γ := by
  rw [stationaryMeanAoI_berGeo11AoIPMF_of_le_one hp0 hpg (le_of_lt hγ1),
    berGeo11MeanAoIFormula_def]
  have hγ0 : γ ≠ 0 := ne_of_gt (lt_trans hp0 hpg)
  have hpne : p ≠ 0 := ne_of_gt hp0
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ1)
  have hden1 : 1 + (1 - γ) * (p / γ) ≠ 0 := by
    have hnonneg : 0 ≤ (1 - γ) * (p / γ) :=
      mul_nonneg (sub_nonneg.mpr (le_of_lt hγ1))
        (div_nonneg (le_of_lt hp0) (le_of_lt (lt_trans hp0 hpg)))
    linarith
  have hden2 : 1 / (1 - γ) + p / γ ≠ 0 := by
    have hpos : 0 < 1 / (1 - γ) := one_div_pos.mpr (sub_pos.mpr hγ1)
    have hnonneg : 0 ≤ p / γ := div_nonneg (le_of_lt hp0) (le_of_lt (lt_trans hp0 hpg))
    linarith
  field_simp

/-- Stationary mean discrete AoI computed directly from `berG11AoIPMF p (geoServiceProb γ)` equals
`berGeo11MeanAoIFormula p γ` for $0 < p < \gamma < 1$. -/
theorem stationaryMeanAoI_berG11AoIPMF_geoServiceProb {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ)
    (hγ1 : γ < 1) :
    stationaryMeanAoI (berG11AoIPMF p (geoServiceProb γ)) = berGeo11MeanAoIFormula p γ := by
  have hfun : berG11AoIPMF p (geoServiceProb γ) = berGeo11AoIPMF p γ :=
    funext (berG11AoIPMF_geoServiceProb_eq hp0 hpg (le_of_lt hγ1))
  rw [hfun]
  exact stationaryMeanAoI_berGeo11AoIPMF hp0 hpg hγ1

/-- Rescaled continuous-time limit: scaling slot duration by $\delta \to 0^+$ with arrival
probability $p = \lambda \delta$ and service probability $\gamma = \mu \delta$ yields the
$\mathrm{M/M/1/1}$ mean AoI `mm11ContinuousMeanAoI lam mu`. -/
theorem tendsto_berGeo11MeanAoIFormula_scaled {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    Tendsto (fun δ : ℝ ↦ δ * berGeo11MeanAoIFormula (lam * δ) (mu * δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (mm11ContinuousMeanAoI lam mu)) := by
  have h_eq :
      (fun δ : ℝ ↦ δ * berGeo11MeanAoIFormula (lam * δ) (mu * δ)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun δ : ℝ ↦ (1 / mu) * ((1 - mu * δ) + 1 / (lam / mu) +
          (lam / mu) / (1 / (1 - mu * δ) + lam / mu)) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 : δ ≠ 0 := ne_of_gt hδ
    have hmu0 : mu ≠ 0 := ne_of_gt hmu
    rw [berGeo11MeanAoIFormula_def]
    have hρ : lam * δ / (mu * δ) = lam / mu := by field_simp
    rw [hρ]
    field_simp
  refine Tendsto.congr' h_eq.symm ?_
  have h_id : Tendsto (fun δ : ℝ ↦ δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuous_id.continuousWithinAt
  have h1sub : Tendsto (fun δ : ℝ ↦ 1 - mu * δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul h_id)
  have hinv : Tendsto (fun δ : ℝ ↦ 1 / (1 - mu * δ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa only [one_div, inv_one] using h1sub.inv₀ one_ne_zero
  have hden : Tendsto (fun δ : ℝ ↦ 1 / (1 - mu * δ) + lam / mu)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + lam / mu)) := hinv.add tendsto_const_nhds
  have hden0 : 1 + lam / mu ≠ 0 := ne_of_gt (by positivity)
  have hfrac : Tendsto (fun δ : ℝ ↦ (lam / mu) / (1 / (1 - mu * δ) + lam / mu))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((lam / mu) / (1 + lam / mu))) :=
    tendsto_const_nhds.div hden hden0
  rw [mm11ContinuousMeanAoI_def]
  exact (tendsto_const_nhds (x := 1 / mu)).mul ((h1sub.add tendsto_const_nhds).add hfrac)

/-- Dimensionless normalized continuous-time limit: at fixed traffic intensity $\rho > 0$,
$\gamma \cdot \overline{\Delta}^{(d)}_{\mathrm{Ber/Geo/1/1}}(\rho \gamma, \gamma)
\to 1 + \frac{1}{\rho} + \frac{\rho}{1 + \rho}$ as $\gamma \to 0^+$. -/
theorem tendsto_berGeo11MeanAoIFormula_normalized {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun γ : ℝ ↦ γ * berGeo11MeanAoIFormula (ρ * γ) γ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + 1 / ρ + ρ / (1 + ρ))) := by
  have h_eq :
      (fun γ : ℝ ↦ γ * berGeo11MeanAoIFormula (ρ * γ) γ) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun γ : ℝ ↦ (1 - γ) + 1 / ρ + ρ / (1 / (1 - γ) + ρ) := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have hγ0 : γ ≠ 0 := ne_of_gt hγ
    rw [berGeo11MeanAoIFormula_def]
    field_simp
  refine Tendsto.congr' h_eq.symm ?_
  have h_id : Tendsto (fun γ : ℝ ↦ γ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuous_id.continuousWithinAt
  have h1sub : Tendsto (fun γ : ℝ ↦ 1 - γ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using tendsto_const_nhds.sub h_id
  have hinv : Tendsto (fun γ : ℝ ↦ 1 / (1 - γ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa only [one_div, inv_one] using h1sub.inv₀ one_ne_zero
  have hden : Tendsto (fun γ : ℝ ↦ 1 / (1 - γ) + ρ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + ρ)) := hinv.add tendsto_const_nhds
  have hden0 : 1 + ρ ≠ 0 := ne_of_gt (by linarith)
  exact (h1sub.add tendsto_const_nhds).add (tendsto_const_nhds.div hden hden0)

/-- At matched arrival rate $p = \lambda$ and service rate $\gamma = \mu \in (0, 1)$, the
discrete-time $\mathrm{Ber/Geo/1/1}$ mean AoI is strictly smaller than its continuous-time
$\mathrm{M/M/1/1}$ counterpart. -/
theorem berGeo11MeanAoIFormula_lt_mm11ContinuousMeanAoI {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ)
    (hγ1 : γ < 1) :
    berGeo11MeanAoIFormula p γ < mm11ContinuousMeanAoI p γ := by
  have hγ0 : 0 < γ := lt_trans hp0 hpg
  have h1γpos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hρpos : 0 < p / γ := div_pos hp0 hγ0
  have hlt1 : 1 - γ < 1 := by linarith
  have hgt1 : 1 < 1 / (1 - γ) := (one_lt_div h1γpos).mpr hlt1
  have hden1 : 0 < 1 + p / γ := by linarith
  have hfrac : (p / γ) / (1 / (1 - γ) + p / γ) < (p / γ) / (1 + p / γ) :=
    div_lt_div_of_pos_left hρpos hden1 (by linarith)
  rw [berGeo11MeanAoIFormula_def, mm11ContinuousMeanAoI_def]
  exact mul_lt_mul_of_pos_left (by linarith) (one_div_pos.mpr hγ0)

/-- Explicit closed form for the stationary AoI peak probability $\Pr\{\Delta = 1\}$:
$\Pr\{\Delta = 1\} = \frac{p \gamma^2}{p + \gamma - p \gamma}$. -/
theorem berGeo11AoIPMF_one_eq {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1) :
    berGeo11AoIPMF p γ 1 = (p * γ ^ 2) / (p + γ - p * γ) := by
  have hden : p + γ - p * γ ≠ 0 := ne_of_gt (denom_pos_of_lt (le_of_lt hp0) hpg hγ1)
  have hdiff : γ - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpg)
  rw [← berGeo11AoIPMF_eq_sum_stationary hp0 hpg hγ1 le_rfl, Finset.range_one,
    Finset.sum_singleton, berGeo11Stationary_zero_of_one_le p γ le_rfl]
  field_simp
  ring

/-- Section IV peak-probability monotonicity (Figure 3a): for a fixed traffic intensity
$\rho = p / \gamma \in (0, 1)$, increasing the service rate $\gamma$ strictly increases the peak
stationary AoI probability $\Pr\{\Delta = 1\}$. -/
theorem berGeo11AoIPMF_one_lt_of_fixed_ratio {ρ γ₁ γ₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ < γ₂) (hγ₂ : γ₂ ≤ 1) :
    berGeo11AoIPMF (ρ * γ₁) γ₁ 1 < berGeo11AoIPMF (ρ * γ₂) γ₂ 1 := by
  have hγ₂pos : 0 < γ₂ := lt_trans hγ₁ hγ₁₂
  have hγ₁le : γ₁ ≤ 1 := le_of_lt (lt_of_lt_of_le hγ₁₂ hγ₂)
  have hp₁0 : 0 < ρ * γ₁ := mul_pos hρ0 hγ₁
  have hp₁g : ρ * γ₁ < γ₁ := mul_lt_of_lt_one_left hγ₁ hρ1
  have hp₂0 : 0 < ρ * γ₂ := mul_pos hρ0 hγ₂pos
  have hp₂g : ρ * γ₂ < γ₂ := mul_lt_of_lt_one_left hγ₂pos hρ1
  have hden₁ : 0 < ρ + 1 - ρ * γ₁ := by
    have hp₁1 : ρ * γ₁ < 1 := lt_of_lt_of_le hp₁g hγ₁le
    linarith
  have hden₂ : 0 < ρ + 1 - ρ * γ₂ := by
    have hp₂1 : ρ * γ₂ < 1 := lt_of_lt_of_le hp₂g hγ₂
    linarith
  have hγ₁ne : γ₁ ≠ 0 := ne_of_gt hγ₁
  have hγ₂ne : γ₂ ≠ 0 := ne_of_gt hγ₂pos
  have hden₁ne : ρ + 1 - ρ * γ₁ ≠ 0 := ne_of_gt hden₁
  have hden₂ne : ρ + 1 - ρ * γ₂ ≠ 0 := ne_of_gt hden₂
  have heq₁ : berGeo11AoIPMF (ρ * γ₁) γ₁ 1 = (ρ * γ₁ ^ 2) / (ρ + 1 - ρ * γ₁) := by
    rw [berGeo11AoIPMF_one_eq hp₁0 hp₁g hγ₁le]
    field_simp
  have heq₂ : berGeo11AoIPMF (ρ * γ₂) γ₂ 1 = (ρ * γ₂ ^ 2) / (ρ + 1 - ρ * γ₂) := by
    rw [berGeo11AoIPMF_one_eq hp₂0 hp₂g hγ₂]
    field_simp
  rw [heq₁, heq₂]
  have hnum_lt : ρ * γ₁ ^ 2 < ρ * γ₂ ^ 2 :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hγ₁₂ (le_of_lt hγ₁) two_ne_zero) hρ0
  have hnum₂_pos : 0 < ρ * γ₂ ^ 2 := mul_pos hρ0 (sq_pos_of_pos hγ₂pos)
  have hden_lt : ρ + 1 - ρ * γ₂ < ρ + 1 - ρ * γ₁ := by
    linarith [mul_lt_mul_of_pos_left hγ₁₂ hρ0]
  exact lt_trans (div_lt_div_of_pos_right hnum_lt hden₁)
    (div_lt_div_of_pos_left hnum₂_pos hden₂ hden_lt)

/-- Section IV mean-AoI monotonicity (Figure 3c): for a fixed traffic intensity
$\rho = p / \gamma \in (0, 1)$, increasing the service rate $\gamma$ strictly decreases the
stationary mean discrete AoI
$\overline{\Delta}^{(d)}_{\mathrm{Ber/Geo/1/1}}(\rho \gamma, \gamma)$. -/
theorem berGeo11MeanAoIFormula_lt_of_fixed_ratio {ρ γ₁ γ₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ < γ₂) (hγ₂ : γ₂ < 1) :
    berGeo11MeanAoIFormula (ρ * γ₂) γ₂ < berGeo11MeanAoIFormula (ρ * γ₁) γ₁ := by
  have hγ₂pos : 0 < γ₂ := lt_trans hγ₁ hγ₁₂
  have h1γ₁ : 0 < 1 - γ₁ := sub_pos.mpr (lt_trans hγ₁₂ hγ₂)
  have h1γ₂ : 0 < 1 - γ₂ := sub_pos.mpr hγ₂
  have h1γ_lt : 1 - γ₂ < 1 - γ₁ := sub_lt_sub_left hγ₁₂ 1
  have hinv1γ : 1 / (1 - γ₁) < 1 / (1 - γ₂) := one_div_lt_one_div_of_lt h1γ₂ h1γ_lt
  have hden₁ : 0 < 1 / (1 - γ₁) + ρ := add_pos (one_div_pos.mpr h1γ₁) hρ0
  have hden₂ : 0 < 1 / (1 - γ₂) + ρ := add_pos (one_div_pos.mpr h1γ₂) hρ0
  have hfrac_lt : ρ / (1 / (1 - γ₂) + ρ) < ρ / (1 / (1 - γ₁) + ρ) :=
    div_lt_div_of_pos_left hρ0 hden₁ (add_lt_add_left hinv1γ ρ)
  have hinner_lt :
      (1 - γ₂) + 1 / ρ + ρ / (1 / (1 - γ₂) + ρ) <
        (1 - γ₁) + 1 / ρ + ρ / (1 / (1 - γ₁) + ρ) := by
    linarith
  have h1ρ : 1 < 1 / ρ := one_lt_one_div hρ0 hρ1
  have hfrac₂ : 0 < ρ / (1 / (1 - γ₂) + ρ) := div_pos hρ0 hden₂
  have hinner₂_pos : 0 < (1 - γ₂) + 1 / ρ + ρ / (1 / (1 - γ₂) + ρ) := by linarith
  have houter_lt : 1 / γ₂ < 1 / γ₁ := one_div_lt_one_div_of_lt hγ₁ hγ₁₂
  have houter₂_pos : 0 < 1 / γ₂ := one_div_pos.mpr hγ₂pos
  rw [berGeo11MeanAoIFormula_def, berGeo11MeanAoIFormula_def,
    mul_div_cancel_right₀ ρ (ne_of_gt hγ₂pos), mul_div_cancel_right₀ ρ (ne_of_gt hγ₁)]
  exact mul_lt_mul'' houter_lt hinner_lt (le_of_lt houter₂_pos) (le_of_lt hinner₂_pos)

/-! ## Section IV: Numerical Parameter Benchmarks -/

/-- Non-vacuity benchmark: for $(p, \gamma) = (0.05, 0.1)$, `berGeo11Stationary` satisfies
`IsStationaryDistribution` with unit total probability. -/
theorem berGeo11Stationary_benchmark_isStationaryDistribution :
    IsStationaryDistribution (1 / 20) (geoServiceProb (1 / 10))
      (berGeo11Stationary (1 / 20) (1 / 10)) ∧
    HasSum (fun s : ℕ × ℕ ↦ berGeo11Stationary (1 / 20) (1 / 10) s.1 s.2) 1 :=
  ⟨berGeo11Stationary_isStationaryDistribution (by norm_num) (by norm_num) (by norm_num),
    berGeo11Stationary_hasSum_one (by norm_num) (by norm_num) (by norm_num)⟩

theorem berGeo11Stationary_benchmark_busy_pos :
    0 < berGeo11Stationary (1 / 20) (1 / 10) 2 1 :=
  berGeo11Stationary_pos (by norm_num) (by norm_num) (by norm_num) (by omega)

/-- Concrete non-vacuity instantiation of the $\mathrm{Ber/G/1/1}$ Markov transition kernel
`berG11Kernel` for geometric service at $(p, \gamma) = (0.05, 0.1)$. -/
theorem berG11Kernel_benchmark_isMarkovKernel :
    ProbabilityTheory.IsMarkovKernel
      (berG11Kernel (1 / 20) (geoServiceProb (1 / 10)) (by norm_num) (by norm_num)
        (fun k _ ↦ geoServiceProb_nonneg (by norm_num) (by norm_num) k)
        (summable_geoServiceProb (by norm_num) (by norm_num))
        (tsum_geoServiceProb_shift (by norm_num) (by norm_num))
        (fun m _ ↦ by
          rw [serviceTail_geoServiceProb (by norm_num) (by norm_num)]
          exact pow_ne_zero _ (by norm_num))) :=
  inferInstance

/-- Benchmark 1: at $(p, \gamma) = (0.05, 0.1)$ ($\rho_d = 0.5$), the stationary mean discrete AoI
equals $931 / 29 \approx 32.1034$. -/
theorem berGeo11MeanAoIFormula_benchmark_one :
    berGeo11MeanAoIFormula (1 / 20) (1 / 10) = 931 / 29 := by
  rw [berGeo11MeanAoIFormula_def]
  norm_num

/-- Benchmark 2: at $(p, \gamma) = (0.075, 0.15)$ ($\rho_d = 0.5$), the stationary mean discrete
AoI equals $3589 / 171 \approx 20.9883$. -/
theorem berGeo11MeanAoIFormula_benchmark_two :
    berGeo11MeanAoIFormula (3 / 40) (3 / 20) = 3589 / 171 := by
  rw [berGeo11MeanAoIFormula_def]
  norm_num

theorem berGeo11AoIPMF_benchmark_one_at_one :
    berGeo11AoIPMF (1 / 20) (1 / 10) 1 = 1 / 290 := by
  rw [berGeo11AoIPMF_of_one_le _ _ le_rfl]
  norm_num

theorem berGeo11AoIPMF_benchmark_two_at_one :
    berGeo11AoIPMF (3 / 40) (3 / 20) 1 = 3 / 380 := by
  rw [berGeo11AoIPMF_of_one_le _ _ le_rfl]
  norm_num

theorem berGeo11MeanAoIFormula_benchmark_lt_mm11 :
    berGeo11MeanAoIFormula (1 / 20) (1 / 10) < mm11ContinuousMeanAoI (1 / 20) (1 / 10) :=
  berGeo11MeanAoIFormula_lt_mm11ContinuousMeanAoI (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2109_00246
