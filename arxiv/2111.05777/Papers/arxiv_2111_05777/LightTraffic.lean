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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2111_05777.ProductForm
public import Papers.arxiv_2111_05777.SubsetChain

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Order.Compact

/-!
# Light-Traffic Dominance, Occupancy Convexity, and Global Optimality of Uniform Sampling

This module formalizes the light-traffic asymptotic regime, convexity of the multivariate occupancy
polynomials $\alpha_q(P)$, and unconditional global minimization of $\alpha_q(P)$ at the classical
uniform power-of-two policy for parallel-server redundancy cancel-on-completion systems
(`arXiv:2111.05777v2`), verified under standard Lean axioms.

## Main declarations

* `cocTailProb`, `cocTailProb_eq_cocQueueMeasure_Ici`, `cocQueueMeasure_Ici_toReal`: stationary
  upper-tail probability series ratio and exact agreement with `cocQueueMeasure` on `Set.Ici q`.
* `tendsto_cocQueueZero_one`, `tendsto_scaled_cocTailProb`, `exists_isLittleO_cocTailProb_ratio`,
  `tendsto_cocTailProb_ratio`, `light_traffic_dominance`: empty-system limit, scaled tail limit,
  prelimit $o(1)$ ratio expansion, and light-traffic dominance under $\alpha_q(P') \le \alpha_q(P)$.
* `isCompact_setOf_isProbDist`, `exists_isMinOn_alphaCoeff`,
  `alphaCoeff_eq_avg_completeHomogPoly`, `convexOn_alphaCoeff_nonneg`,
  `convexOn_alphaCoeff_isProbDist`: simplex compactness, permutation-averaged `completeHomogPoly`
  representation, and convexity of `alphaCoeff`.
* `AlphaUniformMinConjecture`, `alphaCoeff_uniformPolicy_le`, `isLeast_alphaCoeff_uniformPolicy`,
  `alphaCoeff_uniform_min_forall`, `light_traffic_uniform_dominance`,
  `light_traffic_uniform_dominance_le_nine`: global minimization of `alphaCoeff` by
  `uniformPolicy N` for all $q \in \mathbb{N}$ and light-traffic dominance of classical
  power-of-two sampling.

## Source correspondence

Source file: `redundancy_systems_light_traffic_arxiv.tex`
(`arXiv:2111.05777v2`):

* Subsection 3.2: `cocTailProb`, `cocTailProb_eq_cocQueueMeasure_Ici`,
  `cocQueueMeasure_Ici_toReal`, `eventually_isCocStable_nhdsWithin_zero`,
  `tendsto_cocQueueZero_one`, `tendsto_scaled_cocTailProb`, `tendsto_cocTailProb_zero`,
  `exists_isLittleO_cocTailProb_ratio`, `tendsto_cocTailProb_ratio`, `light_traffic_dominance`.
* Subsection 3.2: `isCompact_setOf_isProbDist`,
  `exists_isMinOn_alphaCoeff`, `alphaCoeff_eq_avg_completeHomogPoly`,
  `convexOn_alphaCoeff_nonneg`, `convexOn_alphaCoeff_isProbDist`, `AlphaUniformMinConjecture`,
  `alphaCoeff_uniformPolicy_le`, `isLeast_alphaCoeff_uniformPolicy`,
  `alphaCoeff_uniform_min_forall`, `light_traffic_uniform_dominance_le_nine`,
  `light_traffic_uniform_dominance`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics BigOperators ENNReal

namespace Papers.arxiv_2111_05777

/-! ### 1. Stationary Queue Tail Series and Light-Traffic Prelimit Asymptotics -/

section LightTrafficPrelimit

/-- Normalized generating-series expression for the stationary upper-tail probability
$\mathbb{P}\{Q_\lambda(P) \ge q\} =
  \frac{\sum_{k=0}^\infty \alpha_{q+k}(P) (N\lambda / \mu)^{q+k}}
       {\sum_{k=0}^\infty \alpha_k(P) (N\lambda / \mu)^k}$
of total jobs in an $N$-server weighted power-of-two redundancy c.o.c. system. -/
noncomputable def cocTailProb (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ) (q : ℕ) : ℝ :=
  (∑' k : ℕ, alphaCoeff N P (q + k) * ((N : ℝ) * lam / mu) ^ (q + k)) /
    (∑' k : ℕ, alphaCoeff N P k * ((N : ℝ) * lam / mu) ^ k)

/-- Definitional unfolding of `cocTailProb`. -/
theorem cocTailProb_def (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ) (q : ℕ) :
    cocTailProb N lam mu P q =
      (∑' k : ℕ, alphaCoeff N P (q + k) * ((N : ℝ) * lam / mu) ^ (q + k)) /
        (∑' k : ℕ, alphaCoeff N P k * ((N : ℝ) * lam / mu) ^ k) := by rfl

/-- Whenever `P` is a probability distribution and `IsCocStable N lam mu P` holds,
`cocTailProb N lam mu P q` equals the stationary measure of `Set.Ici q` under
`cocQueueMeasure N lam mu P hP hStab`. -/
theorem cocTailProb_eq_cocQueueMeasure_Ici {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (q : ℕ) :
    cocTailProb N lam mu P q = ((cocQueueMeasure N lam mu P hP hStab) (Set.Ici q)).toReal := by
  rw [cocQueueMeasure_def, pmf_toMeasure_Ici_toReal]
  have hterm : ∀ k : ℕ, (cocQueuePMF N lam mu P hP hStab (q + k)).toReal =
      cocNormConst N lam mu P *
        (alphaCoeff N P (q + k) * ((N : ℝ) * lam / mu) ^ (q + k)) := fun k ↦ by
    rw [cocQueuePMF_apply_toReal_eq_zero_mul_alphaCoeff, cocQueuePMF_zero_toReal, mul_assoc]
  simp_rw [hterm]
  rw [tsum_mul_left, cocNormConst_def, tsum_cocUnnormWeight_eq_tsum_alphaCoeff hP hStab,
    inv_mul_eq_div, cocTailProb_def]

@[simp, grind =]
theorem cocQueueMeasure_Ici_toReal {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (q : ℕ) :
    ((cocQueueMeasure N lam mu P hP hStab) (Set.Ici q)).toReal = cocTailProb N lam mu P q :=
  (cocTailProb_eq_cocQueueMeasure_Ici hP hStab q).symm

/-- For every stable weighted power-of-two system and every threshold $q \in \mathbb{N}$, the
stationary tail probability `cocTailProb N lam mu P q` is strictly positive. -/
theorem cocTailProb_pos {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (q : ℕ) :
    0 < cocTailProb N lam mu P q := by
  rw [cocTailProb_def]
  have hN_pos : (0 : ℝ) < N := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_server_of_isProbDist hP)
  have hx_pos : 0 < (N : ℝ) * lam / mu := div_pos (mul_pos hN_pos hStab.lam_pos) hStab.mu_pos
  have hsum : Summable (fun k : ℕ ↦ alphaCoeff N P k * ((N : ℝ) * lam / mu) ^ k) :=
    summable_alphaCoeff_mul_pow hP hStab
  have hsum_shift : Summable (fun k : ℕ ↦
      alphaCoeff N P (q + k) * ((N : ℝ) * lam / mu) ^ (q + k)) :=
    hsum.comp_injective (add_right_injective q)
  have hden_pos : 0 < ∑' k : ℕ, alphaCoeff N P k * ((N : ℝ) * lam / mu) ^ k := by
    rw [← tsum_cocUnnormWeight_eq_tsum_alphaCoeff hP hStab]
    exact tsum_cocUnnormWeight_pos hP hStab
  have h0_pos : 0 < alphaCoeff N P (q + 0) * ((N : ℝ) * lam / mu) ^ (q + 0) :=
    mul_pos (alphaCoeff_pos hP _) (pow_pos hx_pos _)
  have hnum_pos : 0 < ∑' k : ℕ, alphaCoeff N P (q + k) * ((N : ℝ) * lam / mu) ^ (q + k) :=
    lt_of_lt_of_le h0_pos (hsum_shift.le_tsum 0 fun k _ ↦
      mul_nonneg (alphaCoeff_nonneg hP.nonneg _) (pow_nonneg hx_pos.le _))
  exact div_pos hnum_pos hden_pos

/-- Universal light-traffic stability on `nhdsWithin 0 (Set.Ioi 0)`: for any $\mu > 0$ and any
edge selection probability distribution $P$, `IsCocStable N lam mu P` holds for all sufficiently
small $\lambda > 0$. -/
theorem eventually_isCocStable_nhdsWithin_zero {N : ℕ} {mu : ℝ} (hmu : 0 < mu)
    {P : ServerPair N → ℝ} (hP : IsProbDist P) :
    ∀ᶠ lam in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsCocStable N lam mu P := by
  have hcont : Continuous (fun lam : ℝ ↦ (N : ℝ) * lam) := continuous_const.mul continuous_id
  have hlt_nhds : ∀ᶠ lam in nhds (0 : ℝ), (N : ℝ) * lam < 2 * mu := by
    have h0 : (N : ℝ) * (0 : ℝ) < 2 * mu := by simp [hmu]
    exact hcont.tendsto 0 |>.eventually (gt_mem_nhds h0)
  filter_upwards [nhdsWithin_le_nhds hlt_nhds, self_mem_nhdsWithin] with lam hload hlam
  exact isCocStable_of_mul_lam_lt_two_mu hlam hmu hload hP

private lemma summable_shifted_alphaCoeff_of_lt_two {N : ℕ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (q : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2) :
    Summable (fun k : ℕ ↦ alphaCoeff N P (q + k) * x ^ k) := by
  have hr0 : 0 ≤ x / 2 := div_nonneg hx0 (by norm_num)
  have hr1 : x / 2 < 1 := (div_lt_one (by norm_num)).mpr hx2
  refine (summable_geometric_of_lt_one hr0 hr1).of_nonneg_of_le
    (fun k ↦ mul_nonneg (alphaCoeff_nonneg hP.nonneg _) (pow_nonneg hx0 k)) fun k ↦ ?_
  have hle_half : alphaCoeff N P (q + k) ≤ (1 / 2 : ℝ) ^ k :=
    (alphaCoeff_le_half_pow hP (q + k)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left k q))
  calc alphaCoeff N P (q + k) * x ^ k
      ≤ (1 / 2 : ℝ) ^ k * x ^ k := mul_le_mul_of_nonneg_right hle_half (pow_nonneg hx0 k)
    _ = (x / 2) ^ k := by rw [← mul_pow]; ring_nf

private lemma shifted_alphaCoeff_tsum_bounds {N : ℕ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (q : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2) :
    alphaCoeff N P q ≤ ∑' k : ℕ, alphaCoeff N P (q + k) * x ^ k ∧
      (∑' k : ℕ, alphaCoeff N P (q + k) * x ^ k) ≤
        alphaCoeff N P q + (x / 2) * (1 - x / 2)⁻¹ := by
  have hsum := summable_shifted_alphaCoeff_of_lt_two hP q hx0 hx2
  have hlow : alphaCoeff N P q ≤ ∑' k : ℕ, alphaCoeff N P (q + k) * x ^ k := by
    simpa using hsum.le_tsum 0 fun k _ ↦
      mul_nonneg (alphaCoeff_nonneg hP.nonneg _) (pow_nonneg hx0 k)
  refine ⟨hlow, ?_⟩
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.add_zero, pow_zero, mul_one]
  gcongr
  have hr0 : 0 ≤ x / 2 := div_nonneg hx0 (by norm_num)
  have hr1 : x / 2 < 1 := (div_lt_one (by norm_num)).mpr hx2
  have hgeom : Summable (fun k : ℕ ↦ (x / 2) * (x / 2) ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (x / 2)
  have hshift_sum : Summable (fun k : ℕ ↦ alphaCoeff N P (q + (k + 1)) * x ^ (k + 1)) :=
    hsum.comp_injective Nat.succ_injective
  calc (∑' k : ℕ, alphaCoeff N P (q + (k + 1)) * x ^ (k + 1))
      ≤ ∑' k : ℕ, (x / 2) * (x / 2) ^ k := by
        refine hshift_sum.tsum_le_tsum (fun k ↦ ?_) hgeom
        have hle_half : alphaCoeff N P (q + (k + 1)) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
          (alphaCoeff_le_half_pow hP (q + (k + 1))).trans
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left (k + 1) q))
        calc alphaCoeff N P (q + (k + 1)) * x ^ (k + 1)
            ≤ (1 / 2 : ℝ) ^ (k + 1) * x ^ (k + 1) :=
              mul_le_mul_of_nonneg_right hle_half (pow_nonneg hx0 (k + 1))
          _ = (x / 2) * (x / 2) ^ k := by rw [← mul_pow, pow_succ']; ring_nf
    _ = (x / 2) * (1 - x / 2)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

private lemma tendsto_shifted_alphaCoeff_tsum {N : ℕ} {mu : ℝ} (hmu : 0 < mu)
    {P : ServerPair N → ℝ} (hP : IsProbDist P) (q : ℕ) :
    Tendsto (fun lam : ℝ ↦ ∑' k : ℕ, alphaCoeff N P (q + k) * ((N : ℝ) * lam / mu) ^ k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (alphaCoeff N P q)) := by
  let xFn : ℝ → ℝ := fun lam ↦ (N : ℝ) * lam / mu
  have hx_cont : Continuous xFn := (continuous_const.mul continuous_id).div_const mu
  have hx_zero : Tendsto xFn (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [xFn] using (hx_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hx_lt_two : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Set.Ioi 0), xFn lam < 2 :=
    hx_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2))
  have hx_nonneg : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ xFn lam := by
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg N) hlam.le) hmu.le
  have hupper_lim : Tendsto
      (fun lam : ℝ ↦ alphaCoeff N P q + (xFn lam / 2) * (1 - xFn lam / 2)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (alphaCoeff N P q)) := by
    have hhalf : Tendsto (fun lam ↦ xFn lam / 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hx_zero.div_const (2 : ℝ)
    have hsub : Tendsto (fun lam ↦ 1 - xFn lam / 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using tendsto_const_nhds.sub hhalf
    simpa using tendsto_const_nhds.add (hhalf.mul (hsub.inv₀ one_ne_zero))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [hx_nonneg, hx_lt_two] with lam h0 h2
    exact (shifted_alphaCoeff_tsum_bounds hP q h0 h2).1
  · filter_upwards [hx_nonneg, hx_lt_two] with lam h0 h2
    exact (shifted_alphaCoeff_tsum_bounds hP q h0 h2).2

/-- As $\lambda \downarrow 0$, the empty-system normalization constant
$(\sum_{k=0}^\infty \alpha_k(P) (N\lambda / \mu)^k)^{-1} = \mathbb{P}\{Q_\lambda(P) = 0\}$
converges to $1$. -/
theorem tendsto_cocQueueZero_one {N : ℕ} {mu : ℝ} (hmu : 0 < mu)
    {P : ServerPair N → ℝ} (hP : IsProbDist P) :
    Tendsto (fun lam : ℝ ↦ (∑' k : ℕ, alphaCoeff N P k * ((N : ℝ) * lam / mu) ^ k)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h0 := tendsto_shifted_alphaCoeff_tsum hmu hP 0
  simp only [Nat.zero_add, alphaCoeff_zero] at h0
  simpa using h0.inv₀ one_ne_zero

/-- Scaled light-traffic tail limit: for any $\mu > 0$, edge selection probability distribution
$P$, and $q \in \mathbb{N}$, `cocTailProb N lam mu P q / (N * lam / mu) ^ q` converges to
`alphaCoeff N P q` as $\lambda \downarrow 0$. -/
theorem tendsto_scaled_cocTailProb {N : ℕ} {mu : ℝ} (hmu : 0 < mu)
    {P : ServerPair N → ℝ} (hP : IsProbDist P) (q : ℕ) :
    Tendsto (fun lam : ℝ ↦ cocTailProb N lam mu P q / ((N : ℝ) * lam / mu) ^ q)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (alphaCoeff N P q)) := by
  have hN_pos : (0 : ℝ) < N := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_server_of_isProbDist hP)
  have hnum := tendsto_shifted_alphaCoeff_tsum hmu hP q
  have hden := tendsto_shifted_alphaCoeff_tsum hmu hP 0
  simp only [Nat.zero_add, alphaCoeff_zero] at hden
  have hdiv : Tendsto
      (fun lam : ℝ ↦
        (∑' k : ℕ, alphaCoeff N P (q + k) * ((N : ℝ) * lam / mu) ^ k) /
          (∑' k : ℕ, alphaCoeff N P k * ((N : ℝ) * lam / mu) ^ k))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (alphaCoeff N P q / 1)) :=
    hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  have hx_pos : 0 < (N : ℝ) * lam / mu := div_pos (mul_pos hN_pos hlam) hmu
  have hx_pow_ne : ((N : ℝ) * lam / mu) ^ q ≠ 0 := (pow_pos hx_pos q).ne'
  have hfactor : (∑' k : ℕ, alphaCoeff N P (q + k) * ((N : ℝ) * lam / mu) ^ (q + k)) =
      ((N : ℝ) * lam / mu) ^ q *
        ∑' k : ℕ, alphaCoeff N P (q + k) * ((N : ℝ) * lam / mu) ^ k := by
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_add]; ring
  rw [cocTailProb_def, hfactor, div_right_comm, mul_div_cancel_left₀ _ hx_pow_ne]

/-- For every positive threshold $q \ge 1$, the stationary tail probability
`cocTailProb N lam mu P q` decays to $0$ as $\lambda \downarrow 0$. -/
theorem tendsto_cocTailProb_zero {N : ℕ} {mu : ℝ} (hmu : 0 < mu)
    {P : ServerPair N → ℝ} (hP : IsProbDist P) {q : ℕ} (hq : 1 ≤ q) :
    Tendsto (fun lam : ℝ ↦ cocTailProb N lam mu P q)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hN_pos : (0 : ℝ) < N := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_server_of_isProbDist hP)
  have hscaled := tendsto_scaled_cocTailProb hmu hP q
  have hx_zero : Tendsto (fun lam : ℝ ↦ (N : ℝ) * lam / mu)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun lam : ℝ ↦ (N : ℝ) * lam / mu) :=
      ((continuous_const.mul continuous_id).div_const mu)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpow_zero : Tendsto (fun lam : ℝ ↦ ((N : ℝ) * lam / mu) ^ q)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [zero_pow (Nat.one_le_iff_ne_zero.mp hq)] using hx_zero.pow q
  have hmul : Tendsto
      (fun lam : ℝ ↦ (cocTailProb N lam mu P q / ((N : ℝ) * lam / mu) ^ q) *
        ((N : ℝ) * lam / mu) ^ q)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hscaled.mul hpow_zero
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  have hx_pow_ne : ((N : ℝ) * lam / mu) ^ q ≠ 0 :=
    (pow_pos (div_pos (mul_pos hN_pos hlam) hmu) q).ne'
  exact div_mul_cancel₀ _ hx_pow_ne

/-- Light-traffic prelimit $o(1)$ expansion: for any $\mu > 0$, edge selection probability
distributions $P'$ and $P$, and $q \in \mathbb{N}$, there exist remainder functions $r', r$
satisfying $r'(\lambda) = o(1)$ and $r(\lambda) = o(1)$ as $\lambda \downarrow 0$ such that
eventually both systems are stable and
`cocTailProb N lam mu P' q / cocTailProb N lam mu P q = (alphaCoeff N P' q + r' lam) /
  (alphaCoeff N P q + r lam)`. -/
theorem exists_isLittleO_cocTailProb_ratio {N : ℕ} {mu : ℝ} (hmu : 0 < mu)
    {P' P : ServerPair N → ℝ} (hP' : IsProbDist P') (hP : IsProbDist P) (q : ℕ) :
    ∃ r' r : ℝ → ℝ,
      (r' =o[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ)) ∧
      (r =o[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ lam in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        IsCocStable N lam mu P' ∧ IsCocStable N lam mu P ∧
          cocTailProb N lam mu P' q / cocTailProb N lam mu P q =
            (alphaCoeff N P' q + r' lam) / (alphaCoeff N P q + r lam) := by
  have hN_pos : (0 : ℝ) < N := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_server_of_isProbDist hP)
  let r' : ℝ → ℝ :=
    fun lam ↦ cocTailProb N lam mu P' q / ((N : ℝ) * lam / mu) ^ q - alphaCoeff N P' q
  let r : ℝ → ℝ :=
    fun lam ↦ cocTailProb N lam mu P q / ((N : ℝ) * lam / mu) ^ q - alphaCoeff N P q
  have hr' : r' =o[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ) := by
    rw [Asymptotics.isLittleO_one_iff]
    simpa only [sub_self] using
      (Tendsto.sub (tendsto_scaled_cocTailProb hmu hP' q)
        (tendsto_const_nhds (x := alphaCoeff N P' q)) :
        Tendsto r' (nhdsWithin 0 (Set.Ioi 0)) (nhds (alphaCoeff N P' q - alphaCoeff N P' q)))
  have hr : r =o[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ) := by
    rw [Asymptotics.isLittleO_one_iff]
    simpa only [sub_self] using
      (Tendsto.sub (tendsto_scaled_cocTailProb hmu hP q)
        (tendsto_const_nhds (x := alphaCoeff N P q)) :
        Tendsto r (nhdsWithin 0 (Set.Ioi 0)) (nhds (alphaCoeff N P q - alphaCoeff N P q)))
  refine ⟨r', r, hr', hr, ?_⟩
  filter_upwards [eventually_isCocStable_nhdsWithin_zero hmu hP',
    eventually_isCocStable_nhdsWithin_zero hmu hP, self_mem_nhdsWithin] with lam hS' hS hlam
  refine ⟨hS', hS, ?_⟩
  have hx_pow_ne : ((N : ℝ) * lam / mu) ^ q ≠ 0 :=
    (pow_pos (div_pos (mul_pos hN_pos hlam) hmu) q).ne'
  simp only [r', r, add_sub_cancel]
  exact (div_div_div_cancel_right₀ hx_pow_ne _ _).symm

/-- Light-traffic tail-ratio limit: as $\lambda \downarrow 0$, the stationary tail ratio
`cocTailProb N lam mu P' q / cocTailProb N lam mu P q` converges to
`alphaCoeff N P' q / alphaCoeff N P q`. -/
theorem tendsto_cocTailProb_ratio {N : ℕ} {mu : ℝ} (hmu : 0 < mu)
    {P' P : ServerPair N → ℝ} (hP' : IsProbDist P') (hP : IsProbDist P) (q : ℕ) :
    Tendsto (fun lam : ℝ ↦ cocTailProb N lam mu P' q / cocTailProb N lam mu P q)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (alphaCoeff N P' q / alphaCoeff N P q)) := by
  have hN_pos : (0 : ℝ) < N := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_server_of_isProbDist hP)
  have hquot : Tendsto
      (fun lam : ℝ ↦
        (cocTailProb N lam mu P' q / ((N : ℝ) * lam / mu) ^ q) /
          (cocTailProb N lam mu P q / ((N : ℝ) * lam / mu) ^ q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (alphaCoeff N P' q / alphaCoeff N P q)) :=
    (tendsto_scaled_cocTailProb hmu hP' q).div
      (tendsto_scaled_cocTailProb hmu hP q) (alphaCoeff_pos hP q).ne'
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  have hx_pow_ne : ((N : ℝ) * lam / mu) ^ q ≠ 0 :=
    (pow_pos (div_pos (mul_pos hN_pos hlam) hmu) q).ne'
  exact div_div_div_cancel_right₀ hx_pow_ne _ _

/-- Light-traffic dominance: for any $q \ge 1$ and edge selection probability distributions $P'$
and $P$ satisfying $\alpha_q(P') \le \alpha_q(P)$, the light-traffic limit of the stationary tail
ratio $\mathbb{P}\{Q_\lambda(P') \ge q\} / \mathbb{P}\{Q_\lambda(P) \ge q\}$ as
$\lambda \downarrow 0$ exists and is at most $1$ (with explicit limit
$\alpha_q(P') / \alpha_q(P) \le 1$). -/
theorem light_traffic_dominance {N : ℕ} {mu : ℝ} (hmu : 0 < mu) {q : ℕ} (hq : 1 ≤ q)
    {P' P : ServerPair N → ℝ} (hP' : IsProbDist P') (hP : IsProbDist P)
    (halpha : alphaCoeff N P' q ≤ alphaCoeff N P q) :
    (∃ L : ℝ, L ≤ 1 ∧
      Tendsto (fun lam : ℝ ↦ cocTailProb N lam mu P' q / cocTailProb N lam mu P q)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) ∧
      alphaCoeff N P' q / alphaCoeff N P q ≤ 1 := by
  rcases q with _ | q'
  · exact absurd hq (Nat.not_succ_le_zero 0)
  · have hle : alphaCoeff N P' (q' + 1) / alphaCoeff N P (q' + 1) ≤ 1 :=
      (div_le_one (alphaCoeff_pos hP (q' + 1))).mpr halpha
    exact ⟨⟨alphaCoeff N P' (q' + 1) / alphaCoeff N P (q' + 1), hle,
      tendsto_cocTailProb_ratio hmu hP' hP (q' + 1)⟩, hle⟩

end LightTrafficPrelimit

/-! ### 2. Simplex Compactness, Convexity of `alphaCoeff`, and Uniform Global Minimization -/

section AlphaConvexityAndUniformMin

/-- The simplex `{P : ServerPair N → ℝ | IsProbDist P}` of edge selection probability
distributions is convex over $\mathbb{R}$. -/
theorem convex_setOf_isProbDist (N : ℕ) : Convex ℝ {P : ServerPair N → ℝ | IsProbDist P} := by
  intro P₁ hP₁ P₂ hP₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isProbDist_iff] at hP₁ hP₂ ⊢
  refine ⟨fun e ↦ add_nonneg (mul_nonneg ha (hP₁.1 e)) (mul_nonneg hb (hP₂.1 e)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hP₁.2, hP₂.2, mul_one, hab]

/-- The simplex `{P : ServerPair N → ℝ | IsProbDist P}` of edge selection probability
distributions is compact in `ServerPair N → ℝ`. -/
theorem isCompact_setOf_isProbDist (N : ℕ) : IsCompact {P : ServerPair N → ℝ | IsProbDist P} := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : ServerPair N ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {P : ServerPair N → ℝ | IsProbDist P} ⊆
      Set.pi Set.univ (fun _ : ServerPair N ↦ Set.Icc (0 : ℝ) 1) :=
    fun P hP e _ ↦ hP.mem_Icc e
  have heq : {P : ServerPair N → ℝ | IsProbDist P} =
      (⋂ e : ServerPair N, {P : ServerPair N → ℝ | 0 ≤ P e}) ∩
        {P : ServerPair N → ℝ | ∑ e : ServerPair N, P e = 1} := by
    ext P
    simp [isProbDist_iff]
  have hclosed : IsClosed {P : ServerPair N → ℝ | IsProbDist P} := by
    rw [heq]
    exact (isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

/-- For $N \ge 2$ servers and any $q \in \mathbb{N}$, the continuous degree-$q$ occupancy
polynomial $P \mapsto \alpha_q(P)$ attains its global minimum on the compact simplex of edge
selection probability distributions. -/
theorem exists_isMinOn_alphaCoeff {N : ℕ} (hN : 2 ≤ N) (q : ℕ) :
    ∃ P₀ : ServerPair N → ℝ, IsProbDist P₀ ∧
      IsMinOn (fun P ↦ alphaCoeff N P q) {P | IsProbDist P} P₀ := by
  have hne : {P : ServerPair N → ℝ | IsProbDist P}.Nonempty :=
    ⟨uniformPolicy N, isProbDist_uniformPolicy hN⟩
  obtain ⟨P₀, hP₀, hmin⟩ :=
    (isCompact_setOf_isProbDist N).exists_isMinOn hne (continuous_alphaCoeff N q).continuousOn
  exact ⟨P₀, hP₀, hmin⟩

/-- Permutation-averaged complete homogeneous symmetric polynomial representation of `alphaCoeff`:
for $N \ge 2$, every policy weight vector $P$, and every degree $q \in \mathbb{N}$, $\alpha_q(P)$
equals the uniform average over $\pi \in S_N$ of `completeHomogPoly N q` evaluated at the
normalized tail-subset edge weights. -/
theorem alphaCoeff_eq_avg_completeHomogPoly {N : ℕ} (hN : 2 ≤ N) (P : ServerPair N → ℝ) (q : ℕ) :
    alphaCoeff N P q =
      ((N.factorial : ℝ))⁻¹ *
        ∑ π : Equiv.Perm (Fin N),
          completeHomogPoly N q (fun s : Fin N ↦
            (∑ e ∈ Finset.univ.filter (fun e : ServerPair N ↦ pairServers e ⊆ tailFinset π s),
              P e) / ((N - s.val : ℕ) : ℝ)) := by
  rw [alphaCoeff_def]
  exact sum_prod_card_biUnion_inv_eq_avg_completeHomogPoly
    (le_trans (by decide : 1 ≤ 2) hN) (fun e ↦ pairServers_nonempty e) P q

/-- Convexity of $P \mapsto \alpha_q(P)$ on the entire nonnegative orthant
`{P : ServerPair N → ℝ | ∀ e, 0 ≤ P e}` for all $N, q \in \mathbb{N}$. -/
theorem convexOn_alphaCoeff_nonneg (N q : ℕ) :
    ConvexOn ℝ {P : ServerPair N → ℝ | ∀ e, 0 ≤ P e} (fun P ↦ alphaCoeff N P q) := by
  have hconv_set : Convex ℝ {P : ServerPair N → ℝ | ∀ e, 0 ≤ P e} :=
    fun P₁ hP₁ P₂ hP₂ a b ha hb _ e ↦ add_nonneg (mul_nonneg ha (hP₁ e)) (mul_nonneg hb (hP₂ e))
  refine ⟨hconv_set, fun P₁ hP₁ P₂ hP₂ a b ha hb hab ↦ ?_⟩
  by_cases hN : 2 ≤ N
  · let L (π : Equiv.Perm (Fin N)) (P : ServerPair N → ℝ) : Fin N → ℝ :=
      fun s ↦ (∑ e ∈ Finset.univ.filter (fun e : ServerPair N ↦ pairServers e ⊆ tailFinset π s),
        P e) / ((N - s.val : ℕ) : ℝ)
    have hL_nn : ∀ (π : Equiv.Perm (Fin N)) {P : ServerPair N → ℝ},
        (∀ e, 0 ≤ P e) → ∀ s : Fin N, 0 ≤ L π P s := fun π _ hP s ↦
      div_nonneg (Finset.sum_nonneg fun e _ ↦ hP e) (Nat.cast_nonneg _)
    have hL_comb : ∀ π : Equiv.Perm (Fin N),
        L π (a • P₁ + b • P₂) = a • L π P₁ + b • L π P₂ := fun π ↦ by
      ext s
      simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      ring
    have hstep : ∀ π : Equiv.Perm (Fin N),
        completeHomogPoly N q (L π (a • P₁ + b • P₂)) ≤
          a * completeHomogPoly N q (L π P₁) + b * completeHomogPoly N q (L π P₂) := fun π ↦ by
      rw [hL_comb π]
      exact (convexOn_completeHomogPoly N q).2 (hL_nn π hP₁) (hL_nn π hP₂) ha hb hab
    simp only [smul_eq_mul]
    rw [alphaCoeff_eq_avg_completeHomogPoly hN (a • P₁ + b • P₂) q,
      alphaCoeff_eq_avg_completeHomogPoly hN P₁ q,
      alphaCoeff_eq_avg_completeHomogPoly hN P₂ q]
    have hsum_le : (∑ π : Equiv.Perm (Fin N), completeHomogPoly N q (L π (a • P₁ + b • P₂))) ≤
        a * (∑ π : Equiv.Perm (Fin N), completeHomogPoly N q (L π P₁)) +
          b * (∑ π : Equiv.Perm (Fin N), completeHomogPoly N q (L π P₂)) := by
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using
        Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) ↦ hstep π
    have hfac_nn : 0 ≤ ((N.factorial : ℝ))⁻¹ := by positivity
    linarith [mul_le_mul_of_nonneg_left hsum_le hfac_nn]
  · have hP₂_eq : P₂ = P₁ := funext fun e ↦ absurd (two_le_of_serverPair e) hN
    have hcomb_eq : a • P₁ + b • P₂ = P₁ := funext fun e ↦ absurd (two_le_of_serverPair e) hN
    rw [hcomb_eq, hP₂_eq, smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul]

/-- Convexity of $P \mapsto \alpha_q(P)$ on the simplex `{P : ServerPair N → ℝ | IsProbDist P}`
of edge selection probability distributions. -/
theorem convexOn_alphaCoeff_isProbDist (N q : ℕ) :
    ConvexOn ℝ {P : ServerPair N → ℝ | IsProbDist P} (fun P ↦ alphaCoeff N P q) :=
  (convexOn_alphaCoeff_nonneg N q).subset (fun _ hP ↦ hP.nonneg) (convex_setOf_isProbDist N)

private lemma permServerPair_trans {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (e : ServerPair N) :
    permServerPair (σ.trans τ) e = permServerPair τ (permServerPair σ e) := by
  apply pairServers_injective
  rw [pairServers_permServerPair, pairServers_permServerPair, pairServers_permServerPair,
    Finset.image_image]
  rfl

private lemma exists_permServerPair_eq {N : ℕ} (e₁ e₂ : ServerPair N) :
    ∃ τ : Equiv.Perm (Fin N), permServerPair τ e₁ = e₂ := by
  classical
  obtain ⟨i₁, j₁, h₁, rfl⟩ := exists_eq_mkServerPair e₁
  obtain ⟨i₂, j₂, h₂, rfl⟩ := exists_eq_mkServerPair e₂
  let τ₁ : Equiv.Perm (Fin N) := Equiv.swap i₁ i₂
  let τ₂ : Equiv.Perm (Fin N) := Equiv.swap (τ₁ j₁) j₂
  have hj₁' : τ₁ j₁ ≠ i₂ := by
    have h := τ₁.injective.ne h₁.symm
    simpa [τ₁] using h
  refine ⟨τ₁.trans τ₂, pairServers_injective ?_⟩
  rw [pairServers_permServerPair, pairServers_mkServerPair, pairServers_mkServerPair,
    Finset.image_insert, Finset.image_singleton]
  have h_i₁ : (τ₁.trans τ₂) i₁ = i₂ := by
    simp only [Equiv.trans_apply, τ₁, Equiv.swap_apply_left, τ₂]
    exact Equiv.swap_apply_of_ne_of_ne hj₁'.symm h₂
  have h_j₁ : (τ₁.trans τ₂) j₁ = j₂ := by
    simp [Equiv.trans_apply, τ₂]
  rw [h_i₁, h_j₁]

private lemma avg_permServerPair_eq_uniformPolicy {N : ℕ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) :
    (∑ σ : Equiv.Perm (Fin N), ((N.factorial : ℝ))⁻¹ • (P ∘ permServerPair σ)) =
      uniformPolicy N := by
  let avgP : ServerPair N → ℝ :=
    ∑ σ : Equiv.Perm (Fin N), ((N.factorial : ℝ))⁻¹ • (P ∘ permServerPair σ)
  have havg_apply : ∀ e : ServerPair N,
      avgP e = ((N.factorial : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin N), P (permServerPair σ e) :=
    fun e ↦ by simp [avgP, Finset.sum_apply, Finset.mul_sum]
  have hinv : ∀ (τ : Equiv.Perm (Fin N)) (e : ServerPair N),
      avgP (permServerPair τ e) = avgP e := fun τ e ↦ by
    rw [havg_apply, havg_apply]
    congr 1
    simp_rw [← permServerPair_trans]
    let reidx : Equiv.Perm (Fin N) ≃ Equiv.Perm (Fin N) :=
      { toFun := fun σ ↦ τ.trans σ
        invFun := fun σ ↦ τ.symm.trans σ
        left_inv := fun σ ↦ by ext x; simp
        right_inv := fun σ ↦ by ext x; simp }
    exact reidx.sum_comp (fun σ : Equiv.Perm (Fin N) ↦ P (permServerPair σ e))
  have hconst : ∀ e₁ e₂ : ServerPair N, avgP e₁ = avgP e₂ := fun e₁ e₂ ↦ by
    obtain ⟨τ, rfl⟩ := exists_permServerPair_eq e₁ e₂
    exact (hinv τ e₁).symm
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hsum_one : ∑ e : ServerPair N, avgP e = 1 := by
    simp_rw [havg_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ σ : Equiv.Perm (Fin N),
        (∑ e : ServerPair N, P (permServerPair σ e)) = 1 :=
      fun σ ↦ ((permServerPair σ).sum_comp P).trans hP.sum_eq_one
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_one, inv_mul_cancel₀ hfac_ne]
  ext e₀
  have hcard_mul : ((N.choose 2 : ℕ) : ℝ) * avgP e₀ = 1 := by
    calc ((N.choose 2 : ℕ) : ℝ) * avgP e₀
        = (Fintype.card (ServerPair N) : ℝ) * avgP e₀ := by rw [card_serverPair]
      _ = ∑ e : ServerPair N, avgP e₀ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ e : ServerPair N, avgP e := Finset.sum_congr rfl fun e _ ↦ hconst e₀ e
      _ = 1 := hsum_one
  change avgP e₀ = uniformPolicy N e₀
  rw [uniformPolicy_apply]
  exact eq_inv_of_mul_eq_one_right hcard_mul

/-- Conjectured global minimization statement for $\alpha_q$: for every $N \ge 2$, degree
$q \in \mathbb{N}$, and edge selection probability distribution $P$, the classical uniform policy
`uniformPolicy N` achieves the minimum value
$\alpha_q(\mathrm{uniformPolicy}\,N) \le \alpha_q(P)$. -/
def AlphaUniformMinConjecture : Prop :=
  ∀ (N : ℕ), 2 ≤ N → ∀ (q : ℕ) (P : ServerPair N → ℝ),
    IsProbDist P → alphaCoeff N (uniformPolicy N) q ≤ alphaCoeff N P q

/-- Definitional unfolding of `AlphaUniformMinConjecture`. -/
theorem alphaUniformMinConjecture_def :
    AlphaUniformMinConjecture =
      (∀ (N : ℕ), 2 ≤ N → ∀ (q : ℕ) (P : ServerPair N → ℝ),
        IsProbDist P → alphaCoeff N (uniformPolicy N) q ≤ alphaCoeff N P q) := by rfl

@[simp, grind =]
theorem alphaUniformMinConjecture_iff :
    AlphaUniformMinConjecture ↔
      ∀ (N : ℕ), 2 ≤ N → ∀ (q : ℕ) (P : ServerPair N → ℝ),
        IsProbDist P → alphaCoeff N (uniformPolicy N) q ≤ alphaCoeff N P q := by rfl

/-- Unconditional global optimality of `uniformPolicy N` for `alphaCoeff`: for every edge
selection probability distribution $P$ on $N$ servers and every degree $q \in \mathbb{N}$,
$\alpha_q(\mathrm{uniformPolicy}\,N) \le \alpha_q(P)$. -/
theorem alphaCoeff_uniformPolicy_le {N : ℕ} {P : ServerPair N → ℝ} (hP : IsProbDist P) (q : ℕ) :
    alphaCoeff N (uniformPolicy N) q ≤ alphaCoeff N P q := by
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hw_nn : ∀ _ : Equiv.Perm (Fin N), (0 : ℝ) ≤ ((N.factorial : ℝ))⁻¹ :=
    fun _ ↦ by positivity
  have hw_sum : (∑ _ : Equiv.Perm (Fin N), ((N.factorial : ℝ))⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hfac_ne]
  have hp_mem : ∀ σ : Equiv.Perm (Fin N),
      (P ∘ permServerPair σ) ∈ {Q : ServerPair N → ℝ | ∀ e, 0 ≤ Q e} :=
    fun σ e ↦ hP.nonneg (permServerPair σ e)
  have hjensen := (convexOn_alphaCoeff_nonneg N q).map_sum_le
    (fun σ _ ↦ hw_nn σ) hw_sum (fun σ _ ↦ hp_mem σ)
  rw [avg_permServerPair_eq_uniformPolicy hP] at hjensen
  refine hjensen.trans_eq ?_
  simp_rw [smul_eq_mul, alphaCoeff_perm, ← Finset.sum_mul, hw_sum, one_mul]

/-- For $N \ge 2$ and every $q \in \mathbb{N}$, `alphaCoeff N (uniformPolicy N) q` is the least
element of the image of `{P | IsProbDist P}` under $P \mapsto \alpha_q(P)$. -/
theorem isLeast_alphaCoeff_uniformPolicy {N : ℕ} (hN : 2 ≤ N) (q : ℕ) :
    IsLeast ((fun P : ServerPair N → ℝ ↦ alphaCoeff N P q) '' {P | IsProbDist P})
      (alphaCoeff N (uniformPolicy N) q) := by
  refine ⟨⟨uniformPolicy N, isProbDist_uniformPolicy hN, rfl⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact alphaCoeff_uniformPolicy_le hP q

/-- Unconditional resolution of `AlphaUniformMinConjecture` under standard Lean axioms for all
$N \ge 2$ and all degrees $q \ge 0$. -/
theorem alphaCoeff_uniform_min_forall : AlphaUniformMinConjecture :=
  fun _ _ q _ hP ↦ alphaCoeff_uniformPolicy_le hP q

/-- General light-traffic optimality of classical uniform power-of-two sampling for all degrees
$q \in \mathbb{N}$: for $N \ge 2$, $\mu > 0$, and any edge selection probability distribution $P$,
the tail ratio `cocTailProb N lam mu (uniformPolicy N) q / cocTailProb N lam mu P q` converges as
$\lambda \downarrow 0$ to $\alpha_q(\mathrm{uniformPolicy}\,N) / \alpha_q(P) \le 1$. -/
theorem light_traffic_uniform_dominance {N : ℕ} (hN : 2 ≤ N) {mu : ℝ} (hmu : 0 < mu)
    {P : ServerPair N → ℝ} (hP : IsProbDist P) (q : ℕ) :
    (∃ L : ℝ, L ≤ 1 ∧
      Tendsto (fun lam : ℝ ↦
        cocTailProb N lam mu (uniformPolicy N) q / cocTailProb N lam mu P q)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) ∧
      alphaCoeff N (uniformPolicy N) q / alphaCoeff N P q ≤ 1 := by
  have hle : alphaCoeff N (uniformPolicy N) q / alphaCoeff N P q ≤ 1 :=
    (div_le_one (alphaCoeff_pos hP q)).mpr (alphaCoeff_uniformPolicy_le hP q)
  exact ⟨⟨alphaCoeff N (uniformPolicy N) q / alphaCoeff N P q, hle,
    tendsto_cocTailProb_ratio hmu (isProbDist_uniformPolicy hN) hP q⟩, hle⟩

/-- Light-traffic optimality of classical uniform power-of-two sampling for $q \le 9$: for
$N \ge 2$, $\mu > 0$, any edge selection probability distribution $P$, and $q \le 9$, the tail
ratio `cocTailProb N lam mu (uniformPolicy N) q / cocTailProb N lam mu P q` converges as
$\lambda \downarrow 0$ to a limit $L \le 1$, with
$\alpha_q(\mathrm{uniformPolicy}\,N) / \alpha_q(P) \le 1$. -/
theorem light_traffic_uniform_dominance_le_nine {N : ℕ} (hN : 2 ≤ N) {mu : ℝ} (hmu : 0 < mu)
    {P : ServerPair N → ℝ} (hP : IsProbDist P) {q : ℕ} (hq : q ≤ 9) :
    (∃ L : ℝ, L ≤ 1 ∧
      Tendsto (fun lam : ℝ ↦
        cocTailProb N lam mu (uniformPolicy N) q / cocTailProb N lam mu P q)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) ∧
      alphaCoeff N (uniformPolicy N) q / alphaCoeff N P q ≤ 1 := by
  interval_cases q <;> exact light_traffic_uniform_dominance hN hmu hP _

end AlphaConvexityAndUniformMin


end Papers.arxiv_2111_05777
