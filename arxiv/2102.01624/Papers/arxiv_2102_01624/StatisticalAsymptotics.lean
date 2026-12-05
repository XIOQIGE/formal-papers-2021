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

public import Papers.arxiv_2102_01624.StatisticalMulticast

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Small-Outage Taylor Asymptotics and Large-Network Scaling (`arXiv:2102.01624v1`)

Small-outage Taylor asymptotics, distance-based pathloss and effective array-gain bounds, and
large-network scaling regimes for decoupled two-phase statistical multi-antenna multicasting
(`D2D-SMAM`), formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2102.01624».d2dSmamAsymptScale`,
  `Papers.«arxiv-2102.01624».d2dSmamAsymptEps1`,
  `Papers.«arxiv-2102.01624».d2dSmamApproxOutageRate`: small-outage Taylor scale factor,
  asymptotic first-phase outage parameter, and asymptotic multicast rate approximation
  $\tilde{r}$.
- `Papers.«arxiv-2102.01624».tendsto_d2dSmamOptEps1_zero`,
  `Papers.«arxiv-2102.01624».tendsto_d2dSmamOptEps1_div_asymptEps1`,
  `Papers.«arxiv-2102.01624».tendsto_halfDuplexRate_d2dSmamRate_div_approx`: exact
  $\epsilon \to 0^+$ convergence and asymptotic equivalence theorems for the optimal
  first-phase outage parameter and half-duplex multicast rate.
- `Papers.«arxiv-2102.01624».losPathloss_mem_Icc`,
  `Papers.«arxiv-2102.01624».nlosPathloss_mem_Icc`,
  `Papers.«arxiv-2102.01624».nlosPathloss_ge_two_mul_rmax`,
  `Papers.«arxiv-2102.01624».quadForm_d2dSmamCov_eq_sum`,
  `Papers.«arxiv-2102.01624».quadForm_d2dSmamCov_ge`: distance-based pathloss interval bounds
  and worst-case effective array-gain lower bound.
- `Papers.«arxiv-2102.01624».d2dSmamLowerBound`,
  `Papers.«arxiv-2102.01624».d2dSmamApproxOutageRate_ge`,
  `Papers.«arxiv-2102.01624».tendsto_d2dSmamLowerBound_fixedM`,
  `Papers.«arxiv-2102.01624».d2dSmamApproxOutageRate_pos_lower_and_upper_proportional`:
  analytic lower bound on $\tilde{r}$, fixed-$M$ large-$K$ convergence, and uniform positive
  lower and constant upper bounds in the proportional-$M$ regime ($M \le K \le cM$).

## Source correspondence

- Section 4.3, `main.tex:535-569` (`\eqref{eq:r_approx_taylor1}`–`\eqref{eq:r_lower}`):
  `d2dSmamAsymptScale`, `d2dSmamAsymptEps1`, `d2dSmamApproxOutageRate`,
  `tendsto_d2dSmamOptEps1_zero`, `tendsto_d2dSmamOptEps1_div_asymptEps1`,
  `tendsto_halfDuplexRate_d2dSmamRate_div_approx`, `losPathloss_mem_Icc`,
  `nlosPathloss_mem_Icc`, `nlosPathloss_ge_two_mul_rmax`, `quadForm_d2dSmamCov_eq_sum`,
  `quadForm_d2dSmamCov_ge`, `d2dSmamLowerBound`, `d2dSmamApproxOutageRate_ge`,
  `tendsto_d2dSmamLowerBound_fixedM`,
  `d2dSmamApproxOutageRate_pos_lower_and_upper_proportional`.

## Formalization notes

- In `\eqref{eq:r_lower}` (`main.tex:559`) and the subsequent large-$K$ limit (`main.tex:563-566`),
  the pre-logarithmic factor `1 / 2` from `\eqref{eq:r_approx_taylor1}` (`halfDuplexRate`) is
  omitted; `d2dSmamLowerBound` restores `halfDuplexRate`.
- In `main.tex:565-568`, treating $\bar{\gamma}_{\mathcal{U}}$ as independent of $M$ when
  $M = K / c$ leads to a claimed $\log_2(1 + \sqrt{K})$ growth rate. Since
  $\bar{\gamma}_{\mathcal{U}} \ge M R_{\min}^{\alpha/2}$ scales linearly with $M$,
  `d2dSmamApproxOutageRate_pos_lower_and_upper_proportional` proves that the asymptotic rate
  $\tilde{r}$ satisfies both a uniform positive lower bound and a uniform constant upper bound
  independent of $(K, M)$.
  Counterexamples to the unedited bounds and scaling claims are proved in
  `Papers/arxiv-2102.01624/ErrataAsymptotics.lean`.
-/

public section

open Filter Set
open scoped BigOperators ComplexConjugate InnerProductSpace Topology

namespace Papers.arxiv_2102_01624

/-! ### 1. Small-Outage Taylor Asymptotics -/

section SmallOutageTaylor

/-- Small-outage asymptotic scale sum
$\sum_{k \in \mathcal{K}} \big(\gamma_k \mathbf{a}_k^{\mathrm{H}} \mathbf{\Gamma} \mathbf{a}_k
\sum_{j \in \mathcal{K} \setminus \{k\}} \gamma_{jk} \xi_j\big)^{-1}$. -/
noncomputable def d2dSmamAsymptScale {K : ℕ} (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, 1 / (γ k * aGa k * ∑ j ∈ Finset.univ.erase k, γd2d j k * ξ j)

/-- Definitional unfolding of `d2dSmamAsymptScale`. -/
theorem d2dSmamAsymptScale_def {K : ℕ} (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) :
    d2dSmamAsymptScale γ aGa γd2d ξ =
      ∑ k : Fin K, 1 / (γ k * aGa k * ∑ j ∈ Finset.univ.erase k, γd2d j k * ξ j) := by
  rfl

private lemma erase_nonempty_of_one_lt {K : ℕ} (hK : 1 < K) (k : Fin K) :
    (Finset.univ.erase k).Nonempty := by
  rw [Finset.erase_nonempty (Finset.mem_univ k), Finset.univ_nontrivial_iff]
  exact Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hK)

/-- Strict positivity of `d2dSmamAsymptScale` when `1 < K` and all channel gains and D2D SNRs
are strictly positive. -/
theorem d2dSmamAsymptScale_pos {K : ℕ} (hK : 1 < K) {γ aGa : Fin K → ℝ}
    (hγ : ∀ k, 0 < γ k) (ha : ∀ k, 0 < aGa k)
    {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → 0 < γd2d j k)
    {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j) :
    0 < d2dSmamAsymptScale γ aGa γd2d ξ := by
  rw [d2dSmamAsymptScale_def]
  refine Finset.sum_pos (fun k _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hden : 0 < ∑ j ∈ Finset.univ.erase k, γd2d j k * ξ j :=
    Finset.sum_pos (fun j hj ↦ mul_pos (hγd2d j k (Finset.mem_erase.mp hj).1) (hξ j))
      (erase_nonempty_of_one_lt hK k)
  exact one_div_pos.mpr (mul_pos (mul_pos (hγ k) (ha k)) hden)

/-- Small-outage Taylor approximation to the optimal first-phase outage parameter
$\epsilon_1$. -/
noncomputable def d2dSmamAsymptEps1 {K M : ℕ} (ξ₀ ε : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (u : Fin M ↪ Fin K) : ℝ :=
  1 - Real.exp (-(d2dSmamNorm γ u ^ 2 / ((M : ℝ) * ξ₀)) *
    Real.sqrt (Real.log (1 / (1 - ε)) / ((1 / ξ₀) * d2dSmamAsymptScale γ aGa γd2d ξ)))

/-- Definitional unfolding of `d2dSmamAsymptEps1`. -/
theorem d2dSmamAsymptEps1_def {K M : ℕ} (ξ₀ ε : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (u : Fin M ↪ Fin K) :
    d2dSmamAsymptEps1 ξ₀ ε γ aGa γd2d ξ u =
      1 - Real.exp (-(d2dSmamNorm γ u ^ 2 / ((M : ℝ) * ξ₀)) *
        Real.sqrt (Real.log (1 / (1 - ε)) /
          ((1 / ξ₀) * d2dSmamAsymptScale γ aGa γd2d ξ))) := by
  rfl

/-- Algebraic simplification of `d2dSmamAsymptEps1` absorbing `1 / ξ₀` inside the square root
for `0 < ξ₀`. -/
theorem d2dSmamAsymptEps1_eq {K M : ℕ} {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) (ε : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (u : Fin M ↪ Fin K) :
    d2dSmamAsymptEps1 ξ₀ ε γ aGa γd2d ξ u =
      1 - Real.exp (-(d2dSmamNorm γ u ^ 2 / (M : ℝ)) *
        Real.sqrt (Real.log (1 / (1 - ε)) / (ξ₀ * d2dSmamAsymptScale γ aGa γd2d ξ))) := by
  rw [d2dSmamAsymptEps1_def]
  have hsqrt :
      (1 / ξ₀) * Real.sqrt (Real.log (1 / (1 - ε)) /
          ((1 / ξ₀) * d2dSmamAsymptScale γ aGa γd2d ξ)) =
        Real.sqrt (Real.log (1 / (1 - ε)) / (ξ₀ * d2dSmamAsymptScale γ aGa γd2d ξ)) := by
    calc (1 / ξ₀) * Real.sqrt (Real.log (1 / (1 - ε)) /
            ((1 / ξ₀) * d2dSmamAsymptScale γ aGa γd2d ξ))
        = Real.sqrt ((1 / ξ₀) ^ 2) * Real.sqrt (Real.log (1 / (1 - ε)) /
            ((1 / ξ₀) * d2dSmamAsymptScale γ aGa γd2d ξ)) := by
          rw [Real.sqrt_sq (one_div_pos.mpr hξ₀).le]
      _ = Real.sqrt ((1 / ξ₀) ^ 2 * (Real.log (1 / (1 - ε)) /
            ((1 / ξ₀) * d2dSmamAsymptScale γ aGa γd2d ξ))) :=
          (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt (Real.log (1 / (1 - ε)) / (ξ₀ * d2dSmamAsymptScale γ aGa γd2d ξ)) := by
          congr 1; field_simp [hξ₀.ne']
  have harg :
      -(d2dSmamNorm γ u ^ 2 / ((M : ℝ) * ξ₀)) *
          Real.sqrt (Real.log (1 / (1 - ε)) /
            ((1 / ξ₀) * d2dSmamAsymptScale γ aGa γd2d ξ)) =
        -(d2dSmamNorm γ u ^ 2 / (M : ℝ)) *
          Real.sqrt (Real.log (1 / (1 - ε)) / (ξ₀ * d2dSmamAsymptScale γ aGa γd2d ξ)) := by
    calc -(d2dSmamNorm γ u ^ 2 / ((M : ℝ) * ξ₀)) *
            Real.sqrt (Real.log (1 / (1 - ε)) /
              ((1 / ξ₀) * d2dSmamAsymptScale γ aGa γd2d ξ))
        = -(d2dSmamNorm γ u ^ 2 / (M : ℝ)) * ((1 / ξ₀) *
            Real.sqrt (Real.log (1 / (1 - ε)) /
              ((1 / ξ₀) * d2dSmamAsymptScale γ aGa γd2d ξ))) := by ring
      _ = _ := by rw [hsqrt]
  rw [harg]

/-- Small-outage asymptotic half-duplex multicast rate approximation $\tilde{r}$. -/
noncomputable def d2dSmamApproxOutageRate {K : ℕ} (ξ₀ ε : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) : ℝ :=
  halfDuplexRate (Real.logb 2 (1 + Real.sqrt
    (ξ₀ * Real.log (1 / (1 - ε)) / d2dSmamAsymptScale γ aGa γd2d ξ)))

/-- Definitional unfolding of `d2dSmamApproxOutageRate`. -/
theorem d2dSmamApproxOutageRate_def {K : ℕ} (ξ₀ ε : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) :
    d2dSmamApproxOutageRate ξ₀ ε γ aGa γd2d ξ =
      halfDuplexRate (Real.logb 2 (1 + Real.sqrt
        (ξ₀ * Real.log (1 / (1 - ε)) / d2dSmamAsymptScale γ aGa γd2d ξ))) := by
  rfl

private lemma tendsto_one_sub_exp_neg_div :
    Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t)) / t) (𝓝[≠] 0) (𝓝 1) := by
  have h0 : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp t - 1)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Real.exp_zero] using (Real.hasDerivAt_exp 0).tendsto_slope_zero
  have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        simpa only [neg_zero] using
          ((continuous_neg : Continuous fun t : ℝ ↦ -t).tendsto 0).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact neg_ne_zero.mpr ht)
  refine (h0.comp hneg).congr fun t ↦ ?_
  dsimp only [Function.comp_def]
  rw [inv_neg]
  ring

private lemma tendsto_log_one_add_div :
    Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) (𝓝[≠] 0) (𝓝 1) := by
  have h0 : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.log (1 + t) - Real.log 1)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto_slope_zero
  refine h0.congr fun t ↦ ?_
  rw [Real.log_one, sub_zero, div_eq_inv_mul]

private lemma tendsto_log_one_div_one_sub :
    Tendsto (fun ε : ℝ ↦ Real.log (1 / (1 - ε))) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun ε : ℝ ↦ Real.log (1 / (1 - ε))) 0 := by
    refine ContinuousAt.log ?_ (by norm_num)
    exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma d2dSmamOutageLHS_pos {K : ℕ} (hK : 1 < K) {ξ₀ x : ℝ}
    (hξ₀ : 0 < ξ₀) (hx : 0 < x)
    {γ aGa : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (ha : ∀ k, 0 < aGa k)
    {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → 0 < γd2d j k)
    {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j) :
    0 < d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ x := by
  rw [d2dSmamOutageLHS_def]
  refine mul_pos hx (Finset.sum_pos (fun k _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
  have hexp : Real.exp (-x / (ξ₀ * γ k * aGa k)) < 1 := by
    rw [Real.exp_lt_one_iff, neg_div, neg_lt_zero]
    exact div_pos hx (mul_pos (mul_pos hξ₀ (hγ k)) (ha k))
  have hden : 0 < ∑ j ∈ Finset.univ.erase k,
      Real.exp (-x / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j :=
    Finset.sum_pos (fun j hj ↦ mul_pos
      (mul_pos (Real.exp_pos _) (hγd2d j k (Finset.mem_erase.mp hj).1)) (hξ j))
      (erase_nonempty_of_one_lt hK k)
  exact div_pos (sub_pos.mpr hexp) hden

private lemma tendsto_d2dSmamOutageLHS_div_sq {K : ℕ} (hK : 1 < K) {ξ₀ : ℝ}
    (hξ₀ : 0 < ξ₀) {γ aGa : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (ha : ∀ k, 0 < aGa k)
    {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → 0 < γd2d j k)
    {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j) :
    Tendsto (fun x ↦ d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ x / x ^ 2) (𝓝[≠] 0)
      (𝓝 ((1 / ξ₀) * d2dSmamAsymptScale γ aGa γd2d ξ)) := by
  have hsum_lim :
      Tendsto (fun x : ℝ ↦ ∑ k : Fin K, ((1 - Real.exp (-x / (ξ₀ * γ k * aGa k))) / x) /
          ∑ j ∈ Finset.univ.erase k, Real.exp (-x / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j)
        (𝓝[≠] 0)
        (𝓝 (∑ k : Fin K, (1 / (ξ₀ * γ k * aGa k)) /
          ∑ j ∈ Finset.univ.erase k, γd2d j k * ξ j)) := by
    refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
    have hck : 0 < ξ₀ * γ k * aGa k := mul_pos (mul_pos hξ₀ (hγ k)) (ha k)
    have hscaled0 : Tendsto (fun x : ℝ ↦ x / (ξ₀ * γ k * aGa k)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [zero_div] using (continuous_id.tendsto (0 : ℝ)).div_const (ξ₀ * γ k * aGa k)
    have hscaled : Tendsto (fun x : ℝ ↦ x / (ξ₀ * γ k * aGa k)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hscaled0.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with x hx; exact div_ne_zero hx hck.ne')
    have hnum :
        Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x / (ξ₀ * γ k * aGa k))) / x) (𝓝[≠] 0)
          (𝓝 (1 / (ξ₀ * γ k * aGa k))) := by
      have h1 := (tendsto_const_nhds (x := 1 / (ξ₀ * γ k * aGa k))).mul
        (tendsto_one_sub_exp_neg_div.comp hscaled)
      rw [mul_one] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : x ≠ 0 := hx
      dsimp only [Function.comp_def]
      rw [neg_div]
      field_simp [hx', hξ₀.ne', (hγ k).ne', (ha k).ne']
    have hden_cont :
        ContinuousAt (fun x : ℝ ↦ ∑ j ∈ Finset.univ.erase k,
          Real.exp (-x / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j) 0 := by fun_prop
    have hden_lim :
        Tendsto (fun x : ℝ ↦ ∑ j ∈ Finset.univ.erase k,
            Real.exp (-x / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j)
          (𝓝[≠] 0) (𝓝 (∑ j ∈ Finset.univ.erase k, γd2d j k * ξ j)) := by
      simpa using hden_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hden0 : (∑ j ∈ Finset.univ.erase k, γd2d j k * ξ j) ≠ 0 :=
      (Finset.sum_pos (fun j hj ↦ mul_pos (hγd2d j k (Finset.mem_erase.mp hj).1) (hξ j))
        (erase_nonempty_of_one_lt hK k)).ne'
    exact hnum.div hden_lim hden0
  have hsum_eq :
      (∑ k : Fin K, (1 / (ξ₀ * γ k * aGa k)) / ∑ j ∈ Finset.univ.erase k, γd2d j k * ξ j) =
        (1 / ξ₀) * d2dSmamAsymptScale γ aGa γd2d ξ := by
    rw [d2dSmamAsymptScale_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [hξ₀.ne']
  rw [hsum_eq] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [d2dSmamOutageLHS_def, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hx' : x ≠ 0 := hx
  field_simp [hx']

private lemma tendsto_d2dSmamOptX_zero {K M : ℕ} [NeZero M] (hK : 1 < K)
    {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) {γ aGa : Fin K → ℝ} (hγ : ∀ k, 0 < γ k)
    (ha : ∀ k, 0 < aGa k) {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → 0 < γd2d j k)
    {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j) (u : Fin M ↪ Fin K) :
    Tendsto
      (fun ε ↦ (2 : ℝ) ^ d2dSmamRate ξ₀ (d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u) γ u - 1)
      (𝓝[>] 0) (𝓝[>] 0) := by
  let xFn : ℝ → ℝ :=
    fun ε ↦ (2 : ℝ) ^ d2dSmamRate ξ₀ (d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u) γ u - 1
  have hx_pos : ∀ᶠ ε in 𝓝[>] 0, xFn ε ∈ Ioi 0 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    have hspec := d2dSmamOptEps1_spec hK hξ₀ hε.1 hε.2 hγ ha hγd2d hξ u
    have hr := d2dSmamRate_pos hξ₀ hspec.1.1 hspec.1.2 fun m ↦ hγ (u m)
    exact sub_pos.mpr (Real.one_lt_rpow (by norm_num) hr)
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ hx_pos
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hLHS_pos := d2dSmamOutageLHS_pos hK hξ₀ hδ hγ ha hγd2d hξ
  have hlog_lt : ∀ᶠ ε in 𝓝[>] 0, Real.log (1 / (1 - ε)) < d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ δ :=
    tendsto_log_one_div_one_sub.eventually (gt_mem_nhds hLHS_pos)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ), hlog_lt] with ε hε hlt
  have hspec := d2dSmamOptEps1_spec hK hξ₀ hε.1 hε.2 hγ ha hγd2d hξ u
  have hr := d2dSmamRate_pos hξ₀ hspec.1.1 hspec.1.2 fun m ↦ hγ (u m)
  have hx_pos' : 0 < xFn ε := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hr)
  have hx_lt_δ : xFn ε < δ := by
    by_contra hge
    push Not at hge
    have hle := (strictMonoOn_d2dSmamOutageLHS hK hξ₀ hγ ha hγd2d hξ).monotoneOn hδ hx_pos' hge
    have heq : d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ (xFn ε) = Real.log (1 / (1 - ε)) := hspec.2.1
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos']
  exact hx_lt_δ

private lemma d2dSmamOptEps1_eq_one_sub_exp {K M : ℕ} [NeZero M] (hK : 1 < K)
    {ξ₀ ε : ℝ} (hξ₀ : 0 < ξ₀) (hε0 : 0 < ε) (hε1 : ε < 1)
    {γ aGa : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (ha : ∀ k, 0 < aGa k)
    {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → 0 < γd2d j k)
    {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j) (u : Fin M ↪ Fin K) :
    d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u =
      1 - Real.exp (-((d2dSmamNorm γ u ^ 2 / ((M : ℝ) * ξ₀)) *
        ((2 : ℝ) ^ d2dSmamRate ξ₀ (d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u) γ u - 1))) := by
  have hspec := d2dSmamOptEps1_spec hK hξ₀ hε0 hε1 hγ ha hγd2d hξ u
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hν : 0 < d2dSmamNorm γ u := d2dSmamNorm_pos fun m ↦ hγ (u m)
  have h2r := two_rpow_d2dSmamRate_sub_one hξ₀.le hspec.1.1.le hspec.1.2 γ u
  have hlog :
      Real.log (1 / (1 - d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u)) =
        (d2dSmamNorm γ u ^ 2 / ((M : ℝ) * ξ₀)) *
          ((2 : ℝ) ^ d2dSmamRate ξ₀ (d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u) γ u - 1) := by
    rw [h2r]
    field_simp [hξ₀.ne', hM.ne', hν.ne']
  have h1m_pos : 0 < 1 - d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u := sub_pos.mpr hspec.1.2
  rw [one_div, Real.log_inv] at hlog
  have hexp :
      1 - d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u =
        Real.exp (-((d2dSmamNorm γ u ^ 2 / ((M : ℝ) * ξ₀)) *
          ((2 : ℝ) ^ d2dSmamRate ξ₀ (d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u) γ u - 1))) := by
    rw [← Real.exp_log h1m_pos, neg_eq_iff_eq_neg.mp hlog]
  linarith

/-- As the target joint outage `ε → 0⁺`, the optimal first-phase outage parameter
`d2dSmamOptEps1` converges to `0`. -/
theorem tendsto_d2dSmamOptEps1_zero {K M : ℕ} [NeZero M] (hK : 1 < K)
    {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) {γ aGa : Fin K → ℝ} (hγ : ∀ k, 0 < γ k)
    (ha : ∀ k, 0 < aGa k) {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → 0 < γd2d j k)
    {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j) (u : Fin M ↪ Fin K) :
    Tendsto (fun ε ↦ d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u) (𝓝[>] 0) (𝓝 0) := by
  have hx := (tendsto_d2dSmamOptX_zero hK hξ₀ hγ ha hγd2d hξ u).mono_right nhdsWithin_le_nhds
  have hmul :
      Tendsto (fun ε ↦ -((d2dSmamNorm γ u ^ 2 / ((M : ℝ) * ξ₀)) *
        ((2 : ℝ) ^ d2dSmamRate ξ₀ (d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u) γ u - 1)))
        (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hx).neg
  have hexp :
      Tendsto (fun ε ↦ Real.exp (-((d2dSmamNorm γ u ^ 2 / ((M : ℝ) * ξ₀)) *
        ((2 : ℝ) ^ d2dSmamRate ξ₀ (d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u) γ u - 1))))
        (𝓝[>] 0) (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp hmul
  have hlim :
      Tendsto (fun ε ↦ 1 - Real.exp (-((d2dSmamNorm γ u ^ 2 / ((M : ℝ) * ξ₀)) *
        ((2 : ℝ) ^ d2dSmamRate ξ₀ (d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u) γ u - 1))))
        (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  exact (d2dSmamOptEps1_eq_one_sub_exp hK hξ₀ hε.1 hε.2 hγ ha hγd2d hξ u).symm

private lemma tendsto_d2dSmamOptX_div_approxX {K M : ℕ} [NeZero M] (hK : 1 < K)
    {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) {γ aGa : Fin K → ℝ} (hγ : ∀ k, 0 < γ k)
    (ha : ∀ k, 0 < aGa k) {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → 0 < γd2d j k)
    {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j) (u : Fin M ↪ Fin K) :
    Tendsto
      (fun ε ↦ ((2 : ℝ) ^ d2dSmamRate ξ₀ (d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u) γ u - 1) /
        Real.sqrt (ξ₀ * Real.log (1 / (1 - ε)) / d2dSmamAsymptScale γ aGa γd2d ξ))
      (𝓝[>] 0) (𝓝 1) := by
  let S := d2dSmamAsymptScale γ aGa γd2d ξ
  have hS : 0 < S := d2dSmamAsymptScale_pos hK hγ ha hγd2d hξ
  let xFn : ℝ → ℝ :=
    fun ε ↦ (2 : ℝ) ^ d2dSmamRate ξ₀ (d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u) γ u - 1
  let txFn : ℝ → ℝ := fun ε ↦ Real.sqrt (ξ₀ * Real.log (1 / (1 - ε)) / S)
  have hx_tend : Tendsto xFn (𝓝[>] 0) (𝓝[≠] 0) :=
    (tendsto_d2dSmamOptX_zero hK hξ₀ hγ ha hγd2d hξ u).mono_right
      (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)
  have hsq : Tendsto (fun ε ↦ (txFn ε / xFn ε) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have hmul := (tendsto_const_nhds (x := ξ₀ / S)).mul
      ((tendsto_d2dSmamOutageLHS_div_sq hK hξ₀ hγ ha hγd2d hξ).comp hx_tend)
    have h1 : (ξ₀ / S) * ((1 / ξ₀) * S) = 1 := by field_simp [hξ₀.ne', hS.ne']
    rw [h1] at hmul
    refine hmul.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    have hspec := d2dSmamOptEps1_spec hK hξ₀ hε.1 hε.2 hγ ha hγd2d hξ u
    have hr := d2dSmamRate_pos hξ₀ hspec.1.1 hspec.1.2 fun m ↦ hγ (u m)
    have hx_pos : 0 < xFn ε := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hr)
    have hdiv : 1 < 1 / (1 - ε) := (one_lt_div (sub_pos.mpr hε.2)).mpr (by linarith [hε.1])
    have hlog_pos : 0 < Real.log (1 / (1 - ε)) := Real.log_pos hdiv
    have htx_sq : txFn ε ^ 2 = ξ₀ * Real.log (1 / (1 - ε)) / S :=
      Real.sq_sqrt (div_pos (mul_pos hξ₀ hlog_pos) hS).le
    have hspec21 : d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ (xFn ε) = Real.log (1 / (1 - ε)) := hspec.2.1
    change (ξ₀ / S) * (d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ (xFn ε) / xFn ε ^ 2) =
      (txFn ε / xFn ε) ^ 2
    rw [div_pow, htx_sq, hspec21]
    field_simp [hS.ne', hx_pos.ne']
  have htx_div_x : Tendsto (fun ε ↦ txFn ε / xFn ε) (𝓝[>] 0) (𝓝 1) := by
    have hsqrt := hsq.sqrt
    rw [Real.sqrt_one] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    have hspec := d2dSmamOptEps1_spec hK hξ₀ hε.1 hε.2 hγ ha hγd2d hξ u
    have hr := d2dSmamRate_pos hξ₀ hspec.1.1 hspec.1.2 fun m ↦ hγ (u m)
    have hx_pos : 0 < xFn ε := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hr)
    exact Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hx_pos.le)
  simpa only [inv_one] using (htx_div_x.inv₀ one_ne_zero).congr fun _ ↦ inv_div _ _

private lemma tendsto_approxX_nhdsGT {K : ℕ} (hK : 1 < K) {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀)
    {γ aGa : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (ha : ∀ k, 0 < aGa k)
    {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → 0 < γd2d j k)
    {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j) :
    Tendsto
      (fun ε ↦ Real.sqrt (ξ₀ * Real.log (1 / (1 - ε)) / d2dSmamAsymptScale γ aGa γd2d ξ))
      (𝓝[>] 0) (𝓝[>] 0) := by
  have hS := d2dSmamAsymptScale_pos hK hγ ha hγd2d hξ
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hlim :
        Tendsto (fun ε ↦ ξ₀ * Real.log (1 / (1 - ε)) / d2dSmamAsymptScale γ aGa γd2d ξ)
          (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, zero_div] using
        ((tendsto_const_nhds (x := ξ₀)).mul tendsto_log_one_div_one_sub).div_const
          (d2dSmamAsymptScale γ aGa γd2d ξ)
    simpa only [Real.sqrt_zero] using hlim.sqrt
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    have hdiv : 1 < 1 / (1 - ε) := (one_lt_div (sub_pos.mpr hε.2)).mpr (by linarith [hε.1])
    have hlog_pos := Real.log_pos hdiv
    exact Real.sqrt_pos.mpr (div_pos (mul_pos hξ₀ hlog_pos) hS)

/-- As `ε → 0⁺`, `d2dSmamOptEps1` is asymptotically equivalent to `d2dSmamAsymptEps1`
(their ratio tends to `1`). -/
theorem tendsto_d2dSmamOptEps1_div_asymptEps1 {K M : ℕ} [NeZero M] (hK : 1 < K)
    {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) {γ aGa : Fin K → ℝ} (hγ : ∀ k, 0 < γ k)
    (ha : ∀ k, 0 < aGa k) {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → 0 < γd2d j k)
    {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j) (u : Fin M ↪ Fin K) :
    Tendsto
      (fun ε ↦ d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u / d2dSmamAsymptEps1 ξ₀ ε γ aGa γd2d ξ u)
      (𝓝[>] 0) (𝓝 1) := by
  let c : ℝ := d2dSmamNorm γ u ^ 2 / ((M : ℝ) * ξ₀)
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hν : 0 < d2dSmamNorm γ u := d2dSmamNorm_pos fun m ↦ hγ (u m)
  have hc : 0 < c := div_pos (sq_pos_of_pos hν) (mul_pos hM hξ₀)
  let xFn : ℝ → ℝ :=
    fun ε ↦ (2 : ℝ) ^ d2dSmamRate ξ₀ (d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u) γ u - 1
  let txFn : ℝ → ℝ :=
    fun ε ↦ Real.sqrt (ξ₀ * Real.log (1 / (1 - ε)) / d2dSmamAsymptScale γ aGa γd2d ξ)
  have hcx : Tendsto (fun ε ↦ c * xFn ε) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [mul_zero] using (tendsto_const_nhds (x := c)).mul
        ((tendsto_d2dSmamOptX_zero hK hξ₀ hγ ha hγd2d hξ u).mono_right nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
      have hspec := d2dSmamOptEps1_spec hK hξ₀ hε.1 hε.2 hγ ha hγd2d hξ u
      have hr := d2dSmamRate_pos hξ₀ hspec.1.1 hspec.1.2 fun m ↦ hγ (u m)
      exact mul_ne_zero hc.ne' (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hr)).ne'
  have hctx : Tendsto (fun ε ↦ c * txFn ε) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [mul_zero] using (tendsto_const_nhds (x := c)).mul
        ((tendsto_approxX_nhdsGT hK hξ₀ hγ ha hγd2d hξ).mono_right nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
      have hS := d2dSmamAsymptScale_pos hK hγ ha hγd2d hξ
      have hdiv : 1 < 1 / (1 - ε) := (one_lt_div (sub_pos.mpr hε.2)).mpr (by linarith [hε.1])
      have hlog := Real.log_pos hdiv
      exact mul_ne_zero hc.ne' (Real.sqrt_pos.mpr (div_pos (mul_pos hξ₀ hlog) hS)).ne'
  have hprod :=
    ((tendsto_one_sub_exp_neg_div.comp hcx).div (tendsto_one_sub_exp_neg_div.comp hctx)
      one_ne_zero).mul (tendsto_d2dSmamOptX_div_approxX hK hξ₀ hγ ha hγd2d hξ u)
  rw [div_one, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  have hspec := d2dSmamOptEps1_spec hK hξ₀ hε.1 hε.2 hγ ha hγd2d hξ u
  have hr := d2dSmamRate_pos hξ₀ hspec.1.1 hspec.1.2 fun m ↦ hγ (u m)
  have hx_ne : xFn ε ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hr)).ne'
  have hS := d2dSmamAsymptScale_pos hK hγ ha hγd2d hξ
  have hdiv : 1 < 1 / (1 - ε) := (one_lt_div (sub_pos.mpr hε.2)).mpr (by linarith [hε.1])
  have hlog := Real.log_pos hdiv
  have htx_pos : 0 < txFn ε := Real.sqrt_pos.mpr (div_pos (mul_pos hξ₀ hlog) hS)
  have htx_ne : txFn ε ≠ 0 := htx_pos.ne'
  have heps_ne : 1 - Real.exp (-(c * txFn ε)) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hc htx_pos))).ne'
  have h1 : d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u = 1 - Real.exp (-(c * xFn ε)) :=
    d2dSmamOptEps1_eq_one_sub_exp hK hξ₀ hε.1 hε.2 hγ ha hγd2d hξ u
  have hsqrt_eq :
      Real.sqrt (Real.log (1 / (1 - ε)) / (ξ₀ * d2dSmamAsymptScale γ aGa γd2d ξ)) =
        txFn ε / ξ₀ := by
    calc Real.sqrt (Real.log (1 / (1 - ε)) / (ξ₀ * d2dSmamAsymptScale γ aGa γd2d ξ))
        = Real.sqrt ((1 / ξ₀) ^ 2 *
            (ξ₀ * Real.log (1 / (1 - ε)) / d2dSmamAsymptScale γ aGa γd2d ξ)) := by
          congr 1; field_simp [hξ₀.ne']
      _ = (1 / ξ₀) * txFn ε := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (one_div_pos.mpr hξ₀).le]
      _ = txFn ε / ξ₀ := one_div_mul_eq_div _ _
  have h_asympt_arg :
      -(d2dSmamNorm γ u ^ 2 / (M : ℝ)) *
          Real.sqrt (Real.log (1 / (1 - ε)) / (ξ₀ * d2dSmamAsymptScale γ aGa γd2d ξ)) =
        -(c * txFn ε) := by
    rw [hsqrt_eq]; dsimp only [c]; ring
  dsimp only [Function.comp_def, Pi.div_apply, Pi.mul_apply]
  conv_rhs => rw [h1, d2dSmamAsymptEps1_eq hξ₀, h_asympt_arg]
  dsimp only [xFn, txFn] at hx_ne htx_ne heps_ne ⊢
  field_simp [hc.ne', hx_ne, htx_ne, heps_ne]

/-- As `ε → 0⁺`, the half-duplex decoupled rate at optimal `ε₁(ε)` is asymptotically equivalent
to `d2dSmamApproxOutageRate` (their ratio tends to `1`). -/
theorem tendsto_halfDuplexRate_d2dSmamRate_div_approx {K M : ℕ} [NeZero M] (hK : 1 < K)
    {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) {γ aGa : Fin K → ℝ} (hγ : ∀ k, 0 < γ k)
    (ha : ∀ k, 0 < aGa k) {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → 0 < γd2d j k)
    {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j) (u : Fin M ↪ Fin K) :
    Tendsto (fun ε ↦
      halfDuplexRate (d2dSmamRate ξ₀ (d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u) γ u) /
        d2dSmamApproxOutageRate ξ₀ ε γ aGa γd2d ξ)
      (𝓝[>] 0) (𝓝 1) := by
  let xFn : ℝ → ℝ :=
    fun ε ↦ (2 : ℝ) ^ d2dSmamRate ξ₀ (d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u) γ u - 1
  let txFn : ℝ → ℝ :=
    fun ε ↦ Real.sqrt (ξ₀ * Real.log (1 / (1 - ε)) / d2dSmamAsymptScale γ aGa γd2d ξ)
  have hx_tend : Tendsto xFn (𝓝[>] 0) (𝓝[≠] 0) :=
    (tendsto_d2dSmamOptX_zero hK hξ₀ hγ ha hγd2d hξ u).mono_right
      (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)
  have htx_tend : Tendsto txFn (𝓝[>] 0) (𝓝[≠] 0) :=
    (tendsto_approxX_nhdsGT hK hξ₀ hγ ha hγd2d hξ).mono_right
      (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)
  have hprod :=
    ((tendsto_log_one_add_div.comp hx_tend).div (tendsto_log_one_add_div.comp htx_tend)
      one_ne_zero).mul (tendsto_d2dSmamOptX_div_approxX hK hξ₀ hγ ha hγd2d hξ u)
  rw [div_one, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  have hspec := d2dSmamOptEps1_spec hK hξ₀ hε.1 hε.2 hγ ha hγd2d hξ u
  have hr := d2dSmamRate_pos hξ₀ hspec.1.1 hspec.1.2 fun m ↦ hγ (u m)
  have hx_ne : xFn ε ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hr)).ne'
  have hS := d2dSmamAsymptScale_pos hK hγ ha hγd2d hξ
  have hdiv : 1 < 1 / (1 - ε) := (one_lt_div (sub_pos.mpr hε.2)).mpr (by linarith [hε.1])
  have hlog := Real.log_pos hdiv
  have htx_pos : 0 < txFn ε := Real.sqrt_pos.mpr (div_pos (mul_pos hξ₀ hlog) hS)
  have htx_ne : txFn ε ≠ 0 := htx_pos.ne'
  have hlog_tx_ne : Real.log (1 + txFn ε) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have h2r := two_rpow_d2dSmamRate_sub_one hξ₀.le hspec.1.1.le hspec.1.2 γ u
  have hrate_eq : d2dSmamRate ξ₀ (d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u) γ u =
      Real.logb 2 (1 + xFn ε) := by rw [d2dSmamRate_def, ← h2r]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  dsimp only [Function.comp_def, Pi.div_apply, Pi.mul_apply]
  conv_rhs =>
    rw [hrate_eq, d2dSmamApproxOutageRate_def, halfDuplexRate_def, halfDuplexRate_def,
      Real.logb, Real.logb]
  dsimp only [xFn, txFn] at hx_ne htx_ne hlog_tx_ne ⊢
  field_simp [hlog2, hx_ne, htx_ne, hlog_tx_ne]

end SmallOutageTaylor

/-! ### 2. Distance-Based Pathloss and Effective Array-Gain Bounds -/

section PathlossAndArrayGain

/-- Distance-based LoS channel gain `losPathloss α d` lies in `[Rmax ^ (-β), Rmin ^ (-α)]`
whenever `1 ≤ Rmin ≤ d ≤ Rmax` and `0 ≤ α ≤ β`. -/
theorem losPathloss_mem_Icc {Rmin Rmax d α β : ℝ}
    (hRmin : 1 ≤ Rmin) (hRd1 : Rmin ≤ d) (hRd2 : d ≤ Rmax)
    (hα : 0 ≤ α) (hαβ : α ≤ β) :
    losPathloss α d ∈ Icc (Rmax ^ (-β)) (Rmin ^ (-α)) := by
  have hd_pos : 0 < d := by linarith
  have hd1 : 1 ≤ d := hRmin.trans hRd1
  have hRmin_pos : 0 < Rmin := by linarith
  rw [losPathloss_def, ite_eq_right (not_le.mpr hd_pos)]
  refine ⟨?_, Real.rpow_le_rpow_of_nonpos hRmin_pos hRd1 (by linarith)⟩
  calc Rmax ^ (-β)
      ≤ d ^ (-β) := Real.rpow_le_rpow_of_nonpos hd_pos hRd2 (by linarith)
    _ ≤ d ^ (-α) := Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)

/-- Distance-based NLoS channel gain `nlosPathloss β d` lies in `[Rmax ^ (-β), Rmin ^ (-α)]`
whenever `1 ≤ Rmin ≤ d ≤ Rmax` and `0 ≤ α ≤ β`. -/
theorem nlosPathloss_mem_Icc {Rmin Rmax d α β : ℝ}
    (hRmin : 1 ≤ Rmin) (hRd1 : Rmin ≤ d) (hRd2 : d ≤ Rmax)
    (hα : 0 ≤ α) (hαβ : α ≤ β) :
    nlosPathloss β d ∈ Icc (Rmax ^ (-β)) (Rmin ^ (-α)) := by
  have hd_pos : 0 < d := by linarith
  have hd1 : 1 ≤ d := hRmin.trans hRd1
  have hRmin_pos : 0 < Rmin := by linarith
  rw [nlosPathloss_def, ite_eq_right (not_le.mpr hd_pos)]
  refine ⟨Real.rpow_le_rpow_of_nonpos hd_pos hRd2 (by linarith), ?_⟩
  calc d ^ (-β)
      ≤ d ^ (-α) := Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
    _ ≤ Rmin ^ (-α) := Real.rpow_le_rpow_of_nonpos hRmin_pos hRd1 (by linarith)

/-- Worst-case D2D pathloss lower bound `(2 * Rmax) ^ (-β)` for both LoS and NLoS links
satisfying `0 < d ≤ 2 * Rmax`, `1 ≤ 2 * Rmax`, and `0 ≤ α ≤ β`. -/
theorem nlosPathloss_ge_two_mul_rmax {Rmax d α β : ℝ}
    (hd0 : 0 < d) (hd : d ≤ 2 * Rmax) (hRmax : 1 ≤ 2 * Rmax)
    (hα : 0 ≤ α) (hαβ : α ≤ β) :
    (2 * Rmax) ^ (-β) ≤ losPathloss α d ∧ (2 * Rmax) ^ (-β) ≤ nlosPathloss β d := by
  rw [losPathloss_def, nlosPathloss_def, ite_eq_right (not_le.mpr hd0),
    ite_eq_right (not_le.mpr hd0)]
  refine ⟨?_, Real.rpow_le_rpow_of_nonpos hd0 hd (by linarith)⟩
  rcases le_or_gt d 1 with hd1 | hd1
  · calc (2 * Rmax) ^ (-β)
        ≤ (1 : ℝ) ^ (-β) := Real.rpow_le_rpow_of_nonpos (by norm_num) hRmax (by linarith)
      _ = (1 : ℝ) ^ (-α) := by simp
      _ ≤ d ^ (-α) := Real.rpow_le_rpow_of_nonpos hd0 hd1 (by linarith)
  · calc (2 * Rmax) ^ (-β)
        ≤ d ^ (-β) := Real.rpow_le_rpow_of_nonpos hd0 hd (by linarith)
      _ ≤ d ^ (-α) := Real.rpow_le_rpow_of_exponent_le hd1.le (by linarith)

/-- Exact weighted inner-product expansion of the effective array gain
`quadForm (d2dSmamCov a γ u) (a k)`. -/
theorem quadForm_d2dSmamCov_eq_sum {K M : ℕ}
    (a : Fin K → EuclideanSpace ℂ (Fin M)) (γ : Fin K → ℝ) (u : Fin M ↪ Fin K) (k : Fin K) :
    quadForm (d2dSmamCov a γ u) (a k) =
      (1 / ((M : ℝ) * d2dSmamNorm γ u)) *
        ∑ m : Fin M, (1 / Real.sqrt (γ (u m))) * ‖inner ℂ (a (u m)) (a k)‖ ^ 2 := by
  rw [d2dSmamCov_eq_sum_weight, quadForm_def, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [real_inner_smul_left, ← quadForm_def, quadForm_outerSelf, d2dSmamWeight_apply]
  ring

private lemma quadForm_ofIsHermitian_one {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) :
    quadForm (Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one) v = ‖v‖ ^ 2 := by
  rw [quadForm_eq_re_dotProduct, Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.one_mulVec]
  have hdot : (star v.ofLp ⬝ᵥ v.ofLp).re = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  exact hdot

private lemma rpow_half_le_inv_sqrt {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y ≤ x ^ (-a)) :
    x ^ (a / 2) ≤ 1 / Real.sqrt y := by
  have hsqrt_le : Real.sqrt y ≤ x ^ (-a / 2) := by
    calc Real.sqrt y ≤ Real.sqrt (x ^ (-a)) := Real.sqrt_le_sqrt h
      _ = (x ^ (-a)) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
      _ = x ^ (-a / 2) := by rw [← Real.rpow_mul hx.le]; ring_nf
  have hinv : x ^ (a / 2) = 1 / x ^ (-a / 2) := by
    rw [one_div, ← Real.rpow_neg hx.le]
    ring_nf
  rw [hinv]
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hy) hsqrt_le

private lemma inv_sqrt_le_rpow_half {x y a : ℝ} (hx : 0 < x) (_hy : 0 < y) (h : x ^ (-a) ≤ y) :
    1 / Real.sqrt y ≤ x ^ (a / 2) := by
  have hsqrt_ge : x ^ (-a / 2) ≤ Real.sqrt y := by
    calc x ^ (-a / 2) = (x ^ (-a)) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_mul hx.le]; ring_nf
      _ = Real.sqrt (x ^ (-a)) := (Real.sqrt_eq_rpow _).symm
      _ ≤ Real.sqrt y := Real.sqrt_le_sqrt h
  have hinv : 1 / x ^ (-a / 2) = x ^ (a / 2) := by
    rw [one_div, ← Real.rpow_neg hx.le]
    ring_nf
  rw [← hinv]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx _) hsqrt_ge

/-- Worst-case effective array-gain lower bound
`(M / d2dSmamNorm γ u) * Rmin ^ (α / 2) ≤ quadForm (d2dSmamCov a γ u) (a k)` for any user
`k : Fin K`. -/
theorem quadForm_d2dSmamCov_ge {K M : ℕ} (hM : 0 < M)
    {a : Fin K → EuclideanSpace ℂ (Fin M)} {γ : Fin K → ℝ} {u : Fin M ↪ Fin K}
    (ha_orth : IsOrthArrayFamily (fun m ↦ a (u m)))
    {k : Fin K} (ha_norm : ‖a k‖ ^ 2 = M)
    {Rmin α : ℝ} (hRmin : 0 < Rmin) (hγ : ∀ m, 0 < γ (u m) ∧ γ (u m) ≤ Rmin ^ (-α)) :
    ((M : ℝ) / d2dSmamNorm γ u) * Rmin ^ (α / 2) ≤ quadForm (d2dSmamCov a γ u) (a k) := by
  let _ : NeZero M := ⟨hM.ne'⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hν_pos : 0 < d2dSmamNorm γ u := d2dSmamNorm_pos fun m ↦ (hγ m).1
  have hsum_inner : ∑ m : Fin M, ‖inner ℂ (a (u m)) (a k)‖ ^ 2 = (M : ℝ) ^ 2 := by
    calc ∑ m : Fin M, ‖inner ℂ (a (u m)) (a k)‖ ^ 2
        = ∑ m : Fin M, quadForm (Matrix.HermFrobenius.outerSelf (a (u m))) (a k) :=
          Finset.sum_congr rfl fun m _ ↦ (quadForm_outerSelf _ _).symm
      _ = ⟪∑ m : Fin M, Matrix.HermFrobenius.outerSelf (a (u m)),
            Matrix.HermFrobenius.outerSelf (a k)⟫_ℝ := by simp_rw [quadForm_def, sum_inner]
      _ = ⟪(M : ℝ) • Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one,
            Matrix.HermFrobenius.outerSelf (a k)⟫_ℝ := by
          rw [(isOrthArrayFamily_iff _).mp ha_orth]
      _ = (M : ℝ) *
            quadForm (Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one) (a k) := by
          rw [real_inner_smul_left, ← quadForm_def]
      _ = (M : ℝ) ^ 2 := by rw [quadForm_ofIsHermitian_one, ha_norm, sq]
  rw [quadForm_d2dSmamCov_eq_sum]
  calc ((M : ℝ) / d2dSmamNorm γ u) * Rmin ^ (α / 2)
      = (1 / ((M : ℝ) * d2dSmamNorm γ u)) * (Rmin ^ (α / 2) * (M : ℝ) ^ 2) := by
        field_simp [hM_pos.ne', hν_pos.ne']
    _ = (1 / ((M : ℝ) * d2dSmamNorm γ u)) *
          ∑ m : Fin M, Rmin ^ (α / 2) * ‖inner ℂ (a (u m)) (a k)‖ ^ 2 := by
        rw [← Finset.mul_sum, hsum_inner]
    _ ≤ (1 / ((M : ℝ) * d2dSmamNorm γ u)) *
          ∑ m : Fin M, (1 / Real.sqrt (γ (u m))) * ‖inner ℂ (a (u m)) (a k)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
            (rpow_half_le_inv_sqrt hRmin (hγ m).1 (hγ m).2) (sq_nonneg _))
          (one_div_nonneg.mpr (mul_nonneg hM_pos.le hν_pos.le))

end PathlossAndArrayGain

/-! ### 3. Analytic Lower Bound and Large-Network Scaling -/

section LowerBoundAndScaling

/-- Explicit analytic lower bound on the small-outage asymptotic multicast rate
`d2dSmamApproxOutageRate` under distance-based pathloss bounds, including the half-duplex
`1 / 2` factor. -/
noncomputable def d2dSmamLowerBound (ξ₀ ξ_ue : ℝ) (K M : ℕ) (ε Rmin Rmax α β γ_U : ℝ) : ℝ :=
  halfDuplexRate (Real.logb 2 (1 + Real.sqrt
    ((ξ₀ * ξ_ue * ((K : ℝ) - 1) * (M : ℝ) * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2)) /
      (γ_U ^ 2 * (2 * Rmax) ^ β * Rmin ^ (α / 2) +
        2 ^ β * γ_U * Rmax ^ (2 * β) * ((K : ℝ) - (M : ℝ))))))

/-- Definitional unfolding of `d2dSmamLowerBound`. -/
theorem d2dSmamLowerBound_def (ξ₀ ξ_ue : ℝ) (K M : ℕ) (ε Rmin Rmax α β γ_U : ℝ) :
    d2dSmamLowerBound ξ₀ ξ_ue K M ε Rmin Rmax α β γ_U =
      halfDuplexRate (Real.logb 2 (1 + Real.sqrt
        ((ξ₀ * ξ_ue * ((K : ℝ) - 1) * (M : ℝ) * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2)) /
          (γ_U ^ 2 * (2 * Rmax) ^ β * Rmin ^ (α / 2) +
            2 ^ β * γ_U * Rmax ^ (2 * β) * ((K : ℝ) - (M : ℝ)))))) := by
  rfl

private lemma invSum_d2dSmamSet {K M : ℕ} [NeZero M]
    {a : Fin K → EuclideanSpace ℂ (Fin M)} {u : Fin M ↪ Fin K}
    (ha_orth : IsOrthArrayFamily (fun m ↦ a (u m)))
    {γ : Fin K → ℝ} (hγ : ∀ m, 0 < γ (u m)) :
    (∑ m : Fin M, 1 / (γ (u m) * quadForm (d2dSmamCov a γ u) (a (u m)))) =
      d2dSmamNorm γ u ^ 2 / (M : ℝ) := by
  rw [d2dSmamCov_def, d2dSmamNorm_def]
  exact orthArrayCov_invSum_eq ha_orth hγ

private lemma d2dSmamAsymptScale_le_explicit {K M : ℕ} [NeZero M] (hK : 1 < K)
    {a : Fin K → EuclideanSpace ℂ (Fin M)} {u : Fin M ↪ Fin K}
    (ha_orth : IsOrthArrayFamily (fun m ↦ a (u m))) (ha_norm : ∀ k, ‖a k‖ ^ 2 = M)
    {ξ_ue Rmin Rmax α β : ℝ} (hξ_ue : 0 < ξ_ue) (hRmin : 0 < Rmin) (hR : Rmin ≤ Rmax)
    {γ : Fin K → ℝ} (hγ : ∀ k, Rmax ^ (-β) ≤ γ k ∧ γ k ≤ Rmin ^ (-α))
    {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → (2 * Rmax) ^ (-β) ≤ γd2d j k) :
    d2dSmamAsymptScale γ (fun k ↦ quadForm (d2dSmamCov a γ u) (a k)) γd2d (fun _ ↦ ξ_ue) ≤
      (d2dSmamNorm γ u ^ 2 * (2 * Rmax) ^ β * Rmin ^ (α / 2) +
          2 ^ β * d2dSmamNorm γ u * Rmax ^ (2 * β) * ((K : ℝ) - (M : ℝ))) /
        (ξ_ue * ((K : ℝ) - 1) * (M : ℝ) * Rmin ^ (α / 2)) := by
  have hRmax : 0 < Rmax := hRmin.trans_le hR
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hγ_pos (k : Fin K) : 0 < γ k := (Real.rpow_pos_of_pos hRmax _).trans_le (hγ k).1
  have hν_pos : 0 < d2dSmamNorm γ u := d2dSmamNorm_pos fun m ↦ hγ_pos (u m)
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < K := Nat.one_lt_cast.mpr hK; linarith
  have hRα_pos : 0 < Rmin ^ (α / 2) := Real.rpow_pos_of_pos hRmin _
  have h2R_pos : 0 < (2 * Rmax) ^ β := Real.rpow_pos_of_pos (by linarith) _
  have hRβ_pos : 0 < Rmax ^ β := Real.rpow_pos_of_pos hRmax _
  let D : ℝ := ((K : ℝ) - 1) * (2 * Rmax) ^ (-β) * ξ_ue
  have hD_pos : 0 < D :=
    mul_pos (mul_pos hKm1_pos (Real.rpow_pos_of_pos (by linarith) _)) hξ_ue
  have hD_ge (k : Fin K) : D ≤ ∑ j ∈ Finset.univ.erase k, γd2d j k * ξ_ue := by
    have hcard : (Finset.univ.erase k).card = K - 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
    calc D = ∑ _j ∈ Finset.univ.erase k, (2 * Rmax) ^ (-β) * ξ_ue := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
          dsimp only [D]; ring
      _ ≤ ∑ j ∈ Finset.univ.erase k, γd2d j k * ξ_ue :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_right (hγd2d j k (Finset.mem_erase.mp hj).1) hξ_ue.le
  have hq_ge (k : Fin K) :
      ((M : ℝ) / d2dSmamNorm γ u) * Rmin ^ (α / 2) ≤
        quadForm (d2dSmamCov a γ u) (a k) :=
    quadForm_d2dSmamCov_ge (NeZero.pos M) ha_orth (ha_norm k) hRmin
      fun m ↦ ⟨hγ_pos (u m), (hγ (u m)).2⟩
  have hq_pos (k : Fin K) : 0 < quadForm (d2dSmamCov a γ u) (a k) :=
    (mul_pos (div_pos hM_pos hν_pos) hRα_pos).trans_le (hq_ge k)
  let f : Fin K → ℝ := fun k ↦
    1 / (γ k * quadForm (d2dSmamCov a γ u) (a k) *
      ∑ j ∈ Finset.univ.erase k, γd2d j k * ξ_ue)
  have hsplit : d2dSmamAsymptScale γ (fun k ↦ quadForm (d2dSmamCov a γ u) (a k)) γd2d
      (fun _ ↦ ξ_ue) = (∑ k ∈ d2dSmamSet u, f k) + ∑ k ∈ Finset.univ \ d2dSmamSet u, f k := by
    rw [d2dSmamAsymptScale_def]
    exact (Finset.sum_sdiff (Finset.subset_univ (d2dSmamSet u))).symm.trans (add_comm _ _)
  have hU_le : (∑ k ∈ d2dSmamSet u, f k) ≤ (d2dSmamNorm γ u ^ 2 / (M : ℝ)) / D := by
    calc (∑ k ∈ d2dSmamSet u, f k)
        = ∑ m : Fin M, f (u m) := by rw [d2dSmamSet_def, Finset.sum_map]
      _ ≤ ∑ m : Fin M, 1 / (γ (u m) * quadForm (d2dSmamCov a γ u) (a (u m)) * D) :=
          Finset.sum_le_sum fun m _ ↦ one_div_le_one_div_of_le
            (mul_pos (mul_pos (hγ_pos (u m)) (hq_pos (u m))) hD_pos)
            (mul_le_mul_of_nonneg_left (hD_ge (u m)) (mul_pos (hγ_pos (u m)) (hq_pos (u m))).le)
      _ = (∑ m : Fin M, 1 / (γ (u m) * quadForm (d2dSmamCov a γ u) (a (u m)))) / D := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun m _ ↦ (div_div _ _ _).symm
      _ = (d2dSmamNorm γ u ^ 2 / (M : ℝ)) / D := by
          rw [invSum_d2dSmamSet ha_orth fun m ↦ hγ_pos (u m)]
  have hUc_le :
      (∑ k ∈ Finset.univ \ d2dSmamSet u, f k) ≤
        ((K : ℝ) - (M : ℝ)) * (d2dSmamNorm γ u * Rmax ^ β / ((M : ℝ) * Rmin ^ (α / 2))) / D := by
    have hcard : (Finset.univ \ d2dSmamSet u).card = K - M := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, card_d2dSmamSet]
    have hM_le_K : M ≤ K := by simpa using Fintype.card_le_of_embedding u
    have hterm (k : Fin K) :
        f k ≤ (d2dSmamNorm γ u * Rmax ^ β / ((M : ℝ) * Rmin ^ (α / 2))) / D := by
      have h1 : (M : ℝ) * Rmin ^ (α / 2) / (d2dSmamNorm γ u * Rmax ^ β) ≤
          γ k * quadForm (d2dSmamCov a γ u) (a k) := by
        calc (M : ℝ) * Rmin ^ (α / 2) / (d2dSmamNorm γ u * Rmax ^ β)
            = Rmax ^ (-β) * (((M : ℝ) / d2dSmamNorm γ u) * Rmin ^ (α / 2)) := by
              rw [Real.rpow_neg hRmax.le]; field_simp [hν_pos.ne', hRβ_pos.ne']
          _ ≤ γ k * quadForm (d2dSmamCov a γ u) (a k) :=
              mul_le_mul (hγ k).1 (hq_ge k)
                (mul_pos (div_pos hM_pos hν_pos) hRα_pos).le (hγ_pos k).le
      have hLHS_pos : 0 < ((M : ℝ) * Rmin ^ (α / 2) / (d2dSmamNorm γ u * Rmax ^ β)) * D :=
        mul_pos (div_pos (mul_pos hM_pos hRα_pos) (mul_pos hν_pos hRβ_pos)) hD_pos
      calc f k ≤ 1 / (((M : ℝ) * Rmin ^ (α / 2) / (d2dSmamNorm γ u * Rmax ^ β)) * D) :=
            one_div_le_one_div_of_le hLHS_pos
              (mul_le_mul h1 (hD_ge k) hD_pos.le (mul_pos (hγ_pos k) (hq_pos k)).le)
        _ = (d2dSmamNorm γ u * Rmax ^ β / ((M : ℝ) * Rmin ^ (α / 2))) / D := by
            field_simp [hM_pos.ne', hRα_pos.ne', hν_pos.ne', hRβ_pos.ne', hD_pos.ne']
    calc (∑ k ∈ Finset.univ \ d2dSmamSet u, f k)
        ≤ ∑ _k ∈ Finset.univ \ d2dSmamSet u,
            (d2dSmamNorm γ u * Rmax ^ β / ((M : ℝ) * Rmin ^ (α / 2))) / D :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = ((K : ℝ) - (M : ℝ)) * (d2dSmamNorm γ u * Rmax ^ β / ((M : ℝ) * Rmin ^ (α / 2))) / D := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hM_le_K]; ring
  have hcomb :
      (d2dSmamNorm γ u ^ 2 / (M : ℝ)) / D +
          ((K : ℝ) - (M : ℝ)) * (d2dSmamNorm γ u * Rmax ^ β / ((M : ℝ) * Rmin ^ (α / 2))) / D =
        (d2dSmamNorm γ u ^ 2 * (2 * Rmax) ^ β * Rmin ^ (α / 2) +
            2 ^ β * d2dSmamNorm γ u * Rmax ^ (2 * β) * ((K : ℝ) - (M : ℝ))) /
          (ξ_ue * ((K : ℝ) - 1) * (M : ℝ) * Rmin ^ (α / 2)) := by
    have h2R_inv : (2 * Rmax) ^ (-β) = ((2 * Rmax) ^ β)⁻¹ := Real.rpow_neg (by linarith) _
    have h2R_mul : (2 * Rmax) ^ β = (2 : ℝ) ^ β * Rmax ^ β := Real.mul_rpow (by norm_num) hRmax.le
    have hR2β : Rmax ^ (2 * β) = Rmax ^ β * Rmax ^ β := by rw [two_mul, Real.rpow_add hRmax]
    dsimp only [D]
    rw [h2R_inv, hR2β, h2R_mul]
    field_simp [hM_pos.ne', hKm1_pos.ne', hξ_ue.ne', hRα_pos.ne', h2R_pos.ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) β).ne', hRβ_pos.ne']
  rw [hsplit]
  exact (add_le_add hU_le hUc_le).trans_eq hcomb

/-- Analytic lower bound `d2dSmamLowerBound ≤ d2dSmamApproxOutageRate` under worst-case
distance-based pathloss bounds and unit-norm steering vectors. -/
theorem d2dSmamApproxOutageRate_ge {K M : ℕ} [NeZero M] (hK : 1 < K)
    {a : Fin K → EuclideanSpace ℂ (Fin M)} {u : Fin M ↪ Fin K}
    (ha_orth : IsOrthArrayFamily (fun m ↦ a (u m))) (ha_norm : ∀ k, ‖a k‖ ^ 2 = M)
    {ξ₀ ξ_ue ε Rmin Rmax α β : ℝ}
    (hξ₀ : 0 < ξ₀) (hξ_ue : 0 < ξ_ue) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hRmin : 0 < Rmin) (hR : Rmin ≤ Rmax)
    {γ : Fin K → ℝ} (hγ : ∀ k, Rmax ^ (-β) ≤ γ k ∧ γ k ≤ Rmin ^ (-α))
    {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → (2 * Rmax) ^ (-β) ≤ γd2d j k) :
    d2dSmamLowerBound ξ₀ ξ_ue K M ε Rmin Rmax α β (d2dSmamNorm γ u) ≤
      d2dSmamApproxOutageRate ξ₀ ε γ (fun k ↦ quadForm (d2dSmamCov a γ u) (a k)) γd2d
        (fun _ ↦ ξ_ue) := by
  have hRmax : 0 < Rmax := hRmin.trans_le hR
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hγ_pos (k : Fin K) : 0 < γ k := (Real.rpow_pos_of_pos hRmax _).trans_le (hγ k).1
  have hq_pos (k : Fin K) : 0 < quadForm (d2dSmamCov a γ u) (a k) := by
    have hν := d2dSmamNorm_pos fun m ↦ hγ_pos (u m)
    exact (mul_pos (div_pos hM_pos hν) (Real.rpow_pos_of_pos hRmin _)).trans_le
      (quadForm_d2dSmamCov_ge (NeZero.pos M) ha_orth (ha_norm k) hRmin
        fun m ↦ ⟨hγ_pos (u m), (hγ (u m)).2⟩)
  have hγd2d_pos (j k : Fin K) (hjk : j ≠ k) : 0 < γd2d j k :=
    (Real.rpow_pos_of_pos (by linarith : 0 < 2 * Rmax) _).trans_le (hγd2d j k hjk)
  have hS_pos := d2dSmamAsymptScale_pos hK hγ_pos hq_pos hγd2d_pos fun _ ↦ hξ_ue
  have hS_le := d2dSmamAsymptScale_le_explicit hK ha_orth ha_norm hξ_ue hRmin hR hγ hγd2d
  have hdiv : 1 < 1 / (1 - ε) := (one_lt_div (sub_pos.mpr hε1)).mpr (by linarith)
  have hlog_pos := Real.log_pos hdiv
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < K := Nat.one_lt_cast.mpr hK; linarith
  have hRα_pos : 0 < Rmin ^ (α / 2) := Real.rpow_pos_of_pos hRmin _
  have hν_pos : 0 < d2dSmamNorm γ u := d2dSmamNorm_pos fun m ↦ hγ_pos (u m)
  have hM_le_K : M ≤ K := by simpa using Fintype.card_le_of_embedding u
  have hKmM_nonneg : 0 ≤ (K : ℝ) - (M : ℝ) := by
    have : (M : ℝ) ≤ K := Nat.cast_le.mpr hM_le_K; linarith
  have hden_pos :
      0 < d2dSmamNorm γ u ^ 2 * (2 * Rmax) ^ β * Rmin ^ (α / 2) +
        2 ^ β * d2dSmamNorm γ u * Rmax ^ (2 * β) * ((K : ℝ) - (M : ℝ)) := by
    have h1 := mul_pos (mul_pos (sq_pos_of_pos hν_pos)
      (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 2 * Rmax) β)) hRα_pos
    have h2 := mul_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) β).le
      hν_pos.le) (Real.rpow_pos_of_pos hRmax (2 * β)).le) hKmM_nonneg
    linarith
  have harg_le :
      (ξ₀ * ξ_ue * ((K : ℝ) - 1) * (M : ℝ) * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2)) /
          (d2dSmamNorm γ u ^ 2 * (2 * Rmax) ^ β * Rmin ^ (α / 2) +
            2 ^ β * d2dSmamNorm γ u * Rmax ^ (2 * β) * ((K : ℝ) - (M : ℝ))) ≤
        ξ₀ * Real.log (1 / (1 - ε)) /
          d2dSmamAsymptScale γ (fun k ↦ quadForm (d2dSmamCov a γ u) (a k)) γd2d
            (fun _ ↦ ξ_ue) := by
    have hdiv := div_le_div_of_nonneg_left (mul_pos hξ₀ hlog_pos).le hS_pos hS_le
    refine le_trans (le_of_eq ?_) hdiv
    field_simp [hden_pos.ne', hξ_ue.ne', hKm1_pos.ne', hM_pos.ne', hRα_pos.ne']
  rw [d2dSmamLowerBound_def, d2dSmamApproxOutageRate_def, halfDuplexRate_def, halfDuplexRate_def]
  refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) ?_ ?_) (by norm_num)
  · exact add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  · exact add_le_add_right (Real.sqrt_le_sqrt harg_le) 1

/-- Fixed-$M$ large-$K$ asymptotic limit of `d2dSmamLowerBound` as `K n → ∞`, converging to
a strictly positive constant independent of `K`. -/
theorem tendsto_d2dSmamLowerBound_fixedM {M : ℕ} (hM : 0 < M)
    {ξ₀ ξ_ue ε Rmin Rmax α β γ_U : ℝ}
    (hξ₀ : 0 < ξ₀) (hξ_ue : 0 < ξ_ue) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hRmin : 0 < Rmin) (hRmax : 0 < Rmax) (hγU : 0 < γ_U)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    let L := halfDuplexRate (Real.logb 2 (1 + Real.sqrt
      ((ξ₀ * ξ_ue * (M : ℝ) * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2)) /
        (2 ^ β * γ_U * Rmax ^ (2 * β)))))
    0 < L ∧ Tendsto (fun n ↦ d2dSmamLowerBound ξ₀ ξ_ue (K n) M ε Rmin Rmax α β γ_U)
      atTop (𝓝 L) := by
  extract_lets L
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hdiv : 1 < 1 / (1 - ε) := (one_lt_div (sub_pos.mpr hε1)).mpr (by linarith)
  have hlog_pos : 0 < Real.log (1 / (1 - ε)) := Real.log_pos hdiv
  have hnum_pos : 0 < ξ₀ * ξ_ue * (M : ℝ) * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2) :=
    mul_pos (mul_pos (mul_pos (mul_pos hξ₀ hξ_ue) hM_pos) hlog_pos)
      (Real.rpow_pos_of_pos hRmin _)
  have hden_pos : 0 < 2 ^ β * γ_U * Rmax ^ (2 * β) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hγU)
      (Real.rpow_pos_of_pos hRmax _)
  have hL_pos : 0 < L := by
    dsimp only [L]
    rw [halfDuplexRate_def]
    exact mul_pos (by norm_num) (Real.logb_pos (by norm_num)
      (by linarith [Real.sqrt_pos.mpr (div_pos hnum_pos hden_pos)]))
  have hKR : Tendsto (fun n ↦ (K n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hK
  have hnum :
      Tendsto (fun n ↦
          ξ₀ * ξ_ue * (1 - 1 / (K n : ℝ)) * (M : ℝ) * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2))
        atTop (𝓝 (ξ₀ * ξ_ue * (M : ℝ) * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2))) := by
    have h1 : Tendsto (fun n ↦ 1 - (1 : ℝ) / (K n : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hKR)
    simpa only [mul_one] using
      ((((tendsto_const_nhds (x := ξ₀ * ξ_ue)).mul h1).mul
        (tendsto_const_nhds (x := (M : ℝ)))).mul
        (tendsto_const_nhds (x := Real.log (1 / (1 - ε))))).mul
        (tendsto_const_nhds (x := Rmin ^ (α / 2)))
  have hden :
      Tendsto (fun n ↦
          (γ_U ^ 2 * (2 * Rmax) ^ β * Rmin ^ (α / 2)) / (K n : ℝ) +
            2 ^ β * γ_U * Rmax ^ (2 * β) * (1 - (M : ℝ) / (K n : ℝ)))
        atTop (𝓝 (2 ^ β * γ_U * Rmax ^ (2 * β))) := by
    have h1 : Tendsto (fun n ↦ (γ_U ^ 2 * (2 * Rmax) ^ β * Rmin ^ (α / 2)) / (K n : ℝ))
        atTop (𝓝 0) :=
      (tendsto_const_nhds (x := γ_U ^ 2 * (2 * Rmax) ^ β * Rmin ^ (α / 2))).div_atTop hKR
    have h2 : Tendsto (fun n ↦ 1 - (M : ℝ) / (K n : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (M : ℝ))).div_atTop hKR)
    simpa only [zero_add, mul_one] using
      h1.add ((tendsto_const_nhds (x := 2 ^ β * γ_U * Rmax ^ (2 * β))).mul h2)
  have hquot' :
      Tendsto (fun n ↦
          (ξ₀ * ξ_ue * ((K n : ℝ) - 1) * (M : ℝ) * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2)) /
            (γ_U ^ 2 * (2 * Rmax) ^ β * Rmin ^ (α / 2) +
              2 ^ β * γ_U * Rmax ^ (2 * β) * ((K n : ℝ) - (M : ℝ))))
        atTop
        (𝓝 ((ξ₀ * ξ_ue * (M : ℝ) * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2)) /
          (2 ^ β * γ_U * Rmax ^ (2 * β)))) := by
    refine (hnum.div hden hden_pos.ne').congr' ?_
    filter_upwards [hKR.eventually_gt_atTop 0] with n hn
    have hnum_eq :
        ξ₀ * ξ_ue * (1 - 1 / (K n : ℝ)) * (M : ℝ) * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2) =
          (ξ₀ * ξ_ue * ((K n : ℝ) - 1) * (M : ℝ) * Real.log (1 / (1 - ε)) *
            Rmin ^ (α / 2)) / (K n : ℝ) := by
      field_simp [hn.ne']
    have hden_eq :
        (γ_U ^ 2 * (2 * Rmax) ^ β * Rmin ^ (α / 2)) / (K n : ℝ) +
            2 ^ β * γ_U * Rmax ^ (2 * β) * (1 - (M : ℝ) / (K n : ℝ)) =
          (γ_U ^ 2 * (2 * Rmax) ^ β * Rmin ^ (α / 2) +
            2 ^ β * γ_U * Rmax ^ (2 * β) * ((K n : ℝ) - (M : ℝ))) / (K n : ℝ) := by
      field_simp [hn.ne']
    dsimp only [Pi.div_apply]
    rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hn.ne']
  have harg_pos : 0 < 1 + Real.sqrt
      ((ξ₀ * ξ_ue * (M : ℝ) * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2)) /
        (2 ^ β * γ_U * Rmax ^ (2 * β))) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  have hlog_tend :
      Tendsto (fun n ↦ Real.logb 2 (1 + Real.sqrt
          ((ξ₀ * ξ_ue * ((K n : ℝ) - 1) * (M : ℝ) * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2)) /
            (γ_U ^ 2 * (2 * Rmax) ^ β * Rmin ^ (α / 2) +
              2 ^ β * γ_U * Rmax ^ (2 * β) * ((K n : ℝ) - (M : ℝ))))))
        atTop
        (𝓝 (Real.logb 2 (1 + Real.sqrt
          ((ξ₀ * ξ_ue * (M : ℝ) * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2)) /
            (2 ^ β * γ_U * Rmax ^ (2 * β)))))) := by
    simpa only [Real.logb] using
      (((tendsto_const_nhds (x := (1 : ℝ))).add hquot'.sqrt).log harg_pos.ne').div_const
        (Real.log 2)
  refine ⟨hL_pos, ?_⟩
  dsimp only [L]
  simpa only [d2dSmamLowerBound_def, halfDuplexRate_def] using
    (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hlog_tend

private lemma d2dSmamNorm_mem_Icc {K M : ℕ} {Rmin Rmax α β : ℝ}
    (hRmin : 0 < Rmin) (hRmax : 0 < Rmax)
    {γ : Fin K → ℝ} (hγ : ∀ k, Rmax ^ (-β) ≤ γ k ∧ γ k ≤ Rmin ^ (-α)) (u : Fin M ↪ Fin K) :
    (M : ℝ) * Rmin ^ (α / 2) ≤ d2dSmamNorm γ u ∧ d2dSmamNorm γ u ≤ (M : ℝ) * Rmax ^ (β / 2) := by
  have hγ_pos (k : Fin K) : 0 < γ k := (Real.rpow_pos_of_pos hRmax _).trans_le (hγ k).1
  rw [d2dSmamNorm_eq_sum]
  refine ⟨?_, ?_⟩
  · calc (M : ℝ) * Rmin ^ (α / 2) = ∑ _m : Fin M, Rmin ^ (α / 2) := by simp
      _ ≤ ∑ m : Fin M, 1 / Real.sqrt (γ (u m)) :=
          Finset.sum_le_sum fun m _ ↦ rpow_half_le_inv_sqrt hRmin (hγ_pos (u m)) (hγ (u m)).2
  · calc ∑ m : Fin M, 1 / Real.sqrt (γ (u m)) ≤ ∑ _m : Fin M, Rmax ^ (β / 2) :=
          Finset.sum_le_sum fun m _ ↦ inv_sqrt_le_rpow_half hRmax (hγ_pos (u m)) (hγ (u m)).1
      _ = (M : ℝ) * Rmax ^ (β / 2) := by simp

private lemma d2dSmamAsymptScale_ge_proportional {K M : ℕ} [NeZero M] (hK : 1 < K)
    {a : Fin K → EuclideanSpace ℂ (Fin M)} {u : Fin M ↪ Fin K}
    (ha_orth : IsOrthArrayFamily (fun m ↦ a (u m))) (ha_norm : ∀ k, ‖a k‖ ^ 2 = M)
    {ξ_ue Rmin Rmax α β c : ℝ} (hξ_ue : 0 < ξ_ue) (hRmin : 0 < Rmin) (hR : Rmin ≤ Rmax)
    (hc : 1 < c) (hKM : (K : ℝ) ≤ c * M)
    {γ : Fin K → ℝ} (hγ : ∀ k, Rmax ^ (-β) ≤ γ k ∧ γ k ≤ Rmin ^ (-α))
    {γd2d : Fin K → Fin K → ℝ}
    (hγd2d_lo : ∀ j k, j ≠ k → (2 * Rmax) ^ (-β) ≤ γd2d j k)
    (hγd2d_hi : ∀ j k, j ≠ k → γd2d j k ≤ (2 * Rmin) ^ (-α)) :
    2 ^ α * Rmin ^ (2 * α) / (c * ξ_ue) ≤
      d2dSmamAsymptScale γ (fun k ↦ quadForm (d2dSmamCov a γ u) (a k)) γd2d (fun _ ↦ ξ_ue) := by
  have hRmax : 0 < Rmax := hRmin.trans_le hR
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hγ_pos (k : Fin K) : 0 < γ k := (Real.rpow_pos_of_pos hRmax _).trans_le (hγ k).1
  have hν_pos : 0 < d2dSmamNorm γ u := d2dSmamNorm_pos fun m ↦ hγ_pos (u m)
  have hRα_pos : 0 < Rmin ^ (α / 2) := Real.rpow_pos_of_pos hRmin _
  have hq_pos (k : Fin K) : 0 < quadForm (d2dSmamCov a γ u) (a k) :=
    (mul_pos (div_pos hM_pos hν_pos) hRα_pos).trans_le
      (quadForm_d2dSmamCov_ge (NeZero.pos M) ha_orth (ha_norm k) hRmin
        fun m ↦ ⟨hγ_pos (u m), (hγ (u m)).2⟩)
  have hγd2d_pos (j k : Fin K) (hjk : j ≠ k) : 0 < γd2d j k :=
    (Real.rpow_pos_of_pos (by linarith : 0 < 2 * Rmax) _).trans_le (hγd2d_lo j k hjk)
  let f : Fin K → ℝ := fun k ↦
    1 / (γ k * quadForm (d2dSmamCov a γ u) (a k) *
      ∑ j ∈ Finset.univ.erase k, γd2d j k * ξ_ue)
  have hf_nonneg (k : Fin K) : 0 ≤ f k := by
    have hden : 0 < ∑ j ∈ Finset.univ.erase k, γd2d j k * ξ_ue :=
      Finset.sum_pos (fun j hj ↦ mul_pos (hγd2d_pos j k (Finset.mem_erase.mp hj).1) hξ_ue)
        (erase_nonempty_of_one_lt hK k)
    exact one_div_nonneg.mpr (mul_pos (mul_pos (hγ_pos k) (hq_pos k)) hden).le
  have hD_le (k : Fin K) :
      ∑ j ∈ Finset.univ.erase k, γd2d j k * ξ_ue ≤ (K : ℝ) * (2 * Rmin) ^ (-α) * ξ_ue := by
    have hcard : (Finset.univ.erase k).card = K - 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
    calc ∑ j ∈ Finset.univ.erase k, γd2d j k * ξ_ue
        ≤ ∑ _j ∈ Finset.univ.erase k, (2 * Rmin) ^ (-α) * ξ_ue :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_right (hγd2d_hi j k (Finset.mem_erase.mp hj).1) hξ_ue.le
      _ = ((K - 1 : ℕ) : ℝ) * ((2 * Rmin) ^ (-α) * ξ_ue) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (2 * Rmin) ^ (-α) * ξ_ue := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le K 1))
            (mul_pos (Real.rpow_pos_of_pos (by linarith) _) hξ_ue).le
  have hD_hi_pos : 0 < (K : ℝ) * (2 * Rmin) ^ (-α) * ξ_ue :=
    mul_pos (mul_pos hK_pos (Real.rpow_pos_of_pos (by linarith) _)) hξ_ue
  have hν_lo := (d2dSmamNorm_mem_Icc hRmin hRmax hγ u).1
  have hRα_sq : (Rmin ^ (α / 2)) ^ 2 = Rmin ^ α := by
    rw [← Real.rpow_natCast (Rmin ^ (α / 2)) 2, ← Real.rpow_mul hRmin.le]; norm_num
  have hR2α : Rmin ^ (2 * α) = Rmin ^ α * Rmin ^ α := by rw [two_mul, Real.rpow_add hRmin]
  have h2Rα_inv : (2 * Rmin) ^ (-α) = ((2 : ℝ) ^ α * Rmin ^ α)⁻¹ := by
    rw [Real.rpow_neg (by linarith : 0 ≤ 2 * Rmin), Real.mul_rpow (by norm_num) hRmin.le]
  have hc_le : 1 / c ≤ (M : ℝ) / (K : ℝ) := by
    rw [div_le_div_iff₀ (by linarith : 0 < c) hK_pos, one_mul, mul_comm]
    exact hKM
  have hsq : ((M : ℝ) * Rmin ^ (α / 2)) ^ 2 ≤ d2dSmamNorm γ u ^ 2 :=
    sq_le_sq' (by linarith [hν_pos, mul_pos hM_pos hRα_pos]) hν_lo
  calc 2 ^ α * Rmin ^ (2 * α) / (c * ξ_ue)
      = (1 / c) * (Rmin ^ α / ((2 * Rmin) ^ (-α) * ξ_ue)) := by
        rw [hR2α, h2Rα_inv]
        field_simp [hc.ne', hξ_ue.ne',
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) α).ne',
          (Real.rpow_pos_of_pos hRmin α).ne']
    _ ≤ ((M : ℝ) / (K : ℝ)) * (Rmin ^ α / ((2 * Rmin) ^ (-α) * ξ_ue)) :=
        mul_le_mul_of_nonneg_right hc_le
          (div_pos (Real.rpow_pos_of_pos hRmin _)
            (mul_pos (Real.rpow_pos_of_pos (by linarith) _) hξ_ue)).le
    _ = ((M : ℝ) * Rmin ^ α) / ((K : ℝ) * (2 * Rmin) ^ (-α) * ξ_ue) := by ring
    _ ≤ (d2dSmamNorm γ u ^ 2 / (M : ℝ)) / ((K : ℝ) * (2 * Rmin) ^ (-α) * ξ_ue) := by
        refine div_le_div_of_nonneg_right ?_ hD_hi_pos.le
        calc (M : ℝ) * Rmin ^ α = ((M : ℝ) * Rmin ^ (α / 2)) ^ 2 / (M : ℝ) := by
              rw [mul_pow, hRα_sq]; field_simp [hM_pos.ne']
          _ ≤ d2dSmamNorm γ u ^ 2 / (M : ℝ) := div_le_div_of_nonneg_right hsq hM_pos.le
    _ = ∑ m : Fin M, 1 / (γ (u m) * quadForm (d2dSmamCov a γ u) (a (u m)) *
          ((K : ℝ) * (2 * Rmin) ^ (-α) * ξ_ue)) := by
        rw [← invSum_d2dSmamSet ha_orth fun m ↦ hγ_pos (u m), Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ ↦ div_div _ _ _
    _ ≤ ∑ m : Fin M, f (u m) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hden_pos : 0 < ∑ j ∈ Finset.univ.erase (u m), γd2d j (u m) * ξ_ue :=
          Finset.sum_pos (fun j hj ↦ mul_pos (hγd2d_pos j (u m) (Finset.mem_erase.mp hj).1) hξ_ue)
            (erase_nonempty_of_one_lt hK (u m))
        exact one_div_le_one_div_of_le
          (mul_pos (mul_pos (hγ_pos (u m)) (hq_pos (u m))) hden_pos)
          (mul_le_mul_of_nonneg_left (hD_le (u m)) (mul_pos (hγ_pos (u m)) (hq_pos (u m))).le)
    _ = ∑ k ∈ d2dSmamSet u, f k := by rw [d2dSmamSet_def, Finset.sum_map]
    _ ≤ ∑ k : Fin K, f k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hf_nonneg k
    _ = d2dSmamAsymptScale γ (fun k ↦ quadForm (d2dSmamCov a γ u) (a k)) γd2d (fun _ ↦ ξ_ue) := by
        rw [d2dSmamAsymptScale_def]

/-- In the proportional-$M$ scaling regime (`M ≤ K ≤ c * M` with `1 < c`),
`d2dSmamApproxOutageRate` admits both a strictly positive uniform lower bound and a uniform
constant upper bound independent of `(K, M)`. -/
theorem d2dSmamApproxOutageRate_pos_lower_and_upper_proportional
    {K M : ℕ} [NeZero M] (hK : 1 < K)
    {a : Fin K → EuclideanSpace ℂ (Fin M)} {u : Fin M ↪ Fin K}
    (ha_orth : IsOrthArrayFamily (fun m ↦ a (u m))) (ha_norm : ∀ k, ‖a k‖ ^ 2 = M)
    {ξ₀ ξ_ue ε Rmin Rmax α β c : ℝ}
    (hξ₀ : 0 < ξ₀) (hξ_ue : 0 < ξ_ue) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hRmin : 0 < Rmin) (hR : Rmin ≤ Rmax) (hc : 1 < c) (hKM : (K : ℝ) ≤ c * M)
    {γ : Fin K → ℝ} (hγ : ∀ k, Rmax ^ (-β) ≤ γ k ∧ γ k ≤ Rmin ^ (-α))
    {γd2d : Fin K → Fin K → ℝ}
    (hγd2d_lo : ∀ j k, j ≠ k → (2 * Rmax) ^ (-β) ≤ γd2d j k)
    (hγd2d_hi : ∀ j k, j ≠ k → γd2d j k ≤ (2 * Rmin) ^ (-α)) :
    let lb := halfDuplexRate (Real.logb 2 (1 + Real.sqrt
      ((ξ₀ * ξ_ue * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2)) /
        (2 ^ (β + 1) * Rmax ^ (2 * β) * (Rmin ^ (α / 2) + (c - 1) * Rmax ^ (β / 2))))))
    let ub := halfDuplexRate (Real.logb 2 (1 + Real.sqrt
      (c * ξ₀ * ξ_ue * Real.log (1 / (1 - ε)) / (2 ^ α * Rmin ^ (2 * α)))))
    0 < lb ∧
      lb ≤ d2dSmamApproxOutageRate ξ₀ ε γ (fun k ↦ quadForm (d2dSmamCov a γ u) (a k)) γd2d
        (fun _ ↦ ξ_ue) ∧
      d2dSmamApproxOutageRate ξ₀ ε γ (fun k ↦ quadForm (d2dSmamCov a γ u) (a k)) γd2d
        (fun _ ↦ ξ_ue) ≤ ub := by
  extract_lets lb ub
  have hRmax : 0 < Rmax := hRmin.trans_le hR
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hγ_pos (k : Fin K) : 0 < γ k := (Real.rpow_pos_of_pos hRmax _).trans_le (hγ k).1
  have hν_pos : 0 < d2dSmamNorm γ u := d2dSmamNorm_pos fun m ↦ hγ_pos (u m)
  have hdiv : 1 < 1 / (1 - ε) := (one_lt_div (sub_pos.mpr hε1)).mpr (by linarith)
  have hlog_pos := Real.log_pos hdiv
  have hRα_pos : 0 < Rmin ^ (α / 2) := Real.rpow_pos_of_pos hRmin _
  have hRβ2_pos : 0 < Rmax ^ (β / 2) := Real.rpow_pos_of_pos hRmax _
  have h2Rβ_pos : 0 < (2 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) _
  have hR2β_pos : 0 < Rmax ^ (2 * β) := Real.rpow_pos_of_pos hRmax _
  have hM_le_K : M ≤ K := by simpa using Fintype.card_le_of_embedding u
  have hν_hi := (d2dSmamNorm_mem_Icc hRmin hRmax hγ u).2
  have hlb_den_pos :
      0 < 2 ^ (β + 1) * Rmax ^ (2 * β) * (Rmin ^ (α / 2) + (c - 1) * Rmax ^ (β / 2)) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hR2β_pos)
      (add_pos hRα_pos (mul_pos (sub_pos.mpr hc) hRβ2_pos))
  have hlb_pos : 0 < lb := by
    dsimp only [lb]; rw [halfDuplexRate_def]
    exact mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by
      linarith [Real.sqrt_pos.mpr
        (div_pos (mul_pos (mul_pos (mul_pos hξ₀ hξ_ue) hlog_pos) hRα_pos) hlb_den_pos)]))
  have hlb_le_lower :
      lb ≤ d2dSmamLowerBound ξ₀ ξ_ue K M ε Rmin Rmax α β (d2dSmamNorm γ u) := by
    have hKm1_ge : (M : ℝ) / 2 ≤ (K : ℝ) - 1 := by
      have h2K : (2 : ℝ) ≤ K := by exact_mod_cast hK
      have hMK : (M : ℝ) ≤ K := Nat.cast_le.mpr hM_le_K
      linarith
    have hKmM_nonneg : 0 ≤ (K : ℝ) - (M : ℝ) := by
      have hMK : (M : ℝ) ≤ K := Nat.cast_le.mpr hM_le_K
      linarith
    have hnum_ge :
        (M : ℝ) ^ 2 / 2 * (ξ₀ * ξ_ue * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2)) ≤
          ξ₀ * ξ_ue * ((K : ℝ) - 1) * (M : ℝ) * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2) := by
      have hprod_ge : (M : ℝ) ^ 2 / 2 ≤ ((K : ℝ) - 1) * (M : ℝ) := by
        calc (M : ℝ) ^ 2 / 2 = ((M : ℝ) / 2) * (M : ℝ) := by ring
          _ ≤ ((K : ℝ) - 1) * (M : ℝ) := mul_le_mul_of_nonneg_right hKm1_ge hM_pos.le
      calc (M : ℝ) ^ 2 / 2 * (ξ₀ * ξ_ue * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2))
          ≤ ((K : ℝ) - 1) * (M : ℝ) * (ξ₀ * ξ_ue * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2)) :=
            mul_le_mul_of_nonneg_right hprod_ge
              (mul_pos (mul_pos (mul_pos hξ₀ hξ_ue) hlog_pos) hRα_pos).le
        _ = _ := by ring
    have hsq_le : d2dSmamNorm γ u ^ 2 ≤ (M : ℝ) ^ 2 * Rmax ^ β := by
      calc d2dSmamNorm γ u ^ 2 ≤ ((M : ℝ) * Rmax ^ (β / 2)) ^ 2 :=
            sq_le_sq' (by linarith [hν_pos, mul_pos hM_pos hRβ2_pos]) hν_hi
        _ = (M : ℝ) ^ 2 * (Rmax ^ (β / 2)) ^ 2 := mul_pow _ _ _
        _ = (M : ℝ) ^ 2 * Rmax ^ β := by
            rw [← Real.rpow_natCast (Rmax ^ (β / 2)) 2, ← Real.rpow_mul hRmax.le]; norm_num
    have h2R_mul : (2 * Rmax) ^ β = (2 : ℝ) ^ β * Rmax ^ β := Real.mul_rpow (by norm_num) hRmax.le
    have hR2β : Rmax ^ (2 * β) = Rmax ^ β * Rmax ^ β := by rw [two_mul, Real.rpow_add hRmax]
    have hden_le :
        d2dSmamNorm γ u ^ 2 * (2 * Rmax) ^ β * Rmin ^ (α / 2) +
            2 ^ β * d2dSmamNorm γ u * Rmax ^ (2 * β) * ((K : ℝ) - (M : ℝ)) ≤
          (M : ℝ) ^ 2 * (2 ^ β * Rmax ^ (2 * β) * (Rmin ^ (α / 2) + (c - 1) * Rmax ^ (β / 2))) := by
      have hterm1 :
          d2dSmamNorm γ u ^ 2 * (2 * Rmax) ^ β * Rmin ^ (α / 2) ≤
            (M : ℝ) ^ 2 * (2 ^ β * Rmax ^ (2 * β) * Rmin ^ (α / 2)) := by
        calc d2dSmamNorm γ u ^ 2 * (2 * Rmax) ^ β * Rmin ^ (α / 2)
            ≤ ((M : ℝ) ^ 2 * Rmax ^ β) * (2 * Rmax) ^ β * Rmin ^ (α / 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hsq_le (Real.rpow_pos_of_pos (by linarith) _).le)
                hRα_pos.le
          _ = (M : ℝ) ^ 2 * (2 ^ β * Rmax ^ (2 * β) * Rmin ^ (α / 2)) := by
              rw [hR2β, h2R_mul]; ring
      have hterm2 :
          2 ^ β * d2dSmamNorm γ u * Rmax ^ (2 * β) * ((K : ℝ) - (M : ℝ)) ≤
            (M : ℝ) ^ 2 * (2 ^ β * Rmax ^ (2 * β) * ((c - 1) * Rmax ^ (β / 2))) := by
        calc 2 ^ β * d2dSmamNorm γ u * Rmax ^ (2 * β) * ((K : ℝ) - (M : ℝ))
            ≤ 2 ^ β * ((M : ℝ) * Rmax ^ (β / 2)) * Rmax ^ (2 * β) * ((c - 1) * (M : ℝ)) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hν_hi h2Rβ_pos.le)
                  hR2β_pos.le)
                (by linarith) hKmM_nonneg
                (mul_nonneg (mul_nonneg h2Rβ_pos.le (mul_pos hM_pos hRβ2_pos).le) hR2β_pos.le)
          _ = _ := by ring
      calc _ ≤ (M : ℝ) ^ 2 * (2 ^ β * Rmax ^ (2 * β) * Rmin ^ (α / 2)) +
              (M : ℝ) ^ 2 * (2 ^ β * Rmax ^ (2 * β) * ((c - 1) * Rmax ^ (β / 2))) :=
            add_le_add hterm1 hterm2
        _ = _ := by ring
    have hden_actual_pos :
        0 < d2dSmamNorm γ u ^ 2 * (2 * Rmax) ^ β * Rmin ^ (α / 2) +
          2 ^ β * d2dSmamNorm γ u * Rmax ^ (2 * β) * ((K : ℝ) - (M : ℝ)) := by
      have h1 := mul_pos (mul_pos (sq_pos_of_pos hν_pos)
        (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 2 * Rmax) β)) hRα_pos
      have h2 := mul_nonneg (mul_nonneg (mul_nonneg h2Rβ_pos.le hν_pos.le) hR2β_pos.le)
        hKmM_nonneg
      linarith
    have h2βp1 : (2 : ℝ) ^ (β + 1) = 2 * (2 : ℝ) ^ β := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm]
    have harg_le :
        (ξ₀ * ξ_ue * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2)) /
            (2 ^ (β + 1) * Rmax ^ (2 * β) * (Rmin ^ (α / 2) + (c - 1) * Rmax ^ (β / 2))) ≤
          (ξ₀ * ξ_ue * ((K : ℝ) - 1) * (M : ℝ) * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2)) /
            (d2dSmamNorm γ u ^ 2 * (2 * Rmax) ^ β * Rmin ^ (α / 2) +
              2 ^ β * d2dSmamNorm γ u * Rmax ^ (2 * β) * ((K : ℝ) - (M : ℝ))) := by
      have hnum_lhs_nonneg :
          0 ≤ (M : ℝ) ^ 2 / 2 * (ξ₀ * ξ_ue * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2)) :=
        mul_nonneg (div_nonneg (sq_pos_of_pos hM_pos).le (by norm_num))
          (mul_pos (mul_pos (mul_pos hξ₀ hξ_ue) hlog_pos) hRα_pos).le
      have hden_rhs_pos :
          0 < (M : ℝ) ^ 2 * (2 ^ β * Rmax ^ (2 * β) *
            (Rmin ^ (α / 2) + (c - 1) * Rmax ^ (β / 2))) :=
        mul_pos (sq_pos_of_pos hM_pos)
          (mul_pos (mul_pos h2Rβ_pos hR2β_pos)
            (add_pos hRα_pos (mul_pos (sub_pos.mpr hc) hRβ2_pos)))
      have hdiv := (div_le_div_of_nonneg_right hnum_ge hden_actual_pos.le).trans'
        (div_le_div_of_nonneg_left hnum_lhs_nonneg hden_actual_pos hden_le)
      refine le_trans (le_of_eq ?_) hdiv
      rw [h2βp1]
      field_simp [hM_pos.ne', hlb_den_pos.ne', hden_rhs_pos.ne']
    dsimp only [lb]
    rw [d2dSmamLowerBound_def, halfDuplexRate_def, halfDuplexRate_def]
    refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) ?_ ?_) (by norm_num)
    · exact add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
    · exact add_le_add_right (Real.sqrt_le_sqrt harg_le) 1
  have happrox_le_ub :
      d2dSmamApproxOutageRate ξ₀ ε γ (fun k ↦ quadForm (d2dSmamCov a γ u) (a k)) γd2d
          (fun _ ↦ ξ_ue) ≤ ub := by
    have hS_ge := d2dSmamAsymptScale_ge_proportional hK ha_orth ha_norm hξ_ue hRmin hR hc hKM
      hγ hγd2d_lo hγd2d_hi
    have hS_lo_pos : 0 < 2 ^ α * Rmin ^ (2 * α) / (c * ξ_ue) :=
      div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hRmin _))
        (mul_pos (by linarith) hξ_ue)
    have harg_le :
        ξ₀ * Real.log (1 / (1 - ε)) /
            d2dSmamAsymptScale γ (fun k ↦ quadForm (d2dSmamCov a γ u) (a k)) γd2d
              (fun _ ↦ ξ_ue) ≤
          c * ξ₀ * ξ_ue * Real.log (1 / (1 - ε)) / (2 ^ α * Rmin ^ (2 * α)) := by
      have hdiv := div_le_div_of_nonneg_left (mul_pos hξ₀ hlog_pos).le hS_lo_pos hS_ge
      refine hdiv.trans_eq ?_
      field_simp [hc.ne', hξ_ue.ne',
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) α).ne',
        (Real.rpow_pos_of_pos hRmin (2 * α)).ne']
    dsimp only [ub]
    rw [d2dSmamApproxOutageRate_def, halfDuplexRate_def, halfDuplexRate_def]
    refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) ?_ ?_) (by norm_num)
    · exact add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
    · exact add_le_add_right (Real.sqrt_le_sqrt harg_le) 1
  exact ⟨hlb_pos, hlb_le_lower.trans (d2dSmamApproxOutageRate_ge hK ha_orth ha_norm hξ₀ hξ_ue
    hε0 hε1 hRmin hR hγ hγd2d_lo), happrox_le_ub⟩

end LowerBoundAndScaling

end Papers.arxiv_2102_01624
