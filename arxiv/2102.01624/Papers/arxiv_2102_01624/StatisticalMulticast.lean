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

public import Papers.arxiv_2102_01624.SinglePhaseBaseline

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# D2D-Aided Statistical Multi-Antenna Multicasting and Asymptotic Scaling (`arXiv:2102.01624v1`)

Decoupled two-phase statistical multi-antenna multicasting (`D2D-SMAM`), small-outage Taylor
asymptotics, array-gain lower bounds, and large-network scaling regimes, formalized under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2102.01624».d2dSmamSet`, `Papers.«arxiv-2102.01624».d2dSmamNorm`,
  `Papers.«arxiv-2102.01624».d2dSmamWeight`, `Papers.«arxiv-2102.01624».d2dSmamCov`,
  `Papers.«arxiv-2102.01624».d2dSmamRate`: $M$-user orthogonal first-phase subset, normalization
  factor $\bar{\gamma}_{\mathcal{U}}$, optimal beamforming weights, closed-form transmit
  covariance, and decoupled first-phase multicast rate.
- `Papers.«arxiv-2102.01624».d2dSmamRate_eq_smamOutageRate`,
  `Papers.«arxiv-2102.01624».d2dSmamCov_isMinOn_phaseOne`,
  `Papers.«arxiv-2102.01624».d2dSmam_phaseOne_feasible`,
  `Papers.«arxiv-2102.01624».d2dSmam_optimality_phaseOne`: closed-form rate identity, feasibility,
  and global optimality of `(d2dSmamRate, d2dSmamCov)` for the decoupled first-phase problem.
- `Papers.«arxiv-2102.01624».d2dSmamOutageLHS`,
  `Papers.«arxiv-2102.01624».detJointSuccessProb_ge_iff_d2dSmamOutageLHS_le`,
  `Papers.«arxiv-2102.01624».existsUnique_d2dSmam_eps1`,
  `Papers.«arxiv-2102.01624».d2dSmamOptEps1`,
  `Papers.«arxiv-2102.01624».d2dSmamOptEps1_spec`: deterministic-equivalent two-phase outage LHS,
  exact equivalence with `detJointSuccessProb`, and unique root $\epsilon_1 \in (0, 1)$ achieving
  target outage $\epsilon \in (0, 1)$.

## Source correspondence

- Section 4.2 (`\eqref{eq:P00}`–`\eqref{eq:e1_deter}`, `\label{alg:A2}`): `d2dSmamSet`,
  `d2dSmamNorm`, `d2dSmamWeight`, `d2dSmamCov`, `d2dSmamRate`, `d2dSmamRate_eq_smamOutageRate`,
  `d2dSmamCov_isMinOn_phaseOne`, `d2dSmam_phaseOne_feasible`, `d2dSmam_optimality_phaseOne`,
  `d2dSmamOutageLHS`, `detJointSuccessProb_ge_iff_d2dSmamOutageLHS_le`,
  `existsUnique_d2dSmam_eps1`, `d2dSmamOptEps1`, `d2dSmamOptEps1_spec`.

## Formalization notes

In `\eqref{eq:e1_deter}`, the denominator exponential carries subscript $k$ instead of the
summation index $j$ from `\eqref{eq:pjoint2_K}`; `d2dSmamOutageLHS` uses the repaired index $j$.
See `Papers/arxiv-2102.01624/ErrataAsymptotics.lean` for a formal counterexample to the
unedited expression.
-/

public section

open Filter Set
open scoped BigOperators ComplexConjugate InnerProductSpace Topology

namespace Papers.arxiv_2102_01624

/-! ### 1. Decoupled Two-Phase Statistical Multicasting (`\eqref{eq:P00}`–`\eqref{eq:e1_deter}`) -/

section D2DSMAM

/-- Selected $M$-user first-phase subset $\mathcal{U} \subseteq \mathrm{Fin}\,K$ induced by an
injective user-selection map `u : Fin M ↪ Fin K`. -/
def d2dSmamSet {K M : ℕ} (u : Fin M ↪ Fin K) : Finset (Fin K) :=
  Finset.univ.map u

/-- Definitional unfolding of `d2dSmamSet`. -/
theorem d2dSmamSet_def {K M : ℕ} (u : Fin M ↪ Fin K) :
    d2dSmamSet u = Finset.univ.map u := by rfl

/-- Membership characterization for `d2dSmamSet`. -/
@[simp, grind =] theorem mem_d2dSmamSet_iff {K M : ℕ} (u : Fin M ↪ Fin K) (k : Fin K) :
    k ∈ d2dSmamSet u ↔ ∃ m : Fin M, u m = k := by
  simp [d2dSmamSet_def]

/-- Cardinality of `d2dSmamSet u` equals `M`. -/
@[simp] theorem card_d2dSmamSet {K M : ℕ} (u : Fin M ↪ Fin K) :
    (d2dSmamSet u).card = M := by
  simp [d2dSmamSet_def]

private lemma le_of_d2dSmamEmbedding {K M : ℕ} (u : Fin M ↪ Fin K) : M ≤ K := by
  simpa using Fintype.card_le_of_embedding u

/-- Equivalence between the subset orthogonality identity
$\sum_{k \in \mathcal{U}} \mathbf{a}_k \mathbf{a}_k^{\mathrm{H}} = M \mathbf{I}_M$ and
`IsOrthArrayFamily (fun m ↦ a (u m))`. -/
theorem sum_outerSelf_d2dSmamSet_iff_isOrthArrayFamily {K M : ℕ}
    (a : Fin K → EuclideanSpace ℂ (Fin M)) (u : Fin M ↪ Fin K) :
    ((∑ k ∈ d2dSmamSet u, Matrix.HermFrobenius.outerSelf (a k)) =
        (M : ℝ) • Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one) ↔
      IsOrthArrayFamily (fun m ↦ a (u m)) := by
  rw [d2dSmamSet_def, Finset.sum_map, isOrthArrayFamily_iff]

/-- Orthogonal-subset gain normalization factor
$\bar{\gamma}_{\mathcal{U}} = \sum_{m \in \mathrm{Fin}\,M} \frac{1}{\sqrt{\gamma_{u(m)}}}$. -/
noncomputable def d2dSmamNorm {K M : ℕ} (γ : Fin K → ℝ) (u : Fin M ↪ Fin K) : ℝ :=
  orthArrayNorm (fun m ↦ γ (u m))

/-- Definitional unfolding of `d2dSmamNorm`. -/
theorem d2dSmamNorm_def {K M : ℕ} (γ : Fin K → ℝ) (u : Fin M ↪ Fin K) :
    d2dSmamNorm γ u = orthArrayNorm (fun m ↦ γ (u m)) := by rfl

/-- Explicit sum representation of `d2dSmamNorm` over `Fin M`. -/
theorem d2dSmamNorm_eq_sum {K M : ℕ} (γ : Fin K → ℝ) (u : Fin M ↪ Fin K) :
    d2dSmamNorm γ u = ∑ m : Fin M, 1 / Real.sqrt (γ (u m)) := by
  rw [d2dSmamNorm_def, orthArrayNorm_def]

/-- Subset-sum representation of `d2dSmamNorm` over `d2dSmamSet u`. -/
theorem d2dSmamNorm_eq_sum_d2dSmamSet {K M : ℕ} (γ : Fin K → ℝ) (u : Fin M ↪ Fin K) :
    d2dSmamNorm γ u = ∑ k ∈ d2dSmamSet u, 1 / Real.sqrt (γ k) := by
  rw [d2dSmamSet_def, Finset.sum_map, d2dSmamNorm_eq_sum]

/-- Strict positivity of `d2dSmamNorm γ u` when `M ≥ 1` and `γ (u m) > 0`. -/
theorem d2dSmamNorm_pos {K M : ℕ} [NeZero M] {γ : Fin K → ℝ} {u : Fin M ↪ Fin K}
    (hγ : ∀ m, 0 < γ (u m)) : 0 < d2dSmamNorm γ u := by
  rw [d2dSmamNorm_eq_sum]
  exact Finset.sum_pos (fun m _ ↦ one_div_pos.mpr (Real.sqrt_pos.mpr (hγ m)))
    ⟨⟨0, NeZero.pos M⟩, Finset.mem_univ _⟩

/-- Optimal power-allocation weight
$w_m = \frac{1}{M \bar{\gamma}_{\mathcal{U}}} \frac{1}{\sqrt{\gamma_{u(m)}}}$ assigned to the
$m$-th selected user in `d2dSmamSet u`. -/
noncomputable def d2dSmamWeight {K M : ℕ} (γ : Fin K → ℝ) (u : Fin M ↪ Fin K)
    (m : Fin M) : ℝ :=
  (1 / ((M : ℝ) * d2dSmamNorm γ u)) * (1 / Real.sqrt (γ (u m)))

/-- Unapplied definitional unfolding of `d2dSmamWeight`. -/
theorem d2dSmamWeight_def {K M : ℕ} (γ : Fin K → ℝ) (u : Fin M ↪ Fin K) :
    d2dSmamWeight γ u =
      fun m ↦ (1 / ((M : ℝ) * d2dSmamNorm γ u)) * (1 / Real.sqrt (γ (u m))) := by rfl

/-- Evaluation of `d2dSmamWeight` at index `m`. -/
@[simp, grind =] theorem d2dSmamWeight_apply {K M : ℕ} (γ : Fin K → ℝ) (u : Fin M ↪ Fin K)
    (m : Fin M) :
    d2dSmamWeight γ u m =
      (1 / ((M : ℝ) * d2dSmamNorm γ u)) * (1 / Real.sqrt (γ (u m))) := by rfl

/-- Closed-form transmit covariance matrix
$\mathbf{\Gamma} = \sum_{j \in \mathcal{U}} w_j \mathbf{a}_j \mathbf{a}_j^{\mathrm{H}}$ for the
orthogonal subset `u`. -/
noncomputable def d2dSmamCov {K M : ℕ} (a : Fin K → EuclideanSpace ℂ (Fin M))
    (γ : Fin K → ℝ) (u : Fin M ↪ Fin K) : Matrix.HermFrobenius (Fin M) :=
  orthArrayCov (fun m ↦ a (u m)) (fun m ↦ γ (u m))

/-- Definitional unfolding of `d2dSmamCov`. -/
theorem d2dSmamCov_def {K M : ℕ} (a : Fin K → EuclideanSpace ℂ (Fin M))
    (γ : Fin K → ℝ) (u : Fin M ↪ Fin K) :
    d2dSmamCov a γ u = orthArrayCov (fun m ↦ a (u m)) (fun m ↦ γ (u m)) := by rfl

/-- Weighted rank-one outer-product decomposition of `d2dSmamCov`. -/
theorem d2dSmamCov_eq_sum_weight {K M : ℕ} (a : Fin K → EuclideanSpace ℂ (Fin M))
    (γ : Fin K → ℝ) (u : Fin M ↪ Fin K) :
    d2dSmamCov a γ u =
      ∑ m : Fin M, d2dSmamWeight γ u m • Matrix.HermFrobenius.outerSelf (a (u m)) := by
  rw [d2dSmamCov_def, orthArrayCov_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_smul, d2dSmamWeight_apply, d2dSmamNorm_def]

/-- Feasibility of `d2dSmamCov a γ u` in `transmitCovSet M`. -/
theorem isTransmitCov_d2dSmamCov {K M : ℕ} [NeZero M]
    {a : Fin K → EuclideanSpace ℂ (Fin M)} {γ : Fin K → ℝ} {u : Fin M ↪ Fin K}
    (ha : IsOrthArrayFamily (fun m ↦ a (u m))) (hγ : ∀ m, 0 < γ (u m)) :
    IsTransmitCov (d2dSmamCov a γ u) := by
  rw [d2dSmamCov_def]
  exact isTransmitCov_orthArrayCov ha hγ

/-- Unit trace identity `hermTrace (d2dSmamCov a γ u) = 1`. -/
theorem hermTrace_d2dSmamCov {K M : ℕ} [NeZero M]
    {a : Fin K → EuclideanSpace ℂ (Fin M)} {γ : Fin K → ℝ} {u : Fin M ↪ Fin K}
    (ha : IsOrthArrayFamily (fun m ↦ a (u m))) (hγ : ∀ m, 0 < γ (u m)) :
    hermTrace (d2dSmamCov a γ u) = 1 := by
  rw [d2dSmamCov_def]
  exact hermTrace_orthArrayCov ha hγ

/-- Closed-form decoupled first-phase multicast rate
$r(\epsilon_1) = \log_2\big(1 + \xi_0 \log\big(\frac{1}{1 - \epsilon_1}\big)
\frac{M}{\bar{\gamma}_{\mathcal{U}}^2}\big)$. -/
noncomputable def d2dSmamRate (ξ₀ ε₁ : ℝ) {K M : ℕ} (γ : Fin K → ℝ)
    (u : Fin M ↪ Fin K) : ℝ :=
  Real.logb 2 (1 + ξ₀ * Real.log (1 / (1 - ε₁)) * ((M : ℝ) / d2dSmamNorm γ u ^ 2))

/-- Definitional unfolding of `d2dSmamRate`. -/
theorem d2dSmamRate_def (ξ₀ ε₁ : ℝ) {K M : ℕ} (γ : Fin K → ℝ) (u : Fin M ↪ Fin K) :
    d2dSmamRate ξ₀ ε₁ γ u =
      Real.logb 2 (1 + ξ₀ * Real.log (1 / (1 - ε₁)) * ((M : ℝ) / d2dSmamNorm γ u ^ 2)) := by
  rfl

/-- Strict positivity of `d2dSmamRate ξ₀ ε₁ γ u` when `M ≥ 1`, `ξ₀ > 0`, `0 < ε₁ < 1`, and
`γ (u m) > 0`. -/
theorem d2dSmamRate_pos {K M : ℕ} [NeZero M] {ξ₀ ε₁ : ℝ} (hξ₀ : 0 < ξ₀)
    (hε0 : 0 < ε₁) (hε1 : ε₁ < 1) {γ : Fin K → ℝ} {u : Fin M ↪ Fin K}
    (hγ : ∀ m, 0 < γ (u m)) :
    0 < d2dSmamRate ξ₀ ε₁ γ u := by
  rw [d2dSmamRate_def]
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hν : 0 < d2dSmamNorm γ u := d2dSmamNorm_pos hγ
  have hdiv : 1 < 1 / (1 - ε₁) := (one_lt_div (sub_pos.mpr hε1)).mpr (by linarith)
  have hlog : 0 < Real.log (1 / (1 - ε₁)) := Real.log_pos hdiv
  have hprod : 0 < ξ₀ * Real.log (1 / (1 - ε₁)) * ((M : ℝ) / d2dSmamNorm γ u ^ 2) :=
    mul_pos (mul_pos hξ₀ hlog) (div_pos hM (sq_pos_of_pos hν))
  exact Real.logb_pos (by norm_num) (by linarith)

/-- Exact identity `2 ^ d2dSmamRate ξ₀ ε₁ γ u - 1 = ξ₀ * log(1 / (1 - ε₁)) * (M / γ̄_U ^ 2)`
for `0 ≤ ε₁ < 1` and `0 ≤ ξ₀`. -/
theorem two_rpow_d2dSmamRate_sub_one {K M : ℕ} {ξ₀ ε₁ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (hε0 : 0 ≤ ε₁) (hε1 : ε₁ < 1) (γ : Fin K → ℝ) (u : Fin M ↪ Fin K) :
    (2 : ℝ) ^ d2dSmamRate ξ₀ ε₁ γ u - 1 =
      ξ₀ * Real.log (1 / (1 - ε₁)) * ((M : ℝ) / d2dSmamNorm γ u ^ 2) := by
  rw [d2dSmamRate_def]
  have hlog : 0 ≤ Real.log (1 / (1 - ε₁)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr hε1)).mpr (by linarith))
  have hnonneg : 0 ≤ ξ₀ * Real.log (1 / (1 - ε₁)) * ((M : ℝ) / d2dSmamNorm γ u ^ 2) :=
    mul_nonneg (mul_nonneg hξ₀ hlog) (div_nonneg (Nat.cast_nonneg M) (sq_nonneg _))
  have hpos : 0 < 1 + ξ₀ * Real.log (1 / (1 - ε₁)) * ((M : ℝ) / d2dSmamNorm γ u ^ 2) := by
    linarith
  rw [Real.rpow_logb (by norm_num) (by norm_num) hpos]
  ring

/-- Equivalence between the closed-form rate `d2dSmamRate` and `smamOutageRate` evaluated at
`d2dSmamCov a γ u` over the orthogonal subset `u`. -/
theorem d2dSmamRate_eq_smamOutageRate {K M : ℕ} [NeZero M] (ξ₀ ε₁ : ℝ)
    {a : Fin K → EuclideanSpace ℂ (Fin M)} {γ : Fin K → ℝ} {u : Fin M ↪ Fin K}
    (ha : IsOrthArrayFamily (fun m ↦ a (u m))) (hγ : ∀ m, 0 < γ (u m)) :
    d2dSmamRate ξ₀ ε₁ γ u =
      smamOutageRate ξ₀ ε₁ (fun m ↦ γ (u m))
        (fun m ↦ quadForm (d2dSmamCov a γ u) (a (u m))) := by
  rw [d2dSmamRate_def, smamOutageRate_def, d2dSmamCov_def, orthArrayCov_invSum_eq ha hγ,
    d2dSmamNorm_def, inv_div]

/-- Global optimality of `d2dSmamCov a γ u` for minimizing
$\sum_{k \in \mathcal{U}} \frac{1}{\gamma_k \mathbf{a}_k^{\mathrm{H}} \mathbf{\Gamma}
\mathbf{a}_k}$ over feasible transmit covariances with positive quadratic gains on
`d2dSmamSet u`. -/
theorem d2dSmamCov_isMinOn_phaseOne {K M : ℕ} [NeZero M]
    {a : Fin K → EuclideanSpace ℂ (Fin M)} {γ : Fin K → ℝ} {u : Fin M ↪ Fin K}
    (ha : IsOrthArrayFamily (fun m ↦ a (u m))) (hγ : ∀ m, 0 < γ (u m))
    {Γ : Matrix.HermFrobenius (Fin M)} (hΓ : IsTransmitCov Γ)
    (hpos : ∀ k ∈ d2dSmamSet u, 0 < quadForm Γ (a k)) :
    (∑ k ∈ d2dSmamSet u, 1 / (γ k * quadForm (d2dSmamCov a γ u) (a k))) ≤
      ∑ k ∈ d2dSmamSet u, 1 / (γ k * quadForm Γ (a k)) := by
  rw [d2dSmamSet_def, Finset.sum_map, Finset.sum_map, d2dSmamCov_def]
  exact orthArrayCov_isMinOn ha hγ hΓ
    fun m ↦ hpos (u m) ((mem_d2dSmamSet_iff u (u m)).mpr ⟨m, rfl⟩)

/-- Feasibility and exact outage attainment of `(d2dSmamRate, d2dSmamCov)` for the decoupled
first-phase problem over `d2dSmamSet u`. -/
theorem d2dSmam_phaseOne_feasible {K M : ℕ} [NeZero M]
    {a : Fin K → EuclideanSpace ℂ (Fin M)} {γ : Fin K → ℝ} {u : Fin M ↪ Fin K}
    (ha : IsOrthArrayFamily (fun m ↦ a (u m))) (hγ : ∀ m, 0 < γ (u m))
    {ξ₀ ε₁ : ℝ} (hξ₀ : 0 < ξ₀) (hε0 : 0 < ε₁) (hε1 : ε₁ < 1) :
    0 < d2dSmamRate ξ₀ ε₁ γ u ∧
      IsTransmitCov (d2dSmamCov a γ u) ∧
      (∏ k ∈ d2dSmamSet u,
        statPhaseOneProb ξ₀ (γ k) (quadForm (d2dSmamCov a γ u) (a k))
          (d2dSmamRate ξ₀ ε₁ γ u)) = 1 - ε₁ := by
  have hr : 0 < d2dSmamRate ξ₀ ε₁ γ u := d2dSmamRate_pos hξ₀ hε0 hε1 hγ
  refine ⟨hr, isTransmitCov_d2dSmamCov ha hγ, ?_⟩
  rw [d2dSmamSet_def, Finset.prod_map]
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hν : 0 < d2dSmamNorm γ u := d2dSmamNorm_pos hγ
  have hq_pos (m : Fin M) : 0 < quadForm (d2dSmamCov a γ u) (a (u m)) := by
    rw [d2dSmamCov_def, quadForm_orthArrayCov ha hγ m]
    exact div_pos hM (mul_pos hν (Real.sqrt_pos.mpr (hγ m)))
  have hterm (m : Fin M) :
      statPhaseOneProb ξ₀ (γ (u m)) (quadForm (d2dSmamCov a γ u) (a (u m)))
        (d2dSmamRate ξ₀ ε₁ γ u) =
        Real.exp (-((2 ^ d2dSmamRate ξ₀ ε₁ γ u - 1) /
          (ξ₀ * γ (u m) * quadForm (d2dSmamCov a γ u) (a (u m))))) := by
    have hs : 0 < ξ₀ * γ (u m) * quadForm (d2dSmamCov a γ u) (a (u m)) :=
      mul_pos (mul_pos hξ₀ (hγ m)) (hq_pos m)
    rw [statPhaseOneProb_def, ite_eq_right (not_le.mpr hr), ite_eq_right (not_le.mpr hs)]
  simp_rw [hterm, ← Real.exp_sum]
  have hsum :
      (∑ m : Fin M, -(((2 : ℝ) ^ d2dSmamRate ξ₀ ε₁ γ u - 1) /
          (ξ₀ * γ (u m) * quadForm (d2dSmamCov a γ u) (a (u m))))) =
        -(((2 : ℝ) ^ d2dSmamRate ξ₀ ε₁ γ u - 1) / ξ₀ *
          ∑ m : Fin M, 1 / (γ (u m) * quadForm (d2dSmamCov a γ u) (a (u m)))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsum, d2dSmamCov_def, orthArrayCov_invSum_eq ha hγ, ← d2dSmamNorm_def,
    two_rpow_d2dSmamRate_sub_one hξ₀.le hε0.le hε1 γ u]
  have h1mε : 0 < 1 - ε₁ := sub_pos.mpr hε1
  have hexp_arg :
      -(ξ₀ * Real.log (1 / (1 - ε₁)) * ((M : ℝ) / d2dSmamNorm γ u ^ 2) / ξ₀ *
          (d2dSmamNorm γ u ^ 2 / (M : ℝ))) = Real.log (1 - ε₁) := by
    have hlog : Real.log (1 / (1 - ε₁)) = -Real.log (1 - ε₁) := by rw [one_div, Real.log_inv]
    rw [hlog]
    field_simp [hξ₀.ne', hM.ne', hν.ne']
  rw [hexp_arg, Real.exp_log h1mε]

/-- Global optimality of `(d2dSmamRate, d2dSmamCov)` for the decoupled first-phase outage
maximization problem over `d2dSmamSet u`. -/
theorem d2dSmam_optimality_phaseOne {K M : ℕ} [NeZero M]
    {a : Fin K → EuclideanSpace ℂ (Fin M)} {γ : Fin K → ℝ} {u : Fin M ↪ Fin K}
    (ha : IsOrthArrayFamily (fun m ↦ a (u m))) (hγ : ∀ m, 0 < γ (u m))
    {ξ₀ ε₁ r : ℝ} (hξ₀ : 0 < ξ₀) (hε0 : 0 ≤ ε₁) (hε1 : ε₁ < 1) (hr : 0 < r)
    {Γ : Matrix.HermFrobenius (Fin M)} (hΓ : IsTransmitCov Γ)
    (hout : 1 - ε₁ ≤ ∏ k ∈ d2dSmamSet u, statPhaseOneProb ξ₀ (γ k) (quadForm Γ (a k)) r) :
    r ≤ d2dSmamRate ξ₀ ε₁ γ u := by
  rw [d2dSmamSet_def, Finset.prod_map] at hout
  rw [d2dSmamRate_eq_smamOutageRate ξ₀ ε₁ ha hγ, d2dSmamCov_def]
  exact orthArrayCov_maximizes_smamOutageRate ha hγ hξ₀ hε0 hε1 hr hΓ hout

/-- Left-hand side
$x \sum_{k \in \mathcal{K}} \frac{1 - \exp(-x / (\xi_0 \gamma_k \mathbf{a}_k^{\mathrm{H}}
\mathbf{\Gamma} \mathbf{a}_k))}{\sum_{j \in \mathcal{K} \setminus \{k\}}
\exp(-x / (\xi_0 \gamma_j \mathbf{a}_j^{\mathrm{H}} \mathbf{\Gamma} \mathbf{a}_j))
\gamma_{jk} \xi_j}$
of the deterministic-equivalent two-phase outage equation evaluated at $x = 2^r - 1$. -/
noncomputable def d2dSmamOutageLHS {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (x : ℝ) : ℝ :=
  x * ∑ k : Fin K, (1 - Real.exp (-x / (ξ₀ * γ k * aGa k))) /
    (∑ j ∈ Finset.univ.erase k,
      Real.exp (-x / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j)

/-- Definitional unfolding of `d2dSmamOutageLHS`. -/
theorem d2dSmamOutageLHS_def {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (x : ℝ) :
    d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ x =
      x * ∑ k : Fin K, (1 - Real.exp (-x / (ξ₀ * γ k * aGa k))) /
        (∑ j ∈ Finset.univ.erase k,
          Real.exp (-x / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j) := by rfl

private lemma erase_nonempty_of_one_lt {K : ℕ} (hK : 1 < K) (k : Fin K) :
    (Finset.univ.erase k).Nonempty := by
  rw [Finset.erase_nonempty (Finset.mem_univ k), Finset.univ_nontrivial_iff]
  exact Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hK)

private lemma d2dSmam_denom_pos {K : ℕ} (hK : 1 < K) (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → 0 < γd2d j k)
    {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j) (x : ℝ) (k : Fin K) :
    0 < ∑ j ∈ Finset.univ.erase k, Real.exp (-x / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j :=
  Finset.sum_pos
    (fun j hj ↦ mul_pos (mul_pos (Real.exp_pos _) (hγd2d j k (Finset.mem_erase.mp hj).1)) (hξ j))
    (erase_nonempty_of_one_lt hK k)

/-- Exact equivalence between the deterministic-equivalent joint success constraint
$1 - \epsilon \le \bar{\mathrm{P}}_{\mathrm{J}}(r, \mathbf{\Gamma})$ and
`d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ (2 ^ r - 1) ≤ Real.log (1 / (1 - ε))` for any rate `r > 0`. -/
theorem detJointSuccessProb_ge_iff_d2dSmamOutageLHS_le_of_pos {K : ℕ} (hK : 1 < K)
    {ξ₀ ε r : ℝ} (hξ₀ : 0 < ξ₀) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hr : 0 < r)
    {γ aGa : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (ha : ∀ k, 0 < aGa k)
    {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → 0 < γd2d j k)
    {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j) :
    1 - ε ≤ detJointSuccessProb ξ₀ γ aGa γd2d ξ r ↔
      d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ ((2 : ℝ) ^ r - 1) ≤ Real.log (1 / (1 - ε)) := by
  let x : ℝ := (2 : ℝ) ^ r - 1
  have hx_pos : 0 < x := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hr)
  have hp1_eq (j : Fin K) :
      statPhaseOneProb ξ₀ (γ j) (aGa j) r = Real.exp (-x / (ξ₀ * γ j * aGa j)) := by
    have hs : 0 < ξ₀ * γ j * aGa j := mul_pos (mul_pos hξ₀ (hγ j)) (ha j)
    rw [statPhaseOneProb_def, ite_eq_right (not_le.mpr hr), ite_eq_right (not_le.mpr hs), neg_div]
  have hp1_lt_one (k : Fin K) : statPhaseOneProb ξ₀ (γ k) (aGa k) r < 1 := by
    rw [hp1_eq k, Real.exp_lt_one_iff]
    have hs : 0 < ξ₀ * γ k * aGa k := mul_pos (mul_pos hξ₀ (hγ k)) (ha k)
    rw [neg_div, neg_lt_zero]
    exact div_pos hx_pos hs
  have hdenom_pos (k : Fin K) :
      0 < ∑ j ∈ Finset.univ.erase k,
        statPhaseOneProb ξ₀ (γ j) (aGa j) r * γd2d j k * ξ j := by
    simp_rw [hp1_eq]
    exact d2dSmam_denom_pos hK ξ₀ γ aGa hγd2d hξ x k
  have hnot_bad :
      ¬ ∃ k : Fin K, statPhaseOneProb ξ₀ (γ k) (aGa k) r < 1 ∧
        (∑ j ∈ Finset.univ.erase k,
          statPhaseOneProb ξ₀ (γ j) (aGa j) r * γd2d j k * ξ j) ≤ 0 := by
    rintro ⟨k, _, hle⟩
    exact not_lt_of_ge hle (hdenom_pos k)
  have hdet_eq : detJointSuccessProb ξ₀ γ aGa γd2d ξ r =
      Real.exp (-d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ x) := by
    rw [detJointSuccessProb_def, ite_eq_right (not_le.mpr hr)]
    dsimp only
    rw [ite_eq_right hnot_bad, d2dSmamOutageLHS_def, Finset.mul_sum]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ite_eq_right (hp1_lt_one k).ne]
    simp_rw [hp1_eq]
    exact mul_div_assoc x _ _
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  rw [hdet_eq, ← Real.log_le_log_iff h1mε_pos (Real.exp_pos _), Real.log_exp, one_div,
    Real.log_inv]
  let _ := hε0
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact equivalence between `1 - ε ≤ detJointSuccessProb ξ₀ γ aGa γd2d ξ (d2dSmamRate ξ₀ ε₁ γ u)`
and
`d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ (2 ^ d2dSmamRate ξ₀ ε₁ γ u - 1) ≤ Real.log (1 / (1 - ε))`. -/
theorem detJointSuccessProb_ge_iff_d2dSmamOutageLHS_le {K M : ℕ} [NeZero M] (hK : 1 < K)
    {ξ₀ ε₁ ε : ℝ} (hξ₀ : 0 < ξ₀) (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ < 1)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {γ aGa : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (ha : ∀ k, 0 < aGa k)
    {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → 0 < γd2d j k)
    {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j) (u : Fin M ↪ Fin K) :
    1 - ε ≤ detJointSuccessProb ξ₀ γ aGa γd2d ξ (d2dSmamRate ξ₀ ε₁ γ u) ↔
      d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ ((2 : ℝ) ^ d2dSmamRate ξ₀ ε₁ γ u - 1) ≤
        Real.log (1 / (1 - ε)) :=
  detJointSuccessProb_ge_iff_d2dSmamOutageLHS_le_of_pos hK hξ₀ hε0 hε1
    (d2dSmamRate_pos hξ₀ hε₁0 hε₁1 fun m ↦ hγ (u m)) hγ ha hγd2d hξ

/-- Strict monotonicity of `x ↦ d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ x` on `(0, ∞)`. -/
theorem strictMonoOn_d2dSmamOutageLHS {K : ℕ} (hK : 1 < K) {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀)
    {γ aGa : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (ha : ∀ k, 0 < aGa k)
    {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → 0 < γd2d j k)
    {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j) :
    StrictMonoOn (d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ) (Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  rw [mem_Ioi] at hx₁ hx₂
  rw [d2dSmamOutageLHS_def, d2dSmamOutageLHS_def]
  have hterm_lt (k : Fin K) :
      (1 - Real.exp (-x₁ / (ξ₀ * γ k * aGa k))) /
          (∑ j ∈ Finset.univ.erase k, Real.exp (-x₁ / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j) <
        (1 - Real.exp (-x₂ / (ξ₀ * γ k * aGa k))) /
          (∑ j ∈ Finset.univ.erase k, Real.exp (-x₂ / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j) := by
    have hck : 0 < ξ₀ * γ k * aGa k := mul_pos (mul_pos hξ₀ (hγ k)) (ha k)
    have hexp_k : Real.exp (-x₂ / (ξ₀ * γ k * aGa k)) < Real.exp (-x₁ / (ξ₀ * γ k * aGa k)) := by
      rw [Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
      exact div_lt_div_of_pos_right hlt hck
    have hnum_lt :
        1 - Real.exp (-x₁ / (ξ₀ * γ k * aGa k)) < 1 - Real.exp (-x₂ / (ξ₀ * γ k * aGa k)) := by
      linarith
    have hnum1_pos : 0 < 1 - Real.exp (-x₁ / (ξ₀ * γ k * aGa k)) := by
      have hexp1 : Real.exp (-x₁ / (ξ₀ * γ k * aGa k)) < 1 := by
        rw [Real.exp_lt_one_iff, neg_div, neg_lt_zero]
        exact div_pos hx₁ hck
      linarith
    have hd1_pos := d2dSmam_denom_pos hK ξ₀ γ aGa hγd2d hξ x₁ k
    have hd2_pos := d2dSmam_denom_pos hK ξ₀ γ aGa hγd2d hξ x₂ k
    have hd_lt :
        (∑ j ∈ Finset.univ.erase k, Real.exp (-x₂ / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j) <
          ∑ j ∈ Finset.univ.erase k, Real.exp (-x₁ / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j := by
      refine Finset.sum_lt_sum_of_nonempty (erase_nonempty_of_one_lt hK k) fun j hj ↦ ?_
      have hcj : 0 < ξ₀ * γ j * aGa j := mul_pos (mul_pos hξ₀ (hγ j)) (ha j)
      have hexp_j :
          Real.exp (-x₂ / (ξ₀ * γ j * aGa j)) < Real.exp (-x₁ / (ξ₀ * γ j * aGa j)) := by
        rw [Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
        exact div_lt_div_of_pos_right hlt hcj
      exact mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right hexp_j (hγd2d j k (Finset.mem_erase.mp hj).1)) (hξ j)
    calc (1 - Real.exp (-x₁ / (ξ₀ * γ k * aGa k))) /
            (∑ j ∈ Finset.univ.erase k, Real.exp (-x₁ / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j)
        < (1 - Real.exp (-x₂ / (ξ₀ * γ k * aGa k))) /
            (∑ j ∈ Finset.univ.erase k, Real.exp (-x₁ / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j) :=
          div_lt_div_of_pos_right hnum_lt hd1_pos
      _ < (1 - Real.exp (-x₂ / (ξ₀ * γ k * aGa k))) /
            (∑ j ∈ Finset.univ.erase k, Real.exp (-x₂ / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j) :=
          div_lt_div_of_pos_left (hnum1_pos.trans hnum_lt) hd2_pos hd_lt
  have hsum1_pos :
      0 < ∑ k : Fin K, (1 - Real.exp (-x₁ / (ξ₀ * γ k * aGa k))) /
        (∑ j ∈ Finset.univ.erase k, Real.exp (-x₁ / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j) := by
    refine Finset.sum_pos (fun k _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hck : 0 < ξ₀ * γ k * aGa k := mul_pos (mul_pos hξ₀ (hγ k)) (ha k)
    have hnum_pos : 0 < 1 - Real.exp (-x₁ / (ξ₀ * γ k * aGa k)) := by
      have hexp1 : Real.exp (-x₁ / (ξ₀ * γ k * aGa k)) < 1 := by
        rw [Real.exp_lt_one_iff, neg_div, neg_lt_zero]
        exact div_pos hx₁ hck
      linarith
    exact div_pos hnum_pos (d2dSmam_denom_pos hK ξ₀ γ aGa hγd2d hξ x₁ k)
  have hsum_lt :
      (∑ k : Fin K, (1 - Real.exp (-x₁ / (ξ₀ * γ k * aGa k))) /
          (∑ j ∈ Finset.univ.erase k, Real.exp (-x₁ / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j)) <
        ∑ k : Fin K, (1 - Real.exp (-x₂ / (ξ₀ * γ k * aGa k))) /
          (∑ j ∈ Finset.univ.erase k, Real.exp (-x₂ / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun k _ ↦ hterm_lt k
  exact mul_lt_mul'' hlt hsum_lt hx₁.le hsum1_pos.le

private lemma continuous_d2dSmamOutageLHS {K : ℕ} (hK : 1 < K) (ξ₀ : ℝ)
    (γ aGa : Fin K → ℝ) {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → 0 < γd2d j k)
    {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j) :
    Continuous (d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ) := by
  rw [continuous_iff_continuousAt]
  intro x
  unfold d2dSmamOutageLHS
  refine continuousAt_id.mul (tendsto_finsetSum Finset.univ fun k _ ↦ ?_)
  have hnum : Continuous fun y : ℝ ↦ 1 - Real.exp (-y / (ξ₀ * γ k * aGa k)) := by fun_prop
  have hden : Continuous fun y : ℝ ↦
      ∑ j ∈ Finset.univ.erase k, Real.exp (-y / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j := by
    fun_prop
  exact hnum.continuousAt.div hden.continuousAt (d2dSmam_denom_pos hK ξ₀ γ aGa hγd2d hξ x k).ne'

private lemma tendsto_d2dSmamOutageLHS_atTop {K : ℕ} (hK : 1 < K) {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀)
    {γ aGa : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (ha : ∀ k, 0 < aGa k)
    {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → 0 < γd2d j k)
    {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j) :
    Tendsto (d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ) atTop atTop := by
  let k₀ : Fin K := ⟨0, by omega⟩
  have hc₀ : 0 < ξ₀ * γ k₀ * aGa k₀ := mul_pos (mul_pos hξ₀ (hγ k₀)) (ha k₀)
  let D₀ : ℝ := ∑ j ∈ Finset.univ.erase k₀, γd2d j k₀ * ξ j
  have hD₀_pos : 0 < D₀ := Finset.sum_pos
    (fun j hj ↦ mul_pos (hγd2d j k₀ (Finset.mem_erase.mp hj).1) (hξ j))
    (erase_nonempty_of_one_lt hK k₀)
  let α : ℝ := (1 - Real.exp (-1)) / D₀
  have hα_pos : 0 < α := by
    refine div_pos ?_ hD₀_pos
    have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  refine tendsto_atTop_mono' atTop (f₁ := fun x ↦ α * x) ?_
    (tendsto_id.const_mul_atTop hα_pos)
  filter_upwards [eventually_ge_atTop (ξ₀ * γ k₀ * aGa k₀)] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le hc₀ hx
  rw [d2dSmamOutageLHS_def]
  have hnonneg (k : Fin K) :
      0 ≤ (1 - Real.exp (-x / (ξ₀ * γ k * aGa k))) /
        (∑ j ∈ Finset.univ.erase k, Real.exp (-x / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j) := by
    have hck : 0 < ξ₀ * γ k * aGa k := mul_pos (mul_pos hξ₀ (hγ k)) (ha k)
    have hexp_le : Real.exp (-x / (ξ₀ * γ k * aGa k)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
      exact (div_pos hx_pos hck).le
    exact div_nonneg (sub_nonneg.mpr hexp_le) (d2dSmam_denom_pos hK ξ₀ γ aGa hγd2d hξ x k).le
  have hk₀_ge :
      α ≤ (1 - Real.exp (-x / (ξ₀ * γ k₀ * aGa k₀))) /
        (∑ j ∈ Finset.univ.erase k₀,
          Real.exp (-x / (ξ₀ * γ j * aGa j)) * γd2d j k₀ * ξ j) := by
    have hnum_ge : 1 - Real.exp (-1) ≤ 1 - Real.exp (-x / (ξ₀ * γ k₀ * aGa k₀)) := by
      have h1 : 1 ≤ x / (ξ₀ * γ k₀ * aGa k₀) := (one_le_div hc₀).mpr hx
      have hexp : Real.exp (-x / (ξ₀ * γ k₀ * aGa k₀)) ≤ Real.exp (-1) := by
        rw [Real.exp_le_exp, neg_div]
        linarith
      linarith
    have hden_le :
        (∑ j ∈ Finset.univ.erase k₀,
          Real.exp (-x / (ξ₀ * γ j * aGa j)) * γd2d j k₀ * ξ j) ≤ D₀ := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hcj : 0 < ξ₀ * γ j * aGa j := mul_pos (mul_pos hξ₀ (hγ j)) (ha j)
      have hexp_le : Real.exp (-x / (ξ₀ * γ j * aGa j)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
        exact (div_pos hx_pos hcj).le
      calc Real.exp (-x / (ξ₀ * γ j * aGa j)) * γd2d j k₀ * ξ j
          ≤ 1 * γd2d j k₀ * ξ j := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hexp_le (hγd2d j k₀ (Finset.mem_erase.mp hj).1).le)
              (hξ j).le
        _ = γd2d j k₀ * ξ j := by ring
    calc α = (1 - Real.exp (-1)) / D₀ := rfl
      _ ≤ (1 - Real.exp (-x / (ξ₀ * γ k₀ * aGa k₀))) / D₀ :=
          div_le_div_of_nonneg_right hnum_ge hD₀_pos.le
      _ ≤ (1 - Real.exp (-x / (ξ₀ * γ k₀ * aGa k₀))) /
            (∑ j ∈ Finset.univ.erase k₀,
              Real.exp (-x / (ξ₀ * γ j * aGa j)) * γd2d j k₀ * ξ j) := by
          have hnum0 : 0 < 1 - Real.exp (-1) :=
            sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
          exact div_le_div_of_nonneg_left (hnum0.le.trans hnum_ge)
            (d2dSmam_denom_pos hK ξ₀ γ aGa hγd2d hξ x k₀) hden_le
  have hsum_ge :
      α ≤ ∑ k : Fin K, (1 - Real.exp (-x / (ξ₀ * γ k * aGa k))) /
        (∑ j ∈ Finset.univ.erase k, Real.exp (-x / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j) :=
    hk₀_ge.trans (Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ k₀))
  calc α * x = x * α := mul_comm α x
    _ ≤ x * ∑ k : Fin K, (1 - Real.exp (-x / (ξ₀ * γ k * aGa k))) /
          (∑ j ∈ Finset.univ.erase k,
            Real.exp (-x / (ξ₀ * γ j * aGa j)) * γd2d j k * ξ j) :=
        mul_le_mul_of_nonneg_left hsum_ge hx_pos.le

/-- Existence and uniqueness of a positive root `x > 0` solving
`d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ x = y` for any `y > 0`. -/
theorem existsUnique_d2dSmamOutageLHS_eq {K : ℕ} (hK : 1 < K) {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀)
    {γ aGa : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (ha : ∀ k, 0 < aGa k)
    {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → 0 < γd2d j k)
    {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j) {y : ℝ} (hy : 0 < y) :
    ∃! x : ℝ, 0 < x ∧ d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ x = y := by
  have hl : (atTop : Filter ℝ) ≤ 𝓟 (Ici 0) := le_principal_iff.mpr (eventually_ge_atTop 0)
  have himg := isPreconnected_Ici.intermediate_value_Ici (mem_Ici.mpr le_rfl) hl
    (continuous_d2dSmamOutageLHS hK ξ₀ γ aGa hγd2d hξ).continuousOn
    (tendsto_d2dSmamOutageLHS_atTop hK hξ₀ hγ ha hγd2d hξ)
  have h0 : d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ 0 = 0 := by simp [d2dSmamOutageLHS_def]
  obtain ⟨x, hx_nonneg, hx_eq⟩ := himg (mem_Ici.mpr (h0.trans_lt hy).le)
  have hx_pos : 0 < x := lt_of_le_of_ne hx_nonneg fun hx0 ↦ by
    subst hx0; linarith
  refine ⟨x, ⟨hx_pos, hx_eq⟩, fun x' ⟨hx'_pos, hx'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_d2dSmamOutageLHS hK hξ₀ hγ ha hγd2d hξ).injOn hx'_pos hx_pos
    (hx'_eq.trans hx_eq.symm)

/-- Existence and uniqueness of the optimal first-phase outage parameter `ε₁ ∈ (0, 1)` solving
`d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ (2 ^ d2dSmamRate ξ₀ ε₁ γ u - 1) = Real.log (1 / (1 - ε))`
for any target two-phase outage `ε ∈ (0, 1)`. -/
theorem existsUnique_d2dSmam_eps1 {K M : ℕ} [NeZero M] (hK : 1 < K)
    {ξ₀ ε : ℝ} (hξ₀ : 0 < ξ₀) (hε0 : 0 < ε) (hε1 : ε < 1)
    {γ aGa : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (ha : ∀ k, 0 < aGa k)
    {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → 0 < γd2d j k)
    {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j) (u : Fin M ↪ Fin K) :
    ∃! ε₁ : ℝ, ε₁ ∈ Ioo 0 1 ∧
      d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ ((2 : ℝ) ^ d2dSmamRate ξ₀ ε₁ γ u - 1) =
        Real.log (1 / (1 - ε)) := by
  have hy : 0 < Real.log (1 / (1 - ε)) :=
    Real.log_pos ((one_lt_div (sub_pos.mpr hε1)).mpr (by linarith))
  obtain ⟨x, ⟨hx_pos, hx_eq⟩, hx_uniq⟩ :=
    existsUnique_d2dSmamOutageLHS_eq hK hξ₀ hγ ha hγd2d hξ hy
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hν : 0 < d2dSmamNorm γ u := d2dSmamNorm_pos fun m ↦ hγ (u m)
  let c : ℝ := d2dSmamNorm γ u ^ 2 / ((M : ℝ) * ξ₀)
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos hν) (mul_pos hM hξ₀)
  let ε₁ : ℝ := 1 - Real.exp (-(c * x))
  have hε₁_mem : ε₁ ∈ Ioo 0 1 := by
    refine ⟨?_, ?_⟩
    · have hexp : Real.exp (-(c * x)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hc_pos hx_pos))
      dsimp [ε₁]; linarith
    · have hexp_pos : 0 < Real.exp (-(c * x)) := Real.exp_pos _
      dsimp [ε₁]; linarith
  have h2r_eq : (2 : ℝ) ^ d2dSmamRate ξ₀ ε₁ γ u - 1 = x := by
    rw [two_rpow_d2dSmamRate_sub_one hξ₀.le hε₁_mem.1.le hε₁_mem.2 γ u]
    have h1m : 1 - ε₁ = Real.exp (-(c * x)) := by dsimp [ε₁]; ring
    rw [h1m, one_div, Real.log_inv, Real.log_exp, neg_neg]
    dsimp [c]
    field_simp [hξ₀.ne', hM.ne', hν.ne']
  refine ⟨ε₁, ⟨hε₁_mem, h2r_eq.symm ▸ hx_eq⟩, fun ε₁' ⟨hmem', heq'⟩ ↦ ?_⟩
  let x' : ℝ := (2 : ℝ) ^ d2dSmamRate ξ₀ ε₁' γ u - 1
  have hx'_pos : 0 < x' :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num)
      (d2dSmamRate_pos hξ₀ hmem'.1 hmem'.2 fun m ↦ hγ (u m)))
  have hx'_eq_x : x' = x := hx_uniq x' ⟨hx'_pos, heq'⟩
  have hlog_eq : Real.log (1 / (1 - ε₁')) = c * x := by
    have h1 := two_rpow_d2dSmamRate_sub_one hξ₀.le hmem'.1.le hmem'.2 γ u
    rw [← hx'_eq_x]
    dsimp [x', c] at h1 ⊢
    rw [h1]
    field_simp [hξ₀.ne', hM.ne', hν.ne']
  have h1m' : 1 - ε₁' = Real.exp (-(c * x)) := by
    have hpos' : 0 < 1 - ε₁' := sub_pos.mpr hmem'.2
    rw [one_div, Real.log_inv] at hlog_eq
    have hlog' : Real.log (1 - ε₁') = -(c * x) := by linarith
    rw [← Real.exp_log hpos', hlog']
  dsimp [ε₁]
  linarith

/-- Guarded optimal first-phase outage parameter $\epsilon_1(\epsilon) \in (0, 1)$ solving the
deterministic-equivalent two-phase outage equation with equality when all channel and outage
parameters lie in their intended positive domains, returning `0` otherwise. -/
noncomputable def d2dSmamOptEps1 {K M : ℕ} (ξ₀ ε : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (u : Fin M ↪ Fin K) : ℝ := by
  classical
  exact if h : 0 < M ∧ 1 < K ∧ 0 < ξ₀ ∧ 0 < ε ∧ ε < 1 ∧ (∀ k, 0 < γ k) ∧ (∀ k, 0 < aGa k) ∧
      (∀ j k, j ≠ k → 0 < γd2d j k) ∧ (∀ j, 0 < ξ j) then
    let _ : NeZero M := ⟨h.1.ne'⟩
    Classical.choose
      (existsUnique_d2dSmam_eps1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
        h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2 u)
  else 0

/-- Definitional unfolding of `d2dSmamOptEps1`. -/
theorem d2dSmamOptEps1_def {K M : ℕ} (ξ₀ ε : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (u : Fin M ↪ Fin K) :
    d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u = by
      classical
      exact if h : 0 < M ∧ 1 < K ∧ 0 < ξ₀ ∧ 0 < ε ∧ ε < 1 ∧ (∀ k, 0 < γ k) ∧
          (∀ k, 0 < aGa k) ∧ (∀ j k, j ≠ k → 0 < γd2d j k) ∧ (∀ j, 0 < ξ j) then
        let _ : NeZero M := ⟨h.1.ne'⟩
        Classical.choose
          (existsUnique_d2dSmam_eps1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
            h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2 u)
      else 0 := by rfl

/-- Defining specification of `d2dSmamOptEps1`: it lies in `(0, 1)`, solves the
deterministic-equivalent outage equation with equality, and achieves exact two-phase deterministic
joint success probability `1 - ε`. -/
theorem d2dSmamOptEps1_spec {K M : ℕ} [NeZero M] (hK : 1 < K)
    {ξ₀ ε : ℝ} (hξ₀ : 0 < ξ₀) (hε0 : 0 < ε) (hε1 : ε < 1)
    {γ aGa : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (ha : ∀ k, 0 < aGa k)
    {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, j ≠ k → 0 < γd2d j k)
    {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j) (u : Fin M ↪ Fin K) :
    let ε₁ := d2dSmamOptEps1 ξ₀ ε γ aGa γd2d ξ u
    ε₁ ∈ Ioo 0 1 ∧
      d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ ((2 : ℝ) ^ d2dSmamRate ξ₀ ε₁ γ u - 1) =
        Real.log (1 / (1 - ε)) ∧
      detJointSuccessProb ξ₀ γ aGa γd2d ξ (d2dSmamRate ξ₀ ε₁ γ u) = 1 - ε := by
  extract_lets ε₁
  have hcond : 0 < M ∧ 1 < K ∧ 0 < ξ₀ ∧ 0 < ε ∧ ε < 1 ∧ (∀ k, 0 < γ k) ∧ (∀ k, 0 < aGa k) ∧
      (∀ j k, j ≠ k → 0 < γd2d j k) ∧ (∀ j, 0 < ξ j) :=
    ⟨NeZero.pos M, hK, hξ₀, hε0, hε1, hγ, ha, hγd2d, hξ⟩
  have hε₁_eq : ε₁ = Classical.choose
      (existsUnique_d2dSmam_eps1 hK hξ₀ hε0 hε1 hγ ha hγd2d hξ u) := by
    dsimp [ε₁]; rw [d2dSmamOptEps1_def, dite_eq_left hcond]
  have hspec := (Classical.choose_spec
    (existsUnique_d2dSmam_eps1 hK hξ₀ hε0 hε1 hγ ha hγd2d hξ u)).1
  rw [← hε₁_eq] at hspec
  refine ⟨hspec.1, hspec.2, ?_⟩
  have hr : 0 < d2dSmamRate ξ₀ ε₁ γ u :=
    d2dSmamRate_pos hξ₀ hspec.1.1 hspec.1.2 fun m ↦ hγ (u m)
  let x : ℝ := (2 : ℝ) ^ d2dSmamRate ξ₀ ε₁ γ u - 1
  have hx_pos : 0 < x := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hr)
  have hp1_eq (j : Fin K) :
      statPhaseOneProb ξ₀ (γ j) (aGa j) (d2dSmamRate ξ₀ ε₁ γ u) =
        Real.exp (-x / (ξ₀ * γ j * aGa j)) := by
    have hs : 0 < ξ₀ * γ j * aGa j := mul_pos (mul_pos hξ₀ (hγ j)) (ha j)
    rw [statPhaseOneProb_def, ite_eq_right (not_le.mpr hr), ite_eq_right (not_le.mpr hs), neg_div]
  have hp1_lt_one (k : Fin K) :
      statPhaseOneProb ξ₀ (γ k) (aGa k) (d2dSmamRate ξ₀ ε₁ γ u) < 1 := by
    rw [hp1_eq k, Real.exp_lt_one_iff, neg_div, neg_lt_zero]
    exact div_pos hx_pos (mul_pos (mul_pos hξ₀ (hγ k)) (ha k))
  have hnot_bad :
      ¬ ∃ k : Fin K, statPhaseOneProb ξ₀ (γ k) (aGa k) (d2dSmamRate ξ₀ ε₁ γ u) < 1 ∧
        (∑ j ∈ Finset.univ.erase k,
          statPhaseOneProb ξ₀ (γ j) (aGa j) (d2dSmamRate ξ₀ ε₁ γ u) * γd2d j k * ξ j) ≤ 0 := by
    rintro ⟨k, _, hle⟩
    simp_rw [hp1_eq] at hle
    exact not_lt_of_ge hle (d2dSmam_denom_pos hK ξ₀ γ aGa hγd2d hξ x k)
  rw [detJointSuccessProb_def, ite_eq_right (not_le.mpr hr)]
  dsimp only
  rw [ite_eq_right hnot_bad]
  have hsum_eq :
      (∑ k : Fin K,
        if statPhaseOneProb ξ₀ (γ k) (aGa k) (d2dSmamRate ξ₀ ε₁ γ u) = 1 then 0
        else (((2 : ℝ) ^ d2dSmamRate ξ₀ ε₁ γ u - 1) *
          (1 - statPhaseOneProb ξ₀ (γ k) (aGa k) (d2dSmamRate ξ₀ ε₁ γ u))) /
          ∑ j ∈ Finset.univ.erase k,
            statPhaseOneProb ξ₀ (γ j) (aGa j) (d2dSmamRate ξ₀ ε₁ γ u) * γd2d j k * ξ j) =
      d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ x := by
    rw [d2dSmamOutageLHS_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ite_eq_right (hp1_lt_one k).ne]
    simp_rw [hp1_eq]
    exact mul_div_assoc x _ _
  rw [hsum_eq, hspec.2, one_div, Real.log_inv, neg_neg, Real.exp_log (sub_pos.mpr hε1)]

end D2DSMAM

end Papers.arxiv_2102_01624
