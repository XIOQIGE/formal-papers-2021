module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Zhao, Alexander R. Trott, Caiming
   Xiong, Stephan Zheng, "Learning to Play General-Sum Games Against Multiple Boundedly Rational
   Agents", arXiv:2106.05492, https://arxiv.org/abs/2106.05492. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Strategic.NoRegret
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2106_05492.Defs
import CslibFrontier.MachineLearning.OnlineLearning.RegretMatching
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blackwell Approachability Reduction and Halfspace Algebra (Lemma 1)

This module formalizes **Lemma 1** (`lemma:blackwell`, `main.tex:959-975`, proof at
`main.tex:1325-1410`), the **LP characterization** of `ν`-maximizing CCE (`eq:adv_sample_lp`,
`main.tex:1329-1332`), the **Section 4.4 / Algorithm 2** `ε₀`-CCE relaxation
(`main.tex:1057-1065`, `1764-1808`), **Lagrangian weak duality** (`eq:lagdual`,
`main.tex:1100-1107`), and the **halfspace-to-cost algebraic identity** (`main.tex:1431-1444`)
from `arXiv:2106.05492`.

We build directly on `Cslib.MachineLearning.OnlineLearning.Experts.blackwell_orthant_coord_le`
(`CslibFrontier.MachineLearning.OnlineLearning.RegretMatching`) for the exact-oracle reduction and
extend the quadratic potential telescope to `δ`-approximate halfspace oracles.

## Main definitions

* `Papers.«arxiv-2106.05492».blackwellUnitDir`: Euclidean unit projection direction
  `β_t = max(0, S_t) / ‖max(0, S_t)‖₂` onto the nonpositive orthant (`main.tex:1361-1365`).
* `Papers.«arxiv-2106.05492».blackwellState`, `Papers.«arxiv-2106.05492».blackwellIterate`,
  `Papers.«arxiv-2106.05492».blackwellAlgorithm`: the explicit iterative Blackwell approachability
  algorithm querying a halfspace oracle for `T` rounds and returning the time-averaged joint
  distribution (`main.tex:1352-1370`).
* `Papers.«arxiv-2106.05492».blackwellRounds`: explicit polynomial round count
  `max 1 ⌈(m + 1) M² / ε²⌉`.
* `Papers.«arxiv-2106.05492».halfspaceSocialCost`: the auxiliary objective `C(x)` from
  `main.tex:1441-1444`.

## Main results

* `Papers.«arxiv-2106.05492».halfspace_satisfiable_of_isCCE`: if `y ≤ ν̄(x*)` for some CCE `x*`,
  then `β · v(x*) ≤ 0` for every nonnegative `β ∈ ℝ₊^{m + 1}`.
* `Papers.«arxiv-2106.05492».blackwell_approx_coord_le`: quantitative Blackwell approachability
  bound `(∑_{t < T} r t l₀) / T ≤ δ + √Rsq / √T` for `δ`-approximate halfspace oracles.
* `Papers.«arxiv-2106.05492».lemma_blackwell`: **Lemma 1** (`lemma:blackwell`), proving that
  `blackwellRounds m (2 B) ε` oracle calls produce an `ε`-CCE `σ` with `ν̄(σ) ≥ y - ε`.
* `Papers.«arxiv-2106.05492».lemma_blackwell_approx_oracle`: extension of Lemma 1 to
  `(ε / 2)`-approximate halfspace oracles.
* `Papers.«arxiv-2106.05492».algorithm_theoryinner_blackwell_guarantee`: relaxed `ε₀`-CCE
  Blackwell guarantee for Section 4.4 / Algorithm 2.
* `Papers.«arxiv-2106.05492».halfspace_dot_eq_cost_add`: the algebraic identity
  `β · v(x) = C(x) + β_{m+1} y` (`main.tex:1431-1444`).
* `Papers.«arxiv-2106.05492».lagrangian_weak_duality`: weak duality for the Lagrangian relaxation
  of worst-case `ε`-CCE sampling (`eq:lagdual`, `main.tex:1100-1107`).
-/

public section

namespace Papers.arxiv_2106_05492

open Cslib.GameTheory Cslib.MachineLearning.OnlineLearning.Experts Finset Function Real

/-! ### Halfspace satisfiability, linearity, and coordinate bounds -/

section VectorProperties

variable {ι : Type*} {A : ι → Type*} [DecidableEq ι]

/-- **LP feasibility characterization** (`eq:adv_sample_lp`, `main.tex:1329-1332`): a joint
distribution `σ` is a CCE if and only if every unilateral-deviation LP constraint
`∑_{a'} [u_i(a_i, a'_{-i}) - u_i(a')] σ(a') ≤ 0` holds. -/
theorem isCCE_iff_lp_constraints {G : GeneralSumGame ι A}
    {σ : Convexity.StdSimplex ℝ (∀ i, A i)} :
    IsCCE G σ ↔
      ∀ i (aᵢ : A i),
        expectedPayoff σ (fun a ↦ G.utility i (update a i aᵢ) - G.utility i a) ≤ 0 := by
  rw [isCCE_iff_forall_deviationUtility_le]
  refine forall_congr' fun i ↦ forall_congr' fun aᵢ ↦ ?_
  rw [← actionRegret_eq_expectedPayoff, actionRegret_eq_sub]
  constructor <;> intro h <;> linarith

/-- **Halfspace satisfiability** (`main.tex:1344-1345`, `1369`): if `y ≤ ν̄(x*)` for some CCE `x*`
(in particular whenever `y ≤ max_{x ∈ CCE} ν̄(x)`), then `x*` satisfies `β · v(x*) ≤ 0` for every
nonnegative weight vector `β ∈ ℝ₊^{m + 1}`. -/
theorem halfspace_satisfiable_of_isCCE [Fintype ι] [∀ i, Fintype (A i)]
    {G : GeneralSumGame ι A} {ν : (∀ i, A i) → ℝ} {y : ℝ}
    {σStar : Convexity.StdSimplex ℝ (∀ i, A i)} (hCCE : IsCCE G σStar)
    (hy : y ≤ expectedPayoff σStar ν) {β : BlackwellCoord ι A → ℝ} (hβ : ∀ l, 0 ≤ β l) :
    ∑ l, β l * blackwellVec G ν y σStar l ≤ 0 := by
  refine Finset.sum_nonpos fun l _ ↦ mul_nonpos_of_nonneg_of_nonpos (hβ l) ?_
  rcases l with ⟨i, aᵢ⟩ | u
  · rw [blackwellVec_inl, actionRegret_eq_sub]
    linarith [(isCCE_iff_forall_deviationUtility_le.mp hCCE) i aᵢ]
  · cases u
    rw [blackwellVec_inr]
    linarith

/-- Halfspace satisfiability for the relaxed `ε₀`-CCE Blackwell vector (Section 4.4 / Algorithm 2).
-/
theorem relaxed_halfspace_satisfiable_of_isEpsCCE [Fintype ι] [∀ i, Fintype (A i)]
    {G : GeneralSumGame ι A} {ν : (∀ i, A i) → ℝ}
    {ε₀ : ι → ℝ} {y : ℝ} {σStar : Convexity.StdSimplex ℝ (∀ i, A i)}
    (hCCE : IsEpsCCE G ε₀ σStar) (hy : y ≤ expectedPayoff σStar ν)
    {β : BlackwellCoord ι A → ℝ} (hβ : ∀ l, 0 ≤ β l) :
    ∑ l, β l * relaxedBlackwellVec G ν ε₀ y σStar l ≤ 0 := by
  refine Finset.sum_nonpos fun l _ ↦ mul_nonpos_of_nonneg_of_nonpos (hβ l) ?_
  rcases l with ⟨i, aᵢ⟩ | u
  · rw [relaxedBlackwellVec_inl, actionRegret_eq_sub]
    linarith [(isEpsCCE_iff_forall_deviationUtility_le.mp hCCE) i aᵢ]
  · cases u
    rw [relaxedBlackwellVec_inr]
    linarith

/-- Linearity of `blackwellVec` under time averaging (`main.tex:1355-1358`). -/
theorem blackwellVec_timeAverage (G : GeneralSumGame ι A) (ν : (∀ i, A i) → ℝ) (y : ℝ)
    (σ : ℕ → Convexity.StdSimplex ℝ (∀ i, A i)) {T : ℕ} (hT : 0 < T) (l : BlackwellCoord ι A) :
    blackwellVec G ν y (timeAverage σ T hT) l =
      (∑ t ∈ range T, blackwellVec G ν y (σ t) l) / T := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rcases l with ⟨i, aᵢ⟩ | u
  · simp only [blackwellVec_inl, actionRegret_eq_sub, deviationUtility_timeAverage,
      expectedUtility_timeAverage, Finset.sum_sub_distrib, sub_div]
  · cases u
    simp only [blackwellVec_inr, expectedPayoff_timeAverage, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ y hTne]

/-- Linearity of `relaxedBlackwellVec` under time averaging. -/
theorem relaxedBlackwellVec_timeAverage (G : GeneralSumGame ι A) (ν : (∀ i, A i) → ℝ) (ε₀ : ι → ℝ)
    (y : ℝ) (σ : ℕ → Convexity.StdSimplex ℝ (∀ i, A i)) {T : ℕ} (hT : 0 < T)
    (l : BlackwellCoord ι A) :
    relaxedBlackwellVec G ν ε₀ y (timeAverage σ T hT) l =
      (∑ t ∈ range T, relaxedBlackwellVec G ν ε₀ y (σ t) l) / T := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rcases l with ⟨i, aᵢ⟩ | u
  · simp only [relaxedBlackwellVec_inl, actionRegret_eq_sub, deviationUtility_timeAverage,
      expectedUtility_timeAverage, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ (ε₀ i) hTne]
  · cases u
    simp only [relaxedBlackwellVec_inr, expectedPayoff_timeAverage, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ y hTne]

/-- Uniform coordinate bound `|v(σ)_l| ≤ 2 B` whenever `|u_i| ≤ B`, `|ν| ≤ B`, and `|y| ≤ B`. -/
theorem abs_blackwellVec_le {G : GeneralSumGame ι A} {ν : (∀ i, A i) → ℝ} {y B : ℝ}
    (hu : ∀ i a, |G.utility i a| ≤ B) (hν : ∀ a, |ν a| ≤ B) (hy : |y| ≤ B)
    (σ : Convexity.StdSimplex ℝ (∀ i, A i)) (l : BlackwellCoord ι A) :
    |blackwellVec G ν y σ l| ≤ 2 * B := by
  rcases l with ⟨i, aᵢ⟩ | u
  · rw [blackwellVec_inl, actionRegret_eq_sub]
    have h1 : |deviationUtility G σ i aᵢ| ≤ B := by
      rw [deviationUtility_eq_expectedPayoff]
      exact abs_expectedPayoff_le σ fun a ↦ hu i (update a i aᵢ)
    have h2 : |expectedUtility G σ i| ≤ B := by
      rw [expectedUtility_eq_expectedPayoff]
      exact abs_expectedPayoff_le σ fun a ↦ hu i a
    calc |deviationUtility G σ i aᵢ - expectedUtility G σ i|
        ≤ |deviationUtility G σ i aᵢ| + |expectedUtility G σ i| := abs_sub _ _
      _ ≤ B + B := add_le_add h1 h2
      _ = 2 * B := by ring
  · cases u
    rw [blackwellVec_inr]
    have h1 : |expectedPayoff σ ν| ≤ B := abs_expectedPayoff_le σ hν
    calc |y - expectedPayoff σ ν| ≤ |y| + |expectedPayoff σ ν| := abs_sub _ _
      _ ≤ B + B := add_le_add hy h1
      _ = 2 * B := by ring

/-- Uniform coordinate bound `|v_{ε₀}(σ)_l| ≤ 2 B + E` on the relaxed Blackwell vector. -/
theorem abs_relaxedBlackwellVec_le {G : GeneralSumGame ι A} {ν : (∀ i, A i) → ℝ} {ε₀ : ι → ℝ}
    {y B E : ℝ} (hu : ∀ i a, |G.utility i a| ≤ B) (hν : ∀ a, |ν a| ≤ B) (hy : |y| ≤ B)
    (hε₀ : ∀ i, |ε₀ i| ≤ E) (hE : 0 ≤ E)
    (σ : Convexity.StdSimplex ℝ (∀ i, A i)) (l : BlackwellCoord ι A) :
    |relaxedBlackwellVec G ν ε₀ y σ l| ≤ 2 * B + E := by
  rcases l with ⟨i, aᵢ⟩ | u
  · rw [relaxedBlackwellVec_inl]
    have h1 := abs_blackwellVec_le hu hν hy σ (Sum.inl ⟨i, aᵢ⟩)
    rw [blackwellVec_inl] at h1
    calc |actionRegret G σ i aᵢ - ε₀ i| ≤ |actionRegret G σ i aᵢ| + |ε₀ i| := abs_sub _ _
      _ ≤ 2 * B + E := add_le_add h1 (hε₀ i)
  · cases u
    rw [relaxedBlackwellVec_inr]
    have h1 := abs_blackwellVec_le hu hν hy σ (Sum.inr ())
    rw [blackwellVec_inr] at h1
    linarith

omit [DecidableEq ι] in
/-- Cardinality of `BlackwellCoord ι A` is `(∑ i, |A i|) + 1 = m + 1`. -/
theorem card_blackwellCoord [Fintype ι] [∀ i, Fintype (A i)] :
    Fintype.card (BlackwellCoord ι A) = (∑ i : ι, Fintype.card (A i)) + 1 := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_unit]

end VectorProperties

/-! ### Projection direction and explicit Blackwell algorithm -/

section BlackwellAlgorithm

variable {L : Type*} [Fintype L]

/-- Euclidean norm `‖max(0, S)‖₂` of the positive part of `S : L → ℝ`, equal to the Euclidean
distance from `S` to the nonpositive orthant `(-∞, 0]^L`. -/
noncomputable def posPartNorm (S : L → ℝ) : ℝ :=
  √(∑ l : L, max 0 (S l) ^ 2)

/-- Nonnegativity of `posPartNorm`. -/
theorem posPartNorm_nonneg (S : L → ℝ) : 0 ≤ posPartNorm S :=
  sqrt_nonneg _

/-- Squared norm identity for `posPartNorm`. -/
theorem posPartNorm_sq (S : L → ℝ) : posPartNorm S ^ 2 = ∑ l : L, max 0 (S l) ^ 2 :=
  sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Euclidean unit projection direction `β_t = (S_t - proj_S(S_t)) / ‖S_t - proj_S(S_t)‖₂`
(`main.tex:1361-1365`), returning `0` when `S_t` already lies in the nonpositive orthant. -/
noncomputable def blackwellUnitDir (S : L → ℝ) (l : L) : ℝ :=
  if posPartNorm S = 0 then 0 else max 0 (S l) / posPartNorm S

/-- Every component of `blackwellUnitDir S` is nonnegative (`β_t ∈ ℝ₊^{m + 1}`). -/
theorem blackwellUnitDir_nonneg (S : L → ℝ) (l : L) : 0 ≤ blackwellUnitDir S l := by
  unfold blackwellUnitDir
  split_ifs
  · exact le_rfl
  · exact div_nonneg (le_max_left _ _) (posPartNorm_nonneg S)

/-- `blackwellUnitDir S` has Euclidean squared norm at most `1`. -/
theorem sum_sq_blackwellUnitDir_le_one (S : L → ℝ) : ∑ l : L, blackwellUnitDir S l ^ 2 ≤ 1 := by
  unfold blackwellUnitDir
  split_ifs with h0
  · simp
  · have hpos : 0 < posPartNorm S := lt_of_le_of_ne (posPartNorm_nonneg S) (Ne.symm h0)
    have hsum : ∑ l : L, (max 0 (S l) / posPartNorm S) ^ 2 =
        (∑ l : L, max 0 (S l) ^ 2) / posPartNorm S ^ 2 := by
      simp only [div_pow, ← Finset.sum_div]
    rw [hsum, ← posPartNorm_sq, div_self (pow_ne_zero 2 hpos.ne')]

/-- Proportionality identity linking the unnormalized positive part `max(0, S)` to the normalized
unit direction `blackwellUnitDir S`. -/
theorem sum_posPart_mul_eq (S r : L → ℝ) :
    ∑ l : L, max 0 (S l) * r l = posPartNorm S * ∑ l : L, blackwellUnitDir S l * r l := by
  unfold blackwellUnitDir
  split_ifs with h0
  · rw [h0, zero_mul]
    have hsq : ∑ l : L, max 0 (S l) ^ 2 = 0 := by
      have := posPartNorm_sq S
      rw [h0, zero_pow two_ne_zero] at this
      exact this.symm
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hle : max 0 (S l) ^ 2 ≤ 0 := by
      calc max 0 (S l) ^ 2 ≤ ∑ k : L, max 0 (S k) ^ 2 :=
            Finset.single_le_sum (f := fun k ↦ max 0 (S k) ^ 2)
              (fun k _ ↦ sq_nonneg _) (Finset.mem_univ l)
        _ = 0 := hsq
    have hzero : max 0 (S l) = 0 := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    rw [hzero, zero_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    field_simp [h0]

/-- Elementary scalar inequality `(max 0 (a + b))² ≤ (max 0 a)² + 2 (max 0 a) b + b²`. -/
private lemma sq_max_zero_add_le (a b : ℝ) :
    max 0 (a + b) ^ 2 ≤ max 0 a ^ 2 + 2 * max 0 a * b + b ^ 2 := by
  have hrhs : max 0 a ^ 2 + 2 * max 0 a * b + b ^ 2 = (max 0 a + b) ^ 2 := by ring
  rw [hrhs]
  rcases le_total (a + b) 0 with h | h
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (max 0 a + b)]
  · rw [max_eq_right h]
    have hle : a + b ≤ max 0 a + b := by linarith [le_max_right 0 a]
    exact pow_le_pow_left₀ h hle 2

/-- **Quantitative quadratic potential bound for `δ`-approximate Blackwell halfspace oracles**:
if `∑ l, blackwellUnitDir (∑_{s < t} r s) l * r t l ≤ δ` and `∑ l, r t l ^ 2 ≤ Rsq` for all
`t < T`, then `posPartNorm (∑_{t < T} r t) ≤ δ * T + √(Rsq * T)`. -/
theorem blackwell_approx_potential_le {r : ℕ → L → ℝ} {δ Rsq : ℝ} (hδ : 0 ≤ δ) (hRsq : 0 ≤ Rsq)
    {T : ℕ} (hnorm : ∀ t < T, ∑ l : L, r t l ^ 2 ≤ Rsq)
    (hstep : ∀ t < T,
      ∑ l : L, blackwellUnitDir (fun k ↦ ∑ s ∈ range t, r s k) l * r t l ≤ δ) :
    posPartNorm (fun l ↦ ∑ t ∈ range T, r t l) ≤ δ * T + √(Rsq * T) := by
  induction T with
  | zero =>
    have h0 : posPartNorm (fun _ : L ↦ (0 : ℝ)) = 0 := by simp [posPartNorm]
    simp [h0]
  | succ t ih =>
    have iht := ih (fun s hs ↦ hnorm s (Nat.lt_succ_of_lt hs))
      (fun s hs ↦ hstep s (Nat.lt_succ_of_lt hs))
    set St : L → ℝ := fun l ↦ ∑ s ∈ range t, r s l
    set St1 : L → ℝ := fun l ↦ ∑ s ∈ range (t + 1), r s l
    have hSt1 : ∀ l, St1 l = St l + r t l := fun l ↦ Finset.sum_range_succ (r · l) t
    have hstep_sq : posPartNorm St1 ^ 2 ≤ posPartNorm St ^ 2 + 2 * δ * posPartNorm St + Rsq := by
      rw [posPartNorm_sq, posPartNorm_sq]
      calc ∑ l : L, max 0 (St1 l) ^ 2
          ≤ ∑ l : L, (max 0 (St l) ^ 2 + 2 * max 0 (St l) * r t l + r t l ^ 2) :=
            Finset.sum_le_sum fun l _ ↦ by rw [hSt1 l]; exact sq_max_zero_add_le (St l) (r t l)
        _ = (∑ l : L, max 0 (St l) ^ 2) + 2 * (∑ l : L, max 0 (St l) * r t l) +
              ∑ l : L, r t l ^ 2 := by
            simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        _ ≤ (∑ l : L, max 0 (St l) ^ 2) + 2 * (posPartNorm St * δ) + Rsq := by
            have hdot : ∑ l : L, max 0 (St l) * r t l ≤ posPartNorm St * δ := by
              rw [sum_posPart_mul_eq]
              exact mul_le_mul_of_nonneg_left (hstep t (Nat.lt_succ_self t)) (posPartNorm_nonneg St)
            have hnt := hnorm t (Nat.lt_succ_self t)
            linarith
        _ = (∑ l : L, max 0 (St l) ^ 2) + 2 * δ * posPartNorm St + Rsq := by ring
    set Ut : ℝ := δ * t + √(Rsq * t)
    set Ut1 : ℝ := δ * (t + 1 : ℕ) + √(Rsq * (t + 1 : ℕ))
    have hUt1_nn : 0 ≤ Ut1 := add_nonneg (mul_nonneg hδ (Nat.cast_nonneg _)) (sqrt_nonneg _)
    have hsqrt_mono : √(Rsq * t) ≤ √(Rsq * (t + 1 : ℕ)) := by
      apply sqrt_le_sqrt
      have hle : (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ t
      exact mul_le_mul_of_nonneg_left hle hRsq
    have hsq_t : √(Rsq * t) ^ 2 = Rsq * t :=
      sq_sqrt (mul_nonneg hRsq (Nat.cast_nonneg t))
    have hsq_t1 : √(Rsq * (t + 1 : ℕ)) ^ 2 = Rsq * (t + 1 : ℕ) :=
      sq_sqrt (mul_nonneg hRsq (Nat.cast_nonneg _))
    have hP_le : posPartNorm St1 ^ 2 ≤ Ut1 ^ 2 := by
      have h1 : posPartNorm St ^ 2 ≤ Ut ^ 2 := pow_le_pow_left₀ (posPartNorm_nonneg St) iht 2
      have h2 : 2 * δ * posPartNorm St ≤ 2 * δ * Ut :=
        mul_le_mul_of_nonneg_left iht (by positivity)
      have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := Nat.cast_succ t
      have hcross : 2 * δ * ((t : ℝ) + 1) * √(Rsq * t) ≤
          2 * δ * ((t : ℝ) + 1) * √(Rsq * (t + 1 : ℕ)) :=
        mul_le_mul_of_nonneg_left hsqrt_mono (by positivity)
      have hU_le : Ut ^ 2 + 2 * δ * Ut + Rsq ≤ Ut1 ^ 2 := by
        dsimp only [Ut, Ut1]
        rw [hcast] at hsq_t1 hcross ⊢
        nlinarith [sq_nonneg δ, hsq_t, hsq_t1, hcross]
      linarith
    have := sqrt_le_sqrt hP_le
    rwa [sqrt_sq (posPartNorm_nonneg St1), sqrt_sq hUt1_nn] at this

private lemma sqrt_mul_div_self_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    √(a * b) / b = √a / √b := by
  have hsqb : √b ≠ 0 := (sqrt_pos.mpr hb).ne'
  rw [sqrt_mul ha b]
  field_simp [hsqb]
  rw [sq_sqrt hb.le]

/-- Coordinatewise time-average bound for `δ`-approximate Blackwell halfspace oracles:
`(∑_{t < T} r t l₀) / T ≤ δ + √Rsq / √T`. -/
theorem blackwell_approx_coord_le {r : ℕ → L → ℝ} {δ Rsq : ℝ} (hδ : 0 ≤ δ) (hRsq : 0 ≤ Rsq)
    {T : ℕ} (hT : 0 < T) (hnorm : ∀ t < T, ∑ l : L, r t l ^ 2 ≤ Rsq)
    (hstep : ∀ t < T,
      ∑ l : L, blackwellUnitDir (fun k ↦ ∑ s ∈ range t, r s k) l * r t l ≤ δ) (l₀ : L) :
    (∑ t ∈ range T, r t l₀) / T ≤ δ + √Rsq / √T := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hpot := blackwell_approx_potential_le hδ hRsq hnorm hstep
  have hcoord : ∑ t ∈ range T, r t l₀ ≤ posPartNorm (fun l ↦ ∑ t ∈ range T, r t l) := by
    calc ∑ t ∈ range T, r t l₀ ≤ max 0 (∑ t ∈ range T, r t l₀) := le_max_right _ _
      _ = √(max 0 (∑ t ∈ range T, r t l₀) ^ 2) := (sqrt_sq (le_max_left _ _)).symm
      _ ≤ posPartNorm (fun l ↦ ∑ t ∈ range T, r t l) :=
          sqrt_le_sqrt (Finset.single_le_sum (f := fun l ↦ max 0 (∑ t ∈ range T, r t l) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l₀))
  have hsum_le : ∑ t ∈ range T, r t l₀ ≤ δ * T + √(Rsq * T) := hcoord.trans hpot
  calc (∑ t ∈ range T, r t l₀) / T ≤ (δ * T + √(Rsq * T)) / T :=
        div_le_div_of_nonneg_right hsum_le hTpos.le
    _ = δ + √(Rsq * T) / T := by rw [add_div, mul_div_cancel_right₀ δ hTpos.ne']
    _ = δ + √Rsq / √T := by rw [sqrt_mul_div_self_eq hRsq hTpos]

/-- Exact-oracle coordinate bound directly invoking `CslibFrontier`'s
`Cslib.MachineLearning.OnlineLearning.Experts.blackwell_orthant_coord_le`. -/
theorem blackwell_exact_coord_le {r : ℕ → L → ℝ} {Rsq : ℝ} (hRsq : 0 ≤ Rsq) {T : ℕ} (hT : 0 < T)
    (hnorm : ∀ t < T, ∑ l : L, r t l ^ 2 ≤ Rsq)
    (hstep : ∀ t < T,
      ∑ l : L, blackwellUnitDir (fun k ↦ ∑ s ∈ range t, r s k) l * r t l ≤ 0) (l₀ : L) :
    (∑ t ∈ range T, r t l₀) / T ≤ √Rsq / √T := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hB : ∀ t < T, ∑ l : L, max 0 (∑ s ∈ range t, r s l) * r t l ≤ 0 := fun t ht ↦ by
    rw [sum_posPart_mul_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (posPartNorm_nonneg _) (hstep t ht)
  have hcs := blackwell_orthant_coord_le hB l₀
  have hsum_norm : ∑ t ∈ range T, ∑ l : L, r t l ^ 2 ≤ Rsq * T := by
    calc ∑ t ∈ range T, ∑ l : L, r t l ^ 2 ≤ ∑ _t ∈ range T, Rsq :=
          Finset.sum_le_sum fun t ht ↦ hnorm t (Finset.mem_range.mp ht)
      _ = Rsq * T := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hle : ∑ t ∈ range T, r t l₀ ≤ √(Rsq * T) := hcs.trans (sqrt_le_sqrt hsum_norm)
  calc (∑ t ∈ range T, r t l₀) / T ≤ √(Rsq * T) / T :=
        div_le_div_of_nonneg_right hle hTpos.le
    _ = √Rsq / √T := sqrt_mul_div_self_eq hRsq hTpos

/-- Cumulative payoff sum state `S_t = ∑_{s < t} v(x_s)` of the Blackwell iterative algorithm
querying `oracle` at `blackwellUnitDir S_t` at each round `t`. -/
noncomputable def blackwellState {X : Type*} (v : X → L → ℝ) (oracle : (L → ℝ) → X) :
    ℕ → L → ℝ
  | 0 => fun _ ↦ 0
  | t + 1 => fun l ↦
      blackwellState v oracle t l + v (oracle (blackwellUnitDir (blackwellState v oracle t))) l

/-- Round-`t` strategy `x^{(t)}` produced by querying `oracle` at `blackwellUnitDir S_t`. -/
noncomputable def blackwellIterate {X : Type*} (v : X → L → ℝ) (oracle : (L → ℝ) → X) (t : ℕ) :
    X :=
  oracle (blackwellUnitDir (blackwellState v oracle t))

/-- `blackwellState` equals the cumulative sum of the first `t` oracle outputs. -/
theorem blackwellState_eq_sum {X : Type*} (v : X → L → ℝ) (oracle : (L → ℝ) → X) (t : ℕ) (l : L) :
    blackwellState v oracle t l = ∑ s ∈ range t, v (blackwellIterate v oracle s) l := by
  induction t with
  | zero => simp [blackwellState]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

/-- Explicit Blackwell approachability algorithm (`main.tex:1351-1370`): runs `T` queries to the
halfspace oracle and returns the uniform time-average distribution `timeAverage`. -/
noncomputable def blackwellAlgorithm {X : Type*} (v : Convexity.StdSimplex ℝ X → L → ℝ)
    (oracle : (L → ℝ) → Convexity.StdSimplex ℝ X) (T : ℕ) (hT : 0 < T) :
    Convexity.StdSimplex ℝ X :=
  timeAverage (blackwellIterate v oracle) T hT

/-- Explicit polynomial iteration count `max 1 ⌈(m + 1) M² / ε²⌉` for Lemma 1. -/
noncomputable def blackwellRounds (m : ℕ) (M ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (((m + 1 : ℕ) : ℝ) * M ^ 2 / ε ^ 2))

/-- `blackwellRounds` is always strictly positive. -/
theorem blackwellRounds_pos (m : ℕ) (M ε : ℝ) : 0 < blackwellRounds m M ε :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Explicit polynomial upper bound `blackwellRounds m M ε ≤ (m + 1) M² / ε² + 1`. -/
theorem blackwellRounds_le (m : ℕ) {M ε : ℝ} (hε : 0 < ε) :
    (blackwellRounds m M ε : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * M ^ 2 / ε ^ 2 + 1 := by
  unfold blackwellRounds
  have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * M ^ 2 / ε ^ 2 := by positivity
  rw [Nat.cast_max, Nat.cast_one]
  refine max_le (by linarith) ?_
  exact (Nat.ceil_lt_add_one hnn).le

private lemma sqrt_div_sqrt_le_of_rounds {m : ℕ} {M ε : ℝ} (hε : 0 < ε) :
    √(((m + 1 : ℕ) : ℝ) * M ^ 2) / √(blackwellRounds m M ε : ℝ) ≤ ε := by
  have hTpos : (0 : ℝ) < blackwellRounds m M ε := Nat.cast_pos.mpr (blackwellRounds_pos m M ε)
  have hTge : ((m + 1 : ℕ) : ℝ) * M ^ 2 / ε ^ 2 ≤ blackwellRounds m M ε := by
    calc ((m + 1 : ℕ) : ℝ) * M ^ 2 / ε ^ 2
        ≤ (Nat.ceil (((m + 1 : ℕ) : ℝ) * M ^ 2 / ε ^ 2) : ℝ) := Nat.le_ceil _
      _ ≤ (blackwellRounds m M ε : ℝ) := by exact_mod_cast le_max_right 1 _
  have hmul : ((m + 1 : ℕ) : ℝ) * M ^ 2 ≤ ε ^ 2 * blackwellRounds m M ε := by
    have h1 := (div_le_iff₀ (sq_pos_of_pos hε)).mp hTge
    linarith
  rw [div_le_iff₀ (sqrt_pos.mpr hTpos)]
  have hsq : √(((m + 1 : ℕ) : ℝ) * M ^ 2) ≤ √(ε ^ 2 * blackwellRounds m M ε) := sqrt_le_sqrt hmul
  rwa [sqrt_mul (sq_nonneg ε), sqrt_sq hε.le] at hsq

end BlackwellAlgorithm

/-! ### Lemma 1 (`lemma:blackwell`) and Section 4.4 / Algorithm 2 relaxation -/

section LemmaBlackwell

variable {ι : Type*} {A : ι → Type*} [DecidableEq ι] [Fintype ι] [∀ i, Fintype (A i)]

/-- **Lemma 1 (`lemma:blackwell`, `main.tex:959-975`, proof at `main.tex:1325-1410`)**:
Given a general-sum game `G` with bounded utilities `|u_i| ≤ B`, objective `|ν| ≤ B`, target
`|y| ≤ B`, tolerance `ε > 0`, and an exact halfspace oracle returning `σ ∈ P(A)` with
`β · v(σ) ≤ 0` for every nonnegative `β ∈ ℝ₊^{m + 1}`, the Blackwell approachability algorithm
running for `T = blackwellRounds m (2 B) ε` oracle calls (polynomial in `1 / ε`, `m = ∑ |A_i|`,
and `B`) returns an `ε`-CCE `σ` satisfying `ν̄(σ) ≥ y - ε`.
(Whenever `y ≤ max_{x ∈ CCE} ν̄(x)`, `halfspace_satisfiable_of_isCCE` guarantees that a valid
halfspace oracle exists.) -/
theorem lemma_blackwell (G : GeneralSumGame ι A) (ν : (∀ i, A i) → ℝ) (y B ε : ℝ)
    (hε : 0 < ε)
    (hu : ∀ i a, |G.utility i a| ≤ B) (hν : ∀ a, |ν a| ≤ B) (hy : |y| ≤ B)
    (oracle : (BlackwellCoord ι A → ℝ) → Convexity.StdSimplex ℝ (∀ i, A i))
    (horacle : ∀ β : BlackwellCoord ι A → ℝ, (∀ l, 0 ≤ β l) →
      ∑ l, β l * blackwellVec G ν y (oracle β) l ≤ 0) :
    let m := ∑ i : ι, Fintype.card (A i)
    let T := blackwellRounds m (2 * B) ε
    let σ := blackwellAlgorithm (blackwellVec G ν y) oracle T (blackwellRounds_pos m (2 * B) ε)
    IsEpsCCE G (fun _ ↦ ε) σ ∧ y - ε ≤ expectedPayoff σ ν := by
  intro m T σ
  rw [← blackwellVec_le_iff]
  intro l₀
  have hTpos : 0 < T := blackwellRounds_pos m (2 * B) ε
  dsimp only [σ]
  unfold blackwellAlgorithm
  rw [blackwellVec_timeAverage]
  have hRsq : 0 ≤ ((m + 1 : ℕ) : ℝ) * (2 * B) ^ 2 := by positivity
  have hnorm : ∀ t < T, ∑ l : BlackwellCoord ι A,
      blackwellVec G ν y (blackwellIterate (blackwellVec G ν y) oracle t) l ^ 2 ≤
        ((m + 1 : ℕ) : ℝ) * (2 * B) ^ 2 := fun t _ ↦ by
    calc ∑ l : BlackwellCoord ι A,
          blackwellVec G ν y (blackwellIterate (blackwellVec G ν y) oracle t) l ^ 2
        ≤ ∑ _l : BlackwellCoord ι A, (2 * B) ^ 2 := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have habs := abs_blackwellVec_le hu hν hy
            (blackwellIterate (blackwellVec G ν y) oracle t) l
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rwa [sq_abs] at hsq
      _ = ((m + 1 : ℕ) : ℝ) * (2 * B) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, card_blackwellCoord, nsmul_eq_mul]
  have hstep : ∀ t < T, ∑ l : BlackwellCoord ι A,
      blackwellUnitDir (fun k ↦ ∑ s ∈ range t,
        blackwellVec G ν y (blackwellIterate (blackwellVec G ν y) oracle s) k) l *
      blackwellVec G ν y (blackwellIterate (blackwellVec G ν y) oracle t) l ≤ 0 := fun t _ ↦ by
    have hfun : (fun k ↦ ∑ s ∈ range t,
        blackwellVec G ν y (blackwellIterate (blackwellVec G ν y) oracle s) k) =
        blackwellState (blackwellVec G ν y) oracle t :=
      funext fun k ↦ (blackwellState_eq_sum (blackwellVec G ν y) oracle t k).symm
    rw [hfun]
    exact horacle _ (blackwellUnitDir_nonneg _)
  exact (blackwell_exact_coord_le hRsq hTpos hnorm hstep l₀).trans
    (sqrt_div_sqrt_le_of_rounds hε)

/-- **Approximate-oracle Lemma 1**: if the halfspace oracle returns `σ` satisfying
`β · v(σ) ≤ ε / 2` for every unit-ball nonnegative `β`, then `blackwellRounds m (2 B) (ε / 2)`
queries still produce an `ε`-CCE `σ` with `ν̄(σ) ≥ y - ε`. -/
theorem lemma_blackwell_approx_oracle (G : GeneralSumGame ι A) (ν : (∀ i, A i) → ℝ) (y B ε : ℝ)
    (hε : 0 < ε)
    (hu : ∀ i a, |G.utility i a| ≤ B) (hν : ∀ a, |ν a| ≤ B) (hy : |y| ≤ B)
    (oracle : (BlackwellCoord ι A → ℝ) → Convexity.StdSimplex ℝ (∀ i, A i))
    (horacle : ∀ β : BlackwellCoord ι A → ℝ,
      (∀ l, 0 ≤ β l) → (∑ l, β l ^ 2 ≤ 1) →
      ∑ l, β l * blackwellVec G ν y (oracle β) l ≤ ε / 2) :
    let m := ∑ i : ι, Fintype.card (A i)
    let T := blackwellRounds m (2 * B) (ε / 2)
    let σ := blackwellAlgorithm (blackwellVec G ν y) oracle T
      (blackwellRounds_pos m (2 * B) (ε / 2))
    IsEpsCCE G (fun _ ↦ ε) σ ∧ y - ε ≤ expectedPayoff σ ν := by
  intro m T σ
  rw [← blackwellVec_le_iff]
  intro l₀
  have hTpos : 0 < T := blackwellRounds_pos m (2 * B) (ε / 2)
  have hε2 : 0 < ε / 2 := half_pos hε
  dsimp only [σ]
  unfold blackwellAlgorithm
  rw [blackwellVec_timeAverage]
  have hRsq : 0 ≤ ((m + 1 : ℕ) : ℝ) * (2 * B) ^ 2 := by positivity
  have hnorm : ∀ t < T, ∑ l : BlackwellCoord ι A,
      blackwellVec G ν y (blackwellIterate (blackwellVec G ν y) oracle t) l ^ 2 ≤
        ((m + 1 : ℕ) : ℝ) * (2 * B) ^ 2 := fun t _ ↦ by
    calc ∑ l : BlackwellCoord ι A,
          blackwellVec G ν y (blackwellIterate (blackwellVec G ν y) oracle t) l ^ 2
        ≤ ∑ _l : BlackwellCoord ι A, (2 * B) ^ 2 := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have habs := abs_blackwellVec_le hu hν hy
            (blackwellIterate (blackwellVec G ν y) oracle t) l
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rwa [sq_abs] at hsq
      _ = ((m + 1 : ℕ) : ℝ) * (2 * B) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, card_blackwellCoord, nsmul_eq_mul]
  have hstep : ∀ t < T, ∑ l : BlackwellCoord ι A,
      blackwellUnitDir (fun k ↦ ∑ s ∈ range t,
        blackwellVec G ν y (blackwellIterate (blackwellVec G ν y) oracle s) k) l *
      blackwellVec G ν y (blackwellIterate (blackwellVec G ν y) oracle t) l ≤ ε / 2 := fun t _ ↦ by
    have hfun : (fun k ↦ ∑ s ∈ range t,
        blackwellVec G ν y (blackwellIterate (blackwellVec G ν y) oracle s) k) =
        blackwellState (blackwellVec G ν y) oracle t :=
      funext fun k ↦ (blackwellState_eq_sum (blackwellVec G ν y) oracle t k).symm
    rw [hfun]
    exact horacle _ (blackwellUnitDir_nonneg _) (sum_sq_blackwellUnitDir_le_one _)
  have hbd := blackwell_approx_coord_le hε2.le hRsq hTpos hnorm hstep l₀
  have hrem := sqrt_div_sqrt_le_of_rounds (m := m) (M := 2 * B) (ε := ε / 2) hε2
  linarith

/-- **Section 4.4 / Algorithm 2 relaxation (`main.tex:1057-1065`, `1764-1808`)**:
running the Blackwell approachability algorithm on `relaxedBlackwellVec G ν ε₀ y` for
`blackwellRounds m (2 B + E) ε` exact halfspace oracle calls produces an `(ε₀ + ε)`-CCE `σ` with
`ν̄(σ) ≥ y - ε`. -/
theorem algorithm_theoryinner_blackwell_guarantee (G : GeneralSumGame ι A) (ν : (∀ i, A i) → ℝ)
    (ε₀ : ι → ℝ) (y B E ε : ℝ) (hE : 0 ≤ E) (hε : 0 < ε)
    (hu : ∀ i a, |G.utility i a| ≤ B) (hν : ∀ a, |ν a| ≤ B) (hy : |y| ≤ B)
    (hε₀ : ∀ i, |ε₀ i| ≤ E)
    (oracle : (BlackwellCoord ι A → ℝ) → Convexity.StdSimplex ℝ (∀ i, A i))
    (horacle : ∀ β : BlackwellCoord ι A → ℝ, (∀ l, 0 ≤ β l) →
      ∑ l, β l * relaxedBlackwellVec G ν ε₀ y (oracle β) l ≤ 0) :
    let m := ∑ i : ι, Fintype.card (A i)
    let T := blackwellRounds m (2 * B + E) ε
    let σ := blackwellAlgorithm (relaxedBlackwellVec G ν ε₀ y) oracle T
      (blackwellRounds_pos m (2 * B + E) ε)
    IsEpsCCE G (fun i ↦ ε₀ i + ε) σ ∧ y - ε ≤ expectedPayoff σ ν := by
  intro m T σ
  rw [← relaxedBlackwellVec_le_iff]
  intro l₀
  have hTpos : 0 < T := blackwellRounds_pos m (2 * B + E) ε
  dsimp only [σ]
  unfold blackwellAlgorithm
  rw [relaxedBlackwellVec_timeAverage]
  have hRsq : 0 ≤ ((m + 1 : ℕ) : ℝ) * (2 * B + E) ^ 2 := by positivity
  have hnorm : ∀ t < T, ∑ l : BlackwellCoord ι A,
      relaxedBlackwellVec G ν ε₀ y
        (blackwellIterate (relaxedBlackwellVec G ν ε₀ y) oracle t) l ^ 2 ≤
        ((m + 1 : ℕ) : ℝ) * (2 * B + E) ^ 2 := fun t _ ↦ by
    calc ∑ l : BlackwellCoord ι A,
          relaxedBlackwellVec G ν ε₀ y
            (blackwellIterate (relaxedBlackwellVec G ν ε₀ y) oracle t) l ^ 2
        ≤ ∑ _l : BlackwellCoord ι A, (2 * B + E) ^ 2 := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have habs := abs_relaxedBlackwellVec_le hu hν hy hε₀ hE
            (blackwellIterate (relaxedBlackwellVec G ν ε₀ y) oracle t) l
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rwa [sq_abs] at hsq
      _ = ((m + 1 : ℕ) : ℝ) * (2 * B + E) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, card_blackwellCoord, nsmul_eq_mul]
  have hstep : ∀ t < T, ∑ l : BlackwellCoord ι A,
      blackwellUnitDir (fun k ↦ ∑ s ∈ range t,
        relaxedBlackwellVec G ν ε₀ y
          (blackwellIterate (relaxedBlackwellVec G ν ε₀ y) oracle s) k) l *
      relaxedBlackwellVec G ν ε₀ y
        (blackwellIterate (relaxedBlackwellVec G ν ε₀ y) oracle t) l ≤ 0 := fun t _ ↦ by
    have hfun : (fun k ↦ ∑ s ∈ range t,
        relaxedBlackwellVec G ν ε₀ y
          (blackwellIterate (relaxedBlackwellVec G ν ε₀ y) oracle s) k) =
        blackwellState (relaxedBlackwellVec G ν ε₀ y) oracle t :=
      funext fun k ↦ (blackwellState_eq_sum (relaxedBlackwellVec G ν ε₀ y) oracle t k).symm
    rw [hfun]
    exact horacle _ (blackwellUnitDir_nonneg _)
  exact (blackwell_exact_coord_le hRsq hTpos hnorm hstep l₀).trans
    (sqrt_div_sqrt_le_of_rounds hε)

end LemmaBlackwell

/-! ### Halfspace-to-cost algebraic identity (`main.tex:1431-1444`) and Lagrangian duality -/

section HalfspaceAndLagrangian

variable {ι : Type*} {A : ι → Type*} [DecidableEq ι] [Fintype ι] [∀ i, Fintype (A i)]

/-- The `ℓ₁` weight `‖β_i‖₁ = ∑_{aᵢ} β(i, aᵢ)` of agent `i`'s block in `β : BlackwellCoord ι A → ℝ`.
-/
def agentWeightSum (β : BlackwellCoord ι A → ℝ) (i : ι) : ℝ :=
  ∑ aᵢ : A i, β (Sum.inl ⟨i, aᵢ⟩)

/-- The weighted deviation term `∑_{aᵢ} β(i, aᵢ) ū_i(aᵢ, σ_{-i})`, equal to
`‖β_i‖₁ * ū_i(β_i / ‖β_i‖₁, σ_{-i})` whenever `‖β_i‖₁ ≠ 0` (avoiding division by zero when
`‖β_i‖₁ = 0`). -/
def weightedDeviationUtility (G : GeneralSumGame ι A) (β : BlackwellCoord ι A → ℝ)
    (σ : Convexity.StdSimplex ℝ (∀ i, A i)) (i : ι) : ℝ :=
  ∑ aᵢ : A i, β (Sum.inl ⟨i, aᵢ⟩) * deviationUtility G σ i aᵢ

/-- Auxiliary social cost `C(σ)` from the proof of Lemma 2 (`main.tex:1441-1444`):
`C(σ) = -β_{m+1} ν̄(σ) - ∑_i (‖β_i‖₁ ū_i(σ) - ∑_{aᵢ} β(i, aᵢ) ū_i(aᵢ, σ_{-i}))`. -/
def halfspaceSocialCost (G : GeneralSumGame ι A) (ν : (∀ i, A i) → ℝ)
    (β : BlackwellCoord ι A → ℝ) (σ : Convexity.StdSimplex ℝ (∀ i, A i)) : ℝ :=
  -β (Sum.inr ()) * expectedPayoff σ ν -
    ∑ i : ι, (agentWeightSum β i * expectedUtility G σ i - weightedDeviationUtility G β σ i)

/-- Point-mass evaluation of `halfspaceSocialCost` at a pure strategy profile `s`. -/
theorem halfspaceSocialCost_single (G : GeneralSumGame ι A) (ν : (∀ i, A i) → ℝ)
    (β : BlackwellCoord ι A → ℝ) (s : ∀ i, A i) :
    halfspaceSocialCost G ν β (Convexity.StdSimplex.single s) =
      -β (Sum.inr ()) * ν s -
        ∑ i : ι, ((∑ aᵢ : A i, β (Sum.inl ⟨i, aᵢ⟩)) * G.utility i s -
          ∑ aᵢ : A i, β (Sum.inl ⟨i, aᵢ⟩) * G.utility i (update s i aᵢ)) := by
  simp only [halfspaceSocialCost, agentWeightSum, weightedDeviationUtility,
    expectedUtility_eq_expectedPayoff, deviationUtility_eq_expectedPayoff, expectedPayoff_single]

/-- **Algebraic identity (`main.tex:1431-1444`)**: for every `β : BlackwellCoord ι A → ℝ`, `y : ℝ`,
and joint distribution `σ`, `β · v(σ) = C(σ) + β_{m+1} y`. -/
theorem halfspace_dot_eq_cost_add (G : GeneralSumGame ι A) (ν : (∀ i, A i) → ℝ)
    (β : BlackwellCoord ι A → ℝ) (y : ℝ) (σ : Convexity.StdSimplex ℝ (∀ i, A i)) :
    ∑ l : BlackwellCoord ι A, β l * blackwellVec G ν y σ l =
      halfspaceSocialCost G ν β σ + β (Sum.inr ()) * y := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  have hunit : ∑ u : Unit, β (Sum.inr u) * blackwellVec G ν y σ (Sum.inr u) =
      β (Sum.inr ()) * (y - expectedPayoff σ ν) := by
    simp [blackwellVec_inr]
  rw [hunit]
  simp only [blackwellVec_inl, actionRegret_eq_sub, halfspaceSocialCost, agentWeightSum,
    weightedDeviationUtility]
  have hinner : ∀ i : ι,
      ∑ aᵢ : A i, β (Sum.inl ⟨i, aᵢ⟩) * (deviationUtility G σ i aᵢ - expectedUtility G σ i) =
        -((∑ aᵢ : A i, β (Sum.inl ⟨i, aᵢ⟩)) * expectedUtility G σ i -
          ∑ aᵢ : A i, β (Sum.inl ⟨i, aᵢ⟩) * deviationUtility G σ i aᵢ) := fun i ↦ by
    have hmul : (∑ aᵢ : A i, β (Sum.inl ⟨i, aᵢ⟩)) * expectedUtility G σ i =
        ∑ aᵢ : A i, β (Sum.inl ⟨i, aᵢ⟩) * expectedUtility G σ i := Finset.sum_mul _ _ _
    rw [hmul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun aᵢ _ ↦ by ring
  simp_rw [hinner, Finset.sum_neg_distrib]
  ring

/-- **Weak duality for the Lagrangian relaxation of worst-case `ε`-CCE sampling** (`eq:lagdual`,
`main.tex:1100-1107`, with the corrected `+` sign on `∑_i λ_i (Reg_i(σ) - ε_i)` so that infeasible
points incur a positive penalty): for every `λ ≥ 0` and every `σ ∈ CCE_ε`,
`ū_0(σ) + ∑_i λ_i (Reg_i(σ) - ε_i) ≤ ū_0(σ)`. Consequently, minimizing the Lagrangian over all
`σ ∈ P(A)` for any fixed `λ ≥ 0` yields a valid lower bound on `min_{σ ∈ CCE_ε} ū_0(σ)`. -/
theorem lagrangian_weak_duality [∀ i, Nonempty (A i)] (G : GeneralSumGame ι A)
    (u₀ : (∀ i, A i) → ℝ) (ε lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    {σ : Convexity.StdSimplex ℝ (∀ i, A i)} (hσ : IsEpsCCE G ε σ) :
    expectedPayoff σ u₀ + ∑ i : ι, lam i * (maxRegret G σ i - ε i) ≤ expectedPayoff σ u₀ := by
  have hreg := isEpsCCE_iff_forall_maxRegret_le.mp hσ
  have hsum : ∑ i : ι, lam i * (maxRegret G σ i - ε i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam i) (sub_nonpos.mpr (hreg i))
  linarith

end HalfspaceAndLagrangian

end Papers.arxiv_2106_05492
