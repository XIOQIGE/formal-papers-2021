module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Fedor V. Fomin, Petr
   A. Golovach, Nidhi Purohit, Kirill Simonov, "FPT Approximation for Fair Minimum-Load
   Clustering", arXiv:2107.09481, https://arxiv.org/abs/2107.09481. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2107_09481.Defs
public import Papers.arxiv_2107_09481.EuclideanMedian
public import Papers.arxiv_2107_09481.MetricCenters

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean Center List Sampling (Theorem `thm:euclidean_centers`)

Self-contained formalization of Theorem `thm:euclidean_centers` (`main.tex:699–711`, adapting
Bhattacharya–Jaiswal–Kumar [Bhattacharya2018] Invariant $P(i)$ to the minimum-load objective)
together with the constructive distinct-center perturbation lemma used in Theorem `thm:fpt_approx`.

## Main definitions

* `mixHalfPMF`: equal-weight $(1/2, 1/2)$ mixture of two `PMF`s.
* `euclidBlockSize`, `euclideanStepPMF`, `euclideanCenterListPMF`: the randomized
  $2^{\tilde{O}(k / \epsilon^4)}$-size candidate center-list algorithm in $\mathbb{R}^d$
  (Theorem `thm:euclidean_centers`).
* `perturbTupleDistinct`: constructive deterministic perturbation turning any $k$-tuple in
  $\mathbb{R}^d$ ($d \ge 1$) into an injective $k$-tuple with displacement at most $\delta$.

## Main results

* `toOuterMeasure_mixHalfPMF_toReal`: exact event probability formula for `mixHalfPMF`.
* `euclideanCenterListPMF_length_le` and `euclideanCenterListPMF_length_asymptotic`:
  candidate list size bound $2^{\tilde{O}(k / \epsilon^4)}$.
* `euclideanCenterListPMF_spec` (Theorem `thm:euclidean_centers`, `main.tex:699–711`):
  with probability at least $1/2$, the list contains a $k$-tuple `c` satisfying Invariant $P(k)$
  and achieving $\mathrm{cost}_c(\mathbb{P}^*) \le (1 + \epsilon) \max_i \mathrm{cost}(P_i^*)$.
* `perturbTupleDistinct_injective`, `perturbTupleDistinct_dist_le`, and
  `permClusteringCost_perturbTupleDistinct_le`: injectivity and cost stability of
  `perturbTupleDistinct`.
-/

public section

namespace Papers.arxiv_2107_09481

open scoped ENNReal
open Cslib.Probability.PMF

section MixturePMF

variable {α : Type*}

/-- Equal-weight $(1/2, 1/2)$ mixture of two probability mass functions. -/
noncomputable def mixHalfPMF (μ₁ μ₂ : PMF α) : PMF α :=
  (uniformOfFinset (Finset.univ : Finset Bool) Finset.univ_nonempty).bind fun b ↦
    if b then μ₁ else μ₂

/-- Event probability under `mixHalfPMF` is the average of the two component probabilities. -/
theorem toOuterMeasure_mixHalfPMF_toReal (μ₁ μ₂ : PMF α) (E : Set α) :
    ((mixHalfPMF μ₁ μ₂).toOuterMeasure E).toReal =
      (1 / 2 : ℝ) * (μ₁.toOuterMeasure E).toReal + (1 / 2 : ℝ) * (μ₂.toOuterMeasure E).toReal := by
  rw [mixHalfPMF, PMF.toOuterMeasure_bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [uniformOfFinset_apply, Finset.mem_univ, ↓reduceIte, Finset.card_univ,
    Fintype.card_bool, Nat.cast_ofNat, Bool.false_eq_true]
  have h1 : (2 : ℝ≥0∞)⁻¹ * μ₁.toOuterMeasure E ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (toOuterMeasure_ne_top _ _)
  have h2 : (2 : ℝ≥0∞)⁻¹ * μ₂.toOuterMeasure E ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (toOuterMeasure_ne_top _ _)
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num

/-- Lower bound from the left component of `mixHalfPMF`. -/
theorem half_le_toOuterMeasure_mixHalfPMF_left (μ₁ μ₂ : PMF α) (E : Set α) :
    (1 / 2 : ℝ) * (μ₁.toOuterMeasure E).toReal ≤ ((mixHalfPMF μ₁ μ₂).toOuterMeasure E).toReal := by
  rw [toOuterMeasure_mixHalfPMF_toReal]
  have : 0 ≤ (1 / 2 : ℝ) * (μ₂.toOuterMeasure E).toReal :=
    mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  linarith

/-- Lower bound from the right component of `mixHalfPMF`. -/
theorem half_le_toOuterMeasure_mixHalfPMF_right (μ₁ μ₂ : PMF α) (E : Set α) :
    (1 / 2 : ℝ) * (μ₂.toOuterMeasure E).toReal ≤ ((mixHalfPMF μ₁ μ₂).toOuterMeasure E).toReal := by
  rw [toOuterMeasure_mixHalfPMF_toReal]
  have : 0 ≤ (1 / 2 : ℝ) * (μ₁.toOuterMeasure E).toReal :=
    mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  linarith

end MixturePMF

section EuclideanCenterAlgorithm

/-- Per-block sample size for `euclideanStepPMF` guaranteeing per-stage failure `≤ 1 / (2 * k)`. -/
noncomputable def euclidBlockSize (k : ℕ) (ε : ℝ) : ℕ :=
  ⌈(217600 * (k : ℝ) / ε ^ 4) *
    Real.log (2 * (k : ℝ) * ((euclidHitsCount (ε / 8) + 1 : ℕ) : ℝ))⌉₊ + 1

/-- One randomized stage of `euclideanCenterListPMF`: draws `euclidHitsCount (ε / 8) + 1` blocks
of size `euclidBlockSize k ε` from `Unif(P)` (stage `0`) or `mixHalfPMF D(C_prev) Unif(C_prev)`
(stage `j > 0`), appends `List.ofFn c`, and enumerates all `euclidMaureyCount (ε / 8)`-tuple
empirical averages. -/
noncomputable def euclideanStepPMF {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (hP : P.Nonempty) (k : ℕ) (ε : ℝ) (j : ℕ) (c : Fin j → EuclideanSpace ℝ (Fin d)) :
    PMF (List (EuclideanSpace ℝ (Fin d))) :=
  let μ : PMF (EuclideanSpace ℝ (Fin d)) :=
    if hj : j = 0 then
      uniformOfFinset P hP
    else
      let C_prev : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image c
      have hCprev : C_prev.Nonempty :=
        ⟨c ⟨0, Nat.pos_of_ne_zero hj⟩, Finset.mem_image_of_mem c (Finset.mem_univ _)⟩
      mixHalfPMF
        (weightedFinsetPMF P hP (pointSetDist C_prev) fun x _ ↦ pointSetDist_nonneg _ x)
        (uniformOfFinset C_prev hCprev)
  (iteratedBlockSamplePMF μ (euclidBlockSize k ε) (euclidHitsCount (ε / 8) + 1)).map fun S ↦
    allTupleAverages (euclidMaureyCount (ε / 8)) (S ++ List.ofFn c)

/-- Randomized $2^{\tilde{O}(k / \epsilon^4)}$-size candidate center-list generator in
$\mathbb{R}^d$ (Theorem `thm:euclidean_centers`, `main.tex:699–711`). -/
noncomputable def euclideanCenterListPMF {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (hP : P.Nonempty) (k : ℕ) (ε : ℝ) : PMF (List (Fin k → EuclideanSpace ℝ (Fin d))) :=
  iteratedBranchListPMF (euclideanStepPMF P hP k ε) k

/-- Exact branching list-size bound for `euclideanCenterListPMF`. -/
theorem euclideanCenterListPMF_length_le {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (hP : P.Nonempty) (k : ℕ) (ε : ℝ) :
    ∀ L ∈ (euclideanCenterListPMF P hP k ε).support,
      L.length ≤
        (((euclidHitsCount (ε / 8) + 1) * euclidBlockSize k ε + k) ^
          (euclidMaureyCount (ε / 8))) ^ k := by
  refine iteratedBranchListPMF_length_le k ?_
  intro j hj c cands hcands
  simp only [euclideanStepPMF, PMF.mem_support_map_iff] at hcands
  rcases hcands with ⟨S, hS, rfl⟩
  rw [allTupleAverages_length, List.length_append, List.length_ofFn,
    iteratedBlockSamplePMF_length _ _ _ S hS]
  exact Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.le_of_lt hj) _) _

/-- Explicit $2^{\tilde{O}(k / \epsilon^4)}$ asymptotic list-size bound for
`euclideanCenterListPMF` (`main.tex:700`). -/
theorem euclideanCenterListPMF_length_asymptotic {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (hP : P.Nonempty) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ L ∈ (euclideanCenterListPMF P hP k ε).support,
      (L.length : ℝ) ≤
        (2 : ℝ) ^ (20000000 * ((k : ℝ) / ε ^ 4) * Real.log (2000 * (k : ℝ) / ε)) := by
  intro L hL
  have hlen := euclideanCenterListPMF_length_le P hP k ε L hL
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hε2_pos : (0 : ℝ) < ε ^ 2 := pow_pos hε0 2
  have hε4_pos : (0 : ℝ) < ε ^ 4 := pow_pos hε0 4
  have hε4_le : ε ^ 4 ≤ 1 := by
    have h2 : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (ε ^ 2)]
  have h1_le_inv4 : (1 : ℝ) ≤ 1 / ε ^ 4 := (one_le_div hε4_pos).mpr hε4_le
  -- Bound `N = euclidMaureyCount (ε / 8) ≤ 802817 / ε^4`.
  have hN_le : (euclidMaureyCount (ε / 8) : ℝ) ≤ 802817 / ε ^ 4 := by
    have hrew : 196 / (ε / 8) ^ 4 = 802816 / ε ^ 4 := by field_simp [hε0.ne']; ring
    have hceil : (euclidMaureyCount (ε / 8) : ℝ) ≤ 196 / (ε / 8) ^ 4 + 1 := by
      rw [euclidMaureyCount_eq]
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 196 / (ε / 8) ^ 4)]
    rw [hrew] at hceil
    have hadd : 802816 / ε ^ 4 + 1 / ε ^ 4 = 802817 / ε ^ 4 := by ring
    linarith
  -- Bound `T + 1 = euclidHitsCount (ε / 8) + 1 ≤ 589826 / ε^4`.
  have hT_le : ((euclidHitsCount (ε / 8) + 1 : ℕ) : ℝ) ≤ 589826 / ε ^ 4 := by
    have hrew1 : 36 / (ε / 8) ^ 2 = 2304 / ε ^ 2 := by field_simp [hε0.ne']; ring
    have hrew2 : 4 / (ε / 8) ^ 2 = 256 / ε ^ 2 := by field_simp [hε0.ne']; ring
    have hlog : Real.log (256 / ε ^ 2) ≤ 256 / ε ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 256 / ε ^ 2)]
    have harg : (36 / (ε / 8) ^ 2) * Real.log (4 / (ε / 8) ^ 2) ≤ 589824 / ε ^ 4 := by
      rw [hrew1, hrew2]
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2304 / ε ^ 2)
      calc (2304 / ε ^ 2) * Real.log (256 / ε ^ 2)
          ≤ (2304 / ε ^ 2) * (256 / ε ^ 2) := hmul
        _ = 589824 / ε ^ 4 := by ring
    have hnn : 0 ≤ (36 / (ε / 8) ^ 2) * Real.log (4 / (ε / 8) ^ 2) := by
      rw [hrew1, hrew2]
      have hge1 : (1 : ℝ) ≤ 256 / ε ^ 2 := by
        rw [one_le_div hε2_pos]; nlinarith
      exact mul_nonneg (by positivity) (Real.log_nonneg hge1)
    have hceil : (euclidHitsCount (ε / 8) : ℝ) ≤ 589824 / ε ^ 4 + 1 := by
      rw [euclidHitsCount_eq]
      linarith [Nat.ceil_lt_add_one hnn]
    push_cast
    have hadd : 589824 / ε ^ 4 + 2 * (1 / ε ^ 4) = 589826 / ε ^ 4 := by ring
    linarith
  -- Bound `B = euclidBlockSize k ε ≤ (1000 * k / ε)^8`.
  have hk_div_ge : (1 : ℝ) ≤ (k : ℝ) / ε := by
    rw [one_le_div hε0]; linarith
  have hB_le : (euclidBlockSize k ε : ℝ) ≤ (1000 * (k : ℝ) / ε) ^ 8 := by
    set X := 2 * (k : ℝ) * ((euclidHitsCount (ε / 8) + 1 : ℕ) : ℝ)
    have hX_ge1 : (1 : ℝ) ≤ X := by
      have hT1 : (1 : ℝ) ≤ ((euclidHitsCount (ε / 8) + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos _
      nlinarith
    have hX_le : X ≤ 1179652 * (k : ℝ) / ε ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_left hT_le (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
      calc X ≤ 2 * (k : ℝ) * (589826 / ε ^ 4) := hmul
        _ = 1179652 * (k : ℝ) / ε ^ 4 := by ring
    have hlogX : Real.log X ≤ 1179652 * (k : ℝ) / ε ^ 4 := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < X)]
    have harg_le : (217600 * (k : ℝ) / ε ^ 4) * Real.log X ≤
        256692275200 * (k : ℝ) ^ 2 / ε ^ 8 := by
      have hmul := mul_le_mul_of_nonneg_left hlogX
        (by positivity : (0 : ℝ) ≤ 217600 * (k : ℝ) / ε ^ 4)
      calc (217600 * (k : ℝ) / ε ^ 4) * Real.log X
          ≤ (217600 * (k : ℝ) / ε ^ 4) * (1179652 * (k : ℝ) / ε ^ 4) := hmul
        _ = 256692275200 * (k : ℝ) ^ 2 / ε ^ 8 := by ring
    have harg_nn : 0 ≤ (217600 * (k : ℝ) / ε ^ 4) * Real.log X :=
      mul_nonneg (by positivity) (Real.log_nonneg hX_ge1)
    have hceil : (euclidBlockSize k ε : ℝ) ≤ 256692275200 * (k : ℝ) ^ 2 / ε ^ 8 + 2 := by
      unfold euclidBlockSize
      rw [Nat.cast_add, Nat.cast_one]
      have hlt : (⌈(217600 * (k : ℝ) / ε ^ 4) * Real.log X⌉₊ : ℝ) <
          (217600 * (k : ℝ) / ε ^ 4) * Real.log X + 1 := Nat.ceil_lt_add_one harg_nn
      dsimp only [X] at hlt harg_le
      linarith
    have hpow8_ge : (k : ℝ) ^ 2 / ε ^ 8 ≤ ((k : ℝ) / ε) ^ 8 := by
      have hk6 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := by
        have hk2_nn : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
        have hk1_pow : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hk1
        nlinarith [show (k : ℝ) ^ 8 = (k : ℝ) ^ 2 * (k : ℝ) ^ 6 by ring]
      rw [div_pow]
      exact div_le_div_of_nonneg_right hk6 (by positivity)
    have h1_le_pow8 : (1 : ℝ) ≤ ((k : ℝ) / ε) ^ 8 := one_le_pow₀ hk_div_ge
    have hbig : (256692275202 : ℝ) * ((k : ℝ) / ε) ^ 8 ≤ (1000 * (k : ℝ) / ε) ^ 8 := by
      have hrew : (1000 * (k : ℝ) / ε) ^ 8 = (1000 : ℝ) ^ 8 * ((k : ℝ) / ε) ^ 8 := by ring
      rw [hrew]
      have hnum : (256692275202 : ℝ) ≤ (1000 : ℝ) ^ 8 := by norm_num
      exact mul_le_mul_of_nonneg_right hnum (by positivity)
    have hscaled : 256692275200 * (k : ℝ) ^ 2 / ε ^ 8 ≤ 256692275200 * ((k : ℝ) / ε) ^ 8 := by
      have := mul_le_mul_of_nonneg_left hpow8_ge (by norm_num : (0 : ℝ) ≤ 256692275200)
      have hrew : 256692275200 * ((k : ℝ) ^ 2 / ε ^ 8) = 256692275200 * (k : ℝ) ^ 2 / ε ^ 8 := by
        ring
      linarith
    linarith
  -- Bound pool base `M_pool ≤ (2000 * k / ε)^12`.
  have hT_le_pow4 : ((euclidHitsCount (ε / 8) + 1 : ℕ) : ℝ) ≤ (1000 * (k : ℝ) / ε) ^ 4 := by
    have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
    have h1 : 589826 / ε ^ 4 ≤ 589826 * ((k : ℝ) / ε) ^ 4 := by
      rw [div_pow, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hε4_pos.le
    have h2 : (589826 : ℝ) * ((k : ℝ) / ε) ^ 4 ≤ (1000 * (k : ℝ) / ε) ^ 4 := by
      have hrew : (1000 * (k : ℝ) / ε) ^ 4 = (1000 : ℝ) ^ 4 * ((k : ℝ) / ε) ^ 4 := by ring
      rw [hrew]
      have hnum : (589826 : ℝ) ≤ (1000 : ℝ) ^ 4 := by norm_num
      exact mul_le_mul_of_nonneg_right hnum (by positivity)
    linarith
  have hpool_le : (((euclidHitsCount (ε / 8) + 1) * euclidBlockSize k ε + k : ℕ) : ℝ) ≤
      (2000 * (k : ℝ) / ε) ^ 12 := by
    have hprod : ((euclidHitsCount (ε / 8) + 1 : ℕ) : ℝ) * (euclidBlockSize k ε : ℝ) ≤
        (1000 * (k : ℝ) / ε) ^ 12 := by
      have hmul := mul_le_mul hT_le_pow4 hB_le (Nat.cast_nonneg _) (by positivity)
      calc ((euclidHitsCount (ε / 8) + 1 : ℕ) : ℝ) * (euclidBlockSize k ε : ℝ)
          ≤ (1000 * (k : ℝ) / ε) ^ 4 * (1000 * (k : ℝ) / ε) ^ 8 := hmul
        _ = (1000 * (k : ℝ) / ε) ^ 12 := by ring
    have hk_le12 : (k : ℝ) ≤ (1000 * (k : ℝ) / ε) ^ 12 := by
      have h1 : (k : ℝ) ≤ 1000 * (k : ℝ) / ε := by
        rw [le_div_iff₀ hε0]; nlinarith
      have hge1 : (1 : ℝ) ≤ 1000 * (k : ℝ) / ε := by linarith
      exact le_trans h1 (le_self_pow₀ hge1 (by norm_num))
    have h2pow : 2 * (1000 * (k : ℝ) / ε) ^ 12 ≤ (2000 * (k : ℝ) / ε) ^ 12 := by
      have hrew : (2000 * (k : ℝ) / ε) ^ 12 = (2 : ℝ) ^ 12 * (1000 * (k : ℝ) / ε) ^ 12 := by ring
      rw [hrew]
      have hnum : (2 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
      exact mul_le_mul_of_nonneg_right hnum (by positivity)
    rw [Nat.cast_add, Nat.cast_mul]
    linarith
  -- Combine into `2 ^ (20000000 * (k / ε^4) * log (2000 * k / ε))`.
  set base : ℝ := 2000 * (k : ℝ) / ε
  have hbase_ge1 : (1 : ℝ) ≤ base := by
    dsimp only [base]; rw [one_le_div hε0]; linarith
  have hbase_pos : 0 < base := by linarith
  have hlog_nn : 0 ≤ Real.log base := Real.log_nonneg hbase_ge1
  have hlen_real : (L.length : ℝ) ≤ (base ^ 12) ^ (euclidMaureyCount (ε / 8) * k) := by
    have h1 : (L.length : ℝ) ≤
        ((((euclidHitsCount (ε / 8) + 1) * euclidBlockSize k ε + k : ℕ) : ℝ) ^
          (euclidMaureyCount (ε / 8))) ^ k := by exact_mod_cast hlen
    rw [← pow_mul] at h1
    exact le_trans h1 (pow_le_pow_left₀ (by positivity) hpool_le _)
  have hbase_exp : (base ^ 12) ^ (euclidMaureyCount (ε / 8) * k) =
      Real.exp (12 * ((euclidMaureyCount (ε / 8) : ℝ) * (k : ℝ)) * Real.log base) := by
    rw [← pow_mul, ← Real.rpow_natCast base, Real.rpow_def_of_pos hbase_pos]
    congr 1
    push_cast
    ring
  rw [hbase_exp] at hlen_real
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine le_trans hlen_real (Real.exp_le_exp.mpr ?_)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h1 : 12 * ((euclidMaureyCount (ε / 8) : ℝ) * (k : ℝ)) ≤
      10000000 * ((k : ℝ) / ε ^ 4) := by
    have hmul := mul_le_mul_of_nonneg_right hN_le (by positivity : (0 : ℝ) ≤ (k : ℝ))
    have hrew : (802817 / ε ^ 4) * (k : ℝ) = 802817 * ((k : ℝ) / ε ^ 4) := by ring
    have hnn : (0 : ℝ) ≤ (k : ℝ) / ε ^ 4 := by positivity
    linarith
  have h2 : 12 * ((euclidMaureyCount (ε / 8) : ℝ) * (k : ℝ)) * Real.log base ≤
      10000000 * ((k : ℝ) / ε ^ 4) * Real.log base :=
    mul_le_mul_of_nonneg_right h1 hlog_nn
  have h3 : 10000000 * ((k : ℝ) / ε ^ 4) * Real.log base ≤
      Real.log 2 * (20000000 * ((k : ℝ) / ε ^ 4) * Real.log base) := by
    have hnn : 0 ≤ (k : ℝ) / ε ^ 4 * Real.log base := mul_nonneg (by positivity) hlog_nn
    nlinarith
  linarith

/-- Two-regime snapping displacement bound: snapping points of `Or` within threshold
`τ = (ε^2 / 100) * (W / |Or|)` to `C_prev` moves total distance at most
`(ε / 20) * cost_{cOpt}(Or)`, unconditionally including `cost_{cOpt}(Or) = 0`. -/
private theorem partialSnap_displacement_le {d : ℕ}
    (Or C_prev : Finset (EuclideanSpace ℝ (Fin d))) (hOr : Or.Nonempty)
    (cOpt : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let W := ∑ x ∈ Or, pointSetDist C_prev x
    let τ := (ε ^ 2 / 100) * (W / (Or.card : ℝ))
    ∑ x ∈ Or.filter (fun x ↦ pointSetDist C_prev x ≤ τ), pointSetDist C_prev x ≤
      (ε / 20) * clusterCost cOpt Or := by
  intro W τ
  have hOr_pos_r : (0 : ℝ) < (Or.card : ℝ) := Nat.cast_pos.mpr hOr.card_pos
  have hopt_nn : 0 ≤ clusterCost cOpt Or := clusterCost_nonneg _ _
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun x _ ↦ pointSetDist_nonneg _ _
  have hτ_nn : 0 ≤ τ := by positivity
  set Rr : ℝ := pointSetDist C_prev cOpt
  set rbar : ℝ := clusterCost cOpt Or / (Or.card : ℝ)
  have hWr_tri : W ≤ clusterCost cOpt Or + (Or.card : ℝ) * Rr := by
    rw [clusterCost_eq_sum]
    calc W ≤ ∑ x ∈ Or, (dist x cOpt + Rr) :=
          Finset.sum_le_sum fun x _ ↦ pointSetDist_triangle C_prev x cOpt
      _ = (∑ x ∈ Or, dist x cOpt) + (Or.card : ℝ) * Rr := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hopt_eq_rbar : clusterCost cOpt Or = (Or.card : ℝ) * rbar := by
    dsimp only [rbar]; field_simp [hOr_pos_r.ne']
  by_cases hReg : Rr ≤ (4 / ε) * rbar
  · have hWr_opt : W ≤ (5 / ε) * clusterCost cOpt Or := by
      have h1 : (Or.card : ℝ) * Rr ≤ (Or.card : ℝ) * ((4 / ε) * rbar) :=
        mul_le_mul_of_nonneg_left hReg hOr_pos_r.le
      have h2 : (Or.card : ℝ) * ((4 / ε) * rbar) = (4 / ε) * clusterCost cOpt Or := by
        rw [hopt_eq_rbar]; ring
      have h3 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1.le
      have hrew : (1 / ε) * clusterCost cOpt Or + (4 / ε) * clusterCost cOpt Or =
          (5 / ε) * clusterCost cOpt Or := by ring
      nlinarith
    have hΔ_tau :
        ∑ x ∈ Or.filter (fun x ↦ pointSetDist C_prev x ≤ τ), pointSetDist C_prev x ≤
          (ε ^ 2 / 100) * W := by
      set F := Or.filter (fun x ↦ pointSetDist C_prev x ≤ τ)
      calc ∑ x ∈ F, pointSetDist C_prev x
          ≤ ∑ _x ∈ F, τ := Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
        _ = (F.card : ℝ) * τ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Or.card : ℝ) * τ :=
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) hτ_nn
        _ = (ε ^ 2 / 100) * W := by
            dsimp only [τ]
            rw [mul_left_comm, mul_div_cancel₀ _ hOr_pos_r.ne']
    have hmul := mul_le_mul_of_nonneg_left hWr_opt (by positivity : (0 : ℝ) ≤ ε ^ 2 / 100)
    have hrew : (ε ^ 2 / 100) * ((5 / ε) * clusterCost cOpt Or) =
        (ε / 20) * clusterCost cOpt Or := by
      field_simp [hε0.ne']; ring
    linarith
  · push Not at hReg
    have hRr_pos : 0 < Rr :=
      lt_of_le_of_lt (mul_nonneg (by positivity) (div_nonneg hopt_nn hOr_pos_r.le)) hReg
    have hWr_2R : W ≤ 2 * ((Or.card : ℝ) * Rr) := by
      have h1 : rbar ≤ Rr := by
        have h4 : (1 : ℝ) ≤ 4 / ε := by rw [one_le_div hε0]; linarith
        have hrbar_nn : 0 ≤ rbar := div_nonneg hopt_nn hOr_pos_r.le
        nlinarith
      have h2 : clusterCost cOpt Or ≤ (Or.card : ℝ) * Rr := by
        rw [hopt_eq_rbar]
        exact mul_le_mul_of_nonneg_left h1 hOr_pos_r.le
      linarith
    have hτ_le : τ ≤ (ε ^ 2 / 50) * Rr := by
      dsimp only [τ]
      have hdiv : W / (Or.card : ℝ) ≤ 2 * Rr := by rw [div_le_iff₀ hOr_pos_r]; linarith
      have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ ε ^ 2 / 100)
      linarith
    calc ∑ x ∈ Or.filter (fun x ↦ pointSetDist C_prev x ≤ τ), pointSetDist C_prev x
        ≤ ∑ x ∈ Or.filter (fun x ↦ pointSetDist C_prev x ≤ τ), (ε / 20) * dist x cOpt := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hx_le : pointSetDist C_prev x ≤ τ := (Finset.mem_filter.mp hx).2
          have htri := pointSetDist_triangle C_prev cOpt x
          rw [dist_comm cOpt x] at htri
          have hτ_half : τ ≤ (1 / 2) * Rr := by
            have hεsq : ε ^ 2 ≤ 1 := by nlinarith
            nlinarith
          have hdist_ge : (1 / 2) * Rr ≤ dist x cOpt := by
            change Rr ≤ dist x cOpt + pointSetDist C_prev x at htri
            linarith
          have hεsq_le : ε ^ 2 / 25 ≤ ε / 20 := by nlinarith
          have h1 : τ ≤ (ε ^ 2 / 25) * dist x cOpt := by nlinarith
          have h2 : (ε ^ 2 / 25) * dist x cOpt ≤ (ε / 20) * dist x cOpt :=
            mul_le_mul_of_nonneg_right hεsq_le dist_nonneg
          linarith
      _ = (ε / 20) * ∑ x ∈ Or.filter (fun x ↦ pointSetDist C_prev x ≤ τ), dist x cOpt :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (ε / 20) * clusterCost cOpt Or := by
          rw [clusterCost_eq_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ dist_nonneg) (by positivity)

/-- Dominance bound for `mixHalfPMF D(C_prev) Unif(C_prev)` over the partially snapped cluster
multiset `M` in Case B. -/
private theorem mixHalfPMF_dominates_partialSnap {d k : ℕ} (hk : 0 < k)
    {P Or C_prev : Finset (EuclideanSpace ℝ (Fin d))} (hP : P.Nonempty) (hOr : Or.Nonempty)
    (hCprev : C_prev.Nonempty) (hOr_sub : Or ⊆ P) (hCprev_le : C_prev.card ≤ k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hW_pos : 0 < ∑ x ∈ Or, pointSetDist C_prev x)
    (hWtot_pos : 0 < ∑ x ∈ P, pointSetDist C_prev x)
    (hWtot_le : ∑ x ∈ P, pointSetDist C_prev x ≤
      (17 * (k : ℝ) / ε) * ∑ x ∈ Or, pointSetDist C_prev x) :
    let W := ∑ x ∈ Or, pointSetDist C_prev x
    let τ := (ε ^ 2 / 100) * (W / (Or.card : ℝ))
    let e := Or.equivFin.symm
    let M : Fin Or.card → EuclideanSpace ℝ (Fin d) := fun a ↦
      if pointSetDist C_prev (e a).1 ≤ τ then nearestFacility C_prev hCprev (e a).1 else (e a).1
    let μ := mixHalfPMF
      (weightedFinsetPMF P hP (pointSetDist C_prev) fun x _ ↦ pointSetDist_nonneg _ x)
      (uniformOfFinset C_prev hCprev)
    ∀ A : Finset (Fin Or.card),
      (ε ^ 3 / (6800 * (k : ℝ))) * ((A.card : ℝ) / (Or.card : ℝ)) ≤
        (μ.toOuterMeasure (Set.image M (A : Set (Fin Or.card)))).toReal := by
  classical
  intro W τ e M μ A
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hOr_pos_r : (0 : ℝ) < (Or.card : ℝ) := Nat.cast_pos.mpr hOr.card_pos
  by_cases hAne : A.Nonempty
  · set A_close := A.filter fun a ↦ pointSetDist C_prev (e a).1 ≤ τ
    set A_far := A.filter fun a ↦ τ < pointSetDist C_prev (e a).1
    have hA_split : A.card = A_close.card + A_far.card := by
      have hunion : A_close ∪ A_far = A := by
        ext a
        simp only [A_close, A_far, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun ha ↦ (le_or_gt (pointSetDist C_prev (e a).1) τ).imp (And.intro ha) (And.intro ha)⟩
      have hdisj : Disjoint A_close A_far := by
        rw [Finset.disjoint_left]
        intro a h1 h2
        exact not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    by_cases hclose_big : A.card ≤ 2 * A_close.card
    · have hAc_ne : A_close.Nonempty := by
        have hpos : 0 < A_close.card := by have := hAne.card_pos; omega
        exact Finset.card_pos.mp hpos
      obtain ⟨a0, ha0⟩ := hAc_ne
      have ha0A : a0 ∈ A := (Finset.mem_filter.mp ha0).1
      have ha0_le : pointSetDist C_prev (e a0).1 ≤ τ := (Finset.mem_filter.mp ha0).2
      have hMa0_eq : M a0 = nearestFacility C_prev hCprev (e a0).1 := by
        dsimp only [M]; simp [ha0_le]
      have hMa0_C : M a0 ∈ C_prev := hMa0_eq ▸ nearestFacility_mem C_prev hCprev (e a0).1
      have hMa0_img : M a0 ∈ Set.image M (A : Set (Fin Or.card)) := ⟨a0, ha0A, rfl⟩
      have hfilt_pos : (1 : ℝ) ≤
          ((C_prev.filter (· ∈ Set.image M (A : Set (Fin Or.card)))).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨M a0, Finset.mem_filter.mpr ⟨hMa0_C, hMa0_img⟩⟩
      have hCprev_pos : (0 : ℝ) < (C_prev.card : ℝ) := Nat.cast_pos.mpr hCprev.card_pos
      have hunif_ge : 1 / (k : ℝ) ≤
          ((uniformOfFinset C_prev hCprev).toOuterMeasure
            (Set.image M (A : Set (Fin Or.card)))).toReal := by
        rw [toOuterMeasure_uniformOfFinset_toReal]
        calc 1 / (k : ℝ)
            ≤ 1 / (C_prev.card : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) hCprev_pos (by exact_mod_cast hCprev_le)
          _ ≤ ((C_prev.filter (· ∈ Set.image M (A : Set (Fin Or.card)))).card : ℝ) /
                (C_prev.card : ℝ) :=
              div_le_div_of_nonneg_right hfilt_pos hCprev_pos.le
      have hmix := half_le_toOuterMeasure_mixHalfPMF_right
        (weightedFinsetPMF P hP (pointSetDist C_prev) fun x _ ↦ pointSetDist_nonneg _ x)
        (uniformOfFinset C_prev hCprev)
        (Set.image M (A : Set (Fin Or.card)))
      have hfrac_le1 : (A.card : ℝ) / (Or.card : ℝ) ≤ 1 := by
        rw [div_le_one hOr_pos_r]
        have : A.card ≤ Fintype.card (Fin Or.card) := Finset.card_le_univ A
        rw [Fintype.card_fin] at this
        exact_mod_cast this
      have hp_le_half : ε ^ 3 / (6800 * (k : ℝ)) ≤ 1 / (2 * (k : ℝ)) := by
        have hε3 : ε ^ 3 ≤ 1 := by nlinarith [sq_nonneg ε]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h1 : (ε ^ 3 / (6800 * (k : ℝ))) * ((A.card : ℝ) / (Or.card : ℝ)) ≤
          ε ^ 3 / (6800 * (k : ℝ)) := by
        have hnn : 0 ≤ ε ^ 3 / (6800 * (k : ℝ)) := by positivity
        nlinarith
      have h2 : (1 / 2 : ℝ) * (1 / (k : ℝ)) = 1 / (2 * (k : ℝ)) := by ring
      linarith
    · have hfar_big : (A.card : ℝ) ≤ 2 * (A_far.card : ℝ) := by
        have : A.card ≤ 2 * A_far.card := by omega
        exact_mod_cast this
      have horig_inj : Function.Injective (fun a : Fin Or.card ↦ (e a).1) :=
        fun a b hab ↦ e.injective (Subtype.ext hab)
      set S_far := A_far.image fun a ↦ (e a).1
      have hSfar_sub : S_far ⊆ P.filter (· ∈ Set.image M (A : Set (Fin Or.card))) := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        have haA : a ∈ A := (Finset.mem_filter.mp ha).1
        have ha_gt : τ < pointSetDist C_prev (e a).1 := (Finset.mem_filter.mp ha).2
        have hMa : M a = (e a).1 := by dsimp only [M]; simp [not_le.mpr ha_gt]
        exact Finset.mem_filter.mpr ⟨hOr_sub (e a).2, ⟨a, haA, hMa⟩⟩
      have hSfar_wt : (A_far.card : ℝ) * τ ≤
          ∑ x ∈ P.filter (· ∈ Set.image M (A : Set (Fin Or.card))), pointSetDist C_prev x := by
        calc (A_far.card : ℝ) * τ
            = (S_far.card : ℝ) * τ := by
              rw [Finset.card_image_of_injective A_far horig_inj]
          _ = ∑ _x ∈ S_far, τ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ S_far, pointSetDist C_prev x := by
              refine Finset.sum_le_sum fun x hx ↦ ?_
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
              exact le_of_lt (Finset.mem_filter.mp ha).2
          _ ≤ ∑ x ∈ P.filter (· ∈ Set.image M (A : Set (Fin Or.card))),
                pointSetDist C_prev x :=
              Finset.sum_le_sum_of_subset_of_nonneg hSfar_sub fun _ _ _ ↦ pointSetDist_nonneg _ _
      have hwt_ge : (ε ^ 3 / (3400 * (k : ℝ))) * ((A.card : ℝ) / (Or.card : ℝ)) ≤
          ((weightedFinsetPMF P hP (pointSetDist C_prev)
            fun x _ ↦ pointSetDist_nonneg _ x).toOuterMeasure
              (Set.image M (A : Set (Fin Or.card)))).toReal := by
        rw [toOuterMeasure_weightedFinsetPMF_toReal hWtot_pos, le_div_iff₀ hWtot_pos]
        have h1 : (ε ^ 3 / (3400 * (k : ℝ))) * ((A.card : ℝ) / (Or.card : ℝ)) *
            ∑ x ∈ P, pointSetDist C_prev x ≤
            (ε ^ 3 / (3400 * (k : ℝ))) * ((A.card : ℝ) / (Or.card : ℝ)) *
              ((17 * (k : ℝ) / ε) * W) :=
          mul_le_mul_of_nonneg_left hWtot_le (by positivity)
        have h2 : (ε ^ 3 / (3400 * (k : ℝ))) * ((A.card : ℝ) / (Or.card : ℝ)) *
            ((17 * (k : ℝ) / ε) * W) =
            ((A.card : ℝ) / 2) * τ := by
          dsimp only [τ]
          field_simp [hε0.ne', hkpos.ne', hOr_pos_r.ne']
          ring
        have h3 : ((A.card : ℝ) / 2) * τ ≤ (A_far.card : ℝ) * τ :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      have hmix := half_le_toOuterMeasure_mixHalfPMF_left
        (weightedFinsetPMF P hP (pointSetDist C_prev) fun x _ ↦ pointSetDist_nonneg _ x)
        (uniformOfFinset C_prev hCprev)
        (Set.image M (A : Set (Fin Or.card)))
      have hrew : (1 / 2 : ℝ) *
          ((ε ^ 3 / (3400 * (k : ℝ))) * ((A.card : ℝ) / (Or.card : ℝ))) =
          (ε ^ 3 / (6800 * (k : ℝ))) * ((A.card : ℝ) / (Or.card : ℝ)) := by ring
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    subst hAne
    simp

/-- Single-stage Invariant-$P$ analysis for `euclideanStepPMF`: given a prefix `c : Fin j → ℝ^d`
covering clusters `σ : Fin j ↪ Fin k` with Invariant-$P$ cost bounds, `euclideanStepPMF` fails
with probability at most `1 / (2 * k)` to emit a center extending Invariant-$P$ to some uncovered
cluster `r ∉ Set.range σ`. -/
private theorem euclideanStepPMF_failure_le {d : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin d))} (hP : P.Nonempty)
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {O : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hpart : IsPartitionOf P O)
    {cOpt : Fin k → EuclideanSpace ℝ (Fin d)}
    (hcOpt : ∀ i : Fin k, clusterCost (cOpt i) (O i) = optClusterCostEuclid (O i))
    {j : ℕ} (hj : j < k) (c : Fin j → EuclideanSpace ℝ (Fin d)) (σ : Fin j ↪ Fin k)
    (hcov : ∀ m : Fin j,
      clusterCost (c m) (O (σ m)) ≤
        (1 + ε / 2) * optClusterCostEuclid (O (σ m)) +
          (ε / (2 * (k : ℝ))) * ∑ i : Fin k, optClusterCostEuclid (O i)) :
    ((euclideanStepPMF P hP k ε j c).toOuterMeasure
      {cands | ∀ x ∈ cands, ∀ r : Fin k, r ∉ Set.range σ →
        (1 + ε / 2) * optClusterCostEuclid (O r) +
          (ε / (2 * (k : ℝ))) * ∑ i : Fin k, optClusterCostEuclid (O i) <
          clusterCost x (O r)}).toReal ≤ 1 / (2 * (k : ℝ)) := by
  classical
  set δ : ℝ := ε / 8
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith
  set opt : Fin k → ℝ := fun i ↦ optClusterCostEuclid (O i)
  set TOT : ℝ := ∑ i : Fin k, opt i
  have hopt_nn : ∀ i : Fin k, 0 ≤ opt i := fun i ↦ optClusterCostEuclid_nonneg (O i)
  have hTOT_nn : 0 ≤ TOT := Finset.sum_nonneg fun i _ ↦ hopt_nn i
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hη_pos : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  set p_dom : ℝ := ε ^ 3 / (6800 * (k : ℝ))
  have hp_dom_pos : 0 < p_dom := by positivity
  have hB_ge : ⌈(4 / (p_dom * δ)) *
      Real.log (((euclidHitsCount δ + 1 : ℕ) : ℝ) / (1 / (2 * (k : ℝ))))⌉₊ ≤
      euclidBlockSize k ε := by
    have hrew1 : 4 / (p_dom * δ) = 217600 * (k : ℝ) / ε ^ 4 := by
      dsimp only [p_dom, δ]
      field_simp [hε0.ne', hkpos.ne']
      ring
    have hrew2 : ((euclidHitsCount δ + 1 : ℕ) : ℝ) / (1 / (2 * (k : ℝ))) =
        2 * (k : ℝ) * ((euclidHitsCount (ε / 8) + 1 : ℕ) : ℝ) := by
      dsimp only [δ]
      field_simp [hkpos.ne']
    rw [hrew1, hrew2]
    exact Nat.le_succ _
  set FailCands : Set (List (EuclideanSpace ℝ (Fin d))) :=
    {cands | ∀ x ∈ cands, ∀ r : Fin k, r ∉ Set.range σ →
      (1 + ε / 2) * opt r + (ε / (2 * (k : ℝ))) * TOT < clusterCost x (O r)}
  -- Split between stage `j = 0` (`Unif(P)`) and stage `j > 0` (`mixHalfPMF`).
  by_cases hj0 : j = 0
  · subst hj0
    -- Pick cluster `r : Fin k` maximizing `(O r).card`.
    have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
    obtain ⟨r, _, hr_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ (O i).card) huniv_ne
    have hcard_P : P.card = ∑ i : Fin k, (O i).card := by
      rw [← hpart.biUnion_eq, Finset.card_biUnion]
      intro a _ b _ hab
      exact hpart.disjoint hab
    have hP_le : P.card ≤ k * (O r).card := by
      calc P.card = ∑ i : Fin k, (O i).card := hcard_P
        _ ≤ ∑ _i : Fin k, (O r).card := Finset.sum_le_sum fun i _ ↦ hr_max i (Finset.mem_univ i)
        _ = k * (O r).card := by simp [Finset.sum_const]
    have hOr_pos : 0 < (O r).card := by
      have hPpos := hP.card_pos
      by_contra h0
      have hOr0 : (O r).card = 0 := Nat.eq_zero_of_not_pos h0
      rw [hOr0, mul_zero] at hP_le
      omega
    -- Represent `O r` as an indexed multiset `M : Fin (O r).card → ℝ^d`.
    let e := (O r).equivFin.symm
    let M : Fin (O r).card → EuclideanSpace ℝ (Fin d) := fun a ↦ (e a).1
    have hM_cost : ∀ q : EuclideanSpace ℝ (Fin d),
        multisetClusterCost q M = clusterCost q (O r) := by
      intro q
      rw [multisetClusterCost_eq_sum, clusterCost_eq_sum]
      calc ∑ a : Fin (O r).card, dist (e a).1 q
          = ∑ y : {x // x ∈ O r}, dist y.1 q :=
            Fintype.sum_equiv e _ (fun y ↦ dist y.1 q) (fun _ ↦ rfl)
        _ = ∑ x ∈ O r, dist x q := Finset.sum_coe_sort (O r) (fun x ↦ dist x q)
    -- `Unif(P)` dominates `p_dom · Unif(M)` because `|O r| ≥ |P| / k`.
    have hdom : ∀ A : Finset (Fin (O r).card),
        p_dom * ((A.card : ℝ) / ((O r).card : ℝ)) ≤
          ((uniformOfFinset P hP).toOuterMeasure
            (Set.image M (A : Set (Fin (O r).card)))).toReal := by
      intro A
      rw [toOuterMeasure_uniformOfFinset_toReal]
      have hM_inj : Function.Injective M := fun a b hab ↦ e.injective (Subtype.ext hab)
      have hsub : A.image M ⊆ P.filter (· ∈ Set.image M (A : Set (Fin (O r).card))) := by
        intro x hx
        obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨hpart.subset r (e a).2, ⟨a, haA, rfl⟩⟩
      have hcard_ge : (A.card : ℝ) ≤
          ((P.filter (· ∈ Set.image M (A : Set (Fin (O r).card)))).card : ℝ) := by
        have h1 : A.card = (A.image M).card := (Finset.card_image_of_injective A hM_inj).symm
        exact_mod_cast h1 ▸ Finset.card_le_card hsub
      have hP_pos_r : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
      have hOr_pos_r : (0 : ℝ) < ((O r).card : ℝ) := Nat.cast_pos.mpr hOr_pos
      have hP_le_r : (P.card : ℝ) ≤ (k : ℝ) * ((O r).card : ℝ) := by exact_mod_cast hP_le
      have hfrac : (1 / (k : ℝ)) * ((A.card : ℝ) / ((O r).card : ℝ)) ≤
          (A.card : ℝ) / (P.card : ℝ) := by
        rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) hP_pos_r,
          mul_comm ((O r).card : ℝ) (k : ℝ)]
        exact mul_le_mul_of_nonneg_left hP_le_r (Nat.cast_nonneg _)
      have hp_le : p_dom ≤ 1 / (k : ℝ) := by
        dsimp only [p_dom]
        have hε3 : ε ^ 3 ≤ 1 := by nlinarith [sq_nonneg ε]
        rw [div_le_div_iff₀ (by positivity) hkpos]
        nlinarith
      have hstep1 : p_dom * ((A.card : ℝ) / ((O r).card : ℝ)) ≤
          (1 / (k : ℝ)) * ((A.card : ℝ) / ((O r).card : ℝ)) :=
        mul_le_mul_of_nonneg_right hp_le (by positivity)
      have hstep2 : (A.card : ℝ) / (P.card : ℝ) ≤
          ((P.filter (· ∈ Set.image M (A : Set (Fin (O r).card)))).card : ℝ) / (P.card : ℝ) :=
        div_le_div_of_nonneg_right hcard_ge hP_pos_r.le
      exact le_trans hstep1 (le_trans hfrac hstep2)
    have hblock := exists_maurey_average_approx_of_blockSample hOr_pos M (cOpt r)
      (uniformOfFinset P hP) hp_dom_pos hδ0 hδ1 hη_pos hdom hB_ge
    unfold euclideanStepPMF
    simp only [↓reduceDIte, PMF.toOuterMeasure_map_apply]
    have hsub_ev : ((fun S ↦ allTupleAverages (euclidMaureyCount (ε / 8)) (S ++ List.ofFn c)) ⁻¹'
        FailCands) ⊆
        {S | ∀ g : Fin (euclidMaureyCount δ) → EuclideanSpace ℝ (Fin d), (∀ t, g t ∈ S) →
          (1 + 3 * δ / 2) * multisetClusterCost (cOpt r) M <
            multisetClusterCost ((1 / (euclidMaureyCount δ : ℝ)) • ∑ t, g t) M} := by
      intro S hS g hg
      set avg := (1 / (euclidMaureyCount δ : ℝ)) • ∑ t, g t
      have hmem : avg ∈ allTupleAverages (euclidMaureyCount (ε / 8)) (S ++ List.ofFn c) :=
        average_mem_allTupleAverages (S ++ List.ofFn c) g fun t ↦ List.mem_append_left _ (hg t)
      have hfail := hS avg hmem r (fun ⟨m, _⟩ ↦ Fin.elim0 m)
      rw [hM_cost, hM_cost, hcOpt r]
      have hTOT_term : 0 ≤ (ε / (2 * (k : ℝ))) * TOT := by positivity
      have hcoef : (1 + 3 * δ / 2) * opt r ≤ (1 + ε / 2) * opt r := by
        dsimp only [δ]
        nlinarith [hopt_nn r]
      linarith
    exact le_trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((iteratedBlockSamplePMF _ _ _).toOuterMeasure.mono hsub_ev)) hblock
  · -- Stage `j > 0`: mixture distribution `μ = mixHalfPMF D(C_prev) Unif(C_prev)`.
    set C_prev : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image c
    have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
    have hCprev : C_prev.Nonempty :=
      ⟨c ⟨0, hj_pos⟩, Finset.mem_image_of_mem c (Finset.mem_univ _)⟩
    set μ : PMF (EuclideanSpace ℝ (Fin d)) :=
      mixHalfPMF
        (weightedFinsetPMF P hP (pointSetDist C_prev) fun x _ ↦ pointSetDist_nonneg _ x)
        (uniformOfFinset C_prev hCprev)
    set U : Finset (Fin k) := Finset.univ.filter fun r ↦ r ∉ Set.range σ
    have hU_nonempty : U.Nonempty := by
      have hcard_img : (Finset.univ.image σ).card = j := by
        rw [Finset.card_image_of_injective _ σ.injective, Finset.card_univ, Fintype.card_fin]
      have hnotSub : ¬ (Finset.univ : Finset (Fin k)) ⊆ Finset.univ.image σ := by
        intro hsub
        have := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin, hcard_img] at this
        omega
      rw [Finset.not_subset] at hnotSub
      obtain ⟨r, _, hr⟩ := hnotSub
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩⟩
      simpa [Set.mem_range] using hr
    set W : Fin k → ℝ := fun i ↦ ∑ x ∈ O i, pointSetDist C_prev x
    have hW_nn : ∀ i : Fin k, 0 ≤ W i :=
      fun i ↦ Finset.sum_nonneg fun x _ ↦ pointSetDist_nonneg _ _
    -- Case A: some uncovered cluster `r ∈ U` has `W r ≤ (ε / (8 * k)) * TOT` (deterministic!).
    by_cases hCaseA : ∃ r ∈ U, W r ≤ (ε / (8 * (k : ℝ))) * TOT
    · obtain ⟨r, hrU, hWr_le⟩ := hCaseA
      have hr_uncov : r ∉ Set.range σ := (Finset.mem_filter.mp hrU).2
      have hgood_det : ∀ S : List (EuclideanSpace ℝ (Fin d)),
          ∃ x ∈ allTupleAverages (euclidMaureyCount (ε / 8)) (S ++ List.ofFn c),
            clusterCost x (O r) ≤ (1 + ε / 2) * opt r + (ε / (2 * (k : ℝ))) * TOT := by
        intro S
        by_cases hOr : (O r).Nonempty
        · let e := (O r).equivFin.symm
          let orig : Fin (O r).card → EuclideanSpace ℝ (Fin d) := fun a ↦ (e a).1
          let M : Fin (O r).card → EuclideanSpace ℝ (Fin d) :=
            fun a ↦ nearestFacility C_prev hCprev (orig a)
          have horig_cost : ∀ q, multisetClusterCost q orig = clusterCost q (O r) := by
            intro q
            rw [multisetClusterCost_eq_sum, clusterCost_eq_sum]
            calc ∑ a : Fin (O r).card, dist (e a).1 q
                = ∑ y : {x // x ∈ O r}, dist y.1 q :=
                  Fintype.sum_equiv e _ (fun y ↦ dist y.1 q) (fun _ ↦ rfl)
              _ = ∑ x ∈ O r, dist x q := Finset.sum_coe_sort (O r) (fun x ↦ dist x q)
          have hdisp : ∑ a : Fin (O r).card, dist (orig a) (M a) = W r := by
            have hpt : ∀ a : Fin (O r).card,
                dist (orig a) (M a) = pointSetDist C_prev (orig a) := by
              intro a
              obtain ⟨q0, hq0C, hq0_eq⟩ := exists_mem_pointSetDist_eq hCprev (orig a)
              exact le_antisymm
                (by rw [hq0_eq]; exact nearestFacility_le C_prev hCprev (orig a) q0 hq0C)
                (pointSetDist_le (nearestFacility_mem C_prev hCprev (orig a)) (orig a))
            simp_rw [hpt]
            calc ∑ a : Fin (O r).card, pointSetDist C_prev (e a).1
                = ∑ y : {x // x ∈ O r}, pointSetDist C_prev y.1 :=
                  Fintype.sum_equiv e _ (fun y ↦ pointSetDist C_prev y.1) (fun _ ↦ rfl)
              _ = W r := Finset.sum_coe_sort (O r) (fun x ↦ pointSetDist C_prev x)
          have hM_in : ∀ a : Fin (O r).card, M a ∈ S ++ List.ofFn c := by
            intro a
            have hmemC : M a ∈ C_prev := nearestFacility_mem C_prev hCprev (orig a)
            obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hmemC
            exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨m, hm⟩)
          obtain ⟨cM, hcM⟩ := exists_multisetGeometricMedian M
          obtain ⟨g, hgS, hg_cost⟩ := exists_maurey_average_approx_deterministic hOr.card_pos M cM
            hM_in hδ0 hδ1
          set avg := (1 / (euclidMaureyCount δ : ℝ)) • ∑ t, g t
          refine ⟨avg, average_mem_allTupleAverages (S ++ List.ofFn c) g hgS, ?_⟩
          have hcM_le : multisetClusterCost cM M ≤ opt r + W r := by
            have h1 := hcM (cOpt r)
            have h2 := multisetClusterCost_le_of_perturb (cOpt r) M orig
            have hsym : ∑ a : Fin (O r).card, dist (M a) (orig a) = W r := by
              simpa [dist_comm] using hdisp
            rw [hsym, horig_cost, hcOpt r] at h2
            linarith
          have hunsnap : clusterCost avg (O r) ≤ multisetClusterCost avg M + W r := by
            rw [← horig_cost avg, ← hdisp]
            exact multisetClusterCost_le_of_perturb avg orig M
          have hcomb : clusterCost avg (O r) ≤ (1 + 3 * δ / 2) * opt r + (2 + 3 * δ / 2) * W r := by
            have hmul := mul_le_mul_of_nonneg_left hcM_le
              (by positivity : (0 : ℝ) ≤ 1 + 3 * δ / 2)
            linarith
          have h1 : (1 + 3 * δ / 2) * opt r ≤ (1 + ε / 2) * opt r := by
            dsimp only [δ]; nlinarith [hopt_nn r]
          have h2 : (2 + 3 * δ / 2) * W r ≤ (ε / (2 * (k : ℝ))) * TOT := by
            have h3 : (2 + 3 * δ / 2) * W r ≤ 3 * W r := by
              dsimp only [δ]; nlinarith [hW_nn r]
            have h4 : 3 * W r ≤ 3 * ((ε / (8 * (k : ℝ))) * TOT) := by linarith
            have h5 : 3 * ((ε / (8 * (k : ℝ))) * TOT) ≤ (ε / (2 * (k : ℝ))) * TOT := by
              have hnn : 0 ≤ (ε / (k : ℝ)) * TOT := by positivity
              have hrew1 : 3 * ((ε / (8 * (k : ℝ))) * TOT) = (3 / 8) * ((ε / (k : ℝ)) * TOT) := by
                ring
              have hrew2 : (ε / (2 * (k : ℝ))) * TOT = (1 / 2) * ((ε / (k : ℝ)) * TOT) := by ring
              linarith
            linarith
          linarith
        · -- `O r = ∅`: constant `N`-average of `c ⟨0, hj_pos⟩` has cost `0`.
          rw [Finset.not_nonempty_iff_eq_empty] at hOr
          let g : Fin (euclidMaureyCount δ) → EuclideanSpace ℝ (Fin d) := fun _ ↦ c ⟨0, hj_pos⟩
          have hgS : ∀ t, g t ∈ S ++ List.ofFn c :=
            fun _ ↦ List.mem_append_right _ (List.mem_ofFn.mpr ⟨⟨0, hj_pos⟩, rfl⟩)
          refine ⟨(1 / (euclidMaureyCount δ : ℝ)) • ∑ t, g t,
            average_mem_allTupleAverages (S ++ List.ofFn c) g hgS, ?_⟩
          rw [hOr, clusterCost_empty]
          have h1 : 0 ≤ (1 + ε / 2) * opt r := mul_nonneg (by positivity) (hopt_nn r)
          have h2 : 0 ≤ (ε / (2 * (k : ℝ))) * TOT := by positivity
          linarith
      unfold euclideanStepPMF
      simp only [hj0, ↓reduceDIte, PMF.toOuterMeasure_map_apply]
      have hempty : ((fun S ↦ allTupleAverages (euclidMaureyCount (ε / 8)) (S ++ List.ofFn c)) ⁻¹'
          FailCands) = ∅ := by
        ext S
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hfail
        obtain ⟨x, hx, hcost⟩ := hgood_det S
        exact not_lt_of_ge hcost (hfail x hx r hr_uncov)
      rw [hempty]
      simp
    · -- Case B: every `r ∈ U` has `(ε / (8 * k)) * TOT < W r`. Pick `r ∈ U` maximizing `W r`.
      push Not at hCaseA
      obtain ⟨r, hrU, hr_max⟩ := Finset.exists_max_image U W hU_nonempty
      have hr_uncov : r ∉ Set.range σ := (Finset.mem_filter.mp hrU).2
      have hWr_lb : (ε / (8 * (k : ℝ))) * TOT < W r := hCaseA r hrU
      have hWr_pos : 0 < W r := by
        have : 0 ≤ (ε / (8 * (k : ℝ))) * TOT := by positivity
        linarith
      have hOr_ne : (O r).Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        simp only [W, hem, Finset.sum_empty] at hWr_pos
        exact lt_irrefl 0 hWr_pos
      have hOr_pos_r : (0 : ℝ) < ((O r).card : ℝ) := Nat.cast_pos.mpr hOr_ne.card_pos
      -- Bound total weight `W_tot = S_cov + S_U ≤ (17 * k / ε) * W r`.
      set S_U : ℝ := ∑ r' ∈ U, W r'
      set S_cov : ℝ := ∑ i ∈ Uᶜ, W i
      have hWtot_eq : ∑ x ∈ P, pointSetDist C_prev x = S_cov + S_U := by
        rw [hpart.sum_eq]
        have hsplit := Finset.sum_add_sum_compl U W
        linarith
      have hSU_le : S_U ≤ (k : ℝ) * W r := by
        calc S_U ≤ ∑ _r' ∈ U, W r := Finset.sum_le_sum hr_max
          _ = (U.card : ℝ) * W r := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (k : ℝ) * W r := by
              have hU_le : (U.card : ℝ) ≤ (k : ℝ) := by
                have : U.card ≤ Fintype.card (Fin k) := Finset.card_le_univ U
                rw [Fintype.card_fin] at this
                exact_mod_cast this
              exact mul_le_mul_of_nonneg_right hU_le hWr_pos.le
      have hScov_le : S_cov ≤ 2 * TOT := by
        have hcompl_eq : Uᶜ = Finset.univ.image σ := by
          ext i; simp [U, Set.mem_range]
        have hScov_rew : S_cov = ∑ m : Fin j, W (σ m) := by
          dsimp only [S_cov]
          rw [hcompl_eq, Finset.sum_image (fun a _ b _ hab ↦ σ.injective hab)]
        have hWm_le : ∀ m : Fin j, W (σ m) ≤ clusterCost (c m) (O (σ m)) := by
          intro m
          rw [clusterCost_eq_sum]
          exact Finset.sum_le_sum fun x _ ↦
            pointSetDist_le (Finset.mem_image_of_mem c (Finset.mem_univ m)) x
        have hsum_opt_cov : ∑ m : Fin j, opt (σ m) ≤ TOT := by
          have : ∑ m : Fin j, opt (σ m) = ∑ i ∈ Finset.univ.image σ, opt i :=
            (Finset.sum_image (fun a _ b _ hab ↦ σ.injective hab)).symm
          rw [this]
          exact Finset.sum_le_univ_sum_of_nonneg hopt_nn
        calc S_cov
            = ∑ m : Fin j, W (σ m) := hScov_rew
          _ ≤ ∑ m : Fin j, ((1 + ε / 2) * opt (σ m) + (ε / (2 * (k : ℝ))) * TOT) :=
              Finset.sum_le_sum fun m _ ↦ le_trans (hWm_le m) (hcov m)
          _ = (1 + ε / 2) * (∑ m : Fin j, opt (σ m)) +
                (j : ℝ) * ((ε / (2 * (k : ℝ))) * TOT) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (1 + ε / 2) * TOT + (k : ℝ) * ((ε / (2 * (k : ℝ))) * TOT) := by
              have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj.le
              have h1 := mul_le_mul_of_nonneg_left hsum_opt_cov (by linarith : (0 : ℝ) ≤ 1 + ε / 2)
              have h2 := mul_le_mul_of_nonneg_right hj_le
                (by positivity : (0 : ℝ) ≤ (ε / (2 * (k : ℝ))) * TOT)
              linarith
          _ = (1 + ε) * TOT := by field_simp [hkpos.ne']; ring
          _ ≤ 2 * TOT := by nlinarith
      have hWtot_pos : 0 < ∑ x ∈ P, pointSetDist C_prev x := by
        rw [hWtot_eq]
        have h1 : 0 ≤ S_cov := Finset.sum_nonneg fun i _ ↦ hW_nn i
        have h2 : W r ≤ S_U := Finset.single_le_sum (fun i _ ↦ hW_nn i) hrU
        linarith
      have hWtot_le : ∑ x ∈ P, pointSetDist C_prev x ≤ (17 * (k : ℝ) / ε) * W r := by
        rw [hWtot_eq]
        have h2TOT : 2 * TOT ≤ (16 * (k : ℝ) / ε) * W r := by
          have := mul_le_mul_of_nonneg_left hWr_lb.le (by positivity : (0 : ℝ) ≤ 16 * (k : ℝ) / ε)
          have hrew : (16 * (k : ℝ) / ε) * ((ε / (8 * (k : ℝ))) * TOT) = 2 * TOT := by
            field_simp [hε0.ne', hkpos.ne']
            ring
          linarith
        have h1_le : (k : ℝ) ≤ (k : ℝ) / ε := by
          rw [le_div_iff₀ hε0]; nlinarith
        have hSU_le2 : S_U ≤ ((k : ℝ) / ε) * W r :=
          le_trans hSU_le (mul_le_mul_of_nonneg_right h1_le hWr_pos.le)
        have hadd : (16 * (k : ℝ) / ε) * W r + ((k : ℝ) / ε) * W r = (17 * (k : ℝ) / ε) * W r := by
          ring
        linarith
      -- Partial snapping of `O r` at threshold `τ = (ε^2 / 100) * (W r / |O r|)`.
      set τ : ℝ := (ε ^ 2 / 100) * (W r / ((O r).card : ℝ))
      let e := (O r).equivFin.symm
      let orig : Fin (O r).card → EuclideanSpace ℝ (Fin d) := fun a ↦ (e a).1
      let M : Fin (O r).card → EuclideanSpace ℝ (Fin d) := fun a ↦
        if pointSetDist C_prev (orig a) ≤ τ then nearestFacility C_prev hCprev (orig a) else orig a
      have horig_cost : ∀ q, multisetClusterCost q orig = clusterCost q (O r) := by
        intro q
        rw [multisetClusterCost_eq_sum, clusterCost_eq_sum]
        calc ∑ a : Fin (O r).card, dist (e a).1 q
            = ∑ y : {x // x ∈ O r}, dist y.1 q :=
              Fintype.sum_equiv e _ (fun y ↦ dist y.1 q) (fun _ ↦ rfl)
          _ = ∑ x ∈ O r, dist x q := Finset.sum_coe_sort (O r) (fun x ↦ dist x q)
      set Δ : ℝ := ∑ a : Fin (O r).card, dist (orig a) (M a)
      have hΔ_eq : Δ = ∑ x ∈ (O r).filter (fun x ↦ pointSetDist C_prev x ≤ τ),
          pointSetDist C_prev x := by
        have hpt : ∀ a : Fin (O r).card, dist (orig a) (M a) =
            if pointSetDist C_prev (orig a) ≤ τ then pointSetDist C_prev (orig a) else 0 := by
          intro a
          dsimp only [M]
          split_ifs with hle
          · obtain ⟨q0, hq0C, hq0_eq⟩ := exists_mem_pointSetDist_eq hCprev (orig a)
            exact le_antisymm
              (by rw [hq0_eq]; exact nearestFacility_le C_prev hCprev (orig a) q0 hq0C)
              (pointSetDist_le (nearestFacility_mem C_prev hCprev (orig a)) (orig a))
          · exact dist_self _
        dsimp only [Δ]
        simp_rw [hpt]
        calc ∑ a : Fin (O r).card,
              (if pointSetDist C_prev (e a).1 ≤ τ then pointSetDist C_prev (e a).1 else 0)
            = ∑ y : {x // x ∈ O r},
                (if pointSetDist C_prev y.1 ≤ τ then pointSetDist C_prev y.1 else 0) :=
              Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
          _ = ∑ x ∈ O r, (if pointSetDist C_prev x ≤ τ then pointSetDist C_prev x else 0) :=
              Finset.sum_coe_sort (O r)
                (fun x ↦ if pointSetDist C_prev x ≤ τ then pointSetDist C_prev x else 0)
          _ = ∑ x ∈ (O r).filter (fun x ↦ pointSetDist C_prev x ≤ τ), pointSetDist C_prev x := by
              rw [Finset.sum_filter]
      have hΔ_le : Δ ≤ (ε / 20) * opt r := by
        rw [hΔ_eq, show opt r = clusterCost (cOpt r) (O r) from (hcOpt r).symm]
        exact partialSnap_displacement_le (O r) C_prev hOr_ne (cOpt r) hε0 hε1
      have hCprev_card_le : C_prev.card ≤ k :=
        le_trans (le_trans Finset.card_image_le (by simp)) hj.le
      have hdom : ∀ A : Finset (Fin (O r).card),
          p_dom * ((A.card : ℝ) / ((O r).card : ℝ)) ≤
            (μ.toOuterMeasure (Set.image M (A : Set (Fin (O r).card)))).toReal :=
        mixHalfPMF_dominates_partialSnap hk hP hOr_ne hCprev (hpart.subset r) hCprev_card_le
          hε0 hε1 hWr_pos hWtot_pos hWtot_le
      -- Invoke `exists_maurey_average_approx_of_blockSample` on snapped multiset `M`.
      obtain ⟨cM, hcM⟩ := exists_multisetGeometricMedian M
      have hblock := exists_maurey_average_approx_of_blockSample hOr_ne.card_pos M cM
        μ hp_dom_pos hδ0 hδ1 hη_pos hdom hB_ge
      unfold euclideanStepPMF
      simp only [hj0, ↓reduceDIte, PMF.toOuterMeasure_map_apply]
      have hsub_ev : ((fun S ↦ allTupleAverages (euclidMaureyCount (ε / 8)) (S ++ List.ofFn c)) ⁻¹'
          FailCands) ⊆
          {S | ∀ g : Fin (euclidMaureyCount δ) → EuclideanSpace ℝ (Fin d), (∀ t, g t ∈ S) →
            (1 + 3 * δ / 2) * multisetClusterCost cM M <
              multisetClusterCost ((1 / (euclidMaureyCount δ : ℝ)) • ∑ t, g t) M} := by
        intro S hS g hg
        set avg := (1 / (euclidMaureyCount δ : ℝ)) • ∑ t, g t
        have hmem : avg ∈ allTupleAverages (euclidMaureyCount (ε / 8)) (S ++ List.ofFn c) :=
          average_mem_allTupleAverages (S ++ List.ofFn c) g fun t ↦ List.mem_append_left _ (hg t)
        have hfail := hS avg hmem r hr_uncov
        have hcM_le : multisetClusterCost cM M ≤ opt r + Δ := by
          have h1 := hcM (cOpt r)
          have h2 := multisetClusterCost_le_of_perturb (cOpt r) M orig
          have hsym : ∑ a : Fin (O r).card, dist (M a) (orig a) = Δ :=
            Finset.sum_congr rfl fun a _ ↦ dist_comm (M a) (orig a)
          rw [hsym, horig_cost, hcOpt r] at h2
          linarith
        have hunsnap : clusterCost avg (O r) ≤ multisetClusterCost avg M + Δ := by
          rw [← horig_cost avg]
          exact multisetClusterCost_le_of_perturb avg orig M
        have hΔ_nn : 0 ≤ Δ := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
        have hTOT_nn2 : 0 ≤ (ε / (2 * (k : ℝ))) * TOT := by positivity
        by_contra hle
        push Not at hle
        have h1 : clusterCost avg (O r) ≤ (1 + 3 * δ / 2) * opt r + (2 + 3 * δ / 2) * Δ := by
          have hmul := mul_le_mul_of_nonneg_left hcM_le
            (by positivity : (0 : ℝ) ≤ 1 + 3 * δ / 2)
          linarith
        have h2 : (2 + 3 * δ / 2) * Δ ≤ 3 * ((ε / 20) * opt r) := by
          have ha : (2 + 3 * δ / 2) * Δ ≤ 3 * Δ := by dsimp only [δ]; nlinarith
          linarith
        have h3 : (1 + 3 * δ / 2) * opt r + 3 * ((ε / 20) * opt r) ≤ (1 + ε / 2) * opt r := by
          dsimp only [δ]; nlinarith [hopt_nn r]
        linarith
      exact le_trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((iteratedBlockSamplePMF _ _ _).toOuterMeasure.mono hsub_ev)) hblock

/-- **Theorem `thm:euclidean_centers` (`main.tex:699–711`)**: for any nonempty finite point set
`P ⊂ ℝ^d`, `k ≥ 1`, `0 < ε < 1`, and any `k`-partition `O` of `P`, `euclideanCenterListPMF`
outputs a list of $2^{\tilde{O}(k / \epsilon^4)}$ $k$-tuples of centers in $\mathbb{R}^d$ such
that with probability at least $1/2$, there exists a tuple `c ∈ L` satisfying Invariant $P(k)$
and achieving $\mathrm{cost}_c(\mathbb{P}^*) \le (1 + \epsilon) \max_i \mathrm{cost}(P_i^*)$. -/
theorem euclideanCenterListPMF_spec {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (hP : P.Nonempty) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (O : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (hpart : IsPartitionOf P O) :
    (1 / 2 : ℝ) ≤
      ((euclideanCenterListPMF P hP k ε).toOuterMeasure
        {L | ∃ c ∈ L,
          permClusteringCost c O ≤
            (1 + ε) * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
              (fun i ↦ optClusterCostEuclid (O i))}).toReal := by
  classical
  have hopt_ex : ∀ i : Fin k,
      ∃ c : EuclideanSpace ℝ (Fin d), clusterCost c (O i) = optClusterCostEuclid (O i) :=
    fun i ↦ let ⟨c, hc⟩ := exists_optClusterCostEuclid_eq (O i); ⟨c, hc.symm⟩
  choose cOpt hcOpt using hopt_ex
  set opt : Fin k → ℝ := fun i ↦ optClusterCostEuclid (O i)
  set TOT : ℝ := ∑ i : Fin k, opt i
  set Good : (j : ℕ) → (Fin j → EuclideanSpace ℝ (Fin d)) → Prop := fun j c ↦
    ∃ σ : Fin j ↪ Fin k, ∀ m : Fin j,
      clusterCost (c m) (O (σ m)) ≤
        (1 + ε / 2) * opt (σ m) + (ε / (2 * (k : ℝ))) * TOT
  have hGood0 : Good 0 Fin.elim0 :=
    ⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, fun m ↦ Fin.elim0 m⟩
  have hstep : ∀ j < k, ∀ c : Fin j → EuclideanSpace ℝ (Fin d), Good j c →
      ((euclideanStepPMF P hP k ε j c).toOuterMeasure
        {cands | ∀ x ∈ cands, ¬ Good (j + 1) (Fin.snoc c x)}).toReal ≤ 1 / (2 * (k : ℝ)) := by
    intro j hj c ⟨σ, hcov⟩
    have hfail := euclideanStepPMF_failure_le hP hk hε0 hε1 hpart hcOpt hj c σ hcov
    have hsub : {cands : List (EuclideanSpace ℝ (Fin d)) |
        ∀ x ∈ cands, ¬ Good (j + 1) (Fin.snoc c x)} ⊆
        {cands | ∀ x ∈ cands, ∀ r : Fin k, r ∉ Set.range σ →
          (1 + ε / 2) * opt r + (ε / (2 * (k : ℝ))) * TOT < clusterCost x (O r)} := by
      intro cands hcands x hx r hr
      by_contra hle
      push Not at hle
      apply hcands x hx
      let σ' : Fin (j + 1) ↪ Fin k :=
        ⟨Fin.snoc σ r, by
          intro a b
          refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun l ↦ ?_) b <;>
            intro hab
          · rfl
          · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact False.elim (hr ⟨l, hab.symm⟩)
          · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact False.elim (hr ⟨i, hab⟩)
          · simp only [Fin.snoc_castSucc] at hab
            exact congrArg Fin.castSucc (σ.injective hab)⟩
      refine ⟨σ', fun m ↦ ?_⟩
      refine Fin.lastCases ?_ (fun i ↦ ?_) m
      · have hσ : σ' (Fin.last j) = r := by
          change Fin.snoc (α := fun _ ↦ Fin k) (fun i ↦ σ i) r (Fin.last j) = r
          exact Fin.snoc_last (α := fun _ ↦ Fin k) r (fun i ↦ σ i)
        rw [hσ, Fin.snoc_last]
        exact hle
      · have hσ : σ' i.castSucc = σ i := by
          change Fin.snoc (α := fun _ ↦ Fin k) (fun i ↦ σ i) r i.castSucc = σ i
          exact Fin.snoc_castSucc (α := fun _ ↦ Fin k) r (fun i ↦ σ i) i
        rw [hσ, Fin.snoc_castSucc]
        exact hcov i
    exact le_trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((euclideanStepPMF P hP k ε j c).toOuterMeasure.mono hsub)) hfail
  have hfail_all := iteratedBranchListPMF_failure_le hGood0
    (by positivity : (0 : ℝ) ≤ 1 / (2 * (k : ℝ))) k hstep
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hhalf : (k : ℝ) * (1 / (2 * (k : ℝ))) = 1 / 2 := by field_simp [hkpos.ne']
  rw [hhalf] at hfail_all
  set Target : Set (List (Fin k → EuclideanSpace ℝ (Fin d))) :=
    {L | ∃ c ∈ L,
      permClusteringCost c O ≤
        (1 + ε) * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) opt}
  have hsub_compl : Targetᶜ ⊆ {L | ∀ c ∈ L, ¬ Good k c} := by
    intro L hL c hcL ⟨σ, hcov⟩
    apply hL
    refine ⟨c, hcL, ?_⟩
    let π : Equiv.Perm (Fin k) :=
      Equiv.ofBijective σ (Finite.injective_iff_bijective.mp σ.injective)
    have hπ : ∀ j : Fin k, π j = σ j := fun _ ↦ rfl
    exact minLoad_approx_of_propertyI hk (by norm_num : (0 : ℝ) ≤ 1) hε0.le (π := π)
      (opt := opt) fun j ↦ by simpa [hπ, TOT] using hcov j
  have hcompl_le : ((euclideanCenterListPMF P hP k ε).toOuterMeasure Targetᶜ).toReal ≤ 1 / 2 :=
    le_trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((euclideanCenterListPMF P hP k ε).toOuterMeasure.mono hsub_compl)) hfail_all
  have hadd := toOuterMeasure_toReal_add_compl (euclideanCenterListPMF P hP k ε) Target
  linarith

end EuclideanCenterAlgorithm

section DistinctCenterPerturbation

/-- Constructive perturbation step size `η > 0` avoiding all pairwise `0`-coordinate collisions
among `c i + ((i : ℝ) * η) • e₀` while keeping `(k : ℝ) * η ≤ δ`. -/
noncomputable def distinctPerturbStep {d k : ℕ} (hd : 0 < d)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) (δ : ℝ) : ℝ := by
  classical
  let bad : Finset ℝ :=
    ((Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦ p.1 ≠ p.2).image fun p ↦
      ((c p.1) ⟨0, hd⟩ - (c p.2) ⟨0, hd⟩) / (((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ))
  let S_pos : Finset ℝ := insert (δ / (k + 1 : ℝ)) (bad.filter (0 < ·))
  exact (1 / 2) * S_pos.min' (Finset.insert_nonempty _ _)

/-- Constructive deterministic perturbation turning any `k`-tuple `c` in `ℝ^d` (`d ≥ 1`) into a
strictly injective `k`-tuple with displacement at most `δ > 0` at every coordinate. -/
noncomputable def perturbTupleDistinct {d k : ℕ} (hd : 0 < d)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) (δ : ℝ) : Fin k → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ c i + (((i : ℕ) : ℝ) * distinctPerturbStep hd c δ) •
    EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)

/-- `perturbTupleDistinct` produces `k` strictly distinct centers in `ℝ^d` (`d ≥ 1`) for `δ > 0`.
-/
theorem perturbTupleDistinct_injective {d k : ℕ} (hd : 0 < d)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    Function.Injective (perturbTupleDistinct hd c δ) := by
  classical
  set e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  set bad : Finset ℝ :=
    ((Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦ p.1 ≠ p.2).image fun p ↦
      ((c p.1) ⟨0, hd⟩ - (c p.2) ⟨0, hd⟩) / (((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ))
  set S_pos : Finset ℝ := insert (δ / (k + 1 : ℝ)) (bad.filter (0 < ·))
  set η : ℝ := distinctPerturbStep hd c δ
  have hη_eq : η = (1 / 2) * S_pos.min' (Finset.insert_nonempty _ _) := by
    dsimp only [η, distinctPerturbStep, S_pos, bad]
  have hSpos : ∀ x ∈ S_pos, 0 < x := by
    intro x hx
    simp only [S_pos, Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨_, hxpos⟩
    · positivity
    · exact hxpos
  have hmin_pos : 0 < S_pos.min' (Finset.insert_nonempty _ _) :=
    (Finset.lt_min'_iff _ _).mpr hSpos
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  intro i j hij
  by_contra hne
  -- Project both sides onto coordinate `⟨0, hd⟩` via inner product with `e0`.
  have hcoord : inner ℝ e0 (perturbTupleDistinct hd c δ i) =
      inner ℝ e0 (perturbTupleDistinct hd c δ j) := congrArg (inner ℝ e0) hij
  have heval : ∀ m : Fin k, inner ℝ e0 (perturbTupleDistinct hd c δ m) =
      (c m) ⟨0, hd⟩ + ((m : ℕ) : ℝ) * η := by
    intro m
    dsimp only [perturbTupleDistinct]
    rw [inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single, η]
  rw [heval i, heval j] at hcoord
  have hdiff_ne : (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ≠ 0 := by
    intro h0
    have hnat : (i : ℕ) = (j : ℕ) := by exact_mod_cast (sub_eq_zero.mp h0).symm
    exact hne (Fin.ext hnat)
  have hratio : η = ((c i) ⟨0, hd⟩ - (c j) ⟨0, hd⟩) / (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) := by
    field_simp [hdiff_ne]
    linarith
  have hratio_mem_bad : ((c i) ⟨0, hd⟩ - (c j) ⟨0, hd⟩) / (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ∈ bad :=
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
  have hratio_pos : 0 < ((c i) ⟨0, hd⟩ - (c j) ⟨0, hd⟩) / (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) :=
    hratio ▸ hη_pos
  have hratio_mem_S : ((c i) ⟨0, hd⟩ - (c j) ⟨0, hd⟩) / (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ∈ S_pos :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hratio_mem_bad, hratio_pos⟩)
  have hmin_le : S_pos.min' (Finset.insert_nonempty _ _) ≤ η := by
    rw [hratio]
    exact Finset.min'_le S_pos _ hratio_mem_S
  linarith

/-- Every perturbed center stays within distance `δ` of its original position. -/
theorem perturbTupleDistinct_dist_le {d k : ℕ} (hd : 0 < d)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) (i : Fin k) :
    dist (c i) (perturbTupleDistinct hd c δ i) ≤ δ := by
  classical
  set e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  set bad : Finset ℝ :=
    ((Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦ p.1 ≠ p.2).image fun p ↦
      ((c p.1) ⟨0, hd⟩ - (c p.2) ⟨0, hd⟩) / (((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ))
  set S_pos : Finset ℝ := insert (δ / (k + 1 : ℝ)) (bad.filter (0 < ·))
  set η : ℝ := distinctPerturbStep hd c δ
  have hη_eq : η = (1 / 2) * S_pos.min' (Finset.insert_nonempty _ _) := by
    dsimp only [η, distinctPerturbStep, S_pos, bad]
  have hSpos : ∀ x ∈ S_pos, 0 < x := by
    intro x hx
    simp only [S_pos, Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨_, hxpos⟩
    · positivity
    · exact hxpos
  have hmin_pos : 0 < S_pos.min' (Finset.insert_nonempty _ _) :=
    (Finset.lt_min'_iff _ _).mpr hSpos
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hmin_le : S_pos.min' (Finset.insert_nonempty _ _) ≤ δ / (k + 1 : ℝ) :=
    Finset.min'_le S_pos _ (Finset.mem_insert_self _ _)
  have hη_le : η ≤ δ / (k + 1 : ℝ) := by linarith
  have he0_norm : ‖e0‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩
  have hdist : dist (c i) (perturbTupleDistinct hd c δ i) = ((i : ℕ) : ℝ) * η := by
    rw [dist_comm, dist_eq_norm]
    dsimp only [perturbTupleDistinct]
    rw [add_sub_cancel_left, norm_smul, he0_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hη_pos.le)]
  rw [hdist]
  have hi_le : ((i : ℕ) : ℝ) ≤ (k + 1 : ℝ) := by
    have : (i : ℕ) ≤ k := Nat.le_of_lt i.isLt
    have : ((i : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  calc ((i : ℕ) : ℝ) * η
      ≤ (k + 1 : ℝ) * (δ / (k + 1 : ℝ)) :=
        mul_le_mul hi_le hη_le hη_pos.le (by positivity)
    _ = δ := by field_simp [(by positivity : (0 : ℝ) < (k + 1 : ℝ)).ne']

/-- Cost stability of `perturbTupleDistinct`: perturbing by `δ > 0` increases `permClusteringCost`
on any clustering with parts of size at most `n` by at most `n * δ`. -/
theorem permClusteringCost_perturbTupleDistinct_le {d k n : ℕ} (hk : 0 < k) (hd : 0 < d)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) (O : Fin k → Finset (EuclideanSpace ℝ (Fin d)))
    (hcard : ∀ i : Fin k, (O i).card ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    permClusteringCost (perturbTupleDistinct hd c δ) O ≤ permClusteringCost c O + (n : ℝ) * δ := by
  obtain ⟨π, hπ⟩ := exists_perm_clusteringCost_eq c O
  refine le_trans (permClusteringCost_le _ O π) ?_
  rw [clusteringCost_le_iff hk]
  intro j
  have h1 := clusterCost_le_add_card_mul (perturbTupleDistinct hd c δ j) (c j) (O (π j))
  have h2 := perturbTupleDistinct_dist_le hd c hδ j
  have h3 : (((O (π j)).card : ℝ)) * dist (c j) (perturbTupleDistinct hd c δ j) ≤ (n : ℝ) * δ :=
    mul_le_mul (by exact_mod_cast hcard (π j)) h2 dist_nonneg (Nat.cast_nonneg n)
  have h4 : clusterCost (c j) (O (π j)) ≤ permClusteringCost c O := by
    rw [hπ]
    exact clusterCost_le_clusteringCost c (O ∘ π) j
  dsimp only [Function.comp_apply]
  linarith

end DistinctCenterPerturbation

end Papers.arxiv_2107_09481
