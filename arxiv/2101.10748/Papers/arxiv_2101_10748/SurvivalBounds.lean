module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Manzo, Matteo Quattropani,
   Elisabetta Scoppola, "A probabilistic proof of Cooper and Frieze's "First Visit Time Lemma"",
   arXiv:2101.10748v1, https://arxiv.org/abs/2101.10748. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10748.Asymptotics

/-!
# Survival Probability Decompositions, Shift Invariance, and Mean Hitting Time Asymptotics

This module formalizes the intermediate survival-probability bounds and mean hitting time
asymptotics of Section 3 (`\label{sec:proof}`, no subsections) in Manzo, Quattropani, and
Scoppola (2021):

1. **Chapman–Kolmogorov survival decompositions & stationary union bound**: proves
   `survivalProb_add`, `survivalProbVec_add_le`, `survivalProb_add_eq_sub`, and the stationary
   hitting union bound `one_sub_survivalProb_stationary_le` ($1 - \mathbb{P}_\pi(\tau_x > s) \le
   (s + 1)\pi(x)$).
2. **Proposition 3.4 (`\label{le:max}`, Eq. (3.13)), Lemma 3.5 (`\label{lemma1}`, Eq. (3.14)),
   Lemma 3.6 (`\label{le:EJP}`, Eqs. (3.21)–(3.31)), and Corollary 3.7 (`\label{corollary1}`,
   Eq. (3.32))**: combines the minimal strong stationary time separation bound
   (`exists_minimalStrongStationaryTime`) with the quadratic recursion
   $y_{i+1} \ge 1 - \varepsilon / y_i$ to prove upper shift comparison (`lemma_3_4_upper_shift`),
   uniform block-shift stability $\mathbb{P}_\pi(\tau_x > t + T) / \mathbb{P}_\pi(\tau_x > t) \ge
   1 - \bar\varepsilon$ for all $t \ge 0$ (`lemma_3_5_ejp_uniform`), shift invariance
   $\mathbb{P}_\pi(\tau_x > t - T) \sim \mathbb{P}_\pi(\tau_x > t)$ for $t \ge T$
   (`corollary_3_6_shift_invariant`), and worst-case initial state equivalence
   $\max_{y \in \mathcal{X}} \mathbb{P}_y(\tau_x > t) \sim \mathbb{P}_\pi(\tau_x > t)$ for
   $t \ge T$ (`prop_3_3_uniform_worst_start_bound`, `prop_3_3_max_survivalProb`).
3. **Proposition 3.8 (`\label{pr:mean-pi}`, Eq. (2.9)) & Lemma 3.9 (`\label{le:lambda-small}`,
   Eq. (3.34))**: deduces $\lambda_x^T \to 1$ (`lemma_3_9_perronEigenvalue_pow_T`) and
   $(1 - \lambda_x)^{-1} = \mathbb{E}_{\mu^\star_x}[\tau_x] \sim \mathbb{E}_\pi[\tau_x] \sim
   R_T(x)/\pi(x)$ (`prop_3_8_meanHittingTime_qsd`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2101_10748

section SurvivalDecompositions

variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma sum_subtype_ne_eq (x : X) (f : X → ℝ) (hx : f x = 0) :
    ∑ w : {u : X // u ≠ x}, f w.1 = ∑ w : X, f w := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun w : X ↦ w ≠ x))
    (fun w ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ w))) f, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : w = x <;> simp [hw, hx]

private lemma sum_subtype_ne_le (x : X) (f : X → ℝ) (hf : ∀ w, 0 ≤ f w) :
    ∑ w : {u : X // u ≠ x}, f w.1 ≤ ∑ w : X, f w := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun w : X ↦ w ≠ x))
    (fun w ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ w))) f, Finset.sum_filter]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  by_cases hw : w = x
  · simp [hw, hf x]
  · simp [hw]

/-- Entrywise comparison $([P]_x)^t(z, y) \le (P^t)(z, y)$ for $z, y \ne x$. -/
theorem submatrixCompl_pow_le_pow {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (x : X) (t : ℕ) {z y : X} (hz : z ≠ x) (hy : y ≠ x) :
    ((submatrixCompl P x) ^ t) ⟨z, hz⟩ ⟨y, hy⟩ ≤ (P ^ t) z y := by
  induction t generalizing z y with
  | zero =>
    simp [Matrix.one_apply, Subtype.ext_iff]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply, pow_succ, Matrix.mul_apply]
    refine (Finset.sum_le_sum fun w _ ↦
      mul_le_mul_of_nonneg_right (ih hz w.2) (hP.1 w.1 y)).trans ?_
    exact sum_subtype_ne_le x (fun w : X ↦ (P ^ t) z w * P w y)
      (fun w ↦ mul_nonneg ((pow_mem hP t).1 z w) (hP.1 w y))

/-- Chapman–Kolmogorov decomposition of avoidance probabilities at time $s + t$:
$\mathbb{P}_\alpha(\tau_x > s + t) = \sum_{z \ne x} \bigl(\sum_{w \ne x} \alpha(w)
([P]_x)^s(w, z)\bigr) \mathbb{P}_z(\tau_x > t)$. -/
theorem survivalProb_add (P : Matrix X X ℝ) (x : X) (α : X → ℝ) (s t : ℕ) :
    survivalProb P x α (s + t) =
      ∑ z : {u : X // u ≠ x},
        (∑ w : {u : X // u ≠ x}, α w.1 * ((submatrixCompl P x) ^ s) w z) *
          survivalProbVec P x t z.1 := by
  simp only [survivalProb_def]
  rw [← sum_subtype_ne_eq x (fun w : X ↦ α w * survivalProbVec P x (s + t) w) (by simp)]
  have hterm (w : {u : X // u ≠ x}) :
      α w.1 * survivalProbVec P x (s + t) w.1 =
        ∑ z : {u : X // u ≠ x},
          (α w.1 * ((submatrixCompl P x) ^ s) w z) * survivalProbVec P x t z.1 := by
    rw [survivalProbVec_of_ne P w.2, pow_add, Finset.mul_sum]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [survivalProbVec_of_ne P z.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_mul]

/-- Dropping the avoidance constraint on $[0, s]$ gives
$\mathbb{P}_y(\tau_x > s + t) \le \sum_{z \in \mathcal{X}} (P^s)(y, z) \mathbb{P}_z(\tau_x > t)$. -/
theorem survivalProbVec_add_le {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (x y : X) (s t : ℕ) :
    survivalProbVec P x (s + t) y ≤ ∑ z : X, (P ^ s) y z * survivalProbVec P x t z := by
  by_cases hy : y = x
  · subst hy
    rw [survivalProbVec_self]
    exact Finset.sum_nonneg fun z _ ↦
      mul_nonneg ((pow_mem hP s).1 y z) (survivalProbVec_nonneg hP y t z)
  · have h1 : survivalProbVec P x (s + t) y = survivalProb P x (Pi.single y (1 : ℝ)) (s + t) := by
      simp [survivalProb_def, Pi.single_apply]
    rw [h1, survivalProb_add,
      ← sum_subtype_ne_eq x (fun z : X ↦ (P ^ s) y z * survivalProbVec P x t z) (by simp)]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have hcoeff : ∑ w : {u : X // u ≠ x},
        (Pi.single y (1 : ℝ) : X → ℝ) w.1 * ((submatrixCompl P x) ^ s) w z =
        ((submatrixCompl P x) ^ s) ⟨y, hy⟩ z := by
      rw [Finset.sum_eq_single ⟨y, hy⟩]
      · simp
      · intro w _ hw
        have hne : w.1 ≠ y := fun h ↦ hw (Subtype.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_right (submatrixCompl_pow_le_pow hP x s hy z.2)
      (survivalProbVec_nonneg hP x t z.1)

/-- Inclusion-exclusion decomposition at time $s + t$:
$\mathbb{P}_\alpha(\tau_x > s + t) = \mathbb{P}_{\alpha P^s}(\tau_x > t) -
\sum_{z \ne x} \bigl((\alpha P^s)(z) - \sum_{w \ne x} \alpha(w) ([P]_x)^s(w, z)\bigr)
\mathbb{P}_z(\tau_x > t)$. -/
theorem survivalProb_add_eq_sub (P : Matrix X X ℝ) (x : X) (α : X → ℝ) (s t : ℕ) :
    survivalProb P x α (s + t) =
      survivalProb P x (α ᵥ* P ^ s) t -
        ∑ z : {u : X // u ≠ x},
          ((α ᵥ* P ^ s) z.1 - ∑ w : {u : X // u ≠ x}, α w.1 * ((submatrixCompl P x) ^ s) w z) *
            survivalProbVec P x t z.1 := by
  rw [survivalProb_add]
  have h2 : survivalProb P x (α ᵥ* P ^ s) t =
      ∑ z : {u : X // u ≠ x}, (α ᵥ* P ^ s) z.1 * survivalProbVec P x t z.1 := by
    simp only [survivalProb_def]
    rw [← sum_subtype_ne_eq x (fun z : X ↦ (α ᵥ* P ^ s) z * survivalProbVec P x t z) (by simp)]
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ by ring

/-- Nonnegativity and total mass bound for the hitting-before-$s$ defect weights
$(\alpha P^s)(z) - \sum_{w \ne x} \alpha(w) ([P]_x)^s(w, z)$ ($z \ne x$). -/
theorem submatrixDiff_nonneg_and_sum_le {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    {α : X → ℝ} (hα : IsProbDist α) (x : X) (s : ℕ) :
    (∀ z : {u : X // u ≠ x},
      0 ≤ (α ᵥ* P ^ s) z.1 - ∑ w : {u : X // u ≠ x}, α w.1 * ((submatrixCompl P x) ^ s) w z) ∧
    (∑ z : {u : X // u ≠ x},
      ((α ᵥ* P ^ s) z.1 - ∑ w : {u : X // u ≠ x}, α w.1 * ((submatrixCompl P x) ^ s) w z)) ≤
      1 - survivalProb P x α s := by
  have hnonneg (z : {u : X // u ≠ x}) :
      0 ≤ (α ᵥ* P ^ s) z.1 - ∑ w : {u : X // u ≠ x}, α w.1 * ((submatrixCompl P x) ^ s) w z := by
    simp only [Matrix.vecMul, dotProduct]
    have hle : ∑ w : {u : X // u ≠ x}, α w.1 * ((submatrixCompl P x) ^ s) w z ≤
        ∑ w : X, α w * (P ^ s) w z.1 :=
      (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
        (submatrixCompl_pow_le_pow hP x s w.2 z.2) (hα.nonneg w.1)).trans
        (sum_subtype_ne_le x (fun w : X ↦ α w * (P ^ s) w z.1)
          (fun w ↦ mul_nonneg (hα.nonneg w) ((pow_mem hP s).1 w z.1)))
    linarith
  refine ⟨hnonneg, ?_⟩
  rw [Finset.sum_sub_distrib]
  have hsum1 : ∑ z : {u : X // u ≠ x}, (α ᵥ* P ^ s) z.1 ≤ 1 := by
    have hprob_s : IsProbDist (α ᵥ* P ^ s) := by
      refine ⟨fun z ↦ Finset.sum_nonneg fun w _ ↦
        mul_nonneg (hα.nonneg w) ((pow_mem hP s).1 w z), ?_⟩
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      have hrow (w : X) : ∑ z : X, (P ^ s) w z = 1 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun (pow_mem hP s).2 w
      simp_rw [← Finset.mul_sum, hrow, mul_one, hα.sum_eq_one]
    exact (sum_subtype_ne_le x (α ᵥ* P ^ s) hprob_s.nonneg).trans_eq hprob_s.sum_eq_one
  have hsum2 : ∑ z : {u : X // u ≠ x},
      ∑ w : {u : X // u ≠ x}, α w.1 * ((submatrixCompl P x) ^ s) w z =
      survivalProb P x α s := by
    rw [Finset.sum_comm]
    simp only [survivalProb_def]
    rw [← sum_subtype_ne_eq x (fun w : X ↦ α w * survivalProbVec P x s w) (by simp)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [survivalProbVec_of_ne P w.2, Finset.mul_sum]
  linarith

/-- Union bound on hitting $x$ within time $s$ starting from stationarity
(Section 3, used in Lemma 3.6 `\label{le:EJP}` and Lemma 3.9 `\label{le:lambda-small}`):
$1 - \mathbb{P}_\pi(\tau_x > s) \le (s + 1) \pi(x)$. -/
theorem one_sub_survivalProb_stationary_le {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    {π : X → ℝ} (hπ : IsProbDist π) (hπ_stat : π ᵥ* P = π) (x : X) (s : ℕ) :
    1 - survivalProb P x π s ≤ ((s : ℝ) + 1) * π x := by
  induction s with
  | zero =>
    have h0 : survivalProb P x π 0 = 1 - π x := by
      simp only [survivalProb_def]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
      have h1 : ∑ z ∈ Finset.univ.erase x, π z * survivalProbVec P x 0 z =
          ∑ z ∈ Finset.univ.erase x, π z :=
        Finset.sum_congr rfl fun z hz ↦ by
          rw [survivalProbVec_zero_of_ne P (Finset.mem_erase.mp hz).1, mul_one]
      have hsum := hπ.sum_eq_one
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)] at hsum
      simp only [survivalProbVec_self, mul_zero, add_zero, h1]
      linarith
    rw [h0]
    simp
  | succ s ih =>
    have hstep : survivalProb P x π s - survivalProb P x π (s + 1) ≤ π x := by
      have hadd := survivalProb_add P x π s 1
      rw [hadd]
      have h1 : survivalProb P x π s =
          ∑ z : {u : X // u ≠ x},
            (∑ w : {u : X // u ≠ x}, π w.1 * ((submatrixCompl P x) ^ s) w z) := by
        simp only [survivalProb_def]
        rw [← sum_subtype_ne_eq x (fun w : X ↦ π w * survivalProbVec P x s w) (by simp),
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [survivalProbVec_of_ne P w.2, Finset.mul_sum]
      rw [h1, ← Finset.sum_sub_distrib]
      have hterm (z : {u : X // u ≠ x}) :
          (∑ w : {u : X // u ≠ x}, π w.1 * ((submatrixCompl P x) ^ s) w z) *
            (1 - survivalProbVec P x 1 z.1) ≤ (π ᵥ* P ^ s) z.1 * P z.1 x := by
        have h1surv : 1 - survivalProbVec P x 1 z.1 = P z.1 x := by
          rw [survivalProbVec_of_ne P z.2, pow_one]
          have hsub : (∑ y : {u : X // u ≠ x}, submatrixCompl P x ⟨z.1, z.2⟩ y) + P z.1 x = 1 := by
            have h1 : (∑ y : {u : X // u ≠ x}, submatrixCompl P x ⟨z.1, z.2⟩ y) =
                ∑ y : {u : X // u ≠ x}, if y.1 = x then 0 else P z.1 y.1 :=
              Finset.sum_congr rfl fun y _ ↦ by simp [y.2]
            rw [h1, sum_subtype_ne_eq x (fun y : X ↦ if y = x then 0 else P z.1 y) (by simp),
              ← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
            have h2 : ∑ y ∈ Finset.univ.erase x, (if y = x then 0 else P z.1 y) =
                ∑ y ∈ Finset.univ.erase x, P z.1 y :=
              Finset.sum_congr rfl fun y hy ↦ ite_eq_right_iff.mpr fun h ↦
                absurd h (Finset.mem_erase.mp hy).1
            have hrow : ∑ u : X, P z.1 u = 1 := by
              simpa [Matrix.mulVec, dotProduct] using congrFun hP.2 z.1
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)] at hrow
            simp only [ite_true, h2]
            linarith
          linarith
        have hcoeff_le : ∑ w : {u : X // u ≠ x}, π w.1 * ((submatrixCompl P x) ^ s) w z ≤
            (π ᵥ* P ^ s) z.1 := by
          simp only [Matrix.vecMul, dotProduct]
          exact (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
            (submatrixCompl_pow_le_pow hP x s w.2 z.2) (hπ.nonneg w.1)).trans
            (sum_subtype_ne_le x (fun w : X ↦ π w * (P ^ s) w z.1)
              (fun w ↦ mul_nonneg (hπ.nonneg w) ((pow_mem hP s).1 w z.1)))
        calc (∑ w : {u : X // u ≠ x}, π w.1 * ((submatrixCompl P x) ^ s) w z) *
              (1 - survivalProbVec P x 1 z.1)
            = (∑ w : {u : X // u ≠ x}, π w.1 * ((submatrixCompl P x) ^ s) w z) * P z.1 x := by
              rw [h1surv]
          _ ≤ (π ᵥ* P ^ s) z.1 * P z.1 x :=
              mul_le_mul_of_nonneg_right hcoeff_le (hP.1 z.1 x)
      have hpow_stat : ∀ k : ℕ, π ᵥ* P ^ (k + 1) = π := by
        intro k
        induction k with
        | zero => simpa using hπ_stat
        | succ k ihk => rw [pow_succ, ← Matrix.vecMul_vecMul, ihk, hπ_stat]
      calc ∑ z : {u : X // u ≠ x},
            ((∑ w : {u : X // u ≠ x}, π w.1 * ((submatrixCompl P x) ^ s) w z) -
              (∑ w : {u : X // u ≠ x}, π w.1 * ((submatrixCompl P x) ^ s) w z) *
                survivalProbVec P x 1 z.1)
          = ∑ z : {u : X // u ≠ x},
              (∑ w : {u : X // u ≠ x}, π w.1 * ((submatrixCompl P x) ^ s) w z) *
                (1 - survivalProbVec P x 1 z.1) :=
            Finset.sum_congr rfl fun z _ ↦ by ring
        _ ≤ ∑ z : {u : X // u ≠ x}, (π ᵥ* P ^ s) z.1 * P z.1 x :=
            Finset.sum_le_sum fun z _ ↦ hterm z
        _ ≤ ∑ z : X, (π ᵥ* P ^ s) z * P z x :=
            sum_subtype_ne_le x (fun z : X ↦ (π ᵥ* P ^ s) z * P z x)
              (fun z ↦ mul_nonneg (Finset.sum_nonneg fun w _ ↦
                mul_nonneg (hπ.nonneg w) ((pow_mem hP s).1 w z)) (hP.1 z x))
        _ = (π ᵥ* P ^ (s + 1)) x := by
            rw [pow_succ, ← Matrix.vecMul_vecMul]
            rfl
        _ = π x := congrFun (hpow_stat s) x
    push_cast
    linarith

/-- Point-to-point separation distance is bounded by the uniform relative density error. -/
theorem vecSepDist_point_le_maxRelDiff [Nonempty X] (P : Matrix X X ℝ)
    (π : X → ℝ) (T : ℕ) (z : X) :
    vecSepDist (Pi.single z (1 : ℝ)) P π T ≤
      Finset.univ.sup' Finset.univ_nonempty (fun p : X × X ↦ |(P ^ T) p.1 p.2 / π p.2 - 1|) := by
  refine (vecSepDist_le_sup_div_sub_one (Pi.single z (1 : ℝ)) P π T).trans ?_
  refine Finset.sup'_le _ _ fun y _ ↦ ?_
  have hrow : ((Pi.single z (1 : ℝ)) ᵥ* P ^ T) y = (P ^ T) z y := by
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  rw [hrow]
  exact Finset.le_sup' (fun p : X × X ↦ |(P ^ T) p.1 p.2 / π p.2 - 1|) (Finset.mem_univ (z, y))

end SurvivalDecompositions

section FVTLBounds

namespace FVTLSequence

variable {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
variable (seq : FVTLSequence X)

/-- Uniform relative entrywise error $\delta_n := \max_{x, y} |P^T(x, y)/\pi(y) - 1|$
(Section 3, Lemma 3.3 `\label{le:approx}` and Lemma 3.6 `\label{le:EJP}`). -/
@[expose] noncomputable def maxRelDiff (n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : X n × X n ↦ |(seq.P n ^ seq.T n) p.1 p.2 / seq.pi n p.2 - 1|)

theorem maxRelDiff_def (n : ℕ) :
    seq.maxRelDiff n = Finset.univ.sup' Finset.univ_nonempty
      (fun p : X n × X n ↦ |(seq.P n ^ seq.T n) p.1 p.2 / seq.pi n p.2 - 1|) := rfl

theorem maxRelDiff_nonneg (n : ℕ) : 0 ≤ seq.maxRelDiff n := by
  obtain ⟨x₀⟩ := ‹∀ n, Nonempty (X n)› n
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun p : X n × X n ↦ |(seq.P n ^ seq.T n) p.1 p.2 / seq.pi n p.2 - 1|)
      (Finset.mem_univ (x₀, x₀)))

theorem pow_T_bounds_of_maxRelDiff (n : ℕ) (x y : X n) :
    (1 - seq.maxRelDiff n) * seq.pi n y ≤ (seq.P n ^ seq.T n) x y ∧
      (seq.P n ^ seq.T n) x y ≤ (1 + seq.maxRelDiff n) * seq.pi n y := by
  have h1 : |(seq.P n ^ seq.T n) x y / seq.pi n y - 1| ≤ seq.maxRelDiff n :=
    Finset.le_sup' (fun p : X n × X n ↦ |(seq.P n ^ seq.T n) p.1 p.2 / seq.pi n p.2 - 1|)
      (Finset.mem_univ (x, y))
  have hπy := seq.pi_pos n y
  rw [abs_sub_le_iff] at h1
  exact ⟨(le_div_iff₀ hπy).mp (by linarith [h1.2]),
    (div_le_iff₀ hπy).mp (by linarith [h1.1])⟩

theorem survivalProb_stationary_pos (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible) :
    ∀ᶠ n in atTop, ∀ t : ℕ, 0 < survivalProb (seq.P n) (x n) (seq.pi n) t := by
  filter_upwards [eventually_nonempty_compl_of_tendsto_card seq.hCard] with n hne t
  obtain ⟨y₀⟩ := hne (x n)
  exact Finset.sum_pos' (fun z _ ↦ mul_nonneg (seq.pi_pos n z).le
    (survivalProbVec_nonneg (seq.hP n) (x n) t z))
    ⟨y₀.1, Finset.mem_univ y₀.1, mul_pos (seq.pi_pos n y₀.1)
      (survivalProbVec_pos_of_isIrreducible (seq.hP n) (hIrrSub n) y₀.2 t)⟩

private lemma survivalProbVec_le_shift_maxRelDiff (n : ℕ) (x y : X n) {t : ℕ}
    (ht : seq.T n ≤ t) :
    survivalProbVec (seq.P n) x t y ≤
      (1 + seq.maxRelDiff n) * survivalProb (seq.P n) x (seq.pi n) (t - seq.T n) := by
  have hsplit : t = seq.T n + (t - seq.T n) := (Nat.add_sub_of_le ht).symm
  have hle1 : survivalProbVec (seq.P n) x t y ≤
      survivalProb (seq.P n) x (fun z ↦ (seq.P n ^ seq.T n) y z) (t - seq.T n) := by
    conv_lhs => rw [hsplit]
    simp only [survivalProb_def]
    exact survivalProbVec_add_le (seq.hP n) x y (seq.T n) (t - seq.T n)
  have hle2 : survivalProb (seq.P n) x (fun z ↦ (seq.P n ^ seq.T n) y z) (t - seq.T n) ≤
      (1 + seq.maxRelDiff n) * survivalProb (seq.P n) x (seq.pi n) (t - seq.T n) := by
    simp only [survivalProb_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have := mul_le_mul_of_nonneg_right (seq.pow_T_bounds_of_maxRelDiff n y z).2
      (survivalProbVec_nonneg (seq.hP n) x (t - seq.T n) z)
    linarith
  exact hle1.trans hle2

/-- **Lemma 3.5 (`\label{lemma1}`, Eq. (3.14))**: for all sequences $x_n, y_n \in \mathcal{X}^{(n)}$
and $t_n \ge T(n)$, $\mathbb{P}_{y_n}(\tau_{x_n} > t_n) \lesssim
\mathbb{P}_{\pi^{(n)}}(\tau_{x_n} > t_n - T(n))$. -/
theorem lemma_3_4_upper_shift (x y : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible)
    (t : ℕ → ℕ) (ht : ∀ n, seq.T n ≤ t n) :
    ∀ᶠ n in atTop,
      survivalProbVec (seq.P n) (x n) (t n) (y n) /
        survivalProb (seq.P n) (x n) (seq.pi n) (t n - seq.T n) ≤
      1 + seq.maxRelDiff n := by
  filter_upwards [seq.survivalProb_stationary_pos x hIrrSub] with n hpos
  exact (div_le_iff₀ (hpos (t n - seq.T n))).mpr
    (seq.survivalProbVec_le_shift_maxRelDiff n (x n) (y n) (ht n))

/-- **Lemma 3.5 (`\label{lemma1}`, Eq. (3.14)), supremum form**: for all sequences
$x_n \in \mathcal{X}^{(n)}$ and $t_n \ge T(n)$,
$\max_{y \in \mathcal{X}^{(n)}} \mathbb{P}_y(\tau_{x_n} > t_n) \le
(1 + \delta_n)\,\mathbb{P}_{\pi^{(n)}}(\tau_{x_n} > t_n - T(n))$ eventually. -/
theorem lemma_3_4_upper_shift_sup (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible)
    (t : ℕ → ℕ) (ht : ∀ n, seq.T n ≤ t n) :
    ∀ᶠ n in atTop,
      (Finset.univ.sup' Finset.univ_nonempty
        (fun y : X n ↦ survivalProbVec (seq.P n) (x n) (t n) y)) /
        survivalProb (seq.P n) (x n) (seq.pi n) (t n - seq.T n) ≤
      1 + seq.maxRelDiff n := by
  filter_upwards [seq.survivalProb_stationary_pos x hIrrSub] with n hpos
  refine (div_le_iff₀ (hpos (t n - seq.T n))).mpr ?_
  exact Finset.sup'_le _ _ fun y _ ↦
    seq.survivalProbVec_le_shift_maxRelDiff n (x n) y (ht n)

/-- Error parameter $\varepsilon(n) := (2 T(n) + 1) \pi^{(n)}(x_n) + \max_{u, v}
|P^T(u, v)/\pi(v) - 1|$ in Lemma 3.6 (`\label{le:EJP}`, Eqs. (3.21)–(3.31)). -/
@[expose] noncomputable def ejpEps (x : ∀ n, X n) (n : ℕ) : ℝ :=
  (2 * (seq.T n : ℝ) + 1) * seq.pi n (x n) + seq.maxRelDiff n

theorem ejpEps_def (x : ∀ n, X n) (n : ℕ) :
    seq.ejpEps x n = (2 * (seq.T n : ℝ) + 1) * seq.pi n (x n) + seq.maxRelDiff n := rfl

theorem ejpEps_nonneg (x : ∀ n, X n) (n : ℕ) : 0 ≤ seq.ejpEps x n :=
  add_nonneg (mul_nonneg (by positivity) (seq.pi_pos n (x n)).le) (seq.maxRelDiff_nonneg n)

theorem tendsto_ejpEps (x : ∀ n, X n) : Tendsto (seq.ejpEps x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ (2 * (seq.T n : ℝ) + 1) * seq.pi n (x n)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using seq.hp2.const_mul 3)
    · filter_upwards with n
      exact mul_nonneg (by positivity) (seq.pi_pos n (x n)).le
    · filter_upwards [seq.hT.eventually_ge_atTop 1] with n hT1
      have hT_ge : (1 : ℝ) ≤ (seq.T n : ℝ) := Nat.one_le_cast.mpr hT1
      have hp_le : seq.pi n (x n) ≤ piMax (seq.pi n) :=
        Finset.le_sup' (seq.pi n) (Finset.mem_univ (x n))
      have hp_nn : 0 ≤ seq.pi n (x n) := (seq.pi_pos n (x n)).le
      rw [pi_def] at hp_le hp_nn ⊢
      nlinarith
  have hsum := h1.add seq.tendsto_maxRelDiff
  rw [add_zero] at hsum
  exact hsum

/-- **Lemma 3.6 (`\label{le:EJP}`, Eqs. (3.21)–(3.31))**: for every sequence
$x_n \in \mathcal{X}^{(n)}$ and every $t \ge 0$,
$\mathbb{P}_{\pi^{(n)}}(\tau_{x_n} > t + T(n)) \ge (1 - \bar\varepsilon_n)
\mathbb{P}_{\pi^{(n)}}(\tau_{x_n} > t)$ where $\bar\varepsilon_n = \frac{1}{2} -
\sqrt{\frac{1}{4} - \varepsilon_n} \to 0$. -/
theorem lemma_3_5_ejp_uniform
    (x : ∀ n, X n) (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible) :
    ∃ ε_bar : ℕ → ℝ,
      (∀ n, 0 ≤ ε_bar n) ∧
      Tendsto ε_bar atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ t : ℕ,
        (1 - ε_bar n) * survivalProb (seq.P n) (x n) (seq.pi n) t ≤
          survivalProb (seq.P n) (x n) (seq.pi n) (t + seq.T n) := by
  let _ : ∀ n, MeasurableSpace (X n) := fun _ ↦ ⊤
  let _ : ∀ n, MeasurableSingletonClass (X n) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let ε_bar : ℕ → ℝ := fun n ↦
    if seq.ejpEps x n < 1 / 4 then 1 / 2 - Real.sqrt (1 / 4 - seq.ejpEps x n) else 1
  have hsqrt4 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hε_nn : ∀ n, 0 ≤ ε_bar n := by
    intro n
    dsimp [ε_bar]
    split_ifs with hlt
    · have h0 := seq.ejpEps_nonneg x n
      have hsq : Real.sqrt (1 / 4 - seq.ejpEps x n) ≤ 1 / 2 := by
        rw [← hsqrt4]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    · exact zero_le_one
  have hε_lim : Tendsto ε_bar atTop (𝓝 0) := by
    have hev : ∀ᶠ n in atTop, ε_bar n = 1 / 2 - Real.sqrt (1 / 4 - seq.ejpEps x n) := by
      filter_upwards [(seq.tendsto_ejpEps x).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn
      dsimp [ε_bar]
      split_ifs with hlt
      · rfl
      · exact absurd hn hlt
    rw [tendsto_congr' hev]
    have hsub : Tendsto (fun n ↦ 1 / 4 - seq.ejpEps x n) atTop (𝓝 (1 / 4)) := by
      simpa using (seq.tendsto_ejpEps x).const_sub (1 / 4 : ℝ)
    have hsq := (Real.continuous_sqrt.tendsto (1 / 4)).comp hsub
    have hfin := hsq.const_sub (1 / 2 : ℝ)
    rw [hsqrt4] at hfin
    simpa using hfin
  refine ⟨ε_bar, hε_nn, hε_lim, ?_⟩
  filter_upwards [seq.hT.eventually_ge_atTop 1,
    (seq.tendsto_ejpEps x).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    seq.survivalProb_stationary_pos x hIrrSub] with n hT1 hlt4 hpos
  have heb_eq : ε_bar n = 1 / 2 - Real.sqrt (1 / 4 - seq.ejpEps x n) := by
    dsimp [ε_bar]
    split_ifs with hlt
    · rfl
    · exact absurd hlt4 hlt
  have hquad : ε_bar n * (1 - ε_bar n) = seq.ejpEps x n := by
    rw [heb_eq]
    have hsq : Real.sqrt (1 / 4 - seq.ejpEps x n) ^ 2 = 1 / 4 - seq.ejpEps x n :=
      Real.sq_sqrt (by linarith)
    nlinarith
  have heb_lt_half : ε_bar n < 1 / 2 := by
    rw [heb_eq]
    have hpos_sq : 0 < Real.sqrt (1 / 4 - seq.ejpEps x n) := Real.sqrt_pos.mpr (by linarith)
    linarith
  have heps_le_eb : seq.ejpEps x n ≤ ε_bar n := by
    nlinarith [hε_nn n]
  have hstep_rec (s : ℕ) (hs : seq.T n ≤ s) :
      survivalProb (seq.P n) (x n) (seq.pi n) (s + seq.T n) ≥
        survivalProb (seq.P n) (x n) (seq.pi n) s -
          seq.ejpEps x n * survivalProb (seq.P n) (x n) (seq.pi n) (s - seq.T n) := by
    have hdiff_eq : survivalProb (seq.P n) (x n) (seq.pi n) s -
        survivalProb (seq.P n) (x n) (seq.pi n) (s + seq.T n) =
        ∑ z : {u : X n // u ≠ x n},
          (∑ w : {u : X n // u ≠ x n},
            seq.pi n w.1 * ((submatrixCompl (seq.P n) (x n)) ^ (s - seq.T n)) w z) *
            (survivalProbVec (seq.P n) (x n) (seq.T n) z.1 -
              survivalProbVec (seq.P n) (x n) (seq.T n + seq.T n) z.1) := by
      have h1 : s = (s - seq.T n) + seq.T n := by omega
      have h2 : s + seq.T n = (s - seq.T n) + (seq.T n + seq.T n) := by omega
      rw [h2, survivalProb_add]
      conv_lhs => arg 1; rw [h1, survivalProb_add]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    have hz_bd (z : {u : X n // u ≠ x n}) :
        survivalProbVec (seq.P n) (x n) (seq.T n) z.1 -
          survivalProbVec (seq.P n) (x n) (seq.T n + seq.T n) z.1 ≤
          seq.ejpEps x n := by
      have hsingle : IsProbDist (Pi.single z.1 (1 : ℝ)) := by
        refine ⟨fun w ↦ ?_, by simp⟩
        by_cases h : w = z.1 <;> simp [h]
      obtain ⟨Ω, _, μ, _, Y, τ, _, _, hτ_sep⟩ :=
        exists_minimalStrongStationaryTime (seq.hP n) hsingle (seq.isProbDist_pi n)
          (seq.pi_pos n) (seq.pi_vecMul n)
      have hsep_le : μ.real {ω | ((seq.T n : ℕ) : WithTop ℕ) < τ ω} ≤ seq.maxRelDiff n := by
        rw [hτ_sep]
        exact vecSepDist_point_le_maxRelDiff (seq.P n) (seq.pi n) (seq.T n) z.1
      set s_sep := vecSepDist (Pi.single z.1 (1 : ℝ)) (seq.P n) (seq.pi n) (seq.T n)
      have hs_nn : 0 ≤ s_sep :=
        vecSepDist_nonneg hsingle (seq.pi_pos n)
          (seq.isProbDist_pi n).sum_eq_one (seq.hP n) (seq.T n)
      have hs_le_rel : s_sep ≤ seq.maxRelDiff n := by
        simpa [s_sep, hτ_sep] using hsep_le
      have hrem_nn (w : X n) : 0 ≤ (seq.P n ^ seq.T n) z.1 w - (1 - s_sep) * seq.pi n w := by
        have hle : 1 - ((Pi.single z.1 (1 : ℝ)) ᵥ* seq.P n ^ seq.T n) w / seq.pi n w ≤ s_sep :=
          Finset.le_sup'
            (fun u ↦ 1 - ((Pi.single z.1 (1 : ℝ)) ᵥ* seq.P n ^ seq.T n) u / seq.pi n u)
            (Finset.mem_univ w)
        have hrow : ((Pi.single z.1 (1 : ℝ)) ᵥ* seq.P n ^ seq.T n) w =
            (seq.P n ^ seq.T n) z.1 w := by
          simp [Matrix.vecMul, dotProduct, Pi.single_apply]
        rw [hrow] at hle
        have h1 : 1 - s_sep ≤ (seq.P n ^ seq.T n) z.1 w / seq.pi n w := by linarith
        have hlow := (le_div_iff₀ (seq.pi_pos n w)).mp h1
        linarith
      have hrem_sum :
          ∑ w : X n, ((seq.P n ^ seq.T n) z.1 w - (1 - s_sep) * seq.pi n w) = s_sep := by
        have hrow : ∑ w : X n, (seq.P n ^ seq.T n) z.1 w = 1 := by
          simpa [Matrix.mulVec, dotProduct] using congrFun (pow_mem (seq.hP n) (seq.T n)).2 z.1
        rw [Finset.sum_sub_distrib, hrow, ← Finset.mul_sum, (seq.isProbDist_pi n).sum_eq_one]
        ring
      have hhit_bd : 1 - ∑ w : X n, (seq.P n ^ seq.T n) z.1 w *
          survivalProbVec (seq.P n) (x n) (seq.T n) w ≤ seq.ejpEps x n := by
        have hdecomp : 1 - ∑ w : X n, (seq.P n ^ seq.T n) z.1 w *
            survivalProbVec (seq.P n) (x n) (seq.T n) w =
            (1 - s_sep) * (1 - survivalProb (seq.P n) (x n) (seq.pi n) (seq.T n)) +
              ∑ w : X n, ((seq.P n ^ seq.T n) z.1 w - (1 - s_sep) * seq.pi n w) *
                (1 - survivalProbVec (seq.P n) (x n) (seq.T n) w) := by
          have hrow : ∑ w : X n, (seq.P n ^ seq.T n) z.1 w = 1 := by
            simpa [Matrix.mulVec, dotProduct] using congrFun (pow_mem (seq.hP n) (seq.T n)).2 z.1
          have hpi_sum := (seq.isProbDist_pi n).sum_eq_one
          simp only [survivalProb_def, sub_mul, mul_sub, Finset.sum_sub_distrib,
            one_mul, mul_one, mul_assoc]
          simp_rw [← Finset.mul_sum, hrow, hpi_sum]
          ring
        rw [hdecomp]
        have h1 : (1 - s_sep) * (1 - survivalProb (seq.P n) (x n) (seq.pi n) (seq.T n)) ≤
            1 * (((seq.T n : ℝ) + 1) * seq.pi n (x n)) :=
          mul_le_mul (by linarith)
            (one_sub_survivalProb_stationary_le (seq.hP n) (seq.isProbDist_pi n)
              (seq.pi_vecMul n) (x n) (seq.T n))
            (by linarith [survivalProb_le_one (seq.hP n) (x n) (seq.isProbDist_pi n) (seq.T n)])
            zero_le_one
        have h2 : ∑ w : X n, ((seq.P n ^ seq.T n) z.1 w - (1 - s_sep) * seq.pi n w) *
            (1 - survivalProbVec (seq.P n) (x n) (seq.T n) w) ≤ s_sep := by
          calc ∑ w : X n, ((seq.P n ^ seq.T n) z.1 w - (1 - s_sep) * seq.pi n w) *
                (1 - survivalProbVec (seq.P n) (x n) (seq.T n) w)
              ≤ ∑ w : X n, ((seq.P n ^ seq.T n) z.1 w - (1 - s_sep) * seq.pi n w) * 1 :=
                Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
                  (by linarith [survivalProbVec_nonneg (seq.hP n) (x n) (seq.T n) w]) (hrem_nn w)
            _ = s_sep := by simp [hrem_sum]
        dsimp [ejpEps]
        nlinarith [(seq.pi_pos n (x n)).le]
      have hdiff_z : survivalProbVec (seq.P n) (x n) (seq.T n) z.1 -
          survivalProbVec (seq.P n) (x n) (seq.T n + seq.T n) z.1 ≤
          1 - ∑ w : X n, (seq.P n ^ seq.T n) z.1 w *
            survivalProbVec (seq.P n) (x n) (seq.T n) w := by
        have h1 : survivalProbVec (seq.P n) (x n) (seq.T n) z.1 =
            ∑ w : {u : X n // u ≠ x n},
              ((submatrixCompl (seq.P n) (x n)) ^ seq.T n) ⟨z.1, z.2⟩ w :=
          survivalProbVec_of_ne (seq.P n) z.2 (seq.T n)
        have h2 : survivalProbVec (seq.P n) (x n) (seq.T n + seq.T n) z.1 =
            ∑ w : {u : X n // u ≠ x n},
              ((submatrixCompl (seq.P n) (x n)) ^ seq.T n) ⟨z.1, z.2⟩ w *
                survivalProbVec (seq.P n) (x n) (seq.T n) w.1 := by
          rw [survivalProbVec_of_ne (seq.P n) z.2, pow_add]
          simp only [Matrix.mul_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [survivalProbVec_of_ne (seq.P n) w.2, Finset.mul_sum]
        have hrhs : 1 - ∑ w : X n, (seq.P n ^ seq.T n) z.1 w *
            survivalProbVec (seq.P n) (x n) (seq.T n) w =
            ∑ w : X n, (seq.P n ^ seq.T n) z.1 w *
              (1 - survivalProbVec (seq.P n) (x n) (seq.T n) w) := by
          have hrow : ∑ w : X n, (seq.P n ^ seq.T n) z.1 w = 1 := by
            simpa [Matrix.mulVec, dotProduct] using congrFun (pow_mem (seq.hP n) (seq.T n)).2 z.1
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hrow]
        rw [h1, h2, hrhs, ← Finset.sum_sub_distrib]
        calc ∑ w : {u : X n // u ≠ x n},
              (((submatrixCompl (seq.P n) (x n)) ^ seq.T n) ⟨z.1, z.2⟩ w -
                ((submatrixCompl (seq.P n) (x n)) ^ seq.T n) ⟨z.1, z.2⟩ w *
                  survivalProbVec (seq.P n) (x n) (seq.T n) w.1)
            = ∑ w : {u : X n // u ≠ x n},
                ((submatrixCompl (seq.P n) (x n)) ^ seq.T n) ⟨z.1, z.2⟩ w *
                  (1 - survivalProbVec (seq.P n) (x n) (seq.T n) w.1) := by
              refine Finset.sum_congr rfl fun w _ ↦ by ring
          _ ≤ ∑ w : {u : X n // u ≠ x n},
                (seq.P n ^ seq.T n) z.1 w.1 *
                  (1 - survivalProbVec (seq.P n) (x n) (seq.T n) w.1) :=
              Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right
                (submatrixCompl_pow_le_pow (seq.hP n) (x n) (seq.T n) z.2 w.2)
                (sub_nonneg.mpr (survivalProbVec_le_one (seq.hP n) (x n) (seq.T n) w.1))
          _ ≤ ∑ w : X n, (seq.P n ^ seq.T n) z.1 w *
                (1 - survivalProbVec (seq.P n) (x n) (seq.T n) w) :=
              sum_subtype_ne_le (x n)
                (fun w : X n ↦ (seq.P n ^ seq.T n) z.1 w *
                  (1 - survivalProbVec (seq.P n) (x n) (seq.T n) w))
                (fun w ↦ mul_nonneg ((pow_mem (seq.hP n) (seq.T n)).1 z.1 w)
                  (sub_nonneg.mpr (survivalProbVec_le_one (seq.hP n) (x n) (seq.T n) w)))
      exact hdiff_z.trans hhit_bd
    have hsum_bd : survivalProb (seq.P n) (x n) (seq.pi n) s -
        survivalProb (seq.P n) (x n) (seq.pi n) (s + seq.T n) ≤
        seq.ejpEps x n * survivalProb (seq.P n) (x n) (seq.pi n) (s - seq.T n) := by
      rw [hdiff_eq]
      have hcoeff_nn (z : {u : X n // u ≠ x n}) :
          0 ≤ ∑ w : {u : X n // u ≠ x n},
            seq.pi n w.1 * ((submatrixCompl (seq.P n) (x n)) ^ (s - seq.T n)) w z :=
        Finset.sum_nonneg fun w _ ↦ mul_nonneg (seq.pi_pos n w.1).le
          (((isRowSubstochastic_submatrixCompl (seq.hP n) (x n)).pow (s - seq.T n)).nonneg w z)
      calc ∑ z : {u : X n // u ≠ x n},
            (∑ w : {u : X n // u ≠ x n},
              seq.pi n w.1 * ((submatrixCompl (seq.P n) (x n)) ^ (s - seq.T n)) w z) *
              (survivalProbVec (seq.P n) (x n) (seq.T n) z.1 -
                survivalProbVec (seq.P n) (x n) (seq.T n + seq.T n) z.1)
          ≤ ∑ z : {u : X n // u ≠ x n},
              (∑ w : {u : X n // u ≠ x n},
                seq.pi n w.1 * ((submatrixCompl (seq.P n) (x n)) ^ (s - seq.T n)) w z) *
                seq.ejpEps x n :=
            Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hz_bd z) (hcoeff_nn z)
        _ = seq.ejpEps x n * survivalProb (seq.P n) (x n) (seq.pi n) (s - seq.T n) := by
            rw [← Finset.sum_mul, mul_comm]
            congr 1
            rw [Finset.sum_comm]
            simp only [survivalProb_def]
            rw [← sum_subtype_ne_eq (x n)
              (fun w : X n ↦ seq.pi n w * survivalProbVec (seq.P n) (x n) (s - seq.T n) w)
              (by simp)]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [survivalProbVec_of_ne (seq.P n) w.2, Finset.mul_sum]
    linarith
  intro t
  set k := t / seq.T n
  set t₀ := t % seq.T n
  have ht_decomp : t = k * seq.T n + t₀ := by
    rw [mul_comm]
    exact (Nat.div_add_mod t (seq.T n)).symm
  have ht₀_lt : t₀ < seq.T n := Nat.mod_lt t (by omega)
  have hind : ∀ i : ℕ,
      (1 - ε_bar n) * survivalProb (seq.P n) (x n) (seq.pi n) (i * seq.T n + t₀) ≤
        survivalProb (seq.P n) (x n) (seq.pi n) ((i + 1) * seq.T n + t₀) := by
    intro i
    induction i with
    | zero =>
      simp only [zero_mul, zero_add, one_mul]
      have hlow : 1 - seq.ejpEps x n ≤
          survivalProb (seq.P n) (x n) (seq.pi n) (seq.T n + t₀) := by
        have h1 := one_sub_survivalProb_stationary_le (seq.hP n) (seq.isProbDist_pi n)
          (seq.pi_vecMul n) (x n) (seq.T n + t₀)
        have hcast : (((seq.T n + t₀ : ℕ) : ℝ) + 1) * seq.pi n (x n) ≤ seq.ejpEps x n := by
          have ht₀_le : (t₀ : ℝ) ≤ (seq.T n : ℝ) := Nat.cast_le.mpr ht₀_lt.le
          push_cast
          dsimp [ejpEps]
          nlinarith [(seq.pi_pos n (x n)).le, seq.maxRelDiff_nonneg n]
        linarith
      have hle1 := survivalProb_le_one (seq.hP n) (x n) (seq.isProbDist_pi n) t₀
      nlinarith [hε_nn n]
    | succ i ih =>
      have hgeT : seq.T n ≤ (i + 1) * seq.T n + t₀ := by
        have : seq.T n ≤ (i + 1) * seq.T n := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hsub_eq : (i + 1) * seq.T n + t₀ - seq.T n = i * seq.T n + t₀ := by
        have hmul : (i + 1) * seq.T n = i * seq.T n + seq.T n := by ring
        omega
      have hadd_eq : (i + 1) * seq.T n + t₀ + seq.T n = (i + 2) * seq.T n + t₀ := by ring
      have hrec := hstep_rec ((i + 1) * seq.T n + t₀) hgeT
      rw [hsub_eq, hadd_eq] at hrec
      have h1mb_pos : 0 < 1 - ε_bar n := by linarith
      have heps_rel : seq.ejpEps x n = ε_bar n * (1 - ε_bar n) := hquad.symm
      have hnn_prev : 0 ≤ survivalProb (seq.P n) (x n) (seq.pi n) (i * seq.T n + t₀) :=
        survivalProb_nonneg (seq.hP n) (x n) (fun z ↦ (seq.pi_pos n z).le) _
      nlinarith [seq.ejpEps_nonneg x n]
  rw [ht_decomp]
  have h := hind k
  rw [Nat.succ_mul] at h
  convert h using 2
  ring

/-- **Corollary 3.7 (`\label{corollary1}`, Eq. (3.32))**: for every sequence
$x_n \in \mathcal{X}^{(n)}$ and every sequence $t_n \ge T(n)$,
$\mathbb{P}_{\pi^{(n)}}(\tau_{x_n} > t_n - T(n)) \sim
\mathbb{P}_{\pi^{(n)}}(\tau_{x_n} > t_n)$. -/
theorem corollary_3_6_shift_invariant (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible)
    (t : ℕ → ℕ) (ht : ∀ n, seq.T n ≤ t n) :
    Tendsto (fun n ↦
      survivalProb (seq.P n) (x n) (seq.pi n) (t n) /
        survivalProb (seq.P n) (x n) (seq.pi n) (t n - seq.T n)) atTop (𝓝 1) := by
  obtain ⟨ε_bar, hε_nn, hε_lim, hev⟩ := seq.lemma_3_5_ejp_uniform x hIrrSub
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' ?_ ?_ hε_lim
  · filter_upwards with n; exact norm_nonneg _
  · filter_upwards [hev, seq.survivalProb_stationary_pos x hIrrSub] with n hstep hpos
    have hlow : 1 - ε_bar n ≤
        survivalProb (seq.P n) (x n) (seq.pi n) (t n) /
          survivalProb (seq.P n) (x n) (seq.pi n) (t n - seq.T n) := by
      rw [le_div_iff₀ (hpos (t n - seq.T n))]
      convert hstep (t n - seq.T n) using 2
      exact (Nat.sub_add_cancel (ht n)).symm
    have hhigh : survivalProb (seq.P n) (x n) (seq.pi n) (t n) /
        survivalProb (seq.P n) (x n) (seq.pi n) (t n - seq.T n) ≤ 1 := by
      rw [div_le_one (hpos (t n - seq.T n))]
      exact survivalProb_antitone (seq.hP n) (x n) (fun z ↦ (seq.pi_pos n z).le)
        (Nat.sub_le (t n) (seq.T n))
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨by linarith, by linarith [hε_nn n]⟩

/-- Uniform worst-case initial state ratio bound for $t \ge T(n)$
(Proposition 3.4, `\label{le:max}`, Eq. (3.13), uniform in $t$). -/
theorem prop_3_3_uniform_worst_start_bound (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible) :
    ∃ η : ℕ → ℝ,
      Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ (t : ℕ) (y : X n), seq.T n ≤ t →
        survivalProbVec (seq.P n) (x n) t y ≤
          (1 + η n) * survivalProb (seq.P n) (x n) (seq.pi n) t := by
  obtain ⟨ε_bar, hε_nn, hε_lim, hev⟩ := seq.lemma_3_5_ejp_uniform x hIrrSub
  let η : ℕ → ℝ := fun n ↦ (1 + seq.maxRelDiff n) / (1 - ε_bar n) - 1
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    have hnum : Tendsto (fun n ↦ 1 + seq.maxRelDiff n) atTop (𝓝 1) := by
      have h := seq.tendsto_maxRelDiff.const_add (1 : ℝ)
      rw [add_zero] at h
      exact h
    have hden : Tendsto (fun n ↦ 1 - ε_bar n) atTop (𝓝 1) := by
      have h := hε_lim.const_sub (1 : ℝ)
      rw [sub_zero] at h
      exact h
    have hq := (hnum.div hden one_ne_zero).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rw [div_one, sub_self] at hq
    dsimp [η]
    exact hq
  refine ⟨η, hη_lim, ?_⟩
  filter_upwards [hev, hε_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with n hstep hε_half t y ht
  have h1mb_pos : 0 < 1 - ε_bar n := by linarith
  have hsplit : t = seq.T n + (t - seq.T n) := (Nat.add_sub_of_le ht).symm
  have h1 : survivalProbVec (seq.P n) (x n) t y ≤
      (1 + seq.maxRelDiff n) * survivalProb (seq.P n) (x n) (seq.pi n) (t - seq.T n) := by
    calc survivalProbVec (seq.P n) (x n) t y
        ≤ survivalProb (seq.P n) (x n) (fun z ↦ (seq.P n ^ seq.T n) y z) (t - seq.T n) := by
          conv_lhs => rw [hsplit]
          simp only [survivalProb_def]
          exact survivalProbVec_add_le (seq.hP n) (x n) y (seq.T n) (t - seq.T n)
      _ ≤ (1 + seq.maxRelDiff n) * survivalProb (seq.P n) (x n) (seq.pi n) (t - seq.T n) := by
          simp only [survivalProb_def, Finset.mul_sum]
          refine Finset.sum_le_sum fun z _ ↦ ?_
          have := mul_le_mul_of_nonneg_right (seq.pow_T_bounds_of_maxRelDiff n y z).2
            (survivalProbVec_nonneg (seq.hP n) (x n) (t - seq.T n) z)
          linarith
  have h2 : (1 - ε_bar n) * survivalProb (seq.P n) (x n) (seq.pi n) (t - seq.T n) ≤
      survivalProb (seq.P n) (x n) (seq.pi n) t := by
    have := hstep (t - seq.T n)
    rw [add_comm] at this
    rwa [← hsplit] at this
  have h3 : survivalProb (seq.P n) (x n) (seq.pi n) (t - seq.T n) ≤
      (1 - ε_bar n)⁻¹ * survivalProb (seq.P n) (x n) (seq.pi n) t :=
    (le_inv_mul_iff₀ h1mb_pos).mpr h2
  have h4 := h1.trans (mul_le_mul_of_nonneg_left h3
    (add_nonneg zero_le_one (seq.maxRelDiff_nonneg n)))
  have h5 : (1 + seq.maxRelDiff n) *
      ((1 - ε_bar n)⁻¹ * survivalProb (seq.P n) (x n) (seq.pi n) t) =
      (1 + η n) * survivalProb (seq.P n) (x n) (seq.pi n) t := by
    dsimp [η]
    field_simp [h1mb_pos.ne']
    ring
  rwa [h5] at h4

/-- **Proposition 3.4 (`\label{le:max}`, Eq. (3.13))**: for every sequence
$x_n \in \mathcal{X}^{(n)}$ and every sequence $t_n \ge T(n)$,
$\max_{y \in \mathcal{X}^{(n)}} \mathbb{P}_y(\tau_{x_n} > t_n)
\sim \mathbb{P}_{\pi^{(n)}}(\tau_{x_n} > t_n)$. -/
theorem prop_3_3_max_survivalProb (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible)
    (t : ℕ → ℕ) (ht : ∀ n, seq.T n ≤ t n) :
    Tendsto (fun n ↦
      (Finset.univ.sup' Finset.univ_nonempty
        (fun y : X n ↦ survivalProbVec (seq.P n) (x n) (t n) y)) /
        survivalProb (seq.P n) (x n) (seq.pi n) (t n)) atTop (𝓝 1) := by
  obtain ⟨η, hη_lim, hev⟩ := seq.prop_3_3_uniform_worst_start_bound x hIrrSub
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' ?_ ?_ (by simpa using hη_lim.abs)
  · filter_upwards with n; exact norm_nonneg _
  · filter_upwards [hev, seq.survivalProb_stationary_pos x hIrrSub] with n hbd hpos
    have hlow : survivalProb (seq.P n) (x n) (seq.pi n) (t n) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun y : X n ↦ survivalProbVec (seq.P n) (x n) (t n) y) := by
      calc survivalProb (seq.P n) (x n) (seq.pi n) (t n)
          ≤ ∑ y : X n, seq.pi n y *
              Finset.univ.sup' Finset.univ_nonempty
                (fun w : X n ↦ survivalProbVec (seq.P n) (x n) (t n) w) :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun w : X n ↦ survivalProbVec (seq.P n) (x n) (t n) w)
                (Finset.mem_univ y)) (seq.pi_pos n y).le
        _ = Finset.univ.sup' Finset.univ_nonempty
              (fun y : X n ↦ survivalProbVec (seq.P n) (x n) (t n) y) := by
            rw [← Finset.sum_mul, (seq.isProbDist_pi n).sum_eq_one, one_mul]
    have hhigh : Finset.univ.sup' Finset.univ_nonempty
          (fun y : X n ↦ survivalProbVec (seq.P n) (x n) (t n) y) ≤
        (1 + η n) * survivalProb (seq.P n) (x n) (seq.pi n) (t n) :=
      Finset.sup'_le _ _ fun y _ ↦ hbd (t n) y (ht n)
    rw [Real.norm_eq_abs, div_sub_one (hpos (t n)).ne', abs_div, abs_of_pos (hpos (t n)),
      div_le_iff₀ (hpos (t n)), abs_le]
    have hnn : 0 ≤ η n := by nlinarith [hlow, hhigh, hpos (t n)]
    rw [abs_of_nonneg hnn]
    exact ⟨by nlinarith [hpos (t n)], by linarith⟩

/-- **Lemma 3.9 (`\label{le:lambda-small}`, Eq. (3.34))**: for every sequence
$x_n \in \mathcal{X}^{(n)}$ with irreducible killed submatrix $[P^{(n)}]_{x_n}$,
$\lambda_{x_n}^{T(n)} \to 1$. -/
theorem lemma_3_9_perronEigenvalue_pow_T (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible) :
    Tendsto (fun n ↦ (perronEigenvalue (seq.P n) (x n)) ^ seq.T n) atTop (𝓝 1) := by
  obtain ⟨ε_bar, hε_nn, hε_lim, hev⟩ := seq.lemma_3_5_ejp_uniform x hIrrSub
  have hPrimEv : ∀ᶠ n in atTop, (submatrixCompl (seq.P n) (x n)).IsPrimitive :=
    seq.eventually_isPrimitive_submatrixCompl x hIrrSub
  have hlow_ev : ∀ᶠ n in atTop,
      1 - ε_bar n ≤ (perronEigenvalue (seq.P n) (x n)) ^ seq.T n := by
    filter_upwards [hev, hPrimEv, seq.hT.eventually_ge_atTop 1,
      eventually_nonempty_compl_of_tendsto_card seq.hCard,
      hε_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      (seq.tendsto_ejpEps x).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
      with n hstep hPrim_n hT1 hne hε_half hlt4
    have : Nonempty {y : X n // y ≠ x n} := hne (x n)
    have hlam_pos : 0 < perronEigenvalue (seq.P n) (x n) :=
      (perronRoot_submatrixCompl_pos_and_lt_one (seq.hP n) (seq.hIrr n) (x n) (hIrrSub n)).1
    have h1mb_pos : 0 < 1 - ε_bar n := by linarith
    have hm_low (m : ℕ) : (1 - seq.ejpEps x n) * (1 - ε_bar n) ^ m ≤
        survivalProb (seq.P n) (x n) (seq.pi n) ((m + 1) * seq.T n) := by
      induction m with
      | zero =>
        simp only [zero_add, pow_zero, mul_one, one_mul]
        have h0 := one_sub_survivalProb_stationary_le (seq.hP n) (seq.isProbDist_pi n)
          (seq.pi_vecMul n) (x n) (seq.T n)
        have hπ_nn : 0 ≤ seq.pi n (x n) := (seq.pi_pos n (x n)).le
        have hrel_nn : 0 ≤ seq.maxRelDiff n := seq.maxRelDiff_nonneg n
        have heps_le : ((seq.T n : ℝ) + 1) * seq.pi n (x n) ≤ seq.ejpEps x n := by
          dsimp [ejpEps]; nlinarith
        linarith
      | succ m ih =>
        rw [pow_succ, Nat.succ_mul]
        calc (1 - seq.ejpEps x n) * ((1 - ε_bar n) ^ m * (1 - ε_bar n))
            = (1 - ε_bar n) * ((1 - seq.ejpEps x n) * (1 - ε_bar n) ^ m) := by ring
          _ ≤ (1 - ε_bar n) * survivalProb (seq.P n) (x n) (seq.pi n) ((m + 1) * seq.T n) :=
              mul_le_mul_of_nonneg_left ih h1mb_pos.le
          _ ≤ survivalProb (seq.P n) (x n) (seq.pi n) ((m + 1) * seq.T n + seq.T n) :=
              hstep ((m + 1) * seq.T n)
    have hdot_pos : 0 < qsdProb (hIrrSub n) ⬝ᵥ rightEigenvecNorm (hIrrSub n) := by
      rw [qsdProb_dot_rightEigenvecNorm]; exact zero_lt_one
    have hmulT_top : Tendsto (fun m : ℕ ↦ (m + 1) * seq.T n) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by
        have hle : m + 1 ≤ (m + 1) * seq.T n := Nat.le_mul_of_pos_right _ (by omega)
        omega⟩
    have hlim_sub : Tendsto (fun m : ℕ ↦
        survivalProb (seq.P n) (x n) (seq.pi n) ((m + 1) * seq.T n) /
          ((perronEigenvalue (seq.P n) (x n)) ^ seq.T n) ^ (m + 1)) atTop
        (𝓝 ((seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n)) /
          (qsdProb (hIrrSub n) ⬝ᵥ rightEigenvecNorm (hIrrSub n)))) := by
      have hdiv := (tendsto_survivalProb_div (seq.hP n) (seq.hIrr n) hPrim_n
        (α' := seq.pi n) (α := qsdProb (hIrrSub n)) hdot_pos).comp hmulT_top
      refine hdiv.congr fun m ↦ ?_
      dsimp [Function.comp]
      rw [survivalProb_qsdProb, ← pow_mul, mul_comm]
    by_contra hlt
    push Not at hlt
    have hr_gt : 1 < (1 - ε_bar n) / (perronEigenvalue (seq.P n) (x n)) ^ seq.T n :=
      (one_lt_div (pow_pos hlam_pos _)).mpr hlt
    have hc_pos : 0 < (1 - seq.ejpEps x n) / (perronEigenvalue (seq.P n) (x n)) ^ seq.T n :=
      div_pos (by linarith) (pow_pos hlam_pos _)
    have hdiv_tendsto := (tendsto_pow_atTop_atTop_of_one_lt hr_gt).const_mul_atTop hc_pos
    have hlim_top : Tendsto (fun m : ℕ ↦
        survivalProb (seq.P n) (x n) (seq.pi n) ((m + 1) * seq.T n) /
          ((perronEigenvalue (seq.P n) (x n)) ^ seq.T n) ^ (m + 1)) atTop atTop := by
      refine tendsto_atTop_mono (fun m ↦ ?_) hdiv_tendsto
      rw [pow_succ', div_pow, ← mul_div_mul_comm]
      exact div_le_div_of_nonneg_right (hm_low m)
        (mul_nonneg (pow_nonneg hlam_pos.le _) (pow_nonneg (pow_nonneg hlam_pos.le _) m))
    exact not_tendsto_nhds_of_tendsto_atTop hlim_top _ hlim_sub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hε_lim.const_sub (1 : ℝ)) tendsto_const_nhds ?_ ?_
  · exact hlow_ev
  · filter_upwards [eventually_nonempty_compl_of_tendsto_card seq.hCard] with n hne
    have : Nonempty {y : X n // y ≠ x n} := hne (x n)
    have hlam := perronRoot_submatrixCompl_pos_and_lt_one (seq.hP n) (seq.hIrr n) (x n) (hIrrSub n)
    exact pow_le_one₀ hlam.1.le hlam.2.le

/-- **Proposition 3.8 (`\label{pr:mean-pi}`, Eq. (2.9))**: for every sequence
$x_n \in \mathcal{X}^{(n)}$ with irreducible killed submatrix $[P^{(n)}]_{x_n}$,
$\mathbb{E}_{\mu^\star_{x_n}}[\tau_{x_n}] = (1 - \lambda_{x_n})^{-1} \sim
\mathbb{E}_{\pi^{(n)}}[\tau_{x_n}] \sim R_{T(n)}(x_n) / \pi^{(n)}(x_n)$, and consequently
$1 - \lambda_{x_n} \sim \pi^{(n)}(x_n) / R_{T(n)}(x_n)$. -/
theorem prop_3_8_meanHittingTime_qsd (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible) :
    Tendsto (fun n ↦
      (1 - perronEigenvalue (seq.P n) (x n))⁻¹ /
        (∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t)) atTop (𝓝 1) ∧
    Tendsto (fun n ↦
      (1 - perronEigenvalue (seq.P n) (x n)) /
        (seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n))) atTop (𝓝 1) := by
  obtain ⟨η, hη_lim, hev_max⟩ := seq.prop_3_3_uniform_worst_start_bound x hIrrSub
  have hlamT := seq.lemma_3_9_perronEigenvalue_pow_T x hIrrSub
  have hprop31 := seq.prop_3_1_meanHittingTime_stationary x
  have hT_div_mean : Tendsto (fun n ↦
      (seq.T n : ℝ) / (∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t)) atTop (𝓝 0) := by
    have hbd_lim : Tendsto (fun n ↦
        ((seq.T n : ℝ) * piMax (seq.pi n)) /
          ((∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t) /
            (expectedReturns (seq.P n) (seq.T n) (x n) / seq.pi n (x n)))) atTop (𝓝 0) := by
      have hdiv := seq.hp2.div hprop31 one_ne_zero
      rwa [zero_div] at hdiv
    refine squeeze_zero' ?_ ?_ hbd_lim
    · filter_upwards with n
      exact div_nonneg (Nat.cast_nonneg _)
        (tsum_nonneg fun t ↦ survivalProb_nonneg (seq.hP n) (x n) (fun z ↦ (seq.pi_pos n z).le) t)
    · filter_upwards [seq.survivalProb_stationary_pos x hIrrSub,
        hprop31.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n _ hratio_gt
      have hR_ge : (1 : ℝ) ≤ expectedReturns (seq.P n) (seq.T n) (x n) :=
        one_le_expectedReturns (seq.hP n) (seq.T n) (x n)
      have hπ_le : seq.pi n (x n) ≤ piMax (seq.pi n) :=
        Finset.le_sup' (seq.pi n) (Finset.mem_univ (x n))
      have hπ_pos := seq.pi_pos n (x n)
      have hden_ratio_pos : 0 < expectedReturns (seq.P n) (seq.T n) (x n) / seq.pi n (x n) :=
        div_pos (zero_lt_one.trans_le hR_ge) hπ_pos
      have hmean_pos : 0 < ∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t := by
        have h1 := (lt_div_iff₀ hden_ratio_pos).mp hratio_gt
        nlinarith
      have hden_pos : 0 < (∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t) /
          (expectedReturns (seq.P n) (seq.T n) (x n) / seq.pi n (x n)) :=
        div_pos hmean_pos hden_ratio_pos
      rw [div_le_div_iff₀ hmean_pos hden_pos]
      have hquot : ((∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t) /
          (expectedReturns (seq.P n) (seq.T n) (x n) / seq.pi n (x n))) =
          (∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t) *
            seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n) := by
        field_simp [hπ_pos.ne']
      rw [hquot, ← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans_le hR_ge)]
      have hstep1 : (seq.T n : ℝ) *
          ((∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t) * seq.pi n (x n)) ≤
          (seq.T n : ℝ) * piMax (seq.pi n) *
            ∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t := by
        have hcomm : (seq.T n : ℝ) *
            ((∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t) * seq.pi n (x n)) =
            (seq.T n : ℝ) * seq.pi n (x n) *
              ∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t := by ring
        rw [hcomm]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hπ_le (Nat.cast_nonneg _)) hmean_pos.le
      exact hstep1.trans (le_mul_of_one_le_right
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_trans hπ_pos.le hπ_le)) hmean_pos.le)
        hR_ge)
  let err : ℕ → ℝ := fun n ↦
    (seq.T n : ℝ) / (∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t) +
      seq.maxRelDiff n +
      (1 - (perronEigenvalue (seq.P n) (x n)) ^ seq.T n) *
        ((seq.T n : ℝ) / (∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t) + (1 + η n))
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    have h1 := hT_div_mean.add seq.tendsto_maxRelDiff
    rw [add_zero] at h1
    have h2 : Tendsto (fun n ↦ 1 - (perronEigenvalue (seq.P n) (x n)) ^ seq.T n) atTop (𝓝 0) := by
      simpa using hlamT.const_sub (1 : ℝ)
    have h3 : Tendsto (fun n ↦
        (seq.T n : ℝ) / (∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t) + (1 + η n))
        atTop (𝓝 1) := by
      have := hT_div_mean.add (hη_lim.const_add (1 : ℝ))
      simpa using this
    have hsum := h1.add (h2.mul h3)
    rw [zero_mul, add_zero] at hsum
    exact hsum
  have hfirst : Tendsto (fun n ↦
      (1 - perronEigenvalue (seq.P n) (x n))⁻¹ /
        (∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' ?_ ?_ herr_lim
    · filter_upwards with n; exact norm_nonneg _
    · filter_upwards [eventually_nonempty_compl_of_tendsto_card seq.hCard,
        hprop31.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), hev_max,
        seq.tendsto_maxRelDiff.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        hη_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        hη_lim.eventually (Ioi_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0))]
        with n hne hratio_gt hmax_bd hrel_half hη_half hη_low
      have : Nonempty {y : X n // y ≠ x n} := hne (x n)
      have hlam := perronRoot_submatrixCompl_pos_and_lt_one
        (seq.hP n) (seq.hIrr n) (x n) (hIrrSub n)
      have hlam_pos : 0 < perronEigenvalue (seq.P n) (x n) := hlam.1
      have hlam_lt1 : perronEigenvalue (seq.P n) (x n) < 1 := hlam.2
      have hqsd_sum : ∑' t : ℕ, survivalProb (seq.P n) (x n) (qsdProb (hIrrSub n)) t =
          (1 - perronEigenvalue (seq.P n) (x n))⁻¹ := by
        simpa [survivalProb_qsdProb] using tsum_geometric_of_lt_one hlam_pos.le hlam_lt1
      have hmean_pos : 0 < ∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t := by
        have hR_ge : (1 : ℝ) ≤ expectedReturns (seq.P n) (seq.T n) (x n) :=
          one_le_expectedReturns (seq.hP n) (seq.T n) (x n)
        have hden_ratio_pos : 0 < expectedReturns (seq.P n) (seq.T n) (x n) / seq.pi n (x n) :=
          div_pos (zero_lt_one.trans_le hR_ge) (seq.pi_pos n (x n))
        have h1 := (lt_div_iff₀ hden_ratio_pos).mp hratio_gt
        nlinarith
      have hsumm_pi : Summable (fun t : ℕ ↦ survivalProb (seq.P n) (x n) (seq.pi n) t) := by
        by_contra hns
        rw [tsum_eq_zero_of_not_summable hns] at hmean_pos
        exact lt_irrefl 0 hmean_pos
      have hsumm_qsd : Summable (fun t : ℕ ↦
          survivalProb (seq.P n) (x n) (qsdProb (hIrrSub n)) t) := by
        simpa [survivalProb_qsdProb] using summable_geometric_of_lt_one hlam_pos.le hlam_lt1
      have hsplit_qsd := hsumm_qsd.sum_add_tsum_nat_add (seq.T n)
      rw [hqsd_sum] at hsplit_qsd
      have hhead_le : ∑ t ∈ Finset.range (seq.T n),
          survivalProb (seq.P n) (x n) (qsdProb (hIrrSub n)) t ≤ (seq.T n : ℝ) := by
        calc ∑ t ∈ Finset.range (seq.T n),
              survivalProb (seq.P n) (x n) (qsdProb (hIrrSub n)) t
            ≤ ∑ _ ∈ Finset.range (seq.T n), (1 : ℝ) :=
              Finset.sum_le_sum fun t _ ↦
                survivalProb_le_one (seq.hP n) (x n) (isProbDist_qsdProb (hIrrSub n)) t
          _ = (seq.T n : ℝ) := by simp
      have hhead_nn : 0 ≤ ∑ t ∈ Finset.range (seq.T n),
          survivalProb (seq.P n) (x n) (qsdProb (hIrrSub n)) t :=
        Finset.sum_nonneg fun t _ ↦ survivalProb_nonneg (seq.hP n) (x n)
          (qsdProb_nonneg (hIrrSub n)) t
      have hsumm_z (z : X n) : Summable (fun s : ℕ ↦ survivalProbVec (seq.P n) (x n) s z) := by
        by_cases hz : z = x n
        · subst hz; simp
        · refine Summable.of_nonneg_of_le (fun s ↦ survivalProbVec_nonneg (seq.hP n) (x n) s z)
            (fun s ↦ ?_) (hsumm_pi.mul_left ((seq.pi n z)⁻¹))
          have hle : seq.pi n z * survivalProbVec (seq.P n) (x n) s z ≤
              survivalProb (seq.P n) (x n) (seq.pi n) s :=
            Finset.single_le_sum
              (fun w _ ↦ mul_nonneg (seq.pi_pos n w).le
                (survivalProbVec_nonneg (seq.hP n) (x n) s w))
              (Finset.mem_univ z)
          exact (le_inv_mul_iff₀ (seq.pi_pos n z)).mpr hle
      have htail_eq : ∑' s : ℕ, survivalProb (seq.P n) (x n) (qsdProb (hIrrSub n)) (s + seq.T n) =
          ∑ z : X n, (qsdProb (hIrrSub n) ᵥ* seq.P n ^ seq.T n) z *
            (∑' s : ℕ, survivalProbVec (seq.P n) (x n) s z) -
          ∑ z : {u : X n // u ≠ x n},
            ((qsdProb (hIrrSub n) ᵥ* seq.P n ^ seq.T n) z.1 -
              ∑ w : {u : X n // u ≠ x n},
                qsdProb (hIrrSub n) w.1 * ((submatrixCompl (seq.P n) (x n)) ^ seq.T n) w z) *
              (∑' s : ℕ, survivalProbVec (seq.P n) (x n) s z.1) := by
        have hterm_add (s : ℕ) :
            survivalProb (seq.P n) (x n) (qsdProb (hIrrSub n)) (s + seq.T n) =
              ∑ z : X n, (qsdProb (hIrrSub n) ᵥ* seq.P n ^ seq.T n) z *
                survivalProbVec (seq.P n) (x n) s z -
              ∑ z : {u : X n // u ≠ x n},
                ((qsdProb (hIrrSub n) ᵥ* seq.P n ^ seq.T n) z.1 -
                  ∑ w : {u : X n // u ≠ x n},
                    qsdProb (hIrrSub n) w.1 * ((submatrixCompl (seq.P n) (x n)) ^ seq.T n) w z) *
                  survivalProbVec (seq.P n) (x n) s z.1 := by
          rw [add_comm]
          exact survivalProb_add_eq_sub (seq.P n) (x n) (qsdProb (hIrrSub n)) (seq.T n) s
        simp_rw [hterm_add]
        have hs1 : Summable (fun s : ℕ ↦ ∑ z : X n, (qsdProb (hIrrSub n) ᵥ* seq.P n ^ seq.T n) z *
            survivalProbVec (seq.P n) (x n) s z) :=
          summable_sum fun z _ ↦ (hsumm_z z).mul_left _
        have hs2 : Summable (fun s : ℕ ↦ ∑ z : {u : X n // u ≠ x n},
            ((qsdProb (hIrrSub n) ᵥ* seq.P n ^ seq.T n) z.1 -
              ∑ w : {u : X n // u ≠ x n},
                qsdProb (hIrrSub n) w.1 * ((submatrixCompl (seq.P n) (x n)) ^ seq.T n) w z) *
              survivalProbVec (seq.P n) (x n) s z.1) :=
          summable_sum fun z _ ↦ (hsumm_z z.1).mul_left _
        rw [Summable.tsum_sub hs1 hs2,
          Summable.tsum_finsetSum (s := Finset.univ) fun z _ ↦ (hsumm_z z).mul_left _,
          Summable.tsum_finsetSum (s := Finset.univ) fun z _ ↦ (hsumm_z z.1).mul_left _]
        simp_rw [tsum_mul_left]
      have hmean_sum_z : ∑ z : X n, seq.pi n z * (∑' s : ℕ, survivalProbVec (seq.P n) (x n) s z) =
          ∑' s : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) s := by
        simp_rw [← tsum_mul_left]
        rw [← Summable.tsum_finsetSum (s := Finset.univ)
          (fun z _ ↦ (hsumm_z z).mul_left (seq.pi n z))]
        rfl
      have hqsd_T_bd (z : X n) :
          (1 - seq.maxRelDiff n) * seq.pi n z ≤ (qsdProb (hIrrSub n) ᵥ* seq.P n ^ seq.T n) z ∧
          (qsdProb (hIrrSub n) ᵥ* seq.P n ^ seq.T n) z ≤ (1 + seq.maxRelDiff n) * seq.pi n z := by
        simp only [Matrix.vecMul, dotProduct]
        constructor
        · calc (1 - seq.maxRelDiff n) * seq.pi n z
              = ∑ w : X n, qsdProb (hIrrSub n) w * ((1 - seq.maxRelDiff n) * seq.pi n z) := by
                rw [← Finset.sum_mul, sum_qsdProb (hIrrSub n), one_mul]
            _ ≤ ∑ w : X n, qsdProb (hIrrSub n) w * (seq.P n ^ seq.T n) w z :=
                Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
                  (seq.pow_T_bounds_of_maxRelDiff n w z).1 (qsdProb_nonneg (hIrrSub n) w)
        · calc ∑ w : X n, qsdProb (hIrrSub n) w * (seq.P n ^ seq.T n) w z
              ≤ ∑ w : X n, qsdProb (hIrrSub n) w * ((1 + seq.maxRelDiff n) * seq.pi n z) :=
                Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
                  (seq.pow_T_bounds_of_maxRelDiff n w z).2 (qsdProb_nonneg (hIrrSub n) w)
            _ = (1 + seq.maxRelDiff n) * seq.pi n z := by
                rw [← Finset.sum_mul, sum_qsdProb (hIrrSub n), one_mul]
      have h1pη : 0 ≤ 1 + η n := by linarith [hη_low]
      have hz_mean_bd (z : X n) :
          ∑' s : ℕ, survivalProbVec (seq.P n) (x n) s z ≤
            (seq.T n : ℝ) + (1 + η n) * (∑' s : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) s) := by
        have hsp := (hsumm_z z).sum_add_tsum_nat_add (seq.T n)
        have hhd : ∑ s ∈ Finset.range (seq.T n), survivalProbVec (seq.P n) (x n) s z ≤
            (seq.T n : ℝ) := by
          calc ∑ s ∈ Finset.range (seq.T n), survivalProbVec (seq.P n) (x n) s z
              ≤ ∑ _ ∈ Finset.range (seq.T n), (1 : ℝ) :=
                Finset.sum_le_sum fun s _ ↦ survivalProbVec_le_one (seq.hP n) (x n) s z
            _ = (seq.T n : ℝ) := by simp
        have htl : ∑' s : ℕ, survivalProbVec (seq.P n) (x n) (s + seq.T n) z ≤
            (1 + η n) * (∑' s : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) s) := by
          rw [← tsum_mul_left]
          refine Summable.tsum_le_tsum (fun s ↦ ?_)
            ((hsumm_z z).comp_injective (add_left_injective _)) (hsumm_pi.mul_left _)
          conv_lhs => rw [add_comm]
          exact (hmax_bd (seq.T n + s) z (Nat.le_add_right (seq.T n) s)).trans
            (mul_le_mul_of_nonneg_left
              (survivalProb_antitone (seq.hP n) (x n) (fun w ↦ (seq.pi_pos n w).le)
                (Nat.le_add_left s (seq.T n))) h1pη)
        linarith
      obtain ⟨hdef_nn, hdef_sum⟩ :=
        submatrixDiff_nonneg_and_sum_le (seq.hP n) (isProbDist_qsdProb (hIrrSub n)) (x n) (seq.T n)
      rw [survivalProb_qsdProb] at hdef_sum
      have hrhs_nn : 0 ≤ (seq.T n : ℝ) + (1 + η n) *
          (∑' s : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) s) :=
        add_nonneg (Nat.cast_nonneg _) (mul_nonneg h1pη hmean_pos.le)
      have hdefect_bd : 0 ≤ ∑ z : {u : X n // u ≠ x n},
            ((qsdProb (hIrrSub n) ᵥ* seq.P n ^ seq.T n) z.1 -
              ∑ w : {u : X n // u ≠ x n},
                qsdProb (hIrrSub n) w.1 * ((submatrixCompl (seq.P n) (x n)) ^ seq.T n) w z) *
              (∑' s : ℕ, survivalProbVec (seq.P n) (x n) s z.1) ∧
          ∑ z : {u : X n // u ≠ x n},
            ((qsdProb (hIrrSub n) ᵥ* seq.P n ^ seq.T n) z.1 -
              ∑ w : {u : X n // u ≠ x n},
                qsdProb (hIrrSub n) w.1 * ((submatrixCompl (seq.P n) (x n)) ^ seq.T n) w z) *
              (∑' s : ℕ, survivalProbVec (seq.P n) (x n) s z.1) ≤
          (1 - (perronEigenvalue (seq.P n) (x n)) ^ seq.T n) *
            ((seq.T n : ℝ) + (1 + η n) *
              (∑' s : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) s)) := by
        refine ⟨Finset.sum_nonneg fun z _ ↦ mul_nonneg (hdef_nn z)
          (tsum_nonneg fun s ↦ survivalProbVec_nonneg (seq.hP n) (x n) s z.1), ?_⟩
        calc ∑ z : {u : X n // u ≠ x n},
              ((qsdProb (hIrrSub n) ᵥ* seq.P n ^ seq.T n) z.1 -
                ∑ w : {u : X n // u ≠ x n},
                  qsdProb (hIrrSub n) w.1 * ((submatrixCompl (seq.P n) (x n)) ^ seq.T n) w z) *
                (∑' s : ℕ, survivalProbVec (seq.P n) (x n) s z.1)
            ≤ ∑ z : {u : X n // u ≠ x n},
                ((qsdProb (hIrrSub n) ᵥ* seq.P n ^ seq.T n) z.1 -
                  ∑ w : {u : X n // u ≠ x n},
                    qsdProb (hIrrSub n) w.1 * ((submatrixCompl (seq.P n) (x n)) ^ seq.T n) w z) *
                  ((seq.T n : ℝ) + (1 + η n) *
                    (∑' s : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) s)) :=
              Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hz_mean_bd z.1) (hdef_nn z)
          _ ≤ (1 - (perronEigenvalue (seq.P n) (x n)) ^ seq.T n) *
                ((seq.T n : ℝ) + (1 + η n) *
                  (∑' s : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) s)) := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right hdef_sum hrhs_nn
      have hmain1_low : (1 - seq.maxRelDiff n) *
          (∑' s : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) s) ≤
          ∑ z : X n, (qsdProb (hIrrSub n) ᵥ* seq.P n ^ seq.T n) z *
            (∑' s : ℕ, survivalProbVec (seq.P n) (x n) s z) := by
        rw [← hmean_sum_z, Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ ↦ ?_
        have hsum_nn : 0 ≤ ∑' s : ℕ, survivalProbVec (seq.P n) (x n) s z :=
          tsum_nonneg fun s ↦ survivalProbVec_nonneg (seq.hP n) (x n) s z
        have := mul_le_mul_of_nonneg_right (hqsd_T_bd z).1 hsum_nn
        linarith
      have hmain1_high : ∑ z : X n, (qsdProb (hIrrSub n) ᵥ* seq.P n ^ seq.T n) z *
            (∑' s : ℕ, survivalProbVec (seq.P n) (x n) s z) ≤
          (1 + seq.maxRelDiff n) *
            (∑' s : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) s) := by
        rw [← hmean_sum_z, Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ ↦ ?_
        have hsum_nn : 0 ≤ ∑' s : ℕ, survivalProbVec (seq.P n) (x n) s z :=
          tsum_nonneg fun s ↦ survivalProbVec_nonneg (seq.hP n) (x n) s z
        have := mul_le_mul_of_nonneg_right (hqsd_T_bd z).2 hsum_nn
        linarith
      have herr_mul : err n * (∑' s : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) s) =
          (seq.T n : ℝ) + seq.maxRelDiff n *
            (∑' s : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) s) +
          (1 - (perronEigenvalue (seq.P n) (x n)) ^ seq.T n) *
            ((seq.T n : ℝ) + (1 + η n) *
              (∑' s : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) s)) := by
        dsimp [err]
        field_simp [hmean_pos.ne']
      rw [Real.norm_eq_abs, div_sub_one hmean_pos.ne', abs_div, abs_of_pos hmean_pos,
        div_le_iff₀ hmean_pos, abs_le]
      refine ⟨?_, ?_⟩
      · have hlow_all : (1 - seq.maxRelDiff n) *
            (∑' s : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) s) -
            (1 - (perronEigenvalue (seq.P n) (x n)) ^ seq.T n) *
              ((seq.T n : ℝ) + (1 + η n) *
                (∑' s : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) s)) ≤
            (1 - perronEigenvalue (seq.P n) (x n))⁻¹ := by linarith
        linarith [herr_mul, (Nat.cast_nonneg (seq.T n) : (0 : ℝ) ≤ seq.T n)]
      · have hhigh_all : (1 - perronEigenvalue (seq.P n) (x n))⁻¹ ≤
            (seq.T n : ℝ) + (1 + seq.maxRelDiff n) *
              (∑' s : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) s) := by linarith
        have hlamT_le : (perronEigenvalue (seq.P n) (x n)) ^ seq.T n ≤ 1 :=
          pow_le_one₀ hlam_pos.le hlam_lt1.le
        have hrem_nn : 0 ≤ (1 - (perronEigenvalue (seq.P n) (x n)) ^ seq.T n) *
            ((seq.T n : ℝ) + (1 + η n) *
              (∑' s : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) s)) :=
          mul_nonneg (sub_nonneg.mpr hlamT_le) hrhs_nn
        linarith [herr_mul]
  refine ⟨hfirst, ?_⟩
  have hcomb : Tendsto (fun n ↦
      ((1 - perronEigenvalue (seq.P n) (x n))⁻¹ /
        (∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t))⁻¹ *
      ((∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t) /
        (expectedReturns (seq.P n) (seq.T n) (x n) / seq.pi n (x n)))⁻¹) atTop (𝓝 1) := by
    simpa using (hfirst.inv₀ one_ne_zero).mul (hprop31.inv₀ one_ne_zero)
  refine hcomb.congr' ?_
  filter_upwards [eventually_nonempty_compl_of_tendsto_card seq.hCard,
    hprop31.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hne hratio_gt
  have : Nonempty {y : X n // y ≠ x n} := hne (x n)
  have hlam := perronRoot_submatrixCompl_pos_and_lt_one (seq.hP n) (seq.hIrr n) (x n) (hIrrSub n)
  have hlam_lt1 : perronEigenvalue (seq.P n) (x n) < 1 := hlam.2
  have hR_ne : expectedReturns (seq.P n) (seq.T n) (x n) ≠ 0 :=
    (zero_lt_one.trans_le (one_le_expectedReturns (seq.hP n) (seq.T n) (x n))).ne'
  have hπ_ne : seq.pi n (x n) ≠ 0 := (seq.pi_pos n (x n)).ne'
  have hmean_ne : (∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t) ≠ 0 := by
    have hR_ge : (1 : ℝ) ≤ expectedReturns (seq.P n) (seq.T n) (x n) :=
      one_le_expectedReturns (seq.hP n) (seq.T n) (x n)
    have hden_ratio_pos : 0 < expectedReturns (seq.P n) (seq.T n) (x n) / seq.pi n (x n) :=
      div_pos (zero_lt_one.trans_le hR_ge) (seq.pi_pos n (x n))
    have h1 := (lt_div_iff₀ hden_ratio_pos).mp hratio_gt
    intro h0
    rw [h0] at h1
    linarith
  have h1ml_ne : 1 - perronEigenvalue (seq.P n) (x n) ≠ 0 := by linarith
  field_simp [hR_ne, hπ_ne, hmean_ne, h1ml_ne]

end FVTLSequence

end FVTLBounds

end Papers.arxiv_2101_10748
