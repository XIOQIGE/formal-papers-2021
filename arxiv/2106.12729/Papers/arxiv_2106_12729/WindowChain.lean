module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "Finite-Sample Analysis of Off-Policy TD-Learning via
   Generalized Bellman Operators", arXiv:2106.12729 (v1), https://arxiv.org/abs/2106.12729.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12729.BellmanOperators
public import Papers.arxiv_2106_12729.MatrixMixing
public import TauCeti.Probability.MarkovChain.Filtered.Basic

/-!
# Window Markov Chain and Operator Properties (Proposition 5)

Construction of the $(n + 1)$-step state-action window Markov chain $\{Y_k\}$ with
$Y_k = (S_k, A_k, \dots, S_{k+n}, A_{k+n})$, its stationary distribution $\kappa_Y$,
its exact $(k + n + 1)$-step transition matrix, its filtered Markov property relative to the
shifted filtration $\mathcal{F}_{k+n}$, and Proposition 5 from
`arXiv:2106.12729v1` (*Finite-Sample Analysis of Off-Policy TD-Learning via Generalized Bellman
Operators*, Appendix A.6).

## Main declarations

* `Papers.arxiv_2106_12729.windowChainMatrix`,
  `Papers.arxiv_2106_12729.isStochasticMatrix_windowChainMatrix`: transition matrix of $\{Y_k\}$
  on `Fin (n + 1) → S × A` and row stochasticity.
* `Papers.arxiv_2106_12729.windowStationary`,
  `Papers.arxiv_2106_12729.isProbDist_windowStationary`,
  `Papers.arxiv_2106_12729.isStationaryMeasure_windowStationary`: stationary distribution
  $\kappa_Y$ under behavior policy $\pi_b$.
* `Papers.arxiv_2106_12729.windowChainMatrix_pow_add_add_one`: exact $(k + n + 1)$-step
  transition formula `(windowChainMatrix P πb n) ^ (k + n + 1)`.
* `Papers.arxiv_2106_12729.windowProcess`, `Papers.arxiv_2106_12729.windowFiltration`,
  `Papers.arxiv_2106_12729.isMarkovChain_windowProcess`,
  `Papers.arxiv_2106_12729.offPolicyTDAlg_succ_window`: filtered Markov property and Algorithm 1
  update equation $Q_{k+1} = Q_k + \alpha (F(Q_k, Y_k) - Q_k)$.
* `Papers.arxiv_2106_12729.saUpdateOp_weightedLp_lipschitz`,
  `Papers.arxiv_2106_12729.saUpdateOp_zero_weightedLp_le`,
  `Papers.arxiv_2106_12729.windowChainMatrix_maxTvDist_le`,
  `Papers.arxiv_2106_12729.windowChainMatrix_geometric_mixing`,
  `Papers.arxiv_2106_12729.windowChainMatrix_maxTvDist_tauMix_le`,
  `Papers.arxiv_2106_12729.sum_windowStationary_smul_saUpdateOp`: Proposition 5 parts (1)-(3).

## Source correspondence

Corresponds to `appendix.tex` (`arXiv:2106.12729v1`, Section A.6):
* `appendix.tex:199-206`: `windowChainMatrix`, `windowProcess`, `windowFiltration`,
  `isMarkovChain_windowProcess`, `offPolicyTDAlg_succ_window`.
* `\label{prop:properties}` (`appendix.tex:208-219`, `272-304`):
  * Part (1)(a): `saUpdateOp_weightedLp_dist_le`, `saUpdateOp_weightedLp_lipschitz`,
    `saUpdateOp_weightedLp_lipschitz_ratioMax`.
  * Part (1)(b): `saUpdateOp_zero_weightedLp_le`, `saUpdateOp_zero_weightedLp_le_ratioMax`.
  * Part (2): `windowStationary`, `windowChainMatrix_pow_add_add_one`,
    `windowChainMatrix_maxTvDist_le`, `windowChainMatrix_geometric_mixing`,
    `windowChainMatrix_maxTvDist_tauMix_le`, `windowChainMatrix_maxTvDist_le_of_tauMix_le`.
  * Part (3): `sum_windowStationary_smul_saUpdateOp`,
    `integral_probVecMeasure_windowStationary_saUpdateOp`.

## Formalization Notes

Two minor typos in `appendix.tex:213, 290` are handled explicitly:
* In `appendix.tex:290` (and `295`), the formula for $\kappa_Y$ writes $\pi(a_i \mid s_i)$
  instead of $\pi_b(a_i \mid s_i)$, although $\{Y_k\}$ is sampled under $\pi_b$; `windowStationary`
  and `windowChainMatrix_pow_add_add_one` use $\pi_b$.
* In `appendix.tex:213`, Proposition 5(1)(a) absorbs `+ ‖Q₁ - Q₂‖_{μ,p}` into
  `(2 / μmin^{1/p}) f(γ cmax) (γ ρmax + 1)`, which implicitly uses `1 ≤ n` (so `1 ≤ f(γ cmax)`);
  `saUpdateOp_weightedLp_lipschitz` includes `(hn : 1 ≤ n)`, while `saUpdateOp_weightedLp_dist_le`
  holds for all `n : ℕ`.
-/

public section

namespace Papers.arxiv_2106_12729

open scoped BigOperators Matrix NNReal ENNReal
open Filter Finset Matrix MeasureTheory ProbabilityTheory

/-! ### 1. Window Markov Chain Matrix and Stationary Distribution -/

section WindowChainDefs

variable {S A : Type*}

/-- Transition matrix of the $(n + 1)$-step state-action window Markov chain
$Y_k = (S_k, A_k, \dots, S_{k+n}, A_{k+n})$ on `Fin (n + 1) → S × A` under behavior policy
$\pi_b$. -/
def windowChainMatrix [DecidableEq S] [DecidableEq A]
    (P : S → A → S → ℝ) (πb : Matrix S A ℝ) (n : ℕ) :
    Matrix (Fin (n + 1) → S × A) (Fin (n + 1) → S × A) ℝ :=
  Matrix.of fun y y' ↦
    if ∀ i : Fin n, y' i.castSucc = y i.succ then
      stateActionMatrix P πb (y (Fin.last n)) (y' (Fin.last n))
    else 0

lemma windowChainMatrix_def [DecidableEq S] [DecidableEq A]
    (P : S → A → S → ℝ) (πb : Matrix S A ℝ) (n : ℕ) :
    windowChainMatrix P πb n = Matrix.of fun y y' ↦
      if ∀ i : Fin n, y' i.castSucc = y i.succ then
        stateActionMatrix P πb (y (Fin.last n)) (y' (Fin.last n))
      else 0 := by rfl

@[simp, grind =]
lemma windowChainMatrix_apply [DecidableEq S] [DecidableEq A]
    (P : S → A → S → ℝ) (πb : Matrix S A ℝ) (n : ℕ) (y y' : Fin (n + 1) → S × A) :
    windowChainMatrix P πb n y y' =
      if ∀ i : Fin n, y' i.castSucc = y i.succ then
        stateActionMatrix P πb (y (Fin.last n)) (y' (Fin.last n))
      else 0 := by rfl

/-- The $(n + 1)$-step window transition matrix `windowChainMatrix P πb n` is row-stochastic. -/
theorem isStochasticMatrix_windowChainMatrix [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (n : ℕ) :
    IsStochasticMatrix (windowChainMatrix P πb n) := by
  have hSA := isStochasticMatrix_stateActionMatrix hP hπb
  rw [isStochasticMatrix_iff]
  refine ⟨fun y y' ↦ ?_, fun y ↦ ?_⟩
  · rw [windowChainMatrix_apply]
    split_ifs
    · exact hSA.nonneg _ _
    · exact le_rfl
  · rw [Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ S × A)).symm _
      (fun p : (S × A) × (Fin n → S × A) ↦
        if p.2 = fun i : Fin n ↦ y i.succ then
          stateActionMatrix P πb (y (Fin.last n)) p.1
        else 0)
      (fun y' ↦ by
        simp only [Fin.snocEquiv_symm_apply, windowChainMatrix_apply]
        have hiff : (∀ i : Fin n, y' i.castSucc = y i.succ) ↔
            (fun i : Fin n ↦ y' i.castSucc) = fun i : Fin n ↦ y i.succ := by
          simp [funext_iff]
        simp_rw [hiff]
        rfl),
      Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun x _ ↦ by simp).trans (hSA.row_sum (y (Fin.last n)))

/-- Stationary distribution $\kappa_Y$ of the $(n + 1)$-step window Markov chain $\{Y_k\}$ under
behavior policy $\pi_b$:
$\kappa_Y(s_0, a_0, \dots, s_n, a_n) = \kappa_S(s_0)
\bigl(\prod_{i=0}^{n-1} \pi_b(a_i \mid s_i) P_{a_i}(s_i, s_{i+1})\bigr) \pi_b(a_n \mid s_n)$. -/
noncomputable def windowStationary [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (πb : Matrix S A ℝ) (n : ℕ) : (Fin (n + 1) → S × A) → ℝ :=
  fun y ↦ behaviorStateStationary P πb (y 0).1 *
    (∏ i : Fin n, πb (y i.castSucc).1 (y i.castSucc).2 *
      P (y i.castSucc).1 (y i.castSucc).2 (y i.succ).1) *
    πb (y (Fin.last n)).1 (y (Fin.last n)).2

lemma windowStationary_def [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (πb : Matrix S A ℝ) (n : ℕ) :
    windowStationary P πb n = fun y ↦ behaviorStateStationary P πb (y 0).1 *
      (∏ i : Fin n, πb (y i.castSucc).1 (y i.castSucc).2 *
        P (y i.castSucc).1 (y i.castSucc).2 (y i.succ).1) *
      πb (y (Fin.last n)).1 (y (Fin.last n)).2 := by rfl

@[simp, grind =]
lemma windowStationary_apply [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (πb : Matrix S A ℝ) (n : ℕ) (y : Fin (n + 1) → S × A) :
    windowStationary P πb n y = behaviorStateStationary P πb (y 0).1 *
      (∏ i : Fin n, πb (y i.castSucc).1 (y i.castSucc).2 *
        P (y i.castSucc).1 (y i.castSucc).2 (y i.succ).1) *
      πb (y (Fin.last n)).1 (y (Fin.last n)).2 := by rfl

private lemma tailProb_eq_pi_mul_prod_stateActionMatrix (P : S → A → S → ℝ) (πb : Matrix S A ℝ)
    (n : ℕ) (y : Fin (n + 1) → S × A) :
    (∏ i : Fin n, πb (y i.castSucc).1 (y i.castSucc).2 *
        P (y i.castSucc).1 (y i.castSucc).2 (y i.succ).1) *
      πb (y (Fin.last n)).1 (y (Fin.last n)).2 =
      πb (y 0).1 (y 0).2 *
        ∏ i : Fin n, stateActionMatrix P πb (y i.castSucc) (y i.succ) := by
  have hpi :
      (∏ i : Fin n, πb (y i.castSucc).1 (y i.castSucc).2) *
        πb (y (Fin.last n)).1 (y (Fin.last n)).2 =
        πb (y 0).1 (y 0).2 * ∏ i : Fin n, πb (y i.succ).1 (y i.succ).2 := by
    rw [← Fin.prod_univ_castSucc (fun k : Fin (n + 1) ↦ πb (y k).1 (y k).2),
      Fin.prod_univ_succ (fun k : Fin (n + 1) ↦ πb (y k).1 (y k).2)]
  calc (∏ i : Fin n, πb (y i.castSucc).1 (y i.castSucc).2 *
          P (y i.castSucc).1 (y i.castSucc).2 (y i.succ).1) *
        πb (y (Fin.last n)).1 (y (Fin.last n)).2
      = ((∏ i : Fin n, πb (y i.castSucc).1 (y i.castSucc).2) *
          πb (y (Fin.last n)).1 (y (Fin.last n)).2) *
          (∏ i : Fin n, P (y i.castSucc).1 (y i.castSucc).2 (y i.succ).1) := by
          rw [Finset.prod_mul_distrib]; ring
    _ = πb (y 0).1 (y 0).2 *
          ((∏ i : Fin n, P (y i.castSucc).1 (y i.castSucc).2 (y i.succ).1) *
            (∏ i : Fin n, πb (y i.succ).1 (y i.succ).2)) := by rw [hpi]; ring
    _ = πb (y 0).1 (y 0).2 *
          ∏ i : Fin n, stateActionMatrix P πb (y i.castSucc) (y i.succ) := by
          rw [← Finset.prod_mul_distrib]
          exact congrArg (πb (y 0).1 (y 0).2 * ·)
            (Finset.prod_congr rfl fun i _ ↦ (stateActionMatrix_apply _ _ _ _).symm)

lemma windowStationary_eq_stateActionStationary_mul_prod [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (πb : Matrix S A ℝ) (n : ℕ) (y : Fin (n + 1) → S × A) :
    windowStationary P πb n y =
      stateActionStationary P πb (y 0) *
        ∏ i : Fin n, stateActionMatrix P πb (y i.castSucc) (y i.succ) := by
  rw [windowStationary_apply, mul_assoc, tailProb_eq_pi_mul_prod_stateActionMatrix, ← mul_assoc,
    stateActionStationary_apply]

private lemma sum_prefix_prod_stateActionMatrix [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) :
    ∀ {m n : ℕ} (_ : m ≤ n) (H : (Fin (m + 1) → S × A) → ℝ) (w : (Fin (m + 1) → S × A) → ℝ),
      (∑ y : Fin (n + 1) → S × A,
        w (fun t : Fin (m + 1) ↦ y ⟨t.1, by omega⟩) *
          (∏ k : Fin n, stateActionMatrix P πb (y k.castSucc) (y k.succ)) *
          H (fun t : Fin (m + 1) ↦ y ⟨t.1, by omega⟩)) =
        ∑ p : Fin (m + 1) → S × A,
          w p * (∏ k : Fin m, stateActionMatrix P πb (p k.castSucc) (p k.succ)) * H p
  | m, 0, hmn, H, w => by obtain rfl : m = 0 := Nat.le_zero.mp hmn; rfl
  | m, n + 1, hmn, H, w => by
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
        have hSA := isStochasticMatrix_stateActionMatrix hP hπb
        rw [Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ S × A)).symm _
          (fun xz : (S × A) × (Fin (n + 1) → S × A) ↦
            (w (fun t : Fin (m + 1) ↦ xz.2 ⟨t.1, by omega⟩) *
              (∏ k : Fin n, stateActionMatrix P πb (xz.2 k.castSucc) (xz.2 k.succ)) *
              H (fun t : Fin (m + 1) ↦ xz.2 ⟨t.1, by omega⟩)) *
              stateActionMatrix P πb (xz.2 (Fin.last n)) xz.1)
          (fun y ↦ by
            simp only [Fin.snocEquiv_symm_apply, Fin.prod_univ_castSucc]
            have hlast : y (Fin.last n).castSucc = Fin.init y (Fin.last n) := rfl
            have hlast2 : y (Fin.last n).succ = y (Fin.last (n + 1)) := rfl
            have hpre : (fun t : Fin (m + 1) ↦ Fin.init y ⟨t.1, by omega⟩) =
                (fun t : Fin (m + 1) ↦ y ⟨t.1, by omega⟩) := rfl
            rw [hpre, hlast, hlast2]
            have hprod : ∏ k : Fin n, stateActionMatrix P πb (y k.castSucc.castSucc)
                  (y k.castSucc.succ) =
                ∏ k : Fin n, stateActionMatrix P πb (Fin.init y k.castSucc)
                  (Fin.init y k.succ) := rfl
            rw [hprod]; ring),
          Fintype.sum_prod_type, Finset.sum_comm]
        have hsum :
            (∑ x : Fin (n + 1) → S × A, ∑ z : S × A,
              (w (fun t : Fin (m + 1) ↦ x ⟨t.1, by omega⟩) *
                (∏ k : Fin n, stateActionMatrix P πb (x k.castSucc) (x k.succ)) *
                H (fun t : Fin (m + 1) ↦ x ⟨t.1, by omega⟩)) *
                stateActionMatrix P πb (x (Fin.last n)) z) =
              ∑ x : Fin (n + 1) → S × A,
                w (fun t : Fin (m + 1) ↦ x ⟨t.1, by omega⟩) *
                  (∏ k : Fin n, stateActionMatrix P πb (x k.castSucc) (x k.succ)) *
                  H (fun t : Fin (m + 1) ↦ x ⟨t.1, by omega⟩) :=
          Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, hSA.row_sum, mul_one]
        rw [hsum]
        exact sum_prefix_prod_stateActionMatrix hP hπb hmn' H w

private lemma sum_prod_stateActionMatrix_head [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb)
    (n : ℕ) (w H : (S × A) → ℝ) :
    (∑ y : Fin (n + 1) → S × A,
      w (y 0) * (∏ k : Fin n, stateActionMatrix P πb (y k.castSucc) (y k.succ)) * H (y 0)) =
      ∑ sa : S × A, w sa * H sa := by
  have hs := sum_prefix_prod_stateActionMatrix hP hπb (Nat.zero_le n)
    (fun p : Fin 1 → S × A ↦ H (p 0)) (fun p : Fin 1 → S × A ↦ w (p 0))
  simp only [Fin.prod_univ_zero, mul_one] at hs
  exact (show (∑ y : Fin (n + 1) → S × A,
      w (y 0) * (∏ k : Fin n, stateActionMatrix P πb (y k.castSucc) (y k.succ)) * H (y 0)) =
      ∑ y : Fin (n + 1) → S × A,
        w (y ⟨(0 : Fin 1).1, by omega⟩) *
          (∏ k : Fin n, stateActionMatrix P πb (y k.castSucc) (y k.succ)) *
          H (y ⟨(0 : Fin 1).1, by omega⟩) from rfl).trans
    (hs.trans (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (S × A))
      (fun p : Fin 1 → S × A ↦ w (p 0) * H (p 0)) (fun sa ↦ w sa * H sa) (fun _ ↦ rfl)))

/-- Under `IsBehaviorErgodic`, `windowStationary P πb n` is a probability distribution on
`Fin (n + 1) → S × A`. -/
theorem isProbDist_windowStationary [Fintype S] [DecidableEq S] [Fintype A] [Nonempty S]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb) (n : ℕ) :
    IsProbDist (windowStationary P πb n) := by
  have hS := isProbDist_behaviorStateStationary hP hπb hErg
  rw [isProbDist_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · rw [windowStationary_apply]
    exact mul_nonneg (mul_nonneg (hS.nonneg _) (Finset.prod_nonneg fun i _ ↦
      mul_nonneg (hπb.nonneg _ _) (hP.nonneg _ _ _))) (hπb.nonneg _ _)
  · simp_rw [windowStationary_eq_stateActionStationary_mul_prod]
    have h1 := sum_prod_stateActionMatrix_head hP hπb n (stateActionStationary P πb) (fun _ ↦ 1)
    simp only [mul_one] at h1
    rw [h1]
    exact (isProbDist_stateActionStationary hP hπb hErg).sum_eq_one

/-- `windowStationary P πb n` is a stationary distribution of `windowChainMatrix P πb n`. -/
theorem isStationaryMeasure_windowStationary [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] [Nonempty S] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    (n : ℕ) :
    IsStationaryMeasure (windowChainMatrix P πb n) (windowStationary P πb n) := by
  have hstat := isStationaryMeasure_stateActionStationary hP hπb hErg
  rw [isStationaryMeasure_iff] at hstat ⊢
  ext y'
  rw [Matrix.vecMul, dotProduct]
  rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ S × A)).symm _
    (fun xp : (S × A) × (Fin n → S × A) ↦
      if xp.2 = fun i : Fin n ↦ y' i.castSucc then
        windowStationary P πb n (Fin.cons xp.1 xp.2) *
          stateActionMatrix P πb ((Fin.cons xp.1 xp.2 : Fin (n + 1) → S × A) (Fin.last n))
            (y' (Fin.last n))
      else 0)
    (fun y ↦ by
      simp only [Fin.consEquiv_symm_apply, windowChainMatrix_apply]
      have hiff : (∀ i : Fin n, y' i.castSucc = y i.succ) ↔
          (fun i : Fin n ↦ y i.succ) = fun i : Fin n ↦ y' i.castSucc := by
        simp [funext_iff, eq_comm]
      have hy : (Fin.cons (y 0) (Fin.tail y) : Fin (n + 1) → S × A) = y := Fin.cons_self_tail y
      by_cases h1 : ∀ i : Fin n, y' i.castSucc = y i.succ
      · have h2 : Fin.tail y = fun i : Fin n ↦ y' i.castSucc := hiff.mp h1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h, hy]
      · have h2 : Fin.tail y ≠ fun i : Fin n ↦ y' i.castSucc := fun h ↦ h1 (hiff.mpr h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero]),
    Fintype.sum_prod_type]
  have hcollapse :
      (∑ x : S × A, ∑ p : Fin n → S × A,
        if p = fun i : Fin n ↦ y' i.castSucc then
          windowStationary P πb n (Fin.cons x p) *
            stateActionMatrix P πb ((Fin.cons x p : Fin (n + 1) → S × A) (Fin.last n))
              (y' (Fin.last n))
        else 0) =
        ∑ x : S × A,
          windowStationary P πb n (Fin.cons x (fun i : Fin n ↦ y' i.castSucc)) *
            stateActionMatrix P πb
              ((Fin.cons x (fun i : Fin n ↦ y' i.castSucc) : Fin (n + 1) → S × A) (Fin.last n))
              (y' (Fin.last n)) :=
    Finset.sum_congr rfl fun x _ ↦ by simp
  rw [hcollapse]
  have hterm (x : S × A) :
      windowStationary P πb n (Fin.cons x (fun i : Fin n ↦ y' i.castSucc)) *
          stateActionMatrix P πb
            ((Fin.cons x (fun i : Fin n ↦ y' i.castSucc) : Fin (n + 1) → S × A) (Fin.last n))
            (y' (Fin.last n)) =
        (stateActionStationary P πb x * stateActionMatrix P πb x (y' 0)) *
          ∏ i : Fin n, stateActionMatrix P πb (y' i.castSucc) (y' i.succ) := by
    let y : Fin (n + 1) → S × A := Fin.cons x (fun i : Fin n ↦ y' i.castSucc)
    let z : Fin (n + 2) → S × A := Fin.cons x y'
    have hy_cast (k : Fin n) : y k.castSucc = z k.castSucc.castSucc := by
      rcases k with ⟨k, hk⟩; cases k <;> rfl
    have hy_last : y (Fin.last n) = z (Fin.last n).castSucc := by
      cases n <;> rfl
    have hprod :
        (∏ k : Fin n, stateActionMatrix P πb (y k.castSucc) (y k.succ)) *
            stateActionMatrix P πb (y (Fin.last n)) (y' (Fin.last n)) =
          stateActionMatrix P πb x (y' 0) *
            ∏ i : Fin n, stateActionMatrix P πb (y' i.castSucc) (y' i.succ) := calc
      _ = (∏ k : Fin n, stateActionMatrix P πb (z k.castSucc.castSucc) (z k.castSucc.succ)) *
            stateActionMatrix P πb (z (Fin.last n).castSucc) (z (Fin.last n).succ) := by
            congr 1
            · exact Finset.prod_congr rfl fun k _ ↦ by rw [hy_cast k]; rfl
            · rw [hy_last]; rfl
      _ = ∏ k : Fin (n + 1), stateActionMatrix P πb (z k.castSucc) (z k.succ) :=
          (Fin.prod_univ_castSucc
            (fun k : Fin (n + 1) ↦ stateActionMatrix P πb (z k.castSucc) (z k.succ))).symm
      _ = stateActionMatrix P πb (z 0) (z 1) *
            ∏ i : Fin n, stateActionMatrix P πb (z i.succ.castSucc) (z i.succ.succ) :=
          Fin.prod_univ_succ
            (fun k : Fin (n + 1) ↦ stateActionMatrix P πb (z k.castSucc) (z k.succ))
      _ = stateActionMatrix P πb x (y' 0) *
            ∏ i : Fin n, stateActionMatrix P πb (y' i.castSucc) (y' i.succ) := rfl
    rw [windowStationary_eq_stateActionStationary_mul_prod]
    rw [Fin.cons_zero, mul_assoc, hprod, mul_assoc]
  simp_rw [hterm, ← Finset.sum_mul]
  have hrow := congrFun hstat (y' 0)
  simp only [Matrix.vecMul, dotProduct] at hrow
  rw [hrow, windowStationary_eq_stateActionStationary_mul_prod]

end WindowChainDefs

/-! ### 2. Exact $(k + n + 1)$-Step Transition Formula -/

section WindowChainPowers

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

private lemma windowChainMatrix_pow_le (P : S → A → S → ℝ) (πb : Matrix S A ℝ) (n : ℕ) :
    ∀ (m : ℕ) (_ : m ≤ n) (y y' : Fin (n + 1) → S × A),
      ((windowChainMatrix P πb n) ^ m) y y' =
        if ∀ i : Fin (n + 1 - m), y' ⟨i.1, by omega⟩ = y ⟨i.1 + m, by omega⟩ then
          ∏ j : Fin m, stateActionMatrix P πb
            (y' ⟨n - m + j.1, by omega⟩) (y' ⟨n - m + j.1 + 1, by omega⟩)
        else 0
  | 0, _, y, y' => by
      rw [pow_zero, Matrix.one_apply]
      by_cases h1 : y = y' <;>
        by_cases h2 : ∀ i : Fin (n + 1 - 0), y' ⟨i.1, by omega⟩ = y ⟨i.1 + 0, by omega⟩
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        simp
      · exfalso; apply h2; intro i; subst h1; rfl
      · exfalso; apply h1; funext i; exact (h2 i).symm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2]
  | m + 1, hm, y, y' => by
      have ih := windowChainMatrix_pow_le P πb n m (Nat.le_of_succ_le hm)
      rw [pow_succ, Matrix.mul_apply,
        Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ S × A)).symm _
          (fun xp : (S × A) × (Fin n → S × A) ↦
            ((windowChainMatrix P πb n) ^ m) y (Fin.cons xp.1 xp.2) *
              windowChainMatrix P πb n (Fin.cons xp.1 xp.2) y')
          (fun z ↦ by simp only [Fin.consEquiv_symm_apply, Fin.cons_self_tail]),
        Fintype.sum_prod_type, Finset.sum_comm]
      let p₀ : Fin n → S × A := fun i ↦ y' i.castSucc
      have hp_col (x : S × A) :
          (∑ p : Fin n → S × A, ((windowChainMatrix P πb n) ^ m) y (Fin.cons x p) *
              windowChainMatrix P πb n (Fin.cons x p) y') =
            ((windowChainMatrix P πb n) ^ m) y (Fin.cons x p₀) *
              stateActionMatrix P πb
                ((Fin.cons x p₀ : Fin (n + 1) → S × A) (Fin.last n)) (y' (Fin.last n)) := by
        rw [Finset.sum_eq_single p₀]
        · rw [windowChainMatrix_apply]
          have hcond : ∀ i : Fin n, y' i.castSucc =
              (Fin.cons x p₀ : Fin (n + 1) → S × A) i.succ := fun _ ↦ rfl
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
        · intro p _ hp
          rw [windowChainMatrix_apply, ite_eq_right_iff.mpr fun h ↦
            absurd (funext fun i ↦ (h i).symm) hp, mul_zero]
        · intro h; exact absurd (Finset.mem_univ p₀) h
      rw [Finset.sum_comm]
      simp_rw [hp_col, ih]
      have hx_col :
          (∑ x : S × A,
            (if ∀ i : Fin (n + 1 - m),
                (Fin.cons x p₀ : Fin (n + 1) → S × A) ⟨i.1, by omega⟩ = y ⟨i.1 + m, by omega⟩ then
              ∏ j : Fin m, stateActionMatrix P πb
                ((Fin.cons x p₀ : Fin (n + 1) → S × A) ⟨n - m + j.1, by omega⟩)
                ((Fin.cons x p₀ : Fin (n + 1) → S × A) ⟨n - m + j.1 + 1, by omega⟩)
            else 0) *
              stateActionMatrix P πb
                ((Fin.cons x p₀ : Fin (n + 1) → S × A) (Fin.last n)) (y' (Fin.last n))) =
            if ∀ i : Fin (n + 1 - (m + 1)), y' ⟨i.1, by omega⟩ = y ⟨i.1 + (m + 1), by omega⟩ then
              ∏ j : Fin (m + 1), stateActionMatrix P πb
                (y' ⟨n - (m + 1) + j.1, by omega⟩) (y' ⟨n - (m + 1) + j.1 + 1, by omega⟩)
            else 0 := by
        rw [Finset.sum_eq_single (y ⟨m, by omega⟩)]
        · have hiff :
              (∀ i : Fin (n + 1 - m),
                (Fin.cons (y ⟨m, by omega⟩) p₀ : Fin (n + 1) → S × A) ⟨i.1, by omega⟩ =
                  y ⟨i.1 + m, by omega⟩) ↔
                (∀ i : Fin (n + 1 - (m + 1)),
                  y' ⟨i.1, by omega⟩ = y ⟨i.1 + (m + 1), by omega⟩) := by
            refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
            · have h1 := h ⟨i.1 + 1, by omega⟩
              have hsucc :
                  (Fin.cons (y ⟨m, by omega⟩) p₀ : Fin (n + 1) → S × A) ⟨i.1 + 1, by omega⟩ =
                  y' ⟨i.1, by omega⟩ := rfl
              simpa [hsucc, Nat.add_assoc, Nat.add_comm 1 m] using h1
            · rcases eq_or_ne i.1 0 with hi0 | hi_pos
              · have hi' : (⟨i.1, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext hi0
                have hyl : (⟨i.1 + m, by omega⟩ : Fin (n + 1)) = ⟨m, by omega⟩ :=
                  Fin.ext (by simp [hi0])
                rw [hi', hyl]; rfl
              · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos
                have h1 := h ⟨k, by omega⟩
                have hcast : (Fin.cons (y ⟨m, by omega⟩) p₀ : Fin (n + 1) → S × A)
                    ⟨i.1, by omega⟩ = y' ⟨k, by omega⟩ := by
                  have hidx : (⟨i.1, by omega⟩ : Fin (n + 1)) = (⟨k + 1, by omega⟩ : Fin (n + 1)) :=
                    Fin.ext hk
                  rw [hidx]; rfl
                rw [hcast, h1]
                congr 1; ext; dsimp; omega
          by_cases hcond : ∀ i : Fin (n + 1 - (m + 1)),
              y' ⟨i.1, by omega⟩ = y ⟨i.1 + (m + 1), by omega⟩
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hcond) h,
              ite_eq_left_iff.mpr fun h ↦ absurd hcond h, Fin.prod_univ_castSucc]
            congr 1
            · refine Finset.prod_congr rfl fun j _ ↦ ?_
              have hL : (Fin.cons (y ⟨m, by omega⟩) p₀ : Fin (n + 1) → S × A)
                  ⟨n - m + j.1, by omega⟩ = y' ⟨n - (m + 1) + j.1, by omega⟩ := by
                have hpos : n - m + j.1 = (n - (m + 1) + j.1) + 1 := by omega
                have hidx : (⟨n - m + j.1, by omega⟩ : Fin (n + 1)) =
                    ⟨(n - (m + 1) + j.1) + 1, by omega⟩ := Fin.ext hpos
                rw [hidx]; rfl
              have hR : (Fin.cons (y ⟨m, by omega⟩) p₀ : Fin (n + 1) → S × A)
                  ⟨n - m + j.1 + 1, by omega⟩ = y' ⟨n - (m + 1) + j.1 + 1, by omega⟩ := by
                have hpos : n - m + j.1 + 1 = (n - (m + 1) + j.1 + 1) + 1 := by omega
                have hidx : (⟨n - m + j.1 + 1, by omega⟩ : Fin (n + 1)) =
                    ⟨(n - (m + 1) + j.1 + 1) + 1, by omega⟩ := Fin.ext hpos
                rw [hidx]; rfl
              rw [hL, hR]; rfl
            · have hL : (Fin.cons (y ⟨m, by omega⟩) p₀ : Fin (n + 1) → S × A) (Fin.last n) =
                  y' ⟨n - (m + 1) + m, by omega⟩ := by
                have hpos : n = (n - (m + 1) + m) + 1 := by omega
                have hidx : Fin.last n = ⟨(n - (m + 1) + m) + 1, by omega⟩ := Fin.ext hpos
                rw [hidx]; rfl
              have hR : y' (Fin.last n) = y' ⟨n - (m + 1) + m + 1, by omega⟩ := by
                congr 1; ext; dsimp; omega
              rw [hL, hR]; rfl
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hcond,
              ite_eq_right_iff.mpr fun h ↦ absurd h hcond, zero_mul]
        · intro x _ hx
          have hnot : ¬ ∀ i : Fin (n + 1 - m),
              (Fin.cons x p₀ : Fin (n + 1) → S × A) ⟨i.1, by omega⟩ = y ⟨i.1 + m, by omega⟩ := by
            intro h
            have h0 := h ⟨0, by omega⟩
            simp only [zero_add] at h0
            exact hx h0
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]
        · intro h; exact absurd (Finset.mem_univ (y ⟨m, by omega⟩)) h
      exact hx_col

private lemma windowChainMatrix_pow_succ_self (P : S → A → S → ℝ) (πb : Matrix S A ℝ) (n : ℕ)
    (y y' : Fin (n + 1) → S × A) :
    ((windowChainMatrix P πb n) ^ (n + 1)) y y' =
      stateActionMatrix P πb (y (Fin.last n)) (y' 0) *
        ∏ i : Fin n, stateActionMatrix P πb (y' i.castSucc) (y' i.succ) := by
  rw [pow_succ, Matrix.mul_apply,
    Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ S × A)).symm _
      (fun xp : (S × A) × (Fin n → S × A) ↦
        ((windowChainMatrix P πb n) ^ n) y (Fin.cons xp.1 xp.2) *
          windowChainMatrix P πb n (Fin.cons xp.1 xp.2) y')
      (fun z ↦ by simp only [Fin.consEquiv_symm_apply, Fin.cons_self_tail]),
    Fintype.sum_prod_type]
  let p₀ : Fin n → S × A := fun i ↦ y' i.castSucc
  have hp_col (x : S × A) :
      (∑ p : Fin n → S × A, ((windowChainMatrix P πb n) ^ n) y (Fin.cons x p) *
          windowChainMatrix P πb n (Fin.cons x p) y') =
        ((windowChainMatrix P πb n) ^ n) y (Fin.cons x p₀) *
          stateActionMatrix P πb
            ((Fin.cons x p₀ : Fin (n + 1) → S × A) (Fin.last n)) (y' (Fin.last n)) := by
    rw [Finset.sum_eq_single p₀]
    · rw [windowChainMatrix_apply]
      have hcond : ∀ i : Fin n, y' i.castSucc =
          (Fin.cons x p₀ : Fin (n + 1) → S × A) i.succ := fun _ ↦ rfl
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    · intro p _ hp
      rw [windowChainMatrix_apply, ite_eq_right_iff.mpr fun h ↦
        absurd (funext fun i ↦ (h i).symm) hp, mul_zero]
    · intro h; exact absurd (Finset.mem_univ p₀) h
  simp_rw [hp_col, windowChainMatrix_pow_le P πb n n le_rfl]
  rw [Finset.sum_eq_single (y (Fin.last n))]
  · have hcond : ∀ i : Fin (n + 1 - n),
        (Fin.cons (y (Fin.last n)) p₀ : Fin (n + 1) → S × A) ⟨i.1, by omega⟩ =
          y ⟨i.1 + n, by omega⟩ := fun i ↦ by
      have hi : i.1 = 0 := by omega
      have h0 : (⟨i.1, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext hi
      have hl : (⟨i.1 + n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp [hi])
      rw [h0, hl]; rfl
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    cases n with
    | zero => simp [p₀]
    | succ m =>
      let z₀ : Fin (m + 2) → S × A := Fin.cons (y (Fin.last (m + 1))) p₀
      change (∏ j : Fin (m + 1), stateActionMatrix P πb
          (z₀ ⟨m + 1 - (m + 1) + j.1, by omega⟩) (z₀ ⟨m + 1 - (m + 1) + j.1 + 1, by omega⟩)) *
          stateActionMatrix P πb (z₀ (Fin.last (m + 1))) (y' (Fin.last (m + 1))) = _
      rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
      have hfirst : stateActionMatrix P πb
          (z₀ ⟨m + 1 - (m + 1) + (0 : Fin (m + 1)).1, by omega⟩)
          (z₀ ⟨m + 1 - (m + 1) + (0 : Fin (m + 1)).1 + 1, by omega⟩) =
          stateActionMatrix P πb (y (Fin.last (m + 1))) (y' 0) := by
        have hL : z₀ ⟨m + 1 - (m + 1) + (0 : Fin (m + 1)).1, by omega⟩ = y (Fin.last (m + 1)) := by
          have h0 : (⟨m + 1 - (m + 1) + (0 : Fin (m + 1)).1, by omega⟩ : Fin (m + 2)) = 0 :=
            Fin.ext (by simp)
          rw [h0]; rfl
        have hR : z₀ ⟨m + 1 - (m + 1) + (0 : Fin (m + 1)).1 + 1, by omega⟩ = y' 0 := by
          have h1 : (⟨m + 1 - (m + 1) + (0 : Fin (m + 1)).1 + 1, by omega⟩ : Fin (m + 2)) = 1 :=
            Fin.ext (by simp)
          rw [h1]; rfl
        rw [hL, hR]
      have hmid :
          (∏ i : Fin m, stateActionMatrix P πb
            (z₀ ⟨m + 1 - (m + 1) + i.succ.1, by omega⟩)
            (z₀ ⟨m + 1 - (m + 1) + i.succ.1 + 1, by omega⟩)) =
            ∏ i : Fin m, stateActionMatrix P πb (y' i.castSucc.castSucc) (y' i.castSucc.succ) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hL : z₀ ⟨m + 1 - (m + 1) + i.succ.1, by omega⟩ = y' i.castSucc.castSucc := by
          have hpos : m + 1 - (m + 1) + i.succ.1 = i.1 + 1 := by
            simp only [Fin.val_succ]; omega
          have hidx : (⟨m + 1 - (m + 1) + i.succ.1, by omega⟩ : Fin (m + 2)) =
              ⟨i.1 + 1, by omega⟩ := Fin.ext hpos
          rw [hidx]; rfl
        have hR : z₀ ⟨m + 1 - (m + 1) + i.succ.1 + 1, by omega⟩ = y' i.castSucc.succ := by
          have hpos : m + 1 - (m + 1) + i.succ.1 + 1 = (i.1 + 1) + 1 := by
            simp only [Fin.val_succ]; omega
          have hidx : (⟨m + 1 - (m + 1) + i.succ.1 + 1, by omega⟩ : Fin (m + 2)) =
              ⟨(i.1 + 1) + 1, by omega⟩ := Fin.ext hpos
          rw [hidx]; rfl
        rw [hL, hR]
      have hlast : stateActionMatrix P πb (z₀ (Fin.last (m + 1))) (y' (Fin.last (m + 1))) =
          stateActionMatrix P πb (y' (Fin.last m).castSucc) (y' (Fin.last m).succ) := rfl
      rw [hfirst, hmid, hlast, mul_assoc]
  · intro x _ hx
    have hnot : ¬ ∀ i : Fin (n + 1 - n),
        (Fin.cons x p₀ : Fin (n + 1) → S × A) ⟨i.1, by omega⟩ = y ⟨i.1 + n, by omega⟩ := by
      intro h
      have h0 := h ⟨0, by omega⟩
      simp only [zero_add] at h0
      exact hx (h0.trans (congrArg y (Fin.ext (by simp))))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]
  · intro h; exact absurd (Finset.mem_univ (y (Fin.last n))) h

private lemma windowChainMatrix_pow_add_add_one_aux (P : S → A → S → ℝ) (πb : Matrix S A ℝ)
    (n : ℕ) :
    ∀ (k : ℕ) (y y' : Fin (n + 1) → S × A),
      ((windowChainMatrix P πb n) ^ (k + n + 1)) y y' =
        ((stateActionMatrix P πb) ^ (k + 1)) (y (Fin.last n)) (y' 0) *
          ∏ i : Fin n, stateActionMatrix P πb (y' i.castSucc) (y' i.succ)
  | 0, y, y' => by
      simp only [zero_add, pow_one]
      exact windowChainMatrix_pow_succ_self P πb n y y'
  | k + 1, y, y' => by
      have ih := windowChainMatrix_pow_add_add_one_aux P πb n k
      rw [show (k + 1) + n + 1 = (k + n + 1) + 1 by omega, pow_succ', Matrix.mul_apply]
      rw [Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ S × A)).symm _
        (fun xz : (S × A) × (Fin n → S × A) ↦
          if xz.2 = fun i : Fin n ↦ y i.succ then
            stateActionMatrix P πb (y (Fin.last n)) xz.1 *
              (((stateActionMatrix P πb) ^ (k + 1)) xz.1 (y' 0) *
                ∏ i : Fin n, stateActionMatrix P πb (y' i.castSucc) (y' i.succ))
          else 0)
        (fun z ↦ by
          simp only [Fin.snocEquiv_symm_apply, windowChainMatrix_apply]
          have hiff : (∀ i : Fin n, z i.castSucc = y i.succ) ↔
              (fun i : Fin n ↦ z i.castSucc) = fun i : Fin n ↦ y i.succ := by
            simp [funext_iff]
          by_cases h1 : ∀ i : Fin n, z i.castSucc = y i.succ
          · have h2 : Fin.init z = fun i : Fin n ↦ y i.succ := hiff.mp h1
            rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
              ite_eq_left_iff.mpr fun h ↦ absurd h2 h, ih z y']
          · have h2 : Fin.init z ≠ fun i : Fin n ↦ y i.succ := fun h ↦ h1 (hiff.mpr h)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_right_iff.mpr fun h ↦ absurd h h2, zero_mul]),
        Fintype.sum_prod_type]
      have hcollapse :
          (∑ x : S × A, ∑ p : Fin n → S × A,
            if p = fun i : Fin n ↦ y i.succ then
              stateActionMatrix P πb (y (Fin.last n)) x *
                (((stateActionMatrix P πb) ^ (k + 1)) x (y' 0) *
                  ∏ i : Fin n, stateActionMatrix P πb (y' i.castSucc) (y' i.succ))
            else 0) =
            (∑ x : S × A, stateActionMatrix P πb (y (Fin.last n)) x *
                ((stateActionMatrix P πb) ^ (k + 1)) x (y' 0)) *
              ∏ i : Fin n, stateActionMatrix P πb (y' i.castSucc) (y' i.succ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ by simp [mul_assoc]
      rw [hcollapse, ← Matrix.mul_apply, ← pow_succ']

private lemma stateActionMatrix_pow_succ_apply (P : S → A → S → ℝ) (πb : Matrix S A ℝ) :
    ∀ (k : ℕ) (sa sa' : S × A),
      ((stateActionMatrix P πb) ^ (k + 1)) sa sa' =
        (∑ s : S, P sa.1 sa.2 s * ((mdpPolicyTransitionMatrix P πb) ^ k) s sa'.1) *
          πb sa'.1 sa'.2
  | 0, sa, sa' => by
      simp only [zero_add, pow_one, pow_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, stateActionMatrix_apply]
  | k + 1, sa, sa' => by
      have ih := stateActionMatrix_pow_succ_apply P πb k
      rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [ih, stateActionMatrix_apply, ← mul_assoc]
      calc ∑ s'' : S, ∑ a'' : A,
            (∑ s : S, P sa.1 sa.2 s * ((mdpPolicyTransitionMatrix P πb) ^ k) s s'') *
              πb s'' a'' * P s'' a'' sa'.1 * πb sa'.1 sa'.2
          = (∑ s'' : S,
              (∑ s : S, P sa.1 sa.2 s * ((mdpPolicyTransitionMatrix P πb) ^ k) s s'') *
                mdpPolicyTransitionMatrix P πb s'' sa'.1) * πb sa'.1 sa'.2 := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun s'' _ ↦ ?_
              rw [mdpPolicyTransitionMatrix_apply, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun a'' _ ↦ by ring
        _ = (∑ s : S, P sa.1 sa.2 s *
              ∑ s'' : S, ((mdpPolicyTransitionMatrix P πb) ^ k) s s'' *
                mdpPolicyTransitionMatrix P πb s'' sa'.1) * πb sa'.1 sa'.2 := by
              congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun s _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ s : S, P sa.1 sa.2 s * ((mdpPolicyTransitionMatrix P πb) ^ (k + 1)) s sa'.1) *
              πb sa'.1 sa'.2 := by
              simp_rw [← Matrix.mul_apply, ← pow_succ]

/-- Exact $(k + n + 1)$-step transition probability of the window Markov chain (`appendix.tex:295`):
$P^{k + n + 1}(y, y') =
\bigl(\sum_s P_{a_n}(s_n, s) P_{\pi_b}^k(s, s'_0)\bigr)
\bigl(\prod_{i=0}^{n-1} \pi_b(a'_i \mid s'_i) P_{a'_i}(s'_i, s'_{i+1})\bigr)
\pi_b(a'_n \mid s'_n)$. -/
theorem windowChainMatrix_pow_add_add_one (P : S → A → S → ℝ) (πb : Matrix S A ℝ)
    (k n : ℕ) (y y' : Fin (n + 1) → S × A) :
    ((windowChainMatrix P πb n) ^ (k + n + 1)) y y' =
      (∑ s : S, P (y (Fin.last n)).1 (y (Fin.last n)).2 s *
        ((mdpPolicyTransitionMatrix P πb) ^ k) s (y' 0).1) *
        ((∏ i : Fin n, πb (y' i.castSucc).1 (y' i.castSucc).2 *
          P (y' i.castSucc).1 (y' i.castSucc).2 (y' i.succ).1) *
          πb (y' (Fin.last n)).1 (y' (Fin.last n)).2) := by
  rw [windowChainMatrix_pow_add_add_one_aux, stateActionMatrix_pow_succ_apply,
    tailProb_eq_pi_mul_prod_stateActionMatrix, mul_assoc]

end WindowChainPowers

/-! ### 3. Filtered Markov Chain Link and Algorithm 1 Update -/

section WindowProcessSection

variable {Ω S A : Type*} {mΩ : MeasurableSpace Ω}

/-- Sliding $(n + 1)$-step state-action window process
$Y_k = (S_k, A_k, \dots, S_{k+n}, A_{k+n})$. -/
def windowProcess (SA : ℕ → Ω → S × A) (n : ℕ) (k : ℕ) (ω : Ω) :
    Fin (n + 1) → S × A :=
  fun i ↦ SA (k + i.1) ω

lemma windowProcess_def (SA : ℕ → Ω → S × A) (n : ℕ) :
    windowProcess SA n = fun k ω i ↦ SA (k + i.1) ω := by rfl

@[simp, grind =]
lemma windowProcess_apply (SA : ℕ → Ω → S × A) (n k : ℕ) (ω : Ω) (i : Fin (n + 1)) :
    windowProcess SA n k ω i = SA (k + i.1) ω := by rfl

/-- Shifted filtration $\mathcal{G}_k = \mathcal{F}_{k + n}$ adapted to `windowProcess SA n`. -/
def windowFiltration (ℱ : Filtration ℕ mΩ) (n : ℕ) : Filtration ℕ mΩ where
  seq k := ℱ (k + n)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_right hij n)
  le' k := ℱ.le (k + n)

lemma windowFiltration_def (ℱ : Filtration ℕ mΩ) (n k : ℕ) :
    windowFiltration ℱ n k = ℱ (k + n) := by rfl

@[simp, grind =]
lemma windowFiltration_apply (ℱ : Filtration ℕ mΩ) (n k : ℕ) :
    windowFiltration ℱ n k = ℱ (k + n) := by rfl

/-- If `SA` is a Markov chain relative to `ℱ` with transition matrix `stateActionMatrix P πb`,
then the $(n + 1)$-step window process `windowProcess SA n` is a Markov chain relative to the
shifted filtration `windowFiltration ℱ n` with transition matrix `windowChainMatrix P πb n`. -/
theorem isMarkovChain_windowProcess
    {Prob : Measure Ω} [IsFiniteMeasure Prob]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb)
    {ℱ : Filtration ℕ mΩ} {SA : ℕ → Ω → S × A}
    (hSA : TauCeti.Probability.IsMarkovChain ℱ SA
      (stochasticMatrixKernel (stateActionMatrix P πb)
        (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
        (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    (n : ℕ) :
    TauCeti.Probability.IsMarkovChain (windowFiltration ℱ n) (windowProcess SA n)
      (stochasticMatrixKernel (windowChainMatrix P πb n)
        (isStochasticMatrix_windowChainMatrix hP hπb n).nonneg
        (isStochasticMatrix_windowChainMatrix hP hπb n).row_sum) Prob := by
  have hSA_st := isStochasticMatrix_stateActionMatrix hP hπb
  have hW_st := isStochasticMatrix_windowChainMatrix hP hπb n
  let κSA := stochasticMatrixKernel (stateActionMatrix P πb) hSA_st.nonneg hSA_st.row_sum
  let κW := stochasticMatrixKernel (windowChainMatrix P πb n) hW_st.nonneg hW_st.row_sum
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [windowFiltration_apply]
    exact @Measurable.of_eval Ω (Fin (n + 1)) (fun _ ↦ S × A) (ℱ (k + n))
      (fun _ ↦ inferInstance) _ fun i ↦ hSA.adapted.measurable_le (by have := i.isLt; omega)
  intro k f _ hb
  obtain ⟨C, hC⟩ := hb
  let U : Ω → Fin n → S × A := fun ω i ↦ SA (k + i.succ.1) ω
  have hU_meas : Measurable[ℱ (k + n)] U :=
    @Measurable.of_eval Ω (Fin n) (fun _ ↦ S × A) (ℱ (k + n))
      (fun _ ↦ inferInstance) _ fun i ↦
        hSA.adapted.measurable_le (by have := i.isLt; rw [Fin.val_succ]; omega)
  have hB_meas (u : Fin n → S × A) : MeasurableSet[ℱ (k + n)] (U ⁻¹' {u}) :=
    (measurableSet_singleton u).preimage hU_meas
  have hU_next (ω : Ω) :
      windowProcess SA n (k + 1) ω = Fin.snoc (U ω) (SA (k + n + 1) ω) := by
    funext j
    cases j using Fin.lastCases with
    | cast i =>
      simp only [windowProcess_apply, Fin.val_castSucc, Fin.snoc_castSucc, U, Fin.val_succ]
      congr 1; omega
    | last =>
      simp only [windowProcess_apply, Fin.val_last, Fin.snoc_last]
      congr 1; omega
  let g : (Fin n → S × A) → Ω → ℝ := fun u ω ↦ f (Fin.snoc u (SA (k + n + 1) ω))
  have hg_meas (u : Fin n → S × A) : Measurable (g u) :=
    (Measurable.of_discrete (f := fun z : S × A ↦ f (Fin.snoc u z))).comp
      (hSA.adapted.measurable (i := k + n + 1))
  have hg_int (u : Fin n → S × A) : Integrable (g u) Prob :=
    ⟨(hg_meas u).aestronglyMeasurable, .of_bounded (Filter.Eventually.of_forall fun ω ↦ hC _)⟩
  have hdecomp :
      (fun ω ↦ f (windowProcess SA n (k + 1) ω)) =
        ∑ u : Fin n → S × A, (U ⁻¹' {u}).indicator (g u) := by
    ext ω
    rw [Finset.sum_apply, hU_next, Finset.sum_eq_single (U ω)
      (fun u _ hu ↦ Set.indicator_of_notMem (by simp [Ne.symm hu]) _)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [g]
  have hsum_ce :
      Prob[fun ω ↦ f (windowProcess SA n (k + 1) ω) | windowFiltration ℱ n k] =ᵐ[Prob]
        ∑ u : Fin n → S × A, Prob[(U ⁻¹' {u}).indicator (g u) | ℱ (k + n)] := by
    rw [windowFiltration_apply, hdecomp]
    exact condExp_finsetSum (fun u _ ↦ (hg_int u).indicator (ℱ.le _ _ (hB_meas u))) _
  have hterm_ce (u : Fin n → S × A) :
      Prob[(U ⁻¹' {u}).indicator (g u) | ℱ (k + n)] =ᵐ[Prob]
        (U ⁻¹' {u}).indicator (fun ω ↦ ∫ z, f (Fin.snoc u z) ∂κSA (SA (k + n) ω)) := by
    have h1 := condExp_indicator (hg_int u) (hB_meas u)
    have h2 : Prob[g u | ℱ (k + n)] =ᵐ[Prob]
        fun ω ↦ ∫ z, f (Fin.snoc u z) ∂κSA (SA (k + n) ω) :=
      hSA.condExp_eq (k + n) (fun z ↦ f (Fin.snoc u z)) Measurable.of_discrete ⟨C, fun z ↦ hC _⟩
    refine h1.trans ?_
    filter_upwards [h2] with ω hω
    classical
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> simp [hω]
  have hall :
      (∑ u : Fin n → S × A, Prob[(U ⁻¹' {u}).indicator (g u) | ℱ (k + n)]) =ᵐ[Prob]
        ∑ u : Fin n → S × A,
          (U ⁻¹' {u}).indicator (fun ω ↦ ∫ z, f (Fin.snoc u z) ∂κSA (SA (k + n) ω)) := by
    filter_upwards [(ae_all_iff).mpr hterm_ce] with ω hω
    simp only [Finset.sum_apply, hω]
  have hRHS (ω : Ω) :
      (∑ u : Fin n → S × A,
        (U ⁻¹' {u}).indicator (fun ω' ↦ ∫ z, f (Fin.snoc u z) ∂κSA (SA (k + n) ω')) ω) =
        ∫ y, f y ∂κW (windowProcess SA n k ω) := by
    rw [Finset.sum_eq_single (U ω)
      (fun u _ hu ↦ Set.indicator_of_notMem (by simp [Ne.symm hu]) _)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.indicator_of_mem]
    rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    have hκSA (z : S × A) : (κSA (SA (k + n) ω)).real {z} =
        stateActionMatrix P πb (SA (k + n) ω) z := by
      rw [Measure.real, stochasticMatrixKernel_apply_singleton,
        ENNReal.toReal_ofReal (hSA_st.nonneg _ _)]
    have hκW (y : Fin (n + 1) → S × A) :
        (κW (windowProcess SA n k ω)).real {y} =
          windowChainMatrix P πb n (windowProcess SA n k ω) y := by
      rw [Measure.real, stochasticMatrixKernel_apply_singleton,
        ENNReal.toReal_ofReal (hW_st.nonneg _ _)]
    simp_rw [smul_eq_mul, hκSA, hκW]
    symm
    rw [Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ S × A)).symm _
      (fun p : (S × A) × (Fin n → S × A) ↦
        (if p.2 = U ω then stateActionMatrix P πb (SA (k + n) ω) p.1 else 0) *
          f (Fin.snoc p.2 p.1))
      (fun y ↦ by
        simp only [Fin.snocEquiv_symm_apply, windowChainMatrix_apply]
        have hiff : (∀ i : Fin n, y i.castSucc = windowProcess SA n k ω i.succ) ↔
            (fun i : Fin n ↦ y i.castSucc) = U ω := by
          simp only [U, funext_iff]; rfl
        have hlast : windowProcess SA n k ω (Fin.last n) = SA (k + n) ω := rfl
        rw [Fin.snoc_init_self, hlast]
        by_cases h1 : ∀ i : Fin n, y i.castSucc = windowProcess SA n k ω i.succ
        · have h2 : Fin.init y = U ω := hiff.mp h1
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
            ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        · have h2 : Fin.init y ≠ U ω := fun h ↦ h1 (hiff.mpr h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2, zero_mul]),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun z _ ↦ by simp [Finset.sum_ite_eq']
  refine hsum_ce.trans (hall.trans ?_)
  filter_upwards with ω
  simpa only [Finset.sum_apply] using hRHS ω

/-- Algorithm 1 update equation written in terms of `saUpdateOp` and `windowProcess`. -/
theorem offPolicyTDAlg_succ_window (R c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ)
    (α : ℝ) (Q₀ : S × A → ℝ) (SA : ℕ → Ω → S × A) (k : ℕ) (ω : Ω) :
    offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun m ↦ SA m ω) (k + 1) =
      offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun m ↦ SA m ω) k +
        α • (saUpdateOp R c ρ γ n
          (offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun m ↦ SA m ω) k)
          (windowProcess SA n k ω) -
          offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun m ↦ SA m ω) k) :=
  offPolicyTDAlg_succ R c ρ γ n (fun _ ↦ α) Q₀ (fun m ↦ SA m ω) k

end WindowProcessSection

/-! ### 4. Proposition 5 (`prop:properties`, Appendix A.6) -/

section PropositionProperties

variable {S A : Type*} [Fintype S] [Fintype A]

private lemma pi_norm_le_inv_mu_mul_weightedLpNorm {d : Type*} [Fintype d]
    {μ : d → ℝ} (hμ_nn : ∀ i : d, 0 ≤ μ i) {μmin : ℝ} (hμmin_pos : 0 < μmin)
    (hμmin_le : ∀ i : d, μmin ≤ μ i) {p : ℝ} (hp : 1 ≤ p) (x : d → ℝ) :
    ‖x‖ ≤ (1 / μmin ^ (1 / p)) * weightedLpNorm μ x (ENNReal.ofReal p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hμp_pos : 0 < μmin ^ (1 / p) := Real.rpow_pos_of_pos hμmin_pos _
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (div_nonneg zero_le_one hμp_pos.le)
    (weightedLpNorm_nonneg hμ_nn x (ENNReal.ofReal p)))]
  intro i
  rw [Real.norm_eq_abs, weightedLpNorm_of_ne_zero_ne_top μ x
    (ENNReal.ofReal_ne_zero_iff.mpr hp_pos) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp_pos.le]
  have hsingle : μmin * |x i| ^ p ≤ ∑ j : d, μ j * |x j| ^ p :=
    (mul_le_mul_of_nonneg_right (hμmin_le i) (Real.rpow_nonneg (abs_nonneg _) _)).trans
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hμ_nn j)
        (Real.rpow_nonneg (abs_nonneg _) _)) (Finset.mem_univ i))
  have hrpow := Real.rpow_le_rpow (mul_nonneg hμmin_pos.le (Real.rpow_nonneg (abs_nonneg _) _))
    hsingle (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow hμmin_pos.le (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrpow
  calc |x i| = (1 / μmin ^ (1 / p)) * (μmin ^ (1 / p) * |x i|) := by field_simp [hμp_pos.ne']
    _ ≤ (1 / μmin ^ (1 / p)) * (∑ j : d, μ j * |x j| ^ p) ^ (1 / p) :=
        mul_le_mul_of_nonneg_left hrpow (div_nonneg zero_le_one hμp_pos.le)

private lemma weightedLpNorm_indicator_single_le {d : Type*} [Fintype d]
    {μ : d → ℝ} (hμ : IsProbDist μ) {p : ℝ} (hp : 1 ≤ p)
    (i₀ : d) {g : d → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg0 : |g i₀| ≤ B) (hg_ne : ∀ i : d, i ≠ i₀ → g i = 0) :
    weightedLpNorm μ g (ENNReal.ofReal p) ≤ B := by
  classical
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [weightedLpNorm_of_ne_zero_ne_top μ g
    (ENNReal.ofReal_ne_zero_iff.mpr hp_pos) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp_pos.le]
  have hsum_eq : ∑ i : d, μ i * |g i| ^ p = μ i₀ * |g i₀| ^ p :=
    Finset.sum_eq_single i₀
      (fun i _ hi ↦ by simp [hg_ne i hi, Real.zero_rpow hp_pos.ne'])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)
  have hsum_le : ∑ i : d, μ i * |g i| ^ p ≤ B ^ p := by
    rw [hsum_eq]
    exact (mul_le_mul_of_nonneg_right (hμ.le_one i₀) (Real.rpow_nonneg (abs_nonneg _) _)).trans
      ((one_mul _).trans_le (Real.rpow_le_rpow (abs_nonneg _) hg0 hp_pos.le))
  have hsum_nn : 0 ≤ ∑ i : d, μ i * |g i| ^ p :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ.nonneg i) (Real.rpow_nonneg (abs_nonneg _) _)
  calc (∑ i : d, μ i * |g i| ^ p) ^ (1 / p) ≤ (B ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow hsum_nn hsum_le (by positivity)
    _ = B := by rw [← Real.rpow_mul hB, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Intermediate weighted $\ell_p$ Lipschitz bound for `saUpdateOp` valid for every `n : ℕ`
(including `n = 0`):
$\|F(Q_1, y) - F(Q_2, y)\|_{\mu, p} \le \bigl(\frac{f(\gamma c_{\max})(\gamma\rho_{\max} + 1)}
{\mu_{\min}^{1/p}} + 1\bigr) \|Q_1 - Q_2\|_{\mu, p}$. -/
theorem saUpdateOp_weightedLp_dist_le
    (R : S → A → ℝ) {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (n : ℕ)
    {μ : S × A → ℝ} (hμ : IsProbDist μ) {μmin : ℝ} (hμmin_pos : 0 < μmin)
    (hμmin_le : ∀ sa : S × A, μmin ≤ μ sa) {p : ℝ} (hp : 1 ≤ p)
    {cmax rhomax : ℝ} (hcmax : ∀ s a, c s a ≤ cmax) (hrhomax : ∀ s a, ρ s a ≤ rhomax)
    (Q₁ Q₂ : S × A → ℝ) (y : Fin (n + 1) → S × A) :
    weightedLpNorm μ (saUpdateOp R c ρ γ n Q₁ y - saUpdateOp R c ρ γ n Q₂ y)
      (ENNReal.ofReal p) ≤
      (fSum n (γ * cmax) * (γ * rhomax + 1) / μmin ^ (1 / p) + 1) *
        weightedLpNorm μ (Q₁ - Q₂) (ENNReal.ofReal p) := by
  classical
  have hcmax_nn : 0 ≤ cmax := (hcr.c_nonneg (y 0).1 (y 0).2).trans (hcmax (y 0).1 (y 0).2)
  have hrhomax_nn : 0 ≤ rhomax :=
    (hcr.rho_nonneg (y 0).1 (y 0).2).trans (hrhomax (y 0).1 (y 0).2)
  let D : S × A → ℝ := Q₁ - Q₂
  let tail : ℝ := ∑ i : Fin n, γ ^ i.1 *
    (∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
    (γ * ρ (y i.succ).1 (y i.succ).2 * D (y i.succ) - D (y i.castSucc))
  let g : S × A → ℝ := fun sa ↦ (if y 0 = sa then (1 : ℝ) else 0) * tail
  have hdiff : saUpdateOp R c ρ γ n Q₁ y - saUpdateOp R c ρ γ n Q₂ y = g + D := by
    ext sa
    rw [Pi.sub_apply, saUpdateOp_apply, saUpdateOp_apply, Pi.add_apply]
    dsimp only [g, tail, D]
    have hsum :
        (∑ i : Fin n, γ ^ i.1 *
            (∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
            tdError R ρ γ (y i.castSucc) (y i.succ) Q₁) -
          (∑ i : Fin n, γ ^ i.1 *
            (∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
            tdError R ρ γ (y i.castSucc) (y i.succ) Q₂) =
          ∑ i : Fin n, γ ^ i.1 *
            (∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
            (γ * ρ (y i.succ).1 (y i.succ).2 * (Q₁ (y i.succ) - Q₂ (y i.succ)) -
              (Q₁ (y i.castSucc) - Q₂ (y i.castSucc))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [tdError_def]; ring
    calc ((if y 0 = sa then (1 : ℝ) else 0) * _ + Q₁ sa) -
          ((if y 0 = sa then (1 : ℝ) else 0) * _ + Q₂ sa)
        = (if y 0 = sa then (1 : ℝ) else 0) *
            ((∑ i : Fin n, γ ^ i.1 *
                (∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
                tdError R ρ γ (y i.castSucc) (y i.succ) Q₁) -
              (∑ i : Fin n, γ ^ i.1 *
                (∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
                tdError R ρ γ (y i.castSucc) (y i.succ) Q₂)) + (Q₁ sa - Q₂ sa) := by ring
      _ = _ := by rw [hsum]; rfl
  have htail_le : |tail| ≤ fSum n (γ * cmax) * (γ * rhomax + 1) * ‖D‖ := by
    have htd (i : Fin n) :
        |γ * ρ (y i.succ).1 (y i.succ).2 * D (y i.succ) - D (y i.castSucc)| ≤
          (γ * rhomax + 1) * ‖D‖ := by
      have h1 : |γ * ρ (y i.succ).1 (y i.succ).2 * D (y i.succ)| ≤ γ * rhomax * ‖D‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hγ₀,
          abs_of_nonneg (hcr.rho_nonneg (y i.succ).1 (y i.succ).2), ← Real.norm_eq_abs]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hrhomax _ _) hγ₀)
          (norm_le_pi_norm D (y i.succ)) (norm_nonneg _) (mul_nonneg hγ₀ hrhomax_nn)
      have h2 : |D (y i.castSucc)| ≤ ‖D‖ :=
        (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm D (y i.castSucc))
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hc_prod (i : Fin n) :
        |γ ^ i.1 * ∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2| ≤
          (γ * cmax) ^ i.1 := by
      have hprod_nn :
          0 ≤ ∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2 :=
        Finset.prod_nonneg fun j _ ↦ hcr.c_nonneg _ _
      rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ i.1), abs_of_nonneg hprod_nn, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ₀ i.1)
      exact (Finset.prod_le_prod₀ (fun j _ ↦ hcr.c_nonneg _ _) (fun j _ ↦ hcmax _ _)).trans_eq
        (by simp [Finset.prod_const])
    calc |tail|
        ≤ ∑ i : Fin n, |γ ^ i.1 *
            (∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
            (γ * ρ (y i.succ).1 (y i.succ).2 * D (y i.succ) - D (y i.castSucc))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n,
            |γ ^ i.1 * ∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2| *
              |γ * ρ (y i.succ).1 (y i.succ).2 * D (y i.succ) - D (y i.castSucc)| :=
          Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin n, (γ * cmax) ^ i.1 * ((γ * rhomax + 1) * ‖D‖) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul (hc_prod i) (htd i) (abs_nonneg _)
            (pow_nonneg (mul_nonneg hγ₀ hcmax_nn) i.1)
      _ = fSum n (γ * cmax) * (γ * rhomax + 1) * ‖D‖ := by
          rw [← Finset.sum_mul, fSum_def, Fin.sum_univ_eq_sum_range (fun k ↦ (γ * cmax) ^ k),
            mul_assoc]
  have hf_nn : 0 ≤ fSum n (γ * cmax) * (γ * rhomax + 1) :=
    mul_nonneg (fSum_nonneg n (mul_nonneg hγ₀ hcmax_nn)) (by positivity)
  have hg_norm : weightedLpNorm μ g (ENNReal.ofReal p) ≤
      fSum n (γ * cmax) * (γ * rhomax + 1) * ‖D‖ :=
    weightedLpNorm_indicator_single_le hμ hp (y 0) (mul_nonneg hf_nn (norm_nonneg D))
      (by simpa [g] using htail_le) (fun sa hsa ↦ by simp [g, Ne.symm hsa])
  have hD_norm := pi_norm_le_inv_mu_mul_weightedLpNorm hμ.nonneg hμmin_pos hμmin_le hp D
  have htri := weightedLpNorm_add_le hμ.nonneg g D (p := ENNReal.ofReal p)
    (by simpa using ENNReal.ofReal_le_ofReal hp)
  have hg_le : weightedLpNorm μ g (ENNReal.ofReal p) ≤
      (fSum n (γ * cmax) * (γ * rhomax + 1) / μmin ^ (1 / p)) *
        weightedLpNorm μ D (ENNReal.ofReal p) :=
    (hg_norm.trans (mul_le_mul_of_nonneg_left hD_norm hf_nn)).trans_eq (by ring)
  rw [hdiff]
  exact htri.trans (by linarith)

/-- **Proposition 5(1)(a)**: weighted $\ell_p$ Lipschitz bound for
`saUpdateOp` when `1 ≤ n`:
$\|F(Q_1, y) - F(Q_2, y)\|_{\mu, p} \le \frac{2}{\mu_{\min}^{1/p}}
f(\gamma c_{\max})(\gamma\rho_{\max} + 1) \|Q_1 - Q_2\|_{\mu, p}$. -/
theorem saUpdateOp_weightedLp_lipschitz
    (R : S → A → ℝ) {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {n : ℕ} (hn : 1 ≤ n)
    {μ : S × A → ℝ} (hμ : IsProbDist μ) {μmin : ℝ} (hμmin_pos : 0 < μmin)
    (hμmin_le : ∀ sa : S × A, μmin ≤ μ sa) {p : ℝ} (hp : 1 ≤ p)
    {cmax rhomax : ℝ} (hcmax : ∀ s a, c s a ≤ cmax) (hrhomax : ∀ s a, ρ s a ≤ rhomax)
    (Q₁ Q₂ : S × A → ℝ) (y : Fin (n + 1) → S × A) :
    weightedLpNorm μ (saUpdateOp R c ρ γ n Q₁ y - saUpdateOp R c ρ γ n Q₂ y)
      (ENNReal.ofReal p) ≤
      (2 / μmin ^ (1 / p)) * fSum n (γ * cmax) * (γ * rhomax + 1) *
        weightedLpNorm μ (Q₁ - Q₂) (ENNReal.ofReal p) := by
  have hcmax_nn : 0 ≤ cmax := (hcr.c_nonneg (y 0).1 (y 0).2).trans (hcmax (y 0).1 (y 0).2)
  have hrhomax_nn : 0 ≤ rhomax :=
    (hcr.rho_nonneg (y 0).1 (y 0).2).trans (hrhomax (y 0).1 (y 0).2)
  have hf_one : 1 ≤ fSum n (γ * cmax) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [fSum_def, Finset.sum_range_succ', pow_zero]
    exact le_add_of_nonneg_left
      (Finset.sum_nonneg fun i _ ↦ pow_nonneg (mul_nonneg hγ₀ hcmax_nn) (i + 1))
  have hρ_one : 1 ≤ γ * rhomax + 1 := le_add_of_nonneg_left (mul_nonneg hγ₀ hrhomax_nn)
  have hμp_pos : 0 < μmin ^ (1 / p) := Real.rpow_pos_of_pos hμmin_pos _
  have h1_le_inv : 1 ≤ 1 / μmin ^ (1 / p) := (one_le_div hμp_pos).mpr
    ((Real.rpow_le_rpow hμmin_pos.le ((hμmin_le (y 0)).trans (hμ.le_one (y 0)))
      (by positivity)).trans_eq (Real.one_rpow _))
  have h1_le_coeff : 1 ≤ fSum n (γ * cmax) * (γ * rhomax + 1) / μmin ^ (1 / p) := calc
    (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ fSum n (γ * cmax) * (γ * rhomax + 1) * (1 / μmin ^ (1 / p)) :=
        mul_le_mul (mul_le_mul hf_one hρ_one zero_le_one (by linarith)) h1_le_inv
          zero_le_one (mul_nonneg (by linarith) (by linarith))
    _ = fSum n (γ * cmax) * (γ * rhomax + 1) / μmin ^ (1 / p) := by ring
  have hdist := saUpdateOp_weightedLp_dist_le R hcr hγ₀ n hμ hμmin_pos hμmin_le hp hcmax
    hrhomax Q₁ Q₂ y
  have hmul : (2 / μmin ^ (1 / p)) * fSum n (γ * cmax) * (γ * rhomax + 1) =
      2 * (fSum n (γ * cmax) * (γ * rhomax + 1) / μmin ^ (1 / p)) := by ring
  exact hdist.trans (mul_le_mul_of_nonneg_right (by linarith)
    (weightedLpNorm_nonneg hμ.nonneg (Q₁ - Q₂) (ENNReal.ofReal p)))

/-- Specialization of Proposition 5(1)(a) to `ratioMax c` and `ratioMax ρ`. -/
theorem saUpdateOp_weightedLp_lipschitz_ratioMax [Nonempty S] [Nonempty A]
    (R : S → A → ℝ) {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {n : ℕ} (hn : 1 ≤ n)
    {μ : S × A → ℝ} (hμ : IsProbDist μ) {μmin : ℝ} (hμmin_pos : 0 < μmin)
    (hμmin_le : ∀ sa : S × A, μmin ≤ μ sa) {p : ℝ} (hp : 1 ≤ p)
    (Q₁ Q₂ : S × A → ℝ) (y : Fin (n + 1) → S × A) :
    weightedLpNorm μ (saUpdateOp R c ρ γ n Q₁ y - saUpdateOp R c ρ γ n Q₂ y)
      (ENNReal.ofReal p) ≤
      (2 / μmin ^ (1 / p)) * fSum n (γ * ratioMax c) * (γ * ratioMax ρ + 1) *
        weightedLpNorm μ (Q₁ - Q₂) (ENNReal.ofReal p) :=
  saUpdateOp_weightedLp_lipschitz R hcr hγ₀ hn hμ hμmin_pos hμmin_le hp
    (le_ratioMax c) (le_ratioMax ρ) Q₁ Q₂ y

/-- **Proposition 5(1)(b)**: weighted $\ell_p$ bound at $Q = 0$:
$\|F(\bm{0}, y)\|_{\mu, p} \le f(\gamma c_{\max})$. -/
theorem saUpdateOp_zero_weightedLp_le
    {R : S → A → ℝ} (hR : IsRewardFunction R) {c : S → A → ℝ} (ρ : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (n : ℕ)
    {μ : S × A → ℝ} (hμ : IsProbDist μ) {p : ℝ} (hp : 1 ≤ p)
    {cmax : ℝ} (hc_nn : ∀ s a, 0 ≤ c s a) (hcmax : ∀ s a, c s a ≤ cmax)
    (y : Fin (n + 1) → S × A) :
    weightedLpNorm μ (saUpdateOp R c ρ γ n 0 y) (ENNReal.ofReal p) ≤ fSum n (γ * cmax) := by
  classical
  have hcmax_nn : 0 ≤ cmax := (hc_nn (y 0).1 (y 0).2).trans (hcmax (y 0).1 (y 0).2)
  have hsum_le :
      |∑ i : Fin n, γ ^ i.1 *
          (∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
          tdError R ρ γ (y i.castSucc) (y i.succ) 0| ≤
        fSum n (γ * cmax) := by
    have hterm (i : Fin n) :
        |γ ^ i.1 * (∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
            tdError R ρ γ (y i.castSucc) (y i.succ) 0| ≤
          (γ * cmax) ^ i.1 := by
      have htd : tdError R ρ γ (y i.castSucc) (y i.succ) 0 =
          R (y i.castSucc).1 (y i.castSucc).2 := by simp [tdError_def]
      have hprod_nn :
          0 ≤ ∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2 :=
        Finset.prod_nonneg fun j _ ↦ hc_nn _ _
      rw [htd, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ i.1), abs_of_nonneg hprod_nn,
        abs_of_nonneg (hR.nonneg _ _), mul_pow]
      calc γ ^ i.1 *
            (∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
            R (y i.castSucc).1 (y i.castSucc).2
          ≤ γ ^ i.1 *
              (∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) * 1 :=
            mul_le_mul_of_nonneg_left (hR.le_one _ _) (mul_nonneg (pow_nonneg hγ₀ i.1) hprod_nn)
        _ ≤ γ ^ i.1 * cmax ^ i.1 := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left
              ((Finset.prod_le_prod₀ (fun j _ ↦ hc_nn _ _) (fun j _ ↦ hcmax _ _)).trans_eq
                (by simp [Finset.prod_const]))
              (pow_nonneg hγ₀ i.1)
    calc |∑ i : Fin n, γ ^ i.1 *
            (∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
            tdError R ρ γ (y i.castSucc) (y i.succ) 0|
        ≤ ∑ i : Fin n, |γ ^ i.1 *
            (∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
            tdError R ρ γ (y i.castSucc) (y i.succ) 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, (γ * cmax) ^ i.1 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = fSum n (γ * cmax) := by
          rw [fSum_def, Fin.sum_univ_eq_sum_range (fun k ↦ (γ * cmax) ^ k)]
  exact weightedLpNorm_indicator_single_le hμ hp (y 0) (fSum_nonneg n (mul_nonneg hγ₀ hcmax_nn))
    (by simpa [saUpdateOp_apply] using hsum_le)
    (fun sa hsa ↦ by simp [saUpdateOp_apply, Ne.symm hsa])

/-- Specialization of Proposition 5(1)(b) to `ratioMax c`. -/
theorem saUpdateOp_zero_weightedLp_le_ratioMax [Nonempty S] [Nonempty A]
    {R : S → A → ℝ} (hR : IsRewardFunction R) {c : S → A → ℝ} (ρ : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (n : ℕ)
    {μ : S × A → ℝ} (hμ : IsProbDist μ) {p : ℝ} (hp : 1 ≤ p)
    (hc_nn : ∀ s a, 0 ≤ c s a) (y : Fin (n + 1) → S × A) :
    weightedLpNorm μ (saUpdateOp R c ρ γ n 0 y) (ENNReal.ofReal p) ≤
      fSum n (γ * ratioMax c) :=
  saUpdateOp_zero_weightedLp_le hR ρ hγ₀ n hμ hp hc_nn (le_ratioMax c) y

/-- **Proposition 5(2)**, TV distance comparison:
$\max_{y} \|P_Y^{k + n + 1}(y, \cdot) - \kappa_Y(\cdot)\|_{\mathrm{TV}} \le
\max_{s} \|P_{\pi_b}^k(s, \cdot) - \kappa_S(\cdot)\|_{\mathrm{TV}}$. -/
theorem windowChainMatrix_maxTvDist_le [DecidableEq S] [DecidableEq A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (k n : ℕ) :
    (windowChainMatrix P πb n).maxTvDist (windowStationary P πb n) (k + n + 1) ≤
      (mdpPolicyTransitionMatrix P πb).maxTvDist (behaviorStateStationary P πb) k := by
  by_cases hE : IsEmpty (Fin (n + 1) → S × A)
  · rw [Matrix.maxTvDist_def]
    have hempty : {r : ℝ | ∃ ν : (Fin (n + 1) → S × A) → ℝ,
        IsProbDist ν ∧
          r = tvDistVec (ν ᵥ* (windowChainMatrix P πb n) ^ (k + n + 1))
            (windowStationary P πb n)} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro ν hν
      exact absurd hν.nonempty (not_nonempty_iff.mpr hE)
    rw [hempty, Real.sSup_empty]
    exact Matrix.maxTvDist_nonneg _ _ _
  · have : Nonempty (Fin (n + 1) → S × A) := not_isEmpty_iff.mp hE
    rw [Matrix.maxTvDist_eq_sup']
    refine Finset.sup'_le _ _ fun y _ ↦ ?_
    let ν : S → ℝ := fun s ↦ P (y (Fin.last n)).1 (y (Fin.last n)).2 s
    have hν : IsProbDist ν :=
      ⟨fun s ↦ hP.nonneg _ _ s, hP.sum_eq_one (y (Fin.last n)).1 (y (Fin.last n)).2⟩
    let M := mdpPolicyTransitionMatrix P πb
    let κS := behaviorStateStationary P πb
    have htv_eq :
        tvDistVec (((windowChainMatrix P πb n) ^ (k + n + 1)) y) (windowStationary P πb n) =
          tvDistVec (ν ᵥ* M ^ k) κS := by
      rw [tvDistVec_apply, tvDistVec_apply]
      congr 1
      have hterm (y' : Fin (n + 1) → S × A) :
          |((windowChainMatrix P πb n) ^ (k + n + 1)) y y' - windowStationary P πb n y'| =
            |(ν ᵥ* M ^ k) (y' 0).1 - κS (y' 0).1| *
              ((∏ i : Fin n, πb (y' i.castSucc).1 (y' i.castSucc).2 *
                P (y' i.castSucc).1 (y' i.castSucc).2 (y' i.succ).1) *
                πb (y' (Fin.last n)).1 (y' (Fin.last n)).2) := by
        have hνM : (ν ᵥ* M ^ k) (y' 0).1 = ∑ s : S,
            P (y (Fin.last n)).1 (y (Fin.last n)).2 s * (M ^ k) s (y' 0).1 := rfl
        rw [windowChainMatrix_pow_add_add_one, windowStationary_apply, hνM]
        rw [mul_assoc (κS (y' 0).1), ← sub_mul, abs_mul]
        congr 1
        exact abs_of_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ ↦
          mul_nonneg (hπb.nonneg _ _) (hP.nonneg _ _ _)) (hπb.nonneg _ _))
      simp_rw [hterm, tailProb_eq_pi_mul_prod_stateActionMatrix]
      have hswap (y' : Fin (n + 1) → S × A) :
          |(ν ᵥ* M ^ k) (y' 0).1 - κS (y' 0).1| *
              (πb (y' 0).1 (y' 0).2 *
                ∏ i : Fin n, stateActionMatrix P πb (y' i.castSucc) (y' i.succ)) =
            (|(ν ᵥ* M ^ k) (y' 0).1 - κS (y' 0).1| * πb (y' 0).1 (y' 0).2) *
              (∏ i : Fin n, stateActionMatrix P πb (y' i.castSucc) (y' i.succ)) * 1 := by
        ring
      simp_rw [hswap]
      rw [sum_prod_stateActionMatrix_head hP hπb n
        (fun sa : S × A ↦ |(ν ᵥ* M ^ k) sa.1 - κS sa.1| * πb sa.1 sa.2) (fun _ ↦ 1)]
      simp only [mul_one, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun s' _ ↦ by rw [← Finset.mul_sum, hπb.row_sum s', mul_one]
    rw [htv_eq]
    exact tvDistVec_vecMul_pow_le_maxTvDist M κS k hν

/-- **Proposition 5(2)**: uniform geometric total-variation mixing of
the window Markov chain for all `k, n : ℕ`:
$\max_{y \in \mathcal{Y}} \|P_Y^{k+n+1}(y, \cdot) - \kappa_Y(\cdot)\|_{\mathrm{TV}} \le
C \sigma^k$. -/
theorem windowChainMatrix_geometric_mixing [DecidableEq S] [DecidableEq A] [Nonempty S]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb) :
    ∃ C > 0, ∃ σ ∈ Set.Ioo (0 : ℝ) 1, ∀ k n : ℕ,
      (windowChainMatrix P πb n).maxTvDist (windowStationary P πb n) (k + n + 1) ≤
        C * σ ^ k := by
  obtain ⟨C, hC, σ, hσ, hmix⟩ := exists_geometric_tv_mixing_of_isBehaviorErgodic hP hπb hErg
  exact ⟨C, hC, σ, hσ, fun k n ↦ (windowChainMatrix_maxTvDist_le hP hπb k n).trans (hmix k)⟩

/-- Mixing-time attainment for the window Markov chain at $\tau_{\alpha, n} =
t_\alpha(\mathcal{MC}_S) + n + 1$. -/
theorem windowChainMatrix_maxTvDist_tauMix_le [DecidableEq S] [DecidableEq A] [Nonempty S]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {α : ℝ} (hα : 0 < α) (n : ℕ) :
    (windowChainMatrix P πb n).maxTvDist (windowStationary P πb n) (tauMix P πb α n) ≤ α := by
  rw [tauMix_def]
  exact (windowChainMatrix_maxTvDist_le hP hπb (stateMixingTime P πb α) n).trans
    (maxTvDist_stateMixingTime_le hP hπb hErg hα)

/-- Mixing bound for the window Markov chain at all steps $t \ge \tau_{\alpha, n}$. -/
theorem windowChainMatrix_maxTvDist_le_of_tauMix_le [DecidableEq S] [DecidableEq A] [Nonempty S]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {α : ℝ} (hα : 0 < α) (n : ℕ) {t : ℕ} (ht : tauMix P πb α n ≤ t) :
    (windowChainMatrix P πb n).maxTvDist (windowStationary P πb n) t ≤ α :=
  (maxTvDist_antitone (isStochasticMatrix_windowChainMatrix hP hπb n)
    (isStationaryMeasure_windowStationary hP hπb hErg n) ht).trans
    (windowChainMatrix_maxTvDist_tauMix_le hP hπb hErg hα n)

private lemma iterate_mulVec_eq_prefix_sum_wc {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (v : V → ℝ) :
    ∀ (i : ℕ) (v₀ : V),
      ((fun x ↦ M *ᵥ x)^[i] v) v₀ =
        ∑ p : Fin (i + 1) → V,
          (if p 0 = v₀ then ∏ j : Fin i, M (p j.castSucc) (p j.succ) else 0) *
            v (p (Fin.last i))
  | 0, v₀ => by
      simp only [Function.iterate_zero_apply, Fin.last_zero]
      symm
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) V) _
        (fun x : V ↦ (if x = v₀ then (1 : ℝ) else 0) * v x) (fun _ ↦ by simp)]
      simp
  | i + 1, v₀ => by
      have ih := iterate_mulVec_eq_prefix_sum_wc M v i
      rw [Function.iterate_succ_apply', Matrix.mulVec, dotProduct]
      calc ∑ v₁ : V, M v₀ v₁ * ((fun x ↦ M *ᵥ x)^[i] v) v₁
          = ∑ q : Fin (i + 1) → V,
              M v₀ (q 0) * (∏ j : Fin i, M (q j.castSucc) (q j.succ)) * v (q (Fin.last i)) := by
            simp_rw [ih, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.sum_eq_single (q 0)
              (fun x _ hx ↦ by simp only [hx.symm, ite_false, zero_mul, mul_zero])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp [mul_assoc]
        _ = ∑ p : Fin (i + 2) → V,
              (if p 0 = v₀ then ∏ j : Fin (i + 1), M (p j.castSucc) (p j.succ) else 0) *
                v (p (Fin.last (i + 1))) := by
            symm
            rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (i + 2) ↦ V)).symm _
              (fun x : V × (Fin (i + 1) → V) ↦
                (if x.1 = v₀ then
                  M x.1 (x.2 0) * ∏ j : Fin i, M (x.2 j.castSucc) (x.2 j.succ)
                else 0) * v (x.2 (Fin.last i)))
              (fun p ↦ by
                simp only [Fin.consEquiv_symm_apply, Fin.prod_univ_succ, Fin.castSucc_zero,
                  Fin.succ_zero_eq_one, Fin.castSucc_succ, Fin.tail, Fin.succ_last]),
              Fintype.sum_prod_type]
            rw [Finset.sum_eq_single v₀
              (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp

private lemma sum_stateActionMatrix_tdError {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (R : S → A → ℝ) {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb)
    (ρ : S → A → ℝ) (γ : ℝ) (Q : S × A → ℝ) (u : S × A) :
    ∑ u' : S × A, stateActionMatrix P πb u u' * tdError R ρ γ u u' Q =
      (bellmanTargetOp P R πb ρ γ Q - Q) u := by
  have hSA := isStochasticMatrix_stateActionMatrix hP hπb
  simp only [tdError_def, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hSA.row_sum u, one_mul, Pi.sub_apply, bellmanTargetOp_apply]
  have hterm : ∑ u' : S × A, stateActionMatrix P πb u u' * (γ * ρ u'.1 u'.2 * Q u') =
      γ * ∑ s' : S, P u.1 u.2 s' * ∑ a' : A, πb s' a' * ρ s' a' * Q (s', a') := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a' _ ↦ by rw [stateActionMatrix_apply]; ring
  linarith

/-- **Proposition 5(3)**: stationary expectation of the SA update
operator equals the asynchronous generalized Bellman operator:
$\mathbb{E}_{Y \sim \kappa_Y}[F(Q, Y)] = \tilde{\mathcal{B}}_{c,\rho}(Q)$. -/
theorem sum_windowStationary_smul_saUpdateOp [DecidableEq S] [Nonempty S]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (R : S → A → ℝ)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    (c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ) (Q : S × A → ℝ) :
    ∑ y : Fin (n + 1) → S × A, windowStationary P πb n y • saUpdateOp R c ρ γ n Q y =
      asyncGenBellmanOp P R πb c ρ γ n Q := by
  classical
  have hprob := isProbDist_windowStationary hP hπb hErg n
  ext sa
  rw [Finset.sum_apply, asyncGenBellmanOp_apply]
  have hexpand (y : Fin (n + 1) → S × A) :
      (windowStationary P πb n y • saUpdateOp R c ρ γ n Q y) sa =
        (∑ i : Fin n, γ ^ i.1 *
          (windowStationary P πb n y *
            ((if y 0 = sa then (1 : ℝ) else 0) *
              (∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
              tdError R ρ γ (y i.castSucc) (y i.succ) Q))) +
          windowStationary P πb n y * Q sa := by
    rw [Pi.smul_apply, smul_eq_mul, saUpdateOp_apply]
    by_cases h0 : y 0 = sa
    · simp only [h0, ↓reduceIte, one_mul, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · simp only [h0, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.sum_mul, hprob.sum_eq_one, one_mul]
  congr 1
  have hterm (i : Fin n) :
      (∑ y : Fin (n + 1) → S × A, windowStationary P πb n y *
          ((if y 0 = sa then (1 : ℝ) else 0) *
            (∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
            tdError R ρ γ (y i.castSucc) (y i.succ) Q)) =
        stateActionStationary P πb sa *
          ((fun v ↦ targetKernelMatrix P πb c *ᵥ v)^[i.1]
            (bellmanTargetOp P R πb ρ γ Q - Q)) sa := by
    let w : (Fin (i.1 + 2) → S × A) → ℝ := fun p ↦
      (if p 0 = sa then (1 : ℝ) else 0) * stateActionStationary P πb (p 0)
    let H : (Fin (i.1 + 2) → S × A) → ℝ := fun p ↦
      (∏ j : Fin i.1, c (p ⟨j.1 + 1, by omega⟩).1 (p ⟨j.1 + 1, by omega⟩).2) *
        tdError R ρ γ (p ⟨i.1, by omega⟩) (p (Fin.last (i.1 + 1))) Q
    have hlhs :
        (∑ y : Fin (n + 1) → S × A, windowStationary P πb n y *
            ((if y 0 = sa then (1 : ℝ) else 0) *
              (∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
              tdError R ρ γ (y i.castSucc) (y i.succ) Q)) =
          ∑ y : Fin (n + 1) → S × A,
            w (fun t : Fin (i.1 + 2) ↦ y ⟨t.1, by omega⟩) *
              (∏ k : Fin n, stateActionMatrix P πb (y k.castSucc) (y k.succ)) *
              H (fun t : Fin (i.1 + 2) ↦ y ⟨t.1, by omega⟩) :=
      Finset.sum_congr rfl fun y _ ↦ by
        rw [windowStationary_eq_stateActionStationary_mul_prod]
        dsimp only [w, H]
        simp only [Fin.val_zero, Fin.val_last]
        have hcast : (⟨i.1, by omega⟩ : Fin (n + 1)) = i.castSucc := rfl
        have hsucc : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) = i.succ := rfl
        rw [hcast, hsucc]
        by_cases hy0 : y 0 = sa
        · simp only [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl, hy0, ↓reduceIte]
          ring
        · simp only [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl, hy0, ↓reduceIte,
            zero_mul, mul_zero]
    rw [hlhs, sum_prefix_prod_stateActionMatrix hP hπb (by omega : i.1 + 1 ≤ n) H w]
    rw [Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (i.1 + 2) ↦ S × A)).symm _
      (fun qu : (S × A) × (Fin (i.1 + 1) → S × A) ↦
        (if qu.2 0 = sa then stateActionStationary P πb sa else 0) *
          (∏ k : Fin i.1, targetKernelMatrix P πb c (qu.2 k.castSucc) (qu.2 k.succ)) *
          (stateActionMatrix P πb (qu.2 (Fin.last i.1)) qu.1 *
            tdError R ρ γ (qu.2 (Fin.last i.1)) qu.1 Q))
      (fun p ↦ by
        simp only [Fin.snocEquiv_symm_apply, Fin.prod_univ_castSucc, w, H]
        have hp0 : Fin.init p 0 = p 0 := rfl
        have hpl : Fin.init p (Fin.last i.1) = p ⟨i.1, by omega⟩ := rfl
        have hprod :
            (∏ k : Fin i.1, stateActionMatrix P πb (Fin.init p k.castSucc) (Fin.init p k.succ)) *
              (∏ j : Fin i.1, c (p ⟨j.1 + 1, by omega⟩).1 (p ⟨j.1 + 1, by omega⟩).2) =
              ∏ k : Fin i.1, targetKernelMatrix P πb c
                (Fin.init p k.castSucc) (Fin.init p k.succ) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun k _ ↦ by
            rw [stateActionMatrix_apply, targetKernelMatrix_apply]; rfl
        rw [hp0, hpl]
        by_cases h0 : p 0 = sa
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, h0, one_mul]
          have hcast : p (Fin.last i.1).castSucc = p ⟨i.1, by omega⟩ := rfl
          have hsucc : p (Fin.last i.1).succ = p (Fin.last (i.1 + 1)) := rfl
          have hprod2 : ∏ k : Fin i.1, stateActionMatrix P πb (p k.castSucc.castSucc)
                (p k.castSucc.succ) =
              ∏ k : Fin i.1, stateActionMatrix P πb (Fin.init p k.castSucc) (Fin.init p k.succ) :=
            rfl
          rw [hcast, hsucc, hprod2]
          simp only [↓reduceIte]
          rw [← hprod]
          ring
        · simp [h0]),
      Fintype.sum_prod_type, Finset.sum_comm]
    have hsum_u :
        (∑ q : Fin (i.1 + 1) → S × A, ∑ u' : S × A,
          (if q 0 = sa then stateActionStationary P πb sa else 0) *
            (∏ k : Fin i.1, targetKernelMatrix P πb c (q k.castSucc) (q k.succ)) *
            (stateActionMatrix P πb (q (Fin.last i.1)) u' *
              tdError R ρ γ (q (Fin.last i.1)) u' Q)) =
          stateActionStationary P πb sa *
            ∑ q : Fin (i.1 + 1) → S × A,
              (if q 0 = sa then ∏ k : Fin i.1, targetKernelMatrix P πb c (q k.castSucc) (q k.succ)
               else 0) * (bellmanTargetOp P R πb ρ γ Q - Q) (q (Fin.last i.1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.mul_sum, sum_stateActionMatrix_tdError hP R hπb ρ γ Q]
      split_ifs <;> ring
    rw [hsum_u, iterate_mulVec_eq_prefix_sum_wc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hterm]
  rw [traceOp_def, Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun i ↦ γ ^ i * (stateActionStationary P πb sa *
      ((fun v ↦ targetKernelMatrix P πb c *ᵥ v)^[i] (bellmanTargetOp P R πb ρ γ Q - Q)) sa))]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Probabilistic expectation form of Proposition 5(3): the Bochner integral of `saUpdateOp`
under `probVecMeasure (windowStationary P πb n)` equals `asyncGenBellmanOp`. -/
theorem integral_probVecMeasure_windowStationary_saUpdateOp [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (R : S → A → ℝ)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    (c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ) (Q : S × A → ℝ) :
    ∫ y : Fin (n + 1) → S × A, saUpdateOp R c ρ γ n Q y
      ∂probVecMeasure (windowStationary P πb n)
        (isProbDist_windowStationary hP hπb hErg n).nonneg
        (isProbDist_windowStationary hP hπb hErg n).sum_eq_one =
      asyncGenBellmanOp P R πb c ρ γ n Q := by
  rw [integral_fintype Integrable.of_finite]
  simp_rw [probVecMeasure_real_singleton]
  exact sum_windowStationary_smul_saUpdateOp hP R hπb hErg c ρ γ n Q

end PropositionProperties

end Papers.arxiv_2106_12729

end
