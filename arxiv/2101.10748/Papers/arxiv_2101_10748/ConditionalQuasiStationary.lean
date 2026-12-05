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

public import Papers.arxiv_2101_10748.QuasiStationaryTime

/-!
# Proposition 5.1: Asymptotic Vanishing of Minimal CSQSTs and Joint Non-Vacuity

This module formalizes the concluding part of Section 5 (`\label{sec:conditional}`) of Manzo,
Quattropani, and Scoppola (2021):

1. **Proposition 5.1 (`\label{pr:last}`, Eq. (5.5), `doobSepTilt_zero_and_sup_tendsto_zero`,
   `prop_5_1_csqst_vanishes`)**: under **(HP 1)**–**(HP 3)**, for every sequence of target states
   $x_n \in \mathcal{X}^{(n)}$ with irreducible $[P^{(n)}]_{x_n}$, proves
   $\tilde{s}^{\tilde{\pi}}(0) \to 0$ (Eq. (5.10)), $\sup_{t \ge 0} \tilde{s}^{\tilde{\pi}}(t)
   \to 0$ (Eq. (5.9)), and $\mathbb{P}_{\pi^{(n)}}(\tau^{\pi^{(n)}}_{\star, x_n} = 0) \to 1$
   (Eq. (5.5)) both existentially (for an explicitly constructed minimal CSQST) and universally
   (for every sequence of minimal CSQSTs).
2. **Joint non-vacuity (`exists_fvtlSequence_and_minimalCSQST`)**: witnesses joint non-vacuity on
   the uniform random walk on `Fin (n + 3)` with $T(n) = \lfloor \sqrt{n} \rfloor + 1$ and $c = 3$
   across `FVTLSequence`, Theorem 2.1 (`theorem_2_1_fvtl`), Corollary 2.2
   (`corollary_2_2_pi_dot_gamma`), Theorem 2.3 (`theorem_2_3_gamma_bounds`), and Proposition 5.1
   (`prop_5_1_csqst_vanishes`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2101_10748

section Utils

private lemma sum_subtype_ne_eq {X : Type*} [Fintype X] [DecidableEq X]
    (x : X) (f : X → ℝ) (hx : f x = 0) :
    ∑ w : {u : X // u ≠ x}, f w.1 = ∑ w : X, f w := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun w : X ↦ w ≠ x))
    (fun w ↦ by simp) f, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : w = x <;> simp [hw, hx]

private lemma qsdProb_sum_compl {X : Type*} [Fintype X] [DecidableEq X]
    {P : Matrix X X ℝ} {x : X} [Nonempty {w : X // w ≠ x}]
    (hIrrSub : (submatrixCompl P x).IsIrreducible) :
    ∑ y : {w : X // w ≠ x}, qsdProb hIrrSub y.1 = 1 := by
  rw [sum_subtype_ne_eq x (qsdProb hIrrSub) (qsdProb_self hIrrSub), sum_qsdProb hIrrSub]

private lemma qsdProb_mul_step {X : Type*} [Fintype X] [DecidableEq X]
    {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (w : {v : X // v ≠ x}) :
    ∑ z : {v : X // v ≠ x}, qsdProb hIrrSub z.1 * P z.1 w.1 =
      perronEigenvalue P x * qsdProb hIrrSub w.1 := by
  rw [← qsdProb_left_eigen hIrrSub w.2, ← sum_subtype_ne_eq x
    (fun z : X ↦ qsdProb hIrrSub z * (if z ≠ x then P z w.1 else 0)) (by simp)]
  exact Finset.sum_congr rfl fun z _ ↦ by simp [z.2]

private lemma measurableSet_hittingTime_gt_pull {X Ω : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Ω] {Y : ℕ → Ω → X}
    (hY : ∀ t : ℕ, Measurable (fun ω ↦ Y t ω)) (x : X) (t : ℕ) :
    MeasurableSet {ω : Ω | (t : WithTop ℕ) < hittingTime x (fun s ↦ Y s ω)} :=
  (measurableSet_hittingTime_gt x t).preimage (Measurable.of_eval hY)

private lemma measurableSet_le_of_measTau {Ω : Type*} [MeasurableSpace Ω] {τStar : Ω → WithTop ℕ}
    (hτ : ∀ t : ℕ, MeasurableSet {ω | τStar ω = (t : WithTop ℕ)}) (t : ℕ) :
    MeasurableSet {ω : Ω | τStar ω ≤ (t : WithTop ℕ)} := by
  have heq : {ω : Ω | τStar ω ≤ (t : WithTop ℕ)} =
      ⋃ k ∈ Finset.Iic t, {ω : Ω | τStar ω = (k : WithTop ℕ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_iUnion, Finset.mem_Iic, exists_prop]
    constructor
    · intro h
      have hne : τStar ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top h
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
      refine ⟨k, ?_, hk.symm⟩
      rw [← hk] at h
      simpa using h
    · rintro ⟨k, hk, hEq⟩
      rw [hEq]
      simpa using hk
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun k _ ↦ hτ k

end Utils

section Proposition51AndNonVacuity

private lemma qsdProb_pow_submatrixCompl_left_eigen {X : Type*} [Fintype X] [DecidableEq X]
    {P : Matrix X X ℝ} {x : X} (hIrrSub : (submatrixCompl P x).IsIrreducible)
    (t : ℕ) (y : {w : X // w ≠ x}) :
    ∑ z : {w : X // w ≠ x}, qsdProb hIrrSub z.1 * ((submatrixCompl P x) ^ t) z y =
      (perronEigenvalue P x) ^ t * qsdProb hIrrSub y.1 := by
  induction t generalizing y with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ]; simp_rw [Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    have hstep (w : {v : X // v ≠ x}) : ∑ z : {v : X // v ≠ x},
        qsdProb hIrrSub z.1 * (((submatrixCompl P x) ^ t) z w * submatrixCompl P x w y) =
        ((perronEigenvalue P x) ^ t * qsdProb hIrrSub w.1) * P w.1 y.1 := by
      rw [← ih w, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [submatrixCompl_apply]; ring
    simp_rw [hstep, show ∀ w : {v : X // v ≠ x},
        (perronEigenvalue P x) ^ t * qsdProb hIrrSub w.1 * P w.1 y.1 =
          (perronEigenvalue P x) ^ t * (qsdProb hIrrSub w.1 * P w.1 y.1) from fun _ ↦ by ring,
      ← Finset.mul_sum, qsdProb_mul_step hIrrSub y, pow_succ]
    ring

namespace FVTLSequence

variable {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
variable (seq : FVTLSequence X)

private lemma pi_dot_gamma_pos_of_nonempty (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible)
    {n : ℕ} (hne : Nonempty {w : X n // w ≠ x n}) :
    0 < seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n) := by
  obtain ⟨w₀⟩ := hne
  rw [dotProduct, ← sum_subtype_ne_eq (x n)
    (fun w : X n ↦ seq.pi n w * rightEigenvecNorm (hIrrSub n) w) (by simp)]
  exact Finset.sum_pos' (fun w _ ↦ mul_nonneg (seq.pi_pos n w.1).le
    (rightEigenvecNorm_nonneg (hIrrSub n) w.1))
    ⟨w₀, Finset.mem_univ w₀,
      mul_pos (seq.pi_pos n w₀.1) (rightEigenvecNorm_pos (hIrrSub n) w₀.2)⟩

/-- **Proposition 5.1 (`\label{pr:last}`, Eqs. (5.9)–(5.19)), uniform-in-$t$ Doob separation
vanishing**: under **(HP 1)**–**(HP 3)**, for every target sequence $x_n \in \mathcal{X}^{(n)}$
with irreducible $[P^{(n)}]_{x_n}$, $\tilde{s}^{\tilde{\pi}}(0) \to 0$ (Eq. (5.10)) and
$\sup_{t \ge 0} \tilde{s}^{\tilde{\pi}}(t) \to 0$ (Eq. (5.9)). -/
theorem doobSepTilt_zero_and_sup_tendsto_zero (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible) :
    Tendsto (fun n ↦ doobSepTilt (hIrrSub n) (seq.pi n) 0) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ⨆ t : ℕ, doobSepTilt (hIrrSub n) (seq.pi n) t) atTop (𝓝 0) := by
  have hlamT := seq.lemma_3_9_perronEigenvalue_pow_T x hIrrSub
  have hdot := seq.corollary_2_2_pi_dot_gamma x hIrrSub
  have hrel : Tendsto seq.maxRelDiff atTop (𝓝 0) := seq.tendsto_maxRelDiff
  have hzero : Tendsto (fun n ↦ doobSepTilt (hIrrSub n) (seq.pi n) 0) atTop (𝓝 0) := by
    have hub_lim : Tendsto (fun n ↦
        1 - (perronEigenvalue (seq.P n) (x n)) ^ (seq.T n) /
          ((seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n)) * (1 + seq.maxRelDiff n)))
        atTop (𝓝 0) := by
      have hden : Tendsto (fun n ↦
          (seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n)) * (1 + seq.maxRelDiff n))
          atTop (𝓝 1) := by simpa using hdot.mul (hrel.const_add (1 : ℝ))
      simpa using (hlamT.div hden one_ne_zero).const_sub (1 : ℝ)
    refine squeeze_zero' ?_ ?_ hub_lim
    · filter_upwards [eventually_nonempty_compl_of_tendsto_card seq.hCard] with n hne
      exact doobSepTilt_nonneg (seq.hP n) (seq.hIrr n) (hIrrSub n)
        (fun z ↦ (seq.pi_pos n z).le) (seq.pi_dot_gamma_pos_of_nonempty x hIrrSub (hne (x n))) 0
    · filter_upwards [eventually_nonempty_compl_of_tendsto_card seq.hCard] with n hne
      have _ := hne (x n)
      have hdot_pos := seq.pi_dot_gamma_pos_of_nonempty x hIrrSub (hne (x n))
      have hlamT_pos : 0 < (perronEigenvalue (seq.P n) (x n)) ^ (seq.T n) := pow_pos
        (perronRoot_submatrixCompl_pos_and_lt_one (seq.hP n) (seq.hIrr n) (x n) (hIrrSub n)).1
        (seq.T n)
      have hrel1_pos : 0 < 1 + seq.maxRelDiff n := by linarith [seq.maxRelDiff_nonneg n]
      rw [doobSepTilt_zero_eq_qsd (hIrrSub n) hdot_pos]
      refine Finset.sup'_le _ _ fun y _ ↦ ?_
      have hle1 : (perronEigenvalue (seq.P n) (x n)) ^ (seq.T n) * qsdProb (hIrrSub n) y.1 ≤
          (1 + seq.maxRelDiff n) * seq.pi n y.1 := by
        rw [← qsdProb_pow_submatrixCompl_left_eigen (hIrrSub n) (seq.T n) y]
        calc ∑ z : {w : X n // w ≠ x n}, qsdProb (hIrrSub n) z.1 *
              ((submatrixCompl (seq.P n) (x n)) ^ (seq.T n)) z y
            ≤ ∑ z : {w : X n // w ≠ x n}, qsdProb (hIrrSub n) z.1 *
                ((1 + seq.maxRelDiff n) * seq.pi n y.1) :=
              Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
                ((submatrixCompl_pow_le_pow (seq.hP n) (x n) (seq.T n) z.2 y.2).trans
                  (seq.pow_T_bounds_of_maxRelDiff n z.1 y.1).2) (qsdProb_nonneg (hIrrSub n) z.1)
          _ = (1 + seq.maxRelDiff n) * seq.pi n y.1 := by
              rw [← Finset.sum_mul, qsdProb_sum_compl (hIrrSub n), one_mul]
      have hratio : (perronEigenvalue (seq.P n) (x n)) ^ (seq.T n) /
            ((seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n)) * (1 + seq.maxRelDiff n)) ≤
          seq.pi n y.1 /
            ((seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n)) * qsdProb (hIrrSub n) y.1) := by
        rw [div_le_div_iff₀ (mul_pos hdot_pos hrel1_pos)
          (mul_pos hdot_pos (qsdProb_pos (hIrrSub n) y.2))]
        nlinarith [hle1, hdot_pos]
      linarith
  refine ⟨hzero, squeeze_zero' ?_ ?_ hzero⟩
  · filter_upwards [eventually_nonempty_compl_of_tendsto_card seq.hCard] with n hne
    exact Real.iSup_nonneg fun t ↦ doobSepTilt_nonneg (seq.hP n) (seq.hIrr n) (hIrrSub n)
      (fun z ↦ (seq.pi_pos n z).le) (seq.pi_dot_gamma_pos_of_nonempty x hIrrSub (hne (x n))) t
  · filter_upwards [eventually_nonempty_compl_of_tendsto_card seq.hCard] with n hne
    exact ciSup_le fun t ↦ doobSepTilt_le_zero (seq.hP n) (seq.hIrr n) (hIrrSub n)
      (seq.pi_dot_gamma_pos_of_nonempty x hIrrSub (hne (x n))) t

private lemma prop_5_1_csqst_vanishes_of_minimal.{u, w} {X : ℕ → Type u} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)] (seq : FVTLSequence X)
    [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSingletonClass (X n)]
    (x : ∀ n, X n) (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible)
    {Ω : ℕ → Type w} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Y : ∀ n, ℕ → Ω n → X n) (τStar : ∀ n, Ω n → WithTop ℕ)
    (hmin : ∀ n, IsMinimalCSQST (seq.P n) (seq.pi n) (μ n) (Y n) (x n) (hIrrSub n) (τStar n)) :
    Tendsto (fun n ↦ (μ n).real {ω | csqstStopped (Y n) (x n) (τStar n) ω = 0})
      atTop (𝓝 1) := by
  obtain ⟨hzero, _⟩ := seq.doobSepTilt_zero_and_sup_tendsto_zero x hIrrSub
  have hdot := seq.corollary_2_2_pi_dot_gamma x hIrrSub
  have hpi_x_zero : Tendsto (fun n ↦ seq.pi n (x n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ (seq.pi_pos n (x n)).le) ?_ seq.hp2
    filter_upwards [seq.hT.eventually_ge_atTop 1] with n hT1
    have hπ_le : seq.pi n (x n) ≤ piMax (seq.pi n) :=
      Finset.le_sup' (seq.pi n) (Finset.mem_univ (x n))
    rw [pi_def] at hπ_le ⊢
    exact hπ_le.trans (le_mul_of_one_le_left ((seq.pi_pos n (x n)).le.trans hπ_le)
      (Nat.one_le_cast.mpr hT1))
  have hsurv0 : (fun n ↦ survivalProb (seq.P n) (x n) (seq.pi n) 0) =
      fun n ↦ 1 - seq.pi n (x n) := by
    ext n; simp only [survivalProb_def]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (x n)), survivalProbVec_self, mul_zero,
      add_zero, Finset.sum_congr rfl fun z hz ↦ by
        rw [survivalProbVec_zero_of_ne _ (Finset.mem_erase.mp hz).1, mul_one]]
    have htot := (seq.isProbDist_pi n).sum_eq_one
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (x n))] at htot; linarith
  have htail_zero : Tendsto (fun n ↦
      (μ n).real {ω | ((0 : ℕ) : WithTop ℕ) < csqstStopped (Y n) (x n) (τStar n) ω})
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ survivalProb (seq.P n) (x n) (seq.pi n) 0) atTop (𝓝 1) := by
      rw [hsurv0]; simpa using hpi_x_zero.const_sub (1 : ℝ)
    have h2 : Tendsto (fun n ↦ (perronEigenvalue (seq.P n) (x n)) ^ 0 *
        (seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n)) *
        (1 - doobSepTilt (hIrrSub n) (seq.pi n) 0)) atTop (𝓝 1) := by
      simp only [pow_zero, one_mul]; simpa using hdot.mul (hzero.const_sub (1 : ℝ))
    have h12 : Tendsto (fun n ↦ survivalProb (seq.P n) (x n) (seq.pi n) 0 -
        ((perronEigenvalue (seq.P n) (x n)) ^ 0 *
          (seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n)) *
          (1 - doobSepTilt (hIrrSub n) (seq.pi n) 0))) atTop (𝓝 0) := by
      simpa using h1.sub h2
    refine h12.congr fun n ↦ ?_
    linarith [csqst_representation_formula (hmin n) 0]
  have heq_prob (n : ℕ) : (μ n).real {ω | csqstStopped (Y n) (x n) (τStar n) ω = 0} =
      1 - (μ n).real {ω | ((0 : ℕ) : WithTop ℕ) < csqstStopped (Y n) (x n) (τStar n) ω} := by
    have hmeas_gt : MeasurableSet
        {ω : Ω n | ((0 : ℕ) : WithTop ℕ) < csqstStopped (Y n) (x n) (τStar n) ω} := by
      rw [show {ω : Ω n | ((0 : ℕ) : WithTop ℕ) < csqstStopped (Y n) (x n) (τStar n) ω} =
          {ω : Ω n | (τStar n ω ≤ ((0 : ℕ) : WithTop ℕ))}ᶜ ∩
            {ω : Ω n | ((0 : ℕ) : WithTop ℕ) < hittingTime (x n) (fun s ↦ Y n s ω)} by
        ext ω; simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_le,
          csqstStopped_def, lt_min_iff, and_comm]]
      exact (measurableSet_le_of_measTau (hmin n).1.measTau 0).compl.inter
        (measurableSet_hittingTime_gt_pull (hmin n).1.measPath (x n) 0)
    rw [show {ω : Ω n | csqstStopped (Y n) (x n) (τStar n) ω = 0} =
        {ω : Ω n | ((0 : ℕ) : WithTop ℕ) < csqstStopped (Y n) (x n) (τStar n) ω}ᶜ by
      ext ω; simp only [Set.mem_ofPred_eq, mem_compl_iff, not_lt, Nat.cast_zero]
      exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (bot_le : (0 : WithTop ℕ) ≤ _)⟩,
      probReal_compl_eq_one_sub hmeas_gt]
  simp_rw [heq_prob]
  simpa using htail_zero.const_sub (1 : ℝ)

/-- **Proposition 5.1 (`\label{pr:last}`, Eq. (5.5); proof Eqs. (5.6)–(5.20),
`fvtl_arxiv_26012021.tex` lines 1351–1409)**: under **(HP 1)**–**(HP 3)**, for every sequence of
target states $x_n \in \mathcal{X}^{(n)}$ with irreducible $[P^{(n)}]_{x_n}$:
1. $\tilde{s}^{\tilde{\pi}}(0) \to 0$ (Eq. (5.10));
2. $\sup_{t \ge 0} \tilde{s}^{\tilde{\pi}}(t) \to 0$ (Eq. (5.9));
3. there exists a sequence of minimal CSQSTs $\tau^{\pi^{(n)}}_{\star, x_n}$ for
   $(P^{(n)}, \pi^{(n)})$ satisfying $\mathbb{P}_{\pi^{(n)}}(\tau^{\pi^{(n)}}_{\star, x_n} = 0)
   \to 1$ (Eq. (5.5));
4. for **every** sequence of minimal CSQSTs $\tau^{\pi^{(n)}}_{\star, x_n}$,
   $\mathbb{P}_{\pi^{(n)}}(\tau^{\pi^{(n)}}_{\star, x_n} = 0) \to 1$ (Eqs. (5.6)–(5.8)). -/
theorem prop_5_1_csqst_vanishes.{u, v} {X : ℕ → Type u} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)] (seq : FVTLSequence X)
    [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSingletonClass (X n)]
    (x : ∀ n, X n) (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible) :
    Tendsto (fun n ↦ doobSepTilt (hIrrSub n) (seq.pi n) 0) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ⨆ t : ℕ, doobSepTilt (hIrrSub n) (seq.pi n) t) atTop (𝓝 0) ∧
    (∃ (Ω : ℕ → Type u) (_ : ∀ n, MeasurableSpace (Ω n))
      (μ : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (μ n))
      (Y : ∀ n, ℕ → Ω n → X n) (τStar : ∀ n, Ω n → WithTop ℕ),
      (∀ n, (μ n).map (fun ω t ↦ Y n t ω) = mcLaw (seq.hP n) (seq.isProbDist_pi n)) ∧
      (∀ n, IsMinimalCSQST (seq.P n) (seq.pi n) (μ n) (Y n) (x n) (hIrrSub n) (τStar n)) ∧
      Tendsto (fun n ↦ (μ n).real {ω | csqstStopped (Y n) (x n) (τStar n) ω = 0})
        atTop (𝓝 1)) ∧
    (∀ (Ω : ℕ → Type v) (_ : ∀ n, MeasurableSpace (Ω n))
      (μ : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (μ n))
      (Y : ∀ n, ℕ → Ω n → X n) (τStar : ∀ n, Ω n → WithTop ℕ),
      (∀ n, IsMinimalCSQST (seq.P n) (seq.pi n) (μ n) (Y n) (x n) (hIrrSub n) (τStar n)) →
      Tendsto (fun n ↦ (μ n).real {ω | csqstStopped (Y n) (x n) (τStar n) ω = 0})
        atTop (𝓝 1)) := by
  obtain ⟨hzero, hsup⟩ := seq.doobSepTilt_zero_and_sup_tendsto_zero x hIrrSub
  have hex_n : ∀ n : ℕ, ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (Y : ℕ → Ω → X n) (τStar : Ω → WithTop ℕ),
      μ.map (fun ω t ↦ Y t ω) = mcLaw (seq.hP n) (seq.isProbDist_pi n) ∧
      IsMinimalCSQST (seq.P n) (seq.pi n) μ Y (x n) (hIrrSub n) τStar := by
    intro n
    by_cases hlt : seq.pi n (x n) < 1
    · exact exists_minimalCSQST (seq.hP n) (seq.hIrr n) (x n) (hIrrSub n)
        (seq.isProbDist_pi n) hlt
    · have hpi1 : seq.pi n (x n) = 1 :=
        le_antisymm ((seq.isProbDist_pi n).le_one (x n)) (not_lt.mp hlt)
      have hnot_ne (y : X n) : y = x n := by_contra fun hy ↦ by
        have hle1 : seq.pi n (x n) + seq.pi n y ≤ ∑ w : X n, seq.pi n w := by
          rw [← Finset.sum_pair (Ne.symm hy)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun w _ _ ↦ (seq.pi_pos n w).le
        rw [(seq.isProbDist_pi n).sum_eq_one, hpi1] at hle1; linarith [seq.pi_pos n y]
      refine ⟨ℕ → X n, inferInstance, mcLaw (seq.hP n) (seq.isProbDist_pi n), inferInstance,
        fun t ω ↦ ω t, fun _ ↦ ⊤, Measure.map_id,
        ⟨⟨fun t ↦ by simp, fun t ↦ measurable_pi_apply t,
          fun t y hy ↦ absurd (hnot_ne y) hy, fun {u t} _ ↦ by simp,
          fun t ↦ mcLaw_real_hittingTime_gt_eq_survivalProb (seq.hP n)
            (seq.isProbDist_pi n) (x n) t⟩, fun t ↦ ?_⟩⟩
      rw [show {ω : ℕ → X n | (⊤ : WithTop ℕ) ≤ (t : WithTop ℕ) ∧
          (t : WithTop ℕ) < hittingTime (x n) (fun s ↦ ω s)} = ∅ by ext; simp,
        measureReal_empty]
      simp only [dotProduct]
      rw [Finset.sum_eq_zero fun w _ ↦ by
        rw [hnot_ne w, rightEigenvecNorm_self, mul_zero], mul_zero, zero_mul]
  choose Ω instM μ instP Y τStar hlaw hmin using hex_n
  exact ⟨hzero, hsup,
    ⟨Ω, instM, μ, instP, Y, τStar, hlaw, hmin,
      seq.prop_5_1_csqst_vanishes_of_minimal x hIrrSub μ Y τStar hmin⟩,
    fun Ω' _ μ' _ Y' τStar' hmin' ↦
      seq.prop_5_1_csqst_vanishes_of_minimal x hIrrSub μ' Y' τStar' hmin'⟩

end FVTLSequence

/-- **Joint non-vacuity witness**: the uniform random walk on `Fin (n + 3)` with mixing window
$T(n) = \lfloor\sqrt{n}\rfloor + 1$ and exponent $c = 3$ simultaneously satisfies `FVTLSequence`,
Theorem 2.1 (`theorem_2_1_fvtl`), Corollary 2.2 (`corollary_2_2_pi_dot_gamma`), Theorem 2.3
(`theorem_2_3_gamma_bounds`), and Proposition 5.1 (`prop_5_1_csqst_vanishes`). -/
theorem exists_fvtlSequence_and_minimalCSQST :
    ∃ (seq : FVTLSequence (fun n ↦ Fin (n + 3)))
      (x y : ∀ n, Fin (n + 3)) (_hy : ∀ n, y n ≠ x n)
      (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible),
      (Tendsto (fun n ↦ ⨆ t : ℕ, |survivalProb (seq.P n) (x n) (seq.pi n) t /
        (perronEigenvalue (seq.P n) (x n)) ^ t - 1|) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ perronEigenvalue (seq.P n) (x n) /
        (1 - seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n))) atTop (𝓝 1)) ∧
      Tendsto (fun n ↦ seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n)) atTop (𝓝 1) ∧
      (∀ {ε : ℝ}, 0 < ε →
        (∀ᶠ n in atTop, ∀ (z : Fin (n + 3)) (_hz : z ≠ x n),
          rightEigenvecNorm (hIrrSub n) z ≤ 1 + ε) ∧
        (∀ᶠ n in atTop,
          max 0 (1 - expectedLocalTime (seq.P n) (Pi.single (y n) (1 : ℝ)) (seq.T n) (x n)) -
            ε ≤ rightEigenvecNorm (hIrrSub n) (y n))) ∧
      (Tendsto (fun n ↦ doobSepTilt (hIrrSub n) (seq.pi n) 0) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ⨆ t : ℕ, doobSepTilt (hIrrSub n) (seq.pi n) t) atTop (𝓝 0) ∧
      ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
        (μ : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (μ n))
        (Y : ∀ n, ℕ → Ω n → Fin (n + 3)) (τStar : ∀ n, Ω n → WithTop ℕ),
        (∀ n, (μ n).map (fun ω t ↦ Y n t ω) = mcLaw (seq.hP n) (seq.isProbDist_pi n)) ∧
        (∀ n, IsMinimalCSQST (seq.P n) (seq.pi n) (μ n) (Y n) (x n) (hIrrSub n) (τStar n)) ∧
        Tendsto (fun n ↦ (μ n).real {ω | csqstStopped (Y n) (x n) (τStar n) ω = 0})
          atTop (𝓝 1)) := by
  let X : ℕ → Type := fun n ↦ Fin (n + 3)
  let P : ∀ n, Matrix (X n) (X n) ℝ := fun n ↦ Matrix.of fun _ _ ↦ (1 : ℝ) / ((n + 3 : ℕ) : ℝ)
  let π : ∀ n, X n → ℝ := fun n _ ↦ (1 : ℝ) / ((n + 3 : ℕ) : ℝ)
  have h1 (n : ℕ) : ((n : ℝ) + 3) * (((n : ℝ) + 3)⁻¹ * ((n : ℝ) + 3)⁻¹) = ((n : ℝ) + 3)⁻¹ := by
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hP : ∀ n, P n ∈ Matrix.rowStochastic ℝ (X n) := fun n ↦
    ⟨fun _ _ ↦ by dsimp [P]; positivity, by
      ext i; simpa [X, P, Matrix.mulVec, dotProduct] using
        mul_inv_cancel₀ (by positivity : (n : ℝ) + 3 ≠ 0)⟩
  have hIrr : ∀ n, (P n).IsIrreducible := fun n ↦
    ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic (P n)).mp
      ⟨(hP n).1, 1, zero_lt_one, fun _ _ ↦ by rw [pow_one]; dsimp [P]; positivity⟩).1
  let hUni : ∀ n, (P n).IsUnichain := fun n ↦
    (hIrr n).isUnichain ((isStochasticMatrix_iff_mem_rowStochastic (M := P n)).mpr (hP n))
  have hstat_eq (n : ℕ) : (hUni n).stationary = π n :=
    ((hUni n).eq_stationary
      ⟨fun _ ↦ by dsimp [π]; positivity, by
        simpa [X, π] using mul_inv_cancel₀ (by positivity : (n : ℝ) + 3 ≠ 0)⟩
      (by ext j; simpa [X, Matrix.vecMul, dotProduct, P, π] using h1 n)).symm
  have hP_pow (n k : ℕ) (i j : X n) : (P n ^ (k + 1)) i j = (1 : ℝ) / ((n + 3 : ℕ) : ℝ) := by
    induction k generalizing i j with
    | zero => simp [P]
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply,
        Finset.sum_congr rfl fun l _ ↦ by rw [ih i l]]
      dsimp [P]
      rw [Finset.sum_const, Finset.card_univ,
        show Fintype.card (X n) = n + 3 from Fintype.card_fin _, nsmul_eq_mul, one_div]
      simpa [Nat.cast_add] using h1 n
  have hmaxDiff (n : ℕ) : maxEntryDiff (P n) ((hUni n).stationary) (Nat.sqrt n + 1) = 0 := by
    rw [hstat_eq n, maxEntryDiff_def]
    simp_rw [show ∀ p : X n × X n, |(P n ^ (Nat.sqrt n + 1)) p.1 p.2 - π n p.2| = 0 from
      fun p ↦ by rw [hP_pow n (Nat.sqrt n) p.1 p.2]; simp [π]]
    exact Finset.sup'_const Finset.univ_nonempty 0
  have hpiMax (n : ℕ) : piMax ((hUni n).stationary) = (1 : ℝ) / ((n + 3 : ℕ) : ℝ) := by
    rw [hstat_eq n, piMax_def]; exact Finset.sup'_const Finset.univ_nonempty _
  have hpiMin (n : ℕ) : piMin ((hUni n).stationary) = (1 : ℝ) / ((n + 3 : ℕ) : ℝ) := by
    rw [hstat_eq n, piMin_def]; exact Finset.inf'_const Finset.univ_nonempty _
  let seq : FVTLSequence X :=
    { P := P, hP := hP, hIrr := hIrr
      hCard := by
        rw [show (fun n ↦ (Fintype.card (X n) : ℝ)) = fun n : ℕ ↦ (n : ℝ) + 3 by ext n; simp [X]]
        exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      c := 3, hc := by norm_num, T := fun n ↦ Nat.sqrt n + 1
      hT := tendsto_atTop_atTop.mpr fun b ↦ ⟨b * b,
        fun a ha ↦ (Nat.le_sqrt.mpr ha).trans (Nat.le_succ _)⟩
      hp1 := by
        rw [show (fun n ↦ (Fintype.card (X n) : ℝ) ^ (3 : ℝ) *
            maxEntryDiff (P n) ((hUni n).stationary) (Nat.sqrt n + 1)) = fun _ ↦ 0 by
          ext n; rw [hmaxDiff n, mul_zero]]
        exact tendsto_const_nhds
      hp2 := by
        have hsqrt_top : Tendsto Nat.sqrt atTop atTop :=
          tendsto_atTop_atTop.mpr fun b ↦ ⟨b * b, fun a ha ↦ Nat.le_sqrt.mpr ha⟩
        have hlim : Tendsto (fun n ↦ (2 : ℝ) * ((Nat.sqrt n : ℝ))⁻¹) atTop (𝓝 0) := by
          have hconst : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
          have hinv : Tendsto (fun n : ℕ ↦ ((Nat.sqrt n : ℝ))⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hsqrt_top)
          simpa using hconst.mul hinv
        refine squeeze_zero' (Eventually.of_forall fun n ↦ by rw [hpiMax n]; positivity) ?_ hlim
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [hpiMax n]
        have hs1 : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn
        have hs_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) := Nat.cast_pos.mpr hs1
        have hnum : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
          exact_mod_cast (by omega : Nat.sqrt n + 1 ≤ 2 * Nat.sqrt n)
        have hden : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.sqrt_le n).trans (by omega : n ≤ n + 3)
        calc ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((n + 3 : ℕ) : ℝ))
            = ((Nat.sqrt n + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ) := by rw [mul_one_div]
          _ ≤ (2 * (Nat.sqrt n : ℝ)) / ((Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ)) :=
              div_le_div₀ (by positivity) hnum (mul_pos hs_pos hs_pos) hden
          _ = (2 : ℝ) * ((Nat.sqrt n : ℝ))⁻¹ := by field_simp [hs_pos.ne']
      hp3 := by
        rw [show (fun n ↦ (Fintype.card (X n) : ℝ) ^ 2 * piMin ((hUni n).stationary)) =
            fun n : ℕ ↦ (n : ℝ) + 3 by
          ext n; rw [hpiMin n]; simp only [X, Fintype.card_fin]; push_cast
          field_simp [(Nat.cast_pos.mpr (by omega : 0 < n + 3)).ne']]
        exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds }
  let x : ∀ n, Fin (n + 3) := fun _ ↦ 0
  let y : ∀ n, Fin (n + 3) := fun _ ↦ 1
  have hy : ∀ n, y n ≠ x n := fun n ↦ by simp [x, y]
  have hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible := fun n ↦
    ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp ⟨fun i j ↦ by
      rw [submatrixCompl_apply]; dsimp [seq, P]; positivity, 1, zero_lt_one, fun i j ↦ by
      rw [pow_one, submatrixCompl_apply]; dsimp [seq, P]; positivity⟩).1
  obtain ⟨h50, h5s, h5e, _⟩ := seq.prop_5_1_csqst_vanishes.{0, 0} x hIrrSub
  exact ⟨seq, x, y, hy, hIrrSub, seq.theorem_2_1_fvtl x hIrrSub,
    seq.corollary_2_2_pi_dot_gamma x hIrrSub,
    fun hε ↦ seq.theorem_2_3_gamma_bounds x y hy hIrrSub hε, h50, h5s, h5e⟩

end Proposition51AndNonVacuity

end Papers.arxiv_2101_10748
