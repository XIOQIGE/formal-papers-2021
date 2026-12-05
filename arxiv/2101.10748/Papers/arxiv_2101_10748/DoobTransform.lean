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

public import Papers.arxiv_2101_10748.FirstVisitTime

/-!
# Doob's $h$-Transform Bounds and Cooper–Frieze Eigenvalue Comparison

This module formalizes Section 2 (`Corollary 2.2`, `Theorem 2.3`, and the Section 2.2
Cooper–Frieze eigenvalue comparison, `Theorem 2.5`) and Section 4 (`\label{sec:doob}`:
`Lemma 4.1` and `Lemma 4.2`) of Manzo, Quattropani, and Scoppola (2021):

1. **Survival and local-time helper bounds (`survivalProbVec_sub_succ_le_pow`,
   `survivalProbVec_compl_le_expectedLocalTime`)**: establishes the one-step survival drop bound
   $\mathbb{P}_y(\tau_x > T - 1) - \mathbb{P}_y(\tau_x > T) \le (P^T)(y, x)$ and the
   Markov-inequality bound $\mathbb{P}_y(\tau_x \le T - 1) \le \mathbb{E}_y[\zeta_T(x)]$.
2. **Corollary 2.2 (`\label{co:pidotgamma}`, Eq. (2.6))**: proves
   $\sum_{y \in \mathcal{X}^{(n)} \setminus \{x_n\}} \pi^{(n)}(y) \gamma_{x_n}(y) \to 1$
   (in both full dot-product form `corollary_2_2_pi_dot_gamma` and complement-sum form
   `corollary_2_2_pi_dot_gamma_sum`).
3. **Lemma 4.1 (`\label{le:ub-gamma}`, Eq. (4.4)), Lemma 4.2 (`\label{le:lb-gamma}`, Eq. (4.13)),
   and Theorem 2.3 (`\label{th:gamma}`)**: establishes the uniform entrywise upper bound
   $\gamma_{x_n}(y) \le 1 + \varepsilon$ (and $\limsup_{n \to \infty} \max_{y \ne x_n}
   \gamma_{x_n}(y) \le 1$) and both the uniform-in-$y$ and sequence local-time lower bounds
   $\gamma_{x_n}(y) \ge 1 - \varepsilon - \mathbb{E}_y[\zeta_{T(n)}(x_n)]$ (hence
   $\gamma_{x_n}(y) \gtrsim [1 - \mathbb{E}_y[\zeta_{T(n)}(x_n)]]_+$).
4. **Section 2.2 (`\label{sec:CF}`), Theorem 2.5 (`\label{fvtl-cf}`, Eqs. (2.7)–(2.8),
   `fvtl_arxiv_26012021.tex:884-899`) — Cooper–Frieze Comparison**: defines Cooper and Frieze's
   eigenvalue parameters $\tilde{\lambda}_x = (1 + \pi(x)/R_T(x))^{-1}$ and
   $\tilde{\lambda}_x^{\mathrm{corr}} = (1 + \pi(x)/(R_T(x)(1 + \delta)))^{-1}$ and proves
   $\tilde{\lambda}_{x_n} / (1 - \pi^{(n)}(x_n)/R_{T(n)}(x_n)) \to 1$,
   $\lambda_{x_n} / \tilde{\lambda}_{x_n} \to 1$, and
   $\lambda_{x_n} / \tilde{\lambda}_{x_n}^{\mathrm{corr}} \to 1$ for any $\delta_n = O(T_n
   \pi_n(x_n))$ (or more generally $1 + \delta_n \to 1$).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2101_10748

section SurvivalAndLocalTimeBounds

universe u
variable {X : Type u} [Fintype X] [DecidableEq X]

private lemma sum_subtype_ne_eq (x : X) (f : X → ℝ) (hx : f x = 0) :
    ∑ w : {u : X // u ≠ x}, f w.1 = ∑ w : X, f w := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun w : X ↦ w ≠ x))
    (fun w ↦ by simp) f, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : w = x <;> simp [hw, hx]

private lemma isProbDist_single (y : X) : IsProbDist (Pi.single y (1 : ℝ)) := by
  refine ⟨fun w ↦ ?_, by simp⟩
  by_cases h : w = y <;> simp [h]

/-- One-step survival drop bound: for $T \ge 1$,
$\mathbb{P}_y(\tau_x > T - 1) - \mathbb{P}_y(\tau_x > T) \le (P^T)(y, x)$. -/
theorem survivalProbVec_sub_succ_le_pow {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (x y : X) {T : ℕ} (hT : 1 ≤ T) :
    survivalProbVec P x (T - 1) y - survivalProbVec P x T y ≤ (P ^ T) y x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  simp only [Nat.succ_sub_one]
  by_cases hy : y = x
  · simp [hy, (pow_mem hP (k + 1)).1]
  · rw [survivalProbVec_of_ne P hy, survivalProbVec_of_ne P hy, pow_succ]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    have hterm (z : {u : X // u ≠ x}) :
        ((submatrixCompl P x) ^ k) ⟨y, hy⟩ z -
          ∑ w : {u : X // u ≠ x}, ((submatrixCompl P x) ^ k) ⟨y, hy⟩ z * submatrixCompl P x z w =
        ((submatrixCompl P x) ^ k) ⟨y, hy⟩ z * P z.1 x := by
      rw [← Finset.mul_sum]
      have hrow := congrFun hP.2 z.1
      simp only [Matrix.mulVec, dotProduct, mul_one, Pi.one_apply] at hrow
      have hsplit : ∑ w : {u : X // u ≠ x}, submatrixCompl P x z w + P z.1 x = 1 := by
        have hsub : ∑ w : {u : X // u ≠ x}, submatrixCompl P x z w =
            ∑ w : X, if w ≠ x then P z.1 w else 0 := by
          rw [← sum_subtype_ne_eq x (fun w : X ↦ if w ≠ x then P z.1 w else 0) (by simp)]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp [w.2, submatrixCompl_apply]
        have hsum_eq : ∑ w : X, (if w ≠ x then P z.1 w else 0) =
            ∑ w ∈ Finset.univ.erase x, P z.1 w := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),
            ite_eq_right (not_not.mpr rfl), add_zero]
          exact Finset.sum_congr rfl fun w hw ↦ ite_eq_left (Finset.mem_erase.mp hw).1
        rw [hsub, hsum_eq, Finset.sum_erase_add _ _ (Finset.mem_univ x)]
        exact hrow
      calc ((submatrixCompl P x) ^ k) ⟨y, hy⟩ z -
            ((submatrixCompl P x) ^ k) ⟨y, hy⟩ z * ∑ w : {u : X // u ≠ x}, submatrixCompl P x z w
          = ((submatrixCompl P x) ^ k) ⟨y, hy⟩ z *
              (1 - ∑ w : {u : X // u ≠ x}, submatrixCompl P x z w) := by ring
        _ = ((submatrixCompl P x) ^ k) ⟨y, hy⟩ z * P z.1 x := by rw [← hsplit]; ring
    simp_rw [hterm]
    calc ∑ z : {u : X // u ≠ x}, ((submatrixCompl P x) ^ k) ⟨y, hy⟩ z * P z.1 x
        ≤ ∑ z : {u : X // u ≠ x}, (P ^ k) y z.1 * P z.1 x :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right
            (submatrixCompl_pow_le_pow hP x k hy z.2) (hP.1 z.1 x)
      _ ≤ ∑ z : X, (P ^ k) y z * P z x := by
          rw [← Finset.sum_subtype (Finset.univ.erase x) (fun w ↦ by simp)
            (fun z : X ↦ (P ^ k) y z * P z x)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun z _ _ ↦ mul_nonneg ((pow_mem hP k).1 y z) (hP.1 z x)

/-- Markov-inequality upper bound on hitting $x$ within time $T - 1$ (for $T \ge 1$):
$1 - \mathbb{P}_y(\tau_x > T - 1) = \mathbb{P}_y(\tau_x \le T - 1) \le \mathbb{E}_y[\zeta_T(x)]$. -/
theorem survivalProbVec_compl_le_expectedLocalTime
    {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X) (x y : X) {T : ℕ} (hT : 1 ≤ T) :
    1 - survivalProbVec P x (T - 1) y ≤ expectedLocalTime P (Pi.single y (1 : ℝ)) T x := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hy : IsProbDist (Pi.single y (1 : ℝ)) := isProbDist_single y
  let μ := mcLaw hP hy
  let E : Set (ℕ → X) := {ω | hittingTime x ω ≤ ((T - 1 : ℕ) : WithTop ℕ)}
  have hEc : Eᶜ = {ω | ((T - 1 : ℕ) : WithTop ℕ) < hittingTime x ω} := by
    ext ω; simp [E]
  have hE_meas : MeasurableSet E := by
    have : E = {ω | ((T - 1 : ℕ) : WithTop ℕ) < hittingTime x ω}ᶜ := by
      ext ω; simp [E]
    rw [this]
    exact (measurableSet_hittingTime_gt x (T - 1)).compl
  have hprob_E : μ.real E = 1 - survivalProbVec P x (T - 1) y := by
    have h1 : μ.real E + μ.real Eᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hE_meas]
      simp
    rw [hEc, mcLaw_real_hittingTime_gt_eq_survivalProb hP hy x (T - 1)] at h1
    have hsurv :
        survivalProb P x (Pi.single y (1 : ℝ)) (T - 1) = survivalProbVec P x (T - 1) y := by
      simp [survivalProb_def, Pi.single_apply]
    linarith
  have hle_on : ∀ ω ∈ E, (1 : ℝ) ≤ (localTime x T ω : ℝ) := by
    intro ω hω
    have hnot : ¬ (((T - 1 : ℕ) : WithTop ℕ) < hittingTime x ω) := not_lt.mpr hω
    rw [hittingTime_gt_iff_forall_le] at hnot
    push Not at hnot
    obtain ⟨k, hkT, hkx⟩ := hnot
    have h1 : 1 ≤ localTime x T ω := by
      rw [localTime_def, ← Finset.card_filter]
      have hk_mem : k ∈ (Finset.range T).filter (fun s ↦ ω s = x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkx⟩
      exact Finset.card_pos.mpr ⟨k, hk_mem⟩
    exact Nat.one_le_cast.mpr h1
  have hmeas_lt : Measurable (fun ω : ℕ → X ↦ (localTime x T ω : ℝ)) := by
    have heq : (fun ω : ℕ → X ↦ (localTime x T ω : ℝ)) =
        fun ω ↦ ∑ s ∈ Finset.range T, if ω s = x then (1 : ℝ) else 0 := by
      ext ω
      simp [localTime_def]
    rw [heq]
    refine Finset.measurable_sum _ fun s _ ↦ ?_
    exact Measurable.ite ((measurableSet_singleton x).preimage (measurable_pi_apply s))
      measurable_const measurable_const
  have hbdd : ∀ ω, ‖(localTime x T ω : ℝ)‖ ≤ (T : ℝ) := by
    intro ω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hcard : localTime x T ω ≤ T := by
      rw [localTime_def, ← Finset.card_filter]
      calc ((Finset.range T).filter (fun s ↦ ω s = x)).card
          ≤ (Finset.range T).card := Finset.card_filter_le _ _
        _ = T := Finset.card_range T
    exact_mod_cast hcard
  have hint : Integrable (fun ω : ℕ → X ↦ (localTime x T ω : ℝ)) μ :=
    Integrable.of_bound hmeas_lt.aestronglyMeasurable T (ae_of_all _ hbdd)
  have hset_le : μ.real E ≤ ∫ ω in E, (localTime x T ω : ℝ) ∂μ := by
    have h1 : ∫ ω in E, (1 : ℝ) ∂μ = μ.real E := by simp [Measure.real]
    rw [← h1]
    exact setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn hE_meas hle_on
  have htot_le : ∫ ω in E, (localTime x T ω : ℝ) ∂μ ≤
      ∫ ω, (localTime x T ω : ℝ) ∂μ :=
    setIntegral_le_integral hint (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
  rw [← hprob_E, ← expectedLocalTime_eq_integral hP hy T x]
  exact hset_le.trans htot_le

end SurvivalAndLocalTimeBounds

section DoobEigenvectorAndComparison

private lemma tendsto_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ℕ → ι → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (fun n ↦ f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ s.sup' hs (f n)) atTop (𝓝 (s.sup' hs g)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s' ha ih =>
    rcases s'.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · have hmax (h : ι → ℝ) :
          (insert a s').sup' (Finset.insert_nonempty a s') h = h a ⊔ s'.sup' hs' h := by
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le _ _ fun i hi ↦ ?_
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact le_sup_left
          · exact (Finset.le_sup' h hi').trans le_sup_right
        · exact sup_le (Finset.le_sup' h (Finset.mem_insert_self a s'))
            (Finset.sup'_le _ _ fun i hi ↦ Finset.le_sup' h (Finset.mem_insert_of_mem hi))
      simp_rw [hmax]
      exact (hf a (Finset.mem_insert_self a s')).max
        (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Cooper and Frieze's eigenvalue parameter $\tilde{\lambda}_x := (1 + \pi(x)/R_T(x))^{-1}$
(Section 2.2, `\label{sec:CF}`, Theorem 2.5 `\label{fvtl-cf}`, Eqs. (2.7)–(2.8),
`fvtl_arxiv_26012021.tex:884-899`). -/
@[expose] noncomputable def cooperFriezeEigenvalue {Y : Type*} [Fintype Y] [DecidableEq Y]
    (P : Matrix Y Y ℝ) (π : Y → ℝ) (T : ℕ) (x : Y) : ℝ :=
  (1 + π x / expectedReturns P T x)⁻¹

theorem cooperFriezeEigenvalue_def {Y : Type*} [Fintype Y] [DecidableEq Y]
    (P : Matrix Y Y ℝ) (π : Y → ℝ) (T : ℕ) (x : Y) :
    cooperFriezeEigenvalue P π T x = (1 + π x / expectedReturns P T x)⁻¹ := rfl

/-- Cooper and Frieze's eigenvalue parameter with multiplicative correction
$\tilde{\lambda}_x^{\mathrm{corr}} := \bigl(1 + \frac{\pi(x)}{R_T(x)(1 + \delta)}\bigr)^{-1}$
(Section 2.2, `\label{sec:CF}`, Theorem 2.5 `\label{fvtl-cf}`, Eqs. (2.7)–(2.8),
`fvtl_arxiv_26012021.tex:884-899`). -/
@[expose] noncomputable def cooperFriezeEigenvalueWithCorrection {Y : Type*} [Fintype Y]
    [DecidableEq Y] (P : Matrix Y Y ℝ) (π : Y → ℝ) (T : ℕ) (x : Y) (δ : ℝ) : ℝ :=
  (1 + π x / (expectedReturns P T x * (1 + δ)))⁻¹

theorem cooperFriezeEigenvalueWithCorrection_def {Y : Type*} [Fintype Y] [DecidableEq Y]
    (P : Matrix Y Y ℝ) (π : Y → ℝ) (T : ℕ) (x : Y) (δ : ℝ) :
    cooperFriezeEigenvalueWithCorrection P π T x δ =
      (1 + π x / (expectedReturns P T x * (1 + δ)))⁻¹ := rfl

namespace FVTLSequence

variable {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
variable (seq : FVTLSequence X)

/-- **Corollary 2.2 (`\label{co:pidotgamma}`, Eq. (2.6))**: for every sequence
$x_n \in \mathcal{X}^{(n)}$ with irreducible $[P^{(n)}]_{x_n}$, the right Perron eigenvector
$\gamma_{x_n}$ has asymptotic stationary mean $1$:
$\langle \pi^{(n)}, \gamma_{x_n} \rangle \to 1$. -/
theorem corollary_2_2_pi_dot_gamma (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible) :
    Tendsto (fun n ↦ seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n)) atTop (𝓝 1) := by
  obtain ⟨hsup, _⟩ := seq.theorem_2_1_fvtl x hIrrSub
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' ?_ ?_ hsup
  · filter_upwards with n; exact norm_nonneg _
  · filter_upwards [eventually_nonempty_compl_of_tendsto_card seq.hCard,
      seq.eventually_isPrimitive_submatrixCompl x hIrrSub] with n hne hPrim_n
    have : Nonempty {y : X n // y ≠ x n} := hne (x n)
    rw [Real.norm_eq_abs]
    have hdot_pos : 0 < qsdProb (hIrrSub n) ⬝ᵥ rightEigenvecNorm (hIrrSub n) := by
      rw [qsdProb_dot_rightEigenvecNorm]; exact zero_lt_one
    have hlim_t : Tendsto (fun t : ℕ ↦
        |survivalProb (seq.P n) (x n) (seq.pi n) t /
          (perronEigenvalue (seq.P n) (x n)) ^ t - 1|) atTop
        (𝓝 |seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n) - 1|) := by
      refine Tendsto.abs (Tendsto.sub_const ?_ 1)
      have hdiv := tendsto_survivalProb_div (seq.hP n) (seq.hIrr n) hPrim_n hdot_pos
        (α' := seq.pi n)
      simpa [survivalProb_qsdProb, qsdProb_dot_rightEigenvecNorm] using hdiv
    exact le_of_tendsto' hlim_t fun t ↦ le_ciSup hlim_t.bddAbove_range t

/-- **Corollary 2.2 (`\label{co:pidotgamma}`, Eq. (2.6)), explicit complement-sum form**:
$\sum_{y \in \mathcal{X}^{(n)} \setminus \{x_n\}} \pi^{(n)}(y) \gamma_{x_n}(y) \to 1$. -/
theorem corollary_2_2_pi_dot_gamma_sum (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible) :
    Tendsto (fun n ↦ ∑ y : {w : X n // w ≠ x n},
      seq.pi n y.1 * rightEigenvecNorm (hIrrSub n) y.1) atTop (𝓝 1) := by
  have heq : (fun n ↦ ∑ y : {w : X n // w ≠ x n},
      seq.pi n y.1 * rightEigenvecNorm (hIrrSub n) y.1) =
      fun n ↦ seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n) := by
    ext n
    exact sum_subtype_ne_eq (x n)
      (fun w : X n ↦ seq.pi n w * rightEigenvecNorm (hIrrSub n) w) (by simp)
  rw [heq]
  exact seq.corollary_2_2_pi_dot_gamma x hIrrSub

/-- **Lemma 4.1 (`\label{le:ub-gamma}`, Eq. (4.4)) & Theorem 2.3(i) (`\label{th:gamma}`)**:
for every $\varepsilon > 0$ and sequence $x_n \in \mathcal{X}^{(n)}$ with irreducible
$[P^{(n)}]_{x_n}$, eventually $\gamma_{x_n}(y) \le 1 + \varepsilon$ for all $y \ne x_n$. -/
theorem lemma_4_1_gamma_upper_bound (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (y : X n) (_hy : y ≠ x n),
      rightEigenvecNorm (hIrrSub n) y ≤ 1 + ε := by
  let _ : ∀ n, MeasurableSpace (X n) := fun _ ↦ ⊤
  let _ : ∀ n, MeasurableSingletonClass (X n) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  obtain ⟨η, hη_lim, hev_max⟩ := seq.prop_3_3_uniform_worst_start_bound x hIrrSub
  have hdot := seq.corollary_2_2_pi_dot_gamma x hIrrSub
  have hprod : Tendsto (fun n ↦ (1 + η n) * (seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n)))
      atTop (𝓝 1) := by
    simpa using (hη_lim.const_add (1 : ℝ)).mul hdot
  filter_upwards [eventually_nonempty_compl_of_tendsto_card seq.hCard,
    seq.eventually_isPrimitive_submatrixCompl x hIrrSub, hev_max,
    hprod.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))]
    with n hne hPrim_n hmax_bd hlt y hy
  have : Nonempty {w : X n // w ≠ x n} := hne (x n)
  have hlam_pos : 0 < perronEigenvalue (seq.P n) (x n) :=
    (perronRoot_submatrixCompl_pos_and_lt_one (seq.hP n) (seq.hIrr n) (x n) (hIrrSub n)).1
  have hdot_pos : 0 < qsdProb (hIrrSub n) ⬝ᵥ rightEigenvecNorm (hIrrSub n) := by
    rw [qsdProb_dot_rightEigenvecNorm]; exact zero_lt_one
  have hlhs_lim : Tendsto (fun t : ℕ ↦
      (perronEigenvalue (seq.P n) (x n))⁻¹ ^ t * survivalProbVec (seq.P n) (x n) t y) atTop
      (𝓝 (rightEigenvecNorm (hIrrSub n) y)) :=
    tendsto_inv_perronEigenvalue_pow_mul_survivalProbVec hPrim_n hy
  have hrhs_lim : Tendsto (fun t : ℕ ↦
      (1 + η n) * ((perronEigenvalue (seq.P n) (x n))⁻¹ ^ t *
        survivalProb (seq.P n) (x n) (seq.pi n) t)) atTop
      (𝓝 ((1 + η n) * (seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n)))) := by
    refine Tendsto.const_mul (1 + η n) ?_
    have hdiv := tendsto_survivalProb_div (seq.hP n) (seq.hIrr n) hPrim_n hdot_pos
      (α' := seq.pi n)
    have hdiv' : Tendsto (fun t : ℕ ↦
        (perronEigenvalue (seq.P n) (x n))⁻¹ ^ t *
          survivalProb (seq.P n) (x n) (seq.pi n) t) atTop
        (𝓝 (seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n))) := by
      simpa [survivalProb_qsdProb, qsdProb_dot_rightEigenvecNorm, inv_pow,
        div_eq_inv_mul] using hdiv
    exact hdiv'
  have hle_lim : rightEigenvecNorm (hIrrSub n) y ≤
      (1 + η n) * (seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n)) := by
    refine le_of_tendsto_of_tendsto hlhs_lim hrhs_lim ?_
    filter_upwards [eventually_ge_atTop (seq.T n)] with t ht
    calc (perronEigenvalue (seq.P n) (x n))⁻¹ ^ t * survivalProbVec (seq.P n) (x n) t y
        ≤ (perronEigenvalue (seq.P n) (x n))⁻¹ ^ t *
            ((1 + η n) * survivalProb (seq.P n) (x n) (seq.pi n) t) :=
          mul_le_mul_of_nonneg_left (hmax_bd t y ht) (pow_nonneg (inv_nonneg.mpr hlam_pos.le) t)
      _ = (1 + η n) * ((perronEigenvalue (seq.P n) (x n))⁻¹ ^ t *
            survivalProb (seq.P n) (x n) (seq.pi n) t) := by ring
  linarith

/-- **Theorem 2.3(i) (`\label{th:gamma}`), `limsup` form**:
$\limsup_{n \to \infty} \max_{y \in \mathcal{X}^{(n)} \setminus \{x_n\}} \gamma_{x_n}(y) \le 1$
(note $\gamma_{x_n}(x_n) = 0$ and $\gamma_{x_n} \ge 0$, so the maximum over $\mathcal{X}^{(n)}$
coincides with the maximum over $\mathcal{X}^{(n)} \setminus \{x_n\}$ whenever
$|\mathcal{X}^{(n)}| \ge 2$). -/
theorem theorem_2_3_gamma_upper_limsup (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible) :
    Filter.limsup (fun n ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun y : X n ↦ rightEigenvecNorm (hIrrSub n) y)) atTop ≤ 1 := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n ↦
      Finset.univ.sup' Finset.univ_nonempty (fun y : X n ↦ rightEigenvecNorm (hIrrSub n) y)) := by
    refine Filter.isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ)) ?_
    filter_upwards with n
    exact (rightEigenvecNorm_nonneg (hIrrSub n) (x n)).trans
      (Finset.le_sup' (fun y : X n ↦ rightEigenvecNorm (hIrrSub n) y) (Finset.mem_univ (x n)))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine Filter.limsup_le_of_le hcob ?_
  filter_upwards [seq.lemma_4_1_gamma_upper_bound x hIrrSub hε] with n hbd
  refine Finset.sup'_le _ _ fun y _ ↦ ?_
  by_cases hy : y = x n
  · subst hy; simp only [rightEigenvecNorm_self]; linarith
  · exact hbd y hy

/-- **Lemma 4.2 (`\label{le:lb-gamma}`, Eq. (4.13)), uniform-in-$y$ form**: for every
$\varepsilon > 0$ and every sequence $x_n \in \mathcal{X}^{(n)}$ with irreducible
$[P^{(n)}]_{x_n}$, eventually for all $y \in \mathcal{X}^{(n)} \setminus \{x_n\}$,
$\gamma_{x_n}(y) \ge 1 - \varepsilon - \mathbb{E}_y[\zeta_{T(n)}(x_n)]$. -/
theorem lemma_4_2_gamma_lower_bound_uniform (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (y : X n) (_hy : y ≠ x n),
      1 - ε - expectedLocalTime (seq.P n) (Pi.single y (1 : ℝ)) (seq.T n) (x n) ≤
        rightEigenvecNorm (hIrrSub n) y := by
  let _ : ∀ n, MeasurableSpace (X n) := fun _ ↦ ⊤
  let _ : ∀ n, MeasurableSingletonClass (X n) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  set ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le_one : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  have hub := seq.lemma_4_1_gamma_upper_bound x hIrrSub (by positivity : 0 < ε' / 8)
  have hdot := seq.corollary_2_2_pi_dot_gamma x hIrrSub
  have hlamT := seq.lemma_3_9_perronEigenvalue_pow_T x hIrrSub
  have hlow_prod : Tendsto (fun n ↦
      ((perronEigenvalue (seq.P n) (x n)) ^ seq.T n)⁻¹ *
        (1 - seq.maxRelDiff n) * (seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n))) atTop (𝓝 1) := by
    have h1 := (hlamT.inv₀ one_ne_zero).mul (seq.tendsto_maxRelDiff.const_sub (1 : ℝ))
    rw [inv_one, sub_zero, one_mul] at h1
    have h2 := h1.mul hdot
    rwa [one_mul] at h2
  have hup_prod : Tendsto (fun n ↦
      ((perronEigenvalue (seq.P n) (x n)) ^ seq.T n)⁻¹ * (1 + ε' / 8)) atTop (𝓝 (1 + ε' / 8)) := by
    have h1 := (hlamT.inv₀ one_ne_zero).mul_const (1 + ε' / 8)
    rwa [inv_one, one_mul] at h1
  filter_upwards [eventually_nonempty_compl_of_tendsto_card seq.hCard,
    seq.eventually_isPrimitive_submatrixCompl x hIrrSub, hub, seq.hT.eventually_ge_atTop 1,
    seq.hp2.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε' / 16)),
    seq.tendsto_maxRelDiff.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hlow_prod.eventually (Ioi_mem_nhds (by linarith : 1 - ε' / 8 < (1 : ℝ))),
    hup_prod.eventually (Iio_mem_nhds (by linarith : 1 + ε' / 8 < 1 + ε' / 4))]
    with n hne hPrim_n hub_n hT1 hp2_small hrel_half hlow_n hup_n y hy
  have : Nonempty {w : X n // w ≠ x n} := hne (x n)
  have hlam := perronRoot_submatrixCompl_pos_and_lt_one (seq.hP n) (seq.hIrr n) (x n) (hIrrSub n)
  have hlam_pos : 0 < perronEigenvalue (seq.P n) (x n) := hlam.1
  by_cases hlt_ge : 1 ≤ expectedLocalTime (seq.P n) (Pi.single y (1 : ℝ)) (seq.T n) (x n)
  · have hnn := rightEigenvecNorm_nonneg (hIrrSub n) y
    linarith
  · push Not at hlt_ge
    have hdot_pos : 0 < qsdProb (hIrrSub n) ⬝ᵥ rightEigenvecNorm (hIrrSub n) := by
      rw [qsdProb_dot_rightEigenvecNorm]; exact zero_lt_one
    have hsingle : IsProbDist (Pi.single y (1 : ℝ)) := isProbDist_single y
    have hpi_x_le : seq.pi n (x n) ≤ ε' / 16 := by
      have hT_ge : (1 : ℝ) ≤ (seq.T n : ℝ) := Nat.one_le_cast.mpr hT1
      have hπ_le : seq.pi n (x n) ≤ piMax (seq.pi n) :=
        Finset.le_sup' (seq.pi n) (Finset.mem_univ (x n))
      rw [pi_def] at hπ_le ⊢
      have h1 := hπ_le.trans (le_mul_of_one_le_left
        ((seq.pi_pos n (x n)).le.trans hπ_le) hT_ge)
      exact h1.trans hp2_small.le
    have hpow_yx_le : (seq.P n ^ seq.T n) y (x n) ≤ ε' / 8 := by
      have h1 := (seq.pow_T_bounds_of_maxRelDiff n y (x n)).2
      have hrel : seq.maxRelDiff n < 1 / 2 := hrel_half
      nlinarith [seq.pi_pos n (x n)]
    have hcompl_le : 1 - survivalProbVec (seq.P n) (x n) (seq.T n) y ≤
        expectedLocalTime (seq.P n) (Pi.single y (1 : ℝ)) (seq.T n) (x n) + ε' / 8 := by
      have h1 := survivalProbVec_compl_le_expectedLocalTime (seq.hP n) (x n) y hT1
      have h2 := survivalProbVec_sub_succ_le_pow (seq.hP n) (x n) y hT1
      linarith
    have hstep (s : ℕ) :
        (1 - seq.maxRelDiff n) * survivalProb (seq.P n) (x n) (seq.pi n) s -
          (expectedLocalTime (seq.P n) (Pi.single y (1 : ℝ)) (seq.T n) (x n) + ε' / 8) *
            Finset.univ.sup' Finset.univ_nonempty
              (fun w : {u : X n // u ≠ x n} ↦ survivalProbVec (seq.P n) (x n) s w.1) ≤
          survivalProbVec (seq.P n) (x n) (seq.T n + s) y := by
      have h1 : survivalProbVec (seq.P n) (x n) (seq.T n + s) y =
          survivalProb (seq.P n) (x n) (Pi.single y (1 : ℝ)) (seq.T n + s) := by
        simp [survivalProb_def, Pi.single_apply]
      rw [h1, survivalProb_add_eq_sub]
      have hrow_eq (z : X n) : ((Pi.single y (1 : ℝ)) ᵥ* seq.P n ^ seq.T n) z =
          (seq.P n ^ seq.T n) y z := by
        simp [Matrix.vecMul, dotProduct, Pi.single_apply]
      have hmain : (1 - seq.maxRelDiff n) * survivalProb (seq.P n) (x n) (seq.pi n) s ≤
          survivalProb (seq.P n) (x n) ((Pi.single y (1 : ℝ)) ᵥ* seq.P n ^ seq.T n) s := by
        simp only [survivalProb_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ ↦ ?_
        rw [hrow_eq z]
        have := mul_le_mul_of_nonneg_right (seq.pow_T_bounds_of_maxRelDiff n y z).1
          (survivalProbVec_nonneg (seq.hP n) (x n) s z)
        linarith
      obtain ⟨hdef_nn, hdef_sum⟩ :=
        submatrixDiff_nonneg_and_sum_le (seq.hP n) hsingle (x n) (seq.T n)
      have hsurv_y : survivalProb (seq.P n) (x n) (Pi.single y (1 : ℝ)) (seq.T n) =
          survivalProbVec (seq.P n) (x n) (seq.T n) y := by
        simp [survivalProb_def, Pi.single_apply]
      rw [hsurv_y] at hdef_sum
      have hdef_term : ∑ z : {u : X n // u ≠ x n},
            (((Pi.single y (1 : ℝ)) ᵥ* seq.P n ^ seq.T n) z.1 -
              ∑ w : {u : X n // u ≠ x n},
                (Pi.single y (1 : ℝ) : X n → ℝ) w.1 *
                  ((submatrixCompl (seq.P n) (x n)) ^ seq.T n) w z) *
              survivalProbVec (seq.P n) (x n) s z.1 ≤
          (expectedLocalTime (seq.P n) (Pi.single y (1 : ℝ)) (seq.T n) (x n) + ε' / 8) *
            Finset.univ.sup' Finset.univ_nonempty
              (fun w : {u : X n // u ≠ x n} ↦ survivalProbVec (seq.P n) (x n) s w.1) := by
        calc ∑ z : {u : X n // u ≠ x n},
              (((Pi.single y (1 : ℝ)) ᵥ* seq.P n ^ seq.T n) z.1 -
                ∑ w : {u : X n // u ≠ x n},
                  (Pi.single y (1 : ℝ) : X n → ℝ) w.1 *
                    ((submatrixCompl (seq.P n) (x n)) ^ seq.T n) w z) *
                survivalProbVec (seq.P n) (x n) s z.1
            ≤ ∑ z : {u : X n // u ≠ x n},
                (((Pi.single y (1 : ℝ)) ᵥ* seq.P n ^ seq.T n) z.1 -
                  ∑ w : {u : X n // u ≠ x n},
                    (Pi.single y (1 : ℝ) : X n → ℝ) w.1 *
                      ((submatrixCompl (seq.P n) (x n)) ^ seq.T n) w z) *
                  Finset.univ.sup' Finset.univ_nonempty
                    (fun w : {u : X n // u ≠ x n} ↦ survivalProbVec (seq.P n) (x n) s w.1) :=
              Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
                (Finset.le_sup'
                  (fun w : {u : X n // u ≠ x n} ↦ survivalProbVec (seq.P n) (x n) s w.1)
                  (Finset.mem_univ z)) (hdef_nn z)
          _ ≤ (expectedLocalTime (seq.P n) (Pi.single y (1 : ℝ)) (seq.T n) (x n) + ε' / 8) *
                Finset.univ.sup' Finset.univ_nonempty
                  (fun w : {u : X n // u ≠ x n} ↦ survivalProbVec (seq.P n) (x n) s w.1) := by
              rw [← Finset.sum_mul]
              refine mul_le_mul_of_nonneg_right (hdef_sum.trans hcompl_le) ?_
              obtain ⟨w₀⟩ := hne (x n)
              exact (survivalProbVec_nonneg (seq.hP n) (x n) s w₀.1).trans
                (Finset.le_sup'
                  (fun w : {u : X n // u ≠ x n} ↦ survivalProbVec (seq.P n) (x n) s w.1)
                  (Finset.mem_univ w₀))
      linarith
    have hrhs_lim : Tendsto (fun s : ℕ ↦
        (perronEigenvalue (seq.P n) (x n))⁻¹ ^ (seq.T n + s) *
          survivalProbVec (seq.P n) (x n) (seq.T n + s) y) atTop
        (𝓝 (rightEigenvecNorm (hIrrSub n) y)) := by
      have hcomp :=
        (tendsto_inv_perronEigenvalue_pow_mul_survivalProbVec hPrim_n hy).comp
          (tendsto_add_atTop_nat (seq.T n))
      exact hcomp.congr fun s ↦ by dsimp [Function.comp]; rw [Nat.add_comm]
    have hsup_lim : Tendsto (fun s : ℕ ↦
        Finset.univ.sup' Finset.univ_nonempty
          (fun w : {u : X n // u ≠ x n} ↦
            (perronEigenvalue (seq.P n) (x n))⁻¹ ^ s *
              survivalProbVec (seq.P n) (x n) s w.1)) atTop
        (𝓝 (Finset.univ.sup' Finset.univ_nonempty
          (fun w : {u : X n // u ≠ x n} ↦ rightEigenvecNorm (hIrrSub n) w.1))) :=
      tendsto_finset_sup' Finset.univ_nonempty fun w _ ↦
        tendsto_inv_perronEigenvalue_pow_mul_survivalProbVec hPrim_n w.2
    have hpi_lim : Tendsto (fun s : ℕ ↦
        (perronEigenvalue (seq.P n) (x n))⁻¹ ^ s *
          survivalProb (seq.P n) (x n) (seq.pi n) s) atTop
        (𝓝 (seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n))) := by
      have hdiv := tendsto_survivalProb_div (seq.hP n) (seq.hIrr n) hPrim_n hdot_pos
        (α' := seq.pi n)
      simpa [survivalProb_qsdProb, qsdProb_dot_rightEigenvecNorm, inv_pow,
        div_eq_inv_mul] using hdiv
    have hlhs_lim : Tendsto (fun s : ℕ ↦
        ((perronEigenvalue (seq.P n) (x n)) ^ seq.T n)⁻¹ *
          ((1 - seq.maxRelDiff n) *
            ((perronEigenvalue (seq.P n) (x n))⁻¹ ^ s *
              survivalProb (seq.P n) (x n) (seq.pi n) s) -
            (expectedLocalTime (seq.P n) (Pi.single y (1 : ℝ)) (seq.T n) (x n) + ε' / 8) *
              Finset.univ.sup' Finset.univ_nonempty
                (fun w : {u : X n // u ≠ x n} ↦
                  (perronEigenvalue (seq.P n) (x n))⁻¹ ^ s *
                    survivalProbVec (seq.P n) (x n) s w.1))) atTop
        (𝓝 (((perronEigenvalue (seq.P n) (x n)) ^ seq.T n)⁻¹ *
          ((1 - seq.maxRelDiff n) * (seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n)) -
            (expectedLocalTime (seq.P n) (Pi.single y (1 : ℝ)) (seq.T n) (x n) + ε' / 8) *
              Finset.univ.sup' Finset.univ_nonempty
                (fun w : {u : X n // u ≠ x n} ↦ rightEigenvecNorm (hIrrSub n) w.1)))) :=
      Tendsto.const_mul _ ((hpi_lim.const_mul _).sub (hsup_lim.const_mul _))
    have hlamT_inv_nn : 0 ≤ ((perronEigenvalue (seq.P n) (x n)) ^ seq.T n)⁻¹ :=
      inv_nonneg.mpr (pow_nonneg hlam_pos.le _)
    have hlim_le : ((perronEigenvalue (seq.P n) (x n)) ^ seq.T n)⁻¹ *
        ((1 - seq.maxRelDiff n) * (seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n)) -
          (expectedLocalTime (seq.P n) (Pi.single y (1 : ℝ)) (seq.T n) (x n) + ε' / 8) *
            Finset.univ.sup' Finset.univ_nonempty
              (fun w : {u : X n // u ≠ x n} ↦ rightEigenvecNorm (hIrrSub n) w.1)) ≤
        rightEigenvecNorm (hIrrSub n) y := by
      refine le_of_tendsto_of_tendsto' hlhs_lim hrhs_lim fun s ↦ ?_
      have hlam_inv_nn : 0 ≤ (perronEigenvalue (seq.P n) (x n))⁻¹ ^ s :=
        pow_nonneg (inv_nonneg.mpr hlam_pos.le) s
      have hsup_eq : Finset.univ.sup' Finset.univ_nonempty
            (fun w : {u : X n // u ≠ x n} ↦
              (perronEigenvalue (seq.P n) (x n))⁻¹ ^ s *
                survivalProbVec (seq.P n) (x n) s w.1) =
          (perronEigenvalue (seq.P n) (x n))⁻¹ ^ s *
            Finset.univ.sup' Finset.univ_nonempty
              (fun w : {u : X n // u ≠ x n} ↦ survivalProbVec (seq.P n) (x n) s w.1) := by
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le _ _ fun w _ ↦ mul_le_mul_of_nonneg_left ?_ hlam_inv_nn
          exact Finset.le_sup'
            (fun u : {u : X n // u ≠ x n} ↦ survivalProbVec (seq.P n) (x n) s u.1)
            (Finset.mem_univ w)
        · have hpos_s : 0 < (perronEigenvalue (seq.P n) (x n))⁻¹ ^ s :=
            pow_pos (inv_pos.mpr hlam_pos) s
          rw [← le_div_iff₀' hpos_s]
          refine Finset.sup'_le _ _ fun w _ ↦ ?_
          rw [le_div_iff₀' hpos_s]
          exact Finset.le_sup' (fun u : {u : X n // u ≠ x n} ↦
            (perronEigenvalue (seq.P n) (x n))⁻¹ ^ s * survivalProbVec (seq.P n) (x n) s u.1)
            (Finset.mem_univ w)
      have hpow_eq : ((perronEigenvalue (seq.P n) (x n)) ^ seq.T n)⁻¹ *
          (perronEigenvalue (seq.P n) (x n))⁻¹ ^ s =
          (perronEigenvalue (seq.P n) (x n))⁻¹ ^ (seq.T n + s) := by
        rw [inv_pow, inv_pow, ← mul_inv, ← pow_add]
      rw [hsup_eq, ← mul_assoc, ← hpow_eq, mul_assoc]
      calc ((perronEigenvalue (seq.P n) (x n)) ^ seq.T n)⁻¹ *
            ((1 - seq.maxRelDiff n) *
              ((perronEigenvalue (seq.P n) (x n))⁻¹ ^ s *
                survivalProb (seq.P n) (x n) (seq.pi n) s) -
              (expectedLocalTime (seq.P n) (Pi.single y (1 : ℝ)) (seq.T n) (x n) + ε' / 8) *
                ((perronEigenvalue (seq.P n) (x n))⁻¹ ^ s *
                  Finset.univ.sup' Finset.univ_nonempty
                    (fun w : {u : X n // u ≠ x n} ↦ survivalProbVec (seq.P n) (x n) s w.1)))
          = ((perronEigenvalue (seq.P n) (x n)) ^ seq.T n)⁻¹ *
              ((perronEigenvalue (seq.P n) (x n))⁻¹ ^ s *
                ((1 - seq.maxRelDiff n) * survivalProb (seq.P n) (x n) (seq.pi n) s -
                  (expectedLocalTime (seq.P n) (Pi.single y (1 : ℝ)) (seq.T n) (x n) + ε' / 8) *
                    Finset.univ.sup' Finset.univ_nonempty
                      (fun w : {u : X n // u ≠ x n} ↦
                        survivalProbVec (seq.P n) (x n) s w.1))) := by ring
        _ ≤ ((perronEigenvalue (seq.P n) (x n)) ^ seq.T n)⁻¹ *
              (perronEigenvalue (seq.P n) (x n))⁻¹ ^ s *
              survivalProbVec (seq.P n) (x n) (seq.T n + s) y :=
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hstep s) hlam_inv_nn) hlamT_inv_nn).trans_eq (by ring)
    have hsup_gamma_le : Finset.univ.sup' Finset.univ_nonempty
          (fun w : {u : X n // u ≠ x n} ↦ rightEigenvecNorm (hIrrSub n) w.1) ≤ 1 + ε' / 8 :=
      Finset.sup'_le _ _ fun w _ ↦ hub_n w.1 w.2
    have hlt_plus_nn :
        0 ≤ expectedLocalTime (seq.P n) (Pi.single y (1 : ℝ)) (seq.T n) (x n) + ε' / 8 := by
      have hlt_nn : 0 ≤ expectedLocalTime (seq.P n) (Pi.single y (1 : ℝ)) (seq.T n) (x n) := by
        rw [expectedLocalTime_def]
        exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun w _ ↦
          mul_nonneg (by simp only [Pi.single_apply]; split_ifs <;> norm_num)
            ((pow_mem (seq.hP n) s).1 w (x n))
      linarith
    have hterm2_le : ((perronEigenvalue (seq.P n) (x n)) ^ seq.T n)⁻¹ *
        ((expectedLocalTime (seq.P n) (Pi.single y (1 : ℝ)) (seq.T n) (x n) + ε' / 8) *
          Finset.univ.sup' Finset.univ_nonempty
            (fun w : {u : X n // u ≠ x n} ↦ rightEigenvecNorm (hIrrSub n) w.1)) ≤
        (expectedLocalTime (seq.P n) (Pi.single y (1 : ℝ)) (seq.T n) (x n) + ε' / 8) *
          (1 + ε' / 4) := by
      have h1 := mul_le_mul_of_nonneg_left hsup_gamma_le hlamT_inv_nn
      have h2 := h1.trans hup_n.le
      nlinarith
    rw [mul_sub, ← mul_assoc] at hlim_le
    nlinarith [mul_lt_mul_of_pos_right hlt_ge (by positivity : 0 < ε' / 4), sq_nonneg ε',
      mul_le_mul_of_nonneg_left hε'_le_one hε'.le]

/-- **Lemma 4.2 (`\label{le:lb-gamma}`, Eq. (4.13))**: for every $\varepsilon > 0$ and every
sequence $x_n, y_n \in \mathcal{X}^{(n)}$ with $y_n \ne x_n$ and irreducible $[P^{(n)}]_{x_n}$,
eventually $\gamma_{x_n}(y_n) \ge 1 - \varepsilon - \mathbb{E}_{y_n}[\zeta_{T(n)}(x_n)]$. -/
theorem lemma_4_2_gamma_lower_bound (x y : ∀ n, X n) (hy : ∀ n, y n ≠ x n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      1 - ε - expectedLocalTime (seq.P n) (Pi.single (y n) (1 : ℝ)) (seq.T n) (x n) ≤
        rightEigenvecNorm (hIrrSub n) (y n) := by
  filter_upwards [seq.lemma_4_2_gamma_lower_bound_uniform x hIrrSub hε] with n hlb
  exact hlb (y n) (hy n)

/-- **Theorem 2.3 (`\label{th:gamma}`), uniform-in-$y$ form**: uniform upper bound and
local-time lower bound for the normalized right Perron eigenvector $\gamma_{x_n}$: for every
$\varepsilon > 0$ and every sequence $x_n \in \mathcal{X}^{(n)}$ with irreducible
$[P^{(n)}]_{x_n}$, eventually for all $y \in \mathcal{X}^{(n)} \setminus \{x_n\}$:
1. $\gamma_{x_n}(y) \le 1 + \varepsilon$,
2. $\gamma_{x_n}(y) \ge \max\bigl(0, 1 - \mathbb{E}_y[\zeta_{T(n)}(x_n)]\bigr) - \varepsilon$. -/
theorem theorem_2_3_gamma_bounds_uniform (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible)
    {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ n in atTop, ∀ (y : X n) (_hy : y ≠ x n),
      rightEigenvecNorm (hIrrSub n) y ≤ 1 + ε) ∧
    (∀ᶠ n in atTop, ∀ (y : X n) (_hy : y ≠ x n),
      max 0 (1 - expectedLocalTime (seq.P n) (Pi.single y (1 : ℝ)) (seq.T n) (x n)) -
        ε ≤ rightEigenvecNorm (hIrrSub n) y) := by
  refine ⟨seq.lemma_4_1_gamma_upper_bound x hIrrSub hε, ?_⟩
  filter_upwards [seq.lemma_4_2_gamma_lower_bound_uniform x hIrrSub hε] with n hlb y hy
  have hnn := rightEigenvecNorm_nonneg (hIrrSub n) y
  rw [← max_sub_sub_right]
  exact max_le (by linarith) (by linarith [hlb y hy])

/-- **Theorem 2.3 (`\label{th:gamma}`)**: uniform upper bound and local-time lower bound for
the normalized right Perron eigenvector $\gamma_{x_n}$: for every $\varepsilon > 0$ and every
sequence $x_n, y_n \in \mathcal{X}^{(n)}$ with $y_n \ne x_n$ and irreducible $[P^{(n)}]_{x_n}$,
eventually:
1. $\gamma_{x_n}(z) \le 1 + \varepsilon$ for all $z \ne x_n$,
2. $\gamma_{x_n}(y_n) \ge \max\bigl(0, 1 - \mathbb{E}_{y_n}[\zeta_{T(n)}(x_n)]\bigr) -
   \varepsilon$. -/
theorem theorem_2_3_gamma_bounds (x y : ∀ n, X n) (hy : ∀ n, y n ≠ x n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible)
    {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ n in atTop, ∀ (z : X n) (_hz : z ≠ x n),
      rightEigenvecNorm (hIrrSub n) z ≤ 1 + ε) ∧
    (∀ᶠ n in atTop,
      max 0 (1 - expectedLocalTime (seq.P n) (Pi.single (y n) (1 : ℝ)) (seq.T n) (x n)) -
        ε ≤ rightEigenvecNorm (hIrrSub n) (y n)) := by
  obtain ⟨hub, hlb⟩ := seq.theorem_2_3_gamma_bounds_uniform x hIrrSub hε
  refine ⟨hub, ?_⟩
  filter_upwards [hlb] with n hlb_n
  exact hlb_n (y n) (hy n)

private lemma tendsto_pi_div_expectedReturns_zero (x : ∀ n, X n) :
    Tendsto (fun n ↦ seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n))
      atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ seq.hp2
  · filter_upwards with n
    exact div_nonneg (seq.pi_pos n (x n)).le
      (zero_lt_one.trans_le (one_le_expectedReturns (seq.hP n) (seq.T n) (x n))).le
  · filter_upwards [seq.hT.eventually_ge_atTop 1] with n hT1
    have hR_ge : (1 : ℝ) ≤ expectedReturns (seq.P n) (seq.T n) (x n) :=
      one_le_expectedReturns (seq.hP n) (seq.T n) (x n)
    have hT_ge : (1 : ℝ) ≤ (seq.T n : ℝ) := Nat.one_le_cast.mpr hT1
    have hπ_le : seq.pi n (x n) ≤ piMax (seq.pi n) :=
      Finset.le_sup' (seq.pi n) (Finset.mem_univ (x n))
    rw [pi_def] at hπ_le ⊢
    calc (seq.isUnichain n).stationary (x n) / expectedReturns (seq.P n) (seq.T n) (x n)
        ≤ (seq.isUnichain n).stationary (x n) / 1 :=
          div_le_div₀ (seq.pi_pos n (x n)).le le_rfl zero_lt_one hR_ge
      _ = 1 * (seq.isUnichain n).stationary (x n) := by ring
      _ ≤ (seq.T n : ℝ) * piMax ((seq.isUnichain n).stationary) :=
          mul_le_mul hT_ge hπ_le (seq.pi_pos n (x n)).le (by positivity)

/-- **Section 2.2 (`\label{sec:CF}`), Theorem 2.5 (`\label{fvtl-cf}`, Eqs. (2.7)–(2.8),
`fvtl_arxiv_26012021.tex:884-899`) — Cooper–Frieze Eigenvalue Comparison**: Cooper and Frieze's
parameter $\tilde{\lambda}_{x_n} = (1 + \pi^{(n)}(x_n)/R_{T(n)}(x_n))^{-1}$ is asymptotically
equivalent to both $1 - \pi^{(n)}(x_n)/R_{T(n)}(x_n)$ and the exact killed Perron eigenvalue
$\lambda_{x_n}$. -/
theorem cooper_frieze_eigenvalue_comparison (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible) :
    Tendsto (fun n ↦
      cooperFriezeEigenvalue (seq.P n) (seq.pi n) (seq.T n) (x n) /
        (1 - seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n))) atTop (𝓝 1) ∧
    Tendsto (fun n ↦
      perronEigenvalue (seq.P n) (x n) /
        cooperFriezeEigenvalue (seq.P n) (seq.pi n) (seq.T n) (x n)) atTop (𝓝 1) := by
  have hpiR_zero := seq.tendsto_pi_div_expectedReturns_zero x
  have hcf_sim : Tendsto (fun n ↦
      cooperFriezeEigenvalue (seq.P n) (seq.pi n) (seq.T n) (x n) /
        (1 - seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n))) atTop (𝓝 1) := by
    have hprod_one : Tendsto (fun n ↦
        (1 + seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n)) *
          (1 - seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n))) atTop (𝓝 1) := by
      simpa using (hpiR_zero.const_add (1 : ℝ)).mul (hpiR_zero.const_sub (1 : ℝ))
    have hinv := hprod_one.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr fun n ↦ ?_
    dsimp [cooperFriezeEigenvalue]
    rw [mul_inv]
    exact (div_eq_mul_inv _ _).symm
  refine ⟨hcf_sim, ?_⟩
  obtain ⟨_, hlam_sim⟩ := seq.theorem_2_1_fvtl x hIrrSub
  have hmul := hlam_sim.div hcf_sim one_ne_zero
  rw [div_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [hpiR_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hsmall
  have hden_ne : 1 - seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n) ≠ 0 := by linarith
  exact div_div_div_cancel_right₀ hden_ne _ _

/-- **Section 2.2 (`\label{sec:CF}`), Theorem 2.5 (`\label{fvtl-cf}`, Eqs. (2.7)–(2.8),
`fvtl_arxiv_26012021.tex:884-899`) — Cooper–Frieze Eigenvalue Comparison with Correction**:
for any correction sequence $\delta_n \to 0$ (in particular $\delta_n = O(T(n)\pi^{(n)}(x_n))$
since $T(n)\pi^{(n)}(x_n) \to 0$ by **(HP 2)**), the exact killed Perron eigenvalue
$\lambda_{x_n}$ is asymptotically equivalent to Cooper and Frieze's corrected parameter
$\bigl(1 + \frac{\pi^{(n)}(x_n)}{R_{T(n)}(x_n)(1 + \delta_n)}\bigr)^{-1}$. -/
theorem cooper_frieze_eigenvalue_with_correction_comparison (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦
      perronEigenvalue (seq.P n) (x n) /
        cooperFriezeEigenvalueWithCorrection (seq.P n) (seq.pi n) (seq.T n) (x n) (δ n))
      atTop (𝓝 1) := by
  have hpiR_zero := seq.tendsto_pi_div_expectedReturns_zero x
  have h1pδ : Tendsto (fun n ↦ 1 + δ n) atTop (𝓝 1) := by
    simpa using hδ.const_add (1 : ℝ)
  have hcorr_one : Tendsto (fun n ↦
      cooperFriezeEigenvalueWithCorrection (seq.P n) (seq.pi n) (seq.T n) (x n) (δ n))
      atTop (𝓝 1) := by
    have hq : Tendsto (fun n ↦
        (seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n)) / (1 + δ n))
        atTop (𝓝 0) := by
      have hdiv := hpiR_zero.div h1pδ one_ne_zero
      rwa [zero_div] at hdiv
    have hden : Tendsto (fun n ↦
        1 + seq.pi n (x n) / (expectedReturns (seq.P n) (seq.T n) (x n) * (1 + δ n)))
        atTop (𝓝 1) := by
      have h1 := hq.const_add (1 : ℝ)
      rw [add_zero] at h1
      exact h1.congr fun n ↦ by simp only [div_div]
    have hinv := hden.inv₀ one_ne_zero
    rwa [inv_one] at hinv
  have hlam_one : Tendsto (fun n ↦ perronEigenvalue (seq.P n) (x n)) atTop (𝓝 1) := by
    obtain ⟨_, hlam_sim⟩ := seq.theorem_2_1_fvtl x hIrrSub
    have hden_one : Tendsto (fun n ↦
        1 - seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n)) atTop (𝓝 1) := by
      simpa using hpiR_zero.const_sub (1 : ℝ)
    have hprod := hlam_sim.mul hden_one
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hpiR_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hsmall
    exact div_mul_cancel₀ _ (by linarith)
  have hres := hlam_one.div hcorr_one one_ne_zero
  rwa [div_one] at hres

/-- **Section 2.2 (`\label{sec:CF}`), Theorem 2.5 (`\label{fvtl-cf}`, Eqs. (2.7)–(2.8),
`fvtl_arxiv_26012021.tex:884-899`) — Cooper–Frieze Eigenvalue Comparison with
$O(T(n)\pi^{(n)}(x_n))$ Correction**: specialization of
`cooper_frieze_eigenvalue_with_correction_comparison` to any sequence
$\delta_n = O(T(n)\pi^{(n)}(x_n))$. -/
theorem cooper_frieze_eigenvalue_with_bigO_correction_comparison (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible)
    (δ : ℕ → ℝ) (hδ : δ =O[atTop] (fun n ↦ (seq.T n : ℝ) * seq.pi n (x n))) :
    Tendsto (fun n ↦
      perronEigenvalue (seq.P n) (x n) /
        cooperFriezeEigenvalueWithCorrection (seq.P n) (seq.pi n) (seq.T n) (x n) (δ n))
      atTop (𝓝 1) := by
  have hTpi_zero : Tendsto (fun n ↦ (seq.T n : ℝ) * seq.pi n (x n)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ seq.hp2
    · filter_upwards with n
      exact mul_nonneg (Nat.cast_nonneg _) (seq.pi_pos n (x n)).le
    · filter_upwards with n
      have hπ_le : seq.pi n (x n) ≤ piMax (seq.pi n) :=
        Finset.le_sup' (seq.pi n) (Finset.mem_univ (x n))
      rw [pi_def] at hπ_le ⊢
      exact mul_le_mul_of_nonneg_left hπ_le (Nat.cast_nonneg _)
  exact seq.cooper_frieze_eigenvalue_with_correction_comparison x hIrrSub δ
    (hδ.trans_tendsto hTpi_zero)

end FVTLSequence

end DoobEigenvectorAndComparison

end Papers.arxiv_2101_10748
