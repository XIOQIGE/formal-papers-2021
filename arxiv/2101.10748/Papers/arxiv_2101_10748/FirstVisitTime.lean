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

public import Papers.arxiv_2101_10748.SurvivalBounds

/-!
# First Visit Time Lemma (Theorem 2.1) and Evolved-Start Corollary (Remark 2)

This module formalizes the Duhamel renewal identity for the quasi-stationary distribution and the
main theorem of Manzo, Quattropani, and Scoppola (2021):

1. **Duhamel / renewal identity (`qsdProb_vecMul_pow_eq`, `\label{eq:ub}`, Eqs. (3.55)–(3.56))**:
   proves $(\mu^\star_x P^T)(y) = \lambda_x^T \mu^\star_x(y) + (1 - \lambda_x)
   \sum_{s=1}^T \lambda_x^{s-1} (P^{T-s})(x, y)$ for irreducible $[P]_x$.
2. **Theorem 2.1 (`\label{fvtl}`, Eqs. (2.4)–(2.5), `theorem_2_1_fvtl`,
   `theorem_2_1_fvtl_uniform_vertex`)**: under **(HP 1)**–**(HP 3)** and irreducibility of
   $[P^{(n)}]_{x_n}$, proves uniform exponential tail asymptotics
   $\sup_{t \ge 0} |\mathbb{P}_{\pi^{(n)}}(\tau_{x_n} > t) / \lambda_{x_n}^t - 1| \to 0$ and
   eigenvalue approximation $\lambda_{x_n} / (1 - \pi^{(n)}(x_n) / R_{T(n)}(x_n)) \to 1$, as well
   as the uniform-in-$x$ versions across all $x \in \mathcal{X}^{(n)}$.
3. **Section 2.2 (`\label{sec:CF}`), Remark 2 (`fvtl_arxiv_26012021.tex:903`,
   `remark_2_fvtl_evolved_start`, `remark_2_fvtl_evolved_start_uniform`)**: combines Theorem 2.1
   with Lemma 3.2 to prove $\mathbb{P}_{\mu_T^{y_n}}(\tau_{x_n} > t_n) \sim \lambda_{x_n}^{t_n}$
   for any initial state sequence $y_n \in \mathcal{X}^{(n)}$ and any $t_n \ge 0$, as well as the
   uniform bound
   $\sup_{y \in \mathcal{X}^{(n)}, t \ge 0} |\mathbb{P}_{\mu_T^y}(\tau_{x_n} > t) /
   \lambda_{x_n}^t - 1| \to 0$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2101_10748

section RenewalAndFVTL

variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma sum_subtype_ne_eq (x : X) (f : X → ℝ) (hx : f x = 0) :
    ∑ w : {u : X // u ≠ x}, f w.1 = ∑ w : X, f w := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun w : X ↦ w ≠ x))
    (fun w ↦ by simp) f, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : w = x <;> simp [hw, hx]

/-- Duhamel / renewal decomposition of $\mu^\star_x P^T$ (`\label{eq:ub}`, Eqs. (3.55)–(3.56)):
$(\mu^\star_x P^T)(y) = \lambda_x^T \mu^\star_x(y) + (1 - \lambda_x)
\sum_{s=1}^T \lambda_x^{s-1} (P^{T-s})(x, y)$. -/
theorem qsdProb_vecMul_pow_eq {Y : Type*} [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hP : P ∈ Matrix.rowStochastic ℝ Y)
    {x : Y} [Nonempty {y : Y // y ≠ x}] (hIrrSub : (submatrixCompl P x).IsIrreducible)
    (T : ℕ) (y : Y) :
    (qsdProb hIrrSub ᵥ* P ^ T) y =
      (perronEigenvalue P x) ^ T * qsdProb hIrrSub y +
        (1 - perronEigenvalue P x) *
          ∑ s ∈ Finset.Icc 1 T, (perronEigenvalue P x) ^ (s - 1) * (P ^ (T - s)) x y := by
  induction T generalizing y with
  | zero => simp
  | succ T ih =>
    have hstep1 (u : Y) :
        (qsdProb hIrrSub ᵥ* P) u =
          perronEigenvalue P x * qsdProb hIrrSub u + (1 - perronEigenvalue P x) * (P ^ 0) x u := by
      simp only [Matrix.vecMul, dotProduct, pow_zero, Matrix.one_apply]
      by_cases hu : u = x
      · subst hu
        rw [qsdProb_self, mul_zero, zero_add, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one,
          ← sum_subtype_ne_eq u (fun z : Y ↦ qsdProb hIrrSub z * P z u) (by simp)]
        have hrow (z : {w : Y // w ≠ u}) :
            P z.1 u = 1 - ∑ w : {v : Y // v ≠ u}, (if w.1 ≠ u then P z.1 w.1 else 0) := by
          have hr : ∑ v : Y, P z.1 v = 1 := by
            simpa [Matrix.mulVec, dotProduct] using congrFun hP.2 z.1
          rw [sum_subtype_ne_eq u (fun v : Y ↦ if v ≠ u then P z.1 v else 0) (by simp),
            ← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)] at hr
          have h2 : ∑ v ∈ Finset.univ.erase u, (if v ≠ u then P z.1 v else 0) =
              ∑ v ∈ Finset.univ.erase u, P z.1 v :=
            Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
          rw [h2, ite_eq_right_iff.mpr fun h ↦ absurd rfl h, add_zero]
          linarith
        simp_rw [hrow, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
        rw [sum_subtype_ne_eq u (qsdProb hIrrSub) (qsdProb_self hIrrSub), sum_qsdProb hIrrSub,
          Finset.sum_comm]
        have hcol (w : {v : Y // v ≠ u}) :
            ∑ z : {w : Y // w ≠ u}, qsdProb hIrrSub z.1 * (if w.1 ≠ u then P z.1 w.1 else 0) =
              perronEigenvalue P u * qsdProb hIrrSub w.1 := by
          have h1 : ∑ z : {w : Y // w ≠ u},
                qsdProb hIrrSub z.1 * (if w.1 ≠ u then P z.1 w.1 else 0) =
              ∑ z : Y, qsdProb hIrrSub z * (if z ≠ u then P z w.1 else 0) := by
            rw [← sum_subtype_ne_eq u
              (fun z : Y ↦ qsdProb hIrrSub z * (if z ≠ u then P z w.1 else 0)) (by simp)]
            refine Finset.sum_congr rfl fun z _ ↦ by simp [z.2, w.2]
          rw [h1, qsdProb_left_eigen hIrrSub w.2]
        simp_rw [hcol, ← Finset.mul_sum,
          sum_subtype_ne_eq u (qsdProb hIrrSub) (qsdProb_self hIrrSub),
          sum_qsdProb hIrrSub, mul_one]
      · have hne : x ≠ u := Ne.symm hu
        simp only [hne, ite_false, mul_zero, add_zero]
        have h1 : ∑ z : Y, qsdProb hIrrSub z * P z u =
            ∑ z : Y, qsdProb hIrrSub z * (if z ≠ x then P z u else 0) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          by_cases hz : z = x <;> simp [hz]
        rw [h1, qsdProb_left_eigen hIrrSub hu]
    have hvec_succ : (qsdProb hIrrSub ᵥ* P ^ (T + 1)) y =
        ∑ u : Y, (qsdProb hIrrSub ᵥ* P ^ T) u * P u y := by
      rw [pow_succ, ← Matrix.vecMul_vecMul]; rfl
    rw [hvec_succ]
    simp_rw [ih, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, ← Finset.mul_sum]
    have h1 : ∑ u : Y, qsdProb hIrrSub u * P u y = (qsdProb hIrrSub ᵥ* P) y := rfl
    have h2 (s : ℕ) (hs : s ∈ Finset.Icc 1 T) :
        ∑ u : Y, (P ^ (T - s)) x u * P u y = (P ^ (T + 1 - s)) x y := by
      have hsT : s ≤ T := (Finset.mem_Icc.mp hs).2
      have hsub : T + 1 - s = (T - s) + 1 := by omega
      rw [hsub, pow_succ, Matrix.mul_apply]
    have hswap : ∑ u : Y,
        ((1 - perronEigenvalue P x) *
          ∑ s ∈ Finset.Icc 1 T, (perronEigenvalue P x) ^ (s - 1) * (P ^ (T - s)) x u) * P u y =
        (1 - perronEigenvalue P x) *
          ∑ s ∈ Finset.Icc 1 T, (perronEigenvalue P x) ^ (s - 1) * (P ^ (T + 1 - s)) x y := by
      simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [← h2 s hs, Finset.mul_sum]
      simp only [Finset.mul_sum, mul_assoc]
    rw [hswap, h1, hstep1 y]
    have hIcc : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel, Nat.sub_self]
    ring

namespace FVTLSequence

variable {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
variable (seq : FVTLSequence X)

/-- Eventual boundedness of the normalized survival tail ratios
$t \mapsto |\mathbb{P}_{\pi^{(n)}}(\tau_{x_n} > t) / \lambda_{x_n}^t - 1|$ when
$[P^{(n)}]_{x_n}$ is irreducible, ensuring the supremum over $t \in \mathbb{N}$ in Theorem 2.1
is genuine. -/
theorem eventually_bddAbove_survivalProb_div (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible) :
    ∀ᶠ n in atTop, BddAbove (Set.range (fun t : ℕ ↦
      |survivalProb (seq.P n) (x n) (seq.pi n) t /
        (perronEigenvalue (seq.P n) (x n)) ^ t - 1|)) := by
  have hPrimEv : ∀ᶠ n in atTop, (submatrixCompl (seq.P n) (x n)).IsPrimitive :=
    seq.eventually_isPrimitive_submatrixCompl x hIrrSub
  filter_upwards [eventually_nonempty_compl_of_tendsto_card seq.hCard, hPrimEv]
    with n hne hPrim_n
  have : Nonempty {y : X n // y ≠ x n} := hne (x n)
  have hdot_pos : 0 < qsdProb (hIrrSub n) ⬝ᵥ rightEigenvecNorm (hIrrSub n) := by
    rw [qsdProb_dot_rightEigenvecNorm]; exact zero_lt_one
  have hlim_s : Tendsto (fun s : ℕ ↦
      |survivalProb (seq.P n) (x n) (seq.pi n) s /
        (perronEigenvalue (seq.P n) (x n)) ^ s - 1|) atTop
      (𝓝 |(seq.pi n ⬝ᵥ rightEigenvecNorm (hIrrSub n)) /
        (qsdProb (hIrrSub n) ⬝ᵥ rightEigenvecNorm (hIrrSub n)) - 1|) := by
    refine Tendsto.abs (Tendsto.sub_const ?_ 1)
    have hdiv := tendsto_survivalProb_div (seq.hP n) (seq.hIrr n) hPrim_n hdot_pos
      (α' := seq.pi n)
    simpa [survivalProb_qsdProb] using hdiv
  exact hlim_s.bddAbove_range

/-- **Theorem 2.1 (`\label{fvtl}`, Eqs. (2.4)–(2.5), First Visit Time Lemma)**: under **(HP 1)**,
**(HP 2)**, and **(HP 3)**, for every sequence $x_n \in \mathcal{X}^{(n)}$ with irreducible
$[P^{(n)}]_{x_n}$,
1. $\sup_{t \ge 0}
   \bigl|\frac{\mathbb{P}_{\pi^{(n)}}(\tau_{x_n} > t)}{\lambda_{x_n}^t} - 1\bigr| \to 0$,
2. $\frac{\lambda_{x_n}}{1 - \pi^{(n)}(x_n) / R_{T(n)}(x_n)} \to 1$. -/
theorem theorem_2_1_fvtl (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible) :
    Tendsto (fun n ↦
      ⨆ t : ℕ, |survivalProb (seq.P n) (x n) (seq.pi n) t /
        (perronEigenvalue (seq.P n) (x n)) ^ t - 1|) atTop (𝓝 0) ∧
    Tendsto (fun n ↦
      perronEigenvalue (seq.P n) (x n) /
        (1 - seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n))) atTop (𝓝 1) := by
  let _ : ∀ n, MeasurableSpace (X n) := fun _ ↦ ⊤
  let _ : ∀ n, MeasurableSingletonClass (X n) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  obtain ⟨η, hη_lim, hev_max⟩ := seq.prop_3_3_uniform_worst_start_bound x hIrrSub
  have hlamT := seq.lemma_3_9_perronEigenvalue_pow_T x hIrrSub
  obtain ⟨_, h1mlam_sim⟩ := seq.prop_3_8_meanHittingTime_qsd x hIrrSub
  let gap : ℕ → ℝ := fun n ↦
    max (1 - (perronEigenvalue (seq.P n) (x n)) ^ seq.T n / (1 + seq.maxRelDiff n))
      (max (((1 - seq.maxRelDiff n -
          (1 - perronEigenvalue (seq.P n) (x n)) * (seq.T n : ℝ) * (1 + η n))⁻¹) - 1)
        (((perronEigenvalue (seq.P n) (x n)) ^ seq.T n)⁻¹ - 1))
  have hgap_lim : Tendsto gap atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦
        1 - (perronEigenvalue (seq.P n) (x n)) ^ seq.T n / (1 + seq.maxRelDiff n))
        atTop (𝓝 0) := by
      have hden : Tendsto (fun n ↦ 1 + seq.maxRelDiff n) atTop (𝓝 1) := by
        have h := seq.tendsto_maxRelDiff.const_add (1 : ℝ)
        rwa [add_zero] at h
      have hdiv := hlamT.div hden one_ne_zero
      rw [div_one] at hdiv
      have hsub := hdiv.const_sub (1 : ℝ)
      rwa [sub_self] at hsub
    have h1mlamT_lim : Tendsto (fun n ↦
        (1 - perronEigenvalue (seq.P n) (x n)) * (seq.T n : ℝ)) atTop (𝓝 0) := by
      have hbd_lim : Tendsto (fun n ↦
          (1 - (perronEigenvalue (seq.P n) (x n)) ^ seq.T n) /
            (perronEigenvalue (seq.P n) (x n)) ^ seq.T n) atTop (𝓝 0) := by
        have hnum : Tendsto (fun n ↦ 1 - (perronEigenvalue (seq.P n) (x n)) ^ seq.T n)
            atTop (𝓝 0) := by
          simpa using hlamT.const_sub (1 : ℝ)
        have hdiv := hnum.div hlamT one_ne_zero
        rwa [zero_div] at hdiv
      refine squeeze_zero' ?_ ?_ hbd_lim
      · filter_upwards [eventually_nonempty_compl_of_tendsto_card seq.hCard] with n hne
        have : Nonempty {y : X n // y ≠ x n} := hne (x n)
        have hlam := perronRoot_submatrixCompl_pos_and_lt_one (seq.hP n) (seq.hIrr n) (x n)
          (hIrrSub n)
        have hlam_lt1 : perronEigenvalue (seq.P n) (x n) < 1 := hlam.2
        exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
      · filter_upwards [eventually_nonempty_compl_of_tendsto_card seq.hCard] with n hne
        have : Nonempty {y : X n // y ≠ x n} := hne (x n)
        have hlam := perronRoot_submatrixCompl_pos_and_lt_one (seq.hP n) (seq.hIrr n) (x n)
          (hIrrSub n)
        have hlam_pos : 0 < perronEigenvalue (seq.P n) (x n) := hlam.1
        have hlam_lt1 : perronEigenvalue (seq.P n) (x n) < 1 := hlam.2
        have hgeom : 1 - (perronEigenvalue (seq.P n) (x n)) ^ seq.T n =
            (1 - perronEigenvalue (seq.P n) (x n)) *
              ∑ j ∈ Finset.range (seq.T n), (perronEigenvalue (seq.P n) (x n)) ^ j := by
          rw [mul_comm, ← geom_sum_mul_neg]
        have hsum_ge : (seq.T n : ℝ) * (perronEigenvalue (seq.P n) (x n)) ^ seq.T n ≤
            ∑ j ∈ Finset.range (seq.T n), (perronEigenvalue (seq.P n) (x n)) ^ j := by
          calc (seq.T n : ℝ) * (perronEigenvalue (seq.P n) (x n)) ^ seq.T n
              = ∑ _ ∈ Finset.range (seq.T n), (perronEigenvalue (seq.P n) (x n)) ^ seq.T n := by
                simp
            _ ≤ ∑ j ∈ Finset.range (seq.T n), (perronEigenvalue (seq.P n) (x n)) ^ j :=
                Finset.sum_le_sum fun j hj ↦
                  pow_le_pow_of_le_one hlam_pos.le hlam_lt1.le (Finset.mem_range.mp hj).le
        rw [le_div_iff₀ (pow_pos hlam_pos _), hgeom]
        nlinarith [hlam_lt1]
    have h2 : Tendsto (fun n ↦
        ((1 - seq.maxRelDiff n -
          (1 - perronEigenvalue (seq.P n) (x n)) * (seq.T n : ℝ) * (1 + η n))⁻¹) - 1)
        atTop (𝓝 0) := by
      have hden : Tendsto (fun n ↦ 1 - seq.maxRelDiff n -
          (1 - perronEigenvalue (seq.P n) (x n)) * (seq.T n : ℝ) * (1 + η n)) atTop (𝓝 1) := by
        have hprod := h1mlamT_lim.mul (hη_lim.const_add (1 : ℝ))
        rw [zero_mul] at hprod
        have hsub := (seq.tendsto_maxRelDiff.const_sub (1 : ℝ)).sub hprod
        rwa [sub_zero, sub_zero] at hsub
      have hinv := (hden.inv₀ one_ne_zero).sub (tendsto_const_nhds (x := (1 : ℝ)))
      rwa [inv_one, sub_self] at hinv
    have h3 : Tendsto (fun n ↦ ((perronEigenvalue (seq.P n) (x n)) ^ seq.T n)⁻¹ - 1)
        atTop (𝓝 0) := by
      have hinv := (hlamT.inv₀ one_ne_zero).sub (tendsto_const_nhds (x := (1 : ℝ)))
      rwa [inv_one, sub_self] at hinv
    simpa [gap] using h1.max (h2.max h3)
  have hsup_lim : Tendsto (fun n ↦
      ⨆ t : ℕ, |survivalProb (seq.P n) (x n) (seq.pi n) t /
        (perronEigenvalue (seq.P n) (x n)) ^ t - 1|) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' ?_ ?_ hgap_lim
    · filter_upwards with n; exact norm_nonneg _
    · filter_upwards [eventually_nonempty_compl_of_tendsto_card seq.hCard, hev_max,
        hlamT.eventually (Ioi_mem_nhds (by norm_num : (7 / 8 : ℝ) < 1)),
        seq.tendsto_maxRelDiff.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        hη_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
        with n hne hmax_bd hlamT_gt hrel_small hη_small
      have : Nonempty {y : X n // y ≠ x n} := hne (x n)
      have hlam := perronRoot_submatrixCompl_pos_and_lt_one
        (seq.hP n) (seq.hIrr n) (x n) (hIrrSub n)
      have hlam_pos : 0 < perronEigenvalue (seq.P n) (x n) := hlam.1
      have hlam_lt1 : perronEigenvalue (seq.P n) (x n) < 1 := hlam.2
      have h1mlamT : (1 - perronEigenvalue (seq.P n) (x n)) * (seq.T n : ℝ) ≤ 1 / 4 := by
        have hgeom : 1 - (perronEigenvalue (seq.P n) (x n)) ^ seq.T n =
            (1 - perronEigenvalue (seq.P n) (x n)) *
              ∑ j ∈ Finset.range (seq.T n), (perronEigenvalue (seq.P n) (x n)) ^ j := by
          rw [mul_comm, ← geom_sum_mul_neg]
        have hsum_ge : (seq.T n : ℝ) * (perronEigenvalue (seq.P n) (x n)) ^ seq.T n ≤
            ∑ j ∈ Finset.range (seq.T n), (perronEigenvalue (seq.P n) (x n)) ^ j := by
          calc (seq.T n : ℝ) * (perronEigenvalue (seq.P n) (x n)) ^ seq.T n
              = ∑ _ ∈ Finset.range (seq.T n), (perronEigenvalue (seq.P n) (x n)) ^ seq.T n := by
                simp
            _ ≤ ∑ j ∈ Finset.range (seq.T n), (perronEigenvalue (seq.P n) (x n)) ^ j :=
                Finset.sum_le_sum fun j hj ↦
                  pow_le_pow_of_le_one hlam_pos.le hlam_lt1.le (Finset.mem_range.mp hj).le
        have hprod_le : (1 - perronEigenvalue (seq.P n) (x n)) *
            ((seq.T n : ℝ) * (perronEigenvalue (seq.P n) (x n)) ^ seq.T n) ≤
            1 - (perronEigenvalue (seq.P n) (x n)) ^ seq.T n := by
          rw [hgeom]
          exact mul_le_mul_of_nonneg_left hsum_ge (by linarith)
        nlinarith [hlamT_gt, hlam_lt1, (Nat.cast_nonneg (seq.T n) : (0 : ℝ) ≤ seq.T n)]
      set c_n := 1 - seq.maxRelDiff n -
        (1 - perronEigenvalue (seq.P n) (x n)) * (seq.T n : ℝ) * (1 + η n)
      have hc_pos : 0 < c_n := by
        have hrel' : seq.maxRelDiff n < 1 / 4 := hrel_small
        have hprod_bd : (1 - perronEigenvalue (seq.P n) (x n)) * (seq.T n : ℝ) * (1 + η n) ≤
            (1 - perronEigenvalue (seq.P n) (x n)) * (seq.T n : ℝ) * (3 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg (by linarith) (Nat.cast_nonneg _))
        dsimp [c_n]
        linarith
      have hpt (t : ℕ) : |survivalProb (seq.P n) (x n) (seq.pi n) t /
          (perronEigenvalue (seq.P n) (x n)) ^ t - 1| ≤ gap n := by
        have hqsd_T_bd (y : X n) :
            (1 - seq.maxRelDiff n) * seq.pi n y ≤ (qsdProb (hIrrSub n) ᵥ* seq.P n ^ seq.T n) y ∧
            (qsdProb (hIrrSub n) ᵥ* seq.P n ^ seq.T n) y ≤
              (1 + seq.maxRelDiff n) * seq.pi n y := by
          simp only [Matrix.vecMul, dotProduct]
          constructor
          · calc (1 - seq.maxRelDiff n) * seq.pi n y
                = ∑ w : X n, qsdProb (hIrrSub n) w * ((1 - seq.maxRelDiff n) * seq.pi n y) := by
                  rw [← Finset.sum_mul, sum_qsdProb (hIrrSub n), one_mul]
              _ ≤ ∑ w : X n, qsdProb (hIrrSub n) w * (seq.P n ^ seq.T n) w y :=
                  Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
                    (seq.pow_T_bounds_of_maxRelDiff n w y).1 (qsdProb_nonneg (hIrrSub n) w)
          · calc ∑ w : X n, qsdProb (hIrrSub n) w * (seq.P n ^ seq.T n) w y
                ≤ ∑ w : X n, qsdProb (hIrrSub n) w * ((1 + seq.maxRelDiff n) * seq.pi n y) :=
                  Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
                    (seq.pow_T_bounds_of_maxRelDiff n w y).2 (qsdProb_nonneg (hIrrSub n) w)
              _ = (1 + seq.maxRelDiff n) * seq.pi n y := by
                  rw [← Finset.sum_mul, sum_qsdProb (hIrrSub n), one_mul]
        have hlow_t : (perronEigenvalue (seq.P n) (x n)) ^ seq.T n / (1 + seq.maxRelDiff n) ≤
            survivalProb (seq.P n) (x n) (seq.pi n) t /
              (perronEigenvalue (seq.P n) (x n)) ^ t := by
          have h1 : (perronEigenvalue (seq.P n) (x n)) ^ (t + seq.T n) ≤
              (1 + seq.maxRelDiff n) * survivalProb (seq.P n) (x n) (seq.pi n) t := by
            calc (perronEigenvalue (seq.P n) (x n)) ^ (t + seq.T n)
                = (perronEigenvalue (seq.P n) (x n)) ^ seq.T n *
                    survivalProb (seq.P n) (x n) (qsdProb (hIrrSub n)) t := by
                  rw [survivalProb_qsdProb, pow_add, mul_comm]
              _ = ∑ y : X n, ((perronEigenvalue (seq.P n) (x n)) ^ seq.T n *
                    qsdProb (hIrrSub n) y) * survivalProbVec (seq.P n) (x n) t y := by
                  simp only [survivalProb_def, Finset.mul_sum, mul_assoc]
              _ ≤ ∑ y : X n, (qsdProb (hIrrSub n) ᵥ* seq.P n ^ seq.T n) y *
                    survivalProbVec (seq.P n) (x n) t y := by
                  refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right ?_
                    (survivalProbVec_nonneg (seq.hP n) (x n) t y)
                  have heq := qsdProb_vecMul_pow_eq (seq.hP n) (hIrrSub n) (seq.T n) y
                  have hrem : 0 ≤ (1 - perronEigenvalue (seq.P n) (x n)) *
                      ∑ s ∈ Finset.Icc 1 (seq.T n),
                        (perronEigenvalue (seq.P n) (x n)) ^ (s - 1) *
                          (seq.P n ^ (seq.T n - s)) (x n) y :=
                    mul_nonneg (by linarith) (Finset.sum_nonneg fun s _ ↦
                      mul_nonneg (pow_nonneg hlam_pos.le (s - 1)) ((pow_mem (seq.hP n) _).1 _ _))
                  linarith
              _ ≤ ∑ y : X n, ((1 + seq.maxRelDiff n) * seq.pi n y) *
                    survivalProbVec (seq.P n) (x n) t y :=
                  Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hqsd_T_bd y).2
                    (survivalProbVec_nonneg (seq.hP n) (x n) t y)
              _ = (1 + seq.maxRelDiff n) * survivalProb (seq.P n) (x n) (seq.pi n) t := by
                  simp only [survivalProb_def, Finset.mul_sum, mul_assoc]
          have h1md_pos : 0 < 1 + seq.maxRelDiff n :=
            add_pos_of_pos_of_nonneg zero_lt_one (seq.maxRelDiff_nonneg n)
          rw [div_le_div_iff₀ h1md_pos (pow_pos hlam_pos t), ← pow_add, add_comm]
          linarith
        have hhigh_t : survivalProb (seq.P n) (x n) (seq.pi n) t /
            (perronEigenvalue (seq.P n) (x n)) ^ t ≤
            max (c_n⁻¹) (((perronEigenvalue (seq.P n) (x n)) ^ seq.T n)⁻¹) := by
          by_cases ht_ge : seq.T n ≤ t
          · refine le_trans ?_ (le_max_left _ _)
            have hup : c_n * survivalProb (seq.P n) (x n) (seq.pi n) t ≤
                (perronEigenvalue (seq.P n) (x n)) ^ t := by
              have h1 : (1 - seq.maxRelDiff n) * survivalProb (seq.P n) (x n) (seq.pi n) t ≤
                  (perronEigenvalue (seq.P n) (x n)) ^ (t + seq.T n) +
                    (1 - perronEigenvalue (seq.P n) (x n)) * (seq.T n : ℝ) *
                      ((1 + η n) * survivalProb (seq.P n) (x n) (seq.pi n) t) := by
                calc (1 - seq.maxRelDiff n) * survivalProb (seq.P n) (x n) (seq.pi n) t
                    = ∑ y : X n, ((1 - seq.maxRelDiff n) * seq.pi n y) *
                        survivalProbVec (seq.P n) (x n) t y := by
                      simp only [survivalProb_def, Finset.mul_sum, mul_assoc]
                  _ ≤ ∑ y : X n, (qsdProb (hIrrSub n) ᵥ* seq.P n ^ seq.T n) y *
                        survivalProbVec (seq.P n) (x n) t y :=
                      Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hqsd_T_bd y).1
                        (survivalProbVec_nonneg (seq.hP n) (x n) t y)
                  _ = ∑ y : X n, ((perronEigenvalue (seq.P n) (x n)) ^ seq.T n *
                        qsdProb (hIrrSub n) y) * survivalProbVec (seq.P n) (x n) t y +
                      (1 - perronEigenvalue (seq.P n) (x n)) *
                        ∑ y : X n, (∑ s ∈ Finset.Icc 1 (seq.T n),
                          (perronEigenvalue (seq.P n) (x n)) ^ (s - 1) *
                            (seq.P n ^ (seq.T n - s)) (x n) y) *
                          survivalProbVec (seq.P n) (x n) t y := by
                      simp_rw [qsdProb_vecMul_pow_eq (seq.hP n) (hIrrSub n) (seq.T n), add_mul,
                        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
                  _ ≤ (perronEigenvalue (seq.P n) (x n)) ^ (t + seq.T n) +
                      (1 - perronEigenvalue (seq.P n) (x n)) * (seq.T n : ℝ) *
                        ((1 + η n) * survivalProb (seq.P n) (x n) (seq.pi n) t) := by
                      refine add_le_add ?_ ?_
                      · have heq : ∑ y : X n, ((perronEigenvalue (seq.P n) (x n)) ^ seq.T n *
                            qsdProb (hIrrSub n) y) * survivalProbVec (seq.P n) (x n) t y =
                            (perronEigenvalue (seq.P n) (x n)) ^ (t + seq.T n) := by
                          calc ∑ y : X n, ((perronEigenvalue (seq.P n) (x n)) ^ seq.T n *
                                qsdProb (hIrrSub n) y) * survivalProbVec (seq.P n) (x n) t y
                              = (perronEigenvalue (seq.P n) (x n)) ^ seq.T n *
                                  survivalProb (seq.P n) (x n) (qsdProb (hIrrSub n)) t := by
                                simp only [survivalProb_def, Finset.mul_sum, mul_assoc]
                            _ = (perronEigenvalue (seq.P n) (x n)) ^ (t + seq.T n) := by
                                rw [survivalProb_qsdProb, pow_add, mul_comm]
                        exact heq.le
                      · rw [mul_assoc (1 - perronEigenvalue (seq.P n) (x n))]
                        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
                        calc ∑ y : X n, (∑ s ∈ Finset.Icc 1 (seq.T n),
                              (perronEigenvalue (seq.P n) (x n)) ^ (s - 1) *
                                (seq.P n ^ (seq.T n - s)) (x n) y) *
                              survivalProbVec (seq.P n) (x n) t y
                            ≤ ∑ y : X n, (∑ s ∈ Finset.Icc 1 (seq.T n),
                                1 * (seq.P n ^ (seq.T n - s)) (x n) y) *
                                ((1 + η n) * survivalProb (seq.P n) (x n) (seq.pi n) t) := by
                              refine Finset.sum_le_sum fun y _ ↦ mul_le_mul ?_
                                (hmax_bd t y ht_ge)
                                (survivalProbVec_nonneg (seq.hP n) (x n) t y)
                                (Finset.sum_nonneg fun s _ ↦ mul_nonneg
                                  zero_le_one ((pow_mem (seq.hP n) _).1 _ _))
                              refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right
                                (pow_le_one₀ hlam_pos.le hlam_lt1.le) ((pow_mem (seq.hP n) _).1 _ _)
                          _ = (seq.T n : ℝ) *
                                ((1 + η n) * survivalProb (seq.P n) (x n) (seq.pi n) t) := by
                              rw [← Finset.sum_mul, Finset.sum_comm]
                              have hrow (s : ℕ) :
                                  ∑ y : X n, 1 * (seq.P n ^ (seq.T n - s)) (x n) y = 1 := by
                                simpa [Matrix.mulVec, dotProduct] using
                                  congrFun (pow_mem (seq.hP n) (seq.T n - s)).2 (x n)
                              simp_rw [hrow]
                              simp
              have hpow_le : (perronEigenvalue (seq.P n) (x n)) ^ (t + seq.T n) ≤
                  (perronEigenvalue (seq.P n) (x n)) ^ t :=
                pow_le_pow_of_le_one hlam_pos.le hlam_lt1.le (Nat.le_add_right t (seq.T n))
              dsimp [c_n]
              linarith
            rw [div_le_iff₀ (pow_pos hlam_pos t), mul_comm]
            exact (le_mul_inv_iff₀ hc_pos).mpr (by linarith)
          · refine le_trans ?_ (le_max_right _ _)
            have ht_lt : t ≤ seq.T n := by omega
            have h1 : survivalProb (seq.P n) (x n) (seq.pi n) t ≤ 1 :=
              survivalProb_le_one (seq.hP n) (x n) (seq.isProbDist_pi n) t
            have h2 : (perronEigenvalue (seq.P n) (x n)) ^ seq.T n ≤
                (perronEigenvalue (seq.P n) (x n)) ^ t :=
              pow_le_pow_of_le_one hlam_pos.le hlam_lt1.le ht_lt
            calc survivalProb (seq.P n) (x n) (seq.pi n) t /
                  (perronEigenvalue (seq.P n) (x n)) ^ t
                ≤ 1 / (perronEigenvalue (seq.P n) (x n)) ^ seq.T n :=
                  div_le_div₀ zero_le_one h1 (pow_pos hlam_pos _) h2
              _ = ((perronEigenvalue (seq.P n) (x n)) ^ seq.T n)⁻¹ := one_div _
        rw [abs_sub_le_iff]
        dsimp [gap]
        constructor
        · have hle_r : survivalProb (seq.P n) (x n) (seq.pi n) t /
              (perronEigenvalue (seq.P n) (x n)) ^ t - 1 ≤
              max (c_n⁻¹ - 1) (((perronEigenvalue (seq.P n) (x n)) ^ seq.T n)⁻¹ - 1) := by
            rcases le_max_iff.mp hhigh_t with h | h
            · exact le_trans (by linarith) (le_max_left _ _)
            · exact le_trans (by linarith) (le_max_right _ _)
          exact hle_r.trans (le_max_right _ _)
        · exact (by linarith : 1 - survivalProb (seq.P n) (x n) (seq.pi n) t /
            (perronEigenvalue (seq.P n) (x n)) ^ t ≤
            1 - (perronEigenvalue (seq.P n) (x n)) ^ seq.T n / (1 + seq.maxRelDiff n)).trans
            (le_max_left _ _)
      have hsup_nn : 0 ≤ ⨆ t : ℕ, |survivalProb (seq.P n) (x n) (seq.pi n) t /
          (perronEigenvalue (seq.P n) (x n)) ^ t - 1| :=
        Real.iSup_nonneg fun _ ↦ abs_nonneg _
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hsup_nn]
      exact ciSup_le hpt
  refine ⟨hsup_lim, ?_⟩
  have hpiR_zero : Tendsto (fun n ↦ seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n))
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
  have hnum_zero : Tendsto (fun n ↦
      seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n) *
        (1 - (1 - perronEigenvalue (seq.P n) (x n)) /
          (seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n)))) atTop (𝓝 0) := by
    have hdiff1 : Tendsto (fun n ↦ 1 - (1 - perronEigenvalue (seq.P n) (x n)) /
        (seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n))) atTop (𝓝 0) := by
      simpa using h1mlam_sim.const_sub (1 : ℝ)
    simpa using hpiR_zero.mul hdiff1
  have hden_one : Tendsto (fun n ↦
      1 - seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n)) atTop (𝓝 1) := by
    simpa using hpiR_zero.const_sub (1 : ℝ)
  have hdiv_zero := hnum_zero.div hden_one one_ne_zero
  rw [zero_div] at hdiv_zero
  have hcongr : ∀ᶠ n in atTop,
      perronEigenvalue (seq.P n) (x n) /
        (1 - seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n)) - 1 =
      (seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n) *
        (1 - (1 - perronEigenvalue (seq.P n) (x n)) /
          (seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n)))) /
        (1 - seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n)) := by
    filter_upwards [seq.hT.eventually_ge_atTop 1,
      hpiR_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n _ hsmall
    have hπ_ne : seq.pi n (x n) ≠ 0 := (seq.pi_pos n (x n)).ne'
    have hR_pos : 0 < expectedReturns (seq.P n) (seq.T n) (x n) :=
      zero_lt_one.trans_le (one_le_expectedReturns (seq.hP n) (seq.T n) (x n))
    have hR_ne : expectedReturns (seq.P n) (seq.T n) (x n) ≠ 0 := hR_pos.ne'
    have hratio_ne : seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n) ≠ 0 :=
      div_ne_zero hπ_ne hR_ne
    have hden_ne : 1 - seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n) ≠ 0 := by linarith
    have hRpi_ne : expectedReturns (seq.P n) (seq.T n) (x n) - seq.pi n (x n) ≠ 0 := by
      have hlt := (div_lt_iff₀ hR_pos).mp hsmall
      linarith
    field_simp [hratio_ne, hden_ne, hRpi_ne]
    ring
  have hsub_lim : Tendsto (fun n ↦
      perronEigenvalue (seq.P n) (x n) /
        (1 - seq.pi n (x n) / expectedReturns (seq.P n) (seq.T n) (x n)) - 1) atTop (𝓝 0) :=
    hdiv_zero.congr' (hcongr.mono fun _ h ↦ h.symm)
  simpa using hsub_lim.const_add (1 : ℝ)

/-- **Theorem 2.1 (`\label{fvtl}`, Eqs. (2.4)–(2.5), uniform over target vertices)**: under
**(HP 1)**, **(HP 2)**, and **(HP 3)**, if $[P^{(n)}]_x$ is irreducible for every
$x \in \mathcal{X}^{(n)}$, both the uniform exponential tail approximation and the eigenvalue
approximation hold uniformly across all $x \in \mathcal{X}^{(n)}$. -/
theorem theorem_2_1_fvtl_uniform_vertex
    (hIrrAll : ∀ n (x : X n), (submatrixCompl (seq.P n) x).IsIrreducible) :
    Tendsto (fun n ↦ Finset.univ.sup' Finset.univ_nonempty (fun x : X n ↦
      ⨆ t : ℕ, |survivalProb (seq.P n) x (seq.pi n) t /
        (perronEigenvalue (seq.P n) x) ^ t - 1|)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ Finset.univ.sup' Finset.univ_nonempty (fun x : X n ↦
      |perronEigenvalue (seq.P n) x /
        (1 - seq.pi n x / expectedReturns (seq.P n) (seq.T n) x) - 1|)) atTop (𝓝 0) := by
  choose x₁ hx₁ using fun n ↦ Finset.exists_mem_eq_sup' (Finset.univ_nonempty :
    (Finset.univ : Finset (X n)).Nonempty)
    (fun x : X n ↦ ⨆ t : ℕ, |survivalProb (seq.P n) x (seq.pi n) t /
      (perronEigenvalue (seq.P n) x) ^ t - 1|)
  choose x₂ hx₂ using fun n ↦ Finset.exists_mem_eq_sup' (Finset.univ_nonempty :
    (Finset.univ : Finset (X n)).Nonempty)
    (fun x : X n ↦ |perronEigenvalue (seq.P n) x /
      (1 - seq.pi n x / expectedReturns (seq.P n) (seq.T n) x) - 1|)
  refine ⟨?_, ?_⟩
  · have h1 := (seq.theorem_2_1_fvtl x₁ (fun n ↦ hIrrAll n (x₁ n))).1
    exact h1.congr fun n ↦ (hx₁ n).2.symm
  · have h2 := tendsto_iff_norm_sub_tendsto_zero.mp
      (seq.theorem_2_1_fvtl x₂ (fun n ↦ hIrrAll n (x₂ n))).2
    simp only [Real.norm_eq_abs] at h2
    exact h2.congr fun n ↦ (hx₂ n).2.symm

/-- **Section 2.2 (`\label{sec:CF}`), Remark 2 (`fvtl_arxiv_26012021.tex:903`)**: combining
Theorem 2.1 (`\label{fvtl}`, Eqs. (2.4)–(2.5)) with Lemma 3.2 (`\label{le:approx}`) gives
$\mathbb{P}_{\mu_T^{y_n}}(\tau_{x_n} > t_n) \sim \lambda_{x_n}^{t_n}$ for any initial vertex
sequence $y_n \in \mathcal{X}^{(n)}$ and any times $t_n \ge 0$. -/
theorem remark_2_fvtl_evolved_start (x y : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible) (t : ℕ → ℕ) :
    Tendsto (fun n ↦
      survivalProb (seq.P n) (x n) (fun z ↦ (seq.P n ^ seq.T n) (y n) z) (t n) /
        (perronEigenvalue (seq.P n) (x n)) ^ (t n)) atTop (𝓝 1) := by
  have h1 := seq.lemma_3_2_approx x y hIrrSub t
  obtain ⟨hsup, _⟩ := seq.theorem_2_1_fvtl x hIrrSub
  have h2 : Tendsto (fun n ↦
      survivalProb (seq.P n) (x n) (seq.pi n) (t n) /
        (perronEigenvalue (seq.P n) (x n)) ^ (t n)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' ?_ ?_ hsup
    · filter_upwards with n; exact norm_nonneg _
    · filter_upwards [seq.eventually_bddAbove_survivalProb_div x hIrrSub] with n hbdd
      rw [Real.norm_eq_abs]
      exact le_ciSup hbdd (t n)
  have hmul := h1.mul h2
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [seq.survivalProb_stationary_pos x hIrrSub] with n hpos
  exact div_mul_div_cancel₀ (hpos (t n)).ne'

/-- **Section 2.2 (`\label{sec:CF}`), Remark 2 (`fvtl_arxiv_26012021.tex:903`), uniform version**:
combining Theorem 2.1 (`\label{fvtl}`, Eqs. (2.4)–(2.5)) with the uniform Lemma 3.2
(`\label{le:approx}`) shows that
$\sup_{y \in \mathcal{X}^{(n)}, \, t \ge 0} \bigl|\mathbb{P}_{\mu_T^y}(\tau_{x_n} > t) /
\lambda_{x_n}^t - 1\bigr| \to 0$. -/
theorem remark_2_fvtl_evolved_start_uniform (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible) :
    Tendsto (fun n ↦ Finset.univ.sup' Finset.univ_nonempty (fun y : X n ↦
      ⨆ t : ℕ, |survivalProb (seq.P n) (x n) (fun z ↦ (seq.P n ^ seq.T n) y z) t /
        (perronEigenvalue (seq.P n) (x n)) ^ t - 1|)) atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun n ↦ Finset.univ.sup' Finset.univ_nonempty (fun y : X n ↦
    ⨆ t : ℕ, |survivalProb (seq.P n) (x n) (fun z ↦ (seq.P n ^ seq.T n) y z) t /
      survivalProb (seq.P n) (x n) (seq.pi n) t - 1|)
  let v : ℕ → ℝ := fun n ↦
    ⨆ t : ℕ, |survivalProb (seq.P n) (x n) (seq.pi n) t /
      (perronEigenvalue (seq.P n) (x n)) ^ t - 1|
  have hu_lim : Tendsto u atTop (𝓝 0) := seq.lemma_3_2_approx_uniform x hIrrSub
  have hv_lim : Tendsto v atTop (𝓝 0) := (seq.theorem_2_1_fvtl x hIrrSub).1
  have hbd_lim : Tendsto (fun n ↦ u n * (v n + 1) + v n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ u n * (v n + 1) + v n) atTop (𝓝 (0 * (0 + 1) + 0)) :=
      (hu_lim.mul (hv_lim.add tendsto_const_nhds)).add hv_lim
    rwa [zero_mul, add_zero] at h1
  refine squeeze_zero' ?_ ?_ hbd_lim
  · filter_upwards with n
    obtain ⟨y₀⟩ := ‹∀ n, Nonempty (X n)› n
    exact (Real.iSup_nonneg fun _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun y : X n ↦
        ⨆ t : ℕ, |survivalProb (seq.P n) (x n) (fun z ↦ (seq.P n ^ seq.T n) y z) t /
          (perronEigenvalue (seq.P n) (x n)) ^ t - 1|) (Finset.mem_univ y₀))
  · filter_upwards [seq.survivalProb_stationary_pos x hIrrSub,
      seq.eventually_bddAbove_survivalProb_div x hIrrSub] with n hpos hbdd_pi
    have hu_nn : 0 ≤ u n := by
      obtain ⟨y₀⟩ := ‹∀ n, Nonempty (X n)› n
      exact (Real.iSup_nonneg fun _ ↦ abs_nonneg _).trans
        (Finset.le_sup' (fun y : X n ↦
          ⨆ t : ℕ, |survivalProb (seq.P n) (x n) (fun z ↦ (seq.P n ^ seq.T n) y z) t /
            survivalProb (seq.P n) (x n) (seq.pi n) t - 1|) (Finset.mem_univ y₀))
    refine Finset.sup'_le _ _ fun y _ ↦ ciSup_le fun t ↦ ?_
    have hbdd_y : BddAbove (Set.range (fun s : ℕ ↦
        |survivalProb (seq.P n) (x n) (fun z ↦ (seq.P n ^ seq.T n) y z) s /
          survivalProb (seq.P n) (x n) (seq.pi n) s - 1|)) := by
      refine ⟨seq.maxRelDiff n, Set.forall_mem_range.mpr fun s ↦ ?_⟩
      have hsurv_pos := hpos s
      have hlow : (1 - seq.maxRelDiff n) * survivalProb (seq.P n) (x n) (seq.pi n) s ≤
          survivalProb (seq.P n) (x n) (fun z ↦ (seq.P n ^ seq.T n) y z) s := by
        simp only [survivalProb_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ ↦ ?_
        have hle := mul_le_mul_of_nonneg_right (seq.pow_T_bounds_of_maxRelDiff n y z).1
          (survivalProbVec_nonneg (seq.hP n) (x n) s z)
        linarith
      have hhigh : survivalProb (seq.P n) (x n) (fun z ↦ (seq.P n ^ seq.T n) y z) s ≤
          (1 + seq.maxRelDiff n) * survivalProb (seq.P n) (x n) (seq.pi n) s := by
        simp only [survivalProb_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ ↦ ?_
        have hle := mul_le_mul_of_nonneg_right (seq.pow_T_bounds_of_maxRelDiff n y z).2
          (survivalProbVec_nonneg (seq.hP n) (x n) s z)
        linarith
      rw [div_sub_one hsurv_pos.ne', abs_div, abs_of_pos hsurv_pos, div_le_iff₀ hsurv_pos, abs_le]
      exact ⟨by linarith, by linarith⟩
    set a := survivalProb (seq.P n) (x n) (fun z ↦ (seq.P n ^ seq.T n) y z) t /
      survivalProb (seq.P n) (x n) (seq.pi n) t
    set b := survivalProb (seq.P n) (x n) (seq.pi n) t /
      (perronEigenvalue (seq.P n) (x n)) ^ t
    have hab : survivalProb (seq.P n) (x n) (fun z ↦ (seq.P n ^ seq.T n) y z) t /
        (perronEigenvalue (seq.P n) (x n)) ^ t = a * b :=
      (div_mul_div_cancel₀ (hpos t).ne').symm
    have ha_bd : |a - 1| ≤ u n :=
      (le_ciSup hbdd_y t).trans
        (Finset.le_sup' (fun y' : X n ↦
          ⨆ s : ℕ, |survivalProb (seq.P n) (x n) (fun z ↦ (seq.P n ^ seq.T n) y' z) s /
            survivalProb (seq.P n) (x n) (seq.pi n) s - 1|) (Finset.mem_univ y))
    have hb_sub : |b - 1| ≤ v n := le_ciSup hbdd_pi t
    have hb_bd : |b| ≤ v n + 1 := by
      have htri : |b| ≤ |b - 1| + |(1 : ℝ)| := by
        have h := abs_add_le (b - 1) 1
        rwa [sub_add_cancel] at h
      rw [abs_one] at htri
      linarith
    have hsplit : a * b - 1 = (a - 1) * b + (b - 1) := by ring
    rw [hab, hsplit]
    calc |(a - 1) * b + (b - 1)|
        ≤ |(a - 1) * b| + |b - 1| := abs_add_le _ _
      _ = |a - 1| * |b| + |b - 1| := by rw [abs_mul]
      _ ≤ u n * (v n + 1) + v n :=
          add_le_add (mul_le_mul ha_bd hb_bd (abs_nonneg _) hu_nn) hb_sub

end FVTLSequence

end RenewalAndFVTL

end Papers.arxiv_2101_10748
