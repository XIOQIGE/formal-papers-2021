module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Deshpande, Rameshwar Pratap, "On
   Subspace Approximation and Subset Selection in Fewer Passes by MCMC Sampling",
   arXiv:2103.11107 (v1), https://arxiv.org/abs/2103.11107. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11107.MixingBounds
public import Papers.arxiv_2103_11107.AdaptiveSampling
public import Papers.arxiv_2103_11107.VolumeSampling

/-!
# Two-Pass $\ell_2$ and $(k + 1)$-Pass $\ell_p$ MCMC Subspace Approximation Guarantees

This module formalizes the Doeblin-Binomial batch contraction engine, the two-pass $(1 +
\varepsilon)$ $\ell_2$ subspace approximation guarantees from $\alpha$-approximate and $(k + 2)$
-approximate volume sampling initializations, and the $(k + 1)$-pass $\ell_p$ subset selection
guarantees from *On Subspace Approximation and Subset Selection in Fewer Passes by MCMC Sampling*
by Amit Deshpande and Rameshwar Pratap (`arXiv:2103.11107v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_11107.mcmcOneRoundExpect_inlierSubsetErrP_two_doeblin_le`,
  `Papers.arxiv_2103_11107.mcmcOneRoundExpect_subsetErrP_two_doeblin_le`,
  `Papers.arxiv_2103_11107.mcmcMultiRoundExpect_succ_right`,
  `Papers.arxiv_2103_11107.mcmcMultiRoundExpect_subsetErrP_two_doeblin_le`,
  `Papers.arxiv_2103_11107.mcmcMultiRoundExpect_subsetErrP_two_doeblin_opt_le`, and
  `Papers.arxiv_2103_11107.mcmcMultiRoundExpect_inlierSubsetErrP_two_doeblin_le`: single-round
  and multi-round Doeblin-Binomial $\ell_2$ MCMC contraction bounds.
* `Papers.arxiv_2103_11107.thm_alpha_iterations_subspace`,
  `Papers.arxiv_2103_11107.thm_alpha_iterations`,
  `Papers.arxiv_2103_11107.thm_alpha_iterations_k_factorial`, and
  `Papers.arxiv_2103_11107.thm_alpha_iterations_via_lemma_induction`: two-pass $(1 +
  \varepsilon)$ $\ell_2$ subspace approximation from $\alpha$-approximate volume sampling.
* `Papers.arxiv_2103_11107.sum_powersetCard_subsetErrP_le_of_tvDistVec`,
  `Papers.arxiv_2103_11107.thm_l2_algo_subspace`, and
  `Papers.arxiv_2103_11107.thm_l2_algo`: Pass-1 total-variation perturbation bound and two-pass
  $(1 + \varepsilon)$ $\ell_2$ subset selection guarantee.
* `Papers.arxiv_2103_11107.thm_lp_mcmc_subspace_opt`,
  `Papers.arxiv_2103_11107.thm_lp_mcmc_subset_selection`, and
  `Papers.arxiv_2103_11107.thm_lp_mcmc_subset_selection_eps`: $(k + 1)$-pass $\ell_p$ MCMC
  subspace approximation and subset selection bounds ($p \ge 1$).

## Source correspondence

* Section 3.2 (`l_p_subspace.tex`, Theorem 5 `thm:alpha-iterations`, lines 285–313):
  `thm_alpha_iterations_subspace`, `thm_alpha_iterations`, `thm_alpha_iterations_k_factorial`,
  `thm_alpha_iterations_via_lemma_induction`.
* Section 3.2 (`l_p_subspace.tex`, Theorem 6 `thm:l2-algo`, lines 315–336):
  `sum_powersetCard_subsetErrP_le_of_tvDistVec`, `thm_l2_algo_subspace`, `thm_l2_algo`.
* Section 3.3 (`l_p_subspace.tex`, lines 338–343): `thm_lp_mcmc_subspace_opt`,
  `thm_lp_mcmc_subset_selection`, `thm_lp_mcmc_subset_selection_eps`.
* Section 4 (`l_p_subspace_outliers.tex`, lines 11–26):
  `mcmcOneRoundExpect_inlierSubsetErrP_two_doeblin_le`,
  `mcmcMultiRoundExpect_inlierSubsetErrP_two_doeblin_le`.
-/

public section

namespace Papers.arxiv_2103_11107

open scoped BigOperators

/-! ### Doeblin-Binomial Batch Decomposition and Single/Multi-Round $\ell_2$ MCMC Contraction -/

private def trueCount : ∀ {t : ℕ}, (Fin t → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, c => if c 0 then trueCount (fun j ↦ c j.succ) + 1 else trueCount (fun j ↦ c j.succ)

private lemma trueCount_zero (c : Fin 0 → Bool) : trueCount c = 0 := rfl

private lemma trueCount_cons_false {t : ℕ} (c : Fin t → Bool) :
    trueCount (Fin.cons false c) = trueCount c := rfl

private lemma trueCount_cons_true {t : ℕ} (c : Fin t → Bool) :
    trueCount (Fin.cons true c) = trueCount c + 1 := rfl

private lemma trueCount_le {t : ℕ} (c : Fin t → Bool) : trueCount c ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => dsimp [trueCount]; have := ih (fun j ↦ c j.succ); split_ifs <;> omega

private lemma batchSet_fin_zero {n : ℕ} (B : Fin 0 → Fin n) : batchSet B = ∅ := by
  ext z; simp [mem_batchSet_iff]

private lemma union_batchSet_cons {n s : ℕ} (U : Finset (Fin n)) (x : Fin n)
    (B : Fin s → Fin n) :
    U ∪ batchSet (Fin.cons x B) = insert x U ∪ batchSet B := by
  ext z
  simp only [Finset.mem_union, Finset.mem_insert, mem_batchSet_iff, Fin.exists_fin_succ,
    Fin.cons_zero, Fin.cons_succ]
  tauto

private lemma sum_fin_congr {n : ℕ} {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (g : ∀ m, (Fin m → Fin n) → ℝ) :
    ∑ B : Fin m₁ → Fin n, g m₁ B = ∑ B : Fin m₂ → Fin n, g m₂ B := by
  subst hm; rfl

private lemma batch_convex_comb_bound {n : ℕ} {π P : Fin n → ℝ} {β : ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hβ0 : 0 ≤ β) (hdom : ∀ x, β * π x ≤ P x)
    (hP_sum : ∑ x : Fin n, P x = 1) (hπ_sum : ∑ x : Fin n, π x = 1)
    {f : Finset (Fin n) → ℝ} (hf_anti : ∀ ⦃U₁ U₂⦄, U₁ ⊆ U₂ → f U₂ ≤ f U₁) :
    ∀ (t : ℕ) (U : Finset (Fin n)),
      ∑ A : Fin t → Fin n, (∏ j : Fin t, P (A j)) * f (U ∪ batchSet A) ≤
        ∑ c : Fin t → Bool,
          β ^ trueCount c * (1 - β) ^ (t - trueCount c) *
            ∑ B : Fin (trueCount c) → Fin n, (∏ r : Fin (trueCount c), π (B r)) *
              f (U ∪ batchSet B)
  | 0, U => by
    have h0 : ∀ g : (Fin 0 → Fin n) → ℝ, ∑ B, g B = g Fin.elim0 :=
      fun g ↦ Fintype.sum_subsingleton g Fin.elim0
    rw [Fintype.sum_subsingleton _ (Fin.elim0 : Fin 0 → Bool), trueCount_zero, h0, h0]
    simp [batchSet_fin_zero]
  | t + 1, U => by
    let R : Fin n → ℝ := fun x ↦ P x - β * π x
    have hR : ∀ x, 0 ≤ R x := fun x ↦ sub_nonneg.mpr (hdom x)
    have hP0 : ∀ x, 0 ≤ P x := fun x ↦ (mul_nonneg hβ0 (hπ x)).trans (hdom x)
    have hR_sum : ∑ x : Fin n, R x = 1 - β := by
      dsimp [R]; rw [Finset.sum_sub_distrib, hP_sum, ← Finset.mul_sum, hπ_sum, mul_one]
    have hlhs :
        ∑ A : Fin (t + 1) → Fin n, (∏ j : Fin (t + 1), P (A j)) * f (U ∪ batchSet A) =
          (∑ x : Fin n, (β * π x) *
              ∑ A' : Fin t → Fin n, (∏ j : Fin t, P (A' j)) * f (insert x U ∪ batchSet A')) +
            ∑ x : Fin n, R x *
              ∑ A' : Fin t → Fin n, (∏ j : Fin t, P (A' j)) * f (insert x U ∪ batchSet A') := by
      rw [← (Fin.consEquiv (fun _ : Fin (t + 1) ↦ Fin n)).sum_comp, Fintype.sum_prod_type,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← add_mul, show β * π x + R x = P x by dsimp [R]; ring, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A' _ ↦ ?_
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        union_batchSet_cons, mul_assoc]
    have htrue_part :
        ∑ x : Fin n, (β * π x) *
            (∑ A' : Fin t → Fin n, (∏ j : Fin t, P (A' j)) * f (insert x U ∪ batchSet A')) ≤
          ∑ c' : Fin t → Bool, β ^ (trueCount c' + 1) * (1 - β) ^ (t - trueCount c') *
            ∑ B : Fin (trueCount c' + 1) → Fin n,
              (∏ r : Fin (trueCount c' + 1), π (B r)) * f (U ∪ batchSet B) := by
      refine (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
        (batch_convex_comb_bound hπ hβ0 hdom hP_sum hπ_sum hf_anti t (insert x U))
        (mul_nonneg hβ0 (hπ x))).trans_eq ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      have hsucc : ∑ B : Fin (trueCount c' + 1) → Fin n,
            (∏ r : Fin (trueCount c' + 1), π (B r)) * f (U ∪ batchSet B) =
          ∑ x : Fin n, ∑ B' : Fin (trueCount c') → Fin n,
            (π x * ∏ r : Fin (trueCount c'), π (B' r)) * f (insert x U ∪ batchSet B') := by
        rw [← (Fin.consEquiv (fun _ : Fin (trueCount c' + 1) ↦ Fin n)).sum_comp,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun B' _ ↦ ?_
        simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
          union_batchSet_cons]
      rw [← Finset.mul_sum, hsucc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B' _ ↦ ?_
      rw [pow_succ]; ring
    have hfalse_part :
        ∑ x : Fin n, R x *
            (∑ A' : Fin t → Fin n, (∏ j : Fin t, P (A' j)) * f (insert x U ∪ batchSet A')) ≤
          ∑ c' : Fin t → Bool, β ^ trueCount c' * (1 - β) ^ ((t - trueCount c') + 1) *
            ∑ B : Fin (trueCount c') → Fin n,
              (∏ r : Fin (trueCount c'), π (B r)) * f (U ∪ batchSet B) := by
      have hmon : ∀ x : Fin n,
          ∑ A' : Fin t → Fin n, (∏ j : Fin t, P (A' j)) * f (insert x U ∪ batchSet A') ≤
            ∑ c' : Fin t → Bool, β ^ trueCount c' * (1 - β) ^ (t - trueCount c') *
              ∑ B : Fin (trueCount c') → Fin n,
                (∏ r : Fin (trueCount c'), π (B r)) * f (U ∪ batchSet B) := fun x ↦
        (Finset.sum_le_sum fun A' _ ↦ mul_le_mul_of_nonneg_left
          (hf_anti (Finset.union_subset_union_left (Finset.subset_insert x U)))
          (Finset.prod_nonneg fun j _ ↦ hP0 (A' j))).trans
          (batch_convex_comb_bound hπ hβ0 hdom hP_sum hπ_sum hf_anti t U)
      refine (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hmon x) (hR x)).trans_eq ?_
      rw [← Finset.sum_mul, hR_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c' _ ↦ by rw [pow_succ]; ring
    rw [hlhs, ← (Fin.consEquiv (fun _ : Fin (t + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    dsimp only [Fin.consEquiv_apply]
    refine (add_le_add htrue_part hfalse_part).trans_eq (congrArg₂ (· + ·) ?_ ?_)
    · refine Finset.sum_congr rfl fun c' _ ↦ ?_
      exact congrArg₂ (· * ·) (by rw [trueCount_cons_true, Nat.succ_sub_succ])
        (sum_fin_congr (trueCount_cons_true c').symm
          (fun m B ↦ (∏ r : Fin m, π (B r)) * f (U ∪ batchSet B)))
    · refine Finset.sum_congr rfl fun c' _ ↦ ?_
      have hc' : trueCount c' ≤ t := trueCount_le c'
      exact congrArg₂ (· * ·)
        (by rw [trueCount_cons_false, show t + 1 - trueCount c' = (t - trueCount c') + 1 by omega])
        (sum_fin_congr (trueCount_cons_false c').symm
          (fun m B ↦ (∏ r : Fin m, π (B r)) * f (U ∪ batchSet B)))

private lemma sum_bernoulli_affine (t : ℕ) (β A B : ℝ) :
    ∑ c : Fin t → Bool,
        β ^ trueCount c * (1 - β) ^ (t - trueCount c) * (A + B * ((t - trueCount c : ℕ) : ℝ)) =
      A + B * (t : ℝ) * (1 - β) := by
  induction t generalizing A with
  | zero => simp [Finset.univ_unique, trueCount]
  | succ t ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (t + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    dsimp only [Fin.consEquiv_apply]
    have htrue :
        ∑ c' : Fin t → Bool,
            β ^ trueCount (Fin.cons true c') * (1 - β) ^ (t + 1 - trueCount (Fin.cons true c')) *
              (A + B * ((t + 1 - trueCount (Fin.cons true c') : ℕ) : ℝ)) =
          β * (A + B * (t : ℝ) * (1 - β)) := by
      rw [← ih A, Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [trueCount_cons_true, Nat.succ_sub_succ, pow_succ]; ring
    have hfalse :
        ∑ c' : Fin t → Bool,
            β ^ trueCount (Fin.cons false c') *
              (1 - β) ^ (t + 1 - trueCount (Fin.cons false c')) *
              (A + B * ((t + 1 - trueCount (Fin.cons false c') : ℕ) : ℝ)) =
          (1 - β) * ((A + B) + B * (t : ℝ) * (1 - β)) := by
      rw [← ih (A + B), Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ ↦ ?_
      have := trueCount_le c'
      rw [trueCount_cons_false, show t + 1 - trueCount c' = (t - trueCount c') + 1 by omega,
        pow_succ, Nat.cast_succ]
      ring
    rw [htrue, hfalse, Nat.cast_succ]; ring

private lemma adaptiveOneRoundExpect_inlier_false_count_le {n d k s t : ℕ}
    (hn : 0 < n) (hk : k ≤ t) (ht : 0 < t) (hst : s ≤ t)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (I S : Finset (Fin n))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V ≤ k) :
    adaptiveOneRoundExpect 2 X s S (inlierSubsetErrP 2 X I) ≤
      inlierErrP 2 X I V +
        ((k : ℝ) / (t : ℝ) + 2 * (((t - s : ℕ) : ℝ) / (t : ℝ))) * subsetErrP 2 X S := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hsub_cast : ((t - s : ℕ) : ℝ) = (t : ℝ) - (s : ℝ) := Nat.cast_sub hst
  by_cases h2s : 2 * s ≤ t
  · have h1_le : 1 ≤ (k : ℝ) / (t : ℝ) + 2 * (((t - s : ℕ) : ℝ) / (t : ℝ)) := by
      have hts : (t : ℝ) ≤ 2 * (((t - s : ℕ) : ℝ)) := by
        rw [hsub_cast]; linarith [show 2 * (s : ℝ) ≤ (t : ℝ) by exact_mod_cast h2s]
      have hdiv : 1 ≤ 2 * (((t - s : ℕ) : ℝ) / (t : ℝ)) := by
        rw [← mul_div_assoc, one_le_div ht_pos]; exact hts
      linarith [show (0 : ℝ) ≤ (k : ℝ) / (t : ℝ) by positivity]
    have hbase : adaptiveOneRoundExpect 2 X s S (inlierSubsetErrP 2 X I) ≤ subsetErrP 2 X S := by
      rw [adaptiveOneRoundExpect_def]
      refine (Finset.sum_le_sum fun B _ ↦ mul_le_mul_of_nonneg_left
        ((inlierSubsetErrP_anti (by norm_num : (0 : ℝ) ≤ 2) X I Finset.subset_union_left).trans
          (inlierSubsetErrP_le_subsetErrP 2 X I S))
        (adaptiveBatchProb_nonneg 2 X S B)).trans_eq ?_
      rw [← Finset.sum_mul, sum_adaptiveBatchProb 2 X S hn, one_mul]
    linarith [mul_le_mul_of_nonneg_right h1_le (subsetErrP_nonneg 2 X S),
      inlierErrP_nonneg 2 X I V]
  · have hs_pos : 0 < s := by omega
    have hs_cast_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
    have hks_le : (k : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (show k ≤ 2 * s by omega)
    have hdiv_le : (k : ℝ) / (s : ℝ) ≤
        (k : ℝ) / (t : ℝ) + 2 * (((t - s : ℕ) : ℝ) / (t : ℝ)) := by
      rw [hsub_cast, ← sub_nonneg]
      have hid : ((k : ℝ) / (t : ℝ) + 2 * (((t : ℝ) - (s : ℝ)) / (t : ℝ))) -
            (k : ℝ) / (s : ℝ) =
          ((2 * (s : ℝ) - (k : ℝ)) * ((t : ℝ) - (s : ℝ))) / ((s : ℝ) * (t : ℝ)) := by
        have : (s : ℝ) ≠ 0 := hs_cast_pos.ne'; have : (t : ℝ) ≠ 0 := ht_pos.ne'
        field_simp; ring
      rw [hid]
      exact div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr (Nat.cast_le.mpr hst)))
        (by positivity)
    exact (adaptiveOneRoundExpect_inlierSubsetErrP_two_le X hs_pos I S V hV).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiv_le (subsetErrP_nonneg 2 X S)))

private lemma two_mul_ratio_exp_neg_le {m : ℕ} (hm : (1 : ℝ) < (m : ℝ)) (r : ℝ) :
    2 * r * Real.exp (-(((m : ℝ) - 1) * r / 2)) ≤ 4 / (Real.exp 1 * ((m : ℝ) - 1)) := by
  have hm1 : 0 < (m : ℝ) - 1 := sub_pos.mpr hm
  let u := ((m : ℝ) - 1) * r / 2
  have hu : u * Real.exp (-u) ≤ 1 / Real.exp 1 := by
    refine (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (u - 1)] :
      u ≤ Real.exp (u - 1)) (Real.exp_pos (-u)).le).trans_eq ?_
    rw [← Real.exp_add, show u - 1 + -u = -1 by ring, Real.exp_neg, one_div]
  have hmul := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4 / ((m : ℝ) - 1))
  have hlhs : (4 / ((m : ℝ) - 1)) * (u * Real.exp (-u)) =
      2 * r * Real.exp (-(((m : ℝ) - 1) * r / 2)) := by dsimp [u]; field_simp; ring
  have hrhs : (4 / ((m : ℝ) - 1)) * (1 / Real.exp 1) = 4 / (Real.exp 1 * ((m : ℝ) - 1)) := by
    rw [div_mul_div_comm, mul_one, mul_comm ((m : ℝ) - 1)]
  linarith

/-- Single-round Doeblin-Binomial $\ell_2$ MCMC contraction bound over an inlier subset
$I \subseteq [n]$: for $k \le t$, $t > 0$, $m > 1$, $\tilde{S} \subseteq S$, and any subspace $V$
of dimension at most $k$, sampling a batch of $t$ independent $m$-step MCMC walks with pivot
$\tilde{S}$ and target $S$ yields expected inlier squared error at most
$\mathrm{inlierErrP}(2, \mathcal{X}, I, V) + \frac{k}{t} \mathrm{err}_2(\mathcal{X}, S) +
\frac{4}{e (m - 1)} \mathrm{err}_2(\mathcal{X}, \tilde{S})$. -/
theorem mcmcOneRoundExpect_inlierSubsetErrP_two_doeblin_le {n d k t m : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hk : k ≤ t) (ht : 0 < t)
    (hm : (1 : ℝ) < (m : ℝ)) (I : Finset (Fin n)) {S_tilde S : Finset (Fin n)}
    (hsub : S_tilde ⊆ S) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hV : Module.finrank ℝ V ≤ k) :
    mcmcOneRoundExpect 2 X S_tilde t m S (inlierSubsetErrP 2 X I) ≤
      inlierErrP 2 X I V + ((k : ℝ) / (t : ℝ)) * subsetErrP 2 X S +
        (4 / (Real.exp 1 * ((m : ℝ) - 1))) * subsetErrP 2 X S_tilde := by
  have hm1_pos : 0 < (m : ℝ) - 1 := sub_pos.mpr hm
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hrhs_nonneg :
      0 ≤ inlierErrP 2 X I V + ((k : ℝ) / (t : ℝ)) * subsetErrP 2 X S +
        (4 / (Real.exp 1 * ((m : ℝ) - 1))) * subsetErrP 2 X S_tilde :=
    add_nonneg (add_nonneg (inlierErrP_nonneg 2 X I V)
      (mul_nonneg (by positivity) (subsetErrP_nonneg 2 X S)))
      (mul_nonneg (by positivity) (subsetErrP_nonneg 2 X S_tilde))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Fin t → Fin 0) := ⟨fun A ↦ Fin.elim0 (A ⟨0, ht⟩)⟩
    rw [mcmcOneRoundExpect_def, Fintype.sum_empty]; exact hrhs_nonneg
  · by_cases herr0 : subsetErrP 2 X S_tilde = 0
    · have hzero : ∀ A : Fin t → Fin n, inlierSubsetErrP 2 X I (S ∪ batchSet A) = 0 := fun A ↦
        le_antisymm ((inlierSubsetErrP_le_subsetErrP 2 X I _).trans
          ((subsetErrP_anti (by norm_num : (0 : ℝ) ≤ 2) X
            (hsub.trans Finset.subset_union_left)).trans_eq herr0))
          (inlierSubsetErrP_nonneg 2 X I _)
      rw [mcmcOneRoundExpect_def]; simp only [hzero, mul_zero, Finset.sum_const_zero]
      exact hrhs_nonneg
    · have herr_pos : 0 < subsetErrP 2 X S_tilde :=
        lt_of_le_of_ne (subsetErrP_nonneg 2 X S_tilde) (Ne.symm herr0)
      have hm_ge_one : 1 ≤ m := by exact_mod_cast hm.le
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
      let r : ℝ := subsetErrP 2 X S / subsetErrP 2 X S_tilde
      have hr_nonneg : 0 ≤ r := div_nonneg (subsetErrP_nonneg 2 X S) herr_pos.le
      let β : ℝ := 1 - Real.exp (-(((m : ℝ) - 1) * r / 2))
      have hβ0 : 0 ≤ β := by
        dsimp [β]; linarith [Real.exp_le_one_iff.mpr (show -(((m : ℝ) - 1) * r / 2) ≤ 0 by
          nlinarith)]
      have h1_sub_β : 1 - β = Real.exp (-(((m : ℝ) - 1) * r / 2)) := by dsimp [β]; ring
      have hconv :
          mcmcOneRoundExpect 2 X S_tilde t m S (inlierSubsetErrP 2 X I) ≤
            ∑ c : Fin t → Bool, β ^ trueCount c * (1 - β) ^ (t - trueCount c) *
              adaptiveOneRoundExpect 2 X (trueCount c) S (inlierSubsetErrP 2 X I) := by
        rw [mcmcOneRoundExpect_def]; simp_rw [mcmcBatchProb_def]
        refine (batch_convex_comb_bound (adaptivePointProb_nonneg 2 X S) hβ0
          (mcmcPointProb_doeblin_domination_div_subsetErrP X hn (by norm_num : (0 : ℝ) ≤ 2)
            hm_ge_one hsub herr_pos)
          (sum_mcmcPointProb 2 X S_tilde S m hn) (sum_adaptivePointProb 2 X S hn)
          (fun _ _ h ↦ inlierSubsetErrP_anti (by norm_num : (0 : ℝ) ≤ 2) X I h) t S).trans_eq ?_
        refine Finset.sum_congr rfl fun c _ ↦ congrArg _ ?_
        rw [adaptiveOneRoundExpect_def]
        exact Finset.sum_congr rfl fun B _ ↦ by rw [adaptiveBatchProb_def]
      have hwt_nonneg : ∀ c : Fin t → Bool,
          0 ≤ β ^ trueCount c * (1 - β) ^ (t - trueCount c) := fun c ↦ by
        rw [h1_sub_β]; exact mul_nonneg (pow_nonneg hβ0 _) (pow_nonneg (Real.exp_pos _).le _)
      have hsum_c :
          mcmcOneRoundExpect 2 X S_tilde t m S (inlierSubsetErrP 2 X I) ≤
            inlierErrP 2 X I V + ((k : ℝ) / (t : ℝ)) * subsetErrP 2 X S +
              2 * (1 - β) * subsetErrP 2 X S := by
        refine hconv.trans ((Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
          (adaptiveOneRoundExpect_inlier_false_count_le hn hk ht (trueCount_le c) X I S V hV)
          (hwt_nonneg c)).trans_eq ?_)
        have hrew : ∀ c : Fin t → Bool,
            β ^ trueCount c * (1 - β) ^ (t - trueCount c) *
                (inlierErrP 2 X I V +
                  ((k : ℝ) / (t : ℝ) + 2 * (((t - trueCount c : ℕ) : ℝ) / (t : ℝ))) *
                    subsetErrP 2 X S) =
              β ^ trueCount c * (1 - β) ^ (t - trueCount c) *
                ((inlierErrP 2 X I V + ((k : ℝ) / (t : ℝ)) * subsetErrP 2 X S) +
                  (2 * subsetErrP 2 X S / (t : ℝ)) * ((t - trueCount c : ℕ) : ℝ)) :=
          fun _ ↦ by ring
        simp_rw [hrew, sum_bernoulli_affine]
        have : (t : ℝ) ≠ 0 := ht_pos.ne'; field_simp
      have htail :
          2 * (1 - β) * subsetErrP 2 X S ≤
            (4 / (Real.exp 1 * ((m : ℝ) - 1))) * subsetErrP 2 X S_tilde := by
        rw [h1_sub_β, show subsetErrP 2 X S = r * subsetErrP 2 X S_tilde from
          (div_mul_cancel₀ _ herr_pos.ne').symm,
          show 2 * Real.exp (-(((m : ℝ) - 1) * r / 2)) * (r * subsetErrP 2 X S_tilde) =
            (2 * r * Real.exp (-(((m : ℝ) - 1) * r / 2))) * subsetErrP 2 X S_tilde by ring]
        exact mul_le_mul_of_nonneg_right (two_mul_ratio_exp_neg_le hm r) herr_pos.le
      linarith

/-- Single-round Doeblin-Binomial $\ell_2$ MCMC contraction bound over the full dataset:
for $k \le t$, $t > 0$, $m > 1$, $\tilde{S} \subseteq S$, and any subspace $V$ of dimension at
most $k$, sampling a batch of $t$ independent $m$-step MCMC walks with pivot $\tilde{S}$ and
target $S$ yields expected squared error at most $\mathrm{err}_2(\mathcal{X}, V) +
\frac{k}{t} \mathrm{err}_2(\mathcal{X}, S) + \frac{4}{e (m - 1)}
\mathrm{err}_2(\mathcal{X}, \tilde{S})$. -/
theorem mcmcOneRoundExpect_subsetErrP_two_doeblin_le {n d k t m : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hk : k ≤ t) (ht : 0 < t)
    (hm : (1 : ℝ) < (m : ℝ)) {S_tilde S : Finset (Fin n)} (hsub : S_tilde ⊆ S)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V ≤ k) :
    mcmcOneRoundExpect 2 X S_tilde t m S (subsetErrP 2 X) ≤
      errP 2 X V + ((k : ℝ) / (t : ℝ)) * subsetErrP 2 X S +
        (4 / (Real.exp 1 * ((m : ℝ) - 1))) * subsetErrP 2 X S_tilde := by
  have huniv : inlierSubsetErrP 2 X Finset.univ = subsetErrP 2 X :=
    funext (inlierSubsetErrP_univ 2 X)
  simpa [huniv, inlierErrP_univ] using
    mcmcOneRoundExpect_inlierSubsetErrP_two_doeblin_le X hk ht hm Finset.univ hsub V hV

/-- Right-step composition identity for multi-round MCMC expectation: $(l + 1)$ rounds of MCMC
sampling expectation equal $l$ rounds applied to the single-round MCMC expectation functional. -/
theorem mcmcMultiRoundExpect_succ_right {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde : Finset (Fin n)) (t m l : ℕ)
    (S : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    mcmcMultiRoundExpect p X S_tilde t m (l + 1) S f =
      mcmcMultiRoundExpect p X S_tilde t m l S
        (fun S₁ ↦ mcmcOneRoundExpect p X S_tilde t m S₁ f) := by
  induction l generalizing S with
  | zero => simp [mcmcMultiRoundExpect_succ, mcmcMultiRoundExpect_zero]
  | succ l ih =>
    rw [mcmcMultiRoundExpect_succ, mcmcMultiRoundExpect_succ (l := l), mcmcOneRoundExpect_def,
      mcmcOneRoundExpect_def]
    exact Finset.sum_congr rfl fun A _ ↦ by rw [ih]

private lemma mcmcMultiRoundExpect_le_add_mul_of_subset {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde : Finset (Fin n)) (t m l : ℕ)
    (S : Finset (Fin n)) {f g : Finset (Fin n) → ℝ} (hn : 0 < n) (a b : ℝ)
    (hfg : ∀ T, S ⊆ T → f T ≤ a + b * g T) :
    mcmcMultiRoundExpect p X S_tilde t m l S f ≤
      a + b * mcmcMultiRoundExpect p X S_tilde t m l S g := by
  induction l generalizing S with
  | zero => simpa only [mcmcMultiRoundExpect_zero] using hfg S (Finset.Subset.refl S)
  | succ l ih =>
    simp only [mcmcMultiRoundExpect_succ, mcmcOneRoundExpect_def]
    refine (Finset.sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left
      (ih (S ∪ batchSet A) fun T hT ↦ hfg T (Finset.subset_union_left.trans hT))
      (mcmcBatchProb_nonneg p X S_tilde S m A hn)).trans_eq ?_
    have hpt : ∀ A : Fin t → Fin n,
        mcmcBatchProb p X S_tilde S m A *
            (a + b * mcmcMultiRoundExpect p X S_tilde t m l (S ∪ batchSet A) g) =
          mcmcBatchProb p X S_tilde S m A * a +
            b * (mcmcBatchProb p X S_tilde S m A *
              mcmcMultiRoundExpect p X S_tilde t m l (S ∪ batchSet A) g) := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_mcmcBatchProb p X S_tilde S m hn, one_mul]

/-- Multi-round Doeblin-Binomial $\ell_2$ MCMC contraction bound: for $k \le t$, $t > 0$,
$m > 1$, any initial subset $S_0 \subseteq [n]$, and any subspace $V$ of dimension at most $k$,
running $l$ rounds of $t$-point $m$-step MCMC sampling with pivot $S_0$ yields expected squared
error at most $(\sum_{j=0}^{l-1} (k/t)^j) (\mathrm{err}_2(\mathcal{X}, V) + \frac{4}{e (m - 1)}
\mathrm{err}_2(\mathcal{X}, S_0)) + (k/t)^l \mathrm{err}_2(\mathcal{X}, S_0)$. -/
theorem mcmcMultiRoundExpect_subsetErrP_two_doeblin_le {n d k t l m : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hk : k ≤ t) (ht : 0 < t)
    (hm : (1 : ℝ) < (m : ℝ)) (S₀ : Finset (Fin n))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V ≤ k) :
    mcmcMultiRoundExpect 2 X S₀ t m l S₀ (subsetErrP 2 X) ≤
      (∑ j ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ j) *
          (errP 2 X V + (4 / (Real.exp 1 * ((m : ℝ) - 1))) * subsetErrP 2 X S₀) +
        ((k : ℝ) / (t : ℝ)) ^ l * subsetErrP 2 X S₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mcmcMultiRoundExpect_eq_sum_trajectory, subsetErrP_def, errP_def]
  · let q : ℝ := (k : ℝ) / (t : ℝ)
    have hq0 : 0 ≤ q := by positivity
    let C : ℝ := errP 2 X V + (4 / (Real.exp 1 * ((m : ℝ) - 1))) * subsetErrP 2 X S₀
    change mcmcMultiRoundExpect 2 X S₀ t m l S₀ (subsetErrP 2 X) ≤
      (∑ j ∈ Finset.range l, q ^ j) * C + q ^ l * subsetErrP 2 X S₀
    induction l with
    | zero => simp
    | succ l ih =>
      rw [mcmcMultiRoundExpect_succ_right]
      have h1 := mcmcMultiRoundExpect_le_add_mul_of_subset 2 X S₀ t m l S₀
        (g := subsetErrP 2 X) hn C q fun S₁ hS₁ ↦
          (mcmcOneRoundExpect_subsetErrP_two_doeblin_le X hk ht hm hS₁ V hV).trans_eq
            (by dsimp [C, q]; ring)
      refine (h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hq0))).trans_eq ?_
      have hgeom : 1 + q * ∑ j ∈ Finset.range l, q ^ j = ∑ j ∈ Finset.range (l + 1), q ^ j := by
        rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ (pow_succ' q j).symm
      rw [pow_succ']; linear_combination C * hgeom

/-- Optimal-subspace form of the multi-round Doeblin-Binomial $\ell_2$ MCMC contraction bound
against `optSubspaceErrP 2 X k`. -/
theorem mcmcMultiRoundExpect_subsetErrP_two_doeblin_opt_le {n d k t l m : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hk : k ≤ t) (ht : 0 < t)
    (hm : (1 : ℝ) < (m : ℝ)) (S₀ : Finset (Fin n)) :
    mcmcMultiRoundExpect 2 X S₀ t m l S₀ (subsetErrP 2 X) ≤
      (∑ j ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ j) *
          (optSubspaceErrP 2 X k + (4 / (Real.exp 1 * ((m : ℝ) - 1))) * subsetErrP 2 X S₀) +
        ((k : ℝ) / (t : ℝ)) ^ l * subsetErrP 2 X S₀ := by
  rcases l with _ | l
  · simp
  · let G : ℝ := ∑ j ∈ Finset.range (l + 1), ((k : ℝ) / (t : ℝ)) ^ j
    have hG_pos : 0 < G := by
      dsimp [G]; rw [Finset.sum_range_succ']
      have : 0 ≤ ∑ x ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ (x + 1) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith [show (((k : ℝ) / (t : ℝ)) ^ 0 : ℝ) = 1 from pow_zero _]
    let B : ℝ := G * ((4 / (Real.exp 1 * ((m : ℝ) - 1))) * subsetErrP 2 X S₀) +
      ((k : ℝ) / (t : ℝ)) ^ (l + 1) * subsetErrP 2 X S₀
    have hle_inf :
        (mcmcMultiRoundExpect 2 X S₀ t m (l + 1) S₀ (subsetErrP 2 X) - B) / G ≤
          optSubspaceErrP 2 X k := by
      rw [optSubspaceErrP_def]; refine le_csInf ⟨errP 2 X ⊥, ⊥, by simp, rfl⟩ ?_
      rintro _ ⟨V, hV, rfl⟩; rw [div_le_iff₀ hG_pos]
      have h := mcmcMultiRoundExpect_subsetErrP_two_doeblin_le (l := l + 1) X hk ht hm S₀ V hV
      dsimp [G, B] at h ⊢; linarith
    rw [div_le_iff₀ hG_pos] at hle_inf; dsimp [G, B] at hle_inf ⊢; linarith

/-- Multi-round Doeblin-Binomial $\ell_2$ MCMC contraction bound over an inlier subset
$I \subseteq [n]$: for $k \le t$, $t > 0$, $l \ge 1$, $m > 1$, and any subspace $V$ of dimension
at most $k$, running $l$ rounds of $t$-point $m$-step MCMC sampling with pivot $S_0$ yields
expected inlier squared error at most $\mathrm{inlierErrP}(2, \mathcal{X}, I, V) +
\frac{k}{t} (\sum_{j=0}^{l-2} (k/t)^j) \mathrm{err}_2(\mathcal{X}, V) +
((\sum_{j=0}^{l-1} (k/t)^j) \frac{4}{e (m - 1)} + (k/t)^l) \mathrm{err}_2(\mathcal{X}, S_0)$. -/
theorem mcmcMultiRoundExpect_inlierSubsetErrP_two_doeblin_le {n d k t l m : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hk : k ≤ t) (ht : 0 < t) (hl : 1 ≤ l)
    (hm : (1 : ℝ) < (m : ℝ)) (I S₀ : Finset (Fin n))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V ≤ k) :
    mcmcMultiRoundExpect 2 X S₀ t m l S₀ (inlierSubsetErrP 2 X I) ≤
      inlierErrP 2 X I V +
        ((k : ℝ) / (t : ℝ)) * (∑ j ∈ Finset.range (l - 1), ((k : ℝ) / (t : ℝ)) ^ j) *
          errP 2 X V +
        ((∑ j ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ j) *
            (4 / (Real.exp 1 * ((m : ℝ) - 1))) +
          ((k : ℝ) / (t : ℝ)) ^ l) * subsetErrP 2 X S₀ := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le' hl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Fin (l' + 1) → Fin t → Fin 0) :=
      ⟨fun A ↦ Fin.elim0 (A ⟨0, Nat.succ_pos l'⟩ ⟨0, ht⟩)⟩
    rw [mcmcMultiRoundExpect_eq_sum_trajectory, Fintype.sum_empty]
    simp [inlierErrP_def, errP_def, subsetErrP_def, Subsingleton.elim I ∅]
  · simp only [Nat.add_sub_cancel]
    let q : ℝ := (k : ℝ) / (t : ℝ)
    have hq0 : 0 ≤ q := by positivity
    let δ_m : ℝ := 4 / (Real.exp 1 * ((m : ℝ) - 1))
    rw [mcmcMultiRoundExpect_succ_right]
    have h1 := mcmcMultiRoundExpect_le_add_mul_of_subset 2 X S₀ t m l' S₀ hn
      (inlierErrP 2 X I V + δ_m * subsetErrP 2 X S₀) q fun S₁ hS₁ ↦
        (mcmcOneRoundExpect_inlierSubsetErrP_two_doeblin_le X hk ht hm I hS₁ V hV).trans_eq
          (add_right_comm _ _ _)
    have hprev := mcmcMultiRoundExpect_subsetErrP_two_doeblin_le (l := l') X hk ht hm S₀ V hV
    refine (h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hprev hq0))).trans_eq ?_
    have hgeom : 1 + q * ∑ j ∈ Finset.range l', q ^ j = ∑ j ∈ Finset.range (l' + 1), q ^ j := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ (pow_succ' q j).symm
    dsimp [q, δ_m] at hgeom ⊢; rw [pow_succ']
    linear_combination δ_m * subsetErrP 2 X S₀ * hgeom

/-! ### Logarithmic, Geometric-Sum, and Two-Pass Walk-Length Aggregation Lemmas -/

private lemma batch_size_bounds_of_eight_mul_div_le {k t : ℕ} {ε : ℝ}
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1) (ht : 8 * (k : ℝ) / ε ≤ (t : ℝ)) :
    k ≤ t ∧ 0 < t ∧ (k : ℝ) / (t : ℝ) ≤ ε / 8 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have ht_gt : 8 * (k : ℝ) < (t : ℝ) := ((lt_div_iff₀ hε0).mpr (by nlinarith)).trans_le ht
  have hk_lt_t : k < t := Nat.cast_lt.mp (by linarith : (k : ℝ) < (t : ℝ))
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hkt_div : (k : ℝ) / (t : ℝ) ≤ ε / 8 := by
    rw [div_le_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [(div_le_iff₀ hε0).mp ht]
  exact ⟨hk_lt_t.le, Nat.pos_of_ne_zero (by omega), hkt_div⟩

private lemma geom_sum_div_le_of_eight_mul_div_le {k t : ℕ} {ε : ℝ} (l : ℕ)
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1) (ht : 8 * (k : ℝ) / ε ≤ (t : ℝ)) :
    (∑ j ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ j ≤ 1 + (1 / 7) * ε) ∧
      (∑ j ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ j ≤ 8 / 7) := by
  obtain ⟨-, -, hkt_le⟩ := batch_size_bounds_of_eight_mul_div_le hk hε0 hε1 ht
  have hgeom_eq : ∀ m : ℕ, (1 - ε / 8) * ∑ j ∈ Finset.range m, (ε / 8) ^ j = 1 - (ε / 8) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hsum_kt_le : ∑ j ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ j ≤
      ∑ j ∈ Finset.range l, (ε / 8) ^ j :=
    Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (by positivity) hkt_le j
  have hsum_eps_le : ∑ j ∈ Finset.range l, (ε / 8) ^ j ≤ 1 + (1 / 7) * ε := by
    have hpow_nonneg : 0 ≤ (ε / 8) ^ l := pow_nonneg (by positivity) l
    exact le_of_mul_le_mul_left (by rw [hgeom_eq l]; nlinarith) (by linarith : 0 < 1 - ε / 8)
  have h1 := hsum_kt_le.trans hsum_eps_le
  exact ⟨h1, h1.trans (by linarith)⟩

private lemma div_pow_le_of_log_div_le {k t l : ℕ} {ε M : ℝ}
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1) (hM : 0 < M)
    (ht : 8 * (k : ℝ) / ε ≤ (t : ℝ)) (hl : Real.log M / Real.log (8 / ε) ≤ (l : ℝ)) :
    ((k : ℝ) / (t : ℝ)) ^ l ≤ 1 / M := by
  obtain ⟨-, -, hkt_le⟩ := batch_size_bounds_of_eight_mul_div_le hk hε0 hε1 ht
  have hlog8_pos : 0 < Real.log (8 / ε) := Real.log_pos ((one_lt_div hε0).mpr (by linarith))
  have hlogM_le : Real.log M ≤ (l : ℝ) * Real.log (8 / ε) := (div_le_iff₀ hlog8_pos).mp hl
  have hpow_eq : (ε / 8) ^ l = Real.exp (-(l : ℝ) * Real.log (8 / ε)) := by
    rw [← Real.exp_log (pow_pos (by positivity : 0 < ε / 8) l), Real.log_pow,
      show ε / 8 = (8 / ε)⁻¹ by field_simp, Real.log_inv]
    ring_nf
  exact (pow_le_pow_left₀ (by positivity) hkt_le l).trans <| hpow_eq.trans_le <|
    (Real.exp_le_exp.mpr (by linarith : -(l : ℝ) * Real.log (8 / ε) ≤ -Real.log M)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log hM, one_div])

private lemma exp_half_le_two_and_exp_one_le_four : Real.exp (1 / 2) ≤ 2 ∧ Real.exp 1 ≤ 4 := by
  have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos (1 / 2 : ℝ)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by linarith
  have hexp1_eq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  exact ⟨hexp_half, by rw [hexp1_eq]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]⟩

private lemma doeblin_walk_coeff_bound {k t l m : ℕ} {ε γ B u : ℝ}
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1) (hγ : 0 < γ) (hB : 0 < B) (hu : 1 < u)
    (ht : 8 * (k : ℝ) / ε ≤ (t : ℝ))
    (hl : Real.log (2 * B / ε) / Real.log (8 / ε) ≤ (l : ℝ))
    (hm : 1 + 128 * (k : ℝ) * γ * Real.log u ^ 2 / (ε ^ 2 * Real.log (8 / ε)) ≤ (m : ℝ))
    (hbound : B * (ε * Real.log (8 / ε)) ≤ 12 * ((k : ℝ) * γ * Real.log u ^ 2)) :
    k ≤ t ∧ 0 < t ∧ (1 : ℝ) < (m : ℝ) ∧
      (∑ j ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ j) +
        ((∑ j ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ j) *
            (4 / (Real.exp 1 * ((m : ℝ) - 1))) +
          ((k : ℝ) / (t : ℝ)) ^ l) * B ≤ 1 + ε := by
  obtain ⟨hkt, ht_pos, -⟩ := batch_size_bounds_of_eight_mul_div_le hk hε0 hε1 ht
  obtain ⟨hG_eps, hG_87⟩ := geom_sum_div_le_of_eight_mul_div_le l hk hε0 hε1 ht
  have h2_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog_u_pos : 0 < Real.log u := Real.log_pos hu
  have hlog8_pos : 0 < Real.log (8 / ε) := Real.log_pos ((one_lt_div hε0).mpr (by linarith))
  let D : ℝ := (k : ℝ) * γ * Real.log u ^ 2
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let M_walk : ℝ := 128 * D / (ε ^ 2 * Real.log (8 / ε))
  have hM_pos : 0 < M_walk := by dsimp [M_walk]; positivity
  have hm_sub : M_walk ≤ (m : ℝ) - 1 := by
    have : 1 + M_walk ≤ (m : ℝ) := by simpa [M_walk, D, mul_assoc] using hm
    linarith
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by linarith
  have hql_mul : ((k : ℝ) / (t : ℝ)) ^ l * B ≤ (1 / 2) * ε := by
    have hpow := div_pow_le_of_log_div_le hk hε0 hε1 (by positivity : 0 < 2 * B / ε) ht hl
    refine (mul_le_mul_of_nonneg_right hpow hB.le).trans_eq ?_
    have : B ≠ 0 := hB.ne'; have : ε ≠ 0 := hε0.ne'; field_simp
  have hwalk_mul :
      (∑ j ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ j) *
          (4 / (Real.exp 1 * ((m : ℝ) - 1))) * B ≤ (3 / 14) * ε := by
    have hdiv_m : 4 / (Real.exp 1 * ((m : ℝ) - 1)) ≤ 4 / (2 * M_walk) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul h2_exp1 hm_sub hM_pos.le (Real.exp_pos 1).le)
    have hsimp_m : 4 / (2 * M_walk) = (ε ^ 2 * Real.log (8 / ε)) / (64 * D) := by
      dsimp [M_walk]
      have : D ≠ 0 := hD_pos.ne'; have : ε ≠ 0 := hε0.ne'
      have : Real.log (8 / ε) ≠ 0 := hlog8_pos.ne'
      field_simp; ring
    have h1 := mul_le_mul (mul_le_mul hG_87 (hdiv_m.trans_eq hsimp_m) (by positivity)
      (by norm_num)) le_rfl hB.le (by positivity)
    have h2 : (8 / 7) * ((ε ^ 2 * Real.log (8 / ε)) / (64 * D)) * B =
        (ε / 56) * ((B * (ε * Real.log (8 / ε))) / D) := by
      have : D ≠ 0 := hD_pos.ne'; field_simp; ring
    have h3 : (B * (ε * Real.log (8 / ε))) / D ≤ 12 := (div_le_iff₀ hD_pos).mpr hbound
    exact h1.trans <| h2.trans_le <|
      (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)
  exact ⟨hkt, ht_pos, hm_gt1, by linarith⟩

private lemma twoPassMcmcExpect_le_of_doeblin_bound {n d k : ℕ} (t l m : ℕ) {B E : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hm : (1 : ℝ) < (m : ℝ))
    {μ : Finset (Fin n) → ℝ} (hμ : IsKSubsetProbDist n k μ)
    (hstep : ∀ S₀, mcmcMultiRoundExpect 2 X S₀ t m l S₀ (subsetErrP 2 X) ≤
      (∑ j ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ j) *
        (E + (4 / (Real.exp 1 * ((m : ℝ) - 1))) * subsetErrP 2 X S₀) +
      ((k : ℝ) / (t : ℝ)) ^ l * subsetErrP 2 X S₀)
    (hinit : ∑ S₀ ∈ Finset.univ.powersetCard k, μ S₀ * subsetErrP 2 X S₀ ≤ B * E) :
    twoPassMcmcExpect 2 X μ t m l (subsetErrP 2 X) ≤
      ((∑ j ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ j) +
        ((∑ j ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ j) *
            (4 / (Real.exp 1 * ((m : ℝ) - 1))) +
          ((k : ℝ) / (t : ℝ)) ^ l) * B) * E := by
  let G : ℝ := ∑ j ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ j
  let δ_m : ℝ := 4 / (Real.exp 1 * ((m : ℝ) - 1))
  let q : ℝ := (k : ℝ) / (t : ℝ)
  have hG_nonneg : 0 ≤ G := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hm1_pos : 0 < (m : ℝ) - 1 := sub_pos.mpr hm
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hcoeff0 : 0 ≤ G * δ_m + q ^ l := by dsimp [δ_m, q]; positivity
  rw [twoPassMcmcExpect_eq_sum_powersetCard 2 X (fun _ ↦ hμ.eq_zero_of_notMem)]
  refine (Finset.sum_le_sum fun S₀ _ ↦ mul_le_mul_of_nonneg_left (hstep S₀)
    (hμ.nonneg S₀)).trans ?_
  have hlin :
      ∑ S₀ ∈ Finset.univ.powersetCard k,
          μ S₀ * (G * (E + δ_m * subsetErrP 2 X S₀) + q ^ l * subsetErrP 2 X S₀) =
        G * E + (G * δ_m + q ^ l) *
          ∑ S₀ ∈ Finset.univ.powersetCard k, μ S₀ * subsetErrP 2 X S₀ := by
    have hpt : ∀ S₀ : Finset (Fin n),
        μ S₀ * (G * (E + δ_m * subsetErrP 2 X S₀) + q ^ l * subsetErrP 2 X S₀) =
          μ S₀ * (G * E) + (G * δ_m + q ^ l) * (μ S₀ * subsetErrP 2 X S₀) := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      hμ.sum_powersetCard, one_mul]
  rw [hlin]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hinit hcoeff0)).trans_eq (by ring)

/-! ### Two-Pass $\ell_2$ Subspace Approximation from $\alpha$-Approximate Volume Sampling -/

/-- Two-pass $(1 + \varepsilon)$ $\ell_2$ subspace approximation guarantee from
$\alpha$-approximate volume sampling initialization against any subspace $V$ of dimension at most
$k$, under walk length
$m \ge 1 + 128 k \alpha \log^2(2\alpha / \varepsilon) / (\varepsilon^2 \log(8 / \varepsilon))$. -/
theorem thm_alpha_iterations_subspace {n d k t l m : ℕ} {ε α : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1)
    {μ : Finset (Fin n) → ℝ} (hμ : IsAlphaApproxVolumeSampling 2 X k α μ)
    (ht : 8 * (k : ℝ) / ε ≤ (t : ℝ))
    (hl : Real.log (2 * α * ((k : ℝ) + 1) / ε) / Real.log (8 / ε) ≤ (l : ℝ))
    (hm : 1 + 128 * (k : ℝ) * α * Real.log (2 * α / ε) ^ 2 /
            (ε ^ 2 * Real.log (8 / ε)) ≤ (m : ℝ))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V ≤ k) :
    twoPassMcmcExpect 2 X μ t m l (subsetErrP 2 X) ≤ (1 + ε) * errP 2 X V := by
  have hα1 : 1 ≤ α := hμ.one_le_alpha
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hexp_half, -⟩ := exp_half_le_two_and_exp_one_le_four
  let u : ℝ := 2 * α / ε
  have hu_gt2 : 2 < u := by dsimp [u]; rw [lt_div_iff₀ hε0]; nlinarith
  have hlog_u_ge : 1 / 2 ≤ Real.log u := by
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) (hexp_half.trans hu_gt2.le)
  have h8_le_u3 : 8 / ε ≤ u ^ 3 := by
    have h8_le_4u : 8 / ε ≤ 4 * u := by
      dsimp [u]; rw [show 4 * (2 * α / ε) = (8 * α) / ε by ring]
      exact div_le_div_of_nonneg_right (by linarith) hε0.le
    exact h8_le_4u.trans (by rw [show u ^ 3 = u ^ 2 * u by ring]; nlinarith)
  have hlog8_le : Real.log (8 / ε) ≤ 3 * Real.log u :=
    (Real.log_le_log (by positivity) h8_le_u3).trans_eq (by rw [Real.log_pow]; push_cast; rfl)
  have hlog8_pos : 0 < Real.log (8 / ε) := Real.log_pos ((one_lt_div hε0).mpr (by linarith))
  have heps_log : ε * Real.log (8 / ε) ≤ 6 * Real.log u ^ 2 := by
    have h1 : ε * Real.log (8 / ε) ≤ 1 * (3 * Real.log u) :=
      mul_le_mul hε1.le hlog8_le hlog8_pos.le zero_le_one
    nlinarith
  let B : ℝ := α * ((k : ℝ) + 1)
  have hB_le : B ≤ 2 * (k : ℝ) * α := by dsimp [B]; nlinarith
  have hbound : B * (ε * Real.log (8 / ε)) ≤ 12 * ((k : ℝ) * α * Real.log u ^ 2) :=
    (mul_le_mul hB_le heps_log (by positivity) (by positivity)).trans_eq (by ring)
  obtain ⟨hkt, ht_pos, hm_gt1, hcoeff⟩ := doeblin_walk_coeff_bound hk hε0 hε1
    (by linarith : 0 < α) (by dsimp [B]; positivity) (by linarith : 1 < u) ht
    (by simpa [B, mul_assoc] using hl) hm hbound
  exact (twoPassMcmcExpect_le_of_doeblin_bound t l m X hm_gt1 hμ.isKSubsetProbDist
    (fun S₀ ↦ mcmcMultiRoundExpect_subsetErrP_two_doeblin_le X hkt ht_pos hm_gt1 S₀ V hV)
    (by simpa [B] using prop_l2_vol X hμ V hV)).trans
    (mul_le_mul_of_nonneg_right hcoeff (errP_nonneg 2 X V))

/-- Two-pass $(1 + \varepsilon)$ $\ell_2$ subspace approximation guarantee from
$\alpha$-approximate volume sampling initialization against `optSubspaceErrP 2 X k`, under
$t \ge 8k / \varepsilon$, $l \ge \log(2\alpha(k + 1) / \varepsilon) / \log(8 / \varepsilon)$, and
$m \ge 1 + 128 k \alpha \log^2(2\alpha / \varepsilon) / (\varepsilon^2 \log(8 / \varepsilon))$. -/
theorem thm_alpha_iterations {n d k t l m : ℕ} {ε α : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1)
    {μ : Finset (Fin n) → ℝ} (hμ : IsAlphaApproxVolumeSampling 2 X k α μ)
    (ht : 8 * (k : ℝ) / ε ≤ (t : ℝ))
    (hl : Real.log (2 * α * ((k : ℝ) + 1) / ε) / Real.log (8 / ε) ≤ (l : ℝ))
    (hm : 1 + 128 * (k : ℝ) * α * Real.log (2 * α / ε) ^ 2 /
            (ε ^ 2 * Real.log (8 / ε)) ≤ (m : ℝ)) :
    twoPassMcmcExpect 2 X μ t m l (subsetErrP 2 X) ≤
      (1 + ε) * optSubspaceErrP 2 X k := by
  have hC : 0 < 1 + ε := by linarith
  rw [← div_le_iff₀' hC, optSubspaceErrP_def]
  refine le_csInf ⟨errP 2 X ⊥, ⊥, by simp, rfl⟩ ?_
  rintro _ ⟨V, hV, rfl⟩
  exact (div_le_iff₀' hC).mpr (thm_alpha_iterations_subspace X hk hε0 hε1 hμ ht hl hm V hV)

/-- $(k + 1)$-pass $(1 + \varepsilon)$ $\ell_2$ subspace approximation specialization when the
initial $k$-subset distribution $\mu$ is a $(k!)$-approximate volume sampling distribution. -/
theorem thm_alpha_iterations_k_factorial {n d k t l m : ℕ} {ε : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1)
    {μ : Finset (Fin n) → ℝ} (hμ : IsAlphaApproxVolumeSampling 2 X k (k.factorial : ℝ) μ)
    (ht : 8 * (k : ℝ) / ε ≤ (t : ℝ))
    (hl : Real.log (2 * (k.factorial : ℝ) * ((k : ℝ) + 1) / ε) / Real.log (8 / ε) ≤ (l : ℝ))
    (hm : 1 + 128 * (k : ℝ) * (k.factorial : ℝ) * Real.log (2 * (k.factorial : ℝ) / ε) ^ 2 /
            (ε ^ 2 * Real.log (8 / ε)) ≤ (m : ℝ)) :
    twoPassMcmcExpect 2 X μ t m l (subsetErrP 2 X) ≤
      (1 + ε) * optSubspaceErrP 2 X k :=
  thm_alpha_iterations X hk hε0 hε1 hμ ht hl hm

/-! ### Pass-1 Total Variation Perturbation and Two-Pass $\ell_2$ Subset Selection -/

/-- Total-variation perturbation bound for Pass-1 $k$-subset volume sampling: if $\mu$ is a
$k$-subset probability distribution within total variation distance $\delta \ge 0$ of exact
$\ell_2$ volume sampling (when `0 < volumeSamplingDenom 2 X k`), and every $k$-subset has error at
most $M$, then $\mathbb{E}_{S \sim \mu}[\mathrm{err}_2(\mathcal{X}, S)] \le
(k + 1) \mathrm{optSubspaceErrP}(2, \mathcal{X}, k) + \delta M$. -/
theorem sum_powersetCard_subsetErrP_le_of_tvDistVec {n d k : ℕ} {δ M : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hdenom : 0 < volumeSamplingDenom 2 X k)
    {μ : Finset (Fin n) → ℝ} (hμ : IsKSubsetProbDist n k μ)
    (htv : ProbabilityTheory.tvDistVec μ (exactVolumeSamplingProb 2 X k) ≤ δ)
    (hM : ∀ S ∈ Finset.univ.powersetCard k, subsetErrP 2 X S ≤ M) :
    ∑ S ∈ Finset.univ.powersetCard k, μ S * subsetErrP 2 X S ≤
      ((k : ℝ) + 1) * optSubspaceErrP 2 X k + δ * M := by
  have hne : (Finset.univ.powersetCard k : Finset (Finset (Fin n))).Nonempty := by
    by_contra hempty
    rw [volumeSamplingDenom_def, Finset.not_nonempty_iff_eq_empty.mp hempty,
      Finset.sum_empty] at hdenom
    exact lt_irrefl 0 hdenom
  obtain ⟨S₁, hS₁⟩ := hne
  have hM_nonneg : 0 ≤ M := (subsetErrP_nonneg 2 X S₁).trans (hM S₁ hS₁)
  let g : Finset (Fin n) → ℝ := fun S ↦
    if S ∈ Finset.univ.powersetCard k then subsetErrP 2 X S else 0
  have hg0 : ∀ S, 0 ≤ g S := fun S ↦ by dsimp [g]; split_ifs; exacts [subsetErrP_nonneg 2 X S,
    le_rfl]
  have hgM : ∀ S, g S ≤ M := fun S ↦ by dsimp [g]; split_ifs with hS; exacts [hM S hS, hM_nonneg]
  have hexact_prob := isAlphaApproxVolumeSampling_exactVolumeSamplingProb 2 X k hdenom
  have hdiff := sum_mul_sub_le_tvDistVec_mul hμ.sum_univ hexact_prob.sum_univ hg0 hgM
    (Finset.univ.powersetCard k)
  have hsum_mu : ∑ S ∈ Finset.univ.powersetCard k, μ S * g S =
      ∑ S ∈ Finset.univ.powersetCard k, μ S * subsetErrP 2 X S :=
    Finset.sum_congr rfl fun S hS ↦ by simp only [g, hS, ↓reduceIte]
  have hsum_ex : ∑ S ∈ Finset.univ.powersetCard k, exactVolumeSamplingProb 2 X k S * g S =
      ∑ S ∈ Finset.univ.powersetCard k, exactVolumeSamplingProb 2 X k S * subsetErrP 2 X S :=
    Finset.sum_congr rfl fun S hS ↦ by simp only [g, hS, ↓reduceIte]
  rw [hsum_mu, hsum_ex] at hdiff
  linarith [mul_le_mul_of_nonneg_right htv hM_nonneg, prop_l2_vol_opt_exact (k := k) X]

private lemma l2_algo_coeff_bound {k t l m : ℕ} {ε : ℝ}
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht : 8 * (k : ℝ) / ε ≤ (t : ℝ))
    (hl : Real.log (2 * ((k : ℝ) + 2) / ε) / Real.log (8 / ε) ≤ (l : ℝ))
    (hm : 1 + 128 * (k : ℝ) * Real.log (2 * ((k : ℝ) + 2) / ε) ^ 2 /
            (ε ^ 2 * Real.log (8 / ε)) ≤ (m : ℝ)) :
    k ≤ t ∧ 0 < t ∧ (1 : ℝ) < (m : ℝ) ∧
      (∑ j ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ j) +
        ((∑ j ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ j) *
            (4 / (Real.exp 1 * ((m : ℝ) - 1))) +
          ((k : ℝ) / (t : ℝ)) ^ l) * ((k : ℝ) + 2) ≤ 1 + ε := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨-, hexp1_le4⟩ := exp_half_le_two_and_exp_one_le_four
  let w : ℝ := 2 * ((k : ℝ) + 2) / ε
  have hw_gt6 : 6 < w := by dsimp [w]; rw [lt_div_iff₀ hε0]; nlinarith
  have hlog_w_ge1 : 1 ≤ Real.log w := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have h8_le_w2 : 8 / ε ≤ w ^ 2 := by
    have h6_le_w : 6 / ε ≤ w := div_le_div_of_nonneg_right (by linarith) hε0.le
    have h8_le_36 : 8 / ε ≤ (6 / ε) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hε0 (pow_pos hε0 2)]; nlinarith
    exact h8_le_36.trans (pow_le_pow_left₀ (by positivity) h6_le_w 2)
  have hlog8_le : Real.log (8 / ε) ≤ 2 * Real.log w :=
    (Real.log_le_log (by positivity) h8_le_w2).trans_eq (by rw [Real.log_pow]; push_cast; rfl)
  have hlog8_pos : 0 < Real.log (8 / ε) := Real.log_pos ((one_lt_div hε0).mpr (by linarith))
  have heps_log : ε * Real.log (8 / ε) ≤ 2 * Real.log w ^ 2 := by
    have h1 : ε * Real.log (8 / ε) ≤ 1 * (2 * Real.log w) :=
      mul_le_mul hε1.le hlog8_le hlog8_pos.le zero_le_one
    nlinarith
  have hbound : ((k : ℝ) + 2) * (ε * Real.log (8 / ε)) ≤ 12 * ((k : ℝ) * 1 * Real.log w ^ 2) := by
    have hmul := mul_le_mul (by linarith : (k : ℝ) + 2 ≤ 3 * (k : ℝ)) heps_log (by positivity)
      (by positivity)
    nlinarith
  exact doeblin_walk_coeff_bound hk hε0 hε1 zero_lt_one (by positivity) (by linarith : 1 < w) ht
    hl (by simpa [w] using hm) hbound

/-- Subspace form of the two-pass $(1 + \varepsilon)$ $\ell_2$ subset selection guarantee: for any
$k$-subset probability distribution $\mu$ satisfying $\mathbb{E}_{S \sim \mu}[\mathrm{err}_2(
\mathcal{X}, S)] \le (k + 2) \mathrm{err}_2(\mathcal{X}, V)$ against a subspace $V$ of dimension
at most $k$, running $l \ge \log(2(k + 2) / \varepsilon) / \log(8 / \varepsilon)$ rounds of
$t \ge 8k / \varepsilon$ walks of length
$m \ge 1 + 128 k \log^2(2(k + 2) / \varepsilon) / (\varepsilon^2 \log(8 / \varepsilon))$ yields
expected error at most $(1 + \varepsilon) \mathrm{err}_2(\mathcal{X}, V)$. -/
theorem thm_l2_algo_subspace {n d k t l m : ℕ} {ε : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1)
    {μ : Finset (Fin n) → ℝ} (hμ : IsKSubsetProbDist n k μ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V ≤ k)
    (hinit : ∑ S ∈ Finset.univ.powersetCard k, μ S * subsetErrP 2 X S ≤
      ((k : ℝ) + 2) * errP 2 X V)
    (ht : 8 * (k : ℝ) / ε ≤ (t : ℝ))
    (hl : Real.log (2 * ((k : ℝ) + 2) / ε) / Real.log (8 / ε) ≤ (l : ℝ))
    (hm : 1 + 128 * (k : ℝ) * Real.log (2 * ((k : ℝ) + 2) / ε) ^ 2 /
            (ε ^ 2 * Real.log (8 / ε)) ≤ (m : ℝ)) :
    twoPassMcmcExpect 2 X μ t m l (subsetErrP 2 X) ≤ (1 + ε) * errP 2 X V := by
  obtain ⟨hkt, ht_pos, hm_gt1, hcoeff⟩ := l2_algo_coeff_bound hk hε0 hε1 ht hl hm
  exact (twoPassMcmcExpect_le_of_doeblin_bound t l m X hm_gt1 hμ
    (fun S₀ ↦ mcmcMultiRoundExpect_subsetErrP_two_doeblin_le X hkt ht_pos hm_gt1 S₀ V hV)
    hinit).trans (mul_le_mul_of_nonneg_right hcoeff (errP_nonneg 2 X V))

/-- Two-pass $(1 + \varepsilon)$ $\ell_2$ subset selection guarantee against
`optSubspaceErrP 2 X k`: for any $k$-subset probability distribution $\mu$ satisfying
$\mathbb{E}_{S \sim \mu}[\mathrm{err}_2(\mathcal{X}, S)] \le
(k + 2) \mathrm{optSubspaceErrP}(2, \mathcal{X}, k)$, setting $t \ge 8k / \varepsilon$,
$l \ge \log(2(k + 2) / \varepsilon) / \log(8 / \varepsilon)$, and
$m \ge 1 + 128 k \log^2(2(k + 2) / \varepsilon) / (\varepsilon^2 \log(8 / \varepsilon))$ yields
expected squared error at most $(1 + \varepsilon) \mathrm{optSubspaceErrP}(2, \mathcal{X}, k)$. -/
theorem thm_l2_algo {n d k t l m : ℕ} {ε : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1)
    {μ : Finset (Fin n) → ℝ} (hμ : IsKSubsetProbDist n k μ)
    (hinit : ∑ S ∈ Finset.univ.powersetCard k, μ S * subsetErrP 2 X S ≤
      ((k : ℝ) + 2) * optSubspaceErrP 2 X k)
    (ht : 8 * (k : ℝ) / ε ≤ (t : ℝ))
    (hl : Real.log (2 * ((k : ℝ) + 2) / ε) / Real.log (8 / ε) ≤ (l : ℝ))
    (hm : 1 + 128 * (k : ℝ) * Real.log (2 * ((k : ℝ) + 2) / ε) ^ 2 /
            (ε ^ 2 * Real.log (8 / ε)) ≤ (m : ℝ)) :
    twoPassMcmcExpect 2 X μ t m l (subsetErrP 2 X) ≤
      (1 + ε) * optSubspaceErrP 2 X k := by
  obtain ⟨hkt, ht_pos, hm_gt1, hcoeff⟩ := l2_algo_coeff_bound hk hε0 hε1 ht hl hm
  exact (twoPassMcmcExpect_le_of_doeblin_bound t l m X hm_gt1 hμ
    (fun S₀ ↦ mcmcMultiRoundExpect_subsetErrP_two_doeblin_opt_le X hkt ht_pos hm_gt1 S₀)
    hinit).trans (mul_le_mul_of_nonneg_right hcoeff (optSubspaceErrP_nonneg 2 X k))

/-! ### Total-Variation Inductive Pathway and $(k + 1)$-Pass $\ell_p$ Subset Selection -/

private lemma twoPassMcmcExpect_le_sum_adaptive_add_mul {n d k t l m : ℕ} {p ε₁ ε₂ : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 0 ≤ p)
    (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1)
    {μ : Finset (Fin n) → ℝ} (hμ : IsKSubsetProbDist n k μ)
    (hm : 1 + (2 / ε₂) * Real.log (1 / ε₁) ≤ (m : ℝ)) :
    twoPassMcmcExpect p X μ t m l (subsetErrP p X) ≤
      (∑ S₀ ∈ Finset.univ.powersetCard k,
        μ S₀ * adaptiveMultiRoundExpect p X t l S₀ (subsetErrP p X)) +
      (ε₁ + ε₂ * (t : ℝ) * (l : ℝ)) *
        ∑ S₀ ∈ Finset.univ.powersetCard k, μ S₀ * subsetErrP p X S₀ := by
  rw [twoPassMcmcExpect_eq_sum_powersetCard p X (fun _ ↦ hμ.eq_zero_of_notMem)]
  refine (Finset.sum_le_sum fun S₀ _ ↦ mul_le_mul_of_nonneg_left
    (lemma_induction_of_le_subsetErrP X hp hε₁ hε₁_lt hε₂ hε₂_lt S₀ hm
      fun S ↦ ⟨subsetErrP_nonneg p X S, le_rfl⟩)
    (hμ.nonneg S₀)).trans_eq ?_
  have hpt : ∀ S₀ : Finset (Fin n),
      μ S₀ * (adaptiveMultiRoundExpect p X t l S₀ (subsetErrP p X) +
          (ε₁ + ε₂ * (t : ℝ) * (l : ℝ)) * subsetErrP p X S₀) =
        μ S₀ * adaptiveMultiRoundExpect p X t l S₀ (subsetErrP p X) +
          (ε₁ + ε₂ * (t : ℝ) * (l : ℝ)) * (μ S₀ * subsetErrP p X S₀) := fun _ ↦ by ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma twoPassMcmcExpect_le_sum_adaptive_add_eps_div {n d k t l m : ℕ} {p ε D : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 0 ≤ p)
    (hε0 : 0 < ε) (hε1 : ε < 1) (ht : 0 < t) (hl : 0 < l) (hD : 1 ≤ D)
    {μ : Finset (Fin n) → ℝ} (hμ : IsKSubsetProbDist n k μ)
    (hm : 1 + (4 * (t : ℝ) * (l : ℝ) * D / ε) * Real.log (2 * D / ε) ≤ (m : ℝ)) :
    twoPassMcmcExpect p X μ t m l (subsetErrP p X) ≤
      (∑ S₀ ∈ Finset.univ.powersetCard k,
        μ S₀ * adaptiveMultiRoundExpect p X t l S₀ (subsetErrP p X)) +
      (ε / D) * ∑ S₀ ∈ Finset.univ.powersetCard k, μ S₀ * subsetErrP p X S₀ := by
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  let ε₁ : ℝ := ε / (2 * D)
  let ε₂ : ℝ := ε / (2 * (t : ℝ) * (l : ℝ) * D)
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; positivity
  have hε₁_lt1 : ε₁ < 1 := by dsimp [ε₁]; rw [div_lt_one (by linarith)]; linarith
  have hε₂_pos : 0 < ε₂ := by dsimp [ε₂]; positivity
  have hε₂_lt1 : ε₂ < 1 := by
    dsimp [ε₂]; have htl := one_le_mul_of_one_le_of_one_le ht1 hl1
    rw [div_lt_one (by nlinarith)]; nlinarith
  have hm_ind : 1 + (2 / ε₂) * Real.log (1 / ε₁) ≤ (m : ℝ) := by
    have heq : (2 / ε₂) * Real.log (1 / ε₁) =
        (4 * (t : ℝ) * (l : ℝ) * D / ε) * Real.log (2 * D / ε) := by
      dsimp [ε₁, ε₂]
      have : (t : ℝ) ≠ 0 := by positivity
      have : (l : ℝ) ≠ 0 := by positivity
      have : D ≠ 0 := by positivity
      have : ε ≠ 0 := hε0.ne'
      rw [show 1 / (ε / (2 * D)) = 2 * D / ε by field_simp]
      field_simp; ring
    linarith
  have hsum_eps : ε₁ + ε₂ * (t : ℝ) * (l : ℝ) = ε / D := by
    dsimp [ε₁, ε₂]
    have : (t : ℝ) ≠ 0 := by positivity
    have : (l : ℝ) ≠ 0 := by positivity
    have : D ≠ 0 := by positivity
    field_simp; ring
  exact (twoPassMcmcExpect_le_sum_adaptive_add_mul X hp hε₁_pos hε₁_lt1 hε₂_pos hε₂_lt1 hμ
    hm_ind).trans_eq (by rw [hsum_eps])

/-- Direct total-variation inductive proof pathway for two-pass $(1 + \varepsilon)$ $\ell_2$
subspace approximation combining `lemma_induction`, `prop_adaptive_iterations_opt`, and
`prop_l2_vol_opt` with $\varepsilon_1 = \varepsilon / (8 \alpha (k + 1))$ and
$\varepsilon_2 = \varepsilon / (8 t l \alpha (k + 1))$. -/
theorem thm_alpha_iterations_via_lemma_induction {n d k t l m : ℕ} {ε α : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1)
    {μ : Finset (Fin n) → ℝ} (hμ : IsAlphaApproxVolumeSampling 2 X k α μ)
    (ht : 8 * (k : ℝ) / ε ≤ (t : ℝ))
    (hl : Real.log (2 * α * ((k : ℝ) + 1) / ε) / Real.log (8 / ε) ≤ (l : ℝ))
    (hm : 1 + 16 * (t : ℝ) * (l : ℝ) * α * ((k : ℝ) + 1) *
            Real.log (8 * α * ((k : ℝ) + 1) / ε) / ε ≤ (m : ℝ)) :
    twoPassMcmcExpect 2 X μ t m l (subsetErrP 2 X) ≤
      (1 + ε) * optSubspaceErrP 2 X k := by
  have hα1 : 1 ≤ α := hμ.one_le_alpha
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨-, ht_pos, hkt_div⟩ := batch_size_bounds_of_eight_mul_div_le hk hε0 hε1 ht
  let B : ℝ := α * ((k : ℝ) + 1)
  have hB_ge2 : 2 ≤ B := by dsimp [B]; nlinarith
  have hB_pos : 0 < B := by linarith
  have hl_pos : 0 < l := Nat.cast_pos.mp <|
    (div_pos (Real.log_pos ((one_lt_div hε0).mpr (by linarith : ε < 2 * B)))
      (Real.log_pos ((one_lt_div hε0).mpr (by linarith : ε < 8)))).trans_le
      (by simpa [B, mul_assoc] using hl)
  have hm' : 1 + (4 * (t : ℝ) * (l : ℝ) * (4 * B) / ε) * Real.log (2 * (4 * B) / ε) ≤ (m : ℝ) := by
    have heq : 1 + 16 * (t : ℝ) * (l : ℝ) * α * ((k : ℝ) + 1) *
          Real.log (8 * α * ((k : ℝ) + 1) / ε) / ε =
        1 + (4 * (t : ℝ) * (l : ℝ) * (4 * B) / ε) * Real.log (2 * (4 * B) / ε) := by
      dsimp [B]; rw [show 8 * α * ((k : ℝ) + 1) = 2 * (4 * (α * ((k : ℝ) + 1))) by ring]; ring
    linarith
  have hbase := twoPassMcmcExpect_le_sum_adaptive_add_eps_div X (by norm_num : (0 : ℝ) ≤ 2) hε0
    hε1 ht_pos hl_pos (by linarith : 1 ≤ 4 * B) hμ.isKSubsetProbDist hm'
  have h2kt : 2 * (k : ℝ) / (t : ℝ) ≤ ε / 4 := by rw [mul_div_assoc]; linarith
  have hpow : ((k : ℝ) / (t : ℝ)) ^ l ≤ ε / (2 * B) :=
    (div_pow_le_of_log_div_le hk hε0 hε1 (by positivity : 0 < 2 * B / ε) ht
      (by simpa [B, mul_assoc] using hl)).trans_eq
      (by have : B ≠ 0 := hB_pos.ne'; have : ε ≠ 0 := hε0.ne'; field_simp)
  have hadapt_sum :
      ∑ S₀ ∈ Finset.univ.powersetCard k,
          μ S₀ * adaptiveMultiRoundExpect 2 X t l S₀ (subsetErrP 2 X) ≤
        (1 + ε / 4) * optSubspaceErrP 2 X k +
          (ε / (2 * B)) * ∑ S₀ ∈ Finset.univ.powersetCard k, μ S₀ * subsetErrP 2 X S₀ := by
    have hpt : ∀ S₀ : Finset (Fin n),
        adaptiveMultiRoundExpect 2 X t l S₀ (subsetErrP 2 X) ≤
          (1 + ε / 4) * optSubspaceErrP 2 X k + (ε / (2 * B)) * subsetErrP 2 X S₀ := fun S₀ ↦
      (prop_adaptive_iterations_opt (k := k) (l := l) X ht_pos S₀).trans
        (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (optSubspaceErrP_nonneg 2 X k))
          (mul_le_mul_of_nonneg_right hpow (subsetErrP_nonneg 2 X S₀)))
    refine (Finset.sum_le_sum fun S₀ _ ↦ mul_le_mul_of_nonneg_left (hpt S₀)
      (hμ.nonneg S₀)).trans_eq ?_
    have hlin : ∀ S₀ : Finset (Fin n),
        μ S₀ * ((1 + ε / 4) * optSubspaceErrP 2 X k + (ε / (2 * B)) * subsetErrP 2 X S₀) =
          μ S₀ * ((1 + ε / 4) * optSubspaceErrP 2 X k) +
            (ε / (2 * B)) * (μ S₀ * subsetErrP 2 X S₀) := fun _ ↦ by ring
    simp_rw [hlin, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      hμ.sum_powersetCard, one_mul]
  have hvol : ∑ S₀ ∈ Finset.univ.powersetCard k, μ S₀ * subsetErrP 2 X S₀ ≤
      B * optSubspaceErrP 2 X k := by simpa [B] using prop_l2_vol_opt X hμ
  have hcomb :
      (ε / (2 * B)) * (∑ S₀ ∈ Finset.univ.powersetCard k, μ S₀ * subsetErrP 2 X S₀) +
        (ε / (4 * B)) * (∑ S₀ ∈ Finset.univ.powersetCard k, μ S₀ * subsetErrP 2 X S₀) ≤
      (3 * ε / 4) * optSubspaceErrP 2 X k := by
    rw [← add_mul, show ε / (2 * B) + ε / (4 * B) = 3 * ε / (4 * B) by
      have : B ≠ 0 := hB_pos.ne'; field_simp; ring]
    exact (mul_le_mul_of_nonneg_left hvol (by positivity)).trans_eq
      (by have : B ≠ 0 := hB_pos.ne'; field_simp)
  linarith

/-- Expected $\ell_p$ MCMC approximation bound ($p \ge 1$) initialized from $\alpha$-approximate
$\ell_p$ volume sampling: for $\varepsilon_1, \varepsilon_2 \in (0, 1)$ and
$m \ge 1 + \frac{2}{\varepsilon_2} \log \frac{1}{\varepsilon_1}$, $l$ rounds of $t$-point MCMC
sampling stay within $(\varepsilon_1 + \varepsilon_2 t l) \alpha (k + 1)^p
\mathrm{optSubspaceErrP}(p, \mathcal{X}, k)$ of $l$-round adaptive sampling. -/
theorem thm_lp_mcmc_subspace_opt {n d k t l m : ℕ} {p α ε₁ ε₂ : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 1 ≤ p)
    (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1)
    {μ : Finset (Fin n) → ℝ} (hμ : IsAlphaApproxVolumeSampling p X k α μ)
    (hm : 1 + (2 / ε₂) * Real.log (1 / ε₁) ≤ (m : ℝ)) :
    twoPassMcmcExpect p X μ t m l (subsetErrP p X) ≤
      (∑ S₀ ∈ Finset.univ.powersetCard k,
        μ S₀ * adaptiveMultiRoundExpect p X t l S₀ (subsetErrP p X)) +
      (ε₁ + ε₂ * (t : ℝ) * (l : ℝ)) * α * ((k + 1 : ℝ) ^ p) * optSubspaceErrP p X k := by
  refine (twoPassMcmcExpect_le_sum_adaptive_add_mul X (by linarith) hε₁ hε₁_lt hε₂ hε₂_lt
    hμ.isKSubsetProbDist hm).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (thm_lp_volume_sampling_opt X hp hμ) (by positivity))).trans_eq (by ring)

/-- $(k + 1)$-pass $\ell_p$ MCMC subset selection guarantee ($p \ge 1$): starting from any
$\alpha$-approximate $\ell_p$ volume sampling distribution $\mu$ with $\alpha \le k!$, for any
$\varepsilon_1, \varepsilon_2 \in (0, 1)$, $m \ge 1 + \frac{2}{\varepsilon_2} \log \frac{1}{
\varepsilon_1}$, and any $k$-element subset $S^* \subseteq [n]$, $l$ rounds of $t$-point MCMC
sampling incur additive overhead at most
$(\varepsilon_1 + \varepsilon_2 t l) k! (k + 1)^p \mathrm{err}_p(\mathcal{X}, S^*)$ over $l$-round
adaptive sampling. -/
theorem thm_lp_mcmc_subset_selection {n d k t l m : ℕ} {p α ε₁ ε₂ : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 1 ≤ p)
    (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1)
    {μ : Finset (Fin n) → ℝ} (hμ : IsAlphaApproxVolumeSampling p X k α μ)
    (hα : α ≤ (k.factorial : ℝ))
    (hm : 1 + (2 / ε₂) * Real.log (1 / ε₁) ≤ (m : ℝ))
    {S_star : Finset (Fin n)} (hS_star : S_star ∈ Finset.univ.powersetCard k) :
    twoPassMcmcExpect p X μ t m l (subsetErrP p X) ≤
      (∑ S₀ ∈ Finset.univ.powersetCard k,
        μ S₀ * adaptiveMultiRoundExpect p X t l S₀ (subsetErrP p X)) +
      (ε₁ + ε₂ * (t : ℝ) * (l : ℝ)) * (k.factorial : ℝ) * ((k + 1 : ℝ) ^ p) *
        subsetErrP p X S_star := by
  refine (twoPassMcmcExpect_le_sum_adaptive_add_mul X (by linarith) hε₁ hε₁_lt hε₂ hε₂_lt
    hμ.isKSubsetProbDist hm).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (thm_lp_volume_sampling_subset X hp hμ hα hS_star) (by positivity))).trans_eq (by ring)

/-- Multiplicative $(1 + \varepsilon)$ $(k + 1)$-pass $\ell_p$ MCMC subset selection corollary
($p \ge 1$): starting from any $\alpha$-approximate $\ell_p$ volume sampling distribution $\mu$
with $\alpha \le k!$, running $l > 0$ rounds of $t > 0$ MCMC walks of length
$m \ge 1 + \frac{4 t l}{\varepsilon} \log \frac{2}{\varepsilon}$ achieves expected $\ell_p$ subset
error at most $(1 + \varepsilon) k! (k + 1)^p \mathrm{err}_p(\mathcal{X}, S^*)$ for every
$k$-element subset $S^* \subseteq [n]$. -/
theorem thm_lp_mcmc_subset_selection_eps {n d k t l m : ℕ} {p α ε : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 1 ≤ p)
    (hε0 : 0 < ε) (hε1 : ε < 1) (ht : 0 < t) (hl : 0 < l)
    {μ : Finset (Fin n) → ℝ} (hμ : IsAlphaApproxVolumeSampling p X k α μ)
    (hα : α ≤ (k.factorial : ℝ))
    (hm : 1 + (4 * (t : ℝ) * (l : ℝ) / ε) * Real.log (2 / ε) ≤ (m : ℝ))
    {S_star : Finset (Fin n)} (hS_star : S_star ∈ Finset.univ.powersetCard k) :
    twoPassMcmcExpect p X μ t m l (subsetErrP p X) ≤
      (1 + ε) * (k.factorial : ℝ) * ((k + 1 : ℝ) ^ p) * subsetErrP p X S_star := by
  have hm1 : 1 + (4 * (t : ℝ) * (l : ℝ) * 1 / ε) * Real.log (2 * 1 / ε) ≤ (m : ℝ) := by
    simpa using hm
  have hbase := twoPassMcmcExpect_le_sum_adaptive_add_eps_div X (by linarith : 0 ≤ p) hε0 hε1 ht
    hl le_rfl hμ.isKSubsetProbDist hm1
  rw [div_one] at hbase
  have hadapt_le : ∀ S₀ : Finset (Fin n),
      adaptiveMultiRoundExpect p X t l S₀ (subsetErrP p X) ≤ subsetErrP p X S₀ := fun S₀ ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [adaptiveMultiRoundExpect_eq_sum_trajectory, subsetErrP_def, errP_def]
    · exact adaptiveMultiRoundExpect_subsetErrP_le hn (by linarith) X t l S₀
  have hsum_adapt := (Finset.sum_le_sum fun S₀ _ ↦
    mul_le_mul_of_nonneg_left (hadapt_le S₀) (hμ.nonneg S₀)).trans
    (thm_lp_volume_sampling_subset X hp hμ hα hS_star)
  have hvol := mul_le_mul_of_nonneg_left (thm_lp_volume_sampling_subset X hp hμ hα hS_star) hε0.le
  linarith

end Papers.arxiv_2103_11107
