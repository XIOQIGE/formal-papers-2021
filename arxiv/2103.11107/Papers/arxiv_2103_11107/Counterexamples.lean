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

public import Papers.arxiv_2103_11107.TwoPassGuarantees

/-!
# Counterexamples for Parameter and Cardinality Discrepancies

This module formalizes genuine-carrier counterexamples for three mathematical discrepancies in
*On Subspace Approximation and Subset Selection in Fewer Passes by MCMC Sampling* by Amit
Deshpande and Rameshwar Pratap (`arXiv:2103.11107v1`), proved under standard Lean axioms, and
provides shared Euclidean basis/projection helpers for outlier counterexamples.

## Main declarations

* `Papers.arxiv_2103_11107.counterexample_prop_adaptive_iterations_card_eq`: on an orthonormal
  $2$-point dataset in $\mathbb{R}^2$ with $|S_0| = 1$, $t = 2$, and $l = 1$, adaptive sampling
  produces $|S_0 \cup T_{1:1}| = 2 < 3 = |S_0| + t l$ with probability $1$.
* `Papers.arxiv_2103_11107.counterexample_thm_l2_algo_round_count`: the printed round
  formula $\log(2 / \varepsilon) / \log(8 / \varepsilon)$ equals no positive integer $l \ge 1$
  for any $\varepsilon \in (0, 1)$, and at $\varepsilon = 1 / 2$, $k = 1.2 \cdot 10^8$,
  $t = 16 k$, and $l = 1$, a $(k + 2)$-approximate initialization violates the $(1 + \varepsilon)$
  guarantee for every walk length $m$.
* `Papers.arxiv_2103_11107.counterexample_thm_lp_volume_sampling_exp`: at $n = 2$, $d = 2$,
  $k = 1$, and $p = 2$, exact volume sampling satisfies
  $k! (k + 1)^p \mathrm{err}_p(\mathcal{X}, S^*) <
  \mathbb{E}_S[\mathrm{err}_p(\mathcal{X}, S)^p]$ ($36 < 81$).

## Source correspondence

* Section 4.2 (`l_p_subspace.tex`, lines 266–267):
  `counterexample_prop_adaptive_iterations_card_eq`.
* Section 4.2 (`l_p_subspace.tex`, line 316):
  `counterexample_thm_l2_algo_round_count`.
* Section 4.3 (`l_p_subspace.tex`, Theorem 7, line 341):
  `counterexample_thm_lp_volume_sampling_exp`.
-/

public section

namespace Papers.arxiv_2103_11107

open scoped BigOperators RealInnerProductSpace

/-! ### Shared Coordinate, Orthogonal Distance, and Singleton Volume Helpers -/

private noncomputable def stdBasis {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single i (1 : ℝ)

private lemma norm_stdBasis {d : ℕ} (i : Fin d) : ‖stdBasis i‖ = 1 := by
  simp [stdBasis]

private lemma inner_stdBasis_right {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪stdBasis i, x⟫ = x.ofLp i := by
  simp [stdBasis, EuclideanSpace.inner_single_left]

private lemma inner_stdBasis_stdBasis {d : ℕ} (i j : Fin d) :
    ⟪stdBasis i, stdBasis j⟫ = if i = j then 1 else 0 := by
  dsimp [stdBasis]
  rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
  simp

private lemma norm_smul_stdBasis {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (i : Fin d) :
    ‖c • stdBasis i‖ = c := by
  rw [norm_smul, norm_stdBasis, Real.norm_eq_abs, abs_of_nonneg hc, mul_one]

private lemma simplexVol_singleton {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    simplexVol X {i} = ‖X i‖ := by
  have hins : ({i} : Finset (Fin n)) = insert i ∅ := rfl
  rw [simplexVol_def, Finset.card_singleton, Nat.factorial_one, Nat.cast_one, div_one, hins,
    parallelotopeVol_insert X ∅ (Finset.notMem_empty i), parallelotopeVol_empty, subsetSpan_empty,
    pointSubspaceDist_bot, one_mul]

private lemma forall_inner_eq_zero_of_span {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (s : Set (EuclideanSpace ℝ (Fin d))) (hs : ∀ x ∈ s, ⟪u, x⟫ = 0) :
    ∀ v ∈ Submodule.span ℝ s, ⟪u, v⟫ = 0 := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => exact inner_zero_right u
  | add x y _ _ ihx ihy => rw [inner_add_right, ihx, ihy, add_zero]
  | smul a x _ ih => rw [real_inner_smul_right, ih, mul_zero]

private lemma pointSubspaceDist_smul_eq_of_forall_inner_eq_zero {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) {c : ℝ} (hc : 0 ≤ c)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hV : ∀ v ∈ V, ⟪u, v⟫ = 0) :
    pointSubspaceDist (c • u) V = c := by
  refine le_antisymm ?_ ?_
  · have hle := pointSubspaceDist_le_norm_sub (c • u) V.zero_mem
    rwa [sub_zero, norm_smul, hu, Real.norm_eq_abs, abs_of_nonneg hc, mul_one] at hle
  · rw [pointSubspaceDist_eq_norm_sub_starProjection]
    have hproj : (V.starProjection (c • u) : EuclideanSpace ℝ (Fin d)) ∈ V :=
      V.starProjection_apply_mem (c • u)
    have hcs := abs_real_inner_le_norm u (c • u - V.starProjection (c • u))
    have hinn : ⟪u, c • u - V.starProjection (c • u)⟫ = c := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
        hV _ hproj, one_pow, mul_one, sub_zero]
    rw [hinn, abs_of_nonneg hc, hu, one_mul] at hcs
    exact hcs

private lemma exists_unit_or_zero_span_of_finrank_le_one {d : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V ≤ 1) :
    ∃ w : EuclideanSpace ℝ (Fin d), (w = 0 ∨ ‖w‖ = 1) ∧ V ≤ Submodule.span ℝ {w} := by
  by_cases hbot : V = ⊥
  · refine ⟨0, Or.inl rfl, ?_⟩
    rw [hbot]
    exact bot_le
  · obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    let w : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hvn]
    have hwV : w ∈ V := V.smul_mem _ hvV
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw_norm
      norm_num at hw_norm
    have hsub : Submodule.span ℝ {w} ≤ V :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwV)
    have hfr : Module.finrank ℝ (Submodule.span ℝ {w}) = 1 := finrank_span_singleton hw0
    have hle : Module.finrank ℝ V ≤ Module.finrank ℝ (Submodule.span ℝ {w}) := by omega
    have heq : Submodule.span ℝ {w} = V :=
      Submodule.eq_of_le_of_finrank_eq hsub (le_antisymm (Submodule.finrank_mono hsub) hle)
    exact ⟨w, Or.inr hw_norm, heq.symm.le⟩

private lemma norm_sq_sub_coord_sq_le_pointSubspaceDist_sq {d : ℕ}
    (x w : EuclideanSpace ℝ (Fin d)) (hw : w = 0 ∨ ‖w‖ = 1)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hV : V ≤ Submodule.span ℝ {w}) :
    ‖x‖ ^ 2 - ⟪x, w⟫ ^ 2 ≤ pointSubspaceDist x V ^ 2 := by
  rw [pointSubspaceDist_eq_norm_sub_starProjection]
  have hmem : (V.starProjection x : EuclideanSpace ℝ (Fin d)) ∈ Submodule.span ℝ {w} :=
    hV (V.starProjection_apply_mem x)
  rw [Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨a, ha⟩
  rw [← ha, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rcases hw with rfl | hw1
  · simp
  · rw [hw1, one_pow, mul_one]
    nlinarith [sq_nonneg (a - ⟪x, w⟫)]

/-! ### Counterexample 1: Cardinality Equality in Multi-Round Adaptive Sampling -/

/-- Counterexample showing that $l$-round $t$-point adaptive sampling starting from $S_0$ does not
in general satisfy $|S_0 \cup T_{1:l}| = |S_0| + t l$: on the orthonormal $2$-point dataset
$X_0 = e_0, X_1 = e_1$ in $\mathbb{R}^2$ with $S_0 = \{0\}$, $t = 2$, and $l = 1$, every
positive-probability trajectory selects $B_0 = (1, 1)$ so `adaptiveTrajectoryProb 2 X 2 {0}
(fun _ _ ↦ 1) = 1`, while $|S_0 \cup T_{1:1}| = 2 < 3 = |S_0| + t l$ for every trajectory (and
hence with probability $1$). -/
theorem counterexample_prop_adaptive_iterations_card_eq :
    ∃ (X : Fin 2 → EuclideanSpace ℝ (Fin 2)) (S₀ : Finset (Fin 2)),
      S₀ = {0} ∧
      (0 < subsetErrP 2 X S₀) ∧
      (∀ B : Fin 1 → Fin 2 → Fin 2,
        0 < adaptiveTrajectoryProb 2 X 2 S₀ B → B = fun _ _ ↦ 1) ∧
      adaptiveTrajectoryProb 2 X 2 S₀ (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : Fin 2)) = 1 ∧
      ∀ B : Fin 1 → Fin 2 → Fin 2,
        (iteratedBatchUnion S₀ B).card < S₀.card + 2 * 1 := by
  let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ stdBasis i
  let S₀ : Finset (Fin 2) := {0}
  have hdist0 : pointSubspaceDist (X 0) (subsetSpan X S₀) = 0 :=
    pointSubspaceDist_eq_zero_of_mem_subset X (by simp [S₀])
  have hdist1 : pointSubspaceDist (X 1) (subsetSpan X S₀) = 1 := by
    rw [show X 1 = (1 : ℝ) • stdBasis 1 from (one_smul ℝ (stdBasis 1)).symm]
    refine pointSubspaceDist_smul_eq_of_forall_inner_eq_zero (norm_stdBasis 1) zero_le_one ?_
    rw [subsetSpan_def]
    refine forall_inner_eq_zero_of_span (stdBasis 1) _ ?_
    rintro v ⟨i, hi, rfl⟩
    have hi0 : i = 0 := Finset.mem_singleton.mp hi
    subst hi0
    change ⟪stdBasis 1, stdBasis 0⟫ = 0
    rw [inner_stdBasis_stdBasis]
    norm_num
  have herr : subsetErrP 2 X S₀ = 1 := by
    rw [subsetErrP_def, errP_def, Fin.sum_univ_two, hdist0, hdist1]
    simp
  have hp0 : adaptivePointProb 2 X S₀ 0 = 0 := by
    rw [adaptivePointProb_of_pos 2 X S₀ 0 (by linarith), hdist0, herr]
    simp
  have hp1 : adaptivePointProb 2 X S₀ 1 = 1 := by
    rw [adaptivePointProb_of_pos 2 X S₀ 1 (by linarith), hdist1, herr]
    simp
  refine ⟨X, S₀, rfl, by linarith, ?_, ?_, ?_⟩
  · intro B hB
    rw [adaptiveTrajectoryProb_succ, adaptiveTrajectoryProb_zero, mul_one,
      adaptiveBatchProb_def, Fin.prod_univ_two] at hB
    funext r j
    fin_cases r
    fin_cases j
    · by_contra hne
      have h0 : B 0 0 = 0 := by
        have hlt := (B 0 0).isLt
        have h1 : (B 0 0 : ℕ) ≠ 1 := fun h ↦ hne (Fin.ext (by simpa using h))
        exact Fin.ext (by omega)
      rw [h0, hp0, zero_mul] at hB
      exact lt_irrefl 0 hB
    · by_contra hne
      have h0 : B 0 1 = 0 := by
        have hlt := (B 0 1).isLt
        have h1 : (B 0 1 : ℕ) ≠ 1 := fun h ↦ hne (Fin.ext (by simpa using h))
        exact Fin.ext (by omega)
      rw [h0, hp0, mul_zero] at hB
      exact lt_irrefl 0 hB
  · rw [adaptiveTrajectoryProb_succ, adaptiveTrajectoryProb_zero, mul_one,
      adaptiveBatchProb_def, Fin.prod_univ_two, hp1, mul_one]
  · intro B
    have hle : (iteratedBatchUnion S₀ B).card ≤ 2 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
    have hS0 : S₀.card = 1 := Finset.card_singleton 0
    omega

/-! ### Counterexample 2: Round-Count Omission in Two-Pass $\ell_2$ Guarantee -/

private noncomputable def roundCexScale (k : ℕ) (i : Fin (2 * k)) : ℝ :=
  if i.1 < k then Real.sqrt (((k : ℝ) + 1) / (k : ℝ)) else Real.sqrt (1 / (k : ℝ))

private noncomputable def roundCexPoints (k : ℕ) (i : Fin (2 * k)) :
    EuclideanSpace ℝ (Fin (2 * k)) :=
  roundCexScale k i • stdBasis i

private lemma roundCexPoints_errP_opt_subspace {k : ℕ} (hk : 0 < k) :
    let X := roundCexPoints k
    let V_opt := Submodule.span ℝ (Set.image (fun i : Fin k ↦
      stdBasis (⟨i.1, by omega⟩ : Fin (2 * k))) Set.univ)
    Module.finrank ℝ V_opt ≤ k ∧ errP 2 X V_opt = 1 := by
  intro X V_opt
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfin : Module.finrank ℝ V_opt ≤ k := by
    have h1 := finrank_span_le_card (R := ℝ) (Set.image (fun i : Fin k ↦
      stdBasis (⟨i.1, by omega⟩ : Fin (2 * k))) Set.univ)
    refine h1.trans ?_
    rw [Set.toFinset_image, Set.toFinset_univ]
    exact Finset.card_image_le.trans_eq (Fintype.card_fin k)
  have herr : errP 2 X V_opt = 1 := by
    rw [errP_def]
    have hsplit : ∀ i : Fin (2 * k),
        pointSubspaceDist (X i) V_opt ^ (2 : ℝ) = if i.1 < k then 0 else 1 / (k : ℝ) := by
      intro i
      rw [Real.rpow_two]
      by_cases hi : i.1 < k
      · have hmem : X i ∈ V_opt := by
          refine V_opt.smul_mem (roundCexScale k i) ?_
          exact Submodule.subset_span ⟨⟨i.1, hi⟩, Set.mem_univ _, rfl⟩
        rw [pointSubspaceDist_of_mem hmem, zero_pow (by norm_num)]
        simp only [hi, ↓reduceIte]
      · have hdist : pointSubspaceDist (X i) V_opt = Real.sqrt (1 / (k : ℝ)) := by
          dsimp [X, roundCexPoints, roundCexScale]
          simp only [hi, ↓reduceIte]
          refine pointSubspaceDist_smul_eq_of_forall_inner_eq_zero (norm_stdBasis i)
            (Real.sqrt_nonneg _) ?_
          refine forall_inner_eq_zero_of_span (stdBasis i) _ ?_
          rintro _ ⟨j, -, rfl⟩
          rw [inner_stdBasis_stdBasis]
          have hne : i ≠ (⟨j.1, by omega⟩ : Fin (2 * k)) := fun heq ↦ by
            have := congrArg Fin.val heq
            dsimp at this
            omega
          simp only [hne, ↓reduceIte]
        rw [hdist, Real.sq_sqrt (by positivity)]
        simp only [hi, ↓reduceIte]
    simp_rw [hsplit, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun i : Fin (2 * k) ↦ ¬i.1 < k).card = k := by
      let f : { i : Fin (2 * k) // i ∈ Finset.univ.filter fun i : Fin (2 * k) ↦ ¬i.1 < k } ≃
          Fin k :=
        { toFun := fun i ↦ ⟨i.1.1 - k, by
            have h1 := i.1.2; have h2 := (Finset.mem_filter.mp i.2).2; omega⟩
          invFun := fun j ↦ ⟨⟨k + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp⟩⟩
          left_inv := fun i ↦ Subtype.ext (Fin.ext (by
            have h2 := (Finset.mem_filter.mp i.2).2; dsimp; omega))
          right_inv := fun j ↦ Fin.ext (by simp) }
      rw [← Fintype.card_coe]
      exact (Fintype.card_congr f).trans (Fintype.card_fin k)
    rw [hcard, mul_one_div, div_self hk_real.ne']
  exact ⟨hfin, herr⟩

private lemma roundCex_errP_ge_one {k : ℕ} (hk : 0 < k)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * k)))) (hW : Module.finrank ℝ W ≤ k) :
    1 ≤ errP 2 (roundCexPoints k) W := by
  classical
  let X := roundCexPoints k
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let b : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
  have hproj_sum : ∑ i : Fin (2 * k), ‖(W.starProjection (stdBasis i) :
      EuclideanSpace ℝ (Fin (2 * k)))‖ ^ 2 ≤ (k : ℝ) := by
    have hproj_b : ∀ i : Fin (2 * k),
        ‖(W.starProjection (stdBasis i) : EuclideanSpace ℝ (Fin (2 * k)))‖ ^ 2 =
          ∑ r : Fin (Module.finrank ℝ W),
            ⟪(b r : EuclideanSpace ℝ (Fin (2 * k))), stdBasis i⟫ ^ 2 := fun i ↦ by
      let pW : W := ⟨(W.starProjection (stdBasis i) : EuclideanSpace ℝ (Fin (2 * k))),
        W.starProjection_apply_mem (stdBasis i)⟩
      have hpW_coe : (pW : EuclideanSpace ℝ (Fin (2 * k))) =
          (W.starProjection (stdBasis i) : EuclideanSpace ℝ (Fin (2 * k))) := rfl
      have hnorm : ‖pW‖ ^ 2 = ∑ r : Fin (Module.finrank ℝ W), ‖b.repr pW r‖ ^ 2 := by
        rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      rw [← hpW_coe, Submodule.norm_coe, hnorm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs, Submodule.coe_inner, hpW_coe]
      have horth := Submodule.starProjection_inner_eq_zero (stdBasis i)
        (b r : EuclideanSpace ℝ (Fin (2 * k))) (b r).2
      have hsub : ⟪(b r : EuclideanSpace ℝ (Fin (2 * k))), stdBasis i⟫ -
          ⟪(b r : EuclideanSpace ℝ (Fin (2 * k))),
            (W.starProjection (stdBasis i) : EuclideanSpace ℝ (Fin (2 * k)))⟫ = 0 := by
        rw [← inner_sub_right, real_inner_comm]
        exact horth
      rw [eq_of_sub_eq_zero hsub]
    simp_rw [hproj_b]
    rw [Finset.sum_comm]
    have hunit : ∀ r : Fin (Module.finrank ℝ W),
        ∑ i : Fin (2 * k), ⟪(b r : EuclideanSpace ℝ (Fin (2 * k))), stdBasis i⟫ ^ 2 = 1 :=
      fun r ↦ by
        have hsum_sq : ∑ i : Fin (2 * k),
            ⟪(b r : EuclideanSpace ℝ (Fin (2 * k))), stdBasis i⟫ ^ 2 =
            ‖(b r : EuclideanSpace ℝ (Fin (2 * k)))‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_comm, inner_stdBasis_right, Real.norm_eq_abs, sq_abs]
        rw [hsum_sq, Submodule.norm_coe, b.orthonormal.1 r, one_pow]
    simp_rw [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast hW
  have hdist_std : ∀ i : Fin (2 * k),
      pointSubspaceDist (stdBasis i) W ^ 2 =
        1 - ‖(W.starProjection (stdBasis i) : EuclideanSpace ℝ (Fin (2 * k)))‖ ^ 2 := fun i ↦ by
    have hpyth := pointSubspaceDist_sq_add_norm_starProjection_sq (stdBasis i) W
    rw [norm_stdBasis i, one_pow] at hpyth
    linarith
  have hsum_dist_std : (k : ℝ) ≤ ∑ i : Fin (2 * k), pointSubspaceDist (stdBasis i) W ^ 2 := by
    simp_rw [hdist_std, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2k : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    linarith
  have hscale_dist : ∀ i : Fin (2 * k),
      (1 / (k : ℝ)) * pointSubspaceDist (stdBasis i) W ^ 2 ≤
        pointSubspaceDist (X i) W ^ (2 : ℝ) := fun i ↦ by
    have hsc_pos : 0 ≤ roundCexScale k i := by
      dsimp [roundCexScale]; split_ifs <;> exact Real.sqrt_nonneg _
    have hdist_eq : pointSubspaceDist (X i) W =
        roundCexScale k i * pointSubspaceDist (stdBasis i) W := by
      dsimp [X, roundCexPoints]
      rw [pointSubspaceDist_eq_norm_sub_starProjection,
        pointSubspaceDist_eq_norm_sub_starProjection,
        map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsc_pos]
    have hsq_ge : (1 / (k : ℝ)) ≤ roundCexScale k i ^ 2 := by
      dsimp [roundCexScale]
      split_ifs
      · rw [Real.sq_sqrt (by positivity)]
        exact div_le_div_of_nonneg_right (by linarith) hk_real.le
      · rw [Real.sq_sqrt (by positivity)]
    rw [Real.rpow_two, hdist_eq, mul_pow]
    exact mul_le_mul_of_nonneg_right hsq_ge (sq_nonneg _)
  calc
    (1 : ℝ) = (1 / (k : ℝ)) * (k : ℝ) := by rw [one_div, inv_mul_cancel₀ hk_real.ne']
    _ ≤ (1 / (k : ℝ)) * ∑ i : Fin (2 * k), pointSubspaceDist (stdBasis i) W ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_dist_std (by positivity)
    _ = ∑ i : Fin (2 * k), (1 / (k : ℝ)) * pointSubspaceDist (stdBasis i) W ^ 2 := by
          rw [Finset.mul_sum]
    _ ≤ errP 2 X W := by
          rw [errP_def]; exact Finset.sum_le_sum fun i _ ↦ hscale_dist i

private noncomputable def roundCexS0 (k : ℕ) : Finset (Fin (2 * k)) :=
  Finset.univ.filter fun i : Fin (2 * k) ↦ k ≤ i.1

private lemma roundCexS0_card (k : ℕ) : (roundCexS0 k).card = k := by
  let f : { i : Fin (2 * k) // i ∈ roundCexS0 k } ≃ Fin k :=
    { toFun := fun i ↦ ⟨i.1.1 - k, by
        have h1 := i.1.2; have h2 := (Finset.mem_filter.mp i.2).2; omega⟩
      invFun := fun j ↦ ⟨⟨k + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      left_inv := fun i ↦ Subtype.ext (Fin.ext (by
        have h2 := (Finset.mem_filter.mp i.2).2; dsimp; omega))
      right_inv := fun j ↦ Fin.ext (by simp) }
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr f).trans (Fintype.card_fin k)

private lemma roundCex_dist_subset (k : ℕ) {S : Finset (Fin (2 * k))} (i : Fin (2 * k)) :
    pointSubspaceDist (roundCexPoints k i) (subsetSpan (roundCexPoints k) S) =
      if i ∈ S then 0 else roundCexScale k i := by
  split_ifs with hi
  · exact pointSubspaceDist_eq_zero_of_mem_subset (roundCexPoints k) hi
  · dsimp [roundCexPoints]
    have hsc : 0 ≤ roundCexScale k i := by
      dsimp [roundCexScale]; split_ifs <;> exact Real.sqrt_nonneg _
    refine pointSubspaceDist_smul_eq_of_forall_inner_eq_zero (norm_stdBasis i) hsc ?_
    rw [subsetSpan_def]
    refine forall_inner_eq_zero_of_span (stdBasis i) _ ?_
    rintro _ ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun heq ↦ hi (heq ▸ Finset.mem_coe.mp hj)
    dsimp [roundCexPoints]
    rw [real_inner_smul_right, inner_stdBasis_stdBasis]
    simp only [hij, ↓reduceIte, mul_zero]

private lemma roundCexLow_card (k : ℕ) :
    (Finset.univ.filter fun i : Fin (2 * k) ↦ i.1 < k).card = k := by
  let f : { i : Fin (2 * k) // i ∈ Finset.univ.filter fun i : Fin (2 * k) ↦ i.1 < k } ≃
      Fin k :=
    { toFun := fun i ↦ ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
      invFun := fun j ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
      left_inv := fun i ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun j ↦ Fin.ext rfl }
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr f).trans (Fintype.card_fin k)

private lemma roundCex_subsetErrP_S0 {k : ℕ} (hk : 0 < k) :
    subsetErrP 2 (roundCexPoints k) (roundCexS0 k) = (k : ℝ) + 1 := by
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [subsetErrP_def, errP_def]
  have hpt : ∀ i : Fin (2 * k),
      pointSubspaceDist (roundCexPoints k i) (subsetSpan (roundCexPoints k) (roundCexS0 k)) ^
          (2 : ℝ) =
        if i.1 < k then ((k : ℝ) + 1) / (k : ℝ) else 0 := fun i ↦ by
    rw [roundCex_dist_subset k i, Real.rpow_two]
    by_cases hi : i.1 < k
    · have hnot : i ∉ roundCexS0 k := by simp [roundCexS0]; omega
      simp only [hnot, ↓reduceIte, hi]
      dsimp [roundCexScale]
      simp only [hi, ↓reduceIte]
      exact Real.sq_sqrt (by positivity)
    · have hmem : i ∈ roundCexS0 k := by simp [roundCexS0]; omega
      simp only [hmem, ↓reduceIte, hi]
      norm_num
  simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [roundCexLow_card k, mul_div_cancel₀ _ hk_real.ne']

private lemma roundCex_adaptivePointProb_swap {k : ℕ} {j₁ j₂ : Fin (2 * k)}
    (h1 : j₁.1 < k) (h2 : j₂.1 < k) (i : Fin (2 * k)) :
    adaptivePointProb 2 (roundCexPoints k) (roundCexS0 k) (Equiv.swap j₁ j₂ i) =
      adaptivePointProb 2 (roundCexPoints k) (roundCexS0 k) i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Fin.elim0 j₁
  have herr_pos : 0 < subsetErrP 2 (roundCexPoints k) (roundCexS0 k) := by
    rw [roundCex_subsetErrP_S0 hk]; positivity
  rw [adaptivePointProb_of_pos _ _ _ _ herr_pos, adaptivePointProb_of_pos _ _ _ _ herr_pos]
  congr 1
  have hlt_iff : (Equiv.swap j₁ j₂ i).1 < k ↔ i.1 < k := by
    by_cases hi1 : i = j₁
    · subst hi1; simp [h1, h2]
    · by_cases hi2 : i = j₂
      · subst hi2; simp [h1, h2]
      · simp [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
  rw [roundCex_dist_subset, roundCex_dist_subset]
  by_cases hi : i.1 < k
  · have hmem1 : i ∉ roundCexS0 k := by simp [roundCexS0]; omega
    have hmem2 : Equiv.swap j₁ j₂ i ∉ roundCexS0 k := by simp [roundCexS0]; omega
    simp [hmem1, hmem2, roundCexScale, hi, hlt_iff.mpr hi]
  · have hmem1 : i ∈ roundCexS0 k := by simp [roundCexS0]; omega
    have hmem2 : Equiv.swap j₁ j₂ i ∈ roundCexS0 k := by simp [roundCexS0]; omega
    simp [hmem1, hmem2]

private lemma roundCex_mcmcPointProb_swap {k : ℕ} (m : ℕ) {j₁ j₂ : Fin (2 * k)}
    (h1 : j₁.1 < k) (h2 : j₂.1 < k) (i : Fin (2 * k)) :
    mcmcPointProb 2 (roundCexPoints k) (roundCexS0 k) (roundCexS0 k) m (Equiv.swap j₁ j₂ i) =
      mcmcPointProb 2 (roundCexPoints k) (roundCexS0 k) (roundCexS0 k) m i := by
  let X := roundCexPoints k
  let S₀ := roundCexS0 k
  let σ : Equiv.Perm (Fin (2 * k)) := Equiv.swap j₁ j₂
  have hq : ∀ x, proposalProb 2 X S₀ (σ x) = proposalProb 2 X S₀ x := fun x ↦ by
    rw [proposalProb_def, proposalProb_def, roundCex_adaptivePointProb_swap h1 h2 x]
  have hacc : ∀ x y, mcmcAcceptProb 2 X S₀ S₀ (σ x) (σ y) =
      mcmcAcceptProb 2 X S₀ S₀ x y := fun x y ↦ by
    rw [mcmcAcceptProb_def, mcmcAcceptProb_def,
      roundCex_adaptivePointProb_swap h1 h2 x, roundCex_adaptivePointProb_swap h1 h2 y, hq x, hq y]
  have htrans : ∀ x y, mcmcTransition 2 X S₀ S₀ (σ x) (σ y) =
      mcmcTransition 2 X S₀ S₀ x y := fun x y ↦ by
    rw [mcmcTransition_def, mcmcTransition_def]
    by_cases hxy : y = x
    · simp only [hxy, ↓reduceIte]
      congr 1
      have hsum_erase : ∀ f : Fin (2 * k) → ℝ,
          (∑ z ∈ Finset.univ.erase (σ x), f z) =
            (∑ z : Fin (2 * k), f z) - f (σ x) := fun f ↦
        eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ f (Finset.mem_univ (σ x)))
      have hsum_erase' : ∀ f : Fin (2 * k) → ℝ,
          (∑ z ∈ Finset.univ.erase x, f z) = (∑ z : Fin (2 * k), f z) - f x := fun f ↦
        eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ f (Finset.mem_univ x))
      rw [hsum_erase, hsum_erase']
      have hsum_eq :
          (∑ z : Fin (2 * k),
            proposalProb 2 X S₀ z * mcmcAcceptProb 2 X S₀ S₀ (σ x) z) =
          ∑ z : Fin (2 * k),
            proposalProb 2 X S₀ z * mcmcAcceptProb 2 X S₀ S₀ x z := by
        conv_lhs =>
          rw [← Equiv.sum_comp σ
            (fun z ↦ proposalProb 2 X S₀ z * mcmcAcceptProb 2 X S₀ S₀ (σ x) z)]
        exact Finset.sum_congr rfl fun z _ ↦ by
          change proposalProb 2 X S₀ (σ z) * mcmcAcceptProb 2 X S₀ S₀ (σ x) (σ z) = _
          rw [hq z, hacc x z]
      have hdiag_eq :
          proposalProb 2 X S₀ (σ x) * mcmcAcceptProb 2 X S₀ S₀ (σ x) (σ x) =
          proposalProb 2 X S₀ x * mcmcAcceptProb 2 X S₀ S₀ x x := by
        rw [hq x, hacc x x]
      rw [hsum_eq, hdiag_eq]
    · have hσxy : σ y ≠ σ x := fun h ↦ hxy (σ.injective h)
      simp only [hσxy, hxy, ↓reduceIte, hq y, hacc x y]
  induction m using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    rcases m with _ | _ | m'
    · rw [mcmcPointProb_zero]; exact hq i
    · rw [mcmcPointProb_one]; exact hq i
    · simp_rw [mcmcPointProb_succ_succ, Matrix.vecMul_apply_eq_sum]
      conv_lhs =>
        rw [← Equiv.sum_comp σ (fun x ↦
          mcmcPointProb 2 X S₀ S₀ (m' + 1) x * mcmcTransition 2 X S₀ S₀ x (σ i))]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change mcmcPointProb 2 X S₀ S₀ (m' + 1) (σ x) * mcmcTransition 2 X S₀ S₀ (σ x) (σ i) = _
      rw [ih (m' + 1) (Nat.lt_succ_self _) x, htrans x i]

private lemma roundCex_mcmcPointProb_le_inv_k {k : ℕ} (hk : 0 < k) (m : ℕ)
    {j : Fin (2 * k)} (hj : j.1 < k) :
    mcmcPointProb 2 (roundCexPoints k) (roundCexS0 k) (roundCexS0 k) m j ≤ 1 / (k : ℝ) := by
  let X := roundCexPoints k
  let S₀ := roundCexS0 k
  have hn : 0 < 2 * k := by omega
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let Low := Finset.univ.filter fun i : Fin (2 * k) ↦ i.1 < k
  have hLow_card : Low.card = k := roundCexLow_card k
  have hconst : ∀ i ∈ Low, mcmcPointProb 2 X S₀ S₀ m i = mcmcPointProb 2 X S₀ S₀ m j := by
    intro i hi
    have hi_lt : i.1 < k := (Finset.mem_filter.mp hi).2
    simpa [Equiv.swap_apply_left] using roundCex_mcmcPointProb_swap m hj hi_lt j
  have hsum_le : (k : ℝ) * mcmcPointProb 2 X S₀ S₀ m j ≤ 1 := by
    calc
      (k : ℝ) * mcmcPointProb 2 X S₀ S₀ m j
        = ∑ i ∈ Low, mcmcPointProb 2 X S₀ S₀ m i := by
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, hLow_card, nsmul_eq_mul]
      _ ≤ ∑ i : Fin (2 * k), mcmcPointProb 2 X S₀ S₀ m i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Low) fun i _ _ ↦
              mcmcPointProb_nonneg 2 X S₀ S₀ m i hn
      _ = 1 := sum_mcmcPointProb 2 X S₀ S₀ m hn
  rw [le_div_iff₀ hk_real, mul_comm]
  exact hsum_le

private lemma roundCex_mcmcOneRound_lower {k t m : ℕ} (hk : 0 < k) :
    ((k : ℝ) + 1) * (1 - 1 / (k : ℝ)) ^ t ≤
      mcmcOneRoundExpect 2 (roundCexPoints k) (roundCexS0 k) t m (roundCexS0 k)
        (subsetErrP 2 (roundCexPoints k)) := by
  let X := roundCexPoints k
  let S₀ := roundCexS0 k
  have hn : 0 < 2 * k := by omega
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let Low := Finset.univ.filter fun i : Fin (2 * k) ↦ i.1 < k
  have hLow_card : Low.card = k := roundCexLow_card k
  have hsubset_lb : ∀ A : Fin t → Fin (2 * k),
      ∑ i ∈ Low, (if i ∉ batchSet A then ((k : ℝ) + 1) / (k : ℝ) else 0) ≤
        subsetErrP 2 X (S₀ ∪ batchSet A) := fun A ↦ by
    rw [subsetErrP_def, errP_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Low)
      (fun i _ _ ↦ Real.rpow_nonneg (pointSubspaceDist_nonneg _ _) 2) |>.trans' ?_
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_lt : i.1 < k := (Finset.mem_filter.mp hi).2
    have hi_not_S0 : i ∉ S₀ := by simp [S₀, roundCexS0]; omega
    by_cases hnot : i ∉ batchSet A
    · simp only [hnot]
      rw [roundCex_dist_subset k i]
      have hnotU : i ∉ S₀ ∪ batchSet A := fun h ↦ by
        rcases Finset.mem_union.mp h with h1 | h2; exacts [hi_not_S0 h1, hnot h2]
      simp only [hnotU, ↓reduceIte, Real.rpow_two]
      dsimp [roundCexScale]
      simp only [hi_lt, ↓reduceIte]
      rw [Real.sq_sqrt (by positivity)]
    · simp only [hnot, ↓reduceIte]
      exact Real.rpow_nonneg (pointSubspaceDist_nonneg _ _) 2
  calc
    ((k : ℝ) + 1) * (1 - 1 / (k : ℝ)) ^ t
      = ∑ _i ∈ Low, (((k : ℝ) + 1) / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ t := by
          rw [Finset.sum_const, hLow_card, nsmul_eq_mul]
          have : (k : ℝ) * ((((k : ℝ) + 1) / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ t) =
              ((k : ℝ) + 1) * (1 - 1 / (k : ℝ)) ^ t := by
            field_simp [hk_real.ne']
          exact this.symm
    _ ≤ ∑ i ∈ Low, (((k : ℝ) + 1) / (k : ℝ)) *
          ∑ A ∈ Finset.univ.filter (fun A : Fin t → Fin (2 * k) ↦ i ∉ batchSet A),
            mcmcBatchProb 2 X S₀ S₀ m A := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hpi : Finset.univ.filter (fun A : Fin t → Fin (2 * k) ↦ i ∉ batchSet A) =
              Fintype.piFinset (fun _ : Fin t ↦ Finset.univ.erase i) := by
            ext A
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
              Finset.mem_erase, ne_eq, mem_batchSet_iff, not_exists]
            exact ⟨fun h r ↦ ⟨h r, trivial⟩, fun h r ↦ (h r).1⟩
          rw [hpi]
          simp_rw [mcmcBatchProb_def]
          rw [← Finset.sum_pow']
          have hsum_erase : 1 - 1 / (k : ℝ) ≤
              ∑ j ∈ Finset.univ.erase i, mcmcPointProb 2 X S₀ S₀ m j := by
            have hadd := Finset.add_sum_erase Finset.univ (mcmcPointProb 2 X S₀ S₀ m)
              (Finset.mem_univ i)
            rw [sum_mcmcPointProb 2 X S₀ S₀ m hn] at hadd
            have hle := roundCex_mcmcPointProb_le_inv_k hk m (Finset.mem_filter.mp hi).2
            linarith
          have h1mk : 0 ≤ 1 - 1 / (k : ℝ) := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            rw [sub_nonneg, div_le_one hk_real]; exact hk1
          exact pow_le_pow_left₀ h1mk hsum_erase t
    _ = ∑ A : Fin t → Fin (2 * k), mcmcBatchProb 2 X S₀ S₀ m A *
          ∑ i ∈ Low, (if i ∉ batchSet A then ((k : ℝ) + 1) / (k : ℝ) else 0) := by
          simp_rw [Finset.sum_filter, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
    _ ≤ mcmcOneRoundExpect 2 X S₀ t m S₀ (subsetErrP 2 X) := by
          rw [mcmcOneRoundExpect_def]
          exact Finset.sum_le_sum fun A _ ↦
            mul_le_mul_of_nonneg_left (hsubset_lb A) (mcmcBatchProb_nonneg 2 X S₀ S₀ m A hn)

private lemma roundCex_lower_of_large_k (k : ℕ) (hk : 120000000 ≤ k) :
    (3 / 2 : ℝ) < ((k : ℝ) + 1) * (1 - 1 / (k : ℝ)) ^ (16 * k) := by
  have hk_real : (120000000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have h1mk_pos : 0 < 1 - 1 / (k : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have hinv : Real.exp (-(1 / ((k : ℝ) - 1))) ≤ 1 - 1 / (k : ℝ) := by
    have hexp : 1 + 1 / ((k : ℝ) - 1) ≤ Real.exp (1 / ((k : ℝ) - 1)) := by
      linarith [Real.add_one_le_exp (1 / ((k : ℝ) - 1))]
    have heq1 : (1 - 1 / (k : ℝ))⁻¹ = 1 + 1 / ((k : ℝ) - 1) := by
      field_simp [hk1_pos.ne', hk0]
      ring
    have hle_inv : (Real.exp (1 / ((k : ℝ) - 1)))⁻¹ ≤ (1 - 1 / (k : ℝ))⁻¹⁻¹ := by
      rw [heq1]
      exact inv_anti₀ (by positivity) hexp
    rw [inv_inv] at hle_inv
    rw [Real.exp_neg]
    exact hle_inv
  have hpow_exp : Real.exp (-17 : ℝ) ≤ (1 - 1 / (k : ℝ)) ^ (16 * k) := by
    have h1 : Real.exp (-((16 * k : ℕ) : ℝ) / ((k : ℝ) - 1)) ≤ (1 - 1 / (k : ℝ)) ^ (16 * k) := by
      calc
        Real.exp (-((16 * k : ℕ) : ℝ) / ((k : ℝ) - 1))
          = (Real.exp (-(1 / ((k : ℝ) - 1)))) ^ (16 * k) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 - 1 / (k : ℝ)) ^ (16 * k) := pow_le_pow_left₀ (Real.exp_pos _).le hinv (16 * k)
    have h17 : (-17 : ℝ) ≤ -((16 * k : ℕ) : ℝ) / ((k : ℝ) - 1) := by
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ hk1_pos]
      push_cast
      linarith
    exact (Real.exp_le_exp.mpr h17).trans h1
  have hexp_bound : (1 / (29 / 10 : ℝ) ^ 17 : ℝ) < Real.exp (-17 : ℝ) := by
    have hexp_10 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
      have h9 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
      rw [Real.exp_neg] at h9
      have hinv9 := inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 10) h9
      rw [inv_inv] at hinv9
      exact hinv9.trans_eq (by norm_num)
    have hexp1 : Real.exp (1 : ℝ) = Real.exp (1 / 10 : ℝ) ^ (10 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have he : Real.exp (1 : ℝ) < 29 / 10 := by
      calc
        Real.exp (1 : ℝ) = Real.exp (1 / 10 : ℝ) ^ (10 : ℕ) := hexp1
        _ ≤ (10 / 9 : ℝ) ^ (10 : ℕ) :=
          pow_le_pow_left₀ (Real.exp_pos _).le hexp_10 10
        _ < 29 / 10 := by norm_num
    have hpow : Real.exp 1 ^ (17 : ℕ) < (29 / 10 : ℝ) ^ (17 : ℕ) :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by omega)
    have hexp17 : Real.exp (17 : ℝ) = Real.exp 1 ^ (17 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, hexp17, one_div]
    exact inv_strictAnti₀ (pow_pos (Real.exp_pos 1) 17) hpow
  have hfin : (3 / 2 : ℝ) < ((k : ℝ) + 1) * (1 / (29 / 10 : ℝ) ^ 17) := by
    have hnum : (3 / 2 : ℝ) < (120000000 + 1 : ℝ) * (1 / (29 / 10 : ℝ) ^ 17) := by norm_num
    have hle : (120000000 + 1 : ℝ) * (1 / (29 / 10 : ℝ) ^ 17) ≤
        ((k : ℝ) + 1) * (1 / (29 / 10 : ℝ) ^ 17) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hpos_k1 : 0 ≤ (k : ℝ) + 1 := by positivity
  exact hfin.trans_le (mul_le_mul_of_nonneg_left (hexp_bound.le.trans hpow_exp) hpos_k1)

private lemma roundCex_witness_of_large_k (k : ℕ) (hk_large : 120000000 ≤ k) :
    ∃ (n d k_ t l : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (μ : Finset (Fin n) → ℝ),
      0 < k_ ∧ 1 ≤ t ∧ 1 ≤ l ∧
      8 * (k_ : ℝ) / (1 / 2 : ℝ) ≤ (t : ℝ) ∧
      Real.log (2 / (1 / 2 : ℝ)) / Real.log (8 / (1 / 2 : ℝ)) ≤ (l : ℝ) ∧
      IsKSubsetProbDist n k_ μ ∧
      (∑ S ∈ Finset.univ.powersetCard k_, μ S * subsetErrP 2 X S ≤
        ((k_ : ℝ) + 2) * optSubspaceErrP 2 X k_) ∧
      0 < optSubspaceErrP 2 X k_ ∧
      ∀ m : ℕ,
        (1 + (1 / 2 : ℝ)) * optSubspaceErrP 2 X k_ <
          twoPassMcmcExpect 2 X μ t m l (subsetErrP 2 X) := by
  let t : ℕ := 16 * k
  let l : ℕ := 1
  let X := roundCexPoints k
  let S₀ := roundCexS0 k
  let μ : Finset (Fin (2 * k)) → ℝ := fun S ↦ if S = S₀ then 1 else 0
  have hk : 0 < k := by omega
  have hS₀_mem : S₀ ∈ Finset.univ.powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, roundCexS0_card k⟩
  have hμ : IsKSubsetProbDist (2 * k) k μ := by
    rw [isKSubsetProbDist_def]
    refine ⟨ProbabilityTheory.isProbDist_ite_eq S₀, fun S hS ↦ ?_⟩
    dsimp [μ]
    split_ifs with heq
    · exact absurd (heq ▸ hS₀_mem) hS
    · rfl
  have hopt : optSubspaceErrP 2 X k = 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨hV_fin, hV_err⟩ := roundCexPoints_errP_opt_subspace hk
      exact (optSubspaceErrP_le_of_finrank_le 2 X hV_fin).trans_eq hV_err
    · rw [optSubspaceErrP_def]
      refine le_csInf ⟨errP 2 X ⊥, ⊥, by simp, rfl⟩ ?_
      rintro _ ⟨W, hW, rfl⟩
      exact roundCex_errP_ge_one hk W hW
  have hinit : ∑ S ∈ Finset.univ.powersetCard k, μ S * subsetErrP 2 X S ≤
      ((k : ℝ) + 2) * optSubspaceErrP 2 X k := by
    rw [Finset.sum_eq_single S₀ (fun S _ hne ↦ by simp [μ, hne]) (fun h ↦ (h hS₀_mem).elim)]
    simp only [μ, ↓reduceIte, one_mul, hopt, mul_one]
    rw [roundCex_subsetErrP_S0 hk]
    linarith
  refine ⟨2 * k, 2 * k, k, t, l, X, μ, hk, by dsimp [t]; omega, by omega, ?_, ?_,
    hμ, hinit, by rw [hopt]; norm_num, fun m ↦ ?_⟩
  · dsimp [t]; push_cast; linarith
  · have hlog4 : Real.log (2 / (1 / 2 : ℝ)) / Real.log (8 / (1 / 2 : ℝ)) = 1 / 2 := by
      have h16 : (8 / (1 / 2 : ℝ) : ℝ) = (2 / (1 / 2 : ℝ)) ^ (2 : ℕ) := by norm_num
      have hne : Real.log (2 / (1 / 2 : ℝ)) ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [h16, Real.log_pow, Nat.cast_ofNat]; field_simp
    rw [hlog4]; norm_num
  · rw [twoPassMcmcExpect_def,
      Finset.sum_eq_single S₀ (fun S _ hne ↦ by simp [μ, hne])
        (fun h ↦ (h (Finset.mem_univ S₀)).elim)]
    simp only [μ, ↓reduceIte, one_mul, l, mcmcMultiRoundExpect_succ, mcmcMultiRoundExpect_zero]
    have hlower : (3 / 2 : ℝ) < ((k : ℝ) + 1) * (1 - 1 / (k : ℝ)) ^ t := by
      simpa [t] using roundCex_lower_of_large_k k hk_large
    rw [hopt, mul_one]
    have h1 := roundCex_mcmcOneRound_lower (t := t) (m := m) hk
    linarith [show (1 + (1 / 2 : ℝ) : ℝ) = 3 / 2 by norm_num]

/-- Counterexample showing that the formula $l = \log(2 / \varepsilon) / \log(8 / \varepsilon)$
(omitting the factor $k + 2$) is insufficient for $(1 + \varepsilon)$-approximate two-pass $\ell_2$
subset selection: (1) for every $\varepsilon \in (0, 1)$, the ratio
$\log(2 / \varepsilon) / \log(8 / \varepsilon)$ lies strictly in $(0, 1)$ and thus equals no
positive integer $l \ge 1$; and (2) even rounding up to the smallest positive integer
$l = 1 \ge \log(2 / \varepsilon) / \log(8 / \varepsilon)$ at $\varepsilon = 1 / 2$ with
$k = 1.2 \cdot 10^8$, $t = 16 k$, and a $k$-subset distribution $\mu$ satisfying
$\mathbb{E}_{S \sim \mu}[\mathrm{err}_2(\mathcal{X}, S)] \le (k + 2)
\mathrm{optSubspaceErrP}(2, \mathcal{X}, k)$, two-pass MCMC exceeds
$(1 + 1 / 2) \cdot \mathrm{optSubspaceErrP}(2, \mathcal{X}, k)$
for every walk length $m : \mathbb{N}$. -/
theorem counterexample_thm_l2_algo_round_count :
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ l : ℕ, 1 ≤ l →
      (l : ℝ) ≠ Real.log (2 / ε) / Real.log (8 / ε)) ∧
    ∃ (n d k t l : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (μ : Finset (Fin n) → ℝ),
      0 < k ∧ 1 ≤ t ∧ 1 ≤ l ∧
      8 * (k : ℝ) / (1 / 2 : ℝ) ≤ (t : ℝ) ∧
      Real.log (2 / (1 / 2 : ℝ)) / Real.log (8 / (1 / 2 : ℝ)) ≤ (l : ℝ) ∧
      IsKSubsetProbDist n k μ ∧
      (∑ S ∈ Finset.univ.powersetCard k, μ S * subsetErrP 2 X S ≤
        ((k : ℝ) + 2) * optSubspaceErrP 2 X k) ∧
      0 < optSubspaceErrP 2 X k ∧
      ∀ m : ℕ,
        (1 + (1 / 2 : ℝ)) * optSubspaceErrP 2 X k <
          twoPassMcmcExpect 2 X μ t m l (subsetErrP 2 X) := by
  refine ⟨fun ε hε l hl heq ↦ ?_, roundCex_witness_of_large_k 120000000 (le_refl _)⟩
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  have hlog8_pos : 0 < Real.log (8 / ε) := Real.log_pos ((one_lt_div hε0).mpr (by linarith))
  have hlog2_lt : Real.log (2 / ε) < Real.log (8 / ε) :=
    Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by norm_num) hε0)
  have hratio_lt1 : Real.log (2 / ε) / Real.log (8 / ε) < 1 :=
    (div_lt_one hlog8_pos).mpr hlog2_lt
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  linarith

/-! ### Counterexample 3: Missing $p$-th Power on $\mathrm{err}_p(\mathcal{X}, S^*)$ -/

/-- Counterexample showing that
$\mathbb{E}_{S \sim \mathrm{Vol}_p}[\mathrm{err}_p(\mathcal{X}, S)^p] \le
k! (k + 1)^p \mathrm{err}_p(\mathcal{X}, S^*)$ (missing the $p$-th power on the right-hand
side) is false: for $n = 2$, $d = 2$, $k = 1$, $p = 2$, and $X_0 = 3 e_0, X_1 = 3 e_1$, both
$1$-subsets have $\mathrm{err}_2(\mathcal{X}, S) = 9$, giving
$1! (1 + 1)^2 \mathrm{err}_2(\mathcal{X}, \{0\}) = 36 < 81 =
\mathbb{E}_{S}[\mathrm{err}_2(\mathcal{X}, S)^2]$. -/
theorem counterexample_thm_lp_volume_sampling_exp :
    ∃ (X : Fin 2 → EuclideanSpace ℝ (Fin 2)) (S_star : Finset (Fin 2)),
      S_star ∈ Finset.univ.powersetCard 1 ∧
      0 < volumeSamplingDenom 2 X 1 ∧
      (∀ S ∈ Finset.univ.powersetCard 1, subsetErrP 2 X S_star ≤ subsetErrP 2 X S) ∧
      ((1 : ℕ).factorial : ℝ) * (((1 : ℝ) + 1) ^ (2 : ℝ)) * subsetErrP 2 X S_star <
        ∑ S ∈ Finset.univ.powersetCard 1,
          exactVolumeSamplingProb 2 X 1 S * (subsetErrP 2 X S ^ (2 : ℝ)) := by
  let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ (3 : ℝ) • stdBasis i
  let S_star : Finset (Fin 2) := {0}
  have hpow1 : (Finset.univ.powersetCard 1 : Finset (Finset (Fin 2))) = {{0}, {1}} := by decide
  have hne01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have hvol0 : simplexVol X {0} = 3 := by
    rw [simplexVol_singleton, show X 0 = (3 : ℝ) • stdBasis 0 from rfl,
      norm_smul_stdBasis (by norm_num) 0]
  have hvol1 : simplexVol X {1} = 3 := by
    rw [simplexVol_singleton, show X 1 = (3 : ℝ) • stdBasis 1 from rfl,
      norm_smul_stdBasis (by norm_num) 1]
  have hdenom : volumeSamplingDenom 2 X 1 = 18 := by
    rw [volumeSamplingDenom_def, hpow1, Finset.sum_pair hne01, hvol0, hvol1]
    norm_num
  have hdist01 : pointSubspaceDist (X 1) (subsetSpan X {0}) = 3 := by
    change pointSubspaceDist ((3 : ℝ) • stdBasis 1) _ = 3
    refine pointSubspaceDist_smul_eq_of_forall_inner_eq_zero (norm_stdBasis 1) (by norm_num) ?_
    rw [subsetSpan_def]
    refine forall_inner_eq_zero_of_span (stdBasis 1) _ ?_
    rintro v ⟨i, hi, rfl⟩
    have hi0 : i = (0 : Fin 2) := Finset.mem_singleton.mp hi
    subst hi0
    change ⟪stdBasis 1, (3 : ℝ) • stdBasis 0⟫ = 0
    rw [real_inner_smul_right, inner_stdBasis_stdBasis]
    norm_num
  have hdist10 : pointSubspaceDist (X 0) (subsetSpan X {1}) = 3 := by
    change pointSubspaceDist ((3 : ℝ) • stdBasis 0) _ = 3
    refine pointSubspaceDist_smul_eq_of_forall_inner_eq_zero (norm_stdBasis 0) (by norm_num) ?_
    rw [subsetSpan_def]
    refine forall_inner_eq_zero_of_span (stdBasis 0) _ ?_
    rintro v ⟨i, hi, rfl⟩
    have hi1 : i = (1 : Fin 2) := Finset.mem_singleton.mp hi
    subst hi1
    change ⟪stdBasis 0, (3 : ℝ) • stdBasis 1⟫ = 0
    rw [real_inner_smul_right, inner_stdBasis_stdBasis]
    norm_num
  have herr0 : subsetErrP 2 X {0} = 9 := by
    rw [subsetErrP_def, errP_def, Fin.sum_univ_two,
      pointSubspaceDist_eq_zero_of_mem_subset X (Finset.mem_singleton_self 0), hdist01]
    norm_num
  have herr1 : subsetErrP 2 X {1} = 9 := by
    rw [subsetErrP_def, errP_def, Fin.sum_univ_two, hdist10,
      pointSubspaceDist_eq_zero_of_mem_subset X (Finset.mem_singleton_self 1)]
    norm_num
  have hp0 : exactVolumeSamplingProb 2 X 1 {0} = 1 / 2 := by
    rw [exactVolumeSamplingProb_def, ite_eq_left_iff.mpr fun h ↦
      False.elim (h (by simp [hpow1])), hvol0, hdenom]
    norm_num
  have hp1 : exactVolumeSamplingProb 2 X 1 {1} = 1 / 2 := by
    rw [exactVolumeSamplingProb_def, ite_eq_left_iff.mpr fun h ↦
      False.elim (h (by simp [hpow1])), hvol1, hdenom]
    norm_num
  refine ⟨X, S_star, by simp [S_star], by linarith, ?_, ?_⟩
  · intro S hS
    rw [hpow1] at hS
    rcases Finset.mem_insert.mp hS with rfl | hS1
    · exact le_rfl
    · rw [Finset.mem_singleton.mp hS1, herr0, herr1]
  · rw [hpow1, Finset.sum_pair hne01, hp0, hp1, herr0, herr1]
    norm_num

end Papers.arxiv_2103_11107
