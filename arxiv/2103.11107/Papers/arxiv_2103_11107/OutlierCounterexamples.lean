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
# Outlier Counterexamples for $\lambda$-Independence

This module formalizes genuine-carrier counterexamples showing that subset-size budgets
$t l \le K_{\mathrm{budget}}$ and batch-size bounds $t \le C_t$ independent of $1 / \lambda$ fail
the $(1 + \varepsilon)$ outlier-trimmed $\ell_2$ subspace approximation guarantee from *On Subspace
Approximation and Subset Selection in Fewer Passes by MCMC Sampling* by Amit Deshpande and
Rameshwar Pratap (`arXiv:2103.11107v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_11107.counterexample_thm_multi_line_subset_budget_indep_lam`: for any
  budget $K_{\mathrm{budget}}$, there exists a dataset with $\lambda \in (0, 1)$ violating the
  $(1 + 1 / 2)$ outlier-trimmed bound for every $t l \le K_{\mathrm{budget}}$ and large $m$.
* `Papers.arxiv_2103_11107.counterexample_thm_multi_line_batch_indep_lam`: for any
  batch-size constant $C_t \ge 1$ and round-count constant $C_l > 0$, there exists an outlier
  dataset with $\lambda \in (0, 1)$ where every choice of $t \le C_t$,
  $l \le C_l \log(2\alpha(k + 1) / (\varepsilon \lambda)) / \log(8 / \varepsilon)$, and
  sufficiently large $m$ violates the $(1 + 1 / 2)$ outlier-trimmed bound.

## Source correspondence

* Section 5 (`l_p_subspace_outliers.tex`, lines 12, 20–22):
  `counterexample_thm_multi_line_subset_budget_indep_lam`,
  `counterexample_thm_multi_line_batch_indep_lam`.
-/

public section

namespace Papers.arxiv_2103_11107

open scoped BigOperators RealInnerProductSpace

/-! ### Shared Coordinate and Orthogonal Distance Helpers -/

private noncomputable def stdBasisOut {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single i (1 : ℝ)

private lemma norm_stdBasisOut {d : ℕ} (i : Fin d) : ‖stdBasisOut i‖ = 1 := by
  simp [stdBasisOut]

private lemma inner_stdBasisOut_right {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪stdBasisOut i, x⟫ = x.ofLp i := by
  simp [stdBasisOut, EuclideanSpace.inner_single_left]

private lemma inner_stdBasisOut_stdBasisOut {d : ℕ} (i j : Fin d) :
    ⟪stdBasisOut i, stdBasisOut j⟫ = if i = j then 1 else 0 := by
  dsimp [stdBasisOut]
  rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
  simp

private lemma norm_smul_stdBasisOut {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (i : Fin d) :
    ‖c • stdBasisOut i‖ = c := by
  rw [norm_smul, norm_stdBasisOut, Real.norm_eq_abs, abs_of_nonneg hc, mul_one]

private lemma simplexVolOut_singleton {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) : simplexVol X {i} = ‖X i‖ := by
  have hins : ({i} : Finset (Fin n)) = insert i ∅ := rfl
  rw [simplexVol_def, Finset.card_singleton, Nat.factorial_one, Nat.cast_one, div_one, hins,
    parallelotopeVol_insert X ∅ (Finset.notMem_empty i), parallelotopeVol_empty, subsetSpan_empty,
    pointSubspaceDist_bot, one_mul]

private lemma forall_inner_eq_zero_of_spanOut {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (s : Set (EuclideanSpace ℝ (Fin d))) (hs : ∀ x ∈ s, ⟪u, x⟫ = 0) :
    ∀ v ∈ Submodule.span ℝ s, ⟪u, v⟫ = 0 := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => exact inner_zero_right u
  | add x y _ _ ihx ihy => rw [inner_add_right, ihx, ihy, add_zero]
  | smul a x _ ih => rw [real_inner_smul_right, ih, mul_zero]

private lemma pointSubspaceDist_smul_eq_of_forall_inner_eq_zeroOut {d : ℕ}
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

private lemma exists_unit_or_zero_span_of_finrank_le_oneOut {d : ℕ}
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

private lemma norm_sq_sub_coord_sq_le_pointSubspaceDist_sqOut {d : ℕ}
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

/-! ### Outlier Dataset Construction and Geometric Bounds -/

private noncomputable def outlierCexPoints (s : ℕ) :
    Fin (4 * s ^ 2 + 1 + 2 * s ^ 2) → EuclideanSpace ℝ (Fin (2 + 2 * s ^ 2)) :=
  fun i ↦
    if _ : i.1 < 4 * s ^ 2 then
      (1 / (s : ℝ)) • stdBasisOut (⟨0, Nat.add_pos_left (by decide) _⟩ : Fin (2 + 2 * s ^ 2))
    else if _ : i.1 = 4 * s ^ 2 then
      stdBasisOut (⟨1, by omega⟩ : Fin (2 + 2 * s ^ 2))
    else
      (2 : ℝ) • stdBasisOut
        (⟨2 + (i.1 - (4 * s ^ 2 + 1)), by have := i.isLt; omega⟩ : Fin (2 + 2 * s ^ 2))

private def outlierCexInliers (s : ℕ) : Finset (Fin (4 * s ^ 2 + 1 + 2 * s ^ 2)) :=
  Finset.univ.filter (fun i ↦ i.1 ≤ 4 * s ^ 2)

private lemma outlierCexPoints_lt {s : ℕ} {i : Fin (4 * s ^ 2 + 1 + 2 * s ^ 2)}
    (hi : i.1 < 4 * s ^ 2) :
    outlierCexPoints s i =
      (1 / (s : ℝ)) • stdBasisOut (⟨0, Nat.add_pos_left (by decide) _⟩ : Fin (2 + 2 * s ^ 2)) := by
  unfold outlierCexPoints
  split_ifs
  rfl

private lemma outlierCexPoints_eq {s : ℕ} {i : Fin (4 * s ^ 2 + 1 + 2 * s ^ 2)}
    (hi : i.1 = 4 * s ^ 2) :
    outlierCexPoints s i = stdBasisOut (⟨1, by omega⟩ : Fin (2 + 2 * s ^ 2)) := by
  unfold outlierCexPoints
  split_ifs <;> first | rfl | omega

private lemma outlierCexPoints_gt {s : ℕ} {i : Fin (4 * s ^ 2 + 1 + 2 * s ^ 2)}
    (hi : 4 * s ^ 2 + 1 ≤ i.1) :
    outlierCexPoints s i =
      (2 : ℝ) • stdBasisOut
        (⟨2 + (i.1 - (4 * s ^ 2 + 1)), by have := i.isLt; omega⟩ : Fin (2 + 2 * s ^ 2)) := by
  unfold outlierCexPoints
  split_ifs <;> first | rfl | omega

private lemma card_filter_lt_eq {m L : ℕ} (hLm : L ≤ m) :
    (Finset.univ.filter (fun i : Fin m ↦ i.1 < L)).card = L := by
  have hbij :
      (Finset.univ.filter (fun i : Fin m ↦ i.1 < L)).card =
        (Finset.univ : Finset (Fin L)).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_
    intro j _
    exact ⟨⟨j.1, lt_of_lt_of_le j.isLt hLm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  simpa using hbij

private lemma card_outlierCexInliers (s : ℕ) :
    (outlierCexInliers s).card = 4 * s ^ 2 + 1 := by
  have hset : outlierCexInliers s = Finset.univ.filter (fun i ↦ i.1 < 4 * s ^ 2 + 1) := by
    ext i
    simp only [outlierCexInliers, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.lt_succ_iff.symm
  rw [hset]
  exact card_filter_lt_eq (m := 4 * s ^ 2 + 1 + 2 * s ^ 2) (L := 4 * s ^ 2 + 1) (by omega)

private lemma card_outlierCexOutliers (s : ℕ) :
    (Finset.univ \ outlierCexInliers s).card = 2 * s ^ 2 := by
  have h1 := Finset.card_sdiff_add_card_inter
    (Finset.univ : Finset (Fin (4 * s ^ 2 + 1 + 2 * s ^ 2))) (outlierCexInliers s)
  rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, card_outlierCexInliers] at h1
  omega

private lemma outlierCexInliers_eq_insert_lt (s : ℕ) :
    let L := 4 * s ^ 2
    let iL : Fin (L + 1 + 2 * s ^ 2) := ⟨L, by omega⟩
    let S_lt : Finset (Fin (L + 1 + 2 * s ^ 2)) := Finset.univ.filter (fun i ↦ i.1 < L)
    iL ∉ S_lt ∧ outlierCexInliers s = insert iL S_lt ∧ S_lt.card = L := by
  refine ⟨by simp, ?_, card_filter_lt_eq (by omega)⟩
  ext i
  simp only [outlierCexInliers, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.ext_iff]
  omega

private lemma outlier_mem_ge {s : ℕ} {j : Fin (4 * s ^ 2 + 1 + 2 * s ^ 2)}
    (hj : j ∉ outlierCexInliers s) : 4 * s ^ 2 + 1 ≤ j.1 := by
  simp only [outlierCexInliers, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
  exact hj

private lemma outlier_span_orth_inlier_axes {s : ℕ}
    {S : Finset (Fin (4 * s ^ 2 + 1 + 2 * s ^ 2))}
    (hS : S ⊆ Finset.univ \ outlierCexInliers s) :
    ∀ v ∈ subsetSpan (outlierCexPoints s) S,
      ⟪stdBasisOut (⟨0, Nat.add_pos_left (by decide) _⟩ : Fin (2 + 2 * s ^ 2)), v⟫ = 0 ∧
        ⟪stdBasisOut (⟨1, by omega⟩ : Fin (2 + 2 * s ^ 2)), v⟫ = 0 := by
  intro v hv
  rw [subsetSpan_def] at hv
  refine ⟨forall_inner_eq_zero_of_spanOut _ _ ?_ v hv,
    forall_inner_eq_zero_of_spanOut _ _ ?_ v hv⟩
  · rintro _ ⟨j, hj, rfl⟩
    rw [outlierCexPoints_gt (outlier_mem_ge (Finset.mem_sdiff.mp (hS hj)).2),
      real_inner_smul_right, inner_stdBasisOut_stdBasisOut]
    simp only [Fin.ext_iff]
    split_ifs with h
    · omega
    · simp
  · rintro _ ⟨j, hj, rfl⟩
    rw [outlierCexPoints_gt (outlier_mem_ge (Finset.mem_sdiff.mp (hS hj)).2),
      real_inner_smul_right, inner_stdBasisOut_stdBasisOut]
    simp only [Fin.ext_iff]
    split_ifs with h
    · omega
    · simp

private lemma outlier_point_dist_sq_of_not_mem {s : ℕ}
    {S : Finset (Fin (4 * s ^ 2 + 1 + 2 * s ^ 2))}
    (hS : S ⊆ Finset.univ \ outlierCexInliers s)
    {j : Fin (4 * s ^ 2 + 1 + 2 * s ^ 2)} (hj_out : j ∉ outlierCexInliers s) (hjS : j ∉ S) :
    pointSubspaceDist (outlierCexPoints s j) (subsetSpan (outlierCexPoints s) S) ^ (2 : ℝ) =
      4 := by
  have hj_ge := outlier_mem_ge hj_out
  have horth : ∀ v ∈ subsetSpan (outlierCexPoints s) S,
      ⟪stdBasisOut (⟨2 + (j.1 - (4 * s ^ 2 + 1)), by have := j.isLt; omega⟩ :
        Fin (2 + 2 * s ^ 2)), v⟫ = 0 := by
    intro v hv
    rw [subsetSpan_def] at hv
    refine forall_inner_eq_zero_of_spanOut _ _ ?_ v hv
    rintro _ ⟨r, hr, rfl⟩
    have hr_ne : r ≠ j := fun h ↦ hjS (h ▸ hr)
    have hr_ge := outlier_mem_ge (Finset.mem_sdiff.mp (hS hr)).2
    rw [outlierCexPoints_gt hr_ge, real_inner_smul_right, inner_stdBasisOut_stdBasisOut]
    have hne_idx :
        (⟨2 + (j.1 - (4 * s ^ 2 + 1)), by have := j.isLt; omega⟩ : Fin (2 + 2 * s ^ 2)) ≠
          ⟨2 + (r.1 - (4 * s ^ 2 + 1)), by have := r.isLt; omega⟩ := by
      intro h
      exact hr_ne (Fin.ext (by have := Fin.mk.inj h; omega)).symm
    simp [hne_idx]
  have hd : pointSubspaceDist (outlierCexPoints s j) (subsetSpan (outlierCexPoints s) S) = 2 := by
    rw [outlierCexPoints_gt hj_ge]
    exact pointSubspaceDist_smul_eq_of_forall_inner_eq_zeroOut (norm_stdBasisOut _) (by norm_num)
      horth
  rw [hd]; norm_num

private lemma outlierCex_inlierErrP_Vopt (s : ℕ) :
    inlierErrP 2 (outlierCexPoints s) (outlierCexInliers s)
      (Submodule.span ℝ
        {stdBasisOut (⟨0, Nat.add_pos_left (by decide) _⟩ : Fin (2 + 2 * s ^ 2))}) = 1 := by
  let V_opt := Submodule.span ℝ
    {stdBasisOut (⟨0, Nat.add_pos_left (by decide) _⟩ : Fin (2 + 2 * s ^ 2))}
  let L := 4 * s ^ 2
  let iL : Fin (L + 1 + 2 * s ^ 2) := ⟨L, by omega⟩
  have hiL_mem : iL ∈ outlierCexInliers s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have hterm : ∀ i ∈ outlierCexInliers s,
      pointSubspaceDist (outlierCexPoints s i) V_opt ^ (2 : ℝ) = if i = iL then 1 else 0 := by
    intro i hi
    have hle : i.1 ≤ L := (Finset.mem_filter.mp hi).2
    by_cases heq : i = iL
    · subst heq
      have hdist : pointSubspaceDist (outlierCexPoints s iL) V_opt = 1 := by
        rw [outlierCexPoints_eq rfl,
          show stdBasisOut (⟨1, by omega⟩ : Fin (2 + 2 * s ^ 2)) =
            (1 : ℝ) • stdBasisOut ⟨1, by omega⟩ from (one_smul _ _).symm]
        refine pointSubspaceDist_smul_eq_of_forall_inner_eq_zeroOut (norm_stdBasisOut _)
          zero_le_one ?_
        refine forall_inner_eq_zero_of_spanOut _ _ ?_
        rintro _ rfl
        rw [inner_stdBasisOut_stdBasisOut]
        norm_num [Fin.ext_iff]
      simp [hdist]
    · have hlt : i.1 < L := lt_of_le_of_ne hle (fun h ↦ heq (Fin.ext h))
      have hmem : outlierCexPoints s i ∈ V_opt := by
        rw [outlierCexPoints_lt hlt]
        exact V_opt.smul_mem _ (Submodule.subset_span rfl)
      simp [heq, pointSubspaceDist_of_mem hmem]
  rw [inlierErrP_def, Finset.sum_congr rfl hterm]
  simp [hiL_mem]

private lemma outlierCex_inlierErrP_opt {s : ℕ} (hs : 0 < s)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin (2 + 2 * s ^ 2))))
    (hV : Module.finrank ℝ V ≤ 1) :
    1 ≤ inlierErrP 2 (outlierCexPoints s) (outlierCexInliers s) V := by
  let L := 4 * s ^ 2
  let n := L + 1 + 2 * s ^ 2
  let d := 2 + 2 * s ^ 2
  obtain ⟨w, hw, hVw⟩ := exists_unit_or_zero_span_of_finrank_le_oneOut V hV
  let a0 : ℝ := ⟪stdBasisOut (⟨0, Nat.add_pos_left (by decide) _⟩ : Fin d), w⟫
  let a1 : ℝ := ⟪stdBasisOut (⟨1, by omega⟩ : Fin d), w⟫
  have ha_sq : a0 ^ 2 + a1 ^ 2 ≤ 1 := by
    have hnorm_w : ‖w‖ ^ 2 ≤ 1 := by
      rcases hw with rfl | hw1
      · norm_num
      · rw [hw1]; norm_num
    let f0 : Fin 2 → Fin d := fun j ↦ ⟨j.1, by omega⟩
    have hinj : Function.Injective f0 := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
    have hsum_le : ∑ j : Fin 2, ‖w.ofLp (f0 j)‖ ^ 2 ≤ ∑ k : Fin d, ‖w.ofLp k‖ ^ 2 := by
      rw [← Finset.sum_image (f := fun k ↦ ‖w.ofLp k‖ ^ 2) (fun _ _ _ _ h ↦ hinj h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hid0 : a0 ^ 2 + a1 ^ 2 = ∑ j : Fin 2, ‖w.ofLp (f0 j)‖ ^ 2 := by
      rw [Fin.sum_univ_two]
      dsimp [a0, a1, f0]
      rw [inner_stdBasisOut_right, inner_stdBasisOut_right]
      simp [sq_abs]
    have hfull : ∑ k : Fin d, ‖w.ofLp k‖ ^ 2 = ‖w‖ ^ 2 := (EuclideanSpace.norm_sq_eq w).symm
    linarith
  have hlt_bound : ∀ i : Fin n, i.1 < L →
      (1 / (s : ℝ) ^ 2) * (1 - a0 ^ 2) ≤
        pointSubspaceDist (outlierCexPoints s i) V ^ 2 := fun i hi ↦ by
    have hbase := norm_sq_sub_coord_sq_le_pointSubspaceDist_sqOut (outlierCexPoints s i) w hw hVw
    have hxnorm : ‖outlierCexPoints s i‖ ^ 2 = 1 / (s : ℝ) ^ 2 := by
      rw [outlierCexPoints_lt hi, norm_smul_stdBasisOut (by positivity)]; ring
    have hxinner : ⟪outlierCexPoints s i, w⟫ = (1 / (s : ℝ)) * a0 := by
      rw [outlierCexPoints_lt hi, real_inner_smul_left]
    rw [hxnorm, hxinner] at hbase
    linarith [show 1 / (s : ℝ) ^ 2 - ((1 / (s : ℝ)) * a0) ^ 2 =
      (1 / (s : ℝ) ^ 2) * (1 - a0 ^ 2) by ring]
  have hL_bound : 1 - a1 ^ 2 ≤ pointSubspaceDist (outlierCexPoints s ⟨L, by omega⟩) V ^ 2 := by
    have hbase := norm_sq_sub_coord_sq_le_pointSubspaceDist_sqOut
      (outlierCexPoints s ⟨L, by omega⟩) w hw hVw
    have hxnorm : ‖outlierCexPoints s ⟨L, by omega⟩‖ ^ 2 = 1 := by
      rw [outlierCexPoints_eq rfl, norm_stdBasisOut, one_pow]
    have hxinner : ⟪outlierCexPoints s ⟨L, by omega⟩, w⟫ = a1 := by
      rw [outlierCexPoints_eq rfl]
    rwa [hxnorm, hxinner] at hbase
  obtain ⟨hiL_not, hpart, hS_lt_card⟩ := outlierCexInliers_eq_insert_lt s
  let S_lt : Finset (Fin n) := Finset.univ.filter (fun i ↦ i.1 < L)
  let iL : Fin n := ⟨L, by omega⟩
  have hsum_lt : (L : ℝ) * ((1 / (s : ℝ) ^ 2) * (1 - a0 ^ 2)) ≤
      ∑ i ∈ S_lt, pointSubspaceDist (outlierCexPoints s i) V ^ (2 : ℝ) := by
    calc
      (L : ℝ) * ((1 / (s : ℝ) ^ 2) * (1 - a0 ^ 2))
        = ∑ _i ∈ S_lt, (1 / (s : ℝ) ^ 2) * (1 - a0 ^ 2) := by
            rw [Finset.sum_const, hS_lt_card, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S_lt, pointSubspaceDist (outlierCexPoints s i) V ^ (2 : ℝ) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Real.rpow_two]
            exact hlt_bound i (Finset.mem_filter.mp hi).2
  have h_iL : 1 - a1 ^ 2 ≤ pointSubspaceDist (outlierCexPoints s iL) V ^ (2 : ℝ) := by
    simpa [Real.rpow_two] using hL_bound
  have hsum_ge :
      (L : ℝ) * ((1 / (s : ℝ) ^ 2) * (1 - a0 ^ 2)) + (1 - a1 ^ 2) ≤
        inlierErrP 2 (outlierCexPoints s) (outlierCexInliers s) V := by
    rw [inlierErrP_def, hpart, Finset.sum_insert hiL_not]
    exact (add_le_add hsum_lt h_iL).trans_eq (add_comm _ _)
  have hs_ne : (s : ℝ) ≠ 0 := by positivity
  have hL_cast : (L : ℝ) = 4 * (s : ℝ) ^ 2 := by dsimp [L]; push_cast; ring
  have h1a0 : 0 ≤ 1 - a0 ^ 2 := by nlinarith [sq_nonneg a1]
  have halg : (L : ℝ) * ((1 / (s : ℝ) ^ 2) * (1 - a0 ^ 2)) + (1 - a1 ^ 2) =
      4 * (1 - a0 ^ 2) + (1 - a1 ^ 2) := by rw [hL_cast]; field_simp
  have hfinal : 1 ≤ 4 * (1 - a0 ^ 2) + (1 - a1 ^ 2) := by nlinarith
  linarith

private lemma outlierCex_errP_Vopt (s : ℕ) :
    errP 2 (outlierCexPoints s)
      (Submodule.span ℝ
        {stdBasisOut (⟨0, Nat.add_pos_left (by decide) _⟩ : Fin (2 + 2 * s ^ 2))}) =
      1 + 8 * (s : ℝ) ^ 2 := by
  let V_opt := Submodule.span ℝ
    {stdBasisOut (⟨0, Nat.add_pos_left (by decide) _⟩ : Fin (2 + 2 * s ^ 2))}
  let S_out : Finset (Fin (4 * s ^ 2 + 1 + 2 * s ^ 2)) := Finset.univ \ outlierCexInliers s
  have hsum_out :
      ∑ i ∈ S_out, pointSubspaceDist (outlierCexPoints s i) V_opt ^ (2 : ℝ) =
        8 * (s : ℝ) ^ 2 := by
    have hpt : ∀ i ∈ S_out,
        pointSubspaceDist (outlierCexPoints s i) V_opt ^ (2 : ℝ) = 4 := fun i hi ↦ by
      have hge := outlier_mem_ge (Finset.mem_sdiff.mp hi).2
      have hdist : pointSubspaceDist (outlierCexPoints s i) V_opt = 2 := by
        rw [outlierCexPoints_gt hge]
        refine pointSubspaceDist_smul_eq_of_forall_inner_eq_zeroOut (norm_stdBasisOut _)
          (by norm_num) ?_
        refine forall_inner_eq_zero_of_spanOut _ _ ?_
        rintro _ rfl
        rw [inner_stdBasisOut_stdBasisOut]
        simp [Fin.ext_iff]
      rw [hdist]; norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, card_outlierCexOutliers, nsmul_eq_mul]
    push_cast; ring
  rw [errP_def, ← Finset.sum_sdiff (Finset.subset_univ (outlierCexInliers s)), add_comm,
    ← inlierErrP_def, outlierCex_inlierErrP_Vopt s]
  change 1 + ∑ i ∈ S_out, pointSubspaceDist (outlierCexPoints s i) V_opt ^ (2 : ℝ) =
    1 + 8 * (s : ℝ) ^ 2
  rw [hsum_out]

private lemma sum_powersetCard_one_eq {n : ℕ} (f : Finset (Fin n) → ℝ)
    (T : Finset (Fin n)) :
    ∑ S ∈ T.powersetCard 1, f S = ∑ i ∈ T, f {i} := by
  refine Finset.sum_bij
    (fun S hS ↦ (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2).choose)
    (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ h ↦ ?_) (fun i hi ↦ ?_) (fun S hS ↦ ?_)
  · have hc := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2).choose_spec
    have hmem : (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2).choose ∈ S := by
      have hsing := Finset.mem_singleton_self
        (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2).choose
      rwa [← hc] at hsing
    exact (Finset.mem_powersetCard.mp hS).1 hmem
  · have hc1 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS₁).2).choose_spec
    have hc2 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS₂).2).choose_spec
    rw [hc1, hc2, h]
  · refine ⟨{i}, Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hi,
      Finset.card_singleton i⟩, ?_⟩
    have hc := (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec
    exact Finset.singleton_injective hc.symm
  · have hc := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2).choose_spec
    rw [← hc]

private lemma outlierCex_volume_stats {s : ℕ} (hs : 0 < s) :
    let X := outlierCexPoints s
    let I := outlierCexInliers s
    volumeSamplingDenom 2 X 1 = 5 + 8 * (s : ℝ) ^ 2 ∧
    ∑ S ∈ (Finset.univ \ I).powersetCard 1, exactVolumeSamplingProb 2 X 1 S =
      (8 * (s : ℝ) ^ 2) / (5 + 8 * (s : ℝ) ^ 2) := by
  intro X I
  let L := 4 * s ^ 2
  let M := 2 * s ^ 2
  let n := L + 1 + M
  have hhs : (s : ℝ) ≠ 0 := by positivity
  have hvol_sq : ∀ i : Fin n, simplexVol X {i} ^ (2 : ℝ) =
      if i.1 < L then 1 / (s : ℝ) ^ 2 else if i.1 = L then 1 else 4 := fun i ↦ by
    rw [simplexVolOut_singleton, Real.rpow_two]
    by_cases h1 : i.1 < L
    · dsimp [X]
      rw [outlierCexPoints_lt h1, norm_smul_stdBasisOut (by positivity),
        ite_eq_left_iff.mpr (by omega)]
      ring
    · by_cases h2 : i.1 = L
      · dsimp [X]
        rw [outlierCexPoints_eq h2, norm_stdBasisOut, ite_eq_right_iff.mpr (by omega),
          ite_eq_left_iff.mpr (by omega)]
        norm_num
      · have h3 : L + 1 ≤ i.1 := by omega
        dsimp [X]
        rw [outlierCexPoints_gt h3, norm_smul_stdBasisOut (by norm_num),
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
        norm_num
  have hsum_out : ∑ i ∈ Finset.univ \ I, simplexVol X {i} ^ (2 : ℝ) = 8 * (s : ℝ) ^ 2 := by
    have hpt : ∀ i ∈ Finset.univ \ I, simplexVol X {i} ^ (2 : ℝ) = 4 := fun i hi ↦ by
      have hge := outlier_mem_ge (Finset.mem_sdiff.mp hi).2
      rw [hvol_sq i, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, card_outlierCexOutliers, nsmul_eq_mul]
    push_cast; ring
  have hsum_in : ∑ i ∈ I, simplexVol X {i} ^ (2 : ℝ) = 5 := by
    obtain ⟨hiL_not, hpart, hS_lt_card⟩ := outlierCexInliers_eq_insert_lt s
    let S_lt : Finset (Fin n) := Finset.univ.filter (fun i ↦ i.1 < L)
    let iL : Fin n := ⟨L, by omega⟩
    have hlt_pt : ∀ i ∈ S_lt, simplexVol X {i} ^ (2 : ℝ) = 1 / (s : ℝ) ^ 2 := fun i hi ↦ by
      rw [hvol_sq i, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_filter.mp hi).2))]
    have hiL_pt : simplexVol X {iL} ^ (2 : ℝ) = 1 := by
      rw [hvol_sq iL, ite_eq_right_iff.mpr (by simp [iL]), ite_eq_left_iff.mpr (by simp [iL])]
    dsimp [I]
    rw [hpart, Finset.sum_insert hiL_not, hiL_pt, Finset.sum_congr rfl hlt_pt,
      Finset.sum_const, hS_lt_card, nsmul_eq_mul]
    push_cast; field_simp; ring
  have hdenom : volumeSamplingDenom 2 X 1 = 5 + 8 * (s : ℝ) ^ 2 := by
    rw [volumeSamplingDenom_def, sum_powersetCard_one_eq,
      ← Finset.sum_sdiff (Finset.subset_univ I), hsum_in, hsum_out, add_comm]
  refine ⟨hdenom, ?_⟩
  have hprob : ∀ S ∈ (Finset.univ \ I).powersetCard 1,
      exactVolumeSamplingProb 2 X 1 S = simplexVol X S ^ (2 : ℝ) / (5 + 8 * (s : ℝ) ^ 2) := by
    intro S hS
    have hSm : S ∈ Finset.univ.powersetCard 1 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, (Finset.mem_powersetCard.mp hS).2⟩
    rw [exactVolumeSamplingProb_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hSm)), hdenom]
  rw [Finset.sum_congr rfl hprob, ← Finset.sum_div,
    sum_powersetCard_one_eq (fun T ↦ simplexVol X T ^ (2 : ℝ)) (Finset.univ \ I), hsum_out]

private lemma outlierCex_outMass_lower {s : ℕ}
    {S : Finset (Fin (4 * s ^ 2 + 1 + 2 * s ^ 2))}
    (hSout : S ⊆ Finset.univ \ outlierCexInliers s) (hScard : S.card ≤ s ^ 2) :
    4 * (s : ℝ) ^ 2 ≤
      ∑ j ∈ Finset.univ \ outlierCexInliers s,
        pointSubspaceDist (outlierCexPoints s j) (subsetSpan (outlierCexPoints s) S) ^ (2 : ℝ) := by
  let I := outlierCexInliers s
  let OutMiss := (Finset.univ \ I) \ S
  have hOutMiss_card : s ^ 2 ≤ OutMiss.card := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ \ I) S
    rw [Finset.inter_eq_right.mpr hSout, card_outlierCexOutliers] at h1
    change OutMiss.card + S.card = 2 * s ^ 2 at h1
    omega
  calc
    4 * (s : ℝ) ^ 2 = ((s ^ 2 : ℕ) : ℝ) * 4 := by push_cast; ring
    _ ≤ (OutMiss.card : ℝ) * 4 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hOutMiss_card) (by norm_num)
    _ = ∑ _j ∈ OutMiss, (4 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ OutMiss, pointSubspaceDist (outlierCexPoints s j)
          (subsetSpan (outlierCexPoints s) S) ^ (2 : ℝ) :=
          Finset.sum_le_sum fun j hj ↦
            (outlier_point_dist_sq_of_not_mem hSout
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2
              (Finset.mem_sdiff.mp hj).2).symm.le
    _ ≤ _ :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦
            Real.rpow_nonneg (pointSubspaceDist_nonneg _ _) 2

private lemma outlierCex_inMass_eq {s : ℕ} (hs : 0 < s)
    {S : Finset (Fin (4 * s ^ 2 + 1 + 2 * s ^ 2))}
    (hSout : S ⊆ Finset.univ \ outlierCexInliers s) :
    ∑ i ∈ outlierCexInliers s,
      pointSubspaceDist (outlierCexPoints s i) (subsetSpan (outlierCexPoints s) S) ^ (2 : ℝ) =
        5 := by
  let L := 4 * s ^ 2
  let n := L + 1 + 2 * s ^ 2
  have horth := outlier_span_orth_inlier_axes hSout
  obtain ⟨hiL_not, hpart, hS_lt_card⟩ := outlierCexInliers_eq_insert_lt s
  let S_lt : Finset (Fin n) := Finset.univ.filter (fun i ↦ i.1 < L)
  let iL : Fin n := ⟨L, by omega⟩
  have hlt_pt : ∀ i ∈ S_lt,
      pointSubspaceDist (outlierCexPoints s i) (subsetSpan (outlierCexPoints s) S) ^ (2 : ℝ) =
        1 / (s : ℝ) ^ 2 := fun i hi ↦ by
    have hd : pointSubspaceDist (outlierCexPoints s i) (subsetSpan (outlierCexPoints s) S) =
        1 / (s : ℝ) := by
      rw [outlierCexPoints_lt (Finset.mem_filter.mp hi).2]
      exact pointSubspaceDist_smul_eq_of_forall_inner_eq_zeroOut (norm_stdBasisOut _)
        (by positivity) fun v hv ↦ (horth v hv).1
    rw [hd, Real.rpow_two]; ring
  have hiL_pt :
      pointSubspaceDist (outlierCexPoints s iL) (subsetSpan (outlierCexPoints s) S) ^ (2 : ℝ) =
        1 := by
    have hd : pointSubspaceDist (outlierCexPoints s iL)
        (subsetSpan (outlierCexPoints s) S) = 1 := by
      rw [outlierCexPoints_eq rfl,
        show stdBasisOut (⟨1, by omega⟩ : Fin (2 + 2 * s ^ 2)) =
          (1 : ℝ) • stdBasisOut ⟨1, by omega⟩ from (one_smul _ _).symm]
      exact pointSubspaceDist_smul_eq_of_forall_inner_eq_zeroOut (norm_stdBasisOut _) zero_le_one
        fun v hv ↦ (horth v hv).2
    rw [hd, Real.one_rpow]
  have hsne : (s : ℝ) ≠ 0 := by positivity
  rw [hpart, Finset.sum_insert hiL_not, hiL_pt, Finset.sum_congr rfl hlt_pt,
    Finset.sum_const, hS_lt_card, nsmul_eq_mul]
  push_cast; field_simp; ring

private lemma outlierCex_subset_err_lower {s : ℕ} (hs : 0 < s)
    {S : Finset (Fin (4 * s ^ 2 + 1 + 2 * s ^ 2))}
    (hS_out : S ⊆ Finset.univ \ outlierCexInliers s) (hS_card : S.card ≤ s ^ 2) :
    3 < outlierTrimmedSubsetErrP 2 (outlierCexPoints s) (outlierCexInliers s).card S := by
  let X := outlierCexPoints s
  let I := outlierCexInliers s
  let L := 4 * s ^ 2
  let n := L + 1 + 2 * s ^ 2
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have horth_span := outlier_span_orth_inlier_axes hS_out
  have hdist_in : ∀ i ∈ I,
      1 / (s : ℝ) ^ 2 ≤ pointSubspaceDist (X i) (subsetSpan X S) ^ (2 : ℝ) := by
    intro i hi
    have hle : i.1 ≤ L := (Finset.mem_filter.mp hi).2
    by_cases hlt : i.1 < L
    · have hd : pointSubspaceDist (X i) (subsetSpan X S) = 1 / (s : ℝ) := by
        dsimp [X]
        rw [outlierCexPoints_lt hlt]
        exact pointSubspaceDist_smul_eq_of_forall_inner_eq_zeroOut (norm_stdBasisOut _)
          (by positivity) fun v hv ↦ (horth_span v hv).1
      rw [hd, Real.rpow_two]; ring_nf; rfl
    · have heq : i.1 = L := by omega
      have hd : pointSubspaceDist (X i) (subsetSpan X S) = 1 := by
        dsimp [X]
        rw [outlierCexPoints_eq heq, show stdBasisOut (⟨1, by omega⟩ : Fin (2 + 2 * s ^ 2)) =
          (1 : ℝ) • stdBasisOut ⟨1, by omega⟩ from (one_smul _ _).symm]
        exact pointSubspaceDist_smul_eq_of_forall_inner_eq_zeroOut (norm_stdBasisOut _)
          zero_le_one fun v hv ↦ (horth_span v hv).2
      rw [hd, Real.one_rpow]
      have hs1 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        nlinarith
      exact div_le_one_of_le₀ hs1 (by positivity)
  let N := nearestInlierSet 2 X I.card (subsetSpan X S)
  have hN_card : N.card = I.card :=
    card_nearestInlierSet 2 X ((Finset.card_le_univ I).trans_eq (Fintype.card_fin n))
      (subsetSpan X S)
  have hIc : I.card = 4 * s ^ 2 + 1 := card_outlierCexInliers s
  have hN_sub_I : I.card ≤ (N ∩ I).card + s ^ 2 := by
    have hsplit : N.card = (N ∩ I).card + (N \ I).card :=
      (Finset.card_inter_add_card_sdiff N I).symm
    by_contra hlt
    push Not at hlt
    have hNI_card : s ^ 2 < (N \ I).card := by omega
    have hnotS : ∃ j ∈ N \ I, j ∉ S := by
      by_contra hall
      push Not at hall
      have hle := Finset.card_le_card (hall : N \ I ⊆ S)
      omega
    obtain ⟨j₀, hj₀_mem, hj₀_notS⟩ := hnotS
    have hNI_out_le : (N \ I).card ≤ 2 * s ^ 2 := by
      have hsub : N \ I ⊆ Finset.univ \ outlierCexInliers s :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
      exact (Finset.card_le_card hsub).trans_eq (card_outlierCexOutliers s)
    have hN_cap_ge : 2 * s ^ 2 + 1 ≤ (N ∩ I).card := by omega
    have hj₀_not_cap : j₀ ∉ N ∩ I := fun h ↦
      (Finset.mem_sdiff.mp hj₀_mem).2 (Finset.mem_inter.mp h).2
    have hsub_N : insert j₀ (N ∩ I) ⊆ N :=
      Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hj₀_mem).1, Finset.inter_subset_left⟩
    have hin_ge : 2 < ∑ i ∈ N ∩ I, pointSubspaceDist (X i) (subsetSpan X S) ^ (2 : ℝ) := by
      have h1 : (2 : ℝ) < ((2 * s ^ 2 + 1 : ℕ) : ℝ) * (1 / (s : ℝ) ^ 2) := by
        have hcast : ((2 * s ^ 2 + 1 : ℕ) : ℝ) = 2 * (s : ℝ) ^ 2 + 1 := by push_cast; ring
        have hsne : (s : ℝ) ≠ 0 := hs_pos.ne'
        rw [hcast, show (2 * (s : ℝ) ^ 2 + 1) * (1 / (s : ℝ) ^ 2) = 2 + 1 / (s : ℝ) ^ 2 by
          field_simp]
        linarith [show 0 < 1 / (s : ℝ) ^ 2 by positivity]
      calc
        (2 : ℝ) < ((2 * s ^ 2 + 1 : ℕ) : ℝ) * (1 / (s : ℝ) ^ 2) := h1
        _ ≤ ((N ∩ I).card : ℝ) * (1 / (s : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN_cap_ge) (by positivity)
        _ = ∑ _i ∈ N ∩ I, (1 / (s : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ N ∩ I, pointSubspaceDist (X i) (subsetSpan X S) ^ (2 : ℝ) :=
              Finset.sum_le_sum fun i hi ↦ hdist_in i (Finset.mem_inter.mp hi).2
    have hgt5 : 5 < outlierTrimmedSubsetErrP 2 X I.card S := by
      rw [outlierTrimmedSubsetErrP_def, inlierSubsetErrP_def, inlierErrP_def]
      have hj4 : pointSubspaceDist (X j₀) (subsetSpan X S) ^ (2 : ℝ) = 4 :=
        outlier_point_dist_sq_of_not_mem hS_out (Finset.mem_sdiff.mp hj₀_mem).2 hj₀_notS
      have hsum_ins : 4 + ∑ i ∈ N ∩ I, pointSubspaceDist (X i) (subsetSpan X S) ^ (2 : ℝ) ≤
          ∑ i ∈ N, pointSubspaceDist (X i) (subsetSpan X S) ^ (2 : ℝ) := by
        rw [← hj4, ← Finset.sum_insert (f := fun i ↦ pointSubspaceDist (X i) (subsetSpan X S) ^
          (2 : ℝ)) hj₀_not_cap]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_N fun _ _ _ ↦
          Real.rpow_nonneg (pointSubspaceDist_nonneg _ _) 2
      linarith
    have htr_le : outlierTrimmedSubsetErrP 2 X I.card S ≤ 5 := by
      refine (outlierTrimmedSubsetErrP_le_inlierSubsetErrP 2 X S (rfl : I.card = I.card)).trans ?_
      rw [inlierSubsetErrP_def, inlierErrP_def, outlierCex_inMass_eq hs hS_out]
    linarith
  have hNI_ge : 3 * s ^ 2 + 1 ≤ (N ∩ I).card := by omega
  have hsum_le : ((3 * s ^ 2 + 1 : ℕ) : ℝ) * (1 / (s : ℝ) ^ 2) ≤
      outlierTrimmedSubsetErrP 2 X I.card S := by
    rw [outlierTrimmedSubsetErrP_def, inlierSubsetErrP_def, inlierErrP_def]
    calc
      ((3 * s ^ 2 + 1 : ℕ) : ℝ) * (1 / (s : ℝ) ^ 2)
        ≤ ((N ∩ I).card : ℝ) * (1 / (s : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNI_ge) (by positivity)
      _ = ∑ _i ∈ N ∩ I, (1 / (s : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ N ∩ I, pointSubspaceDist (X i) (subsetSpan X S) ^ (2 : ℝ) :=
            Finset.sum_le_sum fun i hi ↦ hdist_in i (Finset.mem_inter.mp hi).2
      _ ≤ ∑ i ∈ N, pointSubspaceDist (X i) (subsetSpan X S) ^ (2 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ ↦
              Real.rpow_nonneg (pointSubspaceDist_nonneg _ _) 2
  have hgt3 : 3 < ((3 * s ^ 2 + 1 : ℕ) : ℝ) * (1 / (s : ℝ) ^ 2) := by
    have hcast : ((3 * s ^ 2 + 1 : ℕ) : ℝ) = 3 * (s : ℝ) ^ 2 + 1 := by push_cast; ring
    rw [hcast, show (3 * (s : ℝ) ^ 2 + 1) * (1 / (s : ℝ) ^ 2) = 3 + 1 / (s : ℝ) ^ 2 by
      have : (s : ℝ) ≠ 0 := hs_pos.ne'; field_simp]
    linarith [show 0 < 1 / (s : ℝ) ^ 2 by positivity]
  exact hgt3.trans_le hsum_le

private lemma outlierCex_subset_err_upper {s : ℕ} (hs : 0 < s)
    {S : Finset (Fin (4 * s ^ 2 + 1 + 2 * s ^ 2))} :
    subsetErrP 2 (outlierCexPoints s) S ≤ 5 + 8 * (s : ℝ) ^ 2 := by
  let X := outlierCexPoints s
  have hle := subsetErrP_anti (by norm_num : (0 : ℝ) ≤ 2) X (Finset.empty_subset S)
  rw [subsetErrP_def, errP_def, subsetErrP_def, subsetSpan_empty, errP_def] at hle
  have herr_bot : ∑ i : Fin (4 * s ^ 2 + 1 + 2 * s ^ 2),
      pointSubspaceDist (X i) ⊥ ^ (2 : ℝ) = 5 + 8 * (s : ℝ) ^ 2 := by
    have hpt : ∀ i : Fin (4 * s ^ 2 + 1 + 2 * s ^ 2),
        pointSubspaceDist (X i) ⊥ ^ (2 : ℝ) = simplexVol X {i} ^ (2 : ℝ) := fun i ↦ by
      rw [pointSubspaceDist_bot, simplexVolOut_singleton]
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i,
      ← sum_powersetCard_one_eq (fun T ↦ simplexVol X T ^ (2 : ℝ)) Finset.univ,
      ← volumeSamplingDenom_def]
    exact (outlierCex_volume_stats hs).1
  rw [subsetErrP_def, errP_def]
  exact hle.trans_eq herr_bot

/-! ### Adaptive and MCMC Stay-in-Outliers Lower Bounds -/

private lemma pow_one_sub_ge_bern {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ r : ℕ, 1 - (r : ℝ) * a ≤ (1 - a) ^ r
  | 0 => by simp
  | r + 1 => by
    rw [pow_succ, Nat.cast_succ]
    have hmul := mul_le_mul_of_nonneg_right (pow_one_sub_ge_bern ha0 ha1 r) (sub_nonneg.mpr ha1)
    have hsq : 0 ≤ (r : ℝ) * a ^ 2 := mul_nonneg (Nat.cast_nonneg r) (sq_nonneg a)
    nlinarith

private lemma outlierCex_out_prob {s t l : ℕ} (hs : 4 ≤ s) (htl : 10 * (t * l + 1) ≤ s ^ 2)
    {S : Finset (Fin (4 * s ^ 2 + 1 + 2 * s ^ 2))}
    (hSout : S ⊆ Finset.univ \ outlierCexInliers s) (hScard : S.card ≤ s ^ 2) :
    1 - 1 / (8 * ((t * l : ℕ) + 1 : ℝ)) ≤
        ∑ j ∈ Finset.univ \ outlierCexInliers s, adaptivePointProb 2 (outlierCexPoints s) S j ∧
      0 < subsetErrP 2 (outlierCexPoints s) S := by
  let X := outlierCexPoints s
  let I := outlierCexInliers s
  let outMass := ∑ j ∈ Finset.univ \ I, pointSubspaceDist (X j) (subsetSpan X S) ^ (2 : ℝ)
  have hs0 : 0 < s := by omega
  have hlow : 4 * (s : ℝ) ^ 2 ≤ outMass := outlierCex_outMass_lower hSout hScard
  have hin : ∑ i ∈ I, pointSubspaceDist (X i) (subsetSpan X S) ^ (2 : ℝ) = 5 :=
    outlierCex_inMass_eq hs0 hSout
  have hsum_eq : subsetErrP 2 X S = 5 + outMass := by
    rw [subsetErrP_def, errP_def, ← Finset.sum_sdiff (Finset.subset_univ I), hin, add_comm]
  have hs_real : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hpos_S : 0 < subsetErrP 2 X S := by
    have : (0 : ℝ) < 5 + 4 * (s : ℝ) ^ 2 := by positivity
    linarith
  have hpt_sum : ∑ j ∈ Finset.univ \ I, adaptivePointProb 2 X S j =
      outMass / (5 + outMass) := by
    have hpt : ∀ j ∈ Finset.univ \ I, adaptivePointProb 2 X S j =
        pointSubspaceDist (X j) (subsetSpan X S) ^ (2 : ℝ) / (5 + outMass) := fun j _ ↦ by
      rw [adaptivePointProb_of_pos 2 X S j hpos_S, hsum_eq]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_div]
  have hden : 0 < 5 + outMass := by linarith
  have heq : outMass / (5 + outMass) = 1 - 5 / (5 + outMass) := by field_simp; ring
  have h5 : 5 / (5 + outMass) ≤ 1 / (8 * ((t * l : ℕ) + 1 : ℝ)) := by
    rw [div_le_div_iff₀ hden (by positivity)]
    have htl_r : 10 * ((t * l : ℕ) + 1 : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast htl
    nlinarith
  rw [hpt_sum, heq]
  exact ⟨by linarith, hpos_S⟩

private lemma outlierCex_adapt_stay {s t l : ℕ} (hs : 4 ≤ s) (htl : 10 * (t * l + 1) ≤ s ^ 2) :
    let δ : ℝ := 1 / (8 * ((t * l : ℕ) + 1 : ℝ))
    ∀ r ≤ l, ∀ S : Finset (Fin (4 * s ^ 2 + 1 + 2 * s ^ 2)),
      S ⊆ Finset.univ \ outlierCexInliers s → S.card + t * r ≤ 1 + t * l →
      3 * (1 - ((t * r : ℕ) : ℝ) * δ) ≤
        adaptiveMultiRoundExpect 2 (outlierCexPoints s) t r S
          (outlierTrimmedSubsetErrP 2 (outlierCexPoints s) (outlierCexInliers s).card) := by
  intro δ r
  have hs0 : 0 < s := by omega
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have htl_pos : (0 : ℝ) < ((t * l : ℕ) + 1 : ℝ) := by positivity
  have htlδ : ((t * l : ℕ) + 1 : ℝ) * δ = 1 / 8 := by
    dsimp [δ]; field_simp
  have hδ_le : δ ≤ 1 / 8 := by
    have h1 : (1 : ℝ) * δ ≤ ((t * l : ℕ) + 1 : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos (t * l)) hδ0
    linarith
  induction r with
  | zero =>
    intro _ S hSout hScard
    simp only [Nat.mul_zero, Nat.cast_zero, adaptiveMultiRoundExpect_zero]
    rw [show (3 : ℝ) * (1 - 0 * δ) = 3 by ring]
    exact (outlierCex_subset_err_lower hs0 hSout (by omega)).le
  | succ r ih =>
    intro hrl S hSout hScard
    rw [adaptiveMultiRoundExpect_succ, adaptiveOneRoundExpect_def]
    have htr_le : t * r ≤ t * l := Nat.mul_le_mul_left t (by omega)
    have hSc : S.card ≤ s ^ 2 := by omega
    have hprob := (outlierCex_out_prob hs htl hSout hSc).1
    let X := outlierCexPoints s
    let I := outlierCexInliers s
    let OutBatches : Finset (Fin t → Fin (4 * s ^ 2 + 1 + 2 * s ^ 2)) :=
      Finset.univ.filter (fun B ↦ batchSet B ⊆ Finset.univ \ I)
    have hbatch_sum : 1 - (t : ℝ) * δ ≤ ∑ B ∈ OutBatches, adaptiveBatchProb 2 X S B := by
      have hfilter : OutBatches = Fintype.piFinset (fun _ : Fin t ↦ Finset.univ \ I) := by
        ext B; simp [OutBatches, Fintype.mem_piFinset, Finset.subset_iff, mem_batchSet_iff]
      rw [hfilter]
      simp_rw [adaptiveBatchProb_def]
      rw [← Finset.sum_pow']
      exact (pow_one_sub_ge_bern hδ0 (by linarith) t).trans
        (pow_le_pow_left₀ (by linarith) hprob t)
    have h1mtrδ_pos : 0 ≤ 1 - ((t * r : ℕ) : ℝ) * δ := by
      have hle : ((t * r : ℕ) : ℝ) * δ ≤ ((t * l : ℕ) + 1 : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t * r ≤ t * l + 1)) hδ0
      linarith
    have hterm : ∀ B ∈ OutBatches,
        3 * (1 - ((t * r : ℕ) : ℝ) * δ) * adaptiveBatchProb 2 X S B ≤
          adaptiveBatchProb 2 X S B *
            adaptiveMultiRoundExpect 2 X t r (S ∪ batchSet B)
              (outlierTrimmedSubsetErrP 2 X I.card) := fun B hB ↦ by
      have hsub : S ∪ batchSet B ⊆ Finset.univ \ I :=
        Finset.union_subset hSout (Finset.mem_filter.mp hB).2
      have hcard : (S ∪ batchSet B).card + t * r ≤ 1 + t * l := by
        have h1 := Finset.card_union_le S (batchSet B)
        have h2 := card_batchSet_le B
        rw [Nat.mul_succ] at hScard; omega
      rw [mul_comm (3 * _)]
      exact mul_le_mul_of_nonneg_left (ih (by omega) (S ∪ batchSet B) hsub hcard)
        (adaptiveBatchProb_nonneg 2 X S B)
    calc
      3 * (1 - ((t * (r + 1) : ℕ) : ℝ) * δ)
        ≤ 3 * (1 - ((t * r : ℕ) : ℝ) * δ) * (1 - (t : ℝ) * δ) := by
            rw [Nat.mul_succ, Nat.cast_add]
            nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (t * r)) (Nat.cast_nonneg t))
              (sq_nonneg δ)]
      _ ≤ 3 * (1 - ((t * r : ℕ) : ℝ) * δ) * ∑ B ∈ OutBatches, adaptiveBatchProb 2 X S B :=
            mul_le_mul_of_nonneg_left hbatch_sum (by positivity)
      _ = ∑ B ∈ OutBatches, 3 * (1 - ((t * r : ℕ) : ℝ) * δ) * adaptiveBatchProb 2 X S B := by
            rw [Finset.mul_sum]
      _ ≤ ∑ B ∈ OutBatches, adaptiveBatchProb 2 X S B *
            adaptiveMultiRoundExpect 2 X t r (S ∪ batchSet B)
              (outlierTrimmedSubsetErrP 2 X I.card) := Finset.sum_le_sum hterm
      _ ≤ _ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun B _ _ ↦
              mul_nonneg (adaptiveBatchProb_nonneg 2 X S B)
                (adaptiveMultiRoundExpect_nonneg 2 X t r _ fun _ ↦
                  outlierTrimmedSubsetErrP_nonneg _ _ _ _)

private lemma outlierCex_mcmc_stay {s t l m : ℕ} (hs : 4 ≤ s) (htl : 10 * (t * l + 1) ≤ s ^ 2)
    (hm : 1 + 6 * Real.log (8 * ((t * l : ℕ) + 1 : ℝ)) ≤ (m : ℝ)) :
    let X := outlierCexPoints s
    let I := outlierCexInliers s
    let δ : ℝ := 1 / (8 * ((t * l : ℕ) + 1 : ℝ))
    ∀ S₀ ∈ (Finset.univ \ I).powersetCard 1, ∀ r ≤ l,
      ∀ S : Finset (Fin (4 * s ^ 2 + 1 + 2 * s ^ 2)),
        S₀ ⊆ S → S ⊆ Finset.univ \ I → S.card + t * r ≤ 1 + t * l →
        3 * (1 - 2 * ((t * r : ℕ) : ℝ) * δ) ≤
          mcmcMultiRoundExpect 2 X S₀ t m r S (outlierTrimmedSubsetErrP 2 X I.card) := by
  intro X I δ S₀ hS₀ r
  have hs0 : 0 < s := by omega
  let n := 4 * s ^ 2 + 1 + 2 * s ^ 2
  have hn : 0 < n := by omega
  have hS₀_out : S₀ ⊆ Finset.univ \ I := (Finset.mem_powersetCard.mp hS₀).1
  have hS₀_card : S₀.card = 1 := (Finset.mem_powersetCard.mp hS₀).2
  have hpos_S0 : 0 < subsetErrP 2 X S₀ :=
    (outlierCex_out_prob hs htl hS₀_out (by omega)).2
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have htl_pos : (0 : ℝ) < ((t * l : ℕ) + 1 : ℝ) := by positivity
  have htlδ : ((t * l : ℕ) + 1 : ℝ) * δ = 1 / 8 := by
    dsimp [δ]; field_simp
  have hδ_le : δ ≤ 1 / 8 := by
    have h1 : (1 : ℝ) * δ ≤ ((t * l : ℕ) + 1 : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos (t * l)) hδ0
    linarith
  have hm1_ge : 1 ≤ m := by
    have hlog_nonneg : 0 ≤ Real.log (8 * ((t * l : ℕ) + 1 : ℝ)) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ ((t * l : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (m : ℝ))
  have hexp_doeb : Real.exp (-(((m : ℝ) - 1) * (1 / 3 : ℝ) / 2)) ≤ δ := by
    have h1d : 1 / δ = 8 * ((t * l : ℕ) + 1 : ℝ) := by dsimp [δ]; exact one_div_one_div _
    have harg : Real.log (1 / δ) ≤ ((m : ℝ) - 1) * (1 / 3 : ℝ) / 2 := by rw [h1d]; linarith
    calc
      Real.exp (-(((m : ℝ) - 1) * (1 / 3 : ℝ) / 2))
        ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  have hdom_all : ∀ {S : Finset (Fin n)},
      S₀ ⊆ S → S ⊆ Finset.univ \ I → S.card ≤ s ^ 2 →
      (1 / 3 : ℝ) ≤ subsetErrP 2 X S / subsetErrP 2 X S₀ := fun {S} hS₀S hSout hScard ↦ by
    have hlow_S : 4 * (s : ℝ) ^ 2 ≤ subsetErrP 2 X S := by
      refine (outlierCex_outMass_lower hSout hScard).trans ?_
      rw [subsetErrP_def, errP_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
        Real.rpow_nonneg (pointSubspaceDist_nonneg _ _) 2
    have hup_S0 : subsetErrP 2 X S₀ ≤ 5 + 8 * (s : ℝ) ^ 2 := outlierCex_subset_err_upper hs0
    have hs_real : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    rw [le_div_iff₀ hpos_S0]
    have h12 : 5 + 8 * (s : ℝ) ^ 2 ≤ 12 * (s : ℝ) ^ 2 := by nlinarith
    linarith
  induction r with
  | zero =>
    intro _ S _ hSout hScard
    simp only [Nat.mul_zero, Nat.cast_zero, mcmcMultiRoundExpect_zero]
    rw [show (3 : ℝ) * (1 - 2 * 0 * δ) = 3 by ring]
    exact (outlierCex_subset_err_lower hs0 hSout (by omega)).le
  | succ r ih =>
    intro hrl S hS₀S hSout hScard
    rw [mcmcMultiRoundExpect_succ, mcmcOneRoundExpect_def]
    have htr_le : t * r ≤ t * l := Nat.mul_le_mul_left t (by omega)
    have hSc : S.card ≤ s ^ 2 := by omega
    have hprob := (outlierCex_out_prob hs htl hSout hSc).1
    have hdom := hdom_all hS₀S hSout hSc
    have hβ_le : 1 - δ ≤ 1 - Real.exp (-(((m : ℝ) - 1) *
        (subsetErrP 2 X S / subsetErrP 2 X S₀) / 2)) := by
      refine sub_le_sub_left ((Real.exp_le_exp.mpr ?_).trans hexp_doeb) 1
      have hm0 : 0 ≤ (m : ℝ) - 1 := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm1_ge
        linarith
      nlinarith
    have hpt_mcmc : ∀ j ∈ Finset.univ \ I,
        (1 - δ) * adaptivePointProb 2 X S j ≤ mcmcPointProb 2 X S₀ S m j := fun j _ ↦
      (mul_le_mul_of_nonneg_right hβ_le (adaptivePointProb_nonneg 2 X S j)).trans
        (mcmcPointProb_doeblin_domination_div_subsetErrP X hn (by norm_num) hm1_ge hS₀S hpos_S0 j)
    have hsum_mcmc_pt : 1 - 2 * δ ≤ ∑ j ∈ Finset.univ \ I, mcmcPointProb 2 X S₀ S m j := by
      have h1 : (1 - δ) * (1 - δ) ≤
          (1 - δ) * ∑ j ∈ Finset.univ \ I, adaptivePointProb 2 X S j :=
        mul_le_mul_of_nonneg_left hprob (by linarith)
      have h2 : (1 - δ) * ∑ j ∈ Finset.univ \ I, adaptivePointProb 2 X S j ≤
          ∑ j ∈ Finset.univ \ I, mcmcPointProb 2 X S₀ S m j := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt_mcmc
      nlinarith [sq_nonneg δ]
    let OutBatches : Finset (Fin t → Fin n) :=
      Finset.univ.filter (fun A ↦ batchSet A ⊆ Finset.univ \ I)
    have hbatch_sum : 1 - (t : ℝ) * (2 * δ) ≤ ∑ A ∈ OutBatches, mcmcBatchProb 2 X S₀ S m A := by
      have hfilter : OutBatches = Fintype.piFinset (fun _ : Fin t ↦ Finset.univ \ I) := by
        ext A; simp [OutBatches, Fintype.mem_piFinset, Finset.subset_iff, mem_batchSet_iff]
      rw [hfilter]
      simp_rw [mcmcBatchProb_def]
      rw [← Finset.sum_pow']
      exact (pow_one_sub_ge_bern (by linarith) (by linarith) t).trans
        (pow_le_pow_left₀ (by linarith) hsum_mcmc_pt t)
    have h1m2trδ_pos : 0 ≤ 1 - 2 * ((t * r : ℕ) : ℝ) * δ := by
      have hle : ((t * r : ℕ) : ℝ) * δ ≤ ((t * l : ℕ) + 1 : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t * r ≤ t * l + 1)) hδ0
      linarith
    have hterm : ∀ A ∈ OutBatches,
        3 * (1 - 2 * ((t * r : ℕ) : ℝ) * δ) * mcmcBatchProb 2 X S₀ S m A ≤
          mcmcBatchProb 2 X S₀ S m A *
            mcmcMultiRoundExpect 2 X S₀ t m r (S ∪ batchSet A)
              (outlierTrimmedSubsetErrP 2 X I.card) := fun A hA ↦ by
      have hsub : S ∪ batchSet A ⊆ Finset.univ \ I :=
        Finset.union_subset hSout (Finset.mem_filter.mp hA).2
      have hcard : (S ∪ batchSet A).card + t * r ≤ 1 + t * l := by
        have h1 := Finset.card_union_le S (batchSet A)
        have h2 := card_batchSet_le A
        rw [Nat.mul_succ] at hScard; omega
      rw [mul_comm (3 * _)]
      exact mul_le_mul_of_nonneg_left
        (ih (by omega) (S ∪ batchSet A) (hS₀S.trans Finset.subset_union_left) hsub hcard)
        (mcmcBatchProb_nonneg 2 X S₀ S m A hn)
    calc
      3 * (1 - 2 * ((t * (r + 1) : ℕ) : ℝ) * δ)
        ≤ 3 * (1 - 2 * ((t * r : ℕ) : ℝ) * δ) * (1 - (t : ℝ) * (2 * δ)) := by
            rw [Nat.mul_succ, Nat.cast_add]
            nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (t * r)) (Nat.cast_nonneg t))
              (sq_nonneg δ)]
      _ ≤ 3 * (1 - 2 * ((t * r : ℕ) : ℝ) * δ) * ∑ A ∈ OutBatches, mcmcBatchProb 2 X S₀ S m A :=
            mul_le_mul_of_nonneg_left hbatch_sum (by positivity)
      _ = ∑ A ∈ OutBatches,
            3 * (1 - 2 * ((t * r : ℕ) : ℝ) * δ) * mcmcBatchProb 2 X S₀ S m A := by
            rw [Finset.mul_sum]
      _ ≤ ∑ A ∈ OutBatches, mcmcBatchProb 2 X S₀ S m A *
            mcmcMultiRoundExpect 2 X S₀ t m r (S ∪ batchSet A)
              (outlierTrimmedSubsetErrP 2 X I.card) := Finset.sum_le_sum hterm
      _ ≤ _ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A _ _ ↦
              mul_nonneg (mcmcBatchProb_nonneg 2 X S₀ S m A hn)
                (mcmcMultiRoundExpect_nonneg 2 X S₀ t m r _ hn fun _ ↦
                  outlierTrimmedSubsetErrP_nonneg _ _ _ _)

private lemma outlierCex_core_lower_bound {s t l m : ℕ} (hs : 4 ≤ s)
    (htl : 10 * (t * l + 1) ≤ s ^ 2)
    (hm : 1 + 6 * Real.log (8 * ((t * l : ℕ) + 1 : ℝ)) ≤ (m : ℝ)) :
    let X := outlierCexPoints s
    let I := outlierCexInliers s
    let V_opt := Submodule.span ℝ
      {stdBasisOut (⟨0, Nat.add_pos_left (by decide) _⟩ : Fin (2 + 2 * s ^ 2))}
    let μ := exactVolumeSamplingProb 2 X 1
    let lam : ℝ := 1 / (1 + 8 * (s : ℝ) ^ 2)
    Module.finrank ℝ V_opt ≤ 1 ∧
    inlierErrP 2 X I V_opt = 1 ∧
    (∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin (2 + 2 * s ^ 2))),
      Module.finrank ℝ V ≤ 1 → 1 ≤ inlierErrP 2 X I V) ∧
    (0 < lam ∧ lam < 1) ∧
    lam * errP 2 X V_opt ≤ inlierErrP 2 X I V_opt ∧
    IsAlphaApproxVolumeSampling 2 X 1 1 μ ∧
    (1 + (1 / 2 : ℝ)) * inlierErrP 2 X I V_opt <
      ∑ S₀ ∈ Finset.univ.powersetCard 1,
        μ S₀ * adaptiveMultiRoundExpect 2 X t l S₀ (outlierTrimmedSubsetErrP 2 X I.card) ∧
    (1 + (1 / 2 : ℝ)) * inlierErrP 2 X I V_opt <
      twoPassMcmcExpect 2 X μ t m l (outlierTrimmedSubsetErrP 2 X I.card) := by
  intro X I V_opt μ lam
  have hs0 : 0 < s := by omega
  let n := 4 * s ^ 2 + 1 + 2 * s ^ 2
  have hn : 0 < n := by omega
  have hfin : Module.finrank ℝ V_opt ≤ 1 := by
    have h := finrank_span_le_card (R := ℝ)
      ({stdBasisOut (⟨0, Nat.add_pos_left (by decide) _⟩ : Fin (2 + 2 * s ^ 2))} :
        Set (EuclideanSpace ℝ (Fin (2 + 2 * s ^ 2))))
    refine h.trans ?_
    rw [Set.toFinset_singleton, Finset.card_singleton]
  have hInl : inlierErrP 2 X I V_opt = 1 := outlierCex_inlierErrP_Vopt s
  have hOptInl : ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin (2 + 2 * s ^ 2))),
      Module.finrank ℝ V ≤ 1 → 1 ≤ inlierErrP 2 X I V :=
    fun V hV ↦ outlierCex_inlierErrP_opt hs0 V hV
  have hErr : errP 2 X V_opt = 1 + 8 * (s : ℝ) ^ 2 := outlierCex_errP_Vopt s
  have hs_real : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlam0 : 0 < lam := by dsimp [lam]; positivity
  have hlam1 : lam < 1 := by dsimp [lam]; rw [div_lt_one (by positivity)]; nlinarith
  have hEq1 : lam * errP 2 X V_opt ≤ inlierErrP 2 X I V_opt := by
    rw [hErr, hInl]; dsimp [lam]
    rw [div_mul_cancel₀ _ (by positivity : (1 + 8 * (s : ℝ) ^ 2) ≠ 0)]
  obtain ⟨hdenom, hmass_out⟩ := outlierCex_volume_stats hs0
  have hμ : IsAlphaApproxVolumeSampling 2 X 1 1 μ :=
    isAlphaApproxVolumeSampling_exactVolumeSamplingProb 2 X 1 (by
      have : (0 : ℝ) < 5 + 8 * (s : ℝ) ^ 2 := by positivity
      linarith [hdenom])
  have hmass_ge : 9 / 10 ≤ ∑ S₀ ∈ (Finset.univ \ I).powersetCard 1, μ S₀ := by
    rw [hmass_out, le_div_iff₀ (by positivity)]
    nlinarith
  let δ : ℝ := 1 / (8 * ((t * l : ℕ) + 1 : ℝ))
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have htl_pos : (0 : ℝ) < ((t * l : ℕ) + 1 : ℝ) := by positivity
  have htlδ : ((t * l : ℕ) + 1 : ℝ) * δ = 1 / 8 := by
    dsimp [δ]; field_simp
  have h1m_adapt : 7 / 8 ≤ 1 - ((t * l : ℕ) : ℝ) * δ := by
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith : ((t * l : ℕ) : ℝ) ≤ (t * l : ℕ) + 1) hδ0
    linarith
  have h1m_mcmc : 3 / 4 ≤ 1 - 2 * ((t * l : ℕ) : ℝ) * δ := by linarith
  have hpow_sub : (Finset.univ \ I).powersetCard 1 ⊆ Finset.univ.powersetCard 1 :=
    Finset.powersetCard_mono (Finset.subset_univ _)
  have hadapt_lower :
      (1 + (1 / 2 : ℝ)) * inlierErrP 2 X I V_opt <
        ∑ S₀ ∈ Finset.univ.powersetCard 1,
          μ S₀ * adaptiveMultiRoundExpect 2 X t l S₀ (outlierTrimmedSubsetErrP 2 X I.card) := by
    have hterm : ∀ S₀ ∈ (Finset.univ \ I).powersetCard 1,
        (21 / 8 : ℝ) * μ S₀ ≤
          μ S₀ * adaptiveMultiRoundExpect 2 X t l S₀
            (outlierTrimmedSubsetErrP 2 X I.card) := fun S₀ hS₀ ↦ by
      have hS₀_out : S₀ ⊆ Finset.univ \ I := (Finset.mem_powersetCard.mp hS₀).1
      have hS₀_card : S₀.card = 1 := (Finset.mem_powersetCard.mp hS₀).2
      have h1 := (by linarith : (21 / 8 : ℝ) ≤ 3 * (1 - ((t * l : ℕ) : ℝ) * δ)).trans
        (outlierCex_adapt_stay hs htl l le_rfl S₀ hS₀_out (by omega))
      rw [mul_comm (21 / 8 : ℝ)]
      exact mul_le_mul_of_nonneg_left h1 (hμ.nonneg S₀)
    have hsum1 : (9 / 10 : ℝ) * (21 / 8) ≤
        ∑ S₀ ∈ (Finset.univ \ I).powersetCard 1,
          μ S₀ * adaptiveMultiRoundExpect 2 X t l S₀ (outlierTrimmedSubsetErrP 2 X I.card) := by
      calc
        (9 / 10 : ℝ) * (21 / 8)
          ≤ (∑ S₀ ∈ (Finset.univ \ I).powersetCard 1, μ S₀) * (21 / 8) :=
              mul_le_mul_of_nonneg_right hmass_ge (by norm_num)
        _ = ∑ S₀ ∈ (Finset.univ \ I).powersetCard 1, (21 / 8 : ℝ) * μ S₀ := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ _ := Finset.sum_le_sum hterm
    have hsum2 :
        ∑ S₀ ∈ (Finset.univ \ I).powersetCard 1,
            μ S₀ * adaptiveMultiRoundExpect 2 X t l S₀ (outlierTrimmedSubsetErrP 2 X I.card) ≤
          ∑ S₀ ∈ Finset.univ.powersetCard 1,
            μ S₀ * adaptiveMultiRoundExpect 2 X t l S₀ (outlierTrimmedSubsetErrP 2 X I.card) :=
      Finset.sum_le_sum_of_subset_of_nonneg hpow_sub fun S₀ _ _ ↦
        mul_nonneg (hμ.nonneg S₀)
          (adaptiveMultiRoundExpect_nonneg 2 X t l S₀ fun _ ↦
            outlierTrimmedSubsetErrP_nonneg _ _ _ _)
    rw [hInl]; linarith
  have hmcmc_lower :
      (1 + (1 / 2 : ℝ)) * inlierErrP 2 X I V_opt <
        twoPassMcmcExpect 2 X μ t m l (outlierTrimmedSubsetErrP 2 X I.card) := by
    have hterm : ∀ S₀ ∈ (Finset.univ \ I).powersetCard 1,
        (9 / 4 : ℝ) * μ S₀ ≤
          μ S₀ * mcmcMultiRoundExpect 2 X S₀ t m l S₀
            (outlierTrimmedSubsetErrP 2 X I.card) := fun S₀ hS₀ ↦ by
      have hS₀_out : S₀ ⊆ Finset.univ \ I := (Finset.mem_powersetCard.mp hS₀).1
      have hS₀_card : S₀.card = 1 := (Finset.mem_powersetCard.mp hS₀).2
      have h1 := (by linarith : (9 / 4 : ℝ) ≤ 3 * (1 - 2 * ((t * l : ℕ) : ℝ) * δ)).trans
        (outlierCex_mcmc_stay hs htl hm S₀ hS₀ l le_rfl S₀ Finset.Subset.rfl hS₀_out (by omega))
      rw [mul_comm (9 / 4 : ℝ)]
      exact mul_le_mul_of_nonneg_left h1 (hμ.nonneg S₀)
    have hsum1 : (9 / 10 : ℝ) * (9 / 4) ≤
        ∑ S₀ ∈ (Finset.univ \ I).powersetCard 1,
          μ S₀ * mcmcMultiRoundExpect 2 X S₀ t m l S₀
            (outlierTrimmedSubsetErrP 2 X I.card) := by
      calc
        (9 / 10 : ℝ) * (9 / 4)
          ≤ (∑ S₀ ∈ (Finset.univ \ I).powersetCard 1, μ S₀) * (9 / 4) :=
              mul_le_mul_of_nonneg_right hmass_ge (by norm_num)
        _ = ∑ S₀ ∈ (Finset.univ \ I).powersetCard 1, (9 / 4 : ℝ) * μ S₀ := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ _ := Finset.sum_le_sum hterm
    have hsum2 :
        ∑ S₀ ∈ (Finset.univ \ I).powersetCard 1,
            μ S₀ * mcmcMultiRoundExpect 2 X S₀ t m l S₀
              (outlierTrimmedSubsetErrP 2 X I.card) ≤
          twoPassMcmcExpect 2 X μ t m l (outlierTrimmedSubsetErrP 2 X I.card) := by
      rw [twoPassMcmcExpect_eq_sum_powersetCard 2 X (fun _ ↦ hμ.eq_zero_of_notMem)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hpow_sub fun S₀ _ _ ↦
        mul_nonneg (hμ.nonneg S₀)
          (mcmcMultiRoundExpect_nonneg 2 X S₀ t m l S₀ hn fun _ ↦
            outlierTrimmedSubsetErrP_nonneg _ _ _ _)
    rw [hInl]; linarith
  exact ⟨hfin, hInl, hOptInl, ⟨hlam0, hlam1⟩, hEq1, hμ, hadapt_lower, hmcmc_lower⟩

/-! ### Counterexample 4: Subset-Budget and Batch-Size Independence of $1 / \lambda$ -/

/-- Counterexample showing that any sample-size budget $t l \le K_{\mathrm{budget}}$ independent of
$1 / \lambda$ fails the $(1 + \varepsilon)$ outlier-trimmed subspace approximation guarantee (with
$k = 1$, $\varepsilon = 1 / 2$, and exact $\ell_2$ volume sampling $\alpha = 1$), both for adaptive
sampling and for two-pass MCMC sampling at all sufficiently large walk lengths $m$. -/
theorem counterexample_thm_multi_line_subset_budget_indep_lam (K_budget : ℕ) :
    ∃ (n d : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
      (V_opt : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
      (μ : Finset (Fin n) → ℝ) (M₀ : ℕ),
      Module.finrank ℝ V_opt ≤ 1 ∧
      inlierErrP 2 X I V_opt = 1 ∧
      (∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
        Module.finrank ℝ V ≤ 1 → 1 ≤ inlierErrP 2 X I V) ∧
      (0 < lam ∧ lam < 1) ∧
      lam * errP 2 X V_opt ≤ inlierErrP 2 X I V_opt ∧
      IsAlphaApproxVolumeSampling 2 X 1 1 μ ∧
      ∀ t l m : ℕ, t * l ≤ K_budget → M₀ ≤ m →
        (1 + (1 / 2 : ℝ)) * inlierErrP 2 X I V_opt <
          ∑ S₀ ∈ Finset.univ.powersetCard 1,
            μ S₀ * adaptiveMultiRoundExpect 2 X t l S₀ (outlierTrimmedSubsetErrP 2 X I.card) ∧
        (1 + (1 / 2 : ℝ)) * inlierErrP 2 X I V_opt <
          twoPassMcmcExpect 2 X μ t m l (outlierTrimmedSubsetErrP 2 X I.card) := by
  let s : ℕ := 10 * (K_budget + 1) + 4
  have hs4 : 4 ≤ s := by omega
  have htl_s : ∀ t l : ℕ, t * l ≤ K_budget → 10 * (t * l + 1) ≤ s ^ 2 := fun t l htl ↦ by
    have h1 : t * l + 1 ≤ K_budget + 1 := by omega
    have hs_ge : 10 * (K_budget + 1) ≤ s := by omega
    nlinarith
  let M₀ : ℕ := Nat.ceil (1 + 6 * Real.log (8 * ((K_budget : ℝ) + 1))) + 1
  refine ⟨4 * s ^ 2 + 1 + 2 * s ^ 2, 2 + 2 * s ^ 2, outlierCexPoints s, outlierCexInliers s,
    Submodule.span ℝ {stdBasisOut (⟨0, Nat.add_pos_left (by decide) _⟩ : Fin (2 + 2 * s ^ 2))},
    1 / (1 + 8 * (s : ℝ) ^ 2), exactVolumeSamplingProb 2 (outlierCexPoints s) 1, M₀, ?_⟩
  have hm0_le : 1 + 6 * Real.log (8 * (((0 * 0 : ℕ) : ℝ) + 1)) ≤ (M₀ : ℝ) := by
    have hm1 : 1 + 6 * Real.log (8 * (((0 * 0 : ℕ) : ℝ) + 1)) ≤
        1 + 6 * Real.log (8 * ((K_budget : ℝ) + 1)) := by
      gcongr; simp
    have hm2 : (Nat.ceil (1 + 6 * Real.log (8 * ((K_budget : ℝ) + 1))) : ℝ) ≤ M₀ :=
      Nat.cast_le.mpr (Nat.le_succ _)
    exact hm1.trans ((Nat.le_ceil _).trans hm2)
  have hbase := outlierCex_core_lower_bound (s := s) (t := 0) (l := 0) (m := M₀) hs4
    (htl_s 0 0 (by omega)) hm0_le
  rcases hbase with ⟨hfin, hInl, hOptInl, hlam, hEq1, hμ, _, _⟩
  refine ⟨hfin, hInl, hOptInl, hlam, hEq1, hμ, fun t l m htl hm ↦ ?_⟩
  have hm_ge : 1 + 6 * Real.log (8 * ((t * l : ℕ) + 1 : ℝ)) ≤ (m : ℝ) := by
    have hlog_le : Real.log (8 * ((t * l : ℕ) + 1 : ℝ)) ≤
        Real.log (8 * ((K_budget : ℝ) + 1)) := by
      refine Real.log_le_log (by positivity) ?_
      have hcast : ((t * l : ℕ) + 1 : ℝ) ≤ (K_budget : ℝ) + 1 :=
        by exact_mod_cast (by omega : t * l + 1 ≤ K_budget + 1)
      linarith
    have hceil : 1 + 6 * Real.log (8 * ((K_budget : ℝ) + 1)) ≤ (M₀ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    have hm_r : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hrun := outlierCex_core_lower_bound (s := s) (t := t) (l := l) (m := m) hs4
    (htl_s t l htl) hm_ge
  exact ⟨hrun.2.2.2.2.2.2.1, hrun.2.2.2.2.2.2.2⟩

/-- Counterexample showing that for any batch-size constant $C_t \ge 1$ and round-count constant
$C_l > 0$, choosing $1 \le t \le C_t$ independent of $1 / \lambda$ with
$1 \le l \le C_l \log(2 \alpha (k + 1) / (\varepsilon \lambda)) / \log(8 / \varepsilon)$ still fails
the $(1 + \varepsilon)$ outlier-trimmed bound (with $k = 1$, $\varepsilon = 1 / 2$, $\alpha = 1$)
for all sufficiently small $\lambda \in (0, 1)$ and all sufficiently large walk lengths $m$. -/
theorem counterexample_thm_multi_line_batch_indep_lam {C_t C_l : ℝ}
    (hCt : 1 ≤ C_t) (hCl : 0 < C_l) :
    ∃ (n d : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
      (V_opt : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
      (μ : Finset (Fin n) → ℝ) (t l M₀ : ℕ),
      1 ≤ t ∧ (t : ℝ) ≤ C_t ∧
      1 ≤ l ∧
      (l : ℝ) ≤ C_l * Real.log (2 * 1 * ((1 : ℝ) + 1) / ((1 / 2 : ℝ) * lam)) /
        Real.log (8 / (1 / 2 : ℝ)) ∧
      Module.finrank ℝ V_opt ≤ 1 ∧
      inlierErrP 2 X I V_opt = 1 ∧
      (∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
        Module.finrank ℝ V ≤ 1 → 1 ≤ inlierErrP 2 X I V) ∧
      (0 < lam ∧ lam < 1) ∧
      lam * errP 2 X V_opt ≤ inlierErrP 2 X I V_opt ∧
      IsAlphaApproxVolumeSampling 2 X 1 1 μ ∧
      ∀ m : ℕ, M₀ ≤ m →
        (1 + (1 / 2 : ℝ)) * inlierErrP 2 X I V_opt <
          ∑ S₀ ∈ Finset.univ.powersetCard 1,
            μ S₀ * adaptiveMultiRoundExpect 2 X t l S₀ (outlierTrimmedSubsetErrP 2 X I.card) ∧
        (1 + (1 / 2 : ℝ)) * inlierErrP 2 X I V_opt <
          twoPassMcmcExpect 2 X μ t m l (outlierTrimmedSubsetErrP 2 X I.card) := by
  let B_l : ℕ := Nat.ceil (4 / C_l) + 4
  let K : ℕ := Nat.ceil (160 * C_t * C_l) + 2 ^ B_l + 10
  let s : ℕ := 10 * K + 10
  have hs4 : 4 ≤ s := by omega
  let lam : ℝ := 1 / (1 + 8 * (s : ℝ) ^ 2)
  let t : ℕ := Nat.floor C_t
  let rhs_l : ℝ := C_l * Real.log (2 * 1 * ((1 : ℝ) + 1) / ((1 / 2 : ℝ) * lam)) /
    Real.log (8 / (1 / 2 : ℝ))
  have hlog16_ge : 1 ≤ Real.log (8 / (1 / 2 : ℝ)) := by
    have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos (1 / 2 : ℝ)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    have hexp_half : Real.exp (1 / 2) ≤ 2 := by linarith
    have hexp1_eq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; norm_num
    have hexp1_le4 : Real.exp 1 ≤ 4 := by
      rw [hexp1_eq]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [show (8 / (1 / 2 : ℝ) : ℝ) = 16 by norm_num, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have harg_eq : 2 * 1 * ((1 : ℝ) + 1) / ((1 / 2 : ℝ) * lam) = 8 * (1 + 8 * (s : ℝ) ^ 2) := by
    dsimp [lam]; field_simp; ring
  have hrhs_l_nonneg : 0 ≤ rhs_l := by
    dsimp [rhs_l]
    rw [harg_eq]
    have h1 : 1 ≤ 8 * (1 + 8 * (s : ℝ) ^ 2) := by nlinarith [sq_nonneg (s : ℝ)]
    exact div_nonneg (mul_nonneg hCl.le (Real.log_nonneg h1)) (by linarith)
  let l : ℕ := Nat.floor rhs_l
  have ht_pos : 1 ≤ t := Nat.floor_pos.mpr hCt
  have ht_le : (t : ℝ) ≤ C_t := Nat.floor_le (by linarith)
  have hl_le : (l : ℝ) ≤ rhs_l := Nat.floor_le hrhs_l_nonneg
  have hK_real : 160 * C_t * C_l ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by
      dsimp [K]; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hKs_nat : 10 * K ≤ s := by dsimp [s]; omega
  have hKs : (K : ℝ) * 10 ≤ (s : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hKs_nat
    push_cast at this
    linarith
  have hl_pos : 1 ≤ l := by
    refine Nat.floor_pos.mpr ?_
    dsimp [rhs_l]
    rw [harg_eq, show (8 / (1 / 2 : ℝ) : ℝ) = 16 by norm_num, one_le_div (by positivity)]
    have h2_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h16_exp4 : (16 : ℝ) ≤ Real.exp 4 := by
      have hp : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h2_exp1 4
      have hexp4 : Real.exp 1 ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
    have hlog16_le4 : Real.log 16 ≤ 4 :=
      (Real.log_le_log (by norm_num) h16_exp4).trans_eq (Real.log_exp 4)
    have hBl_ge : 4 / C_l ≤ (B_l : ℝ) := by
      have h1 : 4 / C_l ≤ (Nat.ceil (4 / C_l) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (4 / C_l) : ℝ) ≤ (B_l : ℝ) := by exact_mod_cast Nat.le_add_right _ 4
      exact h1.trans h2
    have h4_le_Cl_Bl : 4 ≤ C_l * (B_l : ℝ) := by
      rw [mul_comm]; exact (div_le_iff₀ hCl).mp hBl_ge
    have h2pow_le_s : (2 : ℝ) ^ B_l ≤ (s : ℝ) := by
      have hK2 : 2 ^ B_l ≤ K := by
        dsimp [K]
        exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
      have hnat : 2 ^ B_l ≤ s := hK2.trans (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide))
        (Nat.le_add_right _ _))
      exact_mod_cast hnat
    have hlog2_pos : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have hm := mul_le_mul_of_nonneg_right hneg (Real.exp_pos (1 / 2 : ℝ)).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
        linarith
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_le_log (Real.exp_pos _) hexp_half
    have hlog_ge_Bl : (B_l : ℝ) ≤ Real.log (8 * (1 + 8 * (s : ℝ) ^ 2)) := by
      have hpow_le : (2 : ℝ) ^ (2 * B_l) ≤ 8 * (1 + 8 * (s : ℝ) ^ 2) := by
        rw [show (2 : ℝ) ^ (2 * B_l) = ((2 : ℝ) ^ B_l) ^ 2 by rw [mul_comm, pow_mul]]
        have hsq : ((2 : ℝ) ^ B_l) ^ 2 ≤ (s : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2pow_le_s 2
        nlinarith [sq_nonneg (s : ℝ)]
      have hlog_pow : ((2 * B_l : ℕ) : ℝ) * (1 / 2 : ℝ) ≤
          Real.log ((2 : ℝ) ^ (2 * B_l)) := by
        rw [Real.log_pow]
        exact mul_le_mul_of_nonneg_left hlog2_pos (Nat.cast_nonneg _)
      have hBl_eq : (B_l : ℝ) = ((2 * B_l : ℕ) : ℝ) * (1 / 2 : ℝ) := by push_cast; ring
      exact hBl_eq ▸ hlog_pow.trans (Real.log_le_log (by positivity) hpow_le)
    exact hlog16_le4.trans (h4_le_Cl_Bl.trans (mul_le_mul_of_nonneg_left hlog_ge_Bl hCl.le))
  have htl_bound : 10 * (t * l + 1) ≤ s ^ 2 := by
    have hs_big : 160 * C_t * C_l ≤ (s : ℝ) / 2 := by
      have hdiv_nonneg : 0 ≤ 4 / C_l := div_nonneg (by norm_num) hCl.le
      linarith
    have hs10_nat : 10 ≤ s := by dsimp [s]; omega
    have hs10 : (10 : ℝ) ≤ (s : ℝ) := (Nat.cast_le (α := ℝ)).mpr hs10_nat |>.trans_eq' (by norm_num)
    have hlog_lin : Real.log (2 * 1 * ((1 : ℝ) + 1) / ((1 / 2 : ℝ) * lam)) ≤ 8 * (s : ℝ) := by
      have hpoly : 8 * (1 + 8 * (s : ℝ) ^ 2) ≤ (8 * (s : ℝ)) ^ 3 / 27 := by nlinarith
      have hexp_cube : (8 * (s : ℝ)) ^ 3 / 27 ≤ Real.exp (8 * (s : ℝ)) := by
        have h1 : (8 * (s : ℝ)) / 3 ≤ Real.exp (8 * (s : ℝ) / 3) := by
          linarith [Real.add_one_le_exp (8 * (s : ℝ) / 3)]
        have h3 : (8 * (s : ℝ) / 3) ^ 3 ≤ Real.exp (8 * (s : ℝ) / 3) ^ 3 :=
          pow_le_pow_left₀ (by linarith) h1 3
        rw [← Real.exp_nat_mul, show (3 : ℕ) * (8 * (s : ℝ) / 3) = 8 * (s : ℝ) by ring] at h3
        linarith [show (8 * (s : ℝ) / 3) ^ 3 = (8 * (s : ℝ)) ^ 3 / 27 by ring]
      rw [harg_eq]
      exact (Real.log_le_log (by positivity) (hpoly.trans hexp_cube)).trans_eq (Real.log_exp _)
    have hl_s : (l : ℝ) ≤ 8 * C_l * (s : ℝ) := by
      have hnum : 0 ≤ C_l * Real.log (2 * 1 * ((1 : ℝ) + 1) / ((1 / 2 : ℝ) * lam)) := by
        rw [harg_eq]
        exact mul_nonneg hCl.le (Real.log_nonneg (by nlinarith [sq_nonneg (s : ℝ)]))
      have hdiv1 : rhs_l ≤ C_l * Real.log (2 * 1 * ((1 : ℝ) + 1) / ((1 / 2 : ℝ) * lam)) :=
        div_le_self hnum hlog16_ge
      have hdiv2 : C_l * Real.log (2 * 1 * ((1 : ℝ) + 1) / ((1 / 2 : ℝ) * lam)) ≤
          8 * C_l * (s : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_left hlog_lin hCl.le]
      exact hl_le.trans (hdiv1.trans hdiv2)
    have htl_r : ((10 * (t * l + 1) : ℕ) : ℝ) ≤ ((s ^ 2 : ℕ) : ℝ) := by
      have htl1 : (t : ℝ) * (l : ℝ) ≤ 8 * C_t * C_l * (s : ℝ) := by
        have := mul_le_mul ht_le hl_s (Nat.cast_nonneg l) (by linarith)
        linarith
      have htl2 : 10 * ((t : ℝ) * (l : ℝ) + 1) ≤ (s : ℝ) ^ 2 := by nlinarith
      push_cast
      linarith
    exact (Nat.cast_le (α := ℝ)).mp htl_r
  let M₀ : ℕ := Nat.ceil (1 + 6 * Real.log (8 * ((t * l : ℕ) + 1 : ℝ))) + 1
  refine ⟨4 * s ^ 2 + 1 + 2 * s ^ 2, 2 + 2 * s ^ 2, outlierCexPoints s, outlierCexInliers s,
    Submodule.span ℝ {stdBasisOut (⟨0, Nat.add_pos_left (by decide) _⟩ : Fin (2 + 2 * s ^ 2))},
    lam, exactVolumeSamplingProb 2 (outlierCexPoints s) 1, t, l, M₀,
    ht_pos, ht_le, hl_pos, hl_le, ?_⟩
  have hm0_le : 1 + 6 * Real.log (8 * ((t * l : ℕ) + 1 : ℝ)) ≤ (M₀ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hbase0 := outlierCex_core_lower_bound (s := s) (t := t) (l := l) (m := M₀) hs4 htl_bound
    hm0_le
  rcases hbase0 with ⟨hfin, hInl, hOptInl, hlam, hEq1, hμ, _, _⟩
  refine ⟨hfin, hInl, hOptInl, hlam, hEq1, hμ, fun m hm ↦ ?_⟩
  have hm_r : 1 + 6 * Real.log (8 * ((t * l : ℕ) + 1 : ℝ)) ≤ (m : ℝ) :=
    hm0_le.trans (Nat.cast_le.mpr hm)
  have hrun := outlierCex_core_lower_bound (s := s) (t := t) (l := l) (m := m) hs4 htl_bound hm_r
  exact ⟨hrun.2.2.2.2.2.2.1, hrun.2.2.2.2.2.2.2⟩

end Papers.arxiv_2103_11107
