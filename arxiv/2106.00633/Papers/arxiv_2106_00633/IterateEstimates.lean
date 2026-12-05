module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philip Trautmann and Daniel Walter,
"A fast Primal-Dual-Active-Jump method for minimization in $\mathrm{BV}((0,T);\mathbb{R}^d)$",
arXiv:2106.00633 (arXiv:2106.00633v1), https://arxiv.org/abs/2106.00633.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2106_00633.LinearResidual

/-!
# Total-Variation Norm and $L^1$ Convergence Estimates for Iterates

Formalizes the total-variation norm and $L^1$ iterate error bounds from the final part of
Section 5.2 of Trautmann–Walter:

- Total-variation norm convergence estimate (Lemma 24) in
  `norm_derivMeasure_sub_le_of_localActiveIdx`.
- Active-set constant offset `activeConstOffset`, piecewise-constant iterate decomposition
  `iterate_eq_constBV_add_sum_jumpIndicator`, and $L^1$ convergence estimate (Lemma 25)
  in `toL1_sub_norm_le_of_localActiveIdx`.

## Source correspondence

Reference: `arXiv:2106.00633v1` (`SuperfastBV.tex`, Section 5.2, lines 1257–1330):

- Lemma 24 — `norm_derivMeasure_sub_le_of_localActiveIdx`.
- Eq. (5.17), Lemma 25 — `activeConstOffset`,
  `iterate_eq_constBV_add_sum_jumpIndicator`, `toL1_sub_norm_le_of_localActiveIdx`.

Notation note: lines 1307, 1321, and 1323 print `\mu^k_i` in place of `\mu^k_j`, and line 1307
omits the factor `T` before the jump-weight mismatch sum (present in the proof at line 1323 and
in `toL1_sub_norm_le_of_localActiveIdx`, though absorbed asymptotically via Proposition 26).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace ZeroAtInfty MeasureTheory.VectorIntervalBV

namespace Papers.arxiv_2106_00633

/-! ### 1. Total-variation norm convergence estimate (`lem:estofnorms`) -/

section IterateNormEstimate

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

/-- Under disjoint local balls `(tBar i - R, tBar i + R)` covering all active jump positions of `A`,
the total variation of `A.measure` decomposes additively as `∑ i, ‖localizedMeas A tBar R i‖`. -/
theorem norm_measure_eq_sum_norm_localizedMeas (A : ActiveSet T d) {N : ℕ}
    {tBar : Fin N → Ioo (0 : ℝ) T} {R : ℝ}
    (hR_disj : Pairwise fun i₁ i₂ : Fin N ↦
      Disjoint (Ioo ((tBar i₁ : ℝ) - R) ((tBar i₁ : ℝ) + R))
        (Ioo ((tBar i₂ : ℝ) - R) ((tBar i₂ : ℝ) + R)))
    (huniv : (Finset.univ : Finset (Fin A.size)) =
      Finset.univ.biUnion (localActiveIdx A tBar R)) :
    ‖A.measure‖ = ∑ i : Fin N, ‖localizedMeas A tBar R i‖ := by
  classical
  let pos : Fin A.size → Ioo (0 : ℝ) T := fun j ↦ (A.jump j).pos
  let vec : Fin A.size → EuclideanSpace ℝ (Fin d) := fun j ↦ A.weight j • (A.jump j).dir
  have hA_eq : A.measure = ∑ j : Fin A.size, VectorMeasure.bvDirac (pos j) (vec j) := by
    rw [ActiveSet.measure_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ActiveJump.toMeasure_def, VectorMeasure.bvDirac_smul]
  have hA_norm : ‖A.measure‖ =
      ∑ x ∈ Finset.univ.image pos, ‖∑ j ∈ Finset.univ with pos j = x, vec j‖ := by
    rw [hA_eq]
    exact VectorMeasure.norm_finset_sum_bvDirac_eq_sum_image Finset.univ pos vec
  let S : Fin N → Finset (Ioo (0 : ℝ) T) := fun i ↦ (localActiveIdx A tBar R i).image pos
  have hS_disj : Pairwise fun i₁ i₂ : Fin N ↦ Disjoint (S i₁) (S i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨j₂, hj₂, hpos_eq⟩ := Finset.mem_image.mp hx₂
    rw [mem_localActiveIdx] at hj₁ hj₂
    change pos j₂ = pos j₁ at hpos_eq
    have hx₂' : ((pos j₁ : Ioo (0 : ℝ) T) : ℝ) ∈
        Ioo ((tBar i₂ : ℝ) - R) ((tBar i₂ : ℝ) + R) := by
      simpa only [← hpos_eq] using hj₂
    exact Set.disjoint_left.mp (hR_disj hne) hj₁ hx₂'
  have himage_eq : Finset.univ.image pos = Finset.univ.biUnion S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, rfl⟩
      have hj : j ∈ Finset.univ.biUnion (localActiveIdx A tBar R) := huniv ▸ Finset.mem_univ j
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
      exact ⟨i, j, hi, rfl⟩
    · rintro ⟨i, j, _, rfl⟩
      exact ⟨j, rfl⟩
  have hloc_norm : ∀ i : Fin N, ‖localizedMeas A tBar R i‖ =
      ∑ x ∈ S i, ‖∑ j ∈ localActiveIdx A tBar R i with pos j = x, vec j‖ := fun i ↦ by
    have h_eq : localizedMeas A tBar R i =
        ∑ j ∈ localActiveIdx A tBar R i, VectorMeasure.bvDirac (pos j) (vec j) := by
      rw [localizedMeas_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ActiveJump.toMeasure_def, VectorMeasure.bvDirac_smul]
    rw [h_eq]
    exact VectorMeasure.norm_finset_sum_bvDirac_eq_sum_image (localActiveIdx A tBar R i) pos vec
  have hfilter_eq : ∀ (i : Fin N) (x : Ioo (0 : ℝ) T), x ∈ S i →
      Finset.univ.filter (fun j ↦ pos j = x) =
        (localActiveIdx A tBar R i).filter (fun j ↦ pos j = x) := fun i x hx ↦ by
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_localActiveIdx] at hj₀
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_localActiveIdx]
    refine ⟨fun hj ↦ ⟨?_, hj⟩, fun h ↦ h.2⟩
    change ((pos j : Ioo (0 : ℝ) T) : ℝ) ∈ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R)
    rw [hj]
    exact hj₀
  rw [hA_norm, himage_eq, Finset.sum_biUnion fun i₁ _ i₂ _ hne ↦ hS_disj hne]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hloc_norm i]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [hfilter_eq i x hx]

/-- Per-ball inverse triangle inequality comparing `‖localizedMeas A tBar R i‖` with
`localizedWeight A tBar R i` against any unit vector `vBar`. -/
theorem abs_norm_localizedMeas_sub_localizedWeight_le (A : ActiveSet T d) {N : ℕ}
    (tBar : Fin N → Ioo (0 : ℝ) T) (R : ℝ) (i : Fin N)
    {vBar : EuclideanSpace ℝ (Fin d)} (hvBar : ‖vBar‖ = 1) :
    |‖localizedMeas A tBar R i‖ - localizedWeight A tBar R i| ≤
      ∑ j ∈ localActiveIdx A tBar R i, A.weight j * ‖(A.jump j).dir - vBar‖ := by
  classical
  let pos : Fin A.size → Ioo (0 : ℝ) T := fun j ↦ (A.jump j).pos
  let vec : Fin A.size → EuclideanSpace ℝ (Fin d) := fun j ↦ A.weight j • (A.jump j).dir
  let S_i : Finset (Ioo (0 : ℝ) T) := (localActiveIdx A tBar R i).image pos
  have hloc_norm : ‖localizedMeas A tBar R i‖ =
      ∑ x ∈ S_i, ‖∑ j ∈ localActiveIdx A tBar R i with pos j = x, vec j‖ := by
    have h_eq : localizedMeas A tBar R i =
        ∑ j ∈ localActiveIdx A tBar R i, VectorMeasure.bvDirac (pos j) (vec j) := by
      rw [localizedMeas_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ActiveJump.toMeasure_def, VectorMeasure.bvDirac_smul]
    rw [h_eq]
    exact VectorMeasure.norm_finset_sum_bvDirac_eq_sum_image (localActiveIdx A tBar R i) pos vec
  have hw_fiber : localizedWeight A tBar R i =
      ∑ x ∈ S_i, ∑ j ∈ localActiveIdx A tBar R i with pos j = x, A.weight j := by
    rw [localizedWeight_def]
    exact (Finset.sum_fiberwise_of_maps_to (s := localActiveIdx A tBar R i) (t := S_i) (g := pos)
      (fun j hj ↦ Finset.mem_image_of_mem pos hj) A.weight).symm
  have hdiff_fiber :
      ∑ j ∈ localActiveIdx A tBar R i, A.weight j * ‖(A.jump j).dir - vBar‖ =
        ∑ x ∈ S_i,
          ∑ j ∈ localActiveIdx A tBar R i with pos j = x,
            A.weight j * ‖(A.jump j).dir - vBar‖ :=
    (Finset.sum_fiberwise_of_maps_to (s := localActiveIdx A tBar R i) (t := S_i) (g := pos)
      (fun j hj ↦ Finset.mem_image_of_mem pos hj)
      (fun j ↦ A.weight j * ‖(A.jump j).dir - vBar‖)).symm
  rw [hloc_norm, hw_fiber, ← Finset.sum_sub_distrib, hdiff_fiber]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  let I_x := (localActiveIdx A tBar R i).filter (fun j ↦ pos j = x)
  have hw_x_nn : 0 ≤ ∑ j ∈ I_x, A.weight j :=
    Finset.sum_nonneg fun j _ ↦ (A.weight_pos j).le
  have hnorm_vBar : ∑ j ∈ I_x, A.weight j = ‖∑ j ∈ I_x, A.weight j • vBar‖ := by
    rw [← Finset.sum_smul, norm_smul, Real.norm_of_nonneg hw_x_nn, hvBar, mul_one]
  change |‖∑ j ∈ I_x, vec j‖ - ∑ j ∈ I_x, A.weight j| ≤
    ∑ j ∈ I_x, A.weight j * ‖(A.jump j).dir - vBar‖
  rw [hnorm_vBar]
  calc |‖∑ j ∈ I_x, vec j‖ - ‖∑ j ∈ I_x, A.weight j • vBar‖|
      ≤ ‖(∑ j ∈ I_x, vec j) - ∑ j ∈ I_x, A.weight j • vBar‖ :=
        abs_norm_sub_norm_le _ _
    _ = ‖∑ j ∈ I_x, A.weight j • ((A.jump j).dir - vBar)‖ := by
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [vec]
        rw [smul_sub]
    _ ≤ ∑ j ∈ I_x, ‖A.weight j • ((A.jump j).dir - vBar)‖ := norm_sum_le _ _
    _ = ∑ j ∈ I_x, A.weight j * ‖(A.jump j).dir - vBar‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (A.weight_pos j).le]

/-- Total-variation norm convergence estimate: for all sufficiently large `k`,
$$\bigl|\lVert u'_k \rVert_{\mathcal{M}} - \lVert \bar{u}' \rVert_{\mathcal{M}}\bigr| \le
c_1 \sqrt{\widehat{r}_j(u_k)} +
\sum_{i=1}^N \Bigl| \sum_{j \in A^i_k} \mu^k_j - \bar{\mu}_i \Bigr|.$$ -/
theorem norm_derivMeasure_sub_le_of_localActiveIdx {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {uBar : BVSpace T d} (huBar : IsBVMinimizer hT K F β uBar)
    {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T} {σ R θ₀ : ℝ}
    {K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar)
    (hIsol : IsIsolatedMaximizers hT K F β uBar tBar σ R)
    (h2 : NondegenerateSourceAssump2 hT K F β uBar tBar R θ₀ K_adj_inf)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) :
    ∃ c₁ > 0, ∃ K₀ ≥ 1, ∀ k : ℕ, K₀ ≤ k →
      |‖((A k).iterate hT (c k)).derivMeasure‖ - ‖uBar.derivMeasure‖| ≤
        c₁ * Real.sqrt (auxResidual hT K F β (A k) (c k)) +
          ∑ i : Fin N, |localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i| := by
  obtain ⟨_, _, _, hR_disj, _⟩ := (isIsolatedMaximizers_iff hT K F β uBar tBar σ R).mp hIsol
  obtain ⟨_, _, h_bar_norm, _⟩ := coroll_uniqueness_decomp hβ hF_strict.convexOn hF_diff huBar h1
  obtain ⟨K_part, hK_part_ge, hK_part⟩ := eventually_localActiveIdx_biUnion hβ hF_strict hF_diff
    h_unbdd hL huBar hIsol hseq
  obtain ⟨c₁, hc₁_pos, K_q, _, hK_q⟩ := localized_jump_dist_le_sqrt_auxResidual hβ
    hF_strict hF_diff h_unbdd hL huBar h1 hIsol h2 hseq
  refine ⟨c₁, hc₁_pos, max K_part K_q, le_trans hK_part_ge (le_max_left _ _), fun k hk ↦ ?_⟩
  obtain ⟨huniv, _⟩ := hK_part k ((le_max_left K_part K_q).trans hk)
  have h_loc_eq : ‖((A k).iterate hT (c k)).derivMeasure‖ =
      ∑ i : Fin N, ‖localizedMeas (A k) tBar R i‖ := by
    rw [ActiveSet.derivMeasure_iterate]
    exact norm_measure_eq_sum_norm_localizedMeas (A k) hR_disj huniv
  have h_term : ∀ i : Fin N,
      |‖localizedMeas (A k) tBar R i‖ - optJumpWeight uBar tBar i| ≤
        (∑ j ∈ localActiveIdx (A k) tBar R i,
          (A k).weight j * ‖((A k).jump j).dir - optJumpDir hT K F β uBar tBar i‖) +
          |localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i| := fun i ↦ by
    have htri : |‖localizedMeas (A k) tBar R i‖ - optJumpWeight uBar tBar i| ≤
        |‖localizedMeas (A k) tBar R i‖ - localizedWeight (A k) tBar R i| +
          |localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i| := abs_sub_le _ _ _
    have hbd := abs_norm_localizedMeas_sub_localizedWeight_le (A k) tBar R i
      (h1.norm_optJumpDir hβ i)
    linarith
  have h_sum_dir : ∑ i : Fin N, ∑ j ∈ localActiveIdx (A k) tBar R i,
        (A k).weight j * ‖((A k).jump j).dir - optJumpDir hT K F β uBar tBar i‖ ≤
      c₁ * Real.sqrt (auxResidual hT K F β (A k) (c k)) := by
    refine le_trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
      (hK_q k ((le_max_right K_part K_q).trans hk))
    refine mul_le_mul_of_nonneg_left ?_ ((A k).weight_pos j).le
    linarith [abs_nonneg ((((A k).jump j).pos : ℝ) - (tBar i : ℝ))]
  calc |‖((A k).iterate hT (c k)).derivMeasure‖ - ‖uBar.derivMeasure‖|
      = |∑ i : Fin N, (‖localizedMeas (A k) tBar R i‖ - optJumpWeight uBar tBar i)| := by
          rw [h_loc_eq, h_bar_norm, ← Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin N, |‖localizedMeas (A k) tBar R i‖ - optJumpWeight uBar tBar i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, ((∑ j ∈ localActiveIdx (A k) tBar R i,
          (A k).weight j * ‖((A k).jump j).dir - optJumpDir hT K F β uBar tBar i‖) +
          |localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i|) :=
        Finset.sum_le_sum fun i _ ↦ h_term i
    _ = (∑ i : Fin N, ∑ j ∈ localActiveIdx (A k) tBar R i,
          (A k).weight j * ‖((A k).jump j).dir - optJumpDir hT K F β uBar tBar i‖) +
          ∑ i : Fin N, |localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i| :=
        Finset.sum_add_distrib
    _ ≤ c₁ * Real.sqrt (auxResidual hT K F β (A k) (c k)) +
          ∑ i : Fin N, |localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i| :=
        add_le_add h_sum_dir le_rfl

end IterateNormEstimate

/-! ### 2. Constant offset and $L^1$ estimate (`lem:estofl1`) -/

section IterateL1Estimate

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

/-- Constant offset `C^k = c - ∑ j, ((T - t_j)/T) • μ_j v_j` of `A.iterate hT c`. -/
def activeConstOffset (T : ℝ) (A : ActiveSet T d) (c : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  c - ∑ j : Fin A.size,
    ((T - ((A.jump j).pos : ℝ)) / T) • (A.weight j • (A.jump j).dir)

theorem activeConstOffset_def (T : ℝ) (A : ActiveSet T d) (c : EuclideanSpace ℝ (Fin d)) :
    activeConstOffset T A c =
      c - ∑ j : Fin A.size,
        ((T - ((A.jump j).pos : ℝ)) / T) • (A.weight j • (A.jump j).dir) := by rfl

/-- Piecewise-constant decomposition of any active-set iterate:
`A.iterate hT c = constBV 0 T (activeConstOffset T A c) + ∑ j, A.weight j • jumpIndicator ...`. -/
theorem iterate_eq_constBV_add_sum_jumpIndicator (hT : 0 < T) (A : ActiveSet T d)
    (c : EuclideanSpace ℝ (Fin d)) :
    A.iterate hT c =
      VectorIntervalBV.constBV 0 T (activeConstOffset T A c) +
        ∑ j : Fin A.size, A.weight j •
          VectorIntervalBV.jumpIndicator hT ((A.jump j).pos).2 (A.jump j).dir := by
  have hderiv : (A.iterate hT c).derivMeasure =
      ∑ j : Fin A.size,
        VectorMeasure.bvDirac (A.jump j).pos (A.weight j • (A.jump j).dir) := by
    rw [ActiveSet.derivMeasure_iterate, ActiveSet.measure_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ActiveJump.toMeasure_def, VectorMeasure.bvDirac_smul]
  have h_rec := eq_constBV_add_sum_jumpIndicator_of_diracSum hT (A.iterate hT c)
    (fun j ↦ (A.jump j).pos) (fun j ↦ A.weight j • (A.jump j).dir) hderiv
  dsimp only at h_rec
  rw [ActiveSet.meanValue_iterate] at h_rec
  rw [h_rec, activeConstOffset_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact jumpIndicator_smul hT ((A.jump j).pos).2 _ _

private lemma toL1_sum {ι : Type*} (s : Finset ι) (u : ι → BVSpace T d) :
    (∑ i ∈ s, u i).toL1 = ∑ i ∈ s, (u i).toL1 := by
  simp_rw [← VectorIntervalBV.toL1CLM_apply]
  exact map_sum VectorIntervalBV.toL1CLM u s

private lemma norm_toL1_jumpIndicator_le (hT : 0 < T) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖(VectorIntervalBV.jumpIndicator hT ht₀ v).toL1‖ ≤ T * ‖v‖ := by
  have h := VectorIntervalBV.toL1_norm_jumpIndicator_sub hT ht₀ ht₀ v 0
  rw [VectorIntervalBV.jumpIndicator_zero, VectorIntervalBV.toL1_zero, sub_zero, sub_self,
    abs_zero, zero_mul, zero_add, sub_zero, sub_zero] at h
  exact h

private lemma norm_toL1_local_jump_diff_le (hT : 0 < T) (A_k : ActiveSet T d)
    {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (R : ℝ) (i : Fin N)
    {vBar_i : EuclideanSpace ℝ (Fin d)} (hvBar : ‖vBar_i‖ = 1) (μBar_i : ℝ) :
    ‖((∑ j ∈ localActiveIdx A_k tBar R i,
        A_k.weight j •
          (VectorIntervalBV.jumpIndicator hT ((A_k.jump j).pos).2 (A_k.jump j).dir -
           VectorIntervalBV.jumpIndicator hT (tBar i).2 vBar_i)) +
       (localizedWeight A_k tBar R i - μBar_i) •
         VectorIntervalBV.jumpIndicator hT (tBar i).2 vBar_i).toL1‖ ≤
      max 1 T * ∑ j ∈ localActiveIdx A_k tBar R i, A_k.weight j *
        (|((A_k.jump j).pos : ℝ) - (tBar i : ℝ)| + ‖(A_k.jump j).dir - vBar_i‖) +
      T * |localizedWeight A_k tBar R i - μBar_i| := by
  rw [VectorIntervalBV.toL1_add, toL1_sum, VectorIntervalBV.toL1_smul]
  have h1' : ‖∑ j ∈ localActiveIdx A_k tBar R i,
        (A_k.weight j •
          (VectorIntervalBV.jumpIndicator hT ((A_k.jump j).pos).2 (A_k.jump j).dir -
           VectorIntervalBV.jumpIndicator hT (tBar i).2 vBar_i)).toL1‖ ≤
      max 1 T * ∑ j ∈ localActiveIdx A_k tBar R i, A_k.weight j *
        (|((A_k.jump j).pos : ℝ) - (tBar i : ℝ)| + ‖(A_k.jump j).dir - vBar_i‖) := by
    calc ‖∑ j ∈ localActiveIdx A_k tBar R i,
            (A_k.weight j •
              (VectorIntervalBV.jumpIndicator hT ((A_k.jump j).pos).2 (A_k.jump j).dir -
               VectorIntervalBV.jumpIndicator hT (tBar i).2 vBar_i)).toL1‖
        ≤ ∑ j ∈ localActiveIdx A_k tBar R i,
            ‖(A_k.weight j •
              (VectorIntervalBV.jumpIndicator hT ((A_k.jump j).pos).2 (A_k.jump j).dir -
               VectorIntervalBV.jumpIndicator hT (tBar i).2 vBar_i)).toL1‖ := norm_sum_le _ _
      _ = ∑ j ∈ localActiveIdx A_k tBar R i,
            A_k.weight j *
              ‖(VectorIntervalBV.jumpIndicator hT ((A_k.jump j).pos).2 (A_k.jump j).dir).toL1 -
               (VectorIntervalBV.jumpIndicator hT (tBar i).2 vBar_i).toL1‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [VectorIntervalBV.toL1_smul, norm_smul,
              Real.norm_of_nonneg (A_k.weight_pos j).le, VectorIntervalBV.toL1_sub]
      _ ≤ ∑ j ∈ localActiveIdx A_k tBar R i,
            A_k.weight j * (max 1 T *
              (|((A_k.jump j).pos : ℝ) - (tBar i : ℝ)| + ‖(A_k.jump j).dir - vBar_i‖)) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (A_k.weight_pos j).le
            have h_ind := VectorIntervalBV.toL1_norm_jumpIndicator_sub hT
              ((A_k.jump j).pos).2 (tBar i).2 (A_k.jump j).dir vBar_i
            rw [(A_k.jump j).dir_norm, mul_one, sub_zero] at h_ind
            have h_max1 : |((A_k.jump j).pos : ℝ) - (tBar i : ℝ)| ≤
                max 1 T * |((A_k.jump j).pos : ℝ) - (tBar i : ℝ)| :=
              le_mul_of_one_le_left (abs_nonneg _) (le_max_left 1 T)
            have h_maxT : T * ‖(A_k.jump j).dir - vBar_i‖ ≤ max 1 T * ‖(A_k.jump j).dir - vBar_i‖ :=
              mul_le_mul_of_nonneg_right (le_max_right 1 T) (norm_nonneg _)
            linarith
      _ = max 1 T * ∑ j ∈ localActiveIdx A_k tBar R i, A_k.weight j *
            (|((A_k.jump j).pos : ℝ) - (tBar i : ℝ)| + ‖(A_k.jump j).dir - vBar_i‖) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2' : ‖(localizedWeight A_k tBar R i - μBar_i) •
        (VectorIntervalBV.jumpIndicator hT (tBar i).2 vBar_i).toL1‖ ≤
      T * |localizedWeight A_k tBar R i - μBar_i| := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm T]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (norm_toL1_jumpIndicator_le hT (tBar i).2 _).trans_eq (by rw [hvBar, mul_one])
  exact (norm_add_le _ _).trans (add_le_add h1' h2')

/-- $L^1$ iterate error estimate without local strong convexity: for all sufficiently large `k`,
$$\lVert u_k - \bar{u} \rVert_{L^1} \le c_1 \sqrt{\widehat{r}_j(u_k)} +
T \lVert C^k - \bar{C} \rVert +
T \sum_{i=1}^N \Bigl| \sum_{j \in A^i_k} \mu^k_j - \bar{\mu}_i \Bigr|.$$ -/
theorem toL1_sub_norm_le_of_localActiveIdx {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {uBar : BVSpace T d} (huBar : IsBVMinimizer hT K F β uBar)
    {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T} {σ R θ₀ : ℝ}
    {K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar)
    (hIsol : IsIsolatedMaximizers hT K F β uBar tBar σ R)
    (h2 : NondegenerateSourceAssump2 hT K F β uBar tBar R θ₀ K_adj_inf)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) :
    ∃ c₁ > 0, ∃ K₀ ≥ 1, ∀ k : ℕ, K₀ ≤ k →
      ‖((A k).iterate hT (c k)).toL1 - uBar.toL1‖ ≤
        c₁ * Real.sqrt (auxResidual hT K F β (A k) (c k)) +
          T * ‖activeConstOffset T (A k) (c k) - optConstOffset T uBar tBar‖ +
          T * ∑ i : Fin N, |localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i| := by
  obtain ⟨_, _, _, hu_eq⟩ := coroll_uniqueness_decomp hβ hF_strict.convexOn hF_diff huBar h1
  obtain ⟨K_part, hK_part_ge, hK_part⟩ := eventually_localActiveIdx_biUnion hβ hF_strict hF_diff
    h_unbdd hL huBar hIsol hseq
  obtain ⟨c_q, hc_q_pos, K_q, _, hK_q⟩ := localized_jump_dist_le_sqrt_auxResidual hβ hF_strict
    hF_diff h_unbdd hL huBar h1 hIsol h2 hseq
  let c₁ : ℝ := max 1 T * c_q + 1
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨c₁, hc₁_pos, max K_part K_q, le_trans hK_part_ge (le_max_left _ _), fun k hk ↦ ?_⟩
  obtain ⟨huniv, hdisj⟩ := hK_part k ((le_max_left K_part K_q).trans hk)
  let u_k := (A k).iterate hT (c k)
  let C_k := activeConstOffset T (A k) (c k)
  let CBar := optConstOffset T uBar tBar
  have hu_k_eq : u_k = VectorIntervalBV.constBV 0 T C_k +
      ∑ i : Fin N, ∑ j ∈ localActiveIdx (A k) tBar R i,
        (A k).weight j • VectorIntervalBV.jumpIndicator hT (((A k).jump j).pos).2
          ((A k).jump j).dir := by
    dsimp only [u_k, C_k]
    rw [iterate_eq_constBV_add_sum_jumpIndicator]
    congr 1
    exact sum_over_active_eq_sum_localActiveIdx huniv hdisj _
  have hdiff_eq : u_k - uBar = VectorIntervalBV.constBV 0 T (C_k - CBar) +
      ∑ i : Fin N,
        ((∑ j ∈ localActiveIdx (A k) tBar R i,
          (A k).weight j •
            (VectorIntervalBV.jumpIndicator hT (((A k).jump j).pos).2 ((A k).jump j).dir -
             VectorIntervalBV.jumpIndicator hT (tBar i).2 (optJumpDir hT K F β uBar tBar i))) +
         (localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i) •
           VectorIntervalBV.jumpIndicator hT (tBar i).2 (optJumpDir hT K F β uBar tBar i)) := by
    have h_each : ∀ i : Fin N,
        (∑ j ∈ localActiveIdx (A k) tBar R i,
          (A k).weight j •
            (VectorIntervalBV.jumpIndicator hT (((A k).jump j).pos).2 ((A k).jump j).dir -
             VectorIntervalBV.jumpIndicator hT (tBar i).2 (optJumpDir hT K F β uBar tBar i))) +
        (localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i) •
          VectorIntervalBV.jumpIndicator hT (tBar i).2 (optJumpDir hT K F β uBar tBar i) =
        (∑ j ∈ localActiveIdx (A k) tBar R i,
          (A k).weight j •
            VectorIntervalBV.jumpIndicator hT (((A k).jump j).pos).2 ((A k).jump j).dir) -
        optJumpWeight uBar tBar i •
          VectorIntervalBV.jumpIndicator hT (tBar i).2
            (optJumpDir hT K F β uBar tBar i) := fun i ↦ by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← localizedWeight_def,
        sub_smul]
      abel
    rw [Finset.sum_congr rfl fun i _ ↦ h_each i, Finset.sum_sub_distrib,
      VectorIntervalBV.constBV_sub]
    conv_lhs => rw [hu_k_eq, hu_eq]
    abel
  have h_const_bd : ‖(VectorIntervalBV.constBV 0 T (C_k - CBar)).toL1‖ = T * ‖C_k - CBar‖ := by
    rw [VectorIntervalBV.toL1_norm_constBV, sub_zero, max_eq_left hT.le]
  have h_loc_bd : ∀ i : Fin N, _ := fun i ↦
    norm_toL1_local_jump_diff_le hT (A k) tBar R i (h1.norm_optJumpDir hβ i)
      (optJumpWeight uBar tBar i)
  have h_sum_ind : (∑ i : Fin N,
        (max 1 T * ∑ j ∈ localActiveIdx (A k) tBar R i, (A k).weight j *
          (|(((A k).jump j).pos : ℝ) - (tBar i : ℝ)| +
            ‖((A k).jump j).dir - optJumpDir hT K F β uBar tBar i‖) +
         T * |localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i|)) ≤
      max 1 T * (c_q * Real.sqrt (auxResidual hT K F β (A k) (c k))) +
        T * ∑ i : Fin N, |localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i| := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hK_q k ((le_max_right K_part K_q).trans hk))
        (le_trans zero_le_one (le_max_left 1 T)))
      le_rfl
  have h_c1 : max 1 T * (c_q * Real.sqrt (auxResidual hT K F β (A k) (c k))) ≤
      c₁ * Real.sqrt (auxResidual hT K F β (A k) (c k)) := by
    have hle : max 1 T * c_q ≤ c₁ := by dsimp only [c₁]; linarith
    calc max 1 T * (c_q * Real.sqrt (auxResidual hT K F β (A k) (c k)))
        = (max 1 T * c_q) * Real.sqrt (auxResidual hT K F β (A k) (c k)) := by ring
      _ ≤ c₁ * Real.sqrt (auxResidual hT K F β (A k) (c k)) :=
          mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
  calc ‖u_k.toL1 - uBar.toL1‖
      = ‖(u_k - uBar).toL1‖ := by rw [VectorIntervalBV.toL1_sub]
    _ = ‖(VectorIntervalBV.constBV 0 T (C_k - CBar)).toL1 +
          ∑ i : Fin N,
            ((∑ j ∈ localActiveIdx (A k) tBar R i,
              (A k).weight j •
                (VectorIntervalBV.jumpIndicator hT (((A k).jump j).pos).2 ((A k).jump j).dir -
                 VectorIntervalBV.jumpIndicator hT (tBar i).2
                   (optJumpDir hT K F β uBar tBar i))) +
             (localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i) •
               VectorIntervalBV.jumpIndicator hT (tBar i).2
                 (optJumpDir hT K F β uBar tBar i)).toL1‖ := by
          rw [hdiff_eq, VectorIntervalBV.toL1_add, toL1_sum]
    _ ≤ ‖(VectorIntervalBV.constBV 0 T (C_k - CBar)).toL1‖ +
          ∑ i : Fin N, ‖((∑ j ∈ localActiveIdx (A k) tBar R i,
            (A k).weight j •
              (VectorIntervalBV.jumpIndicator hT (((A k).jump j).pos).2 ((A k).jump j).dir -
               VectorIntervalBV.jumpIndicator hT (tBar i).2 (optJumpDir hT K F β uBar tBar i))) +
            (localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i) •
              VectorIntervalBV.jumpIndicator hT (tBar i).2
                (optJumpDir hT K F β uBar tBar i)).toL1‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ T * ‖C_k - CBar‖ +
          ∑ i : Fin N, (max 1 T * ∑ j ∈ localActiveIdx (A k) tBar R i, (A k).weight j *
            (|(((A k).jump j).pos : ℝ) - (tBar i : ℝ)| +
              ‖((A k).jump j).dir - optJumpDir hT K F β uBar tBar i‖) +
          T * |localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i|) :=
          add_le_add h_const_bd.le (Finset.sum_le_sum fun i _ ↦ h_loc_bd i)
    _ ≤ T * ‖C_k - CBar‖ + (max 1 T * (c_q * Real.sqrt (auxResidual hT K F β (A k) (c k))) +
          T * ∑ i : Fin N, |localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i|) :=
          add_le_add le_rfl h_sum_ind
    _ ≤ c₁ * Real.sqrt (auxResidual hT K F β (A k) (c k)) + T * ‖C_k - CBar‖ +
          T * ∑ i : Fin N, |localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i| := by
          linarith [h_c1]

end IterateL1Estimate

end Papers.arxiv_2106_00633

end
