module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunping Wang, "Weighted mean topological
   dimension", arXiv:2109.11786 (v1), https://arxiv.org/abs/2109.11786, DOI:
   https://doi.org/10.1016/j.jmaa.2020.124524. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11786.WeightedMetricMeanDim

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Avoiding-Point Volume Lemma and Weighted Cube Realization Map

This module develops the Lebesgue-volume avoiding-point theorem on `[0, 1]^M` and the level-wise
weighted cube map together with its fiber-preimage cover-compatibility criterion:

1. **Avoiding-point lemma and weighted cube map**: the Lebesgue-volume avoiding-point lemma
   `exists_cube_avoiding_point_of_box_cover` on `[0, 1]^M`, the weighted cube map `weightedCubeMap`
   built from level-wise binary open-cover refinements and Lipschitz coordinate weights on
   `(X i, d i)`, its metric Lipschitz estimate on weighted Bowen balls
   (`dist_weightedCubeMap_le_of_mem_weightedBowenBall`), and the avoiding-point existence theorem
   for `weightedCubeMap` (`eventually_exists_avoiding_point_weightedCubeMap`).
2. **Fiber-preimage cover compatibility**: `isCoverCompatible_comp_weightedCubeMap`, showing that
   postcomposing `weightedCubeMap` with any continuous map into a Hausdorff target preserving `0`
   and `1` coordinates is compatible with `weightedDynCover`.

## Main declarations

- `Papers.arxiv_2109_11786.exists_cube_avoiding_point_of_box_cover`,
  `Papers.arxiv_2109_11786.weightedCubeIndexEquiv`, `Papers.arxiv_2109_11786.weightedCubeMap`,
  `Papers.arxiv_2109_11786.dist_weightedCubeMap_le_of_mem_weightedBowenBall`,
  `Papers.arxiv_2109_11786.eventually_exists_avoiding_point_weightedCubeMap`.
- `Papers.arxiv_2109_11786.isCoverCompatible_comp_weightedCubeMap`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.11786v1`, lines 312–409):

- Repaired Claim ``:
  `Papers.arxiv_2109_11786.exists_cube_avoiding_point_of_box_cover`,
  `Papers.arxiv_2109_11786.weightedCubeIndexEquiv`, `Papers.arxiv_2109_11786.weightedCubeMap`,
  `Papers.arxiv_2109_11786.eventually_exists_avoiding_point_weightedCubeMap`.
- Repaired Claim ``:
  `Papers.arxiv_2109_11786.isCoverCompatible_comp_weightedCubeMap`.

## Formalization Notes

- `main.tex` (`arXiv:2109.11786v1`, lines 313–338) defines binary
  cover refinements and Lipschitz weights $w_{i, j}$ on $X_1$ using $d_1$ and evaluates the cube
  map at $T_1^j x$, which does not satisfy the Lipschitz bound on weighted Bowen balls
  $B_N^{\mathbf{a}}(x, \delta)$ for $j \ge \lceil a_1 N \rceil$. We refine $\alpha_i$
  directly on $X_i$, define $w_{i, l}$ on $(X_i, d_i)$, and evaluate `weightedCubeMap` at
  $(T_i)^j(\tau_i x) = \tau_i((T_0)^j x)$ via `towerProj_iterate`.
- Lines 350 and 377 write $(2 C_L)^{2D}$ in place of $(2 C_L)^{D + \epsilon}$ in the volume
  bound of Claim ``; lines 381–408 omit continuity of $\pi$ and $\tau_{i-1}^{-1}$
  in $W_{m_i, n_i}$ and write $1 \le n_i < r_i$ instead of $1 \le n_i \le r_i$.
-/

@[expose] public section

namespace Papers.arxiv_2109_11786

open Dynamics Filter Set ENNReal
open scoped Topology NNReal ENNReal

section AvoidingPointAndCubeMap

/-- Probabilistic/Lebesgue-volume avoiding-point lemma on `[0, 1]^M`: if `F : X₀ → Fin M → ℝ`
maps into `[0, 1]^M` and `X₀` is covered by `K` subsets `B k` whose `F`-images lie in
`ℓ^∞`-boxes of radius `C_L * δ` around `F (c₀ k)` satisfying the exponential volume bound
`(2 : ℝ) ^ (R_sum * N) * δ ^ (-(D + ε / 2) * N) * (2 * C_L * δ) ^ ((D + ε) * N) < 1`, then
there exists an interior point `ξ ∈ (0, 1)^M` such that no image point `F x` agrees with `ξ` on
any coordinate set `S` of size at least `(D + ε) * N`. -/
theorem exists_cube_avoiding_point_of_box_cover {X₀ : Type*} {M N R_sum K : ℕ}
    {F : X₀ → Fin M → ℝ} {B : Fin K → Set X₀} {c₀ : Fin K → X₀}
    {C_L δ D ε : ℝ}
    (hB_cov : (⋃ k : Fin K, B k) = Set.univ)
    (hB_rad : ∀ k : Fin K, ∀ x ∈ B k, ∀ c : Fin M, |F x c - F (c₀ k) c| ≤ C_L * δ)
    (hC_L : 0 < C_L) (hδ : 0 < δ) (h2Cδ : 2 * C_L * δ ≤ 1)
    (hK : (K : ℝ) ≤ δ ^ (-(D + ε / 2) * (N : ℝ)))
    (hM : M ≤ R_sum * N)
    (hvol : (2 : ℝ) ^ (R_sum * N) * δ ^ (-(D + ε / 2) * (N : ℝ)) *
      (2 * C_L * δ) ^ ((D + ε) * (N : ℝ)) < 1) :
    ∃ ξ ∈ Set.pi Set.univ (fun _ : Fin M ↦ Set.Ioo (0 : ℝ) 1),
      ∀ S : Finset (Fin M), (D + ε) * (N : ℝ) ≤ (S.card : ℝ) →
        ∀ x : X₀, ∃ c ∈ S, F x c ≠ ξ c := by
  let I₀ : Set (Fin M → ℝ) := Set.pi Set.univ fun _ : Fin M ↦ Set.Ioo (0 : ℝ) 1
  let I : Set (Fin M → ℝ) := Set.pi Set.univ fun _ : Fin M ↦ Set.Icc (0 : ℝ) 1
  let 𝒮 : Finset (Finset (Fin M)) :=
    (Finset.univ : Finset (Fin M)).powerset.filter fun S ↦ (D + ε) * (N : ℝ) ≤ (S.card : ℝ)
  let badBox (k : Fin K) (S : Finset (Fin M)) : Set (Fin M → ℝ) :=
    {ξ ∈ I | ∀ c ∈ S, |ξ c - F (c₀ k) c| ≤ C_L * δ}
  have hI₀_vol : MeasureTheory.volume I₀ = 1 := by
    rw [MeasureTheory.volume_pi_pi]
    simp [Real.volume_Ioo]
  have hbox_vol : ∀ k : Fin K, ∀ S ∈ 𝒮,
      MeasureTheory.volume (badBox k S) ≤
        ENNReal.ofReal ((2 * C_L * δ) ^ ((D + ε) * (N : ℝ))) := by
    intro k S hS
    have hS_le : (D + ε) * (N : ℝ) ≤ (S.card : ℝ) := (Finset.mem_filter.mp hS).2
    let P : Set (Fin M → ℝ) := Set.pi Set.univ fun c : Fin M ↦
      if c ∈ S then Set.Icc (F (c₀ k) c - C_L * δ) (F (c₀ k) c + C_L * δ) else Set.Icc (0 : ℝ) 1
    have hsub : badBox k S ⊆ P := fun ξ hξ c _ ↦ by
      dsimp only [P]
      split_ifs with hc
      · have hle := abs_sub_le_iff.mp (hξ.2 c hc)
        exact ⟨by linarith, by linarith⟩
      · exact hξ.1 c (Set.mem_univ c)
    have hP_vol : MeasureTheory.volume P = ENNReal.ofReal ((2 * C_L * δ) ^ S.card) := by
      dsimp only [P]
      rw [MeasureTheory.volume_pi_pi]
      have hfac : ∀ c : Fin M,
          MeasureTheory.volume (if c ∈ S
            then Set.Icc (F (c₀ k) c - C_L * δ) (F (c₀ k) c + C_L * δ)
            else Set.Icc (0 : ℝ) 1) =
          if c ∈ S then ENNReal.ofReal (2 * C_L * δ) else 1 := fun c ↦ by
        split_ifs
        · rw [Real.volume_Icc]
          congr 1
          ring
        · simp [Real.volume_Icc]
      simp_rw [hfac, Finset.prod_ite_mem, Finset.univ_inter]
      rw [Finset.prod_const, (ENNReal.ofReal_pow (by positivity) S.card).symm]
    have hrpow : (2 * C_L * δ) ^ S.card ≤ (2 * C_L * δ) ^ ((D + ε) * (N : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) h2Cδ hS_le
    exact (MeasureTheory.measure_mono hsub).trans (hP_vol ▸ ENNReal.ofReal_le_ofReal hrpow)
  have h𝒮_card : (𝒮.card : ℝ) ≤ (2 : ℝ) ^ (R_sum * N) := by
    have h1 : 𝒮.card ≤ 2 ^ M := by
      calc 𝒮.card ≤ (Finset.univ : Finset (Fin M)).powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ M := by simp
    have h2 : 𝒮.card ≤ 2 ^ (R_sum * N) := h1.trans (Nat.pow_le_pow_right (by norm_num) hM)
    exact_mod_cast h2
  have hunion_vol :
      MeasureTheory.volume (⋃ k : Fin K, ⋃ S ∈ 𝒮, badBox k S) < 1 := by
    have hle1 : MeasureTheory.volume (⋃ k : Fin K, ⋃ S ∈ 𝒮, badBox k S) ≤
        ∑ k : Fin K, ∑ S ∈ 𝒮, MeasureTheory.volume (badBox k S) :=
      (MeasureTheory.measure_iUnion_fintype_le _ _).trans
        (Finset.sum_le_sum fun k _ ↦ MeasureTheory.measure_biUnion_finset_le _ _)
    have hle2 : (∑ k : Fin K, ∑ S ∈ 𝒮, MeasureTheory.volume (badBox k S)) ≤
        ENNReal.ofReal ((K : ℝ) * (𝒮.card : ℝ) * (2 * C_L * δ) ^ ((D + ε) * (N : ℝ))) := by
      refine (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun S hS ↦ hbox_vol k S hS).trans_eq
        ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_natCast 𝒮.card,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hreal_lt : (K : ℝ) * (𝒮.card : ℝ) * (2 * C_L * δ) ^ ((D + ε) * (N : ℝ)) < 1 := by
      have hKS : (K : ℝ) * (𝒮.card : ℝ) ≤
          δ ^ (-(D + ε / 2) * (N : ℝ)) * (2 : ℝ) ^ (R_sum * N) :=
        mul_le_mul hK h𝒮_card (Nat.cast_nonneg _) (Real.rpow_nonneg hδ.le _)
      have hprod := mul_le_mul_of_nonneg_right hKS
        (Real.rpow_nonneg (by positivity : 0 ≤ 2 * C_L * δ) ((D + ε) * (N : ℝ)))
      exact hprod.trans_lt (by simpa only [mul_assoc, mul_comm ((2 : ℝ) ^ (R_sum * N))] using hvol)
    calc MeasureTheory.volume (⋃ k : Fin K, ⋃ S ∈ 𝒮, badBox k S)
        ≤ ENNReal.ofReal ((K : ℝ) * (𝒮.card : ℝ) * (2 * C_L * δ) ^ ((D + ε) * (N : ℝ))) :=
          hle1.trans hle2
      _ < ENNReal.ofReal 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hreal_lt
      _ = 1 := ENNReal.ofReal_one
  have hnot_sub : ¬ I₀ ⊆ ⋃ k : Fin K, ⋃ S ∈ 𝒮, badBox k S := fun hsub ↦ by
    have hlt := (MeasureTheory.measure_mono hsub).trans_lt hunion_vol
    rw [hI₀_vol] at hlt
    exact lt_irrefl 1 hlt
  obtain ⟨ξ, hξ_I₀, hξ_nmem⟩ := Set.not_subset.mp hnot_sub
  refine ⟨ξ, hξ_I₀, fun S hS x ↦ ?_⟩
  obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hB_cov ▸ Set.mem_univ x)
  by_contra! hall
  exact hξ_nmem (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS⟩,
      fun c hc ↦ Ioo_subset_Icc_self (hξ_I₀ c hc),
      fun c hc ↦ (hall c hc) ▸ hB_rad k x hxk c⟩⟩)

variable {m : ℕ} {X : Fin (m + 1) → Type*}

/-- Canonical enumeration of the cube coordinates
`(i, j, l)` with `i : Fin (m + 1)`, `j < weightedHorizon a i N`, and `l < r i`. -/
noncomputable def weightedCubeIndexEquiv (a : Fin (m + 1) → ℝ) (r : Fin (m + 1) → ℕ)
    (N : ℕ) :
    (Σ i : Fin (m + 1), Fin (weightedHorizon a i N) × Fin (r i)) ≃
      Fin (∑ i : Fin (m + 1), weightedHorizon a i N * r i) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_prod])

/-- Definitional unfolding of `weightedCubeIndexEquiv`. -/
theorem weightedCubeIndexEquiv_def (a : Fin (m + 1) → ℝ) (r : Fin (m + 1) → ℕ) (N : ℕ) :
    weightedCubeIndexEquiv a r N =
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_prod]) := rfl

/-- Repaired weighted cube map on `X 0` into `[0, 1]^M` constructed from level-wise binary open
covers `(U i, V i)` on `X i` and their `Topology.binaryCoverWeight` functions with respect to the
level metrics `d i`, evaluated at `(T i)^[j] (towerProj π i x)`. -/
noncomputable def weightedCubeMap
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    {r : Fin (m + 1) → ℕ} (U V : ∀ i : Fin (m + 1), Fin (r i) → Set (X i))
    (N : ℕ) (x : X 0)
    (c : Fin (∑ i : Fin (m + 1), weightedHorizon a i N * r i)) : ℝ :=
  let p := (weightedCubeIndexEquiv a r N).symm c
  @Topology.binaryCoverWeight (X p.1) (d p.1).toPseudoMetricSpace
    (U p.1 p.2.2) (V p.1 p.2.2) ((T p.1)^[p.2.1.1] (towerProj π p.1 x))

/-- Definitional formula for `weightedCubeMap`. -/
theorem weightedCubeMap_def
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    {r : Fin (m + 1) → ℕ} (U V : ∀ i : Fin (m + 1), Fin (r i) → Set (X i))
    (N : ℕ) (x : X 0)
    (c : Fin (∑ i : Fin (m + 1), weightedHorizon a i N * r i)) :
    weightedCubeMap d T π a U V N x c =
      let p := (weightedCubeIndexEquiv a r N).symm c
      @Topology.binaryCoverWeight (X p.1) (d p.1).toPseudoMetricSpace
        (U p.1 p.2.2) (V p.1 p.2.2) ((T p.1)^[p.2.1.1] (towerProj π p.1 x)) := rfl

/-- Evaluation of `weightedCubeMap` at an indexed triple `(i, j, l)`. -/
@[simp, grind =]
theorem weightedCubeMap_apply
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    {r : Fin (m + 1) → ℕ} (U V : ∀ i : Fin (m + 1), Fin (r i) → Set (X i))
    (N : ℕ) (x : X 0) (i : Fin (m + 1)) (j : Fin (weightedHorizon a i N)) (l : Fin (r i)) :
    weightedCubeMap d T π a U V N x (weightedCubeIndexEquiv a r N ⟨i, j, l⟩) =
      @Topology.binaryCoverWeight (X i) (d i).toPseudoMetricSpace
        (U i l) (V i l) ((T i)^[j.1] (towerProj π i x)) := by
  rw [weightedCubeMap_def, Equiv.symm_apply_apply]

/-- Every coordinate of `weightedCubeMap` lies in `[0, 1]`. -/
theorem weightedCubeMap_mem_Icc
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    {r : Fin (m + 1) → ℕ} (U V : ∀ i : Fin (m + 1), Fin (r i) → Set (X i))
    (N : ℕ) (x : X 0)
    (c : Fin (∑ i : Fin (m + 1), weightedHorizon a i N * r i)) :
    weightedCubeMap d T π a U V N x c ∈ Set.Icc (0 : ℝ) 1 := by
  rw [weightedCubeMap_def]
  exact @Topology.binaryCoverWeight_mem_Icc (X _) (d _).toPseudoMetricSpace _ _ _

/-- Continuity of `weightedCubeMap` when each `(U i l, V i l)` is an open cover of
`X i`, the metrics `d i` induce `instTop i`, and all `T i` and `π i` are continuous. -/
theorem continuous_weightedCubeMap [instTop : ∀ i, TopologicalSpace (X i)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    {T : ∀ i : Fin (m + 1), X i → X i} (hT : ∀ i, Continuous (T i))
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} (hπ : ∀ i, Continuous (π i))
    (a : Fin (m + 1) → ℝ)
    {r : Fin (m + 1) → ℕ} (U V : ∀ i : Fin (m + 1), Fin (r i) → Set (X i))
    (hUV : ∀ i l, IsOpen (U i l) ∧ IsOpen (V i l) ∧ U i l ∪ V i l = Set.univ)
    (N : ℕ) :
    Continuous (weightedCubeMap d T π a U V N) := by
  refine continuous_pi fun c ↦ ?_
  let p := (weightedCubeIndexEquiv a r N).symm c
  have hU_open : @IsOpen (X p.1) (d p.1).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (U p.1 p.2.2) := by
    rw [← hd p.1]; exact (hUV p.1 p.2.2).1
  have hV_open : @IsOpen (X p.1) (d p.1).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (V p.1 p.2.2) := by
    rw [← hd p.1]; exact (hUV p.1 p.2.2).2.1
  have hcont_w : @Continuous (X p.1) ℝ
      (d p.1).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
      (@Topology.binaryCoverWeight (X p.1) (d p.1).toPseudoMetricSpace
        (U p.1 p.2.2) (V p.1 p.2.2)) :=
    @Topology.continuous_binaryCoverWeight (X p.1) (d p.1).toPseudoMetricSpace
      (U p.1 p.2.2) (V p.1 p.2.2) hU_open hV_open (hUV p.1 p.2.2).2.2
  rw [← hd p.1] at hcont_w
  exact hcont_w.comp (((hT p.1).iterate p.2.1.1).comp (continuous_towerProj hπ p.1))

/-- Characterization of `(weightedCubeMap ... x) (i, j, l) < 1` via membership in `U i l`. -/
theorem weightedCubeMap_lt_one_iff [instTop : ∀ i, TopologicalSpace (X i)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    {r : Fin (m + 1) → ℕ} {U V : ∀ i : Fin (m + 1), Fin (r i) → Set (X i)}
    (hUV : ∀ i l, IsOpen (U i l) ∧ IsOpen (V i l) ∧ U i l ∪ V i l = Set.univ)
    (N : ℕ) (x : X 0) (i : Fin (m + 1)) (j : Fin (weightedHorizon a i N)) (l : Fin (r i)) :
    weightedCubeMap d T π a U V N x (weightedCubeIndexEquiv a r N ⟨i, j, l⟩) < 1 ↔
      (T i)^[j.1] (towerProj π i x) ∈ U i l := by
  have hU_open : @IsOpen (X i) (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (U i l) := by
    rw [← hd i]; exact (hUV i l).1
  have hV_open : @IsOpen (X i) (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (V i l) := by
    rw [← hd i]; exact (hUV i l).2.1
  have hpre := @Topology.binaryCoverWeight_preimage_Iio_one (X i) (d i).toPseudoMetricSpace
    (U i l) (V i l) hU_open hV_open (hUV i l).2.2
  rw [weightedCubeMap_apply]
  exact Set.ext_iff.mp hpre ((T i)^[j.1] (towerProj π i x))

/-- Characterization of `0 < (weightedCubeMap ... x) (i, j, l)` via membership in `V i l`. -/
theorem weightedCubeMap_pos_iff [instTop : ∀ i, TopologicalSpace (X i)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    {r : Fin (m + 1) → ℕ} {U V : ∀ i : Fin (m + 1), Fin (r i) → Set (X i)}
    (hUV : ∀ i l, IsOpen (U i l) ∧ IsOpen (V i l) ∧ U i l ∪ V i l = Set.univ)
    (N : ℕ) (x : X 0) (i : Fin (m + 1)) (j : Fin (weightedHorizon a i N)) (l : Fin (r i)) :
    0 < weightedCubeMap d T π a U V N x (weightedCubeIndexEquiv a r N ⟨i, j, l⟩) ↔
      (T i)^[j.1] (towerProj π i x) ∈ V i l := by
  have hU_open : @IsOpen (X i) (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (U i l) := by
    rw [← hd i]; exact (hUV i l).1
  have hV_open : @IsOpen (X i) (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (V i l) := by
    rw [← hd i]; exact (hUV i l).2.1
  have hpre := @Topology.binaryCoverWeight_preimage_Ioi_zero (X i) (d i).toPseudoMetricSpace
    (U i l) (V i l) hU_open hV_open (hUV i l).2.2
  rw [weightedCubeMap_apply]
  exact Set.ext_iff.mp hpre ((T i)^[j.1] (towerProj π i x))

/-- On each weighted Bowen ball `weightedBowenBall d T π a N x δ`,
`weightedCubeMap` maps into the `ℓ^∞`-ball around `weightedCubeMap ... x` of radius
`C_L * δ` whenever `C_L` is a Lipschitz bound for all level weights
`Topology.binaryCoverWeight (U i l) (V i l)`. -/
theorem dist_weightedCubeMap_le_of_mem_weightedBowenBall
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    {r : Fin (m + 1) → ℕ} (U V : ∀ i : Fin (m + 1), Fin (r i) → Set (X i))
    {C_L : ℝ≥0}
    (hLip : ∀ i l, @LipschitzWith (X i) ℝ (d i).toPseudoMetricSpace.toPseudoEMetricSpace _ C_L
      (@Topology.binaryCoverWeight (X i) (d i).toPseudoMetricSpace (U i l) (V i l)))
    (N : ℕ) {x y : X 0} {δ : ℝ} (hy : y ∈ weightedBowenBall d T π a N x δ)
    (c : Fin (∑ i : Fin (m + 1), weightedHorizon a i N * r i)) :
    |weightedCubeMap d T π a U V N y c - weightedCubeMap d T π a U V N x c| ≤
      (C_L : ℝ) * δ := by
  rw [weightedCubeMap_def, weightedCubeMap_def]
  let p := (weightedCubeIndexEquiv a r N).symm c
  let _ : MetricSpace (X p.1) := d p.1
  have hdist : dist ((T p.1)^[p.2.1.1] (towerProj π p.1 x))
      ((T p.1)^[p.2.1.1] (towerProj π p.1 y)) < δ :=
    (mem_weightedBowenBall_iff d T π a N x y δ).mp hy p.1 p.2.1.1 p.2.1.2
  have hL := (hLip p.1 p.2.2).dist_le_mul ((T p.1)^[p.2.1.1] (towerProj π p.1 y))
    ((T p.1)^[p.2.1.1] (towerProj π p.1 x))
  rw [Real.dist_eq] at hL
  rw [dist_comm] at hdist
  exact hL.trans (mul_le_mul_of_nonneg_left hdist.le C_L.coe_nonneg)

private lemma exists_uniform_lipschitz_binaryCoverWeight
    [instTop : ∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    {r : Fin (m + 1) → ℕ} (U V : ∀ i : Fin (m + 1), Fin (r i) → Set (X i))
    (hUV : ∀ i l, IsOpen (U i l) ∧ IsOpen (V i l) ∧ U i l ∪ V i l = Set.univ) :
    ∃ C_L : ℝ≥0, 1 ≤ (C_L : ℝ) ∧
      ∀ i l, @LipschitzWith (X i) ℝ (d i).toPseudoMetricSpace.toPseudoEMetricSpace _ C_L
        (@Topology.binaryCoverWeight (X i) (d i).toPseudoMetricSpace (U i l) (V i l)) := by
  have hLip_each : ∀ i : Fin (m + 1), ∀ l : Fin (r i), ∃ C : ℝ≥0,
      @LipschitzWith (X i) ℝ (d i).toPseudoMetricSpace.toPseudoEMetricSpace _ C
        (@Topology.binaryCoverWeight (X i) (d i).toPseudoMetricSpace (U i l) (V i l)) := by
    intro i l
    have hcomp : @CompactSpace (X i)
        (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
      rw [← hd i]
      exact inferInstance
    have hUo : @IsOpen (X i) (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace (U i l) :=
      by rw [← hd i]; exact (hUV i l).1
    have hVo : @IsOpen (X i) (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace (V i l) :=
      by rw [← hd i]; exact (hUV i l).2.1
    exact @Topology.exists_lipschitzWith_binaryCoverWeight (X i) (d i).toPseudoMetricSpace hcomp
      (U i l) (V i l) hUo hVo (hUV i l).2.2
  choose C hC using hLip_each
  let C_L : ℝ≥0 := max 1 (Finset.univ.sup fun p : Σ i : Fin (m + 1), Fin (r i) ↦ C p.1 p.2)
  refine ⟨C_L, ?_, fun i l ↦ (hC i l).weaken ?_⟩
  · exact_mod_cast le_max_left (1 : ℝ≥0) _
  · exact (Finset.le_sup (f := fun p : Σ i : Fin (m + 1), Fin (r i) ↦ C p.1 p.2)
      (Finset.mem_univ ⟨i, l⟩)).trans (le_max_right _ _)

private lemma exists_spanning_finset_of_le
    [instTop : ∀ i, TopologicalSpace (X i)] [CompactSpace (X 0)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    {T : ∀ i : Fin (m + 1), X i → X i} (hT : ∀ i, Continuous (T i))
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} (hπ : ∀ i, Continuous (π i))
    (a : Fin (m + 1) → ℝ) (N : ℕ) {r : ℝ} (hr : 0 < r)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : (weightedSpanMincard d T π a N r Set.univ : ℝ≥0∞) ≤ ENNReal.ofReal B) :
    ∃ F : Finset (X 0), IsWeightedSpanning d T π a N r Set.univ F ∧ (F.card : ℝ) ≤ B := by
  have hlt : weightedSpanMincard d T π a N r Set.univ < ⊤ :=
    weightedSpanMincard_univ_lt_top d T π hd hT hπ a N hr
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne
  have hex : ∃ F : Finset (X 0), IsWeightedSpanning d T π a N r Set.univ F ∧ F.card ≤ k := by
    by_contra! hno
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤ weightedSpanMincard d T π a N r Set.univ := by
      rw [weightedSpanMincard_def]
      exact le_iInf₂ fun F hF ↦ Nat.cast_le.mpr (hno F hF)
    rw [← hk] at hge
    have hlt_k : k + 1 ≤ k := Nat.cast_le.mp hge
    omega
  obtain ⟨F, hF_span, hF_le⟩ := hex
  have hF_enn : ENNReal.ofReal (F.card : ℝ) ≤ ENNReal.ofReal B := by
    rw [ENNReal.ofReal_natCast]
    calc (F.card : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by exact_mod_cast hF_le
      _ = (weightedSpanMincard d T π a N r Set.univ : ℝ≥0∞) := by exact_mod_cast hk
      _ ≤ ENNReal.ofReal B := hB
  exact ⟨F, hF_span, (ENNReal.ofReal_le_ofReal_iff hB0).mp hF_enn⟩

private lemma exists_good_bowen_scale
    [instTop : ∀ i, TopologicalSpace (X i)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    {T : ∀ i : Fin (m + 1), X i → X i} (hT : ∀ i, Continuous (T i))
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} (hπ : ∀ i, Continuous (π i))
    {a : Fin (m + 1) → ℝ} (hfin : weightedMetricMeanDim d T π a < ⊤)
    {R_sum : ℕ} (hR : 1 ≤ R_sum) (C_L : ℝ≥0) (hCL1 : 1 ≤ (C_L : ℝ))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ r_sc δ : ℝ, δ = 2 * r_sc ∧ 0 < r_sc ∧ 0 < δ ∧ δ < 1 ∧
      2 * (C_L : ℝ) * δ ≤ 1 ∧
      (2 : ℝ) ^ R_sum * (2 * (C_L : ℝ)) ^ ((weightedMetricMeanDim d T π a).toReal + ε) *
        δ ^ (ε / 2) < 1 ∧
      weightedSpanRate d T π a r_sc <
        ENNReal.ofReal (((weightedMetricMeanDim d T π a).toReal + ε / 2) * (-Real.log δ)) := by
  let D : ℝ := (weightedMetricMeanDim d T π a).toReal
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  let B : ℝ := (2 : ℝ) ^ R_sum * (2 * (C_L : ℝ)) ^ (D + ε)
  have hB_ge2 : 2 ≤ B := by
    have h2_pow : (2 : ℝ) ≤ (2 : ℝ) ^ R_sum := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hR
    have hCL_pow : (1 : ℝ) ≤ (2 * (C_L : ℝ)) ^ (D + ε) :=
      Real.one_le_rpow (by linarith) (by linarith)
    calc (2 : ℝ) = 2 * 1 := (mul_one 2).symm
      _ ≤ (2 : ℝ) ^ R_sum * (2 * (C_L : ℝ)) ^ (D + ε) :=
          mul_le_mul h2_pow hCL_pow zero_le_one (by positivity)
  have hB_pos : 0 < B := by linarith
  let t₂ : ℝ := 1 / (4 * (C_L : ℝ))
  let t₃ : ℝ := ((B⁻¹) ^ ((ε / 2)⁻¹)) / 2
  let t₄ : ℝ := (Real.exp (-((D + ε / 4) * Real.log 2 / (ε / 4)))) / 2
  have ht₃_le : t₃ ≤ 1 / 4 := by
    have hBinv_le : B⁻¹ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ hB_pos).mpr (by linarith)
    have hexp_ge : (1 : ℝ) ≤ (ε / 2)⁻¹ := (one_le_inv₀ (half_pos hε)).mpr (by linarith)
    have hrpow_le : (B⁻¹) ^ ((ε / 2)⁻¹) ≤ B⁻¹ := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hB_pos) (by linarith) hexp_ge
    dsimp [t₃]; linarith
  let r₀ : ℝ := min t₂ (min t₃ t₄)
  have hr₀_pos : 0 < r₀ := by dsimp [r₀, t₂, t₃, t₄]; positivity
  have hliminf :
      Filter.liminf (fun t : ℝ ↦ weightedSpanRate d T π a t / ENNReal.ofReal (-Real.log t))
        (𝓝[>] 0) < ENNReal.ofReal (D + ε / 4) := by
    rw [← weightedMetricMeanDim_eq_liminf_span d T π hd hT hπ a,
      ← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨r_sc, hr_span, hr_mem⟩ :=
    ((Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hliminf).and_eventually
      (Ioo_mem_nhdsGT hr₀_pos)).exists
  have hr_pos : 0 < r_sc := hr_mem.1
  have hr_lt : r_sc < r₀ := hr_mem.2
  let δ : ℝ := 2 * r_sc
  have hδ_pos : 0 < δ := by positivity
  have hr_t₂ : r_sc < t₂ := hr_lt.trans_le (min_le_left _ _)
  have hr_t₃ : r_sc < t₃ := hr_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr_t₄ : r_sc < t₄ := hr_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hr_lt1 : r_sc < 1 := hr_t₃.trans_le (ht₃_le.trans (by norm_num))
  have hδ_lt1 : δ < 1 := by dsimp [δ]; linarith [hr_t₃.trans_le ht₃_le]
  have h2Cδ : 2 * (C_L : ℝ) * δ ≤ 1 := by
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (C_L : ℝ))).mp hr_t₂
    dsimp [δ]; linarith
  have hB_lt1 : B * δ ^ (ε / 2) < 1 := by
    have hpow := Real.rpow_lt_rpow hδ_pos.le
      (show δ < (B⁻¹) ^ ((ε / 2)⁻¹) by dsimp [δ, t₃] at *; linarith) (half_pos hε)
    rw [← Real.rpow_mul (inv_nonneg.mpr hB_pos.le), inv_mul_cancel₀ (half_pos hε).ne',
      Real.rpow_one] at hpow
    calc B * δ ^ (ε / 2) < B * B⁻¹ := mul_lt_mul_of_pos_left hpow hB_pos
      _ = 1 := mul_inv_cancel₀ hB_pos.ne'
  have hlog_ineq : (D + ε / 4) * (-Real.log r_sc) < (D + ε / 2) * (-Real.log δ) := by
    have hlog_δ : Real.log δ < -((D + ε / 4) * Real.log 2 / (ε / 4)) :=
      (Real.log_lt_iff_lt_exp hδ_pos).mpr (by dsimp [δ, t₄] at *; linarith)
    have hlog_mul : (D + ε / 4) * Real.log 2 < (ε / 4) * (-Real.log δ) := by
      rw [mul_comm (ε / 4)]
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 4)).mp (by linarith)
    have hlog_r : -Real.log r_sc = -Real.log δ + Real.log 2 := by
      have h2 : Real.log δ = Real.log 2 + Real.log r_sc := by
        dsimp [δ]; exact Real.log_mul two_ne_zero hr_pos.ne'
      linarith
    rw [hlog_r]; linarith
  have hneg_log_r : 0 < -Real.log r_sc := neg_pos.mpr (Real.log_neg hr_pos hr_lt1)
  have hneg_log_δ : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hδ_pos hδ_lt1)
  have hrate_lt : weightedSpanRate d T π a r_sc < ENNReal.ofReal ((D + ε / 2) * (-Real.log δ)) := by
    have hmul := (ENNReal.div_lt_iff
      (Or.inl (ENNReal.ofReal_pos.mpr hneg_log_r).ne') (Or.inl ENNReal.ofReal_ne_top)).mp hr_span
    calc weightedSpanRate d T π a r_sc
        < ENNReal.ofReal (D + ε / 4) * ENNReal.ofReal (-Real.log r_sc) := hmul
      _ = ENNReal.ofReal ((D + ε / 4) * (-Real.log r_sc)) :=
          (ENNReal.ofReal_mul (by linarith)).symm
      _ < ENNReal.ofReal ((D + ε / 2) * (-Real.log δ)) :=
          (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by linarith) hneg_log_δ)).mpr hlog_ineq
  exact ⟨r_sc, δ, rfl, hr_pos, hδ_pos, hδ_lt1, h2Cδ, hB_lt1, hrate_lt⟩

/-- Avoiding-point theorem for `weightedCubeMap`: when
`weightedMetricMeanDim d T π a < ⊤`, for any `ε > 0`, admissible weights `0 < a 0`,
`0 ≤ a i.succ`, and level-wise binary open covers `(U i, V i)` on `X i` with `0 < r i`, for all
sufficiently large `N` there exists `ξ ∈ (0, 1)^M` avoiding all image slices
`(weightedCubeMap ... x)_S` with `S.card ≥ ((weightedMetricMeanDim d T π a).toReal + ε) * N`. -/
theorem eventually_exists_avoiding_point_weightedCubeMap
    [instTop : ∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    {T : ∀ i : Fin (m + 1), X i → X i} (hT : ∀ i, Continuous (T i))
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} (hπ : ∀ i, Continuous (π i))
    {a : Fin (m + 1) → ℝ} (ha₀ : 0 < a 0) (ha : ∀ i : Fin m, 0 ≤ a i.succ)
    (hfin : weightedMetricMeanDim d T π a < ⊤)
    {r : Fin (m + 1) → ℕ} (hr : ∀ i, 0 < r i)
    (U V : ∀ i : Fin (m + 1), Fin (r i) → Set (X i))
    (hUV : ∀ i l, IsOpen (U i l) ∧ IsOpen (V i l) ∧ U i l ∪ V i l = Set.univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ ξ ∈ Set.pi Set.univ
          (fun _ : Fin (∑ i : Fin (m + 1), weightedHorizon a i N * r i) ↦ Set.Ioo (0 : ℝ) 1),
        ∀ S : Finset (Fin (∑ i : Fin (m + 1), weightedHorizon a i N * r i)),
          ((weightedMetricMeanDim d T π a).toReal + ε) * (N : ℝ) ≤ (S.card : ℝ) →
            ∀ x : X 0, ∃ c ∈ S, weightedCubeMap d T π a U V N x c ≠ ξ c := by
  obtain ⟨C_L, hCL1, hLip⟩ := exists_uniform_lipschitz_binaryCoverWeight d hd U V hUV
  have hCL_pos : (0 : ℝ) < (C_L : ℝ) := lt_of_lt_of_le zero_lt_one hCL1
  let D : ℝ := (weightedMetricMeanDim d T π a).toReal
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  let R_sum : ℕ := ∑ i : Fin (m + 1), weightedHorizon a i 1 * r i
  have hR : 1 ≤ R_sum := by
    have hterm : 1 ≤ weightedHorizon a 0 1 * r 0 :=
      Nat.mul_pos (weightedHorizon_pos Nat.zero_lt_one ha₀ ha 0) (hr 0)
    exact hterm.trans (Finset.single_le_sum
      (f := fun i : Fin (m + 1) ↦ weightedHorizon a i 1 * r i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (m + 1))))
  let B : ℝ := (2 : ℝ) ^ R_sum * (2 * (C_L : ℝ)) ^ (D + ε')
  obtain ⟨r_sc, δ, hδ_eq, hr_pos, hδ_pos, _, h2Cδ, hB_lt1, hrate_lt⟩ :=
    exists_good_bowen_scale d hd hT hπ hfin hR C_L hCL1 hε' (min_le_right ε 1)
  let b : ℝ := (D + ε' / 2) * (-Real.log δ)
  have hexp_lt :
      ExpGrowth.expGrowthSup (fun n ↦ (weightedSpanMincard d T π a n r_sc Set.univ : ℝ≥0∞)) <
        (b : EReal) := by
    by_contra! hle
    have hto := EReal.toENNReal_le_toENNReal hle
    have hbeq : (b : EReal).toENNReal = ENNReal.ofReal b := by simp
    rw [hbeq, ← weightedSpanRate_def] at hto
    exact hrate_lt.not_ge hto
  refine ((ExpGrowth.eventually_le_exp hexp_lt).and (eventually_ge_atTop 1)).mono fun N
      ⟨hN_exp, hN1⟩ ↦ ?_
  have hB_exp : (weightedSpanMincard d T π a N r_sc Set.univ : ℝ≥0∞) ≤
      ENNReal.ofReal (δ ^ (-(D + ε' / 2) * (N : ℝ))) := by
    refine hN_exp.trans_eq ?_
    have hexp_coe : ((b : EReal) * (N : EReal)) = ((b * (N : ℝ) : ℝ) : EReal) := by
      push_cast; rfl
    rw [hexp_coe, EReal.exp_coe, Real.rpow_def_of_pos hδ_pos]
    congr 2; dsimp [b]; ring
  obtain ⟨F, hF_span, hF_card⟩ := exists_spanning_finset_of_le d hd hT hπ a N hr_pos
    (Real.rpow_nonneg hδ_pos.le _) hB_exp
  let eF := F.equivFin
  let c₀ : Fin F.card → X 0 := fun k ↦ (eF.symm k).1
  have hB_cov : (⋃ k : Fin F.card, weightedBowenBall d T π a N (c₀ k) δ) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨y, hyF, hxy⟩ := hF_span x (Set.mem_univ x)
      refine Set.mem_iUnion.mpr ⟨eF ⟨y, hyF⟩, ?_⟩
      dsimp only [c₀]
      rw [Equiv.symm_apply_apply,
        mem_weightedBowenBall_iff_weightedBowenDist_lt d T π a N y x hδ_pos,
        weightedBowenDist_comm]
      exact hxy.trans_lt (by rw [hδ_eq]; linarith)
  have hM_le : ∑ i : Fin (m + 1), weightedHorizon a i N * r i ≤ R_sum * N := by
    calc ∑ i : Fin (m + 1), weightedHorizon a i N * r i
        ≤ ∑ i : Fin (m + 1), (N * weightedHorizon a i 1) * r i :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (r i) (weightedHorizon_le_mul a i N)
      _ = ∑ i : Fin (m + 1), (weightedHorizon a i 1 * r i) * N :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = R_sum * N := by rw [← Finset.sum_mul]
  have hvol_lt : (2 : ℝ) ^ (R_sum * N) * δ ^ (-(D + ε' / 2) * (N : ℝ)) *
      (2 * (C_L : ℝ) * δ) ^ ((D + ε') * (N : ℝ)) < 1 := by
    have h2CL_pos : 0 < 2 * (C_L : ℝ) := by positivity
    have hδ_comb : δ ^ (-(D + ε' / 2) * (N : ℝ)) * δ ^ ((D + ε') * (N : ℝ)) =
        (δ ^ (ε' / 2)) ^ N := by
      rw [← Real.rpow_add hδ_pos, ← Real.rpow_natCast (δ ^ (ε' / 2)) N,
        ← Real.rpow_mul hδ_pos.le]
      congr 1; ring
    have hCL_pow : (2 * (C_L : ℝ)) ^ ((D + ε') * (N : ℝ)) = ((2 * (C_L : ℝ)) ^ (D + ε')) ^ N := by
      rw [← Real.rpow_natCast ((2 * (C_L : ℝ)) ^ (D + ε')) N, ← Real.rpow_mul h2CL_pos.le]
    have hvol_eq : (2 : ℝ) ^ (R_sum * N) * δ ^ (-(D + ε' / 2) * (N : ℝ)) *
        (2 * (C_L : ℝ) * δ) ^ ((D + ε') * (N : ℝ)) = (B * δ ^ (ε' / 2)) ^ N := by
      rw [Real.mul_rpow h2CL_pos.le hδ_pos.le]
      calc (2 : ℝ) ^ (R_sum * N) * δ ^ (-(D + ε' / 2) * (N : ℝ)) *
            ((2 * (C_L : ℝ)) ^ ((D + ε') * (N : ℝ)) * δ ^ ((D + ε') * (N : ℝ)))
          = (((2 : ℝ) ^ R_sum) ^ N * (2 * (C_L : ℝ)) ^ ((D + ε') * (N : ℝ))) *
              (δ ^ (-(D + ε' / 2) * (N : ℝ)) * δ ^ ((D + ε') * (N : ℝ))) := by
              rw [pow_mul]; ring
        _ = (((2 : ℝ) ^ R_sum) ^ N * ((2 * (C_L : ℝ)) ^ (D + ε')) ^ N) * (δ ^ (ε' / 2)) ^ N := by
              rw [hCL_pow, hδ_comb]
        _ = (B * δ ^ (ε' / 2)) ^ N := by dsimp [B]; rw [← mul_pow, ← mul_pow]
    rw [hvol_eq]
    exact pow_lt_one₀ (by positivity) hB_lt1 (by omega)
  obtain ⟨ξ, hξ_Ioo, hξ_avoid⟩ := exists_cube_avoiding_point_of_box_cover hB_cov
    (fun k x hx c ↦ dist_weightedCubeMap_le_of_mem_weightedBowenBall d T π a U V hLip N hx c)
    hCL_pos hδ_pos h2Cδ hF_card hM_le hvol_lt
  refine ⟨ξ, hξ_Ioo, fun S hS x ↦ hξ_avoid S ?_ x⟩
  exact (mul_le_mul_of_nonneg_right (add_le_add_right (min_le_left ε 1) D)
    (Nat.cast_nonneg N)).trans hS

end AvoidingPointAndCubeMap

section Claim154

variable {m : ℕ} {X : Fin (m + 1) → Type*}

/-- Cover-compatibility criterion for postcompositions of `weightedCubeMap`: if
`ρ : dom → K_tgt` is a continuous map into a Hausdorff target `K_tgt` whose coordinate
representation `coord` preserves `0` and `1` coordinates on `dom ⊇ Set.range (weightedCubeMap ...)`
and each binary open cover `(U i, V i)` slices into `α i`, then
`x ↦ ρ ⟨weightedCubeMap ... x, hdom x⟩` is `weightedDynCover T π a α N`-compatible. -/
theorem isCoverCompatible_comp_weightedCubeMap
    [instTop : ∀ i, TopologicalSpace (X i)] [CompactSpace (X 0)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    {T : ∀ i : Fin (m + 1), X i → X i} (hT : ∀ i, Continuous (T i))
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} (hπ : ∀ i, Continuous (π i))
    (hcomm : ∀ i, Function.Semiconj (π i) (T i.castSucc) (T i.succ))
    (a : Fin (m + 1) → ℝ)
    {α : ∀ i : Fin (m + 1), Finset (Set (X i))}
    (hα_open : ∀ i, ∀ A ∈ α i, IsOpen A)
    {r : Fin (m + 1) → ℕ} (U V : ∀ i : Fin (m + 1), Fin (r i) → Set (X i))
    (hUV : ∀ i l, IsOpen (U i l) ∧ IsOpen (V i l) ∧ U i l ∪ V i l = Set.univ)
    (hslice : ∀ i, ∀ σ : Fin (r i) → Bool,
      ∃ A ∈ α i, (⋂ l, if σ l then U i l else V i l) ⊆ A)
    (N : ℕ)
    {K_tgt : Type*} [TopologicalSpace K_tgt] [T2Space K_tgt]
    {dom : Set (Fin (∑ i : Fin (m + 1), weightedHorizon a i N * r i) → ℝ)}
    (hdom : ∀ x : X 0, weightedCubeMap d T π a U V N x ∈ dom)
    {ρ : dom → K_tgt} (hρ : Continuous ρ)
    (coord : K_tgt → Fin (∑ i : Fin (m + 1), weightedHorizon a i N * r i) → ℝ)
    (hpres : ∀ (y : dom) c,
      (y.1 c = 0 → coord (ρ y) c = 0) ∧ (y.1 c = 1 → coord (ρ y) c = 1)) :
    Topology.IsCoverCompatible
      (fun x : X 0 ↦ ρ ⟨weightedCubeMap d T π a U V N x, hdom x⟩)
      (weightedDynCover T π a α N) := by
  let F : X 0 → K_tgt := fun x ↦ ρ ⟨weightedCubeMap d T π a U V N x, hdom x⟩
  have hF_cont : Continuous F :=
    hρ.comp ((continuous_weightedCubeMap d hd hT hπ a U V hUV N).subtype_mk hdom)
  refine Topology.IsCoverCompatible.of_fiber_preimage hF_cont
    (fun _ hW ↦ isOpen_mem_weightedDynCover (hT 0) hπ a hα_open hW) fun z _ ↦ ?_
  let σ : ∀ i : Fin (m + 1), Fin (weightedHorizon a i N) → Fin (r i) → Bool :=
    fun i j l ↦ decide (coord z (weightedCubeIndexEquiv a r N ⟨i, j, l⟩) = 0)
  have hchoice : ∀ i j, ∃ A ∈ α i, (⋂ l, if σ i j l then U i l else V i l) ⊆ A :=
    fun i j ↦ hslice i (σ i j)
  choose A hA_mem hA_sub using hchoice
  let W : Set (X 0) :=
    ⋂ (i : Fin (m + 1)) (j : Fin (weightedHorizon a i N)),
      ((T 0)^[j.1]) ⁻¹' (towerProj π i ⁻¹' A i j)
  refine ⟨W, mem_weightedDynCover_iff.mpr ⟨A, hA_mem, rfl⟩, fun x hx ↦ ?_⟩
  have hFx : F x = z := hx
  refine Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun j ↦ ?_
  simp only [Set.mem_preimage]
  rw [← towerProj_iterate hcomm i j.1 x]
  refine hA_sub i j (Set.mem_iInter.mpr fun l ↦ ?_)
  let c := weightedCubeIndexEquiv a r N ⟨i, j, l⟩
  have hmem_Icc := weightedCubeMap_mem_Icc d T π a U V N x c
  have hpres_c := hpres ⟨weightedCubeMap d T π a U V N x, hdom x⟩ c
  have hcoord : coord (ρ ⟨weightedCubeMap d T π a U V N x, hdom x⟩) c = coord z c :=
    congrArg (fun q ↦ coord q c) hFx
  by_cases hcz : coord z c = 0
  · have hσ : σ i j l = true := by simp [σ, c, hcz]
    simp only [hσ, ↓reduceIte]
    rw [← weightedCubeMap_lt_one_iff d hd T π a hUV N x i j l]
    have hne1 : weightedCubeMap d T π a U V N x c ≠ 1 := fun h1 ↦ by
      have h1' := hpres_c.2 h1
      rw [hcoord, hcz] at h1'
      exact zero_ne_one h1'
    exact lt_of_le_of_ne hmem_Icc.2 hne1
  · have hσ : σ i j l = false := by simp [σ, c, hcz]
    simp only [hσ, Bool.false_eq_true, ↓reduceIte]
    rw [← weightedCubeMap_pos_iff d hd T π a hUV N x i j l]
    have hne0 : weightedCubeMap d T π a U V N x c ≠ 0 := fun h0 ↦ by
      have h0' := hpres_c.1 h0
      rw [hcoord] at h0'
      exact hcz h0'
    exact lt_of_le_of_ne hmem_Icc.1 hne0.symm

end Claim154

end Papers.arxiv_2109_11786
