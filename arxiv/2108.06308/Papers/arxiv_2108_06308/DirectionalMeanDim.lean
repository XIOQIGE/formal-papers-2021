module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Donoso, Lei Jin, Alejandro Maass,
   Yixiao Qiao, "Directional mean dimension and continuum-wise expansive ℤ^{𝕜}-actions",
   arXiv:2108.06308v2, https://arxiv.org/abs/2108.06308, DOI: https://doi.org/10.1090/proc/16027.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06308.BoxTiling

/-!
# Fundamental Properties of Directional Mean Dimension

Section 3 structural properties of directional mean dimension for continuous $\mathbb{Z}^k$-actions
on compact metric spaces:

1. **Subspace-cube volume bounds and lattice-tube infinitude**: uniform constants
   $C_1 N^h \le \mathrm{vol}_h(V \cap [-N, N]^k) \le C_2 N^h$ independent of $V$ and infinitude of
   $B_r(V)$ whenever $r > \sqrt{k}/2$ and $V \neq \{0\}$.
2. **Radius independence (Proposition 3.1 (1))**: independence of `directionalMeanDimWith` on
   $r > \sqrt{k}/2$ for all subspaces $V \subseteq \mathbb{R}^k$ via finite-shift tube covering and
   uniform continuity.
3. **Open-cover characterization and metric invariance (Proposition 3.1 (2))**: equality
   `directionalMeanDimWith k X V r hr = directionalMeanDimCover k X V r` for all $r > 0$, and
   independence of `directionalMeanDim` on the choice of compatible metric on `X`.
4. **Coordinate-hyperplane reduction (Proposition 3.1 (3))**: equality of directional mean dimension
   along $\langle e_i \rangle^\perp$ with the $(k - 1)$-dimensional mean dimension of the
   restricted action `restrictCoordHyperplane i`.
5. **Infinite directional mean dimension criterion**: if some coordinate hyperplane
   $\langle e_i \rangle^\perp$ has finite directional mean dimension, then the ambient
   $\mathbb{Z}^k$-action has `meanDim k X = 0`.

## Main declarations

- `Papers.arxiv_2108_06308.exists_subspaceCubeVol_bounds_paper`,
  `Papers.arxiv_2108_06308.infinite_latticeTube_paper`.
- `Papers.arxiv_2108_06308.directionalMeanDimWith_eq_of_sqrt_div_two_lt`,
  `Papers.arxiv_2108_06308.directionalMeanDim_eq_directionalMeanDimWith`.
- `Papers.arxiv_2108_06308.directionalMeanDimWith_eq_directionalMeanDimCover`,
  `Papers.arxiv_2108_06308.directionalMeanDim_eq_directionalMeanDimCover`,
  `Papers.arxiv_2108_06308.directionalMeanDim_eq_of_topologicalSpace_eq`.
- `Papers.arxiv_2108_06308.mem_latticeTube_orth_single_iff`,
  `Papers.arxiv_2108_06308.coordHyperplaneIncl_intCube_subset_tubeCube_orth_single`,
  `Papers.arxiv_2108_06308.tubeCube_orth_single_subset_intBox`,
  `Papers.arxiv_2108_06308.directionalMeanDim_orth_single_eq_meanDim`.
- `Papers.arxiv_2108_06308.meanDim_eq_zero_of_exists_directionalMeanDim_orth_lt_top`,
  `Papers.arxiv_2108_06308.meanDim_eq_zero_of_iInf_directionalMeanDim_orth_lt_top`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.06308v2`, Section 3,
lines 168–224):

- Subspace-cube volume bounds and lattice-tube infinitude (lines 174–183):
  `exists_subspaceCubeVol_bounds_paper`, `infinite_latticeTube_paper`.
- Proposition 3.1 (1) (lines 189, 199):
  `directionalMeanDimWith_eq_of_sqrt_div_two_lt`, `directionalMeanDim_eq_directionalMeanDimWith`.
- Proposition 3.1 (2) & Equation `(3.2)` (lines 191–192, 201–205):
  `directionalMeanDimWith_eq_directionalMeanDimCover`,
  `directionalMeanDim_eq_directionalMeanDimCover`,
  `directionalMeanDim_eq_of_topologicalSpace_eq`.
- Proposition 3.1 (3) (lines 194, 206): `directionalMeanDim_orth_single_eq_meanDim`.
- Proposition 3.2 (lines 210–224):
  `meanDim_eq_zero_of_exists_directionalMeanDim_orth_lt_top`,
  `meanDim_eq_zero_of_iInf_directionalMeanDim_orth_lt_top`.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2108_06308

section SubspacePrelims

/-- Uniform subspace-cube volume bounds: for $k \ge 1$, there exist positive constants
$0 < C_1 \le C_2$ depending only on $k$ such that
$C_1 N^h \le \mathrm{vol}_h(V \cap [-N, N]^k) \le C_2 N^h$ for every subspace
$V \subseteq \mathbb{R}^k$ of dimension $h$ and every $N \ge 0$. -/
theorem exists_subspaceCubeVol_bounds_paper {k : ℕ} (hk : 1 ≤ k) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧
      ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) {N : ℝ}, 0 ≤ N →
        C₁ * N ^ Module.finrank ℝ V ≤ EuclideanSpace.subspaceCubeVol V N ∧
          EuclideanSpace.subspaceCubeVol V N ≤ C₂ * N ^ Module.finrank ℝ V :=
  EuclideanSpace.exists_subspaceCubeVol_bounds hk

/-- For every radius $r > \sqrt{k}/2$ and every nonzero subspace $V \subseteq \mathbb{R}^k$, the
lattice tube $B_r(V) \subseteq \mathbb{Z}^k$ is infinite. -/
theorem infinite_latticeTube_paper {k : ℕ} {r : ℝ} (hr : Real.sqrt k / 2 < r)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin k))} (hV : V ≠ ⊥) :
    (Dynamics.latticeTube k r V).Infinite :=
  Dynamics.infinite_latticeTube hr hV

end SubspacePrelims

section RadiusIndependence

variable {k : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X]
  [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]

private lemma directionalMeanDimWith_eq_of_le_of_sqrt_div_two_lt
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) {r₁ r₂ : ℝ}
    (hr₁ : Real.sqrt k / 2 < r₁) (hr₁₂ : r₁ ≤ r₂)
    (hr₁_pos : 0 < r₁) (hr₂_pos : 0 < r₂) :
    directionalMeanDimWith k X V r₁ hr₁_pos = directionalMeanDimWith k X V r₂ hr₂_pos := by
  refine le_antisymm ?_ ?_
  · rw [directionalMeanDimWith_def, directionalMeanDimWith_def]
    refine iSup₂_le fun ε hε ↦ le_iSup₂_of_le ε hε ?_
    refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun N ↦ ?_)
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (dynWidim_mono_finset
      (tubeCube_nonempty hr₁_pos) (tubeCube_nonempty hr₂_pos)
      (tubeCube_mono_radius hr₁₂ V N) hε)) _
  · obtain ⟨F, hF⟩ := Dynamics.exists_finset_latticeTube_inter_intCube_subset hr₁ hr₁₂ V
    let F' : Finset (Fin k → ℤ) := insert 0 F
    have hF'_ne : F'.Nonempty := ⟨0, Finset.mem_insert_self 0 F⟩
    rw [directionalMeanDimWith_def, directionalMeanDimWith_def]
    refine iSup₂_le fun ε hε ↦ ?_
    have hunif : ∀ m : F', ∃ δ > 0, ∀ a b : X, dist a b < δ → dist (m.1 +ᵥ a) (m.1 +ᵥ b) < ε :=
      fun m ↦ Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous (continuous_const_vadd m.1)) ε hε
    choose δ_m hδm_pos hδm_dist using hunif
    let δ : ℝ := F'.attach.inf' (Finset.attach_nonempty_iff.mpr hF'_ne) δ_m
    have hδ_pos : 0 < δ :=
      (Finset.lt_inf'_iff (Finset.attach_nonempty_iff.mpr hF'_ne)).mpr fun m _ ↦ hδm_pos m
    refine le_iSup₂_of_le δ hδ_pos ?_
    refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun N ↦ ?_)
    refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
    refine dynWidim_le_of_dynDist_lt (tubeCube_nonempty hr₁_pos) (tubeCube_nonempty hr₂_pos)
      hδ_pos fun x y hxy ↦ ?_
    rw [dynDist_lt_iff (tubeCube_nonempty hr₂_pos)]
    intro n hn
    have hn_mem : n ∈ Dynamics.latticeTube k r₂ V ∩ (Dynamics.intCube k N : Set (Fin k → ℤ)) := by
      rw [mem_tubeCube_iff] at hn
      exact ⟨hn.2, Finset.mem_coe.mpr hn.1⟩
    obtain ⟨m, hmF, v, hv_mem, rfl⟩ := Set.mem_iUnion₂.mp (hF N hn_mem)
    have hv_tube : v ∈ tubeCube k r₁ V N := by
      rw [mem_tubeCube_iff]
      exact ⟨Finset.mem_coe.mp hv_mem.2, hv_mem.1⟩
    have hv_lt : dist (v +ᵥ x) (v +ᵥ y) < δ :=
      (dynDist_lt_iff (tubeCube_nonempty hr₁_pos)).mp hxy v hv_tube
    have hδ_le : δ ≤ δ_m ⟨m, Finset.mem_insert_of_mem hmF⟩ :=
      Finset.inf'_le δ_m (Finset.mem_attach _ _)
    have hm_lt :=
      hδm_dist ⟨m, Finset.mem_insert_of_mem hmF⟩ (v +ᵥ x) (v +ᵥ y) (hv_lt.trans_le hδ_le)
    simpa [add_comm v m, add_vadd] using hm_lt

/-- **Radius independence (`prop:ssss` (1))**: for any linear subspace $V \subseteq \mathbb{R}^k$
and any radii $r_1, r_2 > \sqrt{k}/2$, `directionalMeanDimWith k X V r₁ hr₁` equals
`directionalMeanDimWith k X V r₂ hr₂`. -/
theorem directionalMeanDimWith_eq_of_sqrt_div_two_lt
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) {r₁ r₂ : ℝ}
    (hr₁ : Real.sqrt k / 2 < r₁) (hr₂ : Real.sqrt k / 2 < r₂)
    (hr₁_pos : 0 < r₁) (hr₂_pos : 0 < r₂) :
    directionalMeanDimWith k X V r₁ hr₁_pos = directionalMeanDimWith k X V r₂ hr₂_pos := by
  have hmax_pos : 0 < max r₁ r₂ := lt_of_lt_of_le hr₁_pos (le_max_left r₁ r₂)
  exact (directionalMeanDimWith_eq_of_le_of_sqrt_div_two_lt V hr₁ (le_max_left r₁ r₂)
    hr₁_pos hmax_pos).trans
    (directionalMeanDimWith_eq_of_le_of_sqrt_div_two_lt V hr₂ (le_max_right r₁ r₂)
      hr₂_pos hmax_pos).symm

/-- For every radius $r > \sqrt{k}/2$, the canonical `directionalMeanDim k X V` coincides with
`directionalMeanDimWith k X V r hr`. -/
theorem directionalMeanDim_eq_directionalMeanDimWith
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) {r : ℝ} (hr : Real.sqrt k / 2 < r)
    (hr_pos : 0 < r) :
    directionalMeanDim k X V = directionalMeanDimWith k X V r hr_pos := by
  rw [directionalMeanDim_def]
  exact directionalMeanDimWith_eq_of_sqrt_div_two_lt V
    (lt_add_of_pos_right _ zero_lt_one) hr (by positivity) hr_pos

end RadiusIndependence

section OpenCoverAndMetricInvariance

/-- **Open-cover formula for `directionalMeanDimWith` (`prop:ssss` (2))**: for every `r > 0`,
`directionalMeanDimWith k X V r hr` equals `directionalMeanDimCover k X V r`. -/
theorem directionalMeanDimWith_eq_directionalMeanDimCover {k : ℕ} {X : Type*} [MetricSpace X]
    [CompactSpace X] [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (r : ℝ) (hr : 0 < r) :
    directionalMeanDimWith k X V r hr = directionalMeanDimCover k X V r := by
  rw [directionalMeanDimWith_def, directionalMeanDimCover_def]
  exact iSup_liminf_dynWidim_div_eq_iSup_liminf_coverDeg_div (X := X) (tubeCube k r V)
    (fun _ ↦ tubeCube_nonempty hr) (fun _ _ hn ↦ neg_mem_tubeCube hn)
    (fun N ↦ ENNReal.ofReal (EuclideanSpace.subspaceCubeVol V (N : ℝ)))

/-- **Open-cover formula for `directionalMeanDim` (`prop:ssss` (2))**: for any radius
$r > \sqrt{k}/2$, `directionalMeanDim k X V = directionalMeanDimCover k X V r`. -/
theorem directionalMeanDim_eq_directionalMeanDimCover {k : ℕ} {X : Type*} [MetricSpace X]
    [CompactSpace X] [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) {r : ℝ} (hr : Real.sqrt k / 2 < r) :
    directionalMeanDim k X V = directionalMeanDimCover k X V r := by
  have hr_pos : 0 < r := lt_of_le_of_lt (div_nonneg (Real.sqrt_nonneg k) zero_le_two) hr
  rw [directionalMeanDim_eq_directionalMeanDimWith V hr hr_pos,
    directionalMeanDimWith_eq_directionalMeanDimCover]

/-- **Metric independence (`prop:ssss` (2))**: `directionalMeanDim` depends only on the underlying
topology of `X`, not on the choice of compatible metric. -/
theorem directionalMeanDim_eq_of_topologicalSpace_eq {k : ℕ} {X : Type*}
    (m₁ m₂ : MetricSpace X)
    (hTop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    [AddAction (Fin k → ℤ) X]
    (hC₁ : @CompactSpace X m₁.toUniformSpace.toTopologicalSpace)
    (hC₂ : @CompactSpace X m₂.toUniformSpace.toTopologicalSpace)
    (hV₁ : @ContinuousConstVAdd (Fin k → ℤ) X m₁.toUniformSpace.toTopologicalSpace _)
    (hV₂ : @ContinuousConstVAdd (Fin k → ℤ) X m₂.toUniformSpace.toTopologicalSpace _)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
    @directionalMeanDim k X m₁ _ hV₁ V = @directionalMeanDim k X m₂ _ hV₂ V := by
  have hr : Real.sqrt k / 2 < Real.sqrt k / 2 + 1 := lt_add_of_pos_right _ zero_lt_one
  rw [@directionalMeanDim_eq_directionalMeanDimCover k X m₁ hC₁ _ hV₁ V _ hr,
    @directionalMeanDim_eq_directionalMeanDimCover k X m₂ hC₂ _ hV₂ V _ hr, hTop]

end OpenCoverAndMetricInvariance

section CoordinateHyperplanes

/-- Membership in the lattice tube around a coordinate hyperplane $\langle e_i \rangle^\perp$
is equivalent to `|(u i : ℝ)| < r`. -/
theorem mem_latticeTube_orth_single_iff {k : ℕ} {r : ℝ} (i : Fin k) {u : Fin k → ℤ} :
    u ∈ Dynamics.latticeTube k r
        (Submodule.span ℝ ({EuclideanSpace.single i (1 : ℝ)} :
          Set (EuclideanSpace ℝ (Fin k))))ᗮ ↔
      |(u i : ℝ)| < r := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
    (Submodule.span ℝ ({EuclideanSpace.single i (1 : ℝ)} :
      Set (EuclideanSpace ℝ (Fin k))))ᗮ
  have hmemV : ∀ w : EuclideanSpace ℝ (Fin k), w ∈ V ↔ w i = 0 := fun w ↦ by
    simp [V, Submodule.mem_orthogonal_singleton_iff_inner_left, EuclideanSpace.inner_single_right]
  rw [Dynamics.mem_latticeTube_iff]
  constructor
  · rintro ⟨w, hwV, hdist⟩
    have hwi : w i = 0 := (hmemV w).mp hwV
    have hcoord : |(u i : ℝ)| ≤ dist (Dynamics.intVecToEuclidean u) w := by
      have h1 : |Dynamics.intVecToEuclidean u i - w i| ≤ dist (Dynamics.intVecToEuclidean u) w := by
        rw [← Real.dist_eq]
        exact PiLp.dist_apply_le (Dynamics.intVecToEuclidean u) w i
      simpa [hwi] using h1
    exact hcoord.trans_lt hdist
  · intro hui
    let u₀ : Fin k → ℤ := coordHyperplaneIncl i (coordHyperplaneProj i u)
    refine ⟨Dynamics.intVecToEuclidean u₀, (hmemV _).mpr (by simp [u₀]), ?_⟩
    have hsq : dist (Dynamics.intVecToEuclidean u) (Dynamics.intVecToEuclidean u₀) ^ 2 =
        |(u i : ℝ)| ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fintype.sum_eq_single i]
      · simp [u₀, sq_abs]
      · intro j hj
        have hdiff : u j = u₀ j := by
          have hj' := congrArg (fun f : Fin k → ℤ ↦ f j) (coordHyperplaneIncl_proj_add_single i u)
          simpa [u₀, Pi.single_apply, hj] using hj'.symm
        simp [hdiff]
    nlinarith [abs_nonneg (u i : ℝ),
      dist_nonneg (x := Dynamics.intVecToEuclidean u) (y := Dynamics.intVecToEuclidean u₀)]

/-- For `0 < r`, the coordinate hyperplane cube `(intCube (k - 1) N).image (coordHyperplaneIncl i)`
is contained in `tubeCube k r ⟨e_i⟩^⊥ N`. -/
theorem coordHyperplaneIncl_intCube_subset_tubeCube_orth_single {k : ℕ} {r : ℝ} (hr : 0 < r)
    (i : Fin k) (N : ℕ) :
    (Dynamics.intCube (k - 1) N).image (coordHyperplaneIncl i) ⊆
      tubeCube k r
        (Submodule.span ℝ ({EuclideanSpace.single i (1 : ℝ)} :
          Set (EuclideanSpace ℝ (Fin k))))ᗮ N := fun _ hu ↦ by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
  rw [mem_tubeCube_iff, mem_latticeTube_orth_single_iff]
  exact ⟨coordHyperplaneIncl_mem_intCube_iff.mpr hv, by simpa using hr⟩

/-- `tubeCube k r ⟨e_i⟩^⊥ N` is contained in `intBox k i N (Nat.ceil r)`. -/
theorem tubeCube_orth_single_subset_intBox {k : ℕ} {r : ℝ} (i : Fin k) (N : ℕ) :
    tubeCube k r
        (Submodule.span ℝ ({EuclideanSpace.single i (1 : ℝ)} :
          Set (EuclideanSpace ℝ (Fin k))))ᗮ N ⊆
      intBox k i N (Nat.ceil r) := fun _ hu ↦ by
  rw [mem_tubeCube_iff, mem_latticeTube_orth_single_iff, Dynamics.mem_intCube_iff] at hu
  rw [mem_intBox_iff]
  have hbound := abs_le.mp (hu.2.le.trans (Nat.le_ceil r))
  exact ⟨⟨by exact_mod_cast hbound.1, by exact_mod_cast hbound.2⟩, fun j _ ↦ hu.1 j⟩

/-- **Coordinate-hyperplane reduction (`prop:ssss` (3))**: for any coordinate `i : Fin k`, the
directional mean dimension of `(X, ℤ^k, T)` along $\langle e_i \rangle^\perp$ equals the
$(k - 1)$-dimensional mean dimension of the restricted action `restrictCoordHyperplane i`. -/
theorem directionalMeanDim_orth_single_eq_meanDim {k : ℕ} {X : Type*} [MetricSpace X]
    [CompactSpace X] [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (i : Fin k) :
    directionalMeanDim k X
        (Submodule.span ℝ ({EuclideanSpace.single i (1 : ℝ)} :
          Set (EuclideanSpace ℝ (Fin k))))ᗮ =
      @meanDim (k - 1) X _ (restrictCoordHyperplane i) := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
    (Submodule.span ℝ ({EuclideanSpace.single i (1 : ℝ)} :
      Set (EuclideanSpace ℝ (Fin k))))ᗮ
  let r : ℝ := Real.sqrt k / 2 + 1
  have hr : Real.sqrt k / 2 < r := lt_add_of_pos_right _ zero_lt_one
  have hr_pos : 0 < r := by positivity
  have hvol : ∀ N : ℕ,
      EuclideanSpace.subspaceCubeVol V (N : ℝ) = (2 * (N : ℝ)) ^ (k - 1) := fun N ↦
    EuclideanSpace.subspaceCubeVol_orth_single i (Nat.cast_nonneg N)
  rw [directionalMeanDim_eq_directionalMeanDimCover V hr, directionalMeanDimCover_def,
    @meanDim_def (k - 1) X _ (restrictCoordHyperplane i)]
  have hcc := continuousConstVAdd_restrictCoordHyperplane (X := X) i
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun 𝒰 ⟨h𝒰o, h𝒰c⟩ ↦ ?_
    let M : ℕ := Nat.ceil r
    let 𝒱 : Finset (Set X) := dynCoverJoin (coordLineSeg i M) 𝒰
    have h𝒱o : ∀ U ∈ 𝒱, IsOpen U := isOpen_mem_dynCoverJoin _ h𝒰o
    have h𝒱c : (⋃ U ∈ 𝒱, U) = Set.univ := biUnion_dynCoverJoin_eq_univ _ h𝒰c
    refine le_iSup₂_of_le 𝒱 ⟨h𝒱o, h𝒱c⟩ ?_
    have hdeg_le : ∀ N : ℕ,
        TopologicalSpace.coverDeg (dynCoverJoin (tubeCube k r V N) 𝒰) ≤
          TopologicalSpace.coverDeg
            (@dynCoverJoin (k - 1) X (restrictCoordHyperplane i).toVAdd
              (Dynamics.intCube (k - 1) N) 𝒱) := fun N ↦ by
      rw [← dynCoverJoin_intBox_eq i N M 𝒰]
      exact coverDeg_dynCoverJoin_subset_le (tubeCube_orth_single_subset_intBox i N) h𝒰o h𝒰c
    rcases Nat.eq_zero_or_pos (k - 1) with hk1 | hk1
    · have hterm_le : ∀ N : ℕ,
          (TopologicalSpace.coverDeg (dynCoverJoin (tubeCube k r V N) 𝒰) : ℝ≥0∞) /
              ENNReal.ofReal (EuclideanSpace.subspaceCubeVol V (N : ℝ)) ≤
            (TopologicalSpace.coverDeg
              (@dynCoverJoin (k - 1) X (restrictCoordHyperplane i).toVAdd
                (Dynamics.intCube (k - 1) N) 𝒱) : ℝ≥0∞) /
              ((2 * N + 1 : ℕ) ^ (k - 1) : ℝ≥0∞) := fun N ↦ by
        have hpow0 : (2 * (N : ℝ)) ^ (k - 1) = 1 := by rw [hk1, pow_zero]
        have hpow1 : ((2 * N + 1 : ℕ) ^ (k - 1) : ℝ≥0∞) = 1 := by rw [hk1, pow_zero]
        rw [hvol N, hpow0, hpow1, ENNReal.ofReal_one]
        exact ENNReal.div_le_div_right (Nat.cast_le.mpr (hdeg_le N)) _
      exact (Filter.liminf_le_liminf (Filter.Eventually.of_forall hterm_le)).trans_eq rfl
    · let c : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal (((2 * (N : ℝ) + 1) / (2 * (N : ℝ))) ^ (k - 1))
      let b : ℕ → ℝ≥0∞ := fun N ↦
        (TopologicalSpace.coverDeg
          (@dynCoverJoin (k - 1) X (restrictCoordHyperplane i).toVAdd
            (Dynamics.intCube (k - 1) N) 𝒱) : ℝ≥0∞) /
          ((2 * N + 1 : ℕ) ^ (k - 1) : ℝ≥0∞)
      have hterm_le : ∀ᶠ N in Filter.atTop,
          (TopologicalSpace.coverDeg (dynCoverJoin (tubeCube k r V N) 𝒰) : ℝ≥0∞) /
              ENNReal.ofReal (EuclideanSpace.subspaceCubeVol V (N : ℝ)) ≤
            c N * b N := by
        refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
        rw [hvol N]
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hp_pos : (0 : ℝ) < (2 * (N : ℝ)) ^ (k - 1) := pow_pos (by positivity) _
        have hq_pos : (0 : ℝ) < (2 * (N : ℝ) + 1) ^ (k - 1) := pow_pos (by positivity) _
        let D := TopologicalSpace.coverDeg (dynCoverJoin (tubeCube k r V N) 𝒰)
        let E := TopologicalSpace.coverDeg
          (@dynCoverJoin (k - 1) X (restrictCoordHyperplane i).toVAdd
            (Dynamics.intCube (k - 1) N) 𝒱)
        have hDE : D ≤ E := hdeg_le N
        have hprod_real :
            (E : ℝ) / (2 * (N : ℝ)) ^ (k - 1) =
              ((2 * (N : ℝ) + 1) / (2 * (N : ℝ))) ^ (k - 1) *
                ((E : ℝ) / (2 * (N : ℝ) + 1) ^ (k - 1)) := by
          rw [div_pow]; field_simp [hp_pos.ne', hq_pos.ne']
        have hleft_le :
            (D : ℝ≥0∞) / ENNReal.ofReal ((2 * (N : ℝ)) ^ (k - 1)) ≤
              (E : ℝ≥0∞) / ENNReal.ofReal ((2 * (N : ℝ)) ^ (k - 1)) :=
          ENNReal.div_le_div_right (Nat.cast_le.mpr hDE) _
        have hright_eq :
            (E : ℝ≥0∞) / ENNReal.ofReal ((2 * (N : ℝ)) ^ (k - 1)) = c N * b N := by
          have h1 :
              ENNReal.ofReal ((E : ℝ) / (2 * (N : ℝ)) ^ (k - 1)) =
                (E : ℝ≥0∞) / ENNReal.ofReal ((2 * (N : ℝ)) ^ (k - 1)) := by
            rw [ENNReal.ofReal_div_of_pos hp_pos, ENNReal.ofReal_natCast]
          have h2 :
              ENNReal.ofReal ((E : ℝ) / (2 * (N : ℝ) + 1) ^ (k - 1)) = b N := by
            rw [ENNReal.ofReal_div_of_pos hq_pos, ENNReal.ofReal_natCast]
            congr 1
            rw [show (2 * (N : ℝ) + 1) ^ (k - 1) = (((2 * N + 1 : ℕ) ^ (k - 1) : ℕ) : ℝ) by
              push_cast; rfl, ENNReal.ofReal_natCast, Nat.cast_pow]
          rw [← h1, hprod_real, ENNReal.ofReal_mul (pow_nonneg (by positivity) _), h2]
        exact hleft_le.trans_eq hright_eq
      have hc_tend : Filter.Tendsto c Filter.atTop (𝓝 1) := by
        have hratio :
            Filter.Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1) / (2 * (N : ℝ))) Filter.atTop (𝓝 1) := by
          have hdiv :
              Filter.Tendsto (fun N : ℕ ↦ 1 + 1 / (2 * (N : ℝ))) Filter.atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two))
          rw [add_zero] at hdiv
          refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
          have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
          field_simp [hN_pos.ne']
        have hpow_tend :
            Filter.Tendsto (fun N : ℕ ↦ ((2 * (N : ℝ) + 1) / (2 * (N : ℝ))) ^ (k - 1))
              Filter.atTop (𝓝 (1 ^ (k - 1))) :=
          hratio.pow (k - 1)
        rw [one_pow] at hpow_tend
        simpa [c, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp hpow_tend
      have hb_tend :
          Filter.Tendsto b Filter.atTop
            (𝓝 (@meanDimCover (k - 1) X _ (restrictCoordHyperplane i) 𝒱)) :=
        @tendsto_coverDeg_intCube_div (k - 1) X _ (restrictCoordHyperplane i) hcc 𝒱 h𝒱o h𝒱c
      have hb_ne_top : @meanDimCover (k - 1) X _ (restrictCoordHyperplane i) 𝒱 ≠ ⊤ :=
        @meanDimCover_ne_top (k - 1) X _ (restrictCoordHyperplane i) hcc 𝒱 h𝒱o h𝒱c
      have hcb_tend :
          Filter.Tendsto (fun N : ℕ ↦ c N * b N) Filter.atTop
            (𝓝 (1 * @meanDimCover (k - 1) X _ (restrictCoordHyperplane i) 𝒱)) :=
        ENNReal.Tendsto.mul hc_tend (Or.inr hb_ne_top) hb_tend (Or.inr ENNReal.one_ne_top)
      rw [one_mul] at hcb_tend
      exact (Filter.liminf_le_liminf hterm_le).trans_eq hcb_tend.liminf_eq
  · refine iSup₂_le fun 𝒰 ⟨h𝒰o, h𝒰c⟩ ↦ le_iSup₂_of_le 𝒰 ⟨h𝒰o, h𝒰c⟩ ?_
    refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun N ↦ ?_)
    have hdeg_le :
        TopologicalSpace.coverDeg
            (@dynCoverJoin (k - 1) X (restrictCoordHyperplane i).toVAdd
              (Dynamics.intCube (k - 1) N) 𝒰) ≤
          TopologicalSpace.coverDeg (dynCoverJoin (tubeCube k r V N) 𝒰) := by
      rw [← dynCoverJoin_coordHyperplaneIncl_image_eq i N 𝒰]
      exact coverDeg_dynCoverJoin_subset_le
        (coordHyperplaneIncl_intCube_subset_tubeCube_orth_single hr_pos i N) h𝒰o h𝒰c
    have hvol_le :
        ENNReal.ofReal (EuclideanSpace.subspaceCubeVol V (N : ℝ)) ≤
          ((2 * N + 1 : ℕ) ^ (k - 1) : ℝ≥0∞) := by
      rw [hvol N, show (2 * (N : ℝ)) ^ (k - 1) = (((2 * N) ^ (k - 1) : ℕ) : ℝ) by
        push_cast; rfl, ENNReal.ofReal_natCast]
      exact_mod_cast Nat.pow_le_pow_left (by omega) (k - 1)
    exact ENNReal.div_le_div (Nat.cast_le.mpr hdeg_le) hvol_le

end CoordinateHyperplanes

section PositiveMeanDimCriterion

/-- **Infinite directional mean dimension criterion**: if some coordinate hyperplane
$\langle e_i \rangle^\perp$ has finite directional mean dimension
($\mathrm{mdim}(X, T, \langle e_i \rangle^\perp) < \infty$), then
$\mathrm{mdim}(X, \mathbb{Z}^k, T) = 0$. -/
theorem meanDim_eq_zero_of_exists_directionalMeanDim_orth_lt_top {k : ℕ}
    {X : Type*} [MetricSpace X] [CompactSpace X] [AddAction (Fin k → ℤ) X]
    [ContinuousConstVAdd (Fin k → ℤ) X]
    (hfin : ∃ i : Fin k,
      directionalMeanDim k X
        (Submodule.span ℝ ({EuclideanSpace.single i (1 : ℝ)} :
          Set (EuclideanSpace ℝ (Fin k))))ᗮ < ⊤) :
    meanDim k X = 0 := by
  obtain ⟨i, hi⟩ := hfin
  rw [directionalMeanDim_orth_single_eq_meanDim i] at hi
  let M₀ : ℝ≥0∞ := @meanDim (k - 1) X _ (restrictCoordHyperplane i)
  have hM₀_ne_top : M₀ ≠ ⊤ := hi.ne
  have hcc := continuousConstVAdd_restrictCoordHyperplane (X := X) i
  rw [meanDim_def]
  refine iSup₂_eq_bot.mpr fun 𝒰 ⟨h𝒰o, h𝒰c⟩ ↦ ?_
  rw [← le_bot_iff]
  have hbox : ∀ M : ℕ, 1 ≤ M → meanDimCover k X 𝒰 ≤ M₀ / ((2 * M + 1 : ℕ) : ℝ≥0∞) := by
    intro M hM
    let 𝒱 : Finset (Set X) := dynCoverJoin (coordLineSeg i M) 𝒰
    have h𝒱o : ∀ U ∈ 𝒱, IsOpen U := isOpen_mem_dynCoverJoin _ h𝒰o
    have h𝒱c : (⋃ U ∈ 𝒱, U) = Set.univ := biUnion_dynCoverJoin_eq_univ _ h𝒰c
    have hM₀_ge : @meanDimCover (k - 1) X _ (restrictCoordHyperplane i) 𝒱 ≤ M₀ :=
      le_iSup₂ (f := fun W _ ↦ @meanDimCover (k - 1) X _ (restrictCoordHyperplane i) W)
        𝒱 ⟨h𝒱o, h𝒱c⟩
    have hseq_le : ∀ N : ℕ, 1 ≤ N →
        meanDimCover k X 𝒰 ≤
          ((TopologicalSpace.coverDeg
              (@dynCoverJoin (k - 1) X (restrictCoordHyperplane i).toVAdd
                (Dynamics.intCube (k - 1) N) 𝒱) : ℝ≥0∞) /
              ((2 * N + 1 : ℕ) ^ (k - 1) : ℝ≥0∞)) /
            ((2 * M + 1 : ℕ) : ℝ≥0∞) := fun N hN ↦ by
      have hiInf_box :
          (⨅ (a : ℕ) (b : ℕ) (_ : 1 ≤ a) (_ : 1 ≤ b),
            (TopologicalSpace.coverDeg (dynCoverJoin (intBox k i a b) 𝒰) : ℝ≥0∞) /
              (((2 * a + 1 : ℕ) ^ (k - 1) * (2 * b + 1 : ℕ) : ℕ) : ℝ≥0∞)) ≤
            (TopologicalSpace.coverDeg (dynCoverJoin (intBox k i N M) 𝒰) : ℝ≥0∞) /
              (((2 * N + 1 : ℕ) ^ (k - 1) * (2 * M + 1 : ℕ) : ℕ) : ℝ≥0∞) :=
        (iInf_le _ N).trans <| (iInf_le _ M).trans <| (iInf_le _ hN).trans (iInf_le _ hM)
      have hiInf := (meanDimCover_eq_iInf_intBox i h𝒰o h𝒰c).le.trans hiInf_box
      rw [dynCoverJoin_intBox_eq i N M 𝒰, Nat.cast_mul, Nat.cast_pow, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
          (Or.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))),
        ← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv] at hiInf
      exact hiInf
    have htend :
        Filter.Tendsto
          (fun N : ℕ ↦
            ((TopologicalSpace.coverDeg
                (@dynCoverJoin (k - 1) X (restrictCoordHyperplane i).toVAdd
                  (Dynamics.intCube (k - 1) N) 𝒱) : ℝ≥0∞) /
                ((2 * N + 1 : ℕ) ^ (k - 1) : ℝ≥0∞)) /
              ((2 * M + 1 : ℕ) : ℝ≥0∞))
          Filter.atTop
          (𝓝 ((@meanDimCover (k - 1) X _ (restrictCoordHyperplane i) 𝒱) /
            ((2 * M + 1 : ℕ) : ℝ≥0∞))) := by
      have h1 := @tendsto_coverDeg_intCube_div (k - 1) X _ (restrictCoordHyperplane i) hcc
        𝒱 h𝒱o h𝒱c
      have h2M_ne0 : ((2 * M + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
      exact ENNReal.Tendsto.div_const h1 (Or.inr h2M_ne0)
    have hcov_le :
        meanDimCover k X 𝒰 ≤
          (@meanDimCover (k - 1) X _ (restrictCoordHyperplane i) 𝒱) /
            ((2 * M + 1 : ℕ) : ℝ≥0∞) :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend
        (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ hseq_le N hN⟩)
    exact hcov_le.trans (ENNReal.div_le_div_right hM₀_ge _)
  have htend_zero :
      Filter.Tendsto (fun M : ℕ ↦ M₀ / ((2 * M + 1 : ℕ) : ℝ≥0∞)) Filter.atTop (𝓝 0) := by
    simpa using tendsto_div_two_mul_add_one_pow_zero (k := 1) le_rfl hM₀_ne_top
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend_zero
    (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ hbox M hM⟩)

/-- Infimum formulation of the infinite directional mean dimension criterion: if
$\min_{1 \le i \le k} \mathrm{mdim}(X, T, \langle e_i \rangle^\perp) < \infty$ ($k \ge 1$), then
$\mathrm{mdim}(X, \mathbb{Z}^k, T) = 0$. -/
theorem meanDim_eq_zero_of_iInf_directionalMeanDim_orth_lt_top {k : ℕ} (hk : 1 ≤ k)
    {X : Type*} [MetricSpace X] [CompactSpace X] [AddAction (Fin k → ℤ) X]
    [ContinuousConstVAdd (Fin k → ℤ) X]
    (hfin : (⨅ i : Fin k,
      directionalMeanDim k X
        (Submodule.span ℝ ({EuclideanSpace.single i (1 : ℝ)} :
          Set (EuclideanSpace ℝ (Fin k))))ᗮ) < ⊤) :
    meanDim k X = 0 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact meanDim_eq_zero_of_exists_directionalMeanDim_orth_lt_top (iInf_lt_iff.mp hfin)

end PositiveMeanDimCriterion

end Papers.arxiv_2108_06308
