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

public import Papers.arxiv_2108_06308.BoundedClosedCovers
public import Papers.arxiv_2108_06308.DirectionalMeanDim
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Continuum-Wise Expansive $\mathbb{Z}^k$-Actions and Directional Mean Dimension

Main theorems, classical $k = 1$ specializations, commuting $\mathbb{Z}^{k - 1}$-action bounds,
and intended-domain non-vacuity witnesses for Section 4 of Donoso–Jin–Maass–Qiao
(`arXiv:2108.06308v2`):

1. **Uniform finiteness of $(k - 1)$-dimensional directional mean dimension**:
   `uniform_bound_directionalMeanDim_of_isContinuumWiseExpansive`,
   `directionalMeanDim_lt_top_of_isContinuumWiseExpansive`,
   `uniform_bound_directionalMeanDim_orth_of_isContinuumWiseExpansive`, and the expansive
   specialization `uniform_bound_directionalMeanDim_of_isExpansive`.
2. **$k = 1$ finite covering dimension corollaries (Kato and Mañé)**:
   `hasFiniteCoveringDim_of_isContinuumWiseExpansive_one` and
   `hasFiniteCoveringDim_of_isExpansive_one`, deduced at $k = 1$ via
   `directionalMeanDim_orth_single_eq_meanDim` and `meanDim_zero_eq`.
3. **Commuting $\mathbb{Z}^{k - 1}$-actions**:
   `meanDim_lt_top_of_commute_isContinuumWiseExpansive` and its Meyerovitch–Tsukamoto expansive
   corollary `meanDim_lt_top_of_commute_isExpansive`.
4. **Joint intended-domain non-vacuity witnesses**:
   `fullShift_bool_finTwo_continuumWiseExpansive_witness` on `(Fin 2 → ℤ) → Bool` ($k = 2$), and
   `catMapEquiv` / `catMap_torus_continuumWiseExpansive_witness` on the connected $2$-torus
   `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)` ($k = 1$) admitting nondegenerate subcontinua.

## Main declarations

- `Papers.arxiv_2108_06308.uniform_bound_directionalMeanDim_of_isContinuumWiseExpansive`,
  `Papers.arxiv_2108_06308.directionalMeanDim_lt_top_of_isContinuumWiseExpansive`,
  `Papers.arxiv_2108_06308.uniform_bound_directionalMeanDim_orth_of_isContinuumWiseExpansive`,
  `Papers.arxiv_2108_06308.uniform_bound_directionalMeanDim_of_isExpansive`.
- `Papers.arxiv_2108_06308.hasFiniteCoveringDim_of_isContinuumWiseExpansive_one`,
  `Papers.arxiv_2108_06308.hasFiniteCoveringDim_of_isExpansive_one`.
- `Papers.arxiv_2108_06308.meanDim_lt_top_of_commute_isContinuumWiseExpansive`,
  `Papers.arxiv_2108_06308.meanDim_lt_top_of_commute_isExpansive`.
- `Papers.arxiv_2108_06308.fullShift_bool_finTwo_continuumWiseExpansive_witness`,
  `Papers.arxiv_2108_06308.catMapEquiv`,
  `Papers.arxiv_2108_06308.catMap_torus_continuumWiseExpansive_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.06308v2`, Sections 1 & 4,
lines 120, 124, 136–140, 355–366):

- Theorem 1.2 and expansive specialization (lines 136–139, 355–360):
  `uniform_bound_directionalMeanDim_of_isContinuumWiseExpansive`,
  `directionalMeanDim_lt_top_of_isContinuumWiseExpansive`,
  `uniform_bound_directionalMeanDim_orth_of_isContinuumWiseExpansive`,
  `uniform_bound_directionalMeanDim_of_isExpansive`.
- $k = 1$ reduction to Kato's and Mañé's theorems (lines 120, 124, 136, 140):
  `hasFiniteCoveringDim_of_isContinuumWiseExpansive_one`,
  `hasFiniteCoveringDim_of_isExpansive_one`.
- Final remark theorem and Meyerovitch–Tsukamoto specialization (lines 124, 363–366):
  `meanDim_lt_top_of_commute_isContinuumWiseExpansive`,
  `meanDim_lt_top_of_commute_isExpansive`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

namespace Papers.arxiv_2108_06308

section PrivateCubeHelpers

private lemma vadd_image_vadd_image {G X : Type*} [AddGroup G] [AddAction G X]
    (u v : G) (S : Set X) :
    (u +ᵥ ·) '' ((v +ᵥ ·) '' S) = ((u + v) +ᵥ ·) '' S := by
  ext z; simp only [Set.mem_image]
  exact ⟨fun ⟨y, ⟨a, ha, hay⟩, hyz⟩ ↦ ⟨a, ha, by rw [← hyz, ← hay, add_vadd]⟩,
    fun ⟨a, ha, haz⟩ ↦ ⟨v +ᵥ a, ⟨a, ha, rfl⟩, by rw [← haz, add_vadd]⟩⟩

private lemma intCube_add_subset {k N M : ℕ} {u v : Fin k → ℤ}
    (hu : u ∈ Dynamics.intCube k N) (hv : v ∈ Dynamics.intCube k M) :
    u + v ∈ Dynamics.intCube k (N + M) := by
  rw [Dynamics.mem_intCube_iff] at hu hv ⊢
  intro i; have hui := hu i; have hvi := hv i; rw [Pi.add_apply]; push_cast
  exact ⟨by linarith, by linarith⟩

private lemma intCube_mono {k N M : ℕ} (h : N ≤ M) :
    Dynamics.intCube k N ⊆ Dynamics.intCube k M := fun _ hu ↦ by
  rw [Dynamics.mem_intCube_iff] at hu ⊢
  intro i; have hi := hu i; have hNM : (N : ℤ) ≤ M := Int.ofNat_le.mpr h
  exact ⟨by linarith, by linarith⟩

private lemma isContinuumWiseExpansiveWith_two_mul_half {k : ℕ} {twoc : ℝ} {X : Type*}
    [MetricSpace X] [AddAction (Fin k → ℤ) X] (h : IsContinuumWiseExpansiveWith k twoc X) :
    IsContinuumWiseExpansiveWith k (2 * (twoc / 2)) X := by
  have heq : 2 * (twoc / 2) = twoc := by ring
  rwa [heq]

end PrivateCubeHelpers

section MainTheorem

/-- **Uniform bound on directional mean dimension**: let $k \ge 1$. If a continuous
$\mathbb{Z}^k$-action $(X, \mathbb{Z}^k, T)$ on a compact metric space is continuum-wise
expansive, then there exists a finite bound $B \ge 0$ depending only on $(X, \mathbb{Z}^k, T)$
such that every $(k - 1)$-dimensional linear subspace $V \subseteq \mathbb{R}^k$ satisfies
$\mathrm{mdim}(X, T, V) \le B$. -/
theorem uniform_bound_directionalMeanDim_of_isContinuumWiseExpansive
    {k : ℕ} (hk : 1 ≤ k) {X : Type*} [MetricSpace X] [CompactSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (hexp : IsContinuumWiseExpansive k X) :
    ∃ B : ℝ≥0, ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin k)),
      Module.finrank ℝ V = k - 1 → directionalMeanDim k X V ≤ B := by
  obtain ⟨twoc, hexp2⟩ := isContinuumWiseExpansive_iff.mp hexp
  let c : ℝ := twoc / 2
  have hexpc : IsContinuumWiseExpansiveWith k (2 * c) X :=
    isContinuumWiseExpansiveWith_two_mul_half hexp2
  obtain ⟨K, hK_pos, hW⟩ := exists_isClosed_cover_dynMesh_lt_coverOrd_le hk hexpc
  obtain ⟨C₁, _, hC₁_pos, _, hvol_bounds⟩ := EuclideanSpace.exists_subspaceCubeVol_bounds hk
  let B : ℝ≥0 := ⟨K / C₁, div_nonneg hK_pos.le hC₁_pos.le⟩
  refine ⟨B, fun V hV ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · simp
  · rw [directionalMeanDim_def, directionalMeanDimWith_def, show (B : ℝ≥0∞) =
      ENNReal.ofReal (K / C₁) from
        (ENNReal.ofReal_eq_coe_nnreal (div_nonneg hK_pos.le hC₁_pos.le)).symm]
    refine iSup₂_le fun ε' hε' ↦ ?_
    obtain ⟨α, hαo, hαc, hα_mesh⟩ := PaperLib.Metric.exists_finset_openCover_mesh_lt (X := X) hε'
    obtain ⟨lam, hlam, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := X))
      (fun U : α ↦ hαo U.1 U.2) fun x _ ↦ by
        obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (hαc ▸ Set.mem_univ x)
        exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩
    let ε : ℝ := min lam (ε' / 2)
    have hε_pos : 0 < ε := lt_min hlam (half_pos hε')
    obtain ⟨m, _, hm_spec⟩ := prop_contexpansive_two hexpc hε_pos
    let r₀ : ℝ := Real.sqrt k / 2 + 1
    have hr₀ : 0 < r₀ := by positivity
    let widN (N : ℕ) : ℕ := dynWidim (X := X) (tubeCube k r₀ V N) (tubeCube_nonempty hr₀) ε'
    let volN (N : ℕ) : ℝ := EuclideanSpace.subspaceCubeVol V (N : ℝ)
    have hbound_N : ∀ N : ℕ, 1 ≤ N →
        (widN N : ℝ≥0∞) / ENNReal.ofReal (volN N) ≤
          ENNReal.ofReal ((K / C₁) * (((N : ℝ) + m) / (N : ℝ)) ^ (k - 1)) := fun N hN ↦ by
      obtain ⟨𝒲, h𝒲c, h𝒲cov, h𝒲mesh, h𝒲ord⟩ := hW (N + m) (by omega)
      have hdeg_le : TopologicalSpace.coverDeg (dynCoverJoin (tubeCube k r₀ V N) α) ≤
          TopologicalSpace.coverOrd 𝒲 := by
        refine coverDeg_dynCoverJoin_le_coverOrd_of_connectedComponent (tubeCube_nonempty hr₀)
          (fun _ hn ↦ neg_mem_tubeCube hn) hαo hαc
          (fun x ↦ let ⟨U, hU⟩ := hleb x (Set.mem_univ x); ⟨U.1, U.2, hU⟩)
          h𝒲c h𝒲cov hε_pos (min_le_left _ _) fun W hW x hx u hu ↦ ?_
        obtain ⟨C_sub, hC_coe⟩ := subcontinua_of_connectedComponentIn (h𝒲c W hW) hx
        have hC_mesh := (dynDistMaxDiam_lt_iff (intCube_nonempty k (N + m))).mp
          (dynDistMaxDiam_connectedComponentIn_lt (intCube_nonempty k (N + m)) h𝒲mesh hW x)
        have hu_cube : u ∈ Dynamics.intCube k N := tubeCube_subset_intCube k r₀ V N hu
        let Au : TopologicalSpace.Subcontinua X := subcontinuaMap (continuous_const_vadd u) C_sub
        have hAu_lt : Metric.diam (Au : Set X) < ε := hm_spec Au fun u' hu' ↦ by
          have huu' : u' + u ∈ Dynamics.intCube k (N + m) :=
            add_comm u' u ▸ intCube_add_subset hu_cube hu'
          dsimp only [Au]; rw [coe_subcontinuaMap, hC_coe, vadd_image_vadd_image]
          exact (hC_mesh (u' + u) huu').le
        simpa [Au, coe_subcontinuaMap, hC_coe] using hAu_lt
      have hwidim_le : widN N ≤ TopologicalSpace.coverOrd 𝒲 :=
        (dynWidim_le_coverDeg_dynCoverJoin_of_coverMesh_lt (tubeCube_nonempty hr₀)
          (fun _ hn ↦ neg_mem_tubeCube hn) hαo hαc hε' hα_mesh).trans hdeg_le
      have hvol_lo : C₁ * (N : ℝ) ^ (k - 1) ≤ volN N := by
        simpa [volN, hV] using (hvol_bounds V (Nat.cast_nonneg N)).1
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hC₁_pow_pos : 0 < C₁ * (N : ℝ) ^ (k - 1) := by positivity
      have hvol_pos : 0 < volN N := hC₁_pow_pos.trans_le hvol_lo
      have hnum_le : (widN N : ℝ) ≤ K * (((N : ℝ) + m) ^ (k - 1)) :=
        (show (widN N : ℝ) ≤ (TopologicalSpace.coverOrd 𝒲 : ℝ) by exact_mod_cast hwidim_le).trans
          (by simpa [Nat.cast_add] using h𝒲ord)
      have hdiv_le : (widN N : ℝ) / volN N ≤ (K / C₁) * (((N : ℝ) + m) / (N : ℝ)) ^ (k - 1) :=
        (div_le_div₀ (by positivity) hnum_le hC₁_pow_pos hvol_lo).trans_eq (by rw [div_pow]; ring)
      rw [show (widN N : ℝ≥0∞) / ENNReal.ofReal (volN N) =
          ENNReal.ofReal ((widN N : ℝ) / volN N) by
        rw [ENNReal.ofReal_div_of_pos hvol_pos, ENNReal.ofReal_natCast]]
      exact ENNReal.ofReal_le_ofReal hdiv_le
    have hratio : Tendsto (fun N : ℕ ↦ ((N : ℝ) + m) / (N : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun N : ℕ ↦ 1 + (m : ℝ) / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h1
      refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      field_simp [hN_pos.ne']
    have htend_enn :
        Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((K / C₁) * (((N : ℝ) + m) / (N : ℝ)) ^ (k - 1)))
          atTop (𝓝 (ENNReal.ofReal (K / C₁))) :=
      (ENNReal.continuous_ofReal.tendsto (K / C₁)).comp
        (by simpa using tendsto_const_nhds.mul (hratio.pow (k - 1)))
    exact (Filter.liminf_le_liminf (Filter.eventually_atTop.mpr ⟨1, hbound_N⟩)).trans_eq
      htend_enn.liminf_eq

/-- Finiteness of $(k - 1)$-dimensional directional mean dimension for any continuum-wise
expansive $\mathbb{Z}^k$-action ($k \ge 1$) on a compact metric space. -/
theorem directionalMeanDim_lt_top_of_isContinuumWiseExpansive
    {k : ℕ} (hk : 1 ≤ k) {X : Type*} [MetricSpace X] [CompactSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (hexp : IsContinuumWiseExpansive k X) (V : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (hV : Module.finrank ℝ V = k - 1) : directionalMeanDim k X V < ⊤ := by
  obtain ⟨B, hB⟩ := uniform_bound_directionalMeanDim_of_isContinuumWiseExpansive hk hexp
  exact (hB V hV).trans_lt ENNReal.coe_lt_top

/-- Orthogonal-complement direction formulation of uniform directional mean dimension
boundedness: for any continuum-wise expansive $\mathbb{Z}^k$-action ($k \ge 1$), the directional
mean dimensions $\mathrm{mdim}(X, T, \langle v \rangle^\perp)$ over all nonzero
$v \in \mathbb{R}^k$ are uniformly bounded by a finite constant depending only on
$(X, \mathbb{Z}^k, T)$. -/
theorem uniform_bound_directionalMeanDim_orth_of_isContinuumWiseExpansive
    {k : ℕ} (hk : 1 ≤ k) {X : Type*} [MetricSpace X] [CompactSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (hexp : IsContinuumWiseExpansive k X) :
    ∃ B : ℝ≥0, ∀ v : EuclideanSpace ℝ (Fin k), v ≠ 0 →
      directionalMeanDim k X (Submodule.span ℝ {v})ᗮ ≤ B := by
  obtain ⟨B, hB⟩ := uniform_bound_directionalMeanDim_of_isContinuumWiseExpansive hk hexp
  refine ⟨B, fun v hv ↦ hB (Submodule.span ℝ {v})ᗮ ?_⟩
  have hsum := (Submodule.span ℝ {v}).finrank_add_finrank_orthogonal
  have hspan : Module.finrank ℝ (Submodule.span ℝ {v}) = 1 := finrank_span_singleton hv
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  omega

/-- Uniform bound on $(k - 1)$-dimensional directional mean dimension for any continuous
expansive $\mathbb{Z}^k$-action ($k \ge 1$) on a compact metric space. -/
theorem uniform_bound_directionalMeanDim_of_isExpansive
    {k : ℕ} (hk : 1 ≤ k) {X : Type*} [MetricSpace X] [CompactSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X] (hexp : IsExpansive k X) :
    ∃ B : ℝ≥0, ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin k)),
      Module.finrank ℝ V = k - 1 → directionalMeanDim k X V ≤ B :=
  uniform_bound_directionalMeanDim_of_isContinuumWiseExpansive hk hexp.isContinuumWiseExpansive

end MainTheorem

section KatoAndManeCorollaries

/-- **Kato's theorem ($k = 1$ specialization)**: if a compact metric space `X` admits a
continuous continuum-wise expansive $\mathbb{Z}^1$-action, then `X` has finite Lebesgue covering
dimension. -/
theorem hasFiniteCoveringDim_of_isContinuumWiseExpansive_one
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [AddAction (Fin 1 → ℤ) X] [ContinuousConstVAdd (Fin 1 → ℤ) X]
    (hexp : IsContinuumWiseExpansive 1 X) : HasFiniteCoveringDim X := by
  obtain ⟨B, hB⟩ :=
    uniform_bound_directionalMeanDim_orth_of_isContinuumWiseExpansive le_rfl hexp
  have hv0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≠ 0 := fun h ↦ by
    have h0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (0 : Fin 1) = 0 := by simp [h]
    simp at h0
  have hmdim : @meanDim 0 X _ (restrictCoordHyperplane (0 : Fin 1)) ≤ B := by
    rw [← directionalMeanDim_orth_single_eq_meanDim (0 : Fin 1)]; exact hB _ hv0
  rw [@meanDim_zero_eq X _ (restrictCoordHyperplane (0 : Fin 1))] at hmdim
  refine (TopologicalSpace.hasCoveringDimLE_iff_forall_coverDeg_le
    (d := Nat.ceil (B : ℝ)).mpr fun 𝒰 h𝒰o h𝒰c ↦ ?_).hasFiniteCoveringDim
  have hle_enn : (TopologicalSpace.coverDeg 𝒰 : ℝ≥0∞) ≤ B :=
    (le_iSup₂ (f := fun (𝒲 : Finset (Set X))
      (_ : (∀ U ∈ 𝒲, IsOpen U) ∧ (⋃ U ∈ 𝒲, U) = Set.univ) ↦
      (TopologicalSpace.coverDeg 𝒲 : ℝ≥0∞)) 𝒰 ⟨h𝒰o, h𝒰c⟩).trans hmdim
  have hle_nn : (TopologicalSpace.coverDeg 𝒰 : ℝ≥0) ≤ B :=
    ENNReal.coe_le_coe.mp (by simpa using hle_enn)
  exact Nat.cast_le.mp ((NNReal.coe_le_coe.mpr hle_nn).trans (Nat.le_ceil (B : ℝ)))

/-- **Mañé's theorem ($k = 1$ specialization)**: if a compact metric space `X` admits a
continuous expansive $\mathbb{Z}^1$-action, then `X` has finite Lebesgue covering dimension. -/
theorem hasFiniteCoveringDim_of_isExpansive_one
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [AddAction (Fin 1 → ℤ) X] [ContinuousConstVAdd (Fin 1 → ℤ) X] (hexp : IsExpansive 1 X) :
    HasFiniteCoveringDim X :=
  hasFiniteCoveringDim_of_isContinuumWiseExpansive_one hexp.isContinuumWiseExpansive

end KatoAndManeCorollaries

section CommutingActions

private lemma l1Norm_step_decomposition {d : ℕ} {n : Fin d → ℤ} {t : ℕ}
    (hle : (∑ j : Fin d, (n j).natAbs) ≤ t + 1) (hgt : ¬ (∑ j : Fin d, (n j).natAbs) ≤ t) :
    ∃ (j : Fin d) (s : Bool) (n' : Fin d → ℤ),
      (∑ i : Fin d, (n' i).natAbs) ≤ t ∧
        (if s then Pi.single j (1 : ℤ) else -Pi.single j (1 : ℤ)) + n' = n := by
  have hne0 : ∃ j : Fin d, n j ≠ 0 := by
    by_contra hnot; push Not at hnot
    have h0 : (∑ j : Fin d, (n j).natAbs) = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [hnot j]
    omega
  obtain ⟨j, hj⟩ := hne0
  let s : Bool := decide (0 < n j)
  let step : Fin d → ℤ := if s then Pi.single j 1 else -Pi.single j 1
  let n' : Fin d → ℤ := n - step
  refine ⟨j, s, n', ?_, add_sub_cancel step n⟩
  have hsum_eq : ∑ i ∈ Finset.univ.erase j, (n' i).natAbs =
      ∑ i ∈ Finset.univ.erase j, (n i).natAbs :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      dsimp [n', step]; split_ifs <;> simp [hij]
  have hnj : (n' j).natAbs + 1 = (n j).natAbs := by
    dsimp [n', step, s]
    rcases lt_or_gt_of_ne hj with hneg | hpos
    · have hnot : ¬ (0 < n j) := not_lt.mpr hneg.le
      simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, Pi.neg_apply,
        Pi.single_eq_same, sub_neg_eq_add]
      omega
    · simp only [hpos, decide_true, ↓reduceIte, Pi.single_eq_same]
      omega
  have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin d ↦ (n' i).natAbs) (Finset.mem_univ j)
  have h2 := Finset.add_sum_erase Finset.univ (fun i : Fin d ↦ (n i).natAbs) (Finset.mem_univ j)
  omega

private lemma exists_commuting_l1Norm_diam_bound
    {k : ℕ} {c : ℝ} {X : Type*} [MetricSpace X] [CompactSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (R : AddAction (Fin (k - 1) → ℤ) X) (hR : @ContinuousConstVAdd (Fin (k - 1) → ℤ) X _ R.toVAdd)
    (hexpc : IsContinuumWiseExpansiveWith k (2 * c) X)
    (hcomm : ∀ (m : Fin k → ℤ) (n : Fin (k - 1) → ℤ) (x : X),
      m +ᵥ (R.vadd n x) = R.vadd n (m +ᵥ x)) :
    ∃ L₀ : ℕ, ∀ (t M : ℕ) (A : TopologicalSpace.Subcontinua X) (n : Fin (k - 1) → ℤ),
      (∑ j : Fin (k - 1), (n j).natAbs) ≤ t →
      (∀ u ∈ Dynamics.intCube k (M + t * L₀), Metric.diam ((u +ᵥ ·) '' (A : Set X)) ≤ 2 * c) →
      ∀ v ∈ Dynamics.intCube k M,
        Metric.diam ((v +ᵥ ·) '' ((fun x ↦ R.vadd n x) '' (A : Set X))) ≤ 2 * c := by
  classical
  have hc_pos : 0 < c := by linarith [(isContinuumWiseExpansiveWith_iff.mp hexpc).1]
  let stepVec (j : Fin (k - 1)) (s : Bool) : Fin (k - 1) → ℤ :=
    if s then Pi.single j 1 else -Pi.single j 1
  have hcontR (n : Fin (k - 1) → ℤ) : Continuous (fun x : X ↦ R.vadd n x) :=
    @continuous_const_vadd (Fin (k - 1) → ℤ) X _ R.toVAdd hR n
  have hunif_step (p : Fin (k - 1) × Bool) : ∃ ηp > 0, ∀ a b : X,
      dist a b < ηp → dist (R.vadd (stepVec p.1 p.2) a) (R.vadd (stepVec p.1 p.2) b) < 2 * c :=
    Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (hcontR (stepVec p.1 p.2)))
      (2 * c) (by linarith)
  choose η_p hηp_pos hηp_dist using hunif_step
  let Sη : Finset ℝ := insert (2 * c) (Finset.univ.image fun p : Fin (k - 1) × Bool ↦ η_p p)
  have hSη_ne : Sη.Nonempty := ⟨2 * c, Finset.mem_insert_self _ _⟩
  let η : ℝ := Sη.min' hSη_ne
  have hη_pos : 0 < η := (Finset.lt_min'_iff Sη hSη_ne).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · linarith
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hr'; exact hηp_pos p
  have hη_step (j : Fin (k - 1)) (s : Bool) (A : Set X) (hA_diam : Metric.diam A < η) :
      Metric.diam ((fun x ↦ R.vadd (stepVec j s) x) '' A) ≤ 2 * c := by
    refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have hab : dist a b < η :=
      (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _)) ha hb).trans_lt
        hA_diam
    exact (hηp_dist (j, s) a b (hab.trans_le (Finset.min'_le Sη _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (j, s))))))).le
  obtain ⟨L₀, _, hL₀_spec⟩ := prop_contexpansive_two hexpc hη_pos
  have hstep_prop (M : ℕ) (A : TopologicalSpace.Subcontinua X) (j : Fin (k - 1)) (s : Bool)
      (hA : ∀ u ∈ Dynamics.intCube k (M + L₀), Metric.diam ((u +ᵥ ·) '' (A : Set X)) ≤ 2 * c)
      (v : Fin k → ℤ) (hv : v ∈ Dynamics.intCube k M) :
      Metric.diam ((v +ᵥ ·) '' ((subcontinuaMap (hcontR (stepVec j s)) A) : Set X)) ≤ 2 * c := by
    let B : TopologicalSpace.Subcontinua X := subcontinuaMap (continuous_const_vadd v) A
    have hB_diam : Metric.diam (B : Set X) < η := hL₀_spec B fun w hw ↦ by
      have hadd_mem : w + v ∈ Dynamics.intCube k (M + L₀) := add_comm w v ▸ intCube_add_subset hv hw
      dsimp only [B]; rw [coe_subcontinuaMap, vadd_image_vadd_image]; exact hA (w + v) hadd_mem
    have himg_comm : (v +ᵥ ·) '' ((subcontinuaMap (hcontR (stepVec j s)) A) : Set X) =
        (fun x ↦ R.vadd (stepVec j s) x) '' (B : Set X) := by
      dsimp only [B]; rw [coe_subcontinuaMap, coe_subcontinuaMap]; ext z; simp only [Set.mem_image]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hyz⟩ ↦
          ⟨v +ᵥ a, ⟨a, ha, rfl⟩, hyz ▸ (hcomm v (stepVec j s) a).symm⟩,
        fun ⟨_, ⟨a, ha, rfl⟩, hyz⟩ ↦
          ⟨R.vadd (stepVec j s) a, ⟨a, ha, rfl⟩, hyz ▸ hcomm v (stepVec j s) a⟩⟩
    rw [himg_comm]; exact hη_step j s (B : Set X) hB_diam
  refine ⟨L₀, fun t ↦ ?_⟩
  induction t with
  | zero =>
    intro M A n hn hA v hv
    have hn0 : n = 0 := by
      ext j
      have hle := Finset.single_le_sum (f := fun i : Fin (k - 1) ↦ (n i).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      exact Int.natAbs_eq_zero.mp (by omega)
    subst hn0
    rw [show (fun x : X ↦ R.vadd (0 : Fin (k - 1) → ℤ) x) = id from funext R.zero_vadd,
      Set.image_id]
    exact hA v (by simpa using hv)
  | succ t ih =>
    intro M A n hn hA v hv
    by_cases hle_t : (∑ j : Fin (k - 1), (n j).natAbs) ≤ t
    · exact ih M A n hle_t (fun u hu ↦ hA u (intCube_mono (by nlinarith) hu)) v hv
    · obtain ⟨j, s, n', hn't, hsum_n⟩ := l1Norm_step_decomposition hn hle_t
      let A₁ : TopologicalSpace.Subcontinua X := subcontinuaMap (hcontR (stepVec j s)) A
      have hA₁ := hstep_prop (M + t * L₀) A j s
        fun w hw ↦ hA w (by simpa [add_mul, add_assoc] using hw)
      have himg_n : (fun x ↦ R.vadd n' x) '' (A₁ : Set X) =
          (fun x ↦ R.vadd n x) '' (A : Set X) := by
        dsimp only [A₁]; rw [coe_subcontinuaMap]; ext z; simp only [Set.mem_image]
        have hRn (a : X) : R.vadd n' (R.vadd (stepVec j s) a) = R.vadd n a := by
          have hadd_R : R.vadd (n' + stepVec j s) a = R.vadd n' (R.vadd (stepVec j s) a) :=
            R.add_vadd n' (stepVec j s) a
          rw [← hadd_R, add_comm n', show stepVec j s + n' = n from hsum_n]
        exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hyz⟩ ↦ ⟨a, ha, hyz ▸ (hRn a).symm⟩,
          fun ⟨a, ha, haz⟩ ↦ ⟨R.vadd (stepVec j s) a, ⟨a, ha, rfl⟩, haz ▸ hRn a⟩⟩
      rw [← himg_n]; exact ih M A₁ n' hn't hA₁ v hv

/-- **Finite mean dimension for commuting $\mathbb{Z}^{k - 1}$-actions**: let $k \ge 1$. If
$(X, \mathbb{Z}^k, T)$ is a continuum-wise expansive $\mathbb{Z}^k$-action on a compact metric
space and $(X, \mathbb{Z}^{k - 1}, R)$ is a continuous $\mathbb{Z}^{k - 1}$-action commuting with
$T$, then $(X, \mathbb{Z}^{k - 1}, R)$ has finite mean dimension. -/
theorem meanDim_lt_top_of_commute_isContinuumWiseExpansive
    {k : ℕ} (hk : 1 ≤ k) {X : Type*} [MetricSpace X] [CompactSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (R : AddAction (Fin (k - 1) → ℤ) X) (hR : @ContinuousConstVAdd (Fin (k - 1) → ℤ) X _ R.toVAdd)
    (hexp : IsContinuumWiseExpansive k X)
    (hcomm : ∀ (m : Fin k → ℤ) (n : Fin (k - 1) → ℤ) (x : X),
      m +ᵥ (R.vadd n x) = R.vadd n (m +ᵥ x)) :
    @meanDim (k - 1) X _ R < ⊤ := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · rw [@meanDim_of_isEmpty (k - 1) X _ hEmpty R]; exact ENNReal.zero_lt_top
  · obtain ⟨twoc, hexp2⟩ := isContinuumWiseExpansive_iff.mp hexp
    let c : ℝ := twoc / 2
    have hexpc : IsContinuumWiseExpansiveWith k (2 * c) X :=
      isContinuumWiseExpansiveWith_two_mul_half hexp2
    obtain ⟨K, _, hW⟩ := exists_isClosed_cover_dynMesh_lt_coverOrd_le hk hexpc
    have hcontR (n : Fin (k - 1) → ℤ) : Continuous (fun x : X ↦ R.vadd n x) :=
      @continuous_const_vadd (Fin (k - 1) → ℤ) X _ R.toVAdd hR n
    obtain ⟨L₀, hind_prop⟩ := exists_commuting_l1Norm_diam_bound R hR hexpc hcomm
    let C₀ : ℝ := K * (((((k - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2) ^ (k - 1))
    have hmean_le : @meanDim (k - 1) X _ R ≤ ENNReal.ofReal C₀ := by
      rw [@meanDim_def (k - 1) X _ R]
      refine iSup₂_le fun 𝒰 ⟨h𝒰o, h𝒰c⟩ ↦ ?_
      obtain ⟨lam, hlam, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := X))
        (fun U : 𝒰 ↦ h𝒰o U.1 U.2) fun x _ ↦ by
          obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (h𝒰c ▸ Set.mem_univ x)
          exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩
      obtain ⟨m, _, hm_spec⟩ := prop_contexpansive_two hexpc hlam
      let degN (N : ℕ) : ℕ :=
        TopologicalSpace.coverDeg (@dynCoverJoin (k - 1) X R.toVAdd (Dynamics.intCube (k - 1) N) 𝒰)
      have hbound_N : ∀ N : ℕ, 1 ≤ N →
          (degN N : ℝ≥0∞) / ((2 * N + 1 : ℕ) ^ (k - 1) : ℝ≥0∞) ≤
            ENNReal.ofReal
              (K * (((m : ℝ) + ((k - 1 : ℕ) : ℝ) * (N : ℝ) * (L₀ : ℝ)) /
                (2 * (N : ℝ) + 1)) ^ (k - 1)) := fun N _ ↦ by
        let MN : ℕ := m + (k - 1) * N * L₀
        obtain ⟨𝒲, h𝒲c, h𝒲cov, h𝒲mesh, h𝒲ord⟩ := hW MN (by dsimp [MN]; omega)
        have hdeg_le : degN N ≤ TopologicalSpace.coverOrd 𝒲 := by
          refine @coverDeg_dynCoverJoin_le_coverOrd_of_connectedComponent (k - 1) X _ ‹_› hNe R hR
            (Dynamics.intCube (k - 1) N) (intCube_nonempty (k - 1) N)
            (fun _ hn ↦ neg_mem_intCube hn) 𝒰 h𝒰o h𝒰c lam
            (fun x ↦ let ⟨U, hU⟩ := hleb x (Set.mem_univ x); ⟨U.1, U.2, hU⟩)
            𝒲 h𝒲c h𝒲cov lam hlam le_rfl fun W hW x hx n hn ↦ ?_
          obtain ⟨C_sub, hC_coe⟩ := subcontinua_of_connectedComponentIn (h𝒲c W hW) hx
          have hC_mesh := (dynDistMaxDiam_lt_iff (intCube_nonempty k MN)).mp
            (dynDistMaxDiam_connectedComponentIn_lt (intCube_nonempty k MN) h𝒲mesh hW x)
          have hn_l1 : (∑ j : Fin (k - 1), (n j).natAbs) ≤ (k - 1) * N := by
            calc
              (∑ j : Fin (k - 1), (n j).natAbs) ≤ ∑ _j : Fin (k - 1), N :=
                Finset.sum_le_sum fun j _ ↦ by have hj := (Dynamics.mem_intCube_iff.mp hn) j; omega
              _ = (k - 1) * N := by simp
          let Cn : TopologicalSpace.Subcontinua X := subcontinuaMap (hcontR n) C_sub
          have hCn_lt : Metric.diam (Cn : Set X) < lam := hm_spec Cn fun v hv ↦ by
            dsimp only [Cn]; rw [coe_subcontinuaMap]
            exact hind_prop ((k - 1) * N) m C_sub n hn_l1
              (fun u hu ↦ by rw [hC_coe]; exact (hC_mesh u hu).le) v hv
          dsimp only [Cn] at hCn_lt; rwa [coe_subcontinuaMap, hC_coe] at hCn_lt
        have hdenom_pos : (0 : ℝ) < (((2 * N + 1 : ℕ) ^ (k - 1) : ℕ) : ℝ) := by positivity
        have hnum_le : (degN N : ℝ) ≤ K * ((m : ℝ) + ((k - 1 : ℕ) : ℝ) * (N : ℝ) * (L₀ : ℝ)) ^
            (k - 1) :=
          (show (degN N : ℝ) ≤ (TopologicalSpace.coverOrd 𝒲 : ℝ) by exact_mod_cast hdeg_le).trans
            (by simpa [MN, Nat.cast_add, Nat.cast_mul] using h𝒲ord)
        have hdiv_le : (degN N : ℝ) / (((2 * N + 1 : ℕ) ^ (k - 1) : ℕ) : ℝ) ≤
            K * (((m : ℝ) + ((k - 1 : ℕ) : ℝ) * (N : ℝ) * (L₀ : ℝ)) /
              (2 * (N : ℝ) + 1)) ^ (k - 1) := by
          rw [show (((2 * N + 1 : ℕ) ^ (k - 1) : ℕ) : ℝ) = (2 * (N : ℝ) + 1) ^ (k - 1) by
            push_cast; rfl, div_pow, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right hnum_le (by positivity)
        rw [show (degN N : ℝ≥0∞) / ((2 * N + 1 : ℕ) ^ (k - 1) : ℝ≥0∞) =
            ENNReal.ofReal ((degN N : ℝ) / (((2 * N + 1 : ℕ) ^ (k - 1) : ℕ) : ℝ)) by
          rw [ENNReal.ofReal_div_of_pos hdenom_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
            Nat.cast_pow]]
        exact ENNReal.ofReal_le_ofReal hdiv_le
      have htend_base :
          Tendsto
            (fun N : ℕ ↦ ((m : ℝ) + ((k - 1 : ℕ) : ℝ) * (N : ℝ) * (L₀ : ℝ)) / (2 * (N : ℝ) + 1))
            atTop (𝓝 ((((k - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2)) := by
        have h2N1 : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) + 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
        have h1 : Tendsto (fun N : ℕ ↦ (m : ℝ) / (2 * (N : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop h2N1
        have h2 : Tendsto (fun N : ℕ ↦ 1 - 1 / (2 * (N : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h2N1)
        rw [sub_zero] at h2
        have hcomb :
            Tendsto (fun N : ℕ ↦
                (m : ℝ) / (2 * (N : ℝ) + 1) +
                  ((((k - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2) * (1 - 1 / (2 * (N : ℝ) + 1)))
              atTop (𝓝 (0 + ((((k - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2) * 1)) :=
          h1.add (tendsto_const_nhds.mul h2)
        rw [zero_add, mul_one] at hcomb
        refine hcomb.congr fun N ↦ ?_
        have hpos : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hpos]; ring
      have htend_enn :
          Tendsto
            (fun N : ℕ ↦ ENNReal.ofReal
              (K * (((m : ℝ) + ((k - 1 : ℕ) : ℝ) * (N : ℝ) * (L₀ : ℝ)) /
                (2 * (N : ℝ) + 1)) ^ (k - 1)))
            atTop (𝓝 (ENNReal.ofReal C₀)) :=
        (ENNReal.continuous_ofReal.tendsto C₀).comp
          (tendsto_const_nhds.mul (htend_base.pow (k - 1)))
      rw [@meanDimCover_def (k - 1) X _ R]
      exact (Filter.liminf_le_liminf (Filter.eventually_atTop.mpr ⟨1, hbound_N⟩)).trans_eq
        htend_enn.liminf_eq
    exact hmean_le.trans_lt ENNReal.ofReal_lt_top

/-- **Meyerovitch–Tsukamoto theorem**: let $k \ge 1$. If $(X, \mathbb{Z}^k, T)$ is a continuous
expansive $\mathbb{Z}^k$-action on a compact metric space and $(X, \mathbb{Z}^{k - 1}, R)$ is a
continuous $\mathbb{Z}^{k - 1}$-action commuting with $T$, then $(X, \mathbb{Z}^{k - 1}, R)$ has
finite mean dimension. -/
theorem meanDim_lt_top_of_commute_isExpansive
    {k : ℕ} (hk : 1 ≤ k) {X : Type*} [MetricSpace X] [CompactSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (R : AddAction (Fin (k - 1) → ℤ) X) (hR : @ContinuousConstVAdd (Fin (k - 1) → ℤ) X _ R.toVAdd)
    (hexp : IsExpansive k X)
    (hcomm : ∀ (m : Fin k → ℤ) (n : Fin (k - 1) → ℤ) (x : X),
      m +ᵥ (R.vadd n x) = R.vadd n (m +ᵥ x)) :
    @meanDim (k - 1) X _ R < ⊤ :=
  meanDim_lt_top_of_commute_isContinuumWiseExpansive hk R hR hexp.isContinuumWiseExpansive hcomm

end CommutingActions

section NonVacuityWitnesses

/-- Joint intended-domain non-vacuity witness on the two-sided binary $\mathbb{Z}^2$-full shift
$X = (\mathbb{Z}^2 \to \mathrm{Bool})$ equipped with the product Cantor topology and a compatible
metric: $X$ is nontrivial, compact metric, admits the continuous expansive (hence continuum-wise
expansive) $\mathbb{Z}^2$-shift action, has uniformly bounded $1$-dimensional directional mean
dimensions, and gives finite mean dimension for the commuting restricted $\mathbb{Z}^1$-action. -/
theorem fullShift_bool_finTwo_continuumWiseExpansive_witness :
    let X := (Fin 2 → ℤ) → Bool
    ∃ (m : MetricSpace X)
      (_ : m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace)
      (T : AddAction (Fin 2 → ℤ) X)
      (_ : @ContinuousConstVAdd (Fin 2 → ℤ) X m.toUniformSpace.toTopologicalSpace T.toVAdd),
      (∀ n x u, T.vadd n x u = x (u + n)) ∧ Nontrivial X ∧
      @IsExpansive 2 X m T ∧ @IsContinuumWiseExpansive 2 X m T ∧
      (∃ B : ℝ≥0, ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
        Module.finrank ℝ V = 1 → @directionalMeanDim 2 X m T _ V ≤ B) ∧
      @meanDim 1 X m.toUniformSpace.toTopologicalSpace (@restrictCoordHyperplane 2 X T 0) < ⊤ := by
  let X := (Fin 2 → ℤ) → Bool
  let mBool : MetricSpace Bool := MetricSpace.ofDistTopology
    (fun a b : Bool ↦ if a = b then (0 : ℝ) else 1) (fun _ ↦ by simp)
    (fun a b ↦ by by_cases h : a = b <;> simp [h, eq_comm])
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> norm_num)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ by
        by_cases hxy : x = y
        · rwa [← hxy]
        · simp only [hxy, ↓reduceIte] at hy; linarith⟩,
      fun _ ↦ isOpen_discrete s⟩)
    (fun {a b} h ↦ by by_contra hne; simp [hne] at h)
  let enc : Encodable (Fin 2 → ℤ) := Encodable.ofCountable (Fin 2 → ℤ)
  let mX : MetricSpace X := @PiCountable.metricSpace (Fin 2 → ℤ) enc (fun _ ↦ Bool) fun _ ↦ mBool
  have hmX_top : mX.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace := rfl
  have hcompX : @CompactSpace X mX.toUniformSpace.toTopologicalSpace := hmX_top ▸ inferInstance
  let T : AddAction (Fin 2 → ℤ) X :=
    { vadd := fun n x u ↦ x (u + n)
      zero_vadd := fun x ↦ funext fun u ↦ congrArg x (add_zero u)
      add_vadd := fun m n x ↦ funext fun u ↦ congrArg x (by abel) }
  have hT_cont :
      @ContinuousConstVAdd (Fin 2 → ℤ) X mX.toUniformSpace.toTopologicalSpace T.toVAdd :=
    @ContinuousConstVAdd.mk (Fin 2 → ℤ) X mX.toUniformSpace.toTopologicalSpace T.toVAdd fun n ↦ by
      rw [hmX_top]; exact continuous_pi fun u ↦ continuous_apply (u + n)
  let p₀ : ℝ := (2 : ℝ)⁻¹ ^ (@Encodable.encode (Fin 2 → ℤ) enc 0)
  have hp₀_pos : 0 < p₀ := by dsimp [p₀]; positivity
  have hexp_with : @IsExpansiveWith 2 (p₀ / 2) X mX T := by
    refine (@isExpansiveWith_iff 2 (p₀ / 2) X mX T).mpr ⟨half_pos hp₀_pos, fun x y hxy ↦ ?_⟩
    have ⟨m, hm⟩ : ∃ m : Fin 2 → ℤ, x m ≠ y m := by
      by_contra h; push Not at h; exact hxy (funext h)
    refine ⟨m, ?_⟩
    have hcoord_ne : T.vadd m x 0 ≠ T.vadd m y 0 := by change x (0 + m) ≠ y (0 + m); rwa [zero_add]
    have hdist0 : @dist Bool mBool.toDist (T.vadd m x 0) (T.vadd m y 0) = 1 := by
      change (if T.vadd m x 0 = T.vadd m y 0 then (0 : ℝ) else 1) = 1; simp [hcoord_ne]
    have hmin_le := @PiCountable.min_dist_le_dist_pi (Fin 2 → ℤ) enc (fun _ ↦ Bool)
      (fun _ ↦ mBool.toPseudoMetricSpace) (T.vadd m x) (T.vadd m y) 0
    rw [hdist0, min_eq_left (pow_le_one₀ (by positivity) (by norm_num))] at hmin_le
    exact (half_lt_self hp₀_pos).trans_le hmin_le
  have hexp : @IsExpansive 2 X mX T := ⟨p₀ / 2, hexp_with⟩
  have hcw : @IsContinuumWiseExpansive 2 X mX T :=
    @IsExpansive.isContinuumWiseExpansive 2 X mX T hT_cont hexp
  have hnontriv : Nontrivial X :=
    ⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 0)⟩⟩
  have hR_cont := @continuousConstVAdd_restrictCoordHyperplane 2 X
    mX.toUniformSpace.toTopologicalSpace T hT_cont 0
  exact ⟨mX, hmX_top, T, hT_cont, fun _ _ _ ↦ rfl, hnontriv, hexp, hcw,
    @uniform_bound_directionalMeanDim_of_isContinuumWiseExpansive 2 (by omega) X mX hcompX
      T hT_cont hcw,
    @meanDim_lt_top_of_commute_isContinuumWiseExpansive 2 (by omega) X mX hcompX T hT_cont
      (@restrictCoordHyperplane 2 X T 0) hR_cont hcw fun m n x ↦
        funext fun u ↦ congrArg x (add_right_comm u m (coordHyperplaneIncl 0 n))⟩

/-- Arnold's cat map additive automorphism `(u, v) ↦ (2 • u + v, u + v)` on the $2$-torus
`AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`, with inverse `(u, v) ↦ (u - v, -u + 2 • v)`. -/
def catMapEquiv :
    (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ≃+ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) where
  toFun z := (2 • z.1 + z.2, z.1 + z.2)
  invFun z := (z.1 - z.2, -z.1 + 2 • z.2)
  left_inv z := by ext <;> dsimp <;> abel
  right_inv z := by ext <;> dsimp <;> abel
  map_add' z w := by ext <;> dsimp <;> abel

/-- Evaluation formula for `catMapEquiv`. -/
@[simp]
theorem catMapEquiv_apply (z : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :
    catMapEquiv z = (2 • z.1 + z.2, z.1 + z.2) := rfl

/-- Evaluation formula for `catMapEquiv.symm`. -/
@[simp]
theorem catMapEquiv_symm_apply (z : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :
    catMapEquiv.symm z = (z.1 - z.2, -z.1 + 2 • z.2) := rfl

private lemma unitAddCircle_exists_lift (u : AddCircle (1 : ℝ)) :
    ∃ r : ℝ, (r : AddCircle (1 : ℝ)) = u ∧ |r| = ‖u‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
  refine ⟨x - round x, ?_, UnitAddCircle.norm_eq.symm⟩
  have hround : ((round x : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨round x, by simp⟩
  change ((x - round x : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ))
  rw [AddCircle.coe_sub, hround, sub_zero]

private lemma unitAddCircle_eq_zero_of_coe_eq_zero {w : ℝ}
    (hw0 : (w : AddCircle (1 : ℝ)) = 0) (hw_lt : |w| < 1) : w = 0 := by
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hw0
  have hkw : (k : ℝ) = w := by simpa using hk
  obtain ⟨h1, h2⟩ := abs_lt.mp (show |(k : ℝ)| < 1 from hkw ▸ hw_lt)
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast h1
  have hk2 : k < (1 : ℤ) := by exact_mod_cast h2
  have hk0 : k = 0 := by omega
  simpa [hk0] using hkw.symm

private lemma continuous_pow_perm_of_addEquiv {Y : Type*} [TopologicalSpace Y] [AddGroup Y]
    {g : Y ≃+ Y} (hg : Continuous g) : ∀ m : ℕ, Continuous (g.toEquiv ^ m)
  | 0 => continuous_id
  | m + 1 => by
      have heq : ⇑(g.toEquiv ^ (m + 1)) = g ∘ ⇑(g.toEquiv ^ m) := by
        ext y; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
      rw [heq]; exact hg.comp (continuous_pow_perm_of_addEquiv hg m)

private lemma map_sub_pow_perm_of_addEquiv {Y : Type*} [AddGroup Y] (g : Y ≃+ Y) :
    ∀ (m : ℕ) (x y : Y), (g.toEquiv ^ m) (x - y) = (g.toEquiv ^ m) x - (g.toEquiv ^ m) y
  | 0, _, _ => rfl
  | m + 1, x, y => by
      simp only [pow_succ', Equiv.Perm.mul_apply, map_sub_pow_perm_of_addEquiv g m x y]
      exact map_sub g _ _

/-- Connected-space and nondegenerate-subcontinuum witness on the $2$-torus
`X = AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`: the continuous $\mathbb{Z}^1$-action induced by
Arnold's cat map `catMapEquiv` acts on a compact connected metric space possessing nondegenerate
subcontinua, is expansive (with constant $1/10$) and hence continuum-wise expansive, and satisfies
both `HasFiniteCoveringDim X` and uniform directional mean dimension boundedness. -/
theorem catMap_torus_continuumWiseExpansive_witness :
    let X := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
    ∃ (T : AddAction (Fin 1 → ℤ) X)
      (_ : @ContinuousConstVAdd (Fin 1 → ℤ) X _ T.toVAdd),
      (∀ (n : Fin 1 → ℤ) (z : X), T.vadd n z = (catMapEquiv.toEquiv ^ (n 0)) z) ∧
      CompactSpace X ∧ ConnectedSpace X ∧
      (∃ A : TopologicalSpace.Subcontinua X, (A : Set X).Nontrivial) ∧
      @IsExpansive 1 X _ T ∧ @IsContinuumWiseExpansive 1 X _ T ∧
      HasFiniteCoveringDim X ∧
      (∃ B : ℝ≥0, ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin 1)),
        Module.finrank ℝ V = 0 → @directionalMeanDim 1 X _ T _ V ≤ B) := by
  let X := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let σ : Equiv.Perm X := catMapEquiv.toEquiv
  let T : AddAction (Fin 1 → ℤ) X :=
    { vadd := fun n z ↦ (σ ^ (n 0)) z
      zero_vadd := fun _ ↦ rfl
      add_vadd := fun m n z ↦ by
        change (σ ^ (m 0 + n 0)) z = (σ ^ m 0) ((σ ^ n 0) z)
        rw [zpow_add, Equiv.Perm.mul_apply] }
  have he_cont : Continuous catMapEquiv :=
    ((continuous_fst.nsmul 2).add continuous_snd).prodMk (continuous_fst.add continuous_snd)
  have he_symm_cont : Continuous catMapEquiv.symm :=
    (continuous_fst.sub continuous_snd).prodMk
      (continuous_fst.neg.add (continuous_snd.nsmul 2))
  have hT_cont : @ContinuousConstVAdd (Fin 1 → ℤ) X _ T.toVAdd :=
    @ContinuousConstVAdd.mk (Fin 1 → ℤ) X _ T.toVAdd fun n ↦ by
      change Continuous ⇑(σ ^ (n 0))
      cases n 0 with
      | ofNat m => exact continuous_pow_perm_of_addEquiv he_cont m
      | negSucc m =>
          change Continuous ⇑((σ ^ (m + 1))⁻¹)
          rw [← inv_pow]
          exact continuous_pow_perm_of_addEquiv he_symm_cont (m + 1)
  have hmap_sub : ∀ (m : ℤ) (x y : X), (σ ^ m) (x - y) = (σ ^ m) x - (σ ^ m) y := by
    intro m x y
    cases m with
    | ofNat k => exact map_sub_pow_perm_of_addEquiv catMapEquiv k x y
    | negSucc k =>
        change ((σ ^ (k + 1))⁻¹) (x - y) = ((σ ^ (k + 1))⁻¹) x - ((σ ^ (k + 1))⁻¹) y
        rw [← inv_pow]
        exact map_sub_pow_perm_of_addEquiv catMapEquiv.symm (k + 1) x y
  have hhalf_ne : (((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    have h12 := unitAddCircle_eq_zero_of_coe_eq_zero h0 (by norm_num); norm_num at h12
  have hsubcont : ∃ A : TopologicalSpace.Subcontinua X, (A : Set X).Nontrivial :=
    ⟨TopologicalSpace.Subcontinua.ofIsContinuum
      ⟨Set.univ_nonempty, isCompact_univ, isConnected_univ⟩,
      (0, 0), Set.mem_univ _, ((((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)), 0), Set.mem_univ _,
      fun h ↦ hhalf_ne (congrArg Prod.fst h).symm⟩
  have hexp_with : @IsExpansiveWith 1 (1 / 10) X _ T := by
    refine (@isExpansiveWith_iff 1 (1 / 10) X _ T).mpr ⟨by norm_num, fun x y hxy ↦ ?_⟩
    by_contra hle; push Not at hle
    let z : X := x - y
    have hz_ne : z ≠ 0 := sub_ne_zero.mpr hxy
    have hz_norm (m : ℤ) : ‖((σ ^ m) z).1‖ ≤ 1 / 10 ∧ ‖((σ ^ m) z).2‖ ≤ 1 / 10 := by
      have hd : dist ((σ ^ m) x) ((σ ^ m) y) ≤ 1 / 10 := hle (fun _ ↦ m)
      rw [dist_eq_norm, ← hmap_sub m x y, Prod.norm_def] at hd
      exact max_le_iff.mp hd
    choose r hr_coe hr_abs using fun m : ℤ ↦ unitAddCircle_exists_lift ((σ ^ m) z).1
    choose s hs_coe hs_abs using fun m : ℤ ↦ unitAddCircle_exists_lift ((σ ^ m) z).2
    have hr_le (m : ℤ) : |r m| ≤ 1 / 10 := (hr_abs m).trans_le (hz_norm m).1
    have hs_le (m : ℤ) : |s m| ≤ 1 / 10 := (hs_abs m).trans_le (hz_norm m).2
    have hstep (m : ℤ) : (σ ^ (m + 1)) z = catMapEquiv ((σ ^ m) z) := by
      rw [add_comm m 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]; rfl
    have hrec_r (m : ℤ) : r (m + 1) = 2 * r m + s m := by
      have h0 : ((2 * r m + s m - r (m + 1) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_sub, AddCircle.coe_add, two_mul, AddCircle.coe_add,
          hr_coe m, hs_coe m, hr_coe (m + 1), hstep m, catMapEquiv_apply, two_nsmul, sub_self]
      have habs : |2 * r m + s m - r (m + 1)| < 1 := by
        have h1 : |2 * r m + s m - r (m + 1)| ≤ 2 * |r m| + |s m| + |r (m + 1)| := by
          calc
            |2 * r m + s m - r (m + 1)| ≤ |2 * r m + s m| + |r (m + 1)| := abs_sub _ _
            _ ≤ |2 * r m| + |s m| + |r (m + 1)| := add_le_add (abs_add_le _ _) le_rfl
            _ = 2 * |r m| + |s m| + |r (m + 1)| := by rw [abs_mul, abs_of_pos zero_lt_two]
        linarith [hr_le m, hs_le m, hr_le (m + 1)]
      linarith [unitAddCircle_eq_zero_of_coe_eq_zero h0 habs]
    have hrec_s (m : ℤ) : s (m + 1) = r m + s m := by
      have h0 : ((r m + s m - s (m + 1) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_sub, AddCircle.coe_add, hr_coe m, hs_coe m, hs_coe (m + 1),
          hstep m, catMapEquiv_apply, sub_self]
      have habs : |r m + s m - s (m + 1)| < 1 := by
        have h1 := (abs_sub (r m + s m) (s (m + 1))).trans (add_le_add (abs_add_le _ _) le_rfl)
        linarith [hr_le m, hs_le m, hs_le (m + 1)]
      linarith [unitAddCircle_eq_zero_of_coe_eq_zero h0 habs]
    have hthree (m : ℤ) : 3 * r m = r (m + 1) + r (m - 1) := by
      have hrm := hrec_r (m - 1); have hsm := hrec_s (m - 1)
      rw [sub_add_cancel] at hrm hsm; linarith [hrec_r m]
    have hbdd : BddAbove (Set.range fun m : ℤ ↦ |r m|) :=
      ⟨1 / 10, by rintro _ ⟨m, rfl⟩; exact hr_le m⟩
    let M : ℝ := ⨆ m : ℤ, |r m|
    have hM_nonneg : 0 ≤ M := (abs_nonneg (r 0)).trans (le_ciSup hbdd 0)
    have hM_le : M ≤ (2 / 3) * M := ciSup_le fun m ↦ by
      have h3 : 3 * |r m| ≤ |r (m + 1)| + |r (m - 1)| := by
        calc
          3 * |r m| = |3 * r m| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          _ = |r (m + 1) + r (m - 1)| := by rw [hthree m]
          _ ≤ |r (m + 1)| + |r (m - 1)| := abs_add_le _ _
      linarith [le_ciSup hbdd (m + 1), le_ciSup hbdd (m - 1)]
    have hr0 : r 0 = 0 := abs_eq_zero.mp (le_antisymm ((le_ciSup hbdd 0).trans (by linarith))
      (abs_nonneg _))
    have hr1 : r 1 = 0 := abs_eq_zero.mp (le_antisymm ((le_ciSup hbdd 1).trans (by linarith))
      (abs_nonneg _))
    have hs0 : s 0 = 0 := by have h := hrec_r 0; norm_num [hr0, hr1] at h; linarith
    have hz0 : z = 0 := by
      ext
      · rw [show z.1 = ((σ ^ (0 : ℤ)) z).1 from rfl, ← hr_coe 0, hr0, AddCircle.coe_zero]; rfl
      · rw [show z.2 = ((σ ^ (0 : ℤ)) z).2 from rfl, ← hs_coe 0, hs0, AddCircle.coe_zero]; rfl
    exact hz_ne hz0
  have hexp : @IsExpansive 1 X _ T := ⟨1 / 10, hexp_with⟩
  have hcw : @IsContinuumWiseExpansive 1 X _ T :=
    @IsExpansive.isContinuumWiseExpansive 1 X _ T hT_cont hexp
  exact ⟨T, hT_cont, fun _ _ ↦ rfl, inferInstance, inferInstance, hsubcont, hexp, hcw,
    @hasFiniteCoveringDim_of_isContinuumWiseExpansive_one X _ inferInstance T hT_cont hcw,
    @uniform_bound_directionalMeanDim_of_isContinuumWiseExpansive 1 le_rfl X _ inferInstance
      T hT_cont hcw⟩

end NonVacuityWitnesses

end Papers.arxiv_2108_06308
