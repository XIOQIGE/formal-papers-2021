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

public import Papers.arxiv_2108_06308.ContinuumDiameter

/-!
# Clopen Disjointification and Polynomially Bounded Closed Covers

Finite closed-cover refinement by clopen component neighbourhoods and construction of finite
closed covers of polynomially bounded order $O(N^{k - 1})$ from Section 4 of
Donoso–Jin–Maass–Qiao (`arXiv:2108.06308v2`):

1. **Clopen disjointification of closed covers**:
   `exists_isClosed_refinement_mesh_lt_of_connectedComponent` refines any finite closed cover
   $\mathcal{V}$ whose connected components have diameter $< r$ into a finite closed cover
   $\mathcal{W}$ of mesh $< r$ and order $\mathrm{ord}(\mathcal{W}) \le \mathrm{ord}(\mathcal{V})$
   by approximating each connected component inside $V \in \mathcal{V}$ with a small clopen set
   and disjointifying finite subcovers;
   `coverDeg_dynCoverJoin_le_coverOrd_of_connectedComponent` packages the resulting cover-degree
   bound $\mathcal{D}(\bigvee_{n \in \Omega} T^n \alpha) \le \mathrm{ord}(\mathcal{W})$ against
   any open cover $\alpha$ via its Lebesgue number.
2. **Polynomially bounded finite closed covers**:
   `exists_isClosed_cover_dynMesh_lt_coverOrd_le` constructs for any continuum-wise expansive
   $\mathbb{Z}^k$-action ($k \ge 1$) with expansivity constant $2c > 0$ a constant $K > 0$ and
   finite closed covers $\mathcal{W}_N$ ($N \ge 1$) of $d_{[-N, N]^k}^T$-mesh $< 2c$ and order
   $\mathrm{ord}(\mathcal{W}_N) \le K N^{k - 1}$, combining boundary open-cover joins, order arcs,
   the intermediate value theorem, and `prop_contexpansive_one`.

## Main declarations

- `Papers.arxiv_2108_06308.exists_isClosed_refinement_mesh_lt_of_connectedComponent`: finite
  closed cover refinement of mesh $< r$ and nonincreasing `coverOrd` from connected-component
  diameter bounds.
- `Papers.arxiv_2108_06308.coverDeg_dynCoverJoin_le_coverOrd_of_connectedComponent`: bound on
  `coverDeg (dynCoverJoin Ω α)` by `coverOrd 𝒲` when connected components of `W ∈ 𝒲` have small
  `Ω`-translates.
- `Papers.arxiv_2108_06308.exists_isClosed_cover_dynMesh_lt_coverOrd_le`: existence of finite
  closed covers $\mathcal{W}_N$ of $d_{[-N, N]^k}^T$-mesh $< 2c$ and order $\le K N^{k - 1}$.

## Implementation notes

- When assembling a finite closed cover $\mathcal{W} \in \mathrm{Finset}(\mathrm{Set}\,X)$ from
  pairwise disjoint clopen pieces $W_j^V \subseteq V$ ($V \in \mathcal{V}$), distinct members of
  $\mathcal{V}$ sharing an identical clopen piece are deduplicated in `Finset (Set X)`, yielding
  `TopologicalSpace.coverOrd 𝒲 ≤ TopologicalSpace.coverOrd 𝒱`, which suffices for all degree and
  width-dimension upper bounds.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.06308v2`, Section 4,
lines 335–360):

- Lemma 4.4, Claim 2 (lines 348–351) and cover-refinement step in the proof of
  Theorem 1.2 (lines 356–358):
  `exists_isClosed_refinement_mesh_lt_of_connectedComponent`,
  `coverDeg_dynCoverJoin_le_coverOrd_of_connectedComponent`.
- Lemma 4.4 (lines 335–353):
  `exists_isClosed_cover_dynMesh_lt_coverOrd_le`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal Pointwise unitInterval

namespace Papers.arxiv_2108_06308

section ClopenDisjointification

/-- Finite closed-cover refinement via clopen connected-component approximation and
disjointification: if `𝒱` is a finite closed cover of a compact metric space `X` such that every
connected component `connectedComponentIn V x` (`V ∈ 𝒱`, `x ∈ V`) has diameter `< r` (`r > 0`),
then `𝒱` admits a finite closed refinement `𝒲` covering `X` with `Metric.coverMesh 𝒲 < r` and
`TopologicalSpace.coverOrd 𝒲 ≤ TopologicalSpace.coverOrd 𝒱`. -/
theorem exists_isClosed_refinement_mesh_lt_of_connectedComponent
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {𝒱 : Finset (Set X)} (h𝒱c : ∀ V ∈ 𝒱, IsClosed V) (h𝒱cov : (⋃ V ∈ 𝒱, V) = Set.univ)
    {r : ℝ} (hr : 0 < r)
    (hdiam : ∀ V ∈ 𝒱, ∀ x ∈ V, Metric.diam (connectedComponentIn V x) < r) :
    ∃ 𝒲 : Finset (Set X),
      (∀ W ∈ 𝒲, IsClosed W) ∧ (⋃ W ∈ 𝒲, W) = Set.univ ∧
        TopologicalSpace.Refines 𝒲 𝒱 ∧
        PaperLib.Metric.coverMesh 𝒲 < r ∧
        TopologicalSpace.coverOrd 𝒲 ≤ TopologicalSpace.coverOrd 𝒱 := by
  classical
  have hpiece : ∀ V : 𝒱, ∃ (m : ℕ) (W : Fin m → Set X),
      (∀ j, IsClosed (W j)) ∧ (∀ j, W j ⊆ V.1) ∧ (∀ j, Metric.diam (W j) < r) ∧
      Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧ (⋃ j, W j) = V.1 := fun V ↦ by
    have hV_cl : IsClosed V.1 := h𝒱c V.1 V.2
    have : CompactSpace V.1 := isCompact_iff_compactSpace.mp hV_cl.isCompact
    have hpt : ∀ x : V.1, ∃ F : Set V.1,
        IsClopen F ∧ x ∈ F ∧ Metric.diam ((Subtype.val : V.1 → X) '' F) < r := fun x ↦ by
      let C : Set V.1 := connectedComponent x
      have hC_diam : Metric.diam C < r := by
        rw [← isometry_subtype_coe.diam_image C, ← connectedComponentIn_eq_image x.2]
        exact hdiam V.1 V.2 x.1 x.2
      let δ : ℝ := (r - Metric.diam C) / 3
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      obtain ⟨F, hF_clopen, hF_anti, hF_iInter⟩ :=
        TopologicalSpace.exists_antitone_isClopen_iInter_eq_connectedComponent x
      let U : Set V.1 := {y : V.1 | Metric.infDist y C < δ}
      have hU_open : IsOpen U := isOpen_lt (Metric.continuous_infDist_pt C) continuous_const
      have hCU : C ⊆ U := fun y hyC ↦ by
        change Metric.infDist y C < δ; rwa [Metric.infDist_zero_of_mem hyC]
      have hdisj : Disjoint (Set.univ : Set V.1) (⋂ n : ℕ, F n ∩ Uᶜ) :=
        Set.disjoint_left.mpr fun y _ hy ↦ by
          have hy_F : y ∈ ⋂ n, F n := Set.mem_iInter.mpr fun n ↦ (Set.mem_iInter.mp hy n).1
          have hy_Uc : y ∈ Uᶜ := (Set.mem_iInter.mp hy 0).2
          rw [hF_iInter] at hy_F
          exact hy_Uc (hCU hy_F)
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed
        (fun n ↦ F n ∩ Uᶜ) (fun n ↦ (hF_clopen n).isClosed.inter hU_open.isClosed_compl) hdisj
      let n₀ : ℕ := t.sup id
      have hFn₀_sub : F n₀ ⊆ U := fun y hy ↦ by
        by_contra hyU
        exact Set.disjoint_left.mp ht (Set.mem_univ y)
          (Set.mem_iInter₂.mpr fun n hn ↦ ⟨hF_anti (Finset.le_sup (f := id) hn) hy, hyU⟩)
      have hC_ne : C.Nonempty := ⟨x, mem_connectedComponent⟩
      have hFn₀_diam : Metric.diam (F n₀) < r := by
        have hle : Metric.diam (F n₀) ≤ Metric.diam C + 2 * δ := by
          refine Metric.diam_le_of_forall_dist_le
            (add_nonneg Metric.diam_nonneg (mul_nonneg zero_le_two hδ_pos.le))
            fun y hy z hz ↦ ?_
          obtain ⟨c₁, hc₁, hyc₁⟩ := (Metric.infDist_lt_iff hC_ne).mp (hFn₀_sub hy)
          obtain ⟨c₂, hc₂, hzc₂⟩ := (Metric.infDist_lt_iff hC_ne).mp (hFn₀_sub hz)
          have hc₁₂ : dist c₁ c₂ ≤ Metric.diam C :=
            Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _)) hc₁ hc₂
          calc
            dist y z ≤ dist y c₁ + dist c₁ c₂ + dist c₂ z := dist_triangle4 y c₁ c₂ z
            _ = dist y c₁ + dist c₁ c₂ + dist z c₂ := by rw [dist_comm c₂ z]
            _ ≤ δ + Metric.diam C + δ := add_le_add (add_le_add hyc₁.le hc₁₂) hzc₂.le
            _ = Metric.diam C + 2 * δ := by ring
        have hlt_r : Metric.diam C + 2 * δ < r := by dsimp [δ]; linarith
        exact hle.trans_lt hlt_r
      refine ⟨F n₀, hF_clopen n₀, ?_, by rwa [isometry_subtype_coe.diam_image (F n₀)]⟩
      have hx_in : x ∈ ⋂ n, F n := hF_iInter.symm ▸ mem_connectedComponent
      exact Set.mem_iInter.mp hx_in n₀
    choose Fx hFx_clopen hxFx hFx_diam using hpt
    obtain ⟨tV, htV⟩ := isCompact_univ.elim_finite_subcover Fx
      (fun x ↦ (hFx_clopen x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxFx x⟩)
    let m : ℕ := tV.card
    let e : Fin m ≃ tV := tV.equivFin.symm
    let G : Fin m → Set V.1 := fun j ↦ Fx (e j).1
    let W' : Fin m → Set V.1 := fun j ↦ G j \ ⋃ l ∈ Finset.univ.filter (· < j), G l
    let W : Fin m → Set X := fun j ↦ (Subtype.val : V.1 → X) '' W' j
    refine ⟨m, W, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · exact (hV_cl.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).mp
        ((hFx_clopen (e j).1).isClosed.sdiff
          (isOpen_biUnion fun l _ ↦ (hFx_clopen (e l).1).isOpen))
    · rintro _ ⟨y, -, rfl⟩; exact y.2
    · exact (Metric.diam_mono (Set.image_mono Set.sdiff_subset)
        (isCompact_univ.isBounded.subset (subset_univ _))).trans_lt (hFx_diam (e j).1)
    · refine Set.disjoint_left.mpr ?_
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      have heq : b = a := Subtype.ext hab
      subst heq
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hb.2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩, ha.1⟩)
      · exact ha.2 (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩, hb.1⟩)
    · refine Set.Subset.antisymm (Set.iUnion_subset fun j ↦ by rintro _ ⟨y, -, rfl⟩; exact y.2)
        fun x hxV ↦ ?_
      obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.mp (htV (Set.mem_univ (⟨x, hxV⟩ : V.1)))
      let S : Finset (Fin m) := Finset.univ.filter fun l ↦ (⟨x, hxV⟩ : V.1) ∈ G l
      have hSne : S.Nonempty :=
        ⟨e.symm ⟨u, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [G] using hxu⟩⟩
      let jmin : Fin m := S.min' hSne
      have hjmin_mem : (⟨x, hxV⟩ : V.1) ∈ G jmin := (Finset.mem_filter.mp (S.min'_mem hSne)).2
      exact Set.mem_iUnion.mpr ⟨jmin, ⟨⟨x, hxV⟩, ⟨hjmin_mem, fun hmem ↦ by
        obtain ⟨l, hl, hlG⟩ := Set.mem_iUnion₂.mp hmem
        exact (Finset.min'_le S l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlG⟩)).not_gt
          (Finset.mem_filter.mp hl).2⟩, rfl⟩⟩
  choose m W hW_cl hW_sub hW_diam hW_disj hW_cov using hpiece
  let 𝒲 : Finset (Set X) :=
    𝒱.attach.biUnion fun V ↦ (Finset.univ : Finset (Fin (m V))).image (W V)
  refine ⟨𝒲, fun U hU ↦ ?_, Set.eq_univ_of_forall fun x ↦ ?_, fun U hU ↦ ?_,
    (PaperLib.Metric.coverMesh_lt_iff hr).mpr fun U hU ↦ ?_,
    TopologicalSpace.coverOrd_le_iff.mpr fun x ↦ ?_⟩
  · obtain ⟨V, _, hUV⟩ := Finset.mem_biUnion.mp hU
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hUV
    exact hW_cl V j
  · obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp (h𝒱cov ▸ Set.mem_univ x)
    have hx_union : x ∈ ⋃ j, W ⟨V, hV⟩ j := (hW_cov ⟨V, hV⟩).symm ▸ hxV
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx_union
    exact Set.mem_iUnion₂.mpr ⟨W ⟨V, hV⟩ j,
      Finset.mem_biUnion.mpr ⟨⟨V, hV⟩, Finset.mem_attach _ _,
        Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩, hxj⟩
  · obtain ⟨V, _, hUV⟩ := Finset.mem_biUnion.mp hU
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hUV
    exact ⟨V.1, V.2, hW_sub V j⟩
  · obtain ⟨V, _, hUV⟩ := Finset.mem_biUnion.mp hU
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hUV
    exact hW_diam V j
  · have hex_j : ∀ V : {V : Set X // V ∈ 𝒱 ∧ x ∈ V},
        ∃ j : Fin (m ⟨V.1, V.2.1⟩), x ∈ W ⟨V.1, V.2.1⟩ j := fun V ↦
      Set.mem_iUnion.mp ((hW_cov ⟨V.1, V.2.1⟩).symm ▸ V.2.2)
    let S𝒱 : Set (Set X) := {V : Set X | V ∈ 𝒱 ∧ x ∈ V}
    have hfin_V : S𝒱.Finite := 𝒱.finite_toSet.subset fun _ h ↦ h.1
    let g' : Set X → Set X := fun V ↦
      if h : V ∈ S𝒱 then W ⟨V, h.1⟩ (Classical.choose (hex_j ⟨V, h⟩)) else ∅
    have hsub_sets : {U : Set X | U ∈ 𝒲 ∧ x ∈ U} ⊆ g' '' S𝒱 := by
      rintro U ⟨hU𝒲, hxU⟩
      obtain ⟨V, _, hUV⟩ := Finset.mem_biUnion.mp hU𝒲
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hUV
      have hVmem : V.1 ∈ S𝒱 := ⟨V.2, hW_sub V j hxU⟩
      have hj_eq : j = Classical.choose (hex_j ⟨V.1, hVmem⟩) := by
        by_contra hne
        exact Set.disjoint_left.mp (hW_disj V hne) hxU
          (Classical.choose_spec (hex_j ⟨V.1, hVmem⟩))
      refine ⟨V.1, hVmem, ?_⟩
      simp only [g', hVmem, ↓reduceDIte, ← hj_eq]
    exact (Set.ncard_le_ncard hsub_sets (hfin_V.image g')).trans
      ((Set.ncard_image_le hfin_V).trans (TopologicalSpace.coverOrd_le_iff.mp le_rfl x))

/-- Cover-degree comparison via clopen disjointification on `dynMetricSpace hΩ`: if `Ω ⊆ ℤ^d` is
nonempty and symmetric, `α` is a finite open cover of `X` with Lebesgue number `lam`, and `𝒲` is
a finite closed cover of `X` whose connected components have all `Ω`-translates of diameter
`< ε` (`0 < ε ≤ lam`), then `TopologicalSpace.coverDeg (dynCoverJoin Ω α) ≤
TopologicalSpace.coverOrd 𝒲`. -/
theorem coverDeg_dynCoverJoin_le_coverOrd_of_connectedComponent
    {d : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [AddAction (Fin d → ℤ) X] [ContinuousConstVAdd (Fin d → ℤ) X]
    {Ω : Finset (Fin d → ℤ)} (hΩ : Ω.Nonempty) (hSymm : ∀ n ∈ Ω, -n ∈ Ω)
    {α : Finset (Set X)} (hαo : ∀ U ∈ α, IsOpen U) (hαc : (⋃ U ∈ α, U) = Set.univ)
    {lam : ℝ} (hleb : ∀ x : X, ∃ U ∈ α, Metric.ball x lam ⊆ U)
    {𝒲 : Finset (Set X)} (h𝒲c : ∀ W ∈ 𝒲, IsClosed W) (h𝒲cov : (⋃ W ∈ 𝒲, W) = Set.univ)
    {ε : ℝ} (hε : 0 < ε) (hε_lam : ε ≤ lam)
    (hcomp : ∀ W ∈ 𝒲, ∀ x ∈ W,
      ∀ n ∈ Ω, Metric.diam ((n +ᵥ ·) '' connectedComponentIn W x) < ε) :
    TopologicalSpace.coverDeg (dynCoverJoin Ω α) ≤ TopologicalSpace.coverOrd 𝒲 := by
  have hcomp_diam : ∀ W ∈ 𝒲, ∀ x ∈ W,
      @Metric.diam X (dynMetricSpace hΩ).toPseudoMetricSpace (connectedComponentIn W x) < ε :=
    fun W hW x hx ↦ by
      rw [← dynDistMaxDiam_eq_diam_dynMetricSpace hΩ, dynDistMaxDiam_lt_iff hΩ]
      exact hcomp W hW x hx
  obtain ⟨𝒞', h𝒞'c, h𝒞'cov, _, h𝒞'mesh, h𝒞'ord⟩ :=
    @exists_isClosed_refinement_mesh_lt_of_connectedComponent X
      (dynMetricSpace hΩ) ‹_› 𝒲 h𝒲c h𝒲cov ε hε hcomp_diam
  have h𝒞'mesh_lam :
      @PaperLib.Metric.coverMesh X (dynMetricSpace hΩ).toPseudoMetricSpace 𝒞' < lam :=
    h𝒞'mesh.trans_le hε_lam
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨U₀, hU₀, -⟩ := Set.mem_iUnion₂.mp (hαc ▸ Set.mem_univ x₀)
  have h𝒞'ref : TopologicalSpace.Refines 𝒞' (dynCoverJoin Ω α) := fun F hF ↦ by
    have hF_diam : @Metric.diam X (dynMetricSpace hΩ).toPseudoMetricSpace F < lam :=
      (@PaperLib.Metric.diam_le_coverMesh X (dynMetricSpace hΩ).toPseudoMetricSpace 𝒞' F
        hF).trans_lt h𝒞'mesh_lam
    rcases F.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀F⟩
    · refine ⟨⋂ n : Ω, (n.1 +ᵥ ·) '' U₀,
        mem_dynCoverJoin_iff.mpr ⟨fun _ ↦ U₀, fun _ ↦ hU₀, rfl⟩, Set.empty_subset _⟩
    · choose f hfU hfball using fun n : Ω ↦ hleb ((-n.1) +ᵥ y₀)
      refine ⟨⋂ n : Ω, (n.1 +ᵥ ·) '' f n, mem_dynCoverJoin_iff.mpr ⟨f, hfU, rfl⟩,
        fun y hyF ↦ Set.mem_iInter.mpr fun n ↦ ?_⟩
      have hbdd : @Bornology.IsBounded X (dynMetricSpace hΩ).toPseudoMetricSpace.toBornology F :=
        (@IsCompact.isBounded X (dynMetricSpace hΩ).toPseudoMetricSpace Set.univ
          isCompact_univ).subset (subset_univ _)
      have hy_dist : @dist X (dynMetricSpace hΩ).toDist y₀ y < lam :=
        (@Metric.dist_le_diam_of_mem X F y₀ y
          (dynMetricSpace hΩ).toPseudoMetricSpace hbdd hy₀F hyF).trans_lt hF_diam
      have hdyn_lt : dynDist Ω y₀ y < lam := by simpa [dynMetricSpace_dist] using hy_dist
      have hcoord_lt : dist ((-n.1) +ᵥ y₀) ((-n.1) +ᵥ y) < lam :=
        (dynDist_lt_iff hΩ).mp hdyn_lt (-n.1) (hSymm n.1 n.2)
      exact ⟨(-n.1) +ᵥ y, hfball n (Metric.mem_ball'.mpr hcoord_lt), by simp⟩
  exact ((TopologicalSpace.coverDeg_le_iff_exists_isClosed_refinement
    (isOpen_mem_dynCoverJoin _ hαo) (biUnion_dynCoverJoin_eq_univ _ hαc)).mpr
    ⟨𝒞', h𝒞'c, h𝒞'cov, h𝒞'ref, le_rfl⟩).trans h𝒞'ord

end ClopenDisjointification

section BoundedClosedCovers

/-- **Polynomially bounded finite closed covers**: for a continuum-wise expansive
$\mathbb{Z}^k$-action ($k \ge 1$) with expansivity constant $2c > 0$, there exists $K > 0$ and
for every $N \ge 1$ a finite closed cover $\mathcal{W}_N$ of $X$ with
$\mathrm{mesh}(\mathcal{W}_N, d^T_{[-N, N]^k}) < 2c$ and
$\mathrm{ord}(\mathcal{W}_N) \le K N^{k - 1}$. -/
theorem exists_isClosed_cover_dynMesh_lt_coverOrd_le
    {k : ℕ} (hk : 1 ≤ k) {c : ℝ} {X : Type*} [MetricSpace X] [CompactSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (hexp : IsContinuumWiseExpansiveWith k (2 * c) X) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ 𝒲 : Finset (Set X),
        (∀ W ∈ 𝒲, IsClosed W) ∧
        (⋃ W ∈ 𝒲, W) = Set.univ ∧
        @PaperLib.Metric.coverMesh X
          (dynMetricSpace (intCube_nonempty k N)).toPseudoMetricSpace 𝒲 < 2 * c ∧
        (TopologicalSpace.coverOrd 𝒲 : ℝ) ≤ K * (N : ℝ) ^ (k - 1) := by
  have hc_pos : 0 < c := by linarith [(isContinuumWiseExpansiveWith_iff.mp hexp).1]
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := prop_contexpansive_one hk hexp
  obtain ⟨𝒰, h𝒰o, h𝒰c, h𝒰_mesh⟩ :=
    PaperLib.Metric.exists_finset_openCover_mesh_lt (X := X) (half_pos hδ_pos)
  let K : ℝ := 2 * (k : ℝ) * (3 : ℝ) ^ (k - 1) * ((𝒰.card : ℝ) + 1)
  have hK_pos : 0 < K := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    positivity
  refine ⟨K, hK_pos, fun N hN ↦ ?_⟩
  let 𝒰N : Finset (Set X) := dynCoverJoin (Dynamics.intCubeBoundary k N) 𝒰
  have h𝒰No : ∀ U ∈ 𝒰N, IsOpen U := isOpen_mem_dynCoverJoin _ h𝒰o
  have h𝒰Nc : (⋃ U ∈ 𝒰N, U) = Set.univ := biUnion_dynCoverJoin_eq_univ _ h𝒰c
  have hdeg_le : (TopologicalSpace.coverDeg 𝒰N : ℝ) ≤ K * (N : ℝ) ^ (k - 1) := by
    have h1 : TopologicalSpace.coverDeg 𝒰N ≤
        (Dynamics.intCubeBoundary k N).card * TopologicalSpace.coverDeg 𝒰 := by
      have hbi : (Dynamics.intCubeBoundary k N).biUnion (fun u ↦ ({u} : Finset (Fin k → ℤ))) =
          Dynamics.intCubeBoundary k N := by ext u; simp
      calc
        TopologicalSpace.coverDeg 𝒰N
            = TopologicalSpace.coverDeg
                (dynCoverJoin ((Dynamics.intCubeBoundary k N).biUnion fun u ↦ {u}) 𝒰) := by
              rw [hbi]
        _ ≤ ∑ u ∈ Dynamics.intCubeBoundary k N,
              TopologicalSpace.coverDeg (dynCoverJoin ({u} : Finset (Fin k → ℤ)) 𝒰) :=
            coverDeg_dynCoverJoin_biUnion_le _ _ h𝒰o h𝒰c
        _ = ∑ _u ∈ Dynamics.intCubeBoundary k N, TopologicalSpace.coverDeg 𝒰 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            have himg : ({u} : Finset (Fin k → ℤ)) =
                ({(0 : Fin k → ℤ)} : Finset (Fin k → ℤ)).image (· + u) := by ext w; simp
            rw [himg, coverDeg_dynCoverJoin_translate, dynCoverJoin_singleton_zero]
        _ = (Dynamics.intCubeBoundary k N).card * TopologicalSpace.coverDeg 𝒰 := by
            rw [Finset.sum_const, smul_eq_mul]
    have hdegU : TopologicalSpace.coverDeg 𝒰 ≤ 𝒰.card :=
      (TopologicalSpace.coverDeg_le_coverOrd h𝒰o h𝒰c).trans
        (TopologicalSpace.coverOrd_le_iff.mpr fun x ↦ by
          have hsub : {U : Set X | U ∈ 𝒰 ∧ x ∈ U} ⊆ (𝒰 : Set (Set X)) := fun _ h ↦ h.1
          exact (Set.ncard_le_ncard hsub 𝒰.finite_toSet).trans
            ((Set.ncard_coe_finset 𝒰).le.trans (Nat.le_succ _)))
    have hnat :
        TopologicalSpace.coverDeg 𝒰N ≤ 2 * k * (3 ^ (k - 1) * N ^ (k - 1)) * 𝒰.card := by
      have hpow_le : (2 * N + 1 : ℕ) ^ (k - 1) ≤ (3 * N) ^ (k - 1) :=
        Nat.pow_le_pow_left (by omega) _
      calc
        TopologicalSpace.coverDeg 𝒰N
            ≤ 2 * k * (2 * N + 1) ^ (k - 1) * 𝒰.card :=
              h1.trans (Nat.mul_le_mul (Dynamics.card_intCubeBoundary_le k N) hdegU)
        _ ≤ 2 * k * (3 * N) ^ (k - 1) * 𝒰.card :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_le)
        _ = 2 * k * (3 ^ (k - 1) * N ^ (k - 1)) * 𝒰.card := by rw [Nat.mul_pow]
    have hreal : (TopologicalSpace.coverDeg 𝒰N : ℝ) ≤
        2 * (k : ℝ) * (3 : ℝ) ^ (k - 1) * (𝒰.card : ℝ) * (N : ℝ) ^ (k - 1) := by
      have hcast : (TopologicalSpace.coverDeg 𝒰N : ℝ) ≤
          ((2 * k * (3 ^ (k - 1) * N ^ (k - 1)) * 𝒰.card : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast; linarith
    refine hreal.trans ?_
    dsimp [K]
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) N) (k - 1),
      show (0 : ℝ) ≤ 2 * (k : ℝ) * (3 : ℝ) ^ (k - 1) by positivity]
  obtain ⟨𝒱N, h𝒱Nc, h𝒱Ncov, h𝒱Nref, h𝒱Nord⟩ :=
    TopologicalSpace.exists_isClosed_refinement_coverOrd_eq_coverDeg h𝒰No h𝒰Nc
  have hclaim1 : ∀ V ∈ 𝒱N, ∀ x ∈ V,
      @Metric.diam X (dynMetricSpace (intCube_nonempty k N)).toPseudoMetricSpace
        (connectedComponentIn V x) < 2 * c := fun V hV x hx ↦ by
    obtain ⟨A, hA_coe⟩ := subcontinua_of_connectedComponentIn (h𝒱Nc V hV) hx
    rw [← dynDistMaxDiam_eq_diam_dynMetricSpace (intCube_nonempty k N)]
    by_contra hge
    rw [not_lt] at hge
    obtain ⟨κ, hκ_cont, hκ0, hκ1, hκ_mono⟩ :=
      continuum_orderArc A (show x ∈ (A : Set X) from hA_coe ▸ mem_connectedComponentIn hx)
    let F : unitInterval → ℝ := fun t ↦ dynDistMaxDiam (Dynamics.intCube k N) (κ t : Set X)
    have hF_cont : Continuous F :=
      (continuous_dynDistMaxDiam_subcontinua (Dynamics.intCube k N)).comp hκ_cont
    have hF0 : F 0 = 0 := by
      dsimp [F]
      rw [hκ0, dynDistMaxDiam_nonempty (intCube_nonempty k N)]
      refine le_antisymm (Finset.sup'_le _ _ fun n _ ↦ ?_)
        (Metric.diam_nonneg.trans
          (Finset.le_sup' (fun m ↦ Metric.diam ((m +ᵥ ·) '' _)) (zero_mem_intCube k N)))
      rw [TopologicalSpace.Subcontinua.coe_singleton, Set.image_singleton, Metric.diam_singleton]
    have hF1 : 2 * c ≤ F 1 := by dsimp [F]; rw [hκ1, hA_coe]; exact hge
    let g : ℝ → ℝ := fun s ↦ F (Set.projIcc 0 1 zero_le_one s)
    have hg_cont : ContinuousOn g (Set.Icc 0 1) := (hF_cont.comp continuous_projIcc).continuousOn
    have hmem_Icc : 3 * c / 2 ∈ Set.Icc (g 0) (g 1) := by
      have hg0 : g 0 = 0 := by
        dsimp [g]; rw [Set.projIcc_left]; exact hF0
      have hg1 : g 1 = F 1 := by
        dsimp [g]; rw [Set.projIcc_right]; rfl
      rw [hg0, hg1]; exact ⟨by linarith, by linarith⟩
    obtain ⟨s₀, hs₀, hgs₀⟩ := intermediate_value_Icc zero_le_one hg_cont hmem_Icc
    let t₀ : unitInterval := ⟨s₀, hs₀⟩
    have hFt₀ : F t₀ = 3 * c / 2 := by
      have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one s₀ = t₀ := Set.projIcc_of_mem zero_le_one hs₀
      simpa [g, hproj] using hgs₀
    have hδ_lt : δ < dynDistMaxDiam (Dynamics.intCubeBoundary k N) (κ t₀ : Set X) :=
      hδ_spec (κ t₀) N hN (by dsimp [F] at hFt₀; linarith) (by dsimp [F] at hFt₀; linarith)
    have hsub_V : (κ t₀ : Set X) ⊆ V := by
      have h1 : (κ t₀ : Set X) ⊆ (κ 1 : Set X) := hκ_mono t₀.2.2
      rw [hκ1, hA_coe] at h1
      exact h1.trans (connectedComponentIn_subset V x)
    have hV_gt : δ < dynDistMaxDiam (Dynamics.intCubeBoundary k N) V := by
      obtain ⟨n, hn, hdn⟩ := (lt_dynDistMaxDiam_iff (intCubeBoundary_nonempty hk N)).mp hδ_lt
      exact (lt_dynDistMaxDiam_iff (intCubeBoundary_nonempty hk N)).mpr ⟨n, hn,
        hdn.trans_le (Metric.diam_mono (Set.image_mono hsub_V)
          (isCompact_univ.isBounded.subset (subset_univ _)))⟩
    obtain ⟨W, hW, hVW⟩ := h𝒱Nref V hV
    obtain ⟨f, hf, rfl⟩ := mem_dynCoverJoin_iff.mp hW
    have hV_lt : dynDistMaxDiam (Dynamics.intCubeBoundary k N) V < δ / 2 := by
      rw [dynDistMaxDiam_lt_iff (intCubeBoundary_nonempty hk N)]
      intro n hn
      have hneg := neg_mem_intCubeBoundary hn
      have hsub_f : (n +ᵥ ·) '' V ⊆ f ⟨-n, hneg⟩ := by
        rintro _ ⟨y, hyV, rfl⟩
        obtain ⟨z, hz, hzy⟩ := Set.mem_iInter.mp (hVW hyV) ⟨-n, hneg⟩
        have heq : n +ᵥ y = z := by
          change (-n) +ᵥ z = y at hzy; rw [← hzy, ← add_vadd]; simp
        change n +ᵥ y ∈ f ⟨-n, hneg⟩; rwa [heq]
      exact (Metric.diam_mono hsub_f (isCompact_univ.isBounded.subset (subset_univ _))).trans_lt
        ((PaperLib.Metric.diam_le_coverMesh (hf ⟨-n, hneg⟩)).trans_lt h𝒰_mesh)
    linarith
  obtain ⟨𝒲, h𝒲c, h𝒲cov, _, h𝒲mesh, h𝒲ord⟩ :=
    @exists_isClosed_refinement_mesh_lt_of_connectedComponent X
      (dynMetricSpace (intCube_nonempty k N)) ‹_› 𝒱N h𝒱Nc h𝒱Ncov (2 * c) (by linarith) hclaim1
  exact ⟨𝒲, h𝒲c, h𝒲cov, h𝒲mesh, (Nat.cast_le.mpr (h𝒲ord.trans_eq h𝒱Nord)).trans hdeg_le⟩

end BoundedClosedCovers

end Papers.arxiv_2108_06308
