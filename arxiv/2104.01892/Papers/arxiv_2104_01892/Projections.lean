module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryan Chen, Robert Connelly, Anthony Nixon,
   Louis Theran, "Universal rigidity on the line, point order", arXiv:2104.01892,
   https://arxiv.org/abs/2104.01892. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.ConvexPolygonStress
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Projections

/-!
# Super-Stability, Projections, and Affine Invariance of Universal Rigidity

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Sections 2 and 3 of Bryan Chen, Robert Connelly, Anthony Nixon, and Louis Theran,
*Universal rigidity on the line, point order* (`arXiv:2104.01892v1`):

* **Section 2 (Super-stability and convex polygons)**: super-stability implies universal rigidity
  (`thm_super_stable`), maximal-rank equilibrium stress forces affine realizations
  (`lemma_affine_stress`), and Connelly's 1982 positive-semidefinite stress-matrix and universal
  rigidity theorem for frameworks in strictly convex position (`thm_connelly_convex_polygon`,
  `thm_connelly_convex_polygon_isUniversallyRigid`).
* **Section 3 (Orthogonal projections and Remarks 1–6)**:
  - Preservation of global rigidity (`thm_global_projection`, `thm_global_projection_subspace`)
    and universal rigidity (`cor_universal_projection`, `cor_universal_projection_subspace`) under
    orthogonal projections.
  - **Remark 1**: Universal rigidity of a 1D projection does not force global or local rigidity of
    the 2D lift, witnessed by a 4-cycle trapezoid projecting onto a stretched 4-cycle
    (`remark1_proj_universallyRigid_lift_not_globallyRigid`).
  - **Remark 2**: Explicit 8-vertex bipartite-cube (Y-Snelson) framework in $\mathbb{R}^3$ that
    is super-stable and universally rigid in $\mathbb{R}^3$, whose 2D orthogonal projection is
    universally rigid with a 1-dimensional equilibrium stress space of rank $4 < 5$, hence not
    super-stable in $\mathbb{R}^2$ (`isSuperStable_ySnelsonConfig3`,
    `isUniversallyRigid_ySnelsonConfig2`,
    `eq_smul_ySnelsonStress_of_isEquilibriumStress_ySnelsonConfig2`,
    `not_isSuperStable_ySnelsonConfig2`, `remark2_ySnelson_universallyRigid_not_superStable`).
  - **Remark 3**: Local rigidity (`remark3_local_projection`) and, under the paper's standing
    full affine-span convention, infinitesimal rigidity (`remark3_infinitesimal_projection`)
    extend under orthogonal projections, with non-spanning sharpness witnessed by a vertical $K_2$
    (`remark3_sharpness_verticalK2`).
  - **Remark 4**: Universal rigidity is preserved under arbitrary (possibly singular) linear and
    affine maps between finite-dimensional Euclidean spaces (`remark4_linear_invariance`,
    `remark4_affine_invariance`, `remark4_affineEquiv_invariance_iff`).
  - **Remark 5** (literature background): As noted in the source via `[CGT17, Cor. 4.8 & Figs. 8–9]`
    (Connelly, Gortler, and Theran, *Affine rigidity and conics at infinity*, IMRN 2018),
    super-stability is invariant under invertible projective transformations sending no vertices to
    infinity, whereas invertible projective transformations need not preserve universal rigidity.
  - **Remark 6**: Projection-stress test for universal rigidity via a higher-dimensional
    super-stable configuration sharing the same PSD equilibrium stress
    (`remark6_projection_stress_test`).

## Main declarations

* Section 2: `Papers.arxiv_2104_01892.thm_super_stable`,
  `Papers.arxiv_2104_01892.affineSpan_eq_top_of_isSuperStable`,
  `Papers.arxiv_2104_01892.lemma_affine_stress`,
  `Papers.arxiv_2104_01892.thm_connelly_convex_polygon`,
  `Papers.arxiv_2104_01892.thm_connelly_convex_polygon_isUniversallyRigid`.
* Section 3 (Main results): `Papers.arxiv_2104_01892.thm_global_projection`,
  `Papers.arxiv_2104_01892.thm_global_projection_subspace`,
  `Papers.arxiv_2104_01892.cor_universal_projection`,
  `Papers.arxiv_2104_01892.cor_universal_projection_subspace`.
* Remarks 1–4 and 6: `Papers.arxiv_2104_01892.remark1QuadGraph`,
  `Papers.arxiv_2104_01892.remark1QuadConfig`,
  `Papers.arxiv_2104_01892.remark1_proj_universallyRigid_lift_not_globallyRigid`,
  `Papers.arxiv_2104_01892.ySnelsonGraph`, `Papers.arxiv_2104_01892.ySnelsonConfig3`,
  `Papers.arxiv_2104_01892.ySnelsonStress`, `Papers.arxiv_2104_01892.ySnelsonConfig2`,
  `Papers.arxiv_2104_01892.isEquilibriumStress_ySnelsonConfig3`,
  `Papers.arxiv_2104_01892.posSemidef_stressMatrix_ySnelsonStress`,
  `Papers.arxiv_2104_01892.rank_stressMatrix_ySnelsonStress`,
  `Papers.arxiv_2104_01892.not_onConicAtInfinity_ySnelsonConfig3`,
  `Papers.arxiv_2104_01892.isSuperStable_ySnelsonConfig3`,
  `Papers.arxiv_2104_01892.isUniversallyRigid_ySnelsonConfig3`,
  `Papers.arxiv_2104_01892.isUniversallyRigid_ySnelsonConfig2`,
  `Papers.arxiv_2104_01892.eq_smul_ySnelsonStress_of_isEquilibriumStress_ySnelsonConfig2`,
  `Papers.arxiv_2104_01892.not_isSuperStable_ySnelsonConfig2`,
  `Papers.arxiv_2104_01892.remark2_ySnelson_universallyRigid_not_superStable`,
  `Papers.arxiv_2104_01892.remark3_local_infinitesimal_projections`,
  `Papers.arxiv_2104_01892.remark3_sharpness_verticalK2`,
  `Papers.arxiv_2104_01892.remark4_affine_invariance`,
  `Papers.arxiv_2104_01892.remark6_projection_stress_test`.

## Source correspondence

* Section 2 (`sec:univ`): `thm_super_stable` (`thm:super`), `lemma_affine_stress` (`affine`),
  `thm_connelly_convex_polygon` and `thm_connelly_convex_polygon_isUniversallyRigid` (`thm:con83`).
* Section 3 (`thm:global`, `cor:global`): `thm_global_projection`,
  `thm_global_projection_subspace`, `cor_universal_projection`,
  `cor_universal_projection_subspace`.
* Section 3 Remarks: Remark 1 (`remark1_proj_universallyRigid_lift_not_globallyRigid`),
  Remark 2 / Figure 2 (`ySnelsonGraph`, `ySnelsonConfig3`, `ySnelsonStress`, `ySnelsonConfig2`,
  `remark2_ySnelson_universallyRigid_not_superStable`), Remark 3
  (`remark3_local_infinitesimal_projections`, `remark3_sharpness_verticalK2`), Remark 4
  (`remark4_affine_invariance`), Remark 5 (`[CGT17, Cor. 4.8 & Figs. 8–9]`, cited in overview),
  Remark 6 (`remark6_projection_stress_test`, `remark6_ySnelson_witness`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix Topology

namespace Papers.arxiv_2104_01892

open EuclideanGeometry

/-! ### Super-Stability, Affine Kernel Lemma, and Convex Polygons -/

section Section2

/-- Super-stability of a finite framework $(G, p)$ in $\mathbb{R}^d$ implies that
$(G, p)$ is universally rigid. -/
theorem thm_super_stable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin d)} (hss : IsSuperStable G p) :
    IsUniversallyRigid G p :=
  hss.isUniversallyRigid

/-- Any super-stable framework $(G, p)$ in $\mathbb{R}^d$ affinely spans $\mathbb{R}^d$. -/
theorem affineSpan_eq_top_of_isSuperStable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin d)} (hss : IsSuperStable G p) :
    affineSpan ℝ (Set.range p) = ⊤ :=
  hss.affineSpan_eq_top

/-- If $(G, p)$ affinely spans $\mathbb{R}^D$ and is in equilibrium with respect to a stress
$\omega$ whose stress matrix $\Omega(\omega)$ has maximal rank $|\iota| - D - 1$, then every
configuration $q \colon \iota \to \mathbb{R}^d$ in equilibrium with respect to $\omega$ is an
affine image of $p$. -/
theorem lemma_affine_stress {ι : Type*} [Fintype ι] [DecidableEq ι] {D d : ℕ}
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin D)}
    (hp : affineSpan ℝ (Set.range p) = ⊤) {ω : ι → ι → ℝ} (hpω : IsEquilibriumStress G p ω)
    (hrank : (stressMatrix ω).rank + D + 1 = Fintype.card ι)
    {q : ι → EuclideanSpace ℝ (Fin d)} (hqω : IsEquilibriumStress G q ω) :
    ∃ A : EuclideanSpace ℝ (Fin D) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d), ∀ i : ι, q i = A (p i) :=
  exists_affineMap_of_isEquilibriumStress_rank hp hpω hrank hqω

private lemma areaForm_ne_zero_of_strictlyConvexPosition_three {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ v : ι, p v ∉ convexHull ℝ (p '' {w : ι | w ≠ v}))
    {u v w : ι} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    stdPlaneOrientation.areaForm (p v - p u) (p w - p u) ≠ 0 := by
  have hinj := injective_of_strictlyConvexPosition hp
  intro harea
  have hne : p v - p u ≠ 0 := sub_ne_zero.mpr (hinj.ne huv.symm)
  obtain ⟨t, ht⟩ := exists_smul_eq_of_areaForm_eq_zero hne harea
  by_cases ht0 : t ≤ 0
  · have hpos : 0 < 1 - t := by linarith
    have hcombo : (1 / (1 - t)) • p w + ((-t) / (1 - t)) • p v = p u := by
      ext r
      have hr := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z r) ht
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hr
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hpos.ne']
      linarith
    have hmem : p u ∈ convexHull ℝ (p '' {z : ι | z ≠ u}) := by
      rw [← hcombo]
      exact (convex_iff_add_mem.mp (convex_convexHull ℝ (p '' {z : ι | z ≠ u})))
        (subset_convexHull ℝ (p '' {z : ι | z ≠ u}) ⟨w, huw.symm, rfl⟩)
        (subset_convexHull ℝ (p '' {z : ι | z ≠ u}) ⟨v, huv.symm, rfl⟩)
        (div_nonneg zero_le_one hpos.le) (div_nonneg (by linarith) hpos.le)
        (by field_simp [hpos.ne']; ring)
    exact hp u hmem
  · push Not at ht0
    by_cases ht1 : t ≤ 1
    · have hcombo : (1 - t) • p u + t • p v = p w := by
        ext r
        have hr := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z r) ht
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hr
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith
      have hmem : p w ∈ convexHull ℝ (p '' {z : ι | z ≠ w}) := by
        rw [← hcombo]
        exact (convex_iff_add_mem.mp (convex_convexHull ℝ (p '' {z : ι | z ≠ w})))
          (subset_convexHull ℝ (p '' {z : ι | z ≠ w}) ⟨u, huw, rfl⟩)
          (subset_convexHull ℝ (p '' {z : ι | z ≠ w}) ⟨v, hvw, rfl⟩)
          (by linarith) ht0.le (by ring)
      exact hp w hmem
    · push Not at ht1
      have hcombo : ((t - 1) / t) • p u + (1 / t) • p w = p v := by
        ext r
        have hr := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z r) ht
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hr
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [ht0.ne']
        linarith
      have hmem : p v ∈ convexHull ℝ (p '' {z : ι | z ≠ v}) := by
        rw [← hcombo]
        exact (convex_iff_add_mem.mp (convex_convexHull ℝ (p '' {z : ι | z ≠ v})))
          (subset_convexHull ℝ (p '' {z : ι | z ≠ v}) ⟨u, huv, rfl⟩)
          (subset_convexHull ℝ (p '' {z : ι | z ≠ v}) ⟨w, hvw.symm, rfl⟩)
          (div_nonneg (by linarith) ht0.le) (div_nonneg zero_le_one ht0.le)
          (by field_simp [ht0.ne']; ring)
      exact hp v hmem

private lemma not_isEquilibriumStress_strictlyConvexPosition_card_two_or_three
    {ι : Type*} [Fintype ι] (h23 : Fintype.card ι = 2 ∨ Fintype.card ι = 3)
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ v : ι, p v ∉ convexHull ℝ (p '' {w : ι | w ≠ v}))
    {ω : ι → ι → ℝ} (hω : IsEquilibriumStress G p ω)
    (hbdy : ∀ ⦃u v : ι⦄, IsConvexHullBoundaryEdge p u v → 0 < ω u v) : False := by
  have hinj := injective_of_strictlyConvexPosition hp
  rcases h23 with h2 | h3
  · let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq h2).symm
    let a : ι := e 0
    let b : ι := e 1
    have hab : a ≠ b := e.injective.ne (by decide)
    have hbdy_ab : IsConvexHullBoundaryEdge p a b := by
      refine ⟨hab, hinj.ne hab, Or.inl fun w hwa hwb ↦ ?_⟩
      exfalso
      have hw : e (e.symm w) = w := e.apply_symm_apply w
      have hfin : e.symm w = 0 ∨ e.symm w = 1 := by omega
      rcases hfin with h0 | h1
      · exact hwa (by rw [← hw, h0])
      · exact hwb (by rw [← hw, h1])
    have hω_pos : 0 < ω a b := hbdy hbdy_ab
    have heq := hω.2 a
    rw [← e.sum_comp (fun j ↦ ω a j • (p a - p j)), Fin.sum_univ_two] at heq
    change ω a a • (p a - p a) + ω a b • (p a - p b) = 0 at heq
    rw [sub_self, smul_zero, zero_add, smul_eq_zero] at heq
    rcases heq with h0 | hsub
    · linarith
    · exact hab (hinj (sub_eq_zero.mp hsub))
  · let e : Fin 3 ≃ ι := (Fintype.equivFinOfCardEq h3).symm
    let a : ι := e 0
    let b : ι := e 1
    let c : ι := e 2
    have hab : a ≠ b := e.injective.ne (by decide)
    have hac : a ≠ c := e.injective.ne (by decide)
    have hbc : b ≠ c := e.injective.ne (by decide)
    have harea : stdPlaneOrientation.areaForm (p b - p a) (p c - p a) ≠ 0 :=
      areaForm_ne_zero_of_strictlyConvexPosition_three hp hab hac hbc
    have hbdy_ab : IsConvexHullBoundaryEdge p a b := by
      refine ⟨hab, hinj.ne hab, ?_⟩
      have hwc : ∀ w : ι, w ≠ a → w ≠ b → w = c := fun w hwa hwb ↦ by
        have hw : e (e.symm w) = w := e.apply_symm_apply w
        have hfin : e.symm w = 0 ∨ e.symm w = 1 ∨ e.symm w = 2 := by omega
        rcases hfin with h0 | h1 | h2'
        · exact (hwa (by rw [← hw, h0])).elim
        · exact (hwb (by rw [← hw, h1])).elim
        · rw [← hw, h2']
      rcases lt_or_gt_of_ne harea with hneg | hpos
      · exact Or.inr fun w hwa hwb ↦ by rw [hwc w hwa hwb]; exact hneg
      · exact Or.inl fun w hwa hwb ↦ by rw [hwc w hwa hwb]; exact hpos
    have hω_pos : 0 < ω a b := hbdy hbdy_ab
    have heq := hω.2 a
    rw [← e.sum_comp (fun j ↦ ω a j • (p a - p j)), Fin.sum_univ_three] at heq
    change ω a a • (p a - p a) + ω a b • (p a - p b) + ω a c • (p a - p c) = 0 at heq
    rw [sub_self, smul_zero, zero_add] at heq
    have hproj := congrArg (fun x ↦ stdPlaneOrientation.areaForm x (p a - p c)) heq
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply, stdPlaneOrientation.areaForm_apply_self, mul_zero, add_zero,
      map_zero] at hproj
    have harea' : stdPlaneOrientation.areaForm (p a - p b) (p a - p c) =
        stdPlaneOrientation.areaForm (p b - p a) (p c - p a) := by
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
      ring
    rw [harea'] at hproj
    rcases mul_eq_zero.mp hproj with h0 | h0
    · linarith
    · exact harea h0

private lemma two_le_card_of_affineSpan_eq_top_plane {ι : Type*} [Fintype ι]
    {p : ι → EuclideanSpace ℝ (Fin 2)} (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    2 ≤ Fintype.card ι := by
  by_contra hlt
  have hle1 : Fintype.card ι ≤ 1 := by omega
  have _ : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hle1
  have hdir := congrArg AffineSubspace.direction hspan
  rw [direction_affineSpan,
    vectorSpan_of_subsingleton (k := ℝ) (Set.subsingleton_range p),
    AffineSubspace.direction_top] at hdir
  have hmem : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ (⊥ : Submodule ℝ _) :=
    hdir.symm ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at hmem
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hmem
  simp only [Matrix.cons_val_zero, PiLp.zero_apply] at h0
  linarith

/-- Connelly's convex polygon theorem: if a framework $(G, p)$ in $\mathbb{R}^2$
(`affineSpan ℝ (Set.range p) = ⊤`) has vertices in strictly convex position and admits an
equilibrium stress $\omega$ strictly positive on convex-hull boundary edges and non-positive on
non-boundary edges of $G$, then $\Omega(\omega)$ is positive semidefinite of rank $|\iota| - 3$
(`(stressMatrix ω).rank + 3 = Fintype.card ι`). -/
theorem thm_connelly_convex_polygon {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hspan : affineSpan ℝ (Set.range p) = ⊤)
    (hp : ∀ v : ι, p v ∉ convexHull ℝ (p '' {w : ι | w ≠ v}))
    {ω : ι → ι → ℝ} (hω : IsEquilibriumStress G p ω)
    (hbdy : ∀ ⦃u v : ι⦄, IsConvexHullBoundaryEdge p u v → 0 < ω u v)
    (hint : ∀ ⦃u v : ι⦄, G.Adj u v → ¬ IsConvexHullBoundaryEdge p u v → ω u v ≤ 0) :
    (stressMatrix ω).PosSemidef ∧ (stressMatrix ω).rank + 3 = Fintype.card ι := by
  have h2 : 2 ≤ Fintype.card ι := two_le_card_of_affineSpan_eq_top_plane hspan
  by_cases hcard : 4 ≤ Fintype.card ι
  · obtain ⟨hpsd, hrank⟩ :=
      posSemidef_and_rank_stressMatrix_of_strictlyConvexPosition hcard G hp hω hbdy hint
    exact ⟨hpsd, by omega⟩
  · exact (not_isEquilibriumStress_strictlyConvexPosition_card_two_or_three
      (by omega) hp hω hbdy).elim

/-- Universal rigidity consequence of Connelly's convex polygon theorem: any planar framework
$(G, p)$ (`affineSpan ℝ (Set.range p) = ⊤`) in strictly convex position admitting an equilibrium
stress $\omega$ strictly positive on convex-hull boundary edges and non-positive on non-boundary
edges of $G$ is universally rigid. -/
theorem thm_connelly_convex_polygon_isUniversallyRigid {ι : Type*} [Fintype ι]
    (G : SimpleGraph ι) {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hspan : affineSpan ℝ (Set.range p) = ⊤)
    (hp : ∀ v : ι, p v ∉ convexHull ℝ (p '' {w : ι | w ≠ v}))
    {ω : ι → ι → ℝ} (hω : IsEquilibriumStress G p ω)
    (hbdy : ∀ ⦃u v : ι⦄, IsConvexHullBoundaryEdge p u v → 0 < ω u v)
    (hint : ∀ ⦃u v : ι⦄, G.Adj u v → ¬ IsConvexHullBoundaryEdge p u v → ω u v ≤ 0) :
    IsUniversallyRigid G p := by
  have h2 : 2 ≤ Fintype.card ι := two_le_card_of_affineSpan_eq_top_plane hspan
  by_cases hcard : 4 ≤ Fintype.card ι
  · exact isUniversallyRigid_of_strictlyConvexPosition hcard G hp hω hbdy hint
  · exact (not_isEquilibriumStress_strictlyConvexPosition_card_two_or_three
      (by omega) hp hω hbdy).elim

end Section2

/-! ### Projections of Globally and Universally Rigid Frameworks -/

section Section3Main

/-- Orthogonal coordinate projection $\mathbb{R}^D \to \mathbb{R}^d$ ($d \le D$) preserves global
rigidity. -/
theorem thm_global_projection {ι : Type*} {D d : ℕ} (hle : d ≤ D)
    {G : SimpleGraph ι} {pHat : ι → EuclideanSpace ℝ (Fin D)}
    (h : IsGloballyRigid G pHat) :
    IsGloballyRigid G (projCoord hle ∘ pHat) :=
  h.comp_projCoord hle

/-- Orthogonal projection onto a subspace $W \subseteq V$ with orthogonal projection preserves
global rigidity. -/
theorem thm_global_projection_subspace {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    {G : SimpleGraph ι} {pHat : ι → V} (h : IsGloballyRigid G pHat) :
    IsGloballyRigid G (W.orthogonalProjectionOnto ∘ pHat) :=
  h.comp_orthogonalProjectionOnto W

/-- Orthogonal coordinate projection $\mathbb{R}^D \to \mathbb{R}^d$ ($d \le D$) preserves
universal rigidity. -/
theorem cor_universal_projection {ι : Type*} {D d : ℕ} (hle : d ≤ D)
    {G : SimpleGraph ι} {pHat : ι → EuclideanSpace ℝ (Fin D)}
    (hur : IsUniversallyRigid G pHat) :
    IsUniversallyRigid G (projCoord hle ∘ pHat) :=
  hur.comp_projCoord hle

/-- Orthogonal projection onto a subspace $W \subseteq V$ of a finite-dimensional real inner
product space preserves universal rigidity. -/
theorem cor_universal_projection_subspace {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (W : Submodule ℝ V)
    {G : SimpleGraph ι} {pHat : ι → V} (hur : IsUniversallyRigid G pHat) :
    IsUniversallyRigid G (W.orthogonalProjectionOnto ∘ pHat) :=
  hur.comp_orthogonalProjectionOnto W

end Section3Main

/-! ### Remarks 1–6 (Counterexamples, Y-Snelson, Rigidity Flavors, Affine Invariance) -/

section Remarks

/-! #### Remark 1: A universally rigid projection need not lift to a rigid framework -/

/-- The $4$-cycle graph $C_4$ on `Fin 4`. -/
def remark1QuadGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.cycleGraph 4

/-- Definitional unfolding of `remark1QuadGraph`. -/
theorem remark1QuadGraph_def : remark1QuadGraph = SimpleGraph.cycleGraph 4 := rfl

/-- Adjacency characterization of `remark1QuadGraph`. -/
@[simp, grind =] theorem remark1QuadGraph_adj_iff {i j : Fin 4} :
    remark1QuadGraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by
  rw [remark1QuadGraph_def, SimpleGraph.cycleGraph_adj']
  fin_cases i <;> fin_cases j <;> decide

/-- Trapezoidal $4$-cycle configuration in $\mathbb{R}^2$ projecting orthogonally to the
stretched $4$-cycle $(0, 1, 2, 4)$ in $\mathbb{R}^1$. -/
def remark1QuadConfig : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 1], !₂[2, 1], !₂[4, 0]]

/-- Definitional unfolding of `remark1QuadConfig`. -/
theorem remark1QuadConfig_def :
    remark1QuadConfig = ![!₂[0, 0], !₂[1, 1], !₂[2, 1], !₂[4, 0]] := rfl

private lemma remark1QuadConfig_0 : remark1QuadConfig 0 = !₂[0, 0] := rfl
private lemma remark1QuadConfig_1 : remark1QuadConfig 1 = !₂[1, 1] := rfl
private lemma remark1QuadConfig_2 : remark1QuadConfig 2 = !₂[2, 1] := rfl
private lemma remark1QuadConfig_3 : remark1QuadConfig 3 = !₂[4, 0] := rfl

private lemma remark1QuadConfig_affineSpan :
    affineSpan ℝ (Set.range remark1QuadConfig) = ⊤ := by
  have hspan : Submodule.span ℝ (Set.range fun j : Fin 4 ↦
      remark1QuadConfig j - remark1QuadConfig 0) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v 1 • (remark1QuadConfig 1 - remark1QuadConfig 0) +
        ((4 : ℝ)⁻¹ * (v 0 - v 1)) • (remark1QuadConfig 3 - remark1QuadConfig 0) := by
      ext k
      fin_cases k
      · simp [remark1QuadConfig_0, remark1QuadConfig_1, remark1QuadConfig_3]; ring
      · simp [remark1QuadConfig_0, remark1QuadConfig_1, remark1QuadConfig_3]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))
  refine AffineSubspace.ext_of_direction_eq ?_
    ⟨remark1QuadConfig 0, mem_affineSpan ℝ ⟨0, rfl⟩, AffineSubspace.mem_top _ _ _⟩
  rw [direction_affineSpan, AffineSubspace.direction_top,
    vectorSpan_range_eq_span_range_vsub_right ℝ remark1QuadConfig 0]
  exact hspan

private lemma remark1QuadConfig_proj_superStable :
    IsSuperStable remark1QuadGraph (projCoord (by decide : 1 ≤ 2) ∘ remark1QuadConfig) := by
  let p := projCoord (by decide : 1 ≤ 2) ∘ remark1QuadConfig
  have hp_span : affineSpan ℝ (Set.range p) = ⊤ :=
    affineSpan_range_comp_projCoord (by decide : 1 ≤ 2) remark1QuadConfig_affineSpan
  let ω : Fin 4 → Fin 4 → ℝ := fun i j ↦
    match i, j with
    | 0, 1 | 1, 0 => 12
    | 1, 2 | 2, 1 => 12
    | 2, 3 | 3, 2 => 6
    | 0, 3 | 3, 0 => -3
    | _, _ => 0
  have hfs : IsFrameworkStress remark1QuadGraph ω := by
    refine ⟨fun i j ↦ ?_, fun i j hnot ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (hnot (by simp))
  have hpω : IsEquilibriumStress remark1QuadGraph p ω := by
    refine ⟨hfs, fun i ↦ ?_⟩
    fin_cases i <;>
      (ext k; fin_cases k;
        simp [Fin.sum_univ_four, ω, p, remark1QuadConfig, projCoord_apply]) <;>
      norm_num
  have hpsd : (stressMatrix ω).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hfs.isSymm_stressMatrix, fun x ↦ ?_⟩
    change 0 ≤ x ⬝ᵥ (stressMatrix ω *ᵥ x)
    rw [hfs.dotProduct_stressMatrix_mulVec x]
    have hsum_eq : ∑ i : Fin 4, ∑ j : Fin 4, ω i j * (x i - x j) ^ 2 =
        6 * ((x 0 - x 1) - (x 1 - x 2)) ^ 2 +
        3 * (2 * (x 0 - x 1) - (x 2 - x 3)) ^ 2 +
        3 * (2 * (x 1 - x 2) - (x 2 - x 3)) ^ 2 := by
      simp only [Fin.sum_univ_four, ω]
      ring
    rw [hsum_eq]
    have h0 : 0 ≤ 6 * ((x 0 - x 1) - (x 1 - x 2)) ^ 2 +
        3 * (2 * (x 0 - x 1) - (x 2 - x 3)) ^ 2 +
        3 * (2 * (x 1 - x 2) - (x 2 - x 3)) ^ 2 := by positivity
    linarith
  have hrank : (stressMatrix ω).rank + 1 + 1 = Fintype.card (Fin 4) := by
    let M : Matrix (Fin 4) (Fin 4) ℝ := stressMatrix ω
    have hle : M.rank ≤ 2 := by
      simpa [M, Fintype.card_fin] using rank_stressMatrix_le_card_sub_succ hp_span hpω
    let v : Fin 2 → LinearMap.range M.mulVecLin := fun k ↦
      match k with
      | 0 => ⟨M *ᵥ Pi.single 0 1, ⟨Pi.single 0 1, rfl⟩⟩
      | 1 => ⟨M *ᵥ Pi.single 1 1, ⟨Pi.single 1 1, rfl⟩⟩
    have hv_li : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have hcoord : ∀ r : Fin 4, a 0 * M r 0 + a 1 * M r 1 = 0 := fun r ↦ by
        have hr := congrArg (fun z : LinearMap.range M.mulVecLin ↦ z.1 r) ha
        simpa [v, Fin.sum_univ_two, Matrix.mulVec_single, mul_comm] using hr
      have hr2 := hcoord 2
      have hr1 := hcoord 1
      have hM20 : M 2 0 = 0 := by simp [M, ω]
      have hM21 : M 2 1 = -12 := by simp [M, ω]
      have hM10 : M 1 0 = -12 := by simp [M, ω]
      have hM11 : M 1 1 = 24 := by
        simp [M, stressMatrix_apply_diag, Fin.sum_univ_four, ω]
        norm_num
      rw [hM20, hM21, mul_zero, zero_add] at hr2
      have ha1 : a 1 = 0 := by linarith
      rw [hM10, hM11, ha1, zero_mul, add_zero] at hr1
      have ha0 : a 0 = 0 := by linarith
      intro k; fin_cases k <;> assumption
    have hge : 2 ≤ M.rank := by
      simpa [Matrix.rank, Fintype.card_fin] using hv_li.fintype_card_le_finrank
    rw [Fintype.card_fin]
    change M.rank + 1 + 1 = 4
    omega
  have hconic : ¬ OnConicAtInfinity remark1QuadGraph p := by
    rintro ⟨Q, hQne, _, hadj⟩
    have hQ00_ne : Q 0 0 ≠ 0 := fun h0 ↦ hQne (by
      ext r s
      fin_cases r; fin_cases s
      exact h0)
    have h01 := hadj (show remark1QuadGraph.Adj 0 1 by simp)
    have hval : (p 0 - p 1).ofLp ⬝ᵥ (Q *ᵥ (p 0 - p 1).ofLp) = Q 0 0 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, PiLp.sub_apply]
      have hp0 : p 0 0 = 0 := rfl
      have hp1 : p 1 0 = 1 := rfl
      rw [hp0, hp1]
      ring
    exact hQ00_ne (hval.symm.trans h01)
  exact ⟨ω, hpω, hpsd, hrank, hconic⟩

private lemma remark1QuadConfig_not_locallyRigid :
    ¬ IsLocallyRigid remark1QuadGraph remark1QuadConfig := by
  intro hloc
  let ρsq : ℝ → ℝ := fun t ↦ 5 + 8 * t
  let α : ℝ → ℝ := fun t ↦ (ρsq t + 1) / (2 * ρsq t)
  let β : ℝ → ℝ := fun t ↦ Real.sqrt (2 / ρsq t - (α t) ^ 2)
  let q2x : ℝ → ℝ := fun t ↦ 2 + t
  let q2y : ℝ → ℝ := fun t ↦ Real.sqrt (5 - (2 - t) ^ 2)
  let q : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 2) := fun t ↦
    ![!₂[0, 0],
      !₂[α t * q2x t - β t * q2y t, α t * q2y t + β t * q2x t],
      !₂[q2x t, q2y t],
      !₂[4, 0]]
  have hρ0 : ρsq 0 = 5 := by norm_num [ρsq]
  have hα0 : α 0 = 3 / 5 := by norm_num [α, ρsq]
  have hβ0 : β 0 = 1 / 5 := by
    dsimp [β]
    rw [hρ0, hα0, show (2 : ℝ) / 5 - (3 / 5) ^ 2 = (1 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hq2y0 : q2y 0 = 1 := by norm_num [q2y]
  have hq0_eq : q 0 = remark1QuadConfig := by
    ext i r
    fin_cases i <;> fin_cases r <;>
      simp [q, remark1QuadConfig_0, remark1QuadConfig_1, remark1QuadConfig_2,
        remark1QuadConfig_3, q2x, hq2y0, hα0, hβ0] <;>
      norm_num
  have hcont_ρ : Continuous ρsq := continuous_const.add (continuous_const.mul continuous_id)
  have hcontAt_α : ContinuousAt α 0 :=
    (hcont_ρ.continuousAt.add continuousAt_const).div
      (continuousAt_const.mul hcont_ρ.continuousAt) (by norm_num [hρ0])
  have hcontAt_β : ContinuousAt β 0 :=
    Real.continuous_sqrt.continuousAt.comp
      ((continuousAt_const.div hcont_ρ.continuousAt (by norm_num [hρ0])).sub (hcontAt_α.pow 2))
  have hcont_q2x : Continuous q2x := continuous_const.add continuous_id
  have hcont_q2y : Continuous q2y :=
    Real.continuous_sqrt.comp
      (continuous_const.sub ((continuous_const.sub continuous_id).pow 2))
  have hcontAt_q10 : ContinuousAt (fun t ↦ α t * q2x t - β t * q2y t) 0 :=
    (hcontAt_α.mul hcont_q2x.continuousAt).sub (hcontAt_β.mul hcont_q2y.continuousAt)
  have hcontAt_q11 : ContinuousAt (fun t ↦ α t * q2y t + β t * q2x t) 0 :=
    (hcontAt_α.mul hcont_q2y.continuousAt).add (hcontAt_β.mul hcont_q2x.continuousAt)
  have hcontAt_q : ContinuousAt q 0 := by
    rw [continuousAt_pi]
    intro i
    fin_cases i
    · exact continuousAt_const
    · refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun r ↦ ?_)
      fin_cases r
      · simpa only [Fin.zero_eta, Matrix.cons_val_zero] using hcontAt_q10
      · simpa only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] using hcontAt_q11
    · refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun r ↦ ?_)
      fin_cases r
      · simpa only [Fin.zero_eta, Matrix.cons_val_zero] using hcont_q2x.continuousAt
      · simpa only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
          hcont_q2y.continuousAt
    · exact continuousAt_const
  have htend : Filter.Tendsto q (𝓝 0) (𝓝 remark1QuadConfig) := by
    simpa [hq0_eq] using hcontAt_q.tendsto
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (htend.eventually hloc)
  let t : ℝ := min (δ / 2) (1 / 16)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
  have ht_lt_16 : t ≤ 1 / 16 := min_le_right _ _
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hρ_pos : 0 < ρsq t := by dsimp [ρsq]; linarith
  have hq2y_nonneg : 0 ≤ 5 - (2 - t) ^ 2 := by nlinarith
  have hq2y_sq : q2y t ^ 2 = 5 - (2 - t) ^ 2 := Real.sq_sqrt hq2y_nonneg
  have hq2_sq : q2x t ^ 2 + q2y t ^ 2 = ρsq t := by
    dsimp [q2x, ρsq]
    rw [hq2y_sq]
    ring
  have hβ_nonneg : 0 ≤ 2 / ρsq t - (α t) ^ 2 := by
    have hnum : 0 ≤ 8 - (ρsq t - 3) ^ 2 := by
      have hlo : 4 ≤ ρsq t := by dsimp [ρsq]; linarith
      have hhi : ρsq t ≤ 6 := by dsimp [ρsq]; linarith
      nlinarith
    have hid : 2 / ρsq t - (α t) ^ 2 = (8 - (ρsq t - 3) ^ 2) / (4 * ρsq t ^ 2) := by
      dsimp [α]
      field_simp [hρ_pos.ne']
      ring
    rw [hid]
    exact div_nonneg hnum (by positivity)
  have hβ_sq : β t ^ 2 = 2 / ρsq t - (α t) ^ 2 := Real.sq_sqrt hβ_nonneg
  have hαβ_sq : α t ^ 2 + β t ^ 2 = 2 / ρsq t := by linarith
  have hα1β_sq : (α t - 1) ^ 2 + β t ^ 2 = 1 / ρsq t := by
    have hα_sub : (α t - 1) ^ 2 - α t ^ 2 = 1 - 2 * α t := by ring
    have h2α : 2 * α t = (ρsq t + 1) / ρsq t := by
      dsimp [α]
      field_simp [hρ_pos.ne']
    have h1 : (α t - 1) ^ 2 + β t ^ 2 = (2 / ρsq t) + 1 - 2 * α t := by linarith
    rw [h1, h2α]
    field_simp [hρ_pos.ne']
    ring
  have hnorm_sq : ∀ x y z w : EuclideanSpace ℝ (Fin 2),
      (‖x - y‖ ^ 2 = ‖z - w‖ ^ 2) ↔
        (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2 :=
    fun x y z w ↦ by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs,
        sq_abs]
  have he01 : ‖remark1QuadConfig 0 - remark1QuadConfig 1‖ ^ 2 = ‖q t 0 - q t 1‖ ^ 2 := by
    rw [hnorm_sq]
    have h0 : q t 0 = !₂[0, 0] := rfl
    have h1 : q t 1 = !₂[α t * q2x t - β t * q2y t, α t * q2y t + β t * q2x t] := rfl
    rw [remark1QuadConfig_0, remark1QuadConfig_1, h0, h1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmul : (0 - (α t * q2x t - β t * q2y t)) ^ 2 +
        (0 - (α t * q2y t + β t * q2x t)) ^ 2 =
        (α t ^ 2 + β t ^ 2) * (q2x t ^ 2 + q2y t ^ 2) := by ring
    rw [hmul, hαβ_sq, hq2_sq]
    norm_num [hρ_pos.ne']
  have he12 : ‖remark1QuadConfig 1 - remark1QuadConfig 2‖ ^ 2 = ‖q t 1 - q t 2‖ ^ 2 := by
    rw [hnorm_sq]
    have h1 : q t 1 = !₂[α t * q2x t - β t * q2y t, α t * q2y t + β t * q2x t] := rfl
    have h2 : q t 2 = !₂[q2x t, q2y t] := rfl
    rw [remark1QuadConfig_1, remark1QuadConfig_2, h1, h2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmul : ((α t * q2x t - β t * q2y t) - q2x t) ^ 2 +
        ((α t * q2y t + β t * q2x t) - q2y t) ^ 2 =
        ((α t - 1) ^ 2 + β t ^ 2) * (q2x t ^ 2 + q2y t ^ 2) := by ring
    rw [hmul, hα1β_sq, hq2_sq]
    norm_num [hρ_pos.ne']
  have he23 : ‖remark1QuadConfig 2 - remark1QuadConfig 3‖ ^ 2 = ‖q t 2 - q t 3‖ ^ 2 := by
    rw [hnorm_sq]
    have h2 : q t 2 = !₂[q2x t, q2y t] := rfl
    have h3 : q t 3 = !₂[4, 0] := rfl
    rw [remark1QuadConfig_2, remark1QuadConfig_3, h2, h3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    have hsub : q2x t - 4 = t - 2 := by dsimp [q2x]; ring
    rw [hsub, hq2y_sq]
    norm_num; ring
  have he30 : ‖remark1QuadConfig 3 - remark1QuadConfig 0‖ ^ 2 = ‖q t 3 - q t 0‖ ^ 2 := by
    rw [hnorm_sq]
    have h0 : q t 0 = !₂[0, 0] := rfl
    have h3 : q t 3 = !₂[4, 0] := rfl
    rw [remark1QuadConfig_3, remark1QuadConfig_0, h3, h0]
  have heq_t : AreFrameworkEquivalent remark1QuadGraph remark1QuadConfig (q t) := by
    rw [areFrameworkEquivalent_iff_norm_sub_sq_eq]
    intro i j hij
    rw [remark1QuadGraph_adj_iff] at hij
    fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;>
      first
        | (exfalso; revert hij; decide)
        | exact he01
        | exact he12
        | exact he23
        | exact he30
        | (rw [norm_sub_rev (remark1QuadConfig _), norm_sub_rev (q t _)];
            first | exact he01 | exact he12 | exact he23 | exact he30)
  have hcong := hδ ht_dist heq_t 0 2
  have h02 := (hnorm_sq (remark1QuadConfig 0) (remark1QuadConfig 2) (q t 0) (q t 2)).mp
    (by rw [hcong])
  have h0 : q t 0 = !₂[0, 0] := rfl
  have h2 : q t 2 = !₂[q2x t, q2y t] := rfl
  rw [remark1QuadConfig_0, remark1QuadConfig_2, h0, h2] at h02
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, neg_sq] at h02
  rw [hq2_sq] at h02
  dsimp [ρsq] at h02
  linarith

/-- Universal rigidity of a projection does not imply global or even local rigidity of the
higher-dimensional lift: the trapezoidal $4$-cycle `remark1QuadConfig` in $\mathbb{R}^2$
affinely spans $\mathbb{R}^2$ and projects orthogonally to a super-stable, universally rigid
stretched $4$-cycle in $\mathbb{R}^1$, yet is neither globally rigid nor locally rigid in
$\mathbb{R}^2$. -/
theorem remark1_proj_universallyRigid_lift_not_globallyRigid :
    affineSpan ℝ (Set.range remark1QuadConfig) = ⊤ ∧
      IsSuperStable remark1QuadGraph (projCoord (by decide : 1 ≤ 2) ∘ remark1QuadConfig) ∧
      IsUniversallyRigid remark1QuadGraph (projCoord (by decide : 1 ≤ 2) ∘ remark1QuadConfig) ∧
      ¬ IsLocallyRigid remark1QuadGraph remark1QuadConfig ∧
      ¬ IsGloballyRigid remark1QuadGraph remark1QuadConfig :=
  ⟨remark1QuadConfig_affineSpan,
   remark1QuadConfig_proj_superStable,
   remark1QuadConfig_proj_superStable.isUniversallyRigid,
   remark1QuadConfig_not_locallyRigid,
   fun hglob ↦ remark1QuadConfig_not_locallyRigid hglob.isLocallyRigid⟩

/-! #### Remark 2: The 8-vertex Y-Snelson framework (super-stable in 3D, not super-stable in 2D) -/

/-- The 8-vertex, 12-edge bipartite cube graph $Q_3$ of the Y-Snelson framework, comprising two
3-stars on $\{0; 1, 2, 3\}$ and $\{4; 5, 6, 7\}$ joined by the 6-cycle
$1 - 5 - 2 - 6 - 3 - 7 - 1$. -/
def ySnelsonGraph : SimpleGraph (Fin 8) where
  Adj i j := s(i, j) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(4, 5), s(4, 6), s(4, 7),
    s(1, 5), s(5, 2), s(2, 6), s(6, 3), s(3, 7), s(7, 1)} : Finset (Sym2 (Fin 8)))
  symm := ⟨fun a b h ↦ by rwa [show s(b, a) = s(a, b) from Sym2.eq_swap]⟩
  loopless := ⟨fun i hii ↦ by fin_cases i <;> revert hii <;> decide⟩

/-- Decidable adjacency relation for `ySnelsonGraph`. -/
instance instDecidableRelYSnelsonGraphAdj : DecidableRel ySnelsonGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (s(i, j) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(4, 5),
    s(4, 6), s(4, 7), s(1, 5), s(5, 2), s(2, 6), s(6, 3), s(3, 7), s(7, 1)} :
    Finset (Sym2 (Fin 8)))))

/-- Definitional unfolding of `ySnelsonGraph`. -/
theorem ySnelsonGraph_def :
    (ySnelsonGraph.Adj : Fin 8 → Fin 8 → Prop) = fun i j ↦
      s(i, j) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(4, 5), s(4, 6), s(4, 7),
        s(1, 5), s(5, 2), s(2, 6), s(6, 3), s(3, 7), s(7, 1)} : Finset (Sym2 (Fin 8))) := rfl

/-- Adjacency characterization of `ySnelsonGraph`. -/
@[simp, grind =] theorem ySnelsonGraph_adj_iff {i j : Fin 8} :
    ySnelsonGraph.Adj i j ↔
      s(i, j) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(4, 5), s(4, 6), s(4, 7),
        s(1, 5), s(5, 2), s(2, 6), s(6, 3), s(3, 7), s(7, 1)} : Finset (Sym2 (Fin 8))) :=
  Iff.rfl

/-- All-integer 3D configuration of the 8-vertex Y-Snelson framework: $\{0, 1, 2, 3\}$ lie on
$z = 1$ and $\{4, 5, 6, 7\}$ lie on $z = -1$, with center vertices $0$ and $4$ projecting onto
$(0, 0)$ in $\mathbb{R}^2$. -/
def ySnelsonConfig3 : Fin 8 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 0, 1], !₂[2, 1, 1], !₂[-1, 1, 1], !₂[-1, -2, 1],
    !₂[0, 0, -1], !₂[1, 0, -1], !₂[0, 1, -1], !₂[-1, -1, -1]]

/-- Definitional unfolding of `ySnelsonConfig3`. -/
theorem ySnelsonConfig3_def :
    ySnelsonConfig3 =
      ![!₂[0, 0, 1], !₂[2, 1, 1], !₂[-1, 1, 1], !₂[-1, -2, 1],
        !₂[0, 0, -1], !₂[1, 0, -1], !₂[0, 1, -1], !₂[-1, -1, -1]] := rfl

private lemma fin3_lp_0 (a b c : ℝ) : (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 0 = a := rfl
private lemma fin3_lp_1 (a b c : ℝ) : (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 1 = b := rfl
private lemma fin3_lp_2 (a b c : ℝ) : (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 2 = c := rfl
private lemma fin3_fn_0 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma fin3_fn_1 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma fin3_fn_2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

private lemma ySnelsonConfig3_0 : ySnelsonConfig3 0 = !₂[0, 0, 1] := rfl
private lemma ySnelsonConfig3_1 : ySnelsonConfig3 1 = !₂[2, 1, 1] := rfl
private lemma ySnelsonConfig3_2 : ySnelsonConfig3 2 = !₂[-1, 1, 1] := rfl
private lemma ySnelsonConfig3_3 : ySnelsonConfig3 3 = !₂[-1, -2, 1] := rfl
private lemma ySnelsonConfig3_4 : ySnelsonConfig3 4 = !₂[0, 0, -1] := rfl
private lemma ySnelsonConfig3_5 : ySnelsonConfig3 5 = !₂[1, 0, -1] := rfl
private lemma ySnelsonConfig3_6 : ySnelsonConfig3 6 = !₂[0, 1, -1] := rfl
private lemma ySnelsonConfig3_7 : ySnelsonConfig3 7 = !₂[-1, -1, -1] := rfl

/-- Symmetric integer equilibrium stress on `(ySnelsonGraph, ySnelsonConfig3)`: $+1$ on
$\{0, 1\}, \{0, 2\}, \{0, 3\}$, $+3$ on $\{4, 5\}, \{4, 6\}, \{4, 7\}$, $+1$ on
$\{1, 5\}, \{2, 6\}, \{3, 7\}$, $-1$ on $\{5, 2\}, \{6, 3\}, \{7, 1\}$, and $0$ elsewhere. -/
def ySnelsonStress (i j : Fin 8) : ℝ :=
  if s(i, j) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 5), s(2, 6), s(3, 7)} :
      Finset (Sym2 (Fin 8))) then 1
  else if s(i, j) ∈ ({s(4, 5), s(4, 6), s(4, 7)} : Finset (Sym2 (Fin 8))) then 3
  else if s(i, j) ∈ ({s(5, 2), s(6, 3), s(7, 1)} : Finset (Sym2 (Fin 8))) then -1
  else 0

/-- Definitional unfolding of `ySnelsonStress`. -/
theorem ySnelsonStress_def (i j : Fin 8) :
    ySnelsonStress i j =
      if s(i, j) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 5), s(2, 6), s(3, 7)} :
          Finset (Sym2 (Fin 8))) then 1
      else if s(i, j) ∈ ({s(4, 5), s(4, 6), s(4, 7)} : Finset (Sym2 (Fin 8))) then 3
      else if s(i, j) ∈ ({s(5, 2), s(6, 3), s(7, 1)} : Finset (Sym2 (Fin 8))) then -1
      else 0 := rfl

private lemma isFrameworkStress_ySnelsonStress :
    IsFrameworkStress ySnelsonGraph ySnelsonStress := by
  refine ⟨fun i j ↦ by simp [ySnelsonStress, Sym2.eq_swap], fun i j hnot ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    first | exact (hnot (by decide)).elim | simp [ySnelsonStress]

private lemma sum_univ_eight_ySnelsonStress (i : Fin 8) (f : Fin 8 → ℝ) :
    ∑ j : Fin 8, ySnelsonStress i j * f j =
      match i with
      | 0 => f 1 + f 2 + f 3
      | 1 => f 0 + f 5 - f 7
      | 2 => f 0 - f 5 + f 6
      | 3 => f 0 - f 6 + f 7
      | 4 => 3 * f 5 + 3 * f 6 + 3 * f 7
      | 5 => 3 * f 4 + f 1 - f 2
      | 6 => 3 * f 4 + f 2 - f 3
      | 7 => 3 * f 4 + f 3 - f 1 := by
  fin_cases i <;>
    simp only [Fin.sum_univ_eight, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp [ySnelsonStress] <;>
    ring

/-- `ySnelsonStress` is an equilibrium stress of `(ySnelsonGraph, ySnelsonConfig3)`. -/
theorem isEquilibriumStress_ySnelsonConfig3 :
    IsEquilibriumStress ySnelsonGraph ySnelsonConfig3 ySnelsonStress := by
  refine ⟨isFrameworkStress_ySnelsonStress, fun i ↦ ?_⟩
  ext r
  have hsum : (∑ j : Fin 8, ySnelsonStress i j • (ySnelsonConfig3 i - ySnelsonConfig3 j)) r =
      ∑ j : Fin 8, ySnelsonStress i j * (ySnelsonConfig3 i r - ySnelsonConfig3 j r) := by
    simp [smul_eq_mul]
  rw [hsum, sum_univ_eight_ySnelsonStress, PiLp.zero_apply]
  fin_cases i <;> fin_cases r <;>
    simp [ySnelsonConfig3_0, ySnelsonConfig3_1, ySnelsonConfig3_2, ySnelsonConfig3_3,
      ySnelsonConfig3_4, ySnelsonConfig3_5, ySnelsonConfig3_6, ySnelsonConfig3_7,
      fin3_lp_0, fin3_lp_1, fin3_lp_2] <;>
    norm_num

private lemma dotProduct_stressMatrix_ySnelsonStress_eq (x : Fin 8 → ℝ) :
    x ⬝ᵥ (stressMatrix ySnelsonStress *ᵥ x) =
      3 * (x 0 - (x 1 + x 2 + x 3) / 3) ^ 2 +
      (2 / 3) * (x 1 - x 2 / 2 - x 3 / 2 - 3 * x 5 / 2 + 3 * x 7 / 2) ^ 2 +
      (1 / 2) * (x 2 - x 3 + x 5 - 2 * x 6 + x 7) ^ 2 +
      9 * (x 4 - (x 5 + x 6 + x 7) / 3) ^ 2 := by
  rw [isFrameworkStress_ySnelsonStress.dotProduct_stressMatrix_mulVec x, Fin.sum_univ_eight]
  simp only [sum_univ_eight_ySnelsonStress]
  ring

/-- The stress matrix of `ySnelsonStress` is positive semidefinite. -/
theorem posSemidef_stressMatrix_ySnelsonStress :
    (stressMatrix ySnelsonStress).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr isFrameworkStress_ySnelsonStress.isSymm_stressMatrix,
    fun x ↦ ?_⟩
  change 0 ≤ x ⬝ᵥ (stressMatrix ySnelsonStress *ᵥ x)
  rw [dotProduct_stressMatrix_ySnelsonStress_eq]
  positivity

private lemma affineSpan_ySnelsonConfig3 :
    affineSpan ℝ (Set.range ySnelsonConfig3) = ⊤ := by
  have hspan : Submodule.span ℝ (Set.range fun j : Fin 8 ↦
      ySnelsonConfig3 j - ySnelsonConfig3 0) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ((v 0 + v 1 + v 2 / 2) / 3) • (ySnelsonConfig3 1 - ySnelsonConfig3 0) +
        ((-v 0 + 2 * v 1 - v 2 / 2) / 3) • (ySnelsonConfig3 2 - ySnelsonConfig3 0) +
        (-v 2 / 2) • (ySnelsonConfig3 5 - ySnelsonConfig3 0) := by
      ext k
      fin_cases k <;>
        simp [ySnelsonConfig3_0, ySnelsonConfig3_1, ySnelsonConfig3_2, ySnelsonConfig3_5] <;>
        ring
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨5, rfl⟩))
  refine AffineSubspace.ext_of_direction_eq ?_
    ⟨ySnelsonConfig3 0, mem_affineSpan ℝ ⟨0, rfl⟩, AffineSubspace.mem_top _ _ _⟩
  rw [direction_affineSpan, AffineSubspace.direction_top,
    vectorSpan_range_eq_span_range_vsub_right ℝ ySnelsonConfig3 0]
  exact hspan

private lemma ySnelson_ker_zero {x : Fin 8 → ℝ}
    (hx : x ⬝ᵥ (stressMatrix ySnelsonStress *ᵥ x) = 0)
    (hx3 : x 3 = 0) (hx5 : x 5 = 0) (hx6 : x 6 = 0) (hx7 : x 7 = 0) : x = 0 := by
  rw [dotProduct_stressMatrix_ySnelsonStress_eq] at hx
  have h0 : 0 ≤ 3 * (x 0 - (x 1 + x 2 + x 3) / 3) ^ 2 := by positivity
  have h1 : 0 ≤ (2 / 3 : ℝ) *
      (x 1 - x 2 / 2 - x 3 / 2 - 3 * x 5 / 2 + 3 * x 7 / 2) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * (x 2 - x 3 + x 5 - 2 * x 6 + x 7) ^ 2 := by positivity
  have h4 : 0 ≤ 9 * (x 4 - (x 5 + x 6 + x 7) / 3) ^ 2 := by positivity
  have hs0 : x 0 - (x 1 + x 2 + x 3) / 3 = 0 := by
    nlinarith [sq_nonneg (x 0 - (x 1 + x 2 + x 3) / 3)]
  have hs1 : x 1 - x 2 / 2 - x 3 / 2 - 3 * x 5 / 2 + 3 * x 7 / 2 = 0 := by
    nlinarith [sq_nonneg (x 1 - x 2 / 2 - x 3 / 2 - 3 * x 5 / 2 + 3 * x 7 / 2)]
  have hs2 : x 2 - x 3 + x 5 - 2 * x 6 + x 7 = 0 := by
    nlinarith [sq_nonneg (x 2 - x 3 + x 5 - 2 * x 6 + x 7)]
  have hs4 : x 4 - (x 5 + x 6 + x 7) / 3 = 0 := by
    nlinarith [sq_nonneg (x 4 - (x 5 + x 6 + x 7) / 3)]
  have hx4 : x 4 = 0 := by linarith
  have hx2 : x 2 = 0 := by linarith
  have hx1 : x 1 = 0 := by linarith
  have hx0 : x 0 = 0 := by linarith
  ext i
  fin_cases i <;> assumption

/-- The stress matrix of `ySnelsonStress` has rank $8 - 3 - 1 = 4$. -/
theorem rank_stressMatrix_ySnelsonStress :
    (stressMatrix ySnelsonStress).rank = 4 := by
  let M : Matrix (Fin 8) (Fin 8) ℝ := stressMatrix ySnelsonStress
  have hle : M.rank ≤ 4 := by
    have h := rank_stressMatrix_le_card_sub_succ affineSpan_ySnelsonConfig3
      isEquilibriumStress_ySnelsonConfig3
    rw [Fintype.card_fin] at h
    exact h
  let proj : LinearMap.ker M.mulVecLin →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun x ↦ ![x.1 3, x.1 5, x.1 6, x.1 7]
      map_add' := fun x y ↦ by ext k; fin_cases k <;> rfl
      map_smul' := fun c x ↦ by ext k; fin_cases k <;> rfl }
  have hker_proj : LinearMap.ker proj = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hdot : x.1 ⬝ᵥ (M *ᵥ x.1) = 0 := by
      rw [show M *ᵥ x.1 = 0 from x.2, dotProduct_zero]
    exact Subtype.ext (ySnelson_ker_zero hdot (congr_fun hx 0) (congr_fun hx 1)
      (congr_fun hx 2) (congr_fun hx 3))
  have hker_le : Module.finrank ℝ (LinearMap.ker M.mulVecLin) ≤ 4 := by
    have hinj : Function.Injective proj := LinearMap.ker_eq_bot.mp hker_proj
    have hfin := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfin
  have hrn : M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 8 := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    change M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) =
      Module.finrank ℝ (Fin 8 → ℝ) at h
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  change M.rank = 4
  omega

/-- The edge directions of `(ySnelsonGraph, ySnelsonConfig3)` do not lie on a conic at
infinity. -/
theorem not_onConicAtInfinity_ySnelsonConfig3 :
    ¬ OnConicAtInfinity ySnelsonGraph ySnelsonConfig3 := by
  rintro ⟨Q, hQne, hQsymm, hadj⟩
  have hquad : ∀ {i j : Fin 8}, ySnelsonGraph.Adj i j →
      (ySnelsonConfig3 i - ySnelsonConfig3 j).ofLp ⬝ᵥ
        (Q *ᵥ (ySnelsonConfig3 i - ySnelsonConfig3 j).ofLp) = 0 := fun hij ↦ hadj hij
  have e01 := hquad (show ySnelsonGraph.Adj 0 1 by decide)
  have e02 := hquad (show ySnelsonGraph.Adj 0 2 by decide)
  have e03 := hquad (show ySnelsonGraph.Adj 0 3 by decide)
  have e15 := hquad (show ySnelsonGraph.Adj 1 5 by decide)
  have e52 := hquad (show ySnelsonGraph.Adj 5 2 by decide)
  have e26 := hquad (show ySnelsonGraph.Adj 2 6 by decide)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, PiLp.sub_apply,
    ySnelsonConfig3_0, ySnelsonConfig3_1, ySnelsonConfig3_2, ySnelsonConfig3_3,
    ySnelsonConfig3_5, ySnelsonConfig3_6, fin3_fn_0, fin3_fn_1, fin3_fn_2]
    at e01 e02 e03 e15 e52 e26
  have h10 : Q 1 0 = Q 0 1 := (hQsymm.apply 1 0).symm
  have h20 : Q 2 0 = Q 0 2 := (hQsymm.apply 2 0).symm
  have h21 : Q 2 1 = Q 1 2 := (hQsymm.apply 2 1).symm
  rw [h10] at e01 e02 e03 e15 e52 e26
  rw [h20, h21] at e15 e52 e26
  have q00 : Q 0 0 = 0 := by linarith
  have q01 : Q 0 1 = 0 := by linarith
  have q11 : Q 1 1 = 0 := by linarith
  rw [q00, q01, q11] at e15 e52 e26
  have q02 : Q 0 2 = 0 := by linarith
  have q12 : Q 1 2 = 0 := by linarith
  have q22 : Q 2 2 = 0 := by linarith
  have hQ : ∀ r s : Fin 3, Q r s = 0 := fun r s ↦ by
    fin_cases r <;> fin_cases s <;> simp [h10, h20, h21, q00, q01, q02, q11, q12, q22]
  exact hQne (Matrix.ext hQ)

/-- `(ySnelsonGraph, ySnelsonConfig3)` is super-stable in $\mathbb{R}^3$. -/
theorem isSuperStable_ySnelsonConfig3 :
    IsSuperStable ySnelsonGraph ySnelsonConfig3 :=
  ⟨ySnelsonStress, isEquilibriumStress_ySnelsonConfig3, posSemidef_stressMatrix_ySnelsonStress,
    by rw [rank_stressMatrix_ySnelsonStress, Fintype.card_fin],
    not_onConicAtInfinity_ySnelsonConfig3⟩

/-- `(ySnelsonGraph, ySnelsonConfig3)` is universally rigid in $\mathbb{R}^3$. -/
theorem isUniversallyRigid_ySnelsonConfig3 :
    IsUniversallyRigid ySnelsonGraph ySnelsonConfig3 :=
  isSuperStable_ySnelsonConfig3.isUniversallyRigid

/-- Orthogonal projection of the 3D Y-Snelson framework onto $\mathbb{R}^2$ (where the two
center vertices $0$ and $4$ both project to $(0, 0)$). -/
noncomputable def ySnelsonConfig2 : Fin 8 → EuclideanSpace ℝ (Fin 2) :=
  projCoord (by decide : 2 ≤ 3) ∘ ySnelsonConfig3

/-- Definitional unfolding of `ySnelsonConfig2`. -/
theorem ySnelsonConfig2_def :
    ySnelsonConfig2 = projCoord (by decide : 2 ≤ 3) ∘ ySnelsonConfig3 := rfl

private lemma ySnelsonConfig2_affineSpan :
    affineSpan ℝ (Set.range ySnelsonConfig2) = ⊤ :=
  affineSpan_range_comp_projCoord (by decide : 2 ≤ 3) affineSpan_ySnelsonConfig3

/-- The 2D projected Y-Snelson framework `(ySnelsonGraph, ySnelsonConfig2)` is universally
rigid. -/
theorem isUniversallyRigid_ySnelsonConfig2 :
    IsUniversallyRigid ySnelsonGraph ySnelsonConfig2 :=
  cor_universal_projection (by decide : 2 ≤ 3) isUniversallyRigid_ySnelsonConfig3

private lemma ySnelsonConfig2_coord0 (i : Fin 8) :
    ySnelsonConfig2 i 0 = ySnelsonConfig3 i 0 := rfl

private lemma ySnelsonConfig2_coord1 (i : Fin 8) :
    ySnelsonConfig2 i 1 = ySnelsonConfig3 i 1 := rfl

/-- The equilibrium stress space of `(ySnelsonGraph, ySnelsonConfig2)` is 1-dimensional: every
equilibrium stress $\omega$ is a scalar multiple of `ySnelsonStress`. -/
theorem eq_smul_ySnelsonStress_of_isEquilibriumStress_ySnelsonConfig2
    {ω : Fin 8 → Fin 8 → ℝ}
    (hω : IsEquilibriumStress ySnelsonGraph ySnelsonConfig2 ω) :
    ω = (ω 0 3) • ySnelsonStress := by
  have heq : ∀ i : Fin 8, ∀ r : Fin 2,
      ∑ j : Fin 8, ω i j * (ySnelsonConfig2 i r - ySnelsonConfig2 j r) = 0 := fun i r ↦ by
    simpa [PiLp.sub_apply, smul_eq_mul] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z r)
      (hω.2 i)
  have hz : ∀ {a b : Fin 8}, ¬ ySnelsonGraph.Adj a b → ω a b = 0 :=
    fun hij ↦ hω.1.eq_zero_of_not_adj hij
  have hsym : ∀ a b : Fin 8, ω a b = ω b a := hω.1.symm
  have h00 := heq 0 0
  have h01 := heq 0 1
  have h10 := heq 1 0
  have h11 := heq 1 1
  have h20 := heq 2 0
  have h21 := heq 2 1
  have h30 := heq 3 0
  have h31 := heq 3 1
  have h50 := heq 5 0
  have h61 := heq 6 1
  have h70 := heq 7 0
  simp only [Fin.sum_univ_eight,
    ySnelsonConfig2_coord0, ySnelsonConfig2_coord1, ySnelsonConfig3_0, ySnelsonConfig3_1,
    ySnelsonConfig3_2, ySnelsonConfig3_3, ySnelsonConfig3_4, ySnelsonConfig3_5, ySnelsonConfig3_6,
    ySnelsonConfig3_7, fin3_lp_0, fin3_lp_1] at h00 h01 h10 h11 h20 h21 h30 h31 h50 h61 h70
  rw [hz (by decide : ¬ ySnelsonGraph.Adj 0 5), hz (by decide : ¬ ySnelsonGraph.Adj 0 6),
    hz (by decide : ¬ ySnelsonGraph.Adj 0 7)] at h00 h01
  rw [hz (by decide : ¬ ySnelsonGraph.Adj 1 2), hz (by decide : ¬ ySnelsonGraph.Adj 1 3),
    hz (by decide : ¬ ySnelsonGraph.Adj 1 4), hz (by decide : ¬ ySnelsonGraph.Adj 1 6)] at h10 h11
  rw [hz (by decide : ¬ ySnelsonGraph.Adj 2 1), hz (by decide : ¬ ySnelsonGraph.Adj 2 3),
    hz (by decide : ¬ ySnelsonGraph.Adj 2 4), hz (by decide : ¬ ySnelsonGraph.Adj 2 7)] at h20 h21
  rw [hz (by decide : ¬ ySnelsonGraph.Adj 3 1), hz (by decide : ¬ ySnelsonGraph.Adj 3 2),
    hz (by decide : ¬ ySnelsonGraph.Adj 3 4), hz (by decide : ¬ ySnelsonGraph.Adj 3 5)] at h30 h31
  rw [hz (by decide : ¬ ySnelsonGraph.Adj 5 0), hz (by decide : ¬ ySnelsonGraph.Adj 5 3),
    hz (by decide : ¬ ySnelsonGraph.Adj 5 6), hz (by decide : ¬ ySnelsonGraph.Adj 5 7)] at h50
  rw [hz (by decide : ¬ ySnelsonGraph.Adj 6 0), hz (by decide : ¬ ySnelsonGraph.Adj 6 1),
    hz (by decide : ¬ ySnelsonGraph.Adj 6 5), hz (by decide : ¬ ySnelsonGraph.Adj 6 7)] at h61
  rw [hz (by decide : ¬ ySnelsonGraph.Adj 7 0), hz (by decide : ¬ ySnelsonGraph.Adj 7 2),
    hz (by decide : ¬ ySnelsonGraph.Adj 7 5), hz (by decide : ¬ ySnelsonGraph.Adj 7 6)] at h70
  have w10 : ω 1 0 = ω 0 1 := hsym 1 0
  have w20 : ω 2 0 = ω 0 2 := hsym 2 0
  have w30 : ω 3 0 = ω 0 3 := hsym 3 0
  have w51 : ω 5 1 = ω 1 5 := hsym 5 1
  have w52 : ω 5 2 = ω 2 5 := hsym 5 2
  have w62 : ω 6 2 = ω 2 6 := hsym 6 2
  have w63 : ω 6 3 = ω 3 6 := hsym 6 3
  have w71 : ω 7 1 = ω 1 7 := hsym 7 1
  have w73 : ω 7 3 = ω 3 7 := hsym 7 3
  have w45 : ω 4 5 = ω 5 4 := hsym 4 5
  have w46 : ω 4 6 = ω 6 4 := hsym 4 6
  have w47 : ω 4 7 = ω 7 4 := hsym 4 7
  have e01 : ω 0 1 = ω 0 3 := by linarith
  have e02 : ω 0 2 = ω 0 3 := by linarith
  have e15 : ω 1 5 = ω 0 3 := by linarith
  have e17 : ω 1 7 = -ω 0 3 := by linarith
  have e25 : ω 2 5 = -ω 0 3 := by linarith
  have e26 : ω 2 6 = ω 0 3 := by linarith
  have e36 : ω 3 6 = -ω 0 3 := by linarith
  have e37 : ω 3 7 = ω 0 3 := by linarith
  have e54 : ω 5 4 = 3 * ω 0 3 := by linarith
  have e64 : ω 6 4 = 3 * ω 0 3 := by linarith
  have e74 : ω 7 4 = 3 * ω 0 3 := by linarith
  have e10 : ω 1 0 = ω 0 3 := (hsym 1 0).trans e01
  have e20 : ω 2 0 = ω 0 3 := (hsym 2 0).trans e02
  have e30 : ω 3 0 = ω 0 3 := hsym 3 0
  have e51 : ω 5 1 = ω 0 3 := (hsym 5 1).trans e15
  have e71 : ω 7 1 = -ω 0 3 := (hsym 7 1).trans e17
  have e52 : ω 5 2 = -ω 0 3 := (hsym 5 2).trans e25
  have e62 : ω 6 2 = ω 0 3 := (hsym 6 2).trans e26
  have e63 : ω 6 3 = -ω 0 3 := (hsym 6 3).trans e36
  have e73 : ω 7 3 = ω 0 3 := (hsym 7 3).trans e37
  have e45 : ω 4 5 = 3 * ω 0 3 := (hsym 4 5).trans e54
  have e46 : ω 4 6 = 3 * ω 0 3 := (hsym 4 6).trans e64
  have e47 : ω 4 7 = 3 * ω 0 3 := (hsym 4 7).trans e74
  clear h00 h01 h10 h11 h20 h21 h30 h31 h50 h61 h70
    w10 w20 w30 w51 w52 w62 w63 w71 w73 w45 w46 w47 heq
  ext i j
  by_cases hadj : ySnelsonGraph.Adj i j
  · fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hadj (by decide)
        | (simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            e01, e02, e15, e17, e25, e26, e36, e37, e54, e64, e74,
            e10, e20, e30, e51, e71, e52, e62, e63, e73, e45, e46, e47];
            simp [ySnelsonStress, mul_comm])
  · have hs0 : ySnelsonStress i j = 0 :=
      isFrameworkStress_ySnelsonStress.eq_zero_of_not_adj hadj
    simp only [Pi.smul_apply, smul_eq_mul, hz hadj, hs0, mul_zero]

/-- The 2D projected Y-Snelson framework `(ySnelsonGraph, ySnelsonConfig2)` is not super-stable
in $\mathbb{R}^2$, since every equilibrium stress matrix has rank at most $4 < 8 - 2 - 1 = 5$. -/
theorem not_isSuperStable_ySnelsonConfig2 :
    ¬ IsSuperStable ySnelsonGraph ySnelsonConfig2 := by
  rintro ⟨ω, hω, _, hrank, _⟩
  rw [eq_smul_ySnelsonStress_of_isEquilibriumStress_ySnelsonConfig2 hω, stressMatrix_smul,
    Fintype.card_fin] at hrank
  have hrange : LinearMap.range (ω 0 3 • stressMatrix ySnelsonStress).mulVecLin ≤
      LinearMap.range (stressMatrix ySnelsonStress).mulVecLin := by
    rintro y ⟨v, rfl⟩
    refine ⟨ω 0 3 • v, ?_⟩
    simp
  have hle : (ω 0 3 • stressMatrix ySnelsonStress).rank ≤ (stressMatrix ySnelsonStress).rank :=
    Submodule.finrank_mono hrange
  rw [rank_stressMatrix_ySnelsonStress] at hle
  omega

/-- Combined 3D-to-2D Y-Snelson separation witness: `(ySnelsonGraph, ySnelsonConfig3)` is
super-stable in $\mathbb{R}^3$, and its 2D orthogonal projection `ySnelsonConfig2` affinely
spans $\mathbb{R}^2$ and is universally rigid in $\mathbb{R}^2$, yet is not super-stable in
$\mathbb{R}^2$. -/
theorem remark2_ySnelson_universallyRigid_not_superStable :
    IsSuperStable ySnelsonGraph ySnelsonConfig3 ∧
      affineSpan ℝ (Set.range ySnelsonConfig2) = ⊤ ∧
      IsUniversallyRigid ySnelsonGraph ySnelsonConfig2 ∧
      ¬ IsSuperStable ySnelsonGraph ySnelsonConfig2 :=
  ⟨isSuperStable_ySnelsonConfig3, ySnelsonConfig2_affineSpan,
    isUniversallyRigid_ySnelsonConfig2, not_isSuperStable_ySnelsonConfig2⟩

/-! #### Remark 3: Local and infinitesimal rigidity under orthogonal projections -/

/-- Orthogonal coordinate projection $\mathbb{R}^D \to \mathbb{R}^d$ ($d \le D$) preserves local
rigidity. -/
theorem remark3_local_projection {ι : Type*} {D d : ℕ} (hle : d ≤ D)
    {G : SimpleGraph ι} {pHat : ι → EuclideanSpace ℝ (Fin D)} (hloc : IsLocallyRigid G pHat) :
    IsLocallyRigid G (projCoord hle ∘ pHat) :=
  hloc.comp_projCoord hle

/-- Orthogonal projection onto a subspace $W \subseteq V$ preserves local rigidity. -/
theorem remark3_local_projection_subspace {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    {G : SimpleGraph ι} {pHat : ι → V} (hloc : IsLocallyRigid G pHat) :
    IsLocallyRigid G (W.orthogonalProjectionOnto ∘ pHat) :=
  hloc.comp_orthogonalProjectionOnto W

/-- Under the full affine-span convention $\mathrm{aff}(p(\iota)) = \mathbb{R}^D$, orthogonal
coordinate projection $\mathbb{R}^D \to \mathbb{R}^d$ ($d \le D$) preserves infinitesimal
rigidity. -/
theorem remark3_infinitesimal_projection {ι : Type*} {D d : ℕ} (hle : d ≤ D)
    {G : SimpleGraph ι} {pHat : ι → EuclideanSpace ℝ (Fin D)}
    (hrig : IsInfinitesimallyRigid G pHat) (hspan : affineSpan ℝ (Set.range pHat) = ⊤) :
    IsInfinitesimallyRigid G (projCoord hle ∘ pHat) :=
  hrig.comp_projCoord_of_affineSpan_eq_top hle hspan

/-- Under the full affine-span convention $\mathrm{aff}(p(\iota)) = V$, orthogonal projection
onto any subspace $W \subseteq V$ preserves infinitesimal rigidity. -/
theorem remark3_infinitesimal_projection_subspace {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    {G : SimpleGraph ι} {pHat : ι → V} (hrig : IsInfinitesimallyRigid G pHat)
    (hspan : affineSpan ℝ (Set.range pHat) = ⊤) :
    IsInfinitesimallyRigid G (W.orthogonalProjectionOnto ∘ pHat) :=
  hrig.comp_orthogonalProjectionOnto_of_affineSpan_eq_top W hspan

/-- Local rigidity and (for affinely spanning configurations) infinitesimal rigidity both descend
under orthogonal coordinate projections $\mathbb{R}^D \to \mathbb{R}^d$ ($d \le D$). -/
theorem remark3_local_infinitesimal_projections {ι : Type*} {D d : ℕ} (hle : d ≤ D)
    {G : SimpleGraph ι} {pHat : ι → EuclideanSpace ℝ (Fin D)} :
    (IsLocallyRigid G pHat → IsLocallyRigid G (projCoord hle ∘ pHat)) ∧
      (affineSpan ℝ (Set.range pHat) = ⊤ → IsInfinitesimallyRigid G pHat →
        IsInfinitesimallyRigid G (projCoord hle ∘ pHat)) :=
  ⟨fun hloc ↦ hloc.comp_projCoord hle,
   fun hspan hrig ↦ hrig.comp_projCoord_of_affineSpan_eq_top hle hspan⟩

/-- Sharpness of the affine-span hypothesis for infinitesimal rigidity under orthogonal
projections: $(K_2, ((0, 0), (0, 1)))$ is infinitesimally rigid in $\mathbb{R}^2$, whereas its
orthogonal projection onto $\mathbb{R}^1$ collapses both vertices to $0$ and is not
infinitesimally rigid. -/
theorem remark3_sharpness_verticalK2 :
    ∃ pHat : Fin 2 → EuclideanSpace ℝ (Fin 2),
      IsInfinitesimallyRigid (⊤ : SimpleGraph (Fin 2)) pHat ∧
      ¬ IsInfinitesimallyRigid (⊤ : SimpleGraph (Fin 2))
        (projCoord (by decide : 1 ≤ 2) ∘ pHat) :=
  not_isInfinitesimallyRigid_projCoord_verticalK2

/-! #### Remark 4: Affine and linear invariance of universal rigidity -/

/-- Universal rigidity is preserved under arbitrary (possibly singular) linear maps between
finite-dimensional real inner product spaces. -/
theorem remark4_linear_invariance {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {G : SimpleGraph ι} {p : ι → E}
    (T : E →ₗ[ℝ] F) (hur : IsUniversallyRigid G p) :
    IsUniversallyRigid G (T ∘ p) :=
  hur.comp_linearMap T

/-- Universal rigidity is preserved under arbitrary (possibly singular) affine maps between
finite-dimensional real inner product spaces. -/
theorem remark4_affine_invariance {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {G : SimpleGraph ι} {p : ι → E}
    (A : E →ᵃ[ℝ] F) (hur : IsUniversallyRigid G p) :
    IsUniversallyRigid G (A ∘ p) :=
  hur.comp_affineMap A

/-- Invertible affine maps between finite-dimensional real inner product spaces preserve and
reflect universal rigidity. -/
theorem remark4_affineEquiv_invariance_iff {ι E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {G : SimpleGraph ι} {p : ι → E}
    (A : E ≃ᵃ[ℝ] F) :
    IsUniversallyRigid G (A ∘ p) ↔ IsUniversallyRigid G p :=
  ⟨fun h ↦ by
    have hcomp : A.symm ∘ (A ∘ p) = p := funext fun i ↦ A.symm_apply_apply (p i)
    rw [← hcomp]
    exact h.comp_affineMap A.symm.toAffineMap,
   fun h ↦ h.comp_affineMap A.toAffineMap⟩

/-! #### Remark 5: Projective invariance of super-stability vs. universal rigidity

Remark 5 notes from `[CGT17, Cor. 4.8 & Figs. 8–9]` that super-stability is invariant under
invertible projective transformations sending no vertices to infinity, whereas universal rigidity is
not preserved in general. -/

/-! #### Remark 6: Projection-stress test for universal rigidity -/

/-- Projection-stress test for universal rigidity: if $(G, p)$ in $\mathbb{R}^d$ shares a
positive-semidefinite equilibrium stress $\omega$ of rank $|\iota| - D - 1$ with a configuration
$(G, \hat p)$ in $\mathbb{R}^D$ whose edge directions do not lie on a conic at infinity, then
$(G, p)$ is universally rigid. -/
theorem remark6_projection_stress_test {ι : Type*} [Fintype ι] [DecidableEq ι] {D d : ℕ}
    {G : SimpleGraph ι} {pHat : ι → EuclideanSpace ℝ (Fin D)}
    {p : ι → EuclideanSpace ℝ (Fin d)} {ω : ι → ι → ℝ}
    (hpHatω : IsEquilibriumStress G pHat ω) (hpsd : (stressMatrix ω).PosSemidef)
    (hrank : (stressMatrix ω).rank + D + 1 = Fintype.card ι)
    (hconic : ¬ OnConicAtInfinity G pHat) (hpω : IsEquilibriumStress G p ω) :
    IsUniversallyRigid G p :=
  isUniversallyRigid_of_posSemidef_stressMatrix_le_rank hpHatω hpsd hrank hconic hpω

/-- Sanity witness for the projection-stress test: `(ySnelsonGraph, ySnelsonConfig2)` is
certified universally rigid directly from `ySnelsonConfig3` and `ySnelsonStress` without using
maximal planar rank. -/
theorem remark6_ySnelson_witness :
    IsEquilibriumStress ySnelsonGraph ySnelsonConfig2 ySnelsonStress ∧
      IsUniversallyRigid ySnelsonGraph ySnelsonConfig2 := by
  have hp2ω : IsEquilibriumStress ySnelsonGraph ySnelsonConfig2 ySnelsonStress := by
    refine ⟨isFrameworkStress_ySnelsonStress, fun i ↦ ?_⟩
    have h3 := congrArg (projCoord (by decide : 2 ≤ 3)) (isEquilibriumStress_ySnelsonConfig3.2 i)
    rw [map_sum, map_zero] at h3
    simpa [ySnelsonConfig2, map_smul, map_sub] using h3
  exact ⟨hp2ω, remark6_projection_stress_test isEquilibriumStress_ySnelsonConfig3
    posSemidef_stressMatrix_ySnelsonStress
    (by rw [rank_stressMatrix_ySnelsonStress, Fintype.card_fin])
    not_onConicAtInfinity_ySnelsonConfig3 hp2ω⟩

end Remarks

end Papers.arxiv_2104_01892
