module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Pogorzelski, Christoph Richard,
   Nicolae Strungaru, "Leptin densities in amenable groups", arXiv:2107.04760,
   https://arxiv.org/abs/2107.04760, DOI: https://doi.org/10.1007/s00041-022-09978-8. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04760.LeptinDensity
public import Papers.arxiv_2107_04760.UniformLattices

import PaperLib.GroupTheory.ArithmeticLattice.Lattice

/-!
# Leptin Densities for Uniform Lattices and Gröchenig–Kutyniok–Seip Densities

This module formalizes Section 6 (up to Proposition 6.1) and Appendix C of *Leptin densities in
amenable groups* by Felix Pogorzelski, Christoph Richard, and Nicolae Strungaru
(`arXiv:2107.04760`), proved under standard Lean axioms.

Given a locally compact Hausdorff Borel group $G$ with left Haar measure $m$ and a uniform lattice
$\Gamma \le G$, we establish:
1. **Delone properties of uniform lattices**: discrete subgroups are left and right uniformly
   discrete, cocompact subgroups are left and right relatively dense, and $\delta_\Gamma$
   (`pointMeasure (Γ : Set G)`) is a Delone measure for any uniform lattice $\Gamma$.
2. **Fundamental-domain tile comparison inequalities**: for any strict left fundamental domain $F$
   of discrete $\Gamma \le G$ under unimodular $m$ and $K = \overline{F^{-1} F} \in \mathcal{K}(G)$,
   every compact $A \subseteq G$ satisfies $m(A) \le m(F) \cdot \delta_\Gamma(K A)$ and
   $m(F) \cdot \delta_\Gamma(A) \le m(K A)$, hence $m(F)^{-1} \le L_{\delta_\Gamma}^-$ and
   $L_{\delta_\Gamma}^+ \le m(F)^{-1}$ without assuming amenability.
3. **Leptin density of a uniform lattice**: on amenable $G$, any countable uniform lattice $\Gamma$
   has positive finite Leptin density $L_\Gamma = \mathrm{covol}(\Gamma)^{-1} = m(F)^{-1}$ for any
   strict left or right fundamental domain $F$; conversely, $\delta_\Gamma$ admits a Leptin density
   if and only if $G$ is amenable.
4. **Gröchenig–Kutyniok–Seip (GKS) densities**: the asymptotic preorder $\mu \le_{\mathrm{GKS}} \nu$
   (`GKSPreorder`), GKS densities $\mathcal{D}_\nu^\mp$ (`lowerGKSDensity`, `upperGKSDensity`), and
   $\mathrm{covol}(\Gamma)^{-1} \cdot \mathcal{D}_\nu^\mp = L_\nu^\mp$ (hence
   $L_\Gamma \cdot \mathcal{D}_\nu^\mp = L_\nu^\mp$ whenever $L_\Gamma$ exists).

## Main declarations

- **Lattice Delone properties**: `isRightUniformlyDiscrete_of_discrete_subgroup`,
  `isLeftUniformlyDiscrete_of_discrete_subgroup`, `isLocallyFiniteSet_of_discrete_subgroup`,
  `isRightRelativelyDense_of_isCocompact`, `isLeftRelativelyDense_of_isCocompact`,
  `isDeloneMeasure_pointMeasure_of_isUniformLattice`.
- **Fundamental-domain tile bounds**: `IsLeftFundamentalDomain.closure_inv_mul_mem_compactSets`,
  `IsLeftFundamentalDomain.closure_inv_mul_mem_posCompactSets`,
  `IsLeftFundamentalDomain.exists_finset_inv_mul_sandwich`,
  `measure_le_measure_mul_pointMeasure_closure_inv_mul`,
  `measure_mul_pointMeasure_le_measure_closure_inv_mul`,
  `inv_measure_le_lowerLeptinDensity_pointMeasure`,
  `upperLeptinDensity_pointMeasure_le_inv_measure`,
  `inv_covolume_le_lowerLeptinDensity_pointMeasure`,
  `upperLeptinDensity_pointMeasure_le_inv_covolume`.
- **Uniform-lattice Leptin density**: `inv_covolume_pos_of_isUniformLattice`,
  `inv_covolume_lt_top_of_isUniformLattice`, `lowerLeptinDensity_pointMeasure_isUniformLattice`,
  `upperLeptinDensity_pointMeasure_isUniformLattice`,
  `hasLeptinDensity_pointMeasure_isUniformLattice`,
  `IsLeftFundamentalDomain.hasLeptinDensity_pointMeasure`,
  `IsRightFundamentalDomain.hasLeptinDensity_pointMeasure`,
  `hasLeptinDensity_pointMeasure_iff_amenable`.
- **GKS preorder and densities**: `GKSPreorder`, `gksPreorder_iff_Ioo`, `GKSPreorder.refl`,
  `GKSPreorder.trans`, `lowerGKSDensity`, `lowerGKSDensity_eq_iSup_nnreal`, `upperGKSDensity`,
  `upperGKSDensity_eq_iInf_nnreal`, `lowerGKSDensity_eq_covolume_mul_lowerLeptinDensity`,
  `upperGKSDensity_eq_covolume_mul_upperLeptinDensity`, `inv_covolume_mul_lowerGKSDensity`,
  `inv_covolume_mul_upperGKSDensity`, `HasLeptinDensity.mul_lowerGKSDensity_eq`,
  `HasLeptinDensity.mul_upperGKSDensity_eq`, `leptinDensity_mul_gksDensity_of_amenable`.

## Source correspondence

- `main.tex`:
  - Section 6 (`\label{sec:sud}`, lines 1013–1028): `isLeftUniformlyDiscrete_of_discrete_subgroup`,
    `isRightUniformlyDiscrete_of_discrete_subgroup`, `isLeftRelativelyDense_of_isCocompact`,
    `isRightRelativelyDense_of_isCocompact`, `isDeloneMeasure_pointMeasure_of_isUniformLattice`.
  - Section 6, Proposition 6.1 (`\label{prop:sudl}`, lines 1029–1073):
    `measure_le_measure_mul_pointMeasure_closure_inv_mul`,
    `measure_mul_pointMeasure_le_measure_closure_inv_mul`,
    `hasLeptinDensity_pointMeasure_isUniformLattice`,
    `IsLeftFundamentalDomain.hasLeptinDensity_pointMeasure`,
    `IsRightFundamentalDomain.hasLeptinDensity_pointMeasure`.
  - Appendix C (`\label{defGKS}`, Proposition C.2, lines 1461–1506): `GKSPreorder`,
    `lowerGKSDensity`, `upperGKSDensity`, `inv_covolume_mul_lowerGKSDensity`,
    `inv_covolume_mul_upperGKSDensity`, `leptinDensity_mul_gksDensity_of_amenable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_04760

open Filter MeasureTheory Measure Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Point-set and Delone properties of discrete, cocompact, and uniform-lattice subgroups -/

section LatticeDelone

private lemma subgroup_coe_inv {G : Type*} [Group G] (Γ : Subgroup G) :
    (Γ : Set G)⁻¹ = (Γ : Set G) := by ext x; simp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every discrete subgroup $\Gamma \le G$ is right uniformly discrete as a subset of $G$. -/
theorem isRightUniformlyDiscrete_of_discrete_subgroup (Γ : Subgroup G) [DiscreteTopology Γ] :
    IsRightUniformlyDiscrete (Γ : Set G) := by
  rw [isRightUniformlyDiscrete_iff]
  obtain ⟨O, hO_open, hO_pre⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(1 : Γ)} : Set Γ))
  have h1O : (1 : G) ∈ O := show (1 : Γ) ∈ Subtype.val ⁻¹' O from hO_pre ▸ mem_singleton 1
  have hmul_nhds : (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' O ∈ 𝓝 ((1 : G), (1 : G)) :=
    (hO_open.preimage (continuous_fst.mul continuous_snd.inv)).mem_nhds (by simpa using h1O)
  rw [nhds_prod_eq] at hmul_nhds
  obtain ⟨U₁, hU₁, U₂, hU₂, hUU⟩ := mem_prod_iff.mp hmul_nhds
  refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, fun x y hy z hz ↦ ?_⟩
  rcases hy.2 with ⟨u₁, hu₁, b₁, hb₁, rfl⟩
  rcases hz.2 with ⟨u₂, hu₂, b₂, hb₂, rfl⟩
  rw [mem_singleton_iff] at hb₁ hb₂
  subst b₁ b₂
  have hprod : (u₁ * x) * (u₂ * x)⁻¹ ∈ (Γ : Set G) := Γ.mul_mem hy.1 (Γ.inv_mem hz.1)
  have huO : u₁ * u₂⁻¹ ∈ O := show (u₁, u₂) ∈ (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' O from
    hUU ⟨hu₁.1, hu₂.2⟩
  have heq : (u₁ * x) * (u₂ * x)⁻¹ = u₁ * u₂⁻¹ := by group
  have hg1 : (⟨(u₁ * x) * (u₂ * x)⁻¹, hprod⟩ : Γ) ∈ ({(1 : Γ)} : Set Γ) :=
    hO_pre ▸ (show (u₁ * x) * (u₂ * x)⁻¹ ∈ O from heq ▸ huO)
  exact mul_inv_eq_one.mp (congrArg Subtype.val (mem_singleton_iff.mp hg1))

/-- Every discrete subgroup $\Gamma \le G$ is left uniformly discrete as a subset of $G$. -/
theorem isLeftUniformlyDiscrete_of_discrete_subgroup (Γ : Subgroup G) [DiscreteTopology Γ] :
    IsLeftUniformlyDiscrete (Γ : Set G) := by
  rw [isLeftUniformlyDiscrete_iff_inv, subgroup_coe_inv]
  exact isRightUniformlyDiscrete_of_discrete_subgroup Γ

/-- Every discrete subgroup $\Gamma$ of a locally compact group $G$ is locally finite in $G$. -/
theorem isLocallyFiniteSet_of_discrete_subgroup [LocallyCompactSpace G] (Γ : Subgroup G)
    [DiscreteTopology Γ] : IsLocallyFiniteSet (Γ : Set G) :=
  (isRightUniformlyDiscrete_of_discrete_subgroup Γ).isRightWeaklyUniformlyDiscrete
    |>.isLocallyFiniteSet

/-- Every cocompact subgroup $\Gamma$ of a locally compact group $G$ is right relatively dense. -/
theorem isRightRelativelyDense_of_isCocompact [LocallyCompactSpace G] (Γ : Subgroup G)
    [Γ.IsCocompact] : IsRightRelativelyDense (Γ : Set G) := by
  rw [isRightRelativelyDense_iff]
  obtain ⟨K, hK, hK_cov⟩ := Subgroup.IsCocompact.exists_isCompact_coe_mul_eq_univ Γ
  refine ⟨K, hK, fun x ↦ ?_⟩
  obtain ⟨γ, hγ, k, hk, hγk⟩ := mem_mul.mp (hK_cov ▸ mem_univ x⁻¹)
  have hk_eq : k * x = γ⁻¹ := by
    calc k * x = k * (γ * k)⁻¹ := by rw [← inv_inv x, hγk]
      _ = γ⁻¹ := by group
  exact ⟨k * x, hk_eq ▸ Γ.inv_mem hγ, k, hk, x, rfl, rfl⟩

/-- Every cocompact subgroup $\Gamma$ of a locally compact group $G$ is left relatively dense. -/
theorem isLeftRelativelyDense_of_isCocompact [LocallyCompactSpace G] (Γ : Subgroup G)
    [Γ.IsCocompact] : IsLeftRelativelyDense (Γ : Set G) := by
  rw [isLeftRelativelyDense_iff_inv, subgroup_coe_inv]
  exact isRightRelativelyDense_of_isCocompact Γ

/-- On a locally compact Hausdorff Borel group $G$, the point counting measure $\delta_\Gamma$ of
any uniform lattice $\Gamma \le G$ is a Delone measure. -/
theorem isDeloneMeasure_pointMeasure_of_isUniformLattice [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [Γ.IsUniformLattice] :
    IsDeloneMeasure (pointMeasure (Γ : Set G)) :=
  isDeloneMeasure_pointMeasure_iff.mpr
    ⟨(isRightUniformlyDiscrete_of_discrete_subgroup Γ).isRightWeaklyUniformlyDiscrete,
      isRightRelativelyDense_of_isCocompact Γ⟩

end LatticeDelone

/-! ### 2. Fundamental-domain tile comparison inequalities -/

section TileBounds

namespace IsLeftFundamentalDomain

section Basic

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {Γ : Subgroup G} {F : Set G}

/-- Every strict left fundamental domain $F$ of $\Gamma \le G$ is nonempty. -/
theorem nonempty (hF : IsLeftFundamentalDomain Γ F) : F.Nonempty :=
  let ⟨_, _, f, hf, _⟩ := mem_mul.mp (hF.coe_mul_eq_univ ▸ mem_univ (1 : G)); ⟨f, hf⟩

/-- For any strict left fundamental domain $F$ of $\Gamma \le G$, $1 \in \overline{F^{-1} F}$. -/
theorem one_mem_closure_inv_mul (hF : IsLeftFundamentalDomain Γ F) :
    (1 : G) ∈ closure (F⁻¹ * F) :=
  let ⟨f, hf⟩ := hF.nonempty; subset_closure ⟨f⁻¹, Set.inv_mem_inv.mpr hf, f, hf, inv_mul_cancel f⟩

/-- For any strict left fundamental domain $F$ of $\Gamma$ in a topological group $G$,
$\overline{F^{-1} F}$ belongs to $\mathcal{K}(G)$. -/
theorem closure_inv_mul_mem_compactSets [IsTopologicalGroup G]
    (hF : IsLeftFundamentalDomain Γ F) : closure (F⁻¹ * F) ∈ compactSets G :=
  ⟨(hF.isCompact_closure.inv.mul hF.isCompact_closure).closure_of_subset
      (mul_subset_mul (fun _ hx ↦ Set.mem_inv.mpr (subset_closure (Set.mem_inv.mp hx)))
        subset_closure),
    ⟨1, hF.one_mem_closure_inv_mul⟩⟩

/-- Under a Haar measure $m$ on a Borel topological group $G$, if $F$ is a strict left fundamental
domain of countable $\Gamma \le G$, then $\overline{F^{-1} F} \in \mathcal{K}_p(m)$. -/
theorem closure_inv_mul_mem_posCompactSets [IsTopologicalGroup G] [BorelSpace G] [Countable Γ]
    (hF : IsLeftFundamentalDomain Γ F) (m : Measure G) [m.IsHaarMeasure] :
    closure (F⁻¹ * F) ∈ posCompactSets m := by
  refine ⟨hF.closure_inv_mul_mem_compactSets.1, ?_⟩
  obtain ⟨f, hf⟩ := hF.nonempty
  have hsub : {f⁻¹} * F ⊆ closure (F⁻¹ * F) :=
    (mul_subset_mul_right (singleton_subset_iff.mpr (Set.inv_mem_inv.mpr hf))).trans subset_closure
  have hpre : {f⁻¹} * F = (fun x ↦ f * x) ⁻¹' F := by
    ext x; simp only [singleton_mul, mem_image, mem_preimage]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ by subst hax; simpa using ha, fun hx ↦ ⟨f * x, hx, by group⟩⟩
  calc 0 < m F := hF.measure_pos m
    _ = m ({f⁻¹} * F) := by rw [hpre, measure_preimage_mul]
    _ ≤ m (closure (F⁻¹ * F)) := measure_mono hsub

/-- Tile-covering sandwich for a strict left fundamental domain $F$ of a discrete subgroup
$\Gamma$: for every compact $A \subseteq G$, the finite set
$\Gamma_A = \{\gamma \in \Gamma : A \cap F^{-1}\gamma \neq \varnothing\}$ yields a disjoint union
$A_F = \bigcup_{\gamma \in \Gamma_A} F^{-1}\gamma$ with
$A \subseteq A_F \subseteq \overline{F^{-1} F} \cdot A$. -/
theorem exists_finset_inv_mul_sandwich [IsTopologicalGroup G] [T1Space G] [DiscreteTopology Γ]
    (hF : IsLeftFundamentalDomain Γ F) {A : Set G} (hA : IsCompact A) :
    ∃ s : Finset Γ, (∀ γ : Γ, γ ∈ s ↔ (A ∩ (F⁻¹ * {(γ : G)})).Nonempty) ∧
      A ⊆ (⋃ γ ∈ s, F⁻¹ * {(γ : G)}) ∧
      (⋃ γ ∈ s, F⁻¹ * {(γ : G)}) ⊆ closure (F⁻¹ * F) * A := by
  classical
  let hfin := hF.finite_inter_inv_mul hA
  refine ⟨hfin.toFinset, fun γ ↦ hfin.mem_toFinset, fun a ha ↦ ?_, ?_⟩
  · obtain ⟨γ, hγ, -⟩ := hF.existsUnique_mem_inv_mul a
    exact mem_biUnion (hfin.mem_toFinset.mpr ⟨a, ha, hγ⟩) hγ
  · refine iUnion₂_subset fun γ hγ x hx ↦ ?_
    obtain ⟨a, haA, haF⟩ := hfin.mem_toFinset.mp hγ
    rcases hx with ⟨f₁, hf₁, _, rfl, rfl⟩; rcases haF with ⟨f₂, hf₂, _, rfl, rfl⟩
    exact ⟨f₁ * f₂⁻¹, subset_closure ⟨f₁, hf₁, f₂⁻¹, Set.mem_inv.mp hf₂, rfl⟩,
      f₂ * (γ : G), haA, by group⟩

end Basic

end IsLeftFundamentalDomain

private lemma measurableSet_inv_mul_singleton {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {F : Set G}
    (hFm : MeasurableSet F) (g : G) : MeasurableSet (F⁻¹ * {g}) := by
  have hpre : F⁻¹ * {g} = (fun y ↦ y * g⁻¹) ⁻¹' F⁻¹ := by
    ext y; simp only [mul_singleton, mem_image, mem_preimage]
    exact ⟨fun ⟨a, ha, hay⟩ ↦ by subst hay; simpa using ha, fun hy ↦ ⟨y * g⁻¹, hy, by group⟩⟩
  exact hpre ▸ measurable_mul_const g⁻¹ hFm.inv

private lemma measure_biUnion_inv_mul_eq_mul_pointMeasure {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant]
    {Γ : Subgroup G} {F : Set G} (hF : IsLeftFundamentalDomain Γ F) (s : Finset Γ) :
    m (⋃ γ ∈ s, F⁻¹ * {(γ : G)}) =
      m F * pointMeasure (Γ : Set G) (⋃ γ ∈ s, F⁻¹ * {(γ : G)}) := by
  have hmeas_tile : ∀ γ ∈ s, MeasurableSet (F⁻¹ * {(γ : G)}) :=
    fun γ _ ↦ measurableSet_inv_mul_singleton hF.measurableSet (γ : G)
  have hdisj : (s : Set Γ).PairwiseDisjoint (fun γ : Γ ↦ F⁻¹ * {(γ : G)}) :=
    fun _ _ _ _ hne ↦ hF.pairwise_disjoint_inv_mul hne
  rw [measure_biUnion_finset hdisj hmeas_tile,
    pointMeasure_apply (Γ : Set G) (s.measurableSet_biUnion hmeas_tile),
    hF.encard_inter_biUnion_inv_mul s, ENat.toENNReal_coe]
  simp_rw [hF.measure_inv_mul_singleton m]; rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

section UnimodularTileEstimates

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Lower fundamental-domain tile inequality: for any strict left fundamental domain $F$ of discrete
$\Gamma \le G$ under unimodular $m$ and compact $A \subseteq G$,
$m(A) \le m(F) \cdot \delta_\Gamma(\overline{F^{-1} F} \cdot A)$. -/
theorem measure_le_measure_mul_pointMeasure_closure_inv_mul (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {Γ : Subgroup G} [DiscreteTopology Γ] {F : Set G}
    (hF : IsLeftFundamentalDomain Γ F) {A : Set G} (hA : IsCompact A) :
    m A ≤ m F * pointMeasure (Γ : Set G) (closure (F⁻¹ * F) * A) := by
  obtain ⟨s, -, hA_sub, hU_sub⟩ := hF.exists_finset_inv_mul_sandwich hA
  calc m A ≤ m (⋃ γ ∈ s, F⁻¹ * {(γ : G)}) := measure_mono hA_sub
    _ = m F * pointMeasure (Γ : Set G) (⋃ γ ∈ s, F⁻¹ * {(γ : G)}) :=
      measure_biUnion_inv_mul_eq_mul_pointMeasure m hF s
    _ ≤ m F * pointMeasure (Γ : Set G) (closure (F⁻¹ * F) * A) := by gcongr

/-- Upper fundamental-domain tile inequality: for any strict left fundamental domain $F$ of discrete
$\Gamma \le G$ under unimodular $m$ and compact $A \subseteq G$,
$m(F) \cdot \delta_\Gamma(A) \le m(\overline{F^{-1} F} \cdot A)$. -/
theorem measure_mul_pointMeasure_le_measure_closure_inv_mul (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {Γ : Subgroup G} [DiscreteTopology Γ] {F : Set G}
    (hF : IsLeftFundamentalDomain Γ F) {A : Set G} (hA : IsCompact A) :
    m F * pointMeasure (Γ : Set G) A ≤ m (closure (F⁻¹ * F) * A) := by
  obtain ⟨s, -, hA_sub, hU_sub⟩ := hF.exists_finset_inv_mul_sandwich hA
  calc m F * pointMeasure (Γ : Set G) A
      ≤ m F * pointMeasure (Γ : Set G) (⋃ γ ∈ s, F⁻¹ * {(γ : G)}) := by gcongr
    _ = m (⋃ γ ∈ s, F⁻¹ * {(γ : G)}) := (measure_biUnion_inv_mul_eq_mul_pointMeasure m hF s).symm
    _ ≤ m (closure (F⁻¹ * F) * A) := measure_mono hU_sub

private lemma measure_ne_zero_of_isLeftFundamentalDomain (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {Γ : Subgroup G} [DiscreteTopology Γ] {F : Set G}
    (hF : IsLeftFundamentalDomain Γ F) : m F ≠ 0 := by
  obtain ⟨A₀, hA₀⟩ := posCompactSets_nonempty m
  intro h0
  have hle := measure_le_measure_mul_pointMeasure_closure_inv_mul m hF hA₀.1
  rw [h0, zero_mul] at hle; exact hA₀.2.not_ge hle

/-- Without assuming amenability, $m(F)^{-1} \le L_{\delta_\Gamma}^-$ for any strict left
fundamental domain $F$ of discrete $\Gamma \le G$ under unimodular Haar measure $m$. -/
theorem inv_measure_le_lowerLeptinDensity_pointMeasure (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {Γ : Subgroup G} [DiscreteTopology Γ] {F : Set G}
    (hF : IsLeftFundamentalDomain Γ F) :
    (m F)⁻¹ ≤ lowerLeptinDensity m (pointMeasure (Γ : Set G)) := by
  have hK : closure (F⁻¹ * F) ∈ compactSets G := hF.closure_inv_mul_mem_compactSets
  rw [lowerLeptinDensity_def]
  refine (le_iInf₂ fun A hA ↦ ?_).trans
    (le_biSup (fun K' ↦ ⨅ A ∈ posCompactSets m, pointMeasure (Γ : Set G) (K' * A) / m A) hK)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hA.2.ne') (Or.inl hA.1.measure_lt_top.ne), mul_comm,
    ← div_eq_mul_inv, ENNReal.div_le_iff_le_mul
      (Or.inl (measure_ne_zero_of_isLeftFundamentalDomain m hF)) (Or.inl (hF.measure_lt_top m).ne),
    mul_comm]
  exact measure_le_measure_mul_pointMeasure_closure_inv_mul m hF hA.1

/-- Without assuming amenability, $L_{\delta_\Gamma}^+ \le m(F)^{-1}$ for any strict left
fundamental domain $F$ of discrete $\Gamma \le G$ under unimodular Haar measure $m$. -/
theorem upperLeptinDensity_pointMeasure_le_inv_measure (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {Γ : Subgroup G} [DiscreteTopology Γ] {F : Set G}
    (hF : IsLeftFundamentalDomain Γ F) :
    upperLeptinDensity m (pointMeasure (Γ : Set G)) ≤ (m F)⁻¹ := by
  have hK : closure (F⁻¹ * F) ∈ compactSets G := hF.closure_inv_mul_mem_compactSets
  rw [upperLeptinDensity_def]
  refine (biInf_le (fun K' ↦ ⨆ A ∈ posCompactSets m,
    pointMeasure (Γ : Set G) A / m (K' * A)) hK).trans (iSup₂_le fun A hA ↦ ?_)
  have hKA : closure (F⁻¹ * F) * A ∈ posCompactSets m := mul_left_mem_posCompactSets hK hA
  rw [ENNReal.div_le_iff_le_mul (Or.inl hKA.2.ne') (Or.inl hKA.1.measure_lt_top.ne), mul_comm,
    ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
      (Or.inl (measure_ne_zero_of_isLeftFundamentalDomain m hF)) (Or.inl (hF.measure_lt_top m).ne),
    mul_comm]
  exact measure_mul_pointMeasure_le_measure_closure_inv_mul m hF hA.1

/-- Without assuming amenability, $\mathrm{covol}(\Gamma)^{-1} \le L_{\delta_\Gamma}^-$ for any
countable uniform lattice $\Gamma \le G$ and left Haar measure $m$. -/
theorem inv_covolume_le_lowerLeptinDensity_pointMeasure (Γ : Subgroup G) [Countable Γ]
    [Γ.IsUniformLattice] (m : Measure G) [m.IsHaarMeasure] :
    (covolume Γ G m)⁻¹ ≤ lowerLeptinDensity m (pointMeasure (Γ : Set G)) := by
  have : m.IsMulRightInvariant := isMulRightInvariant_of_isUniformLattice Γ m
  obtain ⟨F, hF⟩ := exists_isLeftFundamentalDomain Γ
  exact (hF.measure_eq_covolume m) ▸ inv_measure_le_lowerLeptinDensity_pointMeasure m hF

/-- Without assuming amenability, $L_{\delta_\Gamma}^+ \le \mathrm{covol}(\Gamma)^{-1}$ for any
countable uniform lattice $\Gamma \le G$ and left Haar measure $m$. -/
theorem upperLeptinDensity_pointMeasure_le_inv_covolume (Γ : Subgroup G) [Countable Γ]
    [Γ.IsUniformLattice] (m : Measure G) [m.IsHaarMeasure] :
    upperLeptinDensity m (pointMeasure (Γ : Set G)) ≤ (covolume Γ G m)⁻¹ := by
  have : m.IsMulRightInvariant := isMulRightInvariant_of_isUniformLattice Γ m
  obtain ⟨F, hF⟩ := exists_isLeftFundamentalDomain Γ
  exact (hF.measure_eq_covolume m) ▸ upperLeptinDensity_pointMeasure_le_inv_measure m hF

end UnimodularTileEstimates

end TileBounds

/-! ### 3. Leptin density of a uniform lattice on an amenable group -/

section UniformLatticeLeptinDensity

/-- For any countable uniform lattice $\Gamma \le G$ and left Haar measure $m$,
$\mathrm{covol}(\Gamma)^{-1} > 0$. -/
theorem inv_covolume_pos_of_isUniformLattice {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [Countable Γ] [Γ.IsUniformLattice] (m : Measure G) [m.IsHaarMeasure] :
    0 < (covolume Γ G m)⁻¹ :=
  let ⟨_, hF⟩ := exists_isLeftFundamentalDomain Γ; ENNReal.inv_pos.mpr (hF.covolume_lt_top m).ne

/-- For any countable uniform lattice $\Gamma \le G$ and left Haar measure $m$,
$\mathrm{covol}(\Gamma)^{-1} < \infty$. -/
theorem inv_covolume_lt_top_of_isUniformLattice {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [Countable Γ] [Γ.IsUniformLattice] (m : Measure G) [m.IsHaarMeasure] :
    (covolume Γ G m)⁻¹ < ⊤ :=
  let ⟨_, hF⟩ := exists_isLeftFundamentalDomain Γ; ENNReal.inv_lt_top.mpr (hF.covolume_pos m)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- On an amenable locally compact Hausdorff Borel group $G$ with left Haar measure $m$, the lower
Leptin density of countable uniform lattice $\Gamma \le G$ equals $\mathrm{covol}(\Gamma)^{-1}$. -/
theorem lowerLeptinDensity_pointMeasure_isUniformLattice (Γ : Subgroup G) [Countable Γ]
    [Γ.IsUniformLattice] [Amenable G] (m : Measure G) [m.IsHaarMeasure] :
    lowerLeptinDensity m (pointMeasure (Γ : Set G)) = (covolume Γ G m)⁻¹ :=
  le_antisymm ((lowerLeptinDensity_le_upperLeptinDensity_of_amenable m _).trans
    (upperLeptinDensity_pointMeasure_le_inv_covolume Γ m))
    (inv_covolume_le_lowerLeptinDensity_pointMeasure Γ m)

/-- On an amenable locally compact Hausdorff Borel group $G$ with left Haar measure $m$, the upper
Leptin density of countable uniform lattice $\Gamma \le G$ equals $\mathrm{covol}(\Gamma)^{-1}$. -/
theorem upperLeptinDensity_pointMeasure_isUniformLattice (Γ : Subgroup G) [Countable Γ]
    [Γ.IsUniformLattice] [Amenable G] (m : Measure G) [m.IsHaarMeasure] :
    upperLeptinDensity m (pointMeasure (Γ : Set G)) = (covolume Γ G m)⁻¹ :=
  le_antisymm (upperLeptinDensity_pointMeasure_le_inv_covolume Γ m)
    ((inv_covolume_le_lowerLeptinDensity_pointMeasure Γ m).trans
      (lowerLeptinDensity_le_upperLeptinDensity_of_amenable m _))

/-- On an amenable locally compact Hausdorff Borel group $G$ with left Haar measure $m$, every
countable uniform lattice $\Gamma \le G$ has Leptin density $\mathrm{covol}(\Gamma)^{-1}$. -/
theorem hasLeptinDensity_pointMeasure_isUniformLattice (Γ : Subgroup G) [Countable Γ]
    [Γ.IsUniformLattice] [Amenable G] (m : Measure G) [m.IsHaarMeasure] :
    HasLeptinDensity m (pointMeasure (Γ : Set G)) (covolume Γ G m)⁻¹ :=
  hasLeptinDensity_iff.mpr ⟨lowerLeptinDensity_pointMeasure_isUniformLattice Γ m,
    upperLeptinDensity_pointMeasure_isUniformLattice Γ m⟩

/-- For any strict left fundamental domain $F$ of a countable uniform lattice $\Gamma$ in an
amenable locally compact Hausdorff Borel group $G$ with left Haar measure $m$, $\delta_\Gamma$ has
Leptin density $m(F)^{-1} = \mathrm{covol}(\Gamma)^{-1}$. -/
theorem IsLeftFundamentalDomain.hasLeptinDensity_pointMeasure {Γ : Subgroup G} [Countable Γ]
    [Γ.IsUniformLattice] [Amenable G] {F : Set G} (hF : IsLeftFundamentalDomain Γ F)
    (m : Measure G) [m.IsHaarMeasure] :
    HasLeptinDensity m (pointMeasure (Γ : Set G)) (m F)⁻¹ ∧ (m F)⁻¹ = (covolume Γ G m)⁻¹ := by
  have heq : (m F)⁻¹ = (covolume Γ G m)⁻¹ := congrArg Inv.inv (hF.measure_eq_covolume m)
  exact ⟨heq ▸ hasLeptinDensity_pointMeasure_isUniformLattice Γ m, heq⟩

/-- For any strict right fundamental domain $F$ of a countable uniform lattice $\Gamma$ in an
amenable locally compact Hausdorff Borel group $G$ with left Haar measure $m$, $\delta_\Gamma$ has
Leptin density $m(F)^{-1} = \mathrm{covol}(\Gamma)^{-1}$. -/
theorem IsRightFundamentalDomain.hasLeptinDensity_pointMeasure {Γ : Subgroup G} [Countable Γ]
    [Γ.IsUniformLattice] [Amenable G] {F : Set G} (hF : IsRightFundamentalDomain Γ F)
    (m : Measure G) [m.IsHaarMeasure] :
    HasLeptinDensity m (pointMeasure (Γ : Set G)) (m F)⁻¹ ∧ (m F)⁻¹ = (covolume Γ G m)⁻¹ := by
  have : m.IsMulRightInvariant := isMulRightInvariant_of_isUniformLattice Γ m
  have heq : (m F)⁻¹ = (covolume Γ G m)⁻¹ := congrArg Inv.inv (hF.measure_eq_covolume m)
  exact ⟨heq ▸ hasLeptinDensity_pointMeasure_isUniformLattice Γ m, heq⟩

/-- For a countable uniform lattice $\Gamma$ in a locally compact Hausdorff Borel group $G$ with
left Haar measure $m$, $\delta_\Gamma$ admits a Leptin density $d$ if and only if $G$ is amenable
and $d = \mathrm{covol}(\Gamma)^{-1}$. -/
theorem hasLeptinDensity_pointMeasure_iff_amenable (Γ : Subgroup G) [Countable Γ]
    [Γ.IsUniformLattice] (m : Measure G) [m.IsHaarMeasure] {d : ℝ≥0∞} :
    HasLeptinDensity m (pointMeasure (Γ : Set G)) d ↔ Amenable G ∧ d = (covolume Γ G m)⁻¹ := by
  have : m.IsMulRightInvariant := isMulRightInvariant_of_isUniformLattice Γ m
  refine ⟨fun hL ↦ ?_, fun ⟨_, hd⟩ ↦ hd ▸ hasLeptinDensity_pointMeasure_isUniformLattice Γ m⟩
  obtain ⟨hlow, hupp⟩ := hasLeptinDensity_iff.mp hL
  have ham : Amenable G := (amenable_iff_lowerLeptinDensity_le_upperLeptinDensity m
    (isDeloneMeasure_pointMeasure_of_isUniformLattice Γ)).mpr (by rw [hlow, hupp])
  exact ⟨ham, hlow.symm.trans (lowerLeptinDensity_pointMeasure_isUniformLattice Γ m)⟩

end UniformLatticeLeptinDensity

/-! ### 4. Appendix C: Gröchenig–Kutyniok–Seip densities and equivalence with Leptin densities -/

section GKSDensities

private lemma ofReal_one_sub_le_one {ε : ℝ} (hε : 0 < ε) : ENNReal.ofReal (1 - ε) ≤ 1 := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The Gröchenig–Kutyniok–Seip asymptotic compact-comparison preorder $\mu \le_{\mathrm{GKS}} \nu$
on measures on $G$: for every $\varepsilon > 0$, there exists $K \in \mathcal{K}(G)$ such that
$(1 - \varepsilon) \, \mu(A) \le \nu(K A)$ for all $A \in \mathcal{K}(G)$. -/
def GKSPreorder {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (μ ν : Measure G) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K ∈ compactSets G, ∀ A ∈ compactSets G,
    ENNReal.ofReal (1 - ε) * μ A ≤ ν (K * A)

/-- Definitional characterization of `GKSPreorder`. -/
theorem gksPreorder_def {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (μ ν : Measure G) :
    GKSPreorder μ ν ↔ ∀ ε : ℝ, 0 < ε → ∃ K ∈ compactSets G, ∀ A ∈ compactSets G,
      ENNReal.ofReal (1 - ε) * μ A ≤ ν (K * A) := by rfl

@[simp, grind =]
theorem gksPreorder_iff {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    {μ ν : Measure G} :
    GKSPreorder μ ν ↔ ∀ ε : ℝ, 0 < ε → ∃ K ∈ compactSets G, ∀ A ∈ compactSets G,
      ENNReal.ofReal (1 - ε) * μ A ≤ ν (K * A) := Iff.rfl

/-- On any nonempty space $G$, testing `GKSPreorder μ ν` over all $\varepsilon > 0$ is equivalent
to testing over $\varepsilon \in (0, 1)$. -/
theorem gksPreorder_iff_Ioo {G : Type*} [Mul G] [TopologicalSpace G] [Nonempty G]
    [MeasurableSpace G] {μ ν : Measure G} :
    GKSPreorder μ ν ↔ ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ K ∈ compactSets G, ∀ A ∈ compactSets G,
      ENNReal.ofReal (1 - ε) * μ A ≤ ν (K * A) := by
  refine ⟨fun h ε hε ↦ h ε hε.1, fun h ε hε ↦ ?_⟩
  by_cases hlt : ε < 1
  · exact h ε ⟨hε, hlt⟩
  · obtain ⟨K₀, hK₀⟩ := compactSets_nonempty G
    refine ⟨K₀, hK₀, fun A _ ↦ ?_⟩
    rw [ENNReal.ofReal_eq_zero.mpr (by linarith), zero_mul]; exact bot_le

namespace GKSPreorder

/-- Reflexivity of `GKSPreorder` on any topological monoid $G$. -/
theorem refl {G : Type*} [Monoid G] [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G) :
    GKSPreorder μ μ := fun _ hε ↦ ⟨{(1 : G)}, ⟨isCompact_singleton, singleton_nonempty 1⟩,
    fun A _ ↦ by simpa using mul_le_mul_left (ofReal_one_sub_le_one hε) (μ A)⟩

/-- Transitivity of `GKSPreorder` on any nonempty topological semigroup with continuous
multiplication. -/
theorem trans {G : Type*} [Semigroup G] [TopologicalSpace G] [ContinuousMul G] [Nonempty G]
    [MeasurableSpace G] {μ₁ μ₂ μ₃ : Measure G} (h₁ : GKSPreorder μ₁ μ₂)
    (h₂ : GKSPreorder μ₂ μ₃) : GKSPreorder μ₁ μ₃ := by
  rw [gksPreorder_iff_Ioo]; rintro ε ⟨hε0, hε1⟩
  obtain ⟨K₁, hK₁, h₁K⟩ := h₁ (ε / 2) (half_pos hε0)
  obtain ⟨K₂, hK₂, h₂K⟩ := h₂ (ε / 2) (half_pos hε0)
  refine ⟨K₂ * K₁, mul_mem_compactSets hK₂ hK₁, fun A hA ↦ ?_⟩
  have hsq : ENNReal.ofReal (1 - ε) ≤
      ENNReal.ofReal (1 - ε / 2) * ENNReal.ofReal (1 - ε / 2) := by
    rw [← ENNReal.ofReal_mul (by linarith)]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
  calc ENNReal.ofReal (1 - ε) * μ₁ A
      ≤ (ENNReal.ofReal (1 - ε / 2) * ENNReal.ofReal (1 - ε / 2)) * μ₁ A := by gcongr
    _ = ENNReal.ofReal (1 - ε / 2) * (ENNReal.ofReal (1 - ε / 2) * μ₁ A) := by rw [mul_assoc]
    _ ≤ ENNReal.ofReal (1 - ε / 2) * μ₂ (K₁ * A) := by gcongr; exact h₁K A hA
    _ ≤ μ₃ (K₂ * (K₁ * A)) := h₂K (K₁ * A) (mul_mem_compactSets hK₁ hA)
    _ = μ₃ ((K₂ * K₁) * A) := by rw [mul_assoc]

end GKSPreorder

section GKSDensityDefs

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- Lower Gröchenig–Kutyniok–Seip density
$\mathcal{D}_\nu^- = \sup\{\alpha \in [0, \infty) : \alpha \delta_\Gamma \le_{\mathrm{GKS}} \nu\}$
of a measure $\nu$ with respect to $\Gamma \le G$. -/
noncomputable def lowerGKSDensity (Γ : Subgroup G) (ν : Measure G) : ℝ≥0∞ :=
  sSup {α : ℝ≥0∞ | α ≠ ⊤ ∧ GKSPreorder (α • pointMeasure (Γ : Set G)) ν}

/-- Definitional equation for `lowerGKSDensity`. -/
theorem lowerGKSDensity_def (Γ : Subgroup G) (ν : Measure G) :
    lowerGKSDensity Γ ν =
      sSup {α : ℝ≥0∞ | α ≠ ⊤ ∧ GKSPreorder (α • pointMeasure (Γ : Set G)) ν} := by rfl

/-- Representation of `lowerGKSDensity` as a supremum over $\alpha \in \mathbb{R}_{\ge 0}$. -/
theorem lowerGKSDensity_eq_iSup_nnreal (Γ : Subgroup G) (ν : Measure G) :
    lowerGKSDensity Γ ν =
      ⨆ (α : ℝ≥0) (_ : GKSPreorder ((α : ℝ≥0∞) • pointMeasure (Γ : Set G)) ν), (α : ℝ≥0∞) := by
  rw [lowerGKSDensity_def]
  refine le_antisymm (sSup_le fun α ⟨hα_top, hα⟩ ↦ ?_)
    (iSup₂_le fun α hα ↦ le_sSup ⟨ENNReal.coe_ne_top, hα⟩)
  lift α to ℝ≥0 using hα_top; exact le_iSup₂ (f := fun (β : ℝ≥0) _ ↦ (β : ℝ≥0∞)) α hα

/-- Upper Gröchenig–Kutyniok–Seip density
$\mathcal{D}_\nu^+ = \inf\{\alpha \in [0, \infty) : \nu \le_{\mathrm{GKS}} \alpha \delta_\Gamma\}$
of a measure $\nu$ with respect to $\Gamma \le G$. -/
noncomputable def upperGKSDensity (Γ : Subgroup G) (ν : Measure G) : ℝ≥0∞ :=
  sInf {α : ℝ≥0∞ | α ≠ ⊤ ∧ GKSPreorder ν (α • pointMeasure (Γ : Set G))}

/-- Definitional equation for `upperGKSDensity`. -/
theorem upperGKSDensity_def (Γ : Subgroup G) (ν : Measure G) :
    upperGKSDensity Γ ν =
      sInf {α : ℝ≥0∞ | α ≠ ⊤ ∧ GKSPreorder ν (α • pointMeasure (Γ : Set G))} := by rfl

/-- Representation of `upperGKSDensity` as an infimum over $\alpha \in \mathbb{R}_{\ge 0}$. -/
theorem upperGKSDensity_eq_iInf_nnreal (Γ : Subgroup G) (ν : Measure G) :
    upperGKSDensity Γ ν =
      ⨅ (α : ℝ≥0) (_ : GKSPreorder ν ((α : ℝ≥0∞) • pointMeasure (Γ : Set G))), (α : ℝ≥0∞) := by
  rw [upperGKSDensity_def]
  refine le_antisymm (le_iInf₂ fun α hα ↦ sInf_le ⟨ENNReal.coe_ne_top, hα⟩)
    (le_sInf fun α ⟨hα_top, hα⟩ ↦ ?_)
  lift α to ℝ≥0 using hα_top; exact iInf₂_le (f := fun (β : ℝ≥0) _ ↦ (β : ℝ≥0∞)) α hα

end GKSDensityDefs

private lemma le_of_forall_one_sub_mul_le {x y : ℝ≥0∞}
    (h : ∀ ε ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - ε) * x ≤ y) : x ≤ y := by
  by_contra! hlt
  have hy_top : y ≠ ⊤ := hlt.ne_top; have hx_pos : 0 < x := bot_le.trans_lt hlt
  by_cases hx_top : x = ⊤
  · have hhalf := h (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hx_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne'] at hhalf
    exact hlt.not_ge (hx_top ▸ hhalf)
  · let a : ℝ := x.toReal; let b : ℝ := y.toReal
    have ha_pos : 0 < a := ENNReal.toReal_pos hx_pos.ne' hx_top
    have hb_nonneg : 0 ≤ b := ENNReal.toReal_nonneg
    have hba : b < a := (ENNReal.toReal_lt_toReal hy_top hx_top).mpr hlt
    let ε : ℝ := (a - b) / (2 * a)
    have hle := h ε ⟨div_pos (sub_pos.mpr hba) (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith)⟩
    rw [← ENNReal.ofReal_toReal hx_top, ← ENNReal.ofReal_toReal hy_top,
      ← ENNReal.ofReal_mul (by dsimp [ε]; rw [sub_nonneg, div_le_one (by linarith)]; linarith)]
        at hle
    have hreal : (1 - ε) * a ≤ b := (ENNReal.ofReal_le_ofReal_iff hb_nonneg).mp hle
    have hcalc : (1 - ε) * a = (a + b) / 2 := by dsimp [ε]; field_simp [ha_pos.ne']; ring
    linarith

private lemma exists_ne_top_between {a b : ℝ≥0∞} (hlt : a < b) :
    ∃ d : ℝ≥0∞, a < d ∧ d < b ∧ d ≠ ⊤ := by
  obtain ⟨d₀, had₀, hd₀b⟩ := exists_between hlt
  exact ⟨min d₀ (a + 1), lt_min had₀ (ENNReal.lt_add_right hlt.ne_top one_ne_zero),
    (min_le_left _ _).trans_lt hd₀b, (lt_of_le_of_lt (min_le_right _ _)
      (ENNReal.add_lt_top.mpr ⟨hlt.ne_top.lt_top, ENNReal.one_lt_top⟩)).ne⟩

private lemma mul_right_mem_posCompactSets {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {m : Measure G}
    [m.IsMulRightInvariant] {P A : Set G} (hP : P ∈ posCompactSets m) (hA : A ∈ compactSets G) :
    P * A ∈ posCompactSets m := by
  obtain ⟨a, ha⟩ := hA.2
  exact ⟨hP.1.mul hA.1, (mul_singleton_mem_posCompactSets hP a).2.trans_le
    (measure_mono (mul_subset_mul_left (singleton_subset_iff.mpr ha)))⟩

section GKSLeptinComparison

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Unconditional identity $\mathcal{D}_\nu^- = \mathrm{covol}(\Gamma) \cdot L_\nu^-$ for any
countable uniform lattice $\Gamma \le G$, left Haar measure $m$, and measure $\nu$ on $G$. -/
theorem lowerGKSDensity_eq_covolume_mul_lowerLeptinDensity (Γ : Subgroup G) [Countable Γ]
    [Γ.IsUniformLattice] (m : Measure G) [m.IsHaarMeasure] (ν : Measure G) :
    lowerGKSDensity Γ ν = covolume Γ G m * lowerLeptinDensity m ν := by
  have : m.IsMulRightInvariant := isMulRightInvariant_of_isUniformLattice Γ m
  obtain ⟨F, hF⟩ := exists_isLeftFundamentalDomain Γ
  rw [← hF.measure_eq_covolume m]
  have hmF_pos : 0 < m F := hF.measure_pos m
  have hmF_lt : m F < ⊤ := hF.measure_lt_top m
  let K : Set G := closure (F⁻¹ * F)
  have hK : K ∈ compactSets G := hF.closure_inv_mul_mem_compactSets
  have hK_pos : K ∈ posCompactSets m := hF.closure_inv_mul_mem_posCompactSets m
  refine le_antisymm ?_ ?_
  · rw [lowerGKSDensity_def]
    refine sSup_le fun α ⟨_, hα⟩ ↦ le_of_forall_one_sub_mul_le fun ε hε ↦ ?_
    obtain ⟨K', hK', hK'_le⟩ := hα ε hε.1
    have hKK' : K' * K ∈ compactSets G := mul_mem_compactSets hK' hK
    have hdiv_le : (ENNReal.ofReal (1 - ε) * α) / m F ≤ lowerLeptinDensity m ν := by
      rw [lowerLeptinDensity_def]
      refine (le_iInf₂ fun A hA ↦ ?_).trans
        (le_biSup (fun L ↦ ⨅ A ∈ posCompactSets m, ν (L * A) / m A) hKK')
      have hKA : K * A ∈ compactSets G :=
        mul_mem_compactSets hK (posCompactSets_subset_compactSets m hA)
      have hstep1 : (ENNReal.ofReal (1 - ε) * α) * m A ≤ ν ((K' * K) * A) * m F := by
        calc (ENNReal.ofReal (1 - ε) * α) * m A
            ≤ (ENNReal.ofReal (1 - ε) * α) * (m F * pointMeasure (Γ : Set G) (K * A)) := by
              gcongr; exact measure_le_measure_mul_pointMeasure_closure_inv_mul m hF hA.1
          _ = (ENNReal.ofReal (1 - ε) * (α * pointMeasure (Γ : Set G) (K * A))) * m F := by ring
          _ ≤ ν (K' * (K * A)) * m F := by
              gcongr; simpa [smul_apply, smul_eq_mul] using hK'_le (K * A) hKA
          _ = ν ((K' * K) * A) * m F := by rw [mul_assoc]
      rw [ENNReal.le_div_iff_mul_le (Or.inl hA.2.ne') (Or.inl hA.1.measure_lt_top.ne),
        show (ENNReal.ofReal (1 - ε) * α) / m F * m A =
          ((ENNReal.ofReal (1 - ε) * α) * m A) / m F by
          simp only [div_eq_mul_inv, mul_assoc, mul_comm (m F)⁻¹],
        ENNReal.div_le_iff_le_mul (Or.inl hmF_pos.ne') (Or.inl hmF_lt.ne)]
      exact hstep1
    rwa [ENNReal.div_le_iff_le_mul (Or.inl hmF_pos.ne') (Or.inl hmF_lt.ne),
      mul_comm (lowerLeptinDensity m ν)] at hdiv_le
  · by_contra! hlt
    have hq_lt : lowerGKSDensity Γ ν / m F < lowerLeptinDensity m ν := by
      rwa [ENNReal.div_lt_iff (Or.inl hmF_pos.ne') (Or.inl hmF_lt.ne), mul_comm]
    obtain ⟨d, hqd, hd_lt, hd_top⟩ := exists_ne_top_between hq_lt
    rw [lowerLeptinDensity_def] at hd_lt; simp only [lt_iSup_iff, exists_prop] at hd_lt
    obtain ⟨K', hK', hK'_gt⟩ := hd_lt
    have hgks : GKSPreorder ((m F * d) • pointMeasure (Γ : Set G)) ν := fun ε hε ↦ by
      refine ⟨K' * K, mul_mem_compactSets hK' hK, fun A hA ↦ ?_⟩
      have hKA_pos : K * A ∈ posCompactSets m := mul_right_mem_posCompactSets hK_pos hA
      have hd_le : d * m (K * A) ≤ ν (K' * (K * A)) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hKA_pos.2.ne')
          (Or.inl hKA_pos.1.measure_lt_top.ne)).mp (hK'_gt.le.trans (biInf_le _ hKA_pos))
      calc ENNReal.ofReal (1 - ε) * (((m F * d) • pointMeasure (Γ : Set G)) A)
          ≤ 1 * ((m F * d) * pointMeasure (Γ : Set G) A) := by
            rw [smul_apply, smul_eq_mul]; gcongr; exact ofReal_one_sub_le_one hε
        _ = d * (m F * pointMeasure (Γ : Set G) A) := by ring
        _ ≤ d * m (K * A) := by
            gcongr; exact measure_mul_pointMeasure_le_measure_closure_inv_mul m hF hA.1
        _ ≤ ν ((K' * K) * A) := by rwa [mul_assoc]
    have hmem_le : m F * d ≤ lowerGKSDensity Γ ν := by
      rw [lowerGKSDensity_def]; exact le_sSup ⟨ENNReal.mul_ne_top hmF_lt.ne hd_top, hgks⟩
    exact hqd.not_ge ((ENNReal.le_div_iff_mul_le (Or.inl hmF_pos.ne') (Or.inl hmF_lt.ne)).mpr
      (by rwa [mul_comm]))

/-- Unconditional identity $\mathcal{D}_\nu^+ = \mathrm{covol}(\Gamma) \cdot L_\nu^+$ for any
countable uniform lattice $\Gamma \le G$, left Haar measure $m$, and measure $\nu$ on $G$. -/
theorem upperGKSDensity_eq_covolume_mul_upperLeptinDensity (Γ : Subgroup G) [Countable Γ]
    [Γ.IsUniformLattice] (m : Measure G) [m.IsHaarMeasure] (ν : Measure G) :
    upperGKSDensity Γ ν = covolume Γ G m * upperLeptinDensity m ν := by
  have : m.IsMulRightInvariant := isMulRightInvariant_of_isUniformLattice Γ m
  obtain ⟨F, hF⟩ := exists_isLeftFundamentalDomain Γ
  rw [← hF.measure_eq_covolume m]
  have hmF_pos : 0 < m F := hF.measure_pos m
  have hmF_lt : m F < ⊤ := hF.measure_lt_top m
  let K : Set G := closure (F⁻¹ * F)
  have hK : K ∈ compactSets G := hF.closure_inv_mul_mem_compactSets
  refine le_antisymm ?_ ?_
  · by_cases htop : upperLeptinDensity m ν = ⊤
    · rw [htop, ENNReal.mul_top hmF_pos.ne']; exact le_top
    · by_contra! hlt
      have hu_lt : upperLeptinDensity m ν < upperGKSDensity Γ ν / m F := by
        rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hmF_pos.ne') (Or.inl hmF_lt.ne), mul_comm]
      obtain ⟨d, hud, hd_lt, hd_top⟩ := exists_ne_top_between hu_lt
      rw [upperLeptinDensity_def] at hud; simp only [iInf_lt_iff, exists_prop] at hud
      obtain ⟨K', hK', hK'_lt⟩ := hud
      obtain ⟨B₀, hB₀, -⟩ := exists_isCompactSymmNhdsOne_subset (univ_mem : (univ : Set G) ∈ 𝓝 1)
      have hB₀_comp : B₀ ∈ compactSets G :=
        symmUnitCompactSets_subset_compactSets hB₀.mem_symmUnitCompactSets
      have hgks : GKSPreorder ν ((m F * d) • pointMeasure (Γ : Set G)) := fun ε hε ↦ by
        refine ⟨(K * K') * B₀, mul_mem_compactSets (mul_mem_compactSets hK hK') hB₀_comp,
          fun A hA ↦ ?_⟩
        have hB₀A_pos : B₀ * A ∈ posCompactSets m :=
          mul_right_mem_posCompactSets hB₀.mem_posCompactSets hA
        have hK'B₀A_pos : K' * (B₀ * A) ∈ posCompactSets m :=
          mul_left_mem_posCompactSets hK' hB₀A_pos
        have hν_le : ν (B₀ * A) ≤ d * m (K' * (B₀ * A)) :=
          (ENNReal.div_le_iff_le_mul (Or.inl hK'B₀A_pos.2.ne')
            (Or.inl hK'B₀A_pos.1.measure_lt_top.ne)).mp ((le_biSup _ hB₀A_pos).trans hK'_lt.le)
        have hA_sub : A ⊆ B₀ * A := fun x hx ↦ ⟨1, mem_of_mem_nhds hB₀.2.2, x, hx, one_mul x⟩
        calc ENNReal.ofReal (1 - ε) * ν A
            ≤ 1 * ν A := by gcongr; exact ofReal_one_sub_le_one hε
          _ ≤ ν (B₀ * A) := by rw [one_mul]; exact measure_mono hA_sub
          _ ≤ d * m (K' * (B₀ * A)) := hν_le
          _ ≤ d * (m F * pointMeasure (Γ : Set G) (K * (K' * (B₀ * A)))) := by
              gcongr; exact measure_le_measure_mul_pointMeasure_closure_inv_mul m hF hK'B₀A_pos.1
          _ = ((m F * d) • pointMeasure (Γ : Set G)) (((K * K') * B₀) * A) := by
              simp only [smul_apply, smul_eq_mul, mul_assoc]; ring
      have hle : upperGKSDensity Γ ν ≤ m F * d := by
        rw [upperGKSDensity_def]; exact sInf_le ⟨ENNReal.mul_ne_top hmF_lt.ne hd_top, hgks⟩
      exact hd_lt.not_ge ((ENNReal.div_le_iff_le_mul (Or.inl hmF_pos.ne') (Or.inl hmF_lt.ne)).mpr
        (by rwa [mul_comm]))
  · rw [upperGKSDensity_def]
    refine le_sInf fun α ⟨_, hα⟩ ↦ le_of_forall_one_sub_mul_le fun ε hε ↦ ?_
    obtain ⟨K', hK', hK'_le⟩ := hα ε hε.1
    have hKK' : K * K' ∈ compactSets G := mul_mem_compactSets hK hK'
    have hsup_le : (ENNReal.ofReal (1 - ε) * m F) *
        (⨆ A ∈ posCompactSets m, ν A / m ((K * K') * A)) ≤ α := by
      simp_rw [ENNReal.mul_iSup]; refine iSup₂_le fun A hA ↦ ?_
      have hKK'A : (K * K') * A ∈ posCompactSets m := mul_left_mem_posCompactSets hKK' hA
      have hA_le : ENNReal.ofReal (1 - ε) * ν A ≤ α * pointMeasure (Γ : Set G) (K' * A) := by
        simpa [smul_apply, smul_eq_mul] using hK'_le A (posCompactSets_subset_compactSets m hA)
      have hstep : (ENNReal.ofReal (1 - ε) * m F) * ν A ≤ α * m ((K * K') * A) := by
        calc (ENNReal.ofReal (1 - ε) * m F) * ν A
            = m F * (ENNReal.ofReal (1 - ε) * ν A) := by ring
          _ ≤ m F * (α * pointMeasure (Γ : Set G) (K' * A)) := mul_le_mul_right hA_le (m F)
          _ = α * (m F * pointMeasure (Γ : Set G) (K' * A)) := by ring
          _ ≤ α * m (K * (K' * A)) := by
              gcongr
              exact measure_mul_pointMeasure_le_measure_closure_inv_mul m hF (hK'.1.mul hA.1)
          _ = α * m ((K * K') * A) := by rw [mul_assoc]
      rw [show (ENNReal.ofReal (1 - ε) * m F) * (ν A / m ((K * K') * A)) =
        ((ENNReal.ofReal (1 - ε) * m F) * ν A) / m ((K * K') * A) by
        simp only [div_eq_mul_inv, mul_assoc]]
      exact (ENNReal.div_le_iff_le_mul (Or.inl hKK'A.2.ne')
        (Or.inl hKK'A.1.measure_lt_top.ne)).mpr hstep
    calc ENNReal.ofReal (1 - ε) * (m F * upperLeptinDensity m ν)
        ≤ (ENNReal.ofReal (1 - ε) * m F) *
            (⨆ A ∈ posCompactSets m, ν A / m ((K * K') * A)) := by
          rw [← mul_assoc]; gcongr; rw [upperLeptinDensity_def]; exact biInf_le _ hKK'
      _ ≤ α := hsup_le

/-- Unconditional identity $\mathrm{covol}(\Gamma)^{-1} \cdot \mathcal{D}_\nu^- = L_\nu^-$ for any
countable uniform lattice $\Gamma \le G$, left Haar measure $m$, and measure $\nu$ on $G$. -/
theorem inv_covolume_mul_lowerGKSDensity (Γ : Subgroup G) [Countable Γ] [Γ.IsUniformLattice]
    (m : Measure G) [m.IsHaarMeasure] (ν : Measure G) :
    (covolume Γ G m)⁻¹ * lowerGKSDensity Γ ν = lowerLeptinDensity m ν := by
  obtain ⟨F, hF⟩ := exists_isLeftFundamentalDomain Γ
  rw [lowerGKSDensity_eq_covolume_mul_lowerLeptinDensity Γ m ν, ← mul_assoc,
    ENNReal.inv_mul_cancel (hF.covolume_pos m).ne' (hF.covolume_lt_top m).ne, one_mul]

/-- Unconditional identity $\mathrm{covol}(\Gamma)^{-1} \cdot \mathcal{D}_\nu^+ = L_\nu^+$ for any
countable uniform lattice $\Gamma \le G$, left Haar measure $m$, and measure $\nu$ on $G$. -/
theorem inv_covolume_mul_upperGKSDensity (Γ : Subgroup G) [Countable Γ] [Γ.IsUniformLattice]
    (m : Measure G) [m.IsHaarMeasure] (ν : Measure G) :
    (covolume Γ G m)⁻¹ * upperGKSDensity Γ ν = upperLeptinDensity m ν := by
  obtain ⟨F, hF⟩ := exists_isLeftFundamentalDomain Γ
  rw [upperGKSDensity_eq_covolume_mul_upperLeptinDensity Γ m ν, ← mul_assoc,
    ENNReal.inv_mul_cancel (hF.covolume_pos m).ne' (hF.covolume_lt_top m).ne, one_mul]

/-- If the countable uniform lattice $\Gamma \le G$ has Leptin density $L_\Gamma$, then
$L_\Gamma \cdot \mathcal{D}_\nu^- = L_\nu^-$ for every measure $\nu$ on $G$. -/
theorem HasLeptinDensity.mul_lowerGKSDensity_eq {Γ : Subgroup G} [Countable Γ] [Γ.IsUniformLattice]
    {m : Measure G} [m.IsHaarMeasure] {L_Γ : ℝ≥0∞}
    (hL : HasLeptinDensity m (pointMeasure (Γ : Set G)) L_Γ) (ν : Measure G) :
    L_Γ * lowerGKSDensity Γ ν = lowerLeptinDensity m ν :=
  (((hasLeptinDensity_pointMeasure_iff_amenable Γ m).mp hL).2 ▸
    inv_covolume_mul_lowerGKSDensity Γ m ν)

/-- If the countable uniform lattice $\Gamma \le G$ has Leptin density $L_\Gamma$, then
$L_\Gamma \cdot \mathcal{D}_\nu^+ = L_\nu^+$ for every measure $\nu$ on $G$. -/
theorem HasLeptinDensity.mul_upperGKSDensity_eq {Γ : Subgroup G} [Countable Γ] [Γ.IsUniformLattice]
    {m : Measure G} [m.IsHaarMeasure] {L_Γ : ℝ≥0∞}
    (hL : HasLeptinDensity m (pointMeasure (Γ : Set G)) L_Γ) (ν : Measure G) :
    L_Γ * upperGKSDensity Γ ν = upperLeptinDensity m ν :=
  (((hasLeptinDensity_pointMeasure_iff_amenable Γ m).mp hL).2 ▸
    inv_covolume_mul_upperGKSDensity Γ m ν)

/-- On an amenable locally compact Hausdorff Borel group $G$ with left Haar measure $m$ and
countable uniform lattice $\Gamma \le G$, $\Gamma$ has Leptin density
$L_\Gamma = \mathrm{covol}(\Gamma)^{-1}$ and satisfies $L_\Gamma \cdot \mathcal{D}_\nu^\mp =
L_\nu^\mp$ for every measure $\nu$ on $G$. -/
theorem leptinDensity_mul_gksDensity_of_amenable (Γ : Subgroup G) [Countable Γ]
    [Γ.IsUniformLattice] [Amenable G] (m : Measure G) [m.IsHaarMeasure] (ν : Measure G) :
    HasLeptinDensity m (pointMeasure (Γ : Set G)) (covolume Γ G m)⁻¹ ∧
      lowerLeptinDensity m (pointMeasure (Γ : Set G)) * lowerGKSDensity Γ ν =
        lowerLeptinDensity m ν ∧
      upperLeptinDensity m (pointMeasure (Γ : Set G)) * upperGKSDensity Γ ν =
        upperLeptinDensity m ν := by
  have hL := hasLeptinDensity_pointMeasure_isUniformLattice Γ m
  obtain ⟨hlow, hupp⟩ := hasLeptinDensity_iff.mp hL
  exact ⟨hL, hlow.symm ▸ hL.mul_lowerGKSDensity_eq ν, hupp.symm ▸ hL.mul_upperGKSDensity_eq ν⟩

end GKSLeptinComparison

end GKSDensities

end Papers.arxiv_2107_04760
