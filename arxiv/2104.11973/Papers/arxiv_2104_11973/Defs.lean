module

public import PaperLib.Dynamics.Circle.SmoothRounding

/-!
# Locally Trivial Circle Maps, Rotations, and Interpolating Subgroups

This module formalizes the foundational objects of Banecki and Szarek,
*Distortion in the group of circle homeomorphisms* (`arXiv:2104.11973v1`), simultaneously for the
orientation-preserving piecewise-affine group $\mathrm{PAff}_+(\mathbf{S}^1)$
(`Dynamics.paffPosCircleSubgroup`) and the smooth diffeomorphism group
$\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$ (`TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞`):

- Homeomorphisms and smooth diffeomorphisms that are trivial on some nonempty open subset of the
  circle (`Papers.arxiv_2104_11973.IsTrivialOnOpenHomeo`,
  `Papers.arxiv_2104_11973.circleHomeoTrivSet`,
  `Papers.arxiv_2104_11973.IsTrivialOnOpenDiffeo`,
  `Papers.arxiv_2104_11973.smoothCircleTrivSet`), together with automatic orientation preservation
  (`Papers.arxiv_2104_11973.hasDegPosOneLift_of_isTrivialOnOpenHomeo` and
  `Papers.arxiv_2104_11973.mem_orientationPreservingDiffSubgroup_of_isTrivialOnOpenDiffeo`).
- The rotation subsets $\mathrm{T}$ (`Papers.arxiv_2104_11973.circleHomeoRotSet`,
  `Papers.arxiv_2104_11973.paffPosRotHomeo`, `Papers.arxiv_2104_11973.smoothCircleRotSet`)
  and their algebraic laws.
- The common subgroup interface `Papers.arxiv_2104_11973.IsInterpolatingCircleSubgroup`,
  satisfied both by `Dynamics.paffPosCircleSubgroup` and by the homeomorphism image
  `Papers.arxiv_2104_11973.smoothPosHomeoSubgroup` of
  `Dynamics.orientationPreservingDiffSubgroup`, enabling a unified, duplication-free development
  of the main lemmas across piecewise-affine and smooth regularity.
- Domain-authentic positive and negative separation witnesses on nontrivial circle groups.

## Main declarations

- `Papers.arxiv_2104_11973.IsTrivialOnOpenHomeo`,
  `Papers.arxiv_2104_11973.hasDegPosOneLift_of_isTrivialOnOpenHomeo`,
  `Papers.arxiv_2104_11973.circleHomeoTrivSet`, `Papers.arxiv_2104_11973.circleHomeoRotSet`.
- `Papers.arxiv_2104_11973.paffPosRotHomeo`, `Papers.arxiv_2104_11973.IsTrivialOnOpenDiffeo`,
  `Papers.arxiv_2104_11973.mem_orientationPreservingDiffSubgroup_of_isTrivialOnOpenDiffeo`,
  `Papers.arxiv_2104_11973.smoothCircleTrivSet`, `Papers.arxiv_2104_11973.smoothCircleRotSet`.
- `Papers.arxiv_2104_11973.IsInterpolatingCircleSubgroup`,
  `Papers.arxiv_2104_11973.circleSubgroupRot`,
  `Papers.arxiv_2104_11973.instIsInterpolatingCircleSubgroupPaffPos`,
  `Papers.arxiv_2104_11973.smoothPosHomeoSubgroup`,
  `Papers.arxiv_2104_11973.instIsInterpolatingCircleSubgroupSmoothPos`.
- `Papers.arxiv_2104_11973.exists_ne_one_mem_circleHomeoTrivSet`,
  `Papers.arxiv_2104_11973.exists_ne_one_mem_smoothCircleTrivSet`,
  `Papers.arxiv_2104_11973.not_isTrivialOnOpenHomeo_half_rot`,
  `Papers.arxiv_2104_11973.negDiffeo_notMem_triv_union_rot`.

## Source correspondence

- Specification file: `main.tex`
- Lines 187–188 ($G = \mathrm{PAff}_+(\mathbf{S}^1)$ or
  $\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$, homeomorphisms trivial on some nonempty open set
  $G_{\mathrm{triv}}$, and rotations $\mathrm{T}$):
  `Dynamics.paffPosCircleSubgroup`, `TauCeti.Diff`,
  `Papers.arxiv_2104_11973.IsTrivialOnOpenHomeo`,
  `Papers.arxiv_2104_11973.circleHomeoTrivSet`,
  `Papers.arxiv_2104_11973.circleHomeoRotSet`,
  `Papers.arxiv_2104_11973.IsTrivialOnOpenDiffeo`,
  `Papers.arxiv_2104_11973.smoothCircleTrivSet`,
  `Papers.arxiv_2104_11973.smoothCircleRotSet`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_11973

open Function Set Filter Dynamics
open scoped ContDiff Manifold Topology

section LocallyTrivialHomeo

/-- A circle homeomorphism $g : \mathbb{S}^1 \simeq_t \mathbb{S}^1$ is *trivial on some open set* if
there exists a nonempty open subset $I \subseteq \mathbb{S}^1$ fixed pointwise by $g$. -/
@[expose] def IsTrivialOnOpenHomeo (g : UnitAddCircle ≃ₜ UnitAddCircle) : Prop :=
  ∃ I : Set UnitAddCircle, IsOpen I ∧ I.Nonempty ∧ ∀ x ∈ I, g x = x

/-- Definitional equality for `IsTrivialOnOpenHomeo`. -/
lemma isTrivialOnOpenHomeo_def (g : UnitAddCircle ≃ₜ UnitAddCircle) :
    IsTrivialOnOpenHomeo g =
      (∃ I : Set UnitAddCircle, IsOpen I ∧ I.Nonempty ∧ ∀ x ∈ I, g x = x) := rfl

/-- Logical characterization of `IsTrivialOnOpenHomeo`. -/
@[grind =] lemma isTrivialOnOpenHomeo_iff {g : UnitAddCircle ≃ₜ UnitAddCircle} :
    IsTrivialOnOpenHomeo g ↔
      ∃ I : Set UnitAddCircle, IsOpen I ∧ I.Nonempty ∧ ∀ x ∈ I, g x = x := Iff.rfl

/-- The identity homeomorphism `1` is trivial on `Set.univ`. -/
@[simp] theorem isTrivialOnOpenHomeo_one :
    IsTrivialOnOpenHomeo (1 : UnitAddCircle ≃ₜ UnitAddCircle) :=
  ⟨Set.univ, isOpen_univ, Set.univ_nonempty, fun _ _ ↦ rfl⟩

/-- Inversion preserves `Papers.arxiv_2104_11973.IsTrivialOnOpenHomeo`. -/
theorem IsTrivialOnOpenHomeo.inv {g : UnitAddCircle ≃ₜ UnitAddCircle}
    (hg : IsTrivialOnOpenHomeo g) : IsTrivialOnOpenHomeo g⁻¹ := by
  obtain ⟨I, hIo, hIn, hfix⟩ := hg
  refine ⟨I, hIo, hIn, fun x hx ↦ ?_⟩
  change g.symm x = x
  exact g.injective (by rw [g.apply_symm_apply, hfix x hx])

/-- Every circle homeomorphism that fixes a nonempty open set pointwise is automatically
orientation-preserving (`HasDegPosOneLift`). -/
theorem hasDegPosOneLift_of_isTrivialOnOpenHomeo {g : UnitAddCircle ≃ₜ UnitAddCircle}
    (hg : IsTrivialOnOpenHomeo g) : HasDegPosOneLift g := by
  rcases hasDegPosOneLift_or_hasDegNegOneLift g with hpos | ⟨H, hL, hsa, _⟩
  · exact hpos
  · exfalso
    obtain ⟨I, hIo, ⟨x₀, hx₀⟩, hfix⟩ := hg
    obtain ⟨u₀, rfl⟩ := QuotientAddGroup.mk_surjective x₀
    have hcont_coe : Continuous ((↑) : ℝ → UnitAddCircle) := continuous_quotient_mk'
    have hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹' I ∈ 𝓝 u₀ :=
      hcont_coe.continuousAt.preimage_mem_nhds (hIo.mem_nhds hx₀)
    have hproj0 : (H u₀ : UnitAddCircle) = (u₀ : UnitAddCircle) := by
      rw [hL.semiconj u₀, hfix _ hx₀]
    obtain ⟨k, hk0⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (H u₀) u₀).mp hproj0
    have hsub_cont : ContinuousAt (fun u : ℝ ↦ H u - u) u₀ :=
      H.continuous.continuousAt.sub continuousAt_id
    have hnear : {u : ℝ | |(H u - u) - (k : ℝ)| < 1} ∈ 𝓝 u₀ := by
      have hball : Metric.ball (H u₀ - u₀) 1 ∈ 𝓝 (H u₀ - u₀) :=
        Metric.ball_mem_nhds (H u₀ - u₀) zero_lt_one
      filter_upwards [hsub_cont.preimage_mem_nhds hball] with u hu
      have hu' : dist (H u - u) (H u₀ - u₀) < 1 := hu
      rwa [Real.dist_eq, hk0] at hu'
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hpre hnear)
    let u₁ : ℝ := u₀ - δ / 2
    let u₂ : ℝ := u₀ + δ / 2
    have hu₁_ball : u₁ ∈ Metric.ball u₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, show u₁ - u₀ = -(δ / 2) by dsimp [u₁]; ring, abs_neg,
        abs_of_pos (half_pos hδ)]
      linarith
    have hu₂_ball : u₂ ∈ Metric.ball u₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, show u₂ - u₀ = δ / 2 by dsimp [u₂]; ring,
        abs_of_pos (half_pos hδ)]
      linarith
    have hconst : ∀ u ∈ Metric.ball u₀ δ, H u = u + (k : ℝ) := fun u hu ↦ by
      obtain ⟨huI, hu_lt⟩ := hsub hu
      have hproj : (H u : UnitAddCircle) = (u : UnitAddCircle) := by
        rw [hL.semiconj u, hfix _ huI]
      obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (H u) u).mp hproj
      have hmk : |((m - k : ℤ) : ℝ)| < 1 := by
        change |(H u - u) - (k : ℝ)| < 1 at hu_lt
        simpa [hm, Int.cast_sub] using hu_lt
      have hmk_int : |m - k| < 1 := by exact_mod_cast hmk
      have hmk_eq : m = k := sub_eq_zero.mp (Int.abs_lt_one_iff.mp hmk_int)
      linarith [hm, congrArg (Int.cast (R := ℝ)) hmk_eq]
    have hu₁₂ : u₁ < u₂ := by dsimp [u₁, u₂]; linarith
    have hlt : H u₂ < H u₁ := hsa hu₁₂
    rw [hconst u₁ hu₁_ball, hconst u₂ hu₂_ball] at hlt
    linarith

/-- Negative witness: the half-turn rotation `circleRotHomeo (1/2 : ℝ)` is not trivial on any
nonempty open subset of `UnitAddCircle`. -/
theorem not_isTrivialOnOpenHomeo_half_rot :
    ¬ IsTrivialOnOpenHomeo (circleRotHomeo ((1 / 2 : ℝ) : UnitAddCircle)) := by
  rintro ⟨I, _, ⟨x, hx⟩, hfix⟩
  have h1 := hfix x hx
  rw [circleRotHomeo_apply] at h1
  have h0 : ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by simpa using h1
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
  rw [zsmul_eq_mul, mul_one] at hk
  have hk_lt : (0 : ℤ) < k ∧ k < 1 := by
    constructor
    · exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
    · exact_mod_cast (by linarith : (k : ℝ) < (1 : ℝ))
  omega

/-- For a subgroup $G \le \mathrm{Homeo}(\mathbb{S}^1)$, `circleHomeoTrivSet G` is the subset
$G_{\mathrm{triv}}$ of elements in $G$ that fix some nonempty open subset of $\mathbb{S}^1$
pointwise. -/
@[expose] def circleHomeoTrivSet (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)) : Set G :=
  {g : G | IsTrivialOnOpenHomeo g.1}

/-- Definitional equality for `circleHomeoTrivSet`. -/
lemma circleHomeoTrivSet_def (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)) :
    circleHomeoTrivSet G = {g : G | IsTrivialOnOpenHomeo g.1} := rfl

/-- Membership characterization for `circleHomeoTrivSet`. -/
@[simp, grind =] lemma mem_circleHomeoTrivSet_iff
    {G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)} {g : G} :
    g ∈ circleHomeoTrivSet G ↔ IsTrivialOnOpenHomeo g.1 := Iff.rfl

/-- `1 ∈ circleHomeoTrivSet G` for any subgroup `G`. -/
lemma one_mem_circleHomeoTrivSet (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)) :
    (1 : G) ∈ circleHomeoTrivSet G := isTrivialOnOpenHomeo_one

/-- `circleHomeoTrivSet G` is closed under inversion. -/
lemma inv_mem_circleHomeoTrivSet {G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)} {g : G}
    (hg : g ∈ circleHomeoTrivSet G) : g⁻¹ ∈ circleHomeoTrivSet G := hg.inv

/-- For a subgroup $G \le \mathrm{Homeo}(\mathbb{S}^1)$, `circleHomeoRotSet G` is the subset of
rigid circle rotations lying in $G$. -/
@[expose] def circleHomeoRotSet (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)) : Set G :=
  {g : G | ∃ α : UnitAddCircle, g.1 = circleRotHomeo α}

/-- Definitional equality for `circleHomeoRotSet`. -/
lemma circleHomeoRotSet_def (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)) :
    circleHomeoRotSet G = {g : G | ∃ α : UnitAddCircle, g.1 = circleRotHomeo α} := rfl

/-- Membership characterization for `circleHomeoRotSet`. -/
@[grind =] lemma mem_circleHomeoRotSet_iff
    {G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)} {g : G} :
    g ∈ circleHomeoRotSet G ↔ ∃ α : UnitAddCircle, g.1 = circleRotHomeo α := Iff.rfl

/-- `1 ∈ circleHomeoRotSet G` for any subgroup `G`. -/
@[simp] lemma one_mem_circleHomeoRotSet (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)) :
    (1 : G) ∈ circleHomeoRotSet G := ⟨0, circleRotHomeo_zero.symm⟩

/-- `circleHomeoRotSet G` is closed under inversion. -/
lemma inv_mem_circleHomeoRotSet {G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)} {g : G}
    (hg : g ∈ circleHomeoRotSet G) : g⁻¹ ∈ circleHomeoRotSet G := by
  obtain ⟨α, hα⟩ := hg
  refine ⟨-α, ?_⟩
  rw [Subgroup.coe_inv, hα, circleRotHomeo_neg]

/-- Rigid circle rotation bundled as an element of $\mathrm{PAff}_+(\mathbf{S}^1)$
(`Dynamics.paffPosCircleSubgroup`). -/
@[expose] def paffPosRotHomeo (α : UnitAddCircle) : paffPosCircleSubgroup :=
  ⟨circleRotHomeo α, circleRotHomeo_mem_paffPosCircleSubgroup α⟩

/-- Definitional equality for `paffPosRotHomeo`. -/
lemma paffPosRotHomeo_def (α : UnitAddCircle) :
    paffPosRotHomeo α = ⟨circleRotHomeo α, circleRotHomeo_mem_paffPosCircleSubgroup α⟩ := rfl

/-- Underlying homeomorphism of `paffPosRotHomeo α`. -/
@[simp, grind =] lemma val_paffPosRotHomeo (α : UnitAddCircle) :
    (paffPosRotHomeo α : UnitAddCircle ≃ₜ UnitAddCircle) = circleRotHomeo α := rfl

/-- Zero rotation in `paffPosCircleSubgroup` is `1`. -/
@[simp] theorem paffPosRotHomeo_zero : paffPosRotHomeo 0 = 1 :=
  Subtype.ext circleRotHomeo_zero

/-- Addition of angles corresponds to multiplication of `paffPosRotHomeo`. -/
theorem paffPosRotHomeo_add (α β : UnitAddCircle) :
    paffPosRotHomeo (α + β) = paffPosRotHomeo α * paffPosRotHomeo β :=
  Subtype.ext (circleRotHomeo_add α β)

/-- Negation of angles corresponds to inversion of `paffPosRotHomeo`. -/
theorem paffPosRotHomeo_neg (α : UnitAddCircle) :
    paffPosRotHomeo (-α) = (paffPosRotHomeo α)⁻¹ :=
  Subtype.ext (circleRotHomeo_neg α)

/-- Natural-number scalar multiples of angles correspond to powers of `paffPosRotHomeo`. -/
theorem paffPosRotHomeo_nsmul (n : ℕ) (α : UnitAddCircle) :
    paffPosRotHomeo (n • α) = paffPosRotHomeo α ^ n :=
  Subtype.ext (circleRotHomeo_nsmul n α)

/-- Integer scalar multiples of angles correspond to integer powers of `paffPosRotHomeo`. -/
theorem paffPosRotHomeo_zsmul (k : ℤ) (α : UnitAddCircle) :
    paffPosRotHomeo (k • α) = paffPosRotHomeo α ^ k :=
  Subtype.ext (circleRotHomeo_zsmul k α)

/-- `paffPosRotHomeo` is injective on `UnitAddCircle`. -/
theorem paffPosRotHomeo_injective : Function.Injective paffPosRotHomeo :=
  fun _ _ h ↦ circleRotHomeo_injective (congrArg Subtype.val h)

/-- Every `paffPosRotHomeo α` lies in `circleHomeoRotSet paffPosCircleSubgroup`. -/
theorem paffPosRotHomeo_mem_circleHomeoRotSet (α : UnitAddCircle) :
    paffPosRotHomeo α ∈ circleHomeoRotSet paffPosCircleSubgroup := ⟨α, rfl⟩

/-- `circleHomeoRotSet paffPosCircleSubgroup` coincides with `Set.range paffPosRotHomeo`. -/
theorem circleHomeoRotSet_paffPos_eq_range :
    circleHomeoRotSet paffPosCircleSubgroup = Set.range paffPosRotHomeo := by
  ext g
  simp only [mem_circleHomeoRotSet_iff, Set.mem_range]
  exact ⟨fun ⟨α, hα⟩ ↦ ⟨α, Subtype.ext hα.symm⟩, fun ⟨α, hα⟩ ↦ ⟨α, congrArg Subtype.val hα.symm⟩⟩

end LocallyTrivialHomeo

section LocallyTrivialDiffeo

/-- A smooth circle diffeomorphism $g \in \mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$ is *trivial
on some open set* if there exists a nonempty open subset $I \subseteq \mathbb{S}^1$ fixed pointwise
by $g$. -/
@[expose] def IsTrivialOnOpenDiffeo (g : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞) : Prop :=
  ∃ I : Set UnitAddCircle, IsOpen I ∧ I.Nonempty ∧ ∀ x ∈ I, g x = x

/-- Definitional equality for `IsTrivialOnOpenDiffeo`. -/
lemma isTrivialOnOpenDiffeo_def (g : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞) :
    IsTrivialOnOpenDiffeo g =
      (∃ I : Set UnitAddCircle, IsOpen I ∧ I.Nonempty ∧ ∀ x ∈ I, g x = x) := rfl

/-- Logical characterization of `IsTrivialOnOpenDiffeo`. -/
@[grind =] lemma isTrivialOnOpenDiffeo_iff {g : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞} :
    IsTrivialOnOpenDiffeo g ↔
      ∃ I : Set UnitAddCircle, IsOpen I ∧ I.Nonempty ∧ ∀ x ∈ I, g x = x := Iff.rfl

/-- `IsTrivialOnOpenDiffeo g` is equivalent to `IsTrivialOnOpenHomeo g.toHomeomorph`. -/
theorem isTrivialOnOpenDiffeo_iff_toHomeomorph {g : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞} :
    IsTrivialOnOpenDiffeo g ↔ IsTrivialOnOpenHomeo g.toHomeomorph := Iff.rfl

/-- The identity diffeomorphism `1` is trivial on `Set.univ`. -/
@[simp] theorem isTrivialOnOpenDiffeo_one :
    IsTrivialOnOpenDiffeo (1 : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞) :=
  ⟨Set.univ, isOpen_univ, Set.univ_nonempty, fun _ _ ↦ rfl⟩

/-- Inversion preserves `IsTrivialOnOpenDiffeo`. -/
theorem IsTrivialOnOpenDiffeo.inv {g : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞}
    (hg : IsTrivialOnOpenDiffeo g) : IsTrivialOnOpenDiffeo g⁻¹ := by
  rw [isTrivialOnOpenDiffeo_iff_toHomeomorph] at hg ⊢
  have hinv : (g⁻¹).toHomeomorph = g.toHomeomorph⁻¹ := by
    simpa using map_inv Diffeomorph.toHomeomorphHom g
  rw [hinv]
  exact hg.inv

/-- Every smooth circle diffeomorphism in $\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$ that fixes
a nonempty open set pointwise automatically lies in `Dynamics.orientationPreservingDiffSubgroup`. -/
theorem mem_orientationPreservingDiffSubgroup_of_isTrivialOnOpenDiffeo
    {g : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞} (hg : IsTrivialOnOpenDiffeo g) :
    g ∈ orientationPreservingDiffSubgroup :=
  mem_orientationPreservingDiffSubgroup_iff.mpr (hasDegPosOneLift_of_isTrivialOnOpenHomeo hg)

/-- The subset $G_{\mathrm{triv}} \subseteq \mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$ of smooth
circle diffeomorphisms fixing some nonempty open set pointwise. -/
@[expose] def smoothCircleTrivSet : Set (TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞) :=
  {g | IsTrivialOnOpenDiffeo g}

/-- Definitional equality for `smoothCircleTrivSet`. -/
lemma smoothCircleTrivSet_def :
    smoothCircleTrivSet = {g : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞ | IsTrivialOnOpenDiffeo g} := rfl

/-- Membership characterization for `smoothCircleTrivSet`. -/
@[simp, grind =] lemma mem_smoothCircleTrivSet_iff {g : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞} :
    g ∈ smoothCircleTrivSet ↔ IsTrivialOnOpenDiffeo g := Iff.rfl

/-- `1 ∈ smoothCircleTrivSet`. -/
lemma one_mem_smoothCircleTrivSet :
    (1 : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞) ∈ smoothCircleTrivSet := isTrivialOnOpenDiffeo_one

/-- `smoothCircleTrivSet` is closed under inversion. -/
lemma inv_mem_smoothCircleTrivSet {g : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞}
    (hg : g ∈ smoothCircleTrivSet) : g⁻¹ ∈ smoothCircleTrivSet := hg.inv

/-- Every element of `smoothCircleTrivSet` is orientation-preserving. -/
theorem smoothCircleTrivSet_subset_orientationPreservingDiffSubgroup :
    smoothCircleTrivSet ⊆ (orientationPreservingDiffSubgroup : Set _) :=
  fun _ hg ↦ mem_orientationPreservingDiffSubgroup_of_isTrivialOnOpenDiffeo hg

/-- The subset $\mathrm{T} \subseteq \mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$ of all smooth
rigid circle rotations. -/
@[expose] noncomputable def smoothCircleRotSet : Set (TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞) :=
  Set.range circleRotDiffeo

/-- Definitional equality for `smoothCircleRotSet`. -/
lemma smoothCircleRotSet_def : smoothCircleRotSet = Set.range circleRotDiffeo := rfl

/-- Membership characterization for `smoothCircleRotSet`. -/
@[grind =] lemma mem_smoothCircleRotSet_iff {g : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞} :
    g ∈ smoothCircleRotSet ↔ ∃ α : UnitAddCircle, circleRotDiffeo α = g := Iff.rfl

/-- `1 ∈ smoothCircleRotSet`. -/
@[simp] lemma one_mem_smoothCircleRotSet :
    (1 : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞) ∈ smoothCircleRotSet := ⟨0, circleRotDiffeo_zero⟩

/-- Every `circleRotDiffeo α` lies in `smoothCircleRotSet`. -/
@[simp] lemma circleRotDiffeo_mem_smoothCircleRotSet (α : UnitAddCircle) :
    circleRotDiffeo α ∈ smoothCircleRotSet := ⟨α, rfl⟩

/-- `smoothCircleRotSet` is closed under inversion. -/
lemma inv_mem_smoothCircleRotSet {g : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞}
    (hg : g ∈ smoothCircleRotSet) : g⁻¹ ∈ smoothCircleRotSet := by
  obtain ⟨α, rfl⟩ := hg
  exact ⟨-α, circleRotDiffeo_neg α⟩

/-- Every smooth rigid rotation is orientation-preserving. -/
theorem smoothCircleRotSet_subset_orientationPreservingDiffSubgroup :
    smoothCircleRotSet ⊆ (orientationPreservingDiffSubgroup : Set _) := by
  rintro _ ⟨α, rfl⟩
  exact circleRotDiffeo_mem_orientationPreservingDiffSubgroup α

/-- Negative witness in $\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$: the orientation-reversing
reflection `negDiffeo` belongs to neither `smoothCircleTrivSet` nor `smoothCircleRotSet`. -/
theorem negDiffeo_notMem_triv_union_rot :
    negDiffeo ∉ smoothCircleTrivSet ∪ smoothCircleRotSet := by
  rintro (htriv | hrot)
  · exact negDiffeo_notMem_orientationPreservingDiffSubgroup
      (smoothCircleTrivSet_subset_orientationPreservingDiffSubgroup htriv)
  · exact negDiffeo_notMem_orientationPreservingDiffSubgroup
      (smoothCircleRotSet_subset_orientationPreservingDiffSubgroup hrot)

end LocallyTrivialDiffeo

section InterpolatingCircleSubgroup

/-- A subgroup $G \le \mathrm{Homeo}(\mathbb{S}^1)$ is an *interpolating circle subgroup* if its
elements admit degree-$+1$ lifts, it contains all rigid circle rotations, and every cyclic
piecewise-linear node datum $(x, y)$ can be realized in $G$ up to arbitrarily small
$\varepsilon > 0$ rounding neighborhoods around the nodes. Both $\mathrm{PAff}_+(\mathbf{S}^1)$ and
the image of $\mathrm{Diff}_+^\infty(\mathbb{R}/\mathbb{Z})$ satisfy this interface. -/
class IsInterpolatingCircleSubgroup
    (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)) : Prop where
  /-- Every element of `G` admits a degree-$+1$ homeomorphic real lift. -/
  hasDegPosOneLift_of_mem : ∀ {g : UnitAddCircle ≃ₜ UnitAddCircle}, g ∈ G → HasDegPosOneLift g
  /-- Every rigid circle rotation `circleRotHomeo α` belongs to `G`. -/
  circleRotHomeo_mem : ∀ α : UnitAddCircle, circleRotHomeo α ∈ G
  /-- Every cyclic piecewise-linear node datum admits a realization in `G` whose degree-$+1$ lift
  agrees with `plCircleLift x y` away from $\varepsilon$-neighborhoods of the nodes. -/
  exists_mem_eq_plCircleLift :
    ∀ {n : ℕ} [NeZero n] (x y : Fin n → ℝ), StrictMono x →
      x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1 →
      StrictMono y →
      y ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < y ⟨0, NeZero.pos n⟩ + 1 →
      ∀ {ε : ℝ}, 0 < ε →
      ∃ φ ∈ G, ∃ F : ℝ ≃ₜ ℝ, IsCircleMapLift F φ ∧ StrictMono F ∧
        (∀ u : ℝ, F (u + 1) = F u + 1) ∧
        ∀ (k : Fin n) {u : ℝ},
          u ∈ Set.Icc (extCircleNodes x k.castSucc + ε) (extCircleNodes x k.succ - ε) →
          F u = plCircleLift x y u

/-- Rigid circle rotation bundled as an element of any `IsInterpolatingCircleSubgroup G`. -/
@[expose] def circleSubgroupRot (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] (α : UnitAddCircle) : G :=
  ⟨circleRotHomeo α, IsInterpolatingCircleSubgroup.circleRotHomeo_mem α⟩

/-- Definitional equality for `circleSubgroupRot`. -/
lemma circleSubgroupRot_def (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] (α : UnitAddCircle) :
    circleSubgroupRot G α =
      ⟨circleRotHomeo α, IsInterpolatingCircleSubgroup.circleRotHomeo_mem α⟩ := rfl

/-- Underlying homeomorphism of `circleSubgroupRot G α`. -/
@[simp, grind =] lemma val_circleSubgroupRot (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] (α : UnitAddCircle) :
    (circleSubgroupRot G α : UnitAddCircle ≃ₜ UnitAddCircle) = circleRotHomeo α := rfl

/-- Zero rotation in `G` is `1`. -/
@[simp] theorem circleSubgroupRot_zero (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] : circleSubgroupRot G 0 = 1 :=
  Subtype.ext circleRotHomeo_zero

/-- Addition of angles corresponds to multiplication of `circleSubgroupRot G`. -/
theorem circleSubgroupRot_add (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] (α β : UnitAddCircle) :
    circleSubgroupRot G (α + β) = circleSubgroupRot G α * circleSubgroupRot G β :=
  Subtype.ext (circleRotHomeo_add α β)

/-- Negation of angles corresponds to inversion of `circleSubgroupRot G`. -/
theorem circleSubgroupRot_neg (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] (α : UnitAddCircle) :
    circleSubgroupRot G (-α) = (circleSubgroupRot G α)⁻¹ :=
  Subtype.ext (circleRotHomeo_neg α)

/-- Natural-number scalar multiples of angles correspond to powers of `circleSubgroupRot G`. -/
theorem circleSubgroupRot_nsmul (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] (n : ℕ) (α : UnitAddCircle) :
    circleSubgroupRot G (n • α) = circleSubgroupRot G α ^ n :=
  Subtype.ext (circleRotHomeo_nsmul n α)

/-- Integer scalar multiples of angles correspond to integer powers of `circleSubgroupRot G`. -/
theorem circleSubgroupRot_zsmul (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] (k : ℤ) (α : UnitAddCircle) :
    circleSubgroupRot G (k • α) = circleSubgroupRot G α ^ k :=
  Subtype.ext (circleRotHomeo_zsmul k α)

/-- All rotations in `G` commute with one another. -/
theorem circleSubgroupRot_comm (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] (α β : UnitAddCircle) :
    Commute (circleSubgroupRot G α) (circleSubgroupRot G β) := by
  change circleSubgroupRot G α * circleSubgroupRot G β =
    circleSubgroupRot G β * circleSubgroupRot G α
  rw [← circleSubgroupRot_add, add_comm, circleSubgroupRot_add]

/-- Every `circleSubgroupRot G α` lies in `circleHomeoRotSet G`. -/
theorem circleSubgroupRot_mem_circleHomeoRotSet (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] (α : UnitAddCircle) :
    circleSubgroupRot G α ∈ circleHomeoRotSet G := ⟨α, rfl⟩

/-- $\mathrm{PAff}_+(\mathbf{S}^1)$ (`Dynamics.paffPosCircleSubgroup`) is an interpolating circle
subgroup. -/
instance instIsInterpolatingCircleSubgroupPaffPos :
    IsInterpolatingCircleSubgroup paffPosCircleSubgroup where
  hasDegPosOneLift_of_mem h := (mem_paffPosCircleSubgroup_iff.mp h).1
  circleRotHomeo_mem := circleRotHomeo_mem_paffPosCircleSubgroup
  exists_mem_eq_plCircleLift {_} _ x y hx hx_span hy hy_span {_} _ :=
    ⟨piecewiseLinearCircleHomeomorph x y hx hx_span hy hy_span,
      piecewiseLinearCircleHomeomorph_mem_paffPosCircleSubgroup x y hx hx_span hy hy_span,
      plCircleLiftHomeomorph x y hx hx_span hy hy_span,
      isCircleMapLift_plCircleLift hx hx_span hy hy_span,
      strictMono_plCircleLiftHomeomorph hx hx_span hy hy_span,
      plCircleLiftHomeomorph_add_one hx hx_span hy hy_span,
      fun _ _ _ ↦ rfl⟩

/-- `circleSubgroupRot paffPosCircleSubgroup` agrees definitionally with `paffPosRotHomeo`. -/
@[simp] lemma circleSubgroupRot_paffPos_eq (α : UnitAddCircle) :
    circleSubgroupRot paffPosCircleSubgroup α = paffPosRotHomeo α := rfl

/-- The subgroup of `UnitAddCircle ≃ₜ UnitAddCircle` consisting of underlying homeomorphisms of
orientation-preserving $C^\infty$ circle diffeomorphisms. -/
@[expose] noncomputable def smoothPosHomeoSubgroup : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle) :=
  orientationPreservingDiffSubgroup.map Diffeomorph.toHomeomorphHom

/-- Definitional equality for `smoothPosHomeoSubgroup`. -/
lemma smoothPosHomeoSubgroup_def :
    smoothPosHomeoSubgroup =
      orientationPreservingDiffSubgroup.map Diffeomorph.toHomeomorphHom := rfl

private lemma surjective_of_continuous_add_one {F : ℝ → ℝ} (hFc : Continuous F)
    (hper : ∀ u : ℝ, F (u + 1) = F u + 1) : Surjective F := by
  have hdeg : circleLiftDegree F = 1 :=
    (eq_circleLiftDegree_of_map_add_one (d := 1) fun x ↦ by simpa using hper x).symm
  let φ₀ : UnitAddCircle → UnitAddCircle :=
    Function.Periodic.lift (f := fun x : ℝ ↦ (F x : UnitAddCircle)) fun x ↦ by
      dsimp; rw [hper, AddCircle.coe_add_period]
  have hL : IsCircleMapLift F φ₀ := ⟨hFc, fun _ ↦ rfl⟩
  exact hL.surjective_of_degree_eq_one hdeg

/-- The homeomorphism image `smoothPosHomeoSubgroup` of
$\mathrm{Diff}_+^\infty(\mathbb{R}/\mathbb{Z})$ is an interpolating circle subgroup via smooth
bump-function rounding (`Dynamics.smoothPiecewiseLinearCircleDiffeomorph`). -/
instance instIsInterpolatingCircleSubgroupSmoothPos :
    IsInterpolatingCircleSubgroup smoothPosHomeoSubgroup where
  hasDegPosOneLift_of_mem := by
    rintro _ ⟨ψ, hψ, rfl⟩
    rw [Diffeomorph.toHomeomorphHom_apply]
    exact mem_orientationPreservingDiffSubgroup_iff.mp hψ
  circleRotHomeo_mem α :=
    ⟨circleRotDiffeo α, circleRotDiffeo_mem_orientationPreservingDiffSubgroup α, by
      rw [Diffeomorph.toHomeomorphHom_apply, toHomeomorph_circleRotDiffeo]⟩
  exists_mem_eq_plCircleLift {n} _ x y hx hx_span hy hy_span {ε} hε := by
    let ψ := smoothPiecewiseLinearCircleDiffeomorph x y hx hx_span hy hy_span ε hε
    let F_fun := mollifyCircleLift ε hε (plCircleLift x y)
    have hFc : Continuous F_fun :=
      (contDiff_mollifyCircleLift ε hε (continuous_plCircleLift y hx hx_span)).continuous
    have hper : ∀ u : ℝ, F_fun (u + 1) = F_fun u + 1 :=
      mollifyCircleLift_add_one ε hε (continuous_plCircleLift y hx hx_span)
        (plCircleLift_add_one x y)
    have hsm : StrictMono F_fun :=
      strictMono_of_deriv_pos (deriv_mollify_plCircleLift_pos x y hx hx_span hy hy_span ε hε)
    let F : ℝ ≃ₜ ℝ :=
      (hsm.orderIsoOfSurjective F_fun (surjective_of_continuous_add_one hFc hper)).toHomeomorph
    have hF_apply : ∀ u : ℝ, F u = F_fun u := fun _ ↦ rfl
    refine ⟨ψ.toHomeomorph, ⟨ψ,
      smoothPiecewiseLinearCircleDiffeomorph_mem_orientationPreservingDiffSubgroup
        x y hx hx_span hy hy_span ε hε, Diffeomorph.toHomeomorphHom_apply ψ⟩,
      F, ⟨F.continuous, fun u ↦ ?_⟩, hsm, hper, fun k {u} hu ↦ ?_⟩
    · rw [hF_apply]
      exact (smoothPiecewiseLinearCircleDiffeomorph_coe x y hx hx_span hy hy_span ε hε u).symm
    · rw [hF_apply]
      let slope : ℝ := (extCircleNodes y k.succ - extCircleNodes y k.castSucc) /
        (extCircleNodes x k.succ - extCircleNodes x k.castSucc)
      let b : ℝ := extCircleNodes y k.castSucc - slope * extCircleNodes x k.castSucc
      have haff : ∀ v ∈ Set.Ioo (u - ε) (u + ε), plCircleLift x y v = slope * v + b := by
        intro v hv
        have hv_sub : v ∈ Set.Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ) :=
          ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
        have hsmX := strictMono_extCircleNodes hx hx_span
        have hv_Icc : v ∈ Set.Icc (x ⟨0, NeZero.pos n⟩) (x ⟨0, NeZero.pos n⟩ + 1) :=
          ⟨by rw [← extCircleNodes_zero x]; exact (hsmX.monotone (Fin.zero_le _)).trans hv_sub.1,
            by rw [← extCircleNodes_last x]; exact hv_sub.2.trans (hsmX.monotone (Fin.le_last _))⟩
        rw [plCircleLift_eq_plCircleBase_of_mem_Icc y hx hx_span hv_Icc,
          plCircleBase_eq_affine_of_mem_Icc y hx hx_span k hv_sub]
        dsimp only [slope, b]
        field_simp [(extCircleNodes_step_pos hx hx_span k).ne']
        ring
      exact mollifyCircleLift_eq_of_affine_on_Ioo ε hε haff

/-- Canonical multiplicative equivalence between `orientationPreservingDiffSubgroup` and its
homeomorphism image `smoothPosHomeoSubgroup`. -/
@[expose] noncomputable def orientationPreservingDiffMulEquiv :
    orientationPreservingDiffSubgroup ≃* smoothPosHomeoSubgroup :=
  Subgroup.equivMapOfInjective orientationPreservingDiffSubgroup Diffeomorph.toHomeomorphHom
    Diffeomorph.toHomeomorphHom_injective

/-- Forward evaluation of `orientationPreservingDiffMulEquiv`. -/
@[simp] lemma val_orientationPreservingDiffMulEquiv
    (g : orientationPreservingDiffSubgroup) :
    (orientationPreservingDiffMulEquiv g : UnitAddCircle ≃ₜ UnitAddCircle) = g.1.toHomeomorph := by
  change Diffeomorph.toHomeomorphHom g.1 = g.1.toHomeomorph
  exact Diffeomorph.toHomeomorphHom_apply g.1

/-- `orientationPreservingDiffMulEquiv` carries smooth rotations to `circleSubgroupRot`. -/
@[simp] lemma orientationPreservingDiffMulEquiv_rot (α : UnitAddCircle) :
    orientationPreservingDiffMulEquiv
        ⟨circleRotDiffeo α, circleRotDiffeo_mem_orientationPreservingDiffSubgroup α⟩ =
      circleSubgroupRot smoothPosHomeoSubgroup α := by
  apply Subtype.ext
  rw [val_orientationPreservingDiffMulEquiv, val_circleSubgroupRot, toHomeomorph_circleRotDiffeo]

/-- Positive non-identity witness: every interpolating circle subgroup $G$ contains a non-identity
element in `circleHomeoTrivSet G`. -/
theorem exists_ne_one_mem_circleHomeoTrivSet (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] :
    ∃ g : G, g ≠ 1 ∧ g ∈ circleHomeoTrivSet G := by
  let x : Fin 3 → ℝ := ![0, 1 / 2, 3 / 4]
  let y : Fin 3 → ℝ := ![0, 1 / 2, 5 / 8]
  have hx : StrictMono x := by
    intro i j hij; (fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢); norm_num
  have hx_span : x ⟨3 - 1, by decide⟩ < x ⟨0, by decide⟩ + 1 := by
    change x 2 < x 0 + 1; norm_num [x]
  have hy : StrictMono y := by
    intro i j hij; (fin_cases i <;> fin_cases j <;> simp [y] at hij ⊢); norm_num
  have hy_span : y ⟨3 - 1, by decide⟩ < y ⟨0, by decide⟩ + 1 := by
    change y 2 < y 0 + 1; norm_num [y]
  have hε : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨φ, hφG, F, hL, _, _, hFeq⟩ :=
    IsInterpolatingCircleSubgroup.exists_mem_eq_plCircleLift (G := G) x y hx hx_span hy hy_span hε
  have hx0 : extCircleNodes x (0 : Fin 3).castSucc = 0 := by simp [x]
  have hx1 : extCircleNodes x (1 : Fin 3).castSucc = 1 / 2 := by
    simpa [x] using extCircleNodes_castSucc x (1 : Fin 3)
  have hx2 : extCircleNodes x (1 : Fin 3).succ = 3 / 4 := by
    change extCircleNodes x (2 : Fin 3).castSucc = 3 / 4
    simpa [x] using extCircleNodes_castSucc x (2 : Fin 3)
  have hy0 : extCircleNodes y (0 : Fin 3).castSucc = 0 := by simp [y]
  have hy1 : extCircleNodes y (1 : Fin 3).castSucc = 1 / 2 := by
    simpa [y] using extCircleNodes_castSucc y (1 : Fin 3)
  have hy2 : extCircleNodes y (1 : Fin 3).succ = 5 / 8 := by
    change extCircleNodes y (2 : Fin 3).castSucc = 5 / 8
    simpa [y] using extCircleNodes_castSucc y (2 : Fin 3)
  refine ⟨⟨φ, hφG⟩, ?_, ?_⟩
  · intro h1
    have hφ1 : φ = 1 := congrArg Subtype.val h1
    have hu_sub : (5 / 8 : ℝ) ∈
        Set.Icc (extCircleNodes x (1 : Fin 3).castSucc + 1 / 16)
          (extCircleNodes x (1 : Fin 3).succ - 1 / 16) := by
      rw [hx1, hx2]; constructor <;> norm_num
    have hFu : F (5 / 8) = 9 / 16 := by
      rw [hFeq 1 hu_sub, plCircleLift_eq_plCircleBase_of_mem_Icc y hx hx_span
        (by simp [x]; constructor <;> norm_num),
        plCircleBase_eq_affine_of_mem_Icc y hx hx_span 1
          (by rw [hx1, hx2]; constructor <;> norm_num),
        hx1, hx2, hy1, hy2]
      norm_num
    have hproj := hL.semiconj (5 / 8)
    rw [hFu, hφ1] at hproj
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (9 / 16) (5 / 8)).mp hproj
    have hk1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
    have hk2 : k < (0 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < (0 : ℝ))
    omega
  · rw [mem_circleHomeoTrivSet_iff]
    refine ⟨((↑) : ℝ → UnitAddCircle) '' Set.Ioo (1 / 16) (7 / 16),
      QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo,
      ⟨((1 / 4 : ℝ) : UnitAddCircle), 1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hx01 : extCircleNodes x (0 : Fin 3).succ = 1 / 2 := hx1
    have hy01 : extCircleNodes y (0 : Fin 3).succ = 1 / 2 := hy1
    have hu_sub : u ∈
        Set.Icc (extCircleNodes x (0 : Fin 3).castSucc + 1 / 16)
          (extCircleNodes x (0 : Fin 3).succ - 1 / 16) := by
      rw [hx0, hx01]; constructor <;> linarith [hu.1, hu.2]
    have hFu : F u = u := by
      rw [hFeq 0 hu_sub, plCircleLift_eq_plCircleBase_of_mem_Icc y hx hx_span
        ⟨by simp [x]; linarith [hu.1], by simp [x]; linarith [hu.2]⟩,
        plCircleBase_eq_affine_of_mem_Icc y hx hx_span 0
          (by rw [hx0, hx01]; constructor <;> linarith [hu.1, hu.2]),
        hx0, hx01, hy0, hy01]
      ring
    rw [← hL.semiconj u, hFu]

/-- Positive non-identity witness in $\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$: there exists a
non-identity smooth circle diffeomorphism in `smoothCircleTrivSet`. -/
theorem exists_ne_one_mem_smoothCircleTrivSet :
    ∃ g : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞, g ≠ 1 ∧ g ∈ smoothCircleTrivSet := by
  obtain ⟨h, hne, htriv⟩ := exists_ne_one_mem_circleHomeoTrivSet smoothPosHomeoSubgroup
  let g := orientationPreservingDiffMulEquiv.symm h
  refine ⟨g.1, fun hg1 ↦ hne ?_, ?_⟩
  · have hg_eq : g = 1 := Subtype.ext hg1
    have hh_eq := congrArg orientationPreservingDiffMulEquiv hg_eq
    simpa [g] using hh_eq
  · rw [mem_smoothCircleTrivSet_iff, isTrivialOnOpenDiffeo_iff_toHomeomorph]
    have hto : g.1.toHomeomorph = h.1 := by
      rw [← val_orientationPreservingDiffMulEquiv g]
      exact congrArg Subtype.val (orientationPreservingDiffMulEquiv.apply_symm_apply h)
    rwa [hto]

end InterpolatingCircleSubgroup

end Papers.arxiv_2104_11973
