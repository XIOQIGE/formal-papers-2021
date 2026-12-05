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

public import Papers.arxiv_2108_06308.Defs

/-!
# Dynamical Open-Cover Joins and Mean Dimension Definitions

Dynamical open-cover joins $\bigvee_{n \in \Omega} T^n \mathcal{U}$, mean topological dimension
$\mathrm{mdim}(X, \mathbb{Z}^k, T)$, lattice-tube cubes $B_r(V) \cap [-N, N]^k$, and directional
mean dimension $\mathrm{mdim}(X, T, V)$.

## Main declarations

- **Dynamical open-cover joins**:
  `Papers.arxiv_2108_06308.dynCoverJoin`,
  `Papers.arxiv_2108_06308.coverDeg_dynCoverJoin_union_le`,
  `Papers.arxiv_2108_06308.coverDeg_dynCoverJoin_biUnion_le`,
  `Papers.arxiv_2108_06308.coverDeg_dynCoverJoin_translate`,
  `Papers.arxiv_2108_06308.coverDeg_dynCoverJoin_le_widim_of_lebesgue`,
  `Papers.arxiv_2108_06308.dynWidim_le_coverDeg_dynCoverJoin_of_coverMesh_lt`,
  `Papers.arxiv_2108_06308.dynCoverJoin_intBox_eq`.
- **Mean dimension and directional mean dimension**:
  `Papers.arxiv_2108_06308.meanDimCover`,
  `Papers.arxiv_2108_06308.meanDim`,
  `Papers.arxiv_2108_06308.tubeCube`,
  `Papers.arxiv_2108_06308.directionalMeanDimWith`,
  `Papers.arxiv_2108_06308.tendsto_directionalMeanDimWith_nhdsGT`,
  `Papers.arxiv_2108_06308.directionalMeanDim`,
  `Papers.arxiv_2108_06308.directionalMeanDimCover`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.06308v2`, Sections 2.4–3,
lines 158–197):

- Subsection 2.4, Equation `(2.1)` (lines 158–166): `dynCoverJoin`, `meanDimCover`,
  `meanDim`.
- Equation `(3.1)`, Equation `(3.2)` (lines 169–197): `tubeCube`,
  `directionalMeanDimWith`, `tendsto_directionalMeanDimWith_nhdsGT`, `directionalMeanDim`,
  `directionalMeanDimCover`.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2108_06308

section DynCoverJoin

section VAdd

variable {k : ℕ} {X : Type*} [VAdd (Fin k → ℤ) X]

/-- Dynamical open-cover join $\bigvee_{n \in \Omega} T^n \mathcal{U}$. -/
noncomputable def dynCoverJoin (Ω : Finset (Fin k → ℤ)) (𝒰 : Finset (Set X)) : Finset (Set X) :=
  TopologicalSpace.finsetCoverJoin Ω fun n ↦ TopologicalSpace.coverImage (n +ᵥ ·) 𝒰

/-- Definitional formula for `dynCoverJoin`. -/
theorem dynCoverJoin_def (Ω : Finset (Fin k → ℤ)) (𝒰 : Finset (Set X)) :
    dynCoverJoin Ω 𝒰 =
      TopologicalSpace.finsetCoverJoin Ω fun n ↦ TopologicalSpace.coverImage (n +ᵥ ·) 𝒰 := rfl

@[simp, grind =]
theorem mem_dynCoverJoin_iff {Ω : Finset (Fin k → ℤ)} {𝒰 : Finset (Set X)} {W : Set X} :
    W ∈ dynCoverJoin Ω 𝒰 ↔
      ∃ f : Ω → Set X, (∀ n : Ω, f n ∈ 𝒰) ∧ (⋂ n : Ω, (n.1 +ᵥ ·) '' f n) = W := by
  rw [dynCoverJoin_def, TopologicalSpace.mem_finsetCoverJoin_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    choose f hfU hfg using fun n : Ω ↦ TopologicalSpace.mem_coverImage_iff.mp (hg n)
    have hfn : (fun n : Ω ↦ (n.1 +ᵥ ·) '' f n) = g := funext fun n ↦ hfg n
    exact ⟨f, hfU, by rw [hfn]⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fun n ↦ (n.1 +ᵥ ·) '' f n,
      fun n ↦ TopologicalSpace.mem_coverImage_iff.mpr ⟨f n, hf n, rfl⟩, rfl⟩

/-- `dynCoverJoin` over the empty index set equals `{Set.univ}`. -/
@[simp]
theorem dynCoverJoin_empty (𝒰 : Finset (Set X)) :
    dynCoverJoin (k := k) (∅ : Finset (Fin k → ℤ)) 𝒰 = {Set.univ} := by
  rw [dynCoverJoin_def, TopologicalSpace.finsetCoverJoin_empty]

/-- `dynCoverJoin` preserves refinement in the cover argument. -/
theorem dynCoverJoin_refines_of_refines (Ω : Finset (Fin k → ℤ)) {𝒱 𝒰 : Finset (Set X)}
    (href : TopologicalSpace.Refines 𝒱 𝒰) :
    TopologicalSpace.Refines (dynCoverJoin Ω 𝒱) (dynCoverJoin Ω 𝒰) := fun _ hW ↦ by
  obtain ⟨f, hf, rfl⟩ := mem_dynCoverJoin_iff.mp hW
  choose g hg hfg using fun n : Ω ↦ href (f n) (hf n)
  exact ⟨⋂ n : Ω, (n.1 +ᵥ ·) '' g n, mem_dynCoverJoin_iff.mpr ⟨g, hg, rfl⟩,
    iInter_mono fun n ↦ image_mono (hfg n)⟩

/-- Enlarging the index finset refines `dynCoverJoin`. -/
theorem dynCoverJoin_subset_refines {Ω₁ Ω₂ : Finset (Fin k → ℤ)} (h : Ω₁ ⊆ Ω₂)
    (𝒰 : Finset (Set X)) :
    TopologicalSpace.Refines (dynCoverJoin Ω₂ 𝒰) (dynCoverJoin Ω₁ 𝒰) := by
  rw [dynCoverJoin_def, dynCoverJoin_def]
  exact TopologicalSpace.finsetCoverJoin_subset_refines h _

end VAdd

section AddAction

variable {k : ℕ} {X : Type*} [AddAction (Fin k → ℤ) X]

/-- For a group action, `coverImage (n +ᵥ ·) 𝒰` coincides with `coverPreimage ((-n) +ᵥ ·) 𝒰`. -/
theorem coverImage_vadd_eq_coverPreimage (n : Fin k → ℤ) (𝒰 : Finset (Set X)) :
    TopologicalSpace.coverImage (n +ᵥ ·) 𝒰 = TopologicalSpace.coverPreimage ((-n) +ᵥ ·) 𝒰 := by
  ext V
  simp only [TopologicalSpace.mem_coverImage_iff, TopologicalSpace.mem_coverPreimage_iff]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ ?_
  have himg : (n +ᵥ ·) '' U = ((-n) +ᵥ ·) ⁻¹' U := by
    ext x; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy, fun hx ↦ ⟨(-n) +ᵥ x, hx, by simp⟩⟩
  rw [himg]

/-- `dynCoverJoin {0} 𝒰` equals `𝒰`. -/
@[simp]
theorem dynCoverJoin_singleton_zero (𝒰 : Finset (Set X)) :
    dynCoverJoin ({(0 : Fin k → ℤ)} : Finset (Fin k → ℤ)) 𝒰 = 𝒰 := by
  ext W; rw [mem_dynCoverJoin_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    let n₀ : ({(0 : Fin k → ℤ)} : Finset (Fin k → ℤ)) := ⟨0, Finset.mem_singleton_self 0⟩
    have hset : (⋂ n : ({(0 : Fin k → ℤ)} : Finset (Fin k → ℤ)), (n.1 +ᵥ ·) '' f n) =
        f n₀ := by
      ext x; simp only [Set.mem_iInter, Subtype.forall, Finset.mem_singleton, Set.mem_image]
      exact ⟨fun h ↦ by obtain ⟨y, hy, hyx⟩ := h 0 rfl; rwa [← hyx, zero_vadd],
        fun hx a ha ↦ by subst ha; exact ⟨x, hx, zero_vadd _ x⟩⟩
    rw [hset]; exact hf n₀
  · intro hW
    refine ⟨fun _ ↦ W, fun _ ↦ hW, ?_⟩
    ext x; simp only [Set.mem_iInter, Subtype.forall, Finset.mem_singleton, Set.mem_image]
    exact ⟨fun h ↦ by obtain ⟨y, hy, hyx⟩ := h 0 rfl; rwa [← hyx, zero_vadd],
      fun hx a ha ↦ by subst ha; exact ⟨x, hx, zero_vadd _ x⟩⟩

private lemma image_vadd_iInter {ι : Type*} (m : Fin k → ℤ) (s : ι → Set X) :
    (m +ᵥ ·) '' (⋂ i : ι, s i) = ⋂ i : ι, (m +ᵥ ·) '' s i := by
  ext x; simp only [Set.mem_image, Set.mem_iInter]
  exact ⟨fun ⟨y, hy, hyx⟩ i ↦ ⟨y, hy i, hyx⟩,
    fun h ↦ ⟨(-m) +ᵥ x, fun i ↦ by
      obtain ⟨z, hz, hzx⟩ := h i; rwa [← hzx, neg_vadd_vadd], by simp⟩⟩

/-- Translating the index set by `m` corresponds to translating `dynCoverJoin Ω 𝒰` by `m +ᵥ ·`. -/
theorem dynCoverJoin_translate (Ω : Finset (Fin k → ℤ)) (m : Fin k → ℤ)
    (𝒰 : Finset (Set X)) :
    dynCoverJoin (Ω.image (· + m)) 𝒰 =
      TopologicalSpace.coverImage (m +ᵥ ·) (dynCoverJoin Ω 𝒰) := by
  classical
  ext W
  rw [mem_dynCoverJoin_iff, TopologicalSpace.mem_coverImage_iff]
  have himg : ∀ (g : Ω → Set X),
      (m +ᵥ ·) '' (⋂ n : Ω, (n.1 +ᵥ ·) '' g n) = ⋂ n : Ω, ((n.1 + m) +ᵥ ·) '' g n := fun g ↦ by
    rw [image_vadd_iInter]
    congr 1; ext n x
    simp only [Set.mem_image]
    exact ⟨fun ⟨y, ⟨z, hz, hzy⟩, hyx⟩ ↦ ⟨z, hz, by rw [← hyx, ← hzy, add_comm n.1 m, add_vadd]⟩,
      fun ⟨z, hz, hzx⟩ ↦ ⟨n.1 +ᵥ z, ⟨z, hz, rfl⟩, by rw [← hzx, add_comm n.1 m, add_vadd]⟩⟩
  constructor
  · rintro ⟨f, hf, rfl⟩
    let g : Ω → Set X := fun n ↦ f ⟨n.1 + m, Finset.mem_image_of_mem _ n.2⟩
    refine ⟨⋂ n : Ω, (n.1 +ᵥ ·) '' g n, mem_dynCoverJoin_iff.mpr ⟨g, fun _ ↦ hf _, rfl⟩, ?_⟩
    rw [himg g]
    ext x; simp only [Set.mem_iInter, Subtype.forall, Finset.mem_image]
    exact ⟨fun h p ⟨n, hn, hnm⟩ ↦ hnm ▸ h n hn, fun h n hn ↦ h (n + m) ⟨n, hn, rfl⟩⟩
  · rintro ⟨V, hV, rfl⟩
    obtain ⟨g, hg, rfl⟩ := mem_dynCoverJoin_iff.mp hV
    let f : ↥(Ω.image (· + m)) → Set X := fun p ↦
      g ⟨p.1 - m, by
        obtain ⟨n, hn, hnm⟩ := Finset.mem_image.mp p.2
        rwa [sub_eq_of_eq_add hnm.symm]⟩
    refine ⟨f, fun _ ↦ hg _, ?_⟩
    rw [himg g]
    ext x; simp only [Set.mem_iInter, Subtype.forall, Finset.mem_image]
    exact ⟨fun h n hn ↦ by simpa [f] using h (n + m) ⟨n, hn, rfl⟩,
      fun h p ⟨n, hn, hnm⟩ ↦ by subst hnm; simpa [f] using h n hn⟩

/-- If every member of `𝒰` covers `X` in union, so does `dynCoverJoin Ω 𝒰`. -/
theorem biUnion_dynCoverJoin_eq_univ (Ω : Finset (Fin k → ℤ)) {𝒰 : Finset (Set X)}
    (h𝒰 : (⋃ U ∈ 𝒰, U) = Set.univ) : (⋃ W ∈ dynCoverJoin Ω 𝒰, W) = Set.univ := by
  rw [dynCoverJoin_def]
  refine TopologicalSpace.biUnion_finsetCoverJoin_eq_univ fun n _ ↦ ?_
  rw [coverImage_vadd_eq_coverPreimage]
  exact TopologicalSpace.biUnion_coverPreimage_eq_univ h𝒰

/-- `dynCoverJoin (intBox k i N M) 𝒰` coincides with the restricted `(k - 1)`-dimensional join
of the coordinate-line join `dynCoverJoin (coordLineSeg i M) 𝒰`. -/
theorem dynCoverJoin_intBox_eq (i : Fin k) (N M : ℕ) (𝒰 : Finset (Set X)) :
    dynCoverJoin (intBox k i N M) 𝒰 =
      @dynCoverJoin (k - 1) X (restrictCoordHyperplane i).toVAdd (Dynamics.intCube (k - 1) N)
        (dynCoverJoin (coordLineSeg i M) 𝒰) := by
  ext W
  rw [mem_dynCoverJoin_iff, @mem_dynCoverJoin_iff (k - 1) X (restrictCoordHyperplane i).toVAdd]
  have hin_box : ∀ {v : Fin (k - 1) → ℤ} {s : Fin k → ℤ},
      v ∈ Dynamics.intCube (k - 1) N → s ∈ coordLineSeg i M →
      coordHyperplaneIncl i v + s ∈ intBox k i N M := fun {v s} hv hs ↦ by
    obtain ⟨m, hm, hms⟩ := mem_coordLineSeg_iff.mp hs
    rw [intBox_eq_image_prod, ← hms]
    exact Finset.mem_image.mpr
      ⟨(v, m), Finset.mem_product.mpr ⟨hv, Finset.mem_Icc.mpr hm⟩, rfl⟩
  have hin_cube : ∀ {u : Fin k → ℤ}, u ∈ intBox k i N M →
      coordHyperplaneProj i u ∈ Dynamics.intCube (k - 1) N := fun {u} hu ↦ by
    rw [Dynamics.mem_intCube_iff]; intro a; rw [coordHyperplaneProj_def]
    refine (mem_intBox_iff.mp hu).2 _ fun heq ↦ Fin.succAbove_ne
      (i.cast (Nat.sub_add_cancel (Fin.pos i)).symm) a
      (Fin.ext (by simpa using congrArg (Fin.val (n := k)) heq))
  have hin_seg : ∀ {u : Fin k → ℤ}, u ∈ intBox k i N M →
      (u i) • (Pi.single i (1 : ℤ) : Fin k → ℤ) ∈ coordLineSeg i M := fun {u} hu ↦
    mem_coordLineSeg_iff.mpr ⟨u i, (mem_intBox_iff.mp hu).1, rfl⟩
  have hproj_add : ∀ {v : Fin (k - 1) → ℤ} {s : Fin k → ℤ}, s ∈ coordLineSeg i M →
      coordHyperplaneProj i (coordHyperplaneIncl i v + s) = v := fun {v s} hs ↦ by
    obtain ⟨m, _, hms⟩ := mem_coordLineSeg_iff.mp hs
    rw [map_add, coordHyperplaneProj_comp_incl]
    have hs0 : coordHyperplaneProj i s = 0 := by
      ext a; change coordHyperplaneProj i s a = 0
      rw [coordHyperplaneProj_def, ← hms, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      have hne : (((i.cast (Nat.sub_add_cancel (Fin.pos i)).symm).succAbove a).cast
          (Nat.sub_add_cancel (Fin.pos i))) ≠ i := fun heq ↦
        Fin.succAbove_ne (i.cast (Nat.sub_add_cancel (Fin.pos i)).symm) a
          (Fin.ext (by simpa using congrArg (Fin.val (n := k)) heq))
      simp only [hne, ↓reduceIte, mul_zero]
    rw [hs0, add_zero]
  have hi_add : ∀ {v : Fin (k - 1) → ℤ} {s : Fin k → ℤ}, s ∈ coordLineSeg i M →
      ((coordHyperplaneIncl i v + s) i) • (Pi.single i (1 : ℤ) : Fin k → ℤ) = s := by
    intro v s hs
    obtain ⟨m, _, hms⟩ := mem_coordLineSeg_iff.mp hs
    rw [Pi.add_apply, coordHyperplaneIncl_apply_self, zero_add, ← hms]
    simp
  constructor
  · rintro ⟨f, hf, hW⟩
    let g : Dynamics.intCube (k - 1) N → Set X := fun v ↦
      ⋂ s : coordLineSeg i M, (s.1 +ᵥ ·) '' f ⟨coordHyperplaneIncl i v.1 + s.1, hin_box v.2 s.2⟩
    refine ⟨g, fun v ↦ mem_dynCoverJoin_iff.mpr ⟨_, fun s ↦ hf _, rfl⟩, ?_⟩
    rw [← hW]; symm; ext x; simp only [Set.mem_iInter, Set.mem_image, Subtype.forall]
    constructor
    · intro hx v hv
      refine ⟨(-coordHyperplaneIncl i v) +ᵥ x, Set.mem_iInter.mpr fun s ↦ ?_, by
        change coordHyperplaneIncl i v +ᵥ ((-coordHyperplaneIncl i v) +ᵥ x) = x; simp⟩
      obtain ⟨z, hz, hzx⟩ := hx (coordHyperplaneIncl i v + s.1) (hin_box hv s.2)
      exact ⟨z, hz, by rw [← hzx, add_vadd, neg_vadd_vadd]⟩
    · intro hx u hu
      obtain ⟨y, hy, hyx⟩ := hx (coordHyperplaneProj i u) (hin_cube hu)
      obtain ⟨z, hz, hzy⟩ := Set.mem_iInter.mp hy ⟨_, hin_seg hu⟩
      refine ⟨z, ?_, ?_⟩
      · convert hz using 2; exact Subtype.ext (coordHyperplaneIncl_proj_add_single i u).symm
      · change u i • (Pi.single i (1 : ℤ) : Fin k → ℤ) +ᵥ z = y at hzy
        change coordHyperplaneIncl i (coordHyperplaneProj i u) +ᵥ y = x at hyx
        rw [← hyx, ← hzy, ← add_vadd, coordHyperplaneIncl_proj_add_single]
  · rintro ⟨g, hg, hW⟩
    choose h hhU hhg using fun v : Dynamics.intCube (k - 1) N ↦ mem_dynCoverJoin_iff.mp (hg v)
    let f : intBox k i N M → Set X := fun u ↦
      h ⟨coordHyperplaneProj i u.1, hin_cube u.2⟩ ⟨_, hin_seg u.2⟩
    refine ⟨f, fun u ↦ hhU _ _, ?_⟩
    rw [← hW]; symm; ext x; simp only [Set.mem_iInter, Set.mem_image, Subtype.forall]
    constructor
    · intro hx u hu
      obtain ⟨y, hy, hyx⟩ := hx (coordHyperplaneProj i u) (hin_cube hu)
      rw [← hhg ⟨coordHyperplaneProj i u, hin_cube hu⟩] at hy
      obtain ⟨z, hz, hzy⟩ := Set.mem_iInter.mp hy ⟨_, hin_seg hu⟩
      refine ⟨z, hz, ?_⟩
      change u i • (Pi.single i (1 : ℤ) : Fin k → ℤ) +ᵥ z = y at hzy
      change coordHyperplaneIncl i (coordHyperplaneProj i u) +ᵥ y = x at hyx
      rw [← hyx, ← hzy, ← add_vadd, coordHyperplaneIncl_proj_add_single]
    · intro hx v hv
      refine ⟨(-coordHyperplaneIncl i v) +ᵥ x, ?_, by
        change coordHyperplaneIncl i v +ᵥ ((-coordHyperplaneIncl i v) +ᵥ x) = x; simp⟩
      rw [← hhg ⟨v, hv⟩]; refine Set.mem_iInter.mpr fun s ↦ ?_
      obtain ⟨z, hz, hzx⟩ := hx (coordHyperplaneIncl i v + s.1) (hin_box hv s.2)
      refine ⟨z, ?_, by rw [← hzx, add_vadd, neg_vadd_vadd]⟩
      convert hz using 2
      · exact Subtype.ext (hproj_add s.2).symm
      · exact Subtype.ext (hi_add s.2).symm

/-- `dynCoverJoin` over the image of `intCube (k - 1) N` under `coordHyperplaneIncl i` coincides
with the restricted `(k - 1)`-dimensional `dynCoverJoin`. -/
theorem dynCoverJoin_coordHyperplaneIncl_image_eq (i : Fin k) (N : ℕ)
    (𝒰 : Finset (Set X)) :
    dynCoverJoin ((Dynamics.intCube (k - 1) N).image (coordHyperplaneIncl i)) 𝒰 =
      @dynCoverJoin (k - 1) X (restrictCoordHyperplane i).toVAdd
        (Dynamics.intCube (k - 1) N) 𝒰 := by
  ext W
  rw [mem_dynCoverJoin_iff, @mem_dynCoverJoin_iff (k - 1) X (restrictCoordHyperplane i).toVAdd]
  constructor
  · rintro ⟨f, hf, hW⟩
    refine ⟨fun v ↦ f ⟨coordHyperplaneIncl i v.1, Finset.mem_image_of_mem _ v.2⟩,
      fun _ ↦ hf _, ?_⟩
    rw [← hW]
    ext x
    simp only [Set.mem_iInter, Set.mem_image, Subtype.forall, Finset.mem_image]
    constructor
    · rintro h u ⟨v, hv, huv⟩
      subst huv
      exact h v hv
    · intro h v hv
      exact h (coordHyperplaneIncl i v) ⟨v, hv, rfl⟩
  · rintro ⟨g, hg, hW⟩
    let f : ↥((Dynamics.intCube (k - 1) N).image (coordHyperplaneIncl i)) → Set X := fun u ↦
      g ⟨coordHyperplaneProj i u.1, by
        obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp u.2; simpa [← hvu] using hv⟩
    refine ⟨f, fun _ ↦ hg _, ?_⟩
    rw [← hW]
    ext x
    simp only [Set.mem_iInter, Set.mem_image, Subtype.forall, Finset.mem_image]
    constructor
    · intro h v hv
      obtain ⟨y, hy, hyx⟩ := h (coordHyperplaneIncl i v) ⟨v, hv, rfl⟩
      exact ⟨y, by simpa [f] using hy, hyx⟩
    · rintro h u ⟨v, hv, huv⟩
      subst huv
      obtain ⟨y, hy, hyx⟩ := h v hv
      exact ⟨y, by simpa [f] using hy, hyx⟩

end AddAction

section Topological

variable {k : ℕ} {X : Type*} [TopologicalSpace X] [AddAction (Fin k → ℤ) X]
  [ContinuousConstVAdd (Fin k → ℤ) X]

/-- Every member of `dynCoverJoin Ω 𝒰` built from open sets is open. -/
theorem isOpen_mem_dynCoverJoin (Ω : Finset (Fin k → ℤ)) {𝒰 : Finset (Set X)}
    (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) : ∀ W ∈ dynCoverJoin Ω 𝒰, IsOpen W := by
  rw [dynCoverJoin_def]
  refine TopologicalSpace.isOpen_mem_finsetCoverJoin fun n _ ↦ ?_
  rw [coverImage_vadd_eq_coverPreimage]
  exact TopologicalSpace.isOpen_mem_coverPreimage (continuous_const_vadd (-n)) h𝒰

/-- Cover-degree invariance under translation of the index set $\Omega$. -/
theorem coverDeg_dynCoverJoin_translate (Ω : Finset (Fin k → ℤ)) (m : Fin k → ℤ)
    (𝒰 : Finset (Set X)) :
    TopologicalSpace.coverDeg (dynCoverJoin (Ω.image (· + m)) 𝒰) =
      TopologicalSpace.coverDeg (dynCoverJoin Ω 𝒰) := by
  rw [dynCoverJoin_translate]
  exact (actionHomeomorph (X := X) m).coverDeg_coverImage (dynCoverJoin Ω 𝒰)

/-- Subset monotonicity of cover degree for `dynCoverJoin`. -/
theorem coverDeg_dynCoverJoin_subset_le {Ω₁ Ω₂ : Finset (Fin k → ℤ)} (h : Ω₁ ⊆ Ω₂)
    {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ) :
    TopologicalSpace.coverDeg (dynCoverJoin Ω₁ 𝒰) ≤
      TopologicalSpace.coverDeg (dynCoverJoin Ω₂ 𝒰) :=
  TopologicalSpace.coverDeg_mono_refinement
    (isOpen_mem_dynCoverJoin Ω₂ h𝒰o) (biUnion_dynCoverJoin_eq_univ Ω₂ h𝒰c)
    (dynCoverJoin_subset_refines h 𝒰)

end Topological

section Subadditivity

variable {k : ℕ} {X : Type*} [PseudoMetricSpace X] [AddAction (Fin k → ℤ) X]
  [ContinuousConstVAdd (Fin k → ℤ) X]

/-- Binary union subadditivity of `coverDeg` for `dynCoverJoin`. -/
theorem coverDeg_dynCoverJoin_union_le (Ω₁ Ω₂ : Finset (Fin k → ℤ)) {𝒰 : Finset (Set X)}
    (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ) :
    TopologicalSpace.coverDeg (dynCoverJoin (Ω₁ ∪ Ω₂) 𝒰) ≤
      TopologicalSpace.coverDeg (dynCoverJoin Ω₁ 𝒰) +
        TopologicalSpace.coverDeg (dynCoverJoin Ω₂ 𝒰) := by
  classical
  have href : TopologicalSpace.Refines
      (TopologicalSpace.coverJoin (dynCoverJoin Ω₁ 𝒰) (dynCoverJoin Ω₂ 𝒰))
      (dynCoverJoin (Ω₁ ∪ Ω₂) 𝒰) := fun _ hW ↦ by
    obtain ⟨W₁, hW₁, W₂, hW₂, rfl⟩ := TopologicalSpace.mem_coverJoin_iff.mp hW
    obtain ⟨f₁, hf₁, rfl⟩ := mem_dynCoverJoin_iff.mp hW₁
    obtain ⟨f₂, hf₂, rfl⟩ := mem_dynCoverJoin_iff.mp hW₂
    let f : ↥(Ω₁ ∪ Ω₂) → Set X := fun n ↦
      if h : n.1 ∈ Ω₁ then f₁ ⟨n.1, h⟩
      else f₂ ⟨n.1, (Finset.mem_union.mp n.2).resolve_left h⟩
    refine ⟨⋂ n : ↥(Ω₁ ∪ Ω₂), (n.1 +ᵥ ·) '' f n,
      mem_dynCoverJoin_iff.mpr ⟨f, fun n ↦ by dsimp [f]; split_ifs; exacts [hf₁ _, hf₂ _], rfl⟩,
      fun x ⟨hx₁, hx₂⟩ ↦ Set.mem_iInter.mpr fun n ↦ ?_⟩
    dsimp [f]; split_ifs with hn
    · exact Set.mem_iInter.mp hx₁ ⟨n.1, hn⟩
    · exact Set.mem_iInter.mp hx₂ ⟨n.1, (Finset.mem_union.mp n.2).resolve_left hn⟩
  exact (TopologicalSpace.coverDeg_mono_refinement
    (TopologicalSpace.isOpen_mem_coverJoin (isOpen_mem_dynCoverJoin Ω₁ h𝒰o)
      (isOpen_mem_dynCoverJoin Ω₂ h𝒰o))
    (TopologicalSpace.biUnion_coverJoin_eq_univ (biUnion_dynCoverJoin_eq_univ Ω₁ h𝒰c)
      (biUnion_dynCoverJoin_eq_univ Ω₂ h𝒰c)) href).trans
    (TopologicalSpace.coverDeg_coverJoin_le
      (isOpen_mem_dynCoverJoin Ω₁ h𝒰o) (biUnion_dynCoverJoin_eq_univ Ω₁ h𝒰c)
      (isOpen_mem_dynCoverJoin Ω₂ h𝒰o) (biUnion_dynCoverJoin_eq_univ Ω₂ h𝒰c))

/-- Finite `biUnion` subadditivity of `coverDeg` for `dynCoverJoin`. -/
theorem coverDeg_dynCoverJoin_biUnion_le {ι : Type*} (s : Finset ι)
    (Ω : ι → Finset (Fin k → ℤ)) {𝒰 : Finset (Set X)}
    (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ) :
    TopologicalSpace.coverDeg (dynCoverJoin (s.biUnion Ω) 𝒰) ≤
      ∑ i ∈ s, TopologicalSpace.coverDeg (dynCoverJoin (Ω i) 𝒰) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (coverDeg_dynCoverJoin_union_le (Ω a) (t.biUnion Ω) h𝒰o h𝒰c).trans
      (Nat.add_le_add_left ih _)

end Subadditivity

section WidthComparison

variable {k : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X]
  [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]

/-- Lebesgue-number lower bound on `dynWidim` for symmetric finite sets $\Omega = -\Omega$:
if `lam > 0` is a Lebesgue number of `𝒰` with respect to the ambient metric on `X`, then
`coverDeg (dynCoverJoin Ω 𝒰) ≤ dynWidim Ω hΩ lam`. -/
theorem coverDeg_dynCoverJoin_le_widim_of_lebesgue {Ω : Finset (Fin k → ℤ)} (hΩ : Ω.Nonempty)
    (hSymm : ∀ n ∈ Ω, -n ∈ Ω) {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ) {lam : ℝ} (hlam : 0 < lam)
    (hleb : ∀ x : X, ∃ U ∈ 𝒰, Metric.ball x lam ⊆ U) :
    TopologicalSpace.coverDeg (dynCoverJoin Ω 𝒰) ≤ dynWidim (X := X) Ω hΩ lam := by
  rw [dynWidim_def]
  refine @PaperLib.Metric.coverDeg_le_widthDim_of_lebesgue X
      (dynMetricSpace (X := X) hΩ).toPseudoMetricSpace ‹_› (dynCoverJoin Ω 𝒰)
    (isOpen_mem_dynCoverJoin Ω h𝒰o) (biUnion_dynCoverJoin_eq_univ Ω h𝒰c) lam hlam fun x ↦ ?_
  choose f hfU hfball using fun n : Ω ↦ hleb ((-n.1) +ᵥ x)
  refine ⟨⋂ n : Ω, (n.1 +ᵥ ·) '' f n, mem_dynCoverJoin_iff.mpr ⟨f, hfU, rfl⟩, fun y hy ↦ ?_⟩
  have hy_lt : dynDist Ω x y < lam := by
    have hy' : @dist X (@PseudoMetricSpace.toDist X
        (dynMetricSpace (X := X) hΩ).toPseudoMetricSpace) y x < lam := hy
    rw [show @dist X (@PseudoMetricSpace.toDist X
        (dynMetricSpace (X := X) hΩ).toPseudoMetricSpace) y x = dynDist Ω y x from
      dynMetricSpace_dist hΩ y x, dynDist_comm] at hy'
    exact hy'
  refine Set.mem_iInter.mpr fun n ↦ ⟨(-n.1) +ᵥ y, hfball n ?_, by simp⟩
  have hdist : dist ((-n.1) +ᵥ y) ((-n.1) +ᵥ x) < lam := by
    rw [dist_comm]
    exact (dynDist_lt_iff hΩ).mp hy_lt (-n.1) (hSymm n.1 n.2)
  exact Metric.mem_ball.mpr hdist

/-- Mesh-size upper bound on `dynWidim` for symmetric finite sets $\Omega = -\Omega$:
if `coverMesh 𝒰 < ε` with respect to the ambient metric on `X`, then
`dynWidim Ω hΩ ε ≤ coverDeg (dynCoverJoin Ω 𝒰)`. -/
theorem dynWidim_le_coverDeg_dynCoverJoin_of_coverMesh_lt {Ω : Finset (Fin k → ℤ)}
    (hΩ : Ω.Nonempty) (hSymm : ∀ n ∈ Ω, -n ∈ Ω) {𝒰 : Finset (Set X)}
    (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ) {ε : ℝ} (hε : 0 < ε)
    (hmesh : PaperLib.Metric.coverMesh 𝒰 < ε) :
    dynWidim (X := X) Ω hΩ ε ≤ TopologicalSpace.coverDeg (dynCoverJoin Ω 𝒰) := by
  rw [dynWidim_def]
  let m : ℝ := PaperLib.Metric.coverMesh 𝒰
  have hm_nonneg : 0 ≤ m := PaperLib.Metric.coverMesh_nonneg 𝒰
  refine @PaperLib.Metric.widthDim_le_coverDeg_of_coverMesh_lt X
      (dynMetricSpace (X := X) hΩ).toPseudoMetricSpace ‹_› (dynCoverJoin Ω 𝒰)
    (isOpen_mem_dynCoverJoin Ω h𝒰o) (biUnion_dynCoverJoin_eq_univ Ω h𝒰c) ε hε ?_
  rw [@PaperLib.Metric.coverMesh_lt_iff X (dynMetricSpace (X := X) hΩ).toPseudoMetricSpace _ ε hε]
  intro W hW
  obtain ⟨f, hf, rfl⟩ := mem_dynCoverJoin_iff.mp hW
  refine (@Metric.diam_le_of_forall_dist_le X _
      (dynMetricSpace (X := X) hΩ).toPseudoMetricSpace m hm_nonneg fun x hx y hy ↦ ?_).trans_lt
      hmesh
  rw [show @dist X (@PseudoMetricSpace.toDist X
      (dynMetricSpace (X := X) hΩ).toPseudoMetricSpace) x y = dynDist Ω x y from
    dynMetricSpace_dist hΩ x y, dynDist_le_iff hΩ]
  intro n hn
  obtain ⟨x', hx', hxn⟩ := Set.mem_iInter.mp hx ⟨-n, hSymm n hn⟩
  obtain ⟨y', hy', hyn⟩ := Set.mem_iInter.mp hy ⟨-n, hSymm n hn⟩
  have hx_mem : n +ᵥ x ∈ f ⟨-n, hSymm n hn⟩ := by
    have : n +ᵥ x = x' := by rw [← hxn, ← add_vadd]; simp
    rwa [this]
  have hy_mem : n +ᵥ y ∈ f ⟨-n, hSymm n hn⟩ := by
    have : n +ᵥ y = y' := by rw [← hyn, ← add_vadd]; simp
    rwa [this]
  have hbdd : Bornology.IsBounded (f ⟨-n, hSymm n hn⟩) :=
    isCompact_univ.isBounded.subset (subset_univ _)
  exact (Metric.dist_le_diam_of_mem hbdd hx_mem hy_mem).trans
    (PaperLib.Metric.diam_le_coverMesh (hf ⟨-n, hSymm n hn⟩))

end WidthComparison

end DynCoverJoin

section MeanDimDefs

/-- Mean topological dimension of a finite open cover `𝒰` for a `ℤ^k`-action on `X`:
$\mathrm{mdim}(X, T; \mathcal{U}) = \liminf_{N \to \infty}
\frac{\mathcal{D}(\bigvee_{n \in [-N, N]^k} T^n \mathcal{U})}{(2N + 1)^k}$. -/
noncomputable def meanDimCover (k : ℕ) (X : Type*) [TopologicalSpace X]
    [AddAction (Fin k → ℤ) X] (𝒰 : Finset (Set X)) : ℝ≥0∞ :=
  Filter.liminf
    (fun N : ℕ ↦
      (TopologicalSpace.coverDeg (dynCoverJoin (Dynamics.intCube k N) 𝒰) : ℝ≥0∞) /
        ((2 * N + 1 : ℕ) ^ k : ℝ≥0∞))
    Filter.atTop

/-- Definitional formula for `meanDimCover`. -/
theorem meanDimCover_def (k : ℕ) (X : Type*) [TopologicalSpace X]
    [AddAction (Fin k → ℤ) X] (𝒰 : Finset (Set X)) :
    meanDimCover k X 𝒰 =
      Filter.liminf
        (fun N : ℕ ↦
          (TopologicalSpace.coverDeg (dynCoverJoin (Dynamics.intCube k N) 𝒰) : ℝ≥0∞) /
            ((2 * N + 1 : ℕ) ^ k : ℝ≥0∞))
        Filter.atTop := rfl

/-- On an empty space, `meanDimCover` is `0`. -/
@[simp]
theorem meanDimCover_of_isEmpty (k : ℕ) (X : Type*) [TopologicalSpace X] [IsEmpty X]
    [AddAction (Fin k → ℤ) X] (𝒰 : Finset (Set X)) :
    meanDimCover k X 𝒰 = 0 := by
  simp [meanDimCover_def, TopologicalSpace.coverDeg_of_isEmpty]

/-- For `k = 0`, `meanDimCover 0 X 𝒰` equals `coverDeg 𝒰`. -/
@[simp]
theorem meanDimCover_zero (X : Type*) [TopologicalSpace X] [AddAction (Fin 0 → ℤ) X]
    (𝒰 : Finset (Set X)) :
    meanDimCover 0 X 𝒰 = (TopologicalSpace.coverDeg 𝒰 : ℝ≥0∞) := by
  have hint : ∀ N : ℕ, Dynamics.intCube 0 N = {(0 : Fin 0 → ℤ)} := fun N ↦ by
    ext u
    exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim u 0),
      fun hu ↦ by rw [Finset.mem_singleton.mp hu]; exact zero_mem_intCube 0 N⟩
  rw [meanDimCover_def]
  simp_rw [hint, dynCoverJoin_singleton_zero, pow_zero, div_one, Filter.liminf_const]

/-- Mean topological dimension $\mathrm{mdim}(X, \mathbb{Z}^k, T) \in [0, +\infty]$ of a
$\mathbb{Z}^k$-action on `X`. -/
noncomputable def meanDim (k : ℕ) (X : Type*) [TopologicalSpace X]
    [AddAction (Fin k → ℤ) X] : ℝ≥0∞ :=
  ⨆ (𝒰 : Finset (Set X)) (_ : (∀ U ∈ 𝒰, IsOpen U) ∧ (⋃ U ∈ 𝒰, U) = Set.univ),
    meanDimCover k X 𝒰

/-- Definitional formula for `meanDim`. -/
theorem meanDim_def (k : ℕ) (X : Type*) [TopologicalSpace X] [AddAction (Fin k → ℤ) X] :
    meanDim k X =
      ⨆ (𝒰 : Finset (Set X)) (_ : (∀ U ∈ 𝒰, IsOpen U) ∧ (⋃ U ∈ 𝒰, U) = Set.univ),
        meanDimCover k X 𝒰 := rfl

/-- On an empty space, `meanDim` is `0`. -/
@[simp]
theorem meanDim_of_isEmpty (k : ℕ) (X : Type*) [TopologicalSpace X] [IsEmpty X]
    [AddAction (Fin k → ℤ) X] :
    meanDim k X = 0 := by
  simp [meanDim_def]

/-- For `k = 0`, `meanDim 0 X` equals the supremum of `coverDeg 𝒰` over all finite open
covers `𝒰` of `X`. -/
theorem meanDim_zero_eq (X : Type*) [TopologicalSpace X] [AddAction (Fin 0 → ℤ) X] :
    meanDim 0 X =
      ⨆ (𝒰 : Finset (Set X)) (_ : (∀ U ∈ 𝒰, IsOpen U) ∧ (⋃ U ∈ 𝒰, U) = Set.univ),
        (TopologicalSpace.coverDeg 𝒰 : ℝ≥0∞) := by
  simp [meanDim_def]

/-- The finite lattice-tube intersection $B_r(V) \cap [-N, N]^k \subseteq \mathbb{Z}^k$. -/
noncomputable def tubeCube (k : ℕ) (r : ℝ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (N : ℕ) : Finset (Fin k → ℤ) :=
  let := Classical.propDecidable
  (Dynamics.intCube k N).filter fun u ↦ u ∈ Dynamics.latticeTube k r V

/-- Definitional formula for `tubeCube`. -/
theorem tubeCube_def (k : ℕ) (r : ℝ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (N : ℕ) :
    tubeCube k r V N =
      let := Classical.propDecidable
      (Dynamics.intCube k N).filter fun u ↦ u ∈ Dynamics.latticeTube k r V := rfl

@[simp, grind =]
theorem mem_tubeCube_iff {k : ℕ} {r : ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin k))} {N : ℕ}
    {u : Fin k → ℤ} :
    u ∈ tubeCube k r V N ↔ u ∈ Dynamics.intCube k N ∧ u ∈ Dynamics.latticeTube k r V := by
  classical
  simp [tubeCube_def]

/-- `tubeCube k r V N` is contained in `Dynamics.intCube k N`. -/
theorem tubeCube_subset_intCube (k : ℕ) (r : ℝ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (N : ℕ) :
    tubeCube k r V N ⊆ Dynamics.intCube k N := fun _ hu ↦ (mem_tubeCube_iff.mp hu).1

/-- Symmetry of `tubeCube k r V N` under negation. -/
theorem neg_mem_tubeCube {k : ℕ} {r : ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin k))}
    {N : ℕ} {u : Fin k → ℤ} (hu : u ∈ tubeCube k r V N) :
    -u ∈ tubeCube k r V N := by
  rw [mem_tubeCube_iff] at hu ⊢
  refine ⟨neg_mem_intCube hu.1, ?_⟩
  obtain ⟨w, hwV, hdist⟩ := (Dynamics.mem_latticeTube_iff).mp hu.2
  refine (Dynamics.mem_latticeTube_iff).mpr ⟨-w, V.neg_mem hwV, ?_⟩
  simpa [Dynamics.intVecToEuclidean_neg, dist_neg_neg] using hdist

/-- Monotonicity of `tubeCube` with respect to the tube radius `r`. -/
theorem tubeCube_mono_radius {k : ℕ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (N : ℕ) :
    tubeCube k r₁ V N ⊆ tubeCube k r₂ V N := fun _ hu ↦ by
  rw [mem_tubeCube_iff] at hu ⊢
  exact ⟨hu.1, Dynamics.latticeTube_mono_radius hr V hu.2⟩

/-- Monotonicity of `tubeCube` with respect to the cube size `N`. -/
theorem tubeCube_mono_nat (k : ℕ) (r : ℝ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    tubeCube k r V N₁ ⊆ tubeCube k r V N₂ := fun _ hu ↦ by
  rw [mem_tubeCube_iff] at hu ⊢
  refine ⟨?_, hu.2⟩
  rw [Dynamics.mem_intCube_iff] at hu ⊢
  exact fun i ↦ ⟨(neg_le_neg (Int.ofNat_le.mpr hN)).trans (hu.1 i).1,
    (hu.1 i).2.trans (Int.ofNat_le.mpr hN)⟩

/-- Zero belongs to `tubeCube k r V N` whenever `0 < r`. -/
theorem zero_mem_tubeCube {k : ℕ} {r : ℝ} (hr : 0 < r)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (N : ℕ) :
    (0 : Fin k → ℤ) ∈ tubeCube k r V N := by
  rw [mem_tubeCube_iff]
  exact ⟨zero_mem_intCube k N, 0, V.zero_mem, by simpa using hr⟩

/-- `tubeCube k r V N` is nonempty whenever `0 < r`. -/
theorem tubeCube_nonempty {k : ℕ} {r : ℝ} (hr : 0 < r)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin k))} {N : ℕ} :
    (tubeCube k r V N).Nonempty :=
  ⟨0, zero_mem_tubeCube hr V N⟩

/-- Radius-dependent directional mean dimension $\mathrm{mdim}(X, T, V; r)$ defined via
`dynWidim` on $B_r(V) \cap [-N, N]^k$ normalized by $\mathrm{vol}_h(V \cap [-N, N]^k)$. -/
noncomputable def directionalMeanDimWith (k : ℕ) (X : Type*) [MetricSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (r : ℝ) (hr : 0 < r) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε),
    Filter.liminf
      (fun N : ℕ ↦
        (dynWidim (X := X) (tubeCube k r V N) (tubeCube_nonempty hr) ε : ℝ≥0∞) /
          ENNReal.ofReal (EuclideanSpace.subspaceCubeVol V (N : ℝ)))
      Filter.atTop

/-- Definitional formula for `directionalMeanDimWith`. -/
theorem directionalMeanDimWith_def (k : ℕ) (X : Type*) [MetricSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (r : ℝ) (hr : 0 < r) :
    directionalMeanDimWith k X V r hr =
      ⨆ (ε : ℝ) (_ : 0 < ε),
        Filter.liminf
          (fun N : ℕ ↦
            (dynWidim (X := X) (tubeCube k r V N) (tubeCube_nonempty hr) ε : ℝ≥0∞) /
              ENNReal.ofReal (EuclideanSpace.subspaceCubeVol V (N : ℝ)))
          Filter.atTop := rfl

@[simp]
theorem directionalMeanDimWith_of_isEmpty (k : ℕ) (X : Type*) [MetricSpace X]
    [IsEmpty X] [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (r : ℝ) (hr : 0 < r) :
    directionalMeanDimWith k X V r hr = 0 := by
  simp [directionalMeanDimWith_def]

/-- The $\varepsilon \to 0^+$ limit expression of `directionalMeanDimWith k X V r hr` converges in
`𝓝[>] (0 : ℝ)` to `directionalMeanDimWith k X V r hr`. -/
theorem tendsto_directionalMeanDimWith_nhdsGT (k : ℕ) (X : Type*) [MetricSpace X]
    [CompactSpace X] [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (r : ℝ) (hr : 0 < r) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        Filter.liminf
          (fun N : ℕ ↦
            (dynWidim (X := X) (tubeCube k r V N) (tubeCube_nonempty hr) ε : ℝ≥0∞) /
              ENNReal.ofReal (EuclideanSpace.subspaceCubeVol V (N : ℝ)))
          Filter.atTop)
      (𝓝[>] (0 : ℝ))
      (𝓝 (directionalMeanDimWith k X V r hr)) := by
  let g : ℝ → ℝ≥0∞ := fun ε ↦
    Filter.liminf
      (fun N : ℕ ↦
        (dynWidim (X := X) (tubeCube k r V N) (tubeCube_nonempty hr) ε : ℝ≥0∞) /
          ENNReal.ofReal (EuclideanSpace.subspaceCubeVol V (N : ℝ)))
      Filter.atTop
  have hanti : ∀ {ε₁ ε₂ : ℝ}, 0 < ε₁ → ε₁ ≤ ε₂ → g ε₂ ≤ g ε₁ := fun hε₁ hle ↦
    Filter.liminf_le_liminf (Filter.Eventually.of_forall fun N ↦
      ENNReal.div_le_div_right (Nat.cast_le.mpr
        (dynWidim_antitone (tubeCube k r V N) (tubeCube_nonempty hr) hε₁ hle)) _)
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [directionalMeanDimWith_def] at ha
    obtain ⟨ε₀, hgt⟩ := lt_iSup_iff.mp (by simpa using ha)
    obtain ⟨hpos, hlt⟩ := lt_iSup_iff.mp hgt
    exact Filter.eventually_of_mem (Ioo_mem_nhdsGT hpos) fun ε ⟨hε_pos, hε_lt⟩ ↦
      hlt.trans_le (hanti hε_pos hε_lt.le)
  · exact Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      (le_iSup₂ (f := fun δ _ ↦ g δ) ε hε).trans_lt hb

/-- Canonical directional mean dimension $\mathrm{mdim}(X, T, V) \in [0, +\infty]$ of a
$\mathbb{Z}^k$-action along a linear subspace $V \subseteq \mathbb{R}^k$, evaluated at the
canonical radius $r_0 = \sqrt{k}/2 + 1 > \sqrt{k}/2$. -/
noncomputable def directionalMeanDim (k : ℕ) (X : Type*) [MetricSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) : ℝ≥0∞ :=
  directionalMeanDimWith k X V (Real.sqrt k / 2 + 1) (by positivity)

/-- Definitional formula for `directionalMeanDim`. -/
theorem directionalMeanDim_def (k : ℕ) (X : Type*) [MetricSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
    directionalMeanDim k X V =
      directionalMeanDimWith k X V (Real.sqrt k / 2 + 1) (by positivity) := rfl

@[simp]
theorem directionalMeanDim_of_isEmpty (k : ℕ) (X : Type*) [MetricSpace X]
    [IsEmpty X] [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
    directionalMeanDim k X V = 0 := by
  simp [directionalMeanDim_def]

/-- Open-cover formulation of directional mean dimension with radius `r`:
$\sup_{\mathcal{U}} \liminf_{N \to \infty}
\frac{\mathcal{D}(\bigvee_{n \in B_r(V) \cap [-N, N]^k} T^n \mathcal{U})}
{\mathrm{vol}_h(V \cap [-N, N]^k)}$. -/
noncomputable def directionalMeanDimCover (k : ℕ) (X : Type*) [TopologicalSpace X]
    [AddAction (Fin k → ℤ) X] (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (r : ℝ) : ℝ≥0∞ :=
  ⨆ (𝒰 : Finset (Set X)) (_ : (∀ U ∈ 𝒰, IsOpen U) ∧ (⋃ U ∈ 𝒰, U) = Set.univ),
    Filter.liminf
      (fun N : ℕ ↦
        (TopologicalSpace.coverDeg (dynCoverJoin (tubeCube k r V N) 𝒰) : ℝ≥0∞) /
          ENNReal.ofReal (EuclideanSpace.subspaceCubeVol V (N : ℝ)))
      Filter.atTop

/-- Definitional formula for `directionalMeanDimCover`. -/
theorem directionalMeanDimCover_def (k : ℕ) (X : Type*) [TopologicalSpace X]
    [AddAction (Fin k → ℤ) X] (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (r : ℝ) :
    directionalMeanDimCover k X V r =
      ⨆ (𝒰 : Finset (Set X)) (_ : (∀ U ∈ 𝒰, IsOpen U) ∧ (⋃ U ∈ 𝒰, U) = Set.univ),
        Filter.liminf
          (fun N : ℕ ↦
            (TopologicalSpace.coverDeg (dynCoverJoin (tubeCube k r V N) 𝒰) : ℝ≥0∞) /
              ENNReal.ofReal (EuclideanSpace.subspaceCubeVol V (N : ℝ)))
          Filter.atTop := rfl

@[simp]
theorem directionalMeanDimCover_of_isEmpty (k : ℕ) (X : Type*) [TopologicalSpace X] [IsEmpty X]
    [AddAction (Fin k → ℤ) X] (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (r : ℝ) :
    directionalMeanDimCover k X V r = 0 := by
  simp [directionalMeanDimCover_def, TopologicalSpace.coverDeg_of_isEmpty]

end MeanDimDefs

end Papers.arxiv_2108_06308
