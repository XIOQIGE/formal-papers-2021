module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Ju Lee, Hyung-Joon Tag, "Diameter two
   properties in some vector-valued function spaces", arXiv:2103.04012,
   https://arxiv.org/abs/2103.04012. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04012.VectorFunctionSpace
public import PaperLib.Analysis.BanachAlgebra.SymmetricDiameterTwo
public import PaperLib.Analysis.Normed.DiameterTwo.Diametral
public import Mathlib.Analysis.Convex.Uniform

import TauCeti.Analysis.Convex.Uniform.Modulus
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Daugavet Points, Delta Points, and the Daugavet Property on Function Spaces

We characterize Daugavet points and $\Delta$-points on $(X, \tau)$-valued function spaces
$A(K, (X, \tau))$ over a uniform algebra $A \subseteq C(K, \mathbb{C})$ on a compact Hausdorff
space $K$, and deduce characterizations of the Daugavet property, $\mathrm{DD2P}$, and
$\mathrm{DLD2P}$ for vector-valued spaces with uniformly convex range and scalar uniform algebras.

## Main declarations

* `Papers.arxiv_2103_04012.not_isOpen_singleton_iff_clusterPt`,
  `Papers.arxiv_2103_04012.not_isOpen_singleton_subtype_iff_accPt`: limit-point
  characterizations of non-isolated points.
* `Papers.arxiv_2103_04012.isDeltaPoint_iff_opNorm_id_sub_proj_ge_two`: rank-one projection
  characterization of $\Delta$-points.
* `Papers.arxiv_2103_04012.isDaugavetPoint_of_norm_attained_limit`: any norm-one function in
  $A(K, (X, \tau))$ attaining its norm at a limit point of $\partial_S A$ is a Daugavet point
  when $A \otimes X \subseteq A(K, (X, \tau))$.
* `Papers.arxiv_2103_04012.hasDaugavetProperty_of_no_isolated_shilov`: when $A \otimes X
  \subseteq A(K, X)$ and $\partial_S A$ has no isolated points, $A(K, X)$ has the Daugavet
  property.
* `Papers.arxiv_2103_04012.exists_limit_shilov_norm_eq_of_isDeltaPoint`,
  `Papers.arxiv_2103_04012.isDaugavetPoint_isDeltaPoint_tfae`: equivalence of Daugavet points,
  $\Delta$-points, and norm attainment at a limit point of $\partial_S A$ for uniformly convex
  $X$.
* `Papers.arxiv_2103_04012.uniformAlgebra_isDaugavetPoint_tfae`: scalar uniform algebra
  characterization of Daugavet points and $\Delta$-points.
* `Papers.arxiv_2103_04012.no_isolated_shilov_of_hasDLD2P`,
  `Papers.arxiv_2103_04012.hasDaugavetProperty_tfae_of_uniformConvex`,
  `Papers.arxiv_2103_04012.uniformAlgebra_hasDaugavetProperty_tfae`: equivalence of the
  Daugavet property, $\mathrm{DD2P}$, $\mathrm{DLD2P}$, and absence of isolated points in
  $\partial_S A$.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04012

open Filter Metric Set Topology PaperLib

/-! ### Limit-Point and Scalar-Restriction Helpers -/

section Helpers

/-- A point `y` in a topological space is non-isolated (`¬ IsOpen {y}`) if and only if it is a
cluster point of the complement `{y}ᶜ`. -/
theorem not_isOpen_singleton_iff_clusterPt {Y : Type*} [TopologicalSpace Y] (y : Y) :
    ¬ IsOpen ({y} : Set Y) ↔ ClusterPt y (𝓟 ({y}ᶜ : Set Y)) := by
  constructor
  · intro hnot
    refine clusterPt_principal_iff.mpr fun U hU ↦ ?_
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : U ⊆ ({y} : Set Y) := by
      intro z hz
      by_contra hzy
      have hzmem : z ∈ U ∩ ({y} : Set Y)ᶜ := ⟨hz, hzy⟩
      rw [hempty] at hzmem
      exact hzmem
    have hyU : y ∈ U := mem_of_mem_nhds hU
    have hUeq : U = {y} := Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hyU)
    have hsing : ({y} : Set Y) ∈ 𝓝 y := hUeq ▸ hU
    exact hnot (isOpen_iff_mem_nhds.mpr fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hsing)
  · intro hclust hopen
    obtain ⟨z, hz1, hz2⟩ := clusterPt_principal_iff.mp hclust ({y} : Set Y) (hopen.mem_nhds rfl)
    exact hz2 (Set.mem_singleton_iff.mp hz1)

/-- A point `y` of a subspace `Γ : Set K` is non-isolated in `Γ` if and only if `y.1` is an
accumulation point of `𝓟 Γ` in `K`. -/
theorem not_isOpen_singleton_subtype_iff_accPt {K : Type*} [TopologicalSpace K] {Γ : Set K}
    (y : Γ) : ¬ IsOpen ({y} : Set Γ) ↔ AccPt y.1 (𝓟 Γ) := by
  rw [AccPt, nhdsWithin, inf_assoc, inf_principal]
  change _ ↔ ClusterPt y.1 (𝓟 ({y.1}ᶜ ∩ Γ))
  rw [clusterPt_principal_iff, not_isOpen_singleton_iff_clusterPt, clusterPt_principal_iff]
  constructor
  · intro h V hV
    have hV_sub : Subtype.val ⁻¹' V ∈ 𝓝 y :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hV
    obtain ⟨z, hzV, hzy⟩ := h (Subtype.val ⁻¹' V) hV_sub
    exact ⟨z.1, hzV, fun hzeq ↦ hzy (Subtype.ext hzeq), z.2⟩
  · intro h W hW
    rw [nhds_subtype_eq_comap_nhdsWithin, Filter.mem_comap] at hW
    obtain ⟨T, hT, hTW⟩ := hW
    rw [mem_nhdsWithin] at hT
    obtain ⟨U, hUopen, hyU, hUT⟩ := hT
    obtain ⟨z, hzU, hzy, hzΓ⟩ := h U (hUopen.mem_nhds hyU)
    have hzW : ⟨z, hzΓ⟩ ∈ W := hTW (hUT ⟨hzU, hzΓ⟩)
    exact ⟨⟨z, hzΓ⟩, hzW, fun hzeq ↦ hzy (congrArg Subtype.val hzeq)⟩

private theorem infinite_of_mem_open_of_not_isOpen_singleton {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {V : Set Y} (hV : IsOpen V) {y : Y} (hyV : y ∈ V)
    (hnot : ¬ IsOpen ({y} : Set Y)) : V.Infinite := by
  intro hfin
  have hdiff_fin : (V \ {y}).Finite := hfin.sdiff
  have hdiff_closed : IsClosed (V \ {y}) := hdiff_fin.isClosed
  have heq : V \ (V \ {y}) = {y} := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzV, hnot_diff⟩
      by_contra hzy
      exact hnot_diff ⟨hzV, hzy⟩
    · rintro rfl
      exact ⟨hyV, fun h ↦ h.2 rfl⟩
  exact hnot (heq ▸ hV.sdiff hdiff_closed)

private theorem exists_pairwise_disjoint_open_nonempty {X : Type*} [TopologicalSpace X]
    [T2Space X] :
    ∀ (m : ℕ) (G : Set X), IsOpen G → G.Infinite →
      ∃ W : Fin m → Set X, (∀ k, IsOpen (W k) ∧ (W k).Nonempty ∧ W k ⊆ G) ∧
        Pairwise fun i j ↦ Disjoint (W i) (W j)
  | 0, _, _, _ => ⟨Fin.elim0, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
  | m + 1, G, hG, hGinf => by
    obtain ⟨a, haG⟩ := hGinf.nonempty
    obtain ⟨b, hbG, hba⟩ := (hGinf.sdiff (Set.finite_singleton a)).nonempty
    have hab : a ≠ b := fun h ↦ hba (Set.mem_singleton_iff.mpr h.symm)
    obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
    let U' : Set X := U ∩ G
    let V' : Set X := V ∩ G
    have hU' : IsOpen U' := hU.inter hG
    have hV' : IsOpen V' := hV.inter hG
    have hsnoc_disj : ∀ {W' : Fin m → Set X} {S : Set X},
        (Pairwise fun i j ↦ Disjoint (W' i) (W' j)) →
        (∀ k, Disjoint (W' k) S) →
        Pairwise fun i j ↦
          Disjoint (Fin.snoc (α := fun _ ↦ Set X) W' S i)
            (Fin.snoc (α := fun _ ↦ Set X) W' S j) := by
      intro W' S hW' hS i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j =>
          simpa [Fin.snoc_last, Fin.snoc_castSucc] using (hS j).symm
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          simpa [Fin.snoc_last, Fin.snoc_castSucc] using hS i
        | cast j =>
          simpa [Fin.snoc_castSucc] using hW' fun h ↦ hij (congrArg Fin.castSucc h)
    by_cases hUinf : U'.Infinite
    · obtain ⟨W', hW'_prop, hW'_disj⟩ :=
        exists_pairwise_disjoint_open_nonempty m U' hU' hUinf
      refine ⟨Fin.snoc (α := fun _ ↦ Set X) W' V',
        Fin.lastCases (by simpa [Fin.snoc_last] using
          ⟨hV', ⟨b, hbV, hbG⟩, Set.inter_subset_right⟩)
        (fun k ↦ by
          simpa [Fin.snoc_castSucc] using
            ⟨(hW'_prop k).1, (hW'_prop k).2.1, (hW'_prop k).2.2.trans Set.inter_subset_right⟩),
        hsnoc_disj hW'_disj fun k ↦
          (hUV.mono Set.inter_subset_left Set.inter_subset_left).mono_left (hW'_prop k).2.2⟩
    · have hUfin : U'.Finite := Set.not_infinite.mp hUinf
      have hGU'_open : IsOpen (G \ U') := hG.sdiff hUfin.isClosed
      have hGU'_inf : (G \ U').Infinite := hGinf.sdiff hUfin
      obtain ⟨W', hW'_prop, hW'_disj⟩ :=
        exists_pairwise_disjoint_open_nonempty m (G \ U') hGU'_open hGU'_inf
      refine ⟨Fin.snoc (α := fun _ ↦ Set X) W' U',
        Fin.lastCases (by simpa [Fin.snoc_last] using
          ⟨hU', ⟨a, haU, haG⟩, Set.inter_subset_right⟩)
        (fun k ↦ by
          simpa [Fin.snoc_castSucc] using
            ⟨(hW'_prop k).1, (hW'_prop k).2.1, (hW'_prop k).2.2.trans Set.sdiff_subset⟩),
        hsnoc_disj hW'_disj fun k ↦
          disjoint_sdiff_self_left.mono_left (hW'_prop k).2.2⟩

private lemma submodule_sum_apply {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup X] [NormedSpace ℂ X] {τ : TopologicalSpace X}
    {hτ : IsCompatibleDualPair X τ} {S : Submodule ℂ (CompatibleContinuousMap K τ hτ)}
    {ι : Type*} (s : Finset ι) (u : ι → S) (t : K) :
    (∑ i ∈ s, u i).1 t = ∑ i ∈ s, (u i).1 t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add,
      CompatibleContinuousMap.add_apply, ih]

private def restrictScalarsLIE {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) :
    RestrictScalars ℝ ℂ E ≃ₗᵢ[ℝ] RestrictScalars ℝ ℂ F :=
  { ((RestrictScalars.addEquiv ℝ ℂ E).trans e.toLinearEquiv.toAddEquiv).trans
      (RestrictScalars.addEquiv ℝ ℂ F).symm with
    map_smul' := fun r x ↦ by
      apply (RestrictScalars.addEquiv ℝ ℂ F).injective
      change e ((r : ℂ) • RestrictScalars.addEquiv ℝ ℂ E x) =
        (r : ℂ) • e (RestrictScalars.addEquiv ℝ ℂ E x)
      exact e.map_smul (r : ℂ) _
    norm_map' := fun x ↦ e.norm_map _ }

private lemma norm_restrict_shilov_eq {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Nonempty K] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {τ : TopologicalSpace X} {hτ : IsCompatibleDualPair X τ}
    {S : Submodule ℂ (CompatibleContinuousMap K τ hτ)} {A : Subalgebra ℂ C(K, ℂ)}
    (hS : IsVectorFunctionSpace S A) {f : CompatibleContinuousMap K τ hτ} (hf : f ∈ S) :
    ‖CompatibleContinuousMap.restrict (FunctionAlgebra.isClosed_shilovBoundary A) f‖ = ‖f‖ :=
  norm_restrict_eq_of_isBoundary hS (FunctionAlgebra.isClosed_shilovBoundary A)
    (FunctionAlgebra.isBoundary_shilovBoundary hS.isUniformAlgebra) hf

private lemma exists_shilov_norm_eq {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Nonempty K] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {S : Submodule ℂ (CompatibleContinuousMap K (normTopology X) (isCompatibleDualPair_norm X))}
    {A : Subalgebra ℂ C(K, ℂ)} (hS : IsVectorFunctionSpace S A) (f : S) :
    ∃ t₀ : FunctionAlgebra.shilovBoundary A, ‖f.1 t₀.1‖ = ‖f‖ := by
  let Γ := FunctionAlgebra.shilovBoundary A
  have : CompactSpace Γ :=
    isCompact_iff_compactSpace.mp (FunctionAlgebra.isClosed_shilovBoundary A).isCompact
  obtain ⟨t, htΓ, _⟩ := (FunctionAlgebra.isBoundary_iff A Γ).mp
    (FunctionAlgebra.isBoundary_shilovBoundary hS.isUniformAlgebra) 1 A.one_mem
  have : Nonempty Γ := ⟨⟨t, htΓ⟩⟩
  have hcont : Continuous fun u : Γ ↦ ‖f.1 u.1‖ :=
    continuous_norm.comp (f.1.continuous.comp continuous_subtype_val)
  obtain ⟨t₀, _, ht₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  refine ⟨t₀, le_antisymm (f.1.norm_apply_le_norm t₀.1) ?_⟩
  change ‖f.1‖ ≤ ‖f.1 t₀.1‖
  rw [← norm_restrict_shilov_eq hS f.2]
  refine (CompatibleContinuousMap.norm_le_iff (norm_nonneg _)).mpr fun u ↦ ?_
  rw [CompatibleContinuousMap.restrict_apply]
  exact ht₀_max (Set.mem_univ u)

end Helpers

/-! ### Rank-One Projection Criterion and Daugavet Points at Limit Shilov Points -/

section DaugavetAndDelta

/-- Rank-one projection characterization of $\Delta$-points on the unit sphere of a real or
complex normed space. -/
theorem isDeltaPoint_iff_opNorm_id_sub_proj_ge_two {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) :
    NormedSpace.IsDeltaPoint x ↔
      ∀ xStar : StrongDual 𝕜 E, xStar x = 1 →
        2 ≤ ‖ContinuousLinearMap.id 𝕜 E - xStar.smulRight x‖ := by
  rw [NormedSpace.isDeltaPoint_iff_forall_opNorm_id_sub_proj_ge_two (𝕜 := 𝕜)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

/-- If a norm-one function $f$ in an $(X, \tau)$-valued function space $S$ over a uniform algebra
$A \subseteq C(K, \mathbb{C})$ containing $A \otimes X$ attains its norm at a limit point $t_0$
of the Shilov boundary $\partial_S A$, then $f$ is a Daugavet point of $S$. -/
theorem isDaugavetPoint_of_norm_attained_limit {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [NormedAddCommGroup X] [NormedSpace ℂ X] {τ : TopologicalSpace X}
    {hτ : IsCompatibleDualPair X τ} {S : Submodule ℂ (CompatibleContinuousMap K τ hτ)}
    {A : Subalgebra ℂ C(K, ℂ)} (hS : IsVectorFunctionSpace S A)
    (hTen : ContainsTensorProduct S A) {f : S} (hf1 : ‖f‖ = 1)
    {t₀ : K} (ht₀ : t₀ ∈ FunctionAlgebra.shilovBoundary A)
    (hlim : ¬ IsOpen ({⟨t₀, ht₀⟩} : Set (FunctionAlgebra.shilovBoundary A)))
    (hatt : ‖f.1 t₀‖ = ‖f‖) :
    NormedSpace.IsDaugavetPoint ((RestrictScalars.addEquiv ℝ ℂ S).symm f) := by
  have : Nonempty K := ⟨t₀⟩
  let Γ := FunctionAlgebra.shilovBoundary A
  have : CompactSpace Γ :=
    isCompact_iff_compactSpace.mp (FunctionAlgebra.isClosed_shilovBoundary A).isCompact
  rw [NormedSpace.isDaugavetPoint_iff]
  refine ⟨mem_sphere_zero_iff_norm.mpr hf1, fun ε hε g hg ↦ ?_⟩
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  have hg_norm : ‖RestrictScalars.addEquiv ℝ ℂ S g‖ ≤ 1 := mem_closedBall_zero_iff.mp hg
  let gS : S := RestrictScalars.addEquiv ℝ ℂ S g
  have hft₀_norm : ‖f.1 t₀‖ = 1 := hatt.trans hf1
  obtain ⟨xStar, hxStar_norm, hxStar_re⟩ :=
    hτ.exists_tauDual_re_gt (le_max_left (0 : ℝ) (1 - ε' / 4))
      (max_lt (by rw [hft₀_norm]; exact zero_lt_one) (by rw [hft₀_norm]; linarith))
  have hxStar_gt : 1 - ε' / 4 < (xStar (f.1 t₀)).re := (le_max_right _ _).trans_lt hxStar_re
  let U : Set K := { t : K | 1 - ε' / 4 < (xStar (f.1 t)).re }
  have hU_open : IsOpen U := by
    have hcont : Continuous fun t : K ↦ (xStar (f.1 t)).re := by
      let : TopologicalSpace X := τ
      exact Complex.continuous_re.comp (xStar.continuous_tau.comp f.1.continuous)
    exact isOpen_lt continuous_const hcont
  have ht₀U : t₀ ∈ U := hxStar_gt
  let UΓ : Set Γ := Subtype.val ⁻¹' U
  have hUΓ_open : IsOpen UΓ := hU_open.preimage continuous_subtype_val
  have hUΓ_inf : UΓ.Infinite :=
    infinite_of_mem_open_of_not_isOpen_singleton hUΓ_open ht₀U hlim
  rw [Metric.mem_closure_iff]
  intro η hη
  obtain ⟨m, hm_gt⟩ := exists_nat_gt ((2 + ε') / η)
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm_zero, Nat.cast_zero] at hm_gt
    have hpos : 0 < (2 + ε') / η := div_pos (by linarith) hη
    linarith
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hm_bound : (2 + ε') / (m : ℝ) < η := (div_lt_iff₀ hm_real_pos).mpr
    (by simpa [mul_comm] using (div_lt_iff₀ hη).mp hm_gt)
  obtain ⟨V, hV_prop, hV_disj⟩ :=
    exists_pairwise_disjoint_open_nonempty m UΓ hUΓ_open hUΓ_inf
  let εₙ : Fin m → ℝ := fun n ↦ ε' / (3 * (2 : ℝ) ^ ((n : ℕ) + 1))
  have hεₙ_pos : ∀ n : Fin m, 0 < εₙ n := fun n ↦ by positivity
  have hεₙ_lt1 : ∀ n : Fin m, εₙ n < 1 := fun n ↦ by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℕ) + 1) := by
      exact_mod_cast Nat.one_le_pow _ 2 (by norm_num)
    have hden : 1 < 3 * (2 : ℝ) ^ ((n : ℕ) + 1) := by linarith
    exact (div_lt_one (by linarith)).mpr (hε'_le1.trans_lt hden)
  have hUry : ∀ n : Fin m, ∃ (φ : C(K, ℂ)) (tₙ : K),
      φ ∈ A ∧ tₙ ∈ U ∧ (∃ htₙ : tₙ ∈ Γ, ⟨tₙ, htₙ⟩ ∈ V n) ∧ φ tₙ = 1 ∧ ‖φ‖ = 1 ∧
        (∀ t : Γ, t ∉ V n → ‖φ t.1‖ < εₙ n) ∧
        (∀ t : K, ‖φ t‖ + (1 - εₙ n) * ‖1 - φ t‖ ≤ 1) := by
    intro n
    obtain ⟨Wₙ, hWₙ_open, hWₙV⟩ := isOpen_induced_iff.mp (hV_prop n).1
    let Uₙ : Set K := Wₙ ∩ U
    have hUₙ_open : IsOpen Uₙ := hWₙ_open.inter hU_open
    have hUₙV : Subtype.val ⁻¹' Uₙ = V n := by
      ext t
      refine ⟨fun ht ↦ ?_, fun ht ↦ ⟨?_, (hV_prop n).2.2 ht⟩⟩
      · have htW : t ∈ Subtype.val ⁻¹' Wₙ := ht.1
        rwa [hWₙV] at htW
      · change t ∈ Subtype.val ⁻¹' Wₙ
        rwa [hWₙV]
    obtain ⟨⟨sₙ, hsₙΓ⟩, hsₙV⟩ := (hV_prop n).2.1
    have hsₙUₙ : sₙ ∈ Uₙ := Set.mem_preimage.mp (hUₙV.symm ▸ hsₙV)
    have hsₙ_cl : sₙ ∈ closure (FunctionAlgebra.choquetBoundary A) :=
      (FunctionAlgebra.shilovBoundary_eq_closure_choquetBoundary hS.isUniformAlgebra) ▸ hsₙΓ
    obtain ⟨t₁, ht₁Uₙ, ht₁_choq⟩ := mem_closure_iff.mp hsₙ_cl Uₙ hUₙ_open hsₙUₙ
    obtain ⟨φ, hφA, tₙ, ⟨htₙUₙ, htₙ_choq⟩, hφtₙ, hφnorm, hφlt, _, hφineq⟩ :=
      FunctionAlgebra.urysohn_strongBoundary hS.isUniformAlgebra hUₙ_open
        ⟨t₁, ht₁Uₙ, ht₁_choq⟩ (hεₙ_pos n) (hεₙ_lt1 n)
    have htₙΓ : tₙ ∈ Γ := by
      rw [show Γ = closure (FunctionAlgebra.choquetBoundary A) from
        FunctionAlgebra.shilovBoundary_eq_closure_choquetBoundary hS.isUniformAlgebra]
      exact subset_closure htₙ_choq
    refine ⟨φ, tₙ, hφA, htₙUₙ.2, ⟨htₙΓ, hUₙV ▸ htₙUₙ⟩, hφtₙ, hφnorm, ?_, hφineq⟩
    intro t htV
    apply hφlt t.1
    intro htUₙ
    exact htV (hUₙV ▸ htUₙ)
  choose φ tₚ hφA htₚU htₚV hφtₚ hφnorm hφout hφineq using hUry
  let gₙ : Fin m → S := fun n ↦
    ⟨((1 - εₙ n : ℝ) : ℂ) • CompatibleContinuousMap.pointwiseSMul (1 - φ n) gS.1 -
        CompatibleContinuousMap.tensorMap hτ (φ n) (f.1 t₀),
      S.sub_mem
        (S.smul_mem _ (hS.smul_mem (A.sub_mem A.one_mem (hφA n)) gS.2))
        (hTen.tensorMap_mem (hφA n) (f.1 t₀))⟩
  have hgₙ_norm : ∀ n : Fin m, ‖gₙ n‖ ≤ 1 := fun n ↦ by
    change ‖(gₙ n).1‖ ≤ 1
    refine (CompatibleContinuousMap.norm_le_iff zero_le_one).mpr fun t ↦ ?_
    simp only [gₙ, CompatibleContinuousMap.sub_apply, CompatibleContinuousMap.smul_apply,
      CompatibleContinuousMap.pointwiseSMul_apply, CompatibleContinuousMap.tensorMap_apply,
      ContinuousMap.sub_apply, ContinuousMap.one_apply]
    have htri := norm_sub_le (((1 - εₙ n : ℝ) : ℂ) • ((1 - φ n t) • gS.1 t))
      (φ n t • f.1 t₀)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hεₙ_lt1 n).le),
      norm_smul, norm_smul] at htri
    have hgt_le : ‖gS.1 t‖ ≤ 1 := (gS.1.norm_apply_le_norm t).trans hg_norm
    have h1 : (1 - εₙ n) * (‖1 - φ n t‖ * ‖gS.1 t‖) ≤ (1 - εₙ n) * ‖1 - φ n t‖ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hgt_le)
        (sub_nonneg.mpr (hεₙ_lt1 n).le)
    have h2 : ‖φ n t‖ * ‖f.1 t₀‖ ≤ ‖φ n t‖ := by rw [hft₀_norm, mul_one]
    linarith [hφineq n t]
  have hgₙ_delta : ∀ n : Fin m,
      ((RestrictScalars.addEquiv ℝ ℂ S).symm (gₙ n)) ∈
        NormedSpace.deltaSet ((RestrictScalars.addEquiv ℝ ℂ S).symm f) ε := by
    intro n
    rw [NormedSpace.mem_deltaSet_iff]
    refine ⟨hgₙ_norm n, ?_⟩
    change 2 - ε ≤ ‖f - gₙ n‖
    have hpt : (f - gₙ n).1 (tₚ n) = f.1 (tₚ n) + f.1 t₀ := by
      rw [Submodule.coe_sub, CompatibleContinuousMap.sub_apply]
      simp only [gₙ, CompatibleContinuousMap.sub_apply, CompatibleContinuousMap.smul_apply,
        CompatibleContinuousMap.pointwiseSMul_apply, CompatibleContinuousMap.tensorMap_apply,
        ContinuousMap.sub_apply, ContinuousMap.one_apply]
      rw [hφtₚ n, sub_self, zero_smul, smul_zero, zero_sub, one_smul, sub_neg_eq_add]
    have hxStar_add : 2 - ε' / 2 < (xStar (f.1 (tₚ n) + f.1 t₀)).re := by
      have htₚ_gt : 1 - ε' / 4 < (xStar (f.1 (tₚ n))).re := htₚU n
      rw [map_add, Complex.add_re]
      linarith
    have hnorm_add : 2 - ε ≤ ‖f.1 (tₚ n) + f.1 t₀‖ := by
      have hre_le : (xStar (f.1 (tₚ n) + f.1 t₀)).re ≤ ‖xStar (f.1 (tₚ n) + f.1 t₀)‖ :=
        Complex.re_le_norm _
      have hop : ‖xStar (f.1 (tₚ n) + f.1 t₀)‖ ≤ ‖f.1 (tₚ n) + f.1 t₀‖ := by
        simpa [hxStar_norm] using xStar.le_opNorm (f.1 (tₚ n) + f.1 t₀)
      linarith
    exact hnorm_add.trans (hpt ▸ (f - gₙ n).1.norm_apply_le_norm (tₚ n))
  let h_avg : RestrictScalars ℝ ℂ S :=
    (Finset.univ : Finset (Fin m)).centerMass (fun _ ↦ (1 : ℝ))
      fun n ↦ (RestrictScalars.addEquiv ℝ ℂ S).symm (gₙ n)
  have h_avg_mem : h_avg ∈
      convexHull ℝ (NormedSpace.deltaSet ((RestrictScalars.addEquiv ℝ ℂ S).symm f) ε) :=
    Finset.univ.centerMass_mem_convexHull (fun _ _ ↦ zero_le_one)
      (by simp [hm_real_pos]) fun n _ ↦ hgₙ_delta n
  refine ⟨h_avg, h_avg_mem, ?_⟩
  let h_avgS : S := RestrictScalars.addEquiv ℝ ℂ S h_avg
  have hh_eq : h_avgS = ((m : ℝ)⁻¹ : ℂ) • ∑ n : Fin m, gₙ n := by
    change RestrictScalars.addEquiv ℝ ℂ S
      ((∑ _n : Fin m, (1 : ℝ))⁻¹ •
        ∑ n : Fin m, (1 : ℝ) • (RestrictScalars.addEquiv ℝ ℂ S).symm (gₙ n)) = _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      one_smul]
    rw [RestrictScalars.addEquiv_map_smul, map_sum]
    simp
  have hdiff_eq : gS - h_avgS = ((m : ℝ)⁻¹ : ℂ) • ∑ n : Fin m, (gS - gₙ n) := by
    have hsum_sub : ∑ n : Fin m, (gS - gₙ n) = ((m : ℕ) : ℂ) • gS - ∑ n : Fin m, gₙ n := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hh_eq, hsum_sub, smul_sub, smul_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hm_real_pos.ne', Complex.ofReal_one, one_smul]
  have hgeom : (∑ n : Fin m, ε' / (2 : ℝ) ^ ((n : ℕ) + 1)) ≤ ε' := by
    have hsum : (∑ n : Fin m, (1 / 2 : ℝ) ^ ((n : ℕ) + 1)) = 1 - (1 / 2 : ℝ) ^ m := by
      have h1 : (∑ n : Fin m, (1 / 2 : ℝ) ^ ((n : ℕ) + 1)) =
          (1 / 2 : ℝ) * ∑ n ∈ Finset.range m, (1 / 2 : ℝ) ^ n := by
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ']
      rw [h1, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      ring
    calc (∑ n : Fin m, ε' / (2 : ℝ) ^ ((n : ℕ) + 1))
        = ε' * ∑ n : Fin m, (1 / 2 : ℝ) ^ ((n : ℕ) + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [div_eq_mul_inv, one_div, inv_pow]
      _ = ε' * (1 - (1 / 2 : ℝ) ^ m) := by rw [hsum]
      _ ≤ ε' * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hε'_pos.le
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
      _ = ε' := mul_one ε'
  have hdiff_res : ‖gS - h_avgS‖ ≤ (2 + ε') / (m : ℝ) := by
    change ‖(gS - h_avgS).1‖ ≤ (2 + ε') / (m : ℝ)
    rw [← norm_restrict_shilov_eq hS (gS - h_avgS).2]
    refine (CompatibleContinuousMap.norm_le_iff (by positivity)).mpr fun t ↦ ?_
    rw [CompatibleContinuousMap.restrict_apply, hdiff_eq, Submodule.coe_smul,
      CompatibleContinuousMap.smul_apply, submodule_sum_apply]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hm_real_pos.le,
      inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hm_real_pos.le
    refine (norm_sum_le _ _).trans ?_
    have hterm_all : ∀ n : Fin m, ‖(gS - gₙ n).1 t.1‖ ≤ 2 := fun n ↦ by
      have hdecomp : (gS - gₙ n).1 t.1 = (εₙ n : ℂ) • gS.1 t.1 +
          ((1 - εₙ n : ℝ) : ℂ) • (φ n t.1 • gS.1 t.1) + φ n t.1 • f.1 t₀ := by
        rw [Submodule.coe_sub, CompatibleContinuousMap.sub_apply]
        simp only [gₙ, CompatibleContinuousMap.sub_apply, CompatibleContinuousMap.smul_apply,
          CompatibleContinuousMap.pointwiseSMul_apply, CompatibleContinuousMap.tensorMap_apply,
          ContinuousMap.sub_apply, ContinuousMap.one_apply, sub_smul, one_smul,
          smul_sub, Complex.ofReal_sub, Complex.ofReal_one]
        abel
      rw [hdecomp]
      have htri : ‖(εₙ n : ℂ) • gS.1 t.1 +
          ((1 - εₙ n : ℝ) : ℂ) • (φ n t.1 • gS.1 t.1) + φ n t.1 • f.1 t₀‖ ≤
          ‖(εₙ n : ℂ) • gS.1 t.1‖ +
            ‖((1 - εₙ n : ℝ) : ℂ) • (φ n t.1 • gS.1 t.1)‖ + ‖φ n t.1 • f.1 t₀‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hεₙ_pos n).le, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hεₙ_lt1 n).le), norm_smul,
        norm_smul] at htri
      have hφ_le : ‖φ n t.1‖ ≤ 1 := ((φ n).norm_coe_le_norm t.1).trans_eq (hφnorm n)
      have hg_le : ‖gS.1 t.1‖ ≤ 1 := (gS.1.norm_apply_le_norm t.1).trans hg_norm
      have h1 : εₙ n * ‖gS.1 t.1‖ ≤ εₙ n := mul_le_of_le_one_right (hεₙ_pos n).le hg_le
      have h2 : (1 - εₙ n) * (‖φ n t.1‖ * ‖gS.1 t.1‖) ≤ 1 - εₙ n :=
        mul_le_of_le_one_right (sub_nonneg.mpr (hεₙ_lt1 n).le)
          ((mul_le_of_le_one_left (norm_nonneg _) hφ_le).trans hg_le)
      have h3 : ‖φ n t.1‖ * ‖f.1 t₀‖ ≤ 1 := by rw [hft₀_norm, mul_one]; exact hφ_le
      linarith
    have hterm_out : ∀ n : Fin m, t ∉ V n →
        ‖(gS - gₙ n).1 t.1‖ ≤ ε' / (2 : ℝ) ^ ((n : ℕ) + 1) := fun n htn ↦ by
      have hdecomp : (gS - gₙ n).1 t.1 = (εₙ n : ℂ) • gS.1 t.1 +
          ((1 - εₙ n : ℝ) : ℂ) • (φ n t.1 • gS.1 t.1) + φ n t.1 • f.1 t₀ := by
        rw [Submodule.coe_sub, CompatibleContinuousMap.sub_apply]
        simp only [gₙ, CompatibleContinuousMap.sub_apply, CompatibleContinuousMap.smul_apply,
          CompatibleContinuousMap.pointwiseSMul_apply, CompatibleContinuousMap.tensorMap_apply,
          ContinuousMap.sub_apply, ContinuousMap.one_apply, sub_smul, one_smul,
          smul_sub, Complex.ofReal_sub, Complex.ofReal_one]
        abel
      rw [hdecomp]
      have htri : ‖(εₙ n : ℂ) • gS.1 t.1 +
          ((1 - εₙ n : ℝ) : ℂ) • (φ n t.1 • gS.1 t.1) + φ n t.1 • f.1 t₀‖ ≤
          ‖(εₙ n : ℂ) • gS.1 t.1‖ +
            ‖((1 - εₙ n : ℝ) : ℂ) • (φ n t.1 • gS.1 t.1)‖ + ‖φ n t.1 • f.1 t₀‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hεₙ_pos n).le, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hεₙ_lt1 n).le), norm_smul,
        norm_smul] at htri
      have hφ_lt : ‖φ n t.1‖ < εₙ n := hφout n t htn
      have hg_le : ‖gS.1 t.1‖ ≤ 1 := (gS.1.norm_apply_le_norm t.1).trans hg_norm
      have h1 : εₙ n * ‖gS.1 t.1‖ ≤ εₙ n := mul_le_of_le_one_right (hεₙ_pos n).le hg_le
      have h2 : (1 - εₙ n) * (‖φ n t.1‖ * ‖gS.1 t.1‖) ≤ εₙ n := by
        have hmul1 : ‖φ n t.1‖ * ‖gS.1 t.1‖ ≤ εₙ n :=
          (mul_le_of_le_one_right (norm_nonneg _) hg_le).trans hφ_lt.le
        exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (sub_le_self 1 (hεₙ_pos n).le)).trans hmul1
      have h3 : ‖φ n t.1‖ * ‖f.1 t₀‖ ≤ εₙ n := by rw [hft₀_norm, mul_one]; exact hφ_lt.le
      have h3eq : 3 * εₙ n = ε' / (2 : ℝ) ^ ((n : ℕ) + 1) := by
        dsimp only [εₙ]
        ring
      linarith
    by_cases hhit : ∃ n₀ : Fin m, t ∈ V n₀
    · obtain ⟨n₀, hn₀⟩ := hhit
      have hnot_other : ∀ n ∈ Finset.univ.erase n₀, t ∉ V n := fun n hn htn ↦
        (hV_disj (Finset.ne_of_mem_erase hn)).le_bot ⟨htn, hn₀⟩
      calc ∑ n : Fin m, ‖(gS - gₙ n).1 t.1‖
          = ‖(gS - gₙ n₀).1 t.1‖ +
              ∑ n ∈ Finset.univ.erase n₀, ‖(gS - gₙ n).1 t.1‖ :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ n₀)).symm
      _ ≤ 2 + ∑ n ∈ Finset.univ.erase n₀, (ε' / (2 : ℝ) ^ ((n : ℕ) + 1)) :=
            add_le_add (hterm_all n₀) (Finset.sum_le_sum fun n hn ↦ hterm_out n (hnot_other n hn))
      _ ≤ 2 + ∑ n : Fin m, (ε' / (2 : ℝ) ^ ((n : ℕ) + 1)) :=
            add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun n _ _ ↦ by positivity)
      _ ≤ 2 + ε' := add_le_add le_rfl hgeom
    · push Not at hhit
      calc ∑ n : Fin m, ‖(gS - gₙ n).1 t.1‖
          ≤ ∑ n : Fin m, (ε' / (2 : ℝ) ^ ((n : ℕ) + 1)) :=
            Finset.sum_le_sum fun n _ ↦ hterm_out n (hhit n)
      _ ≤ ε' := hgeom
      _ ≤ 2 + ε' := by linarith
  rw [dist_eq_norm]
  exact hdiff_res.trans_lt hm_bound

/-- If $A(K, X)$ over a uniform algebra $A \subseteq C(K, \mathbb{C})$ contains $A \otimes X$
and the Shilov boundary $\partial_S A$ has no isolated points, then $A(K, X)$ satisfies the
Daugavet property. -/
theorem hasDaugavetProperty_of_no_isolated_shilov {K X : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {S : Submodule ℂ (CompatibleContinuousMap K (normTopology X) (isCompatibleDualPair_norm X))}
    {A : Subalgebra ℂ C(K, ℂ)} (hS : IsVectorFunctionSpace S A)
    (hTen : ContainsTensorProduct S A)
    (hnoiso : ∀ t : FunctionAlgebra.shilovBoundary A,
      ¬ IsOpen ({t} : Set (FunctionAlgebra.shilovBoundary A))) :
    NormedSpace.HasDaugavetProperty (RestrictScalars ℝ ℂ S) := by
  rw [NormedSpace.hasDaugavetProperty_iff_forall_isDaugavetPoint]
  intro x hx
  by_cases hK : Nonempty K
  · let f : S := RestrictScalars.addEquiv ℝ ℂ S x
    have hf1 : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hx_eq : x = (RestrictScalars.addEquiv ℝ ℂ S).symm f := by
      simp [f]
    rw [hx_eq]
    obtain ⟨t₀, hatt⟩ := exists_shilov_norm_eq hS f
    exact isDaugavetPoint_of_norm_attained_limit hS hTen hf1 t₀.2 (hnoiso t₀) hatt
  · have : IsEmpty K := not_nonempty_iff.mp hK
    have hx0 : ‖x‖ = 0 := by
      change ‖(RestrictScalars.addEquiv ℝ ℂ S x).1‖ = 0
      rw [CompatibleContinuousMap.norm_def]
      simp
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    linarith

end DaugavetAndDelta

/-! ### Uniformly Convex Range and Scalar Uniform Algebras -/

section UniformlyConvexCharacterization

/-- On an $X$-valued function space $S \subseteq C(K, X)$ over a uniform algebra $A$ with
uniformly convex target $X$, every $\Delta$-point attains its norm at a limit point of
$\partial_S A$. -/
theorem exists_limit_shilov_norm_eq_of_isDeltaPoint {K X : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [NormedAddCommGroup X] [NormedSpace ℂ X] [UniformConvexSpace X]
    {S : Submodule ℂ (CompatibleContinuousMap K (normTopology X) (isCompatibleDualPair_norm X))}
    {A : Subalgebra ℂ C(K, ℂ)} (hS : IsVectorFunctionSpace S A) {f : S} (hf1 : ‖f‖ = 1)
    (hdelta : NormedSpace.IsDeltaPoint ((RestrictScalars.addEquiv ℝ ℂ S).symm f)) :
    ∃ t₀ : FunctionAlgebra.shilovBoundary A,
      ¬ IsOpen ({t₀} : Set (FunctionAlgebra.shilovBoundary A)) ∧ ‖f.1 t₀.1‖ = ‖f‖ := by
  classical
  by_contra hnot
  push Not at hnot
  have : Nonempty K := by
    by_contra hK
    have : IsEmpty K := not_nonempty_iff.mp hK
    have hf0 : ‖f‖ = 0 := by
      change ‖f.1‖ = 0
      rw [CompatibleContinuousMap.norm_def]
      simp
    linarith
  let Γ := FunctionAlgebra.shilovBoundary A
  have : CompactSpace Γ :=
    isCompact_iff_compactSpace.mp (FunctionAlgebra.isClosed_shilovBoundary A).isCompact
  have hcont : Continuous fun t : Γ ↦ ‖f.1 t.1‖ :=
    continuous_norm.comp (f.1.continuous.comp continuous_subtype_val)
  let Fset : Set Γ := { t : Γ | ‖f.1 t.1‖ = 1 }
  have hFset_closed : IsClosed Fset := isClosed_singleton.preimage hcont
  have hFset_comp : IsCompact Fset := hFset_closed.isCompact
  have hFset_ne : Fset.Nonempty := by
    obtain ⟨t_max, ht_max⟩ := exists_shilov_norm_eq hS f
    exact ⟨t_max, ht_max.trans hf1⟩
  have hFset_open_pt : ∀ t ∈ Fset, IsOpen ({t} : Set Γ) := fun t ht ↦ by
    by_contra hopen
    exact hnot t hopen (ht.trans hf1.symm)
  have hFset_fin : Fset.Finite := by
    obtain ⟨s, hs⟩ := hFset_comp.elim_finite_subcover (fun t : Fset ↦ ({t.1} : Set Γ))
      (fun t ↦ hFset_open_pt t.1 t.2) fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩
    refine (s.image Subtype.val).finite_toSet.subset fun x hx ↦ ?_
    obtain ⟨_, ht_mem, hxt⟩ := Set.mem_iUnion₂.mp (hs hx)
    rw [Set.mem_singleton_iff.mp hxt]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ht_mem)
  let F : Finset Γ := hFset_fin.toFinset
  have hF_mem : ∀ t : Γ, t ∈ F ↔ ‖f.1 t.1‖ = 1 := fun t ↦ hFset_fin.mem_toFinset
  have hF_ne : F.Nonempty := by
    obtain ⟨t, ht⟩ := hFset_ne
    exact ⟨t, (hF_mem t).mpr ht⟩
  have hF_card_pos : 0 < F.card := Finset.card_pos.mpr hF_ne
  have hF_card_real_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF_card_pos
  have hF_card_ge1 : (1 : ℝ) ≤ F.card := by exact_mod_cast hF_card_pos
  have hxStar_ex : ∀ t : F, ∃ xStar : StrongDual ℂ X,
      ‖xStar‖ = 1 ∧ xStar (f.1 t.1.1) = 1 := fun t ↦ by
    have hnorm : ‖f.1 t.1.1‖ = 1 := (hF_mem t.1).mp t.2
    have hne : f.1 t.1.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
    obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector ℂ (f.1 t.1.1) (norm_ne_zero_iff.mpr hne)
    refine ⟨φ, hφ_norm, ?_⟩
    rw [hφ_val, hnorm]
    norm_num
  choose xStar hxStar_norm hxStar_val using hxStar_ex
  let xStarExt : Γ → StrongDual ℂ X := fun t ↦
    if ht : t ∈ F then xStar ⟨t, ht⟩ else 0
  have hxStarExt_norm : ∀ t ∈ F, ‖xStarExt t‖ = 1 := fun t ht ↦ by
    simp [xStarExt, ht, hxStar_norm ⟨t, ht⟩]
  have hxStarExt_val : ∀ t ∈ F, xStarExt t (f.1 t.1) = 1 := fun t ht ↦ by
    simp [xStarExt, ht, hxStar_val ⟨t, ht⟩]
  let η : ℝ := 1 / (2 * (F.card : ℝ))
  have hη_pos : 0 < η := by positivity
  have hη_le_half : η ≤ 1 / 2 := by
    dsimp only [η]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let δ : ℝ := TauCeti.modulusOfConvexity X η
  have hδ_pos : 0 < δ := TauCeti.modulusOfConvexity_pos X hη_pos
  have hδ_le_quarter : δ ≤ 1 / 4 := by
    obtain ⟨t₀, ht₀F⟩ := hF_ne
    let u : X := f.1 t₀.1
    have hu_norm : ‖u‖ = 1 := (hF_mem t₀).mp ht₀F
    let y : X := (1 - η : ℝ) • u
    have hy_norm : ‖y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hu_norm, mul_one]
      linarith
    have hsub_norm : η ≤ ‖u - y‖ := by
      have heq : u - y = η • u := by
        dsimp only [y]
        rw [sub_smul, one_smul]
        abel
      rw [heq, norm_smul, Real.norm_of_nonneg hη_pos.le, hu_norm, mul_one]
    have hadd_norm : ‖u + y‖ = 2 - η := by
      have heq : u + y = (2 - η : ℝ) • u := by
        dsimp only [y]
        calc u + (1 - η) • u = (1 : ℝ) • u + (1 - η) • u := by rw [one_smul]
          _ = (1 + (1 - η) : ℝ) • u := (add_smul 1 (1 - η) u).symm
          _ = (2 - η : ℝ) • u := by ring_nf
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith), hu_norm, mul_one]
    have hmod := TauCeti.modulusOfConvexity_le X hu_norm.le hy_norm hsub_norm
    rw [hadd_norm] at hmod
    linarith
  have huc : ∀ (t : Γ) (ht : t ∈ F) (v : X),
      ‖v‖ ≤ 1 → 1 - δ ≤ (xStarExt t v).re → ‖v - f.1 t.1‖ ≤ η := by
    intro t ht v hv1 hvre
    have hft_norm : ‖f.1 t.1‖ = 1 := (hF_mem t).mp ht
    have hnot_ge : ¬ η ≤ ‖v - f.1 t.1‖ := by
      intro hge
      have hmod := TauCeti.modulusOfConvexity_le X hv1 hft_norm.le hge
      have hre_mid : 1 - δ / 2 ≤ ((xStarExt t) ((2 : ℝ)⁻¹ • (v + f.1 t.1))).re := by
        rw [LinearMapClass.map_smul_of_tower, map_add, Complex.real_smul, Complex.re_ofReal_mul,
          Complex.add_re, hxStarExt_val t ht, Complex.one_re]
        linarith
      have hnorm_mid : 1 - δ / 2 ≤ ‖v + f.1 t.1‖ / 2 := by
        calc 1 - δ / 2 ≤ ((xStarExt t) ((2 : ℝ)⁻¹ • (v + f.1 t.1))).re := hre_mid
          _ ≤ ‖(xStarExt t) ((2 : ℝ)⁻¹ • (v + f.1 t.1))‖ := Complex.re_le_norm _
          _ ≤ ‖xStarExt t‖ * ‖(2 : ℝ)⁻¹ • (v + f.1 t.1)‖ := (xStarExt t).le_opNorm _
          _ = ‖v + f.1 t.1‖ / 2 := by
              rw [hxStarExt_norm t ht, one_mul, norm_smul, Real.norm_of_nonneg (by norm_num)]
              ring
      change δ ≤ 1 - ‖v + f.1 t.1‖ / 2 at hmod
      linarith
    exact (lt_of_not_ge hnot_ge).le
  let ψ_lin : S →ₗ[ℂ] ℂ :=
    { toFun := fun g ↦ ((F.card : ℝ)⁻¹ : ℂ) * ∑ t ∈ F, xStarExt t (g.1 t.1)
      map_add' := fun g₁ g₂ ↦ by simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c g ↦ by simp [Finset.mul_sum, mul_left_comm] }
  have hψ_bound : ∀ g : S, ‖ψ_lin g‖ ≤ 1 * ‖g‖ := fun g ↦ by
    dsimp only [ψ_lin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [one_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hF_card_real_pos.le]
    have hsum_le : ‖∑ t ∈ F, xStarExt t (g.1 t.1)‖ ≤ (F.card : ℝ) * ‖g‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ t ∈ F, ‖xStarExt t (g.1 t.1)‖
          ≤ ∑ _t ∈ F, ‖g‖ := Finset.sum_le_sum fun t ht ↦ by
            simpa [hxStarExt_norm t ht] using (xStarExt t).le_opNorm (g.1 t.1) |>.trans
              (mul_le_mul_of_nonneg_left (g.1.norm_apply_le_norm t.1) (norm_nonneg _))
      _ = (F.card : ℝ) * ‖g‖ := by simp
    calc (F.card : ℝ)⁻¹ * ‖∑ t ∈ F, xStarExt t (g.1 t.1)‖
        ≤ (F.card : ℝ)⁻¹ * ((F.card : ℝ) * ‖g‖) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hF_card_real_pos.le)
    _ = ‖g‖ := by rw [← mul_assoc, inv_mul_cancel₀ hF_card_real_pos.ne', one_mul]
  let ψ : StrongDual ℂ S := ψ_lin.mkContinuous 1 hψ_bound
  have hψ_norm : ‖ψ‖ ≤ 1 := LinearMap.mkContinuous_norm_le ψ_lin zero_le_one hψ_bound
  have hψ_f : ψ f = 1 := by
    change ((F.card : ℝ)⁻¹ : ℂ) * ∑ t ∈ F, xStarExt t (f.1 t.1) = 1
    have hsum : ∑ t ∈ F, xStarExt t (f.1 t.1) = (F.card : ℂ) := by
      calc ∑ t ∈ F, xStarExt t (f.1 t.1) = ∑ _t ∈ F, (1 : ℂ) :=
            Finset.sum_congr rfl fun t ht ↦ hxStarExt_val t ht
        _ = (F.card : ℂ) := by simp
    rw [hsum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hF_card_real_pos.ne', Complex.ofReal_one]
  have hdelta_ge2 : 2 ≤ ‖ContinuousLinearMap.id ℂ S - ψ.smulRight f‖ :=
    ((NormedSpace.isDeltaPoint_restrictScalars_iff_forall_opNorm_id_sub_proj_ge_two).mp hdelta).2
      ψ hψ_f
  have hKoff_closed : IsClosed ((F : Set Γ)ᶜ) := by
    rw [isClosed_compl_iff]
    have hunion : (F : Set Γ) = ⋃ t ∈ F, ({t} : Set Γ) := by
      ext t
      simp only [Finset.mem_coe, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
        exists_eq_right']
    rw [hunion]
    exact isOpen_biUnion fun t ht ↦ hFset_open_pt t ((hF_mem t).mp ht)
  obtain ⟨r_off, hr_off_lt1, hr_off_bound⟩ :
      ∃ r_off < 1, ∀ t : Γ, t ∉ F → ‖f.1 t.1‖ ≤ r_off := by
    by_cases hne : ((F : Set Γ)ᶜ).Nonempty
    · obtain ⟨t_off, ht_off_mem, ht_off_max⟩ :=
        hKoff_closed.isCompact.exists_isMaxOn hne hcont.continuousOn
      have ht_off_lt1 : ‖f.1 t_off.1‖ < 1 :=
        lt_of_le_of_ne ((f.1.norm_apply_le_norm t_off.1).trans_eq hf1)
          fun h ↦ ht_off_mem ((hF_mem t_off).mpr h)
      exact ⟨‖f.1 t_off.1‖, ht_off_lt1, fun t ht ↦ ht_off_max ht⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, zero_lt_one, fun t ht ↦ ?_⟩
      have hmem : t ∈ (F : Set Γ)ᶜ := ht
      rw [hne] at hmem
      exact False.elim hmem
  let M : ℝ := max (1 + r_off) (max (2 - 1 / (4 * (F.card : ℝ))) (2 - δ / (F.card : ℝ)))
  have hM_lt2 : M < 2 := by
    refine max_lt (by linarith) (max_lt ?_ ?_)
    · have : 0 < 1 / (4 * (F.card : ℝ)) := by positivity
      linarith
    · have : 0 < δ / (F.card : ℝ) := by positivity
      linarith
  have hM_nonneg : 0 ≤ M := by
    have h1 : 0 ≤ 2 - 1 / (4 * (F.card : ℝ)) := by
      have : 1 / (4 * (F.card : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hop_le : ‖ContinuousLinearMap.id ℂ S - ψ.smulRight f‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM_nonneg fun g ↦ ?_
    by_cases hg0 : ‖g‖ = 0
    · rw [norm_eq_zero.mp hg0, map_zero, norm_zero, mul_zero]
    · have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
      let g₁ : S := ((‖g‖⁻¹ : ℝ) : ℂ) • g
      have hg₁_norm : ‖g₁‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le),
          inv_mul_cancel₀ hg_pos.ne']
      have hscale : ‖(ContinuousLinearMap.id ℂ S - ψ.smulRight f) g‖ =
          ‖g‖ * ‖(ContinuousLinearMap.id ℂ S - ψ.smulRight f) g₁‖ := by
        have hlin : (ContinuousLinearMap.id ℂ S - ψ.smulRight f) g =
            ((‖g‖ : ℝ) : ℂ) • (ContinuousLinearMap.id ℂ S - ψ.smulRight f) g₁ := by
          rw [map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hg_pos.ne',
            Complex.ofReal_one, one_smul]
        rw [hlin, norm_smul, Complex.norm_real, Real.norm_of_nonneg hg_pos.le]
      rw [hscale, mul_comm M ‖g‖]
      refine mul_le_mul_of_nonneg_left ?_ hg_pos.le
      change ‖g₁ - ψ g₁ • f‖ ≤ M
      change ‖(g₁ - ψ g₁ • f).1‖ ≤ M
      rw [← norm_restrict_shilov_eq hS (g₁ - ψ g₁ • f).2]
      refine (CompatibleContinuousMap.norm_le_iff hM_nonneg).mpr fun t₀ ↦ ?_
      rw [CompatibleContinuousMap.restrict_apply]
      change ‖g₁.1 t₀.1 - ψ g₁ • f.1 t₀.1‖ ≤ M
      by_cases ht₀F : t₀ ∈ F
      · have hsplit : g₁.1 t₀.1 - ψ g₁ • f.1 t₀.1 =
            (g₁.1 t₀.1 - (((F.card : ℝ)⁻¹ : ℂ) * xStarExt t₀ (g₁.1 t₀.1)) • f.1 t₀.1) -
              (((F.card : ℝ)⁻¹ : ℂ) * ∑ t ∈ F.erase t₀, xStarExt t (g₁.1 t.1)) • f.1 t₀.1 := by
          have hψ_split : ψ g₁ = ((F.card : ℝ)⁻¹ : ℂ) * xStarExt t₀ (g₁.1 t₀.1) +
              ((F.card : ℝ)⁻¹ : ℂ) * ∑ t ∈ F.erase t₀, xStarExt t (g₁.1 t.1) := by
            change ((F.card : ℝ)⁻¹ : ℂ) * ∑ t ∈ F, xStarExt t (g₁.1 t.1) = _
            rw [← Finset.add_sum_erase F (fun t ↦ xStarExt t (g₁.1 t.1)) ht₀F, mul_add]
          rw [hψ_split, add_smul, sub_add_eq_sub_sub]
        have herase_le : ‖(((F.card : ℝ)⁻¹ : ℂ) *
            ∑ t ∈ F.erase t₀, xStarExt t (g₁.1 t.1)) • f.1 t₀.1‖ ≤
            (F.card - 1 : ℝ) / (F.card : ℝ) := by
          have hft₀1 : ‖f.1 t₀.1‖ = 1 := (hF_mem t₀).mp ht₀F
          rw [norm_smul, hft₀1, mul_one, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hF_card_real_pos.le, inv_mul_eq_div]
          refine div_le_div_of_nonneg_right ?_ hF_card_real_pos.le
          refine (norm_sum_le _ _).trans ?_
          calc ∑ t ∈ F.erase t₀, ‖xStarExt t (g₁.1 t.1)‖
              ≤ ∑ _t ∈ F.erase t₀, (1 : ℝ) := Finset.sum_le_sum fun t ht ↦ by
                have htF : t ∈ F := Finset.mem_of_mem_erase ht
                simpa [hxStarExt_norm t htF] using (xStarExt t).le_opNorm (g₁.1 t.1) |>.trans
                  (mul_le_mul_of_nonneg_left
                    ((g₁.1.norm_apply_le_norm t.1).trans_eq hg₁_norm) (norm_nonneg _))
          _ = ((F.erase t₀).card : ℝ) := by simp
          _ = (F.card - 1 : ℝ) := by
                rw [Finset.card_erase_of_mem ht₀F, Nat.cast_pred hF_card_pos]
        have hhead_bound : ‖g₁.1 t₀.1 - (((F.card : ℝ)⁻¹ : ℂ) * xStarExt t₀ (g₁.1 t₀.1)) •
            f.1 t₀.1‖ ≤ max (2 - 1 / (4 * (F.card : ℝ)) - (F.card - 1 : ℝ) / (F.card : ℝ))
              (2 - δ / (F.card : ℝ) - (F.card - 1 : ℝ) / (F.card : ℝ)) := by
          by_cases hcase : 1 - δ ≤ ‖xStarExt t₀ (g₁.1 t₀.1)‖
          · have hpos_val : 0 < ‖xStarExt t₀ (g₁.1 t₀.1)‖ := by linarith
            have hne_val : xStarExt t₀ (g₁.1 t₀.1) ≠ 0 := norm_ne_zero_iff.mp hpos_val.ne'
            let c₀ : ℂ := (‖xStarExt t₀ (g₁.1 t₀.1)‖ : ℂ) / xStarExt t₀ (g₁.1 t₀.1)
            have hc₀_norm : ‖c₀‖ = 1 := by
              rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos_val.le,
                div_self hpos_val.ne']
            have hc₀_mul : c₀ * xStarExt t₀ (g₁.1 t₀.1) = (‖xStarExt t₀ (g₁.1 t₀.1)‖ : ℂ) :=
              div_mul_cancel₀ _ hne_val
            have hcg_norm : ‖c₀ • g₁.1 t₀.1‖ ≤ 1 := by
              rw [norm_smul, hc₀_norm, one_mul]
              exact (g₁.1.norm_apply_le_norm t₀.1).trans_eq hg₁_norm
            have hcg_re : 1 - δ ≤ (xStarExt t₀ (c₀ • g₁.1 t₀.1)).re := by
              rw [map_smul, smul_eq_mul, hc₀_mul, Complex.ofReal_re]
              exact hcase
            have hclose : ‖c₀ • g₁.1 t₀.1 - f.1 t₀.1‖ ≤ η :=
              huc t₀ ht₀F (c₀ • g₁.1 t₀.1) hcg_norm hcg_re
            let c : ℝ := ‖xStarExt t₀ (g₁.1 t₀.1)‖ / (F.card : ℝ)
            have hc_nonneg : 0 ≤ c := by positivity
            have hc_le1 : c ≤ 1 := by
              have hval_le1 : ‖xStarExt t₀ (g₁.1 t₀.1)‖ ≤ 1 := by
                simpa [hxStarExt_norm t₀ ht₀F] using (xStarExt t₀).le_opNorm (g₁.1 t₀.1) |>.trans
                  (mul_le_mul_of_nonneg_left
                    ((g₁.1.norm_apply_le_norm t₀.1).trans_eq hg₁_norm) (norm_nonneg _))
              exact div_le_one_of_le₀ (hval_le1.trans hF_card_ge1) hF_card_real_pos.le
            have hscale_eq :
                ‖g₁.1 t₀.1 - (((F.card : ℝ)⁻¹ : ℂ) * xStarExt t₀ (g₁.1 t₀.1)) • f.1 t₀.1‖ =
                  ‖c₀ • g₁.1 t₀.1 - (c : ℂ) • f.1 t₀.1‖ := by
              have hmul : c₀ • (g₁.1 t₀.1 -
                  (((F.card : ℝ)⁻¹ : ℂ) * xStarExt t₀ (g₁.1 t₀.1)) • f.1 t₀.1) =
                  c₀ • g₁.1 t₀.1 - (c : ℂ) • f.1 t₀.1 := by
                rw [smul_sub, smul_smul]
                congr 1
                rw [show c₀ * (((F.card : ℝ)⁻¹ : ℂ) * xStarExt t₀ (g₁.1 t₀.1)) =
                    ((F.card : ℝ)⁻¹ : ℂ) * (c₀ * xStarExt t₀ (g₁.1 t₀.1)) by ring, hc₀_mul]
                dsimp only [c]
                rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_eq_div]
              rw [← hmul, norm_smul, hc₀_norm, one_mul]
            have hdecomp : c₀ • g₁.1 t₀.1 - (c : ℂ) • f.1 t₀.1 =
                (c₀ • g₁.1 t₀.1 - f.1 t₀.1) + ((1 - c : ℝ) : ℂ) • f.1 t₀.1 := by
              rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
              abel
            have hbound1 : ‖c₀ • g₁.1 t₀.1 - (c : ℂ) • f.1 t₀.1‖ ≤ η + (1 - c) := by
              rw [hdecomp]
              have htri := norm_add_le (c₀ • g₁.1 t₀.1 - f.1 t₀.1) (((1 - c : ℝ) : ℂ) • f.1 t₀.1)
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hc_le1),
                (hF_mem t₀).mp ht₀F, mul_one] at htri
              linarith
            have hc_ge : (1 - δ) / (F.card : ℝ) ≤ c :=
              div_le_div_of_nonneg_right hcase hF_card_real_pos.le
            have halg : η + (1 - (1 - δ) / (F.card : ℝ)) ≤
                2 - 1 / (4 * (F.card : ℝ)) - (F.card - 1 : ℝ) / (F.card : ℝ) := by
              have hcard_nz : (F.card : ℝ) ≠ 0 := hF_card_real_pos.ne'
              have hδ_term : δ / (F.card : ℝ) ≤ 1 / (4 * (F.card : ℝ)) := calc
                δ / (F.card : ℝ) ≤ (1 / 4) / (F.card : ℝ) :=
                  div_le_div_of_nonneg_right hδ_le_quarter hF_card_real_pos.le
                _ = 1 / (4 * (F.card : ℝ)) := by ring
              dsimp only [η]
              have hid : 1 - (1 - δ) / (F.card : ℝ) =
                  1 - 1 / (F.card : ℝ) + δ / (F.card : ℝ) := by ring
              have hid2 : 2 - 1 / (4 * (F.card : ℝ)) - (F.card - 1 : ℝ) / (F.card : ℝ) =
                  1 + 1 / (F.card : ℝ) - 1 / (4 * (F.card : ℝ)) := by
                field_simp [hcard_nz]; ring
              have hid3 : 1 / (2 * (F.card : ℝ)) +
                  (1 - 1 / (F.card : ℝ) + 1 / (4 * (F.card : ℝ))) =
                  1 - 1 / (4 * (F.card : ℝ)) := by
                field_simp [hcard_nz]; ring
              have hinv_pos : 0 < 1 / (F.card : ℝ) := one_div_pos.mpr hF_card_real_pos
              linarith
            refine le_max_of_le_left ?_
            rw [hscale_eq]
            linarith
          · push Not at hcase
            have hbound2 : ‖g₁.1 t₀.1 - (((F.card : ℝ)⁻¹ : ℂ) * xStarExt t₀ (g₁.1 t₀.1)) •
                f.1 t₀.1‖ ≤ 1 + (1 - δ) / (F.card : ℝ) := by
              have htri := norm_sub_le (g₁.1 t₀.1)
                ((((F.card : ℝ)⁻¹ : ℂ) * xStarExt t₀ (g₁.1 t₀.1)) • f.1 t₀.1)
              rw [norm_smul, norm_mul, norm_inv, Complex.norm_real,
                Real.norm_of_nonneg hF_card_real_pos.le,
                (hF_mem t₀).mp ht₀F, mul_one] at htri
              have hg1_le : ‖g₁.1 t₀.1‖ ≤ 1 := (g₁.1.norm_apply_le_norm t₀.1).trans_eq hg₁_norm
              have hval_lt : (F.card : ℝ)⁻¹ * ‖xStarExt t₀ (g₁.1 t₀.1)‖ ≤
                  (1 - δ) / (F.card : ℝ) := by
                rw [inv_mul_eq_div]
                exact div_le_div_of_nonneg_right hcase.le hF_card_real_pos.le
              linarith
            have halg : 1 + (1 - δ) / (F.card : ℝ) =
                2 - δ / (F.card : ℝ) - (F.card - 1 : ℝ) / (F.card : ℝ) := by
              have hcard_nz : (F.card : ℝ) ≠ 0 := hF_card_real_pos.ne'
              field_simp [hcard_nz]
              ring
            exact le_max_of_le_right (halg ▸ hbound2)
        have htri := norm_sub_le
          (g₁.1 t₀.1 - (((F.card : ℝ)⁻¹ : ℂ) * xStarExt t₀ (g₁.1 t₀.1)) • f.1 t₀.1)
          ((((F.card : ℝ)⁻¹ : ℂ) * ∑ t ∈ F.erase t₀, xStarExt t (g₁.1 t.1)) • f.1 t₀.1)
        rcases le_max_iff.mp hhead_bound with hL | hR
        · have hbd : ‖g₁.1 t₀.1 - ψ g₁ • f.1 t₀.1‖ ≤ 2 - 1 / (4 * (F.card : ℝ)) := by
            rw [hsplit]; linarith
          exact hbd.trans ((le_max_left _ _).trans (le_max_right _ _))
        · have hbd : ‖g₁.1 t₀.1 - ψ g₁ • f.1 t₀.1‖ ≤ 2 - δ / (F.card : ℝ) := by
            rw [hsplit]; linarith
          exact hbd.trans ((le_max_right _ _).trans (le_max_right _ _))
      · have htri := norm_sub_le (g₁.1 t₀.1) (ψ g₁ • f.1 t₀.1)
        rw [norm_smul] at htri
        have hg1_le : ‖g₁.1 t₀.1‖ ≤ 1 := (g₁.1.norm_apply_le_norm t₀.1).trans_eq hg₁_norm
        have hψ_le : ‖ψ g₁‖ ≤ 1 := calc
          ‖ψ g₁‖ ≤ ‖ψ‖ * ‖g₁‖ := ψ.le_opNorm g₁
          _ = ‖ψ‖ := by rw [hg₁_norm, mul_one]
          _ ≤ 1 := hψ_norm
        have hf_le : ‖f.1 t₀.1‖ ≤ r_off := hr_off_bound t₀ ht₀F
        have hmul_le : ‖ψ g₁‖ * ‖f.1 t₀.1‖ ≤ 1 * r_off :=
          mul_le_mul hψ_le hf_le (norm_nonneg _) zero_le_one
        have hbd : ‖g₁.1 t₀.1 - ψ g₁ • f.1 t₀.1‖ ≤ 1 + r_off := by linarith
        exact hbd.trans (le_max_left _ _)
  linarith

/-- Equivalence of Daugavet points, $\Delta$-points, and norm attainment at a limit point of
$\partial_S A$ for vector-valued function spaces over a uniform algebra with uniformly convex
range containing $A \otimes X$. -/
theorem isDaugavetPoint_isDeltaPoint_tfae {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [NormedAddCommGroup X] [NormedSpace ℂ X] [UniformConvexSpace X]
    {S : Submodule ℂ (CompatibleContinuousMap K (normTopology X) (isCompatibleDualPair_norm X))}
    {A : Subalgebra ℂ C(K, ℂ)} (hS : IsVectorFunctionSpace S A)
    (hTen : ContainsTensorProduct S A) {f : S} (hf1 : ‖f‖ = 1) :
    List.TFAE
      [ NormedSpace.IsDaugavetPoint ((RestrictScalars.addEquiv ℝ ℂ S).symm f),
        NormedSpace.IsDeltaPoint ((RestrictScalars.addEquiv ℝ ℂ S).symm f),
        ∃ t₀ : FunctionAlgebra.shilovBoundary A,
          ¬ IsOpen ({t₀} : Set (FunctionAlgebra.shilovBoundary A)) ∧ ‖f.1 t₀.1‖ = ‖f‖ ] := by
  tfae_have 1 → 2 := fun h ↦ h.isDeltaPoint
  tfae_have 2 → 3 := exists_limit_shilov_norm_eq_of_isDeltaPoint hS hf1
  tfae_have 3 → 1 := by
    rintro ⟨t₀, ht₀_lim, hatt⟩
    exact isDaugavetPoint_of_norm_attained_limit hS hTen hf1 t₀.2 ht₀_lim hatt
  tfae_finish

/-- Characterization of Daugavet points and $\Delta$-points on a scalar uniform algebra
$A \subseteq C(K, \mathbb{C})$ via norm attainment at a limit point of $\partial_S A$. -/
theorem uniformAlgebra_isDaugavetPoint_tfae {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {A : Subalgebra ℂ C(K, ℂ)} (hA : FunctionAlgebra.IsUniformAlgebra A)
    {f : A} (hf : f ∈ Metric.sphere (0 : A) 1) :
    List.TFAE
      [ NormedSpace.IsDaugavetPoint ((RestrictScalars.addEquiv ℝ ℂ A).symm f),
        NormedSpace.IsDeltaPoint ((RestrictScalars.addEquiv ℝ ℂ A).symm f),
        ∃ t₀ : FunctionAlgebra.shilovBoundary A,
          ¬ IsOpen ({t₀} : Set (FunctionAlgebra.shilovBoundary A)) ∧
            ‖(f : C(K, ℂ)) t₀.1‖ = ‖f‖ ] := by
  have : UniformConvexSpace ℂ := inferInstance
  let eC := scalarVectorFunctionSpaceEquiv A
  let e : RestrictScalars ℝ ℂ A ≃ₗᵢ[ℝ] RestrictScalars ℝ ℂ (scalarVectorFunctionSpace A) :=
    restrictScalarsLIE eC
  have he_apply : e ((RestrictScalars.addEquiv ℝ ℂ A).symm f) =
      (RestrictScalars.addEquiv ℝ ℂ (scalarVectorFunctionSpace A)).symm (eC f) := rfl
  have hf1 : ‖eC f‖ = 1 := by
    rw [eC.norm_map]
    exact mem_sphere_zero_iff_norm.mp hf
  have hTfae := isDaugavetPoint_isDeltaPoint_tfae
    (isVectorFunctionSpace_scalarVectorFunctionSpace hA)
    (containsTensorProduct_scalarVectorFunctionSpace A) hf1
  have h1 : NormedSpace.IsDaugavetPoint ((RestrictScalars.addEquiv ℝ ℂ A).symm f) ↔
      NormedSpace.IsDaugavetPoint
        ((RestrictScalars.addEquiv ℝ ℂ (scalarVectorFunctionSpace A)).symm (eC f)) := by
    rw [← he_apply, PaperLib.LinearIsometryEquiv.isDaugavetPoint_iff]
  have h2 : NormedSpace.IsDeltaPoint ((RestrictScalars.addEquiv ℝ ℂ A).symm f) ↔
      NormedSpace.IsDeltaPoint
        ((RestrictScalars.addEquiv ℝ ℂ (scalarVectorFunctionSpace A)).symm (eC f)) := by
    rw [← he_apply, PaperLib.LinearIsometryEquiv.isDeltaPoint_iff]
  have h3 : (∃ t₀ : FunctionAlgebra.shilovBoundary A,
      ¬ IsOpen ({t₀} : Set (FunctionAlgebra.shilovBoundary A)) ∧ ‖(f : C(K, ℂ)) t₀.1‖ = ‖f‖) ↔
      (∃ t₀ : FunctionAlgebra.shilovBoundary A,
        ¬ IsOpen ({t₀} : Set (FunctionAlgebra.shilovBoundary A)) ∧
          ‖(eC f).1 t₀.1‖ = ‖eC f‖) := by
    refine exists_congr fun t₀ ↦ and_congr_right fun _ ↦ ?_
    rw [scalarVectorFunctionSpaceEquiv_apply, eC.norm_map]
  tfae_have 1 ↔ 2 := h1.trans ((hTfae.out 1 2).trans h2.symm)
  tfae_have 2 ↔ 3 := h2.trans ((hTfae.out 2 3).trans h3.symm)
  tfae_finish

/-- If an $X$-valued function space $S \subseteq C(K, X)$ over a uniform algebra $A$ with
uniformly convex target $X$ has the $\mathrm{DLD2P}$, then $\partial_S A$ has no isolated
points. -/
theorem no_isolated_shilov_of_hasDLD2P {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [NormedAddCommGroup X] [NormedSpace ℂ X] [UniformConvexSpace X]
    {S : Submodule ℂ (CompatibleContinuousMap K (normTopology X) (isCompatibleDualPair_norm X))}
    {A : Subalgebra ℂ C(K, ℂ)} (hS : IsVectorFunctionSpace S A)
    (hDLD : NormedSpace.HasDLD2P (RestrictScalars ℝ ℂ S)) :
    ∀ t : FunctionAlgebra.shilovBoundary A,
      ¬ IsOpen ({t} : Set (FunctionAlgebra.shilovBoundary A)) := by
  intro t₀ hopen
  have : Nonempty K := ⟨t₀.1⟩
  let Γ := FunctionAlgebra.shilovBoundary A
  have hΓ_closed : IsClosed Γ := FunctionAlgebra.isClosed_shilovBoundary A
  obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.mp hopen
  have hiso : U ∩ Γ = {t₀.1} := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨htU, htΓ⟩
      have ht_mem : (⟨t, htΓ⟩ : Γ) ∈ ({t₀} : Set Γ) := hU_pre ▸ htU
      exact congrArg Subtype.val (Set.mem_singleton_iff.mp ht_mem)
    · rintro rfl
      have hmem : t₀ ∈ Subtype.val ⁻¹' U := hU_pre.symm ▸ rfl
      exact ⟨hmem, t₀.2⟩
  obtain ⟨φ, hφA, hφt₀, _, hφout⟩ :=
    FunctionAlgebra.exists_peak_isolated_shilovBoundary hS.isUniformAlgebra t₀.2 hU_open hiso
  have hφ_base : φ ∈ baseAlgebraSet S := by
    rw [← hS.baseAlgebra]
    exact hφA
  rw [mem_baseAlgebraSet_iff] at hφ_base
  obtain ⟨g, hgS, yStar, hyStar⟩ := hφ_base
  have hgt₀_ne : g t₀.1 ≠ 0 := by
    intro h0
    have h1 : (1 : ℂ) = 0 := by
      calc (1 : ℂ) = φ t₀.1 := hφt₀.symm
        _ = (CompatibleContinuousMap.postcompDual yStar g) t₀.1 := by rw [hyStar]
        _ = yStar (g t₀.1) := CompatibleContinuousMap.postcompDual_apply yStar g t₀.1
        _ = 0 := by rw [h0, map_zero]
    exact one_ne_zero h1
  have hgt₀_pos : 0 < ‖g t₀.1‖ := norm_pos_iff.mpr hgt₀_ne
  let h : S :=
    ⟨((‖g t₀.1‖⁻¹ : ℝ) : ℂ) • CompatibleContinuousMap.pointwiseSMul φ g,
      S.smul_mem _ (hS.smul_mem hφA hgS)⟩
  have hh_t₀ : ‖h.1 t₀.1‖ = 1 := by
    dsimp only [h]
    rw [CompatibleContinuousMap.smul_apply, CompatibleContinuousMap.pointwiseSMul_apply,
      hφt₀, one_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hgt₀_pos.le), inv_mul_cancel₀ hgt₀_pos.ne']
  have hh_out : ∀ t : Γ, t ≠ t₀ → ‖h.1 t.1‖ = 0 := fun t ht ↦ by
    have ht_diff : t.1 ∈ Γ \ {t₀.1} := ⟨t.2, fun heq ↦ ht (Subtype.ext heq)⟩
    dsimp only [h]
    rw [CompatibleContinuousMap.smul_apply, CompatibleContinuousMap.pointwiseSMul_apply,
      hφout t.1 ht_diff, zero_smul, smul_zero, norm_zero]
  have hh_norm : ‖h‖ = 1 := by
    change ‖h.1‖ = 1
    rw [← norm_restrict_shilov_eq hS h.2]
    have : CompactSpace Γ := isCompact_iff_compactSpace.mp hΓ_closed.isCompact
    refine le_antisymm ?_ ?_
    · refine (CompatibleContinuousMap.norm_le_iff zero_le_one).mpr fun t ↦ ?_
      rw [CompatibleContinuousMap.restrict_apply]
      by_cases ht : t = t₀
      · subst ht; exact hh_t₀.le
      · rw [hh_out t ht]; exact zero_le_one
    · calc (1 : ℝ) = ‖(CompatibleContinuousMap.restrict hΓ_closed h.1) t₀‖ := by
            rw [CompatibleContinuousMap.restrict_apply, hh_t₀]
        _ ≤ ‖CompatibleContinuousMap.restrict hΓ_closed h.1‖ :=
            (CompatibleContinuousMap.restrict hΓ_closed h.1).norm_apply_le_norm t₀
  have hh_delta : NormedSpace.IsDeltaPoint ((RestrictScalars.addEquiv ℝ ℂ S).symm h) :=
    (NormedSpace.hasDLD2P_iff_forall_isDeltaPoint).mp hDLD _
      (mem_sphere_zero_iff_norm.mpr hh_norm)
  obtain ⟨t₁, ht₁_lim, ht₁_norm⟩ :=
    exists_limit_shilov_norm_eq_of_isDeltaPoint hS hh_norm hh_delta
  have ht₁_ne : t₁ ≠ t₀ := fun h ↦ ht₁_lim (h ▸ hopen)
  have h1 : ‖h.1 t₁.1‖ = 1 := ht₁_norm.trans hh_norm
  have h0 : ‖h.1 t₁.1‖ = 0 := hh_out t₁ ht₁_ne
  linarith

/-- Equivalence of the Daugavet property, $\mathrm{DD2P}$, $\mathrm{DLD2P}$, and absence of
isolated points in $\partial_S A$ for vector-valued function spaces over a uniform algebra with
uniformly convex range containing $A \otimes X$. -/
theorem hasDaugavetProperty_tfae_of_uniformConvex {K X : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [NormedAddCommGroup X] [NormedSpace ℂ X] [UniformConvexSpace X]
    {S : Submodule ℂ (CompatibleContinuousMap K (normTopology X) (isCompatibleDualPair_norm X))}
    {A : Subalgebra ℂ C(K, ℂ)} (hS : IsVectorFunctionSpace S A)
    (hTen : ContainsTensorProduct S A) :
    List.TFAE
      [ NormedSpace.HasDaugavetProperty (RestrictScalars ℝ ℂ S),
        NormedSpace.HasDD2P (RestrictScalars ℝ ℂ S),
        NormedSpace.HasDLD2P (RestrictScalars ℝ ℂ S),
        ∀ t : FunctionAlgebra.shilovBoundary A,
          ¬ IsOpen ({t} : Set (FunctionAlgebra.shilovBoundary A)) ] := by
  tfae_have 1 → 2 := fun h ↦
    @NormedSpace.HasDaugavetProperty.hasDD2P (RestrictScalars ℝ ℂ S) _
      (RestrictScalars.normedSpace ℝ ℂ S) h
  tfae_have 2 → 3 := fun h ↦ h.hasDLD2P
  tfae_have 3 → 4 := no_isolated_shilov_of_hasDLD2P hS
  tfae_have 4 → 1 := hasDaugavetProperty_of_no_isolated_shilov hS hTen
  tfae_finish

/-- For any scalar uniform algebra $A \subseteq C(K, \mathbb{C})$ on a compact Hausdorff space
$K$, the Daugavet property, $\mathrm{DD2P}$, $\mathrm{DLD2P}$, and absence of isolated points in
the Shilov boundary $\partial_S A$ are equivalent. -/
theorem uniformAlgebra_hasDaugavetProperty_tfae {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {A : Subalgebra ℂ C(K, ℂ)} (hA : FunctionAlgebra.IsUniformAlgebra A) :
    List.TFAE
      [ NormedSpace.HasDaugavetProperty (RestrictScalars ℝ ℂ A),
        NormedSpace.HasDD2P (RestrictScalars ℝ ℂ A),
        NormedSpace.HasDLD2P (RestrictScalars ℝ ℂ A),
        ∀ t : FunctionAlgebra.shilovBoundary A,
          ¬ IsOpen ({t} : Set (FunctionAlgebra.shilovBoundary A)) ] := by
  have : UniformConvexSpace ℂ := inferInstance
  let e : RestrictScalars ℝ ℂ A ≃ₗᵢ[ℝ]
      RestrictScalars ℝ ℂ (scalarVectorFunctionSpace A) :=
    restrictScalarsLIE (scalarVectorFunctionSpaceEquiv A)
  have hTfae := hasDaugavetProperty_tfae_of_uniformConvex
    (isVectorFunctionSpace_scalarVectorFunctionSpace hA)
    (containsTensorProduct_scalarVectorFunctionSpace A)
  tfae_have 1 ↔ 2 := (PaperLib.LinearIsometryEquiv.hasDaugavetProperty_iff e).trans
    ((hTfae.out 1 2).trans (PaperLib.LinearIsometryEquiv.hasDD2P_iff e).symm)
  tfae_have 2 ↔ 3 := (PaperLib.LinearIsometryEquiv.hasDD2P_iff e).trans
    ((hTfae.out 2 3).trans (PaperLib.LinearIsometryEquiv.hasDLD2P_iff e).symm)
  tfae_have 3 ↔ 4 := (PaperLib.LinearIsometryEquiv.hasDLD2P_iff e).trans (hTfae.out 3 4)
  tfae_finish

end UniformlyConvexCharacterization

end Papers.arxiv_2103_04012

end
