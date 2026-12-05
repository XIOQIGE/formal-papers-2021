module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Morales-Amaya, J. Jerónimo-Castro, D.
   J. Verdusco-Hernández, "A characterization of centrally symmetric convex bodies in terms of
   visual cones", arXiv:2108.01732, https://arxiv.org/abs/2108.01732, DOI:
   https://doi.org/10.1515/advgeom-2022-0006. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.InverseHomothety

import Mathlib.Analysis.Normed.Module.Connected

/-!
# Embedded Spheres, Reflection Translates, Parallel-Chord Rigidity, and Conjecture 1

Foundational geometric infrastructure and auxiliary lemmas for Morales-Amaya, Jerónimo-Castro,
and Verdusco-Hernández, *A characterization of centrally symmetric convex bodies in terms of
visual cones* (`conos_simetricos.tex`, `arXiv:2108.01732v1`).

## Main declarations

- `IsEmbeddedSphereOfDim`, `isEmbeddedSphereOfDim_iff_nonempty_homeomorph`,
  `IsEmbeddedSphereOfDim.isCompact`, `IsEmbeddedSphereOfDim.isClosed`,
  `IsEmbeddedSphereOfDim.isBounded`, `IsEmbeddedSphereOfDim.nonempty`,
  `IsEmbeddedSphereOfDim.nontrivial`, `IsEmbeddedSphereOfDim.isConnected`,
  `IsEmbeddedSphereOfDim.image_homeomorph`, `isEmbeddedSphereOfDim_sphere`.
- `lemma_one_reflection_translate_iff_centrally_symmetric`,
  `lemma_one_reflection_translate_left_iff_centrally_symmetric`.
- `exists_smul_eq_of_parallel_chords` (Lemma 4 ``),
  `not_unrepaired_lemma_four` (formalization note 4 disproof).
- `conjecture_one_necessary_of_areConcentricSymmetric`,
  `conjecture_one_joint_nonvacuous_euclidean`.

## Source correspondence

- `conos_simetricos.tex:145–151` (sphere embeddings, point reflection, concentric symmetry,
  Lemma 1 ``): `IsEmbeddedSphereOfDim`, `Convex.IsSymmetricAbout`,
  `Convex.AreConcentricSymmetric`, `lemma_one_reflection_translate_iff_centrally_symmetric`.
- `conos_simetricos.tex:209–227, 316` (inverse homothety, Eq. ``, Lemma 4
  ``, Eq. ``): `Convex.IsInverseHomotheticWith`,
  `Convex.IsInverseHomotheticSet`, `Convex.diam_eq_mul_of_isInverseHomotheticWith`,
  `Convex.eq_and_eq_of_isInverseHomotheticWith`, `exists_smul_eq_of_parallel_chords`.
- `conos_simetricos.tex:238–240` (Remark 1 and Conjecture 1):
  `Convex.ParallelSupportSectionHomothetyConjecture`,
  `conjecture_one_necessary_of_areConcentricSymmetric`,
  `conjecture_one_joint_nonvacuous_euclidean`.

## Formalization notes

- **Lemma 4 (`conos_simetricos.tex:209–216`, ``)**: For a pointed single-nappe
  convex cone such as $C = \{z \in \mathbb{R}^3 \mid \sqrt{z_0^2 + z_1^2} \le z_2\}$, no unit vector
  $u \in \mathbb{S}^{n-1}$ satisfies $\mathrm{lin}\{u\} \subseteq \mathrm{bd}\,C$, making the
  generator and parallel-chord hypotheses vacuous for non-homothetic embedded circles
  $\Delta_1, \Delta_2 \subseteq \mathrm{bd}\,C$. Disproved in `not_unrepaired_lemma_four`;
  repaired in `exists_smul_eq_of_parallel_chords` via the double-cone line condition on
  $\mathrm{bd}\,C$ (matching line 106).
-/

public section

namespace Papers.arxiv_2108_01732

open Affine AffineSubspace Convex InnerProductSpace Metric Set Topology
open PaperLib.Convex (IsTranslateSet IsCentrallySymmetric)
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Embedded spheres (`IsEmbeddedSphereOfDim`) -/

/-- Subset $\Lambda \subseteq E$ is an embedded $(m - 1)$-sphere if it is the range of a topological
embedding of $\mathbb{S}^{m-1} \subset \mathbb{R}^m$. -/
def IsEmbeddedSphereOfDim (m : ℕ) {E : Type*} [TopologicalSpace E] (Λ : Set E) : Prop :=
  ∃ α : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → E, IsEmbedding α ∧ Set.range α = Λ

theorem isEmbeddedSphereOfDim_def (m : ℕ) {E : Type*} [TopologicalSpace E] (Λ : Set E) :
    IsEmbeddedSphereOfDim m Λ =
      ∃ α : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → E, IsEmbedding α ∧ Set.range α = Λ :=
  by rw [IsEmbeddedSphereOfDim]

@[simp, grind =]
theorem isEmbeddedSphereOfDim_iff {m : ℕ} {E : Type*} [TopologicalSpace E] {Λ : Set E} :
    IsEmbeddedSphereOfDim m Λ ↔
      ∃ α : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → E, IsEmbedding α ∧ Set.range α = Λ :=
  by rw [IsEmbeddedSphereOfDim]

/-- Characterization of `IsEmbeddedSphereOfDim` via homeomorphism onto $\Lambda$. -/
theorem isEmbeddedSphereOfDim_iff_nonempty_homeomorph {m : ℕ} {E : Type*} [TopologicalSpace E]
    {Λ : Set E} : IsEmbeddedSphereOfDim m Λ ↔
      Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ≃ₜ Λ) := by
  rw [isEmbeddedSphereOfDim_iff]
  refine ⟨fun ⟨α, hα, hrange⟩ ↦ hrange ▸ ⟨hα.toHomeomorph⟩, fun ⟨e⟩ ↦
    ⟨Subtype.val ∘ e, IsEmbedding.subtypeVal.comp e.isEmbedding, ?_⟩⟩
  rw [Set.range_comp, e.surjective.range_eq]; ext x; simp

/-- Every embedded sphere is compact. -/
theorem IsEmbeddedSphereOfDim.isCompact {m : ℕ} {E : Type*} [TopologicalSpace E] {Λ : Set E}
    (hΛ : IsEmbeddedSphereOfDim m Λ) : IsCompact Λ := by
  obtain ⟨α, hα, rfl⟩ := isEmbeddedSphereOfDim_iff.mp hΛ
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact isCompact_range hα.continuous

/-- Every embedded sphere in a Hausdorff space is closed. -/
theorem IsEmbeddedSphereOfDim.isClosed {m : ℕ} {E : Type*} [TopologicalSpace E] [T2Space E]
    {Λ : Set E} (hΛ : IsEmbeddedSphereOfDim m Λ) : IsClosed Λ := hΛ.isCompact.isClosed

/-- Every embedded sphere in a pseudometric space is metrically bounded. -/
theorem IsEmbeddedSphereOfDim.isBounded {m : ℕ} {E : Type*} [PseudoMetricSpace E] {Λ : Set E}
    (hΛ : IsEmbeddedSphereOfDim m Λ) : Bornology.IsBounded Λ := hΛ.isCompact.isBounded

/-- For $m \ge 1$, every embedded $(m - 1)$-sphere is nonempty. -/
theorem IsEmbeddedSphereOfDim.nonempty {m : ℕ} {E : Type*} [TopologicalSpace E] {Λ : Set E}
    (hΛ : IsEmbeddedSphereOfDim m Λ) (hm : 1 ≤ m) : Λ.Nonempty := by
  obtain ⟨α, _, rfl⟩ := isEmbeddedSphereOfDim_iff.mp hΛ
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
  have he₀ : e₀ ∈ Metric.sphere 0 1 := by simp [e₀, PiLp.norm_single]
  exact ⟨α ⟨e₀, he₀⟩, ⟨⟨e₀, he₀⟩, rfl⟩⟩

/-- For $m \ge 1$, every embedded $(m - 1)$-sphere contains at least two distinct points. -/
theorem IsEmbeddedSphereOfDim.nontrivial_of_one_le {m : ℕ} {E : Type*} [TopologicalSpace E]
    {Λ : Set E} (hΛ : IsEmbeddedSphereOfDim m Λ) (hm : 1 ≤ m) : Λ.Nontrivial := by
  obtain ⟨α, hα, rfl⟩ := isEmbeddedSphereOfDim_iff.mp hΛ
  let ePos : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
  have hePos : ePos ∈ Metric.sphere 0 1 := by simp [ePos, PiLp.norm_single]
  have heNeg : -ePos ∈ Metric.sphere 0 1 := by simp [ePos, PiLp.norm_single]
  refine ⟨α ⟨ePos, hePos⟩, ⟨⟨ePos, hePos⟩, rfl⟩, α ⟨-ePos, heNeg⟩, ⟨⟨-ePos, heNeg⟩, rfl⟩,
    fun hEq ↦ ?_⟩
  have hcoord := congrFun (congrArg WithLp.ofLp (congrArg Subtype.val (hα.injective hEq))) ⟨0, hm⟩
  simp [ePos] at hcoord; linarith

/-- For $m \ge 2$, every embedded $(m - 1)$-sphere contains at least two distinct points. -/
theorem IsEmbeddedSphereOfDim.nontrivial {m : ℕ} {E : Type*} [TopologicalSpace E] {Λ : Set E}
    (hΛ : IsEmbeddedSphereOfDim m Λ) (hm : 2 ≤ m) : Λ.Nontrivial :=
  hΛ.nontrivial_of_one_le (Nat.le_trans (by decide : 1 ≤ 2) hm)

/-- For $m \ge 2$, every embedded $(m - 1)$-sphere is connected. -/
theorem IsEmbeddedSphereOfDim.isConnected {m : ℕ} {E : Type*} [TopologicalSpace E] {Λ : Set E}
    (hΛ : IsEmbeddedSphereOfDim m Λ) (hm : 2 ≤ m) : IsConnected Λ := by
  obtain ⟨α, hα, rfl⟩ := isEmbeddedSphereOfDim_iff.mp hΛ
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hm
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hrank 0 zero_le_one)
  exact isConnected_range hα.continuous

/-- Homeomorphisms preserve `IsEmbeddedSphereOfDim`. -/
theorem IsEmbeddedSphereOfDim.image_homeomorph {m : ℕ} {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {Λ : Set E} (hΛ : IsEmbeddedSphereOfDim m Λ) (e : E ≃ₜ F) :
    IsEmbeddedSphereOfDim m (e '' Λ) := by
  obtain ⟨α, hα, rfl⟩ := isEmbeddedSphereOfDim_iff.mp hΛ
  exact isEmbeddedSphereOfDim_iff.mpr ⟨e ∘ α, e.isEmbedding.comp hα, Set.range_comp e α⟩

/-- Every Euclidean sphere of positive radius in $\mathbb{R}^m$ is an embedded
$(m - 1)$-sphere. -/
theorem isEmbeddedSphereOfDim_sphere {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    IsEmbeddedSphereOfDim m (Metric.sphere c r) := by
  have hunit : IsEmbeddedSphereOfDim m (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    isEmbeddedSphereOfDim_iff.mpr ⟨Subtype.val, IsEmbedding.subtypeVal, Subtype.range_coe⟩
  let e : EuclideanSpace ℝ (Fin m) ≃ₜ EuclideanSpace ℝ (Fin m) :=
    { toFun := fun x ↦ c + r • x, invFun := fun y ↦ r⁻¹ • (y - c)
      left_inv := fun x ↦ by simp [smul_smul, inv_mul_cancel₀ hr.ne']
      right_inv := fun y ↦ by simp [smul_smul, mul_inv_cancel₀ hr.ne']
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have himg : e '' Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 = Metric.sphere c r := by
    ext y; simp only [Set.mem_image, mem_sphere_iff_norm, sub_zero]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨r⁻¹ • (y - c), ?_, ?_⟩⟩
    · rw [← hxy]; change ‖(c + r • x) - c‖ = r
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, hx, mul_one]
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hy, inv_mul_cancel₀ hr.ne']
    · change c + r • (r⁻¹ • (y - c)) = y
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  exact himg ▸ hunit.image_homeomorph e

/-! ### 2. Lemma 1 (``): reflection translates and central symmetry -/

/-- **Lemma 1 (``)**: for any subset $\Lambda \subseteq \mathbb{R}^n$ (in
particular, for any embedded $(n - 2)$-sphere $\Lambda$), $-\Lambda$ is a translate of $\Lambda$
iff $\Lambda$ is centrally symmetric. -/
theorem lemma_one_reflection_translate_iff_centrally_symmetric {n : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin n))) :
    IsTranslateSet Λ (-Λ) ↔ IsCentrallySymmetric Λ :=
  isTranslateSet_neg_iff_isCentrallySymmetric Λ

/-- **Lemma 1 (``, symmetric orientation)**: for any subset
$\Lambda \subseteq \mathbb{R}^n$, $\Lambda$ is a translate of $-\Lambda$ iff $\Lambda$ is centrally
symmetric. -/
theorem lemma_one_reflection_translate_left_iff_centrally_symmetric {n : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin n))) :
    IsTranslateSet (-Λ) Λ ↔ IsCentrallySymmetric Λ :=
  isTranslateSet_neg_left_iff_isCentrallySymmetric Λ

/-! ### 3. Lemma 4 (``): parallel-chord central homothety on double cones -/

private lemma unitDir_mem_sphere_and_span_eq {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    ‖w‖⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      Submodule.span ℝ ({‖w‖⁻¹ • w} : Set _) = Submodule.span ℝ ({w} : Set _) := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  refine ⟨?_, Submodule.span_singleton_smul_eq (inv_ne_zero hpos.ne').isUnit w⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

private lemma ne_zero_of_mem_embedded_of_uniq {n : ℕ} (hn : 3 ≤ n)
    {C Δ : Set (EuclideanSpace ℝ (Fin n))}
    (hC_lines : ∀ z ∈ frontier C, (Submodule.span ℝ ({z} : Set _) : Set _) ⊆ frontier C)
    (hΔ_emb : IsEmbeddedSphereOfDim (n - 1) Δ) (hΔ_sub : Δ ⊆ frontier C)
    (huniq : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (Submodule.span ℝ ({u} : Set _) : Set _) ⊆ frontier C →
      ∃! x, x ∈ (Submodule.span ℝ ({u} : Set _) : Set _) ∩ Δ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Δ) : x ≠ 0 := by
  rintro rfl
  obtain ⟨p, hp, q, hq, hpq⟩ := hΔ_emb.nontrivial (by omega : 2 ≤ n - 1)
  obtain ⟨w, hwΔ, hw0⟩ : ∃ w ∈ Δ, w ≠ 0 :=
    if hp0 : p = 0 then ⟨q, hq, fun hq0 ↦ hpq (hp0.trans hq0.symm)⟩ else ⟨p, hp, hp0⟩
  obtain ⟨hu_sph, hspan_eq⟩ := unitDir_mem_sphere_and_span_eq hw0
  obtain ⟨z, _, hz_uniq⟩ := huniq (‖w‖⁻¹ • w) hu_sph
    (by rw [hspan_eq]; exact hC_lines w (hΔ_sub hwΔ))
  exact hw0 ((hz_uniq w ⟨hspan_eq.symm ▸ Submodule.mem_span_singleton_self w, hwΔ⟩).trans
    (hz_uniq 0 ⟨(Submodule.span ℝ ({‖w‖⁻¹ • w} : Set _)).zero_mem, hx⟩).symm)

private lemma smul_eq_of_parallel_independent {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x₀ x : E} {r r' : ℝ} (hind : ∀ c₀ c₁ : ℝ, c₀ • x₀ + c₁ • x = 0 → c₀ = 0 ∧ c₁ = 0)
    (hpar : line[ℝ, x₀, x] ∥ line[ℝ, r • x₀, r' • x]) : r' = r := by
  obtain ⟨z, hz⟩ := AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul'.mp hpar
  rw [Units.smul_def, vsub_eq_sub, vsub_eq_sub] at hz
  have hlin : ((z : ℝ) - r) • x₀ + (r' - (z : ℝ)) • x = 0 := by
    calc ((z : ℝ) - r) • x₀ + (r' - (z : ℝ)) • x
        = (r' • x - r • x₀) - (z : ℝ) • (x - x₀) := by module
      _ = 0 := sub_eq_zero.mpr hz.symm
  obtain ⟨hc₀, hc₁⟩ := hind ((z : ℝ) - r) (r' - (z : ℝ)) hlin; linarith

private lemma exists_mem_span_eq_of_uniq {n : ℕ} {C Δ Δ' : Set (EuclideanSpace ℝ (Fin n))}
    (hC_lines : ∀ z ∈ frontier C, (Submodule.span ℝ ({z} : Set _) : Set _) ⊆ frontier C)
    (hΔ_sub : Δ ⊆ frontier C) (hne' : ∀ {z}, z ∈ Δ' → z ≠ 0)
    (huniq' : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (Submodule.span ℝ ({u} : Set _) : Set _) ⊆ frontier C →
      ∃! z, z ∈ (Submodule.span ℝ ({u} : Set _) : Set _) ∩ Δ')
    {w : EuclideanSpace ℝ (Fin n)} (hwΔ : w ∈ Δ) (hw_ne : w ≠ 0) :
    ∃ z ∈ Δ', Submodule.span ℝ ({z} : Set _) = Submodule.span ℝ ({w} : Set _) := by
  obtain ⟨hv_sph, hspan_v⟩ := unitDir_mem_sphere_and_span_eq hw_ne
  obtain ⟨z, hz_mem, _⟩ := huniq' (‖w‖⁻¹ • w) hv_sph
    (by rw [hspan_v]; exact hC_lines w (hΔ_sub hwΔ))
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hz_mem.1
  have hs_ne : s ≠ 0 := fun hs0 ↦ hne' hz_mem.2 (by rw [← hs, hs0, zero_smul])
  exact ⟨z, hz_mem.2, by rw [← hs, Submodule.span_singleton_smul_eq hs_ne.isUnit, hspan_v]⟩

/-- **Lemma 4 (``, repaired)**: if the frontier of $C \subseteq \mathbb{R}^n$
($n \ge 3$) is a union of lines through $0$ and embedded $(n - 2)$-spheres
$\Delta_1, \Delta_2 \subseteq \mathrm{frontier}(C)$ meet each generator line in one point with
parallel chords, then $\Delta_2 = r \Delta_1$ for some $r \ne 0$. -/
theorem exists_smul_eq_of_parallel_chords {n : ℕ} (hn : 3 ≤ n)
    {C Δ₁ Δ₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hC_lines : ∀ z ∈ frontier C, (Submodule.span ℝ ({z} : Set _) : Set _) ⊆ frontier C)
    (hΔ₁_emb : IsEmbeddedSphereOfDim (n - 1) Δ₁) (hΔ₁_sub : Δ₁ ⊆ frontier C)
    (hΔ₂_emb : IsEmbeddedSphereOfDim (n - 1) Δ₂) (hΔ₂_sub : Δ₂ ⊆ frontier C)
    (huniq₁ : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (Submodule.span ℝ ({u} : Set _) : Set _) ⊆ frontier C →
      ∃! x, x ∈ (Submodule.span ℝ ({u} : Set _) : Set _) ∩ Δ₁)
    (huniq₂ : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (Submodule.span ℝ ({u} : Set _) : Set _) ⊆ frontier C →
      ∃! y, y ∈ (Submodule.span ℝ ({u} : Set _) : Set _) ∩ Δ₂)
    (hpar : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (Submodule.span ℝ ({u} : Set _) : Set _) ⊆ frontier C →
      (Submodule.span ℝ ({v} : Set _) : Set _) ⊆ frontier C → u ≠ v →
      ∀ a₁ ∈ (Submodule.span ℝ ({u} : Set _) : Set _) ∩ Δ₁,
      ∀ a₂ ∈ (Submodule.span ℝ ({v} : Set _) : Set _) ∩ Δ₁,
      ∀ b₁ ∈ (Submodule.span ℝ ({u} : Set _) : Set _) ∩ Δ₂,
      ∀ b₂ ∈ (Submodule.span ℝ ({v} : Set _) : Set _) ∩ Δ₂,
      line[ℝ, a₁, a₂] ∥ line[ℝ, b₁, b₂]) : ∃ r : ℝ, r ≠ 0 ∧ Δ₂ = r • Δ₁ := by
  have hne₁ : ∀ {x}, x ∈ Δ₁ → x ≠ 0 :=
    fun hx ↦ ne_zero_of_mem_embedded_of_uniq hn hC_lines hΔ₁_emb hΔ₁_sub huniq₁ hx
  have hne₂ : ∀ {y}, y ∈ Δ₂ → y ≠ 0 :=
    fun hy ↦ ne_zero_of_mem_embedded_of_uniq hn hC_lines hΔ₂_emb hΔ₂_sub huniq₂ hy
  obtain ⟨x₀, hx₀Δ₁⟩ := hΔ₁_emb.nonempty (by omega : 1 ≤ n - 1)
  have hx₀_ne : x₀ ≠ 0 := hne₁ hx₀Δ₁
  let u₀ : EuclideanSpace ℝ (Fin n) := ‖x₀‖⁻¹ • x₀
  obtain ⟨hu₀_sph, hspan_u₀⟩ := unitDir_mem_sphere_and_span_eq hx₀_ne
  have hu₀_lines : (Submodule.span ℝ ({u₀} : Set _) : Set _) ⊆ frontier C := by
    rw [hspan_u₀]; exact hC_lines x₀ (hΔ₁_sub hx₀Δ₁)
  have hx₀_mem : x₀ ∈ (Submodule.span ℝ ({u₀} : Set _) : Set _) ∩ Δ₁ :=
    ⟨hspan_u₀.symm ▸ Submodule.mem_span_singleton_self x₀, hx₀Δ₁⟩
  obtain ⟨y₀, hy₀_mem, hy₀_uniq⟩ := huniq₂ u₀ hu₀_sph hu₀_lines
  obtain ⟨r, hr_eq⟩ := Submodule.mem_span_singleton.mp (hspan_u₀ ▸ hy₀_mem.1)
  have hr_ne : r ≠ 0 := fun hr0 ↦ hne₂ hy₀_mem.2 (by rw [← hr_eq, hr0, zero_smul])
  have hpair_rel : ∀ {x y : EuclideanSpace ℝ (Fin n)}, x ∈ Δ₁ → y ∈ Δ₂ →
      Submodule.span ℝ ({x} : Set _) = Submodule.span ℝ ({y} : Set _) → y = r • x := by
    intro x y hxΔ₁ hyΔ₂ hspan_xy
    have hx_ne : x ≠ 0 := hne₁ hxΔ₁
    by_cases hspan_eq₀ : Submodule.span ℝ ({x} : Set _) = Submodule.span ℝ ({u₀} : Set _)
    · obtain ⟨_, _, hx₀_u⟩ := huniq₁ u₀ hu₀_sph hu₀_lines
      have hx_eq : x = x₀ := (hx₀_u x ⟨hspan_eq₀ ▸ Submodule.mem_span_singleton_self x,
        hxΔ₁⟩).trans (hx₀_u x₀ hx₀_mem).symm
      have hy_eq : y = y₀ := hy₀_uniq y
        ⟨by rw [← hspan_eq₀, hspan_xy]; exact Submodule.mem_span_singleton_self y, hyΔ₂⟩
      rw [hx_eq, hy_eq, hr_eq]
    · let v : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
      obtain ⟨hv_sph, hspan_v⟩ := unitDir_mem_sphere_and_span_eq hx_ne
      have hv_lines : (Submodule.span ℝ ({v} : Set _) : Set _) ⊆ frontier C := by
        rw [hspan_v]; exact hC_lines x (hΔ₁_sub hxΔ₁)
      have hy_in_x : y ∈ Submodule.span ℝ ({x} : Set _) :=
        hspan_xy.symm ▸ Submodule.mem_span_singleton_self y
      obtain ⟨r', hr'_eq⟩ := Submodule.mem_span_singleton.mp hy_in_x
      have hpar_xy := hpar u₀ hu₀_sph v hv_sph hu₀_lines hv_lines
        (fun huv ↦ hspan_eq₀ (by rw [← hspan_v, huv])) x₀ hx₀_mem
        x ⟨hspan_v.symm ▸ Submodule.mem_span_singleton_self x, hxΔ₁⟩ y₀ hy₀_mem
        y ⟨by rw [hspan_v]; exact hy_in_x, hyΔ₂⟩
      rw [← hr_eq, ← hr'_eq] at hpar_xy
      have hind : ∀ c₀ c₁ : ℝ, c₀ • x₀ + c₁ • x = 0 → c₀ = 0 ∧ c₁ = 0 := by
        intro c₀ c₁ hcomb; by_contra hnot
        by_cases hc₁ : c₁ = 0
        · simp only [hc₁, zero_smul, add_zero] at hcomb
          exact hnot ⟨(smul_eq_zero.mp hcomb).resolve_right hx₀_ne, hc₁⟩
        · have hx_in : x = (-c₁⁻¹ * c₀) • x₀ := by
            calc x = c₁⁻¹ • (c₁ • x) := by rw [smul_smul, inv_mul_cancel₀ hc₁, one_smul]
              _ = c₁⁻¹ • (-(c₀ • x₀)) := by rw [eq_neg_of_add_eq_zero_right hcomb]
              _ = (-c₁⁻¹ * c₀) • x₀ := by module
          have hhc₀ : c₀ ≠ 0 := fun hc₀0 ↦ hx_ne (by rw [hx_in, hc₀0, mul_zero, zero_smul])
          have hunit : -c₁⁻¹ * c₀ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc₁)) hhc₀
          exact hspan_eq₀ (by rw [hspan_u₀, hx_in,
            Submodule.span_singleton_smul_eq hunit.isUnit x₀])
      rw [← hr'_eq, smul_eq_of_parallel_independent hind hpar_xy]
  refine ⟨r, hr_ne, Subset.antisymm (fun y hyΔ₂ ↦ ?_) ?_⟩
  · obtain ⟨x, hxΔ₁, hspan_xy⟩ :=
      exists_mem_span_eq_of_uniq hC_lines hΔ₂_sub hne₁ huniq₁ hyΔ₂ (hne₂ hyΔ₂)
    exact ⟨x, hxΔ₁, (hpair_rel hxΔ₁ hyΔ₂ hspan_xy).symm⟩
  · rintro _ ⟨x, hxΔ₁, rfl⟩
    obtain ⟨y, hyΔ₂, hspan_yx⟩ :=
      exists_mem_span_eq_of_uniq hC_lines hΔ₁_sub hne₂ huniq₂ hxΔ₁ (hne₁ hxΔ₁)
    have hy_eq := hpair_rel hxΔ₁ hyΔ₂ hspan_yx.symm; rwa [hy_eq] at hyΔ₂

/-- **Formalization note 4 (`` counterexample)**: without the double-cone line
condition on $\mathrm{frontier}(C)$, Lemma 4 fails in $\mathbb{R}^3$ for the pointed single-nappe
convex cone $C = \{z \in \mathbb{R}^3 \mid \sqrt{z_0^2 + z_1^2} \le z_2\}$, since no line
through $0$ lies in $\mathrm{frontier}(C)$, making the generator and parallel-chord hypotheses
vacuous for non-homothetic circles $\Delta_1, \Delta_2 \subseteq \mathrm{frontier}(C)$. -/
theorem not_unrepaired_lemma_four :
    ∃ C Δ₁ Δ₂ : Set (EuclideanSpace ℝ (Fin 3)),
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ C ∧ Convex ℝ C ∧ (∀ t : ℝ, 0 ≤ t → ∀ z ∈ C, t • z ∈ C) ∧
      IsEmbeddedSphereOfDim 2 Δ₁ ∧ Δ₁ ⊆ frontier C ∧
      IsEmbeddedSphereOfDim 2 Δ₂ ∧ Δ₂ ⊆ frontier C ∧
      (∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (Submodule.span ℝ ({u} : Set _) : Set _) ⊆ frontier C →
        ∃! x, x ∈ (Submodule.span ℝ ({u} : Set _) : Set _) ∩ Δ₁) ∧
      (∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (Submodule.span ℝ ({u} : Set _) : Set _) ⊆ frontier C →
        ∃! y, y ∈ (Submodule.span ℝ ({u} : Set _) : Set _) ∩ Δ₂) ∧
      (∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (Submodule.span ℝ ({u} : Set _) : Set _) ⊆ frontier C →
        (Submodule.span ℝ ({v} : Set _) : Set _) ⊆ frontier C → u ≠ v →
        ∀ a₁ ∈ (Submodule.span ℝ ({u} : Set _) : Set _) ∩ Δ₁,
        ∀ a₂ ∈ (Submodule.span ℝ ({v} : Set _) : Set _) ∩ Δ₁,
        ∀ b₁ ∈ (Submodule.span ℝ ({u} : Set _) : Set _) ∩ Δ₂,
        ∀ b₂ ∈ (Submodule.span ℝ ({v} : Set _) : Set _) ∩ Δ₂,
        line[ℝ, a₁, a₂] ∥ line[ℝ, b₁, b₂]) ∧ ¬ ∃ r : ℝ, r ≠ 0 ∧ Δ₂ = r • Δ₁ := by
  let proj2 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z ↦ z 0 • EuclideanSpace.single 0 1 + z 1 • EuclideanSpace.single 1 1
      map_add' := fun x y ↦ by simp [add_smul]; abel
      map_smul' := fun c x ↦ by simp [smul_add, mul_smul] }
  have hproj2_norm : ∀ z : EuclideanSpace ℝ (Fin 3), ‖proj2 z‖ = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) :=
    fun z ↦ by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, show (proj2 z) 0 = z 0 by simp [proj2],
      show (proj2 z) 1 = z 1 by simp [proj2], Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  let C : Set (EuclideanSpace ℝ (Fin 3)) := {z | Real.sqrt (z 0 ^ 2 + z 1 ^ 2) ≤ z 2}
  have hC_closed : IsClosed C := isClosed_le (Real.continuous_sqrt.comp
    (((EuclideanSpace.proj 0).continuous.pow 2).add ((EuclideanSpace.proj 1).continuous.pow 2)))
    (EuclideanSpace.proj 2).continuous
  have hC_conv : Convex ℝ C := fun x hx y hy a b ha hb _ ↦ by
    change Real.sqrt ((a • x + b • y) 0 ^ 2 + (a • x + b • y) 1 ^ 2) ≤ (a • x + b • y) 2
    rw [← hproj2_norm, map_add, map_smul, map_smul]
    calc ‖a • proj2 x + b • proj2 y‖ ≤ ‖a • proj2 x‖ + ‖b • proj2 y‖ := norm_add_le _ _
      _ = a * ‖proj2 x‖ + b * ‖proj2 y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * x 2 + b * y 2 := by rw [hproj2_norm, hproj2_norm]; gcongr; exacts [hx, hy]
      _ = (a • x + b • y) 2 := by simp
  have hC_cone : ∀ t : ℝ, 0 ≤ t → ∀ z ∈ C, t • z ∈ C := fun t ht z hz ↦ by
    change Real.sqrt ((t • z) 0 ^ 2 + (t • z) 1 ^ 2) ≤ (t • z) 2
    rw [← hproj2_norm, map_smul, norm_smul, Real.norm_of_nonneg ht, hproj2_norm]
    exact mul_le_mul_of_nonneg_left hz ht
  have hno_line : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ¬ ((Submodule.span ℝ ({u} : Set _) : Set _) ⊆ frontier C) := fun u hu_sph hu_sub ↦ by
    have hu_C : u ∈ C := hC_closed.closure_eq ▸
      frontier_subset_closure (hu_sub (Submodule.mem_span_singleton_self u))
    have hnu_C : -u ∈ C := hC_closed.closure_eq ▸ frontier_subset_closure
      (hu_sub ((Submodule.span ℝ ({u} : Set _)).neg_mem (Submodule.mem_span_singleton_self u)))
    change Real.sqrt (u 0 ^ 2 + u 1 ^ 2) ≤ u 2 at hu_C
    change Real.sqrt ((-u) 0 ^ 2 + (-u) 1 ^ 2) ≤ (-u) 2 at hnu_C
    have hu2 : u 2 = 0 := le_antisymm
      (by simpa using le_trans (Real.sqrt_nonneg _) hnu_C) (le_trans (Real.sqrt_nonneg _) hu_C)
    have hsq0 : u 0 ^ 2 + u 1 ^ 2 = 0 :=
      (Real.sqrt_eq_zero (by positivity)).mp (le_antisymm (hu2 ▸ hu_C) (Real.sqrt_nonneg _))
    have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have hu_zero : u = 0 := by ext i; fin_cases i <;> assumption
    have hnorm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
    rw [hu_zero, norm_zero] at hnorm; linarith
  have hmem_fr : ∀ z : EuclideanSpace ℝ (Fin 3),
      Real.sqrt (z 0 ^ 2 + z 1 ^ 2) = z 2 → z ∈ frontier C := fun z hz ↦ by
    refine ⟨by rw [hC_closed.closure_eq]; exact hz.le, fun hz_int ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
    let w : EuclideanSpace ℝ (Fin 3) := z - (ε / 2) • EuclideanSpace.single 2 1
    have hw_C : Real.sqrt (w 0 ^ 2 + w 1 ^ 2) ≤ w 2 := interior_subset (hball (by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]; linarith))
    rw [show w 0 = z 0 by simp [w], show w 1 = z 1 by simp [w],
      show w 2 = z 2 - ε / 2 by simp [w], hz] at hw_C; linarith
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let α₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun w ↦ w.1 0 • EuclideanSpace.single 0 1 + w.1 1 • EuclideanSpace.single 1 1 +
      EuclideanSpace.single 2 1
  let α₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun w ↦ (2 + w.1 0) • α₁ w
  have hα₁_cont : Continuous α₁ :=
    ((((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val).smul continuous_const).add
      (((EuclideanSpace.proj 1).continuous.comp continuous_subtype_val).smul continuous_const)).add
      continuous_const
  have hα₂_cont : Continuous α₂ :=
    (continuous_const.add ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val)).smul
      hα₁_cont
  have hα₁_inj : Function.Injective α₁ := fun w₁ w₂ hEq ↦ by
    apply Subtype.ext; ext i; fin_cases i
    · simpa [α₁] using congrFun (congrArg WithLp.ofLp hEq) 0
    · simpa [α₁] using congrFun (congrArg WithLp.ofLp hEq) 1
  have hw_pos : ∀ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 < 2 + w.1 0 := fun w ↦ by
    have hle : |w.1 0| ≤ 1 := (Real.norm_eq_abs (w.1 0) ▸ PiLp.norm_apply_le w.1 0).trans
      (mem_sphere_zero_iff_norm.mp w.2).le
    linarith [(abs_le.mp hle).1]
  have hα₂_inj : Function.Injective α₂ := fun w₁ w₂ hEq ↦ by
    have h2 : 2 + w₁.1 0 = 2 + w₂.1 0 :=
      by simpa [α₂, α₁] using congrFun (congrArg WithLp.ofLp hEq) 2
    have h0 : w₁.1 0 = w₂.1 0 := by linarith
    have h1_mul : (2 + w₁.1 0) * w₁.1 1 = (2 + w₂.1 0) * w₂.1 1 :=
      by simpa [α₂, α₁] using congrFun (congrArg WithLp.ofLp hEq) 1
    rw [h2] at h1_mul; apply Subtype.ext; ext i; fin_cases i
    · exact h0
    · exact mul_left_cancel₀ (hw_pos w₂).ne' h1_mul
  have hw_sq : ∀ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, w.1 0 ^ 2 + w.1 1 ^ 2 = 1 :=
    fun w ↦ by
      have hn : ‖w.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp w.2, one_pow]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs] at hn
  refine ⟨C, Set.range α₁, Set.range α₂, by simp [C], hC_conv, hC_cone,
    isEmbeddedSphereOfDim_iff.mpr ⟨α₁, (hα₁_cont.isClosedEmbedding hα₁_inj).isEmbedding, rfl⟩, ?_,
    isEmbeddedSphereOfDim_iff.mpr ⟨α₂, (hα₂_cont.isClosedEmbedding hα₂_inj).isEmbedding, rfl⟩, ?_,
    fun u hu hsub ↦ (hno_line u hu hsub).elim, fun u hu hsub ↦ (hno_line u hu hsub).elim,
    fun u hu _ _ hsub _ _ _ _ _ _ _ _ _ _ ↦ (hno_line u hu hsub).elim, ?_⟩
  · rintro _ ⟨w, rfl⟩; apply hmem_fr; simp [α₁, hw_sq w]
  · rintro _ ⟨w, rfl⟩; apply hmem_fr
    have hsq : ((2 + w.1 0) * w.1 0) ^ 2 + ((2 + w.1 0) * w.1 1) ^ 2 = (2 + w.1 0) ^ 2 := by
      calc ((2 + w.1 0) * w.1 0) ^ 2 + ((2 + w.1 0) * w.1 1) ^ 2
          = (2 + w.1 0) ^ 2 * (w.1 0 ^ 2 + w.1 1 ^ 2) := by ring
        _ = (2 + w.1 0) ^ 2 := by rw [hw_sq w, mul_one]
    rw [show (α₂ w) 0 = (2 + w.1 0) * w.1 0 by simp [α₂, α₁],
      show (α₂ w) 1 = (2 + w.1 0) * w.1 1 by simp [α₂, α₁],
      show (α₂ w) 2 = 2 + w.1 0 by simp [α₂, α₁], hsq, Real.sqrt_sq (hw_pos w).le]
  · rintro ⟨r, _, hEq⟩
    let wPos : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
    let wNeg : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨-EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
    obtain ⟨_, ⟨uPos, rfl⟩, huPos⟩ : α₂ wPos ∈ r • Set.range α₁ := hEq ▸ ⟨wPos, rfl⟩
    obtain ⟨_, ⟨uNeg, rfl⟩, huNeg⟩ : α₂ wNeg ∈ r • Set.range α₁ := hEq ▸ ⟨wNeg, rfl⟩
    have hr3 : r = 2 + 1 := by simpa [α₂, α₁, wPos] using congrFun (congrArg WithLp.ofLp huPos) 2
    have hr1 : r = 2 + -1 := by simpa [α₂, α₁, wNeg] using congrFun (congrArg WithLp.ofLp huNeg) 2
    linarith

/-! ### 4. Conjecture 1 (``): necessity and non-vacuity -/

/-- **Conjecture 1 (necessity direction)**: if $K, L$ are concentric and centrally symmetric, then
every pair of distinct parallel supporting hyperplanes of $K$ cuts inversely homothetic sections
of $L$ with center on a segment joining contact points in $K \cap H_1$ and $K \cap H_2$. -/
theorem conjecture_one_necessary_of_areConcentricSymmetric {n : ℕ}
    {K L H₁ H₂ : Set (EuclideanSpace ℝ (Fin n))} (hKL : AreConcentricSymmetric K L)
    (hH₁ : TauCeti.PDE.IsSupportingHyperplane K H₁)
    (hH₂ : TauCeti.PDE.IsSupportingHyperplane K H₂) (hH_ne : H₁ ≠ H₂)
    (hH_par : ∃ v : EuclideanSpace ℝ (Fin n), H₂ = v +ᵥ H₁) :
    ∃ k₁ ∈ K ∩ H₁, ∃ k₂ ∈ K ∩ H₂, ∃ c ∈ segment ℝ k₁ k₂, ∃ r : ℝ,
      IsInverseHomotheticWith c r (H₁ ∩ L) (H₂ ∩ L) :=
  exists_isInverseHomotheticWith_of_areConcentricSymmetric hKL hH₁ hH₂ hH_ne hH_par

/-- **Conjecture 1 (joint non-vacuity)**: for any concentric centrally symmetric convex bodies
$K, L \subseteq \mathbb{R}^n$ ($n \ge 3$), distinct parallel supporting hyperplanes exist and
satisfy the inverse-homothety section hypothesis. -/
theorem conjecture_one_joint_nonvacuous_euclidean {n : ℕ} (hn : 3 ≤ n)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    (hKL : AreConcentricSymmetric K L) :
    (∃ H₁ H₂ : Set (EuclideanSpace ℝ (Fin n)),
      TauCeti.PDE.IsSupportingHyperplane K H₁ ∧ TauCeti.PDE.IsSupportingHyperplane K H₂ ∧
      H₁ ≠ H₂ ∧ ∃ v : EuclideanSpace ℝ (Fin n), H₂ = v +ᵥ H₁) ∧
    (∀ H₁ H₂ : Set (EuclideanSpace ℝ (Fin n)),
      TauCeti.PDE.IsSupportingHyperplane K H₁ → TauCeti.PDE.IsSupportingHyperplane K H₂ →
      H₁ ≠ H₂ → (∃ v : EuclideanSpace ℝ (Fin n), H₂ = v +ᵥ H₁) →
      ∃ k₁ ∈ K ∩ H₁, ∃ k₂ ∈ K ∩ H₂, ∃ c ∈ segment ℝ k₁ k₂, ∃ r : ℝ,
        IsInverseHomotheticWith c r (H₁ ∩ L) (H₂ ∩ L)) :=
  exists_isInverseHomotheticWith_and_parallel_supportingHyperplanes_of_isConvexBody
    (by omega : 1 ≤ n) hK hKL

end Papers.arxiv_2108_01732
