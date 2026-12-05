module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manoranjan Singha, Sima Roy, "Compactness
   with ideals", arXiv:2107.00050, https://arxiv.org/abs/2107.00050. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2107_00050.ClosureTopologies

import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences

/-!
# Basic Ideal Compactness, Sequential Compactness, Metric Spaces, and Product Convergence

This module formalizes the core properties of $\mathcal{I}$-compactness and
$\mathcal{I}^*$-compactness from Section 2 of Manoranjan Singha and Sima Roy, *Compactness with
ideals* (`arXiv:2107.00050`, `main.tex`, lines 168–266), under
standard Lean axioms: closed-subset permanence, the implication
$\mathcal{I}^* \implies \mathcal{I}$, first-countable sequential compactness, Bernstein's
free-ultrafilter $\mathcal{I}$-compactness witness on `Set ℕ → Bool`, metric compactness / total
boundedness / Lebesgue numbers, continuous images, and product convergence characterizations.

## Main declarations

- **Closed subsets and $\mathcal{I}^* \implies \mathcal{I}$** (`Papers.arxiv_2107_00050`):
  `isICompact_of_isClosed`, `iCompactSpace_subtype_of_isClosed`,
  `isIStarCompact_of_isClosed`, `iStarCompactSpace_subtype_of_isClosed`,
  `IsIStarCompact.isICompact`, `IStarCompactSpace.iCompactSpace`.
- **Sequential compactness, free ultrafilters, and metric spaces** (`Papers.arxiv_2107_00050`):
  `ICompactSpace.seqCompactSpace_of_firstCountable`, `isAdmissible_toIdeal_ultrafilter`,
  `iCompactSpace_of_compactSpace_ultrafilter`,
  `exists_admissible_iCompactSpace_not_seqCompactSpace`,
  `ICompactSpace.compactSpace_of_metric`, `ICompactSpace.totallyBounded_univ_of_metric`,
  `ICompactSpace.exists_lebesgue_number_of_metric`,
  `IStarCompactSpace.compactSpace_of_metric`, `IStarCompactSpace.totallyBounded_univ_of_metric`,
  `IStarCompactSpace.exists_lebesgue_number_of_metric`.
- **Continuous images** (`Papers.arxiv_2107_00050`):
  `IsICompact.image`, `ICompactSpace.range`, `ICompactSpace.of_surjective`,
  `IsIStarCompact.image`, `IStarCompactSpace.range`, `IStarCompactSpace.of_surjective`.
- **Product convergence** (`Papers.arxiv_2107_00050`):
  `tendsto_pi_iff`, `TendstoStar.eval_pi`, `tendstoStar_pi_iff_of_finite`,
  `tendstoStar_cofinal_nat_iff`, `tendstoStar_cofinal_pi_iff`.

## Source correspondence

- `main.tex` (Section 2, lines 168–266):
  - Theorems (`\label{clsubcmptcl}`, lines 168–179):
    `isICompact_of_isClosed`, `iCompactSpace_subtype_of_isClosed`,
    `isIStarCompact_of_isClosed`, `iStarCompactSpace_subtype_of_isClosed`.
  - Implication $\mathcal{I}^* \implies \mathcal{I}$ (lines 180–184):
    `IsIStarCompact.isICompact`, `IStarCompactSpace.iCompactSpace`.
  - Theorem (`\label{seqcom}`, lines 199–204):
    `ICompactSpace.seqCompactSpace_of_firstCountable`.
  - Note 6 (lines 205–207, Bernstein's $\mathcal{D}$-compactness for a free ultrafilter
    $\mathcal{D}$): `isAdmissible_toIdeal_ultrafilter`,
    `iCompactSpace_of_compactSpace_ultrafilter`,
    `exists_admissible_iCompactSpace_not_seqCompactSpace`.
  - Note 8 (lines 241–243, metric spaces):
    `ICompactSpace.compactSpace_of_metric`, `ICompactSpace.totallyBounded_univ_of_metric`,
    `ICompactSpace.exists_lebesgue_number_of_metric`,
    `IStarCompactSpace.compactSpace_of_metric`,
    `IStarCompactSpace.totallyBounded_univ_of_metric`,
    `IStarCompactSpace.exists_lebesgue_number_of_metric`.
  - Theorem (`\label{conimcom}`, lines 245–251):
    `IsICompact.image`, `ICompactSpace.range`, `ICompactSpace.of_surjective`,
    `IsIStarCompact.image`, `IStarCompactSpace.range`, `IStarCompactSpace.of_surjective`.
  - Theorem (`\label{prod}`, lines 252–259): `tendsto_pi_iff`.
  - Theorem (`\label{product}`, lines 261–266, necessity and finite/cofinal sufficiency):
    `TendstoStar.eval_pi`, `tendstoStar_pi_iff_of_finite`, `tendstoStar_cofinal_nat_iff`,
    `tendstoStar_cofinal_pi_iff`.

## Formalization Notes

- **Coordinatewise characterization of $\mathcal{I}^*$-convergence in infinite products**
  (`\label{product}`, lines 261–266): Projection preservation holds unconditionally
  (`TendstoStar.eval_pi`), and the equivalence holds when $\Lambda$ is finite
  (`tendstoStar_pi_iff_of_finite`) or when
  $\mathcal{I} = \mathcal{I}_0 = \mathrm{cofinal}\,\mathbb{N}$
  (`tendstoStar_cofinal_pi_iff`). For infinite index sets $\Lambda$ and general admissible ideals
  $\mathcal{I}$, the dual filter $\mathcal{F}(\mathcal{I})$ need not be closed under countable
  intersections, so coordinatewise $\mathcal{I}^*$-convergence need not imply product
  $\mathcal{I}^*$-convergence; see `BlockIdealsAndDensity`
  (`erratum_product_tendstoStar_counterexample`,
  `not_tendstoStar_pi_of_forall_coord_natUnpair`) for the explicit counterexample.
-/

public section

namespace Papers.arxiv_2107_00050

open Filter Set Topology

/-! ### Closed subsets and $\mathcal{I}^* \implies \mathcal{I}$ -/

section ClosedSubsets

private lemma iClosure_eq_of_isProper_of_isClosed {I : Order.Ideal (Set ℕ)} (hI : I.IsProper)
    {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClosed A) : iClosure I A = A :=
  Subset.antisymm (iClosure_subset_closure.trans hA.closure_eq.le)
    (subset_iClosure_of_isProper hI)

/-- Every closed subset of an `I`-compact space is `I`-compact for any proper ideal `I` on `ℕ`. -/
theorem isICompact_of_isClosed {I : Order.Ideal (Set ℕ)} (hI : I.IsProper) {X : Type*}
    [TopologicalSpace X] (hX : ICompactSpace I X) {A : Set X} (hA : IsClosed A) :
    IsICompact I A := by
  rw [isICompact_iff]
  intro K hK x hx
  obtain ⟨M, hMK, hM, ξ, hlim⟩ := iCompactSpace_iff.mp hX K hK x
  have hξ : ξ ∈ A := by
    rw [← iClosure_eq_of_isProper_of_isClosed hI hA, mem_iClosure_iff]
    exact ⟨M, hM, fun m ↦ x ⟨m.1, hMK m.2⟩, fun m ↦ hx ⟨m.1, hMK m.2⟩, hlim⟩
  exact ⟨M, hMK, hM, ξ, hξ, hlim⟩

/-- Every closed subspace of an `I`-compact space is `I`-compact for any proper ideal `I`
on `ℕ`. -/
theorem iCompactSpace_subtype_of_isClosed {I : Order.Ideal (Set ℕ)} (hI : I.IsProper) {X : Type*}
    [TopologicalSpace X] (hX : ICompactSpace I X) {A : Set X} (hA : IsClosed A) :
    ICompactSpace I ↥A :=
  isICompact_iff_iCompactSpace_subtype.mp (isICompact_of_isClosed hI hX hA)

/-- Every closed subset of an `I`-star compact space is `I`-star compact for any admissible ideal
`I` on `ℕ`. -/
theorem isIStarCompact_of_isClosed {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {X : Type*}
    [TopologicalSpace X] (hX : IStarCompactSpace I X) {A : Set X} (hA : IsClosed A) :
    IsIStarCompact I A := by
  rw [isIStarCompact_iff]
  intro K hK x hx
  obtain ⟨M, hMK, hM, ξ, hlim⟩ := iStarCompactSpace_iff.mp hX K hK x
  have hξ : ξ ∈ A := by
    rw [← isClosed_iStarTopology_iff.mp (isClosed_iStarTopology_of_isClosed (I := I) hA),
      mem_iStarClosure_iff]
    exact ⟨M, hM, fun m ↦ x ⟨m.1, hMK m.2⟩, fun m ↦ hx ⟨m.1, hMK m.2⟩, hlim⟩
  exact ⟨M, hMK, hM, ξ, hξ, hlim⟩

/-- Every closed subspace of an `I`-star compact space is `I`-star compact for any admissible
ideal `I` on `ℕ`. -/
theorem iStarCompactSpace_subtype_of_isClosed {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [TopologicalSpace X] (hX : IStarCompactSpace I X) {A : Set X} (hA : IsClosed A) :
    IStarCompactSpace I ↥A :=
  isIStarCompact_iff_iStarCompactSpace_subtype.mp (isIStarCompact_of_isClosed hX hA)

end ClosedSubsets

section CompactnessProperties

/-- For an admissible ideal `I` on `ℕ`, every `I`-star compact subset is `I`-compact. -/
theorem IsIStarCompact.isICompact {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {X : Type*}
    [TopologicalSpace X] {A : Set X} (hA : IsIStarCompact I A) : IsICompact I A :=
  isICompact_iff.mpr fun K hK x hx ↦
    let ⟨M, hMK, hM, ξ, hξ, hlim⟩ := isIStarCompact_iff.mp hA K hK x hx
    ⟨M, hMK, hM, ξ, hξ, hlim.tendsto_toFilter_trace hM⟩

/-- For an admissible ideal `I` on `ℕ`, every `I`-star compact space is `I`-compact. -/
theorem IStarCompactSpace.iCompactSpace {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {X : Type*}
    [TopologicalSpace X] (hX : IStarCompactSpace I X) : ICompactSpace I X :=
  isICompact_univ_iff.mp (isIStarCompact_univ_iff.mpr hX).isICompact

/-! ### Sequential compactness, free ultrafilters, and metric spaces -/

private noncomputable def diagonalSubseq (G : ℕ → Set ℕ) (hG : ∀ k, IsCofinal (G k)) : ℕ → ℕ
  | 0 => (hG 0 0).choose
  | k + 1 => (hG (k + 1) (diagonalSubseq G hG k + 1)).choose

private lemma diagonalSubseq_mem (G : ℕ → Set ℕ) (hG : ∀ k, IsCofinal (G k)) :
    ∀ k, diagonalSubseq G hG k ∈ G k
  | 0 => (hG 0 0).choose_spec.1
  | m + 1 => (hG (m + 1) (diagonalSubseq G hG m + 1)).choose_spec.1

private lemma strictMono_diagonalSubseq (G : ℕ → Set ℕ) (hG : ∀ k, IsCofinal (G k)) :
    StrictMono (diagonalSubseq G hG) :=
  strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hG (k + 1) (diagonalSubseq G hG k + 1)).choose_spec.2

/-- In a first-countable space `X`, `I`-compactness implies sequential compactness for every
admissible ideal `I` on `ℕ`. -/
theorem ICompactSpace.seqCompactSpace_of_firstCountable {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] (hX : ICompactSpace I X) :
    SeqCompactSpace X := by
  refine ⟨fun u _ ↦ ?_⟩
  obtain ⟨M, _, hM, ξ, hlim⟩ :=
    iCompactSpace_iff.mp hX Set.univ IsAdmissible.isProper.top_notMem (fun k ↦ u k.1)
  obtain ⟨V, hV⟩ := (𝓝 ξ).exists_antitone_basis
  let G : ℕ → Set ℕ := fun k ↦ {n ∈ M | u n ∈ V k}
  have hG_notMem : ∀ k, G k ∉ I := fun k hkI ↦ by
    have hbad : Subtype.val '' {m : M | u m.1 ∉ V k} ∈ I :=
      Order.Ideal.mem_trace_iff.mp (Order.Ideal.tendsto_toFilter_iff.mp hlim (V k) (hV.mem k))
    have hsub : M ⊆ Subtype.val '' {m : M | u m.1 ∉ V k} ∪ G k := fun n hnM ↦ by
      by_cases hu : u n ∈ V k
      · exact Or.inr ⟨hnM, hu⟩
      · exact Or.inl ⟨⟨n, hnM⟩, hu, rfl⟩
    exact hM (I.lower hsub (I.sup_mem hbad hkI))
  have hG_cof : ∀ k, IsCofinal (G k) := fun k ↦ IsAdmissible.isCofinal_of_notMem (hG_notMem k)
  exact ⟨ξ, Set.mem_univ ξ, diagonalSubseq G hG_cof, strictMono_diagonalSubseq G hG_cof,
    hV.toHasBasis.tendsto_right_iff.mpr fun k _ ↦ Filter.eventually_atTop.mpr
      ⟨k, fun n hkn ↦ hV.antitone hkn (diagonalSubseq_mem G hG_cof n).2⟩⟩

/-- The dual ideal `(↑𝒟 : Filter ℕ).toIdeal` of any free ultrafilter `𝒟` on `ℕ`
(`↑𝒟 ≤ Filter.cofinite`) is admissible. -/
theorem isAdmissible_toIdeal_ultrafilter {𝒟 : Ultrafilter ℕ}
    (h𝒟 : (↑𝒟 : Filter ℕ) ≤ Filter.cofinite) : IsAdmissible (↑𝒟 : Filter ℕ).toIdeal :=
  isAdmissible_nat_iff.mpr ⟨Filter.isProper_toIdeal_iff.mpr 𝒟.neBot, fun _ ↦
    Filter.mem_toIdeal_iff.mpr (h𝒟 (Filter.mem_cofinite.mpr (by simp)))⟩

/-- For any ultrafilter `𝒟` on `ℕ`, every compact topological space `X` is `I`-compact with
respect to the dual ideal `I = (↑𝒟 : Filter ℕ).toIdeal`. -/
theorem iCompactSpace_of_compactSpace_ultrafilter (𝒟 : Ultrafilter ℕ) {X : Type*}
    [TopologicalSpace X] [CompactSpace X] : ICompactSpace (↑𝒟 : Filter ℕ).toIdeal X := by
  rw [iCompactSpace_iff]
  intro K hK x
  have hK_mem : K ∈ 𝒟 :=
    (𝒟.mem_or_compl_mem K).resolve_right (fun hc ↦ hK (Filter.mem_toIdeal_iff.mpr hc))
  let 𝒰 : Ultrafilter K := 𝒟.comap Subtype.val_injective (by simpa using hK_mem)
  obtain ⟨ξ, -, hξ⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map x)
    (Filter.le_principal_iff.mpr Filter.univ_mem)
  refine ⟨K, Subset.rfl, hK, ξ, ?_⟩
  rw [Order.Ideal.toFilter_trace, Filter.toFilter_toIdeal]
  exact hξ

/-- There exists an admissible ideal `I` on `ℕ` for which the compact Hausdorff product space
`Set ℕ → Bool` is `I`-compact yet not sequentially compact. -/
theorem exists_admissible_iCompactSpace_not_seqCompactSpace :
    ∃ (I : Order.Ideal (Set ℕ)) (_ : IsAdmissible I),
      ICompactSpace I (Set ℕ → Bool) ∧ ¬ SeqCompactSpace (Set ℕ → Bool) :=
  let ⟨𝒟, h𝒟⟩ := Ultrafilter.exists_le (Filter.cofinite : Filter ℕ)
  ⟨(↑𝒟 : Filter ℕ).toIdeal, isAdmissible_toIdeal_ultrafilter h𝒟,
    iCompactSpace_of_compactSpace_ultrafilter 𝒟,
    TopologicalSpace.not_seqCompactSpace_set_nat_bool⟩

/-- For an admissible ideal `I` on `ℕ`, every `I`-compact metric space is compact. -/
theorem ICompactSpace.compactSpace_of_metric {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [MetricSpace X] (hX : ICompactSpace I X) : CompactSpace X :=
  have := hX.seqCompactSpace_of_firstCountable
  isCompact_univ_iff.mp isSeqCompact_univ.isCompact

/-- For an admissible ideal `I` on `ℕ`, the underlying space of any `I`-compact metric space is
totally bounded. -/
theorem ICompactSpace.totallyBounded_univ_of_metric {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [MetricSpace X] (hX : ICompactSpace I X) : TotallyBounded (Set.univ : Set X) :=
  have := hX.compactSpace_of_metric
  isCompact_univ.totallyBounded

/-- For an admissible ideal `I` on `ℕ`, every open cover of an `I`-compact metric space admits a
Lebesgue number `δ > 0`. -/
theorem ICompactSpace.exists_lebesgue_number_of_metric {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [MetricSpace X] (hX : ICompactSpace I X) {ι : Sort*} {c : ι → Set X}
    (hc₁ : ∀ i, IsOpen (c i)) (hc₂ : (Set.univ : Set X) ⊆ ⋃ i, c i) :
    ∃ δ > 0, ∀ x : X, ∃ i, Metric.ball x δ ⊆ c i := by
  have := hX.compactSpace_of_metric
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc₁ hc₂
  exact ⟨δ, hδ, fun x ↦ hball x (Set.mem_univ x)⟩

/-- For an admissible ideal `I` on `ℕ`, every `I`-star compact metric space is compact. -/
theorem IStarCompactSpace.compactSpace_of_metric {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [MetricSpace X] (hX : IStarCompactSpace I X) : CompactSpace X :=
  hX.iCompactSpace.compactSpace_of_metric

/-- For an admissible ideal `I` on `ℕ`, the underlying space of any `I`-star compact metric
space is totally bounded. -/
theorem IStarCompactSpace.totallyBounded_univ_of_metric {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [MetricSpace X] (hX : IStarCompactSpace I X) :
    TotallyBounded (Set.univ : Set X) :=
  hX.iCompactSpace.totallyBounded_univ_of_metric

/-- For an admissible ideal `I` on `ℕ`, every open cover of an `I`-star compact metric space
admits a Lebesgue number `δ > 0`. -/
theorem IStarCompactSpace.exists_lebesgue_number_of_metric {I : Order.Ideal (Set ℕ)}
    [IsAdmissible I] {X : Type*} [MetricSpace X] (hX : IStarCompactSpace I X) {ι : Sort*}
    {c : ι → Set X} (hc₁ : ∀ i, IsOpen (c i)) (hc₂ : (Set.univ : Set X) ⊆ ⋃ i, c i) :
    ∃ δ > 0, ∀ x : X, ∃ i, Metric.ball x δ ⊆ c i :=
  hX.iCompactSpace.exists_lebesgue_number_of_metric hc₁ hc₂

/-! ### Continuous images -/

/-- Continuous image of an `I`-compact subset is `I`-compact. -/
theorem IsICompact.image {I : Order.Ideal (Set ℕ)} {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {s : Set X} (hs : IsICompact I s) {f : X → Y} (hf : Continuous f) :
    IsICompact I (f '' s) := by
  rw [isICompact_iff] at hs ⊢
  intro K hK y hy
  choose z hz_mem hfz using hy
  obtain ⟨M, hMK, hM, ξ, hξs, hlim⟩ := hs K hK z hz_mem
  have hcomp : (fun m : M ↦ y ⟨m.1, hMK m.2⟩) = f ∘ fun m : M ↦ z ⟨m.1, hMK m.2⟩ :=
    funext fun m ↦ (hfz ⟨m.1, hMK m.2⟩).symm
  exact ⟨M, hMK, hM, f ξ, Set.mem_image_of_mem f hξs, hcomp ▸ (hf.tendsto ξ).comp hlim⟩

/-- The range of a continuous map from an `I`-compact space is `I`-compact. -/
theorem ICompactSpace.range {I : Order.Ideal (Set ℕ)} {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : ICompactSpace I X) {f : X → Y} (hf : Continuous f) :
    IsICompact I (Set.range f) := by
  rw [← Set.image_univ]
  exact (isICompact_univ_iff.mpr hX).image hf

/-- Any continuous surjective image of an `I`-compact space is `I`-compact. -/
theorem ICompactSpace.of_surjective {I : Order.Ideal (Set ℕ)} {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : ICompactSpace I X) {f : X → Y} (hf : Continuous f)
    (hsurj : Function.Surjective f) : ICompactSpace I Y := by
  rw [← isICompact_univ_iff, ← hsurj.range_eq]
  exact hX.range hf

/-- Continuous image of an `I`-star compact subset is `I`-star compact. -/
theorem IsIStarCompact.image {I : Order.Ideal (Set ℕ)} {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {s : Set X} (hs : IsIStarCompact I s) {f : X → Y} (hf : Continuous f) :
    IsIStarCompact I (f '' s) := by
  rw [isIStarCompact_iff] at hs ⊢
  intro K hK y hy
  choose z hz_mem hfz using hy
  obtain ⟨M, hMK, hM, ξ, hξs, hlim⟩ := hs K hK z hz_mem
  have hcomp : (fun m : M ↦ y ⟨m.1, hMK m.2⟩) = f ∘ fun m : M ↦ z ⟨m.1, hMK m.2⟩ :=
    funext fun m ↦ (hfz ⟨m.1, hMK m.2⟩).symm
  exact ⟨M, hMK, hM, f ξ, Set.mem_image_of_mem f hξs, hcomp ▸ hlim.comp_continuous hf⟩

/-- The range of a continuous map from an `I`-star compact space is `I`-star compact. -/
theorem IStarCompactSpace.range {I : Order.Ideal (Set ℕ)} {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IStarCompactSpace I X) {f : X → Y} (hf : Continuous f) :
    IsIStarCompact I (Set.range f) := by
  rw [← Set.image_univ]
  exact (isIStarCompact_univ_iff.mpr hX).image hf

/-- Any continuous surjective image of an `I`-star compact space is `I`-star compact. -/
theorem IStarCompactSpace.of_surjective {I : Order.Ideal (Set ℕ)} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : IStarCompactSpace I X) {f : X → Y}
    (hf : Continuous f) (hsurj : Function.Surjective f) : IStarCompactSpace I Y := by
  rw [← isIStarCompact_univ_iff, ← hsurj.range_eq]
  exact hX.range hf

end CompactnessProperties

/-! ### Product characterizations for $\mathcal{I}$-convergence and $\mathcal{I}^*$-convergence -/

section ProductConvergence

/-- A net `x : α → ∀ i, X i` into an arbitrary product space converges to `a` along
`I.toFilter` if and only if every coordinate `fun n ↦ x n i` converges to `a i` along
`I.toFilter`. -/
theorem tendsto_pi_iff {α Λ : Type*} {X : Λ → Type*} [∀ i, TopologicalSpace (X i)]
    {I : Order.Ideal (Set α)} {x : α → ∀ i, X i} {a : ∀ i, X i} :
    Filter.Tendsto x I.toFilter (𝓝 a) ↔
      ∀ i, Filter.Tendsto (fun n ↦ x n i) I.toFilter (𝓝 (a i)) :=
  tendsto_pi_nhds

/-- Coordinate evaluation preserves `TendstoStar` in arbitrary product spaces. -/
theorem TendstoStar.eval_pi {Γ : Type*} [LinearOrder Γ] {Λ : Type*} {X : Λ → Type*}
    [∀ i, TopologicalSpace (X i)] {I : Order.Ideal (Set Γ)} {x : Γ → ∀ i, X i} {a : ∀ i, X i}
    (hx : TendstoStar I x a) (i : Λ) : TendstoStar I (fun n ↦ x n i) (a i) :=
  hx.comp_continuous (continuous_apply i)

/-- In a finite product of topological spaces, a sequence `x : ℕ → ∀ i, X i` `I`-star converges to
`a` under an admissible ideal `I` if and only if every coordinate `I`-star converges to `a i`. -/
theorem tendstoStar_pi_iff_of_finite {Λ : Type*} [Finite Λ] {X : Λ → Type*}
    [∀ i, TopologicalSpace (X i)] {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {x : ℕ → ∀ i, X i} {a : ∀ i, X i} :
    TendstoStar I x a ↔ ∀ i, TendstoStar I (fun n ↦ x n i) (a i) := by
  refine ⟨fun hx i ↦ hx.eval_pi i, fun h ↦ ?_⟩
  choose M hM_mem hM_lim using fun i ↦ tendstoStar_nat_iff.mp (h i)
  let M₀ : Set ℕ := ⋂ i : Λ, M i
  have hM₀_mem : M₀ ∈ I.toFilter := Filter.iInter_mem.mpr hM_mem
  have hM₀_notMem : M₀ ∉ I := fun hI ↦
    IsAdmissible.isProper.top_notMem <| by
      rw [Set.top_eq_univ, ← Set.union_compl_self M₀]
      exact I.sup_mem hI (Order.Ideal.mem_toFilter_iff.mp hM₀_mem)
  have hM₀_cof : IsCofinal M₀ := IsAdmissible.isCofinal_of_notMem hM₀_notMem
  have : Nonempty M₀ := (IsAdmissible.nonempty_of_notMem hM₀_notMem).to_subtype
  refine tendstoStar_nat_iff.mpr ⟨M₀, hM₀_mem, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  let incl : M₀ → M i := fun k ↦ ⟨k.1, Set.mem_iInter.mp k.2 i⟩
  have hincl : Filter.Tendsto incl Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      let ⟨n, hnM₀, hbn⟩ := hM₀_cof b.1
      ⟨⟨n, hnM₀⟩, fun _ hc ↦ hbn.trans hc⟩
  exact (hM_lim i).comp hincl

/-- On `ℕ`, `(Order.Ideal.cofinal ℕ)`-star convergence coincides with ordinary sequence
convergence along `Filter.atTop`. -/
@[simp]
theorem tendstoStar_cofinal_nat_iff {X : Type*} [TopologicalSpace X] {x : ℕ → X} {ξ : X} :
    TendstoStar (Order.Ideal.cofinal ℕ) x ξ ↔ Filter.Tendsto x Filter.atTop (𝓝 ξ) :=
  ⟨fun h ↦ Order.Ideal.tendsto_cofinal_iff_tendsto_atTop.mp h.tendsto_toFilter_nat,
   TendstoStar.of_tendsto_atTop_nat⟩

/-- For the ideal `Order.Ideal.cofinal ℕ` of finite subsets of `ℕ`, a sequence in an arbitrary
product space `(cofinal ℕ)`-star converges if and only if every coordinate `(cofinal ℕ)`-star
converges. -/
theorem tendstoStar_cofinal_pi_iff {Λ : Type*} {X : Λ → Type*} [∀ i, TopologicalSpace (X i)]
    {x : ℕ → ∀ i, X i} {a : ∀ i, X i} :
    TendstoStar (Order.Ideal.cofinal ℕ) x a ↔
      ∀ i, TendstoStar (Order.Ideal.cofinal ℕ) (fun n ↦ x n i) (a i) := by
  rw [tendstoStar_cofinal_nat_iff, tendsto_pi_nhds]
  exact forall_congr' fun _ ↦ tendstoStar_cofinal_nat_iff.symm

end ProductConvergence

end Papers.arxiv_2107_00050
