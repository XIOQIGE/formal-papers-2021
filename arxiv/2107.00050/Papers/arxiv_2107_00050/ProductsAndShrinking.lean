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
public import Papers.arxiv_2107_00050.CompactnessDefs

import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences

/-!
# Products of Ideal-Compact Spaces and Shrinking Conditions

This module formalizes the finite and countable Tychonoff-type product theorems for
$\mathcal{I}$-compact and $\mathcal{I}^*$-compact topological spaces, as well as the applications
of shrinking conditions (A) and (B) to first-countable and metric spaces, from Manoranjan Singha
and Sima Roy, *Compactness with ideals* (`arXiv:2107.00050`,
`main.tex`), under standard Lean axioms.

## Main declarations

- **Finite products of $\mathcal{I}$-compact and $\mathcal{I}^*$-compact spaces**
  (`Papers.arxiv_2107_00050`):
  `ICompactSpace.prod`, `ICompactSpace.pi_finite`, `iCompactSpace_prod_iff`,
  `iCompactSpace_pi_finite_iff`, `IStarCompactSpace.prod`, `IStarCompactSpace.pi_finite`,
  `iStarCompactSpace_prod_iff`, `iStarCompactSpace_pi_finite_iff`,
  `erratum_finite_prod_empty_factor_counterexample`.
- **Countable products of $\mathcal{I}$-compact spaces under shrinking conditions**
  (`Papers.arxiv_2107_00050`):
  `ICompactSpace.pi_nat_of_hasShrinkingCondB`, `ICompactSpace.pi_countable_of_hasShrinkingCondB`,
  `ICompactSpace.pi_nat_of_hasShrinkingCondA`, `ICompactSpace.pi_countable_of_hasShrinkingCondA`,
  `iCompactSpace_pi_nat_iff_of_hasShrinkingCondB`.
- **Countable products of $\mathcal{I}^*$-compact spaces under shrinking condition (A)**
  (`Papers.arxiv_2107_00050`):
  `IStarCompactSpace.pi_nat_of_hasShrinkingCondA`,
  `IStarCompactSpace.pi_countable_of_hasShrinkingCondA`,
  `iStarCompactSpace_pi_nat_iff_of_hasShrinkingCondA`.
- **Equivalence results in first-countable and metric spaces** (`Papers.arxiv_2107_00050`):
  `ICompactSpace.iStarCompactSpace_of_hasShrinkingCondA`,
  `iCompactSpace_iff_iStarCompactSpace_of_hasShrinkingCondA`,
  `ICompactSpace.of_compactSpace_metric_of_hasShrinkingCondB`,
  `compactSpace_iff_iCompactSpace_metric_of_hasShrinkingCondB`.

## Source correspondence

- `main.tex`:
  - Section 2, `\label{finite prod}` (lines 268–273, finite products of $\mathcal{I}$-compact
    and $\mathcal{I}^*$-compact spaces): `ICompactSpace.prod`, `ICompactSpace.pi_finite`,
    `iCompactSpace_prod_iff`, `iCompactSpace_pi_finite_iff`, `IStarCompactSpace.prod`,
    `IStarCompactSpace.pi_finite`, `iStarCompactSpace_prod_iff`,
    `iStarCompactSpace_pi_finite_iff`, and `erratum_finite_prod_empty_factor_counterexample`.
  - Section 3, `\label{countprod}` and its corollary (lines 296–307, countable products of
    $\mathcal{I}$-compact spaces under shrinking conditions (B) and (A)):
    `ICompactSpace.pi_nat_of_hasShrinkingCondB`,
    `ICompactSpace.pi_countable_of_hasShrinkingCondB`,
    `ICompactSpace.pi_nat_of_hasShrinkingCondA`,
    `ICompactSpace.pi_countable_of_hasShrinkingCondA`,
    `iCompactSpace_pi_nat_iff_of_hasShrinkingCondB`.
  - Section 3, `\label{countproda}` (lines 322–327, countable products of
    $\mathcal{I}^*$-compact spaces under shrinking condition (A)):
    `IStarCompactSpace.pi_nat_of_hasShrinkingCondA`,
    `IStarCompactSpace.pi_countable_of_hasShrinkingCondA`,
    `iStarCompactSpace_pi_nat_iff_of_hasShrinkingCondA`.
  - Section 3, `\label{condition}` (lines 347–354, first-countable $\mathcal{I}$-compact
    spaces under condition (A) and compact metric spaces under condition (B)):
    `ICompactSpace.iStarCompactSpace_of_hasShrinkingCondA`,
    `iCompactSpace_iff_iStarCompactSpace_of_hasShrinkingCondA`,
    `ICompactSpace.of_compactSpace_metric_of_hasShrinkingCondB`,
    `compactSpace_iff_iCompactSpace_metric_of_hasShrinkingCondB`.

## Formalization Notes

- In `\label{finite prod}` (`main.tex`, lines 268–270), the
  converse direction asserting that every factor of an $\mathcal{I}$-compact (respectively
  $\mathcal{I}^*$-compact) finite product is $\mathcal{I}$-compact (respectively
  $\mathcal{I}^*$-compact) fails when one of the factors is empty: any product with an empty
  factor is empty and hence vacuously $\mathcal{I}$-compact and $\mathcal{I}^*$-compact
  regardless of the other factors (`erratum_finite_prod_empty_factor_counterexample`: for every
  admissible ideal `I`, `Empty × ℝ` is both `I`-compact and `I`-star compact while `ℝ` is
  neither). Requiring all factors to be nonempty makes coordinate projections surjective and
  restores the bidirectional characterizations `iCompactSpace_prod_iff`,
  `iCompactSpace_pi_finite_iff`, `iStarCompactSpace_prod_iff`, and
  `iStarCompactSpace_pi_finite_iff`, while the forward product theorems hold unconditionally.
-/

public section

namespace Papers.arxiv_2107_00050

open Filter Set Topology

/-! ### Private ideal, convergence, and compactness helpers -/

private lemma nonempty_of_notMem_ideal {α : Type*} {I : Order.Ideal (Set α)} {M : Set α}
    (hM : M ∉ I) : M.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  apply hM
  rw [← Set.bot_eq_empty]
  exact I.bot_mem

private lemma notMem_of_sdiff_mem {α : Type*} {I : Order.Ideal (Set α)} {A B : Set α}
    (hA : A ∉ I) (hdiff : A \ B ∈ I) : B ∉ I :=
  fun hBI ↦ hA (I.lower (Set.subset_sdiff_union A B) (I.sup_mem hdiff hBI))

private lemma biUnion_finset_mem {α ι : Type*} (I : Order.Ideal (Set α)) (s : Finset ι)
    (f : ι → Set α) (hf : ∀ i ∈ s, f i ∈ I) : (⋃ i ∈ s, f i) ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hempty : (⋃ i ∈ (∅ : Finset ι), f i) = ∅ := by simp
    rw [hempty, ← Set.bot_eq_empty]
    exact I.bot_mem
  | insert a t _ ih =>
    rw [Finset.set_biUnion_insert]
    exact I.sup_mem (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma iUnion_sdiff_mem_of_antitone {I : Order.Ideal (Set ℕ)} {A B : ℕ → Set ℕ}
    (hA : Antitone A) (hBI : ∀ k, B k ∈ I) (hBA : ∀ k, B k ⊆ A k) (i : ℕ) :
    (⋃ k, B k) \ A i ∈ I := by
  refine I.lower ?_ (biUnion_finset_mem I (Finset.range i) B fun j _ ↦ hBI j)
  rintro n ⟨hnU, hnAi⟩
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hnU
  have hki : k < i := by
    by_contra hge
    exact hnAi (hA (not_lt.mp hge) (hBA k hk))
  exact Set.mem_biUnion (Finset.mem_range.mpr hki) hk

private lemma tendsto_atTop_subtype_restrict {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {L M : Set ℕ} (hML : M ⊆ L) (hM : M ∉ I)
    {f : L → X} {ξ : X} (hf : Filter.Tendsto f Filter.atTop (𝓝 ξ)) :
    Filter.Tendsto (fun m : M ↦ f ⟨m.1, hML m.2⟩) Filter.atTop (𝓝 ξ) := by
  have : Nonempty M := (IsAdmissible.nonempty_of_notMem hM).to_subtype
  have hMcof : IsCofinal M := IsAdmissible.isCofinal_of_notMem hM
  refine hf.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_)
  obtain ⟨n, hnM, hbn⟩ := hMcof b.1
  exact ⟨⟨n, hnM⟩, fun _ hc ↦ hbn.trans hc⟩

private lemma eventually_mem_of_iUnion_finite_antitone {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {A B : ℕ → Set ℕ} (hA : Antitone A) (hBfin : ∀ k, (B k).Finite) (hBA : ∀ k, B k ⊆ A k)
    (hU : (⋃ k, B k) ∉ I) (i N : ℕ) :
    ∀ᶠ m : ⋃ k, B k in Filter.atTop, m.1 ∈ A i ∧ N ≤ m.1 := by
  let F : Set ℕ := ⋃ j ∈ Finset.range i, B j
  obtain ⟨N₁, hN₁⟩ :=
    (Set.Finite.biUnion (Finset.finite_toSet _) fun j _ ↦ hBfin j).bddAbove
  obtain ⟨m₀, hm₀, hle₀⟩ := (IsAdmissible.isCofinal_of_notMem hU) (max N (N₁ + 1))
  have : Nonempty (⋃ k, B k) := ⟨m₀, hm₀⟩
  rw [Filter.Eventually, Filter.mem_atTop_sets]
  refine ⟨⟨m₀, hm₀⟩, fun m hm ↦ ?_⟩
  have hmax : max N (N₁ + 1) ≤ m.1 := hle₀.trans hm
  have hm_notF : m.1 ∉ F := fun hmF ↦ by
    have := hN₁ hmF
    have := (le_max_right _ _).trans hmax
    omega
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp m.2
  have hik : i ≤ k := by
    by_contra hlt
    exact hm_notF (Set.mem_biUnion (Finset.mem_range.mpr (not_le.mp hlt)) hk)
  exact ⟨hA hik (hBA k hk), (le_max_left _ _).trans hmax⟩

private lemma tendstoStar_trace_prodMk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {M : Set ℕ} (hM : M ∉ I)
    {f : M → X} {g : M → Y} {ξ₁ : X} {ξ₂ : Y}
    (hf : TendstoStar (I.trace M) f ξ₁) (hg : TendstoStar (I.trace M) g ξ₂) :
    TendstoStar (I.trace M) (fun m ↦ (f m, g m)) (ξ₁, ξ₂) := by
  obtain ⟨K₁, hK₁M, hdiff₁, hlim₁⟩ := (tendstoStar_trace_iff hM).mp hf
  obtain ⟨K₂, hK₂M, hdiff₂, hlim₂⟩ := (tendstoStar_trace_iff hM).mp hg
  let K : Set ℕ := K₁ ∩ K₂
  have hKM : K ⊆ M := Set.inter_subset_left.trans hK₁M
  have hdiff : M \ K ∈ I := by
    refine I.lower ?_ (I.sup_mem hdiff₁ hdiff₂)
    rintro n ⟨hnM, hnK⟩
    by_cases hn₁ : n ∈ K₁
    · exact Or.inr ⟨hnM, fun hn₂ ↦ hnK ⟨hn₁, hn₂⟩⟩
    · exact Or.inl ⟨hnM, hn₁⟩
  have hKnot : K ∉ I := notMem_of_sdiff_mem hM hdiff
  have hlim₁' := tendsto_atTop_subtype_restrict Set.inter_subset_left hKnot hlim₁
  have hlim₂' := tendsto_atTop_subtype_restrict Set.inter_subset_right hKnot hlim₂
  exact (tendstoStar_trace_iff hM).mpr ⟨K, hKM, hdiff, hlim₁'.prodMk_nhds hlim₂'⟩

private lemma iCompactSpace_of_surjective {I : Order.Ideal (Set ℕ)} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    (hsurj : Function.Surjective f) (hX : ICompactSpace I X) : ICompactSpace I Y := by
  rw [iCompactSpace_iff] at hX ⊢
  intro K hK y
  choose x hx using fun k ↦ hsurj (y k)
  obtain ⟨M, hMK, hM, ξ, hlim⟩ := hX K hK x
  have hcomp : (fun m : M ↦ y ⟨m.1, hMK m.2⟩) = f ∘ fun m : M ↦ x ⟨m.1, hMK m.2⟩ :=
    funext fun m ↦ (hx ⟨m.1, hMK m.2⟩).symm
  exact ⟨M, hMK, hM, f ξ, hcomp ▸ (hf.tendsto ξ).comp hlim⟩

private lemma iStarCompactSpace_of_surjective {I : Order.Ideal (Set ℕ)} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    (hsurj : Function.Surjective f) (hX : IStarCompactSpace I X) :
    IStarCompactSpace I Y := by
  rw [iStarCompactSpace_iff] at hX ⊢
  intro K hK y
  choose x hx using fun k ↦ hsurj (y k)
  obtain ⟨M, hMK, hM, ξ, hlim⟩ := hX K hK x
  have hcomp : (fun m : M ↦ y ⟨m.1, hMK m.2⟩) = f ∘ fun m : M ↦ x ⟨m.1, hMK m.2⟩ :=
    funext fun m ↦ (hx ⟨m.1, hMK m.2⟩).symm
  exact ⟨M, hMK, hM, f ξ, hcomp ▸ hlim.comp_continuous hf⟩

private lemma iCompactSpace_of_pi {I : Order.Ideal (Set ℕ)} {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [hne : ∀ i, Nonempty (X i)]
    (h : ICompactSpace I (∀ i, X i)) (i : ι) : ICompactSpace I (X i) := by
  classical
  let x₀ : ∀ j, X j := fun j ↦ (hne j).some
  exact iCompactSpace_of_surjective (continuous_apply i)
    (fun y ↦ ⟨Function.update x₀ i y, Function.update_self i y x₀⟩) h

private lemma iStarCompactSpace_of_pi {I : Order.Ideal (Set ℕ)} {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [hne : ∀ i, Nonempty (X i)]
    (h : IStarCompactSpace I (∀ i, X i)) (i : ι) : IStarCompactSpace I (X i) := by
  classical
  let x₀ : ∀ j, X j := fun j ↦ (hne j).some
  exact iStarCompactSpace_of_surjective (continuous_apply i)
    (fun y ↦ ⟨Function.update x₀ i y, Function.update_self i y x₀⟩) h

private lemma iCompactSpace_of_iStarCompactSpace {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [TopologicalSpace X] (hX : IStarCompactSpace I X) : ICompactSpace I X := by
  rw [iStarCompactSpace_iff] at hX
  rw [iCompactSpace_iff]
  intro K hK x
  obtain ⟨M, hMK, hM, ξ, hlim⟩ := hX K hK x
  exact ⟨M, hMK, hM, ξ, hlim.tendsto_toFilter_trace hM⟩

private lemma seqCompactSpace_of_iCompactSpace {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (hX : ICompactSpace I X) : SeqCompactSpace X := by
  refine ⟨fun x _ ↦ ?_⟩
  obtain ⟨M, _, hM, ξ, hlim⟩ :=
    (iCompactSpace_iff.mp hX) Set.univ IsAdmissible.isProper.top_notMem (fun k ↦ x k.1)
  have : (I.trace M).toFilter.NeBot := (IsAdmissible.trace_of_notMem hM).neBot_toFilter
  have hF_neBot : (Filter.map Subtype.val (I.trace M).toFilter).NeBot := Filter.map_neBot
  have hF_le : Filter.map Subtype.val (I.trace M).toFilter ≤ Filter.atTop := by
    rw [Order.Ideal.toFilter_trace]
    exact Filter.map_comap_le.trans
      (Order.Ideal.isDAdmissible_iff_toFilter_le_atTop.mp IsAdmissible.isDAdmissible)
  have hmap_nhds : Filter.map x (Filter.map Subtype.val (I.trace M).toFilter) ≤ 𝓝 ξ := by
    rw [Filter.map_map]
    exact hlim
  have hcl : MapClusterPt ξ Filter.atTop x :=
    Filter.neBot_of_le (le_inf hmap_nhds (Filter.map_mono hF_le))
  exact ⟨ξ, trivial, hcl.tendsto_subseq⟩

/-! ### Finite products of $\mathcal{I}$-compact and $\mathcal{I}^*$-compact spaces -/

section FiniteProductsICompact

variable {I : Order.Ideal (Set ℕ)}

/-- The product `X × Y` of two `I`-compact topological spaces is `I`-compact for any order ideal
`I` on `Set ℕ`. -/
theorem ICompactSpace.prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : ICompactSpace I X) (hY : ICompactSpace I Y) : ICompactSpace I (X × Y) := by
  rw [iCompactSpace_iff] at hX hY ⊢
  intro K hK z
  obtain ⟨M₁, hM₁K, hM₁, ξ₁, hlim₁⟩ := hX K hK fun k ↦ (z k).1
  obtain ⟨M₂, hM₂M₁, hM₂, ξ₂, hlim₂⟩ := hY M₁ hM₁ fun m ↦ (z ⟨m.1, hM₁K m.2⟩).2
  exact ⟨M₂, hM₂M₁.trans hM₁K, hM₂, (ξ₁, ξ₂),
    (tendsto_trace_restrict hM₂M₁ hlim₁).prodMk_nhds hlim₂⟩

/-- A finite indexed product `∀ i, X i` of `I`-compact topological spaces is `I`-compact for any
order ideal `I` on `Set ℕ`. -/
theorem ICompactSpace.pi_finite {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] (hX : ∀ i, ICompactSpace I (X i)) :
    ICompactSpace I (∀ i, X i) := by
  by_cases hne : ∀ i, Nonempty (X i)
  · rw [iCompactSpace_iff]
    intro K hK z
    cases nonempty_fintype ι
    classical
    let x₀ : ∀ i, X i := fun i ↦ (hne i).some
    suffices ∀ s : Finset ι, ∃ M : Set ℕ, ∃ hMK : M ⊆ K, M ∉ I ∧ ∃ ξ : ∀ i, X i,
        ∀ i ∈ s, Filter.Tendsto (fun m : M ↦ z ⟨m.1, hMK m.2⟩ i)
          (I.trace M).toFilter (𝓝 (ξ i)) by
      obtain ⟨M, hMK, hM, ξ, hlim⟩ := this Finset.univ
      exact ⟨M, hMK, hM, ξ, tendsto_pi_nhds.mpr fun i ↦ hlim i (Finset.mem_univ i)⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨K, Subset.rfl, hK, x₀, by simp⟩
    | insert a t hat ih =>
      obtain ⟨M₁, hM₁K, hM₁, ξ₁, hlim₁⟩ := ih
      obtain ⟨M₂, hM₂M₁, hM₂, ξa, hlima⟩ :=
        (iCompactSpace_iff.mp (hX a)) M₁ hM₁ fun m ↦ z ⟨m.1, hM₁K m.2⟩ a
      refine ⟨M₂, hM₂M₁.trans hM₁K, hM₂, Function.update ξ₁ a ξa, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hit
      · simpa only [Function.update_self] using hlima
      · have hne_ia : i ≠ a := fun h ↦ hat (h ▸ hit)
        simpa only [Function.update_of_ne hne_ia] using
          tendsto_trace_restrict hM₂M₁ (hlim₁ i hit)
  · push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    have : IsEmpty (∀ i, X i) := ⟨fun f ↦ hi₀.false (f i₀)⟩
    exact iCompactSpace_of_isEmpty

/-- A binary product `X × Y` of nonempty topological spaces is `I`-compact if and only if both
`X` and `Y` are `I`-compact. -/
theorem iCompactSpace_prod_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [Nonempty Y] :
    ICompactSpace I (X × Y) ↔ ICompactSpace I X ∧ ICompactSpace I Y :=
  ⟨fun h ↦ ⟨iCompactSpace_of_surjective continuous_fst Prod.fst_surjective h,
    iCompactSpace_of_surjective continuous_snd Prod.snd_surjective h⟩,
   fun ⟨hX, hY⟩ ↦ hX.prod hY⟩

/-- A finite product `∀ i, X i` of nonempty topological spaces is `I`-compact if and only if every
factor `X i` is `I`-compact. -/
theorem iCompactSpace_pi_finite_iff {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, Nonempty (X i)] :
    ICompactSpace I (∀ i, X i) ↔ ∀ i, ICompactSpace I (X i) :=
  ⟨iCompactSpace_of_pi, ICompactSpace.pi_finite⟩

end FiniteProductsICompact

section FiniteProductsIStarCompact

variable {I : Order.Ideal (Set ℕ)} [IsAdmissible I]

/-- For an admissible ideal `I` on `ℕ`, the product `X × Y` of two `I`-star compact topological
spaces is `I`-star compact. -/
theorem IStarCompactSpace.prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IStarCompactSpace I X) (hY : IStarCompactSpace I Y) :
    IStarCompactSpace I (X × Y) := by
  rw [iStarCompactSpace_iff] at hX hY ⊢
  intro K hK z
  obtain ⟨M₁, hM₁K, hM₁, ξ₁, hlim₁⟩ := hX K hK fun k ↦ (z k).1
  obtain ⟨M₂, hM₂M₁, hM₂, ξ₂, hlim₂⟩ := hY M₁ hM₁ fun m ↦ (z ⟨m.1, hM₁K m.2⟩).2
  exact ⟨M₂, hM₂M₁.trans hM₁K, hM₂, (ξ₁, ξ₂),
    tendstoStar_trace_prodMk hM₂ (hlim₁.trace_restrict hM₂M₁ hM₂) hlim₂⟩

/-- For an admissible ideal `I` on `ℕ`, any finite indexed product `∀ i, X i` of `I`-star
compact topological spaces is `I`-star compact. -/
theorem IStarCompactSpace.pi_finite {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] (hX : ∀ i, IStarCompactSpace I (X i)) :
    IStarCompactSpace I (∀ i, X i) := by
  by_cases hne : ∀ i, Nonempty (X i)
  · rw [iStarCompactSpace_iff]
    intro K hK z
    cases nonempty_fintype ι
    classical
    let x₀ : ∀ i, X i := fun i ↦ (hne i).some
    suffices ∀ s : Finset ι, ∃ M : Set ℕ, ∃ hMK : M ⊆ K, M ∉ I ∧ ∃ ξ : ∀ i, X i,
        ∀ i ∈ s, Filter.Tendsto (fun m : M ↦ z ⟨m.1, hMK m.2⟩ i)
          Filter.atTop (𝓝 (ξ i)) by
      obtain ⟨M, hMK, hM, ξ, hlim⟩ := this Finset.univ
      refine ⟨M, hMK, hM, ξ, TendstoStar.of_tendsto_atTop_trace hM ?_⟩
      exact tendsto_pi_nhds.mpr fun i ↦ hlim i (Finset.mem_univ i)
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨K, Subset.rfl, hK, x₀, by simp⟩
    | insert a t hat ih =>
      obtain ⟨M₁, hM₁K, hM₁, ξ₁, hlim₁⟩ := ih
      obtain ⟨M', hM'M₁, hM', ξa, hstar⟩ :=
        (iStarCompactSpace_iff.mp (hX a)) M₁ hM₁ fun m ↦ z ⟨m.1, hM₁K m.2⟩ a
      obtain ⟨M₂, hM₂M', hdiff, hlima⟩ := (tendstoStar_trace_iff hM').mp hstar
      have hM₂ : M₂ ∉ I := notMem_of_sdiff_mem hM' hdiff
      have hM₂M₁ : M₂ ⊆ M₁ := hM₂M'.trans hM'M₁
      refine ⟨M₂, hM₂M₁.trans hM₁K, hM₂, Function.update ξ₁ a ξa, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hit
      · simpa only [Function.update_self] using hlima
      · have hne_ia : i ≠ a := fun h ↦ hat (h ▸ hit)
        simpa only [Function.update_of_ne hne_ia] using
          tendsto_atTop_subtype_restrict hM₂M₁ hM₂ (hlim₁ i hit)
  · push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    have : IsEmpty (∀ i, X i) := ⟨fun f ↦ hi₀.false (f i₀)⟩
    exact iStarCompactSpace_of_isEmpty

/-- For an admissible ideal `I` on `ℕ`, a binary product `X × Y` of nonempty topological spaces is
`I`-star compact if and only if both `X` and `Y` are `I`-star compact. -/
theorem iStarCompactSpace_prod_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [Nonempty Y] :
    IStarCompactSpace I (X × Y) ↔ IStarCompactSpace I X ∧ IStarCompactSpace I Y :=
  ⟨fun h ↦ ⟨iStarCompactSpace_of_surjective continuous_fst Prod.fst_surjective h,
    iStarCompactSpace_of_surjective continuous_snd Prod.snd_surjective h⟩,
   fun ⟨hX, hY⟩ ↦ hX.prod hY⟩

/-- For an admissible ideal `I` on `ℕ`, a finite product `∀ i, X i` of nonempty topological
spaces is `I`-star compact if and only if every factor `X i` is `I`-star compact. -/
theorem iStarCompactSpace_pi_finite_iff {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, Nonempty (X i)] :
    IStarCompactSpace I (∀ i, X i) ↔ ∀ i, IStarCompactSpace I (X i) :=
  ⟨iStarCompactSpace_of_pi, IStarCompactSpace.pi_finite⟩

end FiniteProductsIStarCompact

/-- Counterexample showing that the converse of the finite product theorem fails when a factor is
empty: for every admissible ideal `I` on `ℕ`, `Empty × ℝ` is vacuously `I`-compact and `I`-star
compact even though the factor `ℝ` is neither `I`-compact nor `I`-star compact. -/
theorem erratum_finite_prod_empty_factor_counterexample (I : Order.Ideal (Set ℕ))
    [IsAdmissible I] :
    ICompactSpace I (Empty × ℝ) ∧ ¬ ICompactSpace I ℝ ∧
      IStarCompactSpace I (Empty × ℝ) ∧ ¬ IStarCompactSpace I ℝ := by
  have hnot_icompact : ¬ ICompactSpace I ℝ := fun hR ↦ by
    have hcomp : CompactSpace ℝ :=
      compactSpace_iff_seqCompactSpace.mpr (seqCompactSpace_of_iCompactSpace hR)
    obtain ⟨C, hC⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp Metric.isBounded_of_compactSpace
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hmem : (n : ℝ) ∈ Metric.closedBall (0 : ℝ) C := hC (Set.mem_univ (n : ℝ))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
      abs_of_nonneg (Nat.cast_nonneg n)] at hmem
    exact hn.not_ge hmem
  exact ⟨iCompactSpace_of_isEmpty, hnot_icompact, iStarCompactSpace_of_isEmpty,
    fun hR ↦ hnot_icompact (iCompactSpace_of_iStarCompactSpace hR)⟩

/-! ### Countable products of $\mathcal{I}$-compact spaces under shrinking conditions -/

private noncomputable def diagNextICompact {I : Order.Ideal (Set ℕ)} {Y : Type*}
    [TopologicalSpace Y] {K : Set ℕ} (hY : ICompactSpace I Y) (f : K → Y) (S : Set ℕ)
    (hSK : S ⊆ K) (hS : S ∉ I) :
    {p : Set ℕ × Y // ∃ hsub : p.1 ⊆ S, p.1 ∉ I ∧
      Filter.Tendsto (fun m : p.1 ↦ f ⟨m.1, hSK (hsub m.2)⟩)
        (I.trace p.1).toFilter (𝓝 p.2)} := by
  have hex := (iCompactSpace_iff.mp hY) S hS fun m ↦ f ⟨m.1, hSK m.2⟩
  exact ⟨(hex.choose, hex.choose_spec.choose_spec.2.choose), hex.choose_spec.choose,
    hex.choose_spec.choose_spec.1, hex.choose_spec.choose_spec.2.choose_spec⟩

section CountableProductsICompact

variable {I : Order.Ideal (Set ℕ)}

/-- If `I : Order.Ideal (Set ℕ)` satisfies shrinking condition (B), then the countable product
`∀ i : ℕ, X i` of `I`-compact topological spaces is `I`-compact. -/
theorem ICompactSpace.pi_nat_of_hasShrinkingCondB {X : ℕ → Type*}
    [∀ i, TopologicalSpace (X i)] (hB : HasShrinkingCondB I)
    (hX : ∀ i : ℕ, ICompactSpace I (X i)) : ICompactSpace I (∀ i : ℕ, X i) := by
  by_cases hne : ∀ i : ℕ, Nonempty (X i)
  · rw [iCompactSpace_iff]
    intro K hK z
    let step : ∀ i : ℕ, {p : Set ℕ × X i // ∃ hSK : p.1 ⊆ K, p.1 ∉ I ∧
        Filter.Tendsto (fun m : p.1 ↦ z ⟨m.1, hSK m.2⟩ i)
          (I.trace p.1).toFilter (𝓝 p.2)} :=
      Nat.rec
        (by
          let d := diagNextICompact (hX 0) (fun k ↦ z k 0) K Subset.rfl hK
          exact ⟨d.1, d.2.choose, d.2.choose_spec.1, d.2.choose_spec.2⟩)
        (fun i prev ↦ by
          let d := diagNextICompact (hX (i + 1)) (fun k ↦ z k (i + 1)) prev.1.1 prev.2.choose
            prev.2.choose_spec.1
          exact ⟨d.1, d.2.choose.trans prev.2.choose, d.2.choose_spec.1, d.2.choose_spec.2⟩)
    let A : ℕ → Set ℕ := fun i ↦ (step i).1.1
    let ξ : ∀ i : ℕ, X i := fun i ↦ (step i).1.2
    have hA_anti : Antitone A := antitone_nat_of_succ_le fun i ↦
      (diagNextICompact (hX (i + 1)) (fun k ↦ z k (i + 1)) (step i).1.1 (step i).2.choose
        (step i).2.choose_spec.1).2.choose
    have hAK : ∀ i, A i ⊆ K := fun i ↦ (step i).2.choose
    obtain ⟨B, hB_spec, hM_notMem⟩ :=
      (hasShrinkingCondB_iff.mp hB) A fun i ↦ (step i).2.choose_spec.1
    let M : Set ℕ := ⋃ i, B i
    have hMK : M ⊆ K := Set.iUnion_subset fun i ↦ (hB_spec i).2.trans (hAK i)
    refine ⟨M, hMK, hM_notMem, ξ, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
    refine Order.Ideal.tendsto_toFilter_iff.mpr fun U hU ↦ Order.Ideal.mem_trace_iff.mpr ?_
    have hdiff_mem : M \ A i ∈ I :=
      iUnion_sdiff_mem_of_antitone hA_anti (fun k ↦ (hB_spec k).1) (fun k ↦ (hB_spec k).2) i
    have hAi_exc : Subtype.val '' {a : A i | z ⟨a.1, hAK i a.2⟩ i ∉ U} ∈ I :=
      Order.Ideal.mem_trace_iff.mp
        (Order.Ideal.tendsto_toFilter_iff.mp (step i).2.choose_spec.2 U hU)
    refine I.lower ?_ (I.sup_mem hdiff_mem hAi_exc)
    rintro _ ⟨m, hmU, rfl⟩
    exact (em (m.1 ∈ A i)).elim (fun h ↦ Or.inr ⟨⟨m.1, h⟩, hmU, rfl⟩)
      fun h ↦ Or.inl ⟨m.2, h⟩
  · push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    have : IsEmpty (∀ i, X i) := ⟨fun f ↦ hi₀.false (f i₀)⟩
    exact iCompactSpace_of_isEmpty

/-- If `I : Order.Ideal (Set ℕ)` satisfies shrinking condition (B), then any countable indexed
product `∀ i : ι, Y i` of `I`-compact topological spaces is `I`-compact. -/
theorem ICompactSpace.pi_countable_of_hasShrinkingCondB {ι : Type*} [Countable ι]
    {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)] (hB : HasShrinkingCondB I)
    (hY : ∀ i : ι, ICompactSpace I (Y i)) : ICompactSpace I (∀ i : ι, Y i) := by
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  have hnat : ICompactSpace I (∀ (n : ℕ) (j : {i : ι // f i = n}), Y j.1) := by
    refine ICompactSpace.pi_nat_of_hasShrinkingCondB hB fun n ↦ ?_
    have : Subsingleton {i : ι // f i = n} :=
      ⟨fun a b ↦ Subtype.ext (hf (a.2.trans b.2.symm))⟩
    have : Finite {i : ι // f i = n} := Finite.of_subsingleton
    exact ICompactSpace.pi_finite fun j ↦ hY j.1
  let proj : (∀ (n : ℕ) (j : {i : ι // f i = n}), Y j.1) → ∀ i : ι, Y i :=
    fun g i ↦ g (f i) ⟨i, rfl⟩
  have hcont : Continuous proj := continuous_pi fun i ↦
    (continuous_apply (⟨i, rfl⟩ : {k : ι // f k = f i})).comp (continuous_apply (f i))
  exact iCompactSpace_of_surjective hcont (fun y ↦ ⟨fun _ j ↦ y j.1, rfl⟩) hnat

/-- If `I : Order.Ideal (Set ℕ)` satisfies shrinking condition (A), then the countable product
`∀ i : ℕ, X i` of `I`-compact topological spaces is `I`-compact. -/
theorem ICompactSpace.pi_nat_of_hasShrinkingCondA {X : ℕ → Type*}
    [∀ i, TopologicalSpace (X i)] (hA : HasShrinkingCondA I)
    (hX : ∀ i : ℕ, ICompactSpace I (X i)) : ICompactSpace I (∀ i : ℕ, X i) :=
  ICompactSpace.pi_nat_of_hasShrinkingCondB hA.hasShrinkingCondB hX

/-- If `I : Order.Ideal (Set ℕ)` satisfies shrinking condition (A), then any countable indexed
product `∀ i : ι, Y i` of `I`-compact topological spaces is `I`-compact. -/
theorem ICompactSpace.pi_countable_of_hasShrinkingCondA {ι : Type*} [Countable ι]
    {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)] (hA : HasShrinkingCondA I)
    (hY : ∀ i : ι, ICompactSpace I (Y i)) : ICompactSpace I (∀ i : ι, Y i) :=
  ICompactSpace.pi_countable_of_hasShrinkingCondB hA.hasShrinkingCondB hY

/-- Under shrinking condition (B), a countable product `∀ i : ℕ, X i` of nonempty topological
spaces is `I`-compact if and only if every factor `X i` is `I`-compact. -/
theorem iCompactSpace_pi_nat_iff_of_hasShrinkingCondB {X : ℕ → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, Nonempty (X i)] (hB : HasShrinkingCondB I) :
    ICompactSpace I (∀ i : ℕ, X i) ↔ ∀ i : ℕ, ICompactSpace I (X i) :=
  ⟨iCompactSpace_of_pi, ICompactSpace.pi_nat_of_hasShrinkingCondB hB⟩

end CountableProductsICompact

/-! ### Countable products of $\mathcal{I}^*$-compact spaces under shrinking condition (A) -/

private noncomputable def diagNextIStarCompact {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {Y : Type*} [TopologicalSpace Y] {K : Set ℕ} (hY : IStarCompactSpace I Y) (f : K → Y)
    (S : Set ℕ) (hSK : S ⊆ K) (hS : S ∉ I) :
    {p : Set ℕ × Y // ∃ hsub : p.1 ⊆ S, p.1 ∉ I ∧
      Filter.Tendsto (fun m : p.1 ↦ f ⟨m.1, hSK (hsub m.2)⟩) Filter.atTop (𝓝 p.2)} := by
  have hex := (iStarCompactSpace_iff.mp hY) S hS fun m ↦ f ⟨m.1, hSK m.2⟩
  have hM' : hex.choose ∉ I := hex.choose_spec.choose_spec.1
  have hex₂ := (tendstoStar_trace_iff hM').mp hex.choose_spec.choose_spec.2.choose_spec
  exact ⟨(hex₂.choose, hex.choose_spec.choose_spec.2.choose),
    hex₂.choose_spec.choose.trans hex.choose_spec.choose,
    notMem_of_sdiff_mem hM' hex₂.choose_spec.choose_spec.1, hex₂.choose_spec.choose_spec.2⟩

section CountableProductsIStarCompact

variable {I : Order.Ideal (Set ℕ)} [IsAdmissible I]

/-- For an admissible ideal `I` on `ℕ` satisfying shrinking condition (A), the countable product
`∀ i : ℕ, X i` of `I`-star compact topological spaces is `I`-star compact. -/
theorem IStarCompactSpace.pi_nat_of_hasShrinkingCondA {X : ℕ → Type*}
    [∀ i, TopologicalSpace (X i)] (hA : HasShrinkingCondA I)
    (hX : ∀ i : ℕ, IStarCompactSpace I (X i)) : IStarCompactSpace I (∀ i : ℕ, X i) := by
  by_cases hne : ∀ i : ℕ, Nonempty (X i)
  · rw [iStarCompactSpace_iff]
    intro K hK z
    let step : ∀ i : ℕ, {p : Set ℕ × X i // ∃ hSK : p.1 ⊆ K, p.1 ∉ I ∧
        Filter.Tendsto (fun m : p.1 ↦ z ⟨m.1, hSK m.2⟩ i) Filter.atTop (𝓝 p.2)} :=
      Nat.rec
        (by
          let d := diagNextIStarCompact (hX 0) (fun k ↦ z k 0) K Subset.rfl hK
          exact ⟨d.1, d.2.choose, d.2.choose_spec.1, d.2.choose_spec.2⟩)
        (fun i prev ↦ by
          let d := diagNextIStarCompact (hX (i + 1)) (fun k ↦ z k (i + 1)) prev.1.1 prev.2.choose
            prev.2.choose_spec.1
          exact ⟨d.1, d.2.choose.trans prev.2.choose, d.2.choose_spec.1, d.2.choose_spec.2⟩)
    let A : ℕ → Set ℕ := fun i ↦ (step i).1.1
    let ξ : ∀ i : ℕ, X i := fun i ↦ (step i).1.2
    have hA_anti : Antitone A := antitone_nat_of_succ_le fun i ↦
      (diagNextIStarCompact (hX (i + 1)) (fun k ↦ z k (i + 1)) (step i).1.1 (step i).2.choose
        (step i).2.choose_spec.1).2.choose
    have hAK : ∀ i, A i ⊆ K := fun i ↦ (step i).2.choose
    have hA_notMem : ∀ i, A i ∉ I := fun i ↦ (step i).2.choose_spec.1
    obtain ⟨B, hB_spec, hM_notMem⟩ := (hasShrinkingCondA_iff.mp hA) A hA_notMem
    let M : Set ℕ := ⋃ i, B i
    have hMK : M ⊆ K := Set.iUnion_subset fun i ↦ (hB_spec i).2.2.trans (hAK i)
    refine ⟨M, hMK, hM_notMem, ξ, TendstoStar.of_tendsto_atTop_trace hM_notMem ?_⟩
    refine tendsto_pi_nhds.mpr fun i U hU ↦ ?_
    have hevA : {a : A i | z ⟨a.1, hAK i a.2⟩ i ∈ U} ∈ (Filter.atTop : Filter (A i)) :=
      (step i).2.choose_spec.2 hU
    have : Nonempty (A i) := (IsAdmissible.nonempty_of_notMem (hA_notMem i)).to_subtype
    obtain ⟨a₀, ha₀⟩ := Filter.mem_atTop_sets.mp hevA
    exact (eventually_mem_of_iUnion_finite_antitone hA_anti (fun k ↦ (hB_spec k).2.1)
      (fun k ↦ (hB_spec k).2.2) hM_notMem i a₀.1).mono fun m ⟨hmAi, ha₀m⟩ ↦
        ha₀ ⟨m.1, hmAi⟩ ha₀m
  · push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    have : IsEmpty (∀ i, X i) := ⟨fun f ↦ hi₀.false (f i₀)⟩
    exact iStarCompactSpace_of_isEmpty

/-- For an admissible ideal `I` on `ℕ` satisfying shrinking condition (A), any countable
indexed product `∀ i : ι, Y i` of `I`-star compact topological spaces is `I`-star compact. -/
theorem IStarCompactSpace.pi_countable_of_hasShrinkingCondA {ι : Type*} [Countable ι]
    {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)] (hA : HasShrinkingCondA I)
    (hY : ∀ i : ι, IStarCompactSpace I (Y i)) : IStarCompactSpace I (∀ i : ι, Y i) := by
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  have hnat : IStarCompactSpace I (∀ (n : ℕ) (j : {i : ι // f i = n}), Y j.1) := by
    refine IStarCompactSpace.pi_nat_of_hasShrinkingCondA hA fun n ↦ ?_
    have : Subsingleton {i : ι // f i = n} :=
      ⟨fun a b ↦ Subtype.ext (hf (a.2.trans b.2.symm))⟩
    have : Finite {i : ι // f i = n} := Finite.of_subsingleton
    exact IStarCompactSpace.pi_finite fun j ↦ hY j.1
  let proj : (∀ (n : ℕ) (j : {i : ι // f i = n}), Y j.1) → ∀ i : ι, Y i :=
    fun g i ↦ g (f i) ⟨i, rfl⟩
  have hcont : Continuous proj := continuous_pi fun i ↦
    (continuous_apply (⟨i, rfl⟩ : {k : ι // f k = f i})).comp (continuous_apply (f i))
  exact iStarCompactSpace_of_surjective hcont (fun y ↦ ⟨fun _ j ↦ y j.1, rfl⟩) hnat

/-- For an admissible ideal `I` on `ℕ` satisfying shrinking condition (A), a countable product
`∀ i : ℕ, X i` of nonempty topological spaces is `I`-star compact if and only if every factor
`X i` is `I`-star compact. -/
theorem iStarCompactSpace_pi_nat_iff_of_hasShrinkingCondA {X : ℕ → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, Nonempty (X i)] (hA : HasShrinkingCondA I) :
    IStarCompactSpace I (∀ i : ℕ, X i) ↔ ∀ i : ℕ, IStarCompactSpace I (X i) :=
  ⟨iStarCompactSpace_of_pi, IStarCompactSpace.pi_nat_of_hasShrinkingCondA hA⟩

end CountableProductsIStarCompact

/-! ### Shrinking conditions in first-countable and metric spaces -/

section FirstCountableShrinking

variable {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {X : Type*} [TopologicalSpace X]
  [FirstCountableTopology X]

/-- For an admissible ideal `I` on `ℕ` satisfying shrinking condition (A), every first-countable
`I`-compact space is `I`-star compact. -/
theorem ICompactSpace.iStarCompactSpace_of_hasShrinkingCondA (hA : HasShrinkingCondA I)
    (hX : ICompactSpace I X) : IStarCompactSpace I X := by
  rw [iStarCompactSpace_iff]
  intro K hK x
  obtain ⟨M, hMK, hM, ξ, hlim⟩ := (iCompactSpace_iff.mp hX) K hK x
  obtain ⟨V, hV_anti, hV_nhds⟩ := (𝓝 ξ).exists_antitone_seq
  let D : ℕ → Set ℕ := fun k ↦ Subtype.val '' {m : M | x ⟨m.1, hMK m.2⟩ ∈ V k}
  have hDM : ∀ k, D k ⊆ M := fun k ↦ Subtype.coe_image_subset M _
  have hD_anti : Antitone D := fun _ _ hjk _ ⟨m, hm, hmval⟩ ↦ ⟨m, hV_anti hjk hm, hmval⟩
  have hD_notMem : ∀ k, D k ∉ I := fun k hkI ↦ by
    have hexc : Subtype.val '' {m : M | x ⟨m.1, hMK m.2⟩ ∉ V k} ∈ I :=
      Order.Ideal.mem_trace_iff.mp
        (Order.Ideal.tendsto_toFilter_iff.mp hlim (V k) (hV_nhds.mpr ⟨k, Subset.rfl⟩))
    refine hM (I.lower (fun n hnM ↦ ?_) (I.sup_mem hkI hexc))
    exact (em (x ⟨n, hMK hnM⟩ ∈ V k)).elim (fun h ↦ Or.inl ⟨⟨n, hnM⟩, h, rfl⟩)
      fun h ↦ Or.inr ⟨⟨n, hnM⟩, h, rfl⟩
  obtain ⟨B, hB_spec, hL_notMem⟩ := (hasShrinkingCondA_iff.mp hA) D hD_notMem
  let L : Set ℕ := ⋃ k, B k
  have hLM : L ⊆ M := Set.iUnion_subset fun k ↦ (hB_spec k).2.2.trans (hDM k)
  have hLK : L ⊆ K := hLM.trans hMK
  refine ⟨L, hLK, hL_notMem, ξ, TendstoStar.of_tendsto_atTop_trace hL_notMem ?_⟩
  intro U hU
  obtain ⟨p, hpU⟩ := hV_nhds.mp hU
  refine (eventually_mem_of_iUnion_finite_antitone hD_anti (fun k ↦ (hB_spec k).2.1)
    (fun k ↦ (hB_spec k).2.2) hL_notMem p 0).mono fun l ⟨⟨m, hmVp, hml⟩, _⟩ ↦ ?_
  change x ⟨l.1, hLK l.2⟩ ∈ U
  have hkeq : (⟨m.1, hMK m.2⟩ : K) = ⟨l.1, hLK l.2⟩ := Subtype.ext hml
  exact hpU (hkeq ▸ hmVp)

/-- For an admissible ideal `I` on `ℕ` satisfying shrinking condition (A), `I`-compactness and
`I`-star compactness are equivalent in any first-countable topological space. -/
theorem iCompactSpace_iff_iStarCompactSpace_of_hasShrinkingCondA (hA : HasShrinkingCondA I) :
    ICompactSpace I X ↔ IStarCompactSpace I X :=
  ⟨fun hX ↦ hX.iStarCompactSpace_of_hasShrinkingCondA hA, iCompactSpace_of_iStarCompactSpace⟩

end FirstCountableShrinking

private noncomputable def metricShrinkStep {I : Order.Ideal (Set ℕ)} {X : Type*} [MetricSpace X]
    [CompactSpace X] {M : Set ℕ} (x : M → X) (V : Set X) (hV_closed : IsClosed V) (A : Set ℕ)
    (hAM : A ⊆ M) (hA : A ∉ I) (hxV : ∀ a : A, x ⟨a.1, hAM a.2⟩ ∈ V) (r : ℝ) (hr : 0 < r) :
    {p : Set X × Set ℕ // p.1 ⊆ V ∧ IsClosed p.1 ∧ Metric.diam p.1 ≤ 2 * r ∧
      ∃ hsub : p.2 ⊆ A, p.2 ∉ I ∧ ∀ a : p.2, x ⟨a.1, hAM (hsub a.2)⟩ ∈ p.1} := by
  have hcover : V ⊆ ⋃ y : X, Metric.ball y r := fun y _ ↦
    Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self hr⟩
  have hfin := hV_closed.isCompact.elim_finite_subcover (fun y : X ↦ Metric.ball y r)
    (fun _ ↦ Metric.isOpen_ball) hcover
  let P : X → Set ℕ := fun y ↦ Subtype.val '' {a : A | x ⟨a.1, hAM a.2⟩ ∈ Metric.closedBall y r}
  have hA_sub : A ⊆ ⋃ y ∈ hfin.choose, P y := fun n hnA ↦ by
    obtain ⟨y, hys, hyball⟩ := Set.mem_iUnion₂.mp (hfin.choose_spec (hxV ⟨n, hnA⟩))
    exact Set.mem_biUnion hys ⟨⟨n, hnA⟩, Metric.ball_subset_closedBall hyball, rfl⟩
  have hex : ∃ y, P y ∉ I := by
    by_contra hall
    push Not at hall
    exact hA (I.lower hA_sub (biUnion_finset_mem I hfin.choose P fun y _ ↦ hall y))
  have hPA : P hex.choose ⊆ A := Subtype.coe_image_subset A _
  refine ⟨(V ∩ Metric.closedBall hex.choose r, P hex.choose), Set.inter_subset_left,
    hV_closed.inter Metric.isClosed_closedBall,
    Metric.diam_le_of_subset_closedBall hr.le Set.inter_subset_right, hPA, hex.choose_spec,
    fun a ↦ ?_⟩
  obtain ⟨a', ha'ball, ha'eq⟩ := a.2
  have hmeq : (⟨a'.1, hAM a'.2⟩ : M) = ⟨a.1, hAM (hPA a.2)⟩ := Subtype.ext ha'eq
  exact ⟨hxV ⟨a.1, hPA a.2⟩, hmeq ▸ ha'ball⟩

section MetricShrinking

/-- If `I : Order.Ideal (Set ℕ)` satisfies shrinking condition (B), then every compact metric
space is `I`-compact. -/
theorem ICompactSpace.of_compactSpace_metric_of_hasShrinkingCondB {I : Order.Ideal (Set ℕ)}
    {X : Type*} [MetricSpace X] [CompactSpace X] (hB : HasShrinkingCondB I) :
    ICompactSpace I X := by
  rw [iCompactSpace_iff]
  intro M hM x
  have hrad_pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k ↦ by positivity
  let step : ∀ k : ℕ, {p : Set X × Set ℕ // IsClosed p.1 ∧
      Metric.diam p.1 ≤ 2 * (1 / ((k : ℝ) + 1)) ∧ ∃ hAM : p.2 ⊆ M, p.2 ∉ I ∧
        ∀ a : p.2, x ⟨a.1, hAM a.2⟩ ∈ p.1} :=
    Nat.rec
      (by
        let d := metricShrinkStep x Set.univ isClosed_univ M Subset.rfl hM (fun _ ↦ trivial)
          (1 / (((0 : ℕ) : ℝ) + 1)) (hrad_pos 0)
        exact ⟨d.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.choose, d.2.2.2.2.choose_spec.1,
          d.2.2.2.2.choose_spec.2⟩)
      (fun k prev ↦ by
        let d := metricShrinkStep x prev.1.1 prev.2.1 prev.1.2 prev.2.2.2.choose
          prev.2.2.2.choose_spec.1 prev.2.2.2.choose_spec.2 (1 / (((k + 1 : ℕ) : ℝ) + 1))
          (hrad_pos (k + 1))
        exact ⟨d.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.choose.trans prev.2.2.2.choose,
          d.2.2.2.2.choose_spec.1, d.2.2.2.2.choose_spec.2⟩)
  let V : ℕ → Set X := fun k ↦ (step k).1.1
  let A : ℕ → Set ℕ := fun k ↦ (step k).1.2
  have hV_succ : ∀ k, V (k + 1) ⊆ V k := fun k ↦
    (metricShrinkStep x (step k).1.1 (step k).2.1 (step k).1.2 (step k).2.2.2.choose
      (step k).2.2.2.choose_spec.1 (step k).2.2.2.choose_spec.2 (1 / (((k + 1 : ℕ) : ℝ) + 1))
      (hrad_pos (k + 1))).2.1
  have hA_anti : Antitone A := antitone_nat_of_succ_le fun k ↦
    (metricShrinkStep x (step k).1.1 (step k).2.1 (step k).1.2 (step k).2.2.2.choose
      (step k).2.2.2.choose_spec.1 (step k).2.2.2.choose_spec.2 (1 / (((k + 1 : ℕ) : ℝ) + 1))
      (hrad_pos (k + 1))).2.2.2.2.choose
  have hV_closed : ∀ k, IsClosed (V k) := fun k ↦ (step k).2.1
  have hAM : ∀ k, A k ⊆ M := fun k ↦ (step k).2.2.2.choose
  have hA_notMem : ∀ k, A k ∉ I := fun k ↦ (step k).2.2.2.choose_spec.1
  have hxV : ∀ (k : ℕ) (a : A k), x ⟨a.1, hAM k a.2⟩ ∈ V k :=
    fun k ↦ (step k).2.2.2.choose_spec.2
  have hV_ne : ∀ k, (V k).Nonempty := fun k ↦
    let ⟨n, hn⟩ := nonempty_of_notMem_ideal (hA_notMem k); ⟨x ⟨n, hAM k hn⟩, hxV k ⟨n, hn⟩⟩
  obtain ⟨ξ, hξ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed V hV_succ
    hV_ne (hV_closed 0).isCompact hV_closed
  obtain ⟨B, hB_spec, hL_notMem⟩ := (hasShrinkingCondB_iff.mp hB) A hA_notMem
  let L : Set ℕ := ⋃ k, B k
  have hLM : L ⊆ M := Set.iUnion_subset fun k ↦ (hB_spec k).2.trans (hAM k)
  refine ⟨L, hLM, hL_notMem, ξ, Order.Ideal.tendsto_toFilter_iff_ball.mpr fun ε hε ↦ ?_⟩
  rw [Order.Ideal.mem_trace_iff]
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdiam_lt : 2 * (1 / ((k : ℝ) + 1)) < ε := by
    rw [mul_one_div, div_lt_iff₀ hk_pos]
    exact (div_lt_iff₀ hε).mp (hk.trans (lt_add_one (k : ℝ))) |>.trans_eq (mul_comm _ _)
  have hVk_sub : V k ⊆ Metric.ball ξ ε := fun y hy ↦ Metric.mem_ball.mpr <|
    (Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hy
      (Set.mem_iInter.mp hξ k)).trans_lt ((step k).2.2.1.trans_lt hdiam_lt)
  refine I.lower ?_
    (iUnion_sdiff_mem_of_antitone hA_anti (fun j ↦ (hB_spec j).1) (fun j ↦ (hB_spec j).2) k)
  rintro _ ⟨l, hlnot, rfl⟩
  exact ⟨l.2, fun hlAk ↦ hlnot (hVk_sub (hxV k ⟨l.1, hlAk⟩))⟩

/-- For an admissible ideal `I` on `ℕ` satisfying shrinking condition (B), compactness and
`I`-compactness are equivalent in any metric space. -/
theorem compactSpace_iff_iCompactSpace_metric_of_hasShrinkingCondB {I : Order.Ideal (Set ℕ)}
    [IsAdmissible I] {X : Type*} [MetricSpace X] (hB : HasShrinkingCondB I) :
    CompactSpace X ↔ ICompactSpace I X :=
  ⟨fun _ ↦ ICompactSpace.of_compactSpace_metric_of_hasShrinkingCondB hB,
   fun hX ↦ compactSpace_iff_seqCompactSpace.mpr (seqCompactSpace_of_iCompactSpace hX)⟩

end MetricShrinking

end Papers.arxiv_2107_00050
