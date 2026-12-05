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

public import PaperLib.Order.IdealConvergence

import Mathlib.Order.Filter.AtTopBot.Map
import Mathlib.Order.OrderIsoNat

/-!
# Admissible Ideals, $\mathcal{I}^*$-Convergence, and Shrinking Conditions

This module formalizes the ideal-theoretic foundations from Manoranjan Singha and Sima Roy,
*Compactness with ideals* (`arXiv:2107.00050`, `main.tex`),
building on `Order.Ideal.toFilter`, `Order.Ideal.cofinal`, `Order.Ideal.IsDAdmissible`, and
`Order.Ideal.trace` from `PaperLib.Order.IdealConvergence`.

## Main declarations

- **Admissible ideals** (`Papers.arxiv_2107_00050`):
  `IsAdmissible`, `isAdmissible_iff`, `IsAdmissible.isProper`, `IsAdmissible.ne_bot`,
  `IsAdmissible.neBot_toFilter`, `IsAdmissible.finite_mem`, `isAdmissible_nat_iff`,
  `isAdmissible_nat_iff_isDAdmissible`, `IsAdmissible.isDAdmissible`,
  `instIsAdmissibleCofinalNat`, `IsAdmissible.infinite_of_notMem`,
  `IsAdmissible.isCofinal_of_notMem`, `IsAdmissible.nonempty_of_notMem`,
  `IsAdmissible.tendsto_toFilter_of_tendsto_atTop`.
- **Subsequence domains, thin/nonthin sets, and trace ideals**:
  `IsSubseqDomain`, `isSubseqDomain_def`, `isSubseqDomain_iff`,
  `isSubseqDomain_iff_cofinal_in`, `IsThin`, `isThin_def`, `isThin_iff`, `IsNonthin`,
  `isNonthin_def`, `isNonthin_iff`, `not_isThin_iff_isNonthin`, `IsNonthin.isSubseqDomain`,
  `isNontrivial_trace_iff`, `IsAdmissible.trace_of_notMem`, `tendsto_trace_restrict`.
- **$\mathcal{I}^*$-convergence**:
  `TendstoStar`, `tendstoStar_def`, `tendstoStar_nat_iff`, `tendstoStar_trace_iff`,
  `TendstoStar.of_tendsto_atTop_nat`, `TendstoStar.of_tendsto_atTop_trace`,
  `tendstoStar_const_nat`, `tendstoStar_const_trace`, `TendstoStar.tendsto_toFilter_nat`,
  `TendstoStar.tendsto_toFilter_trace`, `TendstoStar.comp_continuous`, `tendstoStar_subtype_rng`,
  `TendstoStar.trace_restrict`.
- **Shrinking conditions (A) and (B)**:
  `HasShrinkingCondA`, `hasShrinkingCondA_def`, `hasShrinkingCondA_iff`, `HasShrinkingCondB`,
  `hasShrinkingCondB_def`, `hasShrinkingCondB_iff`, `HasShrinkingCondA.hasShrinkingCondB`.

## Source correspondence

- `main.tex`:
  - Section 1, lines 82–92 (ideals, nontrivial admissible ideals, $\mathcal{I}$-convergence, and
    $\mathcal{I}^*$-convergence): `IsAdmissible`,
    `IsAdmissible.tendsto_toFilter_of_tendsto_atTop`, `TendstoStar`, `tendstoStar_nat_iff`,
    `TendstoStar.tendsto_toFilter_nat`.
  - Section 2, lines 99–106 (subsequences on cofinal domains, Definition 1 on $\mathcal{I}$-thin
    and $\mathcal{I}$-nonthin sequences, and Note 1 on trace ideals $\mathcal{I}/_M$):
    `IsSubseqDomain`, `isSubseqDomain_iff_cofinal_in`, `IsThin`, `IsNonthin`,
    `isNontrivial_trace_iff`, `IsAdmissible.trace_of_notMem`.
  - Section 3, lines 278–287 (Definitions 6 and 7 of shrinking conditions (A) and (B)):
    `HasShrinkingCondA`, `HasShrinkingCondB`, `HasShrinkingCondA.hasShrinkingCondB`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_00050

open Filter Set Topology

/-! ### Admissible ideals -/

section AdmissibleGeneral

variable {α : Type*}

/-- An order ideal `I` on `Set α` is *admissible* if it is nontrivial (`I ≠ ⊥` and `I.IsProper`)
and contains every singleton `{x}` for `x : α`. -/
class IsAdmissible (I : Order.Ideal (Set α)) : Prop where
  /-- An admissible ideal is nontrivial (`I ≠ ⊥` and `Set.univ ∉ I`). -/
  isNontrivial : I.IsNontrivial
  /-- Every singleton subset belongs to an admissible ideal. -/
  singleton_mem : ∀ x : α, {x} ∈ I

/-- Characterization of `IsAdmissible` as nontriviality plus singleton membership. -/
@[grind =]
theorem isAdmissible_iff {I : Order.Ideal (Set α)} :
    IsAdmissible I ↔ I.IsNontrivial ∧ ∀ x : α, {x} ∈ I :=
  ⟨fun h ↦ ⟨h.isNontrivial, h.singleton_mem⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every admissible ideal on `Set α` is proper (`Set.univ ∉ I`). -/
scoped instance IsAdmissible.isProper {I : Order.Ideal (Set α)} [hI : IsAdmissible I] :
    I.IsProper :=
  hI.isNontrivial.isProper

/-- Every admissible ideal on `Set α` is distinct from `⊥`. -/
theorem IsAdmissible.ne_bot {I : Order.Ideal (Set α)} [hI : IsAdmissible I] : I ≠ ⊥ :=
  hI.isNontrivial.ne_bot

/-- The dual filter `I.toFilter` of an admissible ideal `I` is `Filter.NeBot`. -/
scoped instance IsAdmissible.neBot_toFilter {I : Order.Ideal (Set α)} [hI : IsAdmissible I] :
    I.toFilter.NeBot :=
  hI.isNontrivial.neBot_toFilter

/-- Every finite subset of `α` belongs to an admissible ideal `I : Order.Ideal (Set α)`. -/
theorem IsAdmissible.finite_mem {I : Order.Ideal (Set α)} [hI : IsAdmissible I] {s : Set α}
    (hs : s.Finite) : s ∈ I := by
  refine Set.Finite.induction_on s hs ?_ ?_
  · rw [← Set.bot_eq_empty]
    exact I.bot_mem
  · intro a _ _ _ ht
    rw [Set.insert_eq]
    exact I.sup_mem (hI.singleton_mem a) ht

end AdmissibleGeneral

section AdmissibleNat

/-- On `ℕ`, an ideal `I : Order.Ideal (Set ℕ)` is admissible iff it is proper and contains every
singleton `{n}`. -/
theorem isAdmissible_nat_iff {I : Order.Ideal (Set ℕ)} :
    IsAdmissible I ↔ I.IsProper ∧ ∀ n : ℕ, {n} ∈ I := by
  refine ⟨fun h ↦ ⟨h.isProper, h.singleton_mem⟩, fun ⟨hprop, hsing⟩ ↦ ?_⟩
  exact ⟨Order.Ideal.isNontrivial_iff.mpr
    ⟨⟨{0}, hsing 0, Set.singleton_nonempty 0⟩, hprop.top_notMem⟩, hsing⟩

/-- On `ℕ`, an ideal `I : Order.Ideal (Set ℕ)` is admissible iff it is proper and
$D$-admissible (`Order.Ideal.IsDAdmissible`). -/
theorem isAdmissible_nat_iff_isDAdmissible {I : Order.Ideal (Set ℕ)} :
    IsAdmissible I ↔ I.IsProper ∧ Order.Ideal.IsDAdmissible I := by
  rw [isAdmissible_nat_iff, Order.Ideal.isDAdmissible_nat_iff]

/-- Every admissible ideal on `ℕ` is $D$-admissible. -/
theorem IsAdmissible.isDAdmissible {I : Order.Ideal (Set ℕ)} [hI : IsAdmissible I] :
    Order.Ideal.IsDAdmissible I :=
  (isAdmissible_nat_iff_isDAdmissible.mp hI).2

/-- The ideal `Order.Ideal.cofinal ℕ` of finite subsets of `ℕ` is admissible. -/
instance instIsAdmissibleCofinalNat : IsAdmissible (Order.Ideal.cofinal ℕ) :=
  isAdmissible_nat_iff_isDAdmissible.mpr
    ⟨Order.Ideal.isProper_cofinal, Order.Ideal.isDAdmissible_cofinal⟩

/-- Any subset `M : Set ℕ` outside an admissible ideal `I` is infinite. -/
theorem IsAdmissible.infinite_of_notMem {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {M : Set ℕ}
    (hM : M ∉ I) : M.Infinite :=
  fun hfin ↦ hM (IsAdmissible.finite_mem hfin)

/-- Any subset `M : Set ℕ` outside an admissible ideal `I` is cofinal in `ℕ`. -/
theorem IsAdmissible.isCofinal_of_notMem {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {M : Set ℕ}
    (hM : M ∉ I) : IsCofinal M :=
  Order.Ideal.isCofinal_iff_notMem_cofinal.mpr fun hMcof ↦
    hM ((Order.Ideal.isDAdmissible_iff_cofinal_le.mp IsAdmissible.isDAdmissible) hMcof)

/-- Any subset `M : Set ℕ` outside an admissible ideal `I` is nonempty. -/
theorem IsAdmissible.nonempty_of_notMem {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {M : Set ℕ}
    (hM : M ∉ I) : M.Nonempty :=
  (IsAdmissible.infinite_of_notMem hM).nonempty

/-- For an admissible ideal `I` on `ℕ`, ordinary convergence along `Filter.atTop` implies
`I`-convergence along `I.toFilter`. -/
theorem IsAdmissible.tendsto_toFilter_of_tendsto_atTop {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {x : ℕ → X} {ξ : X}
    (hx : Filter.Tendsto x Filter.atTop (𝓝 ξ)) : Filter.Tendsto x I.toFilter (𝓝 ξ) :=
  IsAdmissible.isDAdmissible.tendsto_toFilter_of_tendsto_atTop hx

end AdmissibleNat

/-! ### Subsequence domains, thin/nonthin sets, and trace ideals -/

/-- A subset `M : Set ℕ` is a *subsequence domain* of `L : Set ℕ` if `M ⊆ L` and `M` is cofinal in
`ℕ`. -/
def IsSubseqDomain (L M : Set ℕ) : Prop := M ⊆ L ∧ IsCofinal M

/-- Definitional unfolding of `IsSubseqDomain`. -/
theorem isSubseqDomain_def (L M : Set ℕ) : IsSubseqDomain L M ↔ M ⊆ L ∧ IsCofinal M := Iff.rfl

@[simp, grind =]
theorem isSubseqDomain_iff {L M : Set ℕ} : IsSubseqDomain L M ↔ M ⊆ L ∧ IsCofinal M := Iff.rfl

/-- When `L : Set ℕ` is cofinal in `ℕ`, `IsSubseqDomain L M` holds iff `M ⊆ L` and `M` is cofinal
in `L`. -/
theorem isSubseqDomain_iff_cofinal_in {L M : Set ℕ} (hL : IsCofinal L) :
    IsSubseqDomain L M ↔ M ⊆ L ∧ ∀ l ∈ L, ∃ m ∈ M, l ≤ m := by
  rw [isSubseqDomain_iff]
  refine and_congr_right' ⟨fun hM l _ ↦ hM l, fun h n ↦ ?_⟩
  obtain ⟨l, hlL, hnl⟩ := hL n
  obtain ⟨m, hmM, hlm⟩ := h l hlL
  exact ⟨m, hmM, hnl.trans hlm⟩

/-- A subset `M : Set α` is *`I`-thin* if `M ∈ I`. -/
def IsThin {α : Type*} (I : Order.Ideal (Set α)) (M : Set α) : Prop := M ∈ I

/-- Definitional unfolding of `IsThin`. -/
theorem isThin_def {α : Type*} (I : Order.Ideal (Set α)) (M : Set α) : IsThin I M ↔ M ∈ I :=
  Iff.rfl

@[simp, grind =]
theorem isThin_iff {α : Type*} {I : Order.Ideal (Set α)} {M : Set α} : IsThin I M ↔ M ∈ I :=
  Iff.rfl

/-- A subset `M : Set α` is *`I`-nonthin* if `M ∉ I`. -/
def IsNonthin {α : Type*} (I : Order.Ideal (Set α)) (M : Set α) : Prop := M ∉ I

/-- Definitional unfolding of `IsNonthin`. -/
theorem isNonthin_def {α : Type*} (I : Order.Ideal (Set α)) (M : Set α) :
    IsNonthin I M ↔ M ∉ I := Iff.rfl

@[simp, grind =]
theorem isNonthin_iff {α : Type*} {I : Order.Ideal (Set α)} {M : Set α} :
    IsNonthin I M ↔ M ∉ I := Iff.rfl

/-- Negating `IsThin` is equivalent to `IsNonthin`. -/
theorem not_isThin_iff_isNonthin {α : Type*} {I : Order.Ideal (Set α)} {M : Set α} :
    ¬ IsThin I M ↔ IsNonthin I M := Iff.rfl

/-- For an admissible ideal `I` on `ℕ`, every `I`-nonthin subset `M ⊆ L` is a subsequence domain of
`L`. -/
theorem IsNonthin.isSubseqDomain {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {L M : Set ℕ}
    (hML : M ⊆ L) (hM : IsNonthin I M) : IsSubseqDomain L M :=
  ⟨hML, IsAdmissible.isCofinal_of_notMem hM⟩

/-- For an admissible ideal `I` on `ℕ`, the trace ideal `I.trace M` on `M : Set ℕ` is nontrivial
iff `M ∉ I`. -/
theorem isNontrivial_trace_iff {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {M : Set ℕ} :
    (I.trace M).IsNontrivial ↔ M ∉ I := by
  refine ⟨fun h ↦ Order.Ideal.isProper_trace_iff.mp h.isProper, fun hM ↦ ?_⟩
  obtain ⟨m, hm⟩ := IsAdmissible.nonempty_of_notMem hM
  refine Order.Ideal.isNontrivial_iff.mpr ⟨⟨{⟨m, hm⟩}, ?_, Set.singleton_nonempty _⟩,
    (Order.Ideal.isProper_trace_iff.mpr hM).top_notMem⟩
  rw [Order.Ideal.mem_trace_iff, Set.image_singleton]
  exact IsAdmissible.singleton_mem m

/-- For an admissible ideal `I` on `ℕ` and any `I`-nonthin subset `M ∉ I`, the trace ideal
`I.trace M` is admissible on `M`. -/
theorem IsAdmissible.trace_of_notMem {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {M : Set ℕ}
    (hM : M ∉ I) : IsAdmissible (I.trace M) := by
  refine ⟨isNontrivial_trace_iff.mpr hM, fun y ↦ ?_⟩
  rw [Order.Ideal.mem_trace_iff, Set.image_singleton]
  exact IsAdmissible.singleton_mem y.1

/-- If `M ⊆ L` and `x : L → X` converges to `ξ` along `(I.trace L).toFilter`, then the restriction
of `x` to `M` converges to `ξ` along `(I.trace M).toFilter`. -/
theorem tendsto_trace_restrict {α X : Type*} [TopologicalSpace X] {I : Order.Ideal (Set α)}
    {L M : Set α} (hML : M ⊆ L) {x : L → X} {ξ : X}
    (hx : Filter.Tendsto x (I.trace L).toFilter (𝓝 ξ)) :
    Filter.Tendsto (fun m : M ↦ x ⟨m.1, hML m.2⟩) (I.trace M).toFilter (𝓝 ξ) := by
  have hcomp : (fun m : M ↦ x ⟨m.1, hML m.2⟩) = x ∘ Set.inclusion hML := rfl
  rw [hcomp]
  refine hx.comp ?_
  rw [Order.Ideal.toFilter_trace, Order.Ideal.toFilter_trace, Filter.tendsto_comap_iff]
  exact Filter.tendsto_comap

/-! ### $\mathcal{I}^*$-convergence -/

section TendstoStar

/-- A net `x : Γ → X` indexed by a linear order `Γ` *`I`*`^*`*-converges* to `ξ : X` if there exist
`M ∈ I.toFilter` and a strictly monotone enumeration `m : ℕ → Γ` with `Set.range m = M` such that
`x ∘ m` converges to `ξ` along `Filter.atTop`. -/
def TendstoStar {Γ : Type*} [LinearOrder Γ] {X : Type*} [TopologicalSpace X]
    (I : Order.Ideal (Set Γ)) (x : Γ → X) (ξ : X) : Prop :=
  ∃ M ∈ I.toFilter, ∃ m : ℕ → Γ,
    StrictMono m ∧ Set.range m = M ∧ Filter.Tendsto (x ∘ m) Filter.atTop (𝓝 ξ)

/-- Definitional unfolding of `TendstoStar`. -/
theorem tendstoStar_def {Γ : Type*} [LinearOrder Γ] {X : Type*} [TopologicalSpace X]
    (I : Order.Ideal (Set Γ)) (x : Γ → X) (ξ : X) :
    TendstoStar I x ξ ↔ ∃ M ∈ I.toFilter, ∃ m : ℕ → Γ,
      StrictMono m ∧ Set.range m = M ∧ Filter.Tendsto (x ∘ m) Filter.atTop (𝓝 ξ) := Iff.rfl

private lemma tendsto_comp_strictMono_range_iff {Γ : Type*} [LinearOrder Γ] {X : Type*}
    [TopologicalSpace X] {M : Set Γ} {m : ℕ → Γ} (hm : StrictMono m) (hrange : Set.range m = M)
    {g : M → X} {ξ : X} :
    Filter.Tendsto (fun k : ℕ ↦ g ⟨m k, hrange ▸ Set.mem_range_self k⟩) Filter.atTop (𝓝 ξ) ↔
      Filter.Tendsto g Filter.atTop (𝓝 ξ) := by
  let f : ℕ → M := fun k ↦ ⟨m k, hrange ▸ Set.mem_range_self k⟩
  have hf_mono : StrictMono f := fun a b hab ↦ hm hab
  have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
    rw [← hrange] at hy; obtain ⟨k, rfl⟩ := hy; exact ⟨k, rfl⟩
  let e : ℕ ≃o M := hf_mono.orderIsoOfSurjective f hf_surj
  have hfe : (fun k : ℕ ↦ g ⟨m k, hrange ▸ Set.mem_range_self k⟩) = g ∘ e := rfl
  rw [hfe, ← Filter.tendsto_map'_iff, e.map_atTop]

/-- For an admissible ideal `I` on `ℕ`, `TendstoStar I x ξ` holds iff there exists
`M ∈ I.toFilter` such that the restriction of `x` to `M` converges to `ξ` along `Filter.atTop`. -/
theorem tendstoStar_nat_iff {X : Type*} [TopologicalSpace X] {I : Order.Ideal (Set ℕ)}
    [IsAdmissible I] {x : ℕ → X} {ξ : X} :
    TendstoStar I x ξ ↔
      ∃ M ∈ I.toFilter, Filter.Tendsto (fun k : M ↦ x k.1) Filter.atTop (𝓝 ξ) := by
  rw [tendstoStar_def]
  refine ⟨fun ⟨M, hM, m, hm, hrange, hlim⟩ ↦
    ⟨M, hM, (tendsto_comp_strictMono_range_iff hm hrange (g := fun k : M ↦ x k.1)).mp hlim⟩, ?_⟩
  rintro ⟨M, hM, hlim⟩
  have hMc : Mᶜ ∈ I := Order.Ideal.mem_toFilter_iff.mp hM
  have hMnot : M ∉ I := fun hMI ↦ (IsAdmissible.isProper (I := I)).top_notMem <| by
    rw [Set.top_eq_univ, ← Set.union_compl_self M]; exact I.sup_mem hMI hMc
  let _ : Infinite M := (IsAdmissible.infinite_of_notMem hMnot).to_subtype
  let e : ℕ ≃o M := Nat.Subtype.orderIsoOfNat M
  refine ⟨M, hM, Subtype.val ∘ e, (Subtype.strictMono_coe _).comp e.strictMono, ?_,
    hlim.comp e.tendsto_atTop⟩
  rw [Set.range_comp, EquivLike.range_eq_univ, Set.image_univ, Subtype.range_coe]

/-- For an admissible ideal `I` on `ℕ` and `L ∉ I`, `TendstoStar (I.trace L) x ξ` holds iff
there exists `M ⊆ L` with `L \ M ∈ I` such that the restriction of `x` to `M` converges to `ξ`
along `Filter.atTop`. -/
theorem tendstoStar_trace_iff {X : Type*} [TopologicalSpace X] {I : Order.Ideal (Set ℕ)}
    [IsAdmissible I] {L : Set ℕ} (hL : L ∉ I) {x : L → X} {ξ : X} :
    TendstoStar (I.trace L) x ξ ↔
      ∃ M : Set ℕ, ∃ hML : M ⊆ L, L \ M ∈ I ∧
        Filter.Tendsto (fun k : M ↦ x ⟨k.1, hML k.2⟩) Filter.atTop (𝓝 ξ) := by
  rw [tendstoStar_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨M₀, hM₀, m₀, hm₀, hrange₀, hlim⟩
    let M : Set ℕ := Subtype.val '' M₀
    have hML : M ⊆ L := Subtype.coe_image_subset L M₀
    have hdiff : L \ M ∈ I := by
      refine I.lower ?_ (Order.Ideal.mem_trace_iff.mp (Order.Ideal.mem_toFilter_iff.mp hM₀))
      rintro n ⟨hnL, hnM⟩
      exact ⟨⟨n, hnL⟩, fun hmem ↦ hnM ⟨⟨n, hnL⟩, hmem, rfl⟩, rfl⟩
    let m : ℕ → ℕ := Subtype.val ∘ m₀
    have hm_mono : StrictMono m := (Subtype.strictMono_coe _).comp hm₀
    have hm_range : Set.range m = M := by rw [Set.range_comp, hrange₀]
    exact ⟨M, hML, hdiff, (tendsto_comp_strictMono_range_iff hm_mono hm_range
      (g := fun k : M ↦ x ⟨k.1, hML k.2⟩)).mp hlim⟩
  · rintro ⟨M, hML, hdiff, hlim⟩
    have hMnot : M ∉ I :=
      fun hMI ↦ hL (I.lower (Set.subset_sdiff_union L M) (I.sup_mem hdiff hMI))
    let _ : Infinite M := (IsAdmissible.infinite_of_notMem hMnot).to_subtype
    let e : ℕ ≃o M := Nat.Subtype.orderIsoOfNat M
    let M₀ : Set L := Subtype.val ⁻¹' M
    have hM₀ : M₀ ∈ (I.trace L).toFilter := by
      rw [Order.Ideal.mem_toFilter_iff, Order.Ideal.mem_trace_iff]
      refine I.lower ?_ hdiff
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    let m₀ : ℕ → L := fun k ↦ ⟨(e k).1, hML (e k).2⟩
    have hm₀_range : Set.range m₀ = M₀ := by
      ext y
      refine ⟨by rintro ⟨k, rfl⟩; exact (e k).2, fun hy ↦ ?_⟩
      obtain ⟨k, hk⟩ := e.surjective ⟨y.1, hy⟩
      have hval : (e k).1 = y.1 := congrArg Subtype.val hk
      exact ⟨k, Subtype.ext hval⟩
    exact ⟨M₀, hM₀, m₀, fun a b hab ↦ e.strictMono hab, hm₀_range, hlim.comp e.tendsto_atTop⟩

/-- For an admissible ideal `I` on `ℕ`, ordinary sequence convergence along `Filter.atTop` implies
`I`-star convergence. -/
theorem TendstoStar.of_tendsto_atTop_nat {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {x : ℕ → X} {ξ : X}
    (hx : Filter.Tendsto x Filter.atTop (𝓝 ξ)) : TendstoStar I x ξ := by
  rw [tendstoStar_nat_iff]
  refine ⟨Set.univ, Filter.univ_mem, hx.comp (Filter.tendsto_comap.mono_left fun s hs ↦ ?_)⟩
  rw [Filter.mem_comap] at hs
  obtain ⟨t, ht, hts⟩ := hs
  rw [Filter.mem_atTop_sets] at ht ⊢
  obtain ⟨N, hN⟩ := ht
  exact ⟨⟨N, trivial⟩, fun k hk ↦ hts (hN k.1 hk)⟩

/-- For an admissible ideal `I` on `ℕ` and `L ∉ I`, convergence of `x : L → X` along
`Filter.atTop` implies `(I.trace L)`-star convergence. -/
theorem TendstoStar.of_tendsto_atTop_trace {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {L : Set ℕ} (hL : L ∉ I) {x : L → X} {ξ : X}
    (hx : Filter.Tendsto x Filter.atTop (𝓝 ξ)) : TendstoStar (I.trace L) x ξ := by
  rw [tendstoStar_trace_iff hL]
  refine ⟨L, Subset.rfl, ?_, hx⟩
  rw [Set.sdiff_self, ← Set.bot_eq_empty]
  exact I.bot_mem

/-- Every constant sequence on `ℕ` `I`-star converges to its constant value under an admissible
ideal `I`. -/
theorem tendstoStar_const_nat {X : Type*} [TopologicalSpace X] {I : Order.Ideal (Set ℕ)}
    [IsAdmissible I] {ξ : X} : TendstoStar I (fun _ ↦ ξ) ξ :=
  TendstoStar.of_tendsto_atTop_nat tendsto_const_nhds

/-- On any `I`-nonthin domain `L ∉ I`, a constant sequence `(I.trace L)`-star converges to its
constant value. -/
theorem tendstoStar_const_trace {X : Type*} [TopologicalSpace X] {I : Order.Ideal (Set ℕ)}
    [IsAdmissible I] {L : Set ℕ} (hL : L ∉ I) {ξ : X} :
    TendstoStar (I.trace L) (fun _ ↦ ξ) ξ :=
  TendstoStar.of_tendsto_atTop_trace hL tendsto_const_nhds

private lemma tendstoStar_tendsto_toFilter_aux {Γ : Type*} [LinearOrder Γ] {X : Type*}
    [TopologicalSpace X] {J : Order.Ideal (Set Γ)} [IsAdmissible J] {x : Γ → X} {ξ : X}
    (hx : TendstoStar J x ξ) : Filter.Tendsto x J.toFilter (𝓝 ξ) := by
  rw [tendstoStar_def] at hx
  obtain ⟨M, hM, m, _, hrange, hlim⟩ := hx
  rw [Order.Ideal.tendsto_toFilter_iff]
  intro U hU
  have hMc : Mᶜ ∈ J := Order.Ideal.mem_toFilter_iff.mp hM
  have hev : {k : ℕ | x (m k) ∈ U} ∈ (Filter.atTop : Filter ℕ) := hlim hU
  rw [Filter.mem_atTop_sets] at hev
  obtain ⟨N, hN⟩ := hev
  have himg_mem : m '' Set.Iio N ∈ J := IsAdmissible.finite_mem ((Set.finite_Iio N).image m)
  refine J.lower ?_ (J.sup_mem hMc himg_mem)
  intro a ha
  by_cases haM : a ∈ M
  · right
    rw [← hrange] at haM
    obtain ⟨k, rfl⟩ := haM
    refine ⟨k, Set.mem_Iio.mpr ?_, rfl⟩
    by_contra hge
    exact ha (hN k (not_lt.mp hge))
  · exact Or.inl haM

/-- For an admissible ideal `I` on `ℕ`, `I`-star convergence implies `I`-convergence. -/
theorem TendstoStar.tendsto_toFilter_nat {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {x : ℕ → X} {ξ : X}
    (hx : TendstoStar I x ξ) : Filter.Tendsto x I.toFilter (𝓝 ξ) :=
  tendstoStar_tendsto_toFilter_aux hx

/-- For an admissible ideal `I` on `ℕ` and `L ∉ I`, `(I.trace L)`-star convergence implies
`(I.trace L)`-convergence. -/
theorem TendstoStar.tendsto_toFilter_trace {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {L : Set ℕ} (hL : L ∉ I) {x : L → X} {ξ : X}
    (hx : TendstoStar (I.trace L) x ξ) : Filter.Tendsto x (I.trace L).toFilter (𝓝 ξ) := by
  have := IsAdmissible.trace_of_notMem hL
  exact tendstoStar_tendsto_toFilter_aux hx

/-- Continuous maps preserve `TendstoStar`. -/
theorem TendstoStar.comp_continuous {Γ : Type*} [LinearOrder Γ] {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {J : Order.Ideal (Set Γ)} {x : Γ → X} {ξ : X}
    {f : X → Y} (hf : Continuous f) (hx : TendstoStar J x ξ) :
    TendstoStar J (f ∘ x) (f ξ) := by
  rw [tendstoStar_def] at hx ⊢
  obtain ⟨M, hM, m, hm, hrange, hlim⟩ := hx
  exact ⟨M, hM, m, hm, hrange, (hf.tendsto ξ).comp hlim⟩

/-- `TendstoStar` in a subspace `s : Set X` is equivalent to `TendstoStar` after post-composing
with `Subtype.val`. -/
theorem tendstoStar_subtype_rng {Γ : Type*} [LinearOrder Γ] {X : Type*} [TopologicalSpace X]
    {J : Order.Ideal (Set Γ)} {s : Set X} {x : Γ → s} {ξ : s} :
    TendstoStar J (Subtype.val ∘ x) ξ.1 ↔ TendstoStar J x ξ := by
  rw [tendstoStar_def, tendstoStar_def]
  exact exists_congr fun _ ↦ and_congr_right' <| exists_congr fun m ↦ and_congr_right' <|
    and_congr_right' (tendsto_subtype_rng (f := x ∘ m) (l := Filter.atTop) (x := ξ)).symm

/-- Restriction of an `(I.trace L)`-star convergent sequence along an inclusion `M ⊆ L` onto an
`I`-nonthin domain `M ∉ I` is `(I.trace M)`-star convergent to the same limit. -/
theorem TendstoStar.trace_restrict {X : Type*} [TopologicalSpace X] {I : Order.Ideal (Set ℕ)}
    [IsAdmissible I] {L M : Set ℕ} (hML : M ⊆ L) (hM : M ∉ I) {x : L → X} {ξ : X}
    (hx : TendstoStar (I.trace L) x ξ) :
    TendstoStar (I.trace M) (fun k : M ↦ x ⟨k.1, hML k.2⟩) ξ := by
  have hL : L ∉ I := fun hLI ↦ hM (I.lower hML hLI)
  obtain ⟨K, hKL, hdiff, hlim⟩ := (tendstoStar_trace_iff hL).mp hx
  rw [tendstoStar_trace_iff hM]
  let K' : Set ℕ := M ∩ K
  have hK'M : K' ⊆ M := Set.inter_subset_left
  have hMdiff : M \ K' ∈ I := by
    refine I.lower ?_ hdiff
    rintro n ⟨hnM, hnK'⟩
    exact ⟨hML hnM, fun hnK ↦ hnK' ⟨hnM, hnK⟩⟩
  have hK'not : K' ∉ I := fun hK'I ↦
    hM (I.lower (Set.subset_sdiff_union M K') (I.sup_mem hMdiff hK'I))
  have hK'cof : IsCofinal K' := IsAdmissible.isCofinal_of_notMem hK'not
  have : Nonempty K' := (IsAdmissible.nonempty_of_notMem hK'not).to_subtype
  let incl : K' → K := fun k ↦ ⟨k.1, k.2.2⟩
  have hincl : Filter.Tendsto incl Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨n, hnK', hbn⟩ := hK'cof b.1
    exact ⟨⟨n, hnK'⟩, fun c hc ↦ hbn.trans hc⟩
  exact ⟨K', hK'M, hMdiff, hlim.comp hincl⟩

end TendstoStar

/-! ### Shrinking conditions (A) and (B) -/

/-- An ideal `I : Order.Ideal (Set ℕ)` satisfies *shrinking condition (A)* if for every sequence of
sets `A : ℕ → Set ℕ` with `∀ i, A i ∉ I`, there exists `B : ℕ → Set ℕ` such that each `B i` is a
finite subset of `A i` belonging to `I` and `(⋃ i, B i) ∉ I`. -/
def HasShrinkingCondA (I : Order.Ideal (Set ℕ)) : Prop :=
  ∀ A : ℕ → Set ℕ, (∀ i, A i ∉ I) →
    ∃ B : ℕ → Set ℕ, (∀ i, B i ∈ I ∧ (B i).Finite ∧ B i ⊆ A i) ∧ (⋃ i, B i) ∉ I

/-- Definitional unfolding of `HasShrinkingCondA`. -/
theorem hasShrinkingCondA_def (I : Order.Ideal (Set ℕ)) :
    HasShrinkingCondA I ↔ ∀ A : ℕ → Set ℕ, (∀ i, A i ∉ I) →
      ∃ B : ℕ → Set ℕ, (∀ i, B i ∈ I ∧ (B i).Finite ∧ B i ⊆ A i) ∧ (⋃ i, B i) ∉ I := Iff.rfl

@[simp, grind =]
theorem hasShrinkingCondA_iff {I : Order.Ideal (Set ℕ)} :
    HasShrinkingCondA I ↔ ∀ A : ℕ → Set ℕ, (∀ i, A i ∉ I) →
      ∃ B : ℕ → Set ℕ, (∀ i, B i ∈ I ∧ (B i).Finite ∧ B i ⊆ A i) ∧ (⋃ i, B i) ∉ I := Iff.rfl

/-- An ideal `I : Order.Ideal (Set ℕ)` satisfies *shrinking condition (B)* if for every sequence of
sets `A : ℕ → Set ℕ` with `∀ i, A i ∉ I`, there exists `B : ℕ → Set ℕ` such that each `B i` is a
subset of `A i` belonging to `I` and `(⋃ i, B i) ∉ I`. -/
def HasShrinkingCondB (I : Order.Ideal (Set ℕ)) : Prop :=
  ∀ A : ℕ → Set ℕ, (∀ i, A i ∉ I) →
    ∃ B : ℕ → Set ℕ, (∀ i, B i ∈ I ∧ B i ⊆ A i) ∧ (⋃ i, B i) ∉ I

/-- Definitional unfolding of `HasShrinkingCondB`. -/
theorem hasShrinkingCondB_def (I : Order.Ideal (Set ℕ)) :
    HasShrinkingCondB I ↔ ∀ A : ℕ → Set ℕ, (∀ i, A i ∉ I) →
      ∃ B : ℕ → Set ℕ, (∀ i, B i ∈ I ∧ B i ⊆ A i) ∧ (⋃ i, B i) ∉ I := Iff.rfl

@[simp, grind =]
theorem hasShrinkingCondB_iff {I : Order.Ideal (Set ℕ)} :
    HasShrinkingCondB I ↔ ∀ A : ℕ → Set ℕ, (∀ i, A i ∉ I) →
      ∃ B : ℕ → Set ℕ, (∀ i, B i ∈ I ∧ B i ⊆ A i) ∧ (⋃ i, B i) ∉ I := Iff.rfl

/-- Shrinking condition (A) implies shrinking condition (B). -/
theorem HasShrinkingCondA.hasShrinkingCondB {I : Order.Ideal (Set ℕ)}
    (hI : HasShrinkingCondA I) : HasShrinkingCondB I := by
  rw [hasShrinkingCondA_iff] at hI
  rw [hasShrinkingCondB_iff]
  intro A hA
  obtain ⟨B, hB, hU⟩ := hI A hA
  exact ⟨B, fun i ↦ ⟨(hB i).1, (hB i).2.2⟩, hU⟩

end Papers.arxiv_2107_00050
