module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "On the packing/covering
   conjecture of infinite matroids", arXiv:2103.14881, https://arxiv.org/abs/2103.14881, DOI:
   https://doi.org/10.1007/s11856-023-2595-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14881.Defs

/-!
# Reduction to Finitary Left-Hand Matroids (`§4.1`, Lemma 4.1)

This module formalizes Section 4.1 (`\label{l: M finitary}`, lines 604–668) of Attila Joó's paper
*"On the Packing/Covering Conjecture of Infinite Matroids"* (`arXiv:2103.14881`), showing under
standard Lean axioms that both main results (`\label{t: main result0}` and
`\label{t: main result}`) follow from the special case of `\label{t: main result}` where the
left matroid is finitary:

1. `hasPackingCoveringFamily_of_countable_index`: reduces `HasPackingCoveringFamily M E` on a
   countable common ground set `E` from an arbitrary index type `ι : Type v` to countable nonempty
   index types `ι₀ : Type` by splitting off elements `E'` that are nonloops in only countably many
   components and greedily matching `E \ E'` injectively into `Θ \ Θ'`.
2. `hasPackingCoveringFamily_of_finitary_intersection`: deduces `HasPackingCoveringFamily M E`
   (for all `ι : Type v`) from the finitary-left special case of `HasIntersectionProperty` in
   `F ⊕ F*` via `Matroid.indexedSum`, `Matroid.fiberPartition`, and
   `Matroid.hasPackingCovering_iff_hasIntersectionProperty`.
3. `hasIntersectionProperty_of_hasPackingCoveringFamily` and
   `hasIntersectionProperty_of_packingCovering_bool`: recover `M.HasIntersectionProperty N` from
   `HasPackingCoveringFamily` on `(M, N✶)` via
   `HasPackingCovering.hasIntersectionProperty_of_dual` and `IsFinitaryCofinitarySum.dual`.
4. `hasIntersectionProperty_of_finitary_intersection` and
   `packingCovering_and_intersection_of_finitary_intersection`: derive
   `M.HasIntersectionProperty N` and the combined Lemma 4.1 statement for both main theorems from
   the finitary-left intersection case.

## Source correspondence

In `main.tex` (Section 4.1, lines 604–668):
- `\label{l: M finitary}` (lines 609–668):
  - Countable-index reduction (lines 615–630): `hasPackingCoveringFamily_of_countable_index`.
  - Reduction of `t: main result0` to `M₀.Finitary` intersection (lines 632–658):
    `hasPackingCoveringFamily_of_finitary_intersection`.
  - Deduction of `t: main result` from `t: main result0` (lines 659–668):
    `hasIntersectionProperty_of_hasPackingCoveringFamily`,
    `hasIntersectionProperty_of_packingCovering_bool`,
    `hasIntersectionProperty_of_finitary_intersection`.
  - Combined Lemma 4.1 statement: `packingCovering_and_intersection_of_finitary_intersection`.

## Formalization Notes

At line 623 of `main.tex`,
`(M_i \upharpoonright E'. E_c : i \in \Theta')` is a typographical slip for
`(M_i \upharpoonright E'). E'_c`, which embeds cleanly into `M_i . E_c` since
`E_p = E'_p ⊆ E' = E'_p ∪ E'_c`.
-/

public section

namespace Papers.arxiv_2103_14881

open Set Function Matroid

universe u v

/-! ### 1. Countable-Index Reduction for Packing/Covering (`L615–630`) -/

section CountableIndexReduction

private lemma finite_used_of_lt {ι : Type v} (rec : ℕ → Option ι) (n : ℕ) :
    ({i : ι | ∃ (k : ℕ) (_ : k < n), rec k = some i}).Finite := by
  have heq : {i : ι | ∃ (k : ℕ) (_ : k < n), rec k = some i} =
      some ⁻¹' Set.range (fun k : Fin n ↦ rec k.1) := by
    ext i
    simp [Fin.exists_iff]
  rw [heq]
  exact (Set.finite_range _).preimage
    (Set.injOn_of_injective fun _ _ h ↦ Option.some.inj h)

private lemma exists_mem_sdiff_union_of_not_countable {ι : Type v} {A Θ' used : Set ι}
    (hA : ¬ A.Countable) (hΘ' : Θ'.Countable) (hused : used.Finite) :
    (A \ (Θ' ∪ used)).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hempty
  exact hA ((hΘ'.union hused.countable).mono (Set.sdiff_eq_empty.mp hempty))

private lemma exists_inj_outside_of_uncountable {α : Type u} {ι : Type v}
    (M : ι → Matroid α) {E E' : Set α} (Θ' : Set ι)
    (hdiff_c : (E \ E').Countable) (hΘ'c : Θ'.Countable)
    (h_unc : ∀ e ∈ E \ E', ¬ ({i : ι | (M i).Indep {e}}).Countable) :
    ∃ g : ↥(E \ E') → ↥(Θ'ᶜ),
      Function.Injective g ∧ ∀ e : ↥(E \ E'), (M (g e).1).Indep {e.1} := by
  classical
  have : Countable ↥(E \ E') := hdiff_c.to_subtype
  obtain ⟨idx, hidx⟩ := Countable.exists_injective_nat ↥(E \ E')
  let step : ∀ n, (∀ k, k < n → Option ι) → Option ι := fun n rec ↦
    if h : ∃ e : ↥(E \ E'), idx e = n then
      have hused : ({i : ι | ∃ (k : ℕ) (hk : k < n), rec k hk = some i}).Finite := by
        have heq : {i : ι | ∃ (k : ℕ) (hk : k < n), rec k hk = some i} =
            some ⁻¹' Set.range (fun k : Fin n ↦ rec k.1 k.2) := by
          ext i
          simp [Fin.exists_iff]
        rw [heq]
        exact (Set.finite_range _).preimage
          (Set.injOn_of_injective fun _ _ h ↦ Option.some.inj h)
      have hex := exists_mem_sdiff_union_of_not_countable
        (h_unc h.choose.1 h.choose.2) hΘ'c hused
      some hex.choose
    else
      none
  let seq : ℕ → Option ι := Nat.lt_wfRel.wf.fix step
  have hseq_eq : ∀ n, seq n = step n (fun k _ ↦ seq k) :=
    fun n ↦ Nat.lt_wfRel.wf.fix_eq step n
  have hspec : ∀ e : ↥(E \ E'), ∃ i : ι, seq (idx e) = some i ∧ i ∉ Θ' ∧
      (M i).Indep {e.1} ∧ ∀ k < idx e, seq k ≠ some i := by
    intro e
    have h : ∃ e' : ↥(E \ E'), idx e' = idx e := ⟨e, rfl⟩
    have he_eq : h.choose = e := hidx h.choose_spec
    have hstep := hseq_eq (idx e)
    dsimp only [step] at hstep
    split_ifs at hstep
    set used : Set ι := {i : ι | ∃ (k : ℕ) (hk : k < idx e), seq k = some i}
    have hused : used.Finite := finite_used_of_lt seq (idx e)
    have hex := exists_mem_sdiff_union_of_not_countable
      (h_unc h.choose.1 h.choose.2) hΘ'c hused
    have hind : (M hex.choose).Indep {e.1} := by
      have hset : ({e.1} : Set α) = {h.choose.1} := by rw [he_eq]
      rw [hset]
      exact hex.choose_spec.1
    refine ⟨_, hstep, fun hi ↦ hex.choose_spec.2 (Or.inl hi), hind, fun k hk hseqk ↦ ?_⟩
    exact hex.choose_spec.2 (Or.inr ⟨k, hk, hseqk⟩)
  choose i hseq_i hi_not h_ind h_fresh using hspec
  refine ⟨fun e ↦ ⟨i e, hi_not e⟩, fun e₁ e₂ heq ↦ ?_, h_ind⟩
  have hi_eq : i e₁ = i e₂ := congrArg Subtype.val heq
  by_contra hne
  rcases lt_or_gt_of_ne (hidx.ne hne) with hlt | hgt
  · exact h_fresh e₂ (idx e₁) hlt (hi_eq ▸ hseq_i e₁)
  · exact h_fresh e₁ (idx e₂) hgt (hi_eq.symm ▸ hseq_i e₂)

private lemma spanning_empty_restrict_of_subset_loops {α : Type u} {M : Matroid α}
    {R : Set α} (hR : R ⊆ M.E) (hloops : R ⊆ M.loops) :
    (M ↾ R).Spanning ∅ := by
  rw [Matroid.spanning_iff_closure_eq (empty_subset _), Matroid.closure_empty,
    Matroid.restrict_loops_eq hR, Matroid.restrict_ground_eq,
    inter_eq_self_of_subset_right hloops]

private lemma restrict_contractTo_eq_contractTo_restrict {α : Type u} (M : Matroid α)
    {E E' Ep' Ec' Ec : Set α} (hME : M.E = E) (hEp' : Ep' ⊆ E) (hdj : Disjoint Ep' Ec')
    (hun : Ep' ∪ Ec' = E') (hEc : Ec = E \ Ep') :
    (M ↾ E').contractTo Ec' = (M.contractTo Ec) ↾ Ec' := by
  have h1 : M.E \ Ec = Ep' := by
    rw [hME, hEc, Set.sdiff_sdiff_right_self, inter_eq_self_of_subset_right hEp']
  have h2 : (M ↾ E').E \ Ec' = Ep' := by
    rw [Matroid.restrict_ground_eq, ← hun, union_sdiff_cancel_right hdj.inter_eq.subset]
  rw [Matroid.contractTo_def, Matroid.contractTo_def, h1, h2,
    Matroid.contract_restrict_eq_restrict_contract M hdj, union_comm Ec' Ep', hun]

private lemma restrict_packingCoveringOn_of_countable {α : Type u} {ι : Type v}
    {M : ι → Matroid α} {E : Set α} (hM : ∀ i, IsFinitaryCofinitarySum (M i))
    {E' : Set α} (hE'_sub : E' ⊆ E) {Θ' : Set ι} (hΘ'c : Θ'.Countable)
    (hcnt_pc : ∀ {ι₀ : Type} [Countable ι₀] [Nonempty ι₀] (M' : ι₀ → Matroid α) (E' : Set α),
      E' ⊆ E → (∀ i, (M' i).E = E') → (∀ i, IsFinitaryCofinitarySum (M' i)) →
      HasPackingCoveringFamily M' E') :
    ∃ Ep' Ec' : Set α, Disjoint Ep' Ec' ∧ Ep' ∪ Ec' = E' ∧
      (∃ S' : ι → Set α, Pairwise (Disjoint on S') ∧
        (∀ i ∈ Θ', (M i ↾ Ep').Spanning (S' i)) ∧ (∀ i ∉ Θ', S' i = ∅)) ∧
      (∃ I' : ι → Set α, (⋃ i, I' i) = Ec' ∧
        (∀ i ∈ Θ', ((M i ↾ E').contractTo Ec').Indep (I' i)) ∧ (∀ i ∉ Θ', I' i = ∅)) := by
  classical
  by_cases hne : Θ'.Nonempty
  · have : Countable ↥Θ' := hΘ'c.to_subtype
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat ↥Θ'
    let ι₀ : Type := ↥(Set.range f)
    let e₀ : ↥Θ' ≃ ι₀ := Equiv.ofInjective f hf
    have : Nonempty ↥Θ' := hne.to_subtype
    have : Nonempty ι₀ := ⟨e₀ ‹Nonempty ↥Θ'›.some⟩
    let M' : ι₀ → Matroid α := fun j ↦ (M (e₀.symm j).1) ↾ E'
    have hpc₀ := hcnt_pc M' E' hE'_sub (fun _ ↦ Matroid.restrict_ground_eq)
      (fun j ↦ (hM _).restrict E')
    obtain ⟨_, Ep', Ec', hdj', hun', ⟨S₀, hS₀dj, hS₀sp⟩, ⟨I₀, hI₀cov, hI₀ind⟩⟩ :=
      (hasPackingCoveringFamily_def M' E').mp hpc₀
    have hEp'_sub : Ep' ⊆ E' := hun' ▸ subset_union_left
    let S' : ι → Set α := fun i ↦ if hi : i ∈ Θ' then S₀ (e₀ ⟨i, hi⟩) else ∅
    let I' : ι → Set α := fun i ↦ if hi : i ∈ Θ' then I₀ (e₀ ⟨i, hi⟩) else ∅
    refine ⟨Ep', Ec', hdj', hun',
      ⟨S', ?_, ?_, fun i hi ↦ by dsimp only [S']; split_ifs; rfl⟩,
      ⟨I', ?_, ?_, fun i hi ↦ by dsimp only [I']; split_ifs; rfl⟩⟩
    · intro i j hij
      change Disjoint (S' i) (S' j)
      dsimp only [S']
      split_ifs with hi hj
      · exact hS₀dj fun h ↦ hij (congrArg Subtype.val (e₀.injective h))
      · exact disjoint_empty _
      · exact empty_disjoint _
      · exact empty_disjoint _
    · intro i hi
      dsimp only [S']
      split_ifs
      have hsp := hS₀sp (e₀ ⟨i, hi⟩)
      have hres : (M' (e₀ ⟨i, hi⟩)) ↾ Ep' = M i ↾ Ep' := by
        simp only [M', Equiv.symm_apply_apply]
        exact Matroid.restrict_restrict_eq (M i) hEp'_sub
      rwa [hres] at hsp
    · refine Subset.antisymm (iUnion_subset fun i ↦ ?_) fun e he ↦ ?_
      · dsimp only [I']
        split_ifs with hi
        · exact hI₀cov ▸ subset_iUnion I₀ (e₀ ⟨i, hi⟩)
        · exact empty_subset _
      · obtain ⟨j, hj⟩ := mem_iUnion.mp (hI₀cov ▸ he)
        refine mem_iUnion.mpr ⟨(e₀.symm j).1, ?_⟩
        dsimp only [I']
        split_ifs with hmem
        · rwa [Subtype.coe_eta, Equiv.apply_symm_apply]
        · exact False.elim (hmem (e₀.symm j).2)
    · intro i hi
      dsimp only [I']
      split_ifs
      have hind := hI₀ind (e₀ ⟨i, hi⟩)
      simpa [M'] using hind
  · refine ⟨E', ∅, disjoint_empty E', union_empty E',
      ⟨fun _ ↦ ∅, fun _ _ _ ↦ disjoint_empty ∅,
        fun i hi ↦ False.elim (hne ⟨i, hi⟩), fun _ _ ↦ rfl⟩,
      ⟨fun _ ↦ ∅, iUnion_empty, fun i hi ↦ False.elim (hne ⟨i, hi⟩), fun _ _ ↦ rfl⟩⟩

/-- **Countable-index reduction for Packing/Covering**: if `HasPackingCoveringFamily` holds for
all countable nonempty index types `ι₀ : Type` on subsets `E' ⊆ E`, then it holds for any index
type `ι : Type v` on a countable common ground set `E`. -/
theorem hasPackingCoveringFamily_of_countable_index {α : Type u} {ι : Type v}
    {M : ι → Matroid α} {E : Set α} (hE : ∀ i, (M i).E = E) (hEc : E.Countable)
    (hM : ∀ i, IsFinitaryCofinitarySum (M i))
    (hcnt_pc : ∀ {ι₀ : Type} [Countable ι₀] [Nonempty ι₀] (M' : ι₀ → Matroid α) (E' : Set α),
      E' ⊆ E → (∀ i, (M' i).E = E') → (∀ i, IsFinitaryCofinitarySum (M' i)) →
      HasPackingCoveringFamily M' E') :
    HasPackingCoveringFamily M E := by
  classical
  let E' : Set α := {e ∈ E | ({i : ι | (M i).Indep {e}}).Countable}
  let Θ' : Set ι := {i : ι | ∃ e ∈ E', (M i).Indep {e}}
  have hE'_sub : E' ⊆ E := fun _ h ↦ h.1
  have hE'c : E'.Countable := hEc.mono hE'_sub
  have hΘ'_eq : Θ' = ⋃ e ∈ E', {i : ι | (M i).Indep {e}} := by
    ext i
    simp [Θ']
  have hΘ'c : Θ'.Countable := hΘ'_eq ▸ hE'c.biUnion fun _ he ↦ he.2
  obtain ⟨Ep', Ec', hdj', hun', ⟨S', hS'dj, hS'sp, hS'out⟩, ⟨I', hI'cov, hI'ind, hI'out⟩⟩ :=
    restrict_packingCoveringOn_of_countable hM hE'_sub hΘ'c hcnt_pc
  have hEp'_sub : Ep' ⊆ E := (hun' ▸ subset_union_left).trans hE'_sub
  have h_unc : ∀ e ∈ E \ E', ¬ ({i : ι | (M i).Indep {e}}).Countable := by
    rintro e ⟨heE, henot⟩ hc
    exact henot ⟨heE, hc⟩
  obtain ⟨g, hg_inj, hg_ind⟩ :=
    exists_inj_outside_of_uncountable M Θ' (hEc.mono Set.sdiff_subset) hΘ'c h_unc
  let Ep : Set α := Ep'
  let Ec : Set α := E \ Ep'
  have hloops_out : ∀ i ∉ Θ', E' ⊆ (M i).loops := by
    intro i hi e heE'
    rw [← Matroid.isLoop_iff, ← Matroid.singleton_not_indep (hE i ▸ hE'_sub heE')]
    exact fun hind ↦ hi ⟨e, heE', hind⟩
  let I : ι → Set α :=
    fun i ↦ if i ∈ Θ' then I' i else {e : α | ∃ he : e ∈ E \ E', (g ⟨e, he⟩).1 = i}
  refine (hasPackingCoveringFamily_def M E).mpr
    ⟨hE, Ep, Ec, disjoint_sdiff_self_right, union_sdiff_cancel hEp'_sub, ⟨S', hS'dj, fun i ↦ ?_⟩,
      ⟨I, ?_, fun i ↦ ?_⟩⟩
  · by_cases hi : i ∈ Θ'
    · exact hS'sp i hi
    · rw [hS'out i hi]
      exact spanning_empty_restrict_of_subset_loops (hE i ▸ hEp'_sub)
        ((hun' ▸ subset_union_left).trans (hloops_out i hi))
  · refine Subset.antisymm (iUnion_subset fun i ↦ ?_) fun e heEc ↦ ?_
    · dsimp only [I]
      split_ifs with hi
      · have hsub : I' i ⊆ Ec' := hI'cov ▸ subset_iUnion I' i
        exact hsub.trans fun x hx ↦
          ⟨hE'_sub (hun'.subset (Or.inr hx)), hdj'.notMem_of_mem_right hx⟩
      · rintro x ⟨⟨hxE, hxnot⟩, _⟩
        exact ⟨hxE, fun hep ↦ hxnot (hun'.subset (Or.inl hep))⟩
    · by_cases heE' : e ∈ E'
      · have heEc' : e ∈ Ec' := by
          have heun : e ∈ Ep' ∪ Ec' := hun'.symm ▸ heE'
          exact heun.resolve_left heEc.2
        obtain ⟨i, hiI⟩ := mem_iUnion.mp (hI'cov ▸ heEc')
        have hiΘ' : i ∈ Θ' := by
          by_contra hnot
          have heq := hI'out i hnot
          rw [heq] at hiI
          exact hiI
        refine mem_iUnion.mpr ⟨i, ?_⟩
        dsimp only [I]
        split_ifs
        exact hiI
      · have he_diff : e ∈ E \ E' := ⟨heEc.1, heE'⟩
        refine mem_iUnion.mpr ⟨(g ⟨e, he_diff⟩).1, ?_⟩
        dsimp only [I]
        split_ifs with hmem
        · exact False.elim ((g ⟨e, he_diff⟩).2 hmem)
        · exact ⟨he_diff, rfl⟩
  · dsimp only [I]
    split_ifs with hi
    · have heq := restrict_contractTo_eq_contractTo_restrict (M i) (hE i) hEp'_sub hdj' hun' rfl
      have hind := hI'ind i hi
      rw [heq] at hind
      exact hind.of_restrict
    · set S_i : Set α := {e : α | ∃ he : e ∈ E \ E', (g ⟨e, he⟩).1 = i}
      by_cases hne : S_i.Nonempty
      · obtain ⟨e, he_diff, hge⟩ := hne
        have hsingleton : S_i = {e} := by
          ext e'
          refine ⟨fun ⟨he'_diff, hge'⟩ ↦ ?_, fun heq ↦ heq ▸ ⟨he_diff, hge⟩⟩
          have hsub_eq : (⟨e', he'_diff⟩ : ↥(E \ E')) = ⟨e, he_diff⟩ :=
            hg_inj (Subtype.ext (hge'.trans hge.symm))
          exact congrArg Subtype.val hsub_eq
        rw [hsingleton]
        have hcon_eq : (M i).contractTo Ec = (M i) ↾ Ec := by
          have h1 : (M i).E \ Ec = Ep' := by
            rw [hE i, Set.sdiff_sdiff_right_self, inter_eq_self_of_subset_right hEp'_sub]
          have hEp'_loops : Ep' ⊆ (M i).loops :=
            (hun' ▸ subset_union_left).trans (hloops_out i hi)
          rw [Matroid.contractTo_def, h1, Matroid.contract_eq_delete_of_subset_loops hEp'_loops,
            Matroid.delete_eq_restrict, hE i]
        rw [hcon_eq, Matroid.restrict_indep_iff]
        have he_ind : (M i).Indep {e} := by
          simpa [hge] using hg_ind ⟨e, he_diff⟩
        have he_sub : ({e} : Set α) ⊆ Ec :=
          singleton_subset_iff.mpr ⟨he_diff.1, fun hep ↦ he_diff.2 (hun'.subset (Or.inl hep))⟩
        exact ⟨he_ind, he_sub⟩
      · rw [not_nonempty_iff_eq_empty.mp hne]
        exact Matroid.empty_indep _

end CountableIndexReduction

/-! ### 2. Reduction to Finitary-Left Intersection and Main Equivalence (`L632–668`) -/

section FinitaryReduction

/-- **Reduction of Packing/Covering to Finitary-Left Intersection**: if
`M₀.HasIntersectionProperty N₀` holds whenever `M₀` is finitary, `N₀` lies in `𝔉 ⊕ 𝔉*`,
`M₀.E = N₀.E`, and `M₀.E` is countable, then `HasPackingCoveringFamily M E` holds for every family
`M : ι → Matroid α` of `𝔉 ⊕ 𝔉*` matroids on a countable common ground set `E`. -/
theorem hasPackingCoveringFamily_of_finitary_intersection {α : Type u} {ι : Type v}
    {M : ι → Matroid α} {E : Set α} (hE : ∀ i, (M i).E = E) (hEc : E.Countable)
    (hM : ∀ i, IsFinitaryCofinitarySum (M i))
    (hfin : ∀ {β : Type u} {M₀ N₀ : Matroid β},
      M₀.Finitary → IsFinitaryCofinitarySum N₀ →
      M₀.E = N₀.E → M₀.E.Countable → M₀.HasIntersectionProperty N₀) :
    HasPackingCoveringFamily M E := by
  refine hasPackingCoveringFamily_of_countable_index hE hEc hM
    fun {ι₀} _ _ M' E' hE'_sub hE' hM' ↦ ?_
  rw [hasPackingCoveringFamily_iff_hasPackingCovering,
    Matroid.hasPackingCovering_iff_hasIntersectionProperty hE']
  apply Matroid.HasIntersectionProperty.symm
  have hground : (Matroid.fiberPartition E' ι₀).E = (Matroid.indexedSum M').E :=
    (Matroid.fiberPartition_ground E' ι₀).trans (Matroid.indexedSum_ground_of_forall_eq hE').symm
  have hground_c : (Matroid.fiberPartition E' ι₀).E.Countable := by
    rw [Matroid.fiberPartition_ground]
    exact (hEc.mono hE'_sub).prod countable_univ
  exact hfin (Matroid.instFinitaryFiberPartition E' ι₀)
    (isFinitaryCofinitarySum_indexedSum M' hM') hground hground_c

/-- **Recovery of Matroid Intersection from Packing/Covering**:
`HasPackingCoveringFamily (fun b : Bool ↦ cond b M N✶) M.E` implies
`M.HasIntersectionProperty N`. -/
theorem hasIntersectionProperty_of_hasPackingCoveringFamily {α : Type u} {M N : Matroid α}
    (hpc : HasPackingCoveringFamily (fun b : Bool ↦ cond b M N✶) M.E) :
    M.HasIntersectionProperty N :=
  ((hasPackingCoveringFamily_iff_hasPackingCovering _ _).mp hpc).hasIntersectionProperty_of_dual

/-- **Recovery of `𝔉 ⊕ 𝔉*` Matroid Intersection from `Bool`-Indexed Packing/Covering**: given
`M, N` in `𝔉 ⊕ 𝔉*` with `M.E = N.E`, any `Bool`-indexed packing/covering property on `M.E` for
`𝔉 ⊕ 𝔉*` implies `M.HasIntersectionProperty N`. -/
theorem hasIntersectionProperty_of_packingCovering_bool {α : Type u} {M N : Matroid α}
    (hM : IsFinitaryCofinitarySum M) (hN : IsFinitaryCofinitarySum N) (hE : M.E = N.E)
    (hpc : ∀ (F : Bool → Matroid α), (∀ b, (F b).E = M.E) →
      (∀ b, IsFinitaryCofinitarySum (F b)) → HasPackingCoveringFamily F M.E) :
    M.HasIntersectionProperty N := by
  have hFE : ∀ b : Bool, (cond b M N✶).E = M.E := fun b ↦ by cases b <;> simp [hE]
  have hFM : ∀ b : Bool, IsFinitaryCofinitarySum (cond b M N✶) := fun b ↦ by
    cases b
    · exact hN.dual
    · exact hM
  exact hasIntersectionProperty_of_hasPackingCoveringFamily (hpc _ hFE hFM)

/-- **Reduction of `𝔉 ⊕ 𝔉*` Matroid Intersection to Finitary-Left Intersection**: if
`M₀.HasIntersectionProperty N₀` holds whenever `M₀` is finitary, `N₀` lies in `𝔉 ⊕ 𝔉*`,
`M₀.E = N₀.E`, and `M₀.E` is countable, then `M.HasIntersectionProperty N` holds whenever `M` and
`N` lie in `𝔉 ⊕ 𝔉*` with `M.E = N.E` countable. -/
theorem hasIntersectionProperty_of_finitary_intersection {α : Type u} {M N : Matroid α}
    (hM : IsFinitaryCofinitarySum M) (hN : IsFinitaryCofinitarySum N) (hE : M.E = N.E)
    (hEc : M.E.Countable)
    (hfin : ∀ {β : Type u} {M₀ N₀ : Matroid β},
      M₀.Finitary → IsFinitaryCofinitarySum N₀ →
      M₀.E = N₀.E → M₀.E.Countable → M₀.HasIntersectionProperty N₀) :
    M.HasIntersectionProperty N :=
  hasIntersectionProperty_of_packingCovering_bool hM hN hE fun _ hFE hFM ↦
    hasPackingCoveringFamily_of_finitary_intersection hFE hEc hFM hfin

/-- **Combined Finitary-Left Reduction**: the finitary-left countable intersection property for
`𝔉 ⊕ 𝔉*` implies both the packing/covering property for arbitrary families of `𝔉 ⊕ 𝔉*` matroids on
a countable common ground set and the matroid intersection property for pairs of `𝔉 ⊕ 𝔉*` matroids
on a countable common ground set. -/
theorem packingCovering_and_intersection_of_finitary_intersection
    (hfin : ∀ {β : Type u} {M₀ N₀ : Matroid β},
      M₀.Finitary → IsFinitaryCofinitarySum N₀ →
      M₀.E = N₀.E → M₀.E.Countable → M₀.HasIntersectionProperty N₀) :
    (∀ {α : Type u} {ι : Type v} (M : ι → Matroid α) (E : Set α),
      (∀ i, (M i).E = E) → E.Countable → (∀ i, IsFinitaryCofinitarySum (M i)) →
      HasPackingCoveringFamily M E) ∧
    (∀ {α : Type u} (M N : Matroid α),
      IsFinitaryCofinitarySum M → IsFinitaryCofinitarySum N →
      M.E = N.E → M.E.Countable → M.HasIntersectionProperty N) :=
  ⟨fun {_} {_} _ _ hE hEc hM ↦
      hasPackingCoveringFamily_of_finitary_intersection hE hEc hM hfin,
    fun {_} _ _ hM hN hE hEc ↦
      hasIntersectionProperty_of_finitary_intersection hM hN hE hEc hfin⟩

end FinitaryReduction

end Papers.arxiv_2103_14881
