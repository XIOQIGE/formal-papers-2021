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

public import Mathlib.Topology.Compactification.StoneCech
public import Papers.arxiv_2107_00050.CompactnessDefs

import Mathlib.Order.PrimeIdeal
import Mathlib.Order.Zorn
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Trace-Ideal Characterizations of $\mathcal{I}$-Compactness and $\mathcal{I}^*$-Compactness

This module formalizes the trace-ideal characterizations of $\mathcal{I}$-compactness and
$\mathcal{I}^*$-compactness from Manoranjan Singha and Sima Roy, *Compactness with ideals*
(`arXiv:2107.00050`, `main.tex`), characterizing when every
compact topological space is $\mathcal{I}$-compact (equivalently, when `StoneCech ℕ` is
$\mathcal{I}$-compact) via maximal trace ideals, and when $\mathcal{I}$-compactness implies
$\mathcal{I}^*$-compactness via cofinite trace ideals and the Mrówka–Isbell $\Psi$-space
construction.

## Main declarations

- **Maximal trace-ideal characterization** (`Papers.arxiv_2107_00050`):
  `iCompactSpace_of_compactSpace_of_exists_isMaximal_trace`,
  `iCompactSpace_stoneCech_nat_iff`,
  `forall_compactSpace_imp_iCompactSpace_iff`.
- **Cofinite trace-ideal characterization** (`Papers.arxiv_2107_00050`):
  `iStarCompactSpace_of_iCompactSpace_of_exists_trace_eq_cofinal`,
  `forall_iCompactSpace_imp_iStarCompactSpace_iff`.

## Source correspondence

- `main.tex`:
  - Section 3, final note (lines 356–358, Stone–Čech compactification of $\mathbb{N}$, maximal
    trace ideals, and cofinite trace ideals):
    `iCompactSpace_of_compactSpace_of_exists_isMaximal_trace`,
    `iCompactSpace_stoneCech_nat_iff`,
    `forall_compactSpace_imp_iCompactSpace_iff`,
    `iStarCompactSpace_of_iCompactSpace_of_exists_trace_eq_cofinal`,
    `forall_iCompactSpace_imp_iStarCompactSpace_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_00050

open Filter Set Topology

/-! ### Private ideal helpers -/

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

/-! ### Maximal trace-ideal characterization of $\mathcal{I}$-compactness -/

section MaximalTraceCharacterization

/-- If every `I`-nonthin set `K ∉ I` admits an `I`-nonthin subset `M ⊆ K` whose trace ideal
`I.trace M` is maximal, then every compact topological space is `I`-compact. -/
theorem iCompactSpace_of_compactSpace_of_exists_isMaximal_trace {I : Order.Ideal (Set ℕ)}
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hmax : ∀ K ∉ I, ∃ M ⊆ K, M ∉ I ∧ (I.trace M).IsMaximal) :
    ICompactSpace I X := by
  rw [iCompactSpace_iff]
  intro K hK x
  obtain ⟨M, hMK, hM, hMaxM⟩ := hmax K hK
  have hPrime : (I.trace M).IsPrime := @Order.Ideal.IsMaximal.isPrime _ _ (I.trace M) hMaxM
  have hProper : (I.trace M).IsProper := Order.Ideal.isProper_trace_iff.mpr hM
  let u : Ultrafilter M := Ultrafilter.ofComplNotMemIff (I.trace M).toFilter fun s ↦ by
    rw [Order.Ideal.mem_toFilter_iff, Order.Ideal.mem_toFilter_iff, compl_compl]
    refine ⟨fun hs ↦ hPrime.mem_or_compl_mem.resolve_left hs, fun hsc hs ↦ ?_⟩
    apply Order.Ideal.isProper_iff_top_notMem.mp hProper
    rw [Set.top_eq_univ, ← Set.union_compl_self s]
    exact (I.trace M).sup_mem hs hsc
  let y : M → X := fun m ↦ x ⟨m.1, hMK m.2⟩
  obtain ⟨ξ, -, hξ⟩ := isCompact_univ.ultrafilter_le_nhds (u.map y) (by simp)
  exact ⟨M, hMK, hM, ξ, hξ⟩

/-- The Stone–Čech compactification `StoneCech ℕ` of the natural numbers is `I`-compact if and
only if every `I`-nonthin set `K ∉ I` contains an `I`-nonthin subset `M ⊆ K` such that
`I.trace M` is a maximal ideal. -/
theorem iCompactSpace_stoneCech_nat_iff {I : Order.Ideal (Set ℕ)} :
    ICompactSpace I (StoneCech ℕ) ↔ ∀ K ∉ I, ∃ M ⊆ K, M ∉ I ∧ (I.trace M).IsMaximal := by
  refine ⟨fun hSC K hK ↦ ?_, iCompactSpace_of_compactSpace_of_exists_isMaximal_trace⟩
  obtain ⟨M, hMK, hM, ξ, hlim⟩ :=
    (iCompactSpace_iff.mp hSC) K hK fun k ↦ stoneCechUnit k.1
  refine ⟨M, hMK, hM, ?_⟩
  have : (I.trace M).IsProper := Order.Ideal.isProper_trace_iff.mpr hM
  have hPrime : (I.trace M).IsPrime := by
    refine Order.Ideal.isPrime_of_mem_or_compl_mem ?_
    intro A
    classical
    let g : ℕ → Bool := fun n ↦ decide (n ∈ Subtype.val '' A)
    have hg : Continuous g := continuous_of_discreteTopology
    let G : StoneCech ℕ → Bool := stoneCechExtend hg
    have hcomp : (fun m : M ↦ g m.1) = G ∘ fun m : M ↦ stoneCechUnit m.1 :=
      funext fun m ↦ (stoneCechExtend_stoneCechUnit hg m.1).symm
    have hlimG : Filter.Tendsto (fun m : M ↦ g m.1) (I.trace M).toFilter (𝓝 (G ξ)) :=
      hcomp ▸ ((continuous_stoneCechExtend hg).tendsto ξ).comp hlim
    have hexc : {m : M | g m.1 ∉ ({G ξ} : Set Bool)} ∈ I.trace M :=
      Order.Ideal.tendsto_toFilter_iff.mp hlimG {G ξ} (IsOpen.mem_nhds (isOpen_discrete _) rfl)
    cases hb : G ξ with
    | false =>
      have hsub : A ⊆ {m : M | g m.1 ∉ ({G ξ} : Set Bool)} := fun m hmA hmem_eq ↦ by
        rw [Set.mem_singleton_iff, hb] at hmem_eq
        have htrue : decide (m.1 ∈ Subtype.val '' A) = true :=
          decide_eq_true ⟨m, hmA, rfl⟩
        exact Bool.noConfusion (htrue.symm.trans hmem_eq)
      exact Or.inl ((I.trace M).lower hsub hexc)
    | true =>
      have hsub : Aᶜ ⊆ {m : M | g m.1 ∉ ({G ξ} : Set Bool)} := fun m hmAc hmem_eq ↦ by
        rw [Set.mem_singleton_iff, hb] at hmem_eq
        have hnotMem : m.1 ∉ Subtype.val '' A := fun ⟨m', hm'A, hm'eq⟩ ↦
          hmAc (Subtype.ext hm'eq ▸ hm'A)
        exact Bool.noConfusion ((decide_eq_false hnotMem).symm.trans hmem_eq)
      exact Or.inr ((I.trace M).lower hsub hexc)
  exact @Order.Ideal.IsPrime.isMaximal _ _ (I.trace M) hPrime

/-- Every compact topological space `X : Type u` is `I`-compact if and only if every `I`-nonthin
set `K ∉ I` contains an `I`-nonthin subset `M ⊆ K` such that `I.trace M` is a maximal ideal. -/
theorem forall_compactSpace_imp_iCompactSpace_iff.{u} {I : Order.Ideal (Set ℕ)} :
    (∀ (X : Type u) [TopologicalSpace X] [CompactSpace X], ICompactSpace I X) ↔
      ∀ K ∉ I, ∃ M ⊆ K, M ∉ I ∧ (I.trace M).IsMaximal := by
  refine ⟨fun h ↦ ?_,
    fun h _ _ _ ↦ iCompactSpace_of_compactSpace_of_exists_isMaximal_trace h⟩
  let e : ULift.{u, 0} (StoneCech ℕ) ≃ₜ StoneCech ℕ := Homeomorph.ulift.{u, 0}
  have : CompactSpace (ULift.{u, 0} (StoneCech ℕ)) := e.symm.compactSpace
  exact iCompactSpace_stoneCech_nat_iff.mp
    ((iCompactSpace_iff_of_homeomorph e).mp (h (ULift.{u, 0} (StoneCech ℕ))))

end MaximalTraceCharacterization

/-! ### Mrówka–Isbell $\Psi$-space construction and cofinite-trace characterization -/

private lemma trace_eq_cofinal_iff_forall_subset_finite {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {M : Set ℕ} (hM : M ∉ I) :
    I.trace M = Order.Ideal.cofinal M ↔ ∀ A ⊆ M, A ∈ I → A.Finite := by
  rw [← Order.Ideal.trace_cofinal_eq_cofinal (IsAdmissible.isCofinal_of_notMem hM)]
  refine ⟨fun heq A hAM hAI ↦ ?_, fun hfin ↦ le_antisymm (fun A' hA' ↦ ?_) ?_⟩
  · let A' : Set M := Subtype.val ⁻¹' A
    have himg : Subtype.val '' A' = A := Set.image_preimage_eq_iff.mpr (hAM.trans (by simp))
    have hmem : A' ∈ (Order.Ideal.cofinal ℕ).trace M := heq ▸ Order.Ideal.mem_trace_iff.mpr
      (himg.symm ▸ hAI)
    exact Order.Ideal.mem_cofinal_nat_iff.mp (himg ▸ Order.Ideal.mem_trace_iff.mp hmem)
  · rw [Order.Ideal.mem_trace_iff, Order.Ideal.mem_cofinal_nat_iff]
    exact hfin (Subtype.val '' A') (Subtype.coe_image_subset M A')
      (Order.Ideal.mem_trace_iff.mp hA')
  · exact Order.Ideal.trace_mono
      (Order.Ideal.isDAdmissible_iff_cofinal_le.mp IsAdmissible.isDAdmissible) M

private inductive PsiCompact (K : Set ℕ) (𝒜 : Set (Set ℕ)) : Type
  | base (k : K)
  | branch (A : 𝒜)
  | infty

private def psiIsOpen {K : Set ℕ} {𝒜 : Set (Set ℕ)} (U : Set (PsiCompact K 𝒜)) : Prop :=
  (∀ A : 𝒜, PsiCompact.branch A ∈ U →
      {k : K | k.1 ∈ A.1 ∧ PsiCompact.base k ∉ U}.Finite) ∧
    (PsiCompact.infty ∈ U →
      {A : 𝒜 | PsiCompact.branch A ∉ U}.Finite ∧
        ∃ (S : Finset 𝒜) (F : Set K), F.Finite ∧
          ∀ k : K, PsiCompact.base k ∉ U → k ∈ F ∨ ∃ A ∈ S, k.1 ∈ A.1)

private instance instTopologicalSpacePsiCompact (K : Set ℕ) (𝒜 : Set (Set ℕ)) :
    TopologicalSpace (PsiCompact K 𝒜) where
  IsOpen := psiIsOpen
  isOpen_univ := ⟨fun _ _ ↦ by simp, fun _ ↦ ⟨by simp, ∅, ∅, Set.finite_empty, by simp⟩⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun A ⟨hAU, hAV⟩ ↦ ?_, fun ⟨hinfU, hinfV⟩ ↦ ⟨?_, ?_⟩⟩
    · refine ((hU.1 A hAU).union (hV.1 A hAV)).subset fun k ⟨hkA, hkUV⟩ ↦ ?_
      by_cases hkU : PsiCompact.base k ∈ U
      · exact Or.inr ⟨hkA, fun hkV ↦ hkUV ⟨hkU, hkV⟩⟩
      · exact Or.inl ⟨hkA, hkU⟩
    · obtain ⟨hbrU, _⟩ := hU.2 hinfU
      obtain ⟨hbrV, _⟩ := hV.2 hinfV
      refine (hbrU.union hbrV).subset fun A hAUV ↦ ?_
      by_cases hAU : PsiCompact.branch A ∈ U
      · exact Or.inr fun hAV ↦ hAUV ⟨hAU, hAV⟩
      · exact Or.inl hAU
    · obtain ⟨_, S₁, F₁, hF₁, hcov₁⟩ := hU.2 hinfU
      obtain ⟨_, S₂, F₂, hF₂, hcov₂⟩ := hV.2 hinfV
      classical
      refine ⟨S₁ ∪ S₂, F₁ ∪ F₂, hF₁.union hF₂, fun k hkUV ↦ ?_⟩
      by_cases hkU : PsiCompact.base k ∈ U
      · rcases hcov₂ k (fun hkV ↦ hkUV ⟨hkU, hkV⟩) with hkF₂ | ⟨A, hAS₂, hkA⟩
        · exact Or.inl (Or.inr hkF₂)
        · exact Or.inr ⟨A, Finset.mem_union_right S₁ hAS₂, hkA⟩
      · rcases hcov₁ k hkU with hkF₁ | ⟨A, hAS₁, hkA⟩
        · exact Or.inl (Or.inl hkF₁)
        · exact Or.inr ⟨A, Finset.mem_union_left S₂ hAS₁, hkA⟩
  isOpen_sUnion 𝒰 h𝒰 := by
    refine ⟨fun A ⟨U, hU𝒰, hAU⟩ ↦ ?_, fun ⟨U, hU𝒰, hinfU⟩ ↦ ⟨?_, ?_⟩⟩
    · exact ((h𝒰 U hU𝒰).1 A hAU).subset fun k ⟨hkA, hknot⟩ ↦
        ⟨hkA, fun hkU ↦ hknot (Set.mem_sUnion_of_mem hkU hU𝒰)⟩
    · obtain ⟨hbrU, _⟩ := (h𝒰 U hU𝒰).2 hinfU
      exact hbrU.subset fun A hAnot hAU ↦ hAnot (Set.mem_sUnion_of_mem hAU hU𝒰)
    · obtain ⟨_, S, F, hF, hcov⟩ := (h𝒰 U hU𝒰).2 hinfU
      exact ⟨S, F, hF, fun k hknot ↦
        hcov k fun hkU ↦ hknot (Set.mem_sUnion_of_mem hkU hU𝒰)⟩

private lemma tendsto_const_of_subtype_eq {I : Order.Ideal (Set ℕ)} {X : Type*}
    [TopologicalSpace X] {L M : Set ℕ} (hML : M ⊆ L) {z : L → X} {c : X}
    (hc : ∀ m : M, z ⟨m.1, hML m.2⟩ = c) :
    Filter.Tendsto (fun m : M ↦ z ⟨m.1, hML m.2⟩) (I.trace M).toFilter (𝓝 c) :=
  (funext hc) ▸ tendsto_const_nhds

private lemma isICompactSpace_psiCompact {I : Order.Ideal (Set ℕ)} (K : Set ℕ)
    (𝒜 : Set (Set ℕ)) : ICompactSpace I (PsiCompact K 𝒜) := by
  rw [iCompactSpace_iff]
  intro L hL z
  let L₁ : Set ℕ := Subtype.val '' {l : L | z l = .infty}
  let L₂ : Set ℕ := Subtype.val '' {l : L | ∃ A : 𝒜, z l = .branch A}
  let L₃ : Set ℕ := Subtype.val '' {l : L | ∃ k : K, z l = .base k}
  have hcov : L ⊆ L₁ ∪ L₂ ∪ L₃ := fun n hnL ↦ by
    cases hzn : z ⟨n, hnL⟩ with
    | infty => exact Or.inl (Or.inl ⟨⟨n, hnL⟩, hzn, rfl⟩)
    | branch A => exact Or.inl (Or.inr ⟨⟨n, hnL⟩, ⟨A, hzn⟩, rfl⟩)
    | base k => exact Or.inr ⟨⟨n, hnL⟩, ⟨k, hzn⟩, rfl⟩
  have hor : L₁ ∉ I ∨ L₂ ∉ I ∨ L₃ ∉ I := by
    by_contra hall
    push Not at hall
    exact hL (I.lower hcov (I.sup_mem (I.sup_mem hall.1 hall.2.1) hall.2.2))
  rcases hor with hL₁ | hL₂ | hL₃
  · have hL₁L : L₁ ⊆ L := Subtype.coe_image_subset L _
    refine ⟨L₁, hL₁L, hL₁, .infty, tendsto_const_of_subtype_eq hL₁L fun m ↦ ?_⟩
    obtain ⟨l, hl, hlm⟩ := m.2
    have hle : l = ⟨m.1, hL₁L m.2⟩ := Subtype.ext hlm
    exact hle ▸ hl
  · have hL₂L : L₂ ⊆ L := Subtype.coe_image_subset L _
    have hexA : ∀ m : L₂, ∃ A : 𝒜, z ⟨m.1, hL₂L m.2⟩ = .branch A := fun m ↦ by
      obtain ⟨l, hl, hlm⟩ := m.2
      have hle : l = ⟨m.1, hL₂L m.2⟩ := Subtype.ext hlm
      exact hle ▸ hl
    choose f hf using hexA
    let M_br : 𝒜 → Set ℕ := fun A ↦ Subtype.val '' {m : L₂ | f m = A}
    by_cases hfib : ∃ A : 𝒜, M_br A ∉ I
    · obtain ⟨A, hMA⟩ := hfib
      have hMAL₂ : M_br A ⊆ L₂ := Subtype.coe_image_subset L₂ _
      refine ⟨M_br A, hMAL₂.trans hL₂L, hMA, .branch A,
        tendsto_const_of_subtype_eq (hMAL₂.trans hL₂L) fun m ↦ ?_⟩
      obtain ⟨m', hm'f, hm'eq⟩ := m.2
      have heq : m' = ⟨m.1, hMAL₂ m.2⟩ := Subtype.ext hm'eq
      exact (hf ⟨m.1, hMAL₂ m.2⟩).trans (congrArg PsiCompact.branch (heq ▸ hm'f))
    · push Not at hfib
      refine ⟨L₂, hL₂L, hL₂, .infty,
        Order.Ideal.tendsto_toFilter_iff_isOpen.mpr fun U hU hinf ↦ ?_⟩
      rw [Order.Ideal.mem_trace_iff]
      obtain ⟨hbr_fin, _⟩ := hU.2 hinf
      refine I.lower ?_ (biUnion_finset_mem I hbr_fin.toFinset M_br fun A _ ↦ hfib A)
      rintro _ ⟨m, hmnot, rfl⟩
      have hbr_not : PsiCompact.branch (f m) ∉ U := by rwa [← hf m]
      exact Set.mem_biUnion (hbr_fin.mem_toFinset.mpr hbr_not) ⟨m, rfl, rfl⟩
  · have hL₃L : L₃ ⊆ L := Subtype.coe_image_subset L _
    have hexk : ∀ m : L₃, ∃ k : K, z ⟨m.1, hL₃L m.2⟩ = .base k := fun m ↦ by
      obtain ⟨l, hl, hlm⟩ := m.2
      have hle : l = ⟨m.1, hL₃L m.2⟩ := Subtype.ext hlm
      exact hle ▸ hl
    choose g hg using hexk
    let N_bs : K → Set ℕ := fun k ↦ Subtype.val '' {m : L₃ | g m = k}
    by_cases hfibk : ∃ k : K, N_bs k ∉ I
    · obtain ⟨k, hNk⟩ := hfibk
      have hNkL₃ : N_bs k ⊆ L₃ := Subtype.coe_image_subset L₃ _
      refine ⟨N_bs k, hNkL₃.trans hL₃L, hNk, .base k,
        tendsto_const_of_subtype_eq (hNkL₃.trans hL₃L) fun m ↦ ?_⟩
      obtain ⟨m', hm'g, hm'eq⟩ := m.2
      have heq : m' = ⟨m.1, hNkL₃ m.2⟩ := Subtype.ext hm'eq
      exact (hg ⟨m.1, hNkL₃ m.2⟩).trans (congrArg PsiCompact.base (heq ▸ hm'g))
    · push Not at hfibk
      let P_br : 𝒜 → Set ℕ := fun A ↦ Subtype.val '' {m : L₃ | (g m).1 ∈ A.1}
      by_cases hbr : ∃ A : 𝒜, P_br A ∉ I
      · obtain ⟨A, hPA⟩ := hbr
        have hPAL₃ : P_br A ⊆ L₃ := Subtype.coe_image_subset L₃ _
        refine ⟨P_br A, hPAL₃.trans hL₃L, hPA, .branch A,
          Order.Ideal.tendsto_toFilter_iff_isOpen.mpr fun U hU hAU ↦ ?_⟩
        rw [Order.Ideal.mem_trace_iff]
        have hfin := hU.1 A hAU
        refine I.lower ?_ (biUnion_finset_mem I hfin.toFinset N_bs fun k _ ↦ hfibk k)
        rintro _ ⟨m, hmnot, rfl⟩
        obtain ⟨m', hm'A, hm'eq⟩ := m.2
        have heq : m' = ⟨m.1, hPAL₃ m.2⟩ := Subtype.ext hm'eq
        have hgnot : PsiCompact.base (g m') ∉ U := by rw [← hg m', heq]; exact hmnot
        exact Set.mem_biUnion (hfin.mem_toFinset.mpr ⟨hm'A, hgnot⟩) ⟨m', rfl, hm'eq⟩
      · push Not at hbr
        refine ⟨L₃, hL₃L, hL₃, .infty,
          Order.Ideal.tendsto_toFilter_iff_isOpen.mpr fun U hU hinf ↦ ?_⟩
        rw [Order.Ideal.mem_trace_iff]
        obtain ⟨_, S, F, hF, hcovU⟩ := hU.2 hinf
        refine I.lower ?_
          (I.sup_mem (biUnion_finset_mem I hF.toFinset N_bs fun k _ ↦ hfibk k)
            (biUnion_finset_mem I S P_br fun A _ ↦ hbr A))
        rintro _ ⟨m, hmnot, rfl⟩
        rcases hcovU (g m) (hg m ▸ hmnot) with hgmF | ⟨A, hAS, hgmA⟩
        · exact Or.inl (Set.mem_biUnion (hF.mem_toFinset.mpr hgmF) ⟨m, rfl, rfl⟩)
        · exact Or.inr (Set.mem_biUnion hAS ⟨m, hgmA, rfl⟩)

private lemma not_iStarCompactSpace_psiCompact {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {K : Set ℕ} (hK : K ∉ I) {𝒜 : Set (Set ℕ)}
    (h𝒜_I : ∀ A ∈ 𝒜, A ∈ I) (h𝒜_ad : 𝒜.Pairwise fun A B ↦ (A ∩ B).Finite)
    (h𝒜_max : ∀ P ⊆ K, P ∉ I → ∃ A ∈ 𝒜, (P ∩ A).Infinite) :
    ¬ IStarCompactSpace I (PsiCompact K 𝒜) := by
  intro hStar
  obtain ⟨M, hMK, hM, ξ, hlimM⟩ := (iStarCompactSpace_iff.mp hStar) K hK PsiCompact.base
  obtain ⟨P, hPM, hdiff, hlim⟩ := (tendstoStar_trace_iff hM).mp hlimM
  have hPK : P ⊆ K := hPM.trans hMK
  have hP_notMem : P ∉ I := notMem_of_sdiff_mem hM hdiff
  have hP_inf : P.Infinite := IsAdmissible.infinite_of_notMem hP_notMem
  have : Nonempty P := hP_inf.nonempty.to_subtype
  cases ξ with
  | base k₀ =>
    have hopen : IsOpen ({PsiCompact.base k₀} : Set (PsiCompact K 𝒜)) :=
      ⟨fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    obtain ⟨p₀, hp₀⟩ :=
      Filter.mem_atTop_sets.mp (Filter.tendsto_def.mp hlim _ (hopen.mem_nhds rfl))
    have hsub : P ⊆ Set.Iio p₀.1 ∪ {k₀.1} := fun n hnP ↦ by
      by_cases hlt : n < p₀.1
      · exact Or.inl hlt
      · have heq := hp₀ ⟨n, hnP⟩ (not_lt.mp hlt)
        simp only [Set.mem_preimage, Set.mem_singleton_iff, PsiCompact.base.injEq,
          Subtype.ext_iff] at heq
        exact Or.inr heq
    exact hP_inf (((Set.finite_Iio p₀.1).union (Set.finite_singleton k₀.1)).subset hsub)
  | branch A₀ =>
    let U : Set (PsiCompact K 𝒜) :=
      {PsiCompact.branch A₀} ∪ {x | ∃ k : K, k.1 ∈ A₀.1 ∧ x = .base k}
    have hopen : IsOpen U := by
      refine ⟨fun A hA ↦ ?_, fun hinf ↦ ?_⟩
      · rcases hA with hAeq | ⟨_, _, hcontra⟩
        · simp only [Set.mem_singleton_iff, PsiCompact.branch.injEq] at hAeq
          subst hAeq
          exact Set.finite_empty.subset fun k ⟨hkA₀, hknot⟩ ↦
            hknot (Or.inr ⟨k, hkA₀, rfl⟩)
        · cases hcontra
      · rcases hinf with hcontra | ⟨_, _, hcontra⟩ <;> cases hcontra
    obtain ⟨p₀, hp₀⟩ :=
      Filter.mem_atTop_sets.mp (Filter.tendsto_def.mp hlim _ (hopen.mem_nhds (Or.inl rfl)))
    have hsub : P ⊆ Set.Iio p₀.1 ∪ A₀.1 := fun n hnP ↦ by
      by_cases hlt : n < p₀.1
      · exact Or.inl hlt
      · rcases hp₀ ⟨n, hnP⟩ (not_lt.mp hlt) with hcontra | ⟨k, hkA₀, hkeq⟩
        · cases hcontra
        · simp only [PsiCompact.base.injEq, Subtype.ext_iff] at hkeq
          exact Or.inr (hkeq ▸ hkA₀)
    exact hP_notMem (I.lower hsub
      (I.sup_mem (IsAdmissible.finite_mem (Set.finite_Iio p₀.1)) (h𝒜_I A₀.1 A₀.2)))
  | infty =>
    obtain ⟨A₀, hA₀, hPA₀_inf⟩ := h𝒜_max P hPK hP_notMem
    let a₀ : 𝒜 := ⟨A₀, hA₀⟩
    let U : Set (PsiCompact K 𝒜) :=
      ({PsiCompact.branch a₀} ∪ {x | ∃ k : K, k.1 ∈ A₀ ∧ x = .base k})ᶜ
    have hopen : IsOpen U := by
      refine ⟨fun A hAU ↦ ?_,
        fun _ ↦ ⟨?_, {a₀}, ∅, Set.finite_empty, fun k hknot ↦ ?_⟩⟩
      · have hne : A.1 ≠ A₀ :=
          fun heq ↦ hAU (Or.inl (congrArg PsiCompact.branch (Subtype.ext heq)))
        refine ((h𝒜_ad A.2 hA₀ hne).preimage Subtype.coe_injective.injOn).subset
          fun k ⟨hkA, hknot⟩ ↦ ?_
        rw [Set.mem_compl_iff, not_not] at hknot
        rcases hknot with hcontra | ⟨k', hk'A₀, hk'eq⟩
        · cases hcontra
        · simp only [PsiCompact.base.injEq] at hk'eq
          exact ⟨hkA, hk'eq ▸ hk'A₀⟩
      · refine (Set.finite_singleton a₀).subset fun A hAnot ↦ ?_
        change PsiCompact.branch A ∉ U at hAnot
        rw [Set.mem_compl_iff, not_not] at hAnot
        rcases hAnot with hAeq | ⟨_, _, hcontra⟩
        · simpa only [Set.mem_singleton_iff, PsiCompact.branch.injEq] using hAeq
        · cases hcontra
      · rw [Set.mem_compl_iff, not_not] at hknot
        rcases hknot with hcontra | ⟨k', hk'A₀, hk'eq⟩
        · cases hcontra
        · simp only [PsiCompact.base.injEq] at hk'eq
          exact Or.inr ⟨a₀, Finset.mem_singleton_self a₀, hk'eq ▸ hk'A₀⟩
    have hinf_mem : PsiCompact.infty ∈ U := by
      rintro (hcontra | ⟨_, _, hcontra⟩) <;> cases hcontra
    obtain ⟨p₀, hp₀⟩ :=
      Filter.mem_atTop_sets.mp (Filter.tendsto_def.mp hlim _ (hopen.mem_nhds hinf_mem))
    have hsub : P ∩ A₀ ⊆ Set.Iio p₀.1 := fun n ⟨hnP, hnA₀⟩ ↦ by
      by_contra hge
      exact (hp₀ ⟨n, hnP⟩ (not_lt.mp hge)) (Or.inr ⟨⟨n, hPK hnP⟩, hnA₀, rfl⟩)
    exact hPA₀_inf ((Set.finite_Iio p₀.1).subset hsub)

section CofiniteTraceCharacterization

variable {I : Order.Ideal (Set ℕ)} [IsAdmissible I]

/-- For an admissible ideal `I` on `ℕ`, if every `I`-nonthin set `K ∉ I` contains an `I`-nonthin
subset `M ⊆ K` whose trace ideal `I.trace M` equals `Order.Ideal.cofinal M`, then every
`I`-compact topological space is `I`-star compact. -/
theorem iStarCompactSpace_of_iCompactSpace_of_exists_trace_eq_cofinal {X : Type*}
    [TopologicalSpace X]
    (hcof : ∀ K ∉ I, ∃ M ⊆ K, M ∉ I ∧ I.trace M = Order.Ideal.cofinal M)
    (hX : ICompactSpace I X) : IStarCompactSpace I X := by
  rw [iStarCompactSpace_iff]
  intro K hK x
  obtain ⟨M₁, hM₁K, hM₁, htr₁⟩ := hcof K hK
  obtain ⟨M₂, hM₂M₁, hM₂, ξ, hlim⟩ :=
    (iCompactSpace_iff.mp hX) M₁ hM₁ fun m ↦ x ⟨m.1, hM₁K m.2⟩
  have hfin₁ := (trace_eq_cofinal_iff_forall_subset_finite hM₁).mp htr₁
  have htr₂ : I.trace M₂ = Order.Ideal.cofinal M₂ :=
    (trace_eq_cofinal_iff_forall_subset_finite hM₂).mpr fun A hAM₂ hAI ↦
      hfin₁ A (hAM₂.trans hM₂M₁) hAI
  rw [htr₂, Order.Ideal.toFilter_cofinal] at hlim
  exact ⟨M₂, hM₂M₁.trans hM₁K, hM₂, ξ, TendstoStar.of_tendsto_atTop_trace hM₂ hlim⟩

/-- For an admissible ideal `I` on `ℕ`, `I`-compactness implies `I`-star compactness for every
topological space `X : Type u` if and only if every `I`-nonthin set `K ∉ I` contains an
`I`-nonthin subset `M ⊆ K` satisfying `I.trace M = Order.Ideal.cofinal M`. -/
theorem forall_iCompactSpace_imp_iStarCompactSpace_iff.{u} :
    (∀ (X : Type u) [TopologicalSpace X], ICompactSpace I X → IStarCompactSpace I X) ↔
      ∀ K ∉ I, ∃ M ⊆ K, M ∉ I ∧ I.trace M = Order.Ideal.cofinal M := by
  refine ⟨?_, fun hcof _ _ hX ↦
    iStarCompactSpace_of_iCompactSpace_of_exists_trace_eq_cofinal hcof hX⟩
  intro himp
  by_contra hnot
  push Not at hnot
  obtain ⟨K, hK, hno⟩ := hnot
  have hex_inf : ∀ P ⊆ K, P ∉ I → ∃ A ⊆ P, A ∈ I ∧ A.Infinite := fun P hPK hP ↦ by
    have hne_cof := hno P hPK hP
    rw [ne_eq, trace_eq_cofinal_iff_forall_subset_finite hP] at hne_cof
    push Not at hne_cof
    exact hne_cof
  let 𝒮 : Set (Set (Set ℕ)) :=
    {𝒜 | (∀ A ∈ 𝒜, A ⊆ K ∧ A.Infinite ∧ A ∈ I) ∧
      𝒜.Pairwise fun A B ↦ (A ∩ B).Finite}
  obtain ⟨𝒜, h𝒜_max⟩ := zorn_subset 𝒮 fun c hcS hc_chain ↦
    ⟨⋃₀ c, ⟨fun A ⟨𝒜, h𝒜c, hA𝒜⟩ ↦ (hcS h𝒜c).1 A hA𝒜,
      fun A ⟨𝒜₁, h𝒜₁c, hA₁⟩ B ⟨𝒜₂, h𝒜₂c, hB₂⟩ hAB ↦
        (hc_chain.total h𝒜₁c h𝒜₂c).elim
          (fun hsub ↦ (hcS h𝒜₂c).2 (hsub hA₁) hB₂ hAB)
          fun hsub ↦ (hcS h𝒜₁c).2 hA₁ (hsub hB₂) hAB⟩,
      fun _ ↦ Set.subset_sUnion_of_mem⟩
  have h𝒜_prop : ∀ A ∈ 𝒜, A ⊆ K ∧ A.Infinite ∧ A ∈ I := h𝒜_max.prop.1
  have h𝒜_ad : 𝒜.Pairwise fun A B ↦ (A ∩ B).Finite := h𝒜_max.prop.2
  have h𝒜_hit : ∀ P ⊆ K, P ∉ I → ∃ A ∈ 𝒜, (P ∩ A).Infinite := by
    intro P hPK hP
    obtain ⟨S, hSP, hSI, hS_inf⟩ := hex_inf P hPK hP
    by_contra hfin_all
    push Not at hfin_all
    have hS_fin : ∀ A ∈ 𝒜, (S ∩ A).Finite := fun A hA ↦
      (hfin_all A hA).subset (Set.inter_subset_inter_left A hSP)
    have hS_not_mem : S ∉ 𝒜 := fun hS𝒜 ↦ hS_inf (by simpa using hS_fin S hS𝒜)
    have hins : insert S 𝒜 ∈ 𝒮 := by
      refine ⟨fun A hA ↦ ?_, Set.pairwise_insert.mpr ⟨h𝒜_ad, fun A hA𝒜 _ ↦
        ⟨hS_fin A hA𝒜, by simpa [Set.inter_comm] using hS_fin A hA𝒜⟩⟩⟩
      rcases Set.mem_insert_iff.mp hA with rfl | hA𝒜
      · exact ⟨hSP.trans hPK, hS_inf, hSI⟩
      · exact h𝒜_prop A hA𝒜
    have heq : insert S 𝒜 = 𝒜 :=
      (h𝒜_max.le_of_ge hins (Set.subset_insert S 𝒜)).antisymm
        (Set.subset_insert S 𝒜)
    exact hS_not_mem (heq ▸ Set.mem_insert S 𝒜)
  let e : ULift.{u, 0} (PsiCompact K 𝒜) ≃ₜ PsiCompact K 𝒜 := Homeomorph.ulift.{u, 0}
  have hICompact : ICompactSpace I (ULift.{u, 0} (PsiCompact K 𝒜)) :=
    (iCompactSpace_iff_of_homeomorph e).mpr (isICompactSpace_psiCompact K 𝒜)
  have hIStar : IStarCompactSpace I (PsiCompact K 𝒜) :=
    (iStarCompactSpace_iff_of_homeomorph e).mp
      (himp (ULift.{u, 0} (PsiCompact K 𝒜)) hICompact)
  exact not_iStarCompactSpace_psiCompact hK (fun A hA ↦ (h𝒜_prop A hA).2.2) h𝒜_ad h𝒜_hit
    hIStar

end CofiniteTraceCharacterization

end Papers.arxiv_2107_00050
