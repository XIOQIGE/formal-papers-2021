module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Keith, Greg Markowsky, "Binary
   sequences with a Ces\`aro limit", arXiv:2107.01020, https://arxiv.org/abs/2107.01020.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01020.Basic
public import Papers.arxiv_2107_01020.CesaroLimits
public import Papers.arxiv_2107_01020.NullModification
public import Papers.arxiv_2107_01020.NullModificationCountable
public import Papers.arxiv_2107_01020.QuotientProperties

/-!
# Two-Sided Null Modification of Arbitrary Chains in $\mathcal{F}$ (Section 5, Part 3)

This module formalizes Theorem `nullmodification_thm` (`main.tex`,
lines 930–1033) of `arXiv:2107.01020`:

- Given any chain $\mathcal{T} \subseteq \mathcal{F}$, let $\mathcal{T}' := \mathcal{T}_* \cap
  \mathcal{F}$.
- Using `countable_subset_linearOrder` on $[\mathcal{T}'] \subseteq \mathcal{P}(\mathbb{N}) /
  \mathcal{N}$, we select a countable representative subchain $\mathcal{C} \subseteq \mathcal{T}'$
  on which $\nu$ is injective and order-dense in $\mathcal{T}'$.
- Applying `nullmodification_oneside` twice—first to $\mathcal{C}^c$ (obtaining $\psi$) and then
  to $\psi(\mathcal{C}^c)^c$ (obtaining $\psi'$)—yields $\phi'(A) := \psi'(\psi(A^c)^c)$ on
  $\mathcal{C}$, which preserves $\mathcal{F}$ and $\nu$ up to null symmetric differences, strictly
  preserves order, commutes with arbitrary unions and intersections on $\mathcal{C}$, and bounds
  all partial averages $\nu_N$ by $\nu$.
- Extending $\phi$ to $\mathcal{T}'$ via $\phi(A) := \bigcup \{\phi'(B) \mid B \in \mathcal{C},\;
  [B] \le [A]\}$ proves all five conclusions of `nullmodification_thm` under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `main.tex` (`arXiv:2107.01020`, Section 5):
  - `thm:nullmodification_thm`: `nullmodification_thm`

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2107_01020

open Filter Function Set
open scoped Topology symmDiff

/-! ### Countable Order-Dense Representative Subchain -/

private lemma exists_countable_rep_subchain {T' : Set (Set ℕ)} (hT'F : T' ⊆ cesaroFamily)
    (hT'chain : IsChain (· ⊆ ·) T') :
    ∃ C ⊆ T', C.Countable ∧ Set.InjOn quotientMk C ∧ Set.InjOn cesaroLimit C ∧
      ∀ A ∈ T', ∀ ε > 0, ∃ B ∈ C, ∃ E ∈ C,
        quotientMk B ≤ quotientMk A ∧ quotientMk A ≤ quotientMk E ∧
          cesaroLimit E - cesaroLimit B < ε := by
  classical
  let qT : Set CesaroQuotient := quotientMk '' T'
  have hqT_chain : IsChain (· ≤ ·) qT := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    rcases hT'chain hA hB (fun h ↦ hne (congrArg quotientMk h)) with hAB | hBA
    · exact Or.inl (OrderHomClass.mono quotientMk hAB)
    · exact Or.inr (OrderHomClass.mono quotientMk hBA)
  let instLin : LinearOrder qT :=
    { toPartialOrder := inferInstance
      le_total := fun a b ↦ by
        by_cases hEq : a = b
        · exact Or.inl hEq.le
        · exact hqT_chain a.2 b.2 (Subtype.coe_ne_coe.mpr hEq)
      toDecidableLE := Classical.decRel _
      toDecidableEq := Classical.decEq _
      toDecidableLT := Classical.decRel _ }
  let μ : qT → ℝ := fun x ↦ quotientCesaroLimit x.1
  have hμ : StrictMono μ := by
    intro a b hab
    obtain ⟨A, hAT', hAeq⟩ := a.2
    obtain ⟨B, hBT', hBeq⟩ := b.2
    have haF : a.1 ∈ quotientCesaroFamily :=
      hAeq ▸ mem_quotientCesaroFamily_iff.mpr (hT'F hAT')
    have hbF : b.1 ∈ quotientCesaroFamily :=
      hBeq ▸ mem_quotientCesaroFamily_iff.mpr (hT'F hBT')
    obtain ⟨hle, _, _, heq_iff⟩ := quotient_properties_5_cesaro hab.le haF hbF
    exact lt_of_le_of_ne hle fun heq ↦ hab.ne (Subtype.ext (heq_iff.mp heq))
  obtain ⟨Csub, _, hCsub_cnt, hCsub_approx⟩ :=
    countable_subset_linearOrder (Set.univ : Set qT) μ (hμ.strictMonoOn Set.univ)
  let rep : qT → Set ℕ := fun x ↦ Classical.choose x.2
  have hrep_mem : ∀ x : qT, rep x ∈ T' := fun x ↦ (Classical.choose_spec x.2).1
  have hrep_mk : ∀ x : qT, quotientMk (rep x) = x.1 := fun x ↦ (Classical.choose_spec x.2).2
  let C : Set (Set ℕ) := rep '' Csub
  have hCT' : C ⊆ T' := by
    rintro _ ⟨x, _, rfl⟩
    exact hrep_mem x
  have hCcnt : C.Countable := hCsub_cnt.image rep
  have hCinj_mk : Set.InjOn quotientMk C := by
    rintro _ ⟨x₁, _, rfl⟩ _ ⟨x₂, _, rfl⟩ hmk
    have hx : x₁ = x₂ := Subtype.ext ((hrep_mk x₁).symm.trans (hmk.trans (hrep_mk x₂)))
    rw [hx]
  have hCinj : Set.InjOn cesaroLimit C := by
    intro B₁ hB₁ B₂ hB₂ hlim
    by_cases hEq : B₁ = B₂
    · exact hEq
    · rcases hT'chain (hCT' hB₁) (hCT' hB₂) hEq with h12 | h21
      · have hnull : B₂ \ B₁ ∈ nullSets :=
          (calFproperties_5_cesaro h12 (hT'F (hCT' hB₁)) (hT'F (hCT' hB₂))).2.2.2.mp hlim
        have hsymm : B₁ ∆ B₂ = B₂ \ B₁ := by
          ext n; simp only [Set.mem_symmDiff, Set.mem_sdiff]; tauto
        exact hCinj_mk hB₁ hB₂ ((quotientMk_eq_iff B₁ B₂).mpr (hsymm ▸ hnull))
      · have hnull : B₁ \ B₂ ∈ nullSets :=
          (calFproperties_5_cesaro h21 (hT'F (hCT' hB₂)) (hT'F (hCT' hB₁))).2.2.2.mp hlim.symm
        have hsymm : B₁ ∆ B₂ = B₁ \ B₂ := by
          ext n; simp only [Set.mem_symmDiff, Set.mem_sdiff]; tauto
        exact hCinj_mk hB₁ hB₂ ((quotientMk_eq_iff B₁ B₂).mpr (hsymm ▸ hnull))
  refine ⟨C, hCT', hCcnt, hCinj_mk, hCinj, fun A hAT' ε hε ↦ ?_⟩
  let a : qT := ⟨quotientMk A, ⟨A, hAT', rfl⟩⟩
  obtain ⟨b, hbC, c, hcC, hba, hac, hlt⟩ := hCsub_approx a (Set.mem_univ a) ε hε
  refine ⟨rep b, Set.mem_image_of_mem rep hbC, rep c, Set.mem_image_of_mem rep hcC, ?_, ?_, ?_⟩
  · rw [hrep_mk b]; exact hba
  · rw [hrep_mk c]; exact hac
  · have hμc : μ c = cesaroLimit (rep c) := by
      dsimp only [μ]; rw [← hrep_mk c, quotientCesaroLimit_mk]
    have hμb : μ b = cesaroLimit (rep b) := by
      dsimp only [μ]; rw [← hrep_mk b, quotientCesaroLimit_mk]
    linarith

private lemma repChain_subset_iff {C : Set (Set ℕ)} (hC : IsChain (· ⊆ ·) C)
    (hCinj_mk : Set.InjOn quotientMk C) {B₁ B₂ : Set ℕ} (hB₁ : B₁ ∈ C) (hB₂ : B₂ ∈ C) :
    quotientMk B₁ ≤ quotientMk B₂ ↔ B₁ ⊆ B₂ := by
  refine ⟨fun hle ↦ ?_, fun hsub ↦ OrderHomClass.mono quotientMk hsub⟩
  by_cases hEq : B₁ = B₂
  · exact hEq.le
  · rcases hC hB₁ hB₂ hEq with h12 | h21
    · exact h12
    · have hmk : quotientMk B₁ = quotientMk B₂ :=
        le_antisymm hle (OrderHomClass.mono quotientMk h21)
      exact (hCinj_mk hB₁ hB₂ hmk).le

/-! ### Two-Sided Modification on Countable Chains -/

private lemma symmDiff_mem_nullSets_trans {A B C : Set ℕ}
    (hAB : A ∆ B ∈ nullSets) (hBC : B ∆ C ∈ nullSets) : A ∆ C ∈ nullSets := by
  refine mem_nullSets_subset (union_mem_nullSets hAB hBC) fun x hx ↦ ?_
  simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
  tauto

private lemma exists_twoside_countable_mod {C : Set (Set ℕ)} (hCF : C ⊆ cesaroFamily)
    (hC : IsChain (· ⊆ ·) C) (hCcnt : C.Countable) (hCinj : Set.InjOn cesaroLimit C) :
    ∃ φ' : Set ℕ → Set ℕ,
      (∀ A ∈ C, φ' A ∈ cesaroFamily ∧ φ' A ∆ A ∈ nullSets ∧
        cesaroLimit (φ' A) = cesaroLimit A) ∧
      (∀ A ∈ C, ∀ B ∈ C,
        (A = B ↔ φ' A = φ' B) ∧ (A ⊆ B ↔ φ' A ⊆ φ' B) ∧ (A ⊂ B ↔ φ' A ⊂ φ' B)) ∧
      (∀ ℬ ⊆ C,
        (⋃₀ (φ' '' ℬ) ∈ cesaroFamily ∧
          cesaroLimit (⋃₀ (φ' '' ℬ)) = unitSup (cesaroLimit '' (φ' '' ℬ))) ∧
        (⋂₀ (φ' '' ℬ) ∈ cesaroFamily ∧
          cesaroLimit (⋂₀ (φ' '' ℬ)) = unitInf (cesaroLimit '' (φ' '' ℬ)))) ∧
      (∀ X ∈ chainUnionClosure (φ' '' C), ∀ N : ℕ, partialAvg X N ≤ cesaroLimit X) := by
  let C₁ : Set (Set ℕ) := compl '' C
  have hC₁F : C₁ ⊆ cesaroFamily := by
    rintro _ ⟨A, hAC, rfl⟩
    exact compl_mem_cesaroFamily (hCF hAC)
  have hC₁chain : IsChain (· ⊆ ·) C₁ := by
    rintro _ ⟨A, hAC, rfl⟩ _ ⟨B, hBC, rfl⟩ hne
    rcases hC hAC hBC (fun h ↦ hne (congrArg compl h)) with hAB | hBA
    · exact Or.inr (Set.compl_subset_compl.mpr hAB)
    · exact Or.inl (Set.compl_subset_compl.mpr hBA)
  have hC₁cnt : C₁.Countable := hCcnt.image compl
  have hC₁inj : Set.InjOn cesaroLimit C₁ := by
    rintro _ ⟨A, hAC, rfl⟩ _ ⟨B, hBC, rfl⟩ hlim
    rw [cesaroLimit_compl (hCF hAC), cesaroLimit_compl (hCF hBC)] at hlim
    exact congrArg compl (hCinj hAC hBC (by linarith))
  obtain ⟨ψ, hψ1, hψ2, hψ3, _, _⟩ := nullmodification_oneside hC₁F hC₁chain hC₁cnt hC₁inj
  let g : Set ℕ → Set ℕ := fun A ↦ (ψ Aᶜ)ᶜ
  have hg_props : ∀ A ∈ C, A ⊆ g A ∧ g A \ A ∈ nullSets ∧ g A ∈ cesaroFamily ∧
      cesaroLimit (g A) = cesaroLimit A := by
    intro A hAC
    obtain ⟨hsub, hnull⟩ := hψ1 Aᶜ (Set.mem_image_of_mem compl hAC)
    have hAg : A ⊆ g A := fun _ hx hmem ↦ hsub hmem hx
    have hdiff : g A \ A = Aᶜ \ ψ Aᶜ := by
      ext x; simp only [g, Set.mem_sdiff, Set.mem_compl_iff]; tauto
    have hsymm : A ∆ g A = g A \ A := by
      ext x; simp only [Set.mem_symmDiff, Set.mem_sdiff]; tauto
    obtain ⟨hgF, hglim⟩ := mem_cesaroFamily_of_symmDiff_null (hsymm ▸ hdiff ▸ hnull) (hCF hAC)
    exact ⟨hAg, hdiff ▸ hnull, hgF, hglim⟩
  have hg_mono : ∀ A ∈ C, ∀ B ∈ C, A ⊆ B → g A ⊆ g B := by
    intro A hAC B hBC hAB
    exact Set.compl_subset_compl.mpr (hψ2 Bᶜ (Set.mem_image_of_mem compl hBC)
      Aᶜ (Set.mem_image_of_mem compl hAC) (Set.compl_subset_compl.mpr hAB))
  let C₂ : Set (Set ℕ) := g '' C
  have hC₂F : C₂ ⊆ cesaroFamily := by
    rintro _ ⟨A, hAC, rfl⟩
    exact (hg_props A hAC).2.2.1
  have hC₂chain : IsChain (· ⊆ ·) C₂ := by
    rintro _ ⟨A, hAC, rfl⟩ _ ⟨B, hBC, rfl⟩ hne
    rcases hC hAC hBC (fun h ↦ hne (congrArg g h)) with hAB | hBA
    · exact Or.inl (hg_mono A hAC B hBC hAB)
    · exact Or.inr (hg_mono B hBC A hAC hBA)
  have hC₂cnt : C₂.Countable := hCcnt.image g
  have hC₂inj : Set.InjOn cesaroLimit C₂ := by
    rintro _ ⟨A, hAC, rfl⟩ _ ⟨B, hBC, rfl⟩ hlim
    rw [(hg_props A hAC).2.2.2, (hg_props B hBC).2.2.2] at hlim
    exact congrArg g (hCinj hAC hBC hlim)
  obtain ⟨ψ', hψ'1, hψ'2, hψ'3, hψ'4, _⟩ := nullmodification_oneside hC₂F hC₂chain hC₂cnt hC₂inj
  let φ' : Set ℕ → Set ℕ := fun A ↦ ψ' (g A)
  have hφ'1 : ∀ A ∈ C, φ' A ∈ cesaroFamily ∧ φ' A ∆ A ∈ nullSets ∧
      cesaroLimit (φ' A) = cesaroLimit A := by
    intro A hAC
    obtain ⟨hsub', hnull'⟩ := hψ'1 (g A) (Set.mem_image_of_mem g hAC)
    obtain ⟨hAg, hgA_null, hgF, hglim⟩ := hg_props A hAC
    have hsymm1 : φ' A ∆ g A ∈ nullSets := by
      have heq : φ' A ∆ g A = g A \ ψ' (g A) := by
        ext x; simp only [φ', Set.mem_symmDiff, Set.mem_sdiff]; tauto
      rwa [heq]
    have hsymm2 : g A ∆ A ∈ nullSets := by
      have heq : g A ∆ A = g A \ A := by
        ext x; simp only [Set.mem_symmDiff, Set.mem_sdiff]; tauto
      rwa [heq]
    have hsymm : φ' A ∆ A ∈ nullSets := symmDiff_mem_nullSets_trans hsymm1 hsymm2
    obtain ⟨hφ'F, hφ'lim⟩ :=
      mem_cesaroFamily_of_symmDiff_null (symmDiff_comm (φ' A) A ▸ hsymm) (hCF hAC)
    exact ⟨hφ'F, hsymm, hφ'lim⟩
  have hφ'2 : ∀ A ∈ C, ∀ B ∈ C,
      (A = B ↔ φ' A = φ' B) ∧ (A ⊆ B ↔ φ' A ⊆ φ' B) ∧ (A ⊂ B ↔ φ' A ⊂ φ' B) := by
    intro A hAC B hBC
    have hmono : A ⊆ B → φ' A ⊆ φ' B := fun hAB ↦
      hψ'2 (g A) (Set.mem_image_of_mem g hAC) (g B) (Set.mem_image_of_mem g hBC)
        (hg_mono A hAC B hBC hAB)
    have heq_iff : A = B ↔ φ' A = φ' B := by
      refine ⟨fun h ↦ congrArg φ' h, fun h ↦ ?_⟩
      have hlim : cesaroLimit A = cesaroLimit B := by
        rw [← (hφ'1 A hAC).2.2, ← (hφ'1 B hBC).2.2, h]
      exact hCinj hAC hBC hlim
    have hsub_iff : A ⊆ B ↔ φ' A ⊆ φ' B := by
      refine ⟨hmono, fun hφ ↦ ?_⟩
      by_cases hEq : A = B
      · exact hEq.le
      · rcases hC hAC hBC hEq with h12 | h21
        · exact h12
        · have hφBA : φ' B ⊆ φ' A :=
            hψ'2 (g B) (Set.mem_image_of_mem g hBC) (g A) (Set.mem_image_of_mem g hAC)
              (hg_mono B hBC A hAC h21)
          exact (heq_iff.mpr (Set.Subset.antisymm hφ hφBA)).le
    refine ⟨heq_iff, hsub_iff, ?_⟩
    rw [ssubset_iff_subset_ne, ssubset_iff_subset_ne]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hsub_iff.mp h1, fun h ↦ h2 (heq_iff.mpr h)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hsub_iff.mpr h1, fun h ↦ h2 (heq_iff.mp h)⟩⟩
  have hφ'3 : ∀ ℬ ⊆ C,
      (⋃₀ (φ' '' ℬ) ∈ cesaroFamily ∧
        cesaroLimit (⋃₀ (φ' '' ℬ)) = unitSup (cesaroLimit '' (φ' '' ℬ))) ∧
      (⋂₀ (φ' '' ℬ) ∈ cesaroFamily ∧
        cesaroLimit (⋂₀ (φ' '' ℬ)) = unitInf (cesaroLimit '' (φ' '' ℬ))) := by
    intro ℬ hℬC
    have hgℬ_sub : g '' ℬ ⊆ C₂ := Set.image_mono hℬC
    have hφ'img : φ' '' ℬ = ψ' '' (g '' ℬ) := (Set.image_image ψ' g ℬ).symm
    rw [hφ'img]
    obtain ⟨h3a, h3b⟩ := hψ'3 (g '' ℬ) hgℬ_sub
    refine ⟨h3a, h3b ?_ ?_⟩
    · have hcompl_sub : compl '' ℬ ⊆ C₁ := Set.image_mono hℬC
      obtain ⟨hUF, _⟩ := (hψ3 (compl '' ℬ) hcompl_sub).1
      have heq : ⋂₀ (g '' ℬ) = (⋃₀ (ψ '' (compl '' ℬ)))ᶜ := by
        ext x; simp [g]
      rw [heq]
      exact compl_mem_cesaroFamily hUF
    · have hcompl_sub : compl '' ℬ ⊆ C₁ := Set.image_mono hℬC
      obtain ⟨hUF, hUlim⟩ := (hψ3 (compl '' ℬ) hcompl_sub).1
      have hψ_mem : ∀ A ∈ ℬ, ψ Aᶜ ∈ cesaroFamily := by
        intro A hAℬ
        have hAC₁ : Aᶜ ∈ C₁ := Set.mem_image_of_mem compl (hℬC hAℬ)
        obtain ⟨hsub, hnull⟩ := hψ1 Aᶜ hAC₁
        have hsymm : Aᶜ ∆ ψ Aᶜ = Aᶜ \ ψ Aᶜ := by
          ext x; simp only [Set.mem_symmDiff, Set.mem_sdiff]
          exact ⟨fun hx ↦ hx.elim id (fun h ↦ (h.2 (hsub h.1)).elim), Or.inl⟩
        exact (mem_cesaroFamily_of_symmDiff_null (hsymm ▸ hnull) (hC₁F hAC₁)).1
      have heq : ⋂₀ (g '' ℬ) = (⋃₀ (ψ '' (compl '' ℬ)))ᶜ := by
        ext x; simp [g]
      have himg : cesaroLimit '' (g '' ℬ) =
          (fun x ↦ 1 - x) '' (cesaroLimit '' (ψ '' (compl '' ℬ))) := by
        ext x
        simp only [Set.mem_image, g]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨A, hAℬ, rfl⟩, rfl⟩
          exact ⟨cesaroLimit (ψ Aᶜ), ⟨ψ Aᶜ, ⟨Aᶜ, Set.mem_image_of_mem compl hAℬ, rfl⟩, rfl⟩,
            (cesaroLimit_compl (hψ_mem A hAℬ)).symm⟩
        · rintro ⟨_, ⟨_, ⟨_, ⟨A, hAℬ, rfl⟩, rfl⟩, rfl⟩, rfl⟩
          exact ⟨(ψ Aᶜ)ᶜ, ⟨A, hAℬ, rfl⟩, cesaroLimit_compl (hψ_mem A hAℬ)⟩
      have hbound : ∀ x ∈ cesaroLimit '' (ψ '' (compl '' ℬ)), 0 ≤ x ∧ x ≤ 1 := by
        rintro _ ⟨Y, _, rfl⟩
        exact ⟨cesaroLimit_nonneg Y, cesaroLimit_le_one Y⟩
      rw [heq, cesaroLimit_compl hUF, hUlim, himg, unitInf_image_one_sub hbound]
  have hφ'4 : ∀ X ∈ chainUnionClosure (φ' '' C), ∀ N : ℕ, partialAvg X N ≤ cesaroLimit X := by
    have himg : φ' '' C = ψ' '' C₂ := (Set.image_image ψ' g C).symm
    rw [himg]
    exact hψ'4
  exact ⟨φ', hφ'1, hφ'2, hφ'3, hφ'4⟩

/-! ### Extension from the Countable Representative Subchain to $\mathcal{T}'$ -/

private noncomputable def extendChainMod (C : Set (Set ℕ)) (φ' : Set ℕ → Set ℕ)
    (A : Set ℕ) : Set ℕ :=
  ⋃₀ {S : Set ℕ | ∃ B, (B ∈ C ∧ quotientMk B ≤ quotientMk A) ∧ φ' B = S}

private lemma extendChainMod_apply_of_mem {C : Set (Set ℕ)} (hC : IsChain (· ⊆ ·) C)
    (hCinj_mk : Set.InjOn quotientMk C) {φ' : Set ℕ → Set ℕ}
    (hφ'mono : ∀ A ∈ C, ∀ B ∈ C, A ⊆ B → φ' A ⊆ φ' B) {B : Set ℕ} (hBC : B ∈ C) :
    extendChainMod C φ' B = φ' B := by
  refine Set.Subset.antisymm ?_ (Set.subset_sUnion_of_mem ⟨B, ⟨hBC, le_rfl⟩, rfl⟩)
  rintro x ⟨_, ⟨E, ⟨hEC, hle⟩, rfl⟩, hx⟩
  exact hφ'mono E hEC B hBC ((repChain_subset_iff hC hCinj_mk hEC hBC).mp hle) hx

private lemma extendChainMod_mono_mk (C : Set (Set ℕ)) (φ' : Set ℕ → Set ℕ)
    {A B : Set ℕ} (hAB : quotientMk A ≤ quotientMk B) :
    extendChainMod C φ' A ⊆ extendChainMod C φ' B := by
  rintro x ⟨_, ⟨E, ⟨hEC, hEA⟩, rfl⟩, hx⟩
  exact ⟨φ' E, ⟨E, ⟨hEC, hEA.trans hAB⟩, rfl⟩, hx⟩

private lemma extendChainMod_eq_of_mk_eq (C : Set (Set ℕ)) (φ' : Set ℕ → Set ℕ)
    {A B : Set ℕ} (hAB : quotientMk A = quotientMk B) :
    extendChainMod C φ' A = extendChainMod C φ' B :=
  Set.Subset.antisymm (extendChainMod_mono_mk C φ' hAB.le) (extendChainMod_mono_mk C φ' hAB.ge)

private lemma extendChainMod_prop1 {T' C : Set (Set ℕ)} (hT'F : T' ⊆ cesaroFamily)
    (hT'chain : IsChain (· ⊆ ·) T') (hCT' : C ⊆ T') (hCinj_mk : Set.InjOn quotientMk C)
    (happrox : ∀ A ∈ T', ∀ ε > 0, ∃ B ∈ C, ∃ E ∈ C,
      quotientMk B ≤ quotientMk A ∧ quotientMk A ≤ quotientMk E ∧
        cesaroLimit E - cesaroLimit B < ε)
    {φ' : Set ℕ → Set ℕ}
    (hφ'1 : ∀ B ∈ C, φ' B ∈ cesaroFamily ∧ φ' B ∆ B ∈ nullSets ∧
      cesaroLimit (φ' B) = cesaroLimit B)
    (hφ'mono : ∀ B₁ ∈ C, ∀ B₂ ∈ C, B₁ ⊆ B₂ → φ' B₁ ⊆ φ' B₂) :
    ∀ A ∈ T', extendChainMod C φ' A ∈ cesaroFamily ∧
      extendChainMod C φ' A ∆ A ∈ nullSets ∧
      cesaroLimit (extendChainMod C φ' A) = cesaroLimit A := by
  have hCchain : IsChain (· ⊆ ·) C := hT'chain.mono hCT'
  have hCF : C ⊆ cesaroFamily := hCT'.trans hT'F
  intro A hAT'
  let φ := extendChainMod C φ'
  have hnull : φ A ∆ A ∈ nullSets := by
    rw [mem_nullSets_iff_upperCesaro_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (upperCesaro_nonneg _)
    rw [zero_add]
    obtain ⟨B, hBC, E, hEC, hBA, hAE, hlt⟩ := happrox A hAT' (ε / 2) (half_pos hε)
    by_cases hEqB : quotientMk A = quotientMk B
    · have hφA : φ A = φ' B := (extendChainMod_eq_of_mk_eq C φ' hEqB).trans
        (extendChainMod_apply_of_mem hCchain hCinj_mk hφ'mono hBC)
      have hsymm : φ A ∆ A ∈ nullSets := symmDiff_mem_nullSets_trans (hφA ▸ (hφ'1 B hBC).2.1)
        ((quotientMk_eq_iff B A).mp hEqB.symm)
      rw [mem_nullSets_iff_upperCesaro_eq_zero.mp hsymm]
      exact hε.le
    · by_cases hEqE : quotientMk A = quotientMk E
      · have hφA : φ A = φ' E := (extendChainMod_eq_of_mk_eq C φ' hEqE).trans
          (extendChainMod_apply_of_mem hCchain hCinj_mk hφ'mono hEC)
        have hsymm : φ A ∆ A ∈ nullSets := symmDiff_mem_nullSets_trans (hφA ▸ (hφ'1 E hEC).2.1)
          ((quotientMk_eq_iff E A).mp hEqE.symm)
        rw [mem_nullSets_iff_upperCesaro_eq_zero.mp hsymm]
        exact hε.le
      · have hBsubA : B ⊆ A := by
          by_cases hBA_eq : B = A
          · exact hBA_eq.le
          · rcases hT'chain (hCT' hBC) hAT' hBA_eq with h1 | h2
            · exact h1
            · exact (hEqB (le_antisymm (OrderHomClass.mono quotientMk h2) hBA)).elim
        have hAsubE : A ⊆ E := by
          by_cases hAE_eq : A = E
          · exact hAE_eq.le
          · rcases hT'chain hAT' (hCT' hEC) hAE_eq with h1 | h2
            · exact h1
            · exact (hEqE (le_antisymm hAE (OrderHomClass.mono quotientMk h2))).elim
        have hφB_sub : φ' B ⊆ φ A :=
          (extendChainMod_apply_of_mem hCchain hCinj_mk hφ'mono hBC).symm ▸
            extendChainMod_mono_mk C φ' hBA
        have hφA_sub : φ A ⊆ φ' E :=
          (extendChainMod_apply_of_mem hCchain hCinj_mk hφ'mono hEC) ▸
            extendChainMod_mono_mk C φ' hAE
        have hφB_sub_E : φ' B ⊆ φ' E := hφB_sub.trans hφA_sub
        have hB_sub_E : B ⊆ E := hBsubA.trans hAsubE
        have hcover : φ A ∆ A ⊆ (φ' B ∆ B) ∪ (φ' E \ φ' B) ∪ (E \ B) := by
          intro x hx
          simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff] at hx ⊢
          rcases hx with ⟨hxφA, hxnA⟩ | ⟨hxA, hxnφA⟩
          · by_cases hxφB : x ∈ φ' B
            · exact Or.inl (Or.inl (Or.inl ⟨hxφB, fun hxB ↦ hxnA (hBsubA hxB)⟩))
            · exact Or.inl (Or.inr ⟨hφA_sub hxφA, hxφB⟩)
          · by_cases hxB : x ∈ B
            · exact Or.inl (Or.inl (Or.inr ⟨hxB, fun hxφB ↦ hxnφA (hφB_sub hxφB)⟩))
            · exact Or.inr ⟨hAsubE hxA, hxB⟩
        have hup1 : upperCesaro (φ' B ∆ B) = 0 :=
          mem_nullSets_iff_upperCesaro_eq_zero.mp (hφ'1 B hBC).2.1
        have hup2 : upperCesaro (φ' E \ φ' B) = cesaroLimit E - cesaroLimit B := by
          rw [← cesaroLimit_eq_upperCesaro
            (sdiff_mem_cesaroFamily hφB_sub_E (hφ'1 B hBC).1 (hφ'1 E hEC).1),
            cesaroLimit_sdiff hφB_sub_E (hφ'1 B hBC).1 (hφ'1 E hEC).1,
            (hφ'1 E hEC).2.2, (hφ'1 B hBC).2.2]
        have hup3 : upperCesaro (E \ B) = cesaroLimit E - cesaroLimit B := by
          rw [← cesaroLimit_eq_upperCesaro (sdiff_mem_cesaroFamily hB_sub_E (hCF hBC) (hCF hEC)),
            cesaroLimit_sdiff hB_sub_E (hCF hBC) (hCF hEC)]
        calc upperCesaro (φ A ∆ A)
            ≤ upperCesaro ((φ' B ∆ B) ∪ (φ' E \ φ' B) ∪ (E \ B)) := upperCesaro_mono hcover
          _ ≤ upperCesaro ((φ' B ∆ B) ∪ (φ' E \ φ' B)) + upperCesaro (E \ B) :=
              upperCesaro_union_le _ _
          _ ≤ upperCesaro (φ' B ∆ B) + upperCesaro (φ' E \ φ' B) + upperCesaro (E \ B) := by
              linarith [upperCesaro_union_le (φ' B ∆ B) (φ' E \ φ' B)]
          _ ≤ ε := by linarith
  obtain ⟨hφF, hφlim⟩ :=
    mem_cesaroFamily_of_symmDiff_null (symmDiff_comm (φ A) A ▸ hnull) (hT'F hAT')
  exact ⟨hφF, hnull, hφlim⟩

private lemma extendChainMod_prop2 {T' C : Set (Set ℕ)} {φ' : Set ℕ → Set ℕ}
    (hprop1 : ∀ A ∈ T', extendChainMod C φ' A ∈ cesaroFamily ∧
      extendChainMod C φ' A ∆ A ∈ nullSets ∧
      cesaroLimit (extendChainMod C φ' A) = cesaroLimit A) :
    ∀ A ∈ T', ∀ B ∈ T',
      (quotientMk A = quotientMk B ↔ extendChainMod C φ' A = extendChainMod C φ' B) ∧
      (quotientMk A ≤ quotientMk B ↔ extendChainMod C φ' A ⊆ extendChainMod C φ' B) ∧
      (quotientMk A < quotientMk B ↔ extendChainMod C φ' A ⊂ extendChainMod C φ' B) := by
  let φ := extendChainMod C φ'
  intro A hAT' B hBT'
  have hmkA : quotientMk (φ A) = quotientMk A := (quotientMk_eq_iff (φ A) A).mpr (hprop1 A hAT').2.1
  have hmkB : quotientMk (φ B) = quotientMk B := (quotientMk_eq_iff (φ B) B).mpr (hprop1 B hBT').2.1
  have heq : quotientMk A = quotientMk B ↔ φ A = φ B :=
    ⟨extendChainMod_eq_of_mk_eq C φ', fun h ↦ hmkA.symm.trans ((congrArg quotientMk h).trans hmkB)⟩
  have hle : quotientMk A ≤ quotientMk B ↔ φ A ⊆ φ B :=
    ⟨extendChainMod_mono_mk C φ', fun h ↦ hmkA ▸ hmkB ▸ OrderHomClass.mono quotientMk h⟩
  refine ⟨heq, hle, ?_⟩
  rw [lt_iff_le_and_ne, ssubset_iff_subset_ne]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hle.mp h1, fun h ↦ h2 (heq.mpr h)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hle.mpr h1, fun h ↦ h2 (heq.mp h)⟩⟩

private lemma extendChainMod_isChain {T' C : Set (Set ℕ)} (hT'chain : IsChain (· ⊆ ·) T')
    {φ' : Set ℕ → Set ℕ}
    (hprop2 : ∀ A ∈ T', ∀ B ∈ T',
      (quotientMk A = quotientMk B ↔ extendChainMod C φ' A = extendChainMod C φ' B) ∧
      (quotientMk A ≤ quotientMk B ↔ extendChainMod C φ' A ⊆ extendChainMod C φ' B) ∧
      (quotientMk A < quotientMk B ↔ extendChainMod C φ' A ⊂ extendChainMod C φ' B)) :
    IsChain (· ⊆ ·) (extendChainMod C φ' '' T') := by
  rintro _ ⟨A, hAT', rfl⟩ _ ⟨B, hBT', rfl⟩ hne
  rcases hT'chain hAT' hBT' (fun h ↦ hne (congrArg (extendChainMod C φ') h)) with hAB | hBA
  · exact Or.inl ((hprop2 A hAT' B hBT').2.1.mp (OrderHomClass.mono quotientMk hAB))
  · exact Or.inr ((hprop2 B hBT' A hAT').2.1.mp (OrderHomClass.mono quotientMk hBA))

private lemma extendChainMod_prop3a {T' C : Set (Set ℕ)} (hT'chain : IsChain (· ⊆ ·) T')
    (hCT' : C ⊆ T') (hCinj_mk : Set.InjOn quotientMk C) {φ' : Set ℕ → Set ℕ}
    (hφ'mono : ∀ B₁ ∈ C, ∀ B₂ ∈ C, B₁ ⊆ B₂ → φ' B₁ ⊆ φ' B₂)
    (hφ'3a : ∀ ℬ ⊆ C, ⋃₀ (φ' '' ℬ) ∈ cesaroFamily ∧
      cesaroLimit (⋃₀ (φ' '' ℬ)) = unitSup (cesaroLimit '' (φ' '' ℬ)))
    (hprop1 : ∀ A ∈ T', extendChainMod C φ' A ∈ cesaroFamily ∧
      extendChainMod C φ' A ∆ A ∈ nullSets ∧
      cesaroLimit (extendChainMod C φ' A) = cesaroLimit A)
    (hprop2 : ∀ A ∈ T', ∀ B ∈ T',
      (quotientMk A = quotientMk B ↔ extendChainMod C φ' A = extendChainMod C φ' B) ∧
      (quotientMk A ≤ quotientMk B ↔ extendChainMod C φ' A ⊆ extendChainMod C φ' B) ∧
      (quotientMk A < quotientMk B ↔ extendChainMod C φ' A ⊂ extendChainMod C φ' B)) :
    ∀ S ⊆ T', ⋃₀ (extendChainMod C φ' '' S) ∈ cesaroFamily ∧
      cesaroLimit (⋃₀ (extendChainMod C φ' '' S)) =
        unitSup (cesaroLimit '' (extendChainMod C φ' '' S)) := by
  let φ := extendChainMod C φ'
  have hCchain : IsChain (· ⊆ ·) C := hT'chain.mono hCT'
  have hφ_chain : IsChain (· ⊆ ·) (φ '' T') := extendChainMod_isChain hT'chain hprop2
  intro S hST'
  have hbdd : BddAbove (cesaroLimit '' (φ '' S)) :=
    ⟨1, by rintro _ ⟨Y, _, rfl⟩; exact cesaroLimit_le_one Y⟩
  by_cases hmax : ∃ A ∈ S, ⋃₀ (φ '' S) = φ A
  · obtain ⟨A, hAS, hUeq⟩ := hmax
    rw [hUeq]
    refine ⟨(hprop1 A (hST' hAS)).1, le_antisymm ?_ ?_⟩
    · exact le_unitSup hbdd ⟨φ A, Set.mem_image_of_mem φ hAS, rfl⟩
    · refine unitSup_le (cesaroLimit_nonneg _) ?_
      rintro _ ⟨_, ⟨X, hXS, rfl⟩, rfl⟩
      exact cesaroLimit_mono (hprop1 X (hST' hXS)).1 (hprop1 A (hST' hAS)).1
        (hUeq ▸ Set.subset_sUnion_of_mem (Set.mem_image_of_mem φ hXS))
  · push Not at hmax
    have hproper : ∀ A ∈ S, φ A ⊂ ⋃₀ (φ '' S) := fun A hAS ↦
      ssubset_iff_subset_ne.mpr
        ⟨Set.subset_sUnion_of_mem (Set.mem_image_of_mem φ hAS), (hmax A hAS).symm⟩
    let ℬ : Set (Set ℕ) := {E ∈ C | φ' E ⊂ ⋃₀ (φ '' S)}
    have hℬC : ℬ ⊆ C := fun _ h ↦ h.1
    have hUeq : ⋃₀ (φ '' S) = ⋃₀ (φ' '' ℬ) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro x ⟨_, ⟨A, hAS, rfl⟩, hxA⟩
        obtain ⟨y, ⟨_, ⟨B, hBS, rfl⟩, hyB⟩, hynA⟩ := Set.exists_of_ssubset (hproper A hAS)
        have hAB : φ A ⊂ φ B := by
          rcases hφ_chain (Set.mem_image_of_mem φ (hST' hAS))
            (Set.mem_image_of_mem φ (hST' hBS)) (fun h ↦ hynA (h ▸ hyB)) with h1 | h2
          · exact ssubset_iff_subset_ne.mpr ⟨h1, fun h ↦ hynA (h ▸ hyB)⟩
          · exact (hynA (h2 hyB)).elim
        obtain ⟨_, ⟨E, ⟨hEC, hEA⟩, rfl⟩, hxE⟩ := hxA
        have hφE_eq : φ' E = φ E :=
          (extendChainMod_apply_of_mem hCchain hCinj_mk hφ'mono hEC).symm
        have hEB : φ' E ⊂ ⋃₀ (φ '' S) :=
          ssubset_of_ssubset_of_subset
            (ssubset_of_subset_of_ssubset (hφE_eq ▸ extendChainMod_mono_mk C φ' hEA) hAB)
            (Set.subset_sUnion_of_mem (Set.mem_image_of_mem φ hBS))
        exact ⟨φ' E, ⟨E, ⟨hEC, hEB⟩, rfl⟩, hxE⟩
      · rintro x ⟨_, ⟨E, ⟨_, hEB⟩, rfl⟩, hxE⟩
        exact hEB.1 hxE
    obtain ⟨hUF, hUlim⟩ := hφ'3a ℬ hℬC
    have hbddℬ : BddAbove (cesaroLimit '' (φ' '' ℬ)) :=
      ⟨1, by rintro _ ⟨Y, _, rfl⟩; exact cesaroLimit_le_one Y⟩
    have hsup_eq : unitSup (cesaroLimit '' (φ' '' ℬ)) = unitSup (cesaroLimit '' (φ '' S)) := by
      refine le_antisymm (unitSup_le (unitSup_nonneg hbdd (by
          rintro _ ⟨Y, _, rfl⟩; exact cesaroLimit_nonneg Y)) ?_)
        (unitSup_le (unitSup_nonneg hbddℬ (by
          rintro _ ⟨Y, _, rfl⟩; exact cesaroLimit_nonneg Y)) ?_)
      · rintro _ ⟨_, ⟨E, ⟨hEC, hEB⟩, rfl⟩, rfl⟩
        obtain ⟨y, ⟨_, ⟨A, hAS, rfl⟩, hyA⟩, hynE⟩ := Set.exists_of_ssubset hEB
        have hφE_eq : φ' E = φ E :=
          (extendChainMod_apply_of_mem hCchain hCinj_mk hφ'mono hEC).symm
        have hEA : φ' E ⊆ φ A := by
          rw [hφE_eq]
          by_cases hEq : φ E = φ A
          · exact hEq.le
          · rcases hφ_chain (Set.mem_image_of_mem φ (hCT' hEC))
              (Set.mem_image_of_mem φ (hST' hAS)) hEq with h1 | h2
            · exact h1
            · exact (hynE (hφE_eq ▸ h2 hyA)).elim
        have hsing : ⋃₀ (φ' '' {E}) = φ' E := by rw [Set.image_singleton, Set.sUnion_singleton]
        rw [← hsing]
        exact (cesaroLimit_mono (hφ'3a {E} (Set.singleton_subset_iff.mpr hEC)).1
          (hprop1 A (hST' hAS)).1 (hsing ▸ hEA)).trans
          (le_unitSup hbdd ⟨φ A, Set.mem_image_of_mem φ hAS, rfl⟩)
      · rintro _ ⟨_, ⟨A, hAS, rfl⟩, rfl⟩
        obtain ⟨y, ⟨_, ⟨B, hBS, rfl⟩, hyB⟩, hynA⟩ := Set.exists_of_ssubset (hproper A hAS)
        have hAB : φ A ⊂ φ B := by
          rcases hφ_chain (Set.mem_image_of_mem φ (hST' hAS))
            (Set.mem_image_of_mem φ (hST' hBS)) (fun h ↦ hynA (h ▸ hyB)) with h1 | h2
          · exact ssubset_iff_subset_ne.mpr ⟨h1, fun h ↦ hynA (h ▸ hyB)⟩
          · exact (hynA (h2 hyB)).elim
        let ℬA : Set (Set ℕ) := {E ∈ C | quotientMk E ≤ quotientMk A}
        have hℬAC : ℬA ⊆ C := fun _ h ↦ h.1
        have hφA_eq : φ A = ⋃₀ (φ' '' ℬA) := by
          ext x
          simp only [φ, extendChainMod, Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_image, ℬA]
        have hℬA_sub : ℬA ⊆ ℬ := by
          rintro E ⟨hEC, hEA⟩
          refine ⟨hEC, ssubset_of_ssubset_of_subset (ssubset_of_subset_of_ssubset ?_ hAB)
            (Set.subset_sUnion_of_mem (Set.mem_image_of_mem φ hBS))⟩
          rw [hφA_eq]
          exact Set.subset_sUnion_of_mem ⟨E, ⟨hEC, hEA⟩, rfl⟩
        rw [hφA_eq, (hφ'3a ℬA hℬAC).2]
        refine unitSup_le (unitSup_nonneg hbddℬ (by
          rintro _ ⟨Y, _, rfl⟩; exact cesaroLimit_nonneg Y)) ?_
        rintro _ ⟨Y, ⟨E, hE, rfl⟩, rfl⟩
        exact le_unitSup hbddℬ ⟨φ' E, Set.mem_image_of_mem φ' (hℬA_sub hE), rfl⟩
    rw [hUeq]
    exact ⟨hUF, hUlim.trans hsup_eq⟩

private lemma extendChainMod_prop3b {T' C : Set (Set ℕ)} (hT'F : T' ⊆ cesaroFamily)
    (hT'chain : IsChain (· ⊆ ·) T') (hCT' : C ⊆ T') (hCinj_mk : Set.InjOn quotientMk C)
    (happrox : ∀ A ∈ T', ∀ ε > 0, ∃ B ∈ C, ∃ E ∈ C,
      quotientMk B ≤ quotientMk A ∧ quotientMk A ≤ quotientMk E ∧
        cesaroLimit E - cesaroLimit B < ε)
    {φ' : Set ℕ → Set ℕ}
    (hφ'1 : ∀ B ∈ C, φ' B ∈ cesaroFamily ∧ φ' B ∆ B ∈ nullSets ∧
      cesaroLimit (φ' B) = cesaroLimit B)
    (hφ'mono : ∀ B₁ ∈ C, ∀ B₂ ∈ C, B₁ ⊆ B₂ → φ' B₁ ⊆ φ' B₂)
    (hφ'3b : ∀ ℬ ⊆ C, ⋂₀ (φ' '' ℬ) ∈ cesaroFamily ∧
      cesaroLimit (⋂₀ (φ' '' ℬ)) = unitInf (cesaroLimit '' (φ' '' ℬ)))
    (hprop1 : ∀ A ∈ T', extendChainMod C φ' A ∈ cesaroFamily ∧
      extendChainMod C φ' A ∆ A ∈ nullSets ∧
      cesaroLimit (extendChainMod C φ' A) = cesaroLimit A)
    (hprop2 : ∀ A ∈ T', ∀ B ∈ T',
      (quotientMk A = quotientMk B ↔ extendChainMod C φ' A = extendChainMod C φ' B) ∧
      (quotientMk A ≤ quotientMk B ↔ extendChainMod C φ' A ⊆ extendChainMod C φ' B) ∧
      (quotientMk A < quotientMk B ↔ extendChainMod C φ' A ⊂ extendChainMod C φ' B)) :
    ∀ S ⊆ T', ⋂₀ (extendChainMod C φ' '' S) ∈ cesaroFamily ∧
      cesaroLimit (⋂₀ (extendChainMod C φ' '' S)) =
        unitInf (cesaroLimit '' (extendChainMod C φ' '' S)) := by
  let φ := extendChainMod C φ'
  have hCchain : IsChain (· ⊆ ·) C := hT'chain.mono hCT'
  have hφ_chain : IsChain (· ⊆ ·) (φ '' T') := extendChainMod_isChain hT'chain hprop2
  intro S hST'
  by_cases hSne : S.Nonempty
  · have hbb : BddBelow (cesaroLimit '' (φ '' S)) :=
      ⟨0, by rintro _ ⟨Y, _, rfl⟩; exact cesaroLimit_nonneg Y⟩
    by_cases hmin : ∃ A ∈ S, ⋂₀ (φ '' S) = φ A
    · obtain ⟨A, hAS, hIeq⟩ := hmin
      rw [hIeq]
      refine ⟨(hprop1 A (hST' hAS)).1, le_antisymm ?_ ?_⟩
      · refine le_unitInf (cesaroLimit_le_one _) ?_
        rintro _ ⟨_, ⟨X, hXS, rfl⟩, rfl⟩
        exact cesaroLimit_mono (hprop1 A (hST' hAS)).1 (hprop1 X (hST' hXS)).1
          (hIeq ▸ Set.sInter_subset_of_mem (Set.mem_image_of_mem φ hXS))
      · exact unitInf_le hbb ⟨φ A, Set.mem_image_of_mem φ hAS, rfl⟩
    · push Not at hmin
      have hproper : ∀ A ∈ S, ⋂₀ (φ '' S) ⊂ φ A := fun A hAS ↦
        ssubset_iff_subset_ne.mpr
          ⟨Set.sInter_subset_of_mem (Set.mem_image_of_mem φ hAS), hmin A hAS⟩
      have hsand : ∀ A ∈ S, ∃ E ∈ C, ⋂₀ (φ '' S) ⊂ φ' E ∧ φ' E ⊂ φ A := by
        intro A hAS
        obtain ⟨y, hyA, hynI⟩ := Set.exists_of_ssubset (hproper A hAS)
        have hexB : ∃ B ∈ S, y ∉ φ B := by
          by_contra hall
          push Not at hall
          exact hynI (Set.mem_sInter.mpr (by rintro _ ⟨B, hBS, rfl⟩; exact hall B hBS))
        obtain ⟨B, hBS, hynB⟩ := hexB
        have hBA : φ B ⊂ φ A := by
          rcases hφ_chain (Set.mem_image_of_mem φ (hST' hBS))
            (Set.mem_image_of_mem φ (hST' hAS)) (fun h ↦ hynB (h ▸ hyA)) with h1 | h2
          · exact ssubset_iff_subset_ne.mpr ⟨h1, fun h ↦ hynB (h ▸ hyA)⟩
          · exact (hynB (h2 hyA)).elim
        have hmkBA : quotientMk B < quotientMk A := (hprop2 B (hST' hBS) A (hST' hAS)).2.2.mpr hBA
        have hBF : quotientMk B ∈ quotientCesaroFamily :=
          mem_quotientCesaroFamily_iff.mpr (hT'F (hST' hBS))
        have hAF : quotientMk A ∈ quotientCesaroFamily :=
          mem_quotientCesaroFamily_iff.mpr (hT'F (hST' hAS))
        obtain ⟨hle, _, _, heq_iff⟩ := quotient_properties_5_cesaro hmkBA.le hBF hAF
        have hpos : 0 < cesaroLimit A - cesaroLimit B := by
          have hne : cesaroLimit B ≠ cesaroLimit A := fun h ↦ hmkBA.ne (heq_iff.mp h)
          simp only [quotientCesaroLimit_mk] at hle hne
          exact sub_pos.mpr (lt_of_le_of_ne hle hne)
        obtain ⟨E₁, hE₁C, E₂, hE₂C, hE₁B, hBE₂, hlt⟩ :=
          happrox B (hST' hBS) (cesaroLimit A - cesaroLimit B) hpos
        have hE₁F : quotientMk E₁ ∈ quotientCesaroFamily :=
          mem_quotientCesaroFamily_iff.mpr (hT'F (hCT' hE₁C))
        have hE₂F : quotientMk E₂ ∈ quotientCesaroFamily :=
          mem_quotientCesaroFamily_iff.mpr (hT'F (hCT' hE₂C))
        have hle1 : cesaroLimit E₁ ≤ cesaroLimit B :=
          (quotient_properties_5_cesaro hE₁B hE₁F hBF).1
        have hlt2 : cesaroLimit E₂ < cesaroLimit A := by linarith
        have hmkE₂A : quotientMk E₂ < quotientMk A := by
          by_cases hEq : E₂ = A
          · exact (hlt2.ne (congrArg cesaroLimit hEq)).elim
          · rcases hT'chain (hCT' hE₂C) (hST' hAS) hEq with hsub | hsup
            · have hmk_le : quotientMk E₂ ≤ quotientMk A := OrderHomClass.mono quotientMk hsub
              refine lt_of_le_of_ne hmk_le fun h ↦ ?_
              have heq_lim := (quotient_properties_5_cesaro hmk_le hE₂F hAF).2.2.2.mpr h
              simp only [quotientCesaroLimit_mk] at heq_lim
              exact hlt2.ne heq_lim
            · have hmk_ge : quotientMk A ≤ quotientMk E₂ := OrderHomClass.mono quotientMk hsup
              have hle_lim := (quotient_properties_5_cesaro hmk_ge hAF hE₂F).1
              simp only [quotientCesaroLimit_mk] at hle_lim
              linarith
        have hφE₂_eq : φ' E₂ = φ E₂ :=
          (extendChainMod_apply_of_mem hCchain hCinj_mk hφ'mono hE₂C).symm
        refine ⟨E₂, hE₂C, ?_, ?_⟩
        · rw [hφE₂_eq]
          exact ssubset_of_ssubset_of_subset (hproper B hBS)
            ((hprop2 B (hST' hBS) E₂ (hCT' hE₂C)).2.1.mp hBE₂)
        · rw [hφE₂_eq]
          exact (hprop2 E₂ (hCT' hE₂C) A (hST' hAS)).2.2.mp hmkE₂A
      let ℬ : Set (Set ℕ) := {E ∈ C | ⋂₀ (φ '' S) ⊂ φ' E}
      have hℬC : ℬ ⊆ C := fun _ h ↦ h.1
      have hℬne : ℬ.Nonempty := by
        obtain ⟨A, hAS⟩ := hSne
        obtain ⟨E, hEC, hIE, _⟩ := hsand A hAS
        exact ⟨E, hEC, hIE⟩
      have hIeq : ⋂₀ (φ '' S) = ⋂₀ (φ' '' ℬ) := by
        refine Set.Subset.antisymm ?_ ?_
        · refine Set.subset_sInter ?_
          rintro _ ⟨E, ⟨_, hIE⟩, rfl⟩
          exact hIE.1
        · intro x hx
          by_contra hxnI
          have hexA : ∃ A ∈ S, x ∉ φ A := by
            by_contra hall
            push Not at hall
            exact hxnI (Set.mem_sInter.mpr (by rintro _ ⟨A, hAS, rfl⟩; exact hall A hAS))
          obtain ⟨A, hAS, hxnA⟩ := hexA
          obtain ⟨E, hEC, hIE, hEA⟩ := hsand A hAS
          exact hxnA (hEA.1 (Set.mem_sInter.mp hx (φ' E) ⟨E, ⟨hEC, hIE⟩, rfl⟩))
      obtain ⟨hIF, hIlim⟩ := hφ'3b ℬ hℬC
      have hbbℬ : BddBelow (cesaroLimit '' (φ' '' ℬ)) :=
        ⟨0, by rintro _ ⟨Y, _, rfl⟩; exact cesaroLimit_nonneg Y⟩
      have hinf_eq : unitInf (cesaroLimit '' (φ' '' ℬ)) = unitInf (cesaroLimit '' (φ '' S)) := by
        refine le_antisymm (le_unitInf (unitInf_le_one hbbℬ (by
            rintro _ ⟨Y, _, rfl⟩; exact cesaroLimit_le_one Y)) ?_)
          (le_unitInf (unitInf_le_one hbb (by
            rintro _ ⟨Y, _, rfl⟩; exact cesaroLimit_le_one Y)) ?_)
        · rintro _ ⟨_, ⟨A, hAS, rfl⟩, rfl⟩
          obtain ⟨E, hEC, hIE, hEA⟩ := hsand A hAS
          exact (unitInf_le hbbℬ ⟨φ' E, Set.mem_image_of_mem φ' ⟨hEC, hIE⟩, rfl⟩).trans
            (cesaroLimit_mono (hφ'1 E hEC).1 (hprop1 A (hST' hAS)).1 hEA.1)
        · rintro _ ⟨_, ⟨E, ⟨hEC, hIE⟩, rfl⟩, rfl⟩
          obtain ⟨y, hyE, hynI⟩ := Set.exists_of_ssubset hIE
          have hexA : ∃ A ∈ S, y ∉ φ A := by
            by_contra hall
            push Not at hall
            exact hynI (Set.mem_sInter.mpr (by rintro _ ⟨A, hAS, rfl⟩; exact hall A hAS))
          obtain ⟨A, hAS, hynA⟩ := hexA
          have hφE_eq : φ' E = φ E :=
            (extendChainMod_apply_of_mem hCchain hCinj_mk hφ'mono hEC).symm
          have hAE : φ A ⊆ φ' E := by
            rw [hφE_eq]
            by_cases hEq : φ A = φ E
            · exact hEq.le
            · rcases hφ_chain (Set.mem_image_of_mem φ (hST' hAS))
                (Set.mem_image_of_mem φ (hCT' hEC)) hEq with h1 | h2
              · exact h1
              · exact (hynA (h2 (hφE_eq ▸ hyE))).elim
          exact (unitInf_le hbb ⟨φ A, Set.mem_image_of_mem φ hAS, rfl⟩).trans
            (cesaroLimit_mono (hprop1 A (hST' hAS)).1 (hφ'1 E hEC).1 hAE)
      rw [hIeq]
      exact ⟨hIF, hIlim.trans hinf_eq⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hSne]
    simp only [Set.image_empty, Set.sInter_empty, cesaroLimit_univ, unitInf_empty]
    exact ⟨univ_mem_cesaroFamily, trivial⟩

private lemma chain_sUnion_inter_Icc_eq_local {C : Set (Set ℕ)} (hne : C.Nonempty)
    (hC : IsChain (· ⊆ ·) C) (N : ℕ) :
    ∃ A ∈ C, (⋃₀ C) ∩ Set.Icc 1 N = A ∩ Set.Icc 1 N := by
  have hfin : ((⋃₀ C) ∩ Set.Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  have hcover : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ ⋃₀ C → ∃ A ∈ C, (F : Set ℕ) ⊆ A := fun F hFC ↦ by
    induction F using Finset.induction_on with
    | empty => obtain ⟨A, hA⟩ := hne; exact ⟨A, hA, by simp⟩
    | @insert x t hxt ih =>
        have hxmem : x ∈ (insert x t : Finset ℕ) := Finset.mem_insert_self x t
        obtain ⟨Ax, hAxC, hxAx⟩ := Set.mem_sUnion.mp (hFC (Finset.mem_coe.mpr hxmem))
        obtain ⟨At, hAtC, htAt⟩ :=
          ih ((Finset.coe_subset.mpr (Finset.subset_insert x t)).trans hFC)
        by_cases hEq : Ax = At
        · refine ⟨Ax, hAxC, fun y hy ↦ ?_⟩
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hxy | hyt
          · rw [hxy]; exact hxAx
          · exact hEq ▸ htAt hyt
        · rcases hC hAxC hAtC hEq with hsub | hsub
          · refine ⟨At, hAtC, fun y hy ↦ ?_⟩
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hxy | hyt
            · rw [hxy]; exact hsub hxAx
            · exact htAt hyt
          · refine ⟨Ax, hAxC, fun y hy ↦ ?_⟩
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hxy | hyt
            · rw [hxy]; exact hxAx
            · exact hsub (htAt hyt)
  obtain ⟨A, hAC, hsub⟩ := hcover hfin.toFinset (by simp)
  exact ⟨A, hAC, Set.Subset.antisymm (fun x hx ↦ ⟨hsub (by simpa using hx), hx.2⟩)
    (Set.inter_subset_inter_left _ (Set.subset_sUnion_of_mem hAC))⟩

private lemma extendChainMod_prop4 {T' C : Set (Set ℕ)} (hT'F : T' ⊆ cesaroFamily)
    (hT'chain : IsChain (· ⊆ ·) T') (hCT' : C ⊆ T') (hCinj_mk : Set.InjOn quotientMk C)
    (happrox : ∀ A ∈ T', ∀ ε > 0, ∃ B ∈ C, ∃ E ∈ C,
      quotientMk B ≤ quotientMk A ∧ quotientMk A ≤ quotientMk E ∧
        cesaroLimit E - cesaroLimit B < ε)
    {φ' : Set ℕ → Set ℕ}
    (hφ'1 : ∀ B ∈ C, φ' B ∈ cesaroFamily ∧ φ' B ∆ B ∈ nullSets ∧
      cesaroLimit (φ' B) = cesaroLimit B)
    (hφ'mono : ∀ B₁ ∈ C, ∀ B₂ ∈ C, B₁ ⊆ B₂ → φ' B₁ ⊆ φ' B₂)
    (hφ'4 : ∀ X ∈ chainUnionClosure (φ' '' C), ∀ N : ℕ, partialAvg X N ≤ cesaroLimit X)
    (hprop1 : ∀ A ∈ T', extendChainMod C φ' A ∈ cesaroFamily ∧
      extendChainMod C φ' A ∆ A ∈ nullSets ∧
      cesaroLimit (extendChainMod C φ' A) = cesaroLimit A)
    (hprop2 : ∀ A ∈ T', ∀ B ∈ T',
      (quotientMk A = quotientMk B ↔ extendChainMod C φ' A = extendChainMod C φ' B) ∧
      (quotientMk A ≤ quotientMk B ↔ extendChainMod C φ' A ⊆ extendChainMod C φ' B) ∧
      (quotientMk A < quotientMk B ↔ extendChainMod C φ' A ⊂ extendChainMod C φ' B))
    (hprop3 : ∀ S ⊆ T',
      (⋃₀ (extendChainMod C φ' '' S) ∈ cesaroFamily ∧
        cesaroLimit (⋃₀ (extendChainMod C φ' '' S)) =
          unitSup (cesaroLimit '' (extendChainMod C φ' '' S))) ∧
      (⋂₀ (extendChainMod C φ' '' S) ∈ cesaroFamily ∧
        cesaroLimit (⋂₀ (extendChainMod C φ' '' S)) =
          unitInf (cesaroLimit '' (extendChainMod C φ' '' S)))) :
    ∀ X ∈ chainClosure (extendChainMod C φ' '' T'), ∀ N : ℕ,
      partialAvg X N ≤ cesaroLimit X := by
  let φ := extendChainMod C φ'
  have hCchain : IsChain (· ⊆ ·) C := hT'chain.mono hCT'
  have hφ_chain : IsChain (· ⊆ ·) (φ '' T') := extendChainMod_isChain hT'chain hprop2
  have hU_case : ∀ S ⊆ T', ∀ N : ℕ, partialAvg (⋃₀ (φ '' S)) N ≤ cesaroLimit (⋃₀ (φ '' S)) := by
    intro S hST' N
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases hSne : S.Nonempty
    · obtain ⟨_, ⟨B, hBS, rfl⟩, hinter⟩ :=
        chain_sUnion_inter_Icc_eq_local (hSne.image φ) (hφ_chain.mono (Set.image_mono hST')) N
      obtain ⟨E₁, hE₁C, E₂, hE₂C, hE₁B, hBE₂, hlt⟩ := happrox B (hST' hBS) ε hε
      have hE₁F : quotientMk E₁ ∈ quotientCesaroFamily :=
        mem_quotientCesaroFamily_iff.mpr (hT'F (hCT' hE₁C))
      have hBF : quotientMk B ∈ quotientCesaroFamily :=
        mem_quotientCesaroFamily_iff.mpr (hT'F (hST' hBS))
      have hle1 : cesaroLimit E₁ ≤ cesaroLimit B :=
        (quotient_properties_5_cesaro hE₁B hE₁F hBF).1
      have hφB_sub : φ B ⊆ φ' E₂ := by
        rw [← extendChainMod_apply_of_mem hCchain hCinj_mk hφ'mono hE₂C]
        exact extendChainMod_mono_mk C φ' hBE₂
      have hbdd : BddAbove (cesaroLimit '' (φ '' S)) :=
        ⟨1, by rintro _ ⟨Y, _, rfl⟩; exact cesaroLimit_le_one Y⟩
      have hB_le_U : cesaroLimit (φ B) ≤ cesaroLimit (⋃₀ (φ '' S)) := by
        rw [(hprop3 S hST').1.2]
        exact le_unitSup hbdd ⟨φ B, Set.mem_image_of_mem φ hBS, rfl⟩
      calc partialAvg (⋃₀ (φ '' S)) N
          = partialAvg (φ B) N := partialAvg_eq_of_inter_Icc_eq hinter
        _ ≤ partialAvg (φ' E₂) N := partialAvg_mono hφB_sub N
        _ ≤ cesaroLimit (φ' E₂) :=
            hφ'4 (φ' E₂) (subset_chainUnionClosure _ (Set.mem_image_of_mem φ' hE₂C)) N
        _ = cesaroLimit E₂ := (hφ'1 E₂ hE₂C).2.2
        _ ≤ cesaroLimit B + ε := by linarith
        _ = cesaroLimit (φ B) + ε := by rw [(hprop1 B (hST' hBS)).2.2]
        _ ≤ cesaroLimit (⋃₀ (φ '' S)) + ε := by linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hSne]
      simp only [Set.image_empty, Set.sUnion_empty, partialAvg_empty, cesaroLimit_empty]
      linarith
  rintro X (⟨𝒰, h𝒰, rfl⟩ | ⟨𝒰, h𝒰, rfl⟩) N
  · let S : Set (Set ℕ) := {A ∈ T' | φ A ∈ 𝒰}
    have hST' : S ⊆ T' := fun _ h ↦ h.1
    have himg : φ '' S = 𝒰 := by
      ext Y
      simp only [Set.mem_image, S, Set.mem_ofPred_eq]
      refine ⟨fun ⟨A, ⟨_, hAU⟩, hYA⟩ ↦ hYA ▸ hAU, fun hYU ↦ ?_⟩
      obtain ⟨A, hAT', rfl⟩ := h𝒰 hYU
      exact ⟨A, ⟨hAT', hYU⟩, rfl⟩
    rw [← himg]
    exact hU_case S hST' N
  · let S : Set (Set ℕ) := {A ∈ T' | φ A ∈ 𝒰}
    have hST' : S ⊆ T' := fun _ h ↦ h.1
    have himg : φ '' S = 𝒰 := by
      ext Y
      simp only [Set.mem_image, S, Set.mem_ofPred_eq]
      refine ⟨fun ⟨A, ⟨_, hAU⟩, hYA⟩ ↦ hYA ▸ hAU, fun hYU ↦ ?_⟩
      obtain ⟨A, hAT', rfl⟩ := h𝒰 hYU
      exact ⟨A, ⟨hAT', hYU⟩, rfl⟩
    rw [← himg]
    by_cases hSne : S.Nonempty
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hSne_lim : (cesaroLimit '' (φ '' S)).Nonempty := (hSne.image φ).image _
      have hlt : sInf (cesaroLimit '' (φ '' S)) < cesaroLimit (⋂₀ (φ '' S)) + ε := by
        rw [← unitInf_of_nonempty hSne_lim, ← (hprop3 S hST').2.2]
        linarith
      obtain ⟨_, ⟨_, ⟨B, hBS, rfl⟩, rfl⟩, hBlt⟩ := exists_lt_of_csInf_lt hSne_lim hlt
      have hsub : ⋂₀ (φ '' S) ⊆ φ B :=
        Set.sInter_subset_of_mem (Set.mem_image_of_mem φ hBS)
      have hB_single : φ B = ⋃₀ (φ '' {B}) := by rw [Set.image_singleton, Set.sUnion_singleton]
      calc partialAvg (⋂₀ (φ '' S)) N
          ≤ partialAvg (φ B) N := partialAvg_mono hsub N
        _ ≤ cesaroLimit (φ B) := by
            rw [hB_single]
            exact hU_case {B} (Set.singleton_subset_iff.mpr (hST' hBS)) N
        _ ≤ cesaroLimit (⋂₀ (φ '' S)) + ε := hBlt.le
    · rw [Set.not_nonempty_iff_eq_empty.mp hSne]
      simp only [Set.image_empty, Set.sInter_empty, cesaroLimit_univ]
      exact partialAvg_le_one Set.univ N

private lemma extendChainMod_prop5 {T' : Set (Set ℕ)} (hT'F : T' ⊆ cesaroFamily)
    {φ : Set ℕ → Set ℕ}
    (hprop1 : ∀ A ∈ T', φ A ∈ cesaroFamily ∧ φ A ∆ A ∈ nullSets ∧
      cesaroLimit (φ A) = cesaroLimit A)
    (hprop3 : ∀ S ⊆ T',
      (⋃₀ (φ '' S) ∈ cesaroFamily ∧
        cesaroLimit (⋃₀ (φ '' S)) = unitSup (cesaroLimit '' (φ '' S))) ∧
      (⋂₀ (φ '' S) ∈ cesaroFamily ∧
        cesaroLimit (⋂₀ (φ '' S)) = unitInf (cesaroLimit '' (φ '' S)))) :
    ∀ ρ : Set ℕ → Set ℕ,
      (∀ A ∈ T', ρ A ∈ cesaroFamily ∧ ρ A ∆ A ∈ nullSets) →
      ∀ S ⊆ T',
        (⋃₀ (ρ '' S) ∈ cesaroFamily →
          cesaroLimit (⋃₀ (ρ '' S)) = unitSup (cesaroLimit '' (ρ '' S)) →
          (⋃₀ (φ '' S)) ∆ (⋃₀ (ρ '' S)) ∈ nullSets) ∧
        (⋂₀ (ρ '' S) ∈ cesaroFamily →
          cesaroLimit (⋂₀ (ρ '' S)) = unitInf (cesaroLimit '' (ρ '' S)) →
          (⋂₀ (φ '' S)) ∆ (⋂₀ (ρ '' S)) ∈ nullSets) := by
  intro ρ hρ S hST'
  have hρ_lim : ∀ A ∈ S, cesaroLimit (ρ A) = cesaroLimit A := fun A hAS ↦
    (mem_cesaroFamily_of_symmDiff_null (symmDiff_comm (ρ A) A ▸ (hρ A (hST' hAS)).2)
      (hT'F (hST' hAS))).2
  have himg_φ : cesaroLimit '' (φ '' S) = cesaroLimit '' S := by
    ext x; simp only [Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨A, hAS, rfl⟩, rfl⟩
      exact ⟨A, hAS, (hprop1 A (hST' hAS)).2.2.symm⟩
    · rintro ⟨A, hAS, rfl⟩
      exact ⟨φ A, ⟨A, hAS, rfl⟩, (hprop1 A (hST' hAS)).2.2⟩
  have himg_ρ : cesaroLimit '' (ρ '' S) = cesaroLimit '' S := by
    ext x; simp only [Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨A, hAS, rfl⟩, rfl⟩
      exact ⟨A, hAS, (hρ_lim A hAS).symm⟩
    · rintro ⟨A, hAS, rfl⟩
      exact ⟨ρ A, ⟨A, hAS, rfl⟩, hρ_lim A hAS⟩
  refine ⟨fun hρUF hρUlim ↦ ?_, fun hρIF hρIlim ↦ ?_⟩
  · by_cases hSne : S.Nonempty
    · let τ : Set ℕ → Set ℕ := fun A ↦ φ A ∩ ρ A
      have hτ_props : ∀ A ∈ S, τ A ∈ cesaroFamily ∧ cesaroLimit (τ A) = cesaroLimit A := by
        intro A hAS
        have hφρ : φ A ∆ ρ A ∈ nullSets :=
          symmDiff_mem_nullSets_trans (hprop1 A (hST' hAS)).2.1
            (symmDiff_comm (ρ A) A ▸ (hρ A (hST' hAS)).2)
        have hsymm : φ A ∆ τ A ∈ nullSets := by
          refine mem_nullSets_subset hφρ fun x hx ↦ ?_
          simp only [Set.mem_symmDiff, τ, Set.mem_inter_iff] at hx ⊢
          tauto
        obtain ⟨hτF, hτlim⟩ := mem_cesaroFamily_of_symmDiff_null hsymm (hprop1 A (hST' hAS)).1
        exact ⟨hτF, hτlim.trans (hprop1 A (hST' hAS)).2.2⟩
      obtain ⟨hφUF, hφUlim⟩ := (hprop3 S hST').1
      rw [himg_φ] at hφUlim
      rw [himg_ρ] at hρUlim
      have hSne_lim : (cesaroLimit '' S).Nonempty := hSne.image _
      have hUτ_sub_φ : ⋃₀ (τ '' S) ⊆ ⋃₀ (φ '' S) := by
        rintro x ⟨_, ⟨A, hAS, rfl⟩, hx⟩
        exact ⟨φ A, Set.mem_image_of_mem φ hAS, hx.1⟩
      have hUτ_sub_ρ : ⋃₀ (τ '' S) ⊆ ⋃₀ (ρ '' S) := by
        rintro x ⟨_, ⟨A, hAS, rfl⟩, hx⟩
        exact ⟨ρ A, Set.mem_image_of_mem ρ hAS, hx.2⟩
      have hdiff_φ : ⋃₀ (φ '' S) \ ⋃₀ (τ '' S) ∈ nullSets := by
        rw [mem_nullSets_iff_upperCesaro_eq_zero]
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (upperCesaro_nonneg _)
        rw [zero_add]
        have hlt : cesaroLimit (⋃₀ (φ '' S)) - ε < sSup (cesaroLimit '' S) := by
          rw [← unitSup_of_nonempty hSne_lim, ← hφUlim]; linarith
        obtain ⟨_, ⟨A, hAS, rfl⟩, hAlt⟩ := exists_lt_of_lt_csSup hSne_lim hlt
        have hτA_sub : τ A ⊆ ⋃₀ (φ '' S) :=
          (Set.subset_sUnion_of_mem (Set.mem_image_of_mem τ hAS)).trans hUτ_sub_φ
        have hsub : ⋃₀ (φ '' S) \ ⋃₀ (τ '' S) ⊆ ⋃₀ (φ '' S) \ τ A :=
          Set.sdiff_subset_sdiff_right (Set.subset_sUnion_of_mem (Set.mem_image_of_mem τ hAS))
        obtain ⟨hτAF, hτAlim⟩ := hτ_props A hAS
        have hle := upperCesaro_mono hsub
        rw [← cesaroLimit_eq_upperCesaro (sdiff_mem_cesaroFamily hτA_sub hτAF hφUF),
          cesaroLimit_sdiff hτA_sub hτAF hφUF, hτAlim] at hle
        linarith
      have hdiff_ρ : ⋃₀ (ρ '' S) \ ⋃₀ (τ '' S) ∈ nullSets := by
        rw [mem_nullSets_iff_upperCesaro_eq_zero]
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (upperCesaro_nonneg _)
        rw [zero_add]
        have hlt : cesaroLimit (⋃₀ (ρ '' S)) - ε < sSup (cesaroLimit '' S) := by
          rw [← unitSup_of_nonempty hSne_lim, ← hρUlim]; linarith
        obtain ⟨_, ⟨A, hAS, rfl⟩, hAlt⟩ := exists_lt_of_lt_csSup hSne_lim hlt
        have hτA_sub : τ A ⊆ ⋃₀ (ρ '' S) :=
          (Set.subset_sUnion_of_mem (Set.mem_image_of_mem τ hAS)).trans hUτ_sub_ρ
        have hsub : ⋃₀ (ρ '' S) \ ⋃₀ (τ '' S) ⊆ ⋃₀ (ρ '' S) \ τ A :=
          Set.sdiff_subset_sdiff_right (Set.subset_sUnion_of_mem (Set.mem_image_of_mem τ hAS))
        obtain ⟨hτAF, hτAlim⟩ := hτ_props A hAS
        have hle := upperCesaro_mono hsub
        rw [← cesaroLimit_eq_upperCesaro (sdiff_mem_cesaroFamily hτA_sub hτAF hρUF),
          cesaroLimit_sdiff hτA_sub hτAF hρUF, hτAlim] at hle
        linarith
      refine mem_nullSets_subset (union_mem_nullSets hdiff_φ hdiff_ρ) fun x hx ↦ ?_
      simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff] at hx ⊢
      rcases hx with ⟨hxφ, hxρ⟩ | ⟨hxρ, hxφ⟩
      · exact Or.inl ⟨hxφ, fun hxτ ↦ hxρ (hUτ_sub_ρ hxτ)⟩
      · exact Or.inr ⟨hxρ, fun hxτ ↦ hxφ (hUτ_sub_φ hxτ)⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hSne]
      simpa using empty_mem_nullSets
  · by_cases hSne : S.Nonempty
    · let σ : Set ℕ → Set ℕ := fun A ↦ φ A ∪ ρ A
      have hσ_props : ∀ A ∈ S, σ A ∈ cesaroFamily ∧ cesaroLimit (σ A) = cesaroLimit A := by
        intro A hAS
        have hφρ : φ A ∆ ρ A ∈ nullSets :=
          symmDiff_mem_nullSets_trans (hprop1 A (hST' hAS)).2.1
            (symmDiff_comm (ρ A) A ▸ (hρ A (hST' hAS)).2)
        have hsymm : φ A ∆ σ A ∈ nullSets := by
          refine mem_nullSets_subset hφρ fun x hx ↦ ?_
          simp only [Set.mem_symmDiff, σ, Set.mem_union] at hx ⊢
          tauto
        obtain ⟨hσF, hσlim⟩ := mem_cesaroFamily_of_symmDiff_null hsymm (hprop1 A (hST' hAS)).1
        exact ⟨hσF, hσlim.trans (hprop1 A (hST' hAS)).2.2⟩
      obtain ⟨hφIF, hφIlim⟩ := (hprop3 S hST').2
      rw [himg_φ] at hφIlim
      rw [himg_ρ] at hρIlim
      have hSne_lim : (cesaroLimit '' S).Nonempty := hSne.image _
      have hφ_sub_Iσ : ⋂₀ (φ '' S) ⊆ ⋂₀ (σ '' S) := by
        refine Set.subset_sInter ?_
        rintro _ ⟨A, hAS, rfl⟩
        exact (Set.sInter_subset_of_mem (Set.mem_image_of_mem φ hAS)).trans Set.subset_union_left
      have hρ_sub_Iσ : ⋂₀ (ρ '' S) ⊆ ⋂₀ (σ '' S) := by
        refine Set.subset_sInter ?_
        rintro _ ⟨A, hAS, rfl⟩
        exact (Set.sInter_subset_of_mem (Set.mem_image_of_mem ρ hAS)).trans Set.subset_union_right
      have hdiff_φ : ⋂₀ (σ '' S) \ ⋂₀ (φ '' S) ∈ nullSets := by
        rw [mem_nullSets_iff_upperCesaro_eq_zero]
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (upperCesaro_nonneg _)
        rw [zero_add]
        have hlt : sInf (cesaroLimit '' S) < cesaroLimit (⋂₀ (φ '' S)) + ε := by
          rw [← unitInf_of_nonempty hSne_lim, ← hφIlim]; linarith
        obtain ⟨_, ⟨A, hAS, rfl⟩, hAlt⟩ := exists_lt_of_csInf_lt hSne_lim hlt
        have hIφ_sub_σA : ⋂₀ (φ '' S) ⊆ σ A :=
          hφ_sub_Iσ.trans (Set.sInter_subset_of_mem (Set.mem_image_of_mem σ hAS))
        have hsub : ⋂₀ (σ '' S) \ ⋂₀ (φ '' S) ⊆ σ A \ ⋂₀ (φ '' S) :=
          Set.sdiff_subset_sdiff_left (Set.sInter_subset_of_mem (Set.mem_image_of_mem σ hAS))
        obtain ⟨hσAF, hσAlim⟩ := hσ_props A hAS
        have hle := upperCesaro_mono hsub
        rw [← cesaroLimit_eq_upperCesaro (sdiff_mem_cesaroFamily hIφ_sub_σA hφIF hσAF),
          cesaroLimit_sdiff hIφ_sub_σA hφIF hσAF, hσAlim] at hle
        linarith
      have hdiff_ρ : ⋂₀ (σ '' S) \ ⋂₀ (ρ '' S) ∈ nullSets := by
        rw [mem_nullSets_iff_upperCesaro_eq_zero]
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (upperCesaro_nonneg _)
        rw [zero_add]
        have hlt : sInf (cesaroLimit '' S) < cesaroLimit (⋂₀ (ρ '' S)) + ε := by
          rw [← unitInf_of_nonempty hSne_lim, ← hρIlim]; linarith
        obtain ⟨_, ⟨A, hAS, rfl⟩, hAlt⟩ := exists_lt_of_csInf_lt hSne_lim hlt
        have hIρ_sub_σA : ⋂₀ (ρ '' S) ⊆ σ A :=
          hρ_sub_Iσ.trans (Set.sInter_subset_of_mem (Set.mem_image_of_mem σ hAS))
        have hsub : ⋂₀ (σ '' S) \ ⋂₀ (ρ '' S) ⊆ σ A \ ⋂₀ (ρ '' S) :=
          Set.sdiff_subset_sdiff_left (Set.sInter_subset_of_mem (Set.mem_image_of_mem σ hAS))
        obtain ⟨hσAF, hσAlim⟩ := hσ_props A hAS
        have hle := upperCesaro_mono hsub
        rw [← cesaroLimit_eq_upperCesaro (sdiff_mem_cesaroFamily hIρ_sub_σA hρIF hσAF),
          cesaroLimit_sdiff hIρ_sub_σA hρIF hσAF, hσAlim] at hle
        linarith
      refine mem_nullSets_subset (union_mem_nullSets hdiff_φ hdiff_ρ) fun x hx ↦ ?_
      simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff] at hx ⊢
      rcases hx with ⟨hxφ, hxρ⟩ | ⟨hxρ, hxφ⟩
      · exact Or.inr ⟨hφ_sub_Iσ hxφ, hxρ⟩
      · exact Or.inl ⟨hρ_sub_Iσ hxρ, hxφ⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hSne]
      simpa using empty_mem_nullSets

/-! ### Main Theorem (`thm:nullmodification_thm`) -/

private lemma chainClosure_inter_cesaroFamily_eq {T : Set (Set ℕ)} (hTF : T ⊆ cesaroFamily)
    (hT : IsChain (· ⊆ ·) T) :
    let T' := chainClosure T ∩ cesaroFamily
    T ⊆ T' ∧ chainClosure T' ∩ cesaroFamily = T' := by
  intro T'
  have hTT' : T ⊆ T' := Set.subset_inter (subset_chainClosure T) hTF
  refine ⟨hTT', Set.Subset.antisymm ?_ (Set.subset_inter (subset_chainClosure T')
    Set.inter_subset_right)⟩
  rintro X ⟨hX, hXF⟩
  refine ⟨?_, hXF⟩
  rcases hX with ⟨C, hCT', rfl⟩ | ⟨C, hCT', rfl⟩
  · exact (basicfacts_closed hT (hCT'.trans Set.inter_subset_left)).1
  · exact (basicfacts_closed hT (hCT'.trans Set.inter_subset_left)).2

/-- **Theorem `nullmodification_thm`** (`main.tex:930-957`): For any chain
$\mathcal{T} \subseteq \mathcal{F}$, setting $\mathcal{T}' := \mathcal{T}_* \cap \mathcal{F}$,
there exists a map $\phi : \mathcal{P}(\mathbb{N}) \to \mathcal{P}(\mathbb{N})$ such that:
1. $\phi(A) \in \mathcal{F}$ and $\phi(A) \triangle A \in \mathcal{N}$ for all $A \in \mathcal{T}'$;
2. for all $A, B \in \mathcal{T}'$, $[A] = [B] \iff \phi(A) = \phi(B)$ and
   $[A] < [B] \iff \phi(A) \subset \phi(B)$;
3. for every $\mathcal{S} \subseteq \mathcal{T}'$, $\bigcup \phi(\mathcal{S}) \in \mathcal{F}$
   with $\nu(\bigcup \phi(\mathcal{S})) = \sup_{A \in \phi(\mathcal{S})} \nu(A)$ and
   $\bigcap \phi(\mathcal{S}) \in \mathcal{F}$ with $\nu(\bigcap \phi(\mathcal{S})) =
   \inf_{A \in \phi(\mathcal{S})} \nu(A)$;
4. $\nu_N(A) \le \nu(A)$ for all $A \in \phi(\mathcal{T}')_*$ and $N \in \mathbb{N}$;
5. for any $\rho$ with $\rho(A) \in \mathcal{F}$ and $\rho(A) \triangle A \in \mathcal{N}$ on
   $\mathcal{T}'$ and any $\mathcal{S} \subseteq \mathcal{T}'$, if $\bigcup \rho(\mathcal{S})$
   satisfies the supremum limit condition then $(\bigcup \phi(\mathcal{S})) \triangle
   (\bigcup \rho(\mathcal{S})) \in \mathcal{N}$, and if $\bigcap \rho(\mathcal{S})$ satisfies the
   infimum limit condition then $(\bigcap \phi(\mathcal{S})) \triangle
   (\bigcap \rho(\mathcal{S})) \in \mathcal{N}$. -/
theorem nullmodification_thm {T : Set (Set ℕ)} (hTF : T ⊆ cesaroFamily)
    (hT : IsChain (· ⊆ ·) T) :
    let T' := chainClosure T ∩ cesaroFamily
    ∃ φ : Set ℕ → Set ℕ,
      (∀ A ∈ T', φ A ∈ cesaroFamily ∧ φ A ∆ A ∈ nullSets) ∧
      (∀ A ∈ T', ∀ B ∈ T',
        (quotientMk A = quotientMk B ↔ φ A = φ B) ∧
        (quotientMk A < quotientMk B ↔ φ A ⊂ φ B)) ∧
      (∀ S ⊆ T',
        (⋃₀ (φ '' S) ∈ cesaroFamily ∧
          cesaroLimit (⋃₀ (φ '' S)) = unitSup (cesaroLimit '' (φ '' S))) ∧
        (⋂₀ (φ '' S) ∈ cesaroFamily ∧
          cesaroLimit (⋂₀ (φ '' S)) = unitInf (cesaroLimit '' (φ '' S)))) ∧
      (∀ A ∈ chainClosure (φ '' T'), ∀ N : ℕ, partialAvg A N ≤ cesaroLimit A) ∧
      (∀ ρ : Set ℕ → Set ℕ,
        (∀ A ∈ T', ρ A ∈ cesaroFamily ∧ ρ A ∆ A ∈ nullSets) →
        ∀ S ⊆ T',
          (⋃₀ (ρ '' S) ∈ cesaroFamily →
            cesaroLimit (⋃₀ (ρ '' S)) = unitSup (cesaroLimit '' (ρ '' S)) →
            (⋃₀ (φ '' S)) ∆ (⋃₀ (ρ '' S)) ∈ nullSets) ∧
          (⋂₀ (ρ '' S) ∈ cesaroFamily →
            cesaroLimit (⋂₀ (ρ '' S)) = unitInf (cesaroLimit '' (ρ '' S)) →
            (⋂₀ (φ '' S)) ∆ (⋂₀ (ρ '' S)) ∈ nullSets)) := by
  intro T'
  have hT'_id := chainClosure_inter_cesaroFamily_eq hTF hT
  have hT'F : T' ⊆ cesaroFamily := Set.inter_subset_right
  have hT'chain : IsChain (· ⊆ ·) T' := (basicfacts_isChain hT).2.2.mono Set.inter_subset_left
  obtain ⟨C, hCT', hCcnt, hCinj_mk, hCinj, happrox⟩ :=
    exists_countable_rep_subchain hT'F hT'chain
  obtain ⟨φ', hφ'1, hφ'2, hφ'3, hφ'4⟩ :=
    exists_twoside_countable_mod (hCT'.trans hT'F) (hT'chain.mono hCT') hCcnt hCinj
  have hφ'mono : ∀ B₁ ∈ C, ∀ B₂ ∈ C, B₁ ⊆ B₂ → φ' B₁ ⊆ φ' B₂ := fun B₁ hB₁ B₂ hB₂ hsub ↦
    (hφ'2 B₁ hB₁ B₂ hB₂).2.1.mp hsub
  have hprop1 := extendChainMod_prop1 hT'F hT'chain hCT' hCinj_mk happrox hφ'1 hφ'mono
  have hprop2 := extendChainMod_prop2 hprop1
  have hprop3 : ∀ S ⊆ T',
      (⋃₀ (extendChainMod C φ' '' S) ∈ cesaroFamily ∧
        cesaroLimit (⋃₀ (extendChainMod C φ' '' S)) =
          unitSup (cesaroLimit '' (extendChainMod C φ' '' S))) ∧
      (⋂₀ (extendChainMod C φ' '' S) ∈ cesaroFamily ∧
        cesaroLimit (⋂₀ (extendChainMod C φ' '' S)) =
          unitInf (cesaroLimit '' (extendChainMod C φ' '' S))) := fun S hST' ↦
    ⟨extendChainMod_prop3a hT'chain hCT' hCinj_mk hφ'mono
      (fun ℬ hℬC ↦ (hφ'3 ℬ hℬC).1) hprop1 hprop2 S hST',
     extendChainMod_prop3b hT'F hT'chain hCT' hCinj_mk happrox hφ'1 hφ'mono
      (fun ℬ hℬC ↦ (hφ'3 ℬ hℬC).2) hprop1 hprop2 S hST'⟩
  have hprop4 := extendChainMod_prop4 hT'F hT'chain hCT' hCinj_mk happrox hφ'1 hφ'mono
    hφ'4 hprop1 hprop2 hprop3
  have hprop5 := extendChainMod_prop5 hT'F hprop1 hprop3
  exact ⟨extendChainMod C φ',
    fun A hAT' ↦ ⟨(hprop1 A hAT').1, (hprop1 A hAT').2.1⟩,
    fun A hAT' B hBT' ↦ ⟨(hprop2 A hAT' B hBT').1, (hprop2 A hAT' B hBT').2.2⟩,
    hprop3, hprop4, hprop5⟩

end Papers.arxiv_2107_01020
