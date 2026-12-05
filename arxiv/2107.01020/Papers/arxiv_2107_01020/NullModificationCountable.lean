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

/-!
# One-Sided Null Modification of Countable Chains and Disjoint Sequences (Section 5, Part 2)

This module formalizes the second part of Section 5 (`main.tex`, lines 749–906) of
`arXiv:2107.01020`:

- Chain sub-intervals `chainIoc` ($\mathcal{C}(A, B]$) and left end-points `IsLeftEndpoint`,
  together with countability (`countable_leftEndpoints`) and limit-uniqueness
  (`leftEndpoint_unique_limit`).
- Lemma `nullmodification_oneside`: one-sided null modification $\psi$ on any countable chain
  $\mathcal{C} \subseteq \mathcal{F}$ with injective Cesàro limit $\nu$.
- Corollary `nullmodification_sequence`: null modification of a countable pairwise disjoint
  sequence $\{A_k\}_{k \in \mathbb{N}} \subseteq \mathcal{F}$ making $\nu$ countably additive on
  $\{A_k'\}_{k \in \mathbb{N}}$.

## Source correspondence

- `main.tex` (`arXiv:2107.01020`, Section 5):
  - Line 751: `chainIoc`
  - Lines 755–760: `IsLeftEndpoint`, `countable_leftEndpoints`, `leftEndpoint_unique_limit`
  - `lem:nullmodification_oneside`: `nullmodification_oneside`
  - `cor:nullmodification_sequence`: `nullmodification_sequence`

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2107_01020

open Filter Function Set
open scoped Topology symmDiff

/-! ### Chain Sub-Intervals and Left End-Points (`main.tex:751-760`) -/

/-- The chain sub-interval $\mathcal{C}(A, B] := \{X \in \mathcal{C} \mid A \subset X \subseteq B\}$
(`main.tex:751`). -/
@[expose] def chainIoc (C : Set (Set ℕ)) (A B : Set ℕ) : Set (Set ℕ) :=
  {X ∈ C | A ⊂ X ∧ X ⊆ B}

/-- Unfolding formula for `chainIoc`. -/
lemma chainIoc_def (C : Set (Set ℕ)) (A B : Set ℕ) :
    chainIoc C A B = {X ∈ C | A ⊂ X ∧ X ⊆ B} := rfl

/-- Membership characterization for `chainIoc`. -/
@[simp] lemma mem_chainIoc {C : Set (Set ℕ)} {A B X : Set ℕ} :
    X ∈ chainIoc C A B ↔ X ∈ C ∧ A ⊂ X ∧ X ⊆ B := Iff.rfl

/-- Every diagonal chain sub-interval $\mathcal{C}(A, A]$ is empty. -/
@[simp] lemma chainIoc_self (C : Set (Set ℕ)) (A : Set ℕ) :
    chainIoc C A A = ∅ := by
  ext X
  simp only [mem_chainIoc, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hAX hXA
  exact hAX.not_subset hXA

/-- A set $L \subseteq \mathbb{N}$ is a *left end-point* of a chain $\mathcal{C}$ if $L = \bigcap
\mathcal{S}$ for some $\mathcal{S} \subseteq \mathcal{C}$, $L \in \mathcal{F}$, and there exists
$\varepsilon > 0$ such that every $A \in \mathcal{C}$ with $d_\nu(A, L) < \varepsilon$ satisfies
$L \subseteq A$ (`main.tex:755-759`). -/
@[expose] def IsLeftEndpoint (C : Set (Set ℕ)) (L : Set ℕ) : Prop :=
  (∃ S ⊆ C, L = ⋂₀ S) ∧ L ∈ cesaroFamily ∧
    ∃ ε > 0, ∀ A ∈ C, cesaroDist A L < ε → L ⊆ A

/-- Unfolding formula for `IsLeftEndpoint`. -/
lemma isLeftEndpoint_def (C : Set (Set ℕ)) (L : Set ℕ) :
    IsLeftEndpoint C L ↔
      (∃ S ⊆ C, L = ⋂₀ S) ∧ L ∈ cesaroFamily ∧
        ∃ ε > 0, ∀ A ∈ C, cesaroDist A L < ε → L ⊆ A := Iff.rfl

private lemma isLeftEndpoint_mem_chainClosure {C : Set (Set ℕ)} {L : Set ℕ}
    (hL : IsLeftEndpoint C L) : L ∈ chainClosure C := by
  obtain ⟨⟨S, hSC, rfl⟩, _, _⟩ := hL
  exact Or.inr ⟨S, hSC, rfl⟩

private lemma chain_union_leftEndpoints_isChain {C : Set (Set ℕ)} (hC : IsChain (· ⊆ ·) C) :
    IsChain (· ⊆ ·) (C ∪ {L : Set ℕ | IsLeftEndpoint C L}) := by
  have hsub : C ∪ {L : Set ℕ | IsLeftEndpoint C L} ⊆ chainClosure C := by
    rintro X (hXC | hXL)
    · exact subset_chainClosure C hXC
    · exact isLeftEndpoint_mem_chainClosure hXL
  exact (basicfacts_isChain hC).2.2.mono hsub

/-- Every chain $\mathcal{C} \subseteq \mathcal{F}$ has at most countably many left end-points
(`main.tex:760`), because each left end-point $L$ owns a disjoint left gap
$(\nu(L) - \varepsilon, \nu(L))$ in $\mathbb{R}$ from which a rational can be selected. -/
theorem countable_leftEndpoints {C : Set (Set ℕ)} (_hCF : C ⊆ cesaroFamily)
    (hC : IsChain (· ⊆ ·) C) :
    {L : Set ℕ | IsLeftEndpoint C L}.Countable := by
  classical
  let E : Set (Set ℕ) := {L : Set ℕ | IsLeftEndpoint C L}
  have hEchain : IsChain (· ⊆ ·) E :=
    (chain_union_leftEndpoints_isChain hC).mono Set.subset_union_right
  let f : E → ℚ := fun L ↦
    (exists_rat_btwn (sub_lt_self (cesaroLimit L.1) L.2.2.2.choose_spec.1)).choose
  have hf_inj : Function.Injective f := by
    intro L₁ L₂ heq
    have hq₁ :=
      (exists_rat_btwn (sub_lt_self (cesaroLimit L₁.1) L₁.2.2.2.choose_spec.1)).choose_spec
    have hq₂ :=
      (exists_rat_btwn (sub_lt_self (cesaroLimit L₂.1) L₂.2.2.2.choose_spec.1)).choose_spec
    have hqeq : ((f L₁ : ℚ) : ℝ) = ((f L₂ : ℚ) : ℝ) := congrArg Rat.cast heq
    have haux : ∀ X Y : E, X.1 ⊂ Y.1 →
        (∃ S ⊆ C, X.1 = ⋂₀ S) →
        ∀ ε > 0, (∀ A ∈ C, cesaroDist A Y.1 < ε → Y.1 ⊆ A) →
        cesaroLimit Y.1 - ε < cesaroLimit X.1 → False := by
      intro X Y hXY ⟨S, hSC, hXS⟩ ε _ hgap hlt
      have hex : ∃ A ∈ S, ¬ (Y.1 ⊆ A) := by
        by_contra hall
        push Not at hall
        have hYX : Y.1 ⊆ X.1 := hXS ▸ Set.subset_sInter hall
        exact hXY.not_subset hYX
      obtain ⟨A, hAS, hnotYA⟩ := hex
      have hAC : A ∈ C := hSC hAS
      have hXA : X.1 ⊆ A := hXS ▸ Set.sInter_subset_of_mem hAS
      have hAY : A ⊆ Y.1 := by
        have hYmem : Y.1 ∈ chainClosure C := isLeftEndpoint_mem_chainClosure Y.2
        have hAmem : A ∈ chainClosure C := subset_chainClosure C hAC
        by_cases hEq : A = Y.1
        · exact hEq.le
        · rcases (basicfacts_isChain hC).2.2 hAmem hYmem hEq with h1 | h2
          · exact h1
          · exact (hnotYA h2).elim
      have hdist : cesaroDist A Y.1 = cesaroLimit Y.1 - cesaroLimit A := by
        rw [cesaroDist_comm]
        exact cesaroDist_eq_sub_of_mem_cesaroFamily hAY (_hCF hAC) Y.2.2.1
      have hleA : cesaroLimit X.1 ≤ cesaroLimit A :=
        cesaroLimit_mono X.2.2.1 (_hCF hAC) hXA
      have hdist_lt : cesaroDist A Y.1 < ε := by linarith
      exact hnotYA (hgap A hAC hdist_lt)
    by_cases hEq : L₁.1 = L₂.1
    · exact Subtype.ext hEq
    · rcases hEchain L₁.2 L₂.2 hEq with h12 | h21
      · exact (haux L₁ L₂ (ssubset_iff_subset_ne.mpr ⟨h12, hEq⟩) L₁.2.1 _
          L₂.2.2.2.choose_spec.1 L₂.2.2.2.choose_spec.2 (by linarith [hq₁.2, hq₂.1])).elim
      · exact (haux L₂ L₁ (ssubset_iff_subset_ne.mpr ⟨h21, Ne.symm hEq⟩) L₂.2.1 _
          L₁.2.2.2.choose_spec.1 L₁.2.2.2.choose_spec.2 (by linarith [hq₁.1, hq₂.2])).elim
  exact Set.countable_coe_iff.mp hf_inj.countable

/-- If $L$ is a left end-point of a chain $\mathcal{C} \subseteq \mathcal{F}$ on which $\nu$ is
injective, and $A \in \mathcal{C}$ has $\nu(A) = \nu(L)$, then $A = L$ (`main.tex:784`). -/
theorem leftEndpoint_unique_limit {C : Set (Set ℕ)} (hCF : C ⊆ cesaroFamily)
    (hC : IsChain (· ⊆ ·) C) (hCinj : Set.InjOn cesaroLimit C) {L A : Set ℕ}
    (hL : IsLeftEndpoint C L) (hAC : A ∈ C) (hlim : cesaroLimit A = cesaroLimit L) :
    A = L := by
  obtain ⟨⟨S, hSC, rfl⟩, hLF, ε, hε, hgap⟩ := hL
  by_cases hEq : A = ⋂₀ S
  · exact hEq
  · have hchain := (basicfacts_isChain hC).2.2
    rcases hchain (subset_chainClosure C hAC) (isLeftEndpoint_mem_chainClosure
      ⟨⟨S, hSC, rfl⟩, hLF, ε, hε, hgap⟩) hEq with hAL | hLA
    · have hdist : cesaroDist A (⋂₀ S) = 0 := by
        rw [cesaroDist_comm, cesaroDist_eq_sub_of_mem_cesaroFamily hAL (hCF hAC) hLF, hlim,
          sub_self]
      have hLA' : ⋂₀ S ⊆ A := hgap A hAC (hdist ▸ hε)
      exact Set.Subset.antisymm hAL hLA'
    · have hex : ∃ X ∈ S, ¬ (A ⊆ X) := by
        by_contra hall
        push Not at hall
        exact hEq (Set.Subset.antisymm (Set.subset_sInter hall) hLA)
      obtain ⟨X, hXS, hnotAX⟩ := hex
      have hXC : X ∈ C := hSC hXS
      have hLX : ⋂₀ S ⊆ X := Set.sInter_subset_of_mem hXS
      have hXA : X ⊆ A := by
        by_cases hEq' : X = A
        · exact hEq'.le
        · rcases hC hXC hAC hEq' with h1 | h2
          · exact h1
          · exact (hnotAX h2).elim
      have hle1 : cesaroLimit (⋂₀ S) ≤ cesaroLimit X :=
        cesaroLimit_mono hLF (hCF hXC) hLX
      have hle2 : cesaroLimit X ≤ cesaroLimit A :=
        cesaroLimit_mono (hCF hXC) (hCF hAC) hXA
      have hXlim : cesaroLimit X = cesaroLimit A := by linarith
      exact (hnotAX (hCinj hXC hAC hXlim ▸ Set.Subset.rfl)).elim

/-! ### Augmentation by Left End-Points -/

private def augmentLeftEndpoints (C : Set (Set ℕ)) : Set (Set ℕ) :=
  C ∪ {L : Set ℕ | IsLeftEndpoint C L}

private lemma augmentLeftEndpoints_subset_cesaroFamily {C : Set (Set ℕ)}
    (hCF : C ⊆ cesaroFamily) : augmentLeftEndpoints C ⊆ cesaroFamily := by
  rintro X (hXC | hXL)
  · exact hCF hXC
  · exact hXL.2.1

private lemma augmentLeftEndpoints_countable {C : Set (Set ℕ)} (hCF : C ⊆ cesaroFamily)
    (hC : IsChain (· ⊆ ·) C) (hCcnt : C.Countable) :
    (augmentLeftEndpoints C).Countable :=
  hCcnt.union (countable_leftEndpoints hCF hC)

private lemma augmentLeftEndpoints_injOn {C : Set (Set ℕ)} (hCF : C ⊆ cesaroFamily)
    (hC : IsChain (· ⊆ ·) C) (hCinj : Set.InjOn cesaroLimit C) :
    Set.InjOn cesaroLimit (augmentLeftEndpoints C) := by
  have hchain := chain_union_leftEndpoints_isChain hC
  rintro X hX Y hY hlim
  by_cases hEq : X = Y
  · exact hEq
  · rcases hX with hXC | hXL
    · rcases hY with hYC | hYL
      · exact hCinj hXC hYC hlim
      · exact leftEndpoint_unique_limit hCF hC hCinj hYL hXC hlim
    · rcases hY with hYC | hYL
      · exact (leftEndpoint_unique_limit hCF hC hCinj hXL hYC hlim.symm).symm
      · have haux : ∀ L₁ L₂ : Set ℕ, IsLeftEndpoint C L₁ → IsLeftEndpoint C L₂ →
            L₁ ⊂ L₂ → cesaroLimit L₁ = cesaroLimit L₂ → False := by
          intro L₁ L₂ hL₁ hL₂ h12 hlim12
          obtain ⟨⟨S₁, hS₁C, rfl⟩, hL₁F, _⟩ := hL₁
          have ⟨_, hL₂F, ε₂, hε₂, hgap₂⟩ := hL₂
          have hex : ∃ A ∈ S₁, ¬ (L₂ ⊆ A) := by
            by_contra hall
            push Not at hall
            exact h12.not_subset (Set.subset_sInter hall)
          obtain ⟨A, hAS₁, hnot⟩ := hex
          have hAC : A ∈ C := hS₁C hAS₁
          have hLA : ⋂₀ S₁ ⊆ A := Set.sInter_subset_of_mem hAS₁
          have hAL₂ : A ⊆ L₂ := by
            by_cases hEq' : A = L₂
            · exact hEq'.le
            · rcases hchain (Or.inl hAC) (Or.inr hL₂) hEq' with h1 | h2
              · exact h1
              · exact (hnot h2).elim
          have hle1 : cesaroLimit (⋂₀ S₁) ≤ cesaroLimit A :=
            cesaroLimit_mono hL₁F (hCF hAC) hLA
          have hle2 : cesaroLimit A ≤ cesaroLimit L₂ :=
            cesaroLimit_mono (hCF hAC) hL₂F hAL₂
          have hdist : cesaroDist A L₂ = 0 := by
            rw [cesaroDist_comm, cesaroDist_eq_sub_of_mem_cesaroFamily hAL₂ (hCF hAC) hL₂F]
            linarith
          exact hnot (hgap₂ A hAC (hdist ▸ hε₂))
        rcases hchain (Or.inr hXL) (Or.inr hYL) hEq with h12 | h21
        · exact (haux X Y hXL hYL (ssubset_iff_subset_ne.mpr ⟨h12, hEq⟩) hlim).elim
        · exact (haux Y X hYL hXL (ssubset_iff_subset_ne.mpr ⟨h21, Ne.symm hEq⟩) hlim.symm).elim

/-! ### Sequential One-Sided Null-Modification Construction (`main.tex:786-829`) -/

private def prevSub (e : ℕ → Set ℕ) (k : ℕ) : Set ℕ :=
  ⋃₀ {X | ∃ j < k, e j ⊂ e k ∧ e j = X}

private lemma prevSub_subset (e : ℕ → Set ℕ) (k : ℕ) :
    prevSub e k ⊆ e k := by
  rintro x ⟨_, ⟨j, _, hjk, rfl⟩, hxj⟩
  exact hjk.1 hxj

private lemma subset_prevSub_of_lt {e : ℕ → Set ℕ} {j k : ℕ} (hjk : j < k)
    (he : e j ⊂ e k) : e j ⊆ prevSub e k :=
  Set.subset_sUnion_of_mem ⟨j, hjk, he, rfl⟩

private lemma prevSub_prefix_mem_or_empty {C' : Set (Set ℕ)} (hC'chain : IsChain (· ⊆ ·) C')
    {e : ℕ → Set ℕ} (he : ∀ k, e k ∈ C') (E : Set ℕ) :
    ∀ n : ℕ, (⋃₀ {X | ∃ j < n, e j ⊂ E ∧ e j = X}) = ∅ ∨
      ∃ j < n, e j ⊂ E ∧ (⋃₀ {X | ∃ j < n, e j ⊂ E ∧ e j = X}) = e j := by
  classical
  intro n
  induction n with
  | zero =>
    left
    ext x
    simp
  | succ n ihn =>
    have hsplit : (⋃₀ {X | ∃ j < n + 1, e j ⊂ E ∧ e j = X}) =
        (⋃₀ {X | ∃ j < n, e j ⊂ E ∧ e j = X}) ∪ (if e n ⊂ E then e n else ∅) := by
      ext x
      simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨_, ⟨j, hjn1, hsub, rfl⟩, hxj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjn1 with hjn | rfl
        · exact Or.inl ⟨e j, ⟨j, hjn, hsub, rfl⟩, hxj⟩
        · exact Or.inr (by simp [hsub, hxj])
      · rintro (⟨_, ⟨j, hjn, hsub, rfl⟩, hxj⟩ | hif)
        · exact ⟨e j, ⟨j, Nat.lt_succ_of_lt hjn, hsub, rfl⟩, hxj⟩
        · split_ifs at hif with hsub
          · exact ⟨e n, ⟨n, Nat.lt_succ_self n, hsub, rfl⟩, hif⟩
          · exact hif.elim
    rw [hsplit]
    rcases ihn with h0 | ⟨j₀, hj₀n, hj₀E, heq₀⟩
    · rw [h0, Set.empty_union]
      by_cases hnE : e n ⊂ E
      · right
        exact ⟨n, Nat.lt_succ_self n, hnE, ite_eq_left_iff.mpr fun hnot ↦ absurd hnE hnot⟩
      · left
        exact ite_eq_right_iff.mpr fun hpos ↦ absurd hpos hnE
    · rw [heq₀]
      by_cases hnE : e n ⊂ E
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hnE hnot)]
        right
        by_cases hEq : e j₀ = e n
        · rw [hEq, Set.union_self]
          exact ⟨n, Nat.lt_succ_self n, hnE, rfl⟩
        · rcases hC'chain (he j₀) (he n) hEq with hsub | hsup
          · rw [Set.union_eq_right.mpr hsub]
            exact ⟨n, Nat.lt_succ_self n, hnE, rfl⟩
          · rw [Set.union_eq_left.mpr hsup]
            exact ⟨j₀, Nat.lt_succ_of_lt hj₀n, hj₀E, rfl⟩
      · rw [ite_eq_right_iff.mpr (fun hpos ↦ absurd hpos hnE), Set.union_empty]
        right
        exact ⟨j₀, Nat.lt_succ_of_lt hj₀n, hj₀E, rfl⟩

private lemma prevSub_mem_or_empty {C' : Set (Set ℕ)} (hC'chain : IsChain (· ⊆ ·) C')
    {e : ℕ → Set ℕ} (he : ∀ k, e k ∈ C') (k : ℕ) :
    prevSub e k = ∅ ∨ ∃ j < k, e j ⊂ e k ∧ prevSub e k = e j :=
  prevSub_prefix_mem_or_empty hC'chain he (e k) k

private lemma prevSub_ssubset_of_ek_ne_empty {C' : Set (Set ℕ)} (hC'chain : IsChain (· ⊆ ·) C')
    {e : ℕ → Set ℕ} (he : ∀ k, e k ∈ C') {k : ℕ} (hne : e k ≠ ∅) :
    prevSub e k ⊂ e k := by
  rcases prevSub_mem_or_empty hC'chain he k with h0 | ⟨_, _, hjk, heq⟩
  · rw [h0]
    exact ssubset_iff_subset_ne.mpr ⟨Set.empty_subset _, hne.symm⟩
  · rwa [heq]

private noncomputable def stepDiff (e : ℕ → Set ℕ) (ψ_prev : Set ℕ → Set ℕ) (k : ℕ) : Set ℕ :=
  ψ_prev (e k) \ ψ_prev (prevSub e k)

private noncomputable def ψ_step (C' : Set (Set ℕ)) (e : ℕ → Set ℕ) : ℕ → Set ℕ → Set ℕ
  | 0, X => X
  | k + 1, X => by
      classical
      exact if (∀ j < k, e j ≠ e k) ∧ X ∈ chainIoc C' (prevSub e k) (e k)
        then ψ_step C' e k X \ nullModRemoved (stepDiff e (ψ_step C' e k) k)
        else ψ_step C' e k X

private noncomputable def piece (C' : Set (Set ℕ)) (e : ℕ → Set ℕ) (k : ℕ) : Set ℕ := by
  classical
  exact if ∀ j < k, e j ≠ e k then nullMod (stepDiff e (ψ_step C' e k) k) else ∅

private lemma ψ_step_succ (C' : Set (Set ℕ)) (e : ℕ → Set ℕ) (k : ℕ) (X : Set ℕ) :
    ψ_step C' e (k + 1) X = by
      classical
      exact if (∀ j < k, e j ≠ e k) ∧ X ∈ chainIoc C' (prevSub e k) (e k)
        then ψ_step C' e k X \ nullModRemoved (stepDiff e (ψ_step C' e k) k)
        else ψ_step C' e k X := rfl

private lemma ψ_step_empty (C' : Set (Set ℕ)) (e : ℕ → Set ℕ) (k : ℕ) :
    ψ_step C' e k ∅ = ∅ := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ψ_step_succ]
    split_ifs with h
    · exact absurd h.2.2.1 (not_ssubset_of_subset (Set.empty_subset _))
    · exact ih

private lemma ψ_step_subset (C' : Set (Set ℕ)) (e : ℕ → Set ℕ) (k : ℕ) (X : Set ℕ) :
    ψ_step C' e k X ⊆ X := by
  classical
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
    rw [ψ_step_succ]
    split_ifs
    · exact Set.sdiff_subset.trans ih
    · exact ih

private lemma ψ_step_mono {C' : Set (Set ℕ)} (hC'chain : IsChain (· ⊆ ·) C')
    {e : ℕ → Set ℕ} (he : ∀ k, e k ∈ C') :
    ∀ k : ℕ, ∀ X ∈ C' ∪ {∅}, ∀ Y ∈ C' ∪ {∅}, X ⊆ Y →
      ψ_step C' e k X ⊆ ψ_step C' e k Y := by
  classical
  let D : Set (Set ℕ) := C' ∪ {∅}
  have hDchain : IsChain (· ⊆ ·) D := by
    rintro X (hXC | rfl) Y (hYC | rfl) hne
    · exact hC'chain hXC hYC hne
    · exact Or.inr (Set.empty_subset _)
    · exact Or.inl (Set.empty_subset _)
    · exact (hne rfl).elim
  intro k
  induction k with
  | zero => intro _ _ _ _ hXY; exact hXY
  | succ k ih =>
    have hBkD : prevSub e k ∈ D := by
      rcases prevSub_mem_or_empty hC'chain he k with h0 | ⟨j, _, _, heq⟩
      · exact Or.inr h0
      · exact Or.inl (heq ▸ he j)
    intro X hXD Y hYD hXY
    rw [ψ_step_succ, ψ_step_succ]
    set F : Set ℕ := nullModRemoved (stepDiff e (ψ_step C' e k) k)
    have hFsub : F ⊆ ψ_step C' e k (e k) \ ψ_step C' e k (prevSub e k) :=
      nullModRemoved_subset _
    split_ifs with hX hY hY
    · exact Set.sdiff_subset_sdiff (ih X hXD Y hYD hXY) Set.Subset.rfl
    · exact Set.sdiff_subset.trans (ih X hXD Y hYD hXY)
    · have hXB : X ⊆ prevSub e k := by
        by_cases hEq : X = prevSub e k
        · exact hEq.le
        · rcases hDchain hXD hBkD hEq with h1 | h2
          · exact h1
          · exfalso
            have hBX : prevSub e k ⊂ X := ssubset_iff_subset_ne.mpr ⟨h2, Ne.symm hEq⟩
            have hXne : X ≠ ∅ := fun h0 ↦
              not_ssubset_of_subset (Set.empty_subset _) (h0 ▸ hBX)
            have hXC : X ∈ C' := hXD.resolve_right hXne
            exact hX ⟨hY.1, hXC, hBX, hXY.trans hY.2.2.2⟩
      have hsub1 : ψ_step C' e k X ⊆ ψ_step C' e k (prevSub e k) :=
        ih X hXD (prevSub e k) hBkD hXB
      have hsub2 : ψ_step C' e k (prevSub e k) ⊆ ψ_step C' e k Y :=
        ih (prevSub e k) hBkD Y hYD hY.2.2.1.1
      intro z hz
      refine ⟨hsub2 (hsub1 hz), fun hzF ↦ ?_⟩
      exact (hFsub hzF).2 (hsub1 hz)
    · exact ih X hXD Y hYD hXY

private lemma ψ_step_sdiff_null_and_mem {C' : Set (Set ℕ)} (hC'F : C' ⊆ cesaroFamily)
    (_hC'chain : IsChain (· ⊆ ·) C') {e : ℕ → Set ℕ} (_he : ∀ k, e k ∈ C') :
    ∀ k : ℕ, ∀ X ∈ C' ∪ {∅},
      X \ ψ_step C' e k X ∈ nullSets ∧
        ψ_step C' e k X ∈ cesaroFamily ∧
        cesaroLimit (ψ_step C' e k X) = cesaroLimit X := by
  classical
  have hDF : C' ∪ {∅} ⊆ cesaroFamily := by
    rintro X (hXC | rfl)
    · exact hC'F hXC
    · exact empty_mem_cesaroFamily
  intro k
  induction k with
  | zero =>
    intro X hXD
    refine ⟨?_, hDF hXD, rfl⟩
    rw [ψ_step, Set.sdiff_self]
    exact empty_mem_nullSets
  | succ k ih =>
    intro X hXD
    obtain ⟨hnull, hmem, hlim⟩ := ih X hXD
    rw [ψ_step_succ]
    split_ifs with h
    · set F : Set ℕ := nullModRemoved (stepDiff e (ψ_step C' e k) k)
      have hFnull : F ∈ nullSets := nullModRemoved_mem_nullSets _
      have hsub_sdiff : X \ (ψ_step C' e k X \ F) ⊆ (X \ ψ_step C' e k X) ∪ F := by
        intro z hz
        simp only [Set.mem_sdiff, not_and, not_not, Set.mem_union] at hz ⊢
        by_cases hzψ : z ∈ ψ_step C' e k X
        · exact Or.inr (hz.2 hzψ)
        · exact Or.inl ⟨hz.1, hzψ⟩
      have hnull' : X \ (ψ_step C' e k X \ F) ∈ nullSets :=
        mem_nullSets_subset (union_mem_nullSets hnull hFnull) hsub_sdiff
      have hsymm : X ∆ (ψ_step C' e k X \ F) = X \ (ψ_step C' e k X \ F) := by
        ext z
        simp only [Set.mem_symmDiff, Set.mem_sdiff]
        constructor
        · rintro (h1 | h2)
          · exact h1
          · exact (h2.2 (ψ_step_subset C' e k X h2.1.1)).elim
        · exact Or.inl
      obtain ⟨hmem', hlim'⟩ := mem_cesaroFamily_of_symmDiff_null (hsymm ▸ hnull') (hDF hXD)
      exact ⟨hnull', hmem', hlim'⟩
    · exact ⟨hnull, hmem, hlim⟩

private lemma ψ_step_stabilizes {C' : Set (Set ℕ)} (_hC'chain : IsChain (· ⊆ ·) C')
    {e : ℕ → Set ℕ} (_he : ∀ k, e k ∈ C') {k : ℕ} (_hkfirst : ∀ j < k, e j ≠ e k) :
    ∀ m : ℕ, k + 1 ≤ m → ψ_step C' e m (e k) = ψ_step C' e (k + 1) (e k) := by
  classical
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [ψ_step_succ, ih]
    split_ifs with h
    · exfalso
      obtain ⟨hmfirst, _, hB_ek, hek_em⟩ := h
      have hkm : k < m := Nat.lt_of_succ_le hm
      have hne : e k ≠ e m := hmfirst k hkm
      have hssub : e k ⊂ e m := ssubset_iff_subset_ne.mpr ⟨hek_em, hne⟩
      have hek_sub_B : e k ⊆ prevSub e m := subset_prevSub_of_lt hkm hssub
      exact hB_ek.not_subset hek_sub_B
    · rfl

private lemma ψ_step_prevSub_stabilizes {C' : Set (Set ℕ)} (hC'chain : IsChain (· ⊆ ·) C')
    {e : ℕ → Set ℕ} (he : ∀ k, e k ∈ C') {k : ℕ} (_hkfirst : ∀ j < k, e j ≠ e k) :
    ∀ m : ℕ, k ≤ m → ψ_step C' e m (prevSub e k) = ψ_step C' e k (prevSub e k) := by
  classical
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [ψ_step_succ, ih]
    split_ifs with h
    · exfalso
      obtain ⟨hmfirst, _, hBm_Bk, hBk_em⟩ := h
      rcases eq_or_lt_of_le hm with rfl | hkm
      · exact hBm_Bk.not_subset Set.Subset.rfl
      · have hne : e k ≠ e m := hmfirst k hkm
        rcases hC'chain (he k) (he m) hne with hek_em | _hem_ek
        · have hssub : e k ⊂ e m := ssubset_iff_subset_ne.mpr ⟨hek_em, hne⟩
          have hek_sub_Bm : e k ⊆ prevSub e m := subset_prevSub_of_lt hkm hssub
          exact hBm_Bk.not_subset ((prevSub_subset e k).trans hek_sub_Bm)
        · have hex : ∃ j < k, e j ⊂ e k ∧ ¬ (e j ⊆ prevSub e m) := by
            by_contra hall
            push Not at hall
            have hBk_Bm : prevSub e k ⊆ prevSub e m := by
              rintro x ⟨_, ⟨j, hjk, hjek, rfl⟩, hxj⟩
              exact hall j hjk hjek hxj
            exact hBm_Bk.not_subset hBk_Bm
          obtain ⟨j, hjk, hjek, hnot⟩ := hex
          have hjm : j < m := hjk.trans hkm
          have hjem : e j ⊂ e m := ssubset_iff_subset_ne.mpr
            ⟨(subset_prevSub_of_lt hjk hjek).trans hBk_em, hmfirst j hjm⟩
          exact hnot (subset_prevSub_of_lt hjm hjem)
    · rfl

private lemma piece_mem_and_partialAvg_le {C' : Set (Set ℕ)} (hC'F : C' ⊆ cesaroFamily)
    (hC'chain : IsChain (· ⊆ ·) C') {e : ℕ → Set ℕ} (he : ∀ k, e k ∈ C') (k : ℕ) :
    piece C' e k ∈ cesaroFamily ∧
      ∀ N : ℕ, partialAvg (piece C' e k) N ≤ cesaroLimit (piece C' e k) := by
  classical
  dsimp only [piece]
  split_ifs with hkfirst
  · have hBkD : prevSub e k ∈ C' ∪ {∅} := by
      rcases prevSub_mem_or_empty hC'chain he k with h0 | ⟨j, _, _, heq⟩
      · exact Or.inr h0
      · exact Or.inl (heq ▸ he j)
    have hEkD : e k ∈ C' ∪ {∅} := Or.inl (he k)
    have hsub : ψ_step C' e k (prevSub e k) ⊆ ψ_step C' e k (e k) :=
      ψ_step_mono hC'chain he k (prevSub e k) hBkD (e k) hEkD (prevSub_subset e k)
    have hBkF : ψ_step C' e k (prevSub e k) ∈ cesaroFamily :=
      (ψ_step_sdiff_null_and_mem hC'F hC'chain he k (prevSub e k) hBkD).2.1
    have hEkF : ψ_step C' e k (e k) ∈ cesaroFamily :=
      (ψ_step_sdiff_null_and_mem hC'F hC'chain he k (e k) hEkD).2.1
    have hdiffF : stepDiff e (ψ_step C' e k) k ∈ cesaroFamily :=
      sdiff_mem_cesaroFamily hsub hBkF hEkF
    obtain ⟨hmodF, hmodlim⟩ := nullMod_mem_cesaroFamily_and_limit hdiffF
    refine ⟨hmodF, fun N ↦ ?_⟩
    rw [hmodlim, cesaroLimit_eq_upperCesaro hdiffF, ← upperCesaro_nullMod]
    exact partialAvg_nullMod_le _ N
  · refine ⟨empty_mem_cesaroFamily, fun N ↦ ?_⟩
    simp

private lemma ψ_step_succ_self_eq {C' : Set (Set ℕ)} (hC'chain : IsChain (· ⊆ ·) C')
    {e : ℕ → Set ℕ} (he : ∀ k, e k ∈ C') {k : ℕ} (hkfirst : ∀ j < k, e j ≠ e k) :
    ψ_step C' e (k + 1) (e k) = ψ_step C' e k (prevSub e k) ∪ piece C' e k ∧
      Disjoint (ψ_step C' e k (prevSub e k)) (piece C' e k) := by
  classical
  have hBkD : prevSub e k ∈ C' ∪ {∅} := by
    rcases prevSub_mem_or_empty hC'chain he k with h0 | ⟨j, _, _, heq⟩
    · exact Or.inr h0
    · exact Or.inl (heq ▸ he j)
  have hsub : ψ_step C' e k (prevSub e k) ⊆ ψ_step C' e k (e k) :=
    ψ_step_mono hC'chain he k (prevSub e k) hBkD (e k) (Or.inl (he k)) (prevSub_subset e k)
  have hpiece : piece C' e k = nullMod (stepDiff e (ψ_step C' e k) k) := by
    dsimp only [piece]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd hkfirst hnot
  have hdisj : Disjoint (ψ_step C' e k (prevSub e k)) (piece C' e k) := by
    rw [hpiece, Set.disjoint_left]
    intro x hx1 hx2
    exact (nullMod_subset _ hx2).2 hx1
  refine ⟨?_, hdisj⟩
  rw [ψ_step_succ, hpiece]
  by_cases hek0 : e k = ∅
  · have hBk0 : prevSub e k = ∅ :=
      Set.Subset.antisymm (hek0 ▸ prevSub_subset e k) (Set.empty_subset _)
    have hdiff0 : stepDiff e (ψ_step C' e k) k = ∅ := by
      rw [stepDiff, hek0, hBk0, ψ_step_empty, Set.sdiff_self]
    have hmod0 : nullMod (∅ : Set ℕ) = ∅ :=
      Set.Subset.antisymm (nullMod_subset ∅) (Set.empty_subset _)
    rw [hdiff0, hmod0, hBk0, hek0, ψ_step_empty, Set.union_empty]
    split_ifs with h
    · exact absurd h.2.2.1 (not_ssubset_of_subset (Set.empty_subset _))
    · rfl
  · have hmem : e k ∈ chainIoc C' (prevSub e k) (e k) :=
      ⟨he k, prevSub_ssubset_of_ek_ne_empty hC'chain he hek0, Set.Subset.rfl⟩
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hkfirst, hmem⟩ hnot)]
    ext x
    simp only [Set.mem_sdiff, nullModRemoved_def, Set.mem_union]
    constructor
    · rintro ⟨hx1, hx2⟩
      by_cases hxB : x ∈ ψ_step C' e k (prevSub e k)
      · exact Or.inl hxB
      · right
        by_contra hnot
        exact hx2 ⟨⟨hx1, hxB⟩, hnot⟩
    · rintro (hxB | hxmod)
      · exact ⟨hsub hxB, fun hrem ↦ hrem.1.2 hxB⟩
      · have hdiff := nullMod_subset _ hxmod
        exact ⟨hdiff.1, fun hrem ↦ hrem.2 hxmod⟩

private noncomputable def oneSideMod (C' : Set (Set ℕ)) (e : ℕ → Set ℕ) (X : Set ℕ) : Set ℕ := by
  classical
  exact if h : ∃ k : ℕ, e k = X then ψ_step C' e (Nat.find h + 1) X else X

private lemma oneSideMod_apply_first {C' : Set (Set ℕ)} (_hC'chain : IsChain (· ⊆ ·) C')
    {e : ℕ → Set ℕ} (_he : ∀ k, e k ∈ C') {k : ℕ} (hkfirst : ∀ j < k, e j ≠ e k) :
    oneSideMod C' e (e k) = ψ_step C' e (k + 1) (e k) := by
  classical
  dsimp only [oneSideMod]
  split_ifs with h
  · have hfind : Nat.find h = k := by
      refine le_antisymm (Nat.find_min' h rfl) ?_
      by_contra hlt
      push Not at hlt
      exact hkfirst (Nat.find h) hlt (Nat.find_spec h)
    rw [hfind]
  · exact absurd ⟨k, rfl⟩ h

private lemma oneSideMod_apply_of_mem {C' : Set (Set ℕ)} (hC'chain : IsChain (· ⊆ ·) C')
    {e : ℕ → Set ℕ} (he : ∀ k, e k ∈ C') (he_surj : Set.range e = C')
    {X : Set ℕ} (hXC' : X ∈ C') :
    ∃ k : ℕ, e k = X ∧ (∀ j < k, e j ≠ e k) ∧ oneSideMod C' e X = ψ_step C' e (k + 1) (e k) := by
  classical
  have hex : ∃ j : ℕ, e j = X := by
    rw [← Set.mem_range, he_surj]
    exact hXC'
  let k := Nat.find hex
  have hek : e k = X := Nat.find_spec hex
  have hkfirst : ∀ j < k, e j ≠ e k := fun j hjk hEq ↦
    Nat.find_min hex hjk (hEq.trans hek)
  refine ⟨k, hek, hkfirst, ?_⟩
  rw [← hek, oneSideMod_apply_first hC'chain he hkfirst]

private lemma oneSideMod_decomposed {C' : Set (Set ℕ)} (hC'chain : IsChain (· ⊆ ·) C')
    {e : ℕ → Set ℕ} (he : ∀ k, e k ∈ C') :
    ∀ k : ℕ, (∀ j < k, e j ≠ e k) →
      ∃ S : Finset ℕ,
        (∀ j ∈ S, j ≤ k ∧ (∀ i < j, e i ≠ e j) ∧ e j ⊆ e k) ∧
        (S : Set ℕ).PairwiseDisjoint (piece C' e) ∧
        oneSideMod C' e (e k) = ⋃ j ∈ S, piece C' e j := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hkfirst
    rw [oneSideMod_apply_first hC'chain he hkfirst]
    obtain ⟨heq, hdisj⟩ := ψ_step_succ_self_eq hC'chain he hkfirst
    rw [heq]
    rcases prevSub_mem_or_empty hC'chain he k with h0 | ⟨j₀, hj₀k, hj₀_sub, hBk_eq⟩
    · rw [h0, ψ_step_empty, Set.empty_union]
      refine ⟨{k}, fun j hj ↦ ?_, ?_, by simp⟩
      · rw [Finset.mem_singleton.mp hj]
        exact ⟨le_rfl, hkfirst, Set.Subset.rfl⟩
      · rw [Finset.coe_singleton]
        exact Set.pairwiseDisjoint_singleton _ _
    · have hex : ∃ i : ℕ, e i = e j₀ := ⟨j₀, rfl⟩
      let j₁ := Nat.find hex
      have hj₁_eq : e j₁ = e j₀ := Nat.find_spec hex
      have hj₁_le : j₁ ≤ j₀ := Nat.find_min' hex rfl
      have hj₁_lt : j₁ < k := hj₁_le.trans_lt hj₀k
      have hj₁first : ∀ i < j₁, e i ≠ e j₁ := fun i hij hEq ↦
        Nat.find_min hex hij (hEq.trans hj₁_eq)
      have hstab : ψ_step C' e k (prevSub e k) = oneSideMod C' e (e j₁) := by
        rw [hBk_eq, ← hj₁_eq, oneSideMod_apply_first hC'chain he hj₁first]
        exact ψ_step_stabilizes hC'chain he hj₁first k (Nat.succ_le_of_lt hj₁_lt)
      obtain ⟨S₁, hS₁_prop, hS₁_disj, hS₁_eq⟩ := ih j₁ hj₁_lt hj₁first
      have hk_not_S₁ : k ∉ S₁ := fun hkS₁ ↦
        Nat.not_succ_le_self k ((hS₁_prop k hkS₁).1.trans_lt hj₁_lt)
      refine ⟨insert k S₁, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjS₁
        · exact ⟨le_rfl, hkfirst, Set.Subset.rfl⟩
        · obtain ⟨hjk', hjf, hjsub⟩ := hS₁_prop j hjS₁
          exact ⟨(hjk'.trans_lt hj₁_lt).le, hjf, hjsub.trans (hj₁_eq ▸ hj₀_sub.1)⟩
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hk_not_S₁]
        refine ⟨hS₁_disj, fun j hjS₁ _ ↦ ?_⟩
        rw [hstab, hS₁_eq] at hdisj
        intro ha1 ha2 x hxa
        exact Set.disjoint_left.mp hdisj (Set.mem_iUnion₂.mpr ⟨j, hjS₁, ha2 hxa⟩) (ha1 hxa)
      · rw [hstab, hS₁_eq, Set.union_comm]
        ext x
        simp

private lemma chain_sUnion_inter_Icc_eq {C : Set (Set ℕ)} (hne : C.Nonempty)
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
  exact ⟨A, hAC, Subset.antisymm (fun x hx ↦ ⟨hsub (by simpa using hx), hx.2⟩)
    (Set.inter_subset_inter_left _ (Set.subset_sUnion_of_mem hAC))⟩

/-! ### Lemma `nullmodification_oneside` (`main.tex:765-876`) -/

private lemma oneSideMod_properties {C : Set (Set ℕ)} (hCF : C ⊆ cesaroFamily)
    (hC : IsChain (· ⊆ ·) C) (_hCinj : Set.InjOn cesaroLimit C)
    {e : ℕ → Set ℕ} (he_surj : Set.range e = augmentLeftEndpoints C) :
    let ψ := oneSideMod (augmentLeftEndpoints C) e
    (∀ A ∈ C, ψ A ⊆ A ∧ A \ ψ A ∈ nullSets) ∧
      (∀ A ∈ C, ∀ B ∈ C, A ⊆ B → ψ A ⊆ ψ B) ∧
      (∀ S ⊆ C,
        (⋃₀ (ψ '' S) ∈ cesaroFamily ∧
          cesaroLimit (⋃₀ (ψ '' S)) = unitSup (cesaroLimit '' (ψ '' S))) ∧
        (⋂₀ S ∈ cesaroFamily → cesaroLimit (⋂₀ S) = unitInf (cesaroLimit '' S) →
          ⋂₀ (ψ '' S) ∈ cesaroFamily ∧
            cesaroLimit (⋂₀ (ψ '' S)) = unitInf (cesaroLimit '' (ψ '' S)))) ∧
      (∀ A ∈ chainUnionClosure (ψ '' C), ∀ N : ℕ, partialAvg A N ≤ cesaroLimit A) ∧
      (∀ ρ : Set ℕ → Set ℕ,
        (∀ A ∈ C, ρ A ∈ cesaroFamily ∧ ρ A ∆ A ∈ nullSets) →
        ∀ S ⊆ C, ⋃₀ (ρ '' S) ∈ cesaroFamily →
          cesaroLimit (⋃₀ (ρ '' S)) = unitSup (cesaroLimit '' (ρ '' S)) →
          (⋃₀ (ψ '' S)) ∆ (⋃₀ (ρ '' S)) ∈ nullSets) := by
  classical
  let C' := augmentLeftEndpoints C
  have hC'F : C' ⊆ cesaroFamily := augmentLeftEndpoints_subset_cesaroFamily hCF
  have hC'chain : IsChain (· ⊆ ·) C' := chain_union_leftEndpoints_isChain hC
  have he : ∀ k, e k ∈ C' := fun k ↦ by
    dsimp only [C']
    rw [← he_surj]
    exact Set.mem_range_self k
  let ψ := oneSideMod C' e
  have h1_C' : ∀ A ∈ C', ψ A ⊆ A ∧ A \ ψ A ∈ nullSets := by
    intro A hAC'
    obtain ⟨k, rfl, hkfirst, hψk⟩ := oneSideMod_apply_of_mem hC'chain he he_surj hAC'
    dsimp only [ψ]
    rw [hψk]
    exact ⟨ψ_step_subset C' e (k + 1) (e k),
      (ψ_step_sdiff_null_and_mem hC'F hC'chain he (k + 1) (e k) (Or.inl hAC')).1⟩
  have h1_mem_lim : ∀ A ∈ C', ψ A ∈ cesaroFamily ∧ cesaroLimit (ψ A) = cesaroLimit A := by
    intro A hAC'
    obtain ⟨hsub, hnull⟩ := h1_C' A hAC'
    have hsymm : A ∆ ψ A = A \ ψ A := by
      ext x
      simp only [Set.mem_symmDiff, Set.mem_sdiff]
      exact ⟨fun hx ↦ hx.elim id (fun h ↦ (h.2 (hsub h.1)).elim), Or.inl⟩
    exact mem_cesaroFamily_of_symmDiff_null (hsymm ▸ hnull) (hC'F hAC')
  have h2_C' : ∀ A ∈ C', ∀ B ∈ C', A ⊆ B → ψ A ⊆ ψ B := by
    intro A hAC' B hBC' hAB
    obtain ⟨k₁, rfl, hk₁f, hψ₁⟩ := oneSideMod_apply_of_mem hC'chain he he_surj hAC'
    obtain ⟨k₂, rfl, hk₂f, hψ₂⟩ := oneSideMod_apply_of_mem hC'chain he he_surj hBC'
    dsimp only [ψ]
    rw [hψ₁, hψ₂]
    let m := max (k₁ + 1) (k₂ + 1)
    rw [← ψ_step_stabilizes hC'chain he hk₁f m (le_max_left _ _),
      ← ψ_step_stabilizes hC'chain he hk₂f m (le_max_right _ _)]
    exact ψ_step_mono hC'chain he m (e k₁) (Or.inl hAC') (e k₂) (Or.inl hBC') hAB
  have h_pavg_C' : ∀ A ∈ C', ∀ N : ℕ, partialAvg (ψ A) N ≤ cesaroLimit (ψ A) := by
    intro A hAC' N
    obtain ⟨k, rfl, hkfirst, _⟩ := oneSideMod_apply_of_mem hC'chain he he_surj hAC'
    obtain ⟨S, _, hS_disj, hS_eq⟩ := oneSideMod_decomposed hC'chain he k hkfirst
    change partialAvg (oneSideMod C' e (e k)) N ≤ cesaroLimit (oneSideMod C' e (e k))
    rw [hS_eq, partialAvg_biUnion_disjoint S hS_disj N,
      (calFproperties_7 S hS_disj (fun j _ ↦ (piece_mem_and_partialAvg_le hC'F hC'chain he j).1)).2]
    exact Finset.sum_le_sum fun j _ ↦ (piece_mem_and_partialAvg_le hC'F hC'chain he j).2 N
  have h3a_C' : ∀ S ⊆ C', ⋃₀ (ψ '' S) ∈ cesaroFamily ∧
      cesaroLimit (⋃₀ (ψ '' S)) = unitSup (cesaroLimit '' (ψ '' S)) := by
    intro S hSC'
    have hψS_chain : IsChain (· ⊆ ·) (ψ '' S) := by
      rintro _ ⟨A, hAS, rfl⟩ _ ⟨B, hBS, rfl⟩ hne
      rcases hC'chain (hSC' hAS) (hSC' hBS) (fun h ↦ hne (congrArg ψ h)) with hAB | hBA
      · exact Or.inl (h2_C' A (hSC' hAS) B (hSC' hBS) hAB)
      · exact Or.inr (h2_C' B (hSC' hBS) A (hSC' hAS) hBA)
    have hψS_F : ψ '' S ⊆ cesaroFamily := by
      rintro _ ⟨A, hAS, rfl⟩
      exact (h1_mem_lim A (hSC' hAS)).1
    have hψS_le : ∀ Y ∈ ψ '' S, ∀ N : ℕ, partialAvg Y N ≤ upperCesaro Y := by
      rintro _ ⟨A, hAS, rfl⟩ N
      rw [← cesaroLimit_eq_upperCesaro (h1_mem_lim A (hSC' hAS)).1]
      exact h_pavg_C' A (hSC' hAS) N
    exact (calFproperties_9 hψS_chain hψS_le).2 hψS_F
  have h3b : ∀ S ⊆ C, ⋂₀ S ∈ cesaroFamily → cesaroLimit (⋂₀ S) = unitInf (cesaroLimit '' S) →
      ⋂₀ (ψ '' S) ∈ cesaroFamily ∧
        cesaroLimit (⋂₀ (ψ '' S)) = unitInf (cesaroLimit '' (ψ '' S)) := by
    intro S hSC hLF hLinf
    by_cases hSne : S.Nonempty
    · have himg : cesaroLimit '' (ψ '' S) = cesaroLimit '' S := by
        ext x
        simp only [Set.mem_image]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨A, hAS, rfl⟩, rfl⟩
          exact ⟨A, hAS, (h1_mem_lim A (Or.inl (hSC hAS))).2.symm⟩
        · rintro ⟨A, hAS, rfl⟩
          exact ⟨ψ A, ⟨A, hAS, rfl⟩, (h1_mem_lim A (Or.inl (hSC hAS))).2⟩
      rw [himg]
      have hSne_lim : (cesaroLimit '' S).Nonempty := hSne.image _
      have hup_le : upperCesaro (⋂₀ (ψ '' S)) ≤ unitInf (cesaroLimit '' S) := by
        rw [unitInf_of_nonempty hSne_lim]
        refine le_csInf hSne_lim ?_
        rintro _ ⟨A, hAS, rfl⟩
        have hψAF := (h1_mem_lim A (Or.inl (hSC hAS))).1
        calc upperCesaro (⋂₀ (ψ '' S))
            ≤ upperCesaro (ψ A) :=
              upperCesaro_mono (Set.sInter_subset_of_mem (Set.mem_image_of_mem ψ hAS))
          _ = cesaroLimit (ψ A) := (cesaroLimit_eq_upperCesaro hψAF).symm
          _ = cesaroLimit A := (h1_mem_lim A (Or.inl (hSC hAS))).2
      have hlow_ge : unitInf (cesaroLimit '' S) ≤ lowerCesaro (⋂₀ (ψ '' S)) := by
        rw [← hLinf]
        by_cases hLep : IsLeftEndpoint C (⋂₀ S)
        · have hLC' : ⋂₀ S ∈ C' := Or.inr hLep
          have hsub : ψ (⋂₀ S) ⊆ ⋂₀ (ψ '' S) := by
            refine Set.subset_sInter ?_
            rintro _ ⟨A, hAS, rfl⟩
            exact h2_C' (⋂₀ S) hLC' A (Or.inl (hSC hAS)) (Set.sInter_subset_of_mem hAS)
          calc cesaroLimit (⋂₀ S)
              = cesaroLimit (ψ (⋂₀ S)) := (h1_mem_lim (⋂₀ S) hLC').2.symm
            _ = lowerCesaro (ψ (⋂₀ S)) := cesaroLimit_eq_lowerCesaro (h1_mem_lim (⋂₀ S) hLC').1
            _ ≤ lowerCesaro (⋂₀ (ψ '' S)) := lowerCesaro_mono hsub
        · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          have hex : ∃ A ∈ C, cesaroDist A (⋂₀ S) < ε ∧ ¬ (⋂₀ S ⊆ A) := by
            by_contra hall
            push Not at hall
            exact hLep ⟨⟨S, hSC, rfl⟩, hLF, ε, hε, hall⟩
          obtain ⟨A, hAC, hdist, hnot⟩ := hex
          have hAL : A ⊆ ⋂₀ S := by
            by_cases hEq : A = ⋂₀ S
            · exact hEq.le
            · rcases (basicfacts_isChain hC).2.2 (subset_chainClosure C hAC)
                (Or.inr ⟨S, hSC, rfl⟩) hEq with h1 | h2
              · exact h1
              · exact (hnot h2).elim
          have hdist_eq : cesaroDist A (⋂₀ S) = cesaroLimit (⋂₀ S) - cesaroLimit A := by
            rw [cesaroDist_comm]
            exact cesaroDist_eq_sub_of_mem_cesaroFamily hAL (hCF hAC) hLF
          have hsub : ψ A ⊆ ⋂₀ (ψ '' S) := by
            refine Set.subset_sInter ?_
            rintro _ ⟨B, hBS, rfl⟩
            exact h2_C' A (Or.inl hAC) B (Or.inl (hSC hBS))
              (hAL.trans (Set.sInter_subset_of_mem hBS))
          have hleA : cesaroLimit A ≤ lowerCesaro (⋂₀ (ψ '' S)) := by
            calc cesaroLimit A
                = cesaroLimit (ψ A) := (h1_mem_lim A (Or.inl hAC)).2.symm
              _ = lowerCesaro (ψ A) := cesaroLimit_eq_lowerCesaro (h1_mem_lim A (Or.inl hAC)).1
              _ ≤ lowerCesaro (⋂₀ (ψ '' S)) := lowerCesaro_mono hsub
          linarith
      have heq : lowerCesaro (⋂₀ (ψ '' S)) = upperCesaro (⋂₀ (ψ '' S)) :=
        le_antisymm (lowerCesaro_le_upperCesaro _) (hup_le.trans hlow_ge)
      have hmem := mem_cesaroFamily_iff_lower_eq_upper.mpr heq
      exact ⟨hmem, (cesaroLimit_eq_upperCesaro hmem).trans (le_antisymm hup_le
        ((lowerCesaro_le_upperCesaro _).trans' hlow_ge))⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hSne]
      simp only [Set.sInter_empty, Set.image_empty, cesaroLimit_univ, unitInf_empty]
      exact ⟨univ_mem_cesaroFamily, trivial⟩
  have h4 : ∀ A ∈ chainUnionClosure (ψ '' C), ∀ N : ℕ, partialAvg A N ≤ cesaroLimit A := by
    rintro _ ⟨T, hTψ, rfl⟩ N
    let S : Set (Set ℕ) := {X ∈ C | ψ X ∈ T}
    have hSC : S ⊆ C := fun _ h ↦ h.1
    have himg : ψ '' S = T := by
      ext Y
      simp only [Set.mem_image, S, Set.mem_ofPred_eq]
      refine ⟨fun ⟨X, ⟨_, hXT⟩, hYX⟩ ↦ hYX ▸ hXT, fun hYT ↦ ?_⟩
      obtain ⟨X, hXC, rfl⟩ := hTψ hYT
      exact ⟨X, ⟨hXC, hYT⟩, rfl⟩
    rw [← himg]
    obtain ⟨_, hUlim⟩ := h3a_C' S (hSC.trans Set.subset_union_left)
    by_cases hSne : S.Nonempty
    · have hψS_chain : IsChain (· ⊆ ·) (ψ '' S) := by
        rintro _ ⟨A, hAS, rfl⟩ _ ⟨B, hBS, rfl⟩ hne
        rcases hC (hSC hAS) (hSC hBS) (fun h ↦ hne (congrArg ψ h)) with hAB | hBA
        · exact Or.inl (h2_C' A (Or.inl (hSC hAS)) B (Or.inl (hSC hBS)) hAB)
        · exact Or.inr (h2_C' B (Or.inl (hSC hBS)) A (Or.inl (hSC hAS)) hBA)
      obtain ⟨_, ⟨X, hXS, rfl⟩, hinter⟩ :=
        chain_sUnion_inter_Icc_eq (hSne.image ψ) hψS_chain N
      have hbdd : BddAbove (cesaroLimit '' (ψ '' S)) :=
        ⟨1, by rintro _ ⟨Y, _, rfl⟩; exact cesaroLimit_le_one Y⟩
      rw [partialAvg_eq_of_inter_Icc_eq hinter, hUlim]
      exact (h_pavg_C' X (Or.inl (hSC hXS)) N).trans
        (le_unitSup hbdd (Set.mem_image_of_mem _ (Set.mem_image_of_mem ψ hXS)))
    · rw [Set.not_nonempty_iff_eq_empty.mp hSne]
      simp
  have h5 : ∀ ρ : Set ℕ → Set ℕ,
      (∀ A ∈ C, ρ A ∈ cesaroFamily ∧ ρ A ∆ A ∈ nullSets) →
      ∀ S ⊆ C, ⋃₀ (ρ '' S) ∈ cesaroFamily →
        cesaroLimit (⋃₀ (ρ '' S)) = unitSup (cesaroLimit '' (ρ '' S)) →
        (⋃₀ (ψ '' S)) ∆ (⋃₀ (ρ '' S)) ∈ nullSets := by
    intro ρ hρ S hSC hρUF hρUlim
    by_cases hSne : S.Nonempty
    · let τ : Set ℕ → Set ℕ := fun A ↦ ψ A ∩ ρ A
      have hτ_props : ∀ A ∈ S, τ A ∈ cesaroFamily ∧
          cesaroLimit (τ A) = cesaroLimit A ∧
          ψ A \ τ A ∈ nullSets ∧ ρ A \ τ A ∈ nullSets := by
        intro A hAS
        have hAC : A ∈ C := hSC hAS
        obtain ⟨hψsub, hψnull⟩ := h1_C' A (Or.inl hAC)
        obtain ⟨_, hρsymm⟩ := hρ A hAC
        have hψsymm : ψ A ∆ A ∈ nullSets := by
          have heq : ψ A ∆ A = A \ ψ A := by
            ext x; simp only [Set.mem_symmDiff, Set.mem_sdiff]
            exact ⟨fun hx ↦ hx.elim (fun h ↦ (h.2 (hψsub h.1)).elim) id, Or.inr⟩
          rwa [heq]
        have hψρ : ψ A ∆ ρ A ∈ nullSets := by
          refine mem_nullSets_subset (union_mem_nullSets hψsymm hρsymm) fun x hx ↦ ?_
          simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
          tauto
        have hψτ : ψ A \ τ A ∈ nullSets := by
          refine mem_nullSets_subset hψρ fun x hx ↦ ?_
          simp only [Set.mem_sdiff, τ, Set.mem_inter_iff, not_and, Set.mem_symmDiff] at hx ⊢
          exact Or.inl ⟨hx.1, hx.2 hx.1⟩
        have hρτ : ρ A \ τ A ∈ nullSets := by
          refine mem_nullSets_subset hψρ fun x hx ↦ ?_
          simp only [Set.mem_sdiff, τ, Set.mem_inter_iff, not_and, Set.mem_symmDiff] at hx ⊢
          exact Or.inr ⟨hx.1, fun hxψ ↦ hx.2 hxψ hx.1⟩
        have hτsymm : ψ A ∆ τ A ∈ nullSets := by
          have heq : ψ A ∆ τ A = ψ A \ τ A := by
            ext x; simp only [Set.mem_symmDiff, Set.mem_sdiff, τ, Set.mem_inter_iff]
            tauto
          rwa [heq]
        obtain ⟨hτF, hτlim⟩ := mem_cesaroFamily_of_symmDiff_null hτsymm
          (h1_mem_lim A (Or.inl hAC)).1
        exact ⟨hτF, hτlim.trans (h1_mem_lim A (Or.inl hAC)).2, hψτ, hρτ⟩
      have himg_S : cesaroLimit '' (ψ '' S) = cesaroLimit '' S := by
        ext x; simp only [Set.mem_image]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨A, hAS, rfl⟩, rfl⟩
          exact ⟨A, hAS, (h1_mem_lim A (Or.inl (hSC hAS))).2.symm⟩
        · rintro ⟨A, hAS, rfl⟩
          exact ⟨ψ A, ⟨A, hAS, rfl⟩, (h1_mem_lim A (Or.inl (hSC hAS))).2⟩
      have himg_ρ : cesaroLimit '' (ρ '' S) = cesaroLimit '' S := by
        ext x; simp only [Set.mem_image]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨A, hAS, rfl⟩, rfl⟩
          have hρA := (mem_cesaroFamily_of_symmDiff_null (hρ A (hSC hAS)).2 (hρ A (hSC hAS)).1).2
          exact ⟨A, hAS, hρA⟩
        · rintro ⟨A, hAS, rfl⟩
          have hρA := (mem_cesaroFamily_of_symmDiff_null (hρ A (hSC hAS)).2 (hρ A (hSC hAS)).1).2
          exact ⟨ρ A, ⟨A, hAS, rfl⟩, hρA.symm⟩
      obtain ⟨hψUF, hψUlim⟩ := h3a_C' S (hSC.trans Set.subset_union_left)
      rw [himg_S] at hψUlim
      rw [himg_ρ] at hρUlim
      have hSne_lim : (cesaroLimit '' S).Nonempty := hSne.image _
      have hτ_le_U : ∀ A ∈ S, τ A ⊆ ⋃₀ (τ '' S) := fun A hAS ↦
        Set.subset_sUnion_of_mem (Set.mem_image_of_mem τ hAS)
      have hUτ_le_Uψ : ⋃₀ (τ '' S) ⊆ ⋃₀ (ψ '' S) := by
        rintro x ⟨_, ⟨A, hAS, rfl⟩, hx⟩
        exact ⟨ψ A, Set.mem_image_of_mem ψ hAS, hx.1⟩
      have hUτ_le_Uρ : ⋃₀ (τ '' S) ⊆ ⋃₀ (ρ '' S) := by
        rintro x ⟨_, ⟨A, hAS, rfl⟩, hx⟩
        exact ⟨ρ A, Set.mem_image_of_mem ρ hAS, hx.2⟩
      have hdiff_ψ : ⋃₀ (ψ '' S) \ ⋃₀ (τ '' S) ∈ nullSets := by
        rw [mem_nullSets_iff_upperCesaro_eq_zero]
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (upperCesaro_nonneg _)
        rw [zero_add]
        have hlt : cesaroLimit (⋃₀ (ψ '' S)) - ε < sSup (cesaroLimit '' S) := by
          rw [← unitSup_of_nonempty hSne_lim, ← hψUlim]
          linarith
        obtain ⟨_, ⟨A, hAS, rfl⟩, hAlt⟩ := exists_lt_of_lt_csSup hSne_lim hlt
        have hsub : ⋃₀ (ψ '' S) \ ⋃₀ (τ '' S) ⊆ ⋃₀ (ψ '' S) \ τ A :=
          Set.sdiff_subset_sdiff_right (hτ_le_U A hAS)
        have hτA_sub : τ A ⊆ ⋃₀ (ψ '' S) := (hτ_le_U A hAS).trans hUτ_le_Uψ
        obtain ⟨hτAF, hτAlim, _, _⟩ := hτ_props A hAS
        have hle := upperCesaro_mono hsub
        rw [← cesaroLimit_eq_upperCesaro (sdiff_mem_cesaroFamily hτA_sub hτAF hψUF),
          cesaroLimit_sdiff hτA_sub hτAF hψUF, hτAlim] at hle
        linarith
      have hdiff_ρ : ⋃₀ (ρ '' S) \ ⋃₀ (τ '' S) ∈ nullSets := by
        rw [mem_nullSets_iff_upperCesaro_eq_zero]
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (upperCesaro_nonneg _)
        rw [zero_add]
        have hlt : cesaroLimit (⋃₀ (ρ '' S)) - ε < sSup (cesaroLimit '' S) := by
          rw [← unitSup_of_nonempty hSne_lim, ← hρUlim]
          linarith
        obtain ⟨_, ⟨A, hAS, rfl⟩, hAlt⟩ := exists_lt_of_lt_csSup hSne_lim hlt
        have hsub : ⋃₀ (ρ '' S) \ ⋃₀ (τ '' S) ⊆ ⋃₀ (ρ '' S) \ τ A :=
          Set.sdiff_subset_sdiff_right (hτ_le_U A hAS)
        have hτA_sub : τ A ⊆ ⋃₀ (ρ '' S) := (hτ_le_U A hAS).trans hUτ_le_Uρ
        obtain ⟨hτAF, hτAlim, _, _⟩ := hτ_props A hAS
        have hle := upperCesaro_mono hsub
        rw [← cesaroLimit_eq_upperCesaro (sdiff_mem_cesaroFamily hτA_sub hτAF hρUF),
          cesaroLimit_sdiff hτA_sub hτAF hρUF, hτAlim] at hle
        linarith
      refine mem_nullSets_subset (union_mem_nullSets hdiff_ψ hdiff_ρ) fun x hx ↦ ?_
      simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff] at hx ⊢
      rcases hx with ⟨hxψ, hxρ⟩ | ⟨hxρ, hxψ⟩
      · exact Or.inl ⟨hxψ, fun hxτ ↦ hxρ (hUτ_le_Uρ hxτ)⟩
      · exact Or.inr ⟨hxρ, fun hxτ ↦ hxψ (hUτ_le_Uψ hxτ)⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hSne]
      simpa using empty_mem_nullSets
  refine ⟨fun A hAC ↦ h1_C' A (Or.inl hAC),
    fun A hAC B hBC hAB ↦ h2_C' A (Or.inl hAC) B (Or.inl hBC) hAB,
    fun S hSC ↦ ⟨h3a_C' S (hSC.trans Set.subset_union_left), h3b S hSC⟩, h4, h5⟩

/-- **Lemma `nullmodification_oneside`** (`main.tex:765-781`): For any countable chain
$\mathcal{C} \subseteq \mathcal{F}$ on which $\nu$ is injective, there exists a map
$\psi : \mathcal{P}(\mathbb{N}) \to \mathcal{P}(\mathbb{N})$ such that:
1. $\psi(A) \subseteq A$ with $A \setminus \psi(A) \in \mathcal{N}$ for all $A \in \mathcal{C}$;
2. $\psi$ is monotone on $\mathcal{C}$;
3. for every $\mathcal{S} \subseteq \mathcal{C}$, $\bigcup \psi(\mathcal{S}) \in \mathcal{F}$
   with $\nu(\bigcup \psi(\mathcal{S})) = \sup_{A \in \psi(\mathcal{S})} \nu(A)$, and whenever
   $\bigcap \mathcal{S} \in \mathcal{F}$ with $\nu(\bigcap \mathcal{S}) =
   \inf_{A \in \mathcal{S}} \nu(A)$, we also have $\bigcap \psi(\mathcal{S}) \in \mathcal{F}$ with
   $\nu(\bigcap \psi(\mathcal{S})) = \inf_{A \in \psi(\mathcal{S})} \nu(A)$;
4. $\nu_N(A) \le \nu(A)$ for all $A \in \psi(\mathcal{C})_\cup$ and $N \in \mathbb{N}$;
5. for any $\rho$ satisfying $\rho(A) \triangle A \in \mathcal{N}$ on $\mathcal{C}$ and any
   $\mathcal{S} \subseteq \mathcal{C}$ with $\bigcup \rho(\mathcal{S}) \in \mathcal{F}$ and
   $\nu(\bigcup \rho(\mathcal{S})) = \sup_{A \in \rho(\mathcal{S})} \nu(A)$, we have
   $(\bigcup \psi(\mathcal{S})) \triangle (\bigcup \rho(\mathcal{S})) \in \mathcal{N}$. -/
theorem nullmodification_oneside {C : Set (Set ℕ)} (hCF : C ⊆ cesaroFamily)
    (hC : IsChain (· ⊆ ·) C) (hCcnt : C.Countable) (hCinj : Set.InjOn cesaroLimit C) :
    ∃ ψ : Set ℕ → Set ℕ,
      (∀ A ∈ C, ψ A ⊆ A ∧ A \ ψ A ∈ nullSets) ∧
      (∀ A ∈ C, ∀ B ∈ C, A ⊆ B → ψ A ⊆ ψ B) ∧
      (∀ S ⊆ C,
        (⋃₀ (ψ '' S) ∈ cesaroFamily ∧
          cesaroLimit (⋃₀ (ψ '' S)) = unitSup (cesaroLimit '' (ψ '' S))) ∧
        (⋂₀ S ∈ cesaroFamily → cesaroLimit (⋂₀ S) = unitInf (cesaroLimit '' S) →
          ⋂₀ (ψ '' S) ∈ cesaroFamily ∧
            cesaroLimit (⋂₀ (ψ '' S)) = unitInf (cesaroLimit '' (ψ '' S)))) ∧
      (∀ A ∈ chainUnionClosure (ψ '' C), ∀ N : ℕ, partialAvg A N ≤ cesaroLimit A) ∧
      (∀ ρ : Set ℕ → Set ℕ,
        (∀ A ∈ C, ρ A ∈ cesaroFamily ∧ ρ A ∆ A ∈ nullSets) →
        ∀ S ⊆ C, ⋃₀ (ρ '' S) ∈ cesaroFamily →
          cesaroLimit (⋃₀ (ρ '' S)) = unitSup (cesaroLimit '' (ρ '' S)) →
          (⋃₀ (ψ '' S)) ∆ (⋃₀ (ρ '' S)) ∈ nullSets) := by
  by_cases hCne : C.Nonempty
  · have hC'ne : (augmentLeftEndpoints C).Nonempty := hCne.mono Set.subset_union_left
    obtain ⟨e, he_surj⟩ := (augmentLeftEndpoints_countable hCF hC hCcnt).exists_eq_range hC'ne
    exact ⟨oneSideMod (augmentLeftEndpoints C) e,
      oneSideMod_properties hCF hC hCinj he_surj.symm⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hCne
    subst hCne
    refine ⟨id, fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun S hS ↦ ?_, ?_, ?_⟩
    · have hS0 : S = ∅ := Set.subset_empty_iff.mp hS
      subst hS0
      simp only [Set.image_empty, Set.sUnion_empty, cesaroLimit_empty, unitSup_empty,
        Set.sInter_empty, cesaroLimit_univ, unitInf_empty]
      exact ⟨⟨empty_mem_cesaroFamily, trivial⟩, fun _ _ ↦ ⟨univ_mem_cesaroFamily, trivial⟩⟩
    · rintro _ ⟨S, hS, rfl⟩ N
      have hS0 : S = ∅ := Set.subset_empty_iff.mp (by simpa using hS)
      subst hS0
      simp
    · intro ρ _ S hS _ _
      have hS0 : S = ∅ := Set.subset_empty_iff.mp hS
      subst hS0
      simpa using empty_mem_nullSets

/-! ### Corollary `nullmodification_sequence` (`main.tex:880-905`) -/

private lemma partialAvg_iUnion_disjoint_of_le {A : ℕ → Set ℕ}
    (hd : Pairwise (Disjoint on A)) (hAF : ∀ k : ℕ, A k ∈ cesaroFamily)
    (hle : ∀ k N : ℕ, partialAvg (A k) N ≤ cesaroLimit (A k)) (N : ℕ) :
    partialAvg (⋃ k : ℕ, A k) N ≤ cesaroLimit (⋃ k : ℕ, A k) := by
  classical
  have hsum := (calFproperties_8.2 hd hAF).1
  have hlim := (calFproperties_9_countable hd hAF hle).2
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [partialAvg_zero]
    exact cesaroLimit_nonneg _
  · let f : Set.Icc 1 N → ℕ := fun x ↦
      if h : ∃ k : ℕ, x.1 ∈ A k then Classical.choose h else 0
    let S : Finset ℕ := Finset.univ.image f
    have hinter : (⋃ k : ℕ, A k) ∩ Set.Icc 1 N = (⋃ k ∈ S, A k) ∩ Set.Icc 1 N := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Icc]
      refine ⟨fun ⟨⟨k, hxk⟩, hx1, hxN⟩ ↦ ⟨?_, hx1, hxN⟩,
        fun ⟨⟨k, _, hxk⟩, hx1, hxN⟩ ↦ ⟨⟨k, hxk⟩, hx1, hxN⟩⟩
      let y : Set.Icc 1 N := ⟨x, hx1, hxN⟩
      have hex : ∃ j : ℕ, y.1 ∈ A j := ⟨k, hxk⟩
      have hf_mem : f y ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ y)
      have hxf : x ∈ A (f y) := by
        have hfy : f y = Classical.choose hex := dite_eq_left hex
        rw [hfy]
        exact Classical.choose_spec hex
      exact ⟨f y, hf_mem, hxf⟩
    rw [partialAvg_eq_of_inter_Icc_eq hinter,
      partialAvg_biUnion_disjoint S (fun a _ b _ hab ↦ hd hab) N, hlim]
    exact (Finset.sum_le_sum fun k _ ↦ hle k N).trans
      (hsum.sum_le_tsum S fun k _ ↦ cesaroLimit_nonneg (A k))

/-- **Corollary `nullmodification_sequence`** (`main.tex:880-893`): For any pairwise disjoint
sequence $\{A_k\}_{k \in \mathbb{N}} \subseteq \mathcal{F}$, there exist sets
$A_k' \in \mathcal{F}$ such that:
1. $A_k' \subseteq A_k$ with $A_k \setminus A_k' \in \mathcal{N}$ for all $k$;
2. $\bigcup_{k=0}^\infty A_k' \in \mathcal{F}$ with $\nu(\bigcup_{k=0}^\infty A_k') =
   \sum_{k=0}^\infty \nu(A_k')$;
3. $\nu_N(A_k') \le \nu(A_k')$ for all $k, N$, and $\nu_N(\bigcup_{k=0}^\infty A_k') \le
   \nu^+(\bigcup_{k=0}^\infty A_k')$ for all $N$;
4. if $\{A_k''\}_{k \in \mathbb{N}} \subseteq \mathcal{F}$ satisfies $A_k \triangle A_k'' \in
   \mathcal{N}$ for all $k$ and $\bigcup_{k=0}^\infty A_k'' \in \mathcal{F}$ with
   $\nu(\bigcup_{k=0}^\infty A_k'') = \sum_{k=0}^\infty \nu(A_k'')$, then
   $(\bigcup_{k=0}^\infty A_k') \triangle (\bigcup_{k=0}^\infty A_k'') \in \mathcal{N}$. -/
theorem nullmodification_sequence {A : ℕ → Set ℕ} (hd : Pairwise (Disjoint on A))
    (hAF : ∀ k : ℕ, A k ∈ cesaroFamily) :
    ∃ A' : ℕ → Set ℕ,
      (∀ k : ℕ, A' k ∈ cesaroFamily) ∧
      (∀ k : ℕ, A' k ⊆ A k ∧ A k \ A' k ∈ nullSets) ∧
      ((⋃ k : ℕ, A' k) ∈ cesaroFamily ∧
        cesaroLimit (⋃ k : ℕ, A' k) = ∑' k : ℕ, cesaroLimit (A' k)) ∧
      ((∀ k N : ℕ, partialAvg (A' k) N ≤ cesaroLimit (A' k)) ∧
        (∀ N : ℕ, partialAvg (⋃ k : ℕ, A' k) N ≤ upperCesaro (⋃ k : ℕ, A' k))) ∧
      (∀ A'' : ℕ → Set ℕ,
        (∀ k : ℕ, A'' k ∈ cesaroFamily) →
        (∀ k : ℕ, A k ∆ A'' k ∈ nullSets) →
        (⋃ k : ℕ, A'' k) ∈ cesaroFamily →
        cesaroLimit (⋃ k : ℕ, A'' k) = ∑' k : ℕ, cesaroLimit (A'' k) →
        (⋃ k : ℕ, A' k) ∆ (⋃ k : ℕ, A'' k) ∈ nullSets) := by
  let A' : ℕ → Set ℕ := fun k ↦ nullMod (A k)
  have hA'F : ∀ k : ℕ, A' k ∈ cesaroFamily := fun k ↦
    (nullMod_mem_cesaroFamily_and_limit (hAF k)).1
  have hA'disj : Pairwise (Disjoint on A') := fun a b hab ↦
    (hd hab).mono (nullMod_subset (A a)) (nullMod_subset (A b))
  have hA'pavg : ∀ k N : ℕ, partialAvg (A' k) N ≤ cesaroLimit (A' k) := fun k N ↦ by
    rw [cesaroLimit_eq_upperCesaro (hA'F k)]
    exact partialAvg_nullMod_le (A k) N
  obtain ⟨hUF, hUlim⟩ := calFproperties_9_countable hA'disj hA'F hA'pavg
  refine ⟨A', hA'F,
    fun k ↦ ⟨nullMod_subset (A k), nullModRemoved_mem_nullSets (A k)⟩,
    ⟨hUF, hUlim⟩, ⟨hA'pavg, fun N ↦ ?_⟩, ?_⟩
  · rw [← cesaroLimit_eq_upperCesaro hUF]
    exact partialAvg_iUnion_disjoint_of_le hA'disj hA'F hA'pavg N
  · intro A'' hA''F hA''symm hU''F hU''lim
    let C : ℕ → Set ℕ := fun k ↦ A' k ∩ A'' k
    have hA'symm : ∀ k : ℕ, A k ∆ A' k ∈ nullSets := fun k ↦ by
      have heq : A k ∆ A' k = nullModRemoved (A k) := by
        rw [nullModRemoved_def]
        ext x
        simp only [Set.mem_symmDiff, Set.mem_sdiff, A']
        exact ⟨fun hx ↦ hx.elim id (fun h ↦ (h.2 (nullMod_subset (A k) h.1)).elim), Or.inl⟩
      rw [heq]
      exact nullModRemoved_mem_nullSets (A k)
    have hA'A'' : ∀ k : ℕ, A' k ∆ A'' k ∈ nullSets := fun k ↦ by
      refine mem_nullSets_subset (union_mem_nullSets (hA'symm k) (hA''symm k)) fun x hx ↦ ?_
      simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
      tauto
    have hCF : ∀ k : ℕ, C k ∈ cesaroFamily := fun k ↦ by
      have hsymm : A' k ∆ C k ∈ nullSets := by
        refine mem_nullSets_subset (hA'A'' k) fun x hx ↦ ?_
        simp only [Set.mem_symmDiff, C, Set.mem_inter_iff] at hx ⊢
        tauto
      exact (mem_cesaroFamily_of_symmDiff_null hsymm (hA'F k)).1
    have hClim : ∀ k : ℕ, cesaroLimit (C k) = cesaroLimit (A' k) := fun k ↦ by
      have hsymm : A' k ∆ C k ∈ nullSets := by
        refine mem_nullSets_subset (hA'A'' k) fun x hx ↦ ?_
        simp only [Set.mem_symmDiff, C, Set.mem_inter_iff] at hx ⊢
        tauto
      exact (mem_cesaroFamily_of_symmDiff_null hsymm (hA'F k)).2
    have hCdisj : Pairwise (Disjoint on C) := fun a b hab ↦
      (hA'disj hab).mono Set.inter_subset_left Set.inter_subset_left
    have hCpavg : ∀ k N : ℕ, partialAvg (C k) N ≤ cesaroLimit (C k) := fun k N ↦ by
      rw [hClim k]
      exact (partialAvg_mono Set.inter_subset_left N).trans (hA'pavg k N)
    obtain ⟨hUCF, hUClim⟩ := calFproperties_9_countable hCdisj hCF hCpavg
    have hUC_sub_A' : (⋃ k : ℕ, C k) ⊆ ⋃ k : ℕ, A' k :=
      Set.iUnion_mono fun k ↦ Set.inter_subset_left
    have hUC_sub_A'' : (⋃ k : ℕ, C k) ⊆ ⋃ k : ℕ, A'' k :=
      Set.iUnion_mono fun k ↦ Set.inter_subset_right
    have hA''lim : ∀ k : ℕ, cesaroLimit (A'' k) = cesaroLimit (A' k) := fun k ↦
      (mem_cesaroFamily_of_symmDiff_null (hA'A'' k) (hA'F k)).2
    have hClim_eq1 : cesaroLimit (⋃ k : ℕ, C k) = cesaroLimit (⋃ k : ℕ, A' k) := by
      rw [hUClim, hUlim]
      exact tsum_congr hClim
    have hClim_eq2 : cesaroLimit (⋃ k : ℕ, C k) = cesaroLimit (⋃ k : ℕ, A'' k) := by
      rw [hUClim, hU''lim]
      exact tsum_congr fun k ↦ (hClim k).trans (hA''lim k).symm
    have hdiff1 : (⋃ k : ℕ, A' k) \ (⋃ k : ℕ, C k) ∈ nullSets :=
      (calFproperties_5_cesaro hUC_sub_A' hUCF hUF).2.2.2.mp hClim_eq1
    have hdiff2 : (⋃ k : ℕ, A'' k) \ (⋃ k : ℕ, C k) ∈ nullSets :=
      (calFproperties_5_cesaro hUC_sub_A'' hUCF hU''F).2.2.2.mp hClim_eq2
    refine mem_nullSets_subset (union_mem_nullSets hdiff1 hdiff2) fun x hx ↦ ?_
    simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff] at hx ⊢
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx2, hx1⟩
    · exact Or.inl ⟨hx1, fun hxC ↦ hx2 (hUC_sub_A'' hxC)⟩
    · exact Or.inr ⟨hx2, fun hxC ↦ hx1 (hUC_sub_A' hxC)⟩

end Papers.arxiv_2107_01020
