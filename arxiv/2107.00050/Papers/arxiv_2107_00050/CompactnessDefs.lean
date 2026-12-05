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

public import PaperLib.Topology.Sets.CechClosure
public import Papers.arxiv_2107_00050.Defs

import Mathlib.Order.OrderIsoNat

/-!
# Ideal Closure Operators, Induced Topologies, and Ideal Compactness Definitions

This module formalizes the $\mathcal{I}$-closure and $\mathcal{I}^*$-closure operators, their
induced Čech closure topologies $\tau_{\mathcal{I}}$ and $\tau_{\mathcal{I}^*}$, and the notions
of $\mathcal{I}$-compactness and $\mathcal{I}^*$-compactness from Manoranjan Singha and Sima Roy,
*Compactness with ideals* (`arXiv:2107.00050`, `main.tex`),
building on `TopologicalSpace.IsCechClosureOp` and `TopologicalSpace.cechClosureTopology` from
`PaperLib.Topology.Sets.CechClosure`.

## Main declarations

- **$\mathcal{I}$-closure and $\mathcal{I}^*$-closure operators** (`Papers.arxiv_2107_00050`):
  `iClosure`, `iClosure_def`, `mem_iClosure_iff`, `mem_iClosure_iff_seq`, `iClosure_empty`,
  `subset_iClosure_of_isProper`, `subset_iClosure`, `iClosure_mono`, `iClosure_union`,
  `isCechClosureOp_iClosure_of_isProper`, `isCechClosureOp_iClosure`, `iStarClosure`,
  `iStarClosure_def`, `mem_iStarClosure_iff`, `mem_iStarClosure_iff_seq`,
  `mem_iStarClosure_iff_exists_tendsto_atTop`, `iStarClosure_empty`, `subset_iStarClosure`,
  `iStarClosure_mono`, `iStarClosure_union`, `isCechClosureOp_iStarClosure`.
- **Induced topologies $\tau_{\mathcal{I}}$ and $\tau_{\mathcal{I}^*}$**:
  `iTopology`, `iTopology_def`, `isClosed_iTopology_iff`, `isOpen_iTopology_iff`, `iStarTopology`,
  `iStarTopology_def`, `isClosed_iStarTopology_iff`, `isOpen_iStarTopology_iff`.
- **$\mathcal{I}$-compactness and $\mathcal{I}^*$-compactness**:
  `ICompactSpace`, `iCompactSpace_def`, `iCompactSpace_iff`, `IsICompact`, `isICompact_def`,
  `isICompact_iff`, `isICompact_iff_iCompactSpace_subtype`, `isICompact_univ_iff`,
  `iCompactSpace_of_isEmpty`, `iCompactSpace_iff_forall_seq`, `iCompactSpace_of_finite`,
  `iCompactSpace_iff_of_homeomorph`, `IStarCompactSpace`, `iStarCompactSpace_def`,
  `iStarCompactSpace_iff`, `IsIStarCompact`, `isIStarCompact_def`, `isIStarCompact_iff`,
  `isIStarCompact_iff_iStarCompactSpace_subtype`, `isIStarCompact_univ_iff`,
  `iStarCompactSpace_of_isEmpty`, `iStarCompactSpace_iff_forall_seq`,
  `iStarCompactSpace_of_finite`, `iStarCompactSpace_iff_of_homeomorph`.

## Source correspondence

- `main.tex`:
  - Section 2, lines 108–119 (Definition 2 and Properties I–III of $\overline{A}^{\mathcal{I}}$
    and $\overline{A}^{\mathcal{I}^*}$): `iClosure`, `iClosure_empty`, `subset_iClosure`,
    `iClosure_union`, `isCechClosureOp_iClosure`, `iStarClosure`, `iStarClosure_empty`,
    `subset_iStarClosure`, `iStarClosure_union`, `isCechClosureOp_iStarClosure`.
  - Section 2, lines 124–126 (Definition 3 of $\tau_{\mathcal{I}}$ and $\tau_{\mathcal{I}^*}$):
    `iTopology`, `isClosed_iTopology_iff`, `iStarTopology`, `isClosed_iStarTopology_iff`.
  - Section 2, lines 160–166 (Definitions 4 and 5 of $\mathcal{I}$-compact and
    $\mathcal{I}^*$-compact spaces): `ICompactSpace`, `IsICompact`, `IStarCompactSpace`,
    `IsIStarCompact`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_00050

open Filter Set Topology

private lemma nonempty_of_notMem_ideal {α : Type*} {I : Order.Ideal (Set α)} {M : Set α}
    (hM : M ∉ I) : M.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  apply hM
  rw [← Set.bot_eq_empty]
  exact I.bot_mem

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

private lemma exists_total_seq_mem {X : Type*} {A : Set X} {L : Set ℕ} (hne : L.Nonempty)
    (s₀ : L → X) (hs₀ : ∀ n, s₀ n ∈ A) :
    ∃ s : ℕ → X, (∀ n, s n ∈ A) ∧ (fun n : L ↦ s n.1) = s₀ := by
  classical
  obtain ⟨m₀, hm₀⟩ := hne
  refine ⟨fun n ↦ if hn : n ∈ L then s₀ ⟨n, hn⟩ else s₀ ⟨m₀, hm₀⟩, fun n ↦ ?_,
    funext fun n ↦ by simp [n.2]⟩
  dsimp only
  split_ifs with hn
  · exact hs₀ ⟨n, hn⟩
  · exact hs₀ ⟨m₀, hm₀⟩

private lemma exists_total_seq_sub {X : Type*} [Nonempty X] {K : Set ℕ} (x : K → X) :
    ∃ y : ℕ → X, ∀ {M : Set ℕ} (hMK : M ⊆ K),
      (fun m : M ↦ x ⟨m.1, hMK m.2⟩) = fun m : M ↦ y m.1 := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨fun n ↦ if hn : n ∈ K then x ⟨n, hn⟩ else x₀, fun hMK ↦ funext fun m ↦ by simp [hMK m.2]⟩

/-! ### $\mathcal{I}$-closure and $\mathcal{I}^*$-closure operators -/

section Closures

/-- The *`I`-closure* $\overline{A}^{\mathcal{I}}$ of a subset `A : Set X`, consisting of all
points `x : X` to which some `I`-nonthin sequence `s : L → X` in `A` (`L ∉ I`) converges along
`(I.trace L).toFilter`. -/
def iClosure (I : Order.Ideal (Set ℕ)) {X : Type*} [TopologicalSpace X] (A : Set X) : Set X :=
  {x : X | ∃ L : Set ℕ, L ∉ I ∧ ∃ s : L → X,
    (∀ n, s n ∈ A) ∧ Filter.Tendsto s (I.trace L).toFilter (𝓝 x)}

/-- Definitional formula for `iClosure`. -/
theorem iClosure_def (I : Order.Ideal (Set ℕ)) {X : Type*} [TopologicalSpace X] (A : Set X) :
    iClosure I A = {x : X | ∃ L : Set ℕ, L ∉ I ∧ ∃ s : L → X,
      (∀ n, s n ∈ A) ∧ Filter.Tendsto s (I.trace L).toFilter (𝓝 x)} := by rfl

@[simp, grind =]
theorem mem_iClosure_iff {I : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X]
    {A : Set X} {x : X} :
    x ∈ iClosure I A ↔ ∃ L : Set ℕ, L ∉ I ∧ ∃ s : L → X,
      (∀ n, s n ∈ A) ∧ Filter.Tendsto s (I.trace L).toFilter (𝓝 x) := Iff.rfl

/-- Membership in `iClosure I A` expressed via total sequences `s : ℕ → X` in `A` restricted to an
`I`-nonthin subset `L ∉ I`. -/
theorem mem_iClosure_iff_seq {I : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X]
    {A : Set X} {x : X} :
    x ∈ iClosure I A ↔ ∃ L : Set ℕ, L ∉ I ∧ ∃ s : ℕ → X,
      (∀ n, s n ∈ A) ∧ Filter.Tendsto (fun n : L ↦ s n.1) (I.trace L).toFilter (𝓝 x) := by
  rw [mem_iClosure_iff]
  refine ⟨?_, fun ⟨L, hL, s, hs, hlim⟩ ↦ ⟨L, hL, fun n ↦ s n.1, fun n ↦ hs n.1, hlim⟩⟩
  rintro ⟨L, hL, s₀, hs₀, hlim⟩
  obtain ⟨s, hs, heq⟩ := exists_total_seq_mem (nonempty_of_notMem_ideal hL) s₀ hs₀
  exact ⟨L, hL, s, hs, heq.symm ▸ hlim⟩

/-- The `I`-closure of the empty set is empty. -/
@[simp]
theorem iClosure_empty (I : Order.Ideal (Set ℕ)) {X : Type*} [TopologicalSpace X] :
    iClosure I (∅ : Set X) = ∅ := by
  ext x
  simp only [mem_iClosure_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro L hL _ hs
  obtain ⟨m, hm⟩ := nonempty_of_notMem_ideal hL
  exact (hs ⟨m, hm⟩).elim

/-- For any proper ideal `I` on `ℕ`, every subset `A : Set X` is contained in `iClosure I A`. -/
theorem subset_iClosure_of_isProper {I : Order.Ideal (Set ℕ)} (hI : I.IsProper)
    {X : Type*} [TopologicalSpace X] {A : Set X} : A ⊆ iClosure I A := fun x hx ↦
  mem_iClosure_iff.mpr ⟨Set.univ, hI.top_notMem, fun _ ↦ x, fun _ ↦ hx, tendsto_const_nhds⟩

/-- For an admissible ideal `I` on `ℕ`, every subset `A : Set X` is contained in `iClosure I A`. -/
theorem subset_iClosure {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {X : Type*} [TopologicalSpace X]
    {A : Set X} : A ⊆ iClosure I A :=
  subset_iClosure_of_isProper IsAdmissible.isProper

/-- Monotonicity of `iClosure` under set inclusion. -/
theorem iClosure_mono {I : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hAB : A ⊆ B) : iClosure I A ⊆ iClosure I B := fun _ hx ↦ by
  rw [mem_iClosure_iff] at hx ⊢
  obtain ⟨L, hL, s, hs, hlim⟩ := hx
  exact ⟨L, hL, s, fun n ↦ hAB (hs n), hlim⟩

/-- Finite-union additivity of `iClosure`. -/
theorem iClosure_union (I : Order.Ideal (Set ℕ)) {X : Type*} [TopologicalSpace X] (A B : Set X) :
    iClosure I (A ∪ B) = iClosure I A ∪ iClosure I B := by
  refine Subset.antisymm ?_
    (Set.union_subset (iClosure_mono Set.subset_union_left)
      (iClosure_mono Set.subset_union_right))
  intro x hx
  obtain ⟨L, hL, s, hs, hlim⟩ := mem_iClosure_iff.mp hx
  let L₁ : Set ℕ := Subtype.val '' {k : L | s k ∈ A}
  let L₂ : Set ℕ := Subtype.val '' {k : L | s k ∈ B}
  have hsub : L ⊆ L₁ ∪ L₂ := fun n hn ↦
    (hs ⟨n, hn⟩).elim (fun hA ↦ Or.inl ⟨⟨n, hn⟩, hA, rfl⟩) (fun hB ↦ Or.inr ⟨⟨n, hn⟩, hB, rfl⟩)
  have hor : L₁ ∉ I ∨ L₂ ∉ I := by
    by_contra hboth
    push Not at hboth
    exact hL (I.lower hsub (I.sup_mem hboth.1 hboth.2))
  rcases hor with hL₁ | hL₂
  · left
    have hL₁L : L₁ ⊆ L := Subtype.coe_image_subset L _
    rw [mem_iClosure_iff]
    refine ⟨L₁, hL₁, fun m ↦ s ⟨m.1, hL₁L m.2⟩, fun m ↦ ?_,
      tendsto_trace_restrict hL₁L hlim⟩
    obtain ⟨k, hkA, hkm⟩ := m.2
    have hkeq : k = ⟨m.1, hL₁L m.2⟩ := Subtype.ext hkm
    dsimp only; rw [← hkeq]; exact hkA
  · right
    have hL₂L : L₂ ⊆ L := Subtype.coe_image_subset L _
    rw [mem_iClosure_iff]
    refine ⟨L₂, hL₂, fun m ↦ s ⟨m.1, hL₂L m.2⟩, fun m ↦ ?_,
      tendsto_trace_restrict hL₂L hlim⟩
    obtain ⟨k, hkB, hkm⟩ := m.2
    have hkeq : k = ⟨m.1, hL₂L m.2⟩ := Subtype.ext hkm
    dsimp only; rw [← hkeq]; exact hkB

/-- For any proper ideal `I` on `ℕ`, `iClosure I` is a Čech closure operator on `X`. -/
theorem isCechClosureOp_iClosure_of_isProper {I : Order.Ideal (Set ℕ)} (hI : I.IsProper)
    {X : Type*} [TopologicalSpace X] : TopologicalSpace.IsCechClosureOp (iClosure I (X := X)) :=
  ⟨iClosure_empty I, fun _ ↦ subset_iClosure_of_isProper hI, iClosure_union I⟩

/-- For an admissible ideal `I` on `ℕ`, `iClosure I` is a Čech closure operator on `X`. -/
theorem isCechClosureOp_iClosure (I : Order.Ideal (Set ℕ)) [IsAdmissible I]
    {X : Type*} [TopologicalSpace X] : TopologicalSpace.IsCechClosureOp (iClosure I (X := X)) :=
  isCechClosureOp_iClosure_of_isProper IsAdmissible.isProper

/-- The *`I`-star closure* $\overline{A}^{\mathcal{I}^*}$ of a subset `A : Set X`, consisting of
all points `x : X` to which some `I`-nonthin sequence `s : L → X` in `A` (`L ∉ I`)
`(I.trace L)`-star converges. -/
def iStarClosure (I : Order.Ideal (Set ℕ)) {X : Type*} [TopologicalSpace X] (A : Set X) : Set X :=
  {x : X | ∃ L : Set ℕ, L ∉ I ∧ ∃ s : L → X,
    (∀ n, s n ∈ A) ∧ TendstoStar (I.trace L) s x}

/-- Definitional formula for `iStarClosure`. -/
theorem iStarClosure_def (I : Order.Ideal (Set ℕ)) {X : Type*} [TopologicalSpace X] (A : Set X) :
    iStarClosure I A = {x : X | ∃ L : Set ℕ, L ∉ I ∧ ∃ s : L → X,
      (∀ n, s n ∈ A) ∧ TendstoStar (I.trace L) s x} := by rfl

@[simp, grind =]
theorem mem_iStarClosure_iff {I : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X]
    {A : Set X} {x : X} :
    x ∈ iStarClosure I A ↔ ∃ L : Set ℕ, L ∉ I ∧ ∃ s : L → X,
      (∀ n, s n ∈ A) ∧ TendstoStar (I.trace L) s x := Iff.rfl

/-- Membership in `iStarClosure I A` expressed via total sequences `s : ℕ → X` in `A` restricted to
an `I`-nonthin subset `L ∉ I`. -/
theorem mem_iStarClosure_iff_seq {I : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X]
    {A : Set X} {x : X} :
    x ∈ iStarClosure I A ↔ ∃ L : Set ℕ, L ∉ I ∧ ∃ s : ℕ → X,
      (∀ n, s n ∈ A) ∧ TendstoStar (I.trace L) (fun n : L ↦ s n.1) x := by
  rw [mem_iStarClosure_iff]
  refine ⟨?_, fun ⟨L, hL, s, hs, hlim⟩ ↦ ⟨L, hL, fun n ↦ s n.1, fun n ↦ hs n.1, hlim⟩⟩
  rintro ⟨L, hL, s₀, hs₀, hlim⟩
  obtain ⟨s, hs, heq⟩ := exists_total_seq_mem (nonempty_of_notMem_ideal hL) s₀ hs₀
  exact ⟨L, hL, s, hs, heq.symm ▸ hlim⟩

/-- For an admissible ideal `I` on `ℕ`, `x ∈ iStarClosure I A` iff `x` is the ordinary
`Filter.atTop` limit of a sequence `u : ℕ → X` in `A`. -/
theorem mem_iStarClosure_iff_exists_tendsto_atTop {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [TopologicalSpace X] {A : Set X} {x : X} :
    x ∈ iStarClosure I A ↔
      ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧ Filter.Tendsto u Filter.atTop (𝓝 x) := by
  rw [mem_iStarClosure_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, s, hs, hstar⟩
    rw [tendstoStar_def] at hstar
    obtain ⟨_, _, m, _, _, hlim⟩ := hstar
    exact ⟨s ∘ m, fun n ↦ hs (m n), hlim⟩
  · rintro ⟨u, hu, hlim⟩
    refine ⟨Set.univ, IsAdmissible.isProper.top_notMem,
      fun n ↦ u n.1, fun n ↦ hu n.1, ?_⟩
    rw [tendstoStar_def]
    exact ⟨Set.univ, Filter.univ_mem, fun k ↦ ⟨k, trivial⟩, fun _ _ hab ↦ hab,
      Set.eq_univ_of_forall fun ⟨k, _⟩ ↦ ⟨k, rfl⟩, hlim⟩

/-- The `I`-star closure of the empty set is empty. -/
@[simp]
theorem iStarClosure_empty (I : Order.Ideal (Set ℕ)) {X : Type*} [TopologicalSpace X] :
    iStarClosure I (∅ : Set X) = ∅ := by
  ext x
  simp only [mem_iStarClosure_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro L hL _ hs
  obtain ⟨m, hm⟩ := nonempty_of_notMem_ideal hL
  exact (hs ⟨m, hm⟩).elim

/-- For an admissible ideal `I` on `ℕ`, every subset `A` is contained in `iStarClosure I A`. -/
theorem subset_iStarClosure {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {X : Type*}
    [TopologicalSpace X] {A : Set X} : A ⊆ iStarClosure I A :=
  fun x hx ↦ mem_iStarClosure_iff_exists_tendsto_atTop.mpr ⟨fun _ ↦ x, fun _ ↦ hx,
    tendsto_const_nhds⟩

/-- Monotonicity of `iStarClosure` under set inclusion. -/
theorem iStarClosure_mono {I : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hAB : A ⊆ B) : iStarClosure I A ⊆ iStarClosure I B := fun _ hx ↦ by
  rw [mem_iStarClosure_iff] at hx ⊢
  obtain ⟨L, hL, s, hs, hlim⟩ := hx
  exact ⟨L, hL, s, fun n ↦ hAB (hs n), hlim⟩

/-- Finite-union additivity of `iStarClosure I` for an admissible ideal `I` on `ℕ`. -/
theorem iStarClosure_union (I : Order.Ideal (Set ℕ)) [IsAdmissible I] {X : Type*}
    [TopologicalSpace X] (A B : Set X) :
    iStarClosure I (A ∪ B) = iStarClosure I A ∪ iStarClosure I B := by
  refine Subset.antisymm ?_ (Set.union_subset (iStarClosure_mono Set.subset_union_left)
    (iStarClosure_mono Set.subset_union_right))
  intro x hx
  obtain ⟨u, hu, hlim⟩ := mem_iStarClosure_iff_exists_tendsto_atTop.mp hx
  obtain ⟨g, hgA | hgB⟩ := Nat.exists_subseq_of_forall_mem_union u hu
  · exact Or.inl (mem_iStarClosure_iff_exists_tendsto_atTop.mpr
      ⟨u ∘ g, hgA, hlim.comp g.strictMono.tendsto_atTop⟩)
  · exact Or.inr (mem_iStarClosure_iff_exists_tendsto_atTop.mpr
      ⟨u ∘ g, hgB, hlim.comp g.strictMono.tendsto_atTop⟩)

/-- For an admissible ideal `I` on `ℕ`, `iStarClosure I` is a Čech closure operator on `X`. -/
theorem isCechClosureOp_iStarClosure (I : Order.Ideal (Set ℕ)) [IsAdmissible I]
    {X : Type*} [TopologicalSpace X] : TopologicalSpace.IsCechClosureOp (iStarClosure I (X := X)) :=
  ⟨iStarClosure_empty I, fun _ ↦ subset_iStarClosure, iStarClosure_union I⟩

end Closures

/-! ### Induced topologies $\tau_{\mathcal{I}}$ and $\tau_{\mathcal{I}^*}$ -/

section InducedTopologies

/-- The topology $\tau_{\mathcal{I}}$ induced on `X` by the Čech closure operator `iClosure I`,
whose closed sets are the fixed points `iClosure I A = A`. -/
@[expose, instance_reducible]
def iTopology (I : Order.Ideal (Set ℕ)) [IsAdmissible I] (X : Type*) [TopologicalSpace X] :
    TopologicalSpace X :=
  TopologicalSpace.cechClosureTopology (iClosure I (X := X)) (isCechClosureOp_iClosure I)

/-- Definitional unfolding of `iTopology`. -/
theorem iTopology_def (I : Order.Ideal (Set ℕ)) [IsAdmissible I] (X : Type*) [TopologicalSpace X] :
    iTopology I X =
      TopologicalSpace.cechClosureTopology (iClosure I (X := X)) (isCechClosureOp_iClosure I) :=
  rfl

/-- A subset `A` is closed in `iTopology I X` if and only if `iClosure I A = A`. -/
theorem isClosed_iTopology_iff {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {X : Type*}
    [TopologicalSpace X] {A : Set X} : @IsClosed X (iTopology I X) A ↔ iClosure I A = A :=
  TopologicalSpace.isClosed_cechClosureTopology_iff (isCechClosureOp_iClosure I) A

/-- A subset `U` is open in `iTopology I X` if and only if `iClosure I Uᶜ = Uᶜ`. -/
theorem isOpen_iTopology_iff {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {X : Type*}
    [TopologicalSpace X] {U : Set X} : @IsOpen X (iTopology I X) U ↔ iClosure I Uᶜ = Uᶜ :=
  TopologicalSpace.isOpen_cechClosureTopology_iff (isCechClosureOp_iClosure I) U

/-- The topology $\tau_{\mathcal{I}^*}$ induced on `X` by the Čech closure operator
`iStarClosure I`, whose closed sets are the fixed points `iStarClosure I A = A`. -/
@[expose, instance_reducible]
def iStarTopology (I : Order.Ideal (Set ℕ)) [IsAdmissible I] (X : Type*) [TopologicalSpace X] :
    TopologicalSpace X :=
  TopologicalSpace.cechClosureTopology (iStarClosure I (X := X)) (isCechClosureOp_iStarClosure I)

/-- Definitional unfolding of `iStarTopology`. -/
theorem iStarTopology_def (I : Order.Ideal (Set ℕ)) [IsAdmissible I] (X : Type*)
    [TopologicalSpace X] : iStarTopology I X =
      TopologicalSpace.cechClosureTopology (iStarClosure I (X := X))
        (isCechClosureOp_iStarClosure I) := rfl

/-- A subset `A` is closed in `iStarTopology I X` if and only if `iStarClosure I A = A`. -/
theorem isClosed_iStarTopology_iff {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {X : Type*}
    [TopologicalSpace X] {A : Set X} : @IsClosed X (iStarTopology I X) A ↔ iStarClosure I A = A :=
  TopologicalSpace.isClosed_cechClosureTopology_iff (isCechClosureOp_iStarClosure I) A

/-- A subset `U` is open in `iStarTopology I X` if and only if `iStarClosure I Uᶜ = Uᶜ`. -/
theorem isOpen_iStarTopology_iff {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {X : Type*}
    [TopologicalSpace X] {U : Set X} : @IsOpen X (iStarTopology I X) U ↔ iStarClosure I Uᶜ = Uᶜ :=
  TopologicalSpace.isOpen_cechClosureTopology_iff (isCechClosureOp_iStarClosure I) U

end InducedTopologies

/-! ### $\mathcal{I}$-compactness and $\mathcal{I}^*$-compactness -/

section Compactness

/-- A topological space `X` is *`I`-compact* if every `I`-nonthin sequence `x : K → X` (`K ∉ I`)
admits an `I`-nonthin subsequence domain `M ⊆ K` (`M ∉ I`) whose restriction converges along
`(I.trace M).toFilter` to some `ξ : X`. -/
def ICompactSpace (I : Order.Ideal (Set ℕ)) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ K : Set ℕ, K ∉ I → ∀ x : K → X,
    ∃ M : Set ℕ, ∃ hMK : M ⊆ K, M ∉ I ∧
      ∃ ξ : X, Filter.Tendsto (fun m : M ↦ x ⟨m.1, hMK m.2⟩) (I.trace M).toFilter (𝓝 ξ)

/-- Definitional unfolding of `ICompactSpace`. -/
theorem iCompactSpace_def (I : Order.Ideal (Set ℕ)) (X : Type*) [TopologicalSpace X] :
    ICompactSpace I X ↔ ∀ K : Set ℕ, K ∉ I → ∀ x : K → X, ∃ M : Set ℕ, ∃ hMK : M ⊆ K,
      M ∉ I ∧ ∃ ξ : X, Filter.Tendsto (fun m : M ↦ x ⟨m.1, hMK m.2⟩) (I.trace M).toFilter (𝓝 ξ) :=
  Iff.rfl

@[grind =]
theorem iCompactSpace_iff {I : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X] :
    ICompactSpace I X ↔ ∀ K : Set ℕ, K ∉ I → ∀ x : K → X, ∃ M : Set ℕ, ∃ hMK : M ⊆ K,
      M ∉ I ∧ ∃ ξ : X, Filter.Tendsto (fun m : M ↦ x ⟨m.1, hMK m.2⟩) (I.trace M).toFilter (𝓝 ξ) :=
  Iff.rfl

/-- A subset `s : Set X` is *`I`-compact* if every `I`-nonthin sequence `x : K → X` (`K ∉ I`)
valued in `s` admits an `I`-nonthin subsequence domain `M ⊆ K` (`M ∉ I`) whose restriction
converges along `(I.trace M).toFilter` to a point `ξ ∈ s`. -/
def IsICompact (I : Order.Ideal (Set ℕ)) {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∀ K : Set ℕ, K ∉ I → ∀ x : K → X, (∀ k, x k ∈ s) →
    ∃ M : Set ℕ, ∃ hMK : M ⊆ K, M ∉ I ∧
      ∃ ξ ∈ s, Filter.Tendsto (fun m : M ↦ x ⟨m.1, hMK m.2⟩) (I.trace M).toFilter (𝓝 ξ)

/-- Definitional unfolding of `IsICompact`. -/
theorem isICompact_def (I : Order.Ideal (Set ℕ)) {X : Type*} [TopologicalSpace X] (s : Set X) :
    IsICompact I s ↔ ∀ K : Set ℕ, K ∉ I → ∀ x : K → X, (∀ k, x k ∈ s) → ∃ M : Set ℕ,
      ∃ hMK : M ⊆ K, M ∉ I ∧
        ∃ ξ ∈ s, Filter.Tendsto (fun m : M ↦ x ⟨m.1, hMK m.2⟩) (I.trace M).toFilter (𝓝 ξ) := Iff.rfl

@[grind =]
theorem isICompact_iff {I : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X] {s : Set X} :
    IsICompact I s ↔ ∀ K : Set ℕ, K ∉ I → ∀ x : K → X, (∀ k, x k ∈ s) → ∃ M : Set ℕ,
      ∃ hMK : M ⊆ K, M ∉ I ∧
        ∃ ξ ∈ s, Filter.Tendsto (fun m : M ↦ x ⟨m.1, hMK m.2⟩) (I.trace M).toFilter (𝓝 ξ) := Iff.rfl

/-- A subset `s` satisfies `IsICompact I s` iff the subspace `s` satisfies `ICompactSpace I s`. -/
theorem isICompact_iff_iCompactSpace_subtype {I : Order.Ideal (Set ℕ)} {X : Type*}
    [TopologicalSpace X] {s : Set X} : IsICompact I s ↔ ICompactSpace I s := by
  rw [isICompact_iff, iCompactSpace_iff]
  refine ⟨fun hs K hK x ↦ ?_, fun hs K hK x hx ↦ ?_⟩
  · obtain ⟨M, hMK, hM, ξ, hξs, hlim⟩ := hs K hK (fun k ↦ (x k).1) (fun k ↦ (x k).2)
    exact ⟨M, hMK, hM, ⟨ξ, hξs⟩, tendsto_subtype_rng.mpr hlim⟩
  · obtain ⟨M, hMK, hM, ξ, hlim⟩ := hs K hK (fun k ↦ ⟨x k, hx k⟩)
    exact ⟨M, hMK, hM, ξ.1, ξ.2, tendsto_subtype_rng.mp hlim⟩

/-- `Set.univ` is `I`-compact iff the ambient space `X` is `I`-compact. -/
@[simp]
theorem isICompact_univ_iff {I : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X] :
    IsICompact I (Set.univ : Set X) ↔ ICompactSpace I X := by
  rw [isICompact_iff, iCompactSpace_iff]
  exact ⟨fun h K hK x ↦
      let ⟨M, hMK, hM, ξ, _, hlim⟩ := h K hK x (fun _ ↦ trivial); ⟨M, hMK, hM, ξ, hlim⟩,
    fun h K hK x _ ↦ let ⟨M, hMK, hM, ξ, hlim⟩ := h K hK x; ⟨M, hMK, hM, ξ, trivial, hlim⟩⟩

/-- Every empty topological space is vacuously `I`-compact. -/
theorem iCompactSpace_of_isEmpty {I : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X]
    [IsEmpty X] : ICompactSpace I X := by
  rw [iCompactSpace_iff]
  intro _ hK x
  let ⟨k, hk⟩ := nonempty_of_notMem_ideal hK
  exact (IsEmpty.false (x ⟨k, hk⟩)).elim

/-- In a nonempty topological space `X`, `ICompactSpace I X` is equivalent to the corresponding
subsequence condition quantified over total sequences `x : ℕ → X`. -/
theorem iCompactSpace_iff_forall_seq {I : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X]
    [Nonempty X] : ICompactSpace I X ↔ ∀ K : Set ℕ, K ∉ I → ∀ x : ℕ → X,
      ∃ M : Set ℕ, M ⊆ K ∧ M ∉ I ∧
        ∃ ξ : X, Filter.Tendsto (fun m : M ↦ x m.1) (I.trace M).toFilter (𝓝 ξ) := by
  rw [iCompactSpace_iff]
  refine ⟨fun h K hK x ↦ ?_, fun h K hK x ↦ ?_⟩
  · obtain ⟨M, hMK, hM, ξ, hlim⟩ := h K hK (fun k ↦ x k.1); exact ⟨M, hMK, hM, ξ, hlim⟩
  · obtain ⟨y, hy⟩ := exists_total_seq_sub x
    obtain ⟨M, hMK, hM, ξ, hlim⟩ := h K hK y
    exact ⟨M, hMK, hM, ξ, (hy hMK).symm ▸ hlim⟩

/-- `ICompactSpace` is invariant under homeomorphisms. -/
theorem iCompactSpace_iff_of_homeomorph {I : Order.Ideal (Set ℕ)} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ICompactSpace I X ↔ ICompactSpace I Y := by
  rw [iCompactSpace_iff, iCompactSpace_iff]
  refine ⟨fun hX K hK y ↦ ?_, fun hY K hK x ↦ ?_⟩
  · obtain ⟨M, hMK, hM, ξ, hlim⟩ := hX K hK (e.symm ∘ y)
    have heq : (e ∘ fun m : M ↦ e.symm (y ⟨m.1, hMK m.2⟩)) =
        fun m : M ↦ y ⟨m.1, hMK m.2⟩ := funext fun m ↦ e.apply_symm_apply _
    exact ⟨M, hMK, hM, e ξ, heq ▸ (e.continuous.tendsto ξ).comp hlim⟩
  · obtain ⟨M, hMK, hM, η, hlim⟩ := hY K hK (e ∘ x)
    have heq : (e.symm ∘ fun m : M ↦ e (x ⟨m.1, hMK m.2⟩)) =
        fun m : M ↦ x ⟨m.1, hMK m.2⟩ := funext fun m ↦ e.symm_apply_apply _
    exact ⟨M, hMK, hM, e.symm η, heq ▸ (e.symm.continuous.tendsto η).comp hlim⟩

/-- A topological space `X` is *`I`-star compact* if every `I`-nonthin sequence `x : K → X`
(`K ∉ I`) admits an `I`-nonthin subsequence domain `M ⊆ K` (`M ∉ I`) whose restriction
`(I.trace M)`-star converges to some `ξ : X`. -/
def IStarCompactSpace (I : Order.Ideal (Set ℕ)) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ K : Set ℕ, K ∉ I → ∀ x : K → X,
    ∃ M : Set ℕ, ∃ hMK : M ⊆ K, M ∉ I ∧
      ∃ ξ : X, TendstoStar (I.trace M) (fun m : M ↦ x ⟨m.1, hMK m.2⟩) ξ

/-- Definitional unfolding of `IStarCompactSpace`. -/
theorem iStarCompactSpace_def (I : Order.Ideal (Set ℕ)) (X : Type*) [TopologicalSpace X] :
    IStarCompactSpace I X ↔ ∀ K : Set ℕ, K ∉ I → ∀ x : K → X,
      ∃ M : Set ℕ, ∃ hMK : M ⊆ K, M ∉ I ∧
        ∃ ξ : X, TendstoStar (I.trace M) (fun m : M ↦ x ⟨m.1, hMK m.2⟩) ξ := Iff.rfl

@[grind =]
theorem iStarCompactSpace_iff {I : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X] :
    IStarCompactSpace I X ↔ ∀ K : Set ℕ, K ∉ I → ∀ x : K → X,
      ∃ M : Set ℕ, ∃ hMK : M ⊆ K, M ∉ I ∧
        ∃ ξ : X, TendstoStar (I.trace M) (fun m : M ↦ x ⟨m.1, hMK m.2⟩) ξ := Iff.rfl

/-- A subset `s : Set X` is *`I`-star compact* if every `I`-nonthin sequence `x : K → X` (`K ∉ I`)
valued in `s` admits an `I`-nonthin subsequence domain `M ⊆ K` (`M ∉ I`) whose restriction
`(I.trace M)`-star converges to a point `ξ ∈ s`. -/
def IsIStarCompact (I : Order.Ideal (Set ℕ)) {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∀ K : Set ℕ, K ∉ I → ∀ x : K → X, (∀ k, x k ∈ s) →
    ∃ M : Set ℕ, ∃ hMK : M ⊆ K, M ∉ I ∧
      ∃ ξ ∈ s, TendstoStar (I.trace M) (fun m : M ↦ x ⟨m.1, hMK m.2⟩) ξ

/-- Definitional unfolding of `IsIStarCompact`. -/
theorem isIStarCompact_def (I : Order.Ideal (Set ℕ)) {X : Type*} [TopologicalSpace X] (s : Set X) :
    IsIStarCompact I s ↔ ∀ K : Set ℕ, K ∉ I → ∀ x : K → X, (∀ k, x k ∈ s) →
      ∃ M : Set ℕ, ∃ hMK : M ⊆ K, M ∉ I ∧
        ∃ ξ ∈ s, TendstoStar (I.trace M) (fun m : M ↦ x ⟨m.1, hMK m.2⟩) ξ := Iff.rfl

@[grind =]
theorem isIStarCompact_iff {I : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X] {s : Set X} :
    IsIStarCompact I s ↔ ∀ K : Set ℕ, K ∉ I → ∀ x : K → X, (∀ k, x k ∈ s) →
      ∃ M : Set ℕ, ∃ hMK : M ⊆ K, M ∉ I ∧
        ∃ ξ ∈ s, TendstoStar (I.trace M) (fun m : M ↦ x ⟨m.1, hMK m.2⟩) ξ := Iff.rfl

/-- A subset `s : Set X` satisfies `IsIStarCompact I s` iff the subspace `s` satisfies
`IStarCompactSpace I s`. -/
theorem isIStarCompact_iff_iStarCompactSpace_subtype {I : Order.Ideal (Set ℕ)} {X : Type*}
    [TopologicalSpace X] {s : Set X} : IsIStarCompact I s ↔ IStarCompactSpace I s := by
  rw [isIStarCompact_iff, iStarCompactSpace_iff]
  refine ⟨fun hs K hK x ↦ ?_, fun hs K hK x hx ↦ ?_⟩
  · obtain ⟨M, hMK, hM, ξ, hξs, hlim⟩ := hs K hK (fun k ↦ (x k).1) (fun k ↦ (x k).2)
    exact ⟨M, hMK, hM, ⟨ξ, hξs⟩, tendstoStar_subtype_rng (ξ := ⟨ξ, hξs⟩).mp hlim⟩
  · obtain ⟨M, hMK, hM, ξ, hlim⟩ := hs K hK (fun k ↦ ⟨x k, hx k⟩)
    exact ⟨M, hMK, hM, ξ.1, ξ.2, tendstoStar_subtype_rng.mpr hlim⟩

/-- `Set.univ` is `I`-star compact iff the ambient space `X` is `I`-star compact. -/
@[simp]
theorem isIStarCompact_univ_iff {I : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X] :
    IsIStarCompact I (Set.univ : Set X) ↔ IStarCompactSpace I X := by
  rw [isIStarCompact_iff, iStarCompactSpace_iff]
  exact ⟨fun h K hK x ↦
      let ⟨M, hMK, hM, ξ, _, hlim⟩ := h K hK x (fun _ ↦ trivial); ⟨M, hMK, hM, ξ, hlim⟩,
    fun h K hK x _ ↦ let ⟨M, hMK, hM, ξ, hlim⟩ := h K hK x; ⟨M, hMK, hM, ξ, trivial, hlim⟩⟩

/-- Every empty topological space is vacuously `I`-star compact. -/
theorem iStarCompactSpace_of_isEmpty {I : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X]
    [IsEmpty X] : IStarCompactSpace I X := by
  rw [iStarCompactSpace_iff]
  intro _ hK x
  let ⟨k, hk⟩ := nonempty_of_notMem_ideal hK
  exact (IsEmpty.false (x ⟨k, hk⟩)).elim

/-- In a nonempty topological space `X`, `IStarCompactSpace I X` is equivalent to the corresponding
subsequence condition quantified over total sequences `x : ℕ → X`. -/
theorem iStarCompactSpace_iff_forall_seq {I : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X]
    [Nonempty X] : IStarCompactSpace I X ↔ ∀ K : Set ℕ, K ∉ I → ∀ x : ℕ → X,
      ∃ M : Set ℕ, M ⊆ K ∧ M ∉ I ∧
        ∃ ξ : X, TendstoStar (I.trace M) (fun m : M ↦ x m.1) ξ := by
  rw [iStarCompactSpace_iff]
  refine ⟨fun h K hK x ↦ ?_, fun h K hK x ↦ ?_⟩
  · obtain ⟨M, hMK, hM, ξ, hlim⟩ := h K hK (fun k ↦ x k.1); exact ⟨M, hMK, hM, ξ, hlim⟩
  · obtain ⟨y, hy⟩ := exists_total_seq_sub x
    obtain ⟨M, hMK, hM, ξ, hlim⟩ := h K hK y
    exact ⟨M, hMK, hM, ξ, (hy hMK).symm ▸ hlim⟩

/-- `IStarCompactSpace` is invariant under homeomorphisms. -/
theorem iStarCompactSpace_iff_of_homeomorph {I : Order.Ideal (Set ℕ)} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IStarCompactSpace I X ↔ IStarCompactSpace I Y := by
  rw [iStarCompactSpace_iff, iStarCompactSpace_iff]
  refine ⟨fun hX K hK y ↦ ?_, fun hY K hK x ↦ ?_⟩
  · obtain ⟨M, hMK, hM, ξ, hlim⟩ := hX K hK (e.symm ∘ y)
    have heq : (e ∘ fun m : M ↦ e.symm (y ⟨m.1, hMK m.2⟩)) =
        fun m : M ↦ y ⟨m.1, hMK m.2⟩ := funext fun m ↦ e.apply_symm_apply _
    exact ⟨M, hMK, hM, e ξ, heq ▸ hlim.comp_continuous e.continuous⟩
  · obtain ⟨M, hMK, hM, η, hlim⟩ := hY K hK (e ∘ x)
    have heq : (e.symm ∘ fun m : M ↦ e (x ⟨m.1, hMK m.2⟩)) =
        fun m : M ↦ x ⟨m.1, hMK m.2⟩ := funext fun m ↦ e.symm_apply_apply _
    exact ⟨M, hMK, hM, e.symm η, heq ▸ hlim.comp_continuous e.symm.continuous⟩

private lemma exists_const_fiber_notMem_of_finite {I : Order.Ideal (Set ℕ)} {X : Type*} [Finite X]
    {K : Set ℕ} (hK : K ∉ I) (x : K → X) :
    ∃ ξ : X, ∃ M : Set ℕ, ∃ hMK : M ⊆ K, M ∉ I ∧
      (fun m : M ↦ x ⟨m.1, hMK m.2⟩) = fun _ ↦ ξ := by
  cases nonempty_fintype X
  have hsub : K ⊆ ⋃ ξ ∈ (Finset.univ : Finset X), Subtype.val '' {k : K | x k = ξ} := fun n hn ↦
    Set.mem_biUnion (Finset.mem_univ (x ⟨n, hn⟩)) ⟨⟨n, hn⟩, rfl, rfl⟩
  have hex : ∃ ξ : X, Subtype.val '' {k : K | x k = ξ} ∉ I := by
    by_contra hall
    push Not at hall
    exact hK (I.lower hsub (biUnion_finset_mem I Finset.univ _ fun ξ _ ↦ hall ξ))
  obtain ⟨ξ, hM⟩ := hex
  refine ⟨ξ, Subtype.val '' {k : K | x k = ξ}, Subtype.coe_image_subset K _, hM, funext fun m ↦ ?_⟩
  obtain ⟨k, hk, hkm⟩ := m.2
  have hkeq : k = ⟨m.1, Subtype.coe_image_subset K _ m.2⟩ := Subtype.ext hkm
  exact hkeq ▸ hk

/-- Every finite topological space is `I`-compact. -/
theorem iCompactSpace_of_finite {I : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X]
    [Finite X] : ICompactSpace I X := by
  rw [iCompactSpace_iff]
  intro _ hK x
  obtain ⟨ξ, M, hMK, hM, hconst⟩ := exists_const_fiber_notMem_of_finite hK x
  exact ⟨M, hMK, hM, ξ, hconst ▸ tendsto_const_nhds⟩

/-- For an admissible ideal `I` on `ℕ`, every finite topological space is `I`-star compact. -/
theorem iStarCompactSpace_of_finite {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [TopologicalSpace X] [Finite X] : IStarCompactSpace I X := by
  rw [iStarCompactSpace_iff]
  intro _ hK x
  obtain ⟨ξ, M, hMK, hM, hconst⟩ := exists_const_fiber_notMem_of_finite hK x
  exact ⟨M, hMK, hM, ξ, hconst ▸ tendstoStar_const_trace hM⟩

end Compactness

end Papers.arxiv_2107_00050
