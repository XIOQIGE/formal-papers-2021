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

public import PaperLib.Combinatorics.InfiniteMatroid.CountableIntersection
public import PaperLib.Combinatorics.InfiniteMatroid.DirectSum
public import PaperLib.Combinatorics.InfiniteMatroid.PackingCovering
public import PaperLib.Combinatorics.Matroid.Connectivity

/-!
# Core Definitions for Matroid Intersection and Packing/Covering in `F ⊕ F*`

This module establishes the core definitions, conjectures, and foundational API for Attila Joó's
paper *"On the Packing/Covering Conjecture of Infinite Matroids"* (`arXiv:2103.14881`), on top
of the canonical infinite-matroid carriers from `Mathlib` and `PaperLib`.

## Main declarations

- `IsFinitaryCofinitarySum`: the matroid class $\mathfrak{F} \oplus \mathfrak{F}^*$ of direct
  sums of a finitary and a cofinitary matroid, with closure under duality, minors, embeddings,
  equivalences, and arbitrary disjoint/indexed sums.
- `HasPackingCoveringFamily`, `PackingCoveringConjectureFor`, `PackingCoveringConjecture`:
  unrestricted packing/covering predicate (`Spanning` packing on `Ep` and `contractTo Ec` covering,
  equivalent to `Matroid.HasPackingCovering` for nonempty index types) and Bowler–Carmesin's
  Packing/Covering Conjecture.
- `commonBases`: the set $B(M, N, X)$ of common bases of $M \upharpoonright X$ and $N.X$.
- `properClosure`, `IsDuallySafe`, `mixedExchangeArc`, `IsMixedAugmentingChain`,
  `IsMixedAugmentingPath`: proper span, dual safety, mixed auxiliary exchange digraph $D(I)$,
  and mixed augmenting paths for pairs $(M, N)$ with a separator decomposition $E = E_0 \sqcup E_1$.

## Source correspondence

In `main.tex`:
- Section 1: `IsFinitaryCofinitarySum`, `HasPackingCoveringFamily`,
  `PackingCoveringConjectureFor`, `PackingCoveringConjecture` (`\label{MIC}` and its
  generalized form are imported from `PaperLib` as
  `Matroid.NashWilliamsFinitaryIntersectionConjectureFor` and
  `Matroid.NashWilliamsIntersectionConjectureFor`).
- Section 2 (`Notation and basic facts`, lines 269–335): `commonBases`.
- Section 5 (`Mixed augmenting paths`, lines 746–806): `properClosure`, `IsDuallySafe`,
  `mixedExchangeArc`, `IsMixedAugmentingChain`, `IsMixedAugmentingPath`.

## Formalization notes

None in the definitions covered here.
-/

public section

open Set Function Matroid
open scoped Function

namespace Papers.arxiv_2103_14881

universe u v

/-! ### 1. The Matroid Class `F ⊕ F*` (`IsFinitaryCofinitarySum`) -/

section FinitaryCofinitarySum

variable {α β : Type*} {M N : Matroid α} {E₀ : Set α}

/-- A matroid `M` belongs to the class $\mathfrak{F} \oplus \mathfrak{F}^*$ if its ground set
partitions across a separator `E₀` such that `M ↾ E₀` is finitary and `M ↾ (M.E \ E₀)` is
cofinitary. -/
def IsFinitaryCofinitarySum (M : Matroid α) : Prop :=
  ∃ E₀ ⊆ M.E, M.IsSeparator E₀ ∧ (M ↾ E₀).Finitary ∧ (M ↾ (M.E \ E₀)).Cofinitary

/-- Unfolded characterization of `IsFinitaryCofinitarySum`. -/
theorem isFinitaryCofinitarySum_def (M : Matroid α) :
    IsFinitaryCofinitarySum M ↔
      ∃ E₀ ⊆ M.E, M.IsSeparator E₀ ∧ (M ↾ E₀).Finitary ∧ (M ↾ (M.E \ E₀)).Cofinitary :=
  Iff.rfl

/-- Direct-sum characterization of `IsFinitaryCofinitarySum`: `M` belongs to
$\mathfrak{F} \oplus \mathfrak{F}^*$ iff `M` equals `M₀.disjointSum M₁ h` for a finitary
matroid `M₀` and a cofinitary matroid `M₁`. -/
theorem isFinitaryCofinitarySum_iff_exists_disjointSum (M : Matroid α) :
    IsFinitaryCofinitarySum M ↔
      ∃ (M₀ M₁ : Matroid α) (h : Disjoint M₀.E M₁.E),
        M = M₀.disjointSum M₁ h ∧ M₀.Finitary ∧ M₁.Cofinitary := by
  refine ⟨fun ⟨E₀, hE₀, hsep, hfin, hcofin⟩ ↦ ?_,
    fun ⟨M₀, M₁, hdj, hEq, hfin, hcofin⟩ ↦ ?_⟩
  · exact ⟨M ↾ E₀, M ↾ (M.E \ E₀), disjoint_sdiff_right, hsep.eq_disjointSum, hfin, hcofin⟩
  · subst hEq
    refine ⟨M₀.E, by simp, Matroid.disjointSum_isSeparator_left M₀ M₁ hdj, ?_, ?_⟩
    · rwa [Matroid.disjointSum_restrict_left]
    · have hsdiff : (M₀.disjointSum M₁ hdj).E \ M₀.E = M₁.E := by
        rw [Matroid.disjointSum_ground_eq, union_sdiff_cancel_left hdj.inter_eq.subset]
      rwa [hsdiff, Matroid.disjointSum_restrict_right]

/-- Every finitary matroid lies in $\mathfrak{F} \oplus \mathfrak{F}^*$. -/
theorem IsFinitaryCofinitarySum.of_finitary [M.Finitary] : IsFinitaryCofinitarySum M :=
  ⟨M.E, Subset.rfl, M.ground_isSeparator, by rw [Matroid.restrict_ground_eq_self]; infer_instance,
    by rw [Set.sdiff_self, Matroid.restrict_empty]; infer_instance⟩

/-- Every cofinitary matroid lies in $\mathfrak{F} \oplus \mathfrak{F}^*$. -/
theorem IsFinitaryCofinitarySum.of_cofinitary [M.Cofinitary] : IsFinitaryCofinitarySum M :=
  ⟨∅, empty_subset M.E, M.empty_isSeparator,
    by rw [Matroid.restrict_empty]; infer_instance,
    by rw [Set.sdiff_empty, Matroid.restrict_ground_eq_self]; infer_instance⟩

/-- The class $\mathfrak{F} \oplus \mathfrak{F}^*$ is closed under duality. -/
theorem IsFinitaryCofinitarySum.dual (h : IsFinitaryCofinitarySum M) :
    IsFinitaryCofinitarySum M✶ := by
  obtain ⟨E₀, hE₀, hsep, hfin, hcofin⟩ := h
  have hcompl := hsep.compl
  have hsdiff : M✶.E \ (M.E \ E₀) = E₀ := by
    rw [Matroid.dual_ground, sdiff_sdiff_right_self, inter_eq_self_of_subset_right hE₀]
  refine ⟨M.E \ E₀, by simp, hcompl.dual, ?_, ?_⟩
  · rw [← hcompl.restrict_dual_eq]
    infer_instance
  · rw [hsdiff, ← hsep.restrict_dual_eq]
    infer_instance

/-- Duality equivalence for `IsFinitaryCofinitarySum`. -/
@[simp, grind =]
theorem dual_isFinitaryCofinitarySum_iff :
    IsFinitaryCofinitarySum M✶ ↔ IsFinitaryCofinitarySum M :=
  ⟨fun h ↦ by simpa using h.dual, IsFinitaryCofinitarySum.dual⟩

private lemma restrict_sdiff_eq_restrict_of_subset (M : Matroid α) (R E₀ : Set α) :
    (M ↾ R) ↾ (R \ (E₀ ∩ R)) = (M ↾ (M.E \ E₀)) ↾ (R \ E₀) := by
  have hs : R \ (E₀ ∩ R) = R \ E₀ := by ext x; simp only [mem_sdiff, mem_inter_iff]; tauto
  rw [hs, Matroid.restrict_restrict_eq _ (sdiff_subset : R \ E₀ ⊆ R)]
  refine Matroid.ext_indep rfl fun I (hI : I ⊆ R \ E₀) ↦ ?_
  simp only [Matroid.restrict_indep_iff, and_iff_left hI]
  exact ⟨fun h ↦ ⟨h, fun x hx ↦ ⟨h.subset_ground hx, (hI hx).2⟩⟩, fun h ↦ h.1⟩

private lemma isSeparator_restrict_inter (hsep : M.IsSeparator E₀) (R : Set α) :
    (M ↾ R).IsSeparator (E₀ ∩ R) := by
  rw [Matroid.isSeparator_def]
  refine ⟨inter_subset_right, fun I hIR ↦ ?_⟩
  simp only [Matroid.restrict_indep_iff]
  have hinter1 : I ∩ (E₀ ∩ R) = I ∩ E₀ := by
    ext x
    simp only [mem_inter_iff]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hIR h1⟩⟩
  have hinter2 : I \ (E₀ ∩ R) = I \ E₀ := by
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    exact ⟨fun ⟨h1, hnot⟩ ↦ ⟨h1, fun h2 ↦ hnot ⟨h2, hIR h1⟩⟩,
      fun ⟨h1, hnot⟩ ↦ ⟨h1, fun h2 ↦ hnot h2.1⟩⟩
  rw [hinter1, hinter2, hsep.indep_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨⟨h1, inter_subset_left.trans hIR⟩, ⟨h2, sdiff_subset.trans hIR⟩⟩,
    fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ ⟨⟨h1, h2⟩, hIR⟩⟩

/-- The class $\mathfrak{F} \oplus \mathfrak{F}^*$ is closed under arbitrary restrictions. -/
theorem IsFinitaryCofinitarySum.restrict (h : IsFinitaryCofinitarySum M) (R : Set α) :
    IsFinitaryCofinitarySum (M ↾ R) := by
  obtain ⟨E₀, _, hsep, hfin, hcofin⟩ := h
  refine ⟨E₀ ∩ R, inter_subset_right, isSeparator_restrict_inter hsep R, ?_, ?_⟩
  · rw [Matroid.restrict_restrict_eq _ (inter_subset_right : E₀ ∩ R ⊆ R)]
    have heq : M ↾ (E₀ ∩ R) = (M ↾ E₀) ↾ (E₀ ∩ R) := by
      rw [Matroid.restrict_restrict_eq _ inter_subset_left]
    rw [heq]
    infer_instance
  · rw [Matroid.restrict_ground_eq, restrict_sdiff_eq_restrict_of_subset]
    infer_instance

/-- The class $\mathfrak{F} \oplus \mathfrak{F}^*$ is closed under deletion. -/
theorem IsFinitaryCofinitarySum.delete (h : IsFinitaryCofinitarySum M) (D : Set α) :
    IsFinitaryCofinitarySum (M ＼ D) := by
  rw [Matroid.delete_eq_restrict]
  exact h.restrict (M.E \ D)

/-- The class $\mathfrak{F} \oplus \mathfrak{F}^*$ is closed under contraction. -/
theorem IsFinitaryCofinitarySum.contract (h : IsFinitaryCofinitarySum M) (C : Set α) :
    IsFinitaryCofinitarySum (M ／ C) := by
  rw [← Matroid.dual_delete_dual]
  exact (h.dual.delete C).dual

/-- The class $\mathfrak{F} \oplus \mathfrak{F}^*$ is closed under taking minors. -/
theorem IsFinitaryCofinitarySum.of_isMinor (hM : IsFinitaryCofinitarySum M) (hNM : N ≤m M) :
    IsFinitaryCofinitarySum N := by
  obtain ⟨C, D, rfl⟩ := hNM
  exact (hM.contract C).delete D

private lemma mapEmbedding_dual (M : Matroid α) (f : α ↪ β) :
    (M.mapEmbedding f)✶ = M✶.mapEmbedding f := by
  refine Matroid.ext_isBase (by simp) fun B hBE ↦ ?_
  rw [Matroid.dual_ground, Matroid.mapEmbedding_ground_eq] at hBE
  rw [Matroid.dual_isBase_iff hBE, Matroid.mapEmbedding_ground_eq, Matroid.mapEmbedding_isBase_iff,
    Matroid.mapEmbedding_isBase_iff]
  have hsub : f '' M.E \ B ⊆ range f := sdiff_subset.trans (image_subset_range _ _)
  have hBr : B ⊆ range f := hBE.trans (image_subset_range _ _)
  rw [and_iff_left hsub, and_iff_left hBr]
  have hpre : f ⁻¹' (f '' M.E \ B) = M.E \ f ⁻¹' B := by
    ext x
    simp [f.injective.eq_iff]
  have hpre_sub : f ⁻¹' B ⊆ M.E := fun x hxB ↦ by
    obtain ⟨y, hyE, hyx⟩ := hBE hxB
    exact (f.injective hyx) ▸ hyE
  rw [hpre, Matroid.dual_isBase_iff hpre_sub]

private lemma mapEmbedding_cofinitary [M.Cofinitary] (f : α ↪ β) :
    (M.mapEmbedding f).Cofinitary := by
  rw [Matroid.cofinitary_iff, mapEmbedding_dual]
  infer_instance

private lemma mapEmbedding_restrict (M : Matroid α) (f : α ↪ β) (S : Set α) :
    (M.mapEmbedding f) ↾ (f '' S) = (M ↾ S).mapEmbedding f := by
  refine Matroid.ext_indep (by simp) fun I hIS ↦ ?_
  rw [Matroid.restrict_ground_eq] at hIS
  rw [Matroid.restrict_indep_iff, Matroid.mapEmbedding_indep_iff,
    Matroid.mapEmbedding_indep_iff, Matroid.restrict_indep_iff]
  have hIrange : I ⊆ range f := hIS.trans (image_subset_range f S)
  have hpre : f ⁻¹' I ⊆ S := fun x hx ↦ by
    obtain ⟨y, hyS, hyx⟩ := hIS hx
    exact (f.injective hyx) ▸ hyS
  exact ⟨fun ⟨⟨h1, _⟩, _⟩ ↦ ⟨⟨h1, hpre⟩, hIrange⟩, fun ⟨⟨h1, _⟩, _⟩ ↦ ⟨⟨h1, hIrange⟩, hIS⟩⟩

private lemma mapEmbedding_isSeparator (hsep : M.IsSeparator E₀) (f : α ↪ β) :
    (M.mapEmbedding f).IsSeparator (f '' E₀) := by
  rw [Matroid.isSeparator_def]
  refine ⟨by simpa using image_mono hsep.subset_ground, fun I hIE ↦ ?_⟩
  rw [Matroid.mapEmbedding_ground_eq] at hIE
  have hIrange : I ⊆ range f := hIE.trans (image_subset_range f M.E)
  have hinter : f ⁻¹' (I ∩ f '' E₀) = (f ⁻¹' I) ∩ E₀ := by
    ext x; simp [f.injective.eq_iff]
  have hsdiff : f ⁻¹' (I \ f '' E₀) = (f ⁻¹' I) \ E₀ := by
    ext x; simp [f.injective.eq_iff]
  simp only [Matroid.mapEmbedding_indep_iff, hinter, hsdiff,
    and_iff_left hIrange, and_iff_left (inter_subset_left.trans hIrange),
    and_iff_left (sdiff_subset.trans hIrange)]
  exact hsep.indep_iff

/-- Pushing forward along an embedding preserves `IsFinitaryCofinitarySum`. -/
theorem IsFinitaryCofinitarySum.mapEmbedding (h : IsFinitaryCofinitarySum M) (f : α ↪ β) :
    IsFinitaryCofinitarySum (M.mapEmbedding f) := by
  obtain ⟨E₀, hE₀, hsep, hfin, hcofin⟩ := h
  have hsdiff : (M.mapEmbedding f).E \ (f '' E₀) = f '' (M.E \ E₀) := by
    rw [Matroid.mapEmbedding_ground_eq, image_sdiff f.injective]
  refine ⟨f '' E₀, by simpa using image_mono hE₀, mapEmbedding_isSeparator hsep f, ?_, ?_⟩
  · rw [mapEmbedding_restrict]
    infer_instance
  · rw [hsdiff, mapEmbedding_restrict]
    exact mapEmbedding_cofinitary f

/-- Pushing forward along an equivalence preserves `IsFinitaryCofinitarySum`. -/
theorem IsFinitaryCofinitarySum.mapEquiv (h : IsFinitaryCofinitarySum M) (e : α ≃ β) :
    IsFinitaryCofinitarySum (M.mapEquiv e) := by
  have hEq : M.mapEquiv e = M.mapEmbedding e.toEmbedding := by
    refine Matroid.ext_indep (by ext x; simp) fun I _ ↦ ?_
    have himg : e.symm '' I = e ⁻¹' I := by
      ext x
      simp
    have hrange : I ⊆ range e := by
      intro y _
      exact ⟨e.symm y, e.apply_symm_apply y⟩
    simp only [Matroid.mapEquiv_indep_iff, Matroid.mapEmbedding_indep_iff,
      Equiv.coe_toEmbedding, himg]
    exact (and_iff_left hrange).symm
  rw [hEq]
  exact h.mapEmbedding e.toEmbedding

/-- Equivalence invariance of `IsFinitaryCofinitarySum`. -/
@[simp, grind =]
theorem mapEquiv_isFinitaryCofinitarySum_iff (e : α ≃ β) :
    IsFinitaryCofinitarySum (M.mapEquiv e) ↔ IsFinitaryCofinitarySum M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapEquiv e⟩
  have h' := h.mapEquiv e.symm
  have hinv : (M.mapEquiv e).mapEquiv e.symm = M := by ext <;> simp
  rwa [hinv] at h'

/-- Indexed `Matroid.disjointSigma` preserves `IsFinitaryCofinitarySum`. -/
theorem isFinitaryCofinitarySum_disjointSigma {ι : Type*} (F : ι → Matroid α)
    (hdj : Pairwise (Disjoint on fun i ↦ (F i).E))
    (hF : ∀ i, IsFinitaryCofinitarySum (F i)) :
    IsFinitaryCofinitarySum (Matroid.disjointSigma F hdj) := by
  classical
  choose E₀ hE₀ hsep hfin hcofin using hF
  let E_fin : Set α := ⋃ i, E₀ i
  have hdj_fin : Pairwise (Disjoint on fun i ↦ (F i ↾ E₀ i).E) := fun i j hij ↦ by
    simpa [Matroid.restrict_ground_eq] using (hdj hij).mono (hE₀ i) (hE₀ j)
  have hdj_cof : Pairwise (Disjoint on fun i ↦ (F i ↾ ((F i).E \ E₀ i)).E) := fun i j hij ↦ by
    simpa [Matroid.restrict_ground_eq] using (hdj hij).mono sdiff_subset sdiff_subset
  have hE_fin : E_fin ⊆ (Matroid.disjointSigma F hdj).E := by
    rw [Matroid.disjointSigma_ground_eq]
    exact iUnion_mono hE₀
  have hsep_fin : (Matroid.disjointSigma F hdj).IsSeparator E_fin := by
    rw [Matroid.isSeparator_def]
    refine ⟨hE_fin, fun I hIE ↦ ?_⟩
    rw [Matroid.disjointSigma_ground_eq] at hIE
    rw [Matroid.disjointSigma_indep_iff, Matroid.disjointSigma_indep_iff,
      Matroid.disjointSigma_indep_iff, and_iff_left hIE,
      and_iff_left (inter_subset_left.trans hIE), and_iff_left (sdiff_subset.trans hIE)]
    have hsep_step : ∀ i,
        ((F i).Indep (I ∩ (F i).E) ↔
          (F i).Indep ((I ∩ E_fin) ∩ (F i).E) ∧ (F i).Indep ((I \ E_fin) ∩ (F i).E)) := by
      intro i
      have h1 : (I ∩ E_fin) ∩ (F i).E = (I ∩ (F i).E) ∩ E₀ i := by
        ext x
        simp only [E_fin, mem_inter_iff, mem_iUnion]
        refine ⟨fun ⟨⟨hxI, j, hj⟩, hxFi⟩ ↦ ⟨⟨hxI, hxFi⟩, ?_⟩,
          fun ⟨⟨hxI, hxFi⟩, hxE₀⟩ ↦ ⟨⟨hxI, i, hxE₀⟩, hxFi⟩⟩
        rcases eq_or_ne j i with rfl | hji
        · exact hj
        · exact False.elim ((hdj hji).notMem_of_mem_left (hE₀ j hj) hxFi)
      have h2 : (I \ E_fin) ∩ (F i).E = (I ∩ (F i).E) \ E₀ i := by
        ext x
        simp only [E_fin, mem_inter_iff, mem_sdiff, mem_iUnion]
        refine ⟨fun ⟨⟨hxI, hxnot⟩, hxFi⟩ ↦ ⟨⟨hxI, hxFi⟩, fun hxE₀ ↦ hxnot ⟨i, hxE₀⟩⟩,
          fun ⟨⟨hxI, hxFi⟩, hxnot⟩ ↦ ⟨⟨hxI, fun ⟨j, hj⟩ ↦ ?_⟩, hxFi⟩⟩
        rcases eq_or_ne j i with rfl | hji
        · exact hxnot hj
        · exact (hdj hji).notMem_of_mem_left (hE₀ j hj) hxFi
      rw [h1, h2]
      exact (hsep i).indep_iff
    exact ⟨fun hI ↦ ⟨fun i ↦ ((hsep_step i).mp (hI i)).1, fun i ↦ ((hsep_step i).mp (hI i)).2⟩,
      fun ⟨h1, h2⟩ i ↦ (hsep_step i).mpr ⟨h1 i, h2 i⟩⟩
  have hres_fin_eq : (Matroid.disjointSigma F hdj) ↾ E_fin =
      Matroid.disjointSigma (fun i ↦ F i ↾ E₀ i) hdj_fin := by
    refine Matroid.ext_indep (by simp [E_fin]) fun I (hI : I ⊆ E_fin) ↦ ?_
    rw [Matroid.restrict_indep_iff, and_iff_left hI, Matroid.disjointSigma_indep_iff,
      Matroid.disjointSigma_indep_iff, and_iff_left (hI.trans (iUnion_mono hE₀)),
      and_iff_left (by simpa [E_fin] using hI)]
    refine forall_congr' fun i ↦ ?_
    rw [Matroid.restrict_ground_eq, Matroid.restrict_indep_iff]
    have hinter : I ∩ (F i).E = I ∩ E₀ i := by
      ext x
      simp only [mem_inter_iff]
      refine ⟨fun ⟨hxI, hxFi⟩ ↦ ⟨hxI, ?_⟩, fun ⟨hxI, hxE₀⟩ ↦ ⟨hxI, hE₀ i hxE₀⟩⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hI hxI)
      rcases eq_or_ne j i with rfl | hji
      · exact hj
      · exact False.elim ((hdj hji).notMem_of_mem_left (hE₀ j hj) hxFi)
    rw [hinter]
    exact ⟨fun hi ↦ ⟨hi, inter_subset_right⟩, And.left⟩
  have hsdiff_eq : (Matroid.disjointSigma F hdj).E \ E_fin = ⋃ i, ((F i).E \ E₀ i) := by
    rw [Matroid.disjointSigma_ground_eq]
    ext x
    simp only [E_fin, mem_sdiff, mem_iUnion]
    refine ⟨fun ⟨⟨i, hi⟩, hnot⟩ ↦ ⟨i, hi, fun hx ↦ hnot ⟨i, hx⟩⟩,
      fun ⟨i, hi, hnot⟩ ↦ ⟨⟨i, hi⟩, fun ⟨j, hj⟩ ↦ ?_⟩⟩
    rcases eq_or_ne j i with rfl | hji
    · exact hnot hj
    · exact (hdj hji).notMem_of_mem_left (hE₀ j hj) hi
  have hres_cof_eq : (Matroid.disjointSigma F hdj) ↾ ((Matroid.disjointSigma F hdj).E \ E_fin) =
      Matroid.disjointSigma (fun i ↦ F i ↾ ((F i).E \ E₀ i)) hdj_cof := by
    rw [hsdiff_eq]
    refine Matroid.ext_indep (by simp) fun I hI ↦ ?_
    rw [Matroid.restrict_ground_eq] at hI
    rw [Matroid.restrict_indep_iff, and_iff_left hI, Matroid.disjointSigma_indep_iff,
      Matroid.disjointSigma_indep_iff, and_iff_left (hI.trans (iUnion_mono fun _ ↦ sdiff_subset)),
      and_iff_left (by simpa using hI)]
    refine forall_congr' fun i ↦ ?_
    rw [Matroid.restrict_ground_eq, Matroid.restrict_indep_iff]
    have hinter : I ∩ (F i).E = I ∩ ((F i).E \ E₀ i) := by
      ext x
      simp only [mem_inter_iff, mem_sdiff]
      refine ⟨fun ⟨hxI, hxFi⟩ ↦ ⟨hxI, hxFi, ?_⟩, fun ⟨hxI, hxFi, _⟩ ↦ ⟨hxI, hxFi⟩⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hI hxI)
      rcases eq_or_ne j i with rfl | hji
      · exact hj.2
      · exact fun hxE₀ ↦ (hdj hji).notMem_of_mem_left hj.1 (hE₀ i hxE₀)
    rw [hinter]
    exact ⟨fun hi ↦ ⟨hi, inter_subset_right⟩, And.left⟩
  have hfinit : (Matroid.disjointSigma (fun i ↦ F i ↾ E₀ i) hdj_fin).Finitary := by
    refine ⟨fun I hIfin ↦ ?_⟩
    rw [Matroid.disjointSigma_indep_iff]
    refine ⟨fun i ↦ Matroid.indep_of_forall_finite_subset_indep _ fun J hJI hJfin ↦ ?_,
      fun x hxI ↦ ?_⟩
    · have hJind := hIfin J (hJI.trans inter_subset_left) hJfin
      rw [Matroid.disjointSigma_indep_iff] at hJind
      exact (hJind.1 i).subset (subset_inter Subset.rfl (hJI.trans inter_subset_right))
    · have hxE := (hIfin {x} (singleton_subset_iff.mpr hxI)
        (finite_singleton x)).subset_ground (mem_singleton x)
      simpa using hxE
  have hcofinit :
      (Matroid.disjointSigma (fun i ↦ F i ↾ ((F i).E \ E₀ i)) hdj_cof).Cofinitary := by
    rw [Matroid.cofinitary_iff_forall_isCocircuit_finite]
    intro K hK
    obtain ⟨e, heK⟩ := hK.nonempty
    have heE : e ∈ ⋃ i, (F i).E \ E₀ i := by
      have hg := hK.subset_ground heK
      simpa using hg
    obtain ⟨i, hi⟩ := mem_iUnion.mp heE
    have hsep_i := Matroid.disjointSigma_isSeparator (fun i ↦ F i ↾ ((F i).E \ E₀ i)) hdj_cof i
    rcases hsep_i.dual.subset_or_disjoint_of_isCircuit hK with hKi | hdj_K
    · have hK_cocirc : (F i ↾ ((F i).E \ E₀ i)).IsCocircuit K := by
        rw [Matroid.isCocircuit_def, ← Matroid.disjointSigma_restrict_eq _ hdj_cof i,
          hsep_i.restrict_dual_eq,
          Matroid.restrict_isCircuit_iff (by simpa using hsep_i.subset_ground)]
        exact ⟨hK, hKi⟩
      have hcf := hcofin i
      exact hK_cocirc.finite
    · exact False.elim (hdj_K.notMem_of_mem_left heK (by simpa using hi))
  refine ⟨E_fin, hE_fin, hsep_fin, ?_, ?_⟩
  · rwa [hres_fin_eq]
  · rwa [hres_cof_eq]

/-- `Matroid.disjointSum` preserves `IsFinitaryCofinitarySum`. -/
theorem IsFinitaryCofinitarySum.disjointSum (hM : IsFinitaryCofinitarySum M)
    (hN : IsFinitaryCofinitarySum N) (hdj : Disjoint M.E N.E) :
    IsFinitaryCofinitarySum (M.disjointSum N hdj) := by
  let F : Bool → Matroid α := fun b ↦ cond b M N
  have hdjF : Pairwise (Disjoint on fun b ↦ (F b).E) := by
    rintro (_ | _) (_ | _) hne
    · exact False.elim (hne rfl)
    · exact hdj.symm
    · exact hdj
    · exact False.elim (hne rfl)
  have hEq : M.disjointSum N hdj = Matroid.disjointSigma F hdjF := by
    refine Matroid.ext_indep (by ext x; simp [F, Bool.exists_bool, or_comm]) fun I hIE ↦ ?_
    have hIE1 : I ⊆ M.E ∪ N.E := by simpa using hIE
    have hIE2 : I ⊆ ⋃ b, (F b).E := hIE1.trans fun x hx ↦
      hx.elim (fun h ↦ mem_iUnion.mpr ⟨true, h⟩) (fun h ↦ mem_iUnion.mpr ⟨false, h⟩)
    rw [Matroid.disjointSum_indep_iff, Matroid.disjointSigma_indep_iff,
      and_iff_left hIE1, and_iff_left hIE2, Bool.forall_bool]
    exact and_comm
  rw [hEq]
  exact isFinitaryCofinitarySum_disjointSigma F hdjF fun b ↦ Bool.rec hN hM b

/-- `Matroid.indexedSum` preserves `IsFinitaryCofinitarySum`. -/
theorem isFinitaryCofinitarySum_indexedSum {ι : Type*} (M : ι → Matroid α)
    (hM : ∀ i, IsFinitaryCofinitarySum (M i)) :
    IsFinitaryCofinitarySum (Matroid.indexedSum M) := by
  let emb : ι → α ↪ α × ι := fun i ↦ ⟨fun e ↦ (e, i), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let F : ι → Matroid (α × ι) := fun i ↦ (M i).mapEmbedding (emb i)
  have hdj : Pairwise (Disjoint on fun i ↦ (F i).E) := fun i j hij ↦ by
    rw [Function.onFun, disjoint_left]
    rintro ⟨e, k⟩ h1 h2
    simp only [F, Matroid.mapEmbedding_ground_eq, mem_image, emb] at h1 h2
    obtain ⟨w₁, _, hw₁⟩ := h1
    obtain ⟨w₂, _, hw₂⟩ := h2
    have h₁ : i = k := (Prod.mk.inj hw₁).2
    have h₂ : j = k := (Prod.mk.inj hw₂).2
    exact hij (h₁.trans h₂.symm)
  have hE : (Matroid.indexedSum M).E = (Matroid.disjointSigma F hdj).E := by
    rw [Matroid.indexedSum_ground, Matroid.disjointSigma_ground_eq]
    ext ⟨e, i⟩
    simp only [F, emb, Matroid.mapEmbedding_ground_eq, mem_iUnion, mem_prod, mem_singleton_iff,
      mem_image]
    refine ⟨fun ⟨j, ⟨hj, hji⟩⟩ ↦ ⟨j, e, hj, ?_⟩, fun ⟨j, x, hx, hxj⟩ ↦ ⟨j, ?_⟩⟩
    · subst hji; rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxj
      exact ⟨hx, rfl⟩
  have hEq : Matroid.indexedSum M = Matroid.disjointSigma F hdj := by
    refine Matroid.ext_indep hE fun I hIE ↦ ?_
    rw [hE, Matroid.disjointSigma_ground_eq] at hIE
    rw [Matroid.indexedSum_indep_iff, Matroid.disjointSigma_indep_iff, and_iff_left hIE]
    refine forall_congr' fun i ↦ ?_
    simp only [F, Matroid.mapEmbedding_indep_iff, Matroid.mapEmbedding_ground_eq]
    have hpre : (emb i) ⁻¹' (I ∩ (emb i) '' (M i).E) = {e | (e, i) ∈ I} := by
      ext e
      simp only [mem_preimage, mem_inter_iff, mem_image, mem_ofPred_eq]
      refine ⟨fun ⟨he, _⟩ ↦ he, fun heI ↦ ⟨heI, e, ?_, rfl⟩⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hIE heI)
      obtain ⟨x, hxE, hxj⟩ := hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxj
      exact hxE
    have hsub : I ∩ (emb i) '' (M i).E ⊆ range (emb i) :=
      inter_subset_right.trans (image_subset_range _ _)
    rw [hpre, and_iff_left hsub]
  rw [hEq]
  exact isFinitaryCofinitarySum_disjointSigma F hdj fun i ↦ (hM i).mapEmbedding (emb i)

end FinitaryCofinitarySum

/-! ### 2. Unrestricted Packing/Covering, Conjectures, and `B(M, N, X)` -/

section PackingCoveringAndNotation

variable {α : Type u} {ι : Type v}

/-- An indexed family `M : ι → Matroid α` on a common ground set `E` admits a **packing/covering**
if `E` partitions into `Ep` and `Ec` such that the restrictions `M i ↾ Ep` admit pairwise disjoint
spanning sets `S i` (a packing) while the contractions `M i . Ec` admit independent sets `I i`
covering `Ec` (a covering). No nonemptiness assumption on `ι` is required. -/
def HasPackingCoveringFamily (M : ι → Matroid α) (E : Set α) : Prop :=
  (∀ i, (M i).E = E) ∧
    ∃ Ep Ec : Set α, Disjoint Ep Ec ∧ Ep ∪ Ec = E ∧
      (∃ S : ι → Set α, Pairwise (Disjoint on S) ∧ ∀ i, (M i ↾ Ep).Spanning (S i)) ∧
      (∃ I : ι → Set α, (⋃ i, I i) = Ec ∧ ∀ i, ((M i).contractTo Ec).Indep (I i))

/-- Definitional unfolding of `HasPackingCoveringFamily`. -/
theorem hasPackingCoveringFamily_def (M : ι → Matroid α) (E : Set α) :
    HasPackingCoveringFamily M E ↔
      (∀ i, (M i).E = E) ∧
        ∃ Ep Ec : Set α, Disjoint Ep Ec ∧ Ep ∪ Ec = E ∧
          (∃ S : ι → Set α, Pairwise (Disjoint on S) ∧ ∀ i, (M i ↾ Ep).Spanning (S i)) ∧
          (∃ I : ι → Set α, (⋃ i, I i) = Ec ∧ ∀ i, ((M i).contractTo Ec).Indep (I i)) :=
  Iff.rfl

/-- Every empty-indexed family admits a packing/covering by taking `Ep = E` and `Ec = ∅`. -/
theorem hasPackingCoveringFamily_of_isEmpty [IsEmpty ι] (M : ι → Matroid α) (E : Set α) :
    HasPackingCoveringFamily M E :=
  ⟨fun i ↦ isEmptyElim i, E, ∅, disjoint_empty E, union_empty E,
    ⟨isEmptyElim, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩,
    ⟨isEmptyElim, by simp, fun i ↦ isEmptyElim i⟩⟩

/-- When `ι` is nonempty, `HasPackingCoveringFamily M E` coincides with
`Matroid.HasPackingCovering M E`. -/
@[simp, grind =]
theorem hasPackingCoveringFamily_iff_hasPackingCovering [Nonempty ι]
    (M : ι → Matroid α) (E : Set α) :
    HasPackingCoveringFamily M E ↔ Matroid.HasPackingCovering M E := by
  refine ⟨fun ⟨hE, Ep, Ec, hdj, hunion, ⟨S, hSdj, hS⟩, ⟨I, hIcov, hI⟩⟩ ↦ ?_,
    fun ⟨_, hE, Ep, Ec, hdj, hunion, ⟨B, hBdj, hB⟩, ⟨I, hIcov, hI⟩⟩ ↦ ?_⟩
  · have hEp_compl : ∀ i, (M i).E \ Ec = Ep := fun i ↦ by
      rw [hE i, ← hunion, union_sdiff_cancel_right hdj.inter_eq.subset]
    have hexB : ∀ i, ∃ B, (M i ↾ Ep).IsBase B ∧ B ⊆ S i :=
      fun i ↦ (hS i).exists_isBase_subset
    choose B hB using hexB
    refine ⟨‹Nonempty ι›, hE, Ep, Ec, hdj, hunion,
      ⟨B, fun i j hij ↦ (hSdj hij).mono (hB i).2 (hB j).2, fun i ↦ (hB i).1⟩,
      ⟨I, hIcov, fun i ↦ ?_⟩⟩
    have hi := hI i
    rwa [Matroid.contractTo_def, hEp_compl i] at hi
  · have hEp_compl : ∀ i, (M i).E \ Ec = Ep := fun i ↦ by
      rw [hE i, ← hunion, union_sdiff_cancel_right hdj.inter_eq.subset]
    refine ⟨hE, Ep, Ec, hdj, hunion, ⟨B, hBdj, fun i ↦ (hB i).spanning⟩, ⟨I, hIcov, fun i ↦ ?_⟩⟩
    rw [Matroid.contractTo_def, hEp_compl i]
    exact hI i

/-- **Bowler–Carmesin Packing/Covering Conjecture** for ground carrier `α` and index type `ι`. -/
def PackingCoveringConjectureFor (α : Type u) (ι : Type v) : Prop :=
  ∀ (M : ι → Matroid α) (E : Set α), (∀ i, (M i).E = E) → HasPackingCoveringFamily M E

/-- Definitional unfolding of `PackingCoveringConjectureFor`. -/
theorem packingCoveringConjectureFor_def (α : Type u) (ι : Type v) :
    PackingCoveringConjectureFor α ι ↔
      ∀ (M : ι → Matroid α) (E : Set α), (∀ i, (M i).E = E) → HasPackingCoveringFamily M E :=
  Iff.rfl

/-- **Bowler–Carmesin Packing/Covering Conjecture** across universe `u` and `v`. -/
def PackingCoveringConjecture : Prop :=
  ∀ (α : Type u) (ι : Type v), PackingCoveringConjectureFor α ι

/-- Definitional unfolding of `PackingCoveringConjecture`. -/
theorem packingCoveringConjecture_def :
    PackingCoveringConjecture.{u, v} ↔
      ∀ (α : Type u) (ι : Type v), PackingCoveringConjectureFor α ι :=
  Iff.rfl

/-- The set $B(M, N, X)$ of common bases of $M \upharpoonright X$ and $N.X$. -/
@[expose] def commonBases (M N : Matroid α) (X : Set α) : Set (Set α) :=
  {B | (M ↾ X).IsBase B ∧ (N.contractTo X).IsBase B}

/-- Definitional characterization of `commonBases`. -/
theorem commonBases_def (M N : Matroid α) (X : Set α) :
    commonBases M N X = {B | (M ↾ X).IsBase B ∧ (N.contractTo X).IsBase B} := rfl

/-- Membership characterization for `commonBases`. -/
@[simp, grind =]
theorem mem_commonBases_iff {M N : Matroid α} {X B : Set α} :
    B ∈ commonBases M N X ↔ (M ↾ X).IsBase B ∧ (N.contractTo X).IsBase B := Iff.rfl

end PackingCoveringAndNotation

/-! ### 3. Mixed Augmenting Path Definitions (`§5`) -/

section MixedAugmentingDefs

variable {α : Type*} {M N : Matroid α} {E₀ E₁ F I P : Set α} {x y : α}

/-- The proper closure $\overset{\circ}{\mathsf{span}}_M(F) := \mathsf{span}_M(F) \setminus F$. -/
@[expose] def properClosure (M : Matroid α) (F : Set α) : Set α :=
  M.closure F \ F

/-- Definitional expansion of `properClosure`. -/
theorem properClosure_def (M : Matroid α) (F : Set α) :
    properClosure M F = M.closure F \ F := rfl

/-- Membership characterization for `properClosure`. -/
@[simp, grind =]
theorem mem_properClosure_iff : x ∈ properClosure M F ↔ x ∈ M.closure F ∧ x ∉ F := Iff.rfl

/-- Proper closure is disjoint from `F`. -/
theorem disjoint_properClosure (M : Matroid α) (F : Set α) : Disjoint (properClosure M F) F :=
  disjoint_sdiff_left

/-- A subset `F` is *dually safe* (with respect to `M, N` and `E₁`) if `F ∩ E₁` is spanned by
`properClosure M F` in `N✶`. -/
def IsDuallySafe (M N : Matroid α) (E₁ F : Set α) : Prop :=
  F ∩ E₁ ⊆ N✶.closure (properClosure M F)

/-- Definitional unfolding of `IsDuallySafe`. -/
theorem isDuallySafe_def (M N : Matroid α) (E₁ F : Set α) :
    IsDuallySafe M N E₁ F ↔ F ∩ E₁ ⊆ N✶.closure (properClosure M F) := Iff.rfl

/-- The empty set is always dually safe. -/
@[simp, grind .]
theorem isDuallySafe_empty (M N : Matroid α) (E₁ : Set α) : IsDuallySafe M N E₁ ∅ := by
  simp [isDuallySafe_def]

/-- Arc predicate of the mixed auxiliary digraph $D(I)$ for `(M, N)` with bipartition
`E = E₀ ⊔ E₁`:
1. `x ∈ M.E \ I`, `x ∈ M.closure I`, and `y ∈ M.fundCircuit x I \ {x}`;
2. `x ∈ I ∩ E₀`, `y ∈ N.E \ I`, `y ∈ N.closure I`, and `x ∈ N.fundCircuit y I`;
3. `x ∈ I ∩ E₁`, `x ∈ N✶.closure (properClosure M I ∩ E₁)`, and
   `y ∈ N✶.fundCircuit x (properClosure M I ∩ E₁) \ {x}`. -/
def mixedExchangeArc (M N : Matroid α) (E₀ E₁ I : Set α) (x y : α) : Prop :=
  (x ∈ M.E \ I ∧ x ∈ M.closure I ∧ y ∈ M.fundCircuit x I \ {x}) ∨
    (x ∈ I ∩ E₀ ∧ y ∈ N.E \ I ∧ y ∈ N.closure I ∧ x ∈ N.fundCircuit y I) ∨
    (x ∈ I ∩ E₁ ∧ x ∈ N✶.closure (properClosure M I ∩ E₁) ∧
      y ∈ N✶.fundCircuit x (properClosure M I ∩ E₁) \ {x})

/-- Definitional unfolding of `mixedExchangeArc`. -/
theorem mixedExchangeArc_def (M N : Matroid α) (E₀ E₁ I : Set α) (x y : α) :
    mixedExchangeArc M N E₀ E₁ I x y ↔
      (x ∈ M.E \ I ∧ x ∈ M.closure I ∧ y ∈ M.fundCircuit x I \ {x}) ∨
        (x ∈ I ∩ E₀ ∧ y ∈ N.E \ I ∧ y ∈ N.closure I ∧ x ∈ N.fundCircuit y I) ∨
        (x ∈ I ∩ E₁ ∧ x ∈ N✶.closure (properClosure M I ∩ E₁) ∧
          y ∈ N✶.fundCircuit x (properClosure M I ∩ E₁) \ {x}) :=
  Iff.rfl

/-- Characterization of `mixedExchangeArc` starting from `x ∉ I`. -/
theorem mixedExchangeArc_iff_of_notMem (hx : x ∉ I) :
    mixedExchangeArc M N E₀ E₁ I x y ↔
      x ∈ M.E \ I ∧ x ∈ M.closure I ∧ y ∈ M.fundCircuit x I \ {x} := by
  simp [mixedExchangeArc_def, hx]

/-- Characterization of `mixedExchangeArc` starting from `x ∈ I ∩ E₀` when `Disjoint E₀ E₁`. -/
theorem mixedExchangeArc_iff_of_mem_left (hdj : Disjoint E₀ E₁) (hxI : x ∈ I) (hxE₀ : x ∈ E₀) :
    mixedExchangeArc M N E₀ E₁ I x y ↔
      y ∈ N.E \ I ∧ y ∈ N.closure I ∧ x ∈ N.fundCircuit y I := by
  have hxE₁ : x ∉ E₁ := hdj.notMem_of_mem_left hxE₀
  simp [mixedExchangeArc_def, hxI, hxE₀, hxE₁]

/-- Characterization of `mixedExchangeArc` starting from `x ∈ I ∩ E₁` when `Disjoint E₀ E₁`. -/
theorem mixedExchangeArc_iff_of_mem_right (hdj : Disjoint E₀ E₁) (hxI : x ∈ I) (hxE₁ : x ∈ E₁) :
    mixedExchangeArc M N E₀ E₁ I x y ↔
      x ∈ N✶.closure (properClosure M I ∩ E₁) ∧
        y ∈ N✶.fundCircuit x (properClosure M I ∩ E₁) \ {x} := by
  have hxE₀ : x ∉ E₀ := hdj.notMem_of_mem_right hxE₁
  simp [mixedExchangeArc_def, hxI, hxE₀, hxE₁]

/-- A mixed augmenting chain `x : Fin (2 * n + 1) → α` for `I` with respect to `(M, N, E₀, E₁)`:
injective, `x 0 ∈ E₀ \ N.closure I`, `x (2n) ∈ E₀ \ M.closure I`, consecutive `mixedExchangeArc`
steps, and no forward jumping arcs (`k + 1 < ℓ → ¬ mixedExchangeArc ... (x k) (x ℓ)`). -/
def IsMixedAugmentingChain (M N : Matroid α) (E₀ E₁ I : Set α) {n : ℕ}
    (x : Fin (2 * n + 1) → α) : Prop :=
  Function.Injective x ∧
    x 0 ∈ E₀ \ N.closure I ∧
    x ⟨2 * n, by omega⟩ ∈ E₀ \ M.closure I ∧
    (∀ k : Fin (2 * n), mixedExchangeArc M N E₀ E₁ I (x k.castSucc) (x k.succ)) ∧
    (∀ ⦃k ℓ : Fin (2 * n + 1)⦄, (k : ℕ) + 1 < (ℓ : ℕ) →
      ¬ mixedExchangeArc M N E₀ E₁ I (x k) (x ℓ))

/-- Definitional unfolding of `IsMixedAugmentingChain`. -/
theorem isMixedAugmentingChain_def (M N : Matroid α) (E₀ E₁ I : Set α) {n : ℕ}
    (x : Fin (2 * n + 1) → α) :
    IsMixedAugmentingChain M N E₀ E₁ I x ↔
      Function.Injective x ∧
        x 0 ∈ E₀ \ N.closure I ∧
        x ⟨2 * n, by omega⟩ ∈ E₀ \ M.closure I ∧
        (∀ k : Fin (2 * n), mixedExchangeArc M N E₀ E₁ I (x k.castSucc) (x k.succ)) ∧
        (∀ ⦃k ℓ : Fin (2 * n + 1)⦄, (k : ℕ) + 1 < (ℓ : ℕ) →
          ¬ mixedExchangeArc M N E₀ E₁ I (x k) (x ℓ)) :=
  Iff.rfl

/-- A set `P` is a **mixed augmenting path** for `I` if `P = Set.range x` for some
`IsMixedAugmentingChain` `x`. -/
def IsMixedAugmentingPath (M N : Matroid α) (E₀ E₁ I P : Set α) : Prop :=
  ∃ (n : ℕ) (x : Fin (2 * n + 1) → α), IsMixedAugmentingChain M N E₀ E₁ I x ∧ range x = P

/-- Definitional unfolding of `IsMixedAugmentingPath`. -/
theorem isMixedAugmentingPath_def (M N : Matroid α) (E₀ E₁ I P : Set α) :
    IsMixedAugmentingPath M N E₀ E₁ I P ↔
      ∃ (n : ℕ) (x : Fin (2 * n + 1) → α), IsMixedAugmentingChain M N E₀ E₁ I x ∧ range x = P :=
  Iff.rfl

end MixedAugmentingDefs

end Papers.arxiv_2103_14881
