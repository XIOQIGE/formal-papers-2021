module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Neri, Paolo Santonastaso,
   Ferdinando Zullo, "The geometry of one-weight codes in the sum-rank metric",
   arXiv:2112.04989, https://arxiv.org/abs/2112.04989, DOI:
   https://doi.org/10.1016/j.jcta.2022.105703. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.LinearSet.Scattered
public import Papers.arxiv_2112_04989.AssociatedHamming

import PaperLib.InformationTheory.Coding.SingletonBound
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Multi-Linear Sets and Two-Dimensional One-Weight MSRD Codes

Formalization of Section 7.0 and the geometric characterization part of Section 7.1 (`sec:non-hom`,
lines 1210–1268) of Alessandro Neri, Paolo Santonastaso, and Ferdinando Zullo, "The geometry of
one-weight codes in the sum-rank metric" (`arXiv:2112.04989`, JCTA 2023), under standard Lean
axioms. Extremal $t = q + 1$ block-length classification and $2$-fold linearized Reed–Solomon codes
continue in `TwoFoldLRS.lean`, twisted linearized Reed–Solomon completions continue in
`TwistedLRS.lean`, and Section 7.2 (the general lifting construction and club example) continues in
`LiftingConstruction.lean`.

## Main declarations

* `multiLinearSet`, `multiLinearSetWeight`, `IsScatteredMultiLinearSet`,
  `AreEquivalentSystems.exists_mapEquiv_multiLinearSetWeight_eq`,
  `IsScatteredMultiLinearSet.of_areEquivalentSystems`,
  `isScatteredMultiLinearSet_iff_pairwiseDisjoint_and_scattered`,
  `ncard_multiLinearSet_le_sum`, `ncard_multiLinearSet_eq_sum_iff_pairwiseDisjoint`
  (Section 7.0: $F$-multi-linear sets, point multi-weights, and scattered multi-linear sets).
* `IsMSRD.isVecSumRankNondegenerate`, `iSup_span_eq_top_of_multiLinearSet_eq_univ`,
  `isSumRankSystem_of_forall_multiLinearSetWeight_eq`,
  `isOneWeight_iff_forall_multiLinearSetWeight_eq` (automatic sum-rank nondegeneracy of MSRD codes,
  constant-multi-weight system criterion, and eq. `eq:geometriconeweight2`).
* `isOneWeight_and_isMSRD_iff_isScatteredMultiLinearSet_and_univ`
  (Corollary `prop:multiplicitymsrd`),
  `isOneWeight_and_isMSRD_iff_ncard_multiLinearSet_eq`,
  `oneWeight_msrd_qSum_eq_and_finrank_le`, `oneWeight_msrd_blockCount_bounds`
  (Corollary `eq:scattered_oneweight`–`eq:boundt`).

## Source correspondence

* `main.tex` (Section 7 / `sec:non-hom`: eq.
  `eq:geometriconeweight2`, Corollary `prop:multiplicitymsrd`, and eqs. `eq:scattered_oneweight`
  and `eq:boundt`).

## Formalization Notes

* In `eq:boundt` (line 1248, $q + 1 \le t \le q^m + 1$), the lower bound $q + 1 \le t$ invokes
  the Blokhuis–Lavrauw scattered rank bound $n_i \le m$ (`eq:boundscatt`), which requires a
  proper field extension $2 \le m = [E : F]$ (whereas $m = 1$ is allowed elsewhere in the paper,
  e.g. Remark 4.5): for $m = 1$, $t = 1$, $\mathbf{n} = (2)$, the full space $C = F^2$ is a
  nondegenerate one-weight MSRD $[(2), 2, 1]_{q/q}$ code with $t = 1 < q + 1$. The exact
  characterization `eq:scattered_oneweight`, the upper bound $t \le q^m + 1$, and the congruence
  $t \equiv 1 \pmod q$ hold for all $m \ge 1$, while $q + 1 \le t$ is proved under $2 \le [E : F]$.
-/

@[expose] public section

namespace Papers.arxiv_2112_04989

open Function Matrix
open scoped LinearAlgebra.Projectivization

/-! ### 1. Multi-linear sets, multi-weights, and scatteredness (Section 7.0) -/

section MultiLinearSetDefs

/-- The $F$-multi-linear set $L_{\mathcal{U}} = \bigcup_{i=1}^t L_{\mathcal{U}_i} \subseteq
\mathrm{PG}(k - 1, E)$ associated with a tuple $\mathcal{U} = (\mathcal{U}_1, \dots, \mathcal{U}_t)$
of $F$-subspaces of $E^k$. -/
def multiLinearSet (E : Type*) [Field E] {F : Type*} [Field F] [Algebra F E] {t k : ℕ}
    (U : (i : Fin t) → Submodule F (Fin k → E)) : Set (ℙ E (Fin k → E)) :=
  ⋃ i : Fin t, Projectivization.linearSet E (U i)

/-- The multi-weight $w_{L_{\mathcal{U}}}(P) = \sum_{i=1}^t w_{L_{\mathcal{U}_i}}(P)$ of a
projective point $P \in \mathrm{PG}(k - 1, E)$ with respect to a tuple $\mathcal{U}$ of
$F$-subspaces of $E^k$. -/
noncomputable def multiLinearSetWeight (E : Type*) [Field E] {F : Type*} [Field F] [Algebra F E]
    {t k : ℕ} (U : (i : Fin t) → Submodule F (Fin k → E)) (P : ℙ E (Fin k → E)) : ℕ :=
  ∑ i : Fin t, Projectivization.linearSetWeight E (U i) P

/-- A tuple $\mathcal{U} = (\mathcal{U}_1, \dots, \mathcal{U}_t)$ of $F$-subspaces of $E^k$
defines a *scattered* $F$-multi-linear set over $E$ if every projective point
$P \in \mathrm{PG}(k - 1, E)$ satisfies $w_{L_{\mathcal{U}}}(P) \le 1$. -/
def IsScatteredMultiLinearSet (E : Type*) [Field E] {F : Type*} [Field F] [Algebra F E]
    {t k : ℕ} (U : (i : Fin t) → Submodule F (Fin k → E)) : Prop :=
  ∀ P : ℙ E (Fin k → E), multiLinearSetWeight E U P ≤ 1

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem multiLinearSet_def {t k : ℕ} (U : (i : Fin t) → Submodule F (Fin k → E)) :
    multiLinearSet E U = ⋃ i : Fin t, Projectivization.linearSet E (U i) := rfl

@[simp] theorem mem_multiLinearSet_iff {t k : ℕ} {U : (i : Fin t) → Submodule F (Fin k → E)}
    {P : ℙ E (Fin k → E)} :
    P ∈ multiLinearSet E U ↔ ∃ i : Fin t, P ∈ Projectivization.linearSet E (U i) :=
  Set.mem_iUnion

theorem multiLinearSetWeight_def {t k : ℕ} (U : (i : Fin t) → Submodule F (Fin k → E))
    (P : ℙ E (Fin k → E)) :
    multiLinearSetWeight E U P = ∑ i : Fin t, Projectivization.linearSetWeight E (U i) P := rfl

theorem isScatteredMultiLinearSet_def {t k : ℕ} (U : (i : Fin t) → Submodule F (Fin k → E)) :
    IsScatteredMultiLinearSet E U =
      (∀ P : ℙ E (Fin k → E), multiLinearSetWeight E U P ≤ 1) := rfl

@[simp] theorem isScatteredMultiLinearSet_iff {t k : ℕ}
    {U : (i : Fin t) → Submodule F (Fin k → E)} :
    IsScatteredMultiLinearSet E U ↔
      ∀ P : ℙ E (Fin k → E), multiLinearSetWeight E U P ≤ 1 := Iff.rfl

/-- A projective point has positive multi-weight in $\mathcal{U}$ if and only if it belongs to the
multi-linear set $L_{\mathcal{U}}$. -/
theorem multiLinearSetWeight_pos_iff_mem_multiLinearSet {t k : ℕ}
    (U : (i : Fin t) → Submodule F (Fin k → E)) [∀ i, Module.Finite F (U i)]
    (P : ℙ E (Fin k → E)) :
    0 < multiLinearSetWeight E U P ↔ P ∈ multiLinearSet E U := by
  rw [multiLinearSetWeight_def, Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _),
    mem_multiLinearSet_iff]
  simp only [Finset.mem_univ, true_and, Projectivization.linearSetWeight_pos_iff_mem_linearSet]

/-- A projective point has multi-weight zero in $\mathcal{U}$ if and only if it lies outside
$L_{\mathcal{U}}$. -/
theorem multiLinearSetWeight_eq_zero_iff_notMem {t k : ℕ}
    (U : (i : Fin t) → Submodule F (Fin k → E)) [∀ i, Module.Finite F (U i)]
    (P : ℙ E (Fin k → E)) :
    multiLinearSetWeight E U P = 0 ↔ P ∉ multiLinearSet E U := by
  rw [← multiLinearSetWeight_pos_iff_mem_multiLinearSet U P]; omega

/-- Equivalent systems induce projectively equivalent multi-weight functions and multi-linear
sets. -/
theorem AreEquivalentSystems.exists_mapEquiv_multiLinearSetWeight_eq {t k : ℕ}
    {U V : (i : Fin t) → Submodule F (Fin k → E)} (heq : AreEquivalentSystems F E U V) :
    ∃ φ : (Fin k → E) ≃ₗ[E] (Fin k → E),
      (∀ P : ℙ E (Fin k → E),
        multiLinearSetWeight E V (Projectivization.mapEquiv φ P) = multiLinearSetWeight E U P) ∧
      Projectivization.mapEquiv φ '' multiLinearSet E U = multiLinearSet E V := by
  obtain ⟨φ, a, σ, hφ⟩ := (areEquivalentSystems_def U V).mp heq
  have hcomp_wt : ∀ (i : Fin t) (P : ℙ E (Fin k → E)),
      Projectivization.linearSetWeight E (V (σ i)) (Projectivization.mapEquiv φ P) =
        Projectivization.linearSetWeight E (U i) P := fun i P ↦ by
    let sLin : (Fin k → E) ≃ₗ[E] (Fin k → E) :=
      { toFun := fun x ↦ (a i : E) • x, invFun := fun x ↦ ((a i)⁻¹ : Eˣ).1 • x
        left_inv := fun x ↦ by simp [smul_smul], right_inv := fun x ↦ by simp [smul_smul]
        map_add' := fun x y ↦ smul_add (a i : E) x y
        map_smul' := fun c x ↦ by simp [smul_comm c] }
    have hs_map : (V (σ i)).map (sLin.restrictScalars F).toLinearMap =
        (U i).map (φ.restrictScalars F).toLinearMap := (hφ i).symm
    have hmap_s : Projectivization.mapEquiv sLin (Projectivization.mapEquiv φ P) =
        Projectivization.mapEquiv φ P := by
      induction Projectivization.mapEquiv φ P using Projectivization.ind with | h v hv =>
      rw [Projectivization.mapEquiv_mk]
      exact (Projectivization.mk_eq_mk_iff E _ v _ hv).mpr ⟨a i, rfl⟩
    calc Projectivization.linearSetWeight E (V (σ i)) (Projectivization.mapEquiv φ P)
        = Projectivization.linearSetWeight E ((V (σ i)).map (sLin.restrictScalars F).toLinearMap)
            (Projectivization.mapEquiv sLin (Projectivization.mapEquiv φ P)) :=
          (Projectivization.linearSetWeight_map_linearEquiv sLin (V (σ i)) _).symm
      _ = Projectivization.linearSetWeight E ((U i).map (φ.restrictScalars F).toLinearMap)
            (Projectivization.mapEquiv φ P) := by rw [hs_map, hmap_s]
      _ = Projectivization.linearSetWeight E (U i) P :=
          Projectivization.linearSetWeight_map_linearEquiv φ (U i) P
  have hcomp_set : ∀ i : Fin t,
      Projectivization.mapEquiv φ '' Projectivization.linearSet E (U i) =
        Projectivization.linearSet E (V (σ i)) := fun i ↦ by
    rw [Projectivization.linearSet_map_linearEquiv φ (U i), hφ i]
    ext Q; simp only [Projectivization.mem_linearSet_iff, Submodule.mem_map,
      LinearMap.restrictScalars_apply, LinearMap.smul_apply, LinearMap.id_apply]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, hne, rfl⟩
      have hv0 : v ≠ 0 := fun h0 ↦ hne (by simp [h0])
      exact ⟨v, hv, hv0, (Projectivization.mk_eq_mk_iff E v _ hv0 hne).mpr ⟨(a i)⁻¹,
        by simp [Units.smul_def, smul_smul]⟩⟩
    · rintro ⟨v, hv, hv0, rfl⟩
      have hne : (a i : E) • v ≠ 0 := smul_ne_zero (a i).ne_zero hv0
      exact ⟨(a i : E) • v, ⟨v, hv, rfl⟩, hne,
        (Projectivization.mk_eq_mk_iff E _ v hne hv0).mpr ⟨a i, rfl⟩⟩
  refine ⟨φ, fun P ↦ ?_, ?_⟩
  · rw [multiLinearSetWeight_def, multiLinearSetWeight_def, ← Fintype.sum_equiv σ
      (fun i ↦ Projectivization.linearSetWeight E (V (σ i)) (Projectivization.mapEquiv φ P))
      (fun j ↦ Projectivization.linearSetWeight E (V j) (Projectivization.mapEquiv φ P))
      (fun _ ↦ rfl)]
    exact Finset.sum_congr rfl fun i _ ↦ hcomp_wt i P
  · rw [multiLinearSet_def, multiLinearSet_def, Set.image_iUnion]
    simp_rw [hcomp_set]
    ext Q; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩

/-- Scatteredness of $L_{\mathcal{U}}$ is invariant under system equivalence. -/
theorem IsScatteredMultiLinearSet.of_areEquivalentSystems {t k : ℕ}
    {U V : (i : Fin t) → Submodule F (Fin k → E)} (hU : IsScatteredMultiLinearSet E U)
    (heq : AreEquivalentSystems F E U V) : IsScatteredMultiLinearSet E V := by
  obtain ⟨φ, hwt, _⟩ := heq.exists_mapEquiv_multiLinearSetWeight_eq
  intro Q
  obtain ⟨P, rfl⟩ := (Projectivization.mapEquiv φ).surjective Q
  rw [hwt P]; exact hU P

/-- When each $\mathcal{U}_i$ is finite-dimensional over $F$, the multi-linear set $L_{\mathcal{U}}$
is scattered if and only if the component linear sets $L_{\mathcal{U}_i}$ are pairwise disjoint and
each $L_{\mathcal{U}_i}$ is scattered. -/
theorem isScatteredMultiLinearSet_iff_pairwiseDisjoint_and_scattered {t k : ℕ}
    (U : (i : Fin t) → Submodule F (Fin k → E)) [∀ i, Module.Finite F (U i)] :
    IsScatteredMultiLinearSet E U ↔
      Pairwise (Disjoint on fun i : Fin t ↦ Projectivization.linearSet E (U i)) ∧
        ∀ i : Fin t, Projectivization.IsScatteredLinearSet E (U i) := by
  constructor
  · intro hsc
    refine ⟨fun i j hij ↦ Set.disjoint_left.mpr fun P hPi hPj ↦ ?_, fun i P ↦ ?_⟩
    · have hwi := (Projectivization.linearSetWeight_pos_iff_mem_linearSet (U i) P).mpr hPi
      have hwj := (Projectivization.linearSetWeight_pos_iff_mem_linearSet (U j) P).mpr hPj
      have hpair : Projectivization.linearSetWeight E (U i) P +
          Projectivization.linearSetWeight E (U j) P ≤ multiLinearSetWeight E U P := by
        rw [multiLinearSetWeight_def,
          ← Finset.sum_pair (f := fun r ↦ Projectivization.linearSetWeight E (U r) P) hij]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hle1 := hsc P; omega
    · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (hsc P)
  · rintro ⟨hdisj, hsc⟩ P
    by_cases hmem : ∃ i : Fin t, P ∈ Projectivization.linearSet E (U i)
    · obtain ⟨i₀, hi₀⟩ := hmem
      rw [multiLinearSetWeight_def, Finset.sum_eq_single i₀]
      · exact hsc i₀ P
      · intro j _ hji
        exact (Projectivization.linearSetWeight_eq_zero_iff_notMem (U j) P).mpr
          (Set.disjoint_left.mp (hdisj hji.symm) hi₀)
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · push Not at hmem
      have h0 : multiLinearSetWeight E U P = 0 := by
        rw [multiLinearSetWeight_def]
        exact Finset.sum_eq_zero fun i _ ↦
          (Projectivization.linearSetWeight_eq_zero_iff_notMem (U i) P).mpr (hmem i)
      omega

private theorem ncard_iUnion_eq_sum_iff_pairwiseDisjoint {α : Type*} [Finite α] {t : ℕ}
    (S : Fin t → Set α) :
    (⋃ i : Fin t, S i).ncard ≤ ∑ i : Fin t, (S i).ncard ∧
      ((⋃ i : Fin t, S i).ncard = ∑ i : Fin t, (S i).ncard ↔
        Pairwise (Disjoint on S)) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let T : Fin t → Finset α := fun i ↦ (S i).toFinset
  have hu : (⋃ i : Fin t, S i).ncard = (Finset.univ.biUnion T).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [T]
  have hs : ∀ i : Fin t, (S i).ncard = (T i).card := fun i ↦ by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  rw [hu]; simp_rw [hs]
  refine ⟨Finset.card_biUnion_le, ⟨fun heq i j hij ↦ ?_, fun hdisj ↦ ?_⟩⟩
  · refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    let R : Finset (Fin t) := (Finset.univ.erase i).erase j
    have hbiU : Finset.univ.biUnion T = (T i ∪ T j) ∪ R.biUnion T := by
      ext y; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_erase, R]
      exact ⟨fun ⟨k, hk⟩ ↦ by
          by_cases hki : k = i; · exact Or.inl (Or.inl (hki ▸ hk))
          by_cases hkj : k = j; · exact Or.inl (Or.inr (hkj ▸ hk))
          exact Or.inr ⟨k, ⟨hkj, hki, trivial⟩, hk⟩,
        fun h ↦ by
          rcases h with (hy | hy) | ⟨k, _, hk⟩
          · exact ⟨i, hy⟩
          · exact ⟨j, hy⟩
          · exact ⟨k, hk⟩⟩
    have hinter_pos : 1 ≤ (T i ∩ T j).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr
        ⟨Set.mem_toFinset.mpr hxi, Set.mem_toFinset.mpr hxj⟩⟩
    have hunion_lt : (T i ∪ T j).card < (T i).card + (T j).card := by
      have := Finset.card_union_add_card_inter (T i) (T j); omega
    have hcard_lt : (Finset.univ.biUnion T).card < ∑ k : Fin t, (T k).card := by
      calc (Finset.univ.biUnion T).card
          ≤ (T i ∪ T j).card + (R.biUnion T).card := by rw [hbiU]; exact Finset.card_union_le _ _
        _ < (T i).card + (T j).card + ∑ k ∈ R, (T k).card :=
          Nat.add_lt_add_of_lt_of_le hunion_lt Finset.card_biUnion_le
        _ = ∑ k : Fin t, (T k).card := by
          have h1 := Finset.add_sum_erase Finset.univ (fun k ↦ (T k).card) (Finset.mem_univ i)
          have h2 := Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ (T k).card)
            (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
          change (T j).card + ∑ k ∈ R, (T k).card = _ at h2; omega
    omega
  · refine Finset.card_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
    exact Set.disjoint_left.mp (hdisj hij) (Set.mem_toFinset.mp hxi) (Set.mem_toFinset.mp hxj)

/-- Over a finite extension field $E$, the cardinality of $L_{\mathcal{U}}$ is at most the sum of
the cardinalities of its component linear sets $L_{\mathcal{U}_i}$. -/
theorem ncard_multiLinearSet_le_sum [Finite E] {t k : ℕ}
    (U : (i : Fin t) → Submodule F (Fin k → E)) :
    (multiLinearSet E U).ncard ≤
      ∑ i : Fin t, (Projectivization.linearSet E (U i)).ncard := by
  have _ : Finite (ℙ E (Fin k → E)) :=
    Finite.of_surjective (fun x : {v : Fin k → E // v ≠ 0} ↦ Projectivization.mk E x.1 x.2)
      fun P ↦ ⟨⟨P.rep, P.rep_ne_zero⟩, P.mk_rep⟩
  exact (ncard_iUnion_eq_sum_iff_pairwiseDisjoint
    (fun i : Fin t ↦ Projectivization.linearSet E (U i))).1

/-- Over a finite extension field $E$, $|L_{\mathcal{U}}| = \sum_{i=1}^t |L_{\mathcal{U}_i}|$ if
and only if the component linear sets $L_{\mathcal{U}_i}$ are pairwise disjoint. -/
theorem ncard_multiLinearSet_eq_sum_iff_pairwiseDisjoint [Finite E] {t k : ℕ}
    (U : (i : Fin t) → Submodule F (Fin k → E)) :
    (multiLinearSet E U).ncard = ∑ i : Fin t, (Projectivization.linearSet E (U i)).ncard ↔
      Pairwise (Disjoint on fun i : Fin t ↦ Projectivization.linearSet E (U i)) := by
  have _ : Finite (ℙ E (Fin k → E)) :=
    Finite.of_surjective (fun x : {v : Fin k → E // v ≠ 0} ↦ Projectivization.mk E x.1 x.2)
      fun P ↦ ⟨⟨P.rep, P.rep_ne_zero⟩, P.mk_rep⟩
  exact (ncard_iUnion_eq_sum_iff_pairwiseDisjoint
    (fun i : Fin t ↦ Projectivization.linearSet E (U i))).2

end MultiLinearSetDefs

/-! ### 2. Automatic nondegeneracy of MSRD codes and constant-multi-weight characterization -/

section GeometricOneWeight

private theorem exists_point_submodule_eq_of_finrank_add_one {E : Type*} [Field E]
    {H : Submodule E (Fin 2 → E)} (hH : Module.finrank E H + 1 = 2) :
    ∃ P : ℙ E (Fin 2 → E), P.submodule = H := by
  have hH1 : Module.finrank E H = 1 := by omega
  obtain ⟨v, hvH, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h : H = ⊥ ↦ by rw [h, finrank_bot] at hH1; omega)
  let P : ℙ E (Fin 2 → E) := Projectivization.mk E v hv0
  have hle : P.submodule ≤ H := by
    rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]; exact hvH
  have _ : Module.Finite E H := Module.finite_of_finrank_pos (by omega)
  exact ⟨P, Submodule.eq_of_le_of_finrank_eq hle (P.finrank_submodule.trans hH1.symm)⟩

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Every Maximum Sum-Rank Distance (MSRD) code is automatically sum-rank nondegenerate. -/
theorem IsMSRD.isVecSumRankNondegenerate {t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} (hMSRD : IsMSRD F C) :
    IsVecSumRankNondegenerate F C := by
  classical
  obtain ⟨hk1, hd_eq⟩ := (isMSRD_def C).mp hMSRD
  rw [isVecSumRankNondegenerate_iff_forall_blockAct_isFullLength]
  intro A
  set D := flatCode (C.map (sumRankBlockAct A).toLinearMap)
  rw [TauCeti.LinearCode.isFullLength_iff]
  intro p₀
  by_contra hzero; push Not at hzero
  let proj : ((Σ i : Fin t, Fin (n i)) → E) →ₗ[E] ({p : Σ i : Fin t, Fin (n i) // p ≠ p₀} → E) :=
    { toFun := fun y q ↦ y q.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective (proj.comp D.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx; refine Subtype.ext (funext fun p ↦ ?_)
    by_cases hp : p = p₀
    · subst hp; exact hzero x.1 x.2
    · exact congrFun hx ⟨p, hp⟩
  let D' : TauCeti.LinearCode E {p : Σ i : Fin t, Fin (n i) // p ≠ p₀} := D.map proj
  have hfinD' : Module.finrank E D' = Module.finrank E C := by
    have hrange : LinearMap.range (proj.comp D.subtype) = D' := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [← hrange, LinearMap.finrank_range_of_inj hinj, finrank_flatCode]
    exact (sumRankBlockAct A).finrank_map_eq C
  have hD'ne : D' ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfinD'; omega
  have hD'add : D'.toAddSubgroup ≠ ⊥ := fun h ↦ hD'ne (Submodule.toAddSubgroup_injective h)
  obtain ⟨z, hzD', hz0, hwt_z⟩ := Set.exists_hammingNorm_eq_hammingMinDist hD'add
  obtain ⟨y, hyD, rfl⟩ := Submodule.mem_map.mp hzD'
  have hham_eq : hammingNorm (proj y) = hammingNorm y :=
    Finset.card_bij (fun q _ ↦ q.1)
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun p hp ↦
        ⟨⟨p, fun h ↦ (Finset.mem_filter.mp hp).2 (h ▸ hzero y hyD)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
  obtain ⟨x, hxC, hx_eq⟩ := Submodule.mem_map.mp (mem_flatCode_iff.mp hyD)
  have hx0 : x ≠ 0 := fun h0 ↦ hz0 (by
    have hy0 : y = 0 := vecFlatEquiv.symm.injective (by rw [← hx_eq, h0, map_zero, map_zero])
    rw [hy0, map_zero])
  have hwt_x : vecSumRankWeight F x ≤ hammingNorm y := by
    calc vecSumRankWeight F x
        = vecSumRankWeight F (sumRankBlockAct A x) := by
          rw [vecSumRankWeight_def, vecSumRankWeight_def]
          exact Finset.sum_congr rfl fun i _ ↦ (vecRank_vecMul_gl (x i) (A i)).symm
      _ = vecSumRankWeight F (vecFlatEquiv.symm y) := congrArg (vecSumRankWeight F) hx_eq
      _ ≤ hammingNorm (vecFlatEquiv (vecFlatEquiv.symm y)) :=
          vecSumRankWeight_le_hammingNorm_vecFlatEquiv (vecFlatEquiv.symm y)
      _ = hammingNorm y := congrArg hammingNorm (vecFlatEquiv.apply_symm_apply y)
  have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hD'ne
  rw [hfinD', Fintype.card_subtype_compl, Fintype.card_sigma,
    show Fintype.card {x : Σ i : Fin t, Fin (n i) // x = p₀} = 1 from Fintype.card_unique,
    ← Submodule.coe_toAddSubgroup, ← hwt_z, hham_eq] at hsing
  simp only [Fintype.card_fin] at hsing
  have hp₀_pos : 1 ≤ ∑ i : Fin t, n i := by
    have hpos : 0 < Fintype.card (Σ i : Fin t, Fin (n i)) := Fintype.card_pos_iff.mpr ⟨p₀⟩
    rw [Fintype.card_sigma] at hpos; simp only [Fintype.card_fin] at hpos; omega
  have hmin := (vecCodeMinDist_le (F := F) hxC hx0).trans hwt_x
  omega

private theorem sum_finrank_inf_submodule_eq_multiLinearSetWeight {t : ℕ}
    (U : (i : Fin t) → Submodule F (Fin 2 → E)) (P : ℙ E (Fin 2 → E)) :
    ∑ i : Fin t, Module.finrank F ↥(U i ⊓ P.submodule.restrictScalars F) =
      multiLinearSetWeight E U P := by
  rw [multiLinearSetWeight_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Projectivization.linearSetWeight_def, inf_comm]

/-- If an $F$-multi-linear set $L_{\mathcal{U}}$ covers $\mathrm{PG}(1, E)$, then the $E$-span of
the subspaces $\mathcal{U}_i$ is all of $E^2$. -/
theorem iSup_span_eq_top_of_multiLinearSet_eq_univ {t : ℕ}
    {U : (i : Fin t) → Submodule F (Fin 2 → E)} (huniv : multiLinearSet E U = Set.univ) :
    (⨆ i : Fin t, Submodule.span E (U i : Set (Fin 2 → E))) = ⊤ := by
  let e₀ : Fin 2 → E := ![1, 0]
  let e₁ : Fin 2 → E := ![0, 1]
  have he₀ : e₀ ≠ 0 := fun h ↦
    one_ne_zero (by simpa [e₀] using congrFun h (0 : Fin 2) : (1 : E) = 0)
  have he₁ : e₁ ≠ 0 := fun h ↦
    one_ne_zero (by simpa [e₁] using congrFun h (1 : Fin 2) : (1 : E) = 0)
  have hmem : ∀ {v : Fin 2 → E} (hv : v ≠ 0),
      v ∈ ⨆ i : Fin t, Submodule.span E (U i : Set (Fin 2 → E)) := fun {v} hv ↦ by
    obtain ⟨i, hi⟩ := mem_multiLinearSet_iff.mp
      (huniv ▸ Set.mem_univ (Projectivization.mk E v hv))
    obtain ⟨c, hc0, hcv⟩ := (Projectivization.mk_mem_linearSet_iff hv).mp hi
    have h1 := Submodule.smul_mem (Submodule.span E (U i : Set (Fin 2 → E))) c⁻¹
      (Submodule.subset_span hcv)
    rw [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h1
    exact Submodule.mem_iSup_of_mem i h1
  rw [eq_top_iff]; intro w _
  have hw : w = w 0 • e₀ + w 1 • e₁ := by ext j; fin_cases j <;> simp [e₀, e₁]
  rw [hw]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem he₀))
    (Submodule.smul_mem _ _ (hmem he₁))

/-- If every point of $\mathrm{PG}(1, E)$ has constant multi-weight $M \ge 1$ in $\mathcal{U}$ and
$\dim_F(\mathcal{U}_i) = n_i$, then $\mathcal{U}$ is an $[\mathbf{n}, 2, (\sum_i n_i) - M]_{E/F}$
system with $2 M \le \sum_i n_i$. -/
theorem isSumRankSystem_of_forall_multiLinearSetWeight_eq [FiniteDimensional F E] {t : ℕ}
    {n : Fin t → ℕ} {U : (i : Fin t) → Submodule F (Fin 2 → E)}
    (hdim : ∀ i : Fin t, Module.finrank F (U i) = n i) {M : ℕ} (hM : 1 ≤ M)
    (hw : ∀ P : ℙ E (Fin 2 → E), multiLinearSetWeight E U P = M) :
    2 * M ≤ ∑ i : Fin t, n i ∧
      IsSumRankSystem F E n 2 ((∑ i : Fin t, n i) - M) U := by
  have _ : FiniteDimensional F (Fin 2 → E) := Module.Finite.trans E (Fin 2 → E)
  let e₀ : Fin 2 → E := ![1, 0]
  let e₁ : Fin 2 → E := ![0, 1]
  have he₀ : e₀ ≠ 0 := fun h ↦
    one_ne_zero (by simpa [e₀] using congrFun h (0 : Fin 2) : (1 : E) = 0)
  have he₁ : e₁ ≠ 0 := fun h ↦
    one_ne_zero (by simpa [e₁] using congrFun h (1 : Fin 2) : (1 : E) = 0)
  let P₀ : ℙ E (Fin 2 → E) := Projectivization.mk E e₀ he₀
  let P₁ : ℙ E (Fin 2 → E) := Projectivization.mk E e₁ he₁
  have h2M : 2 * M ≤ ∑ i : Fin t, n i := by
    have hdisj_P : P₀.submodule ⊓ P₁.submodule = ⊥ := by
      rw [eq_bot_iff]; intro v hv
      obtain ⟨hv₀, hv₁⟩ := Submodule.mem_inf.mp hv
      rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hv₀ hv₁
      obtain ⟨c₀, rfl⟩ := hv₀; obtain ⟨c₁, hc⟩ := hv₁
      have h0 : c₀ = 0 := by simpa [e₀, e₁] using (congrFun hc (0 : Fin 2)).symm
      simp [h0]
    have hle_i : ∀ i : Fin t, Projectivization.linearSetWeight E (U i) P₀ +
        Projectivization.linearSetWeight E (U i) P₁ ≤ n i := fun i ↦ by
      rw [Projectivization.linearSetWeight_def, Projectivization.linearSetWeight_def]
      set A := (P₀.submodule.restrictScalars F) ⊓ U i
      set B := (P₁.submodule.restrictScalars F) ⊓ U i
      have hAB_bot : A ⊓ B = ⊥ := by
        rw [eq_bot_iff]; intro v ⟨hvA, hvB⟩
        have hv : v ∈ P₀.submodule ⊓ P₁.submodule := ⟨hvA.1, hvB.1⟩
        rwa [hdisj_P] at hv
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A B
      rw [hAB_bot, finrank_bot, add_zero] at hgrass
      have hsup : Module.finrank F ↥(A ⊔ B) ≤ n i :=
        (Submodule.finrank_mono (sup_le inf_le_right inf_le_right)).trans_eq (hdim i)
      omega
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle_i i
    rw [Finset.sum_add_distrib, ← multiLinearSetWeight_def, ← multiLinearSetWeight_def,
      hw P₀, hw P₁] at hsum
    omega
  have huniv : multiLinearSet E U = Set.univ := by
    ext P; simp only [Set.mem_univ, iff_true, ← multiLinearSetWeight_pos_iff_mem_multiLinearSet]
    rw [hw P]; omega
  refine ⟨h2M, by omega, hdim, iSup_span_eq_top_of_multiLinearSet_eq_univ huniv, ?_, ?_⟩
  · refine ⟨P₀.submodule, by rw [P₀.finrank_submodule], ?_⟩
    rw [sum_finrank_inf_submodule_eq_multiLinearSetWeight, hw P₀]; omega
  · intro H hH
    obtain ⟨P, rfl⟩ := exists_point_submodule_eq_of_finrank_add_one hH
    rw [sum_finrank_inf_submodule_eq_multiLinearSetWeight, hw P]; omega

/-- For any sum-rank nondegenerate $[\mathbf{n}, 2, d]_{E/F}$ code $C$ with generator matrix $G$
and any system $\mathcal{U}$ equivalent to $\Psi(G)$, $C$ is one-weight of weight $d$ if and only
if $w_{L_{\mathcal{U}}}(P) = (\sum_{i=1}^t n_i) - d$ for every $P \in \mathrm{PG}(1, E)$. -/
theorem isOneWeight_iff_forall_multiLinearSetWeight_eq {t d : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} (hnd : IsVecSumRankNondegenerate F C)
    (hk : Module.finrank E C = 2) (hd : vecCodeMinDist F C = d)
    (G : (i : Fin t) → Matrix (Fin 2) (Fin (n i)) E)
    (hG : (flatCode C).IsGeneratorMatrix (blockMatrix G))
    {U : (i : Fin t) → Submodule F (Fin 2 → E)}
    (heq : AreEquivalentSystems F E (systemOfGeneratorMatrix F G) U) :
    IsOneWeight F C d ↔
      ∀ P : ℙ E (Fin 2 → E), multiLinearSetWeight E U P = (∑ i : Fin t, n i) - d := by
  obtain ⟨φ, hwt_φ, _⟩ := heq.exists_mapEquiv_multiLinearSetWeight_eq
  set U₀ := systemOfGeneratorMatrix F G
  have hU₀_sys : IsSumRankSystem F E n 2 d U₀ :=
    hd ▸ isSumRankSystem_systemOfGeneratorMatrix hnd hk (by omega) G hG
  obtain ⟨_, hdim₀, _, _, _⟩ := (isSumRankSystem_def U₀).mp hU₀_sys
  have hle_N : ∀ P : ℙ E (Fin 2 → E), multiLinearSetWeight E U₀ P ≤ ∑ i : Fin t, n i := fun P ↦ by
    rw [multiLinearSetWeight_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have _ : Module.Finite F (U₀ i) := Module.Finite.span_of_finite F (Set.finite_range _)
    exact (Projectivization.linearSetWeight_le_finrank_submodule (U₀ i) P).trans_eq (hdim₀ i)
  have hCne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hk; omega
  obtain ⟨c₀, hc₀C, hc₀0, hwt₀⟩ := exists_vecSumRankWeight_eq_vecCodeMinDist (F := F) hCne
  have hd_le_N : d ≤ ∑ i : Fin t, n i := by rw [← hd, ← hwt₀]; exact vecSumRankWeight_le_sum c₀
  have hinjG := vecMulLinear_injective_of_isGeneratorMatrix hk hG
  have htrans : (∀ P : ℙ E (Fin 2 → E), multiLinearSetWeight E U₀ P = (∑ i : Fin t, n i) - d) ↔
      (∀ Q : ℙ E (Fin 2 → E), multiLinearSetWeight E U Q = (∑ i : Fin t, n i) - d) :=
    ⟨fun h Q ↦ by
      obtain ⟨P, rfl⟩ := (Projectivization.mapEquiv φ).surjective Q
      rw [hwt_φ P, h P],
     fun h P ↦ by rw [← hwt_φ P, h _]⟩
  have horth_wt : ∀ (v : Fin 2 → E) (P : ℙ E (Fin 2 → E)),
      TauCeti.orthHyperplane v = P.submodule →
      (∑ i : Fin t, Module.finrank F
        ↥(genBlockSubspace F (G i) ⊓ (TauCeti.orthHyperplane v).restrictScalars F)) =
        multiLinearSetWeight E U₀ P := fun v P hvP ↦ by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (sum_finrank_inf_submodule_eq_multiLinearSetWeight U₀ P)
    have hi : genBlockSubspace F (G i) = U₀ i := (systemOfGeneratorMatrix_apply G i).symm
    rw [hi, hvP]
  rw [← htrans, isOneWeight_def]
  constructor
  · intro h1w P
    obtain ⟨v, hv0, hvP⟩ :=
      TauCeti.exists_orthHyperplane_eq (show Module.finrank E P.submodule + 1 = 2 by
        rw [P.finrank_submodule])
    let c : VecSumRank E n := vecFlatEquiv.symm (v ᵥ* blockMatrix G)
    have hcC : c ∈ C := by
      rw [← mem_flatCode_iff, ← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG]
      exact Matrix.mem_generatedBy_iff.mpr ⟨v, rfl⟩
    have hc0 : c ≠ 0 := fun h0 ↦ hv0 <| hinjG <| by
      have h1 := congrArg vecFlatEquiv h0
      rw [LinearEquiv.apply_symm_apply, map_zero] at h1
      simpa [Matrix.vecMulLinear_apply] using h1
    have hwc := h1w c hcC hc0
    have hw_eq := vecSumRankWeight_mulVec_eq_sub_sum_finrank hnd G hG v
    change vecSumRankWeight F c = _ at hw_eq
    rw [hwc, horth_wt v P hvP] at hw_eq
    have hle := hle_N P; omega
  · intro hall c hcC hc0
    have hc_gen : vecFlatEquiv c ∈ (blockMatrix G).generatedBy := by
      rw [(TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG]
      exact mem_flatCode_iff.mpr (by simpa using hcC)
    obtain ⟨v, hv_eq⟩ := Matrix.mem_generatedBy_iff.mp hc_gen
    have hv0 : v ≠ 0 := fun h0 ↦ hc0 <| vecFlatEquiv.injective <| by
      rw [map_zero, ← hv_eq, h0, Matrix.zero_vecMul]
    obtain ⟨P, hP⟩ := exists_point_submodule_eq_of_finrank_add_one
      (TauCeti.finrank_orthHyperplane_add_one hv0)
    have hw_eq := vecSumRankWeight_mulVec_eq_sub_sum_finrank hnd G hG v
    have hc_symm : vecFlatEquiv.symm (v ᵥ* blockMatrix G) = c := by
      rw [hv_eq, LinearEquiv.symm_apply_apply]
    rw [hc_symm, horth_wt v P hP.symm, hall P] at hw_eq; omega

end GeometricOneWeight

/-! ### 3. Two-dimensional one-weight MSRD codes and block-count bounds (Section 7.1) -/

section OneWeightMSRD

/-- For an $[\mathbf{n}, 2, d]_{E/F}$ system $\mathcal{U}$ and any code $C \in \Phi([\mathcal{U}])$,
$C$ is a one-weight MSRD code if and only if $L_{\mathcal{U}}$ is a scattered $F$-multi-linear set
and $L_{\mathcal{U}} = \mathrm{PG}(1, E)$. -/
theorem isOneWeight_and_isMSRD_iff_isScatteredMultiLinearSet_and_univ {F E : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] {t d : ℕ} {n : Fin t → ℕ}
    {U : (i : Fin t) → Submodule F (Fin 2 → E)} (hU : IsSumRankSystem F E n 2 d U)
    (b : (i : Fin t) → Module.Basis (Fin (n i)) F (U i))
    {C : Submodule E (VecSumRank E n)} (hC : AreSumRankEquivalent F (codeOfSystemBasis U b) C) :
    (IsOneWeight F C d ∧ IsMSRD F C) ↔
      (IsScatteredMultiLinearSet E U ∧ multiLinearSet E U = Set.univ) := by
  have _ : FiniteDimensional F (Fin 2 → E) := Module.Finite.trans E (Fin 2 → E)
  obtain ⟨hG₀, hfin₀, hnd₀, hmin₀, hsys₀⟩ := codeOfSystemBasis_spec hU b
  set C₀ := codeOfSystemBasis U b
  set G₀ := genMatOfSystemBasis U b
  have h1w_equiv : IsOneWeight F C d ↔ IsOneWeight F C₀ d := by
    obtain ⟨f, hf_wt, rfl⟩ := (areSumRankEquivalent_def C₀ C).mp hC
    rw [isOneWeight_def, isOneWeight_def]
    exact ⟨fun h c hc hc0 ↦ hf_wt c ▸ h (f c) (Submodule.mem_map_of_mem hc)
        (fun h0 ↦ hc0 (f.injective (h0.trans (map_zero f).symm))),
      fun h y hy hy0 ↦ by
        obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hy
        exact (hf_wt c).symm ▸ h c hc (fun h0 ↦ hy0 (by simp [h0]))⟩
  have hmsrd_equiv : IsMSRD F C ↔ IsMSRD F C₀ := by
    have hfin_eq := hC.finrank_eq
    have hmin_eq : vecCodeMinDist F C = vecCodeMinDist F C₀ := by
      obtain ⟨f, hf_wt, rfl⟩ := (areSumRankEquivalent_def C₀ C).mp hC
      rw [vecCodeMinDist_def, vecCodeMinDist_def]; congr 1; ext w
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨y, hy, hy0, hfw⟩ ↦ by
          obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hy
          exact ⟨c, hc, fun h0 ↦ hy0 (by simp [h0]), (hf_wt c).symm.trans hfw⟩,
        fun ⟨c, hc, hc0, hw⟩ ↦
          ⟨f c, Submodule.mem_map_of_mem hc,
            fun h0 ↦ hc0 (f.injective (h0.trans (map_zero f).symm)),
            (hf_wt c).trans hw⟩⟩
    rw [isMSRD_def, isMSRD_def, hfin_eq, hmin_eq]
  rw [h1w_equiv, hmsrd_equiv]
  have heq₀ : AreEquivalentSystems F E (systemOfGeneratorMatrix F G₀) U := by
    rw [hsys₀]; exact AreEquivalentSystems.refl U
  have hgeom := isOneWeight_iff_forall_multiLinearSetWeight_eq hnd₀ hfin₀ hmin₀ G₀ hG₀ heq₀
  obtain ⟨_, _, _, ⟨H₀, hH₀, hd₀⟩, _⟩ := (isSumRankSystem_def U).mp hU
  obtain ⟨P₀, rfl⟩ := exists_point_submodule_eq_of_finrank_add_one hH₀
  rw [sum_finrank_inf_submodule_eq_multiLinearSetWeight] at hd₀
  have hN_ge_2 : 2 ≤ ∑ i : Fin t, n i := by
    have hle := Submodule.finrank_le (flatCode C₀)
    rw [finrank_flatCode, hfin₀, Module.finrank_fintype_fun_eq_card, Fintype.card_sigma] at hle
    simpa only [Fintype.card_fin] using hle
  rw [hgeom, isMSRD_def, hfin₀, hmin₀]
  constructor
  · rintro ⟨hw_all, _, hd_eq⟩
    have hN_sub : (∑ i : Fin t, n i) - d = 1 := by omega
    refine ⟨fun P ↦ by rw [hw_all P, hN_sub], ?_⟩
    ext P; simp only [Set.mem_univ, iff_true, ← multiLinearSetWeight_pos_iff_mem_multiLinearSet]
    rw [hw_all P, hN_sub]; exact zero_lt_one
  · rintro ⟨hsc, huniv⟩
    have hw1 : ∀ P : ℙ E (Fin 2 → E), multiLinearSetWeight E U P = 1 := fun P ↦ by
      have hpos := (multiLinearSetWeight_pos_iff_mem_multiLinearSet U P).mpr
        (huniv ▸ Set.mem_univ P)
      have hle1 := hsc P; omega
    have hd_eq : d = (∑ i : Fin t, n i) - 2 + 1 := by have := hw1 P₀; omega
    exact ⟨fun P ↦ by rw [hw1 P]; omega, ⟨by omega, hd_eq⟩⟩

/-- Over finite fields $E / F$ ($q = |F|$, $m = [E : F]$), for an $[\mathbf{n}, 2, d]_{E/F}$ system
$\mathcal{U}$ and any code $C \in \Phi([\mathcal{U}])$, $C$ is a one-weight MSRD code if and only
if $q^m + 1 = |L_{\mathcal{U}}| = \sum_{i=1}^t (q^{n_i} - 1) / (q - 1)$. -/
theorem isOneWeight_and_isMSRD_iff_ncard_multiLinearSet_eq {F E : Type*}
    [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E] {t d : ℕ} {n : Fin t → ℕ}
    {U : (i : Fin t) → Submodule F (Fin 2 → E)} (hU : IsSumRankSystem F E n 2 d U)
    (b : (i : Fin t) → Module.Basis (Fin (n i)) F (U i))
    {C : Submodule E (VecSumRank E n)} (hC : AreSumRankEquivalent F (codeOfSystemBasis U b) C) :
    let q := Fintype.card F
    let m := Module.finrank F E
    (IsOneWeight F C d ∧ IsMSRD F C) ↔
      (q ^ m + 1 = (multiLinearSet E U).ncard ∧
        (multiLinearSet E U).ncard = ∑ i : Fin t, (q ^ n i - 1) / (q - 1)) := by
  dsimp only
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F (Fin 2 → E) := Module.Finite.trans E (Fin 2 → E)
  have _ : Finite (ℙ E (Fin 2 → E)) :=
    Finite.of_surjective (fun x : {v : Fin 2 → E // v ≠ 0} ↦ Projectivization.mk E x.1 x.2)
      fun P ↦ ⟨⟨P.rep, P.rep_ne_zero⟩, P.mk_rep⟩
  set q := Fintype.card F
  set m := Module.finrank F E
  obtain ⟨_, hdim, _, _, _⟩ := (isSumRankSystem_def U).mp hU
  have huniv_card : (Set.univ : Set (ℙ E (Fin 2 → E))).ncard = q ^ m + 1 := by
    rw [Projectivization.ncard_univ_eq_qSum, Module.finrank_fin_fun,
      Module.natCard_eq_pow_finrank (K := F) (V := E), Nat.card_eq_fintype_card,
      Projectivization.qSum_succ, Projectivization.qSum_one, pow_one, add_comm]
  rw [isOneWeight_and_isMSRD_iff_isScatteredMultiLinearSet_and_univ hU b hC]
  have hcomp_le : ∀ i : Fin t,
      (Projectivization.linearSet E (U i)).ncard ≤ (q ^ n i - 1) / (q - 1) := fun i ↦
    hdim i ▸ linearSet_card_le_div (U i)
  have hcomp_iff : ∀ i : Fin t, Projectivization.IsScatteredLinearSet E (U i) ↔
      (Projectivization.linearSet E (U i)).ncard = (q ^ n i - 1) / (q - 1) := fun i ↦
    hdim i ▸ linearSet_scattered_iff_card_eq_div (U i)
  constructor
  · rintro ⟨hsc, huniv⟩
    obtain ⟨hdisj, hsc_i⟩ :=
      (isScatteredMultiLinearSet_iff_pairwiseDisjoint_and_scattered U).mp hsc
    refine ⟨by rw [huniv, huniv_card], ?_⟩
    rw [(ncard_multiLinearSet_eq_sum_iff_pairwiseDisjoint U).mpr hdisj]
    exact Finset.sum_congr rfl fun i _ ↦ (hcomp_iff i).mp (hsc_i i)
  · rintro ⟨hcard1, hcard2⟩
    have hsum_le : ∑ i : Fin t, (Projectivization.linearSet E (U i)).ncard ≤
        ∑ i : Fin t, (q ^ n i - 1) / (q - 1) := Finset.sum_le_sum fun i _ ↦ hcomp_le i
    have heq_union : (multiLinearSet E U).ncard =
        ∑ i : Fin t, (Projectivization.linearSet E (U i)).ncard :=
      le_antisymm (ncard_multiLinearSet_le_sum U) (hcard2 ▸ hsum_le)
    have hall_eq : ∀ i ∈ Finset.univ,
        (Projectivization.linearSet E (U i)).ncard = (q ^ n i - 1) / (q - 1) :=
      (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hcomp_le i).mp (heq_union.symm.trans hcard2)
    have hsc : IsScatteredMultiLinearSet E U :=
      (isScatteredMultiLinearSet_iff_pairwiseDisjoint_and_scattered U).mpr
        ⟨(ncard_multiLinearSet_eq_sum_iff_pairwiseDisjoint U).mp heq_union,
          fun i ↦ (hcomp_iff i).mpr (hall_eq i (Finset.mem_univ i))⟩
    have huniv : multiLinearSet E U = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
        (by rw [huniv_card, hcard1]) (Set.toFinite _)
    exact ⟨hsc, huniv⟩

/-- Every $2$-dimensional one-weight MSRD code $C$ with positive block lengths $n_i \ge 1$ over
finite fields $E / F$ ($q = |F|$, $m = [E : F]$) satisfies
$q^m + 1 = \sum_{i=1}^t \mathrm{qSum}(q, n_i)$, and when $2 \le m$, every block length satisfies
$n_i \le m$. -/
theorem oneWeight_msrd_qSum_eq_and_finrank_le {F E : Type*}
    [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E] {t : ℕ} {n : Fin t → ℕ}
    (hn : ∀ i : Fin t, 1 ≤ n i) {C : Submodule E (VecSumRank E n)}
    (hk : Module.finrank E C = 2) (h1w : IsOneWeight F C (vecCodeMinDist F C))
    (hMSRD : IsMSRD F C) :
    Fintype.card F ^ Module.finrank F E + 1 =
        ∑ i : Fin t, Projectivization.qSum (Fintype.card F) (n i) ∧
      (2 ≤ Module.finrank F E → ∀ i : Fin t, n i ≤ Module.finrank F E) := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F (Fin 2 → E) := Module.Finite.trans E (Fin 2 → E)
  have hnd := hMSRD.isVecSumRankNondegenerate
  let G := chooseBlockGenMatrix hk
  have hG := chooseBlockGenMatrix_spec hk
  set U := systemOfGeneratorMatrix F G
  have hU : IsSumRankSystem F E n 2 (vecCodeMinDist F C) U :=
    isSumRankSystem_systemOfGeneratorMatrix hnd hk (by omega) G hG
  let b := chooseSystemBases ((isSumRankSystem_def U).mp hU).2.1
  obtain ⟨hG₀, _, hnd₀, _, hsys₀⟩ := codeOfSystemBasis_spec hU b
  have heqC : AreSumRankEquivalent F (codeOfSystemBasis U b) C :=
    (areSumRankEquivalent_iff_areEquivalentSystems hn hnd₀ hnd hk hG₀ hG).mpr
      (by rw [hsys₀]; exact AreEquivalentSystems.refl U)
  obtain ⟨hcard1, hcard2⟩ :=
    (isOneWeight_and_isMSRD_iff_ncard_multiLinearSet_eq hU b heqC).mp ⟨h1w, hMSRD⟩
  obtain ⟨hsc, _⟩ :=
    (isOneWeight_and_isMSRD_iff_isScatteredMultiLinearSet_and_univ hU b heqC).mp ⟨h1w, hMSRD⟩
  refine ⟨by
    rw [hcard1, hcard2]
    exact Finset.sum_congr rfl fun i _ ↦ pow_sub_one_div_eq_qSum Fintype.one_lt_card (n i),
    fun hm2 i ↦ ?_⟩
  obtain ⟨_, hsc_i⟩ := (isScatteredMultiLinearSet_iff_pairwiseDisjoint_and_scattered U).mp hsc
  rw [← ((isSumRankSystem_def U).mp hU).2.1 i]
  exact (hsc_i i).finrank_le_of_finrank_eq_two (Module.finrank_fin_fun E) hm2

/-- For a $2$-dimensional one-weight MSRD code $C$ with positive block lengths $n_i \ge 1$ over
finite fields $E / F$ ($q = |F|$, $m = [E : F]$), we always have $t \le q^m + 1$ and
$t \equiv 1 \pmod q$; moreover, when $2 \le [E : F]$, $q + 1 \le t$. -/
theorem oneWeight_msrd_blockCount_bounds {F E : Type*}
    [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E] {t : ℕ} {n : Fin t → ℕ}
    (hn : ∀ i : Fin t, 1 ≤ n i) {C : Submodule E (VecSumRank E n)}
    (hk : Module.finrank E C = 2) (h1w : IsOneWeight F C (vecCodeMinDist F C))
    (hMSRD : IsMSRD F C) :
    let q := Fintype.card F
    let m := Module.finrank F E
    t ≤ q ^ m + 1 ∧ t % q = 1 ∧ (2 ≤ m → q + 1 ≤ t) := by
  dsimp only
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  set q := Fintype.card F
  set m := Module.finrank F E
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hm_pos : 1 ≤ m := Module.finrank_pos
  obtain ⟨hsum_eq, hni_le_m⟩ := oneWeight_msrd_qSum_eq_and_finrank_le hn hk h1w hMSRD
  have ht_le : t ≤ q ^ m + 1 := by
    calc t = ∑ _i : Fin t, 1 := by simp
      _ ≤ ∑ i : Fin t, Projectivization.qSum q (n i) :=
        Finset.sum_le_sum fun i _ ↦ Projectivization.qSum_pos (by omega) (hn i)
      _ = q ^ m + 1 := hsum_eq.symm
  have ht_mod : t % q = 1 := by
    have hmod_term : ∀ i : Fin t, Projectivization.qSum q (n i) % q = 1 := fun i ↦ by
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hn i; omega : n i ≠ 0)
      rw [hk', Projectivization.qSum_succ_eq_mul_add_one, Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt hq]
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hqm_mod : (q ^ m + 1) % q = 1 := by
      rw [hm', pow_succ', Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hq]
    have hsum_mod : (∑ i : Fin t, Projectivization.qSum q (n i)) % q = t % q := by
      rw [Finset.sum_nat_mod]; simp_rw [hmod_term]; simp
    rw [← hsum_mod, ← hsum_eq, hqm_mod]
  refine ⟨ht_le, ht_mod, fun hm2 ↦ ?_⟩
  have hsum_le_tm : q ^ m + 1 ≤ t * Projectivization.qSum q m := by
    rw [hsum_eq]
    calc ∑ i : Fin t, Projectivization.qSum q (n i)
        ≤ ∑ _i : Fin t, Projectivization.qSum q m := Finset.sum_le_sum fun i _ ↦
          (Projectivization.qSum_strictMono (by omega)).monotone (hni_le_m hm2 i)
      _ = t * Projectivization.qSum q m := by simp
  have ht_ge_q : q ≤ t := by
    by_contra hlt; push Not at hlt
    have hmul := Nat.mul_le_mul_left (q - 1) hsum_le_tm
    rw [← mul_assoc, mul_comm (q - 1) t, mul_assoc,
      Projectivization.mul_sub_one_qSum q m (by omega)] at hmul
    have hle_qm1 : t * (q ^ m - 1) ≤ (q - 1) * (q ^ m - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hcancel := Nat.le_of_mul_le_mul_left (hmul.trans hle_qm1) (show 0 < q - 1 by omega)
    have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
    omega
  have ht_ne_q : t ≠ q := fun heq ↦ by rw [heq, Nat.mod_self] at ht_mod; omega
  omega

end OneWeightMSRD

end Papers.arxiv_2112_04989
