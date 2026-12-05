module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Walsh, "A New Matroid Lift
   Construction and an Application to Group-Labeled Graphs", arXiv:2104.08257,
   https://arxiv.org/abs/2104.08257, DOI: https://doi.org/10.37236/10372. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_08257.LiftConstruction
public import PaperLib.Combinatorics.Matroid.Derived
public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.Graph.CycleMatroid

/-!
# Matroid Lift Examples, Converse Conjectures, and the Dual Projection Construction

This module formalizes Sections 1 (dual preliminaries), 6 ("Examples"), 7 ("The Converse"), and
8 ("The Dual Construction") of Zach Walsh, *A New Matroid Lift Construction and an Application to
Group-Labeled Graphs* (`arXiv:2104.08257`), under standard Lean axioms:

1. **Examples of Circuit-Closure Matroids (`Examples`)**:
   * The rank-`min 2 |𝒞(M)|` uniform matroid `unifTwoCircuitMatroid M` on `{C | M.IsCircuit C}`
     satisfies `SatisfiesCircuitClosure M N`.
   * **Proposition `rank-3`**: for every finite matroid `M` of corank `M.E.ncard - M.rank ≥ 3`,
     `rankThreeCircuitMatroid M` is a rank-`3` matroid on `{C | M.IsCircuit C}` (with finiteness
     witnessed by `circuits_finite`) satisfying `SatisfiesCircuitClosure M N`.
   * **Proposition `binary` & $U_{1,n}$**: for any finite linear representation `v` of
     `M = vectorMatroid 𝔽 v E` over a field `𝔽`, the Longyear / Oxley–Wang derived matroid
     `derivedMatroid 𝔽 v E` satisfies `SatisfiesCircuitClosure M N` and lifts `M` to the free
     matroid `Matroid.freeOn E`; for `unif 1 n` ($U_{1,n}$), the circuit-indexed graphic cycle
     matroid `unifOneCycleMatroidCompleteGraph n` of $K_n$ satisfies `SatisfiesCircuitClosure`
     and lifts `unif 1 n` to `Matroid.freeOn (unif 1 n).E`.
   * **Theorem `representable`**: for every finite matroid `M` representable over a field `𝔽` and
     every `1 ≤ k ≤ M✶.rank`, truncating the derived matroid yields a rank-`k` matroid `N` on
     `{C | M.IsCircuit C}` satisfying `SatisfiesCircuitClosure M N`.
2. **Converse Conjectures and Low-Rank Cases (`Converse`)**:
   * `LiftConstructionConverseConjecture` (Conjectures `converse` and `converse2`): every finite
     lift `K` of a finite matroid `M` arises up to isomorphism as `liftMatroid M N hN`.
   * Unconditional proofs of the converse when `M.rank = 0`
     (`liftConstructionConverse_of_rank_eq_zero`) and when `M.E.ncard - M.rank ≤ 2`
     (`liftConstructionConverse_of_corank_le_two`).
   * `CandidateLiftMatroidConjecture` (Conjecture `matroid`): candidate independent-set
     construction of `N` from a lift `K` of `M`.
3. **Crapo's Theorem and the Dual Projection Construction (`DualConstruction`)**:
   * `crapo_theorem` (`Theorem crapo`): Crapo's 1965 elementary projection theorem from linear
     subclasses of hyperplanes.
   * `IsPerfectHyperplaneSet`, `isPerfectHyperplaneSet_iff_compl_isPerfectCircuitSet_dual`,
     `SatisfiesHyperplaneClosure`, `dualProjectionMatroid` ($K_N$), and the rank-`N.rank`
     projection theorems `dual_construction` (`Theorem dual construction`) and `dual_main`
     (`Theorem dual main`).
   * `CandidateProjectionMatroidConjecture` (Conjecture `dual matroid`).
-/

public section

open Set Matroid

namespace Papers.arxiv_2104_08257

section Examples

variable {α : Type*}

private lemma exists_subset_ncard_eq_of_finite {β : Type*} {S : Set β} (hS : S.Finite)
    {k : ℕ} (hk : k ≤ S.ncard) : ∃ T ⊆ S, T.ncard = k := by
  have hk_enc : (k : ℕ∞) ≤ S.encard := hS.cast_ncard_eq ▸ Nat.cast_le.mpr hk
  obtain ⟨T, hTS, hTcard⟩ := exists_subset_encard_eq hk_enc
  refine ⟨T, hTS, ?_⟩
  rw [ncard_def, hTcard, ENat.toNat_natCast]

/-- The rank-`min 2 |𝒞(M)|` uniform matroid on `{C | M.IsCircuit C}`. -/
@[expose]
def unifTwoCircuitMatroid (M : Matroid α) : Matroid (Set α) :=
  unifOn {C | M.IsCircuit C} 2

/-- Ground set of `unifTwoCircuitMatroid M`. -/
@[simp, grind =]
lemma unifTwoCircuitMatroid_ground (M : Matroid α) :
    (unifTwoCircuitMatroid M).E = {C | M.IsCircuit C} := rfl

/-- Rank formula for `unifTwoCircuitMatroid M` when `M` is finite. -/
theorem unifTwoCircuitMatroid_rank_eq (M : Matroid α) [M.Finite] :
    (unifTwoCircuitMatroid M).rank = min 2 {C | M.IsCircuit C}.ncard := by
  have hfin : ({C | M.IsCircuit C} : Set (Set α)).Finite :=
    M.ground_finite.powerset.subset fun _ hC ↦ hC.subset_ground
  rw [← rk_ground, unifTwoCircuitMatroid_ground, unifTwoCircuitMatroid,
    unifOn_rk_eq hfin 2 _, inter_self, min_comm]

/-- For every matroid `M`, `unifTwoCircuitMatroid M` satisfies `SatisfiesCircuitClosure M N`. -/
theorem unifTwoCircuitMatroid_satisfiesCircuitClosure (M : Matroid α) :
    SatisfiesCircuitClosure M (unifTwoCircuitMatroid M) := by
  let N := unifTwoCircuitMatroid M
  refine ⟨rfl, fun 𝒞' h𝒞' C' hC' hsub ↦ ?_⟩
  have h𝒞'_E : 𝒞' ⊆ N.E := fun C hC ↦ h𝒞'.isCircuit hC
  have hC'E : C' ∈ N.E := hC'
  by_cases hC'mem : C' ∈ 𝒞'
  · exact N.mem_closure_of_mem' hC'mem hC'E
  · have hge2 : 2 ≤ 𝒞'.ncard := by
      by_contra hlt2
      interval_cases hcard : 𝒞'.ncard
      · have hEmp : 𝒞' = ∅ := (ncard_eq_zero h𝒞'.finite).mp hcard
        obtain ⟨x, hxC'⟩ := hC'.nonempty
        have hxU := hsub hxC'
        rw [hEmp, sUnion_empty] at hxU
        exact hxU.elim
      · obtain ⟨C₀, rfl⟩ := ncard_eq_one.mp hcard
        rw [sUnion_singleton] at hsub
        have hC₀ : M.IsCircuit C₀ := h𝒞'.isCircuit (mem_singleton C₀)
        exact absurd (hC'.eq_of_subset_isCircuit hC₀ hsub ▸ mem_singleton C₀) hC'mem
    obtain ⟨I, hI_sub, hI_card⟩ := exists_subset_ncard_eq_of_finite h𝒞'.finite hge2
    have hI_fin : I.Finite := h𝒞'.finite.subset hI_sub
    have hI_ind : N.Indep I := by
      rw [show N = unifOn {C | M.IsCircuit C} 2 from rfl, unifOn_indep_iff,
        ← hI_fin.cast_ncard_eq, Nat.cast_le]
      exact ⟨hI_sub.trans h𝒞'_E, hI_card.le⟩
    have hnot_ind : ¬ N.Indep (insert C' I) := by
      rw [show N = unifOn {C | M.IsCircuit C} 2 from rfl, unifOn_indep_iff,
        ← (hI_fin.insert C').cast_ncard_eq, Nat.cast_le,
        ncard_insert_of_notMem (fun h ↦ hC'mem (hI_sub h)) hI_fin, hI_card]
      omega
    have hcl : C' ∈ N.closure I :=
      hI_ind.mem_closure_iff.mpr (Or.inl ⟨hnot_ind, insert_subset hC'E (hI_sub.trans h𝒞'_E)⟩)
    exact N.closure_subset_closure hI_sub hcl

/-- The family of circuits of a finite matroid is finite. -/
lemma circuits_finite (M : Matroid α) [M.Finite] :
    ({C | M.IsCircuit C} : Set (Set α)).Finite :=
  M.ground_finite.powerset.subset fun _ hC ↦ hC.subset_ground

private lemma isCircuit_rk_eq_ncard_sub_one {M : Matroid α} {C : Set α} (hC : M.IsCircuit C) :
    M.rk C = C.ncard - 1 := by
  obtain ⟨e, he⟩ := hC.nonempty
  rw [← M.rk_closure_eq C, ← hC.closure_sdiff_singleton_eq e, M.rk_closure_eq,
    (hC.sdiff_singleton_indep he).rk_eq_ncard, ncard_sdiff_singleton_of_mem he]

private lemma two_le_ncard_sub_rk_of_circuits_ne (M : Matroid α) [M.Finite] {C₁ C₂ : Set α}
    (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) (hne : C₁ ≠ C₂) :
    2 ≤ (C₁ ∪ C₂).ncard - M.rk (C₁ ∪ C₂) := by
  obtain ⟨x, hx₁, hx₂⟩ := not_subset.mp fun h ↦ hne (hC₁.eq_of_subset_isCircuit hC₂ h)
  obtain ⟨y, hy₂, hy₁⟩ := not_subset.mp fun h ↦ hne (hC₂.eq_of_subset_isCircuit hC₁ h).symm
  have hxy : x ≠ y := fun h ↦ hx₂ (h ▸ hy₂)
  have hfinU : (C₁ ∪ C₂).Finite :=
    (M.ground_finite.subset hC₁.subset_ground).union (M.ground_finite.subset hC₂.subset_ground)
  set S := (C₁ ∪ C₂) \ {x, y}
  have hsub₁ : C₁ \ {x} ⊆ S := fun z ⟨hz₁, hzx⟩ ↦ ⟨Or.inl hz₁, by
    simp only [mem_insert_iff, mem_singleton_iff]; rintro (rfl | rfl)
    · exact hzx rfl
    · exact hy₁ hz₁⟩
  have hsub₂ : C₂ \ {y} ⊆ S := fun z ⟨hz₂, hzy⟩ ↦ ⟨Or.inr hz₂, by
    simp only [mem_insert_iff, mem_singleton_iff]; rintro (rfl | rfl)
    · exact hx₂ hz₂
    · exact hzy rfl⟩
  have hcl : C₁ ∪ C₂ ⊆ M.closure S := by
    rintro z (hz₁ | hz₂)
    · by_cases hzx : z = x
      · exact hzx ▸ M.closure_subset_closure hsub₁ (hC₁.mem_closure_sdiff_singleton_of_mem hx₁)
      · exact M.mem_closure_of_mem' (hsub₁ ⟨hz₁, hzx⟩) (hC₁.subset_ground hz₁)
    · by_cases hzy : z = y
      · exact hzy ▸ M.closure_subset_closure hsub₂ (hC₂.mem_closure_sdiff_singleton_of_mem hy₂)
      · exact M.mem_closure_of_mem' (hsub₂ ⟨hz₂, hzy⟩) (hC₂.subset_ground hz₂)
  have hrk : M.rk (C₁ ∪ C₂) ≤ S.ncard := by
    calc M.rk (C₁ ∪ C₂) ≤ M.rk (M.closure S) := M.rk_mono hcl
      _ = M.rk S := M.rk_closure_eq S
      _ ≤ S.ncard := rk_le_ncard hfinU.sdiff
  have hpair : ({x, y} : Set α) ⊆ C₁ ∪ C₂ := by
    rintro z (rfl | rfl)
    · exact Or.inl hx₁
    · exact Or.inr hy₂
  have hcard := ncard_sdiff_add_ncard_of_subset hpair hfinU
  rw [ncard_pair hxy] at hcard
  change S.ncard + 2 = (C₁ ∪ C₂).ncard at hcard
  omega

private lemma nullity_mono_of_subset (M : Matroid α) [M.Finite] {A B : Set α}
    (hAB : A ⊆ B) (hBE : B ⊆ M.E) :
    A.ncard - M.rk A ≤ B.ncard - M.rk B := by
  have hBfin : B.Finite := M.ground_finite.subset hBE
  have hmono := (isMatroidRankOn_rk M).le_add_ncard_sdiff hAB hBE hBfin.sdiff
  have hcard := ncard_sdiff_add_ncard_of_subset hAB hBfin
  have hrkA : M.rk A ≤ A.ncard := rk_le_ncard (hBfin.subset hAB)
  have hrkB : M.rk B ≤ B.ncard := rk_le_ncard hBfin
  omega

/-- Candidate independent-set family `ℐ` on `{C | M.IsCircuit C}` for Proposition `rank-3`:
`𝒞 ∈ ℐ` iff `𝒞 ⊆ {C | M.IsCircuit C}`, `𝒞.ncard ≤ 3`, and every `𝒞' ⊆ 𝒞` satisfies
`𝒞'.ncard ≤ (⋃₀ 𝒞').ncard - M.rk (⋃₀ 𝒞')`. -/
@[expose]
def rankThreeCircuitIndep (M : Matroid α) (𝒞 : Set (Set α)) : Prop :=
  𝒞 ⊆ {C | M.IsCircuit C} ∧ 𝒞.ncard ≤ 3 ∧
    ∀ ⦃𝒞' : Set (Set α)⦄, 𝒞' ⊆ 𝒞 → 𝒞'.ncard ≤ (⋃₀ 𝒞').ncard - M.rk (⋃₀ 𝒞')

/-- Unfolded characterization of `rankThreeCircuitIndep`. -/
lemma rankThreeCircuitIndep_iff (M : Matroid α) (𝒞 : Set (Set α)) :
    rankThreeCircuitIndep M 𝒞 ↔
      𝒞 ⊆ {C | M.IsCircuit C} ∧ 𝒞.ncard ≤ 3 ∧
        ∀ ⦃𝒞' : Set (Set α)⦄, 𝒞' ⊆ 𝒞 → 𝒞'.ncard ≤ (⋃₀ 𝒞').ncard - M.rk (⋃₀ 𝒞') := Iff.rfl

private lemma rankThreeCircuitIndep_of_ncard_le_two (M : Matroid α) [M.Finite] {𝒞 : Set (Set α)}
    (h𝒞 : 𝒞 ⊆ {C | M.IsCircuit C}) (hcard : 𝒞.ncard ≤ 2) :
    rankThreeCircuitIndep M 𝒞 := by
  refine ⟨h𝒞, by omega, fun 𝒞' h𝒞'𝒞 ↦ ?_⟩
  have h𝒞fin : 𝒞.Finite := (circuits_finite M).subset h𝒞
  have h𝒞'fin : 𝒞'.Finite := h𝒞fin.subset h𝒞'𝒞
  have h𝒞'le : 𝒞'.ncard ≤ 2 := (ncard_le_ncard h𝒞'𝒞 h𝒞fin).trans hcard
  interval_cases h0 : 𝒞'.ncard
  · simp
  · obtain ⟨C, rfl⟩ := ncard_eq_one.mp h0
    have hC : M.IsCircuit C := h𝒞 (h𝒞'𝒞 (mem_singleton C))
    have hCfin : C.Finite := M.ground_finite.subset hC.subset_ground
    have hpos : 1 ≤ C.ncard := hC.nonempty.ncard_pos hCfin
    rw [sUnion_singleton, isCircuit_rk_eq_ncard_sub_one hC]
    omega
  · obtain ⟨C₁, C₂, hne, rfl⟩ := ncard_eq_two.mp h0
    have hC₁ : M.IsCircuit C₁ := h𝒞 (h𝒞'𝒞 (mem_insert C₁ {C₂}))
    have hC₂ : M.IsCircuit C₂ := h𝒞 (h𝒞'𝒞 (mem_insert_of_mem C₁ (mem_singleton C₂)))
    rw [sUnion_pair]
    exact two_le_ncard_sub_rk_of_circuits_ne M hC₁ hC₂ hne

/-- Exchange (augmentation) property for `rankThreeCircuitIndep`. -/
lemma rankThreeCircuitIndep_augment (M : Matroid α) [M.Finite] {𝒞₁ 𝒞₂ : Set (Set α)}
    (h₁ : rankThreeCircuitIndep M 𝒞₁) (h₂ : rankThreeCircuitIndep M 𝒞₂)
    (hlt : 𝒞₁.ncard < 𝒞₂.ncard) :
    ∃ C ∈ 𝒞₂ \ 𝒞₁, rankThreeCircuitIndep M (insert C 𝒞₁) := by
  have h₁fin : 𝒞₁.Finite := (circuits_finite M).subset h₁.1
  rcases le_or_gt 𝒞₁.ncard 1 with hle1 | hgt1
  · obtain ⟨C, hC⟩ := exists_mem_notMem_of_ncard_lt_ncard hlt h₁fin
    exact ⟨C, hC, rankThreeCircuitIndep_of_ncard_le_two M (insert_subset (h₂.1 hC.1) h₁.1)
      (by rw [ncard_insert_of_notMem hC.2 h₁fin]; omega)⟩
  · have h₂le3 := h₂.2.1
    have h₁card : 𝒞₁.ncard = 2 := by omega
    have h₂card : 𝒞₂.ncard = 3 := by omega
    by_contra! hno
    let U₁ := ⋃₀ 𝒞₁
    have hU₁E : U₁ ⊆ M.E := sUnion_subset fun D hD ↦ (h₁.1 hD).subset_ground
    have hnull1 : 2 ≤ U₁.ncard - M.rk U₁ := h₁card ▸ h₁.2.2 Subset.rfl
    have hC_sub_U₁ : ∀ C ∈ 𝒞₂ \ 𝒞₁, C ⊆ U₁ := by
      intro C ⟨hC₂, hC₁⟩
      have hins_sub : insert C 𝒞₁ ⊆ {D | M.IsCircuit D} := insert_subset (h₂.1 hC₂) h₁.1
      have hins_card : (insert C 𝒞₁).ncard = 3 := by
        rw [ncard_insert_of_notMem hC₁ h₁fin, h₁card]
      have hnot := hno C ⟨hC₂, hC₁⟩
      rw [rankThreeCircuitIndep_iff, and_iff_right hins_sub, and_iff_right hins_card.le] at hnot
      push Not at hnot
      obtain ⟨𝒟, h𝒟_sub, h𝒟_gt⟩ := hnot
      have h𝒟_fin : 𝒟.Finite := (h₁fin.insert C).subset h𝒟_sub
      have h𝒟_gt2 : 2 < 𝒟.ncard := by
        by_contra hle2
        exact not_lt_of_ge ((rankThreeCircuitIndep_of_ncard_le_two M (h𝒟_sub.trans hins_sub)
          (by omega)).2.2 Subset.rfl) h𝒟_gt
      have h𝒟_eq : 𝒟 = insert C 𝒞₁ :=
        eq_of_subset_of_ncard_le h𝒟_sub (by omega) (h₁fin.insert C)
      rw [h𝒟_eq, hins_card] at h𝒟_gt
      let U₂ := ⋃₀ (insert C 𝒞₁)
      have hU₂E : U₂ ⊆ M.E := sUnion_subset fun D hD ↦ (hins_sub hD).subset_ground
      have hU₂fin : U₂.Finite := M.ground_finite.subset hU₂E
      have hnull12 : U₁.ncard - M.rk U₁ ≤ U₂.ncard - M.rk U₂ :=
        nullity_mono_of_subset M (sUnion_mono (subset_insert C 𝒞₁)) hU₂E
      change U₂.ncard - M.rk U₂ < 3 at h𝒟_gt
      by_contra hnot_sub
      obtain ⟨e, heC, heU₁⟩ := not_subset.mp hnot_sub
      have heU₂ : e ∈ U₂ := mem_sUnion.mpr ⟨C, mem_insert C 𝒞₁, heC⟩
      have hU₁_sdiff : U₁ ⊆ U₂ \ {e} := fun z hz ↦
        ⟨sUnion_mono (subset_insert C 𝒞₁) hz, fun hze ↦ heU₁ (hze ▸ hz)⟩
      have hsub_diff : C \ {e} ⊆ U₂ \ {e} := fun z hz ↦
        ⟨mem_sUnion.mpr ⟨C, mem_insert C 𝒞₁, hz.1⟩, hz.2⟩
      have he_cl : e ∈ M.closure (U₂ \ {e}) := M.closure_subset_closure hsub_diff
        ((h₂.1 hC₂).mem_closure_sdiff_singleton_of_mem heC)
      have hrk_U₂ : M.rk U₂ = M.rk (U₂ \ {e}) := by
        have h := (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set (U₂ \ {e}))
          (hU₂E heU₂)).mp he_cl
        rwa [insert_sdiff_singleton, insert_eq_of_mem heU₂] at h
      have hnull_step := nullity_mono_of_subset M hU₁_sdiff (sdiff_subset.trans hU₂E)
      have hc := ncard_insert_of_notMem (fun h : e ∈ U₂ \ {e} ↦ h.2 rfl) hU₂fin.sdiff
      rw [insert_sdiff_singleton, insert_eq_of_mem heU₂] at hc
      have hrk_le : M.rk U₂ ≤ U₂.ncard := rk_le_ncard hU₂fin
      omega
    have hU₂_sub_U₁ : ⋃₀ 𝒞₂ ⊆ U₁ := sUnion_subset fun C hC₂ ↦ by
      by_cases hC₁ : C ∈ 𝒞₁
      · exact subset_sUnion_of_mem hC₁
      · exact hC_sub_U₁ C ⟨hC₂, hC₁⟩
    have hnull_21 : (⋃₀ 𝒞₂).ncard - M.rk (⋃₀ 𝒞₂) ≤ U₁.ncard - M.rk U₁ :=
      nullity_mono_of_subset M hU₂_sub_U₁ hU₁E
    have hbound2 : 𝒞₂.ncard ≤ (⋃₀ 𝒞₂).ncard - M.rk (⋃₀ 𝒞₂) := h₂.2.2 Subset.rfl
    have hU₁_eq_2 : U₁.ncard - M.rk U₁ = 2 := by
      rcases (𝒞₂ \ 𝒞₁).eq_empty_or_nonempty with hemp | ⟨C₀, hC₀⟩
      · have hsub21 : 𝒞₂ ⊆ 𝒞₁ := fun C hC₂ ↦ by_contra fun hC₁ ↦
          (Set.eq_empty_iff_forall_notMem.mp hemp C) ⟨hC₂, hC₁⟩
        have hcard_le := ncard_le_ncard hsub21 h₁fin
        omega
      · have hC₀_sub : C₀ ⊆ U₁ := hC_sub_U₁ C₀ hC₀
        have hins_sub : insert C₀ 𝒞₁ ⊆ {D | M.IsCircuit D} := insert_subset (h₂.1 hC₀.1) h₁.1
        have hins_card : (insert C₀ 𝒞₁).ncard = 3 := by
          rw [ncard_insert_of_notMem hC₀.2 h₁fin, h₁card]
        have hnot := hno C₀ hC₀
        rw [rankThreeCircuitIndep_iff, and_iff_right hins_sub, and_iff_right hins_card.le] at hnot
        push Not at hnot
        obtain ⟨𝒟, h𝒟_sub, h𝒟_gt⟩ := hnot
        have h𝒟_gt2 : 2 < 𝒟.ncard := by
          by_contra hle2
          exact not_lt_of_ge ((rankThreeCircuitIndep_of_ncard_le_two M (h𝒟_sub.trans hins_sub)
            (by omega)).2.2 Subset.rfl) h𝒟_gt
        have h𝒟_eq : 𝒟 = insert C₀ 𝒞₁ :=
          eq_of_subset_of_ncard_le h𝒟_sub (by omega) (h₁fin.insert C₀)
        rw [h𝒟_eq, hins_card] at h𝒟_gt
        have hU_eq : ⋃₀ (insert C₀ 𝒞₁) = U₁ := Subset.antisymm
          (sUnion_subset fun D hD ↦ (mem_insert_iff.mp hD).elim (fun h ↦ h ▸ hC₀_sub)
            fun h ↦ subset_sUnion_of_mem h)
          (sUnion_mono (subset_insert C₀ 𝒞₁))
        change (⋃₀ (insert C₀ 𝒞₁)).ncard - M.rk (⋃₀ (insert C₀ 𝒞₁)) < 3 at h𝒟_gt
        rw [hU_eq] at h𝒟_gt
        omega
    omega

/-- **Proposition `rank-3` (matroid construction)**: for a finite matroid `M`,
`rankThreeCircuitMatroid M` is the matroid on `{C | M.IsCircuit C}` whose independent sets are
`rankThreeCircuitIndep M`. -/
@[expose]
noncomputable def rankThreeCircuitMatroid (M : Matroid α) [M.Finite] : Matroid (Set α) :=
  (IndepMatroid.ofFinite (circuits_finite M) (rankThreeCircuitIndep M)
    ⟨empty_subset _, by simp, fun 𝒞' h𝒞' ↦ by rw [subset_empty_iff.mp h𝒞']; simp⟩
    (fun _ _ hY hXY ↦ ⟨hXY.trans hY.1,
      (ncard_le_ncard hXY ((circuits_finite M).subset hY.1)).trans hY.2.1,
      fun 𝒞' h𝒞' ↦ hY.2.2 (h𝒞'.trans hXY)⟩)
    (fun _ _ h₁ h₂ hlt ↦ by
      obtain ⟨C, hC, h⟩ := rankThreeCircuitIndep_augment M h₁ h₂ hlt
      exact ⟨C, hC.1, hC.2, h⟩)
    (fun _ hI ↦ hI.1)).matroid

/-- Ground set of `rankThreeCircuitMatroid M`. -/
@[simp, grind =]
lemma rankThreeCircuitMatroid_ground (M : Matroid α) [M.Finite] :
    (rankThreeCircuitMatroid M).E = {C | M.IsCircuit C} := rfl

/-- `rankThreeCircuitMatroid M` is finite when `M` is finite. -/
instance instFiniteRankThreeCircuitMatroid (M : Matroid α) [M.Finite] :
    (rankThreeCircuitMatroid M).Finite := ⟨circuits_finite M⟩

/-- Independence characterization of `rankThreeCircuitMatroid M`. -/
@[simp, grind =]
theorem rankThreeCircuitMatroid_indep_iff (M : Matroid α) [M.Finite] {𝒞 : Set (Set α)} :
    (rankThreeCircuitMatroid M).Indep 𝒞 ↔ rankThreeCircuitIndep M 𝒞 := Iff.rfl

/-- `rankThreeCircuitMatroid M` always has rank at most `3`. -/
theorem rankThreeCircuitMatroid_rank_le_three (M : Matroid α) [M.Finite] :
    (rankThreeCircuitMatroid M).rank ≤ 3 := by
  obtain ⟨𝒥, h𝒥⟩ := (rankThreeCircuitMatroid M).exists_isBase
  rw [← h𝒥.ncard_eq_rank]
  exact ((rankThreeCircuitMatroid_indep_iff M).mp h𝒥.indep).2.1

private lemma exists_transversal_of_isPerfectCircuitSet {M : Matroid α} {𝒞' : Set (Set α)}
    (h𝒞' : IsPerfectCircuitSet M 𝒞') :
    ∃ (T : Set α) (t : 𝒞' → α),
      T = range t ∧ Function.Injective t ∧ T.ncard = 𝒞'.ncard ∧ T ⊆ ⋃₀ 𝒞' ∧
      ∀ C : 𝒞', t C ∈ C.1 ∧ C.1 \ {t C} ⊆ (⋃₀ 𝒞') \ T := by
  have hex : ∀ C : 𝒞', ∃ x, x ∈ C.1 ∧ x ∉ ⋃₀ (𝒞' \ {C.1}) := by
    intro C; by_contra! hsub
    exact h𝒞'.not_subset_sUnion_sdiff C.2 hsub
  let t : 𝒞' → α := fun C ↦ (hex C).choose
  have ht_mem : ∀ C : 𝒞', t C ∈ C.1 := fun C ↦ (hex C).choose_spec.1
  have ht_not : ∀ C : 𝒞', t C ∉ ⋃₀ (𝒞' \ {C.1}) := fun C ↦ (hex C).choose_spec.2
  have hinj : Function.Injective t := by
    intro C₁ C₂ heq; by_contra hne
    exact ht_not C₂ (heq ▸ mem_sUnion.mpr ⟨C₁.1, ⟨C₁.2, fun h ↦ hne (Subtype.ext h)⟩, ht_mem C₁⟩)
  have : Finite 𝒞' := h𝒞'.finite.to_subtype
  have hT_card : (range t).ncard = 𝒞'.ncard := by
    rw [← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_coe_set_eq]
  refine ⟨range t, t, rfl, hinj, hT_card, ?_, fun C ↦ ⟨ht_mem C, fun x ⟨hxC, hxt⟩ ↦ ?_⟩⟩
  · rintro _ ⟨C, rfl⟩; exact mem_sUnion.mpr ⟨C.1, C.2, ht_mem C⟩
  · refine ⟨mem_sUnion.mpr ⟨C.1, C.2, hxC⟩, ?_⟩
    rintro ⟨C', rfl⟩
    by_cases hCC' : C' = C
    · exact hxt (congrArg t hCC')
    · exact ht_not C' (mem_sUnion.mpr ⟨C.1, ⟨C.2, fun h ↦ hCC' (Subtype.ext h.symm)⟩, hxC⟩)

private lemma isPerfectCircuitSet_subset (M : Matroid α) [M.Finite] {𝒞₀ 𝒞' : Set (Set α)}
    (h𝒞₀ : IsPerfectCircuitSet M 𝒞₀) (hsub : 𝒞' ⊆ 𝒞₀) :
    IsPerfectCircuitSet M 𝒞' := by
  obtain ⟨_, t, rfl, hinj, hT_card, hT_subU, ht_prop⟩ :=
    exists_transversal_of_isPerfectCircuitSet h𝒞₀
  let U₀ : Set α := ⋃₀ 𝒞₀
  have hU₀_sub : U₀ ⊆ M.E := sUnion_subset fun C hC ↦ (h𝒞₀.isCircuit hC).subset_ground
  let S : Set 𝒞₀ := {C : 𝒞₀ | C.1 ∈ 𝒞'}
  have h𝒞'_eq : 𝒞' = Subtype.val '' S := Subset.antisymm
    (fun C hC ↦ ⟨⟨C, hsub hC⟩, hC, rfl⟩) (by rintro _ ⟨C, hC, rfl⟩; exact hC)
  have hS_card : S.ncard = 𝒞'.ncard := by
    rw [h𝒞'_eq, ncard_image_of_injective _ Subtype.val_injective]
  let T' : Set α := t '' S
  have hT'_card : T'.ncard = 𝒞'.ncard := by
    rw [ncard_image_of_injective _ hinj, hS_card]
  let U' : Set α := ⋃₀ 𝒞'
  have hU'_sub : U' ⊆ M.E := (sUnion_mono hsub).trans hU₀_sub
  have hU'_fin : U'.Finite := M.ground_finite.subset hU'_sub
  have hT'_sub_U' : T' ⊆ U' := by
    rintro _ ⟨C, hCS, rfl⟩
    exact mem_sUnion.mpr ⟨C.1, hCS, (ht_prop C).1⟩
  have hU'_sdiff_ind : M.Indep (U' \ T') := by
    let B₀ : Set α := U₀ \ range t
    have hB₀_ind : M.Indep B₀ := by
      have hU₀_cl : U₀ ⊆ M.closure B₀ := by
        intro x hxU₀
        by_cases hxT : x ∈ range t
        · obtain ⟨C, rfl⟩ := hxT
          have hdiff : C.1 \ {t C} ⊆ B₀ := fun z hz ↦
            ⟨mem_sUnion.mpr ⟨C.1, C.2, hz.1⟩, ((ht_prop C).2 hz).2⟩
          exact M.closure_subset_closure hdiff
            ((h𝒞₀.isCircuit C.2).mem_closure_sdiff_singleton_of_mem (ht_prop C).1)
        · exact M.mem_closure_of_mem' ⟨hxU₀, hxT⟩ (hU₀_sub hxU₀)
      have hrkB₀ : M.rk B₀ = M.rk U₀ := le_antisymm
        (M.rk_mono sdiff_subset) ((M.rk_mono hU₀_cl).trans_eq (M.rk_closure_eq B₀))
      have hpart₀ : B₀.ncard + (range t).ncard = U₀.ncard :=
        ncard_sdiff_add_ncard_of_subset hT_subU h𝒞₀.sUnion_finite
      have hU₀_eq : U₀.ncard = M.rk U₀ + 𝒞₀.ncard := h𝒞₀.sUnion_ncard_eq
      obtain ⟨J, hJ⟩ := M.exists_isBasis B₀ (sdiff_subset.trans hU₀_sub)
      have heq : J = B₀ := eq_of_subset_of_ncard_le hJ.subset
        (by rw [← hJ.rk_eq_ncard, hrkB₀]; omega) h𝒞₀.sUnion_finite.sdiff
      exact heq ▸ hJ.indep
    refine hB₀_ind.subset fun x ⟨hxU', hxT'⟩ ↦ ⟨sUnion_mono hsub hxU', ?_⟩
    rintro ⟨C, rfl⟩
    obtain ⟨D, hD𝒞', hxD⟩ := mem_sUnion.mp hxU'
    by_cases hDC : D = C.1
    · exact hxT' ⟨C, by subst hDC; exact hD𝒞', rfl⟩
    · exact ((ht_prop ⟨D, hsub hD𝒞'⟩).2 ⟨hxD, fun hxt ↦
        hDC (congrArg (fun Z : 𝒞₀ ↦ Z.1) (hinj hxt)).symm⟩).2 ⟨C, rfl⟩
  have hU'_cl : U' ⊆ M.closure (U' \ T') := by
    intro x hxU'
    by_cases hxT' : x ∈ T'
    · obtain ⟨C, hCS, rfl⟩ := hxT'
      have hdiff : C.1 \ {t C} ⊆ U' \ T' := fun z ⟨hzC, hzt⟩ ↦
        ⟨mem_sUnion.mpr ⟨C.1, hCS, hzC⟩, fun ⟨D, _, hDt⟩ ↦
          ((ht_prop C).2 ⟨hzC, hzt⟩).2 ⟨D, hDt⟩⟩
      exact M.closure_subset_closure hdiff
        ((h𝒞₀.isCircuit C.2).mem_closure_sdiff_singleton_of_mem (ht_prop C).1)
    · exact M.mem_closure_of_mem' ⟨hxU', hxT'⟩ (hU'_sub hxU')
  have hrk_U' : M.rk U' = (U' \ T').ncard := le_antisymm
    (((M.rk_mono hU'_cl).trans_eq (M.rk_closure_eq _)).trans (rk_le_ncard hU'_fin.sdiff))
    (hU'_sdiff_ind.rk_eq_ncard ▸ M.rk_mono sdiff_subset)
  have hpart := ncard_sdiff_add_ncard_of_subset hT'_sub_U' hU'_fin
  have hU'_eq : (U' \ T').ncard + T'.ncard = U'.ncard := hpart
  refine ⟨fun C hC ↦ h𝒞₀.isCircuit (hsub hC), h𝒞₀.finite.subset hsub, hU'_fin, ?_, ?_⟩
  · change U'.ncard = M.rk U' + 𝒞'.ncard; omega
  · exact fun C hC hsub' ↦ h𝒞₀.not_subset_sUnion_sdiff (hsub hC)
      (hsub'.trans (sUnion_mono (sdiff_subset_sdiff_left hsub)))

/-- **Proposition `rank-3` (rank formula)**: when `M` is a finite matroid with corank
`M.E.ncard - M.rank ≥ 3`, `rankThreeCircuitMatroid M` has rank `3`. -/
theorem rankThreeCircuitMatroid_rank_eq_three (M : Matroid α) [M.Finite]
    (hcorank : 3 ≤ M.E.ncard - M.rank) :
    (rankThreeCircuitMatroid M).rank = 3 := by
  refine le_antisymm (rankThreeCircuitMatroid_rank_le_three M) ?_
  obtain ⟨B, hB⟩ := M.exists_isBase
  obtain ⟨h𝒞₀_perf, h𝒞₀_card, _⟩ := findPerfect_of_isBase hB
  obtain ⟨𝒞, h𝒞_sub, h𝒞_card⟩ :=
    exists_subset_ncard_eq_of_finite h𝒞₀_perf.finite (h𝒞₀_card ▸ hcorank)
  have h𝒞_ind : (rankThreeCircuitMatroid M).Indep 𝒞 := by
    refine ⟨fun C hC ↦ h𝒞₀_perf.isCircuit (h𝒞_sub hC), h𝒞_card.le, fun 𝒞' h𝒞'𝒞 ↦ ?_⟩
    have hperf' := isPerfectCircuitSet_subset M h𝒞₀_perf (h𝒞'𝒞.trans h𝒞_sub)
    have heq := hperf'.ncard_sub_rk_eq
    omega
  calc 3 = 𝒞.ncard := h𝒞_card.symm
    _ = (rankThreeCircuitMatroid M).rk 𝒞 := h𝒞_ind.rk_eq_ncard.symm
    _ ≤ (rankThreeCircuitMatroid M).rank := (rankThreeCircuitMatroid M).rk_le_rank 𝒞

/-- **Proposition `rank-3` (circuit-closure property)**: for every finite matroid `M`,
`rankThreeCircuitMatroid M` satisfies `SatisfiesCircuitClosure M (rankThreeCircuitMatroid M)`. -/
theorem rankThreeCircuitMatroid_satisfiesCircuitClosure (M : Matroid α) [M.Finite] :
    SatisfiesCircuitClosure M (rankThreeCircuitMatroid M) := by
  let N := rankThreeCircuitMatroid M
  refine ⟨rfl, fun 𝒞' h𝒞' C' hC' hsub ↦ ?_⟩
  have h𝒞'_E : 𝒞' ⊆ N.E := fun C hC ↦ h𝒞'.isCircuit hC
  have hC'E : C' ∈ N.E := hC'
  by_cases hC'mem : C' ∈ 𝒞'
  · exact N.mem_closure_of_mem' hC'mem hC'E
  · rw [N.mem_closure_iff_rk_insert_eq (N.isRkFinite_set 𝒞') hC'E]
    rcases eq_or_lt_of_le ((N.rk_le_rank 𝒞').trans (rankThreeCircuitMatroid_rank_le_three M)) with
      hrk3 | hrk_lt3
    · have h1 := N.rk_mono (subset_insert C' 𝒞')
      have h2 := (N.rk_le_rank (insert C' 𝒞')).trans (rankThreeCircuitMatroid_rank_le_three M)
      omega
    · have h𝒞'_card : 𝒞'.ncard ≤ 2 := by
        by_contra hgt2
        obtain ⟨𝒞₃, h𝒞₃_sub, h𝒞₃_card⟩ :=
          exists_subset_ncard_eq_of_finite h𝒞'.finite (by omega : 3 ≤ 𝒞'.ncard)
        have h𝒞₃_ind : N.Indep 𝒞₃ := by
          refine ⟨h𝒞₃_sub.trans h𝒞'_E, h𝒞₃_card.le, fun 𝒟 h𝒟 ↦ ?_⟩
          have heq := (isPerfectCircuitSet_subset M h𝒞' (h𝒟.trans h𝒞₃_sub)).ncard_sub_rk_eq
          omega
        have h3_le : 3 ≤ N.rk 𝒞' := by
          calc 3 = 𝒞₃.ncard := h𝒞₃_card.symm
            _ = N.rk 𝒞₃ := h𝒞₃_ind.rk_eq_ncard.symm
            _ ≤ N.rk 𝒞' := N.rk_mono h𝒞₃_sub
        omega
      have h𝒞'_ind : N.Indep 𝒞' := rankThreeCircuitIndep_of_ncard_le_two M h𝒞'_E h𝒞'_card
      have hins_not_ind : ¬ N.Indep (insert C' 𝒞') := by
        intro hins_ind
        have hbound := hins_ind.2.2 Subset.rfl
        have hU_eq : ⋃₀ (insert C' 𝒞') = ⋃₀ 𝒞' := Subset.antisymm
          (sUnion_subset fun D hD ↦ (mem_insert_iff.mp hD).elim (fun h ↦ h ▸ hsub)
            fun h ↦ subset_sUnion_of_mem h)
          (sUnion_mono (subset_insert C' 𝒞'))
        rw [ncard_insert_of_notMem hC'mem h𝒞'.finite, hU_eq, h𝒞'.ncard_sub_rk_eq] at hbound
        omega
      have hcl : C' ∈ N.closure 𝒞' := by
        rw [h𝒞'_ind.mem_closure_iff]
        exact Or.inl ⟨hins_not_ind, insert_subset hC'E h𝒞'_E⟩
      exact (N.mem_closure_iff_rk_insert_eq (N.isRkFinite_set 𝒞') hC'E).mp hcl

/-- **Proposition `binary` (part 1)**: for every linear representation `v : α → V` of
`M = vectorMatroid 𝔽 v E` over a field `𝔽`, `derivedMatroid 𝔽 v E` satisfies
`SatisfiesCircuitClosure M (derivedMatroid 𝔽 v E)`. -/
theorem derivedMatroid_satisfiesCircuitClosure (𝔽 : Type*) [Field 𝔽] {V : Type*}
    [AddCommGroup V] [Module 𝔽 V] (v : α → V) (E : Set α) :
    SatisfiesCircuitClosure (vectorMatroid 𝔽 v E) (derivedMatroid 𝔽 v E) := by
  let M := vectorMatroid 𝔽 v E
  let N := derivedMatroid 𝔽 v E
  refine ⟨rfl, fun 𝒞' h𝒞' C' hC' hsub ↦ ?_⟩
  have h𝒞'_E : 𝒞' ⊆ {C | M.IsCircuit C} := fun C hC ↦ h𝒞'.isCircuit hC
  have h𝒞'_ind : N.Indep 𝒞' := derivedMatroid_indep_of_forall_exists_unique_mem h𝒞'_E fun C hC ↦ by
    by_contra! hno
    exact h𝒞'.not_subset_sUnion_sdiff hC fun e heC ↦ by
      obtain ⟨C₁, hC₁, hne, heC₁⟩ := hno e heC
      exact mem_sUnion.mpr ⟨C₁, ⟨hC₁, hne⟩, heC₁⟩
  let N' := derivedMatroid 𝔽 v (⋃₀ 𝒞')
  have hN'_eq : N' = N ↾ {C | M.IsCircuit C ∧ C ⊆ ⋃₀ 𝒞'} := derivedMatroid_restrict_sUnion h𝒞'_E
  have h𝒞'_sub_N' : 𝒞' ⊆ N'.E := by
    rw [hN'_eq, restrict_ground_eq]
    exact fun C hC ↦ ⟨h𝒞'.isCircuit hC, subset_sUnion_of_mem hC⟩
  have h𝒞'_ind_N' : N'.Indep 𝒞' := by
    rw [hN'_eq, restrict_indep_iff]
    exact ⟨h𝒞'_ind, fun C hC ↦ ⟨h𝒞'.isCircuit hC, subset_sUnion_of_mem hC⟩⟩
  have hU_sub : ⋃₀ 𝒞' ⊆ E := sUnion_subset fun C hC ↦ (h𝒞'.isCircuit hC).subset_ground
  have : N'.Finite := derivedMatroid_finite_of_finite h𝒞'.sUnion_finite
  have hrk_U : (vectorMatroid 𝔽 v (⋃₀ 𝒞')).rank = M.rk (⋃₀ 𝒞') := by
    have hres : vectorMatroid 𝔽 v (⋃₀ 𝒞') = M ↾ (⋃₀ 𝒞') := (vectorMatroid_restrict 𝔽 v hU_sub).symm
    rw [← rk_ground, vectorMatroid_ground, hres, M.restrict_rk_eq Subset.rfl]
  have hN'_rank : N'.rank = 𝒞'.ncard := by
    rw [derivedMatroid_rank_eq_ncard_sub_rank h𝒞'.sUnion_finite, hrk_U, h𝒞'.ncard_sub_rk_eq]
  have h𝒞'_base : N'.IsBase 𝒞' := by
    obtain ⟨𝒥, h𝒥⟩ := h𝒞'_ind_N'.exists_isBase_superset
    have heq : 𝒞' = 𝒥 := eq_of_subset_of_ncard_le h𝒥.2
      (by rw [h𝒥.1.ncard_eq_rank, hN'_rank]) h𝒥.1.finite
    exact heq ▸ h𝒥.1
  have hC'_mem_N' : C' ∈ N'.E := by
    rw [hN'_eq, restrict_ground_eq]; exact ⟨hC', hsub⟩
  have hC'_cl_N' : C' ∈ N'.closure 𝒞' := by
    rw [h𝒞'_base.closure_eq]; exact hC'_mem_N'
  have hsub_R : 𝒞' ⊆ {C | M.IsCircuit C ∧ C ⊆ ⋃₀ 𝒞'} :=
    fun C hC ↦ ⟨h𝒞'.isCircuit hC, subset_sUnion_of_mem hC⟩
  rw [hN'_eq, N.restrict_closure_eq hsub_R (fun C hC ↦ hC.1)] at hC'_cl_N'
  exact hC'_cl_N'.1

/-- **Proposition `binary` (part 2)**: for a finite vector matroid `M = vectorMatroid 𝔽 v E`
over a field `𝔽`, the lift matroid of `M` by `derivedMatroid 𝔽 v E` is `Matroid.freeOn E`. -/
theorem liftMatroid_derivedMatroid_eq_freeOn (𝔽 : Type*) [Field 𝔽] {V : Type*}
    [AddCommGroup V] [Module 𝔽 V] (v : α → V) (E : Set α) [Finite E] :
    have : (vectorMatroid 𝔽 v E).Finite := ⟨Set.toFinite E⟩
    liftMatroid (vectorMatroid 𝔽 v E) (derivedMatroid 𝔽 v E)
      (derivedMatroid_satisfiesCircuitClosure 𝔽 v E) = Matroid.freeOn E := by
  have : (vectorMatroid 𝔽 v E).Finite := ⟨Set.toFinite E⟩
  let M := vectorMatroid 𝔽 v E
  let N := derivedMatroid 𝔽 v E
  let hN := derivedMatroid_satisfiesCircuitClosure 𝔽 v E
  let L := liftMatroid M N hN
  have hL_rank : L.rank = E.ncard := by
    rw [liftMatroid_rank_eq hN, derivedMatroid_rank_eq_dual_rank (Set.toFinite E)]
    have hsum := M.rank_add_dual_rank
    rw [vectorMatroid_ground] at hsum
    exact hsum
  obtain ⟨B, hB⟩ := L.exists_isBase
  have hBE : B ⊆ E := by
    have h := hB.subset_ground
    rwa [liftMatroid_ground] at h
  have hB_eq : B = E := eq_of_subset_of_ncard_le hBE
    (by rw [hB.ncard_eq_rank, hL_rank]) (Set.toFinite E)
  have hE_ind : L.Indep E := hB_eq ▸ hB.indep
  refine ext_indep (liftMatroid_ground hN) fun I _ ↦ ?_
  rw [freeOn_indep_iff]
  refine ⟨fun hI ↦ ?_, fun hIE ↦ hE_ind.subset hIE⟩
  have h := hI.subset_ground
  rwa [liftMatroid_ground] at h

private lemma unif_one_eq_vectorMatroid_rat (n : ℕ) :
    unif 1 n = vectorMatroid ℚ (fun _ : Fin n ↦ (1 : ℚ)) Set.univ := by
  refine ext_indep rfl fun I _ ↦ ?_
  rw [unif_indep_iff, vectorMatroid_indep_iff_linearIndepOn, and_iff_right (subset_univ I)]
  rcases I.eq_empty_or_nonempty with rfl | ⟨x, hxI⟩
  · simp [linearIndepOn_empty]
  · by_cases hsub : I ⊆ {x}
    · have hIx : I = {x} := Subset.antisymm hsub (singleton_subset_iff.mpr hxI)
      subst hIx
      exact iff_of_true (by simp) (LinearIndepOn.singleton (one_ne_zero : (1 : ℚ) ≠ 0))
    · obtain ⟨y, hyI, hyx_mem⟩ := not_subset.mp hsub
      have hyx : y ≠ x := mem_singleton_iff.not.mp hyx_mem
      have hpair : {x, y} ⊆ I := pair_subset hxI hyI
      have hgt : ¬ I.encard ≤ 1 := fun hle ↦ by
        have h2 : (2 : ℕ∞) ≤ 1 := (encard_pair hyx.symm ▸ encard_mono hpair).trans hle
        norm_num at h2
      have hnot_li : ¬ LinearIndepOn ℚ (fun _ : Fin n ↦ (1 : ℚ)) {x, y} := by
        rw [linearIndepOn_pair_iff _ hyx.symm one_ne_zero]
        push Not
        exact ⟨1, one_smul ℚ 1⟩
      exact iff_of_false hgt (fun hli ↦ hnot_li (hli.mono hpair))

private lemma sym2_setOf_mem_injective {β : Type*} :
    Function.Injective (fun e : Sym2 β ↦ {x : β | x ∈ e}) := by
  intro e₁ e₂ h
  induction e₁ with | h a b => ?_
  induction e₂ with | h c d => ?_
  have hab : ∀ z, z = a ∨ z = b ↔ z = c ∨ z = d := fun z ↦ by
    simpa [Sym2.mem_iff] using Set.ext_iff.mp h z
  have ha : a = c ∨ a = d := (hab a).mp (Or.inl rfl)
  have hb : b = c ∨ b = d := (hab b).mp (Or.inr rfl)
  have hc : c = a ∨ c = b := (hab c).mpr (Or.inl rfl)
  have hd : d = a ∨ d = b := (hab d).mpr (Or.inr rfl)
  rw [Sym2.eq_iff]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · left; exact ⟨rfl, hd.elim Eq.symm Eq.symm⟩
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩
  · left; exact ⟨hc.elim Eq.symm Eq.symm, rfl⟩

/-- The graphic cycle matroid `M(K_n)` transported onto the circuits `{C | (unif 1 n).IsCircuit C}`
of `U_{1,n}` via `e ↦ {x : Fin n | x ∈ e}`. -/
noncomputable def unifOneCycleMatroidCompleteGraph (n : ℕ) : Matroid (Set (Fin n)) :=
  (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).cycleMatroid.map
    (fun e : Sym2 (Fin n) ↦ {x : Fin n | x ∈ e}) sym2_setOf_mem_injective.injOn

/-- Ground set of `unifOneCycleMatroidCompleteGraph n`. -/
@[simp, grind =]
theorem unifOneCycleMatroidCompleteGraph_ground (n : ℕ) :
    (unifOneCycleMatroidCompleteGraph n).E = {C : Set (Fin n) | (unif 1 n).IsCircuit C} := by
  rw [unifOneCycleMatroidCompleteGraph, map_ground, Graph.cycleMatroid_ground]
  ext C
  simp only [mem_image, mem_ofPred_eq]
  refine ⟨?_, fun hC ↦ ?_⟩
  · rintro ⟨e, he, rfl⟩
    exact isCircuit_unif_one_of_mem_completeGraph_edgeSet he
  · obtain ⟨⟨e, he⟩, hEq⟩ := (bijective_completeGraph_edge_to_unif_one_circuit n).2 ⟨C, hC⟩
    exact ⟨e, he, congrArg Subtype.val hEq⟩

private lemma unifOneCycleMatroidCompleteGraph_eq_derivedMatroid_rat (n : ℕ) :
    unifOneCycleMatroidCompleteGraph n =
      derivedMatroid ℚ (fun _ : Fin n ↦ (1 : ℚ)) Set.univ := by
  let hv := unif_one_eq_vectorMatroid_rat n
  let v : Fin n → ℚ := fun _ ↦ 1
  have hE₁ : ∀ C : Set (Fin n), C ∈ (derivedMatroid ℚ v Set.univ).E ↔
      C ∈ {C : Set (Fin n) | (unif 1 n).IsCircuit C} := fun C ↦ by
    rw [derivedMatroid_ground, mem_ofPred_eq, mem_ofPred_eq, ← hv]
  have hE₂ : ∀ e : Sym2 (Fin n),
      e ∈ (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).edgeSet ↔
        e ∈ (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).cycleMatroid.E :=
    fun _ ↦ (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).cycleMatroid_ground.symm ▸ Iff.rfl
  let eqvCirc :
      (derivedMatroid ℚ v Set.univ).E ≃
        (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).cycleMatroid.E :=
    (Equiv.subtypeEquivRight hE₁).trans
      ((unifOneCircuitEquivCompleteGraphEdge n).trans (Equiv.subtypeEquivRight hE₂))
  refine ext_indep (by simp [derivedMatroid_ground, hv]) fun I hIE ↦ ?_
  rw [unifOneCycleMatroidCompleteGraph_ground] at hIE
  let I' : Set (derivedMatroid ℚ v Set.univ).E :=
    {x : (derivedMatroid ℚ v Set.univ).E | x.1 ∈ I}
  have hI'_img : ((↑) '' I' : Set (Set (Fin n))) = I := Subset.antisymm
    (by rintro _ ⟨x, hx, rfl⟩; exact hx) (fun C hC ↦ ⟨⟨C, (hE₁ C).mpr (hIE hC)⟩, hC, rfl⟩)
  rw [← hI'_img, derivedMatroid_unif_one_indep_iff_cycleMatroid hv hE₁ hE₂ I',
    unifOneCycleMatroidCompleteGraph, map_indep_iff]
  have hImg₀ :
      ((↑) '' I' : Set (Set (Fin n))) =
        (fun e : Sym2 (Fin n) ↦ {x : Fin n | x ∈ e}) '' ((↑) '' (eqvCirc '' I')) := by
    ext C
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(eqvCirc x).1, ⟨eqvCirc x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      exact congrArg Subtype.val
        ((unifOneCircuitEquivCompleteGraphEdge n).symm_apply_apply ⟨x.1, (hE₁ x.1).mp x.2⟩)
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      exact (congrArg Subtype.val
        ((unifOneCircuitEquivCompleteGraphEdge n).symm_apply_apply ⟨x.1, (hE₁ x.1).mp x.2⟩)).symm
  constructor
  · rintro ⟨J, hJ, hImg⟩
    have heq_J : J = (↑) '' (eqvCirc '' I') :=
      (image_eq_image sym2_setOf_mem_injective).mp (hImg.symm.trans hImg₀)
    rwa [← heq_J]
  · intro hG
    exact ⟨(↑) '' (eqvCirc '' I'), hG, hImg₀⟩

/-- `unifOneCycleMatroidCompleteGraph n` is isomorphic to the cycle matroid of `K_n`. -/
theorem unifOneCycleMatroidCompleteGraph_iso_cycleMatroid (n : ℕ) :
    (unifOneCycleMatroidCompleteGraph n).IsIso
      (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).cycleMatroid := by
  rw [unifOneCycleMatroidCompleteGraph_eq_derivedMatroid_rat n]
  exact derivedMatroid_unif_one_iso_cycleMatroid_completeGraph (unif_one_eq_vectorMatroid_rat n)

/-- For `M = unif 1 n`, the cycle matroid of `K_n` on `{C | (unif 1 n).IsCircuit C}` satisfies
`SatisfiesCircuitClosure (unif 1 n) (unifOneCycleMatroidCompleteGraph n)`. -/
theorem unifOne_cycleMatroidCompleteGraph_satisfiesCircuitClosure (n : ℕ) :
    SatisfiesCircuitClosure (unif 1 n) (unifOneCycleMatroidCompleteGraph n) := by
  rw [unifOneCycleMatroidCompleteGraph_eq_derivedMatroid_rat n, unif_one_eq_vectorMatroid_rat n]
  exact derivedMatroid_satisfiesCircuitClosure ℚ (fun _ : Fin n ↦ (1 : ℚ)) Set.univ

/-- Lifting `unif 1 n` by `unifOneCycleMatroidCompleteGraph n` yields the free matroid
`Matroid.freeOn (unif 1 n).E` on `Fin n`. -/
theorem liftMatroid_unifOne_cycleMatroidCompleteGraph_eq_freeOn (n : ℕ) :
    liftMatroid (unif 1 n) (unifOneCycleMatroidCompleteGraph n)
      (unifOne_cycleMatroidCompleteGraph_satisfiesCircuitClosure n) =
        Matroid.freeOn (unif 1 n).E := by
  have h1 := liftMatroid_derivedMatroid_eq_freeOn ℚ (fun _ : Fin n ↦ (1 : ℚ)) Set.univ
  have hv : unif 1 n = vectorMatroid ℚ (fun _ : Fin n ↦ (1 : ℚ)) Set.univ :=
    unif_one_eq_vectorMatroid_rat n
  have hN : unifOneCycleMatroidCompleteGraph n =
      derivedMatroid ℚ (fun _ : Fin n ↦ (1 : ℚ)) Set.univ :=
    unifOneCycleMatroidCompleteGraph_eq_derivedMatroid_rat n
  simp only [hv, hN]
  rw [vectorMatroid_ground]
  exact h1

/-- **Theorem `representable`**: for every finite matroid `M` representable over a field `𝔽` and
every integer `1 ≤ k ≤ M✶.rank`, there exists a rank-`k` matroid `N` on `{C | M.IsCircuit C}`
satisfying `SatisfiesCircuitClosure M N`. -/
theorem representable_lift_existence {M : Matroid α} [M.Finite] (𝔽 : Type*) [Field 𝔽]
    (hM : M.IsRepresentableOver 𝔽) {k : ℕ} (_hk₁ : 1 ≤ k) (hk₂ : k ≤ M✶.rank) :
    ∃ (N : Matroid (Set α)), N.rank = k ∧ SatisfiesCircuitClosure M N := by
  obtain ⟨v, hv⟩ := hM
  let N₀ := derivedMatroid 𝔽 v M.E
  have hN₀ : SatisfiesCircuitClosure M N₀ := by
    rw [hv]; exact derivedMatroid_satisfiesCircuitClosure 𝔽 v M.E
  have hN₀_rank : N₀.rank = M✶.rank := by
    rw [derivedMatroid_rank_eq_dual_rank M.ground_finite, ← hv]
  have : N₀.Finite := hN₀.finite
  refine ⟨N₀.truncation k, ?_, project_satisfiesCircuitClosure hN₀ (N₀.truncation_isQuotient k)⟩
  rw [truncation_rank_eq, hN₀_rank, min_eq_right hk₂]

end Examples

section Converse

/-- **Conjectures `converse` and `converse2` (Section 7)**: for every finite matroid `M` and every
finite lift `K` of `M`, there exists a matroid `N` on `{C | M.IsCircuit C}` satisfying
`SatisfiesCircuitClosure M N` such that `K` is isomorphic to `liftMatroid M N hN`. -/
@[expose]
def LiftConstructionConverseConjecture : Prop :=
  ∀ {α : Type*} (M K : Matroid α) [M.Finite] [K.Finite],
    K.IsLift M →
      ∃ (N : Matroid (Set α)) (hN : SatisfiesCircuitClosure M N),
        K.IsIso (liftMatroid M N hN)

/-- **Section 7 low-rank converse (rank `0`)**: when `M.rank = 0`, every finite lift `K` of `M`
arises from `liftMatroid M N hN` by identifying `{e}` with `e ∈ M.E`. -/
theorem liftConstructionConverse_of_rank_eq_zero {α : Type*} {M K : Matroid α}
    [M.Finite] [K.Finite] (hK : K.IsLift M) (hrk0 : M.rank = 0) :
    ∃ (N : Matroid (Set α)) (hN : SatisfiesCircuitClosure M N),
      K.IsIso (liftMatroid M N hN) := by
  have hq : M.IsQuotient K := hK
  have hsing_circ : ∀ e ∈ M.E, M.IsCircuit ({e} : Set α) := by
    intro e heE
    have hnot : ¬ M.Indep ({e} : Set α) := by
      intro hind
      have h1 : ({e} : Set α).ncard ≤ M.rank := hind.rk_eq_ncard ▸ M.rk_le_rank {e}
      rw [ncard_singleton] at h1
      omega
    rw [isCircuit_iff_forall_ssubset, dep_iff, and_iff_left (singleton_subset_iff.mpr heE),
      and_iff_right hnot]
    intro I hI
    rw [ssubset_singleton_iff.mp hI]
    exact M.empty_indep
  have hcirc_iff : ∀ C : Set α, M.IsCircuit C ↔ ∃ e ∈ M.E, C = {e} := by
    intro C
    refine ⟨fun hC ↦ ?_, fun ⟨e, heE, hEq⟩ ↦ hEq ▸ hsing_circ e heE⟩
    obtain ⟨e, heC⟩ := hC.nonempty
    have heE : e ∈ M.E := hC.subset_ground heC
    exact ⟨e, heE, ((hsing_circ e heE).eq_of_subset_isCircuit hC
      (singleton_subset_iff.mpr heC)).symm⟩
  let N : Matroid (Set α) := K.map (fun e : α ↦ ({e} : Set α)) singleton_injective.injOn
  have hN_ground : N.E = {C | M.IsCircuit C} := by
    ext C
    simp only [N, map_ground, mem_image, mem_ofPred_eq, hcirc_iff, ← hq.ground_eq]
    exact ⟨fun ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩, fun ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩
  have hN : SatisfiesCircuitClosure M N := by
    refine ⟨hN_ground, fun 𝒞' h𝒞' C' hC' hsub ↦ ?_⟩
    obtain ⟨e', he'E, rfl⟩ := (hcirc_iff C').mp hC'
    obtain ⟨C₀, hC₀𝒞', he'C₀⟩ := mem_sUnion.mp (hsub (mem_singleton e'))
    obtain ⟨e₀, _, rfl⟩ := (hcirc_iff C₀).mp (h𝒞'.isCircuit hC₀𝒞')
    have heq_e : e' = e₀ := mem_singleton_iff.mp he'C₀
    subst heq_e
    exact N.mem_closure_of_mem' hC₀𝒞' (hN_ground ▸ hC')
  refine ⟨N, hN, ?_⟩
  have heq : K = liftMatroid M N hN := by
    refine ext_indep (hq.ground_eq.symm.trans (liftMatroid_ground hN).symm) fun X hXE ↦ ?_
    rw [liftMatroid_indep_iff, liftIndepSet_iff, and_iff_right (hq.ground_eq ▸ hXE)]
    have hXfin : X.Finite := K.ground_finite.subset hXE
    have hMrkX : M.rk X = 0 := Nat.eq_zero_of_le_zero ((M.rk_le_rank X).trans_eq hrk0)
    have hX_circ : ∀ C : Set α, (M ↾ X).IsCircuit C ↔ ∃ e ∈ X, C = {e} := by
      intro C
      rw [M.restrict_isCircuit_iff (hq.ground_eq ▸ hXE), hcirc_iff]
      refine ⟨fun ⟨⟨e, _, hEq⟩, hCX⟩ ↦ ⟨e, hCX (hEq ▸ mem_singleton e), hEq⟩,
        fun ⟨e, heX, hEq⟩ ↦ ⟨⟨e, (hq.ground_eq ▸ hXE) heX, hEq⟩,
          hEq ▸ singleton_subset_iff.mpr heX⟩⟩
    constructor
    · intro hKX
      refine ⟨(fun e : α ↦ ({e} : Set α)) '' X, ?_, ?_, ?_⟩
      · rintro _ ⟨e, heX, rfl⟩; exact (hX_circ {e}).mpr ⟨e, heX, rfl⟩
      · rw [map_indep_iff]; exact ⟨X, hKX, rfl⟩
      · rw [hMrkX, zero_add, ncard_image_of_injective _ singleton_injective]
    · rintro ⟨𝒞', h𝒞'_circ, h𝒞'_ind, hcard⟩
      have h𝒞'_sub : 𝒞' ⊆ (fun e : α ↦ ({e} : Set α)) '' X := by
        intro C hC; obtain ⟨e, heX, rfl⟩ := (hX_circ C).mp (h𝒞'_circ C hC); exact ⟨e, heX, rfl⟩
      have h𝒞'_eq : 𝒞' = (fun e : α ↦ ({e} : Set α)) '' X :=
        eq_of_subset_of_ncard_le h𝒞'_sub
          (by rw [ncard_image_of_injective _ singleton_injective]; omega)
          (hXfin.image _)
      rw [h𝒞'_eq, map_indep_iff] at h𝒞'_ind
      obtain ⟨I₀, hI₀, hImg⟩ := h𝒞'_ind
      rw [(image_eq_image singleton_injective).mp hImg]
      exact hI₀
  rw [heq]

/-- **Section 7 low-rank converse (corank `≤ 2`)**: when `M.E.ncard - M.rank ≤ 2`, every finite
lift `K` of `M` arises from `liftMatroid M N hN`. -/
theorem liftConstructionConverse_of_corank_le_two {α : Type*} {M K : Matroid α}
    [M.Finite] [K.Finite] (hK : K.IsLift M) (hcorank : M.E.ncard - M.rank ≤ 2) :
    ∃ (N : Matroid (Set α)) (hN : SatisfiesCircuitClosure M N),
      K.IsIso (liftMatroid M N hN) := by
  have hq : M.IsQuotient K := hK
  have hMrk_le_K : M.rank ≤ K.rank := hq.rank_le
  have hKrk_le_E : K.rank ≤ M.E.ncard := by
    rw [hq.ground_eq, ← rk_ground]; exact rk_le_ncard K.ground_finite
  rcases le_or_gt K.rank (M.rank + 1) with hle1 | hgt1
  · have hel : K.IsElementaryLift M := by
      rw [isElementaryLift_def, isElementaryProjection_def, and_iff_right hq,
        ← K.cast_rank_eq, ← M.cast_rank_eq, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le]
      exact hle1
    obtain ⟨𝒞, h𝒞, hEq⟩ := ((brylawski_theorem M).2 K).mp hel
    refine ⟨linearClassMatroid M 𝒞, linearClassMatroid_satisfiesCircuitClosure h𝒞, ?_⟩
    rw [liftMatroid_linearClassMatroid_eq_elementaryLift h𝒞, ← hEq]
  · have hK_eq_E : K.rank = M.E.ncard := by omega
    have hK_free : K = Matroid.freeOn M.E := by
      obtain ⟨B, hB⟩ := K.exists_isBase
      have hBE : B ⊆ M.E := hq.ground_eq ▸ hB.subset_ground
      have hB_eq : B = M.E := eq_of_subset_of_ncard_le hBE
        (by rw [hB.ncard_eq_rank, hK_eq_E]) M.ground_finite
      have hME_ind : K.Indep M.E := hB_eq ▸ hB.indep
      refine ext_indep hq.ground_eq.symm fun I _ ↦ ?_
      rw [freeOn_indep_iff]
      exact ⟨fun hI ↦ hq.ground_eq ▸ hI.subset_ground, fun hIE ↦ hME_ind.subset hIE⟩
    let N := unifTwoCircuitMatroid M
    let hN := unifTwoCircuitMatroid_satisfiesCircuitClosure M
    let L := liftMatroid M N hN
    obtain ⟨B, hB⟩ := M.exists_isBase
    obtain ⟨h𝒞₀_perf, h𝒞₀_card, _⟩ := findPerfect_of_isBase hB
    let 𝒞₀ := (fun e ↦ M.fundCircuit e B) '' (M.E \ B)
    have h𝒞₀_fin : 𝒞₀.Finite := h𝒞₀_perf.finite
    have h𝒞₀_card' : 𝒞₀.ncard = M.E.ncard - M.rank := h𝒞₀_card
    have h𝒞₀_ind : N.Indep 𝒞₀ := by
      rw [show N = unifOn {C | M.IsCircuit C} 2 from rfl, unifOn_indep_iff,
        ← h𝒞₀_fin.cast_ncard_eq, Nat.cast_le]
      exact ⟨fun C hC ↦ h𝒞₀_perf.isCircuit hC, by omega⟩
    have hME_ind_L : L.Indep M.E := by
      rw [liftMatroid_indep_iff, liftIndepSet_iff]
      refine ⟨Subset.rfl, 𝒞₀, fun C hC ↦ ?_, h𝒞₀_ind, ?_⟩
      · rw [M.restrict_ground_eq_self]; exact h𝒞₀_perf.isCircuit hC
      · rw [rk_ground]; omega
    have hL_free : L = Matroid.freeOn M.E := by
      refine ext_indep (liftMatroid_ground hN) fun I _ ↦ ?_
      rw [freeOn_indep_iff]
      refine ⟨fun hI ↦ ?_, fun hIE ↦ hME_ind_L.subset hIE⟩
      have h := hI.subset_ground
      rw [liftMatroid_ground] at h
      exact h
    refine ⟨N, hN, ?_⟩
    change K.IsIso L
    rw [hK_free, hL_free]

/-- **Conjecture `matroid` (Section 7)**: candidate independent-set construction of `N` on
`{C | M.IsCircuit C}` from a finite lift `K` of a finite matroid `M`. -/
@[expose]
def CandidateLiftMatroidConjecture : Prop :=
  ∀ {α : Type*} (M K : Matroid α) [M.Finite] [K.Finite],
    K.IsLift M →
      let ℐ : Set (Set (Set α)) :=
        {𝒞' | 𝒞' ⊆ {C | M.IsCircuit C} ∧
          ¬ ∃ K' : Matroid α, K'.IsQuotient K ∧ K'.IsLift M ∧
            (∀ C ∈ 𝒞', K'.IsCircuit C) ∧ K.rank - K'.rank < 𝒞'.ncard}
      ∃ (N : Matroid (Set α)) (hN : SatisfiesCircuitClosure M N),
        N.E = {C | M.IsCircuit C} ∧ (∀ 𝒞', N.Indep 𝒞' ↔ 𝒞' ∈ ℐ) ∧
          K.IsIso (liftMatroid M N hN)

end Converse

section DualConstruction

variable {α : Type*}

/-- **Crapo's Elementary Projection Theorem (`Theorem crapo`)**: for any linear subclass `ℋ` of
hyperplanes of a finite matroid `K`, `hℋ.elementaryProjection` is an elementary projection of `K`
whose subset rank drops `K.rk X` by `1` on subsets `X ⊆ K.E` contained only in hyperplanes of `ℋ`
(when `ℋ` is proper), and every elementary projection of `K` arises in this way. -/
theorem crapo_theorem (K : Matroid α) [K.Finite] :
    (∀ ⦃ℋ : Set (Set α)⦄ (hℋ : K.IsLinearSubclass ℋ),
      hℋ.elementaryProjection.IsElementaryProjection K ∧
        ((∃ H, K.IsHyperplane H ∧ H ∉ ℋ) →
          ∀ ⦃X : Set α⦄, X ⊆ K.E →
            hℋ.elementaryProjection.rk X =
              by classical exact
                if ∀ H, K.IsHyperplane H → X ⊆ H → H ∈ ℋ then K.rk X - 1 else K.rk X)) ∧
    ∀ (K' : Matroid α) [K'.Finite],
      K'.IsElementaryProjection K ↔
        ∃ ℋ, ∃ hℋ : K.IsLinearSubclass ℋ, K' = hℋ.elementaryProjection :=
  ⟨fun _ hℋ ↦ ⟨elementaryProjection_isElementaryProjection hℋ,
      fun hproper _ hX ↦ elementaryProjection_rk_eq hℋ hproper hX⟩,
    fun K' _ ↦ K'.isElementaryProjection_iff_exists_isLinearSubclass K⟩

/-- A collection `ℋ'` of hyperplanes of `K` is *perfect* if `ℋ'` is finite,
`K.rk (K.E ∩ ⋂₀ ℋ') + ℋ'.ncard = K.rank`, and no hyperplane in `ℋ'` contains the intersection
(within `K.E`) of the others. -/
@[expose]
def IsPerfectHyperplaneSet (K : Matroid α) (ℋ' : Set (Set α)) : Prop :=
  (∀ H ∈ ℋ', K.IsHyperplane H) ∧ ℋ'.Finite ∧
    K.rk (K.E ∩ ⋂₀ ℋ') + ℋ'.ncard = K.rank ∧
    ∀ H ∈ ℋ', ¬ (K.E ∩ ⋂₀ (ℋ' \ {H}) ⊆ H)

/-- Unfolded characterization of `IsPerfectHyperplaneSet`. -/
lemma isPerfectHyperplaneSet_iff (K : Matroid α) (ℋ' : Set (Set α)) :
    IsPerfectHyperplaneSet K ℋ' ↔
      (∀ H ∈ ℋ', K.IsHyperplane H) ∧ ℋ'.Finite ∧
        K.rk (K.E ∩ ⋂₀ ℋ') + ℋ'.ncard = K.rank ∧
        ∀ H ∈ ℋ', ¬ (K.E ∩ ⋂₀ (ℋ' \ {H}) ⊆ H) := Iff.rfl

/-- Every member of a perfect hyperplane collection of `K` is a hyperplane of `K`. -/
lemma IsPerfectHyperplaneSet.isHyperplane {K : Matroid α} {ℋ' : Set (Set α)}
    (h : IsPerfectHyperplaneSet K ℋ') {H : Set α} (hH : H ∈ ℋ') :
    K.IsHyperplane H := h.1 H hH

/-- A perfect hyperplane collection is finite. -/
lemma IsPerfectHyperplaneSet.finite {K : Matroid α} {ℋ' : Set (Set α)}
    (h : IsPerfectHyperplaneSet K ℋ') : ℋ'.Finite := h.2.1

/-- Additive corank identity `K.rk (K.E ∩ ⋂₀ ℋ') + ℋ'.ncard = K.rank`. -/
lemma IsPerfectHyperplaneSet.rk_sInter_add_ncard_eq {K : Matroid α} {ℋ' : Set (Set α)}
    (h : IsPerfectHyperplaneSet K ℋ') :
    K.rk (K.E ∩ ⋂₀ ℋ') + ℋ'.ncard = K.rank := h.2.2.1

/-- Natural-number subtraction form `K.rk (K.E ∩ ⋂₀ ℋ') = K.rank - ℋ'.ncard`. -/
lemma IsPerfectHyperplaneSet.rk_sInter_eq {K : Matroid α} {ℋ' : Set (Set α)}
    (h : IsPerfectHyperplaneSet K ℋ') :
    K.rk (K.E ∩ ⋂₀ ℋ') = K.rank - ℋ'.ncard := by
  have := h.rk_sInter_add_ncard_eq; omega

/-- No hyperplane in a perfect hyperplane collection contains the intersection of the others. -/
lemma IsPerfectHyperplaneSet.not_sInter_sdiff_subset {K : Matroid α} {ℋ' : Set (Set α)}
    (h : IsPerfectHyperplaneSet K ℋ') {H : Set α} (hH : H ∈ ℋ') :
    ¬ (K.E ∩ ⋂₀ (ℋ' \ {H}) ⊆ H) := h.2.2.2 H hH

private lemma compl_injOn_subset_ground (E : Set α) :
    InjOn (fun H : Set α ↦ E \ H) {H | H ⊆ E} := by
  intro H₁ hH₁ H₂ hH₂ heq
  dsimp only at heq
  rw [← sdiff_sdiff_cancel_left hH₁, heq, sdiff_sdiff_cancel_left hH₂]

private lemma sUnion_compl_image_eq (E : Set α) (ℋ' : Set (Set α)) :
    ⋃₀ ((fun H ↦ E \ H) '' ℋ') = E \ (E ∩ ⋂₀ ℋ') := by
  ext x
  simp only [mem_sUnion, mem_image, exists_exists_and_eq_and, mem_sdiff, mem_inter_iff, mem_sInter]
  constructor
  · rintro ⟨H, hH, hxE, hxH⟩; exact ⟨hxE, fun ⟨_, hall⟩ ↦ hxH (hall H hH)⟩
  · rintro ⟨hxE, hnot⟩
    by_contra! hall
    exact hnot ⟨hxE, fun H hH ↦ hall H hH hxE⟩

/-- **Hyperplane-circuit perfection duality (Section 8)**: in a finite matroid `K`, `ℋ'` is a
perfect collection of hyperplanes of `K` if and only if every `H ∈ ℋ'` satisfies `H ⊆ K.E` and
`{K.E \ H | H ∈ ℋ'}` is a perfect collection of circuits of `K✶`. -/
theorem isPerfectHyperplaneSet_iff_compl_isPerfectCircuitSet_dual (K : Matroid α) [K.Finite]
    (ℋ' : Set (Set α)) :
    IsPerfectHyperplaneSet K ℋ' ↔
      (∀ H ∈ ℋ', H ⊆ K.E) ∧ IsPerfectCircuitSet K✶ ((fun H ↦ K.E \ H) '' ℋ') := by
  let 𝒞' := (fun H ↦ K.E \ H) '' ℋ'
  have hU_eq : ⋃₀ 𝒞' = K.E \ (K.E ∩ ⋂₀ ℋ') := sUnion_compl_image_eq K.E ℋ'
  have hU_sub : ⋃₀ 𝒞' ⊆ K.E := hU_eq ▸ sdiff_subset
  have hU_fin : (⋃₀ ((fun H ↦ K.E \ H) '' ℋ')).Finite := K.ground_finite.subset hU_sub
  have hcompl_U : K.E \ ⋃₀ 𝒞' = K.E ∩ ⋂₀ ℋ' := by
    rw [hU_eq, sdiff_sdiff_cancel_left inter_subset_left]
  refine ⟨fun h ↦ ?_, fun ⟨hsubE, h𝒞'⟩ ↦ ?_⟩
  · have hsubE : ∀ H ∈ ℋ', H ⊆ K.E := fun H hH ↦ (h.isHyperplane hH).subset_ground
    have hcard_eq : ((fun H ↦ K.E \ H) '' ℋ').ncard = ℋ'.ncard :=
      ((compl_injOn_subset_ground K.E).mono (show ℋ' ⊆ {H | H ⊆ K.E} from hsubE)).ncard_image
    have hdual := K.dual_rk_add_rank hU_sub
    rw [hcompl_U] at hdual
    change K✶.rk (⋃₀ ((fun H ↦ K.E \ H) '' ℋ')) + K.rank =
      K.rk (K.E ∩ ⋂₀ ℋ') + (⋃₀ ((fun H ↦ K.E \ H) '' ℋ')).ncard at hdual
    have h1 := h.rk_sInter_add_ncard_eq
    refine ⟨hsubE, ⟨?_, h.finite.image _, hU_fin, by omega, ?_⟩⟩
    · rintro _ ⟨H, hH, rfl⟩
      exact (isHyperplane_iff_compl_isCocircuit.mp (h.isHyperplane hH)).1
    · rintro _ ⟨H, hH, rfl⟩ hsub
      have hsdiff_eq : 𝒞' \ {K.E \ H} = (fun H' ↦ K.E \ H') '' (ℋ' \ {H}) := by
        ext C; simp only [𝒞', mem_sdiff, mem_image, mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨H', hH', rfl⟩, hne⟩
          exact ⟨H', ⟨hH', fun hEq ↦ hne (congrArg (fun Z ↦ K.E \ Z) hEq)⟩, rfl⟩
        · rintro ⟨H', ⟨hH', hne⟩, rfl⟩
          exact ⟨⟨H', hH', rfl⟩, fun hEq ↦ hne ((compl_injOn_subset_ground K.E)
            (hsubE H' hH') (hsubE H hH) hEq)⟩
      rw [hsdiff_eq, sUnion_compl_image_eq] at hsub
      refine h.not_sInter_sdiff_subset hH fun x ⟨hxE, hxInter⟩ ↦ ?_
      by_contra hxH
      exact (hsub ⟨hxE, hxH⟩).2 ⟨hxE, hxInter⟩
  · have hcard_eq : ((fun H ↦ K.E \ H) '' ℋ').ncard = ℋ'.ncard :=
      ((compl_injOn_subset_ground K.E).mono (show ℋ' ⊆ {H | H ⊆ K.E} from hsubE)).ncard_image
    have hdual := K.dual_rk_add_rank hU_sub
    rw [hcompl_U] at hdual
    change K✶.rk (⋃₀ ((fun H ↦ K.E \ H) '' ℋ')) + K.rank =
      K.rk (K.E ∩ ⋂₀ ℋ') + (⋃₀ ((fun H ↦ K.E \ H) '' ℋ')).ncard at hdual
    have h1 := h𝒞'.sUnion_ncard_eq
    change (⋃₀ ((fun H ↦ K.E \ H) '' ℋ')).ncard =
      K✶.rk (⋃₀ ((fun H ↦ K.E \ H) '' ℋ')) + ((fun H ↦ K.E \ H) '' ℋ').ncard at h1
    have hfinℋ' : ℋ'.Finite :=
      K.ground_finite.powerset.subset fun H hH ↦ hsubE H hH
    refine ⟨fun H hH ↦ isHyperplane_iff_compl_isCocircuit.mpr
      ⟨h𝒞'.isCircuit ⟨H, hH, rfl⟩, hsubE H hH⟩, hfinℋ', by omega,
      fun H hH hsub ↦ ?_⟩
    refine h𝒞'.not_subset_sUnion_sdiff ⟨H, hH, rfl⟩ ?_
    have hsdiff_eq : 𝒞' \ {K.E \ H} = (fun H' ↦ K.E \ H') '' (ℋ' \ {H}) := by
      ext C; simp only [𝒞', mem_sdiff, mem_image, mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨H', hH', rfl⟩, hne⟩
        exact ⟨H', ⟨hH', fun hEq ↦ hne (congrArg (fun Z ↦ K.E \ Z) hEq)⟩, rfl⟩
      · rintro ⟨H', ⟨hH', hne⟩, rfl⟩
        exact ⟨⟨H', hH', rfl⟩, fun hEq ↦ hne ((compl_injOn_subset_ground K.E)
          (hsubE H' hH') (hsubE H hH) hEq)⟩
    rw [hsdiff_eq, sUnion_compl_image_eq]
    exact fun x ⟨hxE, hxH⟩ ↦ ⟨hxE, fun hxInter ↦ hxH (hsub hxInter)⟩

/-- Condition `(*)` in the dual setting (Theorems `dual main` and `dual construction`):
`N.E = {H | K.IsHyperplane H}`, and whenever `ℋ'` is a perfect collection of hyperplanes of `K`
and `H` is a hyperplane of `K` containing `K.E ∩ ⋂₀ ℋ'`, `H ∈ N.closure ℋ'`. -/
@[expose]
def SatisfiesHyperplaneClosure {α : Type*} (K : Matroid α) (N : Matroid (Set α)) : Prop :=
  N.E = {H | K.IsHyperplane H} ∧
    ∀ ⦃ℋ' : Set (Set α)⦄, IsPerfectHyperplaneSet K ℋ' →
      ∀ ⦃H : Set α⦄, K.IsHyperplane H → K.E ∩ ⋂₀ ℋ' ⊆ H → H ∈ N.closure ℋ'

/-- Unfolded characterization of `SatisfiesHyperplaneClosure`. -/
lemma satisfiesHyperplaneClosure_iff {α : Type*} (K : Matroid α) (N : Matroid (Set α)) :
    SatisfiesHyperplaneClosure K N ↔
      N.E = {H | K.IsHyperplane H} ∧
        ∀ ⦃ℋ' : Set (Set α)⦄, IsPerfectHyperplaneSet K ℋ' →
          ∀ ⦃H : Set α⦄, K.IsHyperplane H → K.E ∩ ⋂₀ ℋ' ⊆ H → H ∈ N.closure ℋ' := Iff.rfl

/-- Ground-set identity `N.E = {H | K.IsHyperplane H}`. -/
lemma SatisfiesHyperplaneClosure.ground_eq {K : Matroid α} {N : Matroid (Set α)}
    (hN : SatisfiesHyperplaneClosure K N) :
    N.E = {H | K.IsHyperplane H} := hN.1

/-- Closure membership consequence of `SatisfiesHyperplaneClosure`. -/
lemma SatisfiesHyperplaneClosure.mem_closure {K : Matroid α} {N : Matroid (Set α)}
    (hN : SatisfiesHyperplaneClosure K N) {ℋ' : Set (Set α)}
    (hℋ' : IsPerfectHyperplaneSet K ℋ') {H : Set α} (hH : K.IsHyperplane H)
    (hsub : K.E ∩ ⋂₀ ℋ' ⊆ H) : H ∈ N.closure ℋ' := hN.2 hℋ' hH hsub

/-- When `K` is finite and `SatisfiesHyperplaneClosure K N`, `N` is finite. -/
lemma SatisfiesHyperplaneClosure.finite {K : Matroid α} [K.Finite] {N : Matroid (Set α)}
    (hN : SatisfiesHyperplaneClosure K N) : N.Finite :=
  ⟨hN.ground_eq ▸ K.ground_finite.powerset.subset fun _ hH ↦ hH.subset_ground⟩

private noncomputable def dualCircuitMatroid (K : Matroid α) (N : Matroid (Set α)) :
    Matroid (Set α) :=
  (N.comap (fun C : Set α ↦ K.E \ C)) ↾ {C | K✶.IsCircuit C}

private lemma dualCircuitMatroid_indep_iff (K : Matroid α) {N : Matroid (Set α)}
    (_hN : N.E = {H | K.IsHyperplane H}) {𝒞' : Set (Set α)} :
    (dualCircuitMatroid K N).Indep 𝒞' ↔
      𝒞' ⊆ {C | K✶.IsCircuit C} ∧ N.Indep ((fun C ↦ K.E \ C) '' 𝒞') := by
  rw [dualCircuitMatroid, restrict_indep_iff, comap_indep_iff, and_comm]
  refine and_congr_right fun h𝒞' ↦ ?_
  have hinj : InjOn (fun C ↦ K.E \ C) 𝒞' :=
    (compl_injOn_subset_ground K.E).mono fun C hC ↦ (h𝒞' hC).subset_ground
  exact and_iff_left hinj

private noncomputable def dualCircuitIso (K : Matroid α) {N : Matroid (Set α)}
    (hN : N.E = {H | K.IsHyperplane H}) :
    (dualCircuitMatroid K N).Iso N :=
  let eqv : (dualCircuitMatroid K N).E ≃ N.E :=
    { toFun := fun C ↦ ⟨K.E \ C.1, by
        have hH : K.IsHyperplane (K.E \ C.1) := (isCocircuit_iff_compl_isHyperplane.mp C.2).1
        rw [hN]; exact hH⟩
      invFun := fun H ↦ ⟨K.E \ H.1, by
        have hHmem : H.1 ∈ {H | K.IsHyperplane H} := hN ▸ H.2
        exact (isHyperplane_iff_compl_isCocircuit.mp hHmem).1⟩
      left_inv := fun C ↦ Subtype.ext (sdiff_sdiff_cancel_left C.2.subset_ground)
      right_inv := fun H ↦ Subtype.ext (by
        have hHmem : H.1 ∈ {H | K.IsHyperplane H} := hN ▸ H.2
        exact sdiff_sdiff_cancel_left hHmem.subset_ground) }
  Iso.ofForallIndep eqv fun ℐ ↦ by
    have hsub : ((↑) '' ℐ : Set (Set α)) ⊆ {C | K✶.IsCircuit C} := by
      rintro _ ⟨C, _, rfl⟩; exact C.2
    rw [dualCircuitMatroid_indep_iff K hN, and_iff_right hsub]
    have himg :
        (fun C ↦ K.E \ C) '' ((↑) '' ℐ : Set (Set α)) = ((↑) '' (eqv '' ℐ) : Set (Set α)) := by
      ext H; constructor
      · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩; exact ⟨eqv C, ⟨C, hC, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩; exact ⟨C.1, ⟨C, hC, rfl⟩, rfl⟩
    rw [himg]

private lemma dualCircuitMatroid_rk_eq (K : Matroid α) {N : Matroid (Set α)}
    (hN : N.E = {H | K.IsHyperplane H}) {𝒞' : Set (Set α)}
    (h𝒞' : 𝒞' ⊆ {C | K✶.IsCircuit C}) :
    (dualCircuitMatroid K N).rk 𝒞' = N.rk ((fun C ↦ K.E \ C) '' 𝒞') := by
  let he := dualCircuitIso K hN
  have he_val : ∀ (C : Set α) (hC : K✶.IsCircuit C), (he.toEquiv ⟨C, hC⟩).1 = K.E \ C :=
    fun _ _ ↦ rfl
  have himg : he.image 𝒞' = (fun C ↦ K.E \ C) '' 𝒞' := by
    ext H
    simp only [Iso.image_def, mem_image, mem_preimage, Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, ⟨C, hC, hC𝒞', hEq⟩, rfl⟩
      exact ⟨C, hC𝒞', (he_val C hC).symm.trans (congrArg Subtype.val hEq)⟩
    · rintro ⟨C, hC𝒞', rfl⟩
      have hC : K✶.IsCircuit C := h𝒞' hC𝒞'
      have hH : K.IsHyperplane (K.E \ C) := (isCocircuit_iff_compl_isHyperplane.mp hC).1
      have hH_N : K.E \ C ∈ N.E := by rw [hN]; exact hH
      have heq : he.toEquiv ⟨C, hC⟩ = ⟨K.E \ C, hH_N⟩ := Subtype.ext (he_val C hC)
      exact ⟨K.E \ C, hH_N, ⟨C, hC, hC𝒞', heq⟩, rfl⟩
  rw [← himg, he.rk_image h𝒞']

private lemma dualCircuitMatroid_rank_eq (K : Matroid α) {N : Matroid (Set α)}
    (hN : N.E = {H | K.IsHyperplane H}) :
    (dualCircuitMatroid K N).rank = N.rank :=
  (dualCircuitIso K hN).rank_eq

private lemma dualCircuitMatroid_satisfiesCircuitClosure (K : Matroid α) [K.Finite]
    {N : Matroid (Set α)} (hN : SatisfiesHyperplaneClosure K N) :
    SatisfiesCircuitClosure K✶ (dualCircuitMatroid K N) := by
  have : N.Finite := hN.finite
  let N' := dualCircuitMatroid K N
  have : N'.Finite := ⟨K.ground_finite.powerset.subset fun _ hC ↦ hC.subset_ground⟩
  refine ⟨rfl, fun 𝒞' h𝒞' C hC hsub ↦ ?_⟩
  have h𝒞'_E : 𝒞' ⊆ {D | K✶.IsCircuit D} := fun D hD ↦ h𝒞'.isCircuit hD
  let ℋ' := (fun D ↦ K.E \ D) '' 𝒞'
  have h𝒞'_eq : (fun H ↦ K.E \ H) '' ℋ' = 𝒞' := by
    ext D; simp only [ℋ', mem_image, exists_exists_and_eq_and]
    refine ⟨?_, fun hD ↦ ?_⟩
    · rintro ⟨D', hD', hEq⟩
      have hsubD' : D' ⊆ K.E := (h𝒞'_E hD').subset_ground
      rw [sdiff_sdiff_cancel_left hsubD'] at hEq
      rw [← hEq]
      exact hD'
    · have hsubD : D ⊆ K.E := (h𝒞'_E hD).subset_ground
      exact ⟨D, hD, sdiff_sdiff_cancel_left hsubD⟩
  have hℋ'_perf : IsPerfectHyperplaneSet K ℋ' := by
    rw [isPerfectHyperplaneSet_iff_compl_isPerfectCircuitSet_dual K, h𝒞'_eq]
    refine ⟨?_, h𝒞'⟩
    rintro _ ⟨D, hD, rfl⟩
    exact sdiff_subset
  let H := K.E \ C
  have hH : K.IsHyperplane H := (isCocircuit_iff_compl_isHyperplane.mp hC).1
  have hH_sub : K.E ∩ ⋂₀ ℋ' ⊆ H := by
    intro x ⟨hxE, hxInter⟩
    refine ⟨hxE, fun hxC ↦ ?_⟩
    obtain ⟨D, hD, hxD⟩ := mem_sUnion.mp (hsub hxC)
    exact (hxInter (K.E \ D) ⟨D, hD, rfl⟩).2 hxD
  have hH_cl : H ∈ N.closure ℋ' := hN.mem_closure hℋ'_perf hH hH_sub
  have hℋ'_E : ℋ' ⊆ N.E := hN.ground_eq ▸ fun H' hH' ↦ hℋ'_perf.isHyperplane hH'
  have hH_E : H ∈ N.E := hN.ground_eq ▸ hH
  have hrk_N : N.rk (insert H ℋ') = N.rk ℋ' :=
    (N.mem_closure_iff_rk_insert_eq (N.isRkFinite_set ℋ') hH_E).mp hH_cl
  have hins_img : (fun D ↦ K.E \ D) '' insert C 𝒞' = insert H ℋ' := image_insert_eq
  rw [N'.mem_closure_iff_rk_insert_eq (N'.isRkFinite_set 𝒞') hC,
    dualCircuitMatroid_rk_eq K hN.ground_eq (insert_subset hC h𝒞'_E),
    dualCircuitMatroid_rk_eq K hN.ground_eq h𝒞'_E, hins_img, hrk_N]

/-- **The Dual Projection Matroid `K_N` (Theorems `dual construction` and `dual main`)**:
for a finite matroid `K` and a matroid `N` on `{H | K.IsHyperplane H}` satisfying
`SatisfiesHyperplaneClosure K N`, `dualProjectionMatroid K N hN` is defined via Whitney duality
as `(liftMatroid K✶ N' hN')✶`. -/
noncomputable def dualProjectionMatroid (K : Matroid α) (N : Matroid (Set α)) [K.Finite]
    (hN : SatisfiesHyperplaneClosure K N) : Matroid α :=
  (liftMatroid K✶ (dualCircuitMatroid K N) (dualCircuitMatroid_satisfiesCircuitClosure K hN))✶

/-- Ground set of `dualProjectionMatroid K N hN`. -/
@[simp, grind =]
theorem dualProjectionMatroid_ground (K : Matroid α) (N : Matroid (Set α)) [K.Finite]
    (hN : SatisfiesHyperplaneClosure K N) :
    (dualProjectionMatroid K N hN).E = K.E := by
  rw [dualProjectionMatroid, dual_ground, liftMatroid_ground, dual_ground]

/-- `dualProjectionMatroid K N hN` is finite when `K` is finite. -/
instance instFiniteDualProjectionMatroid (K : Matroid α) (N : Matroid (Set α)) [K.Finite]
    (hN : SatisfiesHyperplaneClosure K N) :
    (dualProjectionMatroid K N hN).Finite :=
  ⟨by rw [dualProjectionMatroid_ground]; exact K.ground_finite⟩

/-- `dualProjectionMatroid K N hN` is a projection (quotient) of `K`. -/
theorem dualProjectionMatroid_isProjection (K : Matroid α) (N : Matroid (Set α)) [K.Finite]
    (hN : SatisfiesHyperplaneClosure K N) :
    (dualProjectionMatroid K N hN).IsQuotient K := by
  have hlift := liftMatroid_isLift (dualCircuitMatroid_satisfiesCircuitClosure K hN)
  rw [isLift_def, isQuotient_dual_iff, dual_dual] at hlift
  exact hlift

/-- Ambient rank relation `(dualProjectionMatroid K N hN).rank + N.rank = K.rank`. -/
theorem dualProjectionMatroid_rank_eq (K : Matroid α) (N : Matroid (Set α)) [K.Finite]
    (hN : SatisfiesHyperplaneClosure K N) :
    (dualProjectionMatroid K N hN).rank + N.rank = K.rank := by
  let L := liftMatroid K✶ (dualCircuitMatroid K N) (dualCircuitMatroid_satisfiesCircuitClosure K hN)
  have h1 := (dualProjectionMatroid K N hN).rank_add_dual_rank
  have hdual_eq : (dualProjectionMatroid K N hN)✶ = L := dual_dual L
  rw [hdual_eq, dualProjectionMatroid_ground] at h1
  have h2 : L.rank = K✶.rank + (dualCircuitMatroid K N).rank :=
    liftMatroid_rank_eq (dualCircuitMatroid_satisfiesCircuitClosure K hN)
  have h3 := dualCircuitMatroid_rank_eq K hN.ground_eq
  have h4 := K.rank_add_dual_rank
  omega

/-- **Theorem `dual construction`**: for every finite matroid `K`, every matroid `N` on
`{H | K.IsHyperplane H}` satisfying `SatisfiesHyperplaneClosure K N`, and every `X ⊆ K.E`,
`(dualProjectionMatroid K N hN).rk X + N.rank = K.rk X + N.rk {H | K.IsHyperplane H ∧ X ⊆ H}`. -/
theorem dual_construction (K : Matroid α) (N : Matroid (Set α)) [K.Finite]
    (hN : SatisfiesHyperplaneClosure K N) {X : Set α} (hX : X ⊆ K.E) :
    (dualProjectionMatroid K N hN).rk X + N.rank =
      K.rk X + N.rk {H | K.IsHyperplane H ∧ X ⊆ H} := by
  let L := liftMatroid K✶ (dualCircuitMatroid K N) (dualCircuitMatroid_satisfiesCircuitClosure K hN)
  have hdual_eq : (dualProjectionMatroid K N hN)✶ = L := dual_dual L
  have hsubE : K.E \ X ⊆ (dualProjectionMatroid K N hN).E := by
    rw [dualProjectionMatroid_ground]; exact sdiff_subset
  have hdual_KN := (dualProjectionMatroid K N hN).dual_rk_add_rank hsubE
  rw [hdual_eq, dualProjectionMatroid_ground, sdiff_sdiff_cancel_left hX] at hdual_KN
  have hL_rk : L.rk (K.E \ X) =
      K✶.rk (K.E \ X) + (dualCircuitMatroid K N).rk {C | (K✶ ↾ (K.E \ X)).IsCircuit C} :=
    liftMatroid_rk_eq (dualCircuitMatroid_satisfiesCircuitClosure K hN)
      (sdiff_subset : K.E \ X ⊆ K✶.E)
  have hdual_K := K.dual_rk_add_rank (sdiff_subset : K.E \ X ⊆ K.E)
  rw [sdiff_sdiff_cancel_left hX] at hdual_K
  have hcirc_sub : {C | (K✶ ↾ (K.E \ X)).IsCircuit C} ⊆ {C | K✶.IsCircuit C} := fun C hC ↦
    ((K✶.restrict_isCircuit_iff (sdiff_subset : K.E \ X ⊆ K✶.E)).mp hC).1
  have himg_eq :
      (fun C ↦ K.E \ C) '' {C | (K✶ ↾ (K.E \ X)).IsCircuit C} =
        {H | K.IsHyperplane H ∧ X ⊆ H} := by
    ext H
    simp only [mem_image, mem_ofPred_eq, K✶.restrict_isCircuit_iff (sdiff_subset : K.E \ X ⊆ K✶.E)]
    refine ⟨?_, ?_⟩
    · rintro ⟨C, ⟨hC, hCsub⟩, rfl⟩
      refine ⟨(isCocircuit_iff_compl_isHyperplane.mp hC).1, fun x hxX ↦ ⟨hX hxX, fun hxC ↦ ?_⟩⟩
      exact (hCsub hxC).2 hxX
    · rintro ⟨hH, hXH⟩
      refine ⟨K.E \ H, ⟨(isHyperplane_iff_compl_isCocircuit.mp hH).1, fun x hx ↦
        ⟨hx.1, fun hxX ↦ hx.2 (hXH hxX)⟩⟩, sdiff_sdiff_cancel_left hH.subset_ground⟩
  have hN'_rk :
      (dualCircuitMatroid K N).rk {C | (K✶ ↾ (K.E \ X)).IsCircuit C} =
        N.rk {H | K.IsHyperplane H ∧ X ⊆ H} := by
    rw [dualCircuitMatroid_rk_eq K hN.ground_eq hcirc_sub, himg_eq]
  have hrank := dualProjectionMatroid_rank_eq K N hN
  omega

/-- **Theorem `dual main`**: restatement of `dual_construction` establishing that
`dualProjectionMatroid K N hN` is a projection of `K` with rank drop `N.rank` and subset rank
formula `(dualProjectionMatroid K N hN).rk X + N.rank =
  K.rk X + N.rk {H | K.IsHyperplane H ∧ X ⊆ H}`. -/
theorem dual_main (K : Matroid α) (N : Matroid (Set α)) [K.Finite]
    (hN : SatisfiesHyperplaneClosure K N) :
    (dualProjectionMatroid K N hN).IsQuotient K ∧
      (dualProjectionMatroid K N hN).rank + N.rank = K.rank ∧
      ∀ ⦃X : Set α⦄, X ⊆ K.E →
        (dualProjectionMatroid K N hN).rk X + N.rank =
          K.rk X + N.rk {H | K.IsHyperplane H ∧ X ⊆ H} :=
  ⟨dualProjectionMatroid_isProjection K N hN,
    dualProjectionMatroid_rank_eq K N hN,
    fun _ hX ↦ dual_construction K N hN hX⟩

/-- The rank-`min 2 |ℋ(K)|` uniform matroid on `{H | K.IsHyperplane H}`. -/
@[expose]
def unifTwoHyperplaneMatroid (K : Matroid α) : Matroid (Set α) :=
  unifOn {H | K.IsHyperplane H} 2

/-- Ground set of `unifTwoHyperplaneMatroid K`. -/
@[simp, grind =]
lemma unifTwoHyperplaneMatroid_ground (K : Matroid α) :
    (unifTwoHyperplaneMatroid K).E = {H | K.IsHyperplane H} := rfl

/-- Rank formula for `unifTwoHyperplaneMatroid K` when `K` is finite. -/
theorem unifTwoHyperplaneMatroid_rank_eq (K : Matroid α) [K.Finite] :
    (unifTwoHyperplaneMatroid K).rank = min 2 {H | K.IsHyperplane H}.ncard := by
  have hfin : ({H | K.IsHyperplane H} : Set (Set α)).Finite :=
    K.ground_finite.powerset.subset fun _ hH ↦ hH.subset_ground
  rw [← rk_ground, unifTwoHyperplaneMatroid_ground, unifTwoHyperplaneMatroid,
    unifOn_rk_eq hfin 2 _, inter_self, min_comm]

/-- For every matroid `K`, `unifTwoHyperplaneMatroid K` satisfies
`SatisfiesHyperplaneClosure K N`. -/
theorem unifTwoHyperplaneMatroid_satisfiesHyperplaneClosure (K : Matroid α) :
    SatisfiesHyperplaneClosure K (unifTwoHyperplaneMatroid K) := by
  let N := unifTwoHyperplaneMatroid K
  refine ⟨rfl, fun ℋ' hℋ' H hH hsub ↦ ?_⟩
  have hℋ'_E : ℋ' ⊆ N.E := fun H' hH' ↦ hℋ'.isHyperplane hH'
  have hHE : H ∈ N.E := hH
  by_cases hHmem : H ∈ ℋ'
  · exact N.mem_closure_of_mem' hHmem hHE
  · have hge2 : 2 ≤ ℋ'.ncard := by
      by_contra hlt2
      interval_cases hcard : ℋ'.ncard
      · have hEmp : ℋ' = ∅ := (ncard_eq_zero hℋ'.finite).mp hcard
        rw [hEmp, sInter_empty, inter_univ] at hsub
        exact not_ssubset_of_subset hsub hH.ssubset_ground
      · obtain ⟨H₀, rfl⟩ := ncard_eq_one.mp hcard
        have hH₀ : K.IsHyperplane H₀ := hℋ'.isHyperplane (mem_singleton H₀)
        rw [sInter_singleton, inter_eq_right.mpr hH₀.subset_ground] at hsub
        have hEq : H₀ = H :=
          (isHyperplane_def.mp hH₀).eq_of_le ⟨hH.isFlat, hH.ssubset_ground⟩ hsub
        exact hHmem (hEq ▸ mem_singleton H₀)
    obtain ⟨I, hI_sub, hI_card⟩ := exists_subset_ncard_eq_of_finite hℋ'.finite hge2
    have hI_fin : I.Finite := hℋ'.finite.subset hI_sub
    have hI_ind : N.Indep I := by
      rw [show N = unifOn {H | K.IsHyperplane H} 2 from rfl, unifOn_indep_iff,
        ← hI_fin.cast_ncard_eq, Nat.cast_le]
      exact ⟨hI_sub.trans hℋ'_E, hI_card.le⟩
    have hnot_ind : ¬ N.Indep (insert H I) := by
      rw [show N = unifOn {H | K.IsHyperplane H} 2 from rfl, unifOn_indep_iff,
        ← (hI_fin.insert H).cast_ncard_eq, Nat.cast_le,
        ncard_insert_of_notMem (fun h ↦ hHmem (hI_sub h)) hI_fin, hI_card]
      omega
    have hcl : H ∈ N.closure I :=
      hI_ind.mem_closure_iff.mpr (Or.inl ⟨hnot_ind, insert_subset hHE (hI_sub.trans hℋ'_E)⟩)
    exact N.closure_subset_closure hI_sub hcl

private lemma compl_hyperplane_loops_eq_dualCircuit_loops (K : Matroid α)
    {N : Matroid (Set α)} (hN : N.E = {H | K.IsHyperplane H}) :
    (fun H ↦ K.E \ H) '' {H | K.IsHyperplane H ∧ N.IsLoop H} =
      {C | K✶.IsCircuit C ∧ (dualCircuitMatroid K N).IsLoop C} := by
  have hloop_iff : ∀ (M : Matroid (Set α)) (x : Set α),
      M.IsLoop x ↔ x ∈ M.E ∧ ¬ M.Indep {x} := fun M x ↦
    ⟨fun hL ↦ ⟨hL.mem_ground, hL.not_indep_of_mem (mem_singleton x)⟩,
      fun ⟨hxE, hnot⟩ ↦ (M.isLoop_or_isNonloop x hxE).resolve_right fun hnl ↦ hnot hnl.indep⟩
  ext C
  simp only [mem_image, mem_ofPred_eq, hloop_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨H, ⟨hH, _, hnot_ind⟩, rfl⟩
    have hC : K✶.IsCircuit (K.E \ H) := (isHyperplane_iff_compl_isCocircuit.mp hH).1
    refine ⟨hC, hC, fun hind ↦ hnot_ind ?_⟩
    rw [dualCircuitMatroid_indep_iff K hN, image_singleton,
      sdiff_sdiff_cancel_left hH.subset_ground] at hind
    exact hind.2
  · rintro ⟨hC, _, hnot_ind⟩
    refine ⟨K.E \ C, ⟨(isCocircuit_iff_compl_isHyperplane.mp hC).1, ?_, fun hind ↦ hnot_ind ?_⟩,
      sdiff_sdiff_cancel_left hC.subset_ground⟩
    · rw [hN]; exact (isCocircuit_iff_compl_isHyperplane.mp hC).1
    · rw [dualCircuitMatroid_indep_iff K hN, image_singleton]
      exact ⟨singleton_subset_iff.mpr hC, hind⟩

/-- When `SatisfiesHyperplaneClosure K N` and `N.rank ≤ 1`, `{H | K.IsHyperplane H ∧ N.IsLoop H}`
is a linear subclass of hyperplanes of `K`. -/
theorem isLinearSubclass_loops_of_rank_le_one {K : Matroid α} [K.Finite] {N : Matroid (Set α)}
    (hN : SatisfiesHyperplaneClosure K N) (hrk : N.rank ≤ 1) :
    K.IsLinearSubclass {H | K.IsHyperplane H ∧ N.IsLoop H} := by
  rw [Matroid.isLinearSubclass_iff_compl_isLinearClass_dual,
    compl_hyperplane_loops_eq_dualCircuit_loops K hN.ground_eq]
  refine ⟨fun _ h ↦ h.1.subset_ground, ?_⟩
  have hrk' : (dualCircuitMatroid K N).rank ≤ 1 :=
    (dualCircuitMatroid_rank_eq K hN.ground_eq).trans_le hrk
  exact isLinearClass_loops_of_rank_le_one (dualCircuitMatroid_satisfiesCircuitClosure K hN) hrk'

/-- Rank-`1` specialization of `isLinearSubclass_loops_of_rank_le_one`. -/
theorem isLinearSubclass_loops_of_rank_eq_one {K : Matroid α} [K.Finite] {N : Matroid (Set α)}
    (hN : SatisfiesHyperplaneClosure K N) (hrk : N.rank = 1) :
    K.IsLinearSubclass {H | K.IsHyperplane H ∧ N.IsLoop H} :=
  isLinearSubclass_loops_of_rank_le_one hN hrk.le

/-- When `SatisfiesHyperplaneClosure K N` and `N.rank ≤ 1`, `dualProjectionMatroid K N hN`
coincides with Crapo's elementary projection for `{H | K.IsHyperplane H ∧ N.IsLoop H}`. -/
theorem dualProjectionMatroid_eq_elementaryProjection_of_rank_le_one {K : Matroid α} [K.Finite]
    {N : Matroid (Set α)} (hN : SatisfiesHyperplaneClosure K N) (hrk : N.rank ≤ 1) :
    dualProjectionMatroid K N hN =
      (isLinearSubclass_loops_of_rank_le_one hN hrk).elementaryProjection := by
  refine congrArg Matroid.dual ?_
  have hrk' : (dualCircuitMatroid K N).rank ≤ 1 :=
    (dualCircuitMatroid_rank_eq K hN.ground_eq).trans_le hrk
  have heq := liftMatroid_eq_elementaryLift_of_rank_le_one
    (dualCircuitMatroid_satisfiesCircuitClosure K hN) hrk'
  convert heq using 2
  exact compl_hyperplane_loops_eq_dualCircuit_loops K hN.ground_eq

/-- Rank-`1` specialization of `dualProjectionMatroid_eq_elementaryProjection_of_rank_le_one`. -/
theorem dualProjectionMatroid_eq_elementaryProjection_of_rank_eq_one {K : Matroid α} [K.Finite]
    {N : Matroid (Set α)} (hN : SatisfiesHyperplaneClosure K N) (hrk : N.rank = 1) :
    dualProjectionMatroid K N hN =
      (isLinearSubclass_loops_of_rank_eq_one hN hrk).elementaryProjection :=
  dualProjectionMatroid_eq_elementaryProjection_of_rank_le_one hN hrk.le

/-- **Conjecture `dual matroid` (Section 8)**: candidate independent-set construction of `N` on
`{H | K.IsHyperplane H}` from a finite projection `M` of a finite matroid `K`. -/
@[expose]
def CandidateProjectionMatroidConjecture : Prop :=
  ∀ {α : Type*} (K M : Matroid α) [K.Finite] [M.Finite],
    M.IsQuotient K →
      let ℐ : Set (Set (Set α)) :=
        {ℋ' | ℋ' ⊆ {H | K.IsHyperplane H} ∧
          ¬ ∃ K' : Matroid α, K'.IsQuotient K ∧ K'.IsLift M ∧
            (∀ H ∈ ℋ', K'.IsHyperplane H) ∧ K'.rank - M.rank < ℋ'.ncard}
      ∃ (N : Matroid (Set α)) (hN : SatisfiesHyperplaneClosure K N),
        N.E = {H | K.IsHyperplane H} ∧ (∀ ℋ', N.Indep ℋ' ↔ ℋ' ∈ ℐ) ∧
          M.IsIso (dualProjectionMatroid K N hN)

end DualConstruction

end Papers.arxiv_2104_08257
