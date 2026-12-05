module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunping Wang, "Weighted mean topological
   dimension", arXiv:2109.11786 (v1), https://arxiv.org/abs/2109.11786, DOI:
   https://doi.org/10.1016/j.jmaa.2020.124524. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11786.IterateScaling
public import Papers.arxiv_2109_11786.WeightedCubeMap

/-!
# Cubical Skeleton Retraction and Metric Mean Dimension Upper Bound

This module constructs the continuous `(0, 1)`-preserving cubical skeleton retraction on
`[0, 1]^M` and proves the main upper bound
$\mathrm{mdim}^{\mathbf{a}}(X_1, T_1) \le \mathrm{mdim}_M^{\mathbf{a}}(X_1, d)$
together with finite-entropy vanishing of weighted topological mean dimension:

1. **Cubical skeletons and iterated radial retraction**: `cubicalSkeleton`, `cubicalAvoidSet`, the
   closed-sum covering-dimension bound `hasCoveringDimLE_cubicalSkeleton`, and the continuous
   `0`/`1`-preserving cubical skeleton retraction `cubicalRetract`.
2. **Main theorem and finite-entropy corollary**: `weightedMeanDim_le_weightedMetricMeanDim` and
   `weightedMeanDim_eq_zero_of_weightedTopEntropy_lt_top`.

## Main declarations

- `Papers.arxiv_2109_11786.cubicalSkeleton`, `Papers.arxiv_2109_11786.cubicalAvoidSet`,
  `Papers.arxiv_2109_11786.isClosed_cubicalSkeleton`,
  `Papers.arxiv_2109_11786.isCompact_cubicalSkeleton`,
  `Papers.arxiv_2109_11786.hasCoveringDimLE_cubicalSkeleton`,
  `Papers.arxiv_2109_11786.exists_cubicalRetract`, `Papers.arxiv_2109_11786.cubicalRetract`,
  `Papers.arxiv_2109_11786.continuous_cubicalRetract`,
  `Papers.arxiv_2109_11786.cubicalRetract_preserves_zero_one`.
- `Papers.arxiv_2109_11786.weightedMeanDim_le_weightedMetricMeanDim`,
  `Papers.arxiv_2109_11786.weightedMeanDim_eq_zero_of_weightedTopEntropy_lt_top`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.11786v1`, lines 115–119 and
411–440):

- Cubical skeleton retraction and dimension bound (lines 411–433):
  `Papers.arxiv_2109_11786.cubicalSkeleton`, `Papers.arxiv_2109_11786.cubicalAvoidSet`,
  `Papers.arxiv_2109_11786.hasCoveringDimLE_cubicalSkeleton`,
  `Papers.arxiv_2109_11786.cubicalRetract`,
  `Papers.arxiv_2109_11786.continuous_cubicalRetract`,
  `Papers.arxiv_2109_11786.cubicalRetract_preserves_zero_one`.
- Theorem `` (lines 115–119, 302–311, 434–440):
  `Papers.arxiv_2109_11786.weightedMeanDim_le_weightedMetricMeanDim`.
- Finite-entropy vanishing of weighted mean dimension (lines 60, 112–113):
  `Papers.arxiv_2109_11786.weightedMeanDim_eq_zero_of_weightedTopEntropy_lt_top`.

## Formalization Notes

- `main.tex` (`arXiv:2109.11786v1`, lines 421–428) omits the
  small-ambient-dimension case $M \le \lfloor (D + \epsilon) N \rfloor + 1$, handled uniformly via
  `cubicalSkeleton M (M - (d₀ + 1))`.
-/

@[expose] public section

namespace Papers.arxiv_2109_11786

open Dynamics Filter Set ENNReal
open scoped Topology NNReal ENNReal

section CubicalSkeletonRetraction

/-- The `(M - m)`-dimensional cubical boundary skeleton `J_m` of `[0, 1]^M`: points in
`[0, 1]^M` having at least `m` coordinates in `{0, 1}`. -/
def cubicalSkeleton (M m : ℕ) : Set (Fin M → ℝ) :=
  {ξ ∈ Set.pi Set.univ (fun _ : Fin M ↦ Set.Icc (0 : ℝ) 1) |
    m ≤ (Finset.univ.filter fun c : Fin M ↦ ξ c = 0 ∨ ξ c = 1).card}

/-- Definitional formula for `cubicalSkeleton`. -/
theorem cubicalSkeleton_def (M m : ℕ) :
    cubicalSkeleton M m =
      {ξ ∈ Set.pi Set.univ (fun _ : Fin M ↦ Set.Icc (0 : ℝ) 1) |
        m ≤ (Finset.univ.filter fun c : Fin M ↦ ξ c = 0 ∨ ξ c = 1).card} := rfl

/-- Membership characterization for `cubicalSkeleton`. -/
@[simp, grind =]
theorem mem_cubicalSkeleton_iff {M m : ℕ} {ξ : Fin M → ℝ} :
    ξ ∈ cubicalSkeleton M m ↔
      (∀ c : Fin M, ξ c ∈ Set.Icc (0 : ℝ) 1) ∧
        m ≤ (Finset.univ.filter fun c : Fin M ↦ ξ c = 0 ∨ ξ c = 1).card := by
  rw [cubicalSkeleton_def]
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]

/-- The avoided bad locus `Φ` inside `[0, 1]^M`: points agreeing with `ξ₀` in at least `d₀ + 1`
coordinates. -/
def cubicalAvoidSet {M : ℕ} (ξ₀ : Fin M → ℝ) (d₀ : ℕ) : Set (Fin M → ℝ) :=
  {ξ ∈ Set.pi Set.univ (fun _ : Fin M ↦ Set.Icc (0 : ℝ) 1) |
    d₀ + 1 ≤ (Finset.univ.filter fun c : Fin M ↦ ξ c = ξ₀ c).card}

/-- Definitional formula for `cubicalAvoidSet`. -/
theorem cubicalAvoidSet_def {M : ℕ} (ξ₀ : Fin M → ℝ) (d₀ : ℕ) :
    cubicalAvoidSet ξ₀ d₀ =
      {ξ ∈ Set.pi Set.univ (fun _ : Fin M ↦ Set.Icc (0 : ℝ) 1) |
        d₀ + 1 ≤ (Finset.univ.filter fun c : Fin M ↦ ξ c = ξ₀ c).card} := rfl

/-- Membership characterization for `cubicalAvoidSet`. -/
@[simp, grind =]
theorem mem_cubicalAvoidSet_iff {M : ℕ} {ξ₀ : Fin M → ℝ} {d₀ : ℕ} {ξ : Fin M → ℝ} :
    ξ ∈ cubicalAvoidSet ξ₀ d₀ ↔
      (∀ c : Fin M, ξ c ∈ Set.Icc (0 : ℝ) 1) ∧
        d₀ + 1 ≤ (Finset.univ.filter fun c : Fin M ↦ ξ c = ξ₀ c).card := by
  rw [cubicalAvoidSet_def]
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]

private def cubicalFace (M : ℕ) (σ : Fin M → Option Bool) : Set (Fin M → ℝ) :=
  {ξ ∈ Set.pi Set.univ (fun _ : Fin M ↦ Set.Icc (0 : ℝ) 1) |
    ∀ c, (σ c = some false → ξ c = 0) ∧ (σ c = some true → ξ c = 1)}

private lemma card_filter_none_eq {M k : ℕ}
    (σ : {σ : Fin M → Option Bool // (Finset.univ.filter fun c ↦ (σ c).isSome).card = k}) :
    (Finset.univ.filter fun c : Fin M ↦ σ.1 c = none).card = M - k := by
  have hdisj : Disjoint (Finset.univ.filter fun c : Fin M ↦ σ.1 c = none)
      (Finset.univ.filter fun c : Fin M ↦ (σ.1 c).isSome) :=
    Finset.disjoint_filter.mpr fun c _ hnone hsome ↦ by simp [hnone] at hsome
  have hunion : (Finset.univ.filter fun c : Fin M ↦ σ.1 c = none) ∪
      (Finset.univ.filter fun c : Fin M ↦ (σ.1 c).isSome) = Finset.univ := by
    ext c
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases σ.1 c <;> simp
  have hsum : (Finset.univ.filter fun c : Fin M ↦ σ.1 c = none).card +
      (Finset.univ.filter fun c : Fin M ↦ (σ.1 c).isSome).card = M := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rw [σ.2] at hsum
  omega

private lemma isClosed_cubicalFace (M : ℕ) (σ : Fin M → Option Bool) :
    IsClosed (cubicalFace M σ) := by
  have heq : cubicalFace M σ =
      (Set.pi Set.univ fun _ : Fin M ↦ Set.Icc (0 : ℝ) 1) ∩
        (⋂ c : Fin M,
          {ξ : Fin M → ℝ | (σ c = some false → ξ c = 0) ∧ (σ c = some true → ξ c = 1)}) := by
    ext ξ; simp [cubicalFace]
  rw [heq]
  refine (isClosed_set_pi fun _ _ ↦ isClosed_Icc).inter (isClosed_iInter fun c ↦ ?_)
  cases hc : σ c with
  | none =>
    simp only [reduceCtorEq, false_implies, and_self, Set.ofPred_true]
    exact isClosed_univ
  | some b =>
    cases b
    · have hset : {ξ : Fin M → ℝ |
          (some false = some false → ξ c = 0) ∧ (some false = some true → ξ c = 1)} =
          {ξ : Fin M → ℝ | ξ c = 0} := by
        ext ξ; simp
      rw [hset]
      exact isClosed_eq (continuous_apply c) continuous_const
    · have hset : {ξ : Fin M → ℝ |
          (some true = some false → ξ c = 0) ∧ (some true = some true → ξ c = 1)} =
          {ξ : Fin M → ℝ | ξ c = 1} := by
        ext ξ; simp
      rw [hset]
      exact isClosed_eq (continuous_apply c) continuous_const

private lemma cubicalSkeleton_eq_iUnion_cubicalFace (M k : ℕ) :
    cubicalSkeleton M k =
      ⋃ σ : {σ : Fin M → Option Bool //
          (Finset.univ.filter fun c ↦ (σ c).isSome).card = k},
        cubicalFace M σ.1 := by
  classical
  ext ξ
  simp only [mem_cubicalSkeleton_iff, Set.mem_iUnion, Subtype.exists]
  constructor
  · rintro ⟨hξI, hk⟩
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hk
    let σ : Fin M → Option Bool := fun c ↦ if c ∈ S then some (decide (ξ c = 1)) else none
    have hσ_card : (Finset.univ.filter fun c ↦ (σ c).isSome).card = k := by
      have heq : Finset.univ.filter (fun c ↦ (σ c).isSome) = S := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ]
        split_ifs with hc <;> simp [hc]
      rw [heq, hS_card]
    refine ⟨σ, hσ_card, fun c _ ↦ hξI c, fun c ↦ ?_⟩
    constructor <;> intro hσc
    · by_cases hc : c ∈ S
      · simp only [σ, hc, ↓reduceIte, Option.some.injEq, decide_eq_false_iff_not] at hσc
        exact ((Finset.mem_filter.mp (hS_sub hc)).2).resolve_right hσc
      · simp [σ, hc] at hσc
    · by_cases hc : c ∈ S
      · simp only [σ, hc, ↓reduceIte, Option.some.injEq, decide_eq_true_eq] at hσc
        exact hσc
      · simp [σ, hc] at hσc
  · rintro ⟨σ, hσ_card, hξI, hξσ⟩
    refine ⟨fun c ↦ hξI c (Set.mem_univ c), ?_⟩
    rw [← hσ_card]
    refine Finset.card_le_card fun c hc ↦ ?_
    rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hc).2 with ⟨b, hb⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
    cases b
    · exact Or.inl ((hξσ c).1 hb)
    · exact Or.inr ((hξσ c).2 hb)

private lemma mem_cubicalSkeleton_iff_exists_cubicalFace {M k : ℕ} {ξ : Fin M → ℝ} :
    ξ ∈ cubicalSkeleton M k ↔
      ∃ σ : {σ : Fin M → Option Bool // (Finset.univ.filter fun c ↦ (σ c).isSome).card = k},
        ξ ∈ cubicalFace M σ.1 := by
  rw [cubicalSkeleton_eq_iUnion_cubicalFace, Set.mem_iUnion]

/-- Every `cubicalSkeleton M m` is closed in `Fin M → ℝ`. -/
theorem isClosed_cubicalSkeleton (M m : ℕ) : IsClosed (cubicalSkeleton M m) := by
  rw [cubicalSkeleton_eq_iUnion_cubicalFace]
  exact isClosed_iUnion_of_finite fun σ ↦ isClosed_cubicalFace M σ.1

/-- Every `cubicalSkeleton M m` is compact in `Fin M → ℝ`. -/
theorem isCompact_cubicalSkeleton (M m : ℕ) : IsCompact (cubicalSkeleton M m) :=
  (isCompact_univ_pi fun _ : Fin M ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_cubicalSkeleton M m) (fun _ hξ c _ ↦ (mem_cubicalSkeleton_iff.mp hξ).1 c)

private noncomputable def cubicalFaceHomeomorph {M k : ℕ}
    (σ : {σ : Fin M → Option Bool //
      (Finset.univ.filter fun c ↦ (σ c).isSome).card = k}) :
    cubicalFace M σ.1 ≃ₜ (Set.pi Set.univ fun _ : Fin (M - k) ↦ Set.Icc (0 : ℝ) 1) := by
  classical
  have hcard : Fintype.card {c : Fin M // σ.1 c = none} = M - k := by
    rw [Fintype.card_subtype]
    exact card_filter_none_eq σ
  let e : {c : Fin M // σ.1 c = none} ≃ Fin (M - k) := Fintype.equivFinOfCardEq hcard
  refine
    { toFun := fun ξ ↦ ⟨fun t ↦ ξ.1 (e.symm t).1, fun t _ ↦ ξ.2.1 _ (Set.mem_univ _)⟩
      invFun := fun η ↦
        ⟨fun c ↦ if hc : σ.1 c = none then η.1 (e ⟨c, hc⟩)
          else if σ.1 c = some true then 1 else 0,
        fun c _ ↦ ?_, fun c ↦ ?_⟩
      left_inv := fun ξ ↦ ?_
      right_inv := fun η ↦ ?_
      continuous_toFun :=
        (continuous_pi fun t ↦ (continuous_apply (e.symm t).1).comp
          (continuous_subtype_val :
            Continuous (Subtype.val : cubicalFace M σ.1 → Fin M → ℝ))).subtype_mk _
      continuous_invFun := ?_ }
  · dsimp only
    split_ifs with hc1 hc2
    · exact η.2 (e ⟨c, hc1⟩) (Set.mem_univ _)
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · constructor <;> intro hc <;> simp [hc]
  · refine Subtype.ext <| funext fun c ↦ ?_
    by_cases hc : σ.1 c = none
    · simp [hc]
    · cases h : σ.1 c with
      | none => exact absurd h hc
      | some b =>
        cases b
        · simp [h, (ξ.2.2 c).1 h]
        · simp [h, (ξ.2.2 c).2 h]
  · refine Subtype.ext <| funext fun t ↦ ?_
    have hnone : σ.1 (e.symm t).1 = none := (e.symm t).2
    have hinv : (⟨(e.symm t).1, hnone⟩ : {c : Fin M // σ.1 c = none}) = e.symm t := rfl
    simp only [hnone, ↓reduceDIte, hinv, Equiv.apply_symm_apply]
  · refine Continuous.subtype_mk (continuous_pi fun c ↦ ?_) _
    by_cases hc : σ.1 c = none
    · have hfn : (fun η : (Set.pi Set.univ fun _ : Fin (M - k) ↦ Set.Icc (0 : ℝ) 1) ↦
          if h : σ.1 c = none then η.1 (e ⟨c, h⟩) else if σ.1 c = some true then 1 else 0) =
          fun η ↦ η.1 (e ⟨c, hc⟩) := funext fun η ↦ by simp [hc]
      rw [hfn]
      exact (continuous_apply (e ⟨c, hc⟩)).comp
        (continuous_subtype_val :
          Continuous (Subtype.val :
            (Set.pi Set.univ fun _ : Fin (M - k) ↦ Set.Icc (0 : ℝ) 1) → Fin (M - k) → ℝ))
    · have hfn : (fun η : (Set.pi Set.univ fun _ : Fin (M - k) ↦ Set.Icc (0 : ℝ) 1) ↦
          if h : σ.1 c = none then η.1 (e ⟨c, h⟩) else if σ.1 c = some true then 1 else 0) =
          fun _ ↦ if σ.1 c = some true then 1 else 0 := funext fun _ ↦ by simp [hc]
      rw [hfn]
      exact continuous_const

/-- Covering dimension upper bound for the cubical skeleton: `HasCoveringDimLE (cubicalSkeleton M m)
(M - m)`. When `m = M - (d₀ + 1)` with `d₀ + 1 < M`, this gives `HasCoveringDimLE (cubicalSkeleton M
m) (d₀ + 1)`. -/
theorem hasCoveringDimLE_cubicalSkeleton (M m : ℕ) :
    HasCoveringDimLE (cubicalSkeleton M m) (M - m) := by
  let idx := {σ : Fin M → Option Bool //
    (Finset.univ.filter fun c ↦ (σ c).isSome).card = m}
  let F : idx → Set (cubicalSkeleton M m) := fun σ ↦
    (Subtype.val : cubicalSkeleton M m → Fin M → ℝ) ⁻¹' cubicalFace M σ.1
  have hF_closed : ∀ σ : idx, IsClosed (F σ) := fun σ ↦
    (isClosed_cubicalFace M σ.1).preimage continuous_subtype_val
  have hF_cov : (⋃ σ : idx, F σ) = Set.univ := Set.eq_univ_of_forall fun ⟨ξ, hξ⟩ ↦ by
    rw [cubicalSkeleton_eq_iUnion_cubicalFace] at hξ
    obtain ⟨σ, hξσ⟩ := Set.mem_iUnion.mp hξ
    exact Set.mem_iUnion.mpr ⟨σ, hξσ⟩
  refine hasCoveringDimLE_of_finite_closed_cover hF_closed hF_cov fun σ ↦ ?_
  have hsub : cubicalFace M σ.1 ⊆ cubicalSkeleton M m := fun ξ hξ ↦ by
    rw [cubicalSkeleton_eq_iUnion_cubicalFace]
    exact Set.mem_iUnion.mpr ⟨σ, hξ⟩
  have hdim_face : HasCoveringDimLE (cubicalFace M σ.1) (M - m) :=
    ((cubicalFaceHomeomorph σ).hasCoveringDimLE (M - m)).mpr (hasCoveringDimLE_pi_Icc (M - m) 0 1)
  exact ((Set.subtypePreimageHomeomorph hsub).hasCoveringDimLE (M - m)).mpr hdim_face

private def faceCenter {M : ℕ} (ξ₀ : Fin M → ℝ) (σ : Fin M → Option Bool) (c : Fin M) : ℝ :=
  match σ c with
  | none => ξ₀ c
  | some false => 0
  | some true => 1

private noncomputable def coordRate {M : ℕ} (ξ₀ : Fin M → ℝ) (c : Fin M) (ξ : Fin M → ℝ) : ℝ :=
  max ((ξ c - ξ₀ c) / (1 - ξ₀ c)) ((ξ₀ c - ξ c) / ξ₀ c)

private noncomputable def faceRate {M k : ℕ} (ξ₀ : Fin M → ℝ)
    (σ : {σ : Fin M → Option Bool // (Finset.univ.filter fun c ↦ (σ c).isSome).card = k})
    (hk : k < M) (ξ : Fin M → ℝ) : ℝ :=
  let S := Finset.univ.filter fun c : Fin M ↦ σ.1 c = none
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [card_filter_none_eq σ]; omega)
  S.sup' hSne fun c ↦ coordRate ξ₀ c ξ

private noncomputable def faceStepRetract {M k : ℕ} (ξ₀ : Fin M → ℝ)
    (σ : {σ : Fin M → Option Bool // (Finset.univ.filter fun c ↦ (σ c).isSome).card = k})
    (hk : k < M) (ξ : Fin M → ℝ) (c : Fin M) : ℝ :=
  faceCenter ξ₀ σ.1 c + (ξ c - faceCenter ξ₀ σ.1 c) / faceRate ξ₀ σ hk ξ

private lemma coordRate_le_one {M : ℕ} {ξ₀ : Fin M → ℝ} (hξ₀ : ∀ c, ξ₀ c ∈ Set.Ioo (0 : ℝ) 1)
    {ξ : Fin M → ℝ} (hξ : ∀ c, ξ c ∈ Set.Icc (0 : ℝ) 1) (c : Fin M) :
    coordRate ξ₀ c ξ ≤ 1 := by
  have hc0 : 0 < ξ₀ c := (hξ₀ c).1
  have hc1 : 0 < 1 - ξ₀ c := sub_pos.mpr (hξ₀ c).2
  exact max_le ((div_le_one hc1).mpr (by linarith [(hξ c).2]))
    ((div_le_one hc0).mpr (by linarith [(hξ c).1]))

private lemma coordRate_eq_one_of_zero_or_one {M : ℕ} {ξ₀ : Fin M → ℝ}
    (hξ₀ : ∀ c, ξ₀ c ∈ Set.Ioo (0 : ℝ) 1) {ξ : Fin M → ℝ} (hξ : ∀ c, ξ c ∈ Set.Icc (0 : ℝ) 1)
    {c : Fin M} (hc : ξ c = 0 ∨ ξ c = 1) : coordRate ξ₀ c ξ = 1 := by
  refine le_antisymm (coordRate_le_one hξ₀ hξ c) ?_
  have hc0 : 0 < ξ₀ c := (hξ₀ c).1
  have hc1 : 0 < 1 - ξ₀ c := sub_pos.mpr (hξ₀ c).2
  rcases hc with h0 | h1
  · exact le_max_of_le_right (by rw [h0, sub_zero, div_self hc0.ne'])
  · exact le_max_of_le_left (by rw [h1, div_self hc1.ne'])

private lemma faceRate_eq_one_of_exists {M k : ℕ} {ξ₀ : Fin M → ℝ}
    (hξ₀ : ∀ c, ξ₀ c ∈ Set.Ioo (0 : ℝ) 1)
    {σ : {σ : Fin M → Option Bool // (Finset.univ.filter fun c ↦ (σ c).isSome).card = k}}
    (hk : k < M) {ξ : Fin M → ℝ} (hξ : ∀ c, ξ c ∈ Set.Icc (0 : ℝ) 1)
    {c : Fin M} (hc_none : σ.1 c = none) (hc01 : ξ c = 0 ∨ ξ c = 1) :
    faceRate ξ₀ σ hk ξ = 1 := by
  refine le_antisymm ?_ ?_
  · dsimp only [faceRate]
    exact Finset.sup'_le _ _ fun c' _ ↦ coordRate_le_one hξ₀ hξ c'
  · rw [← coordRate_eq_one_of_zero_or_one hξ₀ hξ hc01]
    exact Finset.le_sup' (fun c' ↦ coordRate ξ₀ c' ξ)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_none⟩)

private lemma faceRate_pos {M k : ℕ} {ξ₀ : Fin M → ℝ}
    (hξ₀ : ∀ c, ξ₀ c ∈ Set.Ioo (0 : ℝ) 1) {d₀ : ℕ}
    (σ : {σ : Fin M → Option Bool // (Finset.univ.filter fun c ↦ (σ c).isSome).card = k})
    (hk : k < M - (d₀ + 1)) {ξ : Fin M → ℝ}
    (hξ_face : ξ ∈ cubicalFace M σ.1) (hξ_nmem : ξ ∉ cubicalAvoidSet ξ₀ d₀) :
    0 < faceRate ξ₀ σ (by omega) ξ := by
  have hex : ∃ c : Fin M, σ.1 c = none ∧ ξ c ≠ ξ₀ c := by
    by_contra! hall
    have hsub : Finset.univ.filter (fun c : Fin M ↦ σ.1 c = none) ⊆
        Finset.univ.filter (fun c : Fin M ↦ ξ c = ξ₀ c) := fun c hc ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ c, hall c (Finset.mem_filter.mp hc).2⟩
    have hcard_none : (Finset.univ.filter fun c : Fin M ↦ σ.1 c = none).card = M - k :=
      card_filter_none_eq σ
    have hd1 : d₀ + 1 ≤ (Finset.univ.filter fun c : Fin M ↦ ξ c = ξ₀ c).card := by
      have hle := Finset.card_le_card hsub
      omega
    exact hξ_nmem (mem_cubicalAvoidSet_iff.mpr ⟨fun c ↦ hξ_face.1 c (Set.mem_univ c), hd1⟩)
  obtain ⟨c, hc_none, hc_ne⟩ := hex
  have hc0 : 0 < ξ₀ c := (hξ₀ c).1
  have hc1 : 0 < 1 - ξ₀ c := sub_pos.mpr (hξ₀ c).2
  have hcr_pos : 0 < coordRate ξ₀ c ξ := by
    rcases lt_or_gt_of_ne hc_ne with hlt | hgt
    · exact lt_max_of_lt_right (div_pos (sub_pos.mpr hlt) hc0)
    · exact lt_max_of_lt_left (div_pos (sub_pos.mpr hgt) hc1)
  exact hcr_pos.trans_le (Finset.le_sup' (fun c' ↦ coordRate ξ₀ c' ξ)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_none⟩))

private lemma faceStepRetract_mem_next_and_not_avoid {M k : ℕ} {ξ₀ : Fin M → ℝ}
    (hξ₀ : ∀ c, ξ₀ c ∈ Set.Ioo (0 : ℝ) 1) {d₀ : ℕ}
    (σ : {σ : Fin M → Option Bool // (Finset.univ.filter fun c ↦ (σ c).isSome).card = k})
    (hk : k < M - (d₀ + 1)) {ξ : Fin M → ℝ}
    (hξ_face : ξ ∈ cubicalFace M σ.1) (hξ_nmem : ξ ∉ cubicalAvoidSet ξ₀ d₀) :
    faceStepRetract ξ₀ σ (by omega) ξ ∈ cubicalSkeleton M (k + 1) \ cubicalAvoidSet ξ₀ d₀ := by
  have hkM : k < M := by omega
  let Λ := faceRate ξ₀ σ hkM ξ
  have hΛ_pos : 0 < Λ := faceRate_pos hξ₀ σ hk hξ_face hξ_nmem
  let η := faceStepRetract ξ₀ σ hkM ξ
  have hηI : ∀ c : Fin M, η c ∈ Set.Icc (0 : ℝ) 1 := fun c ↦ by
    dsimp only [η, faceStepRetract]
    cases hc : σ.1 c with
    | some b =>
      cases b
      · have h0 : ξ c = 0 := (hξ_face.2 c).1 hc; simp [faceCenter, hc, h0]
      · have h1 : ξ c = 1 := (hξ_face.2 c).2 hc; simp [faceCenter, hc, h1]
    | none =>
      have hcr : coordRate ξ₀ c ξ ≤ Λ := Finset.le_sup' (fun c' ↦ coordRate ξ₀ c' ξ)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)
      have h1' : (ξ c - ξ₀ c) / Λ ≤ 1 - ξ₀ c := (div_le_iff₀ hΛ_pos).mpr (by
        have := (div_le_iff₀ (sub_pos.mpr (hξ₀ c).2)).mp ((le_max_left _ _).trans hcr); linarith)
      have h2' : (ξ₀ c - ξ c) / Λ ≤ ξ₀ c := (div_le_iff₀ hΛ_pos).mpr (by
        have := (div_le_iff₀ (hξ₀ c).1).mp ((le_max_right _ _).trans hcr); linarith)
      simp only [faceCenter, hc]
      exact ⟨by
        have hneg : -(ξ₀ c - ξ c) / Λ = (ξ c - ξ₀ c) / Λ := by ring
        linarith [neg_div Λ (ξ₀ c - ξ c)], by linarith⟩
  have hSne : (Finset.univ.filter fun c : Fin M ↦ σ.1 c = none).Nonempty :=
    Finset.card_pos.mp (by rw [card_filter_none_eq σ]; omega)
  obtain ⟨c_star, hc_star_mem, hc_star_eq⟩ :=
    Finset.exists_mem_eq_sup' hSne (fun c ↦ coordRate ξ₀ c ξ)
  have hc_star_none : σ.1 c_star = none := (Finset.mem_filter.mp hc_star_mem).2
  have hη_star : η c_star = 0 ∨ η c_star = 1 := by
    rcases max_choice ((ξ c_star - ξ₀ c_star) / (1 - ξ₀ c_star))
        ((ξ₀ c_star - ξ c_star) / ξ₀ c_star) with hleft | hright
    · right
      have h1 : ξ c_star - ξ₀ c_star = Λ * (1 - ξ₀ c_star) :=
        (div_eq_iff (sub_pos.mpr (hξ₀ c_star).2).ne').mp (hleft ▸ hc_star_eq.symm)
      dsimp only [η, faceStepRetract, faceCenter]
      rw [hc_star_none, h1, mul_div_cancel_left₀ _ hΛ_pos.ne']; ring
    · left
      have h2 : ξ₀ c_star - ξ c_star = Λ * ξ₀ c_star :=
        (div_eq_iff (hξ₀ c_star).1.ne').mp (hright ▸ hc_star_eq.symm)
      dsimp only [η, faceStepRetract, faceCenter]
      rw [hc_star_none, show ξ c_star - ξ₀ c_star = -(Λ * ξ₀ c_star) by linarith, neg_div,
        mul_div_cancel_left₀ _ hΛ_pos.ne']; ring
  have hcard_bdry : k + 1 ≤ (Finset.univ.filter fun c : Fin M ↦ η c = 0 ∨ η c = 1).card := by
    let S_some := Finset.univ.filter fun c : Fin M ↦ (σ.1 c).isSome
    have hc_not_in : c_star ∉ S_some := fun hc ↦ by
      have := (Finset.mem_filter.mp hc).2; simp [hc_star_none] at this
    have hsub : insert c_star S_some ⊆ Finset.univ.filter fun c : Fin M ↦ η c = 0 ∨ η c = 1 := by
      intro c hc; refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
      rcases Finset.mem_insert.mp hc with rfl | hcS
      · exact hη_star
      · rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hcS).2 with ⟨b, hb⟩
        cases b
        · left; have h0 := (hξ_face.2 c).1 hb; simp [η, faceStepRetract, faceCenter, hb, h0]
        · right; have h1 := (hξ_face.2 c).2 hb; simp [η, faceStepRetract, faceCenter, hb, h1]
    exact (by rw [Finset.card_insert_of_notMem hc_not_in, σ.2] :
      (insert c_star S_some).card = k + 1) ▸ Finset.card_le_card hsub
  have hnmem : η ∉ cubicalAvoidSet ξ₀ d₀ := fun hmem ↦ by
    have hsub : Finset.univ.filter (fun c : Fin M ↦ η c = ξ₀ c) ⊆
        Finset.univ.filter (fun c : Fin M ↦ ξ c = ξ₀ c) := fun c hc ↦ by
      have heq := (Finset.mem_filter.mp hc).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
      dsimp only [η, faceStepRetract] at heq
      cases hσc : σ.1 c with
      | none =>
        simp only [faceCenter, hσc] at heq
        rcases div_eq_zero_iff.mp (by linarith : (ξ c - ξ₀ c) / Λ = 0) with h0 | hΛ0
        · linarith
        · exact absurd hΛ0 hΛ_pos.ne'
      | some b =>
        cases b
        · have h0 : ξ c = 0 := (hξ_face.2 c).1 hσc
          simp only [faceCenter, hσc, h0, sub_self, zero_div, add_zero] at heq
          exact absurd heq.symm (hξ₀ c).1.ne'
        · have h1 : ξ c = 1 := (hξ_face.2 c).2 hσc
          simp only [faceCenter, hσc, h1, sub_self, zero_div, add_zero] at heq
          exact absurd heq.symm (hξ₀ c).2.ne
    have hle := (mem_cubicalAvoidSet_iff.mp hmem).2.trans (Finset.card_le_card hsub)
    exact hξ_nmem (mem_cubicalAvoidSet_iff.mpr ⟨fun c ↦ hξ_face.1 c (Set.mem_univ c), hle⟩)
  exact ⟨mem_cubicalSkeleton_iff.mpr ⟨hηI, hcard_bdry⟩, hnmem⟩

private lemma faceStepRetract_eq_of_mem_cubicalFace {M k : ℕ} {ξ₀ : Fin M → ℝ}
    (hξ₀ : ∀ c, ξ₀ c ∈ Set.Ioo (0 : ℝ) 1) {d₀ : ℕ}
    (σ₁ σ₂ : {σ : Fin M → Option Bool // (Finset.univ.filter fun c ↦ (σ c).isSome).card = k})
    (hk : k < M - (d₀ + 1)) {ξ : Fin M → ℝ}
    (hξ₁ : ξ ∈ cubicalFace M σ₁.1) (hξ₂ : ξ ∈ cubicalFace M σ₂.1) :
    faceStepRetract ξ₀ σ₁ (by omega) ξ = faceStepRetract ξ₀ σ₂ (by omega) ξ := by
  by_cases heq : σ₁ = σ₂
  · subst heq; rfl
  · have hid : ∀ (a b : {σ : Fin M → Option Bool //
        (Finset.univ.filter fun c ↦ (σ c).isSome).card = k}),
        ξ ∈ cubicalFace M a.1 → ξ ∈ cubicalFace M b.1 → a ≠ b →
        faceStepRetract ξ₀ a (by omega) ξ = ξ := by
      intro a b hξa hξb hab
      have hswap : ∃ c : Fin M, a.1 c = none ∧ (b.1 c).isSome := by
        by_contra! hall
        have heq_set : Finset.univ.filter (fun c ↦ (b.1 c).isSome) =
            Finset.univ.filter (fun c ↦ (a.1 c).isSome) :=
          Finset.eq_of_subset_of_card_le (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ c, by
            cases ha : a.1 c
            · exact False.elim (hall c ha (Finset.mem_filter.mp hc).2)
            · rfl⟩) (by rw [a.2, b.2])
        apply hab; refine Subtype.ext <| funext fun c ↦ ?_
        cases ha : a.1 c with
        | none =>
          have hnot : c ∉ Finset.univ.filter (fun c ↦ (b.1 c).isSome) := by
            rw [heq_set]; simp [ha]
          cases hb : b.1 c
          · rfl
          · exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ c, by simp [hb]⟩))
        | some ba =>
          have hmem : c ∈ Finset.univ.filter (fun c ↦ (b.1 c).isSome) := by
            rw [heq_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, by simp [ha]⟩
          rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hmem).2 with ⟨bb, hb⟩
          rw [hb]; cases ba <;> cases bb <;> first
            | rfl
            | (have := (hξa.2 c).1 ha; have := (hξb.2 c).2 hb; linarith)
            | (have := (hξa.2 c).2 ha; have := (hξb.2 c).1 hb; linarith)
      obtain ⟨c₀, hc₀_none, hc₀_some⟩ := hswap
      rcases Option.isSome_iff_exists.mp hc₀_some with ⟨bb, hbb⟩
      have hc₀_01 : ξ c₀ = 0 ∨ ξ c₀ = 1 := by
        cases bb
        · exact Or.inl ((hξb.2 c₀).1 hbb)
        · exact Or.inr ((hξb.2 c₀).2 hbb)
      have hrate1 : faceRate ξ₀ a (by omega) ξ = 1 :=
        faceRate_eq_one_of_exists hξ₀ (by omega) (fun c ↦ hξa.1 c (Set.mem_univ c)) hc₀_none hc₀_01
      ext c; dsimp only [faceStepRetract]; rw [hrate1, div_one]; ring
    exact (hid σ₁ σ₂ hξ₁ hξ₂ heq).trans (hid σ₂ σ₁ hξ₂ hξ₁ (Ne.symm heq)).symm

private lemma faceStepRetract_preserves_zero_one {M k : ℕ} {ξ₀ : Fin M → ℝ}
    (hξ₀ : ∀ c, ξ₀ c ∈ Set.Ioo (0 : ℝ) 1)
    (σ : {σ : Fin M → Option Bool // (Finset.univ.filter fun c ↦ (σ c).isSome).card = k})
    (hk : k < M) {ξ : Fin M → ℝ} (hξ_face : ξ ∈ cubicalFace M σ.1) (c : Fin M) :
    (ξ c = 0 → faceStepRetract ξ₀ σ hk ξ c = 0) ∧
      (ξ c = 1 → faceStepRetract ξ₀ σ hk ξ c = 1) := by
  constructor <;> intro hc01 <;> cases hc : σ.1 c with
    | none =>
      have hrate := faceRate_eq_one_of_exists hξ₀ hk (fun i ↦ hξ_face.1 i (Set.mem_univ i)) hc
        (by simp [hc01])
      dsimp only [faceStepRetract]; rw [hrate, div_one]; linarith
    | some b =>
      cases b <;> first
        | (simp [faceStepRetract, faceCenter, hc, hc01]; done)
        | (have h0 := (hξ_face.2 c).1 hc; linarith)
        | (have h1 := (hξ_face.2 c).2 hc; linarith)

private noncomputable def cubicalStepRetract {M : ℕ} (ξ₀ : Fin M → ℝ)
    (hξ₀ : ∀ c, ξ₀ c ∈ Set.Ioo (0 : ℝ) 1) (d₀ k : ℕ) (hk : k < M - (d₀ + 1)) :
    {ξ // ξ ∈ cubicalSkeleton M k \ cubicalAvoidSet ξ₀ d₀} →
      {ξ // ξ ∈ cubicalSkeleton M (k + 1) \ cubicalAvoidSet ξ₀ d₀} := fun ξ ↦
  let hmem := mem_cubicalSkeleton_iff_exists_cubicalFace.mp ξ.2.1
  ⟨faceStepRetract ξ₀ hmem.choose (by omega) ξ.1,
    faceStepRetract_mem_next_and_not_avoid hξ₀ hmem.choose hk hmem.choose_spec ξ.2.2⟩

private lemma cubicalStepRetract_eq_of_mem_cubicalFace {M : ℕ} (ξ₀ : Fin M → ℝ)
    (hξ₀ : ∀ c, ξ₀ c ∈ Set.Ioo (0 : ℝ) 1) (d₀ k : ℕ) (hk : k < M - (d₀ + 1))
    (σ : {σ : Fin M → Option Bool // (Finset.univ.filter fun c ↦ (σ c).isSome).card = k})
    {ξ : {ξ // ξ ∈ cubicalSkeleton M k \ cubicalAvoidSet ξ₀ d₀}}
    (hξ_face : ξ.1 ∈ cubicalFace M σ.1) :
    (cubicalStepRetract ξ₀ hξ₀ d₀ k hk ξ).1 = faceStepRetract ξ₀ σ (by omega) ξ.1 := by
  dsimp only [cubicalStepRetract]
  exact faceStepRetract_eq_of_mem_cubicalFace hξ₀ _ σ hk
    (mem_cubicalSkeleton_iff_exists_cubicalFace.mp ξ.2.1).choose_spec hξ_face

private lemma continuous_cubicalStepRetract {M : ℕ} (ξ₀ : Fin M → ℝ)
    (hξ₀ : ∀ c, ξ₀ c ∈ Set.Ioo (0 : ℝ) 1) (d₀ k : ℕ) (hk : k < M - (d₀ + 1)) :
    Continuous (cubicalStepRetract ξ₀ hξ₀ d₀ k hk) := by
  let dom := {ξ // ξ ∈ cubicalSkeleton M k \ cubicalAvoidSet ξ₀ d₀}
  let idx := {σ : Fin M → Option Bool // (Finset.univ.filter fun c ↦ (σ c).isSome).card = k}
  let C : idx → Set dom := fun σ ↦ (Subtype.val : dom → Fin M → ℝ) ⁻¹' cubicalFace M σ.1
  have hC_cov : (⋃ σ : idx, C σ) = Set.univ := Set.eq_univ_of_forall fun ξ ↦ by
    obtain ⟨σ, hσ⟩ := mem_cubicalSkeleton_iff_exists_cubicalFace.mp ξ.2.1
    exact Set.mem_iUnion.mpr ⟨σ, hσ⟩
  refine (locallyFinite_of_finite C).continuous hC_cov
    (fun σ ↦ (isClosed_cubicalFace M σ.1).preimage continuous_subtype_val) fun σ ↦ ?_
  rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
  have hcont_face : Continuous fun ξ : C σ ↦ faceStepRetract ξ₀ σ (by omega) ξ.1.1 := by
    refine continuous_pi fun c ↦ continuous_const.add ?_
    refine Continuous.div ((continuous_apply c).comp
        (continuous_subtype_val.comp continuous_subtype_val) |>.sub continuous_const) ?_ ?_
    · let S := Finset.univ.filter fun c : Fin M ↦ σ.1 c = none
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [card_filter_none_eq σ]; omega)
      have hS_cont : Continuous (faceRate ξ₀ σ (by omega)) := by
        change Continuous fun x : Fin M → ℝ ↦ S.sup' hS_ne fun c ↦ coordRate ξ₀ c x
        refine Continuous.finset_sup'_apply hS_ne fun i _ ↦ ?_
        exact (((continuous_apply i).sub continuous_const).div_const _).max
          ((continuous_const.sub (continuous_apply i)).div_const _)
      exact hS_cont.comp (continuous_subtype_val.comp continuous_subtype_val)
    · intro ξ
      exact (faceRate_pos hξ₀ σ hk ξ.2 ξ.1.2.2).ne'
  exact hcont_face.congr fun ξ ↦
    (cubicalStepRetract_eq_of_mem_cubicalFace ξ₀ hξ₀ d₀ k hk σ ξ.2).symm

private lemma cubicalStepRetract_preserves_zero_one {M : ℕ} (ξ₀ : Fin M → ℝ)
    (hξ₀ : ∀ c, ξ₀ c ∈ Set.Ioo (0 : ℝ) 1) (d₀ k : ℕ) (hk : k < M - (d₀ + 1))
    (ξ : {ξ // ξ ∈ cubicalSkeleton M k \ cubicalAvoidSet ξ₀ d₀}) (c : Fin M) :
    (ξ.1 c = 0 → (cubicalStepRetract ξ₀ hξ₀ d₀ k hk ξ).1 c = 0) ∧
      (ξ.1 c = 1 → (cubicalStepRetract ξ₀ hξ₀ d₀ k hk ξ).1 c = 1) := by
  obtain ⟨σ, hσ⟩ := mem_cubicalSkeleton_iff_exists_cubicalFace.mp ξ.2.1
  rw [cubicalStepRetract_eq_of_mem_cubicalFace ξ₀ hξ₀ d₀ k hk σ hσ]
  exact faceStepRetract_preserves_zero_one hξ₀ σ (by omega) hσ c

private noncomputable def cubicalRetractAux {M : ℕ} (ξ₀ : Fin M → ℝ)
    (hξ₀ : ∀ c, ξ₀ c ∈ Set.Ioo (0 : ℝ) 1) (d₀ : ℕ) :
    ∀ k : ℕ, k ≤ M - (d₀ + 1) →
      {ξ // ξ ∈ cubicalSkeleton M 0 \ cubicalAvoidSet ξ₀ d₀} →
        {ξ // ξ ∈ cubicalSkeleton M k \ cubicalAvoidSet ξ₀ d₀}
  | 0, _, ξ => ξ
  | k + 1, hk, ξ =>
    cubicalStepRetract ξ₀ hξ₀ d₀ k (by omega) (cubicalRetractAux ξ₀ hξ₀ d₀ k (by omega) ξ)

private lemma continuous_cubicalRetractAux {M : ℕ} (ξ₀ : Fin M → ℝ)
    (hξ₀ : ∀ c, ξ₀ c ∈ Set.Ioo (0 : ℝ) 1) (d₀ : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ M - (d₀ + 1)), Continuous (cubicalRetractAux ξ₀ hξ₀ d₀ k hk)
  | 0, _ => continuous_id
  | k + 1, hk =>
    (continuous_cubicalStepRetract ξ₀ hξ₀ d₀ k (by omega)).comp
      (continuous_cubicalRetractAux ξ₀ hξ₀ d₀ k (by omega))

private lemma cubicalRetractAux_preserves_zero_one {M : ℕ} (ξ₀ : Fin M → ℝ)
    (hξ₀ : ∀ c, ξ₀ c ∈ Set.Ioo (0 : ℝ) 1) (d₀ : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ M - (d₀ + 1))
      (ξ : {ξ // ξ ∈ cubicalSkeleton M 0 \ cubicalAvoidSet ξ₀ d₀}) (c : Fin M),
      (ξ.1 c = 0 → (cubicalRetractAux ξ₀ hξ₀ d₀ k hk ξ).1 c = 0) ∧
        (ξ.1 c = 1 → (cubicalRetractAux ξ₀ hξ₀ d₀ k hk ξ).1 c = 1)
  | 0, _, ξ, _ => ⟨fun h ↦ h, fun h ↦ h⟩
  | k + 1, hk, ξ, c => by
    have ih := cubicalRetractAux_preserves_zero_one ξ₀ hξ₀ d₀ k (by omega) ξ c
    have hstep := cubicalStepRetract_preserves_zero_one ξ₀ hξ₀ d₀ k (by omega)
      (cubicalRetractAux ξ₀ hξ₀ d₀ k (by omega) ξ) c
    exact ⟨fun h0 ↦ hstep.1 (ih.1 h0), fun h1 ↦ hstep.2 (ih.2 h1)⟩

/-- Existence of a continuous radial cubical retraction from
`[0, 1]^M \ cubicalAvoidSet ξ₀ d₀` onto `cubicalSkeleton M (M - (d₀ + 1))` preserving all `0`
and `1` coordinates. -/
theorem exists_cubicalRetract {M : ℕ} (ξ₀ : Fin M → ℝ)
    (hξ₀ : ∀ c, ξ₀ c ∈ Set.Ioo (0 : ℝ) 1) (d₀ : ℕ) :
    ∃ ρ : {ξ // ξ ∈ (Set.pi Set.univ fun _ : Fin M ↦ Set.Icc (0 : ℝ) 1) \
        cubicalAvoidSet ξ₀ d₀} → cubicalSkeleton M (M - (d₀ + 1)),
      Continuous ρ ∧ ∀ ξ c, (ξ.1 c = 0 → (ρ ξ).1 c = 0) ∧ (ξ.1 c = 1 → (ρ ξ).1 c = 1) := by
  let incl : {ξ // ξ ∈ (Set.pi Set.univ fun _ : Fin M ↦ Set.Icc (0 : ℝ) 1) \
        cubicalAvoidSet ξ₀ d₀} →
      {ξ // ξ ∈ cubicalSkeleton M 0 \ cubicalAvoidSet ξ₀ d₀} :=
    fun ξ ↦ ⟨ξ.1, mem_cubicalSkeleton_iff.mpr ⟨fun c ↦ ξ.2.1 c (Set.mem_univ c), Nat.zero_le _⟩,
      ξ.2.2⟩
  let ρ : {ξ // ξ ∈ (Set.pi Set.univ fun _ : Fin M ↦ Set.Icc (0 : ℝ) 1) \
        cubicalAvoidSet ξ₀ d₀} → cubicalSkeleton M (M - (d₀ + 1)) :=
    fun ξ ↦ let y := cubicalRetractAux ξ₀ hξ₀ d₀ (M - (d₀ + 1)) le_rfl (incl ξ); ⟨y.1, y.2.1⟩
  refine ⟨ρ, ?_, fun ξ c ↦ cubicalRetractAux_preserves_zero_one ξ₀ hξ₀ d₀ (M - (d₀ + 1))
      le_rfl (incl ξ) c⟩
  have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
  have hcomp := (continuous_cubicalRetractAux ξ₀ hξ₀ d₀ (M - (d₀ + 1)) le_rfl).comp hincl
  exact (continuous_subtype_val.comp hcomp).subtype_mk _

/-- Continuous radial cubical retraction from `[0, 1]^M \ cubicalAvoidSet ξ₀ d₀` onto the
`(d₀ + 1)`-dimensional skeleton `cubicalSkeleton M (M - (d₀ + 1))`. -/
noncomputable def cubicalRetract {M : ℕ} (ξ₀ : Fin M → ℝ)
    (hξ₀ : ∀ c, ξ₀ c ∈ Set.Ioo (0 : ℝ) 1) (d₀ : ℕ) :
    {ξ // ξ ∈ (Set.pi Set.univ fun _ : Fin M ↦ Set.Icc (0 : ℝ) 1) \
      cubicalAvoidSet ξ₀ d₀} → cubicalSkeleton M (M - (d₀ + 1)) :=
  (exists_cubicalRetract ξ₀ hξ₀ d₀).choose

/-- Definitional formula for `cubicalRetract`. -/
theorem cubicalRetract_def {M : ℕ} (ξ₀ : Fin M → ℝ)
    (hξ₀ : ∀ c, ξ₀ c ∈ Set.Ioo (0 : ℝ) 1) (d₀ : ℕ) :
    cubicalRetract ξ₀ hξ₀ d₀ = (exists_cubicalRetract ξ₀ hξ₀ d₀).choose := rfl

/-- Continuity of `cubicalRetract`. -/
theorem continuous_cubicalRetract {M : ℕ} (ξ₀ : Fin M → ℝ)
    (hξ₀ : ∀ c, ξ₀ c ∈ Set.Ioo (0 : ℝ) 1) (d₀ : ℕ) :
    Continuous (cubicalRetract ξ₀ hξ₀ d₀) :=
  (exists_cubicalRetract ξ₀ hξ₀ d₀).choose_spec.1

/-- `cubicalRetract` preserves all `0` and `1` coordinates. -/
theorem cubicalRetract_preserves_zero_one {M : ℕ} (ξ₀ : Fin M → ℝ)
    (hξ₀ : ∀ c, ξ₀ c ∈ Set.Ioo (0 : ℝ) 1) (d₀ : ℕ)
    (ξ : {ξ // ξ ∈ (Set.pi Set.univ fun _ : Fin M ↦ Set.Icc (0 : ℝ) 1) \
      cubicalAvoidSet ξ₀ d₀}) (c : Fin M) :
    (ξ.1 c = 0 → (cubicalRetract ξ₀ hξ₀ d₀ ξ).1 c = 0) ∧
      (ξ.1 c = 1 → (cubicalRetract ξ₀ hξ₀ d₀ ξ).1 c = 1) :=
  (exists_cubicalRetract ξ₀ hξ₀ d₀).choose_spec.2 ξ c

end CubicalSkeletonRetraction

section MainTheorem

variable {m : ℕ} {X : Fin (m + 1) → Type*}

/-- Upper bound on weighted topological mean dimension by weighted metric mean dimension: for any
finite factor tower `(X i, T i)` of compact metric spaces `(X i, d i)` with compatible
topologies, continuous maps `T i`, continuous factor maps `π i` satisfying
`π i ∘ T i.castSucc = T i.succ ∘ π i`, and weights `a` with `0 < a 0` and `0 ≤ a i.succ`, we
have `weightedMeanDim T π a ≤ weightedMetricMeanDim d T π a`. -/
theorem weightedMeanDim_le_weightedMetricMeanDim
    [instTop : ∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    {T : ∀ i : Fin (m + 1), X i → X i} (hT : ∀ i, Continuous (T i))
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} (hπ : ∀ i, Continuous (π i))
    (hcomm : ∀ i, Function.Semiconj (π i) (T i.castSucc) (T i.succ))
    {a : Fin (m + 1) → ℝ} (ha₀ : 0 < a 0) (ha : ∀ i : Fin m, 0 ≤ a i.succ) :
    weightedMeanDim T π a ≤ weightedMetricMeanDim d T π a := by
  classical
  rcases isEmpty_or_nonempty (X 0) with hEmpty | hNonempty
  · have hfin_dim : HasFiniteCoveringDim (X 0) :=
      ⟨0, hasCoveringDimLT_of_isEmpty (X 0) 1⟩
    rw [weightedMeanDim_eq_zero_of_hasFiniteCoveringDim T π a hfin_dim]
    exact bot_le
  rcases eq_top_or_lt_top (weightedMetricMeanDim d T π a) with htop | hfin
  · rw [htop]; exact le_top
  let D : ℝ := (weightedMetricMeanDim d T π a).toReal
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hD_eq : ENNReal.ofReal D = weightedMetricMeanDim d T π a := ENNReal.ofReal_toReal hfin.ne
  rw [weightedMeanDim_def, ← hD_eq]
  refine iSup₂_le fun α hαo ↦ iSup_le fun hαc ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hD0 ε.coe_nonneg]
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  have hNormal : ∀ i : Fin (m + 1), NormalSpace (X i) := fun i ↦ by
    rw [hd i]
    exact inferInstance
  have hNonempty_all : ∀ i : Fin (m + 1), Nonempty (X i) := fun i ↦
    ⟨towerProj π i (Classical.arbitrary (X 0))⟩
  have href_each : ∀ i : Fin (m + 1), ∃ (r_i : ℕ) (U_i V_i : Fin r_i → Set (X i)),
      0 < r_i ∧ (∀ l, IsOpen (U_i l) ∧ IsOpen (V_i l) ∧ U_i l ∪ V_i l = Set.univ) ∧
      (∀ σ : Fin r_i → Bool, ∃ A ∈ α i, (⋂ l, if σ l then U_i l else V_i l) ⊆ A) := fun i ↦ by
    obtain ⟨r_i, U_i, V_i, hUV_i, _, hslice_i⟩ :=
      @Topology.exists_binary_open_cover_refinement_of_nonempty (X i) (instTop i) (hNormal i)
        (hNonempty_all i) (α i) (hαo i) (hαc i)
    rcases Nat.eq_zero_or_pos r_i with rfl | hr_pos
    · obtain ⟨A, hA, hsub⟩ := hslice_i Fin.elim0
      refine ⟨1, fun _ ↦ Set.univ, fun _ ↦ Set.univ, Nat.zero_lt_one,
        fun _ ↦ ⟨isOpen_univ, isOpen_univ, Set.univ_union _⟩, fun _ ↦ ⟨A, hA, ?_⟩⟩
      exact fun x _ ↦ hsub (Set.mem_iInter.mpr fun l ↦ l.elim0)
    · exact ⟨r_i, U_i, V_i, hr_pos, hUV_i, hslice_i⟩
  choose r U V hr_pos hUV hslice using href_each
  have hev_avoid := eventually_exists_avoiding_point_weightedCubeMap d hd hT hπ ha₀ ha hfin
    hr_pos U V hUV hε_pos
  have hev_bound : ∀ᶠ N : ℕ in Filter.atTop,
      ENNReal.ofReal ((Topology.coverMinOrder (weightedDynCover T π a α N) : ℝ) / N) ≤
        ENNReal.ofReal (D + ε + 1 / N) := by
    refine (hev_avoid.and (eventually_ge_atTop 1)).mono fun N ⟨⟨ξ, hξ_Ioo, hξ_avoid⟩, hN1⟩ ↦ ?_
    let M : ℕ := ∑ i : Fin (m + 1), weightedHorizon a i N * r i
    let d₀ : ℕ := Nat.floor ((D + (ε : ℝ)) * (N : ℝ))
    have hd₀_lt : (D + (ε : ℝ)) * (N : ℝ) < (d₀ + 1 : ℝ) := Nat.lt_floor_add_one _
    have hd₀_le : (d₀ : ℝ) ≤ (D + (ε : ℝ)) * (N : ℝ) :=
      Nat.floor_le (mul_nonneg (by positivity) (Nat.cast_nonneg N))
    let I : Set (Fin M → ℝ) := Set.pi Set.univ fun _ : Fin M ↦ Set.Icc (0 : ℝ) 1
    have hcube_mem : ∀ x : X 0, weightedCubeMap d T π a U V N x ∈ I \ cubicalAvoidSet ξ d₀ := by
      intro x
      refine ⟨fun c _ ↦ weightedCubeMap_mem_Icc d T π a U V N x c, fun hmem ↦ ?_⟩
      let S : Finset (Fin M) := Finset.univ.filter fun c ↦ weightedCubeMap d T π a U V N x c = ξ c
      have hS_card : (D + (ε : ℝ)) * (N : ℝ) ≤ (S.card : ℝ) := by
        have h1 : d₀ + 1 ≤ S.card := (mem_cubicalAvoidSet_iff.mp hmem).2
        exact hd₀_lt.le.trans (by exact_mod_cast h1)
      obtain ⟨c, hcS, hne⟩ := hξ_avoid S hS_card x
      exact hne (Finset.mem_filter.mp hcS).2
    have hord_le : Topology.coverMinOrder (weightedDynCover T π a α N) ≤ d₀ + 1 := by
      let m₀ : ℕ := M - (d₀ + 1)
      let K_tgt := cubicalSkeleton M m₀
      have hdim_K : HasCoveringDimLE K_tgt (d₀ + 1) :=
        (hasCoveringDimLE_cubicalSkeleton M m₀).mono (by dsimp [m₀]; omega)
      have hcompat := isCoverCompatible_comp_weightedCubeMap d hd hT hπ hcomm a hαo U V hUV
        hslice N hcube_mem (continuous_cubicalRetract ξ (fun c ↦ hξ_Ioo c (Set.mem_univ c)) d₀)
        Subtype.val
        (fun y c ↦ cubicalRetract_preserves_zero_one ξ (fun c ↦ hξ_Ioo c (Set.mem_univ c))
          d₀ y c)
      exact Topology.coverMinOrder_le_of_isCoverCompatible hdim_K hcompat
    refine ENNReal.ofReal_le_ofReal ?_
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hN_pos]
    calc (Topology.coverMinOrder (weightedDynCover T π a α N) : ℝ)
        ≤ (d₀ + 1 : ℝ) := by exact_mod_cast hord_le
      _ ≤ (D + (ε : ℝ)) * (N : ℝ) + 1 := by linarith
      _ = (D + (ε : ℝ) + 1 / (N : ℝ)) * (N : ℝ) := by field_simp [hN_pos.ne']
  rw [weightedCoverMeanDim_def]
  have hsup1 : Filter.limsup
      (fun N : ℕ ↦ ENNReal.ofReal ((Topology.coverMinOrder (weightedDynCover T π a α N) : ℝ) / N))
      Filter.atTop ≤
      Filter.limsup (fun N : ℕ ↦ ENNReal.ofReal (D + (ε : ℝ) + 1 / (N : ℝ))) Filter.atTop :=
    Filter.limsup_le_limsup hev_bound
  have htend : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (D + (ε : ℝ) + 1 / (N : ℝ)))
      Filter.atTop (𝓝 (ENNReal.ofReal (D + (ε : ℝ)))) := by
    have hreal : Tendsto (fun N : ℕ ↦ D + (ε : ℝ) + 1 / (N : ℝ)) Filter.atTop
        (𝓝 (D + (ε : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 1)
    rw [add_zero] at hreal
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  exact hsup1.trans_eq htend.limsup_eq

/-- Finite weighted topological entropy implies zero weighted mean dimension: if
`weightedTopEntropy d T π a < ⊤`, then `weightedMeanDim T π a = 0`. -/
theorem weightedMeanDim_eq_zero_of_weightedTopEntropy_lt_top
    [instTop : ∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    {T : ∀ i : Fin (m + 1), X i → X i} (hT : ∀ i, Continuous (T i))
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} (hπ : ∀ i, Continuous (π i))
    (hcomm : ∀ i, Function.Semiconj (π i) (T i.castSucc) (T i.succ))
    {a : Fin (m + 1) → ℝ} (ha₀ : 0 < a 0) (ha : ∀ i : Fin m, 0 ≤ a i.succ)
    (hfin : weightedTopEntropy d T π a < ⊤) :
    weightedMeanDim T π a = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  calc weightedMeanDim T π a
      ≤ weightedMetricMeanDim d T π a :=
        weightedMeanDim_le_weightedMetricMeanDim d hd hT hπ hcomm ha₀ ha
    _ = 0 := weightedMetricMeanDim_eq_zero_of_weightedTopEntropy_lt_top d T π hd hT hπ a hfin

end MainTheorem

end Papers.arxiv_2109_11786
