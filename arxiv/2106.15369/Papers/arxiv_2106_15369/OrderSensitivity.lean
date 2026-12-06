module

/-
Source paper attribution (adapted work):
Title: Isotonic regression for functionals of elicitation complexity greater than one
Authors: Anja Mühlemann, Johanna F. Ziegel
Copyright © 2021 Anja Mühlemann, Johanna F. Ziegel.
Source: https://arxiv.org/abs/2106.15369 (arXiv:2106.15369v1)
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
Adaptation notice: This Lean 4 formalization is an AI-generated derivative adapted from the
  source preprint above. Pursuant to CC BY 4.0 §5, the source work is provided as-is without
  warranty of any kind, and no endorsement by the original authors is implied.
-/

public import PaperLib.Statistics.IsotonicRegression.Identification
import Papers.arxiv_2106_15369.MixtureLoss
import Papers.arxiv_2106_15369.TotalOrder

/-!
# Order Sensitivity and Optimal Isotone Selection (Section 3.2)

This module formalizes Section 3.2 of Mühlemann and Ziegel
(`arXiv:2106.15369v1`):

* `idFunctionalConvex` and `isotoneIdConvex`: convex combinations `T^λ = λ T⁻ + (1 - λ) T⁺`
  and their `max`--`min` estimators on finite covariate sets.
* `lem_order_lowerSet` and `lem_order`: Lemma 3.3, proving
  `gHat₁|_{1:m} ≤ gHat_{1;1:m}` on prefixes of totally ordered covariates.
* `tailScore`, `minTailIndices`, `lem_index_upperSet`, and `lem_index`: Lemma 3.4, showing
  `I_{1:n}(η) ∩ {1, ..., m + 1} ⊆ I_{1:m}(η)`.
* `cor_opt_upperSet` and `cor_opt`: Corollary 3.5, proving that an optimal
  `gHat₁` with a strict jump `gHat₁(z_m) < gHat₁(z_{m+1})` restricts to an optimal solution on
  `{z_1, ..., z_m}`.
* `IsOrderSensitive`, `IsOrderSensitive.strictlyConsistent_of_singleton`,
  `IsOrderSensitive.consistent_of_const`, `isOrderSensitive_mixtureIdLoss`, and
  `weightedEmpMeasure`: Definition 3.6 (order sensitivity, Steinwart et al. 2014), consistency of
  order-sensitive losses, order sensitivity of the mixture class `ℒ`, and the equivalence on
  weighted empirical distributions with `ProbabilityTheory.isOrderSensitiveId`.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology intervalIntegral

namespace Papers.arxiv_2106_15369

/-! ### Convex combinations `T^λ` and Lemma 3.3 -/

/-- Convex combination `T^λ(P_S^w) = λ T⁻(P_S^w) + (1 - λ) T⁺(P_S^w)` from Section 3.2 of
`arXiv:2106.15369v1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def idFunctionalConvex {ι : Type*} (V : ℝ → ℝ → ℝ) (w y : ι → ℝ)
    (lam : ℝ) (S : Finset ι) : ℝ :=
  lam * idFunctionalLower V w y S + (1 - lam) * idFunctionalUpper V w y S

theorem idFunctionalConvex_def {ι : Type*} (V : ℝ → ℝ → ℝ) (w y : ι → ℝ)
    (lam : ℝ) (S : Finset ι) :
    idFunctionalConvex V w y lam S =
      lam * idFunctionalLower V w y S + (1 - lam) * idFunctionalUpper V w y S := rfl

/-- `max`--`min` isotonic estimator associated with `T^λ` on finite covariates `z : ι → X`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def isotoneIdConvex {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    (z : ι → X) (V : ℝ → ℝ → ℝ) (w y : ι → ℝ) (lam : ℝ) (j : ι) : ℝ :=
  (upperSetsContaining z j).sup' (upperSetsContaining_nonempty z j) fun U ↦
    (lowerSetsContaining z j).inf' (lowerSetsContaining_nonempty z j) fun L ↦
      idFunctionalConvex V w y lam (U ∩ L)

theorem isotoneIdConvex_def {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    (z : ι → X) (V : ℝ → ℝ → ℝ) (w y : ι → ℝ) (lam : ℝ) (j : ι) :
    isotoneIdConvex z V w y lam j =
      (upperSetsContaining z j).sup' (upperSetsContaining_nonempty z j) fun U ↦
        (lowerSetsContaining z j).inf' (lowerSetsContaining_nonempty z j) fun L ↦
          idFunctionalConvex V w y lam (U ∩ L) := rfl

theorem isotoneIdConvex_one_eq_isotoneIdLower {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    (z : ι → X) (V : ℝ → ℝ → ℝ) (w y : ι → ℝ) :
    isotoneIdConvex z V w y 1 = isotoneIdLower z V w y := by
  ext j
  simp [isotoneIdConvex_def, isotoneIdLower_def, idFunctionalConvex_def]

theorem isotoneIdConvex_zero_eq_isotoneIdUpper {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    (z : ι → X) (V : ℝ → ℝ → ℝ) (w y : ι → ℝ) :
    isotoneIdConvex z V w y 0 = isotoneIdUpper z V w y := by
  ext j
  simp [isotoneIdConvex_def, isotoneIdUpper_def, idFunctionalConvex_def]

/-- Lower-set restriction inequality for `isotoneIdConvex`: restricting `z` to an induced lower
set `B ∈ inducedLowerSets z` can only increase the `max`--`min` estimator on `B`. -/
theorem lem_order_lowerSet {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    {z : ι → X} {B : Finset ι} (hB : B ∈ inducedLowerSets z)
    (V : ℝ → ℝ → ℝ) (w y : ι → ℝ) (lam : ℝ) (j : B) :
    isotoneIdConvex z V w y lam j.1 ≤
      isotoneIdConvex (fun i : B ↦ z i.1) V (fun i : B ↦ w i.1) (fun i : B ↦ y i.1) lam j := by
  rw [isotoneIdConvex_def, isotoneIdConvex_def, Finset.sup'_le_iff]
  intro U hU
  obtain ⟨hU_up, hjU⟩ := mem_upperSetsContaining_iff.mp hU
  let U' : Finset B := Finset.univ.filter fun a : B ↦ a.1 ∈ U
  have hU'_cont : U' ∈ upperSetsContaining (fun i : B ↦ z i.1) j := by
    rw [mem_upperSetsContaining_iff]
    refine ⟨mem_inducedUpperSets_iff.mpr fun a b ha hab ↦ ?_,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjU⟩⟩
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_univ b, (mem_inducedUpperSets_iff.mp hU_up) ha.2 hab⟩
  refine le_trans ?_
    (Finset.le_sup' (f := fun U₀ ↦ (lowerSetsContaining (fun i : B ↦ z i.1) j).inf'
      (lowerSetsContaining_nonempty _ j) fun L₀ ↦
        idFunctionalConvex V (fun i : B ↦ w i.1) (fun i : B ↦ y i.1) lam (U₀ ∩ L₀)) hU'_cont)
  rw [Finset.le_inf'_iff]
  intro L' hL'
  obtain ⟨hL'_low, hjL'⟩ := mem_lowerSetsContaining_iff.mp hL'
  let emb : B ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let L : Finset ι := L'.map emb
  have hL_cont : L ∈ lowerSetsContaining z j.1 := by
    rw [mem_lowerSetsContaining_iff]
    refine ⟨mem_inducedLowerSets_iff.mpr fun a b hb hab ↦ ?_,
      Finset.mem_map.mpr ⟨j, hjL', rfl⟩⟩
    obtain ⟨b', hb'_mem, rfl⟩ := Finset.mem_map.mp hb
    have haB : a ∈ B := (mem_inducedLowerSets_iff.mp hB) b'.2 hab
    have haL' : (⟨a, haB⟩ : B) ∈ L' := (mem_inducedLowerSets_iff.mp hL'_low) hb'_mem hab
    exact Finset.mem_map.mpr ⟨⟨a, haB⟩, haL', rfl⟩
  refine le_trans (Finset.inf'_le (f := fun L₀ ↦ idFunctionalConvex V w y lam (U ∩ L₀)) hL_cont) ?_
  have hinter : (U' ∩ L').map emb = U ∩ L := by
    ext k
    simp only [Finset.mem_map, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      U', L, emb, Function.Embedding.coeFn_mk]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ⟨haU, haL'⟩, rfl⟩
      exact ⟨haU, a, haL', rfl⟩
    · rintro ⟨hkU, a, haL', rfl⟩
      exact ⟨a, ⟨hkU, haL'⟩, rfl⟩
  have hsum_eq : ∀ x : ℝ, ∑ i ∈ U ∩ L, w i * V x (y i) =
      ∑ i ∈ U' ∩ L', w i.1 * V x (y i.1) := by
    intro x
    rw [← hinter, Finset.sum_map]
    rfl
  have hlow_eq : idFunctionalLower V w y (U ∩ L) =
      idFunctionalLower V (fun i : B ↦ w i.1) (fun i : B ↦ y i.1) (U' ∩ L') := by
    simp only [idFunctionalLower_def, hsum_eq]
  have hhigh_eq : idFunctionalUpper V w y (U ∩ L) =
      idFunctionalUpper V (fun i : B ↦ w i.1) (fun i : B ↦ y i.1) (U' ∩ L') := by
    simp only [idFunctionalUpper_def, hsum_eq]
  simp only [idFunctionalConvex_def, hlow_eq, hhigh_eq]
  exact le_rfl

/-- Prefix finset `{0, ..., m - 1}` of `Fin n` (corresponding to `{z_1, ..., z_m}` in 1-based
indexing). -/
@[expose, nolint defsWithUnderscore]
def prefixFinset (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.1 < m

/-- Suffix finset `{m, ..., n - 1}` of `Fin n` (corresponding to `{z_{m+1}, ..., z_n}` in 1-based
indexing). -/
@[expose, nolint defsWithUnderscore]
def suffixFinset (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ m ≤ i.1

theorem mem_prefixFinset_iff {n m : ℕ} {i : Fin n} :
    i ∈ prefixFinset n m ↔ i.1 < m := by
  simp [prefixFinset]

theorem mem_suffixFinset_iff {n m : ℕ} {i : Fin n} :
    i ∈ suffixFinset n m ↔ m ≤ i.1 := by
  simp [suffixFinset]

theorem prefixFinset_compl (n m : ℕ) :
    (prefixFinset n m)ᶜ = suffixFinset n m := by
  ext i
  simp [prefixFinset, suffixFinset]

theorem suffixFinset_compl (n m : ℕ) :
    (suffixFinset n m)ᶜ = prefixFinset n m := by
  ext i
  simp [prefixFinset, suffixFinset]

theorem prefixFinset_mem_inducedLowerSets {n : ℕ} {X : Type*} [Preorder X] {z : Fin n → X}
    (hz : StrictMono z) (m : ℕ) :
    prefixFinset n m ∈ inducedLowerSets z := by
  rw [mem_inducedLowerSets_iff]
  intro a b hb hab
  rw [mem_prefixFinset_iff] at hb ⊢
  have hab' : a ≤ b := by
    by_contra hlt; push Not at hlt
    exact not_le_of_gt (hz hlt) hab
  exact lt_of_le_of_lt hab' hb

theorem suffixFinset_mem_inducedUpperSets {n : ℕ} {X : Type*} [Preorder X] {z : Fin n → X}
    (hz : StrictMono z) (m : ℕ) :
    suffixFinset n m ∈ inducedUpperSets z := by
  rw [← prefixFinset_compl, ← mem_inducedLowerSets_iff_compl_mem_inducedUpperSets]
  exact prefixFinset_mem_inducedLowerSets hz m

/-- **Lemma 3.3**: For strictly ordered covariates `z_1 < ⋯ < z_n` and
any `m ≤ n`, the restriction `gHat₁|_{1:m}` of the full-sample `T^λ` estimator is pointwise
dominated by the subsample estimator `gHat_{1;1:m}` on `{z_1, ..., z_m}`. -/
theorem lem_order {n : ℕ} {X : Type*} [Preorder X] {z : Fin n → X} (hz : StrictMono z)
    (V : ℝ → ℝ → ℝ) (w y : Fin n → ℝ) (lam : ℝ) (m : ℕ) (j : prefixFinset n m) :
    isotoneIdConvex z V w y lam j.1 ≤
      isotoneIdConvex (fun i : prefixFinset n m ↦ z i.1) V
        (fun i : prefixFinset n m ↦ w i.1) (fun i : prefixFinset n m ↦ y i.1) lam j :=
  lem_order_lowerSet (prefixFinset_mem_inducedLowerSets hz m) V w y lam j

/-! ### Minimizing indices and Corollary 3.5 -/

/-- Weighted identification sum `∑_{i ∈ U} w_i V(η, y_i)` over a subset `U` (eq. (8)). -/
@[expose, nolint defsWithUnderscore]
def tailScore {ι : Type*} (V : ℝ → ℝ → ℝ) (w y : ι → ℝ) (η : ℝ) (U : Finset ι) : ℝ :=
  ∑ i ∈ U, w i * V η (y i)

/-- Set `I_{1:n}(η)` of tail cutoffs `ℓ ∈ {0, ..., n}` whose suffix `suffixFinset n ℓ` minimizes
`tailScore V w y η` over `inducedUpperSets z`. -/
@[nolint defsWithUnderscore]
def minTailIndices {n : ℕ} {X : Type*} [LE X] (z : Fin n → X) (V : ℝ → ℝ → ℝ)
    (w y : Fin n → ℝ) (η : ℝ) : Set ℕ :=
  {ℓ : ℕ | ℓ ≤ n ∧ ∀ U ∈ inducedUpperSets z,
    tailScore V w y η (suffixFinset n ℓ) ≤ tailScore V w y η U}

/-- Upper-set restriction lemma for score-minimizing superlevel sets: if `U₀ ∈ inducedUpperSets z`
and `U* ∈ inducedUpperSets z` minimizes `tailScore V w y η` over `inducedUpperSets z` with
`U₀ ⊆ U*`, then `U* ∩ U₀ᶜ` minimizes `tailScore` over `inducedUpperSets (z|_{U₀ᶜ})`. -/
theorem lem_index_upperSet {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    {z : ι → X} {U₀ : Finset ι} (hU₀ : U₀ ∈ inducedUpperSets z)
    (V : ℝ → ℝ → ℝ) (w y : ι → ℝ) (η : ℝ) {Ustar : Finset ι}
    (hmin : ∀ U ∈ inducedUpperSets z, tailScore V w y η Ustar ≤ tailScore V w y η U)
    (hsub : U₀ ⊆ Ustar) :
    let B := U₀ᶜ
    ∀ U' ∈ inducedUpperSets (fun i : B ↦ z i.1),
      tailScore V (fun i : B ↦ w i.1) (fun i : B ↦ y i.1) η
        (Finset.univ.filter fun i : B ↦ i.1 ∈ Ustar) ≤
      tailScore V (fun i : B ↦ w i.1) (fun i : B ↦ y i.1) η U' := by
  intro B U' hU'
  let emb : B ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let U₁ : Finset ι := U₀ ∪ U'.map emb
  have hU₁_up : U₁ ∈ inducedUpperSets z := by
    rw [mem_inducedUpperSets_iff]
    intro a b ha hab
    rcases Finset.mem_union.mp ha with ha₀ | ha'
    · exact Finset.mem_union_left _ ((mem_inducedUpperSets_iff.mp hU₀) ha₀ hab)
    · obtain ⟨a', ha'_mem, rfl⟩ := Finset.mem_map.mp ha'
      by_cases hb₀ : b ∈ U₀
      · exact Finset.mem_union_left _ hb₀
      · have hbB : b ∈ B := Finset.mem_compl.mpr hb₀
        have hb' : (⟨b, hbB⟩ : B) ∈ U' := (mem_inducedUpperSets_iff.mp hU') ha'_mem hab
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨b, hbB⟩, hb', rfl⟩)
  have hle := hmin U₁ hU₁_up
  have hsplit_star : tailScore V w y η Ustar =
      tailScore V (fun i : B ↦ w i.1) (fun i : B ↦ y i.1) η
        (Finset.univ.filter fun i : B ↦ i.1 ∈ Ustar) +
        tailScore V w y η U₀ := by
    have hunion : (Finset.univ.filter fun i : B ↦ i.1 ∈ Ustar).map emb ∪ U₀ = Ustar := by
      ext k
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        emb, Function.Embedding.coeFn_mk]
      refine ⟨?_, ?_⟩
      · rintro (⟨a, ha, rfl⟩ | hk₀)
        · exact ha
        · exact hsub hk₀
      · intro hk
        by_cases hk₀ : k ∈ U₀
        · exact Or.inr hk₀
        · exact Or.inl ⟨⟨k, Finset.mem_compl.mpr hk₀⟩, hk, rfl⟩
    have hdisj : Disjoint ((Finset.univ.filter fun i : B ↦ i.1 ∈ Ustar).map emb) U₀ := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hk1
      exact (Finset.mem_compl.mp a.2) hk2
    dsimp only [tailScore]
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj, Finset.sum_map]
    rfl
  have hsplit_one : tailScore V w y η U₁ =
      tailScore V (fun i : B ↦ w i.1) (fun i : B ↦ y i.1) η U' +
        tailScore V w y η U₀ := by
    have hdisj : Disjoint (U'.map emb) U₀ := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hk1
      exact (Finset.mem_compl.mp a.2) hk2
    dsimp only [tailScore, U₁]
    rw [Finset.union_comm, Finset.sum_union hdisj, Finset.sum_map]
    rfl
  linarith

/-- **Lemma 3.4**: For strictly ordered covariates `z_1 < ⋯ < z_n` and
`m < n`, any minimizing tail index `ℓ ∈ I_{1:n}(η)` with `ℓ ≤ m + 1` induces a minimizing
tail index on the prefix `{z_1, ..., z_{m+1}}`. -/
theorem lem_index {n : ℕ} {X : Type*} [Preorder X] {z : Fin n → X} (hz : StrictMono z)
    (V : ℝ → ℝ → ℝ) (w y : Fin n → ℝ) (η : ℝ) {m ℓ : ℕ}
    (hℓ_mem : ℓ ∈ minTailIndices z V w y η) (hℓ_le : ℓ ≤ m + 1) :
    let B := (suffixFinset n (m + 1))ᶜ
    ∀ U' ∈ inducedUpperSets (fun i : B ↦ z i.1),
      tailScore V (fun i : B ↦ w i.1) (fun i : B ↦ y i.1) η
        (Finset.univ.filter fun i : B ↦ i.1 ∈ suffixFinset n ℓ) ≤
      tailScore V (fun i : B ↦ w i.1) (fun i : B ↦ y i.1) η U' := by
  intro B U' hU'
  have hU₀ : suffixFinset n (m + 1) ∈ inducedUpperSets z :=
    suffixFinset_mem_inducedUpperSets hz (m + 1)
  have hsub : suffixFinset n (m + 1) ⊆ suffixFinset n ℓ := by
    intro i hi
    rw [mem_suffixFinset_iff] at hi ⊢
    omega
  exact lem_index_upperSet hU₀ V w y η hℓ_mem.2 hsub U' hU'

private lemma geFinset_mem_inducedUpperSets' {ι X : Type*} [LE X] [Fintype ι]
    {x : ι → X} {g : ι → ℝ} (hg : g ∈ isotoneCone x) (η : ℝ) :
    geFinset g η ∈ inducedUpperSets x :=
  mem_inducedUpperSets_iff.mpr fun _ _ hi hij ↦
    mem_geFinset_iff.mpr ((mem_geFinset_iff.mp hi).trans (hg hij))

private lemma integrable_finset_sum_mem {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (μ : Measure ℝ) (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun η ↦ ∑ i ∈ S, f i η) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun η ↦ ∑ i ∈ insert a s, f i η) = fun η ↦ f a η + ∑ i ∈ s, f i η := by
      ext η; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_mem {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (μ : Measure ℝ) (hf : ∀ i ∈ S, Integrable (f i) μ) :
    (∑ i ∈ S, ∫ η, f i η ∂μ) = ∫ η, (∑ i ∈ S, f i η) ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun η ↦ ∑ i ∈ insert a s, f i η) = fun η ↦ f a η + ∑ i ∈ s, f i η := by
      ext η; exact Finset.sum_insert ha
    rw [Finset.sum_insert ha, hfun,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_mem s f μ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Integral representation of the difference of weighted mixture losses. -/
theorem sum_mul_mixtureIdLoss_sub_eq_integral {ι : Type*}
    {V : ℝ → ℝ → ℝ} (hmono : ∀ y, Monotone (fun η ↦ V η y))
    (H₁ : Measure ℝ) [IsLocallyFiniteMeasure H₁] (S : Finset ι) (w y g₁ g₂ : ι → ℝ) :
    (∑ i ∈ S, (w i * mixtureIdLoss V H₁ (g₁ i) (y i) - w i * mixtureIdLoss V H₁ (g₂ i) (y i))) =
      ∫ η, (tailScore V w y η (S.filter fun i ↦ η ≤ g₁ i) -
        tailScore V w y η (S.filter fun i ↦ η ≤ g₂ i)) ∂H₁ := by
  classical
  have hint : ∀ i ∈ S, Integrable
      (fun η ↦ w i * (((if η ≤ g₁ i then (1 : ℝ) else 0) -
        (if η ≤ g₂ i then (1 : ℝ) else 0)) * V η (y i))) H₁ := by
    intro i _
    have h1 := integrable_elemIdScore hmono H₁ (g₁ i) (y i)
    have h2 := integrable_elemIdScore hmono H₁ (g₂ i) (y i)
    refine ((h1.sub h2).const_mul (w i)).congr (ae_of_all _ fun η ↦ ?_)
    simp only [elemIdScore_def, Pi.sub_apply]
    ring
  have hsum :
      (∑ i ∈ S, (w i * mixtureIdLoss V H₁ (g₁ i) (y i) - w i * mixtureIdLoss V H₁ (g₂ i) (y i))) =
      ∑ i ∈ S, ∫ η, w i * (((if η ≤ g₁ i then (1 : ℝ) else 0) -
        (if η ≤ g₂ i then (1 : ℝ) else 0)) * V η (y i)) ∂H₁ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, mixtureIdLoss_sub_mixtureIdLoss hmono H₁, ← integral_const_mul]
  rw [hsum, integral_finset_sum_mem S _ H₁ hint]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  simp only [tailScore, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

private lemma gtFinset_isotoneIdLower_nonpos_lower {ι X : Type*} [LE X] [Fintype ι]
    [DecidableEq ι] {x : ι → X} {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {w y : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (r : ℝ) (L : Finset ι) (hL : IsInducedLowerSet x L) :
    ∑ i ∈ gtFinset (isotoneIdLower x V w y) r ∩ L, w i * V r (y i) ≤ 0 := by
  set W := gtFinset (isotoneIdLower x V w y) r
  have hW_sub : ∀ j ∈ W, ∃ Uj ∈ upperSetsContaining x j, Uj ⊆ W ∧
      ∀ L' ∈ lowerSetsContaining x j, ∑ i ∈ Uj ∩ L', w i * V r (y i) < 0 := by
    intro j hj
    rw [mem_gtFinset_iff, isotoneIdLower_def, Finset.lt_sup'_iff] at hj
    obtain ⟨U₀, hU₀, hinf_gt⟩ := hj
    set r' := (r + (lowerSetsContaining x j).inf' (lowerSetsContaining_nonempty x j) fun L' ↦
      idFunctionalLower V w y (U₀ ∩ L')) / 2
    have hrr' : r < r' := by dsimp only [r']; linarith
    have hr'_lt_inf :
        r' < (lowerSetsContaining x j).inf' (lowerSetsContaining_nonempty x j) fun L' ↦
          idFunctionalLower V w y (U₀ ∩ L') := by dsimp only [r']; linarith
    have hneg₀ : ∀ L' ∈ lowerSetsContaining x j, ∑ i ∈ U₀ ∩ L', w i * V r' (y i) < 0 := by
      intro L' hL'
      have hlt' := (Finset.lt_inf'_iff (lowerSetsContaining_nonempty x j)).mp hr'_lt_inf L' hL'
      have hne := inter_nonempty_of_mem_upperSetsContaining_of_mem_lowerSetsContaining hU₀ hL'
      exact weightedSum_lt_zero_of_lt_idFunctionalLower hV (fun i _ ↦ hw i)
        (hbracket (U₀ ∩ L') hne).1 hlt'
    have hmin_ex : ∀ (n : ℕ) (U : Finset ι), U.card = n → U ∈ upperSetsContaining x j →
        (∀ L' ∈ lowerSetsContaining x j, ∑ i ∈ U ∩ L', w i * V r' (y i) < 0) →
        ∃ Uj ∈ upperSetsContaining x j,
          (∀ L' ∈ lowerSetsContaining x j, ∑ i ∈ Uj ∩ L', w i * V r' (y i) < 0) ∧
          (∀ U' ∈ upperSetsContaining x j, U' ⊂ Uj →
            ∃ L' ∈ lowerSetsContaining x j, 0 ≤ ∑ i ∈ U' ∩ L', w i * V r' (y i)) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro U hcard hU hneg
        by_cases hmin : ∀ U' ∈ upperSetsContaining x j, U' ⊂ U →
            ∃ L' ∈ lowerSetsContaining x j, 0 ≤ ∑ i ∈ U' ∩ L', w i * V r' (y i)
        · exact ⟨U, hU, hneg, hmin⟩
        · push Not at hmin
          obtain ⟨U', hU', hU'sub, hneg'⟩ := hmin
          exact ih U'.card (hcard ▸ Finset.card_lt_card hU'sub) U' rfl hU' hneg'
    obtain ⟨Uj, hUj, hneg, hUj_min⟩ := hmin_ex U₀.card U₀ rfl hU₀ hneg₀
    have hneg_all : ∀ k ∈ Uj, ∀ L' ∈ lowerSetsContaining x k,
        ∑ i ∈ Uj ∩ L', w i * V r' (y i) < 0 := by
      intro k hk L' hL'
      by_cases hjL : j ∈ L'
      · exact hneg L'
          (mem_lowerSetsContaining_iff.mpr ⟨(mem_lowerSetsContaining_iff.mp hL').1, hjL⟩)
      · have hL_low := (mem_lowerSetsContaining_iff.mp hL').1
        have hLc_up : L'ᶜ ∈ inducedUpperSets x :=
          mem_inducedLowerSets_iff_compl_mem_inducedUpperSets.mp hL_low
        have hU'_cont : Uj ∩ L'ᶜ ∈ upperSetsContaining x j :=
          mem_upperSetsContaining_iff.mpr ⟨inter_mem_inducedUpperSets
            (mem_upperSetsContaining_iff.mp hUj).1 hLc_up,
            Finset.mem_inter.mpr ⟨(mem_upperSetsContaining_iff.mp hUj).2, Finset.mem_compl.mpr hjL⟩⟩
        have hU'_ssub : Uj ∩ L'ᶜ ⊂ Uj := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq ↦ ?_⟩
          have hk' : k ∈ Uj ∩ L'ᶜ := by rw [heq]; exact hk
          exact (Finset.mem_compl.mp (Finset.mem_inter.mp hk').2)
            (mem_lowerSetsContaining_iff.mp hL').2
        obtain ⟨L'', hL'', hnonneg⟩ := hUj_min (Uj ∩ L'ᶜ) hU'_cont hU'_ssub
        have hL''_mem := mem_lowerSetsContaining_iff.mp hL''
        have hun_cont : L' ∪ L'' ∈ lowerSetsContaining x j :=
          mem_lowerSetsContaining_iff.mpr ⟨union_mem_inducedLowerSets hL_low hL''_mem.1,
            Finset.mem_union_right _ hL''_mem.2⟩
        have htot_neg := hneg (L' ∪ L'') hun_cont
        have hsplit : Uj ∩ (L' ∪ L'') = (Uj ∩ L') ∪ ((Uj ∩ L'ᶜ) ∩ L'') := by
          ext i; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]; tauto
        have hdisj : Disjoint (Uj ∩ L') ((Uj ∩ L'ᶜ) ∩ L'') := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          simp only [Finset.mem_inter, Finset.mem_compl] at hi1 hi2
          exact hi2.1.2 hi1.2
        rw [hsplit, Finset.sum_union hdisj] at htot_neg
        linarith
    refine ⟨Uj, hUj, fun k hk ↦ ?_, fun L' hL' ↦ lt_of_le_of_lt
      (hV.weightedSum_monotone (y := y) (S := Uj ∩ L') (fun i _ ↦ hw i) hrr'.le)
      (hneg_all j (mem_upperSetsContaining_iff.mp hUj).2 L' hL')⟩
    rw [mem_gtFinset_iff, isotoneIdLower_def, Finset.lt_sup'_iff]
    have hUk : Uj ∈ upperSetsContaining x k :=
      mem_upperSetsContaining_iff.mpr ⟨(mem_upperSetsContaining_iff.mp hUj).1, hk⟩
    refine ⟨Uj, hUk, (Finset.lt_inf'_iff (lowerSetsContaining_nonempty x k)).mpr fun L' hL' ↦ ?_⟩
    have hne := inter_nonempty_of_mem_upperSetsContaining_of_mem_lowerSetsContaining hUk hL'
    exact lt_of_lt_of_le hrr' (le_idFunctionalLower_of_weightedSum_lt_zero hV (fun i _ ↦ hw i)
      (hbracket (Uj ∩ L') hne).2 (hneg_all k hk L' hL'))
  have hW_neg : ∀ (n : ℕ) (L₀ : Finset ι), (W ∩ L₀).card = n →
      IsInducedLowerSet x L₀ → (W ∩ L₀).Nonempty →
      ∑ i ∈ W ∩ L₀, w i * V r (y i) < 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro L₀ hcard hL₀ hne
      obtain ⟨a, ha⟩ := hne
      have haW : a ∈ W := (Finset.mem_inter.mp ha).1
      have haL : a ∈ L₀ := (Finset.mem_inter.mp ha).2
      obtain ⟨Ua, hUa_cont, hUa_subW, hUa_neg⟩ := hW_sub a haW
      have h1 : ∑ i ∈ Ua ∩ L₀, w i * V r (y i) < 0 :=
        hUa_neg L₀ (mem_lowerSetsContaining_iff.mpr ⟨mem_inducedLowerSets_iff.mpr hL₀, haL⟩)
      set L' := L₀ ∩ Uaᶜ
      have hL'_low : IsInducedLowerSet x L' := by
        rw [← mem_inducedLowerSets_iff] at hL₀ ⊢
        refine inter_mem_inducedLowerSets hL₀ ?_
        rw [mem_inducedLowerSets_iff_compl_mem_inducedUpperSets, compl_compl]
        exact (mem_upperSetsContaining_iff.mp hUa_cont).1
      have hsplit : W ∩ L₀ = (Ua ∩ L₀) ∪ (W ∩ L') := by
        ext k; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl, L']
        exact ⟨fun ⟨hkW, hkL⟩ ↦ by by_cases hkUa : k ∈ Ua <;> tauto,
          fun h ↦ by
            rcases h with ⟨hkUa, hkL⟩ | ⟨hkW, hkL, _⟩
            · exact ⟨hUa_subW hkUa, hkL⟩
            · exact ⟨hkW, hkL⟩⟩
      have hdisj : Disjoint (Ua ∩ L₀) (W ∩ L') := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_inter, Finset.mem_compl, L'] at hk1 hk2
        exact hk2.2.2 hk1.1
      rw [hsplit, Finset.sum_union hdisj]
      have h2 : ∑ i ∈ W ∩ L', w i * V r (y i) ≤ 0 := by
        by_cases hne' : (W ∩ L').Nonempty
        · have hlt_card : (W ∩ L').card < n := by
            rw [← hcard, hsplit, Finset.card_union_of_disjoint hdisj]
            have hpos_card : 0 < (Ua ∩ L₀).card := Finset.card_pos.mpr
              ⟨a, Finset.mem_inter.mpr ⟨(mem_upperSetsContaining_iff.mp hUa_cont).2, haL⟩⟩
            omega
          exact (ih (W ∩ L').card hlt_card L' rfl hL'_low hne').le
        · rw [Finset.not_nonempty_iff_eq_empty] at hne'; simp [hne']
      linarith
  by_cases hne : (W ∩ L).Nonempty
  · exact (hW_neg (W ∩ L).card L rfl hL hne).le
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]

/-- Weak superlevel sets `{i | η ≤ isotoneIdLower x V w y i}` minimize `tailScore V w y η`
over `inducedUpperSets x` for every `η : ℝ`. -/
theorem geFinset_isotoneIdLower_isMin_tailScore {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    {x : ι → X} {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {w y : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (η : ℝ) (U : Finset ι) (hU : U ∈ inducedUpperSets x) :
    tailScore V w y η (geFinset (isotoneIdLower x V w y) η) ≤ tailScore V w y η U := by
  dsimp only [tailScore]
  set G := geFinset (isotoneIdLower x V w y) η
  have hG_up : G ∈ inducedUpperSets x :=
    geFinset_mem_inducedUpperSets' (isotoneIdLower_mem_isotoneCone hV hw hbracket) η
  have hseq : ∃ N : ℕ, ∀ k ≥ N,
      gtFinset (isotoneIdLower x V w y) (η - 1 / ((k : ℝ) + 1)) = G := by
    have hfin : ∀ j : ι, ∃ Nj : ℕ, ∀ k ≥ Nj,
        (j ∈ gtFinset (isotoneIdLower x V w y) (η - 1 / ((k : ℝ) + 1)) ↔ j ∈ G) := by
      intro j
      refine ⟨?_, ?_⟩
      · by_cases hj : η ≤ isotoneIdLower x V w y j
        · exact 0
        · exact Nat.find (exists_nat_gt (1 / (η - isotoneIdLower x V w y j)))
      · intro k hk
        change j ∈ gtFinset (isotoneIdLower x V w y) (η - 1 / ((k : ℝ) + 1)) ↔
          j ∈ geFinset (isotoneIdLower x V w y) η
        rw [mem_gtFinset_iff, mem_geFinset_iff]
        by_cases hj : η ≤ isotoneIdLower x V w y j
        · simp only [hj, ↓reduceDIte] at hk
          refine ⟨fun _ ↦ hj, fun _ ↦ ?_⟩
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        · simp only [hj, ↓reduceDIte] at hk
          have hN := Nat.find_spec (exists_nat_gt (1 / (η - isotoneIdLower x V w y j)))
          have hj_lt : isotoneIdLower x V w y j < η := not_le.mp hj
          refine ⟨fun hlt ↦ absurd ?_ hj, fun hge ↦ absurd hge hj⟩
          have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hdiff_pos : 0 < η - isotoneIdLower x V w y j := sub_pos.mpr hj_lt
          have h1 : 1 / (η - isotoneIdLower x V w y j) < (k : ℝ) + 1 :=
            lt_of_lt_of_le hN (by exact_mod_cast Nat.le_add_right_of_le hk)
          rw [div_lt_iff₀ hdiff_pos] at h1
          have h2 : 1 / ((k : ℝ) + 1) < η - isotoneIdLower x V w y j := by
            rw [div_lt_iff₀ hk_pos]; linarith
          linarith
    choose Nj hNj using hfin
    refine ⟨Finset.univ.sup Nj, fun k hk ↦ ?_⟩
    ext j
    exact hNj j k (le_trans (Finset.le_sup (Finset.mem_univ j)) hk)
  obtain ⟨N, hN⟩ := hseq
  have hlim_arg : Filter.Tendsto (fun k : ℕ ↦ η - 1 / ((k : ℝ) + 1))
      Filter.atTop (nhdsWithin η (Iic η)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun k ↦ ?_⟩
    · have hsub := Filter.Tendsto.sub (tendsto_const_nhds (x := η))
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [sub_zero] using hsub
    · rw [Set.mem_Iic]
      have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have hG_nonpos_lower : ∀ L : Finset ι, IsInducedLowerSet x L →
      ∑ i ∈ G ∩ L, w i * V η (y i) ≤ 0 := by
    intro L hL
    have htend_GL : Filter.Tendsto
        (fun k : ℕ ↦ ∑ i ∈ gtFinset (isotoneIdLower x V w y) (η - 1 / ((k : ℝ) + 1)) ∩ L,
          w i * V (η - 1 / ((k : ℝ) + 1)) (y i))
        Filter.atTop (nhds (∑ i ∈ G ∩ L, w i * V η (y i))) := by
      have h_eventually :
          (fun k : ℕ ↦ ∑ i ∈ gtFinset (isotoneIdLower x V w y) (η - 1 / ((k : ℝ) + 1)) ∩ L,
            w i * V (η - 1 / ((k : ℝ) + 1)) (y i)) =ᶠ[Filter.atTop]
          (fun k : ℕ ↦ ∑ i ∈ G ∩ L, w i * V (η - 1 / ((k : ℝ) + 1)) (y i)) := by
        simp only [Filter.EventuallyEq, Filter.eventually_atTop]
        refine ⟨N, fun k hk ↦ ?_⟩
        rw [hN k hk]
      rw [Filter.tendsto_congr' h_eventually]
      exact (hV.weightedSum_leftContinuous w y (G ∩ L) η).tendsto.comp hlim_arg
    exact le_of_tendsto' htend_GL fun k ↦
      gtFinset_isotoneIdLower_nonpos_lower hV hw hbracket (η - 1 / ((k : ℝ) + 1)) L hL
  have hG_le_inter : ∑ i ∈ G, w i * V η (y i) ≤ ∑ i ∈ U ∩ G, w i * V η (y i) := by
    have hpart :
        (∑ i ∈ G ∩ U, w i * V η (y i)) + (∑ i ∈ G ∩ Uᶜ, w i * V η (y i)) =
          ∑ i ∈ G, w i * V η (y i) := by
      rw [← Finset.sum_union_inter]
      have hun : (G ∩ U) ∪ (G ∩ Uᶜ) = G := by
        ext k; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      have hin : (G ∩ U) ∩ (G ∩ Uᶜ) = ∅ := by
        ext k; simp only [Finset.mem_inter, Finset.mem_compl, Finset.notMem_empty]; tauto
      rw [hun, hin, Finset.sum_empty, add_zero]
    have hUc_low : IsInducedLowerSet x Uᶜ := by
      rw [← mem_inducedLowerSets_iff, mem_inducedLowerSets_iff_compl_mem_inducedUpperSets,
        compl_compl]
      exact hU
    have h2 := hG_nonpos_lower Uᶜ hUc_low
    rw [Finset.inter_comm U G]
    linarith
  have hG_le_union : ∑ i ∈ G, w i * V η (y i) ≤ ∑ i ∈ U ∪ G, w i * V η (y i) := by
    have hstep : ∀ (n : ℕ) (U₁ : Finset ι), (U₁ \ G).card = n →
        U₁ ∈ inducedUpperSets x → G ⊆ U₁ →
        ∑ i ∈ G, w i * V η (y i) ≤ ∑ i ∈ U₁, w i * V η (y i) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro U₁ hcard hU₁ hGU₁
        by_cases hdiff_ne : (U₁ \ G).Nonempty
        · obtain ⟨a, ha⟩ := hdiff_ne
          have haU₁ : a ∈ U₁ := (Finset.mem_sdiff.mp ha).1
          have haG : a ∉ G := (Finset.mem_sdiff.mp ha).2
          have ha_lt : isotoneIdLower x V w y a < η := by
            rw [mem_geFinset_iff] at haG; exact not_le.mp haG
          have hU₁_cont : U₁ ∈ upperSetsContaining x a :=
            mem_upperSetsContaining_iff.mpr ⟨hU₁, haU₁⟩
          have hinf_lt :
              ((lowerSetsContaining x a).inf' (lowerSetsContaining_nonempty x a) fun L ↦
                idFunctionalLower V w y (U₁ ∩ L)) < η := by
            refine lt_of_le_of_lt ?_ ha_lt
            rw [isotoneIdLower_def]
            exact Finset.le_sup'
              (fun U ↦ (lowerSetsContaining x a).inf' (lowerSetsContaining_nonempty x a) fun L ↦
                idFunctionalLower V w y (U ∩ L)) hU₁_cont
          rw [Finset.inf'_lt_iff] at hinf_lt
          obtain ⟨La, hLa_cont, hLa_id_lt⟩ := hinf_lt
          have hLa_mem := mem_lowerSetsContaining_iff.mp hLa_cont
          have hLa_low : IsInducedLowerSet x La := mem_inducedLowerSets_iff.mp hLa_mem.1
          have hLac_up : Laᶜ ∈ inducedUpperSets x :=
            mem_inducedLowerSets_iff_compl_mem_inducedUpperSets.mp hLa_mem.1
          have hne : (U₁ ∩ La).Nonempty :=
            inter_nonempty_of_mem_upperSetsContaining_of_mem_lowerSetsContaining hU₁_cont hLa_cont
          obtain ⟨_, hpos⟩ := hbracket (U₁ ∩ La) hne
          have hLa_nonneg : 0 ≤ ∑ i ∈ U₁ ∩ La, w i * V η (y i) := by
            by_contra hneg_sum; push Not at hneg_sum
            exact not_le.mpr hLa_id_lt
              (le_idFunctionalLower_of_weightedSum_lt_zero hV (fun i _ ↦ hw i) hpos hneg_sum)
          set U₂ := U₁ ∩ (G ∪ Laᶜ)
          have hU₂_up : U₂ ∈ inducedUpperSets x :=
            inter_mem_inducedUpperSets hU₁ (union_mem_inducedUpperSets hG_up hLac_up)
          have hGU₂ : G ⊆ U₂ := fun k hk ↦
            Finset.mem_inter.mpr ⟨hGU₁ hk, Finset.mem_union_left _ hk⟩
          have hU₂_sub_U₁ : U₂ ⊆ U₁ := Finset.inter_subset_left
          have hsdiff_eq : U₁ \ U₂ = (U₁ ∩ La) \ (G ∩ La) := by
            ext k
            simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, Finset.mem_compl, U₂]
            tauto
          have hblock_nonneg : 0 ≤ ∑ i ∈ U₁ \ U₂, w i * V η (y i) := by
            rw [hsdiff_eq, Finset.sum_sdiff_eq_sub (Finset.inter_subset_inter_right hGU₁)]
            linarith [hG_nonpos_lower La hLa_low]
          have hU₂_le_U₁ : ∑ i ∈ U₂, w i * V η (y i) ≤ ∑ i ∈ U₁, w i * V η (y i) := by
            have hsub := Finset.sum_sdiff_eq_sub hU₂_sub_U₁ (f := fun i ↦ w i * V η (y i))
            linarith
          have hlt_card : (U₂ \ G).card < n := by
            rw [← hcard]
            refine Finset.card_lt_card
              ⟨Finset.sdiff_subset_sdiff hU₂_sub_U₁ (Finset.Subset.refl G), ?_⟩
            intro hsub
            have ha_in := hsub ha
            rcases Finset.mem_union.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha_in).1).2 with
              ha_inG | ha_inLac
            · exact haG ha_inG
            · exact (Finset.mem_compl.mp ha_inLac) hLa_mem.2
          exact le_trans (ih (U₂ \ G).card hlt_card U₂ rfl hU₂_up hGU₂) hU₂_le_U₁
        · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hdiff_ne
          have heq : U₁ = G := Finset.Subset.antisymm hdiff_ne hGU₁
          rw [heq]
    exact hstep ((U ∪ G) \ G).card (U ∪ G) rfl
      (union_mem_inducedUpperSets hU hG_up) Finset.subset_union_right
  have hmod := Finset.sum_union_inter (f := fun i ↦ w i * V η (y i)) (s₁ := U) (s₂ := G)
  linarith

/-- **Corollary 3.5**: If `gHat₁ ∈ isotoneCone z` minimizes the weighted
mixture loss `∑ i, w_i L(g_i, y_i)` and has a strict jump between `B = U₀ᶜ` and
`U₀ ∈ inducedUpperSets z` (`∀ a ∈ B, ∀ b ∈ U₀, gHat₁ a < gHat₁ b`), then `gHat₁|_B` minimizes the
restricted weighted mixture loss on `B`. -/
theorem cor_opt_upperSet {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    {z : ι → X} {U₀ : Finset ι} (hU₀ : U₀ ∈ inducedUpperSets z)
    {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V) {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b)) {w y gHat₁ : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (hgHat₁ : gHat₁ ∈ isotoneCone z)
    (hmin : IsMinOn (fun g ↦ ∑ j, w j * mixtureIdLoss V H₁ (g j) (y j)) (isotoneCone z) gHat₁)
    (hgap : ∀ a ∈ U₀ᶜ, ∀ b ∈ U₀, gHat₁ a < gHat₁ b) :
    let B := U₀ᶜ
    IsMinOn (fun g' : B → ℝ ↦ ∑ j : B, w j.1 * mixtureIdLoss V H₁ (g' j) (y j.1))
      (isotoneCone (fun i : B ↦ z i.1)) (fun i : B ↦ gHat₁ i.1) := by
  intro B g' hg'
  change (∑ j : B, w j.1 * mixtureIdLoss V H₁ (gHat₁ j.1) (y j.1)) ≤
    ∑ j : B, w j.1 * mixtureIdLoss V H₁ (g' j) (y j.1)
  rw [← sub_nonpos, ← Finset.sum_sub_distrib,
    sum_mul_mixtureIdLoss_sub_eq_integral hV.monotone H₁ Finset.univ
      (fun i : B ↦ w i.1) (fun i : B ↦ y i.1) (fun i : B ↦ gHat₁ i.1) g']
  have hae_min : ∀ᵐ η ∂H₁, ∀ U ∈ inducedUpperSets z,
      tailScore V w y η (geFinset gHat₁ η) ≤ tailScore V w y η U := by
    let m := isotoneIdLower z V w y
    have hm_min := sum_mul_mixtureIdLoss_isotoneIdLower_le (H₁ := H₁) hV hw hbracket hgHat₁
    have hg_min := hmin (isotoneIdLower_mem_isotoneCone hV hw hbracket)
    have heq_sum :
        (∑ k, w k * mixtureIdLoss V H₁ (m k) (y k)) =
          ∑ k, w k * mixtureIdLoss V H₁ (gHat₁ k) (y k) := le_antisymm hm_min hg_min
    let diff : ℝ → ℝ := fun η ↦
      tailScore V w y η (geFinset gHat₁ η) - tailScore V w y η (geFinset m η)
    have hdiff_int : Integrable diff H₁ := by
      have hint := integrable_finset_sum_mem Finset.univ
        (fun k η ↦ w k * (elemIdScore V η (gHat₁ k) (y k) - elemIdScore V η (m k) (y k))) H₁
        fun k _ ↦ ((integrable_elemIdScore hV.monotone H₁ (gHat₁ k) (y k)).sub
          (integrable_elemIdScore hV.monotone H₁ (m k) (y k))).const_mul (w k)
      refine hint.congr (ae_of_all _ fun η ↦ ?_)
      simp only [diff, tailScore, geFinset_def, Finset.sum_filter, elemIdScore_sub_elemIdScore]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    have h_int_eq : ∫ η, diff η ∂H₁ = 0 := by
      have hsum :
          (∑ k, (w k * mixtureIdLoss V H₁ (gHat₁ k) (y k) -
            w k * mixtureIdLoss V H₁ (m k) (y k))) = ∫ η, diff η ∂H₁ := by
        rw [sum_mul_mixtureIdLoss_sub_eq_integral hV.monotone H₁ Finset.univ w y gHat₁ m]
        refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
        simp only [diff, tailScore, geFinset_def, Finset.sum_filter]
      rw [← hsum, Finset.sum_sub_distrib, heq_sum, sub_self]
    have hdiff_nonneg : 0 ≤ᵐ[H₁] diff := ae_of_all _ fun η ↦ by
      dsimp only [diff, Pi.zero_apply]
      linarith [geFinset_isotoneIdLower_isMin_tailScore hV hw hbracket η (geFinset gHat₁ η)
        (geFinset_mem_inducedUpperSets' hgHat₁ η)]
    have hae_zero : diff =ᵐ[H₁] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp h_int_eq
    filter_upwards [hae_zero] with η hη U hU
    have h0 : tailScore V w y η (geFinset gHat₁ η) = tailScore V w y η (geFinset m η) :=
      sub_eq_zero.mp hη
    rw [h0]
    exact geFinset_isotoneIdLower_isMin_tailScore hV hw hbracket η U hU
  refine integral_nonpos_of_ae ?_
  filter_upwards [hae_min] with η hη_min
  have hsub_eq : (Finset.univ.filter fun i : B ↦ η ≤ gHat₁ i.1) =
      Finset.univ.filter fun i : B ↦ i.1 ∈ geFinset gHat₁ η := by
    ext i; simp [geFinset_def]
  have hg'_eq : (Finset.univ.filter fun i : B ↦ η ≤ g' i) = geFinset g' η := rfl
  rw [hsub_eq, hg'_eq]
  dsimp only [Pi.zero_apply]
  rw [sub_nonpos]
  by_cases hU₀_sub : U₀ ⊆ geFinset gHat₁ η
  · exact lem_index_upperSet hU₀ V w y η hη_min hU₀_sub (geFinset g' η)
      (geFinset_mem_inducedUpperSets' hg' η)
  · rw [Finset.not_subset] at hU₀_sub
    obtain ⟨b₀, hb₀_U₀, hb₀_not⟩ := hU₀_sub
    rw [mem_geFinset_iff, not_le] at hb₀_not
    have hB_empty : (Finset.univ.filter fun i : B ↦ i.1 ∈ geFinset gHat₁ η) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_geFinset_iff,
        Finset.notMem_empty, iff_false, not_le]
      exact lt_trans (hgap a.1 a.2 b₀ hb₀_U₀) hb₀_not
    rw [hB_empty]
    simp only [tailScore, Finset.sum_empty]
    by_cases hB_ne : B.Nonempty
    · have hU₀_ne : U₀.Nonempty := ⟨b₀, hb₀_U₀⟩
      let a_max : ℝ := B.sup' hB_ne gHat₁
      let b_min : ℝ := U₀.inf' hU₀_ne gHat₁
      have ha_lt_bmin : a_max < b_min := by
        rw [Finset.sup'_lt_iff]
        intro a ha
        dsimp only [b_min]
        rw [Finset.lt_inf'_iff]
        exact fun b hb ↦ hgap a ha b hb
      have hIoo_pos : 0 < H₁ (Ioo a_max b_min) := hH₁ a_max b_min ha_lt_bmin
      have hex_r : ∃ r ∈ Ioo a_max b_min,
          ∀ U ∈ inducedUpperSets z, tailScore V w y r (geFinset gHat₁ r) ≤ tailScore V w y r U := by
        by_contra hno; push Not at hno
        have hae_not : ∀ᵐ r ∂H₁, r ∉ Ioo a_max b_min := by
          filter_upwards [hae_min] with r hr hr_mem
          obtain ⟨U, hU, hlt⟩ := hno r hr_mem
          exact not_lt_of_ge (hr U hU) hlt
        have hzero : H₁ (Ioo a_max b_min) = 0 := by
          simpa only [ae_iff, Classical.not_not, Set.ofPred_mem_eq] using hae_not
        rw [hzero] at hIoo_pos
        exact lt_irrefl 0 hIoo_pos
      obtain ⟨r, hr_mem, hr_min⟩ := hex_r
      have hU₀_r : U₀ ⊆ geFinset gHat₁ r := by
        intro b hb
        rw [mem_geFinset_iff]
        exact le_trans hr_mem.2.le (Finset.inf'_le gHat₁ hb)
      have hB_r_empty : (Finset.univ.filter fun i : B ↦ i.1 ∈ geFinset gHat₁ r) = ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_geFinset_iff,
          Finset.notMem_empty, iff_false, not_le]
        exact lt_of_le_of_lt (Finset.le_sup' gHat₁ a.2) hr_mem.1
      have h0_le_r : 0 ≤ tailScore V (fun i : B ↦ w i.1) (fun i : B ↦ y i.1) r (geFinset g' η) := by
        have hres := lem_index_upperSet hU₀ V w y r hr_min hU₀_r (geFinset g' η)
          (geFinset_mem_inducedUpperSets' hg' η)
        rw [hB_r_empty] at hres
        simpa only [tailScore, Finset.sum_empty] using hres
      have hr_le_η : r ≤ η := le_trans hr_mem.2.le
        (le_trans (Finset.inf'_le gHat₁ hb₀_U₀) hb₀_not.le)
      refine le_trans h0_le_r ?_
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left ((hV.monotone (y i.1)) hr_le_η) (hw i.1)
    · rw [Finset.not_nonempty_iff_eq_empty] at hB_ne
      have hg'_empty : geFinset g' η = ∅ := by
        ext i; exact absurd i.2 (by simp [hB_ne])
      simp [hg'_empty]

/-- **Corollary 3.5** on `Fin n`: if `gHat₁ ∈ isotoneCone z` minimizes the
weighted mixture loss and satisfies `gHat₁(z_m) < gHat₁(z_{m+1})`, then `gHat₁|_{1:m}` is an
optimal solution on `{z_1, ..., z_m}`. -/
theorem cor_opt {n : ℕ} {X : Type*} [Preorder X] {z : Fin n → X} (hz : StrictMono z)
    {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V) {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b)) {w y gHat₁ : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset (Fin n), S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (hgHat₁ : gHat₁ ∈ isotoneCone z)
    (hmin : IsMinOn (fun g ↦ ∑ j, w j * mixtureIdLoss V H₁ (g j) (y j)) (isotoneCone z) gHat₁)
    {m : ℕ} (hm : m + 1 < n) (hjump : gHat₁ ⟨m, Nat.lt_of_succ_lt hm⟩ < gHat₁ ⟨m + 1, hm⟩) :
    let B := (suffixFinset n (m + 1))ᶜ
    IsMinOn (fun g' : B → ℝ ↦ ∑ j : B, w j.1 * mixtureIdLoss V H₁ (g' j) (y j.1))
      (isotoneCone (fun i : B ↦ z i.1)) (fun i : B ↦ gHat₁ i.1) := by
  have hU₀ : suffixFinset n (m + 1) ∈ inducedUpperSets z :=
    suffixFinset_mem_inducedUpperSets hz (m + 1)
  have hB : (suffixFinset n (m + 1))ᶜ = prefixFinset n (m + 1) := suffixFinset_compl n (m + 1)
  have hgap : ∀ a ∈ (suffixFinset n (m + 1))ᶜ, ∀ b ∈ suffixFinset n (m + 1), gHat₁ a < gHat₁ b := by
    intro a ha b hb
    rw [hB, mem_prefixFinset_iff] at ha
    rw [mem_suffixFinset_iff] at hb
    have ha_le : a ≤ ⟨m, Nat.lt_of_succ_lt hm⟩ := Fin.le_def.mpr (Nat.lt_succ_iff.mp ha)
    have hb_ge : (⟨m + 1, hm⟩ : Fin n) ≤ b := Fin.le_def.mpr hb
    have hza : z a ≤ z ⟨m, Nat.lt_of_succ_lt hm⟩ := hz.monotone ha_le
    have hzb : z ⟨m + 1, hm⟩ ≤ z b := hz.monotone hb_ge
    exact lt_of_le_of_lt (hgHat₁ hza) (lt_of_lt_of_le hjump (hgHat₁ hzb))
  exact cor_opt_upperSet hU₀ hV hH₁ hw hbracket hgHat₁ hmin hgap

/-! ### Definition 3.6: Order sensitivity (Steinwart et al., 2014) -/

/-- **Definition 3.6** (`\cite{Steinwart2014}`): Let `𝒫` be a class of probability distributions
on `ℝ`. A loss function `L : ℝ → ℝ → ℝ` is `𝒫`-order sensitive for the interval functional
`T(P) = [T_lower P, T_upper P]` if `T_lower P ≤ T_upper P` for all `P ∈ 𝒫`, the image
`⋃ P ∈ 𝒫, Set.Icc (T_lower P) (T_upper P)` is an interval (`OrdConnected`), and for all `P ∈ 𝒫`
and `t₁, t₂ : ℝ` with either `t₂ < t₁ ≤ T_lower P` or `T_upper P ≤ t₁ < t₂`, we have
`∫ y, L t₁ y ∂P < ∫ y, L t₂ y ∂P`. -/
@[nolint defsWithUnderscore]
def IsOrderSensitive (Pcal : Set (Measure ℝ)) (T_lower T_upper : Measure ℝ → ℝ)
    (L : ℝ → ℝ → ℝ) : Prop :=
  (∀ P ∈ Pcal, T_lower P ≤ T_upper P) ∧
  OrdConnected (⋃ P ∈ Pcal, Set.Icc (T_lower P) (T_upper P)) ∧
  ∀ P ∈ Pcal, ∀ t₁ t₂ : ℝ,
    (t₂ < t₁ ∧ t₁ ≤ T_lower P) ∨ (T_upper P ≤ t₁ ∧ t₁ < t₂) →
      (∫ y, L t₁ y ∂P) < ∫ y, L t₂ y ∂P

theorem isOrderSensitive_iff (Pcal : Set (Measure ℝ)) (T_lower T_upper : Measure ℝ → ℝ)
    (L : ℝ → ℝ → ℝ) :
    IsOrderSensitive Pcal T_lower T_upper L ↔
      (∀ P ∈ Pcal, T_lower P ≤ T_upper P) ∧
      OrdConnected (⋃ P ∈ Pcal, Set.Icc (T_lower P) (T_upper P)) ∧
      ∀ P ∈ Pcal, ∀ t₁ t₂ : ℝ,
        (t₂ < t₁ ∧ t₁ ≤ T_lower P) ∨ (T_upper P ≤ t₁ ∧ t₁ < t₂) →
          (∫ y, L t₁ y ∂P) < ∫ y, L t₂ y ∂P := Iff.rfl

/-- An order-sensitive loss function is strictly consistent whenever `T` is singleton-valued at
`P ∈ 𝒫` (Section 3.2 of `arXiv:2106.15369v1`). -/
theorem IsOrderSensitive.strictlyConsistent_of_singleton {Pcal : Set (Measure ℝ)}
    {T_lower T_upper : Measure ℝ → ℝ} {L : ℝ → ℝ → ℝ}
    (hL : IsOrderSensitive Pcal T_lower T_upper L) {P : Measure ℝ} (hP : P ∈ Pcal)
    (hsing : T_lower P = T_upper P) {x : ℝ} (hne : x ≠ T_lower P) :
    (∫ y, L (T_lower P) y ∂P) < ∫ y, L x y ∂P := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hL.2.2 P hP (T_lower P) x (Or.inl ⟨hlt, le_rfl⟩)
  · exact hL.2.2 P hP (T_lower P) x (Or.inr ⟨hsing.symm.le, hgt⟩)

/-- An order-sensitive loss function whose expected loss is constant on `[T_lower P, T_upper P]`
is consistent for `T(P)` (Section 3.2 of `arXiv:2106.15369v1`). -/
theorem IsOrderSensitive.consistent_of_const {Pcal : Set (Measure ℝ)}
    {T_lower T_upper : Measure ℝ → ℝ} {L : ℝ → ℝ → ℝ}
    (hL : IsOrderSensitive Pcal T_lower T_upper L) {P : Measure ℝ} (hP : P ∈ Pcal)
    (hconst : ∀ t₁ ∈ Set.Icc (T_lower P) (T_upper P),
      ∀ t₂ ∈ Set.Icc (T_lower P) (T_upper P),
      (∫ y, L t₁ y ∂P) = ∫ y, L t₂ y ∂P)
    {t : ℝ} (ht : t ∈ Set.Icc (T_lower P) (T_upper P)) (x : ℝ) :
    (∫ y, L t y ∂P) ≤ ∫ y, L x y ∂P := by
  rcases le_or_gt x (T_lower P) with hxl | hxl
  · rcases eq_or_lt_of_le hxl with rfl | hlt
    · exact (hconst t ht (T_lower P) ⟨le_rfl, hL.1 P hP⟩).le
    · rw [hconst t ht (T_lower P) ⟨le_rfl, hL.1 P hP⟩]
      exact (hL.2.2 P hP (T_lower P) x (Or.inl ⟨hlt, le_rfl⟩)).le
  · rcases le_or_gt x (T_upper P) with hxu | hgt
    · exact (hconst t ht x ⟨hxl.le, hxu⟩).le
    · rw [hconst t ht (T_upper P) ⟨hL.1 P hP, le_rfl⟩]
      exact (hL.2.2 P hP (T_upper P) x (Or.inr ⟨le_rfl, hgt⟩)).le

private lemma integral_lt_zero_of_nonpos_of_Ioo_os {H₁ : Measure ℝ} {f : ℝ → ℝ}
    (hf_int : Integrable f H₁) (hf_nonpos : ∀ᵐ η ∂H₁, f η ≤ 0) {a b : ℝ}
    (hH₁_pos : 0 < H₁ (Ioo a b)) (hneg_on : ∀ η ∈ Ioo a b, f η < 0) :
    ∫ η, f η ∂H₁ < 0 := by
  have hnot_ae : ¬ (-f) =ᵐ[H₁] 0 := by
    intro hae
    have hzero : H₁ {η | f η ≠ 0} = 0 := by
      have heq : {η | f η ≠ 0} = {η | (-f) η ≠ 0} := by ext η; simp
      rw [heq]; exact hae
    have hsub : Ioo a b ⊆ {η | f η ≠ 0} := fun η hη ↦ (hneg_on η hη).ne
    exact hH₁_pos.ne' (le_antisymm (le_trans (measure_mono hsub) hzero.le) zero_le)
  have hpos_int : 0 < ∫ η, (-f) η ∂H₁ := by
    have hge0 : 0 ≤ ∫ η, (-f) η ∂H₁ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hf_nonpos] with η hη
      exact neg_nonneg.mpr hη
    refine lt_of_le_of_ne hge0 fun heq ↦ hnot_ae ?_
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hf_int.neg).mp heq.symm
    filter_upwards [hf_nonpos] with η hη
    exact neg_nonneg.mpr hη
  dsimp only [Pi.neg_apply] at hpos_int
  rw [integral_neg] at hpos_int
  linarith

/-- Any mixture loss `mixtureIdLoss V H₁` whose mixing measure `H₁` assigns strictly positive mass
to every nonempty open interval is `𝒫`-order sensitive for the functional `T(P) = [T⁻ P, T⁺ P]`
induced by `V` (Steinwart et al., 2014, Theorem 7; Section 3.2 of `arXiv:2106.15369v1`). -/
theorem isOrderSensitive_mixtureIdLoss {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b))
    {Pcal : Set (Measure ℝ)}
    (hprob : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hintV : ∀ P ∈ Pcal, ∀ η : ℝ, Integrable (fun y ↦ V η y) P)
    (hbracket : ∀ P ∈ Pcal,
      (∃ a : ℝ, ∫ y, V a y ∂P < 0) ∧ (∃ b : ℝ, 0 < ∫ y, V b y ∂P))
    (hintL : ∀ P ∈ Pcal, ∀ x₁ : ℝ, Integrable (fun y ↦ mixtureIdLoss V H₁ x₁ y) P)
    (hinterval : OrdConnected
      (⋃ P ∈ Pcal,
        Set.Icc (sSup {x : ℝ | ∫ y, V x y ∂P < 0}) (sInf {x : ℝ | 0 < ∫ y, V x y ∂P}))) :
    IsOrderSensitive Pcal
      (fun P ↦ sSup {x : ℝ | ∫ y, V x y ∂P < 0})
      (fun P ↦ sInf {x : ℝ | 0 < ∫ y, V x y ∂P})
      (mixtureIdLoss V H₁) := by
  refine ⟨fun P hP ↦ ?_, hinterval, fun P hP t₁ t₂ hcase ↦ ?_⟩
  · have : IsProbabilityMeasure P := hprob P hP
    obtain ⟨hneg, hpos⟩ := hbracket P hP
    have hmono : Monotone (fun x : ℝ ↦ ∫ y, V x y ∂P) := fun a b hab ↦
      integral_mono (hintV P hP a) (hintV P hP b) (fun y ↦ hV.monotone y hab)
    refine csSup_le hneg fun x hx ↦ le_csInf hpos fun z hz ↦ ?_
    by_contra hgt; push Not at hgt
    linarith [hmono hgt.le, show ∫ y, V x y ∂P < 0 from hx, show 0 < ∫ y, V z y ∂P from hz]
  · have : IsProbabilityMeasure P := hprob P hP
    obtain ⟨hneg, hpos⟩ := hbracket P hP
    have hmono : Monotone (fun x : ℝ ↦ ∫ y, V x y ∂P) := fun a b hab ↦
      integral_mono (hintV P hP a) (hintV P hP b) (fun y ↦ hV.monotone y hab)
    rcases hcase with ⟨hlt, hle⟩ | ⟨hle, hlt⟩
    · have hsub_neg : (∫ y, mixtureIdLoss V H₁ t₁ y ∂P) - ∫ y, mixtureIdLoss V H₁ t₂ y ∂P < 0 := by
        rw [← integral_sub (hintL P hP t₁) (hintL P hP t₂),
          integral_mixtureIdLoss_sub_eq hV H₁ (hintV P hP) hlt.le]
        have hlt_T : ∀ η : ℝ, η < sSup {x : ℝ | ∫ y, V x y ∂P < 0} → ∫ y, V η y ∂P < 0 := by
          intro η hη
          have hne : {x : ℝ | ∫ y, V x y ∂P < 0}.Nonempty := by
            obtain ⟨a, ha⟩ := hneg; exact ⟨a, ha⟩
          obtain ⟨x, hx_mem, hηx⟩ := exists_lt_of_lt_csSup hne hη
          exact lt_of_le_of_lt (hmono hηx.le) hx_mem
        have ht₁_nonpos : ∫ y, V t₁ y ∂P ≤ 0 := by
          let u : ℕ → ℝ := fun n ↦ t₁ - 1 / ((n : ℝ) + 1)
          have hu_lt : ∀ n : ℕ, u n < t₁ := fun n ↦ by
            dsimp only [u]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
          have hu_ge : ∀ n : ℕ, t₁ - 1 ≤ u n := fun n ↦ by
            dsimp only [u]
            have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            linarith
          have hu_lim : Tendsto u atTop (nhds t₁) := by
            have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa [u] using (tendsto_const_nhds (x := t₁)).sub hdiv
          have hbound : Integrable (fun y ↦ |V (t₁ - 1) y| + |V t₁ y|) P :=
            (hintV P hP (t₁ - 1)).abs.add (hintV P hP t₁).abs
          have htend :
              Tendsto (fun n ↦ ∫ y, V (u n) y ∂P) atTop (nhds (∫ y, V t₁ y ∂P)) := by
            refine tendsto_integral_of_dominated_convergence
              (fun y ↦ |V (t₁ - 1) y| + |V t₁ y|)
              (fun n ↦ (hintV P hP (u n)).aestronglyMeasurable) hbound ?_ ?_
            · intro n
              refine ae_of_all _ fun y ↦ ?_
              have hlo : V (t₁ - 1) y ≤ V (u n) y := hV.monotone y (hu_ge n)
              have hhi : V (u n) y ≤ V t₁ y := hV.monotone y (hu_lt n).le
              rw [Real.norm_eq_abs, abs_le]
              constructor
              · linarith [neg_abs_le (V (t₁ - 1) y), abs_nonneg (V t₁ y)]
              · linarith [le_abs_self (V t₁ y), abs_nonneg (V (t₁ - 1) y)]
            · refine ae_of_all _ fun y ↦ ?_
              exact (hV.leftContinuous y t₁).tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
                  (Eventually.of_forall fun n ↦ (hu_lt n).le))
          exact le_of_tendsto htend (Eventually.of_forall fun n ↦
            (hlt_T (u n) (lt_of_lt_of_le (hu_lt n) hle)).le)
        let ν := H₁.restrict (Ioc t₂ t₁)
        have hf_int : Integrable (fun η : ℝ ↦ ∫ y, V η y ∂P) ν := by
          refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
            hmono.measurable.aestronglyMeasurable
            (M := |∫ y, V t₂ y ∂P| + |∫ y, V t₁ y ∂P|) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
          have hlo := hmono hη.1.le
          have hhi := hmono hη.2
          rw [Real.norm_eq_abs, abs_le]
          constructor
          · linarith [neg_abs_le (∫ y, V t₂ y ∂P), abs_nonneg (∫ y, V t₁ y ∂P)]
          · linarith [le_abs_self (∫ y, V t₁ y ∂P), abs_nonneg (∫ y, V t₂ y ∂P)]
        have hf_nonpos : ∀ᵐ η ∂ν, ∫ y, V η y ∂P ≤ 0 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
          rcases eq_or_lt_of_le hη.2 with rfl | hη_lt
          · exact ht₁_nonpos
          · exact (hlt_T η (lt_of_lt_of_le hη_lt hle)).le
        have hν_pos : 0 < ν (Ioo t₂ t₁) := by
          dsimp only [ν]
          rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioc_self]
          exact hH₁ t₂ t₁ hlt
        exact integral_lt_zero_of_nonpos_of_Ioo_os hf_int hf_nonpos hν_pos fun η hη ↦
          hlt_T η (lt_of_lt_of_le hη.2 hle)
      linarith
    · have hsub_pos :
          0 < (∫ y, mixtureIdLoss V H₁ t₂ y ∂P) - ∫ y, mixtureIdLoss V H₁ t₁ y ∂P := by
        rw [← integral_sub (hintL P hP t₂) (hintL P hP t₁),
          integral_mixtureIdLoss_sub_eq hV H₁ (hintV P hP) hlt.le]
        have hgt_T : ∀ η : ℝ, sInf {x : ℝ | 0 < ∫ y, V x y ∂P} < η → 0 < ∫ y, V η y ∂P := by
          intro η hη
          have hne : {x : ℝ | 0 < ∫ y, V x y ∂P}.Nonempty := by
            obtain ⟨b, hb⟩ := hpos; exact ⟨b, hb⟩
          obtain ⟨x, hx_mem, hxη⟩ := exists_lt_of_csInf_lt hne hη
          exact lt_of_lt_of_le hx_mem (hmono hxη.le)
        let ν := H₁.restrict (Ioc t₁ t₂)
        have hf_int : Integrable (fun η : ℝ ↦ -(∫ y, V η y ∂P)) ν := by
          refine (Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
            hmono.measurable.aestronglyMeasurable
            (M := |∫ y, V t₁ y ∂P| + |∫ y, V t₂ y ∂P|) ?_).neg
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
          have hlo := hmono hη.1.le
          have hhi := hmono hη.2
          rw [Real.norm_eq_abs, abs_le]
          constructor
          · linarith [neg_abs_le (∫ y, V t₁ y ∂P), abs_nonneg (∫ y, V t₂ y ∂P)]
          · linarith [le_abs_self (∫ y, V t₂ y ∂P), abs_nonneg (∫ y, V t₁ y ∂P)]
        have hf_nonpos : ∀ᵐ η ∂ν, -(∫ y, V η y ∂P) ≤ 0 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
          exact neg_nonpos.mpr (hgt_T η (lt_of_le_of_lt hle hη.1)).le
        have hν_pos : 0 < ν (Ioo t₁ t₂) := by
          dsimp only [ν]
          rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioc_self]
          exact hH₁ t₁ t₂ hlt
        have hneg_int := integral_lt_zero_of_nonpos_of_Ioo_os hf_int hf_nonpos hν_pos fun η hη ↦
          neg_lt_zero.mpr (hgt_T η (lt_of_le_of_lt hle hη.1))
        rw [integral_neg] at hneg_int
        linarith
      linarith

/-- Weighted empirical probability distribution `P_S^w` on `ℝ` supported on `{y_i : i ∈ S}` with
nonnegative weights `w_i` summing to a strictly positive total weight. -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedEmpMeasure {ι : Type*} (w y : ι → ℝ) (S : Finset ι) :
    Measure ℝ :=
  (ENNReal.ofReal (∑ i ∈ S, w i))⁻¹ • ∑ i ∈ S, ENNReal.ofReal (w i) • Measure.dirac (y i)

private lemma integrable_finset_sum_ofReal_dirac {ι : Type*} (S : Finset ι) (w y : ι → ℝ)
    (f : ℝ → ℝ) :
    Integrable f (∑ i ∈ S, ENNReal.ofReal (w i) • Measure.dirac (y i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((integrable_dirac (f := f) (a := y a) eNorm_lt_top).smul_measure
      ENNReal.ofReal_ne_top).add_measure ih

theorem isProbabilityMeasure_weightedEmpMeasure {ι : Type*} {w : ι → ℝ} (y : ι → ℝ)
    {S : Finset ι} (hw : ∀ i ∈ S, 0 ≤ w i) (hW : 0 < ∑ i ∈ S, w i) :
    IsProbabilityMeasure (weightedEmpMeasure w y S) := by
  classical
  have huniv : ∀ T : Finset ι,
      (∑ i ∈ T, ENNReal.ofReal (w i) • Measure.dirac (y i)) univ =
        ∑ i ∈ T, ENNReal.ofReal (w i) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, smul_apply,
        measure_univ, smul_eq_mul, mul_one, ih]
  refine ⟨?_⟩
  simp only [weightedEmpMeasure, smul_apply, smul_eq_mul, huniv S]
  rw [← ENNReal.ofReal_sum_of_nonneg hw]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hW).ne' ENNReal.ofReal_ne_top

theorem integral_weightedEmpMeasure {ι : Type*} {w : ι → ℝ} (y : ι → ℝ) {S : Finset ι}
    (hw : ∀ i ∈ S, 0 ≤ w i) (f : ℝ → ℝ) :
    (∫ r, f r ∂(weightedEmpMeasure w y S)) =
      (∑ i ∈ S, w i)⁻¹ * ∑ i ∈ S, w i * f (y i) := by
  classical
  have hsum : ∀ (T : Finset ι), (∀ i ∈ T, 0 ≤ w i) →
      (∫ r, f r ∂(∑ i ∈ T, ENNReal.ofReal (w i) • Measure.dirac (y i))) =
        ∑ i ∈ T, w i * f (y i) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have ha0 : 0 ≤ w a := hT a (Finset.mem_insert_self a s)
      have hs0 : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rw [integral_add_measure
        ((integrable_dirac (f := f) (a := y a) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
        (integrable_finset_sum_ofReal_dirac s w y f)]
      rw [integral_smul_measure, integral_dirac f (y a), ENNReal.toReal_ofReal ha0,
        smul_eq_mul, ih hs0]
  have hW_nonneg : 0 ≤ ∑ i ∈ S, w i := Finset.sum_nonneg hw
  rw [weightedEmpMeasure, integral_smul_measure, hsum S hw, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hW_nonneg, smul_eq_mul]

/-- Any `𝒫`-order-sensitive loss `L` is discretely order-sensitive (`isOrderSensitiveId`) on
every positively weighted subsample `(w, y, S)` whose empirical measure `weightedEmpMeasure`
lies in `𝒫`. -/
theorem isOrderSensitiveId_of_isOrderSensitive {ι : Type*} {Pcal : Set (Measure ℝ)}
    {V L : ℝ → ℝ → ℝ} {w y : ι → ℝ} {S : Finset ι}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hW : 0 < ∑ i ∈ S, w i)
    (hmem : weightedEmpMeasure w y S ∈ Pcal)
    (hL : IsOrderSensitive Pcal
      (fun P ↦ sSup {x : ℝ | ∫ r, V x r ∂P < 0})
      (fun P ↦ sInf {x : ℝ | 0 < ∫ r, V x r ∂P}) L) :
    isOrderSensitiveId V L w y S := by
  let P := weightedEmpMeasure w y S
  have hV_set_neg : {x : ℝ | ∫ r, V x r ∂P < 0} = {x : ℝ | ∑ i ∈ S, w i * V x (y i) < 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, P, integral_weightedEmpMeasure y hw]
    exact ⟨fun h ↦ neg_of_mul_neg_right h (inv_pos.mpr hW).le,
      fun h ↦ mul_neg_of_pos_of_neg (inv_pos.mpr hW) h⟩
  have hV_set_pos : {x : ℝ | 0 < ∫ r, V x r ∂P} = {x : ℝ | 0 < ∑ i ∈ S, w i * V x (y i)} := by
    ext x
    simp only [Set.mem_ofPred_eq, P, integral_weightedEmpMeasure y hw]
    exact mul_pos_iff_of_pos_left (inv_pos.mpr hW)
  intro t₁ t₂ hcase
  have hcase' :
      (t₂ < t₁ ∧ t₁ ≤ sSup {x : ℝ | ∫ r, V x r ∂P < 0}) ∨
        (sInf {x : ℝ | 0 < ∫ r, V x r ∂P} ≤ t₁ ∧ t₁ < t₂) := by
    simpa only [hV_set_neg, hV_set_pos, idFunctionalLower_def, idFunctionalUpper_def] using hcase
  have hlt := hL.2.2 P hmem t₁ t₂ hcase'
  rw [integral_weightedEmpMeasure y hw, integral_weightedEmpMeasure y hw] at hlt
  exact (mul_lt_mul_iff_of_pos_left (inv_pos.mpr hW)).mp hlt

end Papers.arxiv_2106_15369
