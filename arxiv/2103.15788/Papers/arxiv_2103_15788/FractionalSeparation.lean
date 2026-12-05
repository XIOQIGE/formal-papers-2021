module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kübra Tanınmış, Markus Sinnl, "A branch-and-cut algorithm for submodular interdiction games",
arXiv:2103.15788, https://arxiv.org/abs/2103.15788 (DOI: 10.1287/ijoc.2022.1196). Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2103_15788.Dominance
public import Papers.arxiv_2103_15788.Separation

import Mathlib.Tactic.Linarith

/-!
# Fractional, Lifted, and Alternative Separation Procedures

This module formalizes the heuristic fractional cut separation procedures (`S1`, `S2`, and `S3`),
the canonical initial-marginal-return ordering, and the incremental pair-selection procedures for
lifted and alternative submodular interdiction cuts from Section 4.3.1, Section 4.3.2, and
Section 4.4 of Tanınmış and Sinnl (arXiv:2103.15788):

* **Cut violations and marginal gains**: `basicCutViolation`, `basicCutViolationGain`,
  `improvedCutViolation`, and `improvedCutViolationGain`, with insertion and `Fin.snoc` identities
  (`basicCutViolation_insert`, `improvedCutViolation_snoc`), diminishing basic gains
  (`basicCutViolationGain_antitone`), and nonnegativity of improved gains on `[0, 1]^N`
  (`improvedCutViolationGain_nonneg`).
* **List orderings and initial-marginal-return order**: `listOrder` views duplicate-free lists
  as orderings `Fin O.length → N`; `marginalReturnEmptyOrder` sorts a finite set `S` in
  non-increasing order of `marginalReturn z · ∅` (`marginalReturnEmptyOrder_nodup`,
  `marginalReturnEmptyOrder_toFinset`, `marginalReturnEmptyOrder_pairwise`).
* **Fractional separation heuristics `S1` and `S2`**: `fracSepS1` runs `greedyFollowerList` on
  `availableSet x` and, in improved-cut mode, extends the ordering on `Finset.univ` to a maximal
  follower solution dominating the first-stage cut (`fracSepS1_stage2_dominates`). `fracSepS2`
  rounds a fractional leader vector `x` to a maximal leader-feasible binary vector
  `greedyRoundLeaderVec` (in the pseudocode of `S2`, the update line prints `x'_i ← 1` where
  `x'_{i'} ← 1` is intended for the chosen argmax item `i'`) and invokes `fracSepS1`. Both
  procedures yield valid basic and improved SICs (`fracSepS1_basicSIC_valid`,
  `fracSepS1_improvedSIC_valid`, `fracSepS2_basicSIC_valid`, `fracSepS2_improvedSIC_valid`).
* **Fractional separation heuristic `S3`**: `fracSepS3Loop` greedily appends feasible items with
  maximum nonnegative violation gain (`fracSepS3Basic`, `fracSepS3Improved`), establishing
  duplicate-freeness, knapsack feasibility, cut validity (`fracSepS3Basic_valid`,
  `fracSepS3Improved_valid`), non-decreasing cut violations, negative remaining gains at
  termination of `fracSepS3Basic`, and follower maximality of `fracSepS3Improved`.
* **Lifted and alternative pair-selection heuristics**: incremental folds `heuristicLiftPairs` and
  `heuristicAltPairs` selecting disjoint replacement pairs `(A, B)` with strictly positive
  cut-strengthening terms (`heuristicLiftPairs_strict_dominates`,
  `heuristicAltPairs_strict_dominates`), lifted-cut validity
  (`heuristicLiftPairs_valid_of_exchange`, `heuristicLiftPairs_valid`,
  `heuristicLiftPairs_special_valid`), alternative-cut validity (`heuristicAltPairs_valid`), and
  integer non-generation (`alternativeCutGain_nonpos_of_integer`,
  `heuristicAltPairs_eq_nil_of_integer`).

## Main declarations

* `Papers.arxiv_2103_15788.basicCutViolation`,
  `Papers.arxiv_2103_15788.basicCutViolationGain`,
  `Papers.arxiv_2103_15788.improvedCutViolation`,
  `Papers.arxiv_2103_15788.improvedCutViolationGain`: cut violations and gains.
* `Papers.arxiv_2103_15788.listOrder`,
  `Papers.arxiv_2103_15788.marginalReturnEmptyOrder`: list orderings and canonical
  `marginalReturn z · ∅`-descending ordering.
* `Papers.arxiv_2103_15788.fracSepS1`,
  `Papers.arxiv_2103_15788.fracSepS1_basicSIC_valid`,
  `Papers.arxiv_2103_15788.fracSepS1_improvedSIC_valid`,
  `Papers.arxiv_2103_15788.greedyRoundLeaderVec`,
  `Papers.arxiv_2103_15788.fracSepS2`,
  `Papers.arxiv_2103_15788.fracSepS2_basicSIC_valid`,
  `Papers.arxiv_2103_15788.fracSepS2_improvedSIC_valid`: fractional heuristics `S1` and `S2`
  and cut validity.
* `Papers.arxiv_2103_15788.fracSepS3Loop`,
  `Papers.arxiv_2103_15788.fracSepS3Basic`,
  `Papers.arxiv_2103_15788.fracSepS3Basic_valid`,
  `Papers.arxiv_2103_15788.fracSepS3Improved`,
  `Papers.arxiv_2103_15788.fracSepS3Improved_valid`: violation-gain heuristic `S3` and cut
  validity.
* `Papers.arxiv_2103_15788.alternativeCutGain_nonpos_of_integer`,
  `Papers.arxiv_2103_15788.heuristicLiftPairs`,
  `Papers.arxiv_2103_15788.heuristicLiftPairs_valid_of_exchange`,
  `Papers.arxiv_2103_15788.heuristicLiftPairs_valid`,
  `Papers.arxiv_2103_15788.heuristicLiftPairs_special_valid`,
  `Papers.arxiv_2103_15788.heuristicAltPairs`,
  `Papers.arxiv_2103_15788.heuristicAltPairs_valid`,
  `Papers.arxiv_2103_15788.heuristicAltPairs_eq_nil_of_integer`: lifted and alternative pair
  selection, cut validity, and integer non-generation.

## Source correspondence

Formalizes Section 4.3.1 (ordering by `ρ_i(∅)`), Section 4.3.2, and Section 4.4 of Tanınmış and
Sinnl (arXiv:2103.15788):

* `` (item ordering for improved cuts):
  `marginalReturnEmptyOrder`, `marginalReturnEmptyOrder_def`, `marginalReturnEmptyOrder_nodup`,
  `marginalReturnEmptyOrder_toFinset`, `marginalReturnEmptyOrder_pairwise`.
* ``: `basicCutViolation`, `basicCutViolationGain`,
  `basicCutViolation_insert`, `basicCutViolationGain_antitone`, `improvedCutViolation`,
  `improvedCutViolationGain`, `improvedCutViolation_snoc`, `improvedCutViolationGain_nonneg`.
* ``: `listOrder`, `image_univ_listOrder`, `injective_listOrder_of_nodup`,
  `fracSepS1`, `fracSepS1_nodup`, `fracSepS1_isKnapsackFeasible`,
  `fracSepS1_false_subset_availableSet`, `fracSepS1_true_isMaximalFollowerSolution`,
  `fracSepS1_stage2_dominates`, `fracSepS1_basicSIC_valid`, `fracSepS1_improvedSIC_valid`.
* ``: `leaderRoundCandidates`, `greedyRoundLeaderLoop`, `greedyRoundLeaderVec`,
  `isBinaryVec_greedyRoundLeaderVec`, `interdictedSet_subset_greedyRoundLeaderVec`,
  `isLeaderFeasible_greedyRoundLeaderVec`, `greedyRoundLeaderVec_maximal`,
  `greedyRoundLeaderLoop_step_optimal`, `fracSepS2`, `fracSepS2_nodup`,
  `fracSepS2_isKnapsackFeasible`, `fracSepS2_false_subset_availableSet`,
  `fracSepS2_true_isMaximalFollowerSolution`, `fracSepS2_stage2_dominates`,
  `fracSepS2_basicSIC_valid`, `fracSepS2_improvedSIC_valid`.
* ``: `fracSepS3Loop`, `fracSepS3Basic`, `fracSepS3Basic_nodup`,
  `fracSepS3Basic_isKnapsackFeasible`, `fracSepS3Basic_termination`,
  `fracSepS3Basic_violation_ge_empty`, `fracSepS3Basic_valid`, `fracSepS3Improved`,
  `fracSepS3Improved_nodup`, `fracSepS3Improved_isKnapsackFeasible`,
  `fracSepS3Improved_isMaximalFollowerSolution`, `fracSepS3Improved_violation_ge_zero`,
  `fracSepS3Improved_valid`.
* ``, ``, ``:
  `marginalReturnEmptyOrder`, `alternativeCutGain_nonpos_of_integer`, `pairFstVec`, `pairSndVec`,
  `heuristicPairStep`, `liftPairGain`, `heuristicLiftPairs`, `heuristicLiftPairs_spec`,
  `heuristicLiftPairs_strict_dominates`, `heuristicLiftPairs_valid_of_exchange`,
  `heuristicLiftPairs_valid`, `heuristicLiftPairs_special_valid`, `altPairGain`,
  `altPairCandidates`, `heuristicAltPairs`, `heuristicAltPairs_spec`,
  `heuristicAltPairs_strict_dominates`, `heuristicAltPairs_valid`,
  `heuristicAltPairs_eq_nil_of_integer`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_15788

/-! ### Cut violation formulas and marginal gains -/

section CutViolations

variable {N : Type*} [DecidableEq N]

/-- Violation `basicSICRhs z S x - w` of the basic SIC for `S` at node solution `(x, w)`. -/
def basicCutViolation (z : Finset N → ℝ) (S : Finset N) (x : N → ℝ) (w : ℝ) : ℝ :=
  basicSICRhs z S x - w

/-- Definitional formula for `basicCutViolation`. -/
theorem basicCutViolation_def (z : Finset N → ℝ) (S : Finset N) (x : N → ℝ) (w : ℝ) :
    basicCutViolation z S x w = basicSICRhs z S x - w := by rfl

@[simp] theorem basicCutViolation_empty (z : Finset N → ℝ) (x : N → ℝ) (w : ℝ) :
    basicCutViolation z ∅ x w = z ∅ - w := by simp [basicCutViolation_def]

/-- Marginal violation gain `marginalReturn z i S - marginalReturn z i ∅ * x i` for basic SICs. -/
def basicCutViolationGain (z : Finset N → ℝ) (S : Finset N) (x : N → ℝ) (i : N) : ℝ :=
  marginalReturn z i S - marginalReturn z i ∅ * x i

/-- Definitional formula for `basicCutViolationGain`. -/
theorem basicCutViolationGain_def (z : Finset N → ℝ) (S : Finset N) (x : N → ℝ) (i : N) :
    basicCutViolationGain z S x i = marginalReturn z i S - marginalReturn z i ∅ * x i := by rfl

/-- Adjoining `i ∉ S` changes `basicCutViolation` by `basicCutViolationGain z S x i`. -/
theorem basicCutViolation_insert (z : Finset N → ℝ) {S : Finset N} (x : N → ℝ) (w : ℝ) {i : N}
    (hi : i ∉ S) :
    basicCutViolation z (insert i S) x w =
      basicCutViolation z S x w + basicCutViolationGain z S x i := by
  rw [basicCutViolation_def, basicCutViolation_def, basicCutViolationGain_def,
    basicSICRhs_def, basicSICRhs_def, Finset.sum_insert hi, marginalReturn_def z i S]
  linarith

/-- For monotone submodular `z`, `basicCutViolationGain` is antitone in the set argument. -/
theorem basicCutViolationGain_antitone {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) (x : N → ℝ) (i : N) :
    Antitone (fun S ↦ basicCutViolationGain z S x i) := fun _ _ hST ↦ by
  dsimp only; rw [basicCutViolationGain_def, basicCutViolationGain_def]
  linarith [marginalReturn_le_of_subset_of_monotone hmono hsub hST i]

/-- Violation `improvedSICRhs z σ x - w` of the improved SIC for `σ` at node solution `(x, w)`. -/
def improvedCutViolation {T : ℕ} (z : Finset N → ℝ) (σ : Fin T → N) (x : N → ℝ) (w : ℝ) : ℝ :=
  improvedSICRhs z σ x - w

/-- Definitional formula for `improvedCutViolation`. -/
theorem improvedCutViolation_def {T : ℕ} (z : Finset N → ℝ) (σ : Fin T → N) (x : N → ℝ) (w : ℝ) :
    improvedCutViolation z σ x w = improvedSICRhs z σ x - w := by rfl

@[simp] theorem improvedCutViolation_zero (z : Finset N → ℝ) (σ : Fin 0 → N) (x : N → ℝ) (w : ℝ) :
    improvedCutViolation z σ x w = z ∅ - w := by
  simp [improvedCutViolation_def, improvedSICRhs_def]

/-- Marginal violation gain `marginalReturn z i S * (1 - x i)` for improved SICs. -/
def improvedCutViolationGain (z : Finset N → ℝ) (S : Finset N) (x : N → ℝ) (i : N) : ℝ :=
  marginalReturn z i S * (1 - x i)

/-- Definitional formula for `improvedCutViolationGain`. -/
theorem improvedCutViolationGain_def (z : Finset N → ℝ) (S : Finset N) (x : N → ℝ) (i : N) :
    improvedCutViolationGain z S x i = marginalReturn z i S * (1 - x i) := by rfl

/-- Appending `i` to `σ : Fin T → N` via `Fin.snoc` adds `improvedCutViolationGain` on the
image. -/
theorem improvedCutViolation_snoc {T : ℕ} (z : Finset N → ℝ) (σ : Fin T → N) (x : N → ℝ)
    (w : ℝ) (i : N) :
    improvedCutViolation z (Fin.snoc σ i) x w =
      improvedCutViolation z σ x w + improvedCutViolationGain z (Finset.univ.image σ) x i := by
  let σ' : Fin (T + 1) → N := Fin.snoc σ i
  change improvedCutViolation z σ' x w =
    improvedCutViolation z σ x w + improvedCutViolationGain z (Finset.univ.image σ) x i
  have himg : Finset.univ.image σ' = insert i (Finset.univ.image σ) := by
    ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    refine ⟨?_, fun h ↦ h.elim (fun hEq ↦ ⟨Fin.last T, by simp [σ', hEq]⟩)
      (fun ⟨s, hs⟩ ↦ ⟨s.castSucc, by simp [σ', hs]⟩)⟩
    rintro ⟨t, rfl⟩
    exact Fin.lastCases (Or.inl (by simp [σ'])) (fun s ↦ Or.inr ⟨s, by simp [σ']⟩) t
  have hpref_cast : ∀ s : Fin T, orderedPrefix σ' s.castSucc = orderedPrefix σ s := by
    intro s; ext a; simp only [mem_orderedPrefix_iff]
    refine ⟨fun ⟨r, hrs, hr⟩ ↦ ?_, fun ⟨r', hr's, hr'⟩ ↦
      ⟨r'.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hr's, by simp [σ', hr']⟩⟩
    let r' : Fin T := ⟨r.val, lt_trans hrs s.isLt⟩
    have hrEq : r = r'.castSucc := Fin.ext rfl
    exact ⟨r', hrs, by simpa [σ', hrEq] using hr⟩
  have hpref_last : orderedPrefix σ' (Fin.last T) = Finset.univ.image σ := by
    ext a; simp only [mem_orderedPrefix_iff, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨r, hr, hEq⟩ ↦ ?_, fun ⟨r', hr'⟩ ↦
      ⟨r'.castSucc, Fin.castSucc_lt_last r', by simp [σ', hr']⟩⟩
    let r' : Fin T := ⟨r.val, hr⟩
    have hrEq : r = r'.castSucc := Fin.ext rfl
    exact ⟨r', by simpa [σ', hrEq] using hEq⟩
  rw [improvedCutViolation_def, improvedCutViolation_def, improvedCutViolationGain_def,
    improvedSICRhs_def, improvedSICRhs_def, himg, Fin.sum_univ_castSucc]
  have hsum : ∑ s : Fin T, marginalReturn z (σ' s.castSucc) (orderedPrefix σ' s.castSucc) *
      x (σ' s.castSucc) = ∑ s : Fin T, marginalReturn z (σ s) (orderedPrefix σ s) * x (σ s) :=
    Finset.sum_congr rfl fun s _ ↦ by simp [σ', hpref_cast]
  have hlast : σ' (Fin.last T) = i := by simp [σ']
  rw [hsum, hlast, hpref_last, marginalReturn_def z i (Finset.univ.image σ)]; linarith

/-- For monotone `z` and unit-box `x`, `improvedCutViolationGain z S x i` is nonnegative. -/
theorem improvedCutViolationGain_nonneg {z : Finset N → ℝ} (hmono : Monotone z) (S : Finset N)
    {x : N → ℝ} (hx : IsUnitBoxVec x) (i : N) :
    0 ≤ improvedCutViolationGain z S x i := by
  rw [improvedCutViolationGain_def]
  exact mul_nonneg (hmono.marginalReturn_nonneg i S) (IsUnitBoxVec.sub_nonneg hx i)

end CutViolations

/-! ### List orderings and fractional separation heuristics `S1` and `S2` -/

section ListOrder

variable {N : Type*}

/-- Views a list `O : List N` as an indexed sequence `Fin O.length → N`. -/
def listOrder (O : List N) : Fin O.length → N := fun t ↦ O[t.val]

/-- Definitional formula for `listOrder`. -/
theorem listOrder_def (O : List N) : listOrder O = fun t ↦ O[t.val] := by rfl

@[simp] theorem listOrder_apply (O : List N) (t : Fin O.length) :
    listOrder O t = O[t.val] := by rfl

/-- The image of `Finset.univ` under `listOrder O` equals `O.toFinset`. -/
@[simp] theorem image_univ_listOrder [DecidableEq N] (O : List N) :
    Finset.univ.image (listOrder O) = O.toFinset := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, listOrder_apply, List.mem_toFinset,
    List.mem_iff_getElem]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.val, t.isLt, ht⟩, fun ⟨n, hn, hEq⟩ ↦ ⟨⟨n, hn⟩, hEq⟩⟩

/-- If `O` has no duplicate elements, `listOrder O` is injective. -/
theorem injective_listOrder_of_nodup {O : List N} (hO : O.Nodup) :
    Function.Injective (listOrder O) := fun _ _ hEq ↦
  Fin.ext (hO.getElem_inj_iff.mp (by simpa [listOrder_apply] using hEq))

private lemma toFinset_append_singleton [DecidableEq N] (L : List N) (a : N) :
    (L ++ [a]).toFinset = insert a L.toFinset := by ext j; simp

private lemma improvedSICRhs_listOrder_le_of_isPrefix [DecidableEq N] {L₁ L₂ : List N}
    (hpref : L₁ <+: L₂) {z : Finset N → ℝ} (hmono : Monotone z) {y : N → ℝ} (hy : ∀ i, y i ≤ 1) :
    improvedSICRhs z (listOrder L₁) y ≤ improvedSICRhs z (listOrder L₂) y := by
  obtain ⟨tail, rfl⟩ := hpref
  have hm : L₁.length ≤ (L₁ ++ tail).length := by simp
  have hEq : listOrder L₁ = fun t : Fin L₁.length ↦ listOrder (L₁ ++ tail) (Fin.castLE hm t) := by
    ext t; simp [List.getElem_append_left t.isLt]
  rw [hEq]; exact improvedSIC_prefix_dominates hm hmono (listOrder (L₁ ++ tail)) hy

private lemma improvedCutViolation_listOrder_append [DecidableEq N] (z : Finset N → ℝ)
    (L : List N) (a : N) (x : N → ℝ) (w : ℝ) :
    improvedCutViolation z (listOrder (L ++ [a])) x w =
      improvedCutViolation z (listOrder L) x w + improvedCutViolationGain z L.toFinset x a := by
  have hlen : (L ++ [a]).length = L.length + 1 := by simp
  let σ₂ : Fin (L.length + 1) → N := Fin.snoc (listOrder L) a
  have hcongr : ∀ {T₁ T₂ : ℕ} (hT : T₁ = T₂) (f₁ : Fin T₁ → N) (f₂ : Fin T₂ → N),
      (∀ t : Fin T₁, f₁ t = f₂ (Fin.cast hT t)) →
      improvedCutViolation z f₁ x w = improvedCutViolation z f₂ x w := by
    intro T₁ T₂ hT f₁ f₂ hf; subst hT
    have hEq : f₁ = f₂ := funext fun t ↦ by simpa using hf t
    rw [hEq]
  have hcast : improvedCutViolation z (listOrder (L ++ [a])) x w =
      improvedCutViolation z σ₂ x w := by
    symm; refine hcongr hlen.symm σ₂ (listOrder (L ++ [a])) fun t' ↦ ?_
    exact Fin.lastCases (by simp [σ₂]) (fun s ↦ by simp [σ₂, List.getElem_append_left s.isLt]) t'
  rw [hcast, improvedCutViolation_snoc, image_univ_listOrder]

end ListOrder

section MarginalReturnOrder

variable {N : Type*} [DecidableEq N]

/-- Canonical ordering of a finite set `S` in non-increasing order of initial marginal return
`marginalReturn z i ∅`. -/
noncomputable def marginalReturnEmptyOrder (z : Finset N → ℝ) (S : Finset N) : List N :=
  S.toList.mergeSort
    (fun i j ↦ @decide (marginalReturn z j ∅ ≤ marginalReturn z i ∅) (Classical.propDecidable _))

/-- Definitional formula for `marginalReturnEmptyOrder`. -/
theorem marginalReturnEmptyOrder_def (z : Finset N → ℝ) (S : Finset N) :
    marginalReturnEmptyOrder z S =
      S.toList.mergeSort
        (fun i j ↦
          @decide (marginalReturn z j ∅ ≤ marginalReturn z i ∅) (Classical.propDecidable _)) := by
  rfl

/-- `marginalReturnEmptyOrder z S` is duplicate-free. -/
theorem marginalReturnEmptyOrder_nodup (z : Finset N → ℝ) (S : Finset N) :
    (marginalReturnEmptyOrder z S).Nodup := by
  rw [marginalReturnEmptyOrder_def, List.nodup_mergeSort]
  exact Finset.nodup_toList S

/-- The set of elements in `marginalReturnEmptyOrder z S` equals `S`. -/
@[simp] theorem marginalReturnEmptyOrder_toFinset (z : Finset N → ℝ) (S : Finset N) :
    (marginalReturnEmptyOrder z S).toFinset = S := by
  rw [marginalReturnEmptyOrder_def]
  ext i
  rw [List.mem_toFinset, (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]

/-- `marginalReturnEmptyOrder z S` is sorted in non-increasing order of
`marginalReturn z · ∅`. -/
theorem marginalReturnEmptyOrder_pairwise (z : Finset N → ℝ) (S : Finset N) :
    (marginalReturnEmptyOrder z S).Pairwise
      (fun i j ↦ marginalReturn z j ∅ ≤ marginalReturn z i ∅) := by
  let le : N → N → Bool :=
    fun i j ↦ @decide (marginalReturn z j ∅ ≤ marginalReturn z i ∅) (Classical.propDecidable _)
  have htrans : ∀ a b c : N, le a b = true → le b c = true → le a c = true := by
    intro a b c hab hbc
    simp only [le, decide_eq_true_eq] at hab hbc ⊢
    exact hbc.trans hab
  have htotal : ∀ a b : N, (le a b || le b a) = true := by
    intro a b
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total (marginalReturn z b ∅) (marginalReturn z a ∅)
  simpa only [marginalReturnEmptyOrder_def, le, decide_eq_true_eq] using
    List.pairwise_mergeSort htrans htotal S.toList

end MarginalReturnOrder

section HeuristicS1

variable {ι N : Type*} [Fintype N] [DecidableEq N]

/-- Fractional separation heuristic `S1`: runs `greedyFollowerList` on `availableSet x`, and when
`improved = true`, extends the ordering to a maximal follower solution on `Finset.univ`. -/
noncomputable def fracSepS1 (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ)
    (improved : Bool) : List N :=
  let O₁ := greedyFollowerList z c Q (availableSet x)
  if improved then
    greedyFollowerLoop z c Q Finset.univ (Finset.univ \ O₁.toFinset).card O₁
  else O₁

/-- Definitional formula for `fracSepS1`. -/
theorem fracSepS1_def (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ)
    (improved : Bool) :
    fracSepS1 z c Q x improved =
      let O₁ := greedyFollowerList z c Q (availableSet x)
      if improved then greedyFollowerLoop z c Q Finset.univ (Finset.univ \ O₁.toFinset).card O₁
      else O₁ := by rfl

@[simp] theorem fracSepS1_false (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ) :
    fracSepS1 z c Q x false = greedyFollowerList z c Q (availableSet x) := by rfl

/-- Evaluation of `fracSepS1` in the `improved = true` mode. -/
theorem fracSepS1_true (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ) :
    fracSepS1 z c Q x true =
      let O₁ := greedyFollowerList z c Q (availableSet x)
      greedyFollowerLoop z c Q Finset.univ (Finset.univ \ O₁.toFinset).card O₁ := by rfl

/-- `fracSepS1` produces a duplicate-free ordering in both cut modes. -/
theorem fracSepS1_nodup (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ)
    (improved : Bool) : (fracSepS1 z c Q x improved).Nodup := by
  cases improved
  · exact greedyFollowerList_nodup z c Q (availableSet x)
  · exact greedyFollowerLoop_nodup z c Q Finset.univ _ _
      (greedyFollowerList_nodup z c Q (availableSet x))

/-- Under nonnegative knapsack capacities, `fracSepS1` returns a knapsack-feasible set. -/
theorem fracSepS1_isKnapsackFeasible (z : Finset N → ℝ) {c : ι → N → ℝ} {Q : ι → ℝ}
    (hQ : ∀ l, 0 ≤ Q l) (x : N → ℝ) (improved : Bool) :
    IsKnapsackFeasible c Q (fracSepS1 z c Q x improved).toFinset := by
  cases improved
  · exact greedyFollowerList_isKnapsackFeasible z hQ (availableSet x)
  · exact greedyFollowerLoop_isKnapsackFeasible z c Q Finset.univ _ _
      (greedyFollowerList_isKnapsackFeasible z hQ (availableSet x))

/-- In basic-cut mode (`improved = false`), `fracSepS1` selects only items in `availableSet x`. -/
theorem fracSepS1_false_subset_availableSet (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (x : N → ℝ) : (fracSepS1 z c Q x false).toFinset ⊆ availableSet x :=
  greedyFollowerList_subset z c Q (availableSet x)

/-- Under nonnegative knapsack weights and capacities, `fracSepS1` in improved-cut mode returns a
maximal follower solution. -/
theorem fracSepS1_true_isMaximalFollowerSolution (z : Finset N → ℝ) {c : ι → N → ℝ} {Q : ι → ℝ}
    (hc : ∀ l i, 0 ≤ c l i) (hQ : ∀ l, 0 ≤ Q l) (x : N → ℝ) :
    IsMaximalFollowerSolution c Q (fracSepS1 z c Q x true).toFinset := by
  rw [isMaximalFollowerSolution_iff_not_ssubset]
  refine ⟨fracSepS1_isKnapsackFeasible z hQ x true, fun S' hS' hss ↦ ?_⟩
  obtain ⟨i, hiS', hiS⟩ := Finset.exists_of_ssubset hss
  have hins := hS'.of_subset hc (Finset.insert_subset hiS' hss.subset)
  have hempty : greedyCandidates c Q Finset.univ (fracSepS1 z c Q x true).toFinset = ∅ := by
    rw [fracSepS1_true]; exact greedyFollowerLoop_candidates_empty z c Q Finset.univ _ _ le_rfl
  have hmem := mem_greedyCandidates_iff.mpr ⟨Finset.mem_univ i, hiS, hins⟩
  rw [hempty] at hmem; exact Finset.notMem_empty i hmem

/-- Extending the ordering in the second stage of `fracSepS1` dominates the first-stage improved
cut on `{y | y ≤ 1}`. -/
theorem fracSepS1_stage2_dominates {z : Finset N → ℝ} (hmono : Monotone z) (c : ι → N → ℝ)
    (Q : ι → ℝ) (x : N → ℝ) {y : N → ℝ} (hy : ∀ i, y i ≤ 1) :
    improvedSICRhs z (listOrder (fracSepS1 z c Q x false)) y ≤
      improvedSICRhs z (listOrder (fracSepS1 z c Q x true)) y :=
  improvedSICRhs_listOrder_le_of_isPrefix (by
    rw [fracSepS1_false, fracSepS1_true]; exact greedyFollowerLoop_isPrefix z c Q Finset.univ _ _)
    hmono hy

/-- Every basic SIC produced by `fracSepS1` under nonnegative knapsack capacities is valid for
every single-level feasible solution `(w, y)`. -/
theorem fracSepS1_basicSIC_valid {M : Type*} {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ} {b : M → ℝ}
    (hc : ∀ l i, 0 ≤ c l i) (hQ : ∀ l, 0 ≤ Q l) (x : N → ℝ) (improved : Bool)
    {w : ℝ} {y : N → ℝ} (hfeas : IsSingleLevelFeasible z c Q A b w y) :
    basicSICRhs z (fracSepS1 z c Q x improved).toFinset y ≤ w :=
  basicSIC_valid hmono hsub hc (fracSepS1_isKnapsackFeasible z hQ x improved) hfeas

/-- Every improved SIC produced by `fracSepS1` under nonnegative knapsack capacities is valid for
every single-level feasible solution `(w, y)`. -/
theorem fracSepS1_improvedSIC_valid {M : Type*} {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ} {b : M → ℝ}
    (hc : ∀ l i, 0 ≤ c l i) (hQ : ∀ l, 0 ≤ Q l) (x : N → ℝ) (improved : Bool)
    {w : ℝ} {y : N → ℝ} (hfeas : IsSingleLevelFeasible z c Q A b w y) :
    improvedSICRhs z (listOrder (fracSepS1 z c Q x improved)) y ≤ w :=
  improvedSIC_valid hmono hsub hc
    (by rw [image_univ_listOrder]; exact fracSepS1_isKnapsackFeasible z hQ x improved) hfeas

end HeuristicS1

section HeuristicS2

variable {ι M N : Type*} [Fintype N] [DecidableEq N]

/-- Candidate items `i ∈ Finset.univ \ D` that can be rounded to `1` on top of `D` while keeping
`A *ᵥ x' ≤ b`. -/
noncomputable def leaderRoundCandidates (A : Matrix M N ℝ) (b : M → ℝ) (D : Finset N) :
    Finset N :=
  @Finset.filter N (fun i ↦ A.mulVec (fun j ↦ if j ∈ insert i D then (1 : ℝ) else 0) ≤ b)
    (Classical.decPred _) (Finset.univ \ D)

/-- Definitional formula for `leaderRoundCandidates`. -/
theorem leaderRoundCandidates_def (A : Matrix M N ℝ) (b : M → ℝ) (D : Finset N) :
    leaderRoundCandidates A b D =
      @Finset.filter N (fun i ↦ A.mulVec (fun j ↦ if j ∈ insert i D then (1 : ℝ) else 0) ≤ b)
        (Classical.decPred _) (Finset.univ \ D) := by rfl

@[simp] theorem mem_leaderRoundCandidates_iff {A : Matrix M N ℝ} {b : M → ℝ} {D : Finset N}
    {i : N} :
    i ∈ leaderRoundCandidates A b D ↔
      i ∉ D ∧ A.mulVec (fun j ↦ if j ∈ insert i D then (1 : ℝ) else 0) ≤ b := by
  simp [leaderRoundCandidates_def]

/-- Fueled greedy leader-rounding loop for heuristic `S2`: repeatedly picks an unrounded candidate
`i' ∈ leaderRoundCandidates A b D` maximizing `x i'` and inserts `i'` into `D`. -/
noncomputable def greedyRoundLeaderLoop (A : Matrix M N ℝ) (b : M → ℝ) (x : N → ℝ) :
    ℕ → Finset N → Finset N
  | 0, D => D
  | fuel + 1, D =>
    let cand := leaderRoundCandidates A b D
    if h : cand.Nonempty then
      greedyRoundLeaderLoop A b x fuel (insert (Classical.choose (cand.exists_max_image x h)) D)
    else D

@[simp] theorem greedyRoundLeaderLoop_zero (A : Matrix M N ℝ) (b : M → ℝ) (x : N → ℝ)
    (D : Finset N) : greedyRoundLeaderLoop A b x 0 D = D := by rfl

/-- One-step recursion equation for `greedyRoundLeaderLoop`. -/
theorem greedyRoundLeaderLoop_succ (A : Matrix M N ℝ) (b : M → ℝ) (x : N → ℝ) (fuel : ℕ)
    (D : Finset N) :
    greedyRoundLeaderLoop A b x (fuel + 1) D =
      if h : (leaderRoundCandidates A b D).Nonempty then
        greedyRoundLeaderLoop A b x fuel
          (insert (Classical.choose ((leaderRoundCandidates A b D).exists_max_image x h)) D)
      else D := by rfl

/-- One-step greedy optimality of `greedyRoundLeaderLoop`: whenever `leaderRoundCandidates A b D`
is nonempty, the selected item `i'` maximizes `x` over all feasible rounding candidates. -/
theorem greedyRoundLeaderLoop_step_optimal (A : Matrix M N ℝ) (b : M → ℝ) (x : N → ℝ)
    (fuel : ℕ) (D : Finset N) (h : (leaderRoundCandidates A b D).Nonempty) :
    ∃ i' ∈ leaderRoundCandidates A b D,
      greedyRoundLeaderLoop A b x (fuel + 1) D =
        greedyRoundLeaderLoop A b x fuel (insert i' D) ∧
      ∀ j ∈ leaderRoundCandidates A b D, x j ≤ x i' := by
  have hspec := Classical.choose_spec ((leaderRoundCandidates A b D).exists_max_image x h)
  exact ⟨_, hspec.1, by rw [greedyRoundLeaderLoop_succ, dite_eq_left_of_eq_true (eq_true h)],
    hspec.2⟩

private lemma greedyRoundLeaderLoop_inv (A : Matrix M N ℝ) (b : M → ℝ) (x : N → ℝ)
    {P : Finset N → Prop}
    (hstep : ∀ D i', i' ∈ leaderRoundCandidates A b D → P D → P (insert i' D)) :
    ∀ (fuel : ℕ) (D : Finset N), P D → P (greedyRoundLeaderLoop A b x fuel D)
  | 0, _, hD => hD
  | fuel + 1, D, hD => by
    rw [greedyRoundLeaderLoop_succ]; split_ifs with h
    · have hspec := Classical.choose_spec ((leaderRoundCandidates A b D).exists_max_image x h)
      exact greedyRoundLeaderLoop_inv A b x hstep fuel _ (hstep D _ hspec.1 hD)
    · exact hD

private lemma greedyRoundLeaderLoop_candidates_empty (A : Matrix M N ℝ) (b : M → ℝ) (x : N → ℝ) :
    ∀ (fuel : ℕ) (D : Finset N), (Finset.univ \ D).card ≤ fuel →
      leaderRoundCandidates A b (greedyRoundLeaderLoop A b x fuel D) = ∅
  | 0, D, hcard => by
    have hempty : Finset.univ \ D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    rw [greedyRoundLeaderLoop_zero]; ext i
    simp only [mem_leaderRoundCandidates_iff, Finset.notMem_empty, iff_false]
    exact fun ⟨hiD, _⟩ ↦
      Finset.notMem_empty i (hempty ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiD⟩)
  | fuel + 1, D, hcard => by
    rw [greedyRoundLeaderLoop_succ]; split_ifs with h
    · obtain ⟨i', hi', hEq, _⟩ := greedyRoundLeaderLoop_step_optimal A b x fuel D h
      rw [greedyRoundLeaderLoop_succ, dite_eq_left_of_eq_true (eq_true h)] at hEq; rw [hEq]
      refine greedyRoundLeaderLoop_candidates_empty A b x fuel (insert i' D) ?_
      have hiMem : i' ∈ Finset.univ \ D :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ i', (mem_leaderRoundCandidates_iff.mp hi').1⟩
      have hsdiff : Finset.univ \ insert i' D = (Finset.univ \ D).erase i' := by
        ext j; simp [Finset.mem_erase, not_or]
      rw [hsdiff, Finset.card_erase_of_mem hiMem]; omega
    · exact Finset.not_nonempty_iff_eq_empty.mp h

/-- Binary leader vector `x'` constructed by the greedy leader-rounding phase of
heuristic `S2`. -/
noncomputable def greedyRoundLeaderVec (A : Matrix M N ℝ) (b : M → ℝ) (x : N → ℝ) : N → ℝ :=
  let D := greedyRoundLeaderLoop A b x (Fintype.card N) (interdictedSet x)
  fun j ↦ if j ∈ D then (1 : ℝ) else 0

/-- Definitional formula for `greedyRoundLeaderVec`. -/
theorem greedyRoundLeaderVec_def (A : Matrix M N ℝ) (b : M → ℝ) (x : N → ℝ) :
    greedyRoundLeaderVec A b x =
      let D := greedyRoundLeaderLoop A b x (Fintype.card N) (interdictedSet x)
      fun j ↦ if j ∈ D then (1 : ℝ) else 0 := by rfl

/-- `greedyRoundLeaderVec A b x` is a `{0, 1}`-valued vector. -/
theorem isBinaryVec_greedyRoundLeaderVec (A : Matrix M N ℝ) (b : M → ℝ) (x : N → ℝ) :
    IsBinaryVec (greedyRoundLeaderVec A b x) := by
  rw [greedyRoundLeaderVec_def]; exact isBinaryVec_indicator _

/-- Every item with `x i = 1` remains interdicted after greedy leader rounding. -/
theorem interdictedSet_subset_greedyRoundLeaderVec (A : Matrix M N ℝ) (b : M → ℝ) (x : N → ℝ) :
    interdictedSet x ⊆ interdictedSet (greedyRoundLeaderVec A b x) := by
  rw [greedyRoundLeaderVec_def, interdictedSet_indicator]
  exact greedyRoundLeaderLoop_inv A b x
    (fun D i' _ hsub ↦ hsub.trans (Finset.subset_insert i' D))
    (Fintype.card N) (interdictedSet x) (Finset.Subset.refl _)

/-- Whenever the `{x_j = 1}` indicator is leader-feasible, `greedyRoundLeaderVec A b x` is
leader-feasible. -/
theorem isLeaderFeasible_greedyRoundLeaderVec {A : Matrix M N ℝ} {b : M → ℝ} {x : N → ℝ}
    (hx : IsLeaderFeasible A b (fun j ↦ if j ∈ interdictedSet x then (1 : ℝ) else 0)) :
    IsLeaderFeasible A b (greedyRoundLeaderVec A b x) :=
  isLeaderFeasible_iff.mpr ⟨isBinaryVec_greedyRoundLeaderVec A b x, by
    rw [greedyRoundLeaderVec_def]
    exact greedyRoundLeaderLoop_inv A b x
      (P := fun D ↦ A.mulVec (fun j ↦ if j ∈ D then (1 : ℝ) else 0) ≤ b)
      (fun _ _ hi' _ ↦ (mem_leaderRoundCandidates_iff.mp hi').2)
      (Fintype.card N) (interdictedSet x) hx.mulVec_le⟩

/-- Maximality of `greedyRoundLeaderVec`: no remaining item `i` with
`greedyRoundLeaderVec A b x i = 0` can be set to `1` while keeping `A *ᵥ x' ≤ b`. -/
theorem greedyRoundLeaderVec_maximal (A : Matrix M N ℝ) (b : M → ℝ) (x : N → ℝ) {i : N}
    (hi : greedyRoundLeaderVec A b x i = 0) :
    ¬ A.mulVec (Function.update (greedyRoundLeaderVec A b x) i 1) ≤ b := by
  intro hle
  let D := greedyRoundLeaderLoop A b x (Fintype.card N) (interdictedSet x)
  have hiD : i ∉ D := fun hmem ↦ by
    rw [greedyRoundLeaderVec_def] at hi; simp only [D, hmem, ↓reduceIte, one_ne_zero] at hi
  have hupd : Function.update (greedyRoundLeaderVec A b x) i 1 =
      fun j ↦ if j ∈ insert i D then (1 : ℝ) else 0 := by
    ext j; by_cases hji : j = i
    · subst hji; simp
    · simp [greedyRoundLeaderVec_def, D, hji]
  rw [hupd] at hle
  have hempty := greedyRoundLeaderLoop_candidates_empty A b x (Fintype.card N) (interdictedSet x)
    (Finset.card_le_univ _)
  have hmem : i ∈ leaderRoundCandidates A b D := mem_leaderRoundCandidates_iff.mpr ⟨hiD, hle⟩
  rw [hempty] at hmem; exact Finset.notMem_empty i hmem

/-- Fractional separation heuristic `S2`: applies `fracSepS1` to `greedyRoundLeaderVec A b x`. -/
noncomputable def fracSepS2 (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (A : Matrix M N ℝ) (b : M → ℝ) (x : N → ℝ) (improved : Bool) : List N :=
  fracSepS1 z c Q (greedyRoundLeaderVec A b x) improved

/-- Definitional formula for `fracSepS2`. -/
theorem fracSepS2_def (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (A : Matrix M N ℝ)
    (b : M → ℝ) (x : N → ℝ) (improved : Bool) :
    fracSepS2 z c Q A b x improved =
      fracSepS1 z c Q (greedyRoundLeaderVec A b x) improved := by rfl

@[simp] theorem fracSepS2_false (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (A : Matrix M N ℝ) (b : M → ℝ) (x : N → ℝ) :
    fracSepS2 z c Q A b x false =
      greedyFollowerList z c Q (availableSet (greedyRoundLeaderVec A b x)) := by rfl

/-- Evaluation of `fracSepS2` in the `improved = true` mode. -/
theorem fracSepS2_true (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (A : Matrix M N ℝ)
    (b : M → ℝ) (x : N → ℝ) :
    fracSepS2 z c Q A b x true = fracSepS1 z c Q (greedyRoundLeaderVec A b x) true := by rfl

/-- `fracSepS2` produces a duplicate-free ordering in both cut modes. -/
theorem fracSepS2_nodup (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (A : Matrix M N ℝ)
    (b : M → ℝ) (x : N → ℝ) (improved : Bool) : (fracSepS2 z c Q A b x improved).Nodup :=
  fracSepS1_nodup z c Q (greedyRoundLeaderVec A b x) improved

/-- Under nonnegative knapsack capacities, `fracSepS2` returns a knapsack-feasible set. -/
theorem fracSepS2_isKnapsackFeasible (z : Finset N → ℝ) {c : ι → N → ℝ} {Q : ι → ℝ}
    (hQ : ∀ l, 0 ≤ Q l) (A : Matrix M N ℝ) (b : M → ℝ) (x : N → ℝ) (improved : Bool) :
    IsKnapsackFeasible c Q (fracSepS2 z c Q A b x improved).toFinset :=
  fracSepS1_isKnapsackFeasible z hQ (greedyRoundLeaderVec A b x) improved

/-- In basic-cut mode (`improved = false`), `fracSepS2` selects only items unrounded by
`greedyRoundLeaderVec A b x`. -/
theorem fracSepS2_false_subset_availableSet (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (A : Matrix M N ℝ) (b : M → ℝ) (x : N → ℝ) :
    (fracSepS2 z c Q A b x false).toFinset ⊆ availableSet (greedyRoundLeaderVec A b x) :=
  fracSepS1_false_subset_availableSet z c Q (greedyRoundLeaderVec A b x)

/-- Under nonnegative knapsack weights and capacities, `fracSepS2` in improved-cut mode returns a
maximal follower solution. -/
theorem fracSepS2_true_isMaximalFollowerSolution (z : Finset N → ℝ) {c : ι → N → ℝ} {Q : ι → ℝ}
    (hc : ∀ l i, 0 ≤ c l i) (hQ : ∀ l, 0 ≤ Q l) (A : Matrix M N ℝ) (b : M → ℝ) (x : N → ℝ) :
    IsMaximalFollowerSolution c Q (fracSepS2 z c Q A b x true).toFinset :=
  fracSepS1_true_isMaximalFollowerSolution z hc hQ (greedyRoundLeaderVec A b x)

/-- Extending the ordering in the second stage of `fracSepS2` dominates the first-stage improved
cut on `{y | y ≤ 1}`. -/
theorem fracSepS2_stage2_dominates {z : Finset N → ℝ} (hmono : Monotone z) (c : ι → N → ℝ)
    (Q : ι → ℝ) (A : Matrix M N ℝ) (b : M → ℝ) (x : N → ℝ) {y : N → ℝ} (hy : ∀ i, y i ≤ 1) :
    improvedSICRhs z (listOrder (fracSepS2 z c Q A b x false)) y ≤
      improvedSICRhs z (listOrder (fracSepS2 z c Q A b x true)) y :=
  fracSepS1_stage2_dominates hmono c Q (greedyRoundLeaderVec A b x) hy

/-- Every basic SIC produced by `fracSepS2` under nonnegative knapsack capacities is valid for
every single-level feasible solution `(w, y)`. -/
theorem fracSepS2_basicSIC_valid {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ} {b : M → ℝ}
    (hc : ∀ l i, 0 ≤ c l i) (hQ : ∀ l, 0 ≤ Q l) (x : N → ℝ) (improved : Bool)
    {w : ℝ} {y : N → ℝ} (hfeas : IsSingleLevelFeasible z c Q A b w y) :
    basicSICRhs z (fracSepS2 z c Q A b x improved).toFinset y ≤ w :=
  basicSIC_valid hmono hsub hc (fracSepS2_isKnapsackFeasible z hQ A b x improved) hfeas

/-- Every improved SIC produced by `fracSepS2` under nonnegative knapsack capacities is valid for
every single-level feasible solution `(w, y)`. -/
theorem fracSepS2_improvedSIC_valid {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ} {b : M → ℝ}
    (hc : ∀ l i, 0 ≤ c l i) (hQ : ∀ l, 0 ≤ Q l) (x : N → ℝ) (improved : Bool)
    {w : ℝ} {y : N → ℝ} (hfeas : IsSingleLevelFeasible z c Q A b w y) :
    improvedSICRhs z (listOrder (fracSepS2 z c Q A b x improved)) y ≤ w :=
  improvedSIC_valid hmono hsub hc
    (by rw [image_univ_listOrder]; exact fracSepS2_isKnapsackFeasible z hQ A b x improved) hfeas

end HeuristicS2

/-! ### Fractional separation heuristic `S3` -/

section HeuristicS3

variable {ι N : Type*} [Fintype N] [DecidableEq N]

/-- Generic fueled violation-gain greedy loop for heuristic `S3`: picks a feasible extension
`i* ∈ greedyCandidates c Q Finset.univ L.toFinset` maximizing `gain L.toFinset i`, and appends
`i*` if `0 ≤ gain L.toFinset i*`, terminating otherwise. -/
noncomputable def fracSepS3Loop (gain : Finset N → N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) :
    ℕ → List N → List N
  | 0, L => L
  | fuel + 1, L =>
    let cand := greedyCandidates c Q Finset.univ L.toFinset
    if h : cand.Nonempty then
      let iStar := Classical.choose (cand.exists_max_image (gain L.toFinset) h)
      if 0 ≤ gain L.toFinset iStar then fracSepS3Loop gain c Q fuel (L ++ [iStar]) else L
    else L

@[simp] theorem fracSepS3Loop_zero (gain : Finset N → N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (L : List N) : fracSepS3Loop gain c Q 0 L = L := by rfl

/-- One-step recursion equation for `fracSepS3Loop`. -/
theorem fracSepS3Loop_succ (gain : Finset N → N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (fuel : ℕ)
    (L : List N) :
    fracSepS3Loop gain c Q (fuel + 1) L =
      if h : (greedyCandidates c Q Finset.univ L.toFinset).Nonempty then
        let iStar := Classical.choose
          ((greedyCandidates c Q Finset.univ L.toFinset).exists_max_image (gain L.toFinset) h)
        if 0 ≤ gain L.toFinset iStar then fracSepS3Loop gain c Q fuel (L ++ [iStar]) else L
      else L := by rfl

private lemma fracSepS3Loop_step (gain : Finset N → N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (fuel : ℕ) (L : List N) :
    (fracSepS3Loop gain c Q (fuel + 1) L = L ∧
      ∀ i ∈ greedyCandidates c Q Finset.univ L.toFinset, gain L.toFinset i < 0) ∨
    ∃ iStar ∈ greedyCandidates c Q Finset.univ L.toFinset,
      0 ≤ gain L.toFinset iStar ∧
      fracSepS3Loop gain c Q (fuel + 1) L = fracSepS3Loop gain c Q fuel (L ++ [iStar]) := by
  rw [fracSepS3Loop_succ]
  by_cases h : (greedyCandidates c Q Finset.univ L.toFinset).Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    set iStar := Classical.choose
      ((greedyCandidates c Q Finset.univ L.toFinset).exists_max_image (gain L.toFinset) h)
    have hspec := Classical.choose_spec
      ((greedyCandidates c Q Finset.univ L.toFinset).exists_max_image (gain L.toFinset) h)
    by_cases hnonneg : 0 ≤ gain L.toFinset iStar
    · exact Or.inr ⟨iStar, hspec.1, hnonneg, ite_eq_left_of_eq_true _ _ (eq_true hnonneg)⟩
    · exact Or.inl ⟨ite_eq_right_of_eq_false _ _ (eq_false hnonneg),
        fun i hi ↦ lt_of_le_of_lt (hspec.2 i hi) (not_le.mp hnonneg)⟩
  · exact Or.inl ⟨dite_eq_right_of_eq_false (eq_false h), fun i hi ↦ (h ⟨i, hi⟩).elim⟩

private lemma fracSepS3Loop_inv (gain : Finset N → N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    {P : List N → Prop}
    (hstep : ∀ L i, i ∈ greedyCandidates c Q Finset.univ L.toFinset →
      0 ≤ gain L.toFinset i → P L → P (L ++ [i])) :
    ∀ (fuel : ℕ) (L : List N), P L → P (fracSepS3Loop gain c Q fuel L)
  | 0, _, hL => hL
  | fuel + 1, L, hL => by
    rcases fracSepS3Loop_step gain c Q fuel L with ⟨hEq, _⟩ | ⟨iStar, hi, h0, hEq⟩
    · rwa [hEq]
    · rw [hEq]; exact fracSepS3Loop_inv gain c Q hstep fuel _ (hstep L iStar hi h0 hL)

private lemma fracSepS3Loop_termination (gain : Finset N → N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) :
    ∀ (fuel : ℕ) (L : List N), (Finset.univ \ L.toFinset).card ≤ fuel →
      ∀ i ∈ greedyCandidates c Q Finset.univ (fracSepS3Loop gain c Q fuel L).toFinset,
        gain (fracSepS3Loop gain c Q fuel L).toFinset i < 0
  | 0, L, hcard => by
    have hempty : Finset.univ \ L.toFinset = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    rw [fracSepS3Loop_zero]; intro i hi
    exact (Finset.notMem_empty i (hempty ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ i, (mem_greedyCandidates_iff.mp hi).2.1⟩)).elim
  | fuel + 1, L, hcard => by
    rcases fracSepS3Loop_step gain c Q fuel L with ⟨hEq, _⟩ | ⟨iStar, hi, _, hEq⟩
    · rwa [hEq]
    · rw [hEq]; refine fracSepS3Loop_termination gain c Q fuel (L ++ [iStar]) ?_
      have hiMem : iStar ∈ Finset.univ \ L.toFinset :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ iStar, (mem_greedyCandidates_iff.mp hi).2.1⟩
      have hsdiff : Finset.univ \ (L ++ [iStar]).toFinset =
          (Finset.univ \ L.toFinset).erase iStar := by
        rw [toFinset_append_singleton]; ext j; simp [Finset.mem_erase, not_or]
      rw [hsdiff, Finset.card_erase_of_mem hiMem]; omega

private lemma fracSepS3Loop_nodup (gain : Finset N → N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) :
    (fracSepS3Loop gain c Q (Fintype.card N) []).Nodup :=
  fracSepS3Loop_inv gain c Q (fun L i hi _ hL ↦ by
    have hnot : i ∉ L := by simpa [List.mem_toFinset] using (mem_greedyCandidates_iff.mp hi).2.1
    refine List.nodup_append.mpr ⟨hL, List.nodup_singleton i, fun a ha b hb h ↦ ?_⟩
    simp only [List.mem_singleton] at hb; subst hb; subst h; exact hnot ha)
    (Fintype.card N) [] List.nodup_nil

private lemma fracSepS3Loop_isKnapsackFeasible (gain : Finset N → N → ℝ) {c : ι → N → ℝ}
    {Q : ι → ℝ} (hQ : ∀ l, 0 ≤ Q l) :
    IsKnapsackFeasible c Q (fracSepS3Loop gain c Q (Fintype.card N) []).toFinset :=
  fracSepS3Loop_inv (P := fun L ↦ IsKnapsackFeasible c Q L.toFinset) gain c Q (fun L i hi _ _ ↦ by
    rw [toFinset_append_singleton]; exact (mem_greedyCandidates_iff.mp hi).2.2)
    (Fintype.card N) [] (by rw [List.toFinset_nil]; exact isKnapsackFeasible_empty_iff.mpr hQ)

/-- Fractional separation heuristic `S3` for basic submodular interdiction cuts. -/
noncomputable def fracSepS3Basic (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ) :
    List N :=
  fracSepS3Loop (fun S i ↦ basicCutViolationGain z S x i) c Q (Fintype.card N) []

/-- Definitional formula for `fracSepS3Basic`. -/
theorem fracSepS3Basic_def (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ) :
    fracSepS3Basic z c Q x =
      fracSepS3Loop (fun S i ↦ basicCutViolationGain z S x i) c Q (Fintype.card N) [] := by rfl

/-- Fractional separation heuristic `S3` for improved submodular interdiction cuts. -/
noncomputable def fracSepS3Improved (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ) :
    List N :=
  fracSepS3Loop (fun S i ↦ improvedCutViolationGain z S x i) c Q (Fintype.card N) []

/-- Definitional formula for `fracSepS3Improved`. -/
theorem fracSepS3Improved_def (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ) :
    fracSepS3Improved z c Q x =
      fracSepS3Loop (fun S i ↦ improvedCutViolationGain z S x i) c Q (Fintype.card N) [] := by rfl

/-- `fracSepS3Basic` produces a duplicate-free list. -/
theorem fracSepS3Basic_nodup (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ) :
    (fracSepS3Basic z c Q x).Nodup := fracSepS3Loop_nodup _ c Q

/-- `fracSepS3Improved` produces a duplicate-free list. -/
theorem fracSepS3Improved_nodup (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ) :
    (fracSepS3Improved z c Q x).Nodup := fracSepS3Loop_nodup _ c Q

/-- Under nonnegative knapsack capacities, `fracSepS3Basic` returns a knapsack-feasible set. -/
theorem fracSepS3Basic_isKnapsackFeasible (z : Finset N → ℝ) {c : ι → N → ℝ} {Q : ι → ℝ}
    (hQ : ∀ l, 0 ≤ Q l) (x : N → ℝ) :
    IsKnapsackFeasible c Q (fracSepS3Basic z c Q x).toFinset :=
  fracSepS3Loop_isKnapsackFeasible _ hQ

/-- Under nonnegative knapsack capacities, `fracSepS3Improved` returns a knapsack-feasible set. -/
theorem fracSepS3Improved_isKnapsackFeasible (z : Finset N → ℝ) {c : ι → N → ℝ} {Q : ι → ℝ}
    (hQ : ∀ l, 0 ≤ Q l) (x : N → ℝ) :
    IsKnapsackFeasible c Q (fracSepS3Improved z c Q x).toFinset :=
  fracSepS3Loop_isKnapsackFeasible _ hQ

/-- Upon termination of `fracSepS3Basic`, every remaining knapsack-feasible extension `i ∉ S` has
strictly negative basic cut violation gain. -/
theorem fracSepS3Basic_termination (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ)
    {i : N} (hi : i ∉ (fracSepS3Basic z c Q x).toFinset)
    (hfeas : IsKnapsackFeasible c Q (insert i (fracSepS3Basic z c Q x).toFinset)) :
    basicCutViolationGain z (fracSepS3Basic z c Q x).toFinset x i < 0 := by
  have hterm := fracSepS3Loop_termination (fun S j ↦ basicCutViolationGain z S x j) c Q
    (Fintype.card N) [] (Finset.card_le_univ _)
  rw [← fracSepS3Basic_def] at hterm
  exact hterm i (mem_greedyCandidates_iff.mpr ⟨Finset.mem_univ i, hi, hfeas⟩)

/-- The basic cut violation of `fracSepS3Basic` is at least the initial violation at `∅`. -/
theorem fracSepS3Basic_violation_ge_empty (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (x : N → ℝ) (w : ℝ) :
    basicCutViolation z ∅ x w ≤ basicCutViolation z (fracSepS3Basic z c Q x).toFinset x w := by
  rw [fracSepS3Basic_def]
  exact fracSepS3Loop_inv (P := fun L ↦ basicCutViolation z ∅ x w ≤
      basicCutViolation z L.toFinset x w)
    (fun S i ↦ basicCutViolationGain z S x i) c Q
    (fun L i hi h0 hle ↦ by
      rw [toFinset_append_singleton,
        basicCutViolation_insert z x w (mem_greedyCandidates_iff.mp hi).2.1]
      linarith)
    (Fintype.card N) [] (by simp)

/-- For a monotone set function `z`, unit-box vector `x`, and nonnegative knapsack weights and
capacities, `fracSepS3Improved` returns a maximal follower solution. -/
theorem fracSepS3Improved_isMaximalFollowerSolution {z : Finset N → ℝ} (hmono : Monotone z)
    {c : ι → N → ℝ} {Q : ι → ℝ} (hc : ∀ l i, 0 ≤ c l i) (hQ : ∀ l, 0 ≤ Q l) {x : N → ℝ}
    (hx : IsUnitBoxVec x) :
    IsMaximalFollowerSolution c Q (fracSepS3Improved z c Q x).toFinset := by
  rw [isMaximalFollowerSolution_iff_not_ssubset]
  refine ⟨fracSepS3Improved_isKnapsackFeasible z hQ x, fun S' hS' hss ↦ ?_⟩
  obtain ⟨i, hiS', hiS⟩ := Finset.exists_of_ssubset hss
  have hins := hS'.of_subset hc (Finset.insert_subset hiS' hss.subset)
  have hterm := fracSepS3Loop_termination (fun S j ↦ improvedCutViolationGain z S x j) c Q
    (Fintype.card N) [] (Finset.card_le_univ _)
  rw [← fracSepS3Improved_def] at hterm
  have hlt := hterm i (mem_greedyCandidates_iff.mpr ⟨Finset.mem_univ i, hiS, hins⟩)
  linarith [improvedCutViolationGain_nonneg hmono (fracSepS3Improved z c Q x).toFinset hx i]

/-- The improved cut violation of `fracSepS3Improved` is at least `z ∅ - w`. -/
theorem fracSepS3Improved_violation_ge_zero (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (x : N → ℝ) (w : ℝ) :
    z ∅ - w ≤ improvedCutViolation z (listOrder (fracSepS3Improved z c Q x)) x w := by
  rw [fracSepS3Improved_def]
  exact fracSepS3Loop_inv (P := fun L ↦ z ∅ - w ≤ improvedCutViolation z (listOrder L) x w)
    (fun S i ↦ improvedCutViolationGain z S x i) c Q
    (fun L i _ h0 hle ↦ by rw [improvedCutViolation_listOrder_append]; linarith)
    (Fintype.card N) [] (by rw [improvedCutViolation_zero z (listOrder []) x w])

/-- Every basic SIC produced by `fracSepS3Basic` under nonnegative knapsack capacities is
valid for every single-level feasible solution `(w, y)`. -/
theorem fracSepS3Basic_valid {M : Type*} {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ} {b : M → ℝ}
    (hc : ∀ l i, 0 ≤ c l i) (hQ : ∀ l, 0 ≤ Q l) (x : N → ℝ)
    {w : ℝ} {y : N → ℝ} (hfeas : IsSingleLevelFeasible z c Q A b w y) :
    basicSICRhs z (fracSepS3Basic z c Q x).toFinset y ≤ w :=
  basicSIC_valid hmono hsub hc (fracSepS3Basic_isKnapsackFeasible z hQ x) hfeas

/-- Every improved SIC produced by `fracSepS3Improved` under nonnegative knapsack capacities is
valid for every single-level feasible solution `(w, y)`. -/
theorem fracSepS3Improved_valid {M : Type*} {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ} {b : M → ℝ}
    (hc : ∀ l i, 0 ≤ c l i) (hQ : ∀ l, 0 ≤ Q l) (x : N → ℝ)
    {w : ℝ} {y : N → ℝ} (hfeas : IsSingleLevelFeasible z c Q A b w y) :
    improvedSICRhs z (listOrder (fracSepS3Improved z c Q x)) y ≤ w :=
  improvedSIC_valid hmono hsub hc
    (by rw [image_univ_listOrder]; exact fracSepS3Improved_isKnapsackFeasible z hQ x) hfeas

end HeuristicS3

/-! ### Heuristic lifted and alternative pair selection -/

section PairVectors

variable {N : Type*}

/-- First-component sequence `Fin pairs.length → N` of a list of replacement pairs. -/
def pairFstVec (pairs : List (N × N)) : Fin pairs.length → N := fun k ↦ (pairs[k.val]).1

/-- Definitional formula for `pairFstVec`. -/
theorem pairFstVec_def (pairs : List (N × N)) :
    pairFstVec pairs = fun k ↦ (pairs[k.val]).1 := by rfl

@[simp] theorem pairFstVec_apply (pairs : List (N × N)) (k : Fin pairs.length) :
    pairFstVec pairs k = (pairs[k.val]).1 := by rfl

/-- Second-component sequence `Fin pairs.length → N` of a list of replacement pairs. -/
def pairSndVec (pairs : List (N × N)) : Fin pairs.length → N := fun k ↦ (pairs[k.val]).2

/-- Definitional formula for `pairSndVec`. -/
theorem pairSndVec_def (pairs : List (N × N)) :
    pairSndVec pairs = fun k ↦ (pairs[k.val]).2 := by rfl

@[simp] theorem pairSndVec_apply (pairs : List (N × N)) (k : Fin pairs.length) :
    pairSndVec pairs k = (pairs[k.val]).2 := by rfl

/-- If `pairs.map Prod.fst` has no duplicates, `pairFstVec pairs` is injective. -/
theorem injective_pairFstVec_of_nodup {pairs : List (N × N)} (hnd : (pairs.map Prod.fst).Nodup) :
    Function.Injective (pairFstVec pairs) := by
  intro k₁ k₂ hEq
  have hget : (pairs.map Prod.fst)[k₁.val]'(by simp [k₁.isLt]) =
      (pairs.map Prod.fst)[k₂.val]'(by simp [k₂.isLt]) := by simpa [pairFstVec_apply] using hEq
  exact Fin.ext (hnd.getElem_inj_iff.mp hget)

/-- If `pairs.map Prod.snd` has no duplicates, `pairSndVec pairs` is injective. -/
theorem injective_pairSndVec_of_nodup {pairs : List (N × N)} (hnd : (pairs.map Prod.snd).Nodup) :
    Function.Injective (pairSndVec pairs) := by
  intro k₁ k₂ hEq
  have hget : (pairs.map Prod.snd)[k₁.val]'(by simp [k₁.isLt]) =
      (pairs.map Prod.snd)[k₂.val]'(by simp [k₂.isLt]) := by simpa [pairSndVec_apply] using hEq
  exact Fin.ext (hnd.getElem_inj_iff.mp hget)

private lemma orderedPrefix_pairSndVec [DecidableEq N] (pairs : List (N × N))
    (k : Fin pairs.length) :
    orderedPrefix (pairSndVec pairs) k = ((pairs.take k.val).map Prod.snd).toFinset := by
  ext y; simp only [mem_orderedPrefix_iff, pairSndVec_apply, List.mem_toFinset, List.mem_map]
  refine ⟨fun ⟨s, hsk, hs⟩ ↦ ?_, fun ⟨p, hp, hp2⟩ ↦ ?_⟩
  · have hslen : s.val < (pairs.take k.val).length := by
      simp only [List.length_take, lt_min_iff]; exact ⟨hsk, s.isLt⟩
    exact ⟨pairs[s.val], List.mem_iff_getElem.mpr ⟨s.val, hslen, by simp⟩, hs⟩
  · obtain ⟨n, hn, hget⟩ := List.mem_iff_getElem.mp hp
    have hnk : n < k.val := (lt_min_iff.mp (by simpa only [List.length_take] using hn)).1
    rw [List.getElem_take] at hget
    exact ⟨⟨n, lt_trans hnk k.isLt⟩, hnk, (congrArg Prod.snd hget).trans hp2⟩

end PairVectors

section PairSelectFold

variable {N : Type*} [DecidableEq N]

/-- Generic single-item pair-selection step: given `B := (pairs.map Prod.snd).toFinset`, if
`candFn B i` is nonempty and its maximizer `j*` of `gainFn B i` has `0 < gainFn B i j*`, appends
`(i, j*)` to `pairs`; otherwise returns `pairs`. -/
noncomputable def heuristicPairStep (candFn : Finset N → N → Finset N)
    (gainFn : Finset N → N → N → ℝ) (pairs : List (N × N)) (i : N) : List (N × N) :=
  let B := (pairs.map Prod.snd).toFinset
  let cand := candFn B i
  if h : cand.Nonempty then
    let jStar := Classical.choose (cand.exists_max_image (gainFn B i) h)
    if 0 < gainFn B i jStar then pairs ++ [(i, jStar)] else pairs
  else pairs

/-- Definitional formula for `heuristicPairStep`. -/
theorem heuristicPairStep_def (candFn : Finset N → N → Finset N)
    (gainFn : Finset N → N → N → ℝ) (pairs : List (N × N)) (i : N) :
    heuristicPairStep candFn gainFn pairs i =
      let B := (pairs.map Prod.snd).toFinset
      let cand := candFn B i
      if h : cand.Nonempty then
        let jStar := Classical.choose (cand.exists_max_image (gainFn B i) h)
        if 0 < gainFn B i jStar then pairs ++ [(i, jStar)] else pairs
      else pairs := by rfl

private lemma pairSelectStep_dichotomy (candFn : Finset N → N → Finset N)
    (gainFn : Finset N → N → N → ℝ) (pairs : List (N × N)) (i : N) :
    heuristicPairStep candFn gainFn pairs i = pairs ∨
    ∃ jStar ∈ candFn (pairs.map Prod.snd).toFinset i,
      0 < gainFn (pairs.map Prod.snd).toFinset i jStar ∧
      heuristicPairStep candFn gainFn pairs i = pairs ++ [(i, jStar)] := by
  rw [heuristicPairStep_def]; dsimp only
  by_cases h : (candFn (pairs.map Prod.snd).toFinset i).Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    set jStar := Classical.choose
      ((candFn (pairs.map Prod.snd).toFinset i).exists_max_image
        (gainFn (pairs.map Prod.snd).toFinset i) h)
    have hspec := Classical.choose_spec
      ((candFn (pairs.map Prod.snd).toFinset i).exists_max_image
        (gainFn (pairs.map Prod.snd).toFinset i) h)
    by_cases hpos : 0 < gainFn (pairs.map Prod.snd).toFinset i jStar
    · exact Or.inr ⟨jStar, hspec.1, hpos, ite_eq_left_of_eq_true _ _ (eq_true hpos)⟩
    · exact Or.inl (ite_eq_right_of_eq_false _ _ (eq_false hpos))
  · exact Or.inl (dite_eq_right_of_eq_false (eq_false h))

private def pairFoldInv {S : Finset N} (P : N → N → Prop) (L : List N)
    (pairs : List (N × N)) : Prop :=
  (pairs.map Prod.fst).Nodup ∧ (pairs.map Prod.snd).Nodup ∧
    (∀ a ∈ pairs.map Prod.fst, a ∉ L) ∧ ∀ p ∈ pairs, p.1 ∈ S ∧ P p.1 p.2

private lemma pairSelectFold_spec (candFn : Finset N → N → Finset N)
    (gainFn : Finset N → N → N → ℝ) {S : Finset N} {P : N → N → Prop}
    (hcand : ∀ B i j, j ∈ candFn B i → j ∉ B ∧ P i j) :
    ∀ (L : List N) (pairs : List (N × N)), L.Nodup → (∀ i ∈ L, i ∈ S) →
      pairFoldInv (S := S) P L pairs →
      pairFoldInv (S := S) P [] (L.foldl (heuristicPairStep candFn gainFn) pairs)
  | [], _, _, _, inv => inv
  | i :: rest, pairs, hL, hLS, ⟨hnd1, hnd2, hdisj, hmem⟩ => by
    obtain ⟨hi_rest, hrest_nd⟩ := List.nodup_cons.mp hL
    have hrestS : ∀ a ∈ rest, a ∈ S := fun a ha ↦ hLS a (List.mem_cons_of_mem i ha)
    rw [List.foldl_cons]
    rcases pairSelectStep_dichotomy candFn gainFn pairs i with hEq | ⟨jStar, hj, _, hEq⟩
    · rw [hEq]
      exact pairSelectFold_spec candFn gainFn hcand rest pairs hrest_nd hrestS
        ⟨hnd1, hnd2, fun a ha hm ↦ hdisj a ha (List.mem_cons_of_mem i hm), hmem⟩
    · rw [hEq]
      have hjNot : jStar ∉ pairs.map Prod.snd := by
        simpa only [List.mem_toFinset] using (hcand _ i jStar hj).1
      refine pairSelectFold_spec candFn gainFn hcand rest (pairs ++ [(i, jStar)]) hrest_nd hrestS
        ⟨?_, ?_, ?_, ?_⟩
      · rw [List.map_append, List.map_singleton, List.nodup_append]
        exact ⟨hnd1, List.nodup_singleton i, fun a ha b hb h ↦ by
          simp only [List.mem_singleton] at hb; subst hb; subst h
          exact hdisj a ha List.mem_cons_self⟩
      · rw [List.map_append, List.map_singleton, List.nodup_append]
        exact ⟨hnd2, List.nodup_singleton _, fun a ha b hb h ↦ by
          simp only [List.mem_singleton] at hb; subst hb; subst h; exact hjNot ha⟩
      · intro a ha; rw [List.map_append, List.map_singleton] at ha
        rcases List.mem_append.mp ha with ha' | ha'
        · exact fun hm ↦ hdisj a ha' (List.mem_cons_of_mem i hm)
        · simp only [List.mem_singleton] at ha'; subst ha'; exact hi_rest
      · intro p hp; rcases List.mem_append.mp hp with hp' | hp'
        · exact hmem p hp'
        · simp only [List.mem_singleton] at hp'; subst hp'
          exact ⟨hLS i List.mem_cons_self, (hcand _ i jStar hj).2⟩

private def pairStepPosProp (gainFn : Finset N → N → N → ℝ) (out : List (N × N)) : Prop :=
  ∀ k : Fin out.length,
    0 < gainFn (orderedPrefix (pairSndVec out) k) (pairFstVec out k) (pairSndVec out k)

private lemma pairSelectFold_step_pos (candFn : Finset N → N → Finset N)
    (gainFn : Finset N → N → N → ℝ) :
    ∀ (L : List N) (pairs : List (N × N)),
      pairStepPosProp gainFn pairs →
      pairStepPosProp gainFn (L.foldl (heuristicPairStep candFn gainFn) pairs)
  | [], _, hp => hp
  | i :: rest, pairs, hp => by
    rw [List.foldl_cons]
    rcases pairSelectStep_dichotomy candFn gainFn pairs i with hEq | ⟨jStar, _, hpos, hEq⟩
    · rw [hEq]; exact pairSelectFold_step_pos candFn gainFn rest pairs hp
    · rw [hEq]
      refine pairSelectFold_step_pos candFn gainFn rest (pairs ++ [(i, jStar)]) fun k ↦ ?_
      rw [orderedPrefix_pairSndVec, pairFstVec_apply, pairSndVec_apply]
      by_cases hklt : k.val < pairs.length
      · rw [List.take_append_of_le_length hklt.le, List.getElem_append_left hklt]
        have hk0 := hp ⟨k.val, hklt⟩
        rwa [orderedPrefix_pairSndVec, pairFstVec_apply, pairSndVec_apply] at hk0
      · have hkEq : k.val = pairs.length := by
          have hlen : k.val < (pairs ++ [(i, jStar)]).length := k.isLt
          simp only [List.length_append, List.length_singleton] at hlen; omega
        have htake : (pairs ++ [(i, jStar)]).take k.val = pairs := by simp [hkEq]
        have hget : (pairs ++ [(i, jStar)])[k.val] = (i, jStar) := by simp [hkEq]
        rw [htake, hget]; exact hpos

end PairSelectFold

section HeuristicLift

variable {N : Type*} [DecidableEq N]

/-- Incremental lifting gain `(ρ_j(S ∪ B) - ρ_i((S \ {i}) ∪ {j})) (1 - x_j)` for candidate
replacement `j` of item `i ∈ S` given current replacement set `B`. -/
def liftPairGain (z : Finset N → ℝ) (S B : Finset N) (x : N → ℝ) (i j : N) : ℝ :=
  (marginalReturn z j (S ∪ B) - marginalReturn z i (insert j (S.erase i))) * (1 - x j)

/-- Definitional formula for `liftPairGain`. -/
theorem liftPairGain_def (z : Finset N → ℝ) (S B : Finset N) (x : N → ℝ) (i j : N) :
    liftPairGain z S B x i j =
      (marginalReturn z j (S ∪ B) - marginalReturn z i (insert j (S.erase i))) * (1 - x j) := by
  rfl

/-- Incremental lifted-cut pair-selection fold over an ordered list `orderS` of items in `S`. -/
noncomputable def heuristicLiftPairs (z : Finset N → ℝ) (domList : N → Finset N) (S : Finset N)
    (x : N → ℝ) (orderS : List N) : List (N × N) :=
  orderS.foldl
    (heuristicPairStep (fun B i ↦ domList i \ (S ∪ B)) (fun B i ↦ liftPairGain z S B x i)) []

/-- Definitional formula for `heuristicLiftPairs`. -/
theorem heuristicLiftPairs_def (z : Finset N → ℝ) (domList : N → Finset N) (S : Finset N)
    (x : N → ℝ) (orderS : List N) :
    heuristicLiftPairs z domList S x orderS =
      orderS.foldl (heuristicPairStep (fun B i ↦ domList i \ (S ∪ B))
        (fun B i ↦ liftPairGain z S B x i)) [] := by rfl

/-- Structural specification for `heuristicLiftPairs` when `orderS.Nodup` and
`orderS.toFinset ⊆ S`: replaced items `A` and replacements `B` are duplicate-free, and every pair
`(a, b)` satisfies `a ∈ S`, `b ∈ domList a`, and `b ∉ S`. -/
theorem heuristicLiftPairs_spec (z : Finset N → ℝ) (domList : N → Finset N) {S : Finset N}
    (x : N → ℝ) {orderS : List N} (hnd : orderS.Nodup) (hsub : orderS.toFinset ⊆ S) :
    let pairs := heuristicLiftPairs z domList S x orderS
    (pairs.map Prod.fst).Nodup ∧ (pairs.map Prod.snd).Nodup ∧
      ∀ p ∈ pairs, p.1 ∈ S ∧ p.2 ∈ domList p.1 ∧ p.2 ∉ S := by
  have hinv := pairSelectFold_spec (fun B i ↦ domList i \ (S ∪ B))
    (fun B i ↦ liftPairGain z S B x i) (S := S) (P := fun a b ↦ b ∈ domList a ∧ b ∉ S)
    (fun _ _ _ hj ↦ ⟨Finset.notMem_mono Finset.subset_union_right (Finset.mem_sdiff.mp hj).2,
      (Finset.mem_sdiff.mp hj).1,
      Finset.notMem_mono Finset.subset_union_left (Finset.mem_sdiff.mp hj).2⟩)
    orderS [] hnd (fun i hi ↦ hsub (List.mem_toFinset.mpr hi))
    ⟨List.nodup_nil, List.nodup_nil, by simp, by simp⟩
  exact ⟨hinv.1, hinv.2.1, fun p hp ↦ ⟨(hinv.2.2.2 p hp).1, (hinv.2.2.2 p hp).2.1,
    (hinv.2.2.2 p hp).2.2⟩⟩

/-- Whenever `heuristicLiftPairs` selects at least one pair for an ordering `σ` enumerating `S`,
the resulting lifted SIC strictly dominates `improvedSICRhs z σ x` at `x`. -/
theorem heuristicLiftPairs_strict_dominates {T : ℕ} (z : Finset N → ℝ) (domList : N → Finset N)
    {S : Finset N} {σ : Fin T → N} (hσ : Finset.univ.image σ = S) (x : N → ℝ) (orderS : List N)
    (hne : heuristicLiftPairs z domList S x orderS ≠ []) :
    let pairs := heuristicLiftPairs z domList S x orderS
    improvedSICRhs z σ x < liftedSICRhs z σ (pairFstVec pairs) (pairSndVec pairs) x := by
  intro pairs
  have hpos_all : pairStepPosProp (fun B i ↦ liftPairGain z S B x i) pairs :=
    pairSelectFold_step_pos (fun B i ↦ domList i \ (S ∪ B))
      (fun B i ↦ liftPairGain z S B x i) orderS [] (fun t ↦ Fin.elim0 t)
  have huniv : (Finset.univ : Finset (Fin pairs.length)).Nonempty :=
    ⟨⟨0, List.length_pos_of_ne_nil hne⟩, Finset.mem_univ _⟩
  rw [liftedSICRhs_def, hσ]
  suffices hsum : 0 < ∑ k : Fin pairs.length,
      (marginalReturn z (pairSndVec pairs k) (S ∪ orderedPrefix (pairSndVec pairs) k) -
        marginalReturn z (pairFstVec pairs k)
          (insert (pairSndVec pairs k) (S.erase (pairFstVec pairs k)))) *
        (1 - x (pairSndVec pairs k)) by linarith
  exact Finset.sum_pos (fun k _ ↦ by simpa only [liftPairGain_def] using hpos_all k) huniv

/-- Under pairwise knapsack-weight dominance on `domList` and the lifting exchange condition for
the selected pairs, the lifted SIC produced by `heuristicLiftPairs` from a duplicate-free ordering
of a knapsack-feasible set `S` is valid for every single-level feasible solution `(w, y)`. -/
theorem heuristicLiftPairs_valid_of_exchange {ι M : Type*} [Fintype N] {T : ℕ} {z : Finset N → ℝ}
    (hmono : Monotone z) (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ}
    {A : Matrix M N ℝ} {bL : M → ℝ} (hc : ∀ l i, 0 ≤ c l i) {domList : N → Finset N}
    {S : Finset N} {σ : Fin T → N} (hσ_inj : Function.Injective σ)
    (hσ_img : Finset.univ.image σ = S) (hS : IsKnapsackFeasible c Q S) (x : N → ℝ)
    {orderS : List N} (hnd : orderS.Nodup) (hsub_ord : orderS.toFinset ⊆ S)
    (hdom_cost : ∀ i ∈ S, ∀ j ∈ domList i, ∀ l, c l j ≤ c l i)
    (hexch : LiftingExchangeCond z S
      (pairFstVec (heuristicLiftPairs z domList S x orderS))
      (pairSndVec (heuristicLiftPairs z domList S x orderS)))
    {w : ℝ} {y : N → ℝ} (hfeas : IsSingleLevelFeasible z c Q A bL w y) :
    let pairs := heuristicLiftPairs z domList S x orderS
    liftedSICRhs z σ (pairFstVec pairs) (pairSndVec pairs) y ≤ w := by
  intro pairs
  obtain ⟨hfst_nd, hsnd_nd, hmem_all⟩ := heuristicLiftPairs_spec z domList x hnd hsub_ord
  have hmem : ∀ k : Fin pairs.length,
      pairFstVec pairs k ∈ S ∧ pairSndVec pairs k ∈ domList (pairFstVec pairs k) ∧
        pairSndVec pairs k ∉ S := fun k ↦
    hmem_all _ (List.getElem_mem k.isLt)
  exact liftedSIC_valid hmono hsub hc hσ_inj (hσ_img.symm ▸ hS)
    (injective_pairFstVec_of_nodup hfst_nd) (injective_pairSndVec_of_nodup hsnd_nd)
    (fun k ↦ hσ_img.symm ▸ (hmem k).1) (fun k ↦ hσ_img.symm ▸ (hmem k).2.2)
    (fun k l ↦ hdom_cost _ (hmem k).1 _ (hmem k).2.1 l)
    (hσ_img.symm ▸ hexch) hfeas

/-- Under pairwise knapsack-weight dominance and the pairwise item-exchange property on `domList`,
the lifted SIC produced by `heuristicLiftPairs` from a duplicate-free ordering of a
knapsack-feasible set `S` is valid for every single-level feasible solution `(w, y)`. -/
theorem heuristicLiftPairs_valid {ι M : Type*} [Fintype N] {T : ℕ} {z : Finset N → ℝ}
    (hmono : Monotone z) (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ}
    {A : Matrix M N ℝ} {bL : M → ℝ} (hc : ∀ l i, 0 ≤ c l i) {domList : N → Finset N}
    {S : Finset N} {σ : Fin T → N} (hσ_inj : Function.Injective σ)
    (hσ_img : Finset.univ.image σ = S) (hS : IsKnapsackFeasible c Q S) (x : N → ℝ)
    {orderS : List N} (hnd : orderS.Nodup) (hsub_ord : orderS.toFinset ⊆ S)
    (hdom_cost : ∀ i ∈ S, ∀ j ∈ domList i, ∀ l, c l j ≤ c l i)
    (hdom_exch : ∀ i ∈ S, ∀ j ∈ domList i, j ∉ S → ∀ U : Finset N, i ∈ U → j ∉ U →
      ∀ r ∈ S \ U, marginalReturn z r (insert j (U.erase i)) ≤ marginalReturn z r U)
    {w : ℝ} {y : N → ℝ} (hfeas : IsSingleLevelFeasible z c Q A bL w y) :
    let pairs := heuristicLiftPairs z domList S x orderS
    liftedSICRhs z σ (pairFstVec pairs) (pairSndVec pairs) y ≤ w := by
  intro pairs
  obtain ⟨_, _, hmem_all⟩ := heuristicLiftPairs_spec z domList x hnd hsub_ord
  have hexch : LiftingExchangeCond z S (pairFstVec pairs) (pairSndVec pairs) := by
    rw [liftingExchangeCond_iff]
    intro k U hakU hbkU _ r hr
    have hmem := hmem_all _ (List.getElem_mem k.isLt)
    exact hdom_exch _ hmem.1 _ hmem.2.1 hmem.2.2 U hakU hbkU r hr
  exact heuristicLiftPairs_valid_of_exchange hmono hsub hc hσ_inj hσ_img hS x hnd hsub_ord
    hdom_cost hexch hfeas

/-- Under the special-case lifting condition `∀ l, c l j ≤ c l i` and
`marginalReturn z i {j} = 0` for all `i ∈ S` and `j ∈ domList i`, the lifted SIC produced by
`heuristicLiftPairs` simplifies to `specialLiftedSICRhs` and is valid for every single-level
feasible solution `(w, y)`. -/
theorem heuristicLiftPairs_special_valid {ι M : Type*} [Fintype N] {T : ℕ} {z : Finset N → ℝ}
    (hmono : Monotone z) (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ}
    {A : Matrix M N ℝ} {bL : M → ℝ} (hc : ∀ l i, 0 ≤ c l i) {domList : N → Finset N}
    {S : Finset N} {σ : Fin T → N} (hσ_inj : Function.Injective σ)
    (hσ_img : Finset.univ.image σ = S) (hS : IsKnapsackFeasible c Q S) (x : N → ℝ)
    {orderS : List N} (hnd : orderS.Nodup) (hsub_ord : orderS.toFinset ⊆ S)
    (hdom : ∀ i ∈ S, ∀ j ∈ domList i, (∀ l, c l j ≤ c l i) ∧ marginalReturn z i {j} = 0)
    {w : ℝ} {y : N → ℝ} (hfeas : IsSingleLevelFeasible z c Q A bL w y) :
    let pairs := heuristicLiftPairs z domList S x orderS
    liftedSICRhs z σ (pairFstVec pairs) (pairSndVec pairs) y =
        specialLiftedSICRhs z σ (pairSndVec pairs) y ∧
      specialLiftedSICRhs z σ (pairSndVec pairs) y ≤ w := by
  intro pairs
  obtain ⟨hfst_nd, hsnd_nd, hmem_all⟩ := heuristicLiftPairs_spec z domList x hnd hsub_ord
  have hmem : ∀ k : Fin pairs.length,
      pairFstVec pairs k ∈ S ∧ pairSndVec pairs k ∈ domList (pairFstVec pairs k) ∧
        pairSndVec pairs k ∉ S := fun k ↦
    hmem_all _ (List.getElem_mem k.isLt)
  have hzero : ∀ k : Fin pairs.length,
      marginalReturn z (pairFstVec pairs k) {pairSndVec pairs k} = 0 := fun k ↦
    (hdom _ (hmem k).1 _ (hmem k).2.1).2
  obtain ⟨_, hrem⟩ :=
    liftingExchangeCond_of_marginalReturn_singleton_eq_zero hmono hsub
      (Finset.univ.image σ) hzero
  have hEq :
      liftedSICRhs z σ (pairFstVec pairs) (pairSndVec pairs) y =
        specialLiftedSICRhs z σ (pairSndVec pairs) y := by
    rw [liftedSICRhs_def, specialLiftedSICRhs_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hrem k, sub_zero]
  have hval : specialLiftedSICRhs z σ (pairSndVec pairs) y ≤ w :=
    specialLiftedSIC_valid hmono hsub hc hσ_inj (hσ_img.symm ▸ hS)
      (injective_pairFstVec_of_nodup hfst_nd) (injective_pairSndVec_of_nodup hsnd_nd)
      (fun k ↦ hσ_img.symm ▸ (hmem k).1) (fun k ↦ hσ_img.symm ▸ (hmem k).2.2)
      (fun k l ↦ (hdom _ (hmem k).1 _ (hmem k).2.1).1 l) hzero hfeas
  exact ⟨hEq, hval⟩

/-- Incremental alternative-cut gain `ρ_j((S ∪ B) \ {i}) (x_i - x_j)`. -/
def altPairGain (z : Finset N → ℝ) (S B : Finset N) (x : N → ℝ) (i j : N) : ℝ :=
  marginalReturn z j ((S ∪ B).erase i) * (x i - x j)

/-- Definitional formula for `altPairGain`. -/
theorem altPairGain_def (z : Finset N → ℝ) (S B : Finset N) (x : N → ℝ) (i j : N) :
    altPairGain z S B x i j = marginalReturn z j ((S ∪ B).erase i) * (x i - x j) := by rfl

end HeuristicLift

section HeuristicAlt

variable {ι M N : Type*} [Fintype N] [DecidableEq N]

/-- At any binary leader solution `x`, if `S ⊆ availableSet x`, every `i ∈ S` has `x i = 0`, so
every alternative-cut candidate term `marginalReturn z j U * (x i - x j)` is nonpositive when `z`
is monotone. -/
theorem alternativeCutGain_nonpos_of_integer {z : Finset N → ℝ} (hmono : Monotone z) {x : N → ℝ}
    (hx : IsBinaryVec x) {S : Finset N} (hS : S ⊆ availableSet x) {i : N} (hi : i ∈ S) (j : N)
    (U : Finset N) :
    marginalReturn z j U * (x i - x j) ≤ 0 := by
  have hxi : x i = 0 := mem_availableSet_iff.mp (hS hi)
  rw [hxi, zero_sub, mul_neg]
  linarith [mul_nonneg (hmono.marginalReturn_nonneg j U) (IsBinaryVec.nonneg hx j)]

/-- Candidate replacement items `j ∈ Finset.univ \ (S ∪ B)` with `∀ l, c l j ≤ c l i`. -/
noncomputable def altPairCandidates (c : ι → N → ℝ) (S B : Finset N) (i : N) : Finset N :=
  @Finset.filter N (fun j ↦ ∀ l, c l j ≤ c l i) (Classical.decPred _) (Finset.univ \ (S ∪ B))

/-- Definitional formula for `altPairCandidates`. -/
theorem altPairCandidates_def (c : ι → N → ℝ) (S B : Finset N) (i : N) :
    altPairCandidates c S B i =
      @Finset.filter N (fun j ↦ ∀ l, c l j ≤ c l i) (Classical.decPred _)
        (Finset.univ \ (S ∪ B)) := by rfl

@[simp] theorem mem_altPairCandidates_iff {c : ι → N → ℝ} {S B : Finset N} {i j : N} :
    j ∈ altPairCandidates c S B i ↔ j ∉ S ∧ j ∉ B ∧ ∀ l, c l j ≤ c l i := by
  simp [altPairCandidates_def, not_or, and_assoc]

/-- Incremental alternative-cut pair-selection fold over an ordered list `orderS` of items in
`S`. -/
noncomputable def heuristicAltPairs (z : Finset N → ℝ) (c : ι → N → ℝ) (S : Finset N) (x : N → ℝ)
    (orderS : List N) : List (N × N) :=
  orderS.foldl
    (heuristicPairStep (fun B i ↦ altPairCandidates c S B i) (fun B i ↦ altPairGain z S B x i)) []

/-- Definitional formula for `heuristicAltPairs`. -/
theorem heuristicAltPairs_def (z : Finset N → ℝ) (c : ι → N → ℝ) (S : Finset N) (x : N → ℝ)
    (orderS : List N) :
    heuristicAltPairs z c S x orderS =
      orderS.foldl (heuristicPairStep (fun B i ↦ altPairCandidates c S B i)
        (fun B i ↦ altPairGain z S B x i)) [] := by rfl

/-- Structural specification for `heuristicAltPairs` when `orderS.Nodup` and
`orderS.toFinset ⊆ S`: replaced items `A` and replacements `B` are duplicate-free, and every pair
`(a, b)` satisfies `a ∈ S`, `b ∉ S`, and `∀ l, c l b ≤ c l a`. -/
theorem heuristicAltPairs_spec (z : Finset N → ℝ) (c : ι → N → ℝ) {S : Finset N} (x : N → ℝ)
    {orderS : List N} (hnd : orderS.Nodup) (hsub : orderS.toFinset ⊆ S) :
    let pairs := heuristicAltPairs z c S x orderS
    (pairs.map Prod.fst).Nodup ∧ (pairs.map Prod.snd).Nodup ∧
      ∀ p ∈ pairs, p.1 ∈ S ∧ p.2 ∉ S ∧ ∀ l, c l p.2 ≤ c l p.1 := by
  have hinv := pairSelectFold_spec (fun B i ↦ altPairCandidates c S B i)
    (fun B i ↦ altPairGain z S B x i) (S := S) (P := fun a b ↦ b ∉ S ∧ ∀ l, c l b ≤ c l a)
    (fun _ _ _ hj ↦ ⟨(mem_altPairCandidates_iff.mp hj).2.1, (mem_altPairCandidates_iff.mp hj).1,
      (mem_altPairCandidates_iff.mp hj).2.2⟩)
    orderS [] hnd (fun i hi ↦ hsub (List.mem_toFinset.mpr hi))
    ⟨List.nodup_nil, List.nodup_nil, by simp, by simp⟩
  exact ⟨hinv.1, hinv.2.1, fun p hp ↦ ⟨(hinv.2.2.2 p hp).1, (hinv.2.2.2 p hp).2.1,
    (hinv.2.2.2 p hp).2.2⟩⟩

/-- Whenever `heuristicAltPairs` selects at least one pair for an ordering `σ` enumerating `S`,
the resulting alternative SIC strictly dominates `improvedSICRhs z σ x` at `x`. -/
theorem heuristicAltPairs_strict_dominates {T : ℕ} (z : Finset N → ℝ) (c : ι → N → ℝ)
    {S : Finset N} {σ : Fin T → N} (hσ : Finset.univ.image σ = S) (x : N → ℝ) (orderS : List N)
    (hne : heuristicAltPairs z c S x orderS ≠ []) :
    let pairs := heuristicAltPairs z c S x orderS
    improvedSICRhs z σ x < alternativeSICRhs z σ (pairFstVec pairs) (pairSndVec pairs) x := by
  intro pairs
  have hpos_all : pairStepPosProp (fun B i ↦ altPairGain z S B x i) pairs :=
    pairSelectFold_step_pos (fun B i ↦ altPairCandidates c S B i)
      (fun B i ↦ altPairGain z S B x i) orderS [] (fun t ↦ Fin.elim0 t)
  have huniv : (Finset.univ : Finset (Fin pairs.length)).Nonempty :=
    ⟨⟨0, List.length_pos_of_ne_nil hne⟩, Finset.mem_univ _⟩
  rw [alternativeSICRhs_def, hσ]
  suffices hsum : 0 < ∑ k : Fin pairs.length,
      marginalReturn z (pairSndVec pairs k)
        ((S ∪ orderedPrefix (pairSndVec pairs) k).erase (pairFstVec pairs k)) *
        (x (pairFstVec pairs k) - x (pairSndVec pairs k)) by linarith
  exact Finset.sum_pos (fun k _ ↦ by simpa only [altPairGain_def] using hpos_all k) huniv

/-- Every alternative SIC produced by `heuristicAltPairs` from a duplicate-free ordering of a
knapsack-feasible set `S` is valid for every single-level feasible solution `(w, y)`. -/
theorem heuristicAltPairs_valid {T : ℕ} {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ} {bL : M → ℝ}
    (hc : ∀ l i, 0 ≤ c l i) {S : Finset N} {σ : Fin T → N} (hσ_img : Finset.univ.image σ = S)
    (hS : IsKnapsackFeasible c Q S) (x : N → ℝ) {orderS : List N} (hnd : orderS.Nodup)
    (hsub_ord : orderS.toFinset ⊆ S) {w : ℝ} {y : N → ℝ}
    (hfeas : IsSingleLevelFeasible z c Q A bL w y) :
    let pairs := heuristicAltPairs z c S x orderS
    alternativeSICRhs z σ (pairFstVec pairs) (pairSndVec pairs) y ≤ w := by
  intro pairs
  obtain ⟨hfst_nd, _, hmem_all⟩ := heuristicAltPairs_spec z c x hnd hsub_ord
  have hmem : ∀ k : Fin pairs.length,
      pairFstVec pairs k ∈ S ∧ pairSndVec pairs k ∉ S ∧
        ∀ l, c l (pairSndVec pairs k) ≤ c l (pairFstVec pairs k) := fun k ↦
    hmem_all _ (List.getElem_mem k.isLt)
  exact alternativeSIC_valid hmono hsub hc (hσ_img.symm ▸ hS)
    (injective_pairFstVec_of_nodup hfst_nd)
    (fun k ↦ hσ_img.symm ▸ (hmem k).1) (fun k ↦ hσ_img.symm ▸ (hmem k).2.1)
    (fun k l ↦ (hmem k).2.2 l) hfeas

/-- Integer non-generation of alternative cuts: at any binary leader solution `x` with
`S ⊆ availableSet x` and `orderS.toFinset ⊆ S`, `heuristicAltPairs` returns `[]`. -/
theorem heuristicAltPairs_eq_nil_of_integer {z : Finset N → ℝ} (hmono : Monotone z)
    (c : ι → N → ℝ) {S : Finset N} {x : N → ℝ} (hx : IsBinaryVec x) (hS : S ⊆ availableSet x)
    {orderS : List N} (hord : orderS.toFinset ⊆ S) :
    heuristicAltPairs z c S x orderS = [] := by
  rw [heuristicAltPairs_def]
  have hfold : ∀ L : List N, (∀ i ∈ L, i ∈ S) →
      L.foldl (heuristicPairStep (fun B i ↦ altPairCandidates c S B i)
        (fun B i ↦ altPairGain z S B x i)) [] = [] := by
    intro L hLS; induction L with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldl_cons]
      have hstep : heuristicPairStep (fun B a ↦ altPairCandidates c S B a)
          (fun B a ↦ altPairGain z S B x a) [] i = [] := by
        rcases pairSelectStep_dichotomy (fun B a ↦ altPairCandidates c S B a)
          (fun B a ↦ altPairGain z S B x a) [] i with hEq | ⟨jStar, _, hpos, _⟩
        · exact hEq
        · exfalso; rw [altPairGain_def] at hpos
          linarith [alternativeCutGain_nonpos_of_integer hmono hx hS (hLS i List.mem_cons_self)
            jStar ((S ∪ (([] : List (N × N)).map Prod.snd).toFinset).erase i)]
      rw [hstep]
      exact ih fun a ha ↦ hLS a (List.mem_cons_of_mem i ha)
  exact hfold orderS fun i hi ↦ hord (List.mem_toFinset.mpr hi)

end HeuristicAlt

end Papers.arxiv_2103_15788
