module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Abdollahi, Meisam Soleimani
   Malekan, "Compact groups with a set of positive Haar measure satisfying a nilpotent law",
   arXiv:2101.11507v1, https://arxiv.org/abs/2101.11507, DOI:
   https://doi.org/10.1017/S0305004121000542. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.MultiTranslate

/-!
# Intended-Domain Heisenberg Witnesses and Hausdorff Sharpness for 2-Step Nilpotent Laws

This module constructs genuine compact group witnesses and hypothesis-sharpness counterexamples
accompanying the formalization of Alireza Abdollahi and Meisam Soleimani Malekan, *Compact groups
with a set of positive Haar measure satisfying a nilpotent law* (`arXiv:2101.11507v1`,
`main.tex`).

First, we define the finite Heisenberg group `Papers.«arxiv-2101.11507».heisenbergF2Subgroup` of
upper unitriangular `3 × 3` matrices over `ZMod 2` inside `(Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ` and
prove entrywise over `Fin 3` that it is non-abelian and nilpotent of exact nilpotency class `2`.
Passing to the countable Cartesian power `ℕ → Papers.«arxiv-2101.11507».heisenbergF2Subgroup`, we
show via product-topology cylinder bases that no open subgroup of
`ℕ → Papers.«arxiv-2101.11507».heisenbergF2Subgroup` is commutative.

Second, we assemble the compact Hausdorff topological group
`Papers.«arxiv-2101.11507».TwoStepCompactWitnessGroup`, defined as the product
`Multiplicative (AddCircle (1 : ℝ)) × (ℕ → Papers.«arxiv-2101.11507».heisenbergF2Subgroup) ×
(Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ`. This group inhabits the exact intended regime of the `k = 2`
theorem beyond all previously known cases:
- it is infinite and not nilpotent (surjecting onto `GL₂(𝔽₂)`);
- it is not totally disconnected (containing a connected circle factor `AddCircle (1 : ℝ)`), so the
  profinite case does not apply;
- it contains no open commutative subgroup, so the `1`-step commuting-pair locus
  `TopologicalGroup.nilpotentLawLocus Papers.«arxiv-2101.11507».TwoStepCompactWitnessGroup 1` has
  normalized Haar measure `0` by the `k = 1` Hofmann–Russo theorem
  (`TopologicalGroup.nilpotentLawQuestionFor_one`);
- its `2`-step nilpotent law locus
  `TopologicalGroup.nilpotentLawLocus Papers.«arxiv-2101.11507».TwoStepCompactWitnessGroup 2` has
  strictly positive normalized Haar measure in
  `Fin 3 → Papers.«arxiv-2101.11507».TwoStepCompactWitnessGroup`.

Third, we construct `Papers.«arxiv-2101.11507».IndiscreteGL2F2`, equipping
`(Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ` with the indiscrete topology `⊤`. This forms a compact
topological group failing only `[T2Space]` whose `2`-step nilpotent law locus has normalized Haar
probability measure `1 > 0` (since the Borel σ-algebra of an indiscrete space is `{∅, Set.univ}`),
yet which admits no open nilpotent subgroup, establishing sharpness of the standing Hausdorff
hypothesis.

## Main declarations

- `Papers.«arxiv-2101.11507».heisenbergF2Subgroup`,
  `Papers.«arxiv-2101.11507».heisenbergF2Subgroup_def`,
  `Papers.«arxiv-2101.11507».mem_heisenbergF2Subgroup_iff`: the subgroup of upper unitriangular
  `3 × 3` matrices over `ZMod 2` in `(Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ`.
- `Papers.«arxiv-2101.11507».invComm_invComm_heisenbergF2Subgroup_eq_one`,
  `Papers.«arxiv-2101.11507».not_isMulCommutative_heisenbergF2Subgroup`,
  `Papers.«arxiv-2101.11507».isNilpotent_heisenbergF2Subgroup`,
  `Papers.«arxiv-2101.11507».nilpotencyClass_heisenbergF2Subgroup`: exact `2`-step nilpotency and
  non-commutativity of `Papers.«arxiv-2101.11507».heisenbergF2Subgroup`.
- `Papers.«arxiv-2101.11507».not_isMulCommutative_of_isOpen_subgroup_pi_heisenbergF2`: absence of
  open commutative subgroups in the profinite power
  `ℕ → Papers.«arxiv-2101.11507».heisenbergF2Subgroup`.
- `Papers.«arxiv-2101.11507».TwoStepCompactWitnessGroup`,
  `Papers.«arxiv-2101.11507».twoStepCompactWitnessGroup_def`,
  `Papers.«arxiv-2101.11507».infinite_twoStepCompactWitnessGroup`,
  `Papers.«arxiv-2101.11507».not_totallyDisconnectedSpace_twoStepCompactWitnessGroup`,
  `Papers.«arxiv-2101.11507».not_isNilpotent_twoStepCompactWitnessGroup`,
  `Papers.«arxiv-2101.11507».not_isMulCommutative_of_isOpen_subgroup_twoStepCompactWitnessGroup`,
  `Papers.«arxiv-2101.11507».haarProbMeasure_nilpotentLawLocus_two_twoStepCompactWitnessGroup_pos`,
  and
`Papers.«arxiv-2101.11507».haarProbMeasure_nilpotentLawLocus_one_twoStepCompactWitnessGroup_eq_zero`
  give an intended-domain compact Hausdorff non-profinite, non-nilpotent witness separating `k = 1`
  from `k = 2`.
- `Papers.«arxiv-2101.11507».IndiscreteGL2F2`,
  `Papers.«arxiv-2101.11507».IndiscreteGL2F2.toUnitMulEquiv`,
  `Papers.«arxiv-2101.11507».not_t2Space_indiscreteGL2F2`,
  `Papers.«arxiv-2101.11507».not_isNilpotent_indiscreteGL2F2`,
  `Papers.«arxiv-2101.11507».haarProbMeasure_nilpotentLawLocus_two_indiscreteGL2F2_eq_one`,
  `Papers.«arxiv-2101.11507».haarProbMeasure_nilpotentLawLocus_two_indiscreteGL2F2_pos`,
  `Papers.«arxiv-2101.11507».not_exists_isOpen_isNilpotent_subgroup_indiscreteGL2F2`: non-Hausdorff
  compact topological group refuting the `k = 2` conclusion without `[T2Space]`.

## Source correspondence

`main.tex` (`arXiv:2101.11507v1`):
- Standing Hausdorff compact group convention (line 65, establishing that compact groups in the
  paper are Hausdorff) and sharpness of `[T2Space]` in Theorem 3.2 (lines 139–141):
  `Papers.«arxiv-2101.11507».IndiscreteGL2F2`,
  `Papers.«arxiv-2101.11507».IndiscreteGL2F2.toUnitMulEquiv`,
  `Papers.«arxiv-2101.11507».topologicalSpace_indiscreteGL2F2_def`,
  `Papers.«arxiv-2101.11507».not_t2Space_indiscreteGL2F2`,
  `Papers.«arxiv-2101.11507».not_isNilpotent_indiscreteGL2F2`,
  `Papers.«arxiv-2101.11507».haarProbMeasure_nilpotentLawLocus_two_indiscreteGL2F2_eq_one`,
  `Papers.«arxiv-2101.11507».haarProbMeasure_nilpotentLawLocus_two_indiscreteGL2F2_pos`,
  `Papers.«arxiv-2101.11507».not_exists_isOpen_isNilpotent_subgroup_indiscreteGL2F2`.
- Separation of Theorem 3.2 (`k = 2`, lines 71–75 and 139–158) from the `k = 1` Hofmann–Russo
  case and the totally disconnected (profinite) case of Question 1.1 (lines 67–75):
  `Papers.«arxiv-2101.11507».heisenbergF2Subgroup`,
  `Papers.«arxiv-2101.11507».heisenbergF2Subgroup_def`,
  `Papers.«arxiv-2101.11507».mem_heisenbergF2Subgroup_iff`,
  `Papers.«arxiv-2101.11507».invComm_invComm_heisenbergF2Subgroup_eq_one`,
  `Papers.«arxiv-2101.11507».not_isMulCommutative_heisenbergF2Subgroup`,
  `Papers.«arxiv-2101.11507».isNilpotent_heisenbergF2Subgroup`,
  `Papers.«arxiv-2101.11507».nilpotencyClass_heisenbergF2Subgroup`,
  `Papers.«arxiv-2101.11507».not_isMulCommutative_of_isOpen_subgroup_pi_heisenbergF2`,
  `Papers.«arxiv-2101.11507».TwoStepCompactWitnessGroup`,
  `Papers.«arxiv-2101.11507».twoStepCompactWitnessGroup_def`,
  `Papers.«arxiv-2101.11507».infinite_twoStepCompactWitnessGroup`,
  `Papers.«arxiv-2101.11507».not_totallyDisconnectedSpace_twoStepCompactWitnessGroup`,
  `Papers.«arxiv-2101.11507».not_isNilpotent_twoStepCompactWitnessGroup`,
  `Papers.«arxiv-2101.11507».not_isMulCommutative_of_isOpen_subgroup_twoStepCompactWitnessGroup`,
  `Papers.«arxiv-2101.11507».haarProbMeasure_nilpotentLawLocus_two_twoStepCompactWitnessGroup_pos`,
  and
`Papers.«arxiv-2101.11507».haarProbMeasure_nilpotentLawLocus_one_twoStepCompactWitnessGroup_eq_zero`
  for the `k = 1` vs. `k = 2` separation.
-/

public section

namespace Papers.arxiv_2101_11507

open Group TopologicalGroup

/-! ### 1. Upper unitriangular `3 × 3` Heisenberg subgroup over `ZMod 2` -/

/-- The finite Heisenberg subgroup of `(Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ`, consisting of all upper
unitriangular `3 × 3` matrices over `ZMod 2` (diagonal entries `1` and strictly lower-triangular
entries `0`). -/
def heisenbergF2Subgroup : Subgroup ((Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ) where
  carrier :=
    {u : (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ |
      u.val 0 0 = 1 ∧ u.val 1 1 = 1 ∧ u.val 2 2 = 1 ∧
        u.val 1 0 = 0 ∧ u.val 2 0 = 0 ∧ u.val 2 1 = 0}
  one_mem' := by
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> decide
  mul_mem' {u v} hu hv := by
    rcases hu with ⟨hu00, hu11, hu22, hu10, hu20, hu21⟩
    rcases hv with ⟨hv00, hv11, hv22, hv10, hv20, hv21⟩
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three,
      hu00, hu11, hu22, hu10, hu20, hu21, hv00, hv11, hv22, hv10, hv20, hv21,
      mul_zero, zero_mul, mul_one, add_zero, zero_add, and_self]
  inv_mem' {u} hu := by
    rcases hu with ⟨hu00, hu11, hu22, hu10, hu20, hu21⟩
    have hmul :
        ∀ i j : Fin 3, ((u⁻¹).val * u.val) i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j :=
      fun i j ↦ congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 2) ↦ M i j) u.inv_val
    have hw20 : (u⁻¹).val 2 0 = 0 := by
      have h := hmul 2 0
      simp only [Matrix.mul_apply, Fin.sum_univ_three, hu00, hu10, hu20, mul_one, mul_zero,
        add_zero] at h
      exact h
    have hw21 : (u⁻¹).val 2 1 = 0 := by
      have h := hmul 2 1
      simp only [Matrix.mul_apply, Fin.sum_univ_three, hw20, hu11, hu21, zero_mul, mul_one,
        mul_zero, zero_add, add_zero] at h
      exact h
    have hw22 : (u⁻¹).val 2 2 = 1 := by
      have h := hmul 2 2
      simp only [Matrix.mul_apply, Fin.sum_univ_three, hw20, hw21, hu22, zero_mul, mul_one,
        zero_add] at h
      exact h
    have hw10 : (u⁻¹).val 1 0 = 0 := by
      have h := hmul 1 0
      simp only [Matrix.mul_apply, Fin.sum_univ_three, hu00, hu10, hu20, mul_one, mul_zero,
        add_zero] at h
      exact h
    have hw11 : (u⁻¹).val 1 1 = 1 := by
      have h := hmul 1 1
      simp only [Matrix.mul_apply, Fin.sum_univ_three, hw10, hu11, hu21, zero_mul, mul_one,
        mul_zero, zero_add, add_zero] at h
      exact h
    have hw00 : (u⁻¹).val 0 0 = 1 := by
      have h := hmul 0 0
      simp only [Matrix.mul_apply, Fin.sum_univ_three, hu00, hu10, hu20, mul_one, mul_zero,
        add_zero] at h
      exact h
    exact ⟨hw00, hw11, hw22, hw10, hw20, hw21⟩

/-- Definitional equation for `heisenbergF2Subgroup` in terms of matrix entries. -/
theorem heisenbergF2Subgroup_def :
    (heisenbergF2Subgroup : Set ((Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ)) =
      {u : (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ |
        u.val 0 0 = 1 ∧ u.val 1 1 = 1 ∧ u.val 2 2 = 1 ∧
          u.val 1 0 = 0 ∧ u.val 2 0 = 0 ∧ u.val 2 1 = 0} := by
  rfl

/-- Membership in `heisenbergF2Subgroup` holds iff all diagonal entries equal `1` and all
strictly lower-triangular entries equal `0`. -/
@[simp, grind =]
theorem mem_heisenbergF2Subgroup_iff {u : (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ} :
    u ∈ heisenbergF2Subgroup ↔
      u.val 0 0 = 1 ∧ u.val 1 1 = 1 ∧ u.val 2 2 = 1 ∧
        u.val 1 0 = 0 ∧ u.val 2 0 = 0 ∧ u.val 2 1 = 0 :=
  Iff.rfl

private def heisenbergF2Entry01Hom : heisenbergF2Subgroup →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (u.1.val 0 1)
  map_one' := by
    change Multiplicative.ofAdd ((1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 1) = 1
    decide
  map_mul' u v := by
    rcases u.2 with ⟨hu00, _, _, _, _, _⟩
    rcases v.2 with ⟨_, hv11, _, _, _, hv21⟩
    rw [← ofAdd_add]
    congr 1
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three,
      hu00, hv11, hv21, one_mul, mul_one, mul_zero, add_zero]
    exact add_comm _ _

private def heisenbergF2Entry12Hom : heisenbergF2Subgroup →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (u.1.val 1 2)
  map_one' := by
    change Multiplicative.ofAdd ((1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 1 2) = 1
    decide
  map_mul' u v := by
    rcases u.2 with ⟨_, hu11, _, hu10, _, _⟩
    rcases v.2 with ⟨_, _, hv22, _, _, _⟩
    rw [← ofAdd_add]
    congr 1
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three,
      hu10, hu11, hv22, zero_mul, one_mul, mul_one, zero_add]
    exact add_comm _ _

/-- Every `3`-fold left-normed commutator `[[a, b], c]` in `heisenbergF2Subgroup` is `1`: the
commutator `[a, b]` has superdiagonal entries `(0, 1)` and `(1, 2)` equal to `0`, and therefore
lies in the center of `heisenbergF2Subgroup`. -/
theorem invComm_invComm_heisenbergF2Subgroup_eq_one (a b c : heisenbergF2Subgroup) :
    invComm (invComm a b) c = 1 := by
  set x : heisenbergF2Subgroup := invComm a b
  have hx01 : x.1.val 0 1 = 0 := by
    have hmap : heisenbergF2Entry01Hom x = 1 := by
      rw [heisenbergF2Entry01Hom.map_invComm]
      exact invComm_eq_one_iff.mpr (mul_comm _ _)
    exact Multiplicative.toAdd.injective hmap
  have hx12 : x.1.val 1 2 = 0 := by
    have hmap : heisenbergF2Entry12Hom x = 1 := by
      rw [heisenbergF2Entry12Hom.map_invComm]
      exact invComm_eq_one_iff.mpr (mul_comm _ _)
    exact Multiplicative.toAdd.injective hmap
  rcases x.2 with ⟨hx00, hx11, hx22, hx10, hx20, hx21⟩
  rcases c.2 with ⟨hc00, hc11, hc22, hc10, hc20, hc21⟩
  rw [invComm_eq_one_iff]
  apply Subtype.ext
  apply Units.ext
  ext i j
  simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hx00, hx11, hx22, hx10, hx20, hx21,
      hx01, hx12, hc00, hc11, hc22, hc10, hc20, hc21, mul_zero, zero_mul, mul_one, one_mul,
      add_zero, zero_add]
  exact add_comm _ _

private def heisenbergF2Transvection01 : heisenbergF2Subgroup :=
  ⟨{ val := Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
     inv := Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
     val_inv := by
       ext i j
       fin_cases i <;> fin_cases j <;> decide
     inv_val := by
       ext i j
       fin_cases i <;> fin_cases j <;> decide },
    by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide⟩

private def heisenbergF2Transvection12 : heisenbergF2Subgroup :=
  ⟨{ val := Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 2 then 1 else 0
     inv := Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 2 then 1 else 0
     val_inv := by
       ext i j
       fin_cases i <;> fin_cases j <;> decide
     inv_val := by
       ext i j
       fin_cases i <;> fin_cases j <;> decide },
    by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide⟩

private lemma heisenbergF2Transvection01_mul_12_ne :
    heisenbergF2Transvection01 * heisenbergF2Transvection12 ≠
      heisenbergF2Transvection12 * heisenbergF2Transvection01 := by
  intro hcomm
  have hentry :
      (heisenbergF2Transvection01 * heisenbergF2Transvection12).1.val 0 2 =
        (heisenbergF2Transvection12 * heisenbergF2Transvection01).1.val 0 2 :=
    congrArg (fun u : heisenbergF2Subgroup ↦ u.1.val 0 2) hcomm
  revert hentry
  decide

private lemma heisenbergF2Transvection01_ne_one : heisenbergF2Transvection01 ≠ 1 := by
  intro hone
  have hentry : heisenbergF2Transvection01.1.val 0 1 = (1 : heisenbergF2Subgroup).1.val 0 1 :=
    congrArg (fun u : heisenbergF2Subgroup ↦ u.1.val 0 1) hone
  revert hentry
  decide

/-- `heisenbergF2Subgroup` is not commutative: the elementary upper transvections at entries
`(0, 1)` and `(1, 2)` have distinct products at entry `(0, 2)`. -/
theorem not_isMulCommutative_heisenbergF2Subgroup : ¬ IsMulCommutative heisenbergF2Subgroup :=
  fun hComm ↦ heisenbergF2Transvection01_mul_12_ne (hComm.is_comm.comm _ _)

/-- `heisenbergF2Subgroup` is a nilpotent group. -/
scoped instance isNilpotent_heisenbergF2Subgroup : Group.IsNilpotent heisenbergF2Subgroup :=
  ((isNilpotent_and_nilpotencyClass_le_iff_forall_leftIteratedInvComm_eq_one
    heisenbergF2Subgroup 2).mpr fun x ↦ by
      rw [leftIteratedInvComm_two]
      exact invComm_invComm_heisenbergF2Subgroup_eq_one (x 0) (x 1) (x 2)).1

/-- `heisenbergF2Subgroup` has exact nilpotency class `2`. -/
@[simp]
theorem nilpotencyClass_heisenbergF2Subgroup :
    Group.nilpotencyClass heisenbergF2Subgroup = 2 := by
  have hle2 : Group.nilpotencyClass heisenbergF2Subgroup ≤ 2 :=
    ((isNilpotent_and_nilpotencyClass_le_iff_forall_leftIteratedInvComm_eq_one
      heisenbergF2Subgroup 2).mpr fun x ↦ by
        rw [leftIteratedInvComm_two]
        exact invComm_invComm_heisenbergF2Subgroup_eq_one (x 0) (x 1) (x 2)).2
  have hnot1 : ¬ Group.nilpotencyClass heisenbergF2Subgroup ≤ 1 := fun hle1 ↦
    not_isMulCommutative_heisenbergF2Subgroup
      (Group.IsNilpotent.nilpotencyClass_le_one_iff.mp hle1)
  omega

/-! ### 2. Absence of open commutative subgroups in `ℕ → heisenbergF2Subgroup` -/

/-- No open subgroup of the countable Cartesian power `ℕ → heisenbergF2Subgroup` is
commutative: every open identity neighborhood leaves a coordinate `n₀ : ℕ` unconstrained, so the
subgroup contains a non-commuting pair supported at `n₀`. -/
theorem not_isMulCommutative_of_isOpen_subgroup_pi_heisenbergF2
    (K : Subgroup (ℕ → heisenbergF2Subgroup))
    (hK : IsOpen (K : Set (ℕ → heisenbergF2Subgroup))) :
    ¬ IsMulCommutative K := by
  intro hComm
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hK 1 K.one_mem
  set n₀ : ℕ := I.sup id + 1
  have hn₀ : n₀ ∉ I := by
    intro hn₀I
    have hle : n₀ ≤ I.sup id := Finset.le_sup (f := id) hn₀I
    omega
  let f₁ : ℕ → heisenbergF2Subgroup := Pi.mulSingle n₀ heisenbergF2Transvection01
  let f₂ : ℕ → heisenbergF2Subgroup := Pi.mulSingle n₀ heisenbergF2Transvection12
  have hf₁ : f₁ ∈ K := by
    apply hsub
    intro i hi
    have hine : i ≠ n₀ := fun h ↦ hn₀ (h ▸ hi)
    change f₁ i ∈ u i
    dsimp only [f₁]
    rw [Pi.mulSingle_eq_of_ne hine]
    exact (hu i hi).2
  have hf₂ : f₂ ∈ K := by
    apply hsub
    intro i hi
    have hine : i ≠ n₀ := fun h ↦ hn₀ (h ▸ hi)
    change f₂ i ∈ u i
    dsimp only [f₂]
    rw [Pi.mulSingle_eq_of_ne hine]
    exact (hu i hi).2
  have hprod : (⟨f₁, hf₁⟩ : K) * ⟨f₂, hf₂⟩ = ⟨f₂, hf₂⟩ * ⟨f₁, hf₁⟩ :=
    hComm.is_comm.comm _ _
  have hat : (f₁ * f₂) n₀ = (f₂ * f₁) n₀ :=
    congr_fun (congrArg Subtype.val hprod) n₀
  simp only [Pi.mul_apply, f₁, f₂, Pi.mulSingle_eq_same] at hat
  exact heisenbergF2Transvection01_mul_12_ne hat

/-! ### 3. Intended-domain compact Hausdorff witness `TwoStepCompactWitnessGroup` -/

private def gl2F2TransvectionUpper : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ where
  val := Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  inv := Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide

private def gl2F2TransvectionLower : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ where
  val := Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then 1 else 0
  inv := Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then 1 else 0
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide

private lemma gl2F2TransvectionUpper_ne_one : gl2F2TransvectionUpper ≠ 1 := by
  intro hone
  have hentry : gl2F2TransvectionUpper.val 0 1 = (1 : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ).val 0 1 :=
    congrArg (fun u : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ ↦ u.val 0 1) hone
  revert hentry
  decide

private lemma not_isNilpotent_gl2F2 :
    ¬ Group.IsNilpotent ((Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) := by
  intro hNil
  let A := gl2F2TransvectionUpper
  let C := gl2F2TransvectionUpper * gl2F2TransvectionLower
  have hA2 : A ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hC3 : C ^ 3 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hcop : (orderOf A).Coprime (orderOf C) :=
    Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hA2) <|
      Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hC3) (by decide)
  have hcomm : A * C = C * A := Group.IsNilpotent.commute_of_orderOf_coprime hcop
  have hval : ((A * C : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ).val) 0 0 =
      ((C * A : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ).val) 0 0 :=
    congrArg (fun u : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ ↦ u.val 0 0) hcomm
  revert hval
  decide

/-- Canonical compact Hausdorff benchmark group
`Multiplicative (AddCircle (1 : ℝ)) × (ℕ → heisenbergF2Subgroup) ×
(Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ`: an infinite, non-nilpotent, non-totally-disconnected compact
Hausdorff group whose `1`-step nilpotent law locus has Haar measure `0` while its `2`-step nilpotent
law locus has strictly positive Haar measure. -/
abbrev TwoStepCompactWitnessGroup : Type :=
  Multiplicative (AddCircle (1 : ℝ)) × (ℕ → heisenbergF2Subgroup) ×
    (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ

/-- Definitional equation for `TwoStepCompactWitnessGroup`. -/
theorem twoStepCompactWitnessGroup_def :
    TwoStepCompactWitnessGroup =
      (Multiplicative (AddCircle (1 : ℝ)) × (ℕ → heisenbergF2Subgroup) ×
        (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) :=
  rfl

/-- `TwoStepCompactWitnessGroup` is infinite. -/
scoped instance infinite_twoStepCompactWitnessGroup : Infinite TwoStepCompactWitnessGroup := by
  let emb : ℕ → ℕ → heisenbergF2Subgroup :=
    fun n ↦ Pi.mulSingle n heisenbergF2Transvection01
  refine Infinite.of_injective
    (fun n : ℕ ↦ ((1 : Multiplicative (AddCircle (1 : ℝ))), emb n,
      (1 : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ)))
    fun m n hmn ↦ ?_
  by_contra hne
  have hpi : emb m = emb n := congrArg (fun x : TwoStepCompactWitnessGroup ↦ x.2.1) hmn
  have hat : emb m m = emb n m := congr_fun hpi m
  dsimp only [emb] at hat
  rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne] at hat
  exact heisenbergF2Transvection01_ne_one hat

/-- `TwoStepCompactWitnessGroup` is not totally disconnected because it contains a homeomorphic copy
of the connected nontrivial circle `AddCircle (1 : ℝ)`. -/
theorem not_totallyDisconnectedSpace_twoStepCompactWitnessGroup :
    ¬ TotallyDisconnectedSpace TwoStepCompactWitnessGroup := by
  intro hTD
  let ι : ℝ → TwoStepCompactWitnessGroup := fun r ↦
    (Multiplicative.ofAdd ((r : AddCircle (1 : ℝ))), 1, 1)
  have hcont : Continuous ι :=
    (continuous_ofAdd.comp (AddCircle.continuous_mk' 1)).prodMk
      (continuous_const.prodMk continuous_const)
  have hpre : IsPreconnected (Set.range ι) := isPreconnected_range hcont
  have hsub : (Set.range ι).Subsingleton :=
    hTD.isTotallyDisconnected_univ (Set.range ι) (Set.subset_univ _) hpre
  have heq : ι (1 / 2 : ℝ) = ι (1 : ℝ) := hsub ⟨1 / 2, rfl⟩ ⟨1, rfl⟩
  have hcoe : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((1 : ℝ) : AddCircle (1 : ℝ)) :=
    Multiplicative.toAdd.injective (congrArg Prod.fst heq)
  have hIhalf : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) (0 + 1) := ⟨by norm_num, by norm_num⟩
  have hIone : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) (0 + 1) := ⟨by norm_num, by norm_num⟩
  have hreal : (1 / 2 : ℝ) = 1 := (AddCircle.coe_eq_coe_iff_of_mem_Ioc hIhalf hIone).mp hcoe
  norm_num at hreal

/-- `TwoStepCompactWitnessGroup` is not nilpotent because its projection onto
`(Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ` is surjective. -/
theorem not_isNilpotent_twoStepCompactWitnessGroup :
    ¬ Group.IsNilpotent TwoStepCompactWitnessGroup := by
  intro hNil
  let π : TwoStepCompactWitnessGroup →* (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ :=
    (MonoidHom.snd _ _).comp (MonoidHom.snd _ _)
  have hsurj : Function.Surjective π := fun g ↦ ⟨(1, 1, g), rfl⟩
  exact not_isNilpotent_gl2F2 (Group.nilpotent_of_surjective π hsurj)

/-- Every open subgroup of `TwoStepCompactWitnessGroup` is non-commutative: pulling back along the
continuous monoid embedding `f ↦ (1, f, 1)` produces an open subgroup of
`ℕ → heisenbergF2Subgroup`. -/
theorem not_isMulCommutative_of_isOpen_subgroup_twoStepCompactWitnessGroup
    (K : Subgroup TwoStepCompactWitnessGroup)
    (hK : IsOpen (K : Set TwoStepCompactWitnessGroup)) :
    ¬ IsMulCommutative K := by
  intro hComm
  let j : (ℕ → heisenbergF2Subgroup) →* TwoStepCompactWitnessGroup :=
    { toFun := fun f ↦ (1, f, 1)
      map_one' := rfl
      map_mul' := fun f g ↦ by ext <;> simp }
  have hj_cont : Continuous j :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hj_inj : Function.Injective j := fun f g hfg ↦
    congrArg (fun x : TwoStepCompactWitnessGroup ↦ x.2.1) hfg
  have hKo : IsOpen ((K.comap j : Subgroup (ℕ → heisenbergF2Subgroup)) :
      Set (ℕ → heisenbergF2Subgroup)) := hK.preimage hj_cont
  have hKcomm : IsMulCommutative (K.comap j) :=
    ⟨⟨fun a b ↦ by
      apply Subtype.ext
      apply hj_inj
      rw [Subgroup.coe_mul, Subgroup.coe_mul, j.map_mul, j.map_mul]
      exact congrArg Subtype.val
        (hComm.is_comm.comm (⟨j a.1, a.2⟩ : K) (⟨j b.1, b.2⟩ : K))⟩⟩
  exact not_isMulCommutative_of_isOpen_subgroup_pi_heisenbergF2 (K.comap j) hKo hKcomm

/-- The `1`-step commuting-pair locus `nilpotentLawLocus TwoStepCompactWitnessGroup 1` has
normalized Haar probability measure `0` in `Fin 2 → TwoStepCompactWitnessGroup`. -/
theorem haarProbMeasure_nilpotentLawLocus_one_twoStepCompactWitnessGroup_eq_zero :
    haarProbMeasure (Fin 2 → TwoStepCompactWitnessGroup)
      (nilpotentLawLocus TwoStepCompactWitnessGroup 1) = 0 := by
  by_contra hne
  have hpos :
      0 < haarProbMeasure (Fin 2 → TwoStepCompactWitnessGroup)
        (nilpotentLawLocus TwoStepCompactWitnessGroup 1) :=
    pos_iff_ne_zero.mpr hne
  obtain ⟨H, hHo, hHnil, hHcl⟩ := nilpotentLawQuestionFor_one TwoStepCompactWitnessGroup hpos
  have hHcomm : IsMulCommutative H := Group.IsNilpotent.nilpotencyClass_le_one_iff.mp hHcl
  exact not_isMulCommutative_of_isOpen_subgroup_twoStepCompactWitnessGroup H hHo hHcomm

/-- The `2`-step nilpotent law locus `nilpotentLawLocus TwoStepCompactWitnessGroup 2` has strictly
positive normalized Haar probability measure in `Fin 3 → TwoStepCompactWitnessGroup`. -/
theorem haarProbMeasure_nilpotentLawLocus_two_twoStepCompactWitnessGroup_pos :
    0 < haarProbMeasure (Fin 3 → TwoStepCompactWitnessGroup)
      (nilpotentLawLocus TwoStepCompactWitnessGroup 2) := by
  have hDiscUnits : DiscreteTopology ((Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) :=
    Units.isEmbedding_embedProduct.discreteTopology
  set S : Set TwoStepCompactWitnessGroup :=
    Set.univ ×ˢ (Set.univ ×ˢ {(1 : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ)})
  have hSo : IsOpen S := isOpen_univ.prod (isOpen_univ.prod (isOpen_discrete _))
  have hUo : IsOpen (Set.pi Set.univ fun _ : Fin 3 ↦ S) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ hSo
  have hUne : (Set.pi Set.univ fun _ : Fin 3 ↦ S).Nonempty :=
    ⟨1, fun _ _ ↦ ⟨trivial, trivial, rfl⟩⟩
  have hUsub :
      (Set.pi Set.univ fun _ : Fin 3 ↦ S) ⊆ nilpotentLawLocus TwoStepCompactWitnessGroup 2 := by
    intro x hx
    rcases hx 0 trivial with ⟨_, _, hx0⟩
    rcases hx 1 trivial with ⟨_, _, hx1⟩
    rcases hx 2 trivial with ⟨_, _, hx2⟩
    rw [mem_nilpotentLawLocus_iff, Group.leftIteratedInvComm_two]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (MonoidHom.fst _ _) (Group.invComm (Group.invComm (x 0) (x 1)) (x 2)) = 1
      rw [MonoidHom.map_invComm, MonoidHom.map_invComm]
      exact Group.invComm_eq_one_iff.mpr (mul_comm _ _)
    · funext n
      change (Pi.evalMonoidHom (fun _ : ℕ ↦ heisenbergF2Subgroup) n)
        ((MonoidHom.fst _ _) ((MonoidHom.snd _ _)
          (Group.invComm (Group.invComm (x 0) (x 1)) (x 2)))) = 1
      simp only [MonoidHom.map_invComm]
      exact invComm_invComm_heisenbergF2Subgroup_eq_one _ _ _
    · change (MonoidHom.snd _ _) ((MonoidHom.snd _ _)
        (Group.invComm (Group.invComm (x 0) (x 1)) (x 2))) = 1
      simp only [MonoidHom.map_invComm]
      change Group.invComm (Group.invComm (x 0).2.2 (x 1).2.2) (x 2).2.2 = 1
      rw [hx0, hx1, hx2, Group.invComm_one_left, Group.invComm_one_left]
  exact (haarProbMeasure_pos_of_isOpen hUo hUne).trans_le (haarProbMeasure_mono hUsub)

/-! ### 4. Sharpness of `[T2Space]` via indiscrete `GL₂(𝔽₂)` -/

/-- Dedicated topological group carrier equipping `(Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ` with the
indiscrete topology `⊤`. It is a compact topological group failing only `[T2Space]`. -/
@[ext]
structure IndiscreteGL2F2 : Type where
  /-- The underlying `2 × 2` invertible matrix over `ZMod 2`. -/
  toUnit : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ

/-- Group structure on `IndiscreteGL2F2` transferred from `(Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ`. -/
instance instGroupIndiscreteGL2F2 : Group IndiscreteGL2F2 where
  one := ⟨1⟩
  mul a b := ⟨a.toUnit * b.toUnit⟩
  inv a := ⟨a.toUnit⁻¹⟩
  one_mul a := IndiscreteGL2F2.ext (one_mul a.toUnit)
  mul_one a := IndiscreteGL2F2.ext (mul_one a.toUnit)
  mul_assoc a b c := IndiscreteGL2F2.ext (mul_assoc a.toUnit b.toUnit c.toUnit)
  inv_mul_cancel a := IndiscreteGL2F2.ext (inv_mul_cancel a.toUnit)

/-- Underlying unit of `(1 : IndiscreteGL2F2)` is `1`. -/
@[simp, grind =]
theorem IndiscreteGL2F2.toUnit_one : (1 : IndiscreteGL2F2).toUnit = 1 :=
  rfl

/-- `IndiscreteGL2F2.toUnit` preserves multiplication. -/
@[simp, grind =]
theorem IndiscreteGL2F2.toUnit_mul (a b : IndiscreteGL2F2) :
    (a * b).toUnit = a.toUnit * b.toUnit :=
  rfl

/-- `IndiscreteGL2F2.toUnit` preserves group inversion. -/
@[simp, grind =]
theorem IndiscreteGL2F2.toUnit_inv (a : IndiscreteGL2F2) :
    (a⁻¹).toUnit = a.toUnit⁻¹ :=
  rfl

/-- Canonical multiplicative equivalence between `IndiscreteGL2F2` and
`(Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ`. -/
def IndiscreteGL2F2.toUnitMulEquiv :
    IndiscreteGL2F2 ≃* (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ where
  toFun := IndiscreteGL2F2.toUnit
  invFun u := ⟨u⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation formula for `IndiscreteGL2F2.toUnitMulEquiv`. -/
@[simp, grind =]
theorem IndiscreteGL2F2.toUnitMulEquiv_apply (a : IndiscreteGL2F2) :
    IndiscreteGL2F2.toUnitMulEquiv a = a.toUnit := by
  rfl

/-- Evaluation formula for `IndiscreteGL2F2.toUnitMulEquiv.symm`. -/
@[simp, grind =]
theorem IndiscreteGL2F2.toUnitMulEquiv_symm_apply (u : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) :
    IndiscreteGL2F2.toUnitMulEquiv.symm u = ⟨u⟩ := by
  rfl

/-- Indiscrete topology `⊤` on `IndiscreteGL2F2`, under which the only open sets are `∅` and
`Set.univ`. -/
instance instTopologicalSpaceIndiscreteGL2F2 : TopologicalSpace IndiscreteGL2F2 :=
  ⊤

/-- Definitional equation for the indiscrete topology on `IndiscreteGL2F2`. -/
theorem topologicalSpace_indiscreteGL2F2_def :
    (instTopologicalSpaceIndiscreteGL2F2 : TopologicalSpace IndiscreteGL2F2) = ⊤ :=
  rfl

/-- `IndiscreteGL2F2` carries the indiscrete topology, from which Mathlib synthesizes both
`CompactSpace IndiscreteGL2F2` and `IsTopologicalGroup IndiscreteGL2F2`. -/
instance instIndiscreteTopologyIndiscreteGL2F2 : IndiscreteTopology IndiscreteGL2F2 :=
  ⟨rfl⟩

/-- `IndiscreteGL2F2` is not a Hausdorff (`T2Space`) topological space. -/
theorem not_t2Space_indiscreteGL2F2 : ¬ T2Space IndiscreteGL2F2 := by
  intro hT2
  have hcl : IsClosed ({(1 : IndiscreteGL2F2)} : Set IndiscreteGL2F2) := isClosed_singleton
  rcases IndiscreteTopology.isClosed_iff _ |>.mp hcl with hempty | huniv
  · exact Set.singleton_nonempty (1 : IndiscreteGL2F2) |>.ne_empty hempty
  · have hmem : (⟨gl2F2TransvectionUpper⟩ : IndiscreteGL2F2) ∈
        ({(1 : IndiscreteGL2F2)} : Set IndiscreteGL2F2) := by
      rw [huniv]
      trivial
    exact gl2F2TransvectionUpper_ne_one (congrArg IndiscreteGL2F2.toUnit hmem)

/-- `IndiscreteGL2F2` is not a nilpotent group. -/
theorem not_isNilpotent_indiscreteGL2F2 : ¬ Group.IsNilpotent IndiscreteGL2F2 := fun hNil ↦
  not_isNilpotent_gl2F2 <|
    Group.nilpotent_of_surjective (h := hNil) IndiscreteGL2F2.toUnitMulEquiv.toMonoidHom
      IndiscreteGL2F2.toUnitMulEquiv.surjective

private lemma borel_eq_bot_of_indiscreteTopology (X : Type*) [TopologicalSpace X]
    [IndiscreteTopology X] : borel X = ⊥ := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun U hU ↦ ?_) bot_le
  exact MeasurableSpace.measurableSet_bot_iff.mpr ((IndiscreteTopology.isOpen_iff U).mp hU)

/-- On the indiscrete compact topological group `IndiscreteGL2F2`, the `2`-step nilpotent law locus
`nilpotentLawLocus IndiscreteGL2F2 2` has normalized Haar outer probability measure `1`: it contains
`(1, 1, 1)`, and the only Borel superset of a nonempty subset in an indiscrete space is `Set.univ`.
-/
theorem haarProbMeasure_nilpotentLawLocus_two_indiscreteGL2F2_eq_one :
    haarProbMeasure (Fin 3 → IndiscreteGL2F2) (nilpotentLawLocus IndiscreteGL2F2 2) = 1 := by
  let X := Fin 3 → IndiscreteGL2F2
  let mX : MeasurableSpace X := borel X
  set μ : MeasureTheory.Measure X := haarProbMeasure X
  set A : Set X := nilpotentLawLocus IndiscreteGL2F2 2
  have h1A : (1 : X) ∈ A := by
    rw [mem_nilpotentLawLocus_iff, Group.leftIteratedInvComm_two]
    exact Group.invComm_one_right _
  have hm : MeasurableSet (MeasureTheory.toMeasurable μ A) :=
    MeasureTheory.measurableSet_toMeasurable μ A
  have hbot : mX = ⊥ := borel_eq_bot_of_indiscreteTopology X
  have hor : MeasureTheory.toMeasurable μ A = ∅ ∨ MeasureTheory.toMeasurable μ A = Set.univ := by
    rw [← MeasurableSpace.measurableSet_bot_iff, ← hbot]
    exact hm
  rcases hor with hempty | huniv
  · exfalso
    have hmem : (1 : X) ∈ MeasureTheory.toMeasurable μ A :=
      MeasureTheory.subset_toMeasurable μ A h1A
    rw [hempty] at hmem
    exact hmem
  · calc
      μ A = μ (MeasureTheory.toMeasurable μ A) := (MeasureTheory.measure_toMeasurable A).symm
      _ = μ Set.univ := by rw [huniv]
      _ = 1 := haarProbMeasure_univ X

/-- On the indiscrete compact topological group `IndiscreteGL2F2`, the `2`-step nilpotent law locus
`nilpotentLawLocus IndiscreteGL2F2 2` has strictly positive normalized Haar probability measure. -/
theorem haarProbMeasure_nilpotentLawLocus_two_indiscreteGL2F2_pos :
    0 < haarProbMeasure (Fin 3 → IndiscreteGL2F2) (nilpotentLawLocus IndiscreteGL2F2 2) := by
  rw [haarProbMeasure_nilpotentLawLocus_two_indiscreteGL2F2_eq_one]
  exact zero_lt_one

/-- `IndiscreteGL2F2` contains no open nilpotent subgroup: every open subgroup contains `1`, hence
equals `⊤` in the indiscrete topology, whereas `IndiscreteGL2F2` is isomorphic to `GL₂(𝔽₂)` and is
not nilpotent. -/
theorem not_exists_isOpen_isNilpotent_subgroup_indiscreteGL2F2 :
    ¬ ∃ H : Subgroup IndiscreteGL2F2, IsOpen (H : Set IndiscreteGL2F2) ∧ Group.IsNilpotent H := by
  rintro ⟨H, hHo, hHnil⟩
  rcases (IndiscreteTopology.isOpen_iff (H : Set IndiscreteGL2F2)).mp hHo with hempty | huniv
  · have h1 : (1 : IndiscreteGL2F2) ∈ (H : Set IndiscreteGL2F2) := H.one_mem
    rw [hempty] at h1
    exact h1
  · have htop : H = ⊤ := SetLike.ext' huniv
    subst htop
    exact not_isNilpotent_indiscreteGL2F2 (Group.isNilpotent_top.mp hHnil)

end Papers.arxiv_2101_11507
