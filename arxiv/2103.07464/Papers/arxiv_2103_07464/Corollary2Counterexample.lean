module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ualbai Umirbaev, Viktor Zhelyabin, "On the
   solvability of graded Novikov algebras", arXiv:2103.07464, https://arxiv.org/abs/2103.07464.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07464.CyclicGraded
public import Mathlib.Data.Rat.Defs
import PaperLib.Algebra.NonAssoc.LeftSymmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample to the Printed Corollary 2 Bound and Proposition 1 Witness

This module accompanies the formalization of Umirbaev–Zhelyabin (`arXiv:2103.07464`,
"On the solvability of graded Novikov algebras") under standard Lean axioms:

## Main declarations

- `Papers.arxiv_2103_07464.corollary2_sum_lt_n_counterexample`: over any field `K`, constructs
  a 4-dimensional `ZMod 4`-graded left Novikov `K`-algebra refuting the printed integer-sum
  inequality `i_1 + ... + i_k < n` in Corollary 2 (``, `main.tex:452-456`) for
  `n = 4`, `r = 1`, and `i = 2`.
- `Papers.arxiv_2103_07464.witness_proposition1_isRightNilpotent_of_graded_annihilated`:
  unconditional non-degenerate joint-hypothesis witness for Proposition 1
  (`isRightNilpotent_of_graded_annihilated`, ``, `main.tex:613-621`) on a
  non-commutative 3-dimensional `ZMod 4`-graded left Novikov `ℚ`-algebra.
-/

public section

namespace Papers.arxiv_2103_07464

open NonAssocAlgebra LeftNovikovRing
open scoped DirectSum

private theorem zmod4_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i; decide

/-! ### 1. Counterexample to the Printed Integer-Sum Bound in Corollary 2 -/

section Counterexample

private def counterexMul (K : Type*) [Field K] :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) where
  toFun u :=
    { toFun := fun v ↦ ![0, u 3 * v 2 - u 2 * v 3, 0, u 0 * v 2]
      map_add' := fun v w ↦ by
        ext k; fin_cases k
        · simp
        · simp; ring
        · simp
        · simp; ring
      map_smul' := fun c v ↦ by
        ext k; fin_cases k
        · simp
        · simp; ring
        · simp
        · simp; ring }
  map_add' u₁ u₂ := by
    ext v k; fin_cases k
    · simp
    · simp; ring
    · simp
    · simp; ring
  map_smul' c u := by
    ext v k; fin_cases k
    · simp
    · simp; ring
    · simp
    · simp; ring

private theorem counterexMul_apply {K : Type*} [Field K] (u v : Fin 4 → K) :
    counterexMul K u v = ![0, u 3 * v 2 - u 2 * v 3, 0, u 0 * v 2] :=
  rfl

private abbrev CounterexAlg (K : Type*) [Field K] :=
  LinearMap.BilinAlg (counterexMul K)

private theorem counterexMul_isLeftSymmetric (K : Type*) [Field K] :
    LinearMap.IsLeftSymmetric (counterexMul K) := by
  rw [LinearMap.isLeftSymmetric_iff]
  intro u v w
  ext k
  fin_cases k
  · simp [counterexMul_apply]
  · simp [counterexMul_apply]; ring
  · simp [counterexMul_apply]
  · simp [counterexMul_apply]

private instance instLeftNovikovRingCounterex (K : Type*) [Field K] :
    LeftNovikovRing (CounterexAlg K) :=
  { LinearMap.BilinAlg.leftPreLieRing (counterexMul_isLeftSymmetric K) with
    mul_right_comm' := fun x y z ↦ by
      ext k
      fin_cases k
      · simp [counterexMul_apply]
      · simp [counterexMul_apply]; ring
      · simp [counterexMul_apply]
      · simp [counterexMul_apply] }

private instance instLeftNovikovAlgebraCounterex (K : Type*) [Field K] :
    LeftNovikovAlgebra K (CounterexAlg K) where

private def counterexGrading (K : Type*) [Field K] (i : ZMod 4) :
    Submodule K (CounterexAlg K) :=
  match i.val with
  | 0 =>
    { carrier := {u | u.val 1 = 0 ∧ u.val 2 = 0 ∧ u.val 3 = 0}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦ by simp [hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2]
      smul_mem' := fun c {u} hu ↦ by simp [hu.1, hu.2.1, hu.2.2] }
  | 2 =>
    { carrier := {u | u.val 0 = 0 ∧ u.val 2 = 0 ∧ u.val 3 = 0}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦ by simp [hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2]
      smul_mem' := fun c {u} hu ↦ by simp [hu.1, hu.2.1, hu.2.2] }
  | 3 =>
    { carrier := {u | u.val 0 = 0 ∧ u.val 1 = 0}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦ by simp [hu.1, hu.2, hv.1, hv.2]
      smul_mem' := fun c {u} hu ↦ by simp [hu.1, hu.2] }
  | _ => ⊥

private theorem mem_counterexGrading_zero {K : Type*} [Field K] {u : CounterexAlg K} :
    u ∈ counterexGrading K 0 ↔ u.val 1 = 0 ∧ u.val 2 = 0 ∧ u.val 3 = 0 := Iff.rfl

private theorem counterexGrading_one {K : Type*} [Field K] :
    counterexGrading K 1 = ⊥ := rfl

private theorem mem_counterexGrading_two {K : Type*} [Field K] {u : CounterexAlg K} :
    u ∈ counterexGrading K 2 ↔ u.val 0 = 0 ∧ u.val 2 = 0 ∧ u.val 3 = 0 := Iff.rfl

private theorem mem_counterexGrading_three {K : Type*} [Field K] {u : CounterexAlg K} :
    u ∈ counterexGrading K 3 ↔ u.val 0 = 0 ∧ u.val 1 = 0 := Iff.rfl

private def counterexProj0 (K : Type*) [Field K] :
    CounterexAlg K →ₗ[K] counterexGrading K 0 where
  toFun u := ⟨⟨![u.val 0, 0, 0, 0]⟩, by simp [mem_counterexGrading_zero]⟩
  map_add' u v := by ext k; fin_cases k <;> simp
  map_smul' c u := by ext k; fin_cases k <;> simp

private def counterexProj2 (K : Type*) [Field K] :
    CounterexAlg K →ₗ[K] counterexGrading K 2 where
  toFun u := ⟨⟨![0, u.val 1, 0, 0]⟩, by simp [mem_counterexGrading_two]⟩
  map_add' u v := by ext k; fin_cases k <;> simp
  map_smul' c u := by ext k; fin_cases k <;> simp

private def counterexProj3 (K : Type*) [Field K] :
    CounterexAlg K →ₗ[K] counterexGrading K 3 where
  toFun u := ⟨⟨![0, 0, u.val 2, u.val 3]⟩, by simp [mem_counterexGrading_three]⟩
  map_add' u v := by ext k; fin_cases k <;> simp
  map_smul' c u := by ext k; fin_cases k <;> simp

private def counterexDecompMap (K : Type*) [Field K] :
    CounterexAlg K →ₗ[K] ⨁ i : ZMod 4, counterexGrading K i :=
  (DirectSum.lof K (ZMod 4) (fun i ↦ counterexGrading K i) 0).comp (counterexProj0 K) +
  (DirectSum.lof K (ZMod 4) (fun i ↦ counterexGrading K i) 2).comp (counterexProj2 K) +
  (DirectSum.lof K (ZMod 4) (fun i ↦ counterexGrading K i) 3).comp (counterexProj3 K)

private instance instDecompositionCounterex (K : Type*) [Field K] :
    DirectSum.Decomposition (counterexGrading K) :=
  DirectSum.Decomposition.ofLinearMap (counterexGrading K) (counterexDecompMap K)
    (by
      ext u k
      simp only [LinearMap.comp_apply, LinearMap.id_apply, counterexDecompMap,
        LinearMap.add_apply, map_add]
      fin_cases k <;> simp [counterexProj0, counterexProj2, counterexProj3])
    (by
      refine DirectSum.linearMap_ext _ fun i ↦ ?_
      ext x
      rcases zmod4_cases i with rfl | rfl | rfl | rfl
      · rcases x with ⟨u, hu⟩
        rw [mem_counterexGrading_zero] at hu
        have h2 : counterexProj2 K u = 0 := by
          ext k; fin_cases k <;> simp [counterexProj2, hu.1]
        have h3 : counterexProj3 K u = 0 := by
          ext k; fin_cases k <;> simp [counterexProj3, hu.2.1, hu.2.2]
        have h0 : counterexProj0 K u = ⟨u, hu⟩ := by
          ext k; fin_cases k <;> simp [counterexProj0, hu.1, hu.2.1, hu.2.2]
        simp [counterexDecompMap, h0, h2, h3]
      · have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot K).mp (by
          rw [← counterexGrading_one (K := K)]; exact x.2))
        subst hx0
        simp
      · rcases x with ⟨u, hu⟩
        rw [mem_counterexGrading_two] at hu
        have h0 : counterexProj0 K u = 0 := by
          ext k; fin_cases k <;> simp [counterexProj0, hu.1]
        have h3 : counterexProj3 K u = 0 := by
          ext k; fin_cases k <;> simp [counterexProj3, hu.2.1, hu.2.2]
        have h2 : counterexProj2 K u = ⟨u, hu⟩ := by
          ext k; fin_cases k <;> simp [counterexProj2, hu.1, hu.2.1, hu.2.2]
        simp [counterexDecompMap, h0, h2, h3]
      · rcases x with ⟨u, hu⟩
        rw [mem_counterexGrading_three] at hu
        have h0 : counterexProj0 K u = 0 := by
          ext k; fin_cases k <;> simp [counterexProj0, hu.1]
        have h2 : counterexProj2 K u = 0 := by
          ext k; fin_cases k <;> simp [counterexProj2, hu.2]
        have h3 : counterexProj3 K u = ⟨u, hu⟩ := by
          ext k; fin_cases k <;> simp [counterexProj3, hu.1, hu.2]
        simp [counterexDecompMap, h0, h2, h3])

private theorem counterex_mul_eq_zero_of_val23 {K : Type*} [Field K] {u v : CounterexAlg K}
    (hv2 : v.val 2 = 0) (hv3 : v.val 3 = 0) : u * v = 0 := by
  ext k
  fin_cases k <;> simp [counterexMul_apply, hv2, hv3]

private instance instGradedMulCounterex (K : Type*) [Field K] :
    SetLike.GradedMul (counterexGrading K) where
  mul_mem {i j u v} hu hv := by
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases j with rfl | rfl | rfl | rfl
    · rw [mem_counterexGrading_zero] at hv
      rw [counterex_mul_eq_zero_of_val23 hv.2.1 hv.2.2]; exact Submodule.zero_mem _
    · rw [counterexGrading_one, Submodule.mem_bot] at hv; subst hv; simp
    · rw [mem_counterexGrading_two] at hv
      rw [counterex_mul_eq_zero_of_val23 hv.2.1 hv.2.2]; exact Submodule.zero_mem _
    · rw [mem_counterexGrading_zero] at hu
      rw [show (0 : ZMod 4) + 3 = 3 by decide, mem_counterexGrading_three]
      simp [counterexMul_apply, hu.2.1, hu.2.2]
    · rw [counterexGrading_one, Submodule.mem_bot] at hu; subst hu; simp
    · rw [counterexGrading_one, Submodule.mem_bot] at hu; subst hu; simp
    · rw [counterexGrading_one, Submodule.mem_bot] at hu; subst hu; simp
    · rw [counterexGrading_one, Submodule.mem_bot] at hu; subst hu; simp
    · rw [mem_counterexGrading_zero] at hv
      rw [counterex_mul_eq_zero_of_val23 hv.2.1 hv.2.2]; exact Submodule.zero_mem _
    · rw [counterexGrading_one, Submodule.mem_bot] at hv; subst hv; simp
    · rw [mem_counterexGrading_two] at hv
      rw [counterex_mul_eq_zero_of_val23 hv.2.1 hv.2.2]; exact Submodule.zero_mem _
    · rw [mem_counterexGrading_two] at hu
      have hzero : u * v = 0 := by
        ext k; fin_cases k <;> simp [counterexMul_apply, hu.1, hu.2.1, hu.2.2]
      rw [hzero]; exact Submodule.zero_mem _
    · rw [mem_counterexGrading_zero] at hv
      rw [counterex_mul_eq_zero_of_val23 hv.2.1 hv.2.2]; exact Submodule.zero_mem _
    · rw [counterexGrading_one, Submodule.mem_bot] at hv; subst hv; simp
    · rw [mem_counterexGrading_two] at hv
      rw [counterex_mul_eq_zero_of_val23 hv.2.1 hv.2.2]; exact Submodule.zero_mem _
    · rw [mem_counterexGrading_three] at hu
      rw [show (3 : ZMod 4) + 3 = 2 by decide, mem_counterexGrading_two]
      simp [counterexMul_apply, hu.1]

private theorem counterex_rightNormedProd_zero {K : Type*} [Field K] (xs : List (CounterexAlg K)) :
    rightNormedProd (0 : CounterexAlg K) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [rightNormedProd_cons, zero_mul]; exact ih

/-- **Counterexample to the printed integer-sum bound in Corollary 2** (``,
`main.tex:452-456`): over any field `K`, for `n = 4`, `r = 1`, and `i = 2`, there exists a
`ZMod 4`-graded left Novikov `K`-algebra `N` such that `A^{\{1\}} ⊓ N_2` is not equal to
(in fact strictly contains) the `K`-span of right-normed products `a x_1 ... x_k` with
`a ∈ A^{[1]}`, `x_j ∈ N_{i_j}`, `0 ≤ i_j < 4`, `∑ i_j ≡ 2 [MOD 4]`, and `∑ i_j < 4`. -/
theorem corollary2_sum_lt_n_counterexample.{u} (K : Type u) [Field K] :
    ∃ (N : Type u) (_ : LeftNovikovRing N) (_ : LeftNovikovAlgebra K N)
      (𝒩 : ZMod 4 → Submodule K N) (_ : DirectSum.Decomposition 𝒩)
      (_ : SetLike.GradedMul 𝒩),
      subalgRightIdeal K (zeroSubalgebra K 𝒩) 1 ⊓ 𝒩 (2 : ZMod 4) ≠
        Submodule.span K {y : N | ∃ a ∈ subRightPower K (𝒩 0) 1,
          ∃ (xs : List N) (degs : List ℕ),
            (∀ d ∈ degs, d < 4) ∧
            List.Forall₂ (fun x d ↦ x ∈ 𝒩 (d : ZMod 4)) xs degs ∧
            degs.sum % 4 = 2 % 4 ∧
            degs.sum < 4 ∧
            y = rightNormedProd a xs} := by
  refine ⟨CounterexAlg K, instLeftNovikovRingCounterex K, instLeftNovikovAlgebraCounterex K,
    counterexGrading K, instDecompositionCounterex K, instGradedMulCounterex K, ?_⟩
  intro heq
  let a : CounterexAlg K := ⟨![1, 0, 0, 0]⟩
  let x : CounterexAlg K := ⟨![0, 0, 1, 0]⟩
  let z : CounterexAlg K := ⟨![0, 1, 0, 0]⟩
  have ha0 : a ∈ counterexGrading K 0 := by simp [a, mem_counterexGrading_zero]
  have hax_x : (a * x) * x = z := by
    ext k; fin_cases k <;> simp [a, x, z, counterexMul_apply]
  have hz_lhs : z ∈ subalgRightIdeal K (zeroSubalgebra K (counterexGrading K)) 1 ⊓
      counterexGrading K (2 : ZMod 4) := by
    refine ⟨?_, by simp [z, mem_counterexGrading_two]⟩
    rw [← hax_x]
    have ha_mem : a ∈ subalgRightIdeal K (zeroSubalgebra K (counterexGrading K)) 1 := by
      rw [subalgRightIdeal_succ, toSubmodule_zeroSubalgebra, subRightPower_one]
      exact le_rightIdealGen _ ha0
    exact isRightIdealSubmodule_subalgRightIdeal _ 1 _
      (isRightIdealSubmodule_subalgRightIdeal _ 1 _ ha_mem x) x
  have hspan_bot :
      Submodule.span K {y : CounterexAlg K | ∃ a' ∈ subRightPower K (counterexGrading K 0) 1,
        ∃ (xs : List (CounterexAlg K)) (degs : List ℕ),
          (∀ d ∈ degs, d < 4) ∧
          List.Forall₂ (fun u d ↦ u ∈ counterexGrading K (d : ZMod 4)) xs degs ∧
          degs.sum % 4 = 2 % 4 ∧
          degs.sum < 4 ∧
          y = rightNormedProd a' xs} ≤ ⊥ := by
    rw [Submodule.span_le]
    rintro y ⟨a', _, xs, degs, _, hxs, hmod, hlt, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot]
    have hsum2 : degs.sum = 2 := by omega
    cases degs with
    | nil => simp at hsum2
    | cons d degs' =>
      cases xs with
      | nil => simp at hxs
      | cons u xs' =>
        have hu : u ∈ counterexGrading K (d : ZMod 4) := by
          simpa using (List.forall₂_cons.mp hxs).1
        have hd_le : d ≤ 2 := by
          simp only [List.sum_cons] at hsum2
          omega
        have hu23 : u.val 2 = 0 ∧ u.val 3 = 0 := by
          have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
          rcases hd_cases with rfl | rfl | rfl
          · rw [Nat.cast_zero, mem_counterexGrading_zero] at hu; exact ⟨hu.2.1, hu.2.2⟩
          · rw [Nat.cast_one, counterexGrading_one, Submodule.mem_bot] at hu
            simp [hu]
          · rw [Nat.cast_ofNat, mem_counterexGrading_two] at hu; exact ⟨hu.2.1, hu.2.2⟩
        rw [rightNormedProd_cons, counterex_mul_eq_zero_of_val23 hu23.1 hu23.2,
          counterex_rightNormedProd_zero]
  rw [heq] at hz_lhs
  have hz0 : z = 0 := (Submodule.mem_bot K).mp (hspan_bot hz_lhs)
  have h10 : (1 : K) = 0 := congrArg (fun u : CounterexAlg K ↦ u.val 1) hz0
  exact one_ne_zero h10

end Counterexample

/-! ### 2. Unconditional Non-Degenerate Witness for Proposition 1 -/

section Proposition1Witness

private def prop1Mul :
    (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun u :=
    { toFun := fun v ↦ ![u 1 * v 2 - u 2 * v 1, 0, 0]
      map_add' := fun v w ↦ by
        ext k; fin_cases k
        · simp; ring
        · simp
        · simp
      map_smul' := fun c v ↦ by
        ext k; fin_cases k
        · simp; ring
        · simp
        · simp }
  map_add' u₁ u₂ := by
    ext v k; fin_cases k
    · simp; ring
    · simp
    · simp
  map_smul' c u := by
    ext v k; fin_cases k
    · simp; ring
    · simp
    · simp

private theorem prop1Mul_apply (u v : Fin 3 → ℚ) :
    prop1Mul u v = ![u 1 * v 2 - u 2 * v 1, 0, 0] :=
  rfl

private abbrev Prop1Alg := LinearMap.BilinAlg prop1Mul

private theorem prop1Mul_isLeftSymmetric :
    LinearMap.IsLeftSymmetric prop1Mul := by
  rw [LinearMap.isLeftSymmetric_iff]
  intro u v w
  ext k
  fin_cases k <;> simp [prop1Mul_apply]

private instance instLeftNovikovRingProp1 : LeftNovikovRing Prop1Alg :=
  { LinearMap.BilinAlg.leftPreLieRing prop1Mul_isLeftSymmetric with
    mul_right_comm' := fun x y z ↦ by
      ext k
      fin_cases k <;> simp [prop1Mul_apply] }

private instance instLeftNovikovAlgebraProp1 : LeftNovikovAlgebra ℚ Prop1Alg where

private def prop1Grading (i : ZMod 4) : Submodule ℚ Prop1Alg :=
  match i.val with
  | 0 =>
    { carrier := {u | u.val 1 = 0 ∧ u.val 2 = 0}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦ by simp [hu.1, hu.2, hv.1, hv.2]
      smul_mem' := fun c {u} hu ↦ by simp [hu.1, hu.2] }
  | 1 =>
    { carrier := {u | u.val 0 = 0 ∧ u.val 2 = 0}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦ by simp [hu.1, hu.2, hv.1, hv.2]
      smul_mem' := fun c {u} hu ↦ by simp [hu.1, hu.2] }
  | 3 =>
    { carrier := {u | u.val 0 = 0 ∧ u.val 1 = 0}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦ by simp [hu.1, hu.2, hv.1, hv.2]
      smul_mem' := fun c {u} hu ↦ by simp [hu.1, hu.2] }
  | _ => ⊥

private theorem mem_prop1Grading_zero {u : Prop1Alg} :
    u ∈ prop1Grading 0 ↔ u.val 1 = 0 ∧ u.val 2 = 0 := Iff.rfl

private theorem mem_prop1Grading_one {u : Prop1Alg} :
    u ∈ prop1Grading 1 ↔ u.val 0 = 0 ∧ u.val 2 = 0 := Iff.rfl

private theorem prop1Grading_two : prop1Grading 2 = ⊥ := rfl

private theorem mem_prop1Grading_three {u : Prop1Alg} :
    u ∈ prop1Grading 3 ↔ u.val 0 = 0 ∧ u.val 1 = 0 := Iff.rfl

private def prop1Proj0 : Prop1Alg →ₗ[ℚ] prop1Grading 0 where
  toFun u := ⟨⟨![u.val 0, 0, 0]⟩, by simp [mem_prop1Grading_zero]⟩
  map_add' u v := by ext k; fin_cases k <;> simp
  map_smul' c u := by ext k; fin_cases k <;> simp

private def prop1Proj1 : Prop1Alg →ₗ[ℚ] prop1Grading 1 where
  toFun u := ⟨⟨![0, u.val 1, 0]⟩, by simp [mem_prop1Grading_one]⟩
  map_add' u v := by ext k; fin_cases k <;> simp
  map_smul' c u := by ext k; fin_cases k <;> simp

private def prop1Proj3 : Prop1Alg →ₗ[ℚ] prop1Grading 3 where
  toFun u := ⟨⟨![0, 0, u.val 2]⟩, by simp [mem_prop1Grading_three]⟩
  map_add' u v := by ext k; fin_cases k <;> simp
  map_smul' c u := by ext k; fin_cases k <;> simp

private def prop1DecompMap : Prop1Alg →ₗ[ℚ] ⨁ i : ZMod 4, prop1Grading i :=
  (DirectSum.lof ℚ (ZMod 4) (fun i ↦ prop1Grading i) 0).comp prop1Proj0 +
  (DirectSum.lof ℚ (ZMod 4) (fun i ↦ prop1Grading i) 1).comp prop1Proj1 +
  (DirectSum.lof ℚ (ZMod 4) (fun i ↦ prop1Grading i) 3).comp prop1Proj3

private instance instDecompositionProp1 : DirectSum.Decomposition prop1Grading :=
  DirectSum.Decomposition.ofLinearMap prop1Grading prop1DecompMap
    (by
      ext u k
      simp only [LinearMap.comp_apply, LinearMap.id_apply, prop1DecompMap,
        LinearMap.add_apply, map_add]
      fin_cases k <;> simp [prop1Proj0, prop1Proj1, prop1Proj3])
    (by
      refine DirectSum.linearMap_ext _ fun i ↦ ?_
      ext x
      rcases zmod4_cases i with rfl | rfl | rfl | rfl
      · rcases x with ⟨u, hu⟩
        rw [mem_prop1Grading_zero] at hu
        have h1 : prop1Proj1 u = 0 := by ext k; fin_cases k <;> simp [prop1Proj1, hu.1]
        have h3 : prop1Proj3 u = 0 := by ext k; fin_cases k <;> simp [prop1Proj3, hu.2]
        have h0 : prop1Proj0 u = ⟨u, hu⟩ := by
          ext k; fin_cases k <;> simp [prop1Proj0, hu.1, hu.2]
        simp [prop1DecompMap, h0, h1, h3]
      · rcases x with ⟨u, hu⟩
        rw [mem_prop1Grading_one] at hu
        have h0 : prop1Proj0 u = 0 := by ext k; fin_cases k <;> simp [prop1Proj0, hu.1]
        have h3 : prop1Proj3 u = 0 := by ext k; fin_cases k <;> simp [prop1Proj3, hu.2]
        have h1 : prop1Proj1 u = ⟨u, hu⟩ := by
          ext k; fin_cases k <;> simp [prop1Proj1, hu.1, hu.2]
        simp [prop1DecompMap, h0, h1, h3]
      · have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot ℚ).mp (by
          rw [← prop1Grading_two]; exact x.2))
        subst hx0
        simp
      · rcases x with ⟨u, hu⟩
        rw [mem_prop1Grading_three] at hu
        have h0 : prop1Proj0 u = 0 := by ext k; fin_cases k <;> simp [prop1Proj0, hu.1]
        have h1 : prop1Proj1 u = 0 := by ext k; fin_cases k <;> simp [prop1Proj1, hu.2]
        have h3 : prop1Proj3 u = ⟨u, hu⟩ := by
          ext k; fin_cases k <;> simp [prop1Proj3, hu.1, hu.2]
        simp [prop1DecompMap, h0, h1, h3])

private instance instGradedMulProp1 : SetLike.GradedMul prop1Grading where
  mul_mem {i j u v} hu hv := by
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases j with rfl | rfl | rfl | rfl
    · rw [mem_prop1Grading_zero] at hu
      have hzero : u * v = 0 := by ext k; fin_cases k <;> simp [prop1Mul_apply, hu.1, hu.2]
      rw [hzero]; exact Submodule.zero_mem _
    · rw [mem_prop1Grading_zero] at hu
      have hzero : u * v = 0 := by ext k; fin_cases k <;> simp [prop1Mul_apply, hu.1, hu.2]
      rw [hzero]; exact Submodule.zero_mem _
    · rw [prop1Grading_two, Submodule.mem_bot] at hv; subst hv; simp
    · rw [mem_prop1Grading_zero] at hu
      have hzero : u * v = 0 := by ext k; fin_cases k <;> simp [prop1Mul_apply, hu.1, hu.2]
      rw [hzero]; exact Submodule.zero_mem _
    · rw [mem_prop1Grading_zero] at hv
      have hzero : u * v = 0 := by ext k; fin_cases k <;> simp [prop1Mul_apply, hv.1, hv.2]
      rw [hzero]; exact Submodule.zero_mem _
    · rw [mem_prop1Grading_one] at hu hv
      have hzero : u * v = 0 := by ext k; fin_cases k <;> simp [prop1Mul_apply, hu.2, hv.2]
      rw [hzero]; exact Submodule.zero_mem _
    · rw [prop1Grading_two, Submodule.mem_bot] at hv; subst hv; simp
    · rw [show (1 : ZMod 4) + 3 = 0 by decide, mem_prop1Grading_zero]
      simp [prop1Mul_apply]
    · rw [prop1Grading_two, Submodule.mem_bot] at hu; subst hu; simp
    · rw [prop1Grading_two, Submodule.mem_bot] at hu; subst hu; simp
    · rw [prop1Grading_two, Submodule.mem_bot] at hu; subst hu; simp
    · rw [prop1Grading_two, Submodule.mem_bot] at hu; subst hu; simp
    · rw [mem_prop1Grading_zero] at hv
      have hzero : u * v = 0 := by ext k; fin_cases k <;> simp [prop1Mul_apply, hv.1, hv.2]
      rw [hzero]; exact Submodule.zero_mem _
    · rw [show (3 : ZMod 4) + 1 = 0 by decide, mem_prop1Grading_zero]
      simp [prop1Mul_apply]
    · rw [prop1Grading_two, Submodule.mem_bot] at hv; subst hv; simp
    · rw [mem_prop1Grading_three] at hu hv
      have hzero : u * v = 0 := by ext k; fin_cases k <;> simp [prop1Mul_apply, hu.2, hv.2]
      rw [hzero]; exact Submodule.zero_mem _

/-- Unconditional non-degenerate joint-hypothesis witness for **Proposition 1**
(`isRightNilpotent_of_graded_annihilated`): on a non-commutative 3-dimensional `ZMod 4`-graded
left Novikov `ℚ`-algebra `N` (`(4 : ℚ) ≠ 0`) with `N_0 = ℚ w ≠ ⊥`, `N_1 = ℚ u ≠ ⊥`, `N_2 = ⊥`,
`N_3 = ℚ v ≠ ⊥`, `u * v = w`, `v * u = -w` (all other products `0`), we have `N N_0 = 0`,
`x ∘ y = 0` for `x ∈ N_i, y ∈ N_{-i}`, and `N` is right nilpotent by Proposition 1. -/
theorem witness_proposition1_isRightNilpotent_of_graded_annihilated :
    ∃ (N : Type) (_ : LeftNovikovRing N) (_ : LeftNovikovAlgebra ℚ N)
      (𝒩 : ZMod 4 → Submodule ℚ N) (_ : DirectSum.Decomposition 𝒩)
      (_ : SetLike.GradedMul 𝒩),
      (4 : ℚ) ≠ 0 ∧ 𝒩 0 ≠ ⊥ ∧ 𝒩 1 ≠ ⊥ ∧ 𝒩 3 ≠ ⊥ ∧
      (∃ x y : N, x * y ≠ y * x) ∧
      mulSubmodule ℚ (⊤ : Submodule ℚ N) (𝒩 0) = ⊥ ∧
      (∀ i : ZMod 4, ∀ x ∈ 𝒩 i, ∀ y ∈ 𝒩 (-i), jordanProd x y = 0) ∧
      NonAssocAlgebra.IsRightNilpotent ℚ N := by
  have hchar : ((4 : ℕ) : ℚ) ≠ 0 := by norm_num
  have h_ann : mulSubmodule ℚ (⊤ : Submodule ℚ Prop1Alg) (prop1Grading 0) = ⊥ := by
    refine le_bot_iff.mp (mulSubmodule_le_iff.mpr fun x _ y hy ↦ ?_)
    rw [Submodule.mem_bot]
    rw [mem_prop1Grading_zero] at hy
    ext k; fin_cases k <;> simp [prop1Mul_apply, hy.1, hy.2]
  have h_jord : ∀ i : ZMod 4, ∀ x ∈ prop1Grading i, ∀ y ∈ prop1Grading (-i),
      jordanProd x y = 0 := by
    intro _ x _ y _
    ext k; fin_cases k
    · simp [jordanProd_apply, prop1Mul_apply]; ring
    · simp [jordanProd_apply, prop1Mul_apply]
    · simp [jordanProd_apply, prop1Mul_apply]
  have hnil : NonAssocAlgebra.IsRightNilpotent ℚ Prop1Alg :=
    isRightNilpotent_of_graded_annihilated prop1Grading h_ann h_jord hchar
  refine ⟨Prop1Alg, instLeftNovikovRingProp1, instLeftNovikovAlgebraProp1,
    prop1Grading, instDecompositionProp1, instGradedMulProp1,
    by norm_num, ?_, ?_, ?_, ?_, h_ann, h_jord, hnil⟩
  · intro h
    have hw : (⟨![1, 0, 0]⟩ : Prop1Alg) ∈ prop1Grading 0 := by simp [mem_prop1Grading_zero]
    rw [h, Submodule.mem_bot] at hw
    have := congrArg (fun a : Prop1Alg ↦ a.val 0) hw
    norm_num at this
  · intro h
    have hu : (⟨![0, 1, 0]⟩ : Prop1Alg) ∈ prop1Grading 1 := by simp [mem_prop1Grading_one]
    rw [h, Submodule.mem_bot] at hu
    have := congrArg (fun a : Prop1Alg ↦ a.val 1) hu
    norm_num at this
  · intro h
    have hv : (⟨![0, 0, 1]⟩ : Prop1Alg) ∈ prop1Grading 3 := by simp [mem_prop1Grading_three]
    rw [h, Submodule.mem_bot] at hv
    have := congrArg (fun a : Prop1Alg ↦ a.val 2) hv
    norm_num at this
  · refine ⟨⟨![0, 1, 0]⟩, ⟨![0, 0, 1]⟩, fun h ↦ ?_⟩
    have := congrArg (fun a : Prop1Alg ↦ a.val 0) h
    simp [prop1Mul_apply] at this
    norm_num at this

end Proposition1Witness

end Papers.arxiv_2103_07464
