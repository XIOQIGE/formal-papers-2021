module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Artamonov, Sucheta Chakrabarti,
   Sharwan K. Tiwari, V. T. Markov, "Algebraic Properties of Subquasigroups and Construction of
   Cryptographically Suitable Finite Quasigroups", arXiv:2112.05516v1,
   https://arxiv.org/abs/2112.05516v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Loop.Subquasigroup
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Subquasigroups and Recognition Algorithms

Formalization of Section 3 (`\label{s2}`) of Artamonov, Chakrabarti, Tiwari, and Markov
(`arXiv:2112.05516`), covering finite multiplicative closure for subquasigroups, the block Latin
square decomposition, Wall's cardinality bound for proper subquasigroups, the order-$4$
simplicity characterization, the orbit-union recognition theorem for subquasigroups, the first
order-$8$ example, the orbit-based subquasigroup search algorithm (`\label{subqgalgo}`) together
with its empty-output soundness guarantee, the diagonal-square simplicity criterion and second
order-$8$ example, and the element-generation closure algorithm (`\label{sbqgElement}`) with its
cardinality short-circuit under standard Lean axioms.

## Main declarations

- `subquasigroup_of_finite_mul_mem`, `isSubquasigroup_iff_mul_mem_of_finite`,
  `exists_subquasigroup_of_finite_mul_mem`: finite multiplicative closure.
- `subquasigroup_mul_mem`, `mul_notMem_of_notMem_of_mem`, `mul_notMem_of_mem_of_notMem`,
  `subset_image_rightMul_compl`, `subset_image_leftMul_compl`, `ncard_le_ncard_compl`,
  `ncard_le_card_sub_ncard`, `wall_bound_two_mul`, `wall_bound_ncard_le_half`: block Latin
  square decomposition and Wall's bound for proper subquasigroups.
- `order_four_exists_subquasigroup_iff_not_isSimple`,
  `order_four_subquasigroup_iff_congruence_class`, `order_four_compl_pair_blocks`,
  `order_four_subquasigroup_group2`: order-$4$ characterization and $2 \times 2$ block equations.
- `leftMulOrbit`, `leftMulZOrbit`, `isSubquasigroup_iff_forall_mem_leftMulPerm_mem`,
  `isSubquasigroup_iff_forall_leftMulOrbit_subset`,
  `isSubquasigroup_iff_eq_biUnion_leftMulOrbit`,
  `isSubquasigroup_iff_forall_union_orbits`, `isSubquasigroup_of_union_orbits`:
  orbit recognition criteria.
- `Example1Q`, `example1W1234`, `example1W23`, `example1W3`,
  `example1_subquasigroups_complete`: the order-$8$ quasigroup with three proper nonempty
  subquasigroups.
- `leftMulOrbitFinset`, `leftMulOrbitsFinset`, `findSubquasigroupsAlgo`,
  `mem_findSubquasigroupsAlgo_isSubquasigroup`,
  `no_proper_subquasigroup_of_findSubquasigroupsAlgo_eq_empty`,
  `findSubquasigroupsAlgo_example1`: computable orbit-based subquasigroup search and empty-output
  soundness.
- `diagSq`, `diagSqFinset`, `exists_pos_diagSq_stabilizes`,
  `no_proper_subquasigroup_iff_diagSq_gen`, `Example3Order8`, `example3_no_proper_subquasigroup`:
  diagonal-square stabilization criterion and the order-$8$ simple-subquasigroup example.
- `genClosureSeq`, `genClosureSeq_incremental`, `genClosureSeq_eq_closure_of_stabilized`,
  `subquasigroupClosure_eq_top_of_half_lt_genClosureSeq`, `genSubquasigroupAlgo`,
  `genSubquasigroupAlgo_eq_closure`: single-element subquasigroup closure algorithm.

## Source correspondence

Section 3 (`\label{s2}`, lines 311--687 of
`ConstructionOfCryptographicallySuitableQuasigroups.tex`):
- Proposition `\label{sq}` (lines 313--316): `subquasigroup_of_finite_mul_mem`,
  `isSubquasigroup_iff_mul_mem_of_finite`, `exists_subquasigroup_of_finite_mul_mem`.
- Block Latin square `\eqref{eqls1s}` (lines 330--364): `mul_notMem_of_notMem_of_mem`,
  `mul_notMem_of_mem_of_notMem`, `subset_image_rightMul_compl`, `subset_image_leftMul_compl`,
  `ncard_le_ncard_compl`, `ncard_le_card_sub_ncard`.
- Proposition `\label{sq11}` (lines 365--367, with `W ≠ ⊤`): `wall_bound_two_mul`,
  `wall_bound_ncard_le_half`.
- Proposition `\label{sq4}` (lines 374--414): `order_four_exists_subquasigroup_iff_not_isSimple`,
  `order_four_subquasigroup_iff_congruence_class`, `order_four_compl_pair_blocks`,
  `order_four_subquasigroup_group2`.
- Theorem `\label{rsq}` and orbit note (lines 416--436):
  `isSubquasigroup_iff_forall_mem_leftMulPerm_mem`,
  `isSubquasigroup_iff_forall_leftMulOrbit_subset`, `isSubquasigroup_iff_eq_biUnion_leftMulOrbit`,
  `isSubquasigroup_iff_forall_union_orbits`, `isSubquasigroup_of_union_orbits`.
- Example `\label{Example1}` (lines 441--536): `Example1Q`, `example1W1234`, `example1W23`,
  `example1W3`, `example1_subquasigroups_complete`, `findSubquasigroupsAlgo_example1`.
- Algorithm `\label{subqgalgo}` and empty-output remark (lines 539--580): `findSubquasigroupsAlgo`,
  `mem_findSubquasigroupsAlgo_isSubquasigroup`,
  `no_proper_subquasigroup_of_findSubquasigroupsAlgo_eq_empty`.
- Diagonal proposition and order-$8$ example (lines 581--594, 616--634): `diagSq`,
  `exists_pos_diagSq_stabilizes`, `no_proper_subquasigroup_iff_diagSq_gen`,
  `exists_diagSq_stabilized_criterion`, `Example3Order8`, `example3_diagSq_one`,
  `example3_diagSq_two`, `example3_diagSq_three_eq_two`, `example3_no_proper_subquasigroup`,
  `example3_findSubquasigroupsAlgo_eq_empty`.
- Algorithm `\label{sbqgElement}` and generation propositions (lines 640--679): `genClosureSeq`,
  `genClosureSeq_incremental`, `genClosureSeq_eq_closure_of_stabilized`,
  `subquasigroupClosure_eq_top_of_half_lt_genClosureSeq`,
  `genClosureSeq_eq_univ_of_stabilized_of_half_lt`, `genSubquasigroupAlgo`,
  `genSubquasigroupAlgo_eq_closure`,
  `no_proper_subquasigroup_iff_forall_genSubquasigroupAlgo_eq_univ`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2112_05516

open Quasigroup (Subquasigroup)

/-! ### Finite Multiplicative Closure -/

section FiniteClosure

variable {Q : Type*} [Quasigroup Q]

/-- In a finite quasigroup, any subset closed under multiplication is a subquasigroup. -/
theorem subquasigroup_of_finite_mul_mem [Finite Q] {H : Set Q}
    (hmul : ∀ ⦃x y : Q⦄, x ∈ H → y ∈ H → x * y ∈ H) : Quasigroup.IsSubquasigroup₀ H :=
  Quasigroup.isSubquasigroup₀_of_finite_mul_mem hmul

/-- In a finite quasigroup, a subset is a subquasigroup iff it is closed under multiplication. -/
theorem isSubquasigroup_iff_mul_mem_of_finite [Finite Q] {H : Set Q} :
    Quasigroup.IsSubquasigroup₀ H ↔ ∀ ⦃x y : Q⦄, x ∈ H → y ∈ H → x * y ∈ H :=
  ⟨fun h _ _ hx hy ↦ h.mul_mem hx hy, Quasigroup.isSubquasigroup₀_of_finite_mul_mem⟩

/-- Bundle a multiplication-closed subset of a finite quasigroup as a `Subquasigroup Q`. -/
theorem exists_subquasigroup_of_finite_mul_mem [Finite Q] {H : Set Q}
    (hmul : ∀ ⦃x y : Q⦄, x ∈ H → y ∈ H → x * y ∈ H) : ∃ W : Subquasigroup Q, (W : Set Q) = H :=
  ⟨Subquasigroup.ofFiniteMulMem hmul, Subquasigroup.coe_ofFiniteMulMem hmul⟩

/-- Membership characterization for `Subquasigroup.ofFiniteMulMem`. -/
@[simp]
theorem mem_ofFiniteMulMem [Finite Q] {H : Set Q}
    (hmul : ∀ ⦃x y : Q⦄, x ∈ H → y ∈ H → x * y ∈ H) {x : Q} :
    x ∈ Subquasigroup.ofFiniteMulMem hmul ↔ x ∈ H := Iff.rfl

/-- Carrier equality for `Subquasigroup.ofFiniteMulMem`. -/
private lemma coe_ofFiniteMulMem_eq [Finite Q] {H : Set Q}
    (hmul : ∀ ⦃x y : Q⦄, x ∈ H → y ∈ H → x * y ∈ H) :
    (Subquasigroup.ofFiniteMulMem hmul : Set Q) = H := Subquasigroup.coe_ofFiniteMulMem hmul

end FiniteClosure

/-! ### Block Latin Square Decomposition and Wall's Bound -/

section BlockLatinSquare

variable {Q : Type*} [Quasigroup Q]

/-- Elements of a subquasigroup multiply into the subquasigroup. -/
theorem subquasigroup_mul_mem (W : Subquasigroup Q) {x y : Q} (hx : x ∈ W) (hy : y ∈ W) :
    x * y ∈ W := W.mul_mem hx hy

/-- Multiplying an outside element on the right by an element of `W` stays outside `W`. -/
theorem mul_notMem_of_notMem_of_mem {W : Subquasigroup Q} {x y : Q} (hx : x ∉ W) (hy : y ∈ W) :
    x * y ∉ W := fun hxy ↦ hx (Quasigroup.mul_rdiv_cancel x y ▸ W.rdiv_mem hxy hy)

/-- Multiplying an element of `W` on the right by an outside element stays outside `W`. -/
theorem mul_notMem_of_mem_of_notMem {W : Subquasigroup Q} {x y : Q} (hx : x ∈ W) (hy : y ∉ W) :
    x * y ∉ W := fun hxy ↦ hy (Quasigroup.ldiv_mul_cancel x y ▸ W.ldiv_mem hx hxy)

/-- For any element `j ∉ W`, every element of `W` appears in `{x * j | x ∉ W}`. -/
theorem subset_image_rightMul_compl {W : Subquasigroup Q} {j : Q} (hj : j ∉ W) :
    (W : Set Q) ⊆ (fun x ↦ x * j) '' (W : Set Q)ᶜ := by
  intro w hw; refine ⟨Quasigroup.rdiv w j, fun hr ↦ hj ?_, Quasigroup.rdiv_mul_cancel w j⟩
  have hmul : Quasigroup.rdiv w j * j ∈ W := by rw [Quasigroup.rdiv_mul_cancel]; exact hw
  exact Quasigroup.ldiv_mul_cancel (Quasigroup.rdiv w j) j ▸ W.ldiv_mem hr hmul

/-- For any element `j ∉ W`, every element of `W` appears in `{j * y | y ∉ W}`. -/
theorem subset_image_leftMul_compl {W : Subquasigroup Q} {j : Q} (hj : j ∉ W) :
    (W : Set Q) ⊆ (fun y ↦ j * y) '' (W : Set Q)ᶜ := by
  intro w hw; refine ⟨Quasigroup.ldiv j w, fun hl ↦ hj ?_, Quasigroup.mul_ldiv_cancel j w⟩
  have hmul : j * Quasigroup.ldiv j w ∈ W := by rw [Quasigroup.mul_ldiv_cancel]; exact hw
  exact Quasigroup.mul_rdiv_cancel j (Quasigroup.ldiv j w) ▸ W.rdiv_mem hmul hl

/-- Any proper subquasigroup `W ≠ ⊤` of a finite quasigroup satisfies `|W| ≤ |Q \ W|`. -/
theorem ncard_le_ncard_compl [Finite Q] {W : Subquasigroup Q} (hW : W ≠ ⊤) :
    (W : Set Q).ncard ≤ ((W : Set Q)ᶜ).ncard := by
  obtain ⟨j, hj⟩ : ∃ j : Q, j ∉ W := by
    by_contra h; push Not at h
    exact hW (Subquasigroup.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ h x⟩)
  calc (W : Set Q).ncard ≤ ((fun x ↦ x * j) '' (W : Set Q)ᶜ).ncard :=
        Set.ncard_le_ncard (subset_image_rightMul_compl hj)
    _ = ((W : Set Q)ᶜ).ncard := Set.ncard_image_of_injective _ (Quasigroup.rightMulPerm j).injective

/-- In a finite quasigroup of order `n`, a proper `W ≠ ⊤` satisfies `|W| ≤ n - |W|`. -/
theorem ncard_le_card_sub_ncard [Finite Q] {W : Subquasigroup Q} (hW : W ≠ ⊤) :
    (W : Set Q).ncard ≤ Nat.card Q - (W : Set Q).ncard := by
  have hle := ncard_le_ncard_compl hW; have hsum := Set.ncard_add_ncard_compl (W : Set Q); omega

/-- Wall's cardinality bound: every proper `W ≠ ⊤` of a finite `Q` has `2 * |W| ≤ |Q|`. -/
theorem wall_bound_two_mul [Finite Q] {W : Subquasigroup Q} (hW : W ≠ ⊤) :
    2 * (W : Set Q).ncard ≤ Nat.card Q := Subquasigroup.two_mul_ncard_le hW

/-- Wall's cardinality bound in division form: every proper `W ≠ ⊤` has `|W| ≤ |Q| / 2`. -/
theorem wall_bound_ncard_le_half [Finite Q] {W : Subquasigroup Q} (hW : W ≠ ⊤) :
    (W : Set Q).ncard ≤ Nat.card Q / 2 := Subquasigroup.ncard_le_half hW

end BlockLatinSquare

/-! ### Order-4 Simplicity Characterization and Block Equations -/

section OrderFour

variable {Q : Type*} [Quasigroup Q]

/-- A quasigroup `Q` of order `4` has a subquasigroup `W` with `1 < |W| < 4` iff `¬ IsSimple Q`. -/
theorem order_four_exists_subquasigroup_iff_not_isSimple [Fintype Q] (hQ : Fintype.card Q = 4) :
    (∃ W : Subquasigroup Q, 1 < (W : Set Q).ncard ∧ (W : Set Q).ncard < 4) ↔
      ¬ Quasigroup.IsSimple Q :=
  Quasigroup.exists_subquasigroup_card_four_iff_not_isSimple hQ

/-- A subquasigroup `W` of an order-`4` quasigroup satisfies `1 < |W| < 4` iff `W` is a class of a
nontrivial proper congruence on `Q`. -/
theorem order_four_subquasigroup_iff_congruence_class [Fintype Q] (hQ : Fintype.card Q = 4)
    (W : Subquasigroup Q) :
    (1 < (W : Set Q).ncard ∧ (W : Set Q).ncard < 4) ↔
      ∃ (c : Quasigroup.Congruence Q) (a : Q),
        c ≠ ⊥ ∧ c ≠ ⊤ ∧ a ∈ W ∧ (W : Set Q) = {x : Q | c a x} :=
  (Quasigroup.congruence_class_iff_subquasigroup_card_four hQ W).symm

/-- Any subquasigroup `W` of an order-`4` quasigroup with `1 < |W| < 4` has cardinality `2`. -/
theorem order_four_subquasigroup_ncard_eq_two [Fintype Q] (hQ : Fintype.card Q = 4)
    {W : Subquasigroup Q} (hW1 : 1 < (W : Set Q).ncard) (hW4 : (W : Set Q).ncard < 4) :
    (W : Set Q).ncard = 2 := by
  have hne : W ≠ ⊤ := fun h ↦ by
    rw [h, Subquasigroup.coe_top, Set.ncard_univ, Nat.card_eq_fintype_card, hQ] at hW4; omega
  have h2 := wall_bound_two_mul hne
  rw [Nat.card_eq_fintype_card, hQ] at h2
  omega

/-- The complement of a `2`-element subquasigroup in an order-`4` quasigroup has size `2`. -/
theorem order_four_subquasigroup_compl_ncard_eq_two [Fintype Q] (hQ : Fintype.card Q = 4)
    {W : Subquasigroup Q} (hW1 : 1 < (W : Set Q).ncard) (hW4 : (W : Set Q).ncard < 4) :
    ((W : Set Q)ᶜ).ncard = 2 := by
  have h2 := order_four_subquasigroup_ncard_eq_two hQ hW1 hW4
  have hsum := Set.ncard_add_ncard_compl (W : Set Q)
  rw [Nat.card_eq_fintype_card, hQ, h2] at hsum; omega

private lemma mul_subquasigroup_self {W : Subquasigroup Q} :
    (W : Set Q) * (W : Set Q) = (W : Set Q) := by
  ext z; rw [Set.mem_mul]
  exact ⟨fun ⟨_, hx, _, hy, h⟩ ↦ h ▸ W.mul_mem hx hy,
    fun hz ↦ ⟨z, hz, Quasigroup.ldiv z z, W.ldiv_mem hz hz, Quasigroup.mul_ldiv_cancel z z⟩⟩

private lemma compl_mul_subquasigroup {W : Subquasigroup Q} (hne : W.Nonempty) :
    (W : Set Q)ᶜ * (W : Set Q) = (W : Set Q)ᶜ := by
  obtain ⟨w, hw⟩ := hne; ext z; rw [Set.mem_mul]
  exact ⟨fun ⟨_, hx, _, hy, h⟩ ↦ h ▸ mul_notMem_of_notMem_of_mem hx hy,
    fun hz ↦ ⟨Quasigroup.rdiv z w, fun h ↦ hz (Quasigroup.rdiv_mul_cancel z w ▸ W.mul_mem h hw),
      w, hw, Quasigroup.rdiv_mul_cancel z w⟩⟩

private lemma subquasigroup_mul_compl {W : Subquasigroup Q} (hne : W.Nonempty) :
    (W : Set Q) * (W : Set Q)ᶜ = (W : Set Q)ᶜ := by
  obtain ⟨w, hw⟩ := hne; ext z; rw [Set.mem_mul]
  exact ⟨fun ⟨_, hx, _, hy, h⟩ ↦ h ▸ mul_notMem_of_mem_of_notMem hx hy,
    fun hz ↦ ⟨w, hw, Quasigroup.ldiv w z,
      fun h ↦ hz (Quasigroup.mul_ldiv_cancel w z ▸ W.mul_mem hw h), Quasigroup.mul_ldiv_cancel w z⟩⟩

private lemma compl_mul_compl_of_order_four [Fintype Q] (hQ : Fintype.card Q = 4)
    {W : Subquasigroup Q} (hW1 : 1 < (W : Set Q).ncard) (hW4 : (W : Set Q).ncard < 4) :
    (W : Set Q)ᶜ * (W : Set Q)ᶜ = (W : Set Q) := by
  have hW2 := order_four_subquasigroup_ncard_eq_two hQ hW1 hW4
  have hC2 := order_four_subquasigroup_compl_ncard_eq_two hQ hW1 hW4
  obtain ⟨u, hu⟩ : ((W : Set Q)ᶜ).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; rw [h, Set.ncard_empty] at hC2; omega
  ext z; rw [Set.mem_mul]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    let xW : Set Q := (Quasigroup.leftMulPerm x) '' (W : Set Q)
    have hxW_sub : xW ⊆ (W : Set Q)ᶜ := by
      rintro _ ⟨w, hw, rfl⟩; exact mul_notMem_of_notMem_of_mem hx hw
    have hxW_card : xW.ncard = 2 := by
      rw [Set.ncard_image_of_injective _ (Quasigroup.leftMulPerm x).injective, hW2]
    have hxW_eq : xW = (W : Set Q)ᶜ :=
      Set.eq_of_subset_of_ncard_le hxW_sub (by rw [hxW_card, hC2])
    by_contra hxy
    have hmem : x * y ∈ xW := by rw [hxW_eq]; exact hxy
    rcases hmem with ⟨w, hw, hxw⟩
    exact hy (Quasigroup.mul_left_cancel hxw ▸ hw)
  · intro hz
    refine ⟨Quasigroup.rdiv z u, fun h ↦ ?_, u, hu, Quasigroup.rdiv_mul_cancel z u⟩
    have hmul : Quasigroup.rdiv z u * u ∈ W := by rw [Quasigroup.rdiv_mul_cancel]; exact hz
    exact mul_notMem_of_mem_of_notMem h hu hmul

private lemma exists_two_elems_of_ncard_eq_two {α : Type*} {S : Set α} (h : S.ncard = 2) :
    ∃ x y : α, x ≠ y ∧ S = {x, y} := by
  have hfin : S.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have : Finite S := hfin
  have hnt : S.Nontrivial := by
    by_contra h'; rw [Set.not_nontrivial_iff] at h'
    have hle := Set.ncard_le_one_iff_subsingleton.mpr h'; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  refine ⟨x, y, hxy, (Set.eq_of_subset_of_ncard_le ?_ ?_).symm⟩
  · rintro z (rfl | rfl) <;> assumption
  · rw [Set.ncard_pair hxy, h]

/-- Block product equalities `{x_u, x_v} * W = {x_u, x_v}`, `W * {x_u, x_v} = {x_u, x_v}`,
`W * W = W`, and `{x_u, x_v} * {x_u, x_v} = W` for a `2`-element subquasigroup `W` in an
order-`4` quasigroup. -/
theorem order_four_compl_pair_blocks [Fintype Q] (hQ : Fintype.card Q = 4)
    {W : Subquasigroup Q} (hW1 : 1 < (W : Set Q).ncard) (hW4 : (W : Set Q).ncard < 4) :
    ∃ x_u x_v : Q, x_u ≠ x_v ∧ (W : Set Q)ᶜ = {x_u, x_v} ∧
      (W : Set Q) * (W : Set Q) = (W : Set Q) ∧
      ({x_u, x_v} : Set Q) * (W : Set Q) = {x_u, x_v} ∧
      (W : Set Q) * ({x_u, x_v} : Set Q) = {x_u, x_v} ∧
      ({x_u, x_v} : Set Q) * ({x_u, x_v} : Set Q) = (W : Set Q) := by
  have hWne : W.Nonempty := by
    by_contra h; rw [Subquasigroup.nonempty_iff, Set.not_nonempty_iff_eq_empty] at h
    rw [h, Set.ncard_empty] at hW1; omega
  obtain ⟨x_u, x_v, huv, hcompl⟩ :=
    exists_two_elems_of_ncard_eq_two (order_four_subquasigroup_compl_ncard_eq_two hQ hW1 hW4)
  refine ⟨x_u, x_v, huv, hcompl, mul_subquasigroup_self, ?_, ?_, ?_⟩
  · rw [← hcompl]; exact compl_mul_subquasigroup hWne
  · rw [← hcompl]; exact subquasigroup_mul_compl hWne
  · rw [← hcompl]; exact compl_mul_compl_of_order_four hQ hW1 hW4

/-- Every `2`-element subquasigroup `W` in an order-`4` quasigroup is a cyclic group of order `2`
up to ordering of its elements. -/
theorem order_four_subquasigroup_group2 [Fintype Q] (hQ : Fintype.card Q = 4)
    {W : Subquasigroup Q} (hW1 : 1 < (W : Set Q).ncard) (hW4 : (W : Set Q).ncard < 4) :
    ∃ x_i x_j : Q, x_i ≠ x_j ∧ (W : Set Q) = {x_i, x_j} ∧
      x_i * x_i = x_i ∧ x_i * x_j = x_j ∧ x_j * x_i = x_j ∧ x_j * x_j = x_i := by
  obtain ⟨a, b, hab, hW⟩ :=
    exists_two_elems_of_ncard_eq_two (order_four_subquasigroup_ncard_eq_two hQ hW1 hW4)
  have hmem : ∀ z ∈ W, z = a ∨ z = b := fun z hz ↦ by rwa [← SetLike.mem_coe, hW] at hz
  have ha : a ∈ W := by rw [← SetLike.mem_coe, hW]; exact Or.inl rfl
  have hb : b ∈ W := by rw [← SetLike.mem_coe, hW]; exact Or.inr rfl
  by_cases haa : a * a = a
  · have hab_eq : a * b = b := (hmem _ (W.mul_mem ha hb)).resolve_left fun h ↦
      hab (Quasigroup.mul_left_cancel (haa.trans h.symm))
    have hba_eq : b * a = b := (hmem _ (W.mul_mem hb ha)).resolve_left fun h ↦
      hab (Quasigroup.mul_right_cancel (haa.trans h.symm))
    have hbb_eq : b * b = a := (hmem _ (W.mul_mem hb hb)).resolve_right fun h ↦
      hab (Quasigroup.mul_right_cancel (hab_eq.trans h.symm))
    exact ⟨a, b, hab, hW, haa, hab_eq, hba_eq, hbb_eq⟩
  · have haa_b : a * a = b := (hmem _ (W.mul_mem ha ha)).resolve_left haa
    have hab_a : a * b = a := (hmem _ (W.mul_mem ha hb)).resolve_right fun h ↦
      hab (Quasigroup.mul_left_cancel (haa_b.trans h.symm))
    have hbb_b : b * b = b := (hmem _ (W.mul_mem hb hb)).resolve_left fun h ↦
      hab (Quasigroup.mul_right_cancel (hab_a.trans h.symm))
    have hba_a : b * a = a := (hmem _ (W.mul_mem hb ha)).resolve_right fun h ↦
      hab (Quasigroup.mul_left_cancel (h.trans hbb_b.symm))
    exact ⟨b, a, hab.symm, by rw [hW, Set.pair_comm], hbb_b, hba_a, hab_a, haa_b⟩

end OrderFour

/-! ### Orbit Recognition Criteria for Subquasigroups -/

section Recognition

variable {Q : Type*} [Quasigroup Q]

/-- The forward orbit of `y` under left multiplication `σ_x = Quasigroup.leftMulPerm x`. -/
def leftMulOrbit (x y : Q) : Set Q :=
  Set.range fun s : ℕ ↦ (Quasigroup.leftMulPerm x)^[s] y

/-- Definitional unfolding of `leftMulOrbit`. -/
theorem leftMulOrbit_def (x y : Q) :
    leftMulOrbit x y = Set.range fun s : ℕ ↦ (Quasigroup.leftMulPerm x)^[s] y := rfl

/-- `y` lies in `leftMulOrbit x y`. -/
theorem mem_leftMulOrbit_self (x y : Q) : y ∈ leftMulOrbit x y := ⟨0, rfl⟩

/-- `leftMulOrbit x y` is closed under `leftMulPerm x`. -/
theorem leftMulPerm_mem_leftMulOrbit {x y z : Q} (hz : z ∈ leftMulOrbit x y) :
    Quasigroup.leftMulPerm x z ∈ leftMulOrbit x y := by
  rcases hz with ⟨s, rfl⟩; exact ⟨s + 1, Function.iterate_succ_apply' _ s y⟩

/-- The `ℤ`-orbit of `y` under the permutation `Quasigroup.leftMulPerm x`. -/
def leftMulZOrbit (x y : Q) : Set Q :=
  Set.range fun s : ℤ ↦ (Quasigroup.leftMulPerm x ^ s) y

private lemma iterate_perm_eq_pow {α : Type*} (σ : Equiv.Perm α) (s : ℕ) (y : α) :
    σ^[s] y = (σ ^ s) y := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply]

private lemma perm_exists_pos_iterate_eq_self {α : Type*} [Finite α] (σ : Equiv.Perm α) (y : α) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ Nat.card α ∧ σ^[d] y = y := by
  have : Fintype α := Fintype.ofFinite α
  have hlt : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card α + 1) ↦ σ^[k.val] y) hlt
  rcases Nat.lt_or_gt_of_ne (fun h ↦ hab (Fin.ext h)) with h | h
  · refine ⟨b.val - a.val, by omega, by rw [Nat.card_eq_fintype_card]; omega,
      (σ.injective.iterate a.val) (by
        rw [← Function.iterate_add_apply, show a.val + (b.val - a.val) = b.val by omega]
        exact heq.symm)⟩
  · refine ⟨a.val - b.val, by omega, by rw [Nat.card_eq_fintype_card]; omega,
      (σ.injective.iterate b.val) (by
        rw [← Function.iterate_add_apply, show b.val + (a.val - b.val) = a.val by omega]
        exact heq)⟩

private lemma perm_iterate_mul_period {α : Type*} (σ : Equiv.Perm α) (y : α) {d : ℕ}
    (hd : σ^[d] y = y) (q : ℕ) : σ^[q * d] y = y := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hd, ih]

private lemma mem_leftMulOrbit_symm [Finite Q] {x y z : Q} (hz : z ∈ leftMulOrbit x y) :
    y ∈ leftMulOrbit x z := by
  rcases hz with ⟨s, rfl⟩
  obtain ⟨d, hdpos, _, hd⟩ := perm_exists_pos_iterate_eq_self (Quasigroup.leftMulPerm x) y
  have hsd : s ≤ s * d := Nat.le_mul_of_pos_right s hdpos
  refine ⟨s * d - s, ?_⟩; dsimp only
  rw [← Function.iterate_add_apply, show s * d - s + s = s * d by omega]
  exact perm_iterate_mul_period (Quasigroup.leftMulPerm x) y hd s

private lemma mem_leftMulOrbit_trans {x y z w : Q}
    (hz : z ∈ leftMulOrbit x y) (hw : w ∈ leftMulOrbit x z) : w ∈ leftMulOrbit x y := by
  rcases hz with ⟨s, rfl⟩; rcases hw with ⟨t, rfl⟩
  exact ⟨t + s, by dsimp only; rw [Function.iterate_add_apply]⟩

/-- On a finite quasigroup, the `ℤ`-orbit and `ℕ`-orbit of `y` under `leftMulPerm x` coincide. -/
theorem leftMulZOrbit_eq_leftMulOrbit [Finite Q] (x y : Q) :
    leftMulZOrbit x y = leftMulOrbit x y := by
  ext z; constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨d, hdpos, _, hd⟩ := perm_exists_pos_iterate_eq_self (Quasigroup.leftMulPerm x) y
    cases s with
    | ofNat n =>
      refine ⟨n, ?_⟩
      change (Quasigroup.leftMulPerm x)^[n] y = (Quasigroup.leftMulPerm x ^ (n : ℤ)) y
      rw [zpow_natCast, iterate_perm_eq_pow]
    | negSucc n =>
      let q := n + 1; have hqd : n + 1 ≤ q * d := Nat.le_mul_of_pos_right q hdpos
      refine ⟨q * d - (n + 1), ?_⟩
      have hpow : ((Quasigroup.leftMulPerm x) ^ (n + 1))
          (((Quasigroup.leftMulPerm x) ^ Int.negSucc n) y) = y := by
        rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]
        rw [show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, zpow_zero, Equiv.Perm.one_apply]
      have hinv : ((Quasigroup.leftMulPerm x) ^ (n + 1))
          ((Quasigroup.leftMulPerm x)^[q * d - (n + 1)] y) = y := by
        rw [← iterate_perm_eq_pow, ← Function.iterate_add_apply,
          show (n + 1) + (q * d - (n + 1)) = q * d by omega]
        exact perm_iterate_mul_period (Quasigroup.leftMulPerm x) y hd q
      exact ((Quasigroup.leftMulPerm x) ^ (n + 1)).injective (hinv.trans hpow.symm)
  · rintro ⟨s, rfl⟩; refine ⟨(s : ℤ), ?_⟩
    change (Quasigroup.leftMulPerm x ^ (s : ℤ)) y = (Quasigroup.leftMulPerm x)^[s] y
    rw [zpow_natCast, iterate_perm_eq_pow]

/-- A subset `W` of a finite quasigroup is a subquasigroup iff it is closed under
`Quasigroup.leftMulPerm x` for all `x ∈ W`. -/
theorem isSubquasigroup_iff_forall_mem_leftMulPerm_mem [Finite Q] {W : Set Q} :
    Quasigroup.IsSubquasigroup₀ W ↔ ∀ x ∈ W, ∀ y ∈ W, Quasigroup.leftMulPerm x y ∈ W :=
  ⟨fun h _ hx _ hy ↦ h.mul_mem hx hy,
    fun h ↦ Quasigroup.isSubquasigroup₀_of_finite_mul_mem fun x y hx hy ↦ h x hx y hy⟩

/-- In a finite quasigroup, `W` is a subquasigroup iff `leftMulOrbit x y ⊆ W` for all `x, y ∈ W`. -/
theorem isSubquasigroup_iff_forall_leftMulOrbit_subset [Finite Q] {W : Set Q} :
    Quasigroup.IsSubquasigroup₀ W ↔ ∀ x ∈ W, ∀ y ∈ W, leftMulOrbit x y ⊆ W := by
  constructor
  · intro h x hx y hy z ⟨s, hs⟩; rw [← hs]; clear hs; dsimp only
    induction s with
    | zero => exact hy
    | succ s ih => rw [Function.iterate_succ_apply']; exact h.mul_mem hx ih
  · intro h; rw [isSubquasigroup_iff_forall_mem_leftMulPerm_mem]
    exact fun x hx y hy ↦ h x hx y hy ⟨1, rfl⟩

/-- In a finite quasigroup, `W` is a subquasigroup iff `W = ⋃ x ∈ W, ⋃ y ∈ W, leftMulOrbit x y`. -/
theorem isSubquasigroup_iff_eq_biUnion_leftMulOrbit [Finite Q] {W : Set Q} :
    Quasigroup.IsSubquasigroup₀ W ↔ W = ⋃ x ∈ W, ⋃ y ∈ W, leftMulOrbit x y := by
  constructor
  · intro h
    refine Set.Subset.antisymm (fun y hy ↦
      Set.mem_biUnion hy (Set.mem_biUnion hy (mem_leftMulOrbit_self y y))) ?_
    intro z hz; rw [Set.mem_iUnion₂] at hz; rcases hz with ⟨x, hx, hz⟩
    rw [Set.mem_iUnion₂] at hz; rcases hz with ⟨y, hy, hz⟩
    exact (isSubquasigroup_iff_forall_leftMulOrbit_subset.mp h x hx y hy) hz
  · intro h; rw [isSubquasigroup_iff_forall_leftMulOrbit_subset]
    intro x hx y hy z hz; rw [h]; exact Set.mem_biUnion hx (Set.mem_biUnion hy hz)

/-- In a finite quasigroup, `W` is a subquasigroup iff for every `x ∈ W`, `W` is a union of orbits
of `Quasigroup.leftMulPerm x`. -/
theorem isSubquasigroup_iff_forall_union_orbits [Finite Q] {W : Set Q} :
    Quasigroup.IsSubquasigroup₀ W ↔
      ∀ x ∈ W, ∃ O : Set (Set Q), (∀ C ∈ O, ∃ z : Q, C = leftMulOrbit x z) ∧ W = ⋃₀ O := by
  constructor
  · intro h x hx
    refine ⟨{C : Set Q | ∃ y ∈ W, C = leftMulOrbit x y}, fun _ ⟨y, _, hy⟩ ↦ ⟨y, hy⟩, ?_⟩
    refine Set.Subset.antisymm
      (fun y hy ↦ ⟨leftMulOrbit x y, ⟨y, hy, rfl⟩, mem_leftMulOrbit_self x y⟩) ?_
    rintro z ⟨_, ⟨y, hy, rfl⟩, hz⟩
    exact (isSubquasigroup_iff_forall_leftMulOrbit_subset.mp h x hx y hy) hz
  · intro h; rw [isSubquasigroup_iff_forall_mem_leftMulPerm_mem]
    intro x hx y hy; obtain ⟨O, hO, hW⟩ := h x hx; rw [hW] at hy ⊢
    rcases hy with ⟨C, hCO, hyC⟩; obtain ⟨z, rfl⟩ := hO C hCO
    exact ⟨leftMulOrbit x z, hCO, leftMulPerm_mem_leftMulOrbit hyC⟩

/-- If `W` is a union of `leftMulPerm x`-orbits for each `x ∈ W`, then `W` is a subquasigroup. -/
theorem isSubquasigroup_of_union_orbits [Finite Q] {W : Set Q}
    (horb : ∀ x ∈ W, ∃ O : Set (Set Q), (∀ C ∈ O, ∃ z : Q, C = leftMulOrbit x z) ∧ W = ⋃₀ O) :
    Quasigroup.IsSubquasigroup₀ W := isSubquasigroup_iff_forall_union_orbits.mpr horb

end Recognition

/-! ### Example 1: Order-8 Quasigroup with Three Proper Subquasigroups -/

/-- The order-`8` quasigroup of Example 1, where `⟨0⟩, ..., ⟨7⟩` represent elements
`1, ..., 8` of the source Latin square. -/
@[ext]
structure Example1Q where
  /-- Zero-based index in `Fin 8` (corresponding to `val.val + 1` in `{1, ..., 8}`). -/
  val : Fin 8
  deriving DecidableEq

namespace Example1Q

instance : Fintype Example1Q :=
  Fintype.ofEquiv (Fin 8) ⟨Example1Q.mk, Example1Q.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance : LinearOrder Example1Q where
  le x y := x.val ≤ y.val; lt x y := x.val < y.val; le_refl _ := le_rfl
  le_trans _ _ _ := le_trans; lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := Example1Q.ext (le_antisymm h1 h2); le_total _ _ := le_total _ _
  toDecidableLE x y := inferInstanceAs (Decidable (x.val ≤ y.val))
  toDecidableLT x y := inferInstanceAs (Decidable (x.val < y.val)); toDecidableEq := inferInstance

/-- Multiplication table on `Fin 8` for `Example1Q`. -/
def mulFin (i j : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => ![1, 0, 3, 2, 4, 5, 6, 7] j | 1 => ![0, 2, 1, 3, 5, 6, 7, 4] j
  | 2 => ![3, 1, 2, 0, 6, 7, 4, 5] j | 3 => ![2, 3, 0, 1, 7, 4, 5, 6] j
  | 4 => ![4, 5, 6, 7, 0, 1, 2, 3] j | 5 => ![5, 6, 7, 4, 1, 2, 3, 0] j
  | 6 => ![6, 7, 4, 5, 2, 3, 0, 1] j | _ => ![7, 4, 5, 6, 3, 0, 1, 2] j

/-- Left division table on `Fin 8` for `Example1Q`. -/
def ldivFin (i j : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => ![1, 0, 3, 2, 4, 5, 6, 7] j | 1 => ![0, 2, 1, 3, 7, 4, 5, 6] j
  | 2 => ![3, 1, 2, 0, 6, 7, 4, 5] j | 3 => ![2, 3, 0, 1, 5, 6, 7, 4] j
  | 4 => ![4, 5, 6, 7, 0, 1, 2, 3] j | 5 => ![7, 4, 5, 6, 3, 0, 1, 2] j
  | 6 => ![6, 7, 4, 5, 2, 3, 0, 1] j | _ => ![5, 6, 7, 4, 1, 2, 3, 0] j

/-- Right division table on `Fin 8` for `Example1Q`. -/
def rdivFin (i j : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => ![1, 0, 3, 2, 4, 7, 6, 5] j | 1 => ![0, 2, 1, 3, 5, 4, 7, 6] j
  | 2 => ![3, 1, 2, 0, 6, 5, 4, 7] j | 3 => ![2, 3, 0, 1, 7, 6, 5, 4] j
  | 4 => ![4, 7, 6, 5, 0, 3, 2, 1] j | 5 => ![5, 4, 7, 6, 1, 0, 3, 2] j
  | 6 => ![6, 5, 4, 7, 2, 1, 0, 3] j | _ => ![7, 6, 5, 4, 3, 2, 1, 0] j

private theorem mul_ldiv_fin : ∀ i j : Fin 8, mulFin i (ldivFin i j) = j := by decide
private theorem ldiv_mul_fin : ∀ i j : Fin 8, ldivFin i (mulFin i j) = j := by decide
private theorem rdiv_mul_fin : ∀ i j : Fin 8, mulFin (rdivFin i j) j = i := by decide
private theorem mul_rdiv_fin : ∀ i j : Fin 8, rdivFin (mulFin i j) j = i := by decide

instance instQuasigroup : Quasigroup Example1Q where
  mul x y := ⟨mulFin x.val y.val⟩; ldiv x y := ⟨ldivFin x.val y.val⟩
  rdiv x y := ⟨rdivFin x.val y.val⟩
  mul_ldiv_cancel x y := Example1Q.ext (by exact mul_ldiv_fin x.val y.val)
  ldiv_mul_cancel x y := Example1Q.ext (by exact ldiv_mul_fin x.val y.val)
  rdiv_mul_cancel x y := Example1Q.ext (by exact rdiv_mul_fin x.val y.val)
  mul_rdiv_cancel x y := Example1Q.ext (by exact mul_rdiv_fin x.val y.val)

private lemma mul_val (a b : Example1Q) : (a * b).val = mulFin a.val b.val := rfl
private theorem w1234_closed : ∀ x y : Fin 8,
    (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) → (y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) →
    (mulFin x y = 0 ∨ mulFin x y = 1 ∨ mulFin x y = 2 ∨ mulFin x y = 3) := by decide
private theorem w23_closed : ∀ x y : Fin 8,
    (x = 1 ∨ x = 2) → (y = 1 ∨ y = 2) → (mulFin x y = 1 ∨ mulFin x y = 2) := by decide
private theorem w3_closed : ∀ x y : Fin 8, x = 2 → y = 2 → mulFin x y = 2 := by decide

/-- The order-`4` proper subquasigroup `{⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩}` (elements `{1, 2, 3, 4}`). -/
def w1234 : Subquasigroup Example1Q :=
  Subquasigroup.ofFiniteMulMem (H := {⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩}) (fun ⟨x⟩ ⟨y⟩ hx hy ↦ by
    simpa [Example1Q.ext_iff, mul_val] using w1234_closed x y
      (by simpa [Example1Q.ext_iff] using hx) (by simpa [Example1Q.ext_iff] using hy))

/-- The order-`2` proper subquasigroup `{⟨1⟩, ⟨2⟩}` (elements `{2, 3}`). -/
def w23 : Subquasigroup Example1Q :=
  Subquasigroup.ofFiniteMulMem (H := {⟨1⟩, ⟨2⟩}) (fun ⟨x⟩ ⟨y⟩ hx hy ↦ by
    simpa [Example1Q.ext_iff, mul_val] using w23_closed x y
      (by simpa [Example1Q.ext_iff] using hx) (by simpa [Example1Q.ext_iff] using hy))

/-- The order-`1` proper subquasigroup `{⟨2⟩}` (element `{3}`). -/
def w3 : Subquasigroup Example1Q :=
  Subquasigroup.ofFiniteMulMem (H := {⟨2⟩}) (fun ⟨x⟩ ⟨y⟩ hx hy ↦ by
    simpa [Example1Q.ext_iff, mul_val] using w3_closed x y
      (by simpa [Example1Q.ext_iff] using hx) (by simpa [Example1Q.ext_iff] using hy))

/-- `w1234`, `w23`, and `w3` are each nonempty and proper. -/
theorem proper_witnesses_nonempty_ne_top :
    (w1234.Nonempty ∧ w1234 ≠ ⊤) ∧ (w23.Nonempty ∧ w23 ≠ ⊤) ∧ (w3.Nonempty ∧ w3 ≠ ⊤) := by
  refine ⟨⟨⟨⟨0⟩, by simp [w1234]⟩, fun h ↦ ?_⟩,
    ⟨⟨⟨1⟩, by simp [w23]⟩, fun h ↦ ?_⟩, ⟨⟨⟨2⟩, by simp [w3]⟩, fun h ↦ ?_⟩⟩
  · have hm : (⟨4⟩ : Example1Q) ∈ w1234 := by rw [h]; exact Subquasigroup.mem_top _
    simp [w1234, Example1Q.ext_iff] at hm
  · have hm : (⟨0⟩ : Example1Q) ∈ w23 := by rw [h]; exact Subquasigroup.mem_top _
    simp [w23, Example1Q.ext_iff] at hm
  · have hm : (⟨0⟩ : Example1Q) ∈ w3 := by rw [h]; exact Subquasigroup.mem_top _
    simp [w3, Example1Q.ext_iff] at hm

private lemma notMem_of_zero_mem {W : Subquasigroup Example1Q} (hW : W ≠ ⊤) {x : Example1Q}
    (hx0 : x ≠ ⟨0⟩) (hx1 : x ≠ ⟨1⟩) (hx2 : x ≠ ⟨2⟩) (hx3 : x ≠ ⟨3⟩)
    (h0 : (⟨0⟩ : Example1Q) ∈ W) (hx : x ∈ W) : False := by
  have h1 : (⟨1⟩ : Example1Q) ∈ W := (by decide : (⟨0⟩ : Example1Q) * ⟨0⟩ = ⟨1⟩) ▸ W.mul_mem h0 h0
  have h2 : (⟨2⟩ : Example1Q) ∈ W := (by decide : (⟨1⟩ : Example1Q) * ⟨1⟩ = ⟨2⟩) ▸ W.mul_mem h1 h1
  have h3 : (⟨3⟩ : Example1Q) ∈ W := (by decide : (⟨0⟩ : Example1Q) * ⟨2⟩ = ⟨3⟩) ▸ W.mul_mem h0 h2
  have hsub : ({⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, x} : Set Example1Q).ncard ≤ (W : Set Example1Q).ncard :=
    Set.ncard_le_ncard (by rintro z (rfl | rfl | rfl | rfl | rfl) <;> assumption)
  have h5 : ({⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, x} : Set Example1Q).ncard = 5 := by
    rw [Set.ncard_insert_of_notMem (by simp [hx0.symm]),
      Set.ncard_insert_of_notMem (by simp [hx1.symm]),
      Set.ncard_insert_of_notMem (by simp [hx2.symm]), Set.ncard_pair hx3.symm]
  have hle4 := wall_bound_ncard_le_half hW
  have hcardQ : Nat.card Example1Q = 8 := by rw [Nat.card_eq_fintype_card]; decide
  rw [hcardQ] at hle4; omega

/-- Every nonempty proper subquasigroup of `Example1Q` is one of `w1234`, `w23`, or `w3`. -/
theorem subquasigroups_complete (W : Subquasigroup Example1Q) (hne : W.Nonempty) (hnt : W ≠ ⊤) :
    W = w1234 ∨ W = w23 ∨ W = w3 := by
  have h4n : (⟨4⟩ : Example1Q) ∉ W := fun h4 ↦ notMem_of_zero_mem hnt (by decide) (by decide)
    (by decide) (by decide) ((by decide : (⟨4⟩ : Example1Q) * ⟨4⟩ = ⟨0⟩) ▸ W.mul_mem h4 h4) h4
  have h5n : (⟨5⟩ : Example1Q) ∉ W := fun h5 ↦ by
    have h2 : (⟨2⟩ : Example1Q) ∈ W := (by decide : (⟨5⟩ : Example1Q) * ⟨5⟩ = ⟨2⟩) ▸ W.mul_mem h5 h5
    have h7 : (⟨7⟩ : Example1Q) ∈ W := (by decide : (⟨5⟩ : Example1Q) * ⟨2⟩ = ⟨7⟩) ▸ W.mul_mem h5 h2
    exact notMem_of_zero_mem hnt (by decide) (by decide) (by decide) (by decide)
      ((by decide : (⟨5⟩ : Example1Q) * ⟨7⟩ = ⟨0⟩) ▸ W.mul_mem h5 h7) h5
  have h6n : (⟨6⟩ : Example1Q) ∉ W := fun h6 ↦ notMem_of_zero_mem hnt (by decide) (by decide)
    (by decide) (by decide) ((by decide : (⟨6⟩ : Example1Q) * ⟨6⟩ = ⟨0⟩) ▸ W.mul_mem h6 h6) h6
  have h7n : (⟨7⟩ : Example1Q) ∉ W := fun h7 ↦ by
    have h2 : (⟨2⟩ : Example1Q) ∈ W := (by decide : (⟨7⟩ : Example1Q) * ⟨7⟩ = ⟨2⟩) ▸ W.mul_mem h7 h7
    exact h5n ((by decide : (⟨7⟩ : Example1Q) * ⟨2⟩ = ⟨5⟩) ▸ W.mul_mem h7 h2)
  have hsub1234 : ∀ x ∈ W, x = ⟨0⟩ ∨ x = ⟨1⟩ ∨ x = ⟨2⟩ ∨ x = ⟨3⟩ := fun ⟨x⟩ hx ↦ by
    fin_cases x <;> first
      | exact absurd hx h4n | exact absurd hx h5n | exact absurd hx h6n | exact absurd hx h7n
      | simp [Example1Q.ext_iff]
  by_cases h0 : (⟨0⟩ : Example1Q) ∈ W
  · left; ext x
    have h1 : (⟨1⟩ : Example1Q) ∈ W := (by decide : (⟨0⟩ : Example1Q) * ⟨0⟩ = ⟨1⟩) ▸ W.mul_mem h0 h0
    have h2 : (⟨2⟩ : Example1Q) ∈ W := (by decide : (⟨1⟩ : Example1Q) * ⟨1⟩ = ⟨2⟩) ▸ W.mul_mem h1 h1
    have h3 : (⟨3⟩ : Example1Q) ∈ W := (by decide : (⟨0⟩ : Example1Q) * ⟨2⟩ = ⟨3⟩) ▸ W.mul_mem h0 h2
    exact ⟨fun hx ↦ by simpa [w1234] using hsub1234 x hx,
      fun hx ↦ by rcases hx with rfl | rfl | rfl | rfl <;> assumption⟩
  · by_cases h3 : (⟨3⟩ : Example1Q) ∈ W
    · have h1 : (⟨1⟩ : Example1Q) ∈ W :=
        (by decide : (⟨3⟩ : Example1Q) * ⟨3⟩ = ⟨1⟩) ▸ W.mul_mem h3 h3
      have h2 : (⟨2⟩ : Example1Q) ∈ W :=
        (by decide : (⟨1⟩ : Example1Q) * ⟨1⟩ = ⟨2⟩) ▸ W.mul_mem h1 h1
      exact absurd ((by decide : (⟨2⟩ : Example1Q) * ⟨3⟩ = ⟨0⟩) ▸ W.mul_mem h2 h3) h0
    · by_cases h1 : (⟨1⟩ : Example1Q) ∈ W
      · right; left; ext x
        have h2 : (⟨2⟩ : Example1Q) ∈ W :=
          (by decide : (⟨1⟩ : Example1Q) * ⟨1⟩ = ⟨2⟩) ▸ W.mul_mem h1 h1
        refine ⟨fun hx ↦ ?_, fun hx ↦ by rcases hx with rfl | rfl <;> assumption⟩
        rcases hsub1234 x hx with rfl | rfl | rfl | rfl
        · exact absurd hx h0
        · simp [w23]
        · simp [w23]
        · exact absurd hx h3
      · right; right; ext x
        refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · rcases hsub1234 x hx with rfl | rfl | rfl | rfl
          · exact absurd hx h0
          · exact absurd hx h1
          · simp [w3]
          · exact absurd hx h3
        · obtain ⟨z, hz⟩ := hne
          rcases hsub1234 z hz with rfl | rfl | rfl | rfl
          · exact absurd hz h0
          · exact absurd hz h1
          · rcases hx with rfl; exact hz
          · exact absurd hz h3

end Example1Q

/-- Proper order-`4` subquasigroup `{0, 1, 2, 3}` of `Example1Q`. -/
abbrev example1W1234 : Subquasigroup Example1Q := Example1Q.w1234

/-- Proper order-`2` subquasigroup `{1, 2}` of `Example1Q`. -/
abbrev example1W23 : Subquasigroup Example1Q := Example1Q.w23

/-- Proper order-`1` subquasigroup `{2}` of `Example1Q`. -/
abbrev example1W3 : Subquasigroup Example1Q := Example1Q.w3

/-- Complete classification of proper nonempty subquasigroups of `Example1Q`. -/
theorem example1_subquasigroups_complete (W : Subquasigroup Example1Q) (hne : W.Nonempty)
    (hnt : W ≠ ⊤) :
    W = example1W1234 ∨ W = example1W23 ∨ W = example1W3 :=
  Example1Q.subquasigroups_complete W hne hnt

/-! ### Algorithm 1: Orbit-Based Proper Subquasigroup Search -/

section SubquasigroupAlgorithm

/-- Computable `Finset` representing the orbit of `y` under `Quasigroup.leftMulPerm x`. -/
def leftMulOrbitFinset {Q : Type*} [Quasigroup Q] [Fintype Q] [DecidableEq Q] (x y : Q) :
    Finset Q :=
  ((List.range (Fintype.card Q)).map (fun s ↦ (Quasigroup.leftMulPerm x)^[s] y)).toFinset

/-- All distinct orbits of `Quasigroup.leftMulPerm x` on a finite quasigroup `Q`. -/
def leftMulOrbitsFinset {Q : Type*} [Quasigroup Q] [Fintype Q] [DecidableEq Q] (x : Q) :
    Finset (Finset Q) := (Finset.univ : Finset Q).image (leftMulOrbitFinset x)

/-- Computable Boolean check for multiplicative closure of a `Finset Q`. -/
def isMulClosedFinset {Q : Type*} [Quasigroup Q] [DecidableEq Q] (W : Finset Q) : Bool :=
  decide (∀ x ∈ W, ∀ y ∈ W, x * y ∈ W)

section OrbitFinsetAPI

variable {Q : Type*} [Quasigroup Q] [Fintype Q] [DecidableEq Q]

/-- Membership in `leftMulOrbitFinset x y` coincides with membership in `leftMulOrbit x y`. -/
theorem mem_leftMulOrbitFinset_iff {x y z : Q} :
    z ∈ leftMulOrbitFinset x y ↔ z ∈ leftMulOrbit x y := by
  simp only [leftMulOrbitFinset, List.mem_toFinset, List.mem_map, List.mem_range, leftMulOrbit,
    Set.mem_range]
  constructor
  · rintro ⟨s, _, hs⟩; exact ⟨s, hs⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨d, hdpos, hdle, hd⟩ := perm_exists_pos_iterate_eq_self (Quasigroup.leftMulPerm x) y
    rw [Nat.card_eq_fintype_card] at hdle
    refine ⟨s % d, Nat.lt_of_lt_of_le (Nat.mod_lt s hdpos) hdle, ?_⟩
    have hdiv : s = s % d + (s / d) * d := by rw [add_comm]; exact (Nat.div_add_mod' s d).symm
    conv_rhs => rw [hdiv, Function.iterate_add_apply]
    rw [perm_iterate_mul_period (Quasigroup.leftMulPerm x) y hd (s / d)]

/-- `y` lies in `leftMulOrbitFinset x y`. -/
theorem mem_leftMulOrbitFinset_self (x y : Q) : y ∈ leftMulOrbitFinset x y :=
  mem_leftMulOrbitFinset_iff.mpr (mem_leftMulOrbit_self x y)

/-- `leftMulOrbitFinset x y` is nonempty. -/
theorem leftMulOrbitFinset_nonempty (x y : Q) : (leftMulOrbitFinset x y).Nonempty :=
  ⟨y, mem_leftMulOrbitFinset_self x y⟩

/-- Membership in `leftMulOrbitsFinset x`. -/
theorem leftMulOrbitFinset_mem_leftMulOrbitsFinset (x y : Q) :
    leftMulOrbitFinset x y ∈ leftMulOrbitsFinset x :=
  Finset.mem_image_of_mem _ (Finset.mem_univ y)

/-- If `z ∈ leftMulOrbitFinset x y`, then `leftMulOrbitFinset x z = leftMulOrbitFinset x y`. -/
theorem leftMulOrbitFinset_eq_of_mem {x y z : Q} (hz : z ∈ leftMulOrbitFinset x y) :
    leftMulOrbitFinset x z = leftMulOrbitFinset x y := by
  have hz' := mem_leftMulOrbitFinset_iff.mp hz
  ext w; rw [mem_leftMulOrbitFinset_iff, mem_leftMulOrbitFinset_iff]
  exact ⟨fun hw ↦ mem_leftMulOrbit_trans hz' hw,
    fun hw ↦ mem_leftMulOrbit_trans (mem_leftMulOrbit_symm hz') hw⟩

/-- Any two orbits of `Quasigroup.leftMulPerm x` are either equal or disjoint. -/
theorem leftMulOrbitFinset_eq_or_disjoint (x y₁ y₂ : Q) :
    leftMulOrbitFinset x y₁ = leftMulOrbitFinset x y₂ ∨
      Disjoint (leftMulOrbitFinset x y₁) (leftMulOrbitFinset x y₂) := by
  by_cases h : Disjoint (leftMulOrbitFinset x y₁) (leftMulOrbitFinset x y₂)
  · exact Or.inr h
  · left; rw [Finset.not_disjoint_iff] at h; obtain ⟨z, hz₁, hz₂⟩ := h
    rw [← leftMulOrbitFinset_eq_of_mem hz₁, ← leftMulOrbitFinset_eq_of_mem hz₂]

/-- If `x ∈ W` and `y ∈ W` for a subquasigroup `W`, then `leftMulOrbitFinset x y ⊆ W`. -/
theorem leftMulOrbitFinset_subset_subquasigroup {W : Subquasigroup Q} {x y : Q}
    (hx : x ∈ W) (hy : y ∈ W) {z : Q} (hz : z ∈ leftMulOrbitFinset x y) : z ∈ W :=
  (isSubquasigroup_iff_forall_leftMulOrbit_subset.mp W.isSubquasigroup₀ x hx y hy)
    (mem_leftMulOrbitFinset_iff.mp hz)

end OrbitFinsetAPI

/-- Candidate generation step for `σ_i` restricted to `allowed : Finset Q`. -/
def algoStepCands {Q : Type*} [Quasigroup Q] [Fintype Q] [DecidableEq Q]
    (i : Q) (allowed : Finset Q) : Finset (Finset Q) :=
  let n2 := Fintype.card Q / 2; let Oik := leftMulOrbitFinset i i
  if Oik.card ≤ n2 ∧ Oik ⊆ allowed then
    let other := (leftMulOrbitsFinset i).filter fun O ↦
      O ≠ Oik ∧ O ⊆ allowed ∧ O.card + Oik.card ≤ n2
    let validSets := other.powerset.filter fun s ↦ (s.biUnion id).card + Oik.card ≤ n2
    (validSets.image fun s ↦ Oik ∪ s.biUnion id).filter fun W ↦ isMulClosedFinset W
  else ∅

/-- Inner loop of Algorithm 1 iterating over elements of `s`. -/
def algoInnerLoop {Q : Type*} [Quasigroup Q] [Fintype Q] [LinearOrder Q] :
    ℕ → Finset (Finset Q) → Finset Q → Finset Q → Finset (Finset Q) × Finset Q
  | 0, l, sigma, _ => (l, sigma)
  | fuel + 1, l, sigma, s =>
    if hs : s.Nonempty then
      let j := s.min' hs
      algoInnerLoop fuel (l ∪ algoStepCands j s) (insert j sigma) (s.erase j)
    else (l, sigma)

/-- Outer loop of Algorithm 1 scanning remaining row indices `Finset.univ \ sigma`. -/
def algoOuterLoop {Q : Type*} [Quasigroup Q] [Fintype Q] [LinearOrder Q] :
    ℕ → Finset (Finset Q) → Finset Q → Finset Q → Finset (Finset Q)
  | 0, l, _, _ => l
  | fuel + 1, l, sigma, sigmaPrime =>
    if h : (Finset.univ \ sigma).Nonempty then
      let i := (Finset.univ \ sigma).min' h; let sigma1 := insert i sigma
      let l1 := l ∪ algoStepCands i (Finset.univ \ sigmaPrime)
      let res := algoInnerLoop (Fintype.card Q) l1 sigma1 (l1.biUnion id \ sigma1)
      algoOuterLoop fuel res.1 res.2 (insert i sigmaPrime)
    else l

/-- Orbit-based search algorithm finding proper nonempty subquasigroups of a finite `Q`. -/
def findSubquasigroupsAlgo (Q : Type*) [Quasigroup Q] [Fintype Q] [LinearOrder Q] :
    Finset (Finset Q) := algoOuterLoop (Fintype.card Q) ∅ ∅ ∅

section AlgoSoundness

variable {Q : Type*} [Quasigroup Q] [Fintype Q] [LinearOrder Q]

private lemma mem_algoStepCands_spec {i : Q} {allowed W : Finset Q}
    (hW : W ∈ algoStepCands i allowed) :
    Quasigroup.IsSubquasigroup₀ (W : Set Q) ∧ W.Nonempty ∧ (W : Set Q) ≠ Set.univ := by
  dsimp only [algoStepCands] at hW
  split_ifs at hW with hOik
  · simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset] at hW
    rcases hW with ⟨⟨s, ⟨_, hsle⟩, rfl⟩, hclosed⟩
    have hmul : ∀ ⦃x y : Q⦄, x ∈ ((leftMulOrbitFinset i i ∪ s.biUnion id : Finset Q) : Set Q) →
        y ∈ ((leftMulOrbitFinset i i ∪ s.biUnion id : Finset Q) : Set Q) →
        x * y ∈ ((leftMulOrbitFinset i i ∪ s.biUnion id : Finset Q) : Set Q) := fun x y hx hy ↦ by
      simp only [isMulClosedFinset, decide_eq_true_eq] at hclosed; exact hclosed x hx y hy
    refine ⟨Quasigroup.isSubquasigroup₀_of_finite_mul_mem hmul,
      ⟨i, Finset.mem_union_left _ (mem_leftMulOrbitFinset_self i i)⟩, fun huniv ↦ ?_⟩
    have hcard : (leftMulOrbitFinset i i ∪ s.biUnion id).card = Fintype.card Q := by
      rw [← Set.ncard_coe_finset, huniv, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hle := Finset.card_union_le (leftMulOrbitFinset i i) (s.biUnion id)
    have hpos : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨i⟩; omega
  · simp at hW

private lemma algoInnerLoop_sound (fuel : ℕ) (l : Finset (Finset Q)) (sigma s : Finset Q)
    (hl : ∀ W ∈ l, Quasigroup.IsSubquasigroup₀ (W : Set Q) ∧ W.Nonempty ∧ (W : Set Q) ≠ Set.univ)
    {W : Finset Q} (hW : W ∈ (algoInnerLoop fuel l sigma s).1) :
    Quasigroup.IsSubquasigroup₀ (W : Set Q) ∧ W.Nonempty ∧ (W : Set Q) ≠ Set.univ := by
  induction fuel generalizing l sigma s with
  | zero => exact hl W hW
  | succ fuel ih =>
    rw [algoInnerLoop] at hW; split_ifs at hW with hs
    · exact ih _ _ _ (fun U hU ↦ (Finset.mem_union.mp hU).elim (hl U) mem_algoStepCands_spec) hW
    · exact hl W hW

private lemma algoOuterLoop_sound (fuel : ℕ) (l : Finset (Finset Q)) (sigma sigmaPrime : Finset Q)
    (hl : ∀ W ∈ l,
      Quasigroup.IsSubquasigroup₀ (W : Set Q) ∧ W.Nonempty ∧ (W : Set Q) ≠ Set.univ)
    {W : Finset Q} (hW : W ∈ algoOuterLoop fuel l sigma sigmaPrime) :
    Quasigroup.IsSubquasigroup₀ (W : Set Q) ∧ W.Nonempty ∧ (W : Set Q) ≠ Set.univ := by
  induction fuel generalizing l sigma sigmaPrime with
  | zero => exact hl W hW
  | succ fuel ih =>
    rw [algoOuterLoop] at hW; split_ifs at hW with h
    · exact ih _ _ _ (fun _ hU ↦ algoInnerLoop_sound (Fintype.card Q) _ _ _
        (fun V hV ↦ (Finset.mem_union.mp hV).elim (hl V) mem_algoStepCands_spec) hU) hW
    · exact hl W hW

/-- Every set returned by `findSubquasigroupsAlgo` is a nonempty proper subquasigroup of `Q`. -/
theorem mem_findSubquasigroupsAlgo_isSubquasigroup {W : Finset Q}
    (hW : W ∈ findSubquasigroupsAlgo Q) :
    Quasigroup.IsSubquasigroup₀ (W : Set Q) ∧ W.Nonempty ∧ (W : Set Q) ≠ Set.univ :=
  algoOuterLoop_sound (Fintype.card Q) ∅ ∅ ∅ (fun _ h ↦ (Finset.notMem_empty _ h).elim) hW

private lemma algoInnerLoop_subset (fuel : ℕ) (l : Finset (Finset Q)) (sigma s : Finset Q) :
    l ⊆ (algoInnerLoop fuel l sigma s).1 := by
  induction fuel generalizing l sigma s with
  | zero => exact Finset.Subset.rfl
  | succ fuel ih =>
    rw [algoInnerLoop]; split_ifs with hs
    · exact Finset.Subset.trans Finset.subset_union_left (ih _ _ _)
    · exact Finset.Subset.rfl

private lemma algoInnerLoop_empty (fuel : ℕ) (l : Finset (Finset Q)) (sigma : Finset Q) :
    algoInnerLoop fuel l sigma ∅ = (l, sigma) := by
  cases fuel with
  | zero => rfl
  | succ m =>
    rw [algoInnerLoop]
    split_ifs with hs
    · exact absurd hs (by simp)
    · rfl

private lemma algoOuterLoop_succ_pos (fuel : ℕ) (l : Finset (Finset Q))
    (sigma sigmaPrime : Finset Q) (h : (Finset.univ \ sigma).Nonempty) :
    algoOuterLoop (fuel + 1) l sigma sigmaPrime =
      let i := (Finset.univ \ sigma).min' h
      let sigma1 := insert i sigma
      let l1 := l ∪ algoStepCands i (Finset.univ \ sigmaPrime)
      let res := algoInnerLoop (Fintype.card Q) l1 sigma1 (l1.biUnion id \ sigma1)
      algoOuterLoop fuel res.1 res.2 (insert i sigmaPrime) := by
  rw [algoOuterLoop]
  split_ifs
  rfl

private lemma algoOuterLoop_subset (fuel : ℕ) (l : Finset (Finset Q))
    (sigma sigmaPrime : Finset Q) :
    l ⊆ algoOuterLoop fuel l sigma sigmaPrime := by
  induction fuel generalizing l sigma sigmaPrime with
  | zero => exact Finset.Subset.rfl
  | succ fuel ih =>
    by_cases h : (Finset.univ \ sigma).Nonempty
    · rw [algoOuterLoop_succ_pos fuel l sigma sigmaPrime h]
      let i := (Finset.univ \ sigma).min' h
      let sigma1 := insert i sigma
      let l1 := l ∪ algoStepCands i (Finset.univ \ sigmaPrime)
      let res := algoInnerLoop (Fintype.card Q) l1 sigma1 (l1.biUnion id \ sigma1)
      exact Finset.Subset.trans
        (Finset.Subset.trans Finset.subset_union_left (algoInnerLoop_subset _ _ _ _))
        (ih res.1 res.2 (insert i sigmaPrime))
    · rw [algoOuterLoop]
      split_ifs
      exact Finset.Subset.rfl

private lemma mem_algoStepCands_of_subquasigroup (W₀ : Subquasigroup Q) (hnt : W₀ ≠ ⊤)
    (Wfin : Finset Q) (hWfin_mem : ∀ x : Q, x ∈ Wfin ↔ x ∈ W₀)
    {i₀ : Q} (hi₀ : i₀ ∈ W₀) {sigmaPrime : Finset Q}
    (hdisj : ∀ x ∈ sigmaPrime, ∀ w ∈ W₀, x ≠ w) :
    Wfin ∈ algoStepCands i₀ (Finset.univ \ sigmaPrime) := by
  have hWfin_coe : (Wfin : Set Q) = (W₀ : Set Q) := by ext x; simp [hWfin_mem]
  have hWfin_card : Wfin.card ≤ Fintype.card Q / 2 := by
    have hwall := wall_bound_ncard_le_half hnt
    rwa [← hWfin_coe, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hwall
  have hWfin_allowed : Wfin ⊆ Finset.univ \ sigmaPrime := fun w hw ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hsp ↦ hdisj w hsp w ((hWfin_mem w).mp hw) rfl⟩
  let Oik := leftMulOrbitFinset i₀ i₀
  have hOik_sub : Oik ⊆ Wfin := fun z hz ↦
    (hWfin_mem z).mpr (leftMulOrbitFinset_subset_subquasigroup hi₀ hi₀ hz)
  have hOik_card : Oik.card ≤ Fintype.card Q / 2 :=
    le_trans (Finset.card_le_card hOik_sub) hWfin_card
  let s : Finset (Finset Q) := (leftMulOrbitsFinset i₀).filter fun O ↦ O ≠ Oik ∧ O ⊆ Wfin
  have hs_sub : s ⊆ (leftMulOrbitsFinset i₀).filter (fun O ↦
      O ≠ Oik ∧ O ⊆ Finset.univ \ sigmaPrime ∧ O.card + Oik.card ≤ Fintype.card Q / 2) := by
    intro O hO
    simp only [s, Finset.mem_filter] at hO ⊢
    rcases hO with ⟨hOmem, hOne, hOsub⟩
    refine ⟨hOmem, hOne, hOsub.trans hWfin_allowed, ?_⟩
    rw [leftMulOrbitsFinset, Finset.mem_image] at hOmem
    rcases hOmem with ⟨y, _, rfl⟩
    rw [← Finset.card_union_of_disjoint
      ((leftMulOrbitFinset_eq_or_disjoint i₀ y i₀).resolve_left hOne)]
    exact le_trans (Finset.card_le_card (Finset.union_subset hOsub hOik_sub)) hWfin_card
  have hEq : Oik ∪ s.biUnion id = Wfin := by
    ext w; constructor
    · intro hw
      rcases Finset.mem_union.mp hw with hw | hw
      · exact hOik_sub hw
      · rw [Finset.mem_biUnion] at hw; rcases hw with ⟨O, hO, hwO⟩
        simp only [s, Finset.mem_filter] at hO; exact hO.2.2 hwO
    · intro hw
      let Ow := leftMulOrbitFinset i₀ w
      have hOw_sub : Ow ⊆ Wfin := fun z hz ↦
        (hWfin_mem z).mpr (leftMulOrbitFinset_subset_subquasigroup hi₀ ((hWfin_mem w).mp hw) hz)
      by_cases hOweq : Ow = Oik
      · exact Finset.mem_union_left _ (hOweq ▸ mem_leftMulOrbitFinset_self i₀ w)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Ow, Finset.mem_filter.mpr
          ⟨leftMulOrbitFinset_mem_leftMulOrbitsFinset i₀ w, hOweq, hOw_sub⟩,
          mem_leftMulOrbitFinset_self i₀ w⟩)
  have hs_disj : Disjoint Oik (s.biUnion id) := by
    rw [Finset.disjoint_left]; intro z hzO hzs; rw [Finset.mem_biUnion] at hzs
    rcases hzs with ⟨O, hO, hzO'⟩
    simp only [s, Finset.mem_filter, leftMulOrbitsFinset, Finset.mem_image] at hO
    rcases hO with ⟨⟨y, _, rfl⟩, hne, _⟩
    exact (Finset.disjoint_left.mp
      ((leftMulOrbitFinset_eq_or_disjoint i₀ i₀ y).resolve_left (Ne.symm hne))) hzO hzO'
  have hcard_valid : (s.biUnion id).card + Oik.card ≤ Fintype.card Q / 2 := by
    have h1 := Finset.card_union_of_disjoint hs_disj; rw [hEq] at h1; omega
  have hclosed : isMulClosedFinset Wfin = true := by
    simp only [isMulClosedFinset, decide_eq_true_eq]
    exact fun x hx y hy ↦ (hWfin_mem _).mpr (W₀.mul_mem ((hWfin_mem x).mp hx) ((hWfin_mem y).mp hy))
  dsimp only [algoStepCands]
  split_ifs with hcond
  · simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
    refine ⟨⟨s, ⟨hs_sub, hcard_valid⟩, hEq⟩, hclosed⟩
  · exact (hcond ⟨hOik_card, hOik_sub.trans hWfin_allowed⟩).elim

private lemma empty_outer_imp_false (W₀ : Subquasigroup Q) (hnt : W₀ ≠ ⊤)
    (Wfin : Finset Q) (hWfin_mem : ∀ x : Q, x ∈ Wfin ↔ x ∈ W₀)
    (hWfin_ne : Wfin.Nonempty) (fuel : ℕ) (l : Finset (Finset Q))
    (sigma sigmaPrime : Finset Q)
    (hres : algoOuterLoop fuel l sigma sigmaPrime = ∅) (hl : l = ∅) (heq : sigma = sigmaPrime)
    (hlt : ∀ x ∈ sigmaPrime, x < Wfin.min' hWfin_ne)
    (hcard : Fintype.card Q ≤ sigma.card + fuel) : False := by
  let i₀ := Wfin.min' hWfin_ne
  have hi₀_mem : i₀ ∈ W₀ := (hWfin_mem i₀).mp (Finset.min'_mem Wfin hWfin_ne)
  induction fuel generalizing l sigma sigmaPrime with
  | zero =>
    rw [add_zero] at hcard
    have huniv : sigma = Finset.univ :=
      Finset.eq_univ_of_card sigma (le_antisymm (Finset.card_le_univ _) hcard)
    exact (lt_irrefl i₀) (hlt i₀ (by rw [← heq, huniv]; exact Finset.mem_univ i₀))
  | succ fuel ih =>
    have hi₀_notMem : i₀ ∉ sigma := by rw [heq]; intro h; exact (lt_irrefl i₀) (hlt i₀ h)
    have hrem : (Finset.univ \ sigma).Nonempty :=
      ⟨i₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₀_notMem⟩⟩
    rw [algoOuterLoop_succ_pos fuel l sigma sigmaPrime hrem] at hres
    let i := (Finset.univ \ sigma).min' hrem
    let sigma1 := insert i sigma
    let l1 := l ∪ algoStepCands i (Finset.univ \ sigmaPrime)
    let res := algoInnerLoop (Fintype.card Q) l1 sigma1 (l1.biUnion id \ sigma1)
    have hi_le : i ≤ i₀ :=
      Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₀_notMem⟩)
    have hsub : l1 ⊆ algoOuterLoop fuel res.1 res.2 (insert i sigmaPrime) :=
      Finset.Subset.trans (algoInnerLoop_subset _ _ _ _)
        (algoOuterLoop_subset fuel res.1 res.2 (insert i sigmaPrime))
    have hcands_empty : algoStepCands i (Finset.univ \ sigmaPrime) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro W hW
      have hmem := hsub (Finset.mem_union_right _ hW)
      rw [hres] at hmem; exact Finset.notMem_empty W hmem
    rcases lt_or_eq_of_le hi_le with hilt | hieq
    · have hl1 : l1 = ∅ := by simp [l1, hl, hcands_empty]
      have hres_eq : res = (∅, sigma1) := by
        dsimp only [res]; rw [hl1, Finset.biUnion_empty, Finset.empty_sdiff, algoInnerLoop_empty]
      have hres' : algoOuterLoop fuel ∅ sigma1 (insert i sigmaPrime) = ∅ := by
        dsimp only at hres
        change algoOuterLoop fuel res.1 res.2 (insert i sigmaPrime) = ∅ at hres
        rwa [hres_eq] at hres
      refine ih ∅ sigma1 (insert i sigmaPrime) hres' rfl (by simp [sigma1, heq]) ?_ ?_
      · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hilt
        · exact hlt x hx
      · have hi_ns : i ∉ sigma := (Finset.mem_sdiff.mp (Finset.min'_mem _ hrem)).2
        simp [sigma1, Finset.card_insert_of_notMem hi_ns]; omega
    · have hdisj : ∀ x ∈ sigmaPrime, ∀ w ∈ W₀, x ≠ w := fun x hx w hw hxw ↦ by
        have h1 : x < i₀ := hlt x hx
        have h2 : i₀ ≤ w := Finset.min'_le Wfin w ((hWfin_mem w).mpr hw)
        subst hxw; exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl x)
      have hmem := mem_algoStepCands_of_subquasigroup W₀ hnt Wfin hWfin_mem hi₀_mem hdisj
      rw [← hieq] at hmem; rw [hcands_empty] at hmem; exact Finset.notMem_empty Wfin hmem

/-- Empty-output soundness of Algorithm 1: if `findSubquasigroupsAlgo Q = ∅`, then `Q`
possesses no nonempty proper subquasigroup. -/
theorem no_proper_subquasigroup_of_findSubquasigroupsAlgo_eq_empty
    (h : findSubquasigroupsAlgo Q = ∅) (W : Subquasigroup Q) (hne : W.Nonempty) : W = ⊤ := by
  classical
  by_contra hnt
  let Wfin : Finset Q := Finset.univ.filter (· ∈ W)
  have hWfin_mem : ∀ x : Q, x ∈ Wfin ↔ x ∈ W := by simp [Wfin]
  have hWfin_ne : Wfin.Nonempty := by
    obtain ⟨a, ha⟩ := hne; exact ⟨a, (hWfin_mem a).mpr ha⟩
  dsimp only [findSubquasigroupsAlgo] at h
  exact empty_outer_imp_false W hnt Wfin hWfin_mem hWfin_ne (Fintype.card Q) ∅ ∅ ∅ h rfl
    rfl (fun _ hx ↦ (Finset.notMem_empty _ hx).elim) (by simp)

end AlgoSoundness

/-- On `Example1Q`, `findSubquasigroupsAlgo` produces the three nonempty proper subquasigroups
`{0, 1, 2, 3}`, `{1, 2}`, and `{2}` (corresponding to `{1, 2, 3, 4}`, `{2, 3}`, `{3}`). -/
theorem findSubquasigroupsAlgo_example1 :
    findSubquasigroupsAlgo Example1Q =
      ({({⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩} : Finset Example1Q), {⟨1⟩, ⟨2⟩}, {⟨2⟩}} :
        Finset (Finset Example1Q)) := by
  decide

end SubquasigroupAlgorithm

/-! ### Diagonal Square Stabilization Criterion and Second Order-8 Example -/

section DiagonalCriterion

variable (Q : Type*) [Quasigroup Q]

/-- The diagonal-square iteration `diagSq Q k`: `diagSq Q 0 = Set.univ`, `diagSq Q 1` is the set
`{x * x | x : Q}` of diagonal entries, and `diagSq Q (k + 1) = (fun x ↦ x * x) '' diagSq Q k`. -/
def diagSq : ℕ → Set Q
  | 0 => Set.univ
  | k + 1 => (fun x : Q ↦ x * x) '' diagSq k

/-- Definitional characterization of `diagSq Q 1`. -/
theorem diagSq_one_eq : diagSq Q 1 = {z : Q | ∃ x : Q, x * x = z} := by ext z; simp [diagSq]

/-- Definitional unfolding of `diagSq Q (k + 1)`. -/
theorem diagSq_succ (k : ℕ) : diagSq Q (k + 1) = (fun x : Q ↦ x * x) '' diagSq Q k := rfl

/-- Computable `Finset Q` version of `diagSq Q`. -/
def diagSqFinset [Fintype Q] [DecidableEq Q] : ℕ → Finset Q
  | 0 => Finset.univ
  | k + 1 => (diagSqFinset k).image fun x : Q ↦ x * x

/-- Coercion compatibility between `diagSqFinset` and `diagSq`. -/
@[simp, norm_cast]
theorem coe_diagSqFinset [Fintype Q] [DecidableEq Q] (k : ℕ) :
    (diagSqFinset Q k : Set Q) = diagSq Q k := by
  induction k with
  | zero => simp [diagSqFinset, diagSq]
  | succ k ih => rw [diagSqFinset, Finset.coe_image, ih, diagSq]

variable {Q}

/-- Monotonic inclusion `diagSq Q (k + 1) ⊆ diagSq Q k`. -/
theorem diagSq_succ_subset (k : ℕ) : diagSq Q (k + 1) ⊆ diagSq Q k := by
  induction k with
  | zero => exact Set.subset_univ _
  | succ k ih => exact Set.image_mono ih

/-- On a finite quasigroup, there exists `k ≥ 1` such that `diagSq Q (k + 1) = diagSq Q k`. -/
theorem exists_pos_diagSq_stabilizes [Finite Q] :
    ∃ k : ℕ, 1 ≤ k ∧ diagSq Q (k + 1) = diagSq Q k := by
  by_contra h; push Not at h
  have hstrict : ∀ k : ℕ, 1 ≤ k → (diagSq Q (k + 1)).ncard < (diagSq Q k).ncard := fun k hk ↦
    Set.ncard_lt_ncard ((diagSq_succ_subset k).ssubset_of_ne (h k hk))
  have hdec : ∀ m : ℕ, (diagSq Q (m + 1)).ncard + m ≤ (diagSq Q 1).ncard := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => have := hstrict (m + 1) (by omega); omega
  have := hdec ((diagSq Q 1).ncard + 1); omega

/-- Diagonal-square simplicity criterion: on any quasigroup `Q`, `Q` has no nonempty proper
subquasigroup if and only if every element of `diagSq Q k` generates `⊤`. -/
theorem no_proper_subquasigroup_iff_diagSq_gen (k : ℕ) :
    (∀ W : Subquasigroup Q, W.Nonempty → W = ⊤) ↔
      ∀ a ∈ diagSq Q k, Subquasigroup.subquasigroupClosure ({a} : Set Q) = ⊤ := by
  constructor
  · intro hno a _
    exact hno (Subquasigroup.subquasigroupClosure ({a} : Set Q))
      ⟨a, Subquasigroup.subset_subquasigroupClosure ({a} : Set Q) rfl⟩
  · intro hgen W ⟨a₀, ha₀⟩
    have hex : ∀ m : ℕ, ∃ a ∈ W, a ∈ diagSq Q m := fun m ↦ by
      induction m with
      | zero => exact ⟨a₀, ha₀, trivial⟩
      | succ m ih => obtain ⟨a, haW, haD⟩ := ih; exact ⟨a * a, W.mul_mem haW haW, ⟨a, haD, rfl⟩⟩
    obtain ⟨a, haW, haD⟩ := hex k
    have htop := hgen a haD
    have hle := Subquasigroup.subquasigroupClosure_minimal (Set.singleton_subset_iff.mpr haW)
    rw [htop] at hle; exact top_unique hle

/-- Stabilized diagonal-square criterion: there exists `k ≥ 1` with `diagSq Q (k + 1) = diagSq Q k`
such that `Q` has no nonempty proper subquasigroup iff every `a ∈ diagSq Q k` generates `⊤`. -/
theorem exists_diagSq_stabilized_criterion [Finite Q] :
    ∃ k : ℕ, 1 ≤ k ∧ diagSq Q (k + 1) = diagSq Q k ∧
      ((∀ W : Subquasigroup Q, W.Nonempty → W = ⊤) ↔
        ∀ a ∈ diagSq Q k, Subquasigroup.subquasigroupClosure ({a} : Set Q) = ⊤) :=
  let ⟨k, hk1, hk⟩ := exists_pos_diagSq_stabilizes (Q := Q)
  ⟨k, hk1, hk, no_proper_subquasigroup_iff_diagSq_gen k⟩

end DiagonalCriterion

/-- The second order-`8` quasigroup in Section 3, where `⟨0⟩, ..., ⟨7⟩` represent elements
`1, ..., 8` of the source Latin square. -/
@[ext]
structure Example3Order8 where
  /-- Zero-based index in `Fin 8` (corresponding to `val.val + 1` in `{1, ..., 8}`). -/
  val : Fin 8
  deriving DecidableEq

namespace Example3Order8

instance : Fintype Example3Order8 :=
  Fintype.ofEquiv (Fin 8) ⟨Example3Order8.mk, Example3Order8.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance : LinearOrder Example3Order8 where
  le x y := x.val ≤ y.val; lt x y := x.val < y.val; le_refl _ := le_rfl
  le_trans _ _ _ := le_trans; lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := Example3Order8.ext (le_antisymm h1 h2); le_total _ _ := le_total _ _
  toDecidableLE x y := inferInstanceAs (Decidable (x.val ≤ y.val))
  toDecidableLT x y := inferInstanceAs (Decidable (x.val < y.val)); toDecidableEq := inferInstance

/-- Multiplication table on `Fin 8` for `Example3Order8`. -/
def mulFin (i j : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => ![1, 4, 7, 2, 6, 5, 3, 0] j | 1 => ![2, 0, 5, 1, 3, 7, 6, 4] j
  | 2 => ![3, 5, 0, 6, 2, 4, 1, 7] j | 3 => ![7, 6, 1, 5, 4, 2, 0, 3] j
  | 4 => ![5, 3, 2, 7, 0, 1, 4, 6] j | 5 => ![4, 1, 6, 0, 7, 3, 5, 2] j
  | 6 => ![6, 7, 4, 3, 1, 0, 2, 5] j | _ => ![0, 2, 3, 4, 5, 6, 7, 1] j

/-- Left division table on `Fin 8` for `Example3Order8`. -/
def ldivFin (i j : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => ![7, 0, 3, 6, 1, 5, 4, 2] j | 1 => ![1, 3, 0, 4, 7, 2, 6, 5] j
  | 2 => ![2, 6, 4, 0, 5, 1, 3, 7] j | 3 => ![6, 2, 5, 7, 4, 3, 1, 0] j
  | 4 => ![4, 5, 2, 1, 6, 0, 7, 3] j | 5 => ![3, 1, 7, 5, 0, 6, 2, 4] j
  | 6 => ![5, 4, 6, 3, 2, 7, 0, 1] j | _ => ![0, 7, 1, 2, 3, 4, 5, 6] j

/-- Right division table on `Fin 8` for `Example3Order8`. -/
def rdivFin (i j : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => ![7, 1, 2, 5, 4, 6, 3, 0] j | 1 => ![0, 5, 3, 1, 6, 4, 2, 7] j
  | 2 => ![1, 7, 4, 0, 2, 3, 6, 5] j | 3 => ![2, 4, 7, 6, 1, 5, 0, 3] j
  | 4 => ![5, 0, 6, 7, 3, 2, 4, 1] j | 5 => ![4, 2, 1, 3, 7, 0, 5, 6] j
  | 6 => ![6, 3, 5, 2, 0, 7, 1, 4] j | _ => ![3, 6, 0, 4, 5, 1, 7, 2] j

private theorem mul_ldiv_fin : ∀ i j : Fin 8, mulFin i (ldivFin i j) = j := by decide
private theorem ldiv_mul_fin : ∀ i j : Fin 8, ldivFin i (mulFin i j) = j := by decide
private theorem rdiv_mul_fin : ∀ i j : Fin 8, mulFin (rdivFin i j) j = i := by decide
private theorem mul_rdiv_fin : ∀ i j : Fin 8, rdivFin (mulFin i j) j = i := by decide

instance instQuasigroup : Quasigroup Example3Order8 where
  mul x y := ⟨mulFin x.val y.val⟩; ldiv x y := ⟨ldivFin x.val y.val⟩
  rdiv x y := ⟨rdivFin x.val y.val⟩
  mul_ldiv_cancel x y := Example3Order8.ext (by exact mul_ldiv_fin x.val y.val)
  ldiv_mul_cancel x y := Example3Order8.ext (by exact ldiv_mul_fin x.val y.val)
  rdiv_mul_cancel x y := Example3Order8.ext (by exact rdiv_mul_fin x.val y.val)
  mul_rdiv_cancel x y := Example3Order8.ext (by exact mul_rdiv_fin x.val y.val)

private lemma gen_top_zero :
    Subquasigroup.subquasigroupClosure ({(⟨0⟩ : Example3Order8)} : Set Example3Order8) = ⊤ := by
  rw [← Subquasigroup.coe_subquasigroupClosure_eq_univ_iff]; ext ⟨x⟩
  simp only [Set.mem_univ, iff_true, SetLike.mem_coe]
  let e := Example3Order8.mk
  let W := Subquasigroup.subquasigroupClosure ({e 0} : Set Example3Order8)
  have h0 : e 0 ∈ W := Subquasigroup.subset_subquasigroupClosure _ rfl
  have h1 : e 1 ∈ W := (by decide : e 0 * e 0 = e 1) ▸ W.mul_mem h0 h0
  have h4 : e 4 ∈ W := (by decide : e 0 * e 1 = e 4) ▸ W.mul_mem h0 h1
  have h2 : e 2 ∈ W := (by decide : e 1 * e 0 = e 2) ▸ W.mul_mem h1 h0
  have h7 : e 7 ∈ W := (by decide : e 0 * e 2 = e 7) ▸ W.mul_mem h0 h2
  have h6 : e 6 ∈ W := (by decide : e 0 * e 4 = e 6) ▸ W.mul_mem h0 h4
  have h5 : e 5 ∈ W := (by decide : e 1 * e 2 = e 5) ▸ W.mul_mem h1 h2
  have h3 : e 3 ∈ W := (by decide : e 1 * e 4 = e 3) ▸ W.mul_mem h1 h4
  fin_cases x <;> assumption

private lemma gen_top_one :
    Subquasigroup.subquasigroupClosure ({(⟨1⟩ : Example3Order8)} : Set Example3Order8) = ⊤ := by
  let e := Example3Order8.mk
  let W := Subquasigroup.subquasigroupClosure ({e 1} : Set Example3Order8)
  have h1 : e 1 ∈ W := Subquasigroup.subset_subquasigroupClosure _ rfl
  have h0 : e 0 ∈ W := (by decide : e 1 * e 1 = e 0) ▸ W.mul_mem h1 h1
  have hle := Subquasigroup.subquasigroupClosure_minimal (Set.singleton_subset_iff.mpr h0)
  rw [gen_top_zero] at hle; exact top_unique hle

private lemma gen_top_three :
    Subquasigroup.subquasigroupClosure ({(⟨3⟩ : Example3Order8)} : Set Example3Order8) = ⊤ := by
  let e := Example3Order8.mk
  let W := Subquasigroup.subquasigroupClosure ({e 3} : Set Example3Order8)
  have h3 : e 3 ∈ W := Subquasigroup.subset_subquasigroupClosure _ rfl
  have h5 : e 5 ∈ W := (by decide : e 3 * e 3 = e 5) ▸ W.mul_mem h3 h3
  have h2 : e 2 ∈ W := (by decide : e 3 * e 5 = e 2) ▸ W.mul_mem h3 h5
  have h0 : e 0 ∈ W := (by decide : e 5 * e 3 = e 0) ▸ W.mul_mem h5 h3
  have hle := Subquasigroup.subquasigroupClosure_minimal (Set.singleton_subset_iff.mpr h0)
  rw [gen_top_zero] at hle; exact top_unique hle

private lemma gen_top_five :
    Subquasigroup.subquasigroupClosure ({(⟨5⟩ : Example3Order8)} : Set Example3Order8) = ⊤ := by
  let e := Example3Order8.mk
  let W := Subquasigroup.subquasigroupClosure ({e 5} : Set Example3Order8)
  have h5 : e 5 ∈ W := Subquasigroup.subset_subquasigroupClosure _ rfl
  have h3 : e 3 ∈ W := (by decide : e 5 * e 5 = e 3) ▸ W.mul_mem h5 h5
  have hle := Subquasigroup.subquasigroupClosure_minimal (Set.singleton_subset_iff.mpr h3)
  rw [gen_top_three] at hle; exact top_unique hle

end Example3Order8

/-- The diagonal-square set `D_1` of `Example3Order8` is `{0, 1, 2, 3, 5}` (`{1, 2, 3, 4, 6}`). -/
theorem example3_diagSq_one :
    diagSq Example3Order8 1 = {(⟨0⟩ : Example3Order8), ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨5⟩} := by
  rw [← coe_diagSqFinset, show diagSqFinset Example3Order8 1 =
    ({⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨5⟩} : Finset Example3Order8) by decide]; simp

/-- The second diagonal-square set `D_2` of `Example3Order8` is `{0, 1, 3, 5}` (`{1, 2, 4, 6}`). -/
theorem example3_diagSq_two :
    diagSq Example3Order8 2 = {(⟨0⟩ : Example3Order8), ⟨1⟩, ⟨3⟩, ⟨5⟩} := by
  rw [← coe_diagSqFinset, show diagSqFinset Example3Order8 2 =
    ({⟨0⟩, ⟨1⟩, ⟨3⟩, ⟨5⟩} : Finset Example3Order8) by decide]; simp

/-- In `Example3Order8`, the diagonal-square sequence stabilizes at `D_3 = D_2`. -/
theorem example3_diagSq_three_eq_two :
    diagSq Example3Order8 3 = diagSq Example3Order8 2 := by
  rw [← coe_diagSqFinset, ← coe_diagSqFinset,
    show diagSqFinset Example3Order8 3 = diagSqFinset Example3Order8 2 by decide]

/-- Every element of `D_2` generates the full quasigroup `Example3Order8`. -/
theorem example3_diagSq_gen_top :
    ∀ a ∈ diagSq Example3Order8 2,
      Subquasigroup.subquasigroupClosure ({a} : Set Example3Order8) = ⊤ := by
  intro a ha; rw [example3_diagSq_two] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact Example3Order8.gen_top_zero
  · exact Example3Order8.gen_top_one
  · exact Example3Order8.gen_top_three
  · exact Example3Order8.gen_top_five

/-- `Example3Order8` has no nonempty proper subquasigroups. -/
theorem example3_no_proper_subquasigroup :
    ∀ W : Subquasigroup Example3Order8, W.Nonempty → W = ⊤ :=
  (no_proper_subquasigroup_iff_diagSq_gen 2).mpr example3_diagSq_gen_top

/-- Algorithm 1 confirms that `Example3Order8` has no nonempty proper subquasigroups. -/
theorem example3_findSubquasigroupsAlgo_eq_empty :
    findSubquasigroupsAlgo Example3Order8 = ∅ := by decide

/-! ### Algorithm 2: Single-Element Subquasigroup Closure -/

section ElementClosureAlgorithm

section Seq

variable {Q : Type*} [Quasigroup Q] [DecidableEq Q]

/-- One closure step `A ↦ (A * A) ∪ A` on `Finset Q`. -/
def genClosureStep (A : Finset Q) : Finset Q :=
  A.biUnion (fun x ↦ A.image fun y ↦ x * y) ∪ A

/-- Iterative sequence `A_k` starting from `A_0 = {a}` and `A_{k+1} = A_k * A_k ∪ A_k`. -/
def genClosureSeq (a : Q) : ℕ → Finset Q
  | 0 => {a}
  | k + 1 => genClosureStep (genClosureSeq a k)

private lemma mem_genClosureStep {A : Finset Q} {z : Q} :
    z ∈ genClosureStep A ↔ (∃ x ∈ A, ∃ y ∈ A, x * y = z) ∨ z ∈ A := by
  simp [genClosureStep]

/-- Every term `genClosureSeq a k` is contained in `genClosureSeq a (k + 1)`. -/
theorem genClosureSeq_subset_succ (a : Q) (k : ℕ) :
    genClosureSeq a k ⊆ genClosureSeq a (k + 1) := Finset.subset_union_right

/-- `genClosureSeq a` is monotone in the step index. -/
theorem genClosureSeq_monotone (a : Q) : Monotone (genClosureSeq a) :=
  monotone_nat_of_le_succ (genClosureSeq_subset_succ a)

/-- Incremental decomposition of `genClosureSeq a (k + 2)` in terms of the new layer
`genClosureSeq a (k + 1) \ genClosureSeq a k`. -/
theorem genClosureSeq_incremental (a : Q) (k : ℕ) :
    genClosureSeq a (k + 2) =
      let B := genClosureSeq a (k + 1) \ genClosureSeq a k
      let C := genClosureSeq a k
      (B.biUnion fun x ↦ B.image fun y ↦ x * y) ∪
        (B.biUnion fun x ↦ C.image fun y ↦ x * y) ∪
        (C.biUnion fun x ↦ B.image fun y ↦ x * y) ∪
        genClosureSeq a (k + 1) := by
  have hBC : genClosureSeq a k ⊆ genClosureSeq a (k + 1) := genClosureSeq_subset_succ a k
  ext z; rw [genClosureSeq, mem_genClosureStep]
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro (⟨x, hx, y, hy, rfl⟩ | hz)
    · by_cases hxk : x ∈ genClosureSeq a k <;> by_cases hyk : y ∈ genClosureSeq a k
      · right; rw [genClosureSeq, mem_genClosureStep]; exact Or.inl ⟨x, hxk, y, hyk, rfl⟩
      · left; right; exact ⟨x, hxk, y, ⟨hy, hyk⟩, rfl⟩
      · left; left; right; exact ⟨x, ⟨hx, hxk⟩, y, hyk, rfl⟩
      · left; left; left; exact ⟨x, ⟨hx, hxk⟩, y, ⟨hy, hyk⟩, rfl⟩
    · right; exact hz
  · rintro (((⟨x, ⟨hx, _⟩, y, ⟨hy, _⟩, rfl⟩ | ⟨x, ⟨hx, _⟩, y, hy, rfl⟩) |
        ⟨x, hx, y, ⟨hy, _⟩, rfl⟩) | hz)
    · left; exact ⟨x, hx, y, hy, rfl⟩
    · left; exact ⟨x, hx, y, hBC hy, rfl⟩
    · left; exact ⟨x, hBC hx, y, hy, rfl⟩
    · right; exact hz

/-- Because `Q` is finite, the closure sequence `genClosureSeq a` stabilizes. -/
theorem exists_genClosureSeq_stabilizes [Finite Q] (a : Q) :
    ∃ k : ℕ, genClosureSeq a (k + 1) = genClosureSeq a k := by
  have : Fintype Q := Fintype.ofFinite Q; by_contra h; push Not at h
  have hstrict : ∀ k : ℕ, (genClosureSeq a k).card < (genClosureSeq a (k + 1)).card := fun k ↦
    Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨genClosureSeq_subset_succ a k, Ne.symm (h k)⟩)
  have hinc : ∀ k : ℕ, k + 1 ≤ (genClosureSeq a k).card := fun k ↦ by
    induction k with
    | zero => simp [genClosureSeq]
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hstrict k))
  have hle := le_trans (hinc (Fintype.card Q)) (Finset.card_le_univ _); omega

/-- Every element of `genClosureSeq a k` belongs to `Subquasigroup.subquasigroupClosure {a}`. -/
theorem genClosureSeq_subset_closure (a : Q) (k : ℕ) :
    (genClosureSeq a k : Set Q) ⊆ (Subquasigroup.subquasigroupClosure ({a} : Set Q) : Set Q) := by
  induction k with
  | zero =>
    intro x hx; simp only [genClosureSeq, Finset.coe_singleton, Set.mem_singleton_iff] at hx
    rw [hx]; exact Subquasigroup.subset_subquasigroupClosure ({a} : Set Q) rfl
  | succ k ih =>
    intro z hz; rw [Finset.mem_coe, genClosureSeq, mem_genClosureStep] at hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩ | hz
    · exact (Subquasigroup.subquasigroupClosure ({a} : Set Q)).mul_mem (ih hx) (ih hy)
    · exact ih hz

end Seq

/-- Loop iteration for Algorithm 2. -/
def genSubquasigroupAlgoLoop (Q : Type*) [Quasigroup Q] [Fintype Q] [DecidableEq Q] :
    ℕ → Finset Q → Finset Q
  | 0, A => A
  | fuel + 1, A =>
    let A' := genClosureStep A
    if Fintype.card Q / 2 < A'.card then Finset.univ
    else if A' = A then A else genSubquasigroupAlgoLoop Q fuel A'

variable {Q : Type*} [Quasigroup Q] [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
private lemma subquasigroupClosure_eq_top_of_half_lt_subset {a : Q} {A : Finset Q}
    (hsub : (A : Set Q) ⊆ (Subquasigroup.subquasigroupClosure ({a} : Set Q) : Set Q))
    (hcard : Fintype.card Q / 2 < A.card) :
    Subquasigroup.subquasigroupClosure ({a} : Set Q) = ⊤ := by
  by_contra hnt; have hwall := wall_bound_ncard_le_half hnt
  have hle : A.card ≤ (Subquasigroup.subquasigroupClosure ({a} : Set Q) : Set Q).ncard := by
    rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub
  rw [Nat.card_eq_fintype_card] at hwall; omega

/-- When `genClosureSeq a (k + 1) = genClosureSeq a k`, `genClosureSeq a k` is a subquasigroup
equal to `Subquasigroup.subquasigroupClosure {a}`, and `a` generates `⊤` iff
`genClosureSeq a k = Finset.univ`. -/
theorem genClosureSeq_eq_closure_of_stabilized {a : Q} {k : ℕ}
    (hk : genClosureSeq a (k + 1) = genClosureSeq a k) :
    Quasigroup.IsSubquasigroup₀ (genClosureSeq a k : Set Q) ∧
      (genClosureSeq a k : Set Q) = (Subquasigroup.subquasigroupClosure ({a} : Set Q) : Set Q) ∧
      (Subquasigroup.subquasigroupClosure ({a} : Set Q) = ⊤ ↔ genClosureSeq a k = Finset.univ) := by
  have hmul : ∀ ⦃x y : Q⦄, x ∈ (genClosureSeq a k : Set Q) →
      y ∈ (genClosureSeq a k : Set Q) → x * y ∈ (genClosureSeq a k : Set Q) := fun x y hx hy ↦ by
    have hmem : x * y ∈ genClosureSeq a (k + 1) :=
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩)
    rw [hk] at hmem; exact hmem
  have ha : a ∈ genClosureSeq a k :=
    genClosureSeq_monotone a (Nat.zero_le k) (by simp [genClosureSeq])
  have hle := Subquasigroup.subquasigroupClosure_minimal (W := Subquasigroup.ofFiniteMulMem hmul)
    (Set.singleton_subset_iff.mpr ha)
  have heq : (genClosureSeq a k : Set Q) =
      (Subquasigroup.subquasigroupClosure ({a} : Set Q) : Set Q) :=
    Set.Subset.antisymm (genClosureSeq_subset_closure a k) hle
  refine ⟨Quasigroup.isSubquasigroup₀_of_finite_mul_mem hmul, heq, ?_⟩
  rw [← Subquasigroup.coe_subquasigroupClosure_eq_univ_iff, ← heq, Finset.coe_eq_univ]

/-- If `(genClosureSeq a k).card > Fintype.card Q / 2`, then `a` generates `Q`. -/
theorem subquasigroupClosure_eq_top_of_half_lt_genClosureSeq {a : Q} {k : ℕ}
    (hcard : Fintype.card Q / 2 < (genClosureSeq a k).card) :
    Subquasigroup.subquasigroupClosure ({a} : Set Q) = ⊤ :=
  subquasigroupClosure_eq_top_of_half_lt_subset (genClosureSeq_subset_closure a k) hcard

/-- If a stabilized set `genClosureSeq a k` has `(genClosureSeq a k).card > Fintype.card Q / 2`,
then `genClosureSeq a k = Finset.univ`. -/
theorem genClosureSeq_eq_univ_of_stabilized_of_half_lt {a : Q} {k : ℕ}
    (hk : genClosureSeq a (k + 1) = genClosureSeq a k)
    (hcard : Fintype.card Q / 2 < (genClosureSeq a k).card) : genClosureSeq a k = Finset.univ :=
  (genClosureSeq_eq_closure_of_stabilized hk).2.2.mp
    (subquasigroupClosure_eq_top_of_half_lt_genClosureSeq hcard)

/-- Algorithm 2: computes the subquasigroup generated by `a : Q`, returning `Finset.univ` early as
soon as the closure iterate exceeds `|Q| / 2` elements. -/
def genSubquasigroupAlgo (a : Q) : Finset Q := genSubquasigroupAlgoLoop Q (Fintype.card Q) {a}

private lemma genSubquasigroupAlgoLoop_eq_closure (a : Q) (fuel : ℕ) (A : Finset Q) (ha : a ∈ A)
    (hsub : (A : Set Q) ⊆ (Subquasigroup.subquasigroupClosure ({a} : Set Q) : Set Q))
    (hfuel : Fintype.card Q ≤ A.card + fuel) :
    (genSubquasigroupAlgoLoop Q fuel A : Set Q) =
      (Subquasigroup.subquasigroupClosure ({a} : Set Q) : Set Q) := by
  induction fuel generalizing A with
  | zero =>
    rw [add_zero] at hfuel
    have huniv : A = Finset.univ :=
      Finset.eq_univ_of_card A (le_antisymm (Finset.card_le_univ _) hfuel)
    have hsubU : (Set.univ : Set Q) ⊆
        (Subquasigroup.subquasigroupClosure ({a} : Set Q) : Set Q) := by
      rwa [← Finset.coe_univ, ← huniv]
    rw [genSubquasigroupAlgoLoop, huniv, Finset.coe_univ]
    exact (Set.univ_subset_iff.mp hsubU).symm
  | succ fuel ih =>
    rw [genSubquasigroupAlgoLoop]; let A' := genClosureStep A
    have hAA' : A ⊆ A' := Finset.subset_union_right
    have hsub' : (A' : Set Q) ⊆ (Subquasigroup.subquasigroupClosure ({a} : Set Q) : Set Q) := by
      intro z hz; rw [Finset.mem_coe, mem_genClosureStep] at hz
      rcases hz with ⟨x, hx, y, hy, rfl⟩ | hz
      · exact (Subquasigroup.subquasigroupClosure ({a} : Set Q)).mul_mem (hsub hx) (hsub hy)
      · exact hsub hz
    change ((if Fintype.card Q / 2 < A'.card then Finset.univ
      else if A' = A then A else genSubquasigroupAlgoLoop Q fuel A' : Finset Q) : Set Q) = _
    split_ifs with hhalf heq
    · rw [subquasigroupClosure_eq_top_of_half_lt_subset hsub' hhalf,
        Subquasigroup.coe_top, Finset.coe_univ]
    · have hmul : ∀ ⦃x y : Q⦄, x ∈ (A : Set Q) → y ∈ (A : Set Q) → x * y ∈ (A : Set Q) :=
        fun x y hx hy ↦ by
          have hmem : x * y ∈ A' := Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩)
          rw [heq] at hmem; exact hmem
      exact Set.Subset.antisymm hsub (Subquasigroup.subquasigroupClosure_minimal
        (W := Subquasigroup.ofFiniteMulMem hmul) (Set.singleton_subset_iff.mpr ha))
    · exact ih A' (hAA' ha) hsub' (by
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAA', Ne.symm heq⟩); omega)

/-- Correctness of Algorithm 2: `genSubquasigroupAlgo a` computes `subquasigroupClosure {a}`. -/
theorem genSubquasigroupAlgo_eq_closure (a : Q) :
    (genSubquasigroupAlgo a : Set Q) =
      (Subquasigroup.subquasigroupClosure ({a} : Set Q) : Set Q) := by
  refine genSubquasigroupAlgoLoop_eq_closure a (Fintype.card Q) {a} (by simp) ?_ (by simp)
  intro x hx; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
  rw [hx]; exact Subquasigroup.subset_subquasigroupClosure ({a} : Set Q) rfl

/-- A finite quasigroup `Q` has no nonempty proper subquasigroup iff
`genSubquasigroupAlgo a = Finset.univ` for every `a : Q`. -/
theorem no_proper_subquasigroup_iff_forall_genSubquasigroupAlgo_eq_univ :
    (∀ W : Subquasigroup Q, W.Nonempty → W = ⊤) ↔
      ∀ a : Q, genSubquasigroupAlgo a = Finset.univ := by
  constructor
  · intro h a
    rw [← Finset.coe_eq_univ, genSubquasigroupAlgo_eq_closure,
      Subquasigroup.coe_subquasigroupClosure_eq_univ_iff]
    exact h _ ⟨a, Subquasigroup.subset_subquasigroupClosure ({a} : Set Q) rfl⟩
  · intro h W ⟨a, ha⟩
    have huniv : Subquasigroup.subquasigroupClosure ({a} : Set Q) = ⊤ := by
      rw [← Subquasigroup.coe_subquasigroupClosure_eq_univ_iff, ← genSubquasigroupAlgo_eq_closure,
        h a, Finset.coe_univ]
    have hle :=
      Subquasigroup.subquasigroupClosure_minimal (W := W) (Set.singleton_subset_iff.mpr ha)
    rw [huniv] at hle; exact top_unique hle

end ElementClosureAlgorithm

end Papers.arxiv_2112_05516
