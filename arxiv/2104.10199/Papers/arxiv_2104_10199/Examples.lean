module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Lages, Pedro Lopes, Petr
   Vojtěchovský, "A Sufficient Condition for a Quandle to be Latin", arXiv:2104.10199,
   https://arxiv.org/abs/2104.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.CycleStructure
public import Papers.arxiv_2104_10199.Defs
public import Papers.arxiv_2104_10199.CycleRefinement

import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Concrete Examples, Cyclic Type, Sharpness Remarks, and Further Connections

Formalization of the concrete quandle examples, cyclic-type criterion, sharpness remarks, and
Section 4 connections from António Lages, Pedro Lopes, and Petr Vojtěchovský, *A Sufficient
Condition for a Quandle to be Latin* (`arXiv:2104.10199`,
`main.tex`, lines 129--154, 172, 263--315), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `Papers.arxiv_2104_10199.Q62.act'_zero_values`, `Papers.arxiv_2104_10199.Q62.act'_zero_eq`,
  `Papers.arxiv_2104_10199.Q62.fullCycleType_act'_zero`,
  `Papers.arxiv_2104_10199.Q62.isConnected`,
  `Papers.arxiv_2104_10199.Q62.connectedProfile_eq`,
  `Papers.arxiv_2104_10199.Q62.not_isLatin`,
  `Papers.arxiv_2104_10199.Q62.hasRegularCycle_act'_zero`: Example 2.2 analysis of $Q_{6,2}$.
- `Papers.arxiv_2104_10199.Q94.isConnected`,
  `Papers.arxiv_2104_10199.Q94.act'_zero_eq_formPerm`,
  `Papers.arxiv_2104_10199.Q94.fullCycleType_act'_zero`,
  `Papers.arxiv_2104_10199.Q94.connectedProfile_eq`, `Papers.arxiv_2104_10199.Q94.isLatin`,
  `Papers.arxiv_2104_10199.Q94.leftTransZero`,
  `Papers.arxiv_2104_10199.Q94.leftTransZero_apply`,
  `Papers.arxiv_2104_10199.Q94.leftTransZero_eq_formPerm`,
  `Papers.arxiv_2104_10199.Q94.orbitsFinset_act'_zero`,
  `Papers.arxiv_2104_10199.Q94.orbitsFinset_leftTransZero`,
  `Papers.arxiv_2104_10199.Q94.prop_RL_joint_hypotheses`,
  `Papers.arxiv_2104_10199.Q94.hasRegularCycle_act'_zero`,
  `Papers.arxiv_2104_10199.Q94.remark_i_strict_refinement`: Example 3.6 and Remark 3.8(i) on
  $Q_{9,4}$, including Proposition 3.3 joint satisfiability and strict cycle refinement.
- `Papers.arxiv_2104_10199.isLatin_of_cyclic_type`,
  `Papers.arxiv_2104_10199.dihedral_three_cyclic_type_witness`: Example 3.7 on quandles of
  cyclic type.
- `Papers.arxiv_2104_10199.remarkTwoQuandle_fullCycleType_act'_zero`,
  `Papers.arxiv_2104_10199.remarkTwoQuandle_nodup_fullCycleType_act'_zero`,
  `Papers.arxiv_2104_10199.remarkTwoQuandle_not_bijective_leftTrans_zero`,
  `Papers.arxiv_2104_10199.remarkTwoQuandle_not_unique_fixedPt`: Remark 3.8(ii) sharpness
  counterexample on `RemarkTwoQuandle`.
- `Papers.arxiv_2104_10199.dihedral_five_latin_with_repeat_profile`,
  `Papers.arxiv_2104_10199.hayashi_holds_on_Q62_and_Q94`: Section 4 connections to profiles
  with repeats and Hayashi's conjecture on $Q_{6,2}$ and $Q_{9,4}$.

## Source correspondence
`main.tex` (lines 129--154, 172, 263--315):
- Example 2.2 and ``: `Q62.act'_zero_values`, `Q62.act'_zero_eq`,
  `Q62.fullCycleType_act'_zero`, `Q62.isConnected`, `Q62.connectedProfile_eq`,
  `Q62.not_isLatin`, `Q62.hasRegularCycle_act'_zero`.
- Example 3.6 and ``: `Q94.isConnected`, `Q94.act'_zero_eq_formPerm`,
  `Q94.fullCycleType_act'_zero`, `Q94.connectedProfile_eq`, `Q94.isLatin`,
  `Q94.prop_RL_joint_hypotheses`, `Q94.hasRegularCycle_act'_zero`.
- Example 3.7 (quandles of cyclic type): `isLatin_of_cyclic_type`,
  `dihedral_three_cyclic_type_witness`.
- Remark 3.8(i): `Q94.leftTransZero`, `Q94.leftTransZero_apply`, `Q94.leftTransZero_eq_formPerm`,
  `Q94.orbitsFinset_act'_zero`, `Q94.orbitsFinset_leftTransZero`,
  `Q94.remark_i_strict_refinement`.
- Remark 3.8(ii): `remarkTwoQuandle_fullCycleType_act'_zero`,
  `remarkTwoQuandle_nodup_fullCycleType_act'_zero`,
  `remarkTwoQuandle_not_bijective_leftTrans_zero`, `remarkTwoQuandle_not_unique_fixedPt`.
- Section 4 (``): `dihedral_five_latin_with_repeat_profile`,
  `hayashi_holds_on_Q62_and_Q94`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2104_10199

open Quandle
open scoped Quandles

private lemma hasRegularCycle_of_fullCycleType_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    (heq : σ.fullCycleType = τ.fullCycleType) (hτ : τ.HasRegularCycle) :
    σ.HasRegularCycle := by
  have hord_eq : orderOf σ = orderOf τ := by
    rw [← Equiv.Perm.lcm_parts_partition σ, ← Equiv.Perm.fullCycleType_def, heq,
      Equiv.Perm.fullCycleType_def, Equiv.Perm.lcm_parts_partition]
  rw [Equiv.Perm.hasRegularCycle_iff_orderOf_mem_fullCycleType] at hτ ⊢
  rwa [hord_eq, heq]

/-! ### Example 2.2: The Connected Non-Latin Quandle $Q_{6,2}$ (``) -/

namespace Q62

/-- Explicit values of `Rack.act' (Q62.ofFin 0)` on `ofFin 0 .. ofFin 5`, realizing the cycle
decomposition `(0)(2)(1 5 3 4)`. -/
theorem act'_zero_values :
    Rack.act' (ofFin 0) (ofFin 0) = ofFin 0 ∧
    Rack.act' (ofFin 0) (ofFin 1) = ofFin 5 ∧
    Rack.act' (ofFin 0) (ofFin 2) = ofFin 2 ∧
    Rack.act' (ofFin 0) (ofFin 3) = ofFin 4 ∧
    Rack.act' (ofFin 0) (ofFin 4) = ofFin 1 ∧
    Rack.act' (ofFin 0) (ofFin 5) = ofFin 3 := by
  simp only [Rack.act'_apply, act_eq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Rack.act' (Q62.ofFin 0)` equals the `4`-cycle `(1 5 3 4)` fixing `0` and `2`. -/
theorem act'_zero_eq :
    Rack.act' (ofFin 0) = List.formPerm [ofFin 1, ofFin 5, ofFin 3, ofFin 4] := by
  apply Equiv.Perm.ext
  intro x
  cases x with
  | ofFin v =>
    fin_cases v <;> simp [Rack.act'_apply, act_eq, Equiv.swap_apply_def, Q62.ext_iff]
    all_goals rfl

/-- The full cycle type of `Rack.act' (Q62.ofFin 0)` is `{1, 1, 4}` (cycle structure
`(1^2, 4)`). -/
theorem fullCycleType_act'_zero :
    Equiv.Perm.fullCycleType (Rack.act' (ofFin 0)) = {1, 1, 4} := by
  let c : Equiv.Perm (Fin 6) := List.formPerm [1, 5, 3, 4]
  have hconj : equivFinSix.permCongr (Rack.act' (ofFin 0)) = c := by
    ext i
    rw [Equiv.permCongr_apply, equivFinSix_symm_apply, Rack.act'_apply, act_eq,
      equivFinSix_apply]
    revert i
    decide
  have hc : c.IsCycle := List.isCycle_formPerm (by decide) (by decide)
  have hsupp : c.support = ({1, 5, 3, 4} : List (Fin 6)).toFinset :=
    List.support_formPerm_of_nodup [1, 5, 3, 4] (by decide) (fun _ h ↦ by simp at h)
  have hcard_supp : c.support.card = 4 := by rw [hsupp]; decide
  rw [← Equiv.Perm.fullCycleType_permCongr equivFinSix (Rack.act' (ofFin 0)), hconj,
    Equiv.Perm.fullCycleType_def, Equiv.Perm.parts_partition_of_isCycle hc, hcard_supp,
    Fintype.card_fin]
  decide

private def reachFromZero : Q62 → Rack.innerAutSubgroup Q62
  | ⟨0⟩ => 1
  | ⟨1⟩ => ⟨Rack.innerAut (ofFin 5), Rack.innerAut_mem_innerAutSubgroup _⟩
  | ⟨2⟩ =>
    ⟨Rack.innerAut (ofFin 1) * Rack.innerAut (ofFin 1),
      Subgroup.mul_mem _ (Rack.innerAut_mem_innerAutSubgroup _)
        (Rack.innerAut_mem_innerAutSubgroup _)⟩
  | ⟨3⟩ => ⟨Rack.innerAut (ofFin 4), Rack.innerAut_mem_innerAutSubgroup _⟩
  | ⟨4⟩ => ⟨Rack.innerAut (ofFin 1), Rack.innerAut_mem_innerAutSubgroup _⟩
  | ⟨5⟩ => ⟨Rack.innerAut (ofFin 3), Rack.innerAut_mem_innerAutSubgroup _⟩

private lemma reachFromZero_smul (y : Q62) : reachFromZero y • ofFin 0 = y := by
  cases y with
  | ofFin v =>
    fin_cases v <;>
      simp [reachFromZero, Subgroup.smul_def, ShelfEquiv.mul_apply, Rack.innerAut_apply, act_eq]
    all_goals rfl

/-- `Q62` is connected. -/
theorem isConnected : Rack.IsConnected Q62 := by
  rw [Rack.isConnected_iff]
  refine ⟨inferInstance, fun x y ↦ ⟨reachFromZero y * (reachFromZero x)⁻¹, ?_⟩⟩
  calc (reachFromZero y * (reachFromZero x)⁻¹) • x
      = reachFromZero y • (reachFromZero x)⁻¹ • (reachFromZero x • ofFin 0) := by
          rw [mul_smul, reachFromZero_smul x]
    _ = reachFromZero y • ofFin 0 := by rw [inv_smul_smul]
    _ = y := reachFromZero_smul y

/-- The connected profile of `Q62` is `{1, 1, 4}` (cycle structure `(1^2, 4)`). -/
theorem connectedProfile_eq : Rack.connectedProfile isConnected = {1, 1, 4} := by
  rw [Rack.connectedProfile_eq_fullCycleType isConnected (ofFin 0), fullCycleType_act'_zero]

/-- `Q62` is not Latin, as `leftTrans (ofFin 0) (ofFin 0) = leftTrans (ofFin 0) (ofFin 2)`
(`0 * 0 = 0 = 0 * 2`). -/
theorem not_isLatin : ¬ Shelf.IsLatin Q62 := by
  intro h
  have hbij := isLatin_iff_forall_bijective_leftTrans.mp h (ofFin 0)
  have heq : leftTrans (ofFin 0) (ofFin 0) = leftTrans (ofFin 0) (ofFin 2) := by
    simp only [leftTrans_apply, act_eq]; rfl
  have h02 : (0 : Fin 6) = 2 := congrArg Q62.val (hbij.injective heq)
  exact absurd h02 (by decide)

/-- The right translation `Rack.act' (Q62.ofFin 0)` has order `4 ∈ {1, 1, 4}`, hence has a
regular cycle. -/
theorem hasRegularCycle_act'_zero : Equiv.Perm.HasRegularCycle (Rack.act' (ofFin 0)) := by
  have hord : orderOf (Rack.act' (ofFin 0)) = 4 := by
    rw [← Equiv.Perm.lcm_parts_partition, ← Equiv.Perm.fullCycleType_def, fullCycleType_act'_zero]
    decide
  rw [Equiv.Perm.hasRegularCycle_iff_orderOf_mem_fullCycleType, fullCycleType_act'_zero, hord]
  decide

end Q62

/-! ### Example 3.6 & Remark 3.8(i): $Q_{9,4}$ (``) -/

namespace Q94

/-- $Q_{9,4}$ is connected (`Rack.IsConnected Q94`). -/
theorem isConnected : Rack.IsConnected Q94 := by
  rw [Rack.isConnected_congr shelfEquivAlexander, Rack.isConnected_alexander_iff]
  intro y
  refine ⟨-y, ?_⟩
  change (1 - (alexanderUnit : ZMod 9)) • (-y) = y
  rw [coe_alexanderUnit, smul_eq_mul]
  ring

/-- Explicit cycle decomposition of `Rack.act' (Q94.ofFin 0)` as `(1, 2)(3, 6, 4, 8, 5, 7)` (with
fixed point `0`). -/
theorem act'_zero_eq_formPerm :
    (Rack.act' (ofFin 0) : Equiv.Perm Q94) =
      ([ofFin 1, ofFin 2] : List Q94).formPerm *
        ([ofFin 3, ofFin 6, ofFin 4, ofFin 8, ofFin 5, ofFin 7] : List Q94).formPerm := by
  apply Equiv.Perm.ext
  intro x
  cases x with
  | ofFin v =>
    fin_cases v <;> simp [Rack.act'_apply, act_eq, Equiv.swap_apply_def, Q94.ext_iff]
    all_goals rfl

/-- The full cycle type of `Rack.act' (Q94.ofFin 0)` is `{1, 2, 6}`. -/
theorem fullCycleType_act'_zero :
    Equiv.Perm.fullCycleType (Rack.act' (ofFin 0)) = {1, 2, 6} := by
  let c₂ : Equiv.Perm (Fin 9) := ([1, 2] : List (Fin 9)).formPerm
  let c₆ : Equiv.Perm (Fin 9) := ([3, 6, 4, 8, 5, 7] : List (Fin 9)).formPerm
  let σ : Equiv.Perm (Fin 9) := c₂ * c₆
  have hconj : equivFin.permCongr (Rack.act' (ofFin 0)) = σ := by
    ext i
    rw [Equiv.permCongr_apply, equivFin_symm_apply, Rack.act'_apply, act_eq, equivFin_apply]
    revert i
    decide
  have hcyc : σ.cycleType = {2, 6} := by
    have hprod : [c₂, c₆].prod = σ := by simp [σ]
    have h1 : ∀ τ ∈ [c₂, c₆], τ.IsCycle := by
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ'
      · exact List.isCycle_formPerm (by decide) (by decide)
      · rw [List.mem_singleton.mp hτ']
        exact List.isCycle_formPerm (by decide) (by decide)
    have h2 : [c₂, c₆].Pairwise Equiv.Perm.Disjoint :=
      List.pairwise_pair.mpr (Equiv.Perm.disjoint_iff_eq_or_eq.mpr (by decide))
    rw [Equiv.Perm.cycleType_eq [c₂, c₆] hprod h1 h2]
    have hc2 : c₂.support.card = 2 := by decide
    have hc6 : c₆.support.card = 6 := by decide
    simp [hc2, hc6]; rfl
  have hsup : σ.support.card = 8 := by decide
  rw [← Equiv.Perm.fullCycleType_permCongr equivFin (Rack.act' (ofFin 0)), hconj,
    Equiv.Perm.fullCycleType_def, Equiv.Perm.parts_partition, hcyc, hsup, Fintype.card_fin]
  decide

/-- The connected profile of $Q_{9,4}$ is `{1, 2, 6}`. -/
theorem connectedProfile_eq : Rack.connectedProfile isConnected = {1, 2, 6} := by
  rw [Rack.connectedProfile_eq_fullCycleType isConnected (ofFin 0), fullCycleType_act'_zero]

/-- $Q_{9,4}$ is Latin, deduced from its repetition-free connected profile `{1, 2, 6}`. -/
theorem isLatin : Shelf.IsLatin Q94 :=
  isLatin_of_isConnected_of_nodup_connectedProfile isConnected
    (by rw [connectedProfile_eq]; decide)

/-- The left translation permutation `L₀ : j ↦ leftTrans (ofFin 0) j` on $Q_{9,4}$. -/
def leftTransZero : Equiv.Perm Q94 where
  toFun j := ofFin (table 0 j.val)
  invFun j := ofFin (table 0 j.val)
  left_inv j := by cases j with | ofFin v => apply Q94.ext; revert v; decide
  right_inv j := by cases j with | ofFin v => apply Q94.ext; revert v; decide

/-- Pointwise evaluation of `Q94.leftTransZero` as `leftTrans (ofFin 0) j`. -/
@[simp, grind =] theorem leftTransZero_apply (j : Q94) :
    leftTransZero j = leftTrans (ofFin 0) j := by
  rw [leftTrans_apply, act_eq]; rfl

/-- Explicit cycle decomposition of `Q94.leftTransZero` as `(1, 2)(3, 8)(4, 7)(5, 6)` (with
fixed point `0`). -/
theorem leftTransZero_eq_formPerm :
    leftTransZero =
      ([ofFin 1, ofFin 2] : List Q94).formPerm *
        ([ofFin 3, ofFin 8] : List Q94).formPerm *
        ([ofFin 4, ofFin 7] : List Q94).formPerm *
        ([ofFin 5, ofFin 6] : List Q94).formPerm := by
  apply Equiv.Perm.ext
  intro x
  cases x with
  | ofFin v =>
    fin_cases v <;>
      simp [leftTransZero_apply, leftTrans_apply, act_eq, Equiv.swap_apply_def, Q94.ext_iff]
    all_goals rfl

private lemma permOrbit_eq_of_finMap (σ : Equiv.Perm Q94) {S : Finset (Fin 9)}
    {x : Fin 9} (hx : x ∈ S)
    (hinv : ∀ z ∈ S, (σ (ofFin z)).val ∈ S)
    (htrans : ∀ y ∈ S, ∃ k ∈ Finset.range 6, ((σ ^ k) (ofFin x)).val = y) :
    σ.permOrbit (ofFin x) = S.image ofFin := by
  have hpow_mem : ∀ n : ℕ, ((σ ^ n) (ofFin x)).val ∈ S := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← ofFin_val ((σ ^ n) (ofFin x))]
      exact hinv _ ih
  ext y
  rw [Equiv.Perm.mem_permOrbit, Finset.mem_image]
  refine ⟨fun hxy ↦ ?_, fun ⟨v, hv, hy⟩ ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
    exact ⟨_, hpow_mem n, rfl⟩
  · obtain ⟨k, _, hvk⟩ := htrans v hv
    refine ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast, ← hy]
    exact Q94.ext hvk

/-- Explicit orbit partition of `Rack.act' (Q94.ofFin 0)`:
`{0}`, `{1, 2}`, and `{3, 6, 4, 8, 5, 7}`. -/
theorem orbitsFinset_act'_zero :
    Equiv.Perm.orbitsFinset (Rack.act' (ofFin 0)) =
      { {ofFin 0}, {ofFin 1, ofFin 2},
        {ofFin 3, ofFin 6, ofFin 4, ofFin 8, ofFin 5, ofFin 7} } := by
  let r₀ : Equiv.Perm Q94 := Rack.act' (ofFin 0)
  have hr₀_val (v : Fin 9) : (r₀ (ofFin v)).val = table v 0 := by
    simp [r₀, Rack.act'_apply, act_eq]
  have hr₀_pow_val (k : ℕ) (v : Fin 9) :
      ((r₀ ^ k) (ofFin v)).val = (fun w ↦ table w 0)^[k] v := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← ofFin_val ((r₀ ^ k) (ofFin v)), hr₀_val, ih,
        Function.iterate_succ_apply']
  have ho0 : r₀.permOrbit (ofFin 0) = {ofFin 0} := by
    simpa [Finset.image_singleton] using permOrbit_eq_of_finMap r₀ (S := {0}) (x := 0)
      (by decide) (fun z hz ↦ by rw [hr₀_val]; revert z hz; decide)
      (fun y hy ↦ by simp only [hr₀_pow_val]; revert y hy; decide)
  have ho1 : r₀.permOrbit (ofFin 1) = {ofFin 1, ofFin 2} := by
    simpa [Finset.image_insert, Finset.image_singleton] using
      permOrbit_eq_of_finMap r₀ (S := {1, 2}) (x := 1)
        (by decide) (fun z hz ↦ by rw [hr₀_val]; revert z hz; decide)
        (fun y hy ↦ by simp only [hr₀_pow_val]; revert y hy; decide)
  have ho3 : r₀.permOrbit (ofFin 3) =
      {ofFin 3, ofFin 6, ofFin 4, ofFin 8, ofFin 5, ofFin 7} := by
    simpa [Finset.image_insert, Finset.image_singleton] using
      permOrbit_eq_of_finMap r₀ (S := {3, 6, 4, 8, 5, 7}) (x := 3)
        (by decide) (fun z hz ↦ by rw [hr₀_val]; revert z hz; decide)
        (fun y hy ↦ by simp only [hr₀_pow_val]; revert y hy; decide)
  have hcov : ∀ v : Fin 9,
      ofFin v ∈ ({ofFin 0} : Finset Q94) ∨
      ofFin v ∈ ({ofFin 1, ofFin 2} : Finset Q94) ∨
      ofFin v ∈ ({ofFin 3, ofFin 6, ofFin 4, ofFin 8, ofFin 5, ofFin 7} : Finset Q94) := by
    intro v
    fin_cases v <;> simp
  ext C
  simp only [Equiv.Perm.mem_orbitsFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨z, rfl⟩
    cases z with
    | ofFin v =>
      rcases hcov v with hz | hz | hz
      · rw [← ho0, Equiv.Perm.mem_permOrbit] at hz
        exact Or.inl ((Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr hz.symm).trans ho0)
      · rw [← ho1, Equiv.Perm.mem_permOrbit] at hz
        exact Or.inr (Or.inl ((Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr hz.symm).trans ho1))
      · rw [← ho3, Equiv.Perm.mem_permOrbit] at hz
        exact Or.inr (Or.inr ((Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr hz.symm).trans ho3))
  · rintro (rfl | rfl | rfl)
    · exact ⟨ofFin 0, ho0⟩
    · exact ⟨ofFin 1, ho1⟩
    · exact ⟨ofFin 3, ho3⟩

/-- Explicit orbit partition of `Q94.leftTransZero`:
`{0}`, `{1, 2}`, `{3, 8}`, `{4, 7}`, and `{5, 6}`. -/
theorem orbitsFinset_leftTransZero :
    leftTransZero.orbitsFinset =
      { {ofFin 0}, {ofFin 1, ofFin 2}, {ofFin 3, ofFin 8},
        {ofFin 4, ofFin 7}, {ofFin 5, ofFin 6} } := by
  have hl_val (v : Fin 9) : (leftTransZero (ofFin v)).val = table 0 v := by
    simp [leftTransZero_apply, leftTrans_apply, act_eq]
  have hl_pow_val (k : ℕ) (v : Fin 9) :
      ((leftTransZero ^ k) (ofFin v)).val = (fun w ↦ table 0 w)^[k] v := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← ofFin_val ((leftTransZero ^ k) (ofFin v)), hl_val,
        ih, Function.iterate_succ_apply']
  have ho0 : leftTransZero.permOrbit (ofFin 0) = {ofFin 0} := by
    simpa [Finset.image_singleton] using permOrbit_eq_of_finMap leftTransZero (S := {0}) (x := 0)
      (by decide) (fun z hz ↦ by rw [hl_val]; revert z hz; decide)
      (fun y hy ↦ by simp only [hl_pow_val]; revert y hy; decide)
  have ho1 : leftTransZero.permOrbit (ofFin 1) = {ofFin 1, ofFin 2} := by
    simpa [Finset.image_insert, Finset.image_singleton] using
      permOrbit_eq_of_finMap leftTransZero (S := {1, 2}) (x := 1)
        (by decide) (fun z hz ↦ by rw [hl_val]; revert z hz; decide)
        (fun y hy ↦ by simp only [hl_pow_val]; revert y hy; decide)
  have ho3 : leftTransZero.permOrbit (ofFin 3) = {ofFin 3, ofFin 8} := by
    simpa [Finset.image_insert, Finset.image_singleton] using
      permOrbit_eq_of_finMap leftTransZero (S := {3, 8}) (x := 3)
        (by decide) (fun z hz ↦ by rw [hl_val]; revert z hz; decide)
        (fun y hy ↦ by simp only [hl_pow_val]; revert y hy; decide)
  have ho4 : leftTransZero.permOrbit (ofFin 4) = {ofFin 4, ofFin 7} := by
    simpa [Finset.image_insert, Finset.image_singleton] using
      permOrbit_eq_of_finMap leftTransZero (S := {4, 7}) (x := 4)
        (by decide) (fun z hz ↦ by rw [hl_val]; revert z hz; decide)
        (fun y hy ↦ by simp only [hl_pow_val]; revert y hy; decide)
  have ho5 : leftTransZero.permOrbit (ofFin 5) = {ofFin 5, ofFin 6} := by
    simpa [Finset.image_insert, Finset.image_singleton] using
      permOrbit_eq_of_finMap leftTransZero (S := {5, 6}) (x := 5)
        (by decide) (fun z hz ↦ by rw [hl_val]; revert z hz; decide)
        (fun y hy ↦ by simp only [hl_pow_val]; revert y hy; decide)
  have hcov : ∀ v : Fin 9,
      ofFin v ∈ ({ofFin 0} : Finset Q94) ∨
      ofFin v ∈ ({ofFin 1, ofFin 2} : Finset Q94) ∨
      ofFin v ∈ ({ofFin 3, ofFin 8} : Finset Q94) ∨
      ofFin v ∈ ({ofFin 4, ofFin 7} : Finset Q94) ∨
      ofFin v ∈ ({ofFin 5, ofFin 6} : Finset Q94) := by
    intro v
    fin_cases v <;> simp
  ext C
  simp only [Equiv.Perm.mem_orbitsFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨z, rfl⟩
    cases z with
    | ofFin v =>
      rcases hcov v with hz | hz | hz | hz | hz
      · rw [← ho0, Equiv.Perm.mem_permOrbit] at hz
        exact Or.inl ((Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr hz.symm).trans ho0)
      · rw [← ho1, Equiv.Perm.mem_permOrbit] at hz
        exact Or.inr (Or.inl ((Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr hz.symm).trans ho1))
      · rw [← ho3, Equiv.Perm.mem_permOrbit] at hz
        exact Or.inr (Or.inr (Or.inl
          ((Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr hz.symm).trans ho3)))
      · rw [← ho4, Equiv.Perm.mem_permOrbit] at hz
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ((Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr hz.symm).trans ho4))))
      · rw [← ho5, Equiv.Perm.mem_permOrbit] at hz
        exact Or.inr (Or.inr (Or.inr (Or.inr
          ((Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr hz.symm).trans ho5))))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨ofFin 0, ho0⟩
    · exact ⟨ofFin 1, ho1⟩
    · exact ⟨ofFin 3, ho3⟩
    · exact ⟨ofFin 4, ho4⟩
    · exact ⟨ofFin 5, ho5⟩

/-- `(Q94, ofFin 0)` jointly satisfies both hypotheses of Proposition 3.3: `Rack.act' (ofFin 0)`
has distinct cycle lengths (`{1, 2, 6}`) and every right translation has a unique fixed point. -/
theorem prop_RL_joint_hypotheses :
    (Equiv.Perm.fullCycleType (Rack.act' (ofFin 0))).Nodup ∧
      ∀ i : Q94, ∃! j : Q94, Rack.act' i j = j :=
  ⟨by rw [fullCycleType_act'_zero]; decide, existsUnique_fixedPt_of_isLatin isLatin⟩

/-- The right translation `Rack.act' (Q94.ofFin 0)` has order `6 ∈ {1, 2, 6}`, hence has a
regular cycle. -/
theorem hasRegularCycle_act'_zero : Equiv.Perm.HasRegularCycle (Rack.act' (ofFin 0)) := by
  have hord : orderOf (Rack.act' (ofFin 0)) = 6 := by
    rw [← Equiv.Perm.lcm_parts_partition, ← Equiv.Perm.fullCycleType_def, fullCycleType_act'_zero]
    decide
  rw [Equiv.Perm.hasRegularCycle_iff_orderOf_mem_fullCycleType, fullCycleType_act'_zero, hord]
  decide

/-- The cycle decomposition of `Q94.leftTransZero` strictly refines that of
`Rack.act' (Q94.ofFin 0)`, so not every cycle of `L₀` coincides with a cycle of `R₀`. -/
theorem remark_i_strict_refinement :
    ∃ C ∈ leftTransZero.orbitsFinset,
      ∀ D ∈ Equiv.Perm.orbitsFinset (Rack.act' (ofFin 0)), C ≠ D := by
  rw [orbitsFinset_leftTransZero, orbitsFinset_act'_zero]
  refine ⟨{ofFin 3, ofFin 8}, by simp, fun D hD hEq ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with rfl | rfl | rfl
  · have h3 : ofFin 3 ∈ ({ofFin 0} : Finset Q94) := hEq ▸ (by simp)
    simp [Q94.ext_iff] at h3
  · have h3 : ofFin 3 ∈ ({ofFin 1, ofFin 2} : Finset Q94) := hEq ▸ (by simp)
    simp [Q94.ext_iff] at h3
  · have h6 : ofFin 6 ∈ ({ofFin 3, ofFin 8} : Finset Q94) := hEq.symm ▸ (by simp)
    simp [Q94.ext_iff] at h6

end Q94

/-! ### Example 3.7: Quandles of Cyclic Type -/

/-- Every finite connected quandle of cyclic type (`Rack.connectedProfile hconn = {1, ℓ}` with
`1 < ℓ`) is Latin. -/
theorem isLatin_of_cyclic_type {X : Type*} [Fintype X] [DecidableEq X] [Quandle X]
    (hconn : Rack.IsConnected X) {ℓ : ℕ} (hℓ : 1 < ℓ)
    (hp : Rack.connectedProfile hconn = {1, ℓ}) :
    Shelf.IsLatin X := by
  have hnodup : (Rack.connectedProfile hconn).Nodup := by
    rw [hp]
    change (1 ::ₘ ({ℓ} : Multiset ℕ)).Nodup
    rw [Multiset.nodup_cons, Multiset.mem_singleton]
    exact ⟨by omega, Multiset.nodup_singleton ℓ⟩
  exact isLatin_of_isConnected_of_nodup_connectedProfile hconn hnodup

/-- Concrete witness of a quandle of cyclic type: `Dihedral 3` is connected with connected
profile `{1, 2}`, hence Latin via `isLatin_of_cyclic_type`. -/
theorem dihedral_three_cyclic_type_witness :
    ∃ hconn : Rack.IsConnected (Dihedral 3),
      Rack.connectedProfile hconn = {1, 2} ∧ Shelf.IsLatin (Dihedral 3) := by
  have hconn : Rack.IsConnected (Dihedral 3) := isConnected_dihedral_of_odd ⟨1, rfl⟩
  have hp : Rack.connectedProfile hconn = {1, 2} := connectedProfile_dihedral_three hconn
  exact ⟨hconn, hp, isLatin_of_cyclic_type hconn (by decide) hp⟩

/-! ### Remark 3.8(ii): Sharpness Counterexample for Unique Fixed Points -/

/-- In `RemarkTwoQuandle`, `Rack.act' (.ofFin 0)` is the transposition swapping `1` and `2`, so
its full cycle type `{1, 2}` has distinct cycle lengths. -/
theorem remarkTwoQuandle_fullCycleType_act'_zero :
    Equiv.Perm.fullCycleType (Rack.act' (.ofFin 0 : RemarkTwoQuandle)) = {1, 2} := by
  have hconj : RemarkTwoQuandle.equivFin.permCongr (Rack.act' (.ofFin 0 : RemarkTwoQuandle)) =
      Equiv.swap (1 : Fin 3) 2 := by
    ext i
    rw [Equiv.permCongr_apply, RemarkTwoQuandle.equivFin_symm_apply, Rack.act'_apply,
      RemarkTwoQuandle.act_eq, RemarkTwoQuandle.equivFin_apply]
    revert i
    decide
  rw [← Equiv.Perm.fullCycleType_permCongr RemarkTwoQuandle.equivFin
      (Rack.act' (.ofFin 0 : RemarkTwoQuandle)),
    hconj, Equiv.Perm.fullCycleType_def,
    Equiv.Perm.parts_partition_swap (by decide : (1 : Fin 3) ≠ 2), Fintype.card_fin]
  decide

/-- The full cycle type `{1, 2}` of `Rack.act' (.ofFin 0 : RemarkTwoQuandle)` has distinct cycle
lengths. -/
theorem remarkTwoQuandle_nodup_fullCycleType_act'_zero :
    (Equiv.Perm.fullCycleType (Rack.act' (.ofFin 0 : RemarkTwoQuandle))).Nodup := by
  rw [remarkTwoQuandle_fullCycleType_act'_zero]
  decide

/-- In `RemarkTwoQuandle`, the left translation `leftTrans (RemarkTwoQuandle.ofFin 0)` is constant
`ofFin 0`, hence not bijective. -/
theorem remarkTwoQuandle_not_bijective_leftTrans_zero :
    ¬ Function.Bijective (leftTrans (RemarkTwoQuandle.ofFin 0)) := by
  intro hbij
  have heq : leftTrans (RemarkTwoQuandle.ofFin 0) (.ofFin 0) =
      leftTrans (RemarkTwoQuandle.ofFin 0) (.ofFin 1) := by
    simp only [leftTrans_apply, RemarkTwoQuandle.act_eq]; rfl
  have h01 : (0 : Fin 3) = 1 := congrArg RemarkTwoQuandle.val (hbij.injective heq)
  exact absurd h01 (by decide)

/-- In `RemarkTwoQuandle`, `Rack.act' (.ofFin 1)` fixes every element, so not every right
translation has a unique fixed point. -/
theorem remarkTwoQuandle_not_unique_fixedPt :
    ¬ ∀ i : RemarkTwoQuandle, ∃! j : RemarkTwoQuandle, Rack.act' i j = j := by
  intro h
  have h0 : Rack.act' (RemarkTwoQuandle.ofFin 1) (.ofFin 0) = .ofFin 0 := by
    simp only [Rack.act'_apply, RemarkTwoQuandle.act_eq]; rfl
  have h1 : Rack.act' (RemarkTwoQuandle.ofFin 1) (.ofFin 1) = .ofFin 1 := Quandle.fix
  have h01 : (0 : Fin 3) = 1 := congrArg RemarkTwoQuandle.val ((h (.ofFin 1)).unique h0 h1)
  exact absurd h01 (by decide)

/-! ### Section 4: Profiles with Repeats and Hayashi's Conjecture (``) -/

/-- `Dihedral 5` witnesses that a finite connected quandle can be Latin while its connected
profile `{1, 2, 2}` has repeated cycle lengths (and thus falls outside Theorem 3.4). -/
theorem dihedral_five_latin_with_repeat_profile :
    ∃ hconn : Rack.IsConnected (Dihedral 5),
      Shelf.IsLatin (Dihedral 5) ∧ Rack.connectedProfile hconn = {1, 2, 2} ∧
        ¬ (Rack.connectedProfile hconn).Nodup := by
  have hconn : Rack.IsConnected (Dihedral 5) := isConnected_dihedral_of_odd ⟨2, rfl⟩
  have hl : Shelf.IsLatin (Dihedral 5) := isLatin_dihedral_of_odd ⟨2, rfl⟩
  have hp : Rack.connectedProfile hconn = {1, 2, 2} := connectedProfile_dihedral_five hconn
  refine ⟨hconn, hl, hp, ?_⟩
  rw [hp]
  decide

/-- Hayashi's conjecture holds unconditionally on both `Q62` and `Q94`: by connectedness, every
right translation shares the cycle structure of `Rack.act' (ofFin 0)`, hence has a regular
cycle. -/
theorem hayashi_holds_on_Q62_and_Q94 :
    (∀ x : Q62, Equiv.Perm.HasRegularCycle (Rack.act' x)) ∧
      (∀ x : Q94, Equiv.Perm.HasRegularCycle (Rack.act' x)) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · exact hasRegularCycle_of_fullCycleType_eq
      (all_act'_same_cycleStructure_of_isConnected Q62.isConnected x (Q62.ofFin 0))
      Q62.hasRegularCycle_act'_zero
  · exact hasRegularCycle_of_fullCycleType_eq
      (all_act'_same_cycleStructure_of_isConnected Q94.isConnected x (Q94.ofFin 0))
      Q94.hasRegularCycle_act'_zero

end Papers.arxiv_2104_10199

end
