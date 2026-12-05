module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili,
   "Right-cancellable protomodular algebras", arXiv:2103.00278 (v1),
   https://arxiv.org/abs/2103.00278. Original paper copyright (c) 2021 Dali Zangurashvili,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2103_00278.Defs
public import Papers.arxiv_2103_00278.HigherAssoc
public import Papers.arxiv_2103_00278.RightCancellable
public import Papers.arxiv_2103_00278.PointedEquiv

/-!
# Source Discrepancy Counterexamples and Sharp Repairs

Formal counterexamples and non-vacuity witnesses for the two repairable statement discrepancies in
Dali Zangurashvili, *Right-cancellable protomodular algebras* (`arXiv:2103.00278v1`):

1. **Example 3.4 (`main.tex:263`)**: The literal definition of block $t_2$ prints
   "$a_1 > 1$ and either $a_2 \le 1$ or $a_2 \le 1$", repeating $a_2 \le 1$ instead of $a_3 \le 1$.
   Under the literal predicate, `(⟨2⟩, ⟨2⟩, ⟨0⟩)` falls into none of $t_0, t_1, t_2, t_3$
   (`ex34_literal_t2_uncovered`), whereas replacing the second condition with $a_3 \le 1$ gives a
   unique partition of $\{0, 1, 2, 3\}^3$ matching `Ex34Alg.rowVal` (`ex34_repaired_partition`).
2. **Proposition 5.7 (`main.tex:797, 824`)**: For $n = 1$, the unqualified statement asserts that
   groups in $(RC\text{-}\mathbb{V}_1)_*$ correspond precisely to triples $(A, \sigma, \rho)$ in
   $\mathbb{Y}_1$ with $\sigma = \rho = 1_A$. Both functor directions falsify this literal claim
   when the distinguished basepoint differs from the group unit (`const 0` vs `base` / `ρ 1 0 ≠ 1`),
   witnessed on `Multiplicative ℤ` by `prop57_literal_group_counterexample_ynObj` and
   `prop57_literal_group_counterexample_pointed`, while `prop57_repaired_nonvacuity` exhibits both
   basepoint-aligned and shifted nontrivial models of the sharp criterion from `PointedEquiv.lean`.

## Source correspondence
`arXiv:2103.00278v1`: Section 3 (Example 3.4, `main.tex:263`) and Section 5 (Proposition 5.7,
`main.tex:797, 824`). See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2103_00278

attribute [local simp, local grind =] ProtomodularAlgebra.alpha_self
attribute [local simp] ProtomodularAlgebra.theta_alpha
attribute [local simp, local grind =] LeftSemiloop.div_self LeftSemiloop.div_mul_cancel
attribute [local simp, local grind =] RightSemiloop.ldiv_self RightSemiloop.mul_ldiv_cancel
attribute [local instance] RCVnPointedObj.inst
attribute [local instance] YnObj.group
attribute [local instance] RCVnObj.inst
attribute [local instance] PrincipalActionQuadObj.group PrincipalActionQuadObj.mulAction
/-! ### 1. Example 3.4 Literal Block Definition Discrepancy (`main.tex:263`) -/

section Ex34Literal

/-- Literal block `t₀` condition from Example 3.4 (`main.tex:263`). -/
@[expose] def ex34LitInT0 (a₀ a₁ a₂ : Fin 4) : Prop := a₀ ≤ 1 ∧ a₁ ≤ 1 ∧ a₂ ≤ 1

/-- Literal block `t₁` condition from Example 3.4 (`main.tex:263`). -/
@[expose] def ex34LitInT1 (a₀ a₁ a₂ : Fin 4) : Prop := a₀ ≤ 1 ∧ (1 < a₁ ∨ 1 < a₂)

/-- Literal block `t₂` condition printed in Example 3.4 (`main.tex:263`), repeating `a₁ ≤ 1`. -/
@[expose] def ex34LitInT2 (a₀ a₁ _a₂ : Fin 4) : Prop := 1 < a₀ ∧ (a₁ ≤ 1 ∨ a₁ ≤ 1)

/-- Literal block `t₃` condition from Example 3.4 (`main.tex:263`). -/
@[expose] def ex34LitInT3 (a₀ a₁ a₂ : Fin 4) : Prop := 1 < a₀ ∧ 1 < a₁ ∧ 1 < a₂

/-- **Erratum 1 (counterexample)**: Under the literal block conditions of Example 3.4
(`main.tex:263`), where `t₂` repeats `a₁ ≤ 1 ∨ a₁ ≤ 1`, the triple `(2, 2, 0)` belongs to none of
`t₀, t₁, t₂, t₃`. -/
theorem ex34_literal_t2_uncovered :
    ∃ a₀ a₁ a₂ : Fin 4,
      ¬ ex34LitInT0 a₀ a₁ a₂ ∧ ¬ ex34LitInT1 a₀ a₁ a₂ ∧
      ¬ ex34LitInT2 a₀ a₁ a₂ ∧ ¬ ex34LitInT3 a₀ a₁ a₂ := by
  refine ⟨2, 2, 0, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ex34LitInT0, ex34LitInT1, ex34LitInT2, ex34LitInT3] <;>
    decide

/-- Repaired block membership predicate `r ∈ {0, 1, 2, 3}` for Example 3.4, replacing the
duplicate `a₁ ≤ 1` disjunct in `t₂` by `a₂ ≤ 1`. -/
@[expose] def ex34RepBlock (r a₀ a₁ a₂ : Fin 4) : Prop :=
  if r = 0 then a₀ ≤ 1 ∧ a₁ ≤ 1 ∧ a₂ ≤ 1
  else if r = 1 then a₀ ≤ 1 ∧ (1 < a₁ ∨ 1 < a₂)
  else if r = 2 then 1 < a₀ ∧ (a₁ ≤ 1 ∨ a₂ ≤ 1)
  else 1 < a₀ ∧ 1 < a₁ ∧ 1 < a₂

/-- **Erratum 1 (sharp repair)**: Replacing the duplicated conjunct in `t₂` by `a₂ ≤ 1` yields a
unique partition of `Fin 4 × Fin 4 × Fin 4` coinciding with `Ex34Alg.rowVal`. -/
theorem ex34_repaired_partition (a₀ a₁ a₂ : Fin 4) :
    ∀ r : Fin 4, ex34RepBlock r a₀ a₁ a₂ ↔ r = Ex34Alg.rowVal a₀ a₁ a₂ := by
  intro r
  revert a₀ a₁ a₂ r
  simp only [ex34RepBlock, Ex34Alg.rowVal_apply]
  decide

end Ex34Literal

/-! ### 2. Proposition 5.7 Unqualified `n = 1` Group Condition Discrepancy (`main.tex:797, 824`) -/

section Prop57Literal

private abbrev zShiftAdd : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)

private abbrev ynShiftedInt : YnObj.{0} 1 where
  A := Multiplicative ℤ
  group := inferInstance
  sigma a := a 0 * zShiftAdd⁻¹
  rho a _ := a * zShiftAdd
  sigma_rho a := by simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- **Erratum 2 (counterexample, `Q` direction)**: On `Multiplicative ℤ`, the triple
`ynShiftedInt : YnObj 1` with `σ(a) = a - 1` and `ρ(a) = a + 1` satisfies `σ ∘ ρ = id`, and its
image `ynToPointedObj ynShiftedInt` is a genuine group algebra in `V_1` (all three operations
`theta`, `alpha 0`, and `const 0` match a `Group` on `Multiplicative ℤ` with identity `1 + 0 = 1`),
yet neither `σ = id` nor `ρ = id` holds. -/
theorem prop57_literal_group_counterexample_ynObj :
    ∃ Y : YnObj.{0} 1,
      (∃ inst : Group Y.A,
        (∀ a b : Y.A,
          (ynToPointedObj Y).inst.theta (fun _ ↦ a) b = @Mul.mul Y.A inst.toMul a b) ∧
        (∀ a b : Y.A, (ynToPointedObj Y).inst.alpha 0 a b =
          @Mul.mul Y.A inst.toMul a (@Inv.inv Y.A inst.toInv b)) ∧
        (ynToPointedObj Y).inst.const 0 = @One.one Y.A inst.toOne) ∧
      Y.sigma ≠ (fun a : Fin 1 → Y.A ↦ a 0) ∧
      Y.rho ≠ (fun (a : Y.A) (_ : Fin 1) ↦ a) := by
  let Y : YnObj.{0} 1 := ynShiftedInt
  refine ⟨Y, ?_, ?_, ?_⟩
  · have hcond : ∀ a : Multiplicative ℤ,
        ynShiftedInt.rho (a * (ynShiftedInt.rho (1 : Multiplicative ℤ) 0)⁻¹) 0 = a := fun a ↦ by
      change (a * ((1 : Multiplicative ℤ) * zShiftAdd)⁻¹) * zShiftAdd = a
      rw [one_mul, mul_assoc, inv_mul_cancel, mul_one]
    obtain ⟨inst, hθ, h1⟩ := (isGroup_ynToPointed_iff ynShiftedInt).mpr hcond
    refine ⟨inst, hθ, fun a b ↦ ?_, h1⟩
    exact @ProtomodularAlgebra.alpha_eq_mul_inv_of_group ynShiftedInt.A
      (ynToPointedObj ynShiftedInt).inst inst hθ a b
  · intro hσ
    have h0 := congrArg Multiplicative.toAdd (congrFun hσ (fun _ ↦ (1 : Multiplicative ℤ)))
    change Multiplicative.toAdd ((1 : Multiplicative ℤ) * (Multiplicative.ofAdd (1 : ℤ))⁻¹) =
      Multiplicative.toAdd (1 : Multiplicative ℤ) at h0
    simp only [toAdd_mul, toAdd_inv, toAdd_one, toAdd_ofAdd, zero_add] at h0
    omega
  · intro hρ
    have h0 := congrArg Multiplicative.toAdd
      (congrFun (congrFun hρ (1 : Multiplicative ℤ)) 0)
    change Multiplicative.toAdd ((1 : Multiplicative ℤ) * Multiplicative.ofAdd (1 : ℤ)) =
      Multiplicative.toAdd (1 : Multiplicative ℤ) at h0
    simp only [toAdd_mul, toAdd_one, toAdd_ofAdd, zero_add] at h0
    omega

/-- **Erratum 2 (counterexample, `P` direction)**: Equipping the group `V_1`-algebra
`ProtomodularAlgebra.ofGroup (Multiplicative ℤ)` with the non-identity basepoint `1 : ℤ` yields an
object `X : RCVnPointedObj 1` whose `1`-ary protomodular algebra is literally a group, yet
`(pointedToYnObj X).sigma ≠ id` and `(pointedToYnObj X).rho ≠ id`. -/
theorem prop57_literal_group_counterexample_pointed :
    ∃ X : RCVnPointedObj.{0} 1,
      (∃ inst : Group X.A,
        (∀ a b : X.A, X.inst.theta (fun _ ↦ a) b = @Mul.mul X.A inst.toMul a b) ∧
        (∀ a b : X.A,
          X.inst.alpha 0 a b = @Mul.mul X.A inst.toMul a (@Inv.inv X.A inst.toInv b)) ∧
        X.inst.const 0 = @One.one X.A inst.toOne) ∧
      (pointedToYnObj X).sigma ≠ (fun a : Fin 1 → X.A ↦ a 0) ∧
      (pointedToYnObj X).rho ≠ (fun (a : X.A) (_ : Fin 1) ↦ a) := by
  let X : RCVnPointedObj.{0} 1 :=
    ⟨Multiplicative ℤ, ProtomodularAlgebra.ofGroup (Multiplicative ℤ),
      ProtomodularAlgebra.isRightCancellable_ofGroup (Multiplicative ℤ), zShiftAdd⟩
  refine ⟨X, ⟨inferInstance, fun _ _ ↦ rfl, fun _ _ ↦ div_eq_mul_inv _ _, rfl⟩, ?_, ?_⟩
  · intro hσ
    have h0 := congrArg Multiplicative.toAdd (congrFun hσ (fun _ ↦ (1 : Multiplicative ℤ)))
    change Multiplicative.toAdd ((1 : Multiplicative ℤ) * Multiplicative.ofAdd (1 : ℤ)) =
      Multiplicative.toAdd (1 : Multiplicative ℤ) at h0
    simp only [toAdd_mul, toAdd_one, toAdd_ofAdd, zero_add] at h0
    omega
  · intro hρ
    have h0 := congrArg Multiplicative.toAdd
      (congrFun (congrFun hρ (1 : Multiplicative ℤ)) 0)
    change Multiplicative.toAdd ((1 : Multiplicative ℤ) / Multiplicative.ofAdd (1 : ℤ)) =
      Multiplicative.toAdd (1 : Multiplicative ℤ) at h0
    simp only [toAdd_div, toAdd_one, toAdd_ofAdd, zero_sub] at h0
    omega

/-- **Erratum 2 (non-vacuity of sharp repair)**: Both the basepoint-aligned class
(`Y.rho 1 0 = 1`, where `σ = ρ = id`) and the basepoint-shifted class (`Y.rho 1 0 ≠ 1`) are
nontrivially inhabited by `Group` algebras under `isGroup_ynToPointed_iff`. -/
theorem prop57_repaired_nonvacuity :
    (∃ Y : YnObj.{0} 1, Nontrivial Y.A ∧ Y.rho 1 0 = 1 ∧
      ∀ a : Y.A, Y.rho (a * (Y.rho 1 0)⁻¹) 0 = a) ∧
    (∃ Y : YnObj.{0} 1, Nontrivial Y.A ∧ Y.rho 1 0 ≠ 1 ∧
      ∀ a : Y.A, Y.rho (a * (Y.rho 1 0)⁻¹) 0 = a) := by
  refine ⟨⟨⟨Multiplicative ℤ, inferInstance, fun a ↦ a 0, fun a _ ↦ a, fun _ ↦ rfl⟩,
    inferInstance, rfl, fun a ↦ by rw [inv_one, mul_one]⟩,
    ⟨ynShiftedInt, (inferInstance : Nontrivial (Multiplicative ℤ)), ?_, fun a ↦ ?_⟩⟩
  · intro h1
    have h0 := congrArg Multiplicative.toAdd h1
    change Multiplicative.toAdd ((1 : Multiplicative ℤ) * Multiplicative.ofAdd (1 : ℤ)) =
      Multiplicative.toAdd (1 : Multiplicative ℤ) at h0
    simp only [toAdd_mul, toAdd_one, toAdd_ofAdd, zero_add] at h0
    omega
  · have ha : a * (1 * zShiftAdd)⁻¹ * zShiftAdd = a := by
      rw [one_mul, mul_assoc, inv_mul_cancel, mul_one]
    exact ha

end Prop57Literal

end Papers.arxiv_2103_00278
