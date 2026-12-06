module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bingbing Liang, Enhui Shi, Zhiwen Xie, Hui Xu,
"The nonexistence of expansive actions on Suslinian continua by groups of subexponential growth",
arXiv:2104.06156 (v1), https://arxiv.org/abs/2104.06156. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Dynamics.Topological.ExpansiveAction
public import PaperLib.Dynamics.TopologicalAnosovRigidity.HyperbolicTorus.Hyperbolic
public import PaperLib.GroupTheory.Amenable.Growth
public import PaperLib.GroupTheory.Growth.Nilpotent
public import PaperLib.Topology.Connected.Suslinian

/-!
# Domain Witnesses and Hypothesis-Sharpness Counterexamples for `arXiv:2104.06156v1`

This module constructs concrete intended-domain inhabitation witnesses and hypothesis-sharpness
counterexamples accompanying the formalization of Bingbing Liang, Enhui Shi, Zhiwen Xie, and
Hui Xu, *"The nonexistence of expansive actions on Suslinian continua by groups of subexponential
growth"*, `arXiv:2104.06156v1`:

1. **Non-degenerate intended-domain joint satisfiability (`TauCeti.HeisenbergGroup ℤ` on
   `AddCircle (1 : ℝ)`)**:
   the integer Heisenberg group `TauCeti.HeisenbergGroup ℤ` is an infinite, finitely generated,
   non-abelian nilpotent group of homogeneous quartic (hence subexponential) word growth acting by
   nontrivial circle rotations (`Papers.arxiv_2104_06156.addCircleRotationHom`) on the
   nondegenerate Suslinian continuum `AddCircle (1 : ℝ)`, with non-expansive action.
2. **Sharpness of `TopologicalSpace.IsSuslinian` (Arnold's cat map on
   `Dynamics.EuclideanTorus 2`)**:
   `Dynamics.EuclideanTorus 2` is a nondegenerate compact connected metric continuum that is not
   Suslinian, and `Multiplicative ℤ` (finitely generated, nilpotent, subexponential growth) acts
   expansively on it via `Papers.arxiv_2104_06156.catMapActionHom`.
3. **Sharpness of `ConnectedSpace` (two-sided shift on `ℤ → Bool`)**:
   equipped with `Dynamics.twoSidedShiftMetricSpace Bool`, the Cantor shift space `ℤ → Bool` is a
   nontrivial compact Suslinian metric space that is disconnected, and `Multiplicative ℤ` acts
   expansively on it via `Homeomorph.zpowHom (Dynamics.twoSidedShift Bool)`.
4. **Sharpness of nondegeneracy `[Nontrivial X]` (`PUnit` under `Multiplicative ℤ`)**:
   the singleton space `PUnit` is a nonempty compact connected Suslinian metric space with
   `¬ Nontrivial PUnit` on which the trivial action `1 : Multiplicative ℤ →* (PUnit ≃ₜ PUnit)`
   vacuously satisfies `Homeomorph.IsExpansiveActionWith _ 1`, `Homeomorph.IsExpansiveAction`, and
   the strict `sSup` separation condition over distinct points.

## Main declarations (in `namespace Papers.arxiv_2104_06156`)

- `infinite_heisenbergGroup_int`, `not_isMulCommutative_heisenbergGroup_int`,
  `addCircleRotationHom`, `addCircleRotationHom_def`, `addCircleRotationHom_apply`,
  `addCircleRotationHom_one_third_ne_one`, `not_isExpansiveAction_addCircleRotationHom`,
  `exists_nonabelian_nilpotent_subexponential_nontrivial_action_isSuslinian`:
  nontrivial rotation action of `TauCeti.HeisenbergGroup ℤ` on `AddCircle (1 : ℝ)` and joint
  inhabitation of all hypotheses on a non-abelian nilpotent group of subexponential growth and a
  nondegenerate Suslinian continuum.
- `not_isSuslinian_euclideanTorus_two`, `catMapActionHom`, `catMapActionHom_def`,
  `catMapActionHom_apply`, `isExpansiveAction_catMapActionHom`,
  `exists_expansiveAction_not_isSuslinian_continuum`:
  Arnold's cat map `ℤ`-action showing necessity of `TopologicalSpace.IsSuslinian`.
- `not_connectedSpace_int_bool`, `isExpansiveAction_zpowHom_twoSidedShift`,
  `isExpansiveAction_zpowHom_twoSidedShift_bool`,
  `exists_expansiveAction_not_connectedSpace_isSuslinian`:
  two-sided symbolic shift `ℤ`-action showing necessity of `ConnectedSpace`.
- `isExpansiveWith_punit`, `isExpansive_punit`, `isExpansiveActionWith_one_punit`,
  `isExpansiveAction_one_punit`, `lt_sSup_dist_one_punit`,
  `punit_isSuslinian_and_isExpansiveAction_one`:
  singleton-continuum witness showing necessity of `[Nontrivial X]`.

## Source correspondence

- `arXiv:2104.06156v1`, Section 1 (Theorem 1.2, Theorem 1.3, Corollary 1.4):
  joint hypothesis inhabitation on `TauCeti.HeisenbergGroup ℤ` and `AddCircle (1 : ℝ)`, together
  with sharpness witnesses for the Suslinian, connectedness, and nondegeneracy hypotheses.

## Formalization Notes

- In `arXiv:2104.06156v1`, Section 1 defines a *continuum* (`main.tex`, line 131) as a nonempty
  compact connected metric space and defines *nondegenerate* separately (`main.tex`, line 131),
  while defining *expansive* (`main.tex`, line 139) via universal quantification over distinct
  points `x ≠ y`. Theorem 1.2 (`main.tex`, line 156), Theorem 1.3 (`main.tex`,
  line 175), and Corollary 1.4 (`main.tex`, line 184) omit the hypothesis that the Suslinian
  continuum `X` is nondegenerate (which is used implicitly in the proof of Theorem 1.3 at lines 291
  and 310). On the one-point continuum `PUnit`, every standing definition is satisfied and the
  trivial `Multiplicative ℤ`-action is vacuously expansive with constant `c = 1`
  (`Papers.arxiv_2104_06156.isExpansiveActionWith_one_punit`,
  `Papers.arxiv_2104_06156.lt_sSup_dist_one_punit`).
-/

public section

namespace Papers.arxiv_2104_06156

open scoped commutatorElement

/-! ### 1. Intended-Domain Joint Satisfiability (`HeisenbergGroup ℤ` ↷ `AddCircle (1 : ℝ)`) -/

/-- The integer Heisenberg group `TauCeti.HeisenbergGroup ℤ` is infinite. -/
theorem infinite_heisenbergGroup_int : Infinite (TauCeti.HeisenbergGroup ℤ) :=
  Equiv.infinite_iff TauCeti.HeisenbergGroup.equivProd |>.mpr inferInstance

/-- The integer Heisenberg group `TauCeti.HeisenbergGroup ℤ` is non-abelian. -/
theorem not_isMulCommutative_heisenbergGroup_int :
    ¬ IsMulCommutative (TauCeti.HeisenbergGroup ℤ) := fun hcomm ↦ by
  have hcomm1 : ⁅TauCeti.HeisenbergGroup.stdGenX, TauCeti.HeisenbergGroup.stdGenY⁆ = 1 := by
    rw [commutatorElement_def,
      mul_comm' TauCeti.HeisenbergGroup.stdGenX TauCeti.HeisenbergGroup.stdGenY,
      mul_inv_cancel_right, mul_inv_cancel]
  rw [TauCeti.HeisenbergGroup.commutatorElement_stdGenX_stdGenY] at hcomm1
  have hz := congrArg TauCeti.HeisenbergGroup.z hcomm1
  simp at hz

/-- Continuous action
`TauCeti.HeisenbergGroup ℤ →* (AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ))` sending each matrix `g`
to the rigid circle translation `z ↦ z + g.x • θ` through its `(1, 2)`-entry `g.x`. -/
@[expose] noncomputable def addCircleRotationHom (θ : AddCircle (1 : ℝ)) :
    TauCeti.HeisenbergGroup ℤ →* (AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) where
  toFun g := Homeomorph.addRight (g.x • θ)
  map_one' := Homeomorph.ext fun z ↦ by simp
  map_mul' g₁ g₂ := Homeomorph.ext fun z ↦ by
    simp only [TauCeti.HeisenbergGroup.mul_x, add_smul, Homeomorph.mul_apply,
      Homeomorph.coe_addRight]
    abel

/-- Definitional unfolding of `Papers.arxiv_2104_06156.addCircleRotationHom`. -/
theorem addCircleRotationHom_def (θ : AddCircle (1 : ℝ)) (g : TauCeti.HeisenbergGroup ℤ) :
    addCircleRotationHom θ g = Homeomorph.addRight (g.x • θ) := rfl

@[simp, grind =]
theorem addCircleRotationHom_apply (θ : AddCircle (1 : ℝ)) (g : TauCeti.HeisenbergGroup ℤ)
    (z : AddCircle (1 : ℝ)) :
    addCircleRotationHom θ g z = z + g.x • θ := rfl

/-- At rotation angle `θ = QuotientAddGroup.mk (1 / 3 : ℝ)`, the continuous action
`addCircleRotationHom θ` of `TauCeti.HeisenbergGroup ℤ` on `AddCircle (1 : ℝ)` is nontrivial
(`≠ 1`). -/
theorem addCircleRotationHom_one_third_ne_one :
    addCircleRotationHom (QuotientAddGroup.mk (1 / 3 : ℝ)) ≠ 1 := fun h ↦ by
  have heval :=
    DFunLike.congr_fun (DFunLike.congr_fun h TauCeti.HeisenbergGroup.stdGenX)
      (0 : AddCircle (1 : ℝ))
  simp only [addCircleRotationHom_apply, TauCeti.HeisenbergGroup.stdGenX_x, one_smul, zero_add,
    MonoidHom.one_apply, Homeomorph.one_apply] at heval
  have hcoe : ((1 / 3 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    simpa using heval
  have h13 : (1 / 3 : ℝ) = 0 :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).mp hcoe
  norm_num at h13

/-- Every circle rotation action `addCircleRotationHom θ` acts by isometries on the connected
nontrivial circle `AddCircle (1 : ℝ)` and is therefore not expansive. -/
theorem not_isExpansiveAction_addCircleRotationHom (θ : AddCircle (1 : ℝ)) :
    ¬ Homeomorph.IsExpansiveAction (addCircleRotationHom θ) := by
  rintro ⟨c, hc_pos, hexp⟩
  let δ : ℝ := min (c / 2) (1 / 3)
  have hδ_pos : 0 < δ := lt_min (half_pos hc_pos) (by norm_num)
  have hδ_lt_one : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let x : AddCircle (1 : ℝ) := ((0 : ℝ) : AddCircle (1 : ℝ))
  let y : AddCircle (1 : ℝ) := (δ : AddCircle (1 : ℝ))
  have hxy : x ≠ y := fun h ↦ by
    have h0 : (0 : ℝ) = δ := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      ⟨le_rfl, by norm_num⟩ ⟨hδ_pos.le, by linarith⟩).mp h
    linarith
  obtain ⟨g, hg⟩ := hexp hxy
  rw [addCircleRotationHom_apply, addCircleRotationHom_apply, dist_add_right] at hg
  have hdist_le : dist x y ≤ δ := by
    simpa [x, y, dist_zero_left, Real.norm_of_nonneg hδ_pos.le] using
      (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ)) (m := δ))
  have hδ_le_c : δ ≤ c := (min_le_left _ _).trans (half_le_self hc_pos.le)
  linarith

/-- Joint intended-domain satisfiability: there exist an infinite, finitely generated, non-abelian
nilpotent group `G` of subexponential word growth (`TauCeti.HeisenbergGroup ℤ`), a nondegenerate
Suslinian continuum `X` (`AddCircle (1 : ℝ)`), and a nontrivial continuous action
`φ : G →* (X ≃ₜ X)` (`φ ≠ 1`). -/
theorem exists_nonabelian_nilpotent_subexponential_nontrivial_action_isSuslinian :
    ∃ (G : Type) (_ : Group G) (X : Type) (_ : MetricSpace X) (φ : G →* (X ≃ₜ X)),
      Group.FG G ∧ Group.IsNilpotent G ∧ Group.HasSubexponentialGrowth G ∧
        ¬ IsMulCommutative G ∧ Infinite G ∧
        CompactSpace X ∧ ConnectedSpace X ∧ Nontrivial X ∧ TopologicalSpace.IsSuslinian X ∧
        φ ≠ 1 :=
  ⟨TauCeti.HeisenbergGroup ℤ, inferInstance, AddCircle (1 : ℝ), inferInstance,
    addCircleRotationHom (QuotientAddGroup.mk (1 / 3 : ℝ)),
    inferInstance, inferInstance, inferInstance,
    not_isMulCommutative_heisenbergGroup_int, infinite_heisenbergGroup_int,
    inferInstance, inferInstance,
    (TopologicalSpace.isTopologicalGraph_addCircle (p := (1 : ℝ))).nontrivial,
    inferInstance, addCircleRotationHom_one_third_ne_one⟩

/-! ### 2. Sharpness Witness 1: Necessity of `IsSuslinian` (Arnold's Cat Map on `𝕋²`) -/

/-- The two-dimensional Euclidean quotient torus `Dynamics.EuclideanTorus 2` is not Suslinian. -/
theorem not_isSuslinian_euclideanTorus_two :
    ¬ TopologicalSpace.IsSuslinian (Dynamics.EuclideanTorus 2) := by
  let e : Dynamics.EuclideanTorus 2 ≃ₜ AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
    (Dynamics.euclideanTorusHomeomorphUnitAddTorus 2).trans
      (Homeomorph.piFinTwo fun _ ↦ AddCircle (1 : ℝ))
  rw [e.isSuslinian_iff]
  exact TopologicalSpace.not_isSuslinian_addCircle_prod

/-- Continuous `Multiplicative ℤ`-action on `Dynamics.EuclideanTorus 2` generated by Arnold's cat
map automorphism `Dynamics.toralAuto Dynamics.abs_det_catMap`. -/
@[expose] noncomputable def catMapActionHom :
    Multiplicative ℤ →* (Dynamics.EuclideanTorus 2 ≃ₜ Dynamics.EuclideanTorus 2) :=
  Homeomorph.zpowHom (Dynamics.toralAuto Dynamics.abs_det_catMap)

/-- Definitional unfolding of `Papers.arxiv_2104_06156.catMapActionHom`. -/
theorem catMapActionHom_def :
    catMapActionHom = Homeomorph.zpowHom (Dynamics.toralAuto Dynamics.abs_det_catMap) := rfl

@[simp, grind =]
theorem catMapActionHom_apply (g : Multiplicative ℤ) :
    catMapActionHom g =
      Dynamics.toralAuto Dynamics.abs_det_catMap ^ Multiplicative.toAdd g := rfl

/-- Arnold's cat map `Multiplicative ℤ`-action `catMapActionHom` on `Dynamics.EuclideanTorus 2` is
expansive. -/
theorem isExpansiveAction_catMapActionHom : Homeomorph.IsExpansiveAction catMapActionHom := by
  rw [catMapActionHom_def, Homeomorph.isExpansiveAction_zpowHom_iff]
  exact Dynamics.isTwoSidedExpansive_toralAuto_catMap

/-- Sharpness of `TopologicalSpace.IsSuslinian`: there exist a finitely generated nilpotent group
`G` of subexponential growth (`Multiplicative ℤ`), a nondegenerate continuum `X`
(`Dynamics.EuclideanTorus 2`) with `¬ TopologicalSpace.IsSuslinian X`, and an expansive continuous
action `φ : G →* (X ≃ₜ X)`. -/
theorem exists_expansiveAction_not_isSuslinian_continuum :
    ∃ (G : Type) (_ : Group G) (X : Type) (_ : MetricSpace X) (φ : G →* (X ≃ₜ X)),
      Group.FG G ∧ Group.IsNilpotent G ∧ Group.HasSubexponentialGrowth G ∧
        CompactSpace X ∧ ConnectedSpace X ∧ Nontrivial X ∧ ¬ TopologicalSpace.IsSuslinian X ∧
        Homeomorph.IsExpansiveAction φ :=
  ⟨Multiplicative ℤ, inferInstance, Dynamics.EuclideanTorus 2, inferInstance, catMapActionHom,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, not_isSuslinian_euclideanTorus_two,
    isExpansiveAction_catMapActionHom⟩

/-! ### 3. Sharpness Witness 2: Necessity of `ConnectedSpace` (Two-Sided Shift on `ℤ → Bool`) -/

/-- The bi-infinite binary sequence space `ℤ → Bool` is not connected under the product topology. -/
theorem not_connectedSpace_int_bool : ¬ ConnectedSpace (ℤ → Bool) := fun hconn ↦ by
  have hsub : (Set.univ : Set (ℤ → Bool)).Subsingleton :=
    (@isPreconnected_univ (ℤ → Bool) _ hconn.toPreconnectedSpace).subsingleton
  have hne : (fun _ : ℤ ↦ false) ≠ (fun _ : ℤ ↦ true) := fun h ↦
    Bool.false_ne_true (congrFun h 0)
  exact hne (hsub trivial trivial)

section TwoSidedShiftAction

attribute [local instance] Dynamics.twoSidedShiftMetricSpace

/-- Over any discrete alphabet `A`, the `Multiplicative ℤ`-action generated by
`Dynamics.twoSidedShift A` is expansive with respect to `Dynamics.twoSidedShiftMetricSpace A`. -/
theorem isExpansiveAction_zpowHom_twoSidedShift (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] :
    Homeomorph.IsExpansiveAction (Homeomorph.zpowHom (Dynamics.twoSidedShift A)) := by
  rw [Homeomorph.isExpansiveAction_zpowHom_iff]
  exact Dynamics.isTwoSidedExpansive_twoSidedShift A

/-- Specialization of `isExpansiveAction_zpowHom_twoSidedShift` to the binary Cantor shift
`ℤ → Bool`. -/
theorem isExpansiveAction_zpowHom_twoSidedShift_bool :
    Homeomorph.IsExpansiveAction (Homeomorph.zpowHom (Dynamics.twoSidedShift Bool)) :=
  isExpansiveAction_zpowHom_twoSidedShift Bool

/-- Sharpness of `ConnectedSpace`: there exist a finitely generated nilpotent group `G` of
subexponential growth (`Multiplicative ℤ`), a nontrivial compact Suslinian metric space `X`
(`ℤ → Bool`) with `¬ ConnectedSpace X`, and an expansive continuous action `φ : G →* (X ≃ₜ X)`. -/
theorem exists_expansiveAction_not_connectedSpace_isSuslinian :
    ∃ (G : Type) (_ : Group G) (X : Type) (_ : MetricSpace X) (φ : G →* (X ≃ₜ X)),
      Group.FG G ∧ Group.IsNilpotent G ∧ Group.HasSubexponentialGrowth G ∧
        CompactSpace X ∧ ¬ ConnectedSpace X ∧ Nontrivial X ∧ TopologicalSpace.IsSuslinian X ∧
        Homeomorph.IsExpansiveAction φ :=
  ⟨Multiplicative ℤ, inferInstance, ℤ → Bool, Dynamics.twoSidedShiftMetricSpace Bool,
    Homeomorph.zpowHom (Dynamics.twoSidedShift Bool),
    inferInstance, inferInstance, inferInstance,
    Pi.compactSpace, not_connectedSpace_int_bool, inferInstance,
    TopologicalSpace.IsSuslinian.of_totallyDisconnectedSpace,
    isExpansiveAction_zpowHom_twoSidedShift_bool⟩

end TwoSidedShiftAction

/-! ### 4. Necessity of Nondegeneracy `[Nontrivial X]` (`PUnit` under `Multiplicative ℤ`) -/

/-- Any scalar action on the one-point metric space `PUnit` is vacuously expansive with constant
`1`. -/
theorem isExpansiveWith_punit (G : Type*) [SMul G PUnit] :
    MulAction.IsExpansiveWith G (X := PUnit) 1 :=
  ⟨one_pos, fun x y hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩

/-- Any scalar action on the one-point metric space `PUnit` is vacuously expansive. -/
theorem isExpansive_punit (G : Type*) [SMul G PUnit] : MulAction.IsExpansive G PUnit :=
  ⟨1, isExpansiveWith_punit G⟩

/-- On the one-point continuum `PUnit`, the trivial continuous `Multiplicative ℤ`-action
`1 : Multiplicative ℤ →* (PUnit ≃ₜ PUnit)` is vacuously expansive with constant `1`. -/
theorem isExpansiveActionWith_one_punit :
    Homeomorph.IsExpansiveActionWith (1 : Multiplicative ℤ →* (PUnit ≃ₜ PUnit)) 1 :=
  ⟨one_pos, fun x y hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩

/-- On the one-point continuum `PUnit`, the trivial continuous `Multiplicative ℤ`-action
`1 : Multiplicative ℤ →* (PUnit ≃ₜ PUnit)` is vacuously expansive. -/
theorem isExpansiveAction_one_punit :
    Homeomorph.IsExpansiveAction (1 : Multiplicative ℤ →* (PUnit ≃ₜ PUnit)) :=
  ⟨1, isExpansiveActionWith_one_punit⟩

/-- Verbatim `sSup` expansivity formula on the one-point continuum `PUnit` under the trivial
continuous `Multiplicative ℤ`-action with expansive constant `1`. -/
theorem lt_sSup_dist_one_punit :
    (0 : ℝ) < 1 ∧ ∀ x y : PUnit, x ≠ y →
      (1 : ℝ) < sSup (Set.range fun g : Multiplicative ℤ ↦
        dist ((1 : Multiplicative ℤ →* (PUnit ≃ₜ PUnit)) g x)
          ((1 : Multiplicative ℤ →* (PUnit ≃ₜ PUnit)) g y)) :=
  (Homeomorph.isExpansiveActionWith_iff_lt_sSup_of_compactSpace
    (1 : Multiplicative ℤ →* (PUnit ≃ₜ PUnit))).mp isExpansiveActionWith_one_punit

universe u in
/-- Complete standing-assumption check on the one-point continuum `PUnit` and `Multiplicative ℤ`:
`PUnit` is a nonempty compact connected Suslinian metric space with `¬ Nontrivial PUnit`,
`Multiplicative ℤ` is finitely generated, nilpotent, and of subexponential growth, and the trivial
continuous action `1 : Multiplicative ℤ →* (PUnit ≃ₜ PUnit)` satisfies
`Homeomorph.IsExpansiveActionWith _ 1`, `Homeomorph.IsExpansiveAction`, and the strict `sSup`
separation bound over distinct points. -/
theorem punit_isSuslinian_and_isExpansiveAction_one :
    Nonempty PUnit.{u + 1} ∧ CompactSpace PUnit.{u + 1} ∧ ConnectedSpace PUnit.{u + 1} ∧
      TopologicalSpace.IsSuslinian PUnit.{u + 1} ∧ ¬ Nontrivial PUnit.{u + 1} ∧
      Group.FG (Multiplicative ℤ) ∧ Group.IsNilpotent (Multiplicative ℤ) ∧
      Group.HasSubexponentialGrowth (Multiplicative ℤ) ∧
      Homeomorph.IsExpansiveActionWith
        (1 : Multiplicative ℤ →* (PUnit.{u + 1} ≃ₜ PUnit.{u + 1})) 1 ∧
      Homeomorph.IsExpansiveAction
        (1 : Multiplicative ℤ →* (PUnit.{u + 1} ≃ₜ PUnit.{u + 1})) ∧
      ((0 : ℝ) < 1 ∧ ∀ x y : PUnit.{u + 1}, x ≠ y →
        (1 : ℝ) < sSup (Set.range fun g : Multiplicative ℤ ↦
          dist ((1 : Multiplicative ℤ →* (PUnit.{u + 1} ≃ₜ PUnit.{u + 1})) g x)
            ((1 : Multiplicative ℤ →* (PUnit.{u + 1} ≃ₜ PUnit.{u + 1})) g y))) :=
  ⟨inferInstance, inferInstance, inferInstance, TopologicalSpace.IsSuslinian.of_subsingleton,
    not_nontrivial PUnit.{u + 1}, inferInstance, inferInstance, inferInstance,
    isExpansiveActionWith_one_punit, isExpansiveAction_one_punit, lt_sSup_dist_one_punit⟩

end Papers.arxiv_2104_06156

end
