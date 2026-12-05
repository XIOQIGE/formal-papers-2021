module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.Ya. Helemskii, T. Oikhberg, "Free and
   projective generalized multinormed spaces", arXiv:2109.01786 (v1),
   https://arxiv.org/abs/2109.01786v1, DOI: https://doi.org/10.1016/j.jmaa.2022.126660. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.L1DirectSum.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2109_01786.CoisometryExample
public import Papers.arxiv_2109_01786.Defs
public import Papers.arxiv_2109_01786.FreeDuality
public import Papers.arxiv_2109_01786.Functors
public import Papers.arxiv_2109_01786.L1SumAndMin
public import Papers.arxiv_2109_01786.LpEquivalence
public import Papers.arxiv_2109_01786.LpPartitions
public import Papers.arxiv_2109_01786.Projectivity

import PaperLib.Analysis.NormedSpace.Polyhedral
import PaperLib.Analysis.PolyhedralBanach.Polytope
import Mathlib.Analysis.InnerProductSpace.Convex
import Papers.arxiv_2109_01786.PolyhedralNoLift

/-!
# Counterexamples on Genuine Carriers for Source Statement and Proof Discrepancies

This module constructs self-contained, concrete counterexamples on genuine carriers satisfying all
standing assumptions of Helemskii and Oikhberg (*Free and projective generalized multinormed
spaces*, `arXiv:2109.01786v1`) for the three statement/proof discrepancies documented in
`README.md#formalization-notes`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2109_01786.zeroLSpace`,
  `Papers.arxiv_2109_01786.zeroLSpace_isFreeLSpace_of_isEmpty`:
  the zero `L`-space structure on `PUnit` and its `□`-freeness over any empty base `M`.
- `Papers.arxiv_2109_01786.not_finiteDimensional_of_odotFree_empty`,
  `Papers.arxiv_2109_01786.erratum_must_be_fin_dim_empty_counterexample`:
  on the infinite-dimensional Hilbert space `L = ℓ_2(ℕ)` with the properly presented complemented
  family `ComplementedFamily.top ℝ L` (`L^0 = ⊤`), `zeroLSpace ℝ L` is `⊙`-free over `PEmpty`,
  showing that `[Nonempty M]` is needed to deduce finite-dimensionality of `L^ν`.
- `Papers.arxiv_2109_01786.lpSimpleTwoCountUnitEquiv`,
  `Papers.arxiv_2109_01786.finrank_lpSimple_two_count_unit`,
  `Papers.arxiv_2109_01786.not_isWellComposed_minLSpace_piLp_two_count_unit`,
  `Papers.arxiv_2109_01786.not_isWellComposed_l1DirectSum_minLSpace_piLp_two_count_unit`,
  `Papers.arxiv_2109_01786.erratum_well_composed_finite_measure_space_counterexample`,
  `Papers.arxiv_2109_01786.erratum_well_composed_converse_false`:
  on the `σ`-finite measure space `(Unit, Measure.count)` with `p = q = 2`, the `1`-dimensional
  nontrivial space `L_2^0(Unit)` admits no well-composed realization of `MIN(ℓ_2^2)` (nor of its
  one-summand `ℓ_1`-sum), showing that infinite-dimensionality of `L_p^0(X)` is needed for the
  converse direction of the well-composed characterization.
- `Papers.arxiv_2109_01786.erratum_coisometries_antipodal_counterexample`,
  `Papers.arxiv_2109_01786.erratum_coisometries_unique_fiber_false`:
  in `ℓ_1([0, 2π))`, the antipodal unit vector `-g_π` satisfies `‖-g_π‖ = 1` and
  `coisomCLM (-g_π) = circleVec 0`, while `-g_π ≠ g_0`.

## Source correspondence

- `\label{p:must be fin dim}` (`main.tex` L676–681): `not_finiteDimensional_of_odotFree_empty`,
  `erratum_must_be_fin_dim_empty_counterexample` (paired with repaired
  `finiteDimensional_of_odotFree` in `FreeDuality.lean`).
- `\label{l:well composed}` (`main.tex` L1244–1247):
  `erratum_well_composed_finite_measure_space_counterexample`,
  `erratum_well_composed_converse_false`.
- `\label{r:coisometries}` (`main.tex` L1296–1300):
  `erratum_coisometries_antipodal_counterexample`, `erratum_coisometries_unique_fiber_false`
  (paired with repaired `coisomCLM_support_subset_pair` in `CoisometryExample.lean`).

## Formalization Notes

1. `\label{p:must be fin dim}` (`arXiv:2109.01786v1`, L676–681): the proof evaluates a map out of
   `M` at an element `t ∈ M` (L689–691), implicitly assuming `M` is nonempty. When `M = PEmpty`,
   the zero `L`-space on `PUnit` is `⊙`-free over `M` even when `L = ℓ_2(ℕ)` and `L^0 = ⊤` is
   infinite-dimensional (`erratum_must_be_fin_dim_empty_counterexample`).
2. `\label{l:well composed}` (`arXiv:2109.01786v1`, L1244–1247): the `←` implication assumes that
   `L_p^0(X)` contains isometric copies of `ℓ_p^n` of arbitrarily large finite dimension `n`. On
   the `σ`-finite atomic space `(Unit, Measure.count)` with `p = q = 2`, `dim L_2^0(Unit) = 1`, so
   every well-composed `L_2^0(Unit)`-space has polyhedral finite-support slices and cannot be
   `L_2^0(Unit)`-isometric to `MIN(ℓ_2^2)`
   (`erratum_well_composed_finite_measure_space_counterexample`).
3. `\label{r:coisometries}` (`arXiv:2109.01786v1`, L1296–1300): for `‖y‖ = 1` and
   `coisomCLM y = circleVec t`, the identity `∑_s y_s cos(t - s) = 1` forces `cos(t - s) = ±1` on
   `supp y` rather than `s = t` alone; at `t = 0`, `y = -g_π` also satisfies `‖y‖ = 1` and
   `coisomCLM y = circleVec 0` (`erratum_coisometries_antipodal_counterexample`).
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal NNReal TensorProduct

namespace Papers.arxiv_2109_01786

open NormedSpace (L1DirectSum)

/-! ### Counterexample 1: Empty-base `⊙`-freeness on infinite-dimensional spaces -/

section EmptyBaseOdotFree

universe u𝕜 uL uE uS uM

private theorem tensor_punit_eq_zero {𝕜 : Type u𝕜} {L : Type uL} [CommRing 𝕜]
    [AddCommGroup L] [Module 𝕜 L] (u : L ⊗[𝕜] PUnit.{uE + 1}) : u = 0 := by
  induction u using TensorProduct.inductionOn with
  | tmul ξ x =>
      have hx : x = 0 := Subsingleton.elim x 0
      rw [hx, TensorProduct.tmul_zero]
  | add _ _ h₁ h₂ => rw [h₁, h₂, add_zero]

/-- The unique `L`-space structure on the zero module `PUnit`. -/
def zeroLSpace (𝕜 : Type u𝕜) (L : Type uL) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L] : LSpace 𝕜 L PUnit.{uE + 1} where
  tensorNorm := 0
  eq_zero_of_tensorNorm_eq_zero _ := tensor_punit_eq_zero _
  tensorNorm_rTensor_le _ _ := by simp

/-- `(zeroLSpace 𝕜 L).tensorNorm` is the zero seminorm. -/
@[simp]
theorem zeroLSpace_tensorNorm (𝕜 : Type u𝕜) (L : Type uL) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L] :
    (zeroLSpace.{u𝕜, uL, uE} 𝕜 L).tensorNorm = 0 := by
  unfold zeroLSpace; rfl

/-- Over any empty base `M`, the zero `L`-space `zeroLSpace 𝕜 L` is `□`-free for every functor
`□ : LNor_1 → Set`. -/
def zeroLSpace_freeLSpace_of_isEmpty {𝕜 : Type u𝕜} {L : Type uL} [RCLike 𝕜]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L] (sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L)
    (M : Type uM) [IsEmpty M] :
    FreeLSpace sq (zeroLSpace.{u𝕜, uL, uE} 𝕜 L) M where
  equiv S_E :=
    { toFun := fun _ ↦ ⟨0, isLContractive_zero _ S_E⟩
      invFun := fun _ ↦ isEmptyElim
      left_inv := fun _ ↦ funext fun m ↦ isEmptyElim m
      right_inv := fun φ ↦ Subtype.ext <| LinearMap.ext fun x ↦ by
        have hx : x = 0 := Subsingleton.elim x 0
        rw [hx, map_zero, map_zero] }
  naturality ψ _ _ := (LinearMap.comp_zero ψ).symm

/-- Existence predicate form: over any empty base `M`, `zeroLSpace 𝕜 L` satisfies `IsFreeLSpace`
for every functor `sq`. -/
theorem zeroLSpace_isFreeLSpace_of_isEmpty {𝕜 : Type u𝕜} {L : Type uL} [RCLike 𝕜]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L] (sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L)
    (M : Type uM) [IsEmpty M] :
    IsFreeLSpace sq (zeroLSpace.{u𝕜, uL, uE} 𝕜 L) M :=
  (isFreeLSpace_iff sq (zeroLSpace 𝕜 L) M).mpr ⟨zeroLSpace_freeLSpace_of_isEmpty sq M⟩

/-- The single-subspace family `ComplementedFamily.top 𝕜 L` properly presents `L`. -/
theorem top_isProperlyPresented (𝕜 : Type u𝕜) (L : Type uL) [RCLike 𝕜]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L] :
    (ComplementedFamily.top.{u𝕜, uL, uE} 𝕜 L).IsProperlyPresented :=
  (ComplementedFamily.isProperlyPresented_iff _).mpr fun _ _ ↦ ⟨PUnit.unit, fun _ ↦ trivial⟩

/-- The Hilbert sequence space `ℓ_2(ℕ)` is nontrivial. -/
theorem nontrivial_lp_nat_two : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := by
  refine ⟨⟨lp.single 2 0 (1 : ℝ), 0, fun h ↦ ?_⟩⟩
  have h0 : (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)) 0 = (0 : lp (fun _ : ℕ ↦ ℝ) 2) 0 :=
    congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x 0) h
  simp at h0

/-- The Hilbert sequence space `ℓ_2(ℕ)` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lp_nat_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let L := lp (fun _ : ℕ ↦ ℝ) 2
  let N : ℕ := Module.finrank ℝ L + 1
  let ev : ℕ → (L →ₗ[ℝ] ℝ) := fun m ↦
    { toFun := fun x ↦ x m
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let emb : (Fin N → ℝ) →ₗ[ℝ] L :=
    { toFun := fun u ↦ ∑ k : Fin N, u k • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k.1 (1 : ℝ)
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [Finset.smul_sum, mul_smul] }
  have hinj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    ext i
    have hi : ev i.1 (emb u) = 0 := by rw [hu, map_zero]
    change ev i.1 (∑ k : Fin N, u k • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k.1 (1 : ℝ)) = 0 at hi
    rw [map_sum, Finset.sum_eq_single i] at hi
    · rw [map_smul] at hi
      have hself : ev i.1 (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (1 : ℝ)) = 1 :=
        lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 i.1 (1 : ℝ)
      rwa [hself, smul_eq_mul, mul_one] at hi
    · intro k _ hki
      rw [map_smul]
      have hne : i.1 ≠ k.1 := fun h ↦ hki (Fin.ext h.symm)
      have hzero : ev i.1 (lp.single (E := fun _ : ℕ ↦ ℝ) 2 k.1 (1 : ℝ)) = 0 :=
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 k.1 (1 : ℝ) hne
      rw [hzero, smul_zero]
    · intro hni; exact (hni (Finset.mem_univ i)).elim
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at hle
  omega

/-- The top complemented subspace `(ComplementedFamily.top ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).subspace ()`
is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_top_subspace_lp_nat_two :
    ¬ FiniteDimensional ℝ
      ((ComplementedFamily.top.{0, 0, 0} ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).subspace PUnit.unit) := by
  rw [ComplementedFamily.top_subspace]
  intro hfin
  exact not_finiteDimensional_lp_nat_two
    ((LinearEquiv.ofTop (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) rfl).finiteDimensional)

/-- Over the nontrivial Hilbert space `L = ℓ_2(ℕ)` and the properly presented family
`ComplementedFamily.top ℝ L`, `zeroLSpace ℝ L` is `⊙`-free with empty base `PEmpty`, while the
subspace `L^0 = ⊤` is infinite-dimensional. -/
theorem not_finiteDimensional_of_odotFree_empty :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      (ComplementedFamily.top.{0, 0, 0} ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).IsProperlyPresented ∧
      IsFreeLSpace
        (odotFunctor.{0, 0, 0, 0} (ComplementedFamily.top.{0, 0, 0} ℝ (lp (fun _ : ℕ ↦ ℝ) 2)))
        (zeroLSpace.{0, 0, 0} ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) PEmpty.{1} ∧
      ¬ FiniteDimensional ℝ
        ((ComplementedFamily.top.{0, 0, 0} ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).subspace PUnit.unit) :=
  ⟨nontrivial_lp_nat_two,
    top_isProperlyPresented.{0, 0, 0} ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
    zeroLSpace_isFreeLSpace_of_isEmpty _ PEmpty.{1},
    not_finiteDimensional_top_subspace_lp_nat_two⟩

/-- Explicit refutation of the unguarded empty-base implication: on `L = ℓ_2(ℕ)` with
`fam = ComplementedFamily.top ℝ L`, existence of a `⊙`-free `L`-space over an arbitrary type `M`
does not imply finite-dimensionality of `fam.subspace ν`. -/
theorem erratum_must_be_fin_dim_empty_counterexample :
    ¬ ∀ (M : Type) {F : Type} [AddCommGroup F] [Module ℝ F]
        (S_F : LSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) F),
        IsFreeLSpace
            (odotFunctor.{0, 0, 0, 0}
              (ComplementedFamily.top.{0, 0, 0} ℝ (lp (fun _ : ℕ ↦ ℝ) 2)))
            S_F M →
          ∀ ν : PUnit.{1},
            FiniteDimensional ℝ
              ((ComplementedFamily.top.{0, 0, 0} ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).subspace ν) := by
  intro hall
  exact not_finiteDimensional_top_subspace_lp_nat_two
    (hall PEmpty.{1} (zeroLSpace.{0, 0, 0} ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (zeroLSpace_isFreeLSpace_of_isEmpty _ PEmpty.{1}) PUnit.unit)

end EmptyBaseOdotFree

/-! ### Counterexample 2: Non-well-composed `⊕_1 MIN(ℓ_q^n)` on a finite measure space -/

section WellComposedFiniteMeasure

universe u

/-- Counting measure on `Unit` is `σ`-finite. -/
theorem sigmaFinite_count_unit : SigmaFinite (Measure.count : Measure Unit) :=
  inferInstance

private theorem count_unit_univ : (Measure.count : Measure Unit) Set.univ = 1 := by
  have h : (Set.univ : Set Unit) = {()} := by ext ⟨⟩; simp
  rw [h, Measure.count_singleton]

private theorem count_unit_univ_ne_top : (Measure.count : Measure Unit) Set.univ ≠ ∞ := by
  rw [count_unit_univ]; exact ENNReal.one_ne_top

private def unitOneLp : Lp ℝ 2 (Measure.count : Measure Unit) :=
  indicatorConstLp 2 (MeasurableSet.univ : MeasurableSet (Set.univ : Set Unit))
    count_unit_univ_ne_top (1 : ℝ)

private def unitOneSimple : LpSimple ℝ 2 (Measure.count : Measure Unit) :=
  ⟨unitOneLp,
    indicatorConstLp_mem_lpSimpleSubmodule MeasurableSet.univ count_unit_univ_ne_top (1 : ℝ)⟩

private theorem norm_unitOneSimple : ‖unitOneSimple‖ = 1 := by
  change ‖unitOneLp‖ = 1
  unfold unitOneLp
  rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul, Measure.real,
    count_unit_univ, ENNReal.toReal_one, Real.one_rpow]

private theorem lp_two_count_unit_eq_smul (f : Lp ℝ 2 (Measure.count : Measure Unit)) :
    f = (f ()) • unitOneLp := by
  refine Lp.ext ?_
  have h1 : ∀ᵐ x ∂(Measure.count : Measure Unit),
      (((f ()) • unitOneLp : Lp ℝ 2 (Measure.count : Measure Unit)) : Unit → ℝ) x =
        ((f ()) • (unitOneLp : Unit → ℝ)) x := Lp.coeFn_smul (f ()) unitOneLp
  have h2 : ∀ᵐ x ∂(Measure.count : Measure Unit),
      (unitOneLp : Unit → ℝ) x = (Set.univ : Set Unit).indicator (fun _ ↦ (1 : ℝ)) x :=
    indicatorConstLp_coeFn
  rw [Measure.ae_count_iff] at h1 h2
  refine Measure.ae_count_iff.mpr ?_
  intro ⟨⟩
  rw [h1 (), Pi.smul_apply, h2 (), Set.indicator_univ, smul_eq_mul, mul_one]

private def lpSimpleTwoCountUnitLM : ℝ →ₗ[ℝ] LpSimple ℝ 2 (Measure.count : Measure Unit) where
  toFun c := c • unitOneSimple
  map_add' a b := add_smul a b unitOneSimple
  map_smul' a b := by simp [mul_smul]

/-- Linear isometric equivalence identifying `ℝ` with `LpSimple ℝ 2 (Measure.count : Measure Unit)`
via scalar multiples of the unit indicator function. -/
def lpSimpleTwoCountUnitEquiv : ℝ ≃ₗᵢ[ℝ] LpSimple ℝ 2 (Measure.count : Measure Unit) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := lpSimpleTwoCountUnitLM
      norm_map' := fun c ↦ by
        change ‖c • unitOneSimple‖ = ‖c‖
        rw [norm_smul, norm_unitOneSimple, mul_one] }
    fun g ↦ ⟨(g : Lp ℝ 2 (Measure.count : Measure Unit)) (),
      Subtype.ext (lp_two_count_unit_eq_smul (g : Lp ℝ 2 (Measure.count : Measure Unit))).symm⟩

/-- Inverse evaluation of `lpSimpleTwoCountUnitEquiv` evaluates at `() : Unit`. -/
@[simp]
theorem lpSimpleTwoCountUnitEquiv_symm_apply
    (g : LpSimple ℝ 2 (Measure.count : Measure Unit)) :
    lpSimpleTwoCountUnitEquiv.symm g = (g : Lp ℝ 2 (Measure.count : Measure Unit)) () := by
  apply lpSimpleTwoCountUnitEquiv.injective
  rw [lpSimpleTwoCountUnitEquiv.apply_symm_apply]
  exact Subtype.ext (lp_two_count_unit_eq_smul (g : Lp ℝ 2 (Measure.count : Measure Unit)))

/-- `LpSimple ℝ 2 (Measure.count : Measure Unit)` is nontrivial. -/
theorem nontrivial_lpSimple_two_count_unit :
    Nontrivial (LpSimple ℝ 2 (Measure.count : Measure Unit)) :=
  lpSimpleTwoCountUnitEquiv.toLinearEquiv.symm.nontrivial

/-- `LpSimple ℝ 2 (Measure.count : Measure Unit)` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_lpSimple_two_count_unit :
    FiniteDimensional ℝ (LpSimple ℝ 2 (Measure.count : Measure Unit)) :=
  lpSimpleTwoCountUnitEquiv.toLinearEquiv.finiteDimensional

/-- `LpSimple ℝ 2 (Measure.count : Measure Unit)` has dimension `1` over `ℝ`. -/
theorem finrank_lpSimple_two_count_unit :
    Module.finrank ℝ (LpSimple ℝ 2 (Measure.count : Measure Unit)) = 1 := by
  rw [← lpSimpleTwoCountUnitEquiv.toLinearEquiv.finrank_eq, Module.finrank_self]

private theorem nonempty_strongDual_linearIsometry_piLp_top_fin1 {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (W : Submodule ℝ V) [FiniteDimensional ℝ W]
    (hdim : Module.finrank ℝ W ≤ 1) :
    Nonempty (StrongDual ℝ W →ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin 1 ↦ ℝ)) := by
  by_cases hnt : Nontrivial W
  · have hpos : 0 < Module.finrank ℝ W := Module.finrank_pos
    have hdim1 : Module.finrank ℝ W = 1 := le_antisymm hdim hpos
    obtain ⟨w₁, hw₁⟩ := exists_ne (0 : W)
    have hw₁_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁
    let w₀ : W := (‖w₁‖⁻¹ : ℝ) • w₁
    have hw₀_norm : ‖w₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw₁_pos.le), inv_mul_cancel₀ hw₁_pos.ne']
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw₀_norm; norm_num at hw₀_norm
    have htop : Submodule.span ℝ ({w₀} : Set W) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hw₀_ne).trans hdim1.symm)
    let evalLM : StrongDual ℝ W →ₗ[ℝ] PiLp ∞ (fun _ : Fin 1 ↦ ℝ) :=
      { toFun := fun f ↦ WithLp.toLp ∞ fun _ : Fin 1 ↦ f w₀
        map_add' := fun f g ↦ by ext i; rfl
        map_smul' := fun c f ↦ by ext i; rfl }
    refine ⟨{
      toLinearMap := evalLM
      norm_map' := fun f ↦ by
        rw [PiLp.norm_eq_ciSup]
        have hsup : (⨆ i : Fin 1, ‖(evalLM f).ofLp i‖) = ‖f w₀‖ := by
          change (⨆ _ : Fin 1, ‖f w₀‖) = ‖f w₀‖
          exact ciSup_const
        rw [hsup]
        refine le_antisymm ?_ ?_
        · simpa [hw₀_norm] using f.le_opNorm w₀
        · refine ContinuousLinearMap.opNorm_le_bound f (norm_nonneg (f w₀)) fun w ↦ ?_
          have hw_mem : w ∈ Submodule.span ℝ ({w₀} : Set W) := htop.symm ▸ trivial
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw_mem
          rw [map_smul, norm_smul, norm_smul, hw₀_norm, mul_one, mul_comm] }⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨{
      toLinearMap := 0
      norm_map' := fun f ↦ by
        have hf0 : f = 0 := ContinuousLinearMap.ext fun w ↦ by
          rw [Subsingleton.elim w 0, map_zero, zero_apply]
        simp [hf0] }⟩

private theorem false_of_isometric_piLp_two_into_l1DirectSum_le_one {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hdimV : Module.finrank ℝ V = 1)
    [FiniteDimensional ℝ V] {ι' : Type u} (Z : ι' → FinDimComplementedSubspace ℝ V)
    (φ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) →ₗ[ℝ]
      L1DirectSum ℝ (fun j : ι' ↦ StrongDual ℝ (Z j).subspace))
    (hφ : ∀ v : PiLp 2 (fun _ : Fin 2 ↦ ℝ), ‖φ v‖ = ‖v‖) : False := by
  classical
  let E2 := EuclideanSpace ℝ (Fin 2)
  let b₀ : E2 := WithLp.toLp 2 ![1, 0]
  let b₁ : E2 := WithLp.toLp 2 ![0, 1]
  let s : Finset ι' := (φ b₀).finite_support.toFinset ∪ (φ b₁).finite_support.toFinset
  have hdecomp : ∀ v : E2, v = v 0 • b₀ + v 1 • b₁ := fun v ↦ by
    ext i
    fin_cases i <;> simp [E2, b₀, b₁]
  have hsupp : ∀ (v : E2) (j : ι'), φ v j ≠ 0 → j ∈ s := fun v j hj ↦ by
    have hv : φ v = v 0 • φ b₀ + v 1 • φ b₁ := by
      conv_lhs => rw [hdecomp v]
      rw [map_add, map_smul, map_smul]
    rw [hv, L1DirectSum.add_apply, L1DirectSum.smul_apply, L1DirectSum.smul_apply] at hj
    by_contra hjs
    have h0 : φ b₀ j = 0 := by
      by_contra hne
      exact hjs (Finset.mem_union_left _ ((φ b₀).finite_support.mem_toFinset.mpr hne))
    have h1 : φ b₁ j = 0 := by
      by_contra hne
      exact hjs (Finset.mem_union_right _ ((φ b₁).finite_support.mem_toFinset.mpr hne))
    simp [h0, h1] at hj
  have hex : ∀ j : s,
      Nonempty (StrongDual ℝ (Z j.1).subspace →ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin 1 ↦ ℝ)) := fun j ↦ by
    have hle : Module.finrank ℝ (Z j.1).subspace ≤ 1 :=
      (Submodule.finrank_le (Z j.1).subspace).trans_eq hdimV
    exact nonempty_strongDual_linearIsometry_piLp_top_fin1 (Z j.1).subspace hle
  let emb : ∀ j : s, StrongDual ℝ (Z j.1).subspace →ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin 1 ↦ ℝ) :=
    fun j ↦ (hex j).some
  let Target := PiLp 1 (fun _ : s ↦ PiLp ∞ (fun _ : Fin 1 ↦ ℝ))
  let ψLM : E2 →ₗ[ℝ] Target :=
    { toFun := fun v ↦ WithLp.toLp 1 fun j : s ↦ emb j (φ v j.1)
      map_add' := fun v w ↦ by
        ext j i
        change (emb j (φ (v + w) j.1)).ofLp i =
          (emb j (φ v j.1)).ofLp i + (emb j (φ w j.1)).ofLp i
        rw [map_add, L1DirectSum.add_apply, map_add, PiLp.add_apply]
      map_smul' := fun c v ↦ by
        ext j i
        change (emb j (φ (c • v) j.1)).ofLp i = c • (emb j (φ v j.1)).ofLp i
        rw [map_smul, L1DirectSum.smul_apply, map_smul, PiLp.smul_apply] }
  let Ψ : E2 →ₗᵢ[ℝ] Target :=
    { toLinearMap := ψLM
      norm_map' := fun v ↦ by
        rw [PiLp.norm_eq_of_L1]
        calc ∑ j : s, ‖(ψLM v).ofLp j‖
            = ∑ j : s, ‖emb j (φ v j.1)‖ := rfl
          _ = ∑ j : s, ‖φ v j.1‖ := Finset.sum_congr rfl fun j _ ↦ (emb j).norm_map _
          _ = ∑ j ∈ s, ‖φ v j‖ := Finset.sum_coe_sort s (fun j ↦ ‖φ v j‖)
          _ = ‖φ v‖ := (L1DirectSum.norm_eq_sum_of_support_subset (φ v) (hsupp v)).symm
          _ = ‖v‖ := hφ v }
  let Y : Submodule ℝ Target := LinearMap.range Ψ.toLinearMap
  have hpolyY : NormedSpace.IsPolyhedral Y :=
    NormedSpace.isPolyhedral_iff.mpr
      (isPolytope_closedBall_subspace_piLp_one_top (fun _ : s ↦ 1) Y).extremePoints_finite
  have hpolyE : NormedSpace.IsPolyhedral E2 :=
    Ψ.equivRange.isPolyhedral_iff.mpr hpolyY
  exact NormedSpace.not_isPolyhedral_of_strictConvexSpace (by simp [E2]) hpolyE

/-- Over `(Unit, Measure.count)` with `p = 2`, the minimal `L_2^0(Unit)`-space `MIN(ℓ_2^2)` is not
well-composed. -/
theorem not_isWellComposed_minLSpace_piLp_two_count_unit :
    ¬ IsWellComposed.{0, 0, 0, u}
        (minLSpace ℝ (LpSimple ℝ 2 (Measure.count : Measure Unit))
          (PiLp 2 (fun _ : Fin 2 ↦ ℝ))) := by
  let _ : Nontrivial (LpSimple ℝ 2 (Measure.count : Measure Unit)) :=
    nontrivial_lpSimple_two_count_unit
  let _ : FiniteDimensional ℝ (LpSimple ℝ 2 (Measure.count : Measure Unit)) :=
    finiteDimensional_lpSimple_two_count_unit
  intro hwc
  rw [isWellComposed_iff] at hwc
  rcases hwc with ⟨ι', Z, e, he⟩
  refine false_of_isometric_piLp_two_into_l1DirectSum_le_one finrank_lpSimple_two_count_unit
    Z e.toLinearMap fun v ↦ ?_
  have h1 := he.norm_apply v
  rw [wellComposedLSpace_def,
    l1DirectSumLSpace_norm _ (fun j x ↦ minLSpace_norm ℝ _ _ x) (e.toLinearMap v),
    minLSpace_norm ℝ _ _ v] at h1
  exact h1

/-- Over `(Unit, Measure.count)` with `p = q = 2`, the single-summand `ℓ_1`-sum
`⊕_{μ ∈ PUnit} MIN(ℓ_2^2)` is not well-composed. -/
theorem not_isWellComposed_l1DirectSum_minLSpace_piLp_two_count_unit :
    ¬ IsWellComposed.{0, 0, 0, u}
        (l1DirectSumLSpace (fun _ : PUnit.{1} ↦
          minLSpace ℝ (LpSimple ℝ 2 (Measure.count : Measure Unit))
            (PiLp 2 (fun _ : Fin 2 ↦ ℝ)))) := by
  let V := PiLp 2 (fun _ : Fin 2 ↦ ℝ)
  let S₀ := minLSpace ℝ (LpSimple ℝ 2 (Measure.count : Measure Unit)) V
  let sing : V →L[ℝ] L1DirectSum ℝ (fun _ : PUnit.{1} ↦ V) :=
    L1DirectSum.single (𝕜 := ℝ) (X := fun _ : PUnit.{1} ↦ V) PUnit.unit
  let prj : L1DirectSum ℝ (fun _ : PUnit.{1} ↦ V) →L[ℝ] V :=
    L1DirectSum.proj ℝ (fun _ : PUnit.{1} ↦ V) PUnit.unit
  have hcomp : prj.comp sing = ContinuousLinearMap.id ℝ V :=
    L1DirectSum.proj_comp_single_same (𝕜 := ℝ) (X := fun _ : PUnit.{1} ↦ V) PUnit.unit
  let e : V ≃ₗ[ℝ] L1DirectSum ℝ (fun _ : PUnit.{1} ↦ V) :=
    { toFun := sing
      invFun := prj
      left_inv := fun v ↦ congrArg (fun f : V →L[ℝ] V ↦ f v) hcomp
      right_inv := fun x ↦ L1DirectSum.ext fun ⟨⟩ ↦ by
        rw [← L1DirectSum.proj_apply]
        exact congrArg (fun f : V →L[ℝ] V ↦ f (prj x)) hcomp
      map_add' := map_add sing
      map_smul' := map_smul sing }
  have he : IsLIsometric S₀ (l1DirectSumLSpace fun _ : PUnit.{1} ↦ S₀) e.toLinearMap :=
    single_isLIsometric (fun _ : PUnit.{1} ↦ S₀) PUnit.unit
  intro hwc
  exact not_isWellComposed_minLSpace_piLp_two_count_unit (hwc.of_isLIsometric he)

/-- Complete genuine-carrier counterexample over `X = Unit` with counting measure and `p = q = 2`:
`Measure.count` is `σ`-finite, `LpSimple ℝ 2 Measure.count` is nontrivial of dimension `1`, `2` is
Hölder conjugate to `2`, yet neither `MIN(ℓ_2^2)` nor `⊕_{μ ∈ PUnit} MIN(ℓ_2^2)` is well-composed.
-/
theorem erratum_well_composed_finite_measure_space_counterexample :
    SigmaFinite (Measure.count : Measure Unit) ∧
      Nontrivial (LpSimple ℝ 2 (Measure.count : Measure Unit)) ∧
      Module.finrank ℝ (LpSimple ℝ 2 (Measure.count : Measure Unit)) = 1 ∧
      (2 : ℝ≥0∞).HolderConjugate 2 ∧
      ¬ IsWellComposed.{0, 0, 0, u}
          (minLSpace ℝ (LpSimple ℝ 2 (Measure.count : Measure Unit))
            (PiLp 2 (fun _ : Fin 2 ↦ ℝ))) ∧
      ¬ IsWellComposed.{0, 0, 0, u}
          (l1DirectSumLSpace (fun _ : PUnit.{1} ↦
            minLSpace ℝ (LpSimple ℝ 2 (Measure.count : Measure Unit))
              (PiLp 2 (fun _ : Fin 2 ↦ ℝ)))) :=
  ⟨sigmaFinite_count_unit,
    nontrivial_lpSimple_two_count_unit,
    finrank_lpSimple_two_count_unit,
    inferInstance,
    not_isWellComposed_minLSpace_piLp_two_count_unit,
    not_isWellComposed_l1DirectSum_minLSpace_piLp_two_count_unit⟩

/-- Negated universal converse: on `(Unit, Measure.count)` with `p = q = 2`, it is not true that
every `ℓ_1`-sum `⊕_{i ∈ ι} MIN(ℓ_2^{n_i})` is a well-composed `L_2^0(Unit)`-space. -/
theorem erratum_well_composed_converse_false :
    ¬ ∀ (ι : Type) (n : ι → ℕ),
        IsWellComposed.{0, 0, 0, u}
          (l1DirectSumLSpace (fun i : ι ↦
            minLSpace ℝ (LpSimple ℝ 2 (Measure.count : Measure Unit))
              (PiLp 2 (fun _ : Fin (n i) ↦ ℝ)))) := by
  intro hall
  exact not_isWellComposed_l1DirectSum_minLSpace_piLp_two_count_unit (hall PUnit.{1} fun _ ↦ 2)

end WellComposedFiniteMeasure

/-! ### Counterexample 3: Antipodal unit-norm fiber in the coisometry example -/

section AntipodalCoisometryFiber

/-- `0` lies in the half-open angle interval `[0, 2π)`. -/
theorem zero_mem_angleIco : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
  ⟨le_rfl, Real.two_pi_pos⟩

/-- `π` lies in the half-open angle interval `[0, 2π)`. -/
theorem pi_mem_angleIco : Real.pi ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
  ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩

/-- At `t = 0 ∈ [0, 2π)`, the antipodal vector `y = -lp.single 1 ⟨π, _⟩ 1` in `ℓ_1([0, 2π))` has
unit norm and maps under `coisomCLM` to `circleVec 0 = cos 0 • e_0 + sin 0 • e_1`, yet differs
from `g_0 = lp.single 1 ⟨0, _⟩ 1`. -/
theorem erratum_coisometries_antipodal_counterexample :
    ‖-lp.single (E := fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1
        ⟨Real.pi, pi_mem_angleIco⟩ (1 : ℝ)‖ = 1 ∧
      coisomCLM (-lp.single (E := fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1
        ⟨Real.pi, pi_mem_angleIco⟩ (1 : ℝ)) = circleVec 0 ∧
      circleVec 0 =
        Real.cos 0 • EuclideanSpace.single 0 (1 : ℝ) +
          Real.sin 0 • EuclideanSpace.single 1 (1 : ℝ) ∧
      -lp.single (E := fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1
          ⟨Real.pi, pi_mem_angleIco⟩ (1 : ℝ) ≠
        lp.single (E := fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1
          ⟨0, zero_mem_angleIco⟩ (1 : ℝ) := by
  let F := fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ
  let t₀ : Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨0, zero_mem_angleIco⟩
  let tπ : Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨Real.pi, pi_mem_angleIco⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_neg, lp.norm_single zero_lt_one, norm_one]
  · rw [map_neg, coisomCLM_single_one]
    ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp [circleVec_def]
  · intro heq
    have h0 : (-lp.single (E := F) 1 tπ (1 : ℝ)) t₀ = (lp.single (E := F) 1 t₀ (1 : ℝ)) t₀ :=
      congrArg (fun z : lp F 1 ↦ z t₀) heq
    have hne : t₀ ≠ tπ := by
      intro h
      exact Real.pi_ne_zero (congrArg Subtype.val h).symm
    have hlhs : (-lp.single (E := F) 1 tπ (1 : ℝ)) t₀ = 0 := by
      change -(lp.single (E := F) 1 tπ (1 : ℝ) t₀) = 0
      rw [lp.single_apply_ne (E := F) 1 tπ (1 : ℝ) hne, neg_zero]
    rw [hlhs, lp.single_apply_self] at h0
    exact zero_ne_one h0

/-- Explicit negation of the unguarded uniqueness step: it is not true that every norm-one vector
`y ∈ ℓ_1([0, 2π))` satisfying `coisomCLM y = circleVec t` equals `g_t = lp.single 1 t 1`. -/
theorem erratum_coisometries_unique_fiber_false :
    ¬ ∀ (t : Set.Ico (0 : ℝ) (2 * Real.pi))
        (y : lp (fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1),
        ‖y‖ = 1 → coisomCLM y = circleVec t.1 → y = lp.single 1 t (1 : ℝ) := by
  intro hall
  obtain ⟨hnorm, hmap, _, hne⟩ := erratum_coisometries_antipodal_counterexample
  exact hne (hall ⟨0, zero_mem_angleIco⟩ _ hnorm hmap)

end AntipodalCoisometryFiber

end Papers.arxiv_2109_01786

end
