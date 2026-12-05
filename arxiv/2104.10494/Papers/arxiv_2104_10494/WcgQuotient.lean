module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoël Perreau, "On the embeddability of
   countably branching bundle graphs into dual spaces", arXiv:2104.10494,
   https://arxiv.org/abs/2104.10494. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.SzlenkIndex
public import Papers.arxiv_2104_10494.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Rat

/-!
# WCG Separable Quotients and Dual Transport (`arXiv:2104.10494v1`, Section 5.1)

Formalization of Theorem 5.1 (separable quotients of WCG Banach spaces preserving any countable
lower bound on the Szlenk index), inheritance of weak$^*$ unconditional asymptotic structure by
quotients, and reflexive dual transport helpers under standard Lean axioms.

## Main declarations

- `dualQuotientLift`, `dualQuotientLift_apply`, `exists_linearIsometry_quotientDual`: canonical
  linear isometry `StrongDual ℝ (X ⧸ Y) →ₗᵢ[ℝ] StrongDual ℝ X` for any closed subspace `Y`.
- `exists_separable_quotient_lt_szlenkIndex_of_isWCG`: Theorem 5.1 — if `X` is a WCG Banach space
  and `α` is a countable ordinal with `α < szlenkIndex ℝ X`, there is a closed subspace `Y` such
  that `X ⧸ Y` is separable and `α < szlenkIndex ℝ (X ⧸ Y)`.
- `hasWeakStarUncondAsymptoticStructureWith_quotient`,
  `hasWeakStarUncondAsymptoticStructure_quotient`: inheritance of weak$^*$ unconditional asymptotic
  structure by quotients modulo closed subspaces.
- `surjective_inclusionInDoubleDual_strongDual`: reflexivity passes to the strong dual.
- `hasWeakStarUncondAsymptoticStructureWith_strongDual_of_reflexive`,
  `hasWeakStarUncondAsymptoticStructure_strongDual_of_reflexive`: transport of weak unconditional
  asymptotic structure on a reflexive space to weak$^*$ unconditional asymptotic structure on its
  strong dual.

## Source correspondence

* `cbbg_in_dual_spaces.tex`:
  - Section 5.1 (`L905–909`): `exists_separable_quotient_lt_szlenkIndex_of_isWCG`.
  - Section 5.1 (`L926–963`): `dualQuotientLift`, `exists_linearIsometry_quotientDual`,
    `hasWeakStarUncondAsymptoticStructure_quotient`,
    `surjective_inclusionInDoubleDual_strongDual`,
    `hasWeakStarUncondAsymptoticStructure_strongDual_of_reflexive`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace Topology
open scoped BigOperators

namespace Papers.arxiv_2104_10494

universe u

open NormedSpace

section QuotientDual

private def quotientMkCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) : X →L[ℝ] X ⧸ Y :=
  Y.mkQ.mkContinuous 1 (fun x ↦ by simpa using Submodule.Quotient.norm_mk_le Y x)

private theorem quotientMkCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (x : X) :
    quotientMkCLM Y x = Submodule.Quotient.mk x := rfl

private theorem exists_mk_eq_norm_lt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) [IsClosed (Y : Set X)] (z : X ⧸ Y) {r : ℝ} (hr : ‖z‖ < r) :
    ∃ x : X, Submodule.Quotient.mk x = z ∧ ‖x‖ < r := by
  obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective Y z
  have hinf : Metric.infDist x₀ (Y.toAddSubgroup : Set X) < r := by
    change ‖(QuotientAddGroup.mk x₀ : X ⧸ Y.toAddSubgroup)‖ < r at hr
    rwa [QuotientAddGroup.norm_mk] at hr
  obtain ⟨y, hyY, hdist⟩ := (Metric.infDist_lt_iff ⟨0, Y.zero_mem⟩).mp hinf
  refine ⟨x₀ - y, ?_, ?_⟩
  · rw [Submodule.Quotient.eq]
    simpa using Y.neg_mem hyY
  · simpa [dist_eq_norm] using hdist

private theorem opNorm_comp_quotientMkCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) [IsClosed (Y : Set X)] (φ : StrongDual ℝ (X ⧸ Y)) :
    ‖φ.comp (quotientMkCLM Y)‖ = ‖φ‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun x ↦ ?_
    exact (φ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le Y x) (norm_nonneg φ))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    set f : StrongDual ℝ X := φ.comp (quotientMkCLM Y)
    by_cases hf : ‖f‖ = 0
    · have hf0 : f = 0 := norm_eq_zero.mp hf
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Y z
      have h0 : φ (Submodule.Quotient.mk x) = 0 := by
        simpa [f, quotientMkCLM_apply] using congrArg (fun g : StrongDual ℝ X ↦ g x) hf0
      simp [h0, hf]
    · have hfpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hδ : 0 < ε / ‖f‖ := div_pos hε hfpos
      obtain ⟨x, hxq, hxn⟩ := exists_mk_eq_norm_lt Y z (lt_add_of_pos_right ‖z‖ hδ)
      have hfx : φ z = f x := by rw [← hxq]; rfl
      rw [hfx]
      calc ‖f x‖ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
        _ ≤ ‖f‖ * (‖z‖ + ε / ‖f‖) := mul_le_mul_of_nonneg_left hxn.le hfpos.le
        _ = ‖f‖ * ‖z‖ + ε := by rw [mul_add, mul_div_cancel₀ _ hfpos.ne']

/-- The canonical linear isometry `StrongDual ℝ (X ⧸ Y) →ₗᵢ[ℝ] StrongDual ℝ X` induced by
precomposition with the quotient map `X → X ⧸ Y`. -/
def dualQuotientLift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) [IsClosed (Y : Set X)] :
    StrongDual ℝ (X ⧸ Y) →ₗᵢ[ℝ] StrongDual ℝ X where
  toLinearMap :=
    { toFun := fun φ ↦ φ.comp (quotientMkCLM Y)
      map_add' := fun φ ψ ↦ by ext x; simp
      map_smul' := fun c φ ↦ by ext x; simp }
  norm_map' := opNorm_comp_quotientMkCLM Y

/-- Pointwise evaluation of `dualQuotientLift`. -/
@[simp]
theorem dualQuotientLift_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) [IsClosed (Y : Set X)] (φ : StrongDual ℝ (X ⧸ Y)) (x : X) :
    dualQuotientLift Y φ x = φ (Submodule.Quotient.mk x) := by
  simp [dualQuotientLift, quotientMkCLM]

/-- Public witness of the canonical linear isometry `StrongDual ℝ (X ⧸ Y) →ₗᵢ[ℝ] StrongDual ℝ X`. -/
theorem exists_linearIsometry_quotientDual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) [IsClosed (Y : Set X)] :
    ∃ J : StrongDual ℝ (X ⧸ Y) →ₗᵢ[ℝ] StrongDual ℝ X,
      ∀ (φ : StrongDual ℝ (X ⧸ Y)) (x : X), J φ x = φ (Submodule.Quotient.mk x) :=
  ⟨dualQuotientLift Y, dualQuotientLift_apply Y⟩

private def liftFunctionalOfKer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) [IsClosed (Y : Set X)] (f : StrongDual ℝ X)
    (hf : Y ≤ LinearMap.ker f.toLinearMap) : StrongDual ℝ (X ⧸ Y) :=
  (Submodule.liftQ Y f.toLinearMap hf).mkContinuous ‖f‖ fun z ↦ by
    by_cases hfn : ‖f‖ = 0
    · have hf0 : f = 0 := norm_eq_zero.mp hfn
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Y z
      simp [hf0]
    · have hfpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hfn)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨x, hxq, hxn⟩ := exists_mk_eq_norm_lt Y z (lt_add_of_pos_right ‖z‖ (div_pos hε hfpos))
      subst hxq
      rw [Submodule.liftQ_apply]
      calc ‖f.toLinearMap x‖ = ‖f x‖ := rfl
        _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
        _ ≤ ‖f‖ * (‖Submodule.Quotient.mk x‖ + ε / ‖f‖) :=
          mul_le_mul_of_nonneg_left hxn.le hfpos.le
        _ = ‖f‖ * ‖Submodule.Quotient.mk x‖ + ε := by rw [mul_add, mul_div_cancel₀ _ hfpos.ne']

private theorem liftFunctionalOfKer_mk {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) [IsClosed (Y : Set X)] (f : StrongDual ℝ X)
    (hf : Y ≤ LinearMap.ker f.toLinearMap) (x : X) :
    liftFunctionalOfKer Y f hf (Submodule.Quotient.mk x) = f x := rfl

private theorem dualQuotientLift_liftFunctionalOfKer {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (Y : Submodule ℝ X) [IsClosed (Y : Set X)] (f : StrongDual ℝ X)
    (hf : Y ≤ LinearMap.ker f.toLinearMap) :
    dualQuotientLift Y (liftFunctionalOfKer Y f hf) = f := by
  ext x
  exact liftFunctionalOfKer_mk Y f hf x

private theorem norm_liftFunctionalOfKer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) [IsClosed (Y : Set X)] (f : StrongDual ℝ X)
    (hf : Y ≤ LinearMap.ker f.toLinearMap) :
    ‖liftFunctionalOfKer Y f hf‖ = ‖f‖ := by
  rw [← (dualQuotientLift Y).norm_map, dualQuotientLift_liftFunctionalOfKer]

private theorem norm_sub_liftFunctionalOfKer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) [IsClosed (Y : Set X)] {f g : StrongDual ℝ X}
    (hf : Y ≤ LinearMap.ker f.toLinearMap) (hg : Y ≤ LinearMap.ker g.toLinearMap) :
    ‖liftFunctionalOfKer Y f hf - liftFunctionalOfKer Y g hg‖ = ‖f - g‖ := by
  rw [← (dualQuotientLift Y).norm_map, map_sub, dualQuotientLift_liftFunctionalOfKer,
    dualQuotientLift_liftFunctionalOfKer]

end QuotientDual

section WeakHelpers

private theorem isClosed_toWeakSpace_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Submodule ℝ E) (hW : IsClosed (W : Set E)) :
    IsClosed (toWeakSpace ℝ E '' (W : Set E)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro w hw
  have hx : (toWeakSpace ℝ E).symm w ∉ (W : Set E) := by
    intro hmem
    exact hw ⟨(toWeakSpace ℝ E).symm w, hmem, (toWeakSpace ℝ E).apply_symm_apply w⟩
  obtain ⟨φ, u, hφW, hφx⟩ := geometric_hahn_banach_closed_point W.convex hW hx
  let U : Set (WeakSpace ℝ E) := {v : WeakSpace ℝ E | u < φ ((toWeakSpace ℝ E).symm v)}
  have hUopen : IsOpen U := isOpen_Ioi.preimage (WeakBilin.eval_continuous _ φ)
  have hwU : w ∈ U := hφx
  refine Filter.mem_of_superset (hUopen.mem_nhds hwU) fun v hv hvW ↦ ?_
  obtain ⟨y, hyW, rfl⟩ := hvW
  have hvy : φ y < u := hφW y hyW
  have hv' : u < φ y := by simpa [U] using hv
  exact lt_asymm hvy hv'

private theorem exists_finset_ball_subset_of_mem_nhds_weakDual {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {f : WeakDual ℝ Z} {U : Set (WeakDual ℝ Z)} (hU : U ∈ 𝓝 f) :
    ∃ (S : Finset Z) (r : ℝ), 0 < r ∧
      {g : WeakDual ℝ Z | ∀ z ∈ S, |g z - f z| < r} ⊆ U := by
  have hinj : Function.Injective (topDualPairing ℝ Z) := fun g₁ g₂ h ↦
    ContinuousLinearMap.ext fun z ↦ LinearMap.congr_fun h z
  have hnhds : 𝓝 f =
      Filter.comap (fun (g : WeakDual ℝ Z) (z : Z) ↦ g z) (𝓝 fun z : Z ↦ f z) :=
    (WeakBilin.isEmbedding hinj).isInducing.nhds_eq_comap f
  rw [hnhds, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨S, t, ht, hStV⟩ := hV
  have hr : ∀ z : Z, ∃ rz : ℝ, 0 < rz ∧ Metric.ball (f z) rz ⊆ t z := fun z ↦
    Metric.mem_nhds_iff.mp (ht z)
  choose rz hrz_pos hrz_sub using hr
  by_cases hS : S.Nonempty
  · refine ⟨S, S.inf' hS rz, ?_, fun g hg ↦ hVU (hStV fun z hz ↦ ?_)⟩
    · rw [Finset.lt_inf'_iff]
      exact fun z _ ↦ hrz_pos z
    · exact hrz_sub z (by
        rw [Metric.mem_ball, Real.dist_eq]
        exact (hg z hz).trans_le (Finset.inf'_le rz hz))
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    refine ⟨∅, 1, zero_lt_one, fun g _ ↦ hVU (hStV fun z hz ↦ ?_)⟩
    simp at hz

private theorem finset_ball_mem_nhds_weakDual {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : WeakDual ℝ Z) (S : Finset Z) {r : ℝ} (hr : 0 < r) :
    {g : WeakDual ℝ Z | ∀ z ∈ S, |g z - f z| < r} ∈ 𝓝 f := by
  have heq : {g : WeakDual ℝ Z | ∀ z ∈ S, |g z - f z| < r} =
      ⋂ z ∈ S, (fun g : WeakDual ℝ Z ↦ g z) ⁻¹' Metric.ball (f z) r := by
    ext g
    simp [Metric.mem_ball, Real.dist_eq]
  rw [heq]
  refine (isOpen_biInter_finset fun z _ ↦
    Metric.isOpen_ball.preimage (WeakDual.eval_continuous z)).mem_nhds ?_
  simp [Metric.mem_ball, hr]

private def ratSpan {X : Type*} [AddCommGroup X] [Module ℝ X] (S : Set X) : Set X :=
  Set.range fun c : S →₀ ℚ ↦ c.sum fun x q ↦ (q : ℝ) • x.1

private theorem zero_mem_ratSpan {X : Type*} [AddCommGroup X] [Module ℝ X] (S : Set X) :
    (0 : X) ∈ ratSpan S :=
  ⟨0, by simp⟩

private theorem subset_ratSpan {X : Type*} [AddCommGroup X] [Module ℝ X] {S : Set X} :
    S ⊆ ratSpan S := fun x hx ↦
  ⟨Finsupp.single ⟨x, hx⟩ 1, by simp⟩

private theorem add_mem_ratSpan {X : Type*} [AddCommGroup X] [Module ℝ X] {S : Set X}
    {x y : X} (hx : x ∈ ratSpan S) (hy : y ∈ ratSpan S) :
    x + y ∈ ratSpan S := by
  obtain ⟨c₁, rfl⟩ := hx
  obtain ⟨c₂, rfl⟩ := hy
  refine ⟨c₁ + c₂, ?_⟩
  dsimp only
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ a b; simp [add_smul]

private theorem rat_smul_mem_ratSpan {X : Type*} [AddCommGroup X] [Module ℝ X] {S : Set X}
    (r : ℚ) {x : X} (hx : x ∈ ratSpan S) :
    (r : ℝ) • x ∈ ratSpan S := by
  obtain ⟨c, rfl⟩ := hx
  refine ⟨r • c, ?_⟩
  dsimp only
  rw [Finsupp.smul_sum]
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_smul]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [smul_smul]
  · intro _; simp

private theorem ratSpan_mono {X : Type*} [AddCommGroup X] [Module ℝ X] {S T : Set X} (h : S ⊆ T) :
    ratSpan S ⊆ ratSpan T := by
  rintro _ ⟨c, rfl⟩
  refine ⟨c.mapDomain (Set.inclusion h), ?_⟩
  dsimp only
  rw [Finsupp.sum_mapDomain_index]
  · intro _; simp
  · intro _ a b; simp [add_smul]

private theorem ratSpan_countable {X : Type*} [AddCommGroup X] [Module ℝ X] {S : Set X}
    (hS : S.Countable) : (ratSpan S).Countable := by
  have : Countable S := hS.to_subtype
  exact Set.countable_range _

private theorem exists_nat_finset_subset_of_mono {α : Type*} {A : ℕ → Set α}
    (hmono : Monotone A) (F : Finset (⋃ k : ℕ, A k : Set α)) :
    ∃ k : ℕ, ∀ x ∈ F, x.1 ∈ A k := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert a s _ ih =>
    obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp a.2
    obtain ⟨k₂, hk₂⟩ := ih
    refine ⟨max k₁ k₂, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact hmono (le_max_left k₁ k₂) hk₁
    · exact hmono (le_max_right k₁ k₂) (hk₂ x hxs)

private theorem ratSpan_iUnion_of_mono {X : Type*} [AddCommGroup X] [Module ℝ X]
    {E : ℕ → Set X} (hmono : Monotone E) :
    ratSpan (⋃ k : ℕ, E k) = ⋃ k : ℕ, ratSpan (E k) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨c, rfl⟩
    obtain ⟨k, hk⟩ := exists_nat_finset_subset_of_mono hmono c.support
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    classical
    let c' : E k →₀ ℚ :=
      ∑ a ∈ c.support.attach,
        Finsupp.single ⟨a.1.1, hk a.1 a.2⟩ (c a.1)
    refine ⟨c', ?_⟩
    have hsum : (c'.sum fun x q ↦ (q : ℝ) • x.1) =
        ∑ a ∈ c.support.attach, (c a.1 : ℝ) • a.1.1 := by
      dsimp only [c']
      induction c.support.attach using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, Finsupp.sum_add_index']
        · simp [ih]
        · intro _; simp
        · intro _ p q; simp [add_smul]
    dsimp only
    rw [hsum, Finset.sum_attach c.support (fun a ↦ (c a : ℝ) • a.1)]
    rfl
  · exact Set.iUnion_subset fun k ↦ ratSpan_mono (Set.subset_iUnion E k)

private theorem span_le_closure_image_ratSpan {X Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (q : X →L[ℝ] Z) (E : Set X) :
    (Submodule.span ℝ (q '' E) : Set Z) ⊆ closure (q '' ratSpan E) := by
  let W : Submodule ℝ Z :=
    { carrier := closure (q '' ratSpan E)
      zero_mem' := subset_closure ⟨0, zero_mem_ratSpan E, map_zero q⟩
      add_mem' := fun {a b} ha hb ↦ by
        obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp ha
        obtain ⟨v, hv_mem, hv_lim⟩ := mem_closure_iff_seq_limit.mp hb
        refine mem_closure_iff_seq_limit.mpr ⟨fun n ↦ u n + v n, fun n ↦ ?_, hu_lim.add hv_lim⟩
        obtain ⟨x, hx, hux⟩ := hu_mem n
        obtain ⟨y, hy, hvy⟩ := hv_mem n
        exact ⟨x + y, add_mem_ratSpan hx hy, by rw [map_add, hux, hvy]⟩
      smul_mem' := fun c {a} ha ↦ by
        obtain ⟨r, hr_mem, hr_lim⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast c)
        obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp ha
        refine mem_closure_iff_seq_limit.mpr ⟨fun n ↦ r n • u n, fun n ↦ ?_, hr_lim.smul hu_lim⟩
        obtain ⟨rn, hrn⟩ := hr_mem n
        obtain ⟨x, hx, hux⟩ := hu_mem n
        exact ⟨(rn : ℝ) • x, rat_smul_mem_ratSpan rn hx, by rw [map_smul, hrn, hux]⟩ }
  have hsub : q '' E ⊆ (W : Set Z) := fun z hz ↦ by
    obtain ⟨x, hx, rfl⟩ := hz
    exact subset_closure ⟨x, subset_ratSpan hx, rfl⟩
  exact Submodule.span_le.mpr hsub

end WeakHelpers

section WcgTheorem

private structure StepState {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X) where
  D : Set (StrongDual ℝ X)
  E : Set X
  hD : D.Countable
  hE : E.Countable
  hEK : E ⊆ K

private theorem exists_countable_dense_subset_of_countable_eval {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (K : Set X)
    (D : Set (StrongDual ℝ X)) (hD : D.Countable) :
    ∃ Eadd : Set X, Eadd.Countable ∧ Eadd ⊆ K ∧
      ∀ x ∈ K, ∀ (F : Finset D) (r : ℝ), 0 < r →
        ∃ y ∈ Eadd, ∀ f ∈ F, |f.1 y - f.1 x| < r := by
  have : Countable D := hD.to_subtype
  let Φ : X → (D → ℝ) := fun x f ↦ f.1 x
  obtain ⟨s, hs_count, hs_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Φ '' K)
  have : Countable s := hs_count.to_subtype
  have hpick : ∀ p : s, ∃ x ∈ K, Φ x = p.1.1 := fun p ↦ p.1.2
  choose pick hpickK hpickΦ using hpick
  refine ⟨Set.range pick, Set.countable_range pick, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩; exact hpickK p
  · intro x hxK F r hr
    let U : Set (D → ℝ) := {g : D → ℝ | ∀ f ∈ F, |g f - f.1 x| < r}
    have hUopen : IsOpen U := by
      have heq : U = ⋂ f ∈ F, (fun g : D → ℝ ↦ g f) ⁻¹' Metric.ball (f.1 x) r := by
        ext g; simp [U, Metric.mem_ball, Real.dist_eq]
      rw [heq]
      exact isOpen_biInter_finset fun f _ ↦
        Metric.isOpen_ball.preimage (continuous_apply f)
    let Usub : Set (Φ '' K) := Subtype.val ⁻¹' U
    have hUsub_open : IsOpen Usub := hUopen.preimage continuous_subtype_val
    have hUsub_ne : Usub.Nonempty := ⟨⟨Φ x, x, hxK, rfl⟩, fun f _ ↦ by simp [Φ, hr]⟩
    obtain ⟨p, hpU, hps⟩ := hs_dense.inter_open_nonempty Usub hUsub_open hUsub_ne
    refine ⟨pick ⟨p, hps⟩, ⟨⟨p, hps⟩, rfl⟩, fun f hf ↦ ?_⟩
    have h1 : f.1 (pick ⟨p, hps⟩) = p.1 f := congrFun (hpickΦ ⟨p, hps⟩) f
    have h2 : |p.1 f - f.1 x| < r := hpU f hf
    rwa [h1]

private theorem countable_Iio_of_card_le_aleph0 {α : Ordinal.{u}}
    (hα : α.card ≤ Cardinal.aleph0) : Countable {γ : Ordinal.{u} // γ < α} := by
  rw [← Cardinal.mk_le_aleph0_iff]
  change Cardinal.mk (Set.Iio α) ≤ Cardinal.aleph0
  rw [Ordinal.cardinalMk_Iio]
  simpa using (Cardinal.lift_le.mpr hα)

private theorem exists_next_step {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X) {α : Ordinal.{u}} (hα : α.card ≤ Cardinal.aleph0) {ε : ℝ}
    (S : StepState K) :
    ∃ S' : StepState K,
      S.D ⊆ S'.D ∧ S.E ⊆ S'.E ∧
      (∀ x ∈ K, ∀ (F : Finset S.D) (r : ℝ), 0 < r →
        ∃ y ∈ S'.E, ∀ f ∈ F, |f.1 y - f.1 x| < r) ∧
      (∀ (f : S.D) (γ : {γ : Ordinal.{u} // γ < α}) (F : Finset (ratSpan S'.E)) (m : ℕ),
        StrongDual.toWeakDual f.1 ∈
            NormedSpace.szlenkIter ℝ ε (NormedSpace.weakStarClosedUnitBall ℝ X) (γ.1 + 1) →
          ∃ u ∈ S'.D, ∃ v ∈ S'.D,
            StrongDual.toWeakDual u ∈
              NormedSpace.szlenkIter ℝ ε (NormedSpace.weakStarClosedUnitBall ℝ X) γ.1 ∧
            StrongDual.toWeakDual v ∈
              NormedSpace.szlenkIter ℝ ε (NormedSpace.weakStarClosedUnitBall ℝ X) γ.1 ∧
            (∀ x ∈ F, |u x.1 - f.1 x.1| < 1 / ((m : ℝ) + 1)) ∧
            (∀ x ∈ F, |v x.1 - f.1 x.1| < 1 / ((m : ℝ) + 1)) ∧
            ε < ‖u - v‖) := by
  classical
  obtain ⟨Eadd, hEadd_count, hEadd_sub, hEadd_dense⟩ :=
    exists_countable_dense_subset_of_countable_eval K S.D S.hD
  let E' : Set X := S.E ∪ Eadd
  have hE'_count : E'.Countable := S.hE.union hEadd_count
  have hE'_sub : E' ⊆ K := Set.union_subset S.hEK hEadd_sub
  let Q : Set X := ratSpan E'
  have hQ_count : Q.Countable := ratSpan_countable hE'_count
  have : Countable S.D := S.hD.to_subtype
  have : Countable {γ : Ordinal.{u} // γ < α} := countable_Iio_of_card_le_aleph0 hα
  have : Countable Q := hQ_count.to_subtype
  let Idx := S.D × {γ : Ordinal.{u} // γ < α} × Finset Q × ℕ
  have : Countable Idx := inferInstance
  have hpick : ∀ idx : Idx,
      StrongDual.toWeakDual idx.1.1 ∈
          NormedSpace.szlenkIter ℝ ε (NormedSpace.weakStarClosedUnitBall ℝ X) (idx.2.1.1 + 1) →
        ∃ p : StrongDual ℝ X × StrongDual ℝ X,
          StrongDual.toWeakDual p.1 ∈
            NormedSpace.szlenkIter ℝ ε (NormedSpace.weakStarClosedUnitBall ℝ X) idx.2.1.1 ∧
          StrongDual.toWeakDual p.2 ∈
            NormedSpace.szlenkIter ℝ ε (NormedSpace.weakStarClosedUnitBall ℝ X) idx.2.1.1 ∧
          (∀ x ∈ idx.2.2.1, |p.1 x.1 - idx.1.1 x.1| < 1 / ((idx.2.2.2 : ℝ) + 1)) ∧
          (∀ x ∈ idx.2.2.1, |p.2 x.1 - idx.1.1 x.1| < 1 / ((idx.2.2.2 : ℝ) + 1)) ∧
          ε < ‖p.1 - p.2‖ := by
    rintro ⟨f, γ, F, m⟩ hf
    let V : Set (WeakDual ℝ X) :=
      {g : WeakDual ℝ X | ∀ x ∈ F.image Subtype.val, |g x - f.1 x| < 1 / ((m : ℝ) + 1)}
    have hV : V ∈ 𝓝 (StrongDual.toWeakDual f.1) :=
      finset_ball_mem_nhds_weakDual (StrongDual.toWeakDual f.1) (F.image Subtype.val)
        (by positivity)
    have hderiv : StrongDual.toWeakDual f.1 ∈
        NormedSpace.szlenkDeriv ℝ ε
          (NormedSpace.szlenkIter ℝ ε (NormedSpace.weakStarClosedUnitBall ℝ X) γ.1) := by
      rwa [← NormedSpace.szlenkIter_add_one]
    obtain ⟨u, ⟨huV, huIter⟩, v, ⟨hvV, hvIter⟩, huv⟩ :=
      (NormedSpace.mem_szlenkDeriv_iff.mp hderiv).2 V hV
    refine ⟨(WeakDual.toStrongDual u, WeakDual.toStrongDual v), ?_, ?_, ?_, ?_, huv⟩
    · simpa using huIter
    · simpa using hvIter
    · intro x hxF
      exact huV x.1 (Finset.mem_image_of_mem Subtype.val hxF)
    · intro x hxF
      exact hvV x.1 (Finset.mem_image_of_mem Subtype.val hxF)
  let pickPair : Idx → StrongDual ℝ X × StrongDual ℝ X := fun idx ↦
    if h : StrongDual.toWeakDual idx.1.1 ∈
        NormedSpace.szlenkIter ℝ ε (NormedSpace.weakStarClosedUnitBall ℝ X) (idx.2.1.1 + 1) then
      Classical.choose (hpick idx h)
    else (0, 0)
  let D' : Set (StrongDual ℝ X) :=
    S.D ∪ Set.range (fun idx ↦ (pickPair idx).1) ∪ Set.range (fun idx ↦ (pickPair idx).2)
  have hD'_count : D'.Countable :=
    (S.hD.union (Set.countable_range _)).union (Set.countable_range _)
  refine ⟨⟨D', E', hD'_count, hE'_count, hE'_sub⟩, ?_, ?_, ?_, ?_⟩
  · exact Set.subset_union_left.trans Set.subset_union_left
  · exact Set.subset_union_left
  · intro x hxK F r hr
    obtain ⟨y, hy, hyapprox⟩ := hEadd_dense x hxK F r hr
    exact ⟨y, Or.inr hy, hyapprox⟩
  · intro f γ F m hf
    let idx : Idx := (f, γ, F, m)
    refine ⟨(pickPair idx).1, Or.inl (Or.inr ⟨idx, rfl⟩),
      (pickPair idx).2, Or.inr ⟨idx, rfl⟩, ?_⟩
    dsimp only [pickPair]
    rw [dite_eq_left hf]
    exact Classical.choose_spec (hpick idx hf)

/-- **Theorem 5.1** (`arXiv:2104.10494v1`, Section 5.1): If `X` is a WCG Banach space and `α` is a
countable ordinal with `α < szlenkIndex ℝ X`, then there exists a closed subspace `Y` of `X` such
that `X ⧸ Y` is separable and `α < szlenkIndex ℝ (X ⧸ Y)`. -/
theorem exists_separable_quotient_lt_szlenkIndex_of_isWCG
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hWCG : NormedSpace.IsWCG ℝ X)
    {α : Ordinal.{u}} (hα : α.card ≤ Cardinal.aleph0)
    (hlt : (α : WithTop Ordinal.{u}) < NormedSpace.szlenkIndex ℝ X) :
    ∃ (Y : Submodule ℝ X) (_ : IsClosed (Y : Set X)),
      SeparableSpace (X ⧸ Y) ∧
      (α : WithTop Ordinal.{u}) < NormedSpace.szlenkIndex ℝ (X ⧸ Y) := by
  classical
  obtain ⟨ε, hε, x0, hx0⟩ := NormedSpace.lt_szlenkIndex_iff.mp hlt
  obtain ⟨K, hK_comp, hK_dense⟩ := NormedSpace.isWCG_iff.mp hWCG
  let x0Star : StrongDual ℝ X := WeakDual.toStrongDual x0
  let s0 : StepState K := ⟨{x0Star}, ∅, Set.countable_singleton x0Star, Set.countable_empty,
    Set.empty_subset K⟩
  let stepFn : StepState K → StepState K := fun S ↦
    Classical.choose (exists_next_step K hα (ε := ε) S)
  have hstep : ∀ S : StepState K,
      S.D ⊆ (stepFn S).D ∧ S.E ⊆ (stepFn S).E ∧
      (∀ x ∈ K, ∀ (F : Finset S.D) (r : ℝ), 0 < r →
        ∃ y ∈ (stepFn S).E, ∀ f ∈ F, |f.1 y - f.1 x| < r) ∧
      (∀ (f : S.D) (γ : {γ : Ordinal.{u} // γ < α}) (F : Finset (ratSpan (stepFn S).E)) (m : ℕ),
        StrongDual.toWeakDual f.1 ∈
            NormedSpace.szlenkIter ℝ ε (NormedSpace.weakStarClosedUnitBall ℝ X) (γ.1 + 1) →
          ∃ u ∈ (stepFn S).D, ∃ v ∈ (stepFn S).D,
            StrongDual.toWeakDual u ∈
              NormedSpace.szlenkIter ℝ ε (NormedSpace.weakStarClosedUnitBall ℝ X) γ.1 ∧
            StrongDual.toWeakDual v ∈
              NormedSpace.szlenkIter ℝ ε (NormedSpace.weakStarClosedUnitBall ℝ X) γ.1 ∧
            (∀ x ∈ F, |u x.1 - f.1 x.1| < 1 / ((m : ℝ) + 1)) ∧
            (∀ x ∈ F, |v x.1 - f.1 x.1| < 1 / ((m : ℝ) + 1)) ∧
            ε < ‖u - v‖) := fun S ↦
    Classical.choose_spec (exists_next_step K hα (ε := ε) S)
  let seq : ℕ → StepState K := fun k ↦ Nat.rec s0 (fun _ S ↦ stepFn S) k
  have hD_mono : Monotone (fun k ↦ (seq k).D) :=
    monotone_nat_of_le_succ fun k ↦ (hstep (seq k)).1
  have hE_mono : Monotone (fun k ↦ (seq k).E) :=
    monotone_nat_of_le_succ fun k ↦ (hstep (seq k)).2.1
  let D : Set (StrongDual ℝ X) := ⋃ k : ℕ, (seq k).D
  let E : Set X := ⋃ k : ℕ, (seq k).E
  have hE_count : E.Countable := Set.countable_iUnion fun k ↦ (seq k).hE
  have hE_sub_K : E ⊆ K := Set.iUnion_subset fun k ↦ (seq k).hEK
  have hx0_mem_D : x0Star ∈ D := Set.mem_iUnion.mpr ⟨0, Set.mem_singleton x0Star⟩
  let Y : Submodule ℝ X := ⨅ f : D, LinearMap.ker f.1.toLinearMap
  have hY_closed : IsClosed (Y : Set X) := by
    have heq : (Y : Set X) = ⋂ f : D, (f.1 ⁻¹' ({0} : Set ℝ)) := by
      ext x
      simp [Y]
    rw [heq]
    exact isClosed_iInter fun f ↦ isClosed_singleton.preimage f.1.continuous
  have : IsClosed (Y : Set X) := hY_closed
  let q : X →L[ℝ] X ⧸ Y := quotientMkCLM Y
  have hY_le_ker : ∀ (f : StrongDual ℝ X), f ∈ D → Y ≤ LinearMap.ker f.toLinearMap := by
    intro f hf x hx
    exact ((Submodule.mem_iInf _).mp hx) ⟨f, hf⟩
  let liftD : ∀ (f : StrongDual ℝ X), f ∈ D → StrongDual ℝ (X ⧸ Y) :=
    fun f hf ↦ liftFunctionalOfKer Y f (hY_le_ker f hf)
  -- Step A: `q '' K` is weakly compact and `q '' E` is weakly dense in `q '' K`.
  have hK_q_comp : IsCompact (toWeakSpace ℝ (X ⧸ Y) '' (q '' K)) := by
    convert hK_comp.image (WeakSpace.map q).continuous using 1
    rw [Set.image_image, Set.image_image]
    rfl
  let Φ : WeakSpace ℝ (X ⧸ Y) → (D → ℝ) := fun z f ↦
    liftD f.1 f.2 ((toWeakSpace ℝ (X ⧸ Y)).symm z)
  have hΦ_cont : Continuous Φ :=
    continuous_pi fun f ↦ WeakBilin.eval_continuous _ (liftD f.1 f.2)
  have hΦ_inj : Function.Injective Φ := by
    intro z₁ z₂ hEq
    obtain ⟨x₁, hx₁⟩ := Submodule.Quotient.mk_surjective Y ((toWeakSpace ℝ (X ⧸ Y)).symm z₁)
    obtain ⟨x₂, hx₂⟩ := Submodule.Quotient.mk_surjective Y ((toWeakSpace ℝ (X ⧸ Y)).symm z₂)
    have hdiff : x₁ - x₂ ∈ Y := by
      refine (Submodule.mem_iInf _).mpr fun f ↦ ?_
      change f.1 (x₁ - x₂) = 0
      rw [map_sub, sub_eq_zero]
      have hfEq := congrFun hEq f
      dsimp only [Φ] at hfEq
      rw [← hx₁, ← hx₂] at hfEq
      simpa [liftD, liftFunctionalOfKer_mk] using hfEq
    have hmk : (Submodule.Quotient.mk x₁ : X ⧸ Y) = Submodule.Quotient.mk x₂ :=
      (Submodule.Quotient.eq Y).mpr hdiff
    apply (toWeakSpace ℝ (X ⧸ Y)).symm.injective
    rw [← hx₁, ← hx₂, hmk]
  have hweak_dense :
      toWeakSpace ℝ (X ⧸ Y) '' (q '' K) ⊆
        closure (toWeakSpace ℝ (X ⧸ Y) '' (q '' E)) := by
    let S : Set (WeakSpace ℝ (X ⧸ Y)) := toWeakSpace ℝ (X ⧸ Y) '' (q '' K)
    let T : Set (WeakSpace ℝ (X ⧸ Y)) := closure (toWeakSpace ℝ (X ⧸ Y) '' (q '' E))
    have hST_comp : IsCompact (S ∩ T) := hK_q_comp.inter_right isClosed_closure
    have hΦST_closed : IsClosed (Φ '' (S ∩ T)) := (hST_comp.image hΦ_cont).isClosed
    have hE_in_ST : toWeakSpace ℝ (X ⧸ Y) '' (q '' E) ⊆ S ∩ T :=
      Set.subset_inter
        (Set.image_mono (Set.image_mono hE_sub_K))
        subset_closure
    have hcl_sub : closure (Φ '' (toWeakSpace ℝ (X ⧸ Y) '' (q '' E))) ⊆ Φ '' (S ∩ T) :=
      closure_minimal (Set.image_mono hE_in_ST) hΦST_closed
    have hΦS_sub : Φ '' S ⊆ Φ '' (S ∩ T) := by
      rintro _ ⟨w, hwS, rfl⟩
      apply hcl_sub
      obtain ⟨_, ⟨x, hxK, rfl⟩, rfl⟩ := hwS
      rw [mem_closure_iff_nhds]
      intro U hU
      rw [nhds_pi, Filter.mem_pi'] at hU
      obtain ⟨F, t, ht, hFtU⟩ := hU
      have hr : ∀ f : D, ∃ rf : ℝ,
          0 < rf ∧ Metric.ball (Φ (toWeakSpace ℝ (X ⧸ Y) (q x)) f) rf ⊆ t f :=
        fun f ↦ Metric.mem_nhds_iff.mp (ht f)
      choose rf hrf_pos hrf_sub using hr
      obtain ⟨k, hk⟩ := exists_nat_finset_subset_of_mono hD_mono F
      let Fk : Finset (seq k).D :=
        F.attach.image fun f ↦ ⟨f.1.1, hk f.1 f.2⟩
      let r : ℝ := if hF : F.Nonempty then F.inf' hF rf else 1
      have hr_pos : 0 < r := by
        dsimp only [r]
        split_ifs with hF
        · exact (Finset.lt_inf'_iff hF).mpr fun f _ ↦ hrf_pos f
        · exact zero_lt_one
      obtain ⟨y, hyE, hyapprox⟩ := (hstep (seq k)).2.2.1 x hxK Fk r hr_pos
      refine ⟨Φ (toWeakSpace ℝ (X ⧸ Y) (q y)), hFtU fun f hfF ↦ ?_,
        toWeakSpace ℝ (X ⧸ Y) (q y),
        ⟨q y, ⟨y, Set.mem_iUnion.mpr ⟨k + 1, hyE⟩, rfl⟩, rfl⟩, rfl⟩
      refine hrf_sub f ?_
      rw [Metric.mem_ball, Real.dist_eq]
      have hmemFk : (⟨f.1, hk f hfF⟩ : (seq k).D) ∈ Fk :=
        Finset.mem_image.mpr ⟨⟨f, hfF⟩, Finset.mem_attach _ _, rfl⟩
      have hlt_r : |f.1 y - f.1 x| < r := hyapprox ⟨f.1, hk f hfF⟩ hmemFk
      have hr_le : r ≤ rf f := by
        dsimp only [r]
        rw [dite_eq_left ⟨f, hfF⟩]
        exact Finset.inf'_le rf hfF
      have hΦx : Φ (toWeakSpace ℝ (X ⧸ Y) (q x)) f = f.1 x := by
        simp [Φ, liftD, q, quotientMkCLM_apply, liftFunctionalOfKer_mk]
      have hΦy : Φ (toWeakSpace ℝ (X ⧸ Y) (q y)) f = f.1 y := by
        simp [Φ, liftD, q, quotientMkCLM_apply, liftFunctionalOfKer_mk]
      rw [hΦx, hΦy]
      exact hlt_r.trans_le hr_le
    intro w hwS
    obtain ⟨w', hw'ST, hEq⟩ := hΦS_sub ⟨w, hwS, rfl⟩
    have : w' = w := hΦ_inj hEq
    exact this ▸ hw'ST.2
  -- Step B: Norm-density of `q '' ratSpan E` and separability of `X ⧸ Y`.
  have hdense_ratSpan : Dense (q '' ratSpan E) := by
    let W : Submodule ℝ (X ⧸ Y) := (Submodule.span ℝ (q '' E)).topologicalClosure
    have hW_weak_closed : IsClosed (toWeakSpace ℝ (X ⧸ Y) '' (W : Set (X ⧸ Y))) :=
      isClosed_toWeakSpace_submodule W (Submodule.isClosed_topologicalClosure _)
    have hqE_sub_W : q '' E ⊆ (W : Set (X ⧸ Y)) :=
      (Submodule.subset_span (R := ℝ)).trans (Submodule.le_topologicalClosure _)
    have hqK_sub_W : q '' K ⊆ (W : Set (X ⧸ Y)) := by
      have h1 : toWeakSpace ℝ (X ⧸ Y) '' (q '' K) ⊆
          toWeakSpace ℝ (X ⧸ Y) '' (W : Set (X ⧸ Y)) :=
        hweak_dense.trans (closure_minimal (Set.image_mono hqE_sub_W) hW_weak_closed)
      intro z hz
      obtain ⟨z', hz'W, hEq⟩ := h1 ⟨z, hz, rfl⟩
      exact ((toWeakSpace ℝ (X ⧸ Y)).injective hEq) ▸ hz'W
    have hspanK_top : (Submodule.span ℝ (q '' K)).topologicalClosure = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Y z
      have hx : x ∈ (Submodule.span ℝ K).topologicalClosure := by rw [hK_dense]; trivial
      change q x ∈ closure (Submodule.span ℝ (q.toLinearMap '' K) : Set (X ⧸ Y))
      rw [← Submodule.map_span q.toLinearMap K]
      exact image_closure_subset_closure_image q.continuous ⟨x, hx, rfl⟩
    have hW_top : W = ⊤ := by
      rw [eq_top_iff, ← hspanK_top]
      exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hqK_sub_W)
        (Submodule.isClosed_topologicalClosure _)
    intro z
    have hzW : z ∈ closure (Submodule.span ℝ (q '' E) : Set (X ⧸ Y)) := by
      change z ∈ (W : Set (X ⧸ Y))
      rw [hW_top]; trivial
    exact closure_minimal (span_le_closure_image_ratSpan q E) isClosed_closure hzW
  have hsep : SeparableSpace (X ⧸ Y) :=
    ⟨⟨q '' ratSpan E, (ratSpan_countable hE_count).image q, hdense_ratSpan⟩⟩
  -- Step C: Transfinite induction preserving `szlenkIter`.
  have hIter : ∀ (β : Ordinal.{u}), β ≤ α →
      ∀ (f : StrongDual ℝ X) (hf : f ∈ D),
        StrongDual.toWeakDual f ∈
            NormedSpace.szlenkIter ℝ ε (NormedSpace.weakStarClosedUnitBall ℝ X) β →
          StrongDual.toWeakDual (liftD f hf) ∈
            NormedSpace.szlenkIter ℝ ε (NormedSpace.weakStarClosedUnitBall ℝ (X ⧸ Y)) β := by
    intro β
    refine Ordinal.limitRecOn β ?_ ?_ ?_
    · intro _ f hf hf0
      rw [NormedSpace.szlenkIter_zero, NormedSpace.mem_weakStarClosedUnitBall_iff] at hf0 ⊢
      simpa [liftD, norm_liftFunctionalOfKer] using hf0
    · intro γ ih hγsucc f hf hfg
      have hγlt : γ < α :=
        lt_of_lt_of_le (by rw [← Order.succ_eq_add_one]; exact Order.lt_succ γ) hγsucc
      rw [NormedSpace.szlenkIter_add_one, NormedSpace.mem_szlenkDeriv_iff] at hfg ⊢
      refine ⟨ih hγlt.le f hf hfg.1, fun U hU ↦ ?_⟩
      obtain ⟨SZ, r, hr_pos, hSZU⟩ := exists_finset_ball_subset_of_mem_nhds_weakDual hU
      -- Approximate each `z ∈ SZ` by `q v_z` with `v_z ∈ ratSpan E`.
      have happrox : ∀ z : X ⧸ Y, ∃ v ∈ ratSpan E, ‖z - q v‖ < r / 4 := by
        intro z
        obtain ⟨_, ⟨v, hv, rfl⟩, hdist⟩ :=
          Metric.mem_closure_iff.mp (hdense_ratSpan z) (r / 4) (by positivity)
        exact ⟨v, hv, by simpa [dist_eq_norm] using hdist⟩
      choose vz hvz_mem hvz_dist using happrox
      have hvz_iUnion : ∀ z : X ⧸ Y, ∃ kz : ℕ, vz z ∈ ratSpan (seq kz).E := fun z ↦
        Set.mem_iUnion.mp ((ratSpan_iUnion_of_mono hE_mono) ▸ hvz_mem z)
      choose kz hkz using hvz_iUnion
      obtain ⟨kf, hkf⟩ := Set.mem_iUnion.mp hf
      let k : ℕ := max kf (SZ.sup kz)
      have hfk : f ∈ (seq k).D := hD_mono (le_max_left kf _) hkf
      have hvz_k : ∀ z ∈ SZ, vz z ∈ ratSpan (seq (k + 1)).E := fun z hz ↦
        ratSpan_mono
          (hE_mono ((Finset.le_sup hz).trans ((le_max_right kf _).trans (Nat.le_succ k))))
          (hkz z)
      let F : Finset (ratSpan (seq (k + 1)).E) :=
        SZ.attach.image fun z ↦ ⟨vz z.1, hvz_k z.1 z.2⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by positivity : 0 < r / 2)
      have hf_succ : StrongDual.toWeakDual f ∈
          NormedSpace.szlenkIter ℝ ε (NormedSpace.weakStarClosedUnitBall ℝ X) (γ + 1) := by
        rw [NormedSpace.szlenkIter_add_one, NormedSpace.mem_szlenkDeriv_iff]
        exact hfg
      obtain ⟨u, huD, v, hvD, huIter, hvIter, huClose, hvClose, huv⟩ :=
        (hstep (seq k)).2.2.2 ⟨f, hfk⟩ ⟨γ, hγlt⟩ F m hf_succ
      have huD' : u ∈ D := Set.mem_iUnion.mpr ⟨k + 1, huD⟩
      have hvD' : v ∈ D := Set.mem_iUnion.mpr ⟨k + 1, hvD⟩
      have hf_norm : ‖liftD f hf‖ ≤ 1 := by
        have hfb : StrongDual.toWeakDual f ∈ NormedSpace.weakStarClosedUnitBall ℝ X := by
          have := NormedSpace.szlenkIter_antitone_ord (zero_le (a := γ)) hfg.1
          rwa [NormedSpace.szlenkIter_zero] at this
        rw [NormedSpace.mem_weakStarClosedUnitBall_iff] at hfb
        simpa [liftD, norm_liftFunctionalOfKer] using hfb
      have hmemU : ∀ (w : StrongDual ℝ X) (hwD : w ∈ D),
          StrongDual.toWeakDual w ∈
              NormedSpace.szlenkIter ℝ ε (NormedSpace.weakStarClosedUnitBall ℝ X) γ →
          (∀ x ∈ F, |w x.1 - f x.1| < 1 / ((m : ℝ) + 1)) →
          StrongDual.toWeakDual (liftD w hwD) ∈ U := by
        intro w hwD hwIter hwClose
        apply hSZU
        intro z hzSZ
        have hw_norm : ‖liftD w hwD‖ ≤ 1 := by
          have hwb : StrongDual.toWeakDual w ∈ NormedSpace.weakStarClosedUnitBall ℝ X := by
            have := NormedSpace.szlenkIter_antitone_ord (zero_le (a := γ)) hwIter
            rwa [NormedSpace.szlenkIter_zero] at this
          rw [NormedSpace.mem_weakStarClosedUnitBall_iff] at hwb
          simpa [liftD, norm_liftFunctionalOfKer] using hwb
        have hsub_norm : ‖liftD w hwD - liftD f hf‖ ≤ 2 := by
          calc ‖liftD w hwD - liftD f hf‖
              ≤ ‖liftD w hwD‖ + ‖liftD f hf‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add hw_norm hf_norm
            _ = 2 := by norm_num
        have hmemF : (⟨vz z, hvz_k z hzSZ⟩ : ratSpan (seq (k + 1)).E) ∈ F :=
          Finset.mem_image.mpr ⟨⟨z, hzSZ⟩, Finset.mem_attach _ _, rfl⟩
        have h1 : |w (vz z) - f (vz z)| < 1 / ((m : ℝ) + 1) := hwClose _ hmemF
        have h2 : |w (vz z) - f (vz z)| < r / 2 := h1.trans hm
        have h3 : ‖(liftD w hwD - liftD f hf) (z - q (vz z))‖ ≤ 2 * (r / 4) := by
          calc ‖(liftD w hwD - liftD f hf) (z - q (vz z))‖
              ≤ ‖liftD w hwD - liftD f hf‖ * ‖z - q (vz z)‖ :=
                (liftD w hwD - liftD f hf).le_opNorm _
            _ ≤ 2 * (r / 4) :=
                mul_le_mul hsub_norm (hvz_dist z).le (norm_nonneg _) (by positivity)
        have hsplit : liftD w hwD z - liftD f hf z =
            (liftD w hwD - liftD f hf) (z - q (vz z)) + (w (vz z) - f (vz z)) := by
          simp [liftD, q, quotientMkCLM_apply, liftFunctionalOfKer_mk]
          ring
        change |liftD w hwD z - liftD f hf z| < r
        rw [hsplit]
        calc |(liftD w hwD - liftD f hf) (z - q (vz z)) + (w (vz z) - f (vz z))|
            ≤ |(liftD w hwD - liftD f hf) (z - q (vz z))| + |w (vz z) - f (vz z)| := abs_add_le _ _
          _ < 2 * (r / 4) + r / 2 := add_lt_add_of_le_of_lt h3 h2
          _ = r := by ring
      refine ⟨StrongDual.toWeakDual (liftD u huD'),
        ⟨hmemU u huD' huIter huClose, ih hγlt.le u huD' huIter⟩,
        StrongDual.toWeakDual (liftD v hvD'),
        ⟨hmemU v hvD' hvIter hvClose, ih hγlt.le v hvD' hvIter⟩, ?_⟩
      simpa [liftD, norm_sub_liftFunctionalOfKer] using huv
    · intro β hβlim ih hβα f hf hfβ
      rw [NormedSpace.szlenkIter_limit _ _ _ hβlim] at hfβ ⊢
      rw [Set.mem_iInter] at hfβ ⊢
      intro γ
      exact ih γ.1 γ.2 (γ.2.le.trans hβα) f hf (hfβ γ)
  refine ⟨Y, hY_closed, hsep, ?_⟩
  rw [NormedSpace.lt_szlenkIndex_iff]
  refine ⟨ε, hε, StrongDual.toWeakDual (liftD x0Star hx0_mem_D), ?_⟩
  exact hIter α le_rfl x0Star hx0_mem_D (by simpa [x0Star] using hx0)

end WcgTheorem

section QuotientUncondStructure

private theorem weakStarUncondGame_quotient {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) [IsClosed (Y : Set X)] {n : ℕ} {C : ℝ} :
    ∀ (k : ℕ) (hk : k ≤ n) (acc : Fin (n - k) → StrongDual ℝ (X ⧸ Y)),
      WeakStarUncondGame (X := X) C k hk (fun i ↦ dualQuotientLift Y (acc i)) →
      WeakStarUncondGame (X := X ⧸ Y) C k hk acc
  | 0, h0, acc, hgame => by
    rw [weakStarUncondGame_zero, isUnconditionalTuple_iff] at hgame ⊢
    intro a ε hε
    have h := hgame a ε hε
    have hlhs : ‖∑ i : Fin n, (ε i * a i) • acc ⟨i.1, by omega⟩‖ =
        ‖∑ i : Fin n, (ε i * a i) • dualQuotientLift Y (acc ⟨i.1, by omega⟩)‖ := by
      rw [← (dualQuotientLift Y).norm_map, map_sum]
      simp_rw [map_smul]
    have hrhs : ‖∑ i : Fin n, a i • acc ⟨i.1, by omega⟩‖ =
        ‖∑ i : Fin n, a i • dualQuotientLift Y (acc ⟨i.1, by omega⟩)‖ := by
      rw [← (dualQuotientLift Y).norm_map, map_sum]
      simp_rw [map_smul]
    rwa [hlhs, hrhs]
  | k + 1, hk, acc, hgame => by
    rw [weakStarUncondGame_succ] at hgame ⊢
    obtain ⟨Z, hZ, hcont⟩ := hgame
    let J := dualQuotientLift Y
    let Z' : Submodule ℝ (StrongDual ℝ (X ⧸ Y)) := Z.comap J.toLinearMap
    refine ⟨Z', ?_, ?_⟩
    · rw [AsymptoticConvexity.mem_weakStarCofSubspaces_iff] at hZ ⊢
      refine ⟨?_, ?_⟩
      · let Jw : WeakDual ℝ (X ⧸ Y) → WeakDual ℝ X :=
          fun w ↦ StrongDual.toWeakDual (J (WeakDual.toStrongDual w))
        have hJw_cont : Continuous Jw := by
          refine WeakDual.continuous_of_continuous_eval fun x ↦ ?_
          have heval : (fun w : WeakDual ℝ (X ⧸ Y) ↦ Jw w x) =
              fun w ↦ w (Submodule.Quotient.mk x) := by
            ext w
            exact dualQuotientLift_apply Y (WeakDual.toStrongDual w) x
          rw [heval]
          exact WeakDual.eval_continuous (𝕜 := ℝ) (Submodule.Quotient.mk x : X ⧸ Y)
        have hpre : StrongDual.toWeakDual '' (Z' : Set (StrongDual ℝ (X ⧸ Y))) =
            Jw ⁻¹' (StrongDual.toWeakDual '' (Z : Set (StrongDual ℝ X))) := by
          ext w
          constructor
          · rintro ⟨φ, hφ, rfl⟩
            exact ⟨J φ, hφ, by simp [Jw]⟩
          · rintro ⟨ψ, hψ, hEq⟩
            have hJeq : J (WeakDual.toStrongDual w) = ψ :=
              StrongDual.toWeakDual.injective hEq.symm
            refine ⟨WeakDual.toStrongDual w, ?_, by simp⟩
            change J (WeakDual.toStrongDual w) ∈ Z
            rwa [hJeq]
        rw [hpre]
        exact hZ.1.preimage hJw_cont
      · have : FiniteDimensional ℝ (StrongDual ℝ X ⧸ Z) := hZ.2
        let f : (StrongDual ℝ (X ⧸ Y) ⧸ Z') →ₗ[ℝ] (StrongDual ℝ X ⧸ Z) :=
          Submodule.liftQ Z' (Z.mkQ.comp J.toLinearMap) (fun φ hφ ↦ by
            simpa [Z', LinearMap.mem_ker, Submodule.mkQ_apply,
              Submodule.Quotient.mk_eq_zero] using hφ)
        have hf_inj : Function.Injective f := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro qz hqz
          obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective Z' qz
          have h0 : Submodule.Quotient.mk (J φ) = (0 : StrongDual ℝ X ⧸ Z) := by
            simpa [f] using hqz
          rw [Submodule.Quotient.mk_eq_zero] at h0 ⊢
          exact h0
        exact FiniteDimensional.of_injective f hf_inj
    · intro xStar hxStar
      have hJx_mem : J xStar.1 ∈ Z := xStar.2
      have hJx_norm : ‖J xStar.1‖ = 1 := by simpa [J] using hxStar
      have hnext := hcont ⟨J xStar.1, hJx_mem⟩ hJx_norm
      apply weakStarUncondGame_quotient Y k (by omega)
      convert hnext using 1
      funext i
      dsimp only [Function.comp_apply]
      by_cases hi : i.1 < n - (k + 1)
      · simp [Fin.snoc, hi]
      · have heq : Fin.cast (by omega : n - k = n - (k + 1) + 1) i = Fin.last (n - (k + 1)) := by
          ext; dsimp; omega
        simp [heq, Fin.snoc_last, J]

/-- If `X^*` has a `C`-weak$^*$ unconditional asymptotic structure, then `(X ⧸ Y)^*` also has a
`C`-weak$^*$ unconditional asymptotic structure for every closed subspace `Y ⊆ X`. -/
theorem hasWeakStarUncondAsymptoticStructureWith_quotient {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (Y : Submodule ℝ X) [IsClosed (Y : Set X)] {C : ℝ}
    (h : HasWeakStarUncondAsymptoticStructureWith X C) :
    HasWeakStarUncondAsymptoticStructureWith (X ⧸ Y) C := by
  rw [hasWeakStarUncondAsymptoticStructureWith_iff] at h ⊢
  refine ⟨h.1, fun n hn ↦ ?_⟩
  apply weakStarUncondGame_quotient Y n (le_refl n)
  convert h.2 n hn using 1
  funext i
  exact Fin.elim0 (Fin.cast (by omega) i)

/-- Inheritance of weak$^*$ unconditional asymptotic structure by quotients modulo closed
subspaces. -/
theorem hasWeakStarUncondAsymptoticStructure_quotient {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (Y : Submodule ℝ X) [IsClosed (Y : Set X)]
    (h : HasWeakStarUncondAsymptoticStructure X) :
    HasWeakStarUncondAsymptoticStructure (X ⧸ Y) := by
  rw [hasWeakStarUncondAsymptoticStructure_iff] at h ⊢
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hasWeakStarUncondAsymptoticStructureWith_quotient Y hC⟩

end QuotientUncondStructure

section ReflexiveDualTransport

/-- If `X` is reflexive (surjective canonical embedding into its bidual), then its strong dual
`StrongDual ℝ X` is also reflexive. -/
theorem surjective_inclusionInDoubleDual_strongDual {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ X)) := by
  intro Φ
  refine ⟨Φ.comp (NormedSpace.inclusionInDoubleDual ℝ X), ?_⟩
  ext ψ
  obtain ⟨x, rfl⟩ := hRefl ψ
  rfl

private theorem weakStarUncondGame_strongDual_of_reflexive {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X]
    (e : X ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X))
    (he : ∀ (x : X) (f : StrongDual ℝ X), e x f = f x)
    {n : ℕ} {C : ℝ} :
    ∀ (k : ℕ) (hk : k ≤ n) (acc : Fin (n - k) → X),
      WeakUncondGame (X := X) C k hk acc →
      WeakStarUncondGame (X := StrongDual ℝ X) C k hk (fun i ↦ e (acc i))
  | 0, h0, acc, hgame => by
    rw [weakUncondGame_zero, isUnconditionalTuple_iff] at hgame
    rw [weakStarUncondGame_zero, isUnconditionalTuple_iff]
    intro a ε hε
    have h := hgame a ε hε
    have hlhs : ‖∑ i : Fin n, (ε i * a i) • e (acc ⟨i.1, by omega⟩)‖ =
        ‖∑ i : Fin n, (ε i * a i) • acc ⟨i.1, by omega⟩‖ := by
      rw [← e.norm_map, map_sum]
      simp_rw [map_smul]
    have hrhs : ‖∑ i : Fin n, a i • e (acc ⟨i.1, by omega⟩)‖ =
        ‖∑ i : Fin n, a i • acc ⟨i.1, by omega⟩‖ := by
      rw [← e.norm_map, map_sum]
      simp_rw [map_smul]
    rwa [hlhs, hrhs]
  | k + 1, hk, acc, hgame => by
    rw [weakUncondGame_succ] at hgame
    rw [weakStarUncondGame_succ]
    obtain ⟨Y, hY, hcont⟩ := hgame
    let Z : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)) := Y.map e.toLinearMap
    refine ⟨Z, ?_, ?_⟩
    · rw [AsymptoticConvexity.mem_cofSubspaces_iff] at hY
      rw [AsymptoticConvexity.mem_weakStarCofSubspaces_iff]
      refine ⟨?_, ?_⟩
      · let ψ : WeakDual ℝ (StrongDual ℝ X) → WeakSpace ℝ X :=
          fun w ↦ toWeakSpace ℝ X (e.symm (WeakDual.toStrongDual w))
        have hψ_cont : Continuous ψ := by
          refine WeakBilin.continuous_of_continuous_eval _ fun f ↦ ?_
          have hfeval : (fun w : WeakDual ℝ (StrongDual ℝ X) ↦
              (topDualPairing ℝ X).flip (ψ w) f) = fun w ↦ w f := by
            ext w
            change f (e.symm (WeakDual.toStrongDual w)) = w f
            have h1 := he (e.symm (WeakDual.toStrongDual w)) f
            rw [e.apply_symm_apply] at h1
            exact h1.symm
          rw [hfeval]
          exact WeakDual.eval_continuous (𝕜 := ℝ) f
        have hpre : StrongDual.toWeakDual '' (Z : Set (StrongDual ℝ (StrongDual ℝ X))) =
            ψ ⁻¹' (toWeakSpace ℝ X '' (Y : Set X)) := by
          ext w
          constructor
          · rintro ⟨u, ⟨y, hy, rfl⟩, rfl⟩
            refine ⟨y, hy, ?_⟩
            simp [ψ]
          · rintro ⟨y, hy, hEq⟩
            have hy_eq : e.symm (WeakDual.toStrongDual w) = y :=
              (toWeakSpace ℝ X).injective hEq.symm
            refine ⟨WeakDual.toStrongDual w, ⟨y, hy, ?_⟩, by simp⟩
            rw [← hy_eq]
            exact e.apply_symm_apply (WeakDual.toStrongDual w)
        rw [hpre]
        exact (isClosed_toWeakSpace_submodule Y hY.1).preimage hψ_cont
      · have : FiniteDimensional ℝ (X ⧸ Y) := hY.2
        let eqv : (X ⧸ Y) ≃ₗ[ℝ] (StrongDual ℝ (StrongDual ℝ X) ⧸ Z) :=
          Submodule.Quotient.equiv Y Z e.toLinearEquiv rfl
        exact LinearEquiv.finiteDimensional eqv
    · intro xStar hxStar
      obtain ⟨y, hy, hyEq⟩ := xStar.2
      have hyEq' : e y = xStar.1 := hyEq
      have hynorm : ‖y‖ = 1 := by
        rw [← e.norm_map, hyEq']
        exact hxStar
      have hnext := hcont ⟨y, hy⟩ hynorm
      have hrec := weakStarUncondGame_strongDual_of_reflexive e he k (by omega) _ hnext
      convert hrec using 1
      funext i
      dsimp only [Function.comp_apply]
      by_cases hi : i.1 < n - (k + 1)
      · simp [Fin.snoc, hi]
      · have heq : Fin.cast (by omega : n - k = n - (k + 1) + 1) i = Fin.last (n - (k + 1)) := by
          ext; dsimp; omega
        simp [heq, Fin.snoc_last, hyEq']

/-- If `X` is reflexive and has a `C`-unconditional asymptotic structure, then `StrongDual ℝ X`
has a `C`-weak$^*$ unconditional asymptotic structure. -/
theorem hasWeakStarUncondAsymptoticStructureWith_strongDual_of_reflexive {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) {C : ℝ}
    (h : HasWeakUncondAsymptoticStructureWith X C) :
    HasWeakStarUncondAsymptoticStructureWith (StrongDual ℝ X) C := by
  rw [hasWeakUncondAsymptoticStructureWith_iff] at h
  rw [hasWeakStarUncondAsymptoticStructureWith_iff]
  let e : X ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ) hRefl
  have he : ∀ (x : X) (f : StrongDual ℝ X), e x f = f x := fun _ _ ↦ rfl
  refine ⟨h.1, fun n hn ↦ ?_⟩
  have hgame := weakStarUncondGame_strongDual_of_reflexive e he n (le_refl n) _ (h.2 n hn)
  convert hgame using 1
  funext i
  exact Fin.elim0 (Fin.cast (by omega) i)

/-- If `X` is reflexive and has an unconditional asymptotic structure, then `StrongDual ℝ X` has
a weak$^*$ unconditional asymptotic structure. -/
theorem hasWeakStarUncondAsymptoticStructure_strongDual_of_reflexive {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (h : HasWeakUncondAsymptoticStructure X) :
    HasWeakStarUncondAsymptoticStructure (StrongDual ℝ X) := by
  rw [hasWeakUncondAsymptoticStructure_iff] at h
  rw [hasWeakStarUncondAsymptoticStructure_iff]
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hasWeakStarUncondAsymptoticStructureWith_strongDual_of_reflexive hRefl hC⟩

end ReflexiveDualTransport

end Papers.arxiv_2104_10494

end
