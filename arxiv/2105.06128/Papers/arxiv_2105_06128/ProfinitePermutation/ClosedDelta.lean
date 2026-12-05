module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Ardakov, Peter Schneider, "The
   Bernstein center in natural characteristic", arXiv:2105.06128,
   https://arxiv.org/abs/2105.06128. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Topology.Instances.ZMod
public import Papers.arxiv_2105_06128.ProfinitePermutation.OrbitInvariants
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic

import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Set.Card

/-!
# Closed Finite-Orbit Loci and Counterexamples

Isomorphism `R[[Δ_Γ(Y)]]^Γ ≃L[R] R[[Y]]^Γ` when `Δ_Γ(Y)` is closed, the trivial-action
reduction, the unweighted-quotient counterexample on `OnePoint (ℕ × ZMod p)`, and the `ℤ_[p]`
example where `Δ_Γ(Y)` is open and not closed, proved in Lean with standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2105_06128

open Topology Filter Set
open scoped Pointwise

/-! ### Closed `Δ_Γ(Y)` isomorphism and unweighted counterexample (`cor:OrbitSumsGen`) -/

section ClosedDelta

theorem compactSpace_finiteOrbitSet {Γ Y : Type*} [Group Γ] [TopologicalSpace Y] [CompactSpace Y]
    [MulAction Γ Y] (hclosed : IsClosed (finiteOrbitPoints Γ Y)) :
    CompactSpace (finiteOrbitSet Γ Y) := isCompact_iff_compactSpace.mp hclosed.isCompact

/-- Topological `R`-linear isomorphism `OrbitPermLimit R Γ Δ_Γ(Y) ≃L[R] R[[Δ_Γ(Y)]]^Γ`. -/
noncomputable def orbitLimitEquivInvariantsOfIsClosed (R Γ Y : Type*) [Ring R] [Group Γ]
    [TopologicalSpace Y] [MulAction Γ Y] :
    OrbitPermLimit R Γ (finiteOrbitSet Γ Y) ≃L[R] PermModuleInvariants R Γ (finiteOrbitSet Γ Y) :=
  invariantsLimitEquiv R Γ (finiteOrbitSet Γ Y)

/-- Continuous `R`-linear pushforward `R[[Δ_Γ(Y)]]^Γ →L[R] R[[Y]]^Γ`. -/
noncomputable def permModuleInvariantsRestriction (R Γ Y : Type*) [Ring R] [Group Γ]
    [TopologicalSpace Y] [MulAction Γ Y] :
    PermModuleInvariants R Γ (finiteOrbitSet Γ Y) →L[R] PermModuleInvariants R Γ Y where
  toFun x := ⟨permModuleMap Subtype.val continuous_subtype_val SubMulAction.val_smul x.1, fun g ↦ by
    rw [← permModuleMap_smul, x.2 g]⟩
  map_add' x₁ x₂ := Subtype.ext (map_add _ x₁.1 x₂.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)
  cont := Continuous.subtype_mk
    ((continuous_permModuleMap Subtype.val continuous_subtype_val SubMulAction.val_smul).comp
      continuous_subtype_val) _

/-- Closed embedding and surjectivity of the restriction map when `Δ_Γ(Y)` is closed. -/
theorem permModuleInvariantsEquivOfIsClosed_aux {p : ℕ} [Fact p.Prime] {R Γ Y : Type*}
    [Ring R] [CharP R p] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (hpro : TauCeti.IsProP p Γ) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y]
    (hclosed : IsClosed (finiteOrbitPoints Γ Y)) :
    IsClosedEmbedding (permModuleInvariantsRestriction R Γ Y) ∧
      Function.Surjective (permModuleInvariantsRestriction R Γ Y) := by
  have : CompactSpace (finiteOrbitSet Γ Y) := compactSpace_finiteOrbitSet hclosed
  have hval_emb : IsClosedEmbedding (Subtype.val : finiteOrbitSet Γ Y → Y) :=
    ⟨⟨IsInducing.subtypeVal, Subtype.val_injective⟩, by rw [Subtype.range_coe]; exact hclosed⟩
  have hemb_map := isClosedEmbedding_permModuleMap (R := R) (Γ := Γ) hval_emb SubMulAction.val_smul
  have hemb : IsClosedEmbedding (permModuleInvariantsRestriction R Γ Y) := by
    have hsub_emb : IsClosedEmbedding (Subtype.val :
        PermModuleInvariants R Γ (finiteOrbitSet Γ Y) → PermModule R Γ (finiteOrbitSet Γ Y)) :=
      ⟨⟨IsInducing.subtypeVal, Subtype.val_injective⟩, by
        rw [Subtype.range_coe]
        exact isClosed_permModuleInvariants (R := R) (Γ := Γ) (Y := finiteOrbitSet Γ Y)⟩
    have hcomp : IsClosedEmbedding (Subtype.val ∘ permModuleInvariantsRestriction R Γ Y) := by
      have : Subtype.val ∘ permModuleInvariantsRestriction R Γ Y =
          (permModuleMap Subtype.val continuous_subtype_val SubMulAction.val_smul) ∘
            Subtype.val := rfl
      rw [this]; exact hemb_map.comp hsub_emb
    refine ⟨⟨IsInducing.of_comp (permModuleInvariantsRestriction R Γ Y).continuous
      continuous_subtype_val hcomp.isInducing, hcomp.injective.of_comp⟩, ?_⟩
    have hpre : Set.range (permModuleInvariantsRestriction R Γ Y) =
        Subtype.val ⁻¹' Set.range (Subtype.val ∘ permModuleInvariantsRestriction R Γ Y) := by
      ext x; simp
    rw [hpre]; exact hcomp.isClosed_range.preimage continuous_subtype_val
  refine ⟨hemb, ?_⟩
  have hsub : Set.range (orbitSumMap R Γ Y) ⊆
      Set.range (permModuleInvariantsRestriction R Γ Y) := by
    rintro _ ⟨l, rfl⟩
    let φ : OrbitQuotient Γ (finiteOrbitSet Γ Y) →
        OrbitQuotient Γ (finiteOrbitSet Γ (finiteOrbitSet Γ Y)) :=
      Quotient.map' (fun y : finiteOrbitSet Γ Y ↦
        (⟨y, (y.2.preimage Subtype.val_injective.injOn).subset fun _ ⟨g, hg⟩ ↦
          ⟨g, congrArg Subtype.val hg⟩⟩ :
          finiteOrbitSet Γ (finiteOrbitSet Γ Y)))
        fun _ _ h ↦ by
          obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
          exact MulAction.orbitRel_apply.mpr ⟨g, rfl⟩
    refine ⟨orbitSumMap R Γ (finiteOrbitSet Γ Y) (Finsupp.mapDomain φ l), Subtype.ext ?_⟩
    classical
    let v₁ (o : OrbitQuotient Γ (finiteOrbitSet Γ Y)) : PermModule R Γ Y :=
      (orbitSumMap R Γ Y (Finsupp.single o 1)).1
    let v₂ (o : OrbitQuotient Γ (finiteOrbitSet Γ Y)) : PermModule R Γ Y :=
      (permModuleInvariantsRestriction R Γ Y (orbitSumMap R Γ (finiteOrbitSet Γ Y)
        (Finsupp.single (φ o) 1))).1
    have hv : ∀ o, v₁ o = v₂ o := fun o ↦ by
      obtain ⟨y, rfl⟩ := Quotient.mk_surjective o
      refine DiscreteProjLimit.ext fun Q ↦ ?_
      have hv₂ : (v₂ ⟦y⟧).proj Q =
        Finsupp.mapDomain (Q.comapProj Subtype.val continuous_subtype_val SubMulAction.val_smul)
          ((orbitSumMap R Γ (finiteOrbitSet Γ Y) (Finsupp.single (φ ⟦y⟧) 1)).1.proj
            (Q.comap Subtype.val continuous_subtype_val SubMulAction.val_smul)) := rfl
      change (orbitSumMap R Γ Y (Finsupp.single ⟦y⟧ 1)).1.proj Q = (v₂ ⟦y⟧).proj Q
      rw [hv₂, proj_orbitSumMap, proj_orbitSumMap, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, one_smul, ← Finsupp.mapDomain_comp]
      have hdom : Q.comapProj Subtype.val continuous_subtype_val SubMulAction.val_smul ∘
          (fun z : finiteOrbitSet Γ (finiteOrbitSet Γ Y) ↦
            (Q.comap Subtype.val continuous_subtype_val SubMulAction.val_smul).proj z.1) =
          (fun z : finiteOrbitSet Γ (finiteOrbitSet Γ Y) ↦ Q.proj z.1.1) :=
        funext fun z ↦ Q.comapProj_proj Subtype.val continuous_subtype_val SubMulAction.val_smul z.1
      rw [hdom]
      have hcomp_val : (fun z : finiteOrbitSet Γ (finiteOrbitSet Γ Y) ↦ Q.proj z.1.1) =
          (fun y : finiteOrbitSet Γ Y ↦ Q.proj y.1) ∘ Subtype.val := rfl
      rw [hcomp_val, Finsupp.mapDomain_comp]
      have horb : Finsupp.mapDomain Subtype.val
          (orbitElementSum (R := R) (φ ⟦y⟧) (finiteOrbitSet_orbit_finite _)) =
          orbitElementSum (R := R) ⟦y⟧ (finiteOrbitSet_orbit_finite _) := by
        ext z
        let z' : finiteOrbitSet Γ (finiteOrbitSet Γ Y) :=
          ⟨z, (z.2.preimage Subtype.val_injective.injOn).subset fun _ ⟨g, hg⟩ ↦
            ⟨g, congrArg Subtype.val hg⟩⟩
        change (Finsupp.mapDomain Subtype.val
            (orbitElementSum (R := R) (φ ⟦y⟧) (finiteOrbitSet_orbit_finite _))) z'.1 = _
        rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
        by_cases hz : z ∈ MulAction.orbitRel.Quotient.orbit
            (⟦y⟧ : OrbitQuotient Γ (finiteOrbitSet Γ Y))
        · have hz' : z' ∈ MulAction.orbitRel.Quotient.orbit (φ ⟦y⟧) := by
            rw [MulAction.orbitRel.Quotient.mem_orbit] at hz ⊢; rw [← hz]; rfl
          rw [orbitElementSum_apply, orbitElementSum_apply,
            ite_eq_left_iff.mpr fun h ↦ (h hz').elim,
            ite_eq_left_iff.mpr fun h ↦ (h hz).elim]
        · have hz' : z' ∉ MulAction.orbitRel.Quotient.orbit (φ ⟦y⟧) :=
            fun hmem ↦ hz <| by
              rw [MulAction.orbitRel.Quotient.mem_orbit] at hmem ⊢
              obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
                (MulAction.orbitRel_apply.mp (Quotient.exact hmem))
              exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, congrArg Subtype.val hg⟩)
          rw [orbitElementSum_apply, orbitElementSum_apply,
            ite_eq_right_iff.mpr fun h ↦ (hz' h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hz h).elim]
      congr 1; exact horb.symm
    have hl_sum : (orbitSumMap R Γ Y l).1 = l.sum (fun o r ↦ r • v₁ o) :=
      orbitSumMap_val_eq_sum R Γ Y l
    have hr_sum : (permModuleInvariantsRestriction R Γ Y
        (orbitSumMap R Γ (finiteOrbitSet Γ Y) (Finsupp.mapDomain φ l))).1 =
        l.sum (fun o r ↦ r • v₂ o) := by
      let T : (OrbitQuotient Γ (finiteOrbitSet Γ (finiteOrbitSet Γ Y)) →₀ R) →ₗ[R]
          PermModule R Γ Y :=
        (Submodule.subtype _).comp
          ((permModuleInvariantsRestriction R Γ Y).toLinearMap.comp
            (orbitSumMap R Γ (finiteOrbitSet Γ Y)))
      change T (Finsupp.mapDomain φ l) = l.sum (fun o r ↦ r • T (Finsupp.single (φ o) 1))
      have hl_fin : l = ∑ o ∈ l.support, l o • Finsupp.single o (1 : R) := by
        conv_lhs => rw [← Finsupp.sum_single l, Finsupp.sum]
        refine Finset.sum_congr rfl fun o _ ↦ ?_; simp
      conv_lhs => rw [hl_fin, Finsupp.mapDomain_finsetSum]
      simp only [Finsupp.mapDomain_smul, Finsupp.mapDomain_single, map_sum, map_smul, Finsupp.sum]
    rw [hl_sum, hr_sum]
    simp only [Finsupp.sum]; refine Finset.sum_congr rfl fun o _ ↦ by rw [hv o]
  have hdense : DenseRange (permModuleInvariantsRestriction R Γ Y) :=
    (denseRange_orbitSumMap hpro).mono hsub
  rw [← Set.range_eq_univ, ← hemb.isClosed_range.closure_eq, hdense.closure_range]

/-- When `Δ_Γ(Y)` is closed in `Y` and `Γ` is pro-`p` with `CharP R p`,
`R[[Δ_Γ(Y)]]^Γ ≃L[R] R[[Y]]^Γ`. -/
noncomputable def permModuleInvariantsEquivOfIsClosed {p : ℕ} [Fact p.Prime] (R Γ Y : Type*)
    [Ring R] [CharP R p] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (hpro : TauCeti.IsProP p Γ) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y]
    (hclosed : IsClosed (finiteOrbitPoints Γ Y)) :
    PermModuleInvariants R Γ (finiteOrbitSet Γ Y) ≃L[R] PermModuleInvariants R Γ Y :=
  let h := permModuleInvariantsEquivOfIsClosed_aux (R := R) hpro hclosed
  let e := LinearEquiv.ofBijective (permModuleInvariantsRestriction R Γ Y).toLinearMap
    ⟨h.1.injective, h.2⟩
  { __ := e
    continuous_toFun := (permModuleInvariantsRestriction R Γ Y).continuous
    continuous_invFun :=
      h.1.toIsEmbedding.continuous_iff.mpr (by
        have hcomp : permModuleInvariantsRestriction R Γ Y ∘ e.symm = id :=
          funext fun x ↦ e.apply_symm_apply x
        change Continuous (permModuleInvariantsRestriction R Γ Y ∘ e.symm)
        rw [hcomp]; exact continuous_id) }

section
universe uP

/-- When `Γ` acts trivially on `X`, `R[[X]]^Γ ≃L[R] R[[X]]`. -/
noncomputable def permModuleTrivialEquiv (R Γ X : Type*) [Ring R] [Group Γ] [TopologicalSpace X]
    [MulAction Γ X] (htriv : ∀ (g : Γ) (x : X), g • x = x) :
    PermModuleInvariants R Γ X ≃L[R] PermModule R PUnit.{uP + 1} X := by
  let toPart (Q : StableOpenPartition Γ X) : StableOpenPartition PUnit.{uP + 1} X :=
    ⟨Q.toOpenPartition, fun _ s hs ↦ ((Set.image_id s).symm ▸ hs : id '' s ∈ Q.toOpenPartition)⟩
  let ofPart (Q : StableOpenPartition PUnit.{uP + 1} X) : StableOpenPartition Γ X :=
    ⟨Q.toOpenPartition, fun g s hs ↦ by
      have hg : g • s = s := by ext x; simp [Set.mem_smul_set_iff_inv_smul_mem, htriv]
      rwa [hg]⟩
  let toFun : PermModuleInvariants R Γ X →ₗ[R] PermModule R PUnit.{uP + 1} X :=
    { toFun := fun x ↦ ⟨fun P ↦ x.1.proj (ofPart P), fun P Q h ↦
        x.1.compat (show ofPart P ≤ ofPart Q from h)⟩
      map_add' := fun _ _ ↦ DiscreteProjLimit.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ DiscreteProjLimit.ext fun _ ↦ rfl }
  let invFun : PermModule R PUnit.{uP + 1} X →ₗ[R] PermModuleInvariants R Γ X :=
    { toFun := fun y ↦ ⟨⟨fun Q ↦ y.proj (toPart Q), fun P Q h ↦
        y.compat (show toPart P ≤ toPart Q from h)⟩,
        fun g ↦ DiscreteProjLimit.ext fun Q ↦ by
          rw [PermModule.proj_groupSMul]
          have hid : (fun q : Q ↦ g • q) = id := funext fun q ↦ Subtype.ext <| by
            ext x; simp [Set.mem_smul_set_iff_inv_smul_mem, htriv]
          change Finsupp.mapDomain (fun q : Q ↦ g • q) (y.proj (toPart Q)) = y.proj (toPart Q)
          rw [hid, Finsupp.mapDomain_id]⟩
      map_add' := fun _ _ ↦ Subtype.ext (DiscreteProjLimit.ext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (DiscreteProjLimit.ext fun _ ↦ rfl) }
  let e : PermModuleInvariants R Γ X ≃ₗ[R] PermModule R PUnit.{uP + 1} X :=
    { __ := toFun
      invFun := invFun
      left_inv := fun x ↦ Subtype.ext (DiscreteProjLimit.ext fun _ ↦ rfl)
      right_inv := fun y ↦ DiscreteProjLimit.ext fun _ ↦ rfl }
  refine { __ := e, continuous_toFun := ?_, continuous_invFun := ?_ }
  · refine DiscreteProjLimit.continuous_iff.mpr fun P ↦
      (DiscreteProjLimit.isLocallyConstant_proj (R := R)
        (D := fun Q : StableOpenPartition Γ X ↦ (Q : Type _)) (ofPart P)).comp_continuous
        continuous_subtype_val
  · refine Continuous.subtype_mk (DiscreteProjLimit.continuous_iff.mpr fun Q ↦ ?_) _
    rw [IsLocallyConstant.iff_exists_open]; intro y
    refine ⟨DiscreteProjLimit.proj (toPart Q) ⁻¹' {y.proj (toPart Q)},
      (DiscreteProjLimit.isLocallyConstant_proj (R := R)
        (D := fun P : StableOpenPartition PUnit.{uP + 1} X ↦ (P : Type _))
          (toPart Q)).isOpen_fiber _,
      rfl, fun z hz ↦ ?_⟩
    change z.proj (toPart Q) = y.proj (toPart Q)
    exact hz

end

/-- One-point compactification of `ℕ × ZMod p` with coordinatewise translation by
`Multiplicative (ZMod p)`. -/
structure CounterexampleY (p : ℕ) where
  /-- Underlying point in `OnePoint (ℕ × ZMod p)`. -/
  toOnePoint : OnePoint (ℕ × ZMod p)

namespace CounterexampleY
variable {p : ℕ}
instance : TopologicalSpace (CounterexampleY p) :=
  TopologicalSpace.induced toOnePoint inferInstance
theorem isInducing_toOnePoint : IsInducing (toOnePoint (p := p)) := ⟨rfl⟩
/-- Canonical homeomorphism `CounterexampleY p ≃ₜ OnePoint (ℕ × ZMod p)`. -/
def equivOnePoint : CounterexampleY p ≃ₜ OnePoint (ℕ × ZMod p) :=
  { toFun := toOnePoint, invFun := mk, left_inv := fun ⟨_⟩ ↦ rfl, right_inv := fun _ ↦ rfl,
    continuous_toFun := continuous_induced_dom,
    continuous_invFun := isInducing_toOnePoint.continuous_iff.mpr continuous_id }
instance : CompactSpace (CounterexampleY p) := equivOnePoint.symm.compactSpace
instance [Fact p.Prime] : T2Space (CounterexampleY p) := by
  have : DiscreteTopology (ℕ × ZMod p) := inferInstance
  exact equivOnePoint.isEmbedding.t2Space
instance : TotallyDisconnectedSpace (CounterexampleY p) := by
  have : DiscreteTopology (ℕ × ZMod p) := inferInstance
  exact ⟨equivOnePoint.isEmbedding.isTotallyDisconnected
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
instance : MulAction (Multiplicative (ZMod p)) (CounterexampleY p) where
  smul g x := ⟨match x.toOnePoint with
    | none => none
    | some (n, a) => some (n, g.toAdd + a)⟩
  one_smul x := by
    rcases x with ⟨_ | ⟨n, a⟩⟩
    · rfl
    · change (⟨some (n, (1 : Multiplicative (ZMod p)).toAdd + a)⟩ : CounterexampleY p) = _
      simp
  mul_smul g₁ g₂ x := by
    rcases x with ⟨_ | ⟨n, a⟩⟩
    · rfl
    · change (⟨some (n, (g₁ * g₂).toAdd + a)⟩ : CounterexampleY p) =
        ⟨some (n, g₁.toAdd + (g₂.toAdd + a))⟩
      simp [add_assoc]
@[simp] theorem smul_some (g : Multiplicative (ZMod p)) (n : ℕ) (a : ZMod p) :
    g • (⟨OnePoint.some (n, a)⟩ : CounterexampleY p) = ⟨OnePoint.some (n, g.toAdd + a)⟩ := rfl
@[simp] theorem smul_infty (g : Multiplicative (ZMod p)) :
    g • (⟨OnePoint.infty⟩ : CounterexampleY p) = ⟨OnePoint.infty⟩ := rfl
instance : ContinuousSMul (Multiplicative (ZMod p)) (CounterexampleY p) where
  continuous_smul := by
    refine continuous_prod_of_discrete_left.mpr fun g ↦ ?_
    rw [isInducing_toOnePoint.continuous_iff]
    let f : OnePoint (ℕ × ZMod p) → OnePoint (ℕ × ZMod p) :=
      OnePoint.map (fun q : ℕ × ZMod p ↦ (q.1, g.toAdd + q.2))
    have hf : f ∘ toOnePoint = toOnePoint ∘ (fun y : CounterexampleY p ↦ g • y) := by
      ext ⟨_ | ⟨n, a⟩⟩ <;> rfl
    rw [← hf]
    have hcont : Continuous f := OnePoint.continuous_map continuous_of_discreteTopology
      ((Homeomorph.prodCongr (Homeomorph.refl ℕ)
        (Homeomorph.addLeft g.toAdd)).map_coclosedCompact.le)
    exact hcont.comp continuous_induced_dom
end CounterexampleY

theorem corOrbitSumsGen_unweighted_counterexample (p : ℕ) [Fact p.Prime] :
    let Γ := Multiplicative (ZMod p)
    let Y := CounterexampleY p
    TauCeti.IsProP p Γ ∧ CharP (ZMod p) p ∧ IsClosed (finiteOrbitPoints Γ Y) ∧
      ¬ ∃ j : PermModule (ZMod p) PUnit (OrbitQuotient Γ Y) → PermModuleInvariants (ZMod p) Γ Y,
        Continuous j ∧ ∀ (o : OrbitQuotient Γ (finiteOrbitSet Γ Y)),
          j (permModuleDiscreteMap (ZMod p) PUnit _
            (Finsupp.single (Quotient.map' Subtype.val (fun _ _ h ↦ MulAction.orbitRel_apply.mpr
              (by obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
                  exact ⟨g, congrArg Subtype.val hg⟩)) o) 1)) =
            orbitSumMap (ZMod p) Γ Y (Finsupp.single o 1) := by
  intro Γ Y
  have hpro : TauCeti.IsProP p Γ := by
    rw [TauCeti.isProP_iff_isPGroup, IsPGroup.iff_card]
    refine ⟨1, by simp [Γ, Nat.card_eq_fintype_card, ZMod.card p]⟩
  have hfin_all : ∀ y : Y, y ∈ finiteOrbitPoints Γ Y := fun y ↦ by
    rw [mem_finiteOrbitPoints]; exact Set.finite_range fun g : Γ ↦ g • y
  have hcl : IsClosed (finiteOrbitPoints Γ Y) := by
    have : finiteOrbitPoints Γ Y = Set.univ := Set.eq_univ_of_forall hfin_all
    rw [this]; exact isClosed_univ
  refine ⟨hpro, inferInstance, hcl, ?_⟩
  rintro ⟨j, hj_cont, hj_ext⟩
  let toFin : Y → finiteOrbitSet Γ Y := fun y ↦ ⟨y, hfin_all y⟩
  let x_n (n : ℕ) : PermModule (ZMod p) PUnit (OrbitQuotient Γ Y) :=
    permModuleDiscreteMap (ZMod p) PUnit _ (Finsupp.single ⟦⟨OnePoint.some (n, 0)⟩⟧ 1)
  let x_inf : PermModule (ZMod p) PUnit (OrbitQuotient Γ Y) :=
    permModuleDiscreteMap (ZMod p) PUnit _ (Finsupp.single ⟦⟨OnePoint.infty⟩⟧ 1)
  have htend_x : Tendsto x_n atTop (𝓝 x_inf) := by
    let _ : ∀ P : StableOpenPartition PUnit (OrbitQuotient Γ Y),
        TopologicalSpace (P →₀ ZMod p) := fun _ ↦ ⊥
    rw [DiscreteProjLimit.isInducing_toFun.tendsto_nhds_iff, tendsto_pi_nhds]
    intro P
    have hcont_p : Continuous (fun y : Y ↦ P.proj (Quotient.mk (MulAction.orbitRel Γ Y) y)) :=
      P.continuous_proj.comp continuous_quot_mk
    have hopen : IsOpen ((fun y : Y ↦ P.proj ⟦y⟧) ⁻¹' {P.proj ⟦⟨OnePoint.infty⟩⟧}) :=
      (isOpen_discrete _).preimage hcont_p
    have hopen1 : IsOpen (CounterexampleY.equivOnePoint ''
        ((fun y : Y ↦ P.proj ⟦y⟧) ⁻¹' {P.proj ⟦⟨OnePoint.infty⟩⟧})) :=
      CounterexampleY.equivOnePoint.isOpenMap _ hopen
    have hmem1 : (OnePoint.infty : OnePoint (ℕ × ZMod p)) ∈ CounterexampleY.equivOnePoint ''
        ((fun y : Y ↦ P.proj ⟦y⟧) ⁻¹' {P.proj ⟦⟨OnePoint.infty⟩⟧}) :=
      ⟨⟨OnePoint.infty⟩, rfl, rfl⟩
    have hnhds := hopen1.mem_nhds hmem1
    obtain ⟨K, ⟨_, hKcmp⟩, hKsub⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hnhds
    have hKfin : K.Finite := hKcmp.finite_of_discrete
    let N := (hKfin.toFinset.image Prod.fst).sup id + 1
    refine tendsto_nhds.mpr fun s _ hs ↦ eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hnK : (n, (0 : ZMod p)) ∉ K := fun hmemK ↦ by
      have hle : n ≤ (hKfin.toFinset.image Prod.fst).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (hKfin.mem_toFinset.mpr hmemK))
      omega
    obtain ⟨y, hy, hy_eq⟩ := hKsub (Or.inl ⟨(n, 0), hnK, rfl⟩)
    have hy' : y = ⟨OnePoint.some (n, 0)⟩ := CounterexampleY.equivOnePoint.injective hy_eq
    have hpre : P.proj ⟦⟨OnePoint.some (n, 0)⟩⟧ = P.proj ⟦⟨OnePoint.infty⟩⟧ := hy' ▸ hy
    have heq : (x_n n).toFun P = x_inf.toFun P := by
      change (x_n n).proj P = x_inf.proj P
      simp only [x_n, x_inf, proj_permModuleDiscreteMap, Finsupp.mapDomain_single, hpre]
    change (x_n n).toFun P ∈ s; rw [heq]; exact hs
  have htend_j : Tendsto (fun n ↦ j (x_n n)) atTop (𝓝 (j x_inf)) :=
    (hj_cont.tendsto x_inf).comp htend_x
  let mkOrb (y : finiteOrbitSet Γ Y) : OrbitQuotient Γ (finiteOrbitSet Γ Y) :=
    Quotient.mk (MulAction.orbitRel Γ (finiteOrbitSet Γ Y)) y
  have hj_n : ∀ n : ℕ, j (x_n n) =
      orbitSumMap (ZMod p) Γ Y (Finsupp.single (mkOrb (toFin ⟨OnePoint.some (n, 0)⟩)) 1) :=
    fun n ↦ hj_ext (mkOrb (toFin ⟨OnePoint.some (n, 0)⟩))
  have htend_0 : Tendsto (fun n ↦ j (x_n n)) atTop (𝓝 0) := by
    simp_rw [hj_n]
    rw [IsInducing.subtypeVal.tendsto_nhds_iff]
    let _ : ∀ Q : StableOpenPartition Γ Y, TopologicalSpace (Q →₀ ZMod p) := fun _ ↦ ⊥
    rw [DiscreteProjLimit.isInducing_toFun.tendsto_nhds_iff, tendsto_pi_nhds]
    intro Q
    let q_inf := Q.proj ⟨OnePoint.infty⟩
    have hopen : IsOpen (q_inf : Set Y) := (Q.isClopen_mem q_inf.1 q_inf.2).isOpen
    have hmem1 : (OnePoint.infty : OnePoint (ℕ × ZMod p)) ∈
        CounterexampleY.equivOnePoint '' (q_inf : Set Y) :=
      ⟨⟨OnePoint.infty⟩, Q.mem_proj ⟨OnePoint.infty⟩, rfl⟩
    have hnhds := (CounterexampleY.equivOnePoint.isOpenMap _ hopen).mem_nhds hmem1
    obtain ⟨K, ⟨_, hKcmp⟩, hKsub⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hnhds
    have hKfin : K.Finite := hKcmp.finite_of_discrete
    let N := (hKfin.toFinset.image Prod.fst).sup id + 1
    refine tendsto_nhds.mpr fun s _ hs ↦ eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hq_all : ∀ a : ZMod p, Q.proj ⟨OnePoint.some (n, a)⟩ = q_inf := fun a ↦ by
      have hnK : (n, a) ∉ K := fun hmemK ↦ by
        have hle : n ≤ (hKfin.toFinset.image Prod.fst).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (hKfin.mem_toFinset.mpr hmemK))
        omega
      obtain ⟨y, hy, hy_eq⟩ := hKsub (Or.inl ⟨(n, a), hnK, rfl⟩)
      have hy' : y = ⟨OnePoint.some (n, a)⟩ := CounterexampleY.equivOnePoint.injective hy_eq
      exact StableOpenPartition.proj_eq_iff.mpr (hy' ▸ hy)
    let orb : OrbitQuotient Γ (finiteOrbitSet Γ Y) := mkOrb (toFin ⟨OnePoint.some (n, 0)⟩)
    let D : OrbitQuotient Γ Q := Quotient.mk (MulAction.orbitRel Γ Q) q_inf
    have hmap := mapDomain_orbitElementSum_eq (R := ZMod p)
      (fun y : finiteOrbitSet Γ Y ↦ Q.proj y.1)
      (fun g y ↦ Q.proj_smul g y.1) orb (finiteOrbitSet_orbit_finite _) D (Set.toFinite _)
      fun y hy ↦ by
        rw [MulAction.orbitRel.Quotient.mem_orbit] at hy
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
          (MulAction.orbitRel_apply.mp (Quotient.exact hy))
        have hy_val : y.1 = ⟨OnePoint.some (n, g.toAdd)⟩ := by
          have h1 := congrArg (fun z : finiteOrbitSet Γ Y ↦ z.1) hg.symm
          change y.1 = g • (⟨OnePoint.some (n, 0)⟩ : CounterexampleY p) at h1
          rw [CounterexampleY.smul_some, add_zero] at h1; exact h1
        rw [MulAction.orbitRel.Quotient.mem_orbit, hy_val, hq_all g.toAdd]
    have hcard_D : (MulAction.orbitRel.Quotient.orbit D).ncard = 1 := by
      have hfix : ∀ g : Γ, g • q_inf = q_inf := fun g ↦ by
        rw [← Q.proj_smul]; exact congrArg Q.proj (CounterexampleY.smul_infty g)
      have horbD : MulAction.orbitRel.Quotient.orbit D = {q_inf} := by
        ext q; simp only [D, MulAction.orbitRel.Quotient.orbit_mk, MulAction.mem_orbit_iff,
          Set.mem_singleton_iff]
        exact ⟨fun ⟨g, hg⟩ ↦ by rw [← hg, hfix g], fun h ↦ ⟨1, by simp [h]⟩⟩
      rw [horbD, Set.ncard_singleton]
    have hcard_orb : (MulAction.orbitRel.Quotient.orbit orb).ncard = p := by
      have himg : MulAction.orbitRel.Quotient.orbit orb =
          Set.range (fun a : ZMod p ↦ toFin ⟨OnePoint.some (n, a)⟩) := by
        ext z; simp only [orb, mkOrb, MulAction.orbitRel.Quotient.orbit_mk, MulAction.mem_orbit_iff,
          Set.mem_range]
        refine ⟨fun ⟨g, hg⟩ ↦ ⟨g.toAdd, Subtype.ext (by
          have h1 := congrArg (fun w : finiteOrbitSet Γ Y ↦ w.1) hg
          change g • (⟨OnePoint.some (n, 0)⟩ : CounterexampleY p) = z.1 at h1
          rw [CounterexampleY.smul_some, add_zero] at h1; exact h1)⟩,
          fun ⟨a, ha⟩ ↦ ⟨Multiplicative.ofAdd a, Subtype.ext (by
            have h1 : (⟨OnePoint.some (n, a)⟩ : CounterexampleY p) = z.1 :=
              congrArg Subtype.val ha
            rw [← h1]
            change (Multiplicative.ofAdd a • (⟨OnePoint.some (n, 0)⟩ : CounterexampleY p)) = _
            rw [CounterexampleY.smul_some, toAdd_ofAdd, add_zero])⟩⟩
      have hinj : Function.Injective (fun a : ZMod p ↦ toFin ⟨OnePoint.some (n, a)⟩) :=
        fun a₁ a₂ h ↦ by
          have := congrArg (fun w : finiteOrbitSet Γ Y ↦ w.1.toOnePoint) h
          simpa [toFin] using this
      rw [himg, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, ZMod.card p]
    rw [hcard_D, hcard_orb, Nat.div_one, ZMod.natCast_self, zero_smul] at hmap
    have heq : (orbitSumMap (ZMod p) Γ Y (Finsupp.single orb 1)).1.toFun Q =
        (0 : PermModule (ZMod p) Γ Y).toFun Q := by
      change (orbitSumMap (ZMod p) Γ Y (Finsupp.single orb 1)).1.proj Q =
        DiscreteProjLimit.proj Q (0 : PermModule (ZMod p) Γ Y)
      rw [proj_orbitSumMap, Finsupp.linearCombination_single, one_smul, hmap,
        DiscreteProjLimit.proj_zero]
    change (orbitSumMap (ZMod p) Γ Y (Finsupp.single orb 1)).1.toFun Q ∈ s
    rw [heq]; exact hs
  have hmk_inf : Quotient.map' Subtype.val (fun _ _ h ↦ MulAction.orbitRel_apply.mpr
      (by obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
          exact ⟨g, congrArg Subtype.val hg⟩)) (mkOrb (toFin ⟨OnePoint.infty⟩)) =
      ⟦(⟨OnePoint.infty⟩ : Y)⟧ := rfl
  have hj_inf : j x_inf =
      orbitSumMap (ZMod p) Γ Y (Finsupp.single (mkOrb (toFin ⟨OnePoint.infty⟩)) 1) := by
    have h := hj_ext (mkOrb (toFin ⟨OnePoint.infty⟩))
    rwa [hmk_inf] at h
  have hzero : orbitSumMap (ZMod p) Γ Y (Finsupp.single (mkOrb (toFin ⟨OnePoint.infty⟩)) 1) = 0 :=
    hj_inf.symm.trans (tendsto_nhds_unique htend_j htend_0)
  have hne : orbitSumMap (ZMod p) Γ Y (Finsupp.single (mkOrb (toFin ⟨OnePoint.infty⟩)) 1) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun u : PermModuleInvariants (ZMod p) Γ Y ↦
      u.1.proj (⊥ : StableOpenPartition Γ Y)
        ((⊥ : StableOpenPartition Γ Y).proj ⟨OnePoint.infty⟩)) h0
    rw [proj_orbitSumMap, Finsupp.linearCombination_single, one_smul] at h1
    have hsup : (orbitElementSum (R := ZMod p) (mkOrb (toFin ⟨OnePoint.infty⟩))
        (finiteOrbitSet_orbit_finite _)) = Finsupp.single (toFin ⟨OnePoint.infty⟩) 1 := by
      classical
      have hfix : ∀ g : Γ, g • toFin ⟨OnePoint.infty⟩ = toFin ⟨OnePoint.infty⟩ := fun _ ↦ rfl
      ext z; rw [orbitElementSum_apply]
      by_cases hz : z = toFin ⟨OnePoint.infty⟩
      · subst hz; simp [mkOrb]
      · have hnot : z ∉ MulAction.orbitRel.Quotient.orbit (mkOrb (toFin ⟨OnePoint.infty⟩)) := by
          intro hmem
          dsimp only [mkOrb] at hmem
          rw [MulAction.orbitRel.Quotient.orbit_mk, MulAction.mem_orbit_iff] at hmem
          obtain ⟨g, hg⟩ := hmem
          exact hz (hg.symm.trans (hfix g))
        exact (ite_eq_right_iff.mpr fun h' ↦ (hnot h').elim).trans
          (Finsupp.single_eq_of_ne hz).symm
    rw [hsup, Finsupp.mapDomain_single] at h1
    change (Finsupp.single _ (1 : ZMod p)) _ = (0 : ZMod p) at h1
    rw [Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  exact hne hzero

end ClosedDelta

/-! ### `ℤ_[p]`-example where `Δ_Γ(Y)` is open and not closed -/

section NonClosedExample

/-- Finite level `⨆_{m ≤ n} ℤ / p^m ℤ` in the non-closed `Δ_Γ(Y)` example. -/
abbrev NonClosedExampleLevel (p n : ℕ) := Σ m : Fin (n + 1), ZMod (p ^ (m : ℕ))

/-- Transition projection from level `n + 1` to level `n` in `NonClosedExampleSpace p`. -/
def nonClosedProj (p n : ℕ) : NonClosedExampleLevel p (n + 1) → NonClosedExampleLevel p n
  | ⟨m, a⟩ => if h : (m : ℕ) ≤ n then ⟨⟨m, Nat.lt_succ_of_le h⟩, a⟩
    else ⟨Fin.last n, ZMod.castHom (pow_dvd_pow p (Nat.le_of_lt (Nat.lt_of_not_le h))) _ a⟩

/-- Projective limit of `NonClosedExampleLevel p n`, giving a profinite `ℤ_[p]`-space whose
finite-orbit locus is open and not closed. -/
structure NonClosedExampleSpace (p : ℕ) where
  /-- Levelwise point in `NonClosedExampleLevel p n`. -/
  toFun : ∀ n : ℕ, NonClosedExampleLevel p n
  /-- Compatibility along `nonClosedProj p n`. -/
  compat' : ∀ n : ℕ, nonClosedProj p n (toFun (n + 1)) = toFun n

namespace NonClosedExampleSpace
variable {p : ℕ}

@[ext] theorem ext {x y : NonClosedExampleSpace p} (h : ∀ n, x.toFun n = y.toFun n) : x = y := by
  cases x; cases y; congr; exact funext h

instance : TopologicalSpace (NonClosedExampleSpace p) :=
  TopologicalSpace.induced toFun inferInstance

theorem isInducing_toFun : IsInducing (toFun (p := p)) := ⟨rfl⟩
theorem isEmbedding_toFun : IsEmbedding (toFun (p := p)) :=
  ⟨isInducing_toFun, fun _ _ h ↦ ext (congrFun h)⟩

theorem isClosed_range_toFun :
    IsClosed (Set.range (toFun : NonClosedExampleSpace p → ∀ n, NonClosedExampleLevel p n)) := by
  have hr : Set.range (toFun : NonClosedExampleSpace p → ∀ n, NonClosedExampleLevel p n) =
      ⋂ n : ℕ, {f | nonClosedProj p n (f (n + 1)) = f n} := by
    ext f; simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx⟩ n ↦ hx ▸ x.compat' n, fun h ↦ ⟨⟨f, h⟩, rfl⟩⟩
  rw [hr]; refine isClosed_iInter fun n ↦ ?_
  have hcont : Continuous (nonClosedProj p n) :=
    continuous_discrete_rng.mpr fun _ ↦ isOpen_discrete _
  exact isClosed_eq (hcont.comp (continuous_apply (n + 1))) (continuous_apply n)

instance [Fact p.Prime] : CompactSpace (NonClosedExampleSpace p) :=
  have _ : ∀ m : ℕ, NeZero (p ^ m) := fun m ↦ ⟨pow_ne_zero m (Fact.out : Nat.Prime p).ne_zero⟩
  have : ∀ n, CompactSpace (NonClosedExampleLevel p n) := fun _ ↦ Finite.compactSpace
  (⟨isEmbedding_toFun, isClosed_range_toFun⟩ : IsClosedEmbedding toFun).compactSpace
instance : T2Space (NonClosedExampleSpace p) := isEmbedding_toFun.t2Space
instance : TotallyDisconnectedSpace (NonClosedExampleSpace p) :=
  ⟨isEmbedding_toFun.isTotallyDisconnected (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

noncomputable instance [Fact p.Prime] :
    MulAction (Multiplicative ℤ_[p]) (NonClosedExampleSpace p) where
  smul g y :=
    { toFun := fun n ↦ ⟨(y.toFun n).1, PadicInt.toZModPow (y.toFun n).1.1 g.toAdd + (y.toFun n).2⟩
      compat' := fun n ↦ by
        have hc := y.compat' n
        cases h : y.toFun (n + 1) with | mk m a =>
        rw [h] at hc
        by_cases hm : (m : ℕ) ≤ n
        · simp only [nonClosedProj, hm, ↓reduceDIte] at hc ⊢
          rw [← hc]
        · simp only [nonClosedProj, hm, ↓reduceDIte] at hc ⊢
          rw [← hc]; dsimp [nonClosedProj]; congr 1
          have hle : n ≤ (m : ℕ) := Nat.le_of_not_ge hm
          change ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ n))
              (PadicInt.toZModPow (m : ℕ) g.toAdd + a) =
            PadicInt.toZModPow n g.toAdd +
              ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ n)) a
          rw [map_add, ZMod.castHom_apply, ZMod.castHom_apply,
            ← PadicInt.cast_toZModPow n (m : ℕ) hle] }
  one_smul y := ext fun n ↦ by simp [HSMul.hSMul, SMul.smul]
  mul_smul g₁ g₂ y := ext fun n ↦ by simp [HSMul.hSMul, SMul.smul, map_add, add_assoc]

instance [Fact p.Prime] : ContinuousSMul (Multiplicative ℤ_[p]) (NonClosedExampleSpace p) where
  continuous_smul := by
    rw [isInducing_toFun.continuous_iff, continuous_pi_iff]
    intro n; rw [continuous_discrete_rng]; intro l; rw [isOpen_iff_forall_mem_open]
    rintro ⟨g₀, y₀⟩ hy₀
    change (⟨(y₀.toFun n).1, PadicInt.toZModPow (y₀.toFun n).1.1 g₀.toAdd + (y₀.toFun n).2⟩ :
      NonClosedExampleLevel p n) = l at hy₀
    let U₁ : Set (Multiplicative ℤ_[p]) :=
      (fun g : Multiplicative ℤ_[p] ↦ PadicInt.toZModPow (y₀.toFun n).1.1 g.toAdd) ⁻¹'
        {PadicInt.toZModPow (y₀.toFun n).1.1 g₀.toAdd}
    let U₂ : Set (NonClosedExampleSpace p) :=
      (fun y : NonClosedExampleSpace p ↦ y.toFun n) ⁻¹' {y₀.toFun n}
    have hU₁ : IsOpen U₁ := (isOpen_discrete _).preimage
      ((PadicInt.continuous_toZModPow _).comp continuous_toAdd)
    have hU₂ : IsOpen U₂ := (isOpen_discrete _).preimage
      ((continuous_apply n).comp isInducing_toFun.continuous)
    refine ⟨U₁ ×ˢ U₂, ?_, hU₁.prod hU₂, ⟨rfl, rfl⟩⟩
    rintro ⟨g, y⟩ ⟨hg, hy⟩
    have hy' : y.toFun n = y₀.toFun n := hy
    have hg' : PadicInt.toZModPow (y₀.toFun n).1.1 g.toAdd =
        PadicInt.toZModPow (y₀.toFun n).1.1 g₀.toAdd := hg
    change (⟨(y.toFun n).1, PadicInt.toZModPow (y.toFun n).1.1 g.toAdd + (y.toFun n).2⟩ :
      NonClosedExampleLevel p n) = l
    rw [hy', hg', hy₀]

end NonClosedExampleSpace

private theorem mem_finiteOrbitPoints_nonClosedExample_iff {p : ℕ} [Fact p.Prime]
    (y : NonClosedExampleSpace p) :
    y ∈ finiteOrbitPoints (Multiplicative ℤ_[p]) (NonClosedExampleSpace p) ↔
      ∃ n : ℕ, (y.toFun n).1.1 < n := by
  have hstab_lt : ∀ n : ℕ, (y.toFun n).1.1 < n → ∀ k ≥ n,
      (y.toFun k).1.1 = (y.toFun n).1.1 ∧ (y.toFun k).1.1 < k := by
    intro n hn k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨rfl, hn⟩
    | succ k hnk ih =>
      have hc := y.compat' k
      rcases h : y.toFun (k + 1) with ⟨m, a⟩
      rw [h] at hc
      by_cases hm : (m : ℕ) ≤ k
      · simp only [nonClosedProj, hm, ↓reduceDIte] at hc
        have heq : (m : ℕ) = (y.toFun k).1.1 := by rw [← hc]
        refine ⟨heq.trans ih.1, ?_⟩; dsimp; rw [heq]; exact Nat.lt_succ_of_lt ih.2
      · simp only [nonClosedProj, hm, ↓reduceDIte] at hc
        exfalso; have hlast : (y.toFun k).1.1 = k := by rw [← hc]; rfl
        omega
  refine ⟨fun hy ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · by_contra! hall
    have hlast : ∀ n : ℕ, (y.toFun n).1 = Fin.last n := fun n ↦
      Fin.ext (le_antisymm (Nat.lt_succ_iff.mp (y.toFun n).1.2) (hall n))
    rw [finiteOrbitPoints_eq_iUnion_fixedPoints_openSubgroup, Set.mem_iUnion] at hy
    obtain ⟨H, hH⟩ := hy
    obtain ⟨m, hm⟩ := TauCeti.exists_padicIntLevel_le p H
    let g : Multiplicative ℤ_[p] := Multiplicative.ofAdd (p ^ m : ℤ_[p])
    have hgH : g ∈ H := hm ((TauCeti.mem_padicIntLevel_iff p m).mpr ⟨1, by simp [g]⟩)
    have hfix := congrArg (fun z : NonClosedExampleSpace p ↦ z.toFun (m + 1)) (hH ⟨g, hgH⟩)
    have hfix' := heq_iff_eq.mp (Sigma.ext_iff.mp hfix).2
    change PadicInt.toZModPow (y.toFun (m + 1)).1.1 g.toAdd + (y.toFun (m + 1)).2 =
      (y.toFun (m + 1)).2 at hfix'
    have hzero : PadicInt.toZModPow (y.toFun (m + 1)).1.1 g.toAdd = 0 := add_eq_right.mp hfix'
    rw [hlast (m + 1), Fin.val_last] at hzero
    have hcast : PadicInt.toZModPow (m + 1) g.toAdd = ((p ^ m : ℕ) : ZMod (p ^ (m + 1))) := by
      have : g.toAdd = ((p ^ m : ℕ) : ℤ_[p]) := by simp [g]
      rw [this, map_natCast]
    rw [hcast, ZMod.natCast_eq_zero_iff] at hzero
    have hlt : p ^ m < p ^ (m + 1) :=
      pow_lt_pow_right₀ (Fact.out : Nat.Prime p).one_lt (Nat.lt_succ_self m)
    exact Nat.not_dvd_of_pos_of_lt (pow_pos (Fact.out : Nat.Prime p).pos m) hlt hzero
  · rw [finiteOrbitPoints_eq_iUnion_fixedPoints_openSubgroup, Set.mem_iUnion]
    let m := (y.toFun n).1.1
    refine ⟨(TauCeti.padicIntLevel p m).toOpenSubgroup,
      fun ⟨g, hg⟩ ↦ NonClosedExampleSpace.ext fun k ↦ ?_⟩
    have hgm : PadicInt.toZModPow m g.toAdd = 0 := by
      obtain ⟨r, hr⟩ := (TauCeti.mem_padicIntLevel_iff p m).mp hg
      rw [hr, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
    have hk_big : ∀ k ≥ n, (g • y).toFun k = y.toFun k := fun k hk ↦ by
      have hm_eq := (hstab_lt n hn k hk).1
      have hsnd : PadicInt.toZModPow (y.toFun k).1.1 g.toAdd = 0 := by rwa [hm_eq]
      exact Sigma.ext rfl (heq_of_eq (by simp [HSMul.hSMul, SMul.smul, hsnd]))
    have hrec : ∀ d k, n - k = d → (g • y).toFun k = y.toFun k := by
      intro d; induction d with
      | zero => intro k hk; exact hk_big k (by omega)
      | succ d ih =>
        intro k hk
        have hstep := ih (k + 1) (by omega)
        rw [← (g • y).compat' k, ← y.compat' k, hstep]
    exact hrec (n - k) k rfl

theorem isOpen_finiteOrbitPoints_nonClosedExample (p : ℕ) [Fact p.Prime] :
    IsOpen (finiteOrbitPoints (Multiplicative ℤ_[p]) (NonClosedExampleSpace p)) := by
  have hunion : finiteOrbitPoints (Multiplicative ℤ_[p]) (NonClosedExampleSpace p) =
      ⋃ n : ℕ, {y : NonClosedExampleSpace p | (y.toFun n).1.1 < n} := by
    ext y; rw [mem_finiteOrbitPoints_nonClosedExample_iff]; simp
  rw [hunion]
  refine isOpen_iUnion fun n ↦
    (isOpen_discrete {l : NonClosedExampleLevel p n | l.1.1 < n}).preimage
    ((continuous_apply n).comp NonClosedExampleSpace.isInducing_toFun.continuous)

theorem not_isClosed_finiteOrbitPoints_nonClosedExample (p : ℕ) [Fact p.Prime] :
    ¬ IsClosed (finiteOrbitPoints (Multiplicative ℤ_[p]) (NonClosedExampleSpace p)) := by
  intro hcl
  let y_inf : NonClosedExampleSpace p :=
    { toFun := fun n ↦ ⟨Fin.last n, 0⟩
      compat' := fun n ↦ by simp [nonClosedProj] }
  let y_seq (k : ℕ) : NonClosedExampleSpace p :=
    { toFun := fun n ↦ if h : n ≤ k then ⟨Fin.last n, 0⟩ else ⟨⟨k, by omega⟩, 0⟩
      compat' := fun n ↦ by
        split_ifs with h1 hnk
        · simp [nonClosedProj]
        · exfalso; omega
        · have heq : n = k := by omega
          subst heq
          dsimp only [nonClosedProj]
          split_ifs
          exact Sigma.ext (Fin.ext rfl) (heq_of_eq rfl)
        · have hkn : k ≤ n := by omega
          simp [nonClosedProj, hkn] }
  have hy_mem : ∀ k : ℕ,
      y_seq k ∈ finiteOrbitPoints (Multiplicative ℤ_[p]) (NonClosedExampleSpace p) := fun k ↦
    (mem_finiteOrbitPoints_nonClosedExample_iff _).mpr ⟨k + 1, by simp [y_seq]⟩
  have htend : Tendsto y_seq atTop (𝓝 y_inf) := by
    rw [NonClosedExampleSpace.isInducing_toFun.tendsto_nhds_iff, tendsto_pi_nhds]
    intro n
    refine tendsto_nhds.mpr fun s _ hs ↦ eventually_atTop.mpr ⟨n, fun k hk ↦ ?_⟩
    have heq : (y_seq k).toFun n = y_inf.toFun n := by simp [y_seq, y_inf, hk]
    change (y_seq k).toFun n ∈ s; rw [heq]; exact hs
  have hinf_mem := hcl.mem_of_tendsto htend (Eventually.of_forall hy_mem)
  obtain ⟨n, hn⟩ := (mem_finiteOrbitPoints_nonClosedExample_iff y_inf).mp hinf_mem
  simp [y_inf] at hn

end NonClosedExample

end Papers.arxiv_2105_06128
