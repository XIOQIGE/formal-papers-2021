module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Dahmen, Gábor Lukács, "Long colimits
   of topological groups IV: Spaces with socks", arXiv:2109.02092,
   https://arxiv.org/abs/2109.02092. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02092.Defs

import PaperLib.Topology.Homeomorph.CompactSupportTopology
import Mathlib.Topology.CompactOpen

/-!
# Constructions and Permanence Properties for $\kappa$-Socks and Compact Weight

This module formalizes the basic permanence properties of compact weight and $\kappa$-socks under
topological constructions:

- **Disjoint unions**: compact weight of arbitrary disjoint unions (with the boundary case of an
  empty index type) and finite disjoint unions / binary sums of spaces admitting $\kappa$-socks;
- **$k$-covering maps and quotients**: compact-weight monotonicity under continuous $k$-covering
  maps into Hausdorff spaces, and the unique descent of a $\kappa$-sock along a $k$-covering
  quotient map whenever $q \circ p_\alpha$ is constant on the fibers of $q$;
- **Products**: compact-weight bounds for nonempty products of nonempty spaces (with the boundary
  case of an empty index type), arbitrary products of regular spaces admitting $\kappa$-socks, and
  cross-universe binary products and finite powers for socks.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `socks.tex`:
  - `basic:prop:sock-coprod`: `basic_prop_sock_coprod_a`, `basic_prop_sock_coprod_a'`,
    `basic_prop_sock_coprod_a_unconditional`, `basic_prop_sock_coprod_a_counterexample_empty`,
    `KappaSock.sigma`, `basic_prop_sock_coprod_b`, `HasSock.sigma`, `KappaSock.sum`,
    `HasKappaSock.sum`, `HasSock.sum`.
  - `basic:prop:kw`: `basic_prop_kw`, `basic_prop_kw'`.
  - `basic:prop:sock-quotient`: `quotientSock`, `basic_prop_sock_quotient`.
  - `basic:prop:sock-prod`: `basic_prop_sock_prod_a`, `basic_prop_sock_prod_a'`,
    `basic_prop_sock_prod_a_counterexample_empty`, `KappaSock.pi`, `basic_prop_sock_prod_b`,
    `HasSock.pi`, `KappaSock.prod`, `HasKappaSock.prod`, `HasSock.prod`, `HasKappaSock.piFin`,
    `HasSock.piFin`.

## Formalization notes

- In Proposition 2.4(a) and Proposition 2.8(a), the source statement omits the
  nonemptiness assumption on the index set $J$. When $J = \emptyset$, the empty coproduct and
  empty product have compact weight $\aleph_0$, whereas the supremum over $J = \emptyset$ is $0$;
  these boundary cases are separated into `basic_prop_sock_coprod_a_counterexample_empty` and
  `basic_prop_sock_prod_a_counterexample_empty`, while `basic_prop_sock_coprod_a_unconditional`
  records the corrected formula with $\max(\aleph_0, \dots)$.
-/

public section

open Cardinal Filter Set TopologicalSpace Topology

namespace Papers.arxiv_2109_02092

universe u u' v v' w w'

section UniverseTransport

/-- Universe lifting of the cardinal parameter `κ` of a `κ`-sock by an arbitrary universe `w'`. -/
def KappaSock.liftCardinal' {κ : Cardinal.{w}} {X : Type u} [TopologicalSpace X]
    {I : Type v} [PartialOrder I] (p : KappaSock κ X I) :
    KappaSock (Cardinal.lift.{w'} κ) X I where
  toFun := p.toFun
  isKappaLong := Order.isKappaLong_lift_iff.mpr p.isKappaLong
  isOmegaCpo := p.isOmegaCpo
  idempotent := p.idempotent
  isCompact_range := p.isCompact_range
  comp_le := p.comp_le
  cofinal_compacts := p.cofinal_compacts
  tendsto_isLUB := p.tendsto_isLUB

/-- Definitional unfolding of `KappaSock.liftCardinal'`. -/
lemma KappaSock.liftCardinal'_toFun {κ : Cardinal.{w}} {X : Type u} [TopologicalSpace X]
    {I : Type v} [PartialOrder I] (p : KappaSock κ X I) :
    p.liftCardinal'.toFun = p.toFun := by
  unfold KappaSock.liftCardinal'
  rfl

/-- Evaluation of `KappaSock.liftCardinal'`. -/
@[simp, grind =]
theorem KappaSock.liftCardinal'_apply {κ : Cardinal.{w}} {X : Type u} [TopologicalSpace X]
    {I : Type v} [PartialOrder I] (p : KappaSock κ X I) (α : I) :
    p.liftCardinal'.toFun α = p.toFun α := by
  unfold KappaSock.liftCardinal'
  rfl

/-- Lifting the universe of the index poset of a `κ`-sock by an arbitrary universe `v'`. -/
def KappaSock.uliftIndex' {κ : Cardinal.{w}} {X : Type u} [TopologicalSpace X]
    {I : Type v} [PartialOrder I] (p : KappaSock κ X I) :
    KappaSock κ X (ULift.{v'} I) where
  toFun α := p.toFun α.down
  isKappaLong := by
    let e : ULift.{v'} I ≃o I :=
      { toFun := ULift.down
        invFun := ULift.up
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (e.isKappaLong_iff κ).mpr p.isKappaLong
  isOmegaCpo := by
    let e : ULift.{v'} I ≃o I :=
      { toFun := ULift.down
        invFun := ULift.up
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact e.isOmegaCpo_iff.mpr p.isOmegaCpo
  idempotent α := p.idempotent α.down
  isCompact_range α := p.isCompact_range α.down
  comp_le h := p.comp_le h
  cofinal_compacts K hK :=
    let ⟨α, hα⟩ := p.cofinal_compacts K hK
    ⟨ULift.up α, hα⟩
  tendsto_isLUB s hs γ hγ := by
    have hs' : Monotone (fun k ↦ (s k).down) := fun _ _ h ↦ hs h
    have hγ' : IsLUB (Set.range fun k ↦ (s k).down) γ.down := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨k, rfl⟩
        exact hγ.1 ⟨k, rfl⟩
      · intro b hb
        have hub : ULift.up b ∈ upperBounds (Set.range s) := by
          rintro _ ⟨k, rfl⟩
          exact hb ⟨k, rfl⟩
        exact hγ.2 hub
    exact p.tendsto_isLUB (fun k ↦ (s k).down) hs' γ.down hγ'

/-- Definitional unfolding of `(KappaSock.uliftIndex' p).toFun`. -/
lemma KappaSock.uliftIndex'_toFun {κ : Cardinal.{w}} {X : Type u} [TopologicalSpace X]
    {I : Type v} [PartialOrder I] (p : KappaSock κ X I) :
    p.uliftIndex'.toFun = fun α : ULift.{v'} I ↦ p.toFun α.down := by
  unfold KappaSock.uliftIndex'
  rfl

/-- Evaluation of `KappaSock.uliftIndex'`. -/
@[simp, grind =]
theorem KappaSock.uliftIndex'_apply {κ : Cardinal.{w}} {X : Type u} [TopologicalSpace X]
    {I : Type v} [PartialOrder I] (p : KappaSock κ X I) (α : ULift.{v'} I) :
    p.uliftIndex'.toFun α = p.toFun α.down := by
  unfold KappaSock.uliftIndex'
  rfl

end UniverseTransport

/-! ### 1. Disjoint Unions (`basic:prop:sock-coprod`) -/

section Coprod

/-- Compact weight of a nonempty disjoint union equals the supremum of the lifted compact weights
of its summands. -/
theorem basic_prop_sock_coprod_a (J : Type w) [Nonempty J] (X : J → Type u)
    [∀ j, TopologicalSpace (X j)] :
    compactWeight (Σ j : J, X j) = ⨆ j : J, Cardinal.lift.{w, u} (compactWeight (X j)) :=
  TopologicalSpace.compactWeight_sigma X

/-- Same-universe specialization of `basic_prop_sock_coprod_a`. -/
theorem basic_prop_sock_coprod_a' (J : Type u) [Nonempty J] (X : J → Type u)
    [∀ j, TopologicalSpace (X j)] :
    compactWeight (Σ j : J, X j) = ⨆ j : J, compactWeight (X j) :=
  TopologicalSpace.compactWeight_sigma' X

/-- Unconditional compact weight formula for a disjoint union over any index type `J`, taking
`max ℵ₀` to cover the empty-index case. -/
theorem basic_prop_sock_coprod_a_unconditional (J : Type w) (X : J → Type u)
    [∀ j, TopologicalSpace (X j)] :
    compactWeight (Σ j : J, X j) =
      max Cardinal.aleph0 (⨆ j : J, Cardinal.lift.{w, u} (compactWeight (X j))) := by
  by_cases hJ : Nonempty J
  · rw [compactWeight_sigma X]
    obtain ⟨j₀⟩ := hJ
    have hle : Cardinal.aleph0 ≤ ⨆ j : J, Cardinal.lift.{w, u} (compactWeight (X j)) :=
      (Cardinal.aleph0_le_lift.mpr (aleph0_le_compactWeight (X j₀))).trans
        (le_ciSup Cardinal.bddAbove_of_small j₀)
    exact (max_eq_right hle).symm
  · have hJ' : IsEmpty J := not_nonempty_iff.mp hJ
    have : IsEmpty (Σ j : J, X j) := ⟨fun p ↦ hJ'.false p.1⟩
    have hkw : compactWeight (Σ j : J, X j) = Cardinal.aleph0 :=
      compactWeight_eq_aleph0_of_secondCountableTopology _
    have hsup : (⨆ j : J, Cardinal.lift.{w, u} (compactWeight (X j))) = 0 := by
      rw [iSup, Set.range_eq_empty, csSup_empty, bot_eq_zero]
    rw [hkw, hsup]
    exact (max_eq_left Cardinal.aleph0_pos.le).symm

/-- Boundary counterexample showing that `[Nonempty J]` cannot be dropped in
`basic_prop_sock_coprod_a`: for `J = Empty`, the disjoint union is empty with compact weight `ℵ₀`,
whereas the empty supremum equals `0`. -/
theorem basic_prop_sock_coprod_a_counterexample_empty :
    compactWeight (Σ j : Empty, (fun _ : Empty ↦ PUnit.{1}) j) ≠
      ⨆ _ : Empty, Cardinal.lift.{0, 0} (compactWeight PUnit.{1}) := by
  have hkw : compactWeight (Σ j : Empty, (fun _ : Empty ↦ PUnit.{1}) j) = Cardinal.aleph0 :=
    compactWeight_eq_aleph0_of_secondCountableTopology _
  have hsup : (⨆ _ : Empty, Cardinal.lift.{0, 0} (compactWeight PUnit.{1})) = 0 := by
    rw [iSup, Set.range_eq_empty, csSup_empty, bot_eq_zero]
  rw [hkw, hsup]
  exact Cardinal.aleph0_ne_zero

namespace KappaSock

/-- Finite disjoint union of `κ`-socks indexed by the coordinatewise product poset `∀ j, I j`. -/
def sigma {κ : Cardinal.{w}} {J : Type w'} [Finite J] {X : J → Type u}
    [∀ j, TopologicalSpace (X j)] {I : J → Type v} [∀ j, PartialOrder (I j)]
    (p : ∀ j : J, KappaSock κ (X j) (I j)) :
    KappaSock κ (Σ j : J, X j) (∀ j : J, I j) where
  toFun α :=
    ⟨Sigma.map id (fun j ↦ (p j).toFun (α j)),
      continuous_sigma fun j ↦ continuous_sigmaMk.comp ((p j).toFun (α j)).continuous⟩
  isKappaLong := Pi.isKappaLong fun j ↦ (p j).isKappaLong
  isOmegaCpo := Pi.isOmegaCpo fun j ↦ (p j).isOmegaCpo
  idempotent α := by
    apply ContinuousMap.ext
    rintro ⟨j, x⟩
    exact congrArg (Sigma.mk j) ((p j).apply_apply (α j) x)
  isCompact_range α := by
    have hrange :
        Set.range (Sigma.map id (fun j ↦ (p j).toFun (α j))) =
          ⋃ j : J, Sigma.mk j '' (p j).compactSet (α j) := by
      ext ⟨j, y⟩
      simp only [Set.mem_range, Sigma.exists, Sigma.map_mk, id_eq, Set.mem_iUnion, Set.mem_image,
        KappaSock.mem_compactSet_iff]
      constructor
      · rintro ⟨k, x, hk⟩
        cases hk
        exact ⟨j, _, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨k, z, ⟨x, rfl⟩, hk⟩
        cases hk
        exact ⟨j, x, rfl⟩
    change IsCompact (Set.range (Sigma.map id (fun j ↦ (p j).toFun (α j))))
    rw [hrange]
    exact isCompact_iUnion fun j ↦ ((p j).isCompact_compactSet (α j)).image continuous_sigmaMk
  comp_le h := by
    apply ContinuousMap.ext
    rintro ⟨j, x⟩
    exact congrArg (Sigma.mk j) ((p j).apply_apply_of_le (h j) x)
  cofinal_compacts K hK := by
    have hKj : ∀ j : J, ∃ αj : I j, (Sigma.mk j) ⁻¹' K ⊆ Set.range ((p j).toFun αj) :=
      fun j ↦ (p j).cofinal_compacts _ (IsClosedEmbedding.sigmaMk.isCompact_preimage hK)
    choose α hα using hKj
    refine ⟨α, fun ⟨j, x⟩ hx ↦ ?_⟩
    obtain ⟨y, hy⟩ := hα j hx
    exact ⟨⟨j, y⟩, congrArg (Sigma.mk j) hy⟩
  tendsto_isLUB s hs γ hγ := by
    let e := Homeomorph.continuousMapSigma (ι := J) (X := X) (Y := Σ j : J, X j)
    let f : ℕ → C(Σ j, X j, Σ j, X j) := fun k ↦
      ⟨Sigma.map id (fun j ↦ (p j).toFun (s k j)),
        continuous_sigma fun j ↦ continuous_sigmaMk.comp ((p j).toFun (s k j)).continuous⟩
    let g : C(Σ j, X j, Σ j, X j) :=
      ⟨Sigma.map id (fun j ↦ (p j).toFun (γ j)),
        continuous_sigma fun j ↦ continuous_sigmaMk.comp ((p j).toFun (γ j)).continuous⟩
    have ht : Tendsto (fun k ↦ e (f k)) atTop (𝓝 (e g)) := by
      rw [tendsto_pi_nhds]
      intro j
      have hγj : IsLUB (Set.range fun k ↦ s k j) (γ j) := by
        have hpi := isLUB_pi.mp hγ j
        rwa [← Set.range_comp, Function.comp_def] at hpi
      have hcomp : ∀ α : ∀ i, I i,
          e ⟨Sigma.map id (fun i ↦ (p i).toFun (α i)),
              continuous_sigma fun i ↦ continuous_sigmaMk.comp ((p i).toFun (α i)).continuous⟩ j =
            (⟨Sigma.mk j, continuous_sigmaMk⟩ : C(X j, Σ i, X i)).comp ((p j).toFun (α j)) := by
        intro α
        apply ContinuousMap.ext
        intro x
        rfl
      have hseq : (fun k ↦ e (f k) j) =
          fun k ↦ (⟨Sigma.mk j, continuous_sigmaMk⟩ : C(X j, Σ i, X i)).comp
            ((p j).toFun (s k j)) := funext fun k ↦ hcomp (s k)
      rw [hseq, hcomp γ]
      exact ((ContinuousMap.continuous_postcomp
        (⟨Sigma.mk j, continuous_sigmaMk⟩ : C(X j, Σ i, X i))).tendsto _).comp
        ((p j).tendsto_isLUB (fun k ↦ s k j) (fun _ _ h ↦ hs h j) (γ j) hγj)
    simpa only [Function.comp_def, e.symm_apply_apply] using
      (e.symm.continuous.tendsto (e g)).comp ht

/-- Definitional unfolding of `(KappaSock.sigma p).toFun α`. -/
lemma sigma_toFun_def {κ : Cardinal.{w}} {J : Type w'} [Finite J] {X : J → Type u}
    [∀ j, TopologicalSpace (X j)] {I : J → Type v} [∀ j, PartialOrder (I j)]
    (p : ∀ j : J, KappaSock κ (X j) (I j)) (α : ∀ j : J, I j) :
    (KappaSock.sigma p).toFun α =
      ⟨Sigma.map id (fun j ↦ (p j).toFun (α j)),
        continuous_sigma fun j ↦ continuous_sigmaMk.comp ((p j).toFun (α j)).continuous⟩ := by
  unfold KappaSock.sigma
  rfl

/-- Pointwise evaluation of `KappaSock.sigma`. -/
@[simp, grind =]
theorem sigma_apply {κ : Cardinal.{w}} {J : Type w'} [Finite J] {X : J → Type u}
    [∀ j, TopologicalSpace (X j)] {I : J → Type v} [∀ j, PartialOrder (I j)]
    (p : ∀ j : J, KappaSock κ (X j) (I j)) (α : ∀ j : J, I j) (j : J) (x : X j) :
    (KappaSock.sigma p).toFun α ⟨j, x⟩ = ⟨j, (p j).toFun (α j) x⟩ := by
  unfold KappaSock.sigma
  rfl

/-- Compact image characterization for `KappaSock.sigma`. -/
theorem sigma_compactSet {κ : Cardinal.{w}} {J : Type w'} [Finite J] {X : J → Type u}
    [∀ j, TopologicalSpace (X j)] {I : J → Type v} [∀ j, PartialOrder (I j)]
    (p : ∀ j : J, KappaSock κ (X j) (I j)) (α : ∀ j : J, I j) :
    (KappaSock.sigma p).compactSet α = ⋃ j : J, Sigma.mk j '' (p j).compactSet (α j) := by
  ext ⟨j, y⟩
  simp only [mem_compactSet_iff, Sigma.exists, sigma_apply, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨k, x, hk⟩
    cases hk
    exact ⟨j, _, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨k, z, ⟨x, rfl⟩, hk⟩
    cases hk
    exact ⟨j, x, rfl⟩

end KappaSock

/-- Finite disjoint unions preserve `HasKappaSock`. -/
theorem basic_prop_sock_coprod_b {κ : Cardinal.{u}} {J : Type u} [Finite J] (X : J → Type u)
    [∀ j, TopologicalSpace (X j)] (h : ∀ j, HasKappaSock κ (X j)) :
    HasKappaSock κ (Σ j : J, X j) := by
  have h' : ∀ j : J, ∃ (I : Type u) (_ : PartialOrder I), Nonempty (KappaSock κ (X j) I) :=
    fun j ↦ hasKappaSock_iff.mp (h j)
  choose I hI hp using h'
  exact hasKappaSock_iff.mpr ⟨∀ j, I j, inferInstance, ⟨KappaSock.sigma fun j ↦ (hp j).some⟩⟩

/-- Cross-universe preservation of `HasSock` under finite disjoint unions. -/
theorem HasSock.sigma {J : Type w} [Finite J] (X : J → Type u) [∀ j, TopologicalSpace (X j)]
    (h : ∀ j, HasSock (X j)) :
    HasSock (Σ j : J, X j) := by
  have h' : ∀ j : J, ∃ (I : Type u) (_ : PartialOrder I),
      Nonempty (KappaSock (Cardinal.aleph0 : Cardinal.{u}) (X j) I) :=
    fun j ↦ hasKappaSock_iff.mp (hasSock_iff.mp (h j))
  choose I hI hp using h'
  refine hasSock_iff.mpr
    (hasKappaSock_iff.mpr ⟨∀ j, ULift.{w} (I j), inferInstance, ⟨KappaSock.sigma fun j ↦ ?_⟩⟩)
  have h1 : KappaSock (Cardinal.lift.{w} (Cardinal.aleph0 : Cardinal.{u})) (X j) (I j) :=
    (hp j).some.liftCardinal'
  have h2 : KappaSock (Cardinal.aleph0 : Cardinal.{max w u}) (X j) (I j) := by
    simpa only [Cardinal.lift_aleph0] using h1
  exact h2.uliftIndex'

private lemma isKappaLong_prod {κ : Cardinal.{w}} {I₁ : Type v} {I₂ : Type v'}
    [LE I₁] [LE I₂] (h₁ : Order.IsKappaLong κ I₁) (h₂ : Order.IsKappaLong κ I₂) :
    Order.IsKappaLong κ (I₁ × I₂) := by
  intro C hC
  have hfst : Cardinal.lift.{w, v} #(Prod.fst '' C) ≤ Cardinal.lift.{v, w} κ := by
    have himg : Cardinal.lift.{w} (Cardinal.lift.{max v v', v} #(Prod.fst '' C)) ≤
        Cardinal.lift.{w} (Cardinal.lift.{v, max v v'} #C) :=
      Cardinal.lift_le.mpr Cardinal.mk_image_le_lift
    have himg' : Cardinal.lift.{max v v' w, v} #(Prod.fst '' C) ≤
        Cardinal.lift.{max v w, max v v'} #C := by
      simpa [Cardinal.lift_lift, Cardinal.lift_umax] using himg
    have hC' : Cardinal.lift.{max v w, max v v'} #C ≤ Cardinal.lift.{max v v', w} κ := by
      simpa [Cardinal.lift_lift, Cardinal.lift_umax] using Cardinal.lift_le.{v}.mpr hC
    rw [← Cardinal.lift_le.{max v v'}]
    simpa [Cardinal.lift_lift, Cardinal.lift_umax] using himg'.trans hC'
  have hsnd : Cardinal.lift.{w, v'} #(Prod.snd '' C) ≤ Cardinal.lift.{v', w} κ := by
    have himg : Cardinal.lift.{w} (Cardinal.lift.{max v v', v'} #(Prod.snd '' C)) ≤
        Cardinal.lift.{w} (Cardinal.lift.{v', max v v'} #C) :=
      Cardinal.lift_le.mpr Cardinal.mk_image_le_lift
    have himg' : Cardinal.lift.{max v v' w, v'} #(Prod.snd '' C) ≤
        Cardinal.lift.{max v' w, max v v'} #C := by
      simpa [Cardinal.lift_lift, Cardinal.lift_umax] using himg
    have hC' : Cardinal.lift.{max v' w, max v v'} #C ≤ Cardinal.lift.{max v v', w} κ := by
      simpa [Cardinal.lift_lift, Cardinal.lift_umax] using Cardinal.lift_le.{v'}.mpr hC
    rw [← Cardinal.lift_le.{max v v'}]
    simpa [Cardinal.lift_lift, Cardinal.lift_umax] using himg'.trans hC'
  obtain ⟨u₁, hu₁⟩ := h₁ (Prod.fst '' C) hfst
  obtain ⟨u₂, hu₂⟩ := h₂ (Prod.snd '' C) hsnd
  exact ⟨(u₁, u₂), fun p hp ↦ ⟨hu₁ (Set.mem_image_of_mem Prod.fst hp),
    hu₂ (Set.mem_image_of_mem Prod.snd hp)⟩⟩

private lemma isOmegaCpo_prod {I₁ : Type v} {I₂ : Type v'} [Preorder I₁] [Preorder I₂]
    (h₁ : Order.IsOmegaCpo I₁) (h₂ : Order.IsOmegaCpo I₂) :
    Order.IsOmegaCpo (I₁ × I₂) := by
  intro α hα
  obtain ⟨γ₁, hγ₁⟩ := h₁ (fun n ↦ (α n).1) (fun _ _ h ↦ (hα h).1)
  obtain ⟨γ₂, hγ₂⟩ := h₂ (fun n ↦ (α n).2) (fun _ _ h ↦ (hα h).2)
  refine ⟨(γ₁, γ₂), isLUB_prod.mpr ⟨?_, ?_⟩⟩
  · simpa only [← Set.range_comp, Function.comp_def] using hγ₁
  · simpa only [← Set.range_comp, Function.comp_def] using hγ₂

private lemma tendsto_sum_nhds_iff {ι X₁ X₂ Y : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]
    {l : Filter ι} {f : ι → C(X₁ ⊕ X₂, Y)} {g : C(X₁ ⊕ X₂, Y)} :
    Tendsto f l (𝓝 g) ↔
      Tendsto (fun i ↦ (f i).comp ⟨Sum.inl, continuous_inl⟩) l
          (𝓝 (g.comp ⟨Sum.inl, continuous_inl⟩)) ∧
        Tendsto (fun i ↦ (f i).comp ⟨Sum.inr, continuous_inr⟩) l
          (𝓝 (g.comp ⟨Sum.inr, continuous_inr⟩)) := by
  constructor
  · intro h
    exact ⟨((ContinuousMap.continuous_precomp ⟨Sum.inl, continuous_inl⟩).tendsto g).comp h,
      ((ContinuousMap.continuous_precomp ⟨Sum.inr, continuous_inr⟩).tendsto g).comp h⟩
  · rintro ⟨h₁, h₂⟩
    rw [ContinuousMap.tendsto_nhds_compactOpen] at h₁ h₂ ⊢
    intro K hK U hU hKU
    have hK₁ : IsCompact (Sum.inl ⁻¹' K) := IsClosedEmbedding.inl.isCompact_preimage hK
    have hK₂ : IsCompact (Sum.inr ⁻¹' K) := IsClosedEmbedding.inr.isCompact_preimage hK
    have hg₁ : MapsTo (g.comp ⟨Sum.inl, continuous_inl⟩) (Sum.inl ⁻¹' K) U :=
      fun x hx ↦ hKU hx
    have hg₂ : MapsTo (g.comp ⟨Sum.inr, continuous_inr⟩) (Sum.inr ⁻¹' K) U :=
      fun y hy ↦ hKU hy
    filter_upwards [h₁ _ hK₁ U hU hg₁, h₂ _ hK₂ U hU hg₂] with i hi₁ hi₂ z hz
    cases z with
    | inl x => exact hi₁ hz
    | inr y => exact hi₂ hz

namespace KappaSock

/-- Binary disjoint union of two `κ`-socks indexed by `I₁ × I₂`. -/
def sum {κ : Cardinal.{w}} {X₁ : Type u} {X₂ : Type u'}
    [TopologicalSpace X₁] [TopologicalSpace X₂] {I₁ : Type v} {I₂ : Type v'}
    [PartialOrder I₁] [PartialOrder I₂]
    (p₁ : KappaSock κ X₁ I₁) (p₂ : KappaSock κ X₂ I₂) :
    KappaSock κ (X₁ ⊕ X₂) (I₁ × I₂) where
  toFun α :=
    ⟨Sum.map (p₁.toFun α.1) (p₂.toFun α.2),
      (p₁.toFun α.1).continuous.sumMap (p₂.toFun α.2).continuous⟩
  isKappaLong := isKappaLong_prod p₁.isKappaLong p₂.isKappaLong
  isOmegaCpo := isOmegaCpo_prod p₁.isOmegaCpo p₂.isOmegaCpo
  idempotent α := by
    ext x
    cases x with
    | inl x₁ => simp [p₁.apply_apply]
    | inr x₂ => simp [p₂.apply_apply]
  isCompact_range α := by
    have hrange :
        Set.range (Sum.map (p₁.toFun α.1) (p₂.toFun α.2)) =
          (Sum.inl '' p₁.compactSet α.1) ∪ (Sum.inr '' p₂.compactSet α.2) := by
      ext z
      cases z with
      | inl x₁ =>
        constructor
        · rintro ⟨a | b, ha⟩
          · exact Or.inl ⟨x₁, (p₁.mem_compactSet_iff _ _).mpr ⟨a, Sum.inl.inj ha⟩, rfl⟩
          · simp at ha
        · rintro (⟨y, hy, hyx⟩ | ⟨y, _, hyx⟩)
          · obtain ⟨a, rfl⟩ := (p₁.mem_compactSet_iff _ _).mp hy
            exact ⟨Sum.inl a, by simpa using hyx⟩
          · simp at hyx
      | inr x₂ =>
        constructor
        · rintro ⟨a | b, hb⟩
          · simp at hb
          · exact Or.inr ⟨x₂, (p₂.mem_compactSet_iff _ _).mpr ⟨b, Sum.inr.inj hb⟩, rfl⟩
        · rintro (⟨y, _, hyx⟩ | ⟨y, hy, hyx⟩)
          · simp at hyx
          · obtain ⟨b, rfl⟩ := (p₂.mem_compactSet_iff _ _).mp hy
            exact ⟨Sum.inr b, by simpa using hyx⟩
    change IsCompact (Set.range (Sum.map (p₁.toFun α.1) (p₂.toFun α.2)))
    rw [hrange]
    exact ((p₁.isCompact_compactSet α.1).image continuous_inl).union
      ((p₂.isCompact_compactSet α.2).image continuous_inr)
  comp_le h := by
    ext x
    cases x with
    | inl x₁ => simp [p₁.apply_apply_of_le h.1 x₁]
    | inr x₂ => simp [p₂.apply_apply_of_le h.2 x₂]
  cofinal_compacts K hK := by
    obtain ⟨α₁, hα₁⟩ := p₁.cofinal_compacts _ (IsClosedEmbedding.inl.isCompact_preimage hK)
    obtain ⟨α₂, hα₂⟩ := p₂.cofinal_compacts _ (IsClosedEmbedding.inr.isCompact_preimage hK)
    refine ⟨(α₁, α₂), fun z hz ↦ ?_⟩
    cases z with
    | inl x₁ =>
      obtain ⟨y₁, hy₁⟩ := hα₁ hz
      exact ⟨Sum.inl y₁, by simp [hy₁]⟩
    | inr x₂ =>
      obtain ⟨y₂, hy₂⟩ := hα₂ hz
      exact ⟨Sum.inr y₂, by simp [hy₂]⟩
  tendsto_isLUB s hs γ hγ := by
    rw [tendsto_sum_nhds_iff]
    have hγprod := isLUB_prod.mp hγ
    have hγ₁ : IsLUB (Set.range fun k ↦ (s k).1) γ.1 := by
      simpa only [← Set.range_comp, Function.comp_def] using hγprod.1
    have hγ₂ : IsLUB (Set.range fun k ↦ (s k).2) γ.2 := by
      simpa only [← Set.range_comp, Function.comp_def] using hγprod.2
    have hl : ∀ α : I₁ × I₂,
        (⟨Sum.map (p₁.toFun α.1) (p₂.toFun α.2),
            (p₁.toFun α.1).continuous.sumMap (p₂.toFun α.2).continuous⟩ :
            C(X₁ ⊕ X₂, X₁ ⊕ X₂)).comp ⟨Sum.inl, continuous_inl⟩ =
          (⟨Sum.inl, continuous_inl⟩ : C(X₁, X₁ ⊕ X₂)).comp (p₁.toFun α.1) := fun _ ↦ rfl
    have hr : ∀ α : I₁ × I₂,
        (⟨Sum.map (p₁.toFun α.1) (p₂.toFun α.2),
            (p₁.toFun α.1).continuous.sumMap (p₂.toFun α.2).continuous⟩ :
            C(X₁ ⊕ X₂, X₁ ⊕ X₂)).comp ⟨Sum.inr, continuous_inr⟩ =
          (⟨Sum.inr, continuous_inr⟩ : C(X₂, X₁ ⊕ X₂)).comp (p₂.toFun α.2) := fun _ ↦ rfl
    simp_rw [hl, hr]
    exact ⟨((ContinuousMap.continuous_postcomp
        (⟨Sum.inl, continuous_inl⟩ : C(X₁, X₁ ⊕ X₂))).tendsto _).comp
        (p₁.tendsto_isLUB (fun k ↦ (s k).1) (fun _ _ h ↦ (hs h).1) γ.1 hγ₁),
      ((ContinuousMap.continuous_postcomp
        (⟨Sum.inr, continuous_inr⟩ : C(X₂, X₁ ⊕ X₂))).tendsto _).comp
        (p₂.tendsto_isLUB (fun k ↦ (s k).2) (fun _ _ h ↦ (hs h).2) γ.2 hγ₂)⟩

/-- Definitional unfolding of `(KappaSock.sum p₁ p₂).toFun α`. -/
lemma sum_toFun_def {κ : Cardinal.{w}} {X₁ : Type u} {X₂ : Type u'}
    [TopologicalSpace X₁] [TopologicalSpace X₂] {I₁ : Type v} {I₂ : Type v'}
    [PartialOrder I₁] [PartialOrder I₂]
    (p₁ : KappaSock κ X₁ I₁) (p₂ : KappaSock κ X₂ I₂) (α : I₁ × I₂) :
    (KappaSock.sum p₁ p₂).toFun α =
      ⟨Sum.map (p₁.toFun α.1) (p₂.toFun α.2),
        (p₁.toFun α.1).continuous.sumMap (p₂.toFun α.2).continuous⟩ := by
  unfold KappaSock.sum
  rfl

/-- Evaluation of `KappaSock.sum` on `Sum.inl`. -/
@[simp, grind =]
theorem sum_apply_inl {κ : Cardinal.{w}} {X₁ : Type u} {X₂ : Type u'}
    [TopologicalSpace X₁] [TopologicalSpace X₂] {I₁ : Type v} {I₂ : Type v'}
    [PartialOrder I₁] [PartialOrder I₂]
    (p₁ : KappaSock κ X₁ I₁) (p₂ : KappaSock κ X₂ I₂) (α : I₁ × I₂) (x : X₁) :
    (KappaSock.sum p₁ p₂).toFun α (Sum.inl x) = Sum.inl (p₁.toFun α.1 x) := by
  unfold KappaSock.sum
  rfl

/-- Evaluation of `KappaSock.sum` on `Sum.inr`. -/
@[simp, grind =]
theorem sum_apply_inr {κ : Cardinal.{w}} {X₁ : Type u} {X₂ : Type u'}
    [TopologicalSpace X₁] [TopologicalSpace X₂] {I₁ : Type v} {I₂ : Type v'}
    [PartialOrder I₁] [PartialOrder I₂]
    (p₁ : KappaSock κ X₁ I₁) (p₂ : KappaSock κ X₂ I₂) (α : I₁ × I₂) (y : X₂) :
    (KappaSock.sum p₁ p₂).toFun α (Sum.inr y) = Sum.inr (p₂.toFun α.2 y) := by
  unfold KappaSock.sum
  rfl

/-- Compact image characterization for `KappaSock.sum`. -/
theorem sum_compactSet {κ : Cardinal.{w}} {X₁ : Type u} {X₂ : Type u'}
    [TopologicalSpace X₁] [TopologicalSpace X₂] {I₁ : Type v} {I₂ : Type v'}
    [PartialOrder I₁] [PartialOrder I₂]
    (p₁ : KappaSock κ X₁ I₁) (p₂ : KappaSock κ X₂ I₂) (α : I₁ × I₂) :
    (KappaSock.sum p₁ p₂).compactSet α =
      (Sum.inl '' p₁.compactSet α.1) ∪ (Sum.inr '' p₂.compactSet α.2) := by
  ext z
  cases z with
  | inl x₁ =>
    constructor
    · rintro h
      obtain ⟨a | b, ha⟩ := (mem_compactSet_iff _ _ _).mp h
      · have ha' : (Sum.inl (p₁.toFun α.1 a) : X₁ ⊕ X₂) = Sum.inl x₁ := by
          simpa only [sum_apply_inl] using ha
        exact Or.inl ⟨x₁, (p₁.mem_compactSet_iff _ _).mpr ⟨a, Sum.inl.inj ha'⟩, rfl⟩
      · simp at ha
    · rintro (⟨y, hy, hyx⟩ | ⟨y, _, hyx⟩)
      · obtain ⟨a, rfl⟩ := (p₁.mem_compactSet_iff _ _).mp hy
        exact (mem_compactSet_iff _ _ _).mpr ⟨Sum.inl a, by simpa using hyx⟩
      · simp at hyx
  | inr x₂ =>
    constructor
    · rintro h
      obtain ⟨a | b, hb⟩ := (mem_compactSet_iff _ _ _).mp h
      · simp at hb
      · have hb' : (Sum.inr (p₂.toFun α.2 b) : X₁ ⊕ X₂) = Sum.inr x₂ := by
          simpa only [sum_apply_inr] using hb
        exact Or.inr ⟨x₂, (p₂.mem_compactSet_iff _ _).mpr ⟨b, Sum.inr.inj hb'⟩, rfl⟩
    · rintro (⟨y, _, hyx⟩ | ⟨y, hy, hyx⟩)
      · simp at hyx
      · obtain ⟨b, rfl⟩ := (p₂.mem_compactSet_iff _ _).mp hy
        exact (mem_compactSet_iff _ _ _).mpr ⟨Sum.inr b, by simpa using hyx⟩

end KappaSock

/-- Same-universe binary disjoint unions preserve `HasKappaSock`. -/
theorem HasKappaSock.sum {κ : Cardinal.{u}} {X₁ X₂ : Type u}
    [TopologicalSpace X₁] [TopologicalSpace X₂]
    (h₁ : HasKappaSock κ X₁) (h₂ : HasKappaSock κ X₂) :
    HasKappaSock κ (X₁ ⊕ X₂) := by
  rcases (hasKappaSock_iff.mp h₁) with ⟨I₁, _, ⟨p₁⟩⟩
  rcases (hasKappaSock_iff.mp h₂) with ⟨I₂, _, ⟨p₂⟩⟩
  exact hasKappaSock_iff.mpr ⟨I₁ × I₂, inferInstance, ⟨KappaSock.sum p₁ p₂⟩⟩

/-- Cross-universe binary disjoint unions preserve `HasSock`. -/
theorem HasSock.sum {X₁ : Type u} {X₂ : Type u'} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (h₁ : HasSock X₁) (h₂ : HasSock X₂) :
    HasSock (X₁ ⊕ X₂) := by
  rcases (hasKappaSock_iff.mp (hasSock_iff.mp h₁)) with ⟨I₁, _, ⟨p₁⟩⟩
  rcases (hasKappaSock_iff.mp (hasSock_iff.mp h₂)) with ⟨I₂, _, ⟨p₂⟩⟩
  have h1 : KappaSock (Cardinal.lift.{u'} (Cardinal.aleph0 : Cardinal.{u})) X₁ I₁ :=
    p₁.liftCardinal'
  have p₁' : KappaSock (Cardinal.aleph0 : Cardinal.{max u u'}) X₁ (ULift.{u'} I₁) := by
    have h1' : KappaSock (Cardinal.aleph0 : Cardinal.{max u u'}) X₁ I₁ := by
      simpa only [Cardinal.lift_aleph0] using h1
    exact h1'.uliftIndex'
  have h2 : KappaSock (Cardinal.lift.{u} (Cardinal.aleph0 : Cardinal.{u'})) X₂ I₂ :=
    p₂.liftCardinal'
  have p₂' : KappaSock (Cardinal.aleph0 : Cardinal.{max u u'}) X₂ (ULift.{u} I₂) := by
    have h2' : KappaSock (Cardinal.aleph0 : Cardinal.{max u u'}) X₂ I₂ := by
      simpa only [Cardinal.lift_aleph0] using h2
    exact h2'.uliftIndex'
  exact hasSock_of_kappaSock (KappaSock.sum p₁' p₂')

end Coprod

/-! ### 2. $k$-Covering Maps and Quotients (`basic:prop:kw`, `basic:prop:sock-quotient`) -/

section Quotient

/-- Monotonicity of compact weight under continuous $k$-covering maps into Hausdorff spaces. -/
theorem basic_prop_kw {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} (hf : Continuous f) (hcov : IsKCoveringMap f) :
    Cardinal.lift.{u, v} (compactWeight Y) ≤ Cardinal.lift.{v, u} (compactWeight X) :=
  TopologicalSpace.compactWeight_le_of_isKCoveringMap hf hcov

/-- Same-universe specialization of `basic_prop_kw`. -/
theorem basic_prop_kw' {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (hcov : IsKCoveringMap f) :
    compactWeight Y ≤ compactWeight X :=
  TopologicalSpace.compactWeight_le_of_isKCoveringMap' hf hcov

/-- Descent of a `κ`-sock along a $k$-covering quotient map `q : C(X, Y)` onto a Hausdorff space
`Y`, when `q ∘ p_α` is constant on the fibers of `q` for every `α`. -/
noncomputable def quotientSock {κ : Cardinal.{w}} {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {I : Type v} [PartialOrder I]
    (q : C(X, Y)) (hq_quot : IsQuotientMap q) (hq_cov : IsKCoveringMap q)
    (p : KappaSock κ X I)
    (hconst : ∀ α : I, ∀ x₁ x₂ : X, q x₁ = q x₂ → q (p.toFun α x₁) = q (p.toFun α x₂)) :
    KappaSock κ Y I where
  toFun α := hq_quot.lift (q.comp (p.toFun α)) fun _ _ h ↦ hconst α _ _ h
  isKappaLong := p.isKappaLong
  isOmegaCpo := p.isOmegaCpo
  idempotent α := by
    let f := hq_quot.lift (q.comp (p.toFun α)) (fun _ _ h ↦ hconst α _ _ h)
    have hcomp : f.comp q = q.comp (p.toFun α) :=
      hq_quot.lift_comp (q.comp (p.toFun α)) (fun _ _ h ↦ hconst α _ _ h)
    have hpt : ∀ x : X, f (q x) = q (p.toFun α x) := fun x ↦ DFunLike.congr_fun hcomp x
    ext y
    obtain ⟨x, rfl⟩ := hq_quot.surjective y
    change f (f (q x)) = f (q x)
    rw [hpt x, hpt (p.toFun α x), p.apply_apply α x]
  isCompact_range α := by
    let f := hq_quot.lift (q.comp (p.toFun α)) (fun _ _ h ↦ hconst α _ _ h)
    have hcomp : f.comp q = q.comp (p.toFun α) :=
      hq_quot.lift_comp (q.comp (p.toFun α)) (fun _ _ h ↦ hconst α _ _ h)
    have hpt : ∀ x : X, f (q x) = q (p.toFun α x) := fun x ↦ DFunLike.congr_fun hcomp x
    have hrange : Set.range f = q '' p.compactSet α := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨x, rfl⟩ := hq_quot.surjective z
        exact ⟨p.toFun α x, (p.mem_compactSet_iff α _).mpr ⟨x, rfl⟩, (hpt x).symm⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨x, rfl⟩ := (p.mem_compactSet_iff α z).mp hz
        exact ⟨q x, hpt x⟩
    change IsCompact (Set.range f)
    rw [hrange]
    exact (p.isCompact_compactSet α).image q.continuous
  comp_le {α β} h := by
    let fα := hq_quot.lift (q.comp (p.toFun α)) (fun _ _ h' ↦ hconst α _ _ h')
    let fβ := hq_quot.lift (q.comp (p.toFun β)) (fun _ _ h' ↦ hconst β _ _ h')
    have hcompα : fα.comp q = q.comp (p.toFun α) :=
      hq_quot.lift_comp (q.comp (p.toFun α)) (fun _ _ h' ↦ hconst α _ _ h')
    have hcompβ : fβ.comp q = q.comp (p.toFun β) :=
      hq_quot.lift_comp (q.comp (p.toFun β)) (fun _ _ h' ↦ hconst β _ _ h')
    have hptα : ∀ x : X, fα (q x) = q (p.toFun α x) := fun x ↦ DFunLike.congr_fun hcompα x
    have hptβ : ∀ x : X, fβ (q x) = q (p.toFun β x) := fun x ↦ DFunLike.congr_fun hcompβ x
    ext y
    obtain ⟨x, rfl⟩ := hq_quot.surjective y
    change fβ (fα (q x)) = fα (q x)
    rw [hptα x, hptβ (p.toFun α x), p.apply_apply_of_le h x]
  cofinal_compacts C hC := by
    obtain ⟨K, hKc, hCK⟩ := hq_cov hC
    obtain ⟨α, hKα⟩ := p.cofinal_compacts K hKc
    let f := hq_quot.lift (q.comp (p.toFun α)) (fun _ _ h ↦ hconst α _ _ h)
    have hcomp : f.comp q = q.comp (p.toFun α) :=
      hq_quot.lift_comp (q.comp (p.toFun α)) (fun _ _ h ↦ hconst α _ _ h)
    have hpt : ∀ x : X, f (q x) = q (p.toFun α x) := fun x ↦ DFunLike.congr_fun hcomp x
    refine ⟨α, hCK.trans fun y hy ↦ ?_⟩
    obtain ⟨x, hxK, rfl⟩ := hy
    obtain ⟨z, hz⟩ := hKα hxK
    change q x ∈ Set.range f
    exact ⟨q z, by rw [hpt z, hz]⟩
  tendsto_isLUB s hs γ hγ := by
    let ptilde : I → C(Y, Y) := fun α ↦
      hq_quot.lift (q.comp (p.toFun α)) fun _ _ h ↦ hconst α _ _ h
    have hptilde_comp : ∀ α : I, (ptilde α).comp q = q.comp (p.toFun α) := fun α ↦
      hq_quot.lift_comp (q.comp (p.toFun α)) fun _ _ h ↦ hconst α _ _ h
    let Ktilde : Set Y := q '' p.compactSet γ
    have hmem : ∀ {α : I}, α ≤ γ → ∀ y : Y, ptilde α y ∈ Ktilde := by
      intro α hαγ y
      obtain ⟨x, rfl⟩ := hq_quot.surjective y
      have hval : ptilde α (q x) = q (p.toFun α x) := DFunLike.congr_fun (hptilde_comp α) x
      rw [hval]
      exact ⟨p.toFun α x, p.apply_mem_compactSet_of_le hαγ x, rfl⟩
    let qK : C(↥(p.compactSet γ), ↥Ktilde) :=
      ⟨fun x ↦ ⟨q x.1, Set.mem_image_of_mem q x.2⟩,
        (q.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have htendX :
        Tendsto
          (fun k ↦ qK.comp (codRestrictMap (p.toFun (s k)) (p.compactSet γ)
            (p.apply_mem_compactSet_of_le (hγ.1 ⟨k, rfl⟩))))
          atTop
          (𝓝 (qK.comp (codRestrictMap (p.toFun γ) (p.compactSet γ)
            (fun x ↦ p.apply_mem_compactSet_of_le le_rfl x)))) :=
      ((ContinuousMap.continuous_postcomp qK).tendsto _).comp
        (p.tendsto_codRestrict_isLUB s hs γ hγ)
    have heq_left : ∀ (α : I) (hα : α ≤ γ),
        qK.comp (codRestrictMap (p.toFun α) (p.compactSet γ) (p.apply_mem_compactSet_of_le hα)) =
          (codRestrictMap (ptilde α) Ktilde (hmem hα)).comp q := by
      intro α hα
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      simp only [ContinuousMap.comp_apply, codRestrictMap_apply, qK, ContinuousMap.coe_mk]
      exact (DFunLike.congr_fun (hptilde_comp α) x).symm
    have htendComp :
        Tendsto
          (fun k ↦ (codRestrictMap (ptilde (s k)) Ktilde (hmem (hγ.1 ⟨k, rfl⟩))).comp q)
          atTop
          (𝓝 ((codRestrictMap (ptilde γ) Ktilde (hmem le_rfl)).comp q)) := by
      have hseq :
          (fun k ↦ (codRestrictMap (ptilde (s k)) Ktilde (hmem (hγ.1 ⟨k, rfl⟩))).comp q) =
            (fun k ↦ qK.comp (codRestrictMap (p.toFun (s k)) (p.compactSet γ)
              (p.apply_mem_compactSet_of_le (hγ.1 ⟨k, rfl⟩)))) := by
        funext k
        exact (heq_left (s k) (hγ.1 ⟨k, rfl⟩)).symm
      rw [hseq, ← heq_left γ le_rfl]
      exact htendX
    have htendYK :
        Tendsto
          (fun k ↦ codRestrictMap (ptilde (s k)) Ktilde (hmem (hγ.1 ⟨k, rfl⟩)))
          atTop
          (𝓝 (codRestrictMap (ptilde γ) Ktilde (hmem le_rfl))) := by
      rw [ContinuousMap.tendsto_nhds_compactOpen]
      intro C hC U hU hCU
      obtain ⟨K, hKc, hCK⟩ := hq_cov hC
      have hK'c : IsCompact (K ∩ q ⁻¹' C) :=
        hKc.inter_right (hC.isClosed.preimage q.continuous)
      have hK'U : MapsTo ((codRestrictMap (ptilde γ) Ktilde (hmem le_rfl)).comp q)
          (K ∩ q ⁻¹' C) U := fun x hx ↦ hCU hx.2
      filter_upwards [(ContinuousMap.tendsto_nhds_compactOpen.mp htendComp)
        (K ∩ q ⁻¹' C) hK'c U hU hK'U] with k hk y hy
      obtain ⟨x, hxK, rfl⟩ := hCK hy
      exact hk ⟨hxK, hy⟩
    exact (tendsto_codRestrictMap_iff _ _).mp htendYK

/-- Definitional unfolding of `(quotientSock q hq_quot hq_cov p hconst).toFun α`. -/
lemma quotientSock_toFun_def {κ : Cardinal.{w}} {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {I : Type v} [PartialOrder I]
    (q : C(X, Y)) (hq_quot : IsQuotientMap q) (hq_cov : IsKCoveringMap q)
    (p : KappaSock κ X I)
    (hconst : ∀ α : I, ∀ x₁ x₂ : X, q x₁ = q x₂ → q (p.toFun α x₁) = q (p.toFun α x₂))
    (α : I) :
    (quotientSock q hq_quot hq_cov p hconst).toFun α =
      hq_quot.lift (q.comp (p.toFun α)) fun _ _ h ↦ hconst α _ _ h := by
  unfold quotientSock
  rfl

/-- Commutativity of the quotient-sock square: `p̃_α ∘ q = q ∘ p_α`. -/
theorem quotientSock_comp_quot {κ : Cardinal.{w}} {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {I : Type v} [PartialOrder I]
    (q : C(X, Y)) (hq_quot : IsQuotientMap q) (hq_cov : IsKCoveringMap q)
    (p : KappaSock κ X I)
    (hconst : ∀ α : I, ∀ x₁ x₂ : X, q x₁ = q x₂ → q (p.toFun α x₁) = q (p.toFun α x₂))
    (α : I) :
    ((quotientSock q hq_quot hq_cov p hconst).toFun α).comp q = q.comp (p.toFun α) := by
  rw [quotientSock_toFun_def]
  exact hq_quot.lift_comp (q.comp (p.toFun α)) fun _ _ h ↦ hconst α _ _ h

/-- Pointwise evaluation of `quotientSock` on points in the image of `q`. -/
@[simp, grind =]
theorem quotientSock_apply {κ : Cardinal.{w}} {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {I : Type v} [PartialOrder I]
    (q : C(X, Y)) (hq_quot : IsQuotientMap q) (hq_cov : IsKCoveringMap q)
    (p : KappaSock κ X I)
    (hconst : ∀ α : I, ∀ x₁ x₂ : X, q x₁ = q x₂ → q (p.toFun α x₁) = q (p.toFun α x₂))
    (α : I) (x : X) :
    (quotientSock q hq_quot hq_cov p hconst).toFun α (q x) = q (p.toFun α x) :=
  DFunLike.congr_fun (quotientSock_comp_quot q hq_quot hq_cov p hconst α) x

/-- Compact image characterization for `quotientSock`. -/
theorem quotientSock_compactSet {κ : Cardinal.{w}} {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {I : Type v} [PartialOrder I]
    (q : C(X, Y)) (hq_quot : IsQuotientMap q) (hq_cov : IsKCoveringMap q)
    (p : KappaSock κ X I)
    (hconst : ∀ α : I, ∀ x₁ x₂ : X, q x₁ = q x₂ → q (p.toFun α x₁) = q (p.toFun α x₂))
    (α : I) :
    (quotientSock q hq_quot hq_cov p hconst).compactSet α = q '' p.compactSet α := by
  ext y
  simp only [KappaSock.mem_compactSet_iff, Set.mem_image]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := hq_quot.surjective z
    exact ⟨p.toFun α x, ⟨x, rfl⟩, (quotientSock_apply q hq_quot hq_cov p hconst α x).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨q x, quotientSock_apply q hq_quot hq_cov p hconst α x⟩

/-- Characterization of when a `κ`-sock descends along a $k$-covering quotient map onto a
Hausdorff space. -/
theorem basic_prop_sock_quotient {κ : Cardinal.{w}} {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {I : Type v} [PartialOrder I]
    (q : C(X, Y)) (hq_quot : IsQuotientMap q) (hq_cov : IsKCoveringMap q)
    (p : KappaSock κ X I) :
    (∀ α : I, ∀ x₁ x₂ : X, q x₁ = q x₂ → q (p.toFun α x₁) = q (p.toFun α x₂)) ↔
      ∃! ptilde : KappaSock κ Y I, ∀ α : I, (ptilde.toFun α).comp q = q.comp (p.toFun α) := by
  constructor
  · intro hconst
    refine ⟨quotientSock q hq_quot hq_cov p hconst,
      quotientSock_comp_quot q hq_quot hq_cov p hconst, fun p' hp' ↦ ?_⟩
    refine KappaSock.ext fun α ↦ ?_
    ext y
    obtain ⟨x, rfl⟩ := hq_quot.surjective y
    exact (DFunLike.congr_fun (hp' α) x).trans
      (quotientSock_apply q hq_quot hq_cov p hconst α x).symm
  · rintro ⟨ptilde, hptilde, _⟩ α x₁ x₂ hx
    have h1 := DFunLike.congr_fun (hptilde α) x₁
    have h2 := DFunLike.congr_fun (hptilde α) x₂
    change ptilde.toFun α (q x₁) = q (p.toFun α x₁) at h1
    change ptilde.toFun α (q x₂) = q (p.toFun α x₂) at h2
    rw [← h1, ← h2, hx]

end Quotient

/-! ### 3. Products (`basic:prop:sock-prod`) -/

section Prod

/-- Compact weight bounds for nonempty products of nonempty spaces. -/
theorem basic_prop_sock_prod_a {J : Type w} [Nonempty J] (X : J → Type u)
    [∀ j, TopologicalSpace (X j)] [∀ j, Nonempty (X j)] :
    (⨆ j : J, Cardinal.lift.{w, u} (compactWeight (X j))) ≤ compactWeight (∀ j : J, X j) ∧
      compactWeight (∀ j : J, X j) ≤
        Cardinal.lift.{u, w} #J * ⨆ j : J, Cardinal.lift.{w, u} (compactWeight (X j)) :=
  ⟨TopologicalSpace.le_compactWeight_pi X, TopologicalSpace.compactWeight_pi_le X⟩

/-- Same-universe specialization of `basic_prop_sock_prod_a`. -/
theorem basic_prop_sock_prod_a' {J : Type u} [Nonempty J] (X : J → Type u)
    [∀ j, TopologicalSpace (X j)] [∀ j, Nonempty (X j)] :
    (⨆ j : J, compactWeight (X j)) ≤ compactWeight (∀ j : J, X j) ∧
      compactWeight (∀ j : J, X j) ≤ #J * ⨆ j : J, compactWeight (X j) :=
  ⟨TopologicalSpace.le_compactWeight_pi' X, TopologicalSpace.compactWeight_pi_le' X⟩

/-- Boundary counterexample showing that `[Nonempty J]` cannot be dropped in
`basic_prop_sock_prod_a`: for `J = Empty`, the empty product is a singleton with compact weight
`ℵ₀`, whereas `#Empty = 0` makes the upper bound `0`. -/
theorem basic_prop_sock_prod_a_counterexample_empty :
    ¬ (compactWeight (∀ j : Empty, (fun _ : Empty ↦ PUnit.{1}) j) ≤
        Cardinal.lift.{0, 0} #Empty *
          ⨆ _ : Empty, Cardinal.lift.{0, 0} (compactWeight PUnit.{1})) := by
  have hkw : compactWeight (∀ j : Empty, (fun _ : Empty ↦ PUnit.{1}) j) = Cardinal.aleph0 :=
    compactWeight_eq_aleph0_of_secondCountableTopology _
  rw [hkw]
  simp

private lemma tendsto_pi_nhds_iff {ι A : Type*} {J : Type*} {Y : J → Type*}
    [TopologicalSpace A] [RegularSpace A] [∀ j, TopologicalSpace (Y j)]
    {l : Filter ι} {f : ι → C(A, ∀ j, Y j)} {g : C(A, ∀ j, Y j)} :
    Tendsto f l (𝓝 g) ↔
      ∀ j : J, Tendsto (fun i ↦ (ContinuousMap.eval j).comp (f i)) l
        (𝓝 ((ContinuousMap.eval j).comp g)) := by
  constructor
  · intro h j
    exact ((ContinuousMap.continuous_postcomp (ContinuousMap.eval j)).tendsto g).comp h
  · intro h
    rw [ContinuousMap.tendsto_nhds_compactOpen]
    intro K hK U hU hKU
    have hpt : ∀ x : ↥K, ∃ (C : Set A) (s : Finset J) (V : ∀ j, Set (Y j)),
        C ∈ 𝓝 x.1 ∧ IsClosed C ∧ (∀ j ∈ s, IsOpen (V j)) ∧
          (s : Set J).pi V ⊆ U ∧ C ⊆ g ⁻¹' ((s : Set J).pi V) := by
      rintro ⟨x, hx⟩
      obtain ⟨s, V, hV, hsU⟩ := isOpen_pi_iff.mp hU (g x) (hKU hx)
      have hVo : ∀ j ∈ s, IsOpen (V j) := fun j hj ↦ (hV j hj).1
      have hgx : g x ∈ (s : Set J).pi V := fun j hj ↦ (hV j hj).2
      have hVopen : IsOpen ((s : Set J).pi V) := isOpen_set_pi s.finite_toSet hVo
      have hpre : g ⁻¹' ((s : Set J).pi V) ∈ 𝓝 x :=
        g.continuous.continuousAt.preimage_mem_nhds (hVopen.mem_nhds hgx)
      obtain ⟨C, ⟨hCmem, hCclosed⟩, hCsub⟩ := (closed_nhds_basis x).mem_iff.mp hpre
      exact ⟨C, s, V, hCmem, hCclosed, hVo, hsU, hCsub⟩
    choose C s V hCmem hCclosed hVo hsU hCsub using hpt
    have hKcov : K ⊆ ⋃ x : ↥K, interior (C x) := fun y hy ↦
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.mpr (hCmem ⟨y, hy⟩)⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : ↥K ↦ interior (C x))
      (fun _ ↦ isOpen_interior) hKcov
    have hev : ∀ᶠ i in l, ∀ x ∈ t, ∀ j ∈ s x,
        MapsTo ((ContinuousMap.eval j).comp (f i)) (K ∩ C x) (V x j) := by
      refine (Filter.eventually_all_finset t).mpr fun x _ ↦
        (Filter.eventually_all_finset (s x)).mpr fun j hj ↦ ?_
      have hmaps : MapsTo ((ContinuousMap.eval j).comp g) (K ∩ C x) (V x j) :=
        fun y hy ↦ hCsub x hy.2 j hj
      exact (ContinuousMap.tendsto_nhds_compactOpen.mp (h j))
        (K ∩ C x) (hK.inter_right (hCclosed x)) (V x j) (hVo x j hj) hmaps
    filter_upwards [hev] with i hi y hy
    obtain ⟨x, hxt, hyO⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact hsU x fun j hj ↦ hi x hxt j hj ⟨hy, interior_subset hyO⟩

namespace KappaSock

/-- Arbitrary product of `κ`-socks on regular spaces indexed by the coordinatewise product poset
`∀ j, I j`. -/
def pi {κ : Cardinal.{w}} {J : Type w'} {X : J → Type u}
    [∀ j, TopologicalSpace (X j)] [∀ j, RegularSpace (X j)]
    {I : J → Type v} [∀ j, PartialOrder (I j)]
    (p : ∀ j : J, KappaSock κ (X j) (I j)) :
    KappaSock κ (∀ j : J, X j) (∀ j : J, I j) where
  toFun α :=
    ⟨fun x j ↦ (p j).toFun (α j) (x j),
      continuous_pi fun j ↦ ((p j).toFun (α j)).continuous.comp (continuous_apply j)⟩
  isKappaLong := Pi.isKappaLong fun j ↦ (p j).isKappaLong
  isOmegaCpo := Pi.isOmegaCpo fun j ↦ (p j).isOmegaCpo
  idempotent α := by
    ext x j
    exact (p j).apply_apply (α j) (x j)
  isCompact_range α := by
    have hrange :
        Set.range (fun x : ∀ j : J, X j ↦ fun j : J ↦ (p j).toFun (α j) (x j)) =
          Set.univ.pi fun j ↦ (p j).compactSet (α j) := by
      ext y
      simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, forall_const,
        KappaSock.mem_compactSet_iff]
      constructor
      · rintro ⟨x, rfl⟩ j
        exact ⟨x j, rfl⟩
      · intro h
        choose x hx using h
        exact ⟨x, funext hx⟩
    change IsCompact (Set.range (fun x : ∀ j : J, X j ↦ fun j : J ↦ (p j).toFun (α j) (x j)))
    rw [hrange]
    exact isCompact_univ_pi fun j ↦ (p j).isCompact_compactSet (α j)
  comp_le h := by
    ext x j
    exact (p j).apply_apply_of_le (h j) (x j)
  cofinal_compacts K hK := by
    have hKj : ∀ j : J, ∃ αj : I j, (Function.eval j '' K) ⊆ Set.range ((p j).toFun αj) :=
      fun j ↦ (p j).cofinal_compacts _ (hK.image (continuous_apply j))
    choose α hα using hKj
    refine ⟨α, fun x hx ↦ ?_⟩
    have hcoord : ∀ j : J, ∃ yj : X j, (p j).toFun (α j) yj = x j :=
      fun j ↦ hα j (Set.mem_image_of_mem (Function.eval j) hx)
    choose y hy using hcoord
    exact ⟨y, funext hy⟩
  tendsto_isLUB s hs γ hγ := by
    rw [tendsto_pi_nhds_iff]
    intro j
    have hγj : IsLUB (Set.range fun k ↦ s k j) (γ j) := by
      have hpi := isLUB_pi.mp hγ j
      rwa [← Set.range_comp, Function.comp_def] at hpi
    have hcomp : ∀ α : ∀ i, I i,
        (ContinuousMap.eval j).comp
            (⟨fun x i ↦ (p i).toFun (α i) (x i),
              continuous_pi fun i ↦ ((p i).toFun (α i)).continuous.comp (continuous_apply i)⟩ :
              C(∀ i, X i, ∀ i, X i)) =
          ((p j).toFun (α j)).comp (ContinuousMap.eval j) := fun _ ↦ rfl
    have hseq : (fun k ↦ (ContinuousMap.eval j).comp
        (⟨fun x i ↦ (p i).toFun (s k i) (x i),
          continuous_pi fun i ↦ ((p i).toFun (s k i)).continuous.comp (continuous_apply i)⟩ :
          C(∀ i, X i, ∀ i, X i))) =
        fun k ↦ ((p j).toFun (s k j)).comp (ContinuousMap.eval j) := funext fun k ↦ hcomp (s k)
    rw [hseq, hcomp γ]
    exact ((ContinuousMap.continuous_precomp (ContinuousMap.eval j)).tendsto _).comp
      ((p j).tendsto_isLUB (fun k ↦ s k j) (fun _ _ h ↦ hs h j) (γ j) hγj)

/-- Definitional unfolding of `(KappaSock.pi p).toFun α`. -/
lemma pi_toFun_def {κ : Cardinal.{w}} {J : Type w'} {X : J → Type u}
    [∀ j, TopologicalSpace (X j)] [∀ j, RegularSpace (X j)]
    {I : J → Type v} [∀ j, PartialOrder (I j)]
    (p : ∀ j : J, KappaSock κ (X j) (I j)) (α : ∀ j : J, I j) :
    (KappaSock.pi p).toFun α =
      ⟨fun x j ↦ (p j).toFun (α j) (x j),
        continuous_pi fun j ↦ ((p j).toFun (α j)).continuous.comp (continuous_apply j)⟩ := by
  unfold KappaSock.pi
  rfl

/-- Pointwise evaluation of `KappaSock.pi`. -/
@[simp, grind =]
theorem pi_apply {κ : Cardinal.{w}} {J : Type w'} {X : J → Type u}
    [∀ j, TopologicalSpace (X j)] [∀ j, RegularSpace (X j)]
    {I : J → Type v} [∀ j, PartialOrder (I j)]
    (p : ∀ j : J, KappaSock κ (X j) (I j)) (α : ∀ j : J, I j) (x : ∀ j : J, X j) (j : J) :
    (KappaSock.pi p).toFun α x j = (p j).toFun (α j) (x j) := by
  unfold KappaSock.pi
  rfl

/-- Compact image characterization for `KappaSock.pi`. -/
theorem pi_compactSet {κ : Cardinal.{w}} {J : Type w'} {X : J → Type u}
    [∀ j, TopologicalSpace (X j)] [∀ j, RegularSpace (X j)]
    {I : J → Type v} [∀ j, PartialOrder (I j)]
    (p : ∀ j : J, KappaSock κ (X j) (I j)) (α : ∀ j : J, I j) :
    (KappaSock.pi p).compactSet α = Set.univ.pi fun j ↦ (p j).compactSet (α j) := by
  ext y
  simp only [mem_compactSet_iff, Set.mem_pi, Set.mem_univ, forall_const]
  constructor
  · rintro ⟨x, rfl⟩ j
    exact ⟨x j, rfl⟩
  · intro h
    choose x hx using h
    exact ⟨x, funext fun j ↦ by simp [hx j]⟩

end KappaSock

/-- Arbitrary products of Tychonoff spaces preserve `HasKappaSock`. -/
theorem basic_prop_sock_prod_b {κ : Cardinal.{u}} {J : Type u} (X : J → Type u)
    [∀ j, TopologicalSpace (X j)] [∀ j, T35Space (X j)]
    (h : ∀ j, HasKappaSock κ (X j)) :
    HasKappaSock κ (∀ j : J, X j) := by
  have h' : ∀ j : J, ∃ (I : Type u) (_ : PartialOrder I), Nonempty (KappaSock κ (X j) I) :=
    fun j ↦ hasKappaSock_iff.mp (h j)
  choose I hI hp using h'
  exact hasKappaSock_iff.mpr ⟨∀ j, I j, inferInstance, ⟨KappaSock.pi fun j ↦ (hp j).some⟩⟩

/-- Cross-universe preservation of `HasSock` under arbitrary products of regular spaces. -/
theorem HasSock.pi {J : Type w} (X : J → Type u)
    [∀ j, TopologicalSpace (X j)] [∀ j, RegularSpace (X j)]
    (h : ∀ j, HasSock (X j)) :
    HasSock (∀ j : J, X j) := by
  have h' : ∀ j : J, ∃ (I : Type u) (_ : PartialOrder I),
      Nonempty (KappaSock (Cardinal.aleph0 : Cardinal.{u}) (X j) I) :=
    fun j ↦ hasKappaSock_iff.mp (hasSock_iff.mp (h j))
  choose I hI hp using h'
  refine hasSock_iff.mpr
    (hasKappaSock_iff.mpr ⟨∀ j, ULift.{w} (I j), inferInstance, ⟨KappaSock.pi fun j ↦ ?_⟩⟩)
  have h1 : KappaSock (Cardinal.lift.{w} (Cardinal.aleph0 : Cardinal.{u})) (X j) (I j) :=
    (hp j).some.liftCardinal'
  have h2 : KappaSock (Cardinal.aleph0 : Cardinal.{max w u}) (X j) (I j) := by
    simpa only [Cardinal.lift_aleph0] using h1
  exact h2.uliftIndex'

section TendstoProd

private lemma tendsto_prod_nhds_iff {ι A : Type*} {X : Type u} {Y : Type u'}
    [TopologicalSpace A] [RegularSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    {l : Filter ι} {f : ι → C(A, X × Y)} {g : C(A, X × Y)} :
    Tendsto f l (𝓝 g) ↔
      Tendsto (fun i ↦ ContinuousMap.fst.comp (f i)) l (𝓝 (ContinuousMap.fst.comp g)) ∧
        Tendsto (fun i ↦ ContinuousMap.snd.comp (f i)) l (𝓝 (ContinuousMap.snd.comp g)) := by
  constructor
  · intro h
    exact ⟨((ContinuousMap.continuous_postcomp ContinuousMap.fst).tendsto g).comp h,
      ((ContinuousMap.continuous_postcomp ContinuousMap.snd).tendsto g).comp h⟩
  · rintro ⟨hfst, hsnd⟩
    rw [ContinuousMap.tendsto_nhds_compactOpen]
    intro K hK U hU hKU
    have hpt : ∀ x : ↥K, ∃ (C : Set A) (V : Set X) (W : Set Y),
        C ∈ 𝓝 x.1 ∧ IsClosed C ∧ IsOpen V ∧ IsOpen W ∧
          V ×ˢ W ⊆ U ∧ C ⊆ g ⁻¹' (V ×ˢ W) := by
      rintro ⟨x, hx⟩
      obtain ⟨V, W, hVo, hWo, hgxV, hgxW, hVWU⟩ :=
        isOpen_prod_iff.mp hU (g x).1 (g x).2 (hKU hx)
      have hpre : g ⁻¹' (V ×ˢ W) ∈ 𝓝 x :=
        g.continuous.continuousAt.preimage_mem_nhds ((hVo.prod hWo).mem_nhds ⟨hgxV, hgxW⟩)
      obtain ⟨C, ⟨hCmem, hCclosed⟩, hCsub⟩ := (closed_nhds_basis x).mem_iff.mp hpre
      exact ⟨C, V, W, hCmem, hCclosed, hVo, hWo, hVWU, hCsub⟩
    choose C V W hCmem hCclosed hVo hWo hVWU hCsub using hpt
    have hKcov : K ⊆ ⋃ x : ↥K, interior (C x) := fun y hy ↦
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.mpr (hCmem ⟨y, hy⟩)⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : ↥K ↦ interior (C x))
      (fun _ ↦ isOpen_interior) hKcov
    have hev : ∀ᶠ i in l, ∀ x ∈ t,
        MapsTo (ContinuousMap.fst.comp (f i)) (K ∩ C x) (V x) ∧
          MapsTo (ContinuousMap.snd.comp (f i)) (K ∩ C x) (W x) := by
      refine (Filter.eventually_all_finset t).mpr fun x _ ↦ ?_
      have hmaps1 : MapsTo (ContinuousMap.fst.comp g) (K ∩ C x) (V x) :=
        fun y hy ↦ (hCsub x hy.2).1
      have hmaps2 : MapsTo (ContinuousMap.snd.comp g) (K ∩ C x) (W x) :=
        fun y hy ↦ (hCsub x hy.2).2
      exact ((ContinuousMap.tendsto_nhds_compactOpen.mp hfst)
          (K ∩ C x) (hK.inter_right (hCclosed x)) (V x) (hVo x) hmaps1).and
        ((ContinuousMap.tendsto_nhds_compactOpen.mp hsnd)
          (K ∩ C x) (hK.inter_right (hCclosed x)) (W x) (hWo x) hmaps2)
    filter_upwards [hev] with i hi y hy
    obtain ⟨x, hxt, hyO⟩ := Set.mem_iUnion₂.mp (ht hy)
    have hyKC : y ∈ K ∩ C x := ⟨hy, interior_subset hyO⟩
    exact hVWU x ⟨(hi x hxt).1 hyKC, (hi x hxt).2 hyKC⟩

end TendstoProd

namespace KappaSock

/-- Binary product of two `κ`-socks on regular spaces indexed by `I × I'`. -/
def prod {κ : Cardinal.{w}} {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [RegularSpace Y]
    {I : Type v} {I' : Type v'} [PartialOrder I] [PartialOrder I']
    (p : KappaSock κ X I) (q : KappaSock κ Y I') :
    KappaSock κ (X × Y) (I × I') where
  toFun α :=
    ⟨Prod.map (p.toFun α.1) (q.toFun α.2),
      (p.toFun α.1).continuous.prodMap (q.toFun α.2).continuous⟩
  isKappaLong := isKappaLong_prod p.isKappaLong q.isKappaLong
  isOmegaCpo := isOmegaCpo_prod p.isOmegaCpo q.isOmegaCpo
  idempotent α := by
    ext ⟨x, y⟩ <;> simp [p.apply_apply, q.apply_apply]
  isCompact_range α := by
    have hrange :
        Set.range (Prod.map (p.toFun α.1) (q.toFun α.2)) =
          p.compactSet α.1 ×ˢ q.compactSet α.2 := by
      ext ⟨x, y⟩
      simp only [Set.mem_range, Prod.exists, Prod.map_apply, Prod.mk.injEq, Set.mem_prod,
        KappaSock.mem_compactSet_iff]
      exact ⟨fun ⟨a, b, ha, hb⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a, b, ha, hb⟩⟩
    change IsCompact (Set.range (Prod.map (p.toFun α.1) (q.toFun α.2)))
    rw [hrange]
    exact (p.isCompact_compactSet α.1).prod (q.isCompact_compactSet α.2)
  comp_le h := by
    ext ⟨x, y⟩ <;> simp [p.apply_apply_of_le h.1, q.apply_apply_of_le h.2]
  cofinal_compacts K hK := by
    obtain ⟨α₁, hα₁⟩ := p.cofinal_compacts _ (hK.image continuous_fst)
    obtain ⟨α₂, hα₂⟩ := q.cofinal_compacts _ (hK.image continuous_snd)
    refine ⟨(α₁, α₂), fun ⟨x, y⟩ hxy ↦ ?_⟩
    obtain ⟨a, ha⟩ := hα₁ (Set.mem_image_of_mem Prod.fst hxy)
    obtain ⟨b, hb⟩ := hα₂ (Set.mem_image_of_mem Prod.snd hxy)
    exact ⟨(a, b), by simp [ha, hb]⟩
  tendsto_isLUB s hs γ hγ := by
    rw [tendsto_prod_nhds_iff]
    have hγprod := isLUB_prod.mp hγ
    have hγ₁ : IsLUB (Set.range fun k ↦ (s k).1) γ.1 := by
      simpa only [← Set.range_comp, Function.comp_def] using hγprod.1
    have hγ₂ : IsLUB (Set.range fun k ↦ (s k).2) γ.2 := by
      simpa only [← Set.range_comp, Function.comp_def] using hγprod.2
    have hfst : ∀ α : I × I',
        ContinuousMap.fst.comp
            (⟨Prod.map (p.toFun α.1) (q.toFun α.2),
              (p.toFun α.1).continuous.prodMap (q.toFun α.2).continuous⟩ :
              C(X × Y, X × Y)) =
          (p.toFun α.1).comp ContinuousMap.fst := fun _ ↦ rfl
    have hsnd : ∀ α : I × I',
        ContinuousMap.snd.comp
            (⟨Prod.map (p.toFun α.1) (q.toFun α.2),
              (p.toFun α.1).continuous.prodMap (q.toFun α.2).continuous⟩ :
              C(X × Y, X × Y)) =
          (q.toFun α.2).comp ContinuousMap.snd := fun _ ↦ rfl
    simp_rw [hfst, hsnd]
    exact ⟨((ContinuousMap.continuous_precomp (ContinuousMap.fst : C(X × Y, X))).tendsto _).comp
        (p.tendsto_isLUB (fun k ↦ (s k).1) (fun _ _ h ↦ (hs h).1) γ.1 hγ₁),
      ((ContinuousMap.continuous_precomp (ContinuousMap.snd : C(X × Y, Y))).tendsto _).comp
        (q.tendsto_isLUB (fun k ↦ (s k).2) (fun _ _ h ↦ (hs h).2) γ.2 hγ₂)⟩

/-- Definitional unfolding of `(KappaSock.prod p q).toFun α`. -/
lemma prod_toFun_def {κ : Cardinal.{w}} {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [RegularSpace Y]
    {I : Type v} {I' : Type v'} [PartialOrder I] [PartialOrder I']
    (p : KappaSock κ X I) (q : KappaSock κ Y I') (α : I × I') :
    (KappaSock.prod p q).toFun α =
      ⟨Prod.map (p.toFun α.1) (q.toFun α.2),
        (p.toFun α.1).continuous.prodMap (q.toFun α.2).continuous⟩ := by
  unfold KappaSock.prod
  rfl

/-- Pointwise evaluation of `KappaSock.prod`. -/
@[simp, grind =]
theorem prod_apply {κ : Cardinal.{w}} {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [RegularSpace Y]
    {I : Type v} {I' : Type v'} [PartialOrder I] [PartialOrder I']
    (p : KappaSock κ X I) (q : KappaSock κ Y I') (α : I × I') (z : X × Y) :
    (KappaSock.prod p q).toFun α z = (p.toFun α.1 z.1, q.toFun α.2 z.2) := by
  unfold KappaSock.prod
  rfl

/-- Compact image characterization for `KappaSock.prod`. -/
theorem prod_compactSet {κ : Cardinal.{w}} {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [RegularSpace Y]
    {I : Type v} {I' : Type v'} [PartialOrder I] [PartialOrder I']
    (p : KappaSock κ X I) (q : KappaSock κ Y I') (α : I × I') :
    (KappaSock.prod p q).compactSet α = p.compactSet α.1 ×ˢ q.compactSet α.2 := by
  ext ⟨x, y⟩
  simp only [mem_compactSet_iff, Prod.exists, prod_apply, Prod.mk.injEq, Set.mem_prod]
  exact ⟨fun ⟨a, b, ha, hb⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a, b, ha, hb⟩⟩

end KappaSock

/-- Same-universe binary products of regular spaces preserve `HasKappaSock`. -/
theorem HasKappaSock.prod {κ : Cardinal.{u}} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [RegularSpace Y]
    (hX : HasKappaSock κ X) (hY : HasKappaSock κ Y) :
    HasKappaSock κ (X × Y) := by
  rcases (hasKappaSock_iff.mp hX) with ⟨I, _, ⟨p⟩⟩
  rcases (hasKappaSock_iff.mp hY) with ⟨I', _, ⟨q⟩⟩
  exact hasKappaSock_iff.mpr ⟨I × I', inferInstance, ⟨KappaSock.prod p q⟩⟩

/-- Cross-universe binary products of regular spaces preserve `HasSock`. -/
theorem HasSock.prod {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [RegularSpace Y]
    (hX : HasSock X) (hY : HasSock Y) :
    HasSock (X × Y) := by
  rcases (hasKappaSock_iff.mp (hasSock_iff.mp hX)) with ⟨I, _, ⟨p⟩⟩
  rcases (hasKappaSock_iff.mp (hasSock_iff.mp hY)) with ⟨I', _, ⟨q⟩⟩
  have h1 : KappaSock (Cardinal.lift.{u'} (Cardinal.aleph0 : Cardinal.{u})) X I :=
    p.liftCardinal'
  have p' : KappaSock (Cardinal.aleph0 : Cardinal.{max u u'}) X (ULift.{u'} I) := by
    have h1' : KappaSock (Cardinal.aleph0 : Cardinal.{max u u'}) X I := by
      simpa only [Cardinal.lift_aleph0] using h1
    exact h1'.uliftIndex'
  have h2 : KappaSock (Cardinal.lift.{u} (Cardinal.aleph0 : Cardinal.{u'})) Y I' :=
    q.liftCardinal'
  have q' : KappaSock (Cardinal.aleph0 : Cardinal.{max u u'}) Y (ULift.{u} I') := by
    have h2' : KappaSock (Cardinal.aleph0 : Cardinal.{max u u'}) Y I' := by
      simpa only [Cardinal.lift_aleph0] using h2
    exact h2'.uliftIndex'
  exact hasSock_of_kappaSock (KappaSock.prod p' q')

/-- Finite powers `Fin n → X` of a regular space preserve `HasKappaSock`. -/
theorem HasKappaSock.piFin (n : ℕ) {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] [RegularSpace X] (hX : HasKappaSock κ X) :
    HasKappaSock κ (Fin n → X) := by
  rcases (hasKappaSock_iff.mp hX) with ⟨I, _, ⟨p⟩⟩
  exact hasKappaSock_iff.mpr ⟨Fin n → I, inferInstance, ⟨KappaSock.pi fun _ : Fin n ↦ p⟩⟩

/-- Finite powers `Fin n → X` of a regular space preserve `HasSock`. -/
theorem HasSock.piFin (n : ℕ) {X : Type u} [TopologicalSpace X] [RegularSpace X]
    (hX : HasSock X) :
    HasSock (Fin n → X) :=
  hasSock_iff.mpr (HasKappaSock.piFin n (hasSock_iff.mp hX))

end Prod

end Papers.arxiv_2109_02092
