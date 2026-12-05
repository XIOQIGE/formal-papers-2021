/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Abate, "Multipoint Julia theorems",
   arXiv:2101.03559, https://arxiv.org/abs/2101.03559, DOI: https://doi.org/10.4171/rlm/950.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AngularDerivative
public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Mathlib.Analysis.Analytic.Order

import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification

/-!
# Finite Blaschke Products and Elementary Factorization

Formalizes holomorphic automorphisms of the unit disc `Metric.ball (0 : ℂ) 1`, finite Blaschke
products of degree `d ≥ 0`, zero-multiplicity counting on `Metric.ball (0 : ℂ) 1`, unimodular
nontangential boundary limits, and the explicit factorization into elementary Blaschke factors,
proved under standard Lean axioms.

## Main declarations

* `IsDiscAut`, `isDiscAut_iff_exists_blaschkeProduct`:
  holomorphic automorphisms of `Metric.ball (0 : ℂ) 1` and their classification as degree-`1`
  Blaschke products.
* `IsClosedDiscBlaschke`, `discZeroCount`,
  `IsBlaschkeOfDegree`, `IsFiniteBlaschke`,
  `IsBlaschkeOfDegree.eq_of_isBlaschkeOfDegree`,
  `hasNontangentialLimit_of_isClosedDiscBlaschke`:
  finite Blaschke products, zero-multiplicity degree uniqueness, and unimodular nontangential
  boundary limits.
* `isBlaschkeOfDegree_iff_exists_blaschkeProduct`,
  `isBlaschkeOfDegree_iff_exists_fin_prod`,
  `isBlaschkeOfDegree_zero_iff`,
  `isBlaschkeOfDegree_one_iff_isDiscAut`,
  `IsBlaschkeOfDegree.comp_isDiscAut`,
  `IsBlaschkeOfDegree.mul`,
  `blaschkeOfDegree_zero_not_mapsTo_ball`:
  factorization into elementary Blaschke factors, degree-`0` and degree-`1` characterizations,
  right-composition with disc automorphisms, additivity under multiplication, and the degree-`0`
  self-map sharpness witness.

## Source correspondence

Corresponds to Section 2 of Marco Abate, *Multipoint Julia theorems* (`arXiv:2101.03559`):

* `\label{def:I.2.Blaschke}`: `IsClosedDiscBlaschke`,
  `discZeroCount`, `IsBlaschkeOfDegree`,
  `IsFiniteBlaschke`, `finite_zeros_of_isClosedDiscBlaschke`.
* `\label{th:I.2.Blaschke}` and `\label{eq:1.B}`:
  `isBlaschkeOfDegree_iff_exists_blaschkeProduct`,
  `isBlaschkeOfDegree_iff_exists_fin_prod`,
  `isBlaschkeOfDegree_one_iff_isDiscAut`,
  `IsBlaschkeOfDegree.comp_isDiscAut`,
  `IsBlaschkeOfDegree.mul`.

## Formalization notes

* `\label{def:I.2.Blaschke}` and `\label{th:I.2.Blaschke}` (`arXiv:2101.03559`): the text
  requires `B` to map `Metric.ball (0 : ℂ) 1` into itself while defining degree-`0` Blaschke
  products to be unimodular constants (whose image lies on `Metric.sphere (0 : ℂ) 1`, outside
  `Metric.ball (0 : ℂ) 1`). Here `IsClosedDiscBlaschke` uses continuity on
  `Metric.closedBall (0 : ℂ) 1`, holomorphicity on `Metric.ball (0 : ℂ) 1`, and boundary values
  in `Metric.sphere (0 : ℂ) 1`, which yields `MapsTo B (ball 0 1) (ball 0 1)` precisely when
  `1 ≤ d` (see `blaschkeOfDegree_zero_not_mapsTo_ball`).
-/

public section

namespace Papers.arxiv_2101_03559

open Complex Filter Metric Set
open scoped ComplexConjugate Topology

/-! ### Section 1: Unit-Disc Automorphisms -/

section DiscAut

/-- A function `f : ℂ → ℂ` is a **holomorphic automorphism of the unit disc** if it is complex
differentiable on `Metric.ball (0 : ℂ) 1` and maps `Metric.ball (0 : ℂ) 1` bijectively onto
itself. -/
def IsDiscAut (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ BijOn f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)

/-- Defining formula for `IsDiscAut`. -/
theorem isDiscAut_def (f : ℂ → ℂ) :
    IsDiscAut f =
      (DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ BijOn f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) := by
  rfl

/-- Characterization of `IsDiscAut`. -/
@[simp, grind =]
theorem isDiscAut_iff {f : ℂ → ℂ} :
    IsDiscAut f ↔
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ BijOn f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  Iff.rfl

/-- `IsDiscAut` depends only on the values of the map on `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiscAut.congr {f g : ℂ → ℂ} (hf : IsDiscAut f) (hfg : EqOn f g (ball (0 : ℂ) 1)) :
    IsDiscAut g :=
  ⟨hf.1.congr hfg.symm, hf.2.congr hfg⟩

/-- A unit-disc automorphism is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiscAut.differentiableOn {f : ℂ → ℂ} (hf : IsDiscAut f) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  hf.1

/-- A unit-disc automorphism maps `Metric.ball (0 : ℂ) 1` into itself. -/
theorem IsDiscAut.mapsTo {f : ℂ → ℂ} (hf : IsDiscAut f) :
    MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  hf.2.mapsTo

/-- Positive witness: the identity map is a unit-disc automorphism. -/
theorem isDiscAut_id : IsDiscAut id :=
  ⟨differentiableOn_id, bijOn_id _⟩

/-- Composition of two unit-disc automorphisms is a unit-disc automorphism. -/
theorem IsDiscAut.comp {f g : ℂ → ℂ} (hf : IsDiscAut f) (hg : IsDiscAut g) :
    IsDiscAut (f ∘ g) :=
  ⟨hf.1.comp hg.1 hg.2.mapsTo, hf.2.comp hg.2⟩

/-- Every elementary Blaschke factor `Complex.blaschkeFactor w` with `w ∈ Metric.ball (0 : ℂ) 1`
is a unit-disc automorphism. -/
theorem isDiscAut_blaschkeFactor {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    IsDiscAut (Complex.blaschkeFactor w) := by
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hsub : ball (0 : ℂ) 1 ⊆ {z : ℂ | starRingEnd ℂ w * z ≠ 1} := fun z hz ↦
    Complex.closedBall_subset_setOf_conj_mul_ne_one
      (Complex.isUnitDiscBlaschkeZeros_singleton.mpr hw') (ball_subset_closedBall hz) w
      (Multiset.mem_singleton_self w)
  refine ⟨(Complex.analyticOnNhd_blaschkeFactor w).differentiableOn.mono hsub, ?_⟩
  refine TauCeti.bijOn_ball_of_unitDiscEquiv
    (TauCeti.unitDiscMoebiusEquiv (Complex.UnitDisc.mk w hw')) fun z ↦ ?_
  rw [TauCeti.unitDiscMoebiusEquiv_apply]
  exact Complex.coe_unitDiscMoebius_eq_blaschkeFactor (Complex.UnitDisc.mk w hw') z

/-- Every singleton Blaschke product `Complex.blaschkeProduct u {w}` with `u : Circle` and
`w ∈ Metric.ball (0 : ℂ) 1` is a unit-disc automorphism. -/
theorem isDiscAut_blaschkeProduct_singleton (u : Circle) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    IsDiscAut (Complex.blaschkeProduct u {w}) := by
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hA : Complex.IsUnitDiscBlaschkeZeros ({w} : Multiset ℂ) :=
    Complex.isUnitDiscBlaschkeZeros_singleton.mpr hw'
  refine ⟨Complex.differentiableOn_blaschkeProduct_ball u hA, ?_⟩
  exact TauCeti.bijOn_ball_of_unitDiscEquiv
    (TauCeti.unitDiscStandardAutomorphismEquiv u (Complex.UnitDisc.mk w hw')) fun z ↦
    Complex.coe_unitDiscStandardAutomorphismEquiv_eq_blaschkeProduct u
      (Complex.UnitDisc.mk w hw') z

/-- **Classification of unit-disc automorphisms**: a map `f : ℂ → ℂ` is a holomorphic
automorphism of `Metric.ball (0 : ℂ) 1` if and only if it agrees on `Metric.ball (0 : ℂ) 1` with
`Complex.blaschkeProduct u {a}` for some `u : Circle` and `a ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isDiscAut_iff_exists_blaschkeProduct {f : ℂ → ℂ} :
    IsDiscAut f ↔
      ∃ (u : Circle) (a : ℂ), a ∈ ball (0 : ℂ) 1 ∧
        EqOn f (Complex.blaschkeProduct u {a}) (ball (0 : ℂ) 1) := by
  constructor
  · intro hf
    set g : ℂ → ℂ := Function.invFunOn f (ball (0 : ℂ) 1)
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := by
      simpa [g, hf.2.image_eq] using hf.1.invFunOn isOpen_ball hf.2.injOn
    have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
      rw [← hf.2.image_eq] at hw
      exact Function.invFunOn_mem hw
    have hgf : LeftInvOn g f (ball (0 : ℂ) 1) := hf.2.injOn.leftInvOn_invFunOn
    have hfg : RightInvOn g f (ball (0 : ℂ) 1) := fun w hw ↦
      Function.invFunOn_eq (hf.2.surjOn hw)
    obtain ⟨u, a, _, hform⟩ :=
      TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
        hf.1 hg_diff hf.2.mapsTo hg_maps hgf hfg
    refine ⟨u, (a : ℂ), mem_ball_zero_iff.mpr a.norm_lt_one, fun z hz ↦ ?_⟩
    lift z to Complex.UnitDisc using mem_ball_zero_iff.mp hz
    exact (hform z).trans
      (Complex.coe_unitDiscStandardAutomorphismEquiv_eq_blaschkeProduct u a z)
  · rintro ⟨u, a, ha, hfa⟩
    exact (isDiscAut_blaschkeProduct_singleton u ha).congr hfa.symm

end DiscAut

/-! ### Section 2: Finite Blaschke Products and Zero Multiplicity -/

section FiniteBlaschkeDefs

/-- A function `B : ℂ → ℂ` is a **closed-disc Blaschke map** if it is continuous on
`Metric.closedBall (0 : ℂ) 1`, complex differentiable on `Metric.ball (0 : ℂ) 1`, and maps
`Metric.sphere (0 : ℂ) 1` into `Metric.sphere (0 : ℂ) 1`. -/
def IsClosedDiscBlaschke (B : ℂ → ℂ) : Prop :=
  ContinuousOn B (closedBall (0 : ℂ) 1) ∧
    DifferentiableOn ℂ B (ball (0 : ℂ) 1) ∧
    MapsTo B (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1)

/-- Defining formula for `IsClosedDiscBlaschke`. -/
theorem isClosedDiscBlaschke_def (B : ℂ → ℂ) :
    IsClosedDiscBlaschke B =
      (ContinuousOn B (closedBall (0 : ℂ) 1) ∧
        DifferentiableOn ℂ B (ball (0 : ℂ) 1) ∧
        MapsTo B (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1)) := by
  rfl

/-- Characterization of `IsClosedDiscBlaschke`. -/
@[simp, grind =]
theorem isClosedDiscBlaschke_iff {B : ℂ → ℂ} :
    IsClosedDiscBlaschke B ↔
      ContinuousOn B (closedBall (0 : ℂ) 1) ∧
        DifferentiableOn ℂ B (ball (0 : ℂ) 1) ∧
        MapsTo B (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) :=
  Iff.rfl

/-- A closed-disc Blaschke map is continuous on `Metric.closedBall (0 : ℂ) 1`. -/
theorem IsClosedDiscBlaschke.continuousOn {B : ℂ → ℂ} (hB : IsClosedDiscBlaschke B) :
    ContinuousOn B (closedBall (0 : ℂ) 1) :=
  hB.1

/-- A closed-disc Blaschke map is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsClosedDiscBlaschke.differentiableOn {B : ℂ → ℂ} (hB : IsClosedDiscBlaschke B) :
    DifferentiableOn ℂ B (ball (0 : ℂ) 1) :=
  hB.2.1

/-- A closed-disc Blaschke map carries `Metric.sphere (0 : ℂ) 1` into itself. -/
theorem IsClosedDiscBlaschke.mapsTo_sphere {B : ℂ → ℂ} (hB : IsClosedDiscBlaschke B) :
    MapsTo B (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) :=
  hB.2.2

private lemma not_eqOn_zero_of_isClosedDiscBlaschke {B : ℂ → ℂ} (hB : IsClosedDiscBlaschke B) :
    ¬ EqOn B 0 (ball (0 : ℂ) 1) := by
  intro hzero
  have hcl : EqOn B 0 (closedBall (0 : ℂ) 1) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact hzero.of_subset_closure
      (hB.1.mono (by rw [closure_ball (0 : ℂ) one_ne_zero]))
      continuousOn_const subset_closure Subset.rfl
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr (by norm_num)
  have h1_sph : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr norm_one
  have hnorm : ‖B 1‖ = 1 := mem_sphere_zero_iff_norm.mp (hB.2.2 h1_sph)
  rw [hcl h1, Pi.zero_apply, norm_zero] at hnorm
  norm_num at hnorm

private lemma analyticOrderAt_ne_top_of_isClosedDiscBlaschke {B : ℂ → ℂ}
    (hB : IsClosedDiscBlaschke B) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    analyticOrderAt B z ≠ ⊤ := by
  intro htop
  have hev : ∀ᶠ w in 𝓝 z, B w = 0 := analyticOrderAt_eq_top.mp htop
  have hfreq : ∃ᶠ w in 𝓝[≠] z, B w = 0 := (hev.filter_mono nhdsWithin_le_nhds).frequently
  have hzero : EqOn B 0 (ball (0 : ℂ) 1) :=
    (hB.2.1.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hz hfreq
  exact not_eqOn_zero_of_isClosedDiscBlaschke hB hzero

/-- Every closed-disc Blaschke map has only finitely many zeros in `Metric.ball (0 : ℂ) 1`. -/
theorem finite_zeros_of_isClosedDiscBlaschke {B : ℂ → ℂ} (hB : IsClosedDiscBlaschke B) :
    {z ∈ ball (0 : ℂ) 1 | B z = 0}.Finite := by
  let Z : Set ℂ := {z ∈ closedBall (0 : ℂ) 1 | B z = 0}
  have hZ_sub : {z ∈ ball (0 : ℂ) 1 | B z = 0} ⊆ Z :=
    fun z hz ↦ ⟨ball_subset_closedBall hz.1, hz.2⟩
  refine Set.Finite.subset ?_ hZ_sub
  by_contra hinf
  have hZ_closed : IsClosed Z :=
    hB.1.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
  have hZ_cpt : IsCompact Z :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hZ_closed (fun _ hz ↦ hz.1)
  obtain ⟨z₀, hz₀_mem, hz₀_acc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf hZ_cpt Subset.rfl
  have hz₀_ne_sph : z₀ ∉ sphere (0 : ℂ) 1 := by
    intro hs
    have hnorm : ‖B z₀‖ = 1 := mem_sphere_zero_iff_norm.mp (hB.2.2 hs)
    rw [hz₀_mem.2, norm_zero] at hnorm
    norm_num at hnorm
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := by
    have hlt : ‖z₀‖ < 1 :=
      (mem_closedBall_zero_iff.mp hz₀_mem.1).lt_of_ne
        (fun heq ↦ hz₀_ne_sph (mem_sphere_zero_iff_norm.mpr heq))
    exact mem_ball_zero_iff.mpr hlt
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, B z = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hz₀_acc
    exact hz₀_acc.mono fun _ hz ↦ hz.2
  have hzero : EqOn B 0 (ball (0 : ℂ) 1) :=
    (hB.2.1.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hz₀_ball hfreq
  exact not_eqOn_zero_of_isClosedDiscBlaschke hB hzero

/-- Total number of zeros of `f : ℂ → ℂ` in `Metric.ball (0 : ℂ) 1`, counted with analytic
multiplicity. -/
noncomputable def discZeroCount (f : ℂ → ℂ) : ℕ :=
  ∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt f z

/-- Defining formula for `discZeroCount`. -/
theorem discZeroCount_def (f : ℂ → ℂ) :
    discZeroCount f = ∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt f z := by
  rfl

/-- `discZeroCount` depends only on the values of the map on `Metric.ball (0 : ℂ) 1`. -/
theorem discZeroCount_congr {f g : ℂ → ℂ} (hfg : EqOn f g (ball (0 : ℂ) 1)) :
    discZeroCount f = discZeroCount g := by
  refine finsum_mem_congr rfl fun z hz ↦ ?_
  have hev : f =ᶠ[𝓝 z] g := Eventually.mono (isOpen_ball.mem_nhds hz) hfg
  simp only [analyticOrderNatAt, analyticOrderAt_congr hev]

private lemma finite_support_analyticOrderNatAt_of_isClosedDiscBlaschke {B : ℂ → ℂ}
    (hB : IsClosedDiscBlaschke B) :
    (ball (0 : ℂ) 1 ∩ Function.support (analyticOrderNatAt B)).Finite := by
  refine (finite_zeros_of_isClosedDiscBlaschke hB).subset fun z hz ↦ ⟨hz.1, ?_⟩
  exact apply_eq_zero_of_analyticOrderNatAt_ne_zero hz.2

/-- A function `f : ℂ → ℂ` is a **Blaschke product of degree `d`** if it agrees on
`Metric.ball (0 : ℂ) 1` with a closed-disc Blaschke map `B` having `discZeroCount B = d`. -/
def IsBlaschkeOfDegree (f : ℂ → ℂ) (d : ℕ) : Prop :=
  ∃ B : ℂ → ℂ, IsClosedDiscBlaschke B ∧ EqOn B f (ball (0 : ℂ) 1) ∧ discZeroCount B = d

/-- Defining formula for `IsBlaschkeOfDegree`. -/
theorem isBlaschkeOfDegree_def (f : ℂ → ℂ) (d : ℕ) :
    IsBlaschkeOfDegree f d =
      (∃ B : ℂ → ℂ, IsClosedDiscBlaschke B ∧ EqOn B f (ball (0 : ℂ) 1) ∧
        discZeroCount B = d) := by
  rfl

/-- Characterization of `IsBlaschkeOfDegree`. -/
@[simp, grind =]
theorem isBlaschkeOfDegree_iff {f : ℂ → ℂ} {d : ℕ} :
    IsBlaschkeOfDegree f d ↔
      ∃ B : ℂ → ℂ, IsClosedDiscBlaschke B ∧ EqOn B f (ball (0 : ℂ) 1) ∧ discZeroCount B = d :=
  Iff.rfl

/-- `IsBlaschkeOfDegree` depends only on the values of the map on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBlaschkeOfDegree.congr {f g : ℂ → ℂ} {d : ℕ}
    (hf : IsBlaschkeOfDegree f d) (hfg : EqOn f g (ball (0 : ℂ) 1)) :
    IsBlaschkeOfDegree g d := by
  obtain ⟨B, hB, hBf, hBd⟩ := hf
  exact ⟨B, hB, hBf.trans hfg, hBd⟩

/-- Any Blaschke product of degree `d` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBlaschkeOfDegree.differentiableOn_ball {f : ℂ → ℂ} {d : ℕ}
    (hf : IsBlaschkeOfDegree f d) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := by
  obtain ⟨B, hB, hBf, _⟩ := hf
  exact hB.2.1.congr hBf.symm

/-- A function `f : ℂ → ℂ` is a **finite Blaschke product** if it is a Blaschke product of some
degree `d : ℕ`. -/
def IsFiniteBlaschke (f : ℂ → ℂ) : Prop :=
  ∃ d : ℕ, IsBlaschkeOfDegree f d

/-- Defining formula for `IsFiniteBlaschke`. -/
theorem isFiniteBlaschke_def (f : ℂ → ℂ) :
    IsFiniteBlaschke f = (∃ d : ℕ, IsBlaschkeOfDegree f d) := by
  rfl

/-- Characterization of `IsFiniteBlaschke`. -/
@[simp, grind =]
theorem isFiniteBlaschke_iff {f : ℂ → ℂ} :
    IsFiniteBlaschke f ↔ ∃ d : ℕ, IsBlaschkeOfDegree f d :=
  Iff.rfl

/-- The degree of a finite Blaschke product is uniquely determined by its values on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsBlaschkeOfDegree.eq_of_isBlaschkeOfDegree {f : ℂ → ℂ} {d₁ d₂ : ℕ}
    (h₁ : IsBlaschkeOfDegree f d₁) (h₂ : IsBlaschkeOfDegree f d₂) : d₁ = d₂ := by
  obtain ⟨B₁, _, hB₁f, hB₁d⟩ := h₁
  obtain ⟨B₂, _, hB₂f, hB₂d⟩ := h₂
  rw [← hB₁d, ← hB₂d]
  exact discZeroCount_congr (hB₁f.trans hB₂f.symm)

/-- A map agreeing on `Metric.ball (0 : ℂ) 1` with a closed-disc Blaschke map `B` has
nontangential boundary limit `B σ ∈ Metric.sphere (0 : ℂ) 1` at every boundary point
`σ ∈ Metric.sphere (0 : ℂ) 1`. -/
theorem hasNontangentialLimit_of_isClosedDiscBlaschke {B f : ℂ → ℂ}
    (hB : IsClosedDiscBlaschke B) (hBf : EqOn B f (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    Complex.HasNontangentialLimit f σ (B σ) ∧ B σ ∈ sphere (0 : ℂ) 1 := by
  refine ⟨Complex.hasNontangentialLimit_iff.mpr fun M _ ↦ ?_, hB.2.2 hσ⟩
  have hcont : Tendsto B (𝓝[closedBall (0 : ℂ) 1] σ) (𝓝 (B σ)) :=
    hB.1 σ (sphere_subset_closedBall hσ)
  have hstolz : Tendsto B (𝓝[Complex.stolzRegion σ M] σ) (𝓝 (B σ)) :=
    hcont.mono_left (nhdsWithin_mono σ fun _ hz ↦
      ball_subset_closedBall (Complex.stolzRegion_subset_ball σ M hz))
  refine hstolz.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact hBf (Complex.stolzRegion_subset_ball σ M hz)

/-- Every finite Blaschke product of degree `d` admits a unique, unimodular nontangential
boundary limit at every point of `Metric.sphere (0 : ℂ) 1`. -/
theorem IsBlaschkeOfDegree.existsUnique_hasNontangentialLimit {f : ℂ → ℂ} {d : ℕ}
    (hf : IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    ∃! η : ℂ, Complex.HasNontangentialLimit f σ η ∧ η ∈ sphere (0 : ℂ) 1 := by
  obtain ⟨B, hB, hBf, _⟩ := hf
  obtain ⟨hlim, hsph⟩ := hasNontangentialLimit_of_isClosedDiscBlaschke hB hBf hσ
  refine ⟨B σ, ⟨hlim, hsph⟩, fun η ⟨hη, _⟩ ↦ ?_⟩
  exact hη.unique (mem_sphere_zero_iff_norm.mp hσ) hlim

/-- Every `IsFiniteBlaschke` map admits a unique, unimodular nontangential boundary limit at
every point of `Metric.sphere (0 : ℂ) 1`. -/
theorem IsFiniteBlaschke.existsUnique_hasNontangentialLimit {f : ℂ → ℂ}
    (hf : IsFiniteBlaschke f) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    ∃! η : ℂ, Complex.HasNontangentialLimit f σ η ∧ η ∈ sphere (0 : ℂ) 1 := by
  obtain ⟨_, hd⟩ := hf
  exact hd.existsUnique_hasNontangentialLimit hσ

end FiniteBlaschkeDefs

/-! ### Section 3: Explicit Factorization, Degree Zero/One, Composition, and Products -/

section BlaschkeFactorization


private lemma analyticAt_blaschkeFactor {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    AnalyticAt ℂ (Complex.blaschkeFactor a) z :=
  Complex.analyticOnNhd_blaschkeFactor a z
    (Complex.closedBall_subset_setOf_conj_mul_ne_one
      (Complex.isUnitDiscBlaschkeZeros_singleton.mpr ha) hz a (Multiset.mem_singleton_self a))

private lemma analyticOrderAt_blaschkeFactor_ne_top {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    analyticOrderAt (Complex.blaschkeFactor a) z ≠ ⊤ := by
  intro htop
  have hev := analyticOrderAt_eq_top.mp htop
  have hfreq : ∃ᶠ w in 𝓝[≠] z, Complex.blaschkeFactor a w = 0 :=
    (hev.filter_mono nhdsWithin_le_nhds).frequently
  have han : AnalyticOnNhd ℂ (Complex.blaschkeFactor a) (ball (0 : ℂ) 1) := fun w hw ↦
    analyticAt_blaschkeFactor ha (ball_subset_closedBall hw)
  have hzero : EqOn (Complex.blaschkeFactor a) 0 (ball (0 : ℂ) 1) :=
    han.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hz hfreq
  have hne_z : ∃ w ∈ ball (0 : ℂ) 1, w ≠ a := by
    by_cases ha0 : a = 0
    · exact ⟨1 / 2, by rw [mem_ball_zero_iff]; norm_num, by rw [ha0]; norm_num⟩
    · exact ⟨0, mem_ball_self one_pos, Ne.symm ha0⟩
  obtain ⟨w, hw, hwa⟩ := hne_z
  have hbw := hzero hw
  rw [Pi.zero_apply, Complex.blaschkeFactor_def] at hbw
  have hden : 1 - starRingEnd ℂ a * w ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hw).le ha
  exact div_ne_zero (sub_ne_zero.mpr hwa) hden hbw

private lemma analyticOrderNatAt_blaschkeFactor {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    analyticOrderNatAt (Complex.blaschkeFactor a) z = if z = a then 1 else 0 := by
  have han : AnalyticAt ℂ (Complex.blaschkeFactor a) z :=
    analyticAt_blaschkeFactor ha (ball_subset_closedBall hz)
  by_cases hza : z = a
  · subst hza
    have hzero : Complex.blaschkeFactor z z = 0 := Complex.blaschkeFactor_self z
    have hden : 1 - starRingEnd ℂ z * z ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha.le ha
    have hd_eq : HasDerivAt (Complex.blaschkeFactor z)
        ((1 - starRingEnd ℂ z * z) / (1 - starRingEnd ℂ z * z) ^ 2) z :=
      (TauCeti.hasDerivAt_unitDiscMoebiusFormula z z hden).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ Complex.blaschkeFactor_def z w)
    have hd_ne : deriv (Complex.blaschkeFactor z) z ≠ 0 := by
      rw [hd_eq.deriv]
      exact div_ne_zero hden (pow_ne_zero 2 hden)
    have hord := han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero hd_ne
    simp [analyticOrderNatAt, hord]
  · have hne : Complex.blaschkeFactor a z ≠ 0 := by
      rw [Complex.blaschkeFactor_def]
      have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp hz).le ha
      exact div_ne_zero (sub_ne_zero.mpr hza) hden
    have hord := han.analyticOrderAt_eq_zero.mpr hne
    simp [analyticOrderNatAt, hord, hza]

private lemma finite_support_analyticOrderNatAt_blaschkeFactor {a : ℂ} (ha : ‖a‖ < 1) :
    (ball (0 : ℂ) 1 ∩ Function.support (analyticOrderNatAt (Complex.blaschkeFactor a))).Finite := by
  refine (finite_singleton a).subset fun z hz ↦ ?_
  have h := analyticOrderNatAt_blaschkeFactor ha hz.1
  by_contra hne
  simp only [mem_singleton_iff] at hne
  rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (hne h')] at h
  exact hz.2 h

private lemma finsum_analyticOrderNatAt_blaschkeFactor {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    (∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt (Complex.blaschkeFactor a) z) = 1 := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hcongr : ∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt (Complex.blaschkeFactor a) z =
      ∑ᶠ z ∈ ball (0 : ℂ) 1, if z = a then (1 : ℕ) else 0 :=
    finsum_mem_congr rfl fun z hz ↦ analyticOrderNatAt_blaschkeFactor ha_lt hz
  rw [hcongr, ← finsum_mem_inter_support, show ball (0 : ℂ) 1 ∩
      Function.support (fun z : ℂ ↦ if z = a then (1 : ℕ) else 0) = {a} by
    ext z
    simp only [mem_inter_iff, Function.mem_support, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not, mem_singleton_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ ha, h⟩⟩, finsum_mem_singleton]
  simp


/-- Any `Complex.blaschkeProduct u A` with zeros in `Metric.ball (0 : ℂ) 1` is a closed-disc
Blaschke map. -/
theorem isClosedDiscBlaschke_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) :
    IsClosedDiscBlaschke (Complex.blaschkeProduct u A) :=
  ⟨(Complex.differentiableOn_blaschkeProduct_closedBall u hA).continuousOn,
    Complex.differentiableOn_blaschkeProduct_ball u hA,
    Complex.mapsTo_blaschkeProduct_sphere u hA⟩

/-- The zero-multiplicity count of a finite Blaschke product `Complex.blaschkeProduct u A` on
`Metric.ball (0 : ℂ) 1` equals `A.card`. -/
theorem discZeroCount_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) :
    discZeroCount (Complex.blaschkeProduct u A) = A.card := by
  induction A using Multiset.induction_on with
  | empty =>
    rw [discZeroCount_def, Multiset.card_zero]
    refine finsum_mem_of_eqOn_zero fun z _ ↦ ?_
    have hfun : Complex.blaschkeProduct u 0 = fun _ ↦ (u : ℂ) := by
      ext w
      exact Complex.blaschkeProduct_zero u w
    rw [hfun]
    have hord : analyticOrderAt (fun _ : ℂ ↦ (u : ℂ)) z = 0 :=
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (u : ℂ)) z).analyticOrderAt_eq_zero.mpr
        (Circle.coe_ne_zero u)
    simp [analyticOrderNatAt, hord]
  | @cons a s ih =>
    have hcons := Complex.isUnitDiscBlaschkeZeros_cons.mp hA
    have ha : ‖a‖ < 1 := hcons.1
    have hs : Complex.IsUnitDiscBlaschkeZeros s := hcons.2
    have hBs : IsClosedDiscBlaschke (Complex.blaschkeProduct u s) :=
      isClosedDiscBlaschke_blaschkeProduct u hs
    have hBcons : Complex.blaschkeProduct u (a ::ₘ s) =
        Complex.blaschkeFactor a * Complex.blaschkeProduct u s := by
      ext z
      exact Complex.blaschkeProduct_cons u a s z
    have hpoint : ∀ z ∈ ball (0 : ℂ) 1,
        analyticOrderNatAt (Complex.blaschkeProduct u (a ::ₘ s)) z =
          analyticOrderNatAt (Complex.blaschkeFactor a) z +
            analyticOrderNatAt (Complex.blaschkeProduct u s) z := by
      intro z hz
      have hfa : AnalyticAt ℂ (Complex.blaschkeFactor a) z :=
        analyticAt_blaschkeFactor ha (ball_subset_closedBall hz)
      have hps : AnalyticAt ℂ (Complex.blaschkeProduct u s) z :=
        Complex.analyticOnNhd_blaschkeProduct_closedBall u hs z (ball_subset_closedBall hz)
      rw [hBcons]
      exact analyticOrderNatAt_mul hfa hps
        (analyticOrderAt_blaschkeFactor_ne_top ha hz)
        (analyticOrderAt_ne_top_of_isClosedDiscBlaschke hBs hz)
    rw [discZeroCount_def, finsum_mem_congr rfl hpoint,
      finsum_mem_add_distrib' (finite_support_analyticOrderNatAt_blaschkeFactor ha)
        (finite_support_analyticOrderNatAt_of_isClosedDiscBlaschke hBs),
      finsum_analyticOrderNatAt_blaschkeFactor (mem_ball_zero_iff.mpr ha),
      ← discZeroCount_def, ih hs, Multiset.card_cons, add_comm]

/-- Every `Complex.blaschkeProduct u A` with unit-disc zeros is a Blaschke product of degree
`A.card`. -/
theorem isBlaschkeOfDegree_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) :
    IsBlaschkeOfDegree (Complex.blaschkeProduct u A) A.card :=
  ⟨Complex.blaschkeProduct u A, isClosedDiscBlaschke_blaschkeProduct u hA,
    eqOn_refl (Complex.blaschkeProduct u A) (ball (0 : ℂ) 1),
    discZeroCount_blaschkeProduct u hA⟩

private lemma isClosedDiscBlaschke_inv_of_no_zeros {B : ℂ → ℂ} (hB : IsClosedDiscBlaschke B)
    (hne : ∀ z ∈ closedBall (0 : ℂ) 1, B z ≠ 0) :
    IsClosedDiscBlaschke (fun z ↦ (B z)⁻¹) := by
  refine ⟨hB.1.inv₀ hne, hB.2.1.inv fun z hz ↦ hne z (ball_subset_closedBall hz), fun z hz ↦ ?_⟩
  rw [mem_sphere_zero_iff_norm, norm_inv, mem_sphere_zero_iff_norm.mp (hB.2.2 hz), inv_one]

private lemma isBlaschkeOfDegree_zero_of_isClosedDiscBlaschke {B : ℂ → ℂ}
    (hB : IsClosedDiscBlaschke B) (hd : discZeroCount B = 0) :
    ∃ u : Circle, EqOn B (fun _ ↦ (u : ℂ)) (closedBall (0 : ℂ) 1) := by
  have hne_ball : ∀ z ∈ ball (0 : ℂ) 1, B z ≠ 0 := by
    intro z hz hBz
    have htop := analyticOrderAt_ne_top_of_isClosedDiscBlaschke hB hz
    have hpos : analyticOrderNatAt B z ≠ 0 := by
      have han : AnalyticAt ℂ B z := hB.2.1.analyticAt (isOpen_ball.mem_nhds hz)
      have hne0 : analyticOrderAt B z ≠ 0 := han.analyticOrderAt_ne_zero.mpr hBz
      intro h0
      apply hne0
      rw [← Nat.cast_analyticOrderNatAt htop, h0, Nat.cast_zero]
    have hsupp := finite_support_analyticOrderNatAt_of_isClosedDiscBlaschke hB
    rw [discZeroCount_def] at hd
    have heq0 : ∀ w ∈ ball (0 : ℂ) 1, analyticOrderNatAt B w = 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨w, hw, hwn⟩ := hcon
      have hsum_pos : 0 < ∑ᶠ x ∈ ball (0 : ℂ) 1, analyticOrderNatAt B x := by
        have hmem : w ∈ hsupp.toFinset := hsupp.mem_toFinset.mpr ⟨hw, hwn⟩
        rw [← finsum_mem_inter_support]
        rw [show ball (0 : ℂ) 1 ∩ Function.support (analyticOrderNatAt B) =
            (hsupp.toFinset : Set ℂ) from hsupp.coe_toFinset.symm]
        rw [finsum_mem_coe_finset]
        exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨w, hmem, Nat.pos_of_ne_zero hwn⟩
      omega
    exact hpos (heq0 z hz)
  have hne_cl : ∀ z ∈ closedBall (0 : ℂ) 1, B z ≠ 0 := by
    intro z hz
    rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with hlt | heq
    · exact hne_ball z (mem_ball_zero_iff.mpr hlt)
    · have hnorm : ‖B z‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (hB.2.2 (mem_sphere_zero_iff_norm.mpr heq))
      exact norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  have hBinv := isClosedDiscBlaschke_inv_of_no_zeros hB hne_cl
  have hle : ∀ z ∈ closedBall (0 : ℂ) 1, ‖B z‖ ≤ 1 := by
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ⟨hB.2.1, hB.1.mono (by rw [closure_ball (0 : ℂ) one_ne_zero])⟩ ?_
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    intro w hw
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
    exact (mem_sphere_zero_iff_norm.mp (hB.2.2 hw)).le
  have hge : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ ‖B z‖ := by
    intro z hz
    have hinv_le : ‖(B z)⁻¹‖ ≤ 1 := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        ⟨hBinv.2.1, hBinv.1.mono (by rw [closure_ball (0 : ℂ) one_ne_zero])⟩ ?_
        (by rwa [closure_ball (0 : ℂ) one_ne_zero])
      intro w hw
      rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
      exact (mem_sphere_zero_iff_norm.mp (hBinv.2.2 hw)).le
    rw [norm_inv] at hinv_le
    have hpos : 0 < ‖B z‖ := norm_pos_iff.mpr (hne_cl z hz)
    exact (inv_le_one_iff₀.mp hinv_le).resolve_left hpos.not_ge
  have hnorm_eq : ∀ z ∈ closedBall (0 : ℂ) 1, ‖B z‖ = 1 :=
    fun z hz ↦ le_antisymm (hle z hz) (hge z hz)
  have hmax : IsMaxOn (norm ∘ B) (ball (0 : ℂ) 1) 0 := by
    intro z hz
    change ‖B z‖ ≤ ‖B 0‖
    rw [hnorm_eq z (ball_subset_closedBall hz), hnorm_eq 0 (mem_closedBall_self zero_le_one)]
  have heq_const : EqOn B (Function.const ℂ (B 0)) (closedBall (0 : ℂ) 1) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
      ⟨hB.2.1, hB.1.mono (by rw [closure_ball (0 : ℂ) one_ne_zero])⟩
      (mem_ball_self one_pos) hmax
  exact ⟨⟨B 0, mem_sphere_zero_iff_norm.mpr (hnorm_eq 0 (mem_closedBall_self zero_le_one))⟩,
    heq_const⟩

private lemma isClosedDiscBlaschke_dslope_factor {B : ℂ → ℂ} (hB : IsClosedDiscBlaschke B)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hBa : B a = 0) :
    IsClosedDiscBlaschke (fun z ↦ (1 - starRingEnd ℂ a * z) * dslope B a z) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        Complex.blaschkeFactor a z * ((1 - starRingEnd ℂ a * z) * dslope B a z) = B z := by
  let B₁ : ℂ → ℂ := fun z ↦ (1 - starRingEnd ℂ a * z) * dslope B a z
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hprod : ∀ z ∈ closedBall (0 : ℂ) 1, Complex.blaschkeFactor a z * B₁ z = B z := by
    intro z hz
    have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_closedBall_zero_iff.mp hz) ha_lt
    by_cases hza : z = a
    · subst hza
      rw [Complex.blaschkeFactor_self, zero_mul, hBa]
    · rw [Complex.blaschkeFactor_def]
      dsimp only [B₁]
      rw [dslope_of_ne _ hza, slope_def_field, hBa, sub_zero]
      field_simp [hden, sub_ne_zero.mpr hza]
      rw [mul_comm z (starRingEnd ℂ a)]
      field_simp [hden]
  have hdiff : DifferentiableOn ℂ B₁ (ball (0 : ℂ) 1) := by
    have hd_slope : DifferentiableOn ℂ (dslope B a) (ball (0 : ℂ) 1) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ha)).mpr hB.2.1
    have hd_lin : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - starRingEnd ℂ a * z) (ball (0 : ℂ) 1) :=
      (differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id)
    exact hd_lin.mul hd_slope
  have hcont : ContinuousOn B₁ (closedBall (0 : ℂ) 1) := by
    intro z hz
    rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with hlt | heq
    · exact (hdiff.differentiableAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr hlt))).continuousAt.continuousWithinAt
    · have hza : z ≠ a := fun h ↦ by linarith [h ▸ ha_lt]
      let g : ℂ → ℂ := fun w ↦ (1 - starRingEnd ℂ a * w) * (B w / (w - a))
      have hg_cont : ContinuousWithinAt g (closedBall (0 : ℂ) 1) z := by
        have hg1 : ContinuousWithinAt (fun w : ℂ ↦ 1 - starRingEnd ℂ a * w)
            (closedBall (0 : ℂ) 1) z :=
          (continuous_const.sub (continuous_const.mul continuous_id)).continuousWithinAt
        have hg2 : ContinuousWithinAt (fun w : ℂ ↦ B w / (w - a)) (closedBall (0 : ℂ) 1) z :=
          (hB.1 z hz).div (continuous_id.sub continuous_const).continuousWithinAt
            (sub_ne_zero.mpr hza)
        exact hg1.mul hg2
      refine hg_cont.congr_of_eventuallyEq ?_ (by simp [B₁, g, dslope_of_ne _ hza,
        slope_def_field, hBa])
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [isOpen_ne.mem_nhds hza] with w hwa _
      simp [B₁, g, dslope_of_ne _ hwa, slope_def_field, hBa]
  have hmaps : MapsTo B₁ (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) := by
    intro z hz
    have hza : z ≠ a := fun h ↦ by linarith [mem_sphere_zero_iff_norm.mp hz, h ▸ ha_lt]
    have hfac : Complex.blaschkeFactor a z ≠ 0 := by
      rw [Complex.blaschkeFactor_def]
      have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_sphere_zero_iff_norm.mp hz).le ha_lt
      exact div_ne_zero (sub_ne_zero.mpr hza) hden
    have heq := hprod z (sphere_subset_closedBall hz)
    have hB₁_eq : B₁ z = B z / Complex.blaschkeFactor a z := by
      rw [← heq, mul_div_cancel_left₀ _ hfac]
    rw [mem_sphere_zero_iff_norm, hB₁_eq, norm_div,
      mem_sphere_zero_iff_norm.mp (hB.2.2 hz),
      Complex.norm_blaschkeFactor_eq_one ha_lt hz, div_one]
  exact ⟨⟨hcont, hdiff, hmaps⟩, hprod⟩

private lemma exists_blaschkeProduct_of_isClosedDiscBlaschke :
    ∀ (d : ℕ) (B : ℂ → ℂ), IsClosedDiscBlaschke B → discZeroCount B = d →
      ∃ (u : Circle) (A : Multiset ℂ), Complex.IsUnitDiscBlaschkeZeros A ∧ A.card = d ∧
        EqOn B (Complex.blaschkeProduct u A) (ball (0 : ℂ) 1)
  | 0, B, hB, hd => by
    obtain ⟨u, heq⟩ := isBlaschkeOfDegree_zero_of_isClosedDiscBlaschke hB hd
    refine ⟨u, 0, Complex.isUnitDiscBlaschkeZeros_zero, Multiset.card_zero, fun z hz ↦ ?_⟩
    rw [Complex.blaschkeProduct_zero]
    exact heq (ball_subset_closedBall hz)
  | d + 1, B, hB, hd => by
    have hne0 : discZeroCount B ≠ 0 := by omega
    rw [discZeroCount_def] at hne0
    obtain ⟨a, ha, ha_ord⟩ := exists_ne_zero_of_finsum_mem_ne_zero hne0
    have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have hBa : B a = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero ha_ord
    let B₁ : ℂ → ℂ := fun z ↦ (1 - starRingEnd ℂ a * z) * dslope B a z
    obtain ⟨hB₁, hprod⟩ := isClosedDiscBlaschke_dslope_factor hB ha hBa
    have hord_add : ∀ z ∈ ball (0 : ℂ) 1,
        analyticOrderNatAt B z =
          analyticOrderNatAt (Complex.blaschkeFactor a) z + analyticOrderNatAt B₁ z := by
      intro z hz
      have hev : B =ᶠ[𝓝 z] (Complex.blaschkeFactor a * B₁) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact (hprod w (ball_subset_closedBall hw)).symm
      have hfa : AnalyticAt ℂ (Complex.blaschkeFactor a) z :=
        analyticAt_blaschkeFactor ha_lt (ball_subset_closedBall hz)
      have hB₁a : AnalyticAt ℂ B₁ z := hB₁.2.1.analyticAt (isOpen_ball.mem_nhds hz)
      rw [show analyticOrderNatAt B z = analyticOrderNatAt (Complex.blaschkeFactor a * B₁) z by
        simp [analyticOrderNatAt, analyticOrderAt_congr hev]]
      exact analyticOrderNatAt_mul hfa hB₁a
        (analyticOrderAt_blaschkeFactor_ne_top ha_lt hz)
        (analyticOrderAt_ne_top_of_isClosedDiscBlaschke hB₁ hz)
    have hsum_eq : discZeroCount B = 1 + discZeroCount B₁ := by
      rw [discZeroCount_def, finsum_mem_congr rfl hord_add,
        finsum_mem_add_distrib' (finite_support_analyticOrderNatAt_blaschkeFactor ha_lt)
          (finite_support_analyticOrderNatAt_of_isClosedDiscBlaschke hB₁),
        finsum_analyticOrderNatAt_blaschkeFactor ha, ← discZeroCount_def]
    have hd₁ : discZeroCount B₁ = d := by omega
    obtain ⟨u, A₁, hA₁, hA₁_card, hB₁_eq⟩ :=
      exists_blaschkeProduct_of_isClosedDiscBlaschke d B₁ hB₁ hd₁
    refine ⟨u, a ::ₘ A₁, Complex.isUnitDiscBlaschkeZeros_cons.mpr ⟨ha_lt, hA₁⟩,
      by simp [hA₁_card], fun z hz ↦ ?_⟩
    rw [Complex.blaschkeProduct_cons, ← hB₁_eq hz]
    exact (hprod z (ball_subset_closedBall hz)).symm

/-- **Finite Blaschke product factorization**: `f : ℂ → ℂ` is a Blaschke product of degree `d`
if and only if `f` agrees on `Metric.ball (0 : ℂ) 1` with `Complex.blaschkeProduct u A` for
some `u : Circle` and multiset `A` of `d` zeros in `Metric.ball (0 : ℂ) 1`. -/
theorem isBlaschkeOfDegree_iff_exists_blaschkeProduct {f : ℂ → ℂ} {d : ℕ} :
    IsBlaschkeOfDegree f d ↔
      ∃ (u : Circle) (A : Multiset ℂ), Complex.IsUnitDiscBlaschkeZeros A ∧ A.card = d ∧
        EqOn f (Complex.blaschkeProduct u A) (ball (0 : ℂ) 1) := by
  constructor
  · rintro ⟨B, hB, hBf, hBd⟩
    obtain ⟨u, A, hA, hcard, hBA⟩ := exists_blaschkeProduct_of_isClosedDiscBlaschke d B hB hBd
    exact ⟨u, A, hA, hcard, hBf.symm.trans hBA⟩
  · rintro ⟨u, A, hA, rfl, hf⟩
    exact (isBlaschkeOfDegree_blaschkeProduct u hA).congr hf.symm

/-- **Explicit finite product representation**: `f : ℂ → ℂ` is a Blaschke product of degree `d`
if and only if there exist `θ : ℝ` and `a : Fin d → ℂ` in `Metric.ball (0 : ℂ) 1` such that
`f z = Complex.exp (θ * Complex.I) * ∏ j : Fin d, (z - a j) / (1 - starRingEnd ℂ (a j) * z)`
for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isBlaschkeOfDegree_iff_exists_fin_prod {f : ℂ → ℂ} {d : ℕ} :
    IsBlaschkeOfDegree f d ↔
      ∃ (θ : ℝ) (a : Fin d → ℂ), (∀ j, a j ∈ ball (0 : ℂ) 1) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          f z = Complex.exp (θ * Complex.I) *
            ∏ j : Fin d, (z - a j) / (1 - starRingEnd ℂ (a j) * z) := by
  rw [isBlaschkeOfDegree_iff_exists_blaschkeProduct]
  constructor
  · rintro ⟨u, A, hA, hcard, hf⟩
    let L : List ℂ := A.toList
    have hL : L.length = d := by simpa [L] using hcard
    let a : Fin d → ℂ := fun j ↦ L[j.cast hL.symm]
    refine ⟨Complex.arg u, a, fun j ↦ mem_ball_zero_iff.mpr ?_, fun z hz ↦ ?_⟩
    · refine hA (a j) ?_
      rw [← Multiset.mem_toList]
      exact List.getElem_mem _
    · rw [hf hz, Complex.blaschkeProduct_def]
      have hu_exp : Complex.exp ((Complex.arg u : ℂ) * Complex.I) = (u : ℂ) := by
        simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (u : ℂ)
      rw [hu_exp]
      congr 1
      have hA_eq : A = (List.ofFn a : Multiset ℂ) := by
        have hofFn : List.ofFn a = L := by
          apply List.ext_getElem
          · simp [hL]
          · intro i hi₁ hi₂
            simp [a]
        rw [hofFn]
        exact (Multiset.coe_toList A).symm
      rw [hA_eq, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [Complex.blaschkeFactor_def]
  · rintro ⟨θ, a, ha, hf⟩
    let A : Multiset ℂ := (List.ofFn a : Multiset ℂ)
    have hA : Complex.IsUnitDiscBlaschkeZeros A := by
      intro w hw
      rw [Multiset.mem_coe, List.mem_ofFn] at hw
      obtain ⟨j, rfl⟩ := hw
      exact mem_ball_zero_iff.mp (ha j)
    refine ⟨Circle.exp θ, A, hA, by simp [A], fun z hz ↦ ?_⟩
    rw [hf z hz, Complex.blaschkeProduct_def, Circle.coe_exp]
    congr 1
    rw [show A = (List.ofFn a : Multiset ℂ) from rfl, Multiset.map_coe, Multiset.prod_coe,
      List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Complex.blaschkeFactor_def]

/-- Every finite Blaschke product of positive degree `1 ≤ d` maps `Metric.ball (0 : ℂ) 1` into
itself. -/
theorem IsBlaschkeOfDegree.mapsTo_ball {f : ℂ → ℂ} {d : ℕ}
    (hf : IsBlaschkeOfDegree f d) (hd : 1 ≤ d) :
    MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  obtain ⟨u, A, hA, hcard, hfeq⟩ := isBlaschkeOfDegree_iff_exists_blaschkeProduct.mp hf
  have hne : A ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  intro z hz
  rw [hfeq hz]
  exact Complex.mapsTo_blaschkeProduct_ball u hA hne hz

/-- A finite Blaschke product of degree `d` maps `Metric.ball (0 : ℂ) 1` into itself if and only
if `1 ≤ d`. -/
theorem isBlaschkeOfDegree_pos_iff_mapsTo_ball {f : ℂ → ℂ} {d : ℕ}
    (hf : IsBlaschkeOfDegree f d) :
    MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ↔ 1 ≤ d := by
  constructor
  · intro hmaps
    by_contra hd0
    have hd : d = 0 := by omega
    subst hd
    obtain ⟨u, A, _, hcard, hfeq⟩ := isBlaschkeOfDegree_iff_exists_blaschkeProduct.mp hf
    rw [Multiset.card_eq_zero] at hcard
    subst hcard
    have h0 : f 0 ∈ ball (0 : ℂ) 1 := hmaps (mem_ball_self one_pos)
    rw [hfeq (mem_ball_self one_pos), Complex.blaschkeProduct_zero, mem_ball_zero_iff,
      Circle.norm_coe] at h0
    exact lt_irrefl 1 h0
  · exact hf.mapsTo_ball

/-- Sharpness witness for the degree-`0` self-map condition: the constant map `z ↦ 1` is a
degree-`0` Blaschke product and complex differentiable on `Metric.ball (0 : ℂ) 1`, yet does not
map `Metric.ball (0 : ℂ) 1` into itself. -/
theorem blaschkeOfDegree_zero_not_mapsTo_ball :
    IsBlaschkeOfDegree (fun _ : ℂ ↦ (1 : ℂ)) 0 ∧
      DifferentiableOn ℂ (fun _ : ℂ ↦ (1 : ℂ)) (ball (0 : ℂ) 1) ∧
      ¬ MapsTo (fun _ : ℂ ↦ (1 : ℂ)) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  refine ⟨?_, differentiableOn_const _, fun hmaps ↦ ?_⟩
  · rw [isBlaschkeOfDegree_iff_exists_blaschkeProduct]
    refine ⟨1, 0, Complex.isUnitDiscBlaschkeZeros_zero, Multiset.card_zero, fun z _ ↦ ?_⟩
    rw [Complex.blaschkeProduct_zero, Circle.coe_one]
  · have hmem := hmaps (mem_ball_self one_pos)
    rw [mem_ball_zero_iff, norm_one] at hmem
    exact lt_irrefl 1 hmem

/-- A map `f : ℂ → ℂ` is a Blaschke product of degree `0` if and only if it agrees on
`Metric.ball (0 : ℂ) 1` with a constant of modulus `1`. -/
theorem isBlaschkeOfDegree_zero_iff {f : ℂ → ℂ} :
    IsBlaschkeOfDegree f 0 ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun _ ↦ c) (ball (0 : ℂ) 1) := by
  rw [isBlaschkeOfDegree_iff_exists_blaschkeProduct]
  constructor
  · rintro ⟨u, A, _, hcard, hf⟩
    rw [Multiset.card_eq_zero] at hcard
    subst hcard
    refine ⟨(u : ℂ), Circle.norm_coe u, fun z hz ↦ ?_⟩
    simpa [Complex.blaschkeProduct_zero] using hf hz
  · rintro ⟨c, hc, hf⟩
    let uc : Circle := ⟨c, show c ∈ Submonoid.unitSphere ℂ from mem_sphere_zero_iff_norm.mpr hc⟩
    refine ⟨uc, 0, Complex.isUnitDiscBlaschkeZeros_zero,
      Multiset.card_zero, fun z hz ↦ ?_⟩
    rw [Complex.blaschkeProduct_zero]
    exact hf hz

/-- A map `f : ℂ → ℂ` is a Blaschke product of degree `1` if and only if it is a holomorphic
automorphism of `Metric.ball (0 : ℂ) 1`. -/
theorem isBlaschkeOfDegree_one_iff_isDiscAut {f : ℂ → ℂ} :
    IsBlaschkeOfDegree f 1 ↔ IsDiscAut f := by
  rw [isBlaschkeOfDegree_iff_exists_blaschkeProduct, isDiscAut_iff_exists_blaschkeProduct]
  constructor
  · rintro ⟨u, A, hA, hcard, hf⟩
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hcard
    have ha : a ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (Complex.isUnitDiscBlaschkeZeros_singleton.mp hA)
    exact ⟨u, a, ha, hf⟩
  · rintro ⟨u, a, ha, hf⟩
    exact ⟨u, {a}, Complex.isUnitDiscBlaschkeZeros_singleton.mpr (mem_ball_zero_iff.mp ha),
      Multiset.card_singleton a, hf⟩

private lemma deriv_blaschkeProduct_singleton_ne_zero (v : Circle) {b : ℂ}
    (hb : b ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (Complex.blaschkeProduct v {b}) z ≠ 0 := by
  have hb' : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  have hden : 1 - starRingEnd ℂ b * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hz).le hb'
  have hfun : Complex.blaschkeProduct v {b} =
      fun w ↦ (v : ℂ) * ((w - b) / (1 - starRingEnd ℂ b * w)) := by
    ext w
    rw [Complex.blaschkeProduct_singleton, Complex.blaschkeFactor_def]
  have hd := (TauCeti.hasDerivAt_unitDiscMoebiusFormula b z hden).const_mul (v : ℂ)
  rw [hfun, hd.deriv]
  have h1b : (1 : ℂ) - starRingEnd ℂ b * b ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hb'.le hb'
  exact mul_ne_zero (Circle.coe_ne_zero v) (div_ne_zero h1b (pow_ne_zero 2 hden))

private lemma mapsTo_closedBall_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) :
    MapsTo (Complex.blaschkeProduct u A) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
  intro z hz
  rw [mem_closedBall_zero_iff]
  rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with hlt | heq
  · exact Complex.norm_blaschkeProduct_le_one u hA (mem_ball_zero_iff.mpr hlt)
  · exact (Complex.norm_blaschkeProduct_eq_one u hA (mem_sphere_zero_iff_norm.mpr heq)).le

/-- Precomposing a degree-`d` finite Blaschke product with a unit-disc automorphism preserves its
degree `d`. -/
theorem IsBlaschkeOfDegree.comp_isDiscAut {B γ : ℂ → ℂ} {d : ℕ}
    (hB : IsBlaschkeOfDegree B d) (hγ : IsDiscAut γ) :
    IsBlaschkeOfDegree (B ∘ γ) d := by
  obtain ⟨u, A, hA, rfl, hBeq⟩ := isBlaschkeOfDegree_iff_exists_blaschkeProduct.mp hB
  obtain ⟨v, b, hb, hγeq⟩ := isDiscAut_iff_exists_blaschkeProduct.mp hγ
  have hb' : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  have hvb : Complex.IsUnitDiscBlaschkeZeros ({b} : Multiset ℂ) :=
    Complex.isUnitDiscBlaschkeZeros_singleton.mpr hb'
  let B₀ : ℂ → ℂ := Complex.blaschkeProduct u A
  let γ₀ : ℂ → ℂ := Complex.blaschkeProduct v {b}
  have hB₀_cl : IsClosedDiscBlaschke B₀ := isClosedDiscBlaschke_blaschkeProduct u hA
  have hγ₀_cl : IsClosedDiscBlaschke γ₀ := isClosedDiscBlaschke_blaschkeProduct v hvb
  have hγ₀_maps_ball : MapsTo γ₀ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    Complex.mapsTo_blaschkeProduct_ball v hvb (Multiset.singleton_ne_zero b)
  have hcomp_cl : IsClosedDiscBlaschke (B₀ ∘ γ₀) :=
    ⟨hB₀_cl.1.comp hγ₀_cl.1 (mapsTo_closedBall_blaschkeProduct v hvb),
      hB₀_cl.2.1.comp hγ₀_cl.2.1 hγ₀_maps_ball,
      hB₀_cl.2.2.comp hγ₀_cl.2.2⟩
  have hcomp_eq : EqOn (B₀ ∘ γ₀) (B ∘ γ) (ball (0 : ℂ) 1) := by
    intro z hz
    dsimp only [Function.comp_apply, B₀, γ₀]
    rw [← hγeq hz, hBeq (hγ.mapsTo hz)]
  have hord_eq : ∀ z ∈ ball (0 : ℂ) 1,
      analyticOrderNatAt (B₀ ∘ γ₀) z = analyticOrderNatAt B₀ (γ₀ z) := by
    intro z hz
    have hγ₀_an : AnalyticAt ℂ γ₀ z :=
      Complex.analyticOnNhd_blaschkeProduct_closedBall v hvb z (ball_subset_closedBall hz)
    have hderiv : deriv γ₀ z ≠ 0 := deriv_blaschkeProduct_singleton_ne_zero v hb hz
    simp only [analyticOrderNatAt, analyticOrderAt_comp_of_deriv_ne_zero hγ₀_an hderiv]
  have hcount : discZeroCount (B₀ ∘ γ₀) = A.card := by
    rw [discZeroCount_def, finsum_mem_congr rfl hord_eq]
    rw [finsum_mem_eq_of_bijOn γ₀ (isDiscAut_blaschkeProduct_singleton v hb).2 (fun _ _ ↦ rfl)]
    rw [← discZeroCount_def]
    exact discZeroCount_blaschkeProduct u hA
  exact ⟨B₀ ∘ γ₀, hcomp_cl, hcomp_eq, hcount⟩


/-- Pointwise multiplication of finite Blaschke products of degrees `d₁` and `d₂` yields a
finite Blaschke product of degree `d₁ + d₂`. -/
theorem IsBlaschkeOfDegree.mul {f₁ f₂ : ℂ → ℂ} {d₁ d₂ : ℕ}
    (h₁ : IsBlaschkeOfDegree f₁ d₁) (h₂ : IsBlaschkeOfDegree f₂ d₂) :
    IsBlaschkeOfDegree (fun z ↦ f₁ z * f₂ z) (d₁ + d₂) := by
  obtain ⟨u₁, A₁, hA₁, rfl, hf₁⟩ := isBlaschkeOfDegree_iff_exists_blaschkeProduct.mp h₁
  obtain ⟨u₂, A₂, hA₂, rfl, hf₂⟩ := isBlaschkeOfDegree_iff_exists_blaschkeProduct.mp h₂
  rw [isBlaschkeOfDegree_iff_exists_blaschkeProduct]
  refine ⟨u₁ * u₂, A₁ + A₂, Complex.isUnitDiscBlaschkeZeros_add.mpr ⟨hA₁, hA₂⟩,
    Multiset.card_add A₁ A₂, fun z hz ↦ ?_⟩
  dsimp only
  rw [hf₁ hz, hf₂ hz, Complex.blaschkeProduct_mul_blaschkeProduct]

end BlaschkeFactorization

end Papers.arxiv_2101_03559
