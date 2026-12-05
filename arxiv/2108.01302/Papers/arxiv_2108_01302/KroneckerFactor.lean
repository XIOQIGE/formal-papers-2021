module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr Neighborhoods in
   Generalized Difference Sets", arXiv:2108.01302, https://arxiv.org/abs/2108.01302, DOI:
   https://doi.org/10.37236/10622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Papers.arxiv_2108_01302.KroneckerProjection

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Metrizable.Basic

/-!
# The Kronecker Factor and Discrete-Spectrum Group Rotations

Formalization of the countable-spectrum Kronecker factor theorem
`exists_kroneckerFactor_of_countable`, the finite-family `[0, 1]` Kronecker factor reduction
`exists_kroneckerFactor_for_finFamily` (without separability or countability hypotheses on `G` or
`Lp ℂ 2 μ`), the full Section 3.5 Kronecker factor `exists_kroneckerFactor_of_separable`, and the
Section 3.3 Halmos–von Neumann `L²` unitary isomorphism `exists_kroneckerIso_of_discreteSpectrum`,
supporting John T. Griesmer, *Bohr neighborhoods in generalized difference sets*
(`BohrNhoodsGeneralDiffs.tex`, lines 461–496).

## Main declarations

- **Countable-spectrum and finite-family Kronecker factors**:
  `exists_kroneckerFactor_of_countable`, `exists_kroneckerFactor_for_finFamily`.
- **Full Kronecker factor and discrete-spectrum isomorphism under separability**:
  `countable_hasActionEigenvalue_of_separable`, `countable_actionEigenvalueSubgroup_of_separable`,
  `exists_kroneckerFactor_of_separable`, `exists_kroneckerIso_of_discreteSpectrum`.

## Source correspondence

In `BohrNhoodsGeneralDiffs.tex`:

- Section 3.3 (*Discrete spectrum*, lines 461–464):
  `countable_hasActionEigenvalue_of_separable`, `exists_kroneckerIso_of_discreteSpectrum`.
- Section 3.5 (*The Kronecker factor*, lines 484–496):
  `exists_kroneckerFactor_of_countable`, `exists_kroneckerFactor_for_finFamily`,
  `countable_actionEigenvalueSubgroup_of_separable`, `exists_kroneckerFactor_of_separable`.
-/

public section

noncomputable section

universe u v

open Filter Finset Function MeasureTheory Set TopologicalSpace Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2108_01302

/-! ### 1. Compact Dual Group and Dense Rotation -/

/-- Wrapper equipping a group `A` with the discrete topology without introducing orphan instances on
`A`. -/
@[ext]
private structure DiscreteGroup (A : Type u) : Type u where
  /-- Construct a `DiscreteGroup` element from its underlying value. -/
  ofVal ::
  /-- Underlying value in `A`. -/
  val : A

namespace DiscreteGroup

private instance instCommGroup {A : Type u} [CommGroup A] : CommGroup (DiscreteGroup A) where
  mul x y := ⟨x.val * y.val⟩
  mul_assoc x y z := DiscreteGroup.ext (mul_assoc x.val y.val z.val)
  one := ⟨1⟩
  one_mul x := DiscreteGroup.ext (one_mul x.val)
  mul_one x := DiscreteGroup.ext (mul_one x.val)
  inv x := ⟨x.val⁻¹⟩
  inv_mul_cancel x := DiscreteGroup.ext (inv_mul_cancel x.val)
  mul_comm x y := DiscreteGroup.ext (mul_comm x.val y.val)

private instance instTopologicalSpace {A : Type u} : TopologicalSpace (DiscreteGroup A) := ⊥

private instance instDiscreteTopology {A : Type u} : DiscreteTopology (DiscreteGroup A) := ⟨rfl⟩

private instance instIsTopologicalGroup {A : Type u} [CommGroup A] :
    IsTopologicalGroup (DiscreteGroup A) := inferInstance

private instance instCountable {A : Type u} [Countable A] : Countable (DiscreteGroup A) :=
  Function.Injective.countable (f := DiscreteGroup.val) fun _ _ h ↦ DiscreteGroup.ext h

end DiscreteGroup

/-- The compact abelian dual group `KroneckerGroup A` of an abelian group `A`, realized as an
additive wrapper around `PontryaginDual (DiscreteGroup A)`. -/
@[ext]
private structure KroneckerGroup (A : Type u) [CommGroup A] : Type u where
  /-- Construct a `KroneckerGroup` element from a Pontryagin dual character. -/
  ofDual ::
  /-- Underlying continuous homomorphism `DiscreteGroup A →ₜ* Circle`. -/
  toDual : PontryaginDual (DiscreteGroup A)

namespace KroneckerGroup

section Instances

variable {A : Type u} [CommGroup A]

private instance instAddCommGroup : AddCommGroup (KroneckerGroup A) where
  add x y := ⟨x.toDual * y.toDual⟩
  add_assoc x y z := KroneckerGroup.ext (mul_assoc x.toDual y.toDual z.toDual)
  zero := ⟨1⟩
  zero_add x := KroneckerGroup.ext (one_mul x.toDual)
  add_zero x := KroneckerGroup.ext (mul_one x.toDual)
  neg x := ⟨x.toDual⁻¹⟩
  sub x y := ⟨x.toDual / y.toDual⟩
  sub_eq_add_neg x y := KroneckerGroup.ext (div_eq_mul_inv x.toDual y.toDual)
  neg_add_cancel x := KroneckerGroup.ext (inv_mul_cancel x.toDual)
  add_comm x y := KroneckerGroup.ext (mul_comm x.toDual y.toDual)
  nsmul n x := ⟨x.toDual ^ n⟩
  nsmul_zero x := KroneckerGroup.ext (pow_zero x.toDual)
  nsmul_succ n x := KroneckerGroup.ext (pow_succ x.toDual n)
  zsmul n x := ⟨x.toDual ^ n⟩
  zsmul_zero' x := KroneckerGroup.ext (zpow_zero x.toDual)
  zsmul_succ' n x := KroneckerGroup.ext (by
    change x.toDual ^ ((n : ℤ) + 1) = x.toDual ^ (n : ℤ) * x.toDual
    rw [zpow_add_one])
  zsmul_neg' n x := KroneckerGroup.ext (zpow_negSucc x.toDual n)

private theorem toDual_zero : (0 : KroneckerGroup A).toDual = 1 := by rfl

private theorem toDual_add (x y : KroneckerGroup A) :
    (x + y).toDual = x.toDual * y.toDual := by rfl

private theorem toDual_neg (x : KroneckerGroup A) : (-x).toDual = x.toDual⁻¹ := by rfl

private instance instTopologicalSpace : TopologicalSpace (KroneckerGroup A) :=
  TopologicalSpace.induced KroneckerGroup.toDual inferInstance

/-- Canonical homeomorphism between `KroneckerGroup A` and `PontryaginDual (DiscreteGroup A)`. -/
private def homeomorphDual : KroneckerGroup A ≃ₜ PontryaginDual (DiscreteGroup A) where
  toFun := KroneckerGroup.toDual
  invFun := KroneckerGroup.ofDual
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private instance instCompactSpace : CompactSpace (KroneckerGroup A) :=
  homeomorphDual.symm.compactSpace

private instance instT2Space : T2Space (KroneckerGroup A) :=
  homeomorphDual.isEmbedding.t2Space

private instance instLocallyCompactSpace : LocallyCompactSpace (KroneckerGroup A) :=
  homeomorphDual.isClosedEmbedding.locallyCompactSpace

private instance instIsTopologicalAddGroup : IsTopologicalAddGroup (KroneckerGroup A) where
  continuous_add := by
    rw [continuous_induced_rng]
    exact continuous_mul.comp
      ((homeomorphDual.continuous.comp continuous_fst).prodMk
        (homeomorphDual.continuous.comp continuous_snd))
  continuous_neg := by
    rw [continuous_induced_rng]
    exact continuous_inv.comp homeomorphDual.continuous

private def coordEmbed : KroneckerGroup A → (A → Circle) := fun k a ↦ k.toDual ⟨a⟩

private lemma isClosedEmbedding_coordEmbed : IsClosedEmbedding (coordEmbed (A := A)) := by
  let hpi : (DiscreteGroup A → Circle) ≃ₜ (A → Circle) :=
    { toFun := fun f a ↦ f ⟨a⟩
      invFun := fun f a ↦ f a.val
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := continuous_pi fun a ↦ continuous_apply (DiscreteGroup.ofVal a)
      continuous_invFun := continuous_pi fun a ↦ continuous_apply a.val }
  have hcoe : IsClosedEmbedding
      ((⇑) : PontryaginDual (DiscreteGroup A) → (DiscreteGroup A → Circle)) :=
    ContinuousMonoidHom.isClosedEmbedding_coe
  exact hpi.isClosedEmbedding.comp (hcoe.comp homeomorphDual.isClosedEmbedding)

private instance instSecondCountableTopology [Countable A] :
    SecondCountableTopology (KroneckerGroup A) :=
  isClosedEmbedding_coordEmbed.isInducing.secondCountableTopology

private instance instPseudoMetrizableSpace [Countable A] :
    PseudoMetrizableSpace (KroneckerGroup A) :=
  isClosedEmbedding_coordEmbed.isInducing.pseudoMetrizableSpace

private instance instMeasurableSpace : MeasurableSpace (KroneckerGroup A) :=
  borel (KroneckerGroup A)

private instance instBorelSpace : BorelSpace (KroneckerGroup A) := ⟨rfl⟩

private instance instMeasurableAdd₂ [Countable A] : MeasurableAdd₂ (KroneckerGroup A) :=
  ⟨continuous_add.measurable⟩

/-- Continuous evaluation character `k ↦ k.toDual ⟨a⟩` on `KroneckerGroup A`. -/
private def evalChar (a : A) : C(KroneckerGroup A, ℂ) where
  toFun k := (k.toDual ⟨a⟩ : ℂ)
  continuous_toFun :=
    continuous_subtype_val.comp
      ((ContinuousMonoidHom.instContinuousEvalConst (A := DiscreteGroup A)
        (B := Circle)).continuous_eval_const ⟨a⟩ |>.comp homeomorphDual.continuous)

private theorem evalChar_apply (a : A) (k : KroneckerGroup A) :
    evalChar a k = (k.toDual ⟨a⟩ : ℂ) := by rfl

end Instances

end KroneckerGroup

/-- Canonical Haar probability measure on `KroneckerGroup A`. -/
private def kroneckerHaar (A : Type u) [CommGroup A] : Measure (KroneckerGroup A) :=
  ((Measure.addHaar : Measure (KroneckerGroup A)) Set.univ)⁻¹ • Measure.addHaar

/-- Definitional unfolding of `kroneckerHaar`. -/
private theorem kroneckerHaar_def (A : Type u) [CommGroup A] :
    kroneckerHaar A =
      ((Measure.addHaar : Measure (KroneckerGroup A)) Set.univ)⁻¹ • Measure.addHaar := by rfl

private instance instIsAddHaarMeasureKroneckerHaar (A : Type u) [CommGroup A] :
    (kroneckerHaar A).IsAddHaarMeasure := by
  rw [kroneckerHaar_def]
  exact Measure.IsAddHaarMeasure.smul Measure.addHaar
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (ENNReal.inv_ne_top.mpr (NeZero.ne _))

private instance instIsProbabilityMeasureKroneckerHaar (A : Type u) [CommGroup A] :
    IsProbabilityMeasure (kroneckerHaar A) := by
  refine ⟨?_⟩
  rw [kroneckerHaar_def, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (NeZero.ne _) (measure_ne_top _ _)

/-- Canonical evaluation homomorphism `kroneckerRot Γ : G →+ KroneckerGroup Γ` sending `g : G` to
the character `χ ↦ χ(g)`. -/
private def kroneckerRot {G : Type u} [AddCommGroup G]
    (Γ : Subgroup (Multiplicative G →* Circle)) :
    G →+ KroneckerGroup Γ where
  toFun g := KroneckerGroup.ofDual
    { toFun γ := γ.val.1 (Multiplicative.ofAdd g)
      map_one' := rfl
      map_mul' _ _ := rfl
      continuous_toFun := continuous_of_discreteTopology }
  map_zero' := KroneckerGroup.ext (PontryaginDual.ext fun γ ↦ by
    change γ.val.1 (Multiplicative.ofAdd (0 : G)) = 1
    rw [ofAdd_zero, map_one])
  map_add' g₁ g₂ := KroneckerGroup.ext (PontryaginDual.ext fun γ ↦ by
    change γ.val.1 (Multiplicative.ofAdd (g₁ + g₂)) =
      γ.val.1 (Multiplicative.ofAdd g₁) * γ.val.1 (Multiplicative.ofAdd g₂)
    rw [ofAdd_add, map_mul])

private theorem kroneckerRot_apply {G : Type u} [AddCommGroup G]
    (Γ : Subgroup (Multiplicative G →* Circle)) (g : G) (γ : Γ) :
    (kroneckerRot Γ g).toDual ⟨γ⟩ = γ.1 (Multiplicative.ofAdd g) := by rfl

section CharacterHarmonicAnalysis

private lemma exists_eval_ne_one_of_ne_one {G : Type u} [AddCommGroup G]
    {Γ : Subgroup (Multiplicative G →* Circle)} {γ : Γ} (hγ : γ ≠ 1) :
    ∃ g₀ : G, (γ.1 (Multiplicative.ofAdd g₀) : ℂ) ≠ 1 := by
  by_contra hall
  push Not at hall
  apply hγ
  apply Subtype.ext
  refine MonoidHom.ext fun a ↦ Subtype.ext ?_
  simpa using hall (Multiplicative.toAdd a)

private def kroneckerCharAlg (A : Type u) [CommGroup A] :
    StarSubalgebra ℂ C(KroneckerGroup A, ℂ) :=
  StarAlgebra.adjoin ℂ (Set.range (KroneckerGroup.evalChar (A := A)))

private lemma kroneckerCharAlg_topologicalClosure_eq_top (A : Type u) [CommGroup A] :
    (kroneckerCharAlg A).topologicalClosure = ⊤ := by
  refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
    fun x y hxy ↦ ?_
  have hex : ∃ a : A, (x.toDual ⟨a⟩ : ℂ) ≠ (y.toDual ⟨a⟩ : ℂ) := by
    by_contra hall
    push Not at hall
    apply hxy
    exact KroneckerGroup.ext (PontryaginDual.ext fun ⟨a⟩ ↦ Subtype.ext (hall a))
  rcases hex with ⟨a, ha⟩
  exact ⟨KroneckerGroup.evalChar a,
    ⟨KroneckerGroup.evalChar a, StarAlgebra.subset_adjoin ℂ _ ⟨a, rfl⟩, rfl⟩, ha⟩

private lemma exists_finset_sum_of_mem_kroneckerCharAlg {A : Type u} [CommGroup A]
    {p : C(KroneckerGroup A, ℂ)} (hp : p ∈ kroneckerCharAlg A) :
    ∃ (N : ℕ) (c : Fin N → ℂ) (a : Fin N → A),
      p = ∑ j : Fin N, c j • KroneckerGroup.evalChar (a j) := by
  induction hp using StarAlgebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩
    exact ⟨1, fun _ ↦ 1, fun _ ↦ a, by ext k; simp⟩
  | algebraMap r =>
    refine ⟨1, fun _ ↦ r, fun _ ↦ 1, ?_⟩
    ext k
    simp only [Fin.sum_univ_one, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      KroneckerGroup.evalChar_apply]
    change r = r * (k.toDual (1 : DiscreteGroup A) : ℂ)
    rw [map_one, Circle.coe_one, mul_one]
  | add x y _ _ hx hy =>
    rcases hx with ⟨N₁, c₁, a₁, rfl⟩
    rcases hy with ⟨N₂, c₂, a₂, rfl⟩
    refine ⟨N₁ + N₂, Fin.addCases c₁ c₂, Fin.addCases a₁ a₂, ?_⟩
    ext k; simp [Fin.sum_univ_add]
  | mul x y _ _ hx hy =>
    rcases hx with ⟨N₁, c₁, a₁, rfl⟩
    rcases hy with ⟨N₂, c₂, a₂, rfl⟩
    let e : Fin N₁ × Fin N₂ ≃ Fin (N₁ * N₂) := finProdFinEquiv
    refine ⟨N₁ * N₂, fun idx ↦ c₁ (e.symm idx).1 * c₂ (e.symm idx).2,
      fun idx ↦ a₁ (e.symm idx).1 * a₂ (e.symm idx).2, ?_⟩
    ext k
    simp only [ContinuousMap.mul_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, KroneckerGroup.evalChar_apply]
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
    have hm : (k.toDual ⟨a₁ i * a₂ j⟩ : ℂ) = (k.toDual ⟨a₁ i⟩ : ℂ) * (k.toDual ⟨a₂ j⟩ : ℂ) := by
      change (k.toDual (⟨a₁ i⟩ * ⟨a₂ j⟩) : ℂ) = _; rw [map_mul, Circle.coe_mul]
    rw [hm]; ring
  | star x _ hx =>
    rcases hx with ⟨N, c, a, rfl⟩
    refine ⟨N, fun j ↦ conj (c j), fun j ↦ (a j)⁻¹, ?_⟩
    ext k
    simp only [ContinuousMap.star_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, KroneckerGroup.evalChar_apply,
      RCLike.star_def, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi : (k.toDual ⟨(a j)⁻¹⟩ : ℂ) = conj (k.toDual ⟨a j⟩ : ℂ) := by
      change (k.toDual (⟨a j⟩⁻¹) : ℂ) = _; rw [map_inv, Circle.coe_inv_eq_conj]
    rw [map_mul, hi]

private lemma evalChar_kroneckerRot_add {G : Type u} [AddCommGroup G]
    (Γ : Subgroup (Multiplicative G →* Circle)) (γ : Γ) (g₀ : G) (k : KroneckerGroup Γ) :
    KroneckerGroup.evalChar γ (kroneckerRot Γ g₀ + k) =
      (γ.1 (Multiplicative.ofAdd g₀) : ℂ) * KroneckerGroup.evalChar γ k := by
  have hm : (kroneckerRot Γ g₀ + k).toDual ⟨γ⟩ =
      (kroneckerRot Γ g₀).toDual ⟨γ⟩ * k.toDual ⟨γ⟩ := rfl
  rw [KroneckerGroup.evalChar_apply, KroneckerGroup.evalChar_apply, hm, Circle.coe_mul,
    kroneckerRot_apply]

private lemma integral_evalChar_kroneckerHaar {G : Type u} [AddCommGroup G]
    (Γ : Subgroup (Multiplicative G →* Circle)) (γ : Γ) :
    ∫ k : KroneckerGroup Γ, KroneckerGroup.evalChar γ k ∂(kroneckerHaar Γ) =
      by classical exact if γ = 1 then 1 else 0 := by
  classical
  split_ifs with hγ
  · subst hγ
    have h1 : ∀ k : KroneckerGroup Γ, KroneckerGroup.evalChar (1 : Γ) k = 1 := fun k ↦ by
      change (k.toDual (1 : DiscreteGroup Γ) : ℂ) = 1; rw [map_one, Circle.coe_one]
    simp [h1]
  · obtain ⟨g₀, hg₀⟩ := exists_eval_ne_one_of_ne_one hγ
    have hshift :
        ∫ k : KroneckerGroup Γ, KroneckerGroup.evalChar γ k ∂(kroneckerHaar Γ) =
          (γ.1 (Multiplicative.ofAdd g₀) : ℂ) *
            ∫ k : KroneckerGroup Γ, KroneckerGroup.evalChar γ k ∂(kroneckerHaar Γ) := by
      rw [← integral_const_mul, ← integral_add_left_eq_self _ (kroneckerRot Γ g₀)]
      exact integral_congr_ae (Eventually.of_forall fun k ↦ evalChar_kroneckerRot_add Γ γ g₀ k)
    have hmul : ((γ.1 (Multiplicative.ofAdd g₀) : ℂ) - 1) *
        ∫ k : KroneckerGroup Γ, KroneckerGroup.evalChar γ k ∂(kroneckerHaar Γ) = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hg₀)

private lemma integral_eq_of_evalChar_eq {A : Type u} [CommGroup A]
    {μ₁ μ₂ : Measure (KroneckerGroup A)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hchar : ∀ a : A, ∫ k, KroneckerGroup.evalChar a k ∂μ₁ =
      ∫ k, KroneckerGroup.evalChar a k ∂μ₂) (φ : C(KroneckerGroup A, ℂ)) :
    ∫ k, φ k ∂μ₁ = ∫ k, φ k ∂μ₂ := by
  have hAlg : ∀ p ∈ kroneckerCharAlg A, ∫ k, p k ∂μ₁ = ∫ k, p k ∂μ₂ := fun p hp ↦ by
    obtain ⟨N, c, a, rfl⟩ := exists_finset_sum_of_mem_kroneckerCharAlg hp
    have hint₁ (j : Fin N) : Integrable (fun k ↦ c j * KroneckerGroup.evalChar (a j) k) μ₁ :=
      (continuous_const.mul (KroneckerGroup.evalChar (a j)).continuous
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hint₂ (j : Fin N) : Integrable (fun k ↦ c j * KroneckerGroup.evalChar (a j) k) μ₂ :=
      (continuous_const.mul (KroneckerGroup.evalChar (a j)).continuous
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [integral_finsetSum _ fun j _ ↦ hint₁ j, integral_finsetSum _ fun j _ ↦ hint₂ j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_const_mul, hchar (a j)]
  apply eq_of_forall_dist_le
  intro ε hε
  have hmem : φ ∈ closure (kroneckerCharAlg A : Set C(KroneckerGroup A, ℂ)) := by
    change φ ∈ (kroneckerCharAlg A).topologicalClosure
    rw [kroneckerCharAlg_topologicalClosure_eq_top A]; trivial
  obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp hmem (ε / 2) (half_pos hε)
  have hbd (k : KroneckerGroup A) : ‖φ k - p k‖ ≤ ε / 2 :=
    (ContinuousMap.norm_coe_le_norm (φ - p) k).trans ((dist_eq_norm φ p).symm ▸ hdist.le)
  have hdiff (μ : Measure (KroneckerGroup A)) [IsProbabilityMeasure μ] :
      ‖∫ k, φ k ∂μ - ∫ k, p k ∂μ‖ ≤ ε / 2 := by
    rw [← integral_sub
      (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    calc ‖∫ k, (φ k - p k) ∂μ‖
        ≤ ∫ k, ‖φ k - p k‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _k, (ε / 2) ∂μ := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall hbd)
      _ = ε / 2 := by simp
  rw [dist_eq_norm]
  calc ‖∫ k, φ k ∂μ₁ - ∫ k, φ k ∂μ₂‖
      = ‖(∫ k, φ k ∂μ₁ - ∫ k, p k ∂μ₁) - (∫ k, φ k ∂μ₂ - ∫ k, p k ∂μ₂)‖ := by
          rw [hAlg p hp]; ring_nf
    _ ≤ ‖∫ k, φ k ∂μ₁ - ∫ k, p k ∂μ₁‖ + ‖∫ k, φ k ∂μ₂ - ∫ k, p k ∂μ₂‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hdiff μ₁) (hdiff μ₂)
    _ = ε := add_halves ε

/-- **Density of the Kronecker rotation**: for any subgroup `Γ ≤ (Multiplicative G →* Circle)`,
the canonical rotation `kroneckerRot Γ : G →+ KroneckerGroup Γ` has dense range. -/
private theorem denseRange_kroneckerRot {G : Type u} [AddCommGroup G]
    (Γ : Subgroup (Multiplicative G →* Circle)) :
    DenseRange (kroneckerRot Γ) := by
  let K := KroneckerGroup Γ
  let K₀ : AddSubgroup K := (kroneckerRot Γ).range.topologicalClosure
  have hK₀_closed : IsClosed (K₀ : Set K) := AddSubgroup.isClosed_topologicalClosure _
  rw [DenseRange, Dense]
  intro x₀
  by_contra hx₀
  have _ : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀_closed.isCompact
  let _ : MeasurableSpace K₀ := borel K₀
  have _ : BorelSpace K₀ := ⟨rfl⟩
  let m₀ : Measure K₀ := ((Measure.addHaar : Measure K₀) Set.univ)⁻¹ • Measure.addHaar
  have _ : m₀.IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul Measure.addHaar
      (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      (ENNReal.inv_ne_top.mpr (NeZero.ne _))
  have _ : IsProbabilityMeasure m₀ := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (NeZero.ne _) (measure_ne_top _ _)
  let ν : Measure K := Measure.map (Subtype.val : K₀ → K) m₀
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff continuous_subtype_val.aemeasurable).mpr inferInstance
  have hchar_eq : ∀ γ : Γ,
      ∫ k, KroneckerGroup.evalChar γ k ∂ν =
        ∫ k, KroneckerGroup.evalChar γ k ∂(kroneckerHaar Γ) := fun γ ↦ by
    classical
    rw [integral_evalChar_kroneckerHaar Γ γ,
      integral_map continuous_subtype_val.aemeasurable
        (KroneckerGroup.evalChar γ).continuous.aestronglyMeasurable]
    split_ifs with hγ
    · subst hγ
      have h1 : ∀ y : K₀, KroneckerGroup.evalChar (1 : Γ) y.1 = 1 := fun y ↦ by
        change (y.1.toDual (1 : DiscreteGroup Γ) : ℂ) = 1; rw [map_one, Circle.coe_one]
      simp [h1]
    · obtain ⟨g₀, hg₀⟩ := exists_eval_ne_one_of_ne_one hγ
      let y₀ : K₀ := ⟨kroneckerRot Γ g₀, subset_closure ⟨g₀, rfl⟩⟩
      have hshift :
          ∫ y : K₀, KroneckerGroup.evalChar γ y.1 ∂m₀ =
            (γ.1 (Multiplicative.ofAdd g₀) : ℂ) *
              ∫ y : K₀, KroneckerGroup.evalChar γ y.1 ∂m₀ := by
        rw [← integral_const_mul, ← integral_add_left_eq_self _ y₀]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ evalChar_kroneckerRot_add Γ γ g₀ y.1)
      have hmul : ((γ.1 (Multiplicative.ofAdd g₀) : ℂ) - 1) *
          ∫ y : K₀, KroneckerGroup.evalChar γ y.1 ∂m₀ = 0 := by linear_combination -hshift
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hg₀)
  have hdisj : Disjoint (K₀ : Set K) {x₀} := Set.disjoint_singleton_right.mpr hx₀
  obtain ⟨φ, hφ0, hφ1, hφ_Icc⟩ := exists_continuous_zero_one_of_isClosed hK₀_closed
    (isClosed_singleton (x := x₀)) hdisj
  let φℂ : C(K, ℂ) := ⟨fun k ↦ (φ k : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
  have hint_eq := integral_eq_of_evalChar_eq (μ₁ := ν) (μ₂ := kroneckerHaar Γ) hchar_eq φℂ
  have hint_ν : ∫ k, φℂ k ∂ν = 0 := by
    rw [integral_map continuous_subtype_val.aemeasurable φℂ.continuous.aestronglyMeasurable]
    have hzero : ∀ y : K₀, φℂ y.1 = 0 := fun y ↦ by
      have h0 : φ y.1 = 0 := hφ0 y.2
      change (φ y.1 : ℂ) = 0; rw [h0, Complex.ofReal_zero]
    simp [hzero]
  have hpos : 0 < ∫ k, φ k ∂(kroneckerHaar Γ) := by
    rw [integral_pos_iff_support_of_nonneg (fun k ↦ (hφ_Icc k).1)
      (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine (isOpen_ne_fun φ.continuous continuous_const).measure_pos (kroneckerHaar Γ) ⟨x₀, ?_⟩
    have h1 : φ x₀ = 1 := hφ1 rfl
    change φ x₀ ≠ 0; rw [h1]; exact one_ne_zero
  have hreal_eq : ∫ k, φ k ∂(kroneckerHaar Γ) = 0 := by
    apply Complex.ofReal_injective
    calc ((∫ k, φ k ∂(kroneckerHaar Γ) : ℝ) : ℂ)
        = ∫ k, φℂ k ∂(kroneckerHaar Γ) := (integral_ofReal).symm
      _ = ∫ k, φℂ k ∂ν := hint_eq.symm
      _ = 0 := hint_ν
      _ = ((0 : ℝ) : ℂ) := Complex.ofReal_zero.symm
  exact hpos.ne' hreal_eq

end CharacterHarmonicAnalysis

/-! ### 2. Ergodic Group Rotation Action -/

section KroneckerRotationAction

/-- Group-rotation additive action `g +ᵥ k = k + kroneckerRot Γ g` of `G` on `KroneckerGroup Γ`.
-/
@[instance_reducible]
private def kroneckerRotAction {G : Type u} [AddCommGroup G]
    (Γ : Subgroup (Multiplicative G →* Circle)) :
    AddAction G (KroneckerGroup Γ) where
  vadd g k := k + kroneckerRot Γ g
  zero_vadd k := by
    change k + kroneckerRot Γ 0 = k
    rw [map_zero, add_zero]
  add_vadd g₁ g₂ k := by
    change k + kroneckerRot Γ (g₁ + g₂) = (k + kroneckerRot Γ g₂) + kroneckerRot Γ g₁
    rw [map_add]; abel

/-- `kroneckerRotAction Γ` acts by measurable translations. -/
private theorem measurableConstVAdd_kroneckerRotAction {G : Type u} [AddCommGroup G]
    (Γ : Subgroup (Multiplicative G →* Circle)) :
    @MeasurableConstVAdd G (KroneckerGroup Γ) (kroneckerRotAction Γ).toVAdd _ := by
  let _ : AddAction G (KroneckerGroup Γ) := kroneckerRotAction Γ
  refine ⟨fun g ↦ ?_⟩
  change Measurable (fun k : KroneckerGroup Γ ↦ k + kroneckerRot Γ g)
  exact (continuous_id.add continuous_const).measurable

private lemma evalChar_toLp_dense_span {A : Type u} [CommGroup A] [Countable A]
    {w : Lp ℂ 2 (kroneckerHaar A)}
    (hw : ∀ a : A,
      ⟪ContinuousMap.toLp 2 (kroneckerHaar A) ℂ (KroneckerGroup.evalChar a), w⟫_ℂ = 0) :
    w = 0 := by
  have hAlg : ∀ p ∈ kroneckerCharAlg A,
      ⟪ContinuousMap.toLp 2 (kroneckerHaar A) ℂ p, w⟫_ℂ = 0 := fun p hp ↦ by
    obtain ⟨N, c, a, rfl⟩ := exists_finset_sum_of_mem_kroneckerCharAlg hp
    have hmap : ContinuousMap.toLp 2 (kroneckerHaar A) ℂ
        (∑ j : Fin N, c j • KroneckerGroup.evalChar (a j)) =
        ∑ j : Fin N, c j • ContinuousMap.toLp 2 (kroneckerHaar A) ℂ
          (KroneckerGroup.evalChar (a j)) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
    rw [hmap, sum_inner]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [inner_smul_left, hw (a j), mul_zero]
  have hCont : ∀ φ : C(KroneckerGroup A, ℂ),
      ⟪ContinuousMap.toLp 2 (kroneckerHaar A) ℂ φ, w⟫_ℂ = 0 := fun φ ↦ by
    have hmem : φ ∈ closure (kroneckerCharAlg A : Set C(KroneckerGroup A, ℂ)) := by
      change φ ∈ (kroneckerCharAlg A).topologicalClosure
      rw [kroneckerCharAlg_topologicalClosure_eq_top A]; trivial
    have hcont : Continuous (fun ψ : C(KroneckerGroup A, ℂ) ↦
        ⟪ContinuousMap.toLp 2 (kroneckerHaar A) ℂ ψ, w⟫_ℂ) :=
      (ContinuousMap.toLp 2 (kroneckerHaar A) ℂ).continuous.inner continuous_const
    exact closure_minimal (fun p hp ↦ hAlg p hp) (isClosed_eq hcont continuous_const) hmem
  have _ : (kroneckerHaar A).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have hdense : DenseRange (ContinuousMap.toLp (E := ℂ) 2 (kroneckerHaar A) ℂ) :=
    ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) (kroneckerHaar A) ℂ (by simp)
  have hall : ∀ u : Lp ℂ 2 (kroneckerHaar A), ⟪u, w⟫_ℂ = 0 := fun u ↦ by
    have hsub : Set.range (ContinuousMap.toLp (E := ℂ) 2 (kroneckerHaar A) ℂ) ⊆
        {v : Lp ℂ 2 (kroneckerHaar A) | ⟪v, w⟫_ℂ = 0} := by rintro _ ⟨φ, rfl⟩; exact hCont φ
    exact closure_minimal hsub
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) (hdense u)
  exact inner_self_eq_zero.mp (hall w)

/-- The canonical group-rotation action `kroneckerRotAction Γ` of `G` on
`(KroneckerGroup Γ, kroneckerHaar Γ)` is ergodic whenever `Γ` is countable. -/
private theorem ergodicVAdd_kroneckerRotAction {G : Type u} [AddCommGroup G]
    (Γ : Subgroup (Multiplicative G →* Circle)) [Countable Γ] :
    @ErgodicVAdd G (KroneckerGroup Γ) (kroneckerRotAction Γ).toVAdd _ (kroneckerHaar Γ) := by
  let _ : AddAction G (KroneckerGroup Γ) := kroneckerRotAction Γ
  have _ : MeasurableConstVAdd G (KroneckerGroup Γ) := measurableConstVAdd_kroneckerRotAction Γ
  let m : Measure (KroneckerGroup Γ) := kroneckerHaar Γ
  have hinv_meas : VAddInvariantMeasure G (KroneckerGroup Γ) m := ⟨fun g s _ ↦ by
    have heq : (fun k : KroneckerGroup Γ ↦ g +ᵥ k) = fun k ↦ kroneckerRot Γ g + k := by
      funext k; change k + kroneckerRot Γ g = kroneckerRot Γ g + k; abel
    rw [heq]; exact measure_preimage_add m (kroneckerRot Γ g) s⟩
  refine { toVAddInvariantMeasure := hinv_meas, aeconst_of_forall_preimage_vadd_ae_eq := ?_ }
  intro s hs hinv
  let f : Lp ℂ 2 m := indicatorLpTwo m s hs
  let c : ℂ := (m.real s : ℂ)
  let w : Lp ℂ 2 m := f - Lp.const 2 m c
  have hw_orth : ∀ γ : Γ,
      ⟪ContinuousMap.toLp 2 m ℂ (KroneckerGroup.evalChar γ), w⟫_ℂ = 0 := fun γ ↦ by
    by_cases hγ : γ = 1
    · subst hγ
      rw [L2.inner_def]
      have hae : (fun k ↦ ⟪(ContinuousMap.toLp 2 m ℂ (KroneckerGroup.evalChar (1 : Γ)) :
          KroneckerGroup Γ → ℂ) k, (w : KroneckerGroup Γ → ℂ) k⟫_ℂ) =ᵐ[m]
          fun k ↦ s.indicator (fun _ ↦ (1 : ℂ)) k - c := by
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) m (KroneckerGroup.evalChar 1),
          Lp.coeFn_sub f (Lp.const 2 m c), indicatorLpTwo_coeFn m s hs,
          Lp.coeFn_const 2 m c] with k h1 hsub hf hc
        have he1 : KroneckerGroup.evalChar (1 : Γ) k = 1 := by
          change (k.toDual (1 : DiscreteGroup Γ) : ℂ) = 1; rw [map_one, Circle.coe_one]
        rw [h1, he1, hsub, Pi.sub_apply, hf, hc, Function.const_apply, RCLike.inner_apply, map_one,
          mul_one]; rfl
      have hint_ind : Integrable (s.indicator (fun _ ↦ (1 : ℂ))) m :=
        (integrable_const (1 : ℂ)).indicator hs
      rw [integral_congr_ae hae, integral_sub hint_ind (integrable_const c),
        integral_indicator_const (1 : ℂ) hs, integral_const]
      simp [c, Complex.real_smul]
    · have hinner_const :
          ⟪ContinuousMap.toLp 2 m ℂ (KroneckerGroup.evalChar γ), Lp.const 2 m c⟫_ℂ = 0 := by
        rw [L2.inner_def]
        have hae : (fun k ↦ ⟪(ContinuousMap.toLp 2 m ℂ (KroneckerGroup.evalChar γ) :
            KroneckerGroup Γ → ℂ) k, (Lp.const 2 m c : KroneckerGroup Γ → ℂ) k⟫_ℂ) =ᵐ[m]
            fun k ↦ c * conj (KroneckerGroup.evalChar γ k) := by
          filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) m (KroneckerGroup.evalChar γ),
            Lp.coeFn_const 2 m c] with k h1 h2
          rw [h1, h2, Function.const_apply, RCLike.inner_apply]
        rw [integral_congr_ae hae, integral_const_mul, integral_conj,
          integral_evalChar_kroneckerHaar Γ γ]; simp [hγ]
      have hinner_f : ⟪ContinuousMap.toLp 2 m ℂ (KroneckerGroup.evalChar γ), f⟫_ℂ = 0 := by
        obtain ⟨g₀, hg₀⟩ := exists_eval_ne_one_of_ne_one hγ
        have hI_eq : ⟪ContinuousMap.toLp 2 m ℂ (KroneckerGroup.evalChar γ), f⟫_ℂ =
            ∫ k, conj (KroneckerGroup.evalChar γ k) *
              s.indicator (1 : KroneckerGroup Γ → ℂ) k ∂m := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) m (KroneckerGroup.evalChar γ),
            indicatorLpTwo_coeFn m s hs] with k h1 h2
          rw [h1, h2, RCLike.inner_apply, mul_comm]
        rw [hI_eq]
        have hshift :
            ∫ k, conj (KroneckerGroup.evalChar γ k) *
                s.indicator (1 : KroneckerGroup Γ → ℂ) k ∂m =
              conj (γ.1 (Multiplicative.ofAdd g₀) : ℂ) *
                ∫ k, conj (KroneckerGroup.evalChar γ k) *
                  s.indicator (1 : KroneckerGroup Γ → ℂ) k ∂m := by
          rw [← integral_const_mul, ← integral_add_left_eq_self _ (kroneckerRot Γ g₀)]
          refine integral_congr_ae ?_
          have hmem_ae : ∀ᵐ k ∂m, (kroneckerRot Γ g₀ + k ∈ s) ↔ (k ∈ s) := by
            filter_upwards [hinv g₀] with k hk
            change (k + kroneckerRot Γ g₀ ∈ s) ↔ (k ∈ s) at hk
            rwa [add_comm]
          filter_upwards [hmem_ae] with k hk
          rw [evalChar_kroneckerRot_add Γ γ g₀ k, map_mul, mul_assoc]; congr 1
          by_cases hks : k ∈ s <;> simp [hks, hk]
        have hmul : (conj (γ.1 (Multiplicative.ofAdd g₀) : ℂ) - 1) *
            ∫ k, conj (KroneckerGroup.evalChar γ k) *
              s.indicator (1 : KroneckerGroup Γ → ℂ) k ∂m = 0 := by linear_combination -hshift
        refine (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr fun hc1 ↦ hg₀ ?_)
        simpa using congrArg (starRingEnd ℂ) hc1
      rw [inner_sub_right, hinner_f, hinner_const, sub_zero]
  have hf_eq : f = Lp.const 2 m c := sub_eq_zero.mp (evalChar_toLp_dense_span hw_orth)
  have hae_ind : ∀ᵐ k ∂m, s.indicator (1 : KroneckerGroup Γ → ℂ) k = c := by
    filter_upwards [indicatorLpTwo_coeFn m s hs,
      (show (f : KroneckerGroup Γ → ℂ) =ᵐ[m] (Lp.const 2 m c : KroneckerGroup Γ → ℂ) by rw [hf_eq]),
      Lp.coeFn_const 2 m c] with k h1 h2 h3
    rw [← h1, h2, h3, Function.const_apply]
  rw [eventuallyEmptyOrUniv_iff']
  by_cases hms : m s = 0
  · exact Or.inl (ae_eq_empty.mpr hms)
  · right
    have _ : NeBot (ae (m.restrict s)) :=
      ae_neBot.mpr fun h0 ↦ hms (by simpa using congrArg (fun ν : Measure _ ↦ ν Set.univ) h0)
    have hrest : ∀ᵐ k ∂(m.restrict s), (1 : ℂ) = c := by
      filter_upwards [ae_restrict_of_ae hae_ind, ae_restrict_mem hs] with k hk hks
      simpa [hks] using hk
    obtain ⟨_, h1c⟩ := hrest.exists
    have hms_real : m.real s = 1 := Complex.ofReal_injective h1c.symm
    have hms_one : m s = 1 := by
      rw [measureReal_def] at hms_real
      rw [← ENNReal.ofReal_toReal (measure_ne_top m s), hms_real, ENNReal.ofReal_one]
    rw [ae_eq_univ, measure_compl hs (measure_ne_top m s), measure_univ, hms_one, tsub_self]

end KroneckerRotationAction

/-! ### 3. Countable-Spectrum and Finite-Family Kronecker Factor Theorems -/

section CountableKroneckerFactor

private def circleOfNormEqOne (z : ℂ) (hz : ‖z‖ = 1) : Circle :=
  ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩

private lemma coe_circleOfNormEqOne (z : ℂ) (hz : ‖z‖ = 1) :
    (circleOfNormEqOne z hz : ℂ) = z := rfl

private lemma exists_measurable_circle_eigenfunction {G : Type u} {X : Type v} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [ErgodicVAdd G X μ] {χ : Multiplicative G →* Circle}
    (hχ : HasActionEigenvalue G X μ χ) :
    ∃ (u : Lp ℂ 2 μ) (v : X → Circle),
      u ≠ 0 ∧ IsActionEigenfunction G X μ χ u ∧ Measurable v ∧
      (fun x ↦ (v x : ℂ)) =ᵐ[μ] (u : X → ℂ) ∧
      ∀ g : G, (fun x ↦ v (g +ᵥ x)) =ᵐ[μ] fun x ↦ χ (Multiplicative.ofAdd g) * v x := by
  rcases (hasActionEigenvalue_iff.mp hχ) with ⟨f, hf0, hf⟩
  have hnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
  let u : Lp ℂ 2 μ := ((‖f‖ : ℂ)⁻¹) • f
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm_pos,
      inv_mul_cancel₀ hnorm_pos.ne']
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
  have hu_eig : IsActionEigenfunction G X μ χ u := isActionEigenfunction_iff.mpr fun g ↦ by
    dsimp only [u]; rw [map_smul, isActionEigenfunction_iff.mp hf g, smul_comm]
  let g₀ : X → ℂ := (Lp.aestronglyMeasurable u).mk u
  have hg₀_meas : Measurable g₀ := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hg₀_ae : (u : X → ℂ) =ᵐ[μ] g₀ := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hg₀_norm : ∀ᵐ x ∂μ, ‖g₀ x‖ = 1 := by
    filter_upwards [ae_norm_eq_norm_of_isActionEigenfunction μ hu_eig, hg₀_ae] with x h1 h2
    rw [← h2, h1, hu_norm]
  let s : Set X := {x | ‖g₀ x‖ = 1}
  have hs_meas : MeasurableSet s := (measurableSet_singleton (1 : ℝ)).preimage hg₀_meas.norm
  let v : X → Circle := fun x ↦ if h : ‖g₀ x‖ = 1 then circleOfNormEqOne (g₀ x) h else 1
  have hv_coe : Measurable (fun x ↦ (v x : ℂ)) := by
    have heq : (fun x ↦ (v x : ℂ)) = s.piecewise g₀ (fun _ ↦ (1 : ℂ)) := by
      funext x
      by_cases hx : ‖g₀ x‖ = 1
      · simp [v, Set.piecewise, s, hx, coe_circleOfNormEqOne]
      · simp [v, Set.piecewise, s, hx]
    rw [heq]; exact Measurable.piecewise hs_meas hg₀_meas measurable_const
  have hv_meas : Measurable v := hv_coe.subtype_mk
  have hv_ae : (fun x ↦ (v x : ℂ)) =ᵐ[μ] (u : X → ℂ) := by
    filter_upwards [hg₀_norm, hg₀_ae] with x hn h0
    have hvx : (v x : ℂ) = g₀ x := by simp [v, hn, coe_circleOfNormEqOne]
    exact hvx.trans h0.symm
  have hv_eig : ∀ g : G, (fun x ↦ v (g +ᵥ x)) =ᵐ[μ] fun x ↦ χ (Multiplicative.ofAdd g) * v x := by
    intro g
    have hu_g := (koopmanUnitary_apply_coeFn μ g u).symm.trans
      ((isActionEigenfunction_iff.mp hu_eig g) ▸ Lp.coeFn_smul _ u)
    filter_upwards [(measurePreserving_vadd g μ).quasiMeasurePreserving.ae_eq_comp hv_ae,
      hv_ae, hu_g] with x h1 h2 h3
    dsimp only [Function.comp_apply] at h1
    apply Circle.ext; rw [Circle.coe_mul, h1, h3, Pi.smul_apply, smul_eq_mul, h2]
  exact ⟨u, v, hu0, hu_eig, hv_meas, hv_ae, hv_eig⟩

private lemma exists_kroneckerFactor_of_countable_aux {G : Type u} {X : Type v} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [ErgodicVAdd G X μ]
    (Γ : Subgroup (Multiplicative G →* Circle)) [Countable Γ]
    (hΓ : ∀ χ ∈ Γ, HasActionEigenvalue G X μ χ) :
    ∃ π : X → KroneckerGroup Γ,
      Measurable π ∧
      Measure.map π μ = kroneckerHaar Γ ∧
      (∀ g : G, (fun x ↦ π (g +ᵥ x)) =ᵐ[μ] fun x ↦ π x + kroneckerRot Γ g) ∧
      ∀ hmp : MeasurePreserving π μ (kroneckerHaar Γ),
        LinearMap.range (Lp.compMeasurePreservingₗᵢ ℂ π hmp).toLinearMap =
          subgroupAPSubspace G X μ Γ := by
  classical
  have _ : NeBot (ae μ) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  choose u v hu0 hu_eig hv_meas hv_ae hv_eig using
    fun γ : Γ ↦ exists_measurable_circle_eigenfunction μ (hΓ γ.1 γ.2)
  have hcocycle : ∀ γ₁ γ₂ : Γ, ∃ ω : Circle,
      ∀ᵐ x ∂μ, v γ₁ x * v γ₂ x = ω * v (γ₁ * γ₂) x := fun γ₁ γ₂ ↦ by
    have hu₁_top : MemLp (u γ₁ : X → ℂ) ⊤ μ := memLp_top_of_isActionEigenfunction μ (hu_eig γ₁)
    have hmul_eig : IsActionEigenfunction G X μ (γ₁ * γ₂).1 (mulLpTop (u γ₁) hu₁_top (u γ₂)) :=
      isActionEigenfunction_mulLpTop hu₁_top (hu_eig γ₁) (hu_eig γ₂)
    obtain ⟨c, hc⟩ :=
      ae_eq_smul_of_isActionEigenfunction μ (hu0 (γ₁ * γ₂)) (hu_eig (γ₁ * γ₂)) hmul_eig
    have hae_c : ∀ᵐ x ∂μ, (v γ₁ x : ℂ) * (v γ₂ x : ℂ) = c * (v (γ₁ * γ₂) x : ℂ) := by
      filter_upwards [hv_ae γ₁, hv_ae γ₂, hv_ae (γ₁ * γ₂), mulLpTop_coeFn (u γ₁) hu₁_top (u γ₂),
        (show (mulLpTop (u γ₁) hu₁_top (u γ₂) : X → ℂ) =ᵐ[μ]
          ((c • u (γ₁ * γ₂) : Lp ℂ 2 μ) : X → ℂ) by rw [hc]),
        Lp.coeFn_smul c (u (γ₁ * γ₂))] with x h1 h2 h12 hmul hceq hsmul
      rw [h1, h2, ← hmul, hceq, hsmul, Pi.smul_apply, smul_eq_mul, h12]
    have hc_norm : ‖c‖ = 1 := by
      obtain ⟨x, hx⟩ := hae_c.exists
      have hn := congrArg norm hx
      rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, Circle.norm_coe, one_mul,
        mul_one] at hn
      exact hn.symm
    refine ⟨circleOfNormEqOne c hc_norm, ?_⟩
    filter_upwards [hae_c] with x hx
    apply Circle.ext
    rw [Circle.coe_mul, Circle.coe_mul, coe_circleOfNormEqOne]
    exact hx
  choose ω hω using hcocycle
  have hone_const : ∃ ω₁ : Circle, ∀ᵐ x ∂μ, v 1 x = ω₁ := by
    have h1_eig : IsActionEigenfunction G X μ (1 : Γ).1 (Lp.const 2 μ (1 : ℂ)) :=
      isActionEigenfunction_iff.mpr fun g ↦ Lp.ext <| by
        filter_upwards [koopmanUnitary_apply_coeFn μ g (Lp.const 2 μ (1 : ℂ)),
          (measurePreserving_vadd g μ).quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_const 2 μ (1 : ℂ)),
          Lp.coeFn_smul (((1 : Γ).1 (Multiplicative.ofAdd g) : Circle) : ℂ)
            (Lp.const 2 μ (1 : ℂ)), Lp.coeFn_const 2 μ (1 : ℂ)] with x h1 h2 h3 h4
        dsimp only [Function.comp_apply] at h2; rw [h1, h2, h3, Pi.smul_apply, h4]; simp
    have h1_ne : Lp.const 2 μ (1 : ℂ) ≠ 0 := fun h0 ↦ by
      have hn : ‖Lp.const 2 μ (1 : ℂ)‖ = 1 := by
        rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_const 2 μ (1 : ℂ))]
        change (eLpNorm (fun _ : X ↦ (1 : ℂ)) 2 μ).toReal = 1
        rw [eLpNorm_const (1 : ℂ) (by norm_num) (IsProbabilityMeasure.ne_zero μ)]; simp
      rw [h0, norm_zero] at hn; exact zero_ne_one hn
    obtain ⟨c, hc⟩ := ae_eq_smul_of_isActionEigenfunction μ h1_ne h1_eig (hu_eig 1)
    have hae_c : ∀ᵐ x ∂μ, (v 1 x : ℂ) = c := by
      filter_upwards [hv_ae 1,
        (show (u 1 : X → ℂ) =ᵐ[μ] ((c • Lp.const 2 μ (1 : ℂ) : Lp ℂ 2 μ) : X → ℂ) by rw [hc]),
        Lp.coeFn_smul c (Lp.const 2 μ (1 : ℂ)), Lp.coeFn_const 2 μ (1 : ℂ)] with x h1 h2 h3 h4
      rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, h4, Function.const_apply, mul_one]
    have hc_norm : ‖c‖ = 1 := by obtain ⟨x, hx⟩ := hae_c.exists; rw [← hx, Circle.norm_coe]
    exact ⟨circleOfNormEqOne c hc_norm,
      hae_c.mono fun _ hx ↦ Circle.ext (hx.trans (coe_circleOfNormEqOne c hc_norm).symm)⟩
  rcases hone_const with ⟨ω₁, hω₁⟩
  let X₀ : Set X := {x | v 1 x = ω₁ ∧ ∀ γ₁ γ₂ : Γ, v γ₁ x * v γ₂ x = ω γ₁ γ₂ * v (γ₁ * γ₂) x}
  have hX₀_meas : MeasurableSet X₀ := by
    have heq : X₀ = {x | v 1 x = ω₁} ∩
        ⋂ p : Γ × Γ, {x | v p.1 x * v p.2 x = ω p.1 p.2 * v (p.1 * p.2) x} := by
      ext x; simp [X₀, Prod.forall]
    rw [heq]
    exact (measurableSet_eq_fun (hv_meas 1) measurable_const).inter
      (MeasurableSet.iInter fun p ↦ measurableSet_eq_fun ((hv_meas p.1).mul (hv_meas p.2))
        (measurable_const.mul (hv_meas (p.1 * p.2))))
  have hX₀_ae : ∀ᵐ x ∂μ, x ∈ X₀ := by
    have hall : ∀ᵐ x ∂μ, ∀ p : Γ × Γ, v p.1 x * v p.2 x = ω p.1 p.2 * v (p.1 * p.2) x :=
      ae_all_iff.mpr fun p ↦ hω p.1 p.2
    filter_upwards [hω₁, hall] with x h1 h2; exact ⟨h1, fun γ₁ γ₂ ↦ h2 (γ₁, γ₂)⟩
  obtain ⟨x₀, hx₀⟩ := hX₀_ae.exists
  let e : Γ → X → Circle := fun γ x ↦ (v γ x₀)⁻¹ * v γ x
  have he_meas (γ : Γ) : Measurable (e γ) := measurable_const.mul (hv_meas γ)
  have he_one (x : X) (hx : x ∈ X₀) : e 1 x = 1 := by
    dsimp only [e]; rw [hx.1, hx₀.1, inv_mul_cancel]
  have he_mul (x : X) (hx : x ∈ X₀) (γ₁ γ₂ : Γ) : e (γ₁ * γ₂) x = e γ₁ x * e γ₂ x := by
    dsimp only [e]
    have h1 : v (γ₁ * γ₂) x = (ω γ₁ γ₂)⁻¹ * (v γ₁ x * v γ₂ x) := by
      rw [hx.2 γ₁ γ₂, inv_mul_cancel_left]
    have h0 : v (γ₁ * γ₂) x₀ = (ω γ₁ γ₂)⁻¹ * (v γ₁ x₀ * v γ₂ x₀) := by
      rw [hx₀.2 γ₁ γ₂, inv_mul_cancel_left]
    rw [h1, h0, mul_inv, mul_inv, inv_inv]
    calc ω γ₁ γ₂ * ((v γ₁ x₀)⁻¹ * (v γ₂ x₀)⁻¹) * ((ω γ₁ γ₂)⁻¹ * (v γ₁ x * v γ₂ x))
        = (ω γ₁ γ₂ * (ω γ₁ γ₂)⁻¹) *
            ((v γ₁ x₀)⁻¹ * v γ₁ x * ((v γ₂ x₀)⁻¹ * v γ₂ x)) := by ac_rfl
      _ = (v γ₁ x₀)⁻¹ * v γ₁ x * ((v γ₂ x₀)⁻¹ * v γ₂ x) := by rw [mul_inv_cancel, one_mul]
  let π : X → KroneckerGroup Γ := fun x ↦
    if hx : x ∈ X₀ then
      KroneckerGroup.ofDual
        { toFun := fun γ ↦ e γ.val x
          map_one' := he_one x hx
          map_mul' := fun γ₁ γ₂ ↦ he_mul x hx γ₁.val γ₂.val
          continuous_toFun := continuous_of_discreteTopology }
    else 0
  have hπ_coord (γ : Γ) (x : X) : (π x).toDual ⟨γ⟩ = if x ∈ X₀ then e γ x else 1 := by
    dsimp only [π]; split_ifs with hx <;> rfl
  have hπ_meas : Measurable π := by
    have hcomp : Measurable (fun x ↦ fun γ : Γ ↦ (π x).toDual ⟨γ⟩) := by
      rw [measurable_pi_iff]; intro γ
      have heq : (fun x ↦ (π x).toDual ⟨γ⟩) = X₀.piecewise (e γ) (fun _ ↦ (1 : Circle)) := by
        ext x; rw [hπ_coord γ x]; rfl
      rw [heq]; exact Measurable.piecewise hX₀_meas (he_meas γ) measurable_const
    exact (KroneckerGroup.isClosedEmbedding_coordEmbed.measurableEmbedding).measurable_comp_iff.mp
      hcomp
  have hπ_equiv : ∀ g : G, (fun x ↦ π (g +ᵥ x)) =ᵐ[μ] fun x ↦ π x + kroneckerRot Γ g := fun g ↦ by
    have hall : ∀ᵐ x ∂μ, ∀ γ : Γ, v γ (g +ᵥ x) = γ.1 (Multiplicative.ofAdd g) * v γ x :=
      ae_all_iff.mpr fun γ ↦ hv_eig γ g
    have hgX₀ : ∀ᵐ x ∂μ, g +ᵥ x ∈ X₀ :=
      (measurePreserving_vadd g μ).quasiMeasurePreserving.ae hX₀_ae
    filter_upwards [hX₀_ae, hgX₀, hall] with x hx hgx hvg
    refine KroneckerGroup.ext (PontryaginDual.ext fun ⟨γ⟩ ↦ ?_)
    rw [KroneckerGroup.toDual_add]
    change (π (g +ᵥ x)).toDual ⟨γ⟩ = (π x).toDual ⟨γ⟩ * (kroneckerRot Γ g).toDual ⟨γ⟩
    rw [hπ_coord γ (g +ᵥ x), hπ_coord γ x, kroneckerRot_apply]
    simp only [hgx, hx, ↓reduceIte]
    dsimp only [e]; rw [hvg γ]; ac_rfl
  have hmap : Measure.map π μ = kroneckerHaar Γ := by
    let ν : Measure (KroneckerGroup Γ) := Measure.map π μ
    have _ : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff hπ_meas.aemeasurable).mpr inferInstance
    have _ : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
    have _ : (kroneckerHaar Γ).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    have hchar_eq : ∀ γ : Γ,
        ∫ k, KroneckerGroup.evalChar γ k ∂ν =
          ∫ k, KroneckerGroup.evalChar γ k ∂(kroneckerHaar Γ) := fun γ ↦ by
      rw [integral_evalChar_kroneckerHaar Γ γ, integral_map hπ_meas.aemeasurable
        (KroneckerGroup.evalChar γ).continuous.aestronglyMeasurable]
      split_ifs with hγ
      · subst hγ
        have h1 : ∀ x : X, KroneckerGroup.evalChar (1 : Γ) (π x) = 1 := fun x ↦ by
          change ((π x).toDual (1 : DiscreteGroup Γ) : ℂ) = 1; rw [map_one, Circle.coe_one]
        simp [h1]
      · obtain ⟨g₀, hg₀⟩ := exists_eval_ne_one_of_ne_one hγ
        have hshift :
            ∫ x, KroneckerGroup.evalChar γ (π x) ∂μ =
              (γ.1 (Multiplicative.ofAdd g₀) : ℂ) * ∫ x, KroneckerGroup.evalChar γ (π x) ∂μ := by
          rw [← integral_const_mul]
          have hvadd_int : ∫ x, KroneckerGroup.evalChar γ (π (g₀ +ᵥ x)) ∂μ =
              ∫ x, KroneckerGroup.evalChar γ (π x) ∂μ := by
            let eG : X ≃ᵐ X :=
              { toFun := fun x ↦ g₀ +ᵥ x
                invFun := fun x ↦ (-g₀) +ᵥ x
                left_inv := fun x ↦ by dsimp only; rw [vadd_vadd, neg_add_cancel, zero_vadd]
                right_inv := fun x ↦ by dsimp only; rw [vadd_vadd, add_neg_cancel, zero_vadd]
                measurable_toFun := measurable_const_vadd g₀
                measurable_invFun := measurable_const_vadd (-g₀) }
            exact (measurePreserving_vadd g₀ μ).integral_comp eG.measurableEmbedding
              (fun x ↦ KroneckerGroup.evalChar γ (π x))
          rw [← hvadd_int]
          refine integral_congr_ae ?_
          filter_upwards [hπ_equiv g₀] with x hx
          change KroneckerGroup.evalChar γ (π (g₀ +ᵥ x)) =
              (γ.1 (Multiplicative.ofAdd g₀) : ℂ) * KroneckerGroup.evalChar γ (π x)
          rw [show π (g₀ +ᵥ x) = π x + kroneckerRot Γ g₀ from hx, add_comm,
            evalChar_kroneckerRot_add]
        have hmul : ((γ.1 (Multiplicative.ofAdd g₀) : ℂ) - 1) *
            ∫ x, KroneckerGroup.evalChar γ (π x) ∂μ = 0 := by linear_combination -hshift
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hg₀)
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    let fℂ : C(KroneckerGroup Γ, ℂ) :=
      ⟨fun k ↦ (f k : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
    have hℂ := integral_eq_of_evalChar_eq (μ₁ := ν) (μ₂ := kroneckerHaar Γ) hchar_eq fℂ
    apply Complex.ofReal_injective
    calc ((∫ k, f k ∂(Measure.map π μ) : ℝ) : ℂ)
        = ∫ k, fℂ k ∂ν := (integral_ofReal).symm
      _ = ∫ k, fℂ k ∂(kroneckerHaar Γ) := hℂ
      _ = ((∫ k, f k ∂(kroneckerHaar Γ) : ℝ) : ℂ) := integral_ofReal
  refine ⟨π, hπ_meas, hmap, hπ_equiv, fun hmp ↦ ?_⟩
  let m : Measure (KroneckerGroup Γ) := kroneckerHaar Γ
  let U : Lp ℂ 2 m →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ π hmp
  have hU_char (γ : Γ) :
      U (ContinuousMap.toLp 2 m ℂ (KroneckerGroup.evalChar γ)) =
        (((v γ x₀)⁻¹ : Circle) : ℂ) • u γ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (ContinuousMap.toLp 2 m ℂ (KroneckerGroup.evalChar γ)) hmp,
      hmp.quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) m (KroneckerGroup.evalChar γ)),
      hX₀_ae, hv_ae γ, Lp.coeFn_smul (((v γ x₀)⁻¹ : Circle) : ℂ) (u γ)]
      with x h1 h2 hx h3 h4
    dsimp only [Function.comp_apply] at h1 h2
    change (Lp.compMeasurePreserving π hmp
      (ContinuousMap.toLp 2 m ℂ (KroneckerGroup.evalChar γ)) : X → ℂ) x = _
    rw [h1, h2, KroneckerGroup.evalChar_apply, hπ_coord γ x, h4, Pi.smul_apply, smul_eq_mul, ← h3]
    simp only [hx, ↓reduceIte]
    dsimp only [e]; rw [Circle.coe_mul]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩
    have hAlg : ∀ p ∈ kroneckerCharAlg Γ,
        U (ContinuousMap.toLp 2 m ℂ p) ∈ subgroupAPSubspace G X μ Γ := fun p hp ↦ by
      obtain ⟨N, c, a, rfl⟩ := exists_finset_sum_of_mem_kroneckerCharAlg hp
      have hmap_sum : U (ContinuousMap.toLp 2 m ℂ
            (∑ j : Fin N, c j • KroneckerGroup.evalChar (a j))) =
          ∑ j : Fin N, c j • U (ContinuousMap.toLp 2 m ℂ (KroneckerGroup.evalChar (a j))) := by
        rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul]
      rw [hmap_sum]
      refine sum_mem fun j _ ↦ (subgroupAPSubspace G X μ Γ).smul_mem _ ?_
      rw [hU_char (a j)]
      exact (subgroupAPSubspace G X μ Γ).smul_mem _
        (mem_subgroupAPSubspace_of_isActionEigenfunction (a j).2 (hu_eig (a j)))
    have hCont : ∀ φ : C(KroneckerGroup Γ, ℂ),
        U (ContinuousMap.toLp 2 m ℂ φ) ∈ subgroupAPSubspace G X μ Γ := fun φ ↦ by
      have hmem : φ ∈ closure (kroneckerCharAlg Γ : Set C(KroneckerGroup Γ, ℂ)) := by
        change φ ∈ (kroneckerCharAlg Γ).topologicalClosure
        rw [kroneckerCharAlg_topologicalClosure_eq_top Γ]; trivial
      have hclosed : IsClosed {ψ : C(KroneckerGroup Γ, ℂ) |
          U (ContinuousMap.toLp 2 m ℂ ψ) ∈ subgroupAPSubspace G X μ Γ} :=
        (isClosed_subgroupAPSubspace (G := G) μ Γ).preimage
          (U.continuous.comp (ContinuousMap.toLp 2 m ℂ).continuous)
      exact closure_minimal (fun p hp ↦ hAlg p hp) hclosed hmem
    have _ : m.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure m
    have hdense : DenseRange (ContinuousMap.toLp (E := ℂ) 2 m ℂ) :=
      ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) m ℂ (by simp)
    have hsub : Set.range (ContinuousMap.toLp (E := ℂ) 2 m ℂ) ⊆
        {v : Lp ℂ 2 m | U v ∈ subgroupAPSubspace G X μ Γ} := by rintro _ ⟨φ, rfl⟩; exact hCont φ
    exact closure_minimal hsub
      ((isClosed_subgroupAPSubspace (G := G) μ Γ).preimage U.continuous) (hdense f)
  · rw [subgroupAPSubspace_def]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      U.isometry.isClosedEmbedding.isClosed_range
    rintro w ⟨χ, hχ, hw⟩
    let γ : Γ := ⟨χ, hχ⟩
    obtain ⟨c, rfl⟩ := ae_eq_smul_of_isActionEigenfunction μ (hu0 γ) (hu_eig γ) hw
    refine ⟨(c * (v γ x₀ : ℂ)) • ContinuousMap.toLp 2 m ℂ (KroneckerGroup.evalChar γ), ?_⟩
    change U ((c * (v γ x₀ : ℂ)) • ContinuousMap.toLp 2 m ℂ (KroneckerGroup.evalChar γ)) = c • u γ
    rw [map_smul, hU_char γ, smul_smul, mul_assoc, Circle.coe_inv_eq_conj, Complex.mul_conj',
      Circle.norm_coe, Complex.ofReal_one, one_pow, mul_one]

/-- **Countable-spectrum Kronecker factor theorem**: for any countable subgroup `Γ` of action
eigenvalues of an ergodic probability-preserving `G`-action on `(X, μ)`, there exists a compact
metrizable abelian group `(K, m)` with Haar probability measure `m`, a dense rotation
homomorphism `ρ : G →+ K`, and a measurable factor map `π : X → K` pushing `μ` forward to `m`,
intertwining the `G`-action with translation by `ρ`, and identifying `Lp ℂ 2 m` isometrically
onto `subgroupAPSubspace G X μ Γ`. -/
theorem exists_kroneckerFactor_of_countable {G : Type u} {X : Type v} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [ErgodicVAdd G X μ]
    (Γ : Subgroup (Multiplicative G →* Circle)) [Countable Γ]
    (hΓ : ∀ χ ∈ Γ, HasActionEigenvalue G X μ χ) :
    ∃ (K : Type u) (_ : AddCommGroup K) (_ : TopologicalSpace K) (_ : IsTopologicalAddGroup K)
      (_ : CompactSpace K) (_ : T2Space K) (_ : SecondCountableTopology K)
      (_ : MeasurableSpace K) (_ : BorelSpace K) (_ : MeasurableAdd₂ K)
      (m : Measure K) (_ : m.IsAddHaarMeasure) (_ : IsProbabilityMeasure m)
      (ρ : G →+ K) (π : X → K),
      DenseRange ρ ∧
      Measurable π ∧
      Measure.map π μ = m ∧
      (∀ g : G, (fun x ↦ π (g +ᵥ x)) =ᵐ[μ] fun x ↦ π x + ρ g) ∧
      ∀ hmp : MeasurePreserving π μ m,
        LinearMap.range (Lp.compMeasurePreservingₗᵢ ℂ π hmp).toLinearMap =
          subgroupAPSubspace G X μ Γ := by
  obtain ⟨π, hπ_meas, hπ_map, hπ_equiv, hrange⟩ :=
    exists_kroneckerFactor_of_countable_aux μ Γ hΓ
  exact ⟨KroneckerGroup Γ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, kroneckerHaar Γ, inferInstance,
    inferInstance, kroneckerRot Γ, π, denseRange_kroneckerRot Γ, hπ_meas, hπ_map, hπ_equiv,
    hrange⟩

/-- **Finite-family Kronecker factor theorem**: for any ergodic probability-preserving `G`-action
(with no countability hypothesis on `G` and no separability hypothesis on `Lp ℂ 2 μ`) and any
finite family of measurable functions `f : Fin d → X → [0, 1]`, there exists a compact metrizable
abelian group `(K, m)` with dense rotation `ρ : G →+ K`, factor map `π : X → K`, and measurable
lifts `f' : Fin d → K → [0, 1]` with `∫ f' i ∂m = ∫ f i ∂μ`, `f' i ∘ π =ᵐ P_𝒜𝒫(f i)`, and
`f i = f j → f' i = f' j`. -/
theorem exists_kroneckerFactor_for_finFamily {G : Type u} {X : Type v} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [ErgodicVAdd G X μ] {d : ℕ} (f : Fin d → X → ℝ)
    (hf : ∀ i, Measurable (f i)) (hIcc : ∀ i x, f i x ∈ Set.Icc 0 1) :
    ∃ (K : Type u) (_ : AddCommGroup K) (_ : TopologicalSpace K) (_ : IsTopologicalAddGroup K)
      (_ : CompactSpace K) (_ : T2Space K) (_ : SecondCountableTopology K)
      (_ : MeasurableSpace K) (_ : BorelSpace K) (_ : MeasurableAdd₂ K)
      (m : Measure K) (_ : m.IsAddHaarMeasure) (_ : IsProbabilityMeasure m)
      (ρ : G →+ K) (π : X → K) (f' : Fin d → K → ℝ),
      DenseRange ρ ∧ Measurable π ∧ Measure.map π μ = m ∧
      (∀ g : G, (fun x ↦ π (g +ᵥ x)) =ᵐ[μ] fun x ↦ π x + ρ g) ∧
      (∀ i, Measurable (f' i)) ∧
      (∀ i k, f' i k ∈ Set.Icc 0 1) ∧
      (∀ i, ∫ k, f' i k ∂m = ∫ x, f i x ∂μ) ∧
      (∀ i, (fun x ↦ (f' i (π x) : ℂ)) =ᵐ[μ]
        (almostPeriodicProjection G X μ (ofRealIccLp μ (hf i) (hIcc i)) : X → ℂ)) ∧
      (∀ i j, f i = f j → f' i = f' j) := by
  classical
  let P_lp : Fin d → Lp ℂ 2 μ :=
    fun i ↦ almostPeriodicProjection G X μ (ofRealIccLp μ (hf i) (hIcc i))
  obtain ⟨Γ, hΓ_cnt, hΓ_eig, hP_mem⟩ :=
    exists_countable_subgroup_mem_subgroupAPSubspace μ P_lp
      fun i ↦ almostPeriodicProjection_mem (G := G) μ _
  have _ : Countable Γ := hΓ_cnt
  obtain ⟨π, hπ_meas, hπ_map, hπ_equiv, hrange⟩ :=
    exists_kroneckerFactor_of_countable_aux μ Γ hΓ_eig
  let K := KroneckerGroup Γ
  let m : Measure K := kroneckerHaar Γ
  let hmp : MeasurePreserving π μ m := ⟨hπ_meas, hπ_map⟩
  let liftFn : (X → ℝ) → (K → ℝ) := fun g ↦
    if hg : ∃ (hgm : Measurable g) (hgI : ∀ x, g x ∈ Set.Icc 0 1),
        almostPeriodicProjection G X μ (ofRealIccLp μ hgm hgI) ∈
          LinearMap.range (Lp.compMeasurePreservingₗᵢ ℂ π hmp).toLinearMap then
      let u : Lp ℂ 2 m := hg.choose_spec.choose_spec.choose
      let u₀ : K → ℂ := (Lp.aestronglyMeasurable u).mk u
      fun k ↦ max 0 (min 1 (u₀ k).re)
    else fun _ ↦ 0
  let f' : Fin d → K → ℝ := fun i ↦ liftFn (f i)
  have hf_cond (i : Fin d) : ∃ (hgm : Measurable (f i)) (hgI : ∀ x, f i x ∈ Set.Icc 0 1),
      almostPeriodicProjection G X μ (ofRealIccLp μ hgm hgI) ∈
        LinearMap.range (Lp.compMeasurePreservingₗᵢ ℂ π hmp).toLinearMap :=
    ⟨hf i, hIcc i, (hrange hmp).symm ▸ hP_mem i⟩
  have hf'_meas : ∀ i, Measurable (f' i) := fun i ↦ by
    dsimp only [f', liftFn]; simp only [hf_cond i, ↓reduceDIte]
    exact measurable_const.max (measurable_const.min
      (Complex.measurable_re.comp
        (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable))
  have hf'_Icc : ∀ i k, f' i k ∈ Set.Icc 0 1 := fun i k ↦ by
    dsimp only [f', liftFn]; simp only [hf_cond i, ↓reduceDIte]
    exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have hf'_ae : ∀ i, (fun x ↦ (f' i (π x) : ℂ)) =ᵐ[μ] (P_lp i : X → ℂ) := fun i ↦ by
    have hc := hf_cond i
    let u : Lp ℂ 2 m := hc.choose_spec.choose_spec.choose
    have hu_eq : Lp.compMeasurePreserving π hmp u = P_lp i := hc.choose_spec.choose_spec.choose_spec
    let u₀ : K → ℂ := (Lp.aestronglyMeasurable u).mk u
    have hu₀_comp : (fun x ↦ u₀ (π x)) =ᵐ[μ] (P_lp i : X → ℂ) := by
      have h1 := hmp.quasiMeasurePreserving.ae_eq_comp (Lp.aestronglyMeasurable u).ae_eq_mk.symm
      have h2 := Lp.coeFn_compMeasurePreserving u hmp
      have h3 : (Lp.compMeasurePreserving π hmp u : X → ℂ) =ᵐ[μ] (P_lp i : X → ℂ) := by rw [hu_eq]
      exact (h1.trans h2.symm).trans h3
    have hf_ae : ∀ᵐ x ∂μ,
        ((ofRealIccLp μ (hf i) (hIcc i) : X → ℂ) x).im = 0 ∧
        ((ofRealIccLp μ (hf i) (hIcc i) : X → ℂ) x).re ∈ Set.Icc 0 1 := by
      filter_upwards [ofRealIccLp_coeFn μ (hf i) (hIcc i)] with x hx; rw [hx]; exact ⟨rfl, hIcc i x⟩
    have hP_Icc := almostPeriodicProjection_mem_Icc_ae (G := G) μ hf_ae
    filter_upwards [hu₀_comp, hP_Icc] with x hx ⟨him, hre0, hre1⟩
    have hf'_val : f' i (π x) = max 0 (min 1 (u₀ (π x)).re) := by
      dsimp only [f', liftFn]; simp only [hc, ↓reduceDIte]; rfl
    rw [hf'_val, hx, min_eq_right hre1, max_eq_right hre0]
    exact Complex.ext rfl him.symm
  have hf'_int : ∀ i, ∫ k, f' i k ∂m = ∫ x, f i x ∂μ := fun i ↦ by
    have hmap_int : ∫ k, f' i k ∂m = ∫ x, f' i (π x) ∂μ := by
      change ∫ k, f' i k ∂(kroneckerHaar Γ) = _
      rw [← hπ_map, integral_map hπ_meas.aemeasurable (hf'_meas i).aestronglyMeasurable]
    rw [hmap_int]
    apply Complex.ofReal_injective
    calc ((∫ x, f' i (π x) ∂μ : ℝ) : ℂ)
        = ∫ x, (f' i (π x) : ℂ) ∂μ := (integral_ofReal).symm
      _ = ∫ x, (P_lp i : X → ℂ) x ∂μ := integral_congr_ae (hf'_ae i)
      _ = ∫ x, (ofRealIccLp μ (hf i) (hIcc i) : X → ℂ) x ∂μ :=
          integral_almostPeriodicProjection (G := G) μ _
      _ = ∫ x, (f i x : ℂ) ∂μ := integral_congr_ae (ofRealIccLp_coeFn μ (hf i) (hIcc i))
      _ = ((∫ x, f i x ∂μ : ℝ) : ℂ) := integral_ofReal
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, m, inferInstance, inferInstance,
    kroneckerRot Γ, π, f', denseRange_kroneckerRot Γ, hπ_meas, hπ_map, hπ_equiv, hf'_meas,
    hf'_Icc, hf'_int, hf'_ae, fun _ _ h ↦ congrArg liftFn h⟩

end CountableKroneckerFactor

/-! ### 4. Separable Kronecker Factor and Discrete-Spectrum Isomorphism -/

section SeparableKroneckerFactor

/-- Under `[SeparableSpace (Lp ℂ 2 μ)]`, the set of action eigenvalues is countable. -/
theorem countable_hasActionEigenvalue_of_separable {G X : Type*} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] [SeparableSpace (Lp ℂ 2 μ)] :
    Set.Countable {χ : Multiplicative G →* Circle | HasActionEigenvalue G X μ χ} := by
  let S : Set (Multiplicative G →* Circle) := {χ | HasActionEigenvalue G X μ χ}
  have hex : ∀ χ : S, ∃ e : Lp ℂ 2 μ, ‖e‖ = 1 ∧ IsActionEigenfunction G X μ χ.1 e := fun χ ↦ by
    rcases (hasActionEigenvalue_iff.mp χ.2) with ⟨f, hf0, hf⟩
    have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    refine ⟨((‖f‖ : ℂ)⁻¹) • f, ?_, isActionEigenfunction_iff.mpr fun g ↦ ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
        inv_mul_cancel₀ hpos.ne']
    · rw [map_smul, isActionEigenfunction_iff.mp hf g, smul_comm]
  choose e he_norm he_eig using hex
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Lp ℂ 2 μ)
  have hD_hit : ∀ χ : S, ∃ d : D, dist (e χ) d.1 < 1 / 2 := fun χ ↦ by
    obtain ⟨d, hd_ball, hdD⟩ := (hD_dense.inter_open_nonempty (Metric.ball (e χ) (1 / 2))
      Metric.isOpen_ball ⟨e χ, Metric.mem_ball_self (by norm_num)⟩)
    exact ⟨⟨d, hdD⟩, by simpa [Metric.mem_ball, dist_comm] using hd_ball⟩
  choose d hd using hD_hit
  have hd_inj : Function.Injective d := fun χ₁ χ₂ hEq ↦ by
    by_contra hne
    have horth : ⟪e χ₁, e χ₂⟫_ℂ = 0 :=
      inner_eq_zero_of_isActionEigenfunction_ne (he_eig χ₁) (he_eig χ₂)
        (fun h ↦ hne (Subtype.ext h))
    have hsq : ‖e χ₁ - e χ₂‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), he_norm χ₁, he_norm χ₂, horth]; norm_num
    have hlt : ‖e χ₁ - e χ₂‖ < 1 := by
      calc ‖e χ₁ - e χ₂‖ = dist (e χ₁) (e χ₂) := (dist_eq_norm _ _).symm
        _ ≤ dist (e χ₁) (d χ₁).1 + dist (d χ₁).1 (e χ₂) := dist_triangle _ _ _
        _ = dist (e χ₁) (d χ₁).1 + dist (e χ₂) (d χ₂).1 := by
            rw [hEq, dist_comm (d χ₂).1 (e χ₂)]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hd χ₁) (hd χ₂)
        _ = 1 := by norm_num
    nlinarith [norm_nonneg (e χ₁ - e χ₂)]
  have _ : Countable D := hD_cnt.to_subtype
  have _ : Countable S := hd_inj.countable
  exact Set.to_countable S

/-- Under `[SeparableSpace (Lp ℂ 2 μ)]`, the point-spectrum subgroup `actionEigenvalueSubgroup` is
countable. -/
theorem countable_actionEigenvalueSubgroup_of_separable {G X : Type*} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [ErgodicVAdd G X μ] [SeparableSpace (Lp ℂ 2 μ)] :
    Countable (actionEigenvalueSubgroup G X μ) := by
  have heq : (actionEigenvalueSubgroup G X μ : Set (Multiplicative G →* Circle)) =
      {χ | HasActionEigenvalue G X μ χ} := Set.ext fun _ ↦ mem_actionEigenvalueSubgroup_iff μ
  have hcnt : Set.Countable (actionEigenvalueSubgroup G X μ : Set (Multiplicative G →* Circle)) :=
    heq.symm ▸ countable_hasActionEigenvalue_of_separable (G := G) μ
  exact hcnt.to_subtype

/-- **Full Section 3.5 Kronecker factor**: every ergodic probability-preserving `G`-system with
separable `Lp ℂ 2 μ` admits an ergodic compact metrizable group-rotation factor `(K, m, ρ, π)` such
that every bounded `u ∈ almostPeriodicSubspace G X μ` factors through `π` via a bounded measurable
function `u' : K → ℂ`. -/
theorem exists_kroneckerFactor_of_separable {G : Type u} {X : Type v} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [ErgodicVAdd G X μ] [SeparableSpace (Lp ℂ 2 μ)] :
    ∃ (K : Type u) (_ : AddCommGroup K) (_ : TopologicalSpace K) (_ : IsTopologicalAddGroup K)
      (_ : CompactSpace K) (_ : T2Space K) (_ : SecondCountableTopology K)
      (_ : MeasurableSpace K) (_ : BorelSpace K) (_ : MeasurableAdd₂ K)
      (m : Measure K) (_ : m.IsAddHaarMeasure) (_ : IsProbabilityMeasure m)
      (_ : AddAction G K) (_ : MeasurableConstVAdd G K) (_ : ErgodicVAdd G K m)
      (ρ : G →+ K) (π : X → K),
      DenseRange ρ ∧
      (∀ (g : G) (k : K), g +ᵥ k = k + ρ g) ∧
      IsFactorMap G μ m π ∧
      ∀ u : Lp ℂ 2 μ, u ∈ almostPeriodicSubspace G X μ → MemLp (u : X → ℂ) ⊤ μ →
        ∃ u' : K → ℂ, Measurable u' ∧ MemLp u' ⊤ m ∧
          (fun x ↦ u' (π x)) =ᵐ[μ] (u : X → ℂ) := by
  let Γ := actionEigenvalueSubgroup G X μ
  have _ : Countable Γ := countable_actionEigenvalueSubgroup_of_separable (G := G) μ
  obtain ⟨π, hπ_meas, hπ_map, hπ_equiv, hrange⟩ :=
    exists_kroneckerFactor_of_countable_aux μ Γ fun _ h ↦ (mem_actionEigenvalueSubgroup_iff μ).mp h
  let K := KroneckerGroup Γ
  let m : Measure K := kroneckerHaar Γ
  let _ : AddAction G K := kroneckerRotAction Γ
  have _ : MeasurableConstVAdd G K := measurableConstVAdd_kroneckerRotAction Γ
  have _ : ErgodicVAdd G K m := ergodicVAdd_kroneckerRotAction Γ
  have hmp : MeasurePreserving π μ m := ⟨hπ_meas, hπ_map⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, m, inferInstance, inferInstance,
    kroneckerRotAction Γ, inferInstance, inferInstance, kroneckerRot Γ, π,
    denseRange_kroneckerRot Γ, fun _ _ ↦ rfl, (isFactorMap_def G μ m π).mpr ⟨hmp, hπ_equiv⟩,
    fun u hu_ap hu_top ↦ ?_⟩
  have hu_mem : u ∈ LinearMap.range (Lp.compMeasurePreservingₗᵢ ℂ π hmp).toLinearMap := by
    rw [hrange hmp, subgroupAPSubspace_actionEigenvalueSubgroup_eq]; exact hu_ap
  rcases hu_mem with ⟨v, hv⟩
  let v₀ : K → ℂ := (Lp.aestronglyMeasurable v).mk v
  have hv₀_meas : Measurable v₀ := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
  let M : ℝ := (eLpNorm (u : X → ℂ) ⊤ μ).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hu_bd : ∀ᵐ x ∂μ, ‖(u : X → ℂ) x‖ ≤ M := by
    have hae := ae_le_eLpNormEssSup (f := (u : X → ℂ)) (μ := μ)
    filter_upwards [hae] with x hx
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable u)] at hx
    exact ENNReal.ofReal_le_iff_le_toReal hu_top.eLpNorm_lt_top.ne |>.mp
      (by simpa [Real.eNorm_eq_ofReal (norm_nonneg _)] using hx)
  let s : Set K := {k | ‖v₀ k‖ ≤ M}
  let u' : K → ℂ := fun k ↦ if ‖v₀ k‖ ≤ M then v₀ k else 0
  have hu'_meas : Measurable u' := by
    have heq : u' = s.piecewise v₀ (fun _ ↦ (0 : ℂ)) := by
      funext k; by_cases hk : ‖v₀ k‖ ≤ M <;> simp [u', Set.piecewise, s, hk]
    rw [heq]
    exact Measurable.piecewise (measurableSet_Iic.preimage hv₀_meas.norm) hv₀_meas measurable_const
  have hu'_top : MemLp u' ⊤ m :=
    memLp_top_of_bound hu'_meas.aestronglyMeasurable M (Eventually.of_forall fun k ↦ by
      dsimp only [u']; split_ifs with hk
      · exact hk
      · simp [hM_nonneg])
  have hu'_comp : (fun x ↦ u' (π x)) =ᵐ[μ] (u : X → ℂ) := by
    have hv₀_comp : (fun x ↦ v₀ (π x)) =ᵐ[μ] (u : X → ℂ) := by
      have h1 := hmp.quasiMeasurePreserving.ae_eq_comp (Lp.aestronglyMeasurable v).ae_eq_mk.symm
      have h2 := Lp.coeFn_compMeasurePreserving v hmp
      have hv' : Lp.compMeasurePreserving π hmp v = u := hv
      have h3 : (Lp.compMeasurePreserving π hmp v : X → ℂ) =ᵐ[μ] (u : X → ℂ) := by rw [hv']
      exact (h1.trans h2.symm).trans h3
    filter_upwards [hv₀_comp, hu_bd] with x hx hbd
    dsimp only [u']; rw [hx]; simp only [hbd, ↓reduceIte]
  exact ⟨u', hu'_meas, hu'_top, hu'_comp⟩

/-- **Section 3.3 Discrete-spectrum Halmos–von Neumann `L²` isomorphism**: an ergodic
probability-preserving `G`-system with separable `Lp ℂ 2 μ` and discrete spectrum
(`almostPeriodicSubspace G X μ = ⊤`) is `L²`-unitarily isomorphic via an ergodic group-rotation
factor map `π : X → K` to `(K, m, ρ)`. -/
theorem exists_kroneckerIso_of_discreteSpectrum {G : Type u} {X : Type v} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [ErgodicVAdd G X μ] [SeparableSpace (Lp ℂ 2 μ)]
    (hdisc : almostPeriodicSubspace G X μ = ⊤) :
    ∃ (K : Type u) (_ : AddCommGroup K) (_ : TopologicalSpace K) (_ : IsTopologicalAddGroup K)
      (_ : CompactSpace K) (_ : T2Space K) (_ : SecondCountableTopology K)
      (_ : MeasurableSpace K) (_ : BorelSpace K) (_ : MeasurableAdd₂ K)
      (m : Measure K) (_ : m.IsAddHaarMeasure) (_ : IsProbabilityMeasure m)
      (_ : AddAction G K) (_ : MeasurableConstVAdd G K) (_ : ErgodicVAdd G K m)
      (ρ : G →+ K) (π : X → K) (U : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 μ),
      DenseRange ρ ∧
      (∀ (g : G) (k : K), g +ᵥ k = k + ρ g) ∧
      IsFactorMap G μ m π ∧
      (∀ f : Lp ℂ 2 m, (U f : X → ℂ) =ᵐ[μ] fun x ↦ (f : K → ℂ) (π x)) ∧
      ∀ (g : G) (f : Lp ℂ 2 m),
        U (koopmanUnitary G K m (Multiplicative.ofAdd g) f) =
          koopmanUnitary G X μ (Multiplicative.ofAdd g) (U f) := by
  let Γ := actionEigenvalueSubgroup G X μ
  have _ : Countable Γ := countable_actionEigenvalueSubgroup_of_separable (G := G) μ
  obtain ⟨π, hπ_meas, hπ_map, hπ_equiv, hrange⟩ :=
    exists_kroneckerFactor_of_countable_aux μ Γ fun _ h ↦ (mem_actionEigenvalueSubgroup_iff μ).mp h
  let K := KroneckerGroup Γ
  let m : Measure K := kroneckerHaar Γ
  let _ : AddAction G K := kroneckerRotAction Γ
  have _ : MeasurableConstVAdd G K := measurableConstVAdd_kroneckerRotAction Γ
  have _ : ErgodicVAdd G K m := ergodicVAdd_kroneckerRotAction Γ
  have hmp : MeasurePreserving π μ m := ⟨hπ_meas, hπ_map⟩
  let U₀ : Lp ℂ 2 m →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ π hmp
  have hsurj : Function.Surjective U₀ := by
    change Function.Surjective U₀.toLinearMap
    rw [← LinearMap.range_eq_top, hrange hmp, subgroupAPSubspace_actionEigenvalueSubgroup_eq, hdisc]
  let U : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 μ := LinearIsometryEquiv.ofSurjective U₀ hsurj
  have hU_ae : ∀ f : Lp ℂ 2 m, (U f : X → ℂ) =ᵐ[μ] fun x ↦ (f : K → ℂ) (π x) := fun f ↦
    Lp.coeFn_compMeasurePreserving f hmp
  have hU_equiv : ∀ (g : G) (f : Lp ℂ 2 m),
      U (koopmanUnitary G K m (Multiplicative.ofAdd g) f) =
        koopmanUnitary G X μ (Multiplicative.ofAdd g) (U f) := fun g f ↦ by
    apply Lp.ext
    filter_upwards [hU_ae (koopmanUnitary G K m (Multiplicative.ofAdd g) f),
      hmp.quasiMeasurePreserving.ae_eq_comp (koopmanUnitary_apply_coeFn m g f),
      koopmanUnitary_apply_coeFn μ g (U f),
      (measurePreserving_vadd g μ).quasiMeasurePreserving.ae_eq_comp (hU_ae f),
      hπ_equiv g] with x h1 h2 h3 h4 h5
    dsimp only [Function.comp_apply] at h2 h4 h5
    rw [h1, h2, h3, h4, h5]; rfl
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, m, inferInstance, inferInstance,
    kroneckerRotAction Γ, inferInstance, inferInstance, kroneckerRot Γ, π, U,
    denseRange_kroneckerRot Γ, fun _ _ ↦ rfl, (isFactorMap_def G μ m π).mpr ⟨hmp, hπ_equiv⟩,
    hU_ae, hU_equiv⟩

end SeparableKroneckerFactor

end Papers.arxiv_2108_01302
