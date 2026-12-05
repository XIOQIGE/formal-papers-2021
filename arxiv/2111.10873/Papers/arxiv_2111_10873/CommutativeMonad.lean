module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Jia, Michael Mislove, Vladimir
   Zamdzhiev, "The Central Valuations Monad", arXiv:2111.10873,
   https://arxiv.org/abs/2111.10873, DOI: https://doi.org/10.4230/LIPIcs.CALCO.2021.18. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.DomainTopology.DirectedDetermined
public import Mathlib.CategoryTheory.Monad.Basic
public import Papers.arxiv_2111_10873.CentralValuations

/-!
# The Strong Valuations Monad $\mathcal{V}$, the Commutative Submonad $\mathcal{Z}$, and Fubini

This module formalizes the categorical monad structures of $\mathcal{V}$ and $\mathcal{Z}$ on
`Order.DcpoCat` ($\mathbf{DCPO}$), the monomorphic submonad inclusion
$\mathcal{Z} \hookrightarrow \mathcal{V}$, the tensorial strengths and costrengths with all five
Kock–Moggi strong-monad laws, monadic product valuations, the exact equivalence between
commutativity and the Fubini equation, and the commutativity of $\mathcal{Z}$ (Theorem 2),
following Xiaodong Jia, Michael Mislove, and Vladimir Zamdzhiev, *The Central Valuations Monad*
(`arXiv:2111.10873v1`, CALCO 2021).

## Main declarations

- `Papers.arxiv_2111_10873.valuationFunctor`,
  `Papers.arxiv_2111_10873.valuationUnitNatTrans`,
  `Papers.arxiv_2111_10873.valuationMulNatTrans`,
  `Papers.arxiv_2111_10873.valuationMonad`: the valuations monad $\mathcal{V}$ on
  `Order.DcpoCat`.
- `Papers.arxiv_2111_10873.centralFunctor`,
  `Papers.arxiv_2111_10873.centralUnitNatTrans`,
  `Papers.arxiv_2111_10873.centralMulNatTrans`,
  `Papers.arxiv_2111_10873.centralValuationMonad`,
  `Papers.arxiv_2111_10873.centralSubmonadHom`,
  `Papers.arxiv_2111_10873.centralSubmonadHom_mono`: the central valuations monad $\mathcal{Z}$
  on `Order.DcpoCat` and its componentwise-monomorphic submonad inclusion into $\mathcal{V}$.
- `Papers.arxiv_2111_10873.valuationStrength`, `Papers.arxiv_2111_10873.valuationCostrength`,
  `Papers.arxiv_2111_10873.centralStrength`, `Papers.arxiv_2111_10873.centralCostrength`:
  tensorial strengths, costrengths, bundled `Order.DcpoCat` morphisms, and all five Kock–Moggi
  strong-monad laws.
- `Papers.arxiv_2111_10873.valuationProdLeft`, `Papers.arxiv_2111_10873.valuationProdRight`,
  `Papers.arxiv_2111_10873.valuationProdLeft_eq_valuationProdRight_iff_fubini`: monadic products
  and the exact equivalence between commutativity and Fubini.
- `Papers.arxiv_2111_10873.centralProdLeft`, `Papers.arxiv_2111_10873.centralProdRight`,
  `Papers.arxiv_2111_10873.centralIntegral_fubini`,
  `Papers.arxiv_2111_10873.centralProdLeft_eq_centralProdRight`: commutativity of $\mathcal{Z}$.
- `Papers.arxiv_2111_10873.forall_centralValuations_eq_univ_iff_fubini`,
  `Papers.arxiv_2111_10873.forall_centralValuations_eq_univ_iff_valuation_commutative`:
  equivalence between $\mathcal{Z} = \mathcal{V}$, commutativity of $\mathcal{V}$ on
  $\mathbf{DCPO}$, and the Fubini equation.

## Source correspondence

- `Cental-valuations.tex`:
  - Section 1, lines 125–134: the valuations monad $\mathcal{V}$ on $\mathbf{DCPO}$, its strength
    and monadic products, and the equivalence of commutativity with Equation (1).
  - Section 2, Theorem 2, lines 158–173: $\mathcal{Z}$ is a commutative submonad of $\mathcal{V}$
    on $\mathbf{DCPO}$ with (co)restricted monad operations and strength.
  - Section 2, line 178: $\mathcal{Z} = \mathcal{V}$ iff $\mathcal{V}$ is commutative on
    $\mathbf{DCPO}$.

## Formalization Notes

None.
-/

public section

open CategoryTheory Set TopologicalSpace
open scoped Topology unitInterval

namespace Papers.arxiv_2111_10873

universe u

/-! ### Auxiliary Helpers -/

private theorem dcpoIntegral_openIndicator_one {D : Type*} [Preorder D]
    (ν : DcpoValuation D) (U : Opens (Topology.WithScott D)) :
    dcpoIntegral ν (fun x : D ↦ openIndicator 1 U (Topology.WithScott.toScott x)) = ν U := by
  ext
  rw [dcpoIntegral_def]
  change (choquetIntegral ν (openIndicator 1 U) : ℝ) = (ν U : ℝ)
  rw [choquetIntegral_openIndicator, Set.Icc.coe_one, one_mul]

private theorem scottContinuous_openIndicator_one {D : Type*} [Preorder D]
    (U : Opens (Topology.WithScott D)) :
    ScottContinuous (fun x : D ↦ openIndicator 1 U (Topology.WithScott.toScott x)) :=
  scottContinuous_unitInterval_iff_lowerSemicontinuous.mpr (lowerSemicontinuous_openIndicator 1 U)

private theorem isCentralValuation_map {C D : Type u} [Preorder C] [Preorder D]
    {g : C → D} (hg : ScottContinuous g) {ν : DcpoValuation C} (hν : IsCentralValuation ν) :
    IsCentralValuation (map g hg ν) := by
  have h := (centralMap g hg ⟨ν, hν⟩).2
  rwa [coe_centralMap] at h

/-! ### 1. Categorical Valuations Monad $\mathcal{V}$ on `Order.DcpoCat` -/

section ValuationMonad

/-- The valuations endofunctor $\mathcal{V} : \mathbf{DCPO} \to \mathbf{DCPO}$. -/
@[expose] noncomputable def valuationFunctor : Order.DcpoCat.{u} ⥤ Order.DcpoCat.{u} where
  obj D := Order.DcpoCat.of (DcpoValuation D)
  map f := Order.DcpoCat.ofHom
    ⟨map f.hom f.hom.scottContinuous, scottContinuous_map f.hom f.hom.scottContinuous⟩
  map_id _ := Order.DcpoCat.hom_ext fun ν ↦ map_id ν
  map_comp f g := Order.DcpoCat.hom_ext fun ν ↦
    map_comp f.hom.scottContinuous g.hom.scottContinuous ν

/-- Object action of `valuationFunctor`. -/
@[simp]
theorem valuationFunctor_obj (D : Order.DcpoCat.{u}) :
    valuationFunctor.obj D = Order.DcpoCat.of (DcpoValuation D) :=
  rfl

/-- Morphism action of `valuationFunctor` evaluated on a valuation. -/
@[simp]
theorem valuationFunctor_map_apply {C D : Order.DcpoCat.{u}} (f : C ⟶ D) (ν : DcpoValuation C) :
    dsimp% (valuationFunctor.map f) ν = map f.hom f.hom.scottContinuous ν :=
  rfl

/-- Unit natural transformation $\eta : \mathrm{Id}_{\mathbf{DCPO}} \Rightarrow \mathcal{V}$. -/
noncomputable def valuationUnitNatTrans : 𝟭 Order.DcpoCat.{u} ⟶ valuationFunctor where
  app D := Order.DcpoCat.ofHom ⟨unit D, scottContinuous_unit D⟩
  naturality _ _ f := Order.DcpoCat.hom_ext fun x ↦
    (map_unit f.hom f.hom.scottContinuous x).symm

/-- Componentwise evaluation of `valuationUnitNatTrans`. -/
@[simp]
theorem valuationUnitNatTrans_app_apply (D : Order.DcpoCat.{u}) (x : D) :
    dsimp% (valuationUnitNatTrans.app D) x = unit D x := by
  rfl

/-- Multiplication natural transformation $\mu : \mathcal{V}\mathcal{V} \Rightarrow \mathcal{V}$,
given componentwise by $\mathrm{id}^\dagger$. -/
noncomputable def valuationMulNatTrans :
    valuationFunctor ⋙ valuationFunctor ⟶ valuationFunctor where
  app D := Order.DcpoCat.ofHom
    ⟨kleisli id ScottContinuous.id, scottContinuous_kleisli id ScottContinuous.id⟩
  naturality C _ f := Order.DcpoCat.hom_ext fun (M : DcpoValuation (DcpoValuation C)) ↦ by
    apply Valuation.ext
    intro U
    change kleisli id ScottContinuous.id
        (map (map f.hom f.hom.scottContinuous)
          (scottContinuous_map f.hom f.hom.scottContinuous) M) U =
      map f.hom f.hom.scottContinuous (kleisli id ScottContinuous.id M) U
    rw [kleisli_apply]
    simp only [id_eq]
    rw [dcpoIntegral_map (scottContinuous_map f.hom f.hom.scottContinuous) M
      (Valuation.scottContinuous_eval U)]
    rfl

/-- Componentwise evaluation of `valuationMulNatTrans`. -/
@[simp]
theorem valuationMulNatTrans_app_apply (D : Order.DcpoCat.{u})
    (M : DcpoValuation (DcpoValuation D)) :
    dsimp% (valuationMulNatTrans.app D) M = kleisli id ScottContinuous.id M := by
  rfl

private theorem valuation_assoc_aux {D : Type u} [Preorder D]
    (N : DcpoValuation (DcpoValuation (DcpoValuation D))) :
    kleisli id ScottContinuous.id
        (map (kleisli id ScottContinuous.id) (scottContinuous_kleisli id ScottContinuous.id) N) =
      kleisli id ScottContinuous.id (kleisli id ScottContinuous.id N) := by
  apply Valuation.ext
  intro U
  rw [kleisli_apply, kleisli_apply]
  simp only [id_eq]
  rw [dcpoIntegral_map (scottContinuous_kleisli id ScottContinuous.id) N
      (Valuation.scottContinuous_eval U),
    dcpoIntegral_kleisli id ScottContinuous.id N (Valuation.scottContinuous_eval U)]
  rfl

private theorem valuation_right_unit_aux {D : Type u} [Preorder D] (ν : DcpoValuation D) :
    kleisli id ScottContinuous.id (map (unit D) (scottContinuous_unit D) ν) = ν := by
  apply Valuation.ext
  intro U
  rw [kleisli_apply]
  simp only [id_eq]
  rw [dcpoIntegral_map (scottContinuous_unit D) ν (Valuation.scottContinuous_eval U)]
  exact congrArg (fun ρ : DcpoValuation D ↦ ρ U) (kleisli_unit_left ν)

/-- Associativity of multiplication for `valuationFunctor`. -/
theorem valuationFunctor_mul_assoc (D : Order.DcpoCat.{u}) :
    valuationFunctor.map (valuationMulNatTrans.app D) ≫ valuationMulNatTrans.app D =
      valuationMulNatTrans.app (valuationFunctor.obj D) ≫ valuationMulNatTrans.app D :=
  Order.DcpoCat.hom_ext fun N ↦ valuation_assoc_aux N

/-- Left unit law for `valuationFunctor`. -/
theorem valuationFunctor_left_unit (D : Order.DcpoCat.{u}) :
    valuationUnitNatTrans.app (valuationFunctor.obj D) ≫ valuationMulNatTrans.app D =
      𝟙 (valuationFunctor.obj D) :=
  Order.DcpoCat.hom_ext fun ν ↦ kleisli_unit_right id ScottContinuous.id ν

/-- Right unit law for `valuationFunctor`. -/
theorem valuationFunctor_right_unit (D : Order.DcpoCat.{u}) :
    valuationFunctor.map (valuationUnitNatTrans.app D) ≫ valuationMulNatTrans.app D =
      𝟙 (valuationFunctor.obj D) :=
  Order.DcpoCat.hom_ext fun ν ↦ valuation_right_unit_aux ν

/-- The subprobability valuations monad $\mathcal{V}$ on `Order.DcpoCat`. -/
@[expose] noncomputable def valuationMonad : CategoryTheory.Monad Order.DcpoCat.{u} where
  toFunctor := valuationFunctor
  η := valuationUnitNatTrans
  μ := valuationMulNatTrans
  assoc := valuationFunctor_mul_assoc
  left_unit := valuationFunctor_left_unit
  right_unit := valuationFunctor_right_unit

/-- The underlying endofunctor of `valuationMonad` is `valuationFunctor`. -/
@[simp]
theorem valuationMonad_toFunctor :
    (valuationMonad.{u} : Order.DcpoCat.{u} ⥤ Order.DcpoCat.{u}) = valuationFunctor :=
  rfl

/-- The unit of `valuationMonad` is `valuationUnitNatTrans`. -/
@[simp]
theorem valuationMonad_η : valuationMonad.{u}.η = valuationUnitNatTrans :=
  rfl

/-- The multiplication of `valuationMonad` is `valuationMulNatTrans`. -/
@[simp]
theorem valuationMonad_μ : valuationMonad.{u}.μ = valuationMulNatTrans :=
  rfl

end ValuationMonad

/-! ### 2. Categorical Central Valuations Monad $\mathcal{Z}$ and Submonad Inclusion -/

section CentralValuationMonad

/-- The central valuations endofunctor $\mathcal{Z} : \mathbf{DCPO} \to \mathbf{DCPO}$. -/
@[expose] noncomputable def centralFunctor : Order.DcpoCat.{u} ⥤ Order.DcpoCat.{u} where
  obj D := Order.DcpoCat.of (CentralValuation D)
  map f := Order.DcpoCat.ofHom
    ⟨centralMap f.hom f.hom.scottContinuous,
      scottContinuous_centralMap f.hom f.hom.scottContinuous⟩
  map_id D := Order.DcpoCat.hom_ext fun (ν : CentralValuation D) ↦ Subtype.ext <| by
    change (centralMap (id : D → D) ScottContinuous.id ν).1 = ν.1
    rw [coe_centralMap, map_id]
  map_comp {X Y Z} f g := Order.DcpoCat.hom_ext fun (ν : CentralValuation X) ↦ Subtype.ext <| by
    change (centralMap (g.hom ∘ f.hom) (f.hom.scottContinuous.comp g.hom.scottContinuous) ν).1 =
      (centralMap g.hom g.hom.scottContinuous (centralMap f.hom f.hom.scottContinuous ν)).1
    rw [coe_centralMap, coe_centralMap, coe_centralMap, map_comp]

/-- Object action of `centralFunctor`. -/
@[simp]
theorem centralFunctor_obj (D : Order.DcpoCat.{u}) :
    centralFunctor.obj D = Order.DcpoCat.of (CentralValuation D) :=
  rfl

/-- Morphism action of `centralFunctor` evaluated on a central valuation. -/
@[simp]
theorem centralFunctor_map_apply {C D : Order.DcpoCat.{u}} (f : C ⟶ D)
    (ν : CentralValuation C) :
    dsimp% (centralFunctor.map f) ν = centralMap f.hom f.hom.scottContinuous ν :=
  rfl

/-- Unit natural transformation $\eta^{\mathcal{Z}} : \mathrm{Id}_{\mathbf{DCPO}} \Rightarrow
\mathcal{Z}$. -/
noncomputable def centralUnitNatTrans : 𝟭 Order.DcpoCat.{u} ⟶ centralFunctor where
  app D := Order.DcpoCat.ofHom ⟨centralUnit D, scottContinuous_centralUnit D⟩
  naturality C D f := Order.DcpoCat.hom_ext fun x ↦ Subtype.ext <| by
    change (centralUnit D (f x)).1 =
      (centralMap f.hom f.hom.scottContinuous (centralUnit C x)).1
    rw [coe_centralUnit, coe_centralMap, coe_centralUnit, map_unit]

/-- Componentwise evaluation of `centralUnitNatTrans`. -/
@[simp]
theorem centralUnitNatTrans_app_apply (D : Order.DcpoCat.{u}) (x : D) :
    dsimp% (centralUnitNatTrans.app D) x = centralUnit D x := by
  rfl

/-- Multiplication natural transformation $\mu^{\mathcal{Z}} : \mathcal{Z}\mathcal{Z} \Rightarrow
\mathcal{Z}$, given componentwise by $\mathrm{id}^\dagger$. -/
noncomputable def centralMulNatTrans :
    centralFunctor ⋙ centralFunctor ⟶ centralFunctor where
  app D := Order.DcpoCat.ofHom
    ⟨centralKleisli id ScottContinuous.id, scottContinuous_centralKleisli id ScottContinuous.id⟩
  naturality C D f := Order.DcpoCat.hom_ext fun (M : CentralValuation (CentralValuation C)) ↦ by
    apply Subtype.ext
    apply Valuation.ext
    intro U
    change (centralKleisli id ScottContinuous.id
        (centralMap (centralMap f.hom f.hom.scottContinuous)
          (scottContinuous_centralMap f.hom f.hom.scottContinuous) M)).1 U =
      (centralMap f.hom f.hom.scottContinuous (centralKleisli id ScottContinuous.id M)).1 U
    rw [coe_centralKleisli, coe_centralMap, coe_centralMap, coe_centralKleisli, kleisli_apply]
    simp only [id_eq]
    rw [dcpoIntegral_map (h := fun ρ : CentralValuation D ↦ ρ.1 U)
      (scottContinuous_centralMap f.hom f.hom.scottContinuous) M.1
      (CentralValuation.scottContinuous_coe.comp (Valuation.scottContinuous_eval U))]
    have hfun :
        ((fun ρ : CentralValuation D ↦ ρ.1 U) ∘ centralMap f.hom f.hom.scottContinuous) =
          fun ρ : CentralValuation C ↦ map f.hom f.hom.scottContinuous ρ.1 U :=
      funext fun ρ ↦ congrArg (fun ν : DcpoValuation D ↦ ν U)
        (coe_centralMap f.hom f.hom.scottContinuous ρ)
    rw [hfun]
    rfl

/-- Componentwise evaluation of `centralMulNatTrans`. -/
@[simp]
theorem centralMulNatTrans_app_apply (D : Order.DcpoCat.{u})
    (M : CentralValuation (CentralValuation D)) :
    dsimp% (centralMulNatTrans.app D) M = centralKleisli id ScottContinuous.id M := by
  rfl

private theorem central_assoc_aux {D : Type u} [Preorder D]
    (N : CentralValuation (CentralValuation (CentralValuation D))) :
    centralKleisli id ScottContinuous.id
        (centralMap (centralKleisli id ScottContinuous.id)
          (scottContinuous_centralKleisli id ScottContinuous.id) N) =
      centralKleisli id ScottContinuous.id (centralKleisli id ScottContinuous.id N) := by
  apply Subtype.ext
  apply Valuation.ext
  intro U
  rw [coe_centralKleisli, coe_centralMap, coe_centralKleisli, coe_centralKleisli,
    kleisli_apply, kleisli_apply]
  simp only [id_eq]
  rw [dcpoIntegral_map (h := fun ρ : CentralValuation D ↦ ρ.1 U)
      (scottContinuous_centralKleisli id ScottContinuous.id) N.1
      (CentralValuation.scottContinuous_coe.comp (Valuation.scottContinuous_eval U)),
    dcpoIntegral_kleisli (f := fun M : CentralValuation (CentralValuation D) ↦ M.1)
      (g := fun ρ : CentralValuation D ↦ ρ.1 U)
      CentralValuation.scottContinuous_coe N.1
      (CentralValuation.scottContinuous_coe.comp (Valuation.scottContinuous_eval U))]
  rfl

private theorem central_right_unit_aux {D : Type u} [Preorder D] (ν : CentralValuation D) :
    centralKleisli id ScottContinuous.id
      (centralMap (centralUnit D) (scottContinuous_centralUnit D) ν) = ν := by
  apply Subtype.ext
  apply Valuation.ext
  intro U
  rw [coe_centralKleisli, coe_centralMap, kleisli_apply]
  simp only [id_eq]
  rw [dcpoIntegral_map (h := fun ρ : CentralValuation D ↦ ρ.1 U)
    (scottContinuous_centralUnit D) ν.1
    (CentralValuation.scottContinuous_coe.comp (Valuation.scottContinuous_eval U))]
  exact congrArg (fun ρ : DcpoValuation D ↦ ρ U) (kleisli_unit_left ν.1)

/-- Associativity of multiplication for `centralFunctor`. -/
theorem centralFunctor_mul_assoc (D : Order.DcpoCat.{u}) :
    centralFunctor.map (centralMulNatTrans.app D) ≫ centralMulNatTrans.app D =
      centralMulNatTrans.app (centralFunctor.obj D) ≫ centralMulNatTrans.app D :=
  Order.DcpoCat.hom_ext fun N ↦ central_assoc_aux N

/-- Left unit law for `centralFunctor`. -/
theorem centralFunctor_left_unit (D : Order.DcpoCat.{u}) :
    centralUnitNatTrans.app (centralFunctor.obj D) ≫ centralMulNatTrans.app D =
      𝟙 (centralFunctor.obj D) :=
  Order.DcpoCat.hom_ext fun ν ↦ centralKleisli_centralUnit_right id ScottContinuous.id ν

/-- Right unit law for `centralFunctor`. -/
theorem centralFunctor_right_unit (D : Order.DcpoCat.{u}) :
    centralFunctor.map (centralUnitNatTrans.app D) ≫ centralMulNatTrans.app D =
      𝟙 (centralFunctor.obj D) :=
  Order.DcpoCat.hom_ext fun ν ↦ central_right_unit_aux ν

/-- The central valuations monad $\mathcal{Z}$ on `Order.DcpoCat`. -/
@[expose] noncomputable def centralValuationMonad : CategoryTheory.Monad Order.DcpoCat.{u} where
  toFunctor := centralFunctor
  η := centralUnitNatTrans
  μ := centralMulNatTrans
  assoc := centralFunctor_mul_assoc
  left_unit := centralFunctor_left_unit
  right_unit := centralFunctor_right_unit

/-- The underlying endofunctor of `centralValuationMonad` is `centralFunctor`. -/
@[simp]
theorem centralValuationMonad_toFunctor :
    (centralValuationMonad.{u} : Order.DcpoCat.{u} ⥤ Order.DcpoCat.{u}) = centralFunctor :=
  rfl

/-- The unit of `centralValuationMonad` is `centralUnitNatTrans`. -/
@[simp]
theorem centralValuationMonad_η : centralValuationMonad.{u}.η = centralUnitNatTrans :=
  rfl

/-- The multiplication of `centralValuationMonad` is `centralMulNatTrans`. -/
@[simp]
theorem centralValuationMonad_μ : centralValuationMonad.{u}.μ = centralMulNatTrans :=
  rfl

/-- The submonad inclusion morphism $\mathcal{Z} \hookrightarrow \mathcal{V}$ of monads on
`Order.DcpoCat`, given componentwise by `Subtype.val`. -/
noncomputable def centralSubmonadHom :
    CategoryTheory.MonadHom centralValuationMonad.{u} valuationMonad.{u} where
  app D := Order.DcpoCat.ofHom
    ⟨(Subtype.val : CentralValuation D → DcpoValuation D),
      CentralValuation.scottContinuous_coe⟩
  naturality _ _ f := Order.DcpoCat.hom_ext fun ν ↦
    coe_centralMap f.hom f.hom.scottContinuous ν
  app_η D := Order.DcpoCat.hom_ext fun x ↦ coe_centralUnit D x
  app_μ D := Order.DcpoCat.hom_ext fun (M : CentralValuation (CentralValuation D)) ↦ by
    apply Valuation.ext
    intro U
    change (centralKleisli id ScottContinuous.id M).1 U =
      kleisli id ScottContinuous.id
        (centralMap (Subtype.val : CentralValuation D → DcpoValuation D)
          CentralValuation.scottContinuous_coe M).1 U
    rw [coe_centralKleisli, coe_centralMap, kleisli_apply, kleisli_apply]
    simp only [id_eq]
    rw [dcpoIntegral_map CentralValuation.scottContinuous_coe M.1
      (Valuation.scottContinuous_eval U)]
    rfl

/-- Componentwise evaluation of `centralSubmonadHom`. -/
@[simp]
theorem centralSubmonadHom_app_apply (D : Order.DcpoCat.{u}) (ν : CentralValuation D) :
    dsimp% (centralSubmonadHom.app D) ν = (ν : DcpoValuation D) := by
  rfl

/-- Each component of `centralSubmonadHom` is a monomorphism in `Order.DcpoCat`. -/
theorem centralSubmonadHom_mono (D : Order.DcpoCat.{u}) :
    CategoryTheory.Mono (centralSubmonadHom.app D) :=
  ⟨fun {Z} _ _ h ↦ Order.DcpoCat.hom_ext fun z ↦
    Subtype.ext (congrArg (fun k : Z ⟶ valuationFunctor.obj D ↦ k z) h)⟩

end CentralValuationMonad

/-! ### 3. Tensorial Strength, Costrength, and the Five Kock–Moggi Strong-Monad Laws -/

section StrengthAndCostrength

section ValuationStrengthSection

variable {B C C' D D' : Type*}
  [Preorder B] [Preorder C] [Preorder C'] [Preorder D] [Preorder D']

/-- Tensorial strength $t_{C, D} : C \times \mathcal{V}D \to \mathcal{V}(C \times D)$ of
$\mathcal{V}$, pushing a valuation forward along $y \mapsto (x, y)$. -/
noncomputable def valuationStrength (p : C × DcpoValuation D) : DcpoValuation (C × D) :=
  map (Prod.mk p.1) (scottContinuous_prodMk_left p.1) p.2

/-- Unfolding equation for `valuationStrength`. -/
theorem valuationStrength_def (p : C × DcpoValuation D) :
    valuationStrength p = map (Prod.mk p.1) (scottContinuous_prodMk_left p.1) p.2 := by
  rfl

/-- Evaluation of `valuationStrength` on a pair `(x, ν)`. -/
theorem valuationStrength_mk (x : C) (ν : DcpoValuation D) :
    valuationStrength (x, ν) = map (Prod.mk x) (scottContinuous_prodMk_left x) ν := by
  rfl

/-- Choquet integral against `valuationStrength (x, ν)`. -/
theorem dcpoIntegral_valuationStrength (x : C) (ν : DcpoValuation D)
    {h : C × D → I} (hh : ScottContinuous h) :
    dcpoIntegral (valuationStrength (x, ν)) h = dcpoIntegral ν (fun y : D ↦ h (x, y)) :=
  dcpoIntegral_map (scottContinuous_prodMk_left x) ν hh

/-- Joint Scott-continuity of `valuationStrength`. -/
theorem scottContinuous_valuationStrength :
    ScottContinuous (valuationStrength (C := C) (D := D)) := by
  refine scottContinuous_prod_of_scottContinuous_sep (fun ν ↦ ?_) (fun x ↦ ?_)
  · rw [Valuation.scottContinuous_iff_forall_apply]
    intro W
    have hfun :
        (fun x : C ↦ valuationStrength (x, ν) W) =
          fun x : C ↦
            dcpoIntegral ν (fun y : D ↦ openIndicator 1 W (Topology.WithScott.toScott (x, y))) := by
      ext x
      rw [← dcpoIntegral_openIndicator_one (valuationStrength (x, ν)) W,
        dcpoIntegral_valuationStrength x ν (scottContinuous_openIndicator_one W)]
    rw [hfun]
    exact scottContinuous_dcpoIntegral_fst ν (scottContinuous_openIndicator_one W)
  · exact scottContinuous_map (Prod.mk x) (scottContinuous_prodMk_left x)

/-- Bundled `Order.DcpoCat` morphism for the tensorial strength of $\mathcal{V}$. -/
noncomputable def valuationStrengthHom (X Y : Order.DcpoCat.{u}) :
    Order.DcpoCat.of (X × DcpoValuation Y) ⟶ Order.DcpoCat.of (DcpoValuation (X × Y)) :=
  Order.DcpoCat.ofHom ⟨valuationStrength, scottContinuous_valuationStrength⟩

/-- Pointwise evaluation of `valuationStrengthHom`. -/
@[simp]
theorem valuationStrengthHom_apply (X Y : Order.DcpoCat.{u}) (p : X × DcpoValuation Y) :
    valuationStrengthHom X Y p = valuationStrength p := by
  rfl

/-- Tensorial costrength $t'_{C, D} : \mathcal{V}C \times D \to \mathcal{V}(C \times D)$ of
$\mathcal{V}$, pushing a valuation forward along $x \mapsto (x, y)$. -/
noncomputable def valuationCostrength (p : DcpoValuation C × D) : DcpoValuation (C × D) :=
  map (fun x : C ↦ (x, p.2)) (scottContinuous_prodMk_right p.2) p.1

/-- Unfolding equation for `valuationCostrength`. -/
theorem valuationCostrength_def (p : DcpoValuation C × D) :
    valuationCostrength p =
      map (fun x : C ↦ (x, p.2)) (scottContinuous_prodMk_right p.2) p.1 := by
  rfl

/-- Evaluation of `valuationCostrength` on a pair `(ν, y)`. -/
theorem valuationCostrength_mk (ν : DcpoValuation C) (y : D) :
    valuationCostrength (ν, y) = map (fun x : C ↦ (x, y)) (scottContinuous_prodMk_right y) ν := by
  rfl

/-- Choquet integral against `valuationCostrength (ν, y)`. -/
theorem dcpoIntegral_valuationCostrength (ν : DcpoValuation C) (y : D)
    {h : C × D → I} (hh : ScottContinuous h) :
    dcpoIntegral (valuationCostrength (ν, y)) h = dcpoIntegral ν (fun x : C ↦ h (x, y)) :=
  dcpoIntegral_map (scottContinuous_prodMk_right y) ν hh

/-- Joint Scott-continuity of `valuationCostrength`. -/
theorem scottContinuous_valuationCostrength :
    ScottContinuous (valuationCostrength (C := C) (D := D)) := by
  refine scottContinuous_prod_of_scottContinuous_sep (fun y ↦ ?_) (fun ν ↦ ?_)
  · exact scottContinuous_map (fun x : C ↦ (x, y)) (scottContinuous_prodMk_right y)
  · rw [Valuation.scottContinuous_iff_forall_apply]
    intro W
    have hfun :
        (fun y : D ↦ valuationCostrength (ν, y) W) =
          fun y : D ↦
            dcpoIntegral ν (fun x : C ↦ openIndicator 1 W (Topology.WithScott.toScott (x, y))) := by
      ext y
      rw [← dcpoIntegral_openIndicator_one (valuationCostrength (ν, y)) W,
        dcpoIntegral_valuationCostrength ν y (scottContinuous_openIndicator_one W)]
    rw [hfun]
    exact scottContinuous_dcpoIntegral_snd ν (scottContinuous_openIndicator_one W)

/-- Bundled `Order.DcpoCat` morphism for the tensorial costrength of $\mathcal{V}$. -/
noncomputable def valuationCostrengthHom (X Y : Order.DcpoCat.{u}) :
    Order.DcpoCat.of (DcpoValuation X × Y) ⟶ Order.DcpoCat.of (DcpoValuation (X × Y)) :=
  Order.DcpoCat.ofHom ⟨valuationCostrength, scottContinuous_valuationCostrength⟩

/-- Pointwise evaluation of `valuationCostrengthHom`. -/
@[simp]
theorem valuationCostrengthHom_apply (X Y : Order.DcpoCat.{u}) (p : DcpoValuation X × Y) :
    valuationCostrengthHom X Y p = valuationCostrength p := by
  rfl

/-- Naturality of `valuationStrength` in both arguments (Kock–Moggi strong-monad naturality). -/
theorem valuationStrength_natural {f : C → C'} (hf : ScottContinuous f)
    {g : D → D'} (hg : ScottContinuous g) (x : C) (ν : DcpoValuation D) :
    map (Prod.map f g)
        (ScottContinuous.prodMk (ScottContinuous.fst.comp hf) (ScottContinuous.snd.comp hg))
        (valuationStrength (x, ν)) =
      valuationStrength (f x, map g hg ν) := by
  apply Valuation.ext
  intro W
  rfl

/-- Left unitor law for `valuationStrength` (Kock–Moggi strong-monad unitor). -/
@[simp]
theorem valuationStrength_snd (x : C) (ν : DcpoValuation D) :
    map Prod.snd ScottContinuous.snd (valuationStrength (x, ν)) = ν := by
  rw [valuationStrength_mk, ← map_comp]
  exact map_id ν

/-- Associativity law for `valuationStrength` (Kock–Moggi strong-monad associativity). -/
theorem valuationStrength_assoc (b : B) (c : C) (ν : DcpoValuation D) :
    map (fun p : (B × C) × D ↦ (p.1.1, (p.1.2, p.2)))
        (ScottContinuous.prodMk (ScottContinuous.fst.comp ScottContinuous.fst)
          (ScottContinuous.prodMk (ScottContinuous.fst.comp ScottContinuous.snd)
            ScottContinuous.snd))
        (valuationStrength ((b, c), ν)) =
      valuationStrength (b, valuationStrength (c, ν)) := by
  apply Valuation.ext
  intro W
  rfl

/-- Unit law for `valuationStrength` (Kock–Moggi strong-monad unit compatibility). -/
@[simp]
theorem valuationStrength_unit (x : C) (y : D) :
    valuationStrength (x, unit D y) = unit (C × D) (x, y) :=
  map_unit (Prod.mk x) (scottContinuous_prodMk_left x) y

/-- Multiplication law for `valuationStrength` (Kock–Moggi strong-monad multiplication law). -/
theorem valuationStrength_mul (x : C) (M : DcpoValuation (DcpoValuation D)) :
    kleisli id ScottContinuous.id
        (map (fun μ : DcpoValuation D ↦ valuationStrength (x, μ))
          ((scottContinuous_prodMk_left x).comp scottContinuous_valuationStrength) M) =
      valuationStrength (x, kleisli id ScottContinuous.id M) := by
  apply Valuation.ext
  intro W
  rw [kleisli_apply]
  simp only [id_eq]
  rw [dcpoIntegral_map (g := fun μ : DcpoValuation D ↦ valuationStrength (x, μ))
    ((scottContinuous_prodMk_left x).comp scottContinuous_valuationStrength) M
    (Valuation.scottContinuous_eval W)]
  rfl

/-- Symmetry between costrength and strength for $\mathcal{V}$. -/
theorem valuationCostrength_eq_map_swap_valuationStrength (ν : DcpoValuation C) (y : D) :
    valuationCostrength (ν, y) =
      map Prod.swap (ScottContinuous.prodMk ScottContinuous.snd ScottContinuous.fst)
        (valuationStrength (y, ν)) := by
  apply Valuation.ext
  intro W
  rfl

end ValuationStrengthSection

section CentralStrengthSection

variable {B C C' D D' : Type u}
  [Preorder B] [Preorder C] [Preorder C'] [Preorder D] [Preorder D']

/-- Tensorial strength $t^{\mathcal{Z}}_{C, D} : C \times \mathcal{Z}D \to
\mathcal{Z}(C \times D)$ of $\mathcal{Z}$, (co)restricted from `valuationStrength`. -/
noncomputable def centralStrength (p : C × CentralValuation D) : CentralValuation (C × D) :=
  ⟨valuationStrength (p.1, p.2.1),
    isCentralValuation_map (scottContinuous_prodMk_left p.1) p.2.2⟩

/-- Coercion of `centralStrength p` to `DcpoValuation (C × D)` agrees with `valuationStrength`. -/
@[simp]
theorem coe_centralStrength (p : C × CentralValuation D) :
    (centralStrength p : DcpoValuation (C × D)) = valuationStrength (p.1, p.2.1) := by
  rfl

/-- Joint Scott-continuity of `centralStrength`. -/
theorem scottContinuous_centralStrength :
    ScottContinuous (centralStrength (C := C) (D := D)) := by
  rw [CentralValuation.scottContinuous_iff_coe]
  exact (ScottContinuous.prodMk ScottContinuous.fst
    (ScottContinuous.snd.comp CentralValuation.scottContinuous_coe)).comp
      scottContinuous_valuationStrength

/-- Bundled `Order.DcpoCat` morphism for the tensorial strength of $\mathcal{Z}$. -/
noncomputable def centralStrengthHom (X Y : Order.DcpoCat.{u}) :
    Order.DcpoCat.of (X × CentralValuation Y) ⟶ Order.DcpoCat.of (CentralValuation (X × Y)) :=
  Order.DcpoCat.ofHom ⟨centralStrength, scottContinuous_centralStrength⟩

/-- Pointwise evaluation of `centralStrengthHom`. -/
@[simp]
theorem centralStrengthHom_apply (X Y : Order.DcpoCat.{u}) (p : X × CentralValuation Y) :
    centralStrengthHom X Y p = centralStrength p := by
  rfl

/-- Tensorial costrength $t'^{\mathcal{Z}}_{C, D} : \mathcal{Z}C \times D \to
\mathcal{Z}(C \times D)$ of $\mathcal{Z}$, (co)restricted from `valuationCostrength`. -/
noncomputable def centralCostrength (p : CentralValuation C × D) : CentralValuation (C × D) :=
  ⟨valuationCostrength (p.1.1, p.2),
    isCentralValuation_map (scottContinuous_prodMk_right p.2) p.1.2⟩

/-- Coercion of `centralCostrength p` to `DcpoValuation (C × D)` agrees with
`valuationCostrength`. -/
@[simp]
theorem coe_centralCostrength (p : CentralValuation C × D) :
    (centralCostrength p : DcpoValuation (C × D)) = valuationCostrength (p.1.1, p.2) := by
  rfl

/-- Joint Scott-continuity of `centralCostrength`. -/
theorem scottContinuous_centralCostrength :
    ScottContinuous (centralCostrength (C := C) (D := D)) := by
  rw [CentralValuation.scottContinuous_iff_coe]
  exact (ScottContinuous.prodMk
    (ScottContinuous.fst.comp CentralValuation.scottContinuous_coe)
    ScottContinuous.snd).comp scottContinuous_valuationCostrength

/-- Bundled `Order.DcpoCat` morphism for the tensorial costrength of $\mathcal{Z}$. -/
noncomputable def centralCostrengthHom (X Y : Order.DcpoCat.{u}) :
    Order.DcpoCat.of (CentralValuation X × Y) ⟶ Order.DcpoCat.of (CentralValuation (X × Y)) :=
  Order.DcpoCat.ofHom ⟨centralCostrength, scottContinuous_centralCostrength⟩

/-- Pointwise evaluation of `centralCostrengthHom`. -/
@[simp]
theorem centralCostrengthHom_apply (X Y : Order.DcpoCat.{u}) (p : CentralValuation X × Y) :
    centralCostrengthHom X Y p = centralCostrength p := by
  rfl

/-- Naturality of `centralStrength` in both arguments (Kock–Moggi strong-monad naturality). -/
theorem centralStrength_natural {f : C → C'} (hf : ScottContinuous f)
    {g : D → D'} (hg : ScottContinuous g) (x : C) (ν : CentralValuation D) :
    centralMap (Prod.map f g)
        (ScottContinuous.prodMk (ScottContinuous.fst.comp hf) (ScottContinuous.snd.comp hg))
        (centralStrength (x, ν)) =
      centralStrength (f x, centralMap g hg ν) := by
  apply Subtype.ext
  rw [coe_centralMap, coe_centralStrength, coe_centralStrength, coe_centralMap]
  exact valuationStrength_natural hf hg x ν.1

/-- Left unitor law for `centralStrength` (Kock–Moggi strong-monad unitor). -/
@[simp]
theorem centralStrength_snd (x : C) (ν : CentralValuation D) :
    centralMap (Prod.snd : C × D → D) ScottContinuous.snd (centralStrength (x, ν)) = ν := by
  apply Subtype.ext
  rw [coe_centralMap, coe_centralStrength]
  exact valuationStrength_snd x ν.1

/-- Associativity law for `centralStrength` (Kock–Moggi strong-monad associativity). -/
theorem centralStrength_assoc (b : B) (c : C) (ν : CentralValuation D) :
    centralMap (fun p : (B × C) × D ↦ (p.1.1, (p.1.2, p.2)))
        (ScottContinuous.prodMk (ScottContinuous.fst.comp ScottContinuous.fst)
          (ScottContinuous.prodMk (ScottContinuous.fst.comp ScottContinuous.snd)
            ScottContinuous.snd))
        (centralStrength ((b, c), ν)) =
      centralStrength (b, centralStrength (c, ν)) := by
  apply Subtype.ext
  rw [coe_centralMap, coe_centralStrength, coe_centralStrength, coe_centralStrength]
  exact valuationStrength_assoc b c ν.1

/-- Unit law for `centralStrength` (Kock–Moggi strong-monad unit compatibility). -/
@[simp]
theorem centralStrength_unit (x : C) (y : D) :
    centralStrength (x, centralUnit D y) = centralUnit (C × D) (x, y) := by
  apply Subtype.ext
  rw [coe_centralStrength, coe_centralUnit, coe_centralUnit]
  exact valuationStrength_unit x y

/-- Multiplication law for `centralStrength` (Kock–Moggi strong-monad multiplication law). -/
theorem centralStrength_mul (x : C) (M : CentralValuation (CentralValuation D)) :
    centralKleisli id ScottContinuous.id
        (centralMap (fun μ : CentralValuation D ↦ centralStrength (x, μ))
          ((scottContinuous_prodMk_left x).comp scottContinuous_centralStrength) M) =
      centralStrength (x, centralKleisli id ScottContinuous.id M) := by
  apply Subtype.ext
  apply Valuation.ext
  intro W
  rw [coe_centralKleisli, coe_centralMap, coe_centralStrength, coe_centralKleisli, kleisli_apply]
  simp only [id_eq]
  rw [dcpoIntegral_map (g := fun μ : CentralValuation D ↦ centralStrength (x, μ))
    (h := fun ρ : CentralValuation (C × D) ↦ ρ.1 W)
    ((scottContinuous_prodMk_left x).comp scottContinuous_centralStrength) M.1
    (CentralValuation.scottContinuous_coe.comp (Valuation.scottContinuous_eval W))]
  rfl

/-- Symmetry between costrength and strength for $\mathcal{Z}$. -/
theorem centralCostrength_eq_map_swap_centralStrength (ν : CentralValuation C) (y : D) :
    centralCostrength (ν, y) =
      centralMap Prod.swap (ScottContinuous.prodMk ScottContinuous.snd ScottContinuous.fst)
        (centralStrength (y, ν)) := by
  apply Subtype.ext
  rw [coe_centralCostrength, coe_centralMap, coe_centralStrength]
  exact valuationCostrength_eq_map_swap_valuationStrength ν.1 y

end CentralStrengthSection

end StrengthAndCostrength

/-! ### 4. Monadic Products, Exact Fubini Equivalence, and Commutativity -/

section MonadicProductsAndCommutativity

section ValuationProducts

variable {D E : Type*} [Preorder D] [Preorder E]

/-- Left monadic product valuation $\nu \otimes_L \mu \in \mathcal{V}(D \times E)$. -/
noncomputable def valuationProdLeft (ν : DcpoValuation D) (μ : DcpoValuation E) :
    DcpoValuation (D × E) :=
  kleisli (fun x : D ↦ valuationStrength (x, μ))
    ((scottContinuous_prodMk_right μ).comp scottContinuous_valuationStrength) ν

/-- Right monadic product valuation $\nu \otimes_R \mu \in \mathcal{V}(D \times E)$. -/
noncomputable def valuationProdRight (ν : DcpoValuation D) (μ : DcpoValuation E) :
    DcpoValuation (D × E) :=
  kleisli (fun y : E ↦ valuationCostrength (ν, y))
    ((scottContinuous_prodMk_left ν).comp scottContinuous_valuationCostrength) μ

/-- Double-strength factorization of `valuationProdLeft`. -/
theorem valuationProdLeft_eq_mul_map_strength_costrength
    (ν : DcpoValuation D) (μ : DcpoValuation E) :
    valuationProdLeft ν μ =
      kleisli id ScottContinuous.id
        (map valuationStrength scottContinuous_valuationStrength
          (valuationCostrength (ν, μ))) := by
  apply Valuation.ext
  intro W
  rw [valuationProdLeft, kleisli_apply, kleisli_apply]
  simp only [id_eq]
  rw [dcpoIntegral_map scottContinuous_valuationStrength (valuationCostrength (ν, μ))
      (Valuation.scottContinuous_eval W),
    dcpoIntegral_valuationCostrength ν μ
      (scottContinuous_valuationStrength.comp (Valuation.scottContinuous_eval W))]
  rfl

/-- Double-strength factorization of `valuationProdRight`. -/
theorem valuationProdRight_eq_mul_map_costrength_strength
    (ν : DcpoValuation D) (μ : DcpoValuation E) :
    valuationProdRight ν μ =
      kleisli id ScottContinuous.id
        (map valuationCostrength scottContinuous_valuationCostrength
          (valuationStrength (ν, μ))) := by
  apply Valuation.ext
  intro W
  rw [valuationProdRight, kleisli_apply, kleisli_apply]
  simp only [id_eq]
  rw [dcpoIntegral_map scottContinuous_valuationCostrength (valuationStrength (ν, μ))
      (Valuation.scottContinuous_eval W),
    dcpoIntegral_valuationStrength ν μ
      (scottContinuous_valuationCostrength.comp (Valuation.scottContinuous_eval W))]
  rfl

/-- Evaluation of `valuationProdLeft ν μ` on a Scott-open subset `W` of `D × E`. -/
theorem valuationProdLeft_apply (ν : DcpoValuation D) (μ : DcpoValuation E)
    (W : Opens (Topology.WithScott (D × E))) :
    valuationProdLeft ν μ W =
      dcpoIntegral ν (fun x : D ↦
        dcpoIntegral μ (fun y : E ↦
          openIndicator 1 W (Topology.WithScott.toScott (x, y)))) := by
  rw [valuationProdLeft, kleisli_apply]
  refine congrArg (dcpoIntegral ν) (funext fun x ↦ ?_)
  rw [← dcpoIntegral_openIndicator_one (valuationStrength (x, μ)) W,
    dcpoIntegral_valuationStrength x μ (scottContinuous_openIndicator_one W)]

/-- Evaluation of `valuationProdRight ν μ` on a Scott-open subset `W` of `D × E`. -/
theorem valuationProdRight_apply (ν : DcpoValuation D) (μ : DcpoValuation E)
    (W : Opens (Topology.WithScott (D × E))) :
    valuationProdRight ν μ W =
      dcpoIntegral μ (fun y : E ↦
        dcpoIntegral ν (fun x : D ↦
          openIndicator 1 W (Topology.WithScott.toScott (x, y)))) := by
  rw [valuationProdRight, kleisli_apply]
  refine congrArg (dcpoIntegral μ) (funext fun y ↦ ?_)
  rw [← dcpoIntegral_openIndicator_one (valuationCostrength (ν, y)) W,
    dcpoIntegral_valuationCostrength ν y (scottContinuous_openIndicator_one W)]

/-- Choquet integral of a Scott-continuous function against `valuationProdLeft ν μ`. -/
theorem dcpoIntegral_valuationProdLeft (ν : DcpoValuation D) (μ : DcpoValuation E)
    {h : D × E → I} (hh : ScottContinuous h) :
    dcpoIntegral (valuationProdLeft ν μ) h =
      dcpoIntegral ν (fun x : D ↦ dcpoIntegral μ (fun y : E ↦ h (x, y))) := by
  rw [valuationProdLeft, dcpoIntegral_kleisli _ _ ν hh]
  exact congrArg (dcpoIntegral ν) (funext fun x ↦ dcpoIntegral_valuationStrength x μ hh)

/-- Choquet integral of a Scott-continuous function against `valuationProdRight ν μ`. -/
theorem dcpoIntegral_valuationProdRight (ν : DcpoValuation D) (μ : DcpoValuation E)
    {h : D × E → I} (hh : ScottContinuous h) :
    dcpoIntegral (valuationProdRight ν μ) h =
      dcpoIntegral μ (fun y : E ↦ dcpoIntegral ν (fun x : D ↦ h (x, y))) := by
  rw [valuationProdRight, dcpoIntegral_kleisli _ _ μ hh]
  exact congrArg (dcpoIntegral μ) (funext fun y ↦ dcpoIntegral_valuationCostrength ν y hh)

/-- **Exact Fubini Equivalence**: `valuationProdLeft ν μ = valuationProdRight ν μ` if and only if
the iterated Choquet integrals of every Scott-continuous `h : D × E → unitInterval` commute. -/
theorem valuationProdLeft_eq_valuationProdRight_iff_fubini
    (ν : DcpoValuation D) (μ : DcpoValuation E) :
    valuationProdLeft ν μ = valuationProdRight ν μ ↔
      ∀ {h : D × E → I}, ScottContinuous h →
        dcpoIntegral ν (fun x : D ↦ dcpoIntegral μ (fun y : E ↦ h (x, y))) =
          dcpoIntegral μ (fun y : E ↦ dcpoIntegral ν (fun x : D ↦ h (x, y))) := by
  constructor
  · intro heq h hh
    rw [← dcpoIntegral_valuationProdLeft ν μ hh, ← dcpoIntegral_valuationProdRight ν μ hh, heq]
  · intro hfub
    apply Valuation.ext
    intro W
    rw [valuationProdLeft_apply, valuationProdRight_apply]
    exact hfub (scottContinuous_openIndicator_one W)

end ValuationProducts

section CentralProductsAndEquivalences

variable {D E : Type u} [Preorder D] [Preorder E]

/-- Left monadic product $\nu \otimes^{\mathcal{Z}}_L \mu \in \mathcal{Z}(D \times E)$ of two
central valuations. -/
noncomputable def centralProdLeft (ν : CentralValuation D) (μ : CentralValuation E) :
    CentralValuation (D × E) :=
  centralKleisli (fun x : D ↦ centralStrength (x, μ))
    ((scottContinuous_prodMk_right μ).comp scottContinuous_centralStrength) ν

/-- Right monadic product $\nu \otimes^{\mathcal{Z}}_R \mu \in \mathcal{Z}(D \times E)$ of two
central valuations. -/
noncomputable def centralProdRight (ν : CentralValuation D) (μ : CentralValuation E) :
    CentralValuation (D × E) :=
  centralKleisli (fun y : E ↦ centralCostrength (ν, y))
    ((scottContinuous_prodMk_left ν).comp scottContinuous_centralCostrength) μ

/-- Coercion of `centralProdLeft ν μ` to `DcpoValuation (D × E)` is `valuationProdLeft ν.1 μ.1`. -/
@[simp]
theorem coe_centralProdLeft (ν : CentralValuation D) (μ : CentralValuation E) :
    (centralProdLeft ν μ : DcpoValuation (D × E)) = valuationProdLeft ν.1 μ.1 := by
  rfl

/-- Coercion of `centralProdRight ν μ` to `DcpoValuation (D × E)` is
`valuationProdRight ν.1 μ.1`. -/
@[simp]
theorem coe_centralProdRight (ν : CentralValuation D) (μ : CentralValuation E) :
    (centralProdRight ν μ : DcpoValuation (D × E)) = valuationProdRight ν.1 μ.1 := by
  rfl

/-- Fubini identity for central valuations: iterated Choquet integrals against central valuations
commute for every Scott-continuous function `h : D × E → unitInterval`. -/
theorem centralIntegral_fubini {C : Type u} {F : Type u} [Preorder C] [PartialOrder F]
    [Order.IsDirectedComplete F] (ν : CentralValuation C) (μ : CentralValuation F)
    {h : C × F → I} (hh : ScottContinuous h) :
    dcpoIntegral ν.1 (fun x : C ↦ dcpoIntegral μ.1 (fun y : F ↦ h (x, y))) =
      dcpoIntegral μ.1 (fun y : F ↦ dcpoIntegral ν.1 (fun x : C ↦ h (x, y))) :=
  ν.2 F μ.1 hh

/-- Commutativity of the central valuations monad $\mathcal{Z}$: left and right monadic products
of central valuations coincide. -/
theorem centralProdLeft_eq_centralProdRight {C : Type u} {F : Type u} [Preorder C]
    [PartialOrder F] [Order.IsDirectedComplete F]
    (ν : CentralValuation C) (μ : CentralValuation F) :
    centralProdLeft ν μ = centralProdRight ν μ := by
  apply Subtype.ext
  rw [coe_centralProdLeft, coe_centralProdRight,
    valuationProdLeft_eq_valuationProdRight_iff_fubini]
  intro h hh
  exact centralIntegral_fubini ν μ hh

/-- $\mathcal{Z} = \mathcal{V}$ on all dcpos if and only if the Fubini equation holds for all
dcpos, valuations, and Scott-continuous integrands. -/
theorem forall_centralValuations_eq_univ_iff_fubini :
    (∀ (C : Type u) [PartialOrder C] [Order.IsDirectedComplete C],
        centralValuations C = Set.univ) ↔
      (∀ (C F : Type u) [PartialOrder C] [Order.IsDirectedComplete C]
          [PartialOrder F] [Order.IsDirectedComplete F]
          (ν : DcpoValuation C) (μ : DcpoValuation F) {h : C × F → I},
          ScottContinuous h →
          dcpoIntegral ν (fun x : C ↦ dcpoIntegral μ (fun y : F ↦ h (x, y))) =
            dcpoIntegral μ (fun y : F ↦ dcpoIntegral ν (fun x : C ↦ h (x, y)))) := by
  constructor
  · intro hZ C F _ _ _ _ ν μ h hh
    have hν : ν ∈ centralValuations C := by
      rw [hZ C]
      exact Set.mem_univ ν
    exact hν F μ hh
  · intro hFub C _ _
    exact Set.eq_univ_iff_forall.mpr fun ν F _ _ μ h hh ↦ hFub C F ν μ hh

/-- $\mathcal{Z} = \mathcal{V}$ on all dcpos if and only if the valuations monad $\mathcal{V}$ is
commutative on $\mathbf{DCPO}$. -/
theorem forall_centralValuations_eq_univ_iff_valuation_commutative :
    (∀ (C : Type u) [PartialOrder C] [Order.IsDirectedComplete C],
        centralValuations C = Set.univ) ↔
      (∀ (C F : Type u) [PartialOrder C] [Order.IsDirectedComplete C]
          [PartialOrder F] [Order.IsDirectedComplete F]
          (ν : DcpoValuation C) (μ : DcpoValuation F),
          valuationProdLeft ν μ = valuationProdRight ν μ) := by
  rw [forall_centralValuations_eq_univ_iff_fubini.{u}]
  constructor
  · intro hFub C F _ _ _ _ ν μ
    rw [valuationProdLeft_eq_valuationProdRight_iff_fubini]
    intro h hh
    exact hFub C F ν μ hh
  · intro hComm C F _ _ _ _ ν μ h hh
    exact (valuationProdLeft_eq_valuationProdRight_iff_fubini ν μ).mp (hComm C F ν μ) hh

end CentralProductsAndEquivalences

end MonadicProductsAndCommutativity

end Papers.arxiv_2111_10873
