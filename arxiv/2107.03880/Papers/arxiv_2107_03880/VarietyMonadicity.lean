module
/- Source paper attribution (adapted work):
   Authors: Chase Ford, Stefan Milius, and Lutz Schröder.
   Title: "Monads on Categories of Relational Structures", arXiv:2107.03880 (v1),
   https://arxiv.org/abs/2107.03880.
   Copyright © Matthew C. Ford and Stefan Milius and Lutz Schröder (2021),
   retained under CC BY 4.0.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 disclaimer of warranties).
   Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: this adapted work does not imply endorsement by the authors or licensor. -/

public import PaperLib.CategoryTheory.Presentable.Reflection
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Papers.arxiv_2107_03880.AlgebraicTheories

/-!
# Accessibility, Reflectivity, and Monadicity of Relational Varieties

We establish that the variety `Variety T = Alg(Σ, E)` of models of any `κ`-ary relational
algebraic theory `T` over a Horn theory `H` is closed in `AlgSigma T.signature` under
`κ`-filtered colimits, subalgebras, products, and `{u, u}`-sized limits. Using the cardinality
bound `|S| ≤ |Term T.signature B|` on generated subalgebras to verify Freyd's solution-set
condition directly in standard Lean axioms (without Vopěnka or Weak Vopěnka hypotheses), we prove
that `Variety.incl T` is reflective and `Variety T` is `{u, u}`-complete, `{u, u}`-cocomplete,
and locally `lam`-presentable when `κ ≤ lam`. Composing `AlgSigma.freeAdj T.signature` with the
variety reflection yields the `κ`-accessible free-algebra monad `freeVarietyMonad T` on
`HornModel H`. By proving that `Variety.forget T` creates `(Variety.forget T)`-split
coequalizers, Beck's monadicity theorem yields `MonadicRightAdjoint (Variety.forget T)` and a
concrete equivalence `Variety T ≌ (freeVarietyMonad T).Algebra` over `HornModel H`. Finally, an
inductive subalgebra argument establishes `IsEnrichedMonad (freeVarietyMonad T)`.

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2107_03880`:
- `AlgSigma.satisfies_of_isColimit` (`satisfies_of_isColimit`),
  `instIsClosedUnderColimitsOfShapeIsModel`,
  `instIsClosedUnderCardinalFilteredColimitsIsModel`,
  `instCreatesCardinalFilteredColimitsVarietyIncl`, `instHasCardinalFilteredColimitsVariety`,
  `instIsCardinalAccessibleVarietyIncl`, `isCardinalAccessible_varietyForget`,
  `instIsCardinalAccessibleVarietyForget`.
- `AlgSigma.SatisfiesJudgment.of_isSubalgebra`, `AlgSigma.Satisfies.of_isSubalgebra`
  (`Satisfies.of_isSubalgebra`), `RelAlgTheory.IsModel.of_isSubalgebra`.
- `evalDefined_piAlg_iff`, `evalVal_piAlg_apply`, `evalDefined_varietyPiAlg_iff`,
  `satisfiesJudgment_piAlg`, `satisfies_piAlg`, `isModel_piAlg`, `Variety.pi`, `Variety.piProj`,
  `Variety.isLimitPiCone`.
- `isModel_of_isLimit`, `instIsClosedUnderLimitsOfShapeIsModel`,
  `instIsClosedUnderLimitsOfSizeIsModel`, `instCreatesLimitsOfSizeVarietyIncl`,
  `instPreservesLimitsOfSizeVarietyIncl`, `instHasLimitsOfSizeVariety`.
- `solutionSetCondition_varietyIncl`, `isRightAdjoint_varietyIncl`,
  `instIsRightAdjointVarietyIncl`, `varietyReflector`, `varietyReflectAdjunction`,
  `instReflectiveVarietyIncl`, `instHasColimitsOfSizeVariety`,
  `isCardinalLocallyPresentable_variety`, `instIsCardinalLocallyPresentableVariety`.
- `Variety.free`, `Variety.freeAdj`, `Variety.instIsRightAdjointForget`, `freeVarietyMonad`,
  `isCardinalAccessible_freeVarietyMonad`, `instIsCardinalAccessibleFreeVarietyMonad`.
- `AlgSigma.satisfies_of_splitEpi_hom`, `isModel_of_splitEpi_hom`,
  `instCreatesColimitOfIsSplitPairVarietyForget`, `monadicRightAdjointVarietyForget`,
  `varietyEquivMonadAlgebra`, `varietyEquivMonadAlgebra_forget`,
  `varietyEquivMonadAlgebraInverseForgetIso`.
- `isEnrichedMonad_freeVarietyMonad`, `exists_enriched_accessible_monad_of_relAlgTheory`.

## Source correspondence

Corresponds to `monad-presentations.tex` (`arXiv:2107.03880v1`),
Section 4 (`1492–1554`) and Appendix C (`2948–3339`):
- `AlgSigma.satisfies_of_isColimit` ↔ Lemma C.3 (`L:colimit-model`, `2950–2980`).
- `instIsClosedUnderCardinalFilteredColimitsIsModel` ↔ Proposition 4.6 (`P:creation`,
  `1500–1502`, `2982–2985`).
- `isCardinalAccessible_varietyForget` ↔ Corollary 4.7 (`cor:variety-accessible`, `1505–1507`).
- `evalDefined_piAlg_iff`, `evalDefined_varietyPiAlg_iff` ↔ Lemma C.4 (`L:product-lemma`,
  `2990–3006`).
- `AlgSigma.Satisfies.of_isSubalgebra`, `isModel_piAlg`, `instIsClosedUnderLimitsOfSizeIsModel`,
  `solutionSetCondition_varietyIncl`, `instReflectiveVarietyIncl` ↔ Proposition 4.8
  (`P:varieties`, `1520–1525`, `3009–3047`; proved unconditionally under standard Lean axioms/Lean
  axioms
  via Freyd's solution-set condition without Weak Vopěnka's Principle).
- `Variety.free`, `Variety.freeAdj`, `freeVarietyMonad`, `isCardinalAccessible_freeVarietyMonad`
  ↔ Remark 4.9 (`R:free-monad`, `1527–1537`).
- `instCreatesColimitOfIsSplitPairVarietyForget`, `monadicRightAdjointVarietyForget`,
  `varietyEquivMonadAlgebra` ↔ Theorem 4.10 (`T:monadic`, `1542–1544`, `3049–3243`).
- `isEnrichedMonad_freeVarietyMonad`, `exists_enriched_accessible_monad_of_relAlgTheory` ↔
  Corollary 4.11 (`C:monadic`, `1549–1553`, `3249–3339`).

## Formalization Notes

- In `arXiv:2107.03880v1` Remark 4.9 (`1528`) and Theorem 4.10 (`1543`), the base category of
  the forgetful functor `V : Variety T → C` is written `\BC_0` in two display lines; as shown by
  Corollary 4.7 (`1506`), line `1530` (`\BC → Alg(Σ) → V`), and Appendix C (`3049–3243`), this
  denotes `\BC = HornModel H`.
-/

public section

namespace Papers.arxiv_2107_03880

open CategoryTheory Limits MonoidalCategory MonoidalClosed

universe u

/-! ### 1. `κ`-Filtered Colimit Closure and `κ`-Accessibility of Varieties -/

section FilteredColimits
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} {H : HornTheory sig lam}
  {κ : Cardinal.{u}} [Fact κ.IsRegular]

/-- Satisfaction of an `S₀`-relation `r` whose context `r.ctx` is internally `κ`-presentable is
preserved under `κ`-filtered colimits in `AlgSigma S₀`. -/
theorem AlgSigma.satisfies_of_isColimit {S₀ : AlgSignature H κ} {J : Type u} [SmallCategory J]
    [IsCardinalFiltered J κ] {D : J ⥤ AlgSigma S₀} {c : Cocone D} (hc : IsColimit c)
    {r : SigmaRelation S₀} (hctx : IsInternallyPresentable H κ r.ctx)
    (hD : ∀ j : J, (D.obj j).Satisfies r) : c.pt.Satisfies r := by
  rw [AlgSigma.satisfies_iff_exists_vals]; intro v
  have _ := (AlgSigma.forget S₀).preservesColimitsOfShape_of_isCardinalAccessible κ J
  have hcM : IsColimit ((AlgSigma.forget S₀).mapCocone c) :=
    isColimitOfPreserves (AlgSigma.forget S₀) hc
  obtain ⟨j, v₀, hv₀⟩ := (hctx.isWeaklyPresentable H).exists_hom_of_isColimit H hcM v
  obtain ⟨vals, hvals, hedge⟩ := (AlgSigma.satisfies_iff_exists_vals (D.obj j) r).1 (hD j) v₀
  have hcomp : (c.ι.app j ∘ ⇑v₀.hom) = ⇑v.hom := funext fun x ↦
    DFunLike.congr_fun (congrArg InducedCategory.Hom.hom hv₀) x
  exact ⟨c.ι.app j ∘ vals, fun i ↦ hcomp ▸ (hvals i).map_hom (c.ι.app j),
    (c.ι.app j).hom.hom.map_edges hedge⟩

alias satisfies_of_isColimit := AlgSigma.satisfies_of_isColimit

/-- `T.IsModel` is closed under colimits of any small `κ`-filtered shape `J` in
`AlgSigma T.signature`. -/
instance instIsClosedUnderColimitsOfShapeIsModel (T : RelAlgTheory H κ) (J : Type u)
    [SmallCategory J] [IsCardinalFiltered J κ] : T.IsModel.IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro A ⟨p⟩
    rw [RelAlgTheory.isModel_iff]
    intro r hr
    exact AlgSigma.satisfies_of_isColimit p.isColimit (T.isInternallyPresentable_ctx hr)
      fun j ↦ (RelAlgTheory.isModel_iff T _).1 (p.prop_diag_obj j) hr

/-- Every relational variety `T.IsModel` is closed under `κ`-filtered colimits in
`AlgSigma T.signature`. -/
instance instIsClosedUnderCardinalFilteredColimitsIsModel (T : RelAlgTheory H κ) :
    T.IsModel.IsClosedUnderCardinalFilteredColimits κ where
  isCardinalClosedUnderColimitsOfShape' J _ _ :=
    instIsClosedUnderColimitsOfShapeIsModel T J

/-- The full subcategory inclusion `Variety.incl T` creates `κ`-filtered colimits. -/
noncomputable instance instCreatesCardinalFilteredColimitsVarietyIncl (T : RelAlgTheory H κ)
    (J : Type u) [SmallCategory J] [IsCardinalFiltered J κ] :
    CreatesColimitsOfShape J (Variety.incl T) := inferInstance

/-- `Variety T` admits all `κ`-filtered colimits. -/
instance instHasCardinalFilteredColimitsVariety (T : RelAlgTheory H κ) :
    HasCardinalFilteredColimits.{u} (Variety T) κ := inferInstance

/-- The full subcategory inclusion `Variety.incl T : Variety T ⥤ AlgSigma T.signature` is
`κ`-accessible. -/
instance instIsCardinalAccessibleVarietyIncl (T : RelAlgTheory H κ) :
    (Variety.incl T).IsCardinalAccessible κ := inferInstance

/-- The forgetful functor `Variety.forget T : Variety T ⥤ HornModel H` is `κ`-accessible. -/
theorem isCardinalAccessible_varietyForget (T : RelAlgTheory H κ) :
    (Variety.forget T).IsCardinalAccessible κ :=
  inferInstanceAs ((Variety.incl T ⋙ AlgSigma.forget T.signature).IsCardinalAccessible κ)

/-- `IsCardinalAccessible` instance on `Variety.forget T`. -/
instance instIsCardinalAccessibleVarietyForget (T : RelAlgTheory H κ) :
    (Variety.forget T).IsCardinalAccessible κ :=
  isCardinalAccessible_varietyForget T

end FilteredColimits

/-! ### 2. Subalgebras, Products, `{u, u}`-Limits, and Unconditional Reflectivity of Varieties -/

section SubalgebrasProductsLimitsAndReflection
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} {H : HornTheory sig lam}
  {κ : Cardinal.{u}} [Fact κ.IsRegular]

/-- Satisfaction of a relational judgment `X ⊢ e_edge` is inherited by subalgebras. -/
theorem AlgSigma.SatisfiesJudgment.of_isSubalgebra {S₀ : AlgSignature H κ} {A B : AlgSigma S₀}
    {h : B ⟶ A} (hh : h.IsSubalgebra) {X : RelStr sig} {e_edge : RelEdge sig (Term S₀ X)}
    (hA : A.SatisfiesJudgment X e_edge) : B.SatisfiesJudgment X e_edge := by
  rw [AlgSigma.satisfiesJudgment_def] at hA ⊢; intro v
  obtain ⟨hdefA, hedgeA⟩ := hA (v ≫ h.hom.hom)
  have hdefB : ∀ i, EvalDefined B v (e_edge.args i) := fun i ↦ (hdefA i).of_isSubalgebra hh
  refine ⟨hdefB, ?_⟩
  have heq : (fun i ↦ h (evalVal B v (e_edge.args i) (hdefB i))) =
      fun i ↦ evalVal A (h ∘ ⇑v) (e_edge.args i) (hdefA i) :=
    funext fun i ↦ (evalVal_map_hom h v (e_edge.args i) (hdefB i) (hdefA i)).symm
  have hedgeA' : (⟨e_edge.rel, fun i ↦ evalVal B v (e_edge.args i) (hdefB i)⟩ :
      RelEdge sig B).map h.hom.hom ∈ A.carrier.obj.edges := by
    change (⟨e_edge.rel, fun i ↦ h (evalVal B v (e_edge.args i) (hdefB i))⟩ :
      RelEdge sig A) ∈ A.carrier.obj.edges
    rwa [heq]
  exact ((AlgHom.isSubalgebra_iff h).1 hh).2 _ hedgeA'

/-- Satisfaction of an `S₀`-relation `r` is inherited by subalgebras in `AlgSigma S₀`. -/
theorem AlgSigma.Satisfies.of_isSubalgebra {S₀ : AlgSignature H κ} {A B : AlgSigma S₀}
    {h : B ⟶ A} (hh : h.IsSubalgebra) {r : SigmaRelation S₀} (hA : A.Satisfies r) :
    B.Satisfies r := by
  rw [AlgSigma.satisfies_def] at hA ⊢
  exact AlgSigma.SatisfiesJudgment.of_isSubalgebra hh hA

alias Satisfies.of_isSubalgebra := AlgSigma.Satisfies.of_isSubalgebra

/-- Models of a relational algebraic theory `T` are closed under subalgebras in
`AlgSigma T.signature`. -/
theorem RelAlgTheory.IsModel.of_isSubalgebra {T : RelAlgTheory H κ} {A B : AlgSigma T.signature}
    {h : B ⟶ A} (hh : h.IsSubalgebra) (hA : T.IsModel A) : T.IsModel B := by
  rw [RelAlgTheory.isModel_iff] at hA ⊢
  exact fun _ hr ↦ (hA hr).of_isSubalgebra hh

/-- Product evaluation lemma: a term `t : Term S₀ V` is defined in the product `S₀`-algebra
`AlgSigma.piAlg fam` under `e₀` if and only if `t` is defined in every factor `fam i` under
`AlgSigma.piProj fam i ∘ e₀`. -/
theorem evalDefined_piAlg_iff {S₀ : AlgSignature H κ} {I : Type u} (fam : I → AlgSigma S₀)
    {V : Type u} (e₀ : V → AlgSigma.piAlg fam) (t : Term S₀ V) :
    EvalDefined (AlgSigma.piAlg fam) e₀ t ↔
      ∀ i : I, EvalDefined (fam i) (AlgSigma.piProj fam i ∘ e₀) t := by
  refine ⟨fun h i ↦ h.map_hom (AlgSigma.piProj fam i), ?_⟩
  induction t with
  | var x => exact fun _ ↦ evalDefined_var (AlgSigma.piAlg fam) e₀ x
  | op σ g ih =>
    intro hall
    have hdef : ∀ k, EvalDefined (AlgSigma.piAlg fam) e₀ (g k) :=
      fun k ↦ ih k fun i ↦ (hall i).op_arg k
    refine EvalDefined.op hdef fun a ha ↦ (AlgSigma.mem_piAlg_edges_iff fam _).2 fun i ↦ ?_
    have heq : (fun k ↦ AlgSigma.piProj fam i (evalVal (AlgSigma.piAlg fam) e₀ (g k) (hdef k))) =
        fun k ↦ evalVal (fam i) (AlgSigma.piProj fam i ∘ e₀) (g k) ((hall i).op_arg k) :=
      funext fun k ↦
        (evalVal_map_hom (AlgSigma.piProj fam i) e₀ (g k) (hdef k) ((hall i).op_arg k)).symm
    change (a.map fun k ↦ evalVal (AlgSigma.piAlg fam) e₀ (g k) (hdef k)).map
      (AlgSigma.piProj fam i) ∈ (fam i).carrier.obj.edges
    rw [RelEdge.map_comp]
    change a.map (fun k ↦ AlgSigma.piProj fam i
      (evalVal (AlgSigma.piAlg fam) e₀ (g k) (hdef k))) ∈ (fam i).carrier.obj.edges
    rw [heq]
    exact (hall i).op_edges ha

/-- Coordinatewise value of `evalVal (AlgSigma.piAlg fam) e₀ t h` at `i : I`. -/
@[simp, grind =] theorem evalVal_piAlg_apply {S₀ : AlgSignature H κ} {I : Type u}
    (fam : I → AlgSigma S₀) {V : Type u} (e₀ : V → AlgSigma.piAlg fam) (t : Term S₀ V)
    (h : EvalDefined (AlgSigma.piAlg fam) e₀ t) (i : I)
    (hi : EvalDefined (fam i) (AlgSigma.piProj fam i ∘ e₀) t :=
      h.map_hom (AlgSigma.piProj fam i)) :
    evalVal (AlgSigma.piAlg fam) e₀ t h i =
      evalVal (fam i) (AlgSigma.piProj fam i ∘ e₀) t hi :=
  (evalVal_map_hom (AlgSigma.piProj fam i) e₀ t h hi).symm

/-- Variety-specialized product evaluation lemma for a family `fam : I → Variety T`. -/
theorem evalDefined_varietyPiAlg_iff (T : RelAlgTheory H κ) {I : Type u} (fam : I → Variety T)
    {V : Type u} (e₀ : V → AlgSigma.piAlg fun i ↦ (fam i).obj) (t : Term T.signature V) :
    EvalDefined (AlgSigma.piAlg fun i ↦ (fam i).obj) e₀ t ↔
      ∀ i : I, EvalDefined (fam i).obj (AlgSigma.piProj (fun i ↦ (fam i).obj) i ∘ e₀) t :=
  evalDefined_piAlg_iff (fun i ↦ (fam i).obj) e₀ t

/-- Satisfaction of a relational judgment `X ⊢ e_edge` is preserved under `AlgSigma.piAlg`. -/
theorem satisfiesJudgment_piAlg {S₀ : AlgSignature H κ} {I : Type u} (fam : I → AlgSigma S₀)
    {X : RelStr sig} {e_edge : RelEdge sig (Term S₀ X)}
    (hfam : ∀ i : I, (fam i).SatisfiesJudgment X e_edge) :
    (AlgSigma.piAlg fam).SatisfiesJudgment X e_edge := by
  rw [AlgSigma.satisfiesJudgment_def]; intro v
  have hi (i : I) := (AlgSigma.satisfiesJudgment_def (fam i) X e_edge).1 (hfam i)
    (v ≫ (AlgSigma.piProj fam i).hom.hom)
  have hdef : ∀ k, EvalDefined (AlgSigma.piAlg fam) v (e_edge.args k) := fun k ↦
    (evalDefined_piAlg_iff fam v (e_edge.args k)).2 fun i ↦ (hi i).choose k
  refine ⟨hdef, (AlgSigma.mem_piAlg_edges_iff fam _).2 fun i ↦ ?_⟩
  obtain ⟨hdef_i, hedge_i⟩ := hi i
  have heq : (fun k ↦ evalVal (AlgSigma.piAlg fam) v (e_edge.args k) (hdef k) i) =
      fun k ↦ evalVal (fam i) (AlgSigma.piProj fam i ∘ ⇑v) (e_edge.args k) (hdef_i k) :=
    funext fun k ↦ evalVal_piAlg_apply fam v (e_edge.args k) (hdef k) i (hdef_i k)
  change (⟨e_edge.rel, fun k ↦ evalVal (AlgSigma.piAlg fam) v (e_edge.args k) (hdef k) i⟩ :
    RelEdge sig (fam i)) ∈ (fam i).carrier.obj.edges
  rwa [heq]

/-- Satisfaction of an `S₀`-relation `r` is preserved under `AlgSigma.piAlg`. -/
theorem satisfies_piAlg {S₀ : AlgSignature H κ} {I : Type u} (fam : I → AlgSigma S₀)
    {r : SigmaRelation S₀} (hfam : ∀ i : I, (fam i).Satisfies r) :
    (AlgSigma.piAlg fam).Satisfies r := by
  rw [AlgSigma.satisfies_def]
  exact satisfiesJudgment_piAlg fam fun i ↦ (AlgSigma.satisfies_def (fam i) r).1 (hfam i)

/-- Models of a relational algebraic theory `T` are closed under `I`-indexed products
`AlgSigma.piAlg fam`. -/
theorem isModel_piAlg (T : RelAlgTheory H κ) {I : Type u} (fam : I → AlgSigma T.signature)
    (hfam : ∀ i : I, T.IsModel (fam i)) : T.IsModel (AlgSigma.piAlg fam) := by
  rw [RelAlgTheory.isModel_iff]
  exact fun _ hr ↦ satisfies_piAlg fam fun i ↦ (RelAlgTheory.isModel_iff T (fam i)).1 (hfam i) hr

/-- Explicit `I`-indexed product object in `Variety T`. -/
@[expose] def Variety.pi {T : RelAlgTheory H κ} {I : Type u} (fam : I → Variety T) : Variety T :=
  ⟨AlgSigma.piAlg fun i ↦ (fam i).obj, isModel_piAlg T _ fun i ↦ (fam i).property⟩

/-- `i`-th coordinate projection `Variety.pi fam ⟶ fam i` in `Variety T`. -/
@[expose] def Variety.piProj {T : RelAlgTheory H κ} {I : Type u} (fam : I → Variety T) (i : I) :
    Variety.pi fam ⟶ fam i :=
  ObjectProperty.homMk (AlgSigma.piProj (fun j ↦ (fam j).obj) i)

/-- `Variety.pi fam` with projections `Variety.piProj fam` is a limit product fan in
`Variety T`. -/
noncomputable def Variety.isLimitPiCone {T : RelAlgTheory H κ} {I : Type u}
    (fam : I → Variety T) : IsLimit (Fan.mk (Variety.pi fam) (Variety.piProj fam)) :=
  Fan.IsLimit.mk _
    (fun s ↦ ObjectProperty.homMk ((AlgSigma.isLimitPiAlgCone fun i ↦ (fam i).obj).lift
      (Fan.mk s.pt.obj fun i ↦ (s.proj i).hom)))
    (fun s i ↦ ObjectProperty.hom_ext _ ((AlgSigma.isLimitPiAlgCone fun j ↦ (fam j).obj).fac
      (Fan.mk s.pt.obj fun j ↦ (s.proj j).hom) ⟨i⟩))
    (fun s m hm ↦ ObjectProperty.hom_ext _ ((AlgSigma.isLimitPiAlgCone fun j ↦ (fam j).obj).uniq
      (Fan.mk s.pt.obj fun j ↦ (s.proj j).hom) m.hom fun ⟨i⟩ ↦ congrArg (·.hom) (hm i)))

/-- Canonical `S₀`-algebra homomorphism from a cone point `c.pt` to the product of the diagram
objects `AlgSigma.piAlg D.obj`. -/
private def coneToPiAlg {S₀ : AlgSignature H κ} {J : Type u} [Category.{u} J]
    {D : J ⥤ AlgSigma S₀} (c : Cone D) : c.pt ⟶ AlgSigma.piAlg D.obj where
  hom := ObjectProperty.homMk
    ⟨fun w j ↦ c.π.app j w, fun _ he j ↦ (c.π.app j).hom.hom.map_edges he⟩
  comm σ := by ext1; ext g; funext j; exact (c.π.app j).comm_apply σ g

/-- For any `{u, u}`-limit cone `(c, hc)` in `AlgSigma S₀`, the canonical comparison morphism
`coneToPiAlg c : c.pt ⟶ AlgSigma.piAlg D.obj` exhibits `c.pt` as a subalgebra of the product. -/
private lemma isSubalgebra_coneToPiAlg {S₀ : AlgSignature H κ} {J : Type u} [Category.{u} J]
    {D : J ⥤ AlgSigma S₀} {c : Cone D} (hc : IsLimit c) : (coneToPiAlg c).IsSubalgebra := by
  rw [AlgHom.isSubalgebra_iff, RelHom.isEmbedding_iff]
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun e he ↦ ?_⟩
  · have hcT : IsLimit ((RelStr.forget sig).mapCone ((HornModel.incl H).mapCone
        ((AlgSigma.forget S₀).mapCone c))) :=
      isLimitOfPreserves (RelStr.forget sig)
        (isLimitOfPreserves (HornModel.incl H) (isLimitOfPreserves (AlgSigma.forget S₀) hc))
    let u₁ : (PUnit.{u + 1} : Type u) ⟶ c.pt := TypeCat.ofHom fun _ ↦ x₁
    let u₂ : (PUnit.{u + 1} : Type u) ⟶ c.pt := TypeCat.ofHom fun _ ↦ x₂
    have hu : u₁ = u₂ := hcT.hom_ext fun j ↦ by
      ext ⟨⟩; exact congrFun hx j
    exact ConcreteCategory.congr_hom hu PUnit.unit
  · rcases e with ⟨_, _⟩
    refine (AlgSigma.mem_isLimit_edges_iff hc _).2 fun j ↦ ?_
    exact (AlgSigma.mem_piAlg_edges_iff D.obj _).1 he j

/-- Closure of `T.IsModel` under `{u, u}`-sized limit cones in `AlgSigma T.signature`, proved by
embedding `c.pt` as a subalgebra of `AlgSigma.piAlg D.obj`. -/
theorem isModel_of_isLimit {T : RelAlgTheory H κ} {J : Type u} [Category.{u} J]
    {D : J ⥤ AlgSigma T.signature} {c : Cone D} (hc : IsLimit c)
    (hD : ∀ j : J, T.IsModel (D.obj j)) : T.IsModel c.pt :=
  (isModel_piAlg T D.obj hD).of_isSubalgebra (isSubalgebra_coneToPiAlg hc)

/-- `T.IsModel` is closed under limits of every `{u, u}`-sized diagram shape `J`. -/
instance instIsClosedUnderLimitsOfShapeIsModel (T : RelAlgTheory H κ) (J : Type u)
    [Category.{u} J] : T.IsModel.IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro A ⟨p⟩
    exact isModel_of_isLimit p.isLimit p.prop_diag_obj

/-- `T.IsModel` is closed under all `{u, u}`-sized limits in `AlgSigma T.signature`. -/
instance instIsClosedUnderLimitsOfSizeIsModel (T : RelAlgTheory H κ) :
    T.IsModel.IsClosedUnderLimitsOfSize.{u, u} where

/-- `Variety.incl T` creates all `{u, u}`-sized limits. -/
noncomputable instance instCreatesLimitsOfSizeVarietyIncl (T : RelAlgTheory H κ) :
    CreatesLimitsOfSize.{u, u} (Variety.incl T) := inferInstance

/-- `Variety.incl T` preserves all `{u, u}`-sized limits. -/
instance instPreservesLimitsOfSizeVarietyIncl (T : RelAlgTheory H κ) :
    PreservesLimitsOfSize.{u, u} (Variety.incl T) := inferInstance

/-- `Variety T` is `{u, u}`-complete. -/
instance instHasLimitsOfSizeVariety (T : RelAlgTheory H κ) :
    HasLimitsOfSize.{u, u} (Variety T) := inferInstance

/-- Small `Type u` index of `T`-models realized on subsets of `Term T.signature B` together with a
homomorphism out of `B : AlgSigma T.signature`, witnessing Freyd's solution-set condition. -/
private structure SmallVarietySolIdx (T : RelAlgTheory H κ)
    (B : AlgSigma T.signature) : Type u where
  carrierSet : Set (Term T.signature B)
  edges : Set (RelEdge sig carrierSet)
  isHornModel : H.IsModel ⟨carrierSet, edges⟩
  interp : ∀ σ : T.signature.Op,
    (hornInternalHom H (T.signature.arity σ)).obj ⟨⟨carrierSet, edges⟩, isHornModel⟩ ⟶
      ⟨⟨carrierSet, edges⟩, isHornModel⟩
  isModel : T.IsModel ⟨⟨⟨carrierSet, edges⟩, isHornModel⟩, interp⟩
  homFromB : B ⟶ ⟨⟨⟨carrierSet, edges⟩, isHornModel⟩, interp⟩

private def SmallVarietySolIdx.toVariety {T : RelAlgTheory H κ} {B : AlgSigma T.signature}
    (idx : SmallVarietySolIdx T B) : Variety T :=
  ⟨⟨⟨⟨idx.carrierSet, idx.edges⟩, idx.isHornModel⟩, idx.interp⟩, idx.isModel⟩

/-- `Variety.incl T` satisfies Freyd's `SolutionSetCondition.{u}` unconditionally in standard Lean
axioms: every homomorphism `h : B ⟶ A.obj` (`A : Variety T`) factors through the subalgebra of `A`
generated by partial evaluations of `Term T.signature B`, whose carrier injects into
`Term T.signature B : Type u` by determinism of `Eval`. -/
theorem solutionSetCondition_varietyIncl (T : RelAlgTheory H κ) :
    SolutionSetCondition.{u} (Variety.incl T) := fun B ↦ by
  let S₀ := T.signature
  refine ⟨SmallVarietySolIdx T B, SmallVarietySolIdx.toVariety, fun idx ↦ idx.homFromB,
    fun A h ↦ ?_⟩
  let S : Set A.obj := { a : A.obj | ∃ t : Term S₀ B, Eval A.obj h t a }
  have hclosed : ∀ (σ : S₀.Op) (g : (S₀.arity σ).obj ⟶ A.obj.carrier.obj),
      (∀ k, g k ∈ S) → (A.obj.interp σ).hom g ∈ S := fun σ g hg ↦
    ⟨.op σ fun k ↦ (hg k).choose,
      Eval.op σ (fun k ↦ (hg k).choose) g (fun k ↦ (hg k).choose_spec)
        fun _ ha ↦ g.map_edges ha⟩
  let A_sub : AlgSigma S₀ := A.obj.inducedSubalgebra S hclosed
  let ι : A_sub ⟶ A.obj := A.obj.inducedSubalgebraHom S hclosed
  have hT_sub : T.IsModel A_sub :=
    A.property.of_isSubalgebra (A.obj.isSubalgebra_inducedSubalgebraHom S hclosed)
  let h₀_carrier : B.carrier ⟶ A_sub.carrier := ObjectProperty.homMk
    ⟨fun b ↦ ⟨h b, .var b, .var b⟩, fun _ he ↦ h.hom.hom.map_edges he⟩
  let h₀ : B ⟶ A_sub :=
    { hom := h₀_carrier
      comm := fun σ ↦ by
        ext1; ext g; apply Subtype.ext
        exact h.comm_apply σ g }
  have hh₀ : h₀ ≫ ι = h := AlgSigma.hom_ext (by ext1; ext b; rfl)
  let w : S → Term S₀ B := fun x ↦ x.2.choose
  have hw (x : S) : Eval A.obj h (w x) x.1 := x.2.choose_spec
  have hw_inj : Function.Injective w := fun x y hxy ↦
    Subtype.ext ((hxy ▸ hw x).unique (hw y))
  let U : Set (Term S₀ B) := Set.range w
  let eqv : A_sub.carrier.obj.carrier ≃ U := Equiv.ofInjective w hw_inj
  let E : Set (RelEdge sig U) := { e | e.map eqv.symm ∈ A_sub.carrier.obj.edges }
  let isoR : A_sub.carrier.obj ≅ (⟨U, E⟩ : RelStr sig) :=
    RelStr.isoMk eqv fun a ↦ by
      rcases a with ⟨rel, args⟩
      change (⟨rel, fun i ↦ eqv.symm (eqv (args i))⟩ :
        RelEdge sig A_sub.carrier.obj.carrier) ∈ A_sub.carrier.obj.edges ↔
        (⟨rel, args⟩ : RelEdge sig A_sub.carrier.obj.carrier) ∈ A_sub.carrier.obj.edges
      rw [RelEdge.mk_eq_mk_iff.2 (funext fun i ↦ eqv.symm_apply_apply (args i))]
  have hmodH : H.IsModel ⟨U, E⟩ :=
    ObjectProperty.IsClosedUnderIsomorphisms.of_iso isoR A_sub.carrier.property
  let M_U : HornModel H := ⟨⟨U, E⟩, hmodH⟩
  let isoM : A_sub.carrier ≅ M_U := (HornTheory.IsModel H).isoMk isoR
  let interp_U (σ : S₀.Op) : (hornInternalHom H (S₀.arity σ)).obj M_U ⟶ M_U :=
    (hornInternalHom H (S₀.arity σ)).map isoM.inv ≫ A_sub.interp σ ≫ isoM.hom
  let B_U : AlgSigma S₀ := ⟨M_U, interp_U⟩
  let isoAlg : A_sub ≅ B_U := AlgSigma.isoMk isoM fun σ ↦ by
    dsimp [B_U, interp_U]
    rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp, isoM.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have hT_U : T.IsModel B_U := ObjectProperty.IsClosedUnderIsomorphisms.of_iso isoAlg hT_sub
  let idx : SmallVarietySolIdx T B := ⟨U, E, hmodH, interp_U, hT_U, h₀ ≫ isoAlg.hom⟩
  refine ⟨idx, ObjectProperty.homMk (isoAlg.inv ≫ ι), ?_⟩
  change (h₀ ≫ isoAlg.hom) ≫ (isoAlg.inv ≫ ι) = h
  rw [Category.assoc, Iso.hom_inv_id_assoc, hh₀]

/-- `Variety.incl T` is a right adjoint, proved unconditionally via the General Adjoint Functor
Theorem. -/
theorem isRightAdjoint_varietyIncl (T : RelAlgTheory H κ) : (Variety.incl T).IsRightAdjoint :=
  isRightAdjoint_of_preservesLimits_of_solutionSetCondition (Variety.incl T)
    (solutionSetCondition_varietyIncl T)

/-- `IsRightAdjoint` instance on `Variety.incl T`. -/
instance instIsRightAdjointVarietyIncl (T : RelAlgTheory H κ) :
    (Variety.incl T).IsRightAdjoint :=
  isRightAdjoint_varietyIncl T

/-- Left-adjoint reflector `AlgSigma T.signature ⥤ Variety T`. -/
noncomputable def varietyReflector (T : RelAlgTheory H κ) :
    AlgSigma T.signature ⥤ Variety T :=
  (Variety.incl T).leftAdjoint

/-- Reflection adjunction `varietyReflector T ⊣ Variety.incl T`. -/
noncomputable def varietyReflectAdjunction (T : RelAlgTheory H κ) :
    varietyReflector T ⊣ Variety.incl T :=
  Adjunction.ofIsRightAdjoint (Variety.incl T)

/-- Every relational variety `Variety T` is a reflective full subcategory of
`AlgSigma T.signature` (proved unconditionally in standard Lean axioms). -/
noncomputable instance instReflectiveVarietyIncl (T : RelAlgTheory H κ) :
    Reflective (Variety.incl T) where
  L := varietyReflector T
  adj := varietyReflectAdjunction T

/-- `Variety T` is `{u, u}`-cocomplete. -/
instance instHasColimitsOfSizeVariety (T : RelAlgTheory H κ) :
    HasColimitsOfSize.{u, u} (Variety T) :=
  hasColimits_of_reflective (Variety.incl T)

/-- When `lam` is regular and `κ ≤ lam`, `Variety T` is locally `lam`-presentable. -/
theorem isCardinalLocallyPresentable_variety [Fact lam.IsRegular] (T : RelAlgTheory H κ)
    (hκ : κ ≤ lam) : IsCardinalLocallyPresentable (Variety T) lam := by
  have _ := isCardinalLocallyPresentable_algSigma T.signature hκ
  have _ := Functor.isCardinalAccessible_of_le (Variety.incl T) hκ
  exact (reflectorAdjunction (Variety.incl T)).isCardinalLocallyPresentable lam

/-- For a `lam`-ary relational algebraic theory `T : RelAlgTheory H lam` (`lam` regular),
`Variety T` is locally `lam`-presentable. -/
instance instIsCardinalLocallyPresentableVariety [Fact lam.IsRegular] (T : RelAlgTheory H lam) :
    IsCardinalLocallyPresentable (Variety T) lam :=
  isCardinalLocallyPresentable_variety T le_rfl

end SubalgebrasProductsLimitsAndReflection

/-! ### 3. Free-Algebra Monad, Beck Monadicity, and Enrichedness -/

section FreeMonadMonadicityAndEnrichment
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} {H : HornTheory sig lam}
  {κ : Cardinal.{u}} [Fact κ.IsRegular]

/-- Free `T`-algebra functor `HornModel H ⥤ Variety T`, defined as `AlgSigma.free T.signature`
composed with the reflector `varietyReflector T`. -/
@[expose] noncomputable def Variety.free (T : RelAlgTheory H κ) : HornModel H ⥤ Variety T :=
  AlgSigma.free T.signature ⋙ varietyReflector T

/-- Free–forgetful adjunction `Variety.free T ⊣ Variety.forget T`. -/
@[expose] noncomputable def Variety.freeAdj (T : RelAlgTheory H κ) :
    Variety.free T ⊣ Variety.forget T :=
  (AlgSigma.freeAdj T.signature).comp (varietyReflectAdjunction T)

/-- `Variety.forget T` is a right adjoint. -/
instance Variety.instIsRightAdjointForget (T : RelAlgTheory H κ) :
    (Variety.forget T).IsRightAdjoint :=
  (Variety.freeAdj T).isRightAdjoint

/-- Free-algebra monad `𝕋_V` on `HornModel H` induced by `Variety.freeAdj T`. -/
@[expose] noncomputable def freeVarietyMonad (T : RelAlgTheory H κ) : Monad (HornModel H) :=
  (Variety.freeAdj T).toMonad

lemma freeVarietyMonad_toFunctor (T : RelAlgTheory H κ) :
    (freeVarietyMonad T : HornModel H ⥤ HornModel H) = Variety.free T ⋙ Variety.forget T := by rfl

@[grind =] lemma freeVarietyMonad_obj (T : RelAlgTheory H κ) (X : HornModel H) :
    (freeVarietyMonad T).obj X = ((Variety.free T).obj X).obj.carrier := by rfl

@[simp, grind =] lemma freeVarietyMonad_map (T : RelAlgTheory H κ) {X Y : HornModel H}
    (f : X ⟶ Y) : (freeVarietyMonad T).map f = ((Variety.free T).map f).hom.hom := by rfl

/-- The free-algebra monad `freeVarietyMonad T` is `κ`-accessible on `HornModel H`. -/
theorem isCardinalAccessible_freeVarietyMonad (T : RelAlgTheory H κ) :
    (freeVarietyMonad T : HornModel H ⥤ HornModel H).IsCardinalAccessible κ := by
  let _ : PreservesColimitsOfSize.{u, u} (Variety.free T) :=
    (Variety.freeAdj T).leftAdjoint_preservesColimits
  exact inferInstanceAs ((Variety.free T ⋙ Variety.forget T).IsCardinalAccessible κ)

/-- `IsCardinalAccessible` instance on `freeVarietyMonad T`. -/
instance instIsCardinalAccessibleFreeVarietyMonad (T : RelAlgTheory H κ) :
    (freeVarietyMonad T : HornModel H ⥤ HornModel H).IsCardinalAccessible κ :=
  isCardinalAccessible_freeVarietyMonad T

/-- If `c : B ⟶ C` in `AlgSigma S₀` admits a section `sec : C.carrier ⟶ B.carrier` in
`HornModel H` (`sec ≫ c.hom = 𝟙 C.carrier`), then every `S₀`-relation satisfied by `B` is also
satisfied by `C`. -/
theorem AlgSigma.satisfies_of_splitEpi_hom {S₀ : AlgSignature H κ} {B C : AlgSigma S₀}
    (c : B ⟶ C) (sec : C.carrier ⟶ B.carrier) (hsec : sec ≫ c.hom = 𝟙 C.carrier)
    {r : SigmaRelation S₀} (hB : B.Satisfies r) : C.Satisfies r := by
  rw [AlgSigma.satisfies_iff_exists_vals] at hB ⊢; intro m
  obtain ⟨vals, hvals, hedge⟩ := hB (m ≫ sec)
  have hcomp : (c ∘ ⇑(m ≫ sec).hom) = ⇑m.hom := funext fun x ↦ by
    have hm : (m ≫ sec) ≫ c.hom = m := by rw [Category.assoc, hsec, Category.comp_id]
    exact DFunLike.congr_fun (congrArg InducedCategory.Hom.hom hm) x
  exact ⟨c ∘ vals, fun i ↦ hcomp ▸ (hvals i).map_hom c, c.hom.hom.map_edges hedge⟩

/-- Models of `T : RelAlgTheory H κ` are preserved along `T.signature`-homomorphisms whose
underlying `HornModel H` morphism is a split epimorphism. -/
theorem isModel_of_splitEpi_hom {T : RelAlgTheory H κ} {B C : AlgSigma T.signature}
    (c : B ⟶ C) (sec : C.carrier ⟶ B.carrier) (hsec : sec ≫ c.hom = 𝟙 C.carrier)
    (hB : T.IsModel B) : T.IsModel C := by
  rw [RelAlgTheory.isModel_iff] at hB ⊢
  exact fun _ hr ↦ AlgSigma.satisfies_of_splitEpi_hom c sec hsec (hB hr)

/-- `Variety.forget T` creates coequalizers of `(Variety.forget T)`-split parallel pairs. -/
noncomputable instance instCreatesColimitOfIsSplitPairVarietyForget (T : RelAlgTheory H κ) :
    Monad.CreatesColimitOfIsSplitPair (Variety.forget T) where
  out {A B} f g _ := by
    have _ : (AlgSigma.forget T.signature).IsSplitPair f.hom g.hom :=
      ‹(Variety.forget T).IsSplitPair f g›
    let sp := HasSplitCoequalizer.isSplitCoequalizer
      ((AlgSigma.forget T.signature).map f.hom) ((AlgSigma.forget T.signature).map g.hom)
    let isoG : parallelPair f.hom g.hom ⋙ AlgSigma.forget T.signature ≅
        parallelPair ((AlgSigma.forget T.signature).map f.hom)
          ((AlgSigma.forget T.signature).map g.hom) :=
      parallelPairIsoMk (Iso.refl _) (Iso.refl _)
    let cH := (Cocone.precompose isoG.hom).obj sp.asCofork
    have hcH : IsColimit cH :=
      (IsColimit.precomposeHomEquiv isoG sp.asCofork).symm sp.isCoequalizer
    let eCocone := liftedColimitMapsToOriginal hcH
    let rSec : cH.pt ⟶ (AlgSigma.forget T.signature).obj B.obj := sp.rightSection
    let πH : (AlgSigma.forget T.signature).obj B.obj ⟶ cH.pt := sp.asCofork.π
    have hrπ : rSec ≫ πH = 𝟙 cH.pt := sp.rightSection_π
    have hπ' : πH ≫ eCocone.inv.hom = (AlgSigma.forget T.signature).map
        ((liftColimit hcH).ι.app .one) := by
      have hw : (isoG.hom.app .one ≫ πH) ≫ eCocone.inv.hom = _ := eCocone.inv.w .one
      have h1 : isoG.hom.app .one = 𝟙 _ := rfl
      rwa [h1, Category.id_comp] at hw
    have hsec : (eCocone.hom.hom ≫ rSec) ≫ ((liftColimit hcH).ι.app .one).hom =
        𝟙 (liftColimit hcH).pt.carrier := by
      change (eCocone.hom.hom ≫ rSec) ≫
        (AlgSigma.forget T.signature).map ((liftColimit hcH).ι.app .one) =
          𝟙 ((AlgSigma.forget T.signature).obj (liftColimit hcH).pt)
      rw [Category.assoc, ← hπ', ← Category.assoc rSec, hrπ, Category.id_comp]
      exact congrArg CoconeMorphism.hom eCocone.hom_inv_id
    have hModel : T.IsModel (liftColimit hcH).pt :=
      isModel_of_splitEpi_hom ((liftColimit hcH).ι.app .one)
        (eCocone.hom.hom ≫ rSec) hsec B.property
    let isoV : parallelPair f g ⋙ Variety.incl T ≅ parallelPair f.hom g.hom :=
      parallelPairIsoMk (Iso.refl _) (Iso.refl _)
    have hcAlg : IsColimit ((Cocone.precompose isoV.hom).obj (liftColimit hcH)) :=
      (IsColimit.precomposeHomEquiv isoV (liftColimit hcH)).symm (liftedColimitIsColimit hcH)
    let _ : CreatesColimit (parallelPair f g) (Variety.incl T) :=
      createsColimitFullSubcategoryInclusion' (parallelPair f g) hcAlg hModel
    let _ : CreatesColimit (parallelPair f g ⋙ Variety.incl T) (AlgSigma.forget T.signature) :=
      createsColimitOfIsoDiagram (AlgSigma.forget T.signature) isoV.symm
    exact inferInstanceAs
      (CreatesColimit (parallelPair f g) (Variety.incl T ⋙ AlgSigma.forget T.signature))

/-- Beck monadicity of `Variety.forget T : Variety T ⥤ HornModel H`. -/
noncomputable instance monadicRightAdjointVarietyForget (T : RelAlgTheory H κ) :
    MonadicRightAdjoint (Variety.forget T) :=
  Monad.monadicOfCreatesGSplitCoequalizers (Variety.freeAdj T)

/-- Canonical concrete Eilenberg–Moore equivalence
`Variety T ≌ Monad.Algebra (freeVarietyMonad T)` over `HornModel H`. -/
noncomputable def varietyEquivMonadAlgebra (T : RelAlgTheory H κ) :
    Variety T ≌ (freeVarietyMonad T).Algebra :=
  have _ : (Monad.comparison (Variety.freeAdj T)).IsEquivalence :=
    (monadicRightAdjointVarietyForget T).eqv
  (Monad.comparison (Variety.freeAdj T)).asEquivalence

/-- `varietyEquivMonadAlgebra T` commutes strictly on the nose with the forgetful functors to
`HornModel H`. -/
@[simp, grind =] theorem varietyEquivMonadAlgebra_forget (T : RelAlgTheory H κ) :
    (varietyEquivMonadAlgebra T).functor ⋙ (freeVarietyMonad T).forget = Variety.forget T := by
  rfl

/-- Natural isomorphism witnessing compatibility of `(varietyEquivMonadAlgebra T).inverse` with
the forgetful functors to `HornModel H`. -/
noncomputable def varietyEquivMonadAlgebraInverseForgetIso (T : RelAlgTheory H κ) :
    (varietyEquivMonadAlgebra T).inverse ⋙ Variety.forget T ≅ (freeVarietyMonad T).forget :=
  Functor.isoWhiskerLeft (varietyEquivMonadAlgebra T).inverse
      (eqToIso (varietyEquivMonadAlgebra_forget T).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (varietyEquivMonadAlgebra T).counitIso (freeVarietyMonad T).forget ≪≫
    Functor.leftUnitor (freeVarietyMonad T).forget

/-- The free-algebra monad `freeVarietyMonad T` of any relational algebraic theory `T` is an
enriched monad on `HornModel H`. -/
theorem isEnrichedMonad_freeVarietyMonad (T : RelAlgTheory H κ) :
    IsEnrichedMonad (freeVarietyMonad T) := by
  rw [isEnrichedMonad_iff, isEnrichedFunctor_iff]
  rintro X Y ⟨α, f_args⟩ he
  let S₀ := T.signature
  let adj := Variety.freeAdj T
  let FX : Variety T := (Variety.free T).obj X
  let FY : Variety T := (Variety.free T).obj Y
  let ηX : X ⟶ (Variety.forget T).obj FX := adj.unit.app X
  let ηY : Y ⟶ (Variety.forget T).obj FY := adj.unit.app Y
  let f_hom (k : Fin (sig.arity α)) : X ⟶ Y := ObjectProperty.homMk (f_args k)
  let Tf (k : Fin (sig.arity α)) : FX ⟶ FY := (Variety.free T).map (f_hom k)
  let E : Set FX :=
    { t : FX | (⟨α, fun k ↦ (Tf k).hom t⟩ : RelEdge sig FY) ∈ FY.obj.carrier.obj.edges }
  have hbase (x : X) : ηX.hom x ∈ E := by
    have hx := (mem_relInternalHom_edges_iff X.obj Y.obj ⟨α, f_args⟩).1 he x
    have hη := ηY.hom.map_edges hx
    have hnat (k : Fin (sig.arity α)) : (Tf k).hom (ηX.hom x) = ηY.hom (f_args k x) :=
      DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (adj.unit.naturality (f_hom k))).symm x
    have hmap : (⟨α, fun k ↦ (Tf k).hom (ηX.hom x)⟩ : RelEdge sig FY) =
        (⟨α, fun k ↦ f_args k x⟩ : RelEdge sig Y).map ηY.hom :=
      RelEdge.mk_eq_mk_iff.2 (funext hnat)
    change (⟨α, fun k ↦ (Tf k).hom (ηX.hom x)⟩ : RelEdge sig FY) ∈ FY.obj.carrier.obj.edges
    rwa [hmap]
  have hclosed : ∀ (σ : S₀.Op) (g : (S₀.arity σ).obj ⟶ FX.obj.carrier.obj),
      (∀ z, g z ∈ E) → (FX.obj.interp σ).hom g ∈ E := fun σ g hg ↦ by
    let h_edge : RelEdge sig ((S₀.arity σ).obj ⟶ FY.obj.carrier.obj) :=
      ⟨α, fun k ↦ g ≫ (Tf k).hom.hom.hom⟩
    have hh_edge : h_edge ∈ ((hornInternalHom H (S₀.arity σ)).obj FY.obj.carrier).obj.edges :=
      (mem_relInternalHom_edges_iff (S₀.arity σ).obj FY.obj.carrier.obj h_edge).2 hg
    have hFY := (FY.obj.interp σ).hom.map_edges hh_edge
    have hcomm : (⟨α, fun k ↦ (Tf k).hom ((FX.obj.interp σ).hom g)⟩ : RelEdge sig FY) =
        h_edge.map (FY.obj.interp σ).hom :=
      RelEdge.mk_eq_mk_iff.2 (funext fun k ↦ (Tf k).hom.comm_apply σ g)
    change (⟨α, fun k ↦ (Tf k).hom ((FX.obj.interp σ).hom g)⟩ : RelEdge sig FY) ∈
      FY.obj.carrier.obj.edges
    rwa [hcomm]
  let FX_sub : AlgSigma S₀ := FX.obj.inducedSubalgebra E hclosed
  let ι_alg : FX_sub ⟶ FX.obj := FX.obj.inducedSubalgebraHom E hclosed
  have hT_sub : T.IsModel FX_sub :=
    FX.property.of_isSubalgebra (FX.obj.isSubalgebra_inducedSubalgebraHom E hclosed)
  let V_sub : Variety T := ⟨FX_sub, hT_sub⟩
  let ι_V : V_sub ⟶ FX := ObjectProperty.homMk ι_alg
  let η₀ : X ⟶ (Variety.forget T).obj V_sub := ObjectProperty.homMk
    ⟨fun x ↦ ⟨ηX.hom x, hbase x⟩, fun _ ha ↦ ηX.hom.map_edges ha⟩
  have hη₀ : η₀ ≫ (Variety.forget T).map ι_V = adj.unit.app X := by ext1; ext x; rfl
  let r : FX ⟶ V_sub := (adj.homEquiv X V_sub).symm η₀
  have hr_id : r ≫ ι_V = 𝟙 FX := (adj.homEquiv X FX).injective (by
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, hη₀,
      Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
    exact (Category.comp_id (adj.unit.app X)).symm)
  refine (mem_relInternalHom_edges_iff FX.obj.carrier.obj FY.obj.carrier.obj _).2 fun t ↦ ?_
  have ht : (r.hom t).1 = t :=
    DFunLike.congr_fun (congrArg (fun k ↦ k.hom.hom.hom) hr_id) t
  change t ∈ E
  exact ht ▸ (r.hom t).2

/-- Every `κ`-ary relational algebraic theory `T` over `H` induces an enriched, `κ`-accessible
monad `freeVarietyMonad T` on `HornModel H` whose Eilenberg–Moore category is concretely
equivalent over `HornModel H` to `Variety T`. -/
theorem exists_enriched_accessible_monad_of_relAlgTheory (T : RelAlgTheory H κ) :
    ∃ (M : Monad (HornModel H)) (e : Variety T ≌ M.Algebra),
      IsEnrichedMonad M ∧ (M : HornModel H ⥤ HornModel H).IsCardinalAccessible κ ∧
        e.functor ⋙ M.forget = Variety.forget T :=
  ⟨freeVarietyMonad T, varietyEquivMonadAlgebra T, isEnrichedMonad_freeVarietyMonad T,
    isCardinalAccessible_freeVarietyMonad T, varietyEquivMonadAlgebra_forget T⟩

end FreeMonadMonadicityAndEnrichment

end Papers.arxiv_2107_03880
end
