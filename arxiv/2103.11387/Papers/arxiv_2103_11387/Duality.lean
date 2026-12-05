module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Howlader, Mohua Banerjee,
   "Topological Representation of Double Boolean Algebras", arXiv:2103.11387,
   https://arxiv.org/abs/2103.11387. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11387.Representation
public import Papers.arxiv_2103_11387.StoneContexts
public import Mathlib.CategoryTheory.Opposites

/-!
# Categorical Equivalences and Dualities for Double Boolean Algebras

Formalization of Section 6 (`Duality results for dBas`, Theorem `\ref{scxt}` and Section 6.2)
and Figure 1 (`Categorical Relations`) of Prosenjit Howlader and Mohua Banerjee, *Topological
Representation of Double Boolean Algebras* (`arXiv:2103.11387`, `2021-03-21`), under standard
Lean axioms.

## Main declarations

- `primaryTopContext_isStoneContext`, `primaryStoneContext`: for every dBa $\mathbf{D}$,
  $\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$ is a Stone context (`Theorem \ref{scxt}`).
- `instPureFunctorEssSurj`, `instPureFunctorIsEquivalence`, `fcdbaEquivPdba`: the pure-subalgebra
  functor $G : \mathbf{FCDBA} \to \mathbf{PDBA}$ is an equivalence of categories
  (`Theorem \ref{algebricdualty}`).
- `continuous_evalPrimaryFilter`, `continuous_evalPrimaryIdeal`, `evalPrimaryFilter_surjective`,
  `evalPrimaryIdeal_surjective`, `evalTopContextHomeo`: for every Stone context $\mathbb{K}^T$,
  $(k_1, k_2) : \mathbb{K}^T \to \mathbb{K}^T_{\mathrm{pr}}(\mathcal{S}^T(\mathbb{K}^T))$ is a
  CTSCR-homeomorphism (`Theorem \ref{isom for boolean ctx}`).
- `pureIsoClopenSemi_naturality`: naturality $h_2 \circ f = f_{\alpha_f \beta_f} \circ h_1$ of
  the pure-dBa representation isomorphism (`Proposition \ref{diagram comut}`).
- `stoneContextFunctor`, `instStoneContextFunctorFaithful`, `instStoneContextFunctorFull`,
  `instStoneContextFunctorEssSurj`, `instStoneContextFunctorIsEquivalence`, `pdbaEquivScxtOp`:
  the contravariant functor $F : \mathbf{PDBA} \to \mathbf{Scxt}^{\mathrm{op}}$ is an equivalence
  of categories (`Theorem \ref{duality}`).
- `fcdbaStoneContextFunctor`, `instFcdbaStoneContextFunctorIsEquivalence`, `fcdbaEquivScxtOp`:
  the composite $F \circ G : \mathbf{FCDBA} \to \mathbf{Scxt}^{\mathrm{op}}$ is an equivalence of
  categories (`Theorem \ref{fcdbaduallty}` and Figure 1, `Categorical Relations`).

## Source correspondence

- `main.tex` (`arXiv:2103.11387`, `2021-03-21`), Section 6 and Section 7 (`\label{conclusion}`,
  Figure 1):
  - `Theorem \ref{scxt}`: `primaryTopContext_isStoneContext`, `primaryStoneContext`.
  - `Theorem \ref{algebricdualty}`: `instPureFunctorEssSurj`, `instPureFunctorIsEquivalence`,
    `fcdbaEquivPdba`.
  - `Theorem \ref{isom for boolean ctx}`: `continuous_evalPrimaryFilter`,
    `continuous_evalPrimaryIdeal`, `evalPrimaryFilter_surjective`, `evalPrimaryIdeal_surjective`,
    `evalTopContextHomeo`.
  - `Proposition \ref{diagram comut}`: `pureIsoClopenSemi_naturality`.
  - `Theorem \ref{duality}`: `stoneContextFunctor`, `instStoneContextFunctorFaithful`,
    `instStoneContextFunctorFull`, `instStoneContextFunctorEssSurj`,
    `instStoneContextFunctorIsEquivalence`, `pdbaEquivScxtOp`.
  - `Theorem \ref{fcdbaduallty}` & Figure 1 (`Categorical Relations`):
    `fcdbaStoneContextFunctor`, `instFcdbaStoneContextFunctorIsEquivalence`, `fcdbaEquivScxtOp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_11387

open Set Function Concept Order CategoryTheory
open Order.DoubleBooleanAlgebra (PrimaryFilter PrimaryIdeal complStandardRel
  PureSubalgebra IsPure IsFullyContextual)
open scoped Order.DoubleBooleanAlgebra PrimarySpace

/-! ### $\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$ is a Stone context -/

section PrimaryStoneContext

/-- For any double Boolean algebra $\mathbf{D}$, the topological context
$\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$ is a Stone context. -/
theorem primaryTopContext_isStoneContext (D : Type*) [DoubleBooleanAlgebra D] :
    (primaryTopContext D).IsStoneContext :=
  ⟨primaryTopContext_isCTSCR D, primaryFilter_isStoneSpace, primaryIdeal_isStoneSpace,
    fun F I h ↦ (complStandardRel_iff_forall_clopenSemi F I).mpr h⟩

/-- Bundled Stone context $\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$ associated to a double
Boolean algebra $\mathbf{D}$. -/
def primaryStoneContext (D : Type*) [DoubleBooleanAlgebra D] : StoneContext :=
  StoneContext.ofIsStoneContext (primaryTopContext D) (primaryTopContext_isStoneContext D)

/-- The underlying topological context of `primaryStoneContext D` is `primaryTopContext D`. -/
theorem primaryStoneContext_toTopContext (D : Type*) [DoubleBooleanAlgebra D] :
    (primaryStoneContext D).toTopContext = primaryTopContext D := rfl

/-- The underlying CTSCR of `primaryStoneContext D` is `primaryCTSCR D`. -/
theorem primaryStoneContext_toCTSCR (D : Type*) [DoubleBooleanAlgebra D] :
    (primaryStoneContext D).toCTSCR = primaryCTSCR D := rfl

end PrimaryStoneContext

/-! ### Equivalence of $\mathbf{FCDBA}$ and $\mathbf{PDBA}$ -/

section AlgebraicEquivalence

universe u

/-- Essential surjectivity of the pure-subalgebra functor
$G : \mathbf{FCDBA} \to \mathbf{PDBA}$. -/
instance instPureFunctorEssSurj : pureFunctor.{u}.EssSurj where
  mem_essImage A := by
    let X : FCDBACat.{u} :=
      FCDBACat.of (ClopenOOProtoconcept (primaryCTSCR A.carrier).toTopContext)
    refine ⟨X, ⟨PDBACat.mkIso ?_⟩⟩
    exact (ClopenOOSemiconcept.isoPureSubalgebra (primaryCTSCR A.carrier)).symm.trans
      (pureIsoClopenSemi A.carrier).symm

/-- The pure-subalgebra functor $G : \mathbf{FCDBA} \to \mathbf{PDBA}$ is a categorical
equivalence. -/
instance instPureFunctorIsEquivalence : pureFunctor.{u}.IsEquivalence where

/-- Categorical equivalence $\mathbf{FCDBA} \simeq \mathbf{PDBA}$ witnessed by `pureFunctor`. -/
noncomputable def fcdbaEquivPdba : FCDBACat.{u} ≌ PDBACat.{u} :=
  pureFunctor.{u}.asEquivalence

end AlgebraicEquivalence

/-! ### Unit CTSCR-homeomorphism for Stone contexts -/

section EvaluationHomeo

/-- Continuity of the evaluation map
$k_1 : (G, \tau_1) \to (\mathcal{F}_{\mathrm{pr}}(\mathcal{S}^T(\mathbb{K}^T)), \mathcal{T})$
on objects of a Stone context. -/
theorem continuous_evalPrimaryFilter (K : StoneContext) :
    Continuous (evalPrimaryFilter K.toCTSCR) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
  rw [preimage_compl, preimage_evalPrimaryFilter_basicSet, compl_compl]
  exact c.isClopen_extent.isOpen

/-- Continuity of the evaluation map
$k_2 : (M, \tau_2) \to (\mathcal{I}_{\mathrm{pr}}(\mathcal{S}^T(\mathbb{K}^T)), \mathcal{J})$
on properties of a Stone context. -/
theorem continuous_evalPrimaryIdeal (K : StoneContext) :
    Continuous (evalPrimaryIdeal K.toCTSCR) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
  rw [preimage_compl, preimage_evalPrimaryIdeal_basicSet]
  exact c.isClopen_intent.isClosed.isOpen_compl

/-- Surjectivity of $k_1 : G \to \mathcal{F}_{\mathrm{pr}}(\mathcal{S}^T(\mathbb{K}^T))$ for any
Stone context $\mathbb{K}^T$. -/
theorem evalPrimaryFilter_surjective (K : StoneContext) :
    Surjective (evalPrimaryFilter K.toCTSCR) := by
  have _ : CompactSpace K.Obj := K.compactObj
  have _ : T2Space (PrimaryFilter (ClopenOOSemiconcept K.toTopContext)) := primaryFilter_t2Space
  have hclosed : IsClosed (Set.range (evalPrimaryFilter K.toCTSCR)) :=
    (isCompact_range (continuous_evalPrimaryFilter K)).isClosed
  have hdense : Dense (Set.range (evalPrimaryFilter K.toCTSCR)) := by
    rw [dense_iff_inter_open]
    intro O hO ⟨F₀, hF₀O⟩
    obtain ⟨J, hJne, hOeq⟩ := primaryFilter_isOpen_iff_exists_iUnion_finset.mp hO
    rw [hOeq] at hF₀O
    obtain ⟨B, hBJ, hF₀B⟩ := mem_iUnion₂.mp hF₀O
    have hBne : B.Nonempty := hJne B hBJ
    rw [biInter_primaryFilter_basicSet_neg hBne] at hF₀B
    let a : ClopenOOSemiconcept K.toTopContext := finBSup B
    have haF₀ : a ∉ F₀ := F₀.neg_mem_iff.mp hF₀B
    have ha_ne : a.extent.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hempty
      have haa : a ⊓ a = DoubleBooleanAlgebra.neg (⊥ : ClopenOOSemiconcept K.toTopContext) := by
        apply ClopenOOSemiconcept.ext
        · simp [hempty]
        · simp [hempty]
      have hmem : a ⊓ a ∈ F₀ := by
        rw [haa]
        exact F₀.neg_mem_iff.mpr F₀.bot_notMem
      exact haF₀ (F₀.infPart_mem_iff.mp hmem)
    obtain ⟨g, hg⟩ := ha_ne
    refine ⟨evalPrimaryFilter K.toCTSCR g, ?_, ⟨g, rfl⟩⟩
    rw [hOeq]
    refine mem_biUnion hBJ ?_
    rw [biInter_primaryFilter_basicSet_neg hBne, PrimaryFilter.mem_basicSet, mem_evalPrimaryFilter]
    simp [a, hg]
  have huniv : Set.range (evalPrimaryFilter K.toCTSCR) = univ := by
    rw [← hclosed.closure_eq, hdense.closure_eq]
  intro F
  have hmem : F ∈ Set.range (evalPrimaryFilter K.toCTSCR) := by rw [huniv]; trivial
  exact hmem

/-- Surjectivity of $k_2 : M \to \mathcal{I}_{\mathrm{pr}}(\mathcal{S}^T(\mathbb{K}^T))$ for any
Stone context $\mathbb{K}^T$. -/
theorem evalPrimaryIdeal_surjective (K : StoneContext) :
    Surjective (evalPrimaryIdeal K.toCTSCR) := by
  have _ : CompactSpace K.PropCarrier := K.compactProp
  have _ : T2Space (PrimaryIdeal (ClopenOOSemiconcept K.toTopContext)) := primaryIdeal_t2Space
  have hclosed : IsClosed (Set.range (evalPrimaryIdeal K.toCTSCR)) :=
    (isCompact_range (continuous_evalPrimaryIdeal K)).isClosed
  have hdense : Dense (Set.range (evalPrimaryIdeal K.toCTSCR)) := by
    rw [dense_iff_inter_open]
    intro O hO ⟨I₀, hI₀O⟩
    obtain ⟨J, hJne, hOeq⟩ := primaryIdeal_isOpen_iff_exists_iUnion_finset.mp hO
    rw [hOeq] at hI₀O
    obtain ⟨B, hBJ, hI₀B⟩ := mem_iUnion₂.mp hI₀O
    have hBne : B.Nonempty := hJne B hBJ
    rw [biInter_primaryIdeal_basicSet_opp hBne] at hI₀B
    let b : ClopenOOSemiconcept K.toTopContext := finBInf B
    have hbI₀ : b ∉ I₀ := I₀.opp_mem_iff.mp hI₀B
    have hb_ne : b.intentᶜ.Nonempty := by
      rw [Set.nonempty_iff_ne_empty, ne_eq, compl_empty_iff]
      intro huniv_b
      have hbb : b ⊔ b = DoubleBooleanAlgebra.opp (⊤ : ClopenOOSemiconcept K.toTopContext) := by
        apply ClopenOOSemiconcept.ext
        · simp [huniv_b]
        · simp [huniv_b]
      have hmem : b ⊔ b ∈ I₀ := by
        rw [hbb]
        exact I₀.opp_mem_iff.mpr I₀.top_notMem
      exact hbI₀ (I₀.supPart_mem_iff.mp hmem)
    obtain ⟨m, hm⟩ := hb_ne
    refine ⟨evalPrimaryIdeal K.toCTSCR m, ?_, ⟨m, rfl⟩⟩
    rw [hOeq]
    refine mem_biUnion hBJ ?_
    rw [biInter_primaryIdeal_basicSet_opp hBne, PrimaryIdeal.mem_basicSet, mem_evalPrimaryIdeal]
    exact hm
  have huniv : Set.range (evalPrimaryIdeal K.toCTSCR) = univ := by
    rw [← hclosed.closure_eq, hdense.closure_eq]
  intro I
  have hmem : I ∈ Set.range (evalPrimaryIdeal K.toCTSCR) := by rw [huniv]; trivial
  exact hmem

/-- For every Stone context $\mathbb{K}^T$, the evaluation pair $(k_1, k_2)$ is a
CTSCR-homeomorphism from $\mathbb{K}^T$ to
$\mathbb{K}^T_{\mathrm{pr}}(\mathcal{S}^T(\mathbb{K}^T))$. -/
noncomputable def evalTopContextHomeo (K : StoneContext) :
    TopContextHomeo K.toTopContext
      (primaryTopContext (ClopenOOSemiconcept K.toTopContext)) where
  objHomeo :=
    @homeo_of_bijective_continuous K.Obj (PrimaryFilter (ClopenOOSemiconcept K.toTopContext))
      K.topObj (primaryFilterTop _) K.compactObj primaryFilter_t2Space
      (evalPrimaryFilter K.toCTSCR) (continuous_evalPrimaryFilter K)
      ⟨evalPrimaryFilter_injective K, evalPrimaryFilter_surjective K⟩
  propHomeo :=
    @homeo_of_bijective_continuous K.PropCarrier
      (PrimaryIdeal (ClopenOOSemiconcept K.toTopContext))
      K.topProp (primaryIdealTop _) K.compactProp primaryIdeal_t2Space
      (evalPrimaryIdeal K.toCTSCR) (continuous_evalPrimaryIdeal K)
      ⟨evalPrimaryIdeal_injective K, evalPrimaryIdeal_surjective K⟩
  map_rel_iff := evalPrimaryFilter_complStandardRel_iff K

/-- Action of `(evalTopContextHomeo K).objHomeo` on objects is `evalPrimaryFilter`. -/
theorem evalTopContextHomeo_objHomeo (K : StoneContext) (g : K.Obj) :
    (evalTopContextHomeo K).objHomeo g = evalPrimaryFilter K.toCTSCR g := rfl

/-- Action of `(evalTopContextHomeo K).propHomeo` on properties is `evalPrimaryIdeal`. -/
theorem evalTopContextHomeo_propHomeo (K : StoneContext) (m : K.PropCarrier) :
    (evalTopContextHomeo K).propHomeo m = evalPrimaryIdeal K.toCTSCR m := rfl

end EvaluationHomeo

/-! ### Naturality and categorical dualities with $\mathbf{Scxt}^{\mathrm{op}}$ -/

section Duality

universe u

/-- Naturality of the pure-dBa representation isomorphism: for pure double Boolean algebras
$\mathbf{D}_1, \mathbf{D}_2$ and any dBa isomorphism $f : \mathbf{D}_1 \cong \mathbf{D}_2$,
$h_2 \circ f = f_{\alpha_f \beta_f} \circ h_1$. -/
theorem pureIsoClopenSemi_naturality {D₁ D₂ : Type*} [DoubleBooleanAlgebra D₁]
    [DoubleBooleanAlgebra D₂] [IsPure D₁] [IsPure D₂] (f : DoubleBooleanIso D₁ D₂) :
    (pureIsoClopenSemi D₁).trans
        (pullbackSemiIso (K₁ := primaryCTSCR D₂) (K₂ := primaryCTSCR D₁)
          (primaryTopContextHomeoOfIso f)) =
      f.trans (pureIsoClopenSemi D₂) := by
  apply DoubleBooleanIso.ext
  intro x
  apply ClopenOOSemiconcept.ext
  · ext (F : PrimaryFilter D₂)
    change f.toHom (DoubleBooleanAlgebra.neg x) ∈ F ↔ DoubleBooleanAlgebra.neg (f x) ∈ F
    rw [f.toHom.map_neg]
    rfl
  · change (primaryTopContextHomeoOfIso f).propHomeo ⁻¹' PrimaryIdeal.basicSet x =
      PrimaryIdeal.basicSet (f x)
    ext (I : PrimaryIdeal D₂)
    rfl

/-- Contravariant Stone-context functor
$F : \mathbf{PDBA} \to \mathbf{Scxt}^{\mathrm{op}}$, sending a pure dBa $\mathbf{D}$ to
$\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$ and a dBa isomorphism $f$ to $(\alpha_f, \beta_f)$. -/
noncomputable def stoneContextFunctor : PDBACat.{u} ⥤ ScxtCat.{u}ᵒᵖ where
  obj A := Opposite.op (ScxtCat.of (primaryStoneContext A.carrier))
  map f := Quiver.Hom.op (primaryTopContextHomeoOfIso f)
  map_id A := Quiver.Hom.unop_inj (ScxtCat.hom_ext
    (fun _ ↦ SetLike.ext (A := PrimaryFilter A.carrier) fun _ ↦ Iff.rfl)
    (fun _ ↦ SetLike.ext (A := PrimaryIdeal A.carrier) fun _ ↦ Iff.rfl))
  map_comp {A _ _} _ _ := Quiver.Hom.unop_inj (ScxtCat.hom_ext
    (fun _ ↦ SetLike.ext (A := PrimaryFilter A.carrier) fun _ ↦ Iff.rfl)
    (fun _ ↦ SetLike.ext (A := PrimaryIdeal A.carrier) fun _ ↦ Iff.rfl))

/-- Action of `stoneContextFunctor` on objects. -/
theorem stoneContextFunctor_obj (A : PDBACat.{u}) :
    stoneContextFunctor.obj A = Opposite.op (ScxtCat.of (primaryStoneContext A.carrier)) := rfl

/-- Action of `stoneContextFunctor` on morphisms. -/
theorem stoneContextFunctor_map {A B : PDBACat.{u}} (f : A ⟶ B) :
    stoneContextFunctor.map f = Quiver.Hom.op (primaryTopContextHomeoOfIso f) := rfl

/-- Faithfulness of $F : \mathbf{PDBA} \to \mathbf{Scxt}^{\mathrm{op}}$. -/
instance instStoneContextFunctorFaithful : stoneContextFunctor.{u}.Faithful where
  map_injective {A B} f g h := by
    have hhomeo : primaryTopContextHomeoOfIso f = primaryTopContextHomeoOfIso g :=
      congrArg Quiver.Hom.unop h
    have hnat : f.trans (pureIsoClopenSemi B.carrier) = g.trans (pureIsoClopenSemi B.carrier) := by
      rw [← pureIsoClopenSemi_naturality f, ← pureIsoClopenSemi_naturality g, hhomeo]
    apply PDBACat.hom_ext
    intro x
    have hx := congrArg (fun e : DoubleBooleanIso A.carrier _ ↦ e x) hnat
    exact (pureIsoClopenSemi B.carrier).injective hx

/-- Fullness of $F : \mathbf{PDBA} \to \mathbf{Scxt}^{\mathrm{op}}$. -/
instance instStoneContextFunctorFull : stoneContextFunctor.{u}.Full where
  map_surjective {A B} h := by
    let k : TopContextHomeo (primaryTopContext B.carrier) (primaryTopContext A.carrier) := h.unop
    let l : A ⟶ B :=
      ((pureIsoClopenSemi A.carrier).trans
        (pullbackSemiIso (K₁ := primaryCTSCR B.carrier) (K₂ := primaryCTSCR A.carrier) k)).trans
        (pureIsoClopenSemi B.carrier).symm
    refine ⟨l, Quiver.Hom.unop_inj ?_⟩
    have hnat : (pureIsoClopenSemi A.carrier).trans
        (pullbackSemiIso (K₁ := primaryCTSCR B.carrier) (K₂ := primaryCTSCR A.carrier)
          (primaryTopContextHomeoOfIso l)) =
        (pureIsoClopenSemi A.carrier).trans
          (pullbackSemiIso (K₁ := primaryCTSCR B.carrier) (K₂ := primaryCTSCR A.carrier) k) := by
      rw [pureIsoClopenSemi_naturality l]
      apply DoubleBooleanIso.ext
      intro x
      exact (pureIsoClopenSemi B.carrier).apply_symm_apply _
    have hpb :
        pullbackSemiIso (K₁ := primaryCTSCR B.carrier) (K₂ := primaryCTSCR A.carrier)
          (primaryTopContextHomeoOfIso l) =
        pullbackSemiIso (K₁ := primaryCTSCR B.carrier) (K₂ := primaryCTSCR A.carrier) k := by
      apply DoubleBooleanIso.ext
      intro s
      have hs := congrArg (fun e : DoubleBooleanIso A.carrier _ ↦
        e ((pureIsoClopenSemi A.carrier).symm s)) hnat
      simpa only [DoubleBooleanIso.trans_apply, DoubleBooleanIso.apply_symm_apply] using hs
    exact pullbackSemiIso_injective
      (K₁ := primaryStoneContext B.carrier) (K₂ := primaryStoneContext A.carrier) hpb

/-- Essential surjectivity of $F : \mathbf{PDBA} \to \mathbf{Scxt}^{\mathrm{op}}$. -/
instance instStoneContextFunctorEssSurj : stoneContextFunctor.{u}.EssSurj where
  mem_essImage Y := by
    let K : StoneContext.{u, u} := Y.unop.carrier
    let A : PDBACat.{u} := PDBACat.of (ClopenOOSemiconcept K.toTopContext)
    refine ⟨A, ⟨(ScxtCat.mkIso (K₁ := Y.unop)
      (K₂ := ScxtCat.of (primaryStoneContext A.carrier)) (evalTopContextHomeo K)).op⟩⟩

/-- The contravariant functor $F : \mathbf{PDBA} \to \mathbf{Scxt}^{\mathrm{op}}$ is an
equivalence of categories. -/
instance instStoneContextFunctorIsEquivalence : stoneContextFunctor.{u}.IsEquivalence where

/-- Categorical dual equivalence $\mathbf{PDBA} \simeq \mathbf{Scxt}^{\mathrm{op}}$ witnessed by
`stoneContextFunctor`. -/
noncomputable def pdbaEquivScxtOp : PDBACat.{u} ≌ ScxtCat.{u}ᵒᵖ :=
  stoneContextFunctor.{u}.asEquivalence

/-- Composite equivalence functor $F \circ G : \mathbf{FCDBA} \to \mathbf{Scxt}^{\mathrm{op}}$
between fully contextual double Boolean algebras and the opposite category of Stone contexts. -/
noncomputable def fcdbaStoneContextFunctor : FCDBACat.{u} ⥤ ScxtCat.{u}ᵒᵖ :=
  pureFunctor.{u} ⋙ stoneContextFunctor.{u}

/-- The composite functor $F \circ G : \mathbf{FCDBA} \to \mathbf{Scxt}^{\mathrm{op}}$ is an
equivalence of categories. -/
instance instFcdbaStoneContextFunctorIsEquivalence :
    fcdbaStoneContextFunctor.{u}.IsEquivalence :=
  inferInstanceAs (pureFunctor.{u} ⋙ stoneContextFunctor.{u}).IsEquivalence

/-- Categorical dual equivalence $\mathbf{FCDBA} \simeq \mathbf{Scxt}^{\mathrm{op}}$ witnessed by
`fcdbaStoneContextFunctor`. -/
noncomputable def fcdbaEquivScxtOp : FCDBACat.{u} ≌ ScxtCat.{u}ᵒᵖ :=
  fcdbaStoneContextFunctor.{u}.asEquivalence

end Duality

end Papers.arxiv_2103_11387
