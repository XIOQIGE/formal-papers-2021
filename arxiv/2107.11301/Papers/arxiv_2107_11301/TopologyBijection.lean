module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eduardo Ochs, "Each closure operator induces
a topology and vice-versa ("version for children")", arXiv:2107.11301v1,
https://arxiv.org/abs/2107.11301. Original paper copyright (c) 2021 Eduardo Ochs, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2107_11301.ClosureTopologies
public import Papers.arxiv_2107_11301.GeneralTopos

/-!
# Inclusion Closure–Topology Bijection (`Sections 2.5 & 2.6`)

This module formalizes Subsections 2.5 and 2.6 of Eduardo Ochs,
*Each closure operator induces a topology and vice-versa ("version for children")*
(`arXiv:2107.11301v1`):

- **Closure operators induce Lawvere–Tierney topologies (Section 2.5, Theorems 2.5.1 & 2.5.2)**:
  truth-closure object $J := \overline{1_\top} \subseteq \Omega$ (`truthClosureSubset`), induced
  topology $j := \chi_{\overline{\top}}$ (`toModalityHom`), identity $\chi_{\overline{S}} =
  \chi_S \gg j$ (`χSubset_cl`), verification of `LT1` (via $d = \top$), `LT2` (via
  $\overline{\mathrm{id}_\Omega} = \mathrm{id}_\Omega$), and `LT3` (via the universal projections
  $\chi_{\top \times \mathrm{id}} = \pi_1$ and $\chi_{\mathrm{id} \times \top} = \pi_2$).
- **Mutual-inverse bijection (Section 2.6, `\label{clop-top-bij}`)**:
  `InclusionClosureOperator.toInclusionClosure_toModality`,
  `InclusionClosureOperator.toModality_toInclusionClosure`, and the order isomorphism
  `InclusionClosureOperator.orderIsoModality : InclusionClosureOperator ℐ ≃o
  Subobject.LawvereTierneyModality ℐ.classifier`, compatibility with `orderIsoUniversalClosure`,
  and `[Nontrivial]` / non-tautology separation witnesses on `SubsetSet`.

## Main declarations

- `Papers.arxiv_2107_11301.InclusionClosureOperator.truthClosureSubset`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.toModalityHom`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.χSubset_cl`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.toModality`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.toInclusionClosure_toModality`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.toModality_toInclusionClosure`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.orderIsoModality`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.orderIsoUniversalClosure_toModality`,
  `Papers.arxiv_2107_11301.SubsetSet.bot_lt_top_inclusionClosureOperator`,
  `Papers.arxiv_2107_11301.SubsetSet.exists_subsetOp_not_inclusionClosureOperator`

## Source correspondence

- `2020clops-and-tops.tex` (`arXiv:2107.11301v1`):
  - Section 2.5 (Theorems 2.5.1 & 2.5.2): `InclusionClosureOperator.truthClosureSubset`,
    `InclusionClosureOperator.toModalityHom`, `InclusionClosureOperator.χSubset_cl`,
    `InclusionClosureOperator.toModality`.
  - Section 2.6 (`\label{clop-top-bij}`): `InclusionClosureOperator.toInclusionClosure_toModality`,
    `InclusionClosureOperator.toModality_toInclusionClosure`,
    `InclusionClosureOperator.orderIsoModality`.
-/

@[expose] public section

namespace Papers.arxiv_2107_11301

open CategoryTheory Category Limits

universe v u

namespace InclusionClosureOperator
section ClopToTopAndBijection
variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] {ℐ : InclusionStructure E}

/-- Truth-closure subset `J := 1̄ = cl Ω truthSubset` in `SubsetObj ℐ ℐ.classifier.Ω`
(`\diag{def-J}`). -/
noncomputable def truthClosureSubset (c : InclusionClosureOperator ℐ) :
    SubsetObj ℐ ℐ.classifier.Ω :=
  c.cl ℐ.classifier.Ω ℐ.truthSubset

/-- Underlying endomorphism `j := χ_{⊤̄} : Ω ⟶ Ω` classified by `truthClosureSubset c`. -/
noncomputable def toModalityHom (c : InclusionClosureOperator ℐ) :
    ℐ.classifier.Ω ⟶ ℐ.classifier.Ω :=
  ℐ.χSubset c.truthClosureSubset

theorem toModalityHom_def (c : InclusionClosureOperator ℐ) :
    c.toModalityHom = ℐ.χSubset (c.cl ℐ.classifier.Ω ℐ.truthSubset) := rfl

/-- **Theorem 2.5.1 (`thm:clop-to-top-1`)**: for every subset `S : SubsetObj ℐ D`, the classifying
map of its closure satisfies `χ_{S̄} = χ_S ≫ j` (`j ∘ χ_d` in traditional composition order). -/
@[simp, grind =]
theorem χSubset_cl (c : InclusionClosureOperator ℐ) {D : E} (S : SubsetObj ℐ D) :
    ℐ.χSubset (c.cl D S) = ℐ.χSubset S ≫ c.toModalityHom := by
  conv_lhs => rw [← ℐ.sigmaSubset_χSubset S, InclusionStructure.sigmaSubset_def, c.cl_pullback]
  exact ℐ.χSubset_pullbackSubset (ℐ.χSubset S) c.truthClosureSubset

/-- Characteristic map of `truthSubset` (`⊤ : 1 ↪ Ω`) is `𝟙 Ω` (`\diag{j-clop-j}`). -/
@[simp, grind =]
theorem χSubset_truthSubset (ℐ : InclusionStructure E) :
    ℐ.χSubset ℐ.truthSubset = 𝟙 ℐ.classifier.Ω := by
  rw [← ℐ.sigmaSubset_id, ℐ.χSubset_sigmaSubset]

/-- **Theorem 2.5.2 (`thm:clop-to-top-2`)**: `c.toModalityHom` obeys `LT1`, `LT2`, and `LT3`,
forming a `Subobject.LawvereTierneyModality ℐ.classifier` via the source paper's specialization
proofs (`d = ⊤` for `LT1`, `cl Ω ⊤ = ⊤` for `LT2`, and `(c, d) = (⊤ × id, id × ⊤)` for `LT3`). -/
noncomputable def toModality (c : InclusionClosureOperator ℐ) :
    Subobject.LawvereTierneyModality ℐ.classifier where
  hom := c.toModalityHom
  truth_comp := by
    have htop := c.χSubset_cl (⊤ : SubsetObj ℐ ℐ.classifier.Ω)
    rw [c.cl_top, ℐ.χSubset_top] at htop
    have ht : ℐ.classifier.truth ≫ ℐ.classifier.trueConst ℐ.classifier.Ω = ℐ.classifier.truth := by
      rw [Subobject.Classifier.trueConst_def, ← assoc,
        ℐ.classifier.isTerminalΩ₀.hom_ext (ℐ.classifier.truth ≫ ℐ.classifier.χ₀ _) (𝟙 _), id_comp]
    calc ℐ.classifier.truth ≫ c.toModalityHom
        = (ℐ.classifier.truth ≫ ℐ.classifier.trueConst ℐ.classifier.Ω) ≫ c.toModalityHom := by
            rw [ht]
      _ = ℐ.classifier.truth ≫ ℐ.classifier.trueConst ℐ.classifier.Ω ≫ c.toModalityHom :=
            assoc _ _ _
      _ = ℐ.classifier.truth ≫ ℐ.classifier.trueConst ℐ.classifier.Ω := by rw [← htop]
      _ = ℐ.classifier.truth := ht
  idem := by
    have hidem : ℐ.χSubset (c.cl ℐ.classifier.Ω (c.cl ℐ.classifier.Ω ℐ.truthSubset)) =
        ℐ.χSubset (c.cl ℐ.classifier.Ω ℐ.truthSubset) := congrArg ℐ.χSubset (c.cl_idem _ _)
    rw [c.χSubset_cl, c.χSubset_cl, χSubset_truthSubset, id_comp] at hidem
    exact hidem
  conjHom_comp := by
    let Sc : SubsetObj ℐ (Limits.prod ℐ.classifier.Ω ℐ.classifier.Ω) :=
      ℐ.canSubset (ClassifierOps.truthProdId ℐ.classifier)
    let Sd : SubsetObj ℐ (Limits.prod ℐ.classifier.Ω ℐ.classifier.Ω) :=
      ℐ.canSubset (ClassifierOps.idProdTruth ℐ.classifier)
    have hχc : ℐ.χSubset Sc = Limits.prod.fst := by
      apply (ℐ.classifier.predEquiv _).injective
      rw [InclusionStructure.χSubset_def, Subobject.Classifier.predEquiv_χ,
        ← SubsetObj.orderIsoSubobject_apply, ℐ.orderIsoSubobject_canSubset,
        ← ClassifierOps.χ_truthProdId ℐ.classifier, Subobject.Classifier.predEquiv_χ]
    have hχd : ℐ.χSubset Sd = Limits.prod.snd := by
      apply (ℐ.classifier.predEquiv _).injective
      rw [InclusionStructure.χSubset_def, Subobject.Classifier.predEquiv_χ,
        ← SubsetObj.orderIsoSubobject_apply, ℐ.orderIsoSubobject_canSubset,
        ← ClassifierOps.χ_idProdTruth ℐ.classifier, Subobject.Classifier.predEquiv_χ]
    have hC4 := congrArg ℐ.χSubset (c.cl_inf (Limits.prod ℐ.classifier.Ω ℐ.classifier.Ω) Sc Sd)
    rw [c.χSubset_cl, ℐ.χSubset_inf, ℐ.χSubset_inf, c.χSubset_cl, c.χSubset_cl, hχc, hχd] at hC4
    have hid : Limits.prod.lift (Limits.prod.fst : Limits.prod ℐ.classifier.Ω ℐ.classifier.Ω ⟶ _)
        Limits.prod.snd = 𝟙 _ := by apply Limits.prod.hom_ext <;> simp
    have hmap : Limits.prod.lift (Limits.prod.fst ≫ c.toModalityHom)
        (Limits.prod.snd ≫ c.toModalityHom) =
        Limits.prod.map c.toModalityHom c.toModalityHom := by apply Limits.prod.hom_ext <;> simp
    rw [assoc, hid, id_comp, hmap] at hC4
    exact hC4

@[simp, grind =] theorem toModality_hom (c : InclusionClosureOperator ℐ) :
    c.toModality.hom = c.toModalityHom := rfl

/-- **Section 2.6 (`\diag{clop-j-clop}`)**: `clop ↦ j ↦ clop` is the identity on
`InclusionClosureOperator ℐ`. -/
@[simp, grind =]
theorem toInclusionClosure_toModality (c : InclusionClosureOperator ℐ) :
    ModalityOps.toInclusionClosure ℐ c.toModality = c := by
  ext D S
  rw [ModalityOps.toInclusionClosure_cl_apply, toModality_hom,
    ← c.χSubset_cl S, ℐ.sigmaSubset_χSubset]

/-- **Section 2.6 (`\diag{j-clop-j}`)**: `j ↦ clop ↦ j` is the identity on
`Subobject.LawvereTierneyModality ℐ.classifier`. -/
@[simp, grind =]
theorem toModality_toInclusionClosure (ℐ : InclusionStructure E)
    (j : Subobject.LawvereTierneyModality ℐ.classifier) :
    (ModalityOps.toInclusionClosure ℐ j).toModality = j := by
  ext
  rw [toModality_hom, toModalityHom_def,
    ModalityOps.toInclusionClosure_cl_apply, χSubset_truthSubset, id_comp,
    ℐ.χSubset_sigmaSubset]

/-- **Main Bijection (Section 2.6, `\label{clop-top-bij}`)**: order isomorphism between closure
operators on a category with inclusions `ℐ` and Lawvere–Tierney topologies on `ℐ.classifier`. -/
noncomputable def orderIsoModality (ℐ : InclusionStructure E) :
    InclusionClosureOperator ℐ ≃o Subobject.LawvereTierneyModality ℐ.classifier where
  toFun := toModality
  invFun := ModalityOps.toInclusionClosure ℐ
  left_inv := toInclusionClosure_toModality
  right_inv := toModality_toInclusionClosure ℐ
  map_rel_iff' {c₁ c₂} := by
    refine ⟨fun h D S ↦ ?_, fun h ↦ ?_⟩
    · have hle : (ModalityOps.toInclusionClosure ℐ c₁.toModality).cl D S ≤
          (ModalityOps.toInclusionClosure ℐ c₂.toModality).cl D S := by
        rw [ModalityOps.toInclusionClosure_cl_apply,
          ModalityOps.toInclusionClosure_cl_apply]
        apply (SubsetObj.orderIsoSubobject ℐ D).le_iff_le.mp
        rw [ℐ.orderIsoSubobject_sigmaSubset, ℐ.orderIsoSubobject_sigmaSubset,
          ℐ.classifier.predEquiv_comp, ℐ.classifier.predEquiv_comp]
        exact (Subobject.pullback (ℐ.χSubset S)).monotone
          ((Subobject.LawvereTierneyModality.le_iff).mp h)
      simpa using hle
    · change ℐ.classifier.predEquiv ℐ.classifier.Ω c₁.toModalityHom ≤
        ℐ.classifier.predEquiv ℐ.classifier.Ω c₂.toModalityHom
      rw [← ℐ.orderIsoSubobject_sigmaSubset, ← ℐ.orderIsoSubobject_sigmaSubset,
        toModalityHom_def, toModalityHom_def, ℐ.sigmaSubset_χSubset, ℐ.sigmaSubset_χSubset]
      exact (SubsetObj.orderIsoSubobject ℐ ℐ.classifier.Ω).monotone
        (h ℐ.classifier.Ω ℐ.truthSubset)

@[simp, grind =] theorem orderIsoModality_apply (c : InclusionClosureOperator ℐ) :
    orderIsoModality ℐ c = c.toModality := rfl

@[simp, grind =] theorem orderIsoModality_symm_apply
    (j : Subobject.LawvereTierneyModality ℐ.classifier) :
    (orderIsoModality ℐ).symm j = ModalityOps.toInclusionClosure ℐ j := rfl

/-- Compatibility of `InclusionClosureOperator.orderIsoModality` with
`LawvereTierneyModality.orderIsoUniversalClosure` and
`InclusionClosureOperator.orderIsoUniversalClosure`. -/
theorem orderIsoUniversalClosure_toModality (c : InclusionClosureOperator ℐ) :
    Subobject.LawvereTierneyModality.orderIsoUniversalClosure ℐ.classifier c.toModality =
      c.toUniversalClosure := by
  refine Subobject.UniversalSubobjectClosure.ext fun D P ↦ ?_
  change ℐ.classifier.predEquiv D ((ℐ.classifier.predEquiv D).symm P ≫ c.toModalityHom) =
    SubsetObj.orderIsoSubobject ℐ D (c.cl D ((SubsetObj.orderIsoSubobject ℐ D).symm P))
  have hχ : (ℐ.classifier.predEquiv D).symm P =
      ℐ.χSubset ((SubsetObj.orderIsoSubobject ℐ D).symm P) := by
    apply (ℐ.classifier.predEquiv D).injective
    rw [Equiv.apply_symm_apply, InclusionStructure.χSubset_def, Subobject.Classifier.predEquiv_χ,
      ← SubsetObj.orderIsoSubobject_apply, OrderIso.apply_symm_apply]
  rw [hχ, ← c.χSubset_cl, ← ℐ.orderIsoSubobject_sigmaSubset, ℐ.sigmaSubset_χSubset]

end ClopToTopAndBijection
end InclusionClosureOperator

/-! ### 2. Nontriviality and Non-Tautology Witnesses on `SubsetSet` -/

namespace SubsetSet

/-- On `SubsetSet.{u}`, `⊥ < ⊤` in `InclusionClosureOperator inclusionStructure.{u}`. -/
theorem bot_lt_top_inclusionClosureOperator :
    (⊥ : InclusionClosureOperator inclusionStructure.{u}) < ⊤ := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have heval := congrArg
    (fun c : InclusionClosureOperator inclusionStructure.{u} ↦
      c.cl inclusionStructure.{u}.classifier.Ω ⊥) h
  exact bot_lt_top_subsetObj_omega.ne heval

/-- `[Nontrivial]` instance on `InclusionClosureOperator SubsetSet.inclusionStructure`. -/
instance instNontrivialInclusionClosureOperator :
    Nontrivial (InclusionClosureOperator inclusionStructure.{u}) :=
  ⟨⟨⊥, ⊤, bot_lt_top_inclusionClosureOperator.ne⟩⟩

/-- `[Nontrivial]` instance on
`Subobject.LawvereTierneyModality SubsetSet.inclusionStructure.classifier`. -/
instance instNontrivialLawvereTierneyModality :
    Nontrivial (Subobject.LawvereTierneyModality inclusionStructure.{u}.classifier) :=
  ⟨⟨⊥, ⊤, fun h ↦ bot_lt_top_inclusionClosureOperator.{u}.ne <|
    (InclusionClosureOperator.orderIsoModality inclusionStructure.{u}).injective <| by
      rw [map_bot, map_top, h]⟩⟩

/-- Non-tautology witness on `SubsetSet`: the constant-`⊥` subset operation sending every subset of
`D` to `⊥` fails `C1` (`le_cl`) on `Ω` because `¬(⊤ ≤ ⊥)` in `SubsetObj ℐ Ω`. -/
theorem exists_subsetOp_not_inclusionClosureOperator :
    ∃ op : ∀ D : SubsetSet.{u},
        SubsetObj inclusionStructure.{u} D → SubsetObj inclusionStructure.{u} D,
      ¬ ∃ c : InclusionClosureOperator inclusionStructure.{u}, c.cl = op := by
  refine ⟨fun _ _ ↦ ⊥, fun ⟨c, hc⟩ ↦ ?_⟩
  have hle := c.le_cl inclusionStructure.{u}.classifier.Ω ⊤
  rw [hc, top_le_iff] at hle
  exact bot_lt_top_subsetObj_omega.ne hle

end SubsetSet

end Papers.arxiv_2107_11301
