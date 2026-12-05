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

public import Papers.arxiv_2107_11301.PresheafInclusions

/-!
# Inclusion Closure Operators (`C1`–`C5`), Topologies-to-Closures, Restrictions, and Dense/Closed

This module formalizes Subsections 2–2.4 of Eduardo Ochs,
*Each closure operator induces a topology and vice-versa ("version for children")*
(`arXiv:2107.11301v1`):

- **Inclusion closure operators (`C1`–`C5`, Sections 2–2.1)**:
  `InclusionClosureOperator` on any category `E` with finite limits and an `InclusionStructure ℐ`,
  equipping each object `D : E` with an operation `cl D : SubsetObj ℐ D → SubsetObj ℐ D` obeying
  inflationarity (`C1`), idempotence (`C2`), monotonicity (`C3`), intersection preservation (`C4`),
  and pullback stability (`C5`), together with preservation of `⊤`, bounded lattice order, and
  `InclusionClosureOperator.orderIsoUniversalClosure`.
- **Lawvere–Tierney topologies induce inclusion closure operators (Section 2.2, Theorem 2.2.1)**:
  `ModalityOps.toInclusionClosure` sending $j : \Omega \to \Omega$ to $d \mapsto \sigma(j \circ
  \chi_d)$
  with direct diagrammatic proofs of `C1`–`C5` (including the deductive derivation of `C3` from
  `C4`).
- **Restriction of a closure operator to a subset (Section 2.3, Theorems 2.3.1 & 2.3.2)**:
  for $C \subseteq D \subseteq E$, the closure $C^D$ of $m : C \hookrightarrow D$ inside $D$
  satisfies $\overline{m} = d^{-1}(\overline{c})$ and $C^D = \overline{C} \cap D$ as equal
  objects of the ambient category (`cl_subset_eq_pullbackSubset`, `cl_subset_obj_eq_interObj`),
  together with a strictly nested `SubsetSet` witness disproving the literal typographical slip
  `dom(m) = C̄ ∩ D`.
- **Dense and closed inclusions (Section 2.4, Theorems 2.4.1 & 2.4.2)**:
  `InclusionClosureOperator.IsDense` and `InclusionClosureOperator.IsClosed`, proof that any
  inclusion which is both dense and closed has equal domain and codomain and equals the identity
  arrow (`eq_of_isDense_of_isClosed`, `inc_eq_id_of_isDense_of_isClosed`), and the dense–closed
  factorization $D \hookrightarrow \overline{D} \hookrightarrow E$ (`isClosed_cl`, `isDense_toCl`).

## Main declarations

- `Papers.arxiv_2107_11301.InclusionClosureOperator`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.orderIsoUniversalClosure`
- `Papers.arxiv_2107_11301.ModalityOps.toInclusionClosure`,
  `Papers.arxiv_2107_11301.ModalityOps.toInclusionClosure_cl_apply`
- `Papers.arxiv_2107_11301.InclusionClosureOperator.cl_subset_eq_pullbackSubset`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.cl_subset_obj_eq_interObj`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.exists_counterexample_thm_2_3_1_literal`
- `Papers.arxiv_2107_11301.InclusionClosureOperator.IsDense`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.IsClosed`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.eq_of_isDense_of_isClosed`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.isClosed_cl`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.isDense_toCl`

## Source correspondence

- `2020clops-and-tops.tex` (`arXiv:2107.11301v1`):
  - Section 2 (`\label{clops}`) & Section 2.1 (`\label{topologies}`):
    `InclusionClosureOperator`, `InclusionClosureOperator.orderIsoUniversalClosure`.
  - Section 2.2 (`\label{top-to-clop}`, Theorem 2.2.1): `ModalityOps.toInclusionClosure`,
    `ModalityOps.toInclusionClosure_cl_apply`.
  - Section 2.3 (Theorems 2.3.1 & 2.3.2): `InclusionClosureOperator.cl_subset_eq_pullbackSubset`,
    `InclusionClosureOperator.cl_subset_obj_eq_interObj`,
    `InclusionClosureOperator.cl_eq_pullbackSubset_liftSubset`,
    `InclusionClosureOperator.exists_counterexample_thm_2_3_1_literal`.
  - Section 2.4 (Theorems 2.4.1 & 2.4.2): `InclusionClosureOperator.IsDense`,
    `InclusionClosureOperator.IsClosed`, `InclusionClosureOperator.eq_of_isDense_of_isClosed`,
    `InclusionClosureOperator.inc_eq_id_of_isDense_of_isClosed`,
    `InclusionClosureOperator.isClosed_cl`, `InclusionClosureOperator.isDense_toCl`.

## Formalization notes

- In Theorem 2.3.1 (ll. 1619–1621 of `arXiv:2107.11301v1`), the text prints `c : C ↪ D` for
  `c : C ↪ E` (drawn accurately in the proof diagram and stated accurately in Theorem 2.3.2)
  and `dom(m) = C̄ ∩ D` for `dom(m̄) = C̄ ∩ D`. Formalized via
  `cl_subset_eq_pullbackSubset` / `cl_subset_obj_eq_interObj`, with counterexample
  `exists_counterexample_thm_2_3_1_literal`.
-/

@[expose] public section

namespace Papers.arxiv_2107_11301

open CategoryTheory Category Limits ConcreteCategory

universe v u

/-! ### 1. Inclusion Closure Operators (`C1`–`C5`) and Universal Closure Comparison -/

/-- A closure operator `clop` on a category `E` with finite limits and an `InclusionStructure ℐ`
assigns to each object `D : E` a subset operation `cl D : SubsetObj ℐ D → SubsetObj ℐ D` obeying
`C1`–`C5`. -/
@[ext]
structure InclusionClosureOperator {E : Type u} [Category.{v} E] [HasFiniteLimits E]
    (ℐ : InclusionStructure E) where
  /-- Component closure operation `Subsets(D) → Subsets(D)` at each object `D : E`. -/
  cl : ∀ (D : E), SubsetObj ℐ D → SubsetObj ℐ D
  /-- **C1** (`d ⊆ d̄`): inflationarity `S ≤ cl D S`. -/
  le_cl : ∀ (D : E) (S : SubsetObj ℐ D), S ≤ cl D S
  /-- **C2** (`d̄ = d̿`): idempotence `cl D (cl D S) = cl D S`. -/
  cl_idem : ∀ (D : E) (S : SubsetObj ℐ D), cl D (cl D S) = cl D S
  /-- **C3** (`c ⊆ d → c̄ ⊆ d̄`): monotonicity of `cl D`. -/
  cl_mono : ∀ (D : E) {S T : SubsetObj ℐ D}, S ≤ T → cl D S ≤ cl D T
  /-- **C4** (`c ∩ d` closure): preservation of intersections `cl D (S ⊓ T) = cl D S ⊓ cl D T`. -/
  cl_inf : ∀ (D : E) (S T : SubsetObj ℐ D), cl D (S ⊓ T) = cl D S ⊓ cl D T
  /-- **C5** (`f⁻¹(d)` closure): stability under pullback `cl B (f⁻¹(S)) = f⁻¹(cl D S)`. -/
  cl_pullback : ∀ {B D : E} (f : B ⟶ D) (S : SubsetObj ℐ D),
    cl B (ℐ.pullbackSubset f S) = ℐ.pullbackSubset f (cl D S)

namespace InclusionClosureOperator
section BasicAPI
variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] {ℐ : InclusionStructure E}

attribute [simp, grind =] cl_idem cl_inf

/-- Action of `c : InclusionClosureOperator ℐ` on `InclusionOver ℐ D` (`Incs(D)`). -/
noncomputable def clInc (c : InclusionClosureOperator ℐ) (D : E) (d : InclusionOver ℐ D) :
    InclusionOver ℐ D :=
  SubsetObj.orderIsoInclusionOver ℐ D (c.cl D ((SubsetObj.orderIsoInclusionOver ℐ D).symm d))

/-- Every inclusion closure operator fixes the top subset `⊤ : SubsetObj ℐ D`. -/
@[simp, grind =]
theorem cl_top (c : InclusionClosureOperator ℐ) (D : E) : c.cl D ⊤ = ⊤ :=
  top_unique (c.le_cl D ⊤)

/-- Pointwise order `c₁ ≤ c₂` on `InclusionClosureOperator ℐ`. -/
instance instPartialOrder : PartialOrder (InclusionClosureOperator ℐ) where
  le c₁ c₂ := ∀ (D : E) (S : SubsetObj ℐ D), c₁.cl D S ≤ c₂.cl D S
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ D S := (h₁ D S).trans (h₂ D S)
  le_antisymm _ _ h₁ h₂ :=
    InclusionClosureOperator.ext <| funext fun D ↦ funext fun S ↦ le_antisymm (h₁ D S) (h₂ D S)

theorem le_def {c₁ c₂ : InclusionClosureOperator ℐ} :
    c₁ ≤ c₂ ↔ ∀ (D : E) (S : SubsetObj ℐ D), c₁.cl D S ≤ c₂.cl D S := Iff.rfl

/-- Bounded order (`⊥ = id`, `⊤ = const ⊤`) on `InclusionClosureOperator ℐ`. -/
instance instBoundedOrder : BoundedOrder (InclusionClosureOperator ℐ) where
  bot :=
    { cl := fun _ S ↦ S
      le_cl := fun _ _ ↦ le_rfl
      cl_idem := fun _ _ ↦ rfl
      cl_mono := fun _ _ _ h ↦ h
      cl_inf := fun _ _ _ ↦ rfl
      cl_pullback := fun _ _ ↦ rfl }
  bot_le c D S := c.le_cl D S
  top :=
    { cl := fun _ _ ↦ ⊤
      le_cl := fun _ _ ↦ le_top
      cl_idem := fun _ _ ↦ rfl
      cl_mono := fun _ _ _ _ ↦ le_rfl
      cl_inf := fun _ _ _ ↦ (inf_idem (⊤ : SubsetObj ℐ _)).symm
      cl_pullback := fun f _ ↦ (ℐ.pullbackSubset_top f).symm }
  le_top _ _ _ := le_top

@[simp, grind =] theorem bot_cl_apply (D : E) (S : SubsetObj ℐ D) :
    (⊥ : InclusionClosureOperator ℐ).cl D S = S := rfl

@[simp, grind =] theorem top_cl_apply (D : E) (S : SubsetObj ℐ D) :
    (⊤ : InclusionClosureOperator ℐ).cl D S = ⊤ := rfl

instance instInhabited : Inhabited (InclusionClosureOperator ℐ) := ⟨⊥⟩

/-- Transport an `InclusionClosureOperator ℐ` to a `Subobject.UniversalSubobjectClosure E` along
`SubsetObj.orderIsoSubobject`. -/
noncomputable def toUniversalClosure (c : InclusionClosureOperator ℐ) :
    Subobject.UniversalSubobjectClosure E where
  cl D :=
    { toFun P := SubsetObj.orderIsoSubobject ℐ D
        (c.cl D ((SubsetObj.orderIsoSubobject ℐ D).symm P))
      monotone' _ _ h := (SubsetObj.orderIsoSubobject ℐ D).monotone <|
        c.cl_mono D ((SubsetObj.orderIsoSubobject ℐ D).symm.monotone h)
      le_closure' P := by
        simpa using (SubsetObj.orderIsoSubobject ℐ D).monotone
          (c.le_cl D ((SubsetObj.orderIsoSubobject ℐ D).symm P))
      idempotent' P := by
        let Q := c.cl D ((SubsetObj.orderIsoSubobject ℐ D).symm P)
        change SubsetObj.orderIsoSubobject ℐ D
          (c.cl D ((SubsetObj.orderIsoSubobject ℐ D).symm (SubsetObj.orderIsoSubobject ℐ D Q))) =
          SubsetObj.orderIsoSubobject ℐ D Q
        rw [OrderIso.symm_apply_apply, c.cl_idem] }
  map_inf {D} P Q := by
    change SubsetObj.orderIsoSubobject ℐ D
      (c.cl D ((SubsetObj.orderIsoSubobject ℐ D).symm (P ⊓ Q))) =
      SubsetObj.orderIsoSubobject ℐ D (c.cl D ((SubsetObj.orderIsoSubobject ℐ D).symm P)) ⊓
      SubsetObj.orderIsoSubobject ℐ D (c.cl D ((SubsetObj.orderIsoSubobject ℐ D).symm Q))
    rw [(SubsetObj.orderIsoSubobject ℐ D).symm.map_inf, c.cl_inf,
      SubsetObj.orderIsoSubobject_inf]
  pullback_cl {B D} f P := by
    change (Subobject.pullback f).obj (SubsetObj.orderIsoSubobject ℐ D
      (c.cl D ((SubsetObj.orderIsoSubobject ℐ D).symm P))) =
      SubsetObj.orderIsoSubobject ℐ B
        (c.cl B ((SubsetObj.orderIsoSubobject ℐ B).symm ((Subobject.pullback f).obj P)))
    have hsymm : (SubsetObj.orderIsoSubobject ℐ B).symm ((Subobject.pullback f).obj P) =
        ℐ.pullbackSubset f ((SubsetObj.orderIsoSubobject ℐ D).symm P) := by
      apply (SubsetObj.orderIsoSubobject ℐ B).injective
      rw [OrderIso.apply_symm_apply, ℐ.orderIsoSubobject_pullbackSubset,
        OrderIso.apply_symm_apply]
    rw [hsymm, c.cl_pullback, ℐ.orderIsoSubobject_pullbackSubset]

/-- Transport a `Subobject.UniversalSubobjectClosure E` to an `InclusionClosureOperator ℐ`. -/
noncomputable def ofUniversalClosure (ℐ : InclusionStructure E)
    (u : Subobject.UniversalSubobjectClosure E) : InclusionClosureOperator ℐ where
  cl D S := (SubsetObj.orderIsoSubobject ℐ D).symm (u.cl D (SubsetObj.orderIsoSubobject ℐ D S))
  le_cl D S := (SubsetObj.orderIsoSubobject ℐ D).le_iff_le.mp <| by
    rw [OrderIso.apply_symm_apply]; exact (u.cl D).le_closure _
  cl_idem D S := by simp
  cl_mono D {_ _} h := (SubsetObj.orderIsoSubobject ℐ D).symm.monotone <|
    (u.cl D).monotone ((SubsetObj.orderIsoSubobject ℐ D).monotone h)
  cl_inf D S T := by
    apply (SubsetObj.orderIsoSubobject ℐ D).injective
    rw [OrderIso.apply_symm_apply, SubsetObj.orderIsoSubobject_inf, u.map_inf,
      SubsetObj.orderIsoSubobject_inf, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
  cl_pullback {B D} f S := by
    apply (SubsetObj.orderIsoSubobject ℐ B).injective
    rw [OrderIso.apply_symm_apply, ℐ.orderIsoSubobject_pullbackSubset, ← u.pullback_cl,
      ℐ.orderIsoSubobject_pullbackSubset, OrderIso.apply_symm_apply]

/-- Order isomorphism `InclusionClosureOperator ℐ ≃o Subobject.UniversalSubobjectClosure E`. -/
noncomputable def orderIsoUniversalClosure (ℐ : InclusionStructure E) :
    InclusionClosureOperator ℐ ≃o Subobject.UniversalSubobjectClosure E where
  toFun := toUniversalClosure
  invFun := ofUniversalClosure ℐ
  left_inv c := InclusionClosureOperator.ext <| funext fun D ↦ funext fun S ↦ by
    change (SubsetObj.orderIsoSubobject ℐ D).symm
      (SubsetObj.orderIsoSubobject ℐ D
        (c.cl D ((SubsetObj.orderIsoSubobject ℐ D).symm (SubsetObj.orderIsoSubobject ℐ D S)))) = _
    rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
  right_inv u := Subobject.UniversalSubobjectClosure.ext fun D P ↦ by
    change SubsetObj.orderIsoSubobject ℐ D
      ((SubsetObj.orderIsoSubobject ℐ D).symm
        (u.cl D (SubsetObj.orderIsoSubobject ℐ D ((SubsetObj.orderIsoSubobject ℐ D).symm P)))) = _
    rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
  map_rel_iff' {c₁ c₂} := by
    refine ⟨fun h D S ↦ ?_, fun h D P ↦ ?_⟩
    · have hP := h D (SubsetObj.orderIsoSubobject ℐ D S)
      let e := SubsetObj.orderIsoSubobject ℐ D
      change e (c₁.cl D (e.symm (e S))) ≤ e (c₂.cl D (e.symm (e S))) at hP
      rw [OrderIso.symm_apply_apply] at hP
      exact e.le_iff_le.mp hP
    · exact (SubsetObj.orderIsoSubobject ℐ D).monotone (h D _)

end BasicAPI
end InclusionClosureOperator

/-! ### 2. Topologies Induce Inclusion Closure Operators (`Theorem 2.2.1`) -/

namespace ModalityOps
section ToInclusionClosure
variable {E : Type u} [Category.{v} E] [HasFiniteLimits E]

/-- **Theorem 2.2.1 (`thm:top-to-clop`)**: every Lawvere–Tierney topology `j` on `ℐ.classifier`
induces an inclusion closure operator `S ↦ σ(χ_S ≫ j.hom)` obeying `C1`–`C5`, with `C3` deduced
directly from `C4` via `S ≤ T ⇒ S = S ⊓ T ⇒ S̄ = S̄ ⊓ T̄ ⇒ S̄ ≤ T̄`. -/
noncomputable def toInclusionClosure (ℐ : InclusionStructure E)
    (j : Subobject.LawvereTierneyModality ℐ.classifier) : InclusionClosureOperator ℐ :=
  let clOp : ∀ D : E, SubsetObj ℐ D → SubsetObj ℐ D :=
    fun _ S ↦ ℐ.sigmaSubset (ℐ.χSubset S ≫ j.hom)
  have hC4 : ∀ (D : E) (S T : SubsetObj ℐ D), clOp D (S ⊓ T) = clOp D S ⊓ clOp D T :=
    fun D S T ↦ by
      apply (ℐ.predEquivSubset D).symm.injective
      rw [InclusionStructure.predEquivSubset_symm_apply,
        InclusionStructure.predEquivSubset_symm_apply, InclusionStructure.χSubset_sigmaSubset,
        InclusionStructure.χSubset_inf, InclusionStructure.χSubset_inf,
        InclusionStructure.χSubset_sigmaSubset, InclusionStructure.χSubset_sigmaSubset, assoc,
        j.prod_lift_conjHom_comp]
  { cl := clOp
    le_cl := fun D S ↦ by
      have hpb := ℐ.isPullback_pullbackInc (ℐ.χSubset S ≫ j.hom) ℐ.truthSubset.isInclusion_inc
      have hw : S.inc ≫ (ℐ.χSubset S ≫ j.hom) =
          ℐ.classifier.χ₀ S.obj ≫ ℐ.truthSubset.inc := by
        rw [ℐ.inc_truthSubset, ← assoc, InclusionStructure.χSubset_def,
          (ℐ.classifier.isPullback S.inc).w, assoc, j.truth_comp]
      let m : S.obj ⟶ (clOp D S).obj := hpb.lift S.inc (ℐ.classifier.χ₀ S.obj) hw
      refine ⟨m, ℐ.isInclusion_of_comp_isInclusion m S.isInclusion_inc
        (clOp D S).isInclusion_inc ?_⟩
      change m ≫ (ℐ.pullbackSubset (ℐ.χSubset S ≫ j.hom) ℐ.truthSubset).inc = S.inc
      rw [InclusionStructure.inc_pullbackSubset]
      exact hpb.lift_fst S.inc (ℐ.classifier.χ₀ S.obj) hw
    cl_idem := fun D S ↦ by
      dsimp only [clOp]
      rw [InclusionStructure.χSubset_sigmaSubset, assoc, j.idem]
    cl_mono := fun D {S T} hST ↦ by
      have hmeet : S = S ⊓ T := (inf_eq_left.mpr hST).symm
      have hcl : clOp D S = clOp D S ⊓ clOp D T := (congrArg (clOp D) hmeet).trans (hC4 D S T)
      exact inf_eq_left.mp hcl.symm
    cl_inf := hC4
    cl_pullback := fun {B D} f S ↦ by
      apply (ℐ.predEquivSubset B).symm.injective
      simp [clOp, assoc] }

@[simp, grind =] theorem toInclusionClosure_cl_apply (ℐ : InclusionStructure E)
    (j : Subobject.LawvereTierneyModality ℐ.classifier) (D : E) (S : SubsetObj ℐ D) :
    (toInclusionClosure ℐ j).cl D S = ℐ.sigmaSubset (ℐ.χSubset S ≫ j.hom) := rfl

end ToInclusionClosure
end ModalityOps

/-! ### 3. Restricting a Closure Operator to a Subset (`Theorems 2.3.1 & 2.3.2`) -/

namespace InclusionClosureOperator
section Restriction
variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] {ℐ : InclusionStructure E}

/-- Embed a subset `M : SubsetObj ℐ D` of a subset `D : SubsetObj ℐ X` as a subset `C ⊆ X` via
`Inc3` (`M.inc ≫ D.inc`). -/
noncomputable def liftSubset {X : E} (D : SubsetObj ℐ X) (M : SubsetObj ℐ D.obj) :
    SubsetObj ℐ X :=
  ⟨M.obj, M.isSubset.trans D.isSubset⟩

@[simp, grind =] theorem liftSubset_obj {X : E} (D : SubsetObj ℐ X) (M : SubsetObj ℐ D.obj) :
    (liftSubset D M).obj = M.obj := rfl

@[simp, grind =] theorem inc_liftSubset {X : E} (D : SubsetObj ℐ X) (M : SubsetObj ℐ D.obj) :
    (liftSubset D M).inc = M.inc ≫ D.inc :=
  (ℐ.eq_inc_of_isInclusion (ℐ.comp_isInclusion M.isInclusion_inc D.isInclusion_inc) _).symm

/-- When `C ≤ D` in `SubsetObj ℐ X`, pulling `C` back along `D.inc` recovers `⟨C.obj, hCD⟩` in
`SubsetObj ℐ D.obj`. -/
theorem pullbackSubset_inc_eq_of_le {X : E} {C D : SubsetObj ℐ X} (hCD : C ≤ D) :
    ℐ.pullbackSubset D.inc C = ⟨C.obj, hCD⟩ := by
  apply (SubsetObj.orderIsoSubobject ℐ D.obj).injective
  rw [ℐ.orderIsoSubobject_pullbackSubset, SubsetObj.orderIsoSubobject_apply,
    SubsetObj.orderIsoSubobject_apply]
  have hpb : IsPullback (C.incOfLE hCD) (𝟙 C.obj) D.inc C.inc :=
    { w := by rw [id_comp, SubsetObj.incOfLE_comp_inc]
      isLimit' := ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ s.snd)
        (fun s ↦ (cancel_mono D.inc).mp <| by rw [assoc, SubsetObj.incOfLE_comp_inc, s.condition])
        (fun _ ↦ comp_id _)
        (fun _ _ _ hm₂ ↦ by simpa using hm₂)⟩ }
  exact Subobject.pullback_obj_mk hpb.flip

/-- **Theorem 2.3.1 & Theorem 2.3.2 (`thm:restr-clop-1`, `thm:restr-clop-2`)**: if `C ⊆ D ⊆ X`,
then the closure of `m : C ↪ D` in `SubsetObj ℐ D.obj` equals the preimage `D.inc⁻¹(c̄)` of the
ambient closure `c.cl X C` along `D : D ↪ X`. -/
theorem cl_subset_eq_pullbackSubset (c : InclusionClosureOperator ℐ) {X : E}
    {C D : SubsetObj ℐ X} (hCD : C ≤ D) :
    c.cl D.obj ⟨C.obj, hCD⟩ = ℐ.pullbackSubset D.inc (c.cl X C) := by
  rw [← pullbackSubset_inc_eq_of_le hCD, c.cl_pullback]

/-- **Theorem 2.3.1 (object equality `C^D = C̄ ∩ D`)**: for `C ⊆ D ⊆ X`, the underlying object of
the closure of `C` inside `D` is strictly equal in `E` to the intersection `(c.cl X C ⊓ D).obj`. -/
theorem cl_subset_obj_eq_interObj (c : InclusionClosureOperator ℐ) {X : E}
    {C D : SubsetObj ℐ X} (hCD : C ≤ D) :
    (c.cl D.obj ⟨C.obj, hCD⟩).obj = (c.cl X C ⊓ D).obj := by
  rw [cl_subset_eq_pullbackSubset c hCD, ℐ.pullbackSubset_inc_obj, SubsetObj.inf_obj,
    SubsetObj.inf_obj]
  exact ℐ.interObj_comm D.isInclusion_inc (c.cl X C).isInclusion_inc

/-- Corollary (`thm:restr-clop-2` on arbitrary `M : SubsetObj ℐ D.obj`): `cl_{D}(M) =
D.inc⁻¹(cl_X(liftSubset D M))`. -/
theorem cl_eq_pullbackSubset_liftSubset (c : InclusionClosureOperator ℐ) {X : E}
    (D : SubsetObj ℐ X) (M : SubsetObj ℐ D.obj) :
    c.cl D.obj M = ℐ.pullbackSubset D.inc (c.cl X (liftSubset D M)) :=
  cl_subset_eq_pullbackSubset c (C := liftSubset D M) (D := D) M.isSubset

end Restriction

/-! #### Theorem 2.3.1 Literal-Statement Counterexample on `SubsetSet` -/

/-- Disproof of the literal typographical equation `dom(m) = C̄ ∩ D` in Theorem 2.3.1
(`arXiv:2107.11301v1`, ll. 1620–1621): in `SubsetSet.{0}` (equipped with all standing axioms
`Inc1`–`Inc7` and closure operator `c = ⊤`), there exist strictly nested subsets `⊥ < D < ⊤` of
the two-element ambient object `Bool` such that `C.obj ≠ (c.cl X C ⊓ D).obj`, while the repaired
identity `(c.cl D.obj ⟨C.obj, hCD⟩).obj = (c.cl X C ⊓ D).obj` holds. -/
theorem exists_counterexample_thm_2_3_1_literal :
    ∃ (X : SubsetSet.{0}) (C D : SubsetObj SubsetSet.inclusionStructure.{0} X) (hCD : C < D)
      (c : InclusionClosureOperator SubsetSet.inclusionStructure.{0}),
      D < ⊤ ∧ C.obj ≠ (c.cl X C ⊓ D).obj ∧
        (c.cl D.obj ⟨C.obj, hCD.le⟩).obj = (c.cl X C ⊓ D).obj := by
  let ambBool : Discrete PUnit.{1} ⥤ Type 0 := (Functor.const _).obj Bool
  let X : SubsetSet.{0} := ⟨ambBool, ⊤⟩
  let subFalse : Subfunctor ambBool :=
    { obj := fun _ ↦ {b : Bool | b = false}
      map := fun _ _ hx ↦ hx }
  let Dobj : SubsetSet.{0} := ⟨ambBool, subFalse⟩
  have hDX : SubsetSet.inclusionStructure.{0}.IsSubset Dobj X :=
    ⟨Subfunctor.homOfLe le_top, rfl, fun _ _ ↦ HEq.rfl⟩
  let D : SubsetObj SubsetSet.inclusionStructure.{0} X := ⟨Dobj, hDX⟩
  let C : SubsetObj SubsetSet.inclusionStructure.{0} X := ⊥
  let c : InclusionClosureOperator SubsetSet.inclusionStructure.{0} := ⊤
  have hC_lt_D : C < D := by
    refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have hobj : C.obj = D.obj := congrArg SubsetObj.obj h
    have hbot : C.obj = SubsetPresheaf.canObj (initial.to X) := rfl
    have hsub : Subfunctor.range (SubsetPresheaf.compAmbient (initial.to X)) = subFalse := by
      have := hbot.symm.trans hobj; injection this
    have hmem : false ∈ (Subfunctor.range (SubsetPresheaf.compAmbient (initial.to X))).obj
        ⟨PUnit.unit⟩ := by
      rw [hsub]; rfl
    obtain ⟨z, _⟩ := hmem
    exact (((SubsetPresheaf.isInitialEmptyObj (Discrete PUnit.{1})).uniqueUpToIso
      initialIsInitial).inv.app ⟨PUnit.unit⟩ z).2
  have hD_lt_top : D < ⊤ := by
    refine lt_of_le_of_ne le_top fun h ↦ ?_
    have hsub : subFalse = ⊤ := by
      have hobj := congrArg SubsetObj.obj h; injection hobj
    have htrue : (true : Bool) ∈ subFalse.obj ⟨PUnit.unit⟩ := by rw [hsub]; trivial
    exact Bool.noConfusion htrue
  have hne : C.obj ≠ (c.cl X C ⊓ D).obj := by
    change C.obj ≠ (⊤ ⊓ D).obj
    rw [top_inf_eq]
    exact fun h ↦ hC_lt_D.ne (SubsetObj.ext h)
  exact ⟨X, C, D, hC_lt_D, c, hD_lt_top, hne, cl_subset_obj_eq_interObj c hC_lt_D.le⟩

/-! ### 4. Dense and Closed Subsets (`Theorems 2.4.1 & 2.4.2`) -/

section DenseAndClosed
variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] {ℐ : InclusionStructure E}

/-- A subset `S : SubsetObj ℐ D` (inclusion `S.inc : S.obj ↪ D`) is *dense* with respect to `c` if
its closure in `D` is `⊤` (`c̄ = id_D`). -/
def IsDense (c : InclusionClosureOperator ℐ) {D : E} (S : SubsetObj ℐ D) : Prop :=
  c.cl D S = ⊤

theorem isDense_def (c : InclusionClosureOperator ℐ) {D : E} (S : SubsetObj ℐ D) :
    c.IsDense S ↔ c.cl D S = ⊤ := Iff.rfl

/-- A subset `S : SubsetObj ℐ D` (inclusion `S.inc : S.obj ↪ D`) is *closed* with respect to `c` if
`c.cl D S = S` (`d̄ = d`). -/
def IsClosed (c : InclusionClosureOperator ℐ) {D : E} (S : SubsetObj ℐ D) : Prop :=
  c.cl D S = S

theorem isClosed_def (c : InclusionClosureOperator ℐ) {D : E} (S : SubsetObj ℐ D) :
    c.IsClosed S ↔ c.cl D S = S := Iff.rfl

/-- **Theorem 2.4.1 (`thm:dense-and-closed-1`, subset form)**: if `S : SubsetObj ℐ B` is both dense
and closed, then `S = ⊤`. -/
theorem eq_top_of_isDense_of_isClosed (c : InclusionClosureOperator ℐ) {B : E}
    {S : SubsetObj ℐ B} (hd : c.IsDense S) (hc : c.IsClosed S) : S = ⊤ :=
  hc.symm.trans hd

/-- **Theorem 2.4.1 (object equality)**: if `S : SubsetObj ℐ B` is both dense and closed, then
`S.obj = B`. -/
theorem eq_of_isDense_of_isClosed (c : InclusionClosureOperator ℐ) {B : E}
    {S : SubsetObj ℐ B} (hd : c.IsDense S) (hc : c.IsClosed S) : S.obj = B :=
  congrArg SubsetObj.obj (c.eq_top_of_isDense_of_isClosed hd hc)

/-- **Theorem 2.4.1 (arrow identity `a = id_B`)**: if `S : SubsetObj ℐ B` is both dense and closed,
its inclusion arrow `S.inc : S.obj ⟶ B` equals `𝟙 B` along `eqToHom`. -/
theorem inc_eq_id_of_isDense_of_isClosed (c : InclusionClosureOperator ℐ) {B : E}
    {S : SubsetObj ℐ B} (hd : c.IsDense S) (hc : c.IsClosed S) :
    S.inc = eqToHom (c.eq_of_isDense_of_isClosed hd hc) ≫ 𝟙 B := by
  have htop := c.eq_top_of_isDense_of_isClosed hd hc
  cases htop
  simp

/-- Mediating subset `D ⊆ D̄` (`toCl c S : SubsetObj ℐ (c.cl X S).obj`) from `C1`. -/
noncomputable def toCl (c : InclusionClosureOperator ℐ) {X : E} (S : SubsetObj ℐ X) :
    SubsetObj ℐ (c.cl X S).obj :=
  ⟨S.obj, c.le_cl X S⟩

@[simp, grind =] theorem toCl_inc_comp (c : InclusionClosureOperator ℐ) {X : E}
    (S : SubsetObj ℐ X) : (c.toCl S).inc ≫ (c.cl X S).inc = S.inc :=
  SubsetObj.incOfLE_comp_inc (c.le_cl X S)

/-- **Theorem 2.4.2 (`thm:dense-and-closed-2`, closed leg)**: for every subset `S : SubsetObj ℐ X`,
its closure `c.cl X S` is closed. -/
theorem isClosed_cl (c : InclusionClosureOperator ℐ) {X : E} (S : SubsetObj ℐ X) :
    c.IsClosed (c.cl X S) :=
  c.cl_idem X S

/-- **Theorem 2.4.2 (`thm:dense-and-closed-2`, dense leg)**: for every subset `S : SubsetObj ℐ X`,
the mediating inclusion `toCl c S : S.obj ↪ (c.cl X S).obj` is dense in `(c.cl X S).obj`. -/
theorem isDense_toCl (c : InclusionClosureOperator ℐ) {X : E} (S : SubsetObj ℐ X) :
    c.IsDense (c.toCl S) := by
  rw [isDense_def, toCl, cl_subset_eq_pullbackSubset c (c.le_cl X S)]
  exact pullbackSubset_inc_eq_of_le le_rfl

end DenseAndClosed
end InclusionClosureOperator

end Papers.arxiv_2107_11301
