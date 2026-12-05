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

public import Mathlib.Order.Nucleus
public import Papers.arxiv_2107_11301.PosetClassifier
public import Papers.arxiv_2107_11301.TopologyBijection

/-!
# Induced Nuclei $(\cdot)^*$ on $H$, Downset Modalities $(\cdot)^S$,
  and $j_u(R) = R^* \cap {\downarrow}u$

This module formalizes Subsections 4.9–4.10 of Eduardo Ochs,
*Each closure operator induces a topology and vice-versa ("version for children")*
(`arXiv:2107.11301v1`):

1. **Nucleus on $H$ and modalities on down-sets ${\downarrow}S$ (Section 4.9, Theorem 4.9.1)**:
   for any closure operator `c : InclusionClosureOperator (posetSubsetPresheafInclusionStructure D)`
   on $\mathbf{Set}^{\mathbf{D}}$, transports `c.cl (posetTerminalSubsetObj D)` to
   `toNucleus c : Nucleus (LowerSet D)` (obeying `M1`–`M3`) and constructs for each
   `S : LowerSet D` the down-set modality `downModality c S : Nucleus (Set.Iic S)` (obeying
   `MD1`–`MD3`).
2. **Restriction relation $R^S = R^* \cap S$ (Section 4.10, Lemma 4.10.1)**:
   proves `(downModality c S R).1 = toNucleus c R.1 ⊓ S` directly as a corollary of Theorem 2.3.1
   (`InclusionClosureOperator.cl_subset_obj_eq_interObj`).
3. **Derivation of $j_u(R) = R^* \cap {\downarrow}u$ (Section 4.10, Theorem 4.10.2(a)–(j))**:
   proves every item `(a)`–`(j)` of Theorem 4.10.2, supplying the complete proof of the source's
   step `(e) → (f)` via `posetChi_preimage_subterminal` on `* ∈ (↓u)(u)` and concluding that
   `c.toModality.hom` acts at `u : D` by `R ↦ toNucleus c R.1 ⊓ LowerSet.Iic u`.

## Main declarations

- `Papers.arxiv_2107_11301.InclusionClosureOperator.toNucleus`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.toNucleus_M1`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.toNucleus_M2`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.toNucleus_M3`
- `Papers.arxiv_2107_11301.InclusionClosureOperator.subsetObjPosetDownsetOrderIsoIic`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.downModality`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.downModality_MD1`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.downModality_MD2`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.downModality_MD3`
- `Papers.arxiv_2107_11301.InclusionClosureOperator.downModality_coe_eq_toNucleus_inf`
- `Papers.arxiv_2107_11301.InclusionClosureOperator.posetChi_subterminal_eq`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.toModality_app_eq_toNucleus_inf`,
  `Papers.arxiv_2107_11301.InclusionClosureOperator.toModality_app_eq`

## Source correspondence

- `2020clops-and-tops.tex` (`arXiv:2107.11301v1`):
  - §4.9 (`\label{SetD-nucleus}`, Theorem 4.9.1 `\label{thm:modality}`, lines 3808–3933):
    `toNucleus`, `downModality`, `toNucleus_M1`–`M3`, `downModality_MD1`–`MD3`.
  - §4.10 (`\label{SetD-nuc-to-j}`, Lemma 4.10.1 `\label{thm:downmodality}` & Theorem 4.10.2
    `\label{thm:nuc-to-j}`, lines 3948–4139): `downModality_coe_eq_toNucleus_inf`,
    `toModality_app_eq_toNucleus_inf` (completing `(e) → (f)` on line 4138).

## Formalization notes

- On line 3863 of `2020clops-and-tops.tex`, the prose refers to `MD1, MD2, and MD4` as a
  typographical slip for `MD1, MD2, and MD3` (listed immediately below on lines 3872–3875 and
  proved in Theorem 4.9.1 on line 3889).
- On line 4138 (`TODO: Write the proof of (e) → (f).`), step `(e) → (f)` is left unproved in the
  source and proved completely in `toModality_app_eq_toNucleus_inf`.
-/

@[expose] public section

namespace Papers.arxiv_2107_11301

open CategoryTheory ConcreteCategory Limits Opposite

universe u

namespace InclusionClosureOperator

section PosetNucleiAndModalities

variable {D : Type u} [Preorder D]

private lemma symm_posetTerminalSubsetOrderIsoLowerSet (S : LowerSet D) :
    (posetTerminalSubsetOrderIsoLowerSet D).symm S = posetDownsetSubset S := by
  apply (posetTerminalSubsetOrderIsoLowerSet D).injective
  rw [OrderIso.apply_symm_apply, posetDownsetSubset_apply_orderIso]

/-- Monotonicity of `posetDownsetSubset : LowerSet D → SubsetObj _ (posetTerminalSubsetObj D)`. -/
theorem posetDownsetSubset_mono {R S : LowerSet D} (hRS : R ≤ S) :
    posetDownsetSubset R ≤ posetDownsetSubset S :=
  ⟨Subfunctor.homOfLe ((subfunctorPosetTerminalOrderIsoLowerSet.{u} D).symm.monotone hRS),
    rfl, fun _ _ ↦ HEq.rfl⟩

/-- Induced nucleus $\nuc : H \to H$ (`toNucleus c : Nucleus (LowerSet D)`) associated to a
closure operator `c` on $\mathbf{Set}^{\mathbf{D}}$, sending `S` to
$\mathsf{dom}(\overline{\inc(S, 1)})$ (§4.9, Theorem 4.9.1). -/
noncomputable def toNucleus
    (c : InclusionClosureOperator (posetSubsetPresheafInclusionStructure D)) :
    Nucleus (LowerSet D) where
  toFun S :=
    posetTerminalSubsetOrderIsoLowerSet D
      (c.cl (posetTerminalSubsetObj D) (posetDownsetSubset S))
  map_inf' S T := by
    have hinf : posetDownsetSubset (S ⊓ T) = posetDownsetSubset S ⊓ posetDownsetSubset T := by
      rw [← symm_posetTerminalSubsetOrderIsoLowerSet,
        ← symm_posetTerminalSubsetOrderIsoLowerSet,
        ← symm_posetTerminalSubsetOrderIsoLowerSet]
      exact map_inf (posetTerminalSubsetOrderIsoLowerSet D).symm S T
    rw [hinf, c.cl_inf, map_inf]
  idempotent' S := by
    rw [← symm_posetTerminalSubsetOrderIsoLowerSet, OrderIso.symm_apply_apply, c.cl_idem]
  le_apply' S := by
    calc S = posetTerminalSubsetOrderIsoLowerSet D (posetDownsetSubset S) :=
          (posetDownsetSubset_apply_orderIso S).symm
      _ ≤ posetTerminalSubsetOrderIsoLowerSet D
            (c.cl (posetTerminalSubsetObj D) (posetDownsetSubset S)) :=
          (posetTerminalSubsetOrderIsoLowerSet D).monotone
            (c.le_cl (posetTerminalSubsetObj D) (posetDownsetSubset S))

theorem toNucleus_apply
    (c : InclusionClosureOperator (posetSubsetPresheafInclusionStructure D)) (S : LowerSet D) :
    c.toNucleus S =
      posetTerminalSubsetOrderIsoLowerSet D
        (c.cl (posetTerminalSubsetObj D) (posetDownsetSubset S)) := rfl

/-- **Theorem 4.9.1 (M1)**: $S \subseteq S^*$ for `toNucleus c`. -/
theorem toNucleus_M1
    (c : InclusionClosureOperator (posetSubsetPresheafInclusionStructure D)) (S : LowerSet D) :
    S ≤ c.toNucleus S := c.toNucleus.le_apply

/-- **Theorem 4.9.1 (M2)**: $S^{**} = S^*$ for `toNucleus c`. -/
theorem toNucleus_M2
    (c : InclusionClosureOperator (posetSubsetPresheafInclusionStructure D)) (S : LowerSet D) :
    c.toNucleus (c.toNucleus S) = c.toNucleus S := c.toNucleus.idempotent S

/-- **Theorem 4.9.1 (M3)**: $(R \cap S)^* = R^* \cap S^*$ for `toNucleus c`. -/
theorem toNucleus_M3
    (c : InclusionClosureOperator (posetSubsetPresheafInclusionStructure D)) (R S : LowerSet D) :
    c.toNucleus (R ⊓ S) = c.toNucleus R ⊓ c.toNucleus S := c.toNucleus.map_inf

/-- Order isomorphism identifying `SubsetObj _ (posetDownsetSubset S).obj` with the principal
down-set `Set.Iic S` in `LowerSet D`. -/
noncomputable def subsetObjPosetDownsetOrderIsoIic (S : LowerSet D) :
    SubsetObj (posetSubsetPresheafInclusionStructure D) (posetDownsetSubset S).obj ≃o
      Set.Iic S where
  toFun M :=
    ⟨posetTerminalSubsetOrderIsoLowerSet D (liftSubset (posetDownsetSubset S) M),
      Set.mem_Iic.mpr <| by
        calc posetTerminalSubsetOrderIsoLowerSet D (liftSubset (posetDownsetSubset S) M)
          _ ≤ posetTerminalSubsetOrderIsoLowerSet D (posetDownsetSubset S) :=
              (posetTerminalSubsetOrderIsoLowerSet D).monotone M.isSubset
          _ = S := posetDownsetSubset_apply_orderIso S⟩
  invFun R := ⟨(posetDownsetSubset R.1).obj, posetDownsetSubset_mono R.2⟩
  left_inv M := by
    apply SubsetObj.ext
    dsimp
    have heq := (posetTerminalSubsetOrderIsoLowerSet D).symm_apply_apply
      (liftSubset (posetDownsetSubset S) M)
    rw [symm_posetTerminalSubsetOrderIsoLowerSet] at heq
    exact (congrArg SubsetObj.obj heq).trans (liftSubset_obj (posetDownsetSubset S) M)
  right_inv R := Subtype.ext (posetDownsetSubset_apply_orderIso R.1)
  map_rel_iff' {M N} := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · change posetTerminalSubsetOrderIsoLowerSet D (liftSubset (posetDownsetSubset S) M) ≤
        posetTerminalSubsetOrderIsoLowerSet D (liftSubset (posetDownsetSubset S) N) at h
      exact (posetTerminalSubsetOrderIsoLowerSet D).le_iff_le.mp h
    · change posetTerminalSubsetOrderIsoLowerSet D (liftSubset (posetDownsetSubset S) M) ≤
        posetTerminalSubsetOrderIsoLowerSet D (liftSubset (posetDownsetSubset S) N)
      exact (posetTerminalSubsetOrderIsoLowerSet D).monotone h

@[simp]
theorem coe_subsetObjPosetDownsetOrderIsoIic_apply (S : LowerSet D)
    (M : SubsetObj (posetSubsetPresheafInclusionStructure D) (posetDownsetSubset S).obj) :
    (subsetObjPosetDownsetOrderIsoIic S M).1 =
      posetTerminalSubsetOrderIsoLowerSet D (liftSubset (posetDownsetSubset S) M) := rfl

@[simp]
theorem subsetObjPosetDownsetOrderIsoIic_symm_obj (S : LowerSet D) (R : Set.Iic S) :
    ((subsetObjPosetDownsetOrderIsoIic S).symm R).obj = (posetDownsetSubset R.1).obj := rfl

/-- Down-set modality $\nus : {\downarrow}S \to {\downarrow}S$ (`downModality c S :
Nucleus (Set.Iic S)`) sending $R \subseteq S$ to $\mathsf{dom}(\overline{\inc(R, S)})$ (§4.9,
Theorem 4.9.1). -/
noncomputable def downModality
    (c : InclusionClosureOperator (posetSubsetPresheafInclusionStructure D)) (S : LowerSet D) :
    Nucleus (Set.Iic S) where
  toFun R :=
    subsetObjPosetDownsetOrderIsoIic S
      (c.cl (posetDownsetSubset S).obj ((subsetObjPosetDownsetOrderIsoIic S).symm R))
  map_inf' Q R := by
    rw [map_inf, c.cl_inf, map_inf]
  idempotent' R := by
    rw [OrderIso.symm_apply_apply, c.cl_idem]
  le_apply' R := by
    calc R = subsetObjPosetDownsetOrderIsoIic S
            ((subsetObjPosetDownsetOrderIsoIic S).symm R) :=
          ((subsetObjPosetDownsetOrderIsoIic S).apply_symm_apply R).symm
      _ ≤ subsetObjPosetDownsetOrderIsoIic S
            (c.cl (posetDownsetSubset S).obj ((subsetObjPosetDownsetOrderIsoIic S).symm R)) :=
          (subsetObjPosetDownsetOrderIsoIic S).monotone
            (c.le_cl (posetDownsetSubset S).obj _)

theorem downModality_apply
    (c : InclusionClosureOperator (posetSubsetPresheafInclusionStructure D)) (S : LowerSet D)
    (R : Set.Iic S) :
    c.downModality S R =
      subsetObjPosetDownsetOrderIsoIic S
        (c.cl (posetDownsetSubset S).obj ((subsetObjPosetDownsetOrderIsoIic S).symm R)) := rfl

/-- **Theorem 4.9.1 (MD1)**: $R \subseteq R^S$ for `downModality c S`. -/
theorem downModality_MD1
    (c : InclusionClosureOperator (posetSubsetPresheafInclusionStructure D)) (S : LowerSet D)
    (R : Set.Iic S) : R ≤ c.downModality S R := (c.downModality S).le_apply

/-- **Theorem 4.9.1 (MD2)**: $R^{SS} = R^S$ for `downModality c S`. -/
theorem downModality_MD2
    (c : InclusionClosureOperator (posetSubsetPresheafInclusionStructure D)) (S : LowerSet D)
    (R : Set.Iic S) :
    c.downModality S (c.downModality S R) = c.downModality S R :=
  (c.downModality S).idempotent R

/-- **Theorem 4.9.1 (MD3)**: $(Q \cap R)^S = Q^S \cap R^S$ for `downModality c S`. -/
theorem downModality_MD3
    (c : InclusionClosureOperator (posetSubsetPresheafInclusionStructure D)) (S : LowerSet D)
    (Q R : Set.Iic S) :
    c.downModality S (Q ⊓ R) = c.downModality S Q ⊓ c.downModality S R :=
  (c.downModality S).map_inf

/-! ### 2. Restriction Identity $R^S = R^* \cap S$ (Lemma 4.10.1) -/

/-- **Lemma 4.10.1 (`thm:downmodality`)**: for every `S : LowerSet D` and `R : Set.Iic S`, the
down-set modality `c.downModality S` agrees with `c.toNucleus` intersected with `S`:
$R^S = R^* \cap S$, proved as a direct corollary of Theorem 2.3.1
(`cl_subset_obj_eq_interObj`). -/
theorem downModality_coe_eq_toNucleus_inf
    (c : InclusionClosureOperator (posetSubsetPresheafInclusionStructure D))
    (S : LowerSet D) (R : Set.Iic S) :
    (c.downModality S R).1 = c.toNucleus R.1 ⊓ S := by
  have hRS : posetDownsetSubset R.1 ≤ posetDownsetSubset S := posetDownsetSubset_mono R.2
  have hobj :
      (c.cl (posetDownsetSubset S).obj
        ((subsetObjPosetDownsetOrderIsoIic S).symm R)).obj =
      (c.cl (posetTerminalSubsetObj D) (posetDownsetSubset R.1) ⊓ posetDownsetSubset S).obj := by
    have hsymm : ((subsetObjPosetDownsetOrderIsoIic S).symm R :
        SubsetObj (posetSubsetPresheafInclusionStructure D) (posetDownsetSubset S).obj) =
        ⟨(posetDownsetSubset R.1).obj, hRS⟩ := SubsetObj.ext rfl
    rw [hsymm]
    exact c.cl_subset_obj_eq_interObj hRS
  have hsub :
      liftSubset (posetDownsetSubset S)
        (c.cl (posetDownsetSubset S).obj ((subsetObjPosetDownsetOrderIsoIic S).symm R)) =
      c.cl (posetTerminalSubsetObj D) (posetDownsetSubset R.1) ⊓ posetDownsetSubset S :=
    SubsetObj.ext hobj
  rw [downModality_apply, coe_subsetObjPosetDownsetOrderIsoIic_apply, hsub, map_inf,
    toNucleus_apply, posetDownsetSubset_apply_orderIso]

/-- Bundled equality `c.downModality S R = ⟨c.toNucleus R.1 ⊓ S, inf_le_right⟩` in `Set.Iic S`. -/
theorem downModality_eq
    (c : InclusionClosureOperator (posetSubsetPresheafInclusionStructure D)) (S : LowerSet D)
    (R : Set.Iic S) :
    c.downModality S R = ⟨c.toNucleus R.1 ⊓ S, Set.mem_Iic.mpr inf_le_right⟩ :=
  Subtype.ext (c.downModality_coe_eq_toNucleus_inf S R)

/-! ### 3. Induced Topology Formula $j_u(R) = R^* \cap {\downarrow}u$ (Theorem 4.10.2) -/

private lemma range_subterminal_inc {R S : LowerSet D} (hRS : R ≤ S) :
    Subfunctor.range
      ((((subsetObjPosetDownsetOrderIsoIic S).symm
        ⟨R, Set.mem_Iic.mpr hRS⟩).inc :
          (posetDownsetSubset R).obj.toFunctor ⟶ (posetDownsetSubset S).obj.toFunctor)) =
      ((subfunctorPosetTerminalOrderIsoLowerSet D).symm R).preimage
        (posetDownsetSubset S).obj.subfunctor.ι := by
  have hi : SubsetPresheaf.isInclusion
      (((subsetObjPosetDownsetOrderIsoIic S).symm
        ⟨R, Set.mem_Iic.mpr hRS⟩).inc) :=
    ((subsetObjPosetDownsetOrderIsoIic S).symm ⟨R, Set.mem_Iic.mpr hRS⟩).isInclusion_inc
  have himg := (SubsetPresheaf.isInclusion_mk_iff _).mp hi
  ext U ⟨x, hxS⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, ha⟩, haeq⟩
    have hval : (((subsetObjPosetDownsetOrderIsoIic S).symm
        ⟨R, Set.mem_Iic.mpr hRS⟩).inc.app U ⟨a, ha⟩).1 = a := himg U ⟨a, ha⟩
    have hax : a = x := hval.symm.trans (congrArg Subtype.val haeq)
    subst hax; exact ha
  · intro hxR
    refine ⟨⟨x, hxR⟩, Subtype.ext ?_⟩
    exact himg U ⟨x, hxR⟩

/-- **Theorem 4.10.2(a)**: for `R ≤ LowerSet.Iic u`, evaluating the characteristic map of the
inclusion `R ↪ ↓u` at the canonical element `* ∈ (↓u)(u)` yields `R`. -/
theorem posetChi_subterminal_eq (u : D) {R : LowerSet D} (hRu : R ≤ LowerSet.Iic u) :
    (((posetSubsetPresheafInclusionStructure D).χSubset
      ((subsetObjPosetDownsetOrderIsoIic (LowerSet.Iic u)).symm
        ⟨R, Set.mem_Iic.mpr hRu⟩)).app (OrderDual.toDual u)
      ⟨PUnit.unit, LowerSet.mem_Iic_iff.mpr le_rfl⟩).1 =
      ⟨R, Set.mem_Iic.mpr hRu⟩ := by
  let S := LowerSet.Iic u
  let Rsub := (subsetObjPosetDownsetOrderIsoIic S).symm ⟨R, Set.mem_Iic.mpr hRu⟩
  change (((posetSubsetPresheafClassifier D).χ Rsub.inc).app (OrderDual.toDual u)
    ⟨PUnit.unit, LowerSet.mem_Iic_iff.mpr le_rfl⟩).1 = ⟨R, Set.mem_Iic.mpr hRu⟩
  apply Subtype.ext
  rw [posetSubsetPresheafClassifier_χ_app, range_subterminal_inc hRu]
  have hS : subfunctorPosetTerminalOrderIsoLowerSet.{u} D
      ((subfunctorPosetTerminalOrderIsoLowerSet.{u} D).symm S) = S :=
    (subfunctorPosetTerminalOrderIsoLowerSet.{u} D).apply_symm_apply S
  exact (posetChi_preimage_subterminal (D := D)
    ((subfunctorPosetTerminalOrderIsoLowerSet.{u} D).symm.monotone hRu) hS
    ⟨PUnit.unit, LowerSet.mem_Iic_iff.mpr le_rfl⟩).trans
    ((subfunctorPosetTerminalOrderIsoLowerSet.{u} D).apply_symm_apply R)

/-- **Theorem 4.10.2(b)**: evaluating `χ_g` for `g : R^{↓u} ↪ ↓u` at `* ∈ (↓u)(u)` returns
`c.downModality (LowerSet.Iic u) R` ($R^{{\downarrow}u}$). -/
theorem posetChi_downModality_subterminal_eq
    (c : InclusionClosureOperator (posetSubsetPresheafInclusionStructure D)) (u : D)
    {R : LowerSet D} (hRu : R ≤ LowerSet.Iic u) :
    (((posetSubsetPresheafInclusionStructure D).χSubset
      ((subsetObjPosetDownsetOrderIsoIic (LowerSet.Iic u)).symm
        (c.downModality (LowerSet.Iic u) ⟨R, Set.mem_Iic.mpr hRu⟩))).app (OrderDual.toDual u)
      ⟨PUnit.unit, LowerSet.mem_Iic_iff.mpr le_rfl⟩).1 =
      c.downModality (LowerSet.Iic u) ⟨R, Set.mem_Iic.mpr hRu⟩ :=
  posetChi_subterminal_eq u (c.downModality (LowerSet.Iic u) ⟨R, Set.mem_Iic.mpr hRu⟩).2

/-- **Theorem 4.10.2(c)**: evaluating `χ_{cl(h)}` for `h : R ↪ ↓u` at `* ∈ (↓u)(u)` returns
`c.downModality (LowerSet.Iic u) R` ($R^{{\downarrow}u}$). -/
theorem posetChi_cl_subterminal_eq
    (c : InclusionClosureOperator (posetSubsetPresheafInclusionStructure D)) (u : D)
    {R : LowerSet D} (hRu : R ≤ LowerSet.Iic u) :
    (((posetSubsetPresheafInclusionStructure D).χSubset
      (c.cl (posetDownsetSubset (LowerSet.Iic u)).obj
        ((subsetObjPosetDownsetOrderIsoIic (LowerSet.Iic u)).symm
          ⟨R, Set.mem_Iic.mpr hRu⟩))).app (OrderDual.toDual u)
      ⟨PUnit.unit, LowerSet.mem_Iic_iff.mpr le_rfl⟩).1 =
      c.downModality (LowerSet.Iic u) ⟨R, Set.mem_Iic.mpr hRu⟩ := by
  let R' := c.downModality (LowerSet.Iic u) ⟨R, Set.mem_Iic.mpr hRu⟩
  have hM : c.cl (posetDownsetSubset (LowerSet.Iic u)).obj
      ((subsetObjPosetDownsetOrderIsoIic (LowerSet.Iic u)).symm ⟨R, Set.mem_Iic.mpr hRu⟩) =
      (subsetObjPosetDownsetOrderIsoIic (LowerSet.Iic u)).symm R' :=
    ((subsetObjPosetDownsetOrderIsoIic (LowerSet.Iic u)).symm_apply_apply _).symm
  rw [hM]
  exact posetChi_subterminal_eq u R'.2

/-- **Theorem 4.10.2(d)**: `(j ∘ χ_h)(* ∈ (↓u)(u)) = R^{↓u}`. -/
theorem toModality_comp_χSubset_subterminal_eq
    (c : InclusionClosureOperator (posetSubsetPresheafInclusionStructure D))
    (u : D) {R : LowerSet D} (hRu : R ≤ LowerSet.Iic u) :
    (((posetSubsetPresheafInclusionStructure D).χSubset
      ((subsetObjPosetDownsetOrderIsoIic (LowerSet.Iic u)).symm
        ⟨R, Set.mem_Iic.mpr hRu⟩) ≫ c.toModality.hom).app (OrderDual.toDual u)
      ⟨PUnit.unit, LowerSet.mem_Iic_iff.mpr le_rfl⟩).1 =
      c.downModality (LowerSet.Iic u) ⟨R, Set.mem_Iic.mpr hRu⟩ := by
  rw [c.toModality_hom, ← c.χSubset_cl]
  exact posetChi_cl_subterminal_eq c u hRu

/-- **Theorem 4.10.2(e)**: `(j ∘ χ_h)(* ∈ (↓u)(u)) = R^* ∩ ↓u`. -/
theorem toModality_comp_χSubset_subterminal_eq_toNucleus_inf
    (c : InclusionClosureOperator (posetSubsetPresheafInclusionStructure D)) (u : D)
    {R : LowerSet D} (hRu : R ≤ LowerSet.Iic u) :
    (((posetSubsetPresheafInclusionStructure D).χSubset
      ((subsetObjPosetDownsetOrderIsoIic (LowerSet.Iic u)).symm
        ⟨R, Set.mem_Iic.mpr hRu⟩) ≫ c.toModality.hom).app (OrderDual.toDual u)
      ⟨PUnit.unit, LowerSet.mem_Iic_iff.mpr le_rfl⟩).1 =
      ⟨c.toNucleus R ⊓ LowerSet.Iic u, Set.mem_Iic.mpr inf_le_right⟩ := by
  rw [toModality_comp_χSubset_subterminal_eq c u hRu]
  exact downModality_eq c (LowerSet.Iic u) ⟨R, Set.mem_Iic.mpr hRu⟩

/-- **Theorem 4.10.2(f)–(i)** (`thm:nuc-to-j`, completing step `(e) → (f)`): for every `u : D` and
every sieve `R : Set.Iic (LowerSet.Iic u)`, the component `c.toModality.hom` at `u` evaluates by
$j_u(R) = R^* \cap {\downarrow}u$. -/
theorem toModality_app_eq_toNucleus_inf
    (c : InclusionClosureOperator (posetSubsetPresheafInclusionStructure D))
    (u : D) (R : Set.Iic (LowerSet.Iic u)) :
    ((c.toModality.hom.app (OrderDual.toDual u)) ⟨R, trivial⟩).1 =
      ⟨c.toNucleus R.1 ⊓ LowerSet.Iic u, Set.mem_Iic.mpr inf_le_right⟩ := by
  have ha := posetChi_subterminal_eq u R.2
  have hR : ((posetSubsetPresheafInclusionStructure D).χSubset
      ((subsetObjPosetDownsetOrderIsoIic (LowerSet.Iic u)).symm R)).app (OrderDual.toDual u)
      ⟨PUnit.unit, LowerSet.mem_Iic_iff.mpr le_rfl⟩ = ⟨R, trivial⟩ :=
    Subtype.ext ha
  rw [← hR]
  exact toModality_comp_χSubset_subterminal_eq_toNucleus_inf c u R.2

/-- **Theorem 4.10.2(j)**: explicit natural-transformation formula
$j = \lambda u \in \mathbf{D}. \lambda R \in \Omega(u). (R^* \wedge {\downarrow}u)$ for
`c.toModality.hom : posetOmegaObj D ⟶ posetOmegaObj D`. -/
theorem toModality_app_eq
    (c : InclusionClosureOperator (posetSubsetPresheafInclusionStructure D))
    (U : Dᵒᵈ) (R : (posetOmegaObj D).toFunctor.obj U) :
    c.toModality.hom.app U R =
      ⟨⟨c.toNucleus R.1.1 ⊓ LowerSet.Iic (OrderDual.ofDual U),
          Set.mem_Iic.mpr inf_le_right⟩, trivial⟩ :=
  Subtype.ext (c.toModality_app_eq_toNucleus_inf (OrderDual.ofDual U) R.1)

end PosetNucleiAndModalities

end InclusionClosureOperator

end Papers.arxiv_2107_11301
