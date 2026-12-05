module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batya Kenig, "Approximate Implication with
   d-Separation", arXiv:2105.14463 (v1), https://arxiv.org/abs/2105.14463. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14463.Basic
public import PaperLib.InformationTheory.Entropy.PositivePolymatroid

/-!
# Properties of Exact Implication

Section 5 (`\section{Properties of Exact Implication}`) of Batya Kenig, *"Approximate Implication
with d-Separation"* (`arXiv:2105.14463v1`), covering exact implication in positive polymatroids
`deltaSet` and general polymatroids `gammaSet`, atom-set inclusion, exclusion of disjoint
antecedents, chain-rule subset monotonicity, variable reduction, the parity distribution, and the
repaired covering property of exact implication.

## Main declarations

- `Papers.arxiv_2105_14463.deltaSet`, `Papers.arxiv_2105_14463.gammaSet`,
  `Papers.arxiv_2105_14463.deltaSet_subset_gammaSet`: sets `Δ_n` and `Γ_n` of positive
  polymatroids and polymatroid rank functions.
- `Papers.arxiv_2105_14463.eval_polymatroidOfAtoms`,
  `Papers.arxiv_2105_14463.ciSetEval_polymatroidOfAtoms_ge`,
  `Papers.arxiv_2105_14463.eval_le_ciSetEval_of_atomSet_subset`: Yeung $I$-measure evaluation
  bridges for `CITriple.eval` and `ciSetEval`.
- `Papers.arxiv_2105_14463.modelsEI_deltaSet_iff_atomSet_subset`: characterization of exact
  implication over `deltaSet` by atom-set inclusion (`m(τ) ⊆ m(S)`).
- `Papers.arxiv_2105_14463.atomSet_subset_of_modelsEI_gammaSet`: atom-set inclusion necessity for
  exact implication over `gammaSet`.
- `Papers.arxiv_2105_14463.modelsEI_deltaSet_erase_of_disjoint`: removing an antecedent disjoint
  from the consequent preserves exact implication over `deltaSet`.
- `Papers.arxiv_2105_14463.eval_le_of_subset`: chain-rule monotonicity `τ.eval h ≤ σ.eval h`
  under `τ.lhs ⊆ σ.lhs`, `τ.rhs ⊆ σ.rhs`, `σ.cond ⊆ τ.cond`, and `τ.cond ⊆ σ.vars`.
- `Papers.arxiv_2105_14463.CITriple.map`, `Papers.arxiv_2105_14463.CITriple.restrictSubtype`,
  `Papers.arxiv_2105_14463.modelsEI_gammaSet_subtype_iff`,
  `Papers.arxiv_2105_14463.modelsEI_deltaSet_subtype_iff`,
  `Papers.arxiv_2105_14463.modelsEI_gammaSet_restrict_iff`,
  `Papers.arxiv_2105_14463.modelsEI_deltaSet_restrict_iff`: equivalence of exact implication
  under restricting to a variable subset (or erasing an unused variable).
- `Papers.arxiv_2105_14463.parityPMF`, `Papers.arxiv_2105_14463.parityMeasure`,
  `Papers.arxiv_2105_14463.subsetEntropyReal_parityMeasure`,
  `Papers.arxiv_2105_14463.implicationCovers`: parity distribution on `I → Bool` and the repaired
  covering lemma for exact implication over `gammaSet`.

## Source correspondence

In `mainNoFDs.tex` (`arXiv:2105.14463v1`, Section 5,
``):
- Section 5.1 (``):
  - `` (Lemma 5.1): `modelsEI_deltaSet_iff_atomSet_subset`
  - `` (Corollary 5.2): `atomSet_subset_of_modelsEI_gammaSet`
  - `` (Lemma 5.3): `modelsEI_deltaSet_erase_of_disjoint`
- Section 5.2 (``):
  - `` (Lemma 5.4): `eval_le_of_subset`
  - `` (Lemma 5.5): `modelsEI_gammaSet_subtype_iff`,
    `modelsEI_deltaSet_subtype_iff`, `modelsEI_gammaSet_restrict_iff`,
    `modelsEI_deltaSet_restrict_iff`, `modelsEI_gammaSet_erase_iff`,
    `modelsEI_deltaSet_erase_iff`
  - `` (Lemma 5.6): `parityPMF`, `parityMeasure`,
    `subsetEntropyReal_parityMeasure`, `implicationCovers`

## Formalization notes

In `arXiv:2105.14463v1`, `` omits the nontriviality hypotheses
`¬ τ.lhs ⊆ τ.cond`, `¬ τ.rhs ⊆ τ.cond` and the antecedent disjointness hypothesis
`∀ σ ∈ S, Disjoint (σ.lhs \ σ.cond) (σ.rhs \ σ.cond)`, both of which are required for the parity
distribution argument. See `Papers/arxiv_2105_14463/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2105_14463

section CanonicalSets

/-- The set `Δ_n` of positive polymatroids on `Finset I` (vanishing on `∅` with nonnegative
Yeung $I$-measure). -/
@[expose] def deltaSet (I : Type*) [Fintype I] [DecidableEq I] : Set (Finset I → ℝ) :=
  {h | IsPositivePolymatroid h}

/-- Definitional unfolding of `deltaSet`. -/
lemma deltaSet_def (I : Type*) [Fintype I] [DecidableEq I] :
    deltaSet I = {h | IsPositivePolymatroid h} := rfl

/-- Membership characterization for `deltaSet`. -/
@[simp, grind =] lemma mem_deltaSet_iff {I : Type*} [Fintype I] [DecidableEq I]
    {h : Finset I → ℝ} : h ∈ deltaSet I ↔ IsPositivePolymatroid h := Iff.rfl

/-- The set `Γ_n` of polymatroid rank functions on `Finset I`. -/
@[expose] def gammaSet (I : Type*) [DecidableEq I] : Set (Finset I → ℝ) :=
  {h | IsPolymatroidRank h}

/-- Definitional unfolding of `gammaSet`. -/
lemma gammaSet_def (I : Type*) [DecidableEq I] :
    gammaSet I = {h | IsPolymatroidRank h} := rfl

/-- Membership characterization for `gammaSet`. -/
@[simp, grind =] lemma mem_gammaSet_iff {I : Type*} [DecidableEq I] {h : Finset I → ℝ} :
    h ∈ gammaSet I ↔ IsPolymatroidRank h := Iff.rfl

/-- Every positive polymatroid is a polymatroid rank function (`Δ_n ⊆ Γ_n`). -/
theorem deltaSet_subset_gammaSet (I : Type*) [Fintype I] [DecidableEq I] :
    deltaSet I ⊆ gammaSet I :=
  fun _ hh ↦ hh.isPolymatroidRank

/-- Evaluation of a triple `σ` on `polymatroidOfAtoms w` equals the sum of weights `w S` over
`σ.atomSet`. -/
theorem eval_polymatroidOfAtoms {I : Type*} [Fintype I] [DecidableEq I]
    (w : Finset I → ℝ) (σ : CITriple I) :
    σ.eval (polymatroidOfAtoms w) = ∑ S ∈ σ.atomSet, w S := by
  rw [CITriple.eval_def, CITriple.atomSet_def, condMutualInfo_polymatroidOfAtoms]

/-- Subadditivity of nonnegative atom-weight sums over `ciSetAtomSet T`. -/
theorem sum_ciSetAtomSet_le {I : Type*} [Fintype I] [DecidableEq I]
    {w : Finset I → ℝ} (hw : ∀ S : Finset I, S.Nonempty → 0 ≤ w S) (T : Finset (CITriple I)) :
    ∑ S ∈ ciSetAtomSet T, w S ≤ ciSetEval (polymatroidOfAtoms w) T := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert σ T hσ ih =>
    rw [ciSetAtomSet_insert, ciSetEval_insert _ hσ, eval_polymatroidOfAtoms]
    have h1 : ∑ S ∈ σ.atomSet ∪ ciSetAtomSet T, w S ≤
        ∑ S ∈ σ.atomSet, w S + ∑ S ∈ ciSetAtomSet T, w S := by
      rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
      exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        fun S hS _ ↦ hw S (nonempty_of_mem_ciSetAtomSet hS))
    exact h1.trans (add_le_add le_rfl ih)

/-- If `w` is nonnegative on nonempty subsets and `τ.atomSet ⊆ ciSetAtomSet S`, then
`τ.eval (polymatroidOfAtoms w) ≤ ciSetEval (polymatroidOfAtoms w) S`. -/
theorem ciSetEval_polymatroidOfAtoms_ge {I : Type*} [Fintype I] [DecidableEq I]
    {w : Finset I → ℝ} (hw : ∀ S : Finset I, S.Nonempty → 0 ≤ w S) {S : Finset (CITriple I)}
    {τ : CITriple I} (hsub : τ.atomSet ⊆ ciSetAtomSet S) :
    τ.eval (polymatroidOfAtoms w) ≤ ciSetEval (polymatroidOfAtoms w) S := by
  rw [eval_polymatroidOfAtoms]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ ↦
    hw a (nonempty_of_mem_ciSetAtomSet ha)).trans (sum_ciSetAtomSet_le hw S)

/-- For a nonnegative atom-weight function `w`, `ciSetEval (polymatroidOfAtoms w) T = 0` iff `w`
vanishes on every atom in `ciSetAtomSet T`. -/
theorem ciSetEval_polymatroidOfAtoms_eq_zero_iff {I : Type*} [Fintype I] [DecidableEq I]
    {w : Finset I → ℝ} (hw : ∀ S : Finset I, S.Nonempty → 0 ≤ w S) (T : Finset (CITriple I)) :
    ciSetEval (polymatroidOfAtoms w) T = 0 ↔ ∀ S ∈ ciSetAtomSet T, w S = 0 := by
  refine ⟨fun hT0 S hS ↦ ?_, fun hzero ↦ ?_⟩
  · have hle : ∑ a ∈ ciSetAtomSet T, w a ≤ 0 := (sum_ciSetAtomSet_le hw T).trans_eq hT0
    have hnn : 0 ≤ ∑ a ∈ ciSetAtomSet T, w a :=
      Finset.sum_nonneg fun a ha ↦ hw a (nonempty_of_mem_ciSetAtomSet ha)
    have hsum0 : ∑ a ∈ ciSetAtomSet T, w a = 0 := le_antisymm hle hnn
    exact (Finset.sum_eq_zero_iff_of_nonneg fun a ha ↦
      hw a (nonempty_of_mem_ciSetAtomSet ha)).mp hsum0 S hS
  · rw [ciSetEval_def]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    rw [eval_polymatroidOfAtoms]
    exact Finset.sum_eq_zero fun S hS ↦ hzero S (mem_ciSetAtomSet_iff.mpr ⟨σ, hσ, hS⟩)

/-- If `h` is a positive polymatroid and `τ.atomSet ⊆ ciSetAtomSet S`, then
`τ.eval h ≤ ciSetEval h S`. -/
theorem eval_le_ciSetEval_of_atomSet_subset {I : Type*} [Fintype I] [DecidableEq I]
    {h : Finset I → ℝ} (hh : IsPositivePolymatroid h) {S : Finset (CITriple I)}
    {τ : CITriple I} (hsub : τ.atomSet ⊆ ciSetAtomSet S) :
    τ.eval h ≤ ciSetEval h S := by
  rw [isPositivePolymatroid_iff_exists_nonneg] at hh
  rcases hh with ⟨w, hw, rfl⟩
  exact ciSetEval_polymatroidOfAtoms_ge hw hsub

end CanonicalSets

section PositivePolymatroidsEI

/-- **Atom-set characterization of exact implication in `Δ_n`**:
`deltaSet I ⊨_{EI} S ⇒ τ` holds if and only if `τ.atomSet ⊆ ciSetAtomSet S`. -/
theorem modelsEI_deltaSet_iff_atomSet_subset {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset (CITriple I)) (τ : CITriple I) :
    ModelsEI (deltaSet I) S τ ↔ τ.atomSet ⊆ ciSetAtomSet S := by
  refine ⟨fun hEI b hbτ ↦ ?_, fun hsub h hh hS0 ↦ ?_⟩
  · by_contra hbS
    let w : Finset I → ℝ := fun a ↦ if a = b then 1 else 0
    have hw : ∀ a : Finset I, a.Nonempty → 0 ≤ w a := fun a _ ↦ by
      dsimp only [w]
      split_ifs <;> norm_num
    have hmem : polymatroidOfAtoms w ∈ deltaSet I := isPositivePolymatroid_polymatroidOfAtoms hw
    have hS0 : ciSetEval (polymatroidOfAtoms w) S = 0 := by
      rw [ciSetEval_polymatroidOfAtoms_eq_zero_iff hw]
      intro a ha
      have hne : a ≠ b := fun hab ↦ hbS (hab ▸ ha)
      simp [w, hne]
    have hτ0 := hEI (polymatroidOfAtoms w) hmem hS0
    rw [eval_polymatroidOfAtoms,
      Finset.sum_eq_single b (fun a _ hab ↦ by simp [w, hab]) (fun h ↦ absurd hbτ h)] at hτ0
    simp [w] at hτ0
  · have hhpos : IsPositivePolymatroid h := hh
    exact le_antisymm ((eval_le_ciSetEval_of_atomSet_subset hhpos hsub).trans_eq hS0)
      (τ.eval_nonneg hhpos.isPolymatroidRank)

/-- **Necessary atom-set inclusion in `Γ_n`**:
if `gammaSet I ⊨_{EI} S ⇒ τ`, then `τ.atomSet ⊆ ciSetAtomSet S`. -/
theorem atomSet_subset_of_modelsEI_gammaSet {I : Type*} [Fintype I] [DecidableEq I]
    {S : Finset (CITriple I)} {τ : CITriple I} (h : ModelsEI (gammaSet I) S τ) :
    τ.atomSet ⊆ ciSetAtomSet S :=
  (modelsEI_deltaSet_iff_atomSet_subset S τ).mp
    (modelsEI_antitone (deltaSet_subset_gammaSet I) h)

/-- **Excluding disjoint antecedents in `Δ_n`**:
if `deltaSet I ⊨_{EI} S ⇒ τ`, `σ ∈ S`, and `Disjoint σ.atomSet τ.atomSet`, then
`deltaSet I ⊨_{EI} (S.erase σ) ⇒ τ`. -/
theorem modelsEI_deltaSet_erase_of_disjoint {I : Type*} [Fintype I] [DecidableEq I]
    {S : Finset (CITriple I)} {σ τ : CITriple I} (hEI : ModelsEI (deltaSet I) S τ)
    (hσ : σ ∈ S) (hdisj : Disjoint σ.atomSet τ.atomSet) :
    ModelsEI (deltaSet I) (S.erase σ) τ := by
  rw [modelsEI_deltaSet_iff_atomSet_subset] at hEI ⊢
  intro a haτ
  have haS := hEI haτ
  rw [ciSetAtomSet_eq_union_erase hσ, Finset.mem_union] at haS
  exact haS.resolve_left fun haσ ↦ Finset.disjoint_left.mp hdisj haσ haτ

end PositivePolymatroidsEI

section PolymatroidEI

/-- **Chain-rule monotonicity under subset narrowing**:
for polymatroid rank functions, if `τ.lhs ⊆ σ.lhs`, `τ.rhs ⊆ σ.rhs`, `σ.cond ⊆ τ.cond`, and
`τ.cond ⊆ σ.vars`, then `τ.eval h ≤ σ.eval h`. -/
theorem eval_le_of_subset {I : Type*} [DecidableEq I] {σ τ : CITriple I}
    (hl : τ.lhs ⊆ σ.lhs) (hr : τ.rhs ⊆ σ.rhs) (hc : σ.cond ⊆ τ.cond)
    (hv : τ.cond ⊆ σ.vars) {h : Finset I → ℝ} (hh : IsPolymatroidRank h) :
    τ.eval h ≤ σ.eval h :=
  condMutualInfo_le_of_subset hh hl hr hc hv

/-- Image of a conditional independence triple along `f : I → J`. -/
@[expose] def CITriple.map {I J : Type*} [DecidableEq J] (f : I → J) (σ : CITriple I) :
    CITriple J :=
  ⟨σ.lhs.image f, σ.rhs.image f, σ.cond.image f⟩

/-- Definitional unfolding of `CITriple.map`. -/
lemma CITriple.map_def {I J : Type*} [DecidableEq J] (f : I → J) (σ : CITriple I) :
    σ.map f = ⟨σ.lhs.image f, σ.rhs.image f, σ.cond.image f⟩ := rfl

/-- Evaluation of `CITriple.map` on an explicit triple. -/
@[simp, grind =] lemma CITriple.map_mk {I J : Type*} [DecidableEq J] (f : I → J)
    (A B C : Finset I) :
    (⟨A, B, C⟩ : CITriple I).map f = ⟨A.image f, B.image f, C.image f⟩ := rfl

/-- `CITriple.map f` is injective whenever `f` is injective. -/
lemma CITriple.map_injective {I J : Type*} [DecidableEq J] {f : I → J}
    (hf : Function.Injective f) : Function.Injective (CITriple.map f) := by
  intro σ₁ σ₂ heq
  ext1
  · exact Finset.image_injective hf (congrArg CITriple.lhs heq)
  · exact Finset.image_injective hf (congrArg CITriple.rhs heq)
  · exact Finset.image_injective hf (congrArg CITriple.cond heq)

/-- Variable set of `σ.map f` equals `(σ.vars).image f`. -/
@[simp, grind =] lemma CITriple.vars_map {I J : Type*} [DecidableEq I] [DecidableEq J]
    (f : I → J) (σ : CITriple I) :
    (σ.map f).vars = σ.vars.image f := by
  simp [CITriple.vars_def, CITriple.map_def, Finset.image_union]

private lemma condMutualInfo_map_subtype {I : Type*} [DecidableEq I] (h : Finset I → ℝ)
    (U : Finset I) (A B C : Finset ↥U) :
    condMutualInfo (fun S : Finset ↥U ↦ h (S.image Subtype.val)) A B C =
      condMutualInfo h (A.image Subtype.val) (B.image Subtype.val) (C.image Subtype.val) := by
  simp only [condMutualInfo_def, Finset.image_union]

/-- Evaluating `σ.map Subtype.val` at `h` equals evaluating `σ` at the subtype restriction of
`h`. -/
lemma CITriple.eval_map_subtype {I : Type*} [DecidableEq I] (U : Finset I)
    (h : Finset I → ℝ) (σ : CITriple ↥U) :
    (σ.map Subtype.val).eval h = σ.eval (fun A : Finset ↥U ↦ h (A.image Subtype.val)) := by
  rw [CITriple.eval_def, CITriple.eval_def, CITriple.map_def]
  exact (condMutualInfo_map_subtype h U σ.lhs σ.rhs σ.cond).symm

/-- Summing over `S.image (CITriple.map Subtype.val)` equals summing over `S` on the subtype
restriction of `h`. -/
lemma ciSetEval_image_map_subtype {I : Type*} [DecidableEq I] (U : Finset I)
    (h : Finset I → ℝ) (S : Finset (CITriple ↥U)) :
    ciSetEval h (S.image (CITriple.map Subtype.val)) =
      ciSetEval (fun A : Finset ↥U ↦ h (A.image Subtype.val)) S := by
  rw [ciSetEval_def, ciSetEval_def,
    Finset.sum_image (fun _ _ _ _ heq ↦ CITriple.map_injective Subtype.val_injective heq)]
  exact Finset.sum_congr rfl fun σ _ ↦ σ.eval_map_subtype U h

/-- Restricting a conditional independence triple on `I` to the subtype `↥U` of a subset
`U : Finset I`. -/
@[expose] def CITriple.restrictSubtype {I : Type*} [DecidableEq I] (U : Finset I)
    (σ : CITriple I) : CITriple ↥U :=
  ⟨σ.lhs.subtype (· ∈ U), σ.rhs.subtype (· ∈ U), σ.cond.subtype (· ∈ U)⟩

/-- Definitional unfolding of `CITriple.restrictSubtype`. -/
lemma CITriple.restrictSubtype_def {I : Type*} [DecidableEq I] (U : Finset I) (σ : CITriple I) :
    σ.restrictSubtype U =
      ⟨σ.lhs.subtype (· ∈ U), σ.rhs.subtype (· ∈ U), σ.cond.subtype (· ∈ U)⟩ := rfl

/-- Evaluation of `CITriple.restrictSubtype` on an explicit triple. -/
@[simp, grind =] lemma CITriple.restrictSubtype_mk {I : Type*} [DecidableEq I] (U : Finset I)
    (A B C : Finset I) :
    (⟨A, B, C⟩ : CITriple I).restrictSubtype U =
      ⟨A.subtype (· ∈ U), B.subtype (· ∈ U), C.subtype (· ∈ U)⟩ := rfl

private lemma image_val_subtype_eq_self {I : Type*} [DecidableEq I] {A U : Finset I}
    (hAU : A ⊆ U) : (A.subtype (· ∈ U)).image Subtype.val = A := by
  ext x
  simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists]
  exact ⟨fun ⟨y, _, hyA, hyx⟩ ↦ hyx ▸ hyA, fun hxA ↦ ⟨x, hAU hxA, hxA, rfl⟩⟩

/-- Lifting `σ.restrictSubtype U` back to `I` recovers `σ` whenever `σ.vars ⊆ U`. -/
lemma CITriple.map_restrictSubtype {I : Type*} [DecidableEq I] {U : Finset I} {σ : CITriple I}
    (hσ : σ.vars ⊆ U) :
    (σ.restrictSubtype U).map Subtype.val = σ := by
  have hl : σ.lhs ⊆ U := Finset.subset_union_left.trans (Finset.subset_union_left.trans hσ)
  have hr : σ.rhs ⊆ U := Finset.subset_union_right.trans (Finset.subset_union_left.trans hσ)
  have hc : σ.cond ⊆ U := Finset.subset_union_right.trans hσ
  ext1 <;>
    simp [CITriple.map_def, CITriple.restrictSubtype_def, image_val_subtype_eq_self, hl, hr, hc]

/-- Extending a set function `g : Finset ↥U → ℝ` to `Finset I → ℝ` by `A ↦ g (A ∩ U)`. -/
@[expose] def extendSubtypeRank {I : Type*} [DecidableEq I] (U : Finset I) (g : Finset ↥U → ℝ)
    (A : Finset I) : ℝ :=
  g (A.subtype (· ∈ U))

/-- Definitional unfolding of `extendSubtypeRank`. -/
lemma extendSubtypeRank_def {I : Type*} [DecidableEq I] (U : Finset I) (g : Finset ↥U → ℝ)
    (A : Finset I) :
    extendSubtypeRank U g A = g (A.subtype (· ∈ U)) := rfl

private lemma subtype_image_val_eq_self {I : Type*} [DecidableEq I] {U : Finset I}
    (A : Finset ↥U) : (A.image Subtype.val).subtype (· ∈ U) = A := by
  refine Finset.ext fun ⟨x, hxU⟩ ↦ ?_
  rw [Finset.mem_subtype, Finset.mem_image]
  exact ⟨fun ⟨⟨y, _⟩, hyA, hyx⟩ ↦ by subst hyx; exact hyA, fun hxA ↦ ⟨⟨x, hxU⟩, hxA, rfl⟩⟩

/-- `extendSubtypeRank U g` agrees with `g` on images of subsets of `↥U`. -/
@[simp] lemma extendSubtypeRank_image_val {I : Type*} [DecidableEq I] (U : Finset I)
    (g : Finset ↥U → ℝ) (A : Finset ↥U) :
    extendSubtypeRank U g (A.image Subtype.val) = g A := by
  rw [extendSubtypeRank_def, subtype_image_val_eq_self]

private lemma subtype_union_mem {I : Type*} [DecidableEq I] (U A B : Finset I) :
    (A ∪ B).subtype (· ∈ U) = A.subtype (· ∈ U) ∪ B.subtype (· ∈ U) := by
  ext ⟨x, hx⟩
  simp

private lemma subtype_inter_mem {I : Type*} [DecidableEq I] (U A B : Finset I) :
    (A ∩ B).subtype (· ∈ U) = A.subtype (· ∈ U) ∩ B.subtype (· ∈ U) := by
  ext ⟨x, hx⟩
  simp

/-- Extending a polymatroid rank function from `↥U` to `I` via `A ↦ g (A ∩ U)` yields a
polymatroid rank function on `I`. -/
theorem isPolymatroidRank_extendSubtypeRank {I : Type*} [DecidableEq I] {U : Finset I}
    {g : Finset ↥U → ℝ} (hg : IsPolymatroidRank g) :
    IsPolymatroidRank (extendSubtypeRank U g) := by
  refine ⟨?_, ?_, ?_⟩
  · have hempty : (∅ : Finset I).subtype (· ∈ U) = ∅ := by ext ⟨x, _⟩; simp
    rw [extendSubtypeRank_def, hempty, hg.map_empty]
  · intro A B hAB
    refine hg.mono fun ⟨x, hx⟩ hmem ↦ ?_
    simp only [Finset.mem_subtype] at hmem ⊢
    exact hAB hmem
  · intro A B
    simp only [extendSubtypeRank_def, subtype_union_mem, subtype_inter_mem]
    exact hg.submodular _ _

/-- Extending a positive polymatroid from `↥U` to `I` via `A ↦ g (A ∩ U)` yields a positive
polymatroid on `I`. -/
theorem isPositivePolymatroid_extendSubtypeRank {I : Type*} [Fintype I] [DecidableEq I]
    {U : Finset I} {g : Finset ↥U → ℝ} (hg : IsPositivePolymatroid g) :
    IsPositivePolymatroid (extendSubtypeRank U g) := by
  rw [isPositivePolymatroid_iff_exists_nonneg] at hg ⊢
  rcases hg with ⟨wU, hwU, rfl⟩
  let w : Finset I → ℝ := fun S ↦
    if hS : S ⊆ U ∧ S.Nonempty then wU (S.subtype (· ∈ U)) else 0
  have hw : ∀ S : Finset I, S.Nonempty → 0 ≤ w S := fun S ⟨x, hx⟩ ↦ by
    dsimp only [w]
    split_ifs with hS
    · exact hwU _ ⟨⟨x, hS.1 hx⟩, Finset.mem_subtype.mpr hx⟩
    · exact le_rfl
  refine ⟨w, hw, funext fun A ↦ ?_⟩
  rw [extendSubtypeRank_def, polymatroidOfAtoms_def, polymatroidOfAtoms_def]
  rw [← Finset.sum_filter_add_sum_filter_not (entropyAtoms A) (fun S : Finset I ↦ S ⊆ U)]
  have hzero : ∑ S ∈ (entropyAtoms A).filter (fun S : Finset I ↦ ¬ S ⊆ U), w S = 0 :=
    Finset.sum_eq_zero fun S hS ↦ by
      have hnotSub : ¬ (S ⊆ U ∧ S.Nonempty) := fun h ↦ (Finset.mem_filter.mp hS).2 h.1
      dsimp only [w]
      exact dite_eq_right hnotSub
  rw [hzero, add_zero]
  refine Finset.sum_bij
    (s := entropyAtoms (A.subtype (· ∈ U)))
    (t := (entropyAtoms A).filter (fun S : Finset I ↦ S ⊆ U))
    (f := wU) (g := w)
    (fun T _ ↦ T.image Subtype.val)
    (fun T hT ↦ by
      rw [Finset.mem_filter, mem_entropyAtoms_iff]
      obtain ⟨u, hu⟩ := mem_entropyAtoms_iff.mp hT
      obtain ⟨huT, huA⟩ := Finset.mem_inter.mp hu
      refine ⟨⟨u.1, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ huT,
        Finset.mem_subtype.mp huA⟩⟩, fun x hx ↦ ?_⟩
      rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
      exact v.2)
    (fun _ _ _ _ heq ↦ Finset.image_injective Subtype.val_injective heq)
    (fun S hS ↦ by
      obtain ⟨hSA, hSU⟩ := Finset.mem_filter.mp hS
      obtain ⟨x, hx⟩ := mem_entropyAtoms_iff.mp hSA
      obtain ⟨hxS, hxA⟩ := Finset.mem_inter.mp hx
      refine ⟨S.subtype (· ∈ U), mem_entropyAtoms_iff.mpr ⟨⟨x, hSU hxS⟩, Finset.mem_inter.mpr
        ⟨Finset.mem_subtype.mpr hxS, Finset.mem_subtype.mpr hxA⟩⟩, image_val_subtype_eq_self hSU⟩)
    (fun T hT ↦ by
      obtain ⟨u, hu⟩ := mem_entropyAtoms_iff.mp hT
      have hne : (T.image (Subtype.val : ↥U → I)).Nonempty :=
        ⟨u.1, Finset.mem_image_of_mem _ (Finset.mem_inter.mp hu).1⟩
      have hsub : T.image (Subtype.val : ↥U → I) ⊆ U := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
        exact v.2
      dsimp only [w]
      rw [dite_eq_left ⟨hsub, hne⟩, subtype_image_val_eq_self T])

/-- **Variable-reduction equivalence in `Γ_n`** (subtype form):
exact implication over `I` for triples supported in `U : Finset I` is equivalent to exact
implication over `↥U`. -/
theorem modelsEI_gammaSet_subtype_iff {I : Type*} [DecidableEq I] (U : Finset I)
    (S : Finset (CITriple ↥U)) (τ : CITriple ↥U) :
    ModelsEI (gammaSet I) (S.image (CITriple.map Subtype.val)) (τ.map Subtype.val) ↔
      ModelsEI (gammaSet ↥U) S τ := by
  refine ⟨fun hI g hg hS0 ↦ ?_, fun hU h hh hS0 ↦ ?_⟩
  · have hExt : extendSubtypeRank U g ∈ gammaSet I := isPolymatroidRank_extendSubtypeRank hg
    have hExtEq : (fun A : Finset ↥U ↦ extendSubtypeRank U g (A.image Subtype.val)) = g :=
      funext (extendSubtypeRank_image_val U g)
    have hSI0 : ciSetEval (extendSubtypeRank U g) (S.image (CITriple.map Subtype.val)) = 0 := by
      rw [ciSetEval_image_map_subtype, hExtEq]
      exact hS0
    have hτ0 := hI (extendSubtypeRank U g) hExt hSI0
    rwa [τ.eval_map_subtype U, hExtEq] at hτ0
  · have hg : (fun A : Finset ↥U ↦ h (A.image Subtype.val)) ∈ gammaSet ↥U := hh.subtype U
    rw [ciSetEval_image_map_subtype] at hS0
    rw [τ.eval_map_subtype U]
    exact hU _ hg hS0

/-- **Variable-reduction equivalence in `Δ_n`** (subtype form):
exact implication over `deltaSet I` for triples supported in `U : Finset I` is equivalent to exact
implication over `deltaSet ↥U`. -/
theorem modelsEI_deltaSet_subtype_iff {I : Type*} [Fintype I] [DecidableEq I] (U : Finset I)
    (S : Finset (CITriple ↥U)) (τ : CITriple ↥U) :
    ModelsEI (deltaSet I) (S.image (CITriple.map Subtype.val)) (τ.map Subtype.val) ↔
      ModelsEI (deltaSet ↥U) S τ := by
  refine ⟨fun hI g hg hS0 ↦ ?_, fun hU h hh hS0 ↦ ?_⟩
  · have hExt : extendSubtypeRank U g ∈ deltaSet I := isPositivePolymatroid_extendSubtypeRank hg
    have hExtEq : (fun A : Finset ↥U ↦ extendSubtypeRank U g (A.image Subtype.val)) = g :=
      funext (extendSubtypeRank_image_val U g)
    have hSI0 : ciSetEval (extendSubtypeRank U g) (S.image (CITriple.map Subtype.val)) = 0 := by
      rw [ciSetEval_image_map_subtype, hExtEq]
      exact hS0
    have hτ0 := hI (extendSubtypeRank U g) hExt hSI0
    rwa [τ.eval_map_subtype U, hExtEq] at hτ0
  · have hg : (fun A : Finset ↥U ↦ h (A.image Subtype.val)) ∈ deltaSet ↥U :=
      IsPositivePolymatroid.restrictSubtype hh U
    rw [ciSetEval_image_map_subtype] at hS0
    rw [τ.eval_map_subtype U]
    exact hU _ hg hS0

/-- **Variable-reduction equivalence in `Γ_n`** (ambient-triple form):
if every triple in `S` and `τ` has `vars ⊆ U`, then exact implication in `gammaSet I` is
equivalent to exact implication of the restricted triples in `gammaSet ↥U`. -/
theorem modelsEI_gammaSet_restrict_iff {I : Type*} [DecidableEq I] (U : Finset I)
    {S : Finset (CITriple I)} {τ : CITriple I} (hS : ∀ σ ∈ S, σ.vars ⊆ U) (hτ : τ.vars ⊆ U) :
    ModelsEI (gammaSet I) S τ ↔
      ModelsEI (gammaSet ↥U) (S.image (CITriple.restrictSubtype U)) (τ.restrictSubtype U) := by
  have hSeq : (S.image (CITriple.restrictSubtype U)).image (CITriple.map Subtype.val) = S := by
    rw [Finset.image_image]
    ext σ
    simp only [Finset.mem_image, Function.comp_apply]
    exact ⟨fun ⟨σ', hσ', heq⟩ ↦ (CITriple.map_restrictSubtype (hS σ' hσ') ▸ heq) ▸ hσ',
      fun hσ ↦ ⟨σ, hσ, CITriple.map_restrictSubtype (hS σ hσ)⟩⟩
  have hτeq : (τ.restrictSubtype U).map Subtype.val = τ := CITriple.map_restrictSubtype hτ
  have h := modelsEI_gammaSet_subtype_iff U (S.image (CITriple.restrictSubtype U))
    (τ.restrictSubtype U)
  rwa [hSeq, hτeq] at h

/-- **Variable-reduction equivalence in `Δ_n`** (ambient-triple form):
if every triple in `S` and `τ` has `vars ⊆ U`, then exact implication in `deltaSet I` is
equivalent to exact implication of the restricted triples in `deltaSet ↥U`. -/
theorem modelsEI_deltaSet_restrict_iff {I : Type*} [Fintype I] [DecidableEq I] (U : Finset I)
    {S : Finset (CITriple I)} {τ : CITriple I} (hS : ∀ σ ∈ S, σ.vars ⊆ U) (hτ : τ.vars ⊆ U) :
    ModelsEI (deltaSet I) S τ ↔
      ModelsEI (deltaSet ↥U) (S.image (CITriple.restrictSubtype U)) (τ.restrictSubtype U) := by
  have hSeq : (S.image (CITriple.restrictSubtype U)).image (CITriple.map Subtype.val) = S := by
    rw [Finset.image_image]
    ext σ
    simp only [Finset.mem_image, Function.comp_apply]
    exact ⟨fun ⟨σ', hσ', heq⟩ ↦ (CITriple.map_restrictSubtype (hS σ' hσ') ▸ heq) ▸ hσ',
      fun hσ ↦ ⟨σ, hσ, CITriple.map_restrictSubtype (hS σ hσ)⟩⟩
  have hτeq : (τ.restrictSubtype U).map Subtype.val = τ := CITriple.map_restrictSubtype hτ
  have h := modelsEI_deltaSet_subtype_iff U (S.image (CITriple.restrictSubtype U))
    (τ.restrictSubtype U)
  rwa [hSeq, hτeq] at h

/-- Single-variable erasure for exact implication in `Γ_n`: if `v` does not appear in `S` or `τ`,
then exact implication over `I` is equivalent to exact implication over
`↥(Finset.univ.erase v)`. -/
theorem modelsEI_gammaSet_erase_iff {I : Type*} [Fintype I] [DecidableEq I] (v : I)
    {S : Finset (CITriple I)} {τ : CITriple I} (hvS : ∀ σ ∈ S, v ∉ σ.vars) (hvτ : v ∉ τ.vars) :
    ModelsEI (gammaSet I) S τ ↔
      ModelsEI (gammaSet ↥(Finset.univ.erase v))
        (S.image (CITriple.restrictSubtype (Finset.univ.erase v)))
        (τ.restrictSubtype (Finset.univ.erase v)) :=
  modelsEI_gammaSet_restrict_iff (Finset.univ.erase v)
    (fun σ hσ ↦ Finset.subset_erase.mpr ⟨Finset.subset_univ _, hvS σ hσ⟩)
    (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hvτ⟩)

/-- Single-variable erasure for exact implication in `Δ_n`: if `v` does not appear in `S` or `τ`,
then exact implication over `deltaSet I` is equivalent to exact implication over
`deltaSet ↥(Finset.univ.erase v)`. -/
theorem modelsEI_deltaSet_erase_iff {I : Type*} [Fintype I] [DecidableEq I] (v : I)
    {S : Finset (CITriple I)} {τ : CITriple I} (hvS : ∀ σ ∈ S, v ∉ σ.vars) (hvτ : v ∉ τ.vars) :
    ModelsEI (deltaSet I) S τ ↔
      ModelsEI (deltaSet ↥(Finset.univ.erase v))
        (S.image (CITriple.restrictSubtype (Finset.univ.erase v)))
        (τ.restrictSubtype (Finset.univ.erase v)) :=
  modelsEI_deltaSet_restrict_iff (Finset.univ.erase v)
    (fun σ hσ ↦ Finset.subset_erase.mpr ⟨Finset.subset_univ _, hvS σ hσ⟩)
    (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hvτ⟩)

end PolymatroidEI

section ParityAndCovering

private lemma evenParity_iff_decide {I : Type*} [DecidableEq I] {V : Finset I} {a₀ : I}
    (ha₀ : a₀ ∈ V) (ω : I → Bool) :
    (V.filter fun i ↦ ω i).card % 2 = 0 ↔
      ω a₀ = decide (((V.erase a₀).filter fun i ↦ ω i).card % 2 = 1) := by
  have hV : V = insert a₀ (V.erase a₀) := (Finset.insert_erase ha₀).symm
  conv_lhs => rw [hV]
  by_cases hω : ω a₀ = true
  · have hmem : a₀ ∉ (V.erase a₀).filter fun i ↦ ω i := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    rw [Finset.filter_insert, ite_eq_left (by simp [hω]),
      Finset.card_insert_of_notMem hmem, hω]
    simp only [true_eq_decide_iff]
    omega
  · have hωf : ω a₀ = false := Bool.eq_false_iff.mpr hω
    rw [Finset.filter_insert, ite_eq_right (by simp [hωf]), hωf]
    simp only [false_eq_decide_iff]
    omega

private def evenParityFiberEquiv {I : Type*} [DecidableEq I] {V D : Finset I} {a₀ : I}
    (ha₀V : a₀ ∈ V) (ha₀D : a₀ ∉ D) (z : ↥D → Bool) :
    {x : {ω : I → Bool // (V.filter fun i ↦ ω i).card % 2 = 0} // D.restrict x.1 = z} ≃
      ({i : I // i ∉ D ∧ i ≠ a₀} → Bool) where
  toFun x i := x.1.1 i.1
  invFun u :=
    let ω₀ : I → Bool := fun i ↦
      if hiD : i ∈ D then z ⟨i, hiD⟩ else if hia : i = a₀ then false else u ⟨i, hiD, hia⟩
    let k : ℕ := ((V.erase a₀).filter fun i ↦ ω₀ i).card
    let ω : I → Bool := fun i ↦
      if hiD : i ∈ D then z ⟨i, hiD⟩
      else if hia : i = a₀ then decide (k % 2 = 1)
      else u ⟨i, hiD, hia⟩
    have hfilt : (V.erase a₀).filter (fun i ↦ ω i) = (V.erase a₀).filter (fun i ↦ ω₀ i) := by
      refine Finset.filter_congr fun i hi ↦ ?_
      have hne : i ≠ a₀ := (Finset.mem_erase.mp hi).1
      dsimp only [ω, ω₀]
      by_cases hiD : i ∈ D
      · simp [hiD]
      · simp [hiD, hne]
    have hpar : (V.filter fun i ↦ ω i).card % 2 = 0 := by
      rw [evenParity_iff_decide ha₀V, hfilt]
      dsimp only [ω]
      rw [dite_eq_right ha₀D, dite_eq_left rfl]
    have hres : D.restrict ω = z := by
      ext ⟨i, hiD⟩
      simp [Finset.restrict, ω, hiD]
    ⟨⟨ω, hpar⟩, hres⟩
  left_inv x := by
    ext1
    ext1
    funext i
    let ω₀ : I → Bool := fun j ↦
      if hjD : j ∈ D then z ⟨j, hjD⟩ else if hja : j = a₀ then false else x.1.1 j
    have hfilt : (V.erase a₀).filter (fun j ↦ ω₀ j) =
        (V.erase a₀).filter (fun j ↦ x.1.1 j) := by
      refine Finset.filter_congr fun j hj ↦ ?_
      have hne : j ≠ a₀ := (Finset.mem_erase.mp hj).1
      dsimp only [ω₀]
      by_cases hjD : j ∈ D
      · have hx : x.1.1 j = z ⟨j, hjD⟩ := congrFun x.2 ⟨j, hjD⟩
        simp [hjD, hx]
      · simp [hjD, hne]
    dsimp only
    by_cases hiD : i ∈ D
    · have hx : x.1.1 i = z ⟨i, hiD⟩ := congrFun x.2 ⟨i, hiD⟩
      simp [hiD, hx]
    · by_cases hia : i = a₀
      · subst hia
        rw [dite_eq_right hiD, dite_eq_left rfl, hfilt]
        exact ((evenParity_iff_decide ha₀V x.1.1).mp x.1.2).symm
      · simp [hiD, hia]
  right_inv u := by
    funext ⟨i, hiD, hia⟩
    simp [hiD, hia]

/-- Uniform probability mass function on Boolean assignments `ω : I → Bool` having even parity
`(V.filter fun i ↦ ω i).card % 2 = 0` on `V : Finset I`. -/
@[expose] def parityPMF {I : Type*} [Fintype I] [DecidableEq I] (V : Finset I) :
    PMF (I → Bool) :=
  let _ : Nonempty {ω : I → Bool // (V.filter fun i ↦ ω i).card % 2 = 0} :=
    ⟨⟨fun _ ↦ false, by simp⟩⟩
  (PMF.uniformFintype {ω : I → Bool // (V.filter fun i ↦ ω i).card % 2 = 0}).map Subtype.val

/-- Definitional unfolding of `parityPMF`. -/
lemma parityPMF_def {I : Type*} [Fintype I] [DecidableEq I] (V : Finset I) :
    parityPMF V =
      let _ : Nonempty {ω : I → Bool // (V.filter fun i ↦ ω i).card % 2 = 0} :=
        ⟨⟨fun _ ↦ false, by simp⟩⟩
      (PMF.uniformFintype {ω : I → Bool // (V.filter fun i ↦ ω i).card % 2 = 0}).map Subtype.val :=
  rfl

/-- Probability measure associated with `parityPMF V`. -/
@[expose] def parityMeasure {I : Type*} [Fintype I] [DecidableEq I] (V : Finset I) :
    Measure (I → Bool) :=
  (parityPMF V).toMeasure

/-- Definitional unfolding of `parityMeasure`. -/
lemma parityMeasure_def {I : Type*} [Fintype I] [DecidableEq I] (V : Finset I) :
    parityMeasure V = (parityPMF V).toMeasure := rfl

/-- The subset entropy profile of `parityMeasure V` is a polymatroid rank function. -/
theorem isPolymatroidRank_parityMeasure {I : Type*} [Fintype I] [DecidableEq I] (V : Finset I) :
    IsPolymatroidRank (subsetEntropyReal (parityMeasure V)) := by
  rw [parityMeasure_def]
  exact isPolymatroidRank_subsetEntropyReal (parityPMF V).toMeasure

private lemma card_subtype_not_mem_and_ne {I : Type*} [Fintype I] [DecidableEq I]
    {D : Finset I} {a₀ : I} (ha₀D : a₀ ∉ D) :
    Fintype.card {i : I // i ∉ D ∧ i ≠ a₀} + D.card = Fintype.card I - 1 := by
  have hsub : D ⊆ Finset.univ.erase a₀ := Finset.subset_erase.mpr ⟨Finset.subset_univ _, ha₀D⟩
  have hfilt : (Finset.univ.filter fun i : I ↦ i ∉ D ∧ i ≠ a₀) = (Finset.univ.erase a₀) \ D := by
    ext i
    simp [and_comm]
  rw [Fintype.card_subtype, hfilt, Finset.card_sdiff_add_card_eq_card hsub,
    Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ]

private lemma card_evenParity {I : Type*} [Fintype I] [DecidableEq I] {V : Finset I}
    (hV : V.Nonempty) :
    Fintype.card {ω : I → Bool // (V.filter fun i ↦ ω i).card % 2 = 0} =
      2 ^ (Fintype.card I - 1) := by
  obtain ⟨a₀, ha₀V⟩ := hV
  let z₀ : ↥(∅ : Finset I) → Bool := fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)
  let e₁ : {ω : I → Bool // (V.filter fun i ↦ ω i).card % 2 = 0} ≃
      {x : {ω : I → Bool // (V.filter fun i ↦ ω i).card % 2 = 0} //
        (∅ : Finset I).restrict x.1 = z₀} :=
    { toFun := fun x ↦ ⟨x, Subsingleton.elim _ _⟩
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₂ := e₁.trans (evenParityFiberEquiv ha₀V (Finset.notMem_empty a₀) z₀)
  have hcard : Fintype.card {i : I // i ∉ (∅ : Finset I) ∧ i ≠ a₀} = Fintype.card I - 1 := by
    simp
  rw [Fintype.card_congr e₂, Fintype.card_fun, Fintype.card_bool, hcard]

private lemma parityPMF_map_restrict_of_not_subset {I : Type*} [Fintype I] [DecidableEq I]
    {V D : Finset I} (hV : V.Nonempty) (hVD : ¬ V ⊆ D) :
    (parityPMF V).map D.restrict = PMF.uniformFintype (↥D → Bool) := by
  classical
  obtain ⟨a₀, ha₀V, ha₀D⟩ := Finset.not_subset.mp hVD
  let _ : Nonempty {ω : I → Bool // (V.filter fun i ↦ ω i).card % 2 = 0} :=
    ⟨⟨fun _ ↦ false, by simp⟩⟩
  ext z
  rw [parityPMF_def, PMF.map_comp, PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply]
  dsimp only [Function.comp_apply]
  simp only [PMF.uniformFintype_apply]
  trans ((Finset.univ.filter fun x : {ω : I → Bool // (V.filter fun i ↦ ω i).card % 2 = 0} ↦
      D.restrict x.1 = z).card : ℝ≥0∞) *
    (Fintype.card {ω : I → Bool // (V.filter fun i ↦ ω i).card % 2 = 0} : ℝ≥0∞)⁻¹
  · rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : D.restrict b.1 = z <;> [simp [hb]; simp [hb, Ne.symm hb]]
  have hfibCard :
      (Finset.univ.filter fun x : {ω : I → Bool // (V.filter fun i ↦ ω i).card % 2 = 0} ↦
          D.restrict x.1 = z).card =
        2 ^ Fintype.card {i : I // i ∉ D ∧ i ≠ a₀} := by
    rw [← Fintype.card_subtype]
    simpa [Fintype.card_fun, Fintype.card_bool] using
      Fintype.card_congr (evenParityFiberEquiv ha₀V ha₀D z)
  have hsubCard := card_subtype_not_mem_and_ne ha₀D
  rw [hfibCard, card_evenParity hV, ← hsubCard, pow_add, Nat.cast_mul]
  have hne0 : ((2 ^ Fintype.card {i : I // i ∉ D ∧ i ≠ a₀} : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hnet : ((2 ^ Fintype.card {i : I // i ∉ D ∧ i ≠ a₀} : ℕ) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  have hcardD : Fintype.card (↥D → Bool) = 2 ^ D.card := by
    simp [Fintype.card_bool]
  rw [ENNReal.mul_inv (Or.inl hne0) (Or.inl hnet), ← mul_assoc,
    ENNReal.mul_inv_cancel hne0 hnet, one_mul, hcardD]

private lemma subsetEntropyReal_parityMeasure_not_subset {I : Type*} [Fintype I] [DecidableEq I]
    {V D : Finset I} (hV : V.Nonempty) (hVD : ¬ V ⊆ D) :
    subsetEntropyReal (parityMeasure V) D = (D.card : ℝ) * Real.log 2 := by
  rw [subsetEntropyReal_eq_shannonEntropyReal, parityMeasure_def,
    PMF.toMeasure_map D.restrict (parityPMF V) Measurable.of_discrete,
    shannonEntropyReal_toMeasure, parityPMF_map_restrict_of_not_subset hV hVD,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (↥D → Bool))).mpr rfl,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  push_cast
  rw [Real.log_pow]

private lemma subsetEntropyReal_parityMeasure_subset {I : Type*} [Fintype I] [DecidableEq I]
    {V D : Finset I} (hV : V.Nonempty) (hVD : V ⊆ D) :
    subsetEntropyReal (parityMeasure V) D = ((D.card - 1 : ℕ) : ℝ) * Real.log 2 := by
  obtain ⟨a₁, ha₁V⟩ := hV
  let D' : Finset I := D.erase a₁
  have ha₁D : a₁ ∈ D := hVD ha₁V
  have hVD' : ¬ V ⊆ D' := fun h ↦ (Finset.mem_erase.mp (h ha₁V)).1 rfl
  let extη : (↥D' → Bool) → I → Bool := fun η i ↦ if hi : i ∈ D' then η ⟨i, hi⟩ else false
  let φ : (↥D' → Bool) → (↥D → Bool) := fun η ⟨i, _⟩ ↦
    if i = a₁ then decide (((V.erase a₁).filter fun j ↦ extη η j).card % 2 = 1) else extη η i
  have hφ_inj : Function.Injective φ := by
    intro η₁ η₂ heq
    ext ⟨i, hi⟩
    have hiD : i ∈ D := (Finset.mem_erase.mp hi).2
    have hne : i ≠ a₁ := (Finset.mem_erase.mp hi).1
    have hpt := congrFun heq ⟨i, hiD⟩
    dsimp only [φ, extη] at hpt
    rw [ite_eq_right hne, ite_eq_right hne, dite_eq_left hi, dite_eq_left hi] at hpt
    exact hpt
  have hmap_eq : ((parityPMF V).map D'.restrict).map φ = (parityPMF V).map D.restrict := by
    rw [parityPMF_def, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun x ↦ ?_)
    ext ⟨i, hiD⟩
    have hfilt : (V.erase a₁).filter (fun j ↦ extη (D'.restrict x.1) j) =
        (V.erase a₁).filter (fun j ↦ x.1 j) := by
      refine Finset.filter_congr fun j hj ↦ ?_
      have hjne : j ≠ a₁ := (Finset.mem_erase.mp hj).1
      have hjD' : j ∈ D' := Finset.mem_erase.mpr ⟨hjne, hVD (Finset.mem_erase.mp hj).2⟩
      simp [extη, hjD', Finset.restrict]
    dsimp only [Function.comp_apply, φ, Finset.restrict]
    by_cases hia : i = a₁
    · subst hia
      rw [ite_eq_left rfl, hfilt]
      exact ((evenParity_iff_decide ha₁V x.1).mp x.2).symm
    · have hiD' : i ∈ D' := Finset.mem_erase.mpr ⟨hia, hiD⟩
      dsimp only [extη]
      rw [ite_eq_right hia, dite_eq_left hiD']
      rfl
  have hEntEq : subsetEntropyReal (parityMeasure V) D = subsetEntropyReal (parityMeasure V) D' := by
    rw [subsetEntropyReal_eq_shannonEntropyReal, subsetEntropyReal_eq_shannonEntropyReal,
      parityMeasure_def, PMF.toMeasure_map D.restrict (parityPMF V) Measurable.of_discrete,
      PMF.toMeasure_map D'.restrict (parityPMF V) Measurable.of_discrete,
      shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure, ← hmap_eq,
      pmfShannonEntropyReal_map_of_injective _ hφ_inj]
  rw [hEntEq, subsetEntropyReal_parityMeasure_not_subset ⟨a₁, ha₁V⟩ hVD',
    Finset.card_erase_of_mem ha₁D]

/-- **Subset entropy formula for the parity distribution**: for nonempty `V : Finset I`,
`subsetEntropyReal (parityMeasure V) D` equals `(|D| - 1) * log 2` when `V ⊆ D` and
`|D| * log 2` otherwise. -/
theorem subsetEntropyReal_parityMeasure {I : Type*} [Fintype I] [DecidableEq I]
    {V : Finset I} (hV : V.Nonempty) (D : Finset I) :
    subsetEntropyReal (parityMeasure V) D =
      if V ⊆ D then ((D.card - 1 : ℕ) : ℝ) * Real.log 2
      else (D.card : ℝ) * Real.log 2 := by
  by_cases hVD : V ⊆ D
  · rw [ite_eq_left hVD, subsetEntropyReal_parityMeasure_subset hV hVD]
  · rw [ite_eq_right hVD, subsetEntropyReal_parityMeasure_not_subset hV hVD]

private lemma card_identity_of_disjoint_sdiff {I : Type*} [DecidableEq I] {X Y Z : Finset I}
    (hdisj : Disjoint (X \ Z) (Y \ Z)) :
    ((Z ∪ X).card : ℝ) + (Z ∪ Y).card - (Z ∪ X ∪ Y).card - Z.card = 0 := by
  have hZX : Z ∪ X = Z ∪ (X \ Z) := by ext x; simp
  have hZY : Z ∪ Y = Z ∪ (Y \ Z) := by ext x; simp
  have hZXY : Z ∪ X ∪ Y = Z ∪ ((X \ Z) ∪ (Y \ Z)) := by ext x; simp; tauto
  have hc1 : (Z ∪ X).card = Z.card + (X \ Z).card := by
    rw [hZX, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
  have hc2 : (Z ∪ Y).card = Z.card + (Y \ Z).card := by
    rw [hZY, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
  have hc12 : (Z ∪ X ∪ Y).card = Z.card + ((X \ Z).card + (Y \ Z).card) := by
    rw [hZXY, Finset.card_union_of_disjoint
        (Finset.disjoint_union_right.mpr ⟨disjoint_sdiff_self_right, disjoint_sdiff_self_right⟩),
      Finset.card_union_of_disjoint hdisj]
  have hnat : (Z ∪ X).card + (Z ∪ Y).card = (Z ∪ X ∪ Y).card + Z.card := by omega
  have hreal : ((Z ∪ X).card : ℝ) + (Z ∪ Y).card = (Z ∪ X ∪ Y).card + Z.card := by
    exact_mod_cast hnat
  linarith

private lemma cast_card_sub_one {I : Type*} {V D : Finset I} (hV : V.Nonempty) (hVD : V ⊆ D) :
    ((D.card - 1 : ℕ) : ℝ) = (D.card : ℝ) - 1 := by
  obtain ⟨v, hv⟩ := hV
  have hpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨v, hVD hv⟩
  rw [Nat.cast_sub hpos, Nat.cast_one]

private lemma eval_parityMeasure_eq_zero_of_disjoint_rhs {I : Type*} [Fintype I] [DecidableEq I]
    {V : Finset I} (hV : V.Nonempty) {σ : CITriple I}
    (hdisj : Disjoint (σ.lhs \ σ.cond) (σ.rhs \ σ.cond))
    (hVsub : V ⊆ σ.vars) (hVdisj : Disjoint V σ.rhs) :
    σ.eval (subsetEntropyReal (parityMeasure V)) = 0 := by
  have hVZX : V ⊆ σ.cond ∪ σ.lhs := fun v hv ↦ by
    have hv' := hVsub hv
    rw [CITriple.vars_def, Finset.mem_union, Finset.mem_union] at hv'
    rcases hv' with (hvl | hvr) | hvc
    · exact Finset.mem_union_right _ hvl
    · exact absurd hvr (Finset.disjoint_left.mp hVdisj hv)
    · exact Finset.mem_union_left _ hvc
  have hVZXY : V ⊆ σ.cond ∪ σ.lhs ∪ σ.rhs := fun v hv ↦ by
    have hv' := hVsub hv
    simp only [CITriple.vars_def, Finset.mem_union] at hv' ⊢
    tauto
  have hVZY : V ⊆ σ.cond ∪ σ.rhs ↔ V ⊆ σ.cond := by
    refine ⟨fun h v hv ↦ ?_, fun h ↦ h.trans Finset.subset_union_left⟩
    rcases Finset.mem_union.mp (h hv) with hvc | hvr
    · exact hvc
    · exact absurd hvr (Finset.disjoint_left.mp hVdisj hv)
  have hcard := card_identity_of_disjoint_sdiff hdisj
  rw [CITriple.eval_def, condMutualInfo_def,
    Finset.union_comm σ.lhs σ.cond, Finset.union_comm σ.rhs σ.cond,
    show σ.lhs ∪ σ.rhs ∪ σ.cond = σ.cond ∪ σ.lhs ∪ σ.rhs by ac_rfl,
    subsetEntropyReal_parityMeasure hV (σ.cond ∪ σ.lhs),
    subsetEntropyReal_parityMeasure hV (σ.cond ∪ σ.rhs),
    subsetEntropyReal_parityMeasure hV (σ.cond ∪ σ.lhs ∪ σ.rhs),
    subsetEntropyReal_parityMeasure hV σ.cond,
    ite_eq_left hVZX, ite_eq_left hVZXY, cast_card_sub_one hV hVZX, cast_card_sub_one hV hVZXY]
  by_cases hVZ : V ⊆ σ.cond
  · have hVZY' : V ⊆ σ.cond ∪ σ.rhs := hVZY.mpr hVZ
    rw [ite_eq_left hVZY', ite_eq_left hVZ,
      cast_card_sub_one hV hVZY', cast_card_sub_one hV hVZ]
    calc
      (((σ.cond ∪ σ.lhs).card : ℝ) - 1) * Real.log 2 +
            (((σ.cond ∪ σ.rhs).card : ℝ) - 1) * Real.log 2 -
          (((σ.cond ∪ σ.lhs ∪ σ.rhs).card : ℝ) - 1) * Real.log 2 -
        ((σ.cond.card : ℝ) - 1) * Real.log 2
          = (((σ.cond ∪ σ.lhs).card : ℝ) + (σ.cond ∪ σ.rhs).card -
              (σ.cond ∪ σ.lhs ∪ σ.rhs).card - σ.cond.card) * Real.log 2 := by ring
      _ = 0 := by rw [hcard, zero_mul]
  · have hVZY' : ¬ V ⊆ σ.cond ∪ σ.rhs := fun h ↦ hVZ (hVZY.mp h)
    rw [ite_eq_right hVZY', ite_eq_right hVZ]
    calc
      (((σ.cond ∪ σ.lhs).card : ℝ) - 1) * Real.log 2 +
            ((σ.cond ∪ σ.rhs).card : ℝ) * Real.log 2 -
          (((σ.cond ∪ σ.lhs ∪ σ.rhs).card : ℝ) - 1) * Real.log 2 -
        (σ.cond.card : ℝ) * Real.log 2
          = (((σ.cond ∪ σ.lhs).card : ℝ) + (σ.cond ∪ σ.rhs).card -
              (σ.cond ∪ σ.lhs ∪ σ.rhs).card - σ.cond.card) * Real.log 2 := by ring
      _ = 0 := by rw [hcard, zero_mul]

private lemma eval_parityMeasure_eq_zero_of_not_subset {I : Type*} [Fintype I] [DecidableEq I]
    {V : Finset I} (hV : V.Nonempty) {σ : CITriple I}
    (hdisj : Disjoint (σ.lhs \ σ.cond) (σ.rhs \ σ.cond))
    (hnot : ¬ V ⊆ σ.vars) :
    σ.eval (subsetEntropyReal (parityMeasure V)) = 0 := by
  have h1 : ¬ V ⊆ σ.cond ∪ σ.lhs := fun h ↦ hnot fun v hv ↦ by
    rcases Finset.mem_union.mp (h hv) with hvc | hvl
    · exact Finset.mem_union_right _ hvc
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvl)
  have h2 : ¬ V ⊆ σ.cond ∪ σ.rhs := fun h ↦ hnot fun v hv ↦ by
    rcases Finset.mem_union.mp (h hv) with hvc | hvr
    · exact Finset.mem_union_right _ hvc
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hvr)
  have h12 : ¬ V ⊆ σ.cond ∪ σ.lhs ∪ σ.rhs := fun h ↦ hnot fun v hv ↦ by
    have hv' := h hv
    simp only [CITriple.vars_def, Finset.mem_union] at hv' ⊢
    tauto
  have h0 : ¬ V ⊆ σ.cond := fun h ↦ hnot (h.trans Finset.subset_union_right)
  have hcard := card_identity_of_disjoint_sdiff hdisj
  rw [CITriple.eval_def, condMutualInfo_def,
    Finset.union_comm σ.lhs σ.cond, Finset.union_comm σ.rhs σ.cond,
    show σ.lhs ∪ σ.rhs ∪ σ.cond = σ.cond ∪ σ.lhs ∪ σ.rhs by ac_rfl,
    subsetEntropyReal_parityMeasure hV (σ.cond ∪ σ.lhs),
    subsetEntropyReal_parityMeasure hV (σ.cond ∪ σ.rhs),
    subsetEntropyReal_parityMeasure hV (σ.cond ∪ σ.lhs ∪ σ.rhs),
    subsetEntropyReal_parityMeasure hV σ.cond,
    ite_eq_right h1, ite_eq_right h2, ite_eq_right h12, ite_eq_right h0]
  calc
    ((σ.cond ∪ σ.lhs).card : ℝ) * Real.log 2 + ((σ.cond ∪ σ.rhs).card : ℝ) * Real.log 2 -
          ((σ.cond ∪ σ.lhs ∪ σ.rhs).card : ℝ) * Real.log 2 -
        (σ.cond.card : ℝ) * Real.log 2
        = (((σ.cond ∪ σ.lhs).card : ℝ) + (σ.cond ∪ σ.rhs).card -
            (σ.cond ∪ σ.lhs ∪ σ.rhs).card - σ.cond.card) * Real.log 2 := by ring
    _ = 0 := by rw [hcard, zero_mul]

private lemma eval_parityMeasure_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    {V : Finset I} (hV : V.Nonempty) {σ : CITriple I}
    (hdisj : Disjoint (σ.lhs \ σ.cond) (σ.rhs \ σ.cond))
    (hfail : ¬ V ⊆ σ.vars ∨ Disjoint V σ.lhs ∨ Disjoint V σ.rhs) :
    σ.eval (subsetEntropyReal (parityMeasure V)) = 0 := by
  rcases hfail with hnot | hdl | hdr
  · exact eval_parityMeasure_eq_zero_of_not_subset hV hdisj hnot
  · by_cases hVsub : V ⊆ σ.vars
    · let σ' : CITriple I := ⟨σ.rhs, σ.lhs, σ.cond⟩
      have heq : σ.eval (subsetEntropyReal (parityMeasure V)) =
          σ'.eval (subsetEntropyReal (parityMeasure V)) := by
        rw [CITriple.eval_def, CITriple.eval_def]
        exact condMutualInfo_comm _ _ _ _
      have hVsub' : V ⊆ σ'.vars := by
        simpa [σ', CITriple.vars_def, Finset.union_comm σ.lhs σ.rhs] using hVsub
      rw [heq]
      exact eval_parityMeasure_eq_zero_of_disjoint_rhs hV hdisj.symm hVsub' hdl
    · exact eval_parityMeasure_eq_zero_of_not_subset hV hdisj hVsub
  · by_cases hVsub : V ⊆ σ.vars
    · exact eval_parityMeasure_eq_zero_of_disjoint_rhs hV hdisj hVsub hdr
    · exact eval_parityMeasure_eq_zero_of_not_subset hV hdisj hVsub

private lemma eval_parityMeasure_self {I : Type*} [Fintype I] [DecidableEq I] {τ : CITriple I}
    (hτl : ¬ τ.lhs ⊆ τ.cond) (hτr : ¬ τ.rhs ⊆ τ.cond)
    (hτd : Disjoint (τ.lhs \ τ.cond) (τ.rhs \ τ.cond)) :
    τ.eval (subsetEntropyReal (parityMeasure τ.vars)) = Real.log 2 := by
  obtain ⟨a, haL, haC⟩ := Finset.not_subset.mp hτl
  obtain ⟨b, hbR, hbC⟩ := Finset.not_subset.mp hτr
  have hV : τ.vars.Nonempty := ⟨a, Finset.mem_union_left _ (Finset.mem_union_left _ haL)⟩
  have hbL : b ∉ τ.lhs := fun hbL' ↦
    Finset.disjoint_left.mp hτd (Finset.mem_sdiff.mpr ⟨hbL', hbC⟩)
      (Finset.mem_sdiff.mpr ⟨hbR, hbC⟩)
  have haR : a ∉ τ.rhs := fun haR' ↦
    Finset.disjoint_left.mp hτd (Finset.mem_sdiff.mpr ⟨haL, haC⟩)
      (Finset.mem_sdiff.mpr ⟨haR', haC⟩)
  have hn1 : ¬ τ.vars ⊆ τ.cond ∪ τ.lhs := fun h ↦ by
    have hbmem := h (Finset.mem_union_left _ (Finset.mem_union_right _ hbR))
    rcases Finset.mem_union.mp hbmem with hbC' | hbL'
    · exact hbC hbC'
    · exact hbL hbL'
  have hn2 : ¬ τ.vars ⊆ τ.cond ∪ τ.rhs := fun h ↦ by
    have hamem := h (Finset.mem_union_left _ (Finset.mem_union_left _ haL))
    rcases Finset.mem_union.mp hamem with haC' | haR'
    · exact haC haC'
    · exact haR haR'
  have hn0 : ¬ τ.vars ⊆ τ.cond := fun h ↦
    haC (h (Finset.mem_union_left _ (Finset.mem_union_left _ haL)))
  have h12 : τ.vars ⊆ τ.cond ∪ τ.lhs ∪ τ.rhs := fun v hv ↦ by
    rw [CITriple.vars_def, Finset.mem_union, Finset.mem_union] at hv
    rw [Finset.mem_union, Finset.mem_union]
    tauto
  have hcard := card_identity_of_disjoint_sdiff hτd
  rw [CITriple.eval_def, condMutualInfo_def,
    Finset.union_comm τ.lhs τ.cond, Finset.union_comm τ.rhs τ.cond,
    show τ.lhs ∪ τ.rhs ∪ τ.cond = τ.cond ∪ τ.lhs ∪ τ.rhs by ac_rfl,
    subsetEntropyReal_parityMeasure hV (τ.cond ∪ τ.lhs),
    subsetEntropyReal_parityMeasure hV (τ.cond ∪ τ.rhs),
    subsetEntropyReal_parityMeasure hV (τ.cond ∪ τ.lhs ∪ τ.rhs),
    subsetEntropyReal_parityMeasure hV τ.cond,
    ite_eq_right hn1, ite_eq_right hn2, ite_eq_left h12, ite_eq_right hn0,
    cast_card_sub_one hV h12]
  calc
    ((τ.cond ∪ τ.lhs).card : ℝ) * Real.log 2 + ((τ.cond ∪ τ.rhs).card : ℝ) * Real.log 2 -
          (((τ.cond ∪ τ.lhs ∪ τ.rhs).card : ℝ) - 1) * Real.log 2 -
        (τ.cond.card : ℝ) * Real.log 2
        = (1 + (((τ.cond ∪ τ.lhs).card : ℝ) + (τ.cond ∪ τ.rhs).card -
            (τ.cond ∪ τ.lhs ∪ τ.rhs).card - τ.cond.card)) * Real.log 2 := by ring
    _ = Real.log 2 := by rw [hcard, add_zero, one_mul]

/-- If `gammaSet I ⊨_{EI} S ⇒ τ` and every antecedent `σ ∈ S` satisfies
`Disjoint (σ.lhs \ σ.cond) (σ.rhs \ σ.cond)`, then `τ` also satisfies
`Disjoint (τ.lhs \ τ.cond) (τ.rhs \ τ.cond)`. -/
theorem disjoint_sdiff_of_modelsEI_gammaSet {I : Type*} [DecidableEq I]
    {S : Finset (CITriple I)} {τ : CITriple I}
    (hSd : ∀ σ ∈ S, Disjoint (σ.lhs \ σ.cond) (σ.rhs \ σ.cond))
    (hEI : ModelsEI (gammaSet I) S τ) :
    Disjoint (τ.lhs \ τ.cond) (τ.rhs \ τ.cond) := by
  rw [Finset.disjoint_left]
  intro x hxL hxR
  rw [Finset.mem_sdiff] at hxL hxR
  let h : Finset I → ℝ := fun A ↦ if x ∈ A then 1 else 0
  have hh : h ∈ gammaSet I := by
    refine ⟨by simp [h], fun A B hAB ↦ ?_, fun A B ↦ ?_⟩
    · dsimp only [h]
      by_cases hxA : x ∈ A
      · simp [hxA, hAB hxA]
      · simp only [hxA, ↓reduceIte]; split_ifs <;> norm_num
    · dsimp only [h]
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  have heval : ∀ σ : CITriple I,
      σ.eval h = if x ∈ σ.lhs ∧ x ∈ σ.rhs ∧ x ∉ σ.cond then 1 else 0 := fun σ ↦ by
    rw [CITriple.eval_def, condMutualInfo_def]
    dsimp only [h]
    by_cases h1 : x ∈ σ.lhs <;> by_cases h2 : x ∈ σ.rhs <;> by_cases h3 : x ∈ σ.cond <;>
      simp [h1, h2, h3]
  have hS0 : ciSetEval h S = 0 := by
    rw [ciSetEval_def]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    rw [heval]
    refine ite_eq_right fun ⟨hl, hr, hc⟩ ↦ ?_
    exact Finset.disjoint_left.mp (hSd σ hσ)
      (Finset.mem_sdiff.mpr ⟨hl, hc⟩) (Finset.mem_sdiff.mpr ⟨hr, hc⟩)
  have hτ0 := hEI h hh hS0
  rw [heval] at hτ0
  simp [hxL.1, hxL.2, hxR.1] at hτ0

private lemma implicationCovers_of_finite {I : Type*} [Finite I] [DecidableEq I]
    {S : Finset (CITriple I)} {τ : CITriple I}
    (hτl : ¬ τ.lhs ⊆ τ.cond) (hτr : ¬ τ.rhs ⊆ τ.cond)
    (hSd : ∀ σ ∈ S, Disjoint (σ.lhs \ σ.cond) (σ.rhs \ σ.cond))
    (hEI : ModelsEI (gammaSet I) S τ) :
    ∃ σ ∈ S, τ.vars ⊆ σ.vars ∧ ¬ Disjoint τ.vars σ.lhs ∧ ¬ Disjoint τ.vars σ.rhs := by
  let _ : Fintype I := Fintype.ofFinite I
  have hτd : Disjoint (τ.lhs \ τ.cond) (τ.rhs \ τ.cond) :=
    disjoint_sdiff_of_modelsEI_gammaSet hSd hEI
  obtain ⟨a, haL, _⟩ := Finset.not_subset.mp hτl
  have hV : τ.vars.Nonempty := ⟨a, Finset.mem_union_left _ (Finset.mem_union_left _ haL)⟩
  by_contra hnone
  push Not at hnone
  let hP : Finset I → ℝ := subsetEntropyReal (parityMeasure τ.vars)
  have hhP : hP ∈ gammaSet I := isPolymatroidRank_parityMeasure τ.vars
  have hS0 : ciSetEval hP S = 0 := by
    rw [ciSetEval_def]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    have hfail : ¬ τ.vars ⊆ σ.vars ∨ Disjoint τ.vars σ.lhs ∨ Disjoint τ.vars σ.rhs := by
      by_cases hsub : τ.vars ⊆ σ.vars
      · by_cases hdl : Disjoint τ.vars σ.lhs
        · exact Or.inr (Or.inl hdl)
        · exact Or.inr (Or.inr (hnone σ hσ hsub hdl))
      · exact Or.inl hsub
    exact eval_parityMeasure_eq_zero hV (hSd σ hσ) hfail
  have hτ0 := hEI hP hhP hS0
  rw [eval_parityMeasure_self hτl hτr hτd] at hτ0
  exact (Real.log_pos one_lt_two).ne' hτ0

/-- **Repaired Covering Property of Exact Implication**:
if `τ` is nontrivial (`¬ τ.lhs ⊆ τ.cond`, `¬ τ.rhs ⊆ τ.cond`), every antecedent `σ ∈ S`
satisfies `Disjoint (σ.lhs \ σ.cond) (σ.rhs \ σ.cond)`, and `gammaSet I ⊨_{EI} S ⇒ τ`, then some
`σ ∈ S` covers `τ.vars` (`τ.vars ⊆ σ.vars`) and meets both `σ.lhs` and `σ.rhs`. -/
theorem implicationCovers {I : Type*} [DecidableEq I]
    {S : Finset (CITriple I)} {τ : CITriple I}
    (hτl : ¬ τ.lhs ⊆ τ.cond) (hτr : ¬ τ.rhs ⊆ τ.cond)
    (hSd : ∀ σ ∈ S, Disjoint (σ.lhs \ σ.cond) (σ.rhs \ σ.cond))
    (hEI : ModelsEI (gammaSet I) S τ) :
    ∃ σ ∈ S, τ.vars ⊆ σ.vars ∧ ¬ Disjoint τ.vars σ.lhs ∧ ¬ Disjoint τ.vars σ.rhs := by
  let U : Finset I := S.biUnion CITriple.vars ∪ τ.vars
  have hS_vars : ∀ σ ∈ S, σ.vars ⊆ U := fun σ hσ ↦
    (Finset.subset_biUnion_of_mem CITriple.vars hσ).trans Finset.subset_union_left
  have hτ_vars : τ.vars ⊆ U := Finset.subset_union_right
  have hEI' : ModelsEI (gammaSet ↥U) (S.image (CITriple.restrictSubtype U))
      (τ.restrictSubtype U) :=
    (modelsEI_gammaSet_restrict_iff U hS_vars hτ_vars).mp hEI
  have hτl' : ¬ (τ.restrictSubtype U).lhs ⊆ (τ.restrictSubtype U).cond := fun h ↦ by
    apply hτl
    intro x hx
    have hxU : x ∈ U := hτ_vars (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    have hx' : (⟨x, hxU⟩ : ↥U) ∈ (τ.restrictSubtype U).lhs := Finset.mem_subtype.mpr hx
    exact Finset.mem_subtype.mp (h hx')
  have hτr' : ¬ (τ.restrictSubtype U).rhs ⊆ (τ.restrictSubtype U).cond := fun h ↦ by
    apply hτr
    intro x hx
    have hxU : x ∈ U := hτ_vars (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have hx' : (⟨x, hxU⟩ : ↥U) ∈ (τ.restrictSubtype U).rhs := Finset.mem_subtype.mpr hx
    exact Finset.mem_subtype.mp (h hx')
  have hSd' : ∀ σ' ∈ S.image (CITriple.restrictSubtype U),
      Disjoint (σ'.lhs \ σ'.cond) (σ'.rhs \ σ'.cond) := by
    intro σ' hσ'
    rcases Finset.mem_image.mp hσ' with ⟨σ, hσ, rfl⟩
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rw [Finset.mem_sdiff] at hxL hxR
    exact Finset.disjoint_left.mp (hSd σ hσ)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_subtype.mp hxL.1,
        fun hxc ↦ hxL.2 (Finset.mem_subtype.mpr hxc)⟩)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_subtype.mp hxR.1,
        fun hxc ↦ hxR.2 (Finset.mem_subtype.mpr hxc)⟩)
  obtain ⟨σ', hσ', hcov, hdl, hdr⟩ :=
    implicationCovers_of_finite hτl' hτr' hSd' hEI'
  rcases Finset.mem_image.mp hσ' with ⟨σ, hσ, rfl⟩
  refine ⟨σ, hσ, ?_, ?_, ?_⟩
  · intro x hx
    have hxU : x ∈ U := hτ_vars hx
    have hx' : (⟨x, hxU⟩ : ↥U) ∈ (τ.restrictSubtype U).vars := by
      simp only [CITriple.vars_def, CITriple.restrictSubtype_def, Finset.mem_union,
        Finset.mem_subtype] at hx ⊢
      exact hx
    have hxσ' := hcov hx'
    simp only [CITriple.vars_def, CITriple.restrictSubtype_def, Finset.mem_union,
      Finset.mem_subtype] at hxσ' ⊢
    exact hxσ'
  · rw [Finset.not_disjoint_iff] at hdl ⊢
    rcases hdl with ⟨x, hxτ, hxσ⟩
    refine ⟨x.1, ?_, Finset.mem_subtype.mp hxσ⟩
    simp only [CITriple.vars_def, CITriple.restrictSubtype_def, Finset.mem_union,
      Finset.mem_subtype] at hxτ ⊢
    exact hxτ
  · rw [Finset.not_disjoint_iff] at hdr ⊢
    rcases hdr with ⟨x, hxτ, hxσ⟩
    refine ⟨x.1, ?_, Finset.mem_subtype.mp hxσ⟩
    simp only [CITriple.vars_def, CITriple.restrictSubtype_def, Finset.mem_union,
      Finset.mem_subtype] at hxτ ⊢
    exact hxτ

end ParityAndCovering

end Papers.arxiv_2105_14463

end
