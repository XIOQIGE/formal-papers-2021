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

public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Papers.arxiv_2107_11301.BijectionPentagon

/-!
# Valid 4-Tuples, Question-Mark Interior Formulas, Topmost Classes, and 2-Column Graphs

This module formalizes Subsection 4.12 of Eduardo Ochs,
*Each closure operator induces a topology and vice-versa ("version for children")*
(`arXiv:2107.11301v1`), including the formal proof of the source's unproved `TODO` statement
characterizing each Grothendieck fiber $J(u)$ as the topmost equivalence class of $j(u)$:

1. **Lower-set topological interior and question-mark formulas**: defines `lowerInterior A` via
   Mathlib's `Topology.WithLowerSet D` (open sets = lower sets), proves
   `u ∈ lowerInterior A ↔ Set.Iic u ⊆ A`, and establishes $S^* = \mathrm{Int}(Y^c \cup S) =
   \mathrm{Int}(Q \cup S)$ (`nucOfSet_eq_lowerInterior`, `nucOfSet_compl_eq_lowerInterior`).
2. **Question marks $Q$ and equivalence relations $\sim_Q$, $\sim_{\mathrm{nuc}}$**: defines
   `equivQ Q R S` ($R \setminus Q = S \setminus Q$), `equivNuc nuc R S` ($\mathrm{nuc}\, R =
   \mathrm{nuc}\, S$), and `setOfQuestionMarks nuc = (setOfNucleus nuc)ᶜ`, proving
   `equivQ_iff_nucOfSet_compl_eq` on all preorders and `equivQ_eq_equivNuc_iff` on well-founded
   partial orders: `equivQ Q` coincides with `equivNuc nuc` iff `Q = setOfQuestionMarks nuc`
   (equivalently `nuc = fun S ↦ lowerInterior (Q ∪ S)`).
3. **Topmost equivalence class theorem (`TODO`, ll. 4588–4593)**: defines `modalityEval j u` and
   `equivModalityAt j u` on $\Omega(u) = \mathsf{Set.Iic}({\downarrow}u)$, proves
   `modalityEval_top`, `modalityEval_le_modalityEval_top`, and proves that for every preorder `D`,
   $J(u) = [\top]_{\sim_{j(u)}}$ (`mem_grothendieckOfModality_iff_equivModalityAt_top`,
   `mem_grothendieck_iff_equivModalityAt_top`, `equivModalityAt_top_eq_coe_juPFilter`).
4. **Valid 4-tuples `(Y, nuc, J, j)`**: defines `IsValidFourTuple` together with canonical
   constructors from any corner (`isValidFourTuple_ofSet`, `isValidFourTuple_ofNucleus`,
   `isValidFourTuple_ofGrothendieck`, `isValidFourTuple_ofModality`) and mutual recovery of all
   edges and `Q = Yᶜ`.
5. **Two-column graphs (`TwoColumnVertex`, `TspecPAQ`, `ArtDecoN`)**: verifies both concrete
   2-column graph examples from §4.12 (`tspecPAQ`: `12^* = 23`, `34^* = 24^*`, `04^* ≠ 03^*`,
   `Y = {L1, R4, R6}`; `ArtDecoN`: valid 4-tuple with `Q = {L3, R2}`, `Y = {L1, L2, R1, R3}`, all
   six principal filters `⋀ J(u)`, and non-degeneracy `1_⊤ < J < Ω`).

## Main declarations

- `Papers.arxiv_2107_11301.lowerInterior`,
  `Papers.arxiv_2107_11301.nucOfSet_eq_lowerInterior`,
  `Papers.arxiv_2107_11301.nucOfSet_compl_eq_lowerInterior`
- `Papers.arxiv_2107_11301.equivQ`,
  `Papers.arxiv_2107_11301.equivNuc`,
  `Papers.arxiv_2107_11301.setOfQuestionMarks`,
  `Papers.arxiv_2107_11301.equivQ_iff_nucOfSet_compl_eq`,
  `Papers.arxiv_2107_11301.equivQ_eq_equivNuc_iff`
- `Papers.arxiv_2107_11301.modalityEval`,
  `Papers.arxiv_2107_11301.equivModalityAt`,
  `Papers.arxiv_2107_11301.mem_grothendieckOfModality_iff_equivModalityAt_top`,
  `Papers.arxiv_2107_11301.mem_grothendieck_iff_equivModalityAt_top`,
  `Papers.arxiv_2107_11301.equivModalityAt_top_eq_coe_juPFilter`
- `Papers.arxiv_2107_11301.IsValidFourTuple`,
  `Papers.arxiv_2107_11301.isValidFourTuple_iff_all`,
  `Papers.arxiv_2107_11301.TspecPAQ`,
  `Papers.arxiv_2107_11301.ArtDecoN`

## Source correspondence

- `2020clops-and-tops.tex` (`arXiv:2107.11301v1`):
  - §4.12 (`\label{SetD-4-uples}`, lines 4283–4594): `IsValidFourTuple`, `equivQ`, `equivNuc`,
    `lowerInterior`, `nucOfSet_compl_eq_lowerInterior`, `equivQ_eq_equivNuc_iff`,
    `mem_grothendieck_iff_equivModalityAt_top` (completing the `TODO` on ll. 4588–4593),
    `TspecPAQ`, `ArtDecoN`.

## Formalization notes

- The unproved `TODO` claim at ll. 4588–4593 of `2020clops-and-tops.tex` is proved for all
  preorders in `mem_grothendieckOfModality_iff_equivModalityAt_top` and
  `mem_grothendieck_iff_equivModalityAt_top`.
-/

@[expose] public section

namespace Papers.arxiv_2107_11301

open CategoryTheory ConcreteCategory Limits Opposite Topology

universe u

/-! ### 1. Lower-Set Topological Interior and Question-Mark Formula (`§4.12`) -/

section LowerInterior

variable {D : Type u} [Preorder D]

/-- Topological interior in the lower-set topology `Topology.WithLowerSet D`, packaged as a
`LowerSet D`. Open sets in `WithLowerSet D` are downward-closed sets, so `lowerInterior A` is
the largest lower set contained in `A : Set D`. -/
def lowerInterior (A : Set D) : LowerSet D where
  carrier := WithLowerSet.ofLowerSet '' interior (WithLowerSet.toLowerSet '' A)
  lower' := by
    intro a b hba ⟨x, hx, hxa⟩
    have hopen : IsOpen (interior (WithLowerSet.toLowerSet '' A)) := isOpen_interior
    rw [Topology.IsLowerSet.isOpen_iff_isLowerSet] at hopen
    rw [← hxa] at hba
    have hbx : WithLowerSet.toLowerSet b ≤ x :=
      WithLowerSet.ofLowerSet_le_iff.mp hba
    exact ⟨WithLowerSet.toLowerSet b, hopen hbx hx, rfl⟩

@[simp, grind =]
theorem mem_lowerInterior_iff {A : Set D} {u : D} :
    u ∈ lowerInterior A ↔ Set.Iic u ⊆ A := by
  change u ∈ WithLowerSet.ofLowerSet '' interior (WithLowerSet.toLowerSet '' A) ↔ _
  rw [Equiv.image_eq_preimage_symm]
  change WithLowerSet.toLowerSet u ∈ interior (WithLowerSet.toLowerSet '' A) ↔ Set.Iic u ⊆ A
  rw [mem_interior_iff_mem_nhds, Topology.IsLowerSet.nhds_eq_principal_Iic, Filter.mem_principal]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · rcases h (WithLowerSet.toLowerSet_le_iff.mpr hv) with ⟨w, hwA, hwv⟩
    exact (WithLowerSet.toLowerSet.injective hwv) ▸ hwA
  · exact ⟨WithLowerSet.ofLowerSet v, h (WithLowerSet.ofLowerSet_le_iff.mpr hv), rfl⟩

theorem lowerInterior_subset (A : Set D) : (lowerInterior A : Set D) ⊆ A :=
  fun _ hu ↦ (mem_lowerInterior_iff.mp hu) le_rfl

theorem lowerInterior_eq_of_isLowerSet (S : LowerSet D) :
    lowerInterior (S : Set D) = S := by
  refine SetLike.ext fun u ↦ ?_
  rw [mem_lowerInterior_iff]
  exact ⟨fun h ↦ h le_rfl, fun hu _ hvu ↦ S.lower hvu hu⟩

/-- **Formula `(Y ↦ nuc)` via topological interior (§4.12)**:
$S^* = \mathrm{Int}(\{ u \in D \mid u \in Y \to u \in S \}) = \mathrm{Int}(Y^c \cup S)$. -/
theorem nucOfSet_eq_lowerInterior (Y : Set D) (S : LowerSet D) :
    Pentagon.nucOfSet Y S = lowerInterior (Yᶜ ∪ (S : Set D)) := by
  refine SetLike.ext fun u ↦ ?_
  rw [Pentagon.mem_nucOfSet_iff, mem_lowerInterior_iff]
  refine ⟨fun h v hv ↦ ?_, fun h v ⟨hvu, hvY⟩ ↦ ?_⟩
  · by_cases hvY : v ∈ Y
    · exact Or.inr (h ⟨hv, hvY⟩)
    · exact Or.inl hvY
  · exact (h hvu).resolve_left (not_not.mpr hvY)

/-- **Formula `(Q ↦ nuc)` via topological interior (§4.12)**:
$S^* = \mathrm{Int}(Q \cup S)$ when `Q = Yᶜ`. -/
theorem nucOfSet_compl_eq_lowerInterior (Q : Set D) (S : LowerSet D) :
    Pentagon.nucOfSet Qᶜ S = lowerInterior (Q ∪ (S : Set D)) := by
  rw [nucOfSet_eq_lowerInterior, compl_compl]

/-- When `Y` happens to be a `LowerSet D`, `Pentagon.nucOfSet (Y : Set D) S` agrees with Heyting
implication `Y ⇨ S` in `LowerSet D`. -/
theorem nucOfSet_eq_himp (Y S : LowerSet D) :
    Pentagon.nucOfSet (Y : Set D) S = Y ⇨ S := by
  refine eq_of_forall_le_iff fun R ↦ ?_
  rw [le_himp_iff]
  refine ⟨fun h u ⟨huR, huY⟩ ↦ ?_, fun h u hu v ⟨hvu, hvY⟩ ↦ h ⟨R.lower hvu hu, hvY⟩⟩
  exact h huR ⟨le_rfl, huY⟩

end LowerInterior

/-! ### 2. Question Marks $Q$, Relations $\sim_Q$ and $\sim_{\mathrm{nuc}}$, and Equivalence -/

section QuestionMarksPreorder

variable {D : Type u} [Preorder D]

/-- Equivalence relation `equivQ Q` (`∼_Q`, §4.12) on `LowerSet D`: `R` and `S` become equal once
points in `Q` ("with question marks") are erased: `R \ Q = S \ Q`. -/
def equivQ (Q : Set D) (R S : LowerSet D) : Prop :=
  (R : Set D) \ Q = (S : Set D) \ Q

theorem equivQ_def (Q : Set D) (R S : LowerSet D) :
    equivQ Q R S = ((R : Set D) \ Q = (S : Set D) \ Q) := rfl

@[simp, grind =]
theorem equivQ_iff {Q : Set D} {R S : LowerSet D} :
    equivQ Q R S ↔ (R : Set D) \ Q = (S : Set D) \ Q := Iff.rfl

/-- `equivQ Q` expressed via `Y := Qᶜ`: `R ∩ Y = S ∩ Y`. -/
theorem equivQ_iff_inter_compl {Q : Set D} {R S : LowerSet D} :
    equivQ Q R S ↔ (R : Set D) ∩ Qᶜ = (S : Set D) ∩ Qᶜ := by
  simp only [equivQ_iff, Set.sdiff_eq]

/-- Equivalence relation `equivNuc nuc` (`∼_{nuc}`, §4.12) on `LowerSet D`: `nuc R = nuc S`. -/
def equivNuc (nuc : Nucleus (LowerSet D)) (R S : LowerSet D) : Prop :=
  nuc R = nuc S

theorem equivNuc_def (nuc : Nucleus (LowerSet D)) (R S : LowerSet D) :
    equivNuc nuc R S = (nuc R = nuc S) := rfl

@[simp, grind =]
theorem equivNuc_iff {nuc : Nucleus (LowerSet D)} {R S : LowerSet D} :
    equivNuc nuc R S ↔ nuc R = nuc S := Iff.rfl

/-- `equivQ Q` bundled as a `Setoid (LowerSet D)`. -/
def setoidQ (Q : Set D) : Setoid (LowerSet D) where
  r := equivQ Q
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- `equivNuc nuc` bundled as a `Setoid (LowerSet D)`. -/
def setoidNuc (nuc : Nucleus (LowerSet D)) : Setoid (LowerSet D) where
  r := equivNuc nuc
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Set of question marks `Q = (setOfNucleus nuc)ᶜ` recovered from a nucleus `nuc`. -/
def setOfQuestionMarks (nuc : Nucleus (LowerSet D)) : Set D :=
  (Pentagon.setOfNucleus nuc)ᶜ

@[simp, grind =]
theorem setOfQuestionMarks_compl (nuc : Nucleus (LowerSet D)) :
    (setOfQuestionMarks nuc)ᶜ = Pentagon.setOfNucleus nuc := compl_compl _

/-- For every preorder `D` and `Q : Set D`, `equivQ Q` equals `equivNuc (nucOfSet Qᶜ)`:
`R \ Q = S \ Q ↔ lowerInterior (Q ∪ R) = lowerInterior (Q ∪ S)`. -/
theorem equivQ_iff_nucOfSet_compl_eq (Q : Set D) (R S : LowerSet D) :
    equivQ Q R S ↔ equivNuc (Pentagon.nucOfSet Qᶜ) R S := by
  rw [equivQ_iff_inter_compl, equivNuc_iff]
  refine ⟨fun h ↦ SetLike.ext fun u ↦ ?_, fun h ↦ Set.ext fun u ↦ ?_⟩
  · simp only [Pentagon.mem_nucOfSet_iff]
    refine ⟨fun hsub v hv ↦ ?_, fun hsub v hv ↦ ?_⟩
    · have hv' : v ∈ (R : Set D) ∩ Qᶜ := ⟨hsub hv, hv.2⟩
      exact (h ▸ hv').1
    · have hv' : v ∈ (S : Set D) ∩ Qᶜ := ⟨hsub hv, hv.2⟩
      exact (h.symm ▸ hv').1
  · refine ⟨fun ⟨huR, huQ⟩ ↦ ⟨?_, huQ⟩, fun ⟨huS, huQ⟩ ↦ ⟨?_, huQ⟩⟩
    · have hmem : u ∈ Pentagon.nucOfSet Qᶜ R :=
        Pentagon.mem_nucOfSet_iff.mpr fun _ ⟨hvu, _⟩ ↦ R.lower hvu huR
      rw [h] at hmem
      exact (Pentagon.mem_nucOfSet_iff.mp hmem) ⟨le_rfl, huQ⟩
    · have hmem : u ∈ Pentagon.nucOfSet Qᶜ S :=
        Pentagon.mem_nucOfSet_iff.mpr fun _ ⟨hvu, _⟩ ↦ S.lower hvu huS
      rw [← h] at hmem
      exact (Pentagon.mem_nucOfSet_iff.mp hmem) ⟨le_rfl, huQ⟩

theorem equivQ_iff_lowerInterior_eq (Q : Set D) (R S : LowerSet D) :
    equivQ Q R S ↔ lowerInterior (Q ∪ (R : Set D)) = lowerInterior (Q ∪ (S : Set D)) := by
  rw [equivQ_iff_nucOfSet_compl_eq, equivNuc_iff,
    nucOfSet_compl_eq_lowerInterior, nucOfSet_compl_eq_lowerInterior]

end QuestionMarksPreorder

section QuestionMarksPartialOrder

variable {D : Type u} [PartialOrder D]

/-- Formula `(nuc ↦ Q)` (§4.12): on any partial order `D`, `u ∈ setOfQuestionMarks nuc` iff
`nuc (LowerSet.Iic u) = nuc (strictIic u)`. -/
@[simp, grind =]
theorem mem_setOfQuestionMarks_iff {nuc : Nucleus (LowerSet D)} {u : D} :
    u ∈ setOfQuestionMarks nuc ↔
      nuc (LowerSet.Iic u) = nuc (Pentagon.strictIic u) :=
  not_not

/-- If `equivQ Q` and `equivNuc nuc` coincide on a partial order `D`, then necessarily
`Q = setOfQuestionMarks nuc`. -/
theorem setOfQuestionMarks_eq_of_equivQ_eq_equivNuc {Q : Set D} {nuc : Nucleus (LowerSet D)}
    (h : ∀ R S : LowerSet D, equivQ Q R S ↔ equivNuc nuc R S) :
    Q = setOfQuestionMarks nuc := by
  ext u
  rw [mem_setOfQuestionMarks_iff, ← equivNuc_iff, ← h (LowerSet.Iic u) (Pentagon.strictIic u),
    equivQ_iff]
  refine ⟨fun hu ↦ Set.ext fun v ↦ ?_, fun heq ↦ ?_⟩
  · simp only [Set.mem_sdiff, SetLike.mem_coe, LowerSet.mem_Iic_iff, Pentagon.mem_strictIic_iff]
    exact ⟨fun ⟨hvu, hvQ⟩ ↦ ⟨lt_of_le_of_ne hvu fun heq ↦ hvQ (heq ▸ hu), hvQ⟩,
      fun ⟨hvu, hvQ⟩ ↦ ⟨le_of_lt hvu, hvQ⟩⟩
  · by_contra huQ
    have huL : u ∈ (LowerSet.Iic u : Set D) \ Q := ⟨LowerSet.mem_Iic_iff.mpr le_rfl, huQ⟩
    have huS : u ∈ (Pentagon.strictIic u : Set D) \ Q := heq ▸ huL
    exact lt_irrefl u huS.1

end QuestionMarksPartialOrder

section QuestionMarksWellFounded

variable {D : Type u} [PartialOrder D] [WellFoundedLT D]

/-- **Characterization of associated question marks (§4.12)**: on any well-founded partial order
`D`, `Q` is associated to `nuc` (`(∼_Q) = (∼_{nuc})`) iff `Q = setOfQuestionMarks nuc`
(equivalently `nuc = nucOfSet Qᶜ`, equivalently `∀ S, nuc S = lowerInterior (Q ∪ S)`). -/
theorem equivQ_eq_equivNuc_iff {Q : Set D} {nuc : Nucleus (LowerSet D)} :
    (∀ R S : LowerSet D, equivQ Q R S ↔ equivNuc nuc R S) ↔ Q = setOfQuestionMarks nuc := by
  refine ⟨setOfQuestionMarks_eq_of_equivQ_eq_equivNuc, fun hQ R S ↦ ?_⟩
  have hnuc : nuc = Pentagon.nucOfSet Qᶜ := by
    rw [hQ, setOfQuestionMarks_compl, Pentagon.nucOfSet_setOfNucleus]
  rw [equivQ_iff_nucOfSet_compl_eq, hnuc]

theorem equivQ_eq_equivNuc_iff_eq_nucOfSet {Q : Set D} {nuc : Nucleus (LowerSet D)} :
    (∀ R S : LowerSet D, equivQ Q R S ↔ equivNuc nuc R S) ↔ nuc = Pentagon.nucOfSet Qᶜ := by
  rw [equivQ_eq_equivNuc_iff]
  refine ⟨fun hQ ↦ ?_, fun hnuc ↦ ?_⟩
  · rw [hQ, setOfQuestionMarks_compl, Pentagon.nucOfSet_setOfNucleus]
  · ext u
    rw [mem_setOfQuestionMarks_iff, hnuc, ← not_iff_not]
    change u ∈ Qᶜ ↔ u ∈ Pentagon.setOfNucleus (Pentagon.nucOfSet Qᶜ)
    rw [Pentagon.setOfNucleus_nucOfSet]

theorem equivQ_eq_equivNuc_iff_eq_lowerInterior {Q : Set D} {nuc : Nucleus (LowerSet D)} :
    (∀ R S : LowerSet D, equivQ Q R S ↔ equivNuc nuc R S) ↔
      ∀ S : LowerSet D, nuc S = lowerInterior (Q ∪ (S : Set D)) := by
  rw [equivQ_eq_equivNuc_iff_eq_nucOfSet]
  refine ⟨fun h S ↦ by rw [h, nucOfSet_compl_eq_lowerInterior], fun h ↦ Nucleus.ext fun S ↦ ?_⟩
  rw [h S, nucOfSet_compl_eq_lowerInterior]

end QuestionMarksWellFounded

/-! ### 3. Topmost `j(u)`-Equivalence Class Theorem (`TODO`, ll. 4588–4593) -/

section TopmostEquivalenceClass

variable {D : Type u} [Preorder D]

/-- Component evaluation $j(u) : \Omega(u) \to \Omega(u)$ of a Lawvere–Tierney modality `j` on
`posetSubsetPresheafClassifier D`. -/
def modalityEval (j : Subobject.LawvereTierneyModality (posetSubsetPresheafClassifier D))
    (u : D) (R : Set.Iic (LowerSet.Iic u)) : Set.Iic (LowerSet.Iic u) :=
  (j.hom.app (OrderDual.toDual u) ⟨R, trivial⟩).1

theorem modalityEval_def (j : Subobject.LawvereTierneyModality (posetSubsetPresheafClassifier D))
    (u : D) (R : Set.Iic (LowerSet.Iic u)) :
    modalityEval j u R = (j.hom.app (OrderDual.toDual u) ⟨R, trivial⟩).1 := rfl

/-- Kernel equivalence relation `∼_{j(u)}` on $\Omega(u) = \mathsf{Set.Iic}({\downarrow}u)$:
`R ∼_{j(u)} S ↔ j(u)(R) = j(u)(S)`. -/
def equivModalityAt (j : Subobject.LawvereTierneyModality (posetSubsetPresheafClassifier D))
    (u : D) (R S : Set.Iic (LowerSet.Iic u)) : Prop :=
  modalityEval j u R = modalityEval j u S

theorem equivModalityAt_def
    (j : Subobject.LawvereTierneyModality (posetSubsetPresheafClassifier D))
    (u : D) (R S : Set.Iic (LowerSet.Iic u)) :
    equivModalityAt j u R S = (modalityEval j u R = modalityEval j u S) := rfl

@[simp, grind =]
theorem equivModalityAt_iff
    {j : Subobject.LawvereTierneyModality (posetSubsetPresheafClassifier D)}
    {u : D} {R S : Set.Iic (LowerSet.Iic u)} :
    equivModalityAt j u R S ↔ modalityEval j u R = modalityEval j u S := Iff.rfl

/-- `equivModalityAt j u` bundled as a `Setoid (Set.Iic (LowerSet.Iic u))`. -/
def setoidModalityAt (j : Subobject.LawvereTierneyModality (posetSubsetPresheafClassifier D))
    (u : D) : Setoid (Set.Iic (LowerSet.Iic u)) where
  r := equivModalityAt j u
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- `j(u)(⊤) = ⊤` (`j(u)({\downarrow}u) = {\downarrow}u`), from `LT1` (`truth_comp`). -/
@[simp]
theorem modalityEval_top (j : Subobject.LawvereTierneyModality (posetSubsetPresheafClassifier D))
    (u : D) :
    modalityEval j u (⊤ : Set.Iic (LowerSet.Iic u)) = ⊤ := by
  have ht := ConcreteCategory.congr_hom (NatTrans.congr_app j.truth_comp (OrderDual.toDual u))
    (posetTruthSection D u)
  exact Subtype.ext (congrArg (fun t : (posetOmegaObj D).toFunctor.obj (OrderDual.toDual u) ↦
    t.1.1) ht)

/-- Every value `j(u)(R)` lies below `j(u)(⊤) = ⊤`, making `[⊤]_{∼_{j(u)}}` the topmost
equivalence class of `j(u)`. -/
theorem modalityEval_le_modalityEval_top
    (j : Subobject.LawvereTierneyModality (posetSubsetPresheafClassifier D))
    (u : D) (R : Set.Iic (LowerSet.Iic u)) :
    modalityEval j u R ≤ modalityEval j u (⊤ : Set.Iic (LowerSet.Iic u)) := by
  rw [modalityEval_top]
  exact le_top

/-- **Proof of the paper's `TODO` theorem (ll. 4588–4593)**:
for every preorder `D`, every Lawvere–Tierney modality `j`, and every `u : D`, the fiber `J(u)` of
`J := grothendieckOfModality j` is exactly the topmost `j(u)`-equivalence class `[⊤]_{∼_{j(u)}}`. -/
theorem mem_grothendieckOfModality_iff_equivModalityAt_top
    (j : Subobject.LawvereTierneyModality (posetSubsetPresheafClassifier D))
    (u : D) (R : Set.Iic (LowerSet.Iic u)) :
    R ∈ (Pentagon.grothendieckOfModality j).subfunctor.obj (OrderDual.toDual u) ↔
      equivModalityAt j u R ⊤ := by
  rw [Pentagon.mem_grothendieckOfModality_iff, equivModalityAt_iff, modalityEval_top,
    modalityEval_def]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

/-- Same characterization starting from any `J : PosetGrothendieckSubfunctor D` and
`j := modalityOfGrothendieck J`. -/
theorem mem_grothendieck_iff_equivModalityAt_top (J : PosetGrothendieckSubfunctor D)
    (u : D) (R : Set.Iic (LowerSet.Iic u)) :
    R ∈ J.subfunctor.obj (OrderDual.toDual u) ↔
      equivModalityAt (Pentagon.modalityOfGrothendieck J) u R ⊤ := by
  have h := mem_grothendieckOfModality_iff_equivModalityAt_top
    (Pentagon.modalityOfGrothendieck J) u R
  rwa [Pentagon.grothendieckOfModality_modalityOfGrothendieck] at h

/-- Same characterization in terms of `modalityOfNucleus nuc` and `grothendieckOfNucleus nuc`. -/
theorem mem_grothendieckOfNucleus_iff_equivModalityAt_top (nuc : Nucleus (LowerSet D))
    (u : D) (R : Set.Iic (LowerSet.Iic u)) :
    R ∈ (Pentagon.grothendieckOfNucleus nuc).subfunctor.obj (OrderDual.toDual u) ↔
      equivModalityAt (Pentagon.modalityOfNucleus nuc) u R ⊤ := by
  rw [Pentagon.conjecture_4_11_1 nuc]
  exact mem_grothendieck_iff_equivModalityAt_top (Pentagon.grothendieckOfNucleus nuc) u R

/-- Explicit set identity identifying the filter `J.juPFilter u` with `{ R | R ∼_{j(u)} ⊤ }`. -/
theorem equivModalityAt_top_eq_coe_juPFilter (J : PosetGrothendieckSubfunctor D) (u : D) :
    { R : Set.Iic (LowerSet.Iic u) | equivModalityAt (Pentagon.modalityOfGrothendieck J) u R ⊤ } =
      (J.juPFilter u : Set (Set.Iic (LowerSet.Iic u))) :=
  Set.ext fun R ↦ (mem_grothendieck_iff_equivModalityAt_top J u R).symm

/-- `Quotient` descent of `modalityEval j u` identifying `Quotient (setoidModalityAt j u)`
injectively with the image of `j(u)`, where `Quotient.mk' ⊤` maps to `⊤` and has preimage
`(grothendieckOfModality j).subfunctor.obj (toDual u)`. -/
def modalityQuotientMap
    (j : Subobject.LawvereTierneyModality (posetSubsetPresheafClassifier D)) (u : D) :
    Quotient (setoidModalityAt j u) → Set.Iic (LowerSet.Iic u) :=
  Quotient.lift (modalityEval j u) fun _ _ h ↦ h

theorem modalityQuotientMap_injective
    (j : Subobject.LawvereTierneyModality (posetSubsetPresheafClassifier D)) (u : D) :
    Function.Injective (modalityQuotientMap j u) := by
  rintro ⟨a⟩ ⟨b⟩ h
  exact Quotient.sound h

@[simp]
theorem modalityQuotientMap_mk_top
    (j : Subobject.LawvereTierneyModality (posetSubsetPresheafClassifier D)) (u : D) :
    modalityQuotientMap j u (Quotient.mk (setoidModalityAt j u) ⊤) = ⊤ :=
  modalityEval_top j u

theorem mem_grothendieckOfModality_iff_quotient_eq_top
    (j : Subobject.LawvereTierneyModality (posetSubsetPresheafClassifier D))
    (u : D) (R : Set.Iic (LowerSet.Iic u)) :
    R ∈ (Pentagon.grothendieckOfModality j).subfunctor.obj (OrderDual.toDual u) ↔
      Quotient.mk (setoidModalityAt j u) R = Quotient.mk (setoidModalityAt j u) ⊤ := by
  rw [mem_grothendieckOfModality_iff_equivModalityAt_top]
  exact ⟨fun h ↦ Quotient.sound h, fun h ↦ Quotient.exact h⟩

end TopmostEquivalenceClass

/-! ### 4. Valid 4-Tuples `(Y, nuc, J, j)` (`\FourUple`, §4.12) -/

section ValidFourTuples

/-- A 4-tuple `(Y, nuc, J, j)` on a preorder `D` is valid (`\FourUple`, §4.12) when `nuc` is
generated by `Y` (`nuc = nucOfSet Y`), `J = grothendieckOfNucleus nuc`, and
`j = modalityOfNucleus nuc`. -/
def IsValidFourTuple {D : Type u} [Preorder D] (Y : Set D) (nuc : Nucleus (LowerSet D))
    (J : PosetGrothendieckSubfunctor D)
    (j : Subobject.LawvereTierneyModality (posetSubsetPresheafClassifier D)) : Prop :=
  nuc = Pentagon.nucOfSet Y ∧
    J = Pentagon.grothendieckOfNucleus nuc ∧
    j = Pentagon.modalityOfNucleus nuc

section Preorder

variable {D : Type u} [Preorder D]

/-- Constructing a valid 4-tuple directly from a point subset `Y : Set D`. -/
theorem isValidFourTuple_ofSet (Y : Set D) :
    IsValidFourTuple Y (Pentagon.nucOfSet Y) (Pentagon.grothendieckOfSet Y)
      (Pentagon.modalityOfNucleus (Pentagon.nucOfSet Y)) :=
  ⟨rfl, (Pentagon.grothendieckOfNucleus_nucOfSet Y).symm, rfl⟩

/-- Every valid 4-tuple satisfies all remaining forward edges around the square:
`J = grothendieckOfSet Y`, `nuc = nucleusOfGrothendieck J`, `j = modalityOfGrothendieck J`,
`J = grothendieckOfModality j`, and `(∼_{Yᶜ}) = (∼_{nuc})`. -/
theorem isValidFourTuple_forward_edges {Y : Set D} {nuc : Nucleus (LowerSet D)}
    {J : PosetGrothendieckSubfunctor D}
    {j : Subobject.LawvereTierneyModality (posetSubsetPresheafClassifier D)}
    (h : IsValidFourTuple Y nuc J j) :
    J = Pentagon.grothendieckOfSet Y ∧
      nuc = Pentagon.nucleusOfGrothendieck J ∧
      j = Pentagon.modalityOfGrothendieck J ∧
      J = Pentagon.grothendieckOfModality j ∧
      (∀ R S : LowerSet D, equivQ Yᶜ R S ↔ equivNuc nuc R S) := by
  rcases h with ⟨hnuc, hJ, hj⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hJ, hnuc, Pentagon.grothendieckOfNucleus_nucOfSet]
  · rw [hJ, Pentagon.nucleusOfGrothendieck_grothendieckOfNucleus]
  · rw [hj, hJ, Pentagon.conjecture_4_11_1]
  · rw [hj, hJ, Pentagon.conjecture_4_11_1, Pentagon.grothendieckOfModality_modalityOfGrothendieck]
  · intro R S; rw [hnuc, equivQ_iff_nucOfSet_compl_eq, compl_compl]

end Preorder

section PartialOrder

variable {D : Type u} [PartialOrder D]

/-- **All arrows around `\FourUple` hold iff `IsValidFourTuple Y nuc J j` (§4.12)**. -/
theorem isValidFourTuple_iff_all {Y : Set D} {nuc : Nucleus (LowerSet D)}
    {J : PosetGrothendieckSubfunctor D}
    {j : Subobject.LawvereTierneyModality (posetSubsetPresheafClassifier D)} :
    IsValidFourTuple Y nuc J j ↔
      (nuc = Pentagon.nucOfSet Y ∧ Y = Pentagon.setOfNucleus nuc ∧
        J = Pentagon.grothendieckOfSet Y ∧ Y = Pentagon.setOfGrothendieck J ∧
        J = Pentagon.grothendieckOfNucleus nuc ∧ nuc = Pentagon.nucleusOfGrothendieck J ∧
        J = Pentagon.grothendieckOfModality j ∧ j = Pentagon.modalityOfGrothendieck J ∧
        j = Pentagon.modalityOfNucleus nuc) := by
  refine ⟨fun h ↦ ?_, fun ⟨hnuc, _, _, _, hJ, _, _, _, hj⟩ ↦ ⟨hnuc, hJ, hj⟩⟩
  obtain ⟨hJY, hnucJ, hjJ, hJj, _⟩ := isValidFourTuple_forward_edges h
  refine ⟨h.1, ?_, hJY, ?_, h.2.1, hnucJ, hJj, hjJ, h.2.2⟩
  · rw [h.1, Pentagon.setOfNucleus_nucOfSet]
  · rw [hJY, Pentagon.setOfGrothendieck_grothendieckOfSet]

end PartialOrder

section WellFoundedPartialOrder

variable {D : Type u} [PartialOrder D] [WellFoundedLT D]

/-- Constructing the unique valid 4-tuple determined by a nucleus `nuc`. -/
theorem isValidFourTuple_ofNucleus (nuc : Nucleus (LowerSet D)) :
    IsValidFourTuple (Pentagon.setOfNucleus nuc) nuc (Pentagon.grothendieckOfNucleus nuc)
      (Pentagon.modalityOfNucleus nuc) :=
  ⟨(Pentagon.nucOfSet_setOfNucleus nuc).symm, rfl, rfl⟩

/-- Constructing the unique valid 4-tuple determined by a Grothendieck subfunctor `J`. -/
theorem isValidFourTuple_ofGrothendieck (J : PosetGrothendieckSubfunctor D) :
    IsValidFourTuple (Pentagon.setOfGrothendieck J) (Pentagon.nucleusOfGrothendieck J) J
      (Pentagon.modalityOfGrothendieck J) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Pentagon.setOfNucleus_nucleusOfGrothendieck, Pentagon.nucOfSet_setOfNucleus]
  · rw [Pentagon.grothendieckOfNucleus_nucleusOfGrothendieck]
  · rw [Pentagon.conjecture_4_11_1, Pentagon.grothendieckOfNucleus_nucleusOfGrothendieck]

/-- Constructing the unique valid 4-tuple determined by a Lawvere–Tierney modality `j`. -/
theorem isValidFourTuple_ofModality
    (j : Subobject.LawvereTierneyModality (posetSubsetPresheafClassifier D)) :
    IsValidFourTuple (Pentagon.setOfGrothendieck (Pentagon.grothendieckOfModality j))
      (Pentagon.nucleusOfGrothendieck (Pentagon.grothendieckOfModality j))
      (Pentagon.grothendieckOfModality j) j := by
  have h := isValidFourTuple_ofGrothendieck (Pentagon.grothendieckOfModality j)
  rwa [Pentagon.modalityOfGrothendieck_grothendieckOfModality] at h

end WellFoundedPartialOrder

end ValidFourTuples

/-! ### 5. Two-Column Graphs and Concrete §4.12 Witnesses (`TspecPAQ`, `ArtDecoN`) -/

section TwoColumnPosets

/-- Vertices of a 2-column graph with `m` left vertices (`L 0, ..., L (m-1)`) and `n` right
vertices (`R 0, ..., R (n-1)`). -/
abbrev TwoColumnVertex (m n : ℕ) : Type := Fin m ⊕ Fin n

/-- Edge relation generating the preorder of a 2-column graph `(m, n, lToR, rToL)`:
column chains (`L_a → L_{a+1}`, `R_b → R_{b+1}` upward in ≤) plus diagonal arrows
`lToR a b` (`R_b ≤ L_a`, `L_a → R_b`) and `rToL b a` (`L_a ≤ R_b`, `R_b → L_a`). -/
inductive TwoColumnStep {m n : ℕ} (lToR : Fin m → Fin n → Bool)
    (rToL : Fin n → Fin m → Bool) : TwoColumnVertex m n → TwoColumnVertex m n → Prop
  | left_le {a₁ a₂ : Fin m} (h : a₁ ≤ a₂) : TwoColumnStep lToR rToL (Sum.inl a₁) (Sum.inl a₂)
  | right_le {b₁ b₂ : Fin n} (h : b₁ ≤ b₂) : TwoColumnStep lToR rToL (Sum.inr b₁) (Sum.inr b₂)
  | r_le_l {a : Fin m} {b : Fin n} (h : lToR a b = true) :
      TwoColumnStep lToR rToL (Sum.inr b) (Sum.inl a)
  | l_le_r {b : Fin n} {a : Fin m} (h : rToL b a = true) :
      TwoColumnStep lToR rToL (Sum.inl a) (Sum.inr b)

/-- Preorder generated by the reflexive-transitive closure of `TwoColumnStep lToR rToL`. -/
@[instance_reducible]
def twoColumnPreorder {m n : ℕ} (lToR : Fin m → Fin n → Bool)
    (rToL : Fin n → Fin m → Bool) : Preorder (TwoColumnVertex m n) where
  le x y := Relation.ReflTransGen (TwoColumnStep lToR rToL) x y
  lt x y := Relation.ReflTransGen (TwoColumnStep lToR rToL) x y ∧
    ¬ Relation.ReflTransGen (TwoColumnStep lToR rToL) y x
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  lt_iff_le_not_ge _ _ := Iff.rfl

/-! #### Example 1: Ochs's `tspec_PAQ` (`"46; 11 22 34 45, 25"`, `".???"`, `"???.?."`) -/

/-- Vertices of Ochs's `((P, A), Q)` 2-column graph (`4` left points, `6` right points,
ll. 4318–4390). -/
inductive TspecPAQ : Type
  | /-- Left vertex $1\underline{\;}$. -/ L1
  | /-- Left vertex $2\underline{\;}$. -/ L2
  | /-- Left vertex $3\underline{\;}$. -/ L3
  | /-- Left vertex $4\underline{\;}$. -/ L4
  | /-- Right vertex $\underline{\;}1$. -/ R1
  | /-- Right vertex $\underline{\;}2$. -/ R2
  | /-- Right vertex $\underline{\;}3$. -/ R3
  | /-- Right vertex $\underline{\;}4$. -/ R4
  | /-- Right vertex $\underline{\;}5$. -/ R5
  | /-- Right vertex $\underline{\;}6$. -/ R6
  deriving DecidableEq, Repr

namespace TspecPAQ

/-- Height rank function witnessing acyclicity of `TspecPAQ`. -/
def rank : TspecPAQ → ℕ
  | .R1 => 0
  | .L1 | .R2 => 1
  | .L2 | .R3 => 2
  | .R4 => 3
  | .L3 | .R5 => 4
  | .L4 | .R6 => 5

/-- Decidable transitive order test for `"46; 11 22 34 45, 25"`. -/
def leBool : TspecPAQ → TspecPAQ → Bool
  | x, .L4 => x != .R6
  | x, .L3 => x == .L1 || x == .L2 || x == .L3 || x == .R1 || x == .R2 || x == .R3 || x == .R4
  | x, .L2 => x == .L1 || x == .L2 || x == .R1 || x == .R2
  | x, .L1 => x == .L1 || x == .R1
  | x, .R6 => x != .L3 && x != .L4
  | x, .R5 => x == .L1 || x == .L2 || x == .R1 || x == .R2 || x == .R3 || x == .R4 || x == .R5
  | x, .R4 => x == .R1 || x == .R2 || x == .R3 || x == .R4
  | x, .R3 => x == .R1 || x == .R2 || x == .R3
  | x, .R2 => x == .R1 || x == .R2
  | x, .R1 => x == .R1

/-- Partial order instance on `TspecPAQ`. -/
instance instPartialOrder : PartialOrder TspecPAQ where
  le x y := leBool x y = true
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Computable decidability of `(· ≤ ·)` on `TspecPAQ`. -/
instance instDecidableRelLE : DecidableRel ((· ≤ ·) : TspecPAQ → TspecPAQ → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Strict monotonicity of `rank`, certifying acyclicity of `TspecPAQ`. -/
theorem rank_lt_of_lt {x y : TspecPAQ} (h : x < y) : rank x < rank y := by
  rw [lt_iff_le_not_ge] at h
  revert h; cases x <;> cases y <;> decide

/-- Explicit `Fintype` instance on `TspecPAQ`. -/
instance instFintype : Fintype TspecPAQ where
  elems := {.L1, .L2, .L3, .L4, .R1, .R2, .R3, .R4, .R5, .R6}
  complete x := by cases x <;> decide

/-- `TspecPAQ` has `10` vertices (`4 + 6`). -/
theorem card_tspecPAQ : Fintype.card TspecPAQ = 10 := rfl

/-- Left-to-right diagonal arrow table for `"46; 11 22 34 45, 25"` (`R_b ≤ L_a`). -/
def lToR : Fin 4 → Fin 6 → Bool
  | 0, 0 | 1, 1 | 2, 3 | 3, 4 => true
  | _, _ => false

/-- Right-to-left diagonal arrow table for `"46; 11 22 34 45, 25"` (`L_a ≤ R_b`). -/
def rToL : Fin 6 → Fin 4 → Bool
  | 4, 1 => true
  | _, _ => false

/-- Vertex map from `TspecPAQ` to `TwoColumnVertex 4 6`. -/
def toTwoColumn : TspecPAQ → TwoColumnVertex 4 6
  | .L1 => Sum.inl 0 | .L2 => Sum.inl 1 | .L3 => Sum.inl 2 | .L4 => Sum.inl 3
  | .R1 => Sum.inr 0 | .R2 => Sum.inr 1 | .R3 => Sum.inr 2 | .R4 => Sum.inr 3
  | .R5 => Sum.inr 4 | .R6 => Sum.inr 5

/-- Inverse vertex map from `TwoColumnVertex 4 6` to `TspecPAQ`. -/
def ofTwoColumn : TwoColumnVertex 4 6 → TspecPAQ
  | Sum.inl 0 => .L1 | Sum.inl 1 => .L2 | Sum.inl 2 => .L3 | Sum.inl 3 => .L4
  | Sum.inr 0 => .R1 | Sum.inr 1 => .R2 | Sum.inr 2 => .R3 | Sum.inr 3 => .R4
  | Sum.inr 4 => .R5 | Sum.inr 5 => .R6

theorem ofTwoColumn_toTwoColumn (x : TspecPAQ) : ofTwoColumn (toTwoColumn x) = x := by
  cases x <;> rfl

/-- Certification that `TspecPAQ` equals the reflexive-transitive closure `twoColumnPreorder` of
`"46; 11 22 34 45, 25"`. -/
theorem le_iff_twoColumnPreorder (x y : TspecPAQ) :
    x ≤ y ↔ (twoColumnPreorder lToR rToL).le (toTwoColumn x) (toTwoColumn y) := by
  constructor
  · intro hxy
    have hL : ∀ a₁ a₂ : Fin 4, a₁ ≤ a₂ →
        Relation.ReflTransGen (TwoColumnStep lToR rToL) (Sum.inl a₁) (Sum.inl a₂) :=
      fun _ _ h ↦ Relation.ReflTransGen.single (.left_le h)
    have hR : ∀ b₁ b₂ : Fin 6, b₁ ≤ b₂ →
        Relation.ReflTransGen (TwoColumnStep lToR rToL) (Sum.inr b₁) (Sum.inr b₂) :=
      fun _ _ h ↦ Relation.ReflTransGen.single (.right_le h)
    have hRL : ∀ (b : Fin 6) (a : Fin 4) (b₀ : Fin 6), lToR a b₀ = true → b ≤ b₀ →
        Relation.ReflTransGen (TwoColumnStep lToR rToL) (Sum.inr b) (Sum.inl a) :=
      fun b _ b₀ hdiag hb ↦ (hR b b₀ hb).trans (Relation.ReflTransGen.single (.r_le_l hdiag))
    have hLR : ∀ (a : Fin 4) (b : Fin 6), a ≤ 1 → 4 ≤ b →
        Relation.ReflTransGen (TwoColumnStep lToR rToL) (Sum.inl a) (Sum.inr b) :=
      fun a b ha hb ↦
        (hL a 1 ha).trans ((Relation.ReflTransGen.single (.l_le_r rfl)).trans (hR 4 b hb))
    cases x <;> cases y <;>
      first
      | exact absurd hxy (by decide)
      | (refine hL _ _ ?_; decide)
      | (refine hR _ _ ?_; decide)
      | (refine hRL _ _ 0 rfl ?_; decide)
      | (refine hRL _ _ 1 rfl ?_; decide)
      | (refine hRL _ _ 3 rfl ?_; decide)
      | (refine hRL _ _ 4 rfl ?_; decide)
      | (refine hLR _ _ ?_ ?_ <;> decide)
  · intro h
    have hstep_le : ∀ {u v : TwoColumnVertex 4 6}, TwoColumnStep lToR rToL u v →
        ofTwoColumn u ≤ ofTwoColumn v := by
      have h1 : ∀ a₁ a₂ : Fin 4, a₁ ≤ a₂ →
          ofTwoColumn (Sum.inl a₁) ≤ ofTwoColumn (Sum.inl a₂) := by decide
      have h2 : ∀ b₁ b₂ : Fin 6, b₁ ≤ b₂ →
          ofTwoColumn (Sum.inr b₁) ≤ ofTwoColumn (Sum.inr b₂) := by decide
      have h3 : ∀ (a : Fin 4) (b : Fin 6), lToR a b = true →
          ofTwoColumn (Sum.inr b) ≤ ofTwoColumn (Sum.inl a) := by decide
      have h4 : ∀ (b : Fin 6) (a : Fin 4), rToL b a = true →
          ofTwoColumn (Sum.inl a) ≤ ofTwoColumn (Sum.inr b) := by decide
      rintro u v (⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩)
      · exact h1 _ _ h
      · exact h2 _ _ h
      · exact h3 _ _ h
      · exact h4 _ _ h
    have hgen : ∀ {u v : TwoColumnVertex 4 6},
        Relation.ReflTransGen (TwoColumnStep lToR rToL) u v →
        ofTwoColumn u ≤ ofTwoColumn v := by
      intro u v huv
      induction huv with
      | refl => exact le_rfl
      | tail _ hs ih => exact ih.trans (hstep_le hs)
    rw [← ofTwoColumn_toTwoColumn x, ← ofTwoColumn_toTwoColumn y]
    exact hgen h

/-- Construct a `LowerSet TspecPAQ` from a downward-closed `Finset TspecPAQ`. -/
def ofFinset (s : Finset TspecPAQ)
    (hs : ∀ a ∈ s, ∀ b : TspecPAQ, b ≤ a → b ∈ s := by decide) : LowerSet TspecPAQ :=
  ⟨(s : Set TspecPAQ), fun a b hba ha ↦ hs a ha b hba⟩

@[simp]
theorem mem_ofFinset_iff {s : Finset TspecPAQ}
    {hs : ∀ a ∈ s, ∀ b : TspecPAQ, b ≤ a → b ∈ s} {x : TspecPAQ} :
    x ∈ ofFinset s hs ↔ x ∈ s := Iff.rfl

/-- Question-mark subset `Q = {L2, L3, L4, R1, R2, R3, R5}` (`".???", "???.?."`). -/
def qSet : Set TspecPAQ :=
  ({.L2, .L3, .L4, .R1, .R2, .R3, .R5} : Finset TspecPAQ)

/-- Relevant-point complement `Y = Qᶜ = {L1, R4, R6}` (`RelevantPoints` ll. 4396–4402). -/
def ySet : Set TspecPAQ :=
  ({.L1, .R4, .R6} : Finset TspecPAQ)

theorem ySet_eq_compl_qSet : ySet = qSetᶜ := by
  ext x; simp only [ySet, qSet, Set.mem_compl_iff, Finset.mem_coe]; revert x; decide

theorem qSet_eq_compl_ySet : qSet = ySetᶜ := by
  rw [ySet_eq_compl_qSet, compl_compl]

/-- Pile `12 = {L1, R1, R2}`. -/
def p12 : LowerSet TspecPAQ := ofFinset {.L1, .R1, .R2}

/-- Pile `23 = {L1, L2, R1, R2, R3}`. -/
def p23 : LowerSet TspecPAQ := ofFinset {.L1, .L2, .R1, .R2, .R3}

/-- Pile `03 = {R1, R2, R3}` (`= ↓^∘ _4`). -/
def p03 : LowerSet TspecPAQ := ofFinset {.R1, .R2, .R3}

/-- Pile `04 = {R1, R2, R3, R4}` (`= ↓_4`). -/
def p04 : LowerSet TspecPAQ := ofFinset {.R1, .R2, .R3, .R4}

/-- Pile `24 = {L1, L2, R1, R2, R3, R4}` (`= ↓^∘ 3_`). -/
def p24 : LowerSet TspecPAQ := ofFinset {.L1, .L2, .R1, .R2, .R3, .R4}

/-- Pile `34 = {L1, L2, L3, R1, R2, R3, R4}` (`= ↓3_`). -/
def p34 : LowerSet TspecPAQ := ofFinset {.L1, .L2, .L3, .R1, .R2, .R3, .R4}

/-- Verification of Ochs's §4.12 calculations on `tspec_PAQ`:
`12^* = Int(Q ∪ 12) = 23`, `34^* = 24^*` (so `3_ ∈ Q`), and `04^* ≠ 03^*` (so `_4 ∈ Y`),
plus exact recovery `setOfQuestionMarks (nucOfSet ySet) = qSet`. -/
theorem paq_calculations :
    lowerInterior (qSet ∪ (p12 : Set TspecPAQ)) = p23 ∧
      Pentagon.nucOfSet ySet p12 = p23 ∧
      Pentagon.nucOfSet ySet p34 = Pentagon.nucOfSet ySet p24 ∧
      Pentagon.nucOfSet ySet p04 ≠ Pentagon.nucOfSet ySet p03 ∧
      setOfQuestionMarks (Pentagon.nucOfSet ySet) = qSet := by
  have h1 : lowerInterior (qSet ∪ (p12 : Set TspecPAQ)) = p23 := by
    refine SetLike.ext fun x ↦ ?_
    rw [mem_lowerInterior_iff]
    change (∀ y : TspecPAQ, y ≤ x → y ∈ qSet ∪ (p12 : Set TspecPAQ)) ↔ x ∈ p23
    simp only [qSet, p12, p23, mem_ofFinset_iff, Set.mem_union, SetLike.mem_coe]
    revert x; decide
  have h2 : Pentagon.nucOfSet ySet p12 = p23 := by
    rw [ySet_eq_compl_qSet, nucOfSet_compl_eq_lowerInterior]; exact h1
  have h3 : Pentagon.nucOfSet ySet p34 = Pentagon.nucOfSet ySet p24 := by
    rw [← Pentagon.nucOfSet_setOfNucleus (Pentagon.nucOfSet ySet),
      Pentagon.setOfNucleus_nucOfSet]
    refine SetLike.ext fun x ↦ ?_
    simp only [Pentagon.mem_nucOfSet_iff, Set.subset_def, Set.mem_inter_iff, Set.mem_Iic,
      SetLike.mem_coe]
    change (∀ y : TspecPAQ, y ≤ x ∧ y ∈ ySet → y ∈ p34) ↔
      (∀ y : TspecPAQ, y ≤ x ∧ y ∈ ySet → y ∈ p24)
    simp only [ySet, p34, p24, mem_ofFinset_iff, Finset.mem_coe]
    revert x; decide
  have h4 : Pentagon.nucOfSet ySet p04 ≠ Pentagon.nucOfSet ySet p03 := by
    intro heq
    have hR4 : TspecPAQ.R4 ∈ Pentagon.nucOfSet ySet p04 :=
      Pentagon.nucOfSet ySet |>.le_apply (by simp [p04])
    rw [heq, Pentagon.mem_nucOfSet_iff] at hR4
    have hmem : TspecPAQ.R4 ∈ (p03 : Set TspecPAQ) :=
      hR4 ⟨Set.mem_Iic.mpr le_rfl, by simp [ySet]⟩
    simp [p03] at hmem
  have h5 : setOfQuestionMarks (Pentagon.nucOfSet ySet) = qSet := by
    rw [setOfQuestionMarks, Pentagon.setOfNucleus_nucOfSet, qSet_eq_compl_ySet]
  exact ⟨h1, h2, h3, h4, h5⟩

end TspecPAQ

/-! #### Example 2: Ochs's `ArtDecoN` (`"33; 32, "`, `"..?"`, `".?."`) -/

/-- Vertices of Ochs's `ArtDecoN` 2-column graph (`3` left points, `3` right points,
ll. 4448–4573). -/
inductive ArtDecoN : Type
  | /-- Left vertex $1\underline{\;}$. -/ L1
  | /-- Left vertex $2\underline{\;}$. -/ L2
  | /-- Left vertex $3\underline{\;}$. -/ L3
  | /-- Right vertex $\underline{\;}1$. -/ R1
  | /-- Right vertex $\underline{\;}2$. -/ R2
  | /-- Right vertex $\underline{\;}3$. -/ R3
  deriving DecidableEq, Repr

namespace ArtDecoN

/-- Decidable order test on `ArtDecoN` (`L1 ≤ L2 ≤ L3`, `R1 ≤ R2 ≤ R3`, `R2 ≤ L3`, `R1 ≤ L3`). -/
def leBool : ArtDecoN → ArtDecoN → Bool
  | x, .L3 => x != .R3
  | x, .L2 => x == .L1 || x == .L2
  | x, .L1 => x == .L1
  | x, .R3 => x == .R1 || x == .R2 || x == .R3
  | x, .R2 => x == .R1 || x == .R2
  | x, .R1 => x == .R1

/-- Partial order instance on `ArtDecoN`. -/
instance instPartialOrder : PartialOrder ArtDecoN where
  le x y := leBool x y = true
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Computable decidability of `(· ≤ ·)` on `ArtDecoN`. -/
instance instDecidableRelLE : DecidableRel ((· ≤ ·) : ArtDecoN → ArtDecoN → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Explicit `Fintype` instance on `ArtDecoN`. -/
instance instFintype : Fintype ArtDecoN where
  elems := {.L1, .L2, .L3, .R1, .R2, .R3}
  complete x := by cases x <;> decide

/-- `ArtDecoN` has `6` vertices. -/
theorem card_artDecoN : Fintype.card ArtDecoN = 6 := rfl

/-- Left-to-right diagonal arrow table for `"33; 32, "` (`R2 ≤ L3`). -/
def lToR : Fin 3 → Fin 3 → Bool
  | 2, 1 => true
  | _, _ => false

/-- Right-to-left diagonal arrow table for `"33; 32, "` (empty). -/
def rToL : Fin 3 → Fin 3 → Bool := fun _ _ ↦ false

/-- Vertex map from `ArtDecoN` to `TwoColumnVertex 3 3`. -/
def toTwoColumn : ArtDecoN → TwoColumnVertex 3 3
  | .L1 => Sum.inl 0 | .L2 => Sum.inl 1 | .L3 => Sum.inl 2
  | .R1 => Sum.inr 0 | .R2 => Sum.inr 1 | .R3 => Sum.inr 2

/-- Inverse vertex map from `TwoColumnVertex 3 3` to `ArtDecoN`. -/
def ofTwoColumn : TwoColumnVertex 3 3 → ArtDecoN
  | Sum.inl 0 => .L1 | Sum.inl 1 => .L2 | Sum.inl 2 => .L3
  | Sum.inr 0 => .R1 | Sum.inr 1 => .R2 | Sum.inr 2 => .R3

theorem ofTwoColumn_toTwoColumn (x : ArtDecoN) : ofTwoColumn (toTwoColumn x) = x := by
  cases x <;> rfl

/-- Certification that `ArtDecoN` equals the reflexive-transitive closure `twoColumnPreorder` of
`"33; 32, "`. -/
theorem le_iff_twoColumnPreorder (x y : ArtDecoN) :
    x ≤ y ↔ (twoColumnPreorder lToR rToL).le (toTwoColumn x) (toTwoColumn y) := by
  constructor
  · intro hxy
    have hL : ∀ a₁ a₂ : Fin 3, a₁ ≤ a₂ →
        Relation.ReflTransGen (TwoColumnStep lToR rToL) (Sum.inl a₁) (Sum.inl a₂) :=
      fun _ _ h ↦ Relation.ReflTransGen.single (.left_le h)
    have hR : ∀ b₁ b₂ : Fin 3, b₁ ≤ b₂ →
        Relation.ReflTransGen (TwoColumnStep lToR rToL) (Sum.inr b₁) (Sum.inr b₂) :=
      fun _ _ h ↦ Relation.ReflTransGen.single (.right_le h)
    have hRL : ∀ (b : Fin 3) (a : Fin 3) (b₀ : Fin 3), lToR a b₀ = true → b ≤ b₀ →
        Relation.ReflTransGen (TwoColumnStep lToR rToL) (Sum.inr b) (Sum.inl a) :=
      fun b _ b₀ hdiag hb ↦ (hR b b₀ hb).trans (Relation.ReflTransGen.single (.r_le_l hdiag))
    cases x <;> cases y <;>
      first
      | exact absurd hxy (by decide)
      | (refine hL _ _ ?_; decide)
      | (refine hR _ _ ?_; decide)
      | (refine hRL _ _ 1 rfl ?_; decide)
  · intro h
    have hstep_le : ∀ {u v : TwoColumnVertex 3 3}, TwoColumnStep lToR rToL u v →
        ofTwoColumn u ≤ ofTwoColumn v := by
      have h1 : ∀ a₁ a₂ : Fin 3, a₁ ≤ a₂ →
          ofTwoColumn (Sum.inl a₁) ≤ ofTwoColumn (Sum.inl a₂) := by decide
      have h2 : ∀ b₁ b₂ : Fin 3, b₁ ≤ b₂ →
          ofTwoColumn (Sum.inr b₁) ≤ ofTwoColumn (Sum.inr b₂) := by decide
      have h3 : ∀ (a : Fin 3) (b : Fin 3), lToR a b = true →
          ofTwoColumn (Sum.inr b) ≤ ofTwoColumn (Sum.inl a) := by decide
      have h4 : ∀ (b : Fin 3) (a : Fin 3), rToL b a = true →
          ofTwoColumn (Sum.inl a) ≤ ofTwoColumn (Sum.inr b) := by decide
      rintro u v (⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩)
      · exact h1 _ _ h
      · exact h2 _ _ h
      · exact h3 _ _ h
      · exact h4 _ _ h
    have hgen : ∀ {u v : TwoColumnVertex 3 3},
        Relation.ReflTransGen (TwoColumnStep lToR rToL) u v →
        ofTwoColumn u ≤ ofTwoColumn v := by
      intro u v huv
      induction huv with
      | refl => exact le_rfl
      | tail _ hs ih => exact ih.trans (hstep_le hs)
    rw [← ofTwoColumn_toTwoColumn x, ← ofTwoColumn_toTwoColumn y]
    exact hgen h

/-- Construct a `LowerSet ArtDecoN` from a downward-closed `Finset ArtDecoN`. -/
def ofFinset (s : Finset ArtDecoN)
    (hs : ∀ a ∈ s, ∀ b : ArtDecoN, b ≤ a → b ∈ s := by decide) : LowerSet ArtDecoN :=
  ⟨(s : Set ArtDecoN), fun a b hba ha ↦ hs a ha b hba⟩

@[simp]
theorem mem_ofFinset_iff {s : Finset ArtDecoN}
    {hs : ∀ a ∈ s, ∀ b : ArtDecoN, b ≤ a → b ∈ s} {x : ArtDecoN} :
    x ∈ ofFinset s hs ↔ x ∈ s := Iff.rfl

/-- Bijection from `LowerSet ArtDecoN` to downward-closed `Finset ArtDecoN` subsets. -/
noncomputable def lowerSetEquivFinset :
    LowerSet ArtDecoN ≃ { s : Finset ArtDecoN // ∀ a ∈ s, ∀ b : ArtDecoN, b ≤ a → b ∈ s } where
  toFun S := by
    classical
    exact ⟨Finset.univ.filter (· ∈ S), fun a ha b hba ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, S.lower hba (Finset.mem_filter.mp ha).2⟩⟩
  invFun s := ofFinset s.1 s.2
  left_inv S := by classical ext x; simp
  right_inv s := by classical apply Subtype.ext; ext x; simp

/-- `Fintype` instance on `LowerSet ArtDecoN`. -/
noncomputable instance instFintypeLowerSet : Fintype (LowerSet ArtDecoN) :=
  Fintype.ofEquiv _ lowerSetEquivFinset.symm

/-- `LowerSet ArtDecoN` ($H = \mathsf{Downs}(\mathrm{ArtDecoN})$) has cardinality `14`. -/
theorem card_lowerSet : Fintype.card (LowerSet ArtDecoN) = 14 :=
  (Fintype.card_congr lowerSetEquivFinset).trans (by decide)

/-- Question-mark set `Q = {L3, R2}` (`"..?", ".?."`, ll. 4493, 4522). -/
def qSet : Set ArtDecoN := ({.L3, .R2} : Finset ArtDecoN)

/-- Relevant-point set `Y = {L1, L2, R1, R3}` (`\RelevantPoints`, ll. 4523–4527). -/
def ySet : Set ArtDecoN := ({.L1, .L2, .R1, .R3} : Finset ArtDecoN)

theorem ySet_eq_compl_qSet : ySet = qSetᶜ := by
  ext x; simp only [ySet, qSet, Set.mem_compl_iff, Finset.mem_coe]; revert x; decide

/-- Pile `01 = {_1}`. -/
def p01 : LowerSet ArtDecoN := ofFinset {.R1}

/-- Pile `03 = {_1, _2, _3}` (`= ↓_3`). -/
def p03 : LowerSet ArtDecoN := ofFinset {.R1, .R2, .R3}

/-- Pile `10 = {1_}` (`= ↓1_`). -/
def p10 : LowerSet ArtDecoN := ofFinset {.L1}

/-- Pile `20 = {1_, 2_}` (`= ↓2_`). -/
def p20 : LowerSet ArtDecoN := ofFinset {.L1, .L2}

/-- Pile `21 = {1_, 2_, _1}`. -/
def p21 : LowerSet ArtDecoN := ofFinset {.L1, .L2, .R1}

/-- Pile `32 = {1_, 2_, 3_, _1, _2}` (`= ↓3_`). -/
def p32 : LowerSet ArtDecoN := ofFinset {.L1, .L2, .L3, .R1, .R2}

/-- Valid 4-tuple `(ySet, nuc, J, j)` realizing the `ArtDecoN` diagram on ll. 4550–4573. -/
def nuc : Nucleus (LowerSet ArtDecoN) := Pentagon.nucOfSet ySet

/-- Grothendieck subfunctor `J` for `ArtDecoN`. -/
def grothendieck : PosetGrothendieckSubfunctor ArtDecoN := Pentagon.grothendieckOfSet ySet

/-- Lawvere–Tierney modality `j` for `ArtDecoN`. -/
def modality : Subobject.LawvereTierneyModality (posetSubsetPresheafClassifier ArtDecoN) :=
  Pentagon.modalityOfNucleus nuc

theorem artDecoN_isValidFourTuple :
    IsValidFourTuple ySet nuc grothendieck modality :=
  ⟨rfl, (Pentagon.grothendieckOfNucleus_nucOfSet ySet).symm, rfl⟩

/-- `grothendieck` is non-degenerate: `1_⊤ < J < Ω` (`ArtDecoN` realizes a genuine intermediate
Grothendieck topology). -/
theorem truth_lt_grothendieck_lt_top :
    posetTruthSubfunctor ArtDecoN < grothendieck.subfunctor ∧
      grothendieck.subfunctor < (⊤ : Subfunctor (posetClassifier ArtDecoN)) := by
  have h21_le : p21 ≤ LowerSet.Iic (.L3 : ArtDecoN) := fun x hx ↦ by
    change x ∈ ({.L1, .L2, .R1} : Finset ArtDecoN) at hx
    change x ≤ .L3; revert hx x; decide
  have h20_le : p20 ≤ LowerSet.Iic (.L3 : ArtDecoN) := fun x hx ↦ by
    change x ∈ ({.L1, .L2} : Finset ArtDecoN) at hx
    change x ≤ .L3; revert hx x; decide
  refine ⟨lt_of_le_of_ne grothendieck.truth_le fun h ↦ ?_, lt_top_iff_ne_top.mpr fun h ↦ ?_⟩
  · have hmem : (⟨p21, Set.mem_Iic.mpr h21_le⟩ : Set.Iic (LowerSet.Iic (.L3 : ArtDecoN))) ∈
        grothendieck.subfunctor.obj (OrderDual.toDual .L3) := by
      change ySet ∩ Set.Iic (.L3 : ArtDecoN) ⊆ (p21 : Set ArtDecoN)
      intro x ⟨hxY, hxL⟩
      simp only [ySet, p21, Set.mem_Iic, SetLike.mem_coe, mem_ofFinset_iff] at hxY hxL ⊢
      revert hxY hxL x; decide
    rw [← h, mem_posetTruthSubfunctor_iff] at hmem
    change p21 = LowerSet.Iic (.L3 : ArtDecoN) at hmem
    have hL3 : (.L3 : ArtDecoN) ∈ p21 := hmem ▸ LowerSet.mem_Iic_iff.mpr le_rfl
    simp [p21] at hL3
  · have hmem : (⟨p20, Set.mem_Iic.mpr h20_le⟩ : Set.Iic (LowerSet.Iic (.L3 : ArtDecoN))) ∈
        grothendieck.subfunctor.obj (OrderDual.toDual .L3) := by rw [h]; trivial
    have hR1 : (.R1 : ArtDecoN) ∈ (p20 : Set ArtDecoN) := by
      apply hmem
      exact ⟨by simp [ySet], by decide⟩
    simp [p20] at hR1

/-- Verification of all six principal filter generators `⋀ J(u)` from `ArtDecoN-bijdefs`
(ll. 4514–4519): `(L3, 21)`, `(L2, 20)`, `(L1, 10)`, `(R3, 03)`, `(R2, 01)`, `(R1, 01)`. -/
theorem sInf_juPFilter_values :
    (sInf (grothendieck.juPFilter .L3 : Set (Set.Iic (LowerSet.Iic (.L3 : ArtDecoN))))).1 =
        p21 ∧
      (sInf (grothendieck.juPFilter .L2 : Set (Set.Iic (LowerSet.Iic (.L2 : ArtDecoN))))).1 =
        p20 ∧
      (sInf (grothendieck.juPFilter .L1 : Set (Set.Iic (LowerSet.Iic (.L1 : ArtDecoN))))).1 =
        p10 ∧
      (sInf (grothendieck.juPFilter .R3 : Set (Set.Iic (LowerSet.Iic (.R3 : ArtDecoN))))).1 =
        p03 ∧
      (sInf (grothendieck.juPFilter .R2 : Set (Set.Iic (LowerSet.Iic (.R2 : ArtDecoN))))).1 =
        p01 ∧
      (sInf (grothendieck.juPFilter .R1 : Set (Set.Iic (LowerSet.Iic (.R1 : ArtDecoN))))).1 =
        p01 := by
  have hgen : ∀ (u : ArtDecoN) (s : Finset ArtDecoN)
      (hs : ∀ a ∈ s, ∀ b : ArtDecoN, b ≤ a → b ∈ s)
      (_hgu : ∀ x ∈ s, x ≤ u)
      (_hsub : ∀ x ∈ ({.L1, .L2, .R1, .R3} : Finset ArtDecoN), x ≤ u → x ∈ s)
      (_hcov : ∀ x ∈ s, ∃ y ∈ ({.L1, .L2, .R1, .R3} : Finset ArtDecoN), y ≤ u ∧ x ≤ y),
      (sInf (grothendieck.juPFilter u : Set (Set.Iic (LowerSet.Iic u)))).1 = ofFinset s hs := by
    intro u s hs hgu hsub hcov
    have hgu' : ofFinset s hs ≤ LowerSet.Iic u := fun x hx ↦ hgu x hx
    have hmem : (⟨ofFinset s hs, Set.mem_Iic.mpr hgu'⟩ : Set.Iic (LowerSet.Iic u)) ∈
        grothendieck.juPFilter u := fun x ⟨hxY, hxu⟩ ↦ hsub x (Finset.mem_coe.mp hxY) hxu
    refine le_antisymm (Subtype.coe_le_coe.mpr (sInf_le hmem)) ?_
    rw [Set.Iic.coe_sInf]
    refine le_inf hgu' (le_sInf ?_)
    rintro _ ⟨S, hS, rfl⟩ x hx
    obtain ⟨y, hyY, hyu, hxy⟩ := hcov x hx
    exact S.1.lower hxy (hS ⟨Finset.mem_coe.mpr hyY, Set.mem_Iic.mpr hyu⟩)
  refine
    ⟨(hgen .L3 {.L1, .L2, .R1} (by decide) (by decide) (by decide) (by decide)).trans rfl,
     (hgen .L2 {.L1, .L2} (by decide) (by decide) (by decide) (by decide)).trans rfl,
     (hgen .L1 {.L1} (by decide) (by decide) (by decide) (by decide)).trans rfl,
     (hgen .R3 {.R1, .R2, .R3} (by decide) (by decide) (by decide) (by decide)).trans rfl,
     (hgen .R2 {.R1} (by decide) (by decide) (by decide) (by decide)).trans rfl,
     (hgen .R1 {.R1} (by decide) (by decide) (by decide) (by decide)).trans rfl⟩

/-- Concrete `TODO` and `j(L3)` check on `ArtDecoN`: `p21` lies in `[⊤]_{∼_{j(L3)}} = J(L3)`,
whereas `p20` is fixed by `j(L3)` (`j(L3)(20) = 20 ≠ 32`) and lies outside `J(L3)`. -/
theorem artDecoN_L3_topmost_class_check :
    have hp21 : p21 ≤ LowerSet.Iic (.L3 : ArtDecoN) := fun x hx ↦ by
      change x ∈ ({.L1, .L2, .R1} : Finset ArtDecoN) at hx
      change x ≤ .L3; revert hx x; decide
    have hp20 : p20 ≤ LowerSet.Iic (.L3 : ArtDecoN) := fun x hx ↦ by
      change x ∈ ({.L1, .L2} : Finset ArtDecoN) at hx
      change x ≤ .L3; revert hx x; decide
    equivModalityAt modality .L3 ⟨p21, Set.mem_Iic.mpr hp21⟩ ⊤ ∧
      (modalityEval modality .L3 ⟨p20, Set.mem_Iic.mpr hp20⟩).1 = p20 ∧
      ¬ equivModalityAt modality .L3 ⟨p20, Set.mem_Iic.mpr hp20⟩ ⊤ := by
  intro hp21 hp20
  have h21 : equivModalityAt modality .L3 ⟨p21, Set.mem_Iic.mpr hp21⟩ ⊤ := by
    change equivModalityAt (Pentagon.modalityOfNucleus nuc) .L3 ⟨p21, Set.mem_Iic.mpr hp21⟩ ⊤
    rw [← mem_grothendieckOfNucleus_iff_equivModalityAt_top, Pentagon.mem_grothendieckOfNucleus_iff,
      nuc, Pentagon.mem_nucOfSet_iff]
    intro x hx
    simp only [ySet, p21, Set.mem_inter_iff, Set.mem_Iic, SetLike.mem_coe, mem_ofFinset_iff]
      at hx ⊢
    rcases hx with ⟨hxL, hxY⟩
    revert hxL hxY x; decide
  have h20val : (modalityEval modality .L3 ⟨p20, Set.mem_Iic.mpr hp20⟩).1 = p20 := by
    change nuc p20 ⊓ LowerSet.Iic (.L3 : ArtDecoN) = p20
    refine SetLike.ext fun x ↦ ?_
    rw [LowerSet.mem_inf_iff, LowerSet.mem_Iic_iff]
    change (Set.Iic x ∩ ySet ⊆ (p20 : Set ArtDecoN) ∧ x ≤ .L3) ↔ x ∈ p20
    simp only [ySet, p20, Set.subset_def, Set.mem_inter_iff, Set.mem_Iic, SetLike.mem_coe,
      mem_ofFinset_iff]
    revert x; decide
  have h20ne : ¬ equivModalityAt modality .L3 ⟨p20, Set.mem_Iic.mpr hp20⟩ ⊤ := by
    intro heq
    rw [equivModalityAt_iff, modalityEval_top] at heq
    have hL3 : (.L3 : ArtDecoN) ∈ (modalityEval modality .L3 ⟨p20, Set.mem_Iic.mpr hp20⟩).1 := by
      rw [heq]; exact LowerSet.mem_Iic_iff.mpr le_rfl
    rw [h20val] at hL3
    simp [p20] at hL3
  exact ⟨h21, h20val, h20ne⟩

end ArtDecoN

end TwoColumnPosets

end Papers.arxiv_2107_11301
