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

public import Papers.arxiv_2103_11387.PrimarySpace
public import Papers.arxiv_2103_11387.TopologicalContexts
public import Mathlib.Topology.Homeomorph.Lemmas

import Mathlib.Combinatorics.Compactness

/-!
# The Standard CTSCR $\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$ and Functoriality

Formalization of Rado's Selection Principle bridge, the proof that
$\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$ is a CTSCR, the Boolean-algebra homeomorphism
corollary, and the contravariant CTSCR-homeomorphism induced by a dBa quasi-isomorphism or
isomorphism from Section 5 of Prosenjit Howlader and Mohua Banerjee, *Topological Representation
of Double Boolean Algebras* (`arXiv:2103.11387`, `2021-03-21`), under standard Lean axioms.

## Main declarations

- `rado_selection_principle`: Rado's Selection Principle formulated on nonempty finite index
  families.
- `primaryTopContext`, `primaryTopContext_isCTSCR`, `primaryCTSCR`: construction of
  $\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$ and proof that it is a CTSCR via Rado's Selection
  Principle and Kwuida's Prime Ideal Theorem.
- `boolean_complStandardRel_homeo`: for a Boolean algebra $\mathbf{B}$, $\nabla$ is the graph of
  a homeomorphism $(\mathcal{F}_{\mathrm{pr}}(\mathbf{B}), \mathcal{T}) \simeq_t
  (\mathcal{I}_{\mathrm{pr}}(\mathbf{B}), \mathcal{J})$.
- `comapPrimaryFilter_preimage_basicSet`, `comapPrimaryIdeal_preimage_basicSet`,
  `continuous_comapPrimaryFilter`, `continuous_comapPrimaryIdeal`, `homeo_of_bijective_continuous`,
  `primaryTopContextHomeoOfQuasiIso`, `primaryTopContextHomeoOfIso`: contravariant functoriality
  $(\alpha_h, \beta_h)$ sending dBa quasi-isomorphisms and isomorphisms to CTSCR-homeomorphisms.

## Source correspondence

- `main.tex` (`arXiv:2103.11387`, `2021-03-21`), Section 5:
  - Rado's Selection Principle, `Observation \ref{require to show topological context}`, and
    `Theorem \ref{topcontext}`: `rado_selection_principle`, `infChoiceFamily_nonempty_finite`,
    `supChoiceFamily_nonempty_finite`, `infChoiceMeetSet_nonempty_finite_subset`,
    `supChoiceJoinSet_nonempty_finite_subset`, `primaryTopContext`,
    `primaryTopContext_isCTSCR`, `primaryCTSCR`.
  - `Corollary \ref{BtoScxt}`: `boolean_complStandardRel_homeo`.
  - `Definition \ref{alphbetah}`, `Proposition \ref{cntxmor}`, `Theorem \ref{fun homeomorphism}`,
    `Theorem \ref{db iso to cntx iso}`, `Corollary \ref{idba hom set}`:
    `comapPrimaryFilter_preimage_basicSet`, `comapPrimaryIdeal_preimage_basicSet`,
    `homeo_of_bijective_continuous`, `primaryTopContextHomeoOfQuasiIso`,
    `primaryTopContextHomeoOfIso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_11387

open Set Function Concept Order
open Order.DoubleBooleanAlgebra (PrimaryFilter PrimaryIdeal complStandardRel)
open scoped Order.DoubleBooleanAlgebra PrimarySpace

/-! ### Rado's Selection Principle and $\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$ -/

section PrimaryCTSCR

/-- **Rado's Selection Principle** in the paper's nonempty-finite-subset formulation, deduced
from `Finset.rado_selection_subtype`. -/
theorem rado_selection_principle {ι S : Type*} (A : ι → Finset S) (hA : ∀ i, (A i).Nonempty)
    (f : ∀ E : Finset ι, E.Nonempty → ∀ j : E, A j.1) :
    ∃ χ : ∀ i : ι, A i, ∀ E : Finset ι, E.Nonempty →
      ∃ K : Finset ι, ∃ hK : K.Nonempty, ∃ hEK : E ⊆ K,
        ∀ j : E, χ j.1 = f K hK ⟨j.1, hEK j.2⟩ := by
  classical
  have _ : ∀ i : ι, Nonempty (A i) := fun i ↦ let ⟨x, hx⟩ := hA i; ⟨⟨x, hx⟩⟩
  let g : ∀ E : Finset ι, ∀ j : E, { x : S // x ∈ A j.1 } :=
    fun E j ↦ f E ⟨j.1, j.2⟩ j
  obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype (β := fun i ↦ { x : S // x ∈ A i }) g
  refine ⟨χ, fun E hE ↦ ?_⟩
  obtain ⟨K, hEK, hEq⟩ := hχ E
  have hK : K.Nonempty := hE.mono hEK
  refine ⟨K, hK, hEK, fun j ↦ ?_⟩
  simpa [g] using hEq j

/-- The canonical topological context $\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D}) =
((\mathcal{F}_{\mathrm{pr}}(\mathbf{D}), \mathcal{T}),
 (\mathcal{I}_{\mathrm{pr}}(\mathbf{D}), \mathcal{J}), \nabla)$ associated to a double Boolean
algebra $\mathbf{D}$. -/
def primaryTopContext (D : Type*) [DoubleBooleanAlgebra D] : TopContext where
  Obj := PrimaryFilter D
  PropCarrier := PrimaryIdeal D
  topObj := primaryFilterTop D
  topProp := primaryIdealTop D
  rel := complStandardRel

@[simp, grind =] theorem primaryTopContext_obj (D : Type*) [DoubleBooleanAlgebra D] :
    (primaryTopContext D).Obj = PrimaryFilter D := rfl

@[simp, grind =] theorem primaryTopContext_prop (D : Type*) [DoubleBooleanAlgebra D] :
    (primaryTopContext D).PropCarrier = PrimaryIdeal D := rfl

@[simp, grind =] theorem primaryTopContext_rel {D : Type*} [DoubleBooleanAlgebra D]
    (F : PrimaryFilter D) (I : PrimaryIdeal D) :
    (primaryTopContext D).rel F I ↔ complStandardRel F I := Iff.rfl

section ContinuityProof

variable {D : Type*} [DoubleBooleanAlgebra D]

private lemma finInf_infPart_of_mem_inf {B : Finset D} (hB : B.Nonempty)
    (hmem : ∀ y ∈ B, y ⊓ y = y) : finInf B ⊓ finInf B = finInf B := by
  classical
  induction B using Finset.induction_on with
  | empty => exact absurd hB Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rw [finInf_insert ha hs, DoubleBooleanAlgebra.inf_idem_inf]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simpa using hmem a (Finset.mem_singleton_self a)

private lemma finSup_supPart_of_mem_sup {B : Finset D} (hB : B.Nonempty)
    (hmem : ∀ y ∈ B, y ⊔ y = y) : finSup B ⊔ finSup B = finSup B := by
  classical
  induction B using Finset.induction_on with
  | empty => exact absurd hB Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rw [finSup_insert ha hs, DoubleBooleanAlgebra.sup_idem_sup]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simpa using hmem a (Finset.mem_singleton_self a)

section Observation7

/-- For an indexed family of subsets $D_j \subseteq D$, the meet-idempotent parts are
$D_{j\sqcap} = \{a \sqcap a \mid a \in D_j\}$. -/
def familyInfParts {ι : Type*} (F : ι → Set D) (j : ι) : Set D :=
  (fun a ↦ a ⊓ a) '' F j

/-- For an indexed family of subsets $D_j \subseteq D$, the join-idempotent parts are
$D_{j\sqcup} = \{a \sqcup a \mid a \in D_j\}$. -/
def familySupParts {ι : Type*} (F : ι → Set D) (j : ι) : Set D :=
  (fun a ↦ a ⊔ a) '' F j

/-- The family $\mathfrak{F}_E$ of choice functions picking one element of $D_{j\sqcap}$ for each
$j \in E$. -/
abbrev InfChoiceFamily {ι : Type*} (F : ι → Set D) (E : Finset ι) : Type _ :=
  ∀ j : E, familyInfParts F j.1

/-- The family $\mathfrak{G}_E$ of choice functions picking one element of $D_{j\sqcup}$ for each
$j \in E$. -/
abbrev SupChoiceFamily {ι : Type*} (F : ι → Set D) (E : Finset ι) : Type _ :=
  ∀ j : E, familySupParts F j.1

/-- The set $\mathcal{D}_E = \{\sqcap_{j \in E} f(j) \mid f \in \mathfrak{F}_E\}$. -/
noncomputable def infChoiceMeetSet {ι : Type*} (F : ι → Set D) (E : Finset ι) : Set D := by
  classical
  exact Set.range fun f : InfChoiceFamily F E ↦ finInf (E.attach.image fun j ↦ (f j).1)

/-- The set $\mathcal{B}_E = \{\sqcup_{j \in E} g(j) \mid g \in \mathfrak{G}_E\}$. -/
noncomputable def supChoiceJoinSet {ι : Type*} (F : ι → Set D) (E : Finset ι) : Set D := by
  classical
  exact Set.range fun g : SupChoiceFamily F E ↦ finSup (E.attach.image fun j ↦ (g j).1)

/-- When each $D_j$ is nonempty and finite, $\mathfrak{F}_E$ is nonempty and finite for every
finite $E$. -/
theorem infChoiceFamily_nonempty_finite {ι : Type*} {F : ι → Set D}
    (hFne : ∀ j, (F j).Nonempty) (hFfin : ∀ j, (F j).Finite) (E : Finset ι) :
    Nonempty (InfChoiceFamily F E) ∧ Finite (InfChoiceFamily F E) := by
  have _ : ∀ j : E, Finite (familyInfParts F j.1) := fun j ↦ (hFfin j.1).image _
  exact ⟨⟨fun j ↦ ⟨(hFne j.1).choose ⊓ (hFne j.1).choose,
    ⟨(hFne j.1).choose, (hFne j.1).choose_spec, rfl⟩⟩⟩, inferInstance⟩

/-- When each $D_j$ is nonempty and finite, $\mathfrak{G}_E$ is nonempty and finite for every
finite $E$. -/
theorem supChoiceFamily_nonempty_finite {ι : Type*} {F : ι → Set D}
    (hFne : ∀ j, (F j).Nonempty) (hFfin : ∀ j, (F j).Finite) (E : Finset ι) :
    Nonempty (SupChoiceFamily F E) ∧ Finite (SupChoiceFamily F E) := by
  have _ : ∀ j : E, Finite (familySupParts F j.1) := fun j ↦ (hFfin j.1).image _
  exact ⟨⟨fun j ↦ ⟨(hFne j.1).choose ⊔ (hFne j.1).choose,
    ⟨(hFne j.1).choose, (hFne j.1).choose_spec, rfl⟩⟩⟩, inferInstance⟩

/-- When each $D_j$ is nonempty and finite and $E$ is nonempty and finite, $\mathcal{D}_E$ is a
nonempty finite subset of $D_\sqcap$. -/
theorem infChoiceMeetSet_nonempty_finite_subset {ι : Type*} {F : ι → Set D}
    (hFne : ∀ j, (F j).Nonempty) (hFfin : ∀ j, (F j).Finite) {E : Finset ι} (hE : E.Nonempty) :
    (infChoiceMeetSet F E).Nonempty ∧ (infChoiceMeetSet F E).Finite ∧
      ∀ x ∈ infChoiceMeetSet F E, x ⊓ x = x := by
  classical
  obtain ⟨hneF, hfinF⟩ := infChoiceFamily_nonempty_finite hFne hFfin E
  refine ⟨Set.range_nonempty _, Set.finite_range _, ?_⟩
  rintro _ ⟨f, rfl⟩
  have hne : (E.attach.image fun j ↦ (f j).1).Nonempty := by
    obtain ⟨j, hj⟩ := hE
    exact ⟨_, Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩⟩
  refine finInf_infPart_of_mem_inf hne fun y hy ↦ ?_
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨a, _, haeq⟩ := (f j).2
  rw [← haeq]
  exact DoubleBooleanAlgebra.inf_idem_inf a a

/-- When each $D_j$ is nonempty and finite and $E$ is nonempty and finite, $\mathcal{B}_E$ is a
nonempty finite subset of $D_\sqcup$. -/
theorem supChoiceJoinSet_nonempty_finite_subset {ι : Type*} {F : ι → Set D}
    (hFne : ∀ j, (F j).Nonempty) (hFfin : ∀ j, (F j).Finite) {E : Finset ι} (hE : E.Nonempty) :
    (supChoiceJoinSet F E).Nonempty ∧ (supChoiceJoinSet F E).Finite ∧
      ∀ x ∈ supChoiceJoinSet F E, x ⊔ x = x := by
  classical
  obtain ⟨hneG, hfinG⟩ := supChoiceFamily_nonempty_finite hFne hFfin E
  refine ⟨Set.range_nonempty _, Set.finite_range _, ?_⟩
  rintro _ ⟨g, rfl⟩
  have hne : (E.attach.image fun j ↦ (g j).1).Nonempty := by
    obtain ⟨j, hj⟩ := hE
    exact ⟨_, Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩⟩
  refine finSup_supPart_of_mem_sup hne fun y hy ↦ ?_
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨a, _, haeq⟩ := (g j).2
  rw [← haeq]
  exact DoubleBooleanAlgebra.sup_idem_sup a a

end Observation7

/-- Upper semi-continuity of $\nabla^{-1}$: for every open $O \subseteq
\mathcal{F}_{\mathrm{pr}}(\mathbf{D})$, $O^\blacksquare$ is open in
$\mathcal{I}_{\mathrm{pr}}(\mathbf{D})$. -/
private lemma isOpen_objNec_primaryTopContext {O : Set (PrimaryFilter D)} (hO : IsOpen O) :
    IsOpen (objNec (complStandardRel (D := D)) O) := by
  classical
  obtain ⟨J, hJne, hOeq⟩ := primaryFilter_isOpen_iff_exists_iUnion_finset.mp hO
  by_cases hJemp : J = ∅
  · subst hJemp
    have hOempty : O = ∅ := by simpa using hOeq
    rw [hOempty]
    have hobj : objNec (complStandardRel (D := D)) ∅ =
        PrimaryIdeal.basicSet (DoubleBooleanAlgebra.neg (⊥ : D)) := by
      rw [← PrimaryFilter.basicSet_bot, primaryFilter_objNec_basicSet]
    rw [hobj]
    exact primaryIdeal_isOpen_basicSet _
  have hOcompl : Oᶜ = ⋂ B : J, ⋃ a ∈ B.1, PrimaryFilter.basicSet a := by
    rw [hOeq]
    ext F
    simp only [mem_compl_iff, mem_iUnion, mem_iInter, PrimaryFilter.mem_basicSet,
      DoubleBooleanAlgebra.PrimaryFilter.neg_mem_iff, not_exists, not_forall, not_not,
      Subtype.forall]
  let Dinf : J → Finset D := fun j ↦ j.1.image fun a ↦ a ⊓ a
  have hDinf_ne : ∀ j : J, (Dinf j).Nonempty := fun j ↦ (hJne j.1 j.2).image _
  let choiceType (E : Finset J) := ∀ j : E, Dinf j.1
  let infVal (E : Finset J) (_ : E.Nonempty) (f : choiceType E) : D :=
    finInf (E.attach.image fun j ↦ (f j).1)
  let Dset (E : Finset J) (hE : E.Nonempty) : Finset D :=
    Finset.univ.image (infVal E hE)
  have hDset_ne (E : Finset J) (hE : E.Nonempty) : (Dset E hE).Nonempty := by
    obtain ⟨⟨f₀⟩, _⟩ := infChoiceFamily_nonempty_finite (F := fun j : J ↦ (j.1 : Set D))
      (fun j ↦ Finset.coe_nonempty.mpr (hJne j.1 j.2)) (fun j ↦ j.1.finite_toSet) E
    have _ : Nonempty (choiceType E) :=
      ⟨fun j ↦ ⟨(f₀ j).1, Finset.mem_image.mpr (f₀ j).2⟩⟩
    exact Finset.univ_nonempty.image _
  let aE (E : Finset J) (hE : E.Nonempty) : D := finBSup (Dset E hE)
  let Bset : Set D := { x : D | ∃ (E : Finset J) (hE : E.Nonempty), x = aE E hE }
  have heq : objNec (complStandardRel (D := D)) O = ⋃ a ∈ Bset, PrimaryIdeal.basicSet a := by
    ext I
    rw [mem_objNec_iff, mem_iUnion₂]
    constructor
    · intro hI
      by_contra hnot
      push Not at hnot
      have hchoice : ∀ (E : Finset J) (hE : E.Nonempty),
          ∃ f : choiceType E, infVal E hE f ∉ I := by
        intro E hE
        by_contra hall
        push Not at hall
        have hall' : ∀ y ∈ Dset E hE, y ∈ I := by
          intro y hy
          obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hy
          exact hall f
        have hsup_mem : finSup (Dset E hE) ∈ I :=
          (finSup_mem_ideal_iff (I := I.toIdeal) (hDset_ne E hE)).mpr hall'
        have hle : aE E hE ⊑ finSup (Dset E hE) :=
          (finInf_dbaLE_finBSup_le_finSup (hDset_ne E hE)).2
        exact hnot (aE E hE) ⟨E, hE, rfl⟩ (I.mem_of_dbaLE hle hsup_mem)
      choose fE hfE using hchoice
      obtain ⟨χ, hχ⟩ := rado_selection_principle Dinf hDinf_ne fE
      let Fgen := DoubleBooleanAlgebra.Filter.generate (Set.range fun j : J ↦ (χ j).1)
      have hdisj : Disjoint (Fgen : Set D) (I : Set D) := by
        rw [Set.disjoint_left]
        intro x hxF hxI
        have hxF' : x ∈ DoubleBooleanAlgebra.Filter.generate (Set.range fun j : J ↦ (χ j).1) :=
          hxF
        rw [DoubleBooleanAlgebra.Filter.mem_generate_iff] at hxF'
        obtain ⟨s, hsSub, hsle⟩ := hxF'
        by_cases hsEmpty : s = ∅
        · subst hsEmpty
          have hJnonempty : Nonempty J := by
            obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr hJemp
            exact ⟨⟨b, hb⟩⟩
          let j₀ : J := Classical.arbitrary J
          have hEne : ({j₀} : Finset J).Nonempty := Finset.singleton_nonempty j₀
          obtain ⟨K, hK, _, _⟩ := hχ {j₀} hEne
          have hnegbot : DoubleBooleanAlgebra.neg (⊥ : D) ⊑ x := by
            simpa [DoubleBooleanAlgebra.InfSubalgebra.coe_top_eq_neg_bot] using hsle
          have hneK : (K.attach.image fun j ↦ (fE K hK j).1).Nonempty := by
            obtain ⟨k, hk⟩ := hK
            exact ⟨_, Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩⟩
          have hmem_inf : ∀ y ∈ K.attach.image (fun j ↦ (fE K hK j).1), y ⊓ y = y := by
            intro y hy
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
            obtain ⟨a, _, haeq⟩ := Finset.mem_image.mp (fE K hK j).2
            rw [← haeq]
            exact DoubleBooleanAlgebra.inf_idem_inf a a
          have hle_bot : infVal K hK (fE K hK) ⊑ DoubleBooleanAlgebra.neg (⊥ : D) := by
            have h1 : DoubleBooleanAlgebra.toInfSubalgebra (infVal K hK (fE K hK)) ≤
                (⊤ : DoubleBooleanAlgebra.InfSubalgebra D) := le_top
            have h2 := (DoubleBooleanAlgebra.InfSubalgebra.le_iff_dbaLE _ _).mp h1
            rw [DoubleBooleanAlgebra.toInfSubalgebra_coe,
              DoubleBooleanAlgebra.InfSubalgebra.coe_top_eq_neg_bot,
              finInf_infPart_of_mem_inf hneK hmem_inf] at h2
            exact h2
          exact hfE K hK (I.mem_of_dbaLE (DoubleBooleanAlgebra.dbaLE_trans hle_bot hnegbot) hxI)
        · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hsEmpty
          have hexJ : ∀ y ∈ s, ∃ j : J, (χ j).1 = y := fun y hy ↦ hsSub hy
          choose idx hidx using hexJ
          let E : Finset J := s.attach.image fun y ↦ idx y.1 y.2
          have hEne : E.Nonempty := by
            obtain ⟨y, hy⟩ := hsne
            exact ⟨idx y hy, Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩⟩
          obtain ⟨K, hK, hEK, hEq⟩ := hχ E hEne
          have hsub_K : s ⊆ K.attach.image fun j ↦ (fE K hK j).1 := by
            intro y hy
            have hjE : idx y hy ∈ E :=
              Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
            have hjK : idx y hy ∈ K := hEK hjE
            refine Finset.mem_image.mpr ⟨⟨idx y hy, hjK⟩, Finset.mem_attach _ _, ?_⟩
            have h := hEq ⟨idx y hy, hjE⟩
            have hv := congrArg Subtype.val h
            rw [← hv, hidx y hy]
          have hneK : (K.attach.image fun j ↦ (fE K hK j).1).Nonempty := by
            obtain ⟨k, hk⟩ := hK
            exact ⟨_, Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩⟩
          have hle_s : DoubleBooleanAlgebra.toInfSubalgebra (infVal K hK (fE K hK)) ≤
              s.inf DoubleBooleanAlgebra.toInfSubalgebra := by
            rw [toInfSubalgebra_finInf hneK]
            exact Finset.inf_mono hsub_K
          have hle_val : infVal K hK (fE K hK) ⊓ infVal K hK (fE K hK) ⊑
              (s.inf DoubleBooleanAlgebra.toInfSubalgebra).1 :=
            (DoubleBooleanAlgebra.InfSubalgebra.le_iff_dbaLE _ _).mp hle_s
          have hmem_inf : ∀ y ∈ K.attach.image (fun j ↦ (fE K hK j).1), y ⊓ y = y := by
            intro y hy
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
            obtain ⟨a, _, haeq⟩ := Finset.mem_image.mp (fE K hK j).2
            rw [← haeq]
            exact DoubleBooleanAlgebra.inf_idem_inf a a
          rw [finInf_infPart_of_mem_inf hneK hmem_inf] at hle_val
          exact hfE K hK (I.mem_of_dbaLE (DoubleBooleanAlgebra.dbaLE_trans hle_val hsle) hxI)
      obtain ⟨F₀, J₀, hFG, hIJ₀, hF₀J₀⟩ :=
        DoubleBooleanAlgebra.exists_primaryFilter_primaryIdeal_disjoint hdisj
      have hF₀I : Disjoint (F₀ : Set D) (I : Set D) := hF₀J₀.mono_right fun _ hz ↦ hIJ₀ hz
      have hF₀_compl : F₀ ∈ Oᶜ := by
        rw [hOcompl, mem_iInter]
        intro j
        obtain ⟨a, haB, haeq⟩ := Finset.mem_image.mp (χ j).2
        have haaF₀ : a ⊓ a ∈ F₀ := by
          rw [haeq]
          exact hFG (DoubleBooleanAlgebra.Filter.subset_generate _ ⟨j, rfl⟩)
        exact mem_biUnion haB (F₀.infPart_mem_iff.mp haaF₀)
      exact hF₀_compl (hI hF₀I)
    · rintro ⟨_, ⟨E, hE, rfl⟩, haI⟩ F hFI
      by_contra hFO
      have hFcompl : F ∈ Oᶜ := hFO
      rw [hOcompl, mem_iInter] at hFcompl
      have hpick : ∀ j : E, ∃ b : Dinf j.1, b.1 ∈ F := fun j ↦ by
        obtain ⟨a, haB, haF⟩ := mem_iUnion₂.mp (hFcompl j.1)
        exact ⟨⟨a ⊓ a, Finset.mem_image_of_mem _ haB⟩, F.infPart_mem_iff.mpr haF⟩
      choose f hf using hpick
      have hne_im : (E.attach.image fun j ↦ (f j).1).Nonempty := by
        obtain ⟨j, hj⟩ := hE
        exact ⟨_, Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩⟩
      have hinfF : infVal E hE f ∈ F :=
        (finInf_mem_filter_iff (F := F.toFilter) hne_im).mpr fun y hy ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          exact hf j
      have hmem_Dset : infVal E hE f ∈ Dset E hE :=
        Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩
      have hle : infVal E hE f ⊓ infVal E hE f ⊑ aE E hE :=
        infPart_dbaLE_finBSup_of_mem hmem_Dset
      have haF : aE E hE ∈ F := F.mem_of_dbaLE hle (F.infPart_mem_iff.mpr hinfF)
      exact Set.disjoint_left.mp hFI haF haI
  rw [heq]
  exact isOpen_biUnion fun a _ ↦ primaryIdeal_isOpen_basicSet a

/-- Lower semi-continuity of $\nabla^{-1}$: for every open $O \subseteq
\mathcal{F}_{\mathrm{pr}}(\mathbf{D})$, $O^\blacklozenge$ is open in
$\mathcal{I}_{\mathrm{pr}}(\mathbf{D})$. -/
private lemma isOpen_objPos_primaryTopContext {O : Set (PrimaryFilter D)} (hO : IsOpen O) :
    IsOpen (objPos (complStandardRel (D := D)) O) := by
  obtain ⟨J, hJne, rfl⟩ := primaryFilter_isOpen_iff_exists_iUnion_finset.mp hO
  have h1 :
      objPos (complStandardRel (D := D))
          (⋃ B ∈ J, ⋂ a ∈ B, PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg a)) =
        ⋃ B ∈ J, objPos (complStandardRel (D := D))
          (⋂ a ∈ B, PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg a)) := by
    ext I
    simp only [mem_objPos_iff, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨F, ⟨B, hBJ, hFB⟩, hFI⟩
      exact ⟨B, hBJ, F, hFB, hFI⟩
    · rintro ⟨B, hBJ, F, hFB, hFI⟩
      exact ⟨F, ⟨B, hBJ, hFB⟩, hFI⟩
  rw [h1]
  refine isOpen_biUnion fun B hBJ ↦ ?_
  rw [biInter_primaryFilter_basicSet_neg (hJne B hBJ), primaryFilter_objPos_basicSet]
  exact primaryIdeal_isOpen_basicSet _

/-- Upper semi-continuity of $\nabla$: for every open $O \subseteq
\mathcal{I}_{\mathrm{pr}}(\mathbf{D})$, $O^\square$ is open in
$\mathcal{F}_{\mathrm{pr}}(\mathbf{D})$. -/
private lemma isOpen_propNec_primaryTopContext {O : Set (PrimaryIdeal D)} (hO : IsOpen O) :
    IsOpen (propNec (complStandardRel (D := D)) O) := by
  classical
  obtain ⟨J, hJne, hOeq⟩ := primaryIdeal_isOpen_iff_exists_iUnion_finset.mp hO
  by_cases hJemp : J = ∅
  · subst hJemp
    have hOempty : O = ∅ := by simpa using hOeq
    rw [hOempty]
    have hprop : propNec (complStandardRel (D := D)) ∅ =
        PrimaryFilter.basicSet (DoubleBooleanAlgebra.opp (⊤ : D)) := by
      rw [← PrimaryIdeal.basicSet_top, primaryIdeal_propNec_basicSet]
    rw [hprop]
    exact primaryFilter_isOpen_basicSet _
  have hOcompl : Oᶜ = ⋂ B : J, ⋃ a ∈ B.1, PrimaryIdeal.basicSet a := by
    rw [hOeq]
    ext I
    simp only [mem_compl_iff, mem_iUnion, mem_iInter, PrimaryIdeal.mem_basicSet,
      DoubleBooleanAlgebra.PrimaryIdeal.opp_mem_iff, not_exists, not_forall, not_not,
      Subtype.forall]
  let Dsup : J → Finset D := fun j ↦ j.1.image fun a ↦ a ⊔ a
  have hDsup_ne : ∀ j : J, (Dsup j).Nonempty := fun j ↦ (hJne j.1 j.2).image _
  let choiceType (E : Finset J) := ∀ j : E, Dsup j.1
  let supVal (E : Finset J) (_ : E.Nonempty) (g : choiceType E) : D :=
    finSup (E.attach.image fun j ↦ (g j).1)
  let BsetE (E : Finset J) (hE : E.Nonempty) : Finset D :=
    Finset.univ.image (supVal E hE)
  have hBsetE_ne (E : Finset J) (hE : E.Nonempty) : (BsetE E hE).Nonempty := by
    obtain ⟨⟨g₀⟩, _⟩ := supChoiceFamily_nonempty_finite (F := fun j : J ↦ (j.1 : Set D))
      (fun j ↦ Finset.coe_nonempty.mpr (hJne j.1 j.2)) (fun j ↦ j.1.finite_toSet) E
    have _ : Nonempty (choiceType E) :=
      ⟨fun j ↦ ⟨(g₀ j).1, Finset.mem_image.mpr (g₀ j).2⟩⟩
    exact Finset.univ_nonempty.image _
  let bE (E : Finset J) (hE : E.Nonempty) : D := finBInf (BsetE E hE)
  let Aset : Set D := { x : D | ∃ (E : Finset J) (hE : E.Nonempty), x = bE E hE }
  have heq : propNec (complStandardRel (D := D)) O = ⋃ b ∈ Aset, PrimaryFilter.basicSet b := by
    ext F
    rw [mem_propNec_iff, mem_iUnion₂]
    constructor
    · intro hF
      by_contra hnot
      push Not at hnot
      have hchoice : ∀ (E : Finset J) (hE : E.Nonempty),
          ∃ g : choiceType E, supVal E hE g ∉ F := by
        intro E hE
        by_contra hall
        push Not at hall
        have hall' : ∀ y ∈ BsetE E hE, y ∈ F := by
          intro y hy
          obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy
          exact hall g
        have hinf_mem : finInf (BsetE E hE) ∈ F :=
          (finInf_mem_filter_iff (F := F.toFilter) (hBsetE_ne E hE)).mpr hall'
        have hle : finInf (BsetE E hE) ⊑ bE E hE :=
          (finInf_dbaLE_finBInf_le_finSup (hBsetE_ne E hE)).1
        exact hnot (bE E hE) ⟨E, hE, rfl⟩ (F.mem_of_dbaLE hle hinf_mem)
      choose gE hgE using hchoice
      obtain ⟨χ, hχ⟩ := rado_selection_principle Dsup hDsup_ne gE
      let Igen := DoubleBooleanAlgebra.Ideal.generate (Set.range fun j : J ↦ (χ j).1)
      have hdisj : Disjoint (F : Set D) (Igen : Set D) := by
        rw [Set.disjoint_right]
        intro x hxI hxF
        have hxI' : x ∈ DoubleBooleanAlgebra.Ideal.generate (Set.range fun j : J ↦ (χ j).1) :=
          hxI
        rw [DoubleBooleanAlgebra.Ideal.mem_generate_iff] at hxI'
        obtain ⟨s, hsSub, hsle⟩ := hxI'
        by_cases hsEmpty : s = ∅
        · subst hsEmpty
          have hJnonempty : Nonempty J := by
            obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr hJemp
            exact ⟨⟨b, hb⟩⟩
          let j₀ : J := Classical.arbitrary J
          have hEne : ({j₀} : Finset J).Nonempty := Finset.singleton_nonempty j₀
          obtain ⟨K, hK, _, _⟩ := hχ {j₀} hEne
          have hopptop : x ⊑ DoubleBooleanAlgebra.opp (⊤ : D) := by
            simpa [DoubleBooleanAlgebra.SupSubalgebra.coe_bot_eq_opp_top] using hsle
          have hneK : (K.attach.image fun j ↦ (gE K hK j).1).Nonempty := by
            obtain ⟨k, hk⟩ := hK
            exact ⟨_, Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩⟩
          have hmem_sup : ∀ y ∈ K.attach.image (fun j ↦ (gE K hK j).1), y ⊔ y = y := by
            intro y hy
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
            obtain ⟨a, _, haeq⟩ := Finset.mem_image.mp (gE K hK j).2
            rw [← haeq]
            exact DoubleBooleanAlgebra.sup_idem_sup a a
          have hle_top : DoubleBooleanAlgebra.opp (⊤ : D) ⊑ supVal K hK (gE K hK) := by
            have h1 : (⊥ : DoubleBooleanAlgebra.SupSubalgebra D) ≤
                DoubleBooleanAlgebra.toSupSubalgebra (supVal K hK (gE K hK)) := bot_le
            have h2 := (DoubleBooleanAlgebra.SupSubalgebra.le_iff_dbaLE _ _).mp h1
            rw [DoubleBooleanAlgebra.toSupSubalgebra_coe,
              DoubleBooleanAlgebra.SupSubalgebra.coe_bot_eq_opp_top,
              finSup_supPart_of_mem_sup hneK hmem_sup] at h2
            exact h2
          exact hgE K hK (F.mem_of_dbaLE (DoubleBooleanAlgebra.dbaLE_trans hopptop hle_top) hxF)
        · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hsEmpty
          have hexJ : ∀ y ∈ s, ∃ j : J, (χ j).1 = y := fun y hy ↦ hsSub hy
          choose idx hidx using hexJ
          let E : Finset J := s.attach.image fun y ↦ idx y.1 y.2
          have hEne : E.Nonempty := by
            obtain ⟨y, hy⟩ := hsne
            exact ⟨idx y hy, Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩⟩
          obtain ⟨K, hK, hEK, hEq⟩ := hχ E hEne
          have hsub_K : s ⊆ K.attach.image fun j ↦ (gE K hK j).1 := by
            intro y hy
            have hjE : idx y hy ∈ E :=
              Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
            have hjK : idx y hy ∈ K := hEK hjE
            refine Finset.mem_image.mpr ⟨⟨idx y hy, hjK⟩, Finset.mem_attach _ _, ?_⟩
            have h := hEq ⟨idx y hy, hjE⟩
            have hv := congrArg Subtype.val h
            rw [← hv, hidx y hy]
          have hneK : (K.attach.image fun j ↦ (gE K hK j).1).Nonempty := by
            obtain ⟨k, hk⟩ := hK
            exact ⟨_, Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩⟩
          have hle_s : s.sup DoubleBooleanAlgebra.toSupSubalgebra ≤
              DoubleBooleanAlgebra.toSupSubalgebra (supVal K hK (gE K hK)) := by
            rw [toSupSubalgebra_finSup hneK]
            exact Finset.sup_mono hsub_K
          have hle_val : (s.sup DoubleBooleanAlgebra.toSupSubalgebra).1 ⊑
              supVal K hK (gE K hK) ⊔ supVal K hK (gE K hK) :=
            (DoubleBooleanAlgebra.SupSubalgebra.le_iff_dbaLE _ _).mp hle_s
          have hmem_sup : ∀ y ∈ K.attach.image (fun j ↦ (gE K hK j).1), y ⊔ y = y := by
            intro y hy
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
            obtain ⟨a, _, haeq⟩ := Finset.mem_image.mp (gE K hK j).2
            rw [← haeq]
            exact DoubleBooleanAlgebra.sup_idem_sup a a
          rw [finSup_supPart_of_mem_sup hneK hmem_sup] at hle_val
          exact hgE K hK (F.mem_of_dbaLE (DoubleBooleanAlgebra.dbaLE_trans hsle hle_val) hxF)
      obtain ⟨G₀, I₀, hFG, hJI₀, hG₀I₀⟩ :=
        DoubleBooleanAlgebra.exists_primaryFilter_primaryIdeal_disjoint hdisj
      have hFI₀ : Disjoint (F : Set D) (I₀ : Set D) := hG₀I₀.mono_left fun _ hz ↦ hFG hz
      have hI₀_compl : I₀ ∈ Oᶜ := by
        rw [hOcompl, mem_iInter]
        intro j
        obtain ⟨a, haB, haeq⟩ := Finset.mem_image.mp (χ j).2
        have haaI₀ : a ⊔ a ∈ I₀ := by
          rw [haeq]
          exact hJI₀ (DoubleBooleanAlgebra.Ideal.subset_generate _ ⟨j, rfl⟩)
        exact mem_biUnion haB (I₀.supPart_mem_iff.mp haaI₀)
      exact hI₀_compl (hF hFI₀)
    · rintro ⟨_, ⟨E, hE, rfl⟩, hbF⟩ I hFI
      by_contra hIO
      have hIcompl : I ∈ Oᶜ := hIO
      rw [hOcompl, mem_iInter] at hIcompl
      have hpick : ∀ j : E, ∃ b : Dsup j.1, b.1 ∈ I := fun j ↦ by
        obtain ⟨a, haB, haI⟩ := mem_iUnion₂.mp (hIcompl j.1)
        exact ⟨⟨a ⊔ a, Finset.mem_image_of_mem _ haB⟩, I.supPart_mem_iff.mpr haI⟩
      choose g hg using hpick
      have hne_im : (E.attach.image fun j ↦ (g j).1).Nonempty := by
        obtain ⟨j, hj⟩ := hE
        exact ⟨_, Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩⟩
      have hsupI : supVal E hE g ∈ I :=
        (finSup_mem_ideal_iff (I := I.toIdeal) hne_im).mpr fun y hy ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          exact hg j
      have hmem_BsetE : supVal E hE g ∈ BsetE E hE :=
        Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩
      have hle : bE E hE ⊑ supVal E hE g ⊔ supVal E hE g :=
        finBInf_dbaLE_supPart_of_mem hmem_BsetE
      have hbI : bE E hE ∈ I := I.mem_of_dbaLE hle (I.supPart_mem_iff.mpr hsupI)
      exact Set.disjoint_left.mp hFI hbF hbI
  rw [heq]
  exact isOpen_biUnion fun b _ ↦ primaryFilter_isOpen_basicSet b

/-- Lower semi-continuity of $\nabla$: for every open $O \subseteq
\mathcal{I}_{\mathrm{pr}}(\mathbf{D})$, $O^\lozenge$ is open in
$\mathcal{F}_{\mathrm{pr}}(\mathbf{D})$. -/
private lemma isOpen_propPos_primaryTopContext {O : Set (PrimaryIdeal D)} (hO : IsOpen O) :
    IsOpen (propPos (complStandardRel (D := D)) O) := by
  obtain ⟨J, hJne, rfl⟩ := primaryIdeal_isOpen_iff_exists_iUnion_finset.mp hO
  have h1 :
      propPos (complStandardRel (D := D))
          (⋃ B ∈ J, ⋂ a ∈ B, PrimaryIdeal.basicSet (DoubleBooleanAlgebra.opp a)) =
        ⋃ B ∈ J, propPos (complStandardRel (D := D))
          (⋂ a ∈ B, PrimaryIdeal.basicSet (DoubleBooleanAlgebra.opp a)) := by
    ext F
    simp only [mem_propPos_iff, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨I, ⟨B, hBJ, hIB⟩, hFI⟩
      exact ⟨B, hBJ, I, hIB, hFI⟩
    · rintro ⟨B, hBJ, I, hIB, hFI⟩
      exact ⟨I, ⟨B, hBJ, hIB⟩, hFI⟩
  rw [h1]
  refine isOpen_biUnion fun B hBJ ↦ ?_
  rw [biInter_primaryIdeal_basicSet_opp (hJne B hBJ), primaryIdeal_propPos_basicSet]
  exact primaryFilter_isOpen_basicSet _

end ContinuityProof

/-- For every double Boolean algebra $\mathbf{D}$, the primary topological context
$\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$ is a CTSCR. -/
theorem primaryTopContext_isCTSCR (D : Type*) [DoubleBooleanAlgebra D] :
    (primaryTopContext D).IsCTSCR := by
  rw [TopContext.isCTSCR_iff, isRelContinuous_iff_isOpen, isRelContinuous_swap_iff_isOpen]
  exact ⟨fun O hO ↦ ⟨isOpen_propPos_primaryTopContext (D := D) hO,
      isOpen_propNec_primaryTopContext (D := D) hO⟩,
    fun O hO ↦ ⟨isOpen_objPos_primaryTopContext (D := D) hO,
      isOpen_objNec_primaryTopContext (D := D) hO⟩⟩

/-- Bundled CTSCR $\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$ associated to a double Boolean
algebra $\mathbf{D}$. -/
def primaryCTSCR (D : Type*) [DoubleBooleanAlgebra D] : CTSCR where
  toTopContext := primaryTopContext D
  isCTSCR := primaryTopContext_isCTSCR D

@[simp, grind =] theorem primaryCTSCR_toTopContext (D : Type*) [DoubleBooleanAlgebra D] :
    (primaryCTSCR D).toTopContext = primaryTopContext D := rfl

end PrimaryCTSCR

/-! ### Boolean-algebra homeomorphism and functoriality $(\alpha_h, \beta_h)$ -/

section BooleanAndFunctoriality

/-- If $\mathbf{B}$ is a Boolean algebra (viewed as a double Boolean algebra via
`BooleanAlgebra.toDoubleBooleanAlgebra`), then $\nabla$ is the graph of a homeomorphism
$(\mathcal{F}_{\mathrm{pr}}(\mathbf{B}), \mathcal{T}) \simeq_t
(\mathcal{I}_{\mathrm{pr}}(\mathbf{B}), \mathcal{J})$. -/
noncomputable def boolean_complStandardRel_homeo (B : Type*) [BooleanAlgebra B] :
    let _ : DoubleBooleanAlgebra B := BooleanAlgebra.toDoubleBooleanAlgebra
    { e : PrimaryFilter B ≃ₜ PrimaryIdeal B //
        ∀ (F : PrimaryFilter B) (I : PrimaryIdeal B), complStandardRel F I ↔ e F = I } := by
  let _ : DoubleBooleanAlgebra B := BooleanAlgebra.toDoubleBooleanAlgebra
  let toI : PrimaryFilter B → PrimaryIdeal B := fun F ↦
    let I₀ : DoubleBooleanAlgebra.Ideal B :=
      { carrier := (F : Set B)ᶜ
        nonempty' := ⟨⊥, F.bot_notMem⟩
        sup_mem' := fun {x y} hx hy hxy ↦ by
          have hnx : xᶜ ∈ F := F.neg_mem_iff.mpr hx
          have hny : yᶜ ∈ F := F.neg_mem_iff.mpr hy
          have hinf : (x ⊔ y)ᶜ ∈ F := by
            rw [compl_sup]
            exact F.toFilter.inf_mem hnx hny
          exact (F.neg_mem_iff.mp hinf) hxy
        mem_of_dbaLE' := fun {x y} hxy hy hx ↦ hy (F.mem_of_dbaLE hxy hx) }
    { toIdeal := I₀
      isPrimary :=
        @DoubleBooleanAlgebra.Ideal.IsPrimary.mk B _ I₀
          (DoubleBooleanAlgebra.Ideal.isProper_of_notMem (x := (⊤ : B))
            (by change (⊤ : B) ∉ (F : Set B)ᶜ; simp [F.top_mem]))
          (fun x ↦ by
            by_cases hx : x ∈ F
            · exact Or.inr (fun hnx ↦ (F.neg_mem_iff.mp hnx) hx)
            · exact Or.inl hx) }
  let toF : PrimaryIdeal B → PrimaryFilter B := fun I ↦
    let F₀ : DoubleBooleanAlgebra.Filter B :=
      { carrier := (I : Set B)ᶜ
        nonempty' := ⟨⊤, I.top_notMem⟩
        inf_mem' := fun {x y} hx hy hxy ↦ by
          have hox : xᶜ ∈ I := I.opp_mem_iff.mpr hx
          have hoy : yᶜ ∈ I := I.opp_mem_iff.mpr hy
          have hsup : (x ⊓ y)ᶜ ∈ I := by
            rw [compl_inf]
            exact I.toIdeal.sup_mem hox hoy
          exact (I.opp_mem_iff.mp hsup) hxy
        mem_of_dbaLE' := fun {x y} hxy hx hy ↦ hx (I.mem_of_dbaLE hxy hy) }
    { toFilter := F₀
      isPrimary :=
        @DoubleBooleanAlgebra.Filter.IsPrimary.mk B _ F₀
          (DoubleBooleanAlgebra.Filter.isProper_of_notMem (x := (⊥ : B))
            (by change (⊥ : B) ∉ (I : Set B)ᶜ; simp [I.bot_mem]))
          (fun x ↦ by
            by_cases hx : x ∈ I
            · exact Or.inr (fun hox ↦ (I.opp_mem_iff.mp hox) hx)
            · exact Or.inl hx) }
  have hrel : ∀ (F : PrimaryFilter B) (I : PrimaryIdeal B), complStandardRel F I ↔ toI F = I := by
    intro F I
    rw [DoubleBooleanAlgebra.complStandardRel_def, Set.disjoint_left]
    constructor
    · intro hdisj
      refine SetLike.ext fun x ↦ ⟨fun hx ↦ ?_, fun hxI hxF ↦ hdisj hxF hxI⟩
      have hnxF : xᶜ ∈ F := F.neg_mem_iff.mpr hx
      have hnxI : xᶜ ∉ I := hdisj hnxF
      exact (I.mem_or_opp_mem x).resolve_right hnxI
    · intro hEq x hxF hxI
      rw [← hEq] at hxI
      exact hxI hxF
  have hleft : Function.LeftInverse toF toI := fun F ↦
    SetLike.ext fun x ↦ by change x ∉ (F : Set B)ᶜ ↔ x ∈ F; simp
  have hright : Function.RightInverse toF toI := fun I ↦
    SetLike.ext fun x ↦ by change x ∉ (I : Set B)ᶜ ↔ x ∈ I; simp
  have hcont : Continuous toI := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    have hpre : toI ⁻¹' (PrimaryIdeal.basicSet x)ᶜ = PrimaryFilter.basicSet x := by
      ext F
      change ¬ x ∉ F ↔ x ∈ F
      simp
    rw [hpre]
    exact primaryFilter_isOpen_basicSet x
  have _ : CompactSpace (PrimaryFilter B) := primaryFilter_compactSpace
  have _ : T2Space (PrimaryIdeal B) := primaryIdeal_t2Space
  let e : PrimaryFilter B ≃ₜ PrimaryIdeal B :=
    hcont.homeoOfEquivCompactToT2 (f := ⟨toI, toF, hleft, hright⟩)
  exact ⟨e, hrel⟩

/-- A continuous bijection from a compact space to a Hausdorff space is a homeomorphism. -/
noncomputable def homeo_of_bijective_continuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] {f : X → Y}
    (hf : Continuous f) (hbij : Bijective f) : X ≃ₜ Y :=
  hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)

@[simp] theorem homeo_of_bijective_continuous_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] {f : X → Y}
    (hf : Continuous f) (hbij : Bijective f) (x : X) :
    homeo_of_bijective_continuous hf hbij x = f x := rfl

section Functoriality

variable {M D : Type*} [DoubleBooleanAlgebra M] [DoubleBooleanAlgebra D]

/-- Preimage of a basic primary-filter set under $\alpha_h$: $\alpha_h^{-1}(F_x) = F_{h(x)}$. -/
@[simp, grind =] theorem comapPrimaryFilter_preimage_basicSet (h : DoubleBooleanHom M D) (x : M) :
    comapPrimaryFilter h ⁻¹' PrimaryFilter.basicSet x = PrimaryFilter.basicSet (h x) := rfl

/-- Preimage of a basic primary-ideal set under $\beta_h$: $\beta_h^{-1}(I_x) = I_{h(x)}$. -/
@[simp, grind =] theorem comapPrimaryIdeal_preimage_basicSet (h : DoubleBooleanHom M D) (x : M) :
    comapPrimaryIdeal h ⁻¹' PrimaryIdeal.basicSet x = PrimaryIdeal.basicSet (h x) := rfl

/-- Continuity of $\alpha_h : (\mathcal{F}_{\mathrm{pr}}(\mathbf{D}), \mathcal{T}) \to
(\mathcal{F}_{\mathrm{pr}}(\mathbf{M}), \mathcal{T})$ for any dBa homomorphism $h$. -/
theorem continuous_comapPrimaryFilter (h : DoubleBooleanHom M D) :
    Continuous (comapPrimaryFilter h) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  rw [preimage_compl, comapPrimaryFilter_preimage_basicSet]
  exact (primaryFilter_isClosed_basicSet (h x)).isOpen_compl

/-- Continuity of $\beta_h : (\mathcal{I}_{\mathrm{pr}}(\mathbf{D}), \mathcal{J}) \to
(\mathcal{I}_{\mathrm{pr}}(\mathbf{M}), \mathcal{J})$ for any dBa homomorphism $h$. -/
theorem continuous_comapPrimaryIdeal (h : DoubleBooleanHom M D) :
    Continuous (comapPrimaryIdeal h) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  rw [preimage_compl, comapPrimaryIdeal_preimage_basicSet]
  exact (primaryIdeal_isClosed_basicSet (h x)).isOpen_compl

/-- Homeomorphism on primary-filter spaces induced by a dBa quasi-isomorphism. -/
noncomputable def comapPrimaryFilterHomeo (h : DoubleBooleanHom M D) (hh : h.IsQuasiIso) :
    PrimaryFilter D ≃ₜ PrimaryFilter M :=
  @Continuous.homeoOfEquivCompactToT2 (PrimaryFilter D) (PrimaryFilter M)
    (primaryFilterTop D) (primaryFilterTop M)
    primaryFilter_compactSpace primaryFilter_t2Space
    { toFun := comapPrimaryFilter h
      invFun := mapPrimaryFilter h hh
      left_inv := mapPrimaryFilter_comapPrimaryFilter h hh
      right_inv := comapPrimaryFilter_mapPrimaryFilter h hh }
    (continuous_comapPrimaryFilter h)

/-- Homeomorphism on primary-ideal spaces induced by a dBa quasi-isomorphism. -/
noncomputable def comapPrimaryIdealHomeo (h : DoubleBooleanHom M D) (hh : h.IsQuasiIso) :
    PrimaryIdeal D ≃ₜ PrimaryIdeal M :=
  @Continuous.homeoOfEquivCompactToT2 (PrimaryIdeal D) (PrimaryIdeal M)
    (primaryIdealTop D) (primaryIdealTop M)
    primaryIdeal_compactSpace primaryIdeal_t2Space
    { toFun := comapPrimaryIdeal h
      invFun := mapPrimaryIdeal h hh
      left_inv := mapPrimaryIdeal_comapPrimaryIdeal h hh
      right_inv := comapPrimaryIdeal_mapPrimaryIdeal h hh }
    (continuous_comapPrimaryIdeal h)

@[simp, grind =] theorem comapPrimaryFilterHomeo_apply (h : DoubleBooleanHom M D)
    (hh : h.IsQuasiIso) (F : PrimaryFilter D) :
    comapPrimaryFilterHomeo h hh F = comapPrimaryFilter h F := rfl

@[simp, grind =] theorem comapPrimaryIdealHomeo_apply (h : DoubleBooleanHom M D)
    (hh : h.IsQuasiIso) (I : PrimaryIdeal D) :
    comapPrimaryIdealHomeo h hh I = comapPrimaryIdeal h I := rfl

/-- For any dBa quasi-isomorphism $h : \mathbf{M} \to \mathbf{D}$, the contravariant pair
$(\alpha_h, \beta_h)$ is a CTSCR-homeomorphism
$\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D}) \to \mathbb{K}^T_{\mathrm{pr}}(\mathbf{M})$. -/
noncomputable def primaryTopContextHomeoOfQuasiIso (h : DoubleBooleanHom M D) (hh : h.IsQuasiIso) :
    TopContextHomeo (primaryTopContext D) (primaryTopContext M) where
  objHomeo := comapPrimaryFilterHomeo h hh
  propHomeo := comapPrimaryIdealHomeo h hh
  map_rel_iff := fun (F : PrimaryFilter D) (I : PrimaryIdeal D) ↦ by
    change Disjoint (F : Set D) (I : Set D) ↔
      Disjoint (comapPrimaryFilter h F : Set M) (comapPrimaryIdeal h I : Set M)
    simp only [Set.disjoint_left]
    constructor
    · intro hdisj x hxF hxI
      exact hdisj hxF hxI
    · intro hdisj y hyF hyI
      obtain ⟨x, rfl⟩ := hh.2 y
      exact hdisj hyF hyI

/-- Evaluation of `(primaryTopContextHomeoOfQuasiIso h hh).objHomeo` on primary filters. -/
theorem primaryTopContextHomeoOfQuasiIso_objHomeo
    (h : DoubleBooleanHom M D) (hh : h.IsQuasiIso) (F : PrimaryFilter D) :
    (primaryTopContextHomeoOfQuasiIso h hh).objHomeo F = comapPrimaryFilter h F := rfl

/-- Evaluation of `(primaryTopContextHomeoOfQuasiIso h hh).propHomeo` on primary ideals. -/
theorem primaryTopContextHomeoOfQuasiIso_propHomeo
    (h : DoubleBooleanHom M D) (hh : h.IsQuasiIso) (I : PrimaryIdeal D) :
    (primaryTopContextHomeoOfQuasiIso h hh).propHomeo I = comapPrimaryIdeal h I := rfl

/-- For any dBa isomorphism $h : \mathbf{M} \cong \mathbf{D}$, $(\alpha_h, \beta_h)$ is a
CTSCR-homeomorphism
$\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D}) \to \mathbb{K}^T_{\mathrm{pr}}(\mathbf{M})$. -/
noncomputable def primaryTopContextHomeoOfIso (h : DoubleBooleanIso M D) :
    TopContextHomeo (primaryTopContext D) (primaryTopContext M) :=
  primaryTopContextHomeoOfQuasiIso h.toHom h.toHom_isQuasiIso

/-- Evaluation of `(primaryTopContextHomeoOfIso h).objHomeo` on primary filters. -/
theorem primaryTopContextHomeoOfIso_objHomeo
    (h : DoubleBooleanIso M D) (F : PrimaryFilter D) :
    (primaryTopContextHomeoOfIso h).objHomeo F = comapPrimaryFilter h.toHom F := rfl

/-- Evaluation of `(primaryTopContextHomeoOfIso h).propHomeo` on primary ideals. -/
theorem primaryTopContextHomeoOfIso_propHomeo
    (h : DoubleBooleanIso M D) (I : PrimaryIdeal D) :
    (primaryTopContextHomeoOfIso h).propHomeo I = comapPrimaryIdeal h.toHom I := rfl

end Functoriality

end BooleanAndFunctoriality

end Papers.arxiv_2103_11387
