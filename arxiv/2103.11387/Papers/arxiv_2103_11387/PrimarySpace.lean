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

public import Papers.arxiv_2103_11387.Defs
public import Papers.arxiv_2103_11387.FiniteOpsAndIdeals
public import PaperLib.Order.DoubleBooleanAlgebra.PrimeIdeal
public import PaperLib.Order.CompleteLattice.ObjectOrientedConcept

import Mathlib.Topology.Compactness.Compact

/-!
# Primary Filter and Ideal Topological Spaces

Formalization of the modal basic-set identities, Stone-type subbase topologies, Alexander's
Subbase Lemma, and the Stone-space properties of $(\mathcal{F}_{\mathrm{pr}}(\mathbf{D}),
\mathcal{T})$ and $(\mathcal{I}_{\mathrm{pr}}(\mathbf{D}), \mathcal{J})$ from Section 5 of
Prosenjit Howlader and Mohua Banerjee, *Topological Representation of Double Boolean Algebras*
(`arXiv:2103.11387`, `2021-03-21`), under standard Lean axioms.

## Main declarations

- `primaryFilter_objNec_basicSet`, `primaryFilter_objPos_basicSet`,
  `primaryIdeal_propNec_basicSet`, `primaryIdeal_propPos_basicSet`: modal operators
  $F_x^\blacksquare = I_{\neg x}$, $F_x^\blacklozenge = I_{\lrcorner(x \sqcap x)}$,
  $I_x^\square = F_{\lrcorner x}$, and $I_x^\lozenge = F_{\neg(x \sqcup x)}$ on the
  complementary standard context $\mathbb{K}_{\mathrm{pr}}(\mathbf{D})$.
- `primaryFilterTop`, `primaryIdealTop`, `primaryFilter_isClopen_basicSet`,
  `primaryIdeal_isClopen_basicSet`, `primaryFilter_isOpen_iff_exists_iUnion_finset`,
  `primaryIdeal_isOpen_iff_exists_iUnion_finset`: Stone-type subbase topologies $\mathcal{T}$ on
  $\mathcal{F}_{\mathrm{pr}}(\mathbf{D})$ and $\mathcal{J}$ on
  $\mathcal{I}_{\mathrm{pr}}(\mathbf{D})$ and their open-set normal forms.
- `alexander_subbase_compactSpace`: Alexander's Subbase Lemma for closed subbases.
- `primaryFilter_isStoneSpace`, `primaryIdeal_isStoneSpace`, `primaryFilter_t2Space`,
  `primaryIdeal_t2Space`: compactness, total separatedness, total disconnectedness, and
  Hausdorffness of $(\mathcal{F}_{\mathrm{pr}}(\mathbf{D}), \mathcal{T})$ and
  $(\mathcal{I}_{\mathrm{pr}}(\mathbf{D}), \mathcal{J})$.

## Source correspondence

- `main.tex` (`arXiv:2103.11387`, `2021-03-21`), Section 5:
  - `Proposition \ref{clopensemiconcept}`: `primaryFilter_objNec_basicSet`,
    `primaryFilter_objPos_basicSet`, `primaryIdeal_propNec_basicSet`,
    `primaryIdeal_propPos_basicSet`.
  - `Definition \ref{spec}` & `Note \ref{clopen subbase}`: `primaryFilterTop`, `primaryIdealTop`,
    `primaryFilter_isClopen_basicSet`, `primaryIdeal_isClopen_basicSet`,
    `primaryFilter_isOpen_iff_exists_iUnion_finset`,
    `primaryIdeal_isOpen_iff_exists_iUnion_finset`.
  - `Theorem \ref{ASBT}`: `alexander_subbase_compactSpace`.
  - `Theorem \ref{property of topspe}`: `primaryFilter_isStoneSpace`, `primaryIdeal_isStoneSpace`,
    `primaryFilter_t2Space`, `primaryIdeal_t2Space`, `primaryFilter_totallyDisconnectedSpace`,
    `primaryIdeal_totallyDisconnectedSpace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_11387

open Set Function Concept Order
open Order.DoubleBooleanAlgebra (PrimaryFilter PrimaryIdeal standardRel complStandardRel)
open scoped Order.DoubleBooleanAlgebra

/-! ### Modal operators on basic sets in $\mathbb{K}_{\mathrm{pr}}(\mathbf{D})$ -/

section ModalBasicSets

variable {D : Type*} [DoubleBooleanAlgebra D]

/-- In $\mathbb{K}_{\mathrm{pr}}(\mathbf{D})$, $F_x^\blacksquare = I_{\neg x}$. -/
theorem primaryFilter_objNec_basicSet (x : D) :
    objNec (complStandardRel (D := D)) (PrimaryFilter.basicSet x) =
      PrimaryIdeal.basicSet (DoubleBooleanAlgebra.neg x) := by
  ext I
  simp only [mem_objNec_iff, PrimaryFilter.mem_basicSet, PrimaryIdeal.mem_basicSet,
    DoubleBooleanAlgebra.complStandardRel_def]
  constructor
  · intro h
    by_contra hnx
    have hdisj :
        Disjoint (DoubleBooleanAlgebra.Filter.generate ({DoubleBooleanAlgebra.neg x} : Set D) :
          Set D) (I : Set D) := by
      rw [Set.disjoint_left]
      intro y hyF hyI
      have hy : DoubleBooleanAlgebra.neg x ⊓ DoubleBooleanAlgebra.neg x ⊑ y :=
        (Set.ext_iff.mp
          (DoubleBooleanAlgebra.Filter.generate_singleton (DoubleBooleanAlgebra.neg x)) y).mp hyF
      rw [DoubleBooleanAlgebra.neg_inf_neg_self] at hy
      exact hnx (I.mem_of_dbaLE hy hyI)
    obtain ⟨F, J, hFG, hIJ, hFJ⟩ :=
      DoubleBooleanAlgebra.exists_primaryFilter_primaryIdeal_disjoint hdisj
    have hnxF : DoubleBooleanAlgebra.neg x ∈ F :=
      hFG (DoubleBooleanAlgebra.Filter.subset_generate _ (mem_singleton _))
    have hxF : x ∈ F := h (hFJ.mono_right fun _ hz ↦ hIJ hz)
    exact (F.neg_mem_iff.mp hnxF) hxF
  · intro hnx F hFI
    have hnxF : DoubleBooleanAlgebra.neg x ∉ F := Set.disjoint_right.mp hFI hnx
    exact (F.mem_or_neg_mem x).resolve_right hnxF

/-- In $\mathbb{K}_{\mathrm{pr}}(\mathbf{D})$,
$F_x^\blacklozenge = I_{\lrcorner(x \sqcap x)}$. -/
theorem primaryFilter_objPos_basicSet (x : D) :
    objPos (complStandardRel (D := D)) (PrimaryFilter.basicSet x) =
      PrimaryIdeal.basicSet (DoubleBooleanAlgebra.opp (x ⊓ x)) := by
  ext I
  simp only [mem_objPos_iff, PrimaryFilter.mem_basicSet, PrimaryIdeal.mem_basicSet,
    DoubleBooleanAlgebra.complStandardRel_def]
  constructor
  · rintro ⟨F, hxF, hFI⟩
    have hxxF : x ⊓ x ∈ F := F.infPart_mem_iff.mpr hxF
    have hxxI : x ⊓ x ∉ I := Set.disjoint_left.mp hFI hxxF
    exact I.opp_mem_iff.mpr hxxI
  · intro hopp
    have hxxI : x ⊓ x ∉ I := I.opp_mem_iff.mp hopp
    have hdisj :
        Disjoint (DoubleBooleanAlgebra.Filter.generate ({x ⊓ x} : Set D) : Set D) (I : Set D) := by
      rw [Set.disjoint_left]
      intro y hyF hyI
      have hy : (x ⊓ x) ⊓ (x ⊓ x) ⊑ y :=
        (Set.ext_iff.mp (DoubleBooleanAlgebra.Filter.generate_singleton (x ⊓ x)) y).mp hyF
      rw [DoubleBooleanAlgebra.inf_idem_inf] at hy
      exact hxxI (I.mem_of_dbaLE hy hyI)
    obtain ⟨F, J, hFG, hIJ, hFJ⟩ :=
      DoubleBooleanAlgebra.exists_primaryFilter_primaryIdeal_disjoint hdisj
    have hFI : Disjoint (F : Set D) (I : Set D) := hFJ.mono_right fun _ hz ↦ hIJ hz
    have hxxF : x ⊓ x ∈ F := hFG (DoubleBooleanAlgebra.Filter.subset_generate _ (mem_singleton _))
    exact ⟨F, F.infPart_mem_iff.mp hxxF, hFI⟩

/-- In $\mathbb{K}_{\mathrm{pr}}(\mathbf{D})$, $I_x^\square = F_{\lrcorner x}$. -/
theorem primaryIdeal_propNec_basicSet (x : D) :
    propNec (complStandardRel (D := D)) (PrimaryIdeal.basicSet x) =
      PrimaryFilter.basicSet (DoubleBooleanAlgebra.opp x) := by
  ext F
  simp only [mem_propNec_iff, PrimaryIdeal.mem_basicSet, PrimaryFilter.mem_basicSet,
    DoubleBooleanAlgebra.complStandardRel_def]
  constructor
  · intro h
    by_contra hox
    have hdisj :
        Disjoint (F : Set D)
          (DoubleBooleanAlgebra.Ideal.generate ({DoubleBooleanAlgebra.opp x} : Set D) : Set D) := by
      rw [Set.disjoint_right]
      intro y hyI hyF
      have hy : y ⊑ DoubleBooleanAlgebra.opp x ⊔ DoubleBooleanAlgebra.opp x :=
        (Set.ext_iff.mp
          (DoubleBooleanAlgebra.Ideal.generate_singleton (DoubleBooleanAlgebra.opp x)) y).mp hyI
      rw [DoubleBooleanAlgebra.opp_sup_opp_self] at hy
      exact hox (F.mem_of_dbaLE hy hyF)
    obtain ⟨G, I, hFG, hJI, hGI⟩ :=
      DoubleBooleanAlgebra.exists_primaryFilter_primaryIdeal_disjoint hdisj
    have hFI : Disjoint (F : Set D) (I : Set D) :=
      hGI.mono_left (fun _ hz ↦ hFG hz)
    have hoxI : DoubleBooleanAlgebra.opp x ∈ I :=
      hJI (DoubleBooleanAlgebra.Ideal.subset_generate _ (mem_singleton _))
    have hxI : x ∈ I := h hFI
    exact (I.opp_mem_iff.mp hoxI) hxI
  · intro hox I hFI
    have hoxI : DoubleBooleanAlgebra.opp x ∉ I := Set.disjoint_left.mp hFI hox
    exact (I.mem_or_opp_mem x).resolve_right hoxI

/-- In $\mathbb{K}_{\mathrm{pr}}(\mathbf{D})$,
$I_x^\lozenge = F_{\neg(x \sqcup x)}$. -/
theorem primaryIdeal_propPos_basicSet (x : D) :
    propPos (complStandardRel (D := D)) (PrimaryIdeal.basicSet x) =
      PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg (x ⊔ x)) := by
  ext F
  simp only [mem_propPos_iff, PrimaryIdeal.mem_basicSet, PrimaryFilter.mem_basicSet,
    DoubleBooleanAlgebra.complStandardRel_def]
  constructor
  · rintro ⟨I, hxI, hFI⟩
    have hxxI : x ⊔ x ∈ I := I.supPart_mem_iff.mpr hxI
    have hxxF : x ⊔ x ∉ F := Set.disjoint_right.mp hFI hxxI
    exact F.neg_mem_iff.mpr hxxF
  · intro hneg
    have hxxF : x ⊔ x ∉ F := F.neg_mem_iff.mp hneg
    have hdisj :
        Disjoint (F : Set D) (DoubleBooleanAlgebra.Ideal.generate ({x ⊔ x} : Set D) : Set D) := by
      rw [Set.disjoint_right]
      intro y hyI hyF
      have hy : y ⊑ (x ⊔ x) ⊔ (x ⊔ x) :=
        (Set.ext_iff.mp (DoubleBooleanAlgebra.Ideal.generate_singleton (x ⊔ x)) y).mp hyI
      rw [DoubleBooleanAlgebra.sup_idem_sup] at hy
      exact hxxF (F.mem_of_dbaLE hy hyF)
    obtain ⟨G, I, hFG, hJI, hGI⟩ :=
      DoubleBooleanAlgebra.exists_primaryFilter_primaryIdeal_disjoint hdisj
    have hFI : Disjoint (F : Set D) (I : Set D) :=
      hGI.mono_left (fun _ hz ↦ hFG hz)
    have hxxI : x ⊔ x ∈ I := hJI (DoubleBooleanAlgebra.Ideal.subset_generate _ (mem_singleton _))
    exact ⟨I, I.supPart_mem_iff.mp hxxI, hFI⟩

end ModalBasicSets

/-! ### Topologies $\mathcal{T}$ and $\mathcal{J}$ on primary filters and ideals -/

section PrimaryTopologies

variable (D : Type*) [DoubleBooleanAlgebra D]

/-- Closed-subbase family $\mathcal{B}_0 = \{F_x \mid x \in D\}$ generating $\mathcal{T}$ on
$\mathcal{F}_{\mathrm{pr}}(\mathbf{D})$. -/
def primaryFilterClosedSubbase : Set (Set (PrimaryFilter D)) :=
  Set.range (PrimaryFilter.basicSet (D := D))

/-- Open-subbase family $\{F_x^c \mid x \in D\} = \{F_{\neg x} \mid x \in D\}$ generating
$\mathcal{T}$ on $\mathcal{F}_{\mathrm{pr}}(\mathbf{D})$. -/
def primaryFilterOpenSubbase : Set (Set (PrimaryFilter D)) :=
  compl '' primaryFilterClosedSubbase D

/-- Topology $\mathcal{T}$ on $\mathcal{F}_{\mathrm{pr}}(\mathbf{D})$ generated by the closed
subbase $\mathcal{B}_0 = \{F_x \mid x \in D\}$. -/
@[instance_reducible]
def primaryFilterTop : TopologicalSpace (PrimaryFilter D) :=
  TopologicalSpace.generateFrom (primaryFilterOpenSubbase D)

/-- Closed-subbase family $\mathcal{B} = \{I_x \mid x \in D\}$ generating $\mathcal{J}$ on
$\mathcal{I}_{\mathrm{pr}}(\mathbf{D})$. -/
def primaryIdealClosedSubbase : Set (Set (PrimaryIdeal D)) :=
  Set.range (PrimaryIdeal.basicSet (D := D))

/-- Open-subbase family $\{I_x^c \mid x \in D\} = \{I_{\lrcorner x} \mid x \in D\}$ generating
$\mathcal{J}$ on $\mathcal{I}_{\mathrm{pr}}(\mathbf{D})$. -/
def primaryIdealOpenSubbase : Set (Set (PrimaryIdeal D)) :=
  compl '' primaryIdealClosedSubbase D

/-- Topology $\mathcal{J}$ on $\mathcal{I}_{\mathrm{pr}}(\mathbf{D})$ generated by the closed
subbase $\mathcal{B} = \{I_x \mid x \in D\}$. -/
@[instance_reducible]
def primaryIdealTop : TopologicalSpace (PrimaryIdeal D) :=
  TopologicalSpace.generateFrom (primaryIdealOpenSubbase D)

namespace PrimarySpace

/-- Scoped topological space instance for $\mathcal{F}_{\mathrm{pr}}(\mathbf{D})$. -/
scoped instance instPrimaryFilterTop :
    TopologicalSpace (PrimaryFilter D) := primaryFilterTop D

/-- Scoped topological space instance for $\mathcal{I}_{\mathrm{pr}}(\mathbf{D})$. -/
scoped instance instPrimaryIdealTop :
    TopologicalSpace (PrimaryIdeal D) := primaryIdealTop D

end PrimarySpace

open scoped PrimarySpace

variable {D}

theorem primaryFilterClosedSubbase_def :
    primaryFilterClosedSubbase D = Set.range (PrimaryFilter.basicSet (D := D)) := rfl

theorem primaryIdealClosedSubbase_def :
    primaryIdealClosedSubbase D = Set.range (PrimaryIdeal.basicSet (D := D)) := rfl

/-- Every basic set $F_x$ is closed in $(\mathcal{F}_{\mathrm{pr}}(\mathbf{D}), \mathcal{T})$. -/
theorem primaryFilter_isClosed_basicSet (x : D) : IsClosed (PrimaryFilter.basicSet x) := by
  rw [← isOpen_compl_iff]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨PrimaryFilter.basicSet x, ⟨x, rfl⟩, rfl⟩

/-- Every basic set $F_x$ is open in $(\mathcal{F}_{\mathrm{pr}}(\mathbf{D}), \mathcal{T})$. -/
theorem primaryFilter_isOpen_basicSet (x : D) : IsOpen (PrimaryFilter.basicSet x) := by
  have h : PrimaryFilter.basicSet x = (PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x))ᶜ := by
    rw [PrimaryFilter.basicSet_compl, DoubleBooleanAlgebra.neg_neg_eq_inf_self,
      PrimaryFilter.basicSet_infPart]
  rw [h]
  exact (primaryFilter_isClosed_basicSet (DoubleBooleanAlgebra.neg x)).isOpen_compl

/-- Every basic set $F_x$ is clopen in $(\mathcal{F}_{\mathrm{pr}}(\mathbf{D}), \mathcal{T})$. -/
theorem primaryFilter_isClopen_basicSet (x : D) : IsClopen (PrimaryFilter.basicSet x) :=
  ⟨primaryFilter_isClosed_basicSet x, primaryFilter_isOpen_basicSet x⟩

/-- Every basic set $I_x$ is closed in $(\mathcal{I}_{\mathrm{pr}}(\mathbf{D}), \mathcal{J})$. -/
theorem primaryIdeal_isClosed_basicSet (x : D) : IsClosed (PrimaryIdeal.basicSet x) := by
  rw [← isOpen_compl_iff]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨PrimaryIdeal.basicSet x, ⟨x, rfl⟩, rfl⟩

/-- Every basic set $I_x$ is open in $(\mathcal{I}_{\mathrm{pr}}(\mathbf{D}), \mathcal{J})$. -/
theorem primaryIdeal_isOpen_basicSet (x : D) : IsOpen (PrimaryIdeal.basicSet x) := by
  have h : PrimaryIdeal.basicSet x = (PrimaryIdeal.basicSet (DoubleBooleanAlgebra.opp x))ᶜ := by
    rw [PrimaryIdeal.basicSet_compl, DoubleBooleanAlgebra.opp_opp_eq_sup_self,
      PrimaryIdeal.basicSet_supPart]
  rw [h]
  exact (primaryIdeal_isClosed_basicSet (DoubleBooleanAlgebra.opp x)).isOpen_compl

/-- Every basic set $I_x$ is clopen in $(\mathcal{I}_{\mathrm{pr}}(\mathbf{D}), \mathcal{J})$. -/
theorem primaryIdeal_isClopen_basicSet (x : D) : IsClopen (PrimaryIdeal.basicSet x) :=
  ⟨primaryIdeal_isClosed_basicSet x, primaryIdeal_isOpen_basicSet x⟩

/-- The basic filter sets $\{F_x \mid x \in D\}$ form a topological basis for
$(\mathcal{F}_{\mathrm{pr}}(\mathbf{D}), \mathcal{T})$. -/
theorem primaryFilter_isTopologicalBasis_basicSet :
    TopologicalSpace.IsTopologicalBasis (Set.range (PrimaryFilter.basicSet (D := D))) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun _ ⟨x, hx⟩ ↦ hx ▸ primaryFilter_isOpen_basicSet x) ?_
  intro F U hFU hU
  induction hU with
  | basic s hs =>
    rcases hs with ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x), ⟨DoubleBooleanAlgebra.neg x, rfl⟩,
      ?_, ?_⟩
    · rwa [← PrimaryFilter.basicSet_compl]
    · rw [← PrimaryFilter.basicSet_compl]
  | univ =>
    exact ⟨PrimaryFilter.basicSet ⊤, ⟨⊤, rfl⟩, by simp, fun _ _ ↦ trivial⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨_, ⟨x, rfl⟩, hxF, hxs⟩ := ihs hFU.1
    obtain ⟨_, ⟨y, rfl⟩, hyF, hyt⟩ := iht hFU.2
    refine ⟨PrimaryFilter.basicSet (x ⊓ y), ⟨x ⊓ y, rfl⟩, ?_, ?_⟩
    · rw [← PrimaryFilter.basicSet_inter_inf]
      exact ⟨hxF, hyF⟩
    · rw [← PrimaryFilter.basicSet_inter_inf]
      exact inter_subset_inter hxs hyt
  | sUnion S _ ih =>
    rcases hFU with ⟨s, hsS, hFs⟩
    obtain ⟨u, hu, hFu, hus⟩ := ih s hsS hFs
    exact ⟨u, hu, hFu, hus.trans (subset_sUnion_of_mem hsS)⟩

/-- The basic ideal sets $\{I_x \mid x \in D\}$ form a topological basis for
$(\mathcal{I}_{\mathrm{pr}}(\mathbf{D}), \mathcal{J})$. -/
theorem primaryIdeal_isTopologicalBasis_basicSet :
    TopologicalSpace.IsTopologicalBasis (Set.range (PrimaryIdeal.basicSet (D := D))) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun _ ⟨x, hx⟩ ↦ hx ▸ primaryIdeal_isOpen_basicSet x) ?_
  intro I U hIU hU
  induction hU with
  | basic s hs =>
    rcases hs with ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨PrimaryIdeal.basicSet (DoubleBooleanAlgebra.opp x), ⟨DoubleBooleanAlgebra.opp x, rfl⟩,
      ?_, ?_⟩
    · rwa [← PrimaryIdeal.basicSet_compl]
    · rw [← PrimaryIdeal.basicSet_compl]
  | univ =>
    exact ⟨PrimaryIdeal.basicSet ⊥, ⟨⊥, rfl⟩, by simp, fun _ _ ↦ trivial⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨_, ⟨x, rfl⟩, hxI, hxs⟩ := ihs hIU.1
    obtain ⟨_, ⟨y, rfl⟩, hyI, hyt⟩ := iht hIU.2
    refine ⟨PrimaryIdeal.basicSet (x ⊔ y), ⟨x ⊔ y, rfl⟩, ?_, ?_⟩
    · rw [← PrimaryIdeal.basicSet_inter_sup]
      exact ⟨hxI, hyI⟩
    · rw [← PrimaryIdeal.basicSet_inter_sup]
      exact inter_subset_inter hxs hyt
  | sUnion S _ ih =>
    rcases hIU with ⟨s, hsS, hIs⟩
    obtain ⟨u, hu, hIu, hus⟩ := ih s hsS hIs
    exact ⟨u, hu, hIu, hus.trans (subset_sUnion_of_mem hsS)⟩

/-- Finite intersection of basic filter sets equals the basic set of `finInf`. -/
theorem biInter_primaryFilter_basicSet {B : Finset D} (hB : B.Nonempty) :
    (⋂ a ∈ B, PrimaryFilter.basicSet a) = PrimaryFilter.basicSet (finInf B) := by
  ext F
  simp only [mem_iInter, PrimaryFilter.mem_basicSet]
  exact (finInf_mem_filter_iff (F := F.toFilter) hB).symm

/-- Finite intersection of basic ideal sets equals the basic set of `finSup`. -/
theorem biInter_primaryIdeal_basicSet {B : Finset D} (hB : B.Nonempty) :
    (⋂ a ∈ B, PrimaryIdeal.basicSet a) = PrimaryIdeal.basicSet (finSup B) := by
  ext I
  simp only [mem_iInter, PrimaryIdeal.mem_basicSet]
  exact (finSup_mem_ideal_iff (I := I.toIdeal) hB).symm

/-- Finite union of basic filter sets equals the basic set of `finBSup`. -/
theorem biUnion_primaryFilter_basicSet {B : Finset D} (hB : B.Nonempty) :
    (⋃ a ∈ B, PrimaryFilter.basicSet a) = PrimaryFilter.basicSet (finBSup B) := by
  ext F
  simp only [mem_iUnion, exists_prop, PrimaryFilter.mem_basicSet]
  exact (finBSup_mem_primaryFilter_iff hB).symm

/-- Finite union of basic ideal sets equals the basic set of `finBInf`. -/
theorem biUnion_primaryIdeal_basicSet {B : Finset D} (hB : B.Nonempty) :
    (⋃ a ∈ B, PrimaryIdeal.basicSet a) = PrimaryIdeal.basicSet (finBInf B) := by
  ext I
  simp only [mem_iUnion, exists_prop, PrimaryIdeal.mem_basicSet]
  exact (finBInf_mem_primaryIdeal_iff hB).symm

/-- Finite intersection of complemented basic filter sets $F_{\neg a}$ equals $F_{\neg(\vee B)}$. -/
theorem biInter_primaryFilter_basicSet_neg {B : Finset D} (hB : B.Nonempty) :
    (⋂ a ∈ B, PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg a)) =
      PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg (finBSup B)) := by
  ext F
  simp only [mem_iInter, PrimaryFilter.mem_basicSet, DoubleBooleanAlgebra.PrimaryFilter.neg_mem_iff,
    finBSup_mem_primaryFilter_iff hB, not_exists, not_and]

/-- Finite intersection of complemented basic ideal sets $I_{\lrcorner a}$ equals
$I_{\lrcorner(\wedge B)}$. -/
theorem biInter_primaryIdeal_basicSet_opp {B : Finset D} (hB : B.Nonempty) :
    (⋂ a ∈ B, PrimaryIdeal.basicSet (DoubleBooleanAlgebra.opp a)) =
      PrimaryIdeal.basicSet (DoubleBooleanAlgebra.opp (finBInf B)) := by
  ext I
  simp only [mem_iInter, PrimaryIdeal.mem_basicSet, DoubleBooleanAlgebra.PrimaryIdeal.opp_mem_iff,
    finBInf_mem_primaryIdeal_iff hB, not_exists, not_and]

/-- Every open subset of $(\mathcal{F}_{\mathrm{pr}}(\mathbf{D}), \mathcal{T})$ is a union of
finite intersections $\bigcap_{a \in B} F_{\neg a}$ over nonempty finite subsets
$B \subseteq D$. -/
theorem primaryFilter_isOpen_iff_exists_iUnion_finset {O : Set (PrimaryFilter D)} :
    IsOpen O ↔
      ∃ (J : Set (Finset D)), (∀ B ∈ J, B.Nonempty) ∧
        O = ⋃ B ∈ J, ⋂ a ∈ B, PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg a) := by
  constructor
  · intro hO
    let J : Set (Finset D) :=
      { B | B.Nonempty ∧
        (⋂ a ∈ B, PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg a)) ⊆ O }
    refine ⟨J, fun _ hB ↦ hB.1, Subset.antisymm ?_ ?_⟩
    · intro F hFO
      obtain ⟨_, ⟨x, rfl⟩, hFx, hxO⟩ :=
        primaryFilter_isTopologicalBasis_basicSet.exists_subset_of_mem_open hFO hO
      refine mem_biUnion (x := {DoubleBooleanAlgebra.neg x}) ?_ ?_
      · refine ⟨Finset.singleton_nonempty _, ?_⟩
        intro G hG
        simp only [Finset.mem_singleton, iInter_iInter_eq_left, PrimaryFilter.mem_basicSet,
          DoubleBooleanAlgebra.neg_neg_eq_inf_self] at hG
        exact hxO (G.infPart_mem_iff.mp hG)
      · simp only [Finset.mem_singleton, iInter_iInter_eq_left, PrimaryFilter.mem_basicSet,
          DoubleBooleanAlgebra.neg_neg_eq_inf_self]
        exact F.infPart_mem_iff.mpr hFx
    · exact iUnion₂_subset fun _ hB ↦ hB.2
  · rintro ⟨J, _, rfl⟩
    exact isOpen_biUnion fun B _ ↦
      B.finite_toSet.isOpen_biInter fun a _ ↦
        primaryFilter_isOpen_basicSet (DoubleBooleanAlgebra.neg a)

/-- Every open subset of $(\mathcal{I}_{\mathrm{pr}}(\mathbf{D}), \mathcal{J})$ is a union of
finite intersections $\bigcap_{a \in B} I_{\lrcorner a}$ over nonempty finite subsets
$B \subseteq D$. -/
theorem primaryIdeal_isOpen_iff_exists_iUnion_finset {O : Set (PrimaryIdeal D)} :
    IsOpen O ↔
      ∃ (J : Set (Finset D)), (∀ B ∈ J, B.Nonempty) ∧
        O = ⋃ B ∈ J, ⋂ a ∈ B, PrimaryIdeal.basicSet (DoubleBooleanAlgebra.opp a) := by
  constructor
  · intro hO
    let J : Set (Finset D) :=
      { B | B.Nonempty ∧
        (⋂ a ∈ B, PrimaryIdeal.basicSet (DoubleBooleanAlgebra.opp a)) ⊆ O }
    refine ⟨J, fun _ hB ↦ hB.1, Subset.antisymm ?_ ?_⟩
    · intro I hIO
      obtain ⟨_, ⟨x, rfl⟩, hIx, hxO⟩ :=
        primaryIdeal_isTopologicalBasis_basicSet.exists_subset_of_mem_open hIO hO
      refine mem_biUnion (x := {DoubleBooleanAlgebra.opp x}) ?_ ?_
      · refine ⟨Finset.singleton_nonempty _, ?_⟩
        intro K hK
        simp only [Finset.mem_singleton, iInter_iInter_eq_left, PrimaryIdeal.mem_basicSet,
          DoubleBooleanAlgebra.opp_opp_eq_sup_self] at hK
        exact hxO (K.supPart_mem_iff.mp hK)
      · simp only [Finset.mem_singleton, iInter_iInter_eq_left, PrimaryIdeal.mem_basicSet,
          DoubleBooleanAlgebra.opp_opp_eq_sup_self]
        exact I.supPart_mem_iff.mpr hIx
    · exact iUnion₂_subset fun _ hB ↦ hB.2
  · rintro ⟨J, _, rfl⟩
    exact isOpen_biUnion fun B _ ↦
      B.finite_toSet.isOpen_biInter fun a _ ↦
        primaryIdeal_isOpen_basicSet (DoubleBooleanAlgebra.opp a)

end PrimaryTopologies

/-! ### Alexander's Subbase Lemma and Stone-space property of primary spaces -/

section AlexanderAndStone

/-- **Alexander's Subbase Lemma**: if `S₀` is a subbase of closed sets of `(X, τ)` such that every
family `𝒞 ⊆ S₀` with the finite intersection property has nonempty intersection, then `(X, τ)` is
compact. -/
theorem alexander_subbase_compactSpace {X : Type*} [t : TopologicalSpace X]
    {S₀ : Set (Set X)} (ht : t = TopologicalSpace.generateFrom (compl '' S₀))
    (hfip : ∀ C : Set (Set X), C ⊆ S₀ →
      (∀ F : Finset (Set X), (F : Set (Set X)) ⊆ C → (⋂ s ∈ F, s).Nonempty) →
      (⋂₀ C).Nonempty) : CompactSpace X := by
  classical
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  by_contra hnot
  push Not at hnot
  obtain ⟨ι, U, hUopen, huniv, hnofin⟩ := hnot
  let NoFinCover : Set (Set (Set X)) :=
    { 𝒰 | (∀ u ∈ 𝒰, IsOpen u) ∧ ⋃₀ 𝒰 = univ ∧
      ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ 𝒰 → ⋃ u ∈ F, u ≠ univ }
  have hmem0 : Set.range U ∈ NoFinCover := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact hUopen i
    · rw [sUnion_range]
      exact Subset.antisymm (subset_univ _) huniv
    · intro F hF heq
      have hsub : ∀ u ∈ F, ∃ i : ι, U i = u := fun u hu ↦ hF hu
      choose idx hidx using hsub
      let tF : Finset ι := F.attach.image fun x ↦ idx x.1 x.2
      have hcov : univ ⊆ ⋃ i ∈ tF, U i := by
        intro x _
        have hx : x ∈ ⋃ u ∈ F, u := heq ▸ mem_univ x
        simp only [mem_iUnion] at hx ⊢
        obtain ⟨u, huF, hxu⟩ := hx
        refine ⟨idx u huF, Finset.mem_image.mpr ⟨⟨u, huF⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
        rwa [hidx u huF]
      exact hnofin tF hcov
  have hchain : ∀ c ⊆ NoFinCover, IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ ub ∈ NoFinCover, ∀ 𝒰 ∈ c, 𝒰 ⊆ ub := by
    intro c hc hch ⟨𝒰₀, h𝒰₀⟩
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun 𝒰 h𝒰 ↦ subset_sUnion_of_mem h𝒰⟩
    · rintro u ⟨𝒰, h𝒰c, hu𝒰⟩
      exact (hc h𝒰c).1 u hu𝒰
    · refine Subset.antisymm (subset_univ _) ?_
      rw [← (hc h𝒰₀).2.1]
      exact sUnion_mono (subset_sUnion_of_mem h𝒰₀)
    · intro F hF heq
      have hF_in : ∀ (G : Finset (Set X)), (G : Set (Set X)) ⊆ ⋃₀ c →
          ∃ 𝒰 ∈ c, (G : Set (Set X)) ⊆ 𝒰 := by
        intro G
        induction G using Finset.induction_on with
        | empty => intro _; exact ⟨𝒰₀, h𝒰₀, by simp⟩
        | insert a s ha ih =>
          intro hGs
          have ha_in : a ∈ ⋃₀ c := hGs (Finset.mem_insert_self a s)
          obtain ⟨𝒰₁, h𝒰₁, ha𝒰₁⟩ := ha_in
          obtain ⟨𝒰₂, h𝒰₂, hs𝒰₂⟩ := ih fun u hu ↦ hGs (Finset.mem_insert_of_mem hu)
          rcases hch.total h𝒰₁ h𝒰₂ with h12 | h21
          · refine ⟨𝒰₂, h𝒰₂, ?_⟩
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hus
            · exact h12 ha𝒰₁
            · exact hs𝒰₂ hus
          · refine ⟨𝒰₁, h𝒰₁, ?_⟩
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hus
            · exact ha𝒰₁
            · exact h21 (hs𝒰₂ hus)
      obtain ⟨𝒰, h𝒰c, hF𝒰⟩ := hF_in F hF
      exact (hc h𝒰c).2.2 F hF𝒰 heq
  obtain ⟨ℳ, hℳ0, hℳmax⟩ := zorn_subset_nonempty NoFinCover hchain (Set.range U) hmem0
  have hℳopen := hℳmax.prop.1
  have hℳcov := hℳmax.prop.2.1
  have hℳnofin := hℳmax.prop.2.2
  have hnotMem_cover : ∀ u : Set X, IsOpen u → u ∉ ℳ →
      ∃ F : Finset (Set X), (F : Set (Set X)) ⊆ ℳ ∧ u ∪ ⋃ w ∈ F, w = univ := by
    intro u huopen huℳ
    have hnot_in : insert u ℳ ∉ NoFinCover := fun hins ↦
      huℳ (hℳmax.eq_of_subset hins (subset_insert u ℳ) ▸ mem_insert u ℳ)
    have hnot_nofin :
        ¬ ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ insert u ℳ → ⋃ w ∈ F, w ≠ univ := by
      intro hall
      apply hnot_in
      refine ⟨fun w hw ↦ ?_, Subset.antisymm (subset_univ _)
        (hℳcov ▸ sUnion_mono (subset_insert u ℳ)), hall⟩
      rcases mem_insert_iff.mp hw with rfl | hwℳ
      · exact huopen
      · exact hℳopen w hwℳ
    push Not at hnot_nofin
    obtain ⟨F, hFsub, hFcov⟩ := hnot_nofin
    refine ⟨F.erase u, ?_, Subset.antisymm (subset_univ _) ?_⟩
    · intro w hw
      have hw' := Finset.mem_erase.mp hw
      rcases mem_insert_iff.mp (hFsub hw'.2) with rfl | hwℳ
      · exact absurd rfl hw'.1
      · exact hwℳ
    · intro x _
      have hx : x ∈ ⋃ w ∈ F, w := hFcov ▸ mem_univ x
      simp only [mem_iUnion] at hx
      obtain ⟨w, hwF, hxw⟩ := hx
      by_cases hwu : w = u
      · exact Or.inl (hwu ▸ hxw)
      · exact Or.inr (mem_biUnion (Finset.mem_erase.mpr ⟨hwu, hwF⟩) hxw)
  have hℳdown : ∀ u v : Set X, IsOpen u → u ⊆ v → v ∈ ℳ → u ∈ ℳ := by
    intro u v huopen huv hvℳ
    by_contra huℳ
    obtain ⟨F, hFsub, hFcov⟩ := hnotMem_cover u huopen huℳ
    refine hℳnofin (insert v F) ?_ (Subset.antisymm (subset_univ _) ?_)
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwF
      · exact hvℳ
      · exact hFsub hwF
    · intro x _
      have hx : x ∈ u ∪ ⋃ w ∈ F, w := hFcov ▸ mem_univ x
      rcases hx with hxu | hxF
      · exact mem_biUnion (Finset.mem_insert_self v F) (huv hxu)
      · simp only [mem_iUnion] at hxF
        obtain ⟨w, hwF, hxw⟩ := hxF
        exact mem_biUnion (Finset.mem_insert_of_mem hwF) hxw
  have hℳinter : ∀ u v : Set X, IsOpen u → IsOpen v → u ∩ v ∈ ℳ → u ∈ ℳ ∨ v ∈ ℳ := by
    intro u v huopen hvopen huvℳ
    by_contra hboth
    rw [not_or] at hboth
    obtain ⟨F₁, hF₁sub, hF₁cov⟩ := hnotMem_cover u huopen hboth.1
    obtain ⟨F₂, hF₂sub, hF₂cov⟩ := hnotMem_cover v hvopen hboth.2
    refine hℳnofin (insert (u ∩ v) (F₁ ∪ F₂)) ?_ (Subset.antisymm (subset_univ _) ?_)
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw12
      · exact huvℳ
      · rcases Finset.mem_union.mp hw12 with hw1 | hw2
        · exact hF₁sub hw1
        · exact hF₂sub hw2
    · intro x _
      have hx1 : x ∈ u ∪ ⋃ w ∈ F₁, w := hF₁cov ▸ mem_univ x
      have hx2 : x ∈ v ∪ ⋃ w ∈ F₂, w := hF₂cov ▸ mem_univ x
      rcases hx1 with hxu | hxF₁
      · rcases hx2 with hxv | hxF₂
        · exact mem_biUnion (Finset.mem_insert_self _ _) ⟨hxu, hxv⟩
        · simp only [mem_iUnion] at hxF₂
          obtain ⟨w, hw, hxw⟩ := hxF₂
          exact mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)) hxw
      · simp only [mem_iUnion] at hxF₁
        obtain ⟨w, hw, hxw⟩ := hxF₁
        exact mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)) hxw
  let C : Set (Set X) := { c ∈ S₀ | cᶜ ∈ ℳ }
  have hCsub : C ⊆ S₀ := fun _ hc ↦ hc.1
  have hCfip : ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ C → (⋂ s ∈ F, s).Nonempty := by
    intro F hFC
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcov : ⋃ w ∈ F.image compl, w = univ := by
      ext x
      simp only [mem_iUnion, Finset.mem_image, mem_univ, iff_true]
      have hx : x ∉ ⋂ s ∈ F, s := by rw [hemp]; exact notMem_empty x
      simp only [mem_iInter, not_forall] at hx
      obtain ⟨s, hsF, hxs⟩ := hx
      exact ⟨sᶜ, ⟨s, hsF, rfl⟩, hxs⟩
    refine hℳnofin (F.image compl) ?_ hcov
    intro w hw
    obtain ⟨s, hsF, rfl⟩ := Finset.mem_image.mp hw
    exact (hFC hsF).2
  obtain ⟨x, hxC⟩ := hfip C hCsub hCfip
  have hxℳ : x ∈ ⋃₀ ℳ := hℳcov ▸ mem_univ x
  obtain ⟨u, huℳ, hxu⟩ := hxℳ
  have huopen : IsOpen u := hℳopen u huℳ
  have hu_gen : TopologicalSpace.GenerateOpen (compl '' S₀) u := by
    change @IsOpen X t u at huopen
    rw [ht] at huopen
    exact huopen
  have hsub_in_ℳ : ∀ v : Set X, TopologicalSpace.GenerateOpen (compl '' S₀) v →
      x ∈ v → v ∈ ℳ → False := by
    intro v hv
    induction hv with
    | basic s hs =>
      intro hxs hsℳ
      obtain ⟨c, hcS₀, rfl⟩ := hs
      have hcC : c ∈ C := ⟨hcS₀, hsℳ⟩
      exact hxs (hxC c hcC)
    | univ =>
      intro _ hunivℳ
      exact hℳnofin {univ}
        (by intro w hw; rw [Finset.mem_singleton.mp hw]; exact hunivℳ) (by simp)
    | inter s₁ s₂ hs₁ hs₂ ih₁ ih₂ =>
      intro hx12 h12ℳ
      have ho₁ : IsOpen s₁ := by rw [ht]; exact hs₁
      have ho₂ : IsOpen s₂ := by rw [ht]; exact hs₂
      rcases hℳinter s₁ s₂ ho₁ ho₂ h12ℳ with h₁ | h₂
      · exact ih₁ hx12.1 h₁
      · exact ih₂ hx12.2 h₂
    | sUnion S hS ih =>
      intro hxS hSℳ
      obtain ⟨w, hwS, hxw⟩ := hxS
      have hwopen : IsOpen w := by rw [ht]; exact hS w hwS
      have hwℳ : w ∈ ℳ := hℳdown w (⋃₀ S) hwopen (subset_sUnion_of_mem hwS) hSℳ
      exact ih w hwS hxw hwℳ
  exact hsub_in_ℳ u hu_gen hxu huℳ

open scoped PrimarySpace

variable {D : Type*} [DoubleBooleanAlgebra D]

private lemma finset_inf_mem_primaryFilter (G : PrimaryFilter D) (s : Finset D)
    (hs : ∀ a ∈ s, a ∈ G) : (s.inf DoubleBooleanAlgebra.toInfSubalgebra).1 ∈ G := by
  classical
  have hmem : s.inf DoubleBooleanAlgebra.toInfSubalgebra ∈ G.toFilter.toInfPFilter := by
    induction s using Finset.induction_on with
    | empty =>
      change (⊤ : DoubleBooleanAlgebra.InfSubalgebra D).1 ∈ G
      rw [DoubleBooleanAlgebra.InfSubalgebra.coe_top_eq_neg_bot]
      exact G.neg_bot_mem
    | insert a t _ ih =>
      rw [Finset.inf_insert]
      exact G.toFilter.toInfPFilter.inf_mem
        (G.infPart_mem_iff.mpr (hs a (Finset.mem_insert_self a t)))
        (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
  exact hmem

private lemma finset_sup_mem_primaryIdeal (J : PrimaryIdeal D) (s : Finset D)
    (hs : ∀ a ∈ s, a ∈ J) : (s.sup DoubleBooleanAlgebra.toSupSubalgebra).1 ∈ J := by
  classical
  have hmem : s.sup DoubleBooleanAlgebra.toSupSubalgebra ∈ J.toIdeal.toSupIdeal := by
    induction s using Finset.induction_on with
    | empty =>
      change (⊥ : DoubleBooleanAlgebra.SupSubalgebra D).1 ∈ J
      rw [DoubleBooleanAlgebra.SupSubalgebra.coe_bot_eq_opp_top]
      exact J.opp_top_mem
    | insert a t _ ih =>
      rw [Finset.sup_insert]
      exact J.toIdeal.toSupIdeal.sup_mem
        (J.supPart_mem_iff.mpr (hs a (Finset.mem_insert_self a t)))
        (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
  exact hmem

/-- The primary-filter space $(\mathcal{F}_{\mathrm{pr}}(\mathbf{D}), \mathcal{T})$ is compact. -/
theorem primaryFilter_compactSpace : CompactSpace (PrimaryFilter D) := by
  refine alexander_subbase_compactSpace (S₀ := primaryFilterClosedSubbase D) rfl ?_
  intro C hCsub hfip
  let S : Set D := { a : D | PrimaryFilter.basicSet a ∈ C }
  have hprop : (DoubleBooleanAlgebra.Filter.generate S).IsProper := by
    rw [DoubleBooleanAlgebra.Filter.isProper_iff_bot_notMem]
    intro hbot
    rw [DoubleBooleanAlgebra.Filter.mem_generate_iff] at hbot
    obtain ⟨s, hsS, hsbot⟩ := hbot
    classical
    let Fset : Finset (Set (PrimaryFilter D)) := s.image PrimaryFilter.basicSet
    have hFsub : (Fset : Set (Set (PrimaryFilter D))) ⊆ C := by
      intro U hU
      obtain ⟨a, has, rfl⟩ := Finset.mem_image.mp hU
      exact hsS has
    obtain ⟨G, hG⟩ := hfip Fset hFsub
    have hmem : ∀ a ∈ s, a ∈ G := fun a has ↦
      (mem_iInter₂.mp hG) (PrimaryFilter.basicSet a) (Finset.mem_image_of_mem _ has)
    exact G.bot_notMem (G.mem_of_dbaLE hsbot (finset_inf_mem_primaryFilter G s hmem))
  obtain ⟨G, hSG⟩ := hprop.exists_le_primaryFilter
  refine ⟨G, fun U hUC ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hCsub hUC
  exact hSG (DoubleBooleanAlgebra.Filter.subset_generate S hUC)

/-- The primary-ideal space $(\mathcal{I}_{\mathrm{pr}}(\mathbf{D}), \mathcal{J})$ is compact. -/
theorem primaryIdeal_compactSpace : CompactSpace (PrimaryIdeal D) := by
  refine alexander_subbase_compactSpace (S₀ := primaryIdealClosedSubbase D) rfl ?_
  intro C hCsub hfip
  let S : Set D := { a : D | PrimaryIdeal.basicSet a ∈ C }
  have hprop : (DoubleBooleanAlgebra.Ideal.generate S).IsProper := by
    rw [DoubleBooleanAlgebra.Ideal.isProper_iff_top_notMem]
    intro htop
    rw [DoubleBooleanAlgebra.Ideal.mem_generate_iff] at htop
    obtain ⟨s, hsS, hstop⟩ := htop
    classical
    let Fset : Finset (Set (PrimaryIdeal D)) := s.image PrimaryIdeal.basicSet
    have hFsub : (Fset : Set (Set (PrimaryIdeal D))) ⊆ C := by
      intro U hU
      obtain ⟨a, has, rfl⟩ := Finset.mem_image.mp hU
      exact hsS has
    obtain ⟨J, hJ⟩ := hfip Fset hFsub
    have hmem : ∀ a ∈ s, a ∈ J := fun a has ↦
      (mem_iInter₂.mp hJ) (PrimaryIdeal.basicSet a) (Finset.mem_image_of_mem _ has)
    exact J.top_notMem (J.mem_of_dbaLE hstop (finset_sup_mem_primaryIdeal J s hmem))
  obtain ⟨J, hSJ⟩ := hprop.exists_le_primaryIdeal
  refine ⟨J, fun U hUC ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hCsub hUC
  exact hSJ (DoubleBooleanAlgebra.Ideal.subset_generate S hUC)

/-- $(\mathcal{F}_{\mathrm{pr}}(\mathbf{D}), \mathcal{T})$ is totally separated. -/
theorem primaryFilter_totallySeparatedSpace : TotallySeparatedSpace (PrimaryFilter D) := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro F₁ F₂ hne
  have hex : ∃ x : D, x ∈ F₁ ∧ x ∉ F₂ := by
    by_contra hall
    push Not at hall
    apply hne
    refine SetLike.ext fun x ↦ ⟨hall x, fun hx₂ ↦ ?_⟩
    by_contra hx₁
    have hnx₁ : DoubleBooleanAlgebra.neg x ∈ F₁ := F₁.neg_mem_iff.mpr hx₁
    exact (F₂.neg_mem_iff.mp (hall _ hnx₁)) hx₂
  obtain ⟨x, hx₁, hx₂⟩ := hex
  exact ⟨PrimaryFilter.basicSet x, primaryFilter_isClopen_basicSet x, hx₁, hx₂⟩

/-- $(\mathcal{I}_{\mathrm{pr}}(\mathbf{D}), \mathcal{J})$ is totally separated. -/
theorem primaryIdeal_totallySeparatedSpace : TotallySeparatedSpace (PrimaryIdeal D) := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro I₁ I₂ hne
  have hex : ∃ x : D, x ∈ I₁ ∧ x ∉ I₂ := by
    by_contra hall
    push Not at hall
    apply hne
    refine SetLike.ext fun x ↦ ⟨hall x, fun hx₂ ↦ ?_⟩
    by_contra hx₁
    have hox₁ : DoubleBooleanAlgebra.opp x ∈ I₁ := I₁.opp_mem_iff.mpr hx₁
    exact (I₂.opp_mem_iff.mp (hall _ hox₁)) hx₂
  obtain ⟨x, hx₁, hx₂⟩ := hex
  exact ⟨PrimaryIdeal.basicSet x, primaryIdeal_isClopen_basicSet x, hx₁, hx₂⟩

/-- The primary-filter space $(\mathcal{F}_{\mathrm{pr}}(\mathbf{D}), \mathcal{T})$ is a Stone
space (compact and totally separated). -/
theorem primaryFilter_isStoneSpace : IsStoneSpace (PrimaryFilter D) :=
  ⟨primaryFilter_compactSpace, primaryFilter_totallySeparatedSpace⟩

/-- The primary-ideal space $(\mathcal{I}_{\mathrm{pr}}(\mathbf{D}), \mathcal{J})$ is a Stone
space (compact and totally separated). -/
theorem primaryIdeal_isStoneSpace : IsStoneSpace (PrimaryIdeal D) :=
  ⟨primaryIdeal_compactSpace, primaryIdeal_totallySeparatedSpace⟩

/-- The primary-filter space $(\mathcal{F}_{\mathrm{pr}}(\mathbf{D}), \mathcal{T})$ is Hausdorff
(`T2Space`). -/
theorem primaryFilter_t2Space : T2Space (PrimaryFilter D) :=
  primaryFilter_isStoneSpace.t2Space

/-- The primary-ideal space $(\mathcal{I}_{\mathrm{pr}}(\mathbf{D}), \mathcal{J})$ is Hausdorff
(`T2Space`). -/
theorem primaryIdeal_t2Space : T2Space (PrimaryIdeal D) :=
  primaryIdeal_isStoneSpace.t2Space

/-- The primary-filter space $(\mathcal{F}_{\mathrm{pr}}(\mathbf{D}), \mathcal{T})$ is totally
disconnected (`TotallyDisconnectedSpace`). -/
theorem primaryFilter_totallyDisconnectedSpace : TotallyDisconnectedSpace (PrimaryFilter D) :=
  primaryFilter_isStoneSpace.totallyDisconnectedSpace

/-- The primary-ideal space $(\mathcal{I}_{\mathrm{pr}}(\mathbf{D}), \mathcal{J})$ is totally
disconnected (`TotallyDisconnectedSpace`). -/
theorem primaryIdeal_totallyDisconnectedSpace : TotallyDisconnectedSpace (PrimaryIdeal D) :=
  primaryIdeal_isStoneSpace.totallyDisconnectedSpace

end AlexanderAndStone

end Papers.arxiv_2103_11387
