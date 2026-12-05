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

public import Papers.arxiv_2103_11387.PrimaryContext
public import Papers.arxiv_2103_11387.ClassicalRepresentation
public import Papers.arxiv_2103_11387.AlgebraicProperties

/-!
# Topological Representation Theorems for Double Boolean Algebras

Formalization of the second half of Section 5 (`Representation theorem for dBas`) of Prosenjit
Howlader and Mohua Banerjee, *Topological Representation of Double Boolean Algebras*
(`arXiv:2103.11387`, `2021-03-21`), under standard Lean axioms.

## Main declarations

- `reprClopenProto`, `reprClopenSemi`: the canonical clopen object-oriented protoconcept and
  (for pure dBas) clopen object-oriented semiconcept $(F_{\neg x}, I_x)$ for each $x \in D$.
- `isClopen_primaryFilter_exists_infPart`, `isClopen_primaryIdeal_exists_supPart`,
  `clopenOOProtoconcept_pure_iff`: characterization of clopen sets in
  $\mathcal{F}_{\mathrm{pr}}(\mathbf{D})$ and $\mathcal{I}_{\mathrm{pr}}(\mathbf{D})$ and the
  Characterization Theorem for pure elements of
  $\underline{\mathfrak{R}}^T(\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D}))$.
- `complStandardRel_iff_forall_pure_clopenProto`,
  `complStandardRel_iff_forall_clopenSemi`: Stone-context separation property for
  $\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$.
- `reprClopenProtoHom`, `reprClopenProtoHom_isQuasiInjective`,
  `pureSubalgebraIsoClopenSemi`, `reprClopenProtoHom_injective`: topological representation
  theorem for arbitrary dBas, their pure subalgebras, and contextual dBas.
- `primaryFilter_eq_basicSet_of_finite`, `primaryFilter_discreteTopology`,
  `primaryIdeal_eq_basicSet_of_finite`, `primaryIdeal_discreteTopology`: discreteness of
  $(\mathcal{F}_{\mathrm{pr}}(\mathbf{D}), \mathcal{T})$ and
  $(\mathcal{I}_{\mathrm{pr}}(\mathbf{D}), \mathcal{J})$ for finite dBas via atom joins and
  coatom meets.
- `primaryFilter_basicSet_neg_eq_neg_inf_self`: $F_{\neg a} = F_{\neg(a \sqcap a)}$.
- `fullyContextualIsoClopenProto`, `fullyContextualPrimaryTopContextHomeo`: topological
  representation theorem for fully contextual dBas and its homeomorphism corollary.
- `pureIsoClopenSemi`, `purePrimaryTopContextHomeo`: topological representation theorem for pure
  dBas and its homeomorphism corollary.
- `booleanAlgebraIsoClopenSemi`, `booleanAlgebraIsoClopenProto`: topological representation
  corollaries for Boolean algebras.

## Source correspondence

- `main.tex` (`arXiv:2103.11387`, `2021-03-21`), Section 5:
  - `Proposition \ref{semicon}`: `reprClopenProto`, `reprClopenSemi`.
  - `Theorem \ref{characterization}`: `clopenOOProtoconcept_pure_iff`,
    `clopenOOProtoconcept_infPart_iff`, `clopenOOProtoconcept_supPart_iff`.
  - `Corollary \ref{property-ston}`: `complStandardRel_iff_forall_pure_clopenProto`,
    `complStandardRel_iff_forall_clopenSemi`.
  - `Theorem \ref{embedding of dBa}`: `reprClopenProtoHom`, `reprClopenProtoHom_isQuasiInjective`,
    `pureSubalgebraIsoClopenSemi`, `reprClopenProtoHom_injective`.
  - Finite discrete spaces proposition: `primaryFilter_eq_basicSet_of_finite`,
    `primaryFilter_discreteTopology`, `primaryIdeal_eq_basicSet_of_finite`,
    `primaryIdeal_discreteTopology`.
  - `Lemma \ref{reqfcdBa}`: `primaryFilter_basicSet_neg_eq_neg_inf_self`.
  - `Theorem \ref{iso-fullycxt dBa}` & Corollary: `fullyContextualIsoClopenProto`,
    `fullyContextualPrimaryTopContextHomeo`.
  - `Theorem \ref{RTDBA}` & Corollary: `pureIsoClopenSemi`, `purePrimaryTopContextHomeo`.
  - `Corollary \ref{boolean algebra}`: `booleanAlgebraIsoClopenSemi`,
    `booleanAlgebraIsoClopenProto`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_11387

open Set Function Concept Order
open Order.DoubleBooleanAlgebra (PrimaryFilter PrimaryIdeal complStandardRel
  InfSubalgebra SupSubalgebra PureSubalgebra IsPure IsContextual IsFullyContextual)
open scoped Order.DoubleBooleanAlgebra PrimarySpace

/-! ### Clopen protoconcepts and semiconcepts $(F_{\neg x}, I_x)$ -/

section ClopenPairs

variable {D : Type*} [DoubleBooleanAlgebra D]

/-- For every $x \in D$, $(F_{\neg x}, I_x)$ is a clopen object-oriented protoconcept of
$\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$. -/
def reprClopenProto (x : D) : ClopenOOProtoconcept (primaryCTSCR D).toTopContext where
  toOOProtoconcept := standardOOProtoconceptHom (D := D) x
  isClopen_extent := primaryFilter_isClopen_basicSet (DoubleBooleanAlgebra.neg x)
  isClopen_intent := primaryIdeal_isClopen_basicSet x

@[simp, grind =] theorem reprClopenProto_extent (x : D) :
    (reprClopenProto x).extent = PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x) := rfl

@[simp, grind =] theorem reprClopenProto_intent (x : D) :
    (reprClopenProto x).intent = PrimaryIdeal.basicSet x := rfl

/-- When $\mathbf{D}$ is pure, $(F_{\neg x}, I_x)$ is a clopen object-oriented semiconcept of
$\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$ for every $x \in D$. -/
def reprClopenSemi [IsPure D] (x : D) : ClopenOOSemiconcept (primaryCTSCR D).toTopContext where
  toOOSemiconcept := pureOOSemiconceptHom (D := D) x
  isClopen_extent := primaryFilter_isClopen_basicSet (DoubleBooleanAlgebra.neg x)
  isClopen_intent := primaryIdeal_isClopen_basicSet x

@[simp, grind =] theorem reprClopenSemi_extent [IsPure D] (x : D) :
    (reprClopenSemi x).extent = PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x) := rfl

@[simp, grind =] theorem reprClopenSemi_intent [IsPure D] (x : D) :
    (reprClopenSemi x).intent = PrimaryIdeal.basicSet x := rfl

end ClopenPairs

/-! ### Characterization theorem for clopen pure protoconcepts and semiconcepts -/

section Characterization

variable {D : Type*} [DoubleBooleanAlgebra D]

/-- Every clopen subset $A \subseteq \mathcal{F}_{\mathrm{pr}}(\mathbf{D})$ equals $F_x$ for
some $x \in D_\sqcap$. -/
theorem isClopen_primaryFilter_exists_infPart {A : Set (PrimaryFilter D)} (hA : IsClopen A) :
    ∃ x : D, x ⊓ x = x ∧ A = PrimaryFilter.basicSet x := by
  classical
  obtain ⟨J, hJne, hAc_eq⟩ := primaryFilter_isOpen_iff_exists_iUnion_finset.mp hA.compl.isOpen
  have _ : CompactSpace (PrimaryFilter D) := primaryFilter_compactSpace
  have hAc_compact : IsCompact Aᶜ := hA.isOpen.isClosed_compl.isCompact
  let U : J → Set (PrimaryFilter D) :=
    fun j ↦ PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg (finBSup j.1))
  have hU_open : ∀ j : J, IsOpen (U j) := fun j ↦ primaryFilter_isOpen_basicSet _
  have hAc_sub : Aᶜ ⊆ ⋃ j : J, U j := by
    intro F hF
    rw [hAc_eq] at hF
    obtain ⟨B, hBJ, hFB⟩ := mem_iUnion₂.mp hF
    refine mem_iUnion.mpr ⟨⟨B, hBJ⟩, ?_⟩
    change F ∈ PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg (finBSup B))
    rwa [← biInter_primaryFilter_basicSet_neg (hJne B hBJ)]
  obtain ⟨E, hEcov⟩ := hAc_compact.elim_finite_subcover U hU_open hAc_sub
  by_cases hEne : E.Nonempty
  · let Bfin : Finset D := E.image fun j ↦ finBSup j.1
    have hBne : Bfin.Nonempty := hEne.image _
    refine ⟨finInf Bfin ⊓ finInf Bfin, DoubleBooleanAlgebra.inf_idem_inf _ _, ?_⟩
    rw [PrimaryFilter.basicSet_infPart]
    ext F
    rw [← not_iff_not, ← mem_compl_iff]
    constructor
    · intro hFAc hFmem
      obtain ⟨j, hjE, hFj⟩ := mem_iUnion₂.mp (hEcov hFAc)
      have hmem_j : finBSup j.1 ∈ F :=
        (finInf_mem_filter_iff (F := F.toFilter) hBne).mp hFmem (finBSup j.1)
          (Finset.mem_image_of_mem _ hjE)
      exact (F.neg_mem_iff.mp hFj) hmem_j
    · intro hnot
      have hnot_all : ¬ ∀ y ∈ Bfin, y ∈ F.toFilter := by
        rwa [← finInf_mem_filter_iff (F := F.toFilter) hBne]
      push Not at hnot_all
      obtain ⟨y, hyB, hyF⟩ := hnot_all
      obtain ⟨j, hjE, rfl⟩ := Finset.mem_image.mp hyB
      have hFj : F ∈ U j := F.neg_mem_iff.mpr hyF
      have hFint : F ∈ ⋂ a ∈ j.1, PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg a) := by
        rwa [biInter_primaryFilter_basicSet_neg (hJne j.1 j.2)]
      rw [hAc_eq]
      exact mem_biUnion j.2 hFint
  · rw [Finset.not_nonempty_iff_eq_empty] at hEne
    subst hEne
    have hAc_empty : Aᶜ = ∅ := by
      refine Subset.antisymm (hEcov.trans ?_) (empty_subset _)
      simp
    have hA_univ : A = univ := compl_empty_iff.mp hAc_empty
    refine ⟨DoubleBooleanAlgebra.neg (⊥ : D), DoubleBooleanAlgebra.neg_inf_neg_self ⊥, ?_⟩
    rw [hA_univ, PrimaryFilter.basicSet_neg_bot]

/-- Every clopen subset $B \subseteq \mathcal{I}_{\mathrm{pr}}(\mathbf{D})$ equals $I_y$ for
some $y \in D_\sqcup$. -/
theorem isClopen_primaryIdeal_exists_supPart {B : Set (PrimaryIdeal D)} (hB : IsClopen B) :
    ∃ y : D, y ⊔ y = y ∧ B = PrimaryIdeal.basicSet y := by
  classical
  obtain ⟨J, hJne, hBc_eq⟩ := primaryIdeal_isOpen_iff_exists_iUnion_finset.mp hB.compl.isOpen
  have _ : CompactSpace (PrimaryIdeal D) := primaryIdeal_compactSpace
  have hBc_compact : IsCompact Bᶜ := hB.isOpen.isClosed_compl.isCompact
  let U : J → Set (PrimaryIdeal D) :=
    fun j ↦ PrimaryIdeal.basicSet (DoubleBooleanAlgebra.opp (finBInf j.1))
  have hU_open : ∀ j : J, IsOpen (U j) := fun j ↦ primaryIdeal_isOpen_basicSet _
  have hBc_sub : Bᶜ ⊆ ⋃ j : J, U j := by
    intro I hI
    rw [hBc_eq] at hI
    obtain ⟨C, hCJ, hIC⟩ := mem_iUnion₂.mp hI
    refine mem_iUnion.mpr ⟨⟨C, hCJ⟩, ?_⟩
    change I ∈ PrimaryIdeal.basicSet (DoubleBooleanAlgebra.opp (finBInf C))
    rwa [← biInter_primaryIdeal_basicSet_opp (hJne C hCJ)]
  obtain ⟨E, hEcov⟩ := hBc_compact.elim_finite_subcover U hU_open hBc_sub
  by_cases hEne : E.Nonempty
  · let Cfin : Finset D := E.image fun j ↦ finBInf j.1
    have hCne : Cfin.Nonempty := hEne.image _
    refine ⟨finSup Cfin ⊔ finSup Cfin, DoubleBooleanAlgebra.sup_idem_sup _ _, ?_⟩
    rw [PrimaryIdeal.basicSet_supPart]
    ext I
    rw [← not_iff_not, ← mem_compl_iff]
    constructor
    · intro hIBc hImem
      obtain ⟨j, hjE, hIj⟩ := mem_iUnion₂.mp (hEcov hIBc)
      have hmem_j : finBInf j.1 ∈ I :=
        (finSup_mem_ideal_iff (I := I.toIdeal) hCne).mp hImem (finBInf j.1)
          (Finset.mem_image_of_mem _ hjE)
      exact (I.opp_mem_iff.mp hIj) hmem_j
    · intro hnot
      have hnot_all : ¬ ∀ y ∈ Cfin, y ∈ I.toIdeal := by
        rwa [← finSup_mem_ideal_iff (I := I.toIdeal) hCne]
      push Not at hnot_all
      obtain ⟨y, hyC, hyI⟩ := hnot_all
      obtain ⟨j, hjE, rfl⟩ := Finset.mem_image.mp hyC
      have hIj : I ∈ U j := I.opp_mem_iff.mpr hyI
      have hIint : I ∈ ⋂ a ∈ j.1, PrimaryIdeal.basicSet (DoubleBooleanAlgebra.opp a) := by
        rwa [biInter_primaryIdeal_basicSet_opp (hJne j.1 j.2)]
      rw [hBc_eq]
      exact mem_biUnion j.2 hIint
  · rw [Finset.not_nonempty_iff_eq_empty] at hEne
    subst hEne
    have hBc_empty : Bᶜ = ∅ := by
      refine Subset.antisymm (hEcov.trans ?_) (empty_subset _)
      simp
    have hB_univ : B = univ := compl_empty_iff.mp hBc_empty
    refine ⟨DoubleBooleanAlgebra.opp (⊤ : D), DoubleBooleanAlgebra.opp_sup_opp_self ⊤, ?_⟩
    rw [hB_univ, PrimaryIdeal.basicSet_opp_top]

/-- Characterization of meet-idempotent clopen protoconcepts:
$c \in \mathfrak{R}^T(\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D}))_\sqcap$ iff $c = (F_{\neg x}, I_x)$
for some $x \in D_\sqcap$. -/
theorem clopenOOProtoconcept_infPart_iff
    (c : ClopenOOProtoconcept (primaryCTSCR D).toTopContext) :
    c ⊓ c = c ↔ ∃ x : D, x ⊓ x = x ∧ c = reprClopenProto x := by
  constructor
  · intro hc
    obtain ⟨z, hz, hzeq⟩ := isClopen_primaryFilter_exists_infPart c.isClopen_extent
    refine ⟨DoubleBooleanAlgebra.neg z, DoubleBooleanAlgebra.neg_inf_neg_self z, ?_⟩
    apply ClopenOOProtoconcept.ext
    · change c.toOOProtoconcept.extent =
        PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg (DoubleBooleanAlgebra.neg z))
      rw [DoubleBooleanAlgebra.neg_neg_eq_inf_self, hz, hzeq]
    · have hi : c.intent = objNec (primaryCTSCR D).rel c.extent := by
        have h := congrArg ClopenOOProtoconcept.intent hc
        simpa only [ClopenOOProtoconcept.inf_intent, union_self] using h.symm
      rw [hi]
      change objNec complStandardRel c.toOOProtoconcept.extent =
        PrimaryIdeal.basicSet (DoubleBooleanAlgebra.neg z)
      rw [hzeq, primaryFilter_objNec_basicSet]
  · rintro ⟨x, hx, rfl⟩
    apply ClopenOOProtoconcept.ext
    · exact union_self _
    · change objNec complStandardRel
          (PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x) ∪
            PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x)) =
        PrimaryIdeal.basicSet x
      rw [union_self, primaryFilter_objNec_basicSet, DoubleBooleanAlgebra.neg_neg_eq_inf_self, hx]

/-- Characterization of join-idempotent clopen protoconcepts:
$c \in \mathfrak{R}^T(\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D}))_\sqcup$ iff $c = (F_{\neg x}, I_x)$
for some $x \in D_\sqcup$. -/
theorem clopenOOProtoconcept_supPart_iff
    (c : ClopenOOProtoconcept (primaryCTSCR D).toTopContext) :
    c ⊔ c = c ↔ ∃ x : D, x ⊔ x = x ∧ c = reprClopenProto x := by
  constructor
  · intro hc
    obtain ⟨y, hy, hyeq⟩ := isClopen_primaryIdeal_exists_supPart c.isClopen_intent
    refine ⟨y, hy, ?_⟩
    apply ClopenOOProtoconcept.ext
    · have he : c.extent = propPos (primaryCTSCR D).rel c.intent := by
        have h := congrArg ClopenOOProtoconcept.extent hc
        simpa only [ClopenOOProtoconcept.sup_extent, inter_self] using h.symm
      rw [he]
      change propPos complStandardRel c.toOOProtoconcept.intent =
        PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg y)
      rw [hyeq, primaryIdeal_propPos_basicSet, hy]
    · exact hyeq
  · rintro ⟨x, hx, rfl⟩
    apply ClopenOOProtoconcept.ext
    · change propPos complStandardRel
          (PrimaryIdeal.basicSet x ∩ PrimaryIdeal.basicSet x) =
        PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x)
      rw [inter_self, primaryIdeal_propPos_basicSet, hx]
    · exact inter_self _

/-- **Characterization Theorem**:
$(A, B) \in \mathfrak{R}^T(\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D}))_p$ iff $(A, B) =
(F_{\neg x}, I_x)$ for some $x \in D_p$. -/
theorem clopenOOProtoconcept_pure_iff
    (c : ClopenOOProtoconcept (primaryCTSCR D).toTopContext) :
    (c ⊓ c = c ∨ c ⊔ c = c) ↔ ∃ x : D, (x ⊓ x = x ∨ x ⊔ x = x) ∧ c = reprClopenProto x := by
  constructor
  · rintro (hc | hc)
    · obtain ⟨x, hx, rfl⟩ := (clopenOOProtoconcept_infPart_iff c).mp hc
      exact ⟨x, Or.inl hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := (clopenOOProtoconcept_supPart_iff c).mp hc
      exact ⟨x, Or.inr hx, rfl⟩
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl ((clopenOOProtoconcept_infPart_iff _).mpr ⟨x, hx, rfl⟩)
    · exact Or.inr ((clopenOOProtoconcept_supPart_iff _).mpr ⟨x, hx, rfl⟩)

/-- Every clopen object-oriented semiconcept of $\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$ has the
form $(F_{\neg x}, I_x)$ for some $x \in D_p$. -/
theorem clopenOOSemiconcept_exists_pure
    (s : ClopenOOSemiconcept (primaryCTSCR D).toTopContext) :
    ∃ x : D, (x ⊓ x = x ∨ x ⊔ x = x) ∧
      s.extent = PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x) ∧
      s.intent = PrimaryIdeal.basicSet x := by
  have hpure : s.toClopenOOProtoconcept ⊓ s.toClopenOOProtoconcept = s.toClopenOOProtoconcept ∨
      s.toClopenOOProtoconcept ⊔ s.toClopenOOProtoconcept = s.toClopenOOProtoconcept := by
    rcases s.toOOSemiconcept.objNec_eq_or_propPos_eq with h | h
    · exact Or.inl (ClopenOOProtoconcept.ext (union_self _)
        (by simp only [ClopenOOProtoconcept.inf_intent, union_self]; exact h))
    · exact Or.inr (ClopenOOProtoconcept.ext
        (by simp only [ClopenOOProtoconcept.sup_extent, inter_self]; exact h) (inter_self _))
  obtain ⟨x, hx, heq⟩ := (clopenOOProtoconcept_pure_iff s.toClopenOOProtoconcept).mp hpure
  exact ⟨x, hx, congrArg ClopenOOProtoconcept.extent heq,
    congrArg ClopenOOProtoconcept.intent heq⟩

/-- In $\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$, $F \mathrel{\nabla} I$ iff
$I \in Y \implies F \in X$ for all
$(X, Y) \in \mathfrak{R}^T(\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D}))_p$. -/
theorem complStandardRel_iff_forall_pure_clopenProto
    (F : PrimaryFilter D) (I : PrimaryIdeal D) :
    complStandardRel F I ↔
      ∀ c : ClopenOOProtoconcept (primaryCTSCR D).toTopContext,
        (c ⊓ c = c ∨ c ⊔ c = c) → I ∈ c.intent → F ∈ c.extent := by
  rw [DoubleBooleanAlgebra.complStandardRel_def, Set.disjoint_left]
  constructor
  · intro hdisj c hc hIc
    obtain ⟨x, _, rfl⟩ := (clopenOOProtoconcept_pure_iff c).mp hc
    have hxI : x ∈ I := hIc
    have hxF : x ∉ F := fun hxF ↦ hdisj hxF hxI
    exact F.neg_mem_iff.mpr hxF
  · intro hsep a haF haI
    let c := reprClopenProto (a ⊔ a)
    have hcpure : c ⊓ c = c ∨ c ⊔ c = c :=
      Or.inr ((clopenOOProtoconcept_supPart_iff c).mpr
        ⟨a ⊔ a, DoubleBooleanAlgebra.sup_idem_sup a a, rfl⟩)
    have hIc : I ∈ c.intent := I.supPart_mem_iff.mpr haI
    have hFc : F ∈ c.extent := hsep c hcpure hIc
    have haaF : a ⊔ a ∈ F := F.mem_of_dbaLE (DoubleBooleanAlgebra.dbaLE_sup_left a a) haF
    exact (F.neg_mem_iff.mp hFc) haaF

/-- Semiconcept separation in $\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$:
$F \mathrel{\nabla} I$ iff $I \in B \implies F \in A$ for all
$(A, B) \in \mathfrak{S}^T(\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D}))$. -/
theorem complStandardRel_iff_forall_clopenSemi
    (F : PrimaryFilter D) (I : PrimaryIdeal D) :
    complStandardRel F I ↔
      ∀ s : ClopenOOSemiconcept (primaryCTSCR D).toTopContext,
        I ∈ s.intent → F ∈ s.extent := by
  rw [complStandardRel_iff_forall_pure_clopenProto]
  constructor
  · intro h s hIs
    have hpure : s.toClopenOOProtoconcept ⊓ s.toClopenOOProtoconcept = s.toClopenOOProtoconcept ∨
        s.toClopenOOProtoconcept ⊔ s.toClopenOOProtoconcept = s.toClopenOOProtoconcept := by
      rcases s.toOOSemiconcept.objNec_eq_or_propPos_eq with h' | h'
      · exact Or.inl (ClopenOOProtoconcept.ext (union_self _)
          (by simp only [ClopenOOProtoconcept.inf_intent, union_self]; exact h'))
      · exact Or.inr (ClopenOOProtoconcept.ext
          (by simp only [ClopenOOProtoconcept.sup_extent, inter_self]; exact h') (inter_self _))
    exact h s.toClopenOOProtoconcept hpure hIs
  · intro h c hc hIc
    let s : ClopenOOSemiconcept (primaryCTSCR D).toTopContext :=
      { toOOSemiconcept :=
          { extent := c.extent
            intent := c.intent
            objNec_eq_or_propPos_eq := by
              rcases hc with hc | hc
              · refine Or.inl ?_
                have h' := congrArg ClopenOOProtoconcept.intent hc
                simpa only [ClopenOOProtoconcept.inf_intent, union_self] using h'
              · refine Or.inr ?_
                have h' := congrArg ClopenOOProtoconcept.extent hc
                simpa only [ClopenOOProtoconcept.sup_extent, inter_self] using h' }
        isClopen_extent := c.isClopen_extent
        isClopen_intent := c.isClopen_intent }
    exact h s hIc

end Characterization

/-! ### Representation theorems for dBas, contextual, finite, fully contextual, and pure dBas -/

section RepresentationTheorems

/-- The canonical representation homomorphism
$h : \mathbf{D} \to \underline{\mathfrak{R}}^T(\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D}))$,
$x \mapsto (F_{\neg x}, I_x)$. -/
def reprClopenProtoHom (D : Type*) [DoubleBooleanAlgebra D] :
    DoubleBooleanHom D (ClopenOOProtoconcept (primaryCTSCR D).toTopContext) where
  toFun := reprClopenProto
  map_inf' x y := ClopenOOProtoconcept.toOOProtoconcept_injective
    ((standardOOProtoconceptHom (D := D)).map_inf x y)
  map_sup' x y := ClopenOOProtoconcept.toOOProtoconcept_injective
    ((standardOOProtoconceptHom (D := D)).map_sup x y)
  map_neg' x := ClopenOOProtoconcept.toOOProtoconcept_injective
    ((standardOOProtoconceptHom (D := D)).map_neg x)
  map_opp' x := ClopenOOProtoconcept.toOOProtoconcept_injective
    ((standardOOProtoconceptHom (D := D)).map_opp x)
  map_top' := ClopenOOProtoconcept.toOOProtoconcept_injective
    (standardOOProtoconceptHom (D := D)).map_top
  map_bot' := ClopenOOProtoconcept.toOOProtoconcept_injective
    (standardOOProtoconceptHom (D := D)).map_bot

/-- Extent of `reprClopenProtoHom D x`. -/
theorem reprClopenProtoHom_extent {D : Type*} [DoubleBooleanAlgebra D] (x : D) :
    (reprClopenProtoHom D x).extent = PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x) := rfl

/-- Intent of `reprClopenProtoHom D x`. -/
theorem reprClopenProtoHom_intent {D : Type*} [DoubleBooleanAlgebra D] (x : D) :
    (reprClopenProtoHom D x).intent = PrimaryIdeal.basicSet x := rfl

/-- For any double Boolean algebra $\mathbf{D}$,
$h : \mathbf{D} \to \underline{\mathfrak{R}}^T(\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D}))$ is a
quasi-injective dBa homomorphism (quasi-embedding). -/
theorem reprClopenProtoHom_isQuasiInjective {D : Type*} [DoubleBooleanAlgebra D] :
    (reprClopenProtoHom D).IsQuasiInjective := by
  intro x y
  rw [ClopenOOProtoconcept.dbaLE_iff]
  exact (standardOOProtoconceptHom_isQuasiInjective (D := D) x y).trans
    (ObjOrientedProtoconcept.dbaLE_iff _ _)

/-- For any contextual double Boolean algebra $\mathbf{D}$,
$h : \mathbf{D} \to \underline{\mathfrak{R}}^T(\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D}))$ is an
injective dBa homomorphism (embedding). -/
theorem reprClopenProtoHom_injective {D : Type*} [DoubleBooleanAlgebra D] [IsContextual D] :
    Injective (reprClopenProtoHom D) := by
  intro x y hxy
  have hle₁ : x ⊑ y := (reprClopenProtoHom_isQuasiInjective x y).mpr (by
    rw [hxy]; exact DoubleBooleanAlgebra.dbaLE_refl _)
  have hle₂ : y ⊑ x := (reprClopenProtoHom_isQuasiInjective y x).mpr (by
    rw [hxy]; exact DoubleBooleanAlgebra.dbaLE_refl _)
  exact IsContextual.le_antisymm hle₁ hle₂

/-- Homomorphism from the pure subalgebra $\mathbf{D}_p$ to
$\mathcal{S}^T(\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D}))$ given by $x \mapsto (F_{\neg x}, I_x)$. -/
def pureSubalgebraClopenSemiHom (D : Type*) [DoubleBooleanAlgebra D] :
    DoubleBooleanHom (PureSubalgebra D) (ClopenOOSemiconcept (primaryCTSCR D).toTopContext) where
  toFun x :=
    { toOOSemiconcept :=
        { extent := PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x.1)
          intent := PrimaryIdeal.basicSet x.1
          objNec_eq_or_propPos_eq := by
            rcases x.2 with hx | hx
            · refine Or.inl ?_
              change objNec complStandardRel
                  (PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x.1)) =
                PrimaryIdeal.basicSet x.1
              rw [primaryFilter_objNec_basicSet, DoubleBooleanAlgebra.neg_neg_eq_inf_self, hx]
            · refine Or.inr ?_
              change propPos complStandardRel (PrimaryIdeal.basicSet x.1) =
                PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x.1)
              rw [primaryIdeal_propPos_basicSet, hx] }
      isClopen_extent := primaryFilter_isClopen_basicSet (DoubleBooleanAlgebra.neg x.1)
      isClopen_intent := primaryIdeal_isClopen_basicSet x.1 }
  map_inf' x y := ClopenOOSemiconcept.toClopenOOProtoconcept_injective
    ((reprClopenProtoHom D).map_inf x.1 y.1)
  map_sup' x y := ClopenOOSemiconcept.toClopenOOProtoconcept_injective
    ((reprClopenProtoHom D).map_sup x.1 y.1)
  map_neg' x := ClopenOOSemiconcept.toClopenOOProtoconcept_injective
    ((reprClopenProtoHom D).map_neg x.1)
  map_opp' x := ClopenOOSemiconcept.toClopenOOProtoconcept_injective
    ((reprClopenProtoHom D).map_opp x.1)
  map_top' := ClopenOOSemiconcept.toClopenOOProtoconcept_injective (reprClopenProtoHom D).map_top
  map_bot' := ClopenOOSemiconcept.toClopenOOProtoconcept_injective (reprClopenProtoHom D).map_bot

/-- Extent of `pureSubalgebraClopenSemiHom D x`. -/
theorem pureSubalgebraClopenSemiHom_extent {D : Type*} [DoubleBooleanAlgebra D]
    (x : PureSubalgebra D) :
    (pureSubalgebraClopenSemiHom D x).extent =
      PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x.1) := rfl

/-- Intent of `pureSubalgebraClopenSemiHom D x`. -/
theorem pureSubalgebraClopenSemiHom_intent {D : Type*} [DoubleBooleanAlgebra D]
    (x : PureSubalgebra D) :
    (pureSubalgebraClopenSemiHom D x).intent = PrimaryIdeal.basicSet x.1 := rfl

/-- For any double Boolean algebra $\mathbf{D}$, the largest pure subalgebra $\mathbf{D}_p$ is
isomorphic to $\mathcal{S}^T(\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D}))$. -/
noncomputable def pureSubalgebraIsoClopenSemi (D : Type*) [DoubleBooleanAlgebra D] :
    DoubleBooleanIso (PureSubalgebra D) (ClopenOOSemiconcept (primaryCTSCR D).toTopContext) := by
  have hbij : Bijective (pureSubalgebraClopenSemiHom D) := by
    refine ⟨fun x y hxy ↦ ?_, fun s ↦ ?_⟩
    · have hproto : reprClopenProtoHom D x.1 = reprClopenProtoHom D y.1 :=
        ClopenOOProtoconcept.ext (congrArg ClopenOOSemiconcept.extent hxy)
          (congrArg ClopenOOSemiconcept.intent hxy)
      have hle₁ : x.1 ⊑ y.1 := (reprClopenProtoHom_isQuasiInjective x.1 y.1).mpr
        (by rw [hproto]; exact DoubleBooleanAlgebra.dbaLE_refl _)
      have hle₂ : y.1 ⊑ x.1 := (reprClopenProtoHom_isQuasiInjective y.1 x.1).mpr
        (by rw [hproto]; exact DoubleBooleanAlgebra.dbaLE_refl _)
      exact IsContextual.le_antisymm ((PureSubalgebra.dbaLE_iff x y).mpr hle₁)
        ((PureSubalgebra.dbaLE_iff y x).mpr hle₂)
    · obtain ⟨x, hx, he, hi⟩ := clopenOOSemiconcept_exists_pure s
      exact ⟨⟨x, hx⟩, ClopenOOSemiconcept.ext he.symm hi.symm⟩
  exact DoubleBooleanIso.ofBijective (pureSubalgebraClopenSemiHom D) hbij

/-- For a finite double Boolean algebra $\mathbf{D}$, every subset
$A \subseteq \mathcal{F}_{\mathrm{pr}}(\mathbf{D})$ equals $F_a$ for some $a \in D$ (an atom join
when $A$ is nonempty, and $\bot$ when $A = \emptyset$). -/
theorem primaryFilter_eq_basicSet_of_finite {D : Type*} [DoubleBooleanAlgebra D] [Finite D]
    (A : Set (PrimaryFilter D)) :
    ∃ a : D, A = PrimaryFilter.basicSet a := by
  classical
  have _ : Finite (PrimaryFilter D) :=
    Finite.of_injective (fun F : PrimaryFilter D ↦ (F : Set D)) SetLike.coe_injective
  have _ : Fintype (PrimaryFilter D) := Fintype.ofFinite _
  let Afin : Finset (PrimaryFilter D) := A.toFinset
  by_cases hAne : Afin.Nonempty
  · let atoms : Finset D := Afin.image fun F ↦ (primaryFilterEquivAtom (D := D) F).1.1
    have hatoms_ne : atoms.Nonempty := hAne.image _
    refine ⟨finBSup atoms, ?_⟩
    ext F
    rw [PrimaryFilter.mem_basicSet, finBSup_mem_primaryFilter_iff hatoms_ne]
    constructor
    · intro hFA
      have hFA' : F ∈ Afin := Set.mem_toFinset.mpr hFA
      refine ⟨(primaryFilterEquivAtom (D := D) F).1.1, Finset.mem_image_of_mem _ hFA', ?_⟩
      exact (mem_primaryFilter_iff_atom_dbaLE F _).mpr (DoubleBooleanAlgebra.dbaLE_refl _)
    · rintro ⟨a, haAtoms, haF⟩
      obtain ⟨G, hGA, rfl⟩ := Finset.mem_image.mp haAtoms
      have hle : (primaryFilterEquivAtom (D := D) F).1 ≤ (primaryFilterEquivAtom (D := D) G).1 :=
        (DoubleBooleanAlgebra.InfSubalgebra.le_iff_dbaLE _ _).mpr
          ((mem_primaryFilter_iff_atom_dbaLE F _).mp haF)
      have heq_atom : primaryFilterEquivAtom (D := D) F = primaryFilterEquivAtom (D := D) G :=
        Subtype.ext (((primaryFilterEquivAtom (D := D) G).2.le_iff_eq
          (primaryFilterEquivAtom (D := D) F).2.1).mp hle)
      have hFG : F = G := (primaryFilterEquivAtom (D := D)).injective heq_atom
      exact hFG ▸ Set.mem_toFinset.mp hGA
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    have hAempty : A = ∅ := by
      ext F
      simp only [mem_empty_iff_false, iff_false]
      intro hFA
      have hmem : F ∈ Afin := Set.mem_toFinset.mpr hFA
      rw [hAne] at hmem
      exact Finset.notMem_empty F hmem
    exact ⟨⊥, by rw [hAempty, PrimaryFilter.basicSet_bot]⟩

/-- For a finite double Boolean algebra $\mathbf{D}$, every subset
$B \subseteq \mathcal{I}_{\mathrm{pr}}(\mathbf{D})$ equals $I_b$ for some $b \in D$ (a coatom
meet when $B$ is nonempty, and $\top$ when $B = \emptyset$). -/
theorem primaryIdeal_eq_basicSet_of_finite {D : Type*} [DoubleBooleanAlgebra D] [Finite D]
    (B : Set (PrimaryIdeal D)) :
    ∃ b : D, B = PrimaryIdeal.basicSet b := by
  classical
  have _ : Finite (PrimaryIdeal D) :=
    Finite.of_injective (fun I : PrimaryIdeal D ↦ (I : Set D)) SetLike.coe_injective
  have _ : Fintype (PrimaryIdeal D) := Fintype.ofFinite _
  let Bfin : Finset (PrimaryIdeal D) := B.toFinset
  by_cases hBne : Bfin.Nonempty
  · let coatoms : Finset D := Bfin.image fun I ↦ (primaryIdealEquivCoatom (D := D) I).1.1
    have hcoatoms_ne : coatoms.Nonempty := hBne.image _
    refine ⟨finBInf coatoms, ?_⟩
    ext I
    rw [PrimaryIdeal.mem_basicSet, finBInf_mem_primaryIdeal_iff hcoatoms_ne]
    constructor
    · intro hIB
      have hIB' : I ∈ Bfin := Set.mem_toFinset.mpr hIB
      refine ⟨(primaryIdealEquivCoatom (D := D) I).1.1, Finset.mem_image_of_mem _ hIB', ?_⟩
      exact (mem_primaryIdeal_iff_dbaLE_coatom I _).mpr (DoubleBooleanAlgebra.dbaLE_refl _)
    · rintro ⟨b, hbCoatoms, hbI⟩
      obtain ⟨J, hJB, rfl⟩ := Finset.mem_image.mp hbCoatoms
      have hle : (primaryIdealEquivCoatom (D := D) J).1 ≤
          (primaryIdealEquivCoatom (D := D) I).1 :=
        (DoubleBooleanAlgebra.SupSubalgebra.le_iff_dbaLE _ _).mpr
          ((mem_primaryIdeal_iff_dbaLE_coatom I _).mp hbI)
      have heq_coatom : primaryIdealEquivCoatom (D := D) I =
          primaryIdealEquivCoatom (D := D) J :=
        Subtype.ext (((primaryIdealEquivCoatom (D := D) J).2.le_iff_eq
          (primaryIdealEquivCoatom (D := D) I).2.1).mp hle)
      have hIJ : I = J := (primaryIdealEquivCoatom (D := D)).injective heq_coatom
      exact hIJ ▸ Set.mem_toFinset.mp hJB
  · rw [Finset.not_nonempty_iff_eq_empty] at hBne
    have hBempty : B = ∅ := by
      ext I
      simp only [mem_empty_iff_false, iff_false]
      intro hIB
      have hmem : I ∈ Bfin := Set.mem_toFinset.mpr hIB
      rw [hBne] at hmem
      exact Finset.notMem_empty I hmem
    exact ⟨⊤, by rw [hBempty, PrimaryIdeal.basicSet_top]⟩

/-- The primary-filter space $(\mathcal{F}_{\mathrm{pr}}(\mathbf{D}), \mathcal{T})$ is discrete
whenever $\mathbf{D}$ is finite. -/
theorem primaryFilter_discreteTopology {D : Type*} [DoubleBooleanAlgebra D] [Finite D] :
    DiscreteTopology (PrimaryFilter D) := by
  rw [discreteTopology_iff_forall_isOpen]
  intro A
  obtain ⟨a, rfl⟩ := primaryFilter_eq_basicSet_of_finite A
  exact primaryFilter_isOpen_basicSet a

/-- The primary-ideal space $(\mathcal{I}_{\mathrm{pr}}(\mathbf{D}), \mathcal{J})$ is discrete
whenever $\mathbf{D}$ is finite. -/
theorem primaryIdeal_discreteTopology {D : Type*} [DoubleBooleanAlgebra D] [Finite D] :
    DiscreteTopology (PrimaryIdeal D) := by
  rw [discreteTopology_iff_forall_isOpen]
  intro B
  obtain ⟨b, rfl⟩ := primaryIdeal_eq_basicSet_of_finite B
  exact primaryIdeal_isOpen_basicSet b

/-- For any double Boolean algebra $\mathbf{D}$ and $a \in D$,
$F_{\neg a} = F_{\neg(a \sqcap a)}$. -/
theorem primaryFilter_basicSet_neg_eq_neg_inf_self {D : Type*} [DoubleBooleanAlgebra D] (a : D) :
    PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg a) =
      PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg (a ⊓ a)) := by
  rw [DoubleBooleanAlgebra.neg_inf_self]

/-- **Representation Theorem for Fully Contextual dBas**: any fully contextual dBa $\mathbf{D}$
is isomorphic to $\underline{\mathfrak{R}}^T(\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D}))$ via
$h(x) = (F_{\neg x}, I_x)$. -/
noncomputable def fullyContextualIsoClopenProto (D : Type*) [DoubleBooleanAlgebra D]
    [IsFullyContextual D] :
    DoubleBooleanIso D (ClopenOOProtoconcept (primaryCTSCR D).toTopContext) := by
  refine DoubleBooleanIso.ofBijective (reprClopenProtoHom D)
    ⟨reprClopenProtoHom_injective, fun c ↦ ?_⟩
  have h1 : (c ⊓ c) ⊓ (c ⊓ c) = c ⊓ c := DoubleBooleanAlgebra.inf_idem_inf c c
  have h2 : (c ⊔ c) ⊔ (c ⊔ c) = c ⊔ c := DoubleBooleanAlgebra.sup_idem_sup c c
  obtain ⟨x, hx, hcx⟩ := (clopenOOProtoconcept_infPart_iff (c ⊓ c)).mp h1
  obtain ⟨b, hb, hcb⟩ := (clopenOOProtoconcept_supPart_iff (c ⊔ c)).mp h2
  have heq_proto : reprClopenProtoHom D (x ⊔ x) = reprClopenProtoHom D (b ⊓ b) := by
    rw [(reprClopenProtoHom D).map_sup, (reprClopenProtoHom D).map_inf]
    change reprClopenProto x ⊔ reprClopenProto x = reprClopenProto b ⊓ reprClopenProto b
    rw [← hcx, ← hcb]
    exact DoubleBooleanAlgebra.inf_self_sup_self c
  have hcompat : x ⊔ x = b ⊓ b := reprClopenProtoHom_injective heq_proto
  obtain ⟨d, ⟨hd_inf, hd_sup⟩, _⟩ := IsFullyContextual.exists_unique_of_eq hx hb hcompat
  refine ⟨d, ClopenOOProtoconcept.ext ?_ ?_⟩
  · have hce : (c ⊓ c).extent = c.extent := union_self c.extent
    have hxe : (reprClopenProto x).extent = PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x) :=
      rfl
    have heq_e := congrArg ClopenOOProtoconcept.extent hcx
    rw [hce, hxe] at heq_e
    rw [reprClopenProtoHom_extent, primaryFilter_basicSet_neg_eq_neg_inf_self d, hd_inf, ← heq_e]
  · have hci : (c ⊔ c).intent = c.intent := inter_self c.intent
    have hbi : (reprClopenProto b).intent = PrimaryIdeal.basicSet b := rfl
    have heq_i := congrArg ClopenOOProtoconcept.intent hcb
    rw [hci, hbi] at heq_i
    rw [reprClopenProtoHom_intent, ← PrimaryIdeal.basicSet_supPart d, hd_sup, ← heq_i]

/-- Evaluation of `fullyContextualIsoClopenProto` on extent. -/
theorem fullyContextualIsoClopenProto_extent {D : Type*} [DoubleBooleanAlgebra D]
    [IsFullyContextual D] (x : D) :
    (fullyContextualIsoClopenProto D x).extent =
      PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x) := rfl

/-- Evaluation of `fullyContextualIsoClopenProto` on intent. -/
theorem fullyContextualIsoClopenProto_intent {D : Type*} [DoubleBooleanAlgebra D]
    [IsFullyContextual D] (x : D) :
    (fullyContextualIsoClopenProto D x).intent = PrimaryIdeal.basicSet x := rfl

/-- If $\mathbf{D}$ is a fully contextual dBa, then $\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$ is
CTSCR-homeomorphic to
$\mathbb{K}^T_{\mathrm{pr}}(\underline{\mathfrak{R}}^T(\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})))$.
-/
noncomputable def fullyContextualPrimaryTopContextHomeo (D : Type*) [DoubleBooleanAlgebra D]
    [IsFullyContextual D] :
    TopContextHomeo (primaryTopContext D)
      (primaryTopContext (ClopenOOProtoconcept (primaryCTSCR D).toTopContext)) :=
  (primaryTopContextHomeoOfIso (fullyContextualIsoClopenProto D)).symm

/-- **Representation Theorem for Pure dBas**: any pure dBa $\mathbf{D}$ is isomorphic to
$\mathcal{S}^T(\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D}))$ via $h(x) = (F_{\neg x}, I_x)$. -/
noncomputable def pureIsoClopenSemi (D : Type*) [DoubleBooleanAlgebra D] [IsPure D] :
    DoubleBooleanIso D (ClopenOOSemiconcept (primaryCTSCR D).toTopContext) :=
  (DoubleBooleanAlgebra.PureSubalgebra.equivSelf (D := D)).symm.trans
    (pureSubalgebraIsoClopenSemi D)

/-- Evaluation of `pureIsoClopenSemi` on extent. -/
theorem pureIsoClopenSemi_extent {D : Type*} [DoubleBooleanAlgebra D] [IsPure D] (x : D) :
    (pureIsoClopenSemi D x).extent =
      PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x) := rfl

/-- Evaluation of `pureIsoClopenSemi` on intent. -/
theorem pureIsoClopenSemi_intent {D : Type*} [DoubleBooleanAlgebra D] [IsPure D] (x : D) :
    (pureIsoClopenSemi D x).intent = PrimaryIdeal.basicSet x := rfl

/-- If $\mathbf{D}$ is a pure dBa, then $\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$ is
CTSCR-homeomorphic to
$\mathbb{K}^T_{\mathrm{pr}}(\mathcal{S}^T(\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})))$. -/
noncomputable def purePrimaryTopContextHomeo (D : Type*) [DoubleBooleanAlgebra D] [IsPure D] :
    TopContextHomeo (primaryTopContext D)
      (primaryTopContext (ClopenOOSemiconcept (primaryCTSCR D).toTopContext)) :=
  (primaryTopContextHomeoOfIso (pureIsoClopenSemi D)).symm

/-- **Representation Theorem for Boolean Algebras**: any Boolean algebra $\mathbf{B}$ is
isomorphic (as a dBa) to $\mathcal{S}^T(\mathbb{K}^T_{\mathrm{pr}}(\mathbf{B}))$. -/
noncomputable def booleanAlgebraIsoClopenSemi (B : Type*) [BooleanAlgebra B] :
    let _ : DoubleBooleanAlgebra B := BooleanAlgebra.toDoubleBooleanAlgebra
    DoubleBooleanIso B (ClopenOOSemiconcept (primaryCTSCR B).toTopContext) :=
  let _ : DoubleBooleanAlgebra B := BooleanAlgebra.toDoubleBooleanAlgebra
  let _ : IsPure B := BooleanAlgebra.isPure_toDoubleBooleanAlgebra
  pureIsoClopenSemi B

/-- Any Boolean algebra $\mathbf{B}$ is also isomorphic (as a dBa) to
$\underline{\mathfrak{R}}^T(\mathbb{K}^T_{\mathrm{pr}}(\mathbf{B}))$. -/
noncomputable def booleanAlgebraIsoClopenProto (B : Type*) [BooleanAlgebra B] :
    let _ : DoubleBooleanAlgebra B := BooleanAlgebra.toDoubleBooleanAlgebra
    DoubleBooleanIso B (ClopenOOProtoconcept (primaryCTSCR B).toTopContext) :=
  let _ : DoubleBooleanAlgebra B := BooleanAlgebra.toDoubleBooleanAlgebra
  let _ : IsFullyContextual B := BooleanAlgebra.isFullyContextual_toDoubleBooleanAlgebra
  fullyContextualIsoClopenProto B

end RepresentationTheorems

end Papers.arxiv_2103_11387
