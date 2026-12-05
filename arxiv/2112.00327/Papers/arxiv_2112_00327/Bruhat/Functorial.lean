module

/- Source paper attribution (adapted work):
   Adapted from: Nathaniel Gallup, "Well-Ordered Flag Spaces as Functors of Points",
   arXiv:2112.00327 (v1), https://arxiv.org/abs/2112.00327. Copyright (c) 2021
   Nathaniel Gallup, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization; no endorsement by the
   original author is implied.
-/

public import Papers.arxiv_2112_00327.GeneralLinear.Action

/-!
# Matrix Corollaries, Schubert Cells, and the Functorial Bruhat Decompositions

Formalizes Subsections 8.3 (matrix corollaries, `AG_Paper.tex`, lines 2140--2165) and 8.4 (lines
2169--2234) of Nathaniel Gallup, *Well-Ordered Flag Spaces as Functors of Points*
(`arXiv:2112.00327v1`), under standard Lean axioms:
- **Subsection 8.3**:
  `relPosEquiv_permMatrix_smul_standardIFlag`, `glMatrixRelativeSet`, `bruhatMatrixDoubleCoset`,
  `generalLinearBruhatOverRing`, `generalLinearBruhatOverField`.
- **Subsection 8.4** (`\label{eq: sheafification of BsigmaB}`, `[The Functorial Bruhat
  Decomposition]`):
  `AlgebraicGeometry.bruhatDoubleCosetSubfunctor`,
  `AlgebraicGeometry.fppfBruhatDoubleCosetSubfunctor`,
  `AlgebraicGeometry.isSheafDisjoint_fppfSheafifySubfunctor`,
  `AlgebraicGeometry.functorialGeneralLinearBruhatDecomposition`,
  `AlgebraicGeometry.naiveSchubertCellSubfunctor`, `AlgebraicGeometry.schubertCellSubfunctor`,
  `AlgebraicGeometry.functorialBruhatDecomposition`,
  `AlgebraicGeometry.fppfSuborbit_fppfBruhatDoubleCosetSubfunctor_eq_schubertCellSubfunctor`,
  `AlgebraicGeometry.isFppfQuotient_schubertCellSubfunctor`.
- **Source discrepancies (`arXiv:2112.00327v1`)**: lines 2142--2151 require `[OrderTop I]` and
  `[Nontrivial R]` when $|I_s| \ge 2$ (`glMatrixRelativeSet_eq_empty_of_subsingleton`), and lines
  2182--2214 hold for `CategoryTheory.Subfunctor.IsSheafDisjoint` rather than `IsPointwiseDisjoint`
  (`AlgebraicGeometry.exists_ne_not_isPointwiseDisjoint_fppfBruhatDoubleCosetSubfunctor`,
  `AlgebraicGeometry.exists_ne_not_isPointwiseDisjoint_schubertCellSubfunctor`).
-/

@[expose] public section
namespace Papers.arxiv_2112_00327
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open scoped _root_.Function

/-! ### 1. Matrix Corollaries of the General Linear Bruhat Decomposition (Subsection 8.3) -/
section MatrixBruhatCorollaries
private theorem relPosEquiv_congr {R M I J : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [LinearOrder I] [WellFoundedLT I] [LinearOrder J] [WellFoundedLT J]
    {E₁ E₂ : Module.IFlag R M I} {F₁ F₂ : Module.IFlag R M J} (hE : E₁ = E₂) (hF : F₁ = F₂)
    (h₁ : InConstantRelativePosition E₁ F₁) (h₂ : InConstantRelativePosition E₂ F₂) :
    relPosEquiv h₁ = relPosEquiv h₂ := by subst hE; subst hF; rfl
private noncomputable def stdBasisGrad {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [LinearOrder I] (b : _root_.Module.Basis (Order.SuccessorSubtype I) R M) (i : I) :
    Submodule R M := by classical exact if hi : Order.IsSuccessorElem i then R ∙ b ⟨i, hi⟩ else ⊥
private noncomputable def stdPermPairGrad {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [LinearOrder I] (b : _root_.Module.Basis (Order.SuccessorSubtype I) R M)
    (w : Equiv.Perm (Order.SuccessorSubtype I)) (pq : I × I) : Submodule R M := by
  classical exact if hi : Order.IsSuccessorElem pq.1 then
    if pq.2 = (w ⟨pq.1, hi⟩).1 then R ∙ b (w ⟨pq.1, hi⟩) else ⊥ else ⊥
private theorem inConstantFreeRelativePosition_reindex_toIFlag_and_relPosEquiv
    {R M I : Type*} [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M]
    [LinearOrder I] [WellFoundedLT I] [OrderTop I]
    (b : _root_.Module.Basis (Order.SuccessorSubtype I) R M)
    (w : Equiv.Perm (Order.SuccessorSubtype I)) :
    ∃ h : InConstantFreeRelativePosition
        (Module.Basis.toIFlag (b.reindex w.symm)) (Module.Basis.toIFlag b),
      relPosEquiv h.inConstantRelativePosition = w := by
  classical
  let E := Module.Basis.toIFlag (b.reindex w.symm); let F := Module.Basis.toIFlag b
  let C := stdPermPairGrad b w
  have hspan (b' : _root_.Module.Basis (Order.SuccessorSubtype I) R M) (i : I) :
      (⨆ k ≤ i, stdBasisGrad b' k) = (Module.Basis.toIFlag b').toPosetFiltration i := by
    rw [Module.IFlag.coe_toPosetFiltration, toIFlag_apply]
    refine le_antisymm (iSup₂_le fun k hki ↦ ?_) (Submodule.span_le.mpr ?_)
    · dsimp only [stdBasisGrad]; split_ifs with hk
      exacts [Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨⟨k, hk⟩, hki, rfl⟩), bot_le]
    · rintro _ ⟨j, hji, rfl⟩; exact (le_iSup₂_of_le (f := fun k (_ : k ≤ i) ↦ stdBasisGrad b' k)
        j.1 hji le_rfl) (by simp [stdBasisGrad, j.2])
  have hIndC : _root_.iSupIndep C :=
    iSupIndep_of_repr_eq_zero b (fun j ↦ ((w.symm j).1, j.1)) fun pq x hx k hkpq ↦ by
      dsimp only [C, stdPermPairGrad] at hx; split_ifs at hx with hu hwu
      · exact repr_eq_zero_of_mem_span_single b hx fun h ↦ hkpq <| Prod.ext
          (by simpa using congrArg (fun z : Order.SuccessorSubtype I ↦ (w.symm z).1) h.symm)
          (hwu.trans (congrArg Subtype.val h)).symm
      all_goals rw [(Submodule.mem_bot R).mp hx]; simp
  have hGrad : (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C := by
    refine Submodule.PosetFiltration.isGradation_inter_of_top_slices (i_top := ⊤) (fun _ ↦ le_top)
      (j_top := ⊤) (fun _ ↦ le_top) (fun i ↦ ⟨?_, hIndC.comp Subtype.val_injective⟩)
      (fun j ↦ ⟨?_, hIndC.comp Subtype.val_injective⟩)
    · rw [← hspan (b.reindex w.symm) i]
      refine le_antisymm (iSup₂_le fun pq hpq ↦ ?_) (iSup₂_le fun k hki ↦ ?_)
      · dsimp only [C, stdPermPairGrad]; split_ifs with hk
        · exact le_iSup₂_of_le pq.1 hpq.1 (by simp [stdBasisGrad, hk])
        all_goals exact bot_le
      · dsimp only [stdBasisGrad]; split_ifs with hk
        · exact le_iSup₂_of_le (k, (w ⟨k, hk⟩).1) ⟨hki, le_top⟩ (by simp [C, stdPermPairGrad, hk])
        · exact bot_le
    · rw [← hspan b j]
      refine le_antisymm (iSup₂_le fun pq hpq ↦ ?_) (iSup₂_le fun l hlj ↦ ?_)
      · dsimp only [C, stdPermPairGrad]; split_ifs with hk hwk
        · have hsucc2 : Order.IsSuccessorElem pq.2 := hwk ▸ (w ⟨pq.1, hk⟩).2
          exact le_iSup₂_of_le pq.2 hpq.2
            (by simp [stdBasisGrad, hsucc2, (Subtype.ext hwk : ⟨pq.2, hsucc2⟩ = w ⟨pq.1, hk⟩)])
        all_goals exact bot_le
      · dsimp only [stdBasisGrad]; split_ifs with hl
        · have hw_eq : w ⟨(w.symm ⟨l, hl⟩).1, (w.symm ⟨l, hl⟩).2⟩ = ⟨l, hl⟩ := by simp
          exact le_iSup₂_of_le ((w.symm ⟨l, hl⟩).1, l) ⟨le_top, hlj⟩
            (by simp [C, stdPermPairGrad, (w.symm ⟨l, hl⟩).2, hw_eq])
        · exact bot_le
  have hCi_eq (i : Order.SuccessorSubtype I) : C (i.1, (w i).1) = R ∙ b (w i) := by
    simp [C, stdPermPairGrad, i.2]
  have hnot (i j : Order.SuccessorSubtype I) (hne : j.1 ≠ (w i).1)
      (hj : Module.IsRankOneFree R ↥(C (i.1, j.1))) : False := by
    have hbot : C (i.1, j.1) = ⊥ := by simp [C, stdPermPairGrad, i.2, hne]
    have _ : Subsingleton ↥(C (i.1, j.1)) := hbot ▸ inferInstance
    exact Module.not_isRankOneFree_of_subsingleton hj
  have hFree : InConstantFreeRelativePosition E F :=
    ⟨C, hGrad, fun i ↦ ⟨w i, (Module.isRankOneFree_self R).of_equiv
        (basisSingleEquiv b (w i) ≪≫ₗ LinearEquiv.ofEq _ _ (hCi_eq i).symm),
      fun j hj ↦ by_contra fun hne ↦ hnot i j (fun h ↦ hne (Subtype.ext h)) hj⟩,
      fun j ↦ ⟨w.symm j, (Module.isRankOneFree_self R).of_equiv
        (basisSingleEquiv b j ≪≫ₗ LinearEquiv.ofEq _ _ (by simpa using (hCi_eq (w.symm j)).symm)),
      fun i hi ↦ by_contra fun hne ↦
        hnot i j (fun h ↦ hne ((Equiv.eq_symm_apply w).mpr (Subtype.ext h).symm)) hi⟩⟩
  refine ⟨hFree, Equiv.ext fun i ↦ ?_⟩
  have hproj := ((Module.isRankOneFree_self R).of_equiv
    (basisSingleEquiv b (w i) ≪≫ₗ LinearEquiv.ofEq _ _ (hCi_eq i).symm)).isRankOneProjective
  exact ((isRankOneProjective_iff_eq_relPosEquiv hFree.inConstantRelativePosition hGrad i
    (w i)).mp hproj).symm
/-- Acting on $E^R$ by `permMatrix σ` yields the basis flag of $(e_{\sigma(j)})_{j \in I_s}$. -/
theorem permMatrix_smul_standardIFlag (R : Type*) [CommRing R] (I : Type*) [LinearOrder I]
    [WellFoundedLT I] [OrderTop I] (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    ColFiniteMatrix.toLinearEquiv (ColFiniteMatrix.permMatrix (R := R) σ) • standardIFlag R I =
      Module.Basis.toIFlag
        (Finsupp.basisSingleOne (ι := Order.SuccessorSubtype I) (R := R) |>.reindex σ.symm) := by
  refine Module.IFlag.ext fun i ↦ ?_
  rw [Module.IFlag.smul_apply, standardIFlag_apply, toIFlag_apply, Submodule.map_span,
    ← Set.image_comp, ColFiniteMatrix.toLinearEquiv_permMatrix]
  exact congrArg (Submodule.span R)
    (congrArg (· '' { j : Order.SuccessorSubtype I | j.1 ≤ i }) (by ext j; simp))
theorem inConstantFreeRelativePosition_permMatrix_smul_standardIFlag (R : Type*) [CommRing R]
    [Nontrivial R] (I : Type*) [LinearOrder I] [WellFoundedLT I] [OrderTop I]
    (σ : Equiv.Perm (Order.SuccessorSubtype I)) : InConstantFreeRelativePosition
      (ColFiniteMatrix.toLinearEquiv (ColFiniteMatrix.permMatrix (R := R) σ) • standardIFlag R I)
      (standardIFlag R I) := by
  rw [permMatrix_smul_standardIFlag, standardIFlag_def]
  exact (inConstantFreeRelativePosition_reindex_toIFlag_and_relPosEquiv (I := I)
    (Finsupp.basisSingleOne (ι := Order.SuccessorSubtype I) (R := R)) σ).choose
theorem inConstantRelativePosition_permMatrix_smul_standardIFlag (R : Type*) [CommRing R]
    [Nontrivial R] (I : Type*) [LinearOrder I] [WellFoundedLT I] [OrderTop I]
    (σ : Equiv.Perm (Order.SuccessorSubtype I)) : InConstantRelativePosition
      (ColFiniteMatrix.toLinearEquiv (ColFiniteMatrix.permMatrix (R := R) σ) • standardIFlag R I)
      (standardIFlag R I) :=
  (inConstantFreeRelativePosition_permMatrix_smul_standardIFlag R I σ).inConstantRelativePosition
/-- Relative position identity $w_{\sigma E^R, E^R} = \sigma$. -/
theorem relPosEquiv_permMatrix_smul_standardIFlag {R I : Type*} [CommRing R] [Nontrivial R]
    [LinearOrder I] [WellFoundedLT I] [OrderTop I] (σ : Equiv.Perm (Order.SuccessorSubtype I))
    (h : InConstantRelativePosition
      (ColFiniteMatrix.toLinearEquiv (ColFiniteMatrix.permMatrix (R := R) σ) • standardIFlag R I)
      (standardIFlag R I)) : relPosEquiv h = σ := by
  obtain ⟨hFree, hw⟩ := inConstantFreeRelativePosition_reindex_toIFlag_and_relPosEquiv (I := I)
    (Finsupp.basisSingleOne (ι := Order.SuccessorSubtype I) (R := R)) σ
  exact (relPosEquiv_congr (permMatrix_smul_standardIFlag R I σ) (standardIFlag_def R I) h
    hFree.inConstantRelativePosition).trans hw
/-- Subset $\mathrm{GL}_{I_s, E}(R) \subseteq \mathrm{GL}_{I_s}(R)$ of invertible matrices $g$ with
$g E^R \in \mathrm{CRP}_I(R^{\oplus I_s}, E^R)$. -/
def glMatrixRelativeSet (R : Type*) [CommRing R] (I : Type*) [LinearOrder I] [WellFoundedLT I]
    [OrderTop I] : Set (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ :=
  { g | InConstantRelativePosition
      (ColFiniteMatrix.toLinearEquiv g • standardIFlag R I) (standardIFlag R I) }
@[simp, grind =] theorem mem_glMatrixRelativeSet_iff {R I : Type*} [CommRing R] [LinearOrder I]
    [WellFoundedLT I] [OrderTop I]
    {g : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ} :
    g ∈ glMatrixRelativeSet R I ↔ InConstantRelativePosition
      (ColFiniteMatrix.toLinearEquiv g • standardIFlag R I) (standardIFlag R I) := Iff.rfl
/-- Double coset $B_{I_s}(R) \sigma B_{I_s}(R) \subseteq \mathrm{GL}_{I_s}(R)$. -/
def bruhatMatrixDoubleCoset (R : Type*) [CommRing R] (I : Type*) [LinearOrder I] [WellFoundedLT I]
    (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    Set (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ :=
  { g | ∃ b c : upperTriangularSubgroup (Order.SuccessorSubtype I) R,
      g = b.1 * ColFiniteMatrix.permMatrix σ * c.1 }
@[simp, grind =] theorem mem_bruhatMatrixDoubleCoset_iff {R I : Type*} [CommRing R] [LinearOrder I]
    [WellFoundedLT I] {σ : Equiv.Perm (Order.SuccessorSubtype I)}
    {g : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ} :
    g ∈ bruhatMatrixDoubleCoset R I σ ↔
      ∃ b c : upperTriangularSubgroup (Order.SuccessorSubtype I) R,
        g = b.1 * ColFiniteMatrix.permMatrix σ * c.1 := Iff.rfl
theorem permMatrix_mem_bruhatMatrixDoubleCoset (R : Type*) [CommRing R] (I : Type*) [LinearOrder I]
    [WellFoundedLT I] (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    ColFiniteMatrix.permMatrix σ ∈ bruhatMatrixDoubleCoset R I σ := ⟨1, 1, by simp⟩
private theorem inConstantRelativePosition_and_relPosEquiv_of_mem_doubleCoset
    {R I : Type*} [CommRing R] [Nontrivial R] [LinearOrder I] [WellFoundedLT I] [OrderTop I]
    {σ : Equiv.Perm (Order.SuccessorSubtype I)}
    {g : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ}
    (hg : g ∈ bruhatMatrixDoubleCoset R I σ) :
    ∃ h : InConstantRelativePosition
        (ColFiniteMatrix.toLinearEquiv g • standardIFlag R I) (standardIFlag R I),
      relPosEquiv h = σ := by
  obtain ⟨b, c, rfl⟩ := hg
  have hc := toLinearEquiv_smul_standardIFlag_eq_iff.mpr c.2
  have hb := toLinearEquiv_smul_standardIFlag_eq_iff.mpr b.2
  have hsmul : ColFiniteMatrix.toLinearEquiv (b.1 * ColFiniteMatrix.permMatrix (R := R) σ * c.1) •
      standardIFlag R I = ColFiniteMatrix.toLinearEquiv b.1 •
        (ColFiniteMatrix.toLinearEquiv (ColFiniteMatrix.permMatrix (R := R) σ) •
          standardIFlag R I) := by rw [map_mul, map_mul, mul_smul, mul_smul, hc]
  have hσ := inConstantRelativePosition_permMatrix_smul_standardIFlag R I σ
  have h0 := hσ.smul (ColFiniteMatrix.toLinearEquiv b.1)
  have h1 : InConstantRelativePosition
      (ColFiniteMatrix.toLinearEquiv (b.1 * ColFiniteMatrix.permMatrix (R := R) σ * c.1) •
        standardIFlag R I) (standardIFlag R I) := by rwa [← hsmul, hb] at h0
  exact ⟨h1, ((relPosEquiv_congr hsmul rfl h1 (by rwa [hb] at h0)).trans
    (relPosEquiv_congr_right hb.symm _ h0)).trans
    ((relPosEquiv_smul hσ (ColFiniteMatrix.toLinearEquiv b.1)).trans
      (relPosEquiv_permMatrix_smul_standardIFlag σ hσ))⟩
/-- **Corollary**, union. -/
theorem glMatrixRelativeSet_eq_iUnion_bruhatMatrixDoubleCoset (R : Type*) [CommRing R]
    [Nontrivial R] (I : Type*) [LinearOrder I] [WellFoundedLT I] [OrderTop I] :
    glMatrixRelativeSet R I =
      ⋃ σ : Equiv.Perm (Order.SuccessorSubtype I), bruhatMatrixDoubleCoset R I σ := by
  ext g; rw [mem_glMatrixRelativeSet_iff, Set.mem_iUnion]
  refine ⟨fun hg ↦ ?_, fun ⟨σ, hσ⟩ ↦
    (inConstantRelativePosition_and_relPosEquiv_of_mem_doubleCoset hσ).choose⟩
  let E := standardIFlag R I; have hE := isSuccessivelyFree_standardIFlag R I
  have hb : Nonempty (_root_.Module.Basis (Order.SuccessorSubtype I) R _) :=
    ⟨Finsupp.basisSingleOne⟩
  let σ := relPosEquiv hg
  let g₁ : glRelativeSet E := ⟨ColFiniteMatrix.toLinearEquiv g, hg⟩
  let g₂ : glRelativeSet E := ⟨ColFiniteMatrix.toLinearEquiv (ColFiniteMatrix.permMatrix σ),
    inConstantRelativePosition_permMatrix_smul_standardIFlag R I σ⟩
  have heq : generalLinearBruhatEquivPerm hb hE (Quotient.mk _ g₁) =
      generalLinearBruhatEquivPerm hb hE (Quotient.mk _ g₂) := by
    rw [generalLinearBruhatEquivPerm_mk, generalLinearBruhatEquivPerm_mk,
      relPosEquiv_permMatrix_smul_standardIFlag]
  obtain ⟨⟨b', c'⟩, hbc⟩ := Quotient.exact ((generalLinearBruhatEquivPerm hb hE).injective heq)
  have hbm : ColFiniteMatrix.toLinearEquiv.symm b'.1 ∈ upperTriangularSubgroup _ R := by
    rw [← toLinearEquiv_mem_flagStabilizer_standardIFlag_iff, MulEquiv.apply_symm_apply]; exact b'.2
  have hcm : ColFiniteMatrix.toLinearEquiv.symm c'.1⁻¹ ∈ upperTriangularSubgroup _ R := by
    rw [← toLinearEquiv_mem_flagStabilizer_standardIFlag_iff, MulEquiv.apply_symm_apply]
    exact (flagStabilizer E).inv_mem c'.2
  refine ⟨σ, ⟨_, hbm⟩, ⟨_, hcm⟩, ColFiniteMatrix.toLinearEquiv.injective ?_⟩
  rw [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  exact (congrArg Subtype.val hbc).symm
/-- **Corollary**, disjoint. -/
theorem pairwise_disjoint_bruhatMatrixDoubleCoset (R : Type*) [CommRing R] [Nontrivial R]
    (I : Type*) [LinearOrder I] [WellFoundedLT I] :
    Pairwise (Disjoint on bruhatMatrixDoubleCoset R I) := by
  obtain ⟨I', _, _, _, ⟨e⟩⟩ := Order.exists_orderTop_successorOrderIso I
  refine fun σ τ hστ ↦ Set.disjoint_left.mpr fun g hgσ hgτ ↦
    hστ ((Equiv.permCongr e.toEquiv).injective ?_)
  have hgσ' := (ColFiniteMatrix.exists_upperTriangular_mul_permMatrix_mul_iff_of_orderIso e σ g).mp
    hgσ
  have hgτ' := (ColFiniteMatrix.exists_upperTriangular_mul_permMatrix_mul_iff_of_orderIso e τ g).mp
    hgτ
  exact (inConstantRelativePosition_and_relPosEquiv_of_mem_doubleCoset (I := I')
    hgσ').choose_spec.symm.trans (inConstantRelativePosition_and_relPosEquiv_of_mem_doubleCoset
      (I := I') hgτ').choose_spec
/-- **Corollary**: partition of
$\mathrm{GL}_{I_s, E}(R)$ into double cosets $B_{I_s}(R) \sigma B_{I_s}(R)$. -/
theorem generalLinearBruhatOverRing (R : Type*) [CommRing R] [Nontrivial R] (I : Type*)
    [LinearOrder I] [WellFoundedLT I] [OrderTop I] :
    glMatrixRelativeSet R I =
        (⋃ σ : Equiv.Perm (Order.SuccessorSubtype I), bruhatMatrixDoubleCoset R I σ) ∧
      Pairwise (Disjoint on bruhatMatrixDoubleCoset R I) :=
  ⟨glMatrixRelativeSet_eq_iUnion_bruhatMatrixDoubleCoset R I,
    pairwise_disjoint_bruhatMatrixDoubleCoset R I⟩
theorem bruhatMatrixDoubleCoset_eq_univ_of_subsingleton (R : Type*) [CommRing R] [Subsingleton R]
    (I : Type*) [LinearOrder I] [WellFoundedLT I] (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    bruhatMatrixDoubleCoset R I σ = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ ⟨1, 1, Units.ext (ColFiniteMatrix.ext fun _ _ ↦
    Subsingleton.elim _ _)⟩
theorem glMatrixRelativeSet_eq_empty_of_subsingleton (R : Type*) [CommRing R] [Subsingleton R]
    (I : Type*) [LinearOrder I] [WellFoundedLT I] [OrderTop I]
    [Nontrivial (Order.SuccessorSubtype I)] : glMatrixRelativeSet R I = ∅ := by
  ext g; simp only [mem_glMatrixRelativeSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨C, _, h1, _⟩; obtain ⟨j₁, j₂, hjne⟩ := exists_pair_ne (Order.SuccessorSubtype I)
  obtain ⟨_, _, huniq⟩ := h1 j₁
  have hr1 (j : Order.SuccessorSubtype I) : Module.IsRankOneProjective R ↥(C (j₁.1, j.1)) := by
    have _ : Subsingleton ↥(C (j₁.1, j.1)) := Module.subsingleton R _
    have _ : Module.Free R ↥(C (j₁.1, j.1)) := Module.Free.of_subsingleton R _
    exact ⟨Module.Finite.of_surjective (0 : R →ₗ[R] _) fun _ ↦ ⟨0, Subsingleton.elim _ _⟩,
      inferInstance, fun q ↦ (IsEmpty.false q).elim⟩
  exact hjne ((huniq j₁ (hr1 j₁)).trans (huniq j₂ (hr1 j₂)).symm)
theorem glMatrixRelativeSet_eq_univ_of_field (K : Type*) [Field K] (I : Type*) [LinearOrder I]
    [WellFoundedLT I] [OrderTop I] : glMatrixRelativeSet K I = Set.univ :=
  Set.eq_univ_of_forall fun g ↦ inConstantRelativePosition_of_field
    (ColFiniteMatrix.toLinearEquiv g • standardIFlag K I) (standardIFlag K I)
/-- **Corollary**, union. -/
theorem iUnion_bruhatMatrixDoubleCoset_eq_univ_of_field (K : Type*) [Field K] (I : Type*)
    [LinearOrder I] [WellFoundedLT I] :
    (⋃ σ : Equiv.Perm (Order.SuccessorSubtype I), bruhatMatrixDoubleCoset K I σ) = Set.univ := by
  obtain ⟨I', _, _, _, ⟨e⟩⟩ := Order.exists_orderTop_successorOrderIso I
  refine Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨σ', hσ'⟩ := Set.mem_iUnion.mp (((glMatrixRelativeSet_eq_iUnion_bruhatMatrixDoubleCoset K
    I').symm.trans (glMatrixRelativeSet_eq_univ_of_field K I')) ▸ Set.mem_univ
      (ColFiniteMatrix.unitsOrderIsoMulEquiv K e g))
  exact Set.mem_iUnion.mpr ⟨(Equiv.permCongr e.toEquiv).symm σ',
    (ColFiniteMatrix.exists_upperTriangular_mul_permMatrix_mul_iff_of_orderIso e _ g).mpr
      (((Equiv.permCongr e.toEquiv).apply_symm_apply σ').symm ▸ hσ')⟩
/-- **Corollary**: partition
of $\mathrm{GL}_{I_s}(K)$ into double cosets $B_{I_s}(K) \sigma B_{I_s}(K)$. -/
theorem generalLinearBruhatOverField (K : Type*) [Field K] (I : Type*) [LinearOrder I]
    [WellFoundedLT I] :
    (Set.univ : Set (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) K)ˣ) =
        (⋃ σ : Equiv.Perm (Order.SuccessorSubtype I), bruhatMatrixDoubleCoset K I σ) ∧
      Pairwise (Disjoint on bruhatMatrixDoubleCoset K I) :=
  ⟨(iUnion_bruhatMatrixDoubleCoset_eq_univ_of_field K I).symm,
    pairwise_disjoint_bruhatMatrixDoubleCoset K I⟩
end MatrixBruhatCorollaries

/-! ### 2. Functorial General Linear Bruhat Decomposition (Subsection 8.4) -/
namespace AlgebraicGeometry
universe u
section FunctorialGeneralLinearBruhat
/-- Product $k$-group functor $G_1 \times G_2 : R \mapsto G_1(R) \times G_2(R)$. -/
def prodKGroupFunctor {k : Type u} [CommRing k] (G₁ G₂ : KGroupFunctor k) : KGroupFunctor k where
  obj R := GrpCat.of (G₁.obj R × G₂.obj R)
  map φ := GrpCat.ofHom ((G₁.map φ).hom.prodMap (G₂.map φ).hom)
  map_id R := GrpCat.hom_ext <| MonoidHom.ext fun p ↦ Prod.ext
    (congrArg (fun ψ : G₁.obj R ⟶ G₁.obj R ↦ ψ.hom p.1) (G₁.map_id R))
    (congrArg (fun ψ : G₂.obj R ⟶ G₂.obj R ↦ ψ.hom p.2) (G₂.map_id R))
  map_comp φ ψ := GrpCat.hom_ext <| MonoidHom.ext fun p ↦ Prod.ext
    (congrArg (fun χ : G₁.obj _ ⟶ G₁.obj _ ↦ χ.hom p.1) (G₁.map_comp φ ψ))
    (congrArg (fun χ : G₂.obj _ ⟶ G₂.obj _ ↦ χ.hom p.2) (G₂.map_comp φ ψ))
/-- Underlying $k$-functor of `prodKGroupFunctor G₁ G₂` is isomorphic to `prodKFunctor`. -/
def prodKGroupFunctorIsoProdKFunctor {k : Type u} [CommRing k] (G₁ G₂ : KGroupFunctor k) :
    (prodKGroupFunctor G₁ G₂).toKFunctor ≅ prodKFunctor G₁.toKFunctor G₂.toKFunctor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {_ _} _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
theorem isFppfSheaf_prodKGroupFunctor {k : Type u} [CommRing k] {G₁ G₂ : KGroupFunctor k}
    (h₁ : IsFppfSheaf G₁.toKFunctor) (h₂ : IsFppfSheaf G₂.toKFunctor) :
    IsFppfSheaf (prodKGroupFunctor G₁ G₂).toKFunctor :=
  (h₁.prod h₂).of_iso (prodKGroupFunctorIsoProdKFunctor G₁ G₂).symm
/-- Sheaf-disjointness of subfunctors is preserved by fppf sheafification via $S \otimes_R T$. -/
theorem isSheafDisjoint_fppfSheafifySubfunctor {k : Type u} [CommRing k] {X : KFunctor k}
    {U V : Subfunctor X} (h : CategoryTheory.Subfunctor.IsSheafDisjoint U V) :
    CategoryTheory.Subfunctor.IsSheafDisjoint
      (fppfSheafifySubfunctor U) (fppfSheafifySubfunctor V) := fun _ _ ↦
  Set.disjoint_left.mpr fun x ⟨_, φ, hφ, hxU⟩ ⟨_, ψ, hψ, hxV⟩ ↦ by
    have hinj := (hφ.comp (hψ.pushoutInl_of_right φ)).injective
    have hP : Nontrivial (pushoutAlg φ ψ) :=
      ⟨⟨0, 1, fun h01 ↦ zero_ne_one <| hinj <| by rw [map_zero, map_one]; exact h01⟩⟩
    have hVP : X.map (pushoutInl φ ψ) (X.map φ x) ∈ V.obj (pushoutAlg φ ψ) := by
      rw [← Functor.map_comp_apply, pushout_condition, Functor.map_comp_apply]
      exact V.map (pushoutInr φ ψ) hxV
    exact Set.disjoint_left.mp (h (pushoutAlg φ ψ) hP) (U.map (pushoutInl φ ψ) hxU) hVP
variable (k : Type u) [CommRing k]
/-- Double-coset left action of $B_J \times B_J$ on $\mathrm{GL}_J$ via $((b, c), g) \mapsto
b g c^{-1}$. -/
noncomputable def upperTriangularDoubleCosetAction (J : Type u) [LinearOrder J] [WellFoundedLT J] :
    KGroupAction
      (prodKGroupFunctor (upperTriangularGroupFunctor k J) (upperTriangularGroupFunctor k J))
      (generalLinearGroupFunctor k J).toKFunctor where
  action R :=
    { smul := fun (bc : upperTriangularSubgroup J R × upperTriangularSubgroup J R)
          (g : (ColFiniteMatrix J J R)ˣ) ↦ (bc.1.1 * g * bc.2.1⁻¹ : (ColFiniteMatrix J J R)ˣ)
      one_smul := fun (g : (ColFiniteMatrix J J R)ˣ) ↦ by
        change (1 : (ColFiniteMatrix J J R)ˣ) * g * (1 : (ColFiniteMatrix J J R)ˣ)⁻¹ = g; simp
      mul_smul := fun (bc₁ bc₂ : upperTriangularSubgroup J R × upperTriangularSubgroup J R)
          (g : (ColFiniteMatrix J J R)ˣ) ↦ by
        change (bc₁.1.1 * bc₂.1.1) * g * (bc₁.2.1 * bc₂.2.1)⁻¹ =
          bc₁.1.1 * (bc₂.1.1 * g * bc₂.2.1⁻¹) * bc₁.2.1⁻¹; simp [mul_inv_rev, mul_assoc] }
  map_smul φ (bc : upperTriangularSubgroup J _ × upperTriangularSubgroup J _)
      (g : (ColFiniteMatrix J J _)ˣ) := by
    let Φ := Units.map (ColFiniteMatrix.mapRingHom J φ.hom.toRingHom).toMonoidHom
    change Φ (bc.1.1 * g * bc.2.1⁻¹) = Φ bc.1.1 * Φ g * (Φ bc.2.1)⁻¹; rw [map_mul, map_mul, map_inv]
/-- Permutation matrix $\sigma \in \mathrm{GL}_J(k)$ as a $k$-base point. -/
noncomputable def permMatrixBasePoint {J : Type u} (σ : Equiv.Perm J) :
    (generalLinearGroupFunctor k J).toKFunctor.obj (CommAlgCat.of k k) :=
  ColFiniteMatrix.permMatrix σ
@[simp, grind =] theorem basePoint_permMatrixBasePoint {J : Type u} (σ : Equiv.Perm J)
    (R : CommAlgCat.{u} k) : basePoint (generalLinearGroupFunctor k J).toKFunctor
      (permMatrixBasePoint k σ) R = ColFiniteMatrix.permMatrix σ :=
  ColFiniteMatrix.unitsMap_mapRingHom_permMatrix (Algebra.ofId k R).toRingHom σ
variable (I : Type u) [LinearOrder I] [WellFoundedLT I]
/-- Naive double-coset subfunctor $B \sigma B \subseteq \mathrm{GL}_{I_s}$. -/
noncomputable def bruhatDoubleCosetSubfunctor (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    Subfunctor (generalLinearGroupFunctor k (Order.SuccessorSubtype I)).toKFunctor where
  obj R := bruhatMatrixDoubleCoset R I σ
  map {_ _} φ (g : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) _)ˣ) := by
    rintro ⟨b, c, rfl⟩
    refine ⟨((upperTriangularGroupFunctor k (Order.SuccessorSubtype I)).map φ).hom b,
      ((upperTriangularGroupFunctor k (Order.SuccessorSubtype I)).map φ).hom c, ?_⟩
    let Φ := Units.map
      (ColFiniteMatrix.mapRingHom (Order.SuccessorSubtype I) φ.hom.toRingHom).toMonoidHom
    change Φ (b.1 * ColFiniteMatrix.permMatrix σ * c.1) =
      Φ b.1 * ColFiniteMatrix.permMatrix σ * Φ c.1
    rw [map_mul, map_mul]; congr 2
    exact ColFiniteMatrix.unitsMap_mapRingHom_permMatrix φ.hom.toRingHom σ
variable {k I} in
@[simp, grind =] theorem mem_bruhatDoubleCosetSubfunctor_iff
    {σ : Equiv.Perm (Order.SuccessorSubtype I)} {R : CommAlgCat.{u} k}
    {g : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ} :
    g ∈ (bruhatDoubleCosetSubfunctor k I σ).obj R ↔ g ∈ bruhatMatrixDoubleCoset R I σ := Iff.rfl
theorem range_orbitMap_permMatrixBasePoint (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    Subfunctor.range ((upperTriangularDoubleCosetAction k (Order.SuccessorSubtype I)).orbitMap
      (permMatrixBasePoint k σ)) = bruhatDoubleCosetSubfunctor k I σ := by
  refine Subfunctor.ext <| funext fun R ↦ Set.ext fun g ↦ ?_
  change (∃ bc, (upperTriangularDoubleCosetAction k (Order.SuccessorSubtype I)).smul bc
      (basePoint (generalLinearGroupFunctor k (Order.SuccessorSubtype I)).toKFunctor
        (permMatrixBasePoint k σ) R) = g) ↔ g ∈ (bruhatDoubleCosetSubfunctor k I σ).obj R
  rw [basePoint_permMatrixBasePoint]
  let m : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ := g
  change (∃ bc : upperTriangularSubgroup _ R × upperTriangularSubgroup _ R,
      (bc.1.1 * ColFiniteMatrix.permMatrix σ * bc.2.1⁻¹ : _) = m) ↔
    ∃ b c : upperTriangularSubgroup _ R, m = b.1 * ColFiniteMatrix.permMatrix σ * c.1
  exact ⟨fun ⟨bc, hbc⟩ ↦ ⟨bc.1, bc.2⁻¹, hbc.symm⟩, fun ⟨b, c, hm⟩ ↦ ⟨(b, c⁻¹), by
    change b.1 * ColFiniteMatrix.permMatrix σ * (c⁻¹ : upperTriangularSubgroup _ R).1⁻¹ = m
    simpa using hm.symm⟩⟩
/-- Sheafified double-coset subfunctor $\mathrm{sh}(B \sigma B) \subseteq \mathrm{GL}_{I_s}$. -/
noncomputable def fppfBruhatDoubleCosetSubfunctor (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    Subfunctor (generalLinearGroupFunctor k (Order.SuccessorSubtype I)).toKFunctor :=
  fppfSheafifySubfunctor (bruhatDoubleCosetSubfunctor k I σ)
theorem bruhatDoubleCosetSubfunctor_le_fppfBruhatDoubleCosetSubfunctor
    (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    bruhatDoubleCosetSubfunctor k I σ ≤ fppfBruhatDoubleCosetSubfunctor k I σ :=
  le_fppfSheafifySubfunctor (bruhatDoubleCosetSubfunctor k I σ)
theorem fppfBruhatDoubleCosetSubfunctor_eq_fppfOrbit (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    fppfBruhatDoubleCosetSubfunctor k I σ = (upperTriangularDoubleCosetAction k
      (Order.SuccessorSubtype I)).fppfOrbit (permMatrixBasePoint k σ) :=
  congrArg fppfSheafifySubfunctor (range_orbitMap_permMatrixBasePoint k I σ).symm
theorem isFppfSheaf_fppfBruhatDoubleCosetSubfunctor (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    IsFppfSheaf (fppfBruhatDoubleCosetSubfunctor k I σ).toFunctor :=
  fppfBruhatDoubleCosetSubfunctor_eq_fppfOrbit k I σ ▸ isFppfSheaf_fppfImage _
    (isFppfSheaf_prodKGroupFunctor
      (isFppfSheaf_upperTriangularGroupFunctor k (Order.SuccessorSubtype I))
      (isFppfSheaf_upperTriangularGroupFunctor k (Order.SuccessorSubtype I))).satisfiesFP1
    (isFppfSheaf_generalLinearGroupFunctor k (Order.SuccessorSubtype I))
variable {k I} in
/-- Explicit membership formula. -/
@[simp, grind =] theorem mem_fppfBruhatDoubleCosetSubfunctor_iff
    {σ : Equiv.Perm (Order.SuccessorSubtype I)} {R : CommAlgCat.{u} k}
    {g : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ} :
    g ∈ (fppfBruhatDoubleCosetSubfunctor k I σ).obj R ↔ ∃ (S : CommAlgCat.{u} k) (φ : R ⟶ S),
      IsFppfHom φ ∧ ∃ b c : upperTriangularSubgroup (Order.SuccessorSubtype I) S,
        Units.map (ColFiniteMatrix.mapRingHom (Order.SuccessorSubtype I)
          φ.hom.toRingHom).toMonoidHom g = b.1 * ColFiniteMatrix.permMatrix σ * c.1 := Iff.rfl
theorem isSheafDisjoint_bruhatDoubleCosetSubfunctor
    {σ τ : Equiv.Perm (Order.SuccessorSubtype I)} (hστ : σ ≠ τ) :
    CategoryTheory.Subfunctor.IsSheafDisjoint
      (bruhatDoubleCosetSubfunctor k I σ) (bruhatDoubleCosetSubfunctor k I τ) :=
  fun R hR ↦ @pairwise_disjoint_bruhatMatrixDoubleCoset R _ hR I _ _ _ _ hστ
/-- **Theorem**, disjoint. -/
theorem isSheafDisjoint_fppfBruhatDoubleCosetSubfunctor
    {σ τ : Equiv.Perm (Order.SuccessorSubtype I)} (hστ : σ ≠ τ) :
    CategoryTheory.Subfunctor.IsSheafDisjoint
      (fppfBruhatDoubleCosetSubfunctor k I σ) (fppfBruhatDoubleCosetSubfunctor k I τ) :=
  isSheafDisjoint_fppfSheafifySubfunctor (isSheafDisjoint_bruhatDoubleCosetSubfunctor k I hστ)
theorem coversOnFields_bruhatDoubleCosetSubfunctor :
    CategoryTheory.Subfunctor.CoversOnFields (bruhatDoubleCosetSubfunctor k I) := fun K hK ↦ by
  let _ : Field K := hK.toField; exact iUnion_bruhatMatrixDoubleCoset_eq_univ_of_field K I
/-- **Theorem**, covering. -/
theorem coversOnFields_fppfBruhatDoubleCosetSubfunctor :
    CategoryTheory.Subfunctor.CoversOnFields (fppfBruhatDoubleCosetSubfunctor k I) :=
  (coversOnFields_bruhatDoubleCosetSubfunctor k I).mono
    (bruhatDoubleCosetSubfunctor_le_fppfBruhatDoubleCosetSubfunctor k I)
/-- **Theorem**: the subfunctors
$\mathrm{sh}(B \sigma B)$ are pairwise sheaf-disjoint and cover $\mathrm{GL}_{I_s}$ on fields. -/
theorem functorialGeneralLinearBruhatDecomposition :
    (Pairwise fun σ τ ↦ CategoryTheory.Subfunctor.IsSheafDisjoint
      (fppfBruhatDoubleCosetSubfunctor k I σ) (fppfBruhatDoubleCosetSubfunctor k I τ)) ∧
      CategoryTheory.Subfunctor.CoversOnFields (fppfBruhatDoubleCosetSubfunctor k I) :=
  ⟨fun _ _ hστ ↦ isSheafDisjoint_fppfBruhatDoubleCosetSubfunctor k I hστ,
    coversOnFields_fppfBruhatDoubleCosetSubfunctor k I⟩
end FunctorialGeneralLinearBruhat

/-! ### 3. Schubert Cells and the Functorial Flag Bruhat Decomposition -/
section FunctorialFlagBruhat
variable (k : Type u) [CommRing k] (I : Type u) [LinearOrder I] [WellFoundedLT I]
/-- Left action of $B_{I_s}$ on $\mathrm{Fl}_I$ sending $(b, F) \mapsto b F$. -/
noncomputable def upperTriangularFlagAction :
    KGroupAction (upperTriangularGroupFunctor k (Order.SuccessorSubtype I)) (flagFunctor k I) where
  action R :=
    { smul := fun (b : upperTriangularSubgroup _ R) F ↦ (glFlagAction k I).smul b.1 F
      one_smul := fun F ↦ (glFlagAction k I).one_smul F
      mul_smul := fun (b₁ b₂ : upperTriangularSubgroup _ R) F ↦
        (glFlagAction k I).mul_smul b₁.1 b₂.1 F }
  map_smul φ (b : upperTriangularSubgroup _ _) F := (glFlagAction k I).map_smul φ b.1 F
theorem upperTriangularFlagAction_smul {R : CommAlgCat.{u} k}
    (b : upperTriangularSubgroup (Order.SuccessorSubtype I) R) (F : (flagFunctor k I).obj R) :
    (upperTriangularFlagAction k I).smul b F =
      (ColFiniteMatrix.toLinearEquiv b.1 •
        (show Module.IFlag R (Order.SuccessorSubtype I →₀ R) I from F) :
        Module.IFlag R (Order.SuccessorSubtype I →₀ R) I) := rfl
variable [OrderTop I]
/-- Permuted standard $I$-flag $\sigma E \in \mathrm{Fl}_I(k)$ viewed as a $k$-base point. -/
noncomputable def permStandardFlagBasePoint (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    (flagFunctor k I).obj (CommAlgCat.of k k) :=
  ColFiniteMatrix.toLinearEquiv (ColFiniteMatrix.permMatrix (R := k) σ) • standardIFlag k I
@[simp, grind =] theorem basePoint_permStandardFlagBasePoint
    (σ : Equiv.Perm (Order.SuccessorSubtype I)) (R : CommAlgCat.{u} k) :
    basePoint (flagFunctor k I) (permStandardFlagBasePoint k I σ) R =
      ColFiniteMatrix.toLinearEquiv (ColFiniteMatrix.permMatrix (R := R) σ) •
        standardIFlag R I := by
  change (ColFiniteMatrix.toLinearEquiv (ColFiniteMatrix.permMatrix (R := k) σ) •
      standardIFlag k I).baseChange (Algebra.ofId k R).toRingHom = _
  rw [Module.IFlag.baseChange_smul_toLinearEquiv, baseChange_standardIFlag]; congr 2
  exact ColFiniteMatrix.unitsMap_mapRingHom_permMatrix (Algebra.ofId k R).toRingHom σ
/-- Naive orbit subfunctor $B \sigma E \subseteq \mathrm{Fl}_I$ of $\sigma E$ under $B_{I_s}$. -/
noncomputable def naiveSchubertCellSubfunctor (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    Subfunctor (flagFunctor k I) :=
  Subfunctor.range ((upperTriangularFlagAction k I).orbitMap (permStandardFlagBasePoint k I σ))
variable {k I} in
@[simp, grind =] theorem mem_naiveSchubertCellSubfunctor_iff
    {σ : Equiv.Perm (Order.SuccessorSubtype I)} {R : CommAlgCat.{u} k}
    {F : (flagFunctor k I).obj R} :
    F ∈ (naiveSchubertCellSubfunctor k I σ).obj R ↔
      ∃ b : upperTriangularSubgroup (Order.SuccessorSubtype I) R,
        ColFiniteMatrix.toLinearEquiv b.1 •
          (ColFiniteMatrix.toLinearEquiv (ColFiniteMatrix.permMatrix (R := R) σ) •
            standardIFlag R I) =
          (show Module.IFlag R (Order.SuccessorSubtype I →₀ R) I from F) := by
  change (∃ b, (upperTriangularFlagAction k I).smul b
      (basePoint (flagFunctor k I) (permStandardFlagBasePoint k I σ) R) = F) ↔ _
  rw [basePoint_permStandardFlagBasePoint]; rfl
/-- **Schubert cell** $X^\circ_\sigma := \mathrm{sh}(B \sigma E) \subseteq \mathrm{Fl}_I$. -/
noncomputable def schubertCellSubfunctor (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    Subfunctor (flagFunctor k I) :=
  fppfSheafifySubfunctor (naiveSchubertCellSubfunctor k I σ)
theorem naiveSchubertCellSubfunctor_le_schubertCellSubfunctor
    (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    naiveSchubertCellSubfunctor k I σ ≤ schubertCellSubfunctor k I σ :=
  le_fppfSheafifySubfunctor (naiveSchubertCellSubfunctor k I σ)
theorem schubertCellSubfunctor_eq_fppfOrbit (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    schubertCellSubfunctor k I σ =
      (upperTriangularFlagAction k I).fppfOrbit (permStandardFlagBasePoint k I σ) := rfl
theorem isFppfSheaf_schubertCellSubfunctor (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    IsFppfSheaf (schubertCellSubfunctor k I σ).toFunctor :=
  isFppfSheaf_fppfImage _ (satisfiesFP1_upperTriangularGroupFunctor k (Order.SuccessorSubtype I))
    (isFppfSheaf_flagFunctor k I)
variable {k I} in
/-- Explicit membership formula for the Schubert cell $X^\circ_\sigma(R)$. -/
@[simp, grind =] theorem mem_schubertCellSubfunctor_iff
    {σ : Equiv.Perm (Order.SuccessorSubtype I)} {R : CommAlgCat.{u} k}
    {F : (flagFunctor k I).obj R} :
    F ∈ (schubertCellSubfunctor k I σ).obj R ↔
      ∃ (S : CommAlgCat.{u} k) (φ : R ⟶ S), IsFppfHom φ ∧
        ∃ b : upperTriangularSubgroup (Order.SuccessorSubtype I) S,
          (show Module.IFlag S (Order.SuccessorSubtype I →₀ S) I from (flagFunctor k I).map φ F) =
            ColFiniteMatrix.toLinearEquiv b.1 •
              (ColFiniteMatrix.toLinearEquiv (ColFiniteMatrix.permMatrix (R := S) σ) •
                standardIFlag S I) := by
  rw [schubertCellSubfunctor_eq_fppfOrbit, KGroupAction.mem_fppfOrbit_iff]
  simp only [basePoint_permStandardFlagBasePoint]; rfl
theorem isSheafDisjoint_naiveSchubertCellSubfunctor
    {σ τ : Equiv.Perm (Order.SuccessorSubtype I)} (hστ : σ ≠ τ) :
    CategoryTheory.Subfunctor.IsSheafDisjoint
      (naiveSchubertCellSubfunctor k I σ) (naiveSchubertCellSubfunctor k I τ) := fun R hR ↦ by
  have _ : Nontrivial (R : Type u) := hR
  refine Set.disjoint_left.mpr fun F hFσ hFτ ↦ hστ ?_
  obtain ⟨b₁, hb₁⟩ := mem_naiveSchubertCellSubfunctor_iff.mp hFσ
  obtain ⟨b₂, hb₂⟩ := mem_naiveSchubertCellSubfunctor_iff.mp hFτ
  have hsmul₁ : ColFiniteMatrix.toLinearEquiv (b₁.1 * ColFiniteMatrix.permMatrix σ * 1) •
      standardIFlag R I = (show Module.IFlag R _ I from F) := by simpa [map_mul, mul_smul] using hb₁
  have hsmul₂ : ColFiniteMatrix.toLinearEquiv (b₂.1 * ColFiniteMatrix.permMatrix τ * 1) •
      standardIFlag R I = (show Module.IFlag R _ I from F) := by simpa [map_mul, mul_smul] using hb₂
  obtain ⟨h₁, heq₁⟩ := inConstantRelativePosition_and_relPosEquiv_of_mem_doubleCoset
    (σ := σ) ⟨b₁, 1, rfl⟩
  obtain ⟨h₂, heq₂⟩ := inConstantRelativePosition_and_relPosEquiv_of_mem_doubleCoset
    (σ := τ) ⟨b₂, 1, rfl⟩
  exact heq₁.symm.trans ((relPosEquiv_congr (hsmul₁.trans hsmul₂.symm) rfl h₁ h₂).trans heq₂)
/-- **Theorem (`[The Functorial Bruhat Decomposition]`)**, disjointness. -/
theorem isSheafDisjoint_schubertCellSubfunctor
    {σ τ : Equiv.Perm (Order.SuccessorSubtype I)} (hστ : σ ≠ τ) :
    CategoryTheory.Subfunctor.IsSheafDisjoint
      (schubertCellSubfunctor k I σ) (schubertCellSubfunctor k I τ) :=
  isSheafDisjoint_fppfSheafifySubfunctor (isSheafDisjoint_naiveSchubertCellSubfunctor k I hστ)
theorem coversOnFields_naiveSchubertCellSubfunctor :
    CategoryTheory.Subfunctor.CoversOnFields (naiveSchubertCellSubfunctor k I) := fun K hK ↦ by
  let _ : Field K := hK.toField
  refine Set.eq_univ_of_forall fun (F : Module.IFlag K (Order.SuccessorSubtype I →₀ K) I) ↦ ?_
  obtain ⟨g, rfl⟩ :=
    exists_toLinearEquiv_smul_standardIFlag_eq_iff.mpr (isSuccessivelyFree_of_field F)
  have hg : g ∈ ⋃ σ, bruhatMatrixDoubleCoset (K : Type u) I σ :=
    (iUnion_bruhatMatrixDoubleCoset_eq_univ_of_field (K : Type u) I).symm ▸ Set.mem_univ g
  obtain ⟨σ, b, c, rfl⟩ := Set.mem_iUnion.mp hg
  refine Set.mem_iUnion.mpr ⟨σ, mem_naiveSchubertCellSubfunctor_iff.mpr ⟨b, ?_⟩⟩
  rw [map_mul, map_mul, mul_smul, mul_smul, toLinearEquiv_smul_standardIFlag_eq_iff.mpr c.2]
/-- **Theorem (`[The Functorial Bruhat Decomposition]`)**, field-covering. -/
theorem coversOnFields_schubertCellSubfunctor :
    CategoryTheory.Subfunctor.CoversOnFields (schubertCellSubfunctor k I) :=
  (coversOnFields_naiveSchubertCellSubfunctor k I).mono
    (naiveSchubertCellSubfunctor_le_schubertCellSubfunctor k I)
/-- **Theorem (`[The Functorial Bruhat Decomposition]`)**: the Schubert cells $X^\circ_\sigma$ are
pairwise sheaf-disjoint and cover $\mathrm{Fl}_I$ on fields. -/
theorem functorialBruhatDecomposition :
    (Pairwise fun σ τ ↦ CategoryTheory.Subfunctor.IsSheafDisjoint
      (schubertCellSubfunctor k I σ) (schubertCellSubfunctor k I τ)) ∧
      CategoryTheory.Subfunctor.CoversOnFields (schubertCellSubfunctor k I) :=
  ⟨fun _ _ hστ ↦ isSheafDisjoint_schubertCellSubfunctor k I hστ,
    coversOnFields_schubertCellSubfunctor k I⟩
end FunctorialFlagBruhat

/-! ### 4. Zero-Ring Counterexamples to Pointwise Disjointness -/
section ZeroRingCounterexamples
/-- Terminal zero $k$-algebra $R_0 = \prod_{i : \mathrm{Fin}\,0} k$ in `CommAlgCat.{u} k`. -/
def zeroAlg (k : Type u) [CommRing k] : CommAlgCat.{u} k :=
  CommAlgCat.piAlg (Fin.elim0 : Fin 0 → CommAlgCat.{u} k)
instance instSubsingletonZeroAlg (k : Type u) [CommRing k] : Subsingleton (zeroAlg k) :=
  ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
instance instNontrivialSuccessorSubtypeWithTopNat :
    Nontrivial (Order.SuccessorSubtype (WithTop ℕ)) :=
  ⟨⟨Order.withTopNatSuccessorOrderIso.symm 0, Order.withTopNatSuccessorOrderIso.symm 1,
    fun h ↦ by simpa using congrArg Order.withTopNatSuccessorOrderIso h⟩⟩
variable (k : Type u) [CommRing k] (I : Type u) [LinearOrder I] [WellFoundedLT I]
theorem bruhatDoubleCosetSubfunctor_obj_of_subsingleton (R : CommAlgCat.{u} k) [Subsingleton R]
    (σ : Equiv.Perm (Order.SuccessorSubtype I)) : (bruhatDoubleCosetSubfunctor k I σ).obj R =
      Set.univ := bruhatMatrixDoubleCoset_eq_univ_of_subsingleton (R : Type u) I σ
theorem fppfBruhatDoubleCosetSubfunctor_obj_of_subsingleton (R : CommAlgCat.{u} k) [Subsingleton R]
    (σ : Equiv.Perm (Order.SuccessorSubtype I)) : (fppfBruhatDoubleCosetSubfunctor k I σ).obj R =
      Set.univ := Set.eq_univ_of_subset
  (bruhatDoubleCosetSubfunctor_le_fppfBruhatDoubleCosetSubfunctor k I σ R)
  (bruhatDoubleCosetSubfunctor_obj_of_subsingleton k I R σ)
theorem not_isPointwiseDisjoint_fppfBruhatDoubleCosetSubfunctor
    (σ τ : Equiv.Perm (Order.SuccessorSubtype I)) : ¬ CategoryTheory.Subfunctor.IsPointwiseDisjoint
      (fppfBruhatDoubleCosetSubfunctor k I σ) (fppfBruhatDoubleCosetSubfunctor k I τ) := fun hd ↦ by
  have h := hd (zeroAlg k)
  rw [fppfBruhatDoubleCosetSubfunctor_obj_of_subsingleton,
    fppfBruhatDoubleCosetSubfunctor_obj_of_subsingleton] at h
  exact Set.disjoint_left.mp h
    (Set.mem_univ (1 : (generalLinearGroupFunctor k _).obj (zeroAlg k))) (Set.mem_univ 1)
/-- Counterexample refuting `IsPointwiseDisjoint` for distinct $\mathrm{sh}(B \sigma B)$. -/
theorem exists_ne_not_isPointwiseDisjoint_fppfBruhatDoubleCosetSubfunctor
    [Nontrivial (Order.SuccessorSubtype I)] : ∃ σ τ : Equiv.Perm (Order.SuccessorSubtype I), σ ≠ τ ∧
      ¬ CategoryTheory.Subfunctor.IsPointwiseDisjoint
        (fppfBruhatDoubleCosetSubfunctor k I σ) (fppfBruhatDoubleCosetSubfunctor k I τ) := by
  classical obtain ⟨p, q, hpq⟩ := exists_pair_ne (Order.SuccessorSubtype I)
  exact ⟨Equiv.swap p q, 1, fun h ↦ hpq (by simpa using (congrArg (fun e : Equiv.Perm _ ↦ e p)
    h).symm), not_isPointwiseDisjoint_fppfBruhatDoubleCosetSubfunctor k I _ _⟩
theorem naiveSchubertCellSubfunctor_obj_of_subsingleton [OrderTop I] (R : CommAlgCat.{u} k)
    [Subsingleton R] (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    (naiveSchubertCellSubfunctor k I σ).obj R = Set.univ := by
  have _ : Subsingleton (Order.SuccessorSubtype I →₀ R) := Module.subsingleton R _
  exact Set.eq_univ_of_forall fun _ ↦
    mem_naiveSchubertCellSubfunctor_iff.mpr ⟨1, Module.IFlag.ext fun _ ↦ Subsingleton.elim _ _⟩
theorem schubertCellSubfunctor_obj_of_subsingleton [OrderTop I] (R : CommAlgCat.{u} k)
    [Subsingleton R] (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    (schubertCellSubfunctor k I σ).obj R = Set.univ := Set.eq_univ_of_subset
  (naiveSchubertCellSubfunctor_le_schubertCellSubfunctor k I σ R)
  (naiveSchubertCellSubfunctor_obj_of_subsingleton k I R σ)
theorem not_isPointwiseDisjoint_schubertCellSubfunctor [OrderTop I]
    (σ τ : Equiv.Perm (Order.SuccessorSubtype I)) : ¬ CategoryTheory.Subfunctor.IsPointwiseDisjoint
      (schubertCellSubfunctor k I σ) (schubertCellSubfunctor k I τ) := fun hdisj ↦ by
  have h := hdisj (zeroAlg k)
  rw [schubertCellSubfunctor_obj_of_subsingleton, schubertCellSubfunctor_obj_of_subsingleton] at h
  exact Set.disjoint_left.mp h (Set.mem_univ (standardIFlag (zeroAlg k) I)) (Set.mem_univ _)
/-- Counterexample refuting `IsPointwiseDisjoint` for distinct Schubert cells $X^\circ_\sigma$. -/
theorem exists_ne_not_isPointwiseDisjoint_schubertCellSubfunctor [OrderTop I]
    [Nontrivial (Order.SuccessorSubtype I)] :
    ∃ σ τ : Equiv.Perm (Order.SuccessorSubtype I), σ ≠ τ ∧
      ¬ CategoryTheory.Subfunctor.IsPointwiseDisjoint
        (schubertCellSubfunctor k I σ) (schubertCellSubfunctor k I τ) := by
  classical obtain ⟨p, q, hpq⟩ := exists_pair_ne (Order.SuccessorSubtype I)
  exact ⟨Equiv.swap p q, 1, fun h ↦ hpq (by simpa using (congrArg (fun e : Equiv.Perm _ ↦ e p)
    h).symm), not_isPointwiseDisjoint_schubertCellSubfunctor k I _ _⟩
end ZeroRingCounterexamples

/-! ### 5. $B$-Stability of $\mathrm{sh}(B \sigma B)$ and Quotient Identification -/
section StabilityAndQuotientIdentification
variable (k : Type u) [CommRing k] (I : Type u) [LinearOrder I] [WellFoundedLT I]
theorem mul_mem_bruhatDoubleCosetSubfunctor_right {σ : Equiv.Perm (Order.SuccessorSubtype I)}
    {R : CommAlgCat.{u} k}
    {x : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ}
    (hx : x ∈ (bruhatDoubleCosetSubfunctor k I σ).obj R)
    (b : upperTriangularSubgroup (Order.SuccessorSubtype I) R) :
    (x * b.1 : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ) ∈
      (bruhatDoubleCosetSubfunctor k I σ).obj R := by
  obtain ⟨b', c', rfl⟩ := hx; exact ⟨b', c' * b, by simp [mul_assoc]⟩
theorem mul_mem_bruhatDoubleCosetSubfunctor_left {σ : Equiv.Perm (Order.SuccessorSubtype I)}
    {R : CommAlgCat.{u} k} (b : upperTriangularSubgroup (Order.SuccessorSubtype I) R)
    {x : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ}
    (hx : x ∈ (bruhatDoubleCosetSubfunctor k I σ).obj R) :
    (b.1 * x : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ) ∈
      (bruhatDoubleCosetSubfunctor k I σ).obj R := by
  obtain ⟨b', c', rfl⟩ := hx; exact ⟨b * b', c', by simp [mul_assoc]⟩
/-- **Lemma**: $\mathrm{sh}(B \sigma B)$ is
stable under right multiplication by $B_{I_s}$. -/
theorem mul_mem_fppfBruhatDoubleCosetSubfunctor_right {σ : Equiv.Perm (Order.SuccessorSubtype I)}
    {R : CommAlgCat.{u} k}
    {x : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ}
    (hx : x ∈ (fppfBruhatDoubleCosetSubfunctor k I σ).obj R)
    (b : upperTriangularSubgroup (Order.SuccessorSubtype I) R) :
    (x * b.1 : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ) ∈
      (fppfBruhatDoubleCosetSubfunctor k I σ).obj R := by
  obtain ⟨S, φ, hφ, b', c', hmap⟩ := mem_fppfBruhatDoubleCosetSubfunctor_iff.mp hx
  let bS : upperTriangularSubgroup _ S := ((upperTriangularGroupFunctor k _).map φ).hom b
  refine mem_fppfBruhatDoubleCosetSubfunctor_iff.mpr ⟨S, φ, hφ, b', c' * bS, ?_⟩
  rw [map_mul, hmap, mul_assoc]; rfl
theorem mul_mem_fppfBruhatDoubleCosetSubfunctor_left {σ : Equiv.Perm (Order.SuccessorSubtype I)}
    {R : CommAlgCat.{u} k} (b : upperTriangularSubgroup (Order.SuccessorSubtype I) R)
    {x : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ}
    (hx : x ∈ (fppfBruhatDoubleCosetSubfunctor k I σ).obj R) :
    (b.1 * x : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ) ∈
      (fppfBruhatDoubleCosetSubfunctor k I σ).obj R := by
  obtain ⟨S, φ, hφ, b', c', hmap⟩ := mem_fppfBruhatDoubleCosetSubfunctor_iff.mp hx
  let bS : upperTriangularSubgroup _ S := ((upperTriangularGroupFunctor k _).map φ).hom b
  refine mem_fppfBruhatDoubleCosetSubfunctor_iff.mpr ⟨S, φ, hφ, bS * b', c', ?_⟩
  rw [map_mul, hmap]
  change bS.1 * (b'.1 * ColFiniteMatrix.permMatrix σ * c'.1) =
    (bS.1 * b'.1) * ColFiniteMatrix.permMatrix σ * c'.1; simp [mul_assoc]
theorem isInvariant_upperTriangularRightAction_fppfBruhatDoubleCosetSubfunctor
    (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    (upperTriangularRightAction k (Order.SuccessorSubtype I)).IsInvariant
      (fppfBruhatDoubleCosetSubfunctor k I σ) :=
  fun _ (b : upperTriangularSubgroup _ _) {_} hx ↦
    mul_mem_fppfBruhatDoubleCosetSubfunctor_right k I hx b⁻¹
variable [OrderTop I]
/-- **Lemma**, `IsRightStabInvariant`. -/
theorem isRightStabInvariant_fppfBruhatDoubleCosetSubfunctor
    (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    (glFlagAction k I).IsRightStabInvariant (standardFlagBasePoint k I)
      (fppfBruhatDoubleCosetSubfunctor k I σ) := fun R {_} h hz ↦
  mul_mem_fppfBruhatDoubleCosetSubfunctor_right k I hz
    ⟨h.1, stabilizerSubgroup_standardFlagBasePoint k I R ▸ h.2⟩
theorem isRightStabInvariant_bruhatDoubleCosetSubfunctor
    (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    (glFlagAction k I).IsRightStabInvariant (standardFlagBasePoint k I)
      (bruhatDoubleCosetSubfunctor k I σ) := fun R {_} h hz ↦
  mul_mem_bruhatDoubleCosetSubfunctor_right k I hz
    ⟨h.1, stabilizerSubgroup_standardFlagBasePoint k I R ▸ h.2⟩
theorem fppfSuborbit_bruhatDoubleCosetSubfunctor_eq_schubertCellSubfunctor
    (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    (glFlagAction k I).fppfSuborbit (standardFlagBasePoint k I)
      (bruhatDoubleCosetSubfunctor k I σ) = schubertCellSubfunctor k I σ := by
  refine Subfunctor.ext <| funext fun R ↦ Set.ext fun F ↦ ?_
  rw [KGroupAction.mem_fppfSuborbit_iff, mem_schubertCellSubfunctor_iff]
  refine ⟨fun ⟨S, φ, hφ, z, ⟨b, c, hz⟩, hFz⟩ ↦ ⟨S, φ, hφ, b, ?_⟩, fun ⟨S, φ, hφ, b, hFb⟩ ↦ ?_⟩
  · rw [basePoint_standardFlagBasePoint] at hFz
    change (show Module.IFlag S _ I from (flagFunctor k I).map φ F) =
      ColFiniteMatrix.toLinearEquiv z • standardIFlag S I at hFz
    rw [hFz, hz, map_mul, map_mul, mul_smul, mul_smul,
      toLinearEquiv_smul_standardIFlag_eq_iff.mpr c.2]
  · let z : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) S)ˣ :=
      b.1 * ColFiniteMatrix.permMatrix σ * 1
    refine ⟨S, φ, hφ, z, ⟨b, 1, rfl⟩, ?_⟩; rw [basePoint_standardFlagBasePoint]
    change (show Module.IFlag S _ I from (flagFunctor k I).map φ F) =
      ColFiniteMatrix.toLinearEquiv z • standardIFlag S I
    rw [hFb]; dsimp [z]; rw [map_mul, map_mul, mul_smul, mul_smul, map_one, one_smul]
/-- **Proposition**: the quotient suborbit of $\mathrm{sh}(B \sigma B)$ equals $X^\circ_\sigma$. -/
theorem fppfSuborbit_fppfBruhatDoubleCosetSubfunctor_eq_schubertCellSubfunctor
    (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    (glFlagAction k I).fppfSuborbit (standardFlagBasePoint k I)
      (fppfBruhatDoubleCosetSubfunctor k I σ) = schubertCellSubfunctor k I σ := by
  refine le_antisymm (fun R F hF ↦ ?_) ?_
  · rw [KGroupAction.mem_fppfSuborbit_iff] at hF; obtain ⟨S, φ, hφ, z, hzS, hFz⟩ := hF
    obtain ⟨T, ψ, hψ, b, c, hzT⟩ := mem_fppfBruhatDoubleCosetSubfunctor_iff.mp hzS
    refine mem_schubertCellSubfunctor_iff.mpr ⟨T, φ ≫ ψ, hφ.comp hψ, b, ?_⟩
    have hFT : (flagFunctor k I).map (φ ≫ ψ) F =
        (glFlagAction k I).smul (((generalLinearGroupFunctor k _).map ψ).hom z)
          (basePoint (flagFunctor k I) (standardFlagBasePoint k I) T) := by
      rw [Functor.map_comp_apply, hFz, (glFlagAction k I).map_smul_apply, map_basePoint]
    rw [basePoint_standardFlagBasePoint] at hFT
    have hFT' : (show Module.IFlag T _ I from (flagFunctor k I).map (φ ≫ ψ) F) =
        ColFiniteMatrix.toLinearEquiv (b.1 * ColFiniteMatrix.permMatrix σ * c.1) •
          standardIFlag T I := by
      rw [hFT]; exact congrArg (fun m ↦ ColFiniteMatrix.toLinearEquiv m • standardIFlag T I) hzT
    rw [hFT', map_mul, map_mul, mul_smul, mul_smul, toLinearEquiv_smul_standardIFlag_eq_iff.mpr c.2]
  · rw [← fppfSuborbit_bruhatDoubleCosetSubfunctor_eq_schubertCellSubfunctor k I σ]
    exact fppfSheafifySubfunctor_mono fun R y ⟨z, hz⟩ ↦
      ⟨⟨z.1, bruhatDoubleCosetSubfunctor_le_fppfBruhatDoubleCosetSubfunctor k I σ R z.2⟩, hz⟩
theorem schubertCellSubfunctor_le_fppfStandardFlagOrbit
    (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    schubertCellSubfunctor k I σ ≤ fppfStandardFlagOrbit k I := by
  rw [← fppfSuborbit_fppfBruhatDoubleCosetSubfunctor_eq_schubertCellSubfunctor k I σ]
  exact (glFlagAction k I).fppfSuborbit_le_fppfOrbit (standardFlagBasePoint k I)
    (fppfBruhatDoubleCosetSubfunctor k I σ)
/-- Quotient projection $\mathrm{sh}(B \sigma B) \to X^\circ_\sigma$. -/
noncomputable def toSchubertCellFromFppfDoubleCoset (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    (fppfBruhatDoubleCosetSubfunctor k I σ).toFunctor ⟶ (schubertCellSubfunctor k I σ).toFunctor :=
  (glFlagAction k I).toFppfSuborbit (standardFlagBasePoint k I)
    (fppfBruhatDoubleCosetSubfunctor k I σ) ≫
    eqToHom (congrArg Subfunctor.toFunctor
      (fppfSuborbit_fppfBruhatDoubleCosetSubfunctor_eq_schubertCellSubfunctor k I σ))
/-- **Proposition**, fppf quotient property: $X^\circ_\sigma \cong \mathrm{sh}(B \sigma B) / B$. -/
theorem isFppfQuotient_schubertCellSubfunctor (σ : Equiv.Perm (Order.SuccessorSubtype I)) :
    ((glFlagAction k I).restrictStabilizerRightAction (standardFlagBasePoint k I)
      (isRightStabInvariant_fppfBruhatDoubleCosetSubfunctor k I σ)).IsFppfQuotient
      (schubertCellSubfunctor k I σ).toFunctor (toSchubertCellFromFppfDoubleCoset k I σ) := by
  have hsub := (glFlagAction k I).isFppfQuotient_fppfSuborbit (standardFlagBasePoint k I)
    (isRightStabInvariant_fppfBruhatDoubleCosetSubfunctor k I σ)
    (isFppfSheaf_fppfBruhatDoubleCosetSubfunctor k I σ).satisfiesFP1 (isFppfSheaf_flagFunctor k I)
  have heq := fppfSuborbit_fppfBruhatDoubleCosetSubfunctor_eq_schubertCellSubfunctor k I σ
  refine ⟨isFppfSheaf_schubertCellSubfunctor k I σ, ?_, fun {W} hW f hf ↦ ?_⟩
  · dsimp [toSchubertCellFromFppfDoubleCoset]; rw [← Category.assoc, hsub.2.1, Category.assoc]
  · obtain ⟨f', hf', huniq⟩ := hsub.2.2 hW f hf
    let eIso := eqToIso (congrArg Subfunctor.toFunctor heq)
    refine ⟨eIso.inv ≫ f', ?_, fun g hg ↦ ?_⟩
    · dsimp [toSchubertCellFromFppfDoubleCoset]
      change (_ ≫ eIso.hom) ≫ eIso.inv ≫ f' = f; rw [Category.assoc, Iso.hom_inv_id_assoc, hf']
    · have hg' : (glFlagAction k I).toFppfSuborbit (standardFlagBasePoint k I)
          (fppfBruhatDoubleCosetSubfunctor k I σ) ≫ eIso.hom ≫ g = f := by
        simpa [toSchubertCellFromFppfDoubleCoset, eIso, Category.assoc] using hg
      exact (Iso.inv_comp_eq eIso).mpr (huniq (eIso.hom ≫ g) hg').symm |>.symm
end StabilityAndQuotientIdentification
end AlgebraicGeometry
end Papers.arxiv_2112_00327
