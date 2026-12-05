module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Algebras
   describing pseudocomplemented, relatively pseudocomplemented and sectionally
   pseudocomplemented posets", arXiv:2103.12582, https://arxiv.org/abs/2103.12582. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12582.CongruenceTerms

/-!
# Section 7 Factor-Congruence Poset Decompositions

Bidirectional factor-congruence decomposition criteria (Section 7 of `arXiv:2103.12582v1`) for
relatively pseudocomplemented, sectionally pseudocomplemented, unital sectionally
pseudocomplemented, and strongly sectionally pseudocomplemented posets via their assigned algebras
`RelPcAssignedAlg`, `SectPcAssignedAlg`, and `SectPcTopAssignedAlg`.

## Main declarations

- `RelPcAssignedAlg.quotientCommMeetDirectoid`, `RelPcAssignedAlg.factorPairOrderIso`,
  `RelPcAssignedAlg.isRelPseudocomplementedQuadruple_quotient_of_isFactorPair`,
  `RelPcAssignedAlg.exists_poset_prod_decomp_of_factor_congruences`,
  `RelPcAssignedAlg.factor_congruences_of_poset_prod_decomp`,
  `RelPcAssignedAlg.poset_prod_decomp_iff_exists_assigned_factor_congruences`.
- `SectPcAssignedAlg.quotientLambdaLattice`, `SectPcAssignedAlg.factorPairOrderIso`,
  `SectPcAssignedAlg.isSectPseudocomplementedPoset_quotient_of_isFactorPair`,
  `SectPcAssignedAlg.exists_poset_prod_decomp_of_factor_congruences`,
  `SectPcAssignedAlg.factor_congruences_of_poset_prod_decomp`,
  `SectPcAssignedAlg.poset_prod_decomp_iff_exists_assigned_factor_congruences`.
- `SectPcTopAssignedAlg.quotientLambdaLattice`, `SectPcTopAssignedAlg.factorPairOrderIso`,
  `SectPcTopAssignedAlg.isSectPseudocomplementedWithTop_quotient_of_isFactorPair`,
  `SectPcTopAssignedAlg.isStronglySectPseudocomplementedQuadruple_quotient_of_isFactorPair`,
  `SectPcTopAssignedAlg.exists_poset_prod_decomp_of_factor_congruences`,
  `SectPcTopAssignedAlg.exists_strongly_poset_prod_decomp_of_factor_congruences`,
  `SectPcTopAssignedAlg.factor_congruences_of_poset_prod_decomp`,
  `SectPcTopAssignedAlg.poset_prod_decomp_iff_exists_assigned_factor_congruences`,
  `SectPcTopAssignedAlg.strongly_poset_prod_decomp_iff_exists_assigned_factor_congruences`.
-/

public section

namespace Papers.arxiv_2103_12582

universe u

open Order FirstOrder FirstOrder.Language

/-! ### 1. Quotient Operations and Product-Order Transfer Helpers -/

private lemma funMap_bin_toQuotient {L : Language} {M : Type*} [L.Structure M]
    (θ : L.Congruence M) (f : L.Functions 2) (a b : M) :
    Structure.funMap (L := L) f ![θ.toQuotient a, θ.toQuotient b] =
      θ.toQuotient (Structure.funMap (L := L) f ![a, b]) := by
  have hvec : ![θ.toQuotient a, θ.toQuotient b] = fun i ↦ θ.toQuotient (![a, b] i) :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [hvec, θ.funMap_toQuotient]

private lemma funMap_zero_toQuotient {L : Language} {M : Type*} [L.Structure M]
    (θ : L.Congruence M) (f : L.Functions 0) :
    (Structure.funMap (L := L) f ![] : θ.Quotient) =
      θ.toQuotient (Structure.funMap (L := L) f ![]) := by
  have hvec : (![] : Fin 0 → θ.Quotient) = fun i ↦ θ.toQuotient (![] i) := funext fun i ↦ i.elim0
  rw [hvec, θ.funMap_toQuotient]

private lemma nontrivial_quotient_of_ne_top {L : Language} {M : Type*} [L.Structure M]
    {θ : L.Congruence M} (hθ : θ ≠ ⊤) : Nontrivial θ.Quotient := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  apply hθ
  ext x y
  simp only [Congruence.top_rel, iff_true]
  exact Quotient.exact (Subsingleton.elim (θ.toQuotient x) (θ.toQuotient y))

private lemma ne_top_of_ker_fst {L : Language} {P M Q₁ Q₂ : Type*} [L.Structure M]
    (wrap : P → M) (e : P ≃ Q₁ × Q₂) (hnt : Nontrivial Q₁) (hne : Nonempty Q₂)
    {θ : L.Congruence M} (hker : ∀ x y : P, θ (wrap x) (wrap y) ↔ (e x).1 = (e y).1) :
    θ ≠ ⊤ := fun htop ↦ by
  obtain ⟨a₁, b₁, hab⟩ := hnt
  obtain ⟨y₂⟩ := hne
  have h := (hker (e.symm (a₁, y₂)) (e.symm (b₁, y₂))).mp (by rw [htop]; trivial)
  simp only [e.apply_symm_apply] at h
  exact hab h

private lemma ne_top_of_ker_snd {L : Language} {P M Q₁ Q₂ : Type*} [L.Structure M]
    (wrap : P → M) (e : P ≃ Q₁ × Q₂) (hne : Nonempty Q₁) (hnt : Nontrivial Q₂)
    {φ : L.Congruence M} (hker : ∀ x y : P, φ (wrap x) (wrap y) ↔ (e x).2 = (e y).2) :
    φ ≠ ⊤ := fun htop ↦ by
  obtain ⟨y₁⟩ := hne
  obtain ⟨a₂, b₂, hab⟩ := hnt
  have h := (hker (e.symm (y₁, a₂)) (e.symm (y₁, b₂))).mp (by rw [htop]; trivial)
  simp only [e.apply_symm_apply] at h
  exact hab h

private lemma isCodirectedOrder_fst_of_orderIso {P Q₁ Q₂ : Type*}
    [Preorder P] [Preorder Q₁] [Preorder Q₂] [IsCodirectedOrder P] [hne : Nonempty Q₂]
    (e : P ≃o Q₁ × Q₂) : IsCodirectedOrder Q₁ := by
  obtain ⟨y₂⟩ := hne
  refine ⟨fun a₁ b₁ ↦ ?_⟩
  obtain ⟨z, hza, hzb⟩ := exists_le_le (e.symm (a₁, y₂)) (e.symm (b₁, y₂))
  exact ⟨(e z).1, (e.le_symm_apply.mp hza).1, (e.le_symm_apply.mp hzb).1⟩

private lemma isDirectedOrder_fst_of_orderIso {P Q₁ Q₂ : Type*}
    [Preorder P] [Preorder Q₁] [Preorder Q₂] [hd : IsDirectedOrder P] [hne : Nonempty Q₂]
    (e : P ≃o Q₁ × Q₂) : IsDirectedOrder Q₁ := by
  let ⟨y₂⟩ := hne
  refine ⟨fun a₁ b₁ ↦ ?_⟩
  obtain ⟨z, haz, hbz⟩ := hd.directed (e.symm (a₁, y₂)) (e.symm (b₁, y₂))
  exact ⟨(e z).1, (e.symm_apply_le.mp haz).1, (e.symm_apply_le.mp hbz).1⟩

private lemma isAssignedMeetDirectoid_pullback_of_orderIso {P Q₁ Q₂ : Type*}
    [PartialOrder P] [PartialOrder Q₁] [PartialOrder Q₂] {inf₁ : Q₁ → Q₁ → Q₁}
    {inf₂ : Q₂ → Q₂ → Q₂} (e : P ≃o Q₁ × Q₂) (h₁ : IsAssignedMeetDirectoid inf₁)
    (h₂ : IsAssignedMeetDirectoid inf₂) :
    IsAssignedMeetDirectoid
      (fun x y : P ↦ e.symm (inf₁ (e x).1 (e y).1, inf₂ (e x).2 (e y).2)) := by
  rw [isAssignedMeetDirectoid_iff_prescription]
  refine ⟨fun x y ↦ congrArg e.symm (Prod.ext (h₁.comm _ _) (h₂.comm _ _)),
    fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
  · have hxy' := e.map_rel_iff.mpr hxy
    rw [h₁.eq_left_of_le hxy'.1, h₂.eq_left_of_le hxy'.2, e.symm_apply_apply]
  · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, e.symm_apply_le]
    exact ⟨⟨h₁.inf_le_left _ _, h₂.inf_le_left _ _⟩,
      ⟨h₁.inf_le_right _ _, h₂.inf_le_right _ _⟩⟩

private lemma isAssignedJoinDirectoid_pullback_of_orderIso {P Q₁ Q₂ : Type*}
    [PartialOrder P] [PartialOrder Q₁] [PartialOrder Q₂] {sup₁ : Q₁ → Q₁ → Q₁}
    {sup₂ : Q₂ → Q₂ → Q₂} (e : P ≃o Q₁ × Q₂) (h₁ : IsAssignedJoinDirectoid sup₁)
    (h₂ : IsAssignedJoinDirectoid sup₂) :
    IsAssignedJoinDirectoid
      (fun x y : P ↦ e.symm (sup₁ (e x).1 (e y).1, sup₂ (e x).2 (e y).2)) := by
  rw [isAssignedJoinDirectoid_iff_prescription]
  refine ⟨fun x y ↦ congrArg e.symm (Prod.ext (h₁.comm _ _) (h₂.comm _ _)),
    fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
  · have hxy' := e.map_rel_iff.mpr hxy
    rw [h₁.eq_right_of_le hxy'.1, h₂.eq_right_of_le hxy'.2, e.symm_apply_apply]
  · simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, e.le_symm_apply]
    exact ⟨⟨h₁.le_sup_left _ _, h₂.le_sup_left _ _⟩,
      ⟨h₁.le_sup_right _ _, h₂.le_sup_right _ _⟩⟩

private lemma isRelPseudocomplementedQuadruple_fst_of_orderIso {P Q₁ Q₂ : Type*}
    [PartialOrder P] [PartialOrder Q₁] [PartialOrder Q₂]
    {imp : P → P → P} {one : P} {imp₁ : Q₁ → Q₁ → Q₁} {one₁ : Q₁}
    {imp₂ : Q₂ → Q₂ → Q₂} {one₂ : Q₂}
    (hP : IsRelPseudocomplementedQuadruple imp one) (e : P ≃o Q₁ × Q₂)
    (himp : ∀ x y : P, e (imp x y) = (imp₁ (e x).1 (e y).1, imp₂ (e x).2 (e y).2))
    (hone : e one = (one₁, one₂)) : IsRelPseudocomplementedQuadruple imp₁ one₁ := by
  have hp := isRelPseudocomplementedQuadruple_iff.mp hP
  have hone_le (q₁ : Q₁) (q₂ : Q₂) : (q₁, q₂) ≤ (one₁, one₂) := by
    rw [← hone, ← e.apply_symm_apply (q₁, q₂), e.map_rel_iff]; exact hp.1 _
  have hone₁ (q₁ : Q₁) : q₁ ≤ one₁ := (hone_le q₁ one₂).1
  have hone₂ (q₂ : Q₂) : q₂ ≤ one₂ := (hone_le one₁ q₂).2
  have himp₂_one : imp₂ one₂ one₂ = one₂ := by
    have h := congrArg Prod.snd (himp one one); rw [hP.imp_self_eq_one, hone] at h; exact h.symm
  have hsub_iff (a₁ b₁ z₁ : Q₁) :
      lowerBounds ({a₁, z₁} : Set Q₁) ⊆ lowerBounds ({b₁} : Set Q₁) ↔
        lowerBounds ({e.symm (a₁, one₂), e.symm (z₁, one₂)} : Set P) ⊆
          lowerBounds ({e.symm (b₁, one₂)} : Set P) := by
    refine ⟨fun h w hw ↦ ?_, fun h w₁ hw₁ ↦ ?_⟩
    · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq] at hw ⊢
      have hwb : (e w).1 ≤ b₁ :=
        h (by simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff,
          forall_eq_or_imp, forall_eq]; exact ⟨(e.le_symm_apply.mp hw.1).1,
            (e.le_symm_apply.mp hw.2).1⟩) (Set.mem_singleton b₁)
      exact e.le_symm_apply.mpr ⟨hwb, hone₂ (e w).2⟩
    · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq] at hw₁ ⊢
      have hmem : e.symm (w₁, one₂) ∈
          lowerBounds ({e.symm (a₁, one₂), e.symm (z₁, one₂)} : Set P) := by
        simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
          forall_eq, OrderIso.symm_apply_le, e.apply_symm_apply]
        exact ⟨⟨hw₁.1, le_rfl⟩, ⟨hw₁.2, le_rfl⟩⟩
      exact (e.symm.map_rel_iff'.mp (h hmem (Set.mem_singleton _))).1
  refine isRelPseudocomplementedQuadruple_iff.mpr ⟨hone₁, fun a₁ b₁ ↦ ?_⟩
  let a := e.symm (a₁, one₂); let b := e.symm (b₁, one₂)
  have he_imp : e (imp a b) = (imp₁ a₁ b₁, one₂) := by
    rw [himp a b, e.apply_symm_apply, e.apply_symm_apply, himp₂_one]
  refine ⟨?_, fun z₁ hz₁ ↦ ?_⟩
  · change lowerBounds {a₁, imp₁ a₁ b₁} ⊆ lowerBounds {b₁}
    rw [hsub_iff, e.symm_apply_eq.mpr he_imp.symm]; exact (hp.2 a b).1
  · exact (he_imp ▸ e.symm_apply_le.mp ((hp.2 a b).2 ((hsub_iff a₁ b₁ z₁).mp hz₁)) :
      (z₁, one₂) ≤ (imp₁ a₁ b₁, one₂)).1

private lemma isSectPseudocomplementedPoset_fst_of_orderIso {P Q₁ Q₂ : Type*}
    [PartialOrder P] [PartialOrder Q₁] [PartialOrder Q₂] [IsDirectedOrder P] [hne : Nonempty Q₂]
    {sectImp : P → P → P} {sectImp₁ : Q₁ → Q₁ → Q₁} {sectImp₂ : Q₂ → Q₂ → Q₂}
    (hP : IsSectPseudocomplementedPoset P sectImp) (e : P ≃o Q₁ × Q₂)
    (himp : ∀ x y : P, e (sectImp x y) = (sectImp₁ (e x).1 (e y).1, sectImp₂ (e x).2 (e y).2)) :
    IsSectPseudocomplementedPoset Q₁ sectImp₁ := by
  let ⟨y₂⟩ := hne
  have hd₁ : IsDirectedOrder Q₁ := isDirectedOrder_fst_of_orderIso e
  have hle_sect₂ (a₁ : Q₁) : y₂ ≤ sectImp₂ y₂ y₂ := by
    have href := (e.map_rel_iff.mpr (hP.right_le_sectImp (e.symm (a₁, y₂)) (e.symm (a₁, y₂)))).2
    rwa [himp, e.apply_symm_apply] at href
  have hmemU (a₁ b₁ c₁ : Q₁) (c₂ : Q₂) (hyc : y₂ ≤ c₂) (w : P) :
      w ∈ lowerBounds (insert (e.symm (c₁, c₂))
        (upperBounds ({e.symm (a₁, y₂), e.symm (b₁, y₂)} : Set P))) ↔
      (e w).1 ∈ lowerBounds (insert c₁ (upperBounds ({a₁, b₁} : Set Q₁))) ∧ (e w).2 ≤ y₂ := by
    simp only [mem_lowerBounds, Set.mem_insert_iff, mem_upperBounds, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, and_imp, e.le_symm_apply]
    refine ⟨fun ⟨⟨hwc₁, _⟩, hwu⟩ ↦ ?_, fun ⟨⟨hwc₁, hwu₁⟩, hwy₂⟩ ↦ ?_⟩
    · obtain ⟨u₁, hau₁, hbu₁⟩ := hd₁.directed a₁ b₁
      have hwy := e.le_symm_apply.mp <| hwu (e.symm (u₁, y₂))
        (e.symm.map_rel_iff.mpr ⟨hau₁, le_rfl⟩) (e.symm.map_rel_iff.mpr ⟨hbu₁, le_rfl⟩)
      exact ⟨⟨hwc₁, fun u₁ hau hbu ↦
        (e.le_symm_apply.mp <| hwu (e.symm (u₁, y₂))
          (e.symm.map_rel_iff.mpr ⟨hau, le_rfl⟩) (e.symm.map_rel_iff.mpr ⟨hbu, le_rfl⟩)).1⟩,
        hwy.2⟩
    · exact ⟨⟨hwc₁, hwy₂.trans hyc⟩, fun u hau hbu ↦
        e.map_rel_iff.mp ⟨hwu₁ (e u).1 (e.symm_apply_le.mp hau).1 (e.symm_apply_le.mp hbu).1,
          hwy₂.trans (e.symm_apply_le.mp hau).2⟩⟩
  refine isSectPseudocomplementedPoset_iff_three.mpr ⟨fun a₁ b₁ ↦ ?_, fun a₁ b₁ w hw ↦ ?_,
    fun a₁ b₁ z₁ hz₁ ↦ ?_⟩
  · have href := e.map_rel_iff.mpr (hP.right_le_sectImp (e.symm (a₁, y₂)) (e.symm (b₁, y₂)))
    rw [himp, e.apply_symm_apply, e.apply_symm_apply] at href
    exact href.1
  · let a := e.symm (a₁, y₂); let b := e.symm (b₁, y₂)
    have hmemP : e.symm (w, y₂) ∈ lowerBounds (insert (sectImp a b) (upperBounds {a, b})) := by
      have he_imp : e (sectImp a b) = (sectImp₁ a₁ b₁, sectImp₂ y₂ y₂) := by
        rw [himp, e.apply_symm_apply, e.apply_symm_apply]
      rw [← e.symm_apply_eq.mpr he_imp.symm]
      rw [hmemU a₁ b₁ (sectImp₁ a₁ b₁) (sectImp₂ y₂ y₂) (hle_sect₂ a₁) (e.symm (w, y₂)),
        e.apply_symm_apply]
      exact ⟨hw, le_rfl⟩
    rw [(isSectPseudocomplementedPoset_iff.mp hP a b).1] at hmemP
    intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    exact (e.symm.map_rel_iff'.mp (hmemP (Set.mem_singleton b))).1
  · let a := e.symm (a₁, y₂); let b := e.symm (b₁, y₂); let z := e.symm (z₁, y₂)
    have hL : lowerBounds (insert z (upperBounds {a, b})) = lowerBounds {b} := by
      ext w
      rw [hmemU a₁ b₁ z₁ y₂ le_rfl w, hz₁]
      simp only [mem_lowerBounds, Set.mem_singleton_iff, forall_eq]
      change (e w).1 ≤ (b₁, y₂).1 ∧ (e w).2 ≤ (b₁, y₂).2 ↔ w ≤ e.symm (b₁, y₂)
      rw [← Prod.le_def, e.le_symm_apply]
    have hle := e.map_rel_iff.mpr ((isSectPseudocomplementedPoset_iff.mp hP a b).2 hL)
    dsimp only [a, b, z] at hle
    rw [himp, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply] at hle
    exact hle.1

private lemma isSectPseudocomplementedWithTop_fst_of_orderIso {P Q₁ Q₂ : Type*}
    [PartialOrder P] [PartialOrder Q₁] [PartialOrder Q₂]
    {sectImp : P → P → P} {one : P} {sectImp₁ : Q₁ → Q₁ → Q₁} {one₁ : Q₁}
    {sectImp₂ : Q₂ → Q₂ → Q₂} {one₂ : Q₂}
    (hP : IsSectPseudocomplementedWithTop sectImp one) (e : P ≃o Q₁ × Q₂)
    (himp : ∀ x y : P, e (sectImp x y) = (sectImp₁ (e x).1 (e y).1, sectImp₂ (e x).2 (e y).2))
    (hone : e one = (one₁, one₂)) : IsSectPseudocomplementedWithTop sectImp₁ one₁ := by
  have hp := isSectPseudocomplementedWithTop_iff.mp hP
  let _ : IsDirectedOrder P := isDirectedOrder_of_forall_le hp.2
  have hone₁ : ∀ q₁ : Q₁, q₁ ≤ one₁ := fun q₁ ↦ by
    have h := e.map_rel_iff.mpr (hp.2 (e.symm (q₁, one₂)))
    rw [e.apply_symm_apply, hone] at h; exact h.1
  exact isSectPseudocomplementedWithTop_iff.mpr
    ⟨@isSectPseudocomplementedPoset_fst_of_orderIso P Q₁ Q₂ _ _ _ _ ⟨one₂⟩ _ _ _ hp.1 e himp,
      hone₁⟩

/-! ### 2. `RelPcAssignedAlg`: Quotients and Factor-Congruence Equivalence -/

namespace RelPcAssignedAlg
section QuotientOps
variable {P : Type*} {inf imp : P → P → P} {one : P}

/-- Relative pseudocomplementation induced on `CommMeetDirectoid.InducedPoset θ.Quotient`. -/
@[expose] def quotientImp (θ : relPcAlgLang.Congruence (RelPcAssignedAlg P inf imp one))
    (a b : CommMeetDirectoid.InducedPoset θ.Quotient) :
    CommMeetDirectoid.InducedPoset θ.Quotient :=
  ⟨Structure.funMap (L := relPcAlgLang) .impOp ![a.toDirectoid, b.toDirectoid]⟩

/-- Definitional unfolding of `RelPcAssignedAlg.quotientImp`. -/
theorem quotientImp_def (θ : relPcAlgLang.Congruence (RelPcAssignedAlg P inf imp one))
    (a b : CommMeetDirectoid.InducedPoset θ.Quotient) : quotientImp θ a b =
      ⟨Structure.funMap (L := relPcAlgLang) .impOp ![a.toDirectoid, b.toDirectoid]⟩ := rfl

@[simp, grind =] theorem quotientImp_quotMk
    (θ : relPcAlgLang.Congruence (RelPcAssignedAlg P inf imp one)) (x y : P) :
    quotientImp θ ⟨θ.toQuotient ⟨x⟩⟩ ⟨θ.toQuotient ⟨y⟩⟩ = ⟨θ.toQuotient ⟨imp x y⟩⟩ :=
  CommMeetDirectoid.InducedPoset.ext (funMap_bin_toQuotient θ RelPcAlgFunc.impOp ⟨x⟩ ⟨y⟩)

/-- Top element induced on `CommMeetDirectoid.InducedPoset θ.Quotient`. -/
@[expose] def quotientOne (θ : relPcAlgLang.Congruence (RelPcAssignedAlg P inf imp one)) :
    CommMeetDirectoid.InducedPoset θ.Quotient :=
  ⟨Structure.funMap (L := relPcAlgLang) .oneOp ![]⟩

/-- Definitional unfolding of `RelPcAssignedAlg.quotientOne`. -/
theorem quotientOne_def (θ : relPcAlgLang.Congruence (RelPcAssignedAlg P inf imp one)) :
    quotientOne θ = ⟨Structure.funMap (L := relPcAlgLang) .oneOp ![]⟩ := rfl

@[simp, grind =] theorem quotientOne_eq_quotMk
    (θ : relPcAlgLang.Congruence (RelPcAssignedAlg P inf imp one)) :
    quotientOne θ = ⟨θ.toQuotient ⟨one⟩⟩ :=
  CommMeetDirectoid.InducedPoset.ext (funMap_zero_toQuotient θ RelPcAlgFunc.oneOp)

end QuotientOps

section FactorDecomposition
variable {P : Type*} [PartialOrder P] {inf imp : P → P → P} {one : P}

/-- Every congruence quotient `θ.Quotient` of `RelPcAssignedAlg P inf imp one` inherits a
canonical `CommMeetDirectoid` structure from `hinf : IsAssignedMeetDirectoid inf`. -/
@[expose, instance_reducible]
def quotientCommMeetDirectoid (hinf : IsAssignedMeetDirectoid inf)
    (θ : relPcAlgLang.Congruence (RelPcAssignedAlg P inf imp one)) :
    CommMeetDirectoid θ.Quotient where
  min q₁ q₂ := Structure.funMap (L := relPcAlgLang) .infOp ![q₁, q₂]
  inf_idem q := Congruence.induction_on q fun x ↦ by
    simp only [funMap_bin_toQuotient]
    exact congrArg θ.toQuotient (RelPcAssignedAlg.ext (hinf.idem x.toCarrier))
  inf_comm q₁ q₂ := Congruence.induction_on q₁ fun x ↦ Congruence.induction_on q₂ fun y ↦ by
    simp only [funMap_bin_toQuotient]
    exact congrArg θ.toQuotient (RelPcAssignedAlg.ext (hinf.comm x.toCarrier y.toCarrier))
  inf_absorb_right q₁ q₂ q₃ := Congruence.induction_on q₁ fun x ↦
    Congruence.induction_on q₂ fun y ↦ Congruence.induction_on q₃ fun z ↦ by
      simp only [funMap_bin_toQuotient]
      exact congrArg θ.toQuotient
        (RelPcAssignedAlg.ext (hinf.absorb_right x.toCarrier y.toCarrier z.toCarrier))

/-- Explicit poset order isomorphism
`P ≃o CommMeetDirectoid.InducedPoset θ.Quotient × CommMeetDirectoid.InducedPoset φ.Quotient`
induced by `hpair.quotientProdEquiv` for a factor congruence pair `(θ, φ)`. -/
@[expose] noncomputable def factorPairOrderIso (hinf : IsAssignedMeetDirectoid inf)
    {θ φ : relPcAlgLang.Congruence (RelPcAssignedAlg P inf imp one)} (hpair : θ.IsFactorPair φ) :
    let _ := quotientCommMeetDirectoid hinf θ; let _ := quotientCommMeetDirectoid hinf φ
    P ≃o CommMeetDirectoid.InducedPoset θ.Quotient × CommMeetDirectoid.InducedPoset φ.Quotient :=
  let _ := quotientCommMeetDirectoid hinf θ; let _ := quotientCommMeetDirectoid hinf φ
  { toFun := fun x ↦ (⟨(hpair.quotientProdEquiv ⟨x⟩).1⟩, ⟨(hpair.quotientProdEquiv ⟨x⟩).2⟩)
    invFun := fun pq ↦ (hpair.quotientProdEquiv.symm (pq.1.toDirectoid, pq.2.toDirectoid)).toCarrier
    left_inv := fun x ↦ congrArg toCarrier (hpair.quotientProdEquiv.symm_apply_apply ⟨x⟩)
    right_inv := fun ⟨⟨q₁⟩, ⟨q₂⟩⟩ ↦ by
      have h := hpair.quotientProdEquiv.apply_symm_apply (q₁, q₂)
      exact Prod.ext (CommMeetDirectoid.InducedPoset.ext (congrArg Prod.fst h))
        (CommMeetDirectoid.InducedPoset.ext (congrArg Prod.snd h))
    map_rel_iff' := fun {x y} ↦ by
      change (Structure.funMap (L := relPcAlgLang) .infOp ![θ.toQuotient ⟨x⟩, θ.toQuotient ⟨y⟩] =
            θ.toQuotient ⟨x⟩ ∧
          Structure.funMap (L := relPcAlgLang) .infOp ![φ.toQuotient ⟨x⟩, φ.toQuotient ⟨y⟩] =
            φ.toQuotient ⟨x⟩) ↔ x ≤ y
      simp only [funMap_bin_toQuotient]
      change (θ.quotMk ⟨inf x y⟩ = θ.quotMk ⟨x⟩ ∧ φ.quotMk ⟨inf x y⟩ = φ.quotMk ⟨x⟩) ↔ x ≤ y
      rw [← Prod.mk.injEq, ← Congruence.IsFactorPair.quotientProdEquiv_apply hpair ⟨inf x y⟩,
        ← Congruence.IsFactorPair.quotientProdEquiv_apply hpair ⟨x⟩,
        hpair.quotientProdEquiv.injective.eq_iff, RelPcAssignedAlg.ext_iff, hinf.le_iff] }

theorem factorPairOrderIso_apply (hinf : IsAssignedMeetDirectoid inf)
    {θ φ : relPcAlgLang.Congruence (RelPcAssignedAlg P inf imp one)}
    (hpair : θ.IsFactorPair φ) (x : P) :
    let _ := quotientCommMeetDirectoid hinf θ; let _ := quotientCommMeetDirectoid hinf φ
    factorPairOrderIso hinf hpair x = (⟨θ.quotMk ⟨x⟩⟩, ⟨φ.quotMk ⟨x⟩⟩) := rfl

theorem factorPairOrderIso_symm_apply (hinf : IsAssignedMeetDirectoid inf)
    {θ φ : relPcAlgLang.Congruence (RelPcAssignedAlg P inf imp one)} (hpair : θ.IsFactorPair φ)
    (pq : CommMeetDirectoid.InducedPoset θ.Quotient × CommMeetDirectoid.InducedPoset φ.Quotient) :
    let _ := quotientCommMeetDirectoid hinf θ; let _ := quotientCommMeetDirectoid hinf φ
    (factorPairOrderIso hinf hpair).symm pq =
      (hpair.quotientProdEquiv.symm (pq.1.toDirectoid, pq.2.toDirectoid)).toCarrier := rfl

/-- `RelPcAssignedAlg.factorPairOrderIso` intertwines `imp` with
`(quotientImp θ, quotientImp φ)`. -/
theorem factorPairOrderIso_map_imp (hinf : IsAssignedMeetDirectoid inf)
    {θ φ : relPcAlgLang.Congruence (RelPcAssignedAlg P inf imp one)}
    (hpair : θ.IsFactorPair φ) (x y : P) :
    let _ := quotientCommMeetDirectoid hinf θ; let _ := quotientCommMeetDirectoid hinf φ
    factorPairOrderIso hinf hpair (imp x y) =
      (quotientImp θ (factorPairOrderIso hinf hpair x).1 (factorPairOrderIso hinf hpair y).1,
       quotientImp φ (factorPairOrderIso hinf hpair x).2 (factorPairOrderIso hinf hpair y).2) :=
  Prod.ext (quotientImp_quotMk θ x y).symm (quotientImp_quotMk φ x y).symm

/-- `RelPcAssignedAlg.factorPairOrderIso` sends `one` to `(quotientOne θ, quotientOne φ)`. -/
theorem factorPairOrderIso_map_one (hinf : IsAssignedMeetDirectoid inf)
    {θ φ : relPcAlgLang.Congruence (RelPcAssignedAlg P inf imp one)} (hpair : θ.IsFactorPair φ) :
    let _ := quotientCommMeetDirectoid hinf θ; let _ := quotientCommMeetDirectoid hinf φ
    factorPairOrderIso hinf hpair one = (quotientOne θ, quotientOne φ) :=
  Prod.ext (quotientOne_eq_quotMk θ).symm (quotientOne_eq_quotMk φ).symm

/-- For any factor congruence pair `(θ, φ)` on `RelPcAssignedAlg P inf imp one`, the induced poset
on `θ.Quotient` inherits `IsRelPseudocomplementedQuadruple`. -/
theorem isRelPseudocomplementedQuadruple_quotient_of_isFactorPair
    (hP : IsRelPseudocomplementedQuadruple imp one) (hinf : IsAssignedMeetDirectoid inf)
    {θ φ : relPcAlgLang.Congruence (RelPcAssignedAlg P inf imp one)} (hpair : θ.IsFactorPair φ) :
    let _ := quotientCommMeetDirectoid hinf θ
    IsRelPseudocomplementedQuadruple (quotientImp θ) (quotientOne θ) :=
  let _ := quotientCommMeetDirectoid hinf θ; let _ := quotientCommMeetDirectoid hinf φ
  isRelPseudocomplementedQuadruple_fst_of_orderIso hP (factorPairOrderIso hinf hpair)
    (factorPairOrderIso_map_imp hinf hpair) (factorPairOrderIso_map_one hinf hpair)

/-- Section 7 (direct direction): factor congruences `(θ, φ)` satisfying `θ ⊔ φ = ⊤`,
`θ ⊓ φ = ⊥`, and `θ.Permutes φ` yield a direct product poset decomposition of `P`. -/
theorem exists_poset_prod_decomp_of_factor_congruences
    (hP : IsRelPseudocomplementedQuadruple imp one) (hinf : IsAssignedMeetDirectoid inf)
    {θ φ : relPcAlgLang.Congruence (RelPcAssignedAlg P inf imp one)}
    (hsup : θ ⊔ φ = ⊤) (hinf_bot : θ ⊓ φ = ⊥) (hperm : θ.Permutes φ) :
    let _ := quotientCommMeetDirectoid hinf θ; let _ := quotientCommMeetDirectoid hinf φ
    IsRelPseudocomplementedQuadruple (quotientImp θ) (quotientOne θ) ∧
      IsRelPseudocomplementedQuadruple (quotientImp φ) (quotientOne φ) ∧
      ∃ e : P ≃o CommMeetDirectoid.InducedPoset θ.Quotient ×
          CommMeetDirectoid.InducedPoset φ.Quotient,
        (∀ x y : P, e (imp x y) =
          (quotientImp θ (e x).1 (e y).1, quotientImp φ (e x).2 (e y).2)) ∧
        e one = (quotientOne θ, quotientOne φ) :=
  let _ := quotientCommMeetDirectoid hinf θ; let _ := quotientCommMeetDirectoid hinf φ
  let hpair : θ.IsFactorPair φ :=
    Congruence.isFactorPair_iff_inf_eq_bot_and_sup_eq_top_and_permutes.mpr ⟨hinf_bot, hsup, hperm⟩
  ⟨isRelPseudocomplementedQuadruple_quotient_of_isFactorPair hP hinf hpair,
   isRelPseudocomplementedQuadruple_quotient_of_isFactorPair hP hinf hpair.symm,
   factorPairOrderIso hinf hpair, factorPairOrderIso_map_imp hinf hpair,
   factorPairOrderIso_map_one hinf hpair⟩

end FactorDecomposition

/-- Section 7 (converse direction): an algebraic-compatible poset product decomposition
`P ≃ Q₁ × Q₂` induces coordinate-kernel factor congruences `(θ, φ)` on `RelPcAssignedAlg P inf
imp one` satisfying `θ ⟨x⟩ ⟨y⟩ ↔ (e x).1 = (e y).1`, `φ ⟨x⟩ ⟨y⟩ ↔ (e x).2 = (e y).2`,
`θ ⊔ φ = ⊤`, `θ ⊓ φ = ⊥`, and `θ.Permutes φ`. -/
theorem factor_congruences_of_poset_prod_decomp {P Q₁ Q₂ : Type*} {inf imp : P → P → P} {one : P}
    {inf₁ imp₁ : Q₁ → Q₁ → Q₁} {one₁ : Q₁} {inf₂ imp₂ : Q₂ → Q₂ → Q₂} {one₂ : Q₂}
    (e : P ≃ Q₁ × Q₂)
    (hinf_map : ∀ x y : P, e (inf x y) = (inf₁ (e x).1 (e y).1, inf₂ (e x).2 (e y).2))
    (himp_map : ∀ x y : P, e (imp x y) = (imp₁ (e x).1 (e y).1, imp₂ (e x).2 (e y).2))
    (hone_map : e one = (one₁, one₂)) :
    ∃ θ φ : relPcAlgLang.Congruence (RelPcAssignedAlg P inf imp one),
      (∀ x y : P, θ ⟨x⟩ ⟨y⟩ ↔ (e x).1 = (e y).1) ∧
      (∀ x y : P, φ ⟨x⟩ ⟨y⟩ ↔ (e x).2 = (e y).2) ∧
      θ ⊔ φ = ⊤ ∧ θ ⊓ φ = ⊥ ∧ θ.Permutes φ := by
  let eAlg : RelPcAssignedAlg P inf imp one ≃[relPcAlgLang]
      RelPcAssignedAlg Q₁ inf₁ imp₁ one₁ × RelPcAssignedAlg Q₂ inf₂ imp₂ one₂ :=
    { toFun := fun x ↦ (⟨(e x.toCarrier).1⟩, ⟨(e x.toCarrier).2⟩)
      invFun := fun p ↦ ⟨e.symm (p.1.toCarrier, p.2.toCarrier)⟩
      left_inv := fun x ↦ RelPcAssignedAlg.ext (e.symm_apply_apply x.toCarrier)
      right_inv := fun p ↦ Prod.ext
        (RelPcAssignedAlg.ext (congrArg Prod.fst (e.apply_symm_apply _)))
        (RelPcAssignedAlg.ext (congrArg Prod.snd (e.apply_symm_apply _)))
      map_fun' := fun {n} f x ↦ match n, f with
        | 2, .infOp => Prod.ext
            (RelPcAssignedAlg.ext (congrArg Prod.fst (hinf_map (x 0).toCarrier (x 1).toCarrier)))
            (RelPcAssignedAlg.ext (congrArg Prod.snd (hinf_map (x 0).toCarrier (x 1).toCarrier)))
        | 2, .impOp => Prod.ext
            (RelPcAssignedAlg.ext (congrArg Prod.fst (himp_map (x 0).toCarrier (x 1).toCarrier)))
            (RelPcAssignedAlg.ext (congrArg Prod.snd (himp_map (x 0).toCarrier (x 1).toCarrier)))
        | 0, .oneOp => Prod.ext (RelPcAssignedAlg.ext (congrArg Prod.fst hone_map))
            (RelPcAssignedAlg.ext (congrArg Prod.snd hone_map))
      map_rel' := fun r _ ↦ Empty.elim r }
  have hpair := isFactorPair_ker_prod_of_equiv eAlg
  have hcond := Congruence.isFactorPair_iff_inf_eq_bot_and_sup_eq_top_and_permutes.mp hpair
  refine ⟨_, _, fun x y ↦ ?_, fun x y ↦ ?_, hcond.2.1, hcond.1, hcond.2.2⟩
  · simp only [Congruence.ker_rel, Hom.comp_apply, Hom.fst_apply, Equiv.coe_toHom]
    exact RelPcAssignedAlg.ext_iff
  · simp only [Congruence.ker_rel, Hom.comp_apply, Hom.snd_apply, Equiv.coe_toHom]
    exact RelPcAssignedAlg.ext_iff

/-- Section 7 equivalence for downward-directed relatively pseudocomplemented posets: `P`
decomposes as a nontrivial direct product `P ≃o Q₁ × Q₂` (`Nontrivial Q₁ ∧ Nontrivial Q₂`) of two
relatively pseudocomplemented posets iff there exists an assigned algebra
`RelPcAssignedAlg P inf imp one` admitting nontrivial factor congruences `(θ, φ)` with
`θ ≠ ⊤`, `φ ≠ ⊤`, `θ ⊔ φ = ⊤`, `θ ⊓ φ = ⊥`, and `θ.Permutes φ`. -/
theorem poset_prod_decomp_iff_exists_assigned_factor_congruences {P : Type u} [PartialOrder P]
    [IsCodirectedOrder P] {imp : P → P → P} {one : P}
    (hP : IsRelPseudocomplementedQuadruple imp one) :
    (∃ (Q₁ Q₂ : Type u) (_ : PartialOrder Q₁) (_ : PartialOrder Q₂)
        (imp₁ : Q₁ → Q₁ → Q₁) (one₁ : Q₁) (imp₂ : Q₂ → Q₂ → Q₂) (one₂ : Q₂) (e : P ≃o Q₁ × Q₂),
        Nontrivial Q₁ ∧ Nontrivial Q₂ ∧
        IsRelPseudocomplementedQuadruple imp₁ one₁ ∧
        IsRelPseudocomplementedQuadruple imp₂ one₂ ∧
        (∀ x y : P, e (imp x y) = (imp₁ (e x).1 (e y).1, imp₂ (e x).2 (e y).2)) ∧
        e one = (one₁, one₂)) ↔
      ∃ inf : P → P → P, IsAssignedMeetDirectoid inf ∧
        ∃ θ φ : relPcAlgLang.Congruence (RelPcAssignedAlg P inf imp one),
          θ ≠ ⊤ ∧ φ ≠ ⊤ ∧ θ ⊔ φ = ⊤ ∧ θ ⊓ φ = ⊥ ∧ θ.Permutes φ := by
  constructor
  · rintro ⟨Q₁, Q₂, _, _, imp₁, one₁, imp₂, one₂, e, hnt₁, hnt₂, _, _, himp, hone⟩
    let _ : Nonempty Q₁ := ⟨one₁⟩
    let _ : Nonempty Q₂ := ⟨one₂⟩
    let _ : IsCodirectedOrder Q₁ := isCodirectedOrder_fst_of_orderIso e
    let _ : IsCodirectedOrder Q₂ :=
      isCodirectedOrder_fst_of_orderIso (e.trans (OrderIso.prodComm (α := Q₁) (β := Q₂)))
    obtain ⟨inf₁, hinf₁⟩ := exists_isAssignedMeetDirectoid Q₁
    obtain ⟨inf₂, hinf₂⟩ := exists_isAssignedMeetDirectoid Q₂
    let inf : P → P → P := fun x y ↦ e.symm (inf₁ (e x).1 (e y).1, inf₂ (e x).2 (e y).2)
    obtain ⟨θ, φ, hθ_ker, hφ_ker, hsup, hinf_bot, hperm⟩ :=
      factor_congruences_of_poset_prod_decomp e.toEquiv
        (fun x y ↦ e.apply_symm_apply _) himp hone
    refine ⟨inf, isAssignedMeetDirectoid_pullback_of_orderIso e hinf₁ hinf₂,
      θ, φ, ne_top_of_ker_fst RelPcAssignedAlg.ofCarrier e.toEquiv hnt₁ ⟨one₂⟩ hθ_ker,
      ne_top_of_ker_snd RelPcAssignedAlg.ofCarrier e.toEquiv ⟨one₁⟩ hnt₂ hφ_ker,
      hsup, hinf_bot, hperm⟩
  · rintro ⟨inf, hinf, θ, φ, hθ_ne, hφ_ne, hsup, hinf_bot, hperm⟩
    let _ := quotientCommMeetDirectoid hinf θ
    let _ := quotientCommMeetDirectoid hinf φ
    obtain ⟨hq₁, hq₂, e, himp, hone⟩ :=
      exists_poset_prod_decomp_of_factor_congruences hP hinf hsup hinf_bot hperm
    exact ⟨CommMeetDirectoid.InducedPoset θ.Quotient, CommMeetDirectoid.InducedPoset φ.Quotient,
      inferInstance, inferInstance, quotientImp θ, quotientOne θ, quotientImp φ, quotientOne φ,
      e, @Equiv.nontrivial _ _ (CommMeetDirectoid.InducedPoset.equiv θ.Quotient)
        (nontrivial_quotient_of_ne_top hθ_ne),
      @Equiv.nontrivial _ _ (CommMeetDirectoid.InducedPoset.equiv φ.Quotient)
        (nontrivial_quotient_of_ne_top hφ_ne),
      hq₁, hq₂, himp, hone⟩

end RelPcAssignedAlg

/-! ### 3. `SectPcAssignedAlg`: Unital-Free Quotients and Factor Decomposition -/

namespace SectPcAssignedAlg
section QuotientOps
variable {P : Type*} {sup inf sectImp : P → P → P}

/-- Sectional pseudocomplementation induced on `LambdaLattice.InducedPoset θ.Quotient`. -/
@[expose] def quotientSectImp (θ : sectPcAlgLang.Congruence (SectPcAssignedAlg P sup inf sectImp))
    (a b : LambdaLattice.InducedPoset θ.Quotient) : LambdaLattice.InducedPoset θ.Quotient :=
  ⟨Structure.funMap (L := sectPcAlgLang) .sectImpOp ![a.toDirectoid, b.toDirectoid]⟩

/-- Definitional unfolding of `SectPcAssignedAlg.quotientSectImp`. -/
theorem quotientSectImp_def
    (θ : sectPcAlgLang.Congruence (SectPcAssignedAlg P sup inf sectImp))
    (a b : LambdaLattice.InducedPoset θ.Quotient) : quotientSectImp θ a b =
      ⟨Structure.funMap (L := sectPcAlgLang) .sectImpOp ![a.toDirectoid, b.toDirectoid]⟩ := rfl

@[simp, grind =] theorem quotientSectImp_quotMk
    (θ : sectPcAlgLang.Congruence (SectPcAssignedAlg P sup inf sectImp)) (x y : P) :
    quotientSectImp θ ⟨θ.toQuotient ⟨x⟩⟩ ⟨θ.toQuotient ⟨y⟩⟩ = ⟨θ.toQuotient ⟨sectImp x y⟩⟩ :=
  LambdaLattice.InducedPoset.ext (funMap_bin_toQuotient θ SectPcAlgFunc.sectImpOp ⟨x⟩ ⟨y⟩)

end QuotientOps

section FactorDecomposition
variable {P : Type*} [PartialOrder P] {sup inf sectImp : P → P → P}

/-- Every congruence quotient `θ.Quotient` of `SectPcAssignedAlg P sup inf sectImp` inherits a
canonical `LambdaLattice` structure from `hL : IsAssignedLambdaLattice sup inf`. -/
@[expose, instance_reducible]
def quotientLambdaLattice (hL : IsAssignedLambdaLattice sup inf)
    (θ : sectPcAlgLang.Congruence (SectPcAssignedAlg P sup inf sectImp)) :
    LambdaLattice θ.Quotient :=
  let hL' := isAssignedLambdaLattice_iff.mp hL
  let instL : LambdaLattice P := hL.toLambdaLattice
  { max q₁ q₂ := Structure.funMap (L := sectPcAlgLang) .supOp ![q₁, q₂]
    min q₁ q₂ := Structure.funMap (L := sectPcAlgLang) .infOp ![q₁, q₂]
    sup_comm q₁ q₂ := Congruence.induction_on q₁ fun x ↦ Congruence.induction_on q₂ fun y ↦ by
      simp only [funMap_bin_toQuotient]
      exact congrArg θ.toQuotient (SectPcAssignedAlg.ext (hL'.1.comm x.toCarrier y.toCarrier))
    inf_comm q₁ q₂ := Congruence.induction_on q₁ fun x ↦ Congruence.induction_on q₂ fun y ↦ by
      simp only [funMap_bin_toQuotient]
      exact congrArg θ.toQuotient (SectPcAssignedAlg.ext (hL'.2.comm x.toCarrier y.toCarrier))
    sup_absorb_right q₁ q₂ q₃ := Congruence.induction_on q₁ fun x ↦
      Congruence.induction_on q₂ fun y ↦ Congruence.induction_on q₃ fun z ↦ by
        simp only [funMap_bin_toQuotient]
        exact congrArg θ.toQuotient
          (SectPcAssignedAlg.ext (hL'.1.absorb_right x.toCarrier y.toCarrier z.toCarrier))
    inf_absorb_right q₁ q₂ q₃ := Congruence.induction_on q₁ fun x ↦
      Congruence.induction_on q₂ fun y ↦ Congruence.induction_on q₃ fun z ↦ by
        simp only [funMap_bin_toQuotient]
        exact congrArg θ.toQuotient
          (SectPcAssignedAlg.ext (hL'.2.absorb_right x.toCarrier y.toCarrier z.toCarrier))
    inf_sup_self q₁ q₂ := Congruence.induction_on q₁ fun x ↦ Congruence.induction_on q₂ fun y ↦ by
      simp only [funMap_bin_toQuotient]
      exact congrArg θ.toQuotient
        (SectPcAssignedAlg.ext (@LambdaLattice.inf_sup_self P instL x.toCarrier y.toCarrier))
    sup_inf_self q₁ q₂ := Congruence.induction_on q₁ fun x ↦ Congruence.induction_on q₂ fun y ↦ by
      simp only [funMap_bin_toQuotient]
      exact congrArg θ.toQuotient
        (SectPcAssignedAlg.ext (@LambdaLattice.sup_inf_self P instL x.toCarrier y.toCarrier)) }

/-- Explicit poset order isomorphism
`P ≃o LambdaLattice.InducedPoset θ.Quotient × LambdaLattice.InducedPoset φ.Quotient`
induced by `hpair.quotientProdEquiv` for a factor congruence pair `(θ, φ)`. -/
@[expose] noncomputable def factorPairOrderIso (hL : IsAssignedLambdaLattice sup inf)
    {θ φ : sectPcAlgLang.Congruence (SectPcAssignedAlg P sup inf sectImp)}
    (hpair : θ.IsFactorPair φ) :
    let _ := quotientLambdaLattice hL θ; let _ := quotientLambdaLattice hL φ
    P ≃o LambdaLattice.InducedPoset θ.Quotient × LambdaLattice.InducedPoset φ.Quotient :=
  let _ := quotientLambdaLattice hL θ; let _ := quotientLambdaLattice hL φ
  { toFun := fun x ↦ (⟨(hpair.quotientProdEquiv ⟨x⟩).1⟩, ⟨(hpair.quotientProdEquiv ⟨x⟩).2⟩)
    invFun := fun pq ↦ (hpair.quotientProdEquiv.symm (pq.1.toDirectoid, pq.2.toDirectoid)).toCarrier
    left_inv := fun x ↦ congrArg toCarrier (hpair.quotientProdEquiv.symm_apply_apply ⟨x⟩)
    right_inv := fun ⟨⟨q₁⟩, ⟨q₂⟩⟩ ↦ by
      have h := hpair.quotientProdEquiv.apply_symm_apply (q₁, q₂)
      exact Prod.ext (LambdaLattice.InducedPoset.ext (congrArg Prod.fst h))
        (LambdaLattice.InducedPoset.ext (congrArg Prod.snd h))
    map_rel_iff' := fun {x y} ↦ by
      change (Structure.funMap (L := sectPcAlgLang) .infOp
            ![θ.toQuotient ⟨x⟩, θ.toQuotient ⟨y⟩] = θ.toQuotient ⟨x⟩ ∧
          Structure.funMap (L := sectPcAlgLang) .infOp
            ![φ.toQuotient ⟨x⟩, φ.toQuotient ⟨y⟩] = φ.toQuotient ⟨x⟩) ↔ x ≤ y
      simp only [funMap_bin_toQuotient]
      change (θ.quotMk ⟨inf x y⟩ = θ.quotMk ⟨x⟩ ∧ φ.quotMk ⟨inf x y⟩ = φ.quotMk ⟨x⟩) ↔ x ≤ y
      rw [← Prod.mk.injEq, ← Congruence.IsFactorPair.quotientProdEquiv_apply hpair ⟨inf x y⟩,
        ← Congruence.IsFactorPair.quotientProdEquiv_apply hpair ⟨x⟩,
        hpair.quotientProdEquiv.injective.eq_iff, SectPcAssignedAlg.ext_iff,
        (isAssignedLambdaLattice_iff.mp hL).2.le_iff] }

theorem factorPairOrderIso_apply (hL : IsAssignedLambdaLattice sup inf)
    {θ φ : sectPcAlgLang.Congruence (SectPcAssignedAlg P sup inf sectImp)}
    (hpair : θ.IsFactorPair φ) (x : P) :
    let _ := quotientLambdaLattice hL θ; let _ := quotientLambdaLattice hL φ
    factorPairOrderIso hL hpair x = (⟨θ.quotMk ⟨x⟩⟩, ⟨φ.quotMk ⟨x⟩⟩) := rfl

theorem factorPairOrderIso_symm_apply (hL : IsAssignedLambdaLattice sup inf)
    {θ φ : sectPcAlgLang.Congruence (SectPcAssignedAlg P sup inf sectImp)}
    (hpair : θ.IsFactorPair φ)
    (pq : LambdaLattice.InducedPoset θ.Quotient × LambdaLattice.InducedPoset φ.Quotient) :
    let _ := quotientLambdaLattice hL θ; let _ := quotientLambdaLattice hL φ
    (factorPairOrderIso hL hpair).symm pq =
      (hpair.quotientProdEquiv.symm (pq.1.toDirectoid, pq.2.toDirectoid)).toCarrier := rfl

/-- `SectPcAssignedAlg.factorPairOrderIso` intertwines `sectImp` with
`(quotientSectImp θ, quotientSectImp φ)`. -/
theorem factorPairOrderIso_map_sectImp (hL : IsAssignedLambdaLattice sup inf)
    {θ φ : sectPcAlgLang.Congruence (SectPcAssignedAlg P sup inf sectImp)}
    (hpair : θ.IsFactorPair φ) (x y : P) :
    let _ := quotientLambdaLattice hL θ; let _ := quotientLambdaLattice hL φ
    factorPairOrderIso hL hpair (sectImp x y) =
      (quotientSectImp θ (factorPairOrderIso hL hpair x).1 (factorPairOrderIso hL hpair y).1,
       quotientSectImp φ (factorPairOrderIso hL hpair x).2 (factorPairOrderIso hL hpair y).2) :=
  Prod.ext (quotientSectImp_quotMk θ x y).symm (quotientSectImp_quotMk φ x y).symm

/-- For any factor congruence pair `(θ, φ)` on nonempty `SectPcAssignedAlg P sup inf sectImp`,
the induced poset on `θ.Quotient` inherits `IsSectPseudocomplementedPoset`. -/
theorem isSectPseudocomplementedPoset_quotient_of_isFactorPair [Nonempty P]
    (hP : IsSectPseudocomplementedPoset P sectImp) (hL : IsAssignedLambdaLattice sup inf)
    {θ φ : sectPcAlgLang.Congruence (SectPcAssignedAlg P sup inf sectImp)}
    (hpair : θ.IsFactorPair φ) :
    let _ := quotientLambdaLattice hL θ
    IsSectPseudocomplementedPoset (LambdaLattice.InducedPoset θ.Quotient) (quotientSectImp θ) :=
  let _ := quotientLambdaLattice hL θ; let _ := quotientLambdaLattice hL φ
  let _ : IsDirectedOrder P := (isAssignedLambdaLattice_iff.mp hL).1.isDirectedOrder
  let hne : Nonempty (LambdaLattice.InducedPoset φ.Quotient) :=
    ⟨⟨φ.quotMk ⟨Classical.arbitrary P⟩⟩⟩
  @isSectPseudocomplementedPoset_fst_of_orderIso P _ _ _ _ _ _ hne _ _ _ hP
    (factorPairOrderIso hL hpair) (factorPairOrderIso_map_sectImp hL hpair)

/-- Section 7 (direct direction, unital-free): factor congruences `(θ, φ)` on nonempty
`SectPcAssignedAlg P sup inf sectImp` yield a direct product poset decomposition of `P`. -/
theorem exists_poset_prod_decomp_of_factor_congruences [Nonempty P]
    (hP : IsSectPseudocomplementedPoset P sectImp) (hL : IsAssignedLambdaLattice sup inf)
    {θ φ : sectPcAlgLang.Congruence (SectPcAssignedAlg P sup inf sectImp)}
    (hsup : θ ⊔ φ = ⊤) (hinf_bot : θ ⊓ φ = ⊥) (hperm : θ.Permutes φ) :
    let _ := quotientLambdaLattice hL θ; let _ := quotientLambdaLattice hL φ
    IsSectPseudocomplementedPoset (LambdaLattice.InducedPoset θ.Quotient) (quotientSectImp θ) ∧
      IsSectPseudocomplementedPoset (LambdaLattice.InducedPoset φ.Quotient) (quotientSectImp φ) ∧
      ∃ e : P ≃o LambdaLattice.InducedPoset θ.Quotient × LambdaLattice.InducedPoset φ.Quotient,
        ∀ x y : P, e (sectImp x y) =
          (quotientSectImp θ (e x).1 (e y).1, quotientSectImp φ (e x).2 (e y).2) :=
  let _ := quotientLambdaLattice hL θ; let _ := quotientLambdaLattice hL φ
  let hpair : θ.IsFactorPair φ :=
    Congruence.isFactorPair_iff_inf_eq_bot_and_sup_eq_top_and_permutes.mpr ⟨hinf_bot, hsup, hperm⟩
  ⟨isSectPseudocomplementedPoset_quotient_of_isFactorPair hP hL hpair,
   isSectPseudocomplementedPoset_quotient_of_isFactorPair hP hL hpair.symm,
   factorPairOrderIso hL hpair, factorPairOrderIso_map_sectImp hL hpair⟩

end FactorDecomposition

/-- Section 7 (converse direction, unital-free): a product decomposition `P ≃ Q₁ × Q₂` compatible
with `(sup, inf, sectImp)` induces coordinate-kernel factor congruences `(θ, φ)` on
`SectPcAssignedAlg` satisfying `θ ⟨x⟩ ⟨y⟩ ↔ (e x).1 = (e y).1`,
`φ ⟨x⟩ ⟨y⟩ ↔ (e x).2 = (e y).2`, `θ ⊔ φ = ⊤`, `θ ⊓ φ = ⊥`, and `θ.Permutes φ`. -/
theorem factor_congruences_of_poset_prod_decomp {P Q₁ Q₂ : Type*}
    {sup inf sectImp : P → P → P} {sup₁ inf₁ sectImp₁ : Q₁ → Q₁ → Q₁}
    {sup₂ inf₂ sectImp₂ : Q₂ → Q₂ → Q₂} (e : P ≃ Q₁ × Q₂)
    (hsup_map : ∀ x y : P, e (sup x y) = (sup₁ (e x).1 (e y).1, sup₂ (e x).2 (e y).2))
    (hinf_map : ∀ x y : P, e (inf x y) = (inf₁ (e x).1 (e y).1, inf₂ (e x).2 (e y).2))
    (himp_map : ∀ x y : P,
      e (sectImp x y) = (sectImp₁ (e x).1 (e y).1, sectImp₂ (e x).2 (e y).2)) :
    ∃ θ φ : sectPcAlgLang.Congruence (SectPcAssignedAlg P sup inf sectImp),
      (∀ x y : P, θ ⟨x⟩ ⟨y⟩ ↔ (e x).1 = (e y).1) ∧
      (∀ x y : P, φ ⟨x⟩ ⟨y⟩ ↔ (e x).2 = (e y).2) ∧
      θ ⊔ φ = ⊤ ∧ θ ⊓ φ = ⊥ ∧ θ.Permutes φ := by
  let eAlg : SectPcAssignedAlg P sup inf sectImp ≃[sectPcAlgLang]
      SectPcAssignedAlg Q₁ sup₁ inf₁ sectImp₁ × SectPcAssignedAlg Q₂ sup₂ inf₂ sectImp₂ :=
    { toFun := fun x ↦ (⟨(e x.toCarrier).1⟩, ⟨(e x.toCarrier).2⟩)
      invFun := fun p ↦ ⟨e.symm (p.1.toCarrier, p.2.toCarrier)⟩
      left_inv := fun x ↦ SectPcAssignedAlg.ext (e.symm_apply_apply x.toCarrier)
      right_inv := fun p ↦ Prod.ext
        (SectPcAssignedAlg.ext (congrArg Prod.fst (e.apply_symm_apply _)))
        (SectPcAssignedAlg.ext (congrArg Prod.snd (e.apply_symm_apply _)))
      map_fun' := fun {n} f x ↦ match n, f with
        | 2, .supOp => Prod.ext
            (SectPcAssignedAlg.ext (congrArg Prod.fst (hsup_map (x 0).toCarrier (x 1).toCarrier)))
            (SectPcAssignedAlg.ext (congrArg Prod.snd (hsup_map (x 0).toCarrier (x 1).toCarrier)))
        | 2, .infOp => Prod.ext
            (SectPcAssignedAlg.ext (congrArg Prod.fst (hinf_map (x 0).toCarrier (x 1).toCarrier)))
            (SectPcAssignedAlg.ext (congrArg Prod.snd (hinf_map (x 0).toCarrier (x 1).toCarrier)))
        | 2, .sectImpOp => Prod.ext
            (SectPcAssignedAlg.ext (congrArg Prod.fst (himp_map (x 0).toCarrier (x 1).toCarrier)))
            (SectPcAssignedAlg.ext (congrArg Prod.snd (himp_map (x 0).toCarrier (x 1).toCarrier)))
      map_rel' := fun r _ ↦ Empty.elim r }
  have hpair := isFactorPair_ker_prod_of_equiv eAlg
  have hcond := Congruence.isFactorPair_iff_inf_eq_bot_and_sup_eq_top_and_permutes.mp hpair
  refine ⟨_, _, fun x y ↦ ?_, fun x y ↦ ?_, hcond.2.1, hcond.1, hcond.2.2⟩
  · simp only [Congruence.ker_rel, Hom.comp_apply, Hom.fst_apply, Equiv.coe_toHom]
    exact SectPcAssignedAlg.ext_iff
  · simp only [Congruence.ker_rel, Hom.comp_apply, Hom.snd_apply, Equiv.coe_toHom]
    exact SectPcAssignedAlg.ext_iff

/-- Section 7 equivalence for doubly directed sectionally pseudocomplemented posets (without
assuming a top element): `P` decomposes as a nontrivial direct product `P ≃o Q₁ × Q₂`
(`Nontrivial Q₁ ∧ Nontrivial Q₂`) of sectionally pseudocomplemented posets iff there exists an
assigned algebra `SectPcAssignedAlg P sup inf sectImp` admitting nontrivial factor congruences
`(θ, φ)` with `θ ≠ ⊤`, `φ ≠ ⊤`, `θ ⊔ φ = ⊤`, `θ ⊓ φ = ⊥`, and `θ.Permutes φ`. -/
theorem poset_prod_decomp_iff_exists_assigned_factor_congruences {P : Type u} [PartialOrder P]
    [Nonempty P] [IsDirectedOrder P] [IsCodirectedOrder P] {sectImp : P → P → P}
    (hP : IsSectPseudocomplementedPoset P sectImp) :
    (∃ (Q₁ Q₂ : Type u) (_ : PartialOrder Q₁) (_ : PartialOrder Q₂)
        (sectImp₁ : Q₁ → Q₁ → Q₁) (sectImp₂ : Q₂ → Q₂ → Q₂) (e : P ≃o Q₁ × Q₂),
        Nontrivial Q₁ ∧ Nontrivial Q₂ ∧
        IsSectPseudocomplementedPoset Q₁ sectImp₁ ∧
        IsSectPseudocomplementedPoset Q₂ sectImp₂ ∧
        ∀ x y : P, e (sectImp x y) = (sectImp₁ (e x).1 (e y).1, sectImp₂ (e x).2 (e y).2)) ↔
      ∃ sup inf : P → P → P, IsAssignedLambdaLattice sup inf ∧
        ∃ θ φ : sectPcAlgLang.Congruence (SectPcAssignedAlg P sup inf sectImp),
          θ ≠ ⊤ ∧ φ ≠ ⊤ ∧ θ ⊔ φ = ⊤ ∧ θ ⊓ φ = ⊥ ∧ θ.Permutes φ := by
  constructor
  · rintro ⟨Q₁, Q₂, _, _, sectImp₁, sectImp₂, e, hnt₁, hnt₂, _, _, himp⟩
    let _ : Nonempty Q₁ := hnt₁.to_nonempty
    let _ : Nonempty Q₂ := hnt₂.to_nonempty
    let _ : IsDirectedOrder Q₁ := isDirectedOrder_fst_of_orderIso e
    let _ : IsCodirectedOrder Q₁ := isCodirectedOrder_fst_of_orderIso e
    let _ : IsDirectedOrder Q₂ :=
      isDirectedOrder_fst_of_orderIso (e.trans (OrderIso.prodComm (α := Q₁) (β := Q₂)))
    let _ : IsCodirectedOrder Q₂ :=
      isCodirectedOrder_fst_of_orderIso (e.trans (OrderIso.prodComm (α := Q₁) (β := Q₂)))
    obtain ⟨sup₁, inf₁, hL₁⟩ := exists_isAssignedLambdaLattice Q₁
    obtain ⟨sup₂, inf₂, hL₂⟩ := exists_isAssignedLambdaLattice Q₂
    let hL₁' := isAssignedLambdaLattice_iff.mp hL₁
    let hL₂' := isAssignedLambdaLattice_iff.mp hL₂
    let sup : P → P → P := fun x y ↦ e.symm (sup₁ (e x).1 (e y).1, sup₂ (e x).2 (e y).2)
    let inf : P → P → P := fun x y ↦ e.symm (inf₁ (e x).1 (e y).1, inf₂ (e x).2 (e y).2)
    obtain ⟨θ, φ, hθ_ker, hφ_ker, hsup, hinf_bot, hperm⟩ :=
      factor_congruences_of_poset_prod_decomp e.toEquiv
        (fun x y ↦ e.apply_symm_apply _) (fun x y ↦ e.apply_symm_apply _) himp
    refine ⟨sup, inf, isAssignedLambdaLattice_iff.mpr
      ⟨isAssignedJoinDirectoid_pullback_of_orderIso e hL₁'.1 hL₂'.1,
       isAssignedMeetDirectoid_pullback_of_orderIso e hL₁'.2 hL₂'.2⟩,
      θ, φ, ne_top_of_ker_fst SectPcAssignedAlg.ofCarrier e.toEquiv hnt₁ inferInstance hθ_ker,
      ne_top_of_ker_snd SectPcAssignedAlg.ofCarrier e.toEquiv inferInstance hnt₂ hφ_ker,
      hsup, hinf_bot, hperm⟩
  · rintro ⟨sup, inf, hL, θ, φ, hθ_ne, hφ_ne, hsup, hinf_bot, hperm⟩
    let _ := quotientLambdaLattice hL θ
    let _ := quotientLambdaLattice hL φ
    obtain ⟨hq₁, hq₂, e, himp⟩ :=
      exists_poset_prod_decomp_of_factor_congruences hP hL hsup hinf_bot hperm
    exact ⟨LambdaLattice.InducedPoset θ.Quotient, LambdaLattice.InducedPoset φ.Quotient,
      inferInstance, inferInstance, quotientSectImp θ, quotientSectImp φ, e,
      @Equiv.nontrivial _ _ (LambdaLattice.InducedPoset.equiv θ.Quotient)
        (nontrivial_quotient_of_ne_top hθ_ne),
      @Equiv.nontrivial _ _ (LambdaLattice.InducedPoset.equiv φ.Quotient)
        (nontrivial_quotient_of_ne_top hφ_ne), hq₁, hq₂, himp⟩

end SectPcAssignedAlg

/-! ### 4. `SectPcTopAssignedAlg`: Unital & Strongly SPC Factor Decompositions -/

namespace SectPcTopAssignedAlg
section QuotientOps
variable {P : Type*} {sup inf sectImp : P → P → P} {one : P}

/-- Sectional pseudocomplementation induced on `LambdaLattice.InducedPoset θ.Quotient`. -/
@[expose] def quotientSectImp
    (θ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one))
    (a b : LambdaLattice.InducedPoset θ.Quotient) : LambdaLattice.InducedPoset θ.Quotient :=
  ⟨Structure.funMap (L := sectPcTopAlgLang) .sectImpOp ![a.toDirectoid, b.toDirectoid]⟩

/-- Definitional unfolding of `SectPcTopAssignedAlg.quotientSectImp`. -/
theorem quotientSectImp_def
    (θ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one))
    (a b : LambdaLattice.InducedPoset θ.Quotient) : quotientSectImp θ a b =
      ⟨Structure.funMap (L := sectPcTopAlgLang) .sectImpOp ![a.toDirectoid, b.toDirectoid]⟩ := rfl

@[simp, grind =] theorem quotientSectImp_quotMk
    (θ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one)) (x y : P) :
    quotientSectImp θ ⟨θ.toQuotient ⟨x⟩⟩ ⟨θ.toQuotient ⟨y⟩⟩ = ⟨θ.toQuotient ⟨sectImp x y⟩⟩ :=
  LambdaLattice.InducedPoset.ext (funMap_bin_toQuotient θ SectPcTopAlgFunc.sectImpOp ⟨x⟩ ⟨y⟩)

/-- Top element induced on `LambdaLattice.InducedPoset θ.Quotient`. -/
@[expose] def quotientOne
    (θ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one)) :
    LambdaLattice.InducedPoset θ.Quotient :=
  ⟨Structure.funMap (L := sectPcTopAlgLang) .oneOp ![]⟩

/-- Definitional unfolding of `SectPcTopAssignedAlg.quotientOne`. -/
theorem quotientOne_def
    (θ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one)) :
    quotientOne θ = ⟨Structure.funMap (L := sectPcTopAlgLang) .oneOp ![]⟩ := rfl

@[simp, grind =] theorem quotientOne_eq_quotMk
    (θ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one)) :
    quotientOne θ = ⟨θ.toQuotient ⟨one⟩⟩ :=
  LambdaLattice.InducedPoset.ext (funMap_zero_toQuotient θ SectPcTopAlgFunc.oneOp)

end QuotientOps

section FactorDecomposition
variable {P : Type*} [PartialOrder P] {sup inf sectImp : P → P → P} {one : P}

/-- Every congruence quotient `θ.Quotient` of `SectPcTopAssignedAlg P sup inf sectImp one`
inherits a canonical `LambdaLattice` structure from `hL : IsAssignedLambdaLattice sup inf`. -/
@[expose, instance_reducible]
def quotientLambdaLattice (hL : IsAssignedLambdaLattice sup inf)
    (θ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one)) :
    LambdaLattice θ.Quotient :=
  let hL' := isAssignedLambdaLattice_iff.mp hL
  let instL : LambdaLattice P := hL.toLambdaLattice
  { max q₁ q₂ := Structure.funMap (L := sectPcTopAlgLang) .supOp ![q₁, q₂]
    min q₁ q₂ := Structure.funMap (L := sectPcTopAlgLang) .infOp ![q₁, q₂]
    sup_comm q₁ q₂ := Congruence.induction_on q₁ fun x ↦ Congruence.induction_on q₂ fun y ↦ by
      simp only [funMap_bin_toQuotient]
      exact congrArg θ.toQuotient (SectPcTopAssignedAlg.ext (hL'.1.comm x.toCarrier y.toCarrier))
    inf_comm q₁ q₂ := Congruence.induction_on q₁ fun x ↦ Congruence.induction_on q₂ fun y ↦ by
      simp only [funMap_bin_toQuotient]
      exact congrArg θ.toQuotient (SectPcTopAssignedAlg.ext (hL'.2.comm x.toCarrier y.toCarrier))
    sup_absorb_right q₁ q₂ q₃ := Congruence.induction_on q₁ fun x ↦
      Congruence.induction_on q₂ fun y ↦ Congruence.induction_on q₃ fun z ↦ by
        simp only [funMap_bin_toQuotient]
        exact congrArg θ.toQuotient
          (SectPcTopAssignedAlg.ext (hL'.1.absorb_right x.toCarrier y.toCarrier z.toCarrier))
    inf_absorb_right q₁ q₂ q₃ := Congruence.induction_on q₁ fun x ↦
      Congruence.induction_on q₂ fun y ↦ Congruence.induction_on q₃ fun z ↦ by
        simp only [funMap_bin_toQuotient]
        exact congrArg θ.toQuotient
          (SectPcTopAssignedAlg.ext (hL'.2.absorb_right x.toCarrier y.toCarrier z.toCarrier))
    inf_sup_self q₁ q₂ := Congruence.induction_on q₁ fun x ↦ Congruence.induction_on q₂ fun y ↦ by
      simp only [funMap_bin_toQuotient]
      exact congrArg θ.toQuotient
        (SectPcTopAssignedAlg.ext (@LambdaLattice.inf_sup_self P instL x.toCarrier y.toCarrier))
    sup_inf_self q₁ q₂ := Congruence.induction_on q₁ fun x ↦ Congruence.induction_on q₂ fun y ↦ by
      simp only [funMap_bin_toQuotient]
      exact congrArg θ.toQuotient
        (SectPcTopAssignedAlg.ext (@LambdaLattice.sup_inf_self P instL x.toCarrier y.toCarrier)) }

/-- Explicit poset order isomorphism
`P ≃o LambdaLattice.InducedPoset θ.Quotient × LambdaLattice.InducedPoset φ.Quotient`
induced by `hpair.quotientProdEquiv` for a factor congruence pair `(θ, φ)`. -/
@[expose] noncomputable def factorPairOrderIso (hL : IsAssignedLambdaLattice sup inf)
    {θ φ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one)}
    (hpair : θ.IsFactorPair φ) :
    let _ := quotientLambdaLattice hL θ; let _ := quotientLambdaLattice hL φ
    P ≃o LambdaLattice.InducedPoset θ.Quotient × LambdaLattice.InducedPoset φ.Quotient :=
  let _ := quotientLambdaLattice hL θ; let _ := quotientLambdaLattice hL φ
  { toFun := fun x ↦ (⟨(hpair.quotientProdEquiv ⟨x⟩).1⟩, ⟨(hpair.quotientProdEquiv ⟨x⟩).2⟩)
    invFun := fun pq ↦ (hpair.quotientProdEquiv.symm (pq.1.toDirectoid, pq.2.toDirectoid)).toCarrier
    left_inv := fun x ↦ congrArg toCarrier (hpair.quotientProdEquiv.symm_apply_apply ⟨x⟩)
    right_inv := fun ⟨⟨q₁⟩, ⟨q₂⟩⟩ ↦ by
      have h := hpair.quotientProdEquiv.apply_symm_apply (q₁, q₂)
      exact Prod.ext (LambdaLattice.InducedPoset.ext (congrArg Prod.fst h))
        (LambdaLattice.InducedPoset.ext (congrArg Prod.snd h))
    map_rel_iff' := fun {x y} ↦ by
      change (Structure.funMap (L := sectPcTopAlgLang) .infOp
            ![θ.toQuotient ⟨x⟩, θ.toQuotient ⟨y⟩] = θ.toQuotient ⟨x⟩ ∧
          Structure.funMap (L := sectPcTopAlgLang) .infOp
            ![φ.toQuotient ⟨x⟩, φ.toQuotient ⟨y⟩] = φ.toQuotient ⟨x⟩) ↔ x ≤ y
      simp only [funMap_bin_toQuotient]
      change (θ.quotMk ⟨inf x y⟩ = θ.quotMk ⟨x⟩ ∧ φ.quotMk ⟨inf x y⟩ = φ.quotMk ⟨x⟩) ↔ x ≤ y
      rw [← Prod.mk.injEq, ← Congruence.IsFactorPair.quotientProdEquiv_apply hpair ⟨inf x y⟩,
        ← Congruence.IsFactorPair.quotientProdEquiv_apply hpair ⟨x⟩,
        hpair.quotientProdEquiv.injective.eq_iff, SectPcTopAssignedAlg.ext_iff,
        (isAssignedLambdaLattice_iff.mp hL).2.le_iff] }

theorem factorPairOrderIso_apply (hL : IsAssignedLambdaLattice sup inf)
    {θ φ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one)}
    (hpair : θ.IsFactorPair φ) (x : P) :
    let _ := quotientLambdaLattice hL θ; let _ := quotientLambdaLattice hL φ
    factorPairOrderIso hL hpair x = (⟨θ.quotMk ⟨x⟩⟩, ⟨φ.quotMk ⟨x⟩⟩) := rfl

theorem factorPairOrderIso_symm_apply (hL : IsAssignedLambdaLattice sup inf)
    {θ φ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one)}
    (hpair : θ.IsFactorPair φ)
    (pq : LambdaLattice.InducedPoset θ.Quotient × LambdaLattice.InducedPoset φ.Quotient) :
    let _ := quotientLambdaLattice hL θ; let _ := quotientLambdaLattice hL φ
    (factorPairOrderIso hL hpair).symm pq =
      (hpair.quotientProdEquiv.symm (pq.1.toDirectoid, pq.2.toDirectoid)).toCarrier := rfl

/-- `SectPcTopAssignedAlg.factorPairOrderIso` intertwines `sectImp` with
`(quotientSectImp θ, quotientSectImp φ)`. -/
theorem factorPairOrderIso_map_sectImp (hL : IsAssignedLambdaLattice sup inf)
    {θ φ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one)}
    (hpair : θ.IsFactorPair φ) (x y : P) :
    let _ := quotientLambdaLattice hL θ; let _ := quotientLambdaLattice hL φ
    factorPairOrderIso hL hpair (sectImp x y) =
      (quotientSectImp θ (factorPairOrderIso hL hpair x).1 (factorPairOrderIso hL hpair y).1,
       quotientSectImp φ (factorPairOrderIso hL hpair x).2 (factorPairOrderIso hL hpair y).2) :=
  Prod.ext (quotientSectImp_quotMk θ x y).symm (quotientSectImp_quotMk φ x y).symm

/-- `SectPcTopAssignedAlg.factorPairOrderIso` sends `one` to `(quotientOne θ, quotientOne φ)`. -/
theorem factorPairOrderIso_map_one (hL : IsAssignedLambdaLattice sup inf)
    {θ φ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one)}
    (hpair : θ.IsFactorPair φ) :
    let _ := quotientLambdaLattice hL θ; let _ := quotientLambdaLattice hL φ
    factorPairOrderIso hL hpair one = (quotientOne θ, quotientOne φ) :=
  Prod.ext (quotientOne_eq_quotMk θ).symm (quotientOne_eq_quotMk φ).symm

/-- For any factor congruence pair `(θ, φ)` on `SectPcTopAssignedAlg P sup inf sectImp one`,
the induced poset on `θ.Quotient` inherits `IsSectPseudocomplementedWithTop`. -/
theorem isSectPseudocomplementedWithTop_quotient_of_isFactorPair
    (hP : IsSectPseudocomplementedWithTop sectImp one) (hL : IsAssignedLambdaLattice sup inf)
    {θ φ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one)}
    (hpair : θ.IsFactorPair φ) :
    let _ := quotientLambdaLattice hL θ
    IsSectPseudocomplementedWithTop (quotientSectImp θ) (quotientOne θ) :=
  let _ := quotientLambdaLattice hL θ; let _ := quotientLambdaLattice hL φ
  isSectPseudocomplementedWithTop_fst_of_orderIso hP (factorPairOrderIso hL hpair)
    (factorPairOrderIso_map_sectImp hL hpair) (factorPairOrderIso_map_one hL hpair)

/-- Every congruence quotient `θ.Quotient` of an assigned strongly sectionally pseudocomplemented
algebra preserves `q₁ ≤ (q₁ ∘ q₂) ∘ q₂`. -/
theorem le_quotientSectImp_self (hP : IsStronglySectPseudocomplementedQuadruple sectImp one)
    (hL : IsAssignedLambdaLattice sup inf)
    (θ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one)) :
    let _ := quotientLambdaLattice hL θ
    ∀ q₁ q₂ : LambdaLattice.InducedPoset θ.Quotient,
      q₁ ≤ quotientSectImp θ (quotientSectImp θ q₁ q₂) q₂ :=
  let _ := quotientLambdaLattice hL θ
  fun ⟨q₁⟩ ⟨q₂⟩ ↦ Congruence.induction_on q₁ fun x ↦ Congruence.induction_on q₂ fun y ↦ by
    have hstrong := isStronglySectPseudocomplementedQuadruple_iff.mp hP
    change Structure.funMap (L := sectPcTopAlgLang) .infOp
        ![θ.toQuotient x,
          Structure.funMap (L := sectPcTopAlgLang) .sectImpOp
            ![Structure.funMap (L := sectPcTopAlgLang) .sectImpOp
                ![θ.toQuotient x, θ.toQuotient y],
              θ.toQuotient y] ] = θ.toQuotient x
    simp only [funMap_bin_toQuotient]
    exact congrArg θ.toQuotient (SectPcTopAssignedAlg.ext
      ((isAssignedLambdaLattice_iff.mp hL).2.eq_left_of_le (hstrong.2 x.toCarrier y.toCarrier)))

/-- For any factor congruence pair `(θ, φ)` on an assigned strongly sectionally pseudocomplemented
algebra `SectPcTopAssignedAlg P sup inf sectImp one`, `θ.Quotient` inherits
`IsStronglySectPseudocomplementedQuadruple`. -/
theorem isStronglySectPseudocomplementedQuadruple_quotient_of_isFactorPair
    (hP : IsStronglySectPseudocomplementedQuadruple sectImp one)
    (hL : IsAssignedLambdaLattice sup inf)
    {θ φ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one)}
    (hpair : θ.IsFactorPair φ) :
    let _ := quotientLambdaLattice hL θ
    IsStronglySectPseudocomplementedQuadruple (quotientSectImp θ) (quotientOne θ) :=
  let _ := quotientLambdaLattice hL θ
  let hstrong := isStronglySectPseudocomplementedQuadruple_iff.mp hP
  isStronglySectPseudocomplementedQuadruple_iff.mpr
    ⟨isSectPseudocomplementedWithTop_quotient_of_isFactorPair hstrong.1 hL hpair,
     le_quotientSectImp_self hP hL θ⟩

/-- Section 7 (direct direction, unital SPC): factor congruences `(θ, φ)` satisfying `θ ⊔ φ = ⊤`,
`θ ⊓ φ = ⊥`, and `θ.Permutes φ` yield a direct product decomposition of `P`. -/
theorem exists_poset_prod_decomp_of_factor_congruences
    (hP : IsSectPseudocomplementedWithTop sectImp one) (hL : IsAssignedLambdaLattice sup inf)
    {θ φ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one)}
    (hsup : θ ⊔ φ = ⊤) (hinf_bot : θ ⊓ φ = ⊥) (hperm : θ.Permutes φ) :
    let _ := quotientLambdaLattice hL θ; let _ := quotientLambdaLattice hL φ
    IsSectPseudocomplementedWithTop (quotientSectImp θ) (quotientOne θ) ∧
      IsSectPseudocomplementedWithTop (quotientSectImp φ) (quotientOne φ) ∧
      ∃ e : P ≃o LambdaLattice.InducedPoset θ.Quotient × LambdaLattice.InducedPoset φ.Quotient,
        (∀ x y : P, e (sectImp x y) =
          (quotientSectImp θ (e x).1 (e y).1, quotientSectImp φ (e x).2 (e y).2)) ∧
        e one = (quotientOne θ, quotientOne φ) :=
  let _ := quotientLambdaLattice hL θ; let _ := quotientLambdaLattice hL φ
  let hpair : θ.IsFactorPair φ :=
    Congruence.isFactorPair_iff_inf_eq_bot_and_sup_eq_top_and_permutes.mpr ⟨hinf_bot, hsup, hperm⟩
  ⟨isSectPseudocomplementedWithTop_quotient_of_isFactorPair hP hL hpair,
   isSectPseudocomplementedWithTop_quotient_of_isFactorPair hP hL hpair.symm,
   factorPairOrderIso hL hpair, factorPairOrderIso_map_sectImp hL hpair,
   factorPairOrderIso_map_one hL hpair⟩

/-- Section 7 (direct direction, strongly SPC): factor congruences `(θ, φ)` yield a direct product
decomposition into strongly sectionally pseudocomplemented posets. -/
theorem exists_strongly_poset_prod_decomp_of_factor_congruences
    (hP : IsStronglySectPseudocomplementedQuadruple sectImp one)
    (hL : IsAssignedLambdaLattice sup inf)
    {θ φ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one)}
    (hsup : θ ⊔ φ = ⊤) (hinf_bot : θ ⊓ φ = ⊥) (hperm : θ.Permutes φ) :
    let _ := quotientLambdaLattice hL θ; let _ := quotientLambdaLattice hL φ
    IsStronglySectPseudocomplementedQuadruple (quotientSectImp θ) (quotientOne θ) ∧
      IsStronglySectPseudocomplementedQuadruple (quotientSectImp φ) (quotientOne φ) ∧
      ∃ e : P ≃o LambdaLattice.InducedPoset θ.Quotient × LambdaLattice.InducedPoset φ.Quotient,
        (∀ x y : P, e (sectImp x y) =
          (quotientSectImp θ (e x).1 (e y).1, quotientSectImp φ (e x).2 (e y).2)) ∧
        e one = (quotientOne θ, quotientOne φ) :=
  let _ := quotientLambdaLattice hL θ; let _ := quotientLambdaLattice hL φ
  let hpair : θ.IsFactorPair φ :=
    Congruence.isFactorPair_iff_inf_eq_bot_and_sup_eq_top_and_permutes.mpr ⟨hinf_bot, hsup, hperm⟩
  ⟨isStronglySectPseudocomplementedQuadruple_quotient_of_isFactorPair hP hL hpair,
   isStronglySectPseudocomplementedQuadruple_quotient_of_isFactorPair hP hL hpair.symm,
   factorPairOrderIso hL hpair, factorPairOrderIso_map_sectImp hL hpair,
   factorPairOrderIso_map_one hL hpair⟩

end FactorDecomposition

/-- Section 7 (converse direction, unital/strongly SPC): an algebraic-compatible poset product
decomposition `P ≃ Q₁ × Q₂` induces coordinate-kernel factor congruences `(θ, φ)` on
`SectPcTopAssignedAlg` satisfying `θ ⟨x⟩ ⟨y⟩ ↔ (e x).1 = (e y).1`,
`φ ⟨x⟩ ⟨y⟩ ↔ (e x).2 = (e y).2`, `θ ⊔ φ = ⊤`, `θ ⊓ φ = ⊥`, and `θ.Permutes φ`. -/
theorem factor_congruences_of_poset_prod_decomp {P Q₁ Q₂ : Type*}
    {sup inf sectImp : P → P → P} {one : P}
    {sup₁ inf₁ sectImp₁ : Q₁ → Q₁ → Q₁} {one₁ : Q₁}
    {sup₂ inf₂ sectImp₂ : Q₂ → Q₂ → Q₂} {one₂ : Q₂} (e : P ≃ Q₁ × Q₂)
    (hsup_map : ∀ x y : P, e (sup x y) = (sup₁ (e x).1 (e y).1, sup₂ (e x).2 (e y).2))
    (hinf_map : ∀ x y : P, e (inf x y) = (inf₁ (e x).1 (e y).1, inf₂ (e x).2 (e y).2))
    (himp_map : ∀ x y : P,
      e (sectImp x y) = (sectImp₁ (e x).1 (e y).1, sectImp₂ (e x).2 (e y).2))
    (hone_map : e one = (one₁, one₂)) :
    ∃ θ φ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one),
      (∀ x y : P, θ ⟨x⟩ ⟨y⟩ ↔ (e x).1 = (e y).1) ∧
      (∀ x y : P, φ ⟨x⟩ ⟨y⟩ ↔ (e x).2 = (e y).2) ∧
      θ ⊔ φ = ⊤ ∧ θ ⊓ φ = ⊥ ∧ θ.Permutes φ := by
  let eAlg : SectPcTopAssignedAlg P sup inf sectImp one ≃[sectPcTopAlgLang]
      SectPcTopAssignedAlg Q₁ sup₁ inf₁ sectImp₁ one₁ ×
        SectPcTopAssignedAlg Q₂ sup₂ inf₂ sectImp₂ one₂ :=
    { toFun := fun x ↦ (⟨(e x.toCarrier).1⟩, ⟨(e x.toCarrier).2⟩)
      invFun := fun p ↦ ⟨e.symm (p.1.toCarrier, p.2.toCarrier)⟩
      left_inv := fun x ↦ SectPcTopAssignedAlg.ext (e.symm_apply_apply x.toCarrier)
      right_inv := fun p ↦ Prod.ext
        (SectPcTopAssignedAlg.ext (congrArg Prod.fst (e.apply_symm_apply _)))
        (SectPcTopAssignedAlg.ext (congrArg Prod.snd (e.apply_symm_apply _)))
      map_fun' := fun {n} f x ↦ match n, f with
        | 2, .supOp => Prod.ext
            (SectPcTopAssignedAlg.ext
              (congrArg Prod.fst (hsup_map (x 0).toCarrier (x 1).toCarrier)))
            (SectPcTopAssignedAlg.ext
              (congrArg Prod.snd (hsup_map (x 0).toCarrier (x 1).toCarrier)))
        | 2, .infOp => Prod.ext
            (SectPcTopAssignedAlg.ext
              (congrArg Prod.fst (hinf_map (x 0).toCarrier (x 1).toCarrier)))
            (SectPcTopAssignedAlg.ext
              (congrArg Prod.snd (hinf_map (x 0).toCarrier (x 1).toCarrier)))
        | 2, .sectImpOp => Prod.ext
            (SectPcTopAssignedAlg.ext
              (congrArg Prod.fst (himp_map (x 0).toCarrier (x 1).toCarrier)))
            (SectPcTopAssignedAlg.ext
              (congrArg Prod.snd (himp_map (x 0).toCarrier (x 1).toCarrier)))
        | 0, .oneOp => Prod.ext
            (SectPcTopAssignedAlg.ext (congrArg Prod.fst hone_map))
            (SectPcTopAssignedAlg.ext (congrArg Prod.snd hone_map))
      map_rel' := fun r _ ↦ Empty.elim r }
  have hpair := isFactorPair_ker_prod_of_equiv eAlg
  have hcond := Congruence.isFactorPair_iff_inf_eq_bot_and_sup_eq_top_and_permutes.mp hpair
  refine ⟨_, _, fun x y ↦ ?_, fun x y ↦ ?_, hcond.2.1, hcond.1, hcond.2.2⟩
  · simp only [Congruence.ker_rel, Hom.comp_apply, Hom.fst_apply, Equiv.coe_toHom]
    exact SectPcTopAssignedAlg.ext_iff
  · simp only [Congruence.ker_rel, Hom.comp_apply, Hom.snd_apply, Equiv.coe_toHom]
    exact SectPcTopAssignedAlg.ext_iff

/-- Section 7 equivalence for downward-directed sectionally pseudocomplemented posets with `1`: `P`
decomposes as a nontrivial direct product `P ≃o Q₁ × Q₂` (`Nontrivial Q₁ ∧ Nontrivial Q₂`) of
unital sectionally pseudocomplemented posets iff there exists an assigned algebra
`SectPcTopAssignedAlg P sup inf sectImp one` admitting nontrivial factor congruences `(θ, φ)` with
`θ ≠ ⊤`, `φ ≠ ⊤`, `θ ⊔ φ = ⊤`, `θ ⊓ φ = ⊥`, and `θ.Permutes φ`. -/
theorem poset_prod_decomp_iff_exists_assigned_factor_congruences {P : Type u} [PartialOrder P]
    [IsCodirectedOrder P] {sectImp : P → P → P} {one : P}
    (hP : IsSectPseudocomplementedWithTop sectImp one) :
    (∃ (Q₁ Q₂ : Type u) (_ : PartialOrder Q₁) (_ : PartialOrder Q₂)
        (sectImp₁ : Q₁ → Q₁ → Q₁) (one₁ : Q₁) (sectImp₂ : Q₂ → Q₂ → Q₂) (one₂ : Q₂)
        (e : P ≃o Q₁ × Q₂),
        Nontrivial Q₁ ∧ Nontrivial Q₂ ∧
        IsSectPseudocomplementedWithTop sectImp₁ one₁ ∧
        IsSectPseudocomplementedWithTop sectImp₂ one₂ ∧
        (∀ x y : P, e (sectImp x y) = (sectImp₁ (e x).1 (e y).1, sectImp₂ (e x).2 (e y).2)) ∧
        e one = (one₁, one₂)) ↔
      ∃ sup inf : P → P → P, IsAssignedLambdaLattice sup inf ∧
        ∃ θ φ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one),
          θ ≠ ⊤ ∧ φ ≠ ⊤ ∧ θ ⊔ φ = ⊤ ∧ θ ⊓ φ = ⊥ ∧ θ.Permutes φ := by
  let _ : IsDirectedOrder P :=
    isDirectedOrder_of_forall_le (isSectPseudocomplementedWithTop_iff.mp hP).2
  constructor
  · rintro ⟨Q₁, Q₂, _, _, sectImp₁, one₁, sectImp₂, one₂, e, hnt₁, hnt₂, _, _, himp, hone⟩
    let _ : Nonempty Q₁ := ⟨one₁⟩
    let _ : Nonempty Q₂ := ⟨one₂⟩
    let _ : IsDirectedOrder Q₁ := isDirectedOrder_fst_of_orderIso e
    let _ : IsCodirectedOrder Q₁ := isCodirectedOrder_fst_of_orderIso e
    let _ : IsDirectedOrder Q₂ :=
      isDirectedOrder_fst_of_orderIso (e.trans (OrderIso.prodComm (α := Q₁) (β := Q₂)))
    let _ : IsCodirectedOrder Q₂ :=
      isCodirectedOrder_fst_of_orderIso (e.trans (OrderIso.prodComm (α := Q₁) (β := Q₂)))
    obtain ⟨sup₁, inf₁, hL₁⟩ := exists_isAssignedLambdaLattice Q₁
    obtain ⟨sup₂, inf₂, hL₂⟩ := exists_isAssignedLambdaLattice Q₂
    let hL₁' := isAssignedLambdaLattice_iff.mp hL₁
    let hL₂' := isAssignedLambdaLattice_iff.mp hL₂
    let sup : P → P → P := fun x y ↦ e.symm (sup₁ (e x).1 (e y).1, sup₂ (e x).2 (e y).2)
    let inf : P → P → P := fun x y ↦ e.symm (inf₁ (e x).1 (e y).1, inf₂ (e x).2 (e y).2)
    obtain ⟨θ, φ, hθ_ker, hφ_ker, hsup, hinf_bot, hperm⟩ :=
      factor_congruences_of_poset_prod_decomp e.toEquiv
        (fun x y ↦ e.apply_symm_apply _) (fun x y ↦ e.apply_symm_apply _) himp hone
    refine ⟨sup, inf, isAssignedLambdaLattice_iff.mpr
      ⟨isAssignedJoinDirectoid_pullback_of_orderIso e hL₁'.1 hL₂'.1,
       isAssignedMeetDirectoid_pullback_of_orderIso e hL₁'.2 hL₂'.2⟩,
      θ, φ, ne_top_of_ker_fst SectPcTopAssignedAlg.ofCarrier e.toEquiv hnt₁ ⟨one₂⟩ hθ_ker,
      ne_top_of_ker_snd SectPcTopAssignedAlg.ofCarrier e.toEquiv ⟨one₁⟩ hnt₂ hφ_ker,
      hsup, hinf_bot, hperm⟩
  · rintro ⟨sup, inf, hL, θ, φ, hθ_ne, hφ_ne, hsup, hinf_bot, hperm⟩
    let _ := quotientLambdaLattice hL θ
    let _ := quotientLambdaLattice hL φ
    obtain ⟨hq₁, hq₂, e, himp, hone⟩ :=
      exists_poset_prod_decomp_of_factor_congruences hP hL hsup hinf_bot hperm
    exact ⟨LambdaLattice.InducedPoset θ.Quotient, LambdaLattice.InducedPoset φ.Quotient,
      inferInstance, inferInstance, quotientSectImp θ, quotientOne θ, quotientSectImp φ,
      quotientOne φ, e, @Equiv.nontrivial _ _ (LambdaLattice.InducedPoset.equiv θ.Quotient)
        (nontrivial_quotient_of_ne_top hθ_ne),
      @Equiv.nontrivial _ _ (LambdaLattice.InducedPoset.equiv φ.Quotient)
        (nontrivial_quotient_of_ne_top hφ_ne), hq₁, hq₂, himp, hone⟩

/-- Section 7 equivalence for downward-directed strongly sectionally pseudocomplemented posets:
`P` decomposes as a nontrivial direct product `P ≃o Q₁ × Q₂` (`Nontrivial Q₁ ∧ Nontrivial Q₂`) of
strongly sectionally pseudocomplemented posets iff there exists an assigned algebra
`SectPcTopAssignedAlg P sup inf sectImp one` admitting nontrivial factor congruences `(θ, φ)` with
`θ ≠ ⊤`, `φ ≠ ⊤`, `θ ⊔ φ = ⊤`, `θ ⊓ φ = ⊥`, and `θ.Permutes φ`. -/
theorem strongly_poset_prod_decomp_iff_exists_assigned_factor_congruences {P : Type u}
    [PartialOrder P] [IsCodirectedOrder P] {sectImp : P → P → P} {one : P}
    (hP : IsStronglySectPseudocomplementedQuadruple sectImp one) :
    (∃ (Q₁ Q₂ : Type u) (_ : PartialOrder Q₁) (_ : PartialOrder Q₂)
        (sectImp₁ : Q₁ → Q₁ → Q₁) (one₁ : Q₁) (sectImp₂ : Q₂ → Q₂ → Q₂) (one₂ : Q₂)
        (e : P ≃o Q₁ × Q₂),
        Nontrivial Q₁ ∧ Nontrivial Q₂ ∧
        IsStronglySectPseudocomplementedQuadruple sectImp₁ one₁ ∧
        IsStronglySectPseudocomplementedQuadruple sectImp₂ one₂ ∧
        (∀ x y : P, e (sectImp x y) = (sectImp₁ (e x).1 (e y).1, sectImp₂ (e x).2 (e y).2)) ∧
        e one = (one₁, one₂)) ↔
      ∃ sup inf : P → P → P, IsAssignedLambdaLattice sup inf ∧
        ∃ θ φ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P sup inf sectImp one),
          θ ≠ ⊤ ∧ φ ≠ ⊤ ∧ θ ⊔ φ = ⊤ ∧ θ ⊓ φ = ⊥ ∧ θ.Permutes φ := by
  have htop := (isStronglySectPseudocomplementedQuadruple_iff.mp hP).1
  let _ : IsDirectedOrder P :=
    isDirectedOrder_of_forall_le (isSectPseudocomplementedWithTop_iff.mp htop).2
  constructor
  · rintro ⟨Q₁, Q₂, _, _, sectImp₁, one₁, sectImp₂, one₂, e, hnt₁, hnt₂, h₁, h₂, himp, hone⟩
    exact (poset_prod_decomp_iff_exists_assigned_factor_congruences htop).mp
      ⟨Q₁, Q₂, _, _, sectImp₁, one₁, sectImp₂, one₂, e, hnt₁, hnt₂,
        (isStronglySectPseudocomplementedQuadruple_iff.mp h₁).1,
        (isStronglySectPseudocomplementedQuadruple_iff.mp h₂).1, himp, hone⟩
  · rintro ⟨sup, inf, hL, θ, φ, hθ_ne, hφ_ne, hsup, hinf_bot, hperm⟩
    let _ := quotientLambdaLattice hL θ
    let _ := quotientLambdaLattice hL φ
    obtain ⟨hq₁, hq₂, e, himp, hone⟩ :=
      exists_strongly_poset_prod_decomp_of_factor_congruences hP hL hsup hinf_bot hperm
    exact ⟨LambdaLattice.InducedPoset θ.Quotient, LambdaLattice.InducedPoset φ.Quotient,
      inferInstance, inferInstance, quotientSectImp θ, quotientOne θ, quotientSectImp φ,
      quotientOne φ, e, @Equiv.nontrivial _ _ (LambdaLattice.InducedPoset.equiv θ.Quotient)
        (nontrivial_quotient_of_ne_top hθ_ne),
      @Equiv.nontrivial _ _ (LambdaLattice.InducedPoset.equiv φ.Quotient)
        (nontrivial_quotient_of_ne_top hφ_ne), hq₁, hq₂, himp, hone⟩

end SectPcTopAssignedAlg

end Papers.arxiv_2103_12582
