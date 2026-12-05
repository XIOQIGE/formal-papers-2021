module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Hothem, "Extending higher Bruhat
   orders to non-longest words in $S_n$", arXiv:2105.15181, https://arxiv.org/abs/2105.15181.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_15181.ThirdBruhat
public import Papers.arxiv_2105_15181.HigherBruhatSets
public import Papers.arxiv_2105_15181.Section2RexGraph

/-!
# General Higher Bruhat Orders `B_i(J)` and Non-Longest Permutations (`arXiv:2105.15181v1`, §4.2)

Formalization of `DGH:thm:DGHBruhat` (`GenBruhat.tex:110-210, 443-459`) and non-longest permutation
higher Bruhat orders `B_i(w)` (`BruhatIntro.tex`, `BruhatConclusion.tex`). Standard Lean axioms.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2105_15181
open HigherBruhat

/-! ### Section 1: Definition of `B_i(J)` and `DGH:rmk:SecondBruhat` (`GenBruhat.tex:128-137`) -/
section GenBruhatDefSection
variable {α : Type*} [LinearOrder α]

private lemma orderIso_covBy_iff {β γ : Type*} [Preorder β] [Preorder γ] (e : β ≃o γ)
    {a b : β} : e a ⋖ e b ↔ a ⋖ b :=
  ⟨fun ⟨h, m⟩ ↦ ⟨e.lt_iff_lt.mp h, fun _ h1 h2 ↦ m (e.lt_iff_lt.mpr h1) (e.lt_iff_lt.mpr h2)⟩,
   fun ⟨h, m⟩ ↦ ⟨e.lt_iff_lt.mpr h, fun c h1 h2 ↦
     m (c := e.symm c) (e.lt_iff_lt.mp (by simpa using h1)) (e.lt_iff_lt.mp (by simpa using h2))⟩⟩
/-- Admissible `i`-orders on `M^i` placing `L^i` before `M^i \ L^i` (`GenBruhat.tex:130`). -/
@[expose] noncomputable def admOrdersLowerBeforeDiff (V : Finset α) (J : Finset (Finset α))
    (i : ℕ) : Set (AdmOrderOn V i (upperBruhatSet V J i)) :=
  { ρ | ∀ x ∈ lowerBruhatSet V J i, ∀ y ∈ upperBruhatSet V J i \ lowerBruhatSet V J i, ρ.lt x y }
section
variable {V : Finset α} {J : Finset (Finset α)} {i : ℕ}
theorem admOrdersLowerBeforeDiff_def (V : Finset α) (J : Finset (Finset α)) (i : ℕ) :
    admOrdersLowerBeforeDiff V J i = { ρ | ∀ x ∈ lowerBruhatSet V J i,
      ∀ y ∈ upperBruhatSet V J i \ lowerBruhatSet V J i, ρ.lt x y } := rfl
@[simp] theorem mem_admOrdersLowerBeforeDiff_iff {ρ : AdmOrderOn V i (upperBruhatSet V J i)} :
    ρ ∈ admOrdersLowerBeforeDiff V J i ↔ ∀ x ∈ lowerBruhatSet V J i,
      ∀ y ∈ upperBruhatSet V J i \ lowerBruhatSet V J i, ρ.lt x y := Iff.rfl
theorem mem_admOrdersLowerBeforeDiff_iff_isPrefixOf {ρ : AdmOrderOn V i (upperBruhatSet V J i)} :
    ρ ∈ admOrdersLowerBeforeDiff V J i ↔ ρ.toFinsetOrder.IsPrefixOf (lowerBruhatSet V J i) :=
  ⟨fun h _ _ hx hy hn ↦ h _ hx _ (Finset.mem_sdiff.mpr ⟨hy, hn⟩),
   fun hp _ hx _ hy ↦ hp hx (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2⟩
/-- The `i`-th higher Bruhat order `B_i(J)` (`GenBruhat.tex:128-133`). -/
@[expose] noncomputable def GenHigherBruhatOrder (V : Finset α) (J : Finset (Finset α)) (i : ℕ) :
    Type _ :=
  { r : SecondBruhatOrder V i (upperBruhatSet V J i) // r ∈ Quotient.mk
      (admOrderOnSetoid V i (upperBruhatSet V J i)) '' admOrdersLowerBeforeDiff V J i }
@[ext] theorem GenHigherBruhatOrder.ext {x y : GenHigherBruhatOrder V J i} (h : x.1 = y.1) :
    x = y := Subtype.ext h
noncomputable instance instPartialOrderGenHigherBruhatOrder (V : Finset α) (J : Finset (Finset α))
    (i : ℕ) [NeZero i] : PartialOrder (GenHigherBruhatOrder V J i) := Subtype.partialOrder _
@[simp] theorem le_genHigherBruhatOrder_iff [NeZero i] {x y : GenHigherBruhatOrder V J i} :
    x ≤ y ↔ x.1 ≤ y.1 := Iff.rfl
theorem lt_genHigherBruhatOrder_iff [NeZero i] {x y : GenHigherBruhatOrder V J i} :
    x < y ↔ x.1 < y.1 := Iff.rfl
/-- Inversion set of an element of `GenHigherBruhatOrder V J i`. -/
@[expose] noncomputable def genInvSetQ (x : GenHigherBruhatOrder V J i) : Finset (Finset α) :=
  invSetOnQ x.1
theorem genInvSetQ_def (x : GenHigherBruhatOrder V J i) : genInvSetQ x = invSetOnQ x.1 := rfl
end
/-- Saturated paths from `∅` to `M^i` placing `L^i` before `M^i \ L^i`. -/
@[expose] noncomputable def pathsLowerBeforeDiff (V : Finset α) (J : Finset (Finset α)) (i : ℕ)
    [NeZero (i - 1)] : Set (PathToSet V (i - 1) (upperBruhatSet V J i)) :=
  { γ | ∀ x ∈ lowerBruhatSet V J i, ∀ y ∈ upperBruhatSet V J i \ lowerBruhatSet V J i, γ.lt x y }
@[simp] theorem mem_pathsLowerBeforeDiff_iff {V : Finset α} {J : Finset (Finset α)} {i : ℕ}
    [NeZero (i - 1)] {γ : PathToSet V (i - 1) (upperBruhatSet V J i)} :
    γ ∈ pathsLowerBeforeDiff V J i ↔ ∀ x ∈ lowerBruhatSet V J i,
      ∀ y ∈ upperBruhatSet V J i \ lowerBruhatSet V J i, γ.lt x y := Iff.rfl
/-- Path-quotient companion `GenPathBruhatOrder V J i` (`GenBruhat.tex:132`). -/
@[expose] noncomputable def GenPathBruhatOrder (V : Finset α) (J : Finset (Finset α)) (i : ℕ)
    [NeZero (i - 1)] : Type _ :=
  { q : PathBruhatOrder V (i - 1) (upperBruhatSet V J i) //
    q ∈ Quotient.mk (pathElemEquivSetoid V (i - 1) (upperBruhatSet V J i)) ''
      pathsLowerBeforeDiff V J i }
section
variable {V : Finset α} {J : Finset (Finset α)} {i : ℕ} [NeZero (i - 1)]
@[ext] theorem GenPathBruhatOrder.ext {x y : GenPathBruhatOrder V J i} (h : x.1 = y.1) : x = y :=
  Subtype.ext h
noncomputable instance instPartialOrderGenPathBruhatOrder :
    PartialOrder (GenPathBruhatOrder V J i) := Subtype.partialOrder _
@[simp] theorem le_genPathBruhatOrder_iff {x y : GenPathBruhatOrder V J i} :
    x ≤ y ↔ x.1 ≤ y.1 := Iff.rfl
end
private noncomputable def secondBruhatOrderIsoCast {V : Finset α} {m₁ m₂ : ℕ} [NeZero m₁]
    [NeZero m₂] {S : Finset (Finset α)} (h : m₁ = m₂) :
    SecondBruhatOrder V m₁ S ≃o SecondBruhatOrder V m₂ S := by subst h; exact OrderIso.refl _
private lemma invSetOnQ_cast {V : Finset α} {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {S : Finset (Finset α)} (h : m₁ = m₂) (r : SecondBruhatOrder V m₁ S) :
    invSetOnQ (secondBruhatOrderIsoCast h r) = invSetOnQ r := by subst h; rfl
/-- Order isomorphism `GenHigherBruhatOrder V J i ≃o GenPathBruhatOrder V J i` for `2 ≤ i`. -/
noncomputable def genHigherBruhatOrderIsoPath {V : Finset α} {J : Finset (Finset α)}
    (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J) {i : ℕ} [NeZero i]
    [NeZero (i - 1)] (hi : 2 ≤ i) : GenHigherBruhatOrder V J i ≃o GenPathBruhatOrder V J i :=
  (fun {k : ℕ} [NeZero k] (hik : k + 1 = i) ↦ by
    subst hik; have hMs := upperBruhatSet_subset_powersetCard hJsub hi
    have hMr := upperBruhatSet_isRealizable hJ hi
    let iso := secondBruhatOrderIsoPathBruhatOrder V k _ hMs hMr
    let ea := admOrderOnEquivPathToSet V k _ hMs hMr
    exact show GenHigherBruhatOrder V J (k + 1) ≃o GenPathBruhatOrder V J (k + 1) from
      { toFun := fun x ↦ ⟨iso x.1, let ⟨ρ, hρ, h⟩ := x.2; ⟨ea ρ, fun u hu v hv ↦ by
          change (ea ρ).toFinsetOrder.lt u v
          rw [admOrderOnEquivPathToSet_toFinsetOrder]; exact hρ u hu v hv, h ▸ (pathBruhatOrder_inj
            ((pathInvSetQ_secondBruhatOrderIsoPathBruhatOrder hMs hMr _).trans
              ((invSetOnQ_mk ρ).trans ((pathInvSet_admOrderOnEquivPathToSet
                hMs hMr ρ).symm.trans (pathInvSetQ_mk (ea ρ)).symm)))).symm⟩⟩
        invFun := fun y ↦ ⟨iso.symm y.1, let ⟨γ, hγ, h⟩ := y.2; ⟨pathToSet_toAdmOrderOn γ, hγ,
          h ▸ (invSetOnQ_injective (by omega) hMs hMr
            ((invSetOnQ_secondBruhatOrderIsoPathBruhatOrder_symm hMs hMr _).trans
              ((pathInvSetQ_mk γ).trans ((invSetOn_pathToSet_toAdmOrderOn γ).symm.trans
                (invSetOnQ_mk _).symm)))).symm⟩⟩
        left_inv := fun x ↦ Subtype.ext (iso.symm_apply_apply x.1),
        right_inv := fun y ↦ Subtype.ext (iso.apply_symm_apply y.1),
        map_rel_iff' := iso.le_iff_le })
    (k := i - 1) (by omega)
/-- Remark `DGH:rmk:SecondBruhat`: when `L^i = ∅`,
`GenHigherBruhatOrder V J i ≃o SecondBruhatOrder V i (upperBruhatSet V J i)`. -/
noncomputable def genHigherBruhatOrderIsoSecondOfLowerEmpty {V : Finset α} {J : Finset (Finset α)}
    {i : ℕ} [NeZero i] (hEmpty : lowerBruhatSet V J i = ∅) :
    GenHigherBruhatOrder V J i ≃o SecondBruhatOrder V i (upperBruhatSet V J i) where
  toFun x := x.1
  invFun r := ⟨r, Quotient.inductionOn r fun ρ ↦
    ⟨ρ, fun _ hx ↦ absurd (hEmpty ▸ hx) (Finset.notMem_empty _), rfl⟩⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl
private noncomputable def secondBruhatOrderIsoOfEq {V : Finset α} {m : ℕ} [NeZero m]
    {A B : Finset (Finset α)} (h : A = B) : SecondBruhatOrder V m A ≃o SecondBruhatOrder V m B :=
  by subst h; exact OrderIso.refl _
/-- Remark `DGH:rmk:SecondBruhat`: `B_2(J) ≃o SecondBruhatOrder V 2 J`. -/
noncomputable def genHigherBruhatOrderTwoIsoSecond (V : Finset α) (J : Finset (Finset α)) :
    GenHigherBruhatOrder V J 2 ≃o SecondBruhatOrder V 2 J :=
  (genHigherBruhatOrderIsoSecondOfLowerEmpty (lowerBruhatSet_two V J)).trans
    (secondBruhatOrderIsoOfEq (upperBruhatSet_two V J))
/-- Remark `DGH:rmk:SecondBruhat`: `B_2(J) ≃o PathBruhatOrder V 1 J`. -/
noncomputable def genHigherBruhatOrderTwoIsoPath (V : Finset α) (J : Finset (Finset α))
    (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J) :
    GenHigherBruhatOrder V J 2 ≃o PathBruhatOrder V 1 J :=
  (genHigherBruhatOrderTwoIsoSecond V J).trans (secondBruhatOrderIsoPathBruhatOrder V 1 J hJsub hJ)
/-- Identification of `GenHigherBruhatOrder V J 3` with `ThirdBruhatOrder V 1 J`. -/
noncomputable def genHigherBruhatOrderThreeIsoThird (V : Finset α) (J : Finset (Finset α)) :
    GenHigherBruhatOrder V J 3 ≃o ThirdBruhatOrder V 1 J :=
  let iso := secondBruhatOrderIsoOfEq (V := V) (m := 3) (upperBruhatSet_three V J)
  have hf : ∀ {M} (hM : M = suffixPackets V 2 J ∪ fullPackets V 2 J)
      (r : SecondBruhatOrder V 3 M), r ∈ Quotient.mk (admOrderOnSetoid V 3 M) ''
        { ρ | ∀ x ∈ suffixPackets V 2 J, ∀ y ∈ M \ suffixPackets V 2 J, ρ.lt x y } ↔
          secondBruhatOrderIsoOfEq hM r ∈
            Quotient.mk (admOrderOnSetoid V 3 _) '' admOrdersSuffixBeforeFull V 1 J := by
    intro M hM r; subst hM; simp only [secondBruhatOrderIsoOfEq, OrderIso.refl_apply,
      admOrdersSuffixBeforeFull_def,
      Finset.union_sdiff_cancel_left (disjoint_full_suffix V 2 J).symm]
  { toFun := fun x ↦ ⟨iso x.1, (hf (upperBruhatSet_three V J) x.1).mp
      (by simpa only [admOrdersLowerBeforeDiff_def, lowerBruhatSet_three] using x.2)⟩
    invFun := fun y ↦ ⟨iso.symm y.1, by
      simpa only [admOrdersLowerBeforeDiff_def, lowerBruhatSet_three] using
        (hf (upperBruhatSet_three V J) _).mpr ((iso.apply_symm_apply y.1).symm ▸ y.2)⟩
    left_inv := fun x ↦ Subtype.ext (iso.symm_apply_apply x.1),
    right_inv := fun y ↦ Subtype.ext (iso.apply_symm_apply y.1), map_rel_iff' := iso.le_iff_le }
end GenBruhatDefSection

/-! ### Section 2: Ziegler Interval, `DGH:lem:unimin`, and `DGH:lem:unimax` (`GenBruhat.tex`) -/
section ZieglerAndExtrema
variable {α : Type*} [LinearOrder α] {V : Finset α} {J : Finset (Finset α)}
private lemma not_mem_invSetOn_of_admOrders_prefix {i : ℕ}
    {ρ : AdmOrderOn V i (upperBruhatSet V J i)} (hρ : ρ ∈ admOrdersLowerBeforeDiff V J i)
    {X : Finset α} (hMF : X ∈ fullPackets V i (upperBruhatSet V J i))
    (hLp : X ∈ prefixPackets V i (lowerBruhatSet V J i)) : X ∉ invSetOn ρ := fun hXinv ↦ by
  obtain ⟨u, hu⟩ := (mem_prefixPackets.mp hLp).2.1
  obtain ⟨v, hv⟩ := (mem_prefixPackets.mp hLp).2.2.1
  rw [Finset.mem_inter] at hu; rw [Finset.mem_sdiff] at hv
  exact ρ.lt_asymm (hρ u hu.2 v (Finset.mem_sdiff.mpr ⟨(mem_fullPackets.mp hMF).2 hv.1, hv.2⟩))
    ((mem_invSetOn_full_iff hMF).mp hXinv hu.1 hv.1 ((lexLt_trichotomous u v).elim id fun h ↦
      h.elim (fun e ↦ absurd (e ▸ hu.2) hv.2)
        (fun h ↦ absurd ((mem_prefixPackets.mp hLp).2.2.2 hv.1 hu.1 h hu.2) hv.2)))
/-- Inversion-set characterization of `B_i(J)` (`2 ≤ i`):
`r ∈ π(admOrdersLowerBeforeDiff V J i) ↔ invSetOnQ r ⊆ M^{i+1}`. -/
theorem mem_genHigherBruhatImage_iff (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J)
    {i : ℕ} (hi : 2 ≤ i) {r : SecondBruhatOrder V i (upperBruhatSet V J i)} :
    r ∈ Quotient.mk (admOrderOnSetoid V i (upperBruhatSet V J i)) ''
        admOrdersLowerBeforeDiff V J i ↔ invSetOnQ r ⊆ upperBruhatSet V J (i + 1) := by
  let L := lowerBruhatSet V J i; let M := upperBruhatSet V J i
  have hMs := upperBruhatSet_subset_powersetCard hJsub hi
  have hL := lowerBruhatSet_isRealizable hJ hi; have hM := upperBruhatSet_isRealizable hJ hi
  constructor
  · rintro ⟨ρ, hρ, rfl⟩ X hX; rw [invSetOnQ_mk] at hX; rw [upperBruhatSet_succ V J hi]
    rcases Finset.mem_union.mp (invSetOn_subset_union_full ρ hX) with h | hMF
    · exact Finset.mem_union_left _ h
    · have hp := fullPackets_upperBruhatSetFrom_eq_union (V := V) (k₀ := 2) (J := J) hi
        (lowerBruhatSet_def V J i ▸ hL)
      simp only [← lowerBruhatSet_def, ← upperBruhatSet_def] at hp
      exact (Finset.mem_union.mp (hp ▸ hMF)).elim (fun h ↦ absurd hX
        (not_mem_invSetOn_of_admOrders_prefix hρ hMF (Finset.mem_inter.mp h).2))
        (Finset.mem_union_right _)
  · intro hsub
    obtain ⟨σ, hσ⟩ := invSet_surj (by omega : 1 ≤ i) (invSetOnQ_subset r)
      (Quotient.inductionOn r fun ρ₀ ↦ invSetOnQ_mk ρ₀ ▸ invSetOn_isRealizable (by omega) hM ρ₀)
    have hsL : suffixPackets V i L ⊆ suffixPackets V i M := by
      simpa only [lowerBruhatSetFrom_succ V J hi, ← lowerBruhatSet_def, ← upperBruhatSet_def] using
        suffixPackets_lowerBruhatSetFrom_subset (V := V) (k₀ := 2) (J := J) hi
          (upperBruhatSet_def V J i ▸ hM)
    have hdLp : Disjoint (prefixPackets V i L) (invSet σ) := by
      have hd := disjoint_prefixPackets_lowerBruhatSetFrom_succ V J (k₀ := 2) hi
      simp only [← lowerBruhatSet_def, ← upperBruhatSet_def] at hd; exact hd.mono_right (hσ ▸ hsub)
    obtain ⟨σ', heq, hprefL, hprefM⟩ := exists_elemEquiv_two_prefixes (by omega : 1 ≤ i)
      (lowerBruhatSet_subset_upperBruhatSet V J i) hMs hL hM σ
      (hσ ▸ hsL.trans (suffixPackets_subset_invSetOnQ r)) (hσ ▸ suffixPackets_subset_invSetOnQ r)
      hdLp (hσ ▸ disjoint_prefixPackets_invSetOnQ r)
    refine ⟨admOrderRestrictPrefix σ' hMs hprefM, fun x hx y hy ↦
      (lt_admOrderRestrictPrefix_iff σ' hMs hprefM).mpr ⟨lowerBruhatSet_subset_upperBruhatSet V J i
        hx, (Finset.mem_sdiff.mp hy).1, hprefL hx (hMs (Finset.mem_sdiff.mp hy).1)
          (Finset.mem_sdiff.mp hy).2⟩, invSetOnQ_injective (by omega) hMs hM ?_⟩
    rw [invSetOnQ_mk, invSetOn_admOrderRestrictPrefix (by omega) σ' hMs hprefM,
      ← invSet_eq_of_elemEquiv heq, hσ]
    exact Finset.inter_eq_left.mpr (invSetOnQ_subset_union_full r)
theorem lowerBruhatSet_succ_subset_genInvSetQ {i : ℕ} (hi : 2 ≤ i)
    (x : GenHigherBruhatOrder V J i) : lowerBruhatSet V J (i + 1) ⊆ genInvSetQ x := by
  rw [lowerBruhatSet_succ V J hi]; exact suffixPackets_subset_invSetOnQ x.1
theorem genInvSetQ_subset_upperBruhatSet (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J)
    {i : ℕ} (hi : 2 ≤ i) (x : GenHigherBruhatOrder V J i) :
    genInvSetQ x ⊆ upperBruhatSet V J (i + 1) := (mem_genHigherBruhatImage_iff hJsub hJ hi).mp x.2
private lemma genInvSetQ_isRealizable (hJ : IsRealizable V 2 J) {i : ℕ} (hi : 2 ≤ i)
    (x : GenHigherBruhatOrder V J i) : IsRealizable V (i + 1) (genInvSetQ x) := by
  rcases x with ⟨r, _⟩; induction r using Quotient.inductionOn with | h ρ =>
    change IsRealizable V (i + 1) (invSetOnQ (Quotient.mk (admOrderOnSetoid V i _) ρ))
    rw [invSetOnQ_mk]; exact invSetOn_isRealizable (by omega) (upperBruhatSet_isRealizable hJ hi) ρ
/-- The Ziegler interval `[L^{i+1}, M^{i+1}]` inside `RealizableSet V (i + 1)`. -/
@[expose] def GenBruhatIntervalSet (V : Finset α) (J : Finset (Finset α)) (i : ℕ) : Type _ :=
  { K : RealizableSet V (i + 1) //
    lowerBruhatSet V J (i + 1) ⊆ K.1 ∧ K.1 ⊆ upperBruhatSet V J (i + 1) }
instance instPartialOrderGenBruhatIntervalSet (V : Finset α) (J : Finset (Finset α)) (i : ℕ) :
    PartialOrder (GenBruhatIntervalSet V J i) := Subtype.partialOrder _
@[simp] theorem le_genBruhatIntervalSet_iff {i : ℕ} {K₁ K₂ : GenBruhatIntervalSet V J i} :
    K₁ ≤ K₂ ↔ K₁.1 ≤ K₂.1 := Iff.rfl
private def realizableSetCast {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    RealizableSet V m₁ ≃o RealizableSet V m₂ := by subst h; exact OrderIso.refl _
private lemma realizableSetCast_coe {m₁ m₂ : ℕ} (h : m₁ = m₂) (U : RealizableSet V m₁) :
    (realizableSetCast h U).1 = U.1 := by subst h; rfl
private noncomputable def toPathIntervalSet {i : ℕ} (hi : 2 ≤ i)
    (K : GenBruhatIntervalSet V J i) : PathIntervalSet V (i - 1) (upperBruhatSet V J i) :=
  ⟨realizableSetCast (show i + 1 = (i - 1) + 2 by omega) K.1,
   by rw [realizableSetCast_coe, show (i - 1) + 1 = i by omega, ← lowerBruhatSet_succ V J hi]
      exact K.2.1,
   by rw [realizableSetCast_coe, show (i - 1) + 1 = i by omega]; exact K.2.2.trans (by
        simpa [lowerBruhatSet_def, upperBruhatSet_def] using
          upperBruhatSetFrom_succ_subset_union_full V J (k₀ := 2) hi)⟩
/-- Downward closedness of `B_i(J)` inside `SecondBruhatOrder V i M^i` (`2 ≤ i`). -/
theorem mem_genHigherBruhatImage_of_le (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J)
    {i : ℕ} [NeZero i] (hi : 2 ≤ i) {r₁ r₂ : SecondBruhatOrder V i (upperBruhatSet V J i)}
    (hle : r₁ ≤ r₂)
    (hr₂ : r₂ ∈ Quotient.mk (admOrderOnSetoid V i _) '' admOrdersLowerBeforeDiff V J i) :
    r₁ ∈ Quotient.mk (admOrderOnSetoid V i _) '' admOrdersLowerBeforeDiff V J i :=
  (mem_genHigherBruhatImage_iff hJsub hJ hi).mpr ((invSetOnQ_subset_of_le (by omega) hle).trans
    ((mem_genHigherBruhatImage_iff hJsub hJ hi).mp hr₂))
/-- Generalized Ziegler isomorphism (`GenBruhat.tex:153, 455`):
`GenHigherBruhatOrder V J i ≃o GenBruhatIntervalSet V J i` for `2 ≤ i`. -/
noncomputable def genBruhatZieglerOrderIso (hJsub : J ⊆ V.powersetCard 2)
    (hJ : IsRealizable V 2 J) {i : ℕ} [NeZero i] (hi : 2 ≤ i) :
    GenHigherBruhatOrder V J i ≃o GenBruhatIntervalSet V J i :=
  have hi1 : (i - 1) + 1 = i := by omega
  have : NeZero (i - 1) := ⟨by omega⟩
  have hMs : upperBruhatSet V J i ⊆ V.powersetCard ((i - 1) + 1) :=
    hi1.symm ▸ upperBruhatSet_subset_powersetCard hJsub hi
  have hMr : IsRealizable V ((i - 1) + 1) (upperBruhatSet V J i) :=
    hi1.symm ▸ upperBruhatSet_isRealizable hJ hi
  let eCast := secondBruhatOrderIsoCast (V := V) (S := upperBruhatSet V J i) hi1.symm
  let e := eCast.trans (secondBruhatZieglerOrderIso V (i - 1) (upperBruhatSet V J i) hMs hMr)
  have he_symm : ∀ U, invSetOnQ (e.symm U) = U.1.1 := fun U ↦ by
    change invSetOnQ (eCast.symm _) = U.1.1
    rw [← invSetOnQ_cast hi1.symm (eCast.symm _), eCast.apply_symm_apply]
    exact invSetOnQ_secondBruhatZieglerOrderIso_symm hMs hMr U
  let toFun : GenHigherBruhatOrder V J i → GenBruhatIntervalSet V J i := fun x ↦
    ⟨⟨genInvSetQ x, (genInvSetQ_subset_upperBruhatSet hJsub hJ hi x).trans
        (upperBruhatSet_subset_powersetCard hJsub (by omega)), genInvSetQ_isRealizable hJ hi x⟩,
      lowerBruhatSet_succ_subset_genInvSetQ hi x, genInvSetQ_subset_upperBruhatSet hJsub hJ hi x⟩
  { toFun := toFun
    invFun := fun K ↦ ⟨e.symm (toPathIntervalSet hi K), (mem_genHigherBruhatImage_iff hJsub hJ
      hi).mpr (by rw [he_symm]; exact (realizableSetCast_coe _ K.1).symm ▸ K.2.2)⟩
    left_inv := fun x ↦ Subtype.ext (invSetOnQ_injective (by omega)
      (upperBruhatSet_subset_powersetCard hJsub hi) (upperBruhatSet_isRealizable hJ hi)
      ((he_symm _).trans (realizableSetCast_coe _ _)))
    right_inv := fun K ↦ Subtype.ext (Subtype.ext
      ((he_symm (toPathIntervalSet hi K)).trans (realizableSetCast_coe _ K.1)))
    map_rel_iff' := fun {x y} ↦ by
      have hto : ∀ z, toPathIntervalSet hi (toFun z) = e z.1 := fun z ↦ Subtype.ext (Subtype.ext
        ((realizableSetCast_coe _ (toFun z).1).trans ((secondBruhatZieglerOrderIso_apply hMs hMr
          (eCast z.1)).trans (invSetOnQ_cast hi1.symm z.1)).symm))
      have hle := (realizableSetCast (V := V) (show i + 1 = (i - 1) + 2 by omega)).le_iff_le
        (x := (toFun x).1) (y := (toFun y).1)
      change toFun x ≤ toFun y ↔ x.1 ≤ y.1
      rw [le_genBruhatIntervalSet_iff, ← hle]
      change toPathIntervalSet hi (toFun x) ≤ toPathIntervalSet hi (toFun y) ↔ x.1 ≤ y.1
      rw [hto, hto, e.le_iff_le] }
@[simp] theorem genBruhatZieglerOrderIso_apply (hJsub : J ⊆ V.powersetCard 2)
    (hJ : IsRealizable V 2 J) {i : ℕ} [NeZero i] (hi : 2 ≤ i) (x : GenHigherBruhatOrder V J i) :
    (genBruhatZieglerOrderIso hJsub hJ hi x).1.1 = genInvSetQ x := by
  dsimp only [genBruhatZieglerOrderIso]; rfl
@[simp] theorem genInvSetQ_genBruhatZieglerOrderIso_symm (hJsub : J ⊆ V.powersetCard 2)
    (hJ : IsRealizable V 2 J) {i : ℕ} [NeZero i] (hi : 2 ≤ i) (K : GenBruhatIntervalSet V J i) :
    genInvSetQ ((genBruhatZieglerOrderIso hJsub hJ hi).symm K) = K.1.1 := by
  rw [← genBruhatZieglerOrderIso_apply hJsub hJ hi]
  exact congrArg (fun u : GenBruhatIntervalSet V J i ↦ u.1.1)
    ((genBruhatZieglerOrderIso hJsub hJ hi).apply_symm_apply K)
/-- Minimum endpoint `L^{i+1}` inside `GenBruhatIntervalSet V J i`. -/
noncomputable def lowerBruhatIntervalSet (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J)
    (i : ℕ) (hi : 2 ≤ i) : GenBruhatIntervalSet V J i :=
  ⟨⟨lowerBruhatSet V J (i + 1), lowerBruhatSet_subset_powersetCard hJsub (by omega),
    lowerBruhatSet_isRealizable hJ (by omega)⟩,
   Finset.Subset.rfl, lowerBruhatSet_subset_upperBruhatSet V J (i + 1)⟩
/-- Maximum endpoint `M^{i+1}` inside `GenBruhatIntervalSet V J i`. -/
noncomputable def upperBruhatIntervalSet (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J)
    (i : ℕ) (hi : 2 ≤ i) : GenBruhatIntervalSet V J i :=
  ⟨⟨upperBruhatSet V J (i + 1), upperBruhatSet_subset_powersetCard hJsub (by omega),
    upperBruhatSet_isRealizable hJ (by omega)⟩,
   lowerBruhatSet_subset_upperBruhatSet V J (i + 1), Finset.Subset.rfl⟩
/-- Unique minimal element `r_min` of `B_i(J)` (`DGH:lem:unimin`, `GenBruhat.tex:168-196`). -/
noncomputable def rMinGen (V : Finset α) (J : Finset (Finset α)) (hJsub : J ⊆ V.powersetCard 2)
    (hJ : IsRealizable V 2 J) {i : ℕ} [NeZero i] (hi : 2 ≤ i) : GenHigherBruhatOrder V J i :=
  (genBruhatZieglerOrderIso hJsub hJ hi).symm (lowerBruhatIntervalSet hJsub hJ i hi)
@[simp] theorem genInvSetQ_rMinGen (V : Finset α) (J : Finset (Finset α))
    (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J) {i : ℕ} [NeZero i] (hi : 2 ≤ i) :
    genInvSetQ (rMinGen V J hJsub hJ hi) = lowerBruhatSet V J (i + 1) :=
  genInvSetQ_genBruhatZieglerOrderIso_symm hJsub hJ hi _
/-- Lemma `DGH:lem:unimin`: `rMinGen` is the minimum of `B_i(J)` (`GenBruhat.tex:168-196`). -/
theorem rMinGen_le (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J) {i : ℕ} [NeZero i]
    (hi : 2 ≤ i) (x : GenHigherBruhatOrder V J i) : rMinGen V J hJsub hJ hi ≤ x := by
  have hi1 : (i - 1) + 1 = i := by omega
  have : NeZero (i - 1) := ⟨by omega⟩
  have hMs : upperBruhatSet V J i ⊆ V.powersetCard ((i - 1) + 1) :=
    hi1.symm ▸ upperBruhatSet_subset_powersetCard hJsub hi
  have hMr : IsRealizable V ((i - 1) + 1) (upperBruhatSet V J i) :=
    hi1.symm ▸ upperBruhatSet_isRealizable hJ hi
  let eC := secondBruhatOrderIsoCast (V := V) (S := upperBruhatSet V J i) hi1.symm
  have hr : (rMinGen V J hJsub hJ hi).1 = eC.symm (rMinOn V (i - 1) _ hMs hMr) :=
    invSetOnQ_injective (by omega) (upperBruhatSet_subset_powersetCard hJsub hi)
      (upperBruhatSet_isRealizable hJ hi) (by
        rw [← genInvSetQ_def, genInvSetQ_rMinGen, ← invSetOnQ_cast hi1.symm (eC.symm _),
          eC.apply_symm_apply, rMinOn_invSet, hi1, lowerBruhatSet_succ V J hi])
  change (rMinGen V J hJsub hJ hi).1 ≤ x.1; rw [hr, ← eC.le_iff_le, eC.apply_symm_apply]
  exact rMinOn_le hMs hMr (eC x.1)
theorem eq_rMinGen_of_forall_le (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J) {i : ℕ}
    [NeZero i] (hi : 2 ≤ i) {r : GenHigherBruhatOrder V J i}
    (h : ∀ x : GenHigherBruhatOrder V J i, r ≤ x) : r = rMinGen V J hJsub hJ hi :=
  le_antisymm (h _) (rMinGen_le hJsub hJ hi r)
/-- Single-step inclusion from any `K ∈ [L^{i+1}, M^{i+1}]` to `M^{i+1}` (`DGH:lem:unimax`,
`GenBruhat.tex:455`), via `DGH:lem:KsMsreal`. -/
theorem singleStepLE_upperBruhatSet_of_mem_interval (hJsub : J ⊆ V.powersetCard 2)
    (hJ : IsRealizable V 2 J) {i : ℕ} (hi : 2 ≤ i) (K : GenBruhatIntervalSet V J i) :
    K ≤ upperBruhatIntervalSet hJsub hJ i hi := by
  rw [le_genBruhatIntervalSet_iff, le_realizableSet_iff]; have hKM := K.2.2
  obtain ⟨ρ, hρ⟩ := invSet_surj (by omega : 1 ≤ i + 1)
    (Finset.union_subset suffixPackets_subset suffixPackets_subset)
    (suffix_union_upperBruhatSet_isRealizable hJ (Nat.le_succ_of_le hi) K.1.2.2 K.2.1 hKM)
  refine (singleStepLE_iff_suffixPackets_subset (by omega : 1 ≤ i + 1) K.1.2.1
    (upperBruhatSet_subset_powersetCard hJsub (by omega)) K.1.2.2
    (upperBruhatSet_isRealizable hJ (by omega)) hKM).mpr ⟨ρ, hρ.symm ▸ Finset.Subset.rfl, ?_⟩
  have hne : ∀ {X : Finset α} {S : Finset (Finset α)}, X ∈ prefixPackets V (i + 1) S → X.Nonempty :=
    fun hX ↦ Finset.card_pos.mp
      (by rw [(Finset.mem_powersetCard.mp (mem_prefixPackets.mp hX).1).2]; omega)
  rw [hρ]; exact Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨disjoint_prefix_suffix _ _ _, Finset.disjoint_left.mpr
        fun _ hBp hAs ↦ packet_erase_notMem_of_prefix hBp (hne hBp)
          (hKM (packet_erase_mem_of_suffix hAs (hne hBp)))⟩,
     Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun _ hAp hBs ↦
        packet_erase_notMem_of_suffix hBs (hne hAp)
          (hKM (packet_erase_mem_of_prefix hAp (hne hAp))), disjoint_prefix_suffix _ _ _⟩⟩
/-- Unique maximal element `r_max` of `B_i(J)` (`DGH:lem:unimax`, `GenBruhat.tex:443-456`). -/
noncomputable def rMaxGen (V : Finset α) (J : Finset (Finset α)) (hJsub : J ⊆ V.powersetCard 2)
    (hJ : IsRealizable V 2 J) {i : ℕ} [NeZero i] (hi : 2 ≤ i) : GenHigherBruhatOrder V J i :=
  (genBruhatZieglerOrderIso hJsub hJ hi).symm (upperBruhatIntervalSet hJsub hJ i hi)
@[simp] theorem genInvSetQ_rMaxGen (V : Finset α) (J : Finset (Finset α))
    (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J) {i : ℕ} [NeZero i] (hi : 2 ≤ i) :
    genInvSetQ (rMaxGen V J hJsub hJ hi) = upperBruhatSet V J (i + 1) :=
  genInvSetQ_genBruhatZieglerOrderIso_symm hJsub hJ hi _
/-- Lemma `DGH:lem:unimax`: `rMaxGen` is the maximum of `B_i(J)` (`GenBruhat.tex:443-456`). -/
theorem le_rMaxGen (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J) {i : ℕ} [NeZero i]
    (hi : 2 ≤ i) (x : GenHigherBruhatOrder V J i) : x ≤ rMaxGen V J hJsub hJ hi := by
  rw [← (genBruhatZieglerOrderIso hJsub hJ hi).le_iff_le]
  simpa [rMaxGen] using singleStepLE_upperBruhatSet_of_mem_interval hJsub hJ hi
    (genBruhatZieglerOrderIso hJsub hJ hi x)
theorem eq_rMaxGen_of_forall_ge (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J) {i : ℕ}
    [NeZero i] (hi : 2 ≤ i) {r : GenHigherBruhatOrder V J i}
    (h : ∀ x : GenHigherBruhatOrder V J i, x ≤ r) : r = rMaxGen V J hJsub hJ hi :=
  le_antisymm (le_rMaxGen hJsub hJ hi r) (h _)
end ZieglerAndExtrema

/-! ### Section 3: Rankedness, Maximal Chains, and Master Theorem (`DGH:thm:DGHBruhat`) -/
section RankednessAndMasterTheorem
variable {α : Type*} [LinearOrder α] {V : Finset α} {J : Finset (Finset α)}
/-- Covering in `GenBruhatIntervalSet V J i` coincides with `SingleStepCov` on underlying sets. -/
theorem covBy_genBruhatIntervalSet_iff {i : ℕ} {K₁ K₂ : GenBruhatIntervalSet V J i} :
    K₁ ⋖ K₂ ↔ SingleStepCov K₁.1 K₂.1 := by
  refine ⟨fun hcov ↦ ?_, fun hs ↦ ?_⟩
  · have hlt : K₁.1 < K₂.1 := lt_of_le_of_ne hcov.1.le fun h ↦ hcov.1.ne (Subtype.ext h)
    rcases Relation.ReflTransGen.cases_head hlt.le with h | ⟨W, hs, hr⟩
    · exact absurd h hlt.ne
    · let WK : GenBruhatIntervalSet V J i :=
        ⟨W, K₁.2.1.trans hs.1, (subset_of_singleStepLE hr).trans K₂.2.2⟩
      have hK1W : K₁ < WK := lt_of_le_of_ne (Relation.ReflTransGen.single hs) fun h ↦ by
        have := hs.2; rw [← congrArg (fun x : GenBruhatIntervalSet V J i ↦ x.1.1.card) h] at this
        omega
      exact (congrArg Subtype.val (by_contra fun hne ↦ hcov.2 hK1W (lt_of_le_of_ne hr hne) :
        WK = K₂)) ▸ hs
  · have hc := covBy_realizableSet_iff.mpr hs
    exact ⟨lt_of_le_of_ne hc.1.le fun h ↦ hc.1.ne (congrArg Subtype.val h), fun _ h1 h2 ↦ hc.2
      (lt_of_le_of_ne h1.le fun h ↦ h1.ne (Subtype.ext h))
      (lt_of_le_of_ne h2.le fun h ↦ h2.ne (Subtype.ext h))⟩
/-- Injectivity of `genInvSetQ` on `GenHigherBruhatOrder V J i` (`DGHBruhat:partfour`). -/
theorem genInvSetQ_injective (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J) {i : ℕ}
    (hi : 2 ≤ i) : Function.Injective (genInvSetQ (V := V) (J := J) (i := i)) := fun _ _ h ↦
  Subtype.ext (invSetOnQ_injective (by omega) (upperBruhatSet_subset_powersetCard hJsub hi)
    (upperBruhatSet_isRealizable hJ hi) h)
/-- Covering in `B_i(J)` (`2 ≤ i`) adds one packet from `M^{i+1} \ L^{i+1}` to `genInvSetQ`. -/
theorem covBy_genHigherBruhatOrder_invSet_iff (hJsub : J ⊆ V.powersetCard 2)
    (hJ : IsRealizable V 2 J) {i : ℕ} [NeZero i] (hi : 2 ≤ i)
    {x y : GenHigherBruhatOrder V J i} :
    x ⋖ y ↔ ∃ X ∈ upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1),
      X ∉ genInvSetQ x ∧ genInvSetQ y = insert X (genInvSetQ x) := by
  rw [← orderIso_covBy_iff (genBruhatZieglerOrderIso hJsub hJ hi),
    covBy_genBruhatIntervalSet_iff, singleStepCov_iff]; simp only [genBruhatZieglerOrderIso_apply]
  exact ⟨fun ⟨X, _, hnot, hins⟩ ↦ ⟨X, Finset.mem_sdiff.mpr ⟨genInvSetQ_subset_upperBruhatSet
      hJsub hJ hi y (hins ▸ Finset.mem_insert_self X _),
      fun hL ↦ hnot (lowerBruhatSet_succ_subset_genInvSetQ hi x hL)⟩, hnot, hins⟩,
    fun ⟨X, hXd, hnot, hins⟩ ↦ ⟨X, upperBruhatSet_subset_powersetCard hJsub (by omega)
      (Finset.mem_sdiff.mp hXd).1, hnot, hins⟩⟩
/-- Covering in `B_i(J)` (`2 ≤ i`) agrees with ambient covering in `SecondBruhatOrder`. -/
theorem covBy_genHigherBruhatOrder_iff (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J)
    {i : ℕ} [NeZero i] (hi : 2 ≤ i) {x y : GenHigherBruhatOrder V J i} : x ⋖ y ↔ x.1 ⋖ y.1 := by
  have : NeZero (i - 1) := ⟨by omega⟩
  refine ⟨fun hcov ↦ ?_, fun ⟨hlt, hm⟩ ↦ ⟨hlt, fun _ h1 h2 ↦ hm h1 h2⟩⟩
  obtain ⟨X, hXd, hnot, hins⟩ := (covBy_genHigherBruhatOrder_invSet_iff hJsub hJ hi).mp hcov
  have hcov2 : ∀ {k : ℕ} [NeZero k] (hik : k + 1 = i)
      {r₁ r₂ : SecondBruhatOrder V i (upperBruhatSet V J i)}, r₁ ⋖ r₂ ↔
        ∃ X ∈ fullPackets V i (upperBruhatSet V J i),
          X ∉ invSetOnQ r₁ ∧ invSetOnQ r₂ = insert X (invSetOnQ r₁) := fun hik ↦ by
    subst hik; exact covBy_secondBruhatOrder_iff (upperBruhatSet_subset_powersetCard hJsub hi)
      (upperBruhatSet_isRealizable hJ hi)
  rw [hcov2 (show (i - 1) + 1 = i by omega), upperBruhatSet_sdiff_lowerBruhatSet_succ V J hi] at *
  exact ⟨X, fullPackets_subset_of_subset Finset.sdiff_subset hXd, hnot, hins⟩
/-- `B_i(J)` is generated by its covering relation (`DGHBruhat:partone`). -/
theorem le_iff_reflTransGen_covBy (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J)
    {i : ℕ} [NeZero i] (hi : 2 ≤ i) {x y : GenHigherBruhatOrder V J i} :
    x ≤ y ↔ Relation.ReflTransGen (· ⋖ ·) x y := by
  refine ⟨fun hxy ↦ ?_, fun hrt ↦ hrt.rec le_rfl fun _ hc ih ↦ ih.trans hc.1.le⟩
  let e := genBruhatZieglerOrderIso hJsub hJ hi
  suffices key : ∀ {C : RealizableSet V (i + 1)}, SingleStepLE (e x).1 C → C.1 ⊆ (e y).1.1 →
      ∀ (hL : lowerBruhatSet V J (i + 1) ⊆ C.1) (hM : C.1 ⊆ upperBruhatSet V J (i + 1)),
        Relation.ReflTransGen (· ⋖ ·) x (e.symm ⟨C, hL, hM⟩) by
    have ky := key (e.le_iff_le.mpr hxy) Finset.Subset.rfl (e y).2.1 (e y).2.2
    rwa [show (⟨(e y).1, (e y).2.1, (e y).2.2⟩ : GenBruhatIntervalSet V J i) = e y from
      Subtype.ext rfl, e.symm_apply_apply] at ky
  intro C hXC; induction hXC with
  | refl => intro _ hL hM; rw [show (⟨(e x).1, hL, hM⟩ : GenBruhatIntervalSet V J i) = e x from
      Subtype.ext rfl, e.symm_apply_apply]
  | @tail B C _ hBC ih =>
    intro hCY _ _; have hBY : B.1 ⊆ (e y).1.1 := hBC.1.trans hCY
    exact (ih hBY ((e x).2.1.trans (subset_of_singleStepLE ‹_›)) (hBY.trans (e y).2.2)).trans
      (.single ((orderIso_covBy_iff e.symm).mpr (covBy_genBruhatIntervalSet_iff.mpr hBC)))
/-- Covering in `B_i(J)` increases `|(genInvSetQ ·)|` by `1`. -/
theorem card_genInvSetQ_of_covBy (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J) {i : ℕ}
    [NeZero i] (hi : 2 ≤ i) {x y : GenHigherBruhatOrder V J i} (h : x ⋖ y) :
    (genInvSetQ y).card = (genInvSetQ x).card + 1 := by
  obtain ⟨_, _, hnot, hins⟩ := (covBy_genHigherBruhatOrder_invSet_iff hJsub hJ hi).mp h
  rw [hins, Finset.card_insert_of_notMem hnot]
/-- Ranked poset structure of `B_i(J)` (`DGH:thm:DGHBruhat` part 1). -/
theorem genHigherBruhatOrder_ranked (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J)
    {i : ℕ} [NeZero i] (hi : 2 ≤ i) :
    (∀ x y : GenHigherBruhatOrder V J i, x ≤ y → (genInvSetQ x).card ≤ (genInvSetQ y).card) ∧
    (∀ x y : GenHigherBruhatOrder V J i, x < y → (genInvSetQ x).card < (genInvSetQ y).card) ∧
    (∀ x y : GenHigherBruhatOrder V J i, x ⋖ y → (genInvSetQ y).card = (genInvSetQ x).card + 1) ∧
    (∀ x y : GenHigherBruhatOrder V J i, x ≤ y ↔ Relation.ReflTransGen (· ⋖ ·) x y) :=
  ⟨fun _ _ h ↦ Finset.card_le_card (invSetOnQ_subset_of_le (by omega) h), fun x y h ↦ by
     have hs := invSetOnQ_subset_of_le (by omega : 1 ≤ i) h.le; by_contra hge
     exact h.ne (genInvSetQ_injective hJsub hJ hi (Finset.eq_of_subset_of_card_le hs (by omega))),
   fun _ _ ↦ card_genInvSetQ_of_covBy hJsub hJ hi, fun _ _ ↦ le_iff_reflTransGen_covBy hJsub hJ hi⟩
/-- A maximal chain from `rMinGen` to `rMaxGen` in `GenHigherBruhatOrder V J i`. -/
@[ext] structure GenBruhatMaxChain (V : Finset α) (J : Finset (Finset α))
    (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J) (i : ℕ) [NeZero i] (hi : 2 ≤ i) where
  /-- Sequence of `B_i(J)` classes along the maximal chain. -/
  chain : Fin ((upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1)).card + 1) →
    GenHigherBruhatOrder V J i
  /-- The chain begins at `rMinGen`. -/
  start_eq : chain 0 = rMinGen V J hJsub hJ hi
  /-- The chain ends at `rMaxGen`. -/
  end_eq : chain ⟨(upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1)).card,
    Nat.lt_succ_self _⟩ = rMaxGen V J hJsub hJ hi
  /-- Adjacent classes along the chain form covering steps. -/
  step_cov : ∀ t : Fin (upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1)).card,
    chain t.castSucc ⋖ chain t.succ
private lemma exists_cov_chain_of_singleStepLE {m : ℕ} {A B : RealizableSet V m}
    (hle : SingleStepLE A B) :
    ∃ ch : Fin ((B.1 \ A.1).card + 1) → RealizableSet V m, ch 0 = A ∧
      ch ⟨(B.1 \ A.1).card, Nat.lt_succ_self _⟩ = B ∧ (∀ t, A.1 ⊆ (ch t).1 ∧ (ch t).1 ⊆ B.1) ∧
      (∀ t : Fin (B.1 \ A.1).card, SingleStepCov (ch t.castSucc) (ch t.succ)) := by
  induction hle with
  | refl => exact ⟨fun _ ↦ A, rfl, rfl, fun _ ↦ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩,
      fun t ↦ absurd t.2 (by simp)⟩
  | @tail C D hAC hCD ih =>
    obtain ⟨ch, h0, hend, hsub, hstep⟩ := ih; obtain ⟨X, _, hXC, hDeq⟩ := singleStepCov_iff.mp hCD
    have hXA : X ∉ A.1 := fun h ↦ hXC (subset_of_singleStepLE hAC h)
    have hc : (D.1 \ A.1).card = (C.1 \ A.1).card + 1 := by
      rw [show D.1 \ A.1 = insert X (C.1 \ A.1) by
          ext Y; by_cases h : Y = X <;> simp [hDeq, h, hXA],
        Finset.card_insert_of_notMem fun h ↦ hXC (Finset.mem_sdiff.mp h).1]
    let chD : Fin ((D.1 \ A.1).card + 1) → RealizableSet V m := fun t ↦
      if ht : t.1 ≤ (C.1 \ A.1).card then ch ⟨t.1, Nat.lt_succ_of_le ht⟩ else D
    refine ⟨chD, by simp [chD, h0], by simp [chD, hc], fun t ↦ by
      dsimp only [chD]; split_ifs
      · exact ⟨(hsub _).1, (hsub _).2.trans hCD.1⟩
      · exact ⟨(subset_of_singleStepLE hAC).trans hCD.1, Finset.Subset.rfl⟩, fun t ↦ by
      dsimp only [chD]; have htl : t.castSucc.1 ≤ (C.1 \ A.1).card := by simp; omega
      rcases lt_or_eq_of_le htl with hlt | heq
      · simp only [htl, ↓reduceDIte, show t.succ.1 ≤ (C.1 \ A.1).card by simp at hlt ⊢; omega]
        exact hstep ⟨t.1, hlt⟩
      · simp only [htl, ↓reduceDIte, show ¬ t.succ.1 ≤ (C.1 \ A.1).card by simp at heq ⊢; omega,
          show (⟨t.castSucc.1, Nat.lt_succ_of_le htl⟩ : Fin _) = ⟨_, Nat.lt_succ_self _⟩ from
            Fin.ext heq, hend]; exact hCD⟩
/-- Every `B_i(J)` (`2 ≤ i`) admits a maximal chain from `rMinGen` to `rMaxGen`. -/
theorem nonempty_genBruhatMaxChain (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J)
    {i : ℕ} [NeZero i] (hi : 2 ≤ i) : Nonempty (GenBruhatMaxChain V J hJsub hJ i hi) := by
  obtain ⟨ch, h0, hend, hsub, hstep⟩ := exists_cov_chain_of_singleStepLE
    (singleStepLE_upperBruhatSet_of_mem_interval hJsub hJ hi (lowerBruhatIntervalSet hJsub hJ i hi))
  let e := genBruhatZieglerOrderIso hJsub hJ hi
  exact ⟨{ chain := fun t ↦ e.symm ⟨ch t, (hsub t).1, (hsub t).2⟩
           start_eq := genInvSetQ_injective hJsub hJ hi ((genInvSetQ_genBruhatZieglerOrderIso_symm
             hJsub hJ hi _).trans ((congrArg Subtype.val h0).trans (genInvSetQ_rMinGen ..).symm))
           end_eq := genInvSetQ_injective hJsub hJ hi ((genInvSetQ_genBruhatZieglerOrderIso_symm
             hJsub hJ hi _).trans ((congrArg Subtype.val hend).trans (genInvSetQ_rMaxGen ..).symm))
           step_cov := fun t ↦ (orderIso_covBy_iff e.symm).mpr
             (covBy_genBruhatIntervalSet_iff.mpr (hstep t)) }⟩
private lemma take_succ_toFinset {β : Type*} [DecidableEq β] (L : List β) {k : ℕ}
    (hk : k < L.length) : (L.take (k + 1)).toFinset = insert (L[k]'hk) (L.take k).toFinset := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.toFinset_append,
    List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_comm,
    Finset.singleton_union]
private lemma notMem_take_toFinset {β : Type*} [DecidableEq β] {L : List β} (hnd : L.Nodup)
    {k : ℕ} (hk : k < L.length) : L[k]'hk ∉ (L.take k).toFinset := fun hm ↦ by
  obtain ⟨t, ht, hte⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm)
  simp only [List.length_take, List.getElem_take] at ht hte; have := hnd.getElem_inj_iff.mp hte
  omega
private lemma finsetOrder_eq_of_take_toFinset_eq {β : Type*} [DecidableEq β] {S : Finset β}
    {f₁ f₂ : FinsetOrder S}
    (htake : ∀ j ≤ S.card, (f₁.toList.take j).toFinset = (f₂.toList.take j).toFinset) :
    f₁ = f₂ := FinsetOrder.ext <| List.ext_getElem
  (f₁.length_toList.trans f₂.length_toList.symm) fun j h1 h2 ↦ by
  have hle : j + 1 ≤ S.card := f₁.length_toList ▸ h1
  have heq : insert (f₁.toList[j]'h1) (f₁.toList.take j).toFinset =
      insert (f₂.toList[j]'h2) (f₁.toList.take j).toFinset := by
    rw [← take_succ_toFinset f₁.toList h1, htake (j + 1) hle, take_succ_toFinset f₂.toList h2,
      htake j (Nat.le_of_succ_le hle)]
  exact (Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self _ _)).resolve_right
    (notMem_take_toFinset f₁.nodup h1)
namespace GenBruhatMaxChain
variable {hJsub : J ⊆ V.powersetCard 2} {hJ : IsRealizable V 2 J} {i : ℕ} [NeZero i] {hi : 2 ≤ i}
/-- The `(i + 1)`-set added to `genInvSetQ` at step `t` of `c`. -/
noncomputable def stepPacket (c : GenBruhatMaxChain V J hJsub hJ i hi)
    (t : Fin (upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1)).card) : Finset α :=
  ((covBy_genHigherBruhatOrder_invSet_iff hJsub hJ hi).mp (c.step_cov t)).choose
theorem stepPacket_mem (c : GenBruhatMaxChain V J hJsub hJ i hi)
    (t : Fin (upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1)).card) :
    c.stepPacket t ∈ upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1) :=
  ((covBy_genHigherBruhatOrder_invSet_iff hJsub hJ hi).mp (c.step_cov t)).choose_spec.1
theorem stepPacket_notMem (c : GenBruhatMaxChain V J hJsub hJ i hi)
    (t : Fin (upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1)).card) :
    c.stepPacket t ∉ genInvSetQ (c.chain t.castSucc) :=
  ((covBy_genHigherBruhatOrder_invSet_iff hJsub hJ hi).mp (c.step_cov t)).choose_spec.2.1
theorem genInvSetQ_chain_succ (c : GenBruhatMaxChain V J hJsub hJ i hi)
    (t : Fin (upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1)).card) :
    genInvSetQ (c.chain t.succ) = insert (c.stepPacket t) (genInvSetQ (c.chain t.castSucc)) :=
  ((covBy_genHigherBruhatOrder_invSet_iff hJsub hJ hi).mp (c.step_cov t)).choose_spec.2.2
theorem take_stepPacket_genInvSetQ (c : GenBruhatMaxChain V J hJsub hJ i hi) (j : ℕ)
    (hj : j ≤ (upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1)).card) :
    ((List.ofFn c.stepPacket).take j).Nodup ∧
      ((List.ofFn c.stepPacket).take j).toFinset ∪ lowerBruhatSet V J (i + 1) =
        genInvSetQ (c.chain ⟨j, Nat.lt_succ_of_le hj⟩) := by
  induction j with
  | zero => exact ⟨List.nodup_nil, by simp [c.start_eq]⟩
  | succ j ih =>
    obtain ⟨hnd, heq⟩ := ih (Nat.le_of_succ_le hj); let ji : Fin _ := ⟨j, hj⟩
    have htake : (List.ofFn c.stepPacket).take (j + 1) =
        (List.ofFn c.stepPacket).take j ++ [c.stepPacket ji] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hj), Option.toList_some,
        List.getElem_ofFn]
    refine ⟨htake ▸ List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun _ hx _ hy e ↦
        c.stepPacket_notMem ji (heq ▸ Finset.mem_union_left _
          (List.mem_toFinset.mpr (List.mem_singleton.mp hy ▸ e ▸ hx)))⟩, ?_⟩
    rw [take_succ_toFinset _ (by simpa using hj), List.getElem_ofFn, Finset.insert_union, heq]
    exact (c.genInvSetQ_chain_succ ji).symm
/-- Total order on `M^{i+1} \ L^{i+1}` induced by the step packets of `c`. -/
@[expose] noncomputable def toDiffOrder (c : GenBruhatMaxChain V J hJsub hJ i hi) :
    FinsetOrder (upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1)) :=
  have h := c.take_stepPacket_genInvSetQ _ le_rfl
  have hnd : (List.ofFn c.stepPacket).Nodup :=
    (List.take_of_length_le (List.length_ofFn (f := c.stepPacket)).le :
      (List.ofFn c.stepPacket).take _ = _) ▸ h.1
  have hsub : (List.ofFn c.stepPacket).toFinset ⊆
      upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1) := fun _ hx ↦ by
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hx); exact c.stepPacket_mem t
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [List.toFinset_card_of_nodup hnd]; simp)
  ⟨List.ofFn c.stepPacket, hnd, fun _ ↦ List.mem_toFinset.symm.trans (by rw [heq])⟩
@[simp] theorem toDiffOrder_toList (c : GenBruhatMaxChain V J hJsub hJ i hi) :
    c.toDiffOrder.toList = List.ofFn c.stepPacket := by rfl
/-- Initial segments of `c.toDiffOrder` recover the inversion sets along `c`. -/
theorem take_toDiffOrder_union_lower (c : GenBruhatMaxChain V J hJsub hJ i hi) {j : ℕ}
    (hj : j ≤ (upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1)).card) :
    (c.toDiffOrder.toList.take j).toFinset ∪ lowerBruhatSet V J (i + 1) =
      genInvSetQ (c.chain ⟨j, Nat.lt_succ_of_le hj⟩) := (c.take_stepPacket_genInvSetQ j hj).2
/-- Maximal chains in `B_i(J)` are uniquely determined by `toDiffOrder`. -/
theorem toDiffOrder_injective : Function.Injective
    (GenBruhatMaxChain.toDiffOrder (V := V) (J := J) (hJsub := hJsub) (hJ := hJ)
      (i := i) (hi := hi)) := fun c₁ c₂ h ↦ by
  ext1; funext t; refine genInvSetQ_injective hJsub hJ hi ?_
  rw [← c₁.take_toDiffOrder_union_lower (Nat.le_of_lt_succ t.2),
    ← c₂.take_toDiffOrder_union_lower (Nat.le_of_lt_succ t.2), congrArg FinsetOrder.toList h]
end GenBruhatMaxChain
section ExtensionAndTheorem
variable {hJsub : J ⊆ V.powersetCard 2} {hJ : IsRealizable V 2 J} {i : ℕ}
/-- Subset of orders on `M^{i+1} \ L^{i+1}` arising from maximal chains in `B_i(J)`. -/
@[expose] noncomputable def genMaxChainDiffOrders (V : Finset α) (J : Finset (Finset α))
    (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J) (i : ℕ) [NeZero i] (hi : 2 ≤ i) :
    Set (FinsetOrder (upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1))) :=
  Set.range (GenBruhatMaxChain.toDiffOrder
    (V := V) (J := J) (hJsub := hJsub) (hJ := hJ) (i := i) (hi := hi))
@[simp] theorem mem_genMaxChainDiffOrders_iff [NeZero i] {hi : 2 ≤ i}
    {ρ_D : FinsetOrder (upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1))} :
    ρ_D ∈ genMaxChainDiffOrders V J hJsub hJ i hi ↔
      ∃ c : GenBruhatMaxChain V J hJsub hJ i hi, c.toDiffOrder = ρ_D := Iff.rfl
private lemma finsetOrder_append_cross {β : Type*} {S₁ S₂ S : Finset β}
    {f₁ : FinsetOrder S₁} {f₂ : FinsetOrder S₂} {f : FinsetOrder S}
    (hl : f.toList = f₁.toList ++ f₂.toList) {a b : β} (ha : a ∈ S₁) (hb : b ∈ S₂) : f.lt a b := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((f₁.mem_toList_iff a).mpr ha)
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((f₂.mem_toList_iff b).mpr hb)
  exact ⟨j, f₁.toList.length + k, by rw [hl, List.length_append]; omega,
    by rw [hl, List.length_append]; omega, by omega, by simp [hl, List.getElem_append_left hj],
    by simp [hl]⟩
private lemma finsetOrder_append_right_iff {β : Type*} {S₁ S₂ S : Finset β}
    {f₁ : FinsetOrder S₁} {f₂ : FinsetOrder S₂} {f : FinsetOrder S}
    (hl : f.toList = f₁.toList ++ f₂.toList) {a b : β} (ha : a ∈ S₂) (hb : b ∈ S₂) :
    f.lt a b ↔ f₂.lt a b := by
  have fwd : ∀ {u v}, f₂.lt u v → f.lt u v := fun ⟨j, k, hj, hk, hjk, hae, hbe⟩ ↦
    ⟨f₁.toList.length + j, f₁.toList.length + k, by rw [hl, List.length_append]; omega,
      by rw [hl, List.length_append]; omega, by omega, by simp [hl, hae], by simp [hl, hbe]⟩
  exact ⟨fun h ↦ (f₂.lt_trichotomous ha hb).elim id fun h' ↦ h'.elim
    (fun e ↦ absurd (e ▸ h) (f.lt_irrefl a)) (fun hgt ↦ absurd (fwd hgt) (f.lt_asymm h)), fwd⟩
/-- Prepend admissible `L^{i+1}`-order `ρ_L` before `ρ_D` on `M^{i+1} \ L^{i+1}`. -/
@[expose] noncomputable def prependLowerFinsetOrder
    (ρ_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1)))
    (ρ_D : FinsetOrder (upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1))) :
    FinsetOrder (upperBruhatSet V J (i + 1)) where
  toList := ρ_L.toFinsetOrder.toList ++ ρ_D.toList
  nodup := List.nodup_append.mpr ⟨ρ_L.toFinsetOrder.nodup, ρ_D.nodup, fun a ha b hb heq ↦
    (Finset.mem_sdiff.mp (heq ▸ (ρ_D.mem_toList_iff b).mp hb)).2
      ((ρ_L.toFinsetOrder.mem_toList_iff a).mp ha)⟩
  mem_toList_iff x := by
    rw [List.mem_append, ρ_L.toFinsetOrder.mem_toList_iff, ρ_D.mem_toList_iff,
      ← Finset.mem_union, Finset.union_sdiff_of_subset (lowerBruhatSet_subset_upperBruhatSet V J _)]
@[simp] theorem prependLowerFinsetOrder_toList
    (ρ_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1)))
    (ρ_D : FinsetOrder (upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1))) :
    (prependLowerFinsetOrder ρ_L ρ_D).toList = ρ_L.toFinsetOrder.toList ++ ρ_D.toList := rfl
private lemma isAdmissibleOn_of_take_isRealizable {k : ℕ} [NeZero k] {S : Finset (Finset α)}
    (hSsub : S ⊆ V.powersetCard (k + 1)) (fo : FinsetOrder S)
    (hU : ∀ m ≤ S.card, IsRealizable V (k + 1) (fo.toList.take m).toFinset) :
    IsAdmissibleOn V (k + 1) S fo := by
  let ez := zieglerOrderIso (V := V) (k := k)
  let U : Fin (S.card + 1) → RealizableSet V (k + 1) := fun m ↦ ⟨(fo.toList.take m.1).toFinset,
    fun _ hx ↦ hSsub ((fo.mem_toList_iff _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))),
    hU m.1 (Nat.le_of_lt_succ m.2)⟩
  have hinv : ∀ m, invSetQ (ez.symm (U m)) = (U m).1 := fun m ↦ by
    rw [← zieglerOrderIso_apply]; exact congrArg Subtype.val (ez.apply_symm_apply (U m))
  let γ : PathToSet V k S :=
    { chain := fun m ↦ ez.symm (U m)
      start_eq := invSetQ_injective (Nat.pos_of_ne_zero (NeZero.ne k))
        (by rw [hinv, invSetQ_rMin]; simp [U])
      end_inv := by
        rw [hinv]; change (fo.toList.take S.card).toFinset = S
        rw [List.take_of_length_le fo.length_toList.le]; ext x
        exact List.mem_toFinset.trans (fo.mem_toList_iff x)
      step_cov := fun t ↦ (orderIso_covBy_iff ez.symm).mpr (covBy_realizableSet_iff.mpr <| by
        have htL : t.1 < fo.toList.length := by rw [fo.length_toList]; exact t.2
        have hnot := notMem_take_toFinset fo.nodup htL
        exact singleStepCov_iff.mpr ⟨fo.toList[t.1]'htL, hSsub ((fo.mem_toList_iff _).mp
          (List.getElem_mem htL)), hnot, take_succ_toFinset fo.toList htL⟩) }
  have hadm := (pathToSet_toAdmOrderOn γ).admissible
  rwa [pathToSet_toAdmOrderOn_toFinsetOrder, finsetOrder_eq_of_take_toFinset_eq fun j hj ↦
    (γ.take_toFinset_eq_invSetQ hj).trans (hinv ⟨j, Nat.lt_succ_of_le hj⟩)] at hadm
theorem prependLowerFinsetOrder_isAdmissibleOn [NeZero i] {hi : 2 ≤ i}
    (ρ_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1)))
    {ρ_D : FinsetOrder (upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1))}
    (hρD : ρ_D ∈ genMaxChainDiffOrders V J hJsub hJ i hi) :
    IsAdmissibleOn V (i + 1) (upperBruhatSet V J (i + 1)) (prependLowerFinsetOrder ρ_L ρ_D) := by
  obtain ⟨c, rfl⟩ := hρD
  let L := lowerBruhatSet V J (i + 1); let M := upperBruhatSet V J (i + 1)
  have hLsub := lowerBruhatSet_subset_powersetCard hJsub (by omega : 2 ≤ i + 1)
  have hLreal := lowerBruhatSet_isRealizable hJ (by omega : 2 ≤ i + 1)
  let γ_L := admOrderOnEquivPathToSet V i L hLsub hLreal ρ_L
  have hγL : γ_L.toFinsetOrder.toList = ρ_L.toFinsetOrder.toList :=
    congrArg FinsetOrder.toList (admOrderOnEquivPathToSet_toFinsetOrder hLsub hLreal ρ_L)
  have hcard : M.card = L.card + (M \ L).card :=
    (Finset.card_sdiff_add_card_eq_card (lowerBruhatSet_subset_upperBruhatSet V J _)).symm.trans
      (Nat.add_comm _ _)
  have hlen_L := ρ_L.toFinsetOrder.length_toList
  refine isAdmissibleOn_of_take_isRealizable
    (upperBruhatSet_subset_powersetCard hJsub (by omega)) _ fun m hm ↦ ?_
  by_cases hmL : m ≤ L.card
  · rw [show (prependLowerFinsetOrder ρ_L c.toDiffOrder).toList.take m =
        γ_L.toFinsetOrder.toList.take m by
      rw [prependLowerFinsetOrder_toList, List.take_append_of_le_length (hlen_L.symm ▸ hmL), hγL]]
    exact γ_L.take_isRealizable hmL
  · have hj : m - L.card ≤ (M \ L).card := by rw [hcard] at hm; omega
    have ht : ((prependLowerFinsetOrder ρ_L c.toDiffOrder).toList.take m).toFinset =
        (c.toDiffOrder.toList.take (m - L.card)).toFinset ∪ L := by
      rw [prependLowerFinsetOrder_toList, List.take_append,
        List.take_of_length_le (hlen_L.le.trans (Nat.le_of_not_ge hmL)),
        List.toFinset_append, Finset.union_comm]
      congr 2; · rw [hlen_L]
      · ext x; exact List.mem_toFinset.trans (ρ_L.toFinsetOrder.mem_toList_iff x)
    rw [ht, c.take_toDiffOrder_union_lower hj]
    exact genInvSetQ_isRealizable hJ hi (c.chain ⟨m - L.card, Nat.lt_succ_of_le hj⟩)
/-- Extend `c : GenBruhatMaxChain V J hJsub hJ i hi` by prepending `ρ_L`. -/
@[expose] noncomputable def extendGenMaxChainOrder [NeZero i] {hi : 2 ≤ i}
    (ρ_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1)))
    (c : GenBruhatMaxChain V J hJsub hJ i hi) : AdmOrderOn V (i + 1) (upperBruhatSet V J (i + 1)) :=
  ⟨prependLowerFinsetOrder ρ_L c.toDiffOrder,
    prependLowerFinsetOrder_isAdmissibleOn ρ_L (mem_genMaxChainDiffOrders_iff.mpr ⟨c, rfl⟩)⟩
@[simp] theorem extendGenMaxChainOrder_toFinsetOrder [NeZero i] {hi : 2 ≤ i}
    (ρ_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1)))
    (c : GenBruhatMaxChain V J hJsub hJ i hi) :
    (extendGenMaxChainOrder ρ_L c).toFinsetOrder = prependLowerFinsetOrder ρ_L c.toDiffOrder := rfl
theorem extendGenMaxChainOrder_toList [NeZero i] {hi : 2 ≤ i}
    (ρ_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1)))
    (c : GenBruhatMaxChain V J hJsub hJ i hi) :
    (extendGenMaxChainOrder ρ_L c).toFinsetOrder.toList =
      ρ_L.toFinsetOrder.toList ++ c.toDiffOrder.toList := rfl
theorem extendGenMaxChainOrder_mem_admOrdersLowerBeforeDiff [NeZero i] {hi : 2 ≤ i}
    (ρ_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1)))
    (c : GenBruhatMaxChain V J hJsub hJ i hi) :
    extendGenMaxChainOrder ρ_L c ∈ admOrdersLowerBeforeDiff V J (i + 1) := fun _ hx _ hy ↦
  finsetOrder_append_cross (prependLowerFinsetOrder_toList ρ_L c.toDiffOrder) hx hy
/-- Choice of `ρ_L` only changes `extendGenMaxChainOrder ρ_L c` up to elementary equivalence. -/
theorem elemEquivOn_extendGenMaxChainOrder [NeZero i] {hi : 2 ≤ i}
    (ρ_L ρ'_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1)))
    (c : GenBruhatMaxChain V J hJsub hJ i hi) :
    ElemEquivOn (extendGenMaxChainOrder ρ_L c) (extendGenMaxChainOrder ρ'_L c) := by
  have heq : ElemEquivOn ρ_L ρ'_L := by
    have step : ∀ {S} (hS : S = suffixPackets V i (upperBruhatSet V J i))
        (a b : AdmOrderOn V (i + 1) S), ElemEquivOn a b := fun hS a b ↦ by
      subst hS; exact elemEquivOn_admOrderOn_suffixPackets (upperBruhatSet_isRealizable hJ hi) a b
    exact step (lowerBruhatSet_succ V J hi) ρ_L ρ'_L
  induction heq with
  | refl => exact elemEquivOn_refl _
  | tail _ hs ih =>
    obtain ⟨pre, suf, a, b, h1, h2, hns⟩ := hs
    refine elemEquivOn_trans ih (.single ⟨pre, suf ++ c.toDiffOrder.toList, a, b, ?_, ?_, hns⟩) <;>
      simp [h1, h2, List.append_assoc]
/-- Canonical surjection from maximal chains in `B_i(J)` to `B_{i+1}(J)` (`DGHBruhat:MSCor`). -/
noncomputable def genMaxChainSurjection [NeZero i] {hi : 2 ≤ i}
    (ρ_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1)))
    (c : GenBruhatMaxChain V J hJsub hJ i hi) : GenHigherBruhatOrder V J (i + 1) :=
  ⟨Quotient.mk (admOrderOnSetoid V (i + 1) _) (extendGenMaxChainOrder ρ_L c),
    ⟨extendGenMaxChainOrder ρ_L c, extendGenMaxChainOrder_mem_admOrdersLowerBeforeDiff ρ_L c, rfl⟩⟩
theorem genMaxChainSurjection_indep [NeZero i] {hi : 2 ≤ i}
    (ρ_L ρ'_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1))) :
    genMaxChainSurjection (hJsub := hJsub) (hJ := hJ) (hi := hi) ρ_L =
      genMaxChainSurjection (hJsub := hJsub) (hJ := hJ) (hi := hi) ρ'_L :=
  funext fun c ↦ Subtype.ext (Quotient.sound (elemEquivOn_extendGenMaxChainOrder ρ_L ρ'_L c))
/-- Every `ρ ∈ admOrdersLowerBeforeDiff V J (i + 1)` is elementary equivalent to
`extendGenMaxChainOrder ρ_L c` for some maximal chain `c` in `B_i(J)` (`DGHBruhat:MSCor`). -/
theorem exists_elemEquivOn_extendGenMaxChainOrder [NeZero i] {hi : 2 ≤ i}
    (ρ_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1)))
    {ρ : AdmOrderOn V (i + 1) (upperBruhatSet V J (i + 1))}
    (hρ : ρ ∈ admOrdersLowerBeforeDiff V J (i + 1)) :
    ∃ c : GenBruhatMaxChain V J hJsub hJ i hi, ElemEquivOn (extendGenMaxChainOrder ρ_L c) ρ := by
  let L := lowerBruhatSet V J (i + 1); let M := upperBruhatSet V J (i + 1); let D := M \ L
  have hLM := lowerBruhatSet_subset_upperBruhatSet V J (i + 1)
  have hMs := upperBruhatSet_subset_powersetCard hJsub (by omega : 2 ≤ i + 1)
  have hMr := upperBruhatSet_isRealizable hJ (by omega : 2 ≤ i + 1)
  let γ := admOrderOnEquivPathToSet V i M hMs hMr ρ
  have hγ_fo := admOrderOnEquivPathToSet_toFinsetOrder hMs hMr ρ
  have htc := take_card_eq_of_isPrefixOf ρ.toFinsetOrder hLM
    (mem_admOrdersLowerBeforeDiff_iff_isPrefixOf.mp hρ)
  have hcard : M.card = L.card + D.card :=
    (Finset.card_sdiff_add_card_eq_card hLM).symm.trans (Nat.add_comm _ _)
  have hU : ∀ j (hj : j ≤ D.card), invSetQ (γ.chain ⟨L.card + j, by omega⟩) =
      (ρ.toFinsetOrder.toList.take (L.card + j)).toFinset := fun j hj ↦ by
    rw [← γ.take_toFinset_eq_invSetQ (by omega), hγ_fo]
  have hK : ∀ j : Fin (D.card + 1), L ⊆ invSetQ (γ.chain ⟨L.card + j.1, by omega⟩) ∧
      invSetQ (γ.chain ⟨L.card + j.1, by omega⟩) ⊆ M := fun j ↦
    ⟨fun x hx ↦ by
      rw [hU j.1 (Nat.le_of_lt_succ j.2), List.mem_toFinset]
      have hxL : x ∈ ρ.toFinsetOrder.toList.take L.card := List.mem_toFinset.mp (htc.1 ▸ hx)
      exact List.mem_of_mem_take ((by rw [List.take_take, min_eq_left (Nat.le_add_right _ _)] :
        ρ.toFinsetOrder.toList.take L.card =
          (ρ.toFinsetOrder.toList.take (L.card + j.1)).take L.card) ▸ hxL),
     fun x hx ↦ by
      rw [hU j.1 (Nat.le_of_lt_succ j.2), List.mem_toFinset] at hx
      exact (ρ.toFinsetOrder.mem_toList_iff x).mp (List.mem_of_mem_take hx)⟩
  let K : Fin (D.card + 1) → GenBruhatIntervalSet V J i := fun j ↦
    ⟨⟨invSetQ (γ.chain ⟨L.card + j.1, by omega⟩), invSetQ_subset _,
        invSetQ_isRealizable (Nat.pos_of_ne_zero (NeZero.ne i)) _⟩, (hK j).1, (hK j).2⟩
  let e := genBruhatZieglerOrderIso hJsub hJ hi
  have hc_inv : ∀ j : Fin (D.card + 1),
      genInvSetQ (e.symm (K j)) = (ρ.toFinsetOrder.toList.take (L.card + j.1)).toFinset :=
    fun j ↦ (genInvSetQ_genBruhatZieglerOrderIso_symm hJsub hJ hi (K j)).trans
      (hU j.1 (Nat.le_of_lt_succ j.2))
  let c : GenBruhatMaxChain V J hJsub hJ i hi :=
    { chain := fun j ↦ e.symm (K j)
      start_eq := genInvSetQ_injective hJsub hJ hi ((hc_inv 0).trans (by simp [htc.1.symm, L]))
      end_eq := genInvSetQ_injective hJsub hJ hi ((hc_inv ⟨D.card, Nat.lt_succ_self _⟩).trans (by
        rw [← hcard, List.take_of_length_le ρ.toFinsetOrder.length_toList.le, genInvSetQ_rMaxGen]
        ext x; exact List.mem_toFinset.trans (ρ.toFinsetOrder.mem_toList_iff x)))
      step_cov := fun t ↦ (orderIso_covBy_iff e.symm).mpr (covBy_genBruhatIntervalSet_iff.mpr <|
        singleStepCov_iff.mpr <| by
          obtain ⟨X, hup⟩ := covBy_iff_upwardFlip.mp
            (γ.step_cov ⟨L.card + t.1, by rw [hcard]; exact Nat.add_lt_add_left t.2 _⟩)
          obtain ⟨hXv, hnot, hins⟩ := upwardFlip_invSetQ (Nat.pos_of_ne_zero (NeZero.ne i)) hup
          exact ⟨X, hXv, hnot, by simpa [K, Nat.add_assoc] using hins⟩) }
  have hdrop : c.toDiffOrder.toList = ρ.toFinsetOrder.toList.drop L.card := by
    rw [c.toDiffOrder_toList]; refine List.ext_getElem (by
        rw [List.length_ofFn, List.length_drop, ρ.toFinsetOrder.length_toList, hcard]
        exact (Nat.add_sub_cancel_left L.card D.card).symm) fun t ht1 _ ↦ ?_
    have htD : t < D.card := by simpa using ht1
    have hlt : L.card + t < ρ.toFinsetOrder.toList.length := by
      rw [ρ.toFinsetOrder.length_toList, hcard]; omega
    rw [List.getElem_ofFn, List.getElem_drop]
    have h2 : genInvSetQ (c.chain (Fin.succ ⟨t, htD⟩)) =
        insert (ρ.toFinsetOrder.toList[L.card + t]'hlt)
          (genInvSetQ (c.chain (Fin.castSucc ⟨t, htD⟩))) := by
      rw [hc_inv, hc_inv]; exact take_succ_toFinset ρ.toFinsetOrder.toList hlt
    exact (Finset.mem_insert.mp (((c.genInvSetQ_chain_succ ⟨t, htD⟩).symm.trans h2) ▸
      Finset.mem_insert_self _ _)).resolve_right (c.stepPacket_notMem ⟨t, htD⟩)
  let foL : FinsetOrder L := ⟨ρ.toFinsetOrder.toList.take L.card,
    ρ.toFinsetOrder.nodup.sublist (List.take_sublist _ _),
    fun x ↦ by rw [← List.mem_toFinset, ← htc.1]⟩
  have hltD : ∀ {a b : Finset α}, a ∈ D → b ∈ D →
      ((extendGenMaxChainOrder ρ_L c).lt a b ↔ ρ.lt a b) := fun {a b} ha hb ↦
    (finsetOrder_append_right_iff (prependLowerFinsetOrder_toList ρ_L c.toDiffOrder) ha hb).trans
      (finsetOrder_append_right_iff (f₁ := foL)
        (by rw [hdrop]; exact (List.take_append_drop L.card _).symm) ha hb).symm
  refine ⟨c, (elemEquivOn_iff_invSetOn_eq (by omega) hMs hMr).mpr ?_⟩
  ext X; by_cases hXs : X ∈ suffixPackets V (i + 1) M
  · exact iff_of_true (suffixPackets_subset_invSetOn _ hXs) (suffixPackets_subset_invSetOn _ hXs)
  · by_cases hXF : X ∈ fullPackets V (i + 1) M
    · have hp := fullPackets_upperBruhatSetFrom_eq_union (V := V) (k₀ := 2) (J := J)
        (by omega : 2 ≤ i + 1)
        (lowerBruhatSet_def V J (i + 1) ▸ lowerBruhatSet_isRealizable hJ (by omega))
      simp only [← lowerBruhatSet_def, ← upperBruhatSet_def] at hp
      rcases Finset.mem_union.mp (hp ▸ hXF) with hMpLp | hDF
      · exact iff_of_false (not_mem_invSetOn_of_admOrders_prefix
            (extendGenMaxChainOrder_mem_admOrdersLowerBeforeDiff ρ_L c) hXF
            (Finset.mem_inter.mp hMpLp).2)
          (not_mem_invSetOn_of_admOrders_prefix hρ hXF (Finset.mem_inter.mp hMpLp).2)
      · rw [mem_invSetOn_full_iff hXF, mem_invSetOn_full_iff hXF]
        exact ⟨fun h _ _ hu hv huv ↦ (hltD ((mem_fullPackets.mp hDF).2 hv)
            ((mem_fullPackets.mp hDF).2 hu)).mp (h hu hv huv),
          fun h _ _ hu hv huv ↦ (hltD ((mem_fullPackets.mp hDF).2 hv)
            ((mem_fullPackets.mp hDF).2 hu)).mpr (h hu hv huv)⟩
    · exact iff_of_false
        (fun h ↦ (Finset.mem_union.mp (invSetOn_subset_union_full _ h)).elim hXs hXF)
        (fun h ↦ (Finset.mem_union.mp (invSetOn_subset_union_full _ h)).elim hXs hXF)
theorem genMaxChainSurjection_surjective [NeZero i] {hi : 2 ≤ i}
    (ρ_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1))) :
    Function.Surjective (genMaxChainSurjection (hJsub := hJsub) (hJ := hJ) (hi := hi) ρ_L) :=
  fun y ↦ let ⟨_, hρ, hy⟩ := y.2; let ⟨c, heq⟩ := exists_elemEquivOn_extendGenMaxChainOrder ρ_L hρ
  ⟨c, Subtype.ext ((Quotient.sound heq).trans hy)⟩
/-- Main Theorem `DGH:thm:DGHBruhat` (`GenBruhat.tex:139-151`): for every realizable `2`-set `J`
and `2 ≤ i`, `B_i(J)` is a ranked poset with unique extrema `rMinGen`, `rMaxGen` of inversion
sets `L^{i+1}`, `M^{i+1}`, maximal chains extending to `admOrdersLowerBeforeDiff V J (i + 1)` and
surjecting onto `B_{i+1}(J)`, and injective inversion sets `genInvSetQ`. -/
theorem dgh_higher_bruhat_theorem (hJsub : J ⊆ V.powersetCard 2) (hJ : IsRealizable V 2 J)
    {i : ℕ} [NeZero i] (hi : 2 ≤ i) :
    ((∀ x y : GenHigherBruhatOrder V J i, x ≤ y → (genInvSetQ x).card ≤ (genInvSetQ y).card) ∧
      (∀ x y : GenHigherBruhatOrder V J i, x < y → (genInvSetQ x).card < (genInvSetQ y).card) ∧
      (∀ x y : GenHigherBruhatOrder V J i,
        x ⋖ y → (genInvSetQ y).card = (genInvSetQ x).card + 1) ∧
      (∀ x y : GenHigherBruhatOrder V J i, x ≤ y ↔ Relation.ReflTransGen (· ⋖ ·) x y)) ∧
    ((genInvSetQ (rMinGen V J hJsub hJ hi) = lowerBruhatSet V J (i + 1) ∧
        ∀ x : GenHigherBruhatOrder V J i, rMinGen V J hJsub hJ hi ≤ x) ∧
      (genInvSetQ (rMaxGen V J hJsub hJ hi) = upperBruhatSet V J (i + 1) ∧
        ∀ x : GenHigherBruhatOrder V J i, x ≤ rMaxGen V J hJsub hJ hi)) ∧
    (Function.Injective (GenBruhatMaxChain.toDiffOrder
        (V := V) (J := J) (hJsub := hJsub) (hJ := hJ) (i := i) (hi := hi)) ∧
      (∀ (ρ_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1)))
          (c : GenBruhatMaxChain V J hJsub hJ i hi),
        extendGenMaxChainOrder ρ_L c ∈ admOrdersLowerBeforeDiff V J (i + 1)) ∧
      (∀ (ρ_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1)))
          (ρ : AdmOrderOn V (i + 1) (upperBruhatSet V J (i + 1))),
        ρ ∈ admOrdersLowerBeforeDiff V J (i + 1) →
          ∃ c : GenBruhatMaxChain V J hJsub hJ i hi,
            ElemEquivOn (extendGenMaxChainOrder ρ_L c) ρ) ∧
      (∀ ρ_L ρ'_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1)),
        genMaxChainSurjection (hJsub := hJsub) (hJ := hJ) (hi := hi) ρ_L =
          genMaxChainSurjection (hJsub := hJsub) (hJ := hJ) (hi := hi) ρ'_L) ∧
      (∀ ρ_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1)),
        Function.Surjective
          (genMaxChainSurjection (hJsub := hJsub) (hJ := hJ) (hi := hi) ρ_L))) ∧
    Function.Injective (genInvSetQ (V := V) (J := J) (i := i)) :=
  ⟨genHigherBruhatOrder_ranked hJsub hJ hi,
   ⟨⟨genInvSetQ_rMinGen V J hJsub hJ hi, rMinGen_le hJsub hJ hi⟩,
    ⟨genInvSetQ_rMaxGen V J hJsub hJ hi, le_rMaxGen hJsub hJ hi⟩⟩,
   ⟨GenBruhatMaxChain.toDiffOrder_injective, extendGenMaxChainOrder_mem_admOrdersLowerBeforeDiff,
    fun ρ_L _ hρ ↦ exists_elemEquivOn_extendGenMaxChainOrder ρ_L hρ,
    genMaxChainSurjection_indep, genMaxChainSurjection_surjective⟩,
   genInvSetQ_injective hJsub hJ hi⟩
end ExtensionAndTheorem
end RankednessAndMasterTheorem

/-! ### Section 4: Non-Longest Permutations `w ∈ S_n` and Joint Non-Vacuity (`BruhatIntro.tex`) -/
section NonLongestPermutations
/-- Inversion `2`-set `J_w ⊆ C(n, 2)` associated with `w : Equiv.Perm (Fin n)`. -/
@[expose] noncomputable def wordInvSet (n : ℕ) (w : Equiv.Perm (Fin n)) :
    Finset (Finset (Fin n)) := invSet (permToAdmOne n w)
theorem wordInvSet_def (n : ℕ) (w : Equiv.Perm (Fin n)) :
    wordInvSet n w = invSet (permToAdmOne n w) := rfl
theorem wordInvSet_subset (n : ℕ) (w : Equiv.Perm (Fin n)) :
    wordInvSet n w ⊆ (Finset.univ : Finset (Fin n)).powersetCard 2 := invSet_subset _
theorem wordInvSet_isRealizable (n : ℕ) (w : Equiv.Perm (Fin n)) :
    IsRealizable (Finset.univ : Finset (Fin n)) 2 (wordInvSet n w) :=
  invSet_isRealizable (le_refl 1) (permToAdmOne n w)
theorem wordInvSet_revPerm (n : ℕ) :
    wordInvSet n Fin.revPerm = (Finset.univ : Finset (Fin n)).powersetCard 2 := by
  rw [wordInvSet_def, permToAdmOne_revPerm, invSet_anti _ (le_refl 1)]
/-- The `i`-th higher Bruhat order `B_i(w) = B_i(J_w)` of `w : Equiv.Perm (Fin n)`. -/
abbrev WordHigherBruhatOrder (n : ℕ) (w : Equiv.Perm (Fin n)) (i : ℕ) : Type _ :=
  GenHigherBruhatOrder (Finset.univ : Finset (Fin n)) (wordInvSet n w) i
/-- Specialization of `DGH:thm:DGHBruhat` to `WordHigherBruhatOrder n w i` (`2 ≤ i`). -/
theorem word_higher_bruhat_theorem (n : ℕ) (w : Equiv.Perm (Fin n)) {i : ℕ} [NeZero i]
    (hi : 2 ≤ i) :
    let V : Finset (Fin n) := Finset.univ; let J := wordInvSet n w
    let hsub := wordInvSet_subset n w; let hreal := wordInvSet_isRealizable n w
    ((∀ x y : WordHigherBruhatOrder n w i, x ≤ y → (genInvSetQ x).card ≤ (genInvSetQ y).card) ∧
      (∀ x y : WordHigherBruhatOrder n w i, x < y → (genInvSetQ x).card < (genInvSetQ y).card) ∧
      (∀ x y : WordHigherBruhatOrder n w i,
        x ⋖ y → (genInvSetQ y).card = (genInvSetQ x).card + 1) ∧
      (∀ x y : WordHigherBruhatOrder n w i, x ≤ y ↔ Relation.ReflTransGen (· ⋖ ·) x y)) ∧
    ((genInvSetQ (rMinGen V J hsub hreal hi) = lowerBruhatSet V J (i + 1) ∧
        ∀ x : WordHigherBruhatOrder n w i, rMinGen V J hsub hreal hi ≤ x) ∧
      (genInvSetQ (rMaxGen V J hsub hreal hi) = upperBruhatSet V J (i + 1) ∧
        ∀ x : WordHigherBruhatOrder n w i, x ≤ rMaxGen V J hsub hreal hi)) ∧
    (Function.Injective (GenBruhatMaxChain.toDiffOrder
        (V := V) (J := J) (hJsub := hsub) (hJ := hreal) (i := i) (hi := hi)) ∧
      (∀ (ρ_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1)))
          (c : GenBruhatMaxChain V J hsub hreal i hi),
        extendGenMaxChainOrder ρ_L c ∈ admOrdersLowerBeforeDiff V J (i + 1)) ∧
      (∀ (ρ_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1)))
          (ρ : AdmOrderOn V (i + 1) (upperBruhatSet V J (i + 1))),
        ρ ∈ admOrdersLowerBeforeDiff V J (i + 1) →
          ∃ c : GenBruhatMaxChain V J hsub hreal i hi,
            ElemEquivOn (extendGenMaxChainOrder ρ_L c) ρ) ∧
      (∀ ρ_L ρ'_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1)),
        genMaxChainSurjection (hJsub := hsub) (hJ := hreal) (hi := hi) ρ_L =
          genMaxChainSurjection (hJsub := hsub) (hJ := hreal) (hi := hi) ρ'_L) ∧
      (∀ ρ_L : AdmOrderOn V (i + 1) (lowerBruhatSet V J (i + 1)),
        Function.Surjective
          (genMaxChainSurjection (hJsub := hsub) (hJ := hreal) (hi := hi) ρ_L))) ∧
    Function.Injective (genInvSetQ (V := V) (J := J) (i := i)) :=
  dgh_higher_bruhat_theorem (wordInvSet_subset n w) (wordInvSet_isRealizable n w) hi
private lemma fin4_p3 : ∀ X ∈ (Finset.univ : Finset (Fin 4)).powersetCard 3,
    X = {0, 1, 2} ∨ X = {0, 1, 3} ∨ X = {0, 2, 3} ∨ X = {1, 2, 3} := by decide
private lemma fin4_p2 : ∀ X ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
    X = {0, 1} ∨ X = {0, 2} ∨ X = {0, 3} ∨ X = {1, 2} ∨ X = {1, 3} ∨ X = {2, 3} := by decide
private lemma forall_packet_iff {β : Type*} [DecidableEq β] {X : Finset β} {k : ℕ}
    (hX : X.card = k + 1) {P : Finset β → Prop} :
    (∀ u ∈ packet X k, P u) ↔ ∀ x ∈ X, P (X.erase x) :=
  ⟨fun h x hx ↦ h _ (mem_packet_erase hX hx), fun h u hu ↦ by
    obtain ⟨x, hx, rfl⟩ := eq_erase_of_mem_packet hX hu; exact h x hx⟩
/-- Joint concrete non-vacuity check (`BruhatIntro.tex:21, 57`; `GenBruhat.tex:82-86`):
for the non-longest permutation `w := Equiv.swap (1 : Fin 4) 3` (`utu = tut` in `S_4`),
`L^3`, `M^3 \ L^3`, and `B_2(w)` are nontrivial, while `M^4 = ∅` and `rMaxOn` of `SecondBruhatOrder`
at rank `3` fails to belong to `B_3(w)`. -/
theorem nonlongest_word_s4_nonvacuous :
    let V : Finset (Fin 4) := Finset.univ; let w : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    let Jw := wordInvSet 4 w
    w ≠ 1 ∧ w ≠ Fin.revPerm ∧ Jw = {{1, 2}, {1, 3}, {2, 3}} ∧
      lowerBruhatSet V Jw 3 = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}} ∧
      upperBruhatSet V Jw 3 = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} ∧
      rMinGen V Jw (wordInvSet_subset 4 w) (wordInvSet_isRealizable 4 w) (le_refl 2) <
        rMaxGen V Jw (wordInvSet_subset 4 w) (wordInvSet_isRealizable 4 w) (le_refl 2) ∧
      upperBruhatSet V Jw 4 = ∅ ∧
      rMaxOn V 2 (upperBruhatSet V Jw 3)
          (upperBruhatSet_subset_powersetCard (wordInvSet_subset 4 w) (Nat.le_succ 2))
          (upperBruhatSet_isRealizable (wordInvSet_isRealizable 4 w) (Nat.le_succ 2)) ∉
        Quotient.mk (admOrderOnSetoid V 3 _) '' admOrdersLowerBeforeDiff V Jw 3 := by
  intro V w Jw
  have hJw : Jw = {{1, 2}, {1, 3}, {2, 3}} := by
    have hmw : ∀ {x y : Fin 4}, x < y → (({x, y} : Finset (Fin 4)) ∈ Jw ↔ w y < w x) :=
      fun {x y} h ↦ by simp [Jw, wordInvSet_def, mem_invSet_permToAdmOne_iff w h, h]
    ext X; refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
    · rcases fin4_p2 X (wordInvSet_subset 4 w hX) with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | decide | exact absurd ((hmw (by decide)).mp hX) (by decide)
    · rcases (by revert X hX; decide :
          X = {1, 2} ∨ X = {1, 3} ∨ X = {2, 3}) with rfl | rfl | rfl <;>
        exact (hmw (by decide)).mpr (by decide)
  have h123F : ({1, 2, 3} : Finset (Fin 4)) ∈ fullPackets V 2 Jw := by
    rw [hJw, mem_fullPackets]; exact ⟨by decide, (forall_packet_iff (by decide)).mpr (by decide)⟩
  have hL3 : lowerBruhatSet V Jw 3 = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}} := by
    rw [lowerBruhatSet_three]; ext X; refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
    · rw [hJw] at hX
      rcases fin4_p3 X (mem_suffixPackets.mp hX).1 with rfl | rfl | rfl | rfl <;> try decide
      obtain ⟨_, hv⟩ := (mem_suffixPackets.mp hX).2.2.1; rw [Finset.mem_sdiff] at hv
      exact absurd ((mem_fullPackets.mp (hJw ▸ h123F)).2 hv.1) hv.2
    · have hs : ∀ {Y : Finset (Fin 4)} {z : Fin 4}, Y.card = 3 → (0 : Fin 4) ∈ Y →
          Y.erase 0 ∈ Jw → z ∈ Y → Y.erase z ∉ Jw → Y ∈ suffixPackets V 2 Jw :=
        fun {Y z} hYc h0Y h0J hzY hzJ ↦ mem_suffixPackets.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hYc⟩,
            ⟨Y.erase 0, Finset.mem_inter.mpr ⟨mem_packet_erase hYc h0Y, h0J⟩⟩,
            ⟨Y.erase z, Finset.mem_sdiff.mpr ⟨mem_packet_erase hYc hzY, hzJ⟩⟩,
            fun u v hu hv huv huJ ↦ by
              obtain ⟨x, _, rfl⟩ := eq_erase_of_mem_packet hYc hu
              have hux : Y.erase x = Y.erase 0 := by_contra fun hne ↦ by
                have h0in : (0 : Fin 4) ∈ Y.erase x :=
                  Finset.mem_erase.mpr ⟨fun e ↦ hne (e ▸ rfl), h0Y⟩
                rw [hJw] at huJ; generalize Y.erase x = s at h0in huJ; revert s h0in huJ; decide
              have hvle := lexLe_erase_min'_of_mem_packet hYc ⟨0, h0Y⟩ hv
              rw [le_antisymm (Finset.min'_le Y 0 h0Y) (Fin.zero_le _)] at hvle
              exact hvle.elim (fun hlt ↦ absurd (hux ▸ huv) (lexLt_asymm hlt))
                (fun e ↦ (hux ▸ e) ▸ huJ)⟩
      rcases (by revert X hX; decide : X = {0, 1, 2} ∨ X = {0, 1, 3} ∨ X = {0, 2, 3}) with
        rfl | rfl | rfl <;> first
        | exact hs (z := 2) (by decide) (by decide) (by rw [hJw]; decide) (by decide)
            (by rw [hJw]; decide)
        | exact hs (z := 3) (by decide) (by decide) (by rw [hJw]; decide) (by decide)
            (by rw [hJw]; decide)
  have hM3 : upperBruhatSet V Jw 3 = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by
    rw [upperBruhatSet_three, ← lowerBruhatSet_three, hL3]
    refine Finset.Subset.antisymm (Finset.union_subset (by decide) fun X hXF ↦ ?_) fun X hX ↦ ?_
    · rcases fin4_p3 X (mem_fullPackets.mp hXF).1 with rfl | rfl | rfl | rfl
      · exact absurd ((mem_fullPackets.mp hXF).2 (mem_packet_erase (by decide)
          (by decide : (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4))))) (by rw [hJw]; decide)
      · exact absurd ((mem_fullPackets.mp hXF).2 (mem_packet_erase (by decide)
          (by decide : (3 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4))))) (by rw [hJw]; decide)
      · exact absurd ((mem_fullPackets.mp hXF).2 (mem_packet_erase (by decide)
          (by decide : (3 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4))))) (by rw [hJw]; decide)
      · decide
    · rcases (by revert X hX; decide :
          X = {0, 1, 2} ∨ X = {0, 1, 3} ∨ X = {0, 2, 3} ∨ X = {1, 2, 3}) with
        rfl | rfl | rfl | rfl <;>
        first | exact Finset.mem_union_left _ (by decide) | exact Finset.mem_union_right _ h123F
  have hM4 : upperBruhatSet V Jw 4 = ∅ := by
    have hs : upperBruhatSet V Jw (3 + 1) = _ := upperBruhatSet_succ V Jw (by decide : 2 ≤ 3)
    change upperBruhatSet V Jw (3 + 1) = ∅; rw [hs, Finset.eq_empty_iff_forall_notMem]
    intro X hX; have hXv : X ∈ V.powersetCard 4 := (Finset.mem_union.mp hX).elim
      (fun h ↦ (mem_suffixPackets.mp h).1) (fun h ↦ (mem_fullPackets.mp h).1)
    obtain rfl : X = V := Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.mp hXv).1
      (by rw [(Finset.mem_powersetCard.mp hXv).2]; decide)
    rcases Finset.mem_union.mp hX with hXs | hXF
    · obtain ⟨_, hv⟩ := (mem_suffixPackets.mp hXs).2.2.1; rw [Finset.mem_sdiff] at hv
      obtain ⟨x, _, rfl⟩ := eq_erase_of_mem_packet (by decide : V.card = 4) hv.1
      rw [hM3] at hv; exact absurd (by fin_cases x <;> decide) hv.2
    · have h012 := (mem_fullPackets.mp hXF).2
        (mem_packet_erase (by decide : V.card = 4) (by decide : (3 : Fin 4) ∈ V))
      rw [hM3, hL3] at h012; exact absurd h012 (by decide)
  refine ⟨fun h ↦ (by decide : w 1 ≠ 1) (congrArg (· 1) h),
    fun h ↦ (by decide : w 0 ≠ Fin.revPerm 0) (congrArg (· 0) h), hJw, hL3, hM3,
    lt_of_le_of_ne (rMinGen_le _ _ _ _) fun heq ↦ by
      have h := congrArg genInvSetQ heq; rw [genInvSetQ_rMinGen, genInvSetQ_rMaxGen, hL3, hM3] at h
      exact (by decide : ({1, 2, 3} : Finset (Fin 4)) ∉
        ({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}} : Finset (Finset (Fin 4)))) (h ▸ by decide),
    hM4, ?_⟩
  rw [mem_genHigherBruhatImage_iff (wordInvSet_subset 4 w) (wordInvSet_isRealizable 4 w)
    (by decide : 2 ≤ 3), rMaxOn_invSet, hM4]
  exact fun hsub ↦ Finset.notMem_empty V (hsub (Finset.mem_union_right _
    (mem_fullPackets.mpr ⟨by decide, (forall_packet_iff (by decide)).mpr (by rw [hM3]; decide)⟩)))
end NonLongestPermutations
end Papers.arxiv_2105_15181
