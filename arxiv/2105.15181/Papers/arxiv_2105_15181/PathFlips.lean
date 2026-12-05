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

public import Papers.arxiv_2105_15181.AdmOrderQuotient

/-!
# Packet Flips and Bruhat Quotient on Saturated Paths (`arXiv:2105.15181v1`)

Formalization of packet flips, elementary equivalence, and the Manin--Schechtman partial order
on saturated paths `PathToSet V k J` from Daniel Hothem, *Extending Higher Bruhat Orders to
non-longest words in $S_n$* (`arXiv:2105.15181v1`, §3):

* `flippablePacketsPath`, `packetFlipPath`, `packetFlipPath_toFinsetOrder`,
  `lt_packetFlipPath_iff`, `invSet_packetFlipPath`, and `pathToSet_toAdmOrderOn_packetFlipPath`
* `PathElemEquivOne`, `PathElemEquiv`, `pathElemEquivSetoid`, and `PathBruhatOrder`
* `pathInvSetQ`, `flippablePacketsPathQ`, `packetFlipPathQ`, and `pathInvSetQ_packetFlipPathQ`
* `PathUpwardFlip`, `PathManinSchechtmanLE`, `instPartialOrderPathBruhatOrder`, and
  `le_pathBruhatOrder_iff`

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_15181

open HigherBruhat

section PathFlipsCore

variable {α : Type*} [LinearOrder α]

section PathFlipsDefs

variable {V : Finset α} {k : ℕ} [NeZero k] {J : Finset (Finset α)}

/-! ### Packet Flips on Saturated Paths (`DGH:def:FlipPaths`, `DGH:lem:PathFlips`) -/

/-- Full packets of `J` whose packet forms a contiguous interval in `γ : PathToSet V k J`. -/
noncomputable def flippablePacketsPath (γ : PathToSet V k J) : Finset (Finset α) := by
  classical
  exact (fullPackets V (k + 1) J).filter (fun X ↦
    γ.toFinsetOrder.IsInterval (packet X (k + 1)))

theorem flippablePacketsPath_def (γ : PathToSet V k J) :
    flippablePacketsPath γ = @Finset.filter (Finset α)
      (fun X ↦ γ.toFinsetOrder.IsInterval (packet X (k + 1)))
      (Classical.decPred _) (fullPackets V (k + 1) J) := by classical rfl

@[simp] theorem mem_flippablePacketsPath {γ : PathToSet V k J} {X : Finset α} :
    X ∈ flippablePacketsPath γ ↔
      X ∈ fullPackets V (k + 1) J ∧ γ.toFinsetOrder.IsInterval (packet X (k + 1)) := by
  classical simp [flippablePacketsPath]

theorem flippablePacketsPath_eq_on (γ : PathToSet V k J) :
    flippablePacketsPath γ = flippablePacketsOn (pathToSet_toAdmOrderOn γ) := by
  ext X; simp

private lemma mem_flippablePackets_of_extend {γ : PathToSet V k J} {σ : AdmOrder V (k + 1)}
    (hpref : σ.toFinsetOrder.IsPrefixOf J)
    (hagree : ∀ ⦃a b : Finset α⦄, a ∈ J → b ∈ J → (σ.lt a b ↔ γ.toFinsetOrder.lt a b))
    {X : Finset α} (hX : X ∈ flippablePacketsPath γ) : X ∈ flippablePackets σ := by
  have hXF := (mem_flippablePacketsPath.mp hX).1
  have hint := (mem_flippablePacketsPath.mp hX).2
  refine mem_flippablePackets.mpr ⟨(mem_fullPackets.mp hXF).1, fun a b c ha hc hab hbc ↦ ?_⟩
  have haJ : a ∈ J := (mem_fullPackets.mp hXF).2 ha
  have hcJ : c ∈ J := (mem_fullPackets.mp hXF).2 hc
  have hbS : b ∈ V.powersetCard (k + 1) := hab.mem_right
  have hbJ : b ∈ J := by
    by_contra hbn
    exact σ.lt_asymm hbc (hpref hcJ hbS hbn)
  exact hint ha hc ((hagree haJ hbJ).mp hab) ((hagree hbJ hcJ).mp hbc)

private lemma isPrefixOf_packetFlip_of_extend {γ : PathToSet V k J} {σ : AdmOrder V (k + 1)}
    (hpref : σ.toFinsetOrder.IsPrefixOf J) {X : Finset α}
    (hX : X ∈ flippablePacketsPath γ) (hXσ : X ∈ flippablePackets σ) :
    (packetFlip σ hXσ).toFinsetOrder.IsPrefixOf J := by
  intro a b ha hbS hbn
  change (packetFlip σ hXσ).lt a b
  rw [lt_packetFlip_iff]
  exact Or.inr
    ⟨fun ⟨_, hbP⟩ ↦ hbn ((mem_fullPackets.mp (mem_flippablePacketsPath.mp hX).1).2 hbP),
      hpref ha hbS hbn⟩

/-- Packet flip `p_X(γ)` reversing `packet X (k + 1)` in `γ : PathToSet V k J`. -/
noncomputable def packetFlipPath (γ : PathToSet V k J) {X : Finset α}
    (hX : X ∈ flippablePacketsPath γ) : PathToSet V k J :=
  let h := pathToSet_extend_admOrder γ
  let σ := h.choose
  let hspec := h.choose_spec
  let hXσ : X ∈ flippablePackets σ :=
    mem_flippablePackets_of_extend hspec.1 hspec.2.2 hX
  let σ' := packetFlip σ hXσ
  let hpref' : σ'.toFinsetOrder.IsPrefixOf J :=
    isPrefixOf_packetFlip_of_extend hspec.1 hX hXσ
  admOrderPrefixToPath σ' γ.subset hpref'

theorem packetFlipPath_toFinsetOrder (γ : PathToSet V k J) {X : Finset α}
    (hX : X ∈ flippablePacketsPath γ) :
    (packetFlipPath γ hX).toFinsetOrder =
      flipIntervalOrder γ.toFinsetOrder (mem_flippablePacketsPath.mp hX).2 := by
  dsimp only [packetFlipPath]
  set σ := (pathToSet_extend_admOrder γ).choose
  set hspec := (pathToSet_extend_admOrder γ).choose_spec
  set hXσ := mem_flippablePackets_of_extend hspec.1 hspec.2.2 hX
  set σ' := packetFlip σ hXσ
  set hpref' := isPrefixOf_packetFlip_of_extend hspec.1 hX hXσ
  refine finsetOrder_eq_of_lt_iff fun u v ↦ ?_
  rw [lt_admOrderPrefixToPath_iff σ' γ.subset hpref', lt_flipIntervalOrder_iff]
  have hlt_iff : ∀ {a b}, a ∈ J → b ∈ J → (σ'.lt a b ↔
      (a ∈ packet X (k + 1) ∧ b ∈ packet X (k + 1) ∧ γ.toFinsetOrder.lt b a) ∨
        (¬ (a ∈ packet X (k + 1) ∧ b ∈ packet X (k + 1)) ∧ γ.toFinsetOrder.lt a b)) :=
    fun {a b} ha hb ↦ by
      change (packetFlip σ hXσ).lt a b ↔ _
      rw [lt_packetFlip_iff, hspec.2.2 ha hb, hspec.2.2 hb ha]
  refine ⟨fun ⟨huJ, hvJ, huv⟩ ↦ (hlt_iff huJ hvJ).mp huv, fun h ↦ ?_⟩
  rcases h with ⟨huP, hvP, hvu⟩ | ⟨_, huv⟩
  · exact ⟨hvu.mem_right, hvu.mem_left,
      (hlt_iff hvu.mem_right hvu.mem_left).mpr (Or.inl ⟨huP, hvP, hvu⟩)⟩
  · exact ⟨huv.mem_left, huv.mem_right,
      (hlt_iff huv.mem_left huv.mem_right).mpr (Or.inr ⟨‹_›, huv⟩)⟩

@[simp] theorem lt_packetFlipPath_iff (γ : PathToSet V k J) {X : Finset α}
    (hX : X ∈ flippablePacketsPath γ) {u v : Finset α} :
    (packetFlipPath γ hX).lt u v ↔
      (u ∈ packet X (k + 1) ∧ v ∈ packet X (k + 1) ∧ γ.lt v u) ∨
        (¬ (u ∈ packet X (k + 1) ∧ v ∈ packet X (k + 1)) ∧ γ.lt u v) := by
  rw [PathToSet.lt_def, packetFlipPath_toFinsetOrder, lt_flipIntervalOrder_iff,
    ← PathToSet.lt_def, ← PathToSet.lt_def]

theorem pathToSet_toAdmOrderOn_packetFlipPath (γ : PathToSet V k J) {X : Finset α}
    (hX : X ∈ flippablePacketsPath γ) :
    pathToSet_toAdmOrderOn (packetFlipPath γ hX) =
      packetFlipOn (pathToSet_toAdmOrderOn γ)
        (mem_flippablePacketsOn.mpr (mem_flippablePacketsPath.mp hX)) := by
  apply AdmOrderOn.ext
  rw [pathToSet_toAdmOrderOn_toFinsetOrder, packetFlipPath_toFinsetOrder,
    packetFlipOn_toFinsetOrder]
  refine finsetOrder_eq_of_lt_iff fun u v ↦ ?_
  rw [lt_flipIntervalOrder_iff, lt_flipIntervalOrder_iff, pathToSet_toAdmOrderOn_toFinsetOrder]

theorem invSet_packetFlipPath (γ : PathToSet V k J) {X : Finset α}
    (hX : X ∈ flippablePacketsPath γ) :
    pathInvSet (packetFlipPath γ hX) = symmDiff (pathInvSet γ) {X} := by
  rw [← invSetOn_pathToSet_toAdmOrderOn, pathToSet_toAdmOrderOn_packetFlipPath,
    invSetOn_packetFlipOn (by omega : 1 ≤ k + 1), invSetOn_pathToSet_toAdmOrderOn]

theorem invSet_packetFlipPath_of_notMem (γ : PathToSet V k J) {X : Finset α}
    (hX : X ∈ flippablePacketsPath γ) (hnot : X ∉ pathInvSet γ) :
    pathInvSet (packetFlipPath γ hX) = insert X (pathInvSet γ) := by
  rw [invSet_packetFlipPath γ hX]
  ext Y; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  by_cases hYX : Y = X <;> simp [hYX, hnot]

theorem invSet_packetFlipPath_of_mem (γ : PathToSet V k J) {X : Finset α}
    (hX : X ∈ flippablePacketsPath γ) (hmem : X ∈ pathInvSet γ) :
    pathInvSet (packetFlipPath γ hX) = (pathInvSet γ).erase X := by
  rw [invSet_packetFlipPath γ hX]
  ext Y; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
  by_cases hYX : Y = X <;> simp [hYX, hmem]

theorem card_invSet_packetFlipPath_of_notMem (γ : PathToSet V k J) {X : Finset α}
    (hX : X ∈ flippablePacketsPath γ) (hnot : X ∉ pathInvSet γ) :
    (pathInvSet (packetFlipPath γ hX)).card = (pathInvSet γ).card + 1 := by
  rw [invSet_packetFlipPath_of_notMem γ hX hnot, Finset.card_insert_of_notMem hnot]

theorem card_invSet_packetFlipPath_of_mem (γ : PathToSet V k J) {X : Finset α}
    (hX : X ∈ flippablePacketsPath γ) (hmem : X ∈ pathInvSet γ) :
    (pathInvSet (packetFlipPath γ hX)).card = (pathInvSet γ).card - 1 := by
  rw [invSet_packetFlipPath_of_mem γ hX hmem, Finset.card_erase_of_mem hmem]

theorem packetFlipPath_mem_flippablePacketsPath (γ : PathToSet V k J) {X : Finset α}
    (hX : X ∈ flippablePacketsPath γ) : X ∈ flippablePacketsPath (packetFlipPath γ hX) := by
  refine mem_flippablePacketsPath.mpr ⟨(mem_flippablePacketsPath.mp hX).1, ?_⟩
  intro a b c ha hc hab hbc
  change (packetFlipPath γ hX).lt a b at hab
  change (packetFlipPath γ hX).lt b c at hbc
  rw [lt_packetFlipPath_iff] at hab hbc
  have hint := (mem_flippablePacketsPath.mp hX).2
  rcases hab with ⟨_, _, hba⟩ | ⟨hna, hab'⟩ <;> rcases hbc with ⟨_, _, hcb⟩ | ⟨hnc, hbc'⟩
  · assumption
  · exact absurd ha (fun h ↦ hnc ⟨‹_›, hc⟩)
  · exact absurd hc (fun h ↦ hna ⟨ha, ‹_›⟩)
  · exact hint ha hc hab' hbc'

theorem packetFlipPath_packetFlipPath (γ : PathToSet V k J) {X : Finset α}
    (hX : X ∈ flippablePacketsPath γ) :
    packetFlipPath (packetFlipPath γ hX) (packetFlipPath_mem_flippablePacketsPath γ hX) = γ := by
  apply PathToSet.toFinsetOrder_injective
  refine finsetOrder_eq_of_lt_iff fun u v ↦ ?_
  change (packetFlipPath (packetFlipPath γ hX)
    (packetFlipPath_mem_flippablePacketsPath γ hX)).lt u v ↔ γ.lt u v
  rw [lt_packetFlipPath_iff, lt_packetFlipPath_iff, lt_packetFlipPath_iff]
  by_cases hu : u ∈ packet X (k + 1) <;> by_cases hv : v ∈ packet X (k + 1)
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]

/-! ### Path Elementary Equivalence and `PathBruhatOrder` (`DGH:def:EquivPaths`,
`DGH:eqn:Bpaths`, `DGH:def:MSOrdPaths`) -/

/-- Single elementary equivalence between saturated paths from `∅` to `J`: interchanging two
adjacent `(k + 1)`-sets sharing no `(k + 1)`-packet. -/
@[expose] def PathElemEquivOne (γ₁ γ₂ : PathToSet V k J) : Prop :=
  ∃ pre suf a b, γ₁.toFinsetOrder.toList = pre ++ [a, b] ++ suf ∧
    γ₂.toFinsetOrder.toList = pre ++ [b, a] ++ suf ∧ ¬ SharePacket a b (k + 1)

theorem pathElemEquivOne_def (γ₁ γ₂ : PathToSet V k J) :
    PathElemEquivOne γ₁ γ₂ ↔
      ∃ pre suf a b, γ₁.toFinsetOrder.toList = pre ++ [a, b] ++ suf ∧
        γ₂.toFinsetOrder.toList = pre ++ [b, a] ++ suf ∧ ¬ SharePacket a b (k + 1) := Iff.rfl

theorem pathElemEquivOne_symm {γ₁ γ₂ : PathToSet V k J} (h : PathElemEquivOne γ₁ γ₂) :
    PathElemEquivOne γ₂ γ₁ :=
  let ⟨pre, suf, a, b, h1, h2, hns⟩ := h
  ⟨pre, suf, b, a, h2, h1, fun hs ↦ hns (sharePacket_symm hs)⟩

theorem pathInvSet_eq_of_pathElemEquivOne {γ₁ γ₂ : PathToSet V k J}
    (h : PathElemEquivOne γ₁ γ₂) : pathInvSet γ₁ = pathInvSet γ₂ := by
  obtain ⟨pre, suf, a, b, h1, h2, hns⟩ := h
  rw [← invSetOn_pathToSet_toAdmOrderOn γ₁, ← invSetOn_pathToSet_toAdmOrderOn γ₂]
  exact invSetOn_eq_of_elemEquivOneOn ⟨pre, suf, a, b, h1, h2, hns⟩

/-- Elementary equivalence generated by `PathElemEquivOne` on `PathToSet V k J`. -/
@[expose] def PathElemEquiv : PathToSet V k J → PathToSet V k J → Prop :=
  Relation.ReflTransGen PathElemEquivOne

theorem pathElemEquiv_def :
    @PathElemEquiv α _ V k _ J = Relation.ReflTransGen PathElemEquivOne := rfl

theorem pathElemEquiv_refl (γ : PathToSet V k J) : PathElemEquiv γ γ :=
  Relation.ReflTransGen.refl

theorem pathElemEquiv_symm {γ₁ γ₂ : PathToSet V k J} (h : PathElemEquiv γ₁ γ₂) :
    PathElemEquiv γ₂ γ₁ := by
  induction h with
  | refl => exact pathElemEquiv_refl _
  | tail _ hs ih => exact (Relation.ReflTransGen.single (pathElemEquivOne_symm hs)).trans ih

theorem pathElemEquiv_trans {γ₁ γ₂ γ₃ : PathToSet V k J}
    (h1 : PathElemEquiv γ₁ γ₂) (h2 : PathElemEquiv γ₂ γ₃) : PathElemEquiv γ₁ γ₃ :=
  Relation.ReflTransGen.trans h1 h2

theorem pathInvSet_eq_of_pathElemEquiv {γ₁ γ₂ : PathToSet V k J}
    (h : PathElemEquiv γ₁ γ₂) : pathInvSet γ₁ = pathInvSet γ₂ := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (pathInvSet_eq_of_pathElemEquivOne hs)

theorem elemEquivOn_of_pathElemEquiv {γ₁ γ₂ : PathToSet V k J} (h : PathElemEquiv γ₁ γ₂) :
    ElemEquivOn (pathToSet_toAdmOrderOn γ₁) (pathToSet_toAdmOrderOn γ₂) := by
  induction h with
  | refl => exact elemEquivOn_refl _
  | tail _ hs ih =>
    obtain ⟨pre, suf, a, b, h1, h2, hns⟩ := hs
    exact elemEquivOn_trans ih (Relation.ReflTransGen.single ⟨pre, suf, a, b, h1, h2, hns⟩)

end PathFlipsDefs

/-- Setoid of elementary equivalence on `PathToSet V k J`. -/
@[expose] def pathElemEquivSetoid (V : Finset α) (k : ℕ) [NeZero k]
    (J : Finset (Finset α)) : Setoid (PathToSet V k J) :=
  ⟨PathElemEquiv, ⟨pathElemEquiv_refl, pathElemEquiv_symm, pathElemEquiv_trans⟩⟩

/-- Quotient `B_k(∅ → J)` of saturated paths from `∅` to `J` modulo elementary equivalence. -/
@[expose] def PathBruhatOrder (V : Finset α) (k : ℕ) [NeZero k]
    (J : Finset (Finset α)) : Type _ :=
  Quotient (pathElemEquivSetoid V k J)

section PathBruhatOrderAPI

variable {V : Finset α} {k : ℕ} [NeZero k] {J : Finset (Finset α)}

/-- Inversion set descended to `PathBruhatOrder V k J`. -/
noncomputable def pathInvSetQ : PathBruhatOrder V k J → Finset (Finset α) :=
  Quotient.lift pathInvSet (fun _ _ (h : PathElemEquiv _ _) ↦ pathInvSet_eq_of_pathElemEquiv h)

@[simp] theorem pathInvSetQ_mk (γ : PathToSet V k J) :
    pathInvSetQ (Quotient.mk (pathElemEquivSetoid V k J) γ) = pathInvSet γ := by
  dsimp only [pathInvSetQ]; exact Quotient.lift_mk _ _ γ

theorem pathInvSetQ_subset (r : PathBruhatOrder V k J) :
    pathInvSetQ r ⊆ V.powersetCard (k + 2) :=
  Quotient.inductionOn r pathInvSet_subset

theorem suffixPackets_subset_pathInvSetQ (r : PathBruhatOrder V k J) :
    suffixPackets V (k + 1) J ⊆ pathInvSetQ r :=
  Quotient.inductionOn r suffixPackets_subset_pathInvSet

theorem pathInvSetQ_subset_union_full (r : PathBruhatOrder V k J) :
    pathInvSetQ r ⊆ suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J :=
  Quotient.inductionOn r pathInvSet_subset_union_full

theorem disjoint_prefixPackets_pathInvSetQ (r : PathBruhatOrder V k J) :
    Disjoint (prefixPackets V (k + 1) J) (pathInvSetQ r) :=
  Quotient.inductionOn r disjoint_prefixPackets_pathInvSet

/-- Full packets of `J` flippable in some representative of `r : PathBruhatOrder V k J`. -/
noncomputable def flippablePacketsPathQ (r : PathBruhatOrder V k J) : Finset (Finset α) := by
  classical exact (fullPackets V (k + 1) J).filter fun X ↦
    ∃ γ : PathToSet V k J,
      Quotient.mk (pathElemEquivSetoid V k J) γ = r ∧ X ∈ flippablePacketsPath γ

theorem mem_flippablePacketsPathQ {r : PathBruhatOrder V k J} {X : Finset α} :
    X ∈ flippablePacketsPathQ r ↔ ∃ γ : PathToSet V k J,
      Quotient.mk (pathElemEquivSetoid V k J) γ = r ∧ X ∈ flippablePacketsPath γ := by
  classical simp only [flippablePacketsPathQ, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨_, _, hX⟩; exact (mem_flippablePacketsPath.mp hX).1

/-- Well-defined packet flip on `PathBruhatOrder V k J`. -/
noncomputable def packetFlipPathQ (r : PathBruhatOrder V k J) {X : Finset α}
    (hX : X ∈ flippablePacketsPathQ r) : PathBruhatOrder V k J :=
  let h := mem_flippablePacketsPathQ.mp hX
  Quotient.mk (pathElemEquivSetoid V k J) (packetFlipPath h.choose h.choose_spec.2)

@[simp] theorem pathInvSetQ_packetFlipPathQ (r : PathBruhatOrder V k J) {X : Finset α}
    (hX : X ∈ flippablePacketsPathQ r) :
    pathInvSetQ (packetFlipPathQ r hX) = symmDiff (pathInvSetQ r) {X} := by
  induction r using Quotient.inductionOn with | h γ =>
    dsimp only [packetFlipPathQ]; have h := mem_flippablePacketsPathQ.mp hX
    have hinv : pathInvSet h.choose = pathInvSet γ := by
      simpa [pathInvSetQ_mk] using congrArg pathInvSetQ h.choose_spec.1
    rw [pathInvSetQ_mk, invSet_packetFlipPath _ h.choose_spec.2, hinv, pathInvSetQ_mk]

/-- Single upward packet flip `r ↗_X r'` in `PathBruhatOrder V k J`. -/
@[expose] def PathUpwardFlip (r : PathBruhatOrder V k J) (X : Finset α)
    (r' : PathBruhatOrder V k J) : Prop :=
  ∃ (γ : PathToSet V k J) (hX : X ∈ flippablePacketsPath γ),
    Quotient.mk (pathElemEquivSetoid V k J) γ = r ∧ X ∉ pathInvSet γ ∧
      r' = Quotient.mk (pathElemEquivSetoid V k J) (packetFlipPath γ hX)

theorem pathUpwardFlip_def (r : PathBruhatOrder V k J) (X : Finset α)
    (r' : PathBruhatOrder V k J) :
    PathUpwardFlip r X r' ↔
      ∃ (γ : PathToSet V k J) (hX : X ∈ flippablePacketsPath γ),
        Quotient.mk (pathElemEquivSetoid V k J) γ = r ∧ X ∉ pathInvSet γ ∧
          r' = Quotient.mk (pathElemEquivSetoid V k J) (packetFlipPath γ hX) := Iff.rfl

theorem pathUpwardFlip_invSetQ {r r' : PathBruhatOrder V k J} {X : Finset α}
    (h : PathUpwardFlip r X r') :
    X ∈ fullPackets V (k + 1) J ∧ X ∉ pathInvSetQ r ∧
      pathInvSetQ r' = insert X (pathInvSetQ r) := by
  obtain ⟨γ, hX, rfl, hnot, rfl⟩ := h
  refine ⟨(mem_flippablePacketsPath.mp hX).1, hnot, ?_⟩
  rw [pathInvSetQ_mk, pathInvSetQ_mk, invSet_packetFlipPath γ hX]
  ext Y; by_cases hYX : Y = X <;> simp [Finset.mem_symmDiff, hYX, hnot]

theorem pathUpwardFlip_card_invSetQ {r r' : PathBruhatOrder V k J} {X : Finset α}
    (h : PathUpwardFlip r X r') : (pathInvSetQ r').card = (pathInvSetQ r).card + 1 := by
  obtain ⟨_, hnot, heq⟩ := pathUpwardFlip_invSetQ h
  rw [heq, Finset.card_insert_of_notMem hnot]

/-- The Manin--Schechtman partial order `≤_{MS}` on `PathBruhatOrder V k J`. -/
@[expose] def PathManinSchechtmanLE (r r' : PathBruhatOrder V k J) : Prop :=
  Relation.ReflTransGen (fun a b ↦ ∃ X, PathUpwardFlip a X b) r r'

theorem pathManinSchechtmanLE_def (r r' : PathBruhatOrder V k J) :
    PathManinSchechtmanLE r r' ↔
      Relation.ReflTransGen (fun a b ↦ ∃ X, PathUpwardFlip a X b) r r' := Iff.rfl

theorem pathManinSchechtmanLE_refl (r : PathBruhatOrder V k J) :
    PathManinSchechtmanLE r r := Relation.ReflTransGen.refl

theorem pathManinSchechtmanLE_trans {r₁ r₂ r₃ : PathBruhatOrder V k J}
    (h1 : PathManinSchechtmanLE r₁ r₂) (h2 : PathManinSchechtmanLE r₂ r₃) :
    PathManinSchechtmanLE r₁ r₃ := Relation.ReflTransGen.trans h1 h2

theorem pathInvSetQ_subset_of_le {r r' : PathBruhatOrder V k J}
    (h : PathManinSchechtmanLE r r') : pathInvSetQ r ⊆ pathInvSetQ r' := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | tail _ hs ih =>
    obtain ⟨X, hX⟩ := hs
    exact ih.trans ((pathUpwardFlip_invSetQ hX).2.2 ▸ Finset.subset_insert _ _)

theorem card_pathInvSetQ_le_of_le {r r' : PathBruhatOrder V k J}
    (h : PathManinSchechtmanLE r r') : (pathInvSetQ r).card ≤ (pathInvSetQ r').card :=
  Finset.card_le_card (pathInvSetQ_subset_of_le h)

/-- Partial order on `PathBruhatOrder V k J` ordered by `PathManinSchechtmanLE`. -/
instance instPartialOrderPathBruhatOrder : PartialOrder (PathBruhatOrder V k J) where
  le := PathManinSchechtmanLE
  le_refl := pathManinSchechtmanLE_refl
  le_trans _ _ _ := pathManinSchechtmanLE_trans
  le_antisymm _ _ h1 h2 := by
    rcases Relation.ReflTransGen.cases_head h1 with rfl | ⟨_, ⟨_, hX⟩, hb⟩
    · rfl
    · exfalso; have := pathUpwardFlip_card_invSetQ hX
      have := card_pathInvSetQ_le_of_le hb
      have := card_pathInvSetQ_le_of_le h2; omega

@[simp] theorem le_pathBruhatOrder_iff {r r' : PathBruhatOrder V k J} :
    r ≤ r' ↔ PathManinSchechtmanLE r r' := Iff.rfl

end PathBruhatOrderAPI

end PathFlipsCore

end Papers.arxiv_2105_15181
