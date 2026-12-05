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

public import Papers.arxiv_2105_15181.AdmOrderDefs

/-!
# Quotient of Admissible `J`-Orders and Inversion-Set Realizability (`arXiv:2105.15181v1`)

Formalization of elementary equivalence on admissible `J`-orders, the second higher Bruhat order
`AdmOrderOnQ` / `SecondBruhatOrder`, packet segmentations, and realizability of `invSetOn ρ` from
Daniel Hothem, *Extending Higher Bruhat Orders to non-longest words in $S_n$*
(`arXiv:2105.15181v1`, §3):

* `ElemEquivOneOn`, `ElemEquivOn`, `admOrderOnSetoid`, `AdmOrderOnQ`, `SecondBruhatOrder`
* `invSetOnQ`, `elemEquivOn_iff_invSetOn_eq`, `invSetOnQ_injective`
* `flippablePacketsOnQ`, `packetFlipOnQ`, `UpwardFlipOn`, `ManinSchechtmanLEOn`, and
  `instPartialOrderAdmOrderOnQ`
* `suffixPackets_realizable_and_disjoint_full_empty`, `prefixPackets_realizable_of_realizable`,
  `packet_four_segmentations`, `forbidden_four_segmentations`, and `invSetOn_isRealizable`

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_15181

open HigherBruhat

section AdmOrderQuotientSection

variable {α : Type*} [LinearOrder α]
variable {V : Finset α} {m : ℕ} {J : Finset (Finset α)}

/-! ### Elementary Equivalence and Quotient `AdmOrderOnQ` -/

/-- Single elementary equivalence between admissible `J`-orders. -/
@[expose] def ElemEquivOneOn (ρ₁ ρ₂ : AdmOrderOn V m J) : Prop :=
  ∃ pre suf a b, ρ₁.toFinsetOrder.toList = pre ++ [a, b] ++ suf ∧
    ρ₂.toFinsetOrder.toList = pre ++ [b, a] ++ suf ∧ ¬ SharePacket a b m

theorem elemEquivOneOn_symm {ρ₁ ρ₂ : AdmOrderOn V m J} (h : ElemEquivOneOn ρ₁ ρ₂) :
    ElemEquivOneOn ρ₂ ρ₁ :=
  let ⟨pre, suf, a, b, h1, h2, hns⟩ := h
  ⟨pre, suf, b, a, h2, h1, fun hs ↦ hns (sharePacket_symm hs)⟩

theorem invSetOn_eq_of_elemEquivOneOn {ρ₁ ρ₂ : AdmOrderOn V m J} (h : ElemEquivOneOn ρ₁ ρ₂) :
    invSetOn ρ₁ = invSetOn ρ₂ := by
  obtain ⟨pre, suf, a, b, h1, h2, hns⟩ := h
  have h2' : ρ₂.toFinsetOrder = ρ₁.toFinsetOrder.swapAdj h1 := FinsetOrder.ext h2
  ext X; simp only [mem_invSetOn]; refine or_congr_left (and_congr_right fun hXF ↦ ?_)
  have hlt : ∀ {u v}, u ∈ packet X m → v ∈ packet X m → (ρ₂.lt u v ↔ ρ₁.lt u v) :=
    fun {u v} hu hv ↦ by
      change ρ₂.toFinsetOrder.lt u v ↔ ρ₁.toFinsetOrder.lt u v
      rw [h2', ρ₁.toFinsetOrder.lt_swapAdj_iff h1]
      have hXc := (Finset.mem_powersetCard.mp (mem_fullPackets.mp hXF).1).2
      have h1n : ¬ (u = a ∧ v = b) := fun ⟨rfl, rfl⟩ ↦ hns ⟨X, hXc, hu, hv⟩
      have h2n : ¬ (u = b ∧ v = a) := fun ⟨rfl, rfl⟩ ↦ hns ⟨X, hXc, hv, hu⟩; tauto
  exact ⟨fun h _ _ hu hv hab ↦ (hlt hv hu).mpr (h hu hv hab),
    fun h _ _ hu hv hab ↦ (hlt hv hu).mp (h hu hv hab)⟩

/-- Elementary equivalence on `AdmOrderOn V m J`. -/
@[expose] def ElemEquivOn : AdmOrderOn V m J → AdmOrderOn V m J → Prop :=
  Relation.ReflTransGen ElemEquivOneOn

theorem elemEquivOn_refl (ρ : AdmOrderOn V m J) : ElemEquivOn ρ ρ := Relation.ReflTransGen.refl

theorem elemEquivOn_symm {ρ₁ ρ₂ : AdmOrderOn V m J} (h : ElemEquivOn ρ₁ ρ₂) :
    ElemEquivOn ρ₂ ρ₁ := by
  induction h with
  | refl => exact elemEquivOn_refl _
  | tail _ hs ih => exact (Relation.ReflTransGen.single (elemEquivOneOn_symm hs)).trans ih

theorem elemEquivOn_trans {ρ₁ ρ₂ ρ₃ : AdmOrderOn V m J} (h1 : ElemEquivOn ρ₁ ρ₂)
    (h2 : ElemEquivOn ρ₂ ρ₃) : ElemEquivOn ρ₁ ρ₃ := Relation.ReflTransGen.trans h1 h2

theorem invSetOn_eq_of_elemEquivOn {ρ₁ ρ₂ : AdmOrderOn V m J} (h : ElemEquivOn ρ₁ ρ₂) :
    invSetOn ρ₁ = invSetOn ρ₂ := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (invSetOn_eq_of_elemEquivOneOn hs)

/-- Setoid of elementary equivalence on `AdmOrderOn V m J`. -/
@[expose] def admOrderOnSetoid (V : Finset α) (m : ℕ) (J : Finset (Finset α)) :
    Setoid (AdmOrderOn V m J) :=
  ⟨ElemEquivOn, ⟨elemEquivOn_refl, elemEquivOn_symm, elemEquivOn_trans⟩⟩

/-- Quotient of admissible `m`-orders on `J` modulo elementary equivalence. -/
@[expose] def AdmOrderOnQ (V : Finset α) (m : ℕ) (J : Finset (Finset α)) : Type _ :=
  Quotient (admOrderOnSetoid V m J)

/-- The `m`-th Bruhat order of `J` in terms of admissible `J`-orders (`B_J(V, m)`). -/
abbrev SecondBruhatOrder (V : Finset α) (m : ℕ) (J : Finset (Finset α)) : Type _ :=
  AdmOrderOnQ V m J

/-- Inversion set descended to `AdmOrderOnQ V m J`. -/
noncomputable def invSetOnQ : AdmOrderOnQ V m J → Finset (Finset α) :=
  Quotient.lift invSetOn (fun _ _ (h : ElemEquivOn _ _) ↦ invSetOn_eq_of_elemEquivOn h)

@[simp] theorem invSetOnQ_mk (ρ : AdmOrderOn V m J) :
    invSetOnQ (Quotient.mk (admOrderOnSetoid V m J) ρ) = invSetOn ρ := by
  dsimp only [invSetOnQ]; exact Quotient.lift_mk _ _ ρ

theorem invSetOnQ_subset (r : AdmOrderOnQ V m J) : invSetOnQ r ⊆ V.powersetCard (m + 1) :=
  Quotient.inductionOn r invSetOn_subset

theorem suffixPackets_subset_invSetOnQ (r : AdmOrderOnQ V m J) :
    suffixPackets V m J ⊆ invSetOnQ r := Quotient.inductionOn r suffixPackets_subset_invSetOn

theorem invSetOnQ_subset_union_full (r : AdmOrderOnQ V m J) :
    invSetOnQ r ⊆ suffixPackets V m J ∪ fullPackets V m J :=
  Quotient.inductionOn r invSetOn_subset_union_full

theorem disjoint_prefixPackets_invSetOnQ (r : AdmOrderOnQ V m J) :
    Disjoint (prefixPackets V m J) (invSetOnQ r) :=
  Quotient.inductionOn r disjoint_prefixPackets_invSetOn

private lemma exists_admOrderOn_of_swapEquiv {f₁ f₂ : FinsetOrder J} (h : SwapEquiv m f₁ f₂) :
    ∀ ρ₁ : AdmOrderOn V m J, ρ₁.toFinsetOrder = f₁ →
      ∃ ρ₂ : AdmOrderOn V m J, ElemEquivOn ρ₁ ρ₂ ∧ ρ₂.toFinsetOrder = f₂ := by
  induction h with
  | refl => intro ρ₁ h1; exact ⟨ρ₁, elemEquivOn_refl _, h1⟩
  | @tail _ _ _ hbc ih =>
    intro ρ₁ h1; obtain ⟨ρb, heq, hgb⟩ := ih ρ₁ h1
    obtain ⟨pre, suf, x, y, hb, hc, hns⟩ := swapStep_iff.mp hbc
    have hsp : ρb.toFinsetOrder.toList = pre ++ [x, y] ++ suf :=
      (congrArg FinsetOrder.toList hgb).trans hb
    exact ⟨ρb.swapAdj hsp hns, elemEquivOn_trans heq
      (Relation.ReflTransGen.single ⟨pre, suf, x, y, hsp, rfl, hns⟩), FinsetOrder.ext hc.symm⟩

private lemma lt_iff_of_full_packet_on (hm : 1 ≤ m) (ρ : AdmOrderOn V m J) {X a b : Finset α}
    (hXF : X ∈ fullPackets V m J) (ha : a ∈ packet X m) (hb : b ∈ packet X m) (hne : a ≠ b) :
    ρ.lt a b ↔ if X ∈ invSetOn ρ then lexLt b a else lexLt a b := by
  by_cases hmem : X ∈ invSetOn ρ <;> simp only [hmem, ↓reduceIte]
  · have ha' := (mem_invSetOn_full_iff hXF).mp hmem
    rcases lexLt_trichotomous b a with h | rfl | h
    · exact iff_of_true (ha' hb ha h) h
    · exact absurd rfl hne
    · exact iff_of_false (ρ.lt_asymm (ha' ha hb h)) (lexLt_asymm h)
  · have hl' := (not_mem_invSetOn_full_iff hm hXF).mp hmem
    rcases lexLt_trichotomous a b with h | rfl | h
    · exact iff_of_true (hl' ha hb h) h
    · exact absurd rfl hne
    · exact iff_of_false (ρ.lt_asymm (hl' hb ha h)) (lexLt_asymm h)

private lemma lt_iff_of_sharePacket_on (hm : 1 ≤ m) (hJsub : J ⊆ V.powersetCard m)
    (hJ : IsRealizable V m J) (ρ₁ ρ₂ : AdmOrderOn V m J)
    (hinv : ∀ W ∈ fullPackets V m J, W ∈ invSetOn ρ₁ ↔ W ∈ invSetOn ρ₂) :
    ∀ ⦃a b : Finset α⦄, a ∈ J → b ∈ J → SharePacket a b m → (ρ₁.lt a b ↔ ρ₂.lt a b) := by
  intro a b haJ hbJ ⟨X, hXc, haX, hbX⟩
  by_cases hab : a = b
  · subst hab; simp [ρ₁.lt_irrefl, ρ₂.lt_irrefl]
  have hXv := mem_powersetCard_of_packet_ne hXc (hJsub haJ) (hJsub hbJ) hab haX hbX
  rcases packet_mem_cases hJ hXv with hXp | hXs | hXF | hX0
  · rcases lexLt_trichotomous a b with h | rfl | h
    · exact ⟨fun _ ↦ ρ₂.admissible.2.1 X hXp haX haJ hbX hbJ h,
        fun _ ↦ ρ₁.admissible.2.1 X hXp haX haJ hbX hbJ h⟩
    · exact absurd rfl hab
    · exact iff_of_false (ρ₁.lt_asymm (ρ₁.admissible.2.1 X hXp hbX hbJ haX haJ h))
        (ρ₂.lt_asymm (ρ₂.admissible.2.1 X hXp hbX hbJ haX haJ h))
  · rcases lexLt_trichotomous b a with h | rfl | h
    · exact ⟨fun _ ↦ ρ₂.admissible.1 X hXs hbX hbJ haX haJ h,
        fun _ ↦ ρ₁.admissible.1 X hXs hbX hbJ haX haJ h⟩
    · exact absurd rfl hab
    · exact iff_of_false (ρ₁.lt_asymm (ρ₁.admissible.1 X hXs haX haJ hbX hbJ h))
        (ρ₂.lt_asymm (ρ₂.admissible.1 X hXs haX haJ hbX hbJ h))
  · rw [lt_iff_of_full_packet_on hm ρ₁ hXF haX hbX hab,
      lt_iff_of_full_packet_on hm ρ₂ hXF haX hbX hab]; simp only [hinv X hXF]
  · exact absurd haJ (Finset.disjoint_left.mp (mem_emptyPackets.mp hX0).2 haX)

theorem elemEquivOn_iff_invSetOn_eq (hm : 1 ≤ m) (hJsub : J ⊆ V.powersetCard m)
    (hJ : IsRealizable V m J) {ρ₁ ρ₂ : AdmOrderOn V m J} :
    ElemEquivOn ρ₁ ρ₂ ↔ invSetOn ρ₁ = invSetOn ρ₂ := by
  refine ⟨invSetOn_eq_of_elemEquivOn, fun hinv ↦ ?_⟩
  obtain ⟨ρ₂', heq, hto⟩ := exists_admOrderOn_of_swapEquiv
    (swapEquiv_of_sharePacket
      (lt_iff_of_sharePacket_on hm hJsub hJ ρ₁ ρ₂ (fun _ _ ↦ by rw [hinv])))
    ρ₁ rfl
  rwa [AdmOrderOn.ext hto] at heq

theorem invSetOnQ_injective (hm : 1 ≤ m) (hJsub : J ⊆ V.powersetCard m)
    (hJ : IsRealizable V m J) : Function.Injective (invSetOnQ (V := V) (m := m) (J := J)) :=
  fun r₁ r₂ heq ↦ Quotient.inductionOn₂ r₁ r₂
    (fun _ _ h ↦ Quotient.sound ((elemEquivOn_iff_invSetOn_eq hm hJsub hJ).mpr h)) heq

/-- Full packets flippable in at least one representative of `r : AdmOrderOnQ V m J`. -/
noncomputable def flippablePacketsOnQ (r : AdmOrderOnQ V m J) : Finset (Finset α) := by
  classical exact (fullPackets V m J).filter fun X ↦
    ∃ ρ : AdmOrderOn V m J, Quotient.mk (admOrderOnSetoid V m J) ρ = r ∧ X ∈ flippablePacketsOn ρ

theorem mem_flippablePacketsOnQ {r : AdmOrderOnQ V m J} {X : Finset α} :
    X ∈ flippablePacketsOnQ r ↔ ∃ ρ : AdmOrderOn V m J,
      Quotient.mk (admOrderOnSetoid V m J) ρ = r ∧ X ∈ flippablePacketsOn ρ := by
  classical simp only [flippablePacketsOnQ, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨_, _, hX⟩; exact (mem_flippablePacketsOn.mp hX).1

/-- Well-defined packet flip on `AdmOrderOnQ V m J`. -/
noncomputable def packetFlipOnQ (r : AdmOrderOnQ V m J) {X : Finset α}
    (hX : X ∈ flippablePacketsOnQ r) : AdmOrderOnQ V m J :=
  let h := mem_flippablePacketsOnQ.mp hX
  Quotient.mk (admOrderOnSetoid V m J) (packetFlipOn h.choose h.choose_spec.2)

@[simp] theorem invSetOnQ_packetFlipOnQ (hm : 1 ≤ m) (r : AdmOrderOnQ V m J) {X : Finset α}
    (hX : X ∈ flippablePacketsOnQ r) :
    invSetOnQ (packetFlipOnQ r hX) = symmDiff (invSetOnQ r) {X} := by
  induction r using Quotient.inductionOn with | h ρ =>
    dsimp only [packetFlipOnQ]; have h := mem_flippablePacketsOnQ.mp hX
    have hinv : invSetOn h.choose = invSetOn ρ := by
      simpa [invSetOnQ_mk] using congrArg invSetOnQ h.choose_spec.1
    rw [invSetOnQ_mk, invSetOn_packetFlipOn hm _ h.choose_spec.2, hinv, invSetOnQ_mk]

/-- Single upward packet flip `r ↗_X r'` in `AdmOrderOnQ V m J`. -/
@[expose] def UpwardFlipOn (r : AdmOrderOnQ V m J) (X : Finset α)
    (r' : AdmOrderOnQ V m J) : Prop :=
  ∃ (ρ : AdmOrderOn V m J) (hX : X ∈ flippablePacketsOn ρ),
    Quotient.mk (admOrderOnSetoid V m J) ρ = r ∧ X ∉ invSetOn ρ ∧
      r' = Quotient.mk (admOrderOnSetoid V m J) (packetFlipOn ρ hX)

theorem upwardFlipOn_invSetOnQ (hm : 1 ≤ m) {r r' : AdmOrderOnQ V m J} {X : Finset α}
    (h : UpwardFlipOn r X r') :
    X ∈ fullPackets V m J ∧ X ∉ invSetOnQ r ∧ invSetOnQ r' = insert X (invSetOnQ r) := by
  obtain ⟨ρ, hX, rfl, hnot, rfl⟩ := h; refine ⟨(mem_flippablePacketsOn.mp hX).1, hnot, ?_⟩
  rw [invSetOnQ_mk, invSetOnQ_mk, invSetOn_packetFlipOn hm ρ hX]
  ext Y; by_cases hYX : Y = X <;> simp [Finset.mem_symmDiff, hYX, hnot]

theorem upwardFlipOn_card_invSetOnQ (hm : 1 ≤ m) {r r' : AdmOrderOnQ V m J} {X : Finset α}
    (h : UpwardFlipOn r X r') : (invSetOnQ r').card = (invSetOnQ r).card + 1 := by
  obtain ⟨_, hnot, heq⟩ := upwardFlipOn_invSetOnQ hm h
  rw [heq, Finset.card_insert_of_notMem hnot]

/-- The Manin--Schechtman partial order `≤_{MS}` on `AdmOrderOnQ V m J`. -/
@[expose] def ManinSchechtmanLEOn (r r' : AdmOrderOnQ V m J) : Prop :=
  Relation.ReflTransGen (fun a b ↦ ∃ X, UpwardFlipOn a X b) r r'

theorem invSetOnQ_subset_of_le (hm : 1 ≤ m) {r r' : AdmOrderOnQ V m J}
    (h : ManinSchechtmanLEOn r r') : invSetOnQ r ⊆ invSetOnQ r' := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | tail _ hs ih =>
    obtain ⟨X, hX⟩ := hs
    exact ih.trans ((upwardFlipOn_invSetOnQ hm hX).2.2 ▸ Finset.subset_insert _ _)

/-- Partial order on `AdmOrderOnQ V m J` (`[NeZero m]`) ordered by `ManinSchechtmanLEOn`. -/
instance instPartialOrderAdmOrderOnQ [NeZero m] : PartialOrder (AdmOrderOnQ V m J) where
  le := ManinSchechtmanLEOn
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm r₁ r₂ h1 h2 := by
    have hm := Nat.pos_of_ne_zero (NeZero.ne m)
    rcases Relation.ReflTransGen.cases_head h1 with rfl | ⟨_, ⟨_, hX⟩, hb⟩
    · rfl
    · exfalso; have := upwardFlipOn_card_invSetOnQ hm hX
      have := Finset.card_le_card (invSetOnQ_subset_of_le hm hb)
      have := Finset.card_le_card (invSetOnQ_subset_of_le hm h2); omega

@[simp] theorem le_admOrderOnQ_iff [NeZero m] {r r' : AdmOrderOnQ V m J} :
    r ≤ r' ↔ ManinSchechtmanLEOn r r' := Iff.rfl

/-! ### Packet Realizability, Segmentations, and Inversion-Set Realizability -/

theorem suffixPackets_realizable_and_disjoint_full_empty (hJ : IsRealizable V m J) :
    IsRealizable V (m + 1) (suffixPackets V m J) ∧ ∀ X ∈ V.powersetCard (m + 2),
      Disjoint (packet X (m + 1)) (fullPackets V m J) ∨
        Disjoint (packet X (m + 1)) (emptyPackets V m J) :=
  ⟨suffixPackets_isRealizable hJ, fun _ hX ↦ disjoint_fullPackets_emptyPackets hX⟩

theorem prefixPackets_realizable_of_realizable (hJ : IsRealizable V m J) :
    IsRealizable V (m + 1) (prefixPackets V m J) := prefixPackets_isRealizable hJ

/-- Explicit four-way segmentation classification for any `(m + 1)`-packet relative to `J`. -/
theorem packet_four_segmentations (hJ : IsRealizable V m J) {X : Finset α}
    (hX : X ∈ V.powersetCard (m + 2)) :
    let P := packet X (m + 1)
    (Disjoint P (emptyPackets V m J) ∧
      ((∀ u ∈ P ∩ suffixPackets V m J, ∀ v ∈ P ∩ fullPackets V m J, lexLt u v) ∧
       (∀ u ∈ P ∩ fullPackets V m J, ∀ v ∈ P ∩ prefixPackets V m J, lexLt u v) ∧
       (∀ u ∈ P ∩ suffixPackets V m J, ∀ v ∈ P ∩ prefixPackets V m J, lexLt u v))) ∨
    (Disjoint P (emptyPackets V m J) ∧
      ((∀ u ∈ P ∩ prefixPackets V m J, ∀ v ∈ P ∩ fullPackets V m J, lexLt u v) ∧
       (∀ u ∈ P ∩ fullPackets V m J, ∀ v ∈ P ∩ suffixPackets V m J, lexLt u v) ∧
       (∀ u ∈ P ∩ prefixPackets V m J, ∀ v ∈ P ∩ suffixPackets V m J, lexLt u v))) ∨
    (Disjoint P (fullPackets V m J) ∧
      ((∀ u ∈ P ∩ suffixPackets V m J, ∀ v ∈ P ∩ emptyPackets V m J, lexLt u v) ∧
       (∀ u ∈ P ∩ emptyPackets V m J, ∀ v ∈ P ∩ prefixPackets V m J, lexLt u v) ∧
       (∀ u ∈ P ∩ suffixPackets V m J, ∀ v ∈ P ∩ prefixPackets V m J, lexLt u v))) ∨
    (Disjoint P (fullPackets V m J) ∧
      ((∀ u ∈ P ∩ prefixPackets V m J, ∀ v ∈ P ∩ emptyPackets V m J, lexLt u v) ∧
       (∀ u ∈ P ∩ emptyPackets V m J, ∀ v ∈ P ∩ suffixPackets V m J, lexLt u v) ∧
       (∀ u ∈ P ∩ prefixPackets V m J, ∀ v ∈ P ∩ suffixPackets V m J, lexLt u v))) := by
  intro P; obtain ⟨hFE, hord⟩ := packet_segmentation hJ hX
  have ord_of : ∀ {A B : Finset (Finset α)}, Disjoint A B →
      IsLexPrefix P A ∨ IsLexSuffix P B → (∀ u ∈ P ∩ A, ∀ v ∈ P ∩ B, lexLt u v) :=
    fun {A B} hAB hps u hu v hv ↦ by
      rw [Finset.mem_inter] at hu hv
      rcases lexLt_trichotomous u v with h | rfl | h
      · exact h
      · exact absurd hv.2 (Finset.disjoint_left.mp hAB hu.2)
      · exact absurd hv.2 (hps.elim (fun hp ↦ Finset.disjoint_left.mp hAB (hp hv.1 hu.1 h hu.2))
          (fun hs hB ↦ Finset.disjoint_left.mp hAB hu.2 (hs hv.1 hu.1 h hB)))
  rcases hFE with h0 | hF <;> rcases hord with ⟨hsp, hps⟩ | ⟨hpp, hss⟩
  · exact Or.inl ⟨h0, ord_of (disjoint_full_suffix V m J).symm (Or.inl hsp),
      ord_of (disjoint_full_prefix V m J) (Or.inr hps),
      ord_of (disjoint_prefix_suffix V m J).symm (Or.inl hsp)⟩
  · exact Or.inr (Or.inl ⟨h0, ord_of (disjoint_full_prefix V m J).symm (Or.inl hpp),
      ord_of (disjoint_full_suffix V m J) (Or.inr hss),
      ord_of (disjoint_prefix_suffix V m J) (Or.inl hpp)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hF, ord_of (disjoint_empty_suffix V m J).symm (Or.inl hsp),
      ord_of (disjoint_empty_prefix V m J) (Or.inr hps),
      ord_of (disjoint_prefix_suffix V m J).symm (Or.inl hsp)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hF, ord_of (disjoint_empty_prefix V m J).symm (Or.inl hpp),
      ord_of (disjoint_empty_suffix V m J) (Or.inr hss),
      ord_of (disjoint_prefix_suffix V m J) (Or.inl hpp)⟩))

/-- All four forbidden two-piece segmentations of an `(m + 1)`-packet relative to `J`. -/
theorem forbidden_four_segmentations {X : Finset α} (hX : X ∈ V.powersetCard (m + 2)) :
    (¬ (packet X (m + 1) ⊆ fullPackets V m J ∪ suffixPackets V m J ∧
        (packet X (m + 1) ∩ fullPackets V m J).Nonempty ∧
        (packet X (m + 1) ∩ suffixPackets V m J).Nonempty ∧
        ∀ u ∈ packet X (m + 1) ∩ fullPackets V m J,
          ∀ v ∈ packet X (m + 1) ∩ suffixPackets V m J, lexLt u v)) ∧
    (¬ (packet X (m + 1) ⊆ prefixPackets V m J ∪ fullPackets V m J ∧
        (packet X (m + 1) ∩ prefixPackets V m J).Nonempty ∧
        (packet X (m + 1) ∩ fullPackets V m J).Nonempty ∧
        ∀ u ∈ packet X (m + 1) ∩ prefixPackets V m J,
          ∀ v ∈ packet X (m + 1) ∩ fullPackets V m J, lexLt u v)) ∧
    (¬ (packet X (m + 1) ⊆ suffixPackets V m J ∪ emptyPackets V m J ∧
        (packet X (m + 1) ∩ suffixPackets V m J).Nonempty ∧
        (packet X (m + 1) ∩ emptyPackets V m J).Nonempty ∧
        ∀ u ∈ packet X (m + 1) ∩ suffixPackets V m J,
          ∀ v ∈ packet X (m + 1) ∩ emptyPackets V m J, lexLt u v)) ∧
    (¬ (packet X (m + 1) ⊆ emptyPackets V m J ∪ prefixPackets V m J ∧
        (packet X (m + 1) ∩ emptyPackets V m J).Nonempty ∧
        (packet X (m + 1) ∩ prefixPackets V m J).Nonempty ∧
        ∀ u ∈ packet X (m + 1) ∩ emptyPackets V m J,
          ∀ v ∈ packet X (m + 1) ∩ prefixPackets V m J, lexLt u v)) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ forbidden_seg_full_suffix hX h1 h2 h3 h4,
   fun ⟨h1, h2, h3, h4⟩ ↦ forbidden_seg_prefix_full hX h1 h2 h3 h4,
   fun ⟨h1, h2, h3, h4⟩ ↦ forbidden_seg_suffix_empty hX h1 h2 h3 h4,
   fun ⟨h1, h2, h3, h4⟩ ↦ forbidden_seg_empty_prefix hX h1 h2 h3 h4⟩

/-- Inversion set of every admissible `J`-order (`1 ≤ m`, `J` realizable) is realizable. -/
theorem invSetOn_isRealizable (hm : 1 ≤ m) (hJ : IsRealizable V m J) (ρ : AdmOrderOn V m J) :
    IsRealizable V (m + 1) (invSetOn ρ) := by
  rw [isRealizable_iff_convex]; intro K hK A B C hA hB hC hAB hBC
  have hKc : K.card = m + 2 := (Finset.mem_powersetCard.mp hK).2
  obtain ⟨c, hc, rfl⟩ := eq_erase_of_mem_packet hKc hA
  obtain ⟨b, hb, rfl⟩ := eq_erase_of_mem_packet hKc hB
  obtain ⟨a, ha, rfl⟩ := eq_erase_of_mem_packet hKc hC
  have hbc : b < c := (erase_lexLt_erase_iff hc hb).mp hAB
  have hab : a < b := (erase_lexLt_erase_iff hb ha).mp hBC
  have hac : a < c := lt_trans hab hbc
  have hAv := (Finset.mem_powersetCard.mp (packet_subset_powersetCard hK hA)).2
  have hBv := (Finset.mem_powersetCard.mp (packet_subset_powersetCard hK hB)).2
  have hCv := (Finset.mem_powersetCard.mp (packet_subset_powersetCard hK hC)).2
  let Xbc := (K.erase c).erase b; let Xac := (K.erase c).erase a; let Xab := (K.erase b).erase a
  have h1 : lexLt Xbc Xac := (erase_lexLt_erase_iff
    (Finset.mem_erase.mpr ⟨hbc.ne, hb⟩) (Finset.mem_erase.mpr ⟨hac.ne, ha⟩)).mpr hab
  have h2 : lexLt Xbc Xab := by
    change lexLt ((K.erase c).erase b) ((K.erase b).erase a); rw [erase_comm_set c b K]
    exact (erase_lexLt_erase_iff (Finset.mem_erase.mpr ⟨hbc.ne', hc⟩)
      (Finset.mem_erase.mpr ⟨hab.ne, ha⟩)).mpr hac
  have h3 : lexLt Xac Xab := by
    change lexLt ((K.erase c).erase a) ((K.erase b).erase a)
    rw [erase_comm_set c a K, erase_comm_set b a K]
    exact (erase_lexLt_erase_iff (Finset.mem_erase.mpr ⟨hac.ne', hc⟩)
      (Finset.mem_erase.mpr ⟨hab.ne', hb⟩)).mpr hbc
  have hXbc_c : Xbc ∈ packet (K.erase c) m :=
    mem_packet_erase hAv (Finset.mem_erase.mpr ⟨hbc.ne, hb⟩)
  have hXac_c : Xac ∈ packet (K.erase c) m :=
    mem_packet_erase hAv (Finset.mem_erase.mpr ⟨hac.ne, ha⟩)
  have hXbc_b : Xbc ∈ packet (K.erase b) m := by
    rw [show Xbc = (K.erase b).erase c from erase_comm_set c b K]
    exact mem_packet_erase hBv (Finset.mem_erase.mpr ⟨hbc.ne', hc⟩)
  have hXab_b : Xab ∈ packet (K.erase b) m :=
    mem_packet_erase hBv (Finset.mem_erase.mpr ⟨hab.ne, ha⟩)
  have hXac_a : Xac ∈ packet (K.erase a) m := by
    rw [show Xac = (K.erase a).erase c from erase_comm_set c a K]
    exact mem_packet_erase hCv (Finset.mem_erase.mpr ⟨hac.ne', hc⟩)
  have hXab_a : Xab ∈ packet (K.erase a) m := by
    rw [show Xab = (K.erase a).erase b from erase_comm_set b a K]
    exact mem_packet_erase hCv (Finset.mem_erase.mpr ⟨hab.ne', hb⟩)
  have hlex : ∀ {Y u v}, Y ∉ invSetOn ρ → Y ∈ prefixPackets V m J ∨ Y ∈ fullPackets V m J →
      u ∈ packet Y m → u ∈ J → v ∈ packet Y m → v ∈ J → lexLt u v → ρ.lt u v :=
    fun hn hYpF huP huJ hvP hvJ huv ↦
      hYpF.elim (fun hYp ↦ ρ.admissible.2.1 _ hYp huP huJ hvP hvJ huv)
        (fun hYF ↦ (not_mem_invSetOn_full_iff hm hYF).mp hn huP hvP huv)
  constructor
  · rintro ⟨hAc, hCa⟩; by_contra hBn
    have hBsF := invSetOn_subset_union_full ρ hAc; have hCbSF := invSetOn_subset_union_full ρ hCa
    have hBF : K.erase b ∈ fullPackets V m J := (Finset.mem_union.mp
      ((isRealizable_iff_convex.mp (union_suffix_full_isRealizable hJ) K hK
        hA hB hC hAB hBC).1 ⟨hBsF, hCbSF⟩)).resolve_left
      fun hs ↦ hBn (suffixPackets_subset_invSetOn ρ hs)
    have hAF_or_CF : K.erase c ∈ fullPackets V m J ∨ K.erase a ∈ fullPackets V m J := by
      by_contra hno; push Not at hno
      exact Finset.disjoint_left.mp (disjoint_full_suffix V m J) hBF
        ((isRealizable_iff_convex.mp (suffixPackets_isRealizable hJ) K hK hA hB hC hAB hBC).1
          ⟨(Finset.mem_union.mp hBsF).resolve_right hno.1,
           (Finset.mem_union.mp hCbSF).resolve_right hno.2⟩)
    have hXacJ := hAF_or_CF.elim (fun hF ↦ (mem_fullPackets.mp hF).2 hXac_c)
      (fun hF ↦ (mem_fullPackets.mp hF).2 hXac_a)
    exact ρ.lt_asymm (hlex hBn (Or.inr hBF) hXbc_b ((mem_fullPackets.mp hBF).2 hXbc_b)
        hXab_b ((mem_fullPackets.mp hBF).2 hXab_b) h2)
      (ρ.lt_trans
        (ρ.lt_of_invSetOn hCa hXac_a hXacJ hXab_a ((mem_fullPackets.mp hBF).2 hXab_b) h3)
        (ρ.lt_of_invSetOn hAc hXbc_c ((mem_fullPackets.mp hBF).2 hXbc_b) hXac_c hXacJ h1))
  · intro hBb; by_contra hn; push Not at hn
    have hAn_s : K.erase c ∉ suffixPackets V m J :=
      fun h ↦ hn.1 (suffixPackets_subset_invSetOn ρ h)
    have hCn_s : K.erase a ∉ suffixPackets V m J :=
      fun h ↦ hn.2 (suffixPackets_subset_invSetOn ρ h)
    have hBF : K.erase b ∈ fullPackets V m J := (Finset.mem_union.mp
      (invSetOn_subset_union_full ρ hBb)).resolve_left fun hBs ↦
        ((isRealizable_iff_convex.mp (suffixPackets_isRealizable hJ) K hK
          hA hB hC hAB hBC).2 hBs).elim hAn_s hCn_s
    have hdisj0 := (disjoint_fullPackets_emptyPackets hK).resolve_left
      (Finset.not_disjoint_iff.mpr ⟨_, hB, hBF⟩)
    have hpF_of : ∀ {Y}, Y ∈ packet K (m + 1) → Y ∈ V.powersetCard (m + 1) →
        Y ∉ suffixPackets V m J → Y ∈ prefixPackets V m J ∨ Y ∈ fullPackets V m J :=
      fun hYP hYv hns ↦ (packet_mem_cases hJ hYv).elim Or.inl fun h ↦ h.elim
        (fun hs ↦ absurd hs hns) (fun h ↦ h.elim Or.inr
          (fun h0 ↦ absurd h0 (Finset.disjoint_left.mp hdisj0 hYP)))
    have hApF := hpF_of hA (packet_subset_powersetCard hK hA) hAn_s
    have hCpF := hpF_of hC (packet_subset_powersetCard hK hC) hCn_s
    have hAF_or_CF : K.erase c ∈ fullPackets V m J ∨ K.erase a ∈ fullPackets V m J := by
      by_contra hno; push Not at hno
      exact Finset.disjoint_left.mp (disjoint_full_prefix V m J) hBF
        ((isRealizable_iff_convex.mp (prefixPackets_isRealizable hJ) K hK
          hA hB hC hAB hBC).1 ⟨hApF.resolve_right hno.1, hCpF.resolve_right hno.2⟩)
    have hXacJ := hAF_or_CF.elim (fun hF ↦ (mem_fullPackets.mp hF).2 hXac_c)
      (fun hF ↦ (mem_fullPackets.mp hF).2 hXac_a)
    exact ρ.lt_asymm (ρ.lt_of_invSetOn hBb hXbc_b ((mem_fullPackets.mp hBF).2 hXbc_b)
        hXab_b ((mem_fullPackets.mp hBF).2 hXab_b) h2)
      (ρ.lt_trans (hlex hn.1 hApF hXbc_c ((mem_fullPackets.mp hBF).2 hXbc_b) hXac_c hXacJ h1)
        (hlex hn.2 hCpF hXac_a hXacJ hXab_a ((mem_fullPackets.mp hBF).2 hXab_b) h3))

end AdmOrderQuotientSection

end Papers.arxiv_2105_15181
