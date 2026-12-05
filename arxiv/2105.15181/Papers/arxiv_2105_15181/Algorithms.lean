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

public import Papers.arxiv_2105_15181.Section2Realizable

/-!
# Generating Higher Bruhat Orders: Packet-Bringing Algorithms (Appendix A)

Constructive formalization of Appendix A of Daniel Hothem, *Extending Higher Bruhat Orders to
non-longest words in $S_n$* (`arXiv:2105.15181v1`, `BruhatAppendix.tex`): `sharePacketBool`,
`ListLt`, `IsIntervalList`, `ListSwapStep`, `ListSwapEquiv`, `listSwapEquiv_iff_elemEquiv`,
`TargetLexFlippable`; `moveDown` (`DGH:alg:moveDown`); `bubbleUp` & `bubbleWorks`
(`DGH:alg:bubble`, `DGH:lem:BubbleWorks`); `comeTogether` (`DGH:alg:Come`); `findFlip` &
`findFlipOrders` (`DGH:alg:Flip`, `DGH:eqn:Nlex`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_15181

open HigherBruhat

section ListSwaps

variable {α : Type*}

/-- Executable shared-packet predicate on `Finset α` for `k`-sets (`1 ≤ k`). -/
@[expose] def sharePacketBool [DecidableEq α] (k : ℕ) (a b : Finset α) : Bool :=
  decide (1 ≤ k ∧ a.card = k ∧ b.card = k ∧ a ≠ b ∧ (a ∩ b).card = k - 1)

/-- For distinct `k`-sets with `1 ≤ k`, `sharePacketBool` decides `SharePacket`. -/
theorem sharePacketBool_eq_true_iff [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) {a b : Finset α}
    (ha : a.card = k) (hb : b.card = k) (hne : a ≠ b) :
    sharePacketBool k a b = true ↔ SharePacket a b k := by
  simp only [sharePacketBool, decide_eq_true_eq]
  exact ⟨fun h ↦ (sharePacket_iff_card_inter' hk ha hb hne).mpr h.2.2.2.2,
    fun h ↦ ⟨hk, ha, hb, hne, (sharePacket_iff_card_inter' hk ha hb hne).mp h⟩⟩

theorem sharePacketBool_eq_false_iff [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) {a b : Finset α}
    (ha : a.card = k) (hb : b.card = k) (hne : a ≠ b) :
    sharePacketBool k a b = false ↔ ¬ SharePacket a b k := by
  rw [← Bool.not_eq_true, sharePacketBool_eq_true_iff hk ha hb hne]

/-- Precedence relation on a list: `a` occurs strictly before `b` in `L`. -/
@[expose] def ListLt {β : Type*} (L : List β) (a b : β) : Prop :=
  ∃ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j ∧ L[i] = a ∧ L[j] = b

private lemma listLt_mem_left {β : Type*} {L : List β} {a b : β} (h : ListLt L a b) : a ∈ L :=
  let ⟨_, _, hi, _, _, ha, _⟩ := h; ha ▸ List.getElem_mem hi

private lemma listLt_mem_right {β : Type*} {L : List β} {a b : β} (h : ListLt L a b) : b ∈ L :=
  let ⟨_, _, _, hj, _, _, hb⟩ := h; hb ▸ List.getElem_mem hj

private lemma listLt_trans {β : Type*} {L : List β} (hnd : L.Nodup) {a b c : β}
    (h1 : ListLt L a b) (h2 : ListLt L b c) : ListLt L a c := by
  obtain ⟨i, _, hi, _, _, rfl, hb1⟩ := h1; obtain ⟨_, k, _, hk, _, hb2, rfl⟩ := h2
  have := hnd.getElem_inj_iff.mp (hb1.trans hb2.symm); exact ⟨i, k, hi, hk, by omega, rfl, rfl⟩

private lemma listLt_asymm {β : Type*} {L : List β} (hnd : L.Nodup) {a b : β}
    (h : ListLt L a b) : ¬ ListLt L b a := fun hba ↦ by
  obtain ⟨_, _, _, _, hij, ha, hb⟩ := listLt_trans hnd h hba
  have := hnd.getElem_inj_iff.mp (ha.trans hb.symm); omega

private lemma listLt_trichotomous {β : Type*} {L : List β} {a b : β} (ha : a ∈ L) (hb : b ∈ L) :
    ListLt L a b ∨ a = b ∨ ListLt L b a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  exact (lt_trichotomy i j).elim (fun h ↦ Or.inl ⟨i, j, hi, hj, h, rfl, rfl⟩)
    (·.elim (fun e ↦ Or.inr (Or.inl (by simp [e])))
      fun h ↦ Or.inr (Or.inr ⟨j, i, hj, hi, h, rfl, rfl⟩))

private lemma listLt_cons_iff {β : Type*} {x : β} {L : List β} {a b : β} :
    ListLt (x :: L) a b ↔ (a = x ∧ b ∈ L) ∨ ListLt L a b := by
  refine ⟨fun ⟨i, j, hi, hj, hij, h1, h2⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨e, hb⟩ ↦ ?_) fun h' ↦ ?_⟩
  · cases i <;> cases j <;> try omega
    · exact Or.inl ⟨h1.symm, h2 ▸ List.getElem_mem (by simp at hj; omega)⟩
    · exact Or.inr ⟨_, _, by simp at hi; omega, by simp at hj; omega, by omega, h1, h2⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    exact ⟨0, j + 1, by simp, by simp; omega, by omega, e.symm, rfl⟩
  · obtain ⟨i, j, hi, hj, hij, rfl, rfl⟩ := h'
    exact ⟨i + 1, j + 1, by simp; omega, by simp; omega, by omega, rfl, rfl⟩

private lemma listLt_append_iff {β : Type*} {L₁ L₂ : List β} {a b : β} :
    ListLt (L₁ ++ L₂) a b ↔ ListLt L₁ a b ∨ ListLt L₂ a b ∨ (a ∈ L₁ ∧ b ∈ L₂) := by
  induction L₁ with
  | nil => simp [ListLt]
  | cons x t ih =>
    simp only [List.cons_append, listLt_cons_iff, List.mem_append, List.mem_cons, ih]; tauto

private lemma listLt_reverse_iff {β : Type*} {L : List β} {a b : β} :
    ListLt L.reverse a b ↔ ListLt L b a := by
  induction L with
  | nil => simp [ListLt]
  | cons x t ih =>
    simp only [List.reverse_cons, listLt_append_iff, listLt_cons_iff, ih, List.mem_reverse,
      List.mem_singleton, show ∀ u v : β, ¬ ListLt ([] : List β) u v from
        fun _ _ ⟨_, _, h, _⟩ ↦ by simp at h]; tauto

private lemma listLt_filter_iff {β : Type*} {L : List β} (p : β → Bool) {a b : β} :
    ListLt (L.filter p) a b ↔ p a = true ∧ p b = true ∧ ListLt L a b := by
  induction L with
  | nil => simp [ListLt]
  | cons x t ih =>
    rw [List.filter_cons]; by_cases hx : p x = true
    · simp only [hx, ↓reduceIte, listLt_cons_iff, List.mem_filter, ih]
      exact ⟨fun h ↦ h.elim (fun ⟨rfl, hb, hpb⟩ ↦ ⟨hx, hpb, Or.inl ⟨rfl, hb⟩⟩)
          fun ⟨ha, hb, h⟩ ↦ ⟨ha, hb, Or.inr h⟩,
        fun ⟨ha, hb, h⟩ ↦ h.elim (fun ⟨rfl, h⟩ ↦ Or.inl ⟨rfl, h, hb⟩) fun h ↦ Or.inr ⟨ha, hb, h⟩⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, listLt_cons_iff, ih]
      exact ⟨fun ⟨ha, hb, h⟩ ↦ ⟨ha, hb, Or.inr h⟩,
        fun ⟨ha, hb, h⟩ ↦ ⟨ha, hb, h.elim (fun ⟨e, _⟩ ↦ absurd (e ▸ ha) hx) id⟩⟩

private lemma filter_ne_head {β : Type*} [DecidableEq β] {x : β} {L : List β}
    (h : (x :: L).Nodup) : (x :: L).filter (· != x) = L := by
  rw [List.filter_cons_of_neg (by simp), List.filter_eq_self.mpr]
  exact fun z hz ↦ bne_iff_ne.mpr fun e ↦ (List.nodup_cons.mp h).1 (e ▸ hz)

private lemma filter_not_mem_right {β : Type*} [DecidableEq β] {L R : List β}
    (h : (L ++ R).Nodup) : (L ++ R).filter (· ∉ R) = L := by
  rw [List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
  · exact fun _ hz ↦ by simp [hz]
  · exact fun z hz ↦ decide_eq_true fun hm ↦ (List.nodup_append.mp h).2.2 z hz z hm rfl

private lemma filter_not_mem_left {β : Type*} [DecidableEq β] {L R : List β}
    (h : (L ++ R).Nodup) : (L ++ R).filter (· ∉ L) = R := by
  rw [List.filter_append, List.filter_eq_nil_iff.mpr, List.nil_append, List.filter_eq_self.mpr]
  · exact fun z hz ↦ decide_eq_true fun hm ↦ (List.nodup_append.mp h).2.2 z hm z hz rfl
  · exact fun _ hz ↦ by simp [hz]

/-- Contiguous interval property of `P` inside list `L`. -/
@[expose] def IsIntervalList {β : Type*} (L : List β) (P : Finset β) : Prop :=
  ∀ ⦃a b c : β⦄, a ∈ P → c ∈ P → ListLt L a b → ListLt L b c → b ∈ P

private lemma isIntervalList_filter {β : Type*} {L : List β} {P : Finset β}
    (h : IsIntervalList L P) (p : β → Bool) : IsIntervalList (L.filter p) P :=
  fun _ _ _ ha hc hab hbc ↦
    h ha hc ((listLt_filter_iff p).mp hab).2.2 ((listLt_filter_iff p).mp hbc).2.2

private lemma isIntervalList_append_right {β : Type*} {L₁ L₂ : List β} {P : Finset β}
    (hnd : (L₁ ++ L₂).Nodup) (h : IsIntervalList L₁ P) (h2 : ∀ z ∈ L₂, z ∉ P) :
    IsIntervalList (L₁ ++ L₂) P := by
  intro _ b _ ha hc hab hbc; rw [listLt_append_iff] at hab hbc
  rcases hbc with hbc1 | hbc2 | ⟨_, hc2⟩
  · have hn2 : b ∉ L₂ := fun m ↦ (List.nodup_append.mp hnd).2.2 b (listLt_mem_left hbc1) b m rfl
    exact hab.elim (fun h1 ↦ h ha hc h1 hbc1)
      fun h' ↦ absurd (h'.elim listLt_mem_right And.right) hn2
  · exact absurd hc (h2 _ (listLt_mem_right hbc2))
  · exact absurd hc (h2 _ hc2)

private lemma isIntervalList_append_left {β : Type*} {L₁ L₂ : List β} {P : Finset β}
    (hnd : (L₁ ++ L₂).Nodup) (h1 : ∀ z ∈ L₁, z ∉ P) (h : IsIntervalList L₂ P) :
    IsIntervalList (L₁ ++ L₂) P := by
  have rev : ∀ {L : List β}, IsIntervalList L P → IsIntervalList L.reverse P :=
    fun h _ _ _ ha hc hab hbc ↦ h hc ha (listLt_reverse_iff.mp hbc) (listLt_reverse_iff.mp hab)
  simpa [List.reverse_append] using rev (isIntervalList_append_right
    (by simpa using List.nodup_reverse.mpr hnd) (rev h) fun z hz ↦ h1 z (List.mem_reverse.mp hz))

/-- Single adjacent swap of two elements sharing no `k`-packet in a list. -/
@[expose] def ListSwapStep (k : ℕ) (L₁ L₂ : List (Finset α)) : Prop :=
  ∃ pre suf a b, L₁ = pre ++ [a, b] ++ suf ∧ L₂ = pre ++ [b, a] ++ suf ∧ ¬ SharePacket a b k

/-- Reflexive-transitive closure of `ListSwapStep k` on `List (Finset α)`. -/
@[expose] def ListSwapEquiv (k : ℕ) : List (Finset α) → List (Finset α) → Prop :=
  Relation.ReflTransGen (ListSwapStep k)

theorem listSwapEquiv_symm {k : ℕ} {L₁ L₂ : List (Finset α)} (h : ListSwapEquiv k L₁ L₂) :
    ListSwapEquiv k L₂ L₁ := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨p, s, a, b, h1, h2, hn⟩ := hs
    exact (Relation.ReflTransGen.single
      ⟨p, s, b, a, h2, h1, fun hs ↦ hn (sharePacket_symm hs)⟩).trans ih

theorem listSwapEquiv_perm {k : ℕ} {L₁ L₂ : List (Finset α)} (h : ListSwapEquiv k L₁ L₂) :
    L₁.Perm L₂ := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih =>
    obtain ⟨p, s, a, b, h1, h2, _⟩ := hs
    exact ih.trans (h1 ▸ h2 ▸ ((List.Perm.swap b a []).append_left p).append_right s)

private lemma listSwapEquiv_append_left {k : ℕ} (pre : List (Finset α)) {L₁ L₂ : List (Finset α)}
    (h : ListSwapEquiv k L₁ L₂) : ListSwapEquiv k (pre ++ L₁) (pre ++ L₂) :=
  h.lift (pre ++ ·) fun _ _ ⟨p, s, a, b, h1, h2, hns⟩ ↦ ⟨pre ++ p, s, a, b,
    by simp [h1, List.append_assoc], by simp [h2, List.append_assoc], hns⟩

private lemma listSwapEquiv_append_right {k : ℕ} (suf : List (Finset α)) {L₁ L₂ : List (Finset α)}
    (h : ListSwapEquiv k L₁ L₂) : ListSwapEquiv k (L₁ ++ suf) (L₂ ++ suf) :=
  h.lift (· ++ suf) fun _ _ ⟨p, s, a, b, h1, h2, hns⟩ ↦ ⟨p, s ++ suf, a, b,
    by simp [h1, List.append_assoc], by simp [h2, List.append_assoc], hns⟩

private lemma listSwapEquiv_filter {k : ℕ} {L₁ L₂ : List (Finset α)}
    (h : ListSwapEquiv k L₁ L₂) (p : Finset α → Bool) :
    ListSwapEquiv k (L₁.filter p) (L₂.filter p) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨pre, suf, a, b, h1, h2, hns⟩ := hs; refine ih.trans (h1 ▸ h2 ▸ ?_)
    simp only [List.filter_append, List.filter_cons, List.filter_nil]
    cases p a <;> cases p b <;>
      [exact .refl; exact .refl; exact .refl;
       exact .single ⟨pre.filter p, suf.filter p, a, b, rfl, rfl, hns⟩]

private lemma listLt_iff_of_listSwapEquiv_sharePacket {k : ℕ} {L₁ L₂ : List (Finset α)}
    (h : ListSwapEquiv k L₁ L₂) {u v : Finset α} (hsh : SharePacket u v k) :
    ListLt L₁ u v ↔ ListLt L₂ u v := by
  have adj : ∀ {p s : List (Finset α)} {a b : Finset α}, ¬ (u = a ∧ v = b) →
      ListLt (p ++ [a, b] ++ s) u v → ListLt (p ++ [b, a] ++ s) u v := fun hnot hlt ↦ by
    have hnil : ¬ ListLt ([] : List (Finset α)) u v := fun ⟨_, _, hi, _⟩ ↦ by simp at hi
    simp only [List.append_assoc, listLt_append_iff, listLt_cons_iff, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, hnil] at hlt ⊢; tauto
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨pre, suf, a, b, h1, h2, hns⟩ := hs; exact ih.trans
      ⟨fun h' ↦ h2 ▸ adj (fun ⟨rfl, rfl⟩ ↦ hns hsh) (h1 ▸ h'),
       fun h' ↦ h1 ▸ adj (fun ⟨rfl, rfl⟩ ↦ hns (sharePacket_symm hsh)) (h2 ▸ h')⟩

/-- Every list reachable by `ListSwapEquiv k` from an admissible `k`-order yields an
elementary-equivalent admissible `k`-order. -/
theorem exists_admOrder_of_listSwapEquiv [LinearOrder α] {V : Finset α} {k : ℕ}
    (ρ₁ : AdmOrder V k) {L₂ : List (Finset α)}
    (h : ListSwapEquiv k ρ₁.toFinsetOrder.toList L₂) :
    ∃ ρ₂ : AdmOrder V k, ρ₂.toFinsetOrder.toList = L₂ ∧ ElemEquiv ρ₁ ρ₂ := by
  induction h with
  | refl => exact ⟨ρ₁, rfl, elemEquiv_refl ρ₁⟩
  | tail _ hs ih =>
    obtain ⟨ρb, hgb, heq⟩ := ih; obtain ⟨pre, suf, a, b, hb, hc, hns⟩ := hs
    exact ⟨ρb.swapAdj (hgb.trans hb) hns, hc.symm, elemEquiv_trans heq
      (.single ⟨pre, suf, a, b, hgb.trans hb, rfl, hns⟩)⟩

/-- Bridge between list-swap equivalence on `toList` and elementary equivalence of `AdmOrder`. -/
theorem listSwapEquiv_iff_elemEquiv [LinearOrder α] {V : Finset α} {k : ℕ}
    (ρ₁ ρ₂ : AdmOrder V k) :
    ListSwapEquiv k ρ₁.toFinsetOrder.toList ρ₂.toFinsetOrder.toList ↔ ElemEquiv ρ₁ ρ₂ := by
  refine ⟨fun h ↦ let ⟨_, hto, heq⟩ := exists_admOrder_of_listSwapEquiv ρ₁ h
      AdmOrder.ext (FinsetOrder.ext hto) ▸ heq, fun h ↦ ?_⟩
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨p, s, a, b, h1, h2, hn⟩ := hs; exact ih.trans (.single ⟨p, s, a, b, h1, h2, hn⟩)

/-- Target set $N([\rho])_{\mathrm{lex}}$ (`DGH:eqn:Nlex`). -/
noncomputable def TargetLexFlippable [LinearOrder α] (V : Finset α) (k : ℕ)
    (ρ : AdmOrder V k) : Finset (Finset α) := by
  classical exact (V.powersetCard (k + 1)).filter fun X ↦
    X ∈ flippablePacketsQ (Quotient.mk (higherBruhatOrderSetoid V k) ρ) ∧ X ∉ invSet ρ

@[simp] theorem mem_targetLexFlippable [LinearOrder α] {V : Finset α} {k : ℕ}
    {ρ : AdmOrder V k} {X : Finset α} :
    X ∈ TargetLexFlippable V k ρ ↔ X ∈ V.powersetCard (k + 1) ∧
      X ∈ flippablePacketsQ (Quotient.mk (higherBruhatOrderSetoid V k) ρ) ∧ X ∉ invSet ρ := by
  classical simp [TargetLexFlippable]

theorem mem_targetLexFlippable_iff_forall [LinearOrder α] {V : Finset α} {k : ℕ}
    {ρ : AdmOrder V k} {X : Finset α} :
    X ∈ TargetLexFlippable V k ρ ↔ X ∈ V.powersetCard (k + 1) ∧
      X ∈ flippablePacketsQ (Quotient.mk (higherBruhatOrderSetoid V k) ρ) ∧
      ∀ ⦃a b : Finset α⦄, a ∈ packet X k → b ∈ packet X k → lexLt a b → ρ.lt a b :=
  mem_targetLexFlippable.trans <|
    and_congr_right fun hX ↦ and_congr_right fun _ ↦ not_mem_invSet_iff_forall hX

end ListSwaps

section MoveDown

variable {α : Type*} [DecidableEq α]

/-- Algorithm 2 (`DGH:alg:moveDown`): test whether `elt` shares no `k`-packet with `pre`. -/
@[expose] def moveDown (k : ℕ) (pre : List (Finset α)) (elt : Finset α) : Bool :=
  pre.all (fun x ↦ !sharePacketBool k x elt)

/-- Correctness of `moveDown` (`DGH:alg:moveDown`) for `1 ≤ k` and distinct `k`-sets. -/
theorem moveDown_eq_true_iff {k : ℕ} (hk : 1 ≤ k) {pre : List (Finset α)}
    (hpre : ∀ x ∈ pre, x.card = k) {elt : Finset α} (helt : elt.card = k) (hn : elt ∉ pre) :
    moveDown k pre elt = true ↔ ∀ x ∈ pre, ¬ SharePacket x elt k := by
  simp only [moveDown, List.all_eq_true, Bool.not_eq_true']
  exact forall₂_congr fun x hx ↦
    sharePacketBool_eq_false_iff hk (hpre x hx) helt fun e ↦ hn (e ▸ hx)

/-- If `moveDown k pre elt = true` on `k`-sets (`1 ≤ k`) with `elt ∉ pre`, then `elt` commutes
down past `pre` via `ListSwapEquiv k`. -/
theorem listSwapEquiv_moveDown {k : ℕ} (hk : 1 ≤ k) {pre : List (Finset α)}
    (hpre : ∀ x ∈ pre, x.card = k) {elt : Finset α} (helt : elt.card = k) (hn : elt ∉ pre)
    (hmd : moveDown k pre elt = true) : ListSwapEquiv k (pre ++ [elt]) (elt :: pre) := by
  have hns := (moveDown_eq_true_iff hk hpre helt hn).mp hmd; clear hmd
  induction pre with
  | nil => exact .refl
  | cons x r ih =>
    exact (listSwapEquiv_append_left [x] (ih (fun z hz ↦ hpre z (by simp [hz]))
      (fun m ↦ hn (by simp [m])) (fun z hz ↦ hns z (by simp [hz])))).trans
      (.single ⟨[], r, x, elt, rfl, rfl, hns x (by simp)⟩)

end MoveDown

section BubbleUp

variable {α : Type*} [DecidableEq α]

/-- Algorithm 4 (`DGH:alg:bubble`): move `x` past every `b ∈ rest` with `blocked b = true`.
Note: `BruhatAppendix.tex:111` prints `bubbleUp()` with omitted arguments; the prose
(`BruhatAppendix.tex:88, 128-133`) recursively calls `bubbleUp` on `nextElt` over the suffix. -/
@[expose] def bubbleUp (k : ℕ) (blocked : Finset α → Bool) (x : Finset α)
    (rest : List (Finset α)) : Bool × List (Finset α) :=
  match rest with
  | [] => (true, [x])
  | y :: r =>
    if !sharePacketBool k x y then let (ok, r') := bubbleUp k blocked x r; (ok, y :: r')
    else if blocked y then (false, x :: y :: r)
    else
      let res1 := bubbleUp k blocked y r
      if h : res1.1 ∧ res1.2.dropLast.length < (y :: r).length ∧ res1.2 ≠ [] then
        let (ok2, r2) := bubbleUp k blocked x res1.2.dropLast
        (ok2, r2 ++ [res1.2.getLast h.2.2])
      else (false, x :: y :: r)
termination_by rest.length
decreasing_by
  all_goals first | (simp; done) |
    (have h1 := h.2.1; have := List.length_pos_of_ne_nil h.2.2;
      simp only [res1, List.length_dropLast, List.length_cons] at *; omega)

@[simp] theorem bubbleUp_nil (k : ℕ) (blocked : Finset α → Bool) (x : Finset α) :
    bubbleUp k blocked x [] = (true, [x]) := by rw [bubbleUp]

private lemma bubbleUp_length_and_perm (k : ℕ) (blocked : Finset α → Bool) :
    ∀ n : ℕ, ∀ rest : List (Finset α), rest.length = n → ∀ x : Finset α,
      (bubbleUp k blocked x rest).2.length = rest.length + 1 ∧
      (bubbleUp k blocked x rest).2.Perm (x :: rest) := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro rest hlen x; cases rest with
    | nil => simp
    | cons y r =>
      rw [bubbleUp]; by_cases hsh : sharePacketBool k x y = true
      · simp only [hsh, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hbl : blocked y = true
        · simp [hbl]
        · simp only [hbl, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hl1, hp1⟩ := ih r.length (by rw [← hlen]; simp) r rfl y
          have hne : (bubbleUp k blocked y r).2 ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hlt : (bubbleUp k blocked y r).2.dropLast.length < (y :: r).length := by
            rw [List.length_dropLast, hl1]; simp
          by_cases hok1 : (bubbleUp k blocked y r).1 = true
          · split_ifs with hc
            · obtain ⟨hl2, hp2⟩ :=
                ih (bubbleUp k blocked y r).2.dropLast.length (by rw [← hlen]; exact hlt) _ rfl x
              exact ⟨by simp [hl2, List.length_dropLast, hl1], (hp2.append_right _).trans
                (by rw [List.cons_append, List.dropLast_concat_getLast hne]; exact hp1.cons x)⟩
            · exact absurd ⟨hok1, hlt, hne⟩ hc
          · simp [hok1]
      · simp only [Bool.eq_false_iff.mpr hsh, Bool.not_false, ↓reduceIte]
        obtain ⟨hl', hp'⟩ := ih r.length (by rw [← hlen]; simp) r rfl x
        exact ⟨by simp [hl'], (hp'.cons y).trans (List.Perm.swap x y r)⟩

/-- Complete soundness and completeness specification for `bubbleUp` (`DGH:alg:bubble`). -/
theorem bubbleUp_spec {k : ℕ} (hk : 1 ≤ k) (blocked : Finset α → Bool) {x : Finset α}
    {rest : List (Finset α)} (hnd : (x :: rest).Nodup)
    (hcard : ∀ z ∈ x :: rest, z.card = k) (hbx : blocked x = false) :
    ((bubbleUp k blocked x rest).1 = true ↔
      ∃ L', ListSwapEquiv k (x :: rest) L' ∧ ∀ b ∈ rest, blocked b = true → ListLt L' b x) ∧
    ((bubbleUp k blocked x rest).1 = true →
      ListSwapEquiv k (x :: rest) (bubbleUp k blocked x rest).2 ∧
      (∀ b ∈ rest, blocked b = true → ListLt (bubbleUp k blocked x rest).2 b x) ∧
      ∃ hne : (bubbleUp k blocked x rest).2 ≠ [],
        blocked ((bubbleUp k blocked x rest).2.getLast hne) = false) := by
  suffices h : ∀ n : ℕ, ∀ rest : List (Finset α), rest.length = n → ∀ x : Finset α,
      (x :: rest).Nodup → (∀ z ∈ x :: rest, z.card = k) → blocked x = false →
      (((bubbleUp k blocked x rest).1 = true ↔
        ∃ L', ListSwapEquiv k (x :: rest) L' ∧ ∀ b ∈ rest, blocked b = true → ListLt L' b x) ∧
       ((bubbleUp k blocked x rest).1 = true →
        ListSwapEquiv k (x :: rest) (bubbleUp k blocked x rest).2 ∧
        (∀ b ∈ rest, blocked b = true → ListLt (bubbleUp k blocked x rest).2 b x) ∧
        ∃ hne : (bubbleUp k blocked x rest).2 ≠ [],
          blocked ((bubbleUp k blocked x rest).2.getLast hne) = false)) from
    h rest.length rest rfl x hnd hcard hbx
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro rest hlen x hnd hcard hbx; cases rest with
    | nil =>
      simp only [bubbleUp_nil]
      exact ⟨iff_of_true (by simp) ⟨[x], .refl, fun _ hb ↦ by simp at hb⟩,
        fun _ ↦ ⟨.refl, fun _ hb ↦ by simp at hb, List.cons_ne_nil _ _, hbx⟩⟩
    | cons y r =>
      have hxne : x ≠ y := fun e ↦ (List.nodup_cons.mp hnd).1 (by simp [e])
      have hndyr := (List.nodup_cons.mp hnd).2
      obtain ⟨hl1, hp_r1⟩ := bubbleUp_length_and_perm k blocked _ r rfl y
      have hne_r1 : (bubbleUp k blocked y r).2 ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hlt_r1 : (bubbleUp k blocked y r).2.dropLast.length < (y :: r).length := by
        rw [List.length_dropLast, hl1]; simp
      have hbu : bubbleUp k blocked x (y :: r) =
          if !sharePacketBool k x y then let res := bubbleUp k blocked x r; (res.1, y :: res.2)
          else if blocked y then (false, x :: y :: r)
          else
            let res1 := bubbleUp k blocked y r
            if !res1.1 then (false, x :: y :: r)
            else
              let res2 := bubbleUp k blocked x res1.2.dropLast
              (res2.1, res2.2 ++ [res1.2.getLast hne_r1]) := by
        conv_lhs => rw [bubbleUp]
        by_cases hs : sharePacketBool k x y = true <;> [skip; simp [hs]]
        simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hb : blocked y = true <;>
          [simp [hb]; simp only [hb, Bool.false_eq_true, ↓reduceIte]]
        by_cases ho : (bubbleUp k blocked y r).1 = true <;> [skip; simp [ho]]
        simp only [ho, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hc <;> [rfl; exact absurd ⟨trivial, hlt_r1, hne_r1⟩ hc]
      rw [hbu]
      by_cases hsh : sharePacketBool k x y = true
      · simp only [hsh, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hsp :=
          (sharePacketBool_eq_true_iff hk (hcard x (by simp)) (hcard y (by simp)) hxne).mp hsh
        have hlt01 : ∀ {L'}, ListSwapEquiv k (x :: y :: r) L' → ListLt L' x y := fun heq' ↦
          (listLt_iff_of_listSwapEquiv_sharePacket heq' hsp).mp
            ⟨0, 1, by simp, by simp, by omega, rfl, rfl⟩
        by_cases hby : blocked y = true
        · simp only [hby, ↓reduceIte]
          exact ⟨iff_of_false (by simp) fun ⟨L', heq', hbef'⟩ ↦
            listLt_asymm ((listSwapEquiv_perm heq').nodup_iff.mp hnd)
              (hbef' y (by simp) hby) (hlt01 heq'), fun h ↦ by simp at h⟩
        · have hbyf : blocked y = false := Bool.eq_false_iff.mpr hby
          simp only [hbyf, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨ih1_iff, ih1_snd⟩ := ih r.length (by rw [← hlen]; simp) r rfl y hndyr
            (fun z hz ↦ hcard z (by simp [hz])) hbyf
          by_cases hok1 : (bubbleUp k blocked y r).1 = true
          · simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨heq1, _, hne1, hblast⟩ := ih1_snd hok1
            set r1 := (bubbleUp k blocked y r).2
            set pre := r1.dropLast; set last := r1.getLast hne_r1
            have hr1_eq : pre ++ [last] = r1 := List.dropLast_concat_getLast hne_r1
            have hnd_xr1 : (x :: r1).Nodup := (hp_r1.cons x).nodup_iff.mpr hnd
            obtain ⟨ih2_iff, ih2_snd⟩ := ih pre.length (by rw [← hlen]; exact hlt_r1) pre rfl x
              (hnd_xr1.sublist (List.Sublist.cons_cons x r1.dropLast_sublist))
              (fun z hz ↦ (List.mem_cons.mp hz).elim (fun e ↦ e ▸ hcard x (by simp)) fun hz' ↦
                hcard z (List.mem_cons_of_mem x
                  (hp_r1.mem_iff.mp (hr1_eq ▸ List.mem_append_left _ hz')))) hbx
            have hs1 : ListSwapEquiv k (x :: y :: r) ((x :: pre) ++ [last]) := by
              simpa [List.cons_append, hr1_eq] using listSwapEquiv_append_left [x] heq1
            have h_snd : (bubbleUp k blocked x pre).1 = true →
                ListSwapEquiv k (x :: y :: r) ((bubbleUp k blocked x pre).2 ++ [last]) ∧
                (∀ b ∈ y :: r, blocked b = true →
                  ListLt ((bubbleUp k blocked x pre).2 ++ [last]) b x) ∧
                ∃ hne : (bubbleUp k blocked x pre).2 ++ [last] ≠ [],
                  blocked (((bubbleUp k blocked x pre).2 ++ [last]).getLast hne) = false := by
              intro hok2; obtain ⟨heq2, hbef2, _⟩ := ih2_snd hok2
              refine ⟨hs1.trans (listSwapEquiv_append_right [last] heq2), fun b hb hbb ↦ ?_,
                List.append_ne_nil_of_right_ne_nil _ (by simp), by simpa using hblast⟩
              exact listLt_append_iff.mpr <| Or.inl <| hbef2 b
                (((hr1_eq ▸ List.mem_append).mp (hp_r1.mem_iff.mpr hb)).resolve_right fun e ↦ by
                  rw [List.mem_singleton] at e; subst e; simp [hblast] at hbb) hbb
            refine ⟨ih2_iff.trans ⟨fun h ↦ let ⟨a, b, _⟩ := h_snd (ih2_iff.mpr h); ⟨_, a, b⟩,
              fun ⟨L', heq', hbef'⟩ ↦ ?_⟩, h_snd⟩
            have hxlast : x ≠ last := fun e ↦
              (List.nodup_cons.mp hnd_xr1).1 (hr1_eq ▸ List.mem_append_right _ (by simp [e]))
            have heq_f := listSwapEquiv_filter ((listSwapEquiv_symm hs1).trans heq') (· ∉ [last])
            rw [filter_not_mem_right (by simpa [hr1_eq] using hnd_xr1)] at heq_f
            refine ⟨L'.filter (· ∉ [last]), heq_f, fun b hbpre hbb ↦ ?_⟩
            have hbr : b ∈ r := (List.mem_cons.mp (hp_r1.mem_iff.mp
              (hr1_eq ▸ List.mem_append_left _ hbpre))).resolve_left fun e ↦ by
                subst e; simp [hbyf] at hbb
            have hblast' : b ≠ last := fun e ↦ by subst e; simp [hblast] at hbb
            exact (listLt_filter_iff (· ∉ [last])).mpr ⟨decide_eq_true (by simp [hblast']),
              decide_eq_true (by simp [hxlast]), hbef' b (by simp [hbr]) hbb⟩
          · simp only [Bool.eq_false_iff.mpr hok1, Bool.not_false, ↓reduceIte]
            refine ⟨iff_of_false (by simp) fun ⟨L', heq', hbef'⟩ ↦ ?_, fun h ↦ by simp at h⟩
            have heq_f := listSwapEquiv_filter heq' (· != x); rw [filter_ne_head hnd] at heq_f
            exact hok1 <| ih1_iff.mpr ⟨L'.filter (· != x), heq_f, fun b hbr hbb ↦
              (listLt_filter_iff (· != x)).mpr
                ⟨bne_iff_ne.mpr fun e ↦ (List.nodup_cons.mp hnd).1 (e ▸ by simp [hbr]),
                 bne_iff_ne.mpr hxne.symm, listLt_trans
                   ((listSwapEquiv_perm heq').nodup_iff.mp hnd)
                   (hbef' b (by simp [hbr]) hbb) (hlt01 heq')⟩⟩
      · have hshf : sharePacketBool k x y = false := Bool.eq_false_iff.mpr hsh
        simp only [hshf, Bool.not_false, ↓reduceIte]
        have hns := (sharePacketBool_eq_false_iff hk
          (hcard x (by simp)) (hcard y (by simp)) hxne).mp hshf
        have hndxr : (x :: r).Nodup := List.nodup_cons.mpr
          ⟨fun m ↦ (List.nodup_cons.mp hnd).1 (by simp [m]), (List.nodup_cons.mp hndyr).2⟩
        obtain ⟨ih_iff, ih_snd⟩ := ih r.length (by rw [← hlen]; simp) r rfl x hndxr
          (fun z hz ↦ hcard z (by rcases List.mem_cons.mp hz with rfl | hz' <;> simp [*])) hbx
        have h_snd : (bubbleUp k blocked x r).1 = true →
            ListSwapEquiv k (x :: y :: r) (y :: (bubbleUp k blocked x r).2) ∧
            (∀ b ∈ y :: r, blocked b = true → ListLt (y :: (bubbleUp k blocked x r).2) b x) ∧
            ∃ hne : y :: (bubbleUp k blocked x r).2 ≠ [],
              blocked ((y :: (bubbleUp k blocked x r).2).getLast hne) = false := by
          intro hok; obtain ⟨heq', hbef', hne', hlast'⟩ := ih_snd hok
          refine ⟨(Relation.ReflTransGen.single ⟨[], r, x, y, rfl, rfl, hns⟩).trans
              (listSwapEquiv_append_left [y] heq'), fun b hb hbb ↦ ?_,
            List.cons_ne_nil _ _, by simp [List.getLast_cons hne', hlast']⟩
          exact (List.mem_cons.mp hb).elim
            (fun e ↦ e ▸ listLt_cons_iff.mpr (Or.inl ⟨rfl,
              (bubbleUp_length_and_perm k blocked _ r rfl x).2.mem_iff.mpr (by simp)⟩))
            fun hbr ↦ listLt_cons_iff.mpr (Or.inr (hbef' b hbr hbb))
        refine ⟨ih_iff.trans ⟨fun h ↦ let ⟨a, b, _⟩ := h_snd (ih_iff.mpr h); ⟨_, a, b⟩,
          fun ⟨L', heq', hbef'⟩ ↦ ?_⟩, h_snd⟩
        have heq_f := listSwapEquiv_filter ((Relation.ReflTransGen.single
          ⟨[], r, y, x, rfl, rfl, fun h ↦ hns (sharePacket_symm h)⟩).trans heq') (· != y)
        change ListSwapEquiv k ((y :: x :: r).filter (· != y)) _ at heq_f
        rw [filter_ne_head ((List.Perm.swap y x r).nodup_iff.mp hnd)] at heq_f
        exact ⟨L'.filter (· != y), heq_f, fun b hbr hbb ↦ (listLt_filter_iff (· != y)).mpr
          ⟨bne_iff_ne.mpr fun e ↦ (List.nodup_cons.mp hndyr).1 (e ▸ hbr),
           bne_iff_ne.mpr hxne, hbef' b (by simp [hbr]) hbb⟩⟩

/-- Lemma `DGH:lem:BubbleWorks` (`BruhatAppendix.tex:127-134`): for a strict total order `ρ`
on `X` of `k`-sets (`1 ≤ k`), `bubbleUp` decides whether `min(ρ)` moves above `max(ρ)`. -/
theorem bubbleWorks {X : Finset (Finset α)} {k : ℕ} (hk : 1 ≤ k)
    (hcard : ∀ z ∈ X, z.card = k) (ρ : FinsetOrder X) :
    match ρ.toList with
    | [] => True
    | [x_min] => bubbleUp k (fun z ↦ decide (z = x_min)) x_min [] = (true, [x_min])
    | x_min :: y :: r =>
      let rest := y :: r; let x_max := rest.getLast (List.cons_ne_nil y r)
      ((bubbleUp k (fun z ↦ decide (z = x_max)) x_min rest).1 = true ↔
        ∃ L', ListSwapEquiv k ρ.toList L' ∧ ListLt L' x_max x_min) ∧
      ((bubbleUp k (fun z ↦ decide (z = x_max)) x_min rest).1 = true →
        ListSwapEquiv k ρ.toList (bubbleUp k (fun z ↦ decide (z = x_max)) x_min rest).2 ∧
        ListLt (bubbleUp k (fun z ↦ decide (z = x_max)) x_min rest).2 x_max x_min) := by
  cases hl : ρ.toList with
  | nil => trivial
  | cons x_min t => cases t with
    | nil => simp
    | cons y r =>
      dsimp only; set rest := y :: r; set x_max := rest.getLast (List.cons_ne_nil y r)
      have hnd : (x_min :: rest).Nodup := hl ▸ ρ.nodup
      have hxmax : x_max ∈ rest := List.getLast_mem (List.cons_ne_nil y r)
      obtain ⟨hiff, hsound⟩ := bubbleUp_spec hk (fun z ↦ decide (z = x_max)) hnd
        (fun z hz ↦ hcard z ((ρ.mem_toList_iff z).mp (hl ▸ hz)))
        (decide_eq_false fun e ↦ (List.nodup_cons.mp hnd).1 (e ▸ hxmax))
      exact ⟨hiff.trans ⟨fun ⟨L', h1, h2⟩ ↦ ⟨L', hl ▸ h1, h2 x_max hxmax (by simp)⟩,
        fun ⟨L', h1, h2⟩ ↦ ⟨L', hl ▸ h1, fun b _ hb ↦ (of_decide_eq_true hb) ▸ h2⟩⟩,
        fun hok ↦ let ⟨h1, h2, _⟩ := hsound hok; ⟨hl ▸ h1, h2 x_max hxmax (by simp)⟩⟩

end BubbleUp

section ComeTogether

variable {α : Type*} [DecidableEq α]

/-- Split a leading prefix of elements outside `P`. -/
@[expose] def splitPrefixNotMem (P : Finset (Finset α)) :
    List (Finset α) → List (Finset α) × List (Finset α)
  | [] => ([], [])
  | a :: t =>
    if a ∈ P then ([], a :: t) else let (pre, rest) := splitPrefixNotMem P t; (a :: pre, rest)

/-- Split a trailing suffix of elements outside `P`. -/
@[expose] def splitSuffixNotMem (P : Finset (Finset α)) :
    List (Finset α) → List (Finset α) × List (Finset α)
  | [] => ([], [])
  | a :: t =>
    let (pre, suf) := splitSuffixNotMem P t
    if a ∈ P ∨ !pre.isEmpty then (a :: pre, suf) else ([], a :: suf)

/-- Minimal interval split `(pre, mid, suf)` of `L` containing all elements of `P ∩ L`. -/
@[expose] def splitMinimalChain (P : Finset (Finset α)) (L : List (Finset α)) :
    List (Finset α) × List (Finset α) × List (Finset α) :=
  let (pre, rest) := splitPrefixNotMem P L; let (mid, suf) := splitSuffixNotMem P rest
  (pre, mid, suf)

private lemma splitSuffixNotMem_spec (P : Finset (Finset α)) (L : List (Finset α)) :
    let (pre, suf) := splitSuffixNotMem P L
    pre ++ suf = L ∧ (∀ z ∈ suf, z ∉ P) ∧
      (∀ h : pre ≠ [], pre.getLast h ∈ P) ∧ (pre = [] → ∀ z ∈ L, z ∉ P) := by
  induction L with
  | nil => simp [splitSuffixNotMem]
  | cons a t ih =>
    simp only [splitSuffixNotMem]; rcases ih with ⟨h1, h2, h3, h4⟩; split_ifs with hc
    · refine ⟨by simp [h1], h2, fun _ ↦ ?_, fun h ↦ by simp at h⟩
      by_cases hp : (splitSuffixNotMem P t).1 = []
      · simp only [hp]; exact hc.resolve_right (by simp [hp])
      · rw [List.getLast_cons hp]; exact h3 hp
    · push Not at hc
      have hp : (splitSuffixNotMem P t).1 = [] := by
        cases h0 : (splitSuffixNotMem P t).1 with | nil => rfl | cons _ _ => simp [h0] at hc
      have ht : (splitSuffixNotMem P t).2 = t := by simpa [hp] using h1
      exact ⟨by simp [ht],
        fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ hc.1) fun hz' ↦ h4 hp z (ht ▸ hz'),
        fun h ↦ absurd rfl h, fun _ z hz ↦ (List.mem_cons.mp hz).elim (· ▸ hc.1) (h4 hp z)⟩

theorem splitMinimalChain_spec (P : Finset (Finset α)) (L : List (Finset α)) :
    let (pre, mid, suf) := splitMinimalChain P L
    pre ++ mid ++ suf = L ∧ (∀ z ∈ pre, z ∉ P) ∧ (∀ z ∈ suf, z ∉ P) ∧
      (∀ h : mid ≠ [], mid.head h ∈ P ∧ mid.getLast h ∈ P) ∧ ((∃ z ∈ L, z ∈ P) → mid ≠ []) := by
  have hpSpec : ∀ l, let (pre, rest) := splitPrefixNotMem P l
      pre ++ rest = l ∧ (∀ z ∈ pre, z ∉ P) ∧ (∀ h : rest ≠ [], rest.head h ∈ P) := fun l ↦ by
    induction l with
    | nil => simp [splitPrefixNotMem]
    | cons a t ih =>
      simp only [splitPrefixNotMem]; split_ifs with ha <;> [simp [ha]; skip]
      rcases ih with ⟨h1, h2, h3⟩
      exact ⟨by simp [h1], fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ ha) (h2 z), h3⟩
  dsimp only [splitMinimalChain]
  rcases hpSpec L with ⟨hp1, hp2, hp3⟩
  set pre := (splitPrefixNotMem P L).1; set rest := (splitPrefixNotMem P L).2
  rcases splitSuffixNotMem_spec P rest with ⟨hs1, hs2, hs3, hs4⟩
  set mid := (splitSuffixNotMem P rest).1
  refine ⟨by rw [List.append_assoc, hs1, hp1], hp2, hs2, fun hne ↦ ⟨?_, hs3 hne⟩,
    fun ⟨z, hzL, hzP⟩ hmid ↦ (List.mem_append.mp (hp1 ▸ hzL)).elim
      (fun h ↦ hp2 z h hzP) (fun h ↦ hs4 hmid z h hzP)⟩
  have hr : rest ≠ [] := fun h0 ↦ hne (List.append_eq_nil_iff.mp (hs1.trans h0)).1
  have h := congrArg List.head? hs1
  rw [List.head?_append_of_ne_nil _ hne, List.head?_eq_some_head hne,
    List.head?_eq_some_head hr] at h
  exact (Option.some_injective _ h) ▸ hp3 hr

/-- Greedy loop for Algorithm 3 (`DGH:alg:Come`): iteratively gathers `P`-elements into
`gathered` by moving non-`P` elements down via `moveDown` or up via `bubbleUp`. -/
@[expose] def comeTogetherLoop (k : ℕ) (P : Finset (Finset α))
    (gathered rest : List (Finset α)) : Bool × List (Finset α) :=
  match rest with
  | [] => (true, gathered)
  | y :: r =>
    if y ∈ P then comeTogetherLoop k P (gathered ++ [y]) r
    else if moveDown k gathered y then
      let res := comeTogetherLoop k P gathered r; (res.1, y :: res.2)
    else
      let res1 := bubbleUp k (fun z ↦ decide (z ∈ P)) y r
      if !res1.1 then (false, gathered ++ y :: r)
      else
        let sp := splitSuffixNotMem P res1.2
        if sp.1.length < (y :: r).length then
          let res2 := comeTogetherLoop k P gathered sp.1; (res2.1, res2.2 ++ sp.2)
        else (false, gathered ++ y :: r)
termination_by rest.length
decreasing_by
  all_goals first | (simp; done) | (simp only [sp, res1, List.length_cons] at *; omega)

/-- Algorithm 3 (`DGH:alg:Come`): decide whether `P` can be brought together into a contiguous
block inside the minimal chain `overlineP` via `ListSwapEquiv k`.
Note: `BruhatAppendix.tex:58` misprints `endPos - (curPos - pointer + 1)` where the active
interval length is `endPos - (curPos - pointer) + 1`. -/
@[expose] def comeTogether (k : ℕ) (P : Finset (Finset α)) (overlineP : List (Finset α)) :
    Bool × List (Finset α) :=
  match overlineP with
  | [] => (true, [])
  | a :: rest => if a ∈ P then comeTogetherLoop k P [a] rest else (false, a :: rest)

private lemma comeTogetherLoop_perm (k : ℕ) (P : Finset (Finset α)) :
    ∀ n : ℕ, ∀ rest gathered : List (Finset α), rest.length = n →
      (comeTogetherLoop k P gathered rest).2.Perm (gathered ++ rest) := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro rest gathered hlen; cases rest with
    | nil => rw [comeTogetherLoop]; simp
    | cons y r =>
      rw [comeTogetherLoop]; by_cases hyP : y ∈ P
      · simp only [hyP, ↓reduceIte]
        simpa [List.append_assoc] using ih r.length (by rw [← hlen]; simp) r (gathered ++ [y]) rfl
      · simp only [hyP, ↓reduceIte]; by_cases hmd : moveDown k gathered y = true
        · simp only [hmd, ↓reduceIte]
          exact ((ih r.length (by rw [← hlen]; simp) r gathered rfl).cons y).trans
            List.perm_middle.symm
        · simp only [hmd, Bool.false_eq_true, ↓reduceIte]
          by_cases hok1 : (bubbleUp k (fun z ↦ decide (z ∈ P)) y r).1 = true
          · simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; split_ifs with hlt
            · exact ((ih _ (by rw [← hlen]; exact hlt) _ gathered rfl).append_right _).trans (by
                simpa [List.append_assoc, (splitSuffixNotMem_spec P _).1] using
                  List.Perm.append_left gathered
                    (bubbleUp_length_and_perm k (fun z ↦ decide (z ∈ P)) _ r rfl y).2)
            · exact .refl _
          · simp [hok1]

/-- Correctness of Algorithm 3 (`DGH:alg:Come`): `comeTogether` succeeds on a minimal chain
`overlineP` starting in `P` iff `P` can be brought into a contiguous interval via
`ListSwapEquiv k`. -/
theorem comeTogether_spec {k : ℕ} (hk : 1 ≤ k) {P : Finset (Finset α)}
    {overlineP : List (Finset α)} (hnd : overlineP.Nodup)
    (hcard : ∀ z ∈ overlineP, z.card = k)
    (hhead : ∀ hne : overlineP ≠ [], overlineP.head hne ∈ P) :
    ((comeTogether k P overlineP).1 = true ↔
      ∃ L', ListSwapEquiv k overlineP L' ∧ IsIntervalList L' P) ∧
    ((comeTogether k P overlineP).1 = true →
      ListSwapEquiv k overlineP (comeTogether k P overlineP).2 ∧
      IsIntervalList (comeTogether k P overlineP).2 P) := by
  have loop : ∀ n : ℕ, ∀ rest gathered : List (Finset α), rest.length = n →
      (gathered ++ rest).Nodup → (∀ z ∈ gathered ++ rest, z.card = k) →
      (∀ p ∈ gathered, p ∈ P) →
      (((comeTogetherLoop k P gathered rest).1 = true ↔
        ∃ L', ListSwapEquiv k (gathered ++ rest) L' ∧ IsIntervalList L' P) ∧
       ((comeTogetherLoop k P gathered rest).1 = true →
        ListSwapEquiv k (gathered ++ rest) (comeTogetherLoop k P gathered rest).2 ∧
        IsIntervalList (comeTogetherLoop k P gathered rest).2 P)) := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
      intro rest gathered hlen hnd hcard hgath; cases rest with
      | nil =>
        rw [comeTogetherLoop]; simp only [List.append_nil]
        have hint : IsIntervalList gathered P := fun _ b _ _ _ h _ ↦ hgath b (listLt_mem_right h)
        exact ⟨iff_of_true (by simp) ⟨gathered, .refl, hint⟩, fun _ ↦ ⟨.refl, hint⟩⟩
      | cons y r =>
        have hcard_g : ∀ z ∈ gathered, z.card = k := fun z hz ↦ hcard z (by simp [hz])
        have hyng : y ∉ gathered := fun hm ↦ (List.nodup_append.mp hnd).2.2 y hm y (by simp) rfl
        by_cases hyP : y ∈ P
        · rw [comeTogetherLoop]; simpa [hyP, List.append_assoc] using
            ih r.length (by rw [← hlen]; simp) r (gathered ++ [y]) rfl
              (by simpa [List.append_assoc] using hnd) (by simpa [List.append_assoc] using hcard)
              fun p hp ↦ (List.mem_append.mp hp).elim (hgath p)
                fun h ↦ (List.mem_singleton.mp h) ▸ hyP
        · by_cases hmd : moveDown k gathered y = true
          · have hnd_gr : (gathered ++ r).Nodup :=
              hnd.sublist (List.Sublist.append_left (List.sublist_cons_self y r) gathered)
            obtain ⟨ih_iff, ih_snd⟩ := ih r.length (by rw [← hlen]; simp) r gathered rfl hnd_gr
              (fun z hz ↦ hcard z ((List.mem_append.mp hz).elim
                (fun h ↦ by simp [h]) fun h ↦ by simp [h])) hgath
            have hstep1 : ListSwapEquiv k (gathered ++ y :: r) (y :: (gathered ++ r)) := by
              simpa [List.append_assoc] using listSwapEquiv_append_right r
                (listSwapEquiv_moveDown hk hcard_g (hcard y (by simp)) hyng hmd)
            rw [comeTogetherLoop]; simp only [hyP, ↓reduceIte, hmd]
            have hsnd : (comeTogetherLoop k P gathered r).1 = true →
                ListSwapEquiv k (gathered ++ y :: r) (y :: (comeTogetherLoop k P gathered r).2) ∧
                IsIntervalList (y :: (comeTogetherLoop k P gathered r).2) P := by
              intro hok; obtain ⟨heq_r, hint_r⟩ := ih_snd hok
              have hp := comeTogetherLoop_perm k P r.length r gathered rfl
              exact ⟨hstep1.trans (listSwapEquiv_append_left [y] heq_r),
                isIntervalList_append_left (List.nodup_cons.mpr
                  ⟨fun hm ↦ (List.mem_append.mp (hp.mem_iff.mp hm)).elim hyng
                    (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1,
                   hp.nodup_iff.mpr hnd_gr⟩)
                  (fun z hz ↦ (List.mem_singleton.mp hz) ▸ hyP) hint_r⟩
            refine ⟨ih_iff.trans ⟨fun h ↦ ⟨_, hsnd (ih_iff.mpr h)⟩,
              fun ⟨L', heq', hint'⟩ ↦ ?_⟩, hsnd⟩
            have heq_f := listSwapEquiv_filter ((listSwapEquiv_symm hstep1).trans heq') (· != y)
            rw [filter_ne_head ((listSwapEquiv_perm hstep1).nodup_iff.mp hnd)] at heq_f
            exact ⟨L'.filter (· != y), heq_f, isIntervalList_filter hint' _⟩
          · have hnd_yr : (y :: r).Nodup := (List.nodup_append.mp hnd).2.1
            obtain ⟨hb_iff, hb_snd⟩ := bubbleUp_spec hk (fun z ↦ decide (z ∈ P)) hnd_yr
              (fun z hz ↦ hcard z (List.mem_append_right _ hz)) (decide_eq_false hyP)
            rw [comeTogetherLoop]; simp only [hyP, ↓reduceIte, Bool.eq_false_iff.mpr hmd]
            by_cases hok1 : (bubbleUp k (fun z ↦ decide (z ∈ P)) y r).1 = true
            · simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              set res1 := bubbleUp k (fun z ↦ decide (z ∈ P)) y r
              set sp := splitSuffixNotMem P res1.2
              obtain ⟨heq1, hbef1, _⟩ := hb_snd hok1
              obtain ⟨hl_b, hp_b⟩ := bubbleUp_length_and_perm k (fun z ↦ decide (z ∈ P)) _ r rfl y
              change res1.2.length = r.length + 1 at hl_b
              rcases splitSuffixNotMem_spec P res1.2 with ⟨hsp_eq, hsp_disj, hs3, _⟩
              change sp.1 ++ sp.2 = res1.2 at hsp_eq
              change ∀ h : sp.1 ≠ [], sp.1.getLast h ∈ P at hs3
              have hy_sp2 : y ∈ sp.2 := by
                by_contra hnsuf
                have hy_r1 : y ∈ res1.2 := (listSwapEquiv_perm heq1).mem_iff.mp List.mem_cons_self
                have hypre : y ∈ sp.1 := ((hsp_eq ▸ List.mem_append).mp hy_r1).resolve_right hnsuf
                have hne : sp.1 ≠ [] := List.ne_nil_of_mem hypre
                obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hypre
                have hi_lt : i < sp.1.length - 1 := lt_of_le_of_ne (Nat.le_pred_of_lt hi) fun e ↦
                  hyP <| (by
                    rw [← hxi, List.getLast_eq_getElem]; congr 1 : y = sp.1.getLast hne) ▸ hs3 hne
                have hp_yr := (listSwapEquiv_perm heq1).mem_iff.mpr
                  (hsp_eq ▸ List.mem_append_left _ (List.getLast_mem hne))
                have hpr := (List.mem_cons.mp hp_yr).resolve_left fun e ↦ hyP (e ▸ hs3 hne)
                exact listLt_asymm ((listSwapEquiv_perm heq1).nodup_iff.mp hnd_yr)
                  (hsp_eq ▸ listLt_append_iff.mpr (Or.inl ⟨i, sp.1.length - 1, hi,
                    Nat.pred_lt (List.length_pos_of_ne_nil hne).ne', hi_lt, hxi,
                    (List.getLast_eq_getElem hne).symm⟩))
                  (hbef1 _ hpr (decide_eq_true (hs3 hne)))
              have hlt_sp1 : sp.1.length < (y :: r).length := by
                have h1 := congrArg List.length hsp_eq; rw [List.length_append] at h1
                have h2 := List.length_pos_of_ne_nil (List.ne_nil_of_mem hy_sp2)
                simp only [List.length_cons]; omega
              simp only [hlt_sp1, ↓reduceIte]
              have hperm_g1 : (gathered ++ res1.2).Perm (gathered ++ y :: r) :=
                List.Perm.append_left gathered hp_b
              have hnd_gsp : (gathered ++ sp.1 ++ sp.2).Nodup := by
                rw [List.append_assoc, hsp_eq]; exact hperm_g1.nodup_iff.mpr hnd
              obtain ⟨ih_iff, ih_snd⟩ := ih sp.1.length (by rw [← hlen]; exact hlt_sp1) sp.1
                gathered rfl (List.nodup_append.mp hnd_gsp).1 (fun z hz ↦ hcard z
                  (hperm_g1.mem_iff.mp (by
                    rw [← hsp_eq, ← List.append_assoc]; exact List.mem_append_left _ hz))) hgath
              have hstep1 : ListSwapEquiv k (gathered ++ y :: r) (gathered ++ sp.1 ++ sp.2) := by
                rw [List.append_assoc, hsp_eq]; exact listSwapEquiv_append_left gathered heq1
              have hsnd : (comeTogetherLoop k P gathered sp.1).1 = true →
                  ListSwapEquiv k (gathered ++ y :: r)
                    ((comeTogetherLoop k P gathered sp.1).2 ++ sp.2) ∧
                  IsIntervalList ((comeTogetherLoop k P gathered sp.1).2 ++ sp.2) P := by
                intro hok2; obtain ⟨heq2, hint2⟩ := ih_snd hok2
                exact ⟨hstep1.trans (listSwapEquiv_append_right sp.2 heq2),
                  isIntervalList_append_right (((comeTogetherLoop_perm k P sp.1.length
                    sp.1 gathered rfl).append_right sp.2).nodup_iff.mpr hnd_gsp) hint2 hsp_disj⟩
              refine ⟨ih_iff.trans ⟨fun h ↦ ⟨_, hsnd (ih_iff.mpr h)⟩,
                fun ⟨L', heq', hint'⟩ ↦ ?_⟩, hsnd⟩
              have heq_f := listSwapEquiv_filter
                ((listSwapEquiv_symm hstep1).trans heq') (· ∉ sp.2)
              rw [filter_not_mem_right hnd_gsp] at heq_f
              exact ⟨L'.filter (· ∉ sp.2), heq_f, isIntervalList_filter hint' _⟩
            · simp only [Bool.eq_false_iff.mpr hok1, Bool.not_false, ↓reduceIte]
              refine ⟨iff_of_false (by simp) fun ⟨L', heq', hint'⟩ ↦ ?_, fun h ↦ by simp at h⟩
              obtain ⟨g₀, hg0, hsh_g0y⟩ : ∃ g₀ ∈ gathered, SharePacket g₀ y k := by
                by_contra hno; push Not at hno
                exact hmd ((moveDown_eq_true_iff hk hcard_g (hcard y (by simp)) hyng).mpr hno)
              have hlt_g0y : ListLt L' g₀ y := (listLt_iff_of_listSwapEquiv_sharePacket heq'
                hsh_g0y).mp (listLt_append_iff.mpr (Or.inr (Or.inr ⟨hg0, by simp⟩)))
              have heq_f := listSwapEquiv_filter heq' (· ∉ gathered)
              rw [filter_not_mem_left hnd] at heq_f
              exact hok1 <| hb_iff.mpr ⟨L'.filter (· ∉ gathered), heq_f, fun b hbr hbb ↦ by
                have hbP : b ∈ P := of_decide_eq_true hbb
                have hbL' : b ∈ L' := (listSwapEquiv_perm heq').mem_iff.mp
                  (List.mem_append_right gathered (List.mem_cons_of_mem y hbr))
                have hyL' : y ∈ L' := (listSwapEquiv_perm heq').mem_iff.mp
                  (List.mem_append_right gathered List.mem_cons_self)
                have hlt_by : ListLt L' b y := (listLt_trichotomous hbL' hyL').elim id
                  (·.elim (fun e ↦ absurd (e ▸ hbP) hyP)
                    fun h ↦ absurd (hint' (hgath g₀ hg0) hbP hlt_g0y h) hyP)
                have hbn : b ∉ gathered :=
                  fun m ↦ (List.nodup_append.mp hnd).2.2 b m b (by simp [hbr]) rfl
                exact (listLt_filter_iff (· ∉ gathered)).mpr
                  ⟨decide_eq_true hbn, decide_eq_true hyng, hlt_by⟩⟩
  cases overlineP with
  | nil =>
    simp only [comeTogether]
    have hint : IsIntervalList ([] : List (Finset α)) P := fun _ _ _ _ _ h _ ↦ by
      simp [ListLt] at h
    exact ⟨iff_of_true (by simp) ⟨[], .refl, hint⟩, fun _ ↦ ⟨.refl, hint⟩⟩
  | cons a rest =>
    have haP : a ∈ P := hhead (List.cons_ne_nil a rest)
    simp only [comeTogether, haP, ↓reduceIte]
    exact loop rest.length rest [a] rfl hnd hcard fun p hp ↦ (List.mem_singleton.mp hp) ▸ haP

private lemma comeTogether_perm (k : ℕ) (P : Finset (Finset α)) (overlineP : List (Finset α)) :
    (comeTogether k P overlineP).2.Perm overlineP := by
  cases overlineP with
  | nil => simp [comeTogether]
  | cons a rest =>
    simp only [comeTogether]; split_ifs
    · simpa using comeTogetherLoop_perm k P rest.length rest [a] rfl
    · exact .refl _

end ComeTogether

section FindFlip

variable {α : Type*}

/-- Decidable lexicographic comparison matching `HigherBruhat.lexLt`. -/
@[expose] def lexLtBool [LinearOrder α] (S T : Finset α) : Bool :=
  let D := symmDiff S T; if h : D.Nonempty then decide (D.min' h ∈ S) else false

theorem lexLtBool_eq_true_iff [LinearOrder α] (S T : Finset α) :
    lexLtBool S T = true ↔ lexLt S T := by
  dsimp only [lexLtBool]; by_cases hne : S = T
  · subst hne; simp [isStrictTotalOrder_lexLt.irrefl]
  · simp [Finset.symmDiff_nonempty.mpr hne, lexLt_iff_symmDiff_min' hne]

/-- Check whether consecutive entries of a list increase in lexicographic order. -/
@[expose] def isChainLexBool [LinearOrder α] : List (Finset α) → Bool
  | [] | [_] => true
  | a :: b :: t => lexLtBool a b && isChainLexBool (b :: t)

/-- Check whether `P` appears in lexicographic order within `L`. -/
@[expose] def isLexOrderedBool [LinearOrder α] (P : Finset (Finset α))
    (L : List (Finset α)) : Bool :=
  isChainLexBool (L.filter (· ∈ P))

private lemma isLexOrderedBool_iff [LinearOrder α] {V : Finset α} {k : ℕ}
    (ρ : AdmOrder V k) {X : Finset α} (hX : X ∈ V.powersetCard (k + 1)) :
    isLexOrderedBool (packet X k) ρ.toFinsetOrder.toList = true ↔ X ∉ invSet ρ := by
  have hc : ∀ l : List (Finset α), isChainLexBool l = true ↔ l.Pairwise lexLt := fun l ↦ by
    induction l with
    | nil => simp [isChainLexBool]
    | cons a t ih => cases t with
      | nil => simp [isChainLexBool]
      | cons b u =>
        simp only [isChainLexBool, Bool.and_eq_true, lexLtBool_eq_true_iff, ih]
        exact ⟨fun ⟨hab, hpw⟩ ↦ List.pairwise_cons.mpr ⟨fun z hz ↦ (List.mem_cons.mp hz).elim
            (· ▸ hab) fun hzu ↦ isStrictTotalOrder_lexLt.trans _ _ _ hab
              (List.rel_of_pairwise_cons hpw hzu), hpw⟩,
          fun hpw ↦ let h1 := List.pairwise_cons.mp hpw; ⟨h1.1 b (by simp), h1.2⟩⟩
  rw [isLexOrderedBool, hc, not_mem_invSet_iff_forall hX]
  set P := packet X k; set L := ρ.toFinsetOrder.toList
  have hfpw : (L.filter (· ∈ P)).Pairwise (ListLt L) := ρ.toFinsetOrder.pairwise_lt.filter _
  refine ⟨fun hpw a b ha hb hab ↦ ?_,
    fun hlex ↦ List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_⟩
  · rcases ρ.lt_trichotomous (packet_subset_powersetCard hX ha)
        (packet_subset_powersetCard hX hb) with hlt | rfl | hgt
    · exact hlt
    · exact absurd hab (isStrictTotalOrder_lexLt.irrefl a)
    · obtain ⟨i', j', hi', hj', hij', he1, he2⟩ :=
        (listLt_filter_iff (· ∈ P)).mpr ⟨decide_eq_true hb, decide_eq_true ha, hgt⟩
      have hba : lexLt b a := he1 ▸ he2 ▸ List.pairwise_iff_getElem.mp hpw i' j' hi' hj' hij'
      exact absurd (isStrictTotalOrder_lexLt.trans _ _ _ hab hba)
        (isStrictTotalOrder_lexLt.irrefl _)
  · have hlt := List.pairwise_iff_getElem.mp hfpw i j hi hj hij
    have haP := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hi)).2
    have hbP := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hj)).2
    rcases lexLt_trichotomous ((L.filter (· ∈ P))[i]) ((L.filter (· ∈ P))[j]) with hl | he | hg
    · exact hl
    · exact absurd (he ▸ hlt) (ρ.lt_irrefl _)
    · exact absurd (ρ.lt_trans hlt (hlex hbP haP hg)) (ρ.lt_irrefl _)

private lemma comeTogether_split_out [LinearOrder α] {V : Finset α} {k : ℕ} (hk : 1 ≤ k)
    (ρ : AdmOrder V k) {X : Finset α} (_hX : X ∈ V.powersetCard (k + 1)) :
    let P := packet X k; let L := ρ.toFinsetOrder.toList; let sp := splitMinimalChain P L
    ((comeTogether k P sp.2.1).1 = true ↔
      ∃ L', ListSwapEquiv k sp.2.1 L' ∧ IsIntervalList L' P) ∧
    ((comeTogether k P sp.2.1).1 = true →
      ListSwapEquiv k L (sp.1 ++ (comeTogether k P sp.2.1).2 ++ sp.2.2) ∧
      IsIntervalList (sp.1 ++ (comeTogether k P sp.2.1).2 ++ sp.2.2) P) := by
  dsimp only
  set P := packet X k; set L := ρ.toFinsetOrder.toList; set sp := splitMinimalChain P L
  rcases splitMinimalChain_spec P L with ⟨hsp1, hspA, hspC, hspHL, _⟩
  change sp.1 ++ sp.2.1 ++ sp.2.2 = ρ.toFinsetOrder.toList at hsp1
  have hnd_L : (sp.1 ++ sp.2.1 ++ sp.2.2).Nodup := hsp1 ▸ ρ.toFinsetOrder.nodup
  have hct := comeTogether_spec hk (List.nodup_append.mp (List.nodup_append.mp hnd_L).1).2.1
    (fun z hz ↦ (Finset.mem_powersetCard.mp ((ρ.toFinsetOrder.mem_toList_iff z).mp
      (hsp1 ▸ List.mem_append_left _ (List.mem_append_right _ hz)))).2) fun h ↦ (hspHL h).1
  refine ⟨hct.1, fun hok ↦ ?_⟩
  obtain ⟨heq_mid, hint_mid⟩ := hct.2 hok
  have heq_L : ListSwapEquiv k L (sp.1 ++ (comeTogether k P sp.2.1).2 ++ sp.2.2) := by
    change ListSwapEquiv k ρ.toFinsetOrder.toList _
    exact hsp1 ▸ listSwapEquiv_append_right _ (listSwapEquiv_append_left _ heq_mid)
  have hnd_out : (sp.1 ++ (comeTogether k P sp.2.1).2 ++ sp.2.2).Nodup :=
    (listSwapEquiv_perm heq_L).nodup_iff.mp ρ.toFinsetOrder.nodup
  rw [List.append_assoc] at hnd_out; refine ⟨heq_L, ?_⟩; rw [List.append_assoc]
  exact isIntervalList_append_left hnd_out hspA
    (isIntervalList_append_right (List.nodup_append.mp hnd_out).2.1 hint_mid hspC)

/-- Algorithm 1 (`DGH:alg:Flip`): finite set of `(k + 1)`-sets `X ⊆ V` whose packet is
lexicographically ordered in `ρ` and can be brought together into a contiguous block. -/
@[expose] def findFlip [LinearOrder α] {V : Finset α} (k : ℕ) (ρ : AdmOrder V k) :
    Finset (Finset α) :=
  (V.powersetCard (k + 1)).filter fun X ↦
    let P := packet X k
    isLexOrderedBool P ρ.toFinsetOrder.toList &&
      (comeTogether k P (splitMinimalChain P ρ.toFinsetOrder.toList).2.1).1

/-- Membership characterization for `findFlip k ρ` (`DGH:eqn:Nlex`). -/
theorem mem_findFlip_iff [LinearOrder α] {V : Finset α} {k : ℕ} (hk : 1 ≤ k)
    (ρ : AdmOrder V k) {X : Finset α} :
    X ∈ findFlip k ρ ↔ X ∈ V.powersetCard (k + 1) ∧
      X ∈ flippablePacketsQ (Quotient.mk (higherBruhatOrderSetoid V k) ρ) ∧ X ∉ invSet ρ := by
  simp only [findFlip, Finset.mem_filter, Bool.and_eq_true]
  refine and_congr_right fun hX ↦ ?_; rw [isLexOrderedBool_iff ρ hX]
  set P := packet X k; set L := ρ.toFinsetOrder.toList; set sp := splitMinimalChain P L
  have hsp1 : sp.1 ++ sp.2.1 ++ sp.2.2 = L := (splitMinimalChain_spec P L).1
  obtain ⟨hct_iff, hct_snd⟩ := comeTogether_split_out hk ρ hX
  refine ⟨fun ⟨hlex, hcome⟩ ↦ ⟨?_, hlex⟩, fun ⟨hfl, hlex⟩ ↦ ⟨hlex, ?_⟩⟩
  · obtain ⟨heq_L, _⟩ := hct_snd hcome
    obtain ⟨ρ'', hto'', heq''⟩ := exists_admOrder_of_listSwapEquiv ρ heq_L
    exact mem_flippablePacketsQ.mpr ⟨ρ'', Quotient.sound (elemEquiv_symm heq''),
      mem_flippablePackets.mpr
        ⟨hX, by change IsIntervalList ρ''.toFinsetOrder.toList P; rwa [hto'']⟩⟩
  · obtain ⟨σ, hq, hflσ⟩ := mem_flippablePacketsQ.mp hfl
    have heq_σ : ListSwapEquiv k L σ.toFinsetOrder.toList :=
      (listSwapEquiv_iff_elemEquiv ρ σ).mpr (elemEquiv_symm (Quotient.exact hq))
    have hnd_L : (sp.1 ++ (sp.2.1 ++ sp.2.2)).Nodup := by
      have h0 : (sp.1 ++ sp.2.1 ++ sp.2.2).Nodup := hsp1 ▸ ρ.toFinsetOrder.nodup
      simpa [List.append_assoc] using h0
    have heq_f := listSwapEquiv_filter (listSwapEquiv_filter heq_σ (· ∉ sp.1)) (· ∉ sp.2.2)
    have hL_eq : L = sp.1 ++ (sp.2.1 ++ sp.2.2) := by simpa [List.append_assoc] using hsp1.symm
    rw [hL_eq, filter_not_mem_left hnd_L,
      filter_not_mem_right (List.nodup_append.mp hnd_L).2.1] at heq_f
    exact hct_iff.mpr ⟨_, heq_f,
      isIntervalList_filter (isIntervalList_filter (mem_flippablePackets.mp hflσ).2 _) _⟩

/-- Theorem `DGH:eqn:Nlex` (`BruhatAppendix.tex:136-141`): for `1 ≤ k`, `findFlip k ρ`
returns precisely $N([\rho])_{\mathrm{lex}}$. -/
theorem findFlip_eq_flippablePacketsQ_lex [LinearOrder α] {V : Finset α} {k : ℕ}
    (hk : 1 ≤ k) (ρ : AdmOrder V k) :
    findFlip k ρ = TargetLexFlippable V k ρ := by
  ext X; rw [mem_findFlip_iff hk ρ, mem_targetLexFlippable]

/-- Reverse the contiguous `P`-block inside `L`. -/
@[expose] def flipPacketInList [DecidableEq α] (P : Finset (Finset α)) (L : List (Finset α)) :
    List (Finset α) :=
  let sp := splitMinimalChain P L; sp.1 ++ sp.2.1.reverse ++ sp.2.2

private lemma listLt_reverse_middle_iff {β : Type*} {A B C : List β} {P : Finset β}
    (hA : ∀ z ∈ A, z ∉ P) (hB : ∀ z ∈ B, z ∈ P) (hC : ∀ z ∈ C, z ∉ P) {u v : β} :
    ListLt (A ++ B.reverse ++ C) u v ↔
      (u ∈ P ∧ v ∈ P ∧ ListLt (A ++ B ++ C) v u) ∨
      (¬ (u ∈ P ∧ v ∈ P) ∧ ListLt (A ++ B ++ C) u v) := by
  simp only [List.append_assoc, listLt_append_iff, List.mem_append, listLt_reverse_iff,
    List.mem_reverse]
  by_cases hu : u ∈ P <;> by_cases hv : v ∈ P
  · have huA : u ∉ A := fun h ↦ hA _ h hu; have hvA : v ∉ A := fun h ↦ hA _ h hv
    have huC : u ∉ C := fun h ↦ hC _ h hu; have hvC : v ∉ C := fun h ↦ hC _ h hv
    simp [hu, hv, huA, hvA, huC, hvC, show ¬ ListLt A u v from fun h ↦ huA (listLt_mem_left h),
      show ¬ ListLt A v u from fun h ↦ hvA (listLt_mem_left h),
      show ¬ ListLt C u v from fun h ↦ huC (listLt_mem_left h),
      show ¬ ListLt C v u from fun h ↦ hvC (listLt_mem_left h)]
  · have hvB : v ∉ B := fun h ↦ hv (hB _ h)
    simp [hv, hvB, show ¬ ListLt B u v from fun h ↦ hvB (listLt_mem_right h),
      show ¬ ListLt B v u from fun h ↦ hvB (listLt_mem_left h)]
  all_goals
    have huB : u ∉ B := fun h ↦ hu (hB _ h)
    simp [hu, huB, show ¬ ListLt B u v from fun h ↦ huB (listLt_mem_left h),
      show ¬ ListLt B v u from fun h ↦ huB (listLt_mem_right h)]

private lemma finsetOrder_flipPacketInList_eq [LinearOrder α] {V : Finset α} {k : ℕ}
    {ρ'' : AdmOrder V k} {X : Finset α} (hfl'' : X ∈ flippablePackets ρ'')
    {fo' : FinsetOrder (V.powersetCard k)}
    (hto : fo'.toList = flipPacketInList (packet X k) ρ''.toFinsetOrder.toList) :
    fo' = (packetFlip ρ'' hfl'').toFinsetOrder := by
  by_contra hne; obtain ⟨pre, suf, u, v, hsplit, hvu⟩ := fo'.exists_adj_discord_of_ne hne
  have huv_fo : ListLt fo'.toList u v := ⟨pre.length, pre.length + 1, by simp [hsplit],
    by simp [hsplit], by omega, by simp [hsplit], by simp [hsplit]⟩
  rw [hto] at huv_fo; dsimp only [flipPacketInList] at huv_fo
  set P := packet X k; set L := ρ''.toFinsetOrder.toList
  rcases splitMinimalChain_spec P L with ⟨hsp', hA', hC', hHL, _⟩
  set sp := splitMinimalChain P L
  change sp.1 ++ sp.2.1 ++ sp.2.2 = L at hsp'
  change (∀ z ∈ sp.1, z ∉ P) at hA'; change (∀ z ∈ sp.2.2, z ∉ P) at hC'
  change ∀ h : sp.2.1 ≠ [], sp.2.1.head h ∈ P ∧ sp.2.1.getLast h ∈ P at hHL
  have hB' : ∀ z ∈ sp.2.1, z ∈ P := fun z hz ↦ by
    have hne' : sp.2.1 ≠ [] := List.ne_nil_of_mem hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    by_cases hi0 : i = 0
    · subst hi0; simpa [List.head_eq_getElem] using (hHL hne').1
    · by_cases hil : i = sp.2.1.length - 1
      · simpa [List.getLast_eq_getElem hne', hil] using (hHL hne').2
      · have hint : IsIntervalList L P := (mem_flippablePackets.mp hfl'').2
        exact hint (hHL hne').1 (hHL hne').2
          (hsp' ▸ listLt_append_iff.mpr (Or.inl (listLt_append_iff.mpr (Or.inr (Or.inl
            ⟨0, i, List.length_pos_of_ne_nil hne', hi, by omega,
             (List.head_eq_getElem hne').symm, rfl⟩)))))
          (hsp' ▸ listLt_append_iff.mpr (Or.inl (listLt_append_iff.mpr (Or.inr (Or.inl
            ⟨i, sp.2.1.length - 1, hi, Nat.pred_lt (List.length_pos_of_ne_nil hne').ne',
             by omega, rfl, (List.getLast_eq_getElem hne').symm⟩)))))
  have huv_rhs := (listLt_reverse_middle_iff hA' hB' hC').mp huv_fo
  rw [hsp'] at huv_rhs
  exact (packetFlip ρ'' hfl'').lt_asymm ((lt_packetFlip_iff ρ'' hfl'').mpr huv_rhs) hvu

private lemma sublist_of_pairwise_lt {β : Type*} [LinearOrder β] :
    ∀ {l₁ l₂ : List β}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x ∈ l₁, x ∈ l₂) → List.Sublist l₁ l₂
  | [], _, _, _, _ => List.nil_sublist _
  | x :: _, [], _, _, hsub => absurd (hsub x (by simp)) (by simp)
  | x :: r, y :: t, hp1, hp2, hsub => by
    have ⟨hx1, hpr⟩ := List.pairwise_cons.mp hp1; have ⟨hy2, hpt⟩ := List.pairwise_cons.mp hp2
    by_cases hxy : x = y
    · subst hxy
      exact List.Sublist.cons_cons x (sublist_of_pairwise_lt hpr hpt fun z hz ↦
        (List.mem_cons.mp (hsub z (by simp [hz]))).resolve_left fun e ↦
          lt_irrefl x (e ▸ hx1 z hz))
    · refine List.Sublist.cons y (sublist_of_pairwise_lt hp1 hpt fun z hz ↦
        (List.mem_cons.mp (hsub z (by simp [hz]))).resolve_left ?_); rintro rfl
      rcases List.mem_cons.mp hz with rfl | hzr
      · exact hxy rfl
      · exact lt_asymm (hx1 z hzr)
          (hy2 x ((List.mem_cons.mp (hsub x (by simp))).resolve_left hxy))

/-- Construct the flipped admissible `k`-order for `(k + 1)`-set `X` if `X` is lexicographically
ordered in `ρ` and its packet can be brought together. -/
def flipPacketOrder? [LinearOrder α] {V : Finset α} (k : ℕ)
    (ρ : AdmOrder V k) (X : Finset α) : Option (AdmOrder V k) :=
  if hX : X ∈ V.powersetCard (k + 1) then
    let P := packet X k; let L := ρ.toFinsetOrder.toList
    let sp := splitMinimalChain P L; let ct := comeTogether k P sp.2.1
    if hok : isLexOrderedBool P L && ct.1 then
      let L'' := sp.1 ++ ct.2 ++ sp.2.2; let L' := flipPacketInList P L''
      have hsp1 : sp.1 ++ sp.2.1 ++ sp.2.2 = L := (splitMinimalChain_spec P L).1
      have hsp2 : (splitMinimalChain P L'').1 ++ (splitMinimalChain P L'').2.1 ++
          (splitMinimalChain P L'').2.2 = L'' := (splitMinimalChain_spec P L'').1
      have hp1 : L'.Perm L'' :=
        (((List.reverse_perm _).append_left _).append_right _).trans (by rw [hsp2])
      have hp : L'.Perm L := hp1.trans
        ((((comeTogether_perm k P sp.2.1).append_left sp.1).append_right sp.2.2).trans
          (by rw [hsp1]))
      let fo' : FinsetOrder (V.powersetCard k) :=
        { toList := L', nodup := hp.nodup_iff.mpr ρ.toFinsetOrder.nodup,
          mem_toList_iff x := hp.mem_iff.trans (ρ.toFinsetOrder.mem_toList_iff x) }
      some ⟨fo', by
        by_cases hk : 1 ≤ k
        · obtain ⟨heq_L, _⟩ := (comeTogether_split_out hk ρ hX).2
            ((Bool.and_eq_true _ _).mp hok).2
          obtain ⟨ρ'', hto'', _⟩ := exists_admOrder_of_listSwapEquiv ρ heq_L
          have hfl'' : X ∈ flippablePackets ρ'' := mem_flippablePackets.mpr
            ⟨hX, by change IsIntervalList ρ''.toFinsetOrder.toList P; rwa [hto'']⟩
          have hfo : fo' = (packetFlip ρ'' hfl'').toFinsetOrder :=
            finsetOrder_flipPacketInList_eq hfl''
              (by change L' = _; dsimp only [L', L'']; rw [hto''])
          exact hfo ▸ (packetFlip ρ'' hfl'').admissible
        · intro _ _; left; intro a b ha hb hab
          have hk0 : k = 0 := by omega
          rw [Finset.card_eq_zero.mp ((mem_packet.mp ha).2.trans hk0),
            Finset.card_eq_zero.mp ((mem_packet.mp hb).2.trans hk0)] at hab
          exact absurd hab (isStrictTotalOrder_lexLt.irrefl ∅)⟩
    else none
  else none

/-- Algorithm 1 (`DGH:alg:Flip`): list of adjacent upward flipped admissible `k`-orders
obtained from `ρ` by bringing each lexicographically ordered flippable packet together and
reversing its block. -/
def findFlipOrders [LinearOrder α] {V : Finset α} (k : ℕ) (ρ : AdmOrder V k) :
    List (AdmOrder V k) :=
  (((V.sort (· ≤ ·)).sublistsLen (k + 1)).map List.toFinset).filterMap (flipPacketOrder? k ρ)

/-- Specification of `findFlipOrders` (`DGH:alg:Flip`): every returned order `ρ'` flips a
packet `X ∈ findFlip k ρ` in an elementary-equivalent order `ρ''` and satisfies
`invSet ρ' = insert X (invSet ρ)`, and conversely every `X ∈ findFlip k ρ` is realized. -/
theorem findFlipOrders_spec [LinearOrder α] {V : Finset α} {k : ℕ} (hk : 1 ≤ k)
    (ρ : AdmOrder V k) :
    (∀ ρ' ∈ findFlipOrders k ρ, ∃ X ∈ findFlip k ρ,
      ∃ (ρ'' : AdmOrder V k) (hfl : X ∈ flippablePackets ρ''),
        ElemEquiv ρ ρ'' ∧ ρ' = packetFlip ρ'' hfl ∧ invSet ρ' = insert X (invSet ρ)) ∧
    (∀ X ∈ findFlip k ρ, ∃ ρ' ∈ findFlipOrders k ρ,
      ∃ (ρ'' : AdmOrder V k) (hfl : X ∈ flippablePackets ρ''),
        ElemEquiv ρ ρ'' ∧ ρ' = packetFlip ρ'' hfl ∧ invSet ρ' = insert X (invSet ρ)) := by
  have hspec : ∀ {X}, ((∃ ρ', flipPacketOrder? k ρ X = some ρ') ↔ X ∈ findFlip k ρ) ∧
      (∀ ρ', flipPacketOrder? k ρ X = some ρ' → X ∈ findFlip k ρ ∧
        ∃ (ρ'' : AdmOrder V k) (hfl : X ∈ flippablePackets ρ''),
          ElemEquiv ρ ρ'' ∧ ρ' = packetFlip ρ'' hfl ∧ invSet ρ' = insert X (invSet ρ)) := by
    intro X; dsimp only [flipPacketOrder?]; split_ifs with hX hok
    · have hfind : X ∈ findFlip k ρ := by simpa [findFlip, Finset.mem_filter, hX] using hok
      obtain ⟨hlex_b, hcome⟩ := Bool.and_eq_true _ _ |>.mp hok
      have hnot : X ∉ invSet ρ := (isLexOrderedBool_iff ρ hX).mp hlex_b
      obtain ⟨heq_L, _⟩ := (comeTogether_split_out hk ρ hX).2 hcome
      obtain ⟨ρ'', hto'', heq''⟩ := exists_admOrder_of_listSwapEquiv ρ heq_L
      have hfl'' : X ∈ flippablePackets ρ'' := mem_flippablePackets.mpr
        ⟨hX, by change IsIntervalList ρ''.toFinsetOrder.toList (packet X k); rwa [hto'']⟩
      have hinv' : invSet (packetFlip ρ'' hfl'') = insert X (invSet ρ) := by
        rw [admFlip_invSet_of_notMem hk ρ'' hfl'' (invSet_eq_of_elemEquiv heq'' ▸ hnot),
          ← invSet_eq_of_elemEquiv heq'']
      refine ⟨iff_of_true ⟨_, rfl⟩ hfind, fun ρ' hsome ↦ ?_⟩
      have heq_ord : ρ' = packetFlip ρ'' hfl'' := AdmOrder.ext <|
        finsetOrder_flipPacketInList_eq hfl'' <| by
          cases hsome; change flipPacketInList _ _ = _; rw [hto'']
      exact ⟨hfind, ρ'', hfl'', heq'', heq_ord, heq_ord ▸ hinv'⟩
    · exact ⟨iff_of_false (by simp) fun hm ↦
        hok (by simpa [findFlip] using (Finset.mem_filter.mp hm).2), fun _ h ↦ by simp at h⟩
    · exact ⟨iff_of_false (by simp) fun hm ↦ hX (Finset.mem_filter.mp hm).1,
        fun _ h ↦ by simp at h⟩
  refine ⟨fun ρ' hmem ↦ ?_, fun X hXf ↦ ?_⟩
  · obtain ⟨X, _, hsome⟩ := List.mem_filterMap.mp hmem
    obtain ⟨hXf, rest⟩ := hspec.2 ρ' hsome; exact ⟨X, hXf, rest⟩
  · obtain ⟨ρ', hsome⟩ := hspec.1.mpr hXf
    obtain ⟨hXV, hXc⟩ := Finset.mem_powersetCard.mp ((mem_findFlip_iff hk ρ).mp hXf).1
    have hmemL : X ∈ ((V.sort (· ≤ ·)).sublistsLen (k + 1)).map List.toFinset := by
      simp only [List.mem_map, List.mem_sublistsLen]
      exact ⟨X.sort (· ≤ ·), ⟨sublist_of_pairwise_lt (Finset.sortedLT_sort X).pairwise
          (Finset.sortedLT_sort V).pairwise fun z hz ↦
            (Finset.mem_sort (· ≤ ·)).mpr (hXV ((Finset.mem_sort (· ≤ ·)).mp hz)),
        by rw [Finset.length_sort, hXc]⟩, Finset.ext fun _ ↦ by simp⟩
    exact ⟨ρ', List.mem_filterMap.mpr ⟨X, hmemL, hsome⟩, (hspec.2 ρ' hsome).2⟩

end FindFlip

end Papers.arxiv_2105_15181
