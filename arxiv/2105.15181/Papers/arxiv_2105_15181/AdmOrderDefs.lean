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

public import Papers.arxiv_2105_15181.PathOrders

import Mathlib.Data.Finset.Prod

/-!
# Admissible `J`-Orders, Inversion Sets, and Packet Flips (`arXiv:2105.15181v1`)

Formalization of admissible `J`-orders and packet flips from Daniel Hothem,
*Extending Higher Bruhat Orders to non-longest words in $S_n$* (`arXiv:2105.15181v1`, §3):

* Shared order and packet helpers (`lexLt_asymm`, `erase_comm_set`, `finsetOrder_eq_of_lt_iff`,
  `not_both_mem_packet_of_ne`, `mem_powersetCard_of_packet_ne`, `SwapStep`, `SwapEquiv`,
  `swapEquiv_of_sharePacket`, `flipIntervalOrder`, `lt_flipIntervalOrder_iff`)
* `IsAdmissibleOn`, `AdmOrderOn`, `admOrderEquivAdmOrderOnFull`, `admOrderRestrictPrefix`,
  and `pathToSet_toAdmOrderOn`
* `invSetOn`, `AdmOrderOn.lt_of_invSetOn`, `invSetOn_pathToSet_toAdmOrderOn`,
  `flippablePacketsOn`, `packetFlipOn`, `invSetOn_packetFlipOn`, and `AdmOrderOn.swapAdj`

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_15181

open HigherBruhat

section SharedHelpers

/-- Asymmetry of lexicographic comparison on finite sets. -/
theorem lexLt_asymm {α : Type*} [LinearOrder α] {a b : Finset α} (h : lexLt a b) :
    ¬ lexLt b a :=
  fun hba ↦ isStrictTotalOrder_lexLt.irrefl _ (isStrictTotalOrder_lexLt.trans _ _ _ h hba)

/-- Erasing two elements from a `Finset` commutes. -/
theorem erase_comm_set {α : Type*} [DecidableEq α] (a b : α) (X : Finset α) :
    (X.erase a).erase b = (X.erase b).erase a := by
  ext z; simp only [Finset.mem_erase]; tauto

/-- Two `FinsetOrder S` agreeing on `<` are equal. -/
theorem finsetOrder_eq_of_lt_iff {β : Type*} {S : Finset β} {f₁ f₂ : FinsetOrder S}
    (h : ∀ ⦃a b : β⦄, f₁.lt a b ↔ f₂.lt a b) : f₁ = f₂ := by
  by_contra hne; obtain ⟨pre, suf, a, b, hsplit, hba⟩ := f₁.exists_adj_discord_of_ne hne
  exact f₂.lt_asymm (h.mp ⟨pre.length, pre.length + 1, by simp [hsplit], by simp [hsplit],
    by omega, by simp [hsplit], by simp [hsplit]⟩) hba

/-- Two distinct `k`-sets in `packet Y k` cannot both belong to a distinct `packet X k`. -/
theorem not_both_mem_packet_of_ne {α : Type*} {V X Y : Finset α} {k : ℕ}
    (hXv : X ∈ V.powersetCard (k + 1)) (hYv : Y ∈ V.powersetCard (k + 1)) (hYX : Y ≠ X)
    {u v : Finset α} (huv : u ≠ v) (huY : u ∈ packet Y k) (hvY : v ∈ packet Y k) :
    ¬ (u ∈ packet X k ∧ v ∈ packet X k) := fun ⟨huX, hvX⟩ ↦ by
  classical
  have hu' := mem_packet.mp huY; have hv' := mem_packet.mp hvY
  have hk : 1 ≤ k := by
    by_contra hk0; have h0 : k = 0 := by omega
    subst h0; exact huv ((Finset.card_eq_zero.mp hu'.2).trans (Finset.card_eq_zero.mp hv'.2).symm)
  have hcard : (u ∩ v).card = k - 1 := (sharePacket_iff_card_inter' hk hu'.2 hv'.2 huv).mp
    ⟨X, (Finset.mem_powersetCard.mp hXv).2, huX, hvX⟩
  obtain ⟨_, _, huniq⟩ := (sharePacket_iff_card_inter hk hu'.2 hv'.2 huv).mp hcard
  exact hYX ((huniq Y ⟨(Finset.mem_powersetCard.mp hYv).2, huY, hvY⟩).trans
    (huniq X ⟨(Finset.mem_powersetCard.mp hXv).2, huX, hvX⟩).symm)

/-- If two distinct `m`-sets in `V.powersetCard m` lie in `packet X m` with `X.card = m + 1`,
then `X ∈ V.powersetCard (m + 1)`. -/
theorem mem_powersetCard_of_packet_ne {α : Type*} {V : Finset α} {m : ℕ}
    {X a b : Finset α} (hXc : X.card = m + 1) (haS : a ∈ V.powersetCard m)
    (hbS : b ∈ V.powersetCard m) (hne : a ≠ b) (haX : a ∈ packet X m)
    (hbX : b ∈ packet X m) : X ∈ V.powersetCard (m + 1) := by
  classical
  have hlt : (a ∩ b).card < a.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left, fun heq ↦ hne (Finset.eq_of_subset_of_card_le
      (heq ▸ Finset.inter_subset_right) (by rw [(mem_packet.mp haX).2, (mem_packet.mp hbX).2]))⟩)
  have := Finset.card_union_add_card_inter a b
  have := Finset.card_le_card (Finset.union_subset (mem_packet.mp haX).1 (mem_packet.mp hbX).1)
  have heq : a ∪ b = X := Finset.eq_of_subset_of_card_le
    (Finset.union_subset (mem_packet.mp haX).1 (mem_packet.mp hbX).1)
    (by have := (mem_packet.mp haX).2; have := (mem_packet.mp hbX).2; omega)
  exact heq ▸ Finset.mem_powersetCard.mpr ⟨Finset.union_subset
    (Finset.mem_powersetCard.mp haS).1 (Finset.mem_powersetCard.mp hbS).1, heq ▸ hXc⟩

private noncomputable def discordCountOn {α : Type*} {S : Finset (Finset α)}
    (f₁ f₂ : FinsetOrder S) : ℕ := by
  classical exact ((S ×ˢ S).filter fun p ↦ f₁.lt p.1 p.2 ∧ f₂.lt p.2 p.1).card

private lemma discordCountOn_swapAdj_lt {α : Type*} {S : Finset (Finset α)}
    {f₁ f₂ : FinsetOrder S} {pre suf : List (Finset α)} {a b : Finset α}
    (hsplit : f₁.toList = pre ++ [a, b] ++ suf) (hba : f₂.lt b a) :
    discordCountOn (f₁.swapAdj hsplit) f₂ < discordCountOn f₁ f₂ := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun ⟨u, v⟩ hp ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    rcases (f₁.lt_swapAdj_iff hsplit (x := u) (y := v)).mp hp.2.1 with ⟨huv, _⟩ | ⟨rfl, rfl⟩
    · exact ⟨hp.1, huv, hp.2.2⟩
    · exact absurd hp.2.2 (f₂.lt_asymm hba)
  · have hab : f₁.lt a b := ⟨pre.length, pre.length + 1, by simp [hsplit], by simp [hsplit],
      by omega, by simp [hsplit], by simp [hsplit]⟩
    have hm : (a, b) ∈ (S ×ˢ S).filter fun p ↦ f₁.lt p.1 p.2 ∧ f₂.lt p.2 p.1 := by
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(f₁.mem_toList_iff a).mp (by rw [hsplit]; simp),
        (f₁.mem_toList_iff b).mp (by rw [hsplit]; simp)⟩, hab, hba⟩
    rw [← heq, Finset.mem_filter] at hm
    rcases (f₁.lt_swapAdj_iff hsplit (x := a) (y := b)).mp hm.2.1 with ⟨_, hnot⟩ | ⟨rfl, _⟩
    · exact hnot ⟨rfl, rfl⟩
    · exact f₁.lt_irrefl a hab

/-- Single elementary adjacent swap of two `m`-sets sharing no `m`-packet in `FinsetOrder S`. -/
@[expose] def SwapStep {α : Type*} (m : ℕ) {S : Finset (Finset α)}
    (f₁ f₂ : FinsetOrder S) : Prop :=
  ∃ pre suf a b, f₁.toList = pre ++ [a, b] ++ suf ∧ f₂.toList = pre ++ [b, a] ++ suf ∧
    ¬ SharePacket a b m

theorem swapStep_iff {α : Type*} {m : ℕ} {S : Finset (Finset α)} {f₁ f₂ : FinsetOrder S} :
    SwapStep m f₁ f₂ ↔ ∃ pre suf a b, f₁.toList = pre ++ [a, b] ++ suf ∧
      f₂.toList = pre ++ [b, a] ++ suf ∧ ¬ SharePacket a b m := Iff.rfl

/-- Reflexive-transitive closure of `SwapStep m` on `FinsetOrder S`. -/
@[expose] def SwapEquiv {α : Type*} (m : ℕ) {S : Finset (Finset α)} :
    FinsetOrder S → FinsetOrder S → Prop :=
  Relation.ReflTransGen (SwapStep m)

theorem swapEquiv_def {α : Type*} (m : ℕ) {S : Finset (Finset α)} :
    @SwapEquiv α m S = Relation.ReflTransGen (SwapStep m) := rfl

/-- Two `FinsetOrder S` agreeing on all `SharePacket a b m` pairs are `SwapEquiv m`-equivalent. -/
theorem swapEquiv_of_sharePacket {α : Type*} {m : ℕ} {S : Finset (Finset α)}
    {f₁ f₂ : FinsetOrder S}
    (h : ∀ ⦃a b : Finset α⦄, a ∈ S → b ∈ S → SharePacket a b m → (f₁.lt a b ↔ f₂.lt a b)) :
    SwapEquiv m f₁ f₂ := by
  suffices hs : ∀ n : ℕ, ∀ g : FinsetOrder S, discordCountOn g f₂ = n →
      (∀ ⦃a b⦄, a ∈ S → b ∈ S → SharePacket a b m → (g.lt a b ↔ f₂.lt a b)) →
      SwapEquiv m g f₂ from hs (discordCountOn f₁ f₂) f₁ rfl h
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro g hn hg; by_cases heq : g = f₂
    · subst heq; exact Relation.ReflTransGen.refl
    · obtain ⟨pre, suf, a, b, hsplit, hba⟩ := g.exists_adj_discord_of_ne heq
      have haS := (g.mem_toList_iff a).mp (by rw [hsplit]; simp)
      have hbS := (g.mem_toList_iff b).mp (by rw [hsplit]; simp)
      have hab : g.lt a b := ⟨pre.length, pre.length + 1, by simp [hsplit], by simp [hsplit],
        by omega, by simp [hsplit], by simp [hsplit]⟩
      have hns : ¬ SharePacket a b m := fun hsh ↦ f₂.lt_asymm ((hg haS hbS hsh).mp hab) hba
      let g' := g.swapAdj hsplit
      have hg' : ∀ ⦃u v⦄, u ∈ S → v ∈ S → SharePacket u v m → (g'.lt u v ↔ f₂.lt u v) :=
        fun {u v} hu hv huv ↦ by
          change (g.swapAdj hsplit).lt u v ↔ f₂.lt u v
          rw [g.lt_swapAdj_iff hsplit, ← hg hu hv huv]
          have h1 : ¬ (u = a ∧ v = b) := fun ⟨rfl, rfl⟩ ↦ hns huv
          have h2 : ¬ (u = b ∧ v = a) := fun ⟨rfl, rfl⟩ ↦ hns (sharePacket_symm huv); tauto
      exact Relation.ReflTransGen.head ⟨pre, suf, a, b, hsplit, rfl, hns⟩
        (ih _ (hn ▸ discordCountOn_swapAdj_lt hsplit hba) g' rfl hg')

/-- Reverse a `FinsetOrder S` on a contiguous interval `P`. -/
@[expose] noncomputable def flipIntervalOrder {β : Type*} {S : Finset β} (ρ : FinsetOrder S)
    {P : Finset β} (hint : ρ.IsInterval P) : FinsetOrder S :=
  let r : β → β → Prop := fun u v ↦
    (u ∈ P ∧ v ∈ P ∧ ρ.lt v u) ∨ (¬ (u ∈ P ∧ v ∈ P) ∧ ρ.lt u v)
  FinsetOrder.ofStrictTotalOn S r
    (fun a _ h ↦ h.elim (fun ⟨_, _, h⟩ ↦ ρ.lt_irrefl a h) (fun ⟨_, h⟩ ↦ ρ.lt_irrefl a h))
    (fun a _ b _ c _ hab hbc ↦ by
      by_cases hac : a ∈ P ∧ c ∈ P
      · by_cases hbP : b ∈ P
        · rcases hab with ⟨_, _, hba⟩ | ⟨hn, _⟩ <;> rcases hbc with ⟨_, _, hcb⟩ | ⟨hn', _⟩
          · exact Or.inl ⟨hac.1, hac.2, ρ.lt_trans hcb hba⟩
          · exact absurd ⟨hbP, hac.2⟩ hn'
          all_goals exact absurd ⟨hac.1, hbP⟩ hn
        · exact absurd (hint hac.1 hac.2 (hab.elim (fun h ↦ absurd h.2.1 hbP) And.right)
            (hbc.elim (fun h ↦ absurd h.1 hbP) And.right)) hbP
      · refine Or.inr ⟨hac, ?_⟩
        by_cases hbP : b ∈ P
        · by_cases haP : a ∈ P
          · have hyx := hab.elim (fun h ↦ h.2.2) (fun h ↦ absurd ⟨haP, hbP⟩ h.1)
            have hyz := hbc.elim (fun h ↦ absurd h.2.1 (fun hcP ↦ hac ⟨haP, hcP⟩)) And.right
            exact (ρ.lt_trichotomous hyx.mem_right ‹_›).elim id
              (fun h ↦ h.elim (fun e ↦ absurd (e ▸ haP) (fun hcP ↦ hac ⟨haP, hcP⟩))
                (fun hzx ↦ absurd (hint hbP haP hyz hzx) (fun hcP ↦ hac ⟨haP, hcP⟩)))
          · by_cases hcP : c ∈ P
            · have hxy := hbc.elim (fun h ↦ h.2.2) (fun h ↦ absurd ⟨hbP, hcP⟩ h.1)
              have hzy := hab.elim (fun h ↦ absurd h.1 haP) And.right
              exact (ρ.lt_trichotomous ‹_› hxy.mem_left).elim id
                (fun h ↦ h.elim (fun e ↦ absurd (e ▸ hcP) haP)
                  (fun hxz ↦ absurd (hint hcP hbP hxz hzy) haP))
            · exact ρ.lt_trans (hab.elim (fun h ↦ absurd h.1 haP) And.right)
                (hbc.elim (fun h ↦ absurd h.2.1 hcP) And.right)
        · exact ρ.lt_trans (hab.elim (fun h ↦ absurd h.2.1 hbP) And.right)
            (hbc.elim (fun h ↦ absurd h.1 hbP) And.right))
    (fun a ha b hb hne ↦ by
      by_cases hab : a ∈ P ∧ b ∈ P
      · rcases ρ.lt_trichotomous hb ha with h | heq | h
        · exact Or.inl (Or.inl ⟨hab.1, hab.2, h⟩)
        · exact absurd heq.symm hne
        · exact Or.inr (Or.inl ⟨hab.2, hab.1, h⟩)
      · rcases ρ.lt_trichotomous ha hb with h | rfl | h
        · exact Or.inl (Or.inr ⟨hab, h⟩)
        · exact absurd rfl hne
        · exact Or.inr (Or.inr ⟨fun ⟨hbP, haP⟩ ↦ hab ⟨haP, hbP⟩, h⟩))

/-- Characterization of `<` in `flipIntervalOrder ρ hint`. -/
theorem lt_flipIntervalOrder_iff {β : Type*} {S : Finset β} (ρ : FinsetOrder S)
    {P : Finset β} (hint : ρ.IsInterval P) {u v : β} :
    (flipIntervalOrder ρ hint).lt u v ↔
      (u ∈ P ∧ v ∈ P ∧ ρ.lt v u) ∨ (¬ (u ∈ P ∧ v ∈ P) ∧ ρ.lt u v) := by
  dsimp only [flipIntervalOrder]; rw [FinsetOrder.lt_ofStrictTotalOn_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ h.elim
    (fun ⟨hu, hv, hvu⟩ ↦ ⟨hvu.mem_right, hvu.mem_left, Or.inl ⟨hu, hv, hvu⟩⟩)
    (fun ⟨hn, huv⟩ ↦ ⟨huv.mem_left, huv.mem_right, Or.inr ⟨hn, huv⟩⟩)⟩

end SharedHelpers

section AdmOrderOnSection

variable {α : Type*} [LinearOrder α]

/-! ### Admissible `J`-Orders, Inversion Sets, and Packet Flips -/

/-- An order `ρ : FinsetOrder J` is admissible on `J` at rank `m` if it is antilexicographic on
`P_X ∩ J` for `X ∈ J_s`, lexicographic on `P_X ∩ J` for `X ∈ J_p`, and either lexicographic or
antilexicographic on `P_X` for `X ∈ J_F`. -/
@[expose] def IsAdmissibleOn (V : Finset α) (m : ℕ) (J : Finset (Finset α))
    (ρ : FinsetOrder J) : Prop :=
  (∀ X ∈ suffixPackets V m J, ∀ ⦃a b : Finset α⦄,
    a ∈ packet X m → a ∈ J → b ∈ packet X m → b ∈ J → lexLt a b → ρ.lt b a) ∧
  (∀ X ∈ prefixPackets V m J, ∀ ⦃a b : Finset α⦄,
    a ∈ packet X m → a ∈ J → b ∈ packet X m → b ∈ J → lexLt a b → ρ.lt a b) ∧
  (∀ X ∈ fullPackets V m J,
    (∀ ⦃a b : Finset α⦄, a ∈ packet X m → b ∈ packet X m → lexLt a b → ρ.lt a b) ∨
    (∀ ⦃a b : Finset α⦄, a ∈ packet X m → b ∈ packet X m → lexLt a b → ρ.lt b a))

/-- An admissible `m`-order on a subset `J`. -/
@[ext]
structure AdmOrderOn (V : Finset α) (m : ℕ) (J : Finset (Finset α)) where
  /-- Underlying strict total order on `J`. -/
  toFinsetOrder : FinsetOrder J
  /-- Admissibility condition on suffix, prefix, and full packets of `J`. -/
  admissible : IsAdmissibleOn V m J toFinsetOrder

namespace AdmOrderOn
variable {V : Finset α} {m : ℕ} {J : Finset (Finset α)}

/-- Strict comparison induced by an admissible `J`-order. -/
@[expose] def lt (ρ : AdmOrderOn V m J) (a b : Finset α) : Prop := ρ.toFinsetOrder.lt a b

theorem lt_def (ρ : AdmOrderOn V m J) (a b : Finset α) :
    ρ.lt a b ↔ ρ.toFinsetOrder.lt a b := Iff.rfl

theorem lt_irrefl (ρ : AdmOrderOn V m J) (a : Finset α) : ¬ ρ.lt a a :=
  ρ.toFinsetOrder.lt_irrefl a

theorem lt_trans {ρ : AdmOrderOn V m J} {a b c : Finset α} (h1 : ρ.lt a b) (h2 : ρ.lt b c) :
    ρ.lt a c := ρ.toFinsetOrder.lt_trans h1 h2

theorem lt_asymm {ρ : AdmOrderOn V m J} {a b : Finset α} (h : ρ.lt a b) : ¬ ρ.lt b a :=
  ρ.toFinsetOrder.lt_asymm h

theorem lt_trichotomous (ρ : AdmOrderOn V m J) {a b : Finset α} (ha : a ∈ J) (hb : b ∈ J) :
    ρ.lt a b ∨ a = b ∨ ρ.lt b a := ρ.toFinsetOrder.lt_trichotomous ha hb

end AdmOrderOn

/-- Equivalence between `AdmOrder V m` and `AdmOrderOn V m (V.powersetCard m)`. -/
@[expose] def admOrderEquivAdmOrderOnFull (V : Finset α) (m : ℕ) :
    AdmOrder V m ≃ AdmOrderOn V m (V.powersetCard m) where
  toFun ρ := ⟨ρ.toFinsetOrder,
    fun X hX ↦ by
      obtain ⟨v, hv⟩ := (mem_suffixPackets.mp hX).2.2.1; rw [Finset.mem_sdiff] at hv
      exact absurd (packet_subset_powersetCard (mem_suffixPackets.mp hX).1 hv.1) hv.2,
    fun X hX ↦ by
      obtain ⟨v, hv⟩ := (mem_prefixPackets.mp hX).2.2.1; rw [Finset.mem_sdiff] at hv
      exact absurd (packet_subset_powersetCard (mem_prefixPackets.mp hX).1 hv.1) hv.2,
    fun X hX ↦ ρ.admissible X (mem_fullPackets.mp hX).1⟩
  invFun ρ := ⟨ρ.toFinsetOrder, fun X hX ↦
    ρ.admissible.2.2 X (mem_fullPackets.mpr ⟨hX, packet_subset_powersetCard hX⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem admOrderEquivAdmOrderOnFull_apply_toFinsetOrder (V : Finset α) (m : ℕ)
    (ρ : AdmOrder V m) :
    (admOrderEquivAdmOrderOnFull V m ρ).toFinsetOrder = ρ.toFinsetOrder := rfl

@[simp] theorem admOrderEquivAdmOrderOnFull_symm_apply_toFinsetOrder (V : Finset α) (m : ℕ)
    (ρ : AdmOrderOn V m (V.powersetCard m)) :
    ((admOrderEquivAdmOrderOnFull V m).symm ρ).toFinsetOrder = ρ.toFinsetOrder := rfl

section AdmOnCore
variable {V : Finset α} {m : ℕ} {J : Finset (Finset α)}

/-- Restrict an admissible `m`-order `σ` having `J` as a prefix to an admissible `J`-order. -/
@[expose] noncomputable def admOrderRestrictPrefix (σ : AdmOrder V m)
    (hJsub : J ⊆ V.powersetCard m) (hpref : σ.toFinsetOrder.IsPrefixOf J) : AdmOrderOn V m J :=
  have htc := take_card_eq_of_isPrefixOf σ.toFinsetOrder hJsub hpref
  let fo : FinsetOrder J :=
    { toList := σ.toFinsetOrder.toList.take J.card
      nodup := σ.toFinsetOrder.nodup.sublist (List.take_sublist _ _)
      mem_toList_iff x := by rw [← List.mem_toFinset, ← htc.1] }
  have hlt : ∀ {a b : Finset α}, fo.lt a b ↔ a ∈ J ∧ b ∈ J ∧ σ.lt a b :=
    fun {a b} ↦ finsetOrder_lt_of_take fo σ.toFinsetOrder rfl htc.2
  { toFinsetOrder := fo
    admissible :=
      ⟨fun X hXs a b haP haJ hbP hbJ hab ↦ by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · obtain ⟨u, hu⟩ := (mem_suffixPackets.mp hXs).2.1; rw [Finset.mem_inter] at hu
          obtain ⟨v, hv⟩ := (mem_suffixPackets.mp hXs).2.2.1; rw [Finset.mem_sdiff] at hv
          rw [Finset.card_eq_zero.mp (mem_packet.mp hu.1).2] at hu
          rw [Finset.card_eq_zero.mp (mem_packet.mp hv.1).2] at hv; exact absurd hu.2 hv.2
        · exact hlt.mpr ⟨hbJ, haJ, (mem_invSet_iff_forall hm (mem_suffixPackets.mp hXs).1).mp
            (mem_invSet_of_isPrefixOf_suffix hpref hXs) haP hbP hab⟩,
      fun X hXp a b haP haJ hbP hbJ hab ↦ by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · obtain ⟨u, hu⟩ := (mem_prefixPackets.mp hXp).2.1; rw [Finset.mem_inter] at hu
          obtain ⟨v, hv⟩ := (mem_prefixPackets.mp hXp).2.2.1; rw [Finset.mem_sdiff] at hv
          rw [Finset.card_eq_zero.mp (mem_packet.mp hu.1).2] at hu
          rw [Finset.card_eq_zero.mp (mem_packet.mp hv.1).2] at hv; exact absurd hu.2 hv.2
        · exact hlt.mpr ⟨haJ, hbJ, (not_mem_invSet_iff_forall (mem_prefixPackets.mp hXp).1).mp
            (not_mem_invSet_of_isPrefixOf_prefix hm hpref hXp) haP hbP hab⟩,
      fun X hXF ↦ (σ.admissible X (mem_fullPackets.mp hXF).1).elim
        (fun h ↦ Or.inl fun _ _ ha hb hab ↦
          hlt.mpr ⟨(mem_fullPackets.mp hXF).2 ha, (mem_fullPackets.mp hXF).2 hb, h ha hb hab⟩)
        (fun h ↦ Or.inr fun _ _ ha hb hab ↦
          hlt.mpr ⟨(mem_fullPackets.mp hXF).2 hb, (mem_fullPackets.mp hXF).2 ha, h ha hb hab⟩)⟩ }

@[simp] theorem admOrderRestrictPrefix_toList (σ : AdmOrder V m) (hJsub : J ⊆ V.powersetCard m)
    (hpref : σ.toFinsetOrder.IsPrefixOf J) :
    (admOrderRestrictPrefix σ hJsub hpref).toFinsetOrder.toList =
      σ.toFinsetOrder.toList.take J.card := rfl

theorem lt_admOrderRestrictPrefix_iff (σ : AdmOrder V m) (hJsub : J ⊆ V.powersetCard m)
    (hpref : σ.toFinsetOrder.IsPrefixOf J) {a b : Finset α} :
    (admOrderRestrictPrefix σ hJsub hpref).lt a b ↔ a ∈ J ∧ b ∈ J ∧ σ.lt a b :=
  finsetOrder_lt_of_take _ σ.toFinsetOrder rfl
    (take_card_eq_of_isPrefixOf σ.toFinsetOrder hJsub hpref).2

/-- View any `γ : PathToSet V k J` as an admissible `(k + 1)`-order on `J`. -/
@[expose] noncomputable def pathToSet_toAdmOrderOn {k : ℕ} [NeZero k] (γ : PathToSet V k J) :
    AdmOrderOn V (k + 1) J := ⟨γ.toFinsetOrder, pathToSet_admissible_parts γ⟩

@[simp] theorem pathToSet_toAdmOrderOn_toFinsetOrder {k : ℕ} [NeZero k] (γ : PathToSet V k J) :
    (pathToSet_toAdmOrderOn γ).toFinsetOrder = γ.toFinsetOrder := rfl

@[simp] theorem lt_pathToSet_toAdmOrderOn_iff {k : ℕ} [NeZero k] (γ : PathToSet V k J)
    {a b : Finset α} : (pathToSet_toAdmOrderOn γ).lt a b ↔ γ.toFinsetOrder.lt a b := Iff.rfl

/-- The inversion set of an admissible `J`-order `ρ : AdmOrderOn V m J`. -/
noncomputable def invSetOn (ρ : AdmOrderOn V m J) : Finset (Finset α) := by
  classical exact (fullPackets V m J).filter (fun X ↦ ∀ ⦃a b : Finset α⦄,
    a ∈ packet X m → b ∈ packet X m → lexLt a b → ρ.lt b a) ∪ suffixPackets V m J

theorem invSetOn_def (ρ : AdmOrderOn V m J) :
    invSetOn ρ = @Finset.filter (Finset α) (fun X ↦ ∀ ⦃a b : Finset α⦄,
      a ∈ packet X m → b ∈ packet X m → lexLt a b → ρ.lt b a)
        (Classical.decPred _) (fullPackets V m J) ∪ suffixPackets V m J := by classical rfl

@[simp] theorem mem_invSetOn {ρ : AdmOrderOn V m J} {X : Finset α} :
    X ∈ invSetOn ρ ↔ (X ∈ fullPackets V m J ∧ ∀ ⦃a b : Finset α⦄,
      a ∈ packet X m → b ∈ packet X m → lexLt a b → ρ.lt b a) ∨
      X ∈ suffixPackets V m J := by classical simp [invSetOn]

theorem suffixPackets_subset_invSetOn (ρ : AdmOrderOn V m J) :
    suffixPackets V m J ⊆ invSetOn ρ := fun _ h ↦ mem_invSetOn.mpr (Or.inr h)

theorem invSetOn_subset_union_full (ρ : AdmOrderOn V m J) :
    invSetOn ρ ⊆ suffixPackets V m J ∪ fullPackets V m J := fun _ h ↦
  (mem_invSetOn.mp h).elim (fun h1 ↦ Finset.mem_union_right _ h1.1) (Finset.mem_union_left _)

theorem disjoint_prefixPackets_invSetOn (ρ : AdmOrderOn V m J) :
    Disjoint (prefixPackets V m J) (invSetOn ρ) :=
  Finset.disjoint_left.mpr fun _ hp hi ↦
    (Finset.mem_union.mp (invSetOn_subset_union_full ρ hi)).elim
      (Finset.disjoint_left.mp (disjoint_prefix_suffix V m J) hp)
      (fun hF ↦ Finset.disjoint_left.mp (disjoint_full_prefix V m J) hF hp)

theorem invSetOn_subset (ρ : AdmOrderOn V m J) :
    invSetOn ρ ⊆ V.powersetCard (m + 1) :=
  (invSetOn_subset_union_full ρ).trans
    (Finset.union_subset suffixPackets_subset fullPackets_subset)

theorem mem_invSetOn_full_iff {ρ : AdmOrderOn V m J} {X : Finset α}
    (hXF : X ∈ fullPackets V m J) :
    X ∈ invSetOn ρ ↔
      ∀ ⦃a b : Finset α⦄, a ∈ packet X m → b ∈ packet X m → lexLt a b → ρ.lt b a :=
  ⟨fun h ↦ (mem_invSetOn.mp h).elim And.right
      (fun hs ↦ absurd hs (Finset.disjoint_left.mp (disjoint_full_suffix V m J) hXF)),
    fun h ↦ mem_invSetOn.mpr (Or.inl ⟨hXF, h⟩)⟩

theorem not_mem_invSetOn_full_iff (hm : 1 ≤ m) {ρ : AdmOrderOn V m J} {X : Finset α}
    (hXF : X ∈ fullPackets V m J) :
    X ∉ invSetOn ρ ↔
      ∀ ⦃a b : Finset α⦄, a ∈ packet X m → b ∈ packet X m → lexLt a b → ρ.lt a b := by
  rw [mem_invSetOn_full_iff hXF]
  obtain ⟨a, b, ha, hb, hab⟩ := exists_lexLt_in_packet hm (mem_fullPackets.mp hXF).1
  exact ⟨fun hnot ↦ (ρ.admissible.2.2 X hXF).resolve_right hnot,
    fun hlex hanti ↦ ρ.lt_asymm (hlex ha hb hab) (hanti ha hb hab)⟩

/-- For any `Y ∈ invSetOn ρ`, `ρ` orders `packet Y m ∩ J` antilexicographically. -/
theorem AdmOrderOn.lt_of_invSetOn {ρ : AdmOrderOn V m J} {Y u v : Finset α}
    (hY : Y ∈ invSetOn ρ) (huP : u ∈ packet Y m) (huJ : u ∈ J)
    (hvP : v ∈ packet Y m) (hvJ : v ∈ J) (huv : lexLt u v) : ρ.lt v u :=
  (mem_invSetOn.mp hY).elim (fun hYF ↦ hYF.2 huP hvP huv)
    (fun hYs ↦ ρ.admissible.1 _ hYs huP huJ hvP hvJ huv)

theorem invSetOn_eq_invSet_of_full (hm : 1 ≤ m) (ρ : AdmOrder V m) :
    invSetOn (admOrderEquivAdmOrderOnFull V m ρ) = invSet ρ := by
  ext X; by_cases hXv : X ∈ V.powersetCard (m + 1)
  · have hXF : X ∈ fullPackets V m (V.powersetCard m) :=
      mem_fullPackets.mpr ⟨hXv, packet_subset_powersetCard hXv⟩
    rw [mem_invSetOn_full_iff hXF, mem_invSet_iff_forall hm hXv]; rfl
  · exact iff_of_false (fun h ↦ hXv (invSetOn_subset _ h)) (fun h ↦ hXv (invSet_subset _ h))

theorem invSetOn_admOrderRestrictPrefix (hm : 1 ≤ m) (σ : AdmOrder V m)
    (hJsub : J ⊆ V.powersetCard m) (hpref : σ.toFinsetOrder.IsPrefixOf J) :
    invSetOn (admOrderRestrictPrefix σ hJsub hpref) =
      invSet σ ∩ (suffixPackets V m J ∪ fullPackets V m J) := by
  ext X; by_cases hXv : X ∈ V.powersetCard (m + 1)
  · by_cases hXs : X ∈ suffixPackets V m J
    · simp [suffixPackets_subset_invSetOn _ hXs, hXs, mem_invSet_of_isPrefixOf_suffix hpref hXs]
    · by_cases hXF : X ∈ fullPackets V m J
      · simp only [Finset.mem_inter, Finset.mem_union, hXs, hXF, or_true, and_true,
          mem_invSetOn_full_iff hXF, mem_invSet_iff_forall hm hXv, lt_admOrderRestrictPrefix_iff]
        exact ⟨fun h a b ha hb hab ↦ (h ha hb hab).2.2, fun h a b ha hb hab ↦
          ⟨(mem_fullPackets.mp hXF).2 hb, (mem_fullPackets.mp hXF).2 ha, h ha hb hab⟩⟩
      · simp only [Finset.mem_inter, Finset.mem_union, hXs, hXF, or_self, and_false, iff_false]
        intro h; exact (Finset.mem_union.mp (invSetOn_subset_union_full _ h)).elim hXs hXF
  · exact iff_of_false (fun h ↦ hXv (invSetOn_subset _ h))
      (fun h ↦ hXv (invSet_subset _ (Finset.mem_inter.mp h).1))

@[simp] theorem invSetOn_pathToSet_toAdmOrderOn {k : ℕ} [NeZero k] (γ : PathToSet V k J) :
    invSetOn (pathToSet_toAdmOrderOn γ) = pathInvSet γ := by
  ext X; simp [mem_invSetOn, mem_pathInvSet]

/-- Full packets of `J` whose packet forms a contiguous interval in `ρ : AdmOrderOn V m J`. -/
noncomputable def flippablePacketsOn (ρ : AdmOrderOn V m J) : Finset (Finset α) := by
  classical exact (fullPackets V m J).filter fun X ↦ ρ.toFinsetOrder.IsInterval (packet X m)

theorem flippablePacketsOn_def (ρ : AdmOrderOn V m J) :
    flippablePacketsOn ρ = @Finset.filter (Finset α)
      (fun X ↦ ρ.toFinsetOrder.IsInterval (packet X m))
        (Classical.decPred _) (fullPackets V m J) := by classical rfl

@[simp] theorem mem_flippablePacketsOn {ρ : AdmOrderOn V m J} {X : Finset α} :
    X ∈ flippablePacketsOn ρ ↔
      X ∈ fullPackets V m J ∧ ρ.toFinsetOrder.IsInterval (packet X m) := by
  classical simp [flippablePacketsOn]

/-- Packet flip `p_X(ρ)` reversing `packet X m` in `ρ : AdmOrderOn V m J`. -/
@[expose] noncomputable def packetFlipOn (ρ : AdmOrderOn V m J) {X : Finset α}
    (hX : X ∈ flippablePacketsOn ρ) : AdmOrderOn V m J where
  toFinsetOrder := flipIntervalOrder ρ.toFinsetOrder (mem_flippablePacketsOn.mp hX).2
  admissible := by
    classical
    have hXF := (mem_flippablePacketsOn.mp hX).1; have hXv := (mem_fullPackets.mp hXF).1
    have hdisj : ∀ {Y : Finset α}, Y ∈ V.powersetCard (m + 1) → Y ≠ X →
        ∀ {u v : Finset α}, u ≠ v → u ∈ packet Y m → v ∈ packet Y m →
        ((flipIntervalOrder ρ.toFinsetOrder (mem_flippablePacketsOn.mp hX).2).lt u v ↔
          ρ.lt u v) := fun {Y} hYv hYX {u v} huv hu hv ↦ by
      rw [lt_flipIntervalOrder_iff]
      have := not_both_mem_packet_of_ne hXv hYv hYX huv hu hv; tauto
    refine ⟨?_, ?_, ?_⟩
    · intro Y hYs a b ha _ hb _ hab
      have hYX : Y ≠ X :=
        fun e ↦ Finset.disjoint_left.mp (disjoint_full_suffix V m J) hXF (e ▸ hYs)
      exact (hdisj (mem_suffixPackets.mp hYs).1 hYX
        (fun e ↦ lexLt_asymm (e ▸ hab) hab) hb ha).mpr (ρ.admissible.1 Y hYs ha ‹_› hb ‹_› hab)
    · intro Y hYp a b ha _ hb _ hab
      have hYX : Y ≠ X :=
        fun e ↦ Finset.disjoint_left.mp (disjoint_full_prefix V m J) hXF (e ▸ hYp)
      exact (hdisj (mem_prefixPackets.mp hYp).1 hYX
        (fun e ↦ lexLt_asymm (e.symm ▸ hab) hab) ha hb).mpr
        (ρ.admissible.2.1 Y hYp ha ‹_› hb ‹_› hab)
    · intro Y hYF; by_cases hYX : Y = X
      · subst hYX; exact (ρ.admissible.2.2 Y hYF).elim
          (fun h ↦ Or.inr fun _ _ ha hb hab ↦ (lt_flipIntervalOrder_iff _ _).mpr
            (Or.inl ⟨hb, ha, h ha hb hab⟩))
          (fun h ↦ Or.inl fun _ _ ha hb hab ↦ (lt_flipIntervalOrder_iff _ _).mpr
            (Or.inl ⟨ha, hb, h ha hb hab⟩))
      · exact (ρ.admissible.2.2 Y hYF).elim
          (fun h ↦ Or.inl fun _ _ ha hb hab ↦ (hdisj (mem_fullPackets.mp hYF).1 hYX
            (fun e ↦ lexLt_asymm (e.symm ▸ hab) hab) ha hb).mpr (h ha hb hab))
          (fun h ↦ Or.inr fun _ _ ha hb hab ↦ (hdisj (mem_fullPackets.mp hYF).1 hYX
            (fun e ↦ lexLt_asymm (e ▸ hab) hab) hb ha).mpr (h ha hb hab))

theorem packetFlipOn_toFinsetOrder (ρ : AdmOrderOn V m J) {X : Finset α}
    (hX : X ∈ flippablePacketsOn ρ) :
    (packetFlipOn ρ hX).toFinsetOrder =
      flipIntervalOrder ρ.toFinsetOrder (mem_flippablePacketsOn.mp hX).2 := rfl

@[simp] theorem lt_packetFlipOn_iff (ρ : AdmOrderOn V m J) {X : Finset α}
    (hX : X ∈ flippablePacketsOn ρ) {u v : Finset α} :
    (packetFlipOn ρ hX).lt u v ↔
      (u ∈ packet X m ∧ v ∈ packet X m ∧ ρ.lt v u) ∨
        (¬ (u ∈ packet X m ∧ v ∈ packet X m) ∧ ρ.lt u v) := by
  classical
  change (flipIntervalOrder ρ.toFinsetOrder (mem_flippablePacketsOn.mp hX).2).lt u v ↔ _
  exact lt_flipIntervalOrder_iff _ _

theorem invSetOn_packetFlipOn (hm : 1 ≤ m) (ρ : AdmOrderOn V m J) {X : Finset α}
    (hX : X ∈ flippablePacketsOn ρ) :
    invSetOn (packetFlipOn ρ hX) = symmDiff (invSetOn ρ) {X} := by
  have hXF := (mem_flippablePacketsOn.mp hX).1; have hXv := (mem_fullPackets.mp hXF).1
  ext Y; by_cases hYv : Y ∈ V.powersetCard (m + 1)
  · rw [Finset.mem_symmDiff, Finset.mem_singleton]
    by_cases hYX : Y = X
    · subst hYX; simp only [not_true_eq_false, and_false, false_or, true_and]
      rw [mem_invSetOn_full_iff hXF, mem_invSetOn_full_iff hXF]
      obtain ⟨a, b, ha, hb, hab⟩ := exists_lexLt_in_packet hm hXv
      by_cases hanti : ∀ ⦃u v⦄, u ∈ packet Y m → v ∈ packet Y m → lexLt u v → ρ.lt v u
      · refine iff_of_false (fun h' ↦ ρ.lt_asymm (hanti ha hb hab) ?_) (fun h ↦ h hanti)
        rcases (lt_packetFlipOn_iff ρ hX).mp (h' ha hb hab) with ⟨_, _, h⟩ | ⟨hn, _⟩
        · exact h
        · exact absurd ⟨hb, ha⟩ hn
      · have hlex := (not_mem_invSetOn_full_iff hm hXF).mp
          (fun h ↦ hanti ((mem_invSetOn_full_iff hXF).mp h))
        exact iff_of_true (fun _ _ hu hv huv ↦
          (lt_packetFlipOn_iff ρ hX).mpr (Or.inl ⟨hv, hu, hlex hu hv huv⟩)) hanti
    · have hneq : Y ∈ invSetOn (packetFlipOn ρ hX) ↔ Y ∈ invSetOn ρ := by
        simp only [mem_invSetOn]; refine or_congr_left (and_congr_right fun _ ↦ ?_)
        have hcon : ∀ {u v}, u ∈ packet Y m → v ∈ packet Y m → lexLt u v →
            ((packetFlipOn ρ hX).lt v u ↔ ρ.lt v u) := fun {u v} hu hv huv ↦ by
          rw [lt_packetFlipOn_iff]
          have := not_both_mem_packet_of_ne hXv hYv hYX (fun e ↦ lexLt_asymm (e ▸ huv) huv) hv hu
          tauto
        exact ⟨fun h u v hu hv huv ↦ (hcon hu hv huv).mp (h hu hv huv),
          fun h u v hu hv huv ↦ (hcon hu hv huv).mpr (h hu hv huv)⟩
      rw [hneq]; simp [hYX]
  · have hne : Y ≠ X := fun e ↦ hYv (e ▸ hXv)
    exact iff_of_false (fun hm ↦ hYv (invSetOn_subset _ hm))
      (fun hm ↦ (Finset.mem_symmDiff.mp hm).elim (fun h1 ↦ hYv (invSetOn_subset _ h1.1))
        (fun h1 ↦ hne (Finset.mem_singleton.mp h1.1)))

/-- Adjacent transposition of two elements of `J` sharing no `m`-packet in `AdmOrderOn V m J`. -/
@[expose] def AdmOrderOn.swapAdj (ρ : AdmOrderOn V m J) {pre suf : List (Finset α)}
    {a b : Finset α} (hsplit : ρ.toFinsetOrder.toList = pre ++ [a, b] ++ suf)
    (hns : ¬ SharePacket a b m) : AdmOrderOn V m J :=
  have hinv : ∀ {X}, X ∈ V.powersetCard (m + 1) → ∀ {u v}, u ∈ packet X m → v ∈ packet X m →
      ((ρ.toFinsetOrder.swapAdj hsplit).lt u v ↔ ρ.lt u v) := fun {X} hX {u v} hu hv ↦ by
    rw [ρ.toFinsetOrder.lt_swapAdj_iff hsplit]
    have h1 : ¬ (u = a ∧ v = b) := fun ⟨rfl, rfl⟩ ↦
      hns ⟨X, (Finset.mem_powersetCard.mp hX).2, hu, hv⟩
    have h2 : ¬ (u = b ∧ v = a) := fun ⟨rfl, rfl⟩ ↦
      hns ⟨X, (Finset.mem_powersetCard.mp hX).2, hv, hu⟩
    tauto
  { toFinsetOrder := ρ.toFinsetOrder.swapAdj hsplit
    admissible :=
      ⟨fun _ hXs _ _ ha _ hb _ hab ↦
        (hinv (mem_suffixPackets.mp hXs).1 hb ha).mpr (ρ.admissible.1 _ hXs ha ‹_› hb ‹_› hab),
      fun _ hXp _ _ ha _ hb _ hab ↦
        (hinv (mem_prefixPackets.mp hXp).1 ha hb).mpr (ρ.admissible.2.1 _ hXp ha ‹_› hb ‹_› hab),
      fun _ hXF ↦ (ρ.admissible.2.2 _ hXF).elim
        (fun h ↦ Or.inl fun _ _ ha hb hab ↦
          (hinv (mem_fullPackets.mp hXF).1 ha hb).mpr (h ha hb hab))
        (fun h ↦ Or.inr fun _ _ ha hb hab ↦
          (hinv (mem_fullPackets.mp hXF).1 hb ha).mpr (h ha hb hab))⟩ }

@[simp] theorem AdmOrderOn.swapAdj_toList (ρ : AdmOrderOn V m J) {pre suf : List (Finset α)}
    {a b : Finset α} (hsplit : ρ.toFinsetOrder.toList = pre ++ [a, b] ++ suf)
    (hns : ¬ SharePacket a b m) :
    (ρ.swapAdj hsplit hns).toFinsetOrder.toList = pre ++ [b, a] ++ suf := rfl

end AdmOnCore

end AdmOrderOnSection

end Papers.arxiv_2105_15181
