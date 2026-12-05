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

public import PaperLib.Combinatorics.CoxeterPoset.HigherBruhat.Ziegler
public import PaperLib.Combinatorics.CoxeterPoset.WeakOrder
public import PaperLib.GroupTheory.Coxeter.ReducedWordGraph.Basic
public import TauCeti.Data.Finset.Inversions
public import TauCeti.GroupTheory.Perm.Coxeter

import PaperLib.GroupTheory.Perm.Bruhat
import PaperLib.GroupTheory.Perm.Denoncourt.Interval

/-!
# Manin--Schechtman Theory and Ziegler's Realizable-Set Isomorphism

Formalization of the foundational higher Bruhat order theory of Daniel Hothem,
*Extending Higher Bruhat Orders to non-longest words in $S_n$* (`arXiv:2105.15181v1`):
packets and shared-packet criteria; symmetric group bijection `permEquivAdmOne`, inversions,
and `k = 1` equivalence; positional permutations and `ElemEquivSeq` vs. reduced words;
packet flips and the Manin--Schechtman theorem; weak left Bruhat order isomorphism and
reduced-expression graph isomorphism for `w₀`; realizable sets, packet partitions, and
Ziegler's single-step inclusion isomorphism.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_15181

open HigherBruhat TauCeti TauCeti.BraidGroup

/-! ### Packets and Shared-Packet Criterion -/

section Packets

variable {α : Type*}

/-- Every `k`-packet of `X ∈ V.powersetCard (k + 1)` lies in `V.powersetCard k`. -/
theorem packet_subset_ground (V : Finset α) {X : Finset α} {k : ℕ}
    (hX : X ∈ V.powersetCard (k + 1)) : packet X k ⊆ V.powersetCard k :=
  packet_subset_powersetCard hX

/-- Two distinct `k`-sets (`1 ≤ k`) share a `k`-packet iff `|J ∩ K| = k - 1`. -/
theorem sharePacket_iff_card_inter_eq [DecidableEq α] {J K : Finset α} {k : ℕ} (hk : 1 ≤ k)
    (hJ : J.card = k) (hK : K.card = k) (hne : J ≠ K) :
    SharePacket J K k ↔ (J ∩ K).card = k - 1 :=
  sharePacket_iff_card_inter' hk hJ hK hne

/-- Explicit unique-packet witness `J ∪ K` when two distinct `k`-sets satisfy `|J ∩ K| = k - 1`. -/
theorem existsUnique_shared_packet_eq_union [DecidableEq α] {J K : Finset α} {k : ℕ}
    (hk : 1 ≤ k) (hJ : J.card = k) (hK : K.card = k) (hne : J ≠ K)
    (hinter : (J ∩ K).card = k - 1) :
    ((J ∪ K).card = k + 1 ∧ J ∈ packet (J ∪ K) k ∧ K ∈ packet (J ∪ K) k) ∧
      ∀ X : Finset α, X.card = k + 1 ∧ J ∈ packet X k ∧ K ∈ packet X k → X = J ∪ K := by
  obtain ⟨_, _, huniq⟩ := (sharePacket_iff_card_inter hk hJ hK hne).mp hinter
  have := Finset.card_union_add_card_inter J K
  have hU : (J ∪ K).card = k + 1 ∧ J ∈ packet (J ∪ K) k ∧ K ∈ packet (J ∪ K) k :=
    ⟨by omega, mem_packet.mpr ⟨Finset.subset_union_left, hJ⟩,
      mem_packet.mpr ⟨Finset.subset_union_right, hK⟩⟩
  exact ⟨hU, fun X hX ↦ (huniq X hX).trans (huniq (J ∪ K) hU).symm⟩

/-- When `|J ∩ K| = k - 1`, their `(k - 1)`-packets intersect in `{J ∩ K}`. -/
theorem inter_packet_eq_of_card_inter_eq [DecidableEq α] {J K : Finset α} {k : ℕ} (hk : 1 ≤ k)
    (hJ : J.card = k) (hK : K.card = k) (hne : J ≠ K) (hinter : (J ∩ K).card = k - 1) :
    packet J (k - 1) ∩ packet K (k - 1) = {J ∩ K} :=
  inter_packet_eq_of_sharePacket hk hJ hK hne
    ((sharePacket_iff_card_inter' hk hJ hK hne).mpr hinter)

/-- Two `k`-sets satisfying `|J ∩ K| < k - 1` cannot lie in any shared `k`-packet. -/
theorem not_sharePacket_of_card_inter_lt [DecidableEq α] {J K : Finset α} {k : ℕ}
    (hJ : J.card = k) (hK : K.card = k) (hlt : (J ∩ K).card < k - 1) : ¬ SharePacket J K k := by
  have hne : J ≠ K := fun e ↦ by subst e; rw [Finset.inter_self, hJ] at hlt; omega
  rw [sharePacket_iff_card_inter' (by omega) hJ hK hne]; omega

/-- If `|J ∩ K| < k - 1`, the `(k - 1)`-packets of `J` and `K` are disjoint. -/
theorem disjoint_packet_of_card_inter_lt [DecidableEq α] {J K : Finset α} {k : ℕ}
    (hJ : J.card = k) (hK : K.card = k) (hlt : (J ∩ K).card < k - 1) :
    Disjoint (packet J (k - 1)) (packet K (k - 1)) :=
  disjoint_packet_of_not_sharePacket (by omega) hJ hK
    (fun e ↦ by subst e; rw [Finset.inter_self, hJ] at hlt; omega)
    (not_sharePacket_of_card_inter_lt hJ hK hlt)

/-- If `|J ∩ K| < k - 1`, `packet J (k - 1) ∩ packet K (k - 1) = ∅`. -/
theorem inter_packet_eq_empty_of_card_inter_lt [DecidableEq α] {J K : Finset α} {k : ℕ}
    (hJ : J.card = k) (hK : K.card = k) (hlt : (J ∩ K).card < k - 1) :
    packet J (k - 1) ∩ packet K (k - 1) = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp (disjoint_packet_of_card_inter_lt hJ hK hlt)

end Packets

/-! ### Symmetric Group Bijection, Inversions, Reversal, and `k = 1` Equivalence -/

section PermBijection

private lemma eq_pair_of_card_two {α : Type*} [LinearOrder α] {X : Finset α}
    (hX : X.card = 2) : ∃ a b : α, a < b ∧ X = {a, b} := by
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
  have heq := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
    (by rw [Finset.card_pair hne, hX])
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ ⟨x, y, h, heq.symm⟩)
    fun h ↦ ⟨y, x, h, by rw [← heq, Finset.pair_comm]⟩

private lemma lexLt_singleton_iff {α : Type*} [LinearOrder α] {x y : α} :
    lexLt ({x} : Finset α) {y} ↔ x < y := by
  by_cases hxy : x = y
  · subst hxy; simp [isStrictTotalOrder_lexLt.irrefl]
  · have hne : ({x} : Finset α) ≠ {y} := fun h ↦ hxy (Finset.singleton_injective h)
    have hsd : symmDiff ({x} : Finset α) {y} = {x, y} := by
      ext z; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp [*, Ne.symm hxy]
    have hmin : (symmDiff ({x} : Finset α) {y}).min' (Finset.symmDiff_nonempty.mpr hne) =
        min x y := le_antisymm
      (Finset.min'_le _ _ (by rw [hsd]; rcases min_cases x y with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]))
      (Finset.le_min' _ _ _ fun z hz ↦ by
        simp only [hsd, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp)
    rw [lexLt_iff_symmDiff_min' hne, hmin, Finset.mem_singleton]
    exact ⟨fun e ↦ lt_of_le_of_ne (e ▸ min_le_right x y) hxy, fun h ↦ min_eq_left h.le⟩

/-- Admissible `1`-order `ι(w)` on `C(n, 1)` ordering `{w⁻¹ 0} < {w⁻¹ 1} < ⋯ < {w⁻¹ (n - 1)}`. -/
@[expose] def permToAdmOne (n : ℕ) (w : Equiv.Perm (Fin n)) :
    AdmOrder (Finset.univ : Finset (Fin n)) 1 :=
  let fo : FinsetOrder ((Finset.univ : Finset (Fin n)).powersetCard 1) :=
    { toList := (List.finRange n).map fun k ↦ ({w⁻¹ k} : Finset (Fin n))
      nodup := (List.nodup_finRange n).map fun _ _ h ↦
        w.symm.injective (Finset.singleton_injective h)
      mem_toList_iff s := by
        simp only [List.mem_map, List.mem_finRange, true_and, Finset.mem_powersetCard,
          Finset.subset_univ, Finset.card_eq_one]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨w⁻¹ k, hk.symm⟩, fun ⟨x, hx⟩ ↦ ⟨w x, by simp [hx]⟩⟩ }
  ⟨fo, fun X hX ↦ by
    obtain ⟨a, b, hab, rfl⟩ := eq_pair_of_card_two (Finset.mem_powersetCard.mp hX).2
    have hlt_w {x y : Fin n} (hxy : w x < w y) : fo.lt {x} {y} :=
      ⟨(w x).val, (w y).val, by simp [fo], by simp [fo], hxy, by simp [fo], by simp [fo]⟩
    have hbot {u v : Finset (Fin n)} (hu : u ∈ packet {a, b} 1) (hv : v ∈ packet {a, b} 1)
        (huv : lexLt u v) : u = {a} ∧ v = {b} := by
      rw [mem_packet, Finset.card_eq_one] at hu hv
      obtain ⟨x, rfl⟩ := hu.2; obtain ⟨y, rfl⟩ := hv.2
      have hx : x = a ∨ x = b := by simpa [Finset.singleton_subset_iff] using hu.1
      have hy : y = a ∨ y = b := by simpa [Finset.singleton_subset_iff] using hv.1
      have := lexLt_singleton_iff.mp huv
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | omega
    rcases lt_or_gt_of_ne (w.injective.ne hab.ne) with hw | hw
    · exact Or.inl fun _ _ hu hv huv ↦ by obtain ⟨rfl, rfl⟩ := hbot hu hv huv; exact hlt_w hw
    · exact Or.inr fun _ _ hu hv huv ↦ by obtain ⟨rfl, rfl⟩ := hbot hu hv huv; exact hlt_w hw⟩

theorem permToAdmOne_def (n : ℕ) (w : Equiv.Perm (Fin n)) :
    (permToAdmOne n w).toFinsetOrder.toList =
      (List.finRange n).map fun k ↦ ({w⁻¹ k} : Finset (Fin n)) := rfl

@[simp] theorem permToAdmOne_toList (n : ℕ) (w : Equiv.Perm (Fin n)) :
    (permToAdmOne n w).toFinsetOrder.toList =
      (List.finRange n).map fun k ↦ ({w⁻¹ k} : Finset (Fin n)) := rfl

theorem permToAdmOne_lt_iff (n : ℕ) (w : Equiv.Perm (Fin n)) (a b : Finset (Fin n)) :
    (permToAdmOne n w).lt a b ↔ ∃ x y : Fin n, a = {x} ∧ b = {y} ∧ w x < w y := by
  change (permToAdmOne n w).toFinsetOrder.lt a b ↔ _
  refine ⟨fun ⟨i, j, hi, hj, hij, ha, hb⟩ ↦ ?_, fun ⟨x, y, hx, hy, hxy⟩ ↦ by
    subst hx hy; exact ⟨(w x).val, (w y).val, by simp, by simp, hxy, by simp, by simp⟩⟩
  simp only [permToAdmOne_toList, List.length_map, List.length_finRange] at hi hj
  exact ⟨w⁻¹ ⟨i, hi⟩, w⁻¹ ⟨j, hj⟩, by simpa [permToAdmOne_toList] using ha.symm,
    by simpa [permToAdmOne_toList] using hb.symm, by simpa [Fin.lt_def] using hij⟩

@[simp] theorem permToAdmOne_lt_singleton_iff (n : ℕ) (w : Equiv.Perm (Fin n)) (x y : Fin n) :
    (permToAdmOne n w).lt {x} {y} ↔ w x < w y := by
  rw [permToAdmOne_lt_iff]
  exact ⟨fun ⟨_, _, hx, hy, h⟩ ↦ Finset.singleton_injective hx ▸
    Finset.singleton_injective hy ▸ h, fun h ↦ ⟨x, y, rfl, rfl, h⟩⟩

private lemma admOne_length_toList (n : ℕ) (ρ : AdmOrder (Finset.univ : Finset (Fin n)) 1) :
    ρ.toFinsetOrder.toList.length = n := by
  rw [ρ.toFinsetOrder.length_toList, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, Nat.choose_one_right]

private noncomputable def admOneToPerm (n : ℕ)
    (ρ : AdmOrder (Finset.univ : Finset (Fin n)) 1) : Equiv.Perm (Fin n) :=
  let hc (k : Fin n) := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp
    ((ρ.toFinsetOrder.mem_toList_iff _).mp
      (List.getElem_mem ((admOne_length_toList n ρ).symm ▸ k.isLt)))).2
  (Equiv.ofBijective (fun k ↦ (hc k).choose) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j hij ↦ Fin.ext <| ρ.toFinsetOrder.nodup.getElem_inj_iff.mp
      ((hc i).choose_spec.trans ((congrArg _ hij).trans (hc j).choose_spec.symm)), rfl⟩)).symm

private lemma admOneToPerm_symm_singleton (n : ℕ) (ρ : AdmOrder (Finset.univ : Finset (Fin n)) 1)
    {i : ℕ} (hi : i < ρ.toFinsetOrder.toList.length) :
    ({(admOneToPerm n ρ).symm ⟨i, by rw [← admOne_length_toList n ρ]; exact hi⟩} :
      Finset (Fin n)) = ρ.toFinsetOrder.toList[i] := by
  dsimp only [admOneToPerm]; rw [Equiv.symm_symm, Equiv.ofBijective_apply]
  exact ((Finset.card_eq_one.mp (Finset.mem_powersetCard.mp
    ((ρ.toFinsetOrder.mem_toList_iff _).mp (List.getElem_mem _))).2).choose_spec).symm

/-- Canonical bijection between `Equiv.Perm (Fin n)` and `AdmOrder Finset.univ 1`. -/
noncomputable def permEquivAdmOne (n : ℕ) :
    Equiv.Perm (Fin n) ≃ AdmOrder (Finset.univ : Finset (Fin n)) 1 where
  toFun := permToAdmOne n
  invFun := admOneToPerm n
  left_inv w := Equiv.symm_bijective.injective <| Equiv.ext fun k ↦ Finset.singleton_injective <|
    by rw [admOneToPerm_symm_singleton n (permToAdmOne n w) (by simp)]; simp
  right_inv ρ := AdmOrder.ext <| FinsetOrder.ext <|
    List.ext_getElem (by simp [admOne_length_toList n ρ]) fun i _ hi2 ↦ by
      simpa using admOneToPerm_symm_singleton n ρ hi2

theorem permEquivAdmOne_def (n : ℕ) : ⇑(permEquivAdmOne n) = permToAdmOne n := by rfl

@[simp] theorem permEquivAdmOne_apply (n : ℕ) (w : Equiv.Perm (Fin n)) :
    permEquivAdmOne n w = permToAdmOne n w := by rfl

@[simp] theorem permEquivAdmOne_symm_lt_iff (n : ℕ)
    (ρ : AdmOrder (Finset.univ : Finset (Fin n)) 1) (x y : Fin n) :
    (permEquivAdmOne n).symm ρ x < (permEquivAdmOne n).symm ρ y ↔ ρ.lt {x} {y} := by
  conv_rhs => rw [← (permEquivAdmOne n).apply_symm_apply ρ, permEquivAdmOne_apply,
    permToAdmOne_lt_singleton_iff]

/-- Repaired inversion-set agreement for `permToAdmOne`: for `i < j`, `{i, j}` belongs to
`invSet (permToAdmOne n w)` iff `(i, j) ∈ Finset.univ.inversions w` (i.e. `w j < w i`). -/
theorem mem_invSet_permToAdmOne_iff {n : ℕ} (w : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i < j) :
    ({i, j} : Finset (Fin n)) ∈ invSet (permToAdmOne n w) ↔
      (i, j) ∈ (Finset.univ : Finset (Fin n)).inversions w := by
  have hX : ({i, j} : Finset (Fin n)) ∈ (Finset.univ : Finset (Fin n)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij.ne⟩
  have hiP : ({i} : Finset (Fin n)) ∈ packet {i, j} 1 := mem_packet.mpr ⟨by simp, rfl⟩
  have hjP : ({j} : Finset (Fin n)) ∈ packet {i, j} 1 := mem_packet.mpr ⟨by simp, rfl⟩
  rw [Finset.mem_inversions, mem_invSet_iff_forall (le_refl 1) hX]
  simp only [Finset.mem_univ, true_and, hij]
  refine ⟨fun h ↦ (permToAdmOne_lt_singleton_iff n w j i).mp
      (h hiP hjP (lexLt_singleton_iff.mpr hij)), fun hw a b ha hb hab ↦ ?_⟩
  rw [mem_packet, Finset.card_eq_one] at ha hb
  obtain ⟨x, rfl⟩ := ha.2; obtain ⟨y, rfl⟩ := hb.2
  have hx : x = i ∨ x = j := by simpa [Finset.singleton_subset_iff] using ha.1
  have hy : y = i ∨ y = j := by simpa [Finset.singleton_subset_iff] using hb.1
  have hxy := lexLt_singleton_iff.mp hab
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | exact (permToAdmOne_lt_singleton_iff n w _ _).mpr hw | exact absurd hxy (lt_irrefl _) |
      exact absurd (lt_trans hij hxy) (lt_irrefl _)

/-- Bridge between `invSet (permToAdmOne n w)` and Coxeter right inversions of `w`. -/
theorem mem_invSet_permToAdmOne_iff_rightInversions {n : ℕ} (w : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i < j) :
    ({i, j} : Finset (Fin n)) ∈ invSet (permToAdmOne n w) ↔
      Equiv.swap i j ∈ (TauCeti.permCoxeterSystem n).rightInversions w := by
  rw [mem_invSet_permToAdmOne_iff w hij,
    Equiv.Perm.mem_rightInversions_permCoxeterSystem_swap_iff hij]

/-- Inversion-set cardinality of `permToAdmOne n w` equals `(Finset.univ.inversions w).card` and
`(TauCeti.permCoxeterSystem n).length w`. -/
theorem card_invSet_permToAdmOne {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (invSet (permToAdmOne n w)).card = ((Finset.univ : Finset (Fin n)).inversions w).card ∧
      (invSet (permToAdmOne n w)).card = (TauCeti.permCoxeterSystem n).length w := by
  have hbij : (invSet (permToAdmOne n w)).card =
      ((Finset.univ : Finset (Fin n)).inversions w).card :=
    (Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n)))
      (fun _ hp ↦ (mem_invSet_permToAdmOne_iff w (Finset.mem_inversions.mp hp).2.2.1).mpr hp)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have h1 := (Finset.mem_inversions.mp hp₁).2.2.1
        have h2 := (Finset.mem_inversions.mp hp₂).2.2.1
        have hm : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) ∧
            p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := ⟨heq ▸ by simp, heq ▸ by simp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact Prod.ext (by omega) (by omega))
      (fun X hX ↦ by
        obtain ⟨a, b, hab, rfl⟩ :=
          eq_pair_of_card_two (Finset.mem_powersetCard.mp (invSet_subset _ hX)).2
        exact ⟨(a, b), (mem_invSet_permToAdmOne_iff w hab).mp hX, rfl⟩)).symm
  exact ⟨hbij, hbij.trans (by
    rw [TauCeti.permCoxeterSystem_length_eq_card_inversion, Finset.inversions_univ])⟩

/-- No two admissible `1`-orders are related by an elementary equivalence. -/
theorem not_elemEquivOne_one {α : Type*} [LinearOrder α] {V : Finset α} (ρ₁ ρ₂ : AdmOrder V 1) :
    ¬ ElemEquivOne ρ₁ ρ₂ := by
  rintro ⟨pre, suf, a, b, h1, _, hns⟩
  have hne : a ≠ b := by
    have hnd := List.nodup_append.mp (List.nodup_append.mp (h1 ▸ ρ₁.toFinsetOrder.nodup)).1
    simpa using (List.nodup_cons.mp hnd.2.1).1
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp
    (Finset.mem_powersetCard.mp ((ρ₁.toFinsetOrder.mem_toList_iff a).mp (by rw [h1]; simp))).2
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp
    (Finset.mem_powersetCard.mp ((ρ₁.toFinsetOrder.mem_toList_iff b).mp (by rw [h1]; simp))).2
  exact hns ⟨{x, y}, Finset.card_pair (fun e ↦ hne (congrArg _ e)),
    mem_packet.mpr ⟨by simp, rfl⟩, mem_packet.mpr ⟨by simp, rfl⟩⟩

/-- For `k = 1`, elementary equivalence coincides with equality. -/
theorem elemEquiv_one_iff_eq {α : Type*} [LinearOrder α] {V : Finset α} {ρ₁ ρ₂ : AdmOrder V 1} :
    ElemEquiv ρ₁ ρ₂ ↔ ρ₁ = ρ₂ :=
  ⟨fun h ↦ by
    induction h with
    | refl => rfl
    | tail _ s _ => exact absurd s (not_elemEquivOne_one _ _),
   fun h ↦ h ▸ elemEquiv_refl ρ₁⟩

private lemma admOne_eq_of_invSet_eq {n : ℕ} {ρ₁ ρ₂ : AdmOrder (Finset.univ : Finset (Fin n)) 1}
    (h : invSet ρ₁ = invSet ρ₂) : ρ₁ = ρ₂ :=
  elemEquiv_one_iff_eq.mp ((elemEquiv_iff_invSet_eq (le_refl 1)).mpr h)

theorem permToAdmOne_one (n : ℕ) :
    permToAdmOne n 1 = AdmOrder.lex (Finset.univ : Finset (Fin n)) 1 := by
  refine admOne_eq_of_invSet_eq ?_; rw [invSet_lex, Finset.eq_empty_iff_forall_notMem]
  intro X hX; obtain ⟨a, b, hab, rfl⟩ :=
    eq_pair_of_card_two (Finset.mem_powersetCard.mp (invSet_subset _ hX)).2
  have hm := (mem_invSet_permToAdmOne_iff 1 hab).mp hX; simp at hm

theorem permToAdmOne_revPerm (n : ℕ) :
    permToAdmOne n Fin.revPerm = AdmOrder.anti (Finset.univ : Finset (Fin n)) 1 := by
  refine admOne_eq_of_invSet_eq ?_; rw [invSet_anti _ (le_refl 1)]
  refine Finset.Subset.antisymm (invSet_subset _) fun X hX ↦ ?_
  obtain ⟨a, b, hab, rfl⟩ := eq_pair_of_card_two (Finset.mem_powersetCard.mp hX).2
  rw [mem_invSet_permToAdmOne_iff Fin.revPerm hab, Finset.mem_inversions]
  exact ⟨Finset.mem_univ _, Finset.mem_univ _, hab, Fin.rev_lt_rev.mpr hab⟩

/-- Reversing an admissible `k`-order complements its inversion set in `V.powersetCard (k + 1)`. -/
theorem invSet_rev_eq_sdiff {α : Type*} [LinearOrder α] {V : Finset α} {k : ℕ} (hk : 1 ≤ k)
    (ρ : AdmOrder V k) : invSet ρ.rev = V.powersetCard (k + 1) \ invSet ρ := invSet_rev hk ρ

end PermBijection

/-! ### Positional Permutations and Reduced Expressions -/

section OverIt

variable {α : Type*} [LinearOrder α]

/-- Positional bijection `Fin |C(V, k)| ≃ {x // x ∈ V.powersetCard k}` induced by `ρ`. -/
noncomputable def admPosEquiv {V : Finset α} {k : ℕ} (ρ : AdmOrder V k) :
    Fin (V.powersetCard k).card ≃ {x : Finset α // x ∈ V.powersetCard k} :=
  Equiv.ofBijective
    (fun i ↦ ⟨ρ.toFinsetOrder.toList[i.val]'(ρ.toFinsetOrder.length_toList.symm ▸ i.isLt),
      (ρ.toFinsetOrder.mem_toList_iff _).mp (List.getElem_mem _)⟩)
    ⟨fun _ _ h ↦ Fin.ext (ρ.toFinsetOrder.nodup.getElem_inj_iff.mp (congrArg Subtype.val h)),
     fun ⟨x, hx⟩ ↦ by
       obtain ⟨i, _, hix⟩ := List.mem_iff_getElem.mp ((ρ.toFinsetOrder.mem_toList_iff x).mpr hx)
       exact ⟨⟨i, by rwa [← ρ.toFinsetOrder.length_toList]⟩, Subtype.ext hix⟩⟩

theorem admPosEquiv_def {V : Finset α} {k : ℕ} (ρ : AdmOrder V k) :
    ⇑(admPosEquiv ρ) = fun i ↦
      ⟨ρ.toFinsetOrder.toList[i.val]'(ρ.toFinsetOrder.length_toList.symm ▸ i.isLt),
        (ρ.toFinsetOrder.mem_toList_iff _).mp (List.getElem_mem _)⟩ := by rfl

@[simp] theorem admPosEquiv_apply {V : Finset α} {k : ℕ} (ρ : AdmOrder V k)
    (i : Fin (V.powersetCard k).card) : (admPosEquiv ρ i).1 =
      ρ.toFinsetOrder.toList[i.val]'(ρ.toFinsetOrder.length_toList.symm ▸ i.isLt) := by rfl

theorem admPosEquiv_lt_iff {V : Finset α} {k : ℕ} (ρ : AdmOrder V k)
    (i j : Fin (V.powersetCard k).card) :
    ρ.lt (admPosEquiv ρ i).1 (admPosEquiv ρ j).1 ↔ i < j :=
  ⟨fun ⟨_, _, _, _, hab, ha, hb⟩ ↦ Fin.lt_def.mpr (by
    have := ρ.toFinsetOrder.nodup.getElem_inj_iff.mp ha
    have := ρ.toFinsetOrder.nodup.getElem_inj_iff.mp hb; omega),
   fun hij ↦ ⟨i.val, j.val, ρ.toFinsetOrder.length_toList.symm ▸ i.isLt,
    ρ.toFinsetOrder.length_toList.symm ▸ j.isLt, hij, rfl, rfl⟩⟩

/-- Induced permutation `w : Equiv.Perm (Fin |C(V, k)|)` transporting `ρ` to `ρ'`. -/
noncomputable def admPerm {V : Finset α} {k : ℕ} (ρ ρ' : AdmOrder V k) :
    Equiv.Perm (Fin (V.powersetCard k).card) :=
  (admPosEquiv ρ').trans (admPosEquiv ρ).symm

theorem admPerm_def {V : Finset α} {k : ℕ} (ρ ρ' : AdmOrder V k) :
    admPerm ρ ρ' = (admPosEquiv ρ').trans (admPosEquiv ρ).symm := by rfl

@[simp] theorem admPerm_apply {V : Finset α} {k : ℕ} (ρ ρ' : AdmOrder V k)
    (j : Fin (V.powersetCard k).card) :
    admPerm ρ ρ' j = (admPosEquiv ρ).symm (admPosEquiv ρ' j) := Equiv.trans_apply _ _ _

@[simp] theorem admPerm_self {V : Finset α} {k : ℕ} (ρ : AdmOrder V k) : admPerm ρ ρ = 1 := by
  ext j; simp

theorem admPerm_trans {V : Finset α} {k : ℕ} (ρ₁ ρ₂ ρ₃ : AdmOrder V k) :
    admPerm ρ₁ ρ₂ * admPerm ρ₂ ρ₃ = admPerm ρ₁ ρ₃ := by ext j; simp

/-- Explicit sequence of elementary equivalences from `ρ₁` to `ρ₂`. -/
inductive ElemEquivSeq {V : Finset α} {k : ℕ} : AdmOrder V k → AdmOrder V k → Type _
  | nil (ρ : AdmOrder V k) : ElemEquivSeq ρ ρ
  | cons {ρ₁ ρ₂ ρ₃ : AdmOrder V k} (h : ElemEquivOne ρ₁ ρ₂)
      (rest : ElemEquivSeq ρ₂ ρ₃) : ElemEquivSeq ρ₁ ρ₃

private lemma admPerm_swapAdj {V : Finset α} {k : ℕ} {ρ₁ ρ₂ : AdmOrder V k}
    {pre suf : List (Finset α)} {a b : Finset α}
    (h1 : ρ₁.toFinsetOrder.toList = pre ++ [a, b] ++ suf)
    (h2 : ρ₂.toFinsetOrder.toList = pre ++ [b, a] ++ suf)
    (hi : pre.length < (V.powersetCard k).card - 1) :
    admPerm ρ₁ ρ₂ =
      (TauCeti.permCoxeterSystem (V.powersetCard k).card).simple ⟨pre.length, hi⟩ := by
  let i : Fin ((V.powersetCard k).card - 1) := ⟨pre.length, hi⟩
  rw [TauCeti.permCoxeterSystem_simple, transposition_eq_swap]
  refine Equiv.ext fun j ↦ (admPosEquiv ρ₁).injective (Subtype.ext ?_)
  simp only [admPerm_apply, Equiv.apply_symm_apply, admPosEquiv_apply]
  have h1' : ρ₁.toFinsetOrder.toList = pre ++ ([a, b] ++ suf) := by
    simpa [List.append_assoc] using h1
  have h2' : ρ₂.toFinsetOrder.toList = pre ++ ([b, a] ++ suf) := by
    simpa [List.append_assoc] using h2
  by_cases hj1 : j = strand i
  · subst hj1; rw [Equiv.swap_apply_left]; simp only [h2', h1', val_strand, val_strandSucc, i]
    rw [List.getElem_append_right le_rfl,
      List.getElem_append_right (by omega : pre.length ≤ pre.length + 1)]; simp
  · by_cases hj2 : j = strandSucc i
    · subst hj2; rw [Equiv.swap_apply_right]; simp only [h2', h1', val_strand, val_strandSucc, i]
      rw [List.getElem_append_right (by omega : pre.length ≤ pre.length + 1),
        List.getElem_append_right le_rfl]; simp
    · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      have hne1 : j.val ≠ pre.length := fun e ↦ hj1 (Fin.ext (by simpa [val_strand, i] using e))
      have hne2 : j.val ≠ pre.length + 1 :=
        fun e ↦ hj2 (Fin.ext (by simpa [val_strandSucc, i] using e))
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · simp only [h2', h1', List.getElem_append_left hlt]
      · simp only [h2', h1', List.getElem_append_right hgt.le,
          List.getElem_append_right (show ([b, a] : List (Finset α)).length ≤ j.val - pre.length
            by simp; omega),
          List.getElem_append_right (show ([a, b] : List (Finset α)).length ≤ j.val - pre.length
            by simp; omega), List.length_cons, List.length_nil]

/-- Unique adjacent swap position `i : Fin (N - 1)` corresponding to an `ElemEquivOne` step. -/
noncomputable def elemEquivOneIdx {V : Finset α} {k : ℕ} {ρ₁ ρ₂ : AdmOrder V k}
    (h : ElemEquivOne ρ₁ ρ₂) : Fin ((V.powersetCard k).card - 1) :=
  ⟨h.choose.length, by
    obtain ⟨suf, a, b, h1, _, _⟩ := h.choose_spec
    have hlen := ρ₁.toFinsetOrder.length_toList; rw [h1] at hlen
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega⟩

theorem elemEquivOneIdx_spec {V : Finset α} {k : ℕ} {ρ₁ ρ₂ : AdmOrder V k}
    (h : ElemEquivOne ρ₁ ρ₂) :
    admPerm ρ₁ ρ₂ =
      (TauCeti.permCoxeterSystem (V.powersetCard k).card).simple (elemEquivOneIdx h) := by
  obtain ⟨suf, a, b, h1, h2, _⟩ := h.choose_spec
  exact admPerm_swapAdj h1 h2 (elemEquivOneIdx h).isLt

private lemma elemEquivOneIdx_eq_of_split {V : Finset α} {k : ℕ} {ρ₁ ρ₂ : AdmOrder V k}
    (h : ElemEquivOne ρ₁ ρ₂) {pre suf : List (Finset α)} {a b : Finset α}
    (h1 : ρ₁.toFinsetOrder.toList = pre ++ [a, b] ++ suf)
    (h2 : ρ₂.toFinsetOrder.toList = pre ++ [b, a] ++ suf) :
    (elemEquivOneIdx h).val = pre.length := by
  have hi : pre.length < (V.powersetCard k).card - 1 := by
    have hlen := ρ₁.toFinsetOrder.length_toList; rw [h1] at hlen
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
  exact congrArg Fin.val ((TauCeti.permCoxeterSystem _).simple_injective
    ((elemEquivOneIdx_spec h).symm.trans (admPerm_swapAdj h1 h2 hi)))

/-- The generator word in `Fin (|C(V, k)| - 1)` associated with an `ElemEquivSeq`. -/
noncomputable def ElemEquivSeq.toWord {V : Finset α} {k : ℕ} :
    ∀ {ρ₁ ρ₂ : AdmOrder V k}, ElemEquivSeq ρ₁ ρ₂ → List (Fin ((V.powersetCard k).card - 1))
  | _, _, .nil _ => []
  | _, _, .cons h rest => elemEquivOneIdx h :: rest.toWord

@[simp] theorem ElemEquivSeq.toWord_nil {V : Finset α} {k : ℕ} (ρ : AdmOrder V k) :
    (ElemEquivSeq.nil ρ).toWord = [] := by rfl

@[simp] theorem ElemEquivSeq.toWord_cons {V : Finset α} {k : ℕ} {ρ₁ ρ₂ ρ₃ : AdmOrder V k}
    (h : ElemEquivOne ρ₁ ρ₂) (rest : ElemEquivSeq ρ₂ ρ₃) :
    (ElemEquivSeq.cons h rest).toWord = elemEquivOneIdx h :: rest.toWord := by rfl

theorem ElemEquivSeq.elemEquiv {V : Finset α} {k : ℕ} {ρ₁ ρ₂ : AdmOrder V k}
    (seq : ElemEquivSeq ρ₁ ρ₂) : ElemEquiv ρ₁ ρ₂ := by
  induction seq with
  | nil => exact elemEquiv_refl _
  | cons h _ ih => exact elemEquiv_trans (Relation.ReflTransGen.single h) ih

private def ElemEquivSeq.append {V : Finset α} {k : ℕ} {ρ₁ ρ₂ ρ₃ : AdmOrder V k} :
    ElemEquivSeq ρ₁ ρ₂ → ElemEquivSeq ρ₂ ρ₃ → ElemEquivSeq ρ₁ ρ₃
  | .nil _, s₂ => s₂
  | .cons h rest, s₂ => .cons h (rest.append s₂)

theorem ElemEquivSeq.nonempty_of_elemEquiv {V : Finset α} {k : ℕ} {ρ₁ ρ₂ : AdmOrder V k}
    (h : ElemEquiv ρ₁ ρ₂) : Nonempty (ElemEquivSeq ρ₁ ρ₂) := by
  induction h with
  | refl => exact ⟨.nil _⟩
  | tail _ hstep ih => obtain ⟨s⟩ := ih; exact ⟨s.append (.cons hstep (.nil _))⟩

/-- Forward direction: an `ElemEquivSeq` from `ρ` to `ρ'` yields a word for `admPerm ρ ρ'`. -/
theorem wordProd_elemEquivSeq_toWord {V : Finset α} {k : ℕ} {ρ ρ' : AdmOrder V k}
    (seq : ElemEquivSeq ρ ρ') :
    (TauCeti.permCoxeterSystem (V.powersetCard k).card).wordProd seq.toWord = admPerm ρ ρ' := by
  induction seq with
  | nil ρ => simp
  | @cons _ _ _ h _ ih =>
    rw [ElemEquivSeq.toWord_cons, CoxeterSystem.wordProd_cons, ih, ← elemEquivOneIdx_spec h,
      admPerm_trans]

/-- Equivalent admissible orders determine a word in `S_N` for `admPerm ρ ρ'`. -/
theorem exists_word_of_elemEquiv {V : Finset α} {k : ℕ} {ρ ρ' : AdmOrder V k}
    (heq : ElemEquiv ρ ρ') :
    ∃ ω : List (Fin ((V.powersetCard k).card - 1)),
      (TauCeti.permCoxeterSystem (V.powersetCard k).card).wordProd ω = admPerm ρ ρ' :=
  let ⟨seq⟩ := ElemEquivSeq.nonempty_of_elemEquiv heq
  ⟨seq.toWord, wordProd_elemEquivSeq_toWord seq⟩

private lemma not_sharePacket_of_discord_of_elemEquiv {V : Finset α} {k : ℕ} {ρ ρ' : AdmOrder V k}
    (heq : ElemEquiv ρ ρ') {a b : Finset α} (haS : a ∈ V.powersetCard k)
    (hbS : b ∈ V.powersetCard k) (hab : ρ.lt a b) (hba : ρ'.lt b a) : ¬ SharePacket a b k := by
  rintro ⟨X, hXc, haX, hbX⟩
  have hne : a ≠ b := fun e ↦ ρ.lt_irrefl a (e ▸ hab)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hne ((Finset.card_eq_zero.mp (mem_packet.mp haX).2).trans
      (Finset.card_eq_zero.mp (mem_packet.mp hbX).2).symm)
  · have hcu := Finset.card_union_add_card_inter a b
    have hci : (a ∩ b).card < k := by
      rw [← (mem_packet.mp haX).2]; refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]; refine ⟨Finset.inter_subset_left, fun e ↦ hne ?_⟩
      exact Finset.eq_of_subset_of_card_le (e ▸ Finset.inter_subset_right)
        (by rw [(mem_packet.mp haX).2, (mem_packet.mp hbX).2])
    have hcle := Finset.card_le_card
      (Finset.union_subset (mem_packet.mp haX).1 (mem_packet.mp hbX).1)
    have habX : a ∪ b = X := Finset.eq_of_subset_of_card_le
      (Finset.union_subset (mem_packet.mp haX).1 (mem_packet.mp hbX).1)
      (by rw [(mem_packet.mp haX).2, (mem_packet.mp hbX).2] at *; omega)
    have hXv : X ∈ V.powersetCard (k + 1) := habX ▸ Finset.mem_powersetCard.mpr
      ⟨Finset.union_subset (Finset.mem_powersetCard.mp haS).1
        (Finset.mem_powersetCard.mp hbS).1, habX ▸ hXc⟩
    have hinv := invSet_eq_of_elemEquiv heq
    rcases lexLt_trichotomous a b with hlex | rfl | hlex
    · exact ρ.lt_asymm hab ((mem_invSet_iff_forall hk hXv).mp
        (hinv ▸ mem_invSet_iff.mpr ⟨hXv, a, haX, b, hbX, hlex, hba⟩) haX hbX hlex)
    · exact hne rfl
    · exact ρ.lt_asymm hab ((not_mem_invSet_iff_forall hXv).mp (hinv ▸ fun hm ↦
        ρ'.lt_asymm hba ((mem_invSet_iff_forall hk hXv).mp hm hbX haX hlex)) hbX haX hlex)

/-- Converse of `wordProd_elemEquivSeq_toWord`: every reduced word for `admPerm ρ ρ'` is realized
step-by-step by an `ElemEquivSeq` of elementary equivalences from `ρ` to `ρ'`. -/
theorem exists_elemEquivSeq_of_isReduced {V : Finset α} {k : ℕ}
    (ω : List (Fin ((V.powersetCard k).card - 1))) :
    ∀ {ρ ρ' : AdmOrder V k}, ElemEquiv ρ ρ' →
      (TauCeti.permCoxeterSystem (V.powersetCard k).card).IsReduced ω →
      (TauCeti.permCoxeterSystem (V.powersetCard k).card).wordProd ω = admPerm ρ ρ' →
      ∃ seq : ElemEquivSeq ρ ρ', seq.toWord = ω := by
  induction ω with
  | nil =>
    intro ρ ρ' _ _ hprod
    have hperm : admPerm ρ ρ' = 1 := hprod.symm.trans (CoxeterSystem.wordProd_nil _)
    have heq : ρ = ρ' := AdmOrder.ext (FinsetOrder.ext (List.ext_getElem
        (ρ.toFinsetOrder.length_toList.trans ρ'.toFinsetOrder.length_toList.symm)
        fun i hi1 _ ↦ by
      have hiN : i < (V.powersetCard k).card := ρ.toFinsetOrder.length_toList ▸ hi1
      simpa [admPerm_apply] using (congrArg (fun x ↦ (admPosEquiv ρ x).1)
        (DFunLike.congr_fun hperm ⟨i, hiN⟩)).symm))
    subst heq; exact ⟨.nil _, rfl⟩
  | cons i ω' ih =>
    intro ρ ρ' heq hred hprod
    let cs := TauCeti.permCoxeterSystem (V.powersetCard k).card
    have hlt_inv : (admPerm ρ ρ')⁻¹ (strandSucc i) < (admPerm ρ ρ')⁻¹ (strand i) :=
      TauCeti.isLeftDescent_permCoxeterSystem_iff.mp (hprod ▸ hred.isLeftDescent_wordProd_cons)
    have hlen := ρ.toFinsetOrder.length_toList
    have hiL : i.val < ρ.toFinsetOrder.toList.length := by omega
    have hiL1 : i.val + 1 < ρ.toFinsetOrder.toList.length := by omega
    let a := ρ.toFinsetOrder.toList[i.val]'hiL; let b := ρ.toFinsetOrder.toList[i.val + 1]'hiL1
    let pre := ρ.toFinsetOrder.toList.take i.val; let suf := ρ.toFinsetOrder.toList.drop (i.val + 2)
    have hsplit : ρ.toFinsetOrder.toList = pre ++ [a, b] ++ suf := by
      conv_lhs => rw [← List.take_append_drop i.val ρ.toFinsetOrder.toList,
        List.drop_eq_getElem_cons hiL, List.drop_eq_getElem_cons hiL1]
      simp [pre, suf, a, b, List.append_assoc]
    have hba' : ρ'.lt b a := by
      have hpos (s : Fin (V.powersetCard k).card) :
          (admPosEquiv ρ' ((admPerm ρ ρ')⁻¹ s)).1 = (admPosEquiv ρ s).1 := by
        have h := congrArg (fun x ↦ (admPosEquiv ρ x).1) ((admPerm ρ ρ').apply_symm_apply s)
        rwa [admPerm_apply, Equiv.apply_symm_apply] at h
      have hlt' := (admPosEquiv_lt_iff ρ' _ _).mpr hlt_inv
      rw [hpos (strandSucc i), hpos (strand i)] at hlt'
      simpa [admPosEquiv_apply, a, b, val_strand, val_strandSucc] using hlt'
    have hns := not_sharePacket_of_discord_of_elemEquiv heq
      ((ρ.toFinsetOrder.mem_toList_iff a).mp (List.getElem_mem hiL))
      ((ρ.toFinsetOrder.mem_toList_iff b).mp (List.getElem_mem hiL1))
      ⟨i.val, i.val + 1, hiL, hiL1, Nat.lt_succ_self _, rfl, rfl⟩ hba'
    let ρ₁ := ρ.swapAdj hsplit hns
    have he1 : ElemEquivOne ρ ρ₁ := ⟨pre, suf, a, b, hsplit, rfl, hns⟩
    have hidx : elemEquivOneIdx he1 = i := Fin.ext <| by
      rw [elemEquivOneIdx_eq_of_split he1 hsplit rfl]
      simp [pre, Nat.min_eq_left (by omega : i.val ≤ ρ.toFinsetOrder.toList.length)]
    have hprod1 : cs.wordProd ω' = admPerm ρ₁ ρ' := (mul_left_cancel (a := cs.simple i)
      (((hidx ▸ elemEquivOneIdx_spec he1).symm ▸ admPerm_trans ρ ρ₁ ρ').trans
        (hprod.symm.trans (cs.wordProd_cons i ω')))).symm
    obtain ⟨seq', hseq'⟩ := ih (elemEquiv_trans (elemEquiv_symm (.single he1)) heq)
      (by simpa using hred.drop 1) hprod1
    exact ⟨.cons he1 seq', by simp [hidx, hseq']⟩

end OverIt

/-! ### Packet Flips and the Manin--Schechtman Theorem -/

section ManinSchechtman

variable {α : Type*} [LinearOrder α]

/-- Repaired inversion-set formula: `invSet (packetFlip ρ hX) = symmDiff (invSet ρ) {X}`. -/
theorem admFlip_invSet {V : Finset α} {k : ℕ} (hk : 1 ≤ k) (ρ : AdmOrder V k)
    {X : Finset α} (hX : X ∈ flippablePackets ρ) :
    invSet (packetFlip ρ hX) = symmDiff (invSet ρ) {X} := invSet_packetFlip hk ρ hX

theorem admFlip_invSet_of_notMem {V : Finset α} {k : ℕ} (hk : 1 ≤ k) (ρ : AdmOrder V k)
    {X : Finset α} (hX : X ∈ flippablePackets ρ) (hnot : X ∉ invSet ρ) :
    invSet (packetFlip ρ hX) = insert X (invSet ρ) := by
  rw [invSet_packetFlip hk ρ hX]; ext Y; simp [Finset.mem_symmDiff]
  by_cases hYX : Y = X <;> simp [hYX, hnot]

theorem admFlip_invSet_of_mem {V : Finset α} {k : ℕ} (hk : 1 ≤ k) (ρ : AdmOrder V k)
    {X : Finset α} (hX : X ∈ flippablePackets ρ) (hmem : X ∈ invSet ρ) :
    invSet (packetFlip ρ hX) = (invSet ρ).erase X := by
  rw [invSet_packetFlip hk ρ hX]; ext Y; simp [Finset.mem_symmDiff]
  by_cases hYX : Y = X <;> simp [hYX, hmem]

/-- Well-definedness of packet flips on elementary equivalence classes. -/
theorem elemEquiv_packetFlip_of_elemEquiv {V : Finset α} {k : ℕ} (hk : 1 ≤ k)
    {ρ₁ ρ₂ : AdmOrder V k} (heq : ElemEquiv ρ₁ ρ₂) {X : Finset α}
    (h1 : X ∈ flippablePackets ρ₁) (h2 : X ∈ flippablePackets ρ₂) :
    ElemEquiv (packetFlip ρ₁ h1) (packetFlip ρ₂ h2) := by
  rw [elemEquiv_iff_invSet_eq hk, invSet_packetFlip hk ρ₁ h1, invSet_packetFlip hk ρ₂ h2,
    invSet_eq_of_elemEquiv heq]

/-- Consistency of `packetFlipQ` with representative flips. -/
theorem flipR_eq_packetFlipQ {V : Finset α} {k : ℕ} (hk : 1 ≤ k) (ρ : AdmOrder V k)
    {X : Finset α} (hX : X ∈ flippablePackets ρ)
    (hXQ : X ∈ flippablePacketsQ (Quotient.mk (higherBruhatOrderSetoid V k) ρ)) :
    packetFlipQ hk (Quotient.mk (higherBruhatOrderSetoid V k) ρ) hXQ =
      Quotient.mk (higherBruhatOrderSetoid V k) (packetFlip ρ hX) :=
  packetFlipQ_mk hk ρ hX hXQ

/-- Repaired Manin--Schechtman Theorem (`M = |C(V, k + 1)|`, `1 ≤ k`): ranked poset structure,
unique extrema `rMin` and `rMax`, maximal-chain bijection with `AdmOrder V (k + 1)`, and
injectivity of `invSetQ`. -/
theorem maninSchechtman_theorem (V : Finset α) (k : ℕ) [NeZero k] :
    (∀ r₁ r₂ : HigherBruhatOrder V k, r₁ ≤ r₂ → (invSetQ r₁).card ≤ (invSetQ r₂).card) ∧
    (∀ r₁ r₂ : HigherBruhatOrder V k, r₁ ⋖ r₂ ↔ ∃ X, UpwardFlip r₁ X r₂) ∧
    (∀ r₁ r₂ : HigherBruhatOrder V k, r₁ ⋖ r₂ → (invSetQ r₂).card = (invSetQ r₁).card + 1) ∧
    ((∀ r : HigherBruhatOrder V k, rMin V k ≤ r ∧ r ≤ rMax V k) ∧
      invSetQ (rMin V k) = ∅ ∧ invSetQ (rMax V k) = V.powersetCard (k + 1)) ∧
    Nonempty (MaxChain V k ≃ AdmOrder V (k + 1)) ∧
    Function.Injective (invSetQ (V := V) (k := k)) := by
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  refine ⟨fun _ _ h ↦ card_invSetQ_le_of_maninSchechtmanLE hk h,
    fun _ _ ↦ covBy_iff_upwardFlip,
    fun _ _ h ↦ let ⟨_, hf⟩ := covBy_iff_upwardFlip.mp h; upwardFlip_card_invSetQ hk hf,
    ⟨fun r ↦ ⟨rMin_le r, le_rMax r⟩, invSetQ_rMin V k, invSetQ_rMax V hk⟩,
    ⟨maninSchechtmanMaxChainEquiv⟩, invSetQ_injective hk⟩

end ManinSchechtman

/-! ### Weak Left Bruhat Order and Reduced-Expression Graph -/

section BruhatAndRex

private lemma toFinset_take_succ {β : Type*} [DecidableEq β] (L : List β) {i : ℕ}
    (hi : i < L.length) :
    (L.take (i + 1)).toFinset = insert (L[i]'hi) (L.take i).toFinset := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.toFinset_append,
    List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_comm,
    Finset.singleton_union]

private lemma orderIso_covBy_iff {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {a b : α} : e a ⋖ e b ↔ a ⋖ b :=
  ⟨fun ⟨hlt, hm⟩ ↦ ⟨e.lt_iff_lt.mp hlt, fun _ h1 h2 ↦ hm (e.lt_iff_lt.mpr h1) (e.lt_iff_lt.mpr h2)⟩,
   fun ⟨hlt, hm⟩ ↦ ⟨e.lt_iff_lt.mpr hlt, fun c h1 h2 ↦
     hm (c := e.symm c) (e.lt_iff_lt.mp (by simpa using h1)) (e.lt_iff_lt.mp (by simpa using h2))⟩⟩

private lemma swap_strand_lt_iff {n : ℕ} (g : Fin (n - 1)) {u v : Fin n}
    (h1 : ¬ (u.val = g.val ∧ v.val = g.val + 1)) (h2 : ¬ (u.val = g.val + 1 ∧ v.val = g.val)) :
    transposition g u < transposition g v ↔ u < v := by
  simp only [Fin.lt_def, val_transposition_apply]; split_ifs <;> omega

private lemma invSet_permToAdmOne_transposition_mul {n : ℕ} {w : Equiv.Perm (Fin n)}
    {g : Fin (n - 1)} (hlt : w⁻¹ (strand g) < w⁻¹ (strandSucc g)) :
    ({w⁻¹ (strand g), w⁻¹ (strandSucc g)} : Finset (Fin n)) ∉ invSet (permToAdmOne n w) ∧
    invSet (permToAdmOne n (transposition g * w)) =
      insert ({w⁻¹ (strand g), w⁻¹ (strandSucc g)} : Finset (Fin n))
        (invSet (permToAdmOne n w)) := by
  let x₀ := w⁻¹ (strand g); let y₀ := w⁻¹ (strandSucc g)
  have h1 : w x₀ = strand g := w.apply_symm_apply _
  have h2 : w y₀ = strandSucc g := w.apply_symm_apply _
  have hnot : ({x₀, y₀} : Finset (Fin n)) ∉ invSet (permToAdmOne n w) := fun hm ↦ by
    rw [mem_invSet_permToAdmOne_iff w hlt, Finset.mem_inversions] at hm
    have hv : (strandSucc g).val < (strand g).val := h1 ▸ h2 ▸ hm.2.2.2
    rw [val_strand, val_strandSucc] at hv; omega
  refine ⟨hnot, ?_⟩; ext X; rw [Finset.mem_insert]
  by_cases hXeq : X = {x₀, y₀}
  · subst hXeq
    have hl : ({x₀, y₀} : Finset (Fin n)) ∈ invSet (permToAdmOne n (transposition g * w)) := by
      rw [mem_invSet_permToAdmOne_iff (transposition g * w) hlt, Finset.mem_inversions]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, hlt, ?_⟩
      change transposition g (w y₀) < transposition g (w x₀)
      rw [h1, h2, transposition_apply_strandSucc, transposition_apply_strand]
      exact Fin.lt_def.mpr (by simp)
    tauto
  · by_cases hX2 : X ∈ (Finset.univ : Finset (Fin n)).powersetCard 2
    · obtain ⟨a, b, hab, rfl⟩ := eq_pair_of_card_two (Finset.mem_powersetCard.mp hX2).2
      rw [mem_invSet_permToAdmOne_iff (transposition g * w) hab,
        mem_invSet_permToAdmOne_iff w hab, Finset.mem_inversions, Finset.mem_inversions]
      have hc1 : ¬ ((w b).val = g.val ∧ (w a).val = g.val + 1) := fun ⟨hb', ha'⟩ ↦ hXeq <| by
        have hb0 : b = x₀ := (Equiv.eq_symm_apply w).mpr (Fin.ext (hb'.trans (val_strand g).symm))
        have ha0 : a = y₀ :=
          (Equiv.eq_symm_apply w).mpr (Fin.ext (ha'.trans (val_strandSucc g).symm))
        rw [ha0, hb0, Finset.pair_comm]
      have hc2 : ¬ ((w b).val = g.val + 1 ∧ (w a).val = g.val) := fun ⟨hb', ha'⟩ ↦ hXeq <| by
        have ha0 : a = x₀ := (Equiv.eq_symm_apply w).mpr (Fin.ext (ha'.trans (val_strand g).symm))
        have hb0 : b = y₀ :=
          (Equiv.eq_symm_apply w).mpr (Fin.ext (hb'.trans (val_strandSucc g).symm))
        rw [ha0, hb0]
      rw [iff_false_intro hXeq, false_or]; simp only [Finset.mem_univ, true_and, hab]
      exact swap_strand_lt_iff g hc1 hc2
    · have h1' : X ∉ invSet (permToAdmOne n (transposition g * w)) :=
        fun m ↦ hX2 (invSet_subset _ m)
      have h2' : X ∉ invSet (permToAdmOne n w) := fun m ↦ hX2 (invSet_subset _ m)
      tauto

private lemma invSet_permToAdmOne_transposition_mul_of_length {n : ℕ} {w : Equiv.Perm (Fin n)}
    {g : Fin (n - 1)}
    (hlen : (TauCeti.permCoxeterSystem n).length (transposition g * w) =
      (TauCeti.permCoxeterSystem n).length w + 1) :
    w⁻¹ (strand g) < w⁻¹ (strandSucc g) ∧
    ({w⁻¹ (strand g), w⁻¹ (strandSucc g)} : Finset (Fin n)) ∉ invSet (permToAdmOne n w) ∧
    invSet (permToAdmOne n (transposition g * w)) =
      insert ({w⁻¹ (strand g), w⁻¹ (strandSucc g)} : Finset (Fin n))
        (invSet (permToAdmOne n w)) := by
  have hnd : ¬ (TauCeti.permCoxeterSystem n).IsLeftDescent w g := fun hd ↦ by
    have := (TauCeti.permCoxeterSystem n).isLeftDescent_iff.mp hd
    rw [TauCeti.permCoxeterSystem_simple] at this; omega
  have hlt := (lt_or_gt_of_ne (w.symm.injective.ne (strand_ne_strandSucc g))).resolve_right
    fun h ↦ hnd (TauCeti.isLeftDescent_permCoxeterSystem_iff.mpr h)
  exact ⟨hlt, invSet_permToAdmOne_transposition_mul hlt⟩

private lemma leftWeakLE_iff_maninSchechtmanLE (n : ℕ) (w₁ w₂ : Equiv.Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).LeftWeakLE w₁ w₂ ↔
      ManinSchechtmanLE
        (Quotient.mk (higherBruhatOrderSetoid (Finset.univ : Finset (Fin n)) 1)
          (permToAdmOne n w₁))
        (Quotient.mk (higherBruhatOrderSetoid (Finset.univ : Finset (Fin n)) 1)
          (permToAdmOne n w₂)) := by
  let cs := TauCeti.permCoxeterSystem n
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · rw [cs.leftWeakLE_iff] at hle
    obtain ⟨ω, hred, hprod⟩ := cs.exists_isReduced (w₂ * w₁⁻¹); rw [hprod] at hle
    induction ω generalizing w₂ with
    | nil => rw [mul_inv_eq_one.mp (hprod.trans cs.wordProd_nil)]; exact Relation.ReflTransGen.refl
    | cons i ω' ih =>
      have hω' : cs.IsReduced ω' := by simpa using hred.drop 1
      let u := cs.wordProd ω' * w₁
      have hwu : w₂ = transposition i * u := by
        rw [← TauCeti.permCoxeterSystem_simple, ← mul_assoc, ← cs.wordProd_cons, ← hprod]; simp
      have hle1 : cs.length w₂ ≤ 1 + cs.length u := by
        simpa [hwu, cs.length_simple, ← TauCeti.permCoxeterSystem_simple] using
          cs.length_mul_le (cs.simple i) u
      have hle2 : cs.length u ≤ ω'.length + cs.length w₁ := by
        simpa [hω'.eq] using cs.length_mul_le (cs.wordProd ω') w₁
      have hl0 : cs.length (cs.wordProd (i :: ω')) = ω'.length + 1 := by simpa using hred.eq
      rw [hl0] at hle
      have hlu : cs.length u = ω'.length + cs.length w₁ := by omega
      have hlw : cs.length (transposition i * u) = cs.length u + 1 := by rw [← hwu]; omega
      obtain ⟨hlt, hnot, hins⟩ := invSet_permToAdmOne_transposition_mul_of_length hlw
      rw [← hwu] at hins
      let X : Finset (Fin n) := {u⁻¹ (strand i), u⁻¹ (strandSucc i)}
      let r₁ : HigherBruhatOrder (Finset.univ : Finset (Fin n)) 1 :=
        Quotient.mk (higherBruhatOrderSetoid _ 1) (permToAdmOne n u)
      let r₂' : HigherBruhatOrder (Finset.univ : Finset (Fin n)) 1 :=
        Quotient.mk (higherBruhatOrderSetoid _ 1) (permToAdmOne n w₂)
      obtain ⟨r₂, hflip⟩ := singleStep_flip (le_refl 1) r₁
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩)
        (by simpa [r₁, invSetQ_mk, X] using hnot)
        (by rw [invSetQ_mk, ← hins, ← invSetQ_mk (ρ := permToAdmOne n w₂)]
            exact invSetQ_isRealizable (le_refl 1) r₂')
      have heq : r₂ = r₂' := invSetQ_injective (le_refl 1)
        (by rw [(upwardFlip_invSetQ (le_refl 1) hflip).2.2, invSetQ_mk, invSetQ_mk, hins])
      dsimp only [r₁, r₂'] at heq hflip
      exact (ih u (hω'.eq ▸ hlu.symm) hω' (by simp [u])).trans
        (Relation.ReflTransGen.single ⟨X, heq ▸ hflip⟩)
  · have hsub := invSetQ_subset_of_maninSchechtmanLE (le_refl 1) hle
    rw [invSetQ_mk, invSetQ_mk] at hsub
    exact Equiv.Perm.inversions_subset_iff_leftWeakLE.mp fun ⟨i, j⟩ hp ↦
      (mem_invSet_permToAdmOne_iff w₂ (Finset.mem_inversions.mp hp).2.2.1).mp
        (hsub ((mem_invSet_permToAdmOne_iff w₁ (Finset.mem_inversions.mp hp).2.2.1).mpr hp))

/-- Order isomorphism between `HigherBruhatOrder Finset.univ 1` (`B(n, 1)`) and the weak left
Bruhat order `(TauCeti.permCoxeterSystem n).LeftWeak` on `Equiv.Perm (Fin n)`. -/
noncomputable def higherBruhatOneOrderIsoLeftWeak (n : ℕ) :
    HigherBruhatOrder (Finset.univ : Finset (Fin n)) 1 ≃o
      (TauCeti.permCoxeterSystem n).LeftWeak where
  toFun := Quotient.lift (fun ρ ↦ CoxeterSystem.LeftWeak.ofElem ((permEquivAdmOne n).symm ρ))
    (fun _ _ h ↦ by rw [elemEquiv_one_iff_eq.mp h])
  invFun a := Quotient.mk (higherBruhatOrderSetoid _ 1) (permToAdmOne n a.elem)
  left_inv r := by
    induction r using Quotient.inductionOn with | h ρ =>
    exact congrArg (Quotient.mk _) ((permEquivAdmOne n).apply_symm_apply ρ)
  right_inv a := CoxeterSystem.LeftWeak.ext <| by
    rw [Quotient.lift_mk, CoxeterSystem.LeftWeak.elem_ofElem, ← permEquivAdmOne_apply,
      (permEquivAdmOne n).symm_apply_apply]
  map_rel_iff' := by
    intro r₁ r₂
    induction r₁ using Quotient.inductionOn with | h ρ₁ =>
    induction r₂ using Quotient.inductionOn with | h ρ₂ =>
    change (TauCeti.permCoxeterSystem n).LeftWeakLE ((permEquivAdmOne n).symm ρ₁)
        ((permEquivAdmOne n).symm ρ₂) ↔
      ManinSchechtmanLE (Quotient.mk (higherBruhatOrderSetoid _ 1) ρ₁)
        (Quotient.mk (higherBruhatOrderSetoid _ 1) ρ₂)
    conv_rhs =>
      rw [← (permEquivAdmOne n).apply_symm_apply ρ₁,
        ← (permEquivAdmOne n).apply_symm_apply ρ₂,
        permEquivAdmOne_apply, permEquivAdmOne_apply]
    exact leftWeakLE_iff_maninSchechtmanLE n _ _

theorem higherBruhatOneOrderIsoLeftWeak_def (n : ℕ) :
    ⇑(higherBruhatOneOrderIsoLeftWeak n) = Quotient.lift
      (fun ρ ↦ CoxeterSystem.LeftWeak.ofElem ((permEquivAdmOne n).symm ρ))
      (fun _ _ h ↦ by rw [elemEquiv_one_iff_eq.mp h]) := by rfl

@[simp] theorem higherBruhatOneOrderIsoLeftWeak_symm_apply (n : ℕ)
    (a : (TauCeti.permCoxeterSystem n).LeftWeak) :
    (higherBruhatOneOrderIsoLeftWeak n).symm a =
      Quotient.mk (higherBruhatOrderSetoid _ 1) (permToAdmOne n a.elem) := by rfl

@[simp] theorem higherBruhatOneOrderIsoLeftWeak_apply_mk (n : ℕ) (w : Equiv.Perm (Fin n)) :
    higherBruhatOneOrderIsoLeftWeak n
        (Quotient.mk (higherBruhatOrderSetoid _ 1) (permToAdmOne n w)) =
      CoxeterSystem.LeftWeak.ofElem w := by
  rw [higherBruhatOneOrderIsoLeftWeak_def, Quotient.lift_mk, ← permEquivAdmOne_apply,
    (permEquivAdmOne n).symm_apply_apply]

@[simp] theorem higherBruhatOneOrderIsoLeftWeak_rMin (n : ℕ) :
    higherBruhatOneOrderIsoLeftWeak n (rMin (Finset.univ : Finset (Fin n)) 1) =
      CoxeterSystem.LeftWeak.ofElem 1 := by
  rw [show rMin (Finset.univ : Finset (Fin n)) 1 =
    Quotient.mk _ (permToAdmOne n 1) from by rw [permToAdmOne_one]; rfl,
    higherBruhatOneOrderIsoLeftWeak_apply_mk]

@[simp] theorem higherBruhatOneOrderIsoLeftWeak_rMax (n : ℕ) :
    higherBruhatOneOrderIsoLeftWeak n (rMax (Finset.univ : Finset (Fin n)) 1) =
      CoxeterSystem.LeftWeak.ofElem Fin.revPerm := by
  rw [show rMax (Finset.univ : Finset (Fin n)) 1 =
    Quotient.mk _ (permToAdmOne n Fin.revPerm) from by rw [permToAdmOne_revPerm]; rfl,
    higherBruhatOneOrderIsoLeftWeak_apply_mk]

theorem mem_invSetQ_iff_mem_inversions (n : ℕ)
    (r : HigherBruhatOrder (Finset.univ : Finset (Fin n)) 1) {i j : Fin n} (hij : i < j) :
    ({i, j} : Finset (Fin n)) ∈ invSetQ r ↔
      (i, j) ∈ (Finset.univ : Finset (Fin n)).inversions
        ((higherBruhatOneOrderIsoLeftWeak n r).elem) := by
  conv_lhs => rw [← (higherBruhatOneOrderIsoLeftWeak n).symm_apply_apply r,
    higherBruhatOneOrderIsoLeftWeak_symm_apply, invSetQ_mk]
  exact mem_invSet_permToAdmOne_iff _ hij

theorem mem_invSetQ_iff_mem_rightInversions (n : ℕ)
    (r : HigherBruhatOrder (Finset.univ : Finset (Fin n)) 1) {i j : Fin n} (hij : i < j) :
    ({i, j} : Finset (Fin n)) ∈ invSetQ r ↔
      Equiv.swap i j ∈ (TauCeti.permCoxeterSystem n).rightInversions
        ((higherBruhatOneOrderIsoLeftWeak n r).elem) := by
  rw [mem_invSetQ_iff_mem_inversions n r hij,
    Equiv.Perm.mem_rightInversions_permCoxeterSystem_swap_iff hij]

/-- Length of any reduced word for `Fin.revPerm` equals `|C(n, 2)|`. -/
theorem length_reducedWord_revPerm {n : ℕ}
    (ω : (TauCeti.permCoxeterSystem n).ReducedWord Fin.revPerm) :
    ω.1.length = ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
  have h := ω.2.1.eq
  rw [ω.2.2, Equiv.Perm.permCoxeterSystem_length_revPerm] at h; simpa using h.symm

private lemma drop_sub_reverse_eq {β : Type*} (L : List β) (j : ℕ) :
    L.reverse.drop (L.length - j) = (L.take j).reverse := by
  have hlen : (L.drop j).reverse.length = L.length - j := by simp
  conv_lhs => arg 2; rw [← List.take_append_drop j L, List.reverse_append]
  rw [← hlen, List.drop_left]

private lemma isPrefixOf_append_left' {α : Type*} [DecidableEq α] {S : Finset (Finset α)}
    {fo : FinsetOrder S} {l₁ l₂ : List (Finset α)} (hl : fo.toList = l₁ ++ l₂) :
    fo.IsPrefixOf l₁.toFinset := by
  intro a b ha hbS hbnot
  obtain ⟨ia, hia, haeq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
  obtain ⟨ib, hib, hbeq⟩ := List.mem_iff_getElem.mp ((fo.mem_toList_iff b).mpr hbS)
  have hlt : ia < ib := by
    by_contra hle; rw [not_lt] at hle; have hib1 : ib < l₁.length := lt_of_le_of_lt hle hia
    exact hbnot (List.mem_toFinset.mpr (List.mem_iff_getElem.mpr
      ⟨ib, hib1, by simpa [hl, List.getElem_append_left hib1] using hbeq⟩))
  exact ⟨ia, ib, by rw [hl, List.length_append]; omega, hib, hlt,
    by simpa [hl, List.getElem_append_left hia] using haeq, hbeq⟩

private lemma take_card_eq_of_isPrefixOf' {α : Type*} [DecidableEq α] {S : Finset (Finset α)}
    (fo : FinsetOrder S) {J : Finset (Finset α)} (hJsub : J ⊆ S) (hpref : fo.IsPrefixOf J) :
    J = (fo.toList.take J.card).toFinset ∧ J.card ≤ fo.toList.length := by
  have hk_le : J.card ≤ fo.toList.length := fo.length_toList ▸ Finset.card_le_card hJsub
  refine ⟨(Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by
    rw [List.toFinset_card_of_nodup (fo.nodup.sublist (List.take_sublist J.card _)),
      List.length_take, min_eq_left hk_le])).symm, hk_le⟩
  by_contra hxJ; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
  rw [List.length_take] at hi; rw [List.getElem_take] at hxJ
  have hiL : i < fo.toList.length := lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have hJ_sub : J ⊆ (fo.toList.take i).toFinset := fun y hy ↦ by
    obtain ⟨j, _, rfl⟩ := List.mem_iff_getElem.mp ((fo.mem_toList_iff y).mpr (hJsub hy))
    obtain ⟨_, _, _, _, _, heqa, heqb⟩ :=
      hpref hy ((fo.mem_toList_iff _).mp (List.getElem_mem hiL)) hxJ
    have := fo.nodup.getElem_inj_iff.mp heqa; have := fo.nodup.getElem_inj_iff.mp heqb
    exact List.mem_toFinset.mpr (List.mem_iff_getElem.mpr
      ⟨j, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩)
  have := Finset.card_le_card hJ_sub
  have := (List.toFinset_card_of_nodup (fo.nodup.sublist (List.take_sublist i _))).le
  have := List.length_take (l := fo.toList) (i := i); omega

private noncomputable def admPrefixSet {n : ℕ} (ρ : AdmOrder (Finset.univ : Finset (Fin n)) 2)
    (j : ℕ) : RealizableSet (Finset.univ : Finset (Fin n)) 2 :=
  ⟨(ρ.toFinsetOrder.toList.take j).toFinset, fun _ hx ↦ (ρ.toFinsetOrder.mem_toList_iff _).mp
    (List.mem_of_mem_take (List.mem_toFinset.mp hx)),
    isRealizable_of_isPrefixOf ρ (isPrefixOf_append_left' (List.take_append_drop j _).symm)⟩

private noncomputable def admPrefixR {n : ℕ} (ρ : AdmOrder (Finset.univ : Finset (Fin n)) 2)
    (j : ℕ) : HigherBruhatOrder (Finset.univ : Finset (Fin n)) 1 :=
  (zieglerOrderIso (V := Finset.univ) (k := 1)).symm (admPrefixSet ρ j)

private lemma invSetQ_admPrefixR {n : ℕ} (ρ : AdmOrder (Finset.univ : Finset (Fin n)) 2) (j : ℕ) :
    invSetQ (admPrefixR ρ j) = (ρ.toFinsetOrder.toList.take j).toFinset := by
  simpa [admPrefixR, admPrefixSet, zieglerOrderIso_apply] using congrArg Subtype.val
    ((zieglerOrderIso (V := (Finset.univ : Finset (Fin n))) (k := 1)).apply_symm_apply
      (admPrefixSet ρ j))

private noncomputable def admStepPerm {n : ℕ} (ρ : AdmOrder (Finset.univ : Finset (Fin n)) 2)
    (j : ℕ) : Equiv.Perm (Fin n) :=
  (higherBruhatOneOrderIsoLeftWeak n (admPrefixR ρ j)).elem

private lemma invSet_permToAdmOne_admStepPerm {n : ℕ}
    (ρ : AdmOrder (Finset.univ : Finset (Fin n)) 2) (j : ℕ) :
    invSet (permToAdmOne n (admStepPerm ρ j)) = (ρ.toFinsetOrder.toList.take j).toFinset := by
  have hr : (Quotient.mk (higherBruhatOrderSetoid _ 1) (permToAdmOne n (admStepPerm ρ j)) :
      HigherBruhatOrder (Finset.univ : Finset (Fin n)) 1) = admPrefixR ρ j := by
    rw [← higherBruhatOneOrderIsoLeftWeak_symm_apply, admStepPerm, OrderIso.symm_apply_apply]
  rw [← invSetQ_mk, hr, invSetQ_admPrefixR]

private lemma admStepPerm_covBy {n : ℕ} (ρ : AdmOrder (Finset.univ : Finset (Fin n)) 2)
    (i : Fin ((Finset.univ : Finset (Fin n)).powersetCard 2).card) :
    ∃ g : Fin (n - 1), admStepPerm ρ (i.val + 1) =
        (TauCeti.permCoxeterSystem n).simple g * admStepPerm ρ i.val ∧
      (TauCeti.permCoxeterSystem n).length (admStepPerm ρ i.val) + 1 =
        (TauCeti.permCoxeterSystem n).length (admStepPerm ρ (i.val + 1)) := by
  have hiL : i.val < ρ.toFinsetOrder.toList.length := ρ.toFinsetOrder.length_toList.symm ▸ i.isLt
  let x := ρ.toFinsetOrder.toList[i.val]
  have hxnot : x ∉ invSetQ (admPrefixR ρ i.val) := fun hm ↦ by
    rw [invSetQ_admPrefixR] at hm
    obtain ⟨t, ht, hte⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm)
    rw [List.length_take] at ht; rw [List.getElem_take] at hte
    have := ρ.toFinsetOrder.nodup.getElem_inj_iff.mp hte; omega
  have hJins : insert x (invSetQ (admPrefixR ρ i.val)) = invSetQ (admPrefixR ρ (i.val + 1)) := by
    rw [invSetQ_admPrefixR, invSetQ_admPrefixR, toFinset_take_succ _ hiL]
  obtain ⟨r₂, hflip⟩ := singleStep_flip (le_refl 1) (admPrefixR ρ i.val)
    ((ρ.toFinsetOrder.mem_toList_iff x).mp (List.getElem_mem hiL)) hxnot
    (hJins.symm ▸ invSetQ_isRealizable (le_refl 1) (admPrefixR ρ (i.val + 1)))
  have hr2 : r₂ = admPrefixR ρ (i.val + 1) :=
    invSetQ_injective (le_refl 1) (by rw [(upwardFlip_invSetQ (le_refl 1) hflip).2.2, hJins])
  exact (TauCeti.permCoxeterSystem n).covBy_leftWeak_iff.mp <| by
    simpa [admStepPerm] using (orderIso_covBy_iff (higherBruhatOneOrderIsoLeftWeak n)).mpr
      (covBy_iff_upwardFlip.mpr ⟨x, hr2 ▸ hflip⟩)

private noncomputable def admTwoToReducedWordGen {n : ℕ}
    (ρ : AdmOrder (Finset.univ : Finset (Fin n)) 2)
    (i : Fin ((Finset.univ : Finset (Fin n)).powersetCard 2).card) : Fin (n - 1) :=
  (admStepPerm_covBy ρ i).choose

private lemma admTwoToReducedWord_drop_wordProd {n : ℕ}
    (ρ : AdmOrder (Finset.univ : Finset (Fin n)) 2)
    (j : ℕ) (hj : j ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card) :
    (TauCeti.permCoxeterSystem n).wordProd
        ((List.ofFn (admTwoToReducedWordGen ρ)).reverse.drop
          (((Finset.univ : Finset (Fin n)).powersetCard 2).card - j)) =
      admStepPerm ρ j := by
  let cs := TauCeti.permCoxeterSystem n
  let M := ((Finset.univ : Finset (Fin n)).powersetCard 2).card
  let L := List.ofFn (admTwoToReducedWordGen ρ)
  have hL : L.length = M := List.length_ofFn
  induction j with
  | zero =>
    rw [List.drop_of_length_le (by rw [List.length_reverse, hL]; omega), cs.wordProd_nil]
    have hr0 : admPrefixR ρ 0 = rMin (Finset.univ : Finset (Fin n)) 1 :=
      invSetQ_injective (le_refl 1) (by rw [invSetQ_rMin, invSetQ_admPrefixR]; simp)
    change 1 = admStepPerm ρ 0; simp [admStepPerm, hr0]
  | succ j ih =>
    have htake : L.take (j + 1) = L.take j ++ [admTwoToReducedWordGen ρ ⟨j, hj⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (hL ▸ hj), Option.toList_some,
        List.getElem_ofFn]
    have h1 := drop_sub_reverse_eq L (j + 1); have h2 := drop_sub_reverse_eq L j
    rw [hL] at h1 h2
    change cs.wordProd (L.reverse.drop (M - (j + 1))) = admStepPerm ρ (j + 1)
    rw [h1, htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
      cs.wordProd_cons, ← h2, ih (Nat.le_of_succ_le hj)]
    exact (admStepPerm_covBy ρ ⟨j, hj⟩).choose_spec.1.symm

private noncomputable def admTwoToReducedWord (n : ℕ)
    (ρ : AdmOrder (Finset.univ : Finset (Fin n)) 2) :
    (TauCeti.permCoxeterSystem n).ReducedWord Fin.revPerm :=
  let cs := TauCeti.permCoxeterSystem n
  let M := ((Finset.univ : Finset (Fin n)).powersetCard 2).card
  let ω := (List.ofFn (admTwoToReducedWordGen ρ)).reverse
  have hprod : cs.wordProd ω = Fin.revPerm := by
    have h0 := admTwoToReducedWord_drop_wordProd ρ M le_rfl
    rw [Nat.sub_self, List.drop_zero] at h0
    have hrM : admPrefixR ρ M = rMax (Finset.univ : Finset (Fin n)) 1 :=
      invSetQ_injective (le_refl 1) <| by
        rw [invSetQ_rMax _ (le_refl 1), invSetQ_admPrefixR,
          List.take_of_length_le ρ.toFinsetOrder.length_toList.le]
        ext x; exact List.mem_toFinset.trans (ρ.toFinsetOrder.mem_toList_iff x)
    rw [h0]; simp [admStepPerm, hrM]
  ⟨ω, by rw [CoxeterSystem.IsReduced, hprod, Equiv.Perm.permCoxeterSystem_length_revPerm,
    List.length_reverse, List.length_ofFn]; simp, hprod⟩

private noncomputable def rwWordPerm {n : ℕ}
    (ω : (TauCeti.permCoxeterSystem n).ReducedWord Fin.revPerm) (j : ℕ) : Equiv.Perm (Fin n) :=
  (TauCeti.permCoxeterSystem n).wordProd
    (ω.1.drop (((Finset.univ : Finset (Fin n)).powersetCard 2).card - j))

private noncomputable def rwStepSet {n : ℕ}
    (ω : (TauCeti.permCoxeterSystem n).ReducedWord Fin.revPerm)
    (i : Fin ((Finset.univ : Finset (Fin n)).powersetCard 2).card) : Finset (Fin n) :=
  let M := ((Finset.univ : Finset (Fin n)).powersetCard 2).card
  let g := ω.1[M - 1 - i.val]'(by have := length_reducedWord_revPerm ω; omega)
  ({(rwWordPerm ω i.val)⁻¹ (strand g), (rwWordPerm ω i.val)⁻¹ (strandSucc g)} : Finset (Fin n))

private lemma rwStepSet_take {n : ℕ}
    (ω : (TauCeti.permCoxeterSystem n).ReducedWord Fin.revPerm)
    (j : ℕ) (hj : j ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card) :
    ((List.ofFn (rwStepSet ω)).take j).Nodup ∧
      ((List.ofFn (rwStepSet ω)).take j).toFinset = invSet (permToAdmOne n (rwWordPerm ω j)) := by
  let cs := TauCeti.permCoxeterSystem n
  let M := ((Finset.univ : Finset (Fin n)).powersetCard 2).card
  have hlen := length_reducedWord_revPerm ω
  induction j with
  | zero =>
    have hw0 : rwWordPerm ω 0 = 1 := by
      dsimp only [rwWordPerm]; rw [List.drop_of_length_le (by rw [hlen]; omega), cs.wordProd_nil]
    rw [hw0, permToAdmOne_one, invSet_lex]; exact ⟨by simp, by simp⟩
  | succ j ih =>
    obtain ⟨hnd, heq⟩ := ih (Nat.le_of_succ_le hj)
    let g := ω.1[M - 1 - j]'(by omega)
    have hdrop : ω.1.drop (M - (j + 1)) = g :: ω.1.drop (M - j) := by
      rw [show M - (j + 1) = M - 1 - j by omega, show M - j = (M - 1 - j) + 1 by omega]
      exact List.drop_eq_getElem_cons (by omega)
    have hw_succ : rwWordPerm ω (j + 1) = transposition g * rwWordPerm ω j := by
      dsimp only [rwWordPerm]; rw [hdrop, cs.wordProd_cons, TauCeti.permCoxeterSystem_simple]
    have hlen_succ : cs.length (transposition g * rwWordPerm ω j) =
        cs.length (rwWordPerm ω j) + 1 := by
      rw [← hw_succ]; dsimp only [rwWordPerm]
      rw [(ω.2.1.drop _).eq, (ω.2.1.drop _).eq, List.length_drop, List.length_drop, hlen]; omega
    obtain ⟨_, hnot, hins⟩ := invSet_permToAdmOne_transposition_mul_of_length hlen_succ
    have hiL : j < (List.ofFn (rwStepSet ω)).length := by rw [List.length_ofFn]; exact hj
    have htake : (List.ofFn (rwStepSet ω)).take (j + 1) =
        (List.ofFn (rwStepSet ω)).take j ++ [rwStepSet ω ⟨j, hj⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hiL, Option.toList_some, List.getElem_ofFn]
    have hnotL : rwStepSet ω ⟨j, hj⟩ ∉ (List.ofFn (rwStepSet ω)).take j := fun hm ↦
      hnot (heq ▸ List.mem_toFinset.mpr hm)
    refine ⟨htake ▸ List.nodup_append.mpr ⟨hnd, List.nodup_singleton _,
        fun _ hx _ hy e ↦ hnotL ((List.mem_singleton.mp hy) ▸ e ▸ hx)⟩,
      by rw [toFinset_take_succ _ hiL, List.getElem_ofFn, heq, hw_succ]; exact hins.symm⟩

private noncomputable def reducedWordToAdmTwo (n : ℕ)
    (ω : (TauCeti.permCoxeterSystem n).ReducedWord Fin.revPerm) :
    AdmOrder (Finset.univ : Finset (Fin n)) 2 :=
  let M := ((Finset.univ : Finset (Fin n)).powersetCard 2).card
  let L := List.ofFn (rwStepSet ω)
  have hM := rwStepSet_take ω M le_rfl
  have hL_take : L.take M = L := List.take_of_length_le (by rw [List.length_ofFn])
  have hL_eq : L.toFinset = (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    rw [← hL_take, hM.2, show rwWordPerm ω M = Fin.revPerm from by
      dsimp only [rwWordPerm]; rw [Nat.sub_self, List.drop_zero]; exact ω.2.2,
      permToAdmOne_revPerm, invSet_anti _ (le_refl 1)]
  let fo : FinsetOrder ((Finset.univ : Finset (Fin n)).powersetCard 2) :=
    ⟨L, hL_take ▸ hM.1, fun x ↦ by rw [← List.mem_toFinset, hL_eq]⟩
  ⟨fo, (isAdmissible_iff_forall_prefix_isRealizable (by omega : 1 ≤ 2) fo).mpr
    fun J hJsub hpref ↦ by
      obtain ⟨hJeq, hk_le⟩ := take_card_eq_of_isPrefixOf' fo hJsub hpref
      rw [hJeq]; change IsRealizable _ 2 ((L.take J.card).toFinset)
      rw [(rwStepSet_take ω J.card (by rwa [show L.length = M from List.length_ofFn] at hk_le)).2]
      exact invSet_isRealizable (le_refl 1) _⟩

/-- Bijection between admissible `2`-orders `A(n, 2)` and reduced expressions for the longest
permutation `Fin.revPerm` in `S_n`, reading reduced words right-to-left as ascending chains in
left weak order. -/
noncomputable def admTwoEquivReducedWordLongest (n : ℕ) :
    AdmOrder (Finset.univ : Finset (Fin n)) 2 ≃
      (TauCeti.permCoxeterSystem n).ReducedWord Fin.revPerm where
  toFun := admTwoToReducedWord n
  invFun := reducedWordToAdmTwo n
  left_inv ρ := by
    let M := ((Finset.univ : Finset (Fin n)).powersetCard 2).card
    have hlen : ρ.toFinsetOrder.toList.length = M := ρ.toFinsetOrder.length_toList
    ext1; apply FinsetOrder.ext
    refine List.ext_getElem (by
      change (List.ofFn (rwStepSet (admTwoToReducedWord n ρ))).length = _
      rw [List.length_ofFn, hlen]) fun i _ hi2 ↦ ?_
    have hiM : i < M := by rw [← hlen]; exact hi2
    rw [show (reducedWordToAdmTwo n (admTwoToReducedWord n ρ)).toFinsetOrder.toList[i] =
        rwStepSet (admTwoToReducedWord n ρ) ⟨i, hiM⟩ from by
      change (List.ofFn (rwStepSet _))[i]'(by rw [List.length_ofFn]; exact hiM) = _
      rw [List.getElem_ofFn]]
    let ω := admTwoToReducedWord n ρ
    have hw_eq (j) (hj : j ≤ M) : invSet (permToAdmOne n (rwWordPerm ω j)) =
        (ρ.toFinsetOrder.toList.take j).toFinset := by
      dsimp only [rwWordPerm]
      rw [show ω.1 = (List.ofFn (admTwoToReducedWordGen ρ)).reverse from rfl,
        admTwoToReducedWord_drop_wordProd ρ j hj, invSet_permToAdmOne_admStepPerm]
    have ht1 := (rwStepSet_take ω i hiM.le).2; have ht2 := (rwStepSet_take ω (i + 1) hiM).2
    rw [hw_eq i hiM.le] at ht1; rw [hw_eq (i + 1) hiM] at ht2
    have hiL : i < (List.ofFn (rwStepSet ω)).length := by rw [List.length_ofFn]; exact hiM
    have hnd1 := (rwStepSet_take ω (i + 1) hiM).1
    rw [List.take_add_one, List.getElem?_eq_getElem hiL, Option.toList_some, List.getElem_ofFn]
      at hnd1
    have hnot1 : rwStepSet ω ⟨i, hiM⟩ ∉ (ρ.toFinsetOrder.toList.take i).toFinset := by
      rw [← ht1, List.mem_toFinset]
      exact fun hm ↦ (List.nodup_append.mp hnd1).2.2 _ hm _ (List.mem_singleton_self _) rfl
    have hins : insert (rwStepSet ω ⟨i, hiM⟩) (ρ.toFinsetOrder.toList.take i).toFinset =
        insert ρ.toFinsetOrder.toList[i] (ρ.toFinsetOrder.toList.take i).toFinset := by
      rw [← toFinset_take_succ _ hi2, ← ht2, toFinset_take_succ _ hiL, List.getElem_ofFn, ht1]
    exact (Finset.mem_insert.mp (hins ▸ Finset.mem_insert_self _ _)).resolve_right hnot1
  right_inv ω := by
    let cs := TauCeti.permCoxeterSystem n
    let M := ((Finset.univ : Finset (Fin n)).powersetCard 2).card
    have hlen := length_reducedWord_revPerm ω
    let ρ := reducedWordToAdmTwo n ω
    have hw_eq (j) (hj : j ≤ M) : admStepPerm ρ j = rwWordPerm ω j := by
      apply (permEquivAdmOne n).injective; apply admOne_eq_of_invSet_eq
      rw [permEquivAdmOne_apply, permEquivAdmOne_apply, invSet_permToAdmOne_admStepPerm,
        ← (rwStepSet_take ω j hj).2]; rfl
    ext1; refine List.ext_getElem (by
      change (List.ofFn (admTwoToReducedWordGen ρ)).reverse.length = _
      rw [List.length_reverse, List.length_ofFn, hlen]) fun k _ hk2 ↦ ?_
    have hkM : k < M := by omega
    let j := M - 1 - k; have hjM : j < M := by omega
    rw [show (admTwoToReducedWord n ρ).1[k] =
        (List.ofFn (admTwoToReducedWordGen ρ)).reverse[k]'(by
          rw [List.length_reverse, List.length_ofFn]; exact hkM) from rfl]
    simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
    have hstep := (admStepPerm_covBy ρ ⟨j, hjM⟩).choose_spec.1
    change admStepPerm ρ (j + 1) =
      cs.simple (admTwoToReducedWordGen ρ ⟨j, hjM⟩) * admStepPerm ρ j at hstep
    rw [hw_eq (j + 1) hjM, hw_eq j hjM.le] at hstep
    have hdrop : ω.1.drop (M - (j + 1)) = ω.1[k]'hk2 :: ω.1.drop (M - j) := by
      rw [show M - (j + 1) = k by omega, show M - j = k + 1 by omega]
      exact List.drop_eq_getElem_cons hk2
    have hstep' : rwWordPerm ω (j + 1) = cs.simple (ω.1[k]'hk2) * rwWordPerm ω j := by
      dsimp only [rwWordPerm]; rw [hdrop, cs.wordProd_cons]
    exact cs.simple_injective (mul_right_cancel
      ((show admTwoToReducedWordGen ρ ⟨M - 1 - k, _⟩ = admTwoToReducedWordGen ρ ⟨j, hjM⟩
        from rfl) ▸ hstep.symm.trans hstep'))

/-- Element at position `j` of `(admTwoEquivReducedWordLongest n).symm ω`. -/
theorem admTwoEquivReducedWordLongest_symm_getElem (n : ℕ)
    (ω : (TauCeti.permCoxeterSystem n).ReducedWord Fin.revPerm)
    (j : Fin ((Finset.univ : Finset (Fin n)).powersetCard 2).card) :
    let M := ((Finset.univ : Finset (Fin n)).powersetCard 2).card
    let ρ := (admTwoEquivReducedWordLongest n).symm ω
    let g := ω.1[M - 1 - j.val]'(by have := length_reducedWord_revPerm ω; omega)
    let w := (TauCeti.permCoxeterSystem n).wordProd (ω.1.drop (M - j.val))
    ρ.toFinsetOrder.toList[j.val]'(by rw [ρ.toFinsetOrder.length_toList]; exact j.isLt) =
      ({w⁻¹ (strand g), w⁻¹ (strandSucc g)} : Finset (Fin n)) := by
  change (List.ofFn (rwStepSet ω))[j.val]'(by rw [List.length_ofFn]; exact j.isLt) = _
  rw [List.getElem_ofFn]; rfl

/-- Element at position `j` of `ρ` expressed via `admTwoEquivReducedWordLongest n ρ`. -/
theorem admTwoEquivReducedWordLongest_getElem (n : ℕ)
    (ρ : AdmOrder (Finset.univ : Finset (Fin n)) 2)
    (j : Fin ((Finset.univ : Finset (Fin n)).powersetCard 2).card) :
    let M := ((Finset.univ : Finset (Fin n)).powersetCard 2).card
    let ω := admTwoEquivReducedWordLongest n ρ
    let g := ω.1[M - 1 - j.val]'(by have := length_reducedWord_revPerm ω; omega)
    let w := (TauCeti.permCoxeterSystem n).wordProd (ω.1.drop (M - j.val))
    ρ.toFinsetOrder.toList[j.val]'(by rw [ρ.toFinsetOrder.length_toList]; exact j.isLt) =
      ({w⁻¹ (strand g), w⁻¹ (strandSucc g)} : Finset (Fin n)) := by
  have h := admTwoEquivReducedWordLongest_symm_getElem n (admTwoEquivReducedWordLongest n ρ) j
  simpa [(admTwoEquivReducedWordLongest n).left_inv ρ] using h

/-- Prefix `take j` of `(admTwoEquivReducedWordLongest n).symm ω` equals the inversion set of the
length-`j` suffix product of `ω`. -/
theorem admTwoEquivReducedWordLongest_symm_take_invSet (n : ℕ)
    (ω : (TauCeti.permCoxeterSystem n).ReducedWord Fin.revPerm)
    (j : ℕ) (hj : j ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card) :
    (((admTwoEquivReducedWordLongest n).symm ω).toFinsetOrder.toList.take j).toFinset =
      invSet (permToAdmOne n
        ((TauCeti.permCoxeterSystem n).wordProd
          (ω.1.drop (((Finset.univ : Finset (Fin n)).powersetCard 2).card - j)))) :=
  (rwStepSet_take ω j hj).2

/-- Prefix `take j` of `ρ` equals the inversion set of the length-`j` suffix product of
`admTwoEquivReducedWordLongest n ρ`. -/
theorem admTwoEquivReducedWordLongest_take_invSet (n : ℕ)
    (ρ : AdmOrder (Finset.univ : Finset (Fin n)) 2)
    (j : ℕ) (hj : j ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card) :
    (ρ.toFinsetOrder.toList.take j).toFinset =
      invSet (permToAdmOne n
        ((TauCeti.permCoxeterSystem n).wordProd
          ((admTwoEquivReducedWordLongest n ρ).1.drop
            (((Finset.univ : Finset (Fin n)).powersetCard 2).card - j)))) := by
  have h := admTwoEquivReducedWordLongest_symm_take_invSet n
    (admTwoEquivReducedWordLongest n ρ) j hj
  simpa [(admTwoEquivReducedWordLongest n).left_inv ρ] using h

/-- Flip graph on `HigherBruhatOrder V k` (`1 ≤ k`), whose edges are covering relations
(single upward or downward packet flips). -/
@[expose] def higherBruhatFlipGraph {α : Type*} [LinearOrder α] (V : Finset α) (k : ℕ)
    [NeZero k] : SimpleGraph (HigherBruhatOrder V k) where
  Adj r₁ r₂ := r₁ ⋖ r₂ ∨ r₂ ⋖ r₁
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun hc ↦ hc.ne rfl) (fun hc ↦ hc.ne rfl)⟩

theorem higherBruhatFlipGraph_def {α : Type*} [LinearOrder α] (V : Finset α) (k : ℕ) [NeZero k] :
    (higherBruhatFlipGraph V k).Adj = fun r₁ r₂ ↦ r₁ ⋖ r₂ ∨ r₂ ⋖ r₁ := by rfl

@[simp] theorem higherBruhatFlipGraph_adj_iff {α : Type*} [LinearOrder α] {V : Finset α} {k : ℕ}
    [NeZero k] (r₁ r₂ : HigherBruhatOrder V k) :
    (higherBruhatFlipGraph V k).Adj r₁ r₂ ↔ r₁ ⋖ r₂ ∨ r₂ ⋖ r₁ := Iff.rfl

end BruhatAndRex

end Papers.arxiv_2105_15181
