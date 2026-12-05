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

public import Papers.arxiv_2105_15181.Section2RexGraph

/-!
# Worked Examples, Reduced-Expression Graphs in $S_4$, and §2 Counterexamples

Formalization of all Section 2 worked examples, TikZ diagrams (`DGH:fig:stutst`, `DGH:fig:S4rex`,
`DGH:fig:B42`, `DGH:ex:FlipREx`), and Section 2 errata counterexamples from Daniel Hothem,
*Extending Higher Bruhat Orders to non-longest words in $S_n$* (`arXiv:2105.15181v1`,
`MSthm.tex`). Here `0`-indexed `Fin n` models `I_n = {1, ..., n}`
and Coxeter generators `s = 0, t = 1, u = 2` in `Fin 3` generate `S_4`.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
namespace Papers.arxiv_2105_15181
open HigherBruhat TauCeti TauCeti.BraidGroup

/-! ### Finite Evaluation and Block-Reversal Helpers -/

private def finLexLt {n : ℕ} (S T : Finset (Fin n)) : Bool :=
  if h : (symmDiff S T).Nonempty then decide ((symmDiff S T).min' h ∈ S) else false
private lemma lexLt_iff_finLexLt {n : ℕ} (S T : Finset (Fin n)) :
    lexLt S T ↔ finLexLt S T = true := by
  by_cases h : S = T
  · subst h; simp [finLexLt, isStrictTotalOrder_lexLt.irrefl]
  · simp [finLexLt, Finset.symmDiff_nonempty.mpr h, lexLt_iff_symmDiff_min' h]
private lemma isLexPrefix_of_fin {n : ℕ} {P J : Finset (Finset (Fin n))}
    (h : ∀ u ∈ P, ∀ v ∈ P, finLexLt u v = true → v ∈ J → u ∈ J) : IsLexPrefix P J :=
  fun u v hu hv huv hvJ ↦ h u hu v hv ((lexLt_iff_finLexLt u v).mp huv) hvJ
private lemma isLexSuffix_of_fin {n : ℕ} {P J : Finset (Finset (Fin n))}
    (h : ∀ u ∈ P, ∀ v ∈ P, finLexLt u v = true → u ∈ J → v ∈ J) : IsLexSuffix P J :=
  fun u v hu hv huv huJ ↦ h u hu v hv ((lexLt_iff_finLexLt u v).mp huv) huJ
private lemma finsetOrder_lt_iff_idxOf {β : Type*} [DecidableEq β] {S : Finset β}
    (fo : FinsetOrder S) {a b : β} :
    fo.lt a b ↔ a ∈ fo.toList ∧ b ∈ fo.toList ∧ fo.toList.idxOf a < fo.toList.idxOf b := by
  refine ⟨fun hab ↦ ?_, fun ⟨ha, hb, hij⟩ ↦ ?_⟩
  · have ha := (fo.mem_toList_iff a).mpr hab.mem_left
    have hb := (fo.mem_toList_iff b).mpr hab.mem_right
    have hi := List.idxOf_lt_length_of_mem ha; have hj := List.idxOf_lt_length_of_mem hb
    refine ⟨ha, hb, lt_of_not_ge fun hge ↦ (eq_or_lt_of_le hge).elim
      (fun heq ↦ fo.lt_irrefl a
        ((by rw [← List.getElem_idxOf hi, ← List.getElem_idxOf hj]; congr 1 : b = a) ▸ hab))
      (fun hgt ↦ fo.lt_asymm hab <| by
        simpa [List.getElem_idxOf hj, List.getElem_idxOf hi] using
          List.pairwise_iff_getElem.mp fo.pairwise_lt _ _ hj hi hgt)⟩
  · have hi := List.idxOf_lt_length_of_mem ha; have hj := List.idxOf_lt_length_of_mem hb
    simpa [List.getElem_idxOf hi, List.getElem_idxOf hj] using
      List.pairwise_iff_getElem.mp fo.pairwise_lt _ _ hi hj hij
private lemma finsetOrder_toList_eq_of_pairwise {β : Type*} {S : Finset β} (fo : FinsetOrder S)
    (L : List β) (hlen : L.length = S.card) (hmem : ∀ x ∈ L, x ∈ S) (hpw : L.Pairwise fo.lt) :
    fo.toList = L := by
  classical
  have hnd : L.Nodup :=
    List.Pairwise.imp (S := (· ≠ ·)) (fun hab heq ↦ fo.lt_irrefl _ (heq ▸ hab)) hpw
  have htf : L.toFinset = S := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ hmem x (List.mem_toFinset.mp hx)) (by rw [List.toFinset_card_of_nodup hnd, hlen])
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ absurd hba (fo.lt_asymm hab))
    fo.pairwise_lt hpw ((List.perm_ext_iff_of_nodup fo.nodup hnd).mpr fun x ↦ by
      rw [fo.mem_toList_iff, ← htf, List.mem_toFinset])
private lemma restrict_packet_toList {n k : ℕ} {S : Finset (Finset (Fin n))}
    (fo : FinsetOrder S) (X : Finset (Fin n)) :
    (fo.restrict (packet X k)).toList = fo.toList.filter (· ∈ X.powersetCard k) := by
  change fo.toList.filter (· ∈ packet X k) = _; rw [packet_def]
private def mkAdmOrderFin {n k : ℕ} (L : List (Finset (Fin n))) (hnd : L.Nodup)
    (hmem : ∀ x, x ∈ L ↔ x ∈ (Finset.univ : Finset (Fin n)).powersetCard k)
    (hadm : ∀ X ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
      (∀ a ∈ X.powersetCard k, ∀ b ∈ X.powersetCard k,
        finLexLt a b = true → L.idxOf a < L.idxOf b) ∨
      (∀ a ∈ X.powersetCard k, ∀ b ∈ X.powersetCard k,
        finLexLt a b = true → L.idxOf b < L.idxOf a)) :
    AdmOrder (Finset.univ : Finset (Fin n)) k :=
  let fo : FinsetOrder _ := ⟨L, hnd, hmem⟩
  ⟨fo, fun X hX ↦
    let hm {x} (hx : x ∈ packet X k) := (hmem x).mpr (packet_subset_powersetCard hX hx)
    (hadm X hX).imp
      (fun h a b ha hb hab ↦ (finsetOrder_lt_iff_idxOf fo).mpr ⟨hm ha, hm hb,
        h a (packet_def X k ▸ ha) b (packet_def X k ▸ hb) ((lexLt_iff_finLexLt a b).mp hab)⟩)
      (fun h a b ha hb hab ↦ (finsetOrder_lt_iff_idxOf fo).mpr ⟨hm hb, hm ha,
        h a (packet_def X k ▸ ha) b (packet_def X k ▸ hb) ((lexLt_iff_finLexLt a b).mp hab)⟩)⟩
private def finInvSet {n k : ℕ} (L : List (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard (k + 1)).filter fun X ↦
    decide (∃ a ∈ X.powersetCard k, ∃ b ∈ X.powersetCard k,
      finLexLt a b = true ∧ L.idxOf b < L.length ∧ L.idxOf a < L.length ∧ L.idxOf b < L.idxOf a)
private lemma invSet_eq_finInvSet {n k : ℕ} (ρ : AdmOrder (Finset.univ : Finset (Fin n)) k) :
    invSet ρ = finInvSet (k := k) ρ.toFinsetOrder.toList := by
  ext X; simp only [mem_invSet_iff, finInvSet, Finset.mem_filter, decide_eq_true_eq, packet_def]
  refine and_congr_right fun _ ↦ exists_congr fun a ↦ and_congr_right fun _ ↦
    exists_congr fun b ↦ and_congr_right fun _ ↦ ?_
  rw [lexLt_iff_finLexLt, show ρ.lt b a ↔ ρ.toFinsetOrder.lt b a from Iff.rfl,
    finsetOrder_lt_iff_idxOf, List.idxOf_lt_length_iff, List.idxOf_lt_length_iff]
private def finFlippablePackets {n k : ℕ} (L : List (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard (k + 1)).filter fun X ↦
    let P := X.powersetCard k
    decide (∀ a ∈ P, ∀ c ∈ P, ∀ b ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      L.idxOf a < L.idxOf b → L.idxOf b < L.idxOf c → b ∈ P)
private lemma flippablePackets_eq_finFlippable {n k : ℕ}
    (ρ : AdmOrder (Finset.univ : Finset (Fin n)) k) :
    flippablePackets ρ = finFlippablePackets (k := k) ρ.toFinsetOrder.toList := by
  ext X; simp only [mem_flippablePackets, finFlippablePackets, Finset.mem_filter, decide_eq_true_eq]
  refine and_congr_right fun hX ↦ ⟨fun hint a ha c hc b hbS hab hbc ↦ ?_,
    fun h a b c ha hc hab hbc ↦ ?_⟩
  · rw [← packet_def] at ha hc ⊢
    have hm {x} (hx : x ∈ (Finset.univ : Finset (Fin n)).powersetCard k) :=
      (ρ.toFinsetOrder.mem_toList_iff x).mpr hx
    exact hint ha hc ((finsetOrder_lt_iff_idxOf ρ.toFinsetOrder).mpr
      ⟨hm (packet_subset_powersetCard hX ha), hm hbS, hab⟩)
      ((finsetOrder_lt_iff_idxOf ρ.toFinsetOrder).mpr
        ⟨hm hbS, hm (packet_subset_powersetCard hX hc), hbc⟩)
  · have hbS := hab.mem_right; rw [finsetOrder_lt_iff_idxOf] at hab hbc; rw [packet_def] at ha hc ⊢
    exact h a ha c hc b hbS hab.2.2 hbc.2.2
private lemma mem_flippablePackets_of_block {α : Type*} [LinearOrder α] {V : Finset α} {m : ℕ}
    (τ : AdmOrder V m) {X : Finset α} (hXv : X ∈ V.powersetCard (m + 1))
    {pre mid suf : List (Finset α)} (hsplit : τ.toFinsetOrder.toList = pre ++ mid ++ suf)
    (hmid : mid.toFinset = packet X m) : X ∈ flippablePackets τ := by
  rw [mem_flippablePackets]; refine ⟨hXv, fun a b c ha hc hab hbc ↦ ?_⟩
  have hpw := hsplit ▸ τ.toFinsetOrder.pairwise_lt
  obtain ⟨⟨_, _, hp_ms⟩, _, hms⟩ := (List.pairwise_append.mp hpw).imp_left List.pairwise_append.mp
  rw [← hmid, List.mem_toFinset] at ha hc ⊢
  rcases List.mem_append.mp (hsplit ▸ (τ.toFinsetOrder.mem_toList_iff b).mpr hab.mem_right) with
    hbp | hbs
  · exact (List.mem_append.mp hbp).elim (fun hp ↦ absurd (hp_ms b hp a ha) (τ.lt_asymm hab)) id
  · exact absurd (hms c (List.mem_append_right _ hc) b hbs) (τ.lt_asymm hbc)
private lemma packetFlip_toList_of_block {α : Type*} [LinearOrder α] {V : Finset α} {m : ℕ}
    (τ : AdmOrder V m) {X : Finset α} (hX : X ∈ flippablePackets τ)
    {pre mid suf : List (Finset α)} (hsplit : τ.toFinsetOrder.toList = pre ++ mid ++ suf)
    (hmid : mid.toFinset = packet X m) :
    (packetFlip τ hX).toFinsetOrder.toList = pre ++ mid.reverse ++ suf := by
  have hperm : (pre ++ mid.reverse ++ suf).Perm τ.toFinsetOrder.toList :=
    hsplit ▸ ((List.Perm.refl pre).append (List.reverse_perm mid)).append (List.Perm.refl suf)
  have hnd := hsplit ▸ τ.toFinsetOrder.nodup; have hpw := hsplit ▸ τ.toFinsetOrder.pairwise_lt
  obtain ⟨⟨_, _, hd1⟩, _, hd2⟩ := (List.nodup_append.mp hnd).imp_left List.nodup_append.mp
  obtain ⟨⟨hp1, hp2, hl1⟩, hp3, hl2⟩ :=
    (List.pairwise_append.mp hpw).imp_left List.pairwise_append.mp
  have hnp : ∀ x ∈ pre, x ∉ packet X m := fun x hx hm ↦
    hd1 x hx x (List.mem_toFinset.mp (hmid ▸ hm)) rfl
  have hns : ∀ x ∈ suf, x ∉ packet X m := fun x hx hm ↦
    hd2 x (List.mem_append_right _ (List.mem_toFinset.mp (hmid ▸ hm))) x hx rfl
  refine finsetOrder_toList_eq_of_pairwise (packetFlip τ hX).toFinsetOrder _
    (hperm.length_eq.trans τ.toFinsetOrder.length_toList)
    (fun x hx ↦ (τ.toFinsetOrder.mem_toList_iff x).mp (hperm.subset hx)) ?_
  rw [List.pairwise_append, List.pairwise_append, List.pairwise_reverse]
  exact ⟨⟨hp1.imp_of_mem fun {u _} hu _ h ↦ (lt_packetFlip_iff τ hX).mpr
        (Or.inr ⟨fun hp ↦ hnp u hu hp.1, h⟩),
      hp2.imp_of_mem fun {u v} hu hv h ↦ (lt_packetFlip_iff τ hX).mpr
        (Or.inl ⟨hmid ▸ List.mem_toFinset.mpr hv, hmid ▸ List.mem_toFinset.mpr hu, h⟩),
      fun u hu v hv ↦ (lt_packetFlip_iff τ hX).mpr
        (Or.inr ⟨fun hp ↦ hnp u hu hp.1, hl1 u hu v (List.mem_reverse.mp hv)⟩)⟩,
    hp3.imp_of_mem fun {u _} hu _ h ↦ (lt_packetFlip_iff τ hX).mpr
      (Or.inr ⟨fun hp ↦ hns u hu hp.1, h⟩),
    fun u hu v hv ↦ (lt_packetFlip_iff τ hX).mpr (Or.inr ⟨fun hp ↦ hns v hv hp.2, hl2 u
      ((List.mem_append.mp hu).elim (List.mem_append_left _)
        (fun hm ↦ List.mem_append_right _ (List.mem_reverse.mp hm))) v hv⟩)⟩
private def genSwap {n : ℕ} (g : Fin (n - 1)) (x : Fin n) : Fin n :=
  if x.val = g.val then ⟨g.val + 1, by omega⟩
  else if x.val = g.val + 1 then ⟨g.val, by omega⟩ else x
private def wordEval {n : ℕ} : List (Fin (n - 1)) → Fin n → Fin n
  | [], x => x
  | g :: ω, x => genSwap g (wordEval ω x)
private lemma wordProd_apply_eq_wordEval {n : ℕ} (ω : List (Fin (n - 1))) (x : Fin n) :
    (TauCeti.permCoxeterSystem n).wordProd ω x = wordEval ω x := by
  induction ω generalizing x with
  | nil => simp [wordEval]
  | cons g ω ih =>
    rw [CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple, Equiv.Perm.mul_apply, ih]
    ext; simp only [wordEval, genSwap, val_transposition_apply]; split_ifs <;> rfl
private lemma wordProd_inv_apply_eq_wordEval_reverse {n : ℕ} (ω : List (Fin (n - 1))) (x : Fin n) :
    ((TauCeti.permCoxeterSystem n).wordProd ω)⁻¹ x = wordEval ω.reverse x := by
  rw [← CoxeterSystem.wordProd_reverse, wordProd_apply_eq_wordEval]
private lemma permCoxeterSystem_length_wordProd_eq {n : ℕ} (ω : List (Fin (n - 1))) :
    (TauCeti.permCoxeterSystem n).length ((TauCeti.permCoxeterSystem n).wordProd ω) =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ wordEval ω p.2 < wordEval ω p.1).card := by
  rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]; simp only [wordProd_apply_eq_wordEval]

/-! ### Part 1: Packets, Lexicographic Orders, Admissibility & Inversions (`MSthm.tex:21-135`) -/

/-- Example `DGH:ex:2pack` (`MSthm.tex:21-25`): `packet {0, 1, 2} 2 = {{0, 1}, {0, 2}, {1, 2}}`. -/
theorem ex_two_packet_finThree :
    packet ({0, 1, 2} : Finset (Fin 3)) 2 = {{0, 1}, {0, 2}, {1, 2}} := by rw [packet_def]; decide
/-- Example `DGH:ex:lexord` (`MSthm.tex:41-46`): `packet {0, 1, 2, 3} 3` under `lex` and `anti`. -/
theorem ex_lex_anti_packet_finFour :
    let V4 : Finset (Fin 4) := Finset.univ
    packet ({0, 1, 2, 3} : Finset (Fin 4)) 3 = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} ∧
    (lexLt ({0, 1, 2} : Finset (Fin 4)) {0, 1, 3} ∧ lexLt ({0, 1, 3} : Finset (Fin 4)) {0, 2, 3} ∧
      lexLt ({0, 2, 3} : Finset (Fin 4)) {1, 2, 3}) ∧
    (AdmOrder.lex V4 3).toFinsetOrder.toList = [{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}] ∧
    (AdmOrder.anti V4 3).toFinsetOrder.toList = [{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}] := by
  intro V4; have hX : ({0, 1, 2, 3} : Finset (Fin 4)) ∈ V4.powersetCard 4 := by decide
  have hlex := (not_mem_invSet_iff_forall hX).mp (by rw [invSet_lex]; exact Finset.notMem_empty _)
  have hanti := (mem_invSet_iff_forall (by decide : 1 ≤ 3) hX).mp
    (by rw [invSet_anti V4 (by decide)]; exact hX)
  have hp : ∀ s : Finset (Fin 4), s.card = 3 → s ∈ packet {0, 1, 2, 3} 3 := fun s hs ↦
    mem_packet.mpr ⟨fun x _ ↦ by fin_cases x <;> simp, hs⟩
  have hl {a b : Finset (Fin 4)} (h : finLexLt a b = true) := (lexLt_iff_finLexLt a b).mpr h
  refine ⟨by rw [packet_def]; decide, ⟨hl rfl, hl rfl, hl rfl⟩,
    finsetOrder_toList_eq_of_pairwise _ _ (by decide) (by decide) ?_,
    finsetOrder_toList_eq_of_pairwise _ _ (by decide) (by decide) ?_⟩
  · simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, implies_true, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      (apply hlex; exact hp _ (by decide); exact hp _ (by decide); exact hl rfl)
  · simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, implies_true, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      (apply hanti; exact hp _ (by decide); exact hp _ (by decide); exact hl rfl)
/-- Admissible `2`-order `23 < 13 < 24 < 14 < 12 < 34` on `C(4, 2)` (`DGH:ex:adm`). -/
def exAdmOrderS4 : AdmOrder (Finset.univ : Finset (Fin 4)) 2 :=
  mkAdmOrderFin [{1, 2}, {0, 2}, {1, 3}, {0, 3}, {0, 1}, {2, 3}] (by decide) (by decide) (by decide)
/-- The `toList` enumeration of `exAdmOrderS4`. -/
theorem exAdmOrderS4_toList :
    exAdmOrderS4.toFinsetOrder.toList = [{1, 2}, {0, 2}, {1, 3}, {0, 3}, {0, 1}, {2, 3}] := by rfl
/-- Examples `DGH:ex:adm` & `DGH:ex:Inv` (`MSthm.tex:57-90, 132-134`): `exAdmOrderS4` packets. -/
theorem exAdmOrderS4_packets_and_invSet :
    let r (X : Finset (Fin 4)) := (exAdmOrderS4.toFinsetOrder.restrict (packet X 2)).toList
    r {0, 1, 2} = [{1, 2}, {0, 2}, {0, 1}] ∧ r {0, 1, 3} = [{1, 3}, {0, 3}, {0, 1}] ∧
    r {0, 2, 3} = [{0, 2}, {0, 3}, {2, 3}] ∧ r {1, 2, 3} = [{1, 2}, {1, 3}, {2, 3}] ∧
    invSet exAdmOrderS4 = {{0, 1, 2}, {0, 1, 3}} := by
  intro r; simp only [r, restrict_packet_toList, invSet_eq_finInvSet, exAdmOrderS4_toList]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩
/-- Non-admissible `2`-order `12 < 13 < 34 < 14 < 24 < 23` on `C(4, 2)` (`DGH:ex:adm`). -/
def exNonAdmOrderS4 : FinsetOrder ((Finset.univ : Finset (Fin 4)).powersetCard 2) :=
  ⟨[{0, 1}, {0, 2}, {2, 3}, {0, 3}, {1, 3}, {1, 2}], by decide, by decide⟩
/-- The `toList` enumeration of `exNonAdmOrderS4`. -/
theorem exNonAdmOrderS4_toList :
    exNonAdmOrderS4.toList = [{0, 1}, {0, 2}, {2, 3}, {0, 3}, {1, 3}, {1, 2}] := by rfl
/-- Example `DGH:ex:adm` (`MSthm.tex:80-90`): `¬ IsAdmissible Finset.univ 2 exNonAdmOrderS4`. -/
theorem exNonAdmOrderS4_packets_and_not_admissible :
    let r (X : Finset (Fin 4)) := (exNonAdmOrderS4.restrict (packet X 2)).toList
    r {0, 1, 2} = [{0, 1}, {0, 2}, {1, 2}] ∧ r {0, 1, 3} = [{0, 1}, {0, 3}, {1, 3}] ∧
    r {0, 2, 3} = [{0, 2}, {2, 3}, {0, 3}] ∧ r {1, 2, 3} = [{2, 3}, {1, 3}, {1, 2}] ∧
    exNonAdmOrderS4.lt {0, 2} {2, 3} ∧ exNonAdmOrderS4.lt {2, 3} {0, 3} ∧
    ¬ IsAdmissible (Finset.univ : Finset (Fin 4)) 2 exNonAdmOrderS4 := by
  intro r
  have h1 : exNonAdmOrderS4.lt {0, 2} {2, 3} := by
    rw [finsetOrder_lt_iff_idxOf, exNonAdmOrderS4_toList]; decide
  have h2 : exNonAdmOrderS4.lt {2, 3} {0, 3} := by
    rw [finsetOrder_lt_iff_idxOf, exNonAdmOrderS4_toList]; decide
  simp only [r, restrict_packet_toList, exNonAdmOrderS4_toList]
  refine ⟨by decide, by decide, by decide, by decide, h1, h2, fun hadm ↦ ?_⟩
  rcases hadm {0, 2, 3} (by decide) with hlex | hanti
  · exact exNonAdmOrderS4.lt_asymm h2 <| hlex (by rw [packet_def]; decide)
      (by rw [packet_def]; decide) ((lexLt_iff_finLexLt _ _).mpr rfl)
  · exact exNonAdmOrderS4.lt_asymm h1 <| hanti (by rw [packet_def]; decide)
      (by rw [packet_def]; decide) ((lexLt_iff_finLexLt _ _).mpr rfl)
/-- Example `DGH:ex:SnInv` (`MSthm.tex:127-130`): `permToAdmOne 3 (t * s)` in `S_3`. -/
theorem ex_sn_inv_s3_ts :
    let cs := TauCeti.permCoxeterSystem 3; let s := cs.simple 0; let t := cs.simple 1
    (permToAdmOne 3 (t * s)).toFinsetOrder.toList = [{1}, {2}, {0}] ∧
    invSet (permToAdmOne 3 (t * s)) = {{0, 1}, {0, 2}} ∧
    (invSet (permToAdmOne 3 (t * s))).card = 2 ∧
    (AdmOrder.anti (Finset.univ : Finset (Fin 3)) 1).toFinsetOrder.toList = [{2}, {1}, {0}] ∧
    permToAdmOne 3 (t * s) ≠ AdmOrder.anti (Finset.univ : Finset (Fin 3)) 1 := by
  intro cs s t
  have hts : t * s = cs.wordProd [1, 0] := by
    rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_singleton]
  have hL : (permToAdmOne 3 (t * s)).toFinsetOrder.toList = [{1}, {2}, {0}] := by
    rw [permToAdmOne_toList, hts]; simp only [cs, wordProd_inv_apply_eq_wordEval_reverse]; decide
  have hinv : invSet (permToAdmOne 3 (t * s)) = {{0, 1}, {0, 2}} := by
    rw [invSet_eq_finInvSet, hL]; decide
  have hanti : (AdmOrder.anti (Finset.univ : Finset (Fin 3)) 1).toFinsetOrder.toList =
      [{2}, {1}, {0}] := by
    rw [← permToAdmOne_revPerm 3, permToAdmOne_toList]
    simp only [show ∀ k : Fin 3, (Fin.revPerm : Equiv.Perm (Fin 3))⁻¹ k = k.rev from fun k ↦ by
      rw [Equiv.Perm.inv_def, Fin.revPerm_symm, Fin.revPerm_apply]]; decide
  refine ⟨hL, hinv, by rw [hinv]; decide, hanti, fun heq ↦ ?_⟩
  have h := congrArg (·.toFinsetOrder.toList) heq; rw [hL, hanti] at h; exact absurd h (by decide)

/-! ### Part 2: String Diagram, $S_4$ Reduced Expressions, and `B(4, 2)` (`MSthm.tex:156-349`) -/

/-- Type of reduced expressions of the longest permutation `Fin.revPerm` in `S_4`. -/
abbrev S4LongestRex : Type := (TauCeti.permCoxeterSystem 4).ReducedWord Fin.revPerm
private def mkS4LongestRex (ω : List (Fin 3)) (hlen : ω.length = 6)
    (heval : ∀ x : Fin 4, wordEval ω x = Fin.rev x) : S4LongestRex :=
  ⟨ω, by
    change (TauCeti.permCoxeterSystem 4).length ((TauCeti.permCoxeterSystem 4).wordProd ω) =
      ω.length
    rw [permCoxeterSystem_length_wordProd_eq, hlen]
    simpa only [heval] using (by decide : (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
      p.1 < p.2 ∧ (p.2).rev < (p.1).rev).card = 6),
    Equiv.ext fun x ↦ (wordProd_apply_eq_wordEval ω x).trans (heval x)⟩
private def s4RexOrderList (w : List (Fin 3)) : List (Finset (Fin 4)) :=
  List.ofFn fun j : Fin 6 ↦
    let g := (w[5 - j.val]?).getD 0; let u := (w.drop (6 - j.val)).reverse
    {wordEval u ⟨g.val, by omega⟩, wordEval u ⟨g.val + 1, by omega⟩}
private lemma admTwoSymm_s4_toList (ω : S4LongestRex) :
    ((admTwoEquivReducedWordLongest 4).symm ω).toFinsetOrder.toList = s4RexOrderList ω.1 := by
  have hc : ((Finset.univ : Finset (Fin 4)).powersetCard 2).card = 6 := by decide
  have hlen : ω.1.length = 6 := by rw [length_reducedWord_revPerm ω]; decide
  refine List.ext_getElem
    (by rw [FinsetOrder.length_toList, hc, s4RexOrderList, List.length_ofFn]) fun i hi1 hi2 ↦ ?_
  have hget := admTwoEquivReducedWordLongest_symm_getElem 4 ω
    ⟨i, by rwa [FinsetOrder.length_toList] at hi1⟩
  dsimp only at hget; dsimp only [s4RexOrderList] at hi2 ⊢; rw [hget, List.getElem_ofFn]
  have hk : 5 - i < ω.1.length := by rw [List.length_ofFn] at hi2; omega
  have hgd : (ω.1[5 - i]?).getD 0 = ω.1[5 - i]'hk := by simp [hk]
  simp only [hc, wordProd_inv_apply_eq_wordEval_reverse, show ∀ g : Fin 3, @strand 4 g =
    ⟨g.val, lt_trans g.isLt (by decide)⟩ from fun g ↦ Fin.ext (@val_strand 4 g), show ∀ g : Fin 3,
    @strandSucc 4 g = ⟨g.val + 1, Nat.add_lt_add_right g.isLt 1⟩ from fun g ↦
    Fin.ext (@val_strandSucc 4 g), hgd]
/-- Reduced word `stsuts = [0, 1, 0, 2, 1, 0]` for `w₀ ∈ S_4` (`DGH:fig:S4rex`). -/
def rex_stsuts : S4LongestRex := mkS4LongestRex [0, 1, 0, 2, 1, 0] rfl (by decide)
/-- Reduced word `stusts = [0, 1, 2, 0, 1, 0]` for `w₀ ∈ S_4` (`DGH:fig:S4rex`). -/
def rex_stusts : S4LongestRex := mkS4LongestRex [0, 1, 2, 0, 1, 0] rfl (by decide)
/-- Reduced word `tstuts = [1, 0, 1, 2, 1, 0]` for `w₀ ∈ S_4` (`DGH:ex:S4Cor`, `DGH:fig:S4rex`). -/
def rex_tstuts : S4LongestRex := mkS4LongestRex [1, 0, 1, 2, 1, 0] rfl (by decide)
/-- Reduced word `stutst = [0, 1, 2, 1, 0, 1]` for `w₀ ∈ S_4` (`DGH:ex:stutst`). -/
def rex_stutst : S4LongestRex := mkS4LongestRex [0, 1, 2, 1, 0, 1] rfl (by decide)
/-- Reduced word `tsutus = [1, 0, 2, 1, 2, 0]` for `w₀ ∈ S_4` (`DGH:ex:S4Cor`, `DGH:fig:S4rex`). -/
def rex_tsutus : S4LongestRex := mkS4LongestRex [1, 0, 2, 1, 2, 0] rfl (by decide)
/-- Reduced word `sutust = [0, 2, 1, 2, 0, 1]` for `w₀ ∈ S_4` (`DGH:fig:S4rex`). -/
def rex_sutust : S4LongestRex := mkS4LongestRex [0, 2, 1, 2, 0, 1] rfl (by decide)
/-- Reduced word `tustus = [1, 2, 0, 1, 2, 0]` for `w₀ ∈ S_4` (`DGH:ex:S4Cor`, `DGH:fig:S4rex`). -/
def rex_tustus : S4LongestRex := mkS4LongestRex [1, 2, 0, 1, 2, 0] rfl (by decide)
/-- Reduced word `tsutsu = [1, 0, 2, 1, 0, 2]` for `w₀ ∈ S_4` (`DGH:fig:S4rex`, `DGH:ex:N(r)`). -/
def rex_tsutsu : S4LongestRex := mkS4LongestRex [1, 0, 2, 1, 0, 2] rfl (by decide)
/-- Reduced word `ustust = [2, 0, 1, 2, 0, 1]` for `w₀ ∈ S_4` (`DGH:fig:S4rex`). -/
def rex_ustust : S4LongestRex := mkS4LongestRex [2, 0, 1, 2, 0, 1] rfl (by decide)
/-- Reduced word `sutsut = [0, 2, 1, 0, 2, 1]` for `w₀ ∈ S_4` (`DGH:fig:S4rex`). -/
def rex_sutsut : S4LongestRex := mkS4LongestRex [0, 2, 1, 0, 2, 1] rfl (by decide)
/-- Reduced word `tustsu = [1, 2, 0, 1, 0, 2]` for `w₀ ∈ S_4` (`DGH:ex:S4Cor`, `DGH:ex:N(r)`). -/
def rex_tustsu : S4LongestRex := mkS4LongestRex [1, 2, 0, 1, 0, 2] rfl (by decide)
/-- Reduced word `ustsut = [2, 0, 1, 0, 2, 1]` for `w₀ ∈ S_4` (`DGH:fig:S4rex`). -/
def rex_ustsut : S4LongestRex := mkS4LongestRex [2, 0, 1, 0, 2, 1] rfl (by decide)
/-- Reduced word `tutstu = [1, 2, 1, 0, 1, 2]` for `w₀ ∈ S_4` (`DGH:ex:S4Cor`, `DGH:fig:S4rex`). -/
def rex_tutstu : S4LongestRex := mkS4LongestRex [1, 2, 1, 0, 1, 2] rfl (by decide)
/-- Reduced word `utstut = [2, 1, 0, 1, 2, 1]` for `w₀ ∈ S_4` (`DGH:fig:S4rex`). -/
def rex_utstut : S4LongestRex := mkS4LongestRex [2, 1, 0, 1, 2, 1] rfl (by decide)
/-- Reduced word `utustu = [2, 1, 2, 0, 1, 2]` for `w₀ ∈ S_4` (`DGH:fig:S4rex`). -/
def rex_utustu : S4LongestRex := mkS4LongestRex [2, 1, 2, 0, 1, 2] rfl (by decide)
/-- Reduced word `utsutu = [2, 1, 0, 2, 1, 2]` for `w₀ ∈ S_4` (`DGH:fig:S4rex`). -/
def rex_utsutu : S4LongestRex := mkS4LongestRex [2, 1, 0, 2, 1, 2] rfl (by decide)
/-- Underlying generator lists of all `16` reduced expressions of `w₀ ∈ S_4`. -/
theorem s4_rex_words :
    rex_stsuts.1 = [0, 1, 0, 2, 1, 0] ∧ rex_stusts.1 = [0, 1, 2, 0, 1, 0] ∧
    rex_tstuts.1 = [1, 0, 1, 2, 1, 0] ∧ rex_stutst.1 = [0, 1, 2, 1, 0, 1] ∧
    rex_tsutus.1 = [1, 0, 2, 1, 2, 0] ∧ rex_sutust.1 = [0, 2, 1, 2, 0, 1] ∧
    rex_tustus.1 = [1, 2, 0, 1, 2, 0] ∧ rex_tsutsu.1 = [1, 0, 2, 1, 0, 2] ∧
    rex_ustust.1 = [2, 0, 1, 2, 0, 1] ∧ rex_sutsut.1 = [0, 2, 1, 0, 2, 1] ∧
    rex_tustsu.1 = [1, 2, 0, 1, 0, 2] ∧ rex_ustsut.1 = [2, 0, 1, 0, 2, 1] ∧
    rex_tutstu.1 = [1, 2, 1, 0, 1, 2] ∧ rex_utstut.1 = [2, 1, 0, 1, 2, 1] ∧
    rex_utustu.1 = [2, 1, 2, 0, 1, 2] ∧ rex_utsutu.1 = [2, 1, 0, 2, 1, 2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- Example `DGH:ex:stutst` & Figure `DGH:fig:stutst` (`MSthm.tex:156-204`). -/
theorem ex_stutst_string_diagram :
    rex_stutst.1 = [0, 1, 2, 1, 0, 1] ∧
    ((admTwoEquivReducedWordLongest 4).symm rex_stutst).toFinsetOrder.toList =
      [{1, 2}, {0, 2}, {0, 1}, {0, 3}, {1, 3}, {2, 3}] ∧
    invSet ((admTwoEquivReducedWordLongest 4).symm rex_stutst) = {{0, 1, 2}} := by
  simp only [invSet_eq_finInvSet, admTwoSymm_s4_toList, s4_rex_words.2.2.2.1]
  exact ⟨trivial, by decide, by decide⟩

/-- Example `DGH:ex:S4Cor` (`MSthm.tex:207-219`): five reduced words, orders, and `invSet`s. -/
theorem ex_s4_correspondence_table :
    let row (ω : S4LongestRex) (L : List (Finset (Fin 4))) (I : Finset (Finset (Fin 4))) :=
      ((admTwoEquivReducedWordLongest 4).symm ω).toFinsetOrder.toList = L ∧
      invSet ((admTwoEquivReducedWordLongest 4).symm ω) = I
    row rex_tstuts [{0, 1}, {0, 2}, {0, 3}, {2, 3}, {1, 3}, {1, 2}] {{1, 2, 3}} ∧
    row rex_tsutus [{0, 1}, {2, 3}, {0, 3}, {0, 2}, {1, 3}, {1, 2}] {{0, 2, 3}, {1, 2, 3}} ∧
    row rex_tustus [{0, 1}, {2, 3}, {0, 3}, {1, 3}, {0, 2}, {1, 2}] {{0, 2, 3}, {1, 2, 3}} ∧
    row rex_tustsu [{2, 3}, {0, 1}, {0, 3}, {1, 3}, {0, 2}, {1, 2}] {{0, 2, 3}, {1, 2, 3}} ∧
    row rex_tutstu [{2, 3}, {1, 3}, {0, 3}, {0, 1}, {0, 2}, {1, 2}]
      {{0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by
  intro row; rcases s4_rex_words with ⟨_, _, h3, _, h5, _, h7, _, _, _, h11, _, h13, _, _, _⟩
  simp only [row, invSet_eq_finInvSet, admTwoSymm_s4_toList, h3, h5, h7, h11, h13]
  exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- Complete list of all 16 reduced expressions of `Fin.revPerm` in `S_4` (`DGH:fig:S4rex`). -/
def s4LongestRexList : List S4LongestRex :=
  [ rex_stsuts, rex_stusts, rex_tstuts, rex_stutst, rex_tsutus, rex_sutust, rex_tustus,
    rex_tsutsu, rex_ustust, rex_sutsut, rex_tustsu, rex_ustsut, rex_tutstu, rex_utstut,
    rex_utustu, rex_utsutu ]
/-- Explicit enumeration of `s4LongestRexList`. -/
theorem s4LongestRexList_def :
    s4LongestRexList = [ rex_stsuts, rex_stusts, rex_tstuts, rex_stutst, rex_tsutus, rex_sutust,
      rex_tustus, rex_tsutsu, rex_ustust, rex_sutsut, rex_tustsu, rex_ustsut, rex_tutstu,
      rex_utstut, rex_utustu, rex_utsutu ] := by rfl
/-- Figure `DGH:fig:S4rex` (`MSthm.tex:227-277`): `s4LongestRexList` is complete and `Nodup`. -/
theorem s4LongestRexList_complete :
    s4LongestRexList.length = 16 ∧ s4LongestRexList.Nodup ∧
    ∀ ω : S4LongestRex, ω ∈ s4LongestRexList := by
  let rawWords : List (List (Fin 3)) :=
    [ [0, 1, 0, 2, 1, 0], [0, 1, 2, 0, 1, 0], [1, 0, 1, 2, 1, 0], [0, 1, 2, 1, 0, 1],
      [1, 0, 2, 1, 2, 0], [0, 2, 1, 2, 0, 1], [1, 2, 0, 1, 2, 0], [1, 0, 2, 1, 0, 2],
      [2, 0, 1, 2, 0, 1], [0, 2, 1, 0, 2, 1], [1, 2, 0, 1, 0, 2], [2, 0, 1, 0, 2, 1],
      [1, 2, 1, 0, 1, 2], [2, 1, 0, 1, 2, 1], [2, 1, 2, 0, 1, 2], [2, 1, 0, 2, 1, 2] ]
  have hmap : s4LongestRexList.map Subtype.val = rawWords := by rfl
  refine ⟨by rfl, List.Nodup.of_map Subtype.val (hmap.symm ▸ (by decide : rawWords.Nodup)),
    fun ω ↦ ?_⟩
  have hlen : ω.1.length = 6 := by rw [length_reducedWord_revPerm ω]; decide
  rcases ω with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩⟩⟩⟩, hred, hprod⟩
  all_goals try (simp only [List.length_cons, List.length_nil] at hlen; omega)
  have hev : ∀ x : Fin 4, wordEval [a, b, c, d, e, f] x = Fin.rev x := fun x ↦ by
    rw [← wordProd_apply_eq_wordEval, hprod, Fin.revPerm_apply]
  suffices hval : [a, b, c, d, e, f] ∈ rawWords by
    rw [← hmap] at hval; obtain ⟨u, hu, huv⟩ := List.mem_map.mp hval
    exact (Subtype.ext huv : u = ⟨[a, b, c, d, e, f], hred, hprod⟩) ▸ hu
  clear hlen hred hprod hmap; fin_cases a <;> fin_cases b <;> (revert c d e f hev; decide)

private def isBraidFin (m : ℕ) (u v : List (Fin 3)) : Bool :=
  decide (∃ k : Fin 5, ∃ i : Fin 3, ∃ j : Fin 3,
    (m = 2 ∧ (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
        u = u.take k.val ++ [i, j] ++ u.drop (k.val + 2) ∧
        v = u.take k.val ++ [j, i] ++ u.drop (k.val + 2)) ∨
      (m = 3 ∧ (j.val = i.val + 1 ∨ i.val = j.val + 1) ∧
        u = u.take k.val ++ [i, j, i] ++ u.drop (k.val + 3) ∧
        v = u.take k.val ++ [j, i, j] ++ u.drop (k.val + 3)))
private lemma braid_of_fin {m : ℕ} {u v : List (Fin 3)} (h : isBraidFin m u v = true) :
    CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A 3) m u v := by
  rcases of_decide_eq_true h with ⟨k, i, j, ⟨rfl, hd, hu, hv⟩ | ⟨rfl, ha, hu, hv⟩⟩
  · have hM := (coxeterMatrixA_eq_two_iff i j).mpr hd
    exact CoxeterSystem.isBraidMoveOfLen_iff.mpr ⟨_, _, i, j, fun e ↦ by subst e; omega, hM,
      by decide, by simpa [CoxeterSystem.leftBraidWord_def, hM] using hu,
      by simpa [CoxeterSystem.leftBraidWord_def, (CoxeterMatrix.A 3).symmetric j i ▸ hM] using hv⟩
  · have hM := (coxeterMatrixA_eq_three_iff i j).mpr ha
    exact CoxeterSystem.isBraidMoveOfLen_iff.mpr ⟨_, _, i, j, fun e ↦ by subst e; omega, hM,
      by decide, by simpa [CoxeterSystem.leftBraidWord_def, hM] using hu,
      by simpa [CoxeterSystem.leftBraidWord_def, (CoxeterMatrix.A 3).symmetric j i ▸ hM] using hv⟩
/-- Figure `DGH:fig:S4rex` (`MSthm.tex:248-275`): all `10` double edges and `8` single edges. -/
theorem ex_s4_rex_graph_edges :
    let B (k : ℕ) (x y : S4LongestRex) :=
      CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A 3) k x.1 y.1
    (B 2 rex_stsuts rex_stusts ∧ B 2 rex_tsutus rex_tustus ∧ B 2 rex_tsutus rex_tsutsu ∧
      B 2 rex_tustus rex_tustsu ∧ B 2 rex_tsutsu rex_tustsu ∧ B 2 rex_sutust rex_ustust ∧
      B 2 rex_sutust rex_sutsut ∧ B 2 rex_ustust rex_ustsut ∧ B 2 rex_sutsut rex_ustsut ∧
      B 2 rex_utustu rex_utsutu) ∧
    (B 3 rex_stsuts rex_tstuts ∧ B 3 rex_stusts rex_stutst ∧ B 3 rex_tstuts rex_tsutus ∧
      B 3 rex_stutst rex_sutust ∧ B 3 rex_tustsu rex_tutstu ∧ B 3 rex_ustsut rex_utstut ∧
      B 3 rex_tutstu rex_utustu ∧ B 3 rex_utstut rex_utsutu) := by
  intro B
  rcases s4_rex_words with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  simp only [B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact braid_of_fin (by decide)

/-- Example `DGH:ex:equiv` (`MSthm.tex:290-298`): `k = 1` rigidity and `ElemEquivOne` in `S_4`. -/
theorem ex_elemEquiv_s4 :
    let e := (admTwoEquivReducedWordLongest 4).symm
    (∀ (n : ℕ) (ρ₁ ρ₂ : AdmOrder (Finset.univ : Finset (Fin n)) 1), ¬ ElemEquivOne ρ₁ ρ₂) ∧
    (e rex_stsuts).toFinsetOrder.toList = [{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}] ∧
    (e rex_stusts).toFinsetOrder.toList = [{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}] ∧
    ElemEquivOne (e rex_stsuts) (e rex_stusts) := by
  intro e
  have h1 : (e rex_stsuts).toFinsetOrder.toList =
      [{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}] := by
    rw [admTwoSymm_s4_toList, s4_rex_words.1]; decide
  have h2 : (e rex_stusts).toFinsetOrder.toList =
      [{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}] := by
    rw [admTwoSymm_s4_toList, s4_rex_words.2.1]; decide
  exact ⟨fun _ ρ₁ ρ₂ ↦ not_elemEquivOne_one ρ₁ ρ₂, h1, h2, ⟨[{0, 1}, {0, 2}], [{1, 3}, {2, 3}],
    {0, 3}, {1, 2}, h1, h2, not_sharePacket_of_card_inter_lt (k := 2) (by decide) (by decide)
      (by decide)⟩⟩

/-- Equivalence-class projection of a reduced word of `Fin.revPerm` in `S_4` to `B(4, 2)`. -/
noncomputable def s4RexClass (ω : S4LongestRex) :
    HigherBruhatOrder (Finset.univ : Finset (Fin 4)) 2 :=
  Quotient.mk (higherBruhatOrderSetoid (Finset.univ : Finset (Fin 4)) 2)
    ((admTwoEquivReducedWordLongest 4).symm ω)
/-- Explicit formula for `s4RexClass ω`. -/
theorem s4RexClass_def (ω : S4LongestRex) :
    s4RexClass ω = Quotient.mk (higherBruhatOrderSetoid (Finset.univ : Finset (Fin 4)) 2)
      ((admTwoEquivReducedWordLongest 4).symm ω) := by rfl
/-- The 8 vertices of `B(4, 2)` in Figure `DGH:fig:B42` (`MSthm.tex:321-349`). -/
noncomputable def b42NodeList : List (HigherBruhatOrder (Finset.univ : Finset (Fin 4)) 2) :=
  [ s4RexClass rex_stsuts, s4RexClass rex_tstuts, s4RexClass rex_stutst, s4RexClass rex_tustsu,
    s4RexClass rex_sutust, s4RexClass rex_tutstu, s4RexClass rex_utstut, s4RexClass rex_utsutu ]
/-- Explicit enumeration of `b42NodeList`. -/
theorem b42NodeList_def :
    b42NodeList = [ s4RexClass rex_stsuts, s4RexClass rex_tstuts, s4RexClass rex_stutst,
      s4RexClass rex_tustsu, s4RexClass rex_sutust, s4RexClass rex_tutstu, s4RexClass rex_utstut,
      s4RexClass rex_utsutu ] := by rfl
private lemma invSetQ_s4RexClass_eq (ω : S4LongestRex) :
    invSetQ (s4RexClass ω) = finInvSet (k := 2) (s4RexOrderList ω.1) := by
  rw [s4RexClass_def, invSetQ_mk, invSet_eq_finInvSet, admTwoSymm_s4_toList]
private def finUpwardS4 (w₁ w₂ : List (Fin 3)) (X : Finset (Fin 4)) : Bool :=
  decide (X ∈ finFlippablePackets (k := 2) (s4RexOrderList w₁) ∧
    X ∉ finInvSet (k := 2) (s4RexOrderList w₁) ∧
    finInvSet (k := 2) (s4RexOrderList w₂) = symmDiff (finInvSet (k := 2) (s4RexOrderList w₁)) {X})
private lemma up_s4_of_fin {ω₁ ω₂ : S4LongestRex} {X : Finset (Fin 4)}
    (h : finUpwardS4 ω₁.1 ω₂.1 X = true) : UpwardFlip (s4RexClass ω₁) X (s4RexClass ω₂) := by
  obtain ⟨hfl, hnot, hins⟩ := of_decide_eq_true h
  have hfl' : X ∈ flippablePackets ((admTwoEquivReducedWordLongest 4).symm ω₁) := by
    rwa [flippablePackets_eq_finFlippable, admTwoSymm_s4_toList]
  have hXQ : X ∈ flippablePacketsQ (s4RexClass ω₁) := mem_flippablePacketsQ.mpr ⟨_, rfl, hfl'⟩
  have hi1 := invSetQ_s4RexClass_eq ω₁; have hi2 := invSetQ_s4RexClass_eq ω₂
  exact (upwardFlip_iff (by decide : 1 ≤ 2)).mpr ⟨hXQ, hi1 ▸ hnot, invSetQ_injective (by decide)
    (hi2.trans (hins.trans (hi1 ▸ (invSetQ_packetFlipQ (by decide) _ hXQ).symm)))⟩
/-- Figure `DGH:fig:B42` (`MSthm.tex:317-349`): `B(4, 2)` nodes, partition, and labeled edges. -/
theorem ex_b42_graph_structure :
    let V4 : Finset (Fin 4) := Finset.univ; let c := s4RexClass
    let u (a : S4LongestRex) (X : Finset (Fin 4)) (b : S4LongestRex) := UpwardFlip (c a) X (c b)
    (b42NodeList.length = 8 ∧ b42NodeList.Nodup ∧ ∀ r : HigherBruhatOrder V4 2, r ∈ b42NodeList) ∧
    (c rex_stsuts = rMin V4 2 ∧ c rex_stusts = c rex_stsuts ∧ c rex_tustus = c rex_tustsu ∧
      c rex_tsutsu = c rex_tustsu ∧ c rex_tsutus = c rex_tustsu ∧ c rex_ustsut = c rex_sutust ∧
      c rex_ustust = c rex_sutust ∧ c rex_sutsut = c rex_sutust ∧ c rex_utustu = c rex_utsutu ∧
      c rex_utsutu = rMax V4 2) ∧
    (u rex_stsuts {1, 2, 3} rex_tstuts ∧ u rex_stsuts {0, 1, 2} rex_stutst ∧
      u rex_tstuts {0, 2, 3} rex_tustsu ∧ u rex_stutst {0, 1, 3} rex_sutust ∧
      u rex_tustsu {0, 1, 3} rex_tutstu ∧ u rex_sutust {0, 2, 3} rex_utstut ∧
      u rex_tutstu {0, 1, 2} rex_utsutu ∧ u rex_utstut {1, 2, 3} rex_utsutu) := by
  intro V4 c u
  rcases s4_rex_words with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  obtain ⟨hmin, he0', he2L1, he2L2, he2L3, he2R1, he2R2, he2R3, he4', hmax⟩ :
      c rex_stsuts = rMin V4 2 ∧ c rex_stusts = c rex_stsuts ∧ c rex_tustus = c rex_tustsu ∧
      c rex_tsutsu = c rex_tustsu ∧ c rex_tsutus = c rex_tustsu ∧ c rex_ustsut = c rex_sutust ∧
      c rex_ustust = c rex_sutust ∧ c rex_sutsut = c rex_sutust ∧ c rex_utustu = c rex_utsutu ∧
      c rex_utsutu = rMax V4 2 := by
    dsimp only [V4, c]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      apply invSetQ_injective (by decide : 1 ≤ 2) <;>
      simp only [invSetQ_s4RexClass_eq, invSetQ_rMin, invSetQ_rMax _ (by decide : 1 ≤ 2),
        h1, h2, h5, h6, h7, h8, h9, h10, h11, h12, h15, h16] <;> decide
  dsimp only [V4, c, u] at *
  have hnd : b42NodeList.Nodup := List.Nodup.of_map invSetQ <| by
    rw [b42NodeList_def]
    simp only [List.map_cons, List.map_nil, invSetQ_s4RexClass_eq, h1, h3, h4, h6, h11, h13, h14,
      h16]; decide
  have hall : ∀ r : HigherBruhatOrder (Finset.univ : Finset (Fin 4)) 2, r ∈ b42NodeList := by
    intro r; induction r using Quotient.inductionOn with | h ρ =>
    rw [show (Quotient.mk (higherBruhatOrderSetoid _ 2) ρ : HigherBruhatOrder _ 2) =
      s4RexClass (admTwoEquivReducedWordLongest 4 ρ) by
        rw [s4RexClass_def, (admTwoEquivReducedWordLongest 4).symm_apply_apply], b42NodeList_def]
    have hm := s4LongestRexList_complete.2.2 (admTwoEquivReducedWordLongest 4 ρ)
    rw [s4LongestRexList_def] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      simp [h, he0', he2L1, he2L2, he2L3, he2R1, he2R2, he2R3, he4']
  refine ⟨⟨by rfl, hnd, hall⟩, ⟨hmin, he0', he2L1, he2L2, he2L3, he2R1, he2R2, he2R3, he4', hmax⟩,
    ?_, he0' ▸ (?_ : UpwardFlip (s4RexClass rex_stusts) _ _), ?_, ?_, ?_,
    he2R1 ▸ (?_ : UpwardFlip (s4RexClass rex_ustsut) _ _), ?_, ?_⟩
  all_goals apply up_s4_of_fin; simp only [h1, h2, h3, h4, h6, h11, h12, h13, h14, h16]; decide

/-! ### Part 3: Packet Flips, Commuting Square, `N(r)`, Prefixes & Realizability -/

private lemma s4_packetFlip_eq {ω₁ ω₂ : S4LongestRex} {X : Finset (Fin 4)}
    (hX : X ∈ flippablePackets ((admTwoEquivReducedWordLongest 4).symm ω₁))
    (pre mid suf : List (Finset (Fin 4))) (hsp₁ : s4RexOrderList ω₁.1 = pre ++ mid ++ suf)
    (hsp₂ : s4RexOrderList ω₂.1 = pre ++ mid.reverse ++ suf) (hmid : mid.toFinset = packet X 2) :
    packetFlip ((admTwoEquivReducedWordLongest 4).symm ω₁) hX =
      (admTwoEquivReducedWordLongest 4).symm ω₂ :=
  AdmOrder.ext <| FinsetOrder.ext <|
    (packetFlip_toList_of_block _ hX ((admTwoSymm_s4_toList ω₁).trans hsp₁) hmid).trans
      ((admTwoSymm_s4_toList ω₂).trans hsp₂).symm
/-- Example `DGH:ex:S4Flip` (`MSthm.tex:370-376`): flipping `{0, 2, 3}` in `ρ_tstuts`. -/
theorem ex_s4_packet_flip :
    let ρ := (admTwoEquivReducedWordLongest 4).symm rex_tstuts
    let ρ' := (admTwoEquivReducedWordLongest 4).symm rex_tsutus
    ∃ hX : ({0, 2, 3} : Finset (Fin 4)) ∈ flippablePackets ρ,
      packetFlip ρ hX = ρ' ∧
      CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A 3) 3 rex_tstuts.1 rex_tsutus.1 := by
  intro ρ ρ'; rcases s4_rex_words with ⟨_, _, h3, _, h5, _⟩
  have hX : ({0, 2, 3} : Finset (Fin 4)) ∈ flippablePackets ρ := by
    rw [flippablePackets_eq_finFlippable, admTwoSymm_s4_toList, h3]; decide
  have hflip : packetFlip ρ hX = ρ' := s4_packetFlip_eq hX
    [{0, 1}] [{0, 2}, {0, 3}, {2, 3}] [{1, 3}, {1, 2}] (by rw [h3]; decide) (by rw [h5]; decide)
    (by rw [packet_def]; decide)
  have hbr := isBraidMoveOfLen_three_of_packetFlip hX
  rw [hflip, (admTwoEquivReducedWordLongest 4).apply_symm_apply,
    (admTwoEquivReducedWordLongest 4).apply_symm_apply] at hbr
  exact ⟨hX, hflip, hbr⟩

private lemma exists_commute_across_block {α : Type*} [LinearOrder α] {V : Finset α} {m : ℕ}
    {y : Finset α} (L : List (Finset α)) :
    ∀ (σ : AdmOrder V m) (pre suf : List (Finset α)),
      σ.toFinsetOrder.toList = pre ++ (y :: L) ++ suf → (∀ z ∈ L, ¬ SharePacket y z m) →
      ∃ (σ' : AdmOrder V m) (seq : ElemEquivSeq σ σ'),
        seq.toWord.length = L.length ∧ σ'.toFinsetOrder.toList = pre ++ L ++ (y :: suf) := by
  induction L with
  | nil => intro σ pre suf hsplit _; exact ⟨σ, .nil σ, by simp, by simpa using hsplit⟩
  | cons z L' ih =>
    intro σ pre suf hsplit hns
    have hsp1 : σ.toFinsetOrder.toList = pre ++ [y, z] ++ (L' ++ suf) := by
      simpa [List.append_assoc] using hsplit
    have hz := hns z List.mem_cons_self; let σ₁ := σ.swapAdj hsp1 hz
    have step : ElemEquivOne σ σ₁ := ⟨pre, L' ++ suf, y, z, hsp1, rfl, hz⟩
    have hsp2 : σ₁.toFinsetOrder.toList = (pre ++ [z]) ++ (y :: L') ++ suf := by
      change pre ++ [z, y] ++ (L' ++ suf) = _; simp [List.append_assoc]
    obtain ⟨σ', seq', hlen', hL'⟩ := ih σ₁ (pre ++ [z]) suf hsp2
      fun w hw ↦ hns w (List.mem_cons_of_mem z hw)
    exact ⟨σ', .cons step seq', by simp [ElemEquivSeq.toWord_cons, hlen'],
      by simpa [List.append_assoc] using hL'⟩
/-- Example `DGH:ex:FlipREx` (`MSthm.tex:394-400`): commuting across `packet X m` and flipping. -/
theorem flip_commuting_square {α : Type*} [LinearOrder α] {V : Finset α} {m : ℕ}
    (ρ : AdmOrder V m) {X y : Finset α} (hX : X ∈ flippablePackets ρ)
    {pre mid suf : List (Finset α)} (hsplit : ρ.toFinsetOrder.toList = pre ++ (y :: mid) ++ suf)
    (hmid : mid.toFinset = packet X m) (hns : ∀ z ∈ packet X m, ¬ SharePacket y z m) :
    ∃ (ρ' : AdmOrder V m) (hX' : X ∈ flippablePackets ρ') (topSeq : ElemEquivSeq ρ ρ')
      (botSeq : ElemEquivSeq (packetFlip ρ hX) (packetFlip ρ' hX')),
      topSeq.toWord.length = mid.length ∧ botSeq.toWord.length = mid.length ∧
      ρ'.toFinsetOrder.toList = pre ++ mid ++ (y :: suf) ∧
      (packetFlip ρ hX).toFinsetOrder.toList = pre ++ (y :: mid.reverse) ++ suf ∧
      (packetFlip ρ' hX').toFinsetOrder.toList = pre ++ mid.reverse ++ (y :: suf) ∧
      ElemEquiv ρ ρ' ∧ ElemEquiv (packetFlip ρ hX) (packetFlip ρ' hX') := by
  have hns_mid : ∀ z ∈ mid, ¬ SharePacket y z m :=
    fun z hz ↦ hns z (hmid ▸ List.mem_toFinset.mpr hz)
  obtain ⟨ρ', topSeq, htop_len, hρ'_list⟩ :=
    exists_commute_across_block mid ρ pre suf hsplit hns_mid
  have hX' := mem_flippablePackets_of_block ρ' (mem_flippablePackets.mp hX).1 hρ'_list hmid
  have hflip_left : (packetFlip ρ hX).toFinsetOrder.toList = pre ++ (y :: mid.reverse) ++ suf := by
    simpa [List.append_assoc] using packetFlip_toList_of_block ρ hX
      (pre := pre ++ [y]) (by simpa [List.append_assoc] using hsplit) hmid
  have hflip_right := packetFlip_toList_of_block ρ' hX' hρ'_list hmid
  obtain ⟨τ_bot, botSeq₀, hbot_len, hbot_list⟩ := exists_commute_across_block mid.reverse
    (packetFlip ρ hX) pre suf hflip_left (fun z hz ↦ hns_mid z (List.mem_reverse.mp hz))
  obtain rfl : τ_bot = packetFlip ρ' hX' :=
    AdmOrder.ext (FinsetOrder.ext (hbot_list.trans hflip_right.symm))
  exact ⟨ρ', hX', topSeq, botSeq₀, htop_len, by simpa using hbot_len, hρ'_list, hflip_left,
    hflip_right, topSeq.elemEquiv, botSeq₀.elemEquiv⟩
/-- Joint non-vacuity witness for `flip_commuting_square` on `V = Fin 5`, `m = 2`. -/
theorem flip_commuting_square_nonvacuous :
    let V5 : Finset (Fin 5) := Finset.univ
    ∃ (ρ : AdmOrder V5 2) (X y : Finset (Fin 5)) (_ : X ∈ flippablePackets ρ)
      (pre mid suf : List (Finset (Fin 5))),
      mid.length = 3 ∧ ρ.toFinsetOrder.toList = pre ++ (y :: mid) ++ suf ∧
      mid.toFinset = packet X 2 ∧ ∀ z ∈ packet X 2, ¬ SharePacket y z 2 := by
  intro V5
  let ρ : AdmOrder V5 2 := mkAdmOrderFin
    [{3, 4}, {0, 1}, {0, 2}, {1, 2}, {0, 4}, {0, 3}, {1, 4}, {1, 3}, {2, 4}, {2, 3}]
    (by decide) (by decide) (by decide)
  have hmid : ([{0, 1}, {0, 2}, {1, 2}] : List (Finset (Fin 5))).toFinset =
      packet ({0, 1, 2} : Finset (Fin 5)) 2 := by rw [packet_def]; decide
  exact ⟨ρ, {0, 1, 2}, {3, 4}, mem_flippablePackets_of_block ρ (by decide)
    (show ρ.toFinsetOrder.toList = [{3, 4}] ++ [{0, 1}, {0, 2}, {1, 2}] ++
      [{0, 4}, {0, 3}, {1, 4}, {1, 3}, {2, 4}, {2, 3}] from rfl) hmid,
    [], [{0, 1}, {0, 2}, {1, 2}], [{0, 4}, {0, 3}, {1, 4}, {1, 3}, {2, 4}, {2, 3}],
    rfl, rfl, hmid, fun z hz ↦ not_sharePacket_of_card_inter_lt (by decide) (mem_packet.mp hz).2
      (by rw [packet_def] at hz; revert z hz; decide)⟩
/-- Example `DGH:ex:N(r)` (`MSthm.tex:420-441`): `flippablePacketsQ` and flips of `[ρ_tustsu]`. -/
theorem ex_flippablePackets_b42_2L :
    let e := (admTwoEquivReducedWordLongest 4).symm; let r := s4RexClass rex_tustsu
    let ρ₁ := e rex_tustsu; let ρ₂ := e rex_tsutsu; let ρ₃ := e rex_tustus; let ρ₄ := e rex_tsutus
    (∀ ρ : AdmOrder (Finset.univ : Finset (Fin 4)) 2,
      (Quotient.mk (higherBruhatOrderSetoid _ 2) ρ : HigherBruhatOrder _ 2) = r ↔
        ρ ∈ [ρ₁, ρ₂, ρ₃, ρ₄]) ∧
    ρ₂.toFinsetOrder.toList = [{2, 3}, {0, 1}, {0, 3}, {0, 2}, {1, 3}, {1, 2}] ∧
    flippablePackets ρ₁ = {{0, 1, 3}} ∧ flippablePackets ρ₂ = ∅ ∧
    flippablePackets ρ₃ = ∅ ∧ flippablePackets ρ₄ = {{0, 2, 3}} ∧
    flippablePacketsQ r = {{0, 2, 3}, {0, 1, 3}} ∧ invSetQ r = {{1, 2, 3}, {0, 2, 3}} ∧
    (∃ (h1 : ({0, 1, 3} : Finset (Fin 4)) ∈ flippablePackets ρ₁)
       (h1Q : ({0, 1, 3} : Finset (Fin 4)) ∈ flippablePacketsQ r), packetFlip ρ₁ h1 = e rex_tutstu ∧
       invSetQ (packetFlipQ (by decide : 1 ≤ 2) r h1Q) = {{1, 2, 3}, {0, 2, 3}, {0, 1, 3}}) ∧
    (∃ (h2 : ({0, 2, 3} : Finset (Fin 4)) ∈ flippablePackets ρ₄)
       (h2Q : ({0, 2, 3} : Finset (Fin 4)) ∈ flippablePacketsQ r), packetFlip ρ₄ h2 = e rex_tstuts ∧
       invSetQ (packetFlipQ (by decide : 1 ≤ 2) r h2Q) = {{1, 2, 3}}) := by
  intro e r ρ₁ ρ₂ ρ₃ ρ₄
  rcases s4_rex_words with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  have hi2L : invSetQ r = {{0, 2, 3}, {1, 2, 3}} := by rw [invSetQ_s4RexClass_eq, h11]; decide
  have hmem_iff : ∀ ρ : AdmOrder (Finset.univ : Finset (Fin 4)) 2,
      (Quotient.mk (higherBruhatOrderSetoid _ 2) ρ : HigherBruhatOrder _ 2) = r ↔
        ρ ∈ [ρ₁, ρ₂, ρ₃, ρ₄] := fun ρ ↦ by
    refine ⟨fun hqr ↦ ?_, fun hm ↦ invSetQ_injective (by decide : 1 ≤ 2) ?_⟩
    · obtain ⟨ω, rfl⟩ : ∃ ω, e ω = ρ :=
        ⟨admTwoEquivReducedWordLongest 4 ρ, (admTwoEquivReducedWordLongest 4).symm_apply_apply ρ⟩
      have hω_inv : invSetQ (s4RexClass ω) = {{0, 2, 3}, {1, 2, 3}} := by
        rw [s4RexClass_def, hqr, hi2L]
      have hm := s4LongestRexList_complete.2.2 ω
      rw [s4LongestRexList_def] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (simp [ρ₁, ρ₂, ρ₃, ρ₄]; done)
        | (simp only [invSetQ_s4RexClass_eq, h1, h2, h3, h4, h6, h9, h10, h12, h13, h14, h15, h16]
             at hω_inv; exact absurd hω_inv (by decide))
    · rw [invSetQ_mk, hi2L]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;>
        (rw [← invSetQ_mk, ← s4RexClass_def, invSetQ_s4RexClass_eq]
         simp only [h5, h7, h8, h11]; decide)
  obtain ⟨hfl1, hfl2, hfl3, hfl4⟩ : flippablePackets ρ₁ = {{0, 1, 3}} ∧ flippablePackets ρ₂ = ∅ ∧
      flippablePackets ρ₃ = ∅ ∧ flippablePackets ρ₄ = {{0, 2, 3}} := by
    simp only [ρ₁, ρ₂, ρ₃, ρ₄, e, flippablePackets_eq_finFlippable, admTwoSymm_s4_toList,
      h5, h7, h8, h11]; exact ⟨by decide, by decide, by decide, by decide⟩
  have hflQ : flippablePacketsQ r = {{0, 2, 3}, {0, 1, 3}} := by
    ext X; rw [mem_flippablePacketsQ]; simp only [hmem_iff, List.mem_cons, List.not_mem_nil]
    refine ⟨fun ⟨_, hρ, hX⟩ ↦ by rcases hρ with rfl | rfl | rfl | rfl | h <;> simp_all, fun hX ↦ ?_⟩
    exact (Finset.mem_insert.mp hX).elim (fun h ↦ ⟨ρ₄, by simp, by simp [h, hfl4]⟩)
      fun h ↦ ⟨ρ₁, by simp, by simp [Finset.mem_singleton.mp h, hfl1]⟩
  exact ⟨hmem_iff, by rw [admTwoSymm_s4_toList, h8]; decide, hfl1, hfl2, hfl3, hfl4,
    hflQ, by rw [hi2L]; decide,
    ⟨by simp [hfl1], by simp [hflQ], s4_packetFlip_eq _ [{2, 3}] [{0, 1}, {0, 3}, {1, 3}]
      [{0, 2}, {1, 2}] (by rw [h11]; decide) (by rw [h13]; decide) (by rw [packet_def]; decide),
      by rw [invSetQ_packetFlipQ (by decide) r _, hi2L]; decide⟩,
    ⟨by simp [hfl4], by simp [hflQ], s4_packetFlip_eq _ [{0, 1}] [{2, 3}, {0, 3}, {0, 2}]
      [{1, 3}, {1, 2}] (by rw [h5]; decide) (by rw [h3]; decide) (by rw [packet_def]; decide),
      by rw [invSetQ_packetFlipQ (by decide) r _, hi2L]; decide⟩⟩
/-- Example `DGH:ex:PreSuf` (`MSthm.tex:520-521`): proper prefix/suffix of `packet {0,1,2} 2`. -/
theorem ex_proper_prefix_suffix_finThree :
    let V3 : Finset (Fin 3) := Finset.univ
    ({0, 1, 2} : Finset (Fin 3)) ∈ prefixPackets V3 2 {{0, 1}, {0, 2}} ∧
    ({0, 1, 2} : Finset (Fin 3)) ∈ suffixPackets V3 2 {{0, 2}, {1, 2}} := by
  intro V3; rw [mem_prefixPackets, mem_suffixPackets]
  exact ⟨⟨by decide, ⟨{0, 1}, by rw [packet_def]; decide⟩, ⟨{1, 2}, by rw [packet_def]; decide⟩,
      isLexPrefix_of_fin (by rw [packet_def]; decide)⟩,
    ⟨by decide, ⟨{1, 2}, by rw [packet_def]; decide⟩, ⟨{0, 1}, by rw [packet_def]; decide⟩,
      isLexSuffix_of_fin (by rw [packet_def]; decide)⟩⟩
/-- Example `DGH:ex:InvReal` (`MSthm.tex:587-588`): `invSetQ r` on `B(4, 2)` is prefix or suffix. -/
theorem ex_s4_invSet_realizable_prefix_or_suffix :
    let V4 : Finset (Fin 4) := Finset.univ; let P := packet ({0, 1, 2, 3} : Finset (Fin 4)) 3
    let c := s4RexClass
    (IsLexSuffix P (invSetQ (c rex_tstuts)) ∧ IsLexSuffix P (invSetQ (c rex_tustsu)) ∧
      IsLexSuffix P (invSetQ (c rex_tutstu))) ∧
    (IsLexPrefix P (invSetQ (c rex_stutst)) ∧ IsLexPrefix P (invSetQ (c rex_sutust)) ∧
      IsLexPrefix P (invSetQ (c rex_utstut))) ∧
    ∀ r : HigherBruhatOrder V4 2,
      IsRealizable V4 3 (invSetQ r) ∧ (IsLexPrefix P (invSetQ r) ∨ IsLexSuffix P (invSetQ r)) := by
  intro V4 P c
  rcases s4_rex_words with ⟨h1, _, h3, h4, _, h6, _, _, _, _, h11, _, h13, h14, _, h16⟩
  have hs : IsLexSuffix P (invSetQ (c rex_tstuts)) ∧ IsLexSuffix P (invSetQ (c rex_tustsu)) ∧
      IsLexSuffix P (invSetQ (c rex_tutstu)) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [c, invSetQ_s4RexClass_eq, h3, h11, h13]
       apply isLexSuffix_of_fin; dsimp [P]; rw [packet_def]; decide)
  have hp : IsLexPrefix P (invSetQ (c rex_stutst)) ∧ IsLexPrefix P (invSetQ (c rex_sutust)) ∧
      IsLexPrefix P (invSetQ (c rex_utstut)) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [c, invSetQ_s4RexClass_eq, h4, h6, h14]
       apply isLexPrefix_of_fin; dsimp [P]; rw [packet_def]; decide)
  have hp0 : IsLexPrefix P (invSetQ (s4RexClass rex_stsuts)) := by
    rw [show invSetQ (s4RexClass rex_stsuts) = ∅ by rw [invSetQ_s4RexClass_eq, h1]; decide]
    exact isLexPrefix_empty P
  have hp4 : IsLexPrefix P (invSetQ (s4RexClass rex_utsutu)) := by
    rw [show invSetQ (s4RexClass rex_utsutu) = P by
      rw [invSetQ_s4RexClass_eq, h16]; dsimp [P]; rw [packet_def]; decide]
    exact isLexPrefix_univ P
  refine ⟨hs, hp, fun r ↦ ⟨invSetQ_isRealizable (by decide) r, ?_⟩⟩
  have hm := ex_b42_graph_structure.1.2.2 r
  rw [b42NodeList_def] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Or.inl hp0, Or.inr hs.1, Or.inl hp.1, Or.inr hs.2.1, Or.inl hp.2.1, Or.inr hs.2.2,
    Or.inl hp.2.2, Or.inl hp4]

/-! ### Part 4: Section 2 Compiling Errata Counterexamples -/

/-- Counterexample to `w(x) < w(y)` in Remark `DGH:rmk:InvAgree` (`MSthm.tex:122`). -/
theorem invAgree_display_counterexample :
    let w : Equiv.Perm (Fin 2) := 1
    (0 : Fin 2) < 1 ∧ w 0 < w 1 ∧
      ({0, 1} : Finset (Fin 2)) ∉ invSet (permToAdmOne 2 w) ∧ invSet (permToAdmOne 2 w) = ∅ := by
  intro w; have he : invSet (permToAdmOne 2 w) = ∅ := by rw [permToAdmOne_one, invSet_lex]
  exact ⟨by decide, by decide, by rw [he]; simp, he⟩
/-- Counterexample to swapped branch guards in Equation `DGH:eqn:flipinv` (`MSthm.tex:381-384`). -/
theorem flipinv_display_guard_counterexample :
    let V3 : Finset (Fin 3) := Finset.univ; let X : Finset (Fin 3) := {0, 1, 2}
    let ρ₀ : AdmOrder V3 2 := AdmOrder.lex V3 2; let ρ₁ : AdmOrder V3 2 := AdmOrder.anti V3 2
    (∃ hX₀ : X ∈ flippablePackets ρ₀,
      X ∉ invSet ρ₀ ∧ invSet (packetFlip ρ₀ hX₀) ≠ invSet ρ₀ \ {X}) ∧
    (∃ hX₁ : X ∈ flippablePackets ρ₁,
      X ∈ invSet ρ₁ ∧ invSet (packetFlip ρ₁ hX₁) ≠ invSet ρ₁ ∪ {X}) := by
  intro V3 X ρ₀ ρ₁; have hPeq : packet X 2 = V3.powersetCard 2 := by rw [packet_def]; decide
  have hfl : ∀ τ : AdmOrder V3 2, X ∈ flippablePackets τ := fun τ ↦
    mem_flippablePackets.mpr ⟨by decide, fun _ _ _ _ _ hab _ ↦ hPeq ▸ hab.mem_right⟩
  have hi₀ : invSet ρ₀ = ∅ := invSet_lex V3 2
  have hi₁ : invSet ρ₁ = {X} := by rw [invSet_anti V3 (by decide : 1 ≤ 2)]; decide
  exact ⟨⟨hfl ρ₀, by simp [hi₀], by rw [invSet_packetFlip (by decide) ρ₀ _, hi₀]; decide⟩,
    ⟨hfl ρ₁, by simp [hi₁], by rw [invSet_packetFlip (by decide) ρ₁ _, hi₁]; decide⟩⟩
/-- Counterexample to `(J^c)_s = J_s` in Remark `DGH:rmk:comp` (`MSthm.tex:550`). -/
theorem compl_packets_typo_counterexample :
    let V3 : Finset (Fin 3) := Finset.univ; let J : Finset (Finset (Fin 3)) := {{0, 1}}
    J ⊆ V3.powersetCard 2 ∧ IsRealizable V3 2 J ∧
      suffixPackets V3 2 (V3.powersetCard 2 \ J) ≠ suffixPackets V3 2 J := by
  intro V3 J
  have hXpre : ({0, 1, 2} : Finset (Fin 3)) ∈ prefixPackets V3 2 J :=
    mem_prefixPackets.mpr ⟨by decide, ⟨{0, 1}, by rw [packet_def]; decide⟩,
      ⟨{0, 2}, by rw [packet_def]; decide⟩, isLexPrefix_of_fin (by rw [packet_def]; decide)⟩
  have hreal : IsRealizable V3 2 J := isRealizable_iff_packet_partition.mpr fun X hX ↦ by
    obtain rfl : X = {0, 1, 2} := by revert X hX; decide
    simp [hXpre]
  exact ⟨by decide, hreal, fun heq ↦ Finset.disjoint_left.mp (disjoint_prefix_suffix V3 2 J)
    hXpre ((suffixPackets_sdiff.symm.trans heq) ▸ hXpre)⟩
/-- Counterexample to `A_∅ = A_∅ ∩ B_∅` in Lemma `DGH:lem:ABpart` (`MSthm.tex:565`). -/
theorem abpart_emptyPackets_left_counterexample :
    let V3 : Finset (Fin 3) := Finset.univ
    let A : Finset (Finset (Fin 3)) := ∅; let B : Finset (Finset (Fin 3)) := V3.powersetCard 2
    A ⊆ V3.powersetCard 2 ∧ B ⊆ V3.powersetCard 2 ∧
      IsRealizable V3 2 A ∧ IsRealizable V3 2 B ∧ A ⊂ B ∧
      emptyPackets V3 2 A ≠ emptyPackets V3 2 A ∩ emptyPackets V3 2 B := by
  intro V3 A B
  have hXA : ({0, 1, 2} : Finset (Fin 3)) ∈ emptyPackets V3 2 A :=
    mem_emptyPackets.mpr ⟨by decide, Finset.disjoint_empty_right _⟩
  have hXB : ({0, 1, 2} : Finset (Fin 3)) ∉ emptyPackets V3 2 B := fun h ↦
    Finset.disjoint_left.mp (mem_emptyPackets.mp h).2
      (by rw [packet_def]; decide : ({0, 1} : Finset (Fin 3)) ∈ packet {0, 1, 2} 2) (by decide)
  exact ⟨Finset.empty_subset _, Finset.Subset.rfl, empty_isRealizable V3 2,
    powersetCard_isRealizable V3 2, ⟨Finset.empty_subset _, by decide⟩,
    fun heq ↦ hXB (Finset.mem_inter.mp (heq ▸ hXA)).2⟩

end Papers.arxiv_2105_15181
