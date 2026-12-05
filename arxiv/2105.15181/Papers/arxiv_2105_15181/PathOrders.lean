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
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Fin.Basic

/-!
# Paths in Higher Bruhat Orders (`arXiv:2105.15181v1`)

Formalization of saturated path orders in higher Bruhat orders from Daniel Hothem,
*Extending Higher Bruhat Orders to non-longest words in $S_n$* (`arXiv:2105.15181v1`, §3):

* `PathToSet`, `PathFromSet`, `PathToSet.toFinsetOrder`, `pathToSetFullEquivMaxChain`
* `pathInvSet`, `pathFromInvSet`, `PathFromSet.transpose`, `PathToSet.concat`
* `take_card_eq_of_isPrefixOf`, `isPrefixOf_take`, `finsetOrder_lt_of_take`,
  `finsetOrder_lt_append_rev`, `exists_lexLt_in_packet`
* `maxChainAdmOrder`, `admOrderPrefixToPath`, `admOrderSuffixToPathFromSet`,
  `pathToSet_admissible_parts`, `invSet_concat`, `pathInvSet_eq_invSet_of_full`
* Worked `B(4, 2)` path example (`example_path_B42`)

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_15181

open HigherBruhat

section PrefixHelpers

/-- If `J ⊆ S` is a prefix of `fo : FinsetOrder S`, then `J` equals the first `J.card`
elements of `fo.toList`. -/
theorem take_card_eq_of_isPrefixOf {β : Type*} [DecidableEq β] {S : Finset β}
    (fo : FinsetOrder S) {J : Finset β} (hJsub : J ⊆ S) (hpref : fo.IsPrefixOf J) :
    J = (fo.toList.take J.card).toFinset ∧ J.card ≤ fo.toList.length := by
  have hk_le : J.card ≤ fo.toList.length := fo.length_toList ▸ Finset.card_le_card hJsub
  refine ⟨(Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm, hk_le⟩
  · by_contra hxJ; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
    rw [List.length_take] at hi; rw [List.getElem_take] at hxJ
    have hJ_sub : J ⊆ (fo.toList.take i).toFinset := fun y hy ↦ by
      obtain ⟨j, _, rfl⟩ := List.mem_iff_getElem.mp ((fo.mem_toList_iff y).mpr (hJsub hy))
      obtain ⟨_, _, _, _, _, heqa, heqb⟩ := hpref hy ((fo.mem_toList_iff _).mp
        (List.getElem_mem (lt_of_lt_of_le hi (Nat.min_le_right _ _)))) hxJ
      have := fo.nodup.getElem_inj_iff.mp heqa; have := fo.nodup.getElem_inj_iff.mp heqb
      exact List.mem_toFinset.mpr (List.mem_iff_getElem.mpr
        ⟨j, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩)
    have := Finset.card_le_card hJ_sub
    have := (List.toFinset_card_of_nodup (fo.nodup.sublist (List.take_sublist i _))).le
    have := List.length_take (l := fo.toList) (i := i); omega
  · rw [List.toFinset_card_of_nodup (fo.nodup.sublist (List.take_sublist J.card _)),
      List.length_take, min_eq_left hk_le]

/-- Every initial segment `(fo.toList.take j).toFinset` forms a prefix of `fo`. -/
theorem isPrefixOf_take {β : Type*} [DecidableEq β] {S : Finset β} (fo : FinsetOrder S)
    (j : ℕ) : fo.IsPrefixOf (fo.toList.take j).toFinset := fun a b ha hbS hbn ↦ by
  obtain ⟨ia, hia, haeq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
  rw [List.length_take] at hia
  obtain ⟨ib, hib, hbeq⟩ := List.mem_iff_getElem.mp ((fo.mem_toList_iff b).mpr hbS)
  have hlt : ia < ib := by
    by_contra hle; rw [not_lt] at hle
    exact hbn (List.mem_toFinset.mpr (List.mem_iff_getElem.mpr
      ⟨ib, by rw [List.length_take]; omega, by simpa [List.getElem_take] using hbeq⟩))
  exact ⟨ia, ib, lt_of_lt_of_le hia (Nat.min_le_right _ _), hib, hlt,
    by simpa [List.getElem_take] using haeq, hbeq⟩

/-- Strict order agreement when `f1.toList` is the prefix `f2.toList.take T.card`. -/
theorem finsetOrder_lt_of_take {β : Type*} {S T : Finset β} (f1 : FinsetOrder T)
    (f2 : FinsetOrder S) (h : f1.toList = f2.toList.take T.card)
    (hle : T.card ≤ f2.toList.length) {a b : β} :
    f1.lt a b ↔ a ∈ T ∧ b ∈ T ∧ f2.lt a b := by
  have fwd : ∀ {u v}, f1.lt u v → u ∈ T ∧ v ∈ T ∧ f2.lt u v := by
    rintro u v ⟨i, j, hi, hj, hij, rfl, rfl⟩
    have hmin : min T.card f2.toList.length = T.card := min_eq_left hle
    exact ⟨(f1.mem_toList_iff _).mp (List.getElem_mem hi),
      (f1.mem_toList_iff _).mp (List.getElem_mem hj),
      ⟨i, j, by rw [h, List.length_take, hmin] at hi; omega,
        by rw [h, List.length_take, hmin] at hj; omega, hij, by simp [h], by simp [h]⟩⟩
  refine ⟨fwd, fun ⟨ha, hb, hab⟩ ↦ ?_⟩
  rcases f1.lt_trichotomous ha hb with hlt | rfl | hgt
  · exact hlt
  · exact absurd hab (f2.lt_irrefl a)
  · exact absurd (fwd hgt).2.2 (f2.lt_asymm hab)

/-- Strict order agreement on `S₁ \ S₂` when `f.toList = f₁.toList ++ f₂.toList.reverse`. -/
theorem finsetOrder_lt_append_rev {β : Type*} [DecidableEq β] {S₁ S₂ : Finset β}
    (f : FinsetOrder S₁) (f₁ : FinsetOrder S₂) (f₂ : FinsetOrder (S₁ \ S₂))
    (hlist : f.toList = f₁.toList ++ f₂.toList.reverse) {a b : β} (ha : a ∉ S₂)
    (hb : b ∉ S₂) : f.lt a b ↔ f₂.lt b a := by
  rw [← FinsetOrder.lt_rev_iff (ρ := f₂)]
  have hf_lt : ∀ {u v : β}, f₂.rev.lt u v → f.lt u v := by
    rintro u v ⟨i, j, hi, hj, hij, hae, hbe⟩
    change i < f₂.toList.reverse.length at hi; change j < f₂.toList.reverse.length at hj
    refine ⟨f₁.toList.length + i, f₁.toList.length + j,
      by rw [hlist, List.length_append]; omega,
      by rw [hlist, List.length_append]; omega, by omega, ?_, ?_⟩ <;>
    · simp only [hlist, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      assumption
  refine ⟨fun hlt ↦ ?_, hf_lt⟩
  rcases f₂.rev.lt_trichotomous (Finset.mem_sdiff.mpr ⟨hlt.mem_left, ha⟩)
      (Finset.mem_sdiff.mpr ⟨hlt.mem_right, hb⟩) with h | rfl | h
  · exact h
  · exact absurd hlt (f.lt_irrefl a)
  · exact absurd (hf_lt h) (f.lt_asymm hlt)

private lemma step_eq_of_take_inv {β : Type*} [DecidableEq β] {n : ℕ} {step : Fin n → β}
    {inv : Fin (n + 1) → Finset β}
    (hstep : ∀ i : Fin n, step i ∉ inv i.castSucc ∧ inv i.succ = insert (step i) (inv i.castSucc))
    {L : List β} (hlen : n ≤ L.length)
    (htake : ∀ j (hj : j ≤ n), (L.take j).toFinset = inv ⟨j, Nat.lt_succ_of_le hj⟩)
    (i : Fin n) : step i = L[i.1]'(lt_of_lt_of_le i.2 hlen) := by
  have hiL : i.1 < L.length := lt_of_lt_of_le i.2 hlen
  have h1 : (L.take (i.1 + 1)).toFinset = insert (step i) (L.take i.1).toFinset := by
    rw [htake (i.1 + 1) i.2, htake i.1 (Nat.le_of_lt i.2)]; exact (hstep i).2
  have h2 : (L.take (i.1 + 1)).toFinset = insert L[i.1] (L.take i.1).toFinset := by
    rw [List.take_add_one, List.getElem?_eq_getElem hiL, Option.toList_some, List.toFinset_append,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    ext y; simp [Finset.mem_insert, or_comm]
  exact (Finset.mem_insert.mp ((h1.symm.trans h2) ▸ Finset.mem_insert_self _ _)).resolve_right
    (htake i.1 (Nat.le_of_lt i.2) ▸ (hstep i).1)

end PrefixHelpers

section PathsSection

variable {α : Type*} [LinearOrder α]

/-! ### Paths from `∅` to `J` and from `J` to `C(V, k + 1)` -/

/-- A saturated path from `rMin V k` to a class with inversion set `J` in
`HigherBruhatOrder V k`. -/
@[ext]
structure PathToSet (V : Finset α) (k : ℕ) [NeZero k] (J : Finset (Finset α)) where
  /-- Sequence of higher Bruhat classes along the path. -/
  chain : Fin (J.card + 1) → HigherBruhatOrder V k
  /-- The path starts at `rMin V k`. -/
  start_eq : chain 0 = rMin V k
  /-- The path ends at the class with inversion set `J`. -/
  end_inv : invSetQ (chain ⟨J.card, Nat.lt_succ_self _⟩) = J
  /-- Adjacent entries form covering steps. -/
  step_cov : ∀ i : Fin J.card, chain i.castSucc ⋖ chain i.succ

/-- A saturated path from a class with inversion set `J` to `rMax V k` in
`HigherBruhatOrder V k`. -/
@[ext]
structure PathFromSet (V : Finset α) (k : ℕ) [NeZero k] (J : Finset (Finset α)) where
  /-- Sequence of higher Bruhat classes along the upper path. -/
  chain : Fin ((V.powersetCard (k + 1) \ J).card + 1) → HigherBruhatOrder V k
  /-- The path starts at the class with inversion set `J`. -/
  start_inv : invSetQ (chain 0) = J
  /-- The path ends at `rMax V k`. -/
  end_eq : chain ⟨(V.powersetCard (k + 1) \ J).card, Nat.lt_succ_self _⟩ = rMax V k
  /-- Adjacent entries form covering steps. -/
  step_cov : ∀ i : Fin (V.powersetCard (k + 1) \ J).card, chain i.castSucc ⋖ chain i.succ

private lemma chain_take_invSetQ {V : Finset α} {k : ℕ} [NeZero k] {n : ℕ}
    {ch : Fin (n + 1) → HigherBruhatOrder V k} (h0 : ch 0 = rMin V k) (step : Fin n → Finset α)
    (hup : ∀ i : Fin n, UpwardFlip (ch i.castSucc) (step i) (ch i.succ))
    (j : ℕ) (hj : j ≤ n) : ((List.ofFn step).take j).Nodup ∧
      ((List.ofFn step).take j).toFinset = invSetQ (ch ⟨j, Nat.lt_succ_of_le hj⟩) := by
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  induction j with
  | zero => exact ⟨List.nodup_nil, by simp [show (⟨0, _⟩ : Fin (n + 1)) = 0 from rfl, h0]⟩
  | succ j ih =>
    obtain ⟨hnd, heq⟩ := ih (Nat.le_of_succ_le hj)
    have ht : (List.ofFn step).take (j + 1) = (List.ofFn step).take j ++ [step ⟨j, hj⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa), Option.toList_some,
        List.getElem_ofFn]
    obtain ⟨_, hnot, hins⟩ := upwardFlip_invSetQ hk (hup ⟨j, hj⟩)
    have hnt : step ⟨j, hj⟩ ∉ (List.ofFn step).take j :=
      fun hm ↦ hnot (heq ▸ List.mem_toFinset.mpr hm)
    refine ⟨ht ▸ List.nodup_append.mpr ⟨hnd, List.nodup_singleton _,
      fun _ hx _ hy e ↦ hnt (List.mem_singleton.mp hy ▸ e ▸ hx)⟩, ?_⟩
    rw [ht, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      heq, Finset.union_comm, ← Finset.insert_eq]; exact hins.symm

namespace PathToSet
section API
variable {V : Finset α} {k : ℕ} [NeZero k] {J : Finset (Finset α)}

theorem subset (γ : PathToSet V k J) : J ⊆ V.powersetCard (k + 1) :=
  γ.end_inv ▸ invSetQ_subset _

theorem isRealizable (γ : PathToSet V k J) : IsRealizable V (k + 1) J :=
  γ.end_inv ▸ invSetQ_isRealizable (Nat.pos_of_ne_zero (NeZero.ne k)) _

/-- The `(k + 1)`-set added to the inversion set at step `i` of `γ`. -/
noncomputable def stepElem (γ : PathToSet V k J) (i : Fin J.card) : Finset α :=
  (covBy_iff_upwardFlip.mp (γ.step_cov i)).choose

theorem stepElem_upwardFlip (γ : PathToSet V k J) (i : Fin J.card) :
    UpwardFlip (γ.chain i.castSucc) (γ.stepElem i) (γ.chain i.succ) :=
  (covBy_iff_upwardFlip.mp (γ.step_cov i)).choose_spec

theorem invSetQ_chain_succ (γ : PathToSet V k J) (i : Fin J.card) :
    invSetQ (γ.chain i.succ) = insert (γ.stepElem i) (invSetQ (γ.chain i.castSucc)) :=
  (upwardFlip_invSetQ (Nat.pos_of_ne_zero (NeZero.ne k)) (γ.stepElem_upwardFlip i)).2.2

theorem stepElem_notMem_chain (γ : PathToSet V k J) (i : Fin J.card) :
    γ.stepElem i ∉ invSetQ (γ.chain i.castSucc) :=
  (upwardFlip_invSetQ (Nat.pos_of_ne_zero (NeZero.ne k)) (γ.stepElem_upwardFlip i)).2.1

theorem stepElem_eq_iff (γ : PathToSet V k J) (i : Fin J.card) {X : Finset α} :
    γ.stepElem i = X ↔ UpwardFlip (γ.chain i.castSucc) X (γ.chain i.succ) := by
  refine ⟨fun h ↦ h ▸ γ.stepElem_upwardFlip i, fun h ↦ ?_⟩
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨_, hnot, h1⟩ := upwardFlip_invSetQ hk (γ.stepElem_upwardFlip i)
  obtain ⟨_, _, h2⟩ := upwardFlip_invSetQ hk h
  exact (Finset.mem_insert.mp ((h1.symm.trans h2) ▸
    Finset.mem_insert_self _ _)).resolve_right hnot

private lemma take_invSetQ (γ : PathToSet V k J) (j : ℕ) (hj : j ≤ J.card) :
    ((List.ofFn γ.stepElem).take j).Nodup ∧
      ((List.ofFn γ.stepElem).take j).toFinset = invSetQ (γ.chain ⟨j, Nat.lt_succ_of_le hj⟩) :=
  chain_take_invSetQ γ.start_eq γ.stepElem γ.stepElem_upwardFlip j hj

/-- The strict total order on `J` induced by the step-flipped elements along `γ`. -/
@[expose] noncomputable def toFinsetOrder (γ : PathToSet V k J) : FinsetOrder J where
  toList := List.ofFn γ.stepElem
  nodup := by
    have h := (γ.take_invSetQ J.card le_rfl).1; rwa [List.take_of_length_le (by simp)] at h
  mem_toList_iff x := by
    have h := (γ.take_invSetQ J.card le_rfl).2
    rw [List.take_of_length_le (by simp), γ.end_inv] at h
    exact List.mem_toFinset.symm.trans (by rw [h])

/-- Strict comparison on `J` induced by `γ`. -/
@[expose] noncomputable def lt (γ : PathToSet V k J) (a b : Finset α) : Prop :=
  γ.toFinsetOrder.lt a b

theorem lt_def (γ : PathToSet V k J) (a b : Finset α) :
    γ.lt a b ↔ γ.toFinsetOrder.lt a b := Iff.rfl

@[simp] theorem toFinsetOrder_toList (γ : PathToSet V k J) :
    γ.toFinsetOrder.toList = List.ofFn γ.stepElem := rfl

theorem toFinsetOrder_toList_getElem (γ : PathToSet V k J) (i : Fin J.card)
    (hi : i.1 < γ.toFinsetOrder.toList.length) :
    γ.toFinsetOrder.toList[i.1]'hi = γ.stepElem i := by simp

theorem take_toFinset_eq_invSetQ (γ : PathToSet V k J) {j : ℕ} (hj : j ≤ J.card) :
    (γ.toFinsetOrder.toList.take j).toFinset = invSetQ (γ.chain ⟨j, Nat.lt_succ_of_le hj⟩) :=
  (γ.take_invSetQ j hj).2

theorem take_isRealizable (γ : PathToSet V k J) {j : ℕ} (hj : j ≤ J.card) :
    IsRealizable V (k + 1) (γ.toFinsetOrder.toList.take j).toFinset :=
  γ.take_toFinset_eq_invSetQ hj ▸ invSetQ_isRealizable (Nat.pos_of_ne_zero (NeZero.ne k)) _

theorem toFinsetOrder_injective :
    Function.Injective (PathToSet.toFinsetOrder (V := V) (k := k) (J := J)) := fun γ₁ γ₂ h ↦ by
  have hl := congrArg FinsetOrder.toList h; ext1; funext i
  exact invSetQ_injective (Nat.pos_of_ne_zero (NeZero.ne k)) (by
    rw [← γ₁.take_toFinset_eq_invSetQ (Nat.le_of_lt_succ i.2),
      ← γ₂.take_toFinset_eq_invSetQ (Nat.le_of_lt_succ i.2), hl])

end API
end PathToSet

/-- Equivalence between `PathToSet V k (V.powersetCard (k + 1))` and `MaxChain V k`. -/
@[expose] noncomputable def pathToSetFullEquivMaxChain (V : Finset α) (k : ℕ) [NeZero k] :
    PathToSet V k (V.powersetCard (k + 1)) ≃ MaxChain V k where
  toFun γ := ⟨γ.chain, γ.start_eq, invSetQ_injective (Nat.pos_of_ne_zero (NeZero.ne k))
    (by rw [γ.end_inv, invSetQ_rMax V (Nat.pos_of_ne_zero (NeZero.ne k))]), γ.step_cov⟩
  invFun c := ⟨c.chain, c.start_eq,
    by rw [c.end_eq, invSetQ_rMax V (Nat.pos_of_ne_zero (NeZero.ne k))], c.step_cov⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem pathToSetFullEquivMaxChain_apply_chain (V : Finset α) (k : ℕ) [NeZero k]
    (γ : PathToSet V k (V.powersetCard (k + 1))) :
    (pathToSetFullEquivMaxChain V k γ).chain = γ.chain := rfl

@[simp] theorem pathToSetFullEquivMaxChain_symm_apply_chain (V : Finset α) (k : ℕ) [NeZero k]
    (c : MaxChain V k) : ((pathToSetFullEquivMaxChain V k).symm c).chain = c.chain := rfl

section PathCore
variable {V : Finset α} {k : ℕ} [NeZero k] {J : Finset (Finset α)}

/-- Inversion set of `γ : PathToSet V k J`: full packets ordered antilex by `γ` plus `J_s`. -/
noncomputable def pathInvSet (γ : PathToSet V k J) : Finset (Finset α) := by
  classical exact (fullPackets V (k + 1) J).filter (fun X ↦ ∀ ⦃a b : Finset α⦄,
    a ∈ packet X (k + 1) → b ∈ packet X (k + 1) → lexLt a b → γ.toFinsetOrder.lt b a) ∪
      suffixPackets V (k + 1) J

theorem pathInvSet_def (γ : PathToSet V k J) :
    pathInvSet γ = @Finset.filter (Finset α) (fun X ↦ ∀ ⦃a b : Finset α⦄,
      a ∈ packet X (k + 1) → b ∈ packet X (k + 1) → lexLt a b → γ.toFinsetOrder.lt b a)
        (Classical.decPred _) (fullPackets V (k + 1) J) ∪ suffixPackets V (k + 1) J := by
  classical rfl

@[simp] theorem mem_pathInvSet {γ : PathToSet V k J} {X : Finset α} :
    X ∈ pathInvSet γ ↔
      (X ∈ fullPackets V (k + 1) J ∧ ∀ ⦃a b : Finset α⦄,
        a ∈ packet X (k + 1) → b ∈ packet X (k + 1) → lexLt a b → γ.toFinsetOrder.lt b a) ∨
      X ∈ suffixPackets V (k + 1) J := by classical simp [pathInvSet]

theorem suffixPackets_subset_pathInvSet (γ : PathToSet V k J) :
    suffixPackets V (k + 1) J ⊆ pathInvSet γ := fun _ h ↦ mem_pathInvSet.mpr (Or.inr h)

theorem pathInvSet_subset_union_full (γ : PathToSet V k J) :
    pathInvSet γ ⊆ suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J := fun _ h ↦
  (mem_pathInvSet.mp h).elim (fun h1 ↦ Finset.mem_union_right _ h1.1) (Finset.mem_union_left _)

theorem disjoint_prefixPackets_pathInvSet (γ : PathToSet V k J) :
    Disjoint (prefixPackets V (k + 1) J) (pathInvSet γ) :=
  Finset.disjoint_left.mpr fun _ hp hi ↦
    (Finset.mem_union.mp (pathInvSet_subset_union_full γ hi)).elim
      (Finset.disjoint_left.mp (disjoint_prefix_suffix V (k + 1) J) hp)
      (fun hF ↦ Finset.disjoint_left.mp (disjoint_full_prefix V (k + 1) J) hF hp)

theorem pathInvSet_subset (γ : PathToSet V k J) : pathInvSet γ ⊆ V.powersetCard (k + 2) :=
  (pathInvSet_subset_union_full γ).trans
    (Finset.union_subset suffixPackets_subset fullPackets_subset)

theorem rRev_covBy_iff {r₁ r₂ : HigherBruhatOrder V k} : r₁ ⋖ r₂ ↔ rRev r₂ ⋖ rRev r₁ := by
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  have fwd : ∀ {a b : HigherBruhatOrder V k}, a ⋖ b → rRev b ⋖ rRev a := fun {a b} h ↦ by
    obtain ⟨X, hflip⟩ := covBy_iff_upwardFlip.mp h
    obtain ⟨hXv, hnot, hins⟩ := upwardFlip_invSetQ hk hflip
    have hXnot' : X ∉ invSetQ (rRev b) := by rw [invSetQ_rRev hk, Finset.mem_sdiff, hins]; simp
    have heq' : insert X (invSetQ (rRev b)) = invSetQ (rRev a) := by
      rw [invSetQ_rRev hk, invSetQ_rRev hk, hins]
      ext Y; by_cases hYX : Y = X <;> simp [hYX, hXv, hnot]
    obtain ⟨_, hflip'⟩ := singleStep_flip hk (rRev b) hXv hXnot'
      (heq'.symm ▸ invSetQ_isRealizable hk (rRev a))
    exact covBy_iff_upwardFlip.mpr ⟨X,
      (invSetQ_injective hk ((upwardFlip_invSetQ hk hflip').2.2.trans heq')) ▸ hflip'⟩
  exact ⟨fwd, fun h ↦ by simpa [rRev_rRev] using fwd h⟩

/-- Transpose of `PathFromSet V k J`, yielding a `PathToSet V k (C(V, k + 1) \ J)`. -/
@[expose] noncomputable def PathFromSet.transpose (τ : PathFromSet V k J) :
    PathToSet V k (V.powersetCard (k + 1) \ J) where
  chain i := rRev (τ.chain i.rev)
  start_eq := invSetQ_injective (Nat.pos_of_ne_zero (NeZero.ne k)) (by
    have hk := Nat.pos_of_ne_zero (NeZero.ne k)
    rw [show (0 : Fin ((V.powersetCard (k + 1) \ J).card + 1)).rev =
        ⟨(V.powersetCard (k + 1) \ J).card, Nat.lt_succ_self _⟩ from Fin.ext (by simp),
      τ.end_eq, invSetQ_rRev hk, invSetQ_rMax V hk, invSetQ_rMin, Finset.sdiff_self])
  end_inv := by
    have hk := Nat.pos_of_ne_zero (NeZero.ne k)
    rw [show (⟨(V.powersetCard (k + 1) \ J).card, Nat.lt_succ_self _⟩ :
        Fin ((V.powersetCard (k + 1) \ J).card + 1)).rev = 0 from Fin.ext (by simp),
      invSetQ_rRev hk, τ.start_inv]
  step_cov i := by
    rw [Fin.rev_castSucc, Fin.rev_succ]; exact rRev_covBy_iff.mp (τ.step_cov i.rev)

/-- Inversion set of an upper path `τ : PathFromSet V k J`, defined via its transpose. -/
@[expose] noncomputable def pathFromInvSet (τ : PathFromSet V k J) : Finset (Finset α) :=
  V.powersetCard (k + 2) \ pathInvSet τ.transpose

theorem pathFromInvSet_def (τ : PathFromSet V k J) :
    pathFromInvSet τ = V.powersetCard (k + 2) \ pathInvSet τ.transpose := rfl

@[simp] theorem mem_pathFromInvSet {τ : PathFromSet V k J} {X : Finset α} :
    X ∈ pathFromInvSet τ ↔ X ∈ V.powersetCard (k + 2) ∧ X ∉ pathInvSet τ.transpose :=
  Finset.mem_sdiff

theorem pathFromInvSet_subset (τ : PathFromSet V k J) :
    pathFromInvSet τ ⊆ V.powersetCard (k + 2) := Finset.sdiff_subset

theorem PathFromSet.subset (τ : PathFromSet V k J) : J ⊆ V.powersetCard (k + 1) :=
  τ.start_inv ▸ invSetQ_subset _

theorem PathFromSet.isRealizable (τ : PathFromSet V k J) : IsRealizable V (k + 1) J :=
  τ.start_inv ▸ invSetQ_isRealizable (Nat.pos_of_ne_zero (NeZero.ne k)) _

/-- Concatenate `γ : PathToSet V k J` and `τ : PathFromSet V k J` into a `MaxChain V k`. -/
@[expose] noncomputable def PathToSet.concat (γ : PathToSet V k J) (τ : PathFromSet V k J) :
    MaxChain V k :=
  have hsum := Finset.card_sdiff_add_card_eq_card γ.subset
  let ch : Fin ((V.powersetCard (k + 1)).card + 1) → HigherBruhatOrder V k := fun i ↦
    if _ : i.1 ≤ J.card then γ.chain ⟨i.1, by omega⟩ else τ.chain ⟨i.1 - J.card, by omega⟩
  have hjoin : γ.chain ⟨J.card, Nat.lt_succ_self _⟩ = τ.chain 0 :=
    invSetQ_injective (Nat.pos_of_ne_zero (NeZero.ne k)) (γ.end_inv.trans τ.start_inv.symm)
  { chain := ch
    start_eq := by simp [ch, γ.start_eq]
    end_eq := by
      dsimp only [ch]; split_ifs with hM
      · rw [show (⟨_, _⟩ : Fin _) = ⟨J.card, Nat.lt_succ_self _⟩ from Fin.ext (by dsimp; omega),
          hjoin]
        exact (congrArg τ.chain (Fin.ext (by dsimp; omega))).trans τ.end_eq
      · exact (congrArg τ.chain (Fin.ext (by dsimp; omega))).trans τ.end_eq
    step_cov := fun i ↦ by
      dsimp only [ch]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs with h1 h2 h3
      · exact γ.step_cov ⟨i.1, by omega⟩
      · have hb : 0 < (V.powersetCard (k + 1) \ J).card := by omega
        rw [show (⟨i.1, _⟩ : Fin _) = ⟨J.card, Nat.lt_succ_self _⟩ from Fin.ext (by dsimp; omega),
          hjoin, show (⟨i.1 + 1 - J.card, _⟩ : Fin _) = (⟨0, hb⟩ : Fin _).succ from
            Fin.ext (by simp; omega)]
        exact τ.step_cov ⟨0, hb⟩
      · omega
      · have hb : i.1 - J.card < (V.powersetCard (k + 1) \ J).card := by omega
        rw [show (⟨i.1 - J.card, _⟩ : Fin _) = (⟨i.1 - J.card, hb⟩ : Fin _).castSucc from rfl,
          show (⟨i.1 + 1 - J.card, _⟩ : Fin _) = (⟨i.1 - J.card, hb⟩ : Fin _).succ from
            Fin.ext (by simp; omega)]
        exact τ.step_cov ⟨i.1 - J.card, hb⟩ }

theorem concat_chain_of_le (γ : PathToSet V k J) (τ : PathFromSet V k J)
    {i : Fin ((V.powersetCard (k + 1)).card + 1)} (hi : i.1 ≤ J.card) :
    (γ.concat τ).chain i = γ.chain ⟨i.1, Nat.lt_succ_of_le hi⟩ := by
  dsimp only [PathToSet.concat]; split_ifs; rfl

theorem concat_chain_of_gt (γ : PathToSet V k J) (τ : PathFromSet V k J)
    {i : Fin ((V.powersetCard (k + 1)).card + 1)} (hi : J.card < i.1) :
    (γ.concat τ).chain i = τ.chain ⟨i.1 - J.card, by
      have h := Finset.card_sdiff_add_card_eq_card γ.subset; omega⟩ := by
  dsimp only [PathToSet.concat]; split_ifs with h
  · exact absurd h (not_le_of_gt hi)
  · rfl

/-- The step element added at index `i` of a `MaxChain V k`. -/
noncomputable def maxChainStep (c : MaxChain V k) (i : Fin (V.powersetCard (k + 1)).card) :
    Finset α := (covBy_iff_upwardFlip.mp (c.step_cov i)).choose

theorem maxChainStep_upwardFlip (c : MaxChain V k) (i : Fin (V.powersetCard (k + 1)).card) :
    UpwardFlip (c.chain i.castSucc) (maxChainStep c i) (c.chain i.succ) :=
  (covBy_iff_upwardFlip.mp (c.step_cov i)).choose_spec

private lemma maxChain_take_invSetQ (c : MaxChain V k)
    (j : ℕ) (hj : j ≤ (V.powersetCard (k + 1)).card) :
    ((List.ofFn (maxChainStep c)).take j).Nodup ∧
      ((List.ofFn (maxChainStep c)).take j).toFinset =
        invSetQ (c.chain ⟨j, Nat.lt_succ_of_le hj⟩) :=
  chain_take_invSetQ c.start_eq (maxChainStep c) (maxChainStep_upwardFlip c) j hj

end PathCore

section PathAdmBridge
variable {V : Finset α} {k : ℕ} [NeZero k] {J : Finset (Finset α)}

/-- Admissible `(k + 1)`-order induced by a maximal chain `c : MaxChain V k`. -/
@[expose] noncomputable def maxChainAdmOrder (c : MaxChain V k) : AdmOrder V (k + 1) :=
  let fo : FinsetOrder (V.powersetCard (k + 1)) :=
    { toList := List.ofFn (maxChainStep c)
      nodup := by
        have h := (maxChain_take_invSetQ c _ le_rfl).1
        rwa [List.take_of_length_le (by simp)] at h
      mem_toList_iff x := by
        have h := (maxChain_take_invSetQ c (V.powersetCard (k + 1)).card le_rfl).2
        rw [List.take_of_length_le (by simp), c.end_eq,
          invSetQ_rMax V (Nat.pos_of_ne_zero (NeZero.ne k))] at h
        rw [← List.mem_toFinset, h] }
  { toFinsetOrder := fo
    admissible := (isAdmissible_iff_forall_prefix_isRealizable (by omega : 1 ≤ k + 1) fo).mpr
      fun J hJsub hpref ↦ by
        obtain ⟨hJeq, hk_le⟩ := take_card_eq_of_isPrefixOf fo hJsub hpref; rw [hJeq]
        change IsRealizable V (k + 1) ((List.ofFn (maxChainStep c)).take J.card).toFinset
        rw [(maxChain_take_invSetQ c J.card (by simpa [fo] using hk_le)).2]
        exact invSetQ_isRealizable (Nat.pos_of_ne_zero (NeZero.ne k)) _ }

@[simp] theorem maxChainAdmOrder_toList (c : MaxChain V k) :
    (maxChainAdmOrder c).toFinsetOrder.toList = List.ofFn (maxChainStep c) := rfl

private noncomputable def admOrderTakeChain (ρ : AdmOrder V (k + 1)) (j : ℕ) :
    HigherBruhatOrder V k :=
  (zieglerOrderIso (V := V) (k := k)).symm ⟨(ρ.toFinsetOrder.toList.take j).toFinset,
    fun _ hx ↦ (ρ.toFinsetOrder.mem_toList_iff _).mp
      (List.mem_of_mem_take (List.mem_toFinset.mp hx)),
    isRealizable_of_isPrefixOf ρ (isPrefixOf_take ρ.toFinsetOrder j)⟩

private lemma invSetQ_admOrderTakeChain (ρ : AdmOrder V (k + 1)) (j : ℕ) :
    invSetQ (admOrderTakeChain ρ j) = (ρ.toFinsetOrder.toList.take j).toFinset := by
  rw [← zieglerOrderIso_apply]
  exact congrArg Subtype.val ((zieglerOrderIso (V := V) (k := k)).apply_symm_apply _)

private lemma chain_step_from_take (ρ : AdmOrder V (k + 1))
    {j : ℕ} (hj : j < ρ.toFinsetOrder.toList.length) :
    admOrderTakeChain ρ j ⋖ admOrderTakeChain ρ (j + 1) := by
  have hk := Nat.pos_of_ne_zero (NeZero.ne k); rw [covBy_iff_upwardFlip]
  let x := ρ.toFinsetOrder.toList[j]
  have hxnot : x ∉ invSetQ (admOrderTakeChain ρ j) := by
    rw [invSetQ_admOrderTakeChain]; intro hm
    obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm)
    rw [List.length_take] at ht; rw [List.getElem_take] at hteq
    have := ρ.toFinsetOrder.nodup.getElem_inj_iff.mp hteq; omega
  have hJsucc : insert x (invSetQ (admOrderTakeChain ρ j)) =
      invSetQ (admOrderTakeChain ρ (j + 1)) := by
    rw [invSetQ_admOrderTakeChain, invSetQ_admOrderTakeChain,
      show ρ.toFinsetOrder.toList.take (j + 1) = ρ.toFinsetOrder.toList.take j ++ [x] by
        rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some],
      List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    ext y; simp [Finset.mem_insert, or_comm]
  obtain ⟨_, hflip⟩ := singleStep_flip hk (admOrderTakeChain ρ j)
    ((ρ.toFinsetOrder.mem_toList_iff x).mp (List.getElem_mem hj)) hxnot
    (hJsucc.symm ▸ invSetQ_isRealizable hk _)
  exact ⟨x, (invSetQ_injective hk ((upwardFlip_invSetQ hk hflip).2.2.trans hJsucc)) ▸ hflip⟩

/-- Extract `PathToSet V k J` from an admissible `(k + 1)`-order having `J` as a prefix. -/
noncomputable def admOrderPrefixToPath (ρ : AdmOrder V (k + 1))
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hpref : ρ.toFinsetOrder.IsPrefixOf J) :
    PathToSet V k J where
  chain i := admOrderTakeChain ρ i.1
  start_eq := invSetQ_injective (Nat.pos_of_ne_zero (NeZero.ne k))
    (by rw [invSetQ_admOrderTakeChain, invSetQ_rMin]; simp)
  end_inv := (invSetQ_admOrderTakeChain ρ J.card).trans
    (take_card_eq_of_isPrefixOf ρ.toFinsetOrder hJsub hpref).1.symm
  step_cov i := chain_step_from_take ρ
    (lt_of_lt_of_le i.2 (take_card_eq_of_isPrefixOf ρ.toFinsetOrder hJsub hpref).2)

theorem invSetQ_admOrderPrefixToPath_chain (ρ : AdmOrder V (k + 1))
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hpref : ρ.toFinsetOrder.IsPrefixOf J)
    (j : Fin (J.card + 1)) : invSetQ ((admOrderPrefixToPath ρ hJsub hpref).chain j) =
      (ρ.toFinsetOrder.toList.take j.1).toFinset := invSetQ_admOrderTakeChain ρ j.1

theorem admOrderPrefixToPath_toList (ρ : AdmOrder V (k + 1))
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hpref : ρ.toFinsetOrder.IsPrefixOf J) :
    (admOrderPrefixToPath ρ hJsub hpref).toFinsetOrder.toList =
      ρ.toFinsetOrder.toList.take J.card := by
  let γ := admOrderPrefixToPath ρ hJsub hpref
  have hlen := (take_card_eq_of_isPrefixOf ρ.toFinsetOrder hJsub hpref).2
  refine List.ext_getElem
    (by rw [γ.toFinsetOrder.length_toList, List.length_take, min_eq_left hlen]) fun i hi1 _ ↦ ?_
  have hiJ : i < J.card := by simpa [γ.toFinsetOrder.length_toList] using hi1
  rw [γ.toFinsetOrder_toList_getElem ⟨i, hiJ⟩ hi1, List.getElem_take]
  exact step_eq_of_take_inv (inv := fun j ↦ invSetQ (γ.chain j))
    (fun j ↦ ⟨γ.stepElem_notMem_chain j, γ.invSetQ_chain_succ j⟩) hlen
    (fun j hj ↦ (invSetQ_admOrderPrefixToPath_chain ρ hJsub hpref ⟨j, Nat.lt_succ_of_le hj⟩).symm)
    ⟨i, hiJ⟩

theorem lt_admOrderPrefixToPath_iff (ρ : AdmOrder V (k + 1)) (hJsub : J ⊆ V.powersetCard (k + 1))
    (hpref : ρ.toFinsetOrder.IsPrefixOf J) {a b : Finset α} :
    (admOrderPrefixToPath ρ hJsub hpref).toFinsetOrder.lt a b ↔ a ∈ J ∧ b ∈ J ∧ ρ.lt a b :=
  finsetOrder_lt_of_take _ ρ.toFinsetOrder (admOrderPrefixToPath_toList ρ hJsub hpref)
    (take_card_eq_of_isPrefixOf ρ.toFinsetOrder hJsub hpref).2

/-- Extract `PathFromSet V k J` from an admissible `(k + 1)`-order having `J` as a prefix. -/
noncomputable def admOrderSuffixToPathFromSet (ρ : AdmOrder V (k + 1))
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hpref : ρ.toFinsetOrder.IsPrefixOf J) :
    PathFromSet V k J where
  chain i := admOrderTakeChain ρ (J.card + i.1)
  start_inv := (invSetQ_admOrderTakeChain ρ J.card).trans
    (take_card_eq_of_isPrefixOf ρ.toFinsetOrder hJsub hpref).1.symm
  end_eq := invSetQ_injective (Nat.pos_of_ne_zero (NeZero.ne k)) (by
    have hk := Nat.pos_of_ne_zero (NeZero.ne k)
    have hsum := Finset.card_sdiff_add_card_eq_card hJsub
    have hge : ρ.toFinsetOrder.toList.length ≤ J.card + (V.powersetCard (k + 1) \ J).card := by
      rw [ρ.toFinsetOrder.length_toList]; omega
    rw [invSetQ_admOrderTakeChain, invSetQ_rMax V hk, List.take_of_length_le hge]
    ext x; exact List.mem_toFinset.trans (ρ.toFinsetOrder.mem_toList_iff x))
  step_cov i := by
    have hsum := Finset.card_sdiff_add_card_eq_card hJsub
    have hiL : J.card + i.1 < ρ.toFinsetOrder.toList.length := by
      rw [ρ.toFinsetOrder.length_toList]; have := i.2; omega
    have h := chain_step_from_take ρ hiL
    rwa [show admOrderTakeChain ρ (J.card + i.succ.1) = admOrderTakeChain ρ (J.card + i.1 + 1)
      from congrArg (admOrderTakeChain ρ) (by simp only [Fin.val_succ]; omega)]

theorem exists_pathFromSet_of_isRealizable (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) : Nonempty (PathFromSet V k J) :=
  let ⟨ρ, hpref⟩ := (isRealizable_iff_exists_admOrder_prefix (by omega : 1 ≤ k + 1) hJsub).mp hJ
  ⟨admOrderSuffixToPathFromSet ρ hJsub hpref⟩

private lemma concat_chain_of_ge (γ : PathToSet V k J) (τ : PathFromSet V k J)
    {i : Fin ((V.powersetCard (k + 1)).card + 1)} (hi : J.card ≤ i.1) :
    (γ.concat τ).chain i = τ.chain ⟨i.1 - J.card, by
      have h := Finset.card_sdiff_add_card_eq_card γ.subset; omega⟩ := by
  rcases eq_or_lt_of_le hi with heq | hgt
  · rw [concat_chain_of_le γ τ heq.symm.le]
    exact invSetQ_injective (Nat.pos_of_ne_zero (NeZero.ne k)) (by
      rw [show (⟨i.1, _⟩ : Fin (J.card + 1)) = ⟨J.card, Nat.lt_succ_self _⟩ from
          Fin.ext heq.symm,
        show (⟨i.1 - J.card, _⟩ : Fin _) = 0 from Fin.ext (by simp [← heq]),
        γ.end_inv, τ.start_inv])
  · exact concat_chain_of_gt γ τ hgt

private lemma maxChainStep_concat_ge (γ : PathToSet V k J) (τ : PathFromSet V k J)
    {i : ℕ} (hi_ge : J.card ≤ i) (hi_lt : i < (V.powersetCard (k + 1)).card) :
    let t := (V.powersetCard (k + 1) \ J).card - 1 - (i - J.card)
    have ht : t < (V.powersetCard (k + 1) \ J).card := by
      have := Finset.card_sdiff_add_card_eq_card γ.subset; omega
    maxChainStep (γ.concat τ) ⟨i, hi_lt⟩ = τ.transpose.stepElem ⟨t, ht⟩ := by
  intro t ht; have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  have hsum := Finset.card_sdiff_add_card_eq_card γ.subset
  let ii : Fin (V.powersetCard (k + 1)).card := ⟨i, hi_lt⟩
  obtain ⟨hXv, hnot1, hins1⟩ := upwardFlip_invSetQ hk (maxChainStep_upwardFlip (γ.concat τ) ii)
  obtain ⟨_, _, hins2⟩ := upwardFlip_invSetQ hk (τ.transpose.stepElem_upwardFlip ⟨t, ht⟩)
  rw [concat_chain_of_ge γ τ (i := ii.castSucc) hi_ge] at hnot1 hins1
  rw [concat_chain_of_gt γ τ (i := ii.succ) (by change J.card < i + 1; omega)] at hins1
  have hr1 : τ.transpose.chain (⟨t, ht⟩ : Fin _).succ =
      rRev (τ.chain ⟨ii.castSucc.1 - J.card, by simp only [Fin.val_castSucc, ii]; omega⟩) :=
    congrArg (fun x ↦ rRev (τ.chain x)) (Fin.ext (by simp [Fin.val_rev, ii]; omega))
  have hr2 : τ.transpose.chain (⟨t, ht⟩ : Fin _).castSucc =
      rRev (τ.chain ⟨ii.succ.1 - J.card, by simp only [Fin.val_succ, ii]; omega⟩) :=
    congrArg (fun x ↦ rRev (τ.chain x)) (Fin.ext (by simp [Fin.val_rev, ii]; omega))
  rw [hr1, hr2, invSetQ_rRev hk, invSetQ_rRev hk] at hins2
  by_contra hne; have hm := Finset.mem_sdiff.mpr ⟨hXv, hnot1⟩; rw [hins2, Finset.mem_insert] at hm
  exact hm.elim hne fun hR ↦ (Finset.mem_sdiff.mp hR).2 (hins1 ▸ Finset.mem_insert_self _ _)

theorem maxChainAdmOrder_concat_toList (γ : PathToSet V k J) (τ : PathFromSet V k J) :
    (maxChainAdmOrder (γ.concat τ)).toFinsetOrder.toList =
      γ.toFinsetOrder.toList ++ τ.transpose.toFinsetOrder.toList.reverse := by
  have hsum := Finset.card_sdiff_add_card_eq_card γ.subset
  have hlen1 := γ.toFinsetOrder.length_toList
  have hlen2 := τ.transpose.toFinsetOrder.length_toList
  refine List.ext_getElem (by
    rw [maxChainAdmOrder_toList, List.length_append, List.length_reverse,
      List.length_ofFn, hlen1, hlen2]; omega) fun i hi1 _ ↦ ?_
  have hiM : i < (V.powersetCard (k + 1)).card := by simpa [maxChainAdmOrder_toList] using hi1
  rw [show (maxChainAdmOrder (γ.concat τ)).toFinsetOrder.toList[i]'hi1 =
    maxChainStep (γ.concat τ) ⟨i, hiM⟩ by simp [maxChainAdmOrder_toList]]
  by_cases hiJ : i < J.card
  · rw [List.getElem_append_left (by omega), γ.toFinsetOrder_toList_getElem ⟨i, hiJ⟩,
      eq_comm, γ.stepElem_eq_iff]
    have hf := maxChainStep_upwardFlip (γ.concat τ) ⟨i, hiM⟩
    rwa [concat_chain_of_le γ τ (by change i ≤ J.card; exact hiJ.le),
      concat_chain_of_le γ τ (by change i + 1 ≤ J.card; omega)] at hf
  · have hi_ge : J.card ≤ i := Nat.le_of_not_lt hiJ
    rw [List.getElem_append_right (by omega), List.getElem_reverse]
    have hr := τ.transpose.toFinsetOrder_toList_getElem
      ⟨(V.powersetCard (k + 1) \ J).card - 1 - (i - J.card), by omega⟩ (by rw [hlen2]; omega)
    rw [maxChainStep_concat_ge γ τ hi_ge hiM, ← hr]; congr 1; rw [hlen1, hlen2]

theorem pathToSet_extend_admOrder_of (γ : PathToSet V k J) (τ : PathFromSet V k J) :
    let ρ := maxChainAdmOrder (γ.concat τ)
    ρ.toFinsetOrder.IsPrefixOf J ∧
      ρ.toFinsetOrder.toList.take J.card = γ.toFinsetOrder.toList ∧
      ∀ ⦃a b : Finset α⦄, a ∈ J → b ∈ J → (ρ.lt a b ↔ γ.toFinsetOrder.lt a b) := by
  intro ρ
  have htake : ρ.toFinsetOrder.toList.take J.card = γ.toFinsetOrder.toList := by
    rw [maxChainAdmOrder_concat_toList γ τ, List.take_left' γ.toFinsetOrder.length_toList]
  have htakeJ : (ρ.toFinsetOrder.toList.take J.card).toFinset = J := by
    rw [htake]; ext x; exact List.mem_toFinset.trans (γ.toFinsetOrder.mem_toList_iff x)
  have hJle : J.card ≤ ρ.toFinsetOrder.toList.length :=
    ρ.toFinsetOrder.length_toList ▸ Finset.card_le_card γ.subset
  refine ⟨htakeJ ▸ isPrefixOf_take ρ.toFinsetOrder J.card, htake, fun a b ha hb ↦ ?_⟩
  have h := finsetOrder_lt_of_take γ.toFinsetOrder ρ.toFinsetOrder htake.symm hJle
    (a := a) (b := b)
  exact ⟨fun hr ↦ h.mpr ⟨ha, hb, hr⟩, fun hg ↦ (h.mp hg).2.2⟩

theorem pathToSet_extend_admOrder (γ : PathToSet V k J) :
    ∃ ρ : AdmOrder V (k + 1), ρ.toFinsetOrder.IsPrefixOf J ∧
      ρ.toFinsetOrder.toList.take J.card = γ.toFinsetOrder.toList ∧
      ∀ ⦃a b : Finset α⦄, a ∈ J → b ∈ J → (ρ.lt a b ↔ γ.toFinsetOrder.lt a b) :=
  let ⟨τ⟩ := exists_pathFromSet_of_isRealizable γ.subset γ.isRealizable
  ⟨maxChainAdmOrder (γ.concat τ), pathToSet_extend_admOrder_of γ τ⟩

end PathAdmBridge

theorem mem_invSet_of_isPrefixOf_suffix {V : Finset α} {m : ℕ} {J : Finset (Finset α)}
    {ρ : AdmOrder V m} (hpref : ρ.toFinsetOrder.IsPrefixOf J) {X : Finset α}
    (hXs : X ∈ suffixPackets V m J) : X ∈ invSet ρ := by
  have hXv := (mem_suffixPackets.mp hXs).1
  obtain ⟨u, hu⟩ := (mem_suffixPackets.mp hXs).2.1; rw [Finset.mem_inter] at hu
  obtain ⟨v, hv⟩ := (mem_suffixPackets.mp hXs).2.2.1; rw [Finset.mem_sdiff] at hv
  have hvu : lexLt v u := (lexLt_trichotomous v u).elim id fun h ↦ h.elim
    (fun e ↦ absurd (e ▸ hu.2) hv.2)
    (fun h ↦ absurd ((mem_suffixPackets.mp hXs).2.2.2 hu.1 hv.1 h hu.2) hv.2)
  exact mem_invSet_iff.mpr ⟨hXv, v, hv.1, u, hu.1, hvu,
    hpref hu.2 (packet_subset_powersetCard hXv hv.1) hv.2⟩

theorem not_mem_invSet_of_isPrefixOf_prefix {V : Finset α} {m : ℕ} (hm : 1 ≤ m)
    {J : Finset (Finset α)} {ρ : AdmOrder V m} (hpref : ρ.toFinsetOrder.IsPrefixOf J)
    {X : Finset α} (hXp : X ∈ prefixPackets V m J) : X ∉ invSet ρ := by
  intro hinv; have hXv := (mem_prefixPackets.mp hXp).1
  obtain ⟨u, hu⟩ := (mem_prefixPackets.mp hXp).2.1; rw [Finset.mem_inter] at hu
  obtain ⟨v, hv⟩ := (mem_prefixPackets.mp hXp).2.2.1; rw [Finset.mem_sdiff] at hv
  have huv : lexLt u v := (lexLt_trichotomous u v).elim id fun h ↦ h.elim
    (fun e ↦ absurd (e ▸ hu.2) hv.2)
    (fun h ↦ absurd ((mem_prefixPackets.mp hXp).2.2.2 hv.1 hu.1 h hu.2) hv.2)
  exact ρ.lt_asymm (hpref hu.2 (packet_subset_powersetCard hXv hv.1) hv.2)
    ((mem_invSet_iff_forall hm hXv).mp hinv hu.1 hv.1 huv)

/-- Every path `γ : PathToSet V k J` induces an admissible order on `J`. -/
theorem pathToSet_admissible_parts {V : Finset α} {k : ℕ} [NeZero k]
    {J : Finset (Finset α)} (γ : PathToSet V k J) :
    (∀ X ∈ suffixPackets V (k + 1) J, ∀ ⦃a b : Finset α⦄,
      a ∈ packet X (k + 1) → a ∈ J → b ∈ packet X (k + 1) → b ∈ J →
      lexLt a b → γ.toFinsetOrder.lt b a) ∧
    (∀ X ∈ prefixPackets V (k + 1) J, ∀ ⦃a b : Finset α⦄,
      a ∈ packet X (k + 1) → a ∈ J → b ∈ packet X (k + 1) → b ∈ J →
      lexLt a b → γ.toFinsetOrder.lt a b) ∧
    (∀ X ∈ fullPackets V (k + 1) J,
      (∀ ⦃a b : Finset α⦄, a ∈ packet X (k + 1) → b ∈ packet X (k + 1) →
        lexLt a b → γ.toFinsetOrder.lt a b) ∨
      (∀ ⦃a b : Finset α⦄, a ∈ packet X (k + 1) → b ∈ packet X (k + 1) →
        lexLt a b → γ.toFinsetOrder.lt b a)) := by
  have hk : 1 ≤ k + 1 := by omega
  obtain ⟨ρ, hpref, _, hagree⟩ := pathToSet_extend_admOrder γ
  refine ⟨fun X hXs a b haP haJ hbP hbJ hab ↦ (hagree hbJ haJ).mp
      ((mem_invSet_iff_forall hk (mem_suffixPackets.mp hXs).1).mp
        (mem_invSet_of_isPrefixOf_suffix hpref hXs) haP hbP hab),
    fun X hXp a b haP haJ hbP hbJ hab ↦ (hagree haJ hbJ).mp
      ((not_mem_invSet_iff_forall (mem_prefixPackets.mp hXp).1).mp
        (not_mem_invSet_of_isPrefixOf_prefix hk hpref hXp) haP hbP hab),
    fun X hXF ↦ (ρ.admissible X (mem_fullPackets.mp hXF).1).elim
      (fun h ↦ Or.inl fun _ _ ha hb hab ↦
        (hagree ((mem_fullPackets.mp hXF).2 ha) ((mem_fullPackets.mp hXF).2 hb)).mp (h ha hb hab))
      (fun h ↦ Or.inr fun _ _ ha hb hab ↦ (hagree ((mem_fullPackets.mp hXF).2 hb)
        ((mem_fullPackets.mp hXF).2 ha)).mp (h ha hb hab))⟩

/-- Every `(m + 1)`-packet (`1 ≤ m`) contains at least one lexicographically ordered pair. -/
theorem exists_lexLt_in_packet {V X : Finset α} {m : ℕ} (hm : 1 ≤ m)
    (hX : X ∈ V.powersetCard (m + 1)) :
    ∃ a b : Finset α, a ∈ packet X m ∧ b ∈ packet X m ∧ lexLt a b := by
  have hXc := (Finset.mem_powersetCard.mp hX).2
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
  rcases lt_trichotomy y x with h | rfl | h
  · exact ⟨X.erase x, X.erase y, mem_packet_erase hXc hx, mem_packet_erase hXc hy,
      (erase_lexLt_erase_iff hx hy).mpr h⟩
  · exact absurd rfl hxy
  · exact ⟨X.erase y, X.erase x, mem_packet_erase hXc hy, mem_packet_erase hXc hx,
      (erase_lexLt_erase_iff hy hx).mpr h⟩

/-- Inversion set of `τ ∘ γ` equals `pathInvSet γ ∪ (J_∅ ∩ pathFromInvSet τ)`. -/
theorem invSet_concat {V : Finset α} {k : ℕ} [NeZero k] {J : Finset (Finset α)}
    (γ : PathToSet V k J) (τ : PathFromSet V k J) :
    invSet (maxChainAdmOrder (γ.concat τ)) =
      pathInvSet γ ∪ (emptyPackets V (k + 1) J ∩ pathFromInvSet τ) := by
  let ρ := maxChainAdmOrder (γ.concat τ)
  obtain ⟨hpref, _, hlt_agree⟩ := pathToSet_extend_admOrder_of γ τ
  have htau_lt : ∀ {a b : Finset α}, a ∉ J → b ∉ J →
      (ρ.lt a b ↔ τ.transpose.toFinsetOrder.lt b a) := fun ha hb ↦
    finsetOrder_lt_append_rev ρ.toFinsetOrder γ.toFinsetOrder τ.transpose.toFinsetOrder
      (maxChainAdmOrder_concat_toList γ τ) ha hb
  ext X; by_cases hXv : X ∈ V.powersetCard (k + 2)
  · rcases packet_mem_cases γ.isRealizable hXv with hXp | hXs | hXF | hX0
    · simp [not_mem_invSet_of_isPrefixOf_prefix (by omega : 1 ≤ k + 1) hpref hXp,
        Finset.disjoint_left.mp (disjoint_prefixPackets_pathInvSet γ) hXp,
        Finset.disjoint_left.mp (disjoint_empty_prefix V (k + 1) J).symm hXp]
    · simp [mem_invSet_of_isPrefixOf_suffix hpref hXs, suffixPackets_subset_pathInvSet γ hXs]
    · have hXnot_0 := Finset.disjoint_left.mp (disjoint_full_empty V (k + 1) J) hXF
      have hXnot_s := Finset.disjoint_left.mp (disjoint_full_suffix V (k + 1) J) hXF
      simp only [Finset.mem_union, Finset.mem_inter, hXnot_0, false_and, or_false, mem_pathInvSet,
        hXF, true_and, hXnot_s, or_false, mem_invSet_iff_forall (by omega : 1 ≤ k + 1) hXv]
      exact ⟨fun h a b ha hb hab ↦ (hlt_agree ((mem_fullPackets.mp hXF).2 hb)
          ((mem_fullPackets.mp hXF).2 ha)).mp (h ha hb hab),
        fun h a b ha hb hab ↦ (hlt_agree ((mem_fullPackets.mp hXF).2 hb)
          ((mem_fullPackets.mp hXF).2 ha)).mpr (h ha hb hab)⟩
    · have hXnot_path : X ∉ pathInvSet γ := fun hm ↦
        (Finset.mem_union.mp (pathInvSet_subset_union_full γ hm)).elim
          (Finset.disjoint_left.mp (disjoint_empty_suffix V (k + 1) J) hX0)
          (Finset.disjoint_left.mp (disjoint_full_empty V (k + 1) J).symm hX0)
      have hXF' : X ∈ fullPackets V (k + 1) (V.powersetCard (k + 1) \ J) :=
        fullPackets_sdiff (V := V) (m := k + 1) (J := J) ▸ hX0
      have hXnot_s' := Finset.disjoint_left.mp (disjoint_full_suffix V (k + 1) _) hXF'
      simp only [Finset.mem_union, Finset.mem_inter, hXnot_path, hX0, true_and, false_or,
        mem_pathFromInvSet, hXv, mem_pathInvSet, hXF', hXnot_s', or_false,
        mem_invSet_iff_forall (by omega : 1 ≤ k + 1) hXv]
      have hPnotJ : ∀ {u}, u ∈ packet X (k + 1) → u ∉ J := fun hu ↦
        Finset.disjoint_left.mp (mem_emptyPackets.mp hX0).2 hu
      obtain ⟨a0, b0, ha0P, hb0P, h0lex⟩ := exists_lexLt_in_packet (by omega : 1 ≤ k + 1) hXv
      have hτ_ad := (pathToSet_admissible_parts τ.transpose).2.2 X hXF'
      refine ⟨fun hanti hcontra ↦ τ.transpose.toFinsetOrder.lt_asymm (hcontra ha0P hb0P h0lex)
          ((htau_lt (hPnotJ hb0P) (hPnotJ ha0P)).mp (hanti ha0P hb0P h0lex)),
        fun hnot a b ha hb hab ↦ ?_⟩
      rw [htau_lt (hPnotJ hb) (hPnotJ ha)]
      exact hτ_ad.elim (fun hlex ↦ hlex ha hb hab) fun hanti ↦ absurd hanti hnot
  · simp only [Finset.mem_union, Finset.mem_inter]
    exact iff_of_false (fun h ↦ hXv (invSet_subset _ h))
      (fun h ↦ h.elim (fun h1 ↦ hXv (pathInvSet_subset γ h1))
        (fun h1 ↦ hXv (emptyPackets_subset h1.1)))

theorem pathInvSet_eq_invSet_of_full {V : Finset α} {k : ℕ} [NeZero k]
    (γ : PathToSet V k (V.powersetCard (k + 1))) :
    pathInvSet γ = invSet (maxChainAdmOrder (pathToSetFullEquivMaxChain V k γ)) := by
  have heq : pathToSetFullEquivMaxChain V k γ = γ.concat
      ⟨fun _ ↦ rMax V k, by simp [invSetQ_rMax V (Nat.pos_of_ne_zero (NeZero.ne k))], rfl,
        fun i ↦ by exfalso; have := i.2; simp at this⟩ := by
    ext1; funext i; exact (concat_chain_of_le γ _ (Nat.le_of_lt_succ i.2)).symm
  rw [heq, invSet_concat]
  have hemp : emptyPackets V (k + 1) (V.powersetCard (k + 1)) = ∅ := by
    ext X; simp only [mem_emptyPackets, Finset.notMem_empty, iff_false, not_and]
    intro hX hdisj
    have hXc := (Finset.mem_powersetCard.mp hX).2
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    exact Finset.disjoint_left.mp hdisj (mem_packet_erase hXc hx)
      (packet_subset_powersetCard hX (mem_packet_erase hXc hx))
  simp [hemp]

/-! ### Worked `B(4, 2)` Path Example -/

private lemma lexLt_iff_fin {n : ℕ} {a b : Finset (Fin n)} :
    lexLt a b ↔ ∃ m : Fin n, m ∈ a ∧ m ∉ b ∧ ∀ z < m, (z ∈ a ↔ z ∈ b) := by
  refine ⟨fun ⟨h, hm⟩ ↦ ?_, fun ⟨m, hma, hmb, hlt⟩ ↦ ?_⟩
  · have hm' := Finset.mem_symmDiff.mp (Finset.min'_mem _ h)
    exact ⟨(symmDiff a b).min' h, hm'.elim And.left (fun h' ↦ absurd hm h'.2),
      hm'.elim And.right (fun h' ↦ absurd hm h'.2), fun z hz ↦ by
        have hnz : z ∉ symmDiff a b := fun hm' ↦ not_lt_of_ge (Finset.min'_le _ z hm') hz
        rw [Finset.mem_symmDiff] at hnz; tauto⟩
  · have hm : m ∈ symmDiff a b := Finset.mem_symmDiff.mpr (Or.inl ⟨hma, hmb⟩)
    exact ⟨⟨m, hm⟩, by rwa [le_antisymm (Finset.min'_le _ m hm) (Finset.le_min' _ _ _ fun z hz ↦
      by by_contra hltz; rw [not_le] at hltz; rw [Finset.mem_symmDiff] at hz
         have := hlt z hltz; tauto)]⟩

/-- Worked `B(4, 2)` path example: `J = {134, 234, 124}` with path `234 < 134 < 124`
and realizable inversion set `{1234}`. -/
theorem example_path_B42 :
    let V : Finset (Fin 4) := Finset.univ
    let J : Finset (Finset (Fin 4)) := {{0, 2, 3}, {1, 2, 3}, {0, 1, 3}}
    ∃ γ : PathToSet V 2 J, γ.toFinsetOrder.toList = [{1, 2, 3}, {0, 2, 3}, {0, 1, 3}] ∧
      pathInvSet γ = {Finset.univ} ∧ IsRealizable V 4 (pathInvSet γ) := by
  intro V J; let l : List (Finset (Fin 4)) := [{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}]
  have hV4 : V.powersetCard 4 = {Finset.univ} := Finset.powersetCard_self V
  have hPuniv : packet (Finset.univ : Finset (Fin 4)) 3 = V.powersetCard 3 := by
    ext X; simp [mem_packet, Finset.mem_powersetCard, V]
  have hJsub : J ⊆ V.powersetCard 3 := by decide
  let fo : FinsetOrder (V.powersetCard 3) := ⟨l, by decide, fun x ↦
    List.mem_toFinset.symm.trans (by rw [(by decide : l.toFinset = V.powersetCard 3)])⟩
  have hlex_idx : ∀ i j : Fin 4, (∃ m : Fin 4, m ∈ l[i.1] ∧ m ∉ l[j.1] ∧
      ∀ z < m, (z ∈ l[i.1] ↔ z ∈ l[j.1])) → j.1 < i.1 := by decide
  have hadm : IsAdmissible V 3 fo := fun X hX ↦ by
    rw [hV4, Finset.mem_singleton] at hX; subst hX; right; intro a b ha hb hab
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp
      ((fo.mem_toList_iff a).mpr (packet_subset_powersetCard (by rw [hV4]; simp) ha))
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp
      ((fo.mem_toList_iff b).mpr (packet_subset_powersetCard (by rw [hV4]; simp) hb))
    exact ⟨j, i, hj, hi, hlex_idx ⟨i, by omega⟩ ⟨j, by omega⟩ (lexLt_iff_fin.mp hab), rfl, rfl⟩
  have hpref_idx : ∀ i j : Fin 4, l[i.1] ∈ J → l[j.1] ∉ J → i.1 < j.1 := by decide
  have hpref : fo.IsPrefixOf J := fun a b ha hbS hbn ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((fo.mem_toList_iff a).mpr (hJsub ha))
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((fo.mem_toList_iff b).mpr hbS)
    exact ⟨i, j, hi, hj, hpref_idx ⟨i, by omega⟩ ⟨j, by omega⟩ ha hbn, rfl, rfl⟩
  let γ := admOrderPrefixToPath ⟨fo, hadm⟩ hJsub hpref
  have hsuf_idx : ∀ i j : Fin 4, (∃ m : Fin 4, m ∈ l[i.1] ∧ m ∉ l[j.1] ∧
      ∀ z < m, (z ∈ l[i.1] ↔ z ∈ l[j.1])) → l[i.1] ∈ J → l[j.1] ∈ J := by decide
  have hsuf : suffixPackets V 3 J = {Finset.univ} := by
    ext X; simp only [mem_suffixPackets, Finset.mem_singleton]
    refine ⟨fun h ↦ Finset.mem_singleton.mp (hV4 ▸ h.1), fun h ↦ ?_⟩; subst h
    refine ⟨by rw [hV4]; simp, ⟨{1, 2, 3}, Finset.mem_inter.mpr ⟨by rw [hPuniv]; decide,
        by simp [J]⟩⟩, ⟨{0, 1, 2}, Finset.mem_sdiff.mpr ⟨by rw [hPuniv]; decide, by decide⟩⟩, ?_⟩
    intro u v hu hv huv huJ; rw [hPuniv] at hu hv
    obtain ⟨i, _, rfl⟩ := List.mem_iff_getElem.mp ((fo.mem_toList_iff u).mpr hu)
    obtain ⟨j, _, rfl⟩ := List.mem_iff_getElem.mp ((fo.mem_toList_iff v).mpr hv)
    exact hsuf_idx ⟨i, by omega⟩ ⟨j, by omega⟩ (lexLt_iff_fin.mp huv) huJ
  have hfull : fullPackets V 3 J = ∅ := by
    ext X; simp only [mem_fullPackets, Finset.notMem_empty, iff_false, not_and]
    intro hX hsub; rw [hV4, Finset.mem_singleton] at hX; subst hX
    exact absurd (hsub (by rw [hPuniv]; decide : ({0, 1, 2} : Finset (Fin 4)) ∈
      packet Finset.univ 3)) (by decide)
  have hinv : pathInvSet γ = {Finset.univ} := by ext X; simp [mem_pathInvSet, hsuf, hfull]
  exact ⟨γ, by rw [admOrderPrefixToPath_toList, (by decide : J.card = 3)]; rfl, hinv, by
    rw [hinv]; intro X hX; rw [Finset.powersetCard_eq_empty.mpr (by decide)] at hX; simp at hX⟩

end PathsSection

end Papers.arxiv_2105_15181
