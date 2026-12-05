module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Paulson, "The Relative
   Consistency of the Axiom of Choice Mechanized Using Isabelle/ZF", arXiv:2104.12674,
   https://arxiv.org/abs/2104.12674, DOI: https://doi.org/10.1112/S1461157000000449. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12674.ConstructibleUniverse
public import PaperLib.SetTheory.InnerModel.LevyReflection
public import Mathlib.SetTheory.Cardinal.Cofinality.Club

/-!
# Reflection and Comprehension in `L` (`arxiv-2104.12674`, §6)

Formalization of Paulson §6 (`Comprehension in L`, `paper.tex` lines 2094–2634):
`ClosedUnboundedOrd`, `Reflects`, reflection combinators, `separation_of_reflects_sats`,
`@[irreducible]` internalized formulas (`emptyFm`–`ordIsoMapFm`, `lambdaFm`),
`sats_*Fm_iff`, `*_reflection`, all 13 `IsMBasic` separation axioms for `lClass`, and
`instIsMBasicLClass`. Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2104_12674
open ZFSet
universe u

/-! ### 1. The reflection relation and Kunen separation (§6.1) -/

section ReflectionRelation
/-- Closed and unbounded predicate on sets of ordinals (`Closed_Unbounded(C)`). -/
def ClosedUnboundedOrd (C : Set Ordinal.{u}) : Prop := IsClub C
/-- Definitional unfolding of `ClosedUnboundedOrd`. -/
theorem closedUnboundedOrd_def (C : Set Ordinal.{u}) : ClosedUnboundedOrd C = IsClub C := rfl
/-- Characterization of `ClosedUnboundedOrd` as order-closed and unbounded above. -/
theorem closedUnboundedOrd_iff (C : Set Ordinal.{u}) :
    ClosedUnboundedOrd C ↔ IsClosed C ∧ ¬ BddAbove C := Ordinal.isClub_iff_isClosed_and_not_bddAbove
/-- Binary intersection of closed unbounded ordinal classes is closed unbounded. -/
theorem closedUnboundedOrd_inter {C₁ C₂ : Set Ordinal.{u}}
    (h₁ : ClosedUnboundedOrd C₁) (h₂ : ClosedUnboundedOrd C₂) :
    ClosedUnboundedOrd (C₁ ∩ C₂) := by classical
  obtain ⟨hc₁, hu₁⟩ := (closedUnboundedOrd_iff C₁).mp h₁
  obtain ⟨hc₂, hu₂⟩ := (closedUnboundedOrd_iff C₂).mp h₂
  refine (closedUnboundedOrd_iff (C₁ ∩ C₂)).mpr ⟨hc₁.inter hc₂, not_bddAbove_iff.mpr fun α ↦ ?_⟩
  choose next₁ hn₁ using not_bddAbove_iff.mp hu₁; choose next₂ hn₂ using not_bddAbove_iff.mp hu₂
  let a : ℕ → Ordinal.{u} := Nat.rec (next₁ α) (fun _ p ↦ next₁ (next₂ p))
  let b : ℕ → Ordinal.{u} := fun n ↦ next₂ (a n); let γ := ⨆ n : ULift.{u} ℕ, a n.down
  have hsup : γ = ⨆ n : ULift.{u} ℕ, b n.down := le_antisymm
    (ciSup_le fun n ↦ (hn₂ _).2.le.trans (le_ciSup Ordinal.bddAbove_of_small n))
    (ciSup_le fun n ↦ (hn₁ _).2.le.trans
      (le_ciSup Ordinal.bddAbove_of_small (⟨n.down + 1⟩ : ULift.{u} ℕ)))
  refine ⟨γ, ⟨Ordinal.isClosed_iff_iSup.mp hc₁ ⟨⟨0⟩⟩ _ fun n ↦ ?_, hsup ▸
      Ordinal.isClosed_iff_iSup.mp hc₂ ⟨⟨0⟩⟩ _ fun n ↦ (hn₂ _).1⟩,
    (hn₁ α).2.trans_le (le_ciSup Ordinal.bddAbove_of_small (⟨0⟩ : ULift.{u} ℕ))⟩
  cases n.down with | zero => exact (hn₁ α).1 | succ k => exact (hn₁ (b k)).1

/-- Paulson's reflection relation `REFLECTS[P, Q]`: `P` and `Q a` agree on `lSet a` along a
closed unbounded class of ordinals. -/
def Reflects (P : ZFSet.{u} → Prop) (Q : ZFSet.{u} → ZFSet.{u} → Prop) : Prop :=
  ∃ C : Set Ordinal.{u}, ClosedUnboundedOrd C ∧
    ∀ α ∈ C, ∀ x ∈ lSet α.toZFSet, P x ↔ Q α.toZFSet x
/-- Definitional unfolding of `Reflects`. -/
theorem reflects_def (P : ZFSet.{u} → Prop) (Q : ZFSet.{u} → ZFSet.{u} → Prop) : Reflects P Q =
    (∃ C : Set Ordinal.{u}, ClosedUnboundedOrd C ∧
      ∀ α ∈ C, ∀ x ∈ lSet α.toZFSet, P x ↔ Q α.toZFSet x) := rfl
/-- Characterization of `Reflects`. -/
theorem reflects_iff_exists (P : ZFSet.{u} → Prop) (Q : ZFSet.{u} → ZFSet.{u} → Prop) :
    Reflects P Q ↔ ∃ C : Set Ordinal.{u}, ClosedUnboundedOrd C ∧
      ∀ α ∈ C, ∀ x ∈ lSet α.toZFSet, P x ↔ Q α.toZFSet x := Iff.rfl
/-- Above any ordinal `i` there exists `j > i` where `P` and `Q j` agree on `lSet j`. -/
theorem exists_gt_reflects_of_reflects {P : ZFSet.{u} → Prop} {Q : ZFSet.{u} → ZFSet.{u} → Prop}
    {i : ZFSet.{u}} (hi : i.IsOrdinal) (h : Reflects P Q) :
    ∃ j : ZFSet.{u}, j.IsOrdinal ∧ i ∈ j ∧ ∀ x ∈ lSet j, P x ↔ Q j x :=
  let ⟨C, hC, hPQ⟩ := h
  let ⟨α, hαC, hlt⟩ := not_bddAbove_iff.mp ((closedUnboundedOrd_iff C).mp hC).2 i.rank
  ⟨α.toZFSet, ZFSet.isOrdinal_toZFSet α,
    hi.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt, hPQ α hαC⟩
/-- Base case of reflection: any predicate `P` reflects to `fun _ x ↦ P x`. -/
theorem reflects_id (P : ZFSet.{u} → Prop) : Reflects P (fun _ x ↦ P x) :=
  ⟨Set.univ, IsClub.univ, fun _ _ _ _ ↦ Iff.rfl⟩
/-- Reflection is preserved by negation. -/
theorem reflects_not {P : ZFSet.{u} → Prop} {Q : ZFSet.{u} → ZFSet.{u} → Prop}
    (h : Reflects P Q) : Reflects (fun x ↦ ¬ P x) (fun a x ↦ ¬ Q a x) :=
  let ⟨C, hC, hPQ⟩ := h; ⟨C, hC, fun α hα x hx ↦ not_congr (hPQ α hα x hx)⟩
private lemma reflects_bin {op : Prop → Prop → Prop}
    (hop : ∀ {a₁ a₂ b₁ b₂ : Prop}, (a₁ ↔ b₁) → (a₂ ↔ b₂) → (op a₁ a₂ ↔ op b₁ b₂))
    {P P' : ZFSet.{u} → Prop} {Q Q' : ZFSet.{u} → ZFSet.{u} → Prop}
    (h : Reflects P Q) (h' : Reflects P' Q') :
    Reflects (fun x ↦ op (P x) (P' x)) (fun a x ↦ op (Q a x) (Q' a x)) :=
  let ⟨C₁, hC₁, h₁⟩ := h; let ⟨C₂, hC₂, h₂⟩ := h'
  ⟨C₁ ∩ C₂, closedUnboundedOrd_inter hC₁ hC₂,
    fun α hα x hx ↦ hop (h₁ α hα.1 x hx) (h₂ α hα.2 x hx)⟩
/-- Reflection is preserved by conjunction. -/
theorem reflects_and {P P' : ZFSet.{u} → Prop} {Q Q' : ZFSet.{u} → ZFSet.{u} → Prop}
    (h : Reflects P Q) (h' : Reflects P' Q') :
    Reflects (fun x ↦ P x ∧ P' x) (fun a x ↦ Q a x ∧ Q' a x) := reflects_bin and_congr h h'
/-- Reflection is preserved by biconditional equivalence. -/
theorem reflects_iff {P P' : ZFSet.{u} → Prop} {Q Q' : ZFSet.{u} → ZFSet.{u} → Prop}
    (h : Reflects P Q) (h' : Reflects P' Q') :
    Reflects (fun x ↦ P x ↔ P' x) (fun a x ↦ Q a x ↔ Q' a x) := reflects_bin iff_congr h h'
/-- Reflection is preserved by disjunction. -/
theorem reflects_or {P P' : ZFSet.{u} → Prop} {Q Q' : ZFSet.{u} → ZFSet.{u} → Prop}
    (h : Reflects P Q) (h' : Reflects P' Q') :
    Reflects (fun x ↦ P x ∨ P' x) (fun a x ↦ Q a x ∨ Q' a x) := reflects_bin or_congr h h'
/-- Reflection is preserved by implication. -/
theorem reflects_implies {P P' : ZFSet.{u} → Prop} {Q Q' : ZFSet.{u} → ZFSet.{u} → Prop}
    (h : Reflects P Q) (h' : Reflects P' Q') :
    Reflects (fun x ↦ P x → P' x) (fun a x ↦ Q a x → Q' a x) := reflects_bin imp_congr h h'

private lemma closedUnboundedOrd_isSuccLimit :
    ClosedUnboundedOrd {α : Ordinal.{u} | Order.IsSuccLimit α} := by
  refine (closedUnboundedOrd_iff _).mpr ⟨Ordinal.isClosed_iff_iSup.mpr fun {ι} _ f hf ↦ ?_,
      not_bddAbove_iff.mpr fun β ↦ ?_⟩
  · let i₀ : ι := Classical.arbitrary ι; dsimp only [Set.mem_ofPred_eq] at hf ⊢
    rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
    refine ⟨fun h0 ↦ (hf i₀).ne_bot (le_antisymm
        ((le_ciSup Ordinal.bddAbove_of_small i₀).trans_eq h0) zero_le), fun b hb ↦ ?_⟩
    obtain ⟨i, hi⟩ := (lt_ciSup_iff Ordinal.bddAbove_of_small).mp hb
    obtain ⟨c, hbc, hci⟩ := (Order.isSuccPrelimit_iff_forall_lt_nonempty_Ioo.mp
      (Ordinal.isSuccLimit_iff.mp (hf i)).2) b hi
    exact ⟨c, hbc, hci.trans_le (le_ciSup Ordinal.bddAbove_of_small i)⟩
  · let g : ℕ → Ordinal.{u} := fun n ↦ β + 1 + n
    have hbdd : BddAbove (Set.range g) := Ordinal.bddAbove_of_small
    refine ⟨⨆ n : ℕ, g n, ?_, (Order.lt_add_one_iff.mpr le_rfl).trans_le
      (show β + 1 = g 0 by simp [g] ▸ le_ciSup hbdd 0)⟩
    dsimp only [Set.mem_ofPred_eq]
    rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
    refine ⟨(zero_le.trans_lt ((Order.lt_succ 0).trans_le (le_trans (by simp [g])
      (le_ciSup hbdd 0)))).ne', fun b hb ↦ ?_⟩
    obtain ⟨m, hm⟩ := (lt_ciSup_iff hbdd).mp hb
    exact ⟨g m, hm, (strictMono_nat_of_lt_succ (fun n ↦ by simp [g, add_assoc])
      (Nat.lt_succ_self m)).trans_le (le_ciSup hbdd (m + 1))⟩
private lemma closedUnboundedOrd_skolem (F : ZFSet.{u} → Ordinal.{u}) :
    ClosedUnboundedOrd {α : Ordinal.{u} | ∀ x ∈ lSet α.toZFSet, F x ≤ α} := by
  refine (closedUnboundedOrd_iff _).mpr ⟨Ordinal.isClosed_iff_iSup.mpr fun {ι} _ f hf x hx ↦ ?_,
      not_bddAbove_iff.mpr fun β ↦ ?_⟩
  · rw [lSet_toZFSet_eq_constructible] at hx
    obtain ⟨i, hi⟩ := ZFSet.isCumulativeFiltration_constructible.mem_iSup_iff.mp hx
    rw [← lSet_toZFSet_eq_constructible] at hi
    exact (hf i x hi).trans (le_ciSup Ordinal.bddAbove_of_small i)
  · let g : ℕ → Ordinal.{u} := Nat.rec (β + 1) fun _ ξ ↦
      max (ξ + 1) (⨆ x : (lSet ξ.toZFSet : Set ZFSet.{u}), F x.1)
    refine ⟨⨆ n : ULift.{u} ℕ, g n.down, fun x hx ↦ ?_, (Order.lt_succ β).trans_le
      (le_ciSup (f := fun k : ULift.{u} ℕ ↦ g k.down) Ordinal.bddAbove_of_small ⟨0⟩)⟩
    obtain ⟨⟨n⟩, hn⟩ := ZFSet.isCumulativeFiltration_constructible.mem_iSup_iff.mp
      (lSet_toZFSet_eq_constructible _ ▸ hx)
    have : Small.{u} (lSet (g n).toZFSet : Set ZFSet.{u}) := ZFSet.small_coe _
    exact (le_ciSup Ordinal.bddAbove_of_small (⟨x, lSet_toZFSet_eq_constructible (g n) ▸ hn⟩ :
      (lSet (g n).toZFSet : Set ZFSet.{u}))).trans ((le_max_right (g n + 1) _).trans
      (le_ciSup (f := fun k : ULift.{u} ℕ ↦ g k.down) Ordinal.bddAbove_of_small ⟨n + 1⟩))

/-- Reflection for existential quantification over `lClass`. -/
theorem reflects_exists {P : ZFSet.{u} → ZFSet.{u} → Prop}
    {Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (h : Reflects (fun x ↦ P (pairFst x) (pairSnd x))
      (fun a x ↦ Q a (pairFst x) (pairSnd x))) :
    Reflects (fun x ↦ ∃ z ∈ lClass, P x z) (fun a x ↦ ∃ z ∈ lSet a, Q a x z) := by classical
  obtain ⟨C₀, hC₀, hPQ₀⟩ := h
  let F : ZFSet.{u} → Ordinal.{u} := fun x ↦
    if ∃ z ∈ lClass, P x z then sInf {β : Ordinal.{u} | ∃ z ∈ lSet β.toZFSet, P x z} else 0
  refine ⟨C₀ ∩ ({α : Ordinal.{u} | Order.IsSuccLimit α} ∩
      {α : Ordinal.{u} | ∀ x ∈ lSet α.toZFSet, F x ≤ α}), closedUnboundedOrd_inter hC₀
    (closedUnboundedOrd_inter closedUnboundedOrd_isSuccLimit (closedUnboundedOrd_skolem F)), ?_⟩
  rintro α ⟨hα₀, hlim, hsk⟩ x hx
  have hlimOrd : isLimitOrd α.toZFSet := isLimitOrd_iff_isSuccLimit.mpr
    ⟨ZFSet.isOrdinal_toZFSet α, (Ordinal.rank_toZFSet α).symm ▸ hlim⟩
  have hmem {z} (hzα : z ∈ lSet α.toZFSet) := by
    have heq := hPQ₀ α hα₀ (pair x z) (pair_mem_lSet_of_limit hlimOrd hx hzα)
    dsimp only at heq; rwa [pairFst_pair, pairSnd_pair] at heq
  refine ⟨fun ⟨z₀, ⟨i, hi, hzi⟩, hP₀⟩ ↦ ?_, fun ⟨z, hzα, hQ⟩ ↦
    ⟨z, ⟨α.toZFSet, ZFSet.isOrdinal_toZFSet α, hzα⟩, (hmem hzα).mpr hQ⟩⟩
  obtain ⟨z, hzF, hP⟩ : ∃ z ∈ lSet (F x).toZFSet, P x z := by
    simpa [F, show ∃ z ∈ lClass, P x z from ⟨z₀, ⟨i, hi, hzi⟩, hP₀⟩] using
      csInf_mem (⟨i.rank, z₀, hi.toZFSet_rank_eq.symm ▸ hzi, hP₀⟩ :
        ({β : Ordinal.{u} | ∃ z ∈ lSet β.toZFSet, P x z}).Nonempty)
  have hzα := lSet_mono (Ordinal.toZFSet_subset_toZFSet_iff.mpr (hsk x hx)) hzF
  exact ⟨z, hzα, (hmem hzα).mp hP⟩
/-- Reflection for universal quantification over `lClass`. -/
theorem reflects_forall {P : ZFSet.{u} → ZFSet.{u} → Prop}
    {Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (h : Reflects (fun x ↦ P (pairFst x) (pairSnd x))
      (fun a x ↦ Q a (pairFst x) (pairSnd x))) :
    Reflects (fun x ↦ ∀ z ∈ lClass, P x z) (fun a x ↦ ∀ z ∈ lSet a, Q a x z) := by
  obtain ⟨C, hC, hPQ⟩ := reflects_not (reflects_exists (P := fun x z ↦ ¬ P x z)
    (Q := fun a x z ↦ ¬ Q a x z) (reflects_not h))
  exact ⟨C, hC, fun α hα x hx ↦ by have h1 := hPQ α hα x hx; push Not at h1; exact h1⟩

private lemma exists_lSet_of_list_mem_lClass : ∀ {l : List ZFSet.{u}},
    (∀ a ∈ l, a ∈ lClass) → ∃ i : ZFSet.{u}, i.IsOrdinal ∧ ∀ a ∈ l, a ∈ lSet i
  | [], _ => ⟨∅, ZFSet.isOrdinal_empty, fun _ ha ↦ (List.not_mem_nil ha).elim⟩
  | a :: as, h => by
    obtain ⟨i₁, hi₁, ha₁⟩ := mem_lClass_iff.mp (h a (by simp))
    obtain ⟨i₂, hi₂, has⟩ :=
      exists_lSet_of_list_mem_lClass fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    let M := (max i₁.rank i₂.rank).toZFSet
    have h₁ : i₁ ⊆ M := (congrArg (· ⊆ M) hi₁.toZFSet_rank_eq).mp
      (Ordinal.toZFSet_subset_toZFSet_iff.mpr (le_max_left _ _))
    have h₂ : i₂ ⊆ M := (congrArg (· ⊆ M) hi₂.toZFSet_rank_eq).mp
      (Ordinal.toZFSet_subset_toZFSet_iff.mpr (le_max_right _ _))
    exact ⟨M, ZFSet.isOrdinal_toZFSet _, fun b hb ↦ (List.mem_cons.mp hb).elim
      (· ▸ lSet_mono h₁ ha₁) fun hbas ↦ lSet_mono h₂ (has b hbas)⟩
/-- Kunen's separation theorem from reflection and satisfaction (`§6.1`). -/
theorem separation_of_reflects_sats {P : ZFSet.{u} → Prop} {Q : ZFSet.{u} → ZFSet.{u} → Prop}
    (hRefl : Reflects P Q) (params : List ZFSet.{u}) (hparams : ∀ a ∈ params, a ∈ lClass)
    (hSat : ∀ j : ZFSet.{u}, j.IsOrdinal → (∀ a ∈ params, a ∈ lSet j) →
      ∃ p ∈ zfFormula, ∃ env ∈ zfList (lSet j),
        ∀ x ∈ lSet j, Q j x ↔ zfSats (lSet j) p (zfCons x env)) : SeparationAx lClass P := by
  intro z hzL
  obtain ⟨i₀, hi₀, hi₀_mem⟩ := exists_lSet_of_list_mem_lClass (l := z :: params) fun a ha ↦
    (List.mem_cons.mp ha).elim (· ▸ hzL) (hparams a)
  obtain ⟨j, hj, hi₀j, hrefl⟩ := exists_gt_reflects_of_reflects hi₀ hRefl
  have hsub := hj.isTransitive.subset_of_mem hi₀j; have hzj := lSet_mono hsub (hi₀_mem z (by simp))
  obtain ⟨p, hp, env, henv, hiff⟩ := hSat j hj fun a ha ↦ lSet_mono hsub (hi₀_mem a (by simp [ha]))
  refine ⟨z ∩ (lSet j).sep (Q j), ⟨zfSucc j, ZFSet.isOrdinal_succ hj, (lSet_succ hj).symm ▸
    inter_mem_dPow ((lSet_succ hj) ▸ lSet_mono (fun _ hw ↦ mem_zfSucc_iff.mpr (Or.inr hw)) hzj)
      (sep_mem_dPow_of_sats hp henv hiff)⟩, fun x _ ↦ ?_⟩
  rw [ZFSet.mem_inter, ZFSet.mem_sep]
  exact ⟨fun ⟨hxz, hxL, hQ⟩ ↦ ⟨hxz, (hrefl x hxL).mpr hQ⟩, fun ⟨hxz, hPx⟩ ↦
    have hxL := (isTransitive_lSet j).mem_trans hxz hzj; ⟨hxz, hxL, (hrefl x hxL).mp hPx⟩⟩

end ReflectionRelation

/-! ### 2. De Bruijn variable shifting, synthesis rules, and basic bridges (§6.5) -/

section WithIrreducibleFormula

attribute [local irreducible] zfMember zfEqual zfNand zfForall zfNeg zfAnd zfOr zfImplies zfIff
  zfExists

private lemma zfSucc_mem_omega {x : ZFSet.{u}} (hx : x ∈ omega) : zfSucc x ∈ omega := by
  obtain ⟨k, rfl⟩ := mem_omega_iff_exists_zfNat.mp hx; rw [zfSucc_zfNat]; exact zfNat_mem_omega _
/-- Shift a de Bruijn index `x` by `n` enclosing quantifiers (`succ^[n] x`). -/
def shiftVar (n : ℕ) (x : ZFSet.{u}) : ZFSet.{u} := zfSucc^[n] x
private lemma shiftVar_succ (n : ℕ) (x : ZFSet.{u}) :
    shiftVar (n + 1) x = zfSucc (shiftVar n x) := Function.iterate_succ_apply' zfSucc n x
private lemma shiftVar_mem_omega {n : ℕ} {x : ZFSet.{u}} (hx : x ∈ omega) :
    shiftVar n x ∈ omega := by
  induction n with | zero => exact hx | succ k ih => rw [shiftVar_succ]; exact zfSucc_mem_omega ih
/-- Zero-index lookup in a non-empty environment (`nth(0, Cons(a, l)) = a`). -/
theorem zfNth_cons_zero (a l : ZFSet.{u}) : zfNth ∅ (zfCons a l) = a := zfNth_zero_zfCons a l
/-- Successor-index lookup in a non-empty environment (`nth(succ(n), Cons(a, l)) = nth(n, l)`). -/
theorem zfNth_cons_succ {n : ZFSet.{u}} (hn : n ∈ omega) (a l : ZFSet.{u}) :
    zfNth (zfSucc n) (zfCons a l) = zfNth n l := by
  obtain ⟨k, rfl⟩ := mem_omega_iff_exists_zfNat.mp hn; exact zfNth_succ_zfCons k a l
/-- Synthesis rule for conjunction `zfAnd p q`. -/
theorem sats_and_rule {A p q env : ZFSet.{u}} {P Q : Prop} (hp : p ∈ zfFormula)
    (hq : q ∈ zfFormula) (henv : env ∈ zfList A) (hP : P ↔ zfSats A p env)
    (hQ : Q ↔ zfSats A q env) : (P ∧ Q) ↔ zfSats A (zfAnd p q) env :=
  (and_congr hP hQ).trans (sats_and_iff hp hq henv).symm
/-- Synthesis rule for universal quantification `zfForall p`. -/
theorem sats_forall_rule {A p env : ZFSet.{u}} {P : ZFSet.{u} → Prop} (hp : p ∈ zfFormula)
    (henv : env ∈ zfList A) (hP : ∀ x ∈ A, P x ↔ zfSats A p (zfCons x env)) :
    (∀ x ∈ A, P x) ↔ zfSats A (zfForall p) env :=
  (forall₂_congr hP).trans (sats_forall_iff hp henv).symm
/-- Synthesis rule for existential quantification `zfExists p`. -/
theorem sats_exists_rule {A p env : ZFSet.{u}} {P : ZFSet.{u} → Prop} (hp : p ∈ zfFormula)
    (henv : env ∈ zfList A) (hP : ∀ x ∈ A, P x ↔ zfSats A p (zfCons x env)) :
    (∃ x ∈ A, P x) ↔ zfSats A (zfExists p) env :=
  (exists_congr fun x ↦ and_congr_right fun hx ↦ hP x hx).trans (sats_exists_iff hp henv).symm
private lemma sats_iff_rule {A p q env : ZFSet.{u}} {P Q : Prop} (hp : p ∈ zfFormula)
    (hq : q ∈ zfFormula) (henv : env ∈ zfList A) (hP : P ↔ zfSats A p env)
    (hQ : Q ↔ zfSats A q env) :
    (P ↔ Q) ↔ zfSats A (zfIff p q) env := (iff_congr hP hQ).trans (sats_iff_iff hp hq henv).symm

section
variable {x p : ZFSet.{u}}
private lemma nM (k : ℕ) : zfNat.{u} k ∈ omega := zfNat_mem_omega k
private lemma sM (n : ℕ) (hx : x ∈ omega) : shiftVar n x ∈ omega := shiftVar_mem_omega hx
private lemma cM {A a e : ZFSet.{u}} (ha : a ∈ A) (he : e ∈ zfList A) : zfCons a e ∈ zfList A :=
  zfCons_mem_zfList_iff.mpr ⟨ha, he⟩
private lemma cM3 {A x a b : ZFSet.{u}} (hx : x ∈ A) (ha : a ∈ A) (hb : b ∈ A) :
    zfCons x (zfCons a (zfCons b zfNil)) ∈ zfList A := cM hx (cM ha (cM hb (zfNil_mem_zfList _)))
private lemma memF {x y : ZFSet.{u}} (hx : x ∈ omega) (hy : y ∈ omega) :
    zfMember x y ∈ zfFormula := zfMember_mem_zfFormula hx hy
private lemma iffF {p q : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    zfIff p q ∈ zfFormula := zfIff_mem_zfFormula hp hq
private lemma allF (hp : p ∈ zfFormula) : zfForall p ∈ zfFormula := zfForall_mem_zfFormula hp
private lemma exF (hp : p ∈ zfFormula) : zfExists p ∈ zfFormula := zfExists_mem_zfFormula hp
private lemma mem_coe_iff {A x : ZFSet.{u}} : x ∈ (A : ZFClass.{u}) ↔ x ∈ A := Iff.rfl
private lemma empM : (∅ : ZFSet.{u}) ∈ omega := zfNat_zero ▸ nM 0
end

section
variable {a l : ZFSet.{u}}
private lemma nth0 : zfNth (zfNat 0) (zfCons a l) = a := by rw [zfNat_zero, zfNth_cons_zero]
private lemma nthS (i : ℕ) : zfNth (zfNat (i + 1)) (zfCons a l) = zfNth (zfNat i) l := by
  rw [← zfSucc_zfNat, zfNth_cons_succ (nM i)]
private lemma nth1 : zfNth (zfNat 1) (zfCons a l) = zfNth (zfNat 0) l := nthS 0
private lemma nth2 : zfNth (zfNat 2) (zfCons a l) = zfNth (zfNat 1) l := nthS 1
private lemma nth3 : zfNth (zfNat 3) (zfCons a l) = zfNth (zfNat 2) l := nthS 2
private lemma nth4 : zfNth (zfNat 4) (zfCons a l) = zfNth (zfNat 3) l := nthS 3
private lemma nth5 : zfNth (zfNat 5) (zfCons a l) = zfNth (zfNat 4) l := nthS 4
private lemma nth6 : zfNth (zfNat 6) (zfCons a l) = zfNth (zfNat 5) l := nthS 5
private lemma shS (n : ℕ) {x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar (n + 1) x) (zfCons a l) = zfNth (shiftVar n x) l := by
  rw [shiftVar_succ]; exact zfNth_cons_succ (sM n hx) a l
private lemma sh1 {x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar 1 x) (zfCons a l) = zfNth x l := zfNth_cons_succ hx a l
private lemma sh2 {x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar 2 x) (zfCons a l) = zfNth (shiftVar 1 x) l := shS 1 hx
private lemma sh3 {x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar 3 x) (zfCons a l) = zfNth (shiftVar 2 x) l := shS 2 hx
private lemma sh4 {x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar 4 x) (zfCons a l) = zfNth (shiftVar 3 x) l := shS 3 hx
private lemma sh5 {x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar 5 x) (zfCons a l) = zfNth (shiftVar 4 x) l := shS 4 hx
private lemma sh6 {x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar 6 x) (zfCons a l) = zfNth (shiftVar 5 x) l := shS 5 hx
private lemma sh7 {x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar 7 x) (zfCons a l) = zfNth (shiftVar 6 x) l := shS 6 hx
end

attribute [local simp] nM sM empM mem_coe_iff nth0 nth1 nth2 nth3 nth4 nth5 nth6
  sh1 sh2 sh3 sh4 sh5 sh6 sh7
private theorem and_congr_ctx {a b c d : Prop} (h₁ : a ↔ c) (h₂ : c → (b ↔ d)) :
    (a ∧ b) ↔ (c ∧ d) :=
  ⟨fun ⟨ha, hb⟩ ↦ ⟨h₁.mp ha, (h₂ (h₁.mp ha)).mp hb⟩, fun ⟨hc, hd⟩ ↦ ⟨h₁.mpr hc, (h₂ hc).mpr hd⟩⟩
attribute [local congr] and_congr_ctx

private lemma sats_forall2_rule {A p env : ZFSet.{u}} {P : ZFSet.{u} → ZFSet.{u} → Prop}
    (hp : p ∈ zfFormula) (henv : env ∈ zfList A)
    (hP : ∀ a ∈ A, ∀ b ∈ A, P a b ↔ zfSats A p (zfCons b (zfCons a env))) :
    (∀ a ∈ A, ∀ b ∈ A, P a b) ↔ zfSats A (zfForall (zfForall p)) env :=
  sats_forall_rule (allF hp) henv fun a ha ↦ sats_forall_rule hp (cM ha henv) (hP a ha)
private lemma sats_forall7_rule {A p env : ZFSet.{u}}
    {P : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hp : p ∈ zfFormula) (henv : env ∈ zfList A)
    (hP : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, ∀ e ∈ A, ∀ f ∈ A, ∀ g ∈ A, P a b c d e f g ↔
      zfSats A p (zfCons g (zfCons f (zfCons e (zfCons d (zfCons c (zfCons b (zfCons a env)))))))) :
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, ∀ e ∈ A, ∀ f ∈ A, ∀ g ∈ A, P a b c d e f g) ↔
      zfSats A (zfForall (zfForall (zfForall (zfForall (zfForall (zfForall (zfForall p))))))) env :=
  sats_forall_rule (allF (allF (allF (allF (allF (allF hp)))))) henv fun a ha ↦ sats_forall2_rule
    (allF (allF (allF (allF hp)))) (cM ha henv) fun b hb c hc ↦ sats_forall2_rule (allF (allF hp))
    (cM hc (cM hb (cM ha henv))) fun d hd e he ↦ sats_forall2_rule hp
    (cM he (cM hd (cM hc (cM hb (cM ha henv))))) (hP a ha b hb c hc d hd e he)
private lemma sats_exists3_rule {A p env : ZFSet.{u}} {P : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hp : p ∈ zfFormula) (henv : env ∈ zfList A)
    (hP : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, P a b c ↔ zfSats A p (zfCons c (zfCons b (zfCons a env)))) :
    (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, P a b c) ↔ zfSats A (zfExists (zfExists (zfExists p))) env :=
  sats_exists_rule (exF (exF hp)) henv fun a ha ↦ sats_exists_rule (exF hp) (cM ha henv)
    fun b hb ↦ sats_exists_rule hp (cM hb (cM ha henv)) (hP a ha b hb)
private lemma sats_forall_iff_mem_rule {A p env z : ZFSet.{u}} {P : ZFSet.{u} → Prop}
    (hp : p ∈ zfFormula) (hz : z ∈ omega) (henv : env ∈ zfList A)
    (hP : ∀ x ∈ A, P x ↔ zfSats A p (zfCons x env)) : (∀ x ∈ A, x ∈ zfNth z env ↔ P x) ↔
      zfSats A (zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 z)) p)) env :=
  sats_forall_rule (iffF (memF (nM 0) (sM 1 hz)) hp) henv fun x hx ↦
    sats_iff_rule (memF (nM 0) (sM 1 hz)) hp (cM hx henv) (by simp [hz, henv, hx]) (hP x hx)

private lemma zfNth_mem_of_mem_zfLength {A env x : ZFSet.{u}}
    (hx : x ∈ zfLength env) (henv : env ∈ zfList A) : zfNth x env ∈ A := by
  obtain ⟨xs, hxs, rfl⟩ := mem_zfList_iff_exists_list.mp henv
  rw [zfLength_toZFList] at hx; obtain ⟨k, hk, rfl⟩ := mem_zfNat_iff.mp hx
  exact zfNth_mem_of_lt hxs hk
private lemma ball_congr_of_trans {A a : ZFSet.{u}} (hA : A.IsTransitive) (ha : a ∈ A)
    {P Q : ZFSet.{u} → Prop} (hPQ : ∀ x ∈ A, P x ↔ Q x) :
    (∀ x ∈ (A : ZFClass.{u}), x ∈ a → P x) ↔ ∀ x ∈ a, Q x :=
  ⟨fun h x hx ↦ (hPQ x (hA.mem_trans hx ha)).mp (h x (hA.mem_trans hx ha) hx),
    fun h x hxA hx ↦ (hPQ x hxA).mpr (h x hx)⟩
private lemma isSubset_abs_of_isTransitive {A a b : ZFSet.{u}} (hA : A.IsTransitive) (ha : a ∈ A) :
    isSubset (A : ZFClass.{u}) a b ↔ a ⊆ b :=
  ⟨fun h _ hxa ↦ h _ (hA.mem_trans hxa ha) hxa, fun h _ _ hxa ↦ h hxa⟩
private lemma isTransitiveSet_abs_of_isTransitive {A a : ZFSet.{u}} (hA : A.IsTransitive)
    (ha : a ∈ A) : isTransitiveSet (A : ZFClass.{u}) a ↔ a.IsTransitive :=
  ball_congr_of_trans hA ha fun _ hx ↦ isSubset_abs_of_isTransitive hA hx
private lemma isOrdinal_abs_of_isTransitive {A a : ZFSet.{u}} (hA : A.IsTransitive) (ha : a ∈ A) :
    isOrdinal (A : ZFClass.{u}) a ↔ a.IsOrdinal := by
  rw [isOrdinal_def, isTransitiveSet_abs_of_isTransitive hA ha,
    ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  exact and_congr_right fun _ ↦
    ball_congr_of_trans hA ha fun _ hx ↦ isTransitiveSet_abs_of_isTransitive hA hx
/-- Relativized satisfaction of `subsetFm` on a transitive set. -/
theorem sats_subsetFm_rel_iff {A env x y : ZFSet.{u}} (hx : x ∈ zfLength env)
    (hy : y ∈ omega) (henv : env ∈ zfList A) (hA : A.IsTransitive) :
    zfSats A (subsetFm x y) env ↔ isSubset (A : ZFClass.{u}) (zfNth x env) (zfNth y env) :=
  (sats_subsetFm_iff hx hy henv hA).trans
    (isSubset_abs_of_isTransitive hA (zfNth_mem_of_mem_zfLength hx henv)).symm
/-- Relativized satisfaction of `transsetFm` on a transitive set. -/
theorem sats_transsetFm_rel_iff {A env x : ZFSet.{u}} (hx : x ∈ zfLength env)
    (henv : env ∈ zfList A) (hA : A.IsTransitive) :
    zfSats A (transsetFm x) env ↔ isTransitiveSet (A : ZFClass.{u}) (zfNth x env) :=
  (sats_transsetFm_iff hx henv hA).trans
    (isTransitiveSet_abs_of_isTransitive hA (zfNth_mem_of_mem_zfLength hx henv)).symm
/-- Relativized satisfaction of `ordinalFm` on a transitive set. -/
theorem sats_ordinalFm_rel_iff {A env x : ZFSet.{u}} (hx : x ∈ zfLength env)
    (henv : env ∈ zfList A) (hA : A.IsTransitive) :
    zfSats A (ordinalFm x) env ↔ isOrdinal (A : ZFClass.{u}) (zfNth x env) :=
  (sats_ordinalFm_iff hx henv hA).trans
    (isOrdinal_abs_of_isTransitive hA (zfNth_mem_of_mem_zfLength hx henv)).symm

section
variable {f : ZFSet.{u} → ZFSet.{u}} {P : ZFSet.{u} → ZFSet.{u} → Prop}
  {Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
private lemma refl_iff_mem (h : Reflects (fun x ↦ P x.pairFst x.pairSnd)
    (fun i x ↦ Q i x.pairFst x.pairSnd)) : Reflects (fun x ↦ ∀ z ∈ lClass, z ∈ f x ↔ P x z)
    (fun i x ↦ ∀ z ∈ lSet i, z ∈ f x ↔ Q i x z) := reflects_forall (reflects_iff (reflects_id _) h)
private lemma refl_ex_mem (h : Reflects (fun x ↦ P x.pairFst x.pairSnd)
    (fun i x ↦ Q i x.pairFst x.pairSnd)) : Reflects (fun x ↦ ∃ z ∈ lClass, z ∈ f x ∧ P x z)
    (fun i x ↦ ∃ z ∈ lSet i, z ∈ f x ∧ Q i x z) := reflects_exists (reflects_and (reflects_id _) h)
private lemma refl_all_mem (h : Reflects (fun x ↦ P x.pairFst x.pairSnd)
    (fun i x ↦ Q i x.pairFst x.pairSnd)) : Reflects (fun x ↦ ∀ z ∈ lClass, z ∈ f x → P x z)
      (fun i x ↦ ∀ z ∈ lSet i, z ∈ f x → Q i x z) :=
  reflects_forall (reflects_implies (reflects_id _) h)
end
/-- Reflection theorem for `isSubset`. -/
theorem isSubset_reflection (f g : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isSubset lClass (f x) (g x))
      (fun i x ↦ isSubset (lSet i : ZFClass.{u}) (f x) (g x)) := reflects_forall (reflects_id _)
/-- Reflection theorem for `isTransitiveSet`. -/
theorem isTransitiveSet_reflection (f : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isTransitiveSet lClass (f x))
      (fun i x ↦ isTransitiveSet (lSet i : ZFClass.{u}) (f x)) :=
  refl_all_mem (isSubset_reflection _ _)
/-- Reflection theorem for `isOrdinal`. -/
theorem isOrdinal_reflection (f : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isOrdinal lClass (f x))
      (fun i x ↦ isOrdinal (lSet i : ZFClass.{u}) (f x)) := by
  simp only [isOrdinal_def]
  exact reflects_and (isTransitiveSet_reflection f) (refl_all_mem (isTransitiveSet_reflection _))

section
variable {A a b c env : ZFSet.{u}}
private lemma mem_omega_of_mem_zfLength {x : ZFSet.{u}} (hx : x ∈ zfLength env)
    (henv : env ∈ zfList A) : x ∈ omega := by
  obtain ⟨xs, _, rfl⟩ := mem_zfList_iff_exists_list.mp henv
  rw [zfLength_toZFList] at hx; obtain ⟨k, _, rfl⟩ := mem_zfNat_iff.mp hx; exact nM k
private lemma zero_mem_zfLength_cons (henv : env ∈ zfList A) :
    zfNat.{u} 0 ∈ zfLength (zfCons a env) := by
  obtain ⟨xs, _, rfl⟩ := mem_zfList_iff_exists_list.mp henv
  rw [← toZFList_cons, zfLength_toZFList, List.length_cons, zfNat_mem_iff_lt]; omega
private lemma one_mem_zfLength_cons2 (henv : env ∈ zfList A) :
    zfNat.{u} 1 ∈ zfLength (zfCons b (zfCons a env)) := by
  obtain ⟨xs, _, rfl⟩ := mem_zfList_iff_exists_list.mp henv
  rw [← toZFList_cons, ← toZFList_cons, zfLength_toZFList]; simp [zfNat_mem_iff_lt]
private lemma two_mem_zfLength_cons3 (henv : env ∈ zfList A) :
    zfNat.{u} 2 ∈ zfLength (zfCons c (zfCons b (zfCons a env))) := by
  obtain ⟨xs, _, rfl⟩ := mem_zfList_iff_exists_list.mp henv
  rw [← toZFList_cons, ← toZFList_cons, ← toZFList_cons, zfLength_toZFList]; simp [zfNat_mem_iff_lt]
end

private lemma existsUnique_mem_iff {M : ZFClass.{u}} {P : ZFSet.{u} → Prop} :
    (∃! y, y ∈ M ∧ P y) ↔ ∃ y ∈ M, P y ∧ ∀ y' ∈ M, P y' → y' = y :=
  ⟨fun ⟨y, ⟨hyM, hPy⟩, hu⟩ ↦ ⟨y, hyM, hPy, fun y' hy'M hPy' ↦ hu y' ⟨hy'M, hPy'⟩⟩,
    fun ⟨y, hyM, hPy, hall⟩ ↦ ⟨y, ⟨hyM, hPy⟩, fun y' ⟨hy'M, hPy'⟩ ↦ hall y' hy'M hPy'⟩⟩
private lemma existsUnique_mem_set_iff {A : ZFSet.{u}} {P : ZFSet.{u} → Prop} :
    (∃! y, y ∈ A ∧ P y) ↔ ∃ y ∈ A, P y ∧ ∀ y' ∈ A, P y' → y' = y :=
  existsUnique_mem_iff (M := (A : ZFClass.{u}))
private lemma reflects_existsUnique {P : ZFSet.{u} → ZFSet.{u} → Prop}
    {Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} (h : ∀ f g : ZFSet.{u} → ZFSet.{u},
      Reflects (fun x ↦ P (f x) (g x)) (fun a x ↦ Q a (f x) (g x))) :
    Reflects (fun x ↦ ∃! y, y ∈ lClass ∧ P x y) (fun a x ↦ ∃! y, y ∈ lSet a ∧ Q a x y) := by
  simp only [existsUnique_mem_iff, existsUnique_mem_set_iff]
  exact reflects_exists (reflects_and (h _ _) (reflects_forall
    (P := fun z y' ↦ P z.pairFst y' → y' = z.pairSnd)
    (Q := fun a z y' ↦ Q a z.pairFst y' → y' = z.pairSnd)
    (reflects_implies (h _ _) (reflects_id _))))

/-! ### 3. Internalized set-theoretic formulae and reflection theorems (§6.2–§6.3) -/

section
variable {M : ZFClass.{u}} {A B Z a b n p r s x y z : ZFSet.{u}}
private lemma isEmpty_iff' : isEmpty M z ↔ ∀ x ∈ M, ¬ (x ∈ z) := Iff.rfl
private lemma isUpair_iff' : isUpair M a b z ↔ a ∈ z ∧ b ∈ z ∧ ∀ x ∈ M, x ∈ z → x = a ∨ x = b :=
  Iff.rfl
private lemma isPair_iff' : isPair M a b z ↔
    ∃ x ∈ M, isUpair M a a x ∧ ∃ y ∈ M, isUpair M a b y ∧ isUpair M x y z := Iff.rfl
private lemma isUnion_iff' : isUnion M a b z ↔ ∀ x ∈ M, x ∈ z ↔ x ∈ a ∨ x ∈ b := Iff.rfl
private lemma isBigUnion_iff' :
    isBigUnion M A z ↔ ∀ x ∈ M, x ∈ z ↔ ∃ y ∈ M, y ∈ A ∧ x ∈ y := Iff.rfl
private lemma isCartProd_iff' : isCartProd M A B z ↔
    ∀ u ∈ M, u ∈ z ↔ ∃ x ∈ M, x ∈ A ∧ ∃ y ∈ M, y ∈ B ∧ isPair M x y u := Iff.rfl
private lemma isImage_iff' : isImage M r A z ↔
    ∀ y ∈ M, y ∈ z ↔ ∃ p ∈ M, p ∈ r ∧ ∃ x ∈ M, x ∈ A ∧ isPair M x y p := Iff.rfl
private lemma isConverse_iff' : isConverse M r z ↔ ∀ z' ∈ M, z' ∈ z ↔
    ∃ p ∈ M, p ∈ r ∧ ∃ x ∈ M, ∃ y ∈ M, isPair M x y p ∧ isPair M y x z' := Iff.rfl
private lemma isPreImage_iff' : isPreImage M r A z ↔
    ∀ x ∈ M, x ∈ z ↔ ∃ p ∈ M, p ∈ r ∧ ∃ y ∈ M, y ∈ A ∧ isPair M x y p := Iff.rfl
private lemma isDomain_iff' :
    isDomain M r z ↔ ∀ x ∈ M, x ∈ z ↔ ∃ w ∈ M, w ∈ r ∧ ∃ y ∈ M, isPair M x y w := Iff.rfl
private lemma isRange_iff' :
    isRange M r z ↔ ∀ y ∈ M, y ∈ z ↔ ∃ w ∈ M, w ∈ r ∧ ∃ x ∈ M, isPair M x y w := Iff.rfl
private lemma isRestriction_iff' : isRestriction M r A z ↔
    ∀ p ∈ M, p ∈ z ↔ p ∈ r ∧ ∃ x ∈ M, x ∈ A ∧ ∃ y ∈ M, isPair M x y p := Iff.rfl
private lemma isComposition_iff' : isComposition M r s z ↔ ∀ xz ∈ M, xz ∈ z ↔ ∃ x ∈ M, ∃ y ∈ M,
    ∃ z' ∈ M, ∃ xy ∈ M, ∃ yz ∈ M, isPair M x z' xz ∧ isPair M x y xy ∧
      isPair M y z' yz ∧ xy ∈ s ∧ yz ∈ r := Iff.rfl
private lemma isSuccessor_iff' :
    isSuccessor M a z ↔ ∃ sa ∈ M, isUpair M a a sa ∧ isUnion M a sa z := Iff.rfl
private lemma isNumber1_iff' : isNumber1 M z ↔ ∃ e ∈ M, isEmpty M e ∧ isSuccessor M e z := Iff.rfl
private lemma isInl_iff' : isInl M a z ↔ ∃ e ∈ M, isEmpty M e ∧ isPair M e a z := Iff.rfl
private lemma isInr_iff' : isInr M b z ↔ ∃ o ∈ M, isNumber1 M o ∧ isPair M o b z := Iff.rfl
private lemma isSum_iff' : isSum M A B Z ↔
    ∀ z ∈ M, z ∈ Z ↔ (∃ a ∈ M, a ∈ A ∧ isInl M a z) ∨ (∃ b ∈ M, b ∈ B ∧ isInr M b z) := Iff.rfl
private lemma isMemrel_iff' : isMemrel M A z ↔
    ∀ p ∈ M, p ∈ z ↔ ∃ x ∈ M, x ∈ A ∧ ∃ y ∈ M, y ∈ A ∧ isPair M x y p ∧ x ∈ y := Iff.rfl
private lemma isFunApply_iff' {f : ZFSet.{u}} : isFunApply M f x y ↔
    ∃ xs ∈ M, ∃ fxs ∈ M, isUpair M x x xs ∧ isImage M f xs fxs ∧ isBigUnion M fxs y := Iff.rfl
private lemma isTypedFunction_iff' {f : ZFSet.{u}} : isTypedFunction M A B f ↔
    (∀ p ∈ M, p ∈ f → ∃ x ∈ M, x ∈ A ∧ ∃ y ∈ M, y ∈ B ∧ isPair M x y p) ∧
    (∀ x ∈ M, x ∈ A → ∃! y, y ∈ M ∧ ∃ p ∈ M, p ∈ f ∧ isPair M x y p) := Iff.rfl
private lemma isOmega_iff' :
    isOmega M a ↔ isLimitOrdinal M a ∧ ∀ x ∈ M, x ∈ a → ¬ isLimitOrdinal M x := Iff.rfl
private lemma isRtranClosureMem_iff' : isRtranClosureMem M A r p ↔
    ∃ nnat ∈ M, ∃ n ∈ M, ∃ n' ∈ M, isOmega M nnat ∧ n ∈ nnat ∧ isSuccessor M n n' ∧
      ∃ f ∈ M, isTypedFunction M n' A f ∧ (∃ x ∈ M, ∃ y ∈ M, ∃ zero ∈ M, isPair M x y p ∧
        isEmpty M zero ∧ isFunApply M f zero x ∧ isFunApply M f n y) ∧
      (∀ j ∈ M, j ∈ n → ∃ fj ∈ M, ∃ sj ∈ M, ∃ fsj ∈ M, ∃ ffp ∈ M, isFunApply M f j fj ∧
        isSuccessor M j sj ∧ isFunApply M f sj fsj ∧ isPair M fj fsj ffp ∧ ffp ∈ r) := Iff.rfl
private lemma isOrdIsoMap_iff' {i f : ZFSet.{u}} : isOrdIsoMap M A r x i f ↔ isOrdinal M i ∧
    (∀ p ∈ M, p ∈ f → ∃ u ∈ M, ∃ v ∈ M, ∃ ux ∈ M, u ∈ A ∧ v ∈ i ∧ isPair M u x ux ∧
      ux ∈ r ∧ isPair M u v p) ∧
    (∀ u ∈ M, u ∈ A → ∀ ux ∈ M, isPair M u x ux → ux ∈ r →
      ∃! v, v ∈ M ∧ ∃ p ∈ M, p ∈ f ∧ isPair M u v p) ∧
    (∀ v ∈ M, v ∈ i → ∃ u ∈ M, ∃ ux ∈ M, ∃ p ∈ M, u ∈ A ∧ isPair M u x ux ∧ ux ∈ r ∧
      p ∈ f ∧ isPair M u v p) ∧
    (∀ u₁ ∈ M, ∀ u₂ ∈ M, ∀ v₁ ∈ M, ∀ v₂ ∈ M, ∀ p₁ ∈ M, ∀ p₂ ∈ M, ∀ u₁₂ ∈ M, p₁ ∈ f → p₂ ∈ f →
      isPair M u₁ v₁ p₁ → isPair M u₂ v₂ p₂ → isPair M u₁ u₂ u₁₂ → (u₁₂ ∈ r ↔ v₁ ∈ v₂)) := Iff.rfl
end

section Formulas
variable {A₀ A env B Z a b f i n p r s x y z : ZFSet.{u}}

/-- Internalized empty-set formula `empty_fm(x)` (`§6.2`). -/
@[irreducible] noncomputable def emptyFm (x : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfNeg (zfMember (zfNat 0) (shiftVar 1 x)))
/-- Formula membership for `emptyFm`. -/
theorem emptyFm_mem_zfFormula (hx : x ∈ omega) : emptyFm x ∈ zfFormula := by
  rw [emptyFm]; simp (maxDischargeDepth := 24) [hx]
/-- Satisfaction equivalence for `emptyFm`. -/
theorem sats_emptyFm_iff (hx : x ∈ omega) (henv : env ∈ zfList A) :
    zfSats A (emptyFm x) env ↔ isEmpty (A : ZFClass.{u}) (zfNth x env) := by
  rw [emptyFm, isEmpty_iff']; simp +contextual (maxDischargeDepth := 24) [hx, henv]
/-- Reflection theorem for `isEmpty`. -/
theorem isEmpty_reflection (f : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isEmpty lClass (f x)) (fun i x ↦ isEmpty (lSet i : ZFClass.{u}) (f x)) :=
  reflects_forall (reflects_not (reflects_id _))
/-- Internalized unordered-pair formula `upair_fm(a, b, z)` (`§6.2`). -/
@[irreducible] noncomputable def upairFm (a b z : ZFSet.{u}) : ZFSet.{u} :=
  zfAnd (zfMember a z) (zfAnd (zfMember b z) (zfForall (zfImplies
    (zfMember (zfNat 0) (shiftVar 1 z))
    (zfOr (zfEqual (zfNat 0) (shiftVar 1 a)) (zfEqual (zfNat 0) (shiftVar 1 b))))))
/-- Formula membership for `upairFm`. -/
theorem upairFm_mem_zfFormula (ha : a ∈ omega) (hb : b ∈ omega) (hz : z ∈ omega) :
    upairFm a b z ∈ zfFormula := by rw [upairFm]; simp (maxDischargeDepth := 24) [ha, hb, hz]
/-- Satisfaction equivalence for `upairFm`. -/
theorem sats_upairFm_iff (ha : a ∈ omega) (hb : b ∈ omega) (hz : z ∈ omega)
    (henv : env ∈ zfList A) : zfSats A (upairFm a b z) env ↔
      isUpair (A : ZFClass.{u}) (zfNth a env) (zfNth b env) (zfNth z env) := by
  rw [upairFm, isUpair_iff']; simp +contextual (maxDischargeDepth := 24) [ha, hb, hz, henv]
/-- Reflection theorem for `isUpair`. -/
theorem isUpair_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isUpair lClass (f x) (g x) (h x))
      (fun i x ↦ isUpair (lSet i : ZFClass.{u}) (f x) (g x) (h x)) := by
  simp only [isUpair_iff']; exact reflects_and (reflects_id _)
    (reflects_and (reflects_id _) (refl_all_mem (reflects_or (reflects_id _) (reflects_id _))))
attribute [local simp] emptyFm_mem_zfFormula sats_emptyFm_iff upairFm_mem_zfFormula
  sats_upairFm_iff
/-- Internalized ordered-pair formula `pair_fm(a, b, z)` (`§6.2`). -/
@[irreducible] noncomputable def pairFm (a b z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfAnd (upairFm (shiftVar 1 a) (shiftVar 1 a) (zfNat 0)) (zfExists (zfAnd
    (upairFm (shiftVar 2 a) (shiftVar 2 b) (zfNat 0))
    (upairFm (zfNat 1) (zfNat 0) (shiftVar 2 z)))))
/-- Formula membership for `pairFm`. -/
theorem pairFm_mem_zfFormula (ha : a ∈ omega) (hb : b ∈ omega) (hz : z ∈ omega) :
    pairFm a b z ∈ zfFormula := by rw [pairFm]; simp (maxDischargeDepth := 24) [ha, hb, hz]
/-- Satisfaction equivalence for `pairFm`. -/
theorem sats_pairFm_iff (ha : a ∈ omega) (hb : b ∈ omega) (hz : z ∈ omega)
    (henv : env ∈ zfList A) : zfSats A (pairFm a b z) env ↔
      isPair (A : ZFClass.{u}) (zfNth a env) (zfNth b env) (zfNth z env) := by
  rw [pairFm, isPair_iff']; simp +contextual (maxDischargeDepth := 24) [ha, hb, hz, henv]
/-- Reflection theorem for `isPair`. -/
theorem isPair_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isPair lClass (f x) (g x) (h x))
      (fun i x ↦ isPair (lSet i : ZFClass.{u}) (f x) (g x) (h x)) := by
  simp only [isPair_iff']; exact reflects_exists (reflects_and (isUpair_reflection _ _ _)
    (reflects_exists (reflects_and (isUpair_reflection _ _ _) (isUpair_reflection _ _ _))))
/-- Internalized binary-union formula `union_fm(a, b, z)` (`§6.2`). -/
@[irreducible] noncomputable def unionFm (a b z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 z))
    (zfOr (zfMember (zfNat 0) (shiftVar 1 a)) (zfMember (zfNat 0) (shiftVar 1 b))))
/-- Formula membership for `unionFm`. -/
theorem unionFm_mem_zfFormula (ha : a ∈ omega) (hb : b ∈ omega) (hz : z ∈ omega) :
    unionFm a b z ∈ zfFormula := by rw [unionFm]; simp (maxDischargeDepth := 32) [ha, hb, hz]
/-- Satisfaction equivalence for `unionFm`. -/
theorem sats_unionFm_iff (ha : a ∈ omega) (hb : b ∈ omega) (hz : z ∈ omega)
    (henv : env ∈ zfList A) : zfSats A (unionFm a b z) env ↔
      isUnion (A : ZFClass.{u}) (zfNth a env) (zfNth b env) (zfNth z env) := by
  rw [unionFm, isUnion_iff']; simp +contextual (maxDischargeDepth := 32) [ha, hb, hz, henv]
/-- Reflection theorem for `isUnion`. -/
theorem isUnion_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isUnion lClass (f x) (g x) (h x))
      (fun i x ↦ isUnion (lSet i : ZFClass.{u}) (f x) (g x) (h x)) := by
  simp only [isUnion_iff']; exact refl_iff_mem (reflects_or (reflects_id _) (reflects_id _))
/-- Internalized big-union formula `big_union_fm(A, z)` (`§6.2`). -/
@[irreducible] noncomputable def bigUnionFm (A z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 z))
    (zfExists (zfAnd (zfMember (zfNat 0) (shiftVar 2 A)) (zfMember (zfNat 1) (zfNat 0)))))
/-- Formula membership for `bigUnionFm`. -/
theorem bigUnionFm_mem_zfFormula (hA : A ∈ omega) (hz : z ∈ omega) :
    bigUnionFm A z ∈ zfFormula := by rw [bigUnionFm]; simp (maxDischargeDepth := 32) [hA, hz]
/-- Satisfaction equivalence for `bigUnionFm`. -/
theorem sats_bigUnionFm_iff (hA : A ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (bigUnionFm A z) env ↔ isBigUnion (A₀ : ZFClass.{u}) (zfNth A env) (zfNth z env) := by
  rw [bigUnionFm, isBigUnion_iff']; simp +contextual (maxDischargeDepth := 32) [hA, hz, henv]
/-- Reflection theorem for `isBigUnion`. -/
theorem isBigUnion_reflection (f g : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isBigUnion lClass (f x) (g x))
      (fun i x ↦ isBigUnion (lSet i : ZFClass.{u}) (f x) (g x)) := by
  simp only [isBigUnion_iff']; exact refl_iff_mem (refl_ex_mem (reflects_id _))
attribute [local simp] pairFm_mem_zfFormula sats_pairFm_iff unionFm_mem_zfFormula
  sats_unionFm_iff bigUnionFm_mem_zfFormula sats_bigUnionFm_iff
/-- Internalized Cartesian-product formula `cartprod_fm(A, B, z)` (`§6.2`). -/
@[irreducible] noncomputable def cartprodFm (A B z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 z)) (zfExists (zfAnd
    (zfMember (zfNat 0) (shiftVar 2 A)) (zfExists (zfAnd (zfMember (zfNat 0) (shiftVar 3 B))
      (pairFm (zfNat 1) (zfNat 0) (zfNat 2)))))))
/-- Formula membership for `cartprodFm`. -/
theorem cartprodFm_mem_zfFormula (hA : A ∈ omega) (hB : B ∈ omega) (hz : z ∈ omega) :
    cartprodFm A B z ∈ zfFormula := by rw [cartprodFm]; simp (maxDischargeDepth := 32) [hA, hB, hz]
/-- Satisfaction equivalence for `cartprodFm`. -/
theorem sats_cartprodFm_iff (hA : A ∈ omega) (hB : B ∈ omega) (hz : z ∈ omega)
    (henv : env ∈ zfList A₀) : zfSats A₀ (cartprodFm A B z) env ↔
      isCartProd (A₀ : ZFClass.{u}) (zfNth A env) (zfNth B env) (zfNth z env) := by
  rw [cartprodFm, isCartProd_iff']; simp +contextual (maxDischargeDepth := 32) [hA, hB, hz, henv]
/-- Reflection theorem for `isCartProd`. -/
theorem isCartProd_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isCartProd lClass (f x) (g x) (h x))
      (fun i x ↦ isCartProd (lSet i : ZFClass.{u}) (f x) (g x) (h x)) := by
  simp only [isCartProd_iff']
  exact refl_iff_mem (refl_ex_mem (refl_ex_mem (isPair_reflection _ _ _)))
/-- Internalized relational-image formula `image_fm(r, A, z)` (`§6.2`). -/
@[irreducible] noncomputable def imageFm (r A z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 z)) (zfExists (zfAnd
    (zfMember (zfNat 0) (shiftVar 2 r)) (zfExists (zfAnd (zfMember (zfNat 0) (shiftVar 3 A))
      (pairFm (zfNat 0) (zfNat 2) (zfNat 1)))))))
/-- Formula membership for `imageFm`. -/
theorem imageFm_mem_zfFormula (hr : r ∈ omega) (hA : A ∈ omega) (hz : z ∈ omega) :
    imageFm r A z ∈ zfFormula := by rw [imageFm]; simp (maxDischargeDepth := 32) [hr, hA, hz]
/-- Satisfaction equivalence for `imageFm`. -/
theorem sats_imageFm_iff (hr : r ∈ omega) (hA : A ∈ omega) (hz : z ∈ omega)
    (henv : env ∈ zfList A₀) : zfSats A₀ (imageFm r A z) env ↔
      isImage (A₀ : ZFClass.{u}) (zfNth r env) (zfNth A env) (zfNth z env) := by
  rw [imageFm, isImage_iff']; simp +contextual (maxDischargeDepth := 32) [hr, hA, hz, henv]
/-- Reflection theorem for `isImage`. -/
theorem isImage_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isImage lClass (f x) (g x) (h x))
      (fun i x ↦ isImage (lSet i : ZFClass.{u}) (f x) (g x) (h x)) := by
  simp only [isImage_iff']; exact refl_iff_mem (refl_ex_mem (refl_ex_mem (isPair_reflection _ _ _)))
/-- Internalized converse-relation formula `converse_fm(r, z)` (`§6.2`). -/
@[irreducible] noncomputable def converseFm (r z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 z))
    (zfExists (zfAnd (zfMember (zfNat 0) (shiftVar 2 r)) (zfExists (zfExists
      (zfAnd (pairFm (zfNat 1) (zfNat 0) (zfNat 2)) (pairFm (zfNat 0) (zfNat 1) (zfNat 3))))))))
/-- Formula membership for `converseFm`. -/
theorem converseFm_mem_zfFormula (hr : r ∈ omega) (hz : z ∈ omega) :
    converseFm r z ∈ zfFormula := by rw [converseFm]; simp (maxDischargeDepth := 32) [hr, hz]
/-- Satisfaction equivalence for `converseFm`. -/
theorem sats_converseFm_iff (hr : r ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (converseFm r z) env ↔ isConverse (A₀ : ZFClass.{u}) (zfNth r env) (zfNth z env) := by
  rw [converseFm, isConverse_iff']; simp +contextual (maxDischargeDepth := 32) [hr, hz, henv]
/-- Reflection theorem for `isConverse`. -/
theorem isConverse_reflection (f g : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isConverse lClass (f x) (g x))
      (fun i x ↦ isConverse (lSet i : ZFClass.{u}) (f x) (g x)) := by
  simp only [isConverse_iff']; exact refl_iff_mem (refl_ex_mem (reflects_exists (reflects_exists
    (reflects_and (isPair_reflection _ _ _) (isPair_reflection _ _ _)))))
/-- Internalized preimage formula `pre_image_fm(r, A, z)` (`§6.2`). -/
@[irreducible] noncomputable def preImageFm (r A z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 z)) (zfExists (zfAnd
    (zfMember (zfNat 0) (shiftVar 2 r)) (zfExists (zfAnd (zfMember (zfNat 0) (shiftVar 3 A))
      (pairFm (zfNat 2) (zfNat 0) (zfNat 1)))))))
/-- Formula membership for `preImageFm`. -/
theorem preImageFm_mem_zfFormula (hr : r ∈ omega) (hA : A ∈ omega) (hz : z ∈ omega) :
    preImageFm r A z ∈ zfFormula := by rw [preImageFm]; simp (maxDischargeDepth := 32) [hr, hA, hz]
/-- Satisfaction equivalence for `preImageFm`. -/
theorem sats_preImageFm_iff (hr : r ∈ omega) (hA : A ∈ omega) (hz : z ∈ omega)
    (henv : env ∈ zfList A₀) : zfSats A₀ (preImageFm r A z) env ↔
      isPreImage (A₀ : ZFClass.{u}) (zfNth r env) (zfNth A env) (zfNth z env) := by
  rw [preImageFm, isPreImage_iff']; simp +contextual (maxDischargeDepth := 32) [hr, hA, hz, henv]
/-- Reflection theorem for `isPreImage`. -/
theorem isPreImage_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isPreImage lClass (f x) (g x) (h x))
      (fun i x ↦ isPreImage (lSet i : ZFClass.{u}) (f x) (g x) (h x)) := by
  simp only [isPreImage_iff']
  exact refl_iff_mem (refl_ex_mem (refl_ex_mem (isPair_reflection _ _ _)))
/-- Internalized domain formula `domain_fm(r, z)` (`§6.2`). -/
@[irreducible] noncomputable def domainFm (r z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 z)) (zfExists
    (zfAnd (zfMember (zfNat 0) (shiftVar 2 r)) (zfExists (pairFm (zfNat 2) (zfNat 0) (zfNat 1))))))
/-- Formula membership for `domainFm`. -/
theorem domainFm_mem_zfFormula (hr : r ∈ omega) (hz : z ∈ omega) :
    domainFm r z ∈ zfFormula := by rw [domainFm]; simp (maxDischargeDepth := 32) [hr, hz]
/-- Satisfaction equivalence for `domainFm`. -/
theorem sats_domainFm_iff (hr : r ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (domainFm r z) env ↔ isDomain (A₀ : ZFClass.{u}) (zfNth r env) (zfNth z env) := by
  rw [domainFm, isDomain_iff']; simp +contextual (maxDischargeDepth := 32) [hr, hz, henv]
/-- Reflection theorem for `isDomain`. -/
theorem isDomain_reflection (f g : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isDomain lClass (f x) (g x))
      (fun i x ↦ isDomain (lSet i : ZFClass.{u}) (f x) (g x)) := by
  simp only [isDomain_iff']
  exact refl_iff_mem (refl_ex_mem (reflects_exists (isPair_reflection _ _ _)))
/-- Internalized range formula `range_fm(r, z)` (`§6.2`). -/
@[irreducible] noncomputable def rangeFm (r z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 z)) (zfExists
    (zfAnd (zfMember (zfNat 0) (shiftVar 2 r)) (zfExists (pairFm (zfNat 0) (zfNat 2) (zfNat 1))))))
/-- Formula membership for `rangeFm`. -/
theorem rangeFm_mem_zfFormula (hr : r ∈ omega) (hz : z ∈ omega) :
    rangeFm r z ∈ zfFormula := by rw [rangeFm]; simp (maxDischargeDepth := 32) [hr, hz]
/-- Satisfaction equivalence for `rangeFm`. -/
theorem sats_rangeFm_iff (hr : r ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (rangeFm r z) env ↔ isRange (A₀ : ZFClass.{u}) (zfNth r env) (zfNth z env) := by
  rw [rangeFm, isRange_iff']; simp +contextual (maxDischargeDepth := 32) [hr, hz, henv]
/-- Reflection theorem for `isRange`. -/
theorem isRange_reflection (f g : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isRange lClass (f x) (g x))
      (fun i x ↦ isRange (lSet i : ZFClass.{u}) (f x) (g x)) := by
  simp only [isRange_iff']
  exact refl_iff_mem (refl_ex_mem (reflects_exists (isPair_reflection _ _ _)))
/-- Internalized restriction formula `restriction_fm(r, A, z)` (`§6.2`). -/
@[irreducible] noncomputable def restrictionFm (r A z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 z))
    (zfAnd (zfMember (zfNat 0) (shiftVar 1 r)) (zfExists (zfAnd (zfMember (zfNat 0) (shiftVar 2 A))
      (zfExists (pairFm (zfNat 1) (zfNat 0) (zfNat 2)))))))
/-- Formula membership for `restrictionFm`. -/
theorem restrictionFm_mem_zfFormula (hr : r ∈ omega) (hA : A ∈ omega) (hz : z ∈ omega) :
    restrictionFm r A z ∈ zfFormula := by
  rw [restrictionFm]; simp (maxDischargeDepth := 32) [hr, hA, hz]
/-- Satisfaction equivalence for `restrictionFm`. -/
theorem sats_restrictionFm_iff (hr : r ∈ omega) (hA : A ∈ omega) (hz : z ∈ omega)
    (henv : env ∈ zfList A₀) : zfSats A₀ (restrictionFm r A z) env ↔
      isRestriction (A₀ : ZFClass.{u}) (zfNth r env) (zfNth A env) (zfNth z env) := by
  rw [restrictionFm, isRestriction_iff']
  simp +contextual (maxDischargeDepth := 32) [hr, hA, hz, henv]
/-- Reflection theorem for `isRestriction`. -/
theorem isRestriction_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isRestriction lClass (f x) (g x) (h x))
      (fun i x ↦ isRestriction (lSet i : ZFClass.{u}) (f x) (g x) (h x)) := by
  simp only [isRestriction_iff']; exact refl_iff_mem
    (reflects_and (reflects_id _) (refl_ex_mem (reflects_exists (isPair_reflection _ _ _))))
/-- Auxiliary 5-existential body formula for relational composition. -/
@[irreducible] noncomputable def compBodyFm (r s xz : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfExists (zfExists (zfExists (zfAnd (pairFm (zfNat 4) (zfNat 2)
    (shiftVar 5 xz)) (zfAnd (pairFm (zfNat 4) (zfNat 3) (zfNat 1)) (zfAnd (pairFm (zfNat 3)
      (zfNat 2) (zfNat 0)) (zfAnd (zfMember (zfNat 1) (shiftVar 5 s))
        (zfMember (zfNat 0) (shiftVar 5 r))))))))))
private lemma compBodyFm_mem_zfFormula (hr : r ∈ omega) (hs : s ∈ omega) (hxz : x ∈ omega) :
    compBodyFm r s x ∈ zfFormula := by rw [compBodyFm]; simp (maxDischargeDepth := 32) [hr, hs, hxz]
private lemma sats_compBodyFm_iff (hr : r ∈ omega) (hs : s ∈ omega) (hxz : x ∈ omega)
    (henv : env ∈ zfList A₀) : zfSats A₀ (compBodyFm r s x) env ↔
      ∃ a ∈ (A₀ : ZFClass.{u}), ∃ y ∈ (A₀ : ZFClass.{u}), ∃ z' ∈ (A₀ : ZFClass.{u}),
        ∃ xy ∈ (A₀ : ZFClass.{u}), ∃ yz ∈ (A₀ : ZFClass.{u}),
          isPair (A₀ : ZFClass.{u}) a z' (zfNth x env) ∧ isPair (A₀ : ZFClass.{u}) a y xy ∧
          isPair (A₀ : ZFClass.{u}) y z' yz ∧ xy ∈ zfNth s env ∧ yz ∈ zfNth r env := by
  rw [compBodyFm]; simp +contextual (maxDischargeDepth := 32) [hr, hs, hxz, henv]
attribute [local simp] imageFm_mem_zfFormula sats_imageFm_iff compBodyFm_mem_zfFormula
  sats_compBodyFm_iff
/-- Internalized relational-composition formula `comp_fm(r, s, z)` (`§6.2`). -/
@[irreducible] noncomputable def compFm (r s z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 z))
    (compBodyFm (shiftVar 1 r) (shiftVar 1 s) (zfNat 0)))
/-- Formula membership for `compFm`. -/
theorem compFm_mem_zfFormula (hr : r ∈ omega) (hs : s ∈ omega) (hz : z ∈ omega) :
    compFm r s z ∈ zfFormula := by rw [compFm]; simp (maxDischargeDepth := 32) [hr, hs, hz]
/-- Satisfaction equivalence for `compFm`. -/
theorem sats_compFm_iff (hr : r ∈ omega) (hs : s ∈ omega) (hz : z ∈ omega)
    (henv : env ∈ zfList A₀) : zfSats A₀ (compFm r s z) env ↔
      isComposition (A₀ : ZFClass.{u}) (zfNth r env) (zfNth s env) (zfNth z env) := by
  rw [compFm, isComposition_iff']
  exact (sats_forall_iff_mem_rule (compBodyFm_mem_zfFormula (sM 1 hr) (sM 1 hs) (nM 0)) hz henv
    fun a ha ↦ by rw [sats_compBodyFm_iff (sM 1 hr) (sM 1 hs) (nM 0) (cM ha henv),
      nth0, sh1 hr, sh1 hs]).symm
/-- Reflection theorem for `isComposition`. -/
theorem isComposition_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isComposition lClass (f x) (g x) (h x))
      (fun i x ↦ isComposition (lSet i : ZFClass.{u}) (f x) (g x) (h x)) := by
  simp only [isComposition_iff']; refine refl_iff_mem ?_; iterate 5 refine reflects_exists ?_
  exact reflects_and (isPair_reflection _ _ _) (reflects_and (isPair_reflection _ _ _)
    (reflects_and (isPair_reflection _ _ _) (reflects_and (reflects_id _) (reflects_id _))))
/-- Relativized predecessor predicate `is_pred(M, r, x, y)`: `⟨y, x⟩ ∈ r` relative to `M`. -/
def isPred (M : ZFClass.{u}) (r x y : ZFSet.{u}) : Prop := ∃ p ∈ M, p ∈ r ∧ isPair M y x p
/-- Definitional unfolding of `isPred`. -/
theorem isPred_def (M : ZFClass.{u}) (r x y : ZFSet.{u}) :
    isPred M r x y = (∃ p ∈ M, p ∈ r ∧ isPair M y x p) := rfl
/-- Internalized predecessor formula `pred_fm(r, x, y)` (`§6.2`). -/
@[irreducible] noncomputable def predFm (r x y : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfAnd (zfMember (zfNat 0) (shiftVar 1 r))
    (pairFm (shiftVar 1 y) (shiftVar 1 x) (zfNat 0)))
/-- Formula membership for `predFm`. -/
theorem predFm_mem_zfFormula (hr : r ∈ omega) (hx : x ∈ omega) (hy : y ∈ omega) :
    predFm r x y ∈ zfFormula := by rw [predFm]; simp (maxDischargeDepth := 32) [hr, hx, hy]
/-- Satisfaction equivalence for `predFm`. -/
theorem sats_predFm_iff (hr : r ∈ omega) (hx : x ∈ omega) (hy : y ∈ omega)
    (henv : env ∈ zfList A) : zfSats A (predFm r x y) env ↔
      isPred (A : ZFClass.{u}) (zfNth r env) (zfNth x env) (zfNth y env) := by
  rw [predFm, isPred_def]; simp +contextual (maxDischargeDepth := 32) [hr, hx, hy, henv]
/-- Reflection theorem for `isPred`. -/
theorem isPred_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isPred lClass (f x) (g x) (h x))
      (fun i x ↦ isPred (lSet i : ZFClass.{u}) (f x) (g x) (h x)) := by
  simp only [isPred_def]; exact refl_ex_mem (isPair_reflection _ _ _)
/-- Internalized membership-relation formula `memrel_fm(A, z)` (`§6.2`). -/
@[irreducible] noncomputable def memrelFm (A z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 z)) (zfExists (zfAnd
    (zfMember (zfNat 0) (shiftVar 2 A)) (zfExists (zfAnd (zfMember (zfNat 0) (shiftVar 3 A))
      (zfAnd (pairFm (zfNat 1) (zfNat 0) (zfNat 2)) (zfMember (zfNat 1) (zfNat 0))))))))
/-- Formula membership for `memrelFm`. -/
theorem memrelFm_mem_zfFormula (hA : A ∈ omega) (hz : z ∈ omega) :
    memrelFm A z ∈ zfFormula := by rw [memrelFm]; simp (maxDischargeDepth := 32) [hA, hz]
/-- Satisfaction equivalence for `memrelFm`. -/
theorem sats_memrelFm_iff (hA : A ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (memrelFm A z) env ↔ isMemrel (A₀ : ZFClass.{u}) (zfNth A env) (zfNth z env) := by
  rw [memrelFm, isMemrel_iff']; simp +contextual (maxDischargeDepth := 32) [hA, hz, henv]
/-- Reflection theorem for `isMemrel`. -/
theorem isMemrel_reflection (f g : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isMemrel lClass (f x) (g x))
      (fun i x ↦ isMemrel (lSet i : ZFClass.{u}) (f x) (g x)) := by
  simp only [isMemrel_iff']; exact refl_iff_mem
    (refl_ex_mem (refl_ex_mem (reflects_and (isPair_reflection _ _ _) (reflects_id _))))
/-- Internalized ordinal-successor formula `successor_fm(a, z)` (`§6.2`). -/
@[irreducible] noncomputable def successorFm (a z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfAnd (upairFm (shiftVar 1 a) (shiftVar 1 a) (zfNat 0))
    (unionFm (shiftVar 1 a) (zfNat 0) (shiftVar 1 z)))
/-- Formula membership for `successorFm`. -/
theorem successorFm_mem_zfFormula (ha : a ∈ omega) (hz : z ∈ omega) :
    successorFm a z ∈ zfFormula := by rw [successorFm]; simp (maxDischargeDepth := 32) [ha, hz]
/-- Satisfaction equivalence for `successorFm`. -/
theorem sats_successorFm_iff (ha : a ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A) :
    zfSats A (successorFm a z) env ↔ isSuccessor (A : ZFClass.{u}) (zfNth a env) (zfNth z env) := by
  rw [successorFm, isSuccessor_iff']; simp +contextual (maxDischargeDepth := 32) [ha, hz, henv]
/-- Reflection theorem for `isSuccessor`. -/
theorem isSuccessor_reflection (f g : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isSuccessor lClass (f x) (g x))
      (fun i x ↦ isSuccessor (lSet i : ZFClass.{u}) (f x) (g x)) := by
  simp only [isSuccessor_iff']
  exact reflects_exists (reflects_and (isUpair_reflection _ _ _) (isUnion_reflection _ _ _))
attribute [local simp] compFm_mem_zfFormula sats_compFm_iff predFm_mem_zfFormula sats_predFm_iff
  successorFm_mem_zfFormula sats_successorFm_iff
/-- Internalized number-one formula `number1_fm(z)` (`§6.2`). -/
@[irreducible] noncomputable def number1Fm (z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfAnd (emptyFm (zfNat 0)) (successorFm (zfNat 0) (shiftVar 1 z)))
/-- Formula membership for `number1Fm`. -/
theorem number1Fm_mem_zfFormula (hz : z ∈ omega) :
    number1Fm z ∈ zfFormula := by rw [number1Fm]; simp (maxDischargeDepth := 32) [hz]
/-- Satisfaction equivalence for `number1Fm`. -/
theorem sats_number1Fm_iff (hz : z ∈ omega) (henv : env ∈ zfList A) :
    zfSats A (number1Fm z) env ↔ isNumber1 (A : ZFClass.{u}) (zfNth z env) := by
  rw [number1Fm, isNumber1_iff']; simp +contextual (maxDischargeDepth := 32) [hz, henv]
/-- Reflection theorem for `isNumber1`. -/
theorem isNumber1_reflection (f : ZFSet.{u} → ZFSet.{u}) : Reflects (fun x ↦ isNumber1 lClass (f x))
    (fun i x ↦ isNumber1 (lSet i : ZFClass.{u}) (f x)) := by
  simp only [isNumber1_iff']
  exact reflects_exists (reflects_and (isEmpty_reflection _) (isSuccessor_reflection _ _))
attribute [local simp] number1Fm_mem_zfFormula sats_number1Fm_iff
/-- Internalized left-injection formula `Inl_fm(a, z)` (`§6.2`). -/
@[irreducible] noncomputable def inlFm (a z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfAnd (emptyFm (zfNat 0)) (pairFm (zfNat 0) (shiftVar 1 a) (shiftVar 1 z)))
/-- Formula membership for `inlFm`. -/
theorem inlFm_mem_zfFormula (ha : a ∈ omega) (hz : z ∈ omega) :
    inlFm a z ∈ zfFormula := by rw [inlFm]; simp (maxDischargeDepth := 32) [ha, hz]
/-- Satisfaction equivalence for `inlFm`. -/
theorem sats_inlFm_iff (ha : a ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A) :
    zfSats A (inlFm a z) env ↔ isInl (A : ZFClass.{u}) (zfNth a env) (zfNth z env) := by
  rw [inlFm, isInl_iff']; simp +contextual (maxDischargeDepth := 32) [ha, hz, henv]
/-- Reflection theorem for `isInl`. -/
theorem isInl_reflection (f g : ZFSet.{u} → ZFSet.{u}) : Reflects (fun x ↦ isInl lClass (f x) (g x))
    (fun i x ↦ isInl (lSet i : ZFClass.{u}) (f x) (g x)) := by
  simp only [isInl_iff']
  exact reflects_exists (reflects_and (isEmpty_reflection _) (isPair_reflection _ _ _))
/-- Internalized right-injection formula `Inr_fm(b, z)` (`§6.2`). -/
@[irreducible] noncomputable def inrFm (b z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfAnd (number1Fm (zfNat 0)) (pairFm (zfNat 0) (shiftVar 1 b) (shiftVar 1 z)))
/-- Formula membership for `inrFm`. -/
theorem inrFm_mem_zfFormula (hb : b ∈ omega) (hz : z ∈ omega) :
    inrFm b z ∈ zfFormula := by rw [inrFm]; simp (maxDischargeDepth := 32) [hb, hz]
/-- Satisfaction equivalence for `inrFm`. -/
theorem sats_inrFm_iff (hb : b ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A) :
    zfSats A (inrFm b z) env ↔ isInr (A : ZFClass.{u}) (zfNth b env) (zfNth z env) := by
  rw [inrFm, isInr_iff']; simp +contextual (maxDischargeDepth := 32) [hb, hz, henv]
/-- Reflection theorem for `isInr`. -/
theorem isInr_reflection (f g : ZFSet.{u} → ZFSet.{u}) : Reflects (fun x ↦ isInr lClass (f x) (g x))
    (fun i x ↦ isInr (lSet i : ZFClass.{u}) (f x) (g x)) := by
  simp only [isInr_iff']
  exact reflects_exists (reflects_and (isNumber1_reflection _) (isPair_reflection _ _ _))
attribute [local simp] inlFm_mem_zfFormula sats_inlFm_iff inrFm_mem_zfFormula sats_inrFm_iff
/-- Internalized disjoint-sum formula `sum_fm(A, B, Z)` (`§6.2`). -/
@[irreducible] noncomputable def sumFm (A B Z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 Z)) (zfOr
    (zfExists (zfAnd (zfMember (zfNat 0) (shiftVar 2 A)) (inlFm (zfNat 0) (zfNat 1))))
    (zfExists (zfAnd (zfMember (zfNat 0) (shiftVar 2 B)) (inrFm (zfNat 0) (zfNat 1))))))
/-- Formula membership for `sumFm`. -/
theorem sumFm_mem_zfFormula (hA : A ∈ omega) (hB : B ∈ omega) (hZ : Z ∈ omega) :
    sumFm A B Z ∈ zfFormula := by rw [sumFm]; simp (maxDischargeDepth := 32) [hA, hB, hZ]
/-- Satisfaction equivalence for `sumFm`. -/
theorem sats_sumFm_iff (hA : A ∈ omega) (hB : B ∈ omega) (hZ : Z ∈ omega)
    (henv : env ∈ zfList A₀) : zfSats A₀ (sumFm A B Z) env ↔
      isSum (A₀ : ZFClass.{u}) (zfNth A env) (zfNth B env) (zfNth Z env) := by
  rw [sumFm, isSum_iff']; simp +contextual (maxDischargeDepth := 32) [hA, hB, hZ, henv]
/-- Reflection theorem for `isSum`. -/
theorem isSum_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isSum lClass (f x) (g x) (h x))
      (fun i x ↦ isSum (lSet i : ZFClass.{u}) (f x) (g x) (h x)) := by
  simp only [isSum_iff']; exact refl_iff_mem
    (reflects_or (refl_ex_mem (isInl_reflection _ _)) (refl_ex_mem (isInr_reflection _ _)))
/-- Internalized function-application formula `fun_apply_fm(f, x, y)` (`§6.2`). -/
@[irreducible] noncomputable def funApplyFm (f x y : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfAnd (upairFm (shiftVar 2 x) (shiftVar 2 x) (zfNat 1))
    (zfAnd (imageFm (shiftVar 2 f) (zfNat 1) (zfNat 0)) (bigUnionFm (zfNat 0) (shiftVar 2 y)))))
/-- Formula membership for `funApplyFm`. -/
theorem funApplyFm_mem_zfFormula (hf : f ∈ omega) (hx : x ∈ omega) (hy : y ∈ omega) :
    funApplyFm f x y ∈ zfFormula := by rw [funApplyFm]; simp (maxDischargeDepth := 32) [hf, hx, hy]
/-- Satisfaction equivalence for `funApplyFm`. -/
theorem sats_funApplyFm_iff (hf : f ∈ omega) (hx : x ∈ omega) (hy : y ∈ omega)
    (henv : env ∈ zfList A) : zfSats A (funApplyFm f x y) env ↔
      isFunApply (A : ZFClass.{u}) (zfNth f env) (zfNth x env) (zfNth y env) := by
  rw [funApplyFm, isFunApply_iff']; simp +contextual (maxDischargeDepth := 32) [hf, hx, hy, henv]
/-- Reflection theorem for `isFunApply`. -/
theorem isFunApply_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isFunApply lClass (f x) (g x) (h x))
      (fun i x ↦ isFunApply (lSet i : ZFClass.{u}) (f x) (g x) (h x)) := by
  simp only [isFunApply_iff']
  exact reflects_exists (reflects_exists (reflects_and (isUpair_reflection _ _ _)
    (reflects_and (isImage_reflection _ _ _) (isBigUnion_reflection _ _))))

/-- Auxiliary formula `∃ p ∈ f, pair(x, y, p)`. -/
@[irreducible] noncomputable def pairInRelFm (f x y : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfAnd (zfMember (zfNat 0) (shiftVar 1 f))
    (pairFm (shiftVar 1 x) (shiftVar 1 y) (zfNat 0)))
private lemma pairInRelFm_mem_zfFormula (hf : f ∈ omega) (hx : x ∈ omega) (hy : y ∈ omega) :
    pairInRelFm f x y ∈ zfFormula := by
  rw [pairInRelFm]; simp (maxDischargeDepth := 32) [hf, hx, hy]
private lemma sats_pairInRelFm_iff (hf : f ∈ omega) (hx : x ∈ omega) (hy : y ∈ omega)
    (henv : env ∈ zfList A) : zfSats A (pairInRelFm f x y) env ↔ ∃ p ∈ (A : ZFClass.{u}),
      p ∈ zfNth f env ∧ isPair (A : ZFClass.{u}) (zfNth x env) (zfNth y env) p := by
  rw [pairInRelFm]; simp +contextual (maxDischargeDepth := 32) [hf, hx, hy, henv]
attribute [local simp] funApplyFm_mem_zfFormula sats_funApplyFm_iff pairInRelFm_mem_zfFormula
  sats_pairInRelFm_iff
/-- Auxiliary formula `∃! y, ∃ p ∈ f, pair(x, y, p)`. -/
@[irreducible] noncomputable def existsUniquePairInRelFm (f x : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfAnd (pairInRelFm (shiftVar 1 f) (shiftVar 1 x) (zfNat 0))
    (zfForall (zfImplies (pairInRelFm (shiftVar 2 f) (shiftVar 2 x) (zfNat 0))
      (zfEqual (zfNat 0) (zfNat 1)))))
private lemma existsUniquePairInRelFm_mem_zfFormula (hf : f ∈ omega) (hx : x ∈ omega) :
    existsUniquePairInRelFm f x ∈ zfFormula := by
  rw [existsUniquePairInRelFm]; simp (maxDischargeDepth := 32) [hf, hx]
private lemma sats_existsUniquePairInRelFm_iff (hf : f ∈ omega) (hx : x ∈ omega)
    (henv : env ∈ zfList A) : zfSats A (existsUniquePairInRelFm f x) env ↔
      ∃! y, y ∈ (A : ZFClass.{u}) ∧ ∃ p ∈ (A : ZFClass.{u}), p ∈ zfNth f env ∧
        isPair (A : ZFClass.{u}) (zfNth x env) y p := by
  rw [existsUniquePairInRelFm, existsUnique_mem_iff]
  simp +contextual (maxDischargeDepth := 32) [hf, hx, henv]
attribute [local simp] existsUniquePairInRelFm_mem_zfFormula sats_existsUniquePairInRelFm_iff
/-- Internalized typed-function formula `typed_function_fm(A, B, f)` (`§6.2`). -/
@[irreducible] noncomputable def typedFunctionFm (A B f : ZFSet.{u}) : ZFSet.{u} :=
  zfAnd (zfForall (zfImplies (zfMember (zfNat 0) (shiftVar 1 f)) (zfExists (zfAnd
    (zfMember (zfNat 0) (shiftVar 2 A)) (zfExists (zfAnd (zfMember (zfNat 0) (shiftVar 3 B))
      (pairFm (zfNat 1) (zfNat 0) (zfNat 2))))))))
    (zfForall (zfImplies (zfMember (zfNat 0) (shiftVar 1 A))
      (existsUniquePairInRelFm (shiftVar 1 f) (zfNat 0))))
/-- Formula membership for `typedFunctionFm`. -/
theorem typedFunctionFm_mem_zfFormula (hA : A ∈ omega) (hB : B ∈ omega) (hf : f ∈ omega) :
    typedFunctionFm A B f ∈ zfFormula := by
  rw [typedFunctionFm]; simp (maxDischargeDepth := 32) [hA, hB, hf]
/-- Satisfaction equivalence for `typedFunctionFm`. -/
theorem sats_typedFunctionFm_iff (hA : A ∈ omega) (hB : B ∈ omega) (hf : f ∈ omega)
    (henv : env ∈ zfList A₀) : zfSats A₀ (typedFunctionFm A B f) env ↔
      isTypedFunction (A₀ : ZFClass.{u}) (zfNth A env) (zfNth B env) (zfNth f env) := by
  rw [typedFunctionFm, isTypedFunction_iff']
  simp +contextual (maxDischargeDepth := 32) [existsUnique_mem_set_iff, hA, hB, hf, henv]
/-- Reflection theorem for `isTypedFunction`. -/
theorem isTypedFunction_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isTypedFunction lClass (f x) (g x) (h x))
      (fun i x ↦ isTypedFunction (lSet i : ZFClass.{u}) (f x) (g x) (h x)) := by
  simp only [isTypedFunction_iff']
  exact reflects_and (refl_all_mem (refl_ex_mem (refl_ex_mem (isPair_reflection _ _ _))))
    (refl_all_mem (reflects_existsUnique fun _ _ ↦ refl_ex_mem (isPair_reflection _ _ _)))
/-- Internalized limit-ordinal formula `limit_ordinal_fm(a)` (`§6.2`). -/
@[irreducible] noncomputable def limitOrdinalFm (a : ZFSet.{u}) : ZFSet.{u} :=
  zfAnd (ordinalFm a) (zfAnd (zfNeg (emptyFm a))
    (zfForall (zfImplies (zfMember (zfNat 0) (shiftVar 1 a))
      (zfExists (zfAnd (zfMember (zfNat 0) (shiftVar 2 a)) (successorFm (zfNat 1) (zfNat 0)))))))
/-- Formula membership for `limitOrdinalFm`. -/
theorem limitOrdinalFm_mem_zfFormula (ha : a ∈ omega) : limitOrdinalFm a ∈ zfFormula := by
  rw [limitOrdinalFm]; simp (maxDischargeDepth := 32) [ordinalFm_mem_zfFormula, ha]
/-- Satisfaction equivalence for `limitOrdinalFm`. -/
theorem sats_limitOrdinalFm_iff (ha : a ∈ zfLength env) (henv : env ∈ zfList A)
    (hA : A.IsTransitive) :
    zfSats A (limitOrdinalFm a) env ↔ isLimitOrdinal (A : ZFClass.{u}) (zfNth a env) := by
  have haω := mem_omega_of_mem_zfLength ha henv; rw [limitOrdinalFm, isLimitOrdinal_def]
  exact (sats_and_rule (ordinalFm_mem_zfFormula haω) (by simp (maxDischargeDepth := 32) [haω])
    henv (sats_ordinalFm_rel_iff ha henv hA).symm
    (by simp +contextual (maxDischargeDepth := 32) [haω, henv])).symm
/-- Reflection theorem for `isLimitOrdinal`. -/
theorem isLimitOrdinal_reflection (f : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isLimitOrdinal lClass (f x))
      (fun i x ↦ isLimitOrdinal (lSet i : ZFClass.{u}) (f x)) := by
  simp only [isLimitOrdinal_def]; exact reflects_and (isOrdinal_reflection _)
    (reflects_and (reflects_not (isEmpty_reflection _))
      (refl_all_mem (refl_ex_mem (isSuccessor_reflection _ _))))
attribute [local simp] typedFunctionFm_mem_zfFormula sats_typedFunctionFm_iff
  limitOrdinalFm_mem_zfFormula
private lemma noLimitBelowFm_mem (ha : a ∈ omega) : zfForall (zfImplies
    (zfMember (zfNat 0) (shiftVar 1 a)) (zfNeg (limitOrdinalFm (zfNat 0)))) ∈ zfFormula := by
  simp (maxDischargeDepth := 32) [ha]
private lemma sats_noLimitBelowFm_iff (ha : a ∈ omega) (henv : env ∈ zfList A)
    (hA : A.IsTransitive) : zfSats A (zfForall (zfImplies (zfMember (zfNat 0) (shiftVar 1 a))
      (zfNeg (limitOrdinalFm (zfNat 0))))) env ↔
      ∀ x ∈ (A : ZFClass.{u}), x ∈ zfNth a env → ¬isLimitOrdinal (A : ZFClass.{u}) x := by
  have hL := limitOrdinalFm_mem_zfFormula (nM 0); have hM := memF (nM 0) (sM 1 ha)
  refine (sats_forall_rule (zfImplies_mem_zfFormula hM (zfNeg_mem_zfFormula hL)) henv
    fun x hx ↦ ?_).symm
  rw [sats_implies_iff hM (zfNeg_mem_zfFormula hL) (cM hx henv),
    sats_member_iff (nM 0) (sM 1 ha) (cM hx henv), sats_neg_iff hL (cM hx henv),
    sats_limitOrdinalFm_iff (zero_mem_zfLength_cons henv) (cM hx henv) hA]
  simp only [nth0, sh1 ha]
/-- Internalized `ω` formula `omega_fm(a)` (`§6.2`). -/
@[irreducible] noncomputable def omegaFm (a : ZFSet.{u}) : ZFSet.{u} := zfAnd (limitOrdinalFm a)
  (zfForall (zfImplies (zfMember (zfNat 0) (shiftVar 1 a)) (zfNeg (limitOrdinalFm (zfNat 0)))))
/-- Formula membership for `omegaFm`. -/
theorem omegaFm_mem_zfFormula (ha : a ∈ omega) : omegaFm a ∈ zfFormula := by
  rw [omegaFm]; simp (maxDischargeDepth := 32) [ha]
/-- Satisfaction equivalence for `omegaFm`. -/
theorem sats_omegaFm_iff (ha : a ∈ zfLength env) (henv : env ∈ zfList A) (hA : A.IsTransitive) :
    zfSats A (omegaFm a) env ↔ isOmega (A : ZFClass.{u}) (zfNth a env) := by
  have haω := mem_omega_of_mem_zfLength ha henv; rw [omegaFm, isOmega_iff']
  exact (sats_and_rule (limitOrdinalFm_mem_zfFormula haω) (noLimitBelowFm_mem haω) henv
    (sats_limitOrdinalFm_iff ha henv hA).symm (sats_noLimitBelowFm_iff haω henv hA).symm).symm
/-- Reflection theorem for `isOmega`. -/
theorem isOmega_reflection (f : ZFSet.{u} → ZFSet.{u}) : Reflects (fun x ↦ isOmega lClass (f x))
    (fun i x ↦ isOmega (lSet i : ZFClass.{u}) (f x)) := by
  simp only [isOmega_iff']; exact reflects_and (isLimitOrdinal_reflection _)
    (refl_all_mem (reflects_not (isLimitOrdinal_reflection _)))
attribute [local simp] omegaFm_mem_zfFormula
/-- Internalized finite-ordinal formula `finite_ordinal_fm(n)` (`§6.2`). -/
@[irreducible] noncomputable def finiteOrdinalFm (n : ZFSet.{u}) : ZFSet.{u} :=
  zfAnd (ordinalFm n) (zfAnd (zfNeg (limitOrdinalFm n))
    (zfForall (zfImplies (zfMember (zfNat 0) (shiftVar 1 n)) (zfNeg (limitOrdinalFm (zfNat 0))))))
/-- Formula membership for `finiteOrdinalFm`. -/
theorem finiteOrdinalFm_mem_zfFormula (hn : n ∈ omega) : finiteOrdinalFm n ∈ zfFormula := by
  rw [finiteOrdinalFm]; simp (maxDischargeDepth := 32) [ordinalFm_mem_zfFormula, hn]
/-- Satisfaction equivalence for `finiteOrdinalFm`. -/
theorem sats_finiteOrdinalFm_iff (hn : n ∈ zfLength env) (henv : env ∈ zfList A)
    (hA : A.IsTransitive) : zfSats A (finiteOrdinalFm n) env ↔
      isFiniteOrdinal (A : ZFClass.{u}) (zfNth n env) := by
  have hnω := mem_omega_of_mem_zfLength hn henv; have hLn := limitOrdinalFm_mem_zfFormula hnω
  have hNL := noLimitBelowFm_mem hnω; rw [finiteOrdinalFm, isFiniteOrdinal_def]
  exact (sats_and_rule (ordinalFm_mem_zfFormula hnω) (zfAnd_mem_zfFormula (zfNeg_mem_zfFormula hLn)
    hNL) henv (sats_ordinalFm_rel_iff hn henv hA).symm (sats_and_rule (zfNeg_mem_zfFormula hLn)
      hNL henv (by rw [sats_neg_iff hLn henv, sats_limitOrdinalFm_iff hn henv hA])
      (sats_noLimitBelowFm_iff hnω henv hA).symm)).symm
/-- Reflection theorem for `isFiniteOrdinal`. -/
theorem isFiniteOrdinal_reflection (f : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isFiniteOrdinal lClass (f x))
      (fun i x ↦ isFiniteOrdinal (lSet i : ZFClass.{u}) (f x)) := by
  simp only [isFiniteOrdinal_def]; exact reflects_and (isOrdinal_reflection _)
    (reflects_and (reflects_not (isLimitOrdinal_reflection _))
      (refl_all_mem (reflects_not (isLimitOrdinal_reflection _))))
/-- Internalized λ-abstraction formula `lambda_fm(p, A, z)` (`§6.3`). -/
@[irreducible] noncomputable def lambdaFm (p A z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 z)) (zfExists (zfExists (zfAnd
    (zfMember (zfNat 1) (shiftVar 3 A)) (zfAnd (pairFm (zfNat 1) (zfNat 0) (zfNat 2)) p)))))
/-- Formula membership for `lambdaFm`. -/
theorem lambdaFm_mem_zfFormula (hp : p ∈ zfFormula) (hA : A ∈ omega) (hz : z ∈ omega) :
    lambdaFm p A z ∈ zfFormula := by rw [lambdaFm]; simp (maxDischargeDepth := 32) [hp, hA, hz]
/-- Satisfaction equivalence for `lambdaFm` (`§6.3`). -/
theorem sats_lambdaFm_iff {isB : ZFSet.{u} → ZFSet.{u} → Prop} (hp : p ∈ zfFormula)
    (hA : A ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A₀)
    (hisB : ∀ a₀ ∈ A₀, ∀ a₁ ∈ A₀, ∀ a₂ ∈ A₀,
      isB a₁ a₀ ↔ zfSats A₀ p (zfCons a₀ (zfCons a₁ (zfCons a₂ env)))) :
    zfSats A₀ (lambdaFm p A z) env ↔
      isLambda (A₀ : ZFClass.{u}) (zfNth A env) isB (zfNth z env) := by
  rw [lambdaFm, isLambda_def]
  refine (sats_forall_iff_mem_rule (by simp (maxDischargeDepth := 32) [hp, hA]) hz henv
    fun q hq ↦ ?_).symm
  rw [Iff.comm, sats_exists_iff (by simp (maxDischargeDepth := 32) [hp, hA]) (cM hq henv)]
  refine exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
  rw [sats_exists_iff (by simp (maxDischargeDepth := 32) [hp, hA]) (cM hu (cM hq henv))]
  refine exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
  simp +contextual (maxDischargeDepth := 32) [hp, hA, hu, hv, hq, henv, (hisB v hv u hu q hq).symm]
/-- Higher-order reflection theorem for `isLambda` (`§6.3`). -/
theorem isLambda_reflection {isB : ZFClass.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hB : ∀ f g h : ZFSet.{u} → ZFSet.{u},
      Reflects (fun x ↦ isB lClass (f x) (g x) (h x))
        (fun i x ↦ isB (lSet i : ZFClass.{u}) (f x) (g x) (h x)))
    (A f : ZFSet.{u} → ZFSet.{u}) : Reflects (fun x ↦ isLambda lClass (A x) (isB lClass x) (f x))
      (fun i x ↦ isLambda (lSet i : ZFClass.{u}) (A x) (isB (lSet i : ZFClass.{u}) x) (f x)) := by
  simp only [isLambda_def]; exact refl_iff_mem (reflects_exists (reflects_exists
    (reflects_and (reflects_id _) (reflects_and (isPair_reflection _ _ _) (hB _ _ _)))))
/-- Auxiliary endpoint formula for `rtranClosureMemFm`. -/
@[irreducible] noncomputable def rtranEndsFm (f n p : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfExists (zfAnd (pairFm (zfNat 2) (zfNat 1) (shiftVar 3 p))
    (zfAnd (emptyFm (zfNat 0)) (zfAnd (funApplyFm (shiftVar 3 f) (zfNat 0) (zfNat 2))
      (funApplyFm (shiftVar 3 f) (shiftVar 3 n) (zfNat 1)))))))
/-- Auxiliary transition-step formula for `rtranClosureMemFm`. -/
@[irreducible] noncomputable def rtranStepsFm (r f n : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfImplies (zfMember (zfNat 0) (shiftVar 1 n))
    (zfExists (zfExists (zfExists (zfExists (zfAnd (funApplyFm (shiftVar 5 f) (zfNat 4) (zfNat 3))
      (zfAnd (successorFm (zfNat 4) (zfNat 2)) (zfAnd (funApplyFm (shiftVar 5 f) (zfNat 2)
        (zfNat 1)) (zfAnd (pairFm (zfNat 3) (zfNat 1) (zfNat 0))
          (zfMember (zfNat 0) (shiftVar 5 r)))))))))))
private lemma rtranEndsFm_mem_zfFormula (hf : f ∈ omega) (hn : n ∈ omega) (hp : p ∈ omega) :
    rtranEndsFm f n p ∈ zfFormula := by
  rw [rtranEndsFm]; simp (maxDischargeDepth := 32) [hf, hn, hp]
private lemma sats_rtranEndsFm_iff (hf : f ∈ omega) (hn : n ∈ omega) (hp : p ∈ omega)
    (henv : env ∈ zfList A) : zfSats A (rtranEndsFm f n p) env ↔
      ∃ x ∈ A, ∃ y ∈ A, ∃ zero ∈ A, isPair (A : ZFClass.{u}) x y (zfNth p env) ∧
        isEmpty (A : ZFClass.{u}) zero ∧ isFunApply (A : ZFClass.{u}) (zfNth f env) zero x ∧
        isFunApply (A : ZFClass.{u}) (zfNth f env) (zfNth n env) y := by
  rw [rtranEndsFm]; simp +contextual (maxDischargeDepth := 32) [hf, hn, hp, henv]
private lemma rtranStepsFm_mem_zfFormula (hr : r ∈ omega) (hf : f ∈ omega) (hn : n ∈ omega) :
    rtranStepsFm r f n ∈ zfFormula := by
  rw [rtranStepsFm]; simp (maxDischargeDepth := 32) [hr, hf, hn]
private lemma sats_rtranStepsFm_iff (hr : r ∈ omega) (hf : f ∈ omega) (hn : n ∈ omega)
    (henv : env ∈ zfList A) : zfSats A (rtranStepsFm r f n) env ↔
      ∀ j ∈ A, j ∈ zfNth n env → ∃ fj ∈ A, ∃ sj ∈ A, ∃ fsj ∈ A, ∃ ffp ∈ A,
        isFunApply (A : ZFClass.{u}) (zfNth f env) j fj ∧ isSuccessor (A : ZFClass.{u}) j sj ∧
        isFunApply (A : ZFClass.{u}) (zfNth f env) sj fsj ∧
        isPair (A : ZFClass.{u}) fj fsj ffp ∧ ffp ∈ zfNth r env := by
  rw [rtranStepsFm]; simp +contextual (maxDischargeDepth := 32) [hr, hf, hn, henv]
attribute [local simp] rtranEndsFm_mem_zfFormula sats_rtranEndsFm_iff
  rtranStepsFm_mem_zfFormula sats_rtranStepsFm_iff
/-- Internalized reflexive-transitive-closure formula `rtran_closure_mem_fm(A, r, p)` (`§6.2`). -/
@[irreducible] noncomputable def rtranClosureMemFm (A r p : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfExists (zfAnd (omegaFm (zfNat 2)) (zfAnd (zfMember (zfNat 1) (zfNat 2))
    (zfAnd (successorFm (zfNat 1) (zfNat 0)) (zfExists (zfAnd (typedFunctionFm (zfNat 1)
      (shiftVar 4 A) (zfNat 0)) (zfAnd (rtranEndsFm (zfNat 0) (zfNat 2) (shiftVar 4 p))
        (rtranStepsFm (shiftVar 4 r) (zfNat 0) (zfNat 2))))))))))
/-- Formula membership for `rtranClosureMemFm`. -/
theorem rtranClosureMemFm_mem_zfFormula (hA : A ∈ omega) (hr : r ∈ omega) (hp : p ∈ omega) :
    rtranClosureMemFm A r p ∈ zfFormula := by
  rw [rtranClosureMemFm]; simp (maxDischargeDepth := 32) [hA, hr, hp]
/-- Satisfaction equivalence for `rtranClosureMemFm`. -/
theorem sats_rtranClosureMemFm_iff (hA : A ∈ omega) (hr : r ∈ omega) (hp : p ∈ omega)
    (henv : env ∈ zfList A₀) (hA₀ : A₀.IsTransitive) : zfSats A₀ (rtranClosureMemFm A r p) env ↔
      isRtranClosureMem (A₀ : ZFClass.{u}) (zfNth A env) (zfNth r env) (zfNth p env) := by
  rw [rtranClosureMemFm, isRtranClosureMem_iff']
  have hOm := omegaFm_mem_zfFormula (nM 2); have hMem := memF (nM 1) (nM 2)
  have hSuc := successorFm_mem_zfFormula (nM 1) (nM 0)
  have hTF := typedFunctionFm_mem_zfFormula (nM 1) (sM 4 hA) (nM 0)
  have hEnds := rtranEndsFm_mem_zfFormula (nM 0) (nM 2) (sM 4 hp)
  have hSteps := rtranStepsFm_mem_zfFormula (sM 4 hr) (nM 0) (nM 2)
  have hES := zfAnd_mem_zfFormula hEnds hSteps; have hBody := zfAnd_mem_zfFormula hTF hES
  have hSEx := zfAnd_mem_zfFormula hSuc (exF hBody); have hMSEx := zfAnd_mem_zfFormula hMem hSEx
  refine (sats_exists3_rule (zfAnd_mem_zfFormula hOm hMSEx) henv fun nnat h1 n h2 n' h3 ↦ ?_).symm
  have he3 := cM h3 (cM h2 (cM h1 henv))
  rw [sats_and_iff hOm hMSEx he3, sats_omegaFm_iff (two_mem_zfLength_cons3 henv) he3 hA₀,
    sats_and_iff hMem hSEx he3, sats_member_iff (nM 1) (nM 2) he3,
    sats_and_iff hSuc (exF hBody) he3, sats_successorFm_iff (nM 1) (nM 0) he3,
    sats_exists_iff hBody he3]; simp only [nth2, nth1, nth0]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun f ↦ and_congr_right fun hf ↦ ?_; have he4 := cM hf he3
  rw [sats_and_iff hTF hES he4, sats_typedFunctionFm_iff (nM 1) (sM 4 hA) (nM 0) he4,
    sats_and_iff hEnds hSteps he4, sats_rtranEndsFm_iff (nM 0) (nM 2) (sM 4 hp) he4,
    sats_rtranStepsFm_iff (sM 4 hr) (nM 0) (nM 2) he4]
  simp only [nth2, nth1, nth0, sh4 hA, sh3 hA, sh2 hA, sh1 hA, sh4 hp, sh3 hp, sh2 hp, sh1 hp,
    sh4 hr, sh3 hr, sh2 hr, sh1 hr, mem_coe_iff]
/-- Reflection theorem for `isRtranClosureMem`. -/
theorem isRtranClosureMem_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isRtranClosureMem lClass (f x) (g x) (h x))
      (fun i x ↦ isRtranClosureMem (lSet i : ZFClass.{u}) (f x) (g x) (h x)) := by
  simp only [isRtranClosureMem_iff']
  refine reflects_exists (reflects_exists (reflects_exists (reflects_and (isOmega_reflection _)
    (reflects_and (reflects_id _) (reflects_and (isSuccessor_reflection _ _) (reflects_exists
    (reflects_and (isTypedFunction_reflection _ _ _) (reflects_and ?_ ?_))))))))
  · exact reflects_exists (reflects_exists (reflects_exists (reflects_and (isPair_reflection _ _ _)
      (reflects_and (isEmpty_reflection _) (reflects_and (isFunApply_reflection _ _ _)
      (isFunApply_reflection _ _ _))))))
  · exact refl_all_mem (reflects_exists (reflects_exists (reflects_exists (reflects_exists
      (reflects_and (isFunApply_reflection _ _ _) (reflects_and (isSuccessor_reflection _ _)
      (reflects_and (isFunApply_reflection _ _ _) (reflects_and (isPair_reflection _ _ _)
      (reflects_id _)))))))))
/-- Auxiliary domain-bounding formula for `ordIsoMapFm`. -/
@[irreducible] noncomputable def ordIsoDomFm (A r x i f : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfImplies (zfMember (zfNat 0) (shiftVar 1 f)) (zfExists (zfExists (zfExists
    (zfAnd (zfMember (zfNat 2) (shiftVar 4 A)) (zfAnd (zfMember (zfNat 1) (shiftVar 4 i))
      (zfAnd (pairFm (zfNat 2) (shiftVar 4 x) (zfNat 0))
        (zfAnd (zfMember (zfNat 0) (shiftVar 4 r)) (pairFm (zfNat 2) (zfNat 1) (zfNat 3))))))))))
/-- Auxiliary functionality formula for `ordIsoMapFm`. -/
@[irreducible] noncomputable def ordIsoFunFm (A r x f : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfImplies (zfMember (zfNat 0) (shiftVar 1 A)) (zfForall (zfImplies
    (zfAnd (pairFm (zfNat 1) (shiftVar 2 x) (zfNat 0)) (zfMember (zfNat 0) (shiftVar 2 r)))
    (existsUniquePairInRelFm (shiftVar 2 f) (zfNat 1)))))
/-- Auxiliary surjectivity formula for `ordIsoMapFm`. -/
@[irreducible] noncomputable def ordIsoSurjFm (A r x i f : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfImplies (zfMember (zfNat 0) (shiftVar 1 i)) (zfExists (zfExists (zfExists
    (zfAnd (zfMember (zfNat 2) (shiftVar 4 A)) (zfAnd (pairFm (zfNat 2) (shiftVar 4 x) (zfNat 1))
      (zfAnd (zfMember (zfNat 1) (shiftVar 4 r)) (zfAnd (zfMember (zfNat 0) (shiftVar 4 f))
        (pairFm (zfNat 2) (zfNat 3) (zfNat 0))))))))))
/-- Auxiliary order-preservation formula for `ordIsoMapFm`. -/
@[irreducible] noncomputable def ordIsoMonoFm (r f : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfForall (zfForall (zfForall (zfForall (zfForall (zfForall
    (zfImplies (zfMember (zfNat 2) (shiftVar 7 f)) (zfImplies (zfMember (zfNat 1) (shiftVar 7 f))
      (zfImplies (pairFm (zfNat 6) (zfNat 4) (zfNat 2)) (zfImplies (pairFm (zfNat 5) (zfNat 3)
        (zfNat 1)) (zfImplies (pairFm (zfNat 6) (zfNat 5) (zfNat 0))
          (zfIff (zfMember (zfNat 0) (shiftVar 7 r)) (zfMember (zfNat 4) (zfNat 3))))))))))))))
private lemma ordIsoDomFm_mem_zfFormula (hA : A ∈ omega) (hr : r ∈ omega) (hx : x ∈ omega)
    (hi : i ∈ omega) (hf : f ∈ omega) : ordIsoDomFm A r x i f ∈ zfFormula := by
  rw [ordIsoDomFm]; simp (maxDischargeDepth := 32) [hA, hr, hx, hi, hf]
private lemma sats_ordIsoDomFm_iff (hA : A ∈ omega) (hr : r ∈ omega) (hx : x ∈ omega)
    (hi : i ∈ omega) (hf : f ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (ordIsoDomFm A r x i f) env ↔ ∀ p ∈ A₀, p ∈ zfNth f env → ∃ u ∈ A₀, ∃ v ∈ A₀,
      ∃ ux ∈ A₀, u ∈ zfNth A env ∧ v ∈ zfNth i env ∧ isPair (A₀ : ZFClass.{u}) u (zfNth x env) ux
      ∧ ux ∈ zfNth r env ∧ isPair (A₀ : ZFClass.{u}) u v p := by
  rw [ordIsoDomFm]; simp +contextual (maxDischargeDepth := 32) [hA, hr, hx, hi, hf, henv]
private lemma ordIsoFunFm_mem_zfFormula (hA : A ∈ omega) (hr : r ∈ omega) (hx : x ∈ omega)
    (hf : f ∈ omega) : ordIsoFunFm A r x f ∈ zfFormula := by
  rw [ordIsoFunFm]; simp (maxDischargeDepth := 32) [hA, hr, hx, hf]
private lemma sats_ordIsoFunFm_iff (hA : A ∈ omega) (hr : r ∈ omega) (hx : x ∈ omega)
    (hf : f ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (ordIsoFunFm A r x f) env ↔ ∀ u ∈ A₀, u ∈ zfNth A env → ∀ ux ∈ A₀,
      isPair (A₀ : ZFClass.{u}) u (zfNth x env) ux → ux ∈ zfNth r env →
      ∃! v, v ∈ (A₀ : ZFClass.{u}) ∧ ∃ p ∈ A₀, p ∈ zfNth f env ∧ isPair (A₀ : ZFClass.{u}) u v p
    := by rw [ordIsoFunFm]; simp +contextual (maxDischargeDepth := 32) [hA, hr, hx, hf, henv]
private lemma ordIsoSurjFm_mem_zfFormula (hA : A ∈ omega) (hr : r ∈ omega) (hx : x ∈ omega)
    (hi : i ∈ omega) (hf : f ∈ omega) : ordIsoSurjFm A r x i f ∈ zfFormula := by
  rw [ordIsoSurjFm]; simp (maxDischargeDepth := 32) [hA, hr, hx, hi, hf]
private lemma sats_ordIsoSurjFm_iff (hA : A ∈ omega) (hr : r ∈ omega) (hx : x ∈ omega)
    (hi : i ∈ omega) (hf : f ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (ordIsoSurjFm A r x i f) env ↔ ∀ v ∈ A₀, v ∈ zfNth i env → ∃ u ∈ A₀, ∃ ux ∈ A₀,
      ∃ p ∈ A₀, u ∈ zfNth A env ∧ isPair (A₀ : ZFClass.{u}) u (zfNth x env) ux ∧
      ux ∈ zfNth r env ∧ p ∈ zfNth f env ∧ isPair (A₀ : ZFClass.{u}) u v p := by
  rw [ordIsoSurjFm]; simp +contextual (maxDischargeDepth := 32) [hA, hr, hx, hi, hf, henv]
private lemma ordIsoMonoFm_mem_zfFormula (hr : r ∈ omega) (hf : f ∈ omega) :
    ordIsoMonoFm r f ∈ zfFormula := by rw [ordIsoMonoFm]; simp (maxDischargeDepth := 32) [hr, hf]
private lemma sats_ordIsoMonoFm_iff (hr : r ∈ omega) (hf : f ∈ omega)
    (henv : env ∈ zfList A₀) : zfSats A₀ (ordIsoMonoFm r f) env ↔
      ∀ u₁ ∈ A₀, ∀ u₂ ∈ A₀, ∀ v₁ ∈ A₀, ∀ v₂ ∈ A₀, ∀ p₁ ∈ A₀, ∀ p₂ ∈ A₀, ∀ u₁₂ ∈ A₀,
        p₁ ∈ zfNth f env → p₂ ∈ zfNth f env → isPair (A₀ : ZFClass.{u}) u₁ v₁ p₁ →
        isPair (A₀ : ZFClass.{u}) u₂ v₂ p₂ → isPair (A₀ : ZFClass.{u}) u₁ u₂ u₁₂ →
        (u₁₂ ∈ zfNth r env ↔ v₁ ∈ v₂) := by
  rw [ordIsoMonoFm]; refine (sats_forall7_rule (by simp (maxDischargeDepth := 32) [hr, hf]) henv
    fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ p₁ hp₁ p₂ hp₂ u₁₂ hu₁₂ ↦ ?_).symm
  simp (maxDischargeDepth := 32) [hr, hf, henv, hu₁, hu₂, hv₁, hv₂, hp₁, hp₂, hu₁₂]
attribute [local simp] rtranClosureMemFm_mem_zfFormula ordIsoDomFm_mem_zfFormula
  sats_ordIsoDomFm_iff ordIsoFunFm_mem_zfFormula sats_ordIsoFunFm_iff ordIsoSurjFm_mem_zfFormula
  sats_ordIsoSurjFm_iff ordIsoMonoFm_mem_zfFormula sats_ordIsoMonoFm_iff
/-- Internalized order-isomorphism formula `ord_iso_map_fm(A, r, x, i, f)` (`§6.2`). -/
@[irreducible] noncomputable def ordIsoMapFm (A r x i f : ZFSet.{u}) : ZFSet.{u} :=
  zfAnd (ordinalFm i) (zfAnd (ordIsoDomFm A r x i f) (zfAnd (ordIsoFunFm A r x f)
    (zfAnd (ordIsoSurjFm A r x i f) (ordIsoMonoFm r f))))
/-- Formula membership for `ordIsoMapFm`. -/
theorem ordIsoMapFm_mem_zfFormula (hA : A ∈ omega) (hr : r ∈ omega) (hx : x ∈ omega)
    (hi : i ∈ omega) (hf : f ∈ omega) : ordIsoMapFm A r x i f ∈ zfFormula := by
  rw [ordIsoMapFm]; simp (maxDischargeDepth := 32) [ordinalFm_mem_zfFormula, hA, hr, hx, hi, hf]
/-- Satisfaction equivalence for `ordIsoMapFm`. -/
theorem sats_ordIsoMapFm_iff (hA : A ∈ omega) (hr : r ∈ omega) (hx : x ∈ omega)
    (hi : i ∈ zfLength env) (hf : f ∈ omega) (henv : env ∈ zfList A₀) (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (ordIsoMapFm A r x i f) env ↔ isOrdIsoMap (A₀ : ZFClass.{u})
      (zfNth A env) (zfNth r env) (zfNth x env) (zfNth i env) (zfNth f env) := by
  have hiω := mem_omega_of_mem_zfLength hi henv; rw [ordIsoMapFm, isOrdIsoMap_iff']
  exact (sats_and_rule (ordinalFm_mem_zfFormula hiω) (by simp (maxDischargeDepth := 32)
    [hA, hr, hx, hiω, hf]) henv (sats_ordinalFm_rel_iff hi henv hA₀).symm
    (by simp (maxDischargeDepth := 32) [hA, hr, hx, hiω, hf, henv])).symm
/-- Reflection theorem for `isOrdIsoMap`. -/
theorem isOrdIsoMap_reflection (f₁ f₂ f₃ f₄ f₅ : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isOrdIsoMap lClass (f₁ x) (f₂ x) (f₃ x) (f₄ x) (f₅ x))
      (fun i x ↦ isOrdIsoMap (lSet i : ZFClass.{u}) (f₁ x) (f₂ x) (f₃ x) (f₄ x) (f₅ x)) := by
  simp only [isOrdIsoMap_iff']; refine reflects_and (isOrdinal_reflection _)
    (reflects_and ?_ (reflects_and ?_ (reflects_and ?_ ?_)))
  · exact refl_all_mem (reflects_exists (reflects_exists (reflects_exists (reflects_and
      (reflects_id _) (reflects_and (reflects_id _) (reflects_and (isPair_reflection _ _ _)
      (reflects_and (reflects_id _) (isPair_reflection _ _ _))))))))
  · exact refl_all_mem (reflects_forall (reflects_implies (isPair_reflection _ _ _)
      (reflects_implies (reflects_id _)
      (reflects_existsUnique fun _ _ ↦ refl_ex_mem (isPair_reflection _ _ _)))))
  · exact refl_all_mem (reflects_exists (reflects_exists (reflects_exists (reflects_and
      (reflects_id _) (reflects_and (isPair_reflection _ _ _) (reflects_and (reflects_id _)
      (reflects_and (reflects_id _) (isPair_reflection _ _ _))))))))
  · iterate 7 refine reflects_forall ?_
    exact reflects_implies (reflects_id _) (reflects_implies (reflects_id _) (reflects_implies
      (isPair_reflection _ _ _) (reflects_implies (isPair_reflection _ _ _) (reflects_implies
      (isPair_reflection _ _ _) (reflects_iff (reflects_id _) (reflects_id _))))))
attribute [local simp] ordIsoMapFm_mem_zfFormula

end Formulas

/-! ### 4. The 13 `IsMBasic` separation axioms for `L` (`§6.4`) -/

attribute [local simp] pairFm_mem_zfFormula sats_pairFm_iff

private lemma sep0 (Q : ZFSet.{u} → ZFSet.{u} → Prop) {P : ZFSet.{u} → Prop}
    (hRefl : Reflects P Q) (p : ZFSet.{u}) (hp : p ∈ zfFormula)
    (hiff : ∀ j : ZFSet.{u}, j.IsOrdinal → ∀ x ∈ lSet j,
      Q j x ↔ zfSats (lSet j) p (zfCons x zfNil)) : SeparationAx lClass P :=
  separation_of_reflects_sats hRefl [] (fun _ h ↦ (List.not_mem_nil h).elim)
    fun j hj _ ↦ ⟨p, hp, zfNil, zfNil_mem_zfList _, hiff j hj⟩
private lemma sep1 (Q : ZFSet.{u} → ZFSet.{u} → Prop) {P : ZFSet.{u} → Prop} {a : ZFSet.{u}}
    (ha : a ∈ lClass) (hRefl : Reflects P Q) (p : ZFSet.{u}) (hp : p ∈ zfFormula)
    (hiff : ∀ j : ZFSet.{u}, j.IsOrdinal → a ∈ lSet j → ∀ x ∈ lSet j,
      Q j x ↔ zfSats (lSet j) p (zfCons x (zfCons a zfNil))) : SeparationAx lClass P :=
  separation_of_reflects_sats hRefl [a] (fun _ h ↦ (List.mem_singleton.mp h) ▸ ha)
    fun j hj hm ↦ ⟨p, hp, toZFList [a], toZFList_mem_zfList hm,
      by simpa [toZFList_cons, toZFList_nil] using hiff j hj (hm a (by simp))⟩
private lemma sep2 (Q : ZFSet.{u} → ZFSet.{u} → Prop) {P : ZFSet.{u} → Prop} {a b : ZFSet.{u}}
    (ha : a ∈ lClass) (hb : b ∈ lClass) (hRefl : Reflects P Q) (p : ZFSet.{u})
    (hp : p ∈ zfFormula) (hiff : ∀ j : ZFSet.{u}, j.IsOrdinal → a ∈ lSet j → b ∈ lSet j →
      ∀ x ∈ lSet j, Q j x ↔ zfSats (lSet j) p (zfCons x (zfCons a (zfCons b zfNil)))) :
    SeparationAx lClass P :=
  separation_of_reflects_sats hRefl [a, b] (fun _ h ↦ (List.mem_cons.mp h).elim (· ▸ ha)
      fun h' ↦ (List.mem_singleton.mp h') ▸ hb) fun j hj hm ↦ ⟨p, hp, toZFList [a, b],
    toZFList_mem_zfList hm, by
      simpa [toZFList_cons, toZFList_nil] using hiff j hj (hm a (by simp)) (hm b (by simp))⟩

/-- Separation in `L` for intersection `Inter A` (`IsMBasic.interSep`). -/
theorem interSep_lClass {A : ZFSet.{u}} (hA : A ∈ lClass) :
    SeparationAx lClass (fun x ↦ ∀ y ∈ lClass, y ∈ A → x ∈ y) :=
  sep1 (fun i x ↦ ∀ y ∈ lSet i, y ∈ A → x ∈ y) hA (refl_all_mem (reflects_id _))
    (zfForall (zfImplies (zfMember (zfNat 0) (zfNat 2)) (zfMember (zfNat 1) (zfNat 0))))
    (by simp (maxDischargeDepth := 32))
    fun j _ ha x hx ↦ by simp +contextual (maxDischargeDepth := 32) [ha, hx]
/-- Separation in `L` for set difference `A \ B` (`IsMBasic.diffSep`). -/
theorem diffSep_lClass {B : ZFSet.{u}} (hB : B ∈ lClass) : SeparationAx lClass (fun x ↦ x ∉ B) :=
  sep1 (fun _ x ↦ x ∉ B) hB (reflects_not (reflects_id _)) (zfNeg (zfMember (zfNat 0) (zfNat 1)))
    (by simp (maxDischargeDepth := 32))
    fun j _ hb x hx ↦ by simp +contextual (maxDischargeDepth := 32) [hb, hx]
/-- Separation in `L` for Cartesian product `A × B` (`IsMBasic.cartprodSep`). -/
theorem cartprodSep_lClass {A B : ZFSet.{u}} (hA : A ∈ lClass) (hB : B ∈ lClass) : SeparationAx
    lClass (fun z ↦ ∃ x ∈ lClass, x ∈ A ∧ ∃ y ∈ lClass, y ∈ B ∧ isPair lClass x y z) :=
  sep2 (fun i z ↦ ∃ x ∈ lSet i, x ∈ A ∧ ∃ y ∈ lSet i, y ∈ B ∧ isPair (lSet i : ZFClass.{u})
      x y z) hA hB (refl_ex_mem (refl_ex_mem (isPair_reflection _ _ _)))
    (zfExists (zfAnd (zfMember (zfNat 0) (zfNat 2)) (zfExists (zfAnd (zfMember (zfNat 0) (zfNat 4))
      (pairFm (zfNat 1) (zfNat 0) (zfNat 2)))))) (by simp (maxDischargeDepth := 32))
    fun j _ ha hb x hx ↦ by simp +contextual (maxDischargeDepth := 32) [ha, hb, hx]
/-- Separation in `L` for relational image `r `` A` (`IsMBasic.imageSep`). -/
theorem imageSep_lClass {A r : ZFSet.{u}} (hA : A ∈ lClass) (hr : r ∈ lClass) : SeparationAx
    lClass (fun y ↦ ∃ p ∈ lClass, p ∈ r ∧ ∃ x ∈ lClass, x ∈ A ∧ isPair lClass x y p) :=
  sep2 (fun i y ↦ ∃ p ∈ lSet i, p ∈ r ∧ ∃ x ∈ lSet i, x ∈ A ∧ isPair (lSet i : ZFClass.{u})
      x y p) hA hr (refl_ex_mem (refl_ex_mem (isPair_reflection _ _ _)))
    (zfExists (zfAnd (zfMember (zfNat 0) (zfNat 3)) (zfExists (zfAnd (zfMember (zfNat 0) (zfNat 3))
      (pairFm (zfNat 0) (zfNat 2) (zfNat 1)))))) (by simp (maxDischargeDepth := 32))
    fun j _ ha hr' x hx ↦ by simp +contextual (maxDischargeDepth := 32) [ha, hr', hx]
/-- Separation in `L` for converse relation `converse r` (`IsMBasic.converseSep`). -/
theorem converseSep_lClass {r : ZFSet.{u}} (hr : r ∈ lClass) : SeparationAx lClass
    (fun z ↦ ∃ p ∈ lClass, p ∈ r ∧ ∃ x ∈ lClass, ∃ y ∈ lClass,
      isPair lClass x y p ∧ isPair lClass y x z) :=
  sep1 (fun i z ↦ ∃ p ∈ lSet i, p ∈ r ∧ ∃ x ∈ lSet i, ∃ y ∈ lSet i,
      isPair (lSet i : ZFClass.{u}) x y p ∧ isPair (lSet i : ZFClass.{u}) y x z)
    hr (refl_ex_mem (reflects_exists (reflects_exists
      (reflects_and (isPair_reflection _ _ _) (isPair_reflection _ _ _)))))
    (zfExists (zfAnd (zfMember (zfNat 0) (zfNat 2)) (zfExists (zfExists
      (zfAnd (pairFm (zfNat 1) (zfNat 0) (zfNat 2)) (pairFm (zfNat 0) (zfNat 1) (zfNat 3)))))))
    (by simp (maxDischargeDepth := 32))
    fun j _ hr' x hx ↦ by simp +contextual (maxDischargeDepth := 32) [hr', hx]
/-- Separation in `L` for restriction `r ↾ A` (`IsMBasic.restrictionSep`). -/
theorem restrictionSep_lClass {A : ZFSet.{u}} (hA : A ∈ lClass) :
    SeparationAx lClass (fun z ↦ ∃ x ∈ lClass, x ∈ A ∧ ∃ y ∈ lClass, isPair lClass x y z) :=
  sep1 (fun i z ↦ ∃ x ∈ lSet i, x ∈ A ∧ ∃ y ∈ lSet i, isPair (lSet i : ZFClass.{u}) x y z)
    hA (refl_ex_mem (reflects_exists (isPair_reflection _ _ _)))
    (zfExists (zfAnd (zfMember (zfNat 0) (zfNat 2)) (zfExists
      (pairFm (zfNat 1) (zfNat 0) (zfNat 2))))) (by simp (maxDischargeDepth := 32))
    fun j _ ha x hx ↦ by simp +contextual (maxDischargeDepth := 32) [ha, hx]
/-- Separation in `L` for relational composition `r O s` (`IsMBasic.compSep`). -/
theorem compSep_lClass {r s : ZFSet.{u}} (hr : r ∈ lClass) (hs : s ∈ lClass) :
    SeparationAx lClass (fun xz ↦ ∃ x ∈ lClass, ∃ y ∈ lClass, ∃ z ∈ lClass, ∃ xy ∈ lClass,
      ∃ yz ∈ lClass, isPair lClass x z xz ∧ isPair lClass x y xy ∧ isPair lClass y z yz ∧
        xy ∈ s ∧ yz ∈ r) :=
  sep2 (fun i xz ↦ ∃ x ∈ lSet i, ∃ y ∈ lSet i, ∃ z ∈ lSet i, ∃ xy ∈ lSet i, ∃ yz ∈ lSet i,
      isPair (lSet i : ZFClass.{u}) x z xz ∧ isPair (lSet i : ZFClass.{u}) x y xy ∧
      isPair (lSet i : ZFClass.{u}) y z yz ∧ xy ∈ s ∧ yz ∈ r) hr hs (by
      iterate 5 refine reflects_exists ?_
      exact reflects_and (isPair_reflection _ _ _) (reflects_and (isPair_reflection _ _ _)
        (reflects_and (isPair_reflection _ _ _) (reflects_and (reflects_id _) (reflects_id _)))))
    (compBodyFm (zfNat 1) (zfNat 2) (zfNat 0)) (compBodyFm_mem_zfFormula (nM 1) (nM 2) (nM 0))
    fun j _ hr' hs' x hx ↦ by rw [sats_compBodyFm_iff (nM 1) (nM 2) (nM 0) (cM3 hx hr' hs')]; simp
/-- Separation in `L` for predecessors `{y ∈ A | ⟨y, x⟩ ∈ r}` (`IsMBasic.predSep`). -/
theorem predSep_lClass {r x : ZFSet.{u}} (hr : r ∈ lClass) (hx : x ∈ lClass) :
    SeparationAx lClass (fun y ↦ ∃ p ∈ lClass, p ∈ r ∧ isPair lClass y x p) :=
  sep2 (fun i y ↦ isPred (lSet i : ZFClass.{u}) r x y) hr hx
    (by simp only [← isPred_def]; exact isPred_reflection _ _ _)
    (predFm (zfNat 1) (zfNat 2) (zfNat 0)) (predFm_mem_zfFormula (nM 1) (nM 2) (nM 0))
    fun j _ hr' hx' y hy ↦ by rw [sats_predFm_iff (nM 1) (nM 2) (nM 0) (cM3 hy hr' hx')]; simp
/-- Separation in `L` for `Memrel A` (`IsMBasic.memrelSep`). -/
theorem memrelSep_lClass : SeparationAx.{u} lClass
    (fun z ↦ ∃ x ∈ lClass, ∃ y ∈ lClass, isPair lClass x y z ∧ x ∈ y) :=
  sep0 (fun i z ↦ ∃ x ∈ lSet i, ∃ y ∈ lSet i, isPair (lSet i : ZFClass.{u}) x y z ∧ x ∈ y)
    (reflects_exists (reflects_exists (reflects_and (isPair_reflection _ _ _) (reflects_id _))))
    (zfExists (zfExists (zfAnd (pairFm (zfNat 1) (zfNat 0) (zfNat 2))
      (zfMember (zfNat 1) (zfNat 0))))) (by simp (maxDischargeDepth := 32))
    fun j _ x hx ↦ by simp +contextual (maxDischargeDepth := 32) [hx]
/-- Separation in `L` for finite function spaces `n → B` (`IsMBasic.funspaceSuccSep`). -/
theorem funspaceSuccSep_lClass {n B : ZFSet.{u}} (hn : n ∈ lClass) (hB : B ∈ lClass) :
    SeparationAx lClass (fun f ↦ isTypedFunction lClass n B f) :=
  sep2 (fun i f ↦ isTypedFunction (lSet i : ZFClass.{u}) n B f) hn hB
    (isTypedFunction_reflection _ _ _) (typedFunctionFm (zfNat 1) (zfNat 2) (zfNat 0))
    (typedFunctionFm_mem_zfFormula (nM 1) (nM 2) (nM 0)) fun j _ hn' hB' f hf ↦ by
      rw [sats_typedFunctionFm_iff (nM 1) (nM 2) (nM 0) (cM3 hf hn' hB')]; simp
/-- Separation in `L` for reflexive-transitive closure `rtrancl_alt` (`IsMBasic.rtranclSep`). -/
theorem rtranclSep_lClass {A r : ZFSet.{u}} (hA : A ∈ lClass) (hr : r ∈ lClass) :
    SeparationAx lClass (fun p ↦ isRtranClosureMem lClass A r p) :=
  sep2 (fun i p ↦ isRtranClosureMem (lSet i : ZFClass.{u}) A r p) hA hr
    (isRtranClosureMem_reflection _ _ _) (rtranClosureMemFm (zfNat 1) (zfNat 2) (zfNat 0))
    (rtranClosureMemFm_mem_zfFormula (nM 1) (nM 2) (nM 0)) fun j _ hA' hr' p hp ↦ by
      rw [sats_rtranClosureMemFm_iff (nM 1) (nM 2) (nM 0) (cM3 hp hA' hr') (isTransitive_lSet j)]
      simp
/-- Separation in `L` for non-existence of order-isomorphism (`IsMBasic.ordIsoSep`). -/
theorem ordIsoSep_lClass {A r : ZFSet.{u}} (hA : A ∈ lClass) (hr : r ∈ lClass) :
    SeparationAx lClass (fun x ↦ ¬ ∃ i ∈ lClass, ∃ f ∈ lClass, isOrdIsoMap lClass A r x i f) := by
  have hO := ordIsoMapFm_mem_zfFormula (nM 3) (nM 4) (nM 2) (nM 1) (nM 0)
  refine sep2 (fun j x ↦ ¬ ∃ i ∈ lSet j, ∃ f ∈ lSet j, isOrdIsoMap (lSet j : ZFClass.{u}) A r x i f)
    hA hr (reflects_not (reflects_exists (reflects_exists (isOrdIsoMap_reflection _ _ _ _ _))))
    (zfNeg (zfExists (zfExists (ordIsoMapFm (zfNat 3) (zfNat 4) (zfNat 2) (zfNat 1) (zfNat 0)))))
    (zfNeg_mem_zfFormula (exF (exF hO))) fun j _ hA' hr' x hx ↦ ?_
  have he := cM3 hx hA' hr'; rw [sats_neg_iff (exF (exF hO)) he]
  exact not_congr (sats_exists_rule (exF hO) he fun i hi ↦ sats_exists_rule hO (cM hi he)
    fun f hf ↦ by
      rw [sats_ordIsoMapFm_iff (nM 3) (nM 4) (nM 2) (one_mem_zfLength_cons2 he) (nM 0)
        (cM hf (cM hi he)) (isTransitive_lSet j)]
      simp)
/-- Separation in `L` for initial-segment order-type graph (`IsMBasic.ordIsoImgSep`). -/
theorem ordIsoImgSep_lClass {A r : ZFSet.{u}} (hA : A ∈ lClass) (hr : r ∈ lClass) :
    SeparationAx lClass (fun p ↦ ∃ x ∈ lClass, x ∈ A ∧ ∃ i ∈ lClass, ∃ f ∈ lClass,
      isOrdIsoMap lClass A r x i f ∧ isPair lClass x i p) := by
  have hO := ordIsoMapFm_mem_zfFormula (nM 4) (nM 5) (nM 2) (nM 1) (nM 0)
  have hP := pairFm_mem_zfFormula (nM 2) (nM 1) (nM 3); have hOP := zfAnd_mem_zfFormula hO hP
  have hB := zfAnd_mem_zfFormula (memF (nM 0) (nM 2)) (exF (exF hOP))
  refine sep2 (fun j p ↦ ∃ x ∈ lSet j, x ∈ A ∧ ∃ i ∈ lSet j, ∃ f ∈ lSet j,
      isOrdIsoMap (lSet j : ZFClass.{u}) A r x i f ∧ isPair (lSet j : ZFClass.{u}) x i p) hA hr
    (refl_ex_mem (reflects_exists (reflects_exists (reflects_and (isOrdIsoMap_reflection _ _ _ _ _)
      (isPair_reflection _ _ _))))) (zfExists (zfAnd (zfMember (zfNat 0) (zfNat 2)) (zfExists
    (zfExists (zfAnd (ordIsoMapFm (zfNat 4) (zfNat 5) (zfNat 2) (zfNat 1) (zfNat 0))
      (pairFm (zfNat 2) (zfNat 1) (zfNat 3))))))) (exF hB) fun j _ hA' hr' p hp ↦ ?_
  have he := cM3 hp hA' hr'; refine sats_exists_rule hB he fun x hx ↦ ?_
  have hx' := cM hx he; refine sats_and_rule (memF (nM 0) (nM 2)) (exF (exF hOP)) hx'
    (by simp [hx, he]) (sats_exists_rule (exF hOP) hx' fun i hi ↦ sats_exists_rule hOP
      (cM hi hx') fun f hf ↦ ?_)
  have hf' := cM hf (cM hi hx'); refine sats_and_rule hO hP hf' ?_ (by simp [hf, hi, hx, he])
  rw [sats_ordIsoMapFm_iff (nM 4) (nM 5) (nM 2) (one_mem_zfLength_cons2 hx') (nM 0) hf'
    (isTransitive_lSet j)]; simp

/-- Gödel's constructible universe `lClass` satisfies `IsMBasic` (`§6.4`). -/
instance instIsMBasicLClass : IsMBasic (lClass.{u}) where
  interSep _ := interSep_lClass; diffSep _ := diffSep_lClass
  cartprodSep _ hA _ := cartprodSep_lClass hA; imageSep _ hA _ := imageSep_lClass hA
  converseSep _ := converseSep_lClass; restrictionSep _ := restrictionSep_lClass
  compSep _ hr _ := compSep_lClass hr; predSep _ hr _ := predSep_lClass hr
  memrelSep := memrelSep_lClass; funspaceSuccSep _ hn _ := funspaceSuccSep_lClass hn
  rtranclSep _ hA _ := rtranclSep_lClass hA; ordIsoSep _ hA _ := ordIsoSep_lClass hA
  ordIsoImgSep _ hA _ := ordIsoImgSep_lClass hA

end WithIrreducibleFormula

end Papers.arxiv_2104_12674
