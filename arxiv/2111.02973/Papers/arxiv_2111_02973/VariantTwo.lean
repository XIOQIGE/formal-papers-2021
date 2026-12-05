module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Coopman, Martin Rubey, "An
   equidistribution involving invisible inversions", arXiv:2111.02973 (v1),
   https://arxiv.org/abs/2111.02973. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02973.ExceedanceProperties

/-!
# Second-Variant Bijection $\chi_2(\pi)$ on Weak Deficiencies

This module formalizes Section 4 and Section 4.2 of Coopman and Rubey (`arXiv:2111.02973v1`),
constructing the second-variant bijection $\chi_2 : \mathfrak{S}_n \to \mathfrak{S}_n$ extending
$\chi_e(\pi)$ on weak deficiencies (`π.runTopSet`):

1. **Computable chain construction**: `chi2Tops`, `chi2StepVal`,
   `chi2Step`, `chi2ChainAux`, and `chi2Chain`, iterating over
   `π.runTopSet` in increasing order starting from `π.chiE`. At `t = ts[r]`, if `π.descRunOf t` is
   the first run in `π.remainingDescRuns t.val`, we extend by `f.iterPreimage t`; otherwise we
   locate the run bottom `a` of the preceding remaining run in `B` and extend by `S[i]`.
2. **Section 4.2 well-definedness**: `chi2Step_wellDefined`, showing that when
   `0 < idx`, the number of elements `< t` in `B` equals the number of elements `< t` in `S`, so
   `i < S.length`, `S[i] < t`, `S[i] ∈ f.imgᶜ \ {f.iterPreimage t}`, and
   `∃ t' ∉ f.dom, t < t' ∧ f.iterPreimage t' = S[i]`.
3. **Total permutation and statistic preservation**: `chi2`,
   `chi2_agrees_chiE`, `weakDeficiencySet_chi2`, `weakDeficiencyValues_chi2`,
   `invisibleInversionBottoms_chi2`, `invisibleInversionCount_chi2`, `globalAscents_chi2`, and
   `cycleMaxima_chi2` (`π.chi2.cycleMaxima = π.leftToRightMaxValues`).
4. **Injectivity and bijectivity**: `chi2_injective` and `chi2_bijective`.
5. **Non-vacuity witnesses**: `Fin 9` running example `[4, 1, 8, 5, 7, 6, 2, 0, 3] ↦
   [2, 6, 4, 0, 3, 7, 8, 1, 5]` and a `Fin 4` witness with nontrivial global ascent `1`.

All results are proved under standard Lean axioms.

## Main declarations

- `chi2Tops`, `chi2StepVal`, `chi2Step`,
  `chi2ChainAux`, `chi2Chain`, `chi2Chain_zero`,
  `chi2Chain_succ`, `chi2Chain_last_dom`.
- `chi2Step_wellDefined`, `chi2`, `chi2_def`.
- `chi2_agrees_chiE`, `weakDeficiencySet_chi2`,
  `weakDeficiencyValues_chi2`, `invisibleInversionBottoms_chi2`,
  `invisibleInversionCount_chi2`, `globalAscents_chi2`,
  `cycleMaxima_chi2`.
- `chi2_injective`, `chi2_bijective`.

## Source correspondence

* `invisible-inversions.tex` (`arXiv:2111.02973v1`), Section 4:
  * Section 4 construction & `` step ``:
    `chi2Tops`, `chi2StepVal`, `chi2Step`, `chi2Chain`, `chi2`.
  * Section 4.2 unlabelled Lemma: `chi2Step_wellDefined`.
  * Section 4 unlabelled Lemma & ``:
    `chi2_agrees_chiE`, `weakDeficiencySet_chi2`, `weakDeficiencyValues_chi2`,
    `invisibleInversionBottoms_chi2`, `globalAscents_chi2`, `cycleMaxima_chi2`.
  * ``: `chi2_injective`, `chi2_bijective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_02973

open Equiv Equiv.Perm

section Helpers

private lemma pairwise_lt_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa [Fin.lt_def] using hij

private lemma idxOf_eq_filter_lt_length {n : ℕ} {L : List (Fin n)} (hL : L.Pairwise (· < ·))
    {a : Fin n} (ha : a ∈ L) : L.idxOf a = (L.filter (· < a)).length := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hnil : xs.filter (· < a) = [] := List.filter_eq_nil_iff.mpr fun y hy ↦ by
        simp [not_lt_of_gt (List.rel_of_pairwise_cons hL hy)]
      rw [List.idxOf_cons_self, List.filter_cons_of_neg (by simp), hnil, List.length_nil]
    · have hxa : x < a := List.rel_of_pairwise_cons hL ha'
      rw [List.idxOf_cons_ne _ hxa.ne, List.filter_cons_of_pos (by simp [hxa]),
        List.length_cons, ih hL.tail ha']

private lemma lt_of_pairwise_lt_filter_lt {n : ℕ} {S : List (Fin n)} (hS : S.Pairwise (· < ·))
    {t : Fin n} {d : ℕ} (hd : d < (S.filter (· < t)).length) :
    ∃ hlen : d < S.length, S[d] < t := by
  have hlen : d < S.length := lt_of_lt_of_le hd (List.length_filter_le _ _)
  refine ⟨hlen, ?_⟩
  by_contra hnot; rw [not_lt] at hnot
  have hdrop : (S.drop d).filter (· < t) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx; rw [decide_eq_true_eq, not_lt]
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hdj : d + j < S.length := by rw [List.length_drop] at hj; omega
    rw [List.getElem_drop]
    rcases eq_or_lt_of_le (Nat.le_add_right d j) with heq | hlt
    · exact (show S[d + j] = S[d] by congr 1; omega) ▸ hnot
    · exact hnot.trans (hS.rel_getElem_of_lt hlen hdj hlt).le
  have hfilt : S.filter (· < t) = (S.take d).filter (· < t) := by
    conv_lhs => rw [← List.take_append_drop d S, List.filter_append, hdrop, List.append_nil]
  have hle : (S.filter (· < t)).length ≤ (S.take d).length := by
    rw [hfilt]; exact List.length_filter_le _ _
  have hle_d : (S.take d).length ≤ d := List.length_take_le d S
  omega

private lemma filter_lt_length_lt_of_mem {n : ℕ} {L : List (Fin n)} (hnd : L.Nodup)
    {a t : Fin n} (ha : a ∈ L) (hat : a < t) :
    (L.filter (· < a)).length < (L.filter (· < t)).length := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _), ← List.toFinset_card_of_nodup (hnd.filter _)]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx ↦ ?_).mpr ?_)
  · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx ⊢
    exact ⟨hx.1, hx.2.trans hat⟩
  · refine ⟨a, ?_, ?_⟩ <;> simp [ha, hat]

end Helpers

/-! ### 1. Computable step and chain construction -/

section ChainConstruction

variable {n : ℕ}

/-- The strictly increasing list of run tops `runTopSet π` of `π : Perm (Fin n)`. -/
def chi2Tops (π : Perm (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun t ↦ decide (t ∈ (runTopSet π))
/-- Definitional unfolding of `chi2Tops`. -/
lemma chi2Tops_def (π : Perm (Fin n)) :
    (chi2Tops π) = (List.finRange n).filter fun t ↦ decide (t ∈ (runTopSet π)) := rfl
/-- Membership in `chi2Tops π` is equivalent to membership in `runTopSet π`. -/
@[simp, grind =] lemma mem_chi2Tops_iff (π : Perm (Fin n)) (t : Fin n) :
    t ∈ (chi2Tops π) ↔ t ∈ (runTopSet π) := by simp [chi2Tops_def]
/-- `chi2Tops π` is strictly increasing. -/
theorem chi2Tops_pairwise (π : Perm (Fin n)) : (chi2Tops π).Pairwise (· < ·) :=
  (pairwise_lt_finRange n).filter _
/-- `chi2Tops π` has no duplicate elements. -/
theorem chi2Tops_nodup (π : Perm (Fin n)) : (chi2Tops π).Nodup :=
  (List.nodup_finRange n).filter _
/-- The length of `chi2Tops π` equals `(runTopSet π).card`. -/
@[simp, grind =] theorem length_chi2Tops (π : Perm (Fin n)) :
    (chi2Tops π).length = (runTopSet π).card := by
  rw [← List.toFinset_card_of_nodup (chi2Tops_nodup π)]; congr 1; ext t; simp

/-- Next image value assigned at run top `t` to partial permutation `f` in the second variant
`χ₂(π)`. -/
def chi2StepVal (π : Perm (Fin n)) (t : Fin n) (f : PartialPerm n) : Fin n :=
  let L := (remainingDescRuns π) t.val
  let idx := L.idxOf (descRunOf π t)
  if idx = 0 then f.iterPreimage t
  else
    let a := (L[idx - 1]?.bind List.getLast?).getD t
    let B := (List.finRange n).filter fun b ↦ decide (b ∈ (runBottomSet π) ∧ t < (runPair π) b)
    let i := B.idxOf a
    let s := f.iterPreimage t
    let S := (List.finRange n).filter fun y ↦ decide (y ∉ f.img ∧ y ≠ s)
    S[i]?.getD s

/-- Definitional unfolding of `chi2StepVal`. -/
lemma chi2StepVal_def (π : Perm (Fin n)) (t : Fin n) (f : PartialPerm n) :
    (chi2StepVal π) t f =
      let L := (remainingDescRuns π) t.val
      let idx := L.idxOf (descRunOf π t)
      if idx = 0 then f.iterPreimage t
      else
        let a := (L[idx - 1]?.bind List.getLast?).getD t
        let B := (List.finRange n).filter fun b ↦ decide (b ∈ (runBottomSet π) ∧ t < (runPair π) b)
        let i := B.idxOf a
        let s := f.iterPreimage t
        let S := (List.finRange n).filter fun y ↦ decide (y ∉ f.img ∧ y ≠ s)
        S[i]?.getD s := rfl

/-- Single computable extension step of `χ₂(π)` at run top `t`. -/
def chi2Step (π : Perm (Fin n)) (t : Fin n) (f : PartialPerm n) : PartialPerm n where
  toFun x :=
    if x = t then
      if f.toFun t = none then
        let d := (chi2StepVal π) t f
        if d ∉ f.img then some d else none
      else f.toFun t
    else f.toFun x
  injOn_isSome := by
    intro x y z hx hy
    by_cases hxt : x = t <;> by_cases hyt : y = t
    · exact hxt.trans hyt.symm
    · simp only [hxt, ↓reduceIte] at hx
      simp only [hyt, ↓reduceIte] at hy
      split_ifs at hx with ht hd
      · exact (hd (PartialPerm.mem_img_iff.mpr ⟨y, (Option.some.inj hx) ▸ hy⟩)).elim
      · exact hxt.trans (f.injOn_isSome hx hy)
    · simp only [hxt, ↓reduceIte] at hx
      simp only [hyt, ↓reduceIte] at hy
      split_ifs at hy with ht hd
      · exact (hd (PartialPerm.mem_img_iff.mpr ⟨x, (Option.some.inj hy) ▸ hx⟩)).elim
      · exact (f.injOn_isSome hx hy).trans hyt.symm
    · simp only [hxt, hyt, ↓reduceIte] at hx hy
      exact f.injOn_isSome hx hy

/-- Definitional unfolding of `chi2Step`. -/
lemma chi2Step_def (π : Perm (Fin n)) (t : Fin n) (f : PartialPerm n) (x : Fin n) :
    (chi2Step π t f).toFun x =
      if x = t then
        if f.toFun t = none then
          let d := (chi2StepVal π) t f
          if d ∉ f.img then some d else none
        else f.toFun t
      else f.toFun x := rfl

/-- When `f.toFun t = none` and `(chi2StepVal π) t f ∉ f.img`, `(chi2Step π) t f` reduces to
`f.extend`. -/
lemma chi2Step_eq_extend {π : Perm (Fin n)} {t : Fin n} {f : PartialPerm n}
    (ht : f.toFun t = none) (hd : (chi2StepVal π) t f ∉ f.img) :
    (chi2Step π) t f = f.extend t (chi2StepVal π t f) ht hd := by
  refine PartialPerm.ext (funext fun x ↦ ?_)
  rw [chi2Step_def, PartialPerm.extend_toFun]
  by_cases hxt : x = t <;> simp [hxt, ht, hd]

/-- Auxiliary step-indexed chain building `χ₂(π)` from `chiE π`. -/
def chi2ChainAux (π : Perm (Fin n)) : ℕ → PartialPerm n
  | 0 => (chiE π)
  | k + 1 =>
    match (chi2Tops π)[k]? with
    | some t => (chi2Step π) t (chi2ChainAux π k)
    | none => (chi2ChainAux π) k

/-- Base case `(chi2ChainAux π) 0 = (chiE π)`. -/
@[simp, grind =] lemma chi2ChainAux_zero (π : Perm (Fin n)) : (chi2ChainAux π) 0 = (chiE π) := rfl
/-- Step formula for `(chi2ChainAux π) (k + 1)` when `k < (chi2Tops π).length`. -/
lemma chi2ChainAux_succ_of_lt (π : Perm (Fin n)) {k : ℕ} (hk : k < (chi2Tops π).length) :
    (chi2ChainAux π) (k + 1) = (chi2Step π) ((chi2Tops π)[k]'hk) (chi2ChainAux π k) := by
  change (match (chi2Tops π)[k]? with
    | some t => (chi2Step π) t (chi2ChainAux π k)
    | none => (chi2ChainAux π) k) = _
  rw [List.getElem?_eq_getElem hk]

/-- The finite chain `chi2Chain π : Fin ((chi2Tops π).length + 1) → PartialPerm n` starting at
`chiE π` and extending sequentially over `chi2Tops π`. -/
def chi2Chain (π : Perm (Fin n)) (r : Fin ((chi2Tops π).length + 1)) : PartialPerm n :=
  (chi2ChainAux π) r.val
/-- Definitional unfolding of `chi2Chain`. -/
lemma chi2Chain_def (π : Perm (Fin n)) (r : Fin ((chi2Tops π).length + 1)) :
    (chi2Chain π) r = (chi2ChainAux π) r.val := rfl
/-- Initial stage of `chi2Chain π` equals `chiE π`. -/
@[simp, grind =] lemma chi2Chain_zero (π : Perm (Fin n)) : (chi2Chain π) 0 = (chiE π) := rfl
/-- Successor recurrence for `chi2Chain π`. -/
@[simp, grind =] lemma chi2Chain_succ (π : Perm (Fin n)) (r : Fin (chi2Tops π).length) :
    (chi2Chain π) r.succ = (chi2Step π) (chi2Tops π)[r] (chi2Chain π r.castSucc) := by
  rw [chi2Chain_def, Fin.val_succ, chi2ChainAux_succ_of_lt π r.isLt]; rfl

end ChainConstruction

/-! ### 2. Well-definedness and invariants of `chi2Chain` (Section 4.2) -/

section WellDefinedness

variable {n : ℕ}

private lemma chi2_pathBound_of_inv {π : Perm (Fin n)} {k : ℕ} (hk : k < (chi2Tops π).length)
    {f : PartialPerm n}
    (hdom : ∀ x : Fin n, x ∈ f.dom ↔
      x ∉ (runTopSet π) ∨ ∃ (j : ℕ) (hj : j < k), (chi2Tops π)[j]'(lt_trans hj hk) = x)
    (hle : ∀ u ∈ f.dom, ∀ v : Fin n, f.toFun u = some v → u < v ∨ (u ∈ (runTopSet π) ∧ v ≤ u)) :
    ∀ u ∈ f.dom, ∀ v : Fin n, f.toFun u = some v →
      u < v ∨ (u < (chi2Tops π)[k] ∧ v ≤ u) := by
  intro u hu v huv
  rcases hle u hu v huv with hlt | ⟨hu_top, hvu⟩
  · exact Or.inl hlt
  · obtain hnot | ⟨j, hj, rfl⟩ := (hdom u).mp hu
    · exact absurd hu_top hnot
    · exact Or.inr ⟨(chi2Tops_pairwise π).rel_getElem_of_lt (lt_trans hj hk) hk hj, hvu⟩

private lemma chi2_card_Ball_eq_compl_img {π : Perm (Fin n)} {k : ℕ} (hk : k < (chi2Tops π).length)
    {f : PartialPerm n}
    (hdom : ∀ x : Fin n, x ∈ f.dom ↔
      x ∉ (runTopSet π) ∨ ∃ (j : ℕ) (hj : j < k), (chi2Tops π)[j]'(lt_trans hj hk) = x) :
    ((runBottomSet π).filter fun b ↦ (chi2Tops π)[k] ≤ (runPair π) b).card = (f.imgᶜ).card := by
  let t := (chi2Tops π)[k]
  let B_all : Finset (Fin n) := (runBottomSet π).filter fun b ↦ t ≤ (runPair π) b
  have hremoved_bot : (runBottomSet π \ B_all).card = k := by
    rw [← Fintype.card_fin k]; symm
    refine Finset.card_bij
      (fun (j : Fin k) _ ↦ (runBottomOf π) ((chi2Tops π)[j.1]'(lt_trans j.isLt hk))) ?_ ?_ ?_
    · intro j _
      have hj_top : (chi2Tops π)[j.1]'(lt_trans j.isLt hk) ∈ (runTopSet π) :=
        (mem_chi2Tops_iff π _).mp (List.getElem_mem _)
      rw [Finset.mem_sdiff, Finset.mem_filter]
      refine ⟨(runBottomOf_mem_runBottomSet π) _, fun ⟨_, hle⟩ ↦ ?_⟩
      rw [runPair_runBottomOf hj_top] at hle
      exact absurd hle (not_le_of_gt
        ((chi2Tops_pairwise π).rel_getElem_of_lt (lt_trans j.isLt hk) hk j.isLt))
    · intro j₁ _ j₂ _ heq
      have hpair := congrArg (runPair π) heq
      rw [runPair_runBottomOf ((mem_chi2Tops_iff π _).mp (List.getElem_mem _)),
        runPair_runBottomOf ((mem_chi2Tops_iff π _).mp (List.getElem_mem _))] at hpair
      exact Fin.ext (((chi2Tops_nodup π).getElem_inj_iff).mp hpair)
    · intro b hb; rw [Finset.mem_sdiff, Finset.mem_filter] at hb
      obtain ⟨m, hm, hmeq⟩ := List.mem_iff_getElem.mp
        ((mem_chi2Tops_iff π _).mpr (runPair_mem_runTopSet π b))
      have hpair_lt : (runPair π) b < t := not_le.mp fun hle ↦ hb.2 ⟨hb.1, hle⟩
      have hmk : m < k := by
        by_contra hge; rw [not_lt] at hge
        rcases eq_or_lt_of_le hge with rfl | hkm
        · exact hpair_lt.ne hmeq.symm
        · exact absurd (hmeq.symm ▸ hpair_lt)
            (not_lt_of_gt ((chi2Tops_pairwise π).rel_getElem_of_lt hk hm hkm))
      exact ⟨⟨m, hmk⟩, Finset.mem_univ _, by rw [hmeq, runBottomOf_runPair hb.1]⟩
  have hremoved_top : (runTopSet π \ f.domᶜ).card = k := by
    rw [← Fintype.card_fin k]; symm
    refine Finset.card_bij (fun (j : Fin k) _ ↦ (chi2Tops π)[j.1]'(lt_trans j.isLt hk)) ?_ ?_ ?_
    · intro j _; rw [Finset.mem_sdiff, Finset.mem_compl, not_not]
      exact ⟨(mem_chi2Tops_iff π _).mp (List.getElem_mem _),
        (hdom _).mpr (Or.inr ⟨j.1, j.isLt, rfl⟩)⟩
    · intro j₁ _ j₂ _ heq; exact Fin.ext (((chi2Tops_nodup π).getElem_inj_iff).mp heq)
    · intro x hx; rw [Finset.mem_sdiff, Finset.mem_compl, not_not] at hx
      obtain hnot | ⟨j, hj, rfl⟩ := (hdom x).mp hx.2
      · exact absurd hx.1 hnot
      · exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
  have h1 :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (runBottomSet π) : B_all ⊆ _)
  have hcompl_sub : f.domᶜ ⊆ (runTopSet π) := fun x hx ↦ by
    by_contra hx_not; exact Finset.mem_compl.mp hx ((hdom x).mpr (Or.inl hx_not))
  have h2 := Finset.card_sdiff_add_card_eq_card hcompl_sub
  rw [hremoved_bot] at h1
  rw [hremoved_top, ← (card_runBottomSet_eq_card_runTopSet π), f.card_compl_dom_eq_card_compl_img]
    at h2
  exact Nat.add_left_cancel (h1.trans h2.symm)

private lemma chi2_balance_at_step {π : Perm (Fin n)} {k : ℕ} (hk : k < (chi2Tops π).length)
    {f : PartialPerm n}
    (hdom : ∀ x : Fin n, x ∈ f.dom ↔
      x ∉ (runTopSet π) ∨ ∃ (j : ℕ) (hj : j < k), (chi2Tops π)[j]'(lt_trans hj hk) = x)
    (himg_sub : ∀ y : Fin n, y ∉ (runBottomSet π) → y ∈ f.img)
    (himg_le : ∀ y ∈ f.img,
      y ∉ (runBottomSet π) ∨ ∃ (j : ℕ) (hj : j < k), y ≤ (chi2Tops π)[j]'(lt_trans hj hk))
    (hinv : ∀ u ∈ f.dom, ∀ v : Fin n, f.toFun u = some v →
      u < v ∨ (u < (chi2Tops π)[k] ∧ v ≤ u)) :
    let t := (chi2Tops π)[k]
    let B := (List.finRange n).filter fun b ↦ decide (b ∈ (runBottomSet π) ∧ t < (runPair π) b)
    let S := (List.finRange n).filter fun y ↦ decide (y ∉ f.img ∧ y ≠ f.iterPreimage t)
    (B.filter (· < t)).length = (S.filter (· < t)).length := by
  intro t B S
  have ht_top : t ∈ (runTopSet π) := (mem_chi2Tops_iff π t).mp (List.getElem_mem hk)
  have ht_not_dom : t ∉ f.dom := by
    rw [hdom]; rintro (hnot | ⟨j, hj, heq⟩)
    · exact hnot ht_top
    · exact ((chi2Tops_pairwise π).rel_getElem_of_lt (lt_trans hj hk) hk hj).ne heq
  have ht_none : f.toFun t = none := PartialPerm.notMem_dom_iff.mp ht_not_dom
  let B_all : Finset (Fin n) := (runBottomSet π).filter fun b ↦ t ≤ (runPair π) b
  let B_fs : Finset (Fin n) := B_all.erase (runBottomOf π t)
  let S_fs : Finset (Fin n) := (f.imgᶜ).erase (f.iterPreimage t)
  have hB_eq : B.toFinset = B_fs := by
    ext b; simp only [B, B_fs, B_all, List.mem_toFinset, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, Finset.mem_erase, Finset.mem_filter]
    refine ⟨fun ⟨hb_bot, hlt⟩ ↦ ⟨fun heq ↦ ?_, hb_bot, hlt.le⟩, fun ⟨hne, hb_bot, hle⟩ ↦
      ⟨hb_bot, lt_of_le_of_ne hle fun heq ↦ hne ?_⟩⟩
    · have hpair := congrArg (runPair π) heq
      rw [runPair_runBottomOf ht_top] at hpair; exact hlt.ne hpair.symm
    · have hbot := congrArg (runBottomOf π) heq
      rw [runBottomOf_runPair hb_bot] at hbot; exact hbot.symm
  have hS_eq : S.toFinset = S_fs := by
    ext y; simp only [S, S_fs, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, Finset.mem_erase, Finset.mem_compl, and_comm]
  have hcard_Ball_img : B_all.card = (f.imgᶜ).card := chi2_card_Ball_eq_compl_img hk hdom
  have hge_eq : B_all.filter (t ≤ ·) = (f.imgᶜ).filter (t ≤ ·) := by
    ext y; simp only [B_all, Finset.mem_filter, Finset.mem_compl]
    refine ⟨fun ⟨⟨hy_bot, _⟩, hty⟩ ↦ ⟨fun hy_img ↦ ?_, hty⟩, fun ⟨hy_not_img, hty⟩ ↦ ?_⟩
    · rcases himg_le y hy_img with hy_not | ⟨j, hj, hy_le⟩
      · exact hy_not hy_bot
      · exact absurd (hty.trans hy_le)
          (not_le_of_gt ((chi2Tops_pairwise π).rel_getElem_of_lt (lt_trans hj hk) hk hj))
    · have hy_bot : y ∈ (runBottomSet π) := by
        by_contra hy_not; exact hy_not_img (himg_sub y hy_not)
      exact ⟨⟨hy_bot, hty.trans (self_le_runTopOf π y)⟩, hty⟩
  have hpart : ∀ (U : Finset (Fin n)),
      (U.filter (· < t)).card + (U.filter (t ≤ ·)).card = U.card := fun U ↦ by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Finset.mem_filter] at h1 h2; exact absurd h1.2 (not_lt_of_ge h2.2))]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ (lt_or_ge x t).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩
  have hlt_all : (B_all.filter (· < t)).card = ((f.imgᶜ).filter (· < t)).card := by
    have h1 := hpart B_all; have h2 := hpart f.imgᶜ; rw [hge_eq] at h1; omega
  have hbot_mem_Ball : (runBottomOf π) t ∈ B_all :=
    Finset.mem_filter.mpr ⟨(runBottomOf_mem_runBottomSet π) t, by rw [runPair_runBottomOf ht_top]⟩
  have hiter_mem_compl : f.iterPreimage t ∈ f.imgᶜ :=
    Finset.mem_compl.mpr (f.iterPreimage_notMem_img ht_none)
  have hlen_B : (B.filter (· < t)).length = (B_fs.filter (· < t)).card := by
    rw [← List.toFinset_card_of_nodup (((List.nodup_finRange n).filter _).filter _)]
    congr 1; rw [← hB_eq]; ext b; simp [B]; tauto
  have hlen_S : (S.filter (· < t)).length = (S_fs.filter (· < t)).card := by
    rw [← List.toFinset_card_of_nodup (((List.nodup_finRange n).filter _).filter _)]
    congr 1; rw [← hS_eq]; ext y; simp [S]; tauto
  rw [hlen_B, hlen_S]
  by_cases ht_bot : t ∈ (runBottomSet π)
  · have hbot_eq : (runBottomOf π) t = t := (runBottomOf_eq_self_iff π t).mpr ht_bot
    have ht_not_img : t ∉ f.img := fun ht_img ↦ by
      rcases himg_le t ht_img with hnot | ⟨j, hj, hle⟩
      · exact hnot ht_bot
      · exact absurd hle (not_le_of_gt
          ((chi2Tops_pairwise π).rel_getElem_of_lt (lt_trans hj hk) hk hj))
    have hiter_eq : f.iterPreimage t = t := f.iterPreimage_eq_self_of_notMem_img ht_not_img
    have hB_filt : B_fs.filter (· < t) = B_all.filter (· < t) := by
      ext b; simp only [B_fs, Finset.mem_filter, Finset.mem_erase, hbot_eq]
      exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.ne, h.1⟩, h.2⟩⟩
    have hS_filt : S_fs.filter (· < t) = (f.imgᶜ).filter (· < t) := by
      ext y; simp only [S_fs, Finset.mem_filter, Finset.mem_erase, hiter_eq]
      exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.ne, h.1⟩, h.2⟩⟩
    rw [hB_filt, hS_filt, hlt_all]
  · have hbot_lt : (runBottomOf π) t < t :=
      lt_of_le_of_ne (runBottomOf_le_self π t) fun h ↦ ht_bot ((runBottomOf_eq_self_iff π t).mp h)
    have ht_img : t ∈ f.img := himg_sub t ht_bot
    have hiter_lt : f.iterPreimage t < t := f.iterPreimage_lt_of_mem_img hinv ht_not_dom ht_img
    have hB_filt : B_fs.filter (· < t) = (B_all.filter (· < t)).erase (runBottomOf π t) := by
      ext b; simp only [B_fs, Finset.mem_filter, Finset.mem_erase]; tauto
    have hS_filt : S_fs.filter (· < t) = ((f.imgᶜ).filter (· < t)).erase (f.iterPreimage t) := by
      ext y; simp only [S_fs, Finset.mem_filter, Finset.mem_erase]; tauto
    rw [hB_filt, hS_filt,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hbot_mem_Ball, hbot_lt⟩),
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hiter_mem_compl, hiter_lt⟩), hlt_all]

private lemma chi2_pos_branch_aux {π : Perm (Fin n)} {k : ℕ} (hk : k < (chi2Tops π).length)
    {f : PartialPerm n}
    (hdom : ∀ x : Fin n, x ∈ f.dom ↔
      x ∉ (runTopSet π) ∨ ∃ (j : ℕ) (hj : j < k), (chi2Tops π)[j]'(lt_trans hj hk) = x)
    (himg_sub : ∀ y : Fin n, y ∉ (runBottomSet π) → y ∈ f.img)
    (himg_le : ∀ y ∈ f.img,
      y ∉ (runBottomSet π) ∨ ∃ (j : ℕ) (hj : j < k), y ≤ (chi2Tops π)[j]'(lt_trans hj hk))
    (hle : ∀ u ∈ f.dom, ∀ v : Fin n, f.toFun u = some v → u < v ∨ (u ∈ (runTopSet π) ∧ v ≤ u))
    (hidx : 0 < (remainingDescRuns π ((chi2Tops π)[k]).val).idxOf (descRunOf π (chi2Tops π)[k])) :
    let t := (chi2Tops π)[k]
    let L := (remainingDescRuns π) t.val
    let idx := L.idxOf (descRunOf π t)
    let a := (L[idx - 1]'(prev_idx_lt_length_remainingDescRuns
      ((mem_chi2Tops_iff π t).mp (List.getElem_mem hk)))).getLast
      (ne_nil_of_mem_remainingDescRuns (List.getElem_mem _))
    let B := (List.finRange n).filter fun b ↦ decide (b ∈ (runBottomSet π) ∧ t < (runPair π) b)
    let i := B.idxOf a
    let S := (List.finRange n).filter fun y ↦ decide (y ∉ f.img ∧ y ≠ f.iterPreimage t)
    (B.filter (· < t)).length = (S.filter (· < t)).length ∧
      ∃ hi : i < S.length,
        S[i] < t ∧ S[i] ∉ f.img ∧ S[i] ≠ f.iterPreimage t ∧ (chi2StepVal π) t f = S[i] := by
  intro t L idx a B i S
  have ht_top : t ∈ (runTopSet π) := (mem_chi2Tops_iff π t).mp (List.getElem_mem hk)
  have hinv := chi2_pathBound_of_inv hk hdom hle
  have hbal := chi2_balance_at_step hk hdom himg_sub himg_le hinv
  have ha_lt : a < t := getLast_prev_remainingDescRuns_lt ht_top hidx
  have ha_bot : a ∈ (runBottomSet π) := getLast_prev_remainingDescRuns_mem_runBottomSet ht_top
  have hta : t < (runPair π) a := by
    rw [runPair_def]; exact lt_runTopOf_getLast_prev_remainingDescRuns ht_top hidx
  have ha_B : a ∈ B := by simp [B, ha_bot, hta]
  have hB_pw : B.Pairwise (· < ·) := (pairwise_lt_finRange n).filter _
  have hS_pw : S.Pairwise (· < ·) := (pairwise_lt_finRange n).filter _
  have hB_nd : B.Nodup := (List.nodup_finRange n).filter _
  have hi_filt : i < (S.filter (· < t)).length := by
    dsimp only [i]; rw [← hbal, idxOf_eq_filter_lt_length hB_pw ha_B]
    exact filter_lt_length_lt_of_mem hB_nd ha_B ha_lt
  obtain ⟨hi_len, hSi_lt⟩ := lt_of_pairwise_lt_filter_lt hS_pw hi_filt
  have hSi_mem : S[i]'hi_len ∈ S := List.getElem_mem hi_len
  simp only [S, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hSi_mem
  have hprev_lt : idx - 1 < L.length := prev_idx_lt_length_remainingDescRuns ht_top
  have hne_prev : L[idx - 1]'hprev_lt ≠ [] :=
    ne_nil_of_mem_remainingDescRuns (List.getElem_mem hprev_lt)
  have ha_eq : (L[idx - 1]?.bind List.getLast?).getD t = a := by
    rw [List.getElem?_eq_getElem hprev_lt, Option.bind_some,
      List.getLast?_eq_some_getLast hne_prev, Option.getD_some]
  have hval : (chi2StepVal π) t f = S[i]'hi_len := by
    rw [chi2StepVal_def]; dsimp only
    rw [ite_eq_right (fun h ↦ absurd h hidx.ne'), ha_eq, List.getElem?_eq_getElem hi_len,
      Option.getD_some]
  exact ⟨hbal, hi_len, hSi_lt, hSi_mem.1, hSi_mem.2, hval⟩

private lemma chi2_step_prop {π : Perm (Fin n)} {k : ℕ} (hk : k < (chi2Tops π).length)
    {f : PartialPerm n}
    (hdom : ∀ x : Fin n, x ∈ f.dom ↔
      x ∉ (runTopSet π) ∨ ∃ (j : ℕ) (hj : j < k), (chi2Tops π)[j]'(lt_trans hj hk) = x)
    (himg_sub : ∀ y : Fin n, y ∉ (runBottomSet π) → y ∈ f.img)
    (himg_le : ∀ y ∈ f.img,
      y ∉ (runBottomSet π) ∨ ∃ (j : ℕ) (hj : j < k), y ≤ (chi2Tops π)[j]'(lt_trans hj hk))
    (hle : ∀ u ∈ f.dom, ∀ v : Fin n, f.toFun u = some v → u < v ∨ (u ∈ (runTopSet π) ∧ v ≤ u)) :
    let t := (chi2Tops π)[k]
    let d := (chi2StepVal π) t f
    f.toFun t = none ∧ d ∉ f.img ∧ d ≤ t := by
  intro t d
  have ht_top : t ∈ (runTopSet π) := (mem_chi2Tops_iff π t).mp (List.getElem_mem hk)
  have ht_not_dom : t ∉ f.dom := by
    rw [hdom]; rintro (hnot | ⟨j, hj, heq⟩)
    · exact hnot ht_top
    · exact ((chi2Tops_pairwise π).rel_getElem_of_lt (lt_trans hj hk) hk hj).ne heq
  have ht_none : f.toFun t = none := PartialPerm.notMem_dom_iff.mp ht_not_dom
  have hinv := chi2_pathBound_of_inv hk hdom hle
  refine ⟨ht_none, ?_⟩
  by_cases hidx : (remainingDescRuns π t.val).idxOf (descRunOf π t) = 0
  · have hd_eq : d = f.iterPreimage t := by dsimp only [d]; rw [chi2StepVal_def]; simp [hidx]
    rw [hd_eq]
    exact ⟨f.iterPreimage_notMem_img ht_none, f.iterPreimage_le_of_notMem_dom hinv ht_not_dom⟩
  · obtain ⟨_, _, hSi_lt, hSi_not_img, _, hval⟩ :=
      chi2_pos_branch_aux hk hdom himg_sub himg_le hle (Nat.pos_of_ne_zero hidx)
    dsimp only [d]; rw [hval]
    exact ⟨hSi_not_img, hSi_lt.le⟩

private lemma chi2ChainAux_invariant (π : Perm (Fin n)) :
    ∀ k (hk : k ≤ (chi2Tops π).length),
      (∀ x : Fin n, x ∈ (chi2ChainAux π k).dom ↔
        x ∉ (runTopSet π) ∨ ∃ (j : ℕ) (hj : j < k), (chi2Tops π)[j]'(lt_of_lt_of_le hj hk) = x) ∧
      (∀ y : Fin n, y ∉ (runBottomSet π) → y ∈ (chi2ChainAux π k).img) ∧
      (∀ y ∈ (chi2ChainAux π k).img,
        y ∉ (runBottomSet π) ∨ ∃ (j : ℕ) (hj : j < k), y ≤ (chi2Tops π)[j]'(lt_of_lt_of_le hj hk)) ∧
      (∀ u ∈ (chi2ChainAux π k).dom, ∀ v : Fin n,
        (chi2ChainAux π k).toFun u = some v → u < v ∨ (u ∈ (runTopSet π) ∧ v ≤ u)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun x ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, fun u _ v huv ↦ ?_⟩
    · simp [chi2ChainAux_zero]
    · simp [chi2ChainAux_zero, hy]
    · rw [chi2ChainAux_zero, chiE_img, Finset.mem_compl] at hy; exact Or.inl hy
    · rw [chi2ChainAux_zero] at huv; exact Or.inl (lt_of_toFun_chiE_eq_some huv)
  | succ k ih =>
    intro hk_succ
    have hk : k < (chi2Tops π).length := hk_succ
    obtain ⟨ih_dom, ih_sub, ih_le_img, ih_le⟩ := ih hk.le
    obtain ⟨ht_none, hd_not_img, hd_le⟩ := chi2_step_prop hk ih_dom ih_sub ih_le_img ih_le
    have hsucc : (chi2ChainAux π) (k + 1) =
        (chi2ChainAux π k).extend (chi2Tops π)[k]
          (chi2StepVal π (chi2Tops π)[k] (chi2ChainAux π k)) ht_none hd_not_img := by
      rw [chi2ChainAux_succ_of_lt π hk, chi2Step_eq_extend ht_none hd_not_img]
    refine ⟨fun x ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, fun u hu v huv ↦ ?_⟩
    · rw [hsucc, PartialPerm.dom_extend, Finset.mem_insert, ih_dom]
      refine ⟨?_, ?_⟩
      · rintro (rfl | hnot | ⟨j, hj, heq⟩)
        · exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
        · exact Or.inl hnot
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, heq⟩
      · rintro (hnot | ⟨j, hj, heq⟩)
        · exact Or.inr (Or.inl hnot)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
          · exact Or.inr (Or.inr ⟨j, hj', heq⟩)
          · exact Or.inl heq.symm
    · rw [hsucc, PartialPerm.img_extend, Finset.mem_insert]; exact Or.inr (ih_sub y hy)
    · rw [hsucc, PartialPerm.img_extend, Finset.mem_insert] at hy
      rcases hy with rfl | hy_old
      · exact Or.inr ⟨k, Nat.lt_succ_self k, hd_le⟩
      · exact (ih_le_img y hy_old).imp id fun ⟨j, hj, hy_le⟩ ↦ ⟨j, Nat.lt_succ_of_lt hj, hy_le⟩
    · rw [hsucc, PartialPerm.extend_toFun] at huv
      by_cases hut : u = (chi2Tops π)[k]
      · subst hut; simp only [↓reduceIte, Option.some.injEq] at huv; subst huv
        exact Or.inr ⟨(mem_chi2Tops_iff π _).mp (List.getElem_mem hk), hd_le⟩
      · simp only [hut, ↓reduceIte] at huv
        exact ih_le u (PartialPerm.mem_dom_iff_exists.mpr ⟨v, huv⟩) v huv

private lemma chi2ChainAux_agree_of_le (π : Perm (Fin n)) :
    ∀ {k m : ℕ}, k ≤ m → m ≤ (chi2Tops π).length → ∀ x ∈ (chi2ChainAux π k).dom,
      (chi2ChainAux π m).toFun x = (chi2ChainAux π k).toFun x := by
  intro k m hkm hm x hx
  induction m with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkm; rfl
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hkm with hlt | rfl
    · have hk_le : k ≤ m := Nat.lt_succ_iff.mp hlt
      have hm_lt : m < (chi2Tops π).length := hm
      obtain ⟨hdom_k, _, _, _⟩ := chi2ChainAux_invariant π k (hk_le.trans hm_lt.le)
      obtain ⟨hdom_m, himg_sub, himg_le, hle_m⟩ := chi2ChainAux_invariant π m hm_lt.le
      obtain ⟨ht_none, hd_not_img, _⟩ := chi2_step_prop hm_lt hdom_m himg_sub himg_le hle_m
      have hx_ne : x ≠ (chi2Tops π)[m] := by
        intro heq; subst heq
        rcases (hdom_k _).mp hx with hnot | ⟨j, hj, heq'⟩
        · exact hnot ((mem_chi2Tops_iff π _).mp (List.getElem_mem hm_lt))
        · exact ((chi2Tops_pairwise π).rel_getElem_of_lt (lt_trans (lt_of_lt_of_le hj hk_le) hm_lt)
            hm_lt (lt_of_lt_of_le hj hk_le)).ne heq'
      rw [chi2ChainAux_succ_of_lt π hm_lt, chi2Step_eq_extend ht_none hd_not_img,
        PartialPerm.extend_toFun, ite_eq_right (fun h ↦ absurd h hx_ne)]
      exact ih hk_le hm_lt.le
    · rfl

/-- When `0 < (remainingDescRuns π t.val).idxOf (descRunOf π t)` at step `r`
(`t = (chi2Tops π)[r]`),
`(chi2StepVal π) t f` equals `S[i]`. -/
lemma chi2StepVal_eq_getElem_of_pos (π : Perm (Fin n)) (r : Fin (chi2Tops π).length)
    (hidx : 0 < (remainingDescRuns π ((chi2Tops π)[r]).val).idxOf (descRunOf π (chi2Tops π)[r])) :
    let t := (chi2Tops π)[r]
    let f := (chi2Chain π) r.castSucc
    let L := (remainingDescRuns π) t.val
    let idx := L.idxOf (descRunOf π t)
    let a := (L[idx - 1]'(prev_idx_lt_length_remainingDescRuns
      ((mem_chi2Tops_iff π t).mp (List.getElem_mem r.isLt)))).getLast
      (ne_nil_of_mem_remainingDescRuns (List.getElem_mem _))
    let B := (List.finRange n).filter fun b ↦ decide (b ∈ (runBottomSet π) ∧ t < (runPair π) b)
    let i := B.idxOf a
    let S := (List.finRange n).filter fun y ↦ decide (y ∉ f.img ∧ y ≠ f.iterPreimage t)
    ∃ hi : i < S.length, (chi2StepVal π) t f = S[i]'hi := by
  obtain ⟨hdom, himg_sub, himg_le, hle⟩ := chi2ChainAux_invariant π r.1 r.isLt.le
  obtain ⟨_, hi_len, _, _, _, hval⟩ :=
    chi2_pos_branch_aux r.isLt hdom himg_sub himg_le hle hidx
  exact ⟨hi_len, hval⟩

/-- At step `r` (`t = (chi2Tops π)[r]`), when `0 < idx`, the number of elements `< t` in `B`
equals the number of elements `< t` in `S`, so `i < S.length`, `S[i] < t`,
`S[i] ∈ f.imgᶜ \ {f.iterPreimage t}`, and hence
`∃ t' ∉ f.dom, t < t' ∧ f.iterPreimage t' = S[i]`. -/
theorem chi2Step_wellDefined (π : Perm (Fin n)) (r : Fin (chi2Tops π).length)
    (hidx : 0 < (remainingDescRuns π ((chi2Tops π)[r]).val).idxOf (descRunOf π (chi2Tops π)[r])) :
    let t := (chi2Tops π)[r]
    let f := (chi2Chain π) r.castSucc
    let L := (remainingDescRuns π) t.val
    let idx := L.idxOf (descRunOf π t)
    let a := (L[idx - 1]'(prev_idx_lt_length_remainingDescRuns
      ((mem_chi2Tops_iff π t).mp (List.getElem_mem r.isLt)))).getLast
      (ne_nil_of_mem_remainingDescRuns (List.getElem_mem _))
    let B := (List.finRange n).filter fun b ↦ decide (b ∈ (runBottomSet π) ∧ t < (runPair π) b)
    let i := B.idxOf a
    let S := (List.finRange n).filter fun y ↦ decide (y ∉ f.img ∧ y ≠ f.iterPreimage t)
    (B.filter (· < t)).length = (S.filter (· < t)).length ∧
      ∃ hi : i < S.length,
        S[i] < t ∧
        S[i] ∈ (f.imgᶜ \ {f.iterPreimage t} : Finset (Fin n)) ∧
        ∃ t' ∉ f.dom, t < t' ∧ f.iterPreimage t' = S[i] := by
  intro t f L idx a B i S
  obtain ⟨hdom, himg_sub, himg_le, hle⟩ := chi2ChainAux_invariant π r.1 r.isLt.le
  obtain ⟨hbal, hi_len, hSi_lt, hSi_not_img, hSi_ne, _⟩ :=
    chi2_pos_branch_aux r.isLt hdom himg_sub himg_le hle hidx
  have hSi_sdiff : S[i]'hi_len ∈ (f.imgᶜ \ {f.iterPreimage t} : Finset (Fin n)) := by
    rw [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_singleton]
    exact ⟨hSi_not_img, hSi_ne⟩
  obtain ⟨t', ht'_compl, hiter_eq⟩ := f.bijOn_iterPreimage.surjOn (Finset.mem_compl.mpr hSi_not_img)
  have ht'_not_dom : t' ∉ f.dom := Finset.mem_compl.mp ht'_compl
  have ht'_top : t' ∈ (runTopSet π) := by
    by_contra ht'_not
    exact ht'_not_dom ((hdom t').mpr (Or.inl ht'_not))
  obtain ⟨m, hm, hmeq⟩ := List.mem_iff_getElem.mp ((mem_chi2Tops_iff π t').mpr ht'_top)
  have hrm : r.1 < m := by
    by_contra hle_mr
    rcases lt_or_eq_of_le (Nat.le_of_not_gt hle_mr) with hlt_mr | heq_mr
    · exact ht'_not_dom ((hdom t').mpr (Or.inr ⟨m, hlt_mr, hmeq⟩))
    · have hteq : t = t' := by
        rw [← hmeq]; change (chi2Tops π)[r.1] = (chi2Tops π)[m]; simp only [heq_mr]
      exact hSi_ne (hiter_eq.symm.trans (congrArg f.iterPreimage hteq.symm))
  have ht_lt_t' : t < t' := by
    rw [← hmeq]; exact (chi2Tops_pairwise π).rel_getElem_of_lt r.isLt hm hrm
  refine ⟨hbal, hi_len, hSi_lt, hSi_sdiff, t', ht'_not_dom, ht_lt_t', hiter_eq⟩

end WellDefinedness

/-! ### 3. Definition of `chi2`, statistic preservation, and cycle maxima -/

section MainProperties

variable {n : ℕ}

private lemma chi2Chain_step_hyp (π : Perm (Fin n)) :
    ∀ (r : Fin (chi2Tops π).length) (ht : (chi2Chain π r.castSucc).toFun (chi2Tops π)[r] = none),
      (((remainingDescRuns π (chi2Tops π)[r].val).idxOf (descRunOf π (chi2Tops π)[r]) = 0) →
        (chi2Chain π) r.succ = (chi2Chain π r.castSucc).extend (chi2Tops π)[r]
          ((chi2Chain π r.castSucc).iterPreimage (chi2Tops π)[r]) ht
          ((chi2Chain π r.castSucc).iterPreimage_notMem_img ht)) ∧
      (¬ ((remainingDescRuns π (chi2Tops π)[r].val).idxOf (descRunOf π (chi2Tops π)[r]) = 0) →
        ∃ (t' : Fin n) (ht' : (chi2Chain π r.castSucc).toFun t' = none),
          (chi2Tops π)[r] < t' ∧
          (chi2Chain π r.castSucc).iterPreimage t' < (chi2Tops π)[r] ∧
          (chi2Chain π) r.succ = (chi2Chain π r.castSucc).extend (chi2Tops π)[r]
            ((chi2Chain π r.castSucc).iterPreimage t') ht
            ((chi2Chain π r.castSucc).iterPreimage_notMem_img ht')) := by
  intro r ht
  have hinv := chi2ChainAux_invariant π r.1 r.isLt.le
  have hstep_val := chi2_step_prop r.isLt hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2
  have hd_not : (chi2StepVal π) (chi2Tops π)[r] (chi2Chain π r.castSucc) ∉
      (chi2Chain π r.castSucc).img := hstep_val.2.1
  have hsucc : (chi2Chain π) r.succ =
      (chi2Chain π r.castSucc).extend (chi2Tops π)[r]
        (chi2StepVal π (chi2Tops π)[r] (chi2Chain π r.castSucc)) ht hd_not := by
    rw [chi2Chain_succ, chi2Step_eq_extend ht hd_not]
  constructor
  · intro h0
    have hval_eq : (chi2StepVal π) (chi2Tops π)[r] (chi2Chain π r.castSucc) =
        (chi2Chain π r.castSucc).iterPreimage (chi2Tops π)[r] := by
      rw [chi2StepVal_def]; dsimp only; exact ite_eq_left h0
    rw [hsucc]; simp only [hval_eq]
  · intro hne
    have hpos : 0 < (remainingDescRuns π (chi2Tops π)[r].val).idxOf (descRunOf π (chi2Tops π)[r]) :=
      Nat.pos_of_ne_zero hne
    obtain ⟨_, _, hSi_lt, _, t', ht'_dom, ht_lt_t', hiter_eq⟩ := chi2Step_wellDefined π r hpos
    obtain ⟨_, hval_eq⟩ := chi2StepVal_eq_getElem_of_pos π r hpos
    refine ⟨t', PartialPerm.notMem_dom_iff.mp ht'_dom, ht_lt_t', hiter_eq.symm ▸ hSi_lt, ?_⟩
    have hval_iter : (chi2StepVal π) (chi2Tops π)[r] (chi2Chain π r.castSucc) =
        (chi2Chain π r.castSucc).iterPreimage t' := hval_eq.trans hiter_eq.symm
    rw [hsucc]; simp only [hval_iter]

/-- The final stage of `chi2Chain π` has full domain `Finset.univ`. -/
theorem chi2Chain_last_dom (π : Perm (Fin n)) :
    (chi2Chain π (Fin.last (chi2Tops π).length)).dom = Finset.univ := by
  refine PartialPerm.dom_chain_last_eq_univ (chi2Tops π) (chi2Tops_pairwise π)
    (fun x ↦ by rw [mem_chi2Tops_iff, chi2Chain_zero, chiE_dom, Finset.mem_compl, not_not])
    (chi2Chain π) rfl fun r ht ↦ ?_
  by_cases h0 : (remainingDescRuns π (chi2Tops π)[r].val).idxOf (descRunOf π (chi2Tops π)[r]) = 0
  · exact Or.inl ((chi2Chain_step_hyp π r ht).1 h0)
  · exact Or.inr ((chi2Chain_step_hyp π r ht).2 h0)

/-- The second-variant bijection `χ₂ : Perm (Fin n) → Perm (Fin n)` of Coopman and Rubey,
extending `chiE π` on `runTopSet π`. -/
def chi2 (π : Perm (Fin n)) : Perm (Fin n) :=
  (chi2Chain π (Fin.last (chi2Tops π).length)).toPerm (chi2Chain_last_dom π)
/-- Definitional unfolding of `chi2`. -/
lemma chi2_def (π : Perm (Fin n)) :
    (chi2 π) = (chi2Chain π (Fin.last (chi2Tops π).length)).toPerm (chi2Chain_last_dom π) := rfl

private lemma chi2_apply_getElem (π : Perm (Fin n)) (r : Fin (chi2Tops π).length) :
    (chi2 π) (chi2Tops π)[r] = (chi2StepVal π) (chi2Tops π)[r] (chi2Chain π r.castSucc) := by
  have hinv := chi2ChainAux_invariant π r.1 r.isLt.le
  have hstep := chi2_step_prop r.isLt hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2
  have hsucc : (chi2ChainAux π) (r.1 + 1) =
      (chi2ChainAux π r.1).extend (chi2Tops π)[r.1]
        (chi2StepVal π (chi2Tops π)[r.1] (chi2ChainAux π r.1)) hstep.1 hstep.2.1 := by
    rw [chi2ChainAux_succ_of_lt π r.isLt, chi2Step_eq_extend hstep.1 hstep.2.1]
  have hdom_succ : (chi2Tops π)[r.1] ∈ (chi2ChainAux π (r.1 + 1)).dom := by
    rw [hsucc, PartialPerm.dom_extend]; exact Finset.mem_insert_self _ _
  have hagree := chi2ChainAux_agree_of_le π r.isLt le_rfl (chi2Tops π)[r.1] hdom_succ
  have hlast : (chi2ChainAux π (chi2Tops π).length).toFun (chi2Tops π)[r.1] =
      some (chi2StepVal π (chi2Tops π)[r.1] (chi2ChainAux π r.1)) := by
    rw [hagree, hsucc, PartialPerm.extend_toFun, ite_eq_left rfl]
  have hperm := PartialPerm.toFun_eq_some_toPerm
    (chi2Chain π (Fin.last (chi2Tops π).length)) (chi2Chain_last_dom π) (chi2Tops π)[r]
  rw [← chi2_def] at hperm
  change (chi2ChainAux π (chi2Tops π).length).toFun (chi2Tops π)[r.1] =
    some (chi2 π (chi2Tops π)[r])
    at hperm
  exact Option.some.inj (hperm.symm.trans hlast)

/-- `chi2 π` agrees with `chiE π` outside `runTopSet π` and has weak deficiencies on
`runTopSet π`. -/
theorem chi2_agrees_chiE (π : Perm (Fin n)) :
    (∀ i ∉ (runTopSet π), (chiE π).toFun i = some (chi2 π i)) ∧
      (∀ i ∈ (runTopSet π), (chi2 π) i ≤ i) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hi_dom : i ∈ (chi2ChainAux π 0).dom := by simp [chi2ChainAux_zero, hi]
    have hagree := chi2ChainAux_agree_of_le π (Nat.zero_le _) le_rfl i hi_dom
    have hperm := PartialPerm.toFun_eq_some_toPerm
      (chi2Chain π (Fin.last (chi2Tops π).length)) (chi2Chain_last_dom π) i
    rw [← chi2_def] at hperm
    change (chi2ChainAux π (chi2Tops π).length).toFun i = some (chi2 π i) at hperm
    exact (chi2ChainAux_zero π ▸ hagree.symm).trans hperm
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((mem_chi2Tops_iff π i).mpr hi)
    let r : Fin (chi2Tops π).length := ⟨j, hj⟩
    have hinv := chi2ChainAux_invariant π r.1 r.isLt.le
    have hstep := chi2_step_prop r.isLt hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2
    exact (chi2_apply_getElem π r).symm ▸ hstep.2.2

/-- The weak deficiency positions of `chi2 π` equal `runTopSet π`. -/
@[simp, grind =] theorem weakDeficiencySet_chi2 (π : Perm (Fin n)) :
    (weakDeficiencySet (chi2 π)) = (runTopSet π) :=
  weakDeficiencySet_eq_runTopSet_of_agrees_chiE (chi2_agrees_chiE π).1 (chi2_agrees_chiE π).2
/-- The weak deficiency values of `chi2 π` equal `runBottomSet π`. -/
@[simp, grind =] theorem weakDeficiencyValues_chi2 (π : Perm (Fin n)) :
    (weakDeficiencyValues (chi2 π)) = (runBottomSet π) :=
  weakDeficiencyValues_eq_runBottomSet_of_agrees_chiE
    (chi2_agrees_chiE π).1 (chi2_agrees_chiE π).2
/-- The multiset of invisible inversion bottoms of `chi2 π` equals `descentViewBottoms π`. -/
@[simp, grind =] theorem invisibleInversionBottoms_chi2 (π : Perm (Fin n)) :
    (invisibleInversionBottoms (chi2 π)) = (descentViewBottoms π) :=
  invisibleInversionBottoms_eq_of_agrees_chiE (chi2_agrees_chiE π).1 (chi2_agrees_chiE π).2
/-- The number of invisible inversions of `chi2 π` equals `descentViewCount π`. -/
@[simp, grind =] theorem invisibleInversionCount_chi2 (π : Perm (Fin n)) :
    (invisibleInversionCount (chi2 π)) = (descentViewCount π) := by
  rw [← card_invisibleInversionBottoms, invisibleInversionBottoms_chi2, card_descentViewBottoms]
/-- The global ascents of `chi2 π` equal the global ascents of `π`. -/
@[simp, grind =] theorem globalAscents_chi2 (π : Perm (Fin n)) :
    (globalAscents (chi2 π)) = (globalAscents π) :=
  globalAscents_eq_of_agrees_chiE (chi2_agrees_chiE π).1 (chi2_agrees_chiE π).2

/-- The cycle maxima of `chi2 π` equal the left-to-right maximum values of `π`. -/
@[simp, grind =]
theorem cycleMaxima_chi2 (π : Perm (Fin n)) :
    (cycleMaxima (chi2 π)) = (leftToRightMaxValues π) := by
  ext v
  rw [mem_cycleMaxima_iff, mem_leftToRightMaxValues_iff_idxOf_remainingDescRuns_zero]
  have hchar := PartialPerm.permOrbit_le_iff_of_selfClosePred
    (fun _ _ _ h ↦ lt_of_toFun_chiE_eq_some h) (chi2Tops π) (chi2Tops_pairwise π)
    (fun x ↦ by rw [mem_chi2Tops_iff, chiE_dom, Finset.mem_compl, not_not])
    (chi2Chain π) rfl (fun t ↦ (remainingDescRuns π t.val).idxOf (descRunOf π t) = 0)
    (chi2Chain_step_hyp π) (chi2 π)
    (fun x _ ↦ PartialPerm.toFun_eq_some_toPerm _ (chi2Chain_last_dom π) x) v
  rw [hchar, chiE_dom, compl_compl]

end MainProperties

/-! ### 4. Injectivity and bijectivity of $\chi_2$ (Proposition `p:injective2`) -/

section Injectivity

variable {n : ℕ}

private lemma chiE_eq_of_chi2_eq {π₁ π₂ : Perm (Fin n)} (h : (chi2 π₁) = (chi2 π₂)) :
    (chiE π₁) = (chiE π₂) := by
  have hrt : (runTopSet π₁) = (runTopSet π₂) := by
    rw [← weakDeficiencySet_chi2 π₁, h, weakDeficiencySet_chi2 π₂]
  refine PartialPerm.ext (funext fun x ↦ ?_)
  by_cases hx : x ∈ (runTopSet π₁)
  · have hx₁ : x ∉ (chiE π₁).dom := by simp [hx]
    have hx₂ : x ∉ (chiE π₂).dom := by simp [← hrt, hx]
    rw [PartialPerm.notMem_dom_iff.mp hx₁, PartialPerm.notMem_dom_iff.mp hx₂]
  · have hx₂ : x ∉ (runTopSet π₂) := hrt ▸ hx
    rw [(chi2_agrees_chiE π₁).1 x hx, (chi2_agrees_chiE π₂).1 x hx₂, h]

private lemma chi2Chain_eq_of_chi2_eq {π₁ π₂ : Perm (Fin n)} (hchi : (chi2 π₁) = (chi2 π₂))
    (hrt : (runTopSet π₁) = (runTopSet π₂)) (k : ℕ) (hk : k ≤ (chi2Tops π₁).length) :
    (chi2ChainAux π₁) k = (chi2ChainAux π₂) k := by
  have hts : (chi2Tops π₁) = (chi2Tops π₂) := by simp only [chi2Tops_def, hrt]
  have hk₂ : k ≤ (chi2Tops π₂).length := hts ▸ hk
  obtain ⟨hdom₁, _, _, _⟩ := chi2ChainAux_invariant π₁ k hk
  obtain ⟨hdom₂, _, _, _⟩ := chi2ChainAux_invariant π₂ k hk₂
  refine PartialPerm.ext (funext fun x ↦ ?_)
  by_cases hx : x ∈ (chi2ChainAux π₁ k).dom
  · have hx₂ : x ∈ (chi2ChainAux π₂ k).dom := by
      rw [hdom₂]; rw [hdom₁] at hx; simpa only [hrt, hts] using hx
    have h₁ := chi2ChainAux_agree_of_le π₁ hk le_rfl x hx
    have h₂ := chi2ChainAux_agree_of_le π₂ hk₂ le_rfl x hx₂
    have hp₁ := PartialPerm.toFun_eq_some_toPerm
      (chi2Chain π₁ (Fin.last (chi2Tops π₁).length)) (chi2Chain_last_dom π₁) x
    have hp₂ := PartialPerm.toFun_eq_some_toPerm
      (chi2Chain π₂ (Fin.last (chi2Tops π₂).length)) (chi2Chain_last_dom π₂) x
    rw [← chi2_def] at hp₁ hp₂
    change (chi2ChainAux π₁ (chi2Tops π₁).length).toFun x = some (chi2 π₁ x) at hp₁
    change (chi2ChainAux π₂ (chi2Tops π₂).length).toFun x = some (chi2 π₂ x) at hp₂
    rw [← h₁, hp₁, ← h₂, hp₂, hchi]
  · have hx₂ : x ∉ (chi2ChainAux π₂ k).dom := fun hm ↦ hx (by
      rw [hdom₁]; rw [hdom₂] at hm; simpa only [hrt, hts] using hm)
    rw [PartialPerm.notMem_dom_iff.mp hx, PartialPerm.notMem_dom_iff.mp hx₂]

private lemma chi2StepVal_eq_at {π : Perm (Fin n)} {r : Fin (chi2Tops π).length} {t : Fin n}
    (ht_eq : (chi2Tops π)[r] = t)
    (hidx : 0 < (remainingDescRuns π t.val).idxOf (descRunOf π t)) :
    let f := (chi2Chain π) r.castSucc
    let L := (remainingDescRuns π) t.val
    let idx := L.idxOf (descRunOf π t)
    let a := (L[idx - 1]'(prev_idx_lt_length_remainingDescRuns
      ((mem_chi2Tops_iff π t).mp (ht_eq ▸ List.getElem_mem r.isLt)))).getLast
      (ne_nil_of_mem_remainingDescRuns (List.getElem_mem _))
    let B := (List.finRange n).filter fun b ↦ decide (b ∈ (runBottomSet π) ∧ t < (runPair π) b)
    let i := B.idxOf a
    let S := (List.finRange n).filter fun y ↦ decide (y ∉ f.img ∧ y ≠ f.iterPreimage t)
    ∃ hi : i < S.length, (chi2StepVal π) t f = S[i]'hi := by
  subst ht_eq
  exact chi2StepVal_eq_getElem_of_pos π r hidx

/-- The second-variant map `chi2 : Perm (Fin n) → Perm (Fin n)` is injective. -/
theorem chi2_injective : Function.Injective (chi2 (n := n)) := by
  intro π₁ π₂ hchi
  have hchiE : (chiE π₁) = (chiE π₂) := chiE_eq_of_chi2_eq hchi
  have hset : (descRunSet π₁) = (descRunSet π₂) := (chiE_eq_iff_descRunSet_eq π₁ π₂).mp hchiE
  have hrt : (runTopSet π₁) = (runTopSet π₂) := runTopSet_eq_of_descRunSet_eq hset
  have hrb : (runBottomSet π₁) = (runBottomSet π₂) := by
    have hi := congrArg PartialPerm.img hchiE
    rw [chiE_img, chiE_img] at hi; exact compl_inj_iff.mp hi
  have hts : (chi2Tops π₁) = (chi2Tops π₂) := by simp only [chi2Tops_def, hrt]
  have hrun : ∀ v : Fin n, (descRunOf π₁) v = (descRunOf π₂) v := descRunOf_eq_of_descRunSet_eq hset
  have hpair : ∀ b : Fin n, (runPair π₁) b = (runPair π₂) b := fun b ↦ by
    simp only [runPair_def, runTopOf_def, hrun b]
  refine descRuns_eq_of_same_left_neighbor hset fun t ht ↦ ?_
  obtain ⟨j, hj, htj⟩ := List.mem_iff_getElem.mp ((mem_chi2Tops_iff π₁ t).mpr ht)
  let r₁ : Fin (chi2Tops π₁).length := ⟨j, hj⟩
  let r₂ : Fin (chi2Tops π₂).length := ⟨j, hts ▸ hj⟩
  have htr₁ : (chi2Tops π₁)[r₁] = t := htj
  have htr₂ : (chi2Tops π₂)[r₂] = t := by
    change (chi2Tops π₂)[j]'(hts ▸ hj) = t
    have htmp : (chi2Tops π₁)[j] = (chi2Tops π₂)[j]'(hts ▸ hj) := by simp_rw [← hts]
    exact htmp.symm.trans htj
  have hf_eq : (chi2Chain π₁) r₁.castSucc = (chi2Chain π₂) r₂.castSucc :=
    chi2Chain_eq_of_chi2_eq hchi hrt j hj.le
  let f := (chi2Chain π₁) r₁.castSucc
  let L₁ := (remainingDescRuns π₁) t.val; let L₂ := (remainingDescRuns π₂) t.val
  let run := (descRunOf π₁) t
  have hrun_eq : run = (descRunOf π₂) t := hrun t
  have hval_eq : (chi2StepVal π₁) t f = (chi2StepVal π₂) t (chi2Chain π₂ r₂.castSucc) := by
    have h1 := chi2_apply_getElem π₁ r₁; have h2 := chi2_apply_getElem π₂ r₂
    rw [htr₁] at h1; rw [htr₂] at h2
    exact h1.symm.trans ((DFunLike.congr_fun hchi t).trans h2)
  by_cases h1 : L₁.idxOf run = 0 <;> by_cases h2 : L₂.idxOf run = 0
  · exact Or.inl ⟨h1, h2⟩
  · have h2_pos : 0 < (remainingDescRuns π₂ t.val).idxOf (descRunOf π₂ t) := by
      simpa only [← hrun_eq] using Nat.pos_of_ne_zero h2
    obtain ⟨hi₂', hstep₂⟩ := chi2StepVal_eq_at htr₂ h2_pos
    have hmem₂ : _ ∈ (List.finRange n).filter fun y ↦
        decide (y ∉ (chi2Chain π₂ r₂.castSucc).img ∧
          y ≠ (chi2Chain π₂ r₂.castSucc).iterPreimage t) := List.getElem_mem hi₂'
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem₂
    have hstep₁ : (chi2StepVal π₁) t f = f.iterPreimage t := by
      rw [chi2StepVal_def]; dsimp only; exact ite_eq_left h1
    rw [← hstep₂, ← hval_eq, hstep₁, ← hf_eq] at hmem₂; exact absurd rfl hmem₂.2
  · have h1_pos : 0 < (remainingDescRuns π₁ t.val).idxOf (descRunOf π₁ t) := Nat.pos_of_ne_zero h1
    obtain ⟨hi₁', hstep₁⟩ := chi2StepVal_eq_at htr₁ h1_pos
    have hmem₁ : _ ∈ (List.finRange n).filter
        fun y ↦ decide (y ∉ f.img ∧ y ≠ f.iterPreimage t) := List.getElem_mem hi₁'
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem₁
    have hstep₂ : (chi2StepVal π₂) t (chi2Chain π₂ r₂.castSucc) =
        (chi2Chain π₂ r₂.castSucc).iterPreimage t := by
      rw [chi2StepVal_def]; dsimp only; exact ite_eq_left (by simpa only [← hrun_eq] using h2)
    rw [← hstep₁, hval_eq, hstep₂, ← hf_eq] at hmem₁; exact absurd rfl hmem₁.2
  · have h1_pos : 0 < L₁.idxOf (descRunOf π₁ t) := Nat.pos_of_ne_zero h1
    have h2_pos : 0 < L₂.idxOf (descRunOf π₂ t) := hrun_eq ▸ Nat.pos_of_ne_zero h2
    obtain ⟨hi₁, hstep₁⟩ := chi2StepVal_eq_at htr₁ h1_pos
    obtain ⟨hi₂, hstep₂⟩ := chi2StepVal_eq_at htr₂ h2_pos
    let S := (List.finRange n).filter fun y ↦ decide (y ∉ f.img ∧ y ≠ f.iterPreimage t)
    let B := (List.finRange n).filter fun b ↦ decide (b ∈ (runBottomSet π₁) ∧ t < (runPair π₁) b)
    have hB_eq : B =
        (List.finRange n).filter fun b ↦ decide (b ∈ (runBottomSet π₂) ∧ t < (runPair π₂) b) :=
      List.filter_congr fun b _ ↦ by simp [hrb, hpair b]
    have hS_eq : S = (List.finRange n).filter fun y ↦
        decide (y ∉ (chi2Chain π₂ r₂.castSucc).img ∧
          y ≠ (chi2Chain π₂ r₂.castSucc).iterPreimage t) := by rw [← hf_eq]
    have hS_nd : S.Nodup := (List.nodup_finRange n).filter _
    let hl₁ := idxOf_descRunOf_lt_length_remainingDescRuns ht
    let hl₂ := hrun_eq ▸ idxOf_descRunOf_lt_length_remainingDescRuns (hrt ▸ ht)
    let a₁ := (L₁[L₁.idxOf run - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hl₁)).getLast
      (ne_nil_of_mem_remainingDescRuns (List.getElem_mem _))
    let a₂ := (L₂[L₂.idxOf run - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hl₂)).getLast
      (ne_nil_of_mem_remainingDescRuns (List.getElem_mem _))
    have hget_eq : S[B.idxOf a₁]'(by simpa only [B, S] using hi₁) =
        S[B.idxOf a₂]'(by simpa only [hB_eq, ← hS_eq, ← hrun_eq] using hi₂) := by
      have hs1 : (chi2StepVal π₁) t f = S[B.idxOf a₁]'(by simpa only [B, S] using hi₁) := by
        simpa only [B, S, L₁, run, a₁] using hstep₁
      have hs2 : (chi2StepVal π₂) t (chi2Chain π₂ r₂.castSucc) =
          S[B.idxOf a₂]'(by simpa only [hB_eq, ← hS_eq, ← hrun_eq] using hi₂) := by
        simpa only [hB_eq, ← hS_eq, L₂, ← hrun_eq, a₂] using hstep₂
      exact hs1.symm.trans (hval_eq.trans hs2)
    have hidx_B_eq : B.idxOf a₁ = B.idxOf a₂ := (hS_nd.getElem_inj_iff).mp hget_eq
    have ha₁_B : a₁ ∈ B := by
      have ha₁_bot := getLast_prev_remainingDescRuns_mem_runBottomSet ht
      have hta₁ : t < (runPair π₁) a₁ := by
        rw [runPair_def]; exact lt_runTopOf_getLast_prev_remainingDescRuns ht h1_pos
      simpa [B, a₁, L₁, run] using And.intro ha₁_bot hta₁
    have ha₂_B : a₂ ∈ B := by
      have ht₂ : t ∈ (runTopSet π₂) := hrt ▸ ht
      have ha₂_bot : a₂ ∈ (runBottomSet π₂) := by
        simpa only [L₂, ← hrun_eq] using getLast_prev_remainingDescRuns_mem_runBottomSet ht₂
      have hta₂ : t < (runPair π₂) a₂ := by
        rw [runPair_def]
        simpa only [L₂, ← hrun_eq] using lt_runTopOf_getLast_prev_remainingDescRuns ht₂ h2_pos
      simpa [B, hrb, hpair a₂] using And.intro ha₂_bot hta₂
    have ha_eq : a₁ = a₂ := by
      rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha₁_B),
        ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha₂_B)]
      simp_rw [hidx_B_eq]
    have h2_pos_r : 0 < L₂.idxOf run := by simpa only [hrun_eq] using h2_pos
    exact Or.inr ⟨h1_pos, h2_pos_r, hl₁, hl₂, ha_eq⟩

/-- The second-variant map `chi2 : Perm (Fin n) → Perm (Fin n)` is bijective. -/
theorem chi2_bijective : Function.Bijective (chi2 (n := n)) :=
  Finite.injective_iff_bijective.mp chi2_injective

end Injectivity

/-! ### 5. Non-vacuity and running-example witnesses -/

section Witnesses

/-- Concrete `Fin 9` witness matching the Coopman–Rubey running example `52 96 8731 4`
(0-indexed `[4, 1, 8, 5, 7, 6, 2, 0, 3]`), verifying `chi2 π` equals `[2, 6, 4, 0, 3, 7, 8, 1, 5]`
and preserves weak deficiencies, invisible inversion bottoms, global ascents, and cycle maxima. -/
theorem chi2_witness_fin9 :
    let w : List (Fin 9) := [4, 1, 8, 5, 7, 6, 2, 0, 3]
    have hw : w.Perm (List.finRange 9) := by decide
    let π := Equiv.Perm.ofWord w hw
    let σw : List (Fin 9) := [2, 6, 4, 0, 3, 7, 8, 1, 5]
    have hσw : σw.Perm (List.finRange 9) := by decide
    let σ := Equiv.Perm.ofWord σw hσw
    (chi2 π) = σ ∧ (chi2 π).toWord = σw ∧ (weakDeficiencySet (chi2 π)) = (runTopSet π) ∧
      (weakDeficiencyValues (chi2 π)) = (runBottomSet π) ∧
      (invisibleInversionBottoms (chi2 π)) = (descentViewBottoms π) ∧
      globalAscents (chi2 π) = globalAscents π ∧ cycleMaxima (chi2 π) = leftToRightMaxValues π := by
  intro w hw π σw hσw σ
  have hchi : (chi2 π) = σ := by decide
  rw [hchi]; refine ⟨rfl, ?_⟩; decide

/-- Non-vacuity witness on `Fin 4` with nontrivial global ascent `1`, verifying `chi2` preserves
global ascents, invisible inversion bottoms, and cycle maxima. -/
theorem chi2_witness_fin4_globalAscent :
    let π := Equiv.Perm.ofWord ([1, 0, 3, 2] : List (Fin 4)) (by decide)
    (chi2 π) = π ∧ (1 : Fin 4) ∈ (globalAscents (chi2 π)) ∧
      (globalAscents (chi2 π)) = (globalAscents π) ∧
      (invisibleInversionBottoms (chi2 π)) = (descentViewBottoms π) ∧
      (cycleMaxima (chi2 π)) = (leftToRightMaxValues π) := by
  decide

end Witnesses

end Papers.arxiv_2111_02973
