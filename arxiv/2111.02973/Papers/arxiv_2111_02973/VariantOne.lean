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
# First-Variant Bijection $\chi_1(\pi)$ and Its Properties

This module formalizes Section 4 (first variant) of Coopman and Rubey (`arXiv:2111.02973v1`):

1. **Auxiliary map $\tau$ and bounded search**: `tauStep` ($\tau = f^* \circ \rho$),
   its injectivity on unassigned run bottoms (`injOn_tauStep`), and the computable
   bounded iterate search `findTauImageAux` / `findTauImage`.
2. **Iterative extension chain `chi1Chain`**: `chi1Tops`, `chi1Step`, and
   `chi1Chain`, proving Lemma `l:tau-smaller` (`tauStep_eq_or_le_of_chi1Chain`),
   step-by-step well-definedness (`chi1Chain_findTauImage_spec`, `chi1Chain_step_spec`), and full
   final domain (`chi1Chain_last_dom`).
3. **The bijection `chi1`**: `chi1`, agreement with `chiE` outside `runTopSet` and weak
   deficiencies on `runTopSet` (`chi1_agrees_chiE`), derived statistic identities
   (`weakDeficiencySet_chi1`, `weakDeficiencyValues_chi1`, `invisibleInversionBottoms_chi1`,
   `globalAscents_chi1`), and cycle-maxima characterization (`cycleMaxima_chi1`).
4. **Injectivity and bijectivity**: `chi1_injective` and `chi1_bijective`
   (Proposition `p:injective`).
5. **Non-vacuity witnesses**: verification on the `Fin 9` running example
   `[4, 1, 8, 5, 7, 6, 2, 0, 3] ↦ [2, 6, 4, 1, 0, 7, 8, 3, 5]` and `Fin 4` witnesses.

All results are proved under standard Lean axioms.

## Main declarations

- `tauStep`, `injOn_tauStep`, `findTauImageAux`,
  `findTauImage`.
- `chi1Tops`, `chi1Step`, `chi1ChainAux`,
  `chi1Chain`, `tauStep_eq_or_le_of_chi1Chain`,
  `tauStep_eq_or_lt_of_chi1Chain`, `chi1Chain_findTauImage_spec`,
  `chi1Chain_step_spec`, `chi1Chain_last_dom`.
- `chi1`, `chi1_agrees_chiE`, `weakDeficiencySet_chi1`,
  `weakDeficiencyValues_chi1`, `excedanceSet_chi1`,
  `excedanceValues_chi1`, `invisibleInversionBottoms_chi1`,
  `globalAscents_chi1`, `cycleMaxima_chi1`.
- `chi1_injective`, `chi1_bijective`.

## Source correspondence

* `invisible-inversions.tex` (`arXiv:2111.02973v1`), Section 4:
  * Section 4.1 construction: `tauStep`, `findTauImage`, `chi1Tops`, `chi1Step`, `chi1Chain`,
    `chi1`.
  * Section 4 unlabelled Lemma: `cycleMaxima_chi1`.
  * ``: `tauStep_eq_or_le_of_chi1Chain`, `tauStep_eq_or_lt_of_chi1Chain`.
  * Section 4.1 well-definedness Lemma: `chi1Chain_findTauImage_spec`, `chi1Chain_step_spec`,
    `chi1Chain_last_dom`.
  * ``: `chi1_injective`, `chi1_bijective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_02973

open Equiv Equiv.Perm

section Helpers

private lemma pairwise_lt_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simpa [Fin.lt_def] using hij

private lemma iterate_injOn_of_bijOn {α : Type*} {f : α → α} {S : Set α}
    (hmap : Set.MapsTo f S S) (hinj : Set.InjOn f S) :
    ∀ k : ℕ, Set.InjOn (f^[k]) S := by
  intro k; induction k with
  | zero => intro x _ y _ h; exact h
  | succ k ih =>
    intro x hx y hy hxy; simp only [Function.iterate_succ_apply'] at hxy
    exact ih hx hy (hinj (hmap.iterate k hx) (hmap.iterate k hy) hxy)

end Helpers

/-! ### 1. Auxiliary map `tauStep` and bounded search `findTauImage` -/

section TauAndSearch

variable {n : ℕ}

/-- The auxiliary map `τ(b) = f^*(ρ(b))` sending a run bottom `b` to the iterated `f`-preimage
of its paired run top `(runPair π) b`. -/
def tauStep (π : Perm (Fin n)) (f : PartialPerm n) (b : Fin n) : Fin n :=
  f.iterPreimage (runPair π b)

/-- Definitional unfolding of `tauStep`. -/
lemma tauStep_def (π : Perm (Fin n)) (f : PartialPerm n) (b : Fin n) :
    tauStep π f b = f.iterPreimage (runPair π b) := rfl

/-- `tauStep π f` is injective on run bottoms `b ∈ (runBottomSet π)` whose paired run top
`(runPair π) b` is not yet in `f.dom`. -/
theorem injOn_tauStep (π : Perm (Fin n)) (f : PartialPerm n) :
    Set.InjOn (tauStep π f) {b : Fin n | b ∈ (runBottomSet π) ∧ (runPair π) b ∉ f.dom} := by
  intro b₁ hb₁ b₂ hb₂ hEq
  rw [tauStep_def, tauStep_def] at hEq
  have hpair := f.injOn_iterPreimage
    (Finset.mem_compl.mpr hb₁.2) (Finset.mem_compl.mpr hb₂.2) hEq
  have hbot := congrArg (runBottomOf π) hpair
  rwa [runBottomOf_runPair hb₁.1, runBottomOf_runPair hb₂.1] at hbot

private lemma bijOn_tauStep_chiE (π : Perm (Fin n)) :
    Set.BijOn (tauStep π (chiE π)) (runBottomSet π : Set (Fin n))
      (runBottomSet π : Set (Fin n)) := by
  have hmaps : Set.MapsTo (tauStep π (chiE π)) (runBottomSet π : Set (Fin n))
      (runBottomSet π : Set (Fin n)) := by
    intro b _
    have hnot_dom : (runPair π) b ∉ (chiE π).dom := by
      rw [chiE_dom, Finset.mem_compl, not_not]; exact (runPair_mem_runTopSet π) b
    have hnot_img : tauStep π (chiE π) b ∉ (chiE π).img :=
      (chiE π).iterPreimage_notMem_img (PartialPerm.notMem_dom_iff.mp hnot_dom)
    rw [chiE_img, Finset.mem_compl, not_not] at hnot_img; exact hnot_img
  have hinj : Set.InjOn (tauStep π (chiE π)) (runBottomSet π : Set (Fin n)) :=
    fun b₁ hb₁ b₂ hb₂ hEq ↦ injOn_tauStep π (chiE π)
      ⟨hb₁, by rw [chiE_dom, Finset.mem_compl, not_not]; exact (runPair_mem_runTopSet π) b₁⟩
      ⟨hb₂, by rw [chiE_dom, Finset.mem_compl, not_not]; exact (runPair_mem_runTopSet π) b₂⟩ hEq
  exact ⟨hmaps, hinj, Finset.surjOn_of_injOn_of_card_le _ hmaps hinj le_rfl⟩

private lemma exists_pos_iterate_tauStep_chiE_eq_self {π : Perm (Fin n)} {a : Fin n}
    (ha : a ∈ (runBottomSet π)) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ n ∧ (tauStep π (chiE π))^[p] a = a := by
  have hbij := bijOn_tauStep_chiE π
  let m := (runBottomSet π).card
  have hcard : (runBottomSet π).card < (Finset.univ : Finset (Fin (m + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact Nat.lt_succ_self m
  obtain ⟨i, _, j, _, hne, hEq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun i : Fin (m + 1) ↦ (tauStep π (chiE π))^[i.val] a)
    fun i _ ↦ Finset.mem_coe.mpr (hbij.mapsTo.iterate i.val ha)
  have hswap : ∃ i j : Fin (m + 1), i.val < j.val ∧
      (tauStep π (chiE π))^[i.val] a = (tauStep π (chiE π))^[j.val] a := by
    rcases lt_or_gt_of_ne (Fin.val_ne_iff.mpr hne) with h | h
    · exact ⟨i, j, h, hEq⟩
    · exact ⟨j, i, h, hEq.symm⟩
  obtain ⟨i, j, hij, hEq'⟩ := hswap
  let p := j.val - i.val
  have hiter : (tauStep π (chiE π))^[i.val] ((tauStep π (chiE π))^[p] a) =
      (tauStep π (chiE π))^[i.val] a := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le]; exact hEq'.symm
  have hpa_eq : (tauStep π (chiE π))^[p] a = a :=
    iterate_injOn_of_bijOn hbij.mapsTo hbij.injOn i.val
      (hbij.mapsTo.iterate p ha) ha hiter
  have hm_le : m ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  exact ⟨p, Nat.sub_pos_of_lt hij, by omega, hpa_eq⟩

/-- Bounded search iterating `tauStep π f` up to `m` times from `cur` until `< t`. -/
def findTauImageAux (π : Perm (Fin n)) (f : PartialPerm n) (t : Fin n) :
    ℕ → Fin n → Fin n
  | 0, cur => cur
  | m + 1, cur =>
    if cur < t then cur else findTauImageAux π f t m (tauStep π f cur)

/-- Base step of `findTauImageAux`. -/
@[simp, grind =]
lemma findTauImageAux_zero (π : Perm (Fin n)) (f : PartialPerm n) (t cur : Fin n) :
    findTauImageAux π f t 0 cur = cur := rfl

/-- Recursive step of `findTauImageAux`. -/
lemma findTauImageAux_succ (π : Perm (Fin n)) (f : PartialPerm n) (t : Fin n) (m : ℕ)
    (cur : Fin n) :
    findTauImageAux π f t (m + 1) cur =
      if cur < t then cur else findTauImageAux π f t m (tauStep π f cur) := rfl

/-- Iterates `tauStep π f` starting from `k = 1` up to `n` steps from `a` until reaching a
value strictly less than `t`. -/
def findTauImage (π : Perm (Fin n)) (f : PartialPerm n) (t a : Fin n) : Fin n :=
  findTauImageAux π f t n (tauStep π f a)

/-- Definitional unfolding of `findTauImage`. -/
lemma findTauImage_def (π : Perm (Fin n)) (f : PartialPerm n) (t a : Fin n) :
    findTauImage π f t a = findTauImageAux π f t n (tauStep π f a) := rfl

private lemma findTauImageAux_spec (π : Perm (Fin n)) (f : PartialPerm n) (t : Fin n) :
    ∀ (m : ℕ) (cur : Fin n),
      (∃ j < m, (tauStep π f)^[j] cur < t) →
      ∃ j < m, (tauStep π f)^[j] cur < t ∧
        (∀ i < j, t ≤ (tauStep π f)^[i] cur) ∧
        findTauImageAux π f t m cur = (tauStep π f)^[j] cur
  | 0, _, ⟨_, hj, _⟩ => (Nat.not_lt_zero _ hj).elim
  | m + 1, cur, ⟨j, hj, hlt⟩ => by
    rw [findTauImageAux_succ]
    by_cases hcur : cur < t
    · exact ⟨0, Nat.succ_pos m, hcur, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
        by rw [ite_eq_left hcur]; rfl⟩
    · have hj_pos : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ hcur (by simpa [h0] using hlt)
      have hlt' : (tauStep π f)^[j - 1] (tauStep π f cur) < t := by
        rwa [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hj_pos]
      obtain ⟨j₀, hj₀, hlt₀, hmin₀, heq₀⟩ :=
        findTauImageAux_spec π f t m (tauStep π f cur) ⟨j - 1, by omega, hlt'⟩
      refine ⟨j₀ + 1, Nat.succ_lt_succ hj₀, ?_, ?_, ?_⟩
      · simpa only [Function.iterate_succ_apply] using hlt₀
      · intro i hi; cases i with
        | zero => simpa using not_lt.mp hcur
        | succ i' =>
          simpa only [Function.iterate_succ_apply] using hmin₀ i' (Nat.succ_lt_succ_iff.mp hi)
      · rw [ite_eq_right hcur, heq₀, Function.iterate_succ_apply]

private lemma findTauImage_spec (π : Perm (Fin n)) (f : PartialPerm n) {t a : Fin n}
    (hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (tauStep π f)^[k] a < t) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (tauStep π f)^[k] a < t ∧
      (∀ i : ℕ, 1 ≤ i → i < k → t ≤ (tauStep π f)^[i] a) ∧
      findTauImage π f t a = (tauStep π f)^[k] a := by
  obtain ⟨k, hk1, hkn, hlt⟩ := hex
  have hex' : ∃ j < n, (tauStep π f)^[j] (tauStep π f a) < t :=
    ⟨k - 1, by omega, by
      rwa [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hk1]⟩
  obtain ⟨j, hj, hltj, hminj, heq⟩ :=
    findTauImageAux_spec π f t n (tauStep π f a) hex'
  refine ⟨j + 1, Nat.succ_pos j, hj, by simpa only [Function.iterate_succ_apply] using hltj,
    fun i hi1 hij ↦ ?_, by rw [findTauImage_def, heq, Function.iterate_succ_apply]⟩
  have hmin_i := hminj (i - 1) (by omega)
  rwa [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hi1] at hmin_i

end TauAndSearch

/-! ### 2. Iterative chain `chi1Chain`, Lemma `l:tau-smaller`, and well-definedness -/

section Chi1ChainConstruction

variable {n : ℕ}

/-- The strictly increasing list of run tops `runTopSet π` processed sequentially by `chi1`. -/
def chi1Tops (π : Perm (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun t ↦ decide (t ∈ (runTopSet π))

/-- Definitional unfolding of `chi1Tops`. -/
lemma chi1Tops_def (π : Perm (Fin n)) :
    (chi1Tops π) = (List.finRange n).filter fun t ↦ decide (t ∈ (runTopSet π)) := rfl

/-- Membership in `chi1Tops π` is equivalent to membership in `runTopSet π`. -/
@[simp, grind =]
lemma mem_chi1Tops_iff (π : Perm (Fin n)) (t : Fin n) : t ∈ (chi1Tops π) ↔ t ∈ (runTopSet π) := by
  simp [chi1Tops_def]

/-- `chi1Tops π` is strictly increasing. -/
lemma pairwise_lt_chi1Tops (π : Perm (Fin n)) : (chi1Tops π).Pairwise (· < ·) :=
  (pairwise_lt_finRange n).filter _

/-- `chi1Tops π` has no duplicate elements. -/
lemma nodup_chi1Tops (π : Perm (Fin n)) : (chi1Tops π).Nodup :=
  (List.nodup_finRange n).filter _

/-- `chi1Tops π` lists precisely the elements outside `(chiE π).dom`. -/
lemma mem_chi1Tops_iff_notMem_dom (π : Perm (Fin n)) (t : Fin n) :
    t ∈ (chi1Tops π) ↔ t ∉ (chiE π).dom := by
  rw [mem_chi1Tops_iff, chiE_dom, Finset.mem_compl, not_not]

/-- Single-step extension of `f` at run top `t` in the first-variant construction `chi1`:
if `(descRunOf π) t` is the first remaining run at `t`, extend `f` with `f.iterPreimage t`;
otherwise extend `f` with `findTauImage π f t a`, where `a` is the run bottom of the
immediately preceding run in `(remainingDescRuns π) t.val`. -/
def chi1Step (π : Perm (Fin n)) (f : PartialPerm n) (t : Fin n) : PartialPerm n :=
  if ht : f.toFun t = none then
    let L := (remainingDescRuns π) t.val
    let idx := L.idxOf (descRunOf π t)
    if idx = 0 then
      f.extend t (f.iterPreimage t) ht (f.iterPreimage_notMem_img ht)
    else
      let a := (L[idx - 1]?.getD []).getLast?.getD t
      let d := findTauImage π f t a
      if hd : d ∉ f.img then f.extend t d ht hd else f
  else f

/-- Definitional unfolding of `chi1Step`. -/
lemma chi1Step_def (π : Perm (Fin n)) (f : PartialPerm n) (t : Fin n) :
    chi1Step π f t =
      if ht : f.toFun t = none then
        let L := (remainingDescRuns π) t.val
        let idx := L.idxOf (descRunOf π t)
        if idx = 0 then
          f.extend t (f.iterPreimage t) ht (f.iterPreimage_notMem_img ht)
        else
          let a := (L[idx - 1]?.getD []).getLast?.getD t
          let d := findTauImage π f t a
          if hd : d ∉ f.img then f.extend t d ht hd else f
      else f := rfl

/-- Auxiliary recursive stage `chi1ChainAux π k` applying `k` steps of `chi1Step` along
`chi1Tops π` starting from `chiE π`. -/
def chi1ChainAux (π : Perm (Fin n)) : ℕ → PartialPerm n
  | 0 => (chiE π)
  | k + 1 =>
    match (chi1Tops π)[k]? with
    | none => chi1ChainAux π k
    | some t => chi1Step π (chi1ChainAux π k) t

/-- Base case of `chi1ChainAux`. -/
@[simp, grind =]
lemma chi1ChainAux_zero (π : Perm (Fin n)) : (chi1ChainAux π) 0 = (chiE π) := rfl

/-- Recursive step of `chi1ChainAux`. -/
lemma chi1ChainAux_succ (π : Perm (Fin n)) (k : ℕ) :
    (chi1ChainAux π) (k + 1) =
      match (chi1Tops π)[k]? with
      | none => chi1ChainAux π k
      | some t => chi1Step π (chi1ChainAux π k) t := rfl

/-- The sequence of partial permutations `chi1Chain π : Fin (ts.length + 1) → PartialPerm n`
starting at `chiE π` and extending at each run top in `chi1Tops π` in increasing order. -/
def chi1Chain (π : Perm (Fin n)) (k : Fin ((chi1Tops π).length + 1)) : PartialPerm n :=
  (chi1ChainAux π) k.val

/-- Definitional unfolding of `chi1Chain`. -/
lemma chi1Chain_def (π : Perm (Fin n)) (k : Fin ((chi1Tops π).length + 1)) :
    (chi1Chain π) k = (chi1ChainAux π) k.val := rfl

/-- Initial stage of `chi1Chain` equals `chiE π`. -/
@[simp, grind =]
lemma chi1Chain_zero (π : Perm (Fin n)) : (chi1Chain π) 0 = (chiE π) := rfl

/-- Step recurrence for `chi1Chain` at `r : Fin (chi1Tops π).length`. -/
lemma chi1Chain_succ (π : Perm (Fin n)) (r : Fin (chi1Tops π).length) :
    (chi1Chain π) r.succ = chi1Step π (chi1Chain π r.castSucc) (chi1Tops π)[r] := by
  simp [chi1Chain_def, chi1ChainAux_succ]

private lemma exists_tauStep_lt_of_inv {π : Perm (Fin n)} {f : PartialPerm n} {t a : Fin n}
    (ha_bot : a ∈ (runBottomSet π)) (ha_lt : a < t) (hpa : t < (runPair π) a)
    (hf_dom : ∀ u ∈ (runTopSet π), t ≤ u → u ∉ f.dom)
    (hf_tau : ∀ b ∈ (runBottomSet π), (runPair π) b ∉ f.dom →
      tauStep π f b = tauStep π (chiE π) b ∨ tauStep π f b < t) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (tauStep π f)^[k] a < t := by
  obtain ⟨p, hp1, hpn, hpa_eq⟩ := exists_pos_iterate_tauStep_chiE_eq_self ha_bot
  have hbij := bijOn_tauStep_chiE π
  have hstep : ∀ s : ℕ, s ≤ p →
      (∃ k : ℕ, 1 ≤ k ∧ k ≤ s ∧ (tauStep π f)^[k] a < t) ∨
        (∀ j : ℕ, j ≤ s → (tauStep π f)^[j] a = (tauStep π (chiE π))^[j] a ∧
          (1 ≤ j → t ≤ (tauStep π f)^[j] a)) := by
    intro s hs; induction s with
    | zero =>
      right; intro j hj; obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      exact ⟨rfl, fun h ↦ absurd h (by omega)⟩
    | succ s ih =>
      rcases ih (Nat.le_of_succ_le hs) with ⟨k, hk1, hks, hlt⟩ | hsame
      · exact Or.inl ⟨k, hk1, Nat.le_succ_of_le hks, hlt⟩
      · have hs_eq := (hsame s le_rfl).1
        let c := (tauStep π f)^[s] a
        have hc_bot : c ∈ (runBottomSet π) := by
          change (tauStep π f)^[s] a ∈ (runBottomSet π)
          rw [hs_eq]; exact hbij.mapsTo.iterate s ha_bot
        have hc_dom : (runPair π) c ∉ f.dom := by
          refine hf_dom (runPair π c) (runPair_mem_runTopSet π c) ?_
          rcases Nat.eq_zero_or_pos s with rfl | hs_pos
          · simpa [c] using hpa.le
          · exact ((hsame s le_rfl).2 hs_pos).trans
              (by rw [runPair_def]; exact (self_le_runTopOf π) c)
        have hfc : (tauStep π f)^[s + 1] a = tauStep π f c := Function.iterate_succ_apply' _ _ _
        rcases hf_tau c hc_bot hc_dom with hsame_c | hlt_c
        · by_cases hlt_step : (tauStep π f)^[s + 1] a < t
          · exact Or.inl ⟨s + 1, Nat.succ_pos s, le_rfl, hlt_step⟩
          · right; intro j hj; rcases Nat.lt_or_eq_of_le hj with hj_lt | rfl
            · exact hsame j (Nat.lt_succ_iff.mp hj_lt)
            · refine ⟨?_, fun _ ↦ not_lt.mp hlt_step⟩
              rw [hfc, hsame_c, Function.iterate_succ_apply', ← hs_eq]
        · exact Or.inl ⟨s + 1, Nat.succ_pos s, le_rfl, hfc ▸ hlt_c⟩
  rcases hstep p le_rfl with ⟨k, hk1, hkp, hlt⟩ | hsame
  · exact ⟨k, hk1, hkp.trans hpn, hlt⟩
  · have hfp := hsame p le_rfl
    have hle := hfp.2 hp1
    rw [hfp.1, hpa_eq] at hle
    exact absurd (ha_lt.trans_le hle) (lt_irrefl a)

private lemma findTauImage_spec_of_inv {π : Perm (Fin n)} {f : PartialPerm n} {t a : Fin n}
    (ha_bot : a ∈ (runBottomSet π)) (ha_lt : a < t) (hpa : t < (runPair π) a)
    (hf_dom : ∀ u ∈ (runTopSet π), t ≤ u → u ∉ f.dom)
    (hf_img : f.imgᶜ ⊆ (runBottomSet π))
    (hf_tau : ∀ b ∈ (runBottomSet π), (runPair π) b ∉ f.dom →
      tauStep π f b = tauStep π (chiE π) b ∨ tauStep π f b < t) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
      (∀ m < k, (tauStep π f)^[m] a ∈ (runBottomSet π) ∧
        (runPair π) ((tauStep π f)^[m] a) ∉ f.dom) ∧
      (∀ i : ℕ, 1 ≤ i → i < k → t ≤ (tauStep π f)^[i] a) ∧
      findTauImage π f t a = (tauStep π f)^[k] a ∧
      findTauImage π f t a < t ∧
      findTauImage π f t a ∉ f.img ∧
      ∃ t' : Fin n, f.toFun t' = none ∧ t < t' ∧
        f.iterPreimage t' = findTauImage π f t a ∧
        (runPair π) ((tauStep π f)^[k - 1] a) = t' := by
  have hex := exists_tauStep_lt_of_inv ha_bot ha_lt hpa hf_dom hf_tau
  obtain ⟨k, hk1, hkn, hlt, hmin, heq⟩ := findTauImage_spec π f hex
  have hmem : ∀ m : ℕ, m < k →
      (tauStep π f)^[m] a ∈ (runBottomSet π) ∧
      (runPair π) ((tauStep π f)^[m] a) ∉ f.dom ∧
      (1 ≤ m → (tauStep π f)^[m] a ∉ f.img) := by
    intro m; induction m with
    | zero =>
      intro _; exact ⟨ha_bot, hf_dom _ (runPair_mem_runTopSet π a) hpa.le, fun h ↦ by omega⟩
    | succ m ih =>
      intro hm_lt; obtain ⟨_, hpm, _⟩ := ih (Nat.lt_of_succ_lt hm_lt)
      have hy_not : (tauStep π f)^[m + 1] a ∉ f.img := by
        rw [Function.iterate_succ_apply', tauStep_def]
        exact f.iterPreimage_notMem_img (PartialPerm.notMem_dom_iff.mp hpm)
      have hy_ge : t ≤ (tauStep π f)^[m + 1] a := hmin (m + 1) (Nat.succ_pos m) hm_lt
      have hpy_dom : (runPair π) ((tauStep π f)^[m + 1] a) ∉ f.dom := by
        refine hf_dom _ (runPair_mem_runTopSet π _) (hy_ge.trans ?_)
        rw [runPair_def]; exact (self_le_runTopOf π) _
      exact ⟨hf_img (Finset.mem_compl.mpr hy_not), hpy_dom, fun _ ↦ hy_not⟩
  obtain ⟨_, hpc_dom, hc_img⟩ := hmem (k - 1) (by omega)
  let c := (tauStep π f)^[k - 1] a
  let t' := (runPair π) c
  have hiter_eq : f.iterPreimage t' = findTauImage π f t a := by
    rw [heq, ← Nat.sub_add_cancel hk1, Function.iterate_succ_apply', tauStep_def]
  have hd_not : findTauImage π f t a ∉ f.img := by
    rw [← hiter_eq]; exact f.iterPreimage_notMem_img (PartialPerm.notMem_dom_iff.mp hpc_dom)
  have ht_lt_t' : t < t' := by
    rcases eq_or_lt_of_le hk1 with rfl | hk_gt
    · simpa [c, t'] using hpa
    · have hc_ge : t ≤ c := hmin (k - 1) (by omega) (by omega)
      have hc_le : c ≤ t' := by dsimp only [t']; rw [runPair_def]; exact (self_le_runTopOf π) c
      refine lt_of_le_of_ne (hc_ge.trans hc_le) fun hEq ↦ ?_
      have hct : c = t := le_antisymm (hEq ▸ hc_le) hc_ge
      have hpre_t : f.iterPreimage t = t :=
        PartialPerm.iterPreimage_eq_self_of_notMem_img (hct ▸ hc_img (by omega))
      have hdt : findTauImage π f t a = t := by rw [← hiter_eq, ← hEq, hpre_t]
      exact absurd (hdt ▸ heq.symm ▸ hlt) (lt_irrefl _)
  exact ⟨k, hk1, hkn, fun m hm ↦ ⟨(hmem m hm).1, (hmem m hm).2.1⟩, hmin, heq,
    heq.symm ▸ hlt, hd_not, t', PartialPerm.notMem_dom_iff.mp hpc_dom, ht_lt_t', hiter_eq, rfl⟩

private lemma chi1Step_inv_succ_merge {π : Perm (Fin n)} {r : ℕ} (hr : r < (chi1Tops π).length)
    (ht_top : (chi1Tops π)[r] ∈ (runTopSet π))
    (ht_not_dom : (chi1Tops π)[r] ∉ (chi1ChainAux π r).dom)
    (ht_none : (chi1ChainAux π r).toFun (chi1Tops π)[r] = none)
    (hf_dom : ∀ u ∈ (runTopSet π), (chi1Tops π)[r] ≤ u → u ∉ (chi1ChainAux π r).dom)
    (ih_img : (chi1ChainAux π r).imgᶜ ⊆ (runBottomSet π))
    (hf_tau_lt : ∀ b ∈ (runBottomSet π), (runPair π) b ∉ (chi1ChainAux π r).dom →
      tauStep π (chi1ChainAux π r) b = tauStep π (chiE π) b ∨
        tauStep π (chi1ChainAux π r) b < (chi1Tops π)[r])
    (hidx : (remainingDescRuns π (chi1Tops π)[r].val).idxOf
      (descRunOf π (chi1Tops π)[r]) ≠ 0) :
    let f := (chi1ChainAux π) r; let t := (chi1Tops π)[r]
    ∃ (t' : Fin n) (ht'_none : f.toFun t' = none),
      t < t' ∧
      chi1Step π f t =
        f.extend t (f.iterPreimage t') ht_none (f.iterPreimage_notMem_img ht'_none) ∧
      ∀ b ∈ (runBottomSet π),
        (runPair π) b ∉ (f.extend t (f.iterPreimage t') ht_none
          (f.iterPreimage_notMem_img ht'_none)).dom →
        tauStep π (f.extend t (f.iterPreimage t') ht_none
          (f.iterPreimage_notMem_img ht'_none)) b = tauStep π (chiE π) b ∨
          tauStep π (f.extend t (f.iterPreimage t') ht_none
            (f.iterPreimage_notMem_img ht'_none)) b ≤ t := by
  let f := (chi1ChainAux π) r; let t := (chi1Tops π)[r]; let L := (remainingDescRuns π) t.val
  have hidx_pos : 0 < L.idxOf (descRunOf π t) := Nat.pos_of_ne_zero hidx
  have hprev_lt : L.idxOf (descRunOf π t) - 1 < L.length :=
    prev_idx_lt_length_remainingDescRuns ht_top
  let a := (L[L.idxOf (descRunOf π t) - 1]'hprev_lt).getLast
    (ne_nil_of_mem_remainingDescRuns (List.getElem_mem hprev_lt))
  have ha_eq : (L[L.idxOf (descRunOf π t) - 1]?.getD []).getLast?.getD t = a := by
    rw [List.getElem?_eq_getElem hprev_lt, Option.getD_some,
      List.getLast?_eq_some_getLast, Option.getD_some]
  have hpa : t < (runPair π) a := by
    rw [runPair_def]; exact lt_runTopOf_getLast_prev_remainingDescRuns ht_top hidx_pos
  obtain ⟨_, _, _, _, _, _, _, hd_not, t', ht'_none, ht_lt_t', hiter_eq, _⟩ :=
    findTauImage_spec_of_inv (getLast_prev_remainingDescRuns_mem_runBottomSet ht_top)
      (getLast_prev_remainingDescRuns_lt ht_top hidx_pos) hpa hf_dom ih_img hf_tau_lt
  have hExt : chi1Step π f t =
      f.extend t (f.iterPreimage t') ht_none (f.iterPreimage_notMem_img ht'_none) := by
    rw [chi1Step_def, dite_eq_left ht_none]; dsimp only
    rw [ite_eq_right hidx, ha_eq, dite_eq_left hd_not]
    refine PartialPerm.ext (funext fun x ↦ ?_)
    dsimp only [f, t, a, L]
    simp only [PartialPerm.extend_toFun, hiter_eq]
  refine ⟨t', ht'_none, ht_lt_t', hExt, fun b hb hnot_dom' ↦ ?_⟩
  have hpb_not_f : (runPair π) b ∉ f.dom := fun h ↦
    hnot_dom' (by rw [PartialPerm.dom_extend]; exact Finset.mem_insert_of_mem h)
  by_cases hpb_t' : (runPair π) b = t'
  · right; rw [tauStep_def, hpb_t',
      PartialPerm.iterPreimage_extend_merge_eq f ht_none ht'_none ht_lt_t'.ne' _]
    let b_t := (runBottomOf π) t
    have hbt_pair : (runPair π) b_t = t := runPair_runBottomOf ht_top
    change f.iterPreimage t ≤ t
    rw [← hbt_pair, ← tauStep_def]
    rcases hf_tau_lt b_t (runBottomOf_mem_runBottomSet π t) (hbt_pair ▸ ht_not_dom) with
        heq | hlt
    · rw [heq, tauStep_def, hbt_pair]
      exact (chiE π).iterPreimage_le_of_notMem_dom
        (fun _ _ _ h ↦ Or.inl (lt_of_toFun_chiE_eq_some h))
        (by rw [chiE_dom, Finset.mem_compl, not_not]; exact ht_top)
    · rw [hbt_pair]; exact hlt.le
  · rw [tauStep_def, PartialPerm.iterPreimage_extend_merge_ne f ht_none ht'_none _ (runPair π b)
      hnot_dom' hpb_t', ← tauStep_def]
    exact (hf_tau_lt b hb hpb_not_f).imp id le_of_lt

private lemma chi1Step_inv_succ {π : Perm (Fin n)} {r : ℕ} (hr : r < (chi1Tops π).length)
    (ih_dom : ∀ x : Fin n, x ∈ (chi1ChainAux π r).dom ↔
      x ∉ (runTopSet π) ∨ ∃ (j : ℕ) (hj : j < r), (chi1Tops π)[j]'(lt_trans hj hr) = x)
    (ih_img : (chi1ChainAux π r).imgᶜ ⊆ (runBottomSet π))
    (ih_tau : ∀ b ∈ (runBottomSet π), (runPair π) b ∉ (chi1ChainAux π r).dom →
      tauStep π (chi1ChainAux π r) b = tauStep π (chiE π) b ∨
        (0 < r ∧ ∀ hrl : r - 1 < (chi1Tops π).length,
          tauStep π (chi1ChainAux π r) b ≤ (chi1Tops π)[r - 1]'hrl)) :
    (∀ x : Fin n, x ∈ (chi1ChainAux π (r + 1)).dom ↔
      x ∉ (runTopSet π) ∨ ∃ (j : ℕ) (hj : j < r + 1), (chi1Tops π)[j]'(lt_of_lt_of_le hj hr) = x) ∧
    ((chi1ChainAux π (r + 1)).imgᶜ ⊆ (runBottomSet π)) ∧
    (∀ b ∈ (runBottomSet π), (runPair π) b ∉ (chi1ChainAux π (r + 1)).dom →
      tauStep π (chi1ChainAux π (r + 1)) b = tauStep π (chiE π) b ∨
        (0 < r + 1 ∧ ∀ hrl : r < (chi1Tops π).length,
          tauStep π (chi1ChainAux π (r + 1)) b ≤ (chi1Tops π)[r]'hrl)) := by
  let f := (chi1ChainAux π) r; let t := (chi1Tops π)[r]
  have ht_top : t ∈ (runTopSet π) := (mem_chi1Tops_iff π t).mp (List.getElem_mem _)
  have ht_not_dom : t ∉ f.dom := by
    rw [ih_dom]; rintro (hnot | ⟨j, hj, hEq⟩)
    · exact hnot ht_top
    · exact ((pairwise_lt_chi1Tops π).rel_getElem_of_lt (lt_trans hj hr) hr hj).ne hEq
  have ht_none : f.toFun t = none := PartialPerm.notMem_dom_iff.mp ht_not_dom
  have hf_dom : ∀ u ∈ (runTopSet π), t ≤ u → u ∉ f.dom := fun u hu_top htu hu_dom ↦ by
    rcases (ih_dom u).mp hu_dom with hnot | ⟨j, hj, hEq⟩
    · exact hnot hu_top
    · exact absurd (htu.trans_lt (hEq ▸
        (pairwise_lt_chi1Tops π).rel_getElem_of_lt (lt_trans hj hr) hr hj)) (lt_irrefl _)
  have hf_tau_lt : ∀ b ∈ (runBottomSet π), (runPair π) b ∉ f.dom →
      tauStep π f b = tauStep π (chiE π) b ∨ tauStep π f b < t := fun b hb hdom ↦ by
    rcases ih_tau b hb hdom with heq | ⟨hr_pos, hle⟩
    · exact Or.inl heq
    · exact Or.inr ((hle (by omega)).trans_lt
        ((pairwise_lt_chi1Tops π).rel_getElem_of_lt (by omega) hr (by omega)))
  have hsucc_eq : (chi1ChainAux π) (r + 1) = chi1Step π f t := by
    rw [chi1ChainAux_succ, List.getElem?_eq_getElem hr]
  have hstep_dom_of : ∀ {d : Fin n} {hd : d ∉ f.img},
      chi1Step π f t = f.extend t d ht_none hd →
      (∀ x : Fin n, x ∈ (chi1ChainAux π (r + 1)).dom ↔
        x ∉ (runTopSet π) ∨ ∃ (j : ℕ) (hj : j < r + 1),
          (chi1Tops π)[j]'(lt_of_lt_of_le hj hr) = x) ∧
      ((chi1ChainAux π (r + 1)).imgᶜ ⊆ (runBottomSet π)) := fun hExt ↦ by
    refine ⟨fun x ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hsucc_eq, hExt, PartialPerm.dom_extend, Finset.mem_insert, ih_dom]
      refine ⟨?_, ?_⟩
      · rintro (rfl | hnot | ⟨j, hj, hEq⟩)
        · exact Or.inr ⟨r, Nat.lt_succ_self r, rfl⟩
        · exact Or.inl hnot
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hEq⟩
      · rintro (hnot | ⟨j, hj, hEq⟩)
        · exact Or.inr (Or.inl hnot)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact Or.inr (Or.inr ⟨j, hlt, hEq⟩)
          · exact Or.inl hEq.symm
    · rw [hsucc_eq, hExt, PartialPerm.img_extend, Finset.mem_compl, Finset.mem_insert, not_or] at hy
      exact ih_img (Finset.mem_compl.mpr hy.2)
  by_cases hidx : (remainingDescRuns π t.val).idxOf (descRunOf π t) = 0
  · have hExt : chi1Step π f t = f.extend t (f.iterPreimage t) ht_none
        (f.iterPreimage_notMem_img ht_none) := by
      rw [chi1Step_def, dite_eq_left ht_none]; dsimp only; rw [ite_eq_left hidx]
    obtain ⟨hdom', himg'⟩ := hstep_dom_of hExt
    refine ⟨hdom', himg', fun b hb hnot_dom ↦ ?_⟩
    have hnot_dom' : (runPair π) b ∉ (f.extend t (f.iterPreimage t) ht_none
        (f.iterPreimage_notMem_img ht_none)).dom := by rwa [← hExt, ← hsucc_eq]
    rw [hsucc_eq, hExt, tauStep_def,
      PartialPerm.iterPreimage_extend_self_ne f ht_none _ (runPair π b) hnot_dom', ← tauStep_def]
    have hnot_dom_f : (runPair π) b ∉ f.dom := fun h ↦
      hnot_dom' (by rw [PartialPerm.dom_extend]; exact Finset.mem_insert_of_mem h)
    exact (hf_tau_lt b hb hnot_dom_f).imp id fun hlt ↦ ⟨Nat.succ_pos r, fun _ ↦ hlt.le⟩
  · obtain ⟨t', ht'_none, _, hExt, htau'⟩ :=
      chi1Step_inv_succ_merge hr ht_top ht_not_dom ht_none hf_dom ih_img hf_tau_lt hidx
    obtain ⟨hdom', himg'⟩ := hstep_dom_of hExt
    refine ⟨hdom', himg', fun b hb hnot_dom ↦ ?_⟩
    rw [hsucc_eq, hExt]
    exact (htau' b hb (by rwa [← hExt, ← hsucc_eq])).imp id fun hle ↦ ⟨Nat.succ_pos r, fun _ ↦ hle⟩

private lemma chi1ChainAux_inv (π : Perm (Fin n)) :
    ∀ (k : ℕ) (hk : k ≤ (chi1Tops π).length),
      (∀ x : Fin n, x ∈ (chi1ChainAux π k).dom ↔
        x ∉ (runTopSet π) ∨ ∃ (j : ℕ) (hj : j < k), (chi1Tops π)[j]'(lt_of_lt_of_le hj hk) = x) ∧
      ((chi1ChainAux π k).imgᶜ ⊆ (runBottomSet π)) ∧
      (∀ b ∈ (runBottomSet π), (runPair π) b ∉ (chi1ChainAux π k).dom →
        tauStep π (chi1ChainAux π k) b = tauStep π (chiE π) b ∨
          (0 < k ∧ ∀ hrl : k - 1 < (chi1Tops π).length,
            tauStep π (chi1ChainAux π k) b ≤ (chi1Tops π)[k - 1]'hrl)) := by
  intro k; induction k with
  | zero =>
    intro _
    refine ⟨fun x ↦ ?_, ?_, fun _ _ _ ↦ Or.inl rfl⟩
    · simp [chi1ChainAux_zero, chiE_dom]
    · simp only [chi1ChainAux_zero, chiE_img, compl_compl]; exact Finset.Subset.rfl
  | succ r ih =>
    intro hr_succ; obtain ⟨ih_dom, ih_img, ih_tau⟩ := ih (Nat.le_of_lt hr_succ)
    exact chi1Step_inv_succ hr_succ ih_dom ih_img ih_tau

/-- At every stage `r : Fin (chi1Tops π).length`, for every remaining run bottom
`b ∈ (runBottomSet π)` (with `(chi1Tops π)[r] < (runPair π) b`), either
`tauStep π (chi1Chain π r.succ) b = tauStep π (chiE π) b` or
`tauStep π (chi1Chain π r.succ) b ≤ (chi1Tops π)[r]`. -/
theorem tauStep_eq_or_le_of_chi1Chain (π : Perm (Fin n)) (r : Fin (chi1Tops π).length)
    {b : Fin n} (hb : b ∈ (runBottomSet π)) (hlt : (chi1Tops π)[r] < (runPair π) b) :
    tauStep π (chi1Chain π r.succ) b = tauStep π (chiE π) b ∨
      tauStep π (chi1Chain π r.succ) b ≤ (chi1Tops π)[r] := by
  obtain ⟨hdom, _, htau⟩ := chi1ChainAux_inv π (r.val + 1) r.isLt
  have hnot_dom : (runPair π) b ∉ (chi1ChainAux π (r.val + 1)).dom := by
    rw [hdom]; rintro (hnot | ⟨j, hj, hEq⟩)
    · exact hnot (runPair_mem_runTopSet π b)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
      · exact absurd (hlt.trans (hEq ▸
          (pairwise_lt_chi1Tops π).rel_getElem_of_lt (hj_lt.trans r.isLt) r.isLt hj_lt))
          (lt_irrefl _)
      · exact absurd (hEq ▸ hlt) (lt_irrefl _)
  exact (htau b hb hnot_dom).imp id fun ⟨_, hle⟩ ↦ hle r.isLt

/-- At every stage `k : Fin ((chi1Tops π).length + 1)` with `hk : k.val < (chi1Tops π).length`, for
every remaining run bottom `b ∈ (runBottomSet π)` satisfying `(chi1Tops π)[k.val] ≤ (runPair π) b`,
either `tauStep π (chi1Chain π k) b = tauStep π (chiE π) b` or
`tauStep π (chi1Chain π k) b < (chi1Tops π)[k.val]`. -/
theorem tauStep_eq_or_lt_of_chi1Chain (π : Perm (Fin n)) (k : Fin ((chi1Tops π).length + 1))
    (hk : k.val < (chi1Tops π).length) {b : Fin n} (hb : b ∈ (runBottomSet π))
    (hle : (chi1Tops π)[k.val] ≤ (runPair π) b) :
    tauStep π (chi1Chain π k) b = tauStep π (chiE π) b ∨
      tauStep π (chi1Chain π k) b < (chi1Tops π)[k.val] := by
  obtain ⟨hdom, _, htau⟩ := chi1ChainAux_inv π k.val hk.le
  have hnot_dom : (runPair π) b ∉ (chi1ChainAux π k.val).dom := by
    rw [hdom]; rintro (hnot | ⟨j, hj, hEq⟩)
    · exact hnot (runPair_mem_runTopSet π b)
    · exact absurd (hle.trans_lt (hEq ▸
        (pairwise_lt_chi1Tops π).rel_getElem_of_lt (hj.trans hk) hk hj)) (lt_irrefl _)
  rcases htau b hb hnot_dom with heq | ⟨hr_pos, hle_prev⟩
  · exact Or.inl heq
  · exact Or.inr ((hle_prev (by omega)).trans_lt
      ((pairwise_lt_chi1Tops π).rel_getElem_of_lt (by omega) hk (by omega)))

/-- Domain non-membership at step `r`: `(chi1Tops π)[r]` is unassigned in
`(chi1Chain π) r.castSucc`. -/
theorem chi1Chain_toFun_none (π : Perm (Fin n)) (r : Fin (chi1Tops π).length) :
    (chi1Chain π r.castSucc).toFun (chi1Tops π)[r] = none := by
  obtain ⟨hdom, _, _⟩ := chi1ChainAux_inv π r.val r.isLt.le
  refine PartialPerm.notMem_dom_iff.mp ?_
  change (chi1Tops π)[r] ∉ (chi1ChainAux π r.val).dom
  rw [hdom]; rintro (hnot | ⟨j, hj, hEq⟩)
  · exact hnot ((mem_chi1Tops_iff π _).mp (List.getElem_mem _))
  · exact ((pairwise_lt_chi1Tops π).rel_getElem_of_lt (hj.trans r.isLt) r.isLt hj).ne hEq

/-- Step-by-step well-definedness of `findTauImage` in `chi1Chain`: whenever `t = (chi1Tops π)[r]`
has `0 < (remainingDescRuns π t.val).idxOf (descRunOf π t)`, letting `a` be the run bottom of
the preceding run in `(remainingDescRuns π) t.val`, the iterate `d = findTauImage π f t a = τ^k(a)`
satisfies `d < t`, `d ∉ f.img`, and `∃ t' ∉ f.dom, t < t' ∧ f.iterPreimage t' = d`. -/
theorem chi1Chain_findTauImage_spec (π : Perm (Fin n)) (r : Fin (chi1Tops π).length)
    (hidx : 0 < (remainingDescRuns π (chi1Tops π)[r].val).idxOf (descRunOf π (chi1Tops π)[r])) :
    let f := (chi1Chain π) r.castSucc; let t := (chi1Tops π)[r]
    let L := (remainingDescRuns π) t.val
    let a := (L[L.idxOf (descRunOf π t) - 1]?.getD []).getLast?.getD t
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
      (∀ m < k, (tauStep π f)^[m] a ∈ (runBottomSet π) ∧
        (runPair π) ((tauStep π f)^[m] a) ∉ f.dom) ∧
      (∀ i : ℕ, 1 ≤ i → i < k → t ≤ (tauStep π f)^[i] a) ∧
      findTauImage π f t a = (tauStep π f)^[k] a ∧
      findTauImage π f t a < t ∧
      findTauImage π f t a ∉ f.img ∧
      ∃ t' ∉ f.dom, t < t' ∧ f.iterPreimage t' = findTauImage π f t a ∧
        (runPair π) ((tauStep π f)^[k - 1] a) = t' := by
  intro f t L a
  obtain ⟨hdom, himg, htau⟩ := chi1ChainAux_inv π r.val r.isLt.le
  have ht_top : t ∈ (runTopSet π) := (mem_chi1Tops_iff π t).mp (List.getElem_mem _)
  have hprev_lt : L.idxOf (descRunOf π t) - 1 < L.length :=
    prev_idx_lt_length_remainingDescRuns ht_top
  have ha_eq : a = (L[L.idxOf (descRunOf π t) - 1]'hprev_lt).getLast
      (ne_nil_of_mem_remainingDescRuns (List.getElem_mem hprev_lt)) := by
    dsimp only [a]
    rw [List.getElem?_eq_getElem hprev_lt, Option.getD_some,
      List.getLast?_eq_some_getLast, Option.getD_some]
  have hf_dom : ∀ u ∈ (runTopSet π), t ≤ u → u ∉ f.dom := fun u hu_top htu hu_dom ↦ by
    change u ∈ (chi1ChainAux π r.val).dom at hu_dom
    rcases (hdom u).mp hu_dom with hnot | ⟨j, hj, hEq⟩
    · exact hnot hu_top
    · exact absurd (htu.trans_lt (hEq ▸
        (pairwise_lt_chi1Tops π).rel_getElem_of_lt (hj.trans r.isLt) r.isLt hj)) (lt_irrefl _)
  have hf_tau : ∀ b ∈ (runBottomSet π), (runPair π) b ∉ f.dom →
      tauStep π f b = tauStep π (chiE π) b ∨ tauStep π f b < t := fun b hb hnot ↦ by
    rcases htau b hb hnot with heq | ⟨hr_pos, hle⟩
    · exact Or.inl heq
    · exact Or.inr ((hle (by omega)).trans_lt
        ((pairwise_lt_chi1Tops π).rel_getElem_of_lt (by omega) r.isLt (by omega)))
  obtain ⟨k, hk1, hkn, hmem, hmin, heq, hlt, hd_not, t', ht'_none, ht_lt_t', hiter_eq, hpair⟩ :=
    findTauImage_spec_of_inv (f := f)
      (ha_eq ▸ getLast_prev_remainingDescRuns_mem_runBottomSet ht_top)
      (ha_eq ▸ getLast_prev_remainingDescRuns_lt ht_top hidx)
      (ha_eq ▸
        (by rw [runPair_def]; exact lt_runTopOf_getLast_prev_remainingDescRuns ht_top hidx))
      hf_dom himg hf_tau
  exact ⟨k, hk1, hkn, hmem, hmin, heq, hlt, hd_not, t',
    PartialPerm.notMem_dom_iff.mpr ht'_none, ht_lt_t', hiter_eq, hpair⟩

private lemma chi1Chain_succ_findTauImage (π : Perm (Fin n)) (r : Fin (chi1Tops π).length)
    (hidx : 0 < (remainingDescRuns π (chi1Tops π)[r].val).idxOf (descRunOf π (chi1Tops π)[r])) :
    let f := (chi1Chain π) r.castSucc; let t := (chi1Tops π)[r]
    let L := (remainingDescRuns π) t.val
    let a := (L[L.idxOf (descRunOf π t) - 1]?.getD []).getLast?.getD t
    ∃ (ht : f.toFun t = none) (hd : findTauImage π f t a ∉ f.img),
      (chi1Chain π) r.succ = f.extend t (findTauImage π f t a) ht hd := by
  intro f t L a
  have ht := (chi1Chain_toFun_none π) r
  obtain ⟨_, _, _, _, _, _, _, hd_not, _, _, _, _, _⟩ := chi1Chain_findTauImage_spec π r hidx
  refine ⟨ht, hd_not, ?_⟩
  rw [chi1Chain_succ, chi1Step_def, dite_eq_left ht]; dsimp only
  rw [ite_eq_right (Nat.ne_of_gt hidx), dite_eq_left hd_not]

/-- Step specification for `chi1Chain` in the exact self-close / path-merge form required by
`PartialPerm.permOrbit_le_iff_of_selfClosePred`. -/
theorem chi1Chain_step_spec (π : Perm (Fin n)) (r : Fin (chi1Tops π).length)
    (ht : (chi1Chain π r.castSucc).toFun (chi1Tops π)[r] = none) :
    ((remainingDescRuns π (chi1Tops π)[r].val).idxOf (descRunOf π (chi1Tops π)[r]) = 0 →
      (chi1Chain π) r.succ = (chi1Chain π r.castSucc).extend (chi1Tops π)[r]
        ((chi1Chain π r.castSucc).iterPreimage (chi1Tops π)[r]) ht
        ((chi1Chain π r.castSucc).iterPreimage_notMem_img ht)) ∧
    ((remainingDescRuns π (chi1Tops π)[r].val).idxOf (descRunOf π (chi1Tops π)[r]) ≠ 0 →
      ∃ (t' : Fin n) (ht' : (chi1Chain π r.castSucc).toFun t' = none),
        (chi1Tops π)[r] < t' ∧
        (chi1Chain π r.castSucc).iterPreimage t' < (chi1Tops π)[r] ∧
        (chi1Chain π) r.succ = (chi1Chain π r.castSucc).extend (chi1Tops π)[r]
          ((chi1Chain π r.castSucc).iterPreimage t') ht
          ((chi1Chain π r.castSucc).iterPreimage_notMem_img ht')) := by
  let f := (chi1Chain π) r.castSucc; let t := (chi1Tops π)[r]
  constructor
  · intro hidx0
    rw [chi1Chain_succ, chi1Step_def, dite_eq_left ht]; dsimp only
    rw [ite_eq_left (by simpa [t] using hidx0)]
  · intro hidx_ne
    have hidx_pos : 0 < (remainingDescRuns π t.val).idxOf (descRunOf π t) :=
      Nat.pos_of_ne_zero hidx_ne
    obtain ⟨_, _, _, _, _, _, hlt_d, _, t', ht'_not_dom, ht_lt_t', hiter_eq, _⟩ :=
      chi1Chain_findTauImage_spec π r hidx_pos
    obtain ⟨_, _, hExt⟩ := chi1Chain_succ_findTauImage π r hidx_pos
    refine ⟨t', PartialPerm.notMem_dom_iff.mp ht'_not_dom, ht_lt_t', hiter_eq ▸ hlt_d,
      hExt.trans ?_⟩
    refine PartialPerm.ext (funext fun x ↦ ?_); simp only [PartialPerm.extend_toFun, hiter_eq]

/-- The final partial permutation in `chi1Chain π` has full domain `Finset.univ`. -/
theorem chi1Chain_last_dom (π : Perm (Fin n)) :
    (chi1Chain π (Fin.last (chi1Tops π).length)).dom = Finset.univ := by
  refine PartialPerm.dom_chain_last_eq_univ (chi1Tops π) (pairwise_lt_chi1Tops π)
    (mem_chi1Tops_iff_notMem_dom π) (chi1Chain π) (chi1Chain_zero π) fun r ht ↦ ?_
  by_cases h0 : (remainingDescRuns π (chi1Tops π)[r].val).idxOf (descRunOf π (chi1Tops π)[r]) = 0
  · exact Or.inl ((chi1Chain_step_spec π r ht).1 h0)
  · exact Or.inr ((chi1Chain_step_spec π r ht).2 h0)

end Chi1ChainConstruction

/-! ### 3. The bijection `chi1` and its statistic identities -/

section Chi1Properties

variable {n : ℕ}

/-- The first-variant bijection `χ₁(π) : Perm (Fin n)`, obtained by completing `chiE π` via
`chi1Chain π`. -/
def chi1 (π : Perm (Fin n)) : Perm (Fin n) :=
  (chi1Chain π (Fin.last (chi1Tops π).length)).toPerm (chi1Chain_last_dom π)

/-- Definitional unfolding of `chi1`. -/
lemma chi1_def (π : Perm (Fin n)) :
    (chi1 π) = (chi1Chain π (Fin.last (chi1Tops π).length)).toPerm (chi1Chain_last_dom π) := rfl

private lemma chi1Chain_toFun_agree (π : Perm (Fin n)) (k m : ℕ)
    (hk : k ≤ m) (hm : m ≤ (chi1Tops π).length) {x : Fin n}
    (hx : x ∈ (chi1Chain π ⟨k, Nat.lt_succ_of_le (hk.trans hm)⟩).dom) :
    (chi1Chain π ⟨m, Nat.lt_succ_of_le hm⟩).toFun x =
      (chi1Chain π ⟨k, Nat.lt_succ_of_le (hk.trans hm)⟩).toFun x := by
  induction m with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; rfl
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hkm : k ≤ m := Nat.lt_succ_iff.mp hlt
      have hm_lt : m < (chi1Tops π).length := hm
      let r : Fin (chi1Tops π).length := ⟨m, hm_lt⟩
      have hxt : x ≠ (chi1Tops π)[r] := by
        intro hEq; subst hEq
        obtain ⟨hdom, _, _⟩ := chi1ChainAux_inv π k (hkm.trans hm_lt.le)
        change (chi1Tops π)[r] ∈ (chi1ChainAux π k).dom at hx
        rcases (hdom (chi1Tops π)[r]).mp hx with hnot | ⟨j, hj, hEq'⟩
        · exact hnot ((mem_chi1Tops_iff π _).mp (List.getElem_mem _))
        · exact ((pairwise_lt_chi1Tops π).rel_getElem_of_lt
            (hj.trans (Nat.lt_of_le_of_lt hkm hm_lt)) hm_lt (hj.trans_le hkm)).ne hEq'
      have ht := (chi1Chain_toFun_none π) r
      have hstep : (chi1Chain π r.succ).toFun x = (chi1Chain π r.castSucc).toFun x := by
        by_cases h0 :
            (remainingDescRuns π (chi1Tops π)[r].val).idxOf (descRunOf π (chi1Tops π)[r]) = 0
        · rw [(chi1Chain_step_spec π r ht).1 h0, PartialPerm.extend_toFun, ite_eq_right hxt]
        · obtain ⟨_, _, _, _, hpm⟩ := (chi1Chain_step_spec π r ht).2 h0
          rw [hpm, PartialPerm.extend_toFun, ite_eq_right hxt]
      exact hstep.trans (ih hkm hm_lt.le hx)
    · rfl

private lemma chi1Chain_pathBound (π : Perm (Fin n)) (r : Fin (chi1Tops π).length) :
    ∀ (u : Fin n), u ∈ (chi1Chain π r.castSucc).dom → ∀ (v : Fin n),
      (chi1Chain π r.castSucc).toFun u = some v → u < v ∨ (u < (chi1Tops π)[r] ∧ v ≤ u) := by
  rcases r with ⟨k, hk⟩; induction k with
  | zero => intro u _ v huv; change (chiE π).toFun u = some v at huv
            exact Or.inl (lt_of_toFun_chiE_eq_some huv)
  | succ k ih =>
    have hk' : k < (chi1Tops π).length := Nat.lt_of_succ_lt hk
    have ih' := ih hk'; let rk : Fin (chi1Tops π).length := ⟨k, hk'⟩
    have hlt_step : (chi1Tops π)[rk] < (chi1Tops π)[(⟨k + 1, hk⟩ : Fin (chi1Tops π).length)] :=
      (pairwise_lt_chi1Tops π).rel_getElem_of_lt hk' hk (Nat.lt_succ_self k)
    have ht := (chi1Chain_toFun_none π) rk
    have hd_le : ∃ d : Fin n, d ≤ (chi1Tops π)[rk] ∧
        ∀ x : Fin n, (chi1Chain π rk.succ).toFun x =
          if x = (chi1Tops π)[rk] then some d else (chi1Chain π rk.castSucc).toFun x := by
      by_cases h0 :
          (remainingDescRuns π (chi1Tops π)[rk].val).idxOf (descRunOf π (chi1Tops π)[rk]) = 0
      · exact ⟨_, (chi1Chain π rk.castSucc).iterPreimage_le_of_notMem_dom ih'
            (PartialPerm.notMem_dom_iff.mpr ht), fun x ↦ by
          rw [(chi1Chain_step_spec π rk ht).1 h0, PartialPerm.extend_toFun]⟩
      · obtain ⟨_, _, _, hdt', hpm⟩ := (chi1Chain_step_spec π rk ht).2 h0
        exact ⟨_, hdt'.le, fun x ↦ by rw [hpm, PartialPerm.extend_toFun]⟩
    rcases hd_le with ⟨d, hd, hfun⟩
    intro u _ v huv; change (chi1Chain π rk.succ).toFun u = some v at huv; rw [hfun] at huv
    by_cases hut : u = (chi1Tops π)[rk]
    · subst hut; simp only [↓reduceIte, Option.some.injEq] at huv; subst huv
      exact Or.inr ⟨hlt_step, hd⟩
    · simp only [hut, ↓reduceIte] at huv
      exact (ih' u (PartialPerm.mem_dom_iff_exists.mpr ⟨v, huv⟩) v huv).imp id
        fun ⟨hutk, hvu⟩ ↦ ⟨lt_trans hutk hlt_step, hvu⟩

/-- `chi1 π` agrees with `chiE π` outside `runTopSet π` and has weak deficiencies (`(chi1 π) i ≤ i`)
on `runTopSet π`. -/
theorem chi1_agrees_chiE (π : Perm (Fin n)) :
    (∀ i ∉ (runTopSet π), (chiE π).toFun i = some (chi1 π i)) ∧
      (∀ i ∈ (runTopSet π), (chi1 π) i ≤ i) := by
  constructor
  · intro i hi
    have hi_dom : i ∈ (chi1Chain π 0).dom := by
      rw [chi1Chain_zero, chiE_dom]; exact Finset.mem_compl.mpr hi
    have hlast := chi1Chain_toFun_agree π 0 (chi1Tops π).length (Nat.zero_le _) le_rfl hi_dom
    have hto := PartialPerm.toFun_eq_some_toPerm _ (chi1Chain_last_dom π) i
    change (chi1Chain π (Fin.last (chi1Tops π).length)).toFun i = some (chi1 π i) at hto
    have hfin0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩ : Fin ((chi1Tops π).length + 1)) = 0 := rfl
    have hfinL : (⟨(chi1Tops π).length, Nat.lt_succ_of_le le_rfl⟩ : Fin ((chi1Tops π).length + 1)) =
        Fin.last (chi1Tops π).length := rfl
    rw [hfin0, hfinL, chi1Chain_zero] at hlast; exact hlast.symm.trans hto
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((mem_chi1Tops_iff π i).mpr hi)
    let r : Fin (chi1Tops π).length := ⟨j, hj⟩
    have ht := (chi1Chain_toFun_none π) r; have hpb := chi1Chain_pathBound π r
    have hstep_le : ∃ d : Fin n, d ≤ (chi1Tops π)[r] ∧
        (chi1Chain π r.succ).toFun (chi1Tops π)[r] = some d := by
      by_cases h0 :
          (remainingDescRuns π (chi1Tops π)[r].val).idxOf (descRunOf π (chi1Tops π)[r]) = 0
      · refine ⟨(chi1Chain π r.castSucc).iterPreimage (chi1Tops π)[r],
          (chi1Chain π r.castSucc).iterPreimage_le_of_notMem_dom hpb
            (PartialPerm.notMem_dom_iff.mpr ht), ?_⟩
        rw [(chi1Chain_step_spec π r ht).1 h0, PartialPerm.extend_toFun]; simp
      · obtain ⟨_, _, _, hdt', hpm⟩ := (chi1Chain_step_spec π r ht).2 h0
        refine ⟨_, hdt'.le, ?_⟩; rw [hpm, PartialPerm.extend_toFun]; simp
    obtain ⟨d, hd, hfd⟩ := hstep_le
    have hlast := chi1Chain_toFun_agree π (r.1 + 1) (chi1Tops π).length r.isLt le_rfl
      (PartialPerm.mem_dom_iff_exists.mpr ⟨d, hfd⟩)
    have hfinL : (⟨(chi1Tops π).length, Nat.lt_succ_of_le le_rfl⟩ : Fin ((chi1Tops π).length + 1)) =
        Fin.last (chi1Tops π).length := rfl
    rw [hfinL] at hlast
    exact (PartialPerm.toPerm_apply _ (chi1Chain_last_dom π) (hlast.trans hfd)) ▸ hd

/-- The weak deficiency set of `chi1 π` equals `runTopSet π`. -/
theorem weakDeficiencySet_chi1 (π : Perm (Fin n)) :
    (weakDeficiencySet (chi1 π)) = (runTopSet π) :=
  weakDeficiencySet_eq_runTopSet_of_agrees_chiE (chi1_agrees_chiE π).1 (chi1_agrees_chiE π).2

/-- The weak deficiency values of `chi1 π` equal `runBottomSet π`. -/
theorem weakDeficiencyValues_chi1 (π : Perm (Fin n)) :
    (weakDeficiencyValues (chi1 π)) = (runBottomSet π) :=
  weakDeficiencyValues_eq_runBottomSet_of_agrees_chiE
    (chi1_agrees_chiE π).1 (chi1_agrees_chiE π).2

/-- The strict excedance set of `chi1 π` equals `(runTopSet π)ᶜ`. -/
theorem excedanceSet_chi1 (π : Perm (Fin n)) :
    (chi1 π).excedanceSet = (runTopSet π)ᶜ :=
  excedanceSet_eq_compl_runTopSet_of_agrees_chiE (chi1_agrees_chiE π).1 (chi1_agrees_chiE π).2

/-- The strict excedance values of `chi1 π` equal `(runBottomSet π)ᶜ`. -/
theorem excedanceValues_chi1 (π : Perm (Fin n)) :
    (excedanceValues (chi1 π)) = (runBottomSet π)ᶜ :=
  excedanceValues_eq_compl_runBottomSet_of_agrees_chiE
    (chi1_agrees_chiE π).1 (chi1_agrees_chiE π).2

/-- The multiset of invisible inversion bottoms of `chi1 π` equals `descentViewBottoms π`. -/
theorem invisibleInversionBottoms_chi1 (π : Perm (Fin n)) :
    (invisibleInversionBottoms (chi1 π)) = (descentViewBottoms π) :=
  invisibleInversionBottoms_eq_of_agrees_chiE (chi1_agrees_chiE π).1 (chi1_agrees_chiE π).2

/-- The global ascents of `chi1 π` equal `globalAscents π`. -/
theorem globalAscents_chi1 (π : Perm (Fin n)) :
    (globalAscents (chi1 π)) = (globalAscents π) :=
  globalAscents_eq_of_agrees_chiE (chi1_agrees_chiE π).1 (chi1_agrees_chiE π).2

/-- The cycle maxima of `chi1 π` equal `leftToRightMaxValues π`. -/
theorem cycleMaxima_chi1 (π : Perm (Fin n)) :
    (cycleMaxima (chi1 π)) = (leftToRightMaxValues π) := by
  ext v; rw [mem_cycleMaxima_iff]
  have hchar := PartialPerm.permOrbit_le_iff_of_selfClosePred
    (f₀ := (chiE π)) (fun _ _ _ h ↦ lt_of_toFun_chiE_eq_some h)
    (chi1Tops π) (pairwise_lt_chi1Tops π) (mem_chi1Tops_iff_notMem_dom π)
    (chi1Chain π) (chi1Chain_zero π)
    (fun t : Fin n ↦ (remainingDescRuns π t.val).idxOf (descRunOf π t) = 0)
    (chi1Chain_step_spec π) (chi1 π)
    (fun x _ ↦ PartialPerm.toFun_eq_some_toPerm _ (chi1Chain_last_dom π) x) v
  rw [hchar, chiE_dom, compl_compl, mem_leftToRightMaxValues_iff_idxOf_remainingDescRuns_zero]

end Chi1Properties

/-! ### 4. Injectivity and bijectivity of `chi1` (Proposition `p:injective`) -/

section Injectivity

variable {n : ℕ}

private lemma iterate_inj_tauStep {π : Perm (Fin n)} {f : PartialPerm n} {u v : Fin n}
    (m : ℕ)
    (hu : ∀ j < m, (tauStep π f)^[j] u ∈ runBottomSet π ∧ runPair π ((tauStep π f)^[j] u) ∉ f.dom)
    (hv : ∀ j < m, (tauStep π f)^[j] v ∈ runBottomSet π ∧ runPair π ((tauStep π f)^[j] v) ∉ f.dom)
    (hEq : (tauStep π f)^[m] u = (tauStep π f)^[m] v) : u = v := by
  induction m with
  | zero => simpa using hEq
  | succ m ih =>
    simp only [Function.iterate_succ_apply'] at hEq
    exact ih (fun j hj ↦ hu j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hv j (Nat.lt_succ_of_lt hj))
      (injOn_tauStep π f (hu m (Nat.lt_succ_self m)) (hv m (Nat.lt_succ_self m)) hEq)

private lemma chi1_apply_step_self (π : Perm (Fin n)) (r : Fin (chi1Tops π).length)
    (hidx : (remainingDescRuns π (chi1Tops π)[r].val).idxOf (descRunOf π (chi1Tops π)[r]) = 0) :
    (chi1 π) (chi1Tops π)[r] = (chi1Chain π r.castSucc).iterPreimage (chi1Tops π)[r] := by
  have ht := (chi1Chain_toFun_none π) r
  have hExt := (chi1Chain_step_spec π r ht).1 hidx
  have hdom : (chi1Tops π)[r] ∈ (chi1Chain π r.succ).dom := by
    rw [hExt, PartialPerm.dom_extend]; exact Finset.mem_insert_self _ _
  have ha := chi1Chain_toFun_agree π (r.1 + 1) (chi1Tops π).length r.isLt le_rfl hdom
  have hft : (chi1Chain π r.succ).toFun (chi1Tops π)[r] =
      some ((chi1Chain π r.castSucc).iterPreimage (chi1Tops π)[r]) := by
    rw [hExt, PartialPerm.extend_toFun]; simp
  exact PartialPerm.toPerm_apply _ (chi1Chain_last_dom π) (ha.trans hft)

private lemma chi1_apply_step_merge (π : Perm (Fin n)) (r : Fin (chi1Tops π).length)
    (hidx : 0 < (remainingDescRuns π (chi1Tops π)[r].val).idxOf (descRunOf π (chi1Tops π)[r])) :
    let L := (remainingDescRuns π) (chi1Tops π)[r].val
    let a := (L[L.idxOf (descRunOf π (chi1Tops π)[r]) - 1]?.getD []).getLast?.getD (chi1Tops π)[r]
    (chi1 π) (chi1Tops π)[r] = findTauImage π (chi1Chain π r.castSucc) (chi1Tops π)[r] a := by
  intro L a
  obtain ⟨_, _, hExt⟩ := chi1Chain_succ_findTauImage π r hidx
  have hdom : (chi1Tops π)[r] ∈ (chi1Chain π r.succ).dom := by
    rw [hExt, PartialPerm.dom_extend]; exact Finset.mem_insert_self _ _
  have ha := chi1Chain_toFun_agree π (r.1 + 1) (chi1Tops π).length r.isLt le_rfl hdom
  have hft : (chi1Chain π r.succ).toFun (chi1Tops π)[r] =
      some (findTauImage π (chi1Chain π r.castSucc) (chi1Tops π)[r] a) := by
    rw [hExt, PartialPerm.extend_toFun, ite_eq_left rfl]
  exact PartialPerm.toPerm_apply _ (chi1Chain_last_dom π) (ha.trans hft)

private lemma chi1ChainAux_eq_of_chi1_eq {π₁ π₂ : Perm (Fin n)} (hchi : (chi1 π₁) = (chi1 π₂))
    (hchiE : (chiE π₁) = (chiE π₂)) (htops : (chi1Tops π₁) = (chi1Tops π₂)) :
    ∀ k : ℕ, k ≤ (chi1Tops π₁).length → (chi1ChainAux π₁) k = (chi1ChainAux π₂) k := by
  intro k hk; induction k with
  | zero => rw [chi1ChainAux_zero, chi1ChainAux_zero, hchiE]
  | succ r ih =>
    have hr₁ : r < (chi1Tops π₁).length := hk; have hr₂ : r < (chi1Tops π₂).length := htops ▸ hr₁
    have ih_r := ih (Nat.le_of_lt hr₁)
    let r₁ : Fin (chi1Tops π₁).length := ⟨r, hr₁⟩; let r₂ : Fin (chi1Tops π₂).length := ⟨r, hr₂⟩
    have ht_eq : (chi1Tops π₁)[r₁] = (chi1Tops π₂)[r₂] := by simp [r₁, r₂, htops]
    let t := (chi1Tops π₁)[r₁]
    refine PartialPerm.ext (funext fun x ↦ ?_)
    change (chi1Chain π₁ r₁.succ).toFun x = (chi1Chain π₂ r₂.succ).toFun x
    by_cases hxt : x = t
    · subst hxt
      have hdom_of : ∀ (π : Perm (Fin n)) (r₀ : Fin (chi1Tops π).length),
          (chi1Tops π)[r₀] ∈ (chi1Chain π r₀.succ).dom := fun π r₀ ↦ by
        have ht₀ := (chi1Chain_toFun_none π) r₀
        by_cases h0 : (remainingDescRuns π (chi1Tops π)[r₀].val).idxOf
            (descRunOf π (chi1Tops π)[r₀]) = 0
        · rw [(chi1Chain_step_spec π r₀ ht₀).1 h0, PartialPerm.dom_extend]
          exact Finset.mem_insert_self _ _
        · obtain ⟨_, _, _, _, hpm⟩ := (chi1Chain_step_spec π r₀ ht₀).2 h0
          rw [hpm, PartialPerm.dom_extend]; exact Finset.mem_insert_self _ _
      have hdom₂ : t ∈ (chi1Chain π₂ r₂.succ).dom := by
        change (chi1Tops π₁)[r₁] ∈ (chi1Chain π₂ r₂.succ).dom
        rw [ht_eq]; exact hdom_of π₂ r₂
      have ha₁ : (chi1Chain π₁ (Fin.last (chi1Tops π₁).length)).toFun t =
          (chi1Chain π₁ r₁.succ).toFun t :=
        chi1Chain_toFun_agree π₁ (r + 1) (chi1Tops π₁).length hr₁ le_rfl (hdom_of π₁ r₁)
      have ha₂ : (chi1Chain π₂ (Fin.last (chi1Tops π₂).length)).toFun t =
          (chi1Chain π₂ r₂.succ).toFun t :=
        chi1Chain_toFun_agree π₂ (r + 1) (chi1Tops π₂).length hr₂ le_rfl hdom₂
      have hf₁ := PartialPerm.toFun_eq_some_toPerm _ (chi1Chain_last_dom π₁) t
      have hf₂ := PartialPerm.toFun_eq_some_toPerm _ (chi1Chain_last_dom π₂) t
      change (chi1Chain π₁ (Fin.last (chi1Tops π₁).length)).toFun t = some (chi1 π₁ t) at hf₁
      change (chi1Chain π₂ (Fin.last (chi1Tops π₂).length)).toFun t = some (chi1 π₂ t) at hf₂
      rw [← ha₁, hf₁, ← ha₂, hf₂, hchi]
    · have step_ne : ∀ (π : Perm (Fin n)) (r₀ : Fin (chi1Tops π).length), x ≠ (chi1Tops π)[r₀] →
          (chi1Chain π r₀.succ).toFun x = (chi1Chain π r₀.castSucc).toFun x := fun π r₀ hne ↦ by
        have ht₀ := (chi1Chain_toFun_none π) r₀
        by_cases h0 :
            (remainingDescRuns π (chi1Tops π)[r₀].val).idxOf (descRunOf π (chi1Tops π)[r₀]) = 0
        · rw [(chi1Chain_step_spec π r₀ ht₀).1 h0, PartialPerm.extend_toFun, ite_eq_right hne]
        · obtain ⟨_, _, _, _, hpm⟩ := (chi1Chain_step_spec π r₀ ht₀).2 h0
          rw [hpm, PartialPerm.extend_toFun, ite_eq_right hne]
      rw [step_ne π₁ r₁ hxt, step_ne π₂ r₂ (ht_eq ▸ hxt)]
      exact congrArg (fun p : PartialPerm n ↦ p.toFun x) ih_r

private lemma chi1_self_vs_merge_false {π₁ π₂ : Perm (Fin n)} (hchi : (chi1 π₁) = (chi1 π₂))
    {t : Fin n} (ht_top₂ : t ∈ (runTopSet π₂))
    {r₁ : Fin (chi1Tops π₁).length} {r₂ : Fin (chi1Tops π₂).length}
    (ht₁ : (chi1Tops π₁)[r₁] = t) (ht₂ : (chi1Tops π₂)[r₂] = t)
    (hf_eq : (chi1Chain π₁) r₁.castSucc = (chi1Chain π₂) r₂.castSucc)
    (h0₁ : (remainingDescRuns π₁ t.val).idxOf (descRunOf π₁ t) = 0)
    (h0₂ : (remainingDescRuns π₂ t.val).idxOf (descRunOf π₂ t) ≠ 0) : False := by
  let f := (chi1Chain π₁) r₁.castSucc
  have hidx₂ : 0 < (remainingDescRuns π₂ (chi1Tops π₂)[r₂].val).idxOf
      (descRunOf π₂ (chi1Tops π₂)[r₂]) := by
    rw [ht₂]; exact Nat.pos_of_ne_zero h0₂
  have hd₁ : (chi1 π₁) t = f.iterPreimage t := by
    have hs := chi1_apply_step_self π₁ r₁ (by simpa [ht₁] using h0₁)
    simpa [ht₁, f] using hs
  let L₂ := (remainingDescRuns π₂) t.val
  let a₂ := (L₂[L₂.idxOf (descRunOf π₂ t) - 1]?.getD []).getLast?.getD t
  have hd₂ : (chi1 π₂) t = findTauImage π₂ f t a₂ := by
    have hs := chi1_apply_step_merge π₂ r₂ hidx₂
    rw [ht₂, ← hf_eq] at hs; exact hs
  obtain ⟨k₂, hk₂1, _, hmem₂, _, heq₂, _, _, t'₂, _, ht_lt_t'₂, _, hpair₂⟩ :=
    chi1Chain_findTauImage_spec π₂ r₂ hidx₂
  rw [ht₂] at heq₂ ht_lt_t'₂ hpair₂
  rw [← hf_eq] at heq₂ hpair₂
  have hmem₂_a := hmem₂ (k₂ - 1) (by omega)
  rw [ht₂, ← hf_eq] at hmem₂_a
  have hb_bot : (runBottomOf π₂) t ∈ (runBottomSet π₂) := (runBottomOf_mem_runBottomSet π₂) t
  have hb_pair : (runPair π₂) (runBottomOf π₂ t) = t := runPair_runBottomOf ht_top₂
  have hb_dom : (runPair π₂) (runBottomOf π₂ t) ∉ f.dom := by
    rw [hb_pair, ← ht₁]; exact PartialPerm.notMem_dom_iff.mpr (chi1Chain_toFun_none π₁ r₁)
  have htau_eq : tauStep π₂ f (runBottomOf π₂ t) =
      tauStep π₂ f ((tauStep π₂ f)^[k₂ - 1] a₂) := by
    rw [tauStep_def, hb_pair, ← hd₁, hchi, hd₂, heq₂]
    conv_lhs => rw [← Nat.sub_add_cancel hk₂1, Function.iterate_succ_apply']
  have hpair_eq := congrArg (runPair π₂) (injOn_tauStep π₂ f ⟨hb_bot, hb_dom⟩ hmem₂_a htau_eq)
  rw [hb_pair, hpair₂] at hpair_eq
  exact absurd (hpair_eq ▸ ht_lt_t'₂) (lt_irrefl _)

private lemma chi1_merge_vs_merge_eq {π₁ π₂ : Perm (Fin n)} (hchi : (chi1 π₁) = (chi1 π₂))
    (hset : (descRunSet π₁) = (descRunSet π₂)) {t : Fin n} (ht₁_top : t ∈ (runTopSet π₁))
    (ht₂_top : t ∈ (runTopSet π₂)) {r₁ : Fin (chi1Tops π₁).length} {r₂ : Fin (chi1Tops π₂).length}
    (ht₁ : (chi1Tops π₁)[r₁] = t) (ht₂ : (chi1Tops π₂)[r₂] = t)
    (hf_eq : (chi1Chain π₁) r₁.castSucc = (chi1Chain π₂) r₂.castSucc)
    (hpos₁ : 0 < (remainingDescRuns π₁ t.val).idxOf (descRunOf π₁ t))
    (hpos₂ : 0 < (remainingDescRuns π₂ t.val).idxOf (descRunOf π₂ t)) :
    let L₁ := (remainingDescRuns π₁) t.val; let L₂ := (remainingDescRuns π₂) t.val
    (L₁[L₁.idxOf (descRunOf π₁ t) - 1]'(prev_idx_lt_length_remainingDescRuns ht₁_top)).getLast
        (ne_nil_of_mem_remainingDescRuns (List.getElem_mem _)) =
      (L₂[L₂.idxOf (descRunOf π₂ t) - 1]'(prev_idx_lt_length_remainingDescRuns ht₂_top)).getLast
        (ne_nil_of_mem_remainingDescRuns (List.getElem_mem _)) := by
  intro L₁ L₂
  have hrun := descRunOf_eq_of_descRunSet_eq hset
  have hpair : ∀ b : Fin n, (runPair π₁) b = (runPair π₂) b := fun b ↦ by
    simp only [runPair_def, runTopOf_def, hrun b]
  have hRB : (runBottomSet π₁) = (runBottomSet π₂) := by
    ext v; rw [← runBottomOf_eq_self_iff π₁ v, ← runBottomOf_eq_self_iff π₂ v]
    simp only [runBottomOf_def, hrun v]
  let f := (chi1Chain π₁) r₁.castSucc
  have htau_fun : tauStep π₂ f = tauStep π₁ f := funext fun b ↦ by simp only [tauStep_def, hpair b]
  have hidx₁ : 0 < (remainingDescRuns π₁ (chi1Tops π₁)[r₁].val).idxOf
      (descRunOf π₁ (chi1Tops π₁)[r₁]) := by simpa [ht₁] using hpos₁
  have hidx₂ : 0 < (remainingDescRuns π₂ (chi1Tops π₂)[r₂].val).idxOf
      (descRunOf π₂ (chi1Tops π₂)[r₂]) := by simpa [ht₂] using hpos₂
  obtain ⟨k₁, hk₁1, _, hmem₁, hmin₁, heq₁, _, _, _, _, _, _, _⟩ :=
    chi1Chain_findTauImage_spec π₁ r₁ hidx₁
  obtain ⟨k₂, hk₂1, _, hmem₂, hmin₂, heq₂, _, _, _, _, _, _, _⟩ :=
    chi1Chain_findTauImage_spec π₂ r₂ hidx₂
  let a₁ := (L₁[L₁.idxOf (descRunOf π₁ t) - 1]?.getD []).getLast?.getD t
  let a₂ := (L₂[L₂.idxOf (descRunOf π₂ t) - 1]?.getD []).getLast?.getD t
  have hd₁ : (chi1 π₁) t = (tauStep π₁ f)^[k₁] a₁ := by
    have hs := chi1_apply_step_merge π₁ r₁ hidx₁; rw [ht₁] at hs heq₁; exact hs.trans heq₁
  have hd₂ : (chi1 π₂) t = (tauStep π₁ f)^[k₂] a₂ := by
    have hs := chi1_apply_step_merge π₂ r₂ hidx₂; rw [ht₂, ← hf_eq] at hs heq₂
    rw [htau_fun] at heq₂; exact hs.trans heq₂
  have heq_iter : (tauStep π₁ f)^[k₁] a₁ = (tauStep π₁ f)^[k₂] a₂ := by rw [← hd₁, ← hd₂, hchi]
  have hm₁_mem : ∀ m < k₁, (tauStep π₁ f)^[m] a₁ ∈ (runBottomSet π₁) ∧
      (runPair π₁) ((tauStep π₁ f)^[m] a₁) ∉ f.dom := by simpa only [ht₁] using hmem₁
  have hm₂_mem : ∀ m < k₂, (tauStep π₁ f)^[m] a₂ ∈ (runBottomSet π₁) ∧
      (runPair π₁) ((tauStep π₁ f)^[m] a₂) ∉ f.dom := fun m hm ↦ by
    have h2 := hmem₂ m hm; rw [ht₂, ← hf_eq, htau_fun, ← hRB] at h2
    simpa only [hpair] using h2
  have hprev₁ := prev_idx_lt_length_remainingDescRuns ht₁_top
  have hprev₂ := prev_idx_lt_length_remainingDescRuns ht₂_top
  have ha₁_eq : a₁ = (L₁[L₁.idxOf (descRunOf π₁ t) - 1]'hprev₁).getLast
      (ne_nil_of_mem_remainingDescRuns (List.getElem_mem hprev₁)) := by
    dsimp only [a₁]; rw [List.getElem?_eq_getElem hprev₁, Option.getD_some,
      List.getLast?_eq_some_getLast, Option.getD_some]
  have ha₂_eq : a₂ = (L₂[L₂.idxOf (descRunOf π₂ t) - 1]'hprev₂).getLast
      (ne_nil_of_mem_remainingDescRuns (List.getElem_mem hprev₂)) := by
    dsimp only [a₂]; rw [List.getElem?_eq_getElem hprev₂, Option.getD_some,
      List.getLast?_eq_some_getLast, Option.getD_some]
  have ha₁_lt : a₁ < t := ha₁_eq ▸ getLast_prev_remainingDescRuns_lt ht₁_top hpos₁
  have ha₂_lt : a₂ < t := ha₂_eq ▸ getLast_prev_remainingDescRuns_lt ht₂_top hpos₂
  have ha₁_a₂ : a₁ = a₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hshift : (tauStep π₁ f)^[k₁] a₁ = (tauStep π₁ f)^[k₁] ((tauStep π₁ f)^[k₂ - k₁] a₂) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact heq_iter
      have hback := iterate_inj_tauStep k₁ hm₁_mem (fun j hj ↦ by
        rw [← Function.iterate_add_apply]; exact hm₂_mem (j + (k₂ - k₁)) (by omega)) hshift
      have hmin₂' := hmin₂ (k₂ - k₁) (by omega) (by omega)
      rw [ht₂, ← hf_eq, htau_fun, ← hback] at hmin₂'
      exact absurd (ha₁_lt.trans_le hmin₂') (lt_irrefl _)
    · exact iterate_inj_tauStep k₁ hm₁_mem hm₂_mem heq_iter
    · have hshift : (tauStep π₁ f)^[k₂] ((tauStep π₁ f)^[k₁ - k₂] a₁) = (tauStep π₁ f)^[k₂] a₂ := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le]; exact heq_iter
      have hback := iterate_inj_tauStep k₂ (fun j hj ↦ by
        rw [← Function.iterate_add_apply]; exact hm₁_mem (j + (k₁ - k₂)) (by omega)) hm₂_mem hshift
      have hmin₁' := hmin₁ (k₁ - k₂) (by omega) (by omega)
      rw [ht₁, hback] at hmin₁'
      exact absurd (ha₂_lt.trans_le hmin₁') (lt_irrefl _)
  rw [← ha₁_eq, ← ha₂_eq, ha₁_a₂]

private lemma chi1_left_neighbor_eq {π₁ π₂ : Perm (Fin n)} (hchi : (chi1 π₁) = (chi1 π₂))
    (hset : (descRunSet π₁) = (descRunSet π₂)) (htops : (chi1Tops π₁) = (chi1Tops π₂))
    (hchain : ∀ k : ℕ, k ≤ (chi1Tops π₁).length → (chi1ChainAux π₁) k = (chi1ChainAux π₂) k) :
    ∀ t ∈ (runTopSet π₁),
      let L₁ := (remainingDescRuns π₁) t.val; let L₂ := (remainingDescRuns π₂) t.val
      let r := (descRunOf π₁) t
      (L₁.idxOf r = 0 ∧ L₂.idxOf r = 0) ∨
        0 < L₁.idxOf r ∧ 0 < L₂.idxOf r ∧
          ∃ (hl₁ : L₁.idxOf r < L₁.length) (hl₂ : L₂.idxOf r < L₂.length),
            (L₁[L₁.idxOf r - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hl₁)).getLast
              (ne_nil_of_mem_remainingDescRuns (List.getElem_mem _)) =
            (L₂[L₂.idxOf r - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hl₂)).getLast
              (ne_nil_of_mem_remainingDescRuns (List.getElem_mem _)) := by
  have hrun := descRunOf_eq_of_descRunSet_eq hset
  intro t ht_top
  have ht_top₂ : t ∈ (runTopSet π₂) := runTopSet_eq_of_descRunSet_eq hset ▸ ht_top
  obtain ⟨j, hj₁, htj⟩ := List.mem_iff_getElem.mp ((mem_chi1Tops_iff π₁ t).mpr ht_top)
  let r₁ : Fin (chi1Tops π₁).length := ⟨j, hj₁⟩
  let r₂ : Fin (chi1Tops π₂).length := ⟨j, htops ▸ hj₁⟩
  have ht₁ : (chi1Tops π₁)[r₁] = t := htj
  have ht₂ : (chi1Tops π₂)[r₂] = t := by simpa [r₂, htops] using htj
  have hf_eq : (chi1Chain π₁) r₁.castSucc = (chi1Chain π₂) r₂.castSucc := hchain j hj₁.le
  have hrun_t : (descRunOf π₂) t = (descRunOf π₁) t := (hrun t).symm
  by_cases h0₁ : (remainingDescRuns π₁ t.val).idxOf (descRunOf π₁ t) = 0 <;>
    by_cases h0₂ : (remainingDescRuns π₂ t.val).idxOf (descRunOf π₁ t) = 0
  · exact Or.inl ⟨h0₁, h0₂⟩
  · exact (chi1_self_vs_merge_false hchi ht_top₂ ht₁ ht₂ hf_eq h0₁ (hrun_t ▸ h0₂)).elim
  · exact (chi1_self_vs_merge_false hchi.symm ht_top ht₂ ht₁ hf_eq.symm
      (hrun_t ▸ h0₂) h0₁).elim
  · have hpos₁ : 0 < (remainingDescRuns π₁ t.val).idxOf (descRunOf π₁ t) :=
      Nat.pos_of_ne_zero h0₁
    have hpos₂ : 0 < (remainingDescRuns π₂ t.val).idxOf (descRunOf π₁ t) :=
      Nat.pos_of_ne_zero h0₂
    have hl₁ := idxOf_descRunOf_lt_length_remainingDescRuns ht_top
    have hl₂ : (remainingDescRuns π₂ t.val).idxOf (descRunOf π₁ t) <
        (remainingDescRuns π₂ t.val).length := by
      rw [← hrun_t]; exact idxOf_descRunOf_lt_length_remainingDescRuns ht_top₂
    refine Or.inr ⟨hpos₁, hpos₂, hl₁, hl₂, ?_⟩
    simpa only [hrun_t] using
      chi1_merge_vs_merge_eq hchi hset ht_top ht_top₂ ht₁ ht₂ hf_eq hpos₁ (hrun_t ▸ hpos₂)

/-- The first-variant map `chi1 : Perm (Fin n) → Perm (Fin n)` is injective. -/
theorem chi1_injective : Function.Injective (chi1 (n := n)) := by
  intro π₁ π₂ hchi
  have hRT : (runTopSet π₁) = (runTopSet π₂) := by
    rw [← weakDeficiencySet_chi1 π₁, ← weakDeficiencySet_chi1 π₂, hchi]
  have hchiE : (chiE π₁) = (chiE π₂) := by
    refine PartialPerm.ext (funext fun i ↦ ?_)
    by_cases hi : i ∈ (runTopSet π₁)
    · have hi₁ : i ∉ (chiE π₁).dom := by rw [chiE_dom, Finset.mem_compl, not_not]; exact hi
      have hi₂ : i ∉ (chiE π₂).dom := by
        rw [chiE_dom, Finset.mem_compl, not_not]; exact hRT ▸ hi
      rw [PartialPerm.notMem_dom_iff.mp hi₁, PartialPerm.notMem_dom_iff.mp hi₂]
    · have hi₂ : i ∉ (runTopSet π₂) := hRT ▸ hi
      rw [(chi1_agrees_chiE π₁).1 i hi, (chi1_agrees_chiE π₂).1 i hi₂, hchi]
  have hset : (descRunSet π₁) = (descRunSet π₂) := (chiE_eq_iff_descRunSet_eq π₁ π₂).mp hchiE
  have htops : (chi1Tops π₁) = (chi1Tops π₂) := by simp only [chi1Tops_def, hRT]
  have hchain := chi1ChainAux_eq_of_chi1_eq hchi hchiE htops
  exact descRuns_eq_of_same_left_neighbor hset (chi1_left_neighbor_eq hchi hset htops hchain)

/-- The first-variant map `chi1 : Perm (Fin n) → Perm (Fin n)` is bijective. -/
theorem chi1_bijective : Function.Bijective (chi1 (n := n)) :=
  Finite.injective_iff_bijective.mp chi1_injective

end Injectivity

/-! ### 5. Non-vacuity and running-example witnesses -/

section Witnesses

/-- Concrete `Fin 9` witness matching the Coopman–Rubey running example `52 96 8731 4`
(0-indexed `[4, 1, 8, 5, 7, 6, 2, 0, 3]`), verifying `(chi1 π) = [2, 6, 4, 1, 0, 7, 8, 3, 5]` and
all main statistic equalities. -/
theorem chi1_witness_fin9 :
    let w : List (Fin 9) := [4, 1, 8, 5, 7, 6, 2, 0, 3]
    have hw : w.Perm (List.finRange 9) := by decide
    let π := Equiv.Perm.ofWord w hw
    let σw : List (Fin 9) := [2, 6, 4, 1, 0, 7, 8, 3, 5]
    have hσw : σw.Perm (List.finRange 9) := by decide
    let σ := Equiv.Perm.ofWord σw hσw
    (chi1 π) = σ ∧
      (cycleMaxima (chi1 π)) = (leftToRightMaxValues π) ∧
      (weakDeficiencySet (chi1 π)) = (runTopSet π) ∧
      (weakDeficiencyValues (chi1 π)) = (runBottomSet π) ∧
      (invisibleInversionBottoms (chi1 π)) = (descentViewBottoms π) ∧
      (globalAscents (chi1 π)) = (globalAscents π) := by
  decide

/-- Non-vacuity witness on `Fin 4` with nontrivial global ascent `1`, verifying `chi1` and its
preserved statistics. -/
theorem chi1_witness_fin4_globalAscent :
    let π := Equiv.Perm.ofWord ([1, 0, 3, 2] : List (Fin 4)) (by decide)
    (chi1 π) = π ∧
      (1 : Fin 4) ∈ (globalAscents (chi1 π)) ∧
      (globalAscents (chi1 π)) = (globalAscents π) ∧
      (cycleMaxima (chi1 π)) = (leftToRightMaxValues π) ∧
      (invisibleInversionBottoms (chi1 π)) = (descentViewBottoms π) := by
  decide

/-- Concrete `Fin 4` witness exhibiting a nontrivial path-merge step (`idx > 0`) on
`[3, 1, 2, 0] ↦ [2, 3, 1, 0]`. -/
theorem chi1_witness_fin4_merge :
    let π := Equiv.Perm.ofWord ([3, 1, 2, 0] : List (Fin 4)) (by decide)
    let σ := Equiv.Perm.ofWord ([2, 3, 1, 0] : List (Fin 4)) (by decide)
    (chi1 π) = σ ∧
      (cycleMaxima (chi1 π)) = (leftToRightMaxValues π) ∧
      (invisibleInversionBottoms (chi1 π)) = (descentViewBottoms π) := by
  decide

end Witnesses

end Papers.arxiv_2111_02973
