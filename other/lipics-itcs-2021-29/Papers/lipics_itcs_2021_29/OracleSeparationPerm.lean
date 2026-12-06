module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikito Nanashima, "On Basing
   Auxiliary-Input Cryptography on NP-Hardness via Nonadaptive Black-Box Reductions",
   lipics-itcs-2021-29, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.29. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2021_29.OracleSeparationDef

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-Permutation Lower Bound for Theorem 12 (Half 1)

This module proves the 2-case `Equiv.swap` injection bound (`card_det_invert_perm_le`) and the
resulting Half 1 stage-selection theorem (`exists_perm_hard_for_adv`): given any base oracle slice
`F_base` disjoint from length `3 * m`, any auxiliary input `z : BitString m`, and any
query-bounded adversary `cand`, there exists a permutation `π : Equiv.Perm (BitString m)` such that
`cand` fails to invert `(relAIOWF F').eval (List.ofFn z)` with probability `< 1 / 2` against every
oracle extension `F'` agreeing with `F_base ∪ stageSlice m z π` up to length
`max (3 * m) (cand.clock (3 * m + 1))`.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Finset Cslib Cslib.Complexity Cslib.BitString Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM
open scoped ENNReal

private theorem uniformList_eq_map_ofFn (k : ℕ) :
    BitString.uniformList k = (PMF.uniformOfFintype (BitString k)).map List.ofFn := rfl

/-! ### Prefix-query congruence -/

/-- If two answer functions agree on the first `t` queries made by `program` under `answer`,
then the first `t + 1` queries made by `program` under both answer functions are identical. -/
theorem queriesWith_take_succ_congr {ι α : Type} {spec : OracleSpec.{0, 0} ι}
    (answer answer' : (q : ι) → spec q) (program : OracleComp spec α) :
    ∀ t : ℕ, (∀ i (hi : i < min t (OracleComp.queriesWith answer program).length),
        answer' ((OracleComp.queriesWith answer program)[i]'(lt_of_lt_of_le hi
          (Nat.min_le_right _ _))) =
        answer ((OracleComp.queriesWith answer program)[i]'(lt_of_lt_of_le hi
          (Nat.min_le_right _ _)))) →
      (OracleComp.queriesWith answer' program).take (t + 1) =
        (OracleComp.queriesWith answer program).take (t + 1) := by
  induction program using PFunctor.FreeM.induction with
  | pure a =>
    intro t _
    simp
  | lift_bind q cont ih =>
    intro t h
    cases t with
    | zero =>
      change (q :: _).take 1 = (q :: _).take 1
      simp
    | succ t =>
      have h0 : answer' q = answer q := by
        have hpos : 0 < min (t + 1)
            (OracleComp.queriesWith answer ((PFunctor.FreeM.lift q).bind cont)).length := by
          change 0 < min (t + 1) (OracleComp.queriesWith answer (cont (answer q))).length.succ
          omega
        exact h 0 hpos
      change (q :: OracleComp.queriesWith answer' (cont (answer' q))).take (t + 2) =
        (q :: OracleComp.queriesWith answer (cont (answer q))).take (t + 2)
      rw [h0, List.take_succ_cons, List.take_succ_cons]
      congr 1
      refine ih (answer q) t fun i hi => ?_
      have hi' : i + 1 < min (t + 1)
          (OracleComp.queriesWith answer ((PFunctor.FreeM.lift q).bind cont)).length := by
        change i + 1 < min (t + 1) (OracleComp.queriesWith answer (cont (answer q))).length.succ
        omega
      exact h (i + 1) hi'

/-! ### Query-coordinate extraction and swap invariance -/

/-- Extract the queried `x`-coordinate of length `m` from a word `true :: permEntry z x i`,
or `none` if the query is not of that form for `z`. -/
private def extractX (m : ℕ) (z : BitString m) (q : Unit × List Bool) : Option (BitString m) :=
  match q.2 with
  | true :: w =>
    if hlen : w.length = 3 * m then
      if w.take m = List.ofFn z then
        some (fun j : Fin m => w[m + j.val]'(by omega))
      else none
    else none
  | _ => none

private theorem extractX_permQuery {m : ℕ} (z x : BitString m) (i : Fin m) :
    extractX m z ((), permQuery (List.ofFn z) (List.ofFn x) i.val) = some x := by
  have hlen : (permEntry (List.ofFn z) (List.ofFn x) i.val).length = 3 * m := by
    simpa [List.length_ofFn] using
      length_permEntry (z := List.ofFn z) (x := List.ofFn x) (i := i.val)
        (by simp) (by simp [i.isLt.le])
  have htake : (permEntry (List.ofFn z) (List.ofFn x) i.val).take m = List.ofFn z := by
    simpa [List.length_ofFn] using
      permEntry_take_z (z := List.ofFn z) (x := List.ofFn x) (i := i.val)
  simp only [permQuery_eq, extractX, hlen, ↓reduceDIte, htake, ↓reduceIte, Option.some.injEq]
  ext j
  have hg : (permEntry (List.ofFn z) (List.ofFn x) i.val)[m + j.val]? = some (x j) := by
    simp only [permEntry_eq, List.append_assoc]
    rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp [j.isLt])]
    simp [j.isLt]
  exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hg)

private theorem extractX_ne_implies_not_permEntry {m : ℕ} {z x : BitString m} {w : List Bool}
    (hne : extractX m z ((), true :: w) ≠ some x) (i : Fin m) :
    w ≠ permEntry (List.ofFn z) (List.ofFn x) i.val := by
  intro hw
  apply hne
  rw [hw]
  exact extractX_permQuery z x i

private theorem languageOracle_swap_eq_of_extractX_ne {m : ℕ} {F_base : Set (List Bool)}
    {z u v : BitString m} {π : Equiv.Perm (BitString m)} {q : Unit × List Bool}
    (hu : extractX m z q ≠ some u) (hv : extractX m z q ≠ some v) :
    languageOracle (oracleOf (F_base ∪ stageSlice m z (π * Equiv.swap u v))) q =
      languageOracle (oracleOf (F_base ∪ stageSlice m z π)) q := by
  classical
  simp only [languageOracle]
  congr 1
  rw [decide_eq_decide]
  rcases q with ⟨⟨⟩, w⟩
  cases w with
  | nil => simp
  | cons b w =>
    cases b
    · simp
    · simp only [true_cons_mem_oracleOf, Set.mem_union]
      exact or_congr_right (mem_stageSlice_iff_of_swap
        (extractX_ne_implies_not_permEntry hu) (extractX_ne_implies_not_permEntry hv))

/-! ### 2-case `Equiv.swap` injection bound -/

/-- **2-case `Equiv.swap` injection bound**: for a fixed `y : BitString m` and deterministic
program `prog` making at most `Q < 2 ^ m` oracle queries, the fraction of permutations
`π : Equiv.Perm (BitString m)` for which `prog` outputs `π⁻¹(y)` against
`oracleOf (F_base ∪ stageSlice m z π)` is at most `(Q + 1) / (2 ^ m - Q)`. -/
theorem card_det_invert_perm_le {m Q : ℕ} (F_base : Set (List Bool)) (z y : BitString m)
    (prog : WordQueryComp Unit (List Bool))
    (hQ : ∀ O : Set (List Bool), (OracleComp.queriesWith (languageOracle O) prog).length ≤ Q)
    (hQlt : Q < 2 ^ m) :
    let _ := Classical.decPred fun π : Equiv.Perm (BitString m) =>
      (OracleComp.interpret (m := Id)
        (languageOracle (oracleOf (F_base ∪ stageSlice m z π))) prog : List Bool) =
        List.ofFn (π.symm y)
    ((Finset.univ.filter fun π : Equiv.Perm (BitString m) =>
        (OracleComp.interpret (m := Id)
          (languageOracle (oracleOf (F_base ∪ stageSlice m z π))) prog : List Bool) =
          List.ofFn (π.symm y)).card : ℝ) ≤
      ((Q + 1 : ℝ) / ((2 ^ m - Q : ℕ) : ℝ)) *
        (Fintype.card (Equiv.Perm (BitString m)) : ℝ) := by
  classical
  let O_of (π : Equiv.Perm (BitString m)) : Set (List Bool) :=
    oracleOf (F_base ∪ stageSlice m z π)
  let qs (π : Equiv.Perm (BitString m)) : List (Unit × List Bool) :=
    OracleComp.queriesWith (languageOracle (O_of π)) prog
  let out (π : Equiv.Perm (BitString m)) : List Bool :=
    OracleComp.interpret (m := Id) (languageOracle (O_of π)) prog
  let hit (π : Equiv.Perm (BitString m)) : Prop :=
    ∃ i : Fin (qs π).length, extractX m z ((qs π)[i.val]'i.isLt) = some (π.symm y)
  let S_all : Finset (Equiv.Perm (BitString m)) :=
    Finset.univ.filter fun π => out π = List.ofFn (π.symm y)
  let S1 : Finset (Equiv.Perm (BitString m)) := Finset.univ.filter fun π => hit π
  let S2 : Finset (Equiv.Perm (BitString m)) :=
    Finset.univ.filter fun π => out π = List.ofFn (π.symm y) ∧ ¬ hit π
  have hsub : S_all ⊆ S1 ∪ S2 := by
    intro π hπ
    simp only [S_all, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hπ ⊢
    by_cases hh : hit π
    · exact Or.inl hh
    · exact Or.inr ⟨hπ, hh⟩
  have hN : Fintype.card (BitString m) = 2 ^ m := by
    simp [Fintype.card_pi, Fintype.card_bool]
  -- Case 1: `|S1| * (2^m - Q) ≤ Q * |Perm|`
  have hcard1 : S1.card * (2 ^ m - Q) ≤ Q * Fintype.card (Equiv.Perm (BitString m)) := by
    by_cases hQ0 : Q = 0
    · have hS1empty : S1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro π hπ
        obtain ⟨i, -⟩ := (Finset.mem_filter.mp hπ).2
        have hlen : (qs π).length ≤ 0 := hQ0 ▸ hQ (O_of π)
        exact absurd i.isLt (by omega)
      simp [hS1empty, hQ0]
    have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ0
    let firstIdx (π : Equiv.Perm (BitString m)) (hπ : hit π) : ℕ :=
      Nat.find (show ∃ i : ℕ, ∃ hi : i < (qs π).length,
        extractX m z ((qs π)[i]'hi) = some (π.symm y) from
        let ⟨i, hi⟩ := hπ; ⟨i.val, i.isLt, hi⟩)
    let avail1 (π : Equiv.Perm (BitString m)) : Finset (BitString m) :=
      if hπ : hit π then
        Finset.univ.filter fun u => ∀ i : ℕ, (hi : i < firstIdx π hπ) →
          extractX m z ((qs π)[i]'(lt_trans hi (Nat.find_spec
            (show ∃ i : ℕ, ∃ hi : i < (qs π).length,
              extractX m z ((qs π)[i]'hi) = some (π.symm y) from
              let ⟨i, hi⟩ := hπ; ⟨i.val, i.isLt, hi⟩)).1)) ≠ some u
      else ∅
    have havail1_ge : ∀ π ∈ S1, 2 ^ m - Q ≤ (avail1 π).card := by
      intro π hπ
      have hh : hit π := (Finset.mem_filter.mp hπ).2
      simp only [avail1, hh, ↓reduceDIte]
      set t := firstIdx π hh
      have htLt : t < (qs π).length := (Nat.find_spec (show ∃ i : ℕ, ∃ hi : i < (qs π).length,
        extractX m z ((qs π)[i]'hi) = some (π.symm y) from
        let ⟨i, hi⟩ := hh; ⟨i.val, i.isLt, hi⟩)).1
      have htLeQ : t ≤ Q := (lt_of_lt_of_le htLt (hQ (O_of π))).le
      let bad : Finset (BitString m) :=
        (Finset.univ : Finset (Fin t)).biUnion fun i =>
          (extractX m z ((qs π)[i.val]'(lt_trans i.isLt htLt))).toFinset
      have hbadCard : bad.card ≤ t := by
        calc bad.card ≤ ∑ i : Fin t,
              ((extractX m z ((qs π)[i.val]'(lt_trans i.isLt htLt))).toFinset).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin t, 1 := Finset.sum_le_sum fun i _ => by
              cases extractX m z ((qs π)[i.val]'(lt_trans i.isLt htLt)) <;> simp
          _ = t := by simp
      have hcompl : (Finset.univ \ bad) ⊆ Finset.univ.filter (fun u => ∀ i : ℕ, (hi : i < t) →
          extractX m z ((qs π)[i]'(lt_trans hi htLt)) ≠ some u) := by
        intro u hu
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, bad,
          Option.mem_toFinset, not_exists] at hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi heq
        exact hu ⟨i, hi⟩ heq
      have hle := Finset.card_le_card hcompl
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hN] at hle
      exact (by omega : 2 ^ m - Q ≤ 2 ^ m - bad.card).trans hle
    let dom1 : Finset (Σ _ : Equiv.Perm (BitString m), BitString m) := S1.sigma avail1
    have hdom1_card : S1.card * (2 ^ m - Q) ≤ dom1.card := by
      rw [Finset.card_sigma]
      calc S1.card * (2 ^ m - Q) = ∑ _π ∈ S1, (2 ^ m - Q) := by simp
        _ ≤ ∑ π ∈ S1, (avail1 π).card := Finset.sum_le_sum havail1_ge
    let f1 : (Σ _ : Equiv.Perm (BitString m), BitString m) → Equiv.Perm (BitString m) × Fin Q :=
      fun p =>
        if hπ : hit p.1 then
          let t := firstIdx p.1 hπ
          have htQ : t < Q := lt_of_lt_of_le (Nat.find_spec
            (show ∃ i : ℕ, ∃ hi : i < (qs p.1).length,
              extractX m z ((qs p.1)[i]'hi) = some (p.1.symm y) from
              let ⟨i, hi⟩ := hπ; ⟨i.val, i.isLt, hi⟩)).1 (hQ (O_of p.1))
          (p.1 * Equiv.swap (p.1.symm y) p.2, ⟨t, htQ⟩)
        else (p.1, ⟨0, hQpos⟩)
    have hf1_inj : Set.InjOn f1 dom1 := by
      rintro ⟨π₁, u₁⟩ hp₁ ⟨π₂, u₂⟩ hp₂ heq
      simp only [dom1, Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
      rcases hp₁ with ⟨hπ₁S, hu₁⟩
      rcases hp₂ with ⟨hπ₂S, hu₂⟩
      have hh₁ : hit π₁ := (Finset.mem_filter.mp hπ₁S).2
      have hh₂ : hit π₂ := (Finset.mem_filter.mp hπ₂S).2
      simp only [f1, hh₁, hh₂, ↓reduceDIte] at heq
      obtain ⟨hpermEq, htEq⟩ := Prod.mk.inj heq
      rw [Fin.mk.injEq] at htEq
      set π' := π₁ * Equiv.swap (π₁.symm y) u₁
      have huEq : u₁ = u₂ := by
        have h1 : π' u₁ = y := by simp [π']
        have h2 : π' u₂ = y := by rw [hpermEq]; simp
        exact π'.injective (h1.trans h2.symm)
      have hspec₁ := Nat.find_spec (show ∃ i : ℕ, ∃ hi : i < (qs π₁).length,
        extractX m z ((qs π₁)[i]'hi) = some (π₁.symm y) from
        let ⟨i, hi⟩ := hh₁; ⟨i.val, i.isLt, hi⟩)
      have hspec₂ := Nat.find_spec (show ∃ i : ℕ, ∃ hi : i < (qs π₂).length,
        extractX m z ((qs π₂)[i]'hi) = some (π₂.symm y) from
        let ⟨i, hi⟩ := hh₂; ⟨i.val, i.isLt, hi⟩)
      have hmin₁ : ∀ i < firstIdx π₁ hh₁, ∀ hi : i < (qs π₁).length,
          extractX m z ((qs π₁)[i]'hi) ≠ some (π₁.symm y) := fun i hi hlen heq' =>
        Nat.find_min (show ∃ i : ℕ, ∃ hi : i < (qs π₁).length,
          extractX m z ((qs π₁)[i]'hi) = some (π₁.symm y) from
          let ⟨i, hi⟩ := hh₁; ⟨i.val, i.isLt, hi⟩) hi ⟨hlen, heq'⟩
      have hmin₂ : ∀ i < firstIdx π₂ hh₂, ∀ hi : i < (qs π₂).length,
          extractX m z ((qs π₂)[i]'hi) ≠ some (π₂.symm y) := fun i hi hlen heq' =>
        Nat.find_min (show ∃ i : ℕ, ∃ hi : i < (qs π₂).length,
          extractX m z ((qs π₂)[i]'hi) = some (π₂.symm y) from
          let ⟨i, hi⟩ := hh₂; ⟨i.val, i.isLt, hi⟩) hi ⟨hlen, heq'⟩
      simp only [avail1, hh₁, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁
      simp only [avail1, hh₂, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hu₂
      have htake₁ : (qs π').take (firstIdx π₁ hh₁ + 1) = (qs π₁).take (firstIdx π₁ hh₁ + 1) :=
        queriesWith_take_succ_congr (languageOracle (O_of π₁)) (languageOracle (O_of π')) prog
          (firstIdx π₁ hh₁) fun i hi =>
            languageOracle_swap_eq_of_extractX_ne
              (hmin₁ i (lt_of_lt_of_le hi (Nat.min_le_left _ _)) _)
              (hu₁ i (lt_of_lt_of_le hi (Nat.min_le_left _ _)))
      have htake₂ : (qs π').take (firstIdx π₂ hh₂ + 1) = (qs π₂).take (firstIdx π₂ hh₂ + 1) := by
        have hπ'2 : π' = π₂ * Equiv.swap (π₂.symm y) u₂ := hpermEq
        rw [hπ'2]
        exact queriesWith_take_succ_congr (languageOracle (O_of π₂))
          (languageOracle (O_of (π₂ * Equiv.swap (π₂.symm y) u₂))) prog (firstIdx π₂ hh₂)
          fun i hi => languageOracle_swap_eq_of_extractX_ne
            (hmin₂ i (lt_of_lt_of_le hi (Nat.min_le_left _ _)) _)
            (hu₂ i (lt_of_lt_of_le hi (Nat.min_le_left _ _)))
      have hget₁ : ((qs π').take (firstIdx π₁ hh₁ + 1))[firstIdx π₁ hh₁]? =
          some ((qs π₁)[firstIdx π₁ hh₁]'hspec₁.1) := by
        rw [htake₁, List.getElem?_take_of_lt (Nat.lt_succ_self _),
          List.getElem?_eq_getElem hspec₁.1]
      have hget₂ : ((qs π').take (firstIdx π₂ hh₂ + 1))[firstIdx π₂ hh₂]? =
          some ((qs π₂)[firstIdx π₂ hh₂]'hspec₂.1) := by
        rw [htake₂, List.getElem?_take_of_lt (Nat.lt_succ_self _),
          List.getElem?_eq_getElem hspec₂.1]
      have hget₂' : ((qs π').take (firstIdx π₁ hh₁ + 1))[firstIdx π₁ hh₁]? =
          some ((qs π₂)[firstIdx π₂ hh₂]'hspec₂.1) := by
        conv_lhs => rw [htEq]
        exact hget₂
      have hqEq : (qs π₁)[firstIdx π₁ hh₁]'hspec₁.1 = (qs π₂)[firstIdx π₂ hh₂]'hspec₂.1 :=
        Option.some.inj (hget₁.symm.trans hget₂')
      have hvEq : π₁.symm y = π₂.symm y := by
        have h1 := hspec₁.2
        rw [hqEq, hspec₂.2] at h1
        exact Option.some.inj h1.symm
      have hπEq : π₁ = π₂ := by
        have h1 : π₁ * Equiv.swap (π₁.symm y) u₁ = π₂ * Equiv.swap (π₁.symm y) u₁ := by
          calc π₁ * Equiv.swap (π₁.symm y) u₁
              = π₂ * Equiv.swap (π₂.symm y) u₂ := hpermEq
            _ = π₂ * Equiv.swap (π₁.symm y) u₁ := by rw [hvEq, huEq]
        exact mul_right_cancel h1
      rw [hπEq, huEq]
    have hle := Finset.card_le_card_of_injOn f1 (fun _ _ => Finset.mem_univ _) hf1_inj
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hle
    exact hdom1_card.trans (by simpa [Nat.mul_comm] using hle)
  -- Case 2: `|S2| * (2^m - Q) ≤ |Perm|`
  have hcard2 : S2.card * (2 ^ m - Q) ≤ Fintype.card (Equiv.Perm (BitString m)) := by
    let avail2 (π : Equiv.Perm (BitString m)) : Finset (BitString m) :=
      Finset.univ.filter fun u => ∀ i : Fin (qs π).length,
        extractX m z ((qs π)[i.val]'i.isLt) ≠ some u
    have havail2_ge : ∀ π ∈ S2, 2 ^ m - Q ≤ (avail2 π).card := by
      intro π _
      let bad : Finset (BitString m) :=
        (Finset.univ : Finset (Fin (qs π).length)).biUnion fun i =>
          (extractX m z ((qs π)[i.val]'i.isLt)).toFinset
      have hbadCard : bad.card ≤ Q := by
        calc bad.card ≤ ∑ i : Fin (qs π).length,
              ((extractX m z ((qs π)[i.val]'i.isLt)).toFinset).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin (qs π).length, 1 := Finset.sum_le_sum fun i _ => by
              cases extractX m z ((qs π)[i.val]'i.isLt) <;> simp
          _ = (qs π).length := by simp
          _ ≤ Q := hQ (O_of π)
      have hcompl : (Finset.univ \ bad) ⊆ avail2 π := by
        intro u hu
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, bad,
          Option.mem_toFinset, not_exists] at hu
        simp only [avail2, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i heq
        exact hu i heq
      have hle := Finset.card_le_card hcompl
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hN] at hle
      omega
    let dom2 : Finset (Σ _ : Equiv.Perm (BitString m), BitString m) := S2.sigma avail2
    have hdom2_card : S2.card * (2 ^ m - Q) ≤ dom2.card := by
      rw [Finset.card_sigma]
      calc S2.card * (2 ^ m - Q) = ∑ _π ∈ S2, (2 ^ m - Q) := by simp
        _ ≤ ∑ π ∈ S2, (avail2 π).card := Finset.sum_le_sum havail2_ge
    let f2 : (Σ _ : Equiv.Perm (BitString m), BitString m) → Equiv.Perm (BitString m) :=
      fun p => p.1 * Equiv.swap (p.1.symm y) p.2
    have hf2_inj : Set.InjOn f2 dom2 := by
      rintro ⟨π₁, u₁⟩ hp₁ ⟨π₂, u₂⟩ hp₂ heq
      simp only [dom2, Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
      rcases hp₁ with ⟨hπ₁S, hu₁⟩
      rcases hp₂ with ⟨hπ₂S, hu₂⟩
      obtain ⟨hout₁, hnhit₁⟩ := (Finset.mem_filter.mp hπ₁S).2
      obtain ⟨hout₂, hnhit₂⟩ := (Finset.mem_filter.mp hπ₂S).2
      simp only [avail2, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      dsimp only [f2] at heq
      set π' := π₁ * Equiv.swap (π₁.symm y) u₁
      have huEq : u₁ = u₂ := by
        have h1 : π' u₁ = y := by simp [π']
        have h2 : π' u₂ = y := by rw [heq]; simp
        exact π'.injective (h1.trans h2.symm)
      have hagree₁ : ∀ q ∈ qs π₁,
          languageOracle (O_of π') q = languageOracle (O_of π₁) q := by
        intro q hq
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
        exact languageOracle_swap_eq_of_extractX_ne
          (fun h => hnhit₁ ⟨⟨i, hi⟩, h⟩) (hu₁ ⟨i, hi⟩)
      have hagree₂ : ∀ q ∈ qs π₂,
          languageOracle (O_of π') q = languageOracle (O_of π₂) q := by
        intro q hq
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
        have hπ'2 : π' = π₂ * Equiv.swap (π₂.symm y) u₂ := heq
        rw [hπ'2]
        exact languageOracle_swap_eq_of_extractX_ne
          (fun h => hnhit₂ ⟨⟨i, hi⟩, h⟩) (hu₂ ⟨i, hi⟩)
      have houtEq₁ : out π' = List.ofFn (π₁.symm y) :=
        (OracleComp.interpret_id_congr _ _ prog hagree₁).1.trans hout₁
      have houtEq₂ : out π' = List.ofFn (π₂.symm y) :=
        (OracleComp.interpret_id_congr _ _ prog hagree₂).1.trans hout₂
      have hvEq : π₁.symm y = π₂.symm y := by
        have hlist : List.ofFn (π₁.symm y) = List.ofFn (π₂.symm y) := houtEq₁.symm.trans houtEq₂
        ext j
        have := congrArg (fun l => l[j.val]?) hlist
        simpa [j.isLt] using this
      have hπEq : π₁ = π₂ := by
        have h1 : π₁ * Equiv.swap (π₁.symm y) u₁ = π₂ * Equiv.swap (π₁.symm y) u₁ := by
          calc π₁ * Equiv.swap (π₁.symm y) u₁
              = π' := rfl
            _ = π₂ * Equiv.swap (π₂.symm y) u₂ := heq
            _ = π₂ * Equiv.swap (π₁.symm y) u₁ := by rw [hvEq, huEq]
        exact mul_right_cancel h1
      rw [hπEq, huEq]
    have hle := Finset.card_le_card_of_injOn f2 (fun _ _ => Finset.mem_univ _) hf2_inj
    simpa only [Finset.card_univ] using hdom2_card.trans hle
  -- Combine Case 1 and Case 2
  have hcomb : S_all.card * (2 ^ m - Q) ≤ (Q + 1) * Fintype.card (Equiv.Perm (BitString m)) := by
    have hcardSub : S_all.card ≤ S1.card + S2.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le S1 S2)
    calc S_all.card * (2 ^ m - Q) ≤ (S1.card + S2.card) * (2 ^ m - Q) :=
          Nat.mul_le_mul_right _ hcardSub
      _ = S1.card * (2 ^ m - Q) + S2.card * (2 ^ m - Q) := Nat.add_mul _ _ _
      _ ≤ Q * Fintype.card (Equiv.Perm (BitString m)) + Fintype.card (Equiv.Perm (BitString m)) :=
          Nat.add_le_add hcard1 hcard2
      _ = (Q + 1) * Fintype.card (Equiv.Perm (BitString m)) := by ring
  have hdenPos : (0 : ℝ) < ((2 ^ m - Q : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hQlt
  rw [div_mul_eq_mul_div, le_div_iff₀ hdenPos]
  have hcombR : (S_all.card : ℝ) * ((2 ^ m - Q : ℕ) : ℝ) ≤
      (Q + 1 : ℝ) * (Fintype.card (Equiv.Perm (BitString m)) : ℝ) := by
    exact_mod_cast hcomb
  convert hcombR

/-! ### Half 1 stage selection -/

/-- **Half 1 stage selection**: given a base set `F_base` with no words of length `3 * m`, a
secret auxiliary input `z : BitString m`, and an adversary `cand : AdvCandidate` with
`4 * (cand.clock (3 * m + 1) + 1) ≤ 2 ^ m`, there exists a permutation
`π : Equiv.Perm (BitString m)` such that for any extension `F'` agreeing with
`F_base ∪ stageSlice m z π` up to length `max (3 * m) (cand.clock (3 * m + 1))`,
`cand` fails to invert `(relAIOWF F').eval (List.ofFn z)` with probability `< 1 / 2`. -/
theorem exists_perm_hard_for_adv {m : ℕ} (F_base : Set (List Bool))
    (hFbase : ∀ w ∈ F_base, w.length ≠ 3 * m)
    (z : BitString m) (cand : AdvCandidate)
    (hQle : 4 * (cand.clock (3 * m + 1) + 1) ≤ 2 ^ m) :
    ∃ π : Equiv.Perm (BitString m), ∀ F' : Set (List Bool),
      (∀ w : List Bool, w.length ≤ max (3 * m) (cand.clock (3 * m + 1)) →
        (w ∈ F' ↔ w ∈ F_base ∪ stageSlice m z π)) →
      invertSuccessProb ((relAIOWF F').eval (List.ofFn z)) m
        (fun y => (BitString.uniformList (cand.clock (encPair encBits encBits
          (List.ofFn z, y)).length)).map fun coins =>
            OracleComp.interpret (m := Id) (languageOracle (oracleOf F'))
              (cand.detRunCoins coins (encPair encBits encBits (List.ofFn z, y)))) < 1 / 2 := by
  classical
  set Q := cand.clock (3 * m + 1)
  have hQlt : Q < 2 ^ m := by omega
  let O_of (π : Equiv.Perm (BitString m)) : Set (List Bool) :=
    oracleOf (F_base ∪ stageSlice m z π)
  let hitCoin (π : Equiv.Perm (BitString m)) (y : BitString m) (coins : BitString Q) : ℝ :=
    if OracleComp.interpret (m := Id) (languageOracle (O_of π))
        (cand.detRunCoins (List.ofFn coins)
          (encPair encBits encBits (List.ofFn z, List.ofFn y))) =
        List.ofFn (π.symm y) then 1 else 0
  have hsum_le :
      (∑ π : Equiv.Perm (BitString m), ∑ y : BitString m, ∑ coins : BitString Q,
        hitCoin π y coins) ≤
      ((Q + 1 : ℝ) / ((2 ^ m - Q : ℕ) : ℝ)) *
        (Fintype.card (Equiv.Perm (BitString m)) : ℝ) * (2 ^ m : ℝ) * (2 ^ Q : ℝ) := by
    have hswap :
        (∑ π : Equiv.Perm (BitString m), ∑ y : BitString m, ∑ coins : BitString Q,
          hitCoin π y coins) =
        ∑ y : BitString m, ∑ coins : BitString Q, ∑ π : Equiv.Perm (BitString m),
          hitCoin π y coins := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
    rw [hswap]
    have hinner : ∀ (y : BitString m) (coins : BitString Q),
        ∑ π : Equiv.Perm (BitString m), hitCoin π y coins ≤
        ((Q + 1 : ℝ) / ((2 ^ m - Q : ℕ) : ℝ)) *
          (Fintype.card (Equiv.Perm (BitString m)) : ℝ) := by
      intro y coins
      have hcardEq : ∑ π : Equiv.Perm (BitString m), hitCoin π y coins =
          ((Finset.univ.filter fun π : Equiv.Perm (BitString m) =>
            (OracleComp.interpret (m := Id) (languageOracle (O_of π))
              (cand.detRunCoins (List.ofFn coins)
                (encPair encBits encBits (List.ofFn z, List.ofFn y))) : List Bool) =
              List.ofFn (π.symm y)).card : ℝ) := by
        dsimp only [hitCoin]
        rw [Finset.card_filter, Nat.cast_sum]
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [hcardEq]
      refine le_trans (le_of_eq ?_) (card_det_invert_perm_le F_base z y
        (cand.detRunCoins (List.ofFn coins) (encPair encBits encBits (List.ofFn z, List.ofFn y)))
        (fun O => by
          simpa [List.length_ofFn] using
            (cand.queries_bound_detRunCoins (languageOracle O) (List.ofFn coins)
              (encPair encBits encBits (List.ofFn z, List.ofFn y))).1) hQlt)
      exact congrArg (fun k : ℕ => (k : ℝ))
        (congrArg Finset.card (Finset.ext fun π => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, O_of]))
    calc ∑ y : BitString m, ∑ coins : BitString Q, ∑ π : Equiv.Perm (BitString m),
            hitCoin π y coins
        ≤ ∑ _y : BitString m, ∑ _coins : BitString Q,
            ((Q + 1 : ℝ) / ((2 ^ m - Q : ℕ) : ℝ)) *
              (Fintype.card (Equiv.Perm (BitString m)) : ℝ) :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun coins _ => hinner y coins
      _ = ((Q + 1 : ℝ) / ((2 ^ m - Q : ℕ) : ℝ)) *
            (Fintype.card (Equiv.Perm (BitString m)) : ℝ) * (2 ^ m : ℝ) * (2 ^ Q : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
            Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
  have hpermPos : (0 : ℝ) < (Fintype.card (Equiv.Perm (BitString m)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (BitString m))
  have hex : ∃ π : Equiv.Perm (BitString m),
      ∑ y : BitString m, ∑ coins : BitString Q, hitCoin π y coins ≤
        ((Q + 1 : ℝ) / ((2 ^ m - Q : ℕ) : ℝ)) * (2 ^ m : ℝ) * (2 ^ Q : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hgt :
        ((Q + 1 : ℝ) / ((2 ^ m - Q : ℕ) : ℝ)) *
          (Fintype.card (Equiv.Perm (BitString m)) : ℝ) * (2 ^ m : ℝ) * (2 ^ Q : ℝ) <
        ∑ π : Equiv.Perm (BitString m), ∑ y : BitString m, ∑ coins : BitString Q,
          hitCoin π y coins := by
      have h1 := Finset.sum_lt_sum_of_nonempty
        (s := (Finset.univ : Finset (Equiv.Perm (BitString m))))
        Finset.univ_nonempty (fun π _ => hnot π)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
      linarith
    linarith
  obtain ⟨π, hπ⟩ := hex
  refine ⟨π, fun F' hF' => ?_⟩
  have hstage : ∀ w : List Bool, w.length = 3 * m → (w ∈ F' ↔ w ∈ stageSlice m z π) := by
    intro w hw
    rw [hF' w (by omega)]
    simp only [Set.mem_union]
    exact ⟨fun h => h.resolve_left (fun hb => hFbase w hb hw), Or.inr⟩
  have heval : ∀ x : BitString m,
      (relAIOWF F').eval (List.ofFn z) (List.ofFn x) = List.ofFn (π x) :=
    relAIOWF_eval_eq_of_stageSlice hstage
  have hlenPair : ∀ y : BitString m,
      (encPair encBits encBits (List.ofFn z, List.ofFn y)).length = 3 * m + 1 := by
    intro y
    simp only [length_encPair, encBits_apply, List.length_ofFn]
    omega
  have hprobEq :
      invertSuccessProb ((relAIOWF F').eval (List.ofFn z)) m
        (fun y => (BitString.uniformList (cand.clock (encPair encBits encBits
          (List.ofFn z, y)).length)).map fun coins =>
            OracleComp.interpret (m := Id) (languageOracle (oracleOf F'))
              (cand.detRunCoins coins (encPair encBits encBits (List.ofFn z, y)))) =
      (∑ y : BitString m, ∑ coins : BitString Q, hitCoin π y coins) /
        ((2 ^ m : ℝ) * (2 ^ Q : ℝ)) := by
    rw [invertSuccessProb_eq, uniformList_eq_map_ofFn, PMF.bind_map]
    dsimp only [Function.comp_def]
    have hinnerEq : ∀ x : BitString m,
        ((((BitString.uniformList (cand.clock (encPair encBits encBits
            (List.ofFn z, (relAIOWF F').eval (List.ofFn z) (List.ofFn x))).length)).map
            fun coins => OracleComp.interpret (m := Id) (languageOracle (oracleOf F'))
              (cand.detRunCoins coins (encPair encBits encBits
                (List.ofFn z, (relAIOWF F').eval (List.ofFn z) (List.ofFn x))))).map
            (fun x' => decide (x'.length = m ∧
              (relAIOWF F').eval (List.ofFn z) x' =
                (relAIOWF F').eval (List.ofFn z) (List.ofFn x)))) true).toReal =
        (∑ coins : BitString Q, hitCoin π (π x) coins) / (2 ^ Q : ℝ) := by
      intro x
      rw [heval x, hlenPair (π x)]
      change ((((BitString.uniformList Q).map _).map _) true).toReal = _
      rw [uniformList_eq_map_ofFn, PMF.map_comp, PMF.map_comp, PMF.map_apply]
      dsimp only [Function.comp_def]
      rw [tsum_fintype]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp)]
      have hterm : ∀ coins : BitString Q,
          (if true = decide ((OracleComp.interpret (m := Id) (languageOracle (oracleOf F'))
              (cand.detRunCoins (List.ofFn coins)
                (encPair encBits encBits (List.ofFn z, List.ofFn (π x))))).length = m ∧
              (relAIOWF F').eval (List.ofFn z)
                (OracleComp.interpret (m := Id) (languageOracle (oracleOf F'))
                  (cand.detRunCoins (List.ofFn coins)
                    (encPair encBits encBits (List.ofFn z, List.ofFn (π x))))) =
                List.ofFn (π x))
            then ((2 ^ Q : ℕ) : ℝ≥0∞)⁻¹ else 0).toReal =
          hitCoin π (π x) coins / (2 ^ Q : ℝ) := by
        intro coins
        have hagree : ∀ q ∈ OracleComp.queriesWith (languageOracle (O_of π))
            (cand.detRunCoins (List.ofFn coins)
              (encPair encBits encBits (List.ofFn z, List.ofFn (π x)))),
            q.2 ∈ oracleOf F' ↔ q.2 ∈ O_of π := by
          intro q hq
          have hqLen : q.2.length ≤ Q := by
            simpa [List.length_ofFn] using
              (cand.queries_bound_detRunCoins (languageOracle (O_of π)) (List.ofFn coins)
                (encPair encBits encBits (List.ofFn z, List.ofFn (π x)))).2 q hq
          rcases q with ⟨⟨⟩, w⟩
          cases w with
          | nil => simp [O_of]
          | cons b w' =>
            cases b
            · simp [O_of]
            · simp only [true_cons_mem_oracleOf, O_of]
              exact hF' w' (by simp only [List.length_cons] at hqLen; omega)
        have houtSame := (interpret_languageOracle_congr _ hagree).1
        rw [houtSame]
        set res : List Bool := OracleComp.interpret (m := Id) (languageOracle (O_of π))
          (cand.detRunCoins (List.ofFn coins)
            (encPair encBits encBits (List.ofFn z, List.ofFn (π x))))
        have hiff : (res.length = m ∧ (relAIOWF F').eval (List.ofFn z) res = List.ofFn (π x)) ↔
            res = List.ofFn x := by
          constructor
          · rintro ⟨hlen, heq⟩
            let rx : BitString m := fun j => res[j.val]'(by omega)
            have hrx : List.ofFn rx = res :=
              List.ext_getElem (by simp [hlen]) fun i h1 _ => by simp [rx]
            rw [← hrx, heval rx] at heq
            have hπeq : π rx = π x := by
              ext j
              have := congrArg (fun l => l[j.val]?) heq
              simpa [j.isLt] using this
            rw [← hrx, π.injective hπeq]
          · intro hr
            rw [hr]
            exact ⟨by simp, heval x⟩
        dsimp only [hitCoin]
        rw [Equiv.symm_apply_apply]
        by_cases hres : res = List.ofFn x
        · have hdt : decide (res.length = m ∧
              (relAIOWF F').eval (List.ofFn z) res = List.ofFn (π x)) = true :=
            decide_eq_true (hiff.mpr hres)
          have hres' : OracleComp.interpret (m := Id) (languageOracle (O_of π))
              (cand.detRunCoins (List.ofFn coins)
                (encPair encBits encBits (List.ofFn z, List.ofFn (π x)))) = List.ofFn x := hres
          have hpow : (((2 ^ Q : ℕ) : ℝ≥0∞)⁻¹).toReal = (2 ^ Q : ℝ)⁻¹ := by
            rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
            push_cast; rfl
          rw [hdt]
          simp only [↓reduceIte, hres', hpow, one_div]
        · have hdf : decide (res.length = m ∧
              (relAIOWF F').eval (List.ofFn z) res = List.ofFn (π x)) = false :=
            decide_eq_false (fun h => hres (hiff.mp h))
          have hres' : OracleComp.interpret (m := Id) (languageOracle (O_of π))
              (cand.detRunCoins (List.ofFn coins)
                (encPair encBits encBits (List.ofFn z, List.ofFn (π x)))) ≠ List.ofFn x := hres
          rw [hdf]
          simp only [Bool.true_eq_false, ↓reduceIte, hres', ENNReal.toReal_zero, zero_div]
      simp_rw [hterm, ← Finset.sum_div]
    rw [PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))]
    have houter : ∀ x : BitString m,
        (((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ *
          ((((BitString.uniformList (cand.clock (encPair encBits encBits
            (List.ofFn z, (relAIOWF F').eval (List.ofFn z) (List.ofFn x))).length)).map
            fun coins => OracleComp.interpret (m := Id) (languageOracle (oracleOf F'))
              (cand.detRunCoins coins (encPair encBits encBits
                (List.ofFn z, (relAIOWF F').eval (List.ofFn z) (List.ofFn x))))).map
            (fun x' => decide (x'.length = m ∧
              (relAIOWF F').eval (List.ofFn z) x' =
                (relAIOWF F').eval (List.ofFn z) (List.ofFn x)))) true)).toReal =
        (∑ coins : BitString Q, hitCoin π (π x) coins) / ((2 ^ m : ℝ) * (2 ^ Q : ℝ)) := by
      intro x
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, hinnerEq x]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      ring
    simp_rw [houter, ← Finset.sum_div]
    congr 1
    exact Fintype.sum_equiv π _ _ fun x => rfl
  rw [hprobEq]
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) * (2 ^ Q : ℝ) := by positivity
  rw [div_lt_iff₀ hpos]
  have hfrac : ((Q + 1 : ℝ) / ((2 ^ m - Q : ℕ) : ℝ)) < 1 / 2 := by
    have hdenPos : (0 : ℝ) < ((2 ^ m - Q : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hQlt
    rw [div_lt_div_iff₀ hdenPos (by norm_num : (0 : ℝ) < 2)]
    have hcast : ((2 ^ m - Q : ℕ) : ℝ) = (2 ^ m : ℝ) - (Q : ℝ) := by
      rw [Nat.cast_sub hQlt.le]; norm_cast
    rw [hcast]
    have hleR : 4 * ((Q : ℝ) + 1) ≤ (2 ^ m : ℝ) := by exact_mod_cast hQle
    linarith
  calc ∑ y : BitString m, ∑ coins : BitString Q, hitCoin π y coins
      ≤ ((Q + 1 : ℝ) / ((2 ^ m - Q : ℕ) : ℝ)) * (2 ^ m : ℝ) * (2 ^ Q : ℝ) := hπ
    _ < (1 / 2 : ℝ) * ((2 ^ m : ℝ) * (2 ^ Q : ℝ)) := by
        rw [mul_assoc]
        exact mul_lt_mul_of_pos_right hfrac hpos

end Papers.lipics_itcs_2021_29
