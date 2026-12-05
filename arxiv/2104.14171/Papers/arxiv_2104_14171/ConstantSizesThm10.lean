module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bulteau, Michael R. Fellows,
   Christian Komusiewicz, Frances Rosamond, "Parameterized String Equations", arXiv:2104.14171,
   https://arxiv.org/abs/2104.14171. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14171.CliqueHelpers

import CslibFrontier.Computability.Complexity.Problems.Clique
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.Infix

/-!
# Section 5 (Part III): Claim 11 & Theorem 10 — All-But-One Size-2 Equations (`arXiv:2104.14171`)

Formalization of:
* **Claim 11 (`claim:leftrightparts`, `main.tex:651-655`)**: injectivity of
  `leftPart n i ++ rightPart n j` when `i < j < n` and `i', j' < n`.
* **Theorem 10 (`prop:W-hard-all-but-one-size2`, `main.tex:625-674`)**: `StringEquations` with
  `r - 1` size-`2` equations and one size-`c` duplicate-free equation (`IsAllButOneSize2`) is
  `W[1]`-hard for parameter `r + c` (`numEquations + maxEqSize`), and hence also for `k`
  (`numBlocks`).
* **Corollary (`weakBorderBlocks_wHard`)**: since every output of Theorem 10's reduction satisfies
  the weak literal reading `HasWeakOnlyBorderBlocks` of `main.tex:514`, `StringEquations`
  restricted to `HasWeakOnlyBorderBlocks` is `W[1]`-hard for `r + c`, justifying the sharp
  `HasOnlyBorderBlocks` hypothesis in Proposition 8.
-/

public section

namespace Papers.arxiv_2104_14171

open Cslib Cslib.Complexity Turing.MultiTapeTM
open scoped List

/-! ### Claim 11 (`claim:leftrightparts`): `leftPart` and `rightPart` -/

/-- `left(v_i) = x v₀ ⋯ v_{i-1}` with `x = n` and vertices `0, …, n - 1` (`main.tex:650`). -/
@[expose] def leftPart (n i : ℕ) : List ℕ :=
  [n] ++ List.range i

/-- `right(v_i) = v_i ⋯ v_{n-1}` with vertices `0, …, n - 1` (`main.tex:650`). -/
@[expose] def rightPart (n i : ℕ) : List ℕ :=
  (List.range (n - i)).map (· + i)

theorem leftPart_append_rightPart {n i : ℕ} (hi : i < n) :
    leftPart n i ++ rightPart n i = [n] ++ List.range n := by
  unfold leftPart rightPart
  rw [List.append_assoc]
  congr 1
  refine List.ext_getElem (by simp; omega) fun idx h1 _ ↦ ?_
  simp only [List.length_append, List.length_range, List.length_map] at h1
  by_cases hlt : idx < i
  · rw [List.getElem_append_left (by simp [hlt])]; simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_range, List.getElem_map, List.getElem_range]
    omega

/-- **Claim 11 (`claim:leftrightparts`, `arXiv:2104.14171`, §5)**:
If `i < j < n` and `i', j' < n` satisfy `leftPart n i ++ rightPart n j =
leftPart n i' ++ rightPart n j'`, then `i = i'` and `j = j'`. -/
theorem claim_11_leftPart_rightPart_inj {n i j i' j' : ℕ}
    (hij : i < j) (hjn : j < n) (hi'n : i' < n) (hj'n : j' < n)
    (heq : leftPart n i ++ rightPart n j = leftPart n i' ++ rightPart n j') :
    i = i' ∧ j = j' := by
  have hi_not_lhs : i ∉ leftPart n i ++ rightPart n j := by
    simp only [leftPart, rightPart, List.mem_append, List.mem_singleton, List.mem_range,
      List.mem_map]
    rintro ((h | h) | ⟨k, _, h⟩) <;> omega
  have hi_not_rhs : i ∉ leftPart n i' ++ rightPart n j' := heq ▸ hi_not_lhs
  have hi'_le_i : i' ≤ i := by
    by_contra hgt; push Not at hgt
    exact hi_not_rhs (List.mem_append_left _ (List.mem_append_right _ (List.mem_range.2 hgt)))
  have hi_lt_j' : i < j' := by
    by_contra hle; push Not at hle
    exact hi_not_rhs (List.mem_append_right _
      (List.mem_map.2 ⟨i - j', List.mem_range.2 (by omega), by omega⟩))
  have hi_eq_i' : i = i' := by
    by_contra hne
    have hlt : i' < i := by omega
    have hi'_in_lhs : i' ∈ leftPart n i ++ rightPart n j :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_range.2 hlt))
    have hi'_in_rhs : i' ∈ leftPart n i' ++ rightPart n j' := heq ▸ hi'_in_lhs
    simp only [leftPart, rightPart, List.mem_append, List.mem_singleton, List.mem_range,
      List.mem_map] at hi'_in_rhs
    rcases hi'_in_rhs with (h | h) | ⟨k, _, h⟩ <;> omega
  subst hi_eq_i'
  have hright : rightPart n j = rightPart n j' := List.append_cancel_left heq
  have hlen := congrArg List.length hright
  simp only [rightPart, List.length_map, List.length_range] at hlen
  exact ⟨rfl, by omega⟩

/-! ### Theorem 10 (`prop:W-hard-all-but-one-size2`): Construction & Invariants -/

/-- Fixed satisfiable `IsAllButOneSize2` and `HasWeakOnlyBorderBlocks` instance. -/
@[expose] def yesAllButOne : StringEquationsSystem :=
  ⟨[⟨[0, 1], [0, 1]⟩]⟩

/-- Fixed unsatisfiable `IsAllButOneSize2` and `HasWeakOnlyBorderBlocks` instance. -/
@[expose] def noAllButOne : StringEquationsSystem :=
  ⟨[⟨[0, 1], [0, 1]⟩, ⟨[1, 0], [0, 1]⟩]⟩

/-- Left vertex-part block `X_i` ID for Theorem 10. -/
@[expose] def idX10 (i : ℕ) : ℕ := i

/-- Right vertex-part block `X'_i` ID for Theorem 10. -/
@[expose] def idX10' (κ i : ℕ) : ℕ := κ + i

/-- Edge-equation left vertex-part block `XE_{pIdx}` ID for Theorem 10. -/
@[expose] def idXE10 (κ pIdx : ℕ) : ℕ := 2 * κ + 2 * pIdx

/-- Edge-equation right vertex-part block `XE'_{pIdx}` ID for Theorem 10. -/
@[expose] def idXE10' (κ pIdx : ℕ) : ℕ := 2 * κ + 2 * pIdx + 1

/-- Edge-equation joker block `J_q` ID for Theorem 10. -/
@[expose] def idJ10 (κ pLen q : ℕ) : ℕ := 2 * κ + 2 * pLen + q

/-- Edge target string `T_e = y ∏_{(u,v) ∈ E} (left(u) right(v) y)` (`main.tex:663`). -/
@[expose] def mkTe10 (n : ℕ) (es : List (ℕ × ℕ)) : List ℕ :=
  [n + 1] ++ es.flatMap fun e ↦ leftPart n e.1 ++ rightPart n e.2 ++ [n + 1]

/-- Reduction from `Clique` to `IsAllButOneSize2` (and `HasWeakOnlyBorderBlocks`) `StringEquations`
(`arXiv:2104.14171`, Theorem 10 / `prop:W-hard-all-but-one-size2`). -/
@[expose] def cliqueToAllButOneSize2 (x : CliqueInstance) : StringEquationsSystem :=
  let κ := cliqueCappedM x
  let n := x.graph.distinctVertices.length
  let es := cliqueOrderedEdges x.graph
  if decide (x.m ≤ 2) then
    if cliqueSmallDecide x then yesAllButOne else noAllButOne
  else if decide (n < x.m) || decide (es.length = 0) then
    noAllButOne
  else
    let ps := orderedPairs κ
    let pLen := ps.length
    let tv := [n] ++ List.range n
    let te := mkTe10 n es
    let blksE := [idJ10 κ pLen 0] ++ ps.zipIdx.flatMap fun (_, pIdx) ↦
      [idXE10 κ pIdx, idXE10' κ pIdx, idJ10 κ pLen (pIdx + 1)]
    let eqE : StringEquation := ⟨te, blksE⟩
    let eqsV : List StringEquation := (List.range κ).map fun i ↦
      ⟨tv, [idX10 i, idX10' κ i]⟩
    let eqsP : List StringEquation := ps.zipIdx.flatMap fun (p, pIdx) ↦
      [⟨tv, [idXE10 κ pIdx, idX10' κ p.1]⟩, ⟨tv, [idX10 p.2, idXE10' κ pIdx]⟩]
    ⟨eqE :: (eqsV ++ eqsP)⟩

/-- Structural invariants of `cliqueToAllButOneSize2`: `IsAllButOneSize2`,
`HasWeakOnlyBorderBlocks`, and `numEquations + maxEqSize ≤ 5κ² + κ + 4`. -/
theorem cliqueToAllButOneSize2_props (x : CliqueInstance) :
    (cliqueToAllButOneSize2 x).IsAllButOneSize2 ∧
    (cliqueToAllButOneSize2 x).HasWeakOnlyBorderBlocks ∧
    (cliqueToAllButOneSize2 x).numEquations + (cliqueToAllButOneSize2 x).maxEqSize ≤
      5 * x.m * x.m + x.m + 4 := by
  have hyes_wb : yesAllButOne.HasWeakOnlyBorderBlocks := by
    intro b hb hnot
    exfalso
    simp only [yesAllButOne, StringEquationsSystem.mem_blockVars_iff, List.mem_cons,
      List.not_mem_nil, or_false] at hb
    obtain ⟨_, rfl, hm⟩ := hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact hnot ⟨⟨[0, 1], [0, 1]⟩, List.mem_cons_self, Or.inl rfl⟩
    · exact hnot ⟨⟨[0, 1], [0, 1]⟩, List.mem_cons_self, Or.inr rfl⟩
  have hno_wb : noAllButOne.HasWeakOnlyBorderBlocks := by
    intro b hb hnot
    exfalso
    simp only [noAllButOne, StringEquationsSystem.mem_blockVars_iff, List.mem_cons,
      List.not_mem_nil, or_false] at hb
    obtain ⟨_, rfl | rfl, hm⟩ := hb <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
       rcases hm with rfl | rfl
       · exact hnot ⟨⟨[0, 1], [0, 1]⟩, List.mem_cons_self, Or.inl rfl⟩
       · exact hnot ⟨⟨[0, 1], [0, 1]⟩, List.mem_cons_self, Or.inr rfl⟩)
  dsimp only [cliqueToAllButOneSize2]
  split_ifs with h1 h2 h3
  · exact ⟨⟨by simp [yesAllButOne, StringEquationsSystem.isDuplicateFree_iff,
        StringEquation.isDuplicateFree_iff],
      ⟨0, by simp [yesAllButOne], fun i hi hne ↦ by simp [yesAllButOne] at hi; omega⟩⟩,
      hyes_wb, by simp [yesAllButOne, StringEquationsSystem.numEquations_eq,
        StringEquationsSystem.maxEqSize_eq]⟩
  · exact ⟨⟨by simp [noAllButOne, StringEquationsSystem.isDuplicateFree_iff,
        StringEquation.isDuplicateFree_iff],
      ⟨0, by simp [noAllButOne], fun i hi hne ↦ by
        simp [noAllButOne] at hi
        have : i = 1 := by omega
        subst this; rfl⟩⟩,
      hno_wb, by simp [noAllButOne, StringEquationsSystem.numEquations_eq,
        StringEquationsSystem.maxEqSize_eq]⟩
  · exact ⟨⟨by simp [noAllButOne, StringEquationsSystem.isDuplicateFree_iff,
        StringEquation.isDuplicateFree_iff],
      ⟨0, by simp [noAllButOne], fun i hi hne ↦ by
        simp [noAllButOne] at hi
        have : i = 1 := by omega
        subst this; rfl⟩⟩,
      hno_wb, by simp [noAllButOne, StringEquationsSystem.numEquations_eq,
        StringEquationsSystem.maxEqSize_eq]⟩
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h3
    simp only [decide_eq_true_eq] at h1
    have hκ : cliqueCappedM x = x.m := Nat.min_eq_left (by omega)
    set κ := cliqueCappedM x
    set n := x.graph.distinctVertices.length
    set es := cliqueOrderedEdges x.graph
    set ps := orderedPairs κ
    set pLen := ps.length
    set tv := [n] ++ List.range n
    set te := mkTe10 n es
    set blksE := [idJ10 κ pLen 0] ++ ps.zipIdx.flatMap fun (_, pIdx) ↦
      [idXE10 κ pIdx, idXE10' κ pIdx, idJ10 κ pLen (pIdx + 1)]
    set eqE : StringEquation := ⟨te, blksE⟩
    set eqsV : List StringEquation := (List.range κ).map fun i ↦ ⟨tv, [idX10 i, idX10' κ i]⟩
    set eqsP : List StringEquation := ps.zipIdx.flatMap fun (p, pIdx) ↦
      [⟨tv, [idXE10 κ pIdx, idX10' κ p.1]⟩, ⟨tv, [idX10 p.2, idXE10' κ pIdx]⟩]
    have hnd_blksE : blksE.Nodup := by
      unfold blksE
      rw [List.singleton_append, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp only [List.mem_flatMap, not_exists, not_and]
        intro y hy hm
        have hy2 : y.2 < pLen := by
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hy
          simp only [List.length_zipIdx] at hk
          simp only [List.getElem_zipIdx, Nat.zero_add] at hget
          rw [← (Prod.mk.inj hget).2]; exact hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h <;> (simp only [idJ10, idXE10, idXE10'] at h; omega)
      · rw [List.nodup_flatMap]
        have hzip_nodup : ps.zipIdx.Nodup := by
          rw [List.nodup_iff_injective_getElem]
          intro i j hij
          have hs := congrArg Prod.snd hij
          simp only [List.getElem_zipIdx, Nat.zero_add] at hs
          exact Fin.ext hs
        refine ⟨fun y hy ↦ ?_, ?_⟩
        · have hy2 : y.2 < pLen := by
            obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hy
            simp only [List.length_zipIdx] at hk
            simp only [List.getElem_zipIdx, Nat.zero_add] at hget
            rw [← (Prod.mk.inj hget).2]; exact hk
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true, idXE10, idXE10', idJ10]
          omega
        · refine hzip_nodup.imp_of_mem fun {y₁ y₂} hy₁ hy₂ hne a ha₁ ha₂ ↦ ?_
          have hidx_ne : y₁.2 ≠ y₂.2 := by
            intro heq
            obtain ⟨k₁, hk₁, hget₁⟩ := List.getElem_of_mem hy₁
            obtain ⟨k₂, hk₂, hget₂⟩ := List.getElem_of_mem hy₂
            simp only [List.length_zipIdx] at hk₁ hk₂
            simp only [List.getElem_zipIdx, Nat.zero_add] at hget₁ hget₂
            have hk : k₁ = k₂ := by
              have s1 := congrArg Prod.snd hget₁; have s2 := congrArg Prod.snd hget₂
              dsimp only at s1 s2; omega
            subst hk; exact hne (hget₁.symm.trans hget₂)
          have h1lt : y₁.2 < pLen := by
            obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hy₁
            simp only [List.length_zipIdx] at hk
            simp only [List.getElem_zipIdx, Nat.zero_add] at hget
            rw [← (Prod.mk.inj hget).2]; exact hk
          have h2lt : y₂.2 < pLen := by
            obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hy₂
            simp only [List.length_zipIdx] at hk
            simp only [List.getElem_zipIdx, Nat.zero_add] at hget
            rw [← (Prod.mk.inj hget).2]; exact hk
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha₁ ha₂
          rcases ha₁ with rfl | rfl | rfl <;> rcases ha₂ with h | h | h <;>
            (simp only [idXE10, idXE10', idJ10] at h; omega)
    have hdup : (⟨eqE :: (eqsV ++ eqsP)⟩ : StringEquationsSystem).IsDuplicateFree := by
      intro eq heq
      simp only [List.mem_cons, List.mem_append, eqsV, eqsP, List.mem_map, List.mem_range,
        List.mem_flatMap] at heq
      rcases heq with rfl | ⟨i, hi, rfl⟩ | ⟨⟨p, pIdx⟩, hmem, hm⟩
      · exact hnd_blksE
      · simp only [StringEquation.isDuplicateFree_iff, List.nodup_cons, List.mem_singleton,
          List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true, idX10, idX10']
        omega
      · obtain ⟨hp1, hp2, _⟩ := mem_orderedPairs_iff.1 (mem_of_mem_zipIdx hmem)
        dsimp only at hp1 hp2
        simp only [List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;>
          (simp only [StringEquation.isDuplicateFree_iff, List.nodup_cons, List.mem_singleton,
            List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true,
            idX10, idX10', idXE10, idXE10']; omega)
    have hall2 : ∀ eq ∈ eqsV ++ eqsP, eq.blocks.length = 2 := by
      intro eq heq
      simp only [List.mem_append, eqsV, eqsP, List.mem_map, List.mem_range,
        List.mem_flatMap] at heq
      rcases heq with ⟨_, _, rfl⟩ | ⟨_, _, hm⟩
      · rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> rfl
    have hwb : (⟨eqE :: (eqsV ++ eqsP)⟩ : StringEquationsSystem).HasWeakOnlyBorderBlocks := by
      intro b hb hnot
      obtain ⟨eq, heq, hbm⟩ := StringEquationsSystem.mem_blockVars_iff.1 hb
      simp only [List.mem_cons] at heq
      rcases heq with rfl | heq2
      · -- `b ∈ blksE`: if `b` is `idXE10` or `idXE10'`, it is a border block of an `eqsP` equation;
        -- otherwise `b = idJ10 κ pLen q` occurs uniquely in `blksE` and nowhere in `eqsV ++ eqsP`!
        have hnot_in_rest : ∀ q, q ≤ pLen →
            idJ10 κ pLen q ∉ ((eqsV ++ eqsP).flatMap StringEquation.blocks) := by
          intro q hq hm
          simp only [List.mem_flatMap, List.mem_append, eqsV, eqsP, List.mem_map,
            List.mem_range] at hm
          obtain ⟨eq', heq', hbq⟩ := hm
          rcases heq' with ⟨i, hi, rfl⟩ | ⟨⟨p, pIdx⟩, hpm, hm'⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbq
            rcases hbq with h | h <;> (simp only [idJ10, idX10, idX10'] at h; omega)
          · obtain ⟨hp1, hp2, _⟩ := mem_orderedPairs_iff.1 (mem_of_mem_zipIdx hpm)
            dsimp only at hp1 hp2
            have hpIdx : pIdx < pLen := by
              obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hpm
              simp only [List.length_zipIdx] at hk
              simp only [List.getElem_zipIdx, Nat.zero_add] at hget
              rw [← (Prod.mk.inj hget).2]; exact hk
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
            rcases hm' with rfl | rfl <;>
              (simp only [List.mem_cons, List.not_mem_nil, or_false] at hbq;
               rcases hbq with h | h <;>
                 (simp only [idJ10, idX10, idX10', idXE10, idXE10'] at h; omega))
        simp only [eqE, blksE, List.mem_append, List.mem_singleton, List.mem_flatMap] at hbm
        rcases hbm with rfl | ⟨⟨p, pIdx⟩, hpm, hm⟩
        · simp only [StringEquationsSystem.isJoker_iff, StringEquationsSystem.occCount_eq,
            List.flatMap_cons, List.count_append]
          rw [List.count_eq_one_of_mem hnd_blksE (by simp [blksE]),
            List.count_eq_zero.2 (hnot_in_rest 0 (Nat.zero_le _))]
        · have hpIdx : pIdx < pLen := by
            obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hpm
            simp only [List.length_zipIdx] at hk
            simp only [List.getElem_zipIdx, Nat.zero_add] at hget
            rw [← (Prod.mk.inj hget).2]; exact hk
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          · exfalso
            refine hnot ⟨⟨tv, [idXE10 κ pIdx, idX10' κ p.1]⟩,
              List.mem_cons_of_mem _ (List.mem_append_right _
                (List.mem_flatMap.2 ⟨(p, pIdx), hpm, List.mem_cons_self⟩)), Or.inl rfl⟩
          · exfalso
            refine hnot ⟨⟨tv, [idX10 p.2, idXE10' κ pIdx]⟩,
              List.mem_cons_of_mem _ (List.mem_append_right _
                (List.mem_flatMap.2 ⟨(p, pIdx), hpm, List.mem_cons_of_mem _ List.mem_cons_self⟩)),
              Or.inr rfl⟩
          · simp only [StringEquationsSystem.isJoker_iff, StringEquationsSystem.occCount_eq,
              List.flatMap_cons, List.count_append]
            have hmem_E : idJ10 κ pLen (pIdx + 1) ∈ blksE :=
              List.mem_append_right _ (List.mem_flatMap.2 ⟨(p, pIdx), hpm, by simp⟩)
            rw [List.count_eq_one_of_mem hnd_blksE hmem_E,
              List.count_eq_zero.2 (hnot_in_rest (pIdx + 1) hpIdx)]
      · -- `eq ∈ eqsV ++ eqsP` has length 2, so every block in `eq` is a border block!
        exfalso
        have hlen2 := hall2 eq heq2
        rcases hbl : eq.blocks with _ | ⟨b0, _ | ⟨b1, _ | ⟨_, _⟩⟩⟩
        · simp [hbl] at hlen2
        · simp [hbl] at hlen2
        · rw [hbl] at hbm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm
          rcases hbm with rfl | rfl
          · exact hnot ⟨eq, List.mem_cons_of_mem _ heq2, Or.inl (by simp [hbl])⟩
          · exact hnot ⟨eq, List.mem_cons_of_mem _ heq2, Or.inr (by simp [hbl])⟩
        · simp [hbl] at hlen2
    refine ⟨⟨hdup, ⟨0, by simp, fun i hi hne ↦ ?_⟩⟩, hwb, ?_⟩
    · cases i with
      | zero => exact absurd rfl hne
      | succ i' =>
        simp only [List.getElem_cons_succ]
        simp only [List.length_cons] at hi
        exact hall2 _ (List.getElem_mem (by omega))
    · have hlen_blksE : blksE.length = 1 + 3 * pLen := by
        unfold blksE
        simp only [List.length_append, List.length_singleton, List.length_flatMap]
        have hmap : (ps.zipIdx.map fun (_, pIdx) ↦
            ([idXE10 κ pIdx, idXE10' κ pIdx, idJ10 κ pLen (pIdx + 1)]).length) =
            List.replicate pLen 3 := List.ext_getElem (by simp [pLen]) fun _ _ _ ↦ by simp
        rw [hmap, List.sum_replicate, smul_eq_mul]; ring
      have hlen_eqsP : eqsP.length = 2 * pLen := by
        unfold eqsP
        rw [List.length_flatMap]
        have hmap : (ps.zipIdx.map fun (p, pIdx) ↦
            ([StringEquation.mk tv [idXE10 κ pIdx, idX10' κ p.1],
              ⟨tv, [idX10 p.2, idXE10' κ pIdx]⟩]).length) = List.replicate pLen 2 :=
          List.ext_getElem (by simp [pLen]) fun _ _ _ ↦ by simp
        rw [hmap, List.sum_replicate, smul_eq_mul]; ring
      have hr : (⟨eqE :: (eqsV ++ eqsP)⟩ : StringEquationsSystem).numEquations =
          1 + κ + 2 * pLen := by
        simp only [StringEquationsSystem.numEquations_eq, List.length_cons, List.length_append,
          eqsV, List.length_map, List.length_range, hlen_eqsP]
        omega
      have hc : (⟨eqE :: (eqsV ++ eqsP)⟩ : StringEquationsSystem).maxEqSize ≤ 3 * pLen + 2 := by
        have hfold_le : ∀ (l : List ℕ) (init B : ℕ), init ≤ B → (∀ a ∈ l, a ≤ B) →
            l.foldl max init ≤ B := by
          intro l
          induction l with
          | nil => intro init B hi _; exact hi
          | cons a as ih =>
            intro init B hi hl
            exact ih (max init a) B (max_le hi (hl a List.mem_cons_self))
              fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
        refine hfold_le _ 0 (3 * pLen + 2) (Nat.zero_le _) ?_
        intro a ha
        simp only [List.mem_map, List.mem_cons] at ha
        obtain ⟨eq, rfl | heq2, rfl⟩ := ha
        · dsimp only [eqE]; omega
        · rw [hall2 eq heq2]; omega
      have hps_le : pLen ≤ κ * κ := length_orderedPairs_le κ
      have hκ' : κ = x.m := hκ
      rw [← hκ']
      nlinarith

/-! ### Correctness of `cliqueToAllButOneSize2` and Theorem 10 -/

private theorem mkTe10_infix_exact {n : ℕ} {es : List (ℕ × ℕ)} {u : List ℕ}
    (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (hinf : u <:+: mkTe10 n es)
    (hhead : u.head? = some n) (hlast : u.getLast? = some (n - 1))
    (hny : n + 1 ∉ u) :
    ∃ e ∈ es, u = leftPart n e.1 ++ rightPart n e.2 := by
  have haux : ∀ l : List (ℕ × ℕ), (∀ e ∈ l, e.1 < e.2 ∧ e.2 < n) →
      ∀ {u : List ℕ}, u <:+: [n + 1] ++ l.flatMap (fun e ↦ leftPart n e.1 ++ rightPart n e.2 ++ [n +
        1]) →
        u.head? = some n → u.getLast? = some (n - 1) → n + 1 ∉ u →
        ∃ e ∈ l, u = leftPart n e.1 ++ rightPart n e.2 := by
    intro l
    induction l with
    | nil =>
      intro _ u ⟨pre, suf, heq⟩ hh _ hny'
      cases u with
      | nil => simp at hh
      | cons a as =>
        have ha : a ∈ [n + 1] := by
          have hmem : a ∈ pre ++ a :: as ++ suf := by simp
          rw [heq] at hmem; simpa using hmem
        simp only [List.mem_singleton] at ha
        exact absurd (ha ▸ List.mem_cons_self) hny'
    | cons e rest ih =>
      intro hl u ⟨pre, suf, heq⟩ hh hlt hny'
      have he_lt := hl e List.mem_cons_self
      have hu_ne : u ≠ [] := fun h ↦ by simp [h] at hh
      rw [List.flatMap_cons] at heq
      cases pre with
      | nil =>
        cases u with
        | nil => simp at hh
        | cons a as =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          exact absurd (heq.1 ▸ List.mem_cons_self) hny'
      | cons p0 pre' =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        set chunk := leftPart n e.1 ++ rightPart n e.2
        have hchunk_eq : pre' ++ (u ++ suf) = chunk ++
            ([n + 1] ++ rest.flatMap fun f ↦ leftPart n f.1 ++ rightPart n f.2 ++ [n + 1]) := by
          simpa [chunk, List.append_assoc] using heq.2
        by_cases hpre_lt : pre'.length < chunk.length
        · -- `u` starts inside `chunk`; since `n` only occurs at index `0` of `chunk`, `pre' = []`!
          have hpre_nil : pre' = [] := by
            cases pre' with
            | nil => rfl
            | cons p1 pre'' =>
              exfalso
              have hget := congrArg (fun x ↦ x[(p1 :: pre'').length]?) hchunk_eq
              rw [List.getElem?_append_right le_rfl, Nat.sub_self,
                List.getElem?_append_left (List.length_pos_iff_ne_nil.2 hu_ne),
                ← List.head?_eq_getElem?, hh, List.getElem?_append_left hpre_lt,
                List.getElem?_eq_getElem hpre_lt, Option.some.injEq] at hget
              -- `chunk[(p1 :: pre'').length] = n`, impossible since index ≥ 1 in `chunk`!
              have hmem_tail : chunk[(p1 :: pre'').length]'hpre_lt ∈
                  List.range e.1 ++ rightPart n e.2 := by
                have hcs : chunk = n :: (List.range e.1 ++ rightPart n e.2) := by
                  simp [chunk, leftPart]
                have hgt : pre''.length < (List.range e.1 ++ rightPart n e.2).length := by
                  have := congrArg List.length hcs
                  simp only [List.length_cons] at this
                  simp only [List.length_cons] at hpre_lt
                  omega
                have hval : chunk[(p1 :: pre'').length]'hpre_lt =
                    (List.range e.1 ++ rightPart n e.2)[pre''.length]'hgt := by
                  have := congrArg (fun x ↦ x[pre''.length + 1]?) hcs
                  rw [List.getElem?_eq_getElem (by simpa using hpre_lt),
                    List.getElem?_cons_succ, List.getElem?_eq_getElem hgt,
                    Option.some.injEq] at this
                  exact this
                rw [hval]; exact List.getElem_mem _
              rw [← hget] at hmem_tail
              simp only [rightPart, List.mem_append, List.mem_range, List.mem_map] at hmem_tail
              rcases hmem_tail with h | ⟨k, hk, h⟩ <;> omega
          subst hpre_nil
          -- `u` cannot extend past `chunk` (otherwise `n + 1 ∈ u`)
          have hu_le : u.length ≤ chunk.length := by
            by_contra hgt; push Not at hgt
            have hget := congrArg (fun x ↦ x[chunk.length]?) hchunk_eq
            rw [List.nil_append, List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt,
              List.getElem?_append_right le_rfl, Nat.sub_self, List.singleton_append,
              List.getElem?_cons_zero, Option.some.injEq] at hget
            exact hny' (hget ▸ List.getElem_mem hgt)
          -- And `u` ends with `n - 1`, which occurs ONLY at the last index `chunk.length - 1`!
          have hu_eq_len : u.length = chunk.length := by
            by_contra hne
            have hu_pos : 0 < u.length := List.length_pos_iff_ne_nil.2 hu_ne
            have hlt_c : u.length < chunk.length := by omega
            have hlast_idx : u.length - 1 < chunk.length - 1 := by omega
            have hget_u : u[u.length - 1]'(by omega) = n - 1 := by
              rw [List.getLast?_eq_some_getLast hu_ne, List.getLast_eq_getElem hu_ne,
                Option.some.injEq] at hlt
              exact hlt
            have hget := congrArg (fun x ↦ x[u.length - 1]?) hchunk_eq
            rw [List.nil_append, List.getElem?_append_left (by omega),
              List.getElem?_eq_getElem (by omega), hget_u,
              List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
              Option.some.injEq] at hget
            -- Every element of `chunk` at index `< chunk.length - 1` is `≠ n - 1`!
            have hchunk_len : chunk.length = 1 + e.1 + (n - e.2) := by
              simp [chunk, leftPart, rightPart]; omega
            by_cases h1 : u.length - 1 < 1 + e.1
            · have hmem_l : chunk[u.length - 1]'(by omega) ∈ leftPart n e.1 := by
                have hgt_l : u.length - 1 < (leftPart n e.1).length := by simp [leftPart]; omega
                have hval : chunk[u.length - 1]'(by omega) =
                    (leftPart n e.1)[u.length - 1]'hgt_l := List.getElem_append_left hgt_l
                rw [hval]; exact List.getElem_mem _
              rw [← hget] at hmem_l
              simp only [leftPart, List.mem_append, List.mem_singleton, List.mem_range] at hmem_l
              rcases hmem_l with h | h <;> omega
            · have hval : chunk[u.length - 1]'(by omega) = (u.length - 1 - (1 + e.1)) + e.2 := by
                have hlen_l : (leftPart n e.1).length = 1 + e.1 := by simp [leftPart]; omega
                have hlt_lr : u.length - 1 < (leftPart n e.1 ++ rightPart n e.2).length :=
                  show u.length - 1 < chunk.length by omega
                change (leftPart n e.1 ++ rightPart n e.2)[u.length - 1]'hlt_lr = _
                rw [List.getElem_append_right (by omega)]
                simp only [hlen_l, rightPart, List.getElem_map, List.getElem_range]
              omega
          have htake := congrArg (List.take chunk.length) hchunk_eq
          rw [List.nil_append, List.take_left, ← hu_eq_len, List.take_left] at htake
          exact ⟨e, List.mem_cons_self, htake⟩
        · have hd := congrArg (List.drop chunk.length) hchunk_eq
          rw [List.drop_append_of_le_length (by omega), List.drop_left] at hd
          obtain ⟨f, hf, huf⟩ := ih (fun f hf ↦ hl f (List.mem_cons_of_mem _ hf))
            ⟨pre'.drop chunk.length, suf, by simpa [List.append_assoc] using hd⟩ hh hlt hny'
          exact ⟨f, List.mem_cons_of_mem _ hf, huf⟩
  exact haux es hes hinf hhead hlast hny

/-- Exact reduction correctness: `x ∈ Clique ↔ cliqueToAllButOneSize2 x ∈ StringEquations`. -/
theorem cliqueToAllButOneSize2_mem_iff (x : CliqueInstance) :
    x ∈ Clique ↔ cliqueToAllButOneSize2 x ∈ StringEquations := by
  have hyes : yesAllButOne ∈ StringEquations := by
    refine ⟨by simp [yesAllButOne, StringEquationsSystem.wellFormed_iff,
      StringEquation.wellFormed_iff],
      fun b ↦ [b], fun _ _ ↦ by simp, fun eq heq ↦ ?_⟩
    simp only [yesAllButOne, List.mem_cons, List.not_mem_nil, or_false] at heq
    subst heq; rfl
  have hno : noAllButOne ∉ StringEquations := by
    rintro ⟨_, σ, _, hsat⟩
    have h1 := hsat ⟨[0, 1], [0, 1]⟩ List.mem_cons_self
    have h2 := hsat ⟨[1, 0], [0, 1]⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [satisfiesEquation_iff] at h1 h2
    rw [h1] at h2; simp at h2
  dsimp only [cliqueToAllButOneSize2]
  by_cases hm2 : x.m ≤ 2
  · simp only [hm2, decide_true, ↓reduceIte]
    rw [← cliqueSmallDecide_eq_true_iff hm2]
    cases cliqueSmallDecide x
    · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]; exact hno
    · simp only [↓reduceIte, true_iff]; exact hyes
  · simp only [hm2, decide_false, Bool.false_eq_true, ↓reduceIte]
    set n := x.graph.distinctVertices.length
    set es := cliqueOrderedEdges x.graph
    by_cases hbad : n < x.m ∨ es.length = 0
    · have hcond : (decide (n < x.m) || decide (es.length = 0)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad
      simp only [hcond, ↓reduceIte]
      have hx_not : x ∉ Clique := by
        intro hx
        rw [mem_Clique_iff_strict_chain] at hx
        obtain ⟨f, hflt, hfedge⟩ := hx
        rcases hbad with hn_lt | hes0
        · have hcard := Graph.le_card_of_mem_Clique
            (mem_Clique_iff_strict_chain x |>.2 ⟨f, hflt, hfedge⟩)
          rw [← Graph.length_distinctVertices] at hcard; omega
        · have := List.length_pos_of_mem (hfedge 0 1 (by omega) (by omega)).2
          dsimp only [es] at hes0; omega
      exact ⟨fun hx ↦ absurd hx hx_not, fun h ↦ absurd h hno⟩
    · have hcond : (decide (n < x.m) || decide (es.length = 0)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact not_or.1 hbad
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      push Not at hbad
      have hκ : cliqueCappedM x = x.m := Nat.min_eq_left (by omega)
      simp only [hκ]
      set κ := x.m
      set ps := orderedPairs κ
      set pLen := ps.length
      set tv := [n] ++ List.range n
      set te := mkTe10 n es
      set blksE := [idJ10 κ pLen 0] ++ ps.zipIdx.flatMap fun (_, pIdx) ↦
        [idXE10 κ pIdx, idXE10' κ pIdx, idJ10 κ pLen (pIdx + 1)]
      set eqE : StringEquation := ⟨te, blksE⟩
      set eqsV : List StringEquation := (List.range κ).map fun i ↦ ⟨tv, [idX10 i, idX10' κ i]⟩
      set eqsP : List StringEquation := ps.zipIdx.flatMap fun (p, pIdx) ↦
        [⟨tv, [idXE10 κ pIdx, idX10' κ p.1]⟩, ⟨tv, [idX10 p.2, idXE10' κ pIdx]⟩]
      rw [mem_Clique_iff_strict_chain]
      constructor
      · rintro ⟨f, hflt, hfedge⟩
        let fullE : List ((ℕ × ℕ) × List ℕ) := es.map fun e ↦ (e, [n + 1])
        let subPairs : List (ℕ × ℕ) := ps.map fun p ↦ (f p.1, f p.2)
        have hsub_pw : subPairs.Pairwise pairLexLt := by
          rw [List.pairwise_map]
          refine (pairLexLt_orderedPairs κ).imp_of_mem fun {p₁ p₂} hp₁ hp₂ hlt ↦ ?_
          obtain ⟨h1a, h1b, _⟩ := mem_orderedPairs_iff.1 hp₁
          obtain ⟨h2a, h2b, _⟩ := mem_orderedPairs_iff.1 hp₂
          rcases hlt with h1 | ⟨heq1, h2⟩
          · exact Or.inl (hfedge _ _ h1 h2a).1
          · exact Or.inr ⟨congrArg f heq1, (hfedge _ _ h2 h2b).1⟩
        have hsub_es : subPairs <+ es :=
          sublist_of_pairwise_subset (R := pairLexLt) (fun _ _ _ h1 h2 ↦ pairLexLt_trans h1 h2)
            pairLexLt_irrefl hsub_pw (pairLexLt_cliqueOrderedEdges x.graph) fun e he ↦ by
              obtain ⟨⟨i, j⟩, hp, rfl⟩ := List.mem_map.1 he
              obtain ⟨_, hj, hij⟩ := mem_orderedPairs_iff.1 hp
              exact (hfedge i j hij hj).2
        have hsubE_full : (subPairs.map fun e ↦ (e, [n + 1])) <+ fullE :=
          hsub_es.map fun e ↦ (e, [n + 1])
        obtain ⟨gapsE, hgapsE_len, hgapsE_ne, hgapsE_eq⟩ := exists_gaps_of_sublist
          (fun e : ℕ × ℕ ↦ leftPart n e.1 ++ rightPart n e.2) [n + 1] hsubE_full (by simp)
          fun p hp ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; simp
        let σ : ℕ → List ℕ := fun b ↦
          if b < κ then leftPart n (f b)
          else if b < 2 * κ then rightPart n (f (b - κ))
          else if b < 2 * κ + 2 * pLen then
            let d := b - 2 * κ
            let pIdx := d / 2
            if d % 2 = 0 then leftPart n (f (ps.getD pIdx (0, 0)).1)
            else rightPart n (f (ps.getD pIdx (0, 0)).2)
          else gapsE.getD (b - (2 * κ + 2 * pLen)) [n + 1]
        have hσ_X : ∀ i < κ, σ (idX10 i) = leftPart n (f i) := fun i hi ↦ by simp [σ, idX10, hi]
        have hσ_X' : ∀ i < κ, σ (idX10' κ i) = rightPart n (f i) := by
          intro i hi
          simp only [σ, idX10', show ¬(κ + i < κ) by omega, show κ + i < 2 * κ by omega,
            ↓reduceIte, Nat.add_sub_cancel_left]
        have hσ_XE : ∀ pIdx < pLen, σ (idXE10 κ pIdx) = leftPart n (f (ps.getD pIdx (0, 0)).1) := by
          intro pIdx hpIdx
          simp only [σ, idXE10, show ¬(2 * κ + 2 * pIdx < κ) by omega,
            show ¬(2 * κ + 2 * pIdx < 2 * κ) by omega,
            show 2 * κ + 2 * pIdx < 2 * κ + 2 * pLen by omega, ↓reduceIte,
            Nat.add_sub_cancel_left, show (2 * pIdx) / 2 = pIdx by omega,
            show (2 * pIdx) % 2 = 0 by omega]
        have hσ_XE' : ∀ pIdx < pLen,
            σ (idXE10' κ pIdx) = rightPart n (f (ps.getD pIdx (0, 0)).2) := by
          intro pIdx hpIdx
          simp only [σ, idXE10', show ¬(2 * κ + 2 * pIdx + 1 < κ) by omega,
            show ¬(2 * κ + 2 * pIdx + 1 < 2 * κ) by omega,
            show 2 * κ + 2 * pIdx + 1 < 2 * κ + 2 * pLen by omega, ↓reduceIte,
            show 2 * κ + 2 * pIdx + 1 - 2 * κ = 2 * pIdx + 1 by omega,
            show (2 * pIdx + 1) / 2 = pIdx by omega, show (2 * pIdx + 1) % 2 = 1 by omega,
            Nat.one_ne_zero]
        have hσ_J : ∀ q ≤ pLen, σ (idJ10 κ pLen q) = gapsE.getD q [] := by
          intro q hq
          have hq_lt : q < gapsE.length := by
            simp only [subPairs, List.length_map] at hgapsE_len; omega
          simp only [σ, idJ10, show ¬(2 * κ + 2 * pLen + q < κ) by omega,
            show ¬(2 * κ + 2 * pLen + q < 2 * κ) by omega,
            show ¬(2 * κ + 2 * pLen + q < 2 * κ + 2 * pLen) by omega, ↓reduceIte,
            Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hq_lt, Option.getD_some]
        refine ⟨?_, σ, ?_, ?_⟩
        · intro eq heq
          simp only [List.mem_cons, List.mem_append, eqsV, eqsP, List.mem_map, List.mem_range,
            List.mem_flatMap] at heq
          rcases heq with rfl | ⟨_, _, rfl⟩ | ⟨_, _, hm⟩
          · exact ⟨by simp [eqE, te, mkTe10], by simp [eqE, blksE]⟩
          · exact ⟨by simp [tv], by simp⟩
          · simp only [List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl <;> exact ⟨by simp [tv], by simp⟩
        · intro b hb
          obtain ⟨eq, heq, hbm⟩ := StringEquationsSystem.mem_blockVars_iff.1 hb
          simp only [List.mem_cons, List.mem_append, eqsV, eqsP, List.mem_map, List.mem_range,
            List.mem_flatMap] at heq
          have hright_ne : ∀ v < n, rightPart n v ≠ [] := fun v hv ↦
            List.ne_nil_of_length_pos (by simp [rightPart]; omega)
          rcases heq with rfl | ⟨i, hi, rfl⟩ | ⟨⟨p, pIdx⟩, hpm, hm⟩
          · simp only [eqE, blksE, List.mem_append, List.mem_singleton, List.mem_flatMap] at hbm
            rcases hbm with rfl | ⟨⟨p, pIdx⟩, hpm, hm'⟩
            · rw [hσ_J 0 (Nat.zero_le _)]
              have h0lt : 0 < gapsE.length := by omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0lt, Option.getD_some]
              exact hgapsE_ne _ (List.getElem_mem h0lt)
            · have hpIdx : pIdx < pLen := by
                obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hpm
                simp only [List.length_zipIdx] at hk
                simp only [List.getElem_zipIdx, Nat.zero_add] at hget
                rw [← (Prod.mk.inj hget).2]; exact hk
              have hp2 : (ps.getD pIdx (0, 0)).2 < κ := by
                have hm_p : ps[pIdx]'hpIdx ∈ ps := List.getElem_mem hpIdx
                have := (mem_orderedPairs_iff.1 hm_p).2.1
                simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpIdx] using this
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
              rcases hm' with rfl | rfl | rfl
              · rw [hσ_XE pIdx hpIdx]; simp [leftPart]
              · rw [hσ_XE' pIdx hpIdx]; exact hright_ne _ (hflt _ hp2)
              · rw [hσ_J (pIdx + 1) hpIdx]
                have hlt : pIdx + 1 < gapsE.length := by
                  simp only [subPairs, List.length_map] at hgapsE_len; omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
                exact hgapsE_ne _ (List.getElem_mem hlt)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm
            rcases hbm with h | h
            · rw [h, hσ_X i hi]; simp [leftPart]
            · rw [h, hσ_X' i hi]; exact hright_ne _ (hflt i hi)
          · have hpIdx : pIdx < pLen := by
              obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hpm
              simp only [List.length_zipIdx] at hk
              simp only [List.getElem_zipIdx, Nat.zero_add] at hget
              rw [← (Prod.mk.inj hget).2]; exact hk
            obtain ⟨hp1, hp2, _⟩ := mem_orderedPairs_iff.1 (mem_of_mem_zipIdx hpm)
            have hp2' : (ps.getD pIdx (0, 0)).2 < κ := by
              have hm_p : ps[pIdx]'hpIdx ∈ ps := List.getElem_mem hpIdx
              have := (mem_orderedPairs_iff.1 hm_p).2.1
              simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpIdx] using this
            simp only [List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl <;>
              (simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm;
               rcases hbm with h | h)
            · rw [h, hσ_XE pIdx hpIdx]; simp [leftPart]
            · rw [h, hσ_X' p.1 hp1]; exact hright_ne _ (hflt _ hp1)
            · rw [h, hσ_X p.2 hp2]; simp [leftPart]
            · rw [h, hσ_XE' pIdx hpIdx]; exact hright_ne _ (hflt _ hp2')
        · intro eq heq
          simp only [List.mem_cons, List.mem_append, eqsV, eqsP, List.mem_map, List.mem_range,
            List.mem_flatMap] at heq
          rcases heq with rfl | ⟨i, hi, rfl⟩ | ⟨⟨p, pIdx⟩, hpm, hm⟩
          · -- `eqE`
            change evalBlocks σ blksE = te
            unfold blksE
            rw [evalBlocks_append, evalBlocks_cons, evalBlocks_nil, List.append_nil,
              hσ_J 0 (Nat.zero_le _)]
            have hflat : evalBlocks σ (ps.zipIdx.flatMap fun (_, pIdx) ↦
                [idXE10 κ pIdx, idXE10' κ pIdx, idJ10 κ pLen (pIdx + 1)]) =
                (subPairs.map fun e ↦ (e, [n + 1])).zipIdx.flatMap fun (q, idx) ↦
                  (leftPart n q.1.1 ++ rightPart n q.1.2) ++ gapsE.getD (idx + 1) [] := by
              simp only [evalBlocks_eq_flatMap]
              rw [List.flatMap_assoc,
                List.flatMap_def, List.flatMap_def]
              congr 1
              refine List.ext_getElem (by simp [subPairs]) fun idx h1 _ ↦ ?_
              simp only [List.length_map, List.length_zipIdx] at h1
              have hgetP : ps.getD idx (0, 0) = ps[idx]'h1 := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
              simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.flatMap_cons,
                List.flatMap_nil, List.append_nil, hσ_XE idx h1, hσ_XE' idx h1, hσ_J (idx + 1) h1,
                hgetP, subPairs, List.append_assoc]
            rw [hflat, ← hgapsE_eq]
            simp only [te, mkTe10, fullE, List.flatMap_map, List.append_assoc]
          · simp only [satisfiesEquation_iff, evalBlocks_cons, evalBlocks_nil, List.append_nil,
              hσ_X i hi, hσ_X' i hi, tv]
            exact leftPart_append_rightPart (hflt i hi)
          · obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hpm
            simp only [List.length_zipIdx] at hk
            simp only [List.getElem_zipIdx, Nat.zero_add] at hget
            have hk_eq : k = pIdx := (Prod.mk.inj hget).2
            subst hk_eq
            have hp_eq : ps.getD k (0, 0) = p := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, (Prod.mk.inj hget).1]
            obtain ⟨hp1, hp2, _⟩ := mem_orderedPairs_iff.1 (mem_of_mem_zipIdx hpm)
            simp only [List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl
            · simp only [satisfiesEquation_iff, evalBlocks_cons, evalBlocks_nil, List.append_nil,
                hσ_XE k hk, hσ_X' p.1 hp1, hp_eq, tv]
              exact leftPart_append_rightPart (hflt p.1 hp1)
            · simp only [satisfiesEquation_iff, evalBlocks_cons, evalBlocks_nil, List.append_nil,
                hσ_X p.2 hp2, hσ_XE' k hk, hp_eq, tv]
              exact leftPart_append_rightPart (hflt p.2 hp2)
      · -- Backward direction `(⇐)`
        rintro ⟨_, σ, hne, hsat⟩
        have hX_split : ∀ i < κ, ∃ w < n,
            σ (idX10 i) = leftPart n w ∧ σ (idX10' κ i) = rightPart n w := by
          intro i hi
          have heq_mem : ⟨tv, [idX10 i, idX10' κ i]⟩ ∈ eqE :: (eqsV ++ eqsP) :=
            List.mem_cons_of_mem _ (List.mem_append_left _
              (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
          have h1 := hsat _ heq_mem
          simp only [satisfiesEquation_iff, evalBlocks_cons, evalBlocks_nil, List.append_nil] at h1
          have hneL : σ (idX10 i) ≠ [] := hne _
            (StringEquationsSystem.mem_blockVars_iff.2 ⟨_, heq_mem, by simp⟩)
          have hneR : σ (idX10' κ i) ≠ [] := hne _
            (StringEquationsSystem.mem_blockVars_iff.2 ⟨_, heq_mem, by simp⟩)
          have hlen := congrArg List.length h1
          simp only [List.length_append, tv, List.length_singleton, List.length_range] at hlen
          have hLpos : 1 ≤ (σ (idX10 i)).length := List.length_pos_iff_ne_nil.2 hneL
          have hRpos : 1 ≤ (σ (idX10' κ i)).length := List.length_pos_iff_ne_nil.2 hneR
          let w := (σ (idX10 i)).length - 1
          have hw_lt : w < n := by omega
          have hL_eq : σ (idX10 i) = leftPart n w := by
            have ht := congrArg (List.take (σ (idX10 i)).length) h1
            rw [List.take_left] at ht
            rw [ht]
            refine List.ext_getElem (by simp [tv, leftPart]; omega) fun idx hidx _ ↦ ?_
            simp only [List.length_take, tv, List.length_append, List.length_singleton,
              List.length_range] at hidx
            rw [List.getElem_take]
            cases idx with
            | zero => simp [tv, leftPart]
            | succ d => simp [tv, leftPart]
          have hR_eq : σ (idX10' κ i) = rightPart n w := by
            have hd := congrArg (List.drop (σ (idX10 i)).length) h1
            rw [List.drop_left] at hd
            rw [hd]
            refine List.ext_getElem (by simp [tv, rightPart]; omega) fun idx hidx _ ↦ ?_
            simp only [List.length_drop, tv, List.length_append, List.length_singleton,
              List.length_range] at hidx
            rw [List.getElem_drop]
            dsimp only [tv]
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_singleton, List.getElem_range, rightPart, List.getElem_map]
            omega
          exact ⟨w, hw_lt, hL_eq, hR_eq⟩
        classical
        choose! w hw_lt hwL hwR using hX_split
        have hsatE : evalBlocks σ blksE = te := hsat eqE List.mem_cons_self
        refine ⟨w, hw_lt, fun i j hij hj ↦ ?_⟩
        have hp : (i, j) ∈ ps := mem_orderedPairs_iff.2 ⟨hij.trans hj, hj, hij⟩
        obtain ⟨pIdx, hpIdx, hget⟩ := List.getElem_of_mem hp
        have hmem_z : ((i, j), pIdx) ∈ ps.zipIdx := by
          have h' : ps.zipIdx[pIdx]'(by simp [hpIdx]) ∈ ps.zipIdx := List.getElem_mem _
          simpa [hget] using h'
        have hmem_p1 : ⟨tv, [idXE10 κ pIdx, idX10' κ i]⟩ ∈ eqE :: (eqsV ++ eqsP) :=
          List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_flatMap.2 ⟨((i, j), pIdx), hmem_z, List.mem_cons_self⟩))
        have hmem_p2 : ⟨tv, [idX10 j, idXE10' κ pIdx]⟩ ∈ eqE :: (eqsV ++ eqsP) :=
          List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_flatMap.2 ⟨((i, j), pIdx), hmem_z,
              List.mem_cons_of_mem _ List.mem_cons_self⟩))
        have hp1 := hsat _ hmem_p1
        have hp2 := hsat _ hmem_p2
        simp only [satisfiesEquation_iff, evalBlocks_cons, evalBlocks_nil,
          List.append_nil] at hp1 hp2
        have hXE_eq : σ (idXE10 κ pIdx) = leftPart n (w i) := by
          have hv1 : leftPart n (w i) ++ rightPart n (w i) = tv :=
            leftPart_append_rightPart (hw_lt i (hij.trans hj))
          rw [hwR i (hij.trans hj)] at hp1
          exact List.append_cancel_right (hp1.trans hv1.symm)
        have hXE'_eq : σ (idXE10' κ pIdx) = rightPart n (w j) := by
          have hv2 : leftPart n (w j) ++ rightPart n (w j) = tv :=
            leftPart_append_rightPart (hw_lt j hj)
          rw [hwL j hj] at hp2
          exact List.append_cancel_left (hp2.trans hv2.symm)
        -- `[idXE10 κ pIdx, idXE10' κ pIdx] <:+: blksE`, so `leftPart n (w i) ++ rightPart n (w j)
        -- <:+: te`!
        obtain ⟨pre, suf, hsp⟩ := List.append_of_mem hmem_z
        have hinf : leftPart n (w i) ++ rightPart n (w j) <:+: te := by
          have hinf_b : [idXE10 κ pIdx, idXE10' κ pIdx] <:+: blksE :=
            ⟨[idJ10 κ pLen 0] ++ pre.flatMap (fun (_, r) ↦
                [idXE10 κ r, idXE10' κ r, idJ10 κ pLen (r + 1)]),
              [idJ10 κ pLen (pIdx + 1)] ++ suf.flatMap (fun (_, r) ↦
                [idXE10 κ r, idXE10' κ r, idJ10 κ pLen (r + 1)]),
              by simp [blksE, hsp, List.flatMap_append, List.flatMap_cons, List.append_assoc]⟩
          obtain ⟨pb, sb, hbeq⟩ := hinf_b
          refine ⟨evalBlocks σ pb, evalBlocks σ sb, ?_⟩
          rw [← hsatE, ← hbeq, evalBlocks_append, evalBlocks_append]
          simp [evalBlocks_eq_flatMap, hXE_eq, hXE'_eq]
        have hhead : (leftPart n (w i) ++ rightPart n (w j)).head? = some n := by
          simp [leftPart]
        have hlast : (leftPart n (w i) ++ rightPart n (w j)).getLast? = some (n - 1) := by
          have hwj := hw_lt j hj
          have hne_r : rightPart n (w j) ≠ [] :=
            List.ne_nil_of_length_pos (by simp [rightPart]; omega)
          rw [List.getLast?_append_of_ne_nil _ hne_r, List.getLast?_eq_some_getLast hne_r,
            List.getLast_eq_getElem hne_r]
          simp only [rightPart, List.length_map, List.length_range, List.getElem_map,
            List.getElem_range, Option.some.injEq]
          omega
        have hny : n + 1 ∉ leftPart n (w i) ++ rightPart n (w j) := by
          have hwi := hw_lt i (hij.trans hj)
          have hwj := hw_lt j hj
          simp only [leftPart, rightPart, List.mem_append, List.mem_singleton, List.mem_range,
            List.mem_map]
          rintro ((h | h) | ⟨k, hk, h⟩) <;> omega
        obtain ⟨e, he_mem, he_eq⟩ := mkTe10_infix_exact
          (fun e he ↦ ⟨(mem_cliqueOrderedEdges_iff.1 he).2.2.1,
            (mem_cliqueOrderedEdges_iff.1 he).2.1⟩)
          hinf hhead hlast hny
        obtain ⟨he1, he2, he12, _⟩ := mem_cliqueOrderedEdges_iff.1 he_mem
        obtain ⟨he1_eq, he2_eq⟩ := claim_11_leftPart_rightPart_inj he12 he2
          (hw_lt i (hij.trans hj)) (hw_lt j hj) he_eq.symm
        exact ⟨by omega, by rwa [← he1_eq, ← he2_eq]⟩

/-- `cliqueToAllButOneSize2` is computable in polynomial time. -/
theorem computableInPolyTime_cliqueToAllButOneSize2 :
    ComputableInPolyTime cliqueToAllButOneSize2 encCliqueInstance encStringEquations := by
  unfold cliqueToAllButOneSize2
  have hm := computableInPolyTime_clique_m
  have hG := computableInPolyTime_clique_graph
  have hκ := computableInPolyTime_cliqueCappedM
  have hn := (ComputableInPolyTime.length_list encNat).comp
    (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hes := computableInPolyTime_cliqueOrderedEdges.comp hG
  have hsmall : ComputableInPolyTime (fun x : CliqueInstance ↦ decide (x.m ≤ 2))
      encCliqueInstance encBool :=
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 2) hm)).of_enc_eq fun x ↦ by
      congr 1; change decide (x.m ≤ 2) = !decide (2 < x.m)
      by_cases h : 2 < x.m
      · simp [h, show ¬x.m ≤ 2 by omega]
      · simp [h, show x.m ≤ 2 by omega]
  have hbad := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hn) hm)
    (ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.length_list _).comp hes) (ComputableInPolyTime.const 0))
  have hmain : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        let κ := cliqueCappedM x
        let n := x.graph.distinctVertices.length
        let es := cliqueOrderedEdges x.graph
        let ps := orderedPairs κ
        let pLen := ps.length
        let tv := [n] ++ List.range n
        let te := mkTe10 n es
        let blksE := [idJ10 κ pLen 0] ++ ps.zipIdx.flatMap fun (_, pIdx) ↦
          [idXE10 κ pIdx, idXE10' κ pIdx, idJ10 κ pLen (pIdx + 1)]
        let eqE : StringEquation := ⟨te, blksE⟩
        let eqsV : List StringEquation := (List.range κ).map fun i ↦
          ⟨tv, [idX10 i, idX10' κ i]⟩
        let eqsP : List StringEquation := ps.zipIdx.flatMap fun (p, pIdx) ↦
          [⟨tv, [idXE10 κ pIdx, idX10' κ p.1]⟩, ⟨tv, [idX10 p.2, idXE10' κ pIdx]⟩]
        (⟨eqE :: (eqsV ++ eqsP)⟩ : StringEquationsSystem))
      encCliqueInstance encStringEquations := by
    have hps := computableInPolyTime_orderedPairs.comp hκ
    have hpLen := (ComputableInPolyTime.length_list _).comp hps
    have htv : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          [x.graph.distinctVertices.length] ++ List.range x.graph.distinctVertices.length)
        encCliqueInstance (encList encNat) :=
      ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hn)
          (ComputableInPolyTime.const []))
        ((ComputableInPolyTime.mapWithInput (f := fun (_ : CliqueInstance) (u : ℕ) ↦ u)
          (encB := encNat) (ComputableInPolyTime.range.comp hn)
          (ComputableInPolyTime.unary_to_binary.comp (.snd encCliqueInstance encUnary))).of_enc_eq
          fun x ↦ by simp)
    have hte : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          mkTe10 x.graph.distinctVertices.length (cliqueOrderedEdges x.graph))
        encCliqueInstance (encList encNat) := by
      unfold mkTe10
      have hn1 := ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)
      have h0 := ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hn1)
        (ComputableInPolyTime.const [])
      have hflat : ComputableInPolyTime
          (fun x : CliqueInstance ↦
            (cliqueOrderedEdges x.graph).flatMap fun e ↦
              leftPart x.graph.distinctVertices.length e.1 ++
                rightPart x.graph.distinctVertices.length e.2 ++
                [x.graph.distinctVertices.length + 1])
          encCliqueInstance (encList encNat) := by
        refine ComputableInPolyTime.flatMapWithInput hes ?_
        let encE := encPair encUnary encUnary
        let encCE := encPair encCliqueInstance encE
        have hnE := hn.comp (.fst encCliqueInstance encE)
        have he1 := (ComputableInPolyTime.fst encUnary encUnary).comp (.snd encCliqueInstance encE)
        have he2 := (ComputableInPolyTime.snd encUnary encUnary).comp (.snd encCliqueInstance encE)
        have hleft : ComputableInPolyTime
            (fun z : CliqueInstance × (ℕ × ℕ) ↦
              leftPart z.1.graph.distinctVertices.length z.2.1) encCE (encList encNat) := by
          unfold leftPart
          exact ComputableInPolyTime.listAppend'
            (ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hnE)
              (ComputableInPolyTime.const []))
            ((ComputableInPolyTime.mapWithInput
              (f := fun (_ : CliqueInstance × (ℕ × ℕ)) (u : ℕ) ↦ u) (encB := encNat)
              (ComputableInPolyTime.range.comp he1)
              (ComputableInPolyTime.unary_to_binary.comp (.snd encCE encUnary))).of_enc_eq
              fun z ↦ by simp)
        have hright : ComputableInPolyTime
            (fun z : CliqueInstance × (ℕ × ℕ) ↦
              rightPart z.1.graph.distinctVertices.length z.2.2) encCE (encList encNat) := by
          unfold rightPart
          refine ComputableInPolyTime.mapWithInput
            (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_sub' hnE he2)) ?_
          exact ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.unary_add' (.snd encCE encUnary) (he2.comp (.fst encCE encUnary)))
        have hy := ComputableInPolyTime.cons'
          (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.unary_add' hnE (ComputableInPolyTime.const 1)))
          (ComputableInPolyTime.const [])
        exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hleft hright) hy
      exact ComputableInPolyTime.listAppend' h0 hflat
    have h2κ := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hκ)
    have h2pLen := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hpLen)
    have hjBase := ComputableInPolyTime.unary_add' h2κ h2pLen
    have hblksE : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          [idJ10 (cliqueCappedM x) (orderedPairs (cliqueCappedM x)).length 0] ++
            (orderedPairs (cliqueCappedM x)).zipIdx.flatMap fun (_, pIdx) ↦
              [idXE10 (cliqueCappedM x) pIdx, idXE10' (cliqueCappedM x) pIdx,
                idJ10 (cliqueCappedM x) (orderedPairs (cliqueCappedM x)).length (pIdx + 1)])
        encCliqueInstance (encList encNat) := by
      have h0 := ComputableInPolyTime.cons'
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' hjBase (ComputableInPolyTime.const 0)))
        (ComputableInPolyTime.const [])
      have hflat : ComputableInPolyTime
          (fun x : CliqueInstance ↦
            (orderedPairs (cliqueCappedM x)).zipIdx.flatMap fun (_, pIdx) ↦
              [idXE10 (cliqueCappedM x) pIdx, idXE10' (cliqueCappedM x) pIdx,
                idJ10 (cliqueCappedM x) (orderedPairs (cliqueCappedM x)).length (pIdx + 1)])
          encCliqueInstance (encList encNat) := by
        refine ComputableInPolyTime.flatMapWithInput
          ((ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp hps) ?_
        let encZ := encPair (encPair encUnary encUnary) encUnary
        have h2κZ := h2κ.comp (.fst encCliqueInstance encZ)
        have hjBZ := hjBase.comp (.fst encCliqueInstance encZ)
        have hpIdx := (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp
          (.snd encCliqueInstance encZ)
        have h2p := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hpIdx)
        have hxe := ComputableInPolyTime.unary_add' h2κZ h2p
        have hxe' := ComputableInPolyTime.unary_add' hxe (ComputableInPolyTime.const 1)
        have hj := ComputableInPolyTime.unary_add' hjBZ
          (ComputableInPolyTime.unary_add' hpIdx (ComputableInPolyTime.const 1))
        exact ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hxe)
          (ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hxe')
            (ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hj)
              (ComputableInPolyTime.const [])))
      exact ComputableInPolyTime.listAppend' h0 hflat
    have heqE := computableInPolyTime_eq_mk hte hblksE
    have heqsV : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          (List.range (cliqueCappedM x)).map fun i ↦
            StringEquation.mk
              ([x.graph.distinctVertices.length] ++ List.range x.graph.distinctVertices.length)
              [idX10 i, idX10' (cliqueCappedM x) i])
        encCliqueInstance (encList encStringEquation) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hκ) ?_
      have htvI := htv.comp (.fst encCliqueInstance encUnary)
      have hκI := hκ.comp (.fst encCliqueInstance encUnary)
      have hiI : ComputableInPolyTime (fun z : CliqueInstance × ℕ ↦ z.2)
          (encPair encCliqueInstance encUnary) encUnary := .snd encCliqueInstance encUnary
      exact computableInPolyTime_eq_mk htvI
        (ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hiI)
          (ComputableInPolyTime.cons'
            (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' hκI hiI))
            (ComputableInPolyTime.const [])))
    have heqsP : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          (orderedPairs (cliqueCappedM x)).zipIdx.flatMap fun (p, pIdx) ↦
            [StringEquation.mk
              ([x.graph.distinctVertices.length] ++ List.range x.graph.distinctVertices.length)
              [idXE10 (cliqueCappedM x) pIdx, idX10' (cliqueCappedM x) p.1],
             ⟨[x.graph.distinctVertices.length] ++ List.range x.graph.distinctVertices.length,
              [idX10 p.2, idXE10' (cliqueCappedM x) pIdx]⟩])
        encCliqueInstance (encList encStringEquation) := by
      refine ComputableInPolyTime.flatMapWithInput
        ((ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp hps) ?_
      let encZ := encPair (encPair encUnary encUnary) encUnary
      have htvZ := htv.comp (.fst encCliqueInstance encZ)
      have hκZ := hκ.comp (.fst encCliqueInstance encZ)
      have h2κZ := h2κ.comp (.fst encCliqueInstance encZ)
      have hp1 := (ComputableInPolyTime.fst encUnary encUnary).comp
        ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
          (.snd encCliqueInstance encZ))
      have hp2 := (ComputableInPolyTime.snd encUnary encUnary).comp
        ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
          (.snd encCliqueInstance encZ))
      have hpIdx := (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp
        (.snd encCliqueInstance encZ)
      have h2p := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hpIdx)
      have hxe := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' h2κZ h2p)
      have hxe' := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' h2κZ h2p)
          (ComputableInPolyTime.const 1))
      have hx1' := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hκZ hp1)
      have hx2 := ComputableInPolyTime.unary_to_binary.comp hp2
      have hp1_eq := computableInPolyTime_eq_mk htvZ
        (ComputableInPolyTime.cons' hxe
          (ComputableInPolyTime.cons' hx1' (ComputableInPolyTime.const [])))
      have hp2_eq := computableInPolyTime_eq_mk htvZ
        (ComputableInPolyTime.cons' hx2
          (ComputableInPolyTime.cons' hxe' (ComputableInPolyTime.const [])))
      exact ComputableInPolyTime.cons' hp1_eq
        (ComputableInPolyTime.cons' hp2_eq (ComputableInPolyTime.const []))
    exact computableInPolyTime_sys_mk
      (ComputableInPolyTime.cons' heqE (ComputableInPolyTime.listAppend' heqsV heqsP))
  exact ComputableInPolyTime.ite' hsmall
    (ComputableInPolyTime.ite' computableInPolyTime_cliqueSmallDecide
      (ComputableInPolyTime.const yesAllButOne) (ComputableInPolyTime.const noAllButOne))
    (ComputableInPolyTime.ite' hbad (ComputableInPolyTime.const noAllButOne) hmain)

/-- **Theorem 10 (`prop:W-hard-all-but-one-size2`, `arXiv:2104.14171`, §5)**:
`StringEquations` with `r - 1` size-`2` equations and one size-`c` duplicate-free equation
(`IsAllButOneSize2`) is `W[1]`-hard for parameter `r + c` (`numEquations + maxEqSize`), and hence
also for `k` (`numBlocks`, since `k ≤ r * c ≤ (r + c)²`). -/
theorem thm_10_StringEquations_allButOneSize2_wOneHard :
    WHard 1 (encRestricted encStringEquations StringEquationsSystem.IsAllButOneSize2)
      (fun sys ↦ sys.1.numEquations + sys.1.maxEqSize) {sys | sys.1 ∈ StringEquations} ∧
    WHard 1 encStringEquations (fun sys ↦ sys.numEquations + sys.maxEqSize)
      {sys | sys.IsAllButOneSize2 ∧ sys ∈ StringEquations} ∧
    WHard 1 encStringEquations (fun sys ↦ sys.numEquations + sys.maxEqSize) StringEquations ∧
    WHard 1 (encRestricted encStringEquations StringEquationsSystem.IsAllButOneSize2)
      (fun sys ↦ sys.1.numBlocks) {sys | sys.1 ∈ StringEquations} := by
  have hred : FPTReducible encCliqueInstance
      (encRestricted encStringEquations StringEquationsSystem.IsAllButOneSize2)
      (·.m) (fun sys ↦ sys.1.numEquations + sys.1.maxEqSize)
      Clique {sys | sys.1 ∈ StringEquations} :=
    FPTReducible.of_computableInPolyTime
      (computableInPolyTime_restricted_mk (fun x ↦ (cliqueToAllButOneSize2_props x).1)
        computableInPolyTime_cliqueToAllButOneSize2)
      (h := fun κ ↦ 5 * κ * κ + κ + 4)
      (fun x ↦ (cliqueToAllButOneSize2_props x).2.2)
      cliqueToAllButOneSize2_mem_iff
  have hres : WHard 1 (encRestricted encStringEquations StringEquationsSystem.IsAllButOneSize2)
      (fun sys ↦ sys.1.numEquations + sys.1.maxEqSize) {sys | sys.1 ∈ StringEquations} :=
    Clique_wHard.trans hred
  obtain ⟨hsub, hamb⟩ := wHard_ambient_of_restricted
    (κB := fun sys : StringEquationsSystem ↦ sys.numEquations + sys.maxEqSize) hres
  have hk : WHard 1 (encRestricted encStringEquations StringEquationsSystem.IsAllButOneSize2)
      (fun sys ↦ sys.1.numBlocks) {sys | sys.1 ∈ StringEquations} :=
    hres.trans (FPTReducible.of_computableInPolyTime ComputableInPolyTime.id'
      (h := fun s ↦ s * s) (fun sys ↦ by
        have hle := sys.1.numBlocks_le_mul
        have hr : sys.1.numEquations ≤ sys.1.numEquations + sys.1.maxEqSize := Nat.le_add_right _ _
        have hc : sys.1.maxEqSize ≤ sys.1.numEquations + sys.1.maxEqSize := Nat.le_add_left _ _
        exact hle.trans (Nat.mul_le_mul hr hc)) fun _ ↦ Iff.rfl)
  exact ⟨hres, hsub, hamb, hk⟩

/-- **Corollary (`main.tex:514` justification)**: `StringEquations` restricted to the literal weak
condition `HasWeakOnlyBorderBlocks` is `W[1]`-hard for `r + c` (all outputs of Theorem 10's
reduction satisfy `HasWeakOnlyBorderBlocks`), confirming that the sharp `HasOnlyBorderBlocks`
condition is necessary for Proposition 8's polynomial-time algorithm. -/
theorem weakBorderBlocks_wHard :
    WHard 1 (encRestricted encStringEquations StringEquationsSystem.HasWeakOnlyBorderBlocks)
      (fun sys ↦ sys.1.numEquations + sys.1.maxEqSize) {sys | sys.1 ∈ StringEquations} :=
  Clique_wHard.trans (FPTReducible.of_computableInPolyTime
    (computableInPolyTime_restricted_mk (fun x ↦ (cliqueToAllButOneSize2_props x).2.1)
      computableInPolyTime_cliqueToAllButOneSize2)
    (h := fun κ ↦ 5 * κ * κ + κ + 4)
    (fun x ↦ (cliqueToAllButOneSize2_props x).2.2)
    cliqueToAllButOneSize2_mem_iff)

/-- Non-vacuity witness for Theorem 10 and Claim 11: the triangle `K₃` produces a non-degenerate
satisfiable `IsAllButOneSize2` and `HasWeakOnlyBorderBlocks` instance. -/
theorem thm_10_nonvacuous :
    ∃ sys : StringEquationsSystem,
      sys.IsAllButOneSize2 ∧ sys.HasWeakOnlyBorderBlocks ∧
        3 ≤ sys.numEquations ∧ 3 ≤ sys.maxEqSize ∧ sys ∈ StringEquations := by
  let K3 : CliqueInstance := ⟨⟨[0, 1, 2], [(0, 1), (0, 2), (1, 2)]⟩, 3⟩
  have hK3 : K3 ∈ Clique := by
    rw [mem_Clique_iff]
    refine ⟨{0, 1, 2}, fun v hv ↦ by simp [K3] at hv ⊢; omega, ?_, by decide⟩
    intro u hu v hv huv
    rw [Graph.toSimpleGraph_adj]
    simp only [K3, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at hu hv ⊢
    omega
  exact ⟨cliqueToAllButOneSize2 K3, (cliqueToAllButOneSize2_props K3).1,
    (cliqueToAllButOneSize2_props K3).2.1, by decide, by decide,
    (cliqueToAllButOneSize2_mem_iff K3).1 hK3⟩

end Papers.arxiv_2104_14171
