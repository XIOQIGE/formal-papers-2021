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
# Section 4 (Part II): Two Duplicate-Free Equations — Theorem 6 (`arXiv:2104.14171`, §4)

Formalization of **Theorem 6 (`prop:W-hard-2eq`)**: `StringEquations` with `r = 2`
duplicate-free equations and a unique target is `W[1]`-hard for `c` (`maxEqSize`) and `k`
(`numBlocks`).
-/

public section

namespace Papers.arxiv_2104_14171

open Cslib Cslib.Complexity Turing.MultiTapeTM
open scoped List

/-! ### Theorem 6 (`prop:W-hard-2eq`): `r = 2`, duplicate-free, unique target is `W[1]`-hard -/

/-- Fixed satisfiable `r = 2` duplicate-free unique-target instance for Theorem 6 edge cases. -/
@[expose] def yes2Eq : StringEquationsSystem :=
  ⟨[⟨[0, 1], [0, 1]⟩, ⟨[0, 1], [0, 1]⟩]⟩

/-- Fixed unsatisfiable `r = 2` duplicate-free unique-target instance for Theorem 6 edge cases. -/
@[expose] def no2Eq : StringEquationsSystem :=
  ⟨[⟨[0, 1], [0, 1]⟩, ⟨[0, 1], [1, 0]⟩]⟩

/-- Separator block `Z` ID for Theorem 6 (`r = 2`, duplicate-free, unique target). -/
@[expose] def idZ2 : ℕ := 0

/-- Separator block `Z'` ID for Theorem 6. -/
@[expose] def idZ2' : ℕ := 1

/-- Vertex-section gap block `A_i` ID for Theorem 6. -/
@[expose] def idA2 (i : ℕ) : ℕ := 2 + i

/-- Edge-section gap block `B_{idx}` ID for Theorem 6. -/
@[expose] def idB2 (κ idx : ℕ) : ℕ := κ + 3 + idx

/-- First vertex-choice block `X_{i,j}` ID for Theorem 6. -/
@[expose] def idX2 (κ pLen i j : ℕ) : ℕ := κ + pLen + 4 + (i * κ + j)

/-- Second vertex-choice block `X'_{i,j}` ID for Theorem 6. -/
@[expose] def idX2' (κ pLen i j : ℕ) : ℕ := κ + pLen + 4 + κ * κ + (i * κ + j)

/-- Vertex-section block sequence (after `Z` or `Z'`) parameterized by `mkX : ℕ → ℕ → ℕ`. -/
@[expose] def vertBlocks2 (κ : ℕ) (mkX : ℕ → ℕ → ℕ) : List ℕ :=
  [idA2 0] ++ (List.range κ).flatMap fun i ↦
    ((List.range κ).filter fun j ↦ decide (j ≠ i)).map (fun j ↦ mkX i j) ++ [idA2 (i + 1)]

/-- Edge-section block sequence (after `Z'` or `Z`) parameterized by `mkX : ℕ → ℕ → ℕ`. -/
@[expose] def edgeBlocks2 (κ : ℕ) (ps : List (ℕ × ℕ)) (mkX : ℕ → ℕ → ℕ) : List ℕ :=
  [idB2 κ 0] ++ ps.zipIdx.flatMap fun (p, idx) ↦
    [mkX p.1 p.2, mkX p.2 p.1, idB2 κ (idx + 1)]

/-- Reduction from `Clique` to `r = 2` duplicate-free unique-target `StringEquations`
(`arXiv:2104.14171`, Theorem 6 / `prop:W-hard-2eq`). -/
@[expose] def cliqueTo2Eq (x : CliqueInstance) : StringEquationsSystem :=
  let κ := cliqueCappedM x
  let n := x.graph.distinctVertices.length
  let es := cliqueOrderedEdges x.graph
  if decide (x.m ≤ 2) then
    if cliqueSmallDecide x then yes2Eq else no2Eq
  else if decide (n < x.m) || decide (es.length = 0) then
    no2Eq
  else
    let ps := orderedPairs κ
    let pLen := ps.length
    let z := 2 * n + es.length + 2
    let target := [z] ++ mkVertSec n (κ - 1) ++ [z] ++ mkEdgeSec (2 * n + 1) es
    let blks1 := [idZ2] ++ vertBlocks2 κ (idX2 κ pLen) ++
      [idZ2'] ++ edgeBlocks2 κ ps (idX2' κ pLen)
    let blks2 := [idZ2'] ++ vertBlocks2 κ (idX2' κ pLen) ++
      [idZ2] ++ edgeBlocks2 κ ps (idX2 κ pLen)
    ⟨[⟨target, blks1⟩, ⟨target, blks2⟩]⟩

private theorem nodup_vertBlocks2 {κ : ℕ} {mkX : ℕ → ℕ → ℕ}
    (hinj : ∀ i₁ j₁ i₂ j₂, i₁ < κ → j₁ < κ → i₂ < κ → j₂ < κ →
      mkX i₁ j₁ = mkX i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂)
    (hgt : ∀ i j, i < κ → j < κ → κ + 2 < mkX i j) :
    (vertBlocks2 κ mkX).Nodup := by
  unfold vertBlocks2
  rw [List.singleton_append, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map, List.mem_filter,
      List.mem_singleton, decide_eq_true_eq, not_exists, not_and]
    intro i hi hmem
    rcases hmem with ⟨j, ⟨hj, _⟩, heq⟩ | heq
    · have := hgt i j hi hj; simp only [idA2] at heq; omega
    · simp only [idA2] at heq; omega
  · rw [List.nodup_flatMap]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simp only [List.mem_range] at hi
      rw [List.nodup_append]
      refine ⟨?_, List.nodup_singleton _, fun a ha b hb heq ↦ ?_⟩
      · refine List.Nodup.map_on (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (List.nodup_range.filter _)
        simp only [List.mem_filter, List.mem_range] at hj₁ hj₂
        exact (hinj i j₁ i j₂ hi hj₁.1 hi hj₂.1 heq).2
      · simp only [List.mem_map, List.mem_filter, List.mem_range, List.mem_singleton] at ha hb
        obtain ⟨j, ⟨hj, _⟩, rfl⟩ := ha
        subst hb
        have := hgt i j hi hj; simp only [idA2] at heq; omega
    · refine List.nodup_range.imp_of_mem fun {i₁ i₂} hi₁ hi₂ hne a ha₁ ha₂ ↦ ?_
      simp only [List.mem_range] at hi₁ hi₂
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
        List.mem_singleton] at ha₁ ha₂
      rcases ha₁ with ⟨j₁, ⟨hj₁, _⟩, rfl⟩ | rfl
      · rcases ha₂ with ⟨j₂, ⟨hj₂, _⟩, heq⟩ | heq
        · exact hne (hinj i₁ j₁ i₂ j₂ hi₁ hj₁ hi₂ hj₂ heq.symm).1
        · have := hgt i₁ j₁ hi₁ hj₁; simp only [idA2] at heq; omega
      · rcases ha₂ with ⟨j₂, ⟨hj₂, _⟩, heq⟩ | heq
        · have := hgt i₂ j₂ hi₂ hj₂; simp only [idA2] at heq; omega
        · simp only [idA2] at heq; omega

private theorem nodup_edgeBlocks2 {κ : ℕ} {mkX : ℕ → ℕ → ℕ}
    (hinj : ∀ i₁ j₁ i₂ j₂, i₁ < κ → j₁ < κ → i₂ < κ → j₂ < κ →
      mkX i₁ j₁ = mkX i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂)
    (hgt : ∀ i j, i < κ → j < κ → κ + (orderedPairs κ).length + 3 < mkX i j) :
    (edgeBlocks2 κ (orderedPairs κ) mkX).Nodup := by
  set ps := orderedPairs κ
  unfold edgeBlocks2
  rw [List.singleton_append, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_flatMap, not_exists, not_and]
    intro x hx hmem
    have hp := mem_of_mem_zipIdx hx
    obtain ⟨h1, h2, _⟩ := mem_orderedPairs_iff.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with heq | heq | heq
    · have := hgt x.1.1 x.1.2 h1 h2; simp only [idB2] at heq; omega
    · have := hgt x.1.2 x.1.1 h2 h1; simp only [idB2] at heq; omega
    · simp only [idB2] at heq; omega
  · rw [List.nodup_flatMap]
    have hps_nodup : ps.Nodup := by
      refine (pairLexLt_orderedPairs κ).imp ?_
      intro a b h heq; subst heq; exact pairLexLt_irrefl a h
    have hzip_nodup : ps.zipIdx.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      have hs := congrArg Prod.snd hij
      simp only [List.getElem_zipIdx, Nat.zero_add] at hs
      exact Fin.ext hs
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have hp := mem_of_mem_zipIdx hx
      obtain ⟨h1, h2, h12⟩ := mem_orderedPairs_iff.1 hp
      have hx2_lt : x.2 < ps.length := by
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hx
        simp only [List.length_zipIdx] at hk
        simp only [List.getElem_zipIdx, Nat.zero_add] at hget
        rw [← hget]; exact hk
      have hgt1 := hgt x.1.1 x.1.2 h1 h2
      have hgt2 := hgt x.1.2 x.1.1 h2 h1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨fun heq ↦ Nat.ne_of_lt h12 (hinj x.1.1 x.1.2 x.1.2 x.1.1 h1 h2 h2 h1 heq).1,
        fun heq ↦ by simp only [idB2] at heq; omega⟩,
        fun heq ↦ by simp only [idB2] at heq; omega⟩
    · refine hzip_nodup.imp_of_mem fun {x y} hx hy hne a ha₁ ha₂ ↦ ?_
      have hpx := mem_of_mem_zipIdx hx
      have hpy := mem_of_mem_zipIdx hy
      obtain ⟨hx1, hx2, hx12⟩ := mem_orderedPairs_iff.1 hpx
      obtain ⟨hy1, hy2, hy12⟩ := mem_orderedPairs_iff.1 hpy
      have hidx_ne : x.2 ≠ y.2 := by
        intro heq
        obtain ⟨k₁, hk₁, hget₁⟩ := List.getElem_of_mem hx
        obtain ⟨k₂, hk₂, hget₂⟩ := List.getElem_of_mem hy
        simp only [List.length_zipIdx] at hk₁ hk₂
        simp only [List.getElem_zipIdx, Nat.zero_add] at hget₁ hget₂
        have hk : k₁ = k₂ := by
          have h1 := congrArg Prod.snd hget₁; have h2 := congrArg Prod.snd hget₂
          dsimp only at h1 h2; omega
        subst hk; exact hne (hget₁.symm.trans hget₂)
      have hxp_ne : x.1 ≠ y.1 := by
        intro heq
        obtain ⟨k₁, hk₁, hget₁⟩ := List.getElem_of_mem hx
        obtain ⟨k₂, hk₂, hget₂⟩ := List.getElem_of_mem hy
        simp only [List.length_zipIdx] at hk₁ hk₂
        simp only [List.getElem_zipIdx, Nat.zero_add] at hget₁ hget₂
        have h1 := congrArg Prod.fst hget₁; have h2 := congrArg Prod.fst hget₂
        dsimp only at h1 h2
        have hk : k₁ = k₂ := (List.Nodup.getElem_inj_iff hps_nodup).1 (h1.trans (heq.trans h2.symm))
        subst hk; exact hidx_ne (by
          have s1 := congrArg Prod.snd hget₁; have s2 := congrArg Prod.snd hget₂
          dsimp only at s1 s2; omega)
      have hx2_lt : x.2 < ps.length := by
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hx
        simp only [List.length_zipIdx] at hk
        simp only [List.getElem_zipIdx, Nat.zero_add] at hget
        rw [← hget]; exact hk
      have hy2_lt : y.2 < ps.length := by
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hy
        simp only [List.length_zipIdx] at hk
        simp only [List.getElem_zipIdx, Nat.zero_add] at hget
        rw [← hget]; exact hk
      have hgx1 := hgt x.1.1 x.1.2 hx1 hx2
      have hgx2 := hgt x.1.2 x.1.1 hx2 hx1
      have hgy1 := hgt y.1.1 y.1.2 hy1 hy2
      have hgy2 := hgt y.1.2 y.1.1 hy2 hy1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha₁ ha₂
      rcases ha₁ with rfl | rfl | rfl <;> rcases ha₂ with h | h | h
      · obtain ⟨e1, e2⟩ := hinj _ _ _ _ hx1 hx2 hy1 hy2 h
        exact hxp_ne (Prod.ext e1 e2)
      · obtain ⟨e1, e2⟩ := hinj _ _ _ _ hx1 hx2 hy2 hy1 h; omega
      · simp only [idB2] at h; omega
      · obtain ⟨e1, e2⟩ := hinj _ _ _ _ hx2 hx1 hy1 hy2 h; omega
      · obtain ⟨e1, e2⟩ := hinj _ _ _ _ hx2 hx1 hy2 hy1 h
        exact hxp_ne (Prod.ext e2 e1)
      · simp only [idB2] at h; omega
      · simp only [idB2] at h; omega
      · simp only [idB2] at h; omega
      · simp only [idB2] at h; omega

private theorem cliqueTo2Eq_props (x : CliqueInstance) :
    (cliqueTo2Eq x).numEquations = 2 ∧
    (cliqueTo2Eq x).IsDuplicateFree ∧
    (cliqueTo2Eq x).HasUniqueTarget ∧
    (cliqueTo2Eq x).maxEqSize ≤ 4 * x.m * x.m + x.m + 5 := by
  dsimp only [cliqueTo2Eq]
  split_ifs with h1 h2 h3
  · exact ⟨rfl, by simp [yes2Eq, StringEquationsSystem.isDuplicateFree_iff,
      StringEquation.isDuplicateFree_iff],
      by simp [yes2Eq, StringEquationsSystem.hasUniqueTarget_iff],
      by simp [yes2Eq, StringEquationsSystem.maxEqSize_eq]⟩
  · exact ⟨rfl, by simp [no2Eq, StringEquationsSystem.isDuplicateFree_iff,
      StringEquation.isDuplicateFree_iff],
      by simp [no2Eq, StringEquationsSystem.hasUniqueTarget_iff],
      by simp [no2Eq, StringEquationsSystem.maxEqSize_eq]⟩
  · exact ⟨rfl, by simp [no2Eq, StringEquationsSystem.isDuplicateFree_iff,
      StringEquation.isDuplicateFree_iff],
      by simp [no2Eq, StringEquationsSystem.hasUniqueTarget_iff],
      by simp [no2Eq, StringEquationsSystem.maxEqSize_eq]⟩
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h3
    have hκ : cliqueCappedM x = x.m := Nat.min_eq_left (by omega)
    set κ := cliqueCappedM x
    set ps := orderedPairs κ
    set pLen := ps.length
    have hinjX : ∀ i₁ j₁ i₂ j₂, i₁ < κ → j₁ < κ → i₂ < κ → j₂ < κ →
        idX2 κ pLen i₁ j₁ = idX2 κ pLen i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
      intro i₁ j₁ i₂ j₂ _ hj₁ _ hj₂ heq
      simp only [idX2] at heq
      have hmul : κ * i₁ + j₁ = κ * i₂ + j₂ := by nlinarith
      have h1 : i₁ = i₂ := by
        have := congrArg (· / κ) hmul
        simpa [Nat.mul_add_div (by omega : 0 < κ), Nat.div_eq_of_lt hj₁,
          Nat.div_eq_of_lt hj₂] using this
      subst h1; exact ⟨rfl, by omega⟩
    have hinjX' : ∀ i₁ j₁ i₂ j₂, i₁ < κ → j₁ < κ → i₂ < κ → j₂ < κ →
        idX2' κ pLen i₁ j₁ = idX2' κ pLen i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
      intro i₁ j₁ i₂ j₂ _ hj₁ _ hj₂ heq
      simp only [idX2'] at heq
      have hmul : κ * i₁ + j₁ = κ * i₂ + j₂ := by nlinarith
      have h1 : i₁ = i₂ := by
        have := congrArg (· / κ) hmul
        simpa [Nat.mul_add_div (by omega : 0 < κ), Nat.div_eq_of_lt hj₁,
          Nat.div_eq_of_lt hj₂] using this
      subst h1; exact ⟨rfl, by omega⟩
    have hmem_v : ∀ (mkX : ℕ → ℕ → ℕ) (a : ℕ), a ∈ vertBlocks2 κ mkX →
        (∃ i ≤ κ, a = idA2 i) ∨ (∃ i < κ, ∃ j < κ, a = mkX i j) := by
      intro mkX a ha
      simp only [vertBlocks2, List.singleton_append, List.mem_cons, List.mem_flatMap,
        List.mem_range, List.mem_append, List.mem_map, List.mem_filter, List.not_mem_nil,
        or_false, decide_eq_true_eq] at ha
      rcases ha with rfl | ⟨i, hi, ⟨j, ⟨hj, _⟩, rfl⟩ | rfl⟩
      · exact Or.inl ⟨0, Nat.zero_le _, rfl⟩
      · exact Or.inr ⟨i, hi, j, hj, rfl⟩
      · exact Or.inl ⟨i + 1, hi, rfl⟩
    have hmem_e : ∀ (mkX : ℕ → ℕ → ℕ) (a : ℕ), a ∈ edgeBlocks2 κ ps mkX →
        (∃ idx ≤ pLen, a = idB2 κ idx) ∨ (∃ i < κ, ∃ j < κ, a = mkX i j) := by
      intro mkX a ha
      simp only [edgeBlocks2, List.singleton_append, List.mem_cons, List.mem_flatMap] at ha
      rcases ha with rfl | ⟨y, hy, hm⟩
      · exact Or.inl ⟨0, Nat.zero_le _, rfl⟩
      · have hp := mem_of_mem_zipIdx hy
        obtain ⟨h1, h2, _⟩ := mem_orderedPairs_iff.1 hp
        have hy2 : y.2 < pLen := by
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hy
          simp only [List.length_zipIdx] at hk
          simp only [List.getElem_zipIdx, Nat.zero_add] at hget
          rw [← hget]; exact hk
        simp only [List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact Or.inr ⟨y.1.1, h1, y.1.2, h2, rfl⟩
        · exact Or.inr ⟨y.1.2, h2, y.1.1, h1, rfl⟩
        · exact Or.inl ⟨y.2 + 1, hy2, rfl⟩
    have hnodup_gen : ∀ (z₁ z₂ : ℕ) (mkV mkE : ℕ → ℕ → ℕ),
        z₁ ≠ z₂ → z₁ ≤ 1 → z₂ ≤ 1 →
        (∀ i₁ j₁ i₂ j₂, i₁ < κ → j₁ < κ → i₂ < κ → j₂ < κ →
          mkV i₁ j₁ = mkV i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂) →
        (∀ i₁ j₁ i₂ j₂, i₁ < κ → j₁ < κ → i₂ < κ → j₂ < κ →
          mkE i₁ j₁ = mkE i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂) →
        (∀ i j, i < κ → j < κ → κ + pLen + 3 < mkV i j) →
        (∀ i j, i < κ → j < κ → κ + pLen + 3 < mkE i j) →
        (∀ i₁ j₁ i₂ j₂, i₁ < κ → j₁ < κ → i₂ < κ → j₂ < κ → mkV i₁ j₁ ≠ mkE i₂ j₂) →
        ([z₁] ++ vertBlocks2 κ mkV ++ [z₂] ++ edgeBlocks2 κ ps mkE).Nodup := by
      intro z₁ z₂ mkV mkE hz h1z h2z hiV hiE hgV hgE hdisj
      have hndV := nodup_vertBlocks2 hiV fun i j hi hj ↦ by have := hgV i j hi hj; omega
      have hndE := nodup_edgeBlocks2 hiE hgE
      rw [List.append_assoc, List.append_assoc, List.nodup_append, List.nodup_append,
        List.nodup_append]
      refine ⟨List.nodup_singleton _, ⟨hndV, ⟨List.nodup_singleton _, hndE, ?_⟩, ?_⟩, ?_⟩
      · intro a ha b hb heq
        simp only [List.mem_singleton] at ha; subst ha; subst heq
        rcases hmem_e mkE _ hb with ⟨idx, _, h⟩ | ⟨i, hi, j, hj, h⟩
        · simp only [idB2] at h; omega
        · have := hgE i j hi hj; omega
      · intro a ha b hb heq
        subst heq
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hmem_v mkV a ha with ⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
        · rcases hb with h | hb
          · simp only [idA2] at h; omega
          · rcases hmem_e mkE _ hb with ⟨idx, _, h⟩ | ⟨i', hi', j', hj', h⟩
            · simp only [idA2, idB2] at h; omega
            · have := hgE i' j' hi' hj'; simp only [idA2] at h; omega
        · rcases hb with h | hb
          · have := hgV i j hi hj; omega
          · rcases hmem_e mkE _ hb with ⟨idx, hidx, h⟩ | ⟨i', hi', j', hj', h⟩
            · have := hgV i j hi hj; simp only [idB2] at h; omega
            · exact hdisj i j i' j' hi hj hi' hj' h
      · intro a ha b hb heq
        simp only [List.mem_singleton] at ha; subst ha; subst heq
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with hv | h | he
        · rcases hmem_v mkV _ hv with ⟨i, _, h⟩ | ⟨i, hi, j, hj, h⟩
          · simp only [idA2] at h; omega
          · have := hgV i j hi hj; omega
        · exact hz h
        · rcases hmem_e mkE _ he with ⟨idx, _, h⟩ | ⟨i, hi, j, hj, h⟩
          · simp only [idB2] at h; omega
          · have := hgE i j hi hj; omega
    have hdisjXX' : ∀ i₁ j₁ i₂ j₂, i₁ < κ → j₁ < κ → i₂ < κ → j₂ < κ →
        idX2 κ pLen i₁ j₁ ≠ idX2' κ pLen i₂ j₂ := by
      intro i₁ j₁ i₂ j₂ hi₁ hj₁ _ _
      simp only [idX2, idX2']
      have : i₁ * κ + j₁ < κ * κ := by
        calc i₁ * κ + j₁ < i₁ * κ + κ := by omega
          _ = (i₁ + 1) * κ := by ring
          _ ≤ κ * κ := Nat.mul_le_mul_right κ hi₁
      omega
    have hlenV : ∀ mkX, (vertBlocks2 κ mkX).length ≤ κ * κ + κ + 1 := by
      intro mkX
      unfold vertBlocks2
      simp only [List.length_append, List.length_singleton, List.length_flatMap]
      have hsum : ((List.range κ).map fun i ↦
          (((List.range κ).filter fun j ↦ decide (j ≠ i)).map (fun j ↦ mkX i j)).length +
            1).sum ≤ κ * (κ + 1) := by
        have hle := List.sum_le_length_nsmul
          ((List.range κ).map fun i ↦
            (((List.range κ).filter fun j ↦ decide (j ≠ i)).map (fun j ↦ mkX i j)).length + 1)
          (κ + 1) fun y hy ↦ by
            obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
            simp only [List.length_map]
            have hfl : ((List.range κ).filter fun j ↦ decide (j ≠ i)).length ≤ κ :=
              (List.length_filter_le _ _).trans (by simp)
            omega
        simpa [smul_eq_mul] using hle
      nlinarith
    have hlenE : ∀ mkX, (edgeBlocks2 κ ps mkX).length ≤ 3 * κ * κ + 1 := by
      intro mkX
      unfold edgeBlocks2
      simp only [List.length_append, List.length_singleton, List.length_flatMap]
      have hmap : (ps.zipIdx.map fun (p, idx) ↦
          ([mkX p.1 p.2, mkX p.2 p.1, idB2 κ (idx + 1)]).length) = List.replicate ps.length 3 :=
        List.ext_getElem (by simp) fun j _ _ ↦ by simp
      rw [hmap, List.sum_replicate, smul_eq_mul]
      have hps := length_orderedPairs_le κ
      nlinarith
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro eq heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heq
      rcases heq with rfl | rfl
      · exact hnodup_gen idZ2 idZ2' (idX2 κ pLen) (idX2' κ pLen) (by decide) (by decide)
          (by decide) hinjX hinjX'
          (fun _ _ _ _ ↦ by simp only [idX2]; omega)
          (fun _ _ _ _ ↦ by simp only [idX2']; omega) hdisjXX'
      · exact hnodup_gen idZ2' idZ2 (idX2' κ pLen) (idX2 κ pLen) (by decide) (by decide)
          (by decide) hinjX' hinjX
          (fun _ _ _ _ ↦ by simp only [idX2']; omega)
          (fun _ _ _ _ ↦ by simp only [idX2]; omega)
          fun i₁ j₁ i₂ j₂ hi₁ hj₁ hi₂ hj₂ h ↦ hdisjXX' i₂ j₂ i₁ j₁ hi₂ hj₂ hi₁ hj₁ h.symm
    · intro eq₁ h₁ eq₂ h₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rfl
    · simp only [StringEquationsSystem.maxEqSize_eq, List.map_cons, List.map_nil, List.foldl_cons,
        List.foldl_nil, Nat.zero_max, List.length_append, List.length_singleton]
      have hv1 := hlenV (idX2 κ pLen)
      have hv2 := hlenV (idX2' κ pLen)
      have he1 := hlenE (idX2' κ pLen)
      have he2 := hlenE (idX2 κ pLen)
      rw [max_le_iff]
      constructor <;> (have hκ' : κ = x.m := hκ; rw [← hκ']; nlinarith)

private theorem cliqueTo2Eq_mem_iff (x : CliqueInstance) :
    x ∈ Clique ↔ cliqueTo2Eq x ∈ StringEquations := by
  unfold cliqueTo2Eq
  by_cases hm2 : x.m ≤ 2
  · simp only [hm2, decide_true, ↓reduceIte]
    rw [← cliqueSmallDecide_eq_true_iff hm2]
    cases cliqueSmallDecide x
    · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      rintro ⟨_, σ, hne, hsat⟩
      have h1 := hsat ⟨[0, 1], [0, 1]⟩ List.mem_cons_self
      have h2 := hsat ⟨[0, 1], [1, 0]⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
      have h0ne : σ 0 ≠ [] := hne 0 (by decide)
      have h1ne : σ 1 ≠ [] := hne 1 (by decide)
      simp only [satisfiesEquation_iff, evalBlocks_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at h1 h2
      rcases h0e : σ 0 with _ | ⟨a, as⟩
      · exact h0ne h0e
      rcases h1e : σ 1 with _ | ⟨b, bs⟩
      · exact h1ne h1e
      rw [h0e, h1e] at h1 h2
      have hlen1 := congrArg List.length h1
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen1
      cases as with
      | cons _ _ => simp at hlen1; omega
      | nil =>
        cases bs with
        | cons _ _ => simp at hlen1; omega
        | nil => simp at h1 h2; omega
    · simp only [↓reduceIte, true_iff]
      refine ⟨by simp [yes2Eq, StringEquationsSystem.wellFormed_iff, StringEquation.wellFormed_iff],
        fun b ↦ if b = 0 then [0] else [1], fun b _ ↦ by dsimp only; split_ifs <;> simp,
        fun eq heq ↦ ?_⟩
      simp only [yes2Eq, List.mem_cons, List.not_mem_nil, or_false] at heq
      rcases heq with rfl | rfl <;> rfl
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
      have hno : no2Eq ∉ StringEquations := by
        rintro ⟨_, σ, hne, hsat⟩
        have h1 := hsat ⟨[0, 1], [0, 1]⟩ List.mem_cons_self
        have h2 := hsat ⟨[0, 1], [1, 0]⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
        have h0ne : σ 0 ≠ [] := hne 0 (by decide)
        have h1ne : σ 1 ≠ [] := hne 1 (by decide)
        simp only [satisfiesEquation_iff, evalBlocks_eq_flatMap, List.flatMap_cons,
          List.flatMap_nil,
        List.append_nil] at h1 h2
        rcases h0e : σ 0 with _ | ⟨a, as⟩
        · exact h0ne h0e
        rcases h1e : σ 1 with _ | ⟨b, bs⟩
        · exact h1ne h1e
        rw [h0e, h1e] at h1 h2
        have hlen1 := congrArg List.length h1
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen1
        cases as with
        | cons _ _ => simp at hlen1; omega
        | nil =>
          cases bs with
          | cons _ _ => simp at hlen1; omega
          | nil => simp at h1 h2; omega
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
      set z := 2 * n + es.length + 2
      set vertSec := mkVertSec n (κ - 1)
      set edgeSec := mkEdgeSec (2 * n + 1) es
      set target := [z] ++ vertSec ++ [z] ++ edgeSec
      set blks1 := [idZ2] ++ vertBlocks2 κ (idX2 κ pLen) ++
        [idZ2'] ++ edgeBlocks2 κ ps (idX2' κ pLen)
      set blks2 := [idZ2'] ++ vertBlocks2 κ (idX2' κ pLen) ++
        [idZ2] ++ edgeBlocks2 κ ps (idX2 κ pLen)
      rw [mem_Clique_iff_strict_chain]
      constructor
      · rintro ⟨f, hflt, hfedge⟩
        -- Build vertex gaps from `subV <+ fullV`
        let fullV : List (ℕ × List ℕ) := (List.range n).map fun v ↦ (v, [n + v + 1])
        let subV : List (ℕ × List ℕ) := (List.range κ).map fun i ↦ (f i, [n + f i + 1])
        have hsubV : subV <+ fullV := by
          have hsub_nat : (List.range κ).map f <+ List.range n := by
            refine sublist_of_pairwise_subset (R := (· < ·)) (fun _ _ _ h1 h2 ↦ lt_trans h1 h2)
              lt_irrefl ?_ List.pairwise_lt_range ?_
            · rw [List.pairwise_map]
              exact List.pairwise_lt_range.imp_of_mem fun {i j} _ hj hij ↦
                (hfedge i j hij (List.mem_range.1 hj)).1
            · intro v hv
              obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
              exact List.mem_range.2 (hflt i (List.mem_range.1 hi))
          have hcomp : ((fun v ↦ (v, [n + v + 1])) ∘ f) = fun i ↦ (f i, [n + f i + 1]) := rfl
          simpa [subV, fullV, List.map_map, hcomp] using hsub_nat.map fun v ↦ (v, [n + v + 1])
        obtain ⟨gapsA, hgapsA_len, hgapsA_ne, hgapsA_eq⟩ := exists_gaps_of_sublist
          (fun v : ℕ ↦ List.replicate (κ - 1) v) [n] hsubV (by simp) fun p hp ↦ by
            obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; simp
        -- Build edge gaps from `subE <+ fullE`
        let fullE : List ((ℕ × ℕ) × List ℕ) :=
          es.zipIdx.map fun (e, idx) ↦ (e, [2 * n + 1 + idx + 1])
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
        have hlift : ∀ {l₁ : List (ℕ × ℕ)} {l₂ : List ((ℕ × ℕ) × List ℕ)},
            l₁ <+ l₂.map Prod.fst →
              ∃ s : List ((ℕ × ℕ) × List ℕ), s <+ l₂ ∧ s.map Prod.fst = l₁ := by
          intro l₁ l₂ h
          induction l₂ generalizing l₁ with
          | nil =>
            simp only [List.map_nil, List.sublist_nil] at h
            exact ⟨[], List.nil_sublist _, h.symm⟩
          | cons q qs ih =>
            rw [List.map_cons] at h
            cases h with
            | cons _ h' =>
              obtain ⟨s, hs, hmap⟩ := ih h'
              exact ⟨s, List.Sublist.cons q hs, hmap⟩
            | cons_cons _ h' =>
              obtain ⟨s, hs, hmap⟩ := ih h'
              exact ⟨q :: s, List.Sublist.cons_cons q hs, by simp [hmap]⟩
        have hfullE_fst : fullE.map Prod.fst = es :=
          List.ext_getElem (by simp [fullE]) fun idx h1 _ ↦ by simp [fullE]
        obtain ⟨subE, hsubE_full, hsubE_map⟩ := hlift (hfullE_fst.symm ▸ hsub_es)
        obtain ⟨gapsB, hgapsB_len, hgapsB_ne, hgapsB_eq⟩ := exists_gaps_of_sublist
          (fun e : ℕ × ℕ ↦ [e.1, e.2]) [2 * n + 1] hsubE_full (by simp) fun p hp ↦ by
            obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; simp
        let σ : ℕ → List ℕ := fun b ↦
          if b < 2 then [z]
          else if b < κ + 3 then gapsA.getD (b - 2) [n]
          else if b < κ + pLen + 4 then gapsB.getD (b - (κ + 3)) [2 * n + 1]
          else if b < κ + pLen + 4 + κ * κ then [f ((b - (κ + pLen + 4)) / κ)]
          else [f ((b - (κ + pLen + 4 + κ * κ)) / κ)]
        have hσ_Z : σ idZ2 = [z] := by simp [σ, idZ2]
        have hσ_Z' : σ idZ2' = [z] := by simp [σ, idZ2']
        have hσ_A : ∀ i ≤ κ, σ (idA2 i) = gapsA.getD i [n] := by
          intro i hi
          simp only [σ, idA2, show ¬(2 + i < 2) by omega, show 2 + i < κ + 3 by omega, ↓reduceIte,
            Nat.add_sub_cancel_left]
        have hσ_B : ∀ idx ≤ pLen, σ (idB2 κ idx) = gapsB.getD idx [2 * n + 1] := by
          intro idx hidx
          simp only [σ, idB2, show ¬(κ + 3 + idx < 2) by omega,
            show ¬(κ + 3 + idx < κ + 3) by omega, show κ + 3 + idx < κ + pLen + 4 by omega,
            ↓reduceIte, Nat.add_sub_cancel_left]
        have hσ_X : ∀ i < κ, ∀ j < κ, σ (idX2 κ pLen i j) = [f i] := by
          intro i hi j hj
          have hlt_sq : i * κ + j < κ * κ := by
            calc i * κ + j < i * κ + κ := by omega
              _ = (i + 1) * κ := by ring
              _ ≤ κ * κ := Nat.mul_le_mul_right κ hi
          have hdiv : (i * κ + j) / κ = i := by
            rw [Nat.mul_comm i κ, Nat.mul_add_div (by omega : 0 < κ), Nat.div_eq_of_lt hj,
              Nat.add_zero]
          simp only [σ, idX2, show ¬(κ + pLen + 4 + (i * κ + j) < 2) by omega,
            show ¬(κ + pLen + 4 + (i * κ + j) < κ + 3) by omega,
            show ¬(κ + pLen + 4 + (i * κ + j) < κ + pLen + 4) by omega,
            show κ + pLen + 4 + (i * κ + j) < κ + pLen + 4 + κ * κ by omega,
            ↓reduceIte, Nat.add_sub_cancel_left, hdiv]
        have hσ_X' : ∀ i < κ, ∀ j < κ, σ (idX2' κ pLen i j) = [f i] := by
          intro i hi j hj
          have hdiv : (i * κ + j) / κ = i := by
            rw [Nat.mul_comm i κ, Nat.mul_add_div (by omega : 0 < κ), Nat.div_eq_of_lt hj,
              Nat.add_zero]
          simp only [σ, idX2', show ¬(κ + pLen + 4 + κ * κ + (i * κ + j) < 2) by omega,
            show ¬(κ + pLen + 4 + κ * κ + (i * κ + j) < κ + 3) by omega,
            show ¬(κ + pLen + 4 + κ * κ + (i * κ + j) < κ + pLen + 4) by omega,
            show ¬(κ + pLen + 4 + κ * κ + (i * κ + j) < κ + pLen + 4 + κ * κ) by omega,
            ↓reduceIte, Nat.add_sub_cancel_left, hdiv]
        have heval_vert : ∀ mkX : ℕ → ℕ → ℕ, (∀ i < κ, ∀ j < κ, σ (mkX i j) = [f i]) →
            evalBlocks σ (vertBlocks2 κ mkX) = vertSec := by
          intro mkX hmkX
          have hsubV_len : subV.length = κ := by simp [subV]
          have hgapsA_len' : gapsA.length = κ + 1 := by omega
          have hA0 : gapsA.getD 0 [n] = gapsA.getD 0 [] := by
            simp [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show 0 < gapsA.length by omega)]
          unfold vertBlocks2
          rw [evalBlocks_append, evalBlocks_cons, evalBlocks_nil, List.append_nil,
            hσ_A 0 (Nat.zero_le _), hA0]
          have hflat : evalBlocks σ ((List.range κ).flatMap fun i ↦
              ((List.range κ).filter fun j ↦ decide (j ≠ i)).map (fun j ↦ mkX i j) ++
                [idA2 (i + 1)]) =
              subV.zipIdx.flatMap fun (p, idx) ↦
                List.replicate (κ - 1) p.1 ++ gapsA.getD (idx + 1) [] := by
            simp only [evalBlocks_eq_flatMap]
            rw [List.flatMap_assoc, List.flatMap_def,
              List.flatMap_def]
            congr 1
            refine List.ext_getElem (by simp [subV]) fun i h1 _ ↦ ?_
            simp only [List.length_map, List.length_range] at h1
            have hfilt_len : ((List.range κ).filter fun j ↦ decide (j ≠ i)).length = κ - 1 := by
              have hnod := List.nodup_range (n := κ)
              have hcard := List.toFinset_card_of_nodup (hnod.filter (fun j ↦ decide (j ≠ i)))
              have hset : ((List.range κ).filter fun j ↦ decide (j ≠ i)).toFinset =
                  (Finset.range κ).erase i := by
                ext a; simp [and_comm]
              rw [hset, Finset.card_erase_of_mem (Finset.mem_range.2 h1),
                Finset.card_range] at hcard
              exact hcard.symm
            have hrep : (((List.range κ).filter fun j ↦ decide (j ≠
              i)).map (fun j ↦ mkX i j)).flatMap σ =
                List.replicate (κ - 1) (f i) := by
              rw [List.flatMap_map, List.flatMap_def]
              have hmap : (((List.range κ).filter fun j ↦ decide (j ≠ i)).map fun j ↦ σ (mkX i j)) =
                  List.replicate (κ - 1) [f i] := by
                refine List.ext_getElem
                  (by simp only [List.length_map, List.length_replicate, hfilt_len])
                  fun idx hidx _ ↦ ?_
                simp only [List.length_map] at hidx
                have hj_mem : ((List.range κ).filter fun j ↦ decide (j ≠ i))[idx] < κ :=
                  List.mem_range.1 (List.mem_filter.1 (List.getElem_mem hidx)).1
                simp only [List.getElem_map, List.getElem_replicate]
                exact hmkX i h1 _ hj_mem
              rw [hmap, List.flatten_replicate_singleton]
            have hAi : σ (idA2 (i + 1)) = gapsA.getD (i + 1) [] := by
              rw [hσ_A (i + 1) h1]
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (show i + 1 < gapsA.length by omega)]
            simp only [List.getElem_map, List.getElem_range, List.getElem_zipIdx, Nat.zero_add,
              subV, List.flatMap_append, hrep, List.flatMap_singleton, hAi]
          rw [hflat, ← hgapsA_eq]
          simp only [vertSec, mkVertSec_eq, fullV, List.flatMap_map]
        have heval_edge : ∀ mkX : ℕ → ℕ → ℕ, (∀ i < κ, ∀ j < κ, σ (mkX i j) = [f i]) →
            evalBlocks σ (edgeBlocks2 κ ps mkX) = edgeSec := by
          intro mkX hmkX
          have hsubE_len : subE.length = ps.length := by
            have := congrArg List.length hsubE_map
            simpa [subPairs] using this
          have hgapsB_len' : gapsB.length = pLen + 1 := by omega
          have hsubE_get : ∀ idx (h : idx < ps.length),
              (subE[idx]'(hsubE_len ▸ h)).1 = (f ps[idx].1, f ps[idx].2) := by
            intro idx h
            have := congrArg (fun l ↦ l[idx]?) hsubE_map
            simp only [List.getElem?_map, List.getElem?_eq_getElem (hsubE_len ▸ h), Option.map_some,
              subPairs, List.getElem?_eq_getElem h, Option.some.injEq] at this
            exact this
          have hB0 : gapsB.getD 0 [2 * n + 1] = gapsB.getD 0 [] := by
            simp [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show 0 < gapsB.length by omega)]
          unfold edgeBlocks2
          rw [evalBlocks_append, evalBlocks_cons, evalBlocks_nil, List.append_nil,
            hσ_B 0 (Nat.zero_le _), hB0]
          have hflat : evalBlocks σ (ps.zipIdx.flatMap fun (p, idx) ↦
              [mkX p.1 p.2, mkX p.2 p.1, idB2 κ (idx + 1)]) =
              subE.zipIdx.flatMap fun (p, idx) ↦ [p.1.1, p.1.2] ++ gapsB.getD (idx + 1) [] := by
            simp only [evalBlocks_eq_flatMap]
            rw [List.flatMap_assoc, List.flatMap_def,
              List.flatMap_def]
            congr 1
            refine List.ext_getElem (by simp [hsubE_len]) fun idx h1 _ ↦ ?_
            simp only [List.length_map, List.length_zipIdx] at h1
            obtain ⟨h1a, h1b, _⟩ := mem_orderedPairs_iff.1 (List.getElem_mem h1)
            have hBi : σ (idB2 κ (idx + 1)) = gapsB.getD (idx + 1) [] := by
              rw [hσ_B (idx + 1) h1]
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (show idx + 1 < gapsB.length by omega)]
            simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.flatMap_cons,
              List.flatMap_nil, List.append_nil, hBi, hsubE_get idx h1]
            have h1a' : ps[idx].1 < κ := h1a
            have h1b' : ps[idx].2 < κ := h1b
            rw [hmkX _ h1a' _ h1b', hmkX _ h1b' _ h1a']
            rfl
          rw [hflat, ← hgapsB_eq]
          simp only [edgeSec, mkEdgeSec_eq, fullE, List.flatMap_map]
          rfl
        refine ⟨?_, σ, ?_, ?_⟩
        · intro eq heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at heq
          rcases heq with rfl | rfl <;> exact ⟨by simp [target], by simp [blks1, blks2]⟩
        · intro b _
          dsimp only [σ]
          split_ifs
          · simp
          · by_cases hi : b - 2 < gapsA.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
              exact hgapsA_ne _ (List.getElem_mem hi)
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
          · by_cases hi : b - (κ + 3) < gapsB.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
              exact hgapsB_ne _ (List.getElem_mem hi)
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
          · simp
          · simp
        · intro eq heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at heq
          rcases heq with rfl | rfl
          · simp only [satisfiesEquation_iff, blks1, evalBlocks_append, evalBlocks_cons,
              evalBlocks_nil, List.append_nil, hσ_Z, hσ_Z', heval_vert (idX2 κ pLen) hσ_X,
              heval_edge (idX2' κ pLen) hσ_X', target]
          · simp only [satisfiesEquation_iff, blks2, evalBlocks_append, evalBlocks_cons,
              evalBlocks_nil, List.append_nil, hσ_Z, hσ_Z', heval_vert (idX2' κ pLen) hσ_X',
              heval_edge (idX2 κ pLen) hσ_X, target]
      · rintro ⟨_, σ, hne, hsat⟩
        have hsat1 : evalBlocks σ blks1 = target := hsat ⟨target, blks1⟩ List.mem_cons_self
        have hsat2 : evalBlocks σ blks2 = target :=
          hsat ⟨target, blks2⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hZ_ne : σ idZ2 ≠ [] := hne idZ2 (StringEquationsSystem.mem_blockVars_iff.2
          ⟨⟨target, blks1⟩, List.mem_cons_self, by simp [blks1]⟩)
        have hZ'_ne : σ idZ2' ≠ [] := hne idZ2' (StringEquationsSystem.mem_blockVars_iff.2
          ⟨⟨target, blks2⟩, List.mem_cons_of_mem _ List.mem_cons_self, by simp [blks2]⟩)
        have hz_not_vert : z ∉ vertSec := by
          simp only [vertSec, mkVertSec_eq, List.mem_append, List.mem_singleton, List.mem_flatMap,
            List.mem_range, List.mem_replicate]
          rintro (h | ⟨v, hv, ⟨_, rfl⟩ | h⟩) <;> omega
        have hz_not_edge : z ∉ edgeSec := by
          simp only [edgeSec, mkEdgeSec_eq, List.mem_append, List.mem_singleton, List.mem_flatMap]
          rintro (h | ⟨⟨e, idx⟩, hmem, hm⟩)
          · omega
          · have hpe := mem_of_mem_zipIdx hmem
            obtain ⟨h1, h2, _⟩ := mem_cliqueOrderedEdges_iff.1 hpe
            have hidx : idx < es.length := by
              obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
              simp only [List.length_zipIdx] at hk
              simp only [List.getElem_zipIdx, Nat.zero_add] at hget
              rw [← (Prod.mk.inj hget).2]; exact hk
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h | h | h <;> omega
        have hZ_head : (σ idZ2).head? = some z := by
          rcases h : σ idZ2 with _ | ⟨a, as⟩
          · exact absurd h hZ_ne
          · have := congrArg List.head? hsat1
            simp only [blks1, evalBlocks_append, evalBlocks_cons, evalBlocks_nil, List.append_nil,
              h, target, List.cons_append, List.head?_cons, Option.some.injEq] at this
            simp [this]
        have hZ'_head : (σ idZ2').head? = some z := by
          rcases h : σ idZ2' with _ | ⟨a, as⟩
          · exact absurd h hZ'_ne
          · have := congrArg List.head? hsat2
            simp only [blks2, evalBlocks_append, evalBlocks_cons, evalBlocks_nil, List.append_nil,
              h, target, List.cons_append, List.head?_cons, Option.some.injEq] at this
            simp [this]
        -- Helper: any split `u ++ (z :: v) = z :: vertSec ++ z :: edgeSec` with `u ≠ []` forces `u
        -- = z :: vertSec` and `v = edgeSec`
        have hz_split : ∀ (u v : List ℕ), u ≠ [] →
            u ++ (z :: v) = target → u = z :: vertSec ∧ v = edgeSec := by
          intro u v hu heq
          rcases hu_eq : u with _ | ⟨u0, us⟩
          · exact absurd hu_eq hu
          · rw [hu_eq] at heq
            simp only [target, List.append_assoc, List.cons_append, List.nil_append,
              List.cons.injEq] at heq
            rcases heq with ⟨rfl, heq'⟩
            have huniq : ∀ (a b c d : List ℕ), z ∉ a → z ∉ c →
                a ++ z :: b = c ++ z :: d → a = c ∧ b = d := by
              intro a
              induction a with
              | nil =>
                intro b c d _ hzc h
                cases c with
                | nil => simpa using h
                | cons c0 cs =>
                  simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
                  exact absurd (h.1 ▸ List.mem_cons_self) hzc
              | cons a0 as ih =>
                intro b c d hza hzc h
                cases c with
                | nil =>
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
                  exact absurd (h.1.symm ▸ List.mem_cons_self) hza
                | cons c0 cs =>
                  simp only [List.cons_append, List.cons.injEq] at h
                  rcases h with ⟨rfl, h2⟩
                  obtain ⟨h1, h2⟩ := ih b cs d (fun hm ↦ hza (List.mem_cons_of_mem _ hm))
                    (fun hm ↦ hzc (List.mem_cons_of_mem _ hm)) h2
                  exact ⟨congrArg (a0 :: ·) h1, h2⟩
            have hus_nz : z ∉ us := by
              intro hmem
              have hcnt := congrArg (List.count z) heq'
              have h1 : (us ++ z :: v).count z ≥ 2 := by
                rw [List.count_append, List.count_cons_self]
                have := List.count_pos_iff.2 hmem; omega
              have h2 : (vertSec ++ z :: edgeSec).count z = 1 := by
                rw [List.count_append, List.count_cons_self,
                  List.count_eq_zero.2 hz_not_vert, List.count_eq_zero.2 hz_not_edge]
              omega
            obtain ⟨h1, h2⟩ := huniq us v vertSec edgeSec hus_nz hz_not_vert heq'
            exact ⟨congrArg (z :: ·) h1, h2⟩
        rcases hZe : σ idZ2 with _ | ⟨a, restZ⟩
        · exact absurd hZe hZ_ne
        rcases hZ'e : σ idZ2' with _ | ⟨b, restZ'⟩
        · exact absurd hZ'e hZ'_ne
        simp only [hZe, List.head?_cons, Option.some.injEq] at hZ_head; subst hZ_head
        simp only [hZ'e, List.head?_cons, Option.some.injEq] at hZ'_head; subst hZ'_head
        have hsplit1 : (z :: restZ ++ evalBlocks σ (vertBlocks2 κ (idX2 κ pLen))) = z :: vertSec ∧
            restZ' ++ evalBlocks σ (edgeBlocks2 κ ps (idX2' κ pLen)) = edgeSec := by
          refine hz_split _ _ (by simp) ?_
          simpa [blks1, evalBlocks_append, evalBlocks_cons, evalBlocks_nil, hZe, hZ'e,
            List.append_assoc] using hsat1
        have hsplit2 : (z :: restZ' ++ evalBlocks σ (vertBlocks2 κ (idX2' κ pLen))) = z :: vertSec ∧
            restZ ++ evalBlocks σ (edgeBlocks2 κ ps (idX2 κ pLen)) = edgeSec := by
          refine hz_split _ _ (by simp) ?_
          simpa [blks2, evalBlocks_append, evalBlocks_cons, evalBlocks_nil, hZe, hZ'e,
            List.append_assoc] using hsat2
        have hrestZ : restZ = [] := by
          rcases hr : restZ with _ | ⟨c, cs⟩
          · rfl
          · exfalso
            have h1 := congrArg List.head? (List.cons.inj hsplit1.1).2
            have h2 := congrArg List.head? hsplit2.2
            simp [hr, vertSec, mkVertSec_eq, edgeSec, mkEdgeSec_eq] at h1 h2
            omega
        subst hrestZ
        have hvert_eq : evalBlocks σ (vertBlocks2 κ (idX2 κ pLen)) = vertSec :=
          (List.cons.inj hsplit1.1).2
        have hedge_eq : evalBlocks σ (edgeBlocks2 κ ps (idX2 κ pLen)) = edgeSec := by
          simpa using hsplit2.2
        have hX_ne : ∀ i < κ, ∀ j < κ, j ≠ i → σ (idX2 κ pLen i j) ≠ [] := by
          intro i hi j hj hji
          have hmem : idX2 κ pLen i j ∈ blks1 := by
            simp only [blks1, vertBlocks2, List.mem_append, List.mem_flatMap, List.mem_range,
              List.mem_map, List.mem_filter, decide_eq_true_eq]
            exact Or.inl (Or.inl (Or.inr (Or.inr ⟨i, hi, Or.inl ⟨j, ⟨hj, hji⟩, rfl⟩⟩)))
          exact hne _ (StringEquationsSystem.mem_blockVars_iff.2
            ⟨⟨target, blks1⟩, List.mem_cons_self, hmem⟩)
        have hX_inf_vert : ∀ i < κ,
            evalBlocks σ (((List.range κ).filter fun j ↦ decide (j ≠ i)).map (idX2 κ pLen i)) <:+:
              vertSec := by
          intro i hi
          obtain ⟨pre, suf, hsp⟩ := List.append_of_mem (List.mem_range.2 hi)
          have hinf_b : ((List.range κ).filter fun j ↦ decide (j ≠ i)).map (idX2 κ pLen i) <:+:
              vertBlocks2 κ (idX2 κ pLen) := by
            refine ⟨[idA2 0] ++ pre.flatMap (fun r ↦
                ((List.range κ).filter fun j ↦ decide (j ≠ r)).map (idX2 κ pLen r) ++
                  [idA2 (r + 1)]),
              [idA2 (i + 1)] ++ suf.flatMap (fun r ↦
                ((List.range κ).filter fun j ↦ decide (j ≠ r)).map (idX2 κ pLen r) ++
                  [idA2 (r + 1)]), ?_⟩
            simp [vertBlocks2, hsp, List.flatMap_append, List.flatMap_cons, List.append_assoc]
          obtain ⟨pb, sb, hbeq⟩ := hinf_b
          refine ⟨evalBlocks σ pb, evalBlocks σ sb, ?_⟩
          rw [← hvert_eq, ← hbeq, evalBlocks_append, evalBlocks_append]
        have hX_inf_edge : ∀ i j, i < j → j < κ →
            σ (idX2 κ pLen i j) ++ σ (idX2 κ pLen j i) <:+: edgeSec := by
          intro i j hij hj
          have hp : (i, j) ∈ ps := mem_orderedPairs_iff.2 ⟨hij.trans hj, hj, hij⟩
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hp
          have hmem_z : ((i, j), idx) ∈ ps.zipIdx := by
            have hmem' : ps.zipIdx[idx]'(by simp [hidx]) ∈ ps.zipIdx := List.getElem_mem _
            simpa [hget] using hmem'
          obtain ⟨pre, suf, hsp⟩ := List.append_of_mem hmem_z
          have hinf_b : [idX2 κ pLen i j, idX2 κ pLen j i] <:+: edgeBlocks2 κ ps (idX2 κ pLen) := by
            refine ⟨[idB2 κ 0] ++ pre.flatMap (fun (p, r) ↦
                [idX2 κ pLen p.1 p.2, idX2 κ pLen p.2 p.1, idB2 κ (r + 1)]),
              [idB2 κ (idx + 1)] ++ suf.flatMap (fun (p, r) ↦
                [idX2 κ pLen p.1 p.2, idX2 κ pLen p.2 p.1, idB2 κ (r + 1)]), ?_⟩
            simp [edgeBlocks2, hsp, List.flatMap_append, List.flatMap_cons, List.append_assoc]
          obtain ⟨pb, sb, hbeq⟩ := hinf_b
          refine ⟨evalBlocks σ pb, evalBlocks σ sb, ?_⟩
          rw [← hedge_eq, ← hbeq, evalBlocks_append, evalBlocks_append]
          simp [evalBlocks_eq_flatMap]
        have hX_single_inf : ∀ i < κ, ∀ j < κ, j ≠ i →
            σ (idX2 κ pLen i j) <:+: vertSec ∧ σ (idX2 κ pLen i j) <:+: edgeSec := by
          intro i hi j hj hji
          constructor
          · have hmem : idX2 κ pLen i j ∈
                ((List.range κ).filter fun r ↦ decide (r ≠ i)).map (idX2 κ pLen i) :=
              List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hj, decide_eq_true hji⟩, rfl⟩
            obtain ⟨pre, suf, hsp⟩ := List.append_of_mem hmem
            have h1 : σ (idX2 κ pLen i j) <:+:
                evalBlocks σ (((List.range κ).filter fun r ↦ decide (r ≠ i)).map (idX2 κ pLen i)) :=
              ⟨evalBlocks σ pre, evalBlocks σ suf, by
                rw [hsp, evalBlocks_append, evalBlocks_cons, List.append_assoc]⟩
            exact h1.trans (hX_inf_vert i hi)
          · rcases lt_trichotomy i j with hij | rfl | hlt
            · exact (List.prefix_append _ _).isInfix.trans (hX_inf_edge i j hij hj)
            · exact absurd rfl hji
            · exact (List.suffix_append _ _).isInfix.trans (hX_inf_edge j i hlt hi)
        have hX_lt_n : ∀ i < κ, ∀ j < κ, j ≠ i → ∀ a ∈ σ (idX2 κ pLen i j), a < n := by
          intro i hi j hj hji a ha
          obtain ⟨hv, he⟩ := hX_single_inf i hi j hj hji
          have hav : a ∈ vertSec := hv.subset ha
          have hae : a ∈ edgeSec := he.subset ha
          have h1 : a < 2 * n + 1 := by
            simp only [vertSec, mkVertSec_eq, List.mem_append, List.mem_singleton, List.mem_flatMap,
              List.mem_range, List.mem_replicate] at hav
            rcases hav with rfl | ⟨v, hvv, ⟨_, rfl⟩ | rfl⟩ <;> omega
          have h2 : a < n ∨ 2 * n + 1 ≤ a := by
            simp only [edgeSec, mkEdgeSec_eq, List.mem_append, List.mem_singleton,
              List.mem_flatMap] at hae
            rcases hae with rfl | ⟨⟨e, idx⟩, hmem, hm⟩
            · exact Or.inr le_rfl
            · obtain ⟨he1, he2, _⟩ := mem_cliqueOrderedEdges_iff.1 (mem_of_mem_zipIdx hmem)
              dsimp only at he1 he2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl <;> omega
          omega
        have hX_len1 : ∀ i < κ, ∀ j < κ, j ≠ i → (σ (idX2 κ pLen i j)).length = 1 := by
          intro i hi j hj hji
          have hne_ij := hX_ne i hi j hj hji
          obtain ⟨hv, he⟩ := hX_single_inf i hi j hj hji
          rcases h : σ (idX2 κ pLen i j) with _ | ⟨a, rest⟩
          · exact absurd h hne_ij
          · cases rest with
            | nil => rfl
            | cons b bs =>
              exfalso
              have h2inf : [a, b] <:+: σ (idX2 κ pLen i j) := ⟨[], bs, by simp [h]⟩
              have ha_lt : a < n := hX_lt_n i hi j hj hji a (by simp [h])
              have hb_lt : b < n := hX_lt_n i hi j hj hji b (by simp [h])
              have hab_eq : a = b := mkVertSec_infix_const (h2inf.trans hv)
                (fun c hc ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                               rcases hc with rfl | rfl <;> assumption)
                a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self)
              have hab_lt : a < b :=
                (mem_cliqueOrderedEdges_iff.1 (mkEdgeSec_infix_two_mem (h2inf.trans he)
                  (by omega) (by omega))).2.2.1
              omega
        have hgroup_const : ∀ i < κ, ∃ v < n, ∀ j < κ, j ≠ i → σ (idX2 κ pLen i j) = [v] := by
          intro i hi
          have hall_lt : ∀ a ∈ evalBlocks σ
              (((List.range κ).filter fun j ↦ decide (j ≠ i)).map (idX2 κ pLen i)), a < n := by
            intro a ha
            simp only [evalBlocks_eq_flatMap, List.mem_flatMap, List.mem_map, List.mem_filter,
              List.mem_range,
              decide_eq_true_eq] at ha
            obtain ⟨_, ⟨j, ⟨hj, hji⟩, rfl⟩, ha_mem⟩ := ha
            exact hX_lt_n i hi j hj hji a ha_mem
          have hconst := mkVertSec_infix_const (hX_inf_vert i hi) hall_lt
          have hex_j : ∃ j₀ < κ, j₀ ≠ i := by
            by_cases hi0 : i = 0
            · exact ⟨1, by omega, by omega⟩
            · exact ⟨0, by omega, by omega⟩
          obtain ⟨j₀, hj₀, hj₀i⟩ := hex_j
          obtain ⟨v, hv_eq⟩ : ∃ v, σ (idX2 κ pLen i j₀) = [v] := by
            have hl := hX_len1 i hi j₀ hj₀ hj₀i
            rcases h : σ (idX2 κ pLen i j₀) with _ | ⟨a, rest⟩
            · simp [h] at hl
            · cases rest with
              | nil => exact ⟨a, rfl⟩
              | cons _ _ => simp [h] at hl
          refine ⟨v, hX_lt_n i hi j₀ hj₀ hj₀i v (by simp [hv_eq]), fun j hj hji ↦ ?_⟩
          have hl := hX_len1 i hi j hj hji
          rcases h : σ (idX2 κ pLen i j) with _ | ⟨a, rest⟩
          · simp [h] at hl
          · cases rest with
            | cons _ _ => simp [h] at hl
            | nil =>
              have hmem_v : v ∈ evalBlocks σ
                  (((List.range κ).filter fun r ↦ decide (r ≠ i)).map (idX2 κ pLen i)) := by
                simp only [evalBlocks_eq_flatMap, List.mem_flatMap, List.mem_map, List.mem_filter,
                  List.mem_range, decide_eq_true_eq]
                exact ⟨idX2 κ pLen i j₀, ⟨j₀, ⟨hj₀, hj₀i⟩, rfl⟩, by simp [hv_eq]⟩
              have hmem_a : a ∈ evalBlocks σ
                  (((List.range κ).filter fun r ↦ decide (r ≠ i)).map (idX2 κ pLen i)) := by
                simp only [evalBlocks_eq_flatMap, List.mem_flatMap, List.mem_map, List.mem_filter,
                  List.mem_range, decide_eq_true_eq]
                exact ⟨idX2 κ pLen i j, ⟨j, ⟨hj, hji⟩, rfl⟩, by simp [h]⟩
              rw [hconst a hmem_a v hmem_v]
        classical
        choose! f hflt hfσ using hgroup_const
        refine ⟨f, hflt, fun i j hij hj ↦ ?_⟩
        have hinf := hX_inf_edge i j hij hj
        rw [hfσ i (hij.trans hj) j hj (by omega), hfσ j hj i (hij.trans hj) (by omega)] at hinf
        have hmem := mkEdgeSec_infix_two_mem hinf (by have := hflt i (hij.trans hj); omega)
          (by have := hflt j hj; omega)
        exact ⟨(mem_cliqueOrderedEdges_iff.1 hmem).2.2.1, hmem⟩

private theorem computableInPolyTime_cliqueTo2Eq :
    ComputableInPolyTime cliqueTo2Eq encCliqueInstance encStringEquations := by
  unfold cliqueTo2Eq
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
        let z := 2 * n + es.length + 2
        let target := [z] ++ mkVertSec n (κ - 1) ++ [z] ++ mkEdgeSec (2 * n + 1) es
        let blks1 := [idZ2] ++ vertBlocks2 κ (idX2 κ pLen) ++
          [idZ2'] ++ edgeBlocks2 κ ps (idX2' κ pLen)
        let blks2 := [idZ2'] ++ vertBlocks2 κ (idX2' κ pLen) ++
          [idZ2] ++ edgeBlocks2 κ ps (idX2 κ pLen)
        (⟨[⟨target, blks1⟩, ⟨target, blks2⟩]⟩ : StringEquationsSystem))
      encCliqueInstance encStringEquations := by
    have hps := computableInPolyTime_orderedPairs.comp hκ
    have hpLen := (ComputableInPolyTime.length_list _).comp hps
    have h2n := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hn)
    have h2n1 := ComputableInPolyTime.unary_add' h2n (ComputableInPolyTime.const 1)
    have hz := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' h2n ((ComputableInPolyTime.length_list _).comp hes))
      (ComputableInPolyTime.const 2)
    have hzList := ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hz)
      (ComputableInPolyTime.const [])
    have hvertSec : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          mkVertSec x.graph.distinctVertices.length (cliqueCappedM x - 1))
        encCliqueInstance (encList encNat) := by
      simp only [mkVertSec_eq]
      have h0 :=
        ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hn)
        (ComputableInPolyTime.const [])
      have hflat : ComputableInPolyTime
          (fun x : CliqueInstance ↦
            (List.range x.graph.distinctVertices.length).flatMap fun v ↦
              List.replicate (cliqueCappedM x - 1) v ++ [x.graph.distinctVertices.length + v + 1])
          encCliqueInstance (encList encNat) := by
        refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
        have hrep := ComputableInPolyTime.replicate
          (ComputableInPolyTime.unary_sub' (hκ.comp (.fst encCliqueInstance encUnary))
            (ComputableInPolyTime.const 1))
          (ComputableInPolyTime.unary_to_binary.comp (.snd encCliqueInstance encUnary))
        have hsep := ComputableInPolyTime.cons'
          (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_add' (hn.comp (.fst encCliqueInstance encUnary))
                (.snd encCliqueInstance encUnary))
              (ComputableInPolyTime.const 1)))
          (ComputableInPolyTime.const [])
        exact ComputableInPolyTime.listAppend' hrep hsep
      exact ComputableInPolyTime.listAppend' h0 hflat
    have hedgeSec : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          mkEdgeSec (2 * x.graph.distinctVertices.length + 1) (cliqueOrderedEdges x.graph))
        encCliqueInstance (encList encNat) := by
      simp only [mkEdgeSec_eq]
      have h0 :=
        ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp h2n1)
        (ComputableInPolyTime.const [])
      have hflat : ComputableInPolyTime
          (fun x : CliqueInstance ↦
            (cliqueOrderedEdges x.graph).zipIdx.flatMap fun (e, idx) ↦
              [e.1, e.2, 2 * x.graph.distinctVertices.length + 1 + idx + 1])
          encCliqueInstance (encList encNat) := by
        refine ComputableInPolyTime.flatMapWithInput
          ((ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp hes) ?_
        have he1 := ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.fst encUnary encUnary).comp
            ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
              (.snd encCliqueInstance _)))
        have he2 := ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd encUnary encUnary).comp
            ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
              (.snd encCliqueInstance _)))
        have hidx := (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp
          (.snd encCliqueInstance _)
        have hsep := ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' (h2n1.comp (.fst encCliqueInstance _)) hidx)
            (ComputableInPolyTime.const 1))
        exact ComputableInPolyTime.cons' he1
          (ComputableInPolyTime.cons' he2
            (ComputableInPolyTime.cons' hsep (ComputableInPolyTime.const [])))
      exact ComputableInPolyTime.listAppend' h0 hflat
    have htgt := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' hzList hvertSec) hzList) hedgeSec
    have hmkVert : ∀ (shift : ℕ → ℕ → ℕ),
        ComputableInPolyTime (fun z : ℕ × ℕ ↦ shift z.1 z.2)
          (encPair encUnary encUnary) encUnary →
        ComputableInPolyTime
          (fun x : CliqueInstance ↦
            vertBlocks2 (cliqueCappedM x)
              (fun i j ↦ shift (cliqueCappedM x) (orderedPairs (cliqueCappedM x)).length +
                (i * cliqueCappedM x + j)))
          encCliqueInstance (encList encNat) := by
      intro shift hshift
      unfold vertBlocks2
      have hA0 := ComputableInPolyTime.const (encIn := encCliqueInstance)
        (encOut := encList encNat) [idA2 0]
      have hflat : ComputableInPolyTime
          (fun x : CliqueInstance ↦
            (List.range (cliqueCappedM x)).flatMap fun i ↦
              ((List.range (cliqueCappedM x)).filter fun j ↦ decide (j ≠ i)).map
                (fun j ↦ shift (cliqueCappedM x) (orderedPairs (cliqueCappedM x)).length +
                  (i * cliqueCappedM x + j)) ++ [idA2 (i + 1)])
          encCliqueInstance (encList encNat) := by
        refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hκ) ?_
        let encCI := encPair encCliqueInstance encUnary
        have hκI := hκ.comp (.fst encCliqueInstance encUnary)
        have hiI : ComputableInPolyTime (fun z : CliqueInstance × ℕ ↦ z.2) encCI encUnary :=
          .snd encCliqueInstance encUnary
        have hfilt : ComputableInPolyTime
            (fun z : CliqueInstance × ℕ ↦
              (List.range (cliqueCappedM z.1)).filter fun j ↦ decide (j ≠ z.2))
            encCI (encList encUnary) := by
          refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hκI) ?_
          exact (ComputableInPolyTime.bool_not.comp
            (ComputableInPolyTime.decide_eq' (.snd encCI encUnary)
              (hiI.comp (.fst encCI encUnary)))).of_enc_eq fun _ ↦ rfl
        have hmap : ComputableInPolyTime
            (fun z : CliqueInstance × ℕ ↦
              ((List.range (cliqueCappedM z.1)).filter fun j ↦ decide (j ≠ z.2)).map
                (fun j ↦ shift (cliqueCappedM z.1) (orderedPairs (cliqueCappedM z.1)).length +
                  (z.2 * cliqueCappedM z.1 + j)))
            encCI (encList encNat) := by
          refine ComputableInPolyTime.mapWithInput hfilt ?_
          let encCIJ := encPair encCI encUnary
          have hκJ := hκI.comp (.fst encCI encUnary)
          have hpLenJ := (hpLen.comp (.fst encCliqueInstance encUnary)).comp (.fst encCI encUnary)
          have hiJ := hiI.comp (.fst encCI encUnary)
          have hjJ : ComputableInPolyTime
              (fun w : (CliqueInstance × ℕ) × ℕ ↦ w.2) encCIJ encUnary :=
            .snd encCI encUnary
          have hval := ComputableInPolyTime.unary_add' (hshift.comp (hκJ.prod hpLenJ))
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul.comp (hiJ.prod hκJ)) hjJ)
          exact ComputableInPolyTime.unary_to_binary.comp hval
        have hAi := ComputableInPolyTime.cons'
          (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2)
              (ComputableInPolyTime.unary_add' hiI (ComputableInPolyTime.const 1))))
          (ComputableInPolyTime.const [])
        exact ComputableInPolyTime.listAppend' hmap hAi
      exact ComputableInPolyTime.listAppend' hA0 hflat
    have hmkEdge : ∀ (shift : ℕ → ℕ → ℕ),
        ComputableInPolyTime (fun z : ℕ × ℕ ↦ shift z.1 z.2)
          (encPair encUnary encUnary) encUnary →
        ComputableInPolyTime
          (fun x : CliqueInstance ↦
            edgeBlocks2 (cliqueCappedM x) (orderedPairs (cliqueCappedM x))
              (fun i j ↦ shift (cliqueCappedM x) (orderedPairs (cliqueCappedM x)).length +
                (i * cliqueCappedM x + j)))
          encCliqueInstance (encList encNat) := by
      intro shift hshift
      unfold edgeBlocks2
      have hB0 := ComputableInPolyTime.cons'
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' hκ (ComputableInPolyTime.const 3))
            (ComputableInPolyTime.const 0)))
        (ComputableInPolyTime.const [])
      have hflat : ComputableInPolyTime
          (fun x : CliqueInstance ↦
            (orderedPairs (cliqueCappedM x)).zipIdx.flatMap fun (p, idx) ↦
              [shift (cliqueCappedM x) (orderedPairs (cliqueCappedM x)).length +
                  (p.1 * cliqueCappedM x + p.2),
               shift (cliqueCappedM x) (orderedPairs (cliqueCappedM x)).length +
                  (p.2 * cliqueCappedM x + p.1),
               idB2 (cliqueCappedM x) (idx + 1)])
          encCliqueInstance (encList encNat) := by
        refine ComputableInPolyTime.flatMapWithInput
          ((ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp hps) ?_
        let encZ := encPair (encPair encUnary encUnary) encUnary
        have hκZ := hκ.comp (.fst encCliqueInstance encZ)
        have hpLenZ := hpLen.comp (.fst encCliqueInstance encZ)
        have hshZ := hshift.comp (hκZ.prod hpLenZ)
        have hp1 := (ComputableInPolyTime.fst encUnary encUnary).comp
          ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
            (.snd encCliqueInstance encZ))
        have hp2 := (ComputableInPolyTime.snd encUnary encUnary).comp
          ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
            (.snd encCliqueInstance encZ))
        have hidx := (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp
          (.snd encCliqueInstance encZ)
        have hv1 := ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' hshZ
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul.comp (hp1.prod hκZ)) hp2))
        have hv2 := ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' hshZ
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul.comp (hp2.prod hκZ)) hp1))
        have hbi := ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' hκZ (ComputableInPolyTime.const 3))
            (ComputableInPolyTime.unary_add' hidx (ComputableInPolyTime.const 1)))
        exact ComputableInPolyTime.cons' hv1
          (ComputableInPolyTime.cons' hv2
            (ComputableInPolyTime.cons' hbi (ComputableInPolyTime.const [])))
      exact ComputableInPolyTime.listAppend' hB0 hflat
    have hsh1 : ComputableInPolyTime (fun z : ℕ × ℕ ↦ z.1 + z.2 + 4)
        (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (.fst encUnary encUnary) (.snd encUnary encUnary))
        (ComputableInPolyTime.const 4)
    have hsh2 : ComputableInPolyTime (fun z : ℕ × ℕ ↦ z.1 + z.2 + 4 + z.1 * z.1)
        (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.unary_add' hsh1
        (ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.fst encUnary encUnary).prod (.fst encUnary encUnary)))
    have hv1 := hmkVert (fun κ pLen ↦ κ + pLen + 4) hsh1
    have hv2 := hmkVert (fun κ pLen ↦ κ + pLen + 4 + κ * κ) hsh2
    have he1 := hmkEdge (fun κ pLen ↦ κ + pLen + 4 + κ * κ) hsh2
    have he2 := hmkEdge (fun κ pLen ↦ κ + pLen + 4) hsh1
    have hblks1 := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' (ComputableInPolyTime.const [idZ2]) hv1)
        (ComputableInPolyTime.const [idZ2'])) he1
    have hblks2 := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' (ComputableInPolyTime.const [idZ2']) hv2)
        (ComputableInPolyTime.const [idZ2])) he2
    exact computableInPolyTime_sys_mk
      (ComputableInPolyTime.cons' (computableInPolyTime_eq_mk htgt hblks1)
        (ComputableInPolyTime.cons' (computableInPolyTime_eq_mk htgt hblks2)
          (ComputableInPolyTime.const [])))
  exact ComputableInPolyTime.ite' hsmall
    (ComputableInPolyTime.ite' computableInPolyTime_cliqueSmallDecide
      (ComputableInPolyTime.const yes2Eq) (ComputableInPolyTime.const no2Eq))
    (ComputableInPolyTime.ite' hbad (ComputableInPolyTime.const no2Eq) hmain)

/-- **Theorem 6 (`prop:W-hard-2eq`, `arXiv:2104.14171`, §4)**:
`StringEquations` with `r = 2` duplicate-free equations and a unique target is `W[1]`-hard for
parameter `c` (`maxEqSize`), and hence also for parameter `k` (`numBlocks`). -/
theorem thm_6_StringEquations_r2_dupFree_uniqueTarget_wOneHard :
    WHard 1 (encRestricted encStringEquations fun sys ↦
        sys.numEquations = 2 ∧ sys.IsDuplicateFree ∧ sys.HasUniqueTarget)
      (fun sys ↦ sys.1.maxEqSize) {sys | sys.1 ∈ StringEquations} ∧
    WHard 1 encStringEquations StringEquationsSystem.maxEqSize
      {sys | sys.numEquations = 2 ∧ sys.IsDuplicateFree ∧ sys.HasUniqueTarget ∧
        sys ∈ StringEquations} ∧
    WHard 1 encStringEquations StringEquationsSystem.maxEqSize StringEquations ∧
    WHard 1 (encRestricted encStringEquations fun sys ↦
        sys.numEquations = 2 ∧ sys.IsDuplicateFree ∧ sys.HasUniqueTarget)
      (fun sys ↦ sys.1.numBlocks) {sys | sys.1 ∈ StringEquations} := by
  have hred : FPTReducible encCliqueInstance
      (encRestricted encStringEquations fun sys ↦
        sys.numEquations = 2 ∧ sys.IsDuplicateFree ∧ sys.HasUniqueTarget)
      (·.m) (fun sys ↦ sys.1.maxEqSize) Clique {sys | sys.1 ∈ StringEquations} :=
    FPTReducible.of_computableInPolyTime
      (computableInPolyTime_restricted_mk
        (fun x ↦ ⟨(cliqueTo2Eq_props x).1, (cliqueTo2Eq_props x).2.1,
          (cliqueTo2Eq_props x).2.2.1⟩)
        computableInPolyTime_cliqueTo2Eq)
      (h := fun κ ↦ 4 * κ * κ + κ + 5)
      (fun x ↦ (cliqueTo2Eq_props x).2.2.2)
      cliqueTo2Eq_mem_iff
  have hres : WHard 1 (encRestricted encStringEquations fun sys ↦
        sys.numEquations = 2 ∧ sys.IsDuplicateFree ∧ sys.HasUniqueTarget)
      (fun sys ↦ sys.1.maxEqSize) {sys | sys.1 ∈ StringEquations} :=
    Clique_wHard.trans hred
  obtain ⟨hsub, hamb⟩ := wHard_ambient_of_restricted
    (κB := StringEquationsSystem.maxEqSize) hres
  have hk : WHard 1 (encRestricted encStringEquations fun sys ↦
        sys.numEquations = 2 ∧ sys.IsDuplicateFree ∧ sys.HasUniqueTarget)
      (fun sys ↦ sys.1.numBlocks) {sys | sys.1 ∈ StringEquations} :=
    hres.trans (FPTReducible.of_computableInPolyTime ComputableInPolyTime.id'
      (h := fun c ↦ 2 * c) (fun sys ↦ by
        have hle := sys.1.numBlocks_le_mul
        rw [sys.2.1] at hle
        exact hle) fun _ ↦ Iff.rfl)
  refine ⟨hres, ?_, hamb, hk⟩
  simpa only [and_assoc] using hsub

/-- Non-vacuity witness for Theorems 5 and 6: the triangle `K₃` produces non-degenerate
satisfiable instances in both restricted fragments (`r = 1` and `r = 2` duplicate-free unique
target). -/
theorem thm_5_6_nonvacuous :
    (∃ sys : StringEquationsSystem,
        sys.numEquations = 1 ∧ 3 ≤ sys.numBlocks ∧ sys ∈ StringEquations) ∧
      (∃ sys : StringEquationsSystem,
        sys.numEquations = 2 ∧ sys.IsDuplicateFree ∧ sys.HasUniqueTarget ∧
          3 ≤ sys.numBlocks ∧ sys ∈ StringEquations) := by
  let K3 : CliqueInstance := ⟨⟨[0, 1, 2], [(0, 1), (0, 2), (1, 2)]⟩, 3⟩
  have hK3 : K3 ∈ Clique := by
    rw [mem_Clique_iff]
    refine ⟨{0, 1, 2}, fun v hv ↦ by simp [K3] at hv ⊢; omega, ?_, by decide⟩
    intro u hu v hv huv
    rw [Graph.toSimpleGraph_adj]
    simp only [K3, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at hu hv ⊢
    omega
  refine ⟨⟨cliqueTo1Eq K3, (cliqueTo1Eq_props K3).1, ?_, (cliqueTo1Eq_mem_iff K3).1 hK3⟩,
    ⟨cliqueTo2Eq K3, (cliqueTo2Eq_props K3).1, (cliqueTo2Eq_props K3).2.1,
      (cliqueTo2Eq_props K3).2.2.1, ?_, (cliqueTo2Eq_mem_iff K3).1 hK3⟩⟩
  · decide
  · decide

end Papers.arxiv_2104_14171
