module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Arnold, Christian Kondor,
   "Topological invariants of sorting networks", arXiv:2104.12715,
   https://arxiv.org/abs/2104.12715, DOI: https://doi.org/10.2140/involve.2022.15.39. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12715.AlgebraicBraids
public import Papers.arxiv_2104_12715.CommutationWords

/-!
# Counting and Expectation for Algebraic Sorting Braids (`arXiv:2104.12715`, Section 5.1)

This module continues `Papers.arxiv_2104_12715.AlgebraicBraids` with the global counting and
expectation theorems of Section 5.1 of Arnold and Kondor
(*Topological invariants of sorting networks*, `arXiv:2104.12715`):

1. `transitiveSignature`, `asbWord_transitiveSignature_eq_one`: the `n!` transitive signatures
   arising from `inversionSignVec p` give trivial algebraic sorting braids `A(S, σ) = 1`.
2. **Theorem 4 (`asbWord_eq_one_iff_mem_range_transitiveSignature`,
   `card_trivial_asbWord_signatures`)**: out of all `2^N` signatures of `S`, there are
   **exactly `n!`** signatures providing a trivial algebraic sorting braid, namely the transitive
   signatures `transitiveSignature hS p`.
3. **Expected magnitude (`milnorThreeWeight`, `expected_abs_milnorThree_asb`)**: over all `2^N`
   signatures on `S`, `𝔼 |μ_3(A(S))| = (1 / 4) * Nat.choose n 3`.
-/

@[expose] public section

namespace Papers.arxiv_2104_12715

open TauCeti TauCeti.BraidGroup

section AlgebraicSortingBraidsCount

/-- The transitive signature on `S` induced by a permutation `p : Equiv.Perm (Fin n)`
(Definition 2 & Section 5.1). -/
def transitiveSignature {n : ℕ} {S : List (Fin (n - 1))} (_hS : IsSortingNetwork n S)
    (p : Equiv.Perm (Fin n)) : Fin S.length → Sign :=
  fun k ↦ inversionSignVec p ⟨crossingPair S k, crossingPair_lt S k⟩

@[simp]
theorem transitiveSignature_apply {n : ℕ} {S : List (Fin (n - 1))} (hS : IsSortingNetwork n S)
    (p : Equiv.Perm (Fin n)) (k : Fin S.length) :
    transitiveSignature hS p k = inversionSignVec p ⟨crossingPair S k, crossingPair_lt S k⟩ := rfl

theorem transitiveSignature_injective {n : ℕ} {S : List (Fin (n - 1))}
    (hS : IsSortingNetwork n S) :
    Function.Injective (transitiveSignature hS) := by
  intro p q hpq
  apply inversionSignVec_injective n
  ext ⟨⟨a, b⟩, hab⟩
  have h := congrFun hpq (firstCrossing hS a b hab)
  simp only [transitiveSignature, crossingPair_firstCrossing] at h
  exact h

theorem card_range_transitiveSignature {n : ℕ} {S : List (Fin (n - 1))}
    (hS : IsSortingNetwork n S) :
    (Finset.univ.image (transitiveSignature hS)).card = n.factorial := by
  rw [Finset.card_image_of_injective _ (transitiveSignature_injective hS), Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]

private lemma swap_braid {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Equiv.swap a b * Equiv.swap b c * Equiv.swap a b =
      Equiv.swap b c * Equiv.swap a b * Equiv.swap b c := by
  ext y
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> simp_all

private lemma strand_ne_strandSucc {n : ℕ} (i : Fin (n - 1)) :
    strand i ≠ strandSucc i := by
  intro h
  have hv' : (strand i).1 = (strandSucc i).1 := congrArg Fin.val h
  rw [val_strand, val_strandSucc] at hv'
  omega

private lemma strand_ne_strand_of_ne {n : ℕ} {i j : Fin (n - 1)} (hij : i ≠ j) :
    strand i ≠ strand j := by
  intro h
  have hv' : (strand i).1 = (strand j).1 := congrArg Fin.val h
  rw [val_strand, val_strand] at hv'
  exact hij (Fin.ext hv')

private lemma signedBraidWord_transitiveSignature_braid3 {n : ℕ}
    (pre suf : List (Fin (n - 1))) {i j : Fin (n - 1)}
    (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)
    (hu : IsSortingNetwork n (pre ++ [i, j, i] ++ suf))
    (hv : IsSortingNetwork n (pre ++ [j, i, j] ++ suf))
    (p : Equiv.Perm (Fin n)) :
    signedBraidWord (pre ++ [i, j, i] ++ suf) (transitiveSignature hu p) =
      signedBraidWord (pre ++ [j, i, j] ++ suf) (transitiveSignature hv p) := by
  have hij : i ≠ j := by intro h; subst h; omega
  let c := config (pre ++ [i, j, i] ++ suf) pre.length
  have hc_pre : wordPerm pre = c := by
    dsimp only [c]
    rw [config_def, List.append_assoc, List.take_append_of_le_length le_rfl, List.take_length]
  have hc_eq : config (pre ++ [j, i, j] ++ suf) pre.length = c := by
    rw [config_def, List.append_assoc, List.take_append_of_le_length le_rfl, List.take_length,
      hc_pre]
  have hsi_eq : strandSucc i = strand j ∨ strandSucc j = strand i := by
    rcases hadj with h1 | h2
    · left; apply Fin.ext; rw [val_strandSucc, val_strand]; exact h1
    · right; apply Fin.ext; rw [val_strandSucc, val_strand]; exact h2
  have hcross_u0 : crossingPair (pre ++ [i, j, i] ++ suf) ⟨pre.length, by simp⟩ =
      (c (strand i), c (strandSucc i)) := by
    rw [crossingPair_eq_of_isSortingNetwork hu]
    have hget : (pre ++ [i, j, i] ++ suf)[pre.length]'(by simp) = i := by
      rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
      simp
    dsimp only
    rw [Fin.getElem_fin, hget]
  have hcross_u1 : crossingPair (pre ++ [i, j, i] ++ suf) ⟨pre.length + 1, by simp⟩ =
      ((c * transposition i) (strand j), (c * transposition i) (strandSucc j)) := by
    rw [crossingPair_eq_of_isSortingNetwork hu]
    have hcfg1 : config (pre ++ [i, j, i] ++ suf) (pre.length + 1) = c * transposition i := by
      have htake : (pre ++ [i, j, i] ++ suf).take (pre.length + 1) = pre ++ [i] := by
        rw [List.append_assoc, List.take_append]
        simp
      rw [config_def, htake, wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one, hc_pre]
    dsimp only
    rw [Fin.getElem_fin, hcfg1]
    have hget : (pre ++ [i, j, i] ++ suf)[pre.length + 1]'(by simp) = j := by
      rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
      simp
    rw [hget]
  have hcross_u2 : crossingPair (pre ++ [i, j, i] ++ suf) ⟨pre.length + 2, by simp⟩ =
      ((c * transposition i * transposition j) (strand i),
        (c * transposition i * transposition j) (strandSucc i)) := by
    rw [crossingPair_eq_of_isSortingNetwork hu]
    have hcfg2 : config (pre ++ [i, j, i] ++ suf) (pre.length + 2) =
        c * transposition i * transposition j := by
      have htake : (pre ++ [i, j, i] ++ suf).take (pre.length + 2) = pre ++ [i, j] := by
        rw [List.append_assoc, List.take_append]
        simp
      rw [config_def, htake, wordPerm_append, wordPerm_cons, wordPerm_cons, wordPerm_nil, mul_one,
        mul_assoc, hc_pre]
    dsimp only
    rw [Fin.getElem_fin, hcfg2]
    have hget : (pre ++ [i, j, i] ++ suf)[pre.length + 2]'(by simp) = i := by
      rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
      simp
    rw [hget]
  have hcross_v0 : crossingPair (pre ++ [j, i, j] ++ suf) ⟨pre.length, by simp⟩ =
      (c (strand j), c (strandSucc j)) := by
    rw [crossingPair_eq_of_isSortingNetwork hv]
    dsimp only
    rw [Fin.getElem_fin, hc_eq]
    have hget : (pre ++ [j, i, j] ++ suf)[pre.length]'(by simp) = j := by
      rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
      simp
    rw [hget]
  have hcross_v1 : crossingPair (pre ++ [j, i, j] ++ suf) ⟨pre.length + 1, by simp⟩ =
      ((c * transposition j) (strand i), (c * transposition j) (strandSucc i)) := by
    rw [crossingPair_eq_of_isSortingNetwork hv]
    have hcfg1 : config (pre ++ [j, i, j] ++ suf) (pre.length + 1) = c * transposition j := by
      have htake : (pre ++ [j, i, j] ++ suf).take (pre.length + 1) = pre ++ [j] := by
        rw [List.append_assoc, List.take_append]
        simp
      rw [config_def, htake, wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one, hc_pre]
    dsimp only
    rw [Fin.getElem_fin, hcfg1]
    have hget : (pre ++ [j, i, j] ++ suf)[pre.length + 1]'(by simp) = i := by
      rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
      simp
    rw [hget]
  have hcross_v2 : crossingPair (pre ++ [j, i, j] ++ suf) ⟨pre.length + 2, by simp⟩ =
      ((c * transposition j * transposition i) (strand j),
        (c * transposition j * transposition i) (strandSucc j)) := by
    rw [crossingPair_eq_of_isSortingNetwork hv]
    have hcfg2 : config (pre ++ [j, i, j] ++ suf) (pre.length + 2) =
        c * transposition j * transposition i := by
      have htake : (pre ++ [j, i, j] ++ suf).take (pre.length + 2) = pre ++ [j, i] := by
        rw [List.append_assoc, List.take_append]
        simp
      rw [config_def, htake, wordPerm_append, wordPerm_cons, wordPerm_cons, wordPerm_nil, mul_one,
        mul_assoc, hc_pre]
    dsimp only
    rw [Fin.getElem_fin, hcfg2]
    have hget : (pre ++ [j, i, j] ++ suf)[pre.length + 2]'(by simp) = j := by
      rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
      simp
    rw [hget]
  have hbraid_t : transposition i * transposition j * transposition i =
      transposition j * transposition i * transposition j := by
    simp only [transposition_eq_swap]
    rcases hsi_eq with h1 | h2
    · have had : strand i ≠ strandSucc j := by
        have hv := congrArg Fin.val h1; rw [val_strandSucc, val_strand] at hv
        intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this; omega
      rw [h1]
      exact swap_braid (strand_ne_strand_of_ne hij) (strand_ne_strandSucc j) had
    · have had : strand j ≠ strandSucc i := by
        have hv := congrArg Fin.val h2; rw [val_strandSucc, val_strand] at hv
        intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this; omega
      rw [h2]
      exact (swap_braid (strand_ne_strand_of_ne hij.symm) (strand_ne_strandSucc i) had).symm
  rw [signedBraidWord_append, signedBraidWord_append, signedBraidWord_append,
    signedBraidWord_append]
  congr 1
  · congr 1
    · congr 1
      ext m
      have hcfg_pre : config (pre ++ [i, j, i] ++ suf) m.1 =
          config (pre ++ [j, i, j] ++ suf) m.1 := by
        have hle1 : m.1 ≤ (pre ++ [i, j, i]).length := by simp; omega
        have hle2 : m.1 ≤ (pre ++ [j, i, j]).length := by simp; omega
        simp only [config_def, List.take_append_of_le_length hle1,
          List.take_append_of_le_length hle2, List.take_append_of_le_length (Nat.le_of_lt m.2)]
      have hget : (pre ++ [i, j, i] ++ suf)[m.1]'(Nat.lt_of_lt_of_le m.2 (by simp)) =
          (pre ++ [j, i, j] ++ suf)[m.1]'(Nat.lt_of_lt_of_le m.2 (by simp)) := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left m.2,
          List.getElem_append_left (by simp; omega), List.getElem_append_left m.2]
      simp only [transitiveSignature, crossingPair_def, hcfg_pre, Fin.getElem_fin, hget]
    · have hsbw3 : ∀ (a b c : Fin (n - 1)) (τ : Fin [a, b, c].length → Sign),
          signedBraidWord [a, b, c] τ =
            sigma a ^ (τ ⟨0, by simp⟩).toInt *
              sigma b ^ (τ ⟨1, by simp⟩).toInt *
              sigma c ^ (τ ⟨2, by simp⟩).toInt := by
        intro a b c τ
        simp [signedBraidWord_def, List.finRange_succ, List.finRange_zero, mul_assoc]
      rw [hsbw3, hsbw3]
      have hpair_eq :
          crossingPair (pre ++ [j, i, j] ++ suf) ⟨pre.length, by simp⟩ =
            crossingPair (pre ++ [i, j, i] ++ suf) ⟨pre.length + 2, by simp⟩ ∧
          crossingPair (pre ++ [j, i, j] ++ suf) ⟨pre.length + 1, by simp⟩ =
            crossingPair (pre ++ [i, j, i] ++ suf) ⟨pre.length + 1, by simp⟩ ∧
          crossingPair (pre ++ [j, i, j] ++ suf) ⟨pre.length + 2, by simp⟩ =
            crossingPair (pre ++ [i, j, i] ++ suf) ⟨pre.length, by simp⟩ := by
        rw [hcross_u0, hcross_u1, hcross_u2, hcross_v0, hcross_v1, hcross_v2]
        simp only [Equiv.Perm.mul_apply, transposition_eq_swap]
        rcases hsi_eq with h1 | h2
        · have hab : strand i ≠ strand j := strand_ne_strand_of_ne hij
          have hbd : strand j ≠ strandSucc j := strand_ne_strandSucc j
          have had : strand i ≠ strandSucc j := by
            have hv := congrArg Fin.val h1; rw [val_strandSucc, val_strand] at hv
            intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this; omega
          rw [h1, Equiv.swap_apply_right (strand i) (strand j),
            Equiv.swap_apply_of_ne_of_ne hab had,
            Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
            Equiv.swap_apply_left (strand j) (strandSucc j),
            Equiv.swap_apply_left (strand i) (strand j),
            Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
            Equiv.swap_apply_right (strand j) (strandSucc j)]
          exact ⟨rfl, rfl, rfl⟩
        · have hab : strand j ≠ strand i := strand_ne_strand_of_ne hij.symm
          have hbd : strand i ≠ strandSucc i := strand_ne_strandSucc i
          have had : strand j ≠ strandSucc i := by
            have hv := congrArg Fin.val h2; rw [val_strandSucc, val_strand] at hv
            intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this; omega
          rw [h2, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
            Equiv.swap_apply_left (strand i) (strandSucc i),
            Equiv.swap_apply_right (strand j) (strand i),
            Equiv.swap_apply_of_ne_of_ne hab had,
            Equiv.swap_apply_right (strand i) (strandSucc i),
            Equiv.swap_apply_left (strand j) (strand i),
            Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
          exact ⟨rfl, rfl, rfl⟩
      set s₁ := transitiveSignature hu p ⟨pre.length, by simp⟩
      set s₂ := transitiveSignature hu p ⟨pre.length + 1, by simp⟩
      set s₃ := transitiveSignature hu p ⟨pre.length + 2, by simp⟩
      have hv0 : transitiveSignature hv p
          ⟨(⟨pre.length + (⟨0, by simp⟩ : Fin [j, i, j].length).1, by simp⟩ :
            Fin ((pre ++ [j, i, j]) ++ suf).length).1, by simp⟩ = s₃ := by
        simp only [transitiveSignature, s₃]; congr 1; exact Subtype.ext hpair_eq.1
      have hv1 : transitiveSignature hv p
          ⟨(⟨pre.length + (⟨1, by simp⟩ : Fin [j, i, j].length).1, by simp⟩ :
            Fin ((pre ++ [j, i, j]) ++ suf).length).1, by simp⟩ = s₂ := by
        simp only [transitiveSignature, s₂]; congr 1; exact Subtype.ext hpair_eq.2.1
      have hv2 : transitiveSignature hv p
          ⟨(⟨pre.length + (⟨2, by simp⟩ : Fin [j, i, j].length).1, by simp⟩ :
            Fin ((pre ++ [j, i, j]) ++ suf).length).1, by simp⟩ = s₁ := by
        simp only [transitiveSignature, s₁]; congr 1; exact Subtype.ext hpair_eq.2.2
      have hidx_u0 :
          (⟨pre.length + (⟨0, by simp⟩ : Fin [i, j, i].length).1, by simp⟩ :
            Fin (pre ++ [i, j, i] ++ suf).length) = ⟨pre.length, by simp⟩ := rfl
      simp only [hidx_u0, hv0, hv1, hv2]
      have hnot_alt1 : ¬ (s₁ = .pos ∧ s₂ = .neg ∧ s₃ = .pos) := by
        rintro ⟨h1, h2, h3⟩
        dsimp only [s₁, s₂, s₃, transitiveSignature] at h1 h2 h3
        simp only [hcross_u0] at h1
        simp only [hcross_u1] at h2
        simp only [hcross_u2] at h3
        simp only [inversionSignVec_def, Equiv.Perm.mul_apply, transposition_eq_swap] at h1 h2 h3
        rcases hsi_eq with hs_eq | hs_eq
        · have hab : strand i ≠ strand j := strand_ne_strand_of_ne hij
          have hbd : strand j ≠ strandSucc j := strand_ne_strandSucc j
          have had : strand i ≠ strandSucc j := by
            have hv := congrArg Fin.val hs_eq; rw [val_strandSucc, val_strand] at hv
            intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this; omega
          simp only [hs_eq] at h1 h2 h3
          rw [Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
            Equiv.swap_apply_right (strand i) (strand j)] at h2
          rw [Equiv.swap_apply_left (strand j) (strandSucc j),
            Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
            Equiv.swap_apply_of_ne_of_ne hab had,
            Equiv.swap_apply_left (strand i) (strand j)] at h3
          split_ifs at h1 h2 h3
          omega
        · have hab : strand j ≠ strand i := strand_ne_strand_of_ne hij.symm
          have hbd : strand i ≠ strandSucc i := strand_ne_strandSucc i
          have had : strand j ≠ strandSucc i := by
            have hv := congrArg Fin.val hs_eq; rw [val_strandSucc, val_strand] at hv
            intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this; omega
          simp only [hs_eq] at h1 h2 h3
          rw [Equiv.swap_apply_left (strand i) (strandSucc i),
            Equiv.swap_apply_of_ne_of_ne hab had] at h2
          rw [Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
            Equiv.swap_apply_right (strand i) (strandSucc i),
            Equiv.swap_apply_right (strand j) (strand i),
            Equiv.swap_apply_of_ne_of_ne hab had] at h3
          split_ifs at h1 h2 h3
          omega
      have hnot_alt2 : ¬ (s₁ = .neg ∧ s₂ = .pos ∧ s₃ = .neg) := by
        rintro ⟨h1, h2, h3⟩
        dsimp only [s₁, s₂, s₃, transitiveSignature] at h1 h2 h3
        simp only [hcross_u0] at h1
        simp only [hcross_u1] at h2
        simp only [hcross_u2] at h3
        simp only [inversionSignVec_def, Equiv.Perm.mul_apply, transposition_eq_swap] at h1 h2 h3
        rcases hsi_eq with hs_eq | hs_eq
        · have hab : strand i ≠ strand j := strand_ne_strand_of_ne hij
          have hbd : strand j ≠ strandSucc j := strand_ne_strandSucc j
          have had : strand i ≠ strandSucc j := by
            have hv := congrArg Fin.val hs_eq; rw [val_strandSucc, val_strand] at hv
            intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this; omega
          simp only [hs_eq] at h1 h2 h3
          rw [Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
            Equiv.swap_apply_right (strand i) (strand j)] at h2
          rw [Equiv.swap_apply_left (strand j) (strandSucc j),
            Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
            Equiv.swap_apply_of_ne_of_ne hab had,
            Equiv.swap_apply_left (strand i) (strand j)] at h3
          split_ifs at h1 h2 h3
          omega
        · have hab : strand j ≠ strand i := strand_ne_strand_of_ne hij.symm
          have hbd : strand i ≠ strandSucc i := strand_ne_strandSucc i
          have had : strand j ≠ strandSucc i := by
            have hv := congrArg Fin.val hs_eq; rw [val_strandSucc, val_strand] at hv
            intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this; omega
          simp only [hs_eq] at h1 h2 h3
          rw [Equiv.swap_apply_left (strand i) (strandSucc i),
            Equiv.swap_apply_of_ne_of_ne hab had] at h2
          rw [Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
            Equiv.swap_apply_right (strand i) (strandSucc i),
            Equiv.swap_apply_right (strand j) (strand i),
            Equiv.swap_apply_of_ne_of_ne hab had] at h3
          split_ifs at h1 h2 h3
          omega
      exact sigma_signed_braid_of_not_alt hadj s₁ s₂ s₃ hnot_alt1 hnot_alt2
  · congr 1
    ext m
    have hcfg_suf : config (pre ++ [i, j, i] ++ suf) ((pre ++ [i, j, i]).length + m.1) =
        config (pre ++ [j, i, j] ++ suf) ((pre ++ [j, i, j]).length + m.1) := by
      have h1 : (pre ++ [i, j, i] ++ suf).take ((pre ++ [i, j, i]).length + m.1) =
          (pre ++ [i, j, i]) ++ suf.take m.1 := by
        rw [List.take_append]
        simp [List.take_of_length_le]
      have h2 : (pre ++ [j, i, j] ++ suf).take ((pre ++ [j, i, j]).length + m.1) =
          (pre ++ [j, i, j]) ++ suf.take m.1 := by
        rw [List.take_append]
        simp [List.take_of_length_le]
      rw [config_def, config_def, h1, h2, wordPerm_append, wordPerm_append, wordPerm_append,
        wordPerm_append]
      congr 1
      simp only [wordPerm_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        ← mul_assoc, hbraid_t]
    have hget_suf : (pre ++ [i, j, i] ++ suf)[(pre ++ [i, j, i]).length + m.1]'(by simp; omega) =
        (pre ++ [j, i, j] ++ suf)[(pre ++ [j, i, j]).length + m.1]'(by simp; omega) := by
      rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
      simp
    simp only [transitiveSignature, crossingPair_def, hcfg_suf, Fin.getElem_fin, hget_suf]

private lemma signedBraidWord_transitiveSignature_comm2 {n : ℕ}
    (pre suf : List (Fin (n - 1))) {i j : Fin (n - 1)}
    (hdiff : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i)
    (hu : IsSortingNetwork n (pre ++ [i, j] ++ suf))
    (hv : IsSortingNetwork n (pre ++ [j, i] ++ suf))
    (p : Equiv.Perm (Fin n)) :
    signedBraidWord (pre ++ [i, j] ++ suf) (transitiveSignature hu p) =
      signedBraidWord (pre ++ [j, i] ++ suf) (transitiveSignature hv p) := by
  have hcomm : IsCommutationStep (pre ++ [i, j] ++ suf) (pre ++ [j, i] ++ suf) :=
    IsCommutationStep.swap pre suf i j hdiff
  rcases exists_commutation_perm (Relation.ReflTransGen.single hcomm) with ⟨e, _, hb, hc⟩
  have hts : transitiveSignature hv p = transitiveSignature hu p ∘ e := by
    ext k
    simp only [transitiveSignature, Function.comp_apply, hc k]
  exact (hb (transitiveSignature hu p)).trans (by rw [hts])

private lemma signedBraidWord_transitiveSignature_of_isBraidMoveAt {n : ℕ}
    {i j : Fin (n - 1)} {u v : List (Fin (n - 1))}
    (hu : IsSortingNetwork n u) (hv : IsSortingNetwork n v)
    (h : CoxeterSystem.IsBraidMoveAt (CoxeterMatrix.A (n - 1)) i j u v)
    (p : Equiv.Perm (Fin n)) :
    signedBraidWord u (transitiveSignature hu p) =
      signedBraidWord v (transitiveSignature hv p) := by
  rw [CoxeterSystem.isBraidMoveAt_iff] at h
  rcases h with ⟨pre, suf, hij, _, hu_eq, hv_eq⟩
  have hne : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
  have hji : j ≠ i := hij.symm
  by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  · have hM1 : CoxeterMatrix.A (n - 1) i j = 3 := by
      simp only [CoxeterMatrix.A, Matrix.of_apply, hij, ↓reduceIte]
      split_ifs <;> omega
    have hM2 : CoxeterMatrix.A (n - 1) j i = 3 := by
      simp only [CoxeterMatrix.A, Matrix.of_apply, hji, ↓reduceIte]
      split_ifs; omega
    have hlbw1 : CoxeterSystem.leftBraidWord (CoxeterMatrix.A (n - 1)) i j = [i, j, i] := by
      rw [CoxeterSystem.leftBraidWord_def, hM1,
        CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_succ,
        CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_zero]
    have hlbw2 : CoxeterSystem.leftBraidWord (CoxeterMatrix.A (n - 1)) j i = [j, i, j] := by
      rw [CoxeterSystem.leftBraidWord_def, hM2,
        CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_succ,
        CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_zero]
    rw [hlbw1] at hu_eq
    rw [hlbw2] at hv_eq
    subst hu_eq
    subst hv_eq
    exact signedBraidWord_transitiveSignature_braid3 pre suf hadj hu hv p
  · have hdiff : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
    have hM1 : CoxeterMatrix.A (n - 1) i j = 2 := by
      simp only [CoxeterMatrix.A, Matrix.of_apply, hij, ↓reduceIte]
      split_ifs <;> omega
    have hM2 : CoxeterMatrix.A (n - 1) j i = 2 := by
      simp only [CoxeterMatrix.A, Matrix.of_apply, hji, ↓reduceIte]
      split_ifs; omega
    have hlbw1 : CoxeterSystem.leftBraidWord (CoxeterMatrix.A (n - 1)) i j = [i, j] := by
      rw [CoxeterSystem.leftBraidWord_def, hM1,
        CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_succ,
        CoxeterSystem.leftAlternatingWord_zero]
    have hlbw2 : CoxeterSystem.leftBraidWord (CoxeterMatrix.A (n - 1)) j i = [j, i] := by
      rw [CoxeterSystem.leftBraidWord_def, hM2,
        CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_succ,
        CoxeterSystem.leftAlternatingWord_zero]
    rw [hlbw1] at hu_eq
    rw [hlbw2] at hv_eq
    subst hu_eq
    subst hv_eq
    exact signedBraidWord_transitiveSignature_comm2 pre suf hdiff hu hv p

/-- `signedBraidWord S (transitiveSignature hS p)` is independent of the choice of sorting
network `S`. -/
theorem signedBraidWord_transitiveSignature_eq {n : ℕ}
    {S T : List (Fin (n - 1))} (hS : IsSortingNetwork n S) (hT : IsSortingNetwork n T)
    (p : Equiv.Perm (Fin n)) :
    signedBraidWord S (transitiveSignature hS p) =
      signedBraidWord T (transitiveSignature hT p) := by
  have hreach := (CoxeterSystem.connected_reducedWordGraph (permCoxeterSystem n)
    (Fin.revPerm : Equiv.Perm (Fin n))) hS.toReducedWord hT.toReducedWord
  rcases hreach with ⟨walk⟩
  generalize hS_rw : hS.toReducedWord = u at walk ⊢
  generalize hT_rw : hT.toReducedWord = v at walk ⊢
  have hS_eq : u.1 = S := congrArg Subtype.val hS_rw.symm
  have hT_eq : v.1 = T := congrArg Subtype.val hT_rw.symm
  subst hS_eq; subst hT_eq
  clear hS_rw hT_rw
  induction walk with
  | nil => rfl
  | @cons a b c hadj _ ih =>
    rw [CoxeterSystem.reducedWordGraph_adj_iff] at hadj
    rcases hadj with ⟨m, hm⟩
    rw [CoxeterSystem.isBraidMoveOfLen_iff_exists_isBraidMoveAt] at hm
    rcases hm with ⟨i, j, _, hmove⟩
    have ha : IsSortingNetwork n a.1 := (isSortingNetwork_iff_isReduced a.1).mpr a.2
    have hb : IsSortingNetwork n b.1 := (isSortingNetwork_iff_isReduced b.1).mpr b.2
    exact (signedBraidWord_transitiveSignature_of_isBraidMoveAt ha hb hmove p).trans
      (ih hb hT)

theorem crossingPair_conjugateNetwork_eq {n : ℕ} {U : List (Fin (n - 1))}
    (hU : IsSortingNetwork n U) (k : Fin (conjugateNetwork U).length) :
    crossingPair (conjugateNetwork U) k =
      let pr := crossingPair U ⟨U.length - 1 - k.1, by have hk := k.2; simp at hk; omega⟩
      (Fin.rev pr.2, Fin.rev pr.1) := by
  have hk_lt : k.1 < U.length := by simpa using k.2
  have hrev_lt : Fin.rev (crossingPair U ⟨U.length - 1 - k.1, by omega⟩).2 <
      Fin.rev (crossingPair U ⟨U.length - 1 - k.1, by omega⟩).1 :=
    Fin.rev_lt_rev.mpr (crossingPair_lt U ⟨U.length - 1 - k.1, by omega⟩)
  rw [crossingPair_eq_iff _ _ hrev_lt]
  have hcfg_rev : config (conjugateNetwork U) k.1 =
      Fin.revPerm * config U (U.length - 1 - k.1) * transposition U[U.length - 1 - k.1] := by
    have htake_rev : (conjugateNetwork U).take k.1 = (U.drop (U.length - k.1)).reverse := by
      have hlen_sub : U.length - (U.length - k.1) = k.1 := by omega
      calc (conjugateNetwork U).take k.1
          = U.reverse.take (U.length - (U.length - k.1)) := by rw [hlen_sub]; rfl
        _ = (U.drop (U.length - k.1)).reverse := List.reverse_drop.symm
    have hsplit_u : U = U.take (U.length - 1 - k.1) ++
        [U[U.length - 1 - k.1]] ++ U.drop (U.length - k.1) := by
      have h1 : U.take (U.length - k.1) =
          U.take (U.length - 1 - k.1) ++ [U[U.length - 1 - k.1]] := by
        have heq_idx : U.length - k.1 = (U.length - 1 - k.1) + 1 := by omega
        rw [heq_idx, List.take_add_one, List.getElem?_eq_getElem (by omega),
          Option.toList_some]
      rw [← h1, List.take_append_drop]
    have hprod_u : wordPerm (U.take (U.length - 1 - k.1)) *
        transposition U[U.length - 1 - k.1] * wordPerm (U.drop (U.length - k.1)) =
        Fin.revPerm := by
      have h := congrArg wordPerm hsplit_u
      rw [hU.2, wordPerm_append, wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one] at h
      exact h.symm
    rw [config_def, config_def, htake_rev, wordPerm_reverse]
    have hinv_u : (wordPerm (U.drop (U.length - k.1)))⁻¹ =
        Fin.revPerm * (wordPerm (U.take (U.length - 1 - k.1)) *
          transposition U[U.length - 1 - k.1]) := by
      have hrev2 : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
        ext x; simp [Fin.revPerm]
      calc (wordPerm (U.drop (U.length - k.1)))⁻¹
          = Fin.revPerm * (wordPerm (U.take (U.length - 1 - k.1)) *
              transposition U[U.length - 1 - k.1] *
              wordPerm (U.drop (U.length - k.1))) *
              (wordPerm (U.drop (U.length - k.1)))⁻¹ := by
            rw [hprod_u, hrev2, one_mul]
        _ = Fin.revPerm * (wordPerm (U.take (U.length - 1 - k.1)) *
              transposition U[U.length - 1 - k.1]) := by group
    rw [hinv_u, mul_assoc]
  have hget_rev : (conjugateNetwork U)[k] = U[U.length - 1 - k.1]'(by omega) := by
    have hrev_len : k.1 < U.reverse.length := by simpa [conjugateNetwork_def] using k.2
    exact List.getElem_reverse (h := hrev_len)
  have hcp_orig := crossingPair_eq_of_isSortingNetwork hU ⟨U.length - 1 - k.1, by omega⟩
  rw [hcp_orig]
  simp only [hcfg_rev, Fin.getElem_fin, hget_rev, Equiv.Perm.mul_apply,
    transposition_apply_strand, transposition_apply_strandSucc, Fin.revPerm_apply]

/-- **Theorem 4 (forward direction)**: every transitive signature `transitiveSignature hS p`
produces the trivial algebraic sorting braid `A(S, σ) = 1`. -/
theorem asbWord_transitiveSignature_eq_one {n : ℕ} {S : List (Fin (n - 1))}
    (hS : IsSortingNetwork n S) (p : Equiv.Perm (Fin n)) :
    asbWord S (transitiveSignature hS p) = 1 := by
  let U := S.map Fin.rev
  have hU : IsSortingNetwork n U := isSortingNetwork_map_rev hS
  have hlen_u : U.length = S.length := List.length_map _
  have hneg_eq : signedBraidWord U (fun k ↦ -(transitiveSignature hS p ⟨k.1, hlen_u ▸ k.2⟩)) =
      (signedBraidWord (conjugateNetwork U) (fun k ↦
        transitiveSignature hS p ⟨U.length - 1 - k.1, by
          have hk := k.2; simp [U] at hk ⊢; omega⟩))⁻¹ := by
    apply mul_right_cancel (b := signedBraidWord (conjugateNetwork U) (fun k ↦
      transitiveSignature hS p ⟨U.length - 1 - k.1, by
        have hk := k.2; simp [U] at hk ⊢; omega⟩))
    rw [inv_mul_cancel]
    have hconj := signedBraidWord_mul_conjugate_eq_one U
      (fun k ↦ -(transitiveSignature hS p ⟨k.1, hlen_u ▸ k.2⟩))
    simpa [conjugateSignedWord_def, conjugateNetwork_def] using hconj
  have hts_eq : (fun k : Fin (conjugateNetwork U).length ↦
      transitiveSignature hS p ⟨U.length - 1 - k.1, by
        have hk := k.2; simp [U] at hk ⊢; omega⟩) =
      transitiveSignature (isSortingNetwork_conjugateNetwork hU) p := by
    ext k
    have hk_lt : k.1 < U.length := by simpa [conjugateNetwork_def] using k.2
    let pr := crossingPair U ⟨U.length - 1 - k.1, by omega⟩
    have hpr_lt : pr.1 < pr.2 := crossingPair_lt U ⟨U.length - 1 - k.1, by omega⟩
    have hcp_conj : crossingPair (conjugateNetwork U) k = (Fin.rev pr.2, Fin.rev pr.1) :=
      crossingPair_conjugateNetwork_eq hU k
    have hfc_rev := firstCrossing_map_rev hS (Fin.rev pr.2) (Fin.rev pr.1)
      (Fin.rev_lt_rev.mpr hpr_lt)
    have hfc_orig : firstCrossing hS (Fin.rev pr.2) (Fin.rev pr.1)
        (Fin.rev_lt_rev.mpr hpr_lt) =
        ⟨U.length - 1 - k.1, by omega⟩ := by
      apply Fin.ext
      have h1 : (firstCrossing (isSortingNetwork_map_rev hS)
          (Fin.rev (Fin.rev pr.1)) (Fin.rev (Fin.rev pr.2))
          (Fin.rev_lt_rev.mpr (Fin.rev_lt_rev.mpr hpr_lt))).1 =
          (firstCrossing hS (Fin.rev pr.2) (Fin.rev pr.1) (Fin.rev_lt_rev.mpr hpr_lt)).1 :=
        congrArg Fin.val hfc_rev
      have h2 : firstCrossing hU pr.1 pr.2 hpr_lt =
          ⟨U.length - 1 - k.1, by omega⟩ :=
        (firstCrossing_eq_iff hU pr.1 pr.2 hpr_lt ⟨U.length - 1 - k.1, by omega⟩).mpr rfl
      have h2' : (firstCrossing hU pr.1 pr.2 hpr_lt).1 = U.length - 1 - k.1 :=
        congrArg Fin.val h2
      have h1' : (firstCrossing hU pr.1 pr.2 hpr_lt).1 =
          (firstCrossing hS (Fin.rev pr.2) (Fin.rev pr.1) (Fin.rev_lt_rev.mpr hpr_lt)).1 := by
        convert h1 using 2; simp
      exact h1'.symm.trans h2'
    have hcp_pr := crossingPair_firstCrossing hS (Fin.rev pr.2) (Fin.rev pr.1)
      (Fin.rev_lt_rev.mpr hpr_lt)
    rw [hfc_orig] at hcp_pr
    simp only [transitiveSignature, hcp_conj, hcp_pr]
  rw [asbWord_def]
  change signedBraidWord S (transitiveSignature hS p) *
      signedBraidWord U (fun k ↦ -(transitiveSignature hS p ⟨k.1, hlen_u ▸ k.2⟩)) = 1
  rw [hneg_eq, hts_eq,
    signedBraidWord_transitiveSignature_eq (isSortingNetwork_conjugateNetwork hU) hS p,
    mul_inv_cancel]

/-- **Theorem 4 (exact characterization)**: for any sorting network `S` and signature `σ`,
the algebraic sorting braid `A(S, σ)` is trivial if and only if `σ` is a transitive signature
induced by some permutation `p : Equiv.Perm (Fin n)`. -/
theorem asbWord_eq_one_iff_mem_range_transitiveSignature {n : ℕ}
    {S : List (Fin (n - 1))} (hS : IsSortingNetwork n S) (σ : Fin S.length → Sign) :
    asbWord S σ = 1 ↔ σ ∈ Set.range (transitiveSignature hS) := by
  constructor
  · intro h1
    have hg1 : asbPureBraid S hS σ = 1 := Subtype.ext h1
    let rel : Fin n → Fin n → Prop := fun a b ↦
      if hab : a < b then σ (firstCrossing hS a b hab) = .pos
      else if hba : b < a then σ (firstCrossing hS b a hba) = .neg
      else False
    have hrel_irrefl : ∀ a : Fin n, ¬ rel a a := fun a ↦ by simp [rel]
    have hrel_asym : ∀ a b : Fin n, rel a b → ¬ rel b a := by
      intro a b hab
      dsimp only [rel] at hab ⊢
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · simp only [hlt, ↓reduceDIte] at hab
        have hnot : ¬ (b < a) := lt_asymm hlt
        simp only [hnot, hlt, ↓reduceDIte, hab]
        decide
      · exact absurd hab (by simp)
      · have hnot : ¬ (a < b) := lt_asymm hgt
        simp only [hnot, hgt, ↓reduceDIte] at hab ⊢
        rw [hab]
        decide
    have hrel_tot : ∀ a b : Fin n, a ≠ b → rel a b ∨ rel b a := by
      intro a b hne
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · dsimp only [rel]
        have hnot : ¬ (b < a) := lt_asymm hlt
        simp only [hlt, hnot, ↓reduceDIte]
        cases σ (firstCrossing hS a b hlt) <;> simp
      · exact absurd rfl hne
      · dsimp only [rel]
        have hnot : ¬ (a < b) := lt_asymm hgt
        simp only [hgt, hnot, ↓reduceDIte]
        cases σ (firstCrossing hS b a hgt) <;> simp
    have hrel_trans : ∀ a b c : Fin n, rel a b → rel b c → rel a c := by
      intro a b c hab hbc
      have hac_ne : a ≠ c := by
        intro heq; subst heq; exact hrel_asym a b hab hbc
      by_contra hnot_ac
      have hca : rel c a := (hrel_tot a c hac_ne).resolve_left hnot_ac
      have hno_cycle : ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k),
          ¬ (rel i j ∧ rel j k ∧ rel k i) ∧ ¬ (rel j i ∧ rel k j ∧ rel i k) := by
        intro i j k hij hjk
        have hmil := natAbs_milnorThree_asbPureBraid S hS σ i j k hij hjk
        rw [hg1, milnorThree_one] at hmil
        dsimp only [rel]
        have h1 : ¬ (j < i) := lt_asymm hij
        have h2 : ¬ (k < j) := lt_asymm hjk
        have h3 : ¬ (k < i) := lt_asymm (hij.trans hjk)
        simp only [hij, hjk, hij.trans hjk, h1, h2, h3, ↓reduceDIte]
        dsimp only at hmil
        split_ifs at hmil with halt
        · simp at hmil
        · rw [not_or] at halt
          refine ⟨?_, ?_⟩
          · rintro ⟨s1, s2, s3⟩
            apply halt.1
            refine ⟨s1, ?_, s2⟩
            cases h_ik : σ (firstCrossing hS i k (hij.trans hjk)) <;> simp_all
          · rintro ⟨s1, s2, s3⟩
            have hs1 : σ (firstCrossing hS i j hij) = .neg := by
              simpa [rel, h1, hij] using s1
            have hs2 : σ (firstCrossing hS j k hjk) = .neg := by
              simpa [rel, h2, hjk] using s2
            have hs3 : σ (firstCrossing hS i k (hij.trans hjk)) = .pos := by
              simpa [rel, hij.trans hjk] using s3
            exact halt.2 ⟨hs1, hs3, hs2⟩
      rcases lt_trichotomy a b with hab_lt | rfl | hba_lt
      · rcases lt_trichotomy b c with hbc_lt | rfl | hcb_lt
        · exact (hno_cycle a b c hab_lt hbc_lt).1 ⟨hab, hbc, hca⟩
        · exact hrel_irrefl b hbc
        · rcases lt_trichotomy a c with hac_lt | rfl | hca_lt
          · exact (hno_cycle a c b hac_lt hcb_lt).2 ⟨hca, hbc, hab⟩
          · exact absurd rfl hac_ne
          · exact (hno_cycle c a b hca_lt hab_lt).1 ⟨hca, hab, hbc⟩
      · exact hrel_irrefl a hab
      · rcases lt_trichotomy b c with hbc_lt | rfl | hcb_lt
        · rcases lt_trichotomy a c with hac_lt | rfl | hca_lt
          · exact (hno_cycle b a c hba_lt hac_lt).2 ⟨hab, hca, hbc⟩
          · exact absurd rfl hac_ne
          · exact (hno_cycle b c a hbc_lt hca_lt).1 ⟨hbc, hca, hab⟩
        · exact hrel_irrefl b hbc
        · exact (hno_cycle c b a hcb_lt hba_lt).2 ⟨hbc, hab, hca⟩
    classical
    let rankFn : Fin n → Fin n := fun a ↦
      ⟨(Finset.univ.filter fun b : Fin n ↦ rel a b).card, by
        have hlt : (Finset.univ.filter fun b : Fin n ↦ rel a b).card <
            (Finset.univ : Finset (Fin n)).card := by
          refine Finset.card_lt_card ⟨Finset.subset_univ _, ?_⟩
          intro hsub
          have hmem : a ∈ Finset.univ.filter fun b : Fin n ↦ rel a b := hsub (Finset.mem_univ a)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact hrel_irrefl a hmem
        simpa using hlt⟩
    have hrank_inj : Function.Injective rankFn := by
      intro a b hab_eq
      by_contra hne
      have hcard_lt : ∀ x y : Fin n, rel y x → (rankFn x).1 < (rankFn y).1 := by
        intro x y hyx
        dsimp only [rankFn]
        refine Finset.card_lt_card ⟨?_, ?_⟩
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact hrel_trans y x z hyx hz
        · intro hsub
          have hmem : x ∈ Finset.univ.filter fun z : Fin n ↦ rel x z :=
            hsub (by simp [hyx])
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact hrel_irrefl x hmem
      rcases hrel_tot a b hne with hab | hba
      · exact ne_of_gt (hcard_lt b a hab) (congrArg Fin.val hab_eq)
      · exact ne_of_lt (hcard_lt a b hba) (congrArg Fin.val hab_eq)
    let p : Equiv.Perm (Fin n) := Equiv.ofBijective rankFn
      ((Fintype.bijective_iff_injective_and_card rankFn).mpr ⟨hrank_inj, rfl⟩)
    refine ⟨p, ?_⟩
    ext k
    have hcp := crossingPair_lt S k
    set a := (crossingPair S k).1
    set b := (crossingPair S k).2
    have hfc : firstCrossing hS a b hcp = k :=
      (firstCrossing_eq_iff hS a b hcp k).mpr rfl
    simp only [transitiveSignature, inversionSignVec_def, p, Equiv.ofBijective_apply]
    have hlt_iff : rankFn b < rankFn a ↔ rel a b := by
      constructor
      · intro hlt
        by_contra hnot
        have hba : rel b a := (hrel_tot a b (ne_of_lt hcp)).resolve_left hnot
        have hcard_lt : (rankFn a).1 < (rankFn b).1 := by
          dsimp only [rankFn]
          refine Finset.card_lt_card ⟨?_, ?_⟩
          · intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            exact hrel_trans b a z hba hz
          · intro hsub
            have hmem : a ∈ Finset.univ.filter fun z : Fin n ↦ rel a z :=
              hsub (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hba)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            exact hrel_irrefl a hmem
        exact lt_asymm hlt hcard_lt
      · intro hab
        rw [Fin.lt_def]
        dsimp only [rankFn]
        refine Finset.card_lt_card ⟨?_, ?_⟩
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact hrel_trans a b z hab hz
        · intro hsub
          have hmem : b ∈ Finset.univ.filter fun z : Fin n ↦ rel b z :=
            hsub (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hab)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact hrel_irrefl b hmem
    by_cases hlt : rankFn b < rankFn a
    · have hab : rel a b := hlt_iff.mp hlt
      dsimp only [a, b] at hlt
      simp only [hlt, ↓reduceIte, rel, hcp, ↓reduceDIte, hfc] at hab ⊢
      rw [hab]
    · have hnot_ab : ¬ rel a b := fun h ↦ hlt (hlt_iff.mpr h)
      dsimp only [a, b] at hlt
      simp only [hlt, ↓reduceIte, rel, hcp, ↓reduceDIte, hfc] at hnot_ab ⊢
      cases hσ : σ k <;> simp_all
  · rintro ⟨p, rfl⟩
    exact asbWord_transitiveSignature_eq_one hS p

/-- **Theorem 4 (Section 5.1)**: out of all `2^N` signatures on a sorting network `S`, there are
**exactly `n!`** signatures providing a trivial algebraic sorting braid `A(S, σ) = 1`. -/
theorem card_trivial_asbWord_signatures {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S) :
    by
      classical
      exact (Finset.univ.filter fun σ : Fin S.length → Sign ↦ asbWord S σ = 1).card =
        n.factorial := by
  classical
  have hfilter : (Finset.univ.filter fun σ : Fin S.length → Sign ↦ asbWord S σ = 1) =
      Finset.univ.image (transitiveSignature hS) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      asbWord_eq_one_iff_mem_range_transitiveSignature hS, Set.mem_range]
  rw [hfilter, card_range_transitiveSignature hS]

/-- L1 magnitude `|vec μ_3(g)| = ∑_{i < j < k} |μ_3(g)(i, j, k)|` of the third-order Milnor
invariant vector of a pure braid `g : pureSubgroup n`. -/
noncomputable def milnorThreeWeight {n : ℕ} (g : pureSubgroup n) : ℕ :=
  ∑ t ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
      (fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2),
    if h : t.1 < t.2.1 ∧ t.2.1 < t.2.2 then
      (milnorThree g t.1 t.2.1 t.2.2 h.1 h.2).natAbs
    else 0

theorem milnorThreeWeight_def {n : ℕ} (g : pureSubgroup n) :
    milnorThreeWeight g =
      ∑ t ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
          (fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2),
        if h : t.1 < t.2.1 ∧ t.2.1 < t.2.2 then
          (milnorThree g t.1 t.2.1 t.2.2 h.1 h.2).natAbs
        else 0 := rfl

/-- **Expected magnitude of `μ_3` on algebraic sorting braids (Section 5.1)**: over all `2^N`
signatures on a sorting network `S`,
`𝔼 |vec μ_3(A(S))| = (1 / 4) * Nat.choose n 3`. -/
theorem expected_abs_milnorThree_asb {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S) :
    (∑ σ : Fin S.length → Sign, (milnorThreeWeight (asbPureBraid S hS σ) : ℚ)) /
      (2 ^ S.length : ℚ) = (n.choose 3 : ℚ) / 4 := by
  let Triples := (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
    (fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2)
  have hcard_triples : Triples.card = n.choose 3 := by
    have hbij : Triples.card = ((Finset.univ : Finset (Fin n)).powersetCard 3).card := by
      refine Finset.card_bij
        (fun t _ ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin n))) ?_ ?_ ?_
      · intro ⟨i, j, k⟩ ht
        simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [ne_of_lt ht.2]
        · simp [ne_of_lt ht.1, ne_of_lt (ht.1.trans ht.2)]
      · intro ⟨i₁, j₁, k₁⟩ ht₁ ⟨i₂, j₂, k₂⟩ ht₂ heq
        simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        have hmem_i1 : i₁ ∈ ({i₂, j₂, k₂} : Finset (Fin n)) := heq ▸ by simp
        have hmem_j1 : j₁ ∈ ({i₂, j₂, k₂} : Finset (Fin n)) := heq ▸ by simp
        have hmem_k1 : k₁ ∈ ({i₂, j₂, k₂} : Finset (Fin n)) := heq ▸ by simp
        have hmem_i2 : i₂ ∈ ({i₁, j₁, k₁} : Finset (Fin n)) := heq.symm ▸ by simp
        have hmem_j2 : j₂ ∈ ({i₁, j₁, k₁} : Finset (Fin n)) := heq.symm ▸ by simp
        have hmem_k2 : k₂ ∈ ({i₁, j₁, k₁} : Finset (Fin n)) := heq.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_i1 hmem_j1 hmem_k1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_i2 hmem_j2 hmem_k2
        have hi : i₁ = i₂ := by omega
        have hk : k₁ = k₂ := by omega
        have hj : j₁ = j₂ := by omega
        subst hi; subst hj; subst hk; rfl
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        have hcard := hs.2
        let hsorted := s.orderEmbOfFin hcard
        refine ⟨(hsorted 0, hsorted 1, hsorted 2), ?_, ?_⟩
        · simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hsorted.strictMono (by decide), hsorted.strictMono (by decide)⟩
        · have himg : Finset.univ.image (fun idx : Fin 3 ↦ hsorted idx) = s := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro x hx
              rcases Finset.mem_image.mp hx with ⟨idx, _, rfl⟩
              exact Finset.orderEmbOfFin_mem s hcard idx
            · rw [Finset.card_image_of_injective _ hsorted.injective,
                Finset.card_univ, Fintype.card_fin, hcard]
          rw [← himg]
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
            true_and]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
          · rintro ⟨idx, rfl⟩
            fin_cases idx <;> simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsum_swap :
      (∑ σ : Fin S.length → Sign, (milnorThreeWeight (asbPureBraid S hS σ) : ℚ)) =
      ∑ t ∈ Triples, ∑ σ : Fin S.length → Sign,
        (if h : t.1 < t.2.1 ∧ t.2.1 < t.2.2 then
          ((milnorThree (asbPureBraid S hS σ) t.1 t.2.1 t.2.2 h.1 h.2).natAbs : ℚ)
        else 0) := by
    simp only [milnorThreeWeight, Nat.cast_sum]
    rw [Finset.sum_comm]
    dsimp only [Triples]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs <;> simp
  rw [hsum_swap]
  have htriple_sum : ∀ t ∈ Triples,
      (∑ σ : Fin S.length → Sign,
        (if h : t.1 < t.2.1 ∧ t.2.1 < t.2.2 then
          ((milnorThree (asbPureBraid S hS σ) t.1 t.2.1 t.2.2 h.1 h.2).natAbs : ℚ)
        else 0)) = (2 ^ S.length : ℚ) / 4 := by
    rintro ⟨i, j, k⟩ ht
    simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨hij, hjk⟩
    have hik : i < k := hij.trans hjk
    have hn3 : 3 ≤ n := by
      have h1 := i.2; have h2 := j.2; have h3 := k.2
      have hlt1 : i.1 < j.1 := hij
      have hlt2 : j.1 < k.1 := hjk
      omega
    have hlen3 : 3 ≤ S.length := by
      rw [hS.1]
      have h3 : Nat.choose 3 2 = 3 := by decide
      rw [← h3]
      exact Nat.choose_le_choose 2 hn3
    let k1 := firstCrossing hS i j hij
    let k2 := firstCrossing hS i k hik
    let k3 := firstCrossing hS j k hjk
    have hk12 : k1 ≠ k2 := fun h ↦ by
      have hcp := congrArg (crossingPair S) h
      simp only [k1, k2, crossingPair_firstCrossing, Prod.mk.injEq, true_and] at hcp
      exact hjk.ne hcp
    have hk13 : k1 ≠ k3 := fun h ↦ by
      have hcp := congrArg (crossingPair S) h
      simp only [k1, k3, crossingPair_firstCrossing, Prod.mk.injEq] at hcp
      exact hij.ne hcp.1
    have hk23 : k2 ≠ k3 := fun h ↦ by
      have hcp := congrArg (crossingPair S) h
      simp only [k2, k3, crossingPair_firstCrossing, Prod.mk.injEq, and_true] at hcp
      exact hij.ne hcp
    have hterm : ∀ σ : Fin S.length → Sign,
        (if h : i < j ∧ j < k then
          ((milnorThree (asbPureBraid S hS σ) i j k h.1 h.2).natAbs : ℚ)
        else 0) =
        if (σ k1 = .pos ∧ σ k2 = .neg ∧ σ k3 = .pos) ∨
          (σ k1 = .neg ∧ σ k2 = .pos ∧ σ k3 = .neg) then 1 else 0 := by
      intro σ
      simp only [hij, hjk, and_self, ↓reduceDIte, natAbs_milnorThree_asbPureBraid]
      split_ifs <;> simp
    simp_rw [hterm]
    have hboole :
        (∑ σ : Fin S.length → Sign,
          if (σ k1 = .pos ∧ σ k2 = .neg ∧ σ k3 = .pos) ∨
            (σ k1 = .neg ∧ σ k2 = .pos ∧ σ k3 = .neg) then (1 : ℚ) else 0) =
        ((Finset.univ.filter fun σ : Fin S.length → Sign ↦
          (σ k1 = .pos ∧ σ k2 = .neg ∧ σ k3 = .pos) ∨
          (σ k1 = .neg ∧ σ k2 = .pos ∧ σ k3 = .neg)).card : ℚ) := by
      simp [Finset.sum_boole]
    rw [hboole]
    have hcard_alt : (Finset.univ.filter fun σ : Fin S.length → Sign ↦
        (σ k1 = .pos ∧ σ k2 = .neg ∧ σ k3 = .pos) ∨
        (σ k1 = .neg ∧ σ k2 = .pos ∧ σ k3 = .neg)).card =
        2 * 2 ^ (S.length - 3) := by
      let Rest := {m : Fin S.length // m ≠ k1 ∧ m ≠ k2 ∧ m ≠ k3}
      have hcard_rest : Fintype.card Rest = S.length - 3 := by
        rw [Fintype.card_subtype]
        have hset : (Finset.univ.filter fun m : Fin S.length ↦ m ≠ k1 ∧ m ≠ k2 ∧ m ≠ k3) =
            Finset.univ \ {k1, k2, k3} := by
          ext m; simp
        rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · simp [hk23]
        · simp [hk12, hk13]
      let Φ : (Fin S.length → Sign) ≃ (Sign × Sign × Sign) × (Rest → Sign) :=
        { toFun := fun σ ↦ ((σ k1, σ k2, σ k3), fun r ↦ σ r.1)
          invFun := fun p m ↦
            if hm1 : m = k1 then p.1.1
            else if hm2 : m = k2 then p.1.2.1
            else if hm3 : m = k3 then p.1.2.2
            else p.2 ⟨m, ⟨hm1, hm2, hm3⟩⟩
          left_inv := fun σ ↦ by
            ext m
            dsimp only
            split_ifs with hm1 hm2 hm3 <;> subst_vars <;> rfl
          right_inv := fun p ↦ by
            rcases p with ⟨⟨s1, s2, s3⟩, ρ⟩
            refine Prod.ext ?_ (funext fun x ↦ ?_)
            · simp [hk12.symm, hk13.symm, hk23.symm]
            · simp [x.2.1, x.2.2.1, x.2.2.2] }
      have hbij : (Finset.univ.filter fun σ : Fin S.length → Sign ↦
          (σ k1 = .pos ∧ σ k2 = .neg ∧ σ k3 = .pos) ∨
          (σ k1 = .neg ∧ σ k2 = .pos ∧ σ k3 = .neg)).card =
          (Finset.univ.filter fun pair : (Sign × Sign × Sign) × (Rest → Sign) ↦
            pair.1 = (.pos, .neg, .pos) ∨ pair.1 = (.neg, .pos, .neg)).card := by
        refine Finset.card_bij (fun σ _ ↦ Φ σ) ?_ ?_ ?_
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          dsimp only [Φ]
          rcases hσ with hσ | hσ <;> simp [hσ]
        · intro σ₁ _ σ₂ _ heq; exact Φ.injective heq
        · intro pair hpair
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpair
          refine ⟨Φ.symm pair, ?_, Φ.apply_symm_apply pair⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 := Φ.apply_symm_apply pair
          have h2 : (Φ (Φ.symm pair)).1 = pair.1 := congrArg Prod.fst h1
          have hk1 : Φ.symm pair k1 = pair.1.1 := congrArg Prod.fst h2
          have hk2 : Φ.symm pair k2 = pair.1.2.1 := congrArg (fun q ↦ q.2.1) h2
          have hk3 : Φ.symm pair k3 = pair.1.2.2 := congrArg (fun q ↦ q.2.2) h2
          rw [hk1, hk2, hk3]
          rcases hpair with hpair | hpair <;> simp [hpair]
      rw [hbij]
      have hprod : (Finset.univ.filter fun pair : (Sign × Sign × Sign) × (Rest → Sign) ↦
          pair.1 = (.pos, .neg, .pos) ∨ pair.1 = (.neg, .pos, .neg)) =
          ({(.pos, .neg, .pos), (.neg, .pos, .neg)} : Finset (Sign × Sign × Sign)) ×ˢ
            Finset.univ := by
        ext ⟨a, b⟩
        simp
      rw [hprod, Finset.card_product, Finset.card_pair (by decide), Finset.card_univ,
        Fintype.card_fun, Sign.card_eq_two, hcard_rest]
    rw [hcard_alt]
    push_cast
    have hpow : (2 ^ S.length : ℚ) = 2 ^ (S.length - 3) * 8 := by
      have hexp : S.length = (S.length - 3) + 3 := by omega
      calc (2 ^ S.length : ℚ) = 2 ^ ((S.length - 3) + 3) := congrArg (fun k ↦ (2 : ℚ) ^ k) hexp
        _ = 2 ^ (S.length - 3) * 8 := by rw [pow_add]; norm_num
    rw [hpow]
    ring
  rw [Finset.sum_congr rfl htriple_sum, Finset.sum_const, hcard_triples, nsmul_eq_mul]
  have hpow_ne : (2 ^ S.length : ℚ) ≠ 0 := by positivity
  field_simp

end AlgebraicSortingBraidsCount

end Papers.arxiv_2104_12715
