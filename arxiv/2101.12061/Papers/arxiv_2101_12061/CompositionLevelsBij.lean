module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Ting Keshia Yap, David Wehlau, Imed
   Zaguia, "Permutations Avoiding Certain Partially-ordered Patterns", arXiv:2101.12061 (v1),
   https://arxiv.org/abs/2101.12061, DOI: https://doi.org/10.37236/10206.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12061.CompositionLevelsP4

/-!
# Explicit Bijection $g : \mathcal{L}_{n+1} \to Av_n(P_4)$ and Theorem 4.6

Formalization of Theorem 4.6 (Section 4.2, `\label{sect:av9-levels}`) and Table 7
(`\label{table:av9-g-correspondence}`) of Yap, Wehlau, and Zaguia, *Permutations Avoiding
Certain Partially-ordered Patterns* (`arXiv:2101.12061v1`), developed under standard Lean axioms:

- **Source discrepancies (`erratum_thm_4_6_base_cases`, `erratum_table_7_swap`)**: formal
  disproofs of
  the literal `n = 0`, `1̄ + 1̄ ↦ 21`, and `2̄ + 2̄` empty-prefix clauses of `g`, as well as the
  two pairs of swapped rows in Table 7 at `n = 4`.
- **Repaired bijection (`levelToPopP4Perm`, `levelToPopP4`, `levelP4Equiv`)**: explicit map
  `g : ℒ_{n+1} ≃ Av_n(P_4)` for all `n ≥ 1`, fixing `1̄ + 1̄ ↦ 1` (`n = 1`) and `2̄ + 2̄ ↦ 312`
  (`n = 3`), with soundness and injectivity proofs.
- **Explicit inverse (`popP4ToLevel`)**: formal inverse laws matching `g⁻¹(1) = 1̄ + 1̄`,
  `g⁻¹(312) = 2̄ + 2̄`, `g⁻¹(12[α₁, α₂]) = g⁻¹(α₂) + |α₁|`, `g⁻¹(21[α, 1]) = f⁻¹(α) + 1̄ + 1̄`,
  and `g⁻¹(3142[1, 1, α, 1]) = f⁻¹(α) + 2̄ + 2̄`, plus Table 7 checks (`n = 1..4`).
-/

public section

namespace Papers.arxiv_2101_12061

open PatternPerm

/-! ### Theorem 4.6: Explicit bijection $g : \mathcal{L}_{n+1} \to Av_n(P_4)$ and errata -/

/-- Erratum to Theorem 4.6 (`L2119-2128`):
1. For `n = 0`, `ℒ_1 = ∅` and `Av_0(P_4) = ∅`, while clause `k = 1 = r_1` has no marked level and
   outputs `perm1` of size `1 ≠ 0`.
2. For `n = 1`, `ℒ_2 = {1̄ + 1̄}`, and literal clause `g(1̄ + 1̄) = 21` fails `21 ∈ Av_1(P_4)`.
3. For `n = 3`, `2̄ + 2̄ ∈ ℒ_4` has an empty prefix (not in `𝒞_m` for `m ≥ 1`), and any
   `3142[1, 1, σ, 1]` has size `≥ 4 ≠ 3` (whereas Table 7 maps `2̄ + 2̄` to `312 ∈ Av_3(P_4)`). -/
theorem erratum_thm_4_6_base_cases :
    markedComps 1 = ∅ ∧ avoidsPOPOfSize 0 popP4 = ∅ ∧ perm1.size ≠ 0 ∧
    perm21 ∉ avoidsPOPOfSize 1 popP4 ∧
    (∀ σ : PatternPerm, (perm3142.inflate ![perm1, perm1, σ, perm1]).size ≠ 3) ∧
    perm312 ∈ avoidsPOPOfSize 3 popP4 := by
  refine ⟨markedSet_small_empty.2.1, avoidsPOPOfSize_zero popP4, by decide, ?_, ?_, ?_⟩
  · rw [table6_avoidsPOP_popP4_checks.2.2.2.2.1]
    decide
  · intro σ
    rw [size_inflate_perm3142]
    have := σ.size_pos
    omega
  · rw [table6_avoidsPOP_popP4_checks.2.2.2.2.2.2.1, permsOfSize_three_eq]
    simp

/-- Sharp repaired bijection `g` of Theorem 4.6 mapping `ℒ_{n+1}` to `Av_n(P_4)` for `n ≥ 1`,
fixing the base cases `1̄ + 1̄ ↦ 1` (`n = 1`) and `2̄ + 2̄ ↦ 312` (`n = 3`). -/
def levelToPopP4Perm :
    (n : ℕ) → (Σ c : Composition (n + 1), Fin (c.blocks.length - 1)) → PatternPerm
  | 0, _ => perm1
  | k + 1, m =>
    if _hm_lt : m.2.val + 2 < m.1.blocks.length then
      if _hl1 : m.1.blocks.getLast? = some 1 then
        let pref := m.1.blocks.dropLast
        if hpref : (∀ y ∈ pref, 0 < y) ∧ pref.sum = k + 1 ∧ m.2.val < pref.length - 1 then
          perm1.directSum
            (levelToPopP4Perm k ⟨⟨pref, fun hy ↦ hpref.1 _ hy, hpref.2.1⟩, ⟨m.2.val, hpref.2.2⟩⟩)
        else perm1
      else if _hl2 : m.1.blocks.getLast? = some 2 then
        match k with
        | 0 => perm1
        | j + 1 =>
          let pref := m.1.blocks.dropLast
          if hpref : (∀ y ∈ pref, 0 < y) ∧ pref.sum = j + 1 ∧ m.2.val < pref.length - 1 then
            perm21.directSum
              (levelToPopP4Perm j
                ⟨⟨pref, fun hy ↦ hpref.1 _ hy, hpref.2.1⟩, ⟨m.2.val, hpref.2.2⟩⟩)
          else perm1
      else perm1
    else
      let pref2 := m.1.blocks.dropLast.dropLast
      if _hl1 : m.1.blocks.getLast? = some 1 then
        match k with
        | 0 => perm1
        | j + 1 =>
          if hpref2 : (∀ y ∈ pref2, 0 < y) ∧ pref2.sum = j + 1 then
            (compToPopP3Perm (Nat.succ_pos j)
              ⟨pref2, fun hy ↦ hpref2.1 _ hy, hpref2.2⟩).skewSum perm1
          else perm1
      else if _hl2 : m.1.blocks.getLast? = some 2 then
        match k with
        | 0 => perm1
        | 1 => perm1
        | 2 => perm312
        | i + 3 =>
          if hpref2 : (∀ y ∈ pref2, 0 < y) ∧ pref2.sum = i + 1 then
            perm3142.inflate
              ![perm1, perm1,
                compToPopP3Perm (Nat.succ_pos i) ⟨pref2, fun hy ↦ hpref2.1 _ hy, hpref2.2⟩,
                perm1]
          else perm1
      else perm1
termination_by n _ => n

/-- Base equation `g(1̄ + 1̄) = 1`. -/
@[simp, grind =] theorem levelToPopP4Perm_base_one :
    levelToPopP4Perm 1 (markLevelOne (Composition.ones 0)) = perm1 := by
  have hm_lt : ¬ (markLevelOne (Composition.ones 0)).2.val + 2 <
      (markLevelOne (Composition.ones 0)).1.blocks.length := by
    rw [markLevelOne_snd_val, markLevelOne_fst, appendOne_length, appendOne_length]
    omega
  have hl1 : (markLevelOne (Composition.ones 0)).1.blocks.getLast? = some 1 := by
    simp [markLevelOne_fst, appendOne_blocks]
  rw [levelToPopP4Perm, dite_eq_right_of_eq_false (eq_false hm_lt),
    dite_eq_left_of_eq_true (eq_true hl1)]

/-- Base equation `g(2̄ + 2̄) = 312`. -/
@[simp, grind =] theorem levelToPopP4Perm_base_two :
    levelToPopP4Perm 3 (markLevelTwo (Composition.ones 0)) = perm312 := by
  have hm_lt : ¬ (markLevelTwo (Composition.ones 0)).2.val + 2 <
      (markLevelTwo (Composition.ones 0)).1.blocks.length := by
    rw [markLevelTwo_snd_val, markLevelTwo_fst, appendTwo_length, appendTwo_length]
    omega
  have hl1 : ¬ (markLevelTwo (Composition.ones 0)).1.blocks.getLast? = some 1 := by
    simp [markLevelTwo_fst, appendTwo_blocks]
  have hl2 : (markLevelTwo (Composition.ones 0)).1.blocks.getLast? = some 2 := by
    simp [markLevelTwo_fst, appendTwo_blocks]
  rw [levelToPopP4Perm, dite_eq_right_of_eq_false (eq_false hm_lt),
    dite_eq_right_of_eq_false (eq_false hl1), dite_eq_left_of_eq_true (eq_true hl2)]

/-- Inductive clause `g(m + 1) = 12[1, g(m)]`. -/
@[simp, grind =] theorem levelToPopP4Perm_markAppendOne (k : ℕ)
    (m : Σ c : Composition (k + 1), Fin (c.blocks.length - 1)) :
    levelToPopP4Perm (k + 1) (markAppendOne m) = perm1.directSum (levelToPopP4Perm k m) := by
  have hm_lt : (markAppendOne m).2.val + 2 < (markAppendOne m).1.blocks.length := by
    rw [markAppendOne_snd_val, markAppendOne_fst, appendOne_length]
    have := m.2.isLt
    omega
  have hl1 : (markAppendOne m).1.blocks.getLast? = some 1 := by
    simp [markAppendOne_fst, appendOne_blocks]
  have hdrop : (markAppendOne m).1.blocks.dropLast = m.1.blocks := by
    simp [markAppendOne_fst, appendOne_blocks]
  have hpref : (∀ y ∈ (markAppendOne m).1.blocks.dropLast, 0 < y) ∧
      (markAppendOne m).1.blocks.dropLast.sum = k + 1 ∧
      (markAppendOne m).2.val < (markAppendOne m).1.blocks.dropLast.length - 1 := by
    rw [hdrop, markAppendOne_snd_val]
    exact ⟨fun _ hy ↦ m.1.blocks_pos hy, m.1.blocks_sum, m.2.isLt⟩
  rw [levelToPopP4Perm, dite_eq_left_of_eq_true (eq_true hm_lt),
    dite_eq_left_of_eq_true (eq_true hl1), dite_eq_left_of_eq_true (eq_true hpref)]
  exact congrArg (perm1.directSum ∘ levelToPopP4Perm k)
    (markedSigma_ext (Composition.ext hdrop) (markAppendOne_snd_val m))

/-- Inductive clause `g(m + 2) = 12[21, g(m)]`. -/
@[simp, grind =] theorem levelToPopP4Perm_markAppendTwo (j : ℕ)
    (m : Σ c : Composition (j + 1), Fin (c.blocks.length - 1)) :
    levelToPopP4Perm (j + 2) (markAppendTwo m) = perm21.directSum (levelToPopP4Perm j m) := by
  have hm_lt : (markAppendTwo m).2.val + 2 < (markAppendTwo m).1.blocks.length := by
    rw [markAppendTwo_snd_val, markAppendTwo_fst, appendTwo_length]
    have := m.2.isLt
    omega
  have hl1 : ¬ (markAppendTwo m).1.blocks.getLast? = some 1 := by
    simp [markAppendTwo_fst, appendTwo_blocks]
  have hl2 : (markAppendTwo m).1.blocks.getLast? = some 2 := by
    simp [markAppendTwo_fst, appendTwo_blocks]
  have hdrop : (markAppendTwo m).1.blocks.dropLast = m.1.blocks := by
    simp [markAppendTwo_fst, appendTwo_blocks]
  have hpref : (∀ y ∈ (markAppendTwo m).1.blocks.dropLast, 0 < y) ∧
      (markAppendTwo m).1.blocks.dropLast.sum = j + 1 ∧
      (markAppendTwo m).2.val < (markAppendTwo m).1.blocks.dropLast.length - 1 := by
    rw [hdrop, markAppendTwo_snd_val]
    exact ⟨fun _ hy ↦ m.1.blocks_pos hy, m.1.blocks_sum, m.2.isLt⟩
  rw [levelToPopP4Perm, dite_eq_left_of_eq_true (eq_true hm_lt),
    dite_eq_right_of_eq_false (eq_false hl1), dite_eq_left_of_eq_true (eq_true hl2)]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hpref)]
  exact congrArg (perm21.directSum ∘ levelToPopP4Perm j)
    (markedSigma_ext (Composition.ext hdrop) (markAppendTwo_snd_val m))

/-- Inductive clause `g(c + 1̄ + 1̄) = 21[f(c), 1]` for nonempty `c ∈ 𝒞_{j+1}`. -/
@[simp, grind =] theorem levelToPopP4Perm_markLevelOne (j : ℕ) (c : Composition (j + 1)) :
    levelToPopP4Perm (j + 2) (markLevelOne c) =
      (compToPopP3Perm (Nat.succ_pos j) c).skewSum perm1 := by
  have hm_lt : ¬ (markLevelOne c).2.val + 2 < (markLevelOne c).1.blocks.length := by
    rw [markLevelOne_snd_val, markLevelOne_fst, appendOne_length, appendOne_length]
    omega
  have hl1 : (markLevelOne c).1.blocks.getLast? = some 1 := by
    simp [markLevelOne_fst, appendOne_blocks, List.append_assoc]
  have hdrop2 : (markLevelOne c).1.blocks.dropLast.dropLast = c.blocks := by
    simp [markLevelOne_fst, appendOne_blocks]
  have hpref2 : (∀ y ∈ (markLevelOne c).1.blocks.dropLast.dropLast, 0 < y) ∧
      (markLevelOne c).1.blocks.dropLast.dropLast.sum = j + 1 := by
    rw [hdrop2]
    exact ⟨fun _ hy ↦ c.blocks_pos hy, c.blocks_sum⟩
  rw [levelToPopP4Perm, dite_eq_right_of_eq_false (eq_false hm_lt),
    dite_eq_left_of_eq_true (eq_true hl1)]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hpref2)]
  exact congrArg (fun x ↦ (compToPopP3Perm (Nat.succ_pos j) x).skewSum perm1)
    (Composition.ext hdrop2)

/-- Inductive clause `g(c + 2̄ + 2̄) = 3142[1, 1, f(c), 1]` for nonempty `c ∈ 𝒞_{i+1}`. -/
@[simp, grind =] theorem levelToPopP4Perm_markLevelTwo (i : ℕ) (c : Composition (i + 1)) :
    levelToPopP4Perm (i + 4) (markLevelTwo c) =
      perm3142.inflate ![perm1, perm1, compToPopP3Perm (Nat.succ_pos i) c, perm1] := by
  have hm_lt : ¬ (markLevelTwo c).2.val + 2 < (markLevelTwo c).1.blocks.length := by
    rw [markLevelTwo_snd_val, markLevelTwo_fst, appendTwo_length, appendTwo_length]
    omega
  have hl1 : ¬ (markLevelTwo c).1.blocks.getLast? = some 1 := by
    simp [markLevelTwo_fst, appendTwo_blocks, List.append_assoc]
  have hl2 : (markLevelTwo c).1.blocks.getLast? = some 2 := by
    simp [markLevelTwo_fst, appendTwo_blocks, List.append_assoc]
  have hdrop2 : (markLevelTwo c).1.blocks.dropLast.dropLast = c.blocks := by
    simp [markLevelTwo_fst, appendTwo_blocks]
  have hpref2 : (∀ y ∈ (markLevelTwo c).1.blocks.dropLast.dropLast, 0 < y) ∧
      (markLevelTwo c).1.blocks.dropLast.dropLast.sum = i + 1 := by
    rw [hdrop2]
    exact ⟨fun _ hy ↦ c.blocks_pos hy, c.blocks_sum⟩
  rw [levelToPopP4Perm, dite_eq_right_of_eq_false (eq_false hm_lt),
    dite_eq_right_of_eq_false (eq_false hl1), dite_eq_left_of_eq_true (eq_true hl2)]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hpref2)]
  exact congrArg
    (fun x ↦ perm3142.inflate ![perm1, perm1, compToPopP3Perm (Nat.succ_pos i) x, perm1])
    (Composition.ext hdrop2)

/-- Soundness of `levelToPopP4Perm`: for `n ≥ 1`, every `m ∈ ℒ_{n+1}` maps into `Av_n(P_4)`. -/
theorem levelToPopP4Perm_mem_avoidsPOPOfSize {n : ℕ} (hn : 1 ≤ n)
    {m : Σ c : Composition (n + 1), Fin (c.blocks.length - 1)} (hm : m ∈ markedComps (n + 1)) :
    levelToPopP4Perm n m ∈ avoidsPOPOfSize n popP4 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | k
    · omega
    · obtain ⟨hunion, _⟩ := markedComps_partition 2
      rw [hunion, markedSet_small_empty.2.2.1, markedSet_small_empty.2.2.2.1,
        markedSet_small_empty.2.2.2.2.2, markedSetC_eq_map 0, compSetC_zero,
        Finset.map_singleton] at hm
      simp only [Finset.empty_union, Finset.union_empty, Finset.mem_singleton] at hm
      subst hm
      rw [markLevelOneEmb_apply, levelToPopP4Perm_base_one,
        table6_avoidsPOP_popP4_checks.2.2.2.2.1]
      simp
    · obtain ⟨hunion, _⟩ := markedComps_partition 3
      rw [hunion, markedSet_small_empty.2.2.2.2.1, markedSetD_three,
        Finset.union_empty, Finset.union_empty, markedSetA_eq_map 2, markedSetC_eq_map 1,
        Finset.mem_union, Finset.mem_map, Finset.mem_map] at hm
      rcases hm with ⟨m', hm', rfl⟩ | ⟨c, hc, rfl⟩
      · rw [markAppendOneEmb_apply, levelToPopP4Perm_markAppendOne]
        have hm'_av := ih 1 (by omega) (by omega) hm'
        rw [mem_avoidsPOPOfSize] at hm'_av ⊢
        exact ⟨by simp [size_directSum, size_perm1, hm'_av.1],
          (avoidsPOP_popP4_directSum_perm1_left_iff _).mpr hm'_av.2⟩
      · rw [markLevelOneEmb_apply, levelToPopP4Perm_markLevelOne]
        rw [compSetC_one, Finset.mem_singleton] at hc
        subst hc
        rw [compToPopP3Perm_single_one, mem_avoidsPOPOfSize]
        have hp1 : perm1.AvoidsPOP popP3 :=
          (mem_avoidsPOPOfSize.mp (by rw [table6_avoidsPOP_popP3_checks.2.2.2.2.1]; simp)).2
        exact ⟨by simp [size_skewSum, size_perm1],
          (avoidsPOP_popP4_skewSum_perm1_right_iff perm1).mpr hp1⟩
    · obtain ⟨hunion, _⟩ := markedComps_partition 4
      rw [hunion] at hm
      simp only [Finset.mem_union] at hm
      rcases hm with ((hmA | hmB) | hmC) | hmD
      · rw [markedSetA_eq_map 3, Finset.mem_map] at hmA
        rcases hmA with ⟨m', hm', rfl⟩
        rw [markAppendOneEmb_apply, levelToPopP4Perm_markAppendOne]
        have hm'_av := ih 2 (by omega) (by omega) hm'
        rw [mem_avoidsPOPOfSize] at hm'_av ⊢
        exact ⟨by simp [size_directSum, size_perm1, hm'_av.1],
          (avoidsPOP_popP4_directSum_perm1_left_iff _).mpr hm'_av.2⟩
      · rw [markedSetB_eq_map 2, Finset.mem_map] at hmB
        rcases hmB with ⟨m', hm', rfl⟩
        rw [markAppendTwoEmb_apply, levelToPopP4Perm_markAppendTwo]
        have hm'_av := ih 1 (by omega) (by omega) hm'
        rw [mem_avoidsPOPOfSize] at hm'_av ⊢
        exact ⟨by simp [size_directSum, size_perm21, hm'_av.1],
          (avoidsPOP_popP4_directSum_perm21_left_iff _).mpr hm'_av.2⟩
      · rw [markedSetC_eq_map 2, Finset.mem_map] at hmC
        rcases hmC with ⟨c, hc, rfl⟩
        rw [markLevelOneEmb_apply, levelToPopP4Perm_markLevelOne, mem_avoidsPOPOfSize]
        refine ⟨by simp [size_skewSum, size_perm1, size_compToPopP3Perm (by decide) hc], ?_⟩
        exact (avoidsPOP_popP4_skewSum_perm1_right_iff _).mpr
          (avoidsPOP_compToPopP3Perm (by decide) c)
      · rw [markedSetD_eq_map 0, compSetC_zero, Finset.map_singleton, Finset.mem_singleton] at hmD
        subst hmD
        rw [markLevelTwoEmb_apply, levelToPopP4Perm_base_two,
          table6_avoidsPOP_popP4_checks.2.2.2.2.2.2.1, permsOfSize_three_eq]
        simp
    · obtain ⟨hunion, _⟩ := markedComps_partition (k + 5)
      rw [hunion] at hm
      simp only [Finset.mem_union] at hm
      rcases hm with ((hmA | hmB) | hmC) | hmD
      · rw [markedSetA_eq_map (k + 4), Finset.mem_map] at hmA
        rcases hmA with ⟨m', hm', rfl⟩
        rw [markAppendOneEmb_apply, levelToPopP4Perm_markAppendOne]
        have hm'_av := ih (k + 3) (by omega) (by omega) hm'
        rw [mem_avoidsPOPOfSize] at hm'_av ⊢
        exact ⟨by simp [size_directSum, size_perm1, hm'_av.1]; omega,
          (avoidsPOP_popP4_directSum_perm1_left_iff _).mpr hm'_av.2⟩
      · rw [markedSetB_eq_map (k + 3), Finset.mem_map] at hmB
        rcases hmB with ⟨m', hm', rfl⟩
        rw [markAppendTwoEmb_apply, levelToPopP4Perm_markAppendTwo]
        have hm'_av := ih (k + 2) (by omega) (by omega) hm'
        rw [mem_avoidsPOPOfSize] at hm'_av ⊢
        exact ⟨by simp [size_directSum, size_perm21, hm'_av.1]; omega,
          (avoidsPOP_popP4_directSum_perm21_left_iff _).mpr hm'_av.2⟩
      · rw [markedSetC_eq_map (k + 3), Finset.mem_map] at hmC
        rcases hmC with ⟨c, hc, rfl⟩
        rw [markLevelOneEmb_apply, levelToPopP4Perm_markLevelOne, mem_avoidsPOPOfSize]
        refine ⟨by simp [size_skewSum, size_perm1, size_compToPopP3Perm (by omega) hc], ?_⟩
        exact (avoidsPOP_popP4_skewSum_perm1_right_iff _).mpr
          (avoidsPOP_compToPopP3Perm (by omega) c)
      · rw [markedSetD_eq_map (k + 1), Finset.mem_map] at hmD
        rcases hmD with ⟨c, hc, rfl⟩
        rw [markLevelTwoEmb_apply, levelToPopP4Perm_markLevelTwo, mem_avoidsPOPOfSize]
        refine ⟨?_, (avoidsPOP_popP4_inflate_perm3142_iff _).mpr
          (avoidsPOP_compToPopP3Perm (by omega) c)⟩
        rw [size_inflate_perm3142, size_compToPopP3Perm (by omega) hc]
        omega

private lemma levelToPopP4Perm_branch_images {n : ℕ} (hn : 4 ≤ n)
    {m : Σ c : Composition (n + 1), Fin (c.blocks.length - 1)} (hm : m ∈ markedComps (n + 1)) :
    (m ∈ markedSetA (n + 1) → levelToPopP4Perm n m ∈ popP4SetA n) ∧
    (m ∈ markedSetB (n + 1) → levelToPopP4Perm n m ∈ popP4SetB n) ∧
    (m ∈ markedSetC (n + 1) → levelToPopP4Perm n m ∈ popP4SetC n) ∧
    (m ∈ markedSetD (n + 1) → levelToPopP4Perm n m ∈ popP4SetD n) := by
  rcases n with _ | _ | _ | _ | k
  · omega
  · omega
  · omega
  · omega
  · refine ⟨fun hmA ↦ ?_, fun hmB ↦ ?_, fun hmC ↦ ?_, fun hmD ↦ ?_⟩
    · rw [markedSetA_eq_map (k + 4), Finset.mem_map] at hmA
      rcases hmA with ⟨m', hm', rfl⟩
      rw [markAppendOneEmb_apply, levelToPopP4Perm_markAppendOne, mem_popP4SetA]
      exact ⟨levelToPopP4Perm (k + 3) m',
        levelToPopP4Perm_mem_avoidsPOPOfSize (by omega) hm', rfl⟩
    · rw [markedSetB_eq_map (k + 3), Finset.mem_map] at hmB
      rcases hmB with ⟨m', hm', rfl⟩
      rw [markAppendTwoEmb_apply, levelToPopP4Perm_markAppendTwo, mem_popP4SetB]
      exact ⟨levelToPopP4Perm (k + 2) m',
        levelToPopP4Perm_mem_avoidsPOPOfSize (by omega) hm', rfl⟩
    · rw [markedSetC_eq_map (k + 3), Finset.mem_map] at hmC
      rcases hmC with ⟨c, hc, rfl⟩
      rw [markLevelOneEmb_apply, levelToPopP4Perm_markLevelOne, mem_popP4SetC]
      refine ⟨compToPopP3Perm (by omega) c, mem_avoidsPOPOfSize.mpr
        ⟨size_compToPopP3Perm (by omega) hc, avoidsPOP_compToPopP3Perm (by omega) c⟩, rfl⟩
    · rw [markedSetD_eq_map (k + 1), Finset.mem_map] at hmD
      rcases hmD with ⟨c, hc, rfl⟩
      rw [markLevelTwoEmb_apply, levelToPopP4Perm_markLevelTwo, mem_popP4SetD]
      refine ⟨compToPopP3Perm (by omega) c, mem_avoidsPOPOfSize.mpr
        ⟨size_compToPopP3Perm (by omega) hc, avoidsPOP_compToPopP3Perm (by omega) c⟩, rfl⟩

private lemma not_isSumDecomposable_perm312 : ¬ perm312.IsSumReducible := by
  decide

/-- Injectivity of `levelToPopP4Perm` on `markedComps (n + 1)` for `n ≥ 1`. -/
theorem levelToPopP4Perm_injective {n : ℕ} (hn : 1 ≤ n)
    {m₁ m₂ : Σ c : Composition (n + 1), Fin (c.blocks.length - 1)}
    (hm₁ : m₁ ∈ markedComps (n + 1)) (hm₂ : m₂ ∈ markedComps (n + 1))
    (heq : levelToPopP4Perm n m₁ = levelToPopP4Perm n m₂) : m₁ = m₂ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | k
    · omega
    · obtain ⟨hunion, _⟩ := markedComps_partition 2
      rw [hunion, markedSet_small_empty.2.2.1, markedSet_small_empty.2.2.2.1,
        markedSet_small_empty.2.2.2.2.2, markedSetC_eq_map 0, compSetC_zero,
        Finset.map_singleton] at hm₁ hm₂
      simp only [Finset.empty_union, Finset.union_empty, Finset.mem_singleton] at hm₁ hm₂
      rw [hm₁, hm₂]
    · obtain ⟨hunion, _⟩ := markedComps_partition 3
      rw [hunion, markedSet_small_empty.2.2.2.2.1, markedSetD_three,
        Finset.union_empty, Finset.union_empty, markedSetA_eq_map 2, markedSetC_eq_map 1,
        Finset.mem_union, Finset.mem_map, Finset.mem_map] at hm₁ hm₂
      rcases hm₁ with ⟨a₁, ha₁, rfl⟩ | ⟨c₁, hc₁, rfl⟩ <;>
        rcases hm₂ with ⟨a₂, ha₂, rfl⟩ | ⟨c₂, hc₂, rfl⟩
      · simp only [markAppendOneEmb_apply, levelToPopP4Perm_markAppendOne] at heq
        exact congrArg (markAppendOneEmb _) (ih 1 (by omega) (by omega) ha₁ ha₂
          ((directSum_inj_of_size_eq rfl heq).2))
      · simp only [markAppendOneEmb_apply, markLevelOneEmb_apply,
          levelToPopP4Perm_markAppendOne, levelToPopP4Perm_markLevelOne] at heq
        exact absurd ⟨isSumReducible_directSum perm1 (levelToPopP4Perm 1 a₁),
          (isSkewReducible_iff_exists_skewSum _).mpr ⟨_, perm1, heq⟩⟩
          (not_isSumReducible_and_isSkewReducible _)
      · simp only [markAppendOneEmb_apply, markLevelOneEmb_apply,
          levelToPopP4Perm_markAppendOne, levelToPopP4Perm_markLevelOne] at heq
        exact absurd ⟨isSumReducible_directSum perm1 (levelToPopP4Perm 1 a₂),
          (isSkewReducible_iff_exists_skewSum _).mpr ⟨_, perm1, heq.symm⟩⟩
          (not_isSumReducible_and_isSkewReducible _)
      · rw [compSetC_one, Finset.mem_singleton] at hc₁ hc₂
        rw [hc₁, hc₂]
    · obtain ⟨hunion, _⟩ := markedComps_partition 4
      rw [hunion] at hm₁ hm₂
      simp only [Finset.mem_union] at hm₁ hm₂
      rcases hm₁ with ((hm₁ | hm₁) | hm₁) | hm₁ <;>
        rcases hm₂ with ((hm₂ | hm₂) | hm₂) | hm₂
      · rw [markedSetA_eq_map 3, Finset.mem_map] at hm₁ hm₂
        rcases hm₁ with ⟨a₁, ha₁, rfl⟩; rcases hm₂ with ⟨a₂, ha₂, rfl⟩
        simp only [markAppendOneEmb_apply, levelToPopP4Perm_markAppendOne] at heq
        exact congrArg (markAppendOneEmb _) (ih 2 (by omega) (by omega) ha₁ ha₂
          ((directSum_inj_of_size_eq rfl heq).2))
      · rw [markedSetA_eq_map 3, Finset.mem_map] at hm₁
        rw [markedSetB_eq_map 2, Finset.mem_map] at hm₂
        rcases hm₁ with ⟨a₁, _, rfl⟩; rcases hm₂ with ⟨b₂, _, rfl⟩
        simp only [markAppendOneEmb_apply, markAppendTwoEmb_apply,
          levelToPopP4Perm_markAppendOne, levelToPopP4Perm_markAppendTwo] at heq
        have hbad := (directSum_inj_of_isSumIrreducible_left
          isSumIrreducible_perm1 isSumIrreducible_perm21 heq).1
        have hsz := congrArg PatternPerm.size hbad; simp at hsz
      · rw [markedSetA_eq_map 3, Finset.mem_map] at hm₁
        rw [markedSetC_eq_map 2, Finset.mem_map] at hm₂
        rcases hm₁ with ⟨a₁, _, rfl⟩; rcases hm₂ with ⟨c₂, _, rfl⟩
        simp only [markAppendOneEmb_apply, markLevelOneEmb_apply,
          levelToPopP4Perm_markAppendOne, levelToPopP4Perm_markLevelOne] at heq
        exact absurd ⟨isSumReducible_directSum perm1 (levelToPopP4Perm 2 a₁),
          (isSkewReducible_iff_exists_skewSum _).mpr ⟨_, perm1, heq⟩⟩
          (not_isSumReducible_and_isSkewReducible _)
      · rw [markedSetA_eq_map 3, Finset.mem_map] at hm₁
        rw [markedSetD_eq_map 0, compSetC_zero, Finset.map_singleton, Finset.mem_singleton] at hm₂
        rcases hm₁ with ⟨a₁, _, rfl⟩; subst hm₂
        have hbase : levelToPopP4Perm (0 + 1 + 1 + 1) (markLevelTwo (Composition.ones 0)) =
            perm312 := levelToPopP4Perm_base_two
        simp only [markAppendOneEmb_apply, markLevelTwoEmb_apply,
          levelToPopP4Perm_markAppendOne, hbase] at heq
        have hdec : perm312.IsSumReducible := heq ▸ isSumReducible_directSum _ _
        exact absurd hdec not_isSumDecomposable_perm312
      · rw [markedSetB_eq_map 2, Finset.mem_map] at hm₁
        rw [markedSetA_eq_map 3, Finset.mem_map] at hm₂
        rcases hm₁ with ⟨b₁, _, rfl⟩; rcases hm₂ with ⟨a₂, _, rfl⟩
        simp only [markAppendOneEmb_apply, markAppendTwoEmb_apply,
          levelToPopP4Perm_markAppendOne, levelToPopP4Perm_markAppendTwo] at heq
        have hbad := (directSum_inj_of_isSumIrreducible_left
          isSumIrreducible_perm21 isSumIrreducible_perm1 heq).1
        have hsz := congrArg PatternPerm.size hbad; simp at hsz
      · rw [markedSetB_eq_map 2, Finset.mem_map] at hm₁ hm₂
        rcases hm₁ with ⟨b₁, hb₁, rfl⟩; rcases hm₂ with ⟨b₂, hb₂, rfl⟩
        simp only [markAppendTwoEmb_apply, levelToPopP4Perm_markAppendTwo] at heq
        exact congrArg (markAppendTwoEmb _) (ih 1 (by omega) (by omega) hb₁ hb₂
          ((directSum_inj_of_size_eq rfl heq).2))
      · rw [markedSetB_eq_map 2, Finset.mem_map] at hm₁
        rw [markedSetC_eq_map 2, Finset.mem_map] at hm₂
        rcases hm₁ with ⟨b₁, _, rfl⟩; rcases hm₂ with ⟨c₂, _, rfl⟩
        simp only [markAppendTwoEmb_apply, markLevelOneEmb_apply,
          levelToPopP4Perm_markAppendTwo, levelToPopP4Perm_markLevelOne] at heq
        exact absurd ⟨isSumReducible_directSum perm21 (levelToPopP4Perm 1 b₁),
          (isSkewReducible_iff_exists_skewSum _).mpr ⟨_, perm1, heq⟩⟩
          (not_isSumReducible_and_isSkewReducible _)
      · rw [markedSetB_eq_map 2, Finset.mem_map] at hm₁
        rw [markedSetD_eq_map 0, compSetC_zero, Finset.map_singleton, Finset.mem_singleton] at hm₂
        rcases hm₁ with ⟨b₁, _, rfl⟩; subst hm₂
        have hbase : levelToPopP4Perm (0 + 1 + 1 + 1) (markLevelTwo (Composition.ones 0)) =
            perm312 := levelToPopP4Perm_base_two
        simp only [markAppendTwoEmb_apply, markLevelTwoEmb_apply,
          levelToPopP4Perm_markAppendTwo, hbase] at heq
        have hdec : perm312.IsSumReducible := heq ▸ isSumReducible_directSum _ _
        exact absurd hdec not_isSumDecomposable_perm312
      · rw [markedSetC_eq_map 2, Finset.mem_map] at hm₁
        rw [markedSetA_eq_map 3, Finset.mem_map] at hm₂
        rcases hm₁ with ⟨c₁, _, rfl⟩; rcases hm₂ with ⟨a₂, _, rfl⟩
        simp only [markAppendOneEmb_apply, markLevelOneEmb_apply,
          levelToPopP4Perm_markAppendOne, levelToPopP4Perm_markLevelOne] at heq
        exact absurd ⟨isSumReducible_directSum perm1 (levelToPopP4Perm 2 a₂),
          (isSkewReducible_iff_exists_skewSum _).mpr ⟨_, perm1, heq.symm⟩⟩
          (not_isSumReducible_and_isSkewReducible _)
      · rw [markedSetC_eq_map 2, Finset.mem_map] at hm₁
        rw [markedSetB_eq_map 2, Finset.mem_map] at hm₂
        rcases hm₁ with ⟨c₁, _, rfl⟩; rcases hm₂ with ⟨b₂, _, rfl⟩
        simp only [markAppendTwoEmb_apply, markLevelOneEmb_apply,
          levelToPopP4Perm_markAppendTwo, levelToPopP4Perm_markLevelOne] at heq
        exact absurd ⟨isSumReducible_directSum perm21 (levelToPopP4Perm 1 b₂),
          (isSkewReducible_iff_exists_skewSum _).mpr ⟨_, perm1, heq.symm⟩⟩
          (not_isSumReducible_and_isSkewReducible _)
      · rw [markedSetC_eq_map 2, Finset.mem_map] at hm₁ hm₂
        rcases hm₁ with ⟨c₁, hc₁, rfl⟩; rcases hm₂ with ⟨c₂, hc₂, rfl⟩
        simp only [markLevelOneEmb_apply, levelToPopP4Perm_markLevelOne] at heq
        have hf := (skewSum_inj_of_isSkewIrreducible_right
          isSkewIrreducible_perm1 isSkewIrreducible_perm1 heq).1
        exact congrArg (markLevelOneEmb _) (compToPopP3Perm_injective (by decide) hc₁ hc₂ hf)
      · rw [markedSetC_eq_map 2, Finset.mem_map] at hm₁
        rw [markedSetD_eq_map 0, compSetC_zero, Finset.map_singleton, Finset.mem_singleton] at hm₂
        rcases hm₁ with ⟨c₁, hc₁, rfl⟩; subst hm₂
        have hbase : levelToPopP4Perm (0 + 1 + 1 + 1) (markLevelTwo (Composition.ones 0)) =
            perm312 := levelToPopP4Perm_base_two
        simp only [markLevelOneEmb_apply, markLevelTwoEmb_apply,
          levelToPopP4Perm_markLevelOne, hbase] at heq
        have hc1_sz := size_compToPopP3Perm (by decide : 1 ≤ 2) hc₁
        rcases eq_of_size_eq_two hc1_sz with h12 | h21
        · rw [h12] at heq; exact absurd heq (by decide)
        · rw [h21] at heq; exact absurd heq (by decide)
      · rw [markedSetD_eq_map 0, compSetC_zero, Finset.map_singleton, Finset.mem_singleton] at hm₁
        rw [markedSetA_eq_map 3, Finset.mem_map] at hm₂
        subst hm₁; rcases hm₂ with ⟨a₂, _, rfl⟩
        have hbase : levelToPopP4Perm (0 + 1 + 1 + 1) (markLevelTwo (Composition.ones 0)) =
            perm312 := levelToPopP4Perm_base_two
        simp only [markAppendOneEmb_apply, markLevelTwoEmb_apply,
          levelToPopP4Perm_markAppendOne, hbase] at heq
        have hdec : perm312.IsSumReducible :=
          heq.symm ▸ (isSumReducible_iff_exists_directSum _).mpr ⟨_, _, rfl⟩
        exact absurd hdec not_isSumDecomposable_perm312
      · rw [markedSetD_eq_map 0, compSetC_zero, Finset.map_singleton, Finset.mem_singleton] at hm₁
        rw [markedSetB_eq_map 2, Finset.mem_map] at hm₂
        subst hm₁; rcases hm₂ with ⟨b₂, _, rfl⟩
        have hbase : levelToPopP4Perm (0 + 1 + 1 + 1) (markLevelTwo (Composition.ones 0)) =
            perm312 := levelToPopP4Perm_base_two
        simp only [markAppendTwoEmb_apply, markLevelTwoEmb_apply,
          levelToPopP4Perm_markAppendTwo, hbase] at heq
        have hdec : perm312.IsSumReducible :=
          heq.symm ▸ (isSumReducible_iff_exists_directSum _).mpr ⟨_, _, rfl⟩
        exact absurd hdec not_isSumDecomposable_perm312
      · rw [markedSetD_eq_map 0, compSetC_zero, Finset.map_singleton, Finset.mem_singleton] at hm₁
        rw [markedSetC_eq_map 2, Finset.mem_map] at hm₂
        subst hm₁; rcases hm₂ with ⟨c₂, hc₂, rfl⟩
        have hbase : levelToPopP4Perm (0 + 1 + 1 + 1) (markLevelTwo (Composition.ones 0)) =
            perm312 := levelToPopP4Perm_base_two
        simp only [markLevelOneEmb_apply, markLevelTwoEmb_apply,
          levelToPopP4Perm_markLevelOne, hbase] at heq
        have hc2_sz := size_compToPopP3Perm (by decide : 1 ≤ 2) hc₂
        rcases eq_of_size_eq_two hc2_sz with h12 | h21
        · rw [h12] at heq; exact absurd heq (by decide)
        · rw [h21] at heq; exact absurd heq (by decide)
      · rw [markedSetD_eq_map 0, compSetC_zero, Finset.map_singleton, Finset.mem_singleton] at hm₁
        rw [markedSetD_eq_map 0, compSetC_zero, Finset.map_singleton, Finset.mem_singleton] at hm₂
        rw [hm₁, hm₂]
    · have heq' : levelToPopP4Perm (k + 4) m₁ = levelToPopP4Perm (k + 4) m₂ := heq
      obtain ⟨hunion_m, _⟩ := markedComps_partition (k + 5)
      obtain ⟨_, hAB, hAC, hAD, hBC, hBD, hCD⟩ := avoidsPOP_popP4_partition (n := k + 4) (by omega)
      have hb₁ := levelToPopP4Perm_branch_images (n := k + 4) (by omega) hm₁
      have hb₂ := levelToPopP4Perm_branch_images (n := k + 4) (by omega) hm₂
      rw [hunion_m] at hm₁ hm₂
      simp only [Finset.mem_union] at hm₁ hm₂
      rcases hm₁ with ((hm₁ | hm₁) | hm₁) | hm₁ <;>
        rcases hm₂ with ((hm₂ | hm₂) | hm₂) | hm₂
      · rw [markedSetA_eq_map (k + 4), Finset.mem_map] at hm₁ hm₂
        rcases hm₁ with ⟨a₁, ha₁, rfl⟩; rcases hm₂ with ⟨a₂, ha₂, rfl⟩
        simp only [markAppendOneEmb_apply, levelToPopP4Perm_markAppendOne] at heq'
        exact congrArg (markAppendOneEmb _) (ih (k + 3) (by omega) (by omega) ha₁ ha₂
          ((directSum_inj_of_size_eq rfl heq').2))
      · exact False.elim (Finset.disjoint_left.mp hAB (hb₁.1 hm₁) (heq'.symm ▸ hb₂.2.1 hm₂))
      · exact False.elim (Finset.disjoint_left.mp hAC (hb₁.1 hm₁) (heq'.symm ▸ hb₂.2.2.1 hm₂))
      · exact False.elim (Finset.disjoint_left.mp hAD (hb₁.1 hm₁) (heq'.symm ▸ hb₂.2.2.2 hm₂))
      · exact False.elim (Finset.disjoint_left.mp hAB (hb₂.1 hm₂) (heq' ▸ hb₁.2.1 hm₁))
      · rw [markedSetB_eq_map (k + 3), Finset.mem_map] at hm₁ hm₂
        rcases hm₁ with ⟨b₁, hb₁', rfl⟩; rcases hm₂ with ⟨b₂, hb₂', rfl⟩
        simp only [markAppendTwoEmb_apply, levelToPopP4Perm_markAppendTwo] at heq'
        exact congrArg (markAppendTwoEmb _) (ih (k + 2) (by omega) (by omega) hb₁' hb₂'
          ((directSum_inj_of_size_eq rfl heq').2))
      · exact False.elim (Finset.disjoint_left.mp hBC (hb₁.2.1 hm₁) (heq'.symm ▸ hb₂.2.2.1 hm₂))
      · exact False.elim (Finset.disjoint_left.mp hBD (hb₁.2.1 hm₁) (heq'.symm ▸ hb₂.2.2.2 hm₂))
      · exact False.elim (Finset.disjoint_left.mp hAC (hb₂.1 hm₂) (heq' ▸ hb₁.2.2.1 hm₁))
      · exact False.elim (Finset.disjoint_left.mp hBC (hb₂.2.1 hm₂) (heq' ▸ hb₁.2.2.1 hm₁))
      · rw [markedSetC_eq_map (k + 3), Finset.mem_map] at hm₁ hm₂
        rcases hm₁ with ⟨c₁, hc₁, rfl⟩; rcases hm₂ with ⟨c₂, hc₂, rfl⟩
        simp only [markLevelOneEmb_apply, levelToPopP4Perm_markLevelOne] at heq'
        have hf := (skewSum_inj_of_isSkewIrreducible_right
          isSkewIrreducible_perm1 isSkewIrreducible_perm1 heq').1
        exact congrArg (markLevelOneEmb _) (compToPopP3Perm_injective (by omega) hc₁ hc₂ hf)
      · exact False.elim (Finset.disjoint_left.mp hCD (hb₁.2.2.1 hm₁) (heq'.symm ▸ hb₂.2.2.2 hm₂))
      · exact False.elim (Finset.disjoint_left.mp hAD (hb₂.1 hm₂) (heq' ▸ hb₁.2.2.2 hm₁))
      · exact False.elim (Finset.disjoint_left.mp hBD (hb₂.2.1 hm₂) (heq' ▸ hb₁.2.2.2 hm₁))
      · exact False.elim (Finset.disjoint_left.mp hCD (hb₂.2.2.1 hm₂) (heq' ▸ hb₁.2.2.2 hm₁))
      · rw [markedSetD_eq_map (k + 1), Finset.mem_map] at hm₁ hm₂
        rcases hm₁ with ⟨c₁, hc₁, rfl⟩; rcases hm₂ with ⟨c₂, hc₂, rfl⟩
        simp only [markLevelTwoEmb_apply, levelToPopP4Perm_markLevelTwo] at heq'
        have hblocks := inflate_blocks_unique_of_four_le isSimplePerm_perm3142 (by decide) heq'
        have hf : compToPopP3Perm (Nat.succ_pos k) c₁ = compToPopP3Perm (Nat.succ_pos k) c₂ := by
          simpa using congrFun hblocks 2
        exact congrArg (markLevelTwoEmb _) (compToPopP3Perm_injective (by omega) hc₁ hc₂ hf)

/-- Subtype restriction `levelToPopP4 : markedComps (n + 1) → avoidsPOPOfSize n popP4`. -/
def levelToPopP4 {n : ℕ} (hn : 1 ≤ n) (m : markedComps (n + 1)) : avoidsPOPOfSize n popP4 :=
  ⟨levelToPopP4Perm n m.1, levelToPopP4Perm_mem_avoidsPOPOfSize hn m.2⟩

theorem levelToPopP4_def {n : ℕ} (hn : 1 ≤ n) (m : markedComps (n + 1)) :
    levelToPopP4 hn m = ⟨levelToPopP4Perm n m.1, levelToPopP4Perm_mem_avoidsPOPOfSize hn m.2⟩ :=
  by rfl

@[simp, grind =] theorem levelToPopP4_coe {n : ℕ} (hn : 1 ≤ n) (m : markedComps (n + 1)) :
    (levelToPopP4 hn m).1 = levelToPopP4Perm n m.1 := by rfl

theorem levelToPopP4_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (levelToPopP4 hn) :=
  fun m₁ m₂ h ↦ Subtype.ext (levelToPopP4Perm_injective hn m₁.2 m₂.2 (congrArg Subtype.val h))

/-- Explicit repaired bijection `g : ℒ_{n+1} ≃ Av_n(P_4)` for `n ≥ 1` (Theorem 4.6). -/
noncomputable def levelP4Equiv (n : ℕ) (hn : 1 ≤ n) :
    markedComps (n + 1) ≃ avoidsPOPOfSize n popP4 :=
  Equiv.ofBijective (levelToPopP4 hn)
    ((Fintype.bijective_iff_injective_and_card (levelToPopP4 hn)).mpr
      ⟨levelToPopP4_injective hn, by
        simp only [Fintype.card_coe, card_markedComps (n + 1) (by omega),
          card_avoids_popP4 n hn, show n + 1 - 1 = n by omega]⟩)

@[simp, grind =] theorem levelP4Equiv_apply (n : ℕ) (hn : 1 ≤ n) (m : markedComps (n + 1)) :
    (levelP4Equiv n hn m).1 = levelToPopP4Perm n m.1 := by rfl

/-- Explicit inverse $g^{-1} : Av_n(P_4) \to \mathcal{L}_{n+1}$ for `n ≥ 1`. -/
noncomputable def popP4ToLevel {n : ℕ} (hn : 1 ≤ n) :
    avoidsPOPOfSize n popP4 → markedComps (n + 1) :=
  (levelP4Equiv n hn).symm

theorem popP4ToLevel_def {n : ℕ} (hn : 1 ≤ n) :
    @popP4ToLevel n hn = (levelP4Equiv n hn).symm := by rfl

@[simp, grind =] theorem levelP4Equiv_symm_eq {n : ℕ} (hn : 1 ≤ n) :
    (levelP4Equiv n hn).symm = popP4ToLevel hn := by rfl

@[simp, grind =] theorem levelToPopP4_popP4ToLevel {n : ℕ} (hn : 1 ≤ n)
    (π : avoidsPOPOfSize n popP4) :
    levelToPopP4 hn (popP4ToLevel hn π) = π :=
  (levelP4Equiv n hn).apply_symm_apply π

@[simp, grind =] theorem popP4ToLevel_levelToPopP4 {n : ℕ} (hn : 1 ≤ n)
    (m : markedComps (n + 1)) :
    popP4ToLevel hn (levelToPopP4 hn m) = m :=
  (levelP4Equiv n hn).symm_apply_apply m

/-- Base inverse equation `g⁻¹(1) = 1̄ + 1̄`. -/
theorem popP4ToLevel_perm1 :
    (popP4ToLevel Nat.one_pos ⟨perm1, by
      rw [table6_avoidsPOP_popP4_checks.2.2.2.2.1]; simp⟩).1 =
      markLevelOne (Composition.ones 0) := by
  let m : markedComps 2 := ⟨markLevelOne (Composition.ones 0),
    (mem_markedComps_markLevelOne (Composition.ones 0)).mpr (by rw [compSetC_zero]; simp)⟩
  have hm : levelToPopP4 Nat.one_pos m =
      ⟨perm1, by rw [table6_avoidsPOP_popP4_checks.2.2.2.2.1]; simp⟩ :=
    Subtype.ext levelToPopP4Perm_base_one
  rw [← hm]
  exact congrArg Subtype.val (popP4ToLevel_levelToPopP4 Nat.one_pos m)

/-- Base inverse equation `g⁻¹(312) = 2̄ + 2̄`. -/
theorem popP4ToLevel_perm312 :
    (popP4ToLevel (by decide : 1 ≤ 3) ⟨perm312, by
      rw [table6_avoidsPOP_popP4_checks.2.2.2.2.2.2.1, permsOfSize_three_eq]; simp⟩).1 =
      markLevelTwo (Composition.ones 0) := by
  let m : markedComps 4 := ⟨markLevelTwo (Composition.ones 0),
    (mem_markedComps_markLevelTwo (Composition.ones 0)).mpr (by rw [compSetC_zero]; simp)⟩
  have hm : levelToPopP4 (by decide : 1 ≤ 3) m =
      ⟨perm312, by
        rw [table6_avoidsPOP_popP4_checks.2.2.2.2.2.2.1, permsOfSize_three_eq]; simp⟩ :=
    Subtype.ext levelToPopP4Perm_base_two
  rw [← hm]
  exact congrArg Subtype.val (popP4ToLevel_levelToPopP4 (by decide : 1 ≤ 3) m)

/-- Recursive inverse equation `g⁻¹(12[1, σ]) = g⁻¹(σ) + 1`. -/
theorem popP4ToLevel_directSum_perm1 {n : ℕ} (hn : 1 ≤ n) (σ : avoidsPOPOfSize n popP4) :
    (popP4ToLevel (by omega : 1 ≤ n + 1) ⟨perm1.directSum σ.1, by
      have hmem := mem_avoidsPOPOfSize.mp σ.2
      exact mem_avoidsPOPOfSize.mpr ⟨by simp [size_directSum, size_perm1, hmem.1]; omega,
        (avoidsPOP_popP4_directSum_perm1_left_iff σ.1).mpr hmem.2⟩⟩).1 =
      markAppendOne (popP4ToLevel hn σ).1 := by
  have hmemσ := mem_avoidsPOPOfSize.mp σ.2
  have hmem : perm1.directSum σ.1 ∈ avoidsPOPOfSize (n + 1) popP4 :=
    mem_avoidsPOPOfSize.mpr ⟨by simp [size_directSum, size_perm1, hmemσ.1]; omega,
      (avoidsPOP_popP4_directSum_perm1_left_iff σ.1).mpr hmemσ.2⟩
  apply levelToPopP4Perm_injective (by omega : 1 ≤ n + 1) (Subtype.prop _)
    ((mem_markedComps_markAppendOne _).mpr (popP4ToLevel hn σ).2)
  have hL : levelToPopP4Perm (n + 1)
      (popP4ToLevel (by omega : 1 ≤ n + 1) ⟨perm1.directSum σ.1, hmem⟩).1 =
      perm1.directSum σ.1 :=
    congrArg Subtype.val (levelToPopP4_popP4ToLevel (by omega : 1 ≤ n + 1) ⟨_, hmem⟩)
  rw [hL, levelToPopP4Perm_markAppendOne, ← levelToPopP4_coe hn (popP4ToLevel hn σ),
    levelToPopP4_popP4ToLevel]

/-- Recursive inverse equation `g⁻¹(12[21, σ]) = g⁻¹(σ) + 2`. -/
theorem popP4ToLevel_directSum_perm21 {n : ℕ} (hn : 1 ≤ n) (σ : avoidsPOPOfSize n popP4) :
    (popP4ToLevel (by omega : 1 ≤ n + 2) ⟨perm21.directSum σ.1, by
      have hmem := mem_avoidsPOPOfSize.mp σ.2
      exact mem_avoidsPOPOfSize.mpr ⟨by simp [size_directSum, size_perm21, hmem.1]; omega,
        (avoidsPOP_popP4_directSum_perm21_left_iff σ.1).mpr hmem.2⟩⟩).1 =
      markAppendTwo (popP4ToLevel hn σ).1 := by
  have hmemσ := mem_avoidsPOPOfSize.mp σ.2
  have hmem : perm21.directSum σ.1 ∈ avoidsPOPOfSize (n + 2) popP4 :=
    mem_avoidsPOPOfSize.mpr ⟨by simp [size_directSum, size_perm21, hmemσ.1]; omega,
      (avoidsPOP_popP4_directSum_perm21_left_iff σ.1).mpr hmemσ.2⟩
  apply levelToPopP4Perm_injective (by omega : 1 ≤ n + 2) (Subtype.prop _)
    ((mem_markedComps_markAppendTwo _).mpr (popP4ToLevel hn σ).2)
  have hL : levelToPopP4Perm (n + 2)
      (popP4ToLevel (by omega : 1 ≤ n + 2) ⟨perm21.directSum σ.1, hmem⟩).1 =
      perm21.directSum σ.1 :=
    congrArg Subtype.val (levelToPopP4_popP4ToLevel (by omega : 1 ≤ n + 2) ⟨_, hmem⟩)
  rw [hL, levelToPopP4Perm_markAppendTwo, ← levelToPopP4_coe hn (popP4ToLevel hn σ),
    levelToPopP4_popP4ToLevel]

private lemma popP4ToLevel_blocks_eq_of_size_eq {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂)
    (heq : n₁ = n₂) {π : PatternPerm}
    (hp1 : π ∈ avoidsPOPOfSize n₁ popP4) (hp2 : π ∈ avoidsPOPOfSize n₂ popP4) :
    (popP4ToLevel h1 ⟨π, hp1⟩).1.1.blocks = (popP4ToLevel h2 ⟨π, hp2⟩).1.1.blocks ∧
    (popP4ToLevel h1 ⟨π, hp1⟩).1.2.val = (popP4ToLevel h2 ⟨π, hp2⟩).1.2.val := by
  subst heq
  exact ⟨rfl, rfl⟩

/-- General left-factor inverse formula `g⁻¹(12[α₁, α₂]) = g⁻¹(α₂) + |α₁|` when `α₁` is sum
indecomposable (`L2201`). -/
theorem popP4ToLevel_directSum_of_isSumIndecomposable {α₁ α₂ : PatternPerm}
    (hα₁ : α₁.IsSumIrreducible) (hav : (α₁.directSum α₂).AvoidsPOP popP4) :
    let m := (popP4ToLevel (Nat.le_trans α₂.size_pos (by simp [size_directSum]))
      ⟨α₁.directSum α₂, mem_avoidsPOPOfSize.mpr ⟨rfl, hav⟩⟩).1
    let m₂ := (popP4ToLevel α₂.size_pos ⟨α₂, mem_avoidsPOPOfSize.mpr
      ⟨rfl, hav.anti_left (le_directSum_right α₁ α₂)⟩⟩).1
    m.1.blocks = m₂.1.blocks ++ [α₁.size] ∧ m.2.val = m₂.2.val := by
  rcases eq_perm1_or_perm21_of_directSum_avoids_popP4 hα₁ hav with rfl | rfl
  · have hmem₂ : α₂ ∈ avoidsPOPOfSize α₂.size popP4 :=
      mem_avoidsPOPOfSize.mpr ⟨rfl, hav.anti_left (le_directSum_right perm1 α₂)⟩
    have hmem12 : perm1.directSum α₂ ∈ avoidsPOPOfSize (α₂.size + 1) popP4 :=
      mem_avoidsPOPOfSize.mpr ⟨by simp [size_directSum, size_perm1]; omega, hav⟩
    have hsz : (perm1.directSum α₂).size = α₂.size + 1 := by
      simp [size_directSum, size_perm1]; omega
    obtain ⟨hb, hi⟩ := popP4ToLevel_blocks_eq_of_size_eq
      (Nat.le_trans α₂.size_pos (by simp [size_directSum])) (by omega : 1 ≤ α₂.size + 1)
      hsz (mem_avoidsPOPOfSize.mpr ⟨rfl, hav⟩) hmem12
    have hrec := popP4ToLevel_directSum_perm1 α₂.size_pos ⟨α₂, hmem₂⟩
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [hb, hrec, markAppendOne_fst, appendOne_blocks, size_perm1]
    · rw [hi, hrec, markAppendOne_snd_val]
  · have hmem₂ : α₂ ∈ avoidsPOPOfSize α₂.size popP4 :=
      mem_avoidsPOPOfSize.mpr ⟨rfl, hav.anti_left (le_directSum_right perm21 α₂)⟩
    have hmem22 : perm21.directSum α₂ ∈ avoidsPOPOfSize (α₂.size + 2) popP4 :=
      mem_avoidsPOPOfSize.mpr ⟨by simp [size_directSum, size_perm21]; omega, hav⟩
    have hsz : (perm21.directSum α₂).size = α₂.size + 2 := by
      simp [size_directSum, size_perm21]; omega
    obtain ⟨hb, hi⟩ := popP4ToLevel_blocks_eq_of_size_eq
      (Nat.le_trans α₂.size_pos (by simp [size_directSum])) (by omega : 1 ≤ α₂.size + 2)
      hsz (mem_avoidsPOPOfSize.mpr ⟨rfl, hav⟩) hmem22
    have hrec := popP4ToLevel_directSum_perm21 α₂.size_pos ⟨α₂, hmem₂⟩
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [hb, hrec, markAppendTwo_fst, appendTwo_blocks, size_perm21]
    · rw [hi, hrec, markAppendTwo_snd_val]

/-- Recursive inverse equation `g⁻¹(21[σ, 1]) = f⁻¹(σ) + 1̄ + 1̄`. -/
theorem popP4ToLevel_skewSum_perm1 {n : ℕ} (hn : 1 ≤ n) (σ : avoidsPOPOfSize n popP3) :
    (popP4ToLevel (by omega : 1 ≤ n + 1) ⟨σ.1.skewSum perm1, by
      have hmem := mem_avoidsPOPOfSize.mp σ.2
      exact mem_avoidsPOPOfSize.mpr ⟨by simp [size_skewSum, size_perm1, hmem.1],
        (avoidsPOP_popP4_skewSum_perm1_right_iff σ.1).mpr hmem.2⟩⟩).1 =
      markLevelOne (popP3ToComp hn σ).1 := by
  rcases n with _ | j
  · omega
  · have hmemσ := mem_avoidsPOPOfSize.mp σ.2
    have hmem : σ.1.skewSum perm1 ∈ avoidsPOPOfSize (j + 2) popP4 :=
      mem_avoidsPOPOfSize.mpr ⟨by simp [size_skewSum, size_perm1, hmemσ.1],
        (avoidsPOP_popP4_skewSum_perm1_right_iff σ.1).mpr hmemσ.2⟩
    apply levelToPopP4Perm_injective (by omega : 1 ≤ j + 2) (Subtype.prop _)
      ((mem_markedComps_markLevelOne _).mpr (popP3ToComp hn σ).2)
    have hL : levelToPopP4Perm (j + 2)
        (popP4ToLevel (by omega : 1 ≤ j + 2) ⟨σ.1.skewSum perm1, hmem⟩).1 =
        σ.1.skewSum perm1 :=
      congrArg Subtype.val (levelToPopP4_popP4ToLevel (by omega : 1 ≤ j + 2) ⟨_, hmem⟩)
    rw [hL, levelToPopP4Perm_markLevelOne, ← compToPopP3_coe hn (popP3ToComp hn σ),
      compToPopP3_popP3ToComp]

/-- Recursive inverse equation `g⁻¹(3142[1, 1, σ, 1]) = f⁻¹(σ) + 2̄ + 2̄`. -/
theorem popP4ToLevel_inflate_perm3142 {n : ℕ} (hn : 1 ≤ n) (σ : avoidsPOPOfSize n popP3) :
    (popP4ToLevel (by omega : 1 ≤ n + 3) ⟨perm3142.inflate ![perm1, perm1, σ.1, perm1], by
      have hmem := mem_avoidsPOPOfSize.mp σ.2
      refine mem_avoidsPOPOfSize.mpr ⟨?_, (avoidsPOP_popP4_inflate_perm3142_iff σ.1).mpr hmem.2⟩
      rw [size_inflate_perm3142, hmem.1]
      omega⟩).1 =
      markLevelTwo (popP3ToComp hn σ).1 := by
  rcases n with _ | j
  · omega
  · have hmemσ := mem_avoidsPOPOfSize.mp σ.2
    have hmem : perm3142.inflate ![perm1, perm1, σ.1, perm1] ∈ avoidsPOPOfSize (j + 4) popP4 :=
      mem_avoidsPOPOfSize.mpr ⟨by rw [size_inflate_perm3142, hmemσ.1]; omega,
        (avoidsPOP_popP4_inflate_perm3142_iff σ.1).mpr hmemσ.2⟩
    apply levelToPopP4Perm_injective (by omega : 1 ≤ j + 4) (Subtype.prop _)
      ((mem_markedComps_markLevelTwo _).mpr (popP3ToComp hn σ).2)
    have hL : levelToPopP4Perm (j + 4)
        (popP4ToLevel (by omega : 1 ≤ j + 4)
          ⟨perm3142.inflate ![perm1, perm1, σ.1, perm1], hmem⟩).1 =
        perm3142.inflate ![perm1, perm1, σ.1, perm1] :=
      congrArg Subtype.val (levelToPopP4_popP4ToLevel (by omega : 1 ≤ j + 4) ⟨_, hmem⟩)
    rw [hL, levelToPopP4Perm_markLevelTwo, ← compToPopP3_coe hn (popP3ToComp hn σ),
      compToPopP3_popP3ToComp]

/-- Construct a marked composition pair from a list of positive blocks and a valid mark index. -/
def mkMarked {n : ℕ} (l : List ℕ) (hpos : ∀ y ∈ l, 0 < y) (hsum : l.sum = n)
    (i : ℕ) (hi : i < l.length - 1) :
    Σ c : Composition n, Fin (c.blocks.length - 1) :=
  ⟨⟨l, fun hy ↦ hpos _ hy, hsum⟩, ⟨i, hi⟩⟩

theorem mkMarked_def {n : ℕ} (l : List ℕ) (hpos : ∀ y ∈ l, 0 < y) (hsum : l.sum = n)
    (i : ℕ) (hi : i < l.length - 1) :
    mkMarked l hpos hsum i hi = ⟨⟨l, fun hy ↦ hpos _ hy, hsum⟩, ⟨i, hi⟩⟩ := by rfl

@[simp, grind =] theorem mkMarked_fst_blocks {n : ℕ} (l : List ℕ) (hpos : ∀ y ∈ l, 0 < y)
    (hsum : l.sum = n) (i : ℕ) (hi : i < l.length - 1) :
    (mkMarked l hpos hsum i hi).1.blocks = l := by rfl

@[simp, grind =] theorem mkMarked_snd_val {n : ℕ} (l : List ℕ) (hpos : ∀ y ∈ l, 0 < y)
    (hsum : l.sum = n) (i : ℕ) (hi : i < l.length - 1) :
    (mkMarked l hpos hsum i hi).2.val = i := by rfl

/-- Table 7 (`table:av9-g-correspondence`) checks for `n = 1..4` (repaired entries for `n = 4`). -/
theorem table_g_correspondence_checks :
    let m11 : Σ c : Composition 2, Fin (c.blocks.length - 1) :=
      mkMarked [1, 1] (by decide) (by decide) 0 (by decide)
    let m11_1 : Σ c : Composition 3, Fin (c.blocks.length - 1) :=
      mkMarked [1, 1, 1] (by decide) (by decide) 0 (by decide)
    let m1_11 : Σ c : Composition 3, Fin (c.blocks.length - 1) :=
      mkMarked [1, 1, 1] (by decide) (by decide) 1 (by decide)
    let m11_11 : Σ c : Composition 4, Fin (c.blocks.length - 1) :=
      mkMarked [1, 1, 1, 1] (by decide) (by decide) 0 (by decide)
    let m1_11_1 : Σ c : Composition 4, Fin (c.blocks.length - 1) :=
      mkMarked [1, 1, 1, 1] (by decide) (by decide) 1 (by decide)
    let m1_1_11 : Σ c : Composition 4, Fin (c.blocks.length - 1) :=
      mkMarked [1, 1, 1, 1] (by decide) (by decide) 2 (by decide)
    let m11_2 : Σ c : Composition 4, Fin (c.blocks.length - 1) :=
      mkMarked [1, 1, 2] (by decide) (by decide) 0 (by decide)
    let m2_11 : Σ c : Composition 4, Fin (c.blocks.length - 1) :=
      mkMarked [2, 1, 1] (by decide) (by decide) 1 (by decide)
    let m22 : Σ c : Composition 4, Fin (c.blocks.length - 1) :=
      mkMarked [2, 2] (by decide) (by decide) 0 (by decide)
    let m11_111 : Σ c : Composition 5, Fin (c.blocks.length - 1) :=
      mkMarked [1, 1, 1, 1, 1] (by decide) (by decide) 0 (by decide)
    let m1_11_11 : Σ c : Composition 5, Fin (c.blocks.length - 1) :=
      mkMarked [1, 1, 1, 1, 1] (by decide) (by decide) 1 (by decide)
    let m1_1_11_1 : Σ c : Composition 5, Fin (c.blocks.length - 1) :=
      mkMarked [1, 1, 1, 1, 1] (by decide) (by decide) 2 (by decide)
    let m1_1_1_11 : Σ c : Composition 5, Fin (c.blocks.length - 1) :=
      mkMarked [1, 1, 1, 1, 1] (by decide) (by decide) 3 (by decide)
    let m11_2_1 : Σ c : Composition 5, Fin (c.blocks.length - 1) :=
      mkMarked [1, 1, 2, 1] (by decide) (by decide) 0 (by decide)
    let m2_11_1 : Σ c : Composition 5, Fin (c.blocks.length - 1) :=
      mkMarked [2, 1, 1, 1] (by decide) (by decide) 1 (by decide)
    let m22_1 : Σ c : Composition 5, Fin (c.blocks.length - 1) :=
      mkMarked [2, 2, 1] (by decide) (by decide) 0 (by decide)
    let m11_1_2 : Σ c : Composition 5, Fin (c.blocks.length - 1) :=
      mkMarked [1, 1, 1, 2] (by decide) (by decide) 0 (by decide)
    let m1_11_2 : Σ c : Composition 5, Fin (c.blocks.length - 1) :=
      mkMarked [1, 1, 1, 2] (by decide) (by decide) 1 (by decide)
    let m2_1_11 : Σ c : Composition 5, Fin (c.blocks.length - 1) :=
      mkMarked [2, 1, 1, 1] (by decide) (by decide) 2 (by decide)
    let m1_2_11 : Σ c : Composition 5, Fin (c.blocks.length - 1) :=
      mkMarked [1, 2, 1, 1] (by decide) (by decide) 2 (by decide)
    let m1_22 : Σ c : Composition 5, Fin (c.blocks.length - 1) :=
      mkMarked [1, 2, 2] (by decide) (by decide) 1 (by decide)
    levelToPopP4Perm 1 m11 = perm1 ∧
    levelToPopP4Perm 2 m11_1 = perm12 ∧
    levelToPopP4Perm 2 m1_11 = perm21 ∧
    levelToPopP4Perm 3 m11_11 = perm123 ∧
    levelToPopP4Perm 3 m1_11_1 = perm132 ∧
    levelToPopP4Perm 3 m11_2 = perm213 ∧
    levelToPopP4Perm 3 m1_1_11 = perm231 ∧
    levelToPopP4Perm 3 m2_11 = perm321 ∧
    levelToPopP4Perm 3 m22 = perm312 ∧
    levelToPopP4Perm 4 m11_111 = perm1234 ∧
    levelToPopP4Perm 4 m1_11_11 = perm1243 ∧
    levelToPopP4Perm 4 m11_2_1 = perm1324 ∧
    levelToPopP4Perm 4 m1_1_11_1 = perm1342 ∧
    levelToPopP4Perm 4 m2_11_1 = perm1432 ∧
    levelToPopP4Perm 4 m22_1 = perm1423 ∧
    levelToPopP4Perm 4 m11_1_2 = perm2134 ∧
    levelToPopP4Perm 4 m1_11_2 = perm2143 ∧
    levelToPopP4Perm 4 m1_1_1_11 = perm2341 ∧
    levelToPopP4Perm 4 m1_2_11 = perm2431 ∧
    levelToPopP4Perm 4 m2_1_11 = perm3241 ∧
    levelToPopP4Perm 4 m1_22 = perm3142 := by
  intro m11 m11_1 m1_11 m11_11 m1_11_1 m1_1_11 m11_2 m2_11 m22 m11_111 m1_11_11 m1_1_11_1
    m1_1_1_11 m11_2_1 m2_11_1 m22_1 m11_1_2 m1_11_2 m2_1_11 m1_2_11 m1_22
  have hm11 : m11 = markLevelOne (Composition.ones 0) :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendOne_blocks])) (by simp +zetaDelta)
  have hm22 : m22 = markLevelTwo (Composition.ones 0) :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendTwo_blocks])) (by simp +zetaDelta)
  have hm11_1 : m11_1 = markAppendOne m11 :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendOne_blocks])) (by simp +zetaDelta)
  have hm1_11 : m1_11 = markLevelOne ⟨[1], by decide, by decide⟩ :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendOne_blocks])) (by simp +zetaDelta)
  have hm11_11 : m11_11 = markAppendOne m11_1 :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendOne_blocks])) (by simp +zetaDelta)
  have hm1_11_1 : m1_11_1 = markAppendOne m1_11 :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendOne_blocks])) (by simp +zetaDelta)
  have hm11_2 : m11_2 = markAppendTwo m11 :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendTwo_blocks])) (by simp +zetaDelta)
  have hm1_1_11 : m1_1_11 = markLevelOne ⟨[1, 1], by decide, by decide⟩ :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendOne_blocks])) (by simp +zetaDelta)
  have hm2_11 : m2_11 = markLevelOne ⟨[2], by decide, by decide⟩ :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendOne_blocks])) (by simp +zetaDelta)
  have hm11_111 : m11_111 = markAppendOne m11_11 :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendOne_blocks])) (by simp +zetaDelta)
  have hm1_11_11 : m1_11_11 = markAppendOne m1_11_1 :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendOne_blocks])) (by simp +zetaDelta)
  have hm11_2_1 : m11_2_1 = markAppendOne m11_2 :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendOne_blocks])) (by simp +zetaDelta)
  have hm1_1_11_1 : m1_1_11_1 = markAppendOne m1_1_11 :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendOne_blocks])) (by simp +zetaDelta)
  have hm2_11_1 : m2_11_1 = markAppendOne m2_11 :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendOne_blocks])) (by simp +zetaDelta)
  have hm22_1 : m22_1 = markAppendOne m22 :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendOne_blocks])) (by simp +zetaDelta)
  have hm11_1_2 : m11_1_2 = markAppendTwo m11_1 :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendTwo_blocks])) (by simp +zetaDelta)
  have hm1_11_2 : m1_11_2 = markAppendTwo m1_11 :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendTwo_blocks])) (by simp +zetaDelta)
  have hm1_1_1_11 : m1_1_1_11 = markLevelOne ⟨[1, 1, 1], by decide, by decide⟩ :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendOne_blocks])) (by simp +zetaDelta)
  have hm1_2_11 : m1_2_11 = markLevelOne ⟨[1, 2], by decide, by decide⟩ :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendOne_blocks])) (by simp +zetaDelta)
  have hm2_1_11 : m2_1_11 = markLevelOne ⟨[2, 1], by decide, by decide⟩ :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendOne_blocks])) (by simp +zetaDelta)
  have hm1_22 : m1_22 = markLevelTwo ⟨[1], by decide, by decide⟩ :=
    markedSigma_ext (Composition.ext (by simp +zetaDelta [appendTwo_blocks])) (by simp +zetaDelta)
  have g11 : levelToPopP4Perm 1 m11 = perm1 := by
    rw [hm11, levelToPopP4Perm_base_one]
  have g22 : levelToPopP4Perm 3 m22 = perm312 := by
    rw [hm22, levelToPopP4Perm_base_two]
  have g11_1 : levelToPopP4Perm 2 m11_1 = perm12 := by
    rw [hm11_1]; erw [levelToPopP4Perm_markAppendOne 1 m11]; rw [g11]; decide
  have g1_11 : levelToPopP4Perm 2 m1_11 = perm21 := by
    rw [hm1_11]; erw [levelToPopP4Perm_markLevelOne 0 ⟨[1], by decide, by decide⟩]
    rw [table_f_correspondence_checks.1]; decide
  have g11_11 : levelToPopP4Perm 3 m11_11 = perm123 := by
    rw [hm11_11]; erw [levelToPopP4Perm_markAppendOne 2 m11_1]; rw [g11_1]; decide
  have g1_11_1 : levelToPopP4Perm 3 m1_11_1 = perm132 := by
    rw [hm1_11_1]; erw [levelToPopP4Perm_markAppendOne 2 m1_11]; rw [g1_11]; decide
  have g11_2 : levelToPopP4Perm 3 m11_2 = perm213 := by
    rw [hm11_2]; erw [levelToPopP4Perm_markAppendTwo 1 m11]; rw [g11]; decide
  have g1_1_11 : levelToPopP4Perm 3 m1_1_11 = perm231 := by
    rw [hm1_1_11]; erw [levelToPopP4Perm_markLevelOne 1 ⟨[1, 1], by decide, by decide⟩]
    rw [table_f_correspondence_checks.2.1]; decide
  have g2_11 : levelToPopP4Perm 3 m2_11 = perm321 := by
    rw [hm2_11]; erw [levelToPopP4Perm_markLevelOne 1 ⟨[2], by decide, by decide⟩]
    rw [table_f_correspondence_checks.2.2.1]; decide
  have g11_111 : levelToPopP4Perm 4 m11_111 = perm1234 := by
    rw [hm11_111]; erw [levelToPopP4Perm_markAppendOne 3 m11_11]; rw [g11_11]; decide
  have g1_11_11 : levelToPopP4Perm 4 m1_11_11 = perm1243 := by
    rw [hm1_11_11]; erw [levelToPopP4Perm_markAppendOne 3 m1_11_1]; rw [g1_11_1]; decide
  have g11_2_1 : levelToPopP4Perm 4 m11_2_1 = perm1324 := by
    rw [hm11_2_1]; erw [levelToPopP4Perm_markAppendOne 3 m11_2]; rw [g11_2]; decide
  have g1_1_11_1 : levelToPopP4Perm 4 m1_1_11_1 = perm1342 := by
    rw [hm1_1_11_1]; erw [levelToPopP4Perm_markAppendOne 3 m1_1_11]; rw [g1_1_11]; decide
  have g2_11_1 : levelToPopP4Perm 4 m2_11_1 = perm1432 := by
    rw [hm2_11_1]; erw [levelToPopP4Perm_markAppendOne 3 m2_11]; rw [g2_11]; decide
  have g22_1 : levelToPopP4Perm 4 m22_1 = perm1423 := by
    rw [hm22_1]; erw [levelToPopP4Perm_markAppendOne 3 m22]; rw [g22]; decide
  have g11_1_2 : levelToPopP4Perm 4 m11_1_2 = perm2134 := by
    rw [hm11_1_2]; erw [levelToPopP4Perm_markAppendTwo 2 m11_1]; rw [g11_1]; decide
  have g1_11_2 : levelToPopP4Perm 4 m1_11_2 = perm2143 := by
    rw [hm1_11_2]; erw [levelToPopP4Perm_markAppendTwo 2 m1_11]; rw [g1_11]; decide
  have g1_1_1_11 : levelToPopP4Perm 4 m1_1_1_11 = perm2341 := by
    rw [hm1_1_1_11]; erw [levelToPopP4Perm_markLevelOne 2 ⟨[1, 1, 1], by decide, by decide⟩]
    rw [table_f_correspondence_checks.2.2.2.1]; decide
  have g1_2_11 : levelToPopP4Perm 4 m1_2_11 = perm2431 := by
    rw [hm1_2_11]; erw [levelToPopP4Perm_markLevelOne 2 ⟨[1, 2], by decide, by decide⟩]
    rw [table_f_correspondence_checks.2.2.2.2.1]; decide
  have g2_1_11 : levelToPopP4Perm 4 m2_1_11 = perm3241 := by
    rw [hm2_1_11]; erw [levelToPopP4Perm_markLevelOne 2 ⟨[2, 1], by decide, by decide⟩]
    rw [table_f_correspondence_checks.2.2.2.2.2.1]; decide
  have g1_22 : levelToPopP4Perm 4 m1_22 = perm3142 := by
    rw [hm1_22]; erw [levelToPopP4Perm_markLevelTwo 0 ⟨[1], by decide, by decide⟩]
    rw [table_f_correspondence_checks.1]
    exact (congrArg (perm3142.inflate ·) (funext fun i ↦ by fin_cases i <;> rfl)).trans
      (inflate_perm1 perm3142)
  exact ⟨g11, g11_1, g1_11, g11_11, g1_11_1, g11_2, g1_1_11, g2_11, g22, g11_111, g1_11_11,
    g11_2_1, g1_1_11_1, g2_11_1, g22_1, g11_1_2, g1_11_2, g1_1_1_11, g1_2_11, g2_1_11, g1_22⟩

/-- Erratum to Table 7 (`L2149-2151`): the printed table swaps `(1+1+1̄+1̄+1, 1̄+1̄+2+1)` on the
left (`1342` vs `1324`) and `(2+1+1̄+1̄, 1+2+1̄+1̄)` on the right (`3241` vs `2431`), and writes
`21[1, 21]` instead of `21[21, 1]` for `2+1̄+1̄` (`L2146`, both evaluating to `321`). -/
theorem erratum_table_7_swap :
    let m1_1_11_1 : Σ c : Composition 5, Fin (c.blocks.length - 1) :=
      mkMarked [1, 1, 1, 1, 1] (by decide) (by decide) 2 (by decide)
    let m11_2_1 : Σ c : Composition 5, Fin (c.blocks.length - 1) :=
      mkMarked [1, 1, 2, 1] (by decide) (by decide) 0 (by decide)
    let m2_1_11 : Σ c : Composition 5, Fin (c.blocks.length - 1) :=
      mkMarked [2, 1, 1, 1] (by decide) (by decide) 2 (by decide)
    let m1_2_11 : Σ c : Composition 5, Fin (c.blocks.length - 1) :=
      mkMarked [1, 2, 1, 1] (by decide) (by decide) 2 (by decide)
    levelToPopP4Perm 4 m1_1_11_1 ≠ perm1324 ∧
    levelToPopP4Perm 4 m11_2_1 ≠ perm1342 ∧
    levelToPopP4Perm 4 m2_1_11 ≠ perm2431 ∧
    levelToPopP4Perm 4 m1_2_11 ≠ perm3241 := by
  have h := table_g_correspondence_checks
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide
  · rw [h.2.2.2.2.2.2.2.2.2.2.2.1]; decide
  · rw [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide
  · rw [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide

end Papers.arxiv_2101_12061
