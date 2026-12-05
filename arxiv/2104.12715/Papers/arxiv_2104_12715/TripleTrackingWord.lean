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

public import Papers.arxiv_2104_12715.Defs
public import Papers.arxiv_2104_12715.TripleTracking

/-!
# Three-Strand Tracking on Signed Braid Words (`arXiv:2104.12715`, Section 5.1)

This module evaluates the three-strand tracking crossed homomorphism `trackThreeHom` on an
arbitrary signed braid word `signedBraidWord w σ`, expressing the projected three-strand braid
as the ordered product of local step evaluations `stepVal3 i j k (config w m.1) w[m] ^ (σ m).toInt`.
-/

@[expose] public section

namespace Papers.arxiv_2104_12715

open TauCeti TauCeti.BraidGroup

section TrackThreeStrandsWord

/-- Evaluation of `trackThreeHom` on a signed braid word `signedBraidWord w σ` for arbitrary
distinct strands `i, j, k`. -/
theorem trackThreeHom_signedBraidWord_ne {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (w : List (Fin (n - 1))) (σ : Fin w.length → Sign) :
    (trackThreeHom hij hik hjk (signedBraidWord w σ)).val 1 =
      ((List.finRange w.length).map fun m : Fin w.length ↦
        (stepVal3 i j k (config w m.1) w[m]) ^ (σ m).toInt).prod := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [signedBraidWord_def]
    simp [map_one]
    rfl
  | append_singleton u r ih =>
    have hsplit : signedBraidWord (u ++ [r]) σ =
        signedBraidWord u (fun m ↦ σ ⟨m.1, Nat.lt_of_lt_of_le m.2 (by simp)⟩) *
          (sigma r) ^ (σ ⟨u.length, by simp⟩).toInt := by
      rw [signedBraidWord_append]
      simp [signedBraidWord_def, List.finRange_succ, List.finRange_zero]
    rw [hsplit, map_mul]
    change (trackThreeHom _ _ _ (signedBraidWord u _)).val 1 *
      (trackThreeHom _ _ _ ((sigma r) ^ (σ ⟨u.length, by simp⟩).toInt)).val
        (1 * (trackThreeHom _ _ _ (signedBraidWord u _)).perm) = _
    rw [ih, trackThreeHom_perm, permHom_signedBraidWord, one_mul]
    have hgen_zpow : ∀ (s : Sign),
        (trackThreeHom hij hik hjk ((sigma r) ^ s.toInt)).val (wordPerm u) =
          (stepVal3 i j k (wordPerm u) r) ^ s.toInt := by
      intro s
      cases s
      · simp only [Sign.toInt_pos, zpow_one, trackThreeHom_sigma, trackThreeGen_val_eq]
      · simp only [Sign.toInt_neg, zpow_neg_one, map_inv]
        have hinv_val : ((trackThreeHom hij hik hjk (sigma r))⁻¹).val (wordPerm u) =
            ((trackThreeHom hij hik hjk (sigma r)).val (wordPerm u *
              ((trackThreeHom hij hik hjk (sigma r)).perm)⁻¹))⁻¹ := rfl
        rw [hinv_val, trackThreeHom_perm, permHom_sigma, transposition_inv, trackThreeHom_sigma,
          trackThreeGen_val_eq]
        congr 1
        rw [stepVal3_def, stepVal3_def]
        dsimp only
        simp only [Equiv.Perm.mul_apply, transposition_apply_strand,
          transposition_apply_strandSucc, mul_inv_rev, transposition_inv]
        set u₀ := wordPerm u (strand r)
        set v₀ := wordPerm u (strandSucc r)
        have hinv_other : ∀ z : Fin n, z ≠ u₀ → z ≠ v₀ →
            transposition r ((wordPerm u)⁻¹ z) = (wordPerm u)⁻¹ z := by
          intro z hz1 hz2
          rw [transposition_eq_swap]
          apply Equiv.swap_apply_of_ne_of_ne
          · intro h1
            have h1' : wordPerm u (strand r) = z := (Equiv.eq_symm_apply (wordPerm u)).mp h1.symm
            exact hz1 h1'.symm
          · intro h2
            have h2' : wordPerm u (strandSucc r) = z :=
              (Equiv.eq_symm_apply (wordPerm u)).mp h2.symm
            exact hz2 h2'.symm
        have hij_ne : i ≠ j := hij
        have hik_ne : i ≠ k := hik
        have hjk_ne : j ≠ k := hjk
        by_cases h1 : u₀ = i ∧ v₀ = j ∨ u₀ = j ∧ v₀ = i
        · have h1' : v₀ = i ∧ u₀ = j ∨ v₀ = j ∧ u₀ = i := by
            rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
            · exact Or.inr ⟨h1b, h1a⟩
            · exact Or.inl ⟨h1b, h1a⟩
          have hk_ne : k ≠ u₀ ∧ k ≠ v₀ := by
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hik_ne.symm, hjk_ne.symm⟩
            · exact ⟨hjk_ne.symm, hik_ne.symm⟩
          simp only [h1', h1, ↓reduceIte]
          rw [hinv_other k hk_ne.1 hk_ne.2]
        · have h1' : ¬ (v₀ = i ∧ u₀ = j ∨ v₀ = j ∧ u₀ = i) := fun h ↦ h1 (by
            rcases h with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
            · exact Or.inr ⟨h1b, h1a⟩
            · exact Or.inl ⟨h1b, h1a⟩)
          simp only [h1', h1, ↓reduceIte]
          by_cases h2 : u₀ = i ∧ v₀ = k ∨ u₀ = k ∧ v₀ = i
          · have h2' : v₀ = i ∧ u₀ = k ∨ v₀ = k ∧ u₀ = i := by
              rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
              · exact Or.inr ⟨h2b, h2a⟩
              · exact Or.inl ⟨h2b, h2a⟩
            have hj_ne : j ≠ u₀ ∧ j ≠ v₀ := by
              rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hij_ne.symm, hjk_ne⟩
              · exact ⟨hjk_ne, hij_ne.symm⟩
            simp only [h2', h2, ↓reduceIte]
            rw [hinv_other j hj_ne.1 hj_ne.2]
          · have h2' : ¬ (v₀ = i ∧ u₀ = k ∨ v₀ = k ∧ u₀ = i) := fun h ↦ h2 (by
              rcases h with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
              · exact Or.inr ⟨h2b, h2a⟩
              · exact Or.inl ⟨h2b, h2a⟩)
            simp only [h2', h2, ↓reduceIte]
            by_cases h3 : u₀ = j ∧ v₀ = k ∨ u₀ = k ∧ v₀ = j
            · have h3' : v₀ = j ∧ u₀ = k ∨ v₀ = k ∧ u₀ = j := by
                rcases h3 with ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩
                · exact Or.inr ⟨h3b, h3a⟩
                · exact Or.inl ⟨h3b, h3a⟩
              have hi_ne : i ≠ u₀ ∧ i ≠ v₀ := by
                rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨hij_ne, hik_ne⟩
                · exact ⟨hik_ne, hij_ne⟩
              simp only [h3', h3, ↓reduceIte]
              rw [hinv_other i hi_ne.1 hi_ne.2]
            · have h3' : ¬ (v₀ = j ∧ u₀ = k ∨ v₀ = k ∧ u₀ = j) := fun h ↦ h3 (by
                rcases h with ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩
                · exact Or.inr ⟨h3b, h3a⟩
                · exact Or.inl ⟨h3b, h3a⟩)
              simp only [h3', h3, ↓reduceIte]
    rw [hgen_zpow]
    have hfin : List.finRange (u ++ [r]).length =
        (List.finRange u.length).map (fun m : Fin u.length ↦
          (⟨m.1, Nat.lt_of_lt_of_le m.2 (by simp)⟩ : Fin (u ++ [r]).length)) ++
          [⟨u.length, by simp⟩] := by
      apply List.ext_getElem
      · simp
      · intro m hm1 hm2
        simp only [List.length_finRange, List.length_append, List.length_map,
          List.length_singleton] at hm1 hm2
        by_cases h : m < u.length
        · simp [List.getElem_append_left, h]
        · have heq : m = u.length := by omega
          subst heq
          simp
    rw [hfin, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    congr 1
    · congr 1
      apply List.ext_getElem
      · simp
      · intro m hm1 hm2
        simp only [List.length_map, List.length_finRange] at hm1 hm2
        simp only [List.getElem_map, List.getElem_finRange]
        have hget : (u ++ [r])[m]'(Nat.lt_of_lt_of_le hm1 (by simp)) = u[m]'hm1 :=
          List.getElem_append_left hm1
        have hcfg : config (u ++ [r]) m = config u m := by
          simp [config_def, List.take_append_of_le_length (Nat.le_of_lt hm1)]
        simp [hget, hcfg]
    · simp [config_def]

/-- Evaluation of `trackThreeHom` on a signed braid word `signedBraidWord w σ` for an
ordered triple `i < j < k`. -/
theorem trackThreeHom_signedBraidWord {n : ℕ} {i j k : Fin n} (hij : i < j) (hjk : j < k)
    (w : List (Fin (n - 1))) (σ : Fin w.length → Sign) :
    (trackThreeHom (ne_of_lt hij) (ne_of_lt (hij.trans hjk)) (ne_of_lt hjk)
      (signedBraidWord w σ)).val 1 =
      ((List.finRange w.length).map fun m : Fin w.length ↦
        (stepVal3 i j k (config w m.1) w[m]) ^ (σ m).toInt).prod :=
  trackThreeHom_signedBraidWord_ne (ne_of_lt hij) (ne_of_lt (hij.trans hjk)) (ne_of_lt hjk) w σ

end TrackThreeStrandsWord

end Papers.arxiv_2104_12715
