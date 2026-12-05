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

public import Papers.arxiv_2104_12715.SweepCombing

import Mathlib.Tactic.Group

/-!
# General-`n` Triviality Theorem & Path Lemma (`arXiv:2104.12715`, Section 4.4)

This module formalizes the complete Section 4.4 theory for arbitrary strand counts `n : ℕ`:

1. `sortingLoopBraid_two_linked_counterexample`: on `n = 2` strands (`S = T = [0]`, all-positive
   signature), every third-order Milnor invariant `milnorThree` vanishes vacuously, yet
   `linkingNumber = 1`, `¬ IsUnlinked`, and the sorting loop braid is nontrivial (`g ≠ 1`),
   demonstrating that pairwise unlinkedness `IsUnlinked` is strictly necessary in Lemma 2 and
   Theorem 3.
2. `signedBraidWord_eq_conjugateSignedWord_of_isUnlinked_of_milnorThree_eq_zero` and
   `sortingLoopBraid_eq_conjugateLoop_of_isUnlinked_of_milnorThree_eq_zero`: **Repaired General-`n`
   Lemma 2 (`lm:path`)** for all `n : ℕ`.
3. `unlinked_sortingLoopBraid_eq_one_of_milnorThree_eq_zero`,
   `unlinked_sortingLoopBraid_eq_one_iff_milnorThree_eq_zero`, and
   `unlinked_sortingLoopBraid_eq_one_iff_milnorThreeWeight_eq_zero`: **Repaired General-`n`
   Headline Theorem 3 (`thm:main`)** for all `n : ℕ`, proved even in the presence of Felsner–Weil
   non-monotone `B(n, 2)` paths at `n ≥ 6` via top-strand sweep decomposition, Markov–Artin pure
   braid combing, and Artin free-group faithfulness.
-/

@[expose] public section

namespace Papers.arxiv_2104_12715

open TauCeti TauCeti.BraidGroup

section LinkedCounterexampleTwo

/-- `[0]` is the unique sorting network on `n = 2` strands. -/
theorem isSortingNetwork_two_singleton : IsSortingNetwork 2 ([0] : List (Fin 1)) := by
  rw [IsSortingNetwork_def]
  have hs0 : strand (n := 2) 0 = (0 : Fin 2) := Fin.ext (val_strand _)
  have hss0 : strandSucc (n := 2) 0 = (1 : Fin 2) := Fin.ext (val_strandSucc _)
  refine ⟨by decide, ?_⟩
  ext x
  rw [wordPerm_cons (n := 2), wordPerm_nil 2, mul_one, transposition_eq_swap, hs0, hss0]
  fin_cases x <;> decide

/-- **Linked `n = 2` Counterexample to Unrepaired Lemma 2 (`lm:path`) and Theorem 3 (`thm:main`)**:
on `n = 2` strands with `S = T = [0]` and all-positive signature `σ = (+, +)`, all third-order
Milnor invariants vanish vacuously (`∀ i < j < k, milnorThree g i j k = 0`), yet
`linkingNumber g 0 1 = 1`, `¬ IsUnlinked g`, and `g ≠ 1`. -/
theorem sortingLoopBraid_two_linked_counterexample :
    let hS := isSortingNetwork_two_singleton
    let g := sortingLoopBraid (n := 2) [0] hS [0] hS (fun _ ↦ Sign.pos)
    (∀ (i j k : Fin 2) (hij : i < j) (hjk : j < k), milnorThree g i j k hij hjk = 0) ∧
      linkingNumber g 0 1 (by decide) = 1 ∧
      ¬ IsUnlinked g ∧
      g ≠ 1 := by
  intro hS g
  have hvac : ∀ (i j k : Fin 2) (hij : i < j) (hjk : j < k), milnorThree g i j k hij hjk = 0 := by
    intro i j k hij hjk
    exfalso; have := k.2; omega
  have hlk : linkingNumber g 0 1 (by decide) = 1 := by
    have h2 := two_mul_linkingNumber_sortingLoopBraid (n := 2) [0] hS [0] hS
      (fun _ ↦ Sign.pos) 0 1 (by decide)
    simp only [Sign.toInt_pos] at h2
    dsimp only [g]
    omega
  have hnot_unl : ¬ IsUnlinked g := fun hunl ↦ by
    have h0 := hunl 0 1 (by decide)
    omega
  refine ⟨hvac, hlk, hnot_unl, fun hg1 ↦ hnot_unl (hg1 ▸ isUnlinked_one 2)⟩

end LinkedCounterexampleTwo

section InductiveProof

private lemma crossingPair_congr_gt {n : ℕ} {w₁ w₂ : List (Fin (n - 1))} (h : w₁ = w₂)
    (m : ℕ) (hm₁ : m < w₁.length) (hm₂ : m < w₂.length) :
    crossingPair w₁ ⟨m, hm₁⟩ = crossingPair w₂ ⟨m, hm₂⟩ := by
  subst h; rfl

private lemma mem_diffTriples_congr_right {n : ℕ} {S U₁ U₂ : List (Fin (n - 1))}
    (hS : IsSortingNetwork n S) (hU₁ : IsSortingNetwork n U₁) (hU₂ : IsSortingNetwork n U₂)
    (h : U₁ = U₂) (t : OrderedTriple n) :
    t ∈ diffTriples hS hU₁ ↔ t ∈ diffTriples hS hU₂ := by
  subst h; rfl

private lemma crossingPair_append_left_gt {n : ℕ} (pre rest : List (Fin (n - 1)))
    (m : ℕ) (hm : m < pre.length) :
    crossingPair (pre ++ rest) ⟨m, by simp; omega⟩ = crossingPair pre ⟨m, hm⟩ := by
  have ht : (pre ++ rest).take m = pre.take m :=
    List.take_append_of_le_length (Nat.le_of_lt hm)
  have hg : (pre ++ rest)[m]'(by simp; omega) = pre[m]'hm := List.getElem_append_left hm
  simp only [crossingPair_def, config_def, ht, Fin.getElem_fin, hg]
  rfl

private lemma signedBraidWord_congr_eq_gt {n : ℕ} {l₁ l₂ : List (Fin (n - 1))} (hl : l₁ = l₂)
    (hl_len : l₂.length ≤ l₁.length) (τ : Fin l₁.length → Sign) :
    signedBraidWord l₁ τ =
      signedBraidWord l₂ (fun k ↦ τ ⟨k.1, Nat.lt_of_lt_of_le k.2 hl_len⟩) := by
  subst hl; rfl

private lemma inv_lt_iff_firstCrossing_lt_gt {n : ℕ} {S : List (Fin (n - 1))}
    (hS : IsSortingNetwork n S) (p q : Fin n) (hpq : p < q) (m : ℕ) (hm : m ≤ S.length) :
    ((config S m)⁻¹ q < (config S m)⁻¹ p) ↔ (firstCrossing hS p q hpq).1 < m := by
  induction m with
  | zero => simp [hpq.asymm]
  | succ m ih =>
    have hm' : m < S.length := hm
    have hstep : (config S (m + 1))⁻¹ = transposition S[m] * (config S m)⁻¹ := by
      rw [config_succ S ⟨m, hm'⟩, mul_inv_rev, transposition_inv]; rfl
    rw [hstep, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    set a := (config S m)⁻¹ p
    set b := (config S m)⁻¹ q
    have hab_ne : a ≠ b := fun h ↦ absurd ((config S m).symm.injective h) (ne_of_lt hpq)
    by_cases hfc : m = (firstCrossing hS p q hpq).1
    · have hcp := crossingPair_firstCrossing hS p q hpq
      rw [crossingPair_eq_of_isSortingNetwork hS] at hcp
      rcases Prod.mk.inj hcp with ⟨hp_eq, hq_eq⟩
      have hfc' : (firstCrossing hS p q hpq).1 = m := hfc.symm
      simp only [Fin.getElem_fin, hfc'] at hp_eq hq_eq
      have ha_eq : a = strand S[m] := (Equiv.symm_apply_eq _).mpr hp_eq.symm
      have hb_eq : b = strandSucc S[m] := (Equiv.symm_apply_eq _).mpr hq_eq.symm
      rw [ha_eq, hb_eq, transposition_apply_strand, transposition_apply_strandSucc, hfc']
      refine ⟨fun _ ↦ Nat.lt_succ_self m, fun _ ↦ ?_⟩
      rw [Fin.lt_def, val_strand, val_strandSucc]; omega
    · have hnot_pair : ¬ ({a, b} : Set (Fin n)) = {strand S[m], strandSucc S[m]} := by
        intro hset
        have hcp_eq : crossingPair S ⟨m, hm'⟩ = (p, q) := by
          rw [crossingPair_eq_iff S ⟨m, hm'⟩ hpq]
          have h1 : config S m '' ({a, b} : Set (Fin n)) =
              config S m '' {strand S[m], strandSucc S[m]} := congrArg (config S m '' ·) hset
          simp only [Set.image_insert_eq, Set.image_singleton, a, b] at h1
          have ha_inv : config S m ((config S m)⁻¹ p) = p := (config S m).apply_symm_apply p
          have hb_inv : config S m ((config S m)⁻¹ q) = q := (config S m).apply_symm_apply q
          rw [ha_inv, hb_inv] at h1
          exact h1.symm
        exact hfc (congrArg Fin.val ((firstCrossing_eq_iff hS p q hpq ⟨m, hm'⟩).mpr hcp_eq)).symm
      have horder : transposition S[m] b < transposition S[m] a ↔ b < a := by
        simp only [transposition_eq_swap]
        by_cases ha1 : a = strand S[m]
        · have hb1 : b ≠ strandSucc S[m] := fun h ↦ hnot_pair (by rw [ha1, h])
          have hb2 : b ≠ strand S[m] := by rw [← ha1]; exact hab_ne.symm
          rw [ha1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb2 hb1]
          have v1 : b.1 ≠ (strandSucc S[m]).1 := fun h ↦ hb1 (Fin.ext h)
          have v2 : b.1 ≠ (strand S[m]).1 := fun h ↦ hb2 (Fin.ext h)
          simp only [Fin.lt_def, val_strand, val_strandSucc] at v1 v2 ⊢; omega
        · by_cases ha2 : a = strandSucc S[m]
          · have hb1 : b ≠ strand S[m] := fun h ↦ hnot_pair (by rw [ha2, h, Set.pair_comm])
            have hb2 : b ≠ strandSucc S[m] := by rw [← ha2]; exact hab_ne.symm
            rw [ha2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
            have v1 : b.1 ≠ (strand S[m]).1 := fun h ↦ hb1 (Fin.ext h)
            have v2 : b.1 ≠ (strandSucc S[m]).1 := fun h ↦ hb2 (Fin.ext h)
            simp only [Fin.lt_def, val_strand, val_strandSucc] at v1 v2 ⊢; omega
          · by_cases hb1 : b = strand S[m]
            · rw [hb1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha1 ha2]
              have v1 : a.1 ≠ (strand S[m]).1 := fun h ↦ ha1 (Fin.ext h)
              have v2 : a.1 ≠ (strandSucc S[m]).1 := fun h ↦ ha2 (Fin.ext h)
              simp only [Fin.lt_def, val_strand, val_strandSucc] at v1 v2 ⊢; omega
            · by_cases hb2 : b = strandSucc S[m]
              · rw [hb2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha1 ha2]
                have v1 : a.1 ≠ (strand S[m]).1 := fun h ↦ ha1 (Fin.ext h)
                have v2 : a.1 ≠ (strandSucc S[m]).1 := fun h ↦ ha2 (Fin.ext h)
                simp only [Fin.lt_def, val_strand, val_strandSucc] at v1 v2 ⊢; omega
              · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2, Equiv.swap_apply_of_ne_of_ne ha1 ha2]
      rw [horder, ih (Nat.le_of_lt hm')]
      omega

private lemma finRange_split_adj {m : ℕ} (g : Fin m) :
    List.finRange (m + 1) =
      ((List.finRange (m + 1)).take g.1) ++
        [strand (n := m + 1) g, strandSucc (n := m + 1) g] ++
        ((List.finRange (m + 1)).drop (g.1 + 2)) := by
  have h1 : (List.finRange (m + 1)).take (g.1 + 2) =
      (List.finRange (m + 1)).take g.1 ++
        [strand (n := m + 1) g, strandSucc (n := m + 1) g] := by
    have ht1 : (List.finRange (m + 1)).take (g.1 + 1) =
        (List.finRange (m + 1)).take g.1 ++ [strand (n := m + 1) g] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp), Option.toList_some]
      congr 2; ext; simp [val_strand]
    have ht2 : (List.finRange (m + 1)).take (g.1 + 2) =
        (List.finRange (m + 1)).take (g.1 + 1) ++ [strandSucc (n := m + 1) g] := by
      rw [show g.1 + 2 = (g.1 + 1) + 1 by omega, List.take_add_one,
        List.getElem?_eq_getElem (by simp), Option.toList_some]
      congr 2; ext; simp [val_strandSucc]
    rw [ht2, ht1, List.append_assoc]; rfl
  rw [← h1, List.take_append_drop]

private lemma artinRep_step_uOrd {m : ℕ} (D : Fin (m + 1) → Bool)
    (π : Equiv.Perm (Fin (m + 1))) (g : Fin m) (s : Sign)
    (hpos : D (π (strand (n := m + 1) g)) = true →
      D (π (strandSucc (n := m + 1) g)) = false → s = .pos)
    (hneg : D (π (strand (n := m + 1) g)) = false →
      D (π (strandSucc (n := m + 1) g)) = true → s = .neg) :
    artinRep (m + 1) (sigma (n := m + 1) g ^ s.toInt) (uOrd D (π * transposition (n := m + 1) g)) =
      uOrd D π := by
  rw [uOrd_def, uOrd_def, finRange_split_adj g]
  simp only [List.map_append, List.prod_append, map_mul]
  have hpre : artinRep (m + 1) (sigma (n := m + 1) g ^ s.toInt)
      (((List.finRange (m + 1)).take g.1).map fun q ↦
        if D ((π * transposition (n := m + 1) g) q) then FreeGroup.of q else 1).prod =
      (((List.finRange (m + 1)).take g.1).map fun q ↦
        if D (π q) then FreeGroup.of q else 1).prod := by
    have hmap : (((List.finRange (m + 1)).take g.1).map fun q ↦
        artinRep (m + 1) (sigma (n := m + 1) g ^ s.toInt)
          (if D ((π * transposition (n := m + 1) g) q) then FreeGroup.of q else 1)) =
        (((List.finRange (m + 1)).take g.1).map fun q ↦
          if D (π q) then FreeGroup.of q else 1) := by
      apply List.map_congr_left
      intro q hq
      rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
      rw [List.length_take] at hi
      have hi_lt : i < g.1 := lt_of_lt_of_le hi (Nat.min_le_left _ _)
      simp only [List.getElem_take, List.getElem_finRange]
      set q0 : Fin (m + 1) := Fin.cast List.length_finRange ⟨i, by simp; omega⟩
      have h1 : q0 ≠ strand (n := m + 1) g := by
        intro h; have hv := congrArg Fin.val h; simp [q0, val_strand] at hv; omega
      have h2 : q0 ≠ strandSucc (n := m + 1) g := by
        intro h; have hv := congrArg Fin.val h; simp [q0, val_strandSucc] at hv; omega
      have hperm : (π * transposition (n := m + 1) g) q0 = π q0 := by
        simp [Equiv.Perm.mul_apply, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h1 h2]
      change artinRep (m + 1) (sigma (n := m + 1) g ^ s.toInt)
          (if D ((π * transposition (n := m + 1) g) q0) then FreeGroup.of q0 else 1) =
        if D (π q0) then FreeGroup.of q0 else 1
      rw [hperm]
      split_ifs
      · cases s
        · rw [Sign.toInt_pos, zpow_one, artinRep_sigma_of_ne (n := m + 1) g h1 h2]
        · rw [Sign.toInt_neg, zpow_neg_one, artinRep_inv_sigma_of_ne (n := m + 1) g h1 h2]
      · simp
    rw [map_list_prod, List.map_map]; exact congrArg List.prod hmap
  have hsuf : artinRep (m + 1) (sigma (n := m + 1) g ^ s.toInt)
      (((List.finRange (m + 1)).drop (g.1 + 2)).map fun q ↦
        if D ((π * transposition (n := m + 1) g) q) then FreeGroup.of q else 1).prod =
      (((List.finRange (m + 1)).drop (g.1 + 2)).map fun q ↦
        if D (π q) then FreeGroup.of q else 1).prod := by
    have hmap : (((List.finRange (m + 1)).drop (g.1 + 2)).map fun q ↦
        artinRep (m + 1) (sigma (n := m + 1) g ^ s.toInt)
          (if D ((π * transposition (n := m + 1) g) q) then FreeGroup.of q else 1)) =
        (((List.finRange (m + 1)).drop (g.1 + 2)).map fun q ↦
          if D (π q) then FreeGroup.of q else 1) := by
      apply List.map_congr_left
      intro q hq
      rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
      rw [List.length_drop, List.length_finRange] at hi
      simp only [List.getElem_drop, List.getElem_finRange]
      set q0 : Fin (m + 1) := ⟨g.1 + 2 + i, by omega⟩
      have h1 : q0 ≠ strand (n := m + 1) g := by
        intro h; have hv := congrArg Fin.val h; simp [q0, val_strand] at hv; omega
      have h2 : q0 ≠ strandSucc (n := m + 1) g := by
        intro h; have hv := congrArg Fin.val h; simp [q0, val_strandSucc] at hv; omega
      have hperm : (π * transposition (n := m + 1) g) q0 = π q0 := by
        simp [Equiv.Perm.mul_apply, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h1 h2]
      change artinRep (m + 1) (sigma (n := m + 1) g ^ s.toInt)
          (if D ((π * transposition (n := m + 1) g) q0) then FreeGroup.of q0 else 1) =
        if D (π q0) then FreeGroup.of q0 else 1
      rw [hperm]
      split_ifs
      · cases s
        · rw [Sign.toInt_pos, zpow_one, artinRep_sigma_of_ne (n := m + 1) g h1 h2]
        · rw [Sign.toInt_neg, zpow_neg_one, artinRep_inv_sigma_of_ne (n := m + 1) g h1 h2]
      · simp
    rw [map_list_prod, List.map_map]; exact congrArg List.prod hmap
  rw [hpre, hsuf]
  congr 1; congr 1
  have hs_eq : (π * transposition (n := m + 1) g) (strand (n := m + 1) g) =
      π (strandSucc (n := m + 1) g) := by
    rw [Equiv.Perm.mul_apply, transposition_apply_strand (n := m + 1) g]
  have hss_eq : (π * transposition (n := m + 1) g) (strandSucc (n := m + 1) g) =
      π (strand (n := m + 1) g) := by
    rw [Equiv.Perm.mul_apply, transposition_apply_strandSucc (n := m + 1) g]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hs_eq, hss_eq]
  cases ha : D (π (strand (n := m + 1) g)) <;> cases hb : D (π (strandSucc (n := m + 1) g))
  · simp
  · rw [hneg ha hb]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, Sign.toInt_neg, zpow_neg_one]
    exact artinRep_inv_sigma_strand (n := m + 1) g
  · rw [hpos ha hb]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, Sign.toInt_pos, zpow_one]
    exact artinRep_sigma_strandSucc (n := m + 1) g
  · cases s
    · simp only [↓reduceIte, Sign.toInt_pos, zpow_one, map_mul]
      rw [artinRep_sigma_strand (n := m + 1) g, artinRep_sigma_strandSucc (n := m + 1) g]
      group
    · simp only [↓reduceIte, Sign.toInt_neg, zpow_neg_one, map_mul]
      rw [artinRep_inv_sigma_strand (n := m + 1) g, artinRep_inv_sigma_strandSucc (n := m + 1) g]
      group

private lemma artinRep_pairSignedWord_prefix_uOrd {m : ℕ} {P Q : List (Fin m)}
    (hW : IsSortingNetwork (m + 1) (P ++ Q))
    (D : Fin (m + 1) → Bool) (τ' : Fin (m + 1) → Fin (m + 1) → Sign)
    (hdom : ∀ k : Fin P.length,
      let pr := crossingPair (n := m + 1) P k
      (D pr.1 = true → D pr.2 = false → τ' pr.1 pr.2 = .pos) ∧
      (D pr.1 = false → D pr.2 = true → τ' pr.1 pr.2 = .neg)) :
    artinRep (m + 1) (pairSignedWord (n := m + 1) P τ') (uOrd D (wordPerm (n := m + 1) P)) =
      uOrd D 1 := by
  suffices ∀ (k : ℕ) (hk : k ≤ P.length),
      artinRep (m + 1) (pairSignedWord (n := m + 1) (P.take k) τ')
        (uOrd D (config (n := m + 1) P k)) = uOrd D 1 by
    have hfull := this P.length le_rfl
    rw [config_def, List.take_length] at hfull
    exact hfull
  intro k hk
  induction k with
  | zero =>
    rw [config_zero (n := m + 1), List.take_zero, pairSignedWord_def,
      signedBraidWord_nil (n := m + 1)]
    simp
  | succ k ih =>
    have hk_lt : k < P.length := hk
    have htake : P.take (k + 1) = P.take k ++ [P[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some]
    have hpair : pairSignedWord (n := m + 1) (P.take (k + 1)) τ' =
        pairSignedWord (n := m + 1) (P.take k) τ' *
          sigma (n := m + 1) P[k] ^ (netSig (n := m + 1) P τ' ⟨k, hk_lt⟩).toInt := by
      rw [pairSignedWord_def, pairSignedWord_def, htake, signedBraidWord_append (n := m + 1)]
      congr 1
      · congr 1; ext idx
        have hcp3 := crossingPair_append_left_gt (n := m + 1) (P.take k) [P[k]] idx.1 idx.2
        simp only [netSig_apply]
        rw [hcp3]
      · have hcp_eq : crossingPair (n := m + 1) (P.take k ++ [P[k]])
            ⟨(P.take k).length, by simp [hk_lt]⟩ =
            crossingPair (n := m + 1) P ⟨k, hk_lt⟩ := by
          have htk2 : (P.take k ++ [P[k]]).take (P.take k).length = P.take k := by
            rw [List.take_append_of_le_length le_rfl, List.take_length]
          have hg2 : (P.take k ++ [P[k]])[(P.take k).length]'(by simp [hk_lt]) = P[k] := by
            rw [List.getElem_append_right le_rfl]; simp
          simp only [crossingPair_def, config_def, Fin.getElem_fin, htk2, hg2]
          rfl
        rw [signedBraidWord_cons_eq (n := m + 1), signedBraidWord_nil (n := m + 1), mul_one]
        congr 2
        simp only [netSig_apply]
        have hidx_eq :
            (⟨(P.take k).length + 0, by simp [hk_lt]⟩ : Fin (P.take k ++ [P[k]]).length) =
            ⟨(P.take k).length, by simp [hk_lt]⟩ := Fin.ext (Nat.add_zero _)
        rw [hidx_eq, hcp_eq]
    have hlt_W := config_strand_lt_config_strandSucc hW ⟨k, by simp; omega⟩
    have hcfg_eq : config (n := m + 1) (P ++ Q) k = config (n := m + 1) P k := by
      simp [config_def, List.take_append_of_le_length (Nat.le_of_lt hk_lt)]
    have hget_eq : (P ++ Q)[k]'(by simp; omega) = P[k] := List.getElem_append_left hk_lt
    simp only [Fin.getElem_fin, hcfg_eq, hget_eq] at hlt_W
    have hcp_k : crossingPair (n := m + 1) P ⟨k, hk_lt⟩ =
        (config (n := m + 1) P k (strand (n := m + 1) P[k]),
          config (n := m + 1) P k (strandSucc (n := m + 1) P[k])) := by
      rw [crossingPair_def]
      simp only [Fin.getElem_fin, hlt_W, ↓reduceIte]
    rcases hdom ⟨k, hk_lt⟩ with ⟨hd1, hd2⟩
    rw [hcp_k] at hd1 hd2
    have hns : netSig (n := m + 1) P τ' ⟨k, hk_lt⟩ =
        τ' (config (n := m + 1) P k (strand (n := m + 1) P[k]))
          (config (n := m + 1) P k (strandSucc (n := m + 1) P[k])) := by
      rw [netSig_apply, hcp_k]
    have hcs := config_succ (n := m + 1) P ⟨k, hk_lt⟩
    dsimp only [Fin.getElem_fin] at hcs
    rw [hpair, hcs, map_mul, MulAut.mul_apply, hns,
      artinRep_step_uOrd D (config (n := m + 1) P k) P[k] _ hd1 hd2]
    exact ih (Nat.le_of_lt hk_lt)

private lemma triple_same_order_of_shared_pair_lt {n : ℕ} {W₁ W₂ : List (Fin (n - 1))}
    (hW₁ : IsSortingNetwork n W₁) (hW₂ : IsSortingNetwork n W₂)
    (t : OrderedTriple n)
    {p₁ q₁ p₂ q₂ : Fin n} (h1 : p₁ < q₁) (h2 : p₂ < q₂)
    (hne : (p₁, q₁) ≠ (p₂, q₂))
    (hm1 : p₁ ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Set (Fin n)))
    (hm2 : q₁ ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Set (Fin n)))
    (hm3 : p₂ ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Set (Fin n)))
    (hm4 : q₂ ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Set (Fin n)))
    (hlt1 : firstCrossing hW₁ p₁ q₁ h1 < firstCrossing hW₁ p₂ q₂ h2)
    (hlt2 : firstCrossing hW₂ p₁ q₁ h1 < firstCrossing hW₂ p₂ q₂ h2) :
    t ∉ diffTriples hW₁ hW₂ := by
  rcases t with ⟨⟨i, j, k⟩, hij, hjk⟩
  have hik := hij.trans hjk
  have hpair_cases : ∀ {p q : Fin n} (hpq : p < q),
      p ∈ ({i, j, k} : Set (Fin n)) → q ∈ ({i, j, k} : Set (Fin n)) →
      (p = i ∧ q = j) ∨ (p = i ∧ q = k) ∨ (p = j ∧ q = k) := by
    intro p q hpq hp hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first | exact absurd hpq (lt_irrefl _) | exact absurd hpq (lt_asymm hij) |
        exact absurd hpq (lt_asymm hik) | exact absurd hpq (lt_asymm hjk) | simp
  have hchain : ∀ {W : List (Fin (n - 1))} (hW : IsSortingNetwork n W),
      (firstCrossing hW i j hij < firstCrossing hW i k hik →
        firstCrossing hW i k hik < firstCrossing hW j k hjk) ∧
      (¬ (firstCrossing hW i j hij < firstCrossing hW i k hik) →
        firstCrossing hW j k hjk < firstCrossing hW i k hik ∧
          firstCrossing hW i k hik < firstCrossing hW i j hij) := by
    intro W hW
    have hd_ij_ik : firstCrossing hW i j hij ≠ firstCrossing hW i k hik := fun h ↦ by
      have := congrArg (crossingPair W) h; simp [hjk.ne] at this
    have hd_ik_jk : firstCrossing hW i k hik ≠ firstCrossing hW j k hjk := fun h ↦ by
      have := congrArg Prod.fst (congrArg (crossingPair W) h); simp [hij.ne] at this
    have hk_eq : (config W (firstCrossing hW i k hik).1)⁻¹ k =
        strandSucc W[(firstCrossing hW i k hik).1] := by
      have h := crossingPair_firstCrossing hW i k hik
      rw [crossingPair_eq_of_isSortingNetwork hW] at h
      exact (Equiv.symm_apply_eq _).mpr (Prod.mk.inj h).2.symm
    have hi_eq : (config W (firstCrossing hW i k hik).1)⁻¹ i =
        strand W[(firstCrossing hW i k hik).1] := by
      have h := crossingPair_firstCrossing hW i k hik
      rw [crossingPair_eq_of_isSortingNetwork hW] at h
      exact (Equiv.symm_apply_eq _).mpr (Prod.mk.inj h).1.symm
    constructor
    · intro h12
      have hj_lt : (config W (firstCrossing hW i k hik).1)⁻¹ j <
          strand W[(firstCrossing hW i k hik).1] := by
        rw [← hi_eq]
        exact (inv_lt_iff_firstCrossing_lt_gt hW i j hij _
          (Nat.le_of_lt (firstCrossing hW i k hik).2)).mpr h12
      by_contra hnot
      have h32 : firstCrossing hW j k hjk < firstCrossing hW i k hik :=
        lt_of_le_of_ne (not_lt.mp hnot) hd_ik_jk.symm
      have hk_lt_j := (inv_lt_iff_firstCrossing_lt_gt hW j k hjk _
        (Nat.le_of_lt (firstCrossing hW i k hik).2)).mpr h32
      rw [hk_eq, Fin.lt_def, val_strandSucc] at hk_lt_j
      rw [Fin.lt_def, val_strand] at hj_lt
      omega
    · intro hnot12
      have h21 : firstCrossing hW i k hik < firstCrossing hW i j hij :=
        lt_of_le_of_ne (not_lt.mp hnot12) hd_ij_ik.symm
      refine ⟨?_, h21⟩
      have hnot_j : ¬ ((config W (firstCrossing hW i k hik).1)⁻¹ j <
          strand W[(firstCrossing hW i k hik).1]) := by
        rw [← hi_eq, inv_lt_iff_firstCrossing_lt_gt hW i j hij _
          (Nat.le_of_lt (firstCrossing hW i k hik).2)]
        exact hnot12
      have hj_ne_s : (config W (firstCrossing hW i k hik).1)⁻¹ j ≠
          strand W[(firstCrossing hW i k hik).1] := fun h ↦
        ne_of_gt hij ((config W (firstCrossing hW i k hik).1)⁻¹.injective (h.trans hi_eq.symm))
      have hj_ne_ss : (config W (firstCrossing hW i k hik).1)⁻¹ j ≠
          strandSucc W[(firstCrossing hW i k hik).1] := fun h ↦
        ne_of_lt hjk ((config W (firstCrossing hW i k hik).1)⁻¹.injective (h.trans hk_eq.symm))
      have hk_lt_j : (config W (firstCrossing hW i k hik).1)⁻¹ k <
          (config W (firstCrossing hW i k hik).1)⁻¹ j := by
        rw [hk_eq]
        have v1 : ((config W (firstCrossing hW i k hik).1)⁻¹ j).1 ≠
            (strand W[(firstCrossing hW i k hik).1]).1 := fun h ↦ hj_ne_s (Fin.ext h)
        have v2 : ((config W (firstCrossing hW i k hik).1)⁻¹ j).1 ≠
            (strandSucc W[(firstCrossing hW i k hik).1]).1 := fun h ↦ hj_ne_ss (Fin.ext h)
        simp only [Fin.lt_def, val_strand, val_strandSucc] at hnot_j v1 v2 ⊢; omega
      exact (inv_lt_iff_firstCrossing_lt_gt hW j k hjk _
        (Nat.le_of_lt (firstCrossing hW i k hik).2)).mp hk_lt_j
  rw [mem_diffTriples_iff]
  dsimp only at hm1 hm2 hm3 hm4 ⊢
  rcases hchain hW₁ with ⟨hc1_pos, hc1_neg⟩
  rcases hchain hW₂ with ⟨hc2_pos, hc2_neg⟩
  rcases hpair_cases h1 hm1 hm2 with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ <;>
    subst p₁ <;> subst q₁ <;>
    rcases hpair_cases h2 hm3 hm4 with ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ <;>
    subst p₂ <;> subst q₂
  · exact absurd rfl hne
  · intro hdiff
    exact absurd hlt2 (not_lt_of_gt (hc2_neg (hdiff.mp hlt1)).2)
  · intro hdiff
    by_cases hA : firstCrossing hW₁ i j hij < firstCrossing hW₁ i k hik
    · have hB := hc2_neg (hdiff.mp hA)
      exact lt_asymm hlt2 (hB.1.trans hB.2)
    · have hA' := hc1_neg hA
      exact lt_asymm hlt1 (hA'.1.trans hA'.2)
  · intro hdiff
    by_cases hA : firstCrossing hW₁ i j hij < firstCrossing hW₁ i k hik
    · exact lt_asymm hlt1 hA
    · have hB : firstCrossing hW₂ i j hij < firstCrossing hW₂ i k hik := by
        by_contra hnot2; exact hA (hdiff.mpr hnot2)
      exact lt_asymm hlt2 hB
  · exact absurd rfl hne
  · intro hdiff
    by_cases hA : firstCrossing hW₁ i j hij < firstCrossing hW₁ i k hik
    · have hB := hc2_neg (hdiff.mp hA)
      exact lt_asymm hlt2 hB.1
    · have hA' := hc1_neg hA
      exact lt_asymm hlt1 hA'.1
  · intro hdiff
    by_cases hA : firstCrossing hW₁ i j hij < firstCrossing hW₁ i k hik
    · exact lt_asymm hlt1 (hA.trans (hc1_pos hA))
    · have hB : firstCrossing hW₂ i j hij < firstCrossing hW₂ i k hik := by
        by_contra hnot2; exact hA (hdiff.mpr hnot2)
      exact lt_asymm hlt2 (hB.trans (hc2_pos hB))
  · intro hdiff
    by_cases hA : firstCrossing hW₁ i j hij < firstCrossing hW₁ i k hik
    · exact lt_asymm hlt1 (hc1_pos hA)
    · have hB : firstCrossing hW₂ i j hij < firstCrossing hW₂ i k hik := by
        by_contra hnot2; exact hA (hdiff.mpr hnot2)
      exact lt_asymm hlt2 (hc2_pos hB)
  · exact absurd rfl hne

private def isBadCross {m : ℕ} {P₁ Q₁ P₂ Q₂ : List (Fin m)}
    (hW₁ : IsSortingNetwork (m + 1) (P₁ ++ Q₁))
    (hW₂ : IsSortingNetwork (m + 1) (P₂ ++ Q₂))
    (D : Fin (m + 1) → Bool) (τ_sub : Fin (m + 1) → Fin (m + 1) → Sign)
    (a b : Fin (m + 1)) : Prop :=
  if hab : a < b then
    ((D a = true ∧ D b = false ∧ τ_sub a b = .neg) ∨
      (D a = false ∧ D b = true ∧ τ_sub a b = .pos)) ∧
    (firstCrossing hW₁ a b hab).1 < P₁.length ∧
    (firstCrossing hW₂ a b hab).1 < P₂.length
  else False

private lemma isBadCross_iff {m : ℕ} {P₁ Q₁ P₂ Q₂ : List (Fin m)}
    (hW₁ : IsSortingNetwork (m + 1) (P₁ ++ Q₁))
    (hW₂ : IsSortingNetwork (m + 1) (P₂ ++ Q₂))
    (D : Fin (m + 1) → Bool) (τ_sub : Fin (m + 1) → Fin (m + 1) → Sign)
    {a b : Fin (m + 1)} (hab : a < b) :
    isBadCross hW₁ hW₂ D τ_sub a b ↔
      (((D a = true ∧ D b = false ∧ τ_sub a b = .neg) ∨
        (D a = false ∧ D b = true ∧ τ_sub a b = .pos)) ∧
      (firstCrossing hW₁ a b hab).1 < P₁.length ∧
      (firstCrossing hW₂ a b hab).1 < P₂.length) := by
  simp [isBadCross, hab]

private noncomputable instance instDecidableIsBadCross {m : ℕ} {P₁ Q₁ P₂ Q₂ : List (Fin m)}
    (hW₁ : IsSortingNetwork (m + 1) (P₁ ++ Q₁))
    (hW₂ : IsSortingNetwork (m + 1) (P₂ ++ Q₂))
    (D : Fin (m + 1) → Bool) (τ_sub : Fin (m + 1) → Fin (m + 1) → Sign)
    (a b : Fin (m + 1)) : Decidable (isBadCross hW₁ hW₂ D τ_sub a b) :=
  Classical.dec _

private noncomputable def cleanTau {m : ℕ} {P₁ Q₁ P₂ Q₂ : List (Fin m)}
    (hW₁ : IsSortingNetwork (m + 1) (P₁ ++ Q₁))
    (hW₂ : IsSortingNetwork (m + 1) (P₂ ++ Q₂))
    (D : Fin (m + 1) → Bool) (τ_sub : Fin (m + 1) → Fin (m + 1) → Sign)
    (a b : Fin (m + 1)) : Sign :=
  if isBadCross hW₁ hW₂ D τ_sub a b then -(τ_sub a b) else τ_sub a b

private lemma cleanTau_of_pos {m : ℕ} {P₁ Q₁ P₂ Q₂ : List (Fin m)}
    (hW₁ : IsSortingNetwork (m + 1) (P₁ ++ Q₁))
    (hW₂ : IsSortingNetwork (m + 1) (P₂ ++ Q₂))
    (D : Fin (m + 1) → Bool) (τ_sub : Fin (m + 1) → Fin (m + 1) → Sign)
    {a b : Fin (m + 1)} (h : isBadCross hW₁ hW₂ D τ_sub a b) :
    cleanTau hW₁ hW₂ D τ_sub a b = -(τ_sub a b) := by
  simp [cleanTau, h]

private lemma cleanTau_of_neg {m : ℕ} {P₁ Q₁ P₂ Q₂ : List (Fin m)}
    (hW₁ : IsSortingNetwork (m + 1) (P₁ ++ Q₁))
    (hW₂ : IsSortingNetwork (m + 1) (P₂ ++ Q₂))
    (D : Fin (m + 1) → Bool) (τ_sub : Fin (m + 1) → Fin (m + 1) → Sign)
    {a b : Fin (m + 1)} (h : ¬ isBadCross hW₁ hW₂ D τ_sub a b) :
    cleanTau hW₁ hW₂ D τ_sub a b = τ_sub a b := by
  simp [cleanTau, h]

private lemma not_isAltTriple_cleanTau {m : ℕ} {P₁ Q₁ P₂ Q₂ : List (Fin m)}
    (hW₁ : IsSortingNetwork (m + 1) (P₁ ++ Q₁))
    (hW₂ : IsSortingNetwork (m + 1) (P₂ ++ Q₂))
    (D : Fin (m + 1) → Bool) (τ_sub : Fin (m + 1) → Fin (m + 1) → Sign)
    (hno_alt_sub : ∀ t ∈ diffTriples hW₁ hW₂, ¬ IsAltTriple τ_sub t.1.1 t.1.2.1 t.1.2.2)
    (hnot_bad_diff : ∀ (a b : Fin (m + 1)) (hab : a < b),
      ((D a = true ∧ D b = false ∧ τ_sub a b = .neg) ∨
        (D a = false ∧ D b = true ∧ τ_sub a b = .pos)) →
      (((firstCrossing hW₁ a b hab).1 < P₁.length) ↔
        ((firstCrossing hW₂ a b hab).1 < P₂.length))) :
    ∀ t ∈ diffTriples hW₁ hW₂,
      ¬ IsAltTriple (cleanTau hW₁ hW₂ D τ_sub) t.1.1 t.1.2.1 t.1.2.2 := by
  intro t ht halt_c
  rcases t with ⟨⟨i, j, k⟩, hij, hjk⟩
  dsimp only at hij hjk halt_c
  have hik := hij.trans hjk
  by_cases hb1 : isBadCross hW₁ hW₂ D τ_sub i j
  · have hb1' := (isBadCross_iff hW₁ hW₂ D τ_sub hij).mp hb1
    by_cases hb2 : isBadCross hW₁ hW₂ D τ_sub i k
    · have hb2' := (isBadCross_iff hW₁ hW₂ D τ_sub hik).mp hb2
      have hnb3 : ¬ isBadCross hW₁ hW₂ D τ_sub j k := by
        intro hb3
        have hb3' := (isBadCross_iff hW₁ hW₂ D τ_sub hjk).mp hb3
        have c1 := hb1'.1; have c2 := hb2'.1; have c3 := hb3'.1
        cases h1 : D i <;> cases h2 : D j <;> cases h3 : D k <;>
          simp [h1, h2, h3] at c1 c2 c3
      rw [IsAltTriple_iff, cleanTau_of_pos hW₁ hW₂ D τ_sub hb1,
        cleanTau_of_pos hW₁ hW₂ D τ_sub hb2, cleanTau_of_neg hW₁ hW₂ D τ_sub hnb3] at halt_c
      rcases hb1'.1 with ⟨hdi1, _, s1⟩ | ⟨hdi1, _, s1⟩ <;>
        rcases hb2'.1 with ⟨hdi2, _, s2⟩ | ⟨hdi2, _, s2⟩
      · simp [s1, s2] at halt_c
      · rw [hdi1] at hdi2; cases hdi2
      · rw [hdi1] at hdi2; cases hdi2
      · simp [s1, s2] at halt_c
    · by_cases hb3 : isBadCross hW₁ hW₂ D τ_sub j k
      · have hb3' := (isBadCross_iff hW₁ hW₂ D τ_sub hjk).mp hb3
        rw [IsAltTriple_iff, cleanTau_of_pos hW₁ hW₂ D τ_sub hb1,
          cleanTau_of_neg hW₁ hW₂ D τ_sub hb2, cleanTau_of_pos hW₁ hW₂ D τ_sub hb3] at halt_c
        rcases hb1'.1 with ⟨_, hdj1, s1⟩ | ⟨_, hdj1, s1⟩ <;>
          rcases hb3'.1 with ⟨hdj3, _, s3⟩ | ⟨hdj3, _, s3⟩
        · rw [hdj1] at hdj3; cases hdj3
        · simp [s1, s3] at halt_c
        · simp [s1, s3] at halt_c
        · rw [hdj1] at hdj3; cases hdj3
      · rw [IsAltTriple_iff, cleanTau_of_pos hW₁ hW₂ D τ_sub hb1,
          cleanTau_of_neg hW₁ hW₂ D τ_sub hb2, cleanTau_of_neg hW₁ hW₂ D τ_sub hb3] at halt_c
        rcases hb1'.1 with ⟨hdi, hdj, s1⟩ | ⟨hdi, hdj, s1⟩
        · rw [s1, Sign.neg_neg] at halt_c
          have hc' : τ_sub i k = .neg ∧ τ_sub j k = .pos := by
            rcases halt_c with ⟨_, h1, h2⟩ | ⟨h0, _, _⟩
            · exact ⟨h1, h2⟩
            · cases h0
          cases hdk : D k
          · have hbad_ik : (D i = true ∧ D k = false ∧ τ_sub i k = .neg) ∨
                (D i = false ∧ D k = true ∧ τ_sub i k = .pos) := Or.inl ⟨hdi, hdk, hc'.1⟩
            have hiff_ik := hnot_bad_diff i k hik hbad_ik
            have hge1 : ¬ ((firstCrossing hW₁ i k hik).1 < P₁.length) := fun hlt1 ↦
              hb2 ((isBadCross_iff hW₁ hW₂ D τ_sub hik).mpr ⟨hbad_ik, hlt1, hiff_ik.mp hlt1⟩)
            have hge2 : ¬ ((firstCrossing hW₂ i k hik).1 < P₂.length) := mt hiff_ik.mpr hge1
            exact triple_same_order_of_shared_pair_lt hW₁ hW₂ ⟨(i, j, k), hij, hjk⟩
              hij hik (by simp [hjk.ne]) (by simp) (by simp) (by simp) (by simp)
              (Fin.lt_def.mpr (by have := hb1'.2.1; omega))
              (Fin.lt_def.mpr (by have := hb1'.2.2; omega)) ht
          · have hbad_jk : (D j = true ∧ D k = false ∧ τ_sub j k = .neg) ∨
                (D j = false ∧ D k = true ∧ τ_sub j k = .pos) := Or.inr ⟨hdj, hdk, hc'.2⟩
            have hiff_jk := hnot_bad_diff j k hjk hbad_jk
            have hge1 : ¬ ((firstCrossing hW₁ j k hjk).1 < P₁.length) := fun hlt1 ↦
              hb3 ((isBadCross_iff hW₁ hW₂ D τ_sub hjk).mpr ⟨hbad_jk, hlt1, hiff_jk.mp hlt1⟩)
            have hge2 : ¬ ((firstCrossing hW₂ j k hjk).1 < P₂.length) := mt hiff_jk.mpr hge1
            exact triple_same_order_of_shared_pair_lt hW₁ hW₂ ⟨(i, j, k), hij, hjk⟩
              hij hjk (by simp [hij.ne]) (by simp) (by simp) (by simp) (by simp)
              (Fin.lt_def.mpr (by have := hb1'.2.1; omega))
              (Fin.lt_def.mpr (by have := hb1'.2.2; omega)) ht
        · rw [s1, Sign.neg_pos] at halt_c
          have hc' : τ_sub i k = .pos ∧ τ_sub j k = .neg := by
            rcases halt_c with ⟨h0, _, _⟩ | ⟨_, h1, h2⟩
            · cases h0
            · exact ⟨h1, h2⟩
          cases hdk : D k
          · have hbad_jk : (D j = true ∧ D k = false ∧ τ_sub j k = .neg) ∨
                (D j = false ∧ D k = true ∧ τ_sub j k = .pos) := Or.inl ⟨hdj, hdk, hc'.2⟩
            have hiff_jk := hnot_bad_diff j k hjk hbad_jk
            have hge1 : ¬ ((firstCrossing hW₁ j k hjk).1 < P₁.length) := fun hlt1 ↦
              hb3 ((isBadCross_iff hW₁ hW₂ D τ_sub hjk).mpr ⟨hbad_jk, hlt1, hiff_jk.mp hlt1⟩)
            have hge2 : ¬ ((firstCrossing hW₂ j k hjk).1 < P₂.length) := mt hiff_jk.mpr hge1
            exact triple_same_order_of_shared_pair_lt hW₁ hW₂ ⟨(i, j, k), hij, hjk⟩
              hij hjk (by simp [hij.ne]) (by simp) (by simp) (by simp) (by simp)
              (Fin.lt_def.mpr (by have := hb1'.2.1; omega))
              (Fin.lt_def.mpr (by have := hb1'.2.2; omega)) ht
          · have hbad_ik : (D i = true ∧ D k = false ∧ τ_sub i k = .neg) ∨
                (D i = false ∧ D k = true ∧ τ_sub i k = .pos) := Or.inr ⟨hdi, hdk, hc'.1⟩
            have hiff_ik := hnot_bad_diff i k hik hbad_ik
            have hge1 : ¬ ((firstCrossing hW₁ i k hik).1 < P₁.length) := fun hlt1 ↦
              hb2 ((isBadCross_iff hW₁ hW₂ D τ_sub hik).mpr ⟨hbad_ik, hlt1, hiff_ik.mp hlt1⟩)
            have hge2 : ¬ ((firstCrossing hW₂ i k hik).1 < P₂.length) := mt hiff_ik.mpr hge1
            exact triple_same_order_of_shared_pair_lt hW₁ hW₂ ⟨(i, j, k), hij, hjk⟩
              hij hik (by simp [hjk.ne]) (by simp) (by simp) (by simp) (by simp)
              (Fin.lt_def.mpr (by have := hb1'.2.1; omega))
              (Fin.lt_def.mpr (by have := hb1'.2.2; omega)) ht
  · by_cases hb2 : isBadCross hW₁ hW₂ D τ_sub i k
    · have hb2' := (isBadCross_iff hW₁ hW₂ D τ_sub hik).mp hb2
      by_cases hb3 : isBadCross hW₁ hW₂ D τ_sub j k
      · have hb3' := (isBadCross_iff hW₁ hW₂ D τ_sub hjk).mp hb3
        rw [IsAltTriple_iff, cleanTau_of_neg hW₁ hW₂ D τ_sub hb1,
          cleanTau_of_pos hW₁ hW₂ D τ_sub hb2, cleanTau_of_pos hW₁ hW₂ D τ_sub hb3] at halt_c
        rcases hb2'.1 with ⟨_, hdk2, s2⟩ | ⟨_, hdk2, s2⟩ <;>
          rcases hb3'.1 with ⟨_, hdk3, s3⟩ | ⟨_, hdk3, s3⟩
        · simp [s2, s3] at halt_c
        · rw [hdk2] at hdk3; cases hdk3
        · rw [hdk2] at hdk3; cases hdk3
        · simp [s2, s3] at halt_c
      · rw [IsAltTriple_iff, cleanTau_of_neg hW₁ hW₂ D τ_sub hb1,
          cleanTau_of_pos hW₁ hW₂ D τ_sub hb2, cleanTau_of_neg hW₁ hW₂ D τ_sub hb3] at halt_c
        rcases hb2'.1 with ⟨hdi, hdk, s2⟩ | ⟨hdi, hdk, s2⟩
        · rw [s2, Sign.neg_neg] at halt_c
          have hc' : τ_sub i j = .neg ∧ τ_sub j k = .neg := by
            rcases halt_c with ⟨_, h0, _⟩ | ⟨h1, _, h2⟩
            · cases h0
            · exact ⟨h1, h2⟩
          cases hdj : D j
          · have hbad_ij : (D i = true ∧ D j = false ∧ τ_sub i j = .neg) ∨
                (D i = false ∧ D j = true ∧ τ_sub i j = .pos) := Or.inl ⟨hdi, hdj, hc'.1⟩
            have hiff_ij := hnot_bad_diff i j hij hbad_ij
            have hge1 : ¬ ((firstCrossing hW₁ i j hij).1 < P₁.length) := fun hlt1 ↦
              hb1 ((isBadCross_iff hW₁ hW₂ D τ_sub hij).mpr ⟨hbad_ij, hlt1, hiff_ij.mp hlt1⟩)
            have hge2 : ¬ ((firstCrossing hW₂ i j hij).1 < P₂.length) := mt hiff_ij.mpr hge1
            exact triple_same_order_of_shared_pair_lt hW₁ hW₂ ⟨(i, j, k), hij, hjk⟩
              hik hij (by simp [hjk.ne.symm]) (by simp) (by simp) (by simp) (by simp)
              (Fin.lt_def.mpr (by have := hb2'.2.1; omega))
              (Fin.lt_def.mpr (by have := hb2'.2.2; omega)) ht
          · have hbad_jk : (D j = true ∧ D k = false ∧ τ_sub j k = .neg) ∨
                (D j = false ∧ D k = true ∧ τ_sub j k = .pos) := Or.inl ⟨hdj, hdk, hc'.2⟩
            have hiff_jk := hnot_bad_diff j k hjk hbad_jk
            have hge1 : ¬ ((firstCrossing hW₁ j k hjk).1 < P₁.length) := fun hlt1 ↦
              hb3 ((isBadCross_iff hW₁ hW₂ D τ_sub hjk).mpr ⟨hbad_jk, hlt1, hiff_jk.mp hlt1⟩)
            have hge2 : ¬ ((firstCrossing hW₂ j k hjk).1 < P₂.length) := mt hiff_jk.mpr hge1
            exact triple_same_order_of_shared_pair_lt hW₁ hW₂ ⟨(i, j, k), hij, hjk⟩
              hik hjk (by simp [hij.ne]) (by simp) (by simp) (by simp) (by simp)
              (Fin.lt_def.mpr (by have := hb2'.2.1; omega))
              (Fin.lt_def.mpr (by have := hb2'.2.2; omega)) ht
        · rw [s2, Sign.neg_pos] at halt_c
          have hc' : τ_sub i j = .pos ∧ τ_sub j k = .pos := by
            rcases halt_c with ⟨h1, _, h2⟩ | ⟨_, h0, _⟩
            · exact ⟨h1, h2⟩
            · cases h0
          cases hdj : D j
          · have hbad_jk : (D j = true ∧ D k = false ∧ τ_sub j k = .neg) ∨
                (D j = false ∧ D k = true ∧ τ_sub j k = .pos) := Or.inr ⟨hdj, hdk, hc'.2⟩
            have hiff_jk := hnot_bad_diff j k hjk hbad_jk
            have hge1 : ¬ ((firstCrossing hW₁ j k hjk).1 < P₁.length) := fun hlt1 ↦
              hb3 ((isBadCross_iff hW₁ hW₂ D τ_sub hjk).mpr ⟨hbad_jk, hlt1, hiff_jk.mp hlt1⟩)
            have hge2 : ¬ ((firstCrossing hW₂ j k hjk).1 < P₂.length) := mt hiff_jk.mpr hge1
            exact triple_same_order_of_shared_pair_lt hW₁ hW₂ ⟨(i, j, k), hij, hjk⟩
              hik hjk (by simp [hij.ne]) (by simp) (by simp) (by simp) (by simp)
              (Fin.lt_def.mpr (by have := hb2'.2.1; omega))
              (Fin.lt_def.mpr (by have := hb2'.2.2; omega)) ht
          · have hbad_ij : (D i = true ∧ D j = false ∧ τ_sub i j = .neg) ∨
                (D i = false ∧ D j = true ∧ τ_sub i j = .pos) := Or.inr ⟨hdi, hdj, hc'.1⟩
            have hiff_ij := hnot_bad_diff i j hij hbad_ij
            have hge1 : ¬ ((firstCrossing hW₁ i j hij).1 < P₁.length) := fun hlt1 ↦
              hb1 ((isBadCross_iff hW₁ hW₂ D τ_sub hij).mpr ⟨hbad_ij, hlt1, hiff_ij.mp hlt1⟩)
            have hge2 : ¬ ((firstCrossing hW₂ i j hij).1 < P₂.length) := mt hiff_ij.mpr hge1
            exact triple_same_order_of_shared_pair_lt hW₁ hW₂ ⟨(i, j, k), hij, hjk⟩
              hik hij (by simp [hjk.ne.symm]) (by simp) (by simp) (by simp) (by simp)
              (Fin.lt_def.mpr (by have := hb2'.2.1; omega))
              (Fin.lt_def.mpr (by have := hb2'.2.2; omega)) ht
    · by_cases hb3 : isBadCross hW₁ hW₂ D τ_sub j k
      · have hb3' := (isBadCross_iff hW₁ hW₂ D τ_sub hjk).mp hb3
        rw [IsAltTriple_iff, cleanTau_of_neg hW₁ hW₂ D τ_sub hb1,
          cleanTau_of_neg hW₁ hW₂ D τ_sub hb2, cleanTau_of_pos hW₁ hW₂ D τ_sub hb3] at halt_c
        rcases hb3'.1 with ⟨hdj, hdk, s3⟩ | ⟨hdj, hdk, s3⟩
        · rw [s3, Sign.neg_neg] at halt_c
          have hc' : τ_sub i j = .pos ∧ τ_sub i k = .neg := by
            rcases halt_c with ⟨h1, h2, _⟩ | ⟨_, _, h0⟩
            · exact ⟨h1, h2⟩
            · cases h0
          cases hdi : D i
          · have hbad_ij : (D i = true ∧ D j = false ∧ τ_sub i j = .neg) ∨
                (D i = false ∧ D j = true ∧ τ_sub i j = .pos) := Or.inr ⟨hdi, hdj, hc'.1⟩
            have hiff_ij := hnot_bad_diff i j hij hbad_ij
            have hge1 : ¬ ((firstCrossing hW₁ i j hij).1 < P₁.length) := fun hlt1 ↦
              hb1 ((isBadCross_iff hW₁ hW₂ D τ_sub hij).mpr ⟨hbad_ij, hlt1, hiff_ij.mp hlt1⟩)
            have hge2 : ¬ ((firstCrossing hW₂ i j hij).1 < P₂.length) := mt hiff_ij.mpr hge1
            exact triple_same_order_of_shared_pair_lt hW₁ hW₂ ⟨(i, j, k), hij, hjk⟩
              hjk hij (by simp [hij.ne.symm]) (by simp) (by simp) (by simp) (by simp)
              (Fin.lt_def.mpr (by have := hb3'.2.1; omega))
              (Fin.lt_def.mpr (by have := hb3'.2.2; omega)) ht
          · have hbad_ik : (D i = true ∧ D k = false ∧ τ_sub i k = .neg) ∨
                (D i = false ∧ D k = true ∧ τ_sub i k = .pos) := Or.inl ⟨hdi, hdk, hc'.2⟩
            have hiff_ik := hnot_bad_diff i k hik hbad_ik
            have hge1 : ¬ ((firstCrossing hW₁ i k hik).1 < P₁.length) := fun hlt1 ↦
              hb2 ((isBadCross_iff hW₁ hW₂ D τ_sub hik).mpr ⟨hbad_ik, hlt1, hiff_ik.mp hlt1⟩)
            have hge2 : ¬ ((firstCrossing hW₂ i k hik).1 < P₂.length) := mt hiff_ik.mpr hge1
            exact triple_same_order_of_shared_pair_lt hW₁ hW₂ ⟨(i, j, k), hij, hjk⟩
              hjk hik (by simp [hij.ne.symm]) (by simp) (by simp) (by simp) (by simp)
              (Fin.lt_def.mpr (by have := hb3'.2.1; omega))
              (Fin.lt_def.mpr (by have := hb3'.2.2; omega)) ht
        · rw [s3, Sign.neg_pos] at halt_c
          have hc' : τ_sub i j = .neg ∧ τ_sub i k = .pos := by
            rcases halt_c with ⟨_, _, h0⟩ | ⟨h1, h2, _⟩
            · cases h0
            · exact ⟨h1, h2⟩
          cases hdi : D i
          · have hbad_ik : (D i = true ∧ D k = false ∧ τ_sub i k = .neg) ∨
                (D i = false ∧ D k = true ∧ τ_sub i k = .pos) := Or.inr ⟨hdi, hdk, hc'.2⟩
            have hiff_ik := hnot_bad_diff i k hik hbad_ik
            have hge1 : ¬ ((firstCrossing hW₁ i k hik).1 < P₁.length) := fun hlt1 ↦
              hb2 ((isBadCross_iff hW₁ hW₂ D τ_sub hik).mpr ⟨hbad_ik, hlt1, hiff_ik.mp hlt1⟩)
            have hge2 : ¬ ((firstCrossing hW₂ i k hik).1 < P₂.length) := mt hiff_ik.mpr hge1
            exact triple_same_order_of_shared_pair_lt hW₁ hW₂ ⟨(i, j, k), hij, hjk⟩
              hjk hik (by simp [hij.ne.symm]) (by simp) (by simp) (by simp) (by simp)
              (Fin.lt_def.mpr (by have := hb3'.2.1; omega))
              (Fin.lt_def.mpr (by have := hb3'.2.2; omega)) ht
          · have hbad_ij : (D i = true ∧ D j = false ∧ τ_sub i j = .neg) ∨
                (D i = false ∧ D j = true ∧ τ_sub i j = .pos) := Or.inl ⟨hdi, hdj, hc'.1⟩
            have hiff_ij := hnot_bad_diff i j hij hbad_ij
            have hge1 : ¬ ((firstCrossing hW₁ i j hij).1 < P₁.length) := fun hlt1 ↦
              hb1 ((isBadCross_iff hW₁ hW₂ D τ_sub hij).mpr ⟨hbad_ij, hlt1, hiff_ij.mp hlt1⟩)
            have hge2 : ¬ ((firstCrossing hW₂ i j hij).1 < P₂.length) := mt hiff_ij.mpr hge1
            exact triple_same_order_of_shared_pair_lt hW₁ hW₂ ⟨(i, j, k), hij, hjk⟩
              hjk hij (by simp [hij.ne.symm]) (by simp) (by simp) (by simp) (by simp)
              (Fin.lt_def.mpr (by have := hb3'.2.1; omega))
              (Fin.lt_def.mpr (by have := hb3'.2.2; omega)) ht
      · rw [IsAltTriple_iff, cleanTau_of_neg hW₁ hW₂ D τ_sub hb1,
          cleanTau_of_neg hW₁ hW₂ D τ_sub hb2, cleanTau_of_neg hW₁ hW₂ D τ_sub hb3] at halt_c
        exact hno_alt_sub ⟨(i, j, k), hij, hjk⟩ ht ((IsAltTriple_iff _ _ _ _).mpr halt_c)

private theorem pairSignedWord_eq_of_not_alt_diff :
    ∀ (n : ℕ) {S U : List (Fin (n - 1))}
      (hS : IsSortingNetwork n S) (hU : IsSortingNetwork n U)
      (τ : Fin n → Fin n → Sign)
      (_hno_alt : ∀ t ∈ diffTriples hS hU, ¬ IsAltTriple τ t.1.1 t.1.2.1 t.1.2.2),
      pairSignedWord S τ = pairSignedWord U τ
  | 0, S, U, hS, hU, _, _ => by
    have hS0 : S = [] := List.eq_nil_of_length_eq_zero hS.1
    have hU0 : U = [] := List.eq_nil_of_length_eq_zero hU.1
    subst hS0; subst hU0; rfl
  | 1, S, U, hS, hU, _, _ => by
    have hS0 : S = [] := List.eq_nil_of_length_eq_zero hS.1
    have hU0 : U = [] := List.eq_nil_of_length_eq_zero hU.1
    subst hS0; subst hU0; rfl
  | 2, S, U, hS, hU, _, _ => by
    rcases List.length_eq_one_iff.mp hS.1 with ⟨a, rfl⟩
    rcases List.length_eq_one_iff.mp hU.1 with ⟨b, rfl⟩
    have hab : a = b := Fin.ext (by omega)
    subst hab; rfl
  | 3, S, U, hS, hU, τ, hno_alt => by
    let T := conjugateNetwork (n := 3) U
    have hT : IsSortingNetwork 3 T := isSortingNetwork_conjugateNetwork hU
    let σ0 : Fin S.length → Sign := netSig (n := 3) S τ
    let σ := (unlinkedLoopSigEquiv (n := 3) S hS T hT).symm σ0
    have hfirst : loopFirstSig σ.1 = σ0 :=
      (unlinkedLoopSigEquiv (n := 3) S hS T hT).apply_symm_apply σ0
    have hU_eq : conjugateNetwork (n := 3) T = U := conjugateNetwork_involutive U
    have hmil : milnorThree (sortingLoopBraid (n := 3) S hS T hT σ.1)
        0 1 2 (by decide) (by decide) = 0 := by
      rw [milnorThree_sortingLoopBraid_of_isUnlinked (n := 3) S hS T hT σ.1 σ.2
        0 1 2 (by decide) (by decide)]
      split_ifs with hm halt
      · exfalso
        have hm' := (mem_diffTriples_congr_right hS (isSortingNetwork_conjugateNetwork hT) hU
          hU_eq _).mp hm
        apply hno_alt _ hm'
        rw [hfirst] at halt
        dsimp only [σ0] at halt
        simp only [netSig_apply, crossingPair_firstCrossing] at halt
        exact (IsAltTriple_iff _ _ _ _).mpr halt
      · exfalso
        have hm' := (mem_diffTriples_congr_right hS (isSortingNetwork_conjugateNetwork hT) hU
          hU_eq _).mp hm
        apply hno_alt _ hm'
        rw [hfirst] at halt
        dsimp only [σ0] at halt
        simp only [netSig_apply, crossingPair_firstCrossing] at halt
        exact (IsAltTriple_iff _ _ _ _).mpr halt
      · rfl
      · rfl
    have hg1 :=
      unlinked_three_sortingLoopBraid_eq_one_of_milnorThree_eq_zero S hS T hT σ.1 σ.2 hmil
    have hcoe : (sortingLoopBraid (n := 3) S hS T hT σ.1 : BraidGroup 3) = 1 :=
      congrArg Subtype.val hg1
    rw [coe_sortingLoopBraid_eq_mul_inv, mul_inv_eq_one] at hcoe
    have hconj_sig : signedBraidWord (n := 3) (conjugateNetwork T) (loopConjSecondSig σ.1) =
        pairSignedWord (n := 3) U τ := by
      have hlen_le : U.length ≤ (conjugateNetwork T).length := by
        simp [T]
      have h := signedBraidWord_congr_eq_gt (n := 3) hU_eq hlen_le (loopConjSecondSig σ.1)
      rw [h]
      refine congrArg (signedBraidWord (n := 3) U) (funext fun k ↦ ?_)
      have hkT : k.1 < (conjugateNetwork T).length := Nat.lt_of_lt_of_le k.2 hlen_le
      have hlt := crossingPair_lt (n := 3) U k
      set p := (crossingPair (n := 3) U k).1; set q := (crossingPair (n := 3) U k).2
      have hunl_pq := loopConjSecondSig_firstCrossing_eq_of_isUnlinked σ.2 p q hlt
      have hcp_T : crossingPair (n := 3) (conjugateNetwork T) ⟨k.1, hkT⟩ = (p, q) := by
        rw [crossingPair_congr_gt (n := 3) hU_eq k.1 hkT k.2]
      have hidx : (⟨k.1, hkT⟩ : Fin (conjugateNetwork T).length) =
          firstCrossing (isSortingNetwork_conjugateNetwork hT) p q hlt :=
        ((firstCrossing_eq_iff (isSortingNetwork_conjugateNetwork hT) p q hlt
          ⟨k.1, hkT⟩).mpr hcp_T).symm
      rw [hidx, hunl_pq, hfirst]
      dsimp only [σ0, p, q]
      simp only [netSig_apply, crossingPair_firstCrossing]
    rw [hfirst, ← pairSignedWord_def, hconj_sig] at hcoe
    exact hcoe
  | m + 4, S, U, hS, hU, τ, hno_alt => by
    set m' := m + 2
    have ih := fun {S₀ U₀ : List (Fin ((m' + 1) - 1))}
      (hS₀ : IsSortingNetwork (m' + 1) S₀) (hU₀ : IsSortingNetwork (m' + 1) U₀)
      (τ₀ : Fin (m' + 1) → Fin (m' + 1) → Sign)
      (h₀ : ∀ t ∈ diffTriples hS₀ hU₀, ¬ IsAltTriple τ₀ t.1.1 t.1.2.1 t.1.2.2) ↦
      pairSignedWord_eq_of_not_alt_diff (m + 3) hS₀ hU₀ τ₀ h₀
    rcases exists_sweep_commEquiv (m := m') hS with ⟨P₁, Q₁, hc₁, hW₁⟩
    rcases exists_sweep_commEquiv (m := m') hU with ⟨P₂, Q₂, hc₂, hW₂⟩
    set S₁ := P₁.map Fin.castSucc ++ topDescSweep m' (m' + 1) le_rfl ++ Q₁.map Fin.succ
    set S₂ := P₂.map Fin.castSucc ++ topDescSweep m' (m' + 1) le_rfl ++ Q₂.map Fin.succ
    have hS₁ : IsSortingNetwork (m' + 2) S₁ := isSortingNetwork_of_isCommutationEquiv hS hc₁
    have hS₂ : IsSortingNetwork (m' + 2) S₂ := isSortingNetwork_of_isCommutationEquiv hU hc₂
    have hcomm_eq1 : pairSignedWord (n := m' + 2) S τ = pairSignedWord (n := m' + 2) S₁ τ := by
      rw [pairSignedWord_def, pairSignedWord_def]
      refine signedBraidWord_eq_of_isCommutationEquiv hS hS₁ hc₁
        (netSig (n := m' + 2) S τ) (netSig (n := m' + 2) S₁ τ) fun p q hpq ↦ ?_
      simp only [netSig_apply, crossingPair_firstCrossing]
    have hcomm_eq2 : pairSignedWord (n := m' + 2) U τ = pairSignedWord (n := m' + 2) S₂ τ := by
      rw [pairSignedWord_def, pairSignedWord_def]
      refine signedBraidWord_eq_of_isCommutationEquiv hU hS₂ hc₂
        (netSig (n := m' + 2) U τ) (netSig (n := m' + 2) S₂ τ) fun p q hpq ↦ ?_
      simp only [netSig_apply, crossingPair_firstCrossing]
    rw [hcomm_eq1, hcomm_eq2]
    have hdiff_S12 : diffTriples hS₁ hS₂ = diffTriples hS hU := by
      have hdiff_c : ∀ {x y z : List (Fin (m' + 1))}
          (hx : IsSortingNetwork (m' + 2) x) (hy : IsSortingNetwork (m' + 2) y)
          (hz : IsSortingNetwork (m' + 2) z),
          IsCommutationEquiv (n := m' + 2) x y → diffTriples hx hz = diffTriples hy hz := by
        intro x y z hx hy hz hc
        induction hc with
        | refl => rfl
        | tail hprev hstep ihc =>
          have hm0 := isSortingNetwork_of_isCommutationEquiv hx hprev
          exact (ihc hm0).trans (diffTriples_eq_of_isCommutationStep hm0 hy hz hstep)
      calc diffTriples hS₁ hS₂
          = diffTriples hS₂ hS₁ := diffTriples_comm hS₁ hS₂
        _ = diffTriples hU hS₁ := (hdiff_c hU hS₂ hS₁ hc₂).symm
        _ = diffTriples hS₁ hU := diffTriples_comm hU hS₁
        _ = diffTriples hS hU := (hdiff_c hS hS₁ hU hc₁).symm
    have hno_alt12 : ∀ t ∈ diffTriples hS₁ hS₂, ¬ IsAltTriple τ t.1.1 t.1.2.1 t.1.2.2 := by
      rw [hdiff_S12]; exact hno_alt
    let τ_sub : Fin (m' + 1) → Fin (m' + 1) → Sign := fun a b ↦ τ a.castSucc b.castSucc
    have hno_alt_sub : ∀ t ∈ diffTriples hW₁ hW₂, ¬ IsAltTriple τ_sub t.1.1 t.1.2.1 t.1.2.2 := by
      intro t ht
      exact hno_alt12 _ (diffTriples_sub_of_sweepForm hW₁ hW₂ hS₁ hS₂ t ht)
    have hbW_eq : pairSignedWord (n := m' + 1) (P₁ ++ Q₁) τ_sub =
        pairSignedWord (n := m' + 1) (P₂ ++ Q₂) τ_sub :=
      ih hW₁ hW₂ τ_sub hno_alt_sub
    set b₁ := pairSignedWord (n := m' + 2) S₁ τ
    set b₂ := pairSignedWord (n := m' + 2) S₂ τ
    have hg_pure : b₁ * b₂⁻¹ ∈ pureSubgroup (m' + 2) := by
      dsimp only [b₁, b₂]
      rw [pairSignedWord_def, pairSignedWord_def, mem_pureSubgroup, map_mul, map_inv,
        permHom_signedBraidWord (n := m' + 2), permHom_signedBraidWord (n := m' + 2),
        hS₁.2, hS₂.2, mul_inv_cancel]
    set g : pureSubgroup (m' + 2) := ⟨b₁ * b₂⁻¹, hg_pure⟩
    set comb := (pureBraidCombingEquiv (m' + 1)).symm g
    have hg_fact : g.1 = pureLastHom (m' + 1) comb.left * castSuccHom (m' + 1) comb.right.1 :=
      (pureBraidCombingEquiv_symm_left_mul_right g).symm
    have hright_one : comb.right = 1 := by
      ext1
      rw [Subgroup.coe_one]
      apply artinRep_injective (m' + 1)
      rw [map_one]
      ext w
      suffices ∀ k : Fin (m' + 1),
          artinRep (m' + 1) comb.right.1 (FreeGroup.of k) = FreeGroup.of k by
        have hhom : (artinRep (m' + 1) comb.right.1).toMonoidHom = MonoidHom.id _ :=
          FreeGroup.ext_hom _ _ this
        exact DFunLike.congr_fun hhom w
      intro k
      set fk := (artinRep (m' + 1) (pairSignedWord (n := m' + 1) (P₂ ++ Q₂) τ_sub)).symm
        (FreeGroup.of k)
      have hon_im : ∀ j : Fin (m' + 1),
          artinRep (m' + 1) comb.right.1
              (artinRep (m' + 1) (pairSignedWord (n := m' + 1) (P₂ ++ Q₂) τ_sub)
                (FreeGroup.of j)) =
            artinRep (m' + 1) (pairSignedWord (n := m' + 1) (P₂ ++ Q₂) τ_sub)
              (FreeGroup.of j) := by
        intro j
        set z := artinRep (m' + 2) b₂ (FreeGroup.of j.succ)
        have hz_kill : killLastHom (m' + 1) z =
            artinRep (m' + 1) (pairSignedWord (n := m' + 1) (P₂ ++ Q₂) τ_sub)
              (FreeGroup.of j) :=
          killLastHom_artinRep_sweepForm P₂ Q₂ τ j
        have hgz : artinRep (m' + 2) g.1 z = artinRep (m' + 2) b₁ (FreeGroup.of j.succ) := by
          simp only [g, z, map_mul, map_inv, MulAut.mul_apply, MulAut.inv_def,
            MulEquiv.symm_apply_apply]
        have h1 := congrArg (killLastHom (m' + 1)) hgz
        rw [killLastHom_artinRep_sweepForm P₁ Q₁ τ j, hbW_eq] at h1
        have hm := killLastHom_artinRep_mixedBraidHom (m' + 1) ⟨comb.left, comb.right.1⟩ z
        simp only [mixedBraidHom_mk] at hm
        rw [← hg_fact] at hm
        rw [hm, hz_kill] at h1
        exact h1
      have hcomp_eq : (artinRep (m' + 1) comb.right.1).toMonoidHom.comp
          (artinRep (m' + 1) (pairSignedWord (n := m' + 1) (P₂ ++ Q₂) τ_sub)).toMonoidHom =
          (artinRep (m' + 1) (pairSignedWord (n := m' + 1) (P₂ ++ Q₂) τ_sub)).toMonoidHom :=
        FreeGroup.ext_hom _ _ hon_im
      have happ_fk := DFunLike.congr_fun hcomp_eq fk
      simpa [fk] using happ_fk
    have hg_pureLast : g.1 = pureLastHom (m' + 1) comb.left := by
      rw [hg_fact, hright_one, Subgroup.coe_one, map_one, mul_one]
    let D : Fin (m' + 1) → Bool := fun a ↦ decide (τ a.castSucc (Fin.last (m' + 1)) = .pos)
    let τ_clean := cleanTau hW₁ hW₂ D τ_sub
    have hnot_bad_diff : ∀ (a b : Fin (m' + 1)) (hab : a < b),
        ((D a = true ∧ D b = false ∧ τ_sub a b = .neg) ∨
          (D a = false ∧ D b = true ∧ τ_sub a b = .pos)) →
        (((firstCrossing hW₁ a b hab).1 < P₁.length) ↔
          ((firstCrossing hW₂ a b hab).1 < P₂.length)) := by
      intro a b hab hbad
      by_contra hiff_neg
      have hmem_top : (⟨(a.castSucc, b.castSucc, Fin.last (m' + 1)),
          ⟨Fin.castSucc_lt_castSucc_iff.mpr hab, Fin.castSucc_lt_last b⟩⟩ :
            OrderedTriple (m' + 2)) ∈ diffTriples hS₁ hS₂ := by
        rw [diffTriples_last_iff_of_sweepForm hW₁ hW₂ hS₁ hS₂ a b hab]
        tauto
      apply hno_alt12 _ hmem_top
      rw [IsAltTriple_iff]
      rcases hbad with ⟨hda, hdb, hneg_ab⟩ | ⟨hda, hdb, hpos_ab⟩
      · have ha_pos : τ a.castSucc (Fin.last (m' + 1)) = .pos := of_decide_eq_true hda
        have hb_neg : τ b.castSucc (Fin.last (m' + 1)) = .neg := by
          cases h : τ b.castSucc (Fin.last (m' + 1))
          · exfalso; exact Bool.false_ne_true (hdb.symm.trans (decide_eq_true h))
          · rfl
        exact Or.inr ⟨hneg_ab, ha_pos, hb_neg⟩
      · have ha_neg : τ a.castSucc (Fin.last (m' + 1)) = .neg := by
          cases h : τ a.castSucc (Fin.last (m' + 1))
          · exfalso; exact Bool.false_ne_true (hda.symm.trans (decide_eq_true h))
          · rfl
        have hb_pos : τ b.castSucc (Fin.last (m' + 1)) = .pos := of_decide_eq_true hdb
        exact Or.inl ⟨hpos_ab, ha_neg, hb_pos⟩
    have hno_alt_clean :=
      not_isAltTriple_cleanTau hW₁ hW₂ D τ_sub hno_alt_sub hnot_bad_diff
    have hbW_clean : pairSignedWord (n := m' + 1) (P₁ ++ Q₁) τ_clean =
        pairSignedWord (n := m' + 1) (P₂ ++ Q₂) τ_clean :=
      ih hW₁ hW₂ τ_clean hno_alt_clean
    have hsplit_PQ : ∀ (P Q : List (Fin m')) (τ' : Fin (m' + 1) → Fin (m' + 1) → Sign),
        pairSignedWord (n := m' + 1) (P ++ Q) τ' =
          pairSignedWord (n := m' + 1) P τ' *
            signedBraidWord (n := m' + 1) Q
              (fun k ↦ netSig (n := m' + 1) (P ++ Q) τ' ⟨P.length + k.1, by simp⟩) := by
      intro P Q τ'
      rw [pairSignedWord_def, pairSignedWord_def, signedBraidWord_append (n := m' + 1)]
      congr 2; ext k
      have hcp := crossingPair_append_left_gt (n := m' + 1) P Q k.1 k.2
      simp only [netSig_apply]; rw [hcp]
    have hQ1_same : (fun k : Fin Q₁.length ↦
          netSig (n := m' + 1) (P₁ ++ Q₁) τ_clean ⟨P₁.length + k.1, by simp⟩) =
        (fun k : Fin Q₁.length ↦
          netSig (n := m' + 1) (P₁ ++ Q₁) τ_sub ⟨P₁.length + k.1, by simp⟩) := by
      ext k
      set idx : Fin (P₁ ++ Q₁).length := ⟨P₁.length + k.1, by simp⟩
      have hlt := crossingPair_lt (n := m' + 1) (P₁ ++ Q₁) idx
      set p := (crossingPair (n := m' + 1) (P₁ ++ Q₁) idx).1
      set q := (crossingPair (n := m' + 1) (P₁ ++ Q₁) idx).2
      have hfc : firstCrossing hW₁ p q hlt = idx := (firstCrossing_eq_iff hW₁ p q hlt idx).mpr rfl
      have hnot_bad : ¬ isBadCross hW₁ hW₂ D τ_sub p q := by
        rw [isBadCross_iff hW₁ hW₂ D τ_sub hlt, hfc]
        intro h; have := h.2.1; simp only [idx] at this; omega
      exact cleanTau_of_neg hW₁ hW₂ D τ_sub hnot_bad
    have hQ2_same : (fun k : Fin Q₂.length ↦
          netSig (n := m' + 1) (P₂ ++ Q₂) τ_clean ⟨P₂.length + k.1, by simp⟩) =
        (fun k : Fin Q₂.length ↦
          netSig (n := m' + 1) (P₂ ++ Q₂) τ_sub ⟨P₂.length + k.1, by simp⟩) := by
      ext k
      set idx : Fin (P₂ ++ Q₂).length := ⟨P₂.length + k.1, by simp⟩
      have hlt := crossingPair_lt (n := m' + 1) (P₂ ++ Q₂) idx
      set p := (crossingPair (n := m' + 1) (P₂ ++ Q₂) idx).1
      set q := (crossingPair (n := m' + 1) (P₂ ++ Q₂) idx).2
      have hfc : firstCrossing hW₂ p q hlt = idx := (firstCrossing_eq_iff hW₂ p q hlt idx).mpr rfl
      have hnot_bad : ¬ isBadCross hW₁ hW₂ D τ_sub p q := by
        rw [isBadCross_iff hW₁ hW₂ D τ_sub hlt, hfc]
        intro h; have := h.2.2; simp only [idx] at this; omega
      exact cleanTau_of_neg hW₁ hW₂ D τ_sub hnot_bad
    rw [hsplit_PQ, hsplit_PQ] at hbW_eq
    rw [hsplit_PQ, hsplit_PQ, hQ1_same, hQ2_same] at hbW_clean
    have hratio_eq :
        (pairSignedWord (n := m' + 1) P₂ τ_sub)⁻¹ * pairSignedWord (n := m' + 1) P₁ τ_sub =
        (pairSignedWord (n := m' + 1) P₂ τ_clean)⁻¹ * pairSignedWord (n := m' + 1) P₁ τ_clean := by
      set q₁ := signedBraidWord (n := m' + 1) Q₁
        (fun k ↦ netSig (n := m' + 1) (P₁ ++ Q₁) τ_sub ⟨P₁.length + k.1, by simp⟩)
      set q₂ := signedBraidWord (n := m' + 1) Q₂
        (fun k ↦ netSig (n := m' + 1) (P₂ ++ Q₂) τ_sub ⟨P₂.length + k.1, by simp⟩)
      have h1 : (pairSignedWord (n := m' + 1) P₂ τ_sub)⁻¹ *
          pairSignedWord (n := m' + 1) P₁ τ_sub = q₂ * q₁⁻¹ := by
        apply mul_right_cancel (b := q₁)
        calc (pairSignedWord (n := m' + 1) P₂ τ_sub)⁻¹ *
              pairSignedWord (n := m' + 1) P₁ τ_sub * q₁
            = (pairSignedWord (n := m' + 1) P₂ τ_sub)⁻¹ *
                (pairSignedWord (n := m' + 1) P₁ τ_sub * q₁) := by group
          _ = (pairSignedWord (n := m' + 1) P₂ τ_sub)⁻¹ *
                (pairSignedWord (n := m' + 1) P₂ τ_sub * q₂) := by rw [hbW_eq]
          _ = q₂ * q₁⁻¹ * q₁ := by group
      have h2 : (pairSignedWord (n := m' + 1) P₂ τ_clean)⁻¹ *
          pairSignedWord (n := m' + 1) P₁ τ_clean = q₂ * q₁⁻¹ := by
        apply mul_right_cancel (b := q₁)
        calc (pairSignedWord (n := m' + 1) P₂ τ_clean)⁻¹ *
              pairSignedWord (n := m' + 1) P₁ τ_clean * q₁
            = (pairSignedWord (n := m' + 1) P₂ τ_clean)⁻¹ *
                (pairSignedWord (n := m' + 1) P₁ τ_clean * q₁) := by group
          _ = (pairSignedWord (n := m' + 1) P₂ τ_clean)⁻¹ *
                (pairSignedWord (n := m' + 1) P₂ τ_clean * q₂) := by rw [hbW_clean]
          _ = q₂ * q₁⁻¹ * q₁ := by group
      exact h1.trans h2.symm
    have hdom1 : ∀ k : Fin P₁.length,
        let pr := crossingPair (n := m' + 1) P₁ k
        (D pr.1 = true → D pr.2 = false → τ_clean pr.1 pr.2 = .pos) ∧
        (D pr.1 = false → D pr.2 = true → τ_clean pr.1 pr.2 = .neg) := by
      intro k
      have hcp_eq : crossingPair (n := m' + 1) P₁ k =
          crossingPair (n := m' + 1) (P₁ ++ Q₁) ⟨k.1, by simp; omega⟩ :=
        (crossingPair_append_left_gt (n := m' + 1) P₁ Q₁ k.1 k.2).symm
      set pr := crossingPair (n := m' + 1) P₁ k
      have hlt : pr.1 < pr.2 := crossingPair_lt (n := m' + 1) P₁ k
      have hfc1 : (firstCrossing hW₁ pr.1 pr.2 hlt).1 = k.1 :=
        congrArg Fin.val ((firstCrossing_eq_iff hW₁ pr.1 pr.2 hlt ⟨k.1, by simp; omega⟩).mpr
          hcp_eq.symm)
      have hk1 : (firstCrossing hW₁ pr.1 pr.2 hlt).1 < P₁.length := hfc1 ▸ k.2
      dsimp only [τ_clean]
      refine ⟨fun hda hdb ↦ ?_, fun hda hdb ↦ ?_⟩
      · cases hs : τ_sub pr.1 pr.2
        · have hnb : ¬ isBadCross hW₁ hW₂ D τ_sub pr.1 pr.2 := by
            rw [isBadCross_iff hW₁ hW₂ D τ_sub hlt]; simp [hda, hs]
          rw [cleanTau_of_neg hW₁ hW₂ D τ_sub hnb, hs]
        · have hk2 := (hnot_bad_diff pr.1 pr.2 hlt (Or.inl ⟨hda, hdb, hs⟩)).mp hk1
          have hb : isBadCross hW₁ hW₂ D τ_sub pr.1 pr.2 :=
            (isBadCross_iff hW₁ hW₂ D τ_sub hlt).mpr ⟨Or.inl ⟨hda, hdb, hs⟩, hk1, hk2⟩
          rw [cleanTau_of_pos hW₁ hW₂ D τ_sub hb, hs]; rfl
      · cases hs : τ_sub pr.1 pr.2
        · have hk2 := (hnot_bad_diff pr.1 pr.2 hlt (Or.inr ⟨hda, hdb, hs⟩)).mp hk1
          have hb : isBadCross hW₁ hW₂ D τ_sub pr.1 pr.2 :=
            (isBadCross_iff hW₁ hW₂ D τ_sub hlt).mpr ⟨Or.inr ⟨hda, hdb, hs⟩, hk1, hk2⟩
          rw [cleanTau_of_pos hW₁ hW₂ D τ_sub hb, hs]; rfl
        · have hnb : ¬ isBadCross hW₁ hW₂ D τ_sub pr.1 pr.2 := by
            rw [isBadCross_iff hW₁ hW₂ D τ_sub hlt]; simp [hda, hs]
          rw [cleanTau_of_neg hW₁ hW₂ D τ_sub hnb, hs]
    have hdom2 : ∀ k : Fin P₂.length,
        let pr := crossingPair (n := m' + 1) P₂ k
        (D pr.1 = true → D pr.2 = false → τ_clean pr.1 pr.2 = .pos) ∧
        (D pr.1 = false → D pr.2 = true → τ_clean pr.1 pr.2 = .neg) := by
      intro k
      have hcp_eq : crossingPair (n := m' + 1) P₂ k =
          crossingPair (n := m' + 1) (P₂ ++ Q₂) ⟨k.1, by simp; omega⟩ :=
        (crossingPair_append_left_gt (n := m' + 1) P₂ Q₂ k.1 k.2).symm
      set pr := crossingPair (n := m' + 1) P₂ k
      have hlt : pr.1 < pr.2 := crossingPair_lt (n := m' + 1) P₂ k
      have hfc2 : (firstCrossing hW₂ pr.1 pr.2 hlt).1 = k.1 :=
        congrArg Fin.val ((firstCrossing_eq_iff hW₂ pr.1 pr.2 hlt ⟨k.1, by simp; omega⟩).mpr
          hcp_eq.symm)
      have hk2 : (firstCrossing hW₂ pr.1 pr.2 hlt).1 < P₂.length := hfc2 ▸ k.2
      dsimp only [τ_clean]
      refine ⟨fun hda hdb ↦ ?_, fun hda hdb ↦ ?_⟩
      · cases hs : τ_sub pr.1 pr.2
        · have hnb : ¬ isBadCross hW₁ hW₂ D τ_sub pr.1 pr.2 := by
            rw [isBadCross_iff hW₁ hW₂ D τ_sub hlt]; simp [hda, hs]
          rw [cleanTau_of_neg hW₁ hW₂ D τ_sub hnb, hs]
        · have hk1 := (hnot_bad_diff pr.1 pr.2 hlt (Or.inl ⟨hda, hdb, hs⟩)).mpr hk2
          have hb : isBadCross hW₁ hW₂ D τ_sub pr.1 pr.2 :=
            (isBadCross_iff hW₁ hW₂ D τ_sub hlt).mpr ⟨Or.inl ⟨hda, hdb, hs⟩, hk1, hk2⟩
          rw [cleanTau_of_pos hW₁ hW₂ D τ_sub hb, hs]; rfl
      · cases hs : τ_sub pr.1 pr.2
        · have hk1 := (hnot_bad_diff pr.1 pr.2 hlt (Or.inr ⟨hda, hdb, hs⟩)).mpr hk2
          have hb : isBadCross hW₁ hW₂ D τ_sub pr.1 pr.2 :=
            (isBadCross_iff hW₁ hW₂ D τ_sub hlt).mpr ⟨Or.inr ⟨hda, hdb, hs⟩, hk1, hk2⟩
          rw [cleanTau_of_pos hW₁ hW₂ D τ_sub hb, hs]; rfl
        · have hnb : ¬ isBadCross hW₁ hW₂ D τ_sub pr.1 pr.2 := by
            rw [isBadCross_iff hW₁ hW₂ D τ_sub hlt]; simp [hda, hs]
          rw [cleanTau_of_neg hW₁ hW₂ D τ_sub hnb, hs]
    have hu1_clean := artinRep_pairSignedWord_prefix_uOrd hW₁ D τ_clean hdom1
    have hu2_clean := artinRep_pairSignedWord_prefix_uOrd hW₂ D τ_clean hdom2
    have hWS_eq : artinRep (m' + 1) (pairSignedWord (n := m' + 1) P₁ τ_sub)
        (uOrd D (wordPerm (n := m' + 1) P₁)) =
        artinRep (m' + 1) (pairSignedWord (n := m' + 1) P₂ τ_sub)
          (uOrd D (wordPerm (n := m' + 1) P₂)) := by
      apply (artinRep (m' + 1) (pairSignedWord (n := m' + 1) P₂ τ_sub)⁻¹).injective
      rw [← MulAut.mul_apply, ← map_mul, hratio_eq, map_mul, MulAut.mul_apply, hu1_clean,
        ← hu2_clean]
      simp only [map_inv, MulAut.inv_def, MulEquiv.symm_apply_apply]
    set WS := artinRep (m' + 1) (pairSignedWord (n := m' + 1) P₂ τ_sub)
      (uOrd D (wordPerm (n := m' + 1) P₂))
    have hx0_1 := artinRep_sweepForm_of_zero P₁ Q₁ τ
    have hx0_2 := artinRep_sweepForm_of_zero P₂ Q₂ τ
    dsimp only at hx0_1 hx0_2
    rw [hWS_eq] at hx0_1
    have hb1_0 : artinRep (m' + 2) b₁ (FreeGroup.of 0) =
        FreeGroup.map Fin.castSucc WS * FreeGroup.of (Fin.last (m' + 1)) *
          (FreeGroup.map Fin.castSucc WS)⁻¹ := hx0_1
    have hb2_0 : artinRep (m' + 2) b₂ (FreeGroup.of 0) =
        FreeGroup.map Fin.castSucc WS * FreeGroup.of (Fin.last (m' + 1)) *
          (FreeGroup.map Fin.castSucc WS)⁻¹ := hx0_2
    have hfix_conj : artinRep (m' + 2) (pureLastHom (m' + 1) comb.left)
        (FreeGroup.map Fin.castSucc WS * FreeGroup.of (Fin.last (m' + 1)) *
          (FreeGroup.map Fin.castSucc WS)⁻¹) =
        FreeGroup.map Fin.castSucc WS * FreeGroup.of (Fin.last (m' + 1)) *
          (FreeGroup.map Fin.castSucc WS)⁻¹ := by
      rw [← hg_pureLast]
      change artinRep (m' + 2) (b₁ * b₂⁻¹) _ = _
      calc artinRep (m' + 2) (b₁ * b₂⁻¹)
            (FreeGroup.map Fin.castSucc WS * FreeGroup.of (Fin.last (m' + 1)) *
              (FreeGroup.map Fin.castSucc WS)⁻¹)
          = artinRep (m' + 2) (b₁ * b₂⁻¹) (artinRep (m' + 2) b₂ (FreeGroup.of 0)) := by
            rw [hb2_0]
        _ = artinRep (m' + 2) b₁ (FreeGroup.of 0) := by
            simp only [map_mul, map_inv, MulAut.mul_apply, MulAut.inv_def,
              MulEquiv.symm_apply_apply]
        _ = _ := hb1_0
    have hleft_one : comb.left = 1 := pureLastHom_eq_one_of_fixes_conj_last comb.left WS hfix_conj
    rw [hleft_one, map_one] at hg_pureLast
    exact mul_inv_eq_one.mp hg_pureLast

end InductiveProof

section GeneralLemma2AndTheorem3

/-- **Repaired General-`n` Lemma 2 (`lm:path`, Section 4.4)**: for **every** `n : ℕ`, sorting
networks `S, T ∈ sort(n)`, and signature `σ` on `S ++ T`, if `g = sortingLoopBraid S hS T hT σ` is
pairwise unlinked (`IsUnlinked g`) and all third-order Milnor invariants vanish, then the first-half
signed braid `signedBraidWord S (loopFirstSig σ)` equals the conjugate second-half signed braid
`signedBraidWord (conjugateNetwork T) (loopConjSecondSig σ)`. -/
theorem signedBraidWord_eq_conjugateSignedWord_of_isUnlinked_of_milnorThree_eq_zero {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (T : List (Fin (n - 1))) (hT : IsSortingNetwork n T)
    (σ : Fin (S ++ T).length → Sign)
    (hunl : IsUnlinked (sortingLoopBraid S hS T hT σ))
    (hmil : ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k),
      milnorThree (sortingLoopBraid S hS T hT σ) i j k hij hjk = 0) :
    signedBraidWord S (loopFirstSig σ) =
      signedBraidWord (conjugateNetwork T) (loopConjSecondSig σ) := by
  classical
  let hU := isSortingNetwork_conjugateNetwork hT
  let τ : Fin n → Fin n → Sign := fun p q ↦
    if hpq : p < q then loopFirstSig σ (firstCrossing hS p q hpq) else .pos
  have hS_pair : signedBraidWord S (loopFirstSig σ) = pairSignedWord S τ := by
    rw [pairSignedWord_def]
    congr 1; ext k
    have hlt := crossingPair_lt S k
    have hfc : firstCrossing hS (crossingPair S k).1 (crossingPair S k).2 hlt = k :=
      (firstCrossing_eq_iff hS _ _ hlt k).mpr rfl
    simp [netSig_apply, τ, hlt, hfc]
  have hU_pair : signedBraidWord (conjugateNetwork T) (loopConjSecondSig σ) =
      pairSignedWord (conjugateNetwork T) τ := by
    rw [pairSignedWord_def]
    congr 1; ext k
    have hlt := crossingPair_lt (conjugateNetwork T) k
    set p := (crossingPair (conjugateNetwork T) k).1
    set q := (crossingPair (conjugateNetwork T) k).2
    have hfcU : firstCrossing hU p q hlt = k := (firstCrossing_eq_iff hU p q hlt k).mpr rfl
    have heq := loopConjSecondSig_firstCrossing_eq_of_isUnlinked hunl p q hlt
    rw [hfcU] at heq
    simp [netSig_apply, τ, p, q, hlt, heq]
  have hno_alt : ∀ t ∈ diffTriples hS hU, ¬ IsAltTriple τ t.1.1 t.1.2.1 t.1.2.2 := by
    intro ⟨⟨i, j, k⟩, hij, hjk⟩ ht halt
    have hm := milnorThree_sortingLoopBraid_of_isUnlinked S hS T hT σ hunl i j k hij hjk
    rw [hmil i j k hij hjk] at hm
    dsimp only at hm
    have hik := hij.trans hjk
    have hs1 : τ i j = loopFirstSig σ (firstCrossing hS i j hij) := by simp [τ, hij]
    have hs2 : τ i k = loopFirstSig σ (firstCrossing hS i k hik) := by simp [τ, hik]
    have hs3 : τ j k = loopFirstSig σ (firstCrossing hS j k hjk) := by simp [τ, hjk]
    rw [IsAltTriple_iff, hs1, hs2, hs3] at halt
    simp only [ht, halt, ↓reduceIte] at hm
    split_ifs at hm; omega
  rw [hS_pair, hU_pair]
  exact pairSignedWord_eq_of_not_alt_diff n hS hU τ hno_alt

/-- Loop-isotopy form of **Repaired General-`n` Lemma 2 (`lm:path`, Section 4.4)**: under
`IsUnlinked g` and vanishing `milnorThree`, the sorting loop braid `ST` is isotopic to the
conjugate loop braid `T^* T` (with opposite signs). -/
theorem sortingLoopBraid_eq_conjugateLoop_of_isUnlinked_of_milnorThree_eq_zero {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (T : List (Fin (n - 1))) (hT : IsSortingNetwork n T)
    (σ : Fin (S ++ T).length → Sign)
    (hunl : IsUnlinked (sortingLoopBraid S hS T hT σ))
    (hmil : ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k),
      milnorThree (sortingLoopBraid S hS T hT σ) i j k hij hjk = 0) :
    sortingLoopBraid S hS T hT σ =
      sortingLoopBraid (conjugateNetwork T) (isSortingNetwork_conjugateNetwork hT) T hT
        (fun idx ↦
          if h : idx.1 < (conjugateNetwork T).length then loopConjSecondSig σ ⟨idx.1, h⟩
          else σ ⟨S.length + (idx.1 - (conjugateNetwork T).length), by
            have hk := idx.2; simp only [List.length_append, conjugateNetwork_length] at hk ⊢
            omega⟩) := by
  ext
  have heq := signedBraidWord_eq_conjugateSignedWord_of_isUnlinked_of_milnorThree_eq_zero
    S hS T hT σ hunl hmil
  change signedBraidWord (S ++ T) σ = signedBraidWord (conjugateNetwork T ++ T) _
  rw [signedBraidWord_append, signedBraidWord_append]
  congr 1
  · have hf : (fun k : Fin S.length ↦ σ ⟨k.1, by simp; omega⟩) = loopFirstSig σ := rfl
    rw [hf, heq]
    congr 1; ext k
    simp only [k.2, ↓reduceDIte, Fin.eta]
  · congr 1; ext k
    have hnot : ¬ ((conjugateNetwork T).length + k.1 < (conjugateNetwork T).length) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1; ext; simp

/-- **Repaired General-`n` Headline Theorem 3 (`thm:main`, Section 4.4)**: for **every** `n : ℕ`,
sorting networks `S, T ∈ sort(n)`, and signature `σ` on `S ++ T`, if the pure sorting braid
`g = sortingLoopBraid S hS T hT σ` is pairwise unlinked (`IsUnlinked g`) and has all third-order
Milnor invariants equal to zero, then `g = 1`. -/
theorem unlinked_sortingLoopBraid_eq_one_of_milnorThree_eq_zero {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (T : List (Fin (n - 1))) (hT : IsSortingNetwork n T)
    (σ : Fin (S ++ T).length → Sign)
    (hunl : IsUnlinked (sortingLoopBraid S hS T hT σ))
    (hmil : ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k),
      milnorThree (sortingLoopBraid S hS T hT σ) i j k hij hjk = 0) :
    sortingLoopBraid S hS T hT σ = 1 := by
  ext
  rw [coe_sortingLoopBraid_eq_mul_inv S hS T hT σ, Subgroup.coe_one,
    signedBraidWord_eq_conjugateSignedWord_of_isUnlinked_of_milnorThree_eq_zero S hS T hT σ
      hunl hmil,
    mul_inv_cancel]

/-- Bidirectional characterization of **Headline Theorem 3 (`thm:main`, Section 4.4)** for all
`n : ℕ`: a pairwise-unlinked sorting loop braid is trivial if and only if all of its `milnorThree`
invariants vanish. -/
theorem unlinked_sortingLoopBraid_eq_one_iff_milnorThree_eq_zero {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (T : List (Fin (n - 1))) (hT : IsSortingNetwork n T)
    (σ : Fin (S ++ T).length → Sign)
    (hunl : IsUnlinked (sortingLoopBraid S hS T hT σ)) :
    sortingLoopBraid S hS T hT σ = 1 ↔
      ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k),
        milnorThree (sortingLoopBraid S hS T hT σ) i j k hij hjk = 0 := by
  refine ⟨fun h1 i j k hij hjk ↦ ?_,
    unlinked_sortingLoopBraid_eq_one_of_milnorThree_eq_zero S hS T hT σ hunl⟩
  rw [h1, milnorThree_one]

/-- Weight-form characterization of **Headline Theorem 3 (`thm:main`, Section 4.4)** for all
`n : ℕ`: a pairwise-unlinked sorting loop braid is trivial if and only if its L1 third-order
Milnor weight `milnorThreeWeight` vanishes. -/
theorem unlinked_sortingLoopBraid_eq_one_iff_milnorThreeWeight_eq_zero {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (T : List (Fin (n - 1))) (hT : IsSortingNetwork n T)
    (σ : Fin (S ++ T).length → Sign)
    (hunl : IsUnlinked (sortingLoopBraid S hS T hT σ)) :
    sortingLoopBraid S hS T hT σ = 1 ↔
      milnorThreeWeight (sortingLoopBraid S hS T hT σ) = 0 := by
  rw [unlinked_sortingLoopBraid_eq_one_iff_milnorThree_eq_zero S hS T hT σ hunl]
  constructor
  · intro hall
    rw [milnorThreeWeight_def]
    apply Finset.sum_eq_zero
    intro t _
    split_ifs with h
    · simp [hall t.1 t.2.1 t.2.2 h.1 h.2]
    · rfl
  · intro hw0 i j k hij hjk
    rw [milnorThreeWeight_def] at hw0
    have hsum := Finset.sum_eq_zero_iff.mp hw0
    have hmem : (i, j, k) ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
        (fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2) := by simp [hij, hjk]
    have habs : (milnorThree (sortingLoopBraid S hS T hT σ) i j k hij hjk).natAbs = 0 := by
      simpa [hij, hjk] using hsum (i, j, k) hmem
    exact Int.natAbs_eq_zero.mp habs

end GeneralLemma2AndTheorem3

end Papers.arxiv_2104_12715
