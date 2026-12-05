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

public import Papers.arxiv_2104_12715.SmallCases

/-!
# Third-Order Milnor Invariants and Triviality of Sorting Braids (`arXiv:2104.12715`, Sec. 4.3–4.4)

This module formalizes Sections 4.3 and 4.4 of Arnold and Kondor
(*Topological invariants of sorting networks*, `arXiv:2104.12715`):

1. **Braid-move distance and `thm:Bruhat2Mu` (Section 4.3)**:
   - `braidMoveDistance_self`: `⟨S, S⟩ = 0` for every sorting network `S`.
   - `braidMoveDistance_net121_net212`: `⟨121, 212⟩ = 1` in `sort(3)`.
   - `bruhat2Mu_counterexample_n3`: on `n = 3` with `S = T = 121`, `2^{⟨S, T⟩} = 2^0 = 1`, whereas
     `0` of the `8` unlinked signatures yield `|μ_3| ≠ 0` (see `README.md#formalization-notes`).
   - `card_unlinked_nonzero_milnorThree_three`: the exact count of unlinked signatures on a
     3-strand sorting loop `S ++ T` with `μ_3(1, 2, 3) ≠ 0` is `if S = T then 0 else 2`
     (i.e., `2^{⟨S, T^*⟩} - 1` when `⟨S, T^*⟩ = 0` and `2^{⟨S, T^*⟩}` when `⟨S, T^*⟩ = 1`).
2. **Higher Milnor invariants and triviality (`lm:path` and `thm:main`, Section 4.4)**:
   - `sortingLoopBraid_net121_net121_allPos`: for `n = 3`, `S = T = 121`, and the all-positive
     signature `σ = (+)`, the pure sorting braid `g = σ_0 σ_1 σ_0^2 σ_1 σ_0` satisfies
     `μ_3(1, 2, 3) = 0`, yet `lk(1, 2) = 1 ≠ 0` and `g ≠ 1`, providing an explicit
     counterexample to Lemma 2 (`lm:path`) and Theorem 3 (`thm:main`) when pairwise unlinkedness
     `IsUnlinked g` is omitted (see `README.md#formalization-notes`).
   - `unlinked_three_sortingLoopBraid_eq_one_of_milnorThree_eq_zero`: sharp repaired Theorem 3
     on `n = 3`: every unlinked 3-strand sorting loop braid with `μ_3(1, 2, 3) = 0` is the
     trivial braid `1`.
-/

@[expose] public section

namespace Papers.arxiv_2104_12715

open TauCeti TauCeti.BraidGroup

section Section4_3

/-- **Definition 4**: `⟨S, S⟩ = 0` for every sorting network `S`. -/
theorem braidMoveDistance_self {n : ℕ} {S : List (Fin (n - 1))} (hS : IsSortingNetwork n S) :
    braidMoveDistance hS hS = 0 := by
  rw [braidMoveDistance_def, Nat.sInf_eq_zero]
  left
  exact ⟨SimpleGraph.Walk.nil, rfl⟩

private lemma isBraidMoveAt_net121_net212 :
    CoxeterSystem.IsBraidMoveAt (CoxeterMatrix.A 2) (0 : Fin 2) (1 : Fin 2) net121 net212 := by
  rw [CoxeterSystem.isBraidMoveAt_iff]
  have hM01 : CoxeterMatrix.A 2 (0 : Fin 2) (1 : Fin 2) = 3 := by
    simp [CoxeterMatrix.A]
  have hM10 : CoxeterMatrix.A 2 (1 : Fin 2) (0 : Fin 2) = 3 := by
    simp [CoxeterMatrix.A]
  refine ⟨[], [], by decide, by simp [hM01], ?_, ?_⟩
  · simp [net121_def, CoxeterSystem.leftBraidWord_def, hM01,
      CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_zero]
  · simp [net212_def, CoxeterSystem.leftBraidWord_def, hM10,
      CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_zero]

private lemma braidMoveCount_ge_one_of_ne
    {u v : (permCoxeterSystem 3).ReducedWord (Fin.revPerm : Equiv.Perm (Fin 3))}
    (p : ((permCoxeterSystem 3).reducedWordGraph (Fin.revPerm : Equiv.Perm (Fin 3))).Walk u v)
    (hne : u ≠ v) : 1 ≤ braidMoveCount p := by
  match p with
  | .nil => exact absurd rfl hne
  | .cons (v := w) hadj q =>
    rw [CoxeterSystem.reducedWordGraph_adj_iff] at hadj
    rcases hadj with ⟨m, hm⟩
    rw [CoxeterSystem.isBraidMoveOfLen_iff_exists_isBraidMoveAt] at hm
    rcases hm with ⟨i, j, _, hmove⟩
    have hne_ij : i ≠ j := by
      rw [CoxeterSystem.isBraidMoveAt_iff] at hmove
      rcases hmove with ⟨_, _, hne_ij, _⟩
      exact hne_ij
    have hm3 : CoxeterMatrix.A 2 i j = 3 := by
      fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.A]
    have hlen : CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (3 - 1)) 3 u.1 w.1 := by
      rw [CoxeterSystem.isBraidMoveOfLen_iff_exists_isBraidMoveAt]
      exact ⟨i, j, hm3, hmove⟩
    simp only [braidMoveCount_cons, hlen, ↓reduceIte]
    omega

/-- **Definition 4 (`n = 3`)**: the minimal braid-move distance `⟨121, 212⟩` between `S₁ = 121`
and `S₂ = 212` equals `1`. -/
theorem braidMoveDistance_net121_net212 :
    braidMoveDistance isSortingNetwork_net121 isSortingNetwork_net212 = 1 := by
  rw [braidMoveDistance_def]
  have hlen12 : CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (3 - 1)) 3
      isSortingNetwork_net121.toReducedWord.1 isSortingNetwork_net212.toReducedWord.1 := by
    rw [CoxeterSystem.isBraidMoveOfLen_iff_exists_isBraidMoveAt]
    exact ⟨0, 1, by simp [CoxeterMatrix.A], isBraidMoveAt_net121_net212⟩
  have hadj12 : ((permCoxeterSystem 3).reducedWordGraph (Fin.revPerm : Equiv.Perm (Fin 3))).Adj
      isSortingNetwork_net121.toReducedWord isSortingNetwork_net212.toReducedWord := by
    rw [CoxeterSystem.reducedWordGraph_adj_iff]
    exact ⟨3, hlen12⟩
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨SimpleGraph.Walk.cons hadj12 SimpleGraph.Walk.nil, ?_⟩
    simp only [braidMoveCount_cons, braidMoveCount_nil, hlen12, ↓reduceIte]
  · refine le_csInf ?_ ?_
    · refine ⟨1, SimpleGraph.Walk.cons hadj12 SimpleGraph.Walk.nil, ?_⟩
      simp only [braidMoveCount_cons, braidMoveCount_nil, hlen12, ↓reduceIte]
    · rintro k ⟨p, rfl⟩
      have hne_uv : isSortingNetwork_net121.toReducedWord ≠
          isSortingNetwork_net212.toReducedWord := by
        intro h
        have hv := congrArg Subtype.val h
        simp [IsSortingNetwork.toReducedWord_def, net121_def, net212_def] at hv
      exact braidMoveCount_ge_one_of_ne p hne_uv

private lemma fc_net121_01 : (firstCrossing isSortingNetwork_net121 0 1 (by decide)).1 = 0 := by
  simp [firstCrossing_net121_01]
private lemma fc_net121_02 : (firstCrossing isSortingNetwork_net121 0 2 (by decide)).1 = 1 := by
  simp [firstCrossing_net121_02]
private lemma fc_net121_12 : (firstCrossing isSortingNetwork_net121 1 2 (by decide)).1 = 2 := by
  simp [firstCrossing_net121_12]
private lemma fc_net121_rev01 :
    (firstCrossing isSortingNetwork_net121 (Fin.rev (1 : Fin 3)) (Fin.rev (0 : Fin 3))
      (Fin.rev_lt_rev.mpr (by decide))).1 = 2 := by
  have hr1 : Fin.rev (1 : Fin 3) = 1 := rfl
  have hr0 : Fin.rev (0 : Fin 3) = 2 := rfl
  simp [hr1, hr0, firstCrossing_net121_12]
private lemma fc_net121_rev02 :
    (firstCrossing isSortingNetwork_net121 (Fin.rev (2 : Fin 3)) (Fin.rev (0 : Fin 3))
      (Fin.rev_lt_rev.mpr (by decide))).1 = 1 := by
  have hr2 : Fin.rev (2 : Fin 3) = 0 := rfl
  have hr0 : Fin.rev (0 : Fin 3) = 2 := rfl
  simp [hr2, hr0, firstCrossing_net121_02]
private lemma fc_net121_rev12 :
    (firstCrossing isSortingNetwork_net121 (Fin.rev (2 : Fin 3)) (Fin.rev (1 : Fin 3))
      (Fin.rev_lt_rev.mpr (by decide))).1 = 0 := by
  have hr2 : Fin.rev (2 : Fin 3) = 0 := rfl
  have hr1 : Fin.rev (1 : Fin 3) = 1 := rfl
  simp [hr2, hr1, firstCrossing_net121_01]

private lemma fc_net212_01 : (firstCrossing isSortingNetwork_net212 0 1 (by decide)).1 = 2 := by
  simp [firstCrossing_net212_01]
private lemma fc_net212_02 : (firstCrossing isSortingNetwork_net212 0 2 (by decide)).1 = 1 := by
  simp [firstCrossing_net212_02]
private lemma fc_net212_12 : (firstCrossing isSortingNetwork_net212 1 2 (by decide)).1 = 0 := by
  simp [firstCrossing_net212_12]
private lemma fc_net212_rev01 :
    (firstCrossing isSortingNetwork_net212 (Fin.rev (1 : Fin 3)) (Fin.rev (0 : Fin 3))
      (Fin.rev_lt_rev.mpr (by decide))).1 = 0 := by
  have hr1 : Fin.rev (1 : Fin 3) = 1 := rfl
  have hr0 : Fin.rev (0 : Fin 3) = 2 := rfl
  simp [hr1, hr0, firstCrossing_net212_12]
private lemma fc_net212_rev02 :
    (firstCrossing isSortingNetwork_net212 (Fin.rev (2 : Fin 3)) (Fin.rev (0 : Fin 3))
      (Fin.rev_lt_rev.mpr (by decide))).1 = 1 := by
  have hr2 : Fin.rev (2 : Fin 3) = 0 := rfl
  have hr0 : Fin.rev (0 : Fin 3) = 2 := rfl
  simp [hr2, hr0, firstCrossing_net212_02]
private lemma fc_net212_rev12 :
    (firstCrossing isSortingNetwork_net212 (Fin.rev (2 : Fin 3)) (Fin.rev (1 : Fin 3))
      (Fin.rev_lt_rev.mpr (by decide))).1 = 2 := by
  have hr2 : Fin.rev (2 : Fin 3) = 0 := rfl
  have hr1 : Fin.rev (1 : Fin 3) = 1 := rfl
  simp [hr2, hr1, firstCrossing_net212_01]

private lemma loop121212_unlinked_sig_eq
    {σ : Fin (net121 ++ net212).length → Sign}
    (hunl : IsUnlinked (sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
      net212 isSortingNetwork_net212 σ)) :
    σ = ![σ ⟨0, by decide⟩, σ ⟨1, by decide⟩, σ ⟨2, by decide⟩,
      -(σ ⟨0, by decide⟩), -(σ ⟨1, by decide⟩), -(σ ⟨2, by decide⟩)] := by
  have h01 := (linkingNumber_sortingLoopBraid_eq_zero_iff (n := 3)
    net121 isSortingNetwork_net121 net212 isSortingNetwork_net212 σ 0 1 (by decide)).mp
    (hunl 0 1 (by decide))
  have h02 := (linkingNumber_sortingLoopBraid_eq_zero_iff (n := 3)
    net121 isSortingNetwork_net121 net212 isSortingNetwork_net212 σ 0 2 (by decide)).mp
    (hunl 0 2 (by decide))
  have h12 := (linkingNumber_sortingLoopBraid_eq_zero_iff (n := 3)
    net121 isSortingNetwork_net121 net212 isSortingNetwork_net212 σ 1 2 (by decide)).mp
    (hunl 1 2 (by decide))
  simp only [fc_net121_01, fc_net121_02, fc_net121_12, fc_net212_rev01, fc_net212_rev02,
    fc_net212_rev12] at h01 h02 h12
  simp only [net121_def, net212_def, List.length_cons, List.length_nil,
    Nat.reduceAdd] at h01 h02 h12
  ext i
  fin_cases i <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd] <;>
    first | rfl | exact h01 | exact h02 | exact h12

private lemma loop212121_unlinked_sig_eq
    {σ : Fin (net212 ++ net121).length → Sign}
    (hunl : IsUnlinked (sortingLoopBraid (n := 3) net212 isSortingNetwork_net212
      net121 isSortingNetwork_net121 σ)) :
    σ = ![σ ⟨0, by decide⟩, σ ⟨1, by decide⟩, σ ⟨2, by decide⟩,
      -(σ ⟨0, by decide⟩), -(σ ⟨1, by decide⟩), -(σ ⟨2, by decide⟩)] := by
  have h01 := (linkingNumber_sortingLoopBraid_eq_zero_iff (n := 3)
    net212 isSortingNetwork_net212 net121 isSortingNetwork_net121 σ 0 1 (by decide)).mp
    (hunl 0 1 (by decide))
  have h02 := (linkingNumber_sortingLoopBraid_eq_zero_iff (n := 3)
    net212 isSortingNetwork_net212 net121 isSortingNetwork_net121 σ 0 2 (by decide)).mp
    (hunl 0 2 (by decide))
  have h12 := (linkingNumber_sortingLoopBraid_eq_zero_iff (n := 3)
    net212 isSortingNetwork_net212 net121 isSortingNetwork_net121 σ 1 2 (by decide)).mp
    (hunl 1 2 (by decide))
  simp only [fc_net212_01, fc_net212_02, fc_net212_12, fc_net121_rev01, fc_net121_rev02,
    fc_net121_rev12] at h01 h02 h12
  simp only [net121_def, net212_def, List.length_cons, List.length_nil,
    Nat.reduceAdd] at h01 h02 h12
  ext i
  fin_cases i <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd] <;>
    first | rfl | exact h01 | exact h02 | exact h12

private lemma loop121121_unlinked_imp_eq_one
    (σ : Fin (net121 ++ net121).length → Sign)
    (hunl : IsUnlinked (sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
      net121 isSortingNetwork_net121 σ)) :
    sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
      net121 isSortingNetwork_net121 σ = 1 := by
  have h01 := (linkingNumber_sortingLoopBraid_eq_zero_iff (n := 3)
    net121 isSortingNetwork_net121 net121 isSortingNetwork_net121 σ 0 1 (by decide)).mp
    (hunl 0 1 (by decide))
  have h02 := (linkingNumber_sortingLoopBraid_eq_zero_iff (n := 3)
    net121 isSortingNetwork_net121 net121 isSortingNetwork_net121 σ 0 2 (by decide)).mp
    (hunl 0 2 (by decide))
  have h12 := (linkingNumber_sortingLoopBraid_eq_zero_iff (n := 3)
    net121 isSortingNetwork_net121 net121 isSortingNetwork_net121 σ 1 2 (by decide)).mp
    (hunl 1 2 (by decide))
  simp only [fc_net121_01, fc_net121_02, fc_net121_12, fc_net121_rev01, fc_net121_rev02,
    fc_net121_rev12] at h01 h02 h12
  simp only [net121_def, List.length_cons, List.length_nil, Nat.reduceAdd] at h01 h02 h12
  have hσ : σ = ![σ ⟨0, by decide⟩, σ ⟨1, by decide⟩, σ ⟨2, by decide⟩,
      -(σ ⟨2, by decide⟩), -(σ ⟨1, by decide⟩), -(σ ⟨0, by decide⟩)] := by
    ext i
    fin_cases i <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd] <;>
      first | rfl | exact h01 | exact h02 | exact h12
  ext
  rw [hσ]
  exact loop121121_unlinked_eq_one (σ ⟨0, by decide⟩) (σ ⟨1, by decide⟩) (σ ⟨2, by decide⟩)

/-- **Counterexample to Theorem 2 (`thm:Bruhat2Mu`, Section 4.3)**: for `n = 3` and
`S = T = 121`, `2^{⟨S, T⟩} = 2^0 = 1`, yet `0` of the `8` unlinked signatures on `S ++ T` have
`μ_3(1, 2, 3) ≠ 0` (all `8` yield the trivial braid `1`). -/
theorem bruhat2Mu_counterexample_n3 :
    2 ^ braidMoveDistance isSortingNetwork_net121 isSortingNetwork_net121 = 1 ∧
      ∀ (σ : Fin (net121 ++ net121).length → Sign),
        IsUnlinked (sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
          net121 isSortingNetwork_net121 σ) →
        milnorThree (sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
          net121 isSortingNetwork_net121 σ)
          0 1 2 (by decide) (by decide) = 0 := by
  refine ⟨by rw [braidMoveDistance_self]; rfl, ?_⟩
  intro σ hunl
  rw [loop121121_unlinked_imp_eq_one σ hunl, milnorThree_one]

private lemma loop212212_unlinked_eq_one (s₁ s₂ s₃ : Sign) :
    (sortingLoopBraid (n := 3) net212 isSortingNetwork_net212 net212 isSortingNetwork_net212
      ![s₁, s₂, s₃, -s₃, -s₂, -s₁] : BraidGroup 3) = 1 := by
  change signedBraidWord (n := 3) (net212 ++ net212) ![s₁, s₂, s₃, -s₃, -s₂, -s₁] = 1
  cases s₁ <;> cases s₂ <;> cases s₃ <;>
    simp only [net212_def, signedBraidWord_def, List.append_eq,
      List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.finRange_succ,
      List.finRange_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.getElem_fin, Fin.val_zero, Fin.val_one,
      Fin.val_two, Fin.val_succ, List.getElem_cons_succ, List.getElem_cons_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
      Sign.neg_pos, Sign.neg_neg, Sign.toInt_pos, Sign.toInt_neg, zpow_one, zpow_neg_one,
      mul_inv_cancel, mul_inv_cancel_left, inv_mul_cancel, inv_mul_cancel_left]

private lemma loop212212_unlinked_imp_eq_one
    (σ : Fin (net212 ++ net212).length → Sign)
    (hunl : IsUnlinked (sortingLoopBraid (n := 3) net212 isSortingNetwork_net212
      net212 isSortingNetwork_net212 σ)) :
    sortingLoopBraid (n := 3) net212 isSortingNetwork_net212
      net212 isSortingNetwork_net212 σ = 1 := by
  have h01 := (linkingNumber_sortingLoopBraid_eq_zero_iff (n := 3)
    net212 isSortingNetwork_net212 net212 isSortingNetwork_net212 σ 0 1 (by decide)).mp
    (hunl 0 1 (by decide))
  have h02 := (linkingNumber_sortingLoopBraid_eq_zero_iff (n := 3)
    net212 isSortingNetwork_net212 net212 isSortingNetwork_net212 σ 0 2 (by decide)).mp
    (hunl 0 2 (by decide))
  have h12 := (linkingNumber_sortingLoopBraid_eq_zero_iff (n := 3)
    net212 isSortingNetwork_net212 net212 isSortingNetwork_net212 σ 1 2 (by decide)).mp
    (hunl 1 2 (by decide))
  simp only [fc_net212_01, fc_net212_02, fc_net212_12, fc_net212_rev01, fc_net212_rev02,
    fc_net212_rev12] at h01 h02 h12
  simp only [net212_def, List.length_cons, List.length_nil, Nat.reduceAdd] at h01 h02 h12
  have hσ : σ = ![σ ⟨0, by decide⟩, σ ⟨1, by decide⟩, σ ⟨2, by decide⟩,
      -(σ ⟨2, by decide⟩), -(σ ⟨1, by decide⟩), -(σ ⟨0, by decide⟩)] := by
    ext i
    fin_cases i <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd] <;>
      first | rfl | exact h01 | exact h02 | exact h12
  ext
  rw [hσ]
  exact loop212212_unlinked_eq_one (σ ⟨0, by decide⟩) (σ ⟨1, by decide⟩) (σ ⟨2, by decide⟩)

private lemma linkingNumber_eq_zero_of_fin_eq {n : ℕ} {S T : List (Fin (n - 1))}
    (hS : IsSortingNetwork n S) (hT : IsSortingNetwork n T)
    (σ : Fin (S ++ T).length → Sign) (p q : Fin n) (hpq : p < q)
    (i₁ i₂ : Fin (S ++ T).length)
    (hi₁ : i₁.1 = S.length + (firstCrossing hT (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hpq)).1)
    (hi₂ : i₂.1 = (firstCrossing hS p q hpq).1)
    (hval : σ i₁ = -σ i₂) :
    linkingNumber (sortingLoopBraid (n := n) S hS T hT σ) p q hpq = 0 := by
  rw [linkingNumber_sortingLoopBraid_eq_zero_iff]
  have e₁ : (⟨S.length + (firstCrossing hT (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hpq)).1,
      by simp⟩ : Fin (S ++ T).length) = i₁ := Fin.ext hi₁.symm
  have e₂ : (⟨(firstCrossing hS p q hpq).1, by
      exact Nat.lt_of_lt_of_le (firstCrossing hS p q hpq).2 (by simp)⟩ : Fin (S ++ T).length) =
      i₂ := Fin.ext hi₂.symm
  rw [e₁, e₂]
  exact hval

private lemma loop121212_unlinked_iff_and_milnorThree
    (σ : Fin (net121 ++ net212).length → Sign) :
    (IsUnlinked (sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
      net212 isSortingNetwork_net212 σ) ∧
      milnorThree (sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
        net212 isSortingNetwork_net212 σ) 0 1 2 (by decide) (by decide) ≠ 0) ↔
    (σ = ![.pos, .neg, .pos, .neg, .pos, .neg] ∨
      σ = ![.neg, .pos, .neg, .pos, .neg, .pos]) := by
  have heval (τ0 τ1 τ2 : Sign) :
      (sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
        net212 isSortingNetwork_net212 ![τ0, τ1, τ2, -τ0, -τ1, -τ2] : BraidGroup 3) =
        asbWord (n := 3) net121 ![τ0, τ1, τ2] := by
    change signedBraidWord (n := 3) (net121 ++ net212) ![τ0, τ1, τ2, -τ0, -τ1, -τ2] =
      asbWord (n := 3) net121 ![τ0, τ1, τ2]
    have hr0 : Fin.rev (0 : Fin 2) = 1 := rfl
    have hr1 : Fin.rev (1 : Fin 2) = 0 := rfl
    have hfin0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have hfin1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have hfin2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    have hfin3 : List.finRange (List.map Fin.rev ([0, 1, 0] : List (Fin 2))).length =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
    cases τ0 <;> cases τ1 <;> cases τ2 <;>
      simp only [asbWord_def, net121_def, net212_def,
        signedBraidWord_def, List.cons_append, List.nil_append, List.length_cons,
        List.length_nil, hfin3, List.finRange_succ, List.finRange_zero, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, Sign.toInt_neg_sign, zpow_neg,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.getElem_fin, Fin.val_zero, Fin.val_one,
        Fin.val_two, Fin.val_succ, hfin0, hfin1, hfin2, List.getElem_cons_succ,
        List.getElem_cons_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_succ, Matrix.cons_val, Sign.neg_pos, Sign.neg_neg, Sign.toInt_pos,
        Sign.toInt_neg, zpow_one, inv_inv, hr0, hr1, mul_assoc]
  constructor
  · rintro ⟨hunl, hmil⟩
    have hσ := loop121212_unlinked_sig_eq hunl
    set τ0 : Sign := σ ⟨0, by decide⟩
    set τ1 : Sign := σ ⟨1, by decide⟩
    set τ2 : Sign := σ ⟨2, by decide⟩
    let σ' : Fin (net121 ++ net212).length → Sign := ![τ0, τ1, τ2, -τ0, -τ1, -τ2]
    have hmil' := milnorThree_asbWord_net121 ![τ0, τ1, τ2]
    dsimp only at hmil'
    have hsub_eq : sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
        net212 isSortingNetwork_net212 σ =
        ⟨asbWord (n := 3) net121 ![τ0, τ1, τ2], by
          rw [← heval τ0 τ1 τ2]
          exact (sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
            net212 isSortingNetwork_net212 σ').2⟩ :=
      Subtype.ext ((congrArg (fun s ↦ (sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
        net212 isSortingNetwork_net212 s : BraidGroup 3)) hσ).trans (heval τ0 τ1 τ2))
    rw [hsub_eq] at hmil
    split_ifs at hmil' with halt
    · rcases halt with h1 | h2
      · left
        have ht0 : τ0 = .pos := congrFun h1 0
        have ht1 : τ1 = .neg := congrFun h1 1
        have ht2 : τ2 = .pos := congrFun h1 2
        rw [hσ, ht0, ht1, ht2]; rfl
      · right
        have ht0 : τ0 = .neg := congrFun h2 0
        have ht1 : τ1 = .pos := congrFun h2 1
        have ht2 : τ2 = .neg := congrFun h2 2
        rw [hσ, ht0, ht1, ht2]; rfl
    · exact absurd hmil' hmil
  · rintro (hσ | hσ)
    · let σ₁ : Fin (net121 ++ net212).length → Sign := ![.pos, .neg, .pos, .neg, .pos, .neg]
      have hσ₁ : σ = σ₁ := hσ
      rw [hσ₁]
      refine ⟨?_, ?_⟩
      · rw [IsUnlinked_iff]
        intro p q hpq
        have h01 := linkingNumber_eq_zero_of_fin_eq isSortingNetwork_net121
          isSortingNetwork_net212 σ₁ 0 1 (by decide) ⟨3, by decide⟩ ⟨0, by decide⟩
          (by simp [firstCrossing_net212_12, net121_def]) (by simp [fc_net121_01]) rfl
        have h02 := linkingNumber_eq_zero_of_fin_eq isSortingNetwork_net121
          isSortingNetwork_net212 σ₁ 0 2 (by decide) ⟨4, by decide⟩ ⟨1, by decide⟩
          (by simp [firstCrossing_net212_02, net121_def]) (by simp [fc_net121_02]) rfl
        have h12 := linkingNumber_eq_zero_of_fin_eq isSortingNetwork_net121
          isSortingNetwork_net212 σ₁ 1 2 (by decide) ⟨5, by decide⟩ ⟨2, by decide⟩
          (by simp [firstCrossing_net212_01, net121_def]) (by simp [fc_net121_12]) rfl
        fin_cases p <;> fin_cases q <;>
          first | exact absurd hpq (by decide) | exact h01 | exact h02 | exact h12
      · have hmil' := milnorThree_asbWord_net121 ![.pos, .neg, .pos]
        dsimp only at hmil'
        simp only [true_or, ↓reduceIte] at hmil'
        have hsub_eq : sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
            net212 isSortingNetwork_net212 σ₁ =
            ⟨asbWord (n := 3) net121 ![.pos, .neg, .pos], by
              rw [← heval .pos .neg .pos]
              exact (sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
                net212 isSortingNetwork_net212 σ₁).2⟩ :=
          Subtype.ext (heval .pos .neg .pos)
        rw [hsub_eq, hmil']
        decide
    · let σ₂ : Fin (net121 ++ net212).length → Sign := ![.neg, .pos, .neg, .pos, .neg, .pos]
      have hσ₂ : σ = σ₂ := hσ
      rw [hσ₂]
      refine ⟨?_, ?_⟩
      · rw [IsUnlinked_iff]
        intro p q hpq
        have h01 := linkingNumber_eq_zero_of_fin_eq isSortingNetwork_net121
          isSortingNetwork_net212 σ₂ 0 1 (by decide) ⟨3, by decide⟩ ⟨0, by decide⟩
          (by simp [firstCrossing_net212_12, net121_def]) (by simp [fc_net121_01]) rfl
        have h02 := linkingNumber_eq_zero_of_fin_eq isSortingNetwork_net121
          isSortingNetwork_net212 σ₂ 0 2 (by decide) ⟨4, by decide⟩ ⟨1, by decide⟩
          (by simp [firstCrossing_net212_02, net121_def]) (by simp [fc_net121_02]) rfl
        have h12 := linkingNumber_eq_zero_of_fin_eq isSortingNetwork_net121
          isSortingNetwork_net212 σ₂ 1 2 (by decide) ⟨5, by decide⟩ ⟨2, by decide⟩
          (by simp [firstCrossing_net212_01, net121_def]) (by simp [fc_net121_12]) rfl
        fin_cases p <;> fin_cases q <;>
          first | exact absurd hpq (by decide) | exact h01 | exact h02 | exact h12
      · have hmil' := milnorThree_asbWord_net121 ![.neg, .pos, .neg]
        dsimp only at hmil'
        simp only [or_true, ↓reduceIte] at hmil'
        have hsub_eq : sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
            net212 isSortingNetwork_net212 σ₂ =
            ⟨asbWord (n := 3) net121 ![.neg, .pos, .neg], by
              rw [← heval .neg .pos .neg]
              exact (sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
                net212 isSortingNetwork_net212 σ₂).2⟩ :=
          Subtype.ext (heval .neg .pos .neg)
        rw [hsub_eq, hmil']
        decide

private lemma loop212121_eq_asbWord_net212 (s₁ s₂ s₃ : Sign) :
    (sortingLoopBraid (n := 3) net212 isSortingNetwork_net212 net121 isSortingNetwork_net121
      ![s₁, s₂, s₃, -s₁, -s₂, -s₃] : BraidGroup 3) =
      (sigma (n := 3) (1 : Fin 2) ^ s₁.toInt *
        (sigma (n := 3) (0 : Fin 2) ^ s₂.toInt * sigma (n := 3) (1 : Fin 2) ^ s₃.toInt)) *
      ((sigma (n := 3) (0 : Fin 2) ^ s₁.toInt)⁻¹ *
        ((sigma (n := 3) (1 : Fin 2) ^ s₂.toInt)⁻¹ *
          (sigma (n := 3) (0 : Fin 2) ^ s₃.toInt)⁻¹)) := by
  change signedBraidWord (n := 3) (net212 ++ net121) ![s₁, s₂, s₃, -s₁, -s₂, -s₃] = _
  cases s₁ <;> cases s₂ <;> cases s₃ <;>
    simp only [net212_def, net121_def, signedBraidWord_def, List.append_eq,
      List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.finRange_succ,
      List.finRange_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.getElem_fin, Fin.val_zero, Fin.val_one,
      Fin.val_two, Fin.val_succ, List.getElem_cons_succ, List.getElem_cons_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
      Sign.neg_pos, Sign.neg_neg, Sign.toInt_pos, Sign.toInt_neg, zpow_one, zpow_neg_one,
      inv_inv, mul_assoc]

private lemma loop212121_milnorThree_pos_neg_pos :
    milnorThree (sortingLoopBraid (n := 3) net212 isSortingNetwork_net212
      net121 isSortingNetwork_net121 ![.pos, .neg, .pos, .neg, .pos, .neg])
      0 1 2 (by decide) (by decide) = 1 := by
  have hg : sortingLoopBraid (n := 3) net212 isSortingNetwork_net212
      net121 isSortingNetwork_net121 ![.pos, .neg, .pos, .neg, .pos, .neg] =
      borromeanBraid⁻¹ := by
    ext
    have heq := loop212121_eq_asbWord_net212 .pos .neg .pos
    simp only [Sign.neg_pos, Sign.neg_neg] at heq
    rw [heq]
    simp only [Sign.toInt_pos, Sign.toInt_neg, zpow_one, zpow_neg_one, Subgroup.coe_inv,
      coe_borromeanBraid_def, pow_three, inv_inv, mul_inv_rev, mul_assoc]
  rw [hg]
  have hmul := milnorThree_mul_of_isUnlinked
    isUnlinked_borromeanBraid isUnlinked_borromeanBraid.inv
  rw [mul_inv_cancel, milnorThree_one, milnorThree_borromeanBraid] at hmul
  omega

private lemma loop212121_milnorThree_neg_pos_neg :
    milnorThree (sortingLoopBraid (n := 3) net212 isSortingNetwork_net212
      net121 isSortingNetwork_net121 ![.neg, .pos, .neg, .pos, .neg, .pos])
      0 1 2 (by decide) (by decide) = 1 := by
  have hg : sortingLoopBraid (n := 3) net212 isSortingNetwork_net212
      net121 isSortingNetwork_net121 ![.neg, .pos, .neg, .pos, .neg, .pos] =
      pureConjAut (sigma (n := 3) (0 : Fin 2))⁻¹ borromeanBraid := by
    ext
    have heq := loop212121_eq_asbWord_net212 .neg .pos .neg
    simp only [Sign.neg_pos, Sign.neg_neg] at heq
    rw [heq]
    simp only [Sign.toInt_pos, Sign.toInt_neg, zpow_one, zpow_neg_one, coe_pureConjAut_apply,
      coe_borromeanBraid_def, pow_three, inv_inv, mul_assoc]
    group
  rw [hg, milnorThree_conj_of_isUnlinked
    (sigma (n := 3) (0 : Fin 2))⁻¹ isUnlinked_borromeanBraid,
    milnorThree_borromeanBraid]
  have hsign : (Equiv.Perm.sign (permHom 3 (sigma (n := 3) (0 : Fin 2))⁻¹) : ℤ) = -1 := by
    rw [map_inv, Equiv.Perm.sign_inv, permHom_sigma, transposition_eq_swap,
      Equiv.Perm.sign_swap (by
        have hs0 : (strand (n := 3) (0 : Fin 2)).1 = 0 := val_strand _
        have hs1 : (strandSucc (n := 3) (0 : Fin 2)).1 = 1 := val_strandSucc _
        intro heq; have := congrArg Fin.val heq; omega)]
    simp
  rw [hsign]
  omega

private lemma loop212121_unlinked_iff_and_milnorThree
    (σ : Fin (net212 ++ net121).length → Sign) :
    (IsUnlinked (sortingLoopBraid (n := 3) net212 isSortingNetwork_net212
      net121 isSortingNetwork_net121 σ) ∧
      milnorThree (sortingLoopBraid (n := 3) net212 isSortingNetwork_net212
        net121 isSortingNetwork_net121 σ) 0 1 2 (by decide) (by decide) ≠ 0) ↔
    (σ = ![.pos, .neg, .pos, .neg, .pos, .neg] ∨
      σ = ![.neg, .pos, .neg, .pos, .neg, .pos]) := by
  constructor
  · rintro ⟨hunl, hmil⟩
    have hσ := loop212121_unlinked_sig_eq hunl
    by_cases h1 : σ ⟨0, by decide⟩ = .pos ∧ σ ⟨1, by decide⟩ = .neg ∧ σ ⟨2, by decide⟩ = .pos
    · left
      rcases h1 with ⟨ht0, ht1, ht2⟩
      rw [hσ, ht0, ht1, ht2]; rfl
    · by_cases h2 : σ ⟨0, by decide⟩ = .neg ∧ σ ⟨1, by decide⟩ = .pos ∧ σ ⟨2, by decide⟩ = .neg
      · right
        rcases h2 with ⟨ht0, ht1, ht2⟩
        rw [hσ, ht0, ht1, ht2]; rfl
      · exfalso
        apply hmil
        let σ' : Fin (net212 ++ net121).length → Sign :=
          ![σ ⟨0, by decide⟩, σ ⟨1, by decide⟩, σ ⟨2, by decide⟩,
            -(σ ⟨0, by decide⟩), -(σ ⟨1, by decide⟩), -(σ ⟨2, by decide⟩)]
        have hσ' : σ = σ' := hσ
        have htriv : sortingLoopBraid (n := 3) net212 isSortingNetwork_net212
            net121 isSortingNetwork_net121 σ = 1 := by
          ext
          rw [hσ', loop212121_eq_asbWord_net212]
          have hyb := sigma_signed_braid_of_not_alt (n := 3) (i := 1) (j := 0) (Or.inr rfl)
            (σ ⟨0, by decide⟩) (σ ⟨1, by decide⟩) (σ ⟨2, by decide⟩) h1 h2
          set a0 : BraidGroup 3 := sigma (n := 3) (0 : Fin 2)
          set a1 : BraidGroup 3 := sigma (n := 3) (1 : Fin 2)
          calc (a1 ^ (σ ⟨0, by decide⟩).toInt *
                  (a0 ^ (σ ⟨1, by decide⟩).toInt * a1 ^ (σ ⟨2, by decide⟩).toInt)) *
                ((a0 ^ (σ ⟨0, by decide⟩).toInt)⁻¹ *
                  ((a1 ^ (σ ⟨1, by decide⟩).toInt)⁻¹ * (a0 ^ (σ ⟨2, by decide⟩).toInt)⁻¹))
              = (a1 ^ (σ ⟨0, by decide⟩).toInt *
                  a0 ^ (σ ⟨1, by decide⟩).toInt * a1 ^ (σ ⟨2, by decide⟩).toInt) *
                  ((a0 ^ (σ ⟨0, by decide⟩).toInt)⁻¹ *
                    ((a1 ^ (σ ⟨1, by decide⟩).toInt)⁻¹ * (a0 ^ (σ ⟨2, by decide⟩).toInt)⁻¹)) := by
                  group
            _ = (a0 ^ (σ ⟨2, by decide⟩).toInt *
                  a1 ^ (σ ⟨1, by decide⟩).toInt * a0 ^ (σ ⟨0, by decide⟩).toInt) *
                  ((a0 ^ (σ ⟨0, by decide⟩).toInt)⁻¹ *
                    ((a1 ^ (σ ⟨1, by decide⟩).toInt)⁻¹ * (a0 ^ (σ ⟨2, by decide⟩).toInt)⁻¹)) := by
                  rw [hyb]
            _ = 1 := by group
        rw [htriv, milnorThree_one]
  · rintro (hσ | hσ)
    · let σ₁ : Fin (net212 ++ net121).length → Sign := ![.pos, .neg, .pos, .neg, .pos, .neg]
      have hσ₁ : σ = σ₁ := hσ
      rw [hσ₁]
      refine ⟨?_, ?_⟩
      · rw [IsUnlinked_iff]
        intro p q hpq
        have h01 := linkingNumber_eq_zero_of_fin_eq isSortingNetwork_net212
          isSortingNetwork_net121 σ₁ 0 1 (by decide) ⟨5, by decide⟩ ⟨2, by decide⟩
          (by simp [firstCrossing_net121_12, net212_def]) (by simp [fc_net212_01]) rfl
        have h02 := linkingNumber_eq_zero_of_fin_eq isSortingNetwork_net212
          isSortingNetwork_net121 σ₁ 0 2 (by decide) ⟨4, by decide⟩ ⟨1, by decide⟩
          (by simp [firstCrossing_net121_02, net212_def]) (by simp [fc_net212_02]) rfl
        have h12 := linkingNumber_eq_zero_of_fin_eq isSortingNetwork_net212
          isSortingNetwork_net121 σ₁ 1 2 (by decide) ⟨3, by decide⟩ ⟨0, by decide⟩
          (by simp [firstCrossing_net121_01, net212_def]) (by simp [fc_net212_12]) rfl
        fin_cases p <;> fin_cases q <;>
          first | exact absurd hpq (by decide) | exact h01 | exact h02 | exact h12
      · rw [loop212121_milnorThree_pos_neg_pos]; decide
    · let σ₂ : Fin (net212 ++ net121).length → Sign := ![.neg, .pos, .neg, .pos, .neg, .pos]
      have hσ₂ : σ = σ₂ := hσ
      rw [hσ₂]
      refine ⟨?_, ?_⟩
      · rw [IsUnlinked_iff]
        intro p q hpq
        have h01 := linkingNumber_eq_zero_of_fin_eq isSortingNetwork_net212
          isSortingNetwork_net121 σ₂ 0 1 (by decide) ⟨5, by decide⟩ ⟨2, by decide⟩
          (by simp [firstCrossing_net121_12, net212_def]) (by simp [fc_net212_01]) rfl
        have h02 := linkingNumber_eq_zero_of_fin_eq isSortingNetwork_net212
          isSortingNetwork_net121 σ₂ 0 2 (by decide) ⟨4, by decide⟩ ⟨1, by decide⟩
          (by simp [firstCrossing_net121_02, net212_def]) (by simp [fc_net212_02]) rfl
        have h12 := linkingNumber_eq_zero_of_fin_eq isSortingNetwork_net212
          isSortingNetwork_net121 σ₂ 1 2 (by decide) ⟨3, by decide⟩ ⟨0, by decide⟩
          (by simp [firstCrossing_net121_01, net212_def]) (by simp [fc_net212_12]) rfl
        fin_cases p <;> fin_cases q <;>
          first | exact absurd hpq (by decide) | exact h01 | exact h02 | exact h12
      · rw [loop212121_milnorThree_neg_pos_neg]; decide

/-- **Sharp repaired Theorem 2 (`thm:Bruhat2Mu`, Section 4.3) on `n = 3`**: for any two sorting
networks `S, T ∈ sort(3)`, the number of unlinked signatures on the loop `S ++ T` with
`μ_3(1, 2, 3) ≠ 0` is `0` when `S = T` and `2` when `S ≠ T`. -/
theorem card_unlinked_nonzero_milnorThree_three
    (S : List (Fin 2)) (hS : IsSortingNetwork 3 S)
    (T : List (Fin 2)) (hT : IsSortingNetwork 3 T) :
    by
      classical
      exact (Finset.univ.filter fun σ : Fin (S ++ T).length → Sign ↦
        IsUnlinked (sortingLoopBraid (n := 3) S hS T hT σ) ∧
          milnorThree (sortingLoopBraid (n := 3) S hS T hT σ)
            0 1 2 (by decide) (by decide) ≠ 0).card =
        if S = T then 0 else 2 := by
  classical
  have hS_cls := (isSortingNetwork_three_iff S).mp hS
  have hT_cls := (isSortingNetwork_three_iff T).mp hT
  rcases hS_cls with rfl | rfl <;> rcases hT_cls with rfl | rfl
  · simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
      forall_true_left, not_and, not_not]
    exact bruhat2Mu_counterexample_n3.2
  · have hne : net121 ≠ net212 := by decide
    simp only [hne, ↓reduceIte]
    let σ₁ : Fin (net121 ++ net212).length → Sign := ![.pos, .neg, .pos, .neg, .pos, .neg]
    let σ₂ : Fin (net121 ++ net212).length → Sign := ![.neg, .pos, .neg, .pos, .neg, .pos]
    have hset :
        (Finset.univ.filter fun σ : Fin (net121 ++ net212).length → Sign ↦
          IsUnlinked (sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
            net212 isSortingNetwork_net212 σ) ∧
            milnorThree (sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
              net212 isSortingNetwork_net212 σ) 0 1 2 (by decide) (by decide) ≠ 0) =
        {σ₁, σ₂} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact loop121212_unlinked_iff_and_milnorThree σ
    have hσne : σ₁ ≠ σ₂ := by
      intro h
      have h0 := congrFun h ⟨0, by decide⟩
      cases h0
    rw [hset, Finset.card_pair hσne]
  · have hne : net212 ≠ net121 := by decide
    simp only [hne, ↓reduceIte]
    let σ₁ : Fin (net212 ++ net121).length → Sign := ![.pos, .neg, .pos, .neg, .pos, .neg]
    let σ₂ : Fin (net212 ++ net121).length → Sign := ![.neg, .pos, .neg, .pos, .neg, .pos]
    have hset :
        (Finset.univ.filter fun σ : Fin (net212 ++ net121).length → Sign ↦
          IsUnlinked (sortingLoopBraid (n := 3) net212 isSortingNetwork_net212
            net121 isSortingNetwork_net121 σ) ∧
            milnorThree (sortingLoopBraid (n := 3) net212 isSortingNetwork_net212
              net121 isSortingNetwork_net121 σ) 0 1 2 (by decide) (by decide) ≠ 0) =
        {σ₁, σ₂} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact loop212121_unlinked_iff_and_milnorThree σ
    have hσne : σ₁ ≠ σ₂ := by
      intro h
      have h0 := congrFun h ⟨0, by decide⟩
      cases h0
    rw [hset, Finset.card_pair hσne]
  · simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
      forall_true_left, not_and, not_not]
    intro σ hunl
    rw [loop212212_unlinked_imp_eq_one σ hunl, milnorThree_one]

end Section4_3

section Section4_4

private lemma strand_fin2_0' : strand (0 : Fin 2) = (0 : Fin 3) :=
  Fin.ext (val_strand _)
private lemma strandSucc_fin2_0' : strandSucc (0 : Fin 2) = (1 : Fin 3) :=
  Fin.ext (val_strandSucc _)

private lemma allPos_net121_net121_fact :
    (sortingLoopBraid (n := 3) net121 isSortingNetwork_net121 net121 isSortingNetwork_net121
      (fun _ ↦ Sign.pos) : BraidGroup 3) =
      pureLastHom 2 ((FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹) *
        castSuccHom 2 (sigma (n := 2) ⟨0, by decide⟩ ^ 2) := by
  have hloop : (sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
      net121 isSortingNetwork_net121 (fun _ ↦ Sign.pos) : BraidGroup 3) =
      sigma ⟨0, by decide⟩ * sigma ⟨1, by decide⟩ * sigma ⟨0, by decide⟩ *
        sigma ⟨0, by decide⟩ * sigma ⟨1, by decide⟩ * sigma ⟨0, by decide⟩ := by
    change signedBraidWord (n := 3) (net121 ++ net121) (fun _ ↦ Sign.pos) = _
    simp only [net121_def, signedBraidWord_def, List.cons_append,
      List.nil_append, List.length_cons, List.length_nil, List.finRange_succ, List.finRange_zero,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.getElem_fin, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_succ,
      List.getElem_cons_succ, List.getElem_cons_zero, Sign.toInt_pos, zpow_one, mul_assoc]
    rfl
  have hrhs : pureLastHom 2 ((FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹) *
      castSuccHom 2 (sigma (n := 2) ⟨0, by decide⟩ ^ 2) =
      (sigma ⟨1, by decide⟩ * sigma ⟨1, by decide⟩) *
        (sigma ⟨0, by decide⟩ * (sigma ⟨1, by decide⟩ * sigma ⟨1, by decide⟩) *
          (sigma ⟨0, by decide⟩)⁻¹) *
        (sigma ⟨0, by decide⟩ * sigma ⟨0, by decide⟩) := by
    simp only [map_mul, map_inv, pureLastHom_of, pureLastGen_def,
      pureBraidGen_of_succ (n := 3) (i := (1 : Fin 2).castSucc) (j := Fin.last 2)
        (by decide) rfl,
      pureBraidGen_def, castSuccHom_sigma, Fin.val_castSucc, sq]
    have hidx : (⟨(Fin.last 2 : Fin 3) - 1, by decide⟩ : Fin (3 - 1)) = ⟨1, by decide⟩ := rfl
    have hasc :
        ascSweep (2 + 1) (0 : Fin 2) ((Fin.last 2 : Fin 3) - 1 - (0 : Fin 2)) =
          sigma ⟨0, by decide⟩ := by
      simp
    have hcast1 : (⟨(1 : Fin 2).1, by decide⟩ : Fin (3 - 1)) = ⟨1, by decide⟩ := rfl
    rw [hidx, hasc, hcast1]
    simp only [inv_inv]
  rw [hloop, hrhs]
  set s0 : BraidGroup 3 := sigma ⟨0, by decide⟩
  set s1 : BraidGroup 3 := sigma ⟨1, by decide⟩
  have hbraid : s0 * s1 * s0 = s1 * s0 * s1 := sigma_braid (Or.inl rfl)
  calc s0 * s1 * s0 * s0 * s1 * s0
      = (s0 * s1 * s0) * s0 * s1 * s0 := rfl
    _ = (s1 * s0 * s1) * s0 * s1 * s0 := by rw [hbraid]
    _ = s1 * (s0 * s1 * s0) * s1 * s0 := by group
    _ = s1 * (s1 * s0 * s1) * s1 * s0 := by rw [hbraid]
    _ = s1 * s1 * (s0 * (s1 * s1) * s0⁻¹) * (s0 * s0) := by group

/-- **Counterexample to Lemma 2 (`lm:path`) and Theorem 3 (`thm:main`, Section 4.4)**:
for `n = 3`, `S = T = 121`, and the all-positive signature `σ = (+)`, the sorting loop braid
`g = sortingLoopBraid net121 net121 (fun _ ↦ Sign.pos)` has `μ_3(1, 2, 3) = 0`,
yet `lk(1, 2) = 1 ≠ 0`
and `g ≠ 1` (so `g` is neither trivial nor isotopic to `T^* T` with opposite signs). -/
theorem sortingLoopBraid_net121_net121_allPos :
    let g := sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
      net121 isSortingNetwork_net121 (fun _ ↦ Sign.pos)
    milnorThree g 0 1 2 (by decide) (by decide) = 0 ∧
      linkingNumber g 0 1 (by decide) = 1 ∧
      (g : BraidGroup 3) ≠ 1 := by
  intro g
  have hcomb : ((pureBraidCombingEquiv 2).symm g).left =
      (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ := by
    have hg_eq : g = pureBraidCombingEquiv 2
        ⟨(FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹,
          ⟨sigma (n := 2) ⟨0, by decide⟩ ^ 2, by
            rw [mem_pureSubgroup, map_pow, permHom_sigma, transposition_eq_swap]
            have hs0 : strand (⟨0, by decide⟩ : Fin (2 - 1)) = 0 := Fin.ext (val_strand _)
            have hs1 : strandSucc (⟨0, by decide⟩ : Fin (2 - 1)) = 1 :=
              Fin.ext (val_strandSucc _)
            rw [hs0, hs1]
            ext x
            fin_cases x <;> decide⟩⟩ := by
      ext
      rw [coe_pureBraidCombingEquiv_apply]
      exact allPos_net121_net121_fact
    rw [hg_eq, MulEquiv.symm_apply_apply]
  have hmil : milnorThree g 0 1 2 (by decide) (by decide) = 0 := by
    have hemb : tripleOrderEmb (n := 3) 0 1 2 (by decide) (by decide) =
        RelEmbedding.refl (· ≤ ·) := by
      ext x; fin_cases x <;> rfl
    rw [milnorThree_def, milnorInvariant_def, hemb, forgetStrandsHom_refl, MonoidHom.id_apply,
      milnorTopInvariant_def, hcomb, map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    have hm1 : (magnusUpperRep 2 (FreeGroup.of (1 : Fin 2))⁻¹ : Matrix (Fin 3) (Fin 3) ℤ) =
        1 + Matrix.single (1 : Fin 2).castSucc (1 : Fin 2).succ (-1) :=
      magnusUpperRep_of_inv 2 1
    have hm0 : (magnusUpperRep 2 (FreeGroup.of (0 : Fin 2))⁻¹ : Matrix (Fin 3) (Fin 3) ℤ) =
        1 + Matrix.single (0 : Fin 2).castSucc (0 : Fin 2).succ (-1) :=
      magnusUpperRep_of_inv 2 0
    rw [hm1, hm0]
    simp [Fin.ext_iff]
  have hlk : linkingNumber g 0 1 (by decide) = 1 := by
    have h2 := two_mul_linkingNumber_sortingLoopBraid (n := 3)
      net121 isSortingNetwork_net121 net121 isSortingNetwork_net121
      (fun _ ↦ Sign.pos) 0 1 (by decide)
    simp only [Sign.toInt_pos] at h2
    linarith
  refine ⟨hmil, hlk, ?_⟩
  intro h1
  have hg1 : g = 1 := Subtype.ext h1
  rw [hg1] at hlk
  have hzero : linkingNumber (1 : pureSubgroup 3) 0 1 (by decide) = 0 := by
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    rw [two_mul_linkingNumber_eq_exponentSum, map_one, Subgroup.coe_one, map_one, toAdd_one,
      mul_zero]
  omega

private lemma loop212121_milnorThree_and_trivial (s₁ s₂ s₃ : Sign) :
    let g := sortingLoopBraid (n := 3) net212 isSortingNetwork_net212 net121 isSortingNetwork_net121
      ![s₁, s₂, s₃, -s₁, -s₂, -s₃]
    (milnorThree g 0 1 2 (by decide) (by decide) = 0 → g = 1) := by
  intro g hmil
  by_cases h1 : s₁ = .pos ∧ s₂ = .neg ∧ s₃ = .pos
  · rcases h1 with ⟨rfl, rfl, rfl⟩
    exfalso
    have hpos := loop212121_milnorThree_pos_neg_pos
    simp only [g, Sign.neg_pos, Sign.neg_neg] at hmil
    omega
  · by_cases h2 : s₁ = .neg ∧ s₂ = .pos ∧ s₃ = .neg
    · rcases h2 with ⟨rfl, rfl, rfl⟩
      exfalso
      have hneg := loop212121_milnorThree_neg_pos_neg
      simp only [g, Sign.neg_pos, Sign.neg_neg] at hmil
      omega
    · ext
      dsimp only [g]
      rw [loop212121_eq_asbWord_net212 s₁ s₂ s₃]
      have hyb := sigma_signed_braid_of_not_alt (n := 3) (i := 1) (j := 0) (Or.inr rfl)
        s₁ s₂ s₃ h1 h2
      set a0 : BraidGroup 3 := sigma (n := 3) (0 : Fin 2)
      set a1 : BraidGroup 3 := sigma (n := 3) (1 : Fin 2)
      calc (a1 ^ s₁.toInt * (a0 ^ s₂.toInt * a1 ^ s₃.toInt)) *
            ((a0 ^ s₁.toInt)⁻¹ * ((a1 ^ s₂.toInt)⁻¹ * (a0 ^ s₃.toInt)⁻¹))
          = (a1 ^ s₁.toInt * a0 ^ s₂.toInt * a1 ^ s₃.toInt) *
              ((a0 ^ s₁.toInt)⁻¹ * ((a1 ^ s₂.toInt)⁻¹ * (a0 ^ s₃.toInt)⁻¹)) := by group
        _ = (a0 ^ s₃.toInt * a1 ^ s₂.toInt * a0 ^ s₁.toInt) *
              ((a0 ^ s₁.toInt)⁻¹ * ((a1 ^ s₂.toInt)⁻¹ * (a0 ^ s₃.toInt)⁻¹)) := by rw [hyb]
        _ = 1 := by group

/-- **Repaired Theorem 3 (`thm:main`, Section 4.4) on `n = 3`**: for any sorting loop `S ++ T`
on `3` strands and any signature `σ`, if the pure sorting braid `g = sortingLoopBraid S hS T hT σ`
is pairwise unlinked (`IsUnlinked g`) and satisfies `μ_3(1, 2, 3) = 0`, then `g = 1`. -/
theorem unlinked_three_sortingLoopBraid_eq_one_of_milnorThree_eq_zero
    (S : List (Fin 2)) (hS : IsSortingNetwork 3 S)
    (T : List (Fin 2)) (hT : IsSortingNetwork 3 T)
    (σ : Fin (S ++ T).length → Sign)
    (hunl : IsUnlinked (sortingLoopBraid (n := 3) S hS T hT σ))
    (hmil : milnorThree (sortingLoopBraid (n := 3) S hS T hT σ) 0 1 2 (by decide) (by decide) = 0) :
    sortingLoopBraid (n := 3) S hS T hT σ = 1 := by
  have hS_cls := (isSortingNetwork_three_iff S).mp hS
  have hT_cls := (isSortingNetwork_three_iff T).mp hT
  rcases hS_cls with rfl | rfl <;> rcases hT_cls with rfl | rfl
  · exact loop121121_unlinked_imp_eq_one σ hunl
  · have hσ := loop121212_unlinked_sig_eq hunl
    set τ0 : Sign := σ ⟨0, by decide⟩
    set τ1 : Sign := σ ⟨1, by decide⟩
    set τ2 : Sign := σ ⟨2, by decide⟩
    let τ : Fin 3 → Sign := ![τ0, τ1, τ2]
    have hloop_eq : (sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
        net212 isSortingNetwork_net212 σ : BraidGroup 3) = asbWord (n := 3) net121 τ := by
      rw [hσ]
      change signedBraidWord (n := 3) (net121 ++ net212) ![τ0, τ1, τ2, -τ0, -τ1, -τ2] =
        asbWord (n := 3) net121 τ
      have hr0 : Fin.rev (0 : Fin 2) = 1 := rfl
      have hr1 : Fin.rev (1 : Fin 2) = 0 := rfl
      have hfin0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
      have hfin1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
      have hfin2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
      have hfin3 : List.finRange (List.map Fin.rev ([0, 1, 0] : List (Fin 2))).length =
          [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
      clear_value τ0 τ1 τ2
      cases τ0 <;> cases τ1 <;> cases τ2 <;>
        simp only [τ, asbWord_def, net121_def, net212_def,
          signedBraidWord_def, List.cons_append, List.nil_append, List.length_cons,
          List.length_nil, hfin3, List.finRange_succ, List.finRange_zero, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, Sign.toInt_neg_sign, zpow_neg,
          Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.getElem_fin, Fin.val_zero, Fin.val_one,
          Fin.val_two, Fin.val_succ, hfin0, hfin1, hfin2, List.getElem_cons_succ,
          List.getElem_cons_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_succ, Matrix.cons_val, Sign.neg_pos, Sign.neg_neg, Sign.toInt_pos,
          Sign.toInt_neg, zpow_one, inv_inv, hr0, hr1, mul_assoc]
    have hmil' := milnorThree_asbWord_net121 τ
    dsimp only at hmil'
    have hsub_eq : sortingLoopBraid (n := 3) net121 isSortingNetwork_net121
        net212 isSortingNetwork_net212 σ =
        ⟨asbWord (n := 3) net121 τ, by
          rw [← hloop_eq]; exact (sortingLoopBraid _ _ _ _ _).2⟩ := Subtype.ext hloop_eq
    rw [hsub_eq] at hmil
    rw [hmil] at hmil'
    split_ifs at hmil' with halt
    rw [not_or] at halt
    exact Subtype.ext (hloop_eq.trans (asbWord_net121_eq_one_of_not_alt τ halt.1 halt.2))
  · have hσ := loop212121_unlinked_sig_eq hunl
    have hsub_eq : sortingLoopBraid (n := 3) net212 isSortingNetwork_net212
        net121 isSortingNetwork_net121 σ =
        sortingLoopBraid (n := 3) net212 isSortingNetwork_net212
          net121 isSortingNetwork_net121
          ![σ ⟨0, by decide⟩, σ ⟨1, by decide⟩, σ ⟨2, by decide⟩,
            -(σ ⟨0, by decide⟩), -(σ ⟨1, by decide⟩), -(σ ⟨2, by decide⟩)] :=
      congrArg _ hσ
    rw [hsub_eq] at hmil ⊢
    exact loop212121_milnorThree_and_trivial
      (σ ⟨0, by decide⟩) (σ ⟨1, by decide⟩) (σ ⟨2, by decide⟩) hmil
  · exact loop212212_unlinked_imp_eq_one σ hunl

end Section4_4

end Papers.arxiv_2104_12715
