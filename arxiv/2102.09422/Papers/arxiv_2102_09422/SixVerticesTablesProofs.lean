module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven R. Lippold, Mihai D. Staic, Alin
   Stancu, "Edge partitions of the complete graph and a determinant like function",
   arXiv:2102.09422v1, https://arxiv.org/abs/2102.09422, DOI:
   https://doi.org/10.1007/s00605-022-01721-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09422.SixVerticesTables

/-!
# Kernel Verification Proofs for Combinatorial Tables on K₆

Kernel-checked validity, duplicate-freeness, stabilizer parity, orbit-size sum,
completeness, and triangle-involution compatibility proofs for the finite
combinatorial tables of `K_6` homogeneous cycle-free 3-partitions, proved under
standard Lean axioms.

## Main declarations
- `pairEdgeIdx_edgePair`, `pairEdgeIdx_symm`
- `canonMask_valid`, `canonCS_valid`, `canonAut_valid`, `canonAut_nodup`
- `pRepMasks_eq_edgesMask`, `pRepMasks_valid`, `pRepTriple_18_eq_distinguished`
- `pRepStab_valid`, `pRepStab_nodup`, `pRepStab_lengths`, `pRepStab_even_perm3`
- `compWitnesses_lengths`, `compWitnesses_valid`, `compWitnesses_m1_nodup`,
  `complEdgeWeights_length`, `compWitnesses_complete`
- `triples_valid`, `involWitness_lengths`, `involWitness_valid`, `involWitnessAt_valid`

## Source correspondence
- `lemma5E`, `fig0`: canonical 5-edge cycle-free trees on 6 vertices
- `fig11`..`HHH1` (Appendix A): validity, stabilizer structure, and orbit count `66240`
  for the 19 `S_6 × S_3` orbit representatives `P_1..P_{19}`
- `th1A`, `formulaeps`: even `S_3`-stabilizers (`τ ∈ A_3`) and odd `S_3`-witnesses across
  all 20 ordered vertex triples `(x, y, z)`
-/

public section

namespace Papers.arxiv_2102_09422.K6Tables

/-- `pairEdgeIdx` inverts `edgePair`. -/
theorem pairEdgeIdx_edgePair :
    ∀ k : Fin 15, pairEdgeIdx (edgePair k).1 (edgePair k).2 = k.1 := by
  decide

/-- `pairEdgeIdx` is symmetric in its two vertex arguments. -/
theorem pairEdgeIdx_symm : ∀ u v : Fin 6, pairEdgeIdx u v = pairEdgeIdx v u := by
  decide

/-- Canonical tree masks match `edgesMask` of the canonical edge lists and are 5-edge trees. -/
theorem canonMask_valid : (canonMask 0 = edgesMask canonIEdges ∧
    canonMask 1 = edgesMask canonEEdges ∧ canonMask 2 = edgesMask canonYEdges ∧
    canonMask 3 = edgesMask canonHEdges) ∧
    ∀ t : Fin 4, edgeCountMask (canonMask t) = 5 ∧ isConnMask (canonMask t) = true ∧
      degMask (canonMask t) 0 + degMask (canonMask t) 1 + degMask (canonMask t) 2 +
        degMask (canonMask t) 3 + degMask (canonMask t) 4 + degMask (canonMask t) 5 = 10 := by
  decide

/-- Canonical edge lists `canonCEdges` and `canonSEdges` encode connected 5-edge trees. -/
theorem canonCS_valid :
    edgesMask canonCEdges = 3617 ∧ edgeCountMask (edgesMask canonCEdges) = 5 ∧
      isConnMask (edgesMask canonCEdges) = true ∧
    edgesMask canonSEdges = 31 ∧ edgeCountMask (edgesMask canonSEdges) = 5 ∧
      isConnMask (edgesMask canonSEdges) = true := by
  decide

/-- Each `canonAut t` entry is a permutation of `Fin 6` fixing `canonMask t`. -/
theorem canonAut_valid : (canonAut 0).length = 2 ∧ (canonAut 1).length = 2 ∧
    (canonAut 2).length = 2 ∧ (canonAut 3).length = 8 ∧ ∀ t : Fin 4,
      (canonAut t).all (fun a => isPerm6 a && isPerm6 (invPerm6 a) &&
        (applyPerm6 (invPerm6 a) (applyPerm6 a 0) == 0) &&
        (permMask a (canonMask t) == canonMask t)) = true := by
  decide

private def allDistinctBy {α : Type} (eq : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !eq x y) && allDistinctBy eq xs

private theorem nodup_of_allDistinctBy {α : Type} (eq : α → α → Bool)
    (heq : ∀ a b, a = b → eq a b = true) :
    ∀ l : List α, allDistinctBy eq l = true → l.Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    simp only [allDistinctBy, Bool.and_eq_true] at h
    refine List.pairwise_cons.mpr ⟨fun y hy hxy => ?_, nodup_of_allDistinctBy eq heq xs h.2⟩
    have h1 := List.all_eq_true.mp h.1 y hy
    have h2 := heq x y hxy
    simp [h2] at h1

private def isStrictAsc : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => (x < y) && isStrictAsc (y :: rest)

private theorem pairwise_lt_of_isStrictAsc :
    ∀ l : List Nat, isStrictAsc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, h => by
    simp only [isStrictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_isStrictAsc (y :: rest) h.2
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih⟩
    cases hz with
    | head => exact h.1
    | tail _ htail => exact Nat.lt_trans h.1 ((List.pairwise_cons.mp ih).1 z htail)

private theorem nodup_of_isStrictAsc (l : List Nat) (h : isStrictAsc l = true) : l.Nodup :=
  (pairwise_lt_of_isStrictAsc l h).imp Nat.ne_of_lt

private def eqPerm6 (a b : Perm6Code) : Bool :=
  a.1 == b.1 && a.2.1 == b.2.1 && a.2.2.1 == b.2.2.1 &&
    a.2.2.2.1 == b.2.2.2.1 && a.2.2.2.2.1 == b.2.2.2.2.1 && a.2.2.2.2.2 == b.2.2.2.2.2

private def eqPerm3 (a b : Perm3Code) : Bool :=
  a.1 == b.1 && a.2.1 == b.2.1 && a.2.2 == b.2.2

private def eqStab (a b : Perm6Code × Perm3Code) : Bool :=
  eqPerm6 a.1 b.1 && eqPerm3 a.2 b.2

/-- Every canonical tree automorphism list `canonAut t` has no duplicate entries. -/
theorem canonAut_nodup : ∀ t : Fin 4, (canonAut t).Nodup := by
  have hall : ∀ t : Fin 4, allDistinctBy eqPerm6 (canonAut t) = true := by decide
  intro t
  refine nodup_of_allDistinctBy eqPerm6 ?_ (canonAut t) (hall t)
  intro a b hab; subst hab
  simp [eqPerm6]

/-- Each `pRepMasks` value equals `edgesMask (pRepEdges i c)`. -/
theorem pRepMasks_eq_edgesMask : ∀ (i : Fin 19) (c : Fin 3),
    pRepMasks i c = edgesMask (pRepEdges i c) := by
  decide

/-- Each of the 19 representatives is a valid homogeneous cycle-free 3-partition of `K_6`. -/
theorem pRepMasks_valid : ∀ i : Fin 19,
    isValidPartMasks (pRepMasks i 0, pRepMasks i 1, pRepMasks i 2) = true := by
  decide

/-- Orbit representative `18` matches the distinguished partition masks `(181, 6722, 25864)`. -/
theorem pRepTriple_18_eq_distinguished :
    pRepTriple 18 = (181, 6722, 25864) ∧
    pRepTriple 18 =
      (edgesMask [(0, 1), (0, 3), (0, 5), (1, 2), (1, 4)],
       edgesMask [(0, 2), (1, 3), (2, 3), (2, 5), (3, 4)],
       edgesMask [(0, 4), (1, 5), (2, 4), (3, 5), (4, 5)]) := by
  decide

/-- Every entry of `pRepStab i` is a valid permutation pair fixing representative `i`. -/
theorem pRepStab_valid : ∀ i : Fin 19,
    (pRepStab i).all (fun x => isPerm6 x.1 && isPerm3 x.2 &&
      (applyActionMasks x.1 x.2 (pRepTriple i) == pRepTriple i)) = true := by
  decide

/-- Every stabilizer list `pRepStab i` has no duplicate entries. -/
theorem pRepStab_nodup : ∀ i : Fin 19, (pRepStab i).Nodup := by
  have hall : ∀ i : Fin 19, allDistinctBy eqStab (pRepStab i) = true := by decide
  intro i
  refine nodup_of_allDistinctBy eqStab ?_ (pRepStab i) (hall i)
  intro a b hab; subst hab
  simp [eqStab, eqPerm6, eqPerm3]

/-- Stabilizer list lengths across the 19 representatives and the orbit-size sum `66240`. -/
theorem pRepStab_lengths :
    (List.finRange 19).map (fun i => (pRepStab i).length) =
      [1, 6, 6, 1, 1, 1, 1, 1, 1, 2, 1, 3, 1, 1, 1, 1, 1, 1, 6] ∧
    ((List.finRange 19).map (fun i => 4320 / (pRepStab i).length)).sum = 66240 ∧
    ∀ i : Fin 19, 0 < (pRepStab i).length ∧ 4320 % (pRepStab i).length = 0 := by
  decide

/-- Every stabilizer element in `pRepStab i` has an even `S_3` permutation component. -/
theorem pRepStab_even_perm3 :
    ∀ i : Fin 19, (pRepStab i).all (fun x => !isOddPerm3 x.2) = true := by
  decide

/-- Lengths of the four completion witness tables (`68, 56, 48, 48`). -/
theorem compWitnesses_lengths :
    (compWitnesses 0).length = 68 ∧ (compWitnesses 1).length = 56 ∧
    (compWitnesses 2).length = 48 ∧ (compWitnesses 3).length = 48 := by
  decide

/-- Every completion witness generates `(canonMask t, m1, m2)` from a representative. -/
theorem compWitnesses_valid : ∀ t : Fin 4,
    (compWitnesses t).all (fun w =>
      let (m1, j, σ, τ) := w
      let m0 := canonMask t
      let m2 := fullMask15 - (m0 + m1)
      isPerm6 σ && isPerm3 τ && isValidPartMasks (m0, m1, m2) &&
        (applyActionMasks σ τ (pRepTriple j) == (m0, m1, m2))) = true := by
  decide

/-- The `m1` components in `compWitnesses t` are pairwise distinct for each canonical tree. -/
theorem compWitnesses_m1_nodup : ∀ t : Fin 4, ((compWitnesses t).map Prod.fst).Nodup := by
  have hall : ∀ t : Fin 4, isStrictAsc ((compWitnesses t).map Prod.fst) = true := by decide
  intro t
  exact nodup_of_isStrictAsc _ (hall t)

/-- Each canonical 5-edge tree mask has exactly 10 complementary edge weights in `K_6`. -/
theorem complEdgeWeights_length :
    ∀ t : Fin 4, (complEdgeWeights (canonMask t)).length = 10 := by
  decide

private theorem chooseSumMasks_all_succ (k w : Nat) (ws : List Nat) (p : Nat → Bool) :
    (chooseSumMasks (k + 1) (w :: ws)).all p =
      ((chooseSumMasks k ws).all (fun m => p (w + m)) &&
        (chooseSumMasks (k + 1) ws).all p) := by
  simp only [chooseSumMasks_succ_cons, List.all_append, List.all_map, Function.comp_def]

private theorem all_chooseSumMasks_5_of_10
    (w0 w1 w2 : Nat) (ws : List Nat) (p : Nat → Bool)
    (h0 : (chooseSumMasks 2 ws).all (fun m => p (w0 + (w1 + (w2 + m)))) = true)
    (h1 : (chooseSumMasks 3 ws).all (fun m => p (w0 + (w1 + m))) = true)
    (h2 : (chooseSumMasks 3 ws).all (fun m => p (w0 + (w2 + m))) = true)
    (h3 : (chooseSumMasks 4 ws).all (fun m => p (w0 + m)) = true)
    (h4 : (chooseSumMasks 3 ws).all (fun m => p (w1 + (w2 + m))) = true)
    (h5 : (chooseSumMasks 4 ws).all (fun m => p (w1 + m)) = true)
    (h6 : (chooseSumMasks 4 ws).all (fun m => p (w2 + m)) = true)
    (h7 : (chooseSumMasks 5 ws).all p = true) :
    (chooseSumMasks 5 (w0 :: w1 :: w2 :: ws)).all p = true := by
  simp only [chooseSumMasks_all_succ, Bool.and_eq_true]
  exact ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, ⟨⟨h4, h5⟩, ⟨h6, h7⟩⟩⟩

private theorem compWitnesses_complete_t0 :
    (chooseSumMasks 5 (complEdgeWeights (canonMask 0))).all (fun m1 =>
      !isValidPartMasks (canonMask 0, m1, fullMask15 - (canonMask 0 + m1)) ||
        ((compWitnesses 0).map Prod.fst).contains m1) = true := by
  have hw : complEdgeWeights (canonMask 0) =
      [2, 4, 8, 16, 64, 128, 256, 1024, 2048, 8192] := by decide
  rw [hw]
  refine all_chooseSumMasks_5_of_10 2 4 8 [16, 64, 128, 256, 1024, 2048, 8192]
    _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide

private theorem compWitnesses_complete_t1 :
    (chooseSumMasks 5 (complEdgeWeights (canonMask 1))).all (fun m1 =>
      !isValidPartMasks (canonMask 1, m1, fullMask15 - (canonMask 1 + m1)) ||
        ((compWitnesses 1).map Prod.fst).contains m1) = true := by
  have hw : complEdgeWeights (canonMask 1) =
      [2, 4, 8, 16, 64, 128, 256, 1024, 8192, 16384] := by decide
  rw [hw]
  refine all_chooseSumMasks_5_of_10 2 4 8 [16, 64, 128, 256, 1024, 8192, 16384]
    _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide

private theorem compWitnesses_complete_t2 :
    (chooseSumMasks 5 (complEdgeWeights (canonMask 2))).all (fun m1 =>
      !isValidPartMasks (canonMask 2, m1, fullMask15 - (canonMask 2 + m1)) ||
        ((compWitnesses 2).map Prod.fst).contains m1) = true := by
  have hw : complEdgeWeights (canonMask 2) =
      [2, 4, 8, 16, 64, 128, 256, 1024, 2048, 16384] := by decide
  rw [hw]
  refine all_chooseSumMasks_5_of_10 2 4 8 [16, 64, 128, 256, 1024, 2048, 16384]
    _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide

private theorem compWitnesses_complete_t3 :
    (chooseSumMasks 5 (complEdgeWeights (canonMask 3))).all (fun m1 =>
      !isValidPartMasks (canonMask 3, m1, fullMask15 - (canonMask 3 + m1)) ||
        ((compWitnesses 3).map Prod.fst).contains m1) = true := by
  have hw : complEdgeWeights (canonMask 3) =
      [8, 16, 32, 64, 512, 1024, 2048, 4096, 8192, 16384] := by decide
  rw [hw]
  refine all_chooseSumMasks_5_of_10 8 16 32 [64, 512, 1024, 2048, 4096, 8192, 16384]
    _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide

/-- Every valid 5-edge completion `m1` of `canonMask t` appears in `compWitnesses t`. -/
theorem compWitnesses_complete : ∀ t : Fin 4,
    (chooseSumMasks 5 (complEdgeWeights (canonMask t))).all (fun m1 =>
      !isValidPartMasks (canonMask t, m1, fullMask15 - (canonMask t + m1)) ||
        ((compWitnesses t).map Prod.fst).contains m1) = true := by
  intro t
  rcases t with ⟨t, ht⟩
  match t with
  | 0 => exact compWitnesses_complete_t0
  | 1 => exact compWitnesses_complete_t1
  | 2 => exact compWitnesses_complete_t2
  | 3 => exact compWitnesses_complete_t3
  | n + 4 => exact absurd ht (Nat.not_lt_of_ge (Nat.le_add_left 4 n))

/-- `triples` has length 20 and `tripleIdx` inverts `tripleAt` across all 20 indices. -/
theorem triples_valid : triples.length = 20 ∧ ∀ k : Fin 20,
    let (x, y, z) := tripleAt k
    x.1 < y.1 ∧ y.1 < z.1 ∧ tripleIdx x y z = some k := by
  decide

/-- `involWitness i` has length 20 for every `i : Fin 19`. -/
theorem involWitness_lengths : ∀ i : Fin 19, (involWitness i).length = 20 := by
  decide

private def involRowCheck (i : Fin 19) : Bool :=
  (triples.zip (involWitness i)).all (fun entry =>
    let ((x, y, z), (j, σ, τ)) := entry
    let p := pRepTriple i
    let q := applyActionMasks σ τ (pRepTriple j)
    isPerm6 σ && isPerm3 τ && isOddPerm3 τ && isFaceInvolMasks p x y z q)

private theorem involWitness_valid_0_4 :
    involRowCheck 0 = true ∧ involRowCheck 1 = true ∧ involRowCheck 2 = true ∧
    involRowCheck 3 = true ∧ involRowCheck 4 = true := by
  decide

private theorem involWitness_valid_5_9 :
    involRowCheck 5 = true ∧ involRowCheck 6 = true ∧ involRowCheck 7 = true ∧
    involRowCheck 8 = true ∧ involRowCheck 9 = true := by
  decide

private theorem involWitness_valid_10_14 :
    involRowCheck 10 = true ∧ involRowCheck 11 = true ∧ involRowCheck 12 = true ∧
    involRowCheck 13 = true ∧ involRowCheck 14 = true := by
  decide

private theorem involWitness_valid_15_18 :
    involRowCheck 15 = true ∧ involRowCheck 16 = true ∧ involRowCheck 17 = true ∧
    involRowCheck 18 = true := by
  decide

/-- Every `involWitness` row produces valid odd-`τ` involution partners across all 20 triples. -/
theorem involWitness_valid : ∀ i : Fin 19,
    (triples.zip (involWitness i)).all (fun entry =>
      let ((x, y, z), (j, σ, τ)) := entry
      let p := pRepTriple i
      let q := applyActionMasks σ τ (pRepTriple j)
      isPerm6 σ && isPerm3 τ && isOddPerm3 τ && isFaceInvolMasks p x y z q) = true := by
  intro i
  rcases i with ⟨i, hi⟩
  change involRowCheck ⟨i, hi⟩ = true
  match i with
  | 0 => exact involWitness_valid_0_4.1
  | 1 => exact involWitness_valid_0_4.2.1
  | 2 => exact involWitness_valid_0_4.2.2.1
  | 3 => exact involWitness_valid_0_4.2.2.2.1
  | 4 => exact involWitness_valid_0_4.2.2.2.2
  | 5 => exact involWitness_valid_5_9.1
  | 6 => exact involWitness_valid_5_9.2.1
  | 7 => exact involWitness_valid_5_9.2.2.1
  | 8 => exact involWitness_valid_5_9.2.2.2.1
  | 9 => exact involWitness_valid_5_9.2.2.2.2
  | 10 => exact involWitness_valid_10_14.1
  | 11 => exact involWitness_valid_10_14.2.1
  | 12 => exact involWitness_valid_10_14.2.2.1
  | 13 => exact involWitness_valid_10_14.2.2.2.1
  | 14 => exact involWitness_valid_10_14.2.2.2.2
  | 15 => exact involWitness_valid_15_18.1
  | 16 => exact involWitness_valid_15_18.2.1
  | 17 => exact involWitness_valid_15_18.2.2.1
  | 18 => exact involWitness_valid_15_18.2.2.2
  | n + 19 => exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 19 n))

/-- Positional lookup `involWitnessAt i k` gives valid odd-`τ` partners for every `(i, k)`. -/
theorem involWitnessAt_valid : ∀ (i : Fin 19) (k : Fin 20),
    let (x, y, z) := tripleAt k
    let (j, σ, τ) := involWitnessAt i k
    isPerm6 σ = true ∧ isPerm3 τ = true ∧ isOddPerm3 τ = true ∧
      isFaceInvolMasks (pRepTriple i) x y z (applyActionMasks σ τ (pRepTriple j)) = true := by
  intro i k
  have hk1 : k.1 < triples.length := by
    rw [triples_valid.1]
    exact k.2
  have hk2 : k.1 < (involWitness i).length := by
    rw [involWitness_lengths i]
    exact k.2
  have hzip : k.1 < (triples.zip (involWitness i)).length := by
    rw [List.length_zip]
    exact Nat.lt_min.mpr ⟨hk1, hk2⟩
  have hmem : (tripleAt k, involWitnessAt i k) ∈ triples.zip (involWitness i) := by
    have h1 : tripleAt k = triples[k.1]'hk1 := by
      rw [tripleAt_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
        Option.getD_some]
    have h2 : involWitnessAt i k = (involWitness i)[k.1]'hk2 := by
      rw [involWitnessAt_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2,
        Option.getD_some]
    rw [h1, h2, ← List.getElem_zip (h := hzip)]
    exact List.getElem_mem hzip
  have hall :=
    (List.all_eq_true.mp (involWitness_valid i)) (tripleAt k, involWitnessAt i k) hmem
  simp only [Bool.and_eq_true] at hall
  exact ⟨hall.1.1.1, hall.1.1.2, hall.1.2, hall.2⟩

end Papers.arxiv_2102_09422.K6Tables

end
