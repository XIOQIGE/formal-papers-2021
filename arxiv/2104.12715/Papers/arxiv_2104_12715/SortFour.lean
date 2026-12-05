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

public import Papers.arxiv_2104_12715.GeneralTriviality

/-!
# Complete `sort(4)` Analysis, Theorem 2 Counterexample, & Section 5.4.1 (`arXiv:2104.12715`)

This module formalizes the complete enumeration and Zamolodchikov-octagon distance structure of
`sort(4)`, the `n = 4` counterexamples and exact `(0, 16, 28, 36, 40)` distribution for Theorem 2
(`thm:Bruhat2Mu`, Section 4.3 & Section 5.4.1), and all quantitative results of Section 5.4.1
(including the Figure 12 erratum and its sharp symmetry-repaired witnesses):

1. **Enumeration & Braid-Move Distance on `sort(4)` (`sort4Finset`, `card_sort4Finset`,
   `mem_sort4Finset_iff`, `braidMoveDistance_eq_card_diffTriples_four`)**:
   - `|sort(4)| = 16`, with exact distances `⟨S, U⟩ = (diffTriples hS hU).card` across all `256`
     pairs (`⟨S_0, S_0^*⟩ = 0`, `⟨S_1, S_1^*⟩ = 2`, `⟨S_2, S_2^*⟩ = 4`, `⟨S_3, S_3^*⟩ = 4`).
2. **Theorem 2 `n = 4` Counterexample & Exact `sort(4)^2` Distribution
   (`bruhat2Mu_counterexample_n4`, `card_unlinked_nontrivial_sort4`)**:
   - On `S = T = net4_S3` (`132132`), `⟨S_3, S_3⟩ = 0` and `⟨S_3, S_3^*⟩ = 4`, while the number of
     nontrivial unlinked loop signatures (`milnorThreeWeight ≠ 0`, equivalently `g ≠ 1`) is `40`
     (refuting `2^0 = 1`, `2^4 = 16`, and `¬ ∃ k, 40 = 2 ^ k`).
   - Across all `S, T ∈ sort(4)`, `d = ⟨S, T^*⟩ ∈ {0, 1, 2, 3, 4}` determines exact nontrivial
     unlinked counts `![0, 16, 28, 36, 40]`.
3. **Section 5.4.1 Dynamic Sorting Braids (`dsb_stats_net4_S0`, `dsb_stats_net4_S1`,
   `dsb_stats_net4_S2`, `dsb_stats_net4_S3`, `fig12_dsb_net4_S3_erratum`,
   `expected_milnorThreeWeight_unlinked_dsb_sort4`)**:
   - `0` of `16` nontrivial on `S_0` (expectation `0`), `4` of `16` with `|vec μ_3| = 2` on `S_1`
     (expectation `1 / 2`), `8` of `16` with `|vec μ_3| = 2` on `S_2 = 132312` and `S_3 = 132132`
     (expectation `1`), Figure 12 erratum + repaired `S_3` witnesses, and overall expected
     `milnorThreeWeight` equal to `5 / 8` across all `16` networks in `sort(4)` (`256` unlinked
     DSBs).
-/

@[expose] public section

namespace Papers.arxiv_2104_12715

open TauCeti TauCeti.BraidGroup

section ComputableFourStrands

/-- Pure computable action of generator `g : Fin 3` on a `4`-strand map `f : Fin 4 → Fin 4`. -/
def stepPerm4 (g : Fin 3) (f : Fin 4 → Fin 4) (x : Fin 4) : Fin 4 :=
  match g.1 with
  | 0 => if x = 0 then f 1 else if x = 1 then f 0 else f x
  | 1 => if x = 1 then f 2 else if x = 2 then f 1 else f x
  | _ => if x = 2 then f 3 else if x = 3 then f 2 else f x

/-- Computable permutation induced by `w : List (Fin 3)` on `Fin 4`. -/
def wordPerm4 (w : List (Fin 3)) : Fin 4 → Fin 4 :=
  w.foldl (fun acc g ↦ stepPerm4 g acc) id

private lemma mul_transposition4 (π : Equiv.Perm (Fin 4)) (g : Fin 3) :
    (⇑(π * transposition (n := 4) g) : Fin 4 → Fin 4) = stepPerm4 g π := by
  have hs0 : strand (0 : Fin 3) = (0 : Fin 4) := Fin.ext (val_strand _)
  have hs1 : strand (1 : Fin 3) = (1 : Fin 4) := Fin.ext (val_strand _)
  have hs2 : strand (2 : Fin 3) = (2 : Fin 4) := Fin.ext (val_strand _)
  have hss0 : strandSucc (0 : Fin 3) = (1 : Fin 4) := Fin.ext (val_strandSucc _)
  have hss1 : strandSucc (1 : Fin 3) = (2 : Fin 4) := Fin.ext (val_strandSucc _)
  have hss2 : strandSucc (2 : Fin 3) = (3 : Fin 4) := Fin.ext (val_strandSucc _)
  ext x
  fin_cases g <;> fin_cases x <;>
    simp [stepPerm4, transposition_eq_swap, hs0, hs1, hs2, hss0, hss1, hss2, Equiv.swap_apply_def]

private lemma mul_wordPerm_eq_foldl4 (w : List (Fin 3)) (π : Equiv.Perm (Fin 4)) :
    (⇑(π * wordPerm (n := 4) w) : Fin 4 → Fin 4) =
      w.foldl (fun acc g ↦ stepPerm4 g acc) π := by
  induction w generalizing π with
  | nil =>
    funext x
    rw [wordPerm_nil 4, mul_one]
    rfl
  | cons g rest ih =>
    funext x
    have h1 := congrFun (ih (π * transposition (n := 4) g)) x
    have h2 : (⇑(π * transposition (n := 4) g) : Fin 4 → Fin 4) = stepPerm4 g π :=
      mul_transposition4 π g
    rw [h2] at h1
    rw [wordPerm_cons (n := 4), ← mul_assoc]
    simpa only [List.foldl_cons] using h1

theorem wordPerm_four_apply (w : List (Fin 3)) (x : Fin 4) :
    wordPerm (n := 4) w x = wordPerm4 w x := by
  have h := congrFun (mul_wordPerm_eq_foldl4 w 1) x
  simpa [wordPerm4] using h

theorem isSortingNetwork_four_iff_wordPerm4 (S : List (Fin 3)) :
    IsSortingNetwork 4 S ↔ S.length = 6 ∧ ∀ x : Fin 4, wordPerm4 S x = Fin.rev x := by
  rw [IsSortingNetwork_def]
  have hc : (4 : ℕ).choose 2 = 6 := by decide
  rw [hc, Equiv.Perm.ext_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [wordPerm_four_apply, Fin.revPerm_apply]

/-- Computable crossing pair at step `k` of a `4`-strand word `w`. -/
def crossingPair4 (w : List (Fin 3)) (k : Fin w.length) : Fin 4 × Fin 4 :=
  let f := wordPerm4 (w.take k.1)
  let a := f ⟨(w[k]).1, by have := (w[k]).2; omega⟩
  let b := f ⟨(w[k]).1 + 1, by have := (w[k]).2; omega⟩
  if a < b then (a, b) else (b, a)

theorem crossingPair_eq_crossingPair4 (w : List (Fin 3)) (k : Fin w.length) :
    crossingPair (n := 4) w k = crossingPair4 w k := by
  simp only [crossingPair_def, crossingPair4, config_def, wordPerm_four_apply, Fin.getElem_fin]
  have hs1 : strand (n := 4) w[k.1] = ⟨(w[k.1]).1, by have := (w[k.1]).2; omega⟩ :=
    Fin.ext (val_strand _)
  have hs2 : strandSucc (n := 4) w[k.1] = ⟨(w[k.1]).1 + 1, by have := (w[k.1]).2; omega⟩ :=
    Fin.ext (val_strandSucc _)
  rw [hs1, hs2]

/-- Computable step index at which `(p, q)` crosses in `S : List (Fin 3)`. -/
def fcNat4 (S : List (Fin 3)) (p q : Fin 4) : ℕ :=
  ∑ k : Fin S.length, if crossingPair4 S k = (p, q) then k.1 else 0

theorem val_firstCrossing_eq_fcNat4 {S : List (Fin 3)} (hS : IsSortingNetwork 4 S)
    (p q : Fin 4) (hpq : p < q) :
    (firstCrossing hS p q hpq).1 = fcNat4 S p q := by
  symm
  rw [fcNat4, Finset.sum_eq_single (firstCrossing hS p q hpq)]
  · rw [← crossingPair_eq_crossingPair4, crossingPair_firstCrossing]
    simp
  · intro b _ hb
    have hne : crossingPair4 S b ≠ (p, q) := by
      intro h
      rw [← crossingPair_eq_crossingPair4] at h
      exact hb ((firstCrossing_eq_iff hS p q hpq b).mpr h).symm
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- Computable `diffTriples` set for `4`-strand words `S, U : List (Fin 3)`. -/
def diffTriples4 (S U : List (Fin 3)) : Finset (OrderedTriple 4) :=
  Finset.univ.filter fun t ↦
    decide (fcNat4 S t.1.1 t.1.2.1 < fcNat4 S t.1.1 t.1.2.2) ≠
    decide (fcNat4 U t.1.1 t.1.2.1 < fcNat4 U t.1.1 t.1.2.2)

theorem diffTriples_eq_diffTriples4 {S U : List (Fin 3)}
    (hS : IsSortingNetwork 4 S) (hU : IsSortingNetwork 4 U) :
    diffTriples hS hU = diffTriples4 S U := by
  ext t
  rw [mem_diffTriples_iff]
  simp only [diffTriples4, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, decide_eq_decide,
    Fin.lt_def, val_firstCrossing_eq_fcNat4 hS, val_firstCrossing_eq_fcNat4 hU]
  tauto

end ComputableFourStrands

section SortFourEnumerationAndDistance

/-- Explicit sorted list of all `16` sorting networks in `sort(4)` (Section 5.4.1). -/
def sort4List : List (List (Fin 3)) :=
  [ [0, 1, 0, 2, 1, 0],
    [0, 1, 2, 0, 1, 0],
    [0, 1, 2, 1, 0, 1],
    [0, 2, 1, 0, 2, 1],
    [0, 2, 1, 2, 0, 1],
    [1, 0, 1, 2, 1, 0],
    [1, 0, 2, 1, 0, 2],
    [1, 0, 2, 1, 2, 0],
    [1, 2, 0, 1, 0, 2],
    [1, 2, 0, 1, 2, 0],
    [1, 2, 1, 0, 1, 2],
    [2, 0, 1, 0, 2, 1],
    [2, 0, 1, 2, 0, 1],
    [2, 1, 0, 1, 2, 1],
    [2, 1, 0, 2, 1, 2],
    [2, 1, 2, 0, 1, 2] ]

/-- The finite set `sort(4)` of all sorting networks on `4` strands. -/
def sort4Finset : Finset (List (Fin 3)) :=
  sort4List.toFinset

/-- **`|sort(4)| = 16` (Section 5.4.1)**: `sort(4)` contains exactly sixteen sorting networks. -/
theorem card_sort4Finset : sort4Finset.card = 16 := by
  decide

private lemma sort4List_sound :
    ∀ S ∈ sort4List, S.length = 6 ∧ ∀ x : Fin 4, wordPerm4 S x = Fin.rev x := by
  decide

private lemma sort4List_complete (t : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    (∀ x : Fin 4,
      wordPerm4 [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2] x = Fin.rev x) →
    [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2] ∈ sort4List := by
  rcases t with ⟨a, b, c, d, e, f⟩
  revert c d e f
  fin_cases a <;> fin_cases b <;> decide

/-- Exact characterization `S ∈ sort4Finset ↔ IsSortingNetwork 4 S`. -/
theorem mem_sort4Finset_iff (S : List (Fin 3)) :
    S ∈ sort4Finset ↔ IsSortingNetwork 4 S := by
  rw [sort4Finset, List.mem_toFinset, isSortingNetwork_four_iff_wordPerm4]
  constructor
  · exact fun h ↦ sort4List_sound S h
  · rintro ⟨hlen, hperm⟩
    match S, hlen with
    | [a0, a1, a2, a3, a4, a5], _ =>
      exact sort4List_complete (a0, a1, a2, a3, a4, a5) hperm

/-- `braidMoveCount` is additive under walk concatenation. -/
theorem braidMoveCount_append {n : ℕ} {w : Equiv.Perm (Fin n)}
    {u v z : (permCoxeterSystem n).ReducedWord w}
    (p : ((permCoxeterSystem n).reducedWordGraph w).Walk u v)
    (q : ((permCoxeterSystem n).reducedWordGraph w).Walk v z) :
    braidMoveCount (p.append q) = braidMoveCount p + braidMoveCount q := by
  induction p with
  | nil => simp
  | cons hadj rest ih =>
    simp only [SimpleGraph.Walk.cons_append, braidMoveCount_cons, ih, Nat.add_assoc]

/-- Triangle inequality for minimal braid-move distance `⟨A, C⟩ ≤ ⟨A, B⟩ + ⟨B, C⟩`. -/
theorem braidMoveDistance_triangle {n : ℕ} {A B C : List (Fin (n - 1))}
    (hA : IsSortingNetwork n A) (hB : IsSortingNetwork n B) (hC : IsSortingNetwork n C) :
    braidMoveDistance hA hC ≤ braidMoveDistance hA hB + braidMoveDistance hB hC := by
  have hne1 : ({k : ℕ | ∃ p : ((permCoxeterSystem n).reducedWordGraph
      (Fin.revPerm : Equiv.Perm (Fin n))).Walk hA.toReducedWord hB.toReducedWord,
        braidMoveCount p = k}).Nonempty := by
    rcases (CoxeterSystem.connected_reducedWordGraph (permCoxeterSystem n)
      (Fin.revPerm : Equiv.Perm (Fin n))) hA.toReducedWord hB.toReducedWord with ⟨p⟩
    exact ⟨braidMoveCount p, p, rfl⟩
  have hne2 : ({k : ℕ | ∃ q : ((permCoxeterSystem n).reducedWordGraph
      (Fin.revPerm : Equiv.Perm (Fin n))).Walk hB.toReducedWord hC.toReducedWord,
        braidMoveCount q = k}).Nonempty := by
    rcases (CoxeterSystem.connected_reducedWordGraph (permCoxeterSystem n)
      (Fin.revPerm : Equiv.Perm (Fin n))) hB.toReducedWord hC.toReducedWord with ⟨q⟩
    exact ⟨braidMoveCount q, q, rfl⟩
  rcases Nat.sInf_mem hne1 with ⟨p, hp⟩
  rcases Nat.sInf_mem hne2 with ⟨q, hq⟩
  rw [braidMoveDistance_def, braidMoveDistance_def, braidMoveDistance_def,
    ← hp, ← hq, ← braidMoveCount_append p q]
  exact Nat.sInf_le ⟨p.append q, rfl⟩

/-- Commutation-equivalent sorting networks have `braidMoveDistance = 0`. -/
theorem braidMoveDistance_eq_zero_of_isCommutationEquiv {n : ℕ} {A B : List (Fin (n - 1))}
    (hA : IsSortingNetwork n A) (hB : IsSortingNetwork n B)
    (hcomm : IsCommutationEquiv A B) :
    braidMoveDistance hA hB = 0 := by
  classical
  induction hcomm with
  | refl =>
    apply Nat.eq_zero_of_le_zero
    rw [braidMoveDistance_def]
    exact Nat.sInf_le ⟨SimpleGraph.Walk.nil, rfl⟩
  | tail hprev hstep ih =>
    rename_i M C
    have hM : IsSortingNetwork n M := isSortingNetwork_of_isCommutationEquiv hA hprev
    have hstep0 : braidMoveDistance hM hB = 0 := by
      cases hstep with
      | swap pre suf a b hab =>
        have hne : a ≠ b := by intro h; subst h; omega
        have hM2 : CoxeterMatrix.A (n - 1) a b = 2 := by
          simp only [CoxeterMatrix.A, Matrix.of_apply, hne, ↓reduceIte]
          split_ifs <;> omega
        have hl1 : CoxeterSystem.leftBraidWord (CoxeterMatrix.A (n - 1)) a b = [a, b] := by
          rw [CoxeterSystem.leftBraidWord_def, hM2,
            CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_succ,
            CoxeterSystem.leftAlternatingWord_zero]
        have hl2 : CoxeterSystem.leftBraidWord (CoxeterMatrix.A (n - 1)) b a = [b, a] := by
          have hM2' : CoxeterMatrix.A (n - 1) b a = 2 := by
            simp only [CoxeterMatrix.A, Matrix.of_apply, hne.symm, ↓reduceIte]
            split_ifs <;> omega
          rw [CoxeterSystem.leftBraidWord_def, hM2',
            CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_succ,
            CoxeterSystem.leftAlternatingWord_zero]
        have hmove : CoxeterSystem.IsBraidMoveAt (CoxeterMatrix.A (n - 1)) a b
            (pre ++ [a, b] ++ suf) (pre ++ [b, a] ++ suf) := by
          rw [CoxeterSystem.isBraidMoveAt_iff]
          exact ⟨pre, suf, hne, by omega, hl1.symm ▸ rfl, hl2.symm ▸ rfl⟩
        have hadj : ((permCoxeterSystem n).reducedWordGraph
            (Fin.revPerm : Equiv.Perm (Fin n))).Adj hM.toReducedWord hB.toReducedWord := by
          rw [CoxeterSystem.reducedWordGraph_adj_iff]
          refine ⟨2, ?_⟩
          rw [CoxeterSystem.isBraidMoveOfLen_iff_exists_isBraidMoveAt]
          exact ⟨a, b, hM2, hmove⟩
        have hnot3 : ¬ CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (n - 1)) 3
            (pre ++ [a, b] ++ suf) (pre ++ [b, a] ++ suf) := by
          intro h3
          rw [CoxeterSystem.isBraidMoveOfLen_iff_exists_isBraidMoveAt] at h3
          rcases h3 with ⟨x, y, hxy3, hm3⟩
          rw [CoxeterSystem.isBraidMoveAt_iff] at hm3
          rcases hm3 with ⟨p2, s2, hxy_ne, _, hu2, hv2⟩
          have hadj_xy : (x : ℕ) + 1 = y ∨ (y : ℕ) + 1 = x := by
            simp only [CoxeterMatrix.A, Matrix.of_apply, hxy_ne, ↓reduceIte] at hxy3
            split_ifs at hxy3 <;> omega
          have hl_xy : CoxeterSystem.leftBraidWord (CoxeterMatrix.A (n - 1)) x y = [x, y, x] := by
            rw [CoxeterSystem.leftBraidWord_def, hxy3,
              CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_succ,
              CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_zero]
          have hl_yx : CoxeterSystem.leftBraidWord (CoxeterMatrix.A (n - 1)) y x = [y, x, y] := by
            have hxy3' : CoxeterMatrix.A (n - 1) y x = 3 := by
              simp only [CoxeterMatrix.A, Matrix.of_apply, hxy_ne.symm, ↓reduceIte]
              split_ifs; omega
            rw [CoxeterSystem.leftBraidWord_def, hxy3',
              CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_succ,
              CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_zero]
          rw [hl_xy] at hu2; rw [hl_yx] at hv2
          have hM' : IsSortingNetwork n (p2 ++ [x, y, x] ++ s2) := hu2 ▸ hM
          have hB' : IsSortingNetwork n (p2 ++ [y, x, y] ++ s2) := hv2 ▸ hB
          rcases exists_unique_flip_of_braidMove3 p2 s2 hadj_xy hM' hB' with ⟨t₀, ht₀, _⟩
          have heq1 : diffTriples hM' hB' = diffTriples hM hB := by
            revert hM hB hM' hB'; rw [hu2, hv2]; intros; rfl
          have heq0 : diffTriples hM hB = ∅ := by
            rw [diffTriples_eq_of_isCommutationStep hM hB hB
              (IsCommutationStep.swap pre suf a b hab), diffTriples_self]
          rw [heq1, heq0] at ht₀
          exact Finset.singleton_ne_empty t₀ ht₀.symm
        have hcnt : braidMoveCount (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil) = 0 := by
          rw [braidMoveCount_cons, braidMoveCount_nil]
          split_ifs with h3
          · exact absurd h3 hnot3
          · rfl
        apply Nat.eq_zero_of_le_zero
        rw [braidMoveDistance_def]
        exact Nat.sInf_le ⟨_, hcnt⟩
    have htri := braidMoveDistance_triangle hA hM hB
    rw [ih hM, hstep0] at htri
    exact Nat.eq_zero_of_le_zero htri

/-- A single `m = 3` braid move gives `braidMoveDistance ≤ 1`. -/
theorem braidMoveDistance_le_one_of_braidMove3 {n : ℕ} (pre suf : List (Fin (n - 1)))
    {a b : Fin (n - 1)} (hadj : (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a)
    (hu : IsSortingNetwork n (pre ++ [a, b, a] ++ suf))
    (hv : IsSortingNetwork n (pre ++ [b, a, b] ++ suf)) :
    braidMoveDistance hu hv ≤ 1 := by
  classical
  have hne : a ≠ b := by intro h; subst h; omega
  have hM3 : CoxeterMatrix.A (n - 1) a b = 3 := by
    simp only [CoxeterMatrix.A, Matrix.of_apply, hne, ↓reduceIte]
    split_ifs <;> omega
  have hM3' : CoxeterMatrix.A (n - 1) b a = 3 := by
    simp only [CoxeterMatrix.A, Matrix.of_apply, hne.symm, ↓reduceIte]
    split_ifs; omega
  have hl1 : CoxeterSystem.leftBraidWord (CoxeterMatrix.A (n - 1)) a b = [a, b, a] := by
    rw [CoxeterSystem.leftBraidWord_def, hM3,
      CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_succ,
      CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_zero]
  have hl2 : CoxeterSystem.leftBraidWord (CoxeterMatrix.A (n - 1)) b a = [b, a, b] := by
    rw [CoxeterSystem.leftBraidWord_def, hM3',
      CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_succ,
      CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_zero]
  have hmove : CoxeterSystem.IsBraidMoveAt (CoxeterMatrix.A (n - 1)) a b
      (pre ++ [a, b, a] ++ suf) (pre ++ [b, a, b] ++ suf) := by
    rw [CoxeterSystem.isBraidMoveAt_iff]
    exact ⟨pre, suf, hne, by omega, hl1.symm ▸ rfl, hl2.symm ▸ rfl⟩
  have hadj_g : ((permCoxeterSystem n).reducedWordGraph
      (Fin.revPerm : Equiv.Perm (Fin n))).Adj hu.toReducedWord hv.toReducedWord := by
    rw [CoxeterSystem.reducedWordGraph_adj_iff]
    refine ⟨3, ?_⟩
    rw [CoxeterSystem.isBraidMoveOfLen_iff_exists_isBraidMoveAt]
    exact ⟨a, b, hM3, hmove⟩
  rw [braidMoveDistance_def]
  have hmem : braidMoveCount (SimpleGraph.Walk.cons hadj_g SimpleGraph.Walk.nil) ∈
      {k : ℕ | ∃ p : ((permCoxeterSystem n).reducedWordGraph
        (Fin.revPerm : Equiv.Perm (Fin n))).Walk hu.toReducedWord hv.toReducedWord,
          braidMoveCount p = k} := ⟨SimpleGraph.Walk.cons hadj_g SimpleGraph.Walk.nil, rfl⟩
  refine (Nat.sInf_le hmem).trans ?_
  rw [braidMoveCount_cons, braidMoveCount_nil]
  split_ifs <;> omega

private def octRep : Fin 8 → List (Fin 3)
  | 0 => [0, 1, 2, 0, 1, 0]
  | 1 => [0, 1, 2, 1, 0, 1]
  | 2 => [0, 2, 1, 0, 2, 1]
  | 3 => [2, 1, 0, 1, 2, 1]
  | 4 => [2, 1, 0, 2, 1, 2]
  | 5 => [1, 2, 1, 0, 1, 2]
  | 6 => [1, 2, 0, 1, 0, 2]
  | _ => [1, 0, 1, 2, 1, 0]

private def octIdx (S : List (Fin 3)) : Fin 8 :=
  if S = [0, 1, 0, 2, 1, 0] ∨ S = [0, 1, 2, 0, 1, 0] then 0
  else if S = [0, 1, 2, 1, 0, 1] then 1
  else if S = [0, 2, 1, 0, 2, 1] ∨ S = [0, 2, 1, 2, 0, 1] ∨
          S = [2, 0, 1, 0, 2, 1] ∨ S = [2, 0, 1, 2, 0, 1] then 2
  else if S = [2, 1, 0, 1, 2, 1] then 3
  else if S = [2, 1, 0, 2, 1, 2] ∨ S = [2, 1, 2, 0, 1, 2] then 4
  else if S = [1, 2, 1, 0, 1, 2] then 5
  else if S = [1, 0, 2, 1, 0, 2] ∨ S = [1, 0, 2, 1, 2, 0] ∨
          S = [1, 2, 0, 1, 0, 2] ∨ S = [1, 2, 0, 1, 2, 0] then 6
  else 7

private lemma isSortingNetwork_octRep (k : Fin 8) : IsSortingNetwork 4 (octRep k) := by
  rw [← mem_sort4Finset_iff]
  revert k; decide

private lemma isCommutationEquiv_octRep {S : List (Fin 3)} (hS : S ∈ sort4List) :
    IsCommutationEquiv (n := 4) S (octRep (octIdx S)) := by
  simp only [sort4List, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Relation.ReflTransGen.single
      (IsCommutationStep.swap [0, 1] [1, 0] 0 2 (Or.inl (by decide)))
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single
      (IsCommutationStep.swap [0, 2, 1] [1] 2 0 (Or.inr (by decide)))
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single
      (IsCommutationStep.swap [1] [1, 0, 2] 0 2 (Or.inl (by decide)))
  · exact Relation.ReflTransGen.head
      (IsCommutationStep.swap [1] [1, 2, 0] 0 2 (Or.inl (by decide)))
      (Relation.ReflTransGen.single
        (IsCommutationStep.swap [1, 2, 0, 1] [] 2 0 (Or.inr (by decide))))
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single
      (IsCommutationStep.swap [1, 2, 0, 1] [] 2 0 (Or.inr (by decide)))
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single
      (IsCommutationStep.swap [] [1, 0, 2, 1] 2 0 (Or.inr (by decide)))
  · exact Relation.ReflTransGen.head
      (IsCommutationStep.swap [] [1, 2, 0, 1] 2 0 (Or.inr (by decide)))
      (Relation.ReflTransGen.single
        (IsCommutationStep.swap [0, 2, 1] [1] 2 0 (Or.inr (by decide))))
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single
      (IsCommutationStep.swap [2, 1] [1, 2] 2 0 (Or.inr (by decide)))

private lemma octRep_adj_dist_le_one (k : Fin 8) :
    braidMoveDistance (isSortingNetwork_octRep k)
      (isSortingNetwork_octRep ⟨(k.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩) ≤ 1 ∧
    braidMoveDistance (isSortingNetwork_octRep ⟨(k.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩)
      (isSortingNetwork_octRep k) ≤ 1 := by
  fin_cases k
  · refine ⟨braidMoveDistance_le_one_of_braidMove3 [0, 1, 2] [] (a := 0) (b := 1)
      (Or.inl rfl) _ _,
      braidMoveDistance_le_one_of_braidMove3 [0, 1, 2] [] (a := 1) (b := 0)
      (Or.inr rfl) _ _⟩
  · have hm : IsSortingNetwork 4 [0, 2, 1, 2, 0, 1] :=
      (mem_sort4Finset_iff _).mp (by decide)
    have hc1 : IsCommutationEquiv (n := 4) [0, 2, 1, 2, 0, 1] [0, 2, 1, 0, 2, 1] :=
      Relation.ReflTransGen.single
        (IsCommutationStep.swap [0, 2, 1] [1] 2 0 (Or.inr (by decide)))
    have hd0_1 := braidMoveDistance_eq_zero_of_isCommutationEquiv hm
      (isSortingNetwork_octRep 2) hc1
    have hd0_2 := braidMoveDistance_eq_zero_of_isCommutationEquiv
      (isSortingNetwork_octRep 2) hm (isCommutationEquiv_symm hc1)
    have hb1 : braidMoveDistance (isSortingNetwork_octRep 1) hm ≤ 1 :=
      braidMoveDistance_le_one_of_braidMove3 (n := 4) [0] [0, 1] (a := 1) (b := 2)
        (Or.inl rfl) (isSortingNetwork_octRep 1) hm
    have hb2 : braidMoveDistance hm (isSortingNetwork_octRep 1) ≤ 1 :=
      braidMoveDistance_le_one_of_braidMove3 (n := 4) [0] [0, 1] (a := 2) (b := 1)
        (Or.inr rfl) hm (isSortingNetwork_octRep 1)
    have ht1 := braidMoveDistance_triangle (isSortingNetwork_octRep 1) hm
      (isSortingNetwork_octRep 2)
    have ht2 := braidMoveDistance_triangle (isSortingNetwork_octRep 2) hm
      (isSortingNetwork_octRep 1)
    exact ⟨by omega, by omega⟩
  · have hm : IsSortingNetwork 4 [2, 0, 1, 0, 2, 1] :=
      (mem_sort4Finset_iff _).mp (by decide)
    have hc1 : IsCommutationEquiv (n := 4) [0, 2, 1, 0, 2, 1] [2, 0, 1, 0, 2, 1] :=
      Relation.ReflTransGen.single
        (IsCommutationStep.swap [] [1, 0, 2, 1] 0 2 (Or.inl (by decide)))
    have hd0_1 := braidMoveDistance_eq_zero_of_isCommutationEquiv
      (isSortingNetwork_octRep 2) hm hc1
    have hd0_2 := braidMoveDistance_eq_zero_of_isCommutationEquiv
      hm (isSortingNetwork_octRep 2) (isCommutationEquiv_symm hc1)
    have hb1 : braidMoveDistance hm (isSortingNetwork_octRep 3) ≤ 1 :=
      braidMoveDistance_le_one_of_braidMove3 (n := 4) [2] [2, 1] (a := 0) (b := 1)
        (Or.inl rfl) hm (isSortingNetwork_octRep 3)
    have hb2 : braidMoveDistance (isSortingNetwork_octRep 3) hm ≤ 1 :=
      braidMoveDistance_le_one_of_braidMove3 (n := 4) [2] [2, 1] (a := 1) (b := 0)
        (Or.inr rfl) (isSortingNetwork_octRep 3) hm
    have ht1 := braidMoveDistance_triangle (isSortingNetwork_octRep 2) hm
      (isSortingNetwork_octRep 3)
    have ht2 := braidMoveDistance_triangle (isSortingNetwork_octRep 3) hm
      (isSortingNetwork_octRep 2)
    exact ⟨by omega, by omega⟩
  · refine ⟨braidMoveDistance_le_one_of_braidMove3 (n := 4) [2, 1, 0] [] (a := 1) (b := 2)
      (Or.inl rfl) _ _,
      braidMoveDistance_le_one_of_braidMove3 (n := 4) [2, 1, 0] [] (a := 2) (b := 1)
      (Or.inr rfl) _ _⟩
  · have hm : IsSortingNetwork 4 [2, 1, 2, 0, 1, 2] :=
      (mem_sort4Finset_iff _).mp (by decide)
    have hc1 : IsCommutationEquiv (n := 4) [2, 1, 0, 2, 1, 2] [2, 1, 2, 0, 1, 2] :=
      Relation.ReflTransGen.single
        (IsCommutationStep.swap [2, 1] [1, 2] 0 2 (Or.inl (by decide)))
    have hd0_1 := braidMoveDistance_eq_zero_of_isCommutationEquiv
      (isSortingNetwork_octRep 4) hm hc1
    have hd0_2 := braidMoveDistance_eq_zero_of_isCommutationEquiv
      hm (isSortingNetwork_octRep 4) (isCommutationEquiv_symm hc1)
    have hb1 : braidMoveDistance hm (isSortingNetwork_octRep 5) ≤ 1 :=
      braidMoveDistance_le_one_of_braidMove3 (n := 4) [] [0, 1, 2] (a := 2) (b := 1)
        (Or.inr rfl) hm (isSortingNetwork_octRep 5)
    have hb2 : braidMoveDistance (isSortingNetwork_octRep 5) hm ≤ 1 :=
      braidMoveDistance_le_one_of_braidMove3 (n := 4) [] [0, 1, 2] (a := 1) (b := 2)
        (Or.inl rfl) (isSortingNetwork_octRep 5) hm
    have ht1 := braidMoveDistance_triangle (isSortingNetwork_octRep 4) hm
      (isSortingNetwork_octRep 5)
    have ht2 := braidMoveDistance_triangle (isSortingNetwork_octRep 5) hm
      (isSortingNetwork_octRep 4)
    exact ⟨by omega, by omega⟩
  · refine ⟨braidMoveDistance_le_one_of_braidMove3 (n := 4) [1, 2] [2] (a := 1) (b := 0)
      (Or.inr rfl) _ _,
      braidMoveDistance_le_one_of_braidMove3 (n := 4) [1, 2] [2] (a := 0) (b := 1)
      (Or.inl rfl) _ _⟩
  · have hm : IsSortingNetwork 4 [1, 0, 2, 1, 2, 0] :=
      (mem_sort4Finset_iff _).mp (by decide)
    have hc1 : IsCommutationEquiv (n := 4) [1, 0, 2, 1, 2, 0] [1, 2, 0, 1, 0, 2] :=
      Relation.ReflTransGen.head
        (IsCommutationStep.swap [1] [1, 2, 0] 0 2 (Or.inl (by decide)))
        (Relation.ReflTransGen.single
          (IsCommutationStep.swap [1, 2, 0, 1] [] 2 0 (Or.inr (by decide))))
    have hd0_1 := braidMoveDistance_eq_zero_of_isCommutationEquiv
      (isSortingNetwork_octRep 6) hm (isCommutationEquiv_symm hc1)
    have hd0_2 := braidMoveDistance_eq_zero_of_isCommutationEquiv
      hm (isSortingNetwork_octRep 6) hc1
    have hb1 : braidMoveDistance hm (isSortingNetwork_octRep 7) ≤ 1 :=
      braidMoveDistance_le_one_of_braidMove3 (n := 4) [1, 0] [0] (a := 2) (b := 1)
        (Or.inr rfl) hm (isSortingNetwork_octRep 7)
    have hb2 : braidMoveDistance (isSortingNetwork_octRep 7) hm ≤ 1 :=
      braidMoveDistance_le_one_of_braidMove3 (n := 4) [1, 0] [0] (a := 1) (b := 2)
        (Or.inl rfl) (isSortingNetwork_octRep 7) hm
    have ht1 := braidMoveDistance_triangle (isSortingNetwork_octRep 6) hm
      (isSortingNetwork_octRep 7)
    have ht2 := braidMoveDistance_triangle (isSortingNetwork_octRep 7) hm
      (isSortingNetwork_octRep 6)
    exact ⟨by omega, by omega⟩
  · have hm : IsSortingNetwork 4 [0, 1, 0, 2, 1, 0] :=
      (mem_sort4Finset_iff _).mp (by decide)
    have hc1 : IsCommutationEquiv (n := 4) [0, 1, 0, 2, 1, 0] [0, 1, 2, 0, 1, 0] :=
      Relation.ReflTransGen.single
        (IsCommutationStep.swap [0, 1] [1, 0] 0 2 (Or.inl (by decide)))
    have hd0_1 := braidMoveDistance_eq_zero_of_isCommutationEquiv
      hm (isSortingNetwork_octRep 0) hc1
    have hd0_2 := braidMoveDistance_eq_zero_of_isCommutationEquiv
      (isSortingNetwork_octRep 0) hm (isCommutationEquiv_symm hc1)
    have hb1 : braidMoveDistance (isSortingNetwork_octRep 7) hm ≤ 1 :=
      braidMoveDistance_le_one_of_braidMove3 (n := 4) [] [2, 1, 0] (a := 1) (b := 0)
        (Or.inr rfl) (isSortingNetwork_octRep 7) hm
    have hb2 : braidMoveDistance hm (isSortingNetwork_octRep 7) ≤ 1 :=
      braidMoveDistance_le_one_of_braidMove3 (n := 4) [] [2, 1, 0] (a := 0) (b := 1)
        (Or.inl rfl) hm (isSortingNetwork_octRep 7)
    have ht1 := braidMoveDistance_triangle (isSortingNetwork_octRep 7) hm
      (isSortingNetwork_octRep 0)
    have ht2 := braidMoveDistance_triangle (isSortingNetwork_octRep 0) hm
      (isSortingNetwork_octRep 7)
    exact ⟨by omega, by omega⟩

private def octDist (a b : Fin 8) : ℕ :=
  min ((b.1 + 8 - a.1) % 8) ((a.1 + 8 - b.1) % 8)

private lemma octRep_dist_le_steps_fwd :
    ∀ (steps : ℕ) (a : Fin 8),
      braidMoveDistance (isSortingNetwork_octRep a)
        (isSortingNetwork_octRep ⟨(a.1 + steps) % 8, Nat.mod_lt _ (by decide)⟩) ≤ steps
  | 0, a => by
    have ha : (⟨(a.1 + 0) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = a :=
      Fin.ext (Nat.mod_eq_of_lt a.2)
    rw [ha]
    exact Nat.le_zero.mpr (braidMoveDistance_eq_zero_of_isCommutationEquiv _ _
      Relation.ReflTransGen.refl)
  | s + 1, a => by
    set mid : Fin 8 := ⟨(a.1 + s) % 8, Nat.mod_lt _ (by decide)⟩
    set nxt : Fin 8 := ⟨(mid.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩
    have hnxt : (⟨(a.1 + (s + 1)) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = nxt := by
      ext; dsimp [nxt, mid]; omega
    rw [hnxt]
    have htri := braidMoveDistance_triangle (isSortingNetwork_octRep a)
      (isSortingNetwork_octRep mid) (isSortingNetwork_octRep nxt)
    have ih := octRep_dist_le_steps_fwd s a
    have hadj := (octRep_adj_dist_le_one mid).1
    omega

private lemma octRep_dist_le_octDist (a b : Fin 8) :
    braidMoveDistance (isSortingNetwork_octRep a) (isSortingNetwork_octRep b) ≤ octDist a b := by
  dsimp only [octDist]
  by_cases hle : (b.1 + 8 - a.1) % 8 ≤ (a.1 + 8 - b.1) % 8
  · rw [Nat.min_eq_left hle]
    have hb : (⟨(a.1 + (b.1 + 8 - a.1) % 8) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = b := by
      clear hle; revert a b; decide
    simpa only [hb] using octRep_dist_le_steps_fwd ((b.1 + 8 - a.1) % 8) a
  · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]
    have hrev_steps : ∀ (steps : ℕ) (x : Fin 8),
        braidMoveDistance
          (isSortingNetwork_octRep ⟨(x.1 + steps) % 8, Nat.mod_lt _ (by decide)⟩)
          (isSortingNetwork_octRep x) ≤ steps := by
      intro steps
      induction steps with
      | zero =>
        intro x
        have hx : (⟨(x.1 + 0) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = x :=
          Fin.ext (Nat.mod_eq_of_lt x.2)
        rw [hx]
        exact Nat.le_zero.mpr (braidMoveDistance_eq_zero_of_isCommutationEquiv _ _
          Relation.ReflTransGen.refl)
      | succ s ih =>
        intro x
        set mid : Fin 8 := ⟨(x.1 + s) % 8, Nat.mod_lt _ (by decide)⟩
        set nxt : Fin 8 := ⟨(mid.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩
        have hnxt : (⟨(x.1 + (s + 1)) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = nxt := by
          ext; dsimp [nxt, mid]; omega
        rw [hnxt]
        have htri := braidMoveDistance_triangle (isSortingNetwork_octRep nxt)
          (isSortingNetwork_octRep mid) (isSortingNetwork_octRep x)
        have hstep := (octRep_adj_dist_le_one mid).2
        have hih := ih x
        omega
    have ha : (⟨(b.1 + (a.1 + 8 - b.1) % 8) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = a := by
      clear hle; revert a b; decide
    simpa only [ha] using hrev_steps ((a.1 + 8 - b.1) % 8) b

private lemma octDist_eq_card_diffTriples4 :
    ∀ S ∈ sort4List, ∀ U ∈ sort4List,
      octDist (octIdx S) (octIdx U) = (diffTriples4 S U).card := by
  decide

/-- **Exact Braid-Move Distance Formula on `sort(4)`**: for all `S, U ∈ sort(4)`,
`braidMoveDistance hS hU = (diffTriples hS hU).card`. -/
theorem braidMoveDistance_eq_card_diffTriples_four {S U : List (Fin 3)}
    (hS : IsSortingNetwork 4 S) (hU : IsSortingNetwork 4 U) :
    braidMoveDistance hS hU = (diffTriples hS hU).card := by
  apply le_antisymm
  · have hSm : S ∈ sort4List := List.mem_toFinset.mp ((mem_sort4Finset_iff S).mpr hS)
    have hUm : U ∈ sort4List := List.mem_toFinset.mp ((mem_sort4Finset_iff U).mpr hU)
    have hd1 := braidMoveDistance_eq_zero_of_isCommutationEquiv hS
      (isSortingNetwork_octRep (octIdx S)) (isCommutationEquiv_octRep hSm)
    have hd2 := braidMoveDistance_eq_zero_of_isCommutationEquiv
      (isSortingNetwork_octRep (octIdx U)) hU
      (isCommutationEquiv_symm (isCommutationEquiv_octRep hUm))
    have htri1 := braidMoveDistance_triangle hS (isSortingNetwork_octRep (octIdx S)) hU
    have htri2 := braidMoveDistance_triangle (isSortingNetwork_octRep (octIdx S))
      (isSortingNetwork_octRep (octIdx U)) hU
    have hoct := octRep_dist_le_octDist (octIdx S) (octIdx U)
    rw [diffTriples_eq_diffTriples4 hS hU, ← octDist_eq_card_diffTriples4 S hSm U hUm]
    omega
  · exact card_diffTriples_le_braidMoveDistance hS hU

theorem braidMoveDistance_net4_S0_conj :
    braidMoveDistance isSortingNetwork_net4_S0
      (isSortingNetwork_conjugateNetwork isSortingNetwork_net4_S0) = 0 := by
  rw [braidMoveDistance_eq_card_diffTriples_four, diffTriples_eq_diffTriples4]
  decide

theorem braidMoveDistance_net4_S1_conj :
    braidMoveDistance isSortingNetwork_net4_S1
      (isSortingNetwork_conjugateNetwork isSortingNetwork_net4_S1) = 2 := by
  rw [braidMoveDistance_eq_card_diffTriples_four, diffTriples_eq_diffTriples4]
  decide

theorem braidMoveDistance_net4_S2_conj :
    braidMoveDistance isSortingNetwork_net4_S2
      (isSortingNetwork_conjugateNetwork isSortingNetwork_net4_S2) = 4 := by
  rw [braidMoveDistance_eq_card_diffTriples_four, diffTriples_eq_diffTriples4]
  decide

theorem braidMoveDistance_net4_S3_self :
    braidMoveDistance isSortingNetwork_net4_S3 isSortingNetwork_net4_S3 = 0 := by
  rw [braidMoveDistance_eq_card_diffTriples_four, diffTriples_self, Finset.card_empty]

theorem braidMoveDistance_net4_S3_conj :
    braidMoveDistance isSortingNetwork_net4_S3
      (isSortingNetwork_conjugateNetwork isSortingNetwork_net4_S3) = 4 := by
  rw [braidMoveDistance_eq_card_diffTriples_four, diffTriples_eq_diffTriples4]
  decide

end SortFourEnumerationAndDistance

section Theorem2CounterexampleAndDistributionFour

/-- Computable 6-bit signature encoding `Fin 64 → Fin 6 → Sign`. -/
def bitSig6 (m : Fin 64) (k : Fin 6) : Sign :=
  if (m.1 >>> k.1) &&& 1 == 1 then .pos else .neg

private lemma bitSig6_injective : Function.Injective bitSig6 := by
  intro a b h
  have hall : ∀ k : Fin 6, bitSig6 a k = bitSig6 b k := fun k ↦ congrFun h k
  revert a b hall
  decide

private noncomputable def bitSig6Equiv : Fin 64 ≃ (Fin 6 → Sign) :=
  Equiv.ofBijective bitSig6
    ((Fintype.bijective_iff_injective_and_card bitSig6).mpr
      ⟨bitSig6_injective, by simp [Sign.card_eq_two]⟩)

@[simp] private lemma bitSig6Equiv_apply (m : Fin 64) :
    bitSig6Equiv m = bitSig6 m := rfl

/-- Explicit 4-element list of all ordered triples `(i, j, k)` in `Fin 4`. -/
def orderedTriples4List : List (OrderedTriple 4) :=
  [ ⟨(0, 1, 2), ⟨by decide, by decide⟩⟩,
    ⟨(0, 1, 3), ⟨by decide, by decide⟩⟩,
    ⟨(0, 2, 3), ⟨by decide, by decide⟩⟩,
    ⟨(1, 2, 3), ⟨by decide, by decide⟩⟩ ]

private lemma mem_orderedTriples4List (t : OrderedTriple 4) : t ∈ orderedTriples4List := by
  rcases t with ⟨⟨i, j, k⟩, hij, hjk⟩
  revert hij hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

/-- Fast computable test whether `m : Fin 64` produces an alternating triple in `diffTriples4`. -/
def hasAltDiff4 (S U : List (Fin 3)) (m : Fin 64) : Bool :=
  orderedTriples4List.any fun t ↦
    (decide (fcNat4 S t.1.1 t.1.2.1 < fcNat4 S t.1.1 t.1.2.2) !=
      decide (fcNat4 U t.1.1 t.1.2.1 < fcNat4 U t.1.1 t.1.2.2)) &&
    (let τ := fun idx : ℕ ↦ if h : idx < 6 then bitSig6 m ⟨idx, h⟩ else .pos
     let s1 := τ (fcNat4 S t.1.1 t.1.2.1)
     let s2 := τ (fcNat4 S t.1.1 t.1.2.2)
     let s3 := τ (fcNat4 S t.1.2.1 t.1.2.2)
     decide ((s1 = .pos ∧ s2 = .neg ∧ s3 = .pos) ∨ (s1 = .neg ∧ s2 = .pos ∧ s3 = .neg)))

/-- Computable count of nontrivial unlinked signatures on `S ++ T` (`U = T.reverse`) for `n = 4`. -/
def nontrivLoopCount4 (S U : List (Fin 3)) : ℕ :=
  (Finset.univ.filter fun m : Fin 64 ↦ hasAltDiff4 S U m = true).card

private lemma card_unlinked_nonzero_eq_nontrivLoopCount4 {S T : List (Fin 3)}
    (hS : IsSortingNetwork 4 S) (hT : IsSortingNetwork 4 T) :
    (Finset.univ.filter fun σ : Fin (S ++ T).length → Sign ↦
      IsUnlinked (sortingLoopBraid (n := 4) S hS T hT σ) ∧
        milnorThreeWeight (sortingLoopBraid (n := 4) S hS T hT σ) ≠ 0).card =
      nontrivLoopCount4 S (conjugateNetwork (n := 4) T) ∧
    (Finset.univ.filter fun σ : Fin (S ++ T).length → Sign ↦
      IsUnlinked (sortingLoopBraid (n := 4) S hS T hT σ) ∧
        sortingLoopBraid (n := 4) S hS T hT σ ≠ 1).card =
      nontrivLoopCount4 S (conjugateNetwork (n := 4) T) := by
  have hS6 : S.length = 6 := hS.1
  have hiff_eq : ∀ σ : Fin (S ++ T).length → Sign,
      IsUnlinked (sortingLoopBraid (n := 4) S hS T hT σ) →
        (sortingLoopBraid (n := 4) S hS T hT σ ≠ 1 ↔
          milnorThreeWeight (sortingLoopBraid (n := 4) S hS T hT σ) ≠ 0) :=
    fun σ hunl ↦ not_iff_not.mpr
      (unlinked_sortingLoopBraid_eq_one_iff_milnorThreeWeight_eq_zero (n := 4) S hS T hT σ hunl)
  have hfilter_eq : (Finset.univ.filter fun σ : Fin (S ++ T).length → Sign ↦
      IsUnlinked (sortingLoopBraid (n := 4) S hS T hT σ) ∧
        sortingLoopBraid (n := 4) S hS T hT σ ≠ 1) =
      (Finset.univ.filter fun σ : Fin (S ++ T).length → Sign ↦
        IsUnlinked (sortingLoopBraid (n := 4) S hS T hT σ) ∧
          milnorThreeWeight (sortingLoopBraid (n := 4) S hS T hT σ) ≠ 0) := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (hiff_eq σ h1).mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, (hiff_eq σ h1).mpr h2⟩⟩
  suffices hmain : (Finset.univ.filter fun σ : Fin (S ++ T).length → Sign ↦
      IsUnlinked (sortingLoopBraid (n := 4) S hS T hT σ) ∧
        milnorThreeWeight (sortingLoopBraid (n := 4) S hS T hT σ) ≠ 0).card =
      nontrivLoopCount4 S (conjugateNetwork (n := 4) T) by
    exact ⟨hmain, by rw [hfilter_eq, hmain]⟩
  let castEquiv : (Fin S.length → Sign) ≃ Fin 64 :=
    (Equiv.arrowCongr (finCongr hS6) (Equiv.refl Sign)).trans bitSig6Equiv.symm
  rw [nontrivLoopCount4]
  refine Finset.card_bij (fun σ hσ ↦
    castEquiv (unlinkedLoopSigEquiv (n := 4) S hS T hT ⟨σ, (Finset.mem_filter.mp hσ).2.1⟩))
    ?_ ?_ ?_
  · intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨hunl, hw⟩
    rw [milnorThreeWeight_sortingLoopBraid_of_isUnlinked (n := 4) S hS T hT σ hunl,
      ne_eq, Finset.card_eq_zero, ← ne_eq, ← Finset.nonempty_iff_ne_empty] at hw
    rcases hw with ⟨t, ht⟩
    rw [Finset.mem_filter] at ht
    rcases ht with ⟨ht_diff, halt_t⟩
    rw [diffTriples_eq_diffTriples4 hS (isSortingNetwork_conjugateNetwork hT),
      diffTriples4, Finset.mem_filter] at ht_diff
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasAltDiff4, List.any_eq_true,
      Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    refine ⟨t, mem_orderedTriples4List t, ht_diff.2, ?_⟩
    set m := castEquiv (unlinkedLoopSigEquiv (n := 4) S hS T hT ⟨σ, hunl⟩)
    have hm_bit : ∀ (k : Fin S.length),
        (if h : k.1 < 6 then bitSig6 m ⟨k.1, h⟩ else .pos) = loopFirstSig (n := 4) σ k := by
      intro k
      have hk6 : k.1 < 6 := by have := k.2; omega
      simp only [hk6, ↓reduceDIte]
      change bitSig6Equiv (bitSig6Equiv.symm
        ((Equiv.arrowCongr (finCongr hS6) (Equiv.refl Sign)) (loopFirstSig (n := 4) σ)))
        ⟨k.1, hk6⟩ = loopFirstSig (n := 4) σ k
      rw [bitSig6Equiv.apply_symm_apply]
      simp
    have e1 := val_firstCrossing_eq_fcNat4 hS t.1.1 t.1.2.1 t.2.1
    have e2 := val_firstCrossing_eq_fcNat4 hS t.1.1 t.1.2.2 (t.2.1.trans t.2.2)
    have e3 := val_firstCrossing_eq_fcNat4 hS t.1.2.1 t.1.2.2 t.2.2
    simpa only [← e1, ← e2, ← e3, hm_bit] using halt_t
  · intro σ₁ _ σ₂ _ heq
    exact congrArg Subtype.val
      ((unlinkedLoopSigEquiv (n := 4) S hS T hT).injective (castEquiv.injective heq))
  · intro m hm
    have hm' := (Finset.mem_filter.mp hm).2
    simp only [hasAltDiff4, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at hm'
    rcases hm' with ⟨t, _, ht_diff, halt_t⟩
    set τ : Fin S.length → Sign := castEquiv.symm m
    set σsub := (unlinkedLoopSigEquiv (n := 4) S hS T hT).symm τ
    have happ1 : unlinkedLoopSigEquiv (n := 4) S hS T hT σsub = τ :=
      (unlinkedLoopSigEquiv (n := 4) S hS T hT).apply_symm_apply τ
    have happ2 : castEquiv τ = m := castEquiv.apply_symm_apply m
    refine ⟨σsub.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σsub.2, ?_⟩,
      by simp [happ1, happ2]⟩
    rw [milnorThreeWeight_sortingLoopBraid_of_isUnlinked (n := 4) S hS T hT σsub.1 σsub.2,
      ne_eq, Finset.card_eq_zero, ← ne_eq, ← Finset.nonempty_iff_ne_empty]
    refine ⟨t, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · rw [diffTriples_eq_diffTriples4 hS (isSortingNetwork_conjugateNetwork hT), diffTriples4]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_diff⟩
    · have hm_bit : ∀ (k : Fin S.length),
          loopFirstSig (n := 4) σsub.1 k =
            (if h : k.1 < 6 then bitSig6 m ⟨k.1, h⟩ else .pos) := by
        intro k
        have hk6 : k.1 < 6 := by have := k.2; omega
        simp only [hk6, ↓reduceDIte]
        change unlinkedLoopSigEquiv (n := 4) S hS T hT σsub k = _
        rw [happ1]
        simp [τ, castEquiv]
        rfl
      have e1 := val_firstCrossing_eq_fcNat4 hS t.1.1 t.1.2.1 t.2.1
      have e2 := val_firstCrossing_eq_fcNat4 hS t.1.1 t.1.2.2 (t.2.1.trans t.2.2)
      have e3 := val_firstCrossing_eq_fcNat4 hS t.1.2.1 t.1.2.2 t.2.2
      simpa only [hm_bit, e1, e2, e3] using halt_t

private def expectedSort4Count : ℕ → ℕ
  | 0 => 0
  | 1 => 16
  | 2 => 28
  | 3 => 36
  | _ => 40

private lemma nontrivLoopCount4_table :
    ∀ S ∈ sort4List, ∀ T ∈ sort4List,
      (diffTriples4 S T.reverse).card ≤ 4 ∧
      nontrivLoopCount4 S T.reverse = expectedSort4Count (diffTriples4 S T.reverse).card := by
  decide

/-- **`n = 4` Counterexample to Theorem 2 (`thm:Bruhat2Mu`, Sections 4.3 & 5.4.1)**:
on `S = T = net4_S3` (`132132`), `⟨S_3, S_3⟩ = 0` and `⟨S_3, S_3^*⟩ = 4`, while the number of
pairwise-unlinked signatures on `S_3 ++ S_3` with `milnorThreeWeight ≠ 0` (equivalently `g ≠ 1`)
is **`40`**, refuting `2 ^ ⟨S_3, S_3⟩ = 1`, refuting `Sorting_involve_July.tex:865`'s claim
`2 ^ ⟨S_3, S_3^*⟩ = 16`, and not equal to any power of `2`. -/
theorem bruhat2Mu_counterexample_n4 :
    braidMoveDistance isSortingNetwork_net4_S3 isSortingNetwork_net4_S3 = 0 ∧
    braidMoveDistance isSortingNetwork_net4_S3
      (isSortingNetwork_conjugateNetwork isSortingNetwork_net4_S3) = 4 ∧
    (Finset.univ.filter fun σ : Fin (net4_S3 ++ net4_S3).length → Sign ↦
      IsUnlinked (sortingLoopBraid (n := 4) net4_S3 isSortingNetwork_net4_S3
        net4_S3 isSortingNetwork_net4_S3 σ) ∧
        milnorThreeWeight (sortingLoopBraid (n := 4) net4_S3 isSortingNetwork_net4_S3
          net4_S3 isSortingNetwork_net4_S3 σ) ≠ 0).card = 40 ∧
    (Finset.univ.filter fun σ : Fin (net4_S3 ++ net4_S3).length → Sign ↦
      IsUnlinked (sortingLoopBraid (n := 4) net4_S3 isSortingNetwork_net4_S3
        net4_S3 isSortingNetwork_net4_S3 σ) ∧
        sortingLoopBraid (n := 4) net4_S3 isSortingNetwork_net4_S3
          net4_S3 isSortingNetwork_net4_S3 σ ≠ 1).card = 40 ∧
    (¬ ∃ k : ℕ, 40 = 2 ^ k) := by
  have hc := card_unlinked_nonzero_eq_nontrivLoopCount4
    isSortingNetwork_net4_S3 isSortingNetwork_net4_S3
  have hval : nontrivLoopCount4 net4_S3 (conjugateNetwork (n := 4) net4_S3) = 40 := by
    rw [conjugateNetwork_def]; decide
  have hnot_pow2 : ¬ ∃ k : ℕ, 40 = 2 ^ k := by
    rintro ⟨k, hk⟩
    have hk6 : k < 6 := by
      by_contra hge
      have hpow : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)
      omega
    have hfin : ∀ kf : Fin 6, 40 ≠ 2 ^ kf.1 := by decide
    exact hfin ⟨k, hk6⟩ hk
  refine ⟨braidMoveDistance_net4_S3_self, braidMoveDistance_net4_S3_conj, ?_, ?_, hnot_pow2⟩
  · convert hc.1.trans hval
  · convert hc.2.trans hval

/-- **Exact Nontrivial Unlinked Distribution across `sort(4)^2` (Section 4.3)**:
for all `S, T ∈ sort(4)`, `d = braidMoveDistance hS (isSortingNetwork_conjugateNetwork hT) ≤ 4`,
and out of the `64` pairwise-unlinked signatures on `S ++ T`, the exact count of nontrivial braids
(both `milnorThreeWeight ≠ 0` and `g ≠ 1`) is `![0, 16, 28, 36, 40] ⟨d, _⟩`. -/
theorem card_unlinked_nontrivial_sort4 {S T : List (Fin 3)}
    (hS : IsSortingNetwork 4 S) (hT : IsSortingNetwork 4 T) :
    ∃ hd : braidMoveDistance hS (isSortingNetwork_conjugateNetwork hT) < 5,
      (Finset.univ.filter fun σ : Fin (S ++ T).length → Sign ↦
        IsUnlinked (sortingLoopBraid (n := 4) S hS T hT σ) ∧
          milnorThreeWeight (sortingLoopBraid (n := 4) S hS T hT σ) ≠ 0).card =
        ![0, 16, 28, 36, 40] ⟨braidMoveDistance hS (isSortingNetwork_conjugateNetwork hT), hd⟩ ∧
      (Finset.univ.filter fun σ : Fin (S ++ T).length → Sign ↦
        IsUnlinked (sortingLoopBraid (n := 4) S hS T hT σ) ∧
          sortingLoopBraid (n := 4) S hS T hT σ ≠ 1).card =
        ![0, 16, 28, 36, 40] ⟨braidMoveDistance hS (isSortingNetwork_conjugateNetwork hT), hd⟩ := by
  have hSm : S ∈ sort4List := List.mem_toFinset.mp ((mem_sort4Finset_iff S).mpr hS)
  have hTm : T ∈ sort4List := List.mem_toFinset.mp ((mem_sort4Finset_iff T).mpr hT)
  have hd_eq : braidMoveDistance hS (isSortingNetwork_conjugateNetwork hT) =
      (diffTriples4 S T.reverse).card := by
    rw [braidMoveDistance_eq_card_diffTriples_four, diffTriples_eq_diffTriples4,
      conjugateNetwork_def]
  have htab := nontrivLoopCount4_table S hSm T hTm
  have hc := card_unlinked_nonzero_eq_nontrivLoopCount4 hS hT
  have hd5 : braidMoveDistance hS (isSortingNetwork_conjugateNetwork hT) < 5 := by omega
  have hvec : expectedSort4Count (diffTriples4 S T.reverse).card =
      ![0, 16, 28, 36, 40] ⟨braidMoveDistance hS (isSortingNetwork_conjugateNetwork hT), hd5⟩ := by
    have hfin : ∀ d : Fin 5, expectedSort4Count d.1 = ![0, 16, 28, 36, 40] d := by decide
    have hcard5 : (diffTriples4 S T.reverse).card < 5 := by omega
    have heq_fin : (⟨(diffTriples4 S T.reverse).card, hcard5⟩ : Fin 5) =
        ⟨braidMoveDistance hS (isSortingNetwork_conjugateNetwork hT), hd5⟩ :=
      Fin.ext hd_eq.symm
    rw [← heq_fin]
    exact hfin ⟨(diffTriples4 S T.reverse).card, hcard5⟩
  refine ⟨hd5, ?_, ?_⟩
  · convert hc.1.trans (by rw [conjugateNetwork_def, htab.2, hvec])
  · convert hc.2.trans (by rw [conjugateNetwork_def, htab.2, hvec])

end Theorem2CounterexampleAndDistributionFour

section Section5_4_1_DynamicSortingBraids

/-- Computable unlinkedness predicate for `m : Fin 64` as a DSB signature on `S : List (Fin 3)`. -/
def isUnlinkedDsbBit4 (S : List (Fin 3)) (m : Fin 64) : Bool :=
  let τ := fun idx : ℕ ↦ if h : idx < 6 then bitSig6 m ⟨idx, h⟩ else .pos
  decide (∀ p : Fin 4, ∀ q : Fin 4, p < q →
    τ (fcNat4 S p q) = τ (fcNat4 S (Fin.rev q) (Fin.rev p)))

/-- Computable `milnorThreeWeight` of the unlinked DSB `D(S, bitSig6 m)` on `4` strands. -/
def dsbWeightBit4 (S : List (Fin 3)) (m : Fin 64) : ℕ :=
  let τ := fun idx : ℕ ↦ if h : idx < 6 then bitSig6 m ⟨idx, h⟩ else .pos
  ((diffTriples4 S S.reverse).filter fun t ↦
    let s1 := τ (fcNat4 S t.1.1 t.1.2.1)
    let s2 := τ (fcNat4 S t.1.1 t.1.2.2)
    let s3 := τ (fcNat4 S t.1.2.1 t.1.2.2)
    (s1 = .pos ∧ s2 = .neg ∧ s3 = .pos) ∨ (s1 = .neg ∧ s2 = .pos ∧ s3 = .neg)).card

/-- Computable count of nontrivial unlinked DSB signatures on `S`. -/
def dsbNontrivCount4 (S : List (Fin 3)) : ℕ :=
  (Finset.univ.filter fun m : Fin 64 ↦
    isUnlinkedDsbBit4 S m = true ∧ dsbWeightBit4 S m ≠ 0).card

/-- Computable total sum of `milnorThreeWeight` across all unlinked DSB signatures on `S`. -/
def dsbWeightSum4 (S : List (Fin 3)) : ℕ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin 64 ↦ isUnlinkedDsbBit4 S m = true),
    dsbWeightBit4 S m

private lemma dsb_bit_bridge {S : List (Fin 3)} (hS : IsSortingNetwork 4 S)
    (hS6 : S.length = 6) :
    let e : (Fin S.length → Sign) ≃ Fin 64 :=
      (Equiv.arrowCongr (finCongr hS6) (Equiv.refl Sign)).trans bitSig6Equiv.symm
    ∀ σ : Fin S.length → Sign,
      (IsUnlinked (dsbPureBraid (n := 4) S hS σ) ↔ isUnlinkedDsbBit4 S (e σ) = true) ∧
      (IsUnlinked (dsbPureBraid (n := 4) S hS σ) →
        milnorThreeWeight (dsbPureBraid (n := 4) S hS σ) = dsbWeightBit4 S (e σ)) := by
  intro e σ
  have hbit : ∀ k : Fin S.length,
      (if h : k.1 < 6 then bitSig6 (e σ) ⟨k.1, h⟩ else .pos) = σ k := by
    intro k
    have hk6 : k.1 < 6 := by have := k.2; omega
    simp only [hk6, ↓reduceDIte]
    change bitSig6Equiv (bitSig6Equiv.symm
      ((Equiv.arrowCongr (finCongr hS6) (Equiv.refl Sign)) σ)) ⟨k.1, hk6⟩ = σ k
    rw [bitSig6Equiv.apply_symm_apply]
    simp
  have hunl_iff : IsUnlinked (dsbPureBraid (n := 4) S hS σ) ↔
      isUnlinkedDsbBit4 S (e σ) = true := by
    rw [isUnlinked_dsbPureBraid_iff (n := 4), isUnlinkedDsbBit4, decide_eq_true_eq]
    refine forall_congr' fun p ↦ forall_congr' fun q ↦ forall_congr' fun hpq ↦ ?_
    have e1 := val_firstCrossing_eq_fcNat4 hS p q hpq
    have e2 := val_firstCrossing_eq_fcNat4 hS (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hpq)
    simp only [← e1, ← e2, hbit]
  refine ⟨hunl_iff, fun hunl ↦ ?_⟩
  rw [milnorThreeWeight_dsbPureBraid_of_isUnlinked (n := 4) S hS σ hunl, dsbWeightBit4]
  congr 1
  rw [diffTriples_eq_diffTriples4 hS (isSortingNetwork_conjugateNetwork hS), conjugateNetwork_def]
  ext t
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ ↦ ?_
  have e1 := val_firstCrossing_eq_fcNat4 hS t.1.1 t.1.2.1 t.2.1
  have e2 := val_firstCrossing_eq_fcNat4 hS t.1.1 t.1.2.2 (t.2.1.trans t.2.2)
  have e3 := val_firstCrossing_eq_fcNat4 hS t.1.2.1 t.1.2.2 t.2.2
  simp only [← e1, ← e2, ← e3, hbit]

private lemma dsb_summary_bridge {S : List (Fin 3)} (hS : IsSortingNetwork 4 S) :
    (Finset.univ.filter fun σ : Fin S.length → Sign ↦
      IsUnlinked (dsbPureBraid (n := 4) S hS σ) ∧
        milnorThreeWeight (dsbPureBraid (n := 4) S hS σ) ≠ 0).card = dsbNontrivCount4 S ∧
    (∑ σ ∈ Finset.univ.filter (fun σ : Fin S.length → Sign ↦
        IsUnlinked (dsbPureBraid (n := 4) S hS σ)),
      milnorThreeWeight (dsbPureBraid (n := 4) S hS σ)) = dsbWeightSum4 S ∧
    ((∀ m : Fin 64, isUnlinkedDsbBit4 S m = true →
        dsbWeightBit4 S m ≠ 0 → dsbWeightBit4 S m = 2) →
      ∀ σ : Fin S.length → Sign, IsUnlinked (dsbPureBraid (n := 4) S hS σ) →
        milnorThreeWeight (dsbPureBraid (n := 4) S hS σ) ≠ 0 →
        milnorThreeWeight (dsbPureBraid (n := 4) S hS σ) = 2) := by
  have hS6 : S.length = 6 := by
    have h := hS; rw [IsSortingNetwork_def] at h; exact h.1
  let e : (Fin S.length → Sign) ≃ Fin 64 :=
    (Equiv.arrowCongr (finCongr hS6) (Equiv.refl Sign)).trans bitSig6Equiv.symm
  have hb := dsb_bit_bridge hS hS6
  refine ⟨?_, ?_, ?_⟩
  · rw [dsbNontrivCount4]
    refine Finset.card_bij (fun σ _ ↦ e σ) ?_ ?_ ?_
    · intro σ hσ
      rcases (Finset.mem_filter.mp hσ).2 with ⟨hunl, hw⟩
      rw [(hb σ).2 hunl] at hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hb σ).1.mp hunl, hw⟩
    · intro a _ b _ h; exact e.injective h
    · intro m hm
      rcases (Finset.mem_filter.mp hm).2 with ⟨hunl_m, hw_m⟩
      refine ⟨e.symm m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply m⟩
      · exact (hb (e.symm m)).1.mpr (by rwa [e.apply_symm_apply])
      · rw [(hb (e.symm m)).2 ((hb (e.symm m)).1.mpr (by rwa [e.apply_symm_apply])),
          e.apply_symm_apply]
        exact hw_m
  · rw [dsbWeightSum4]
    refine Finset.sum_bij (fun σ _ ↦ e σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hb σ).1.mp (Finset.mem_filter.mp hσ).2⟩
    · intro a _ b _ h; exact e.injective h
    · intro m hm
      refine ⟨e.symm m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply m⟩
      exact (hb (e.symm m)).1.mpr (by rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hm).2)
    · intro σ hσ
      exact (hb σ).2 (Finset.mem_filter.mp hσ).2
  · intro hall σ hunl hw
    rw [(hb σ).2 hunl] at hw ⊢
    exact hall (e σ) ((hb σ).1.mp hunl) hw

/-- **Section 5.4.1 (`S_0` DSB statistics)**: on `S_0 = 123121`, `0` of the `16` unlinked DSB
signatures are nontrivial and the expected `milnorThreeWeight` is `0`. -/
theorem dsb_stats_net4_S0 :
    (Finset.univ.filter fun σ : Fin net4_S0.length → Sign ↦
      IsUnlinked (dsbPureBraid (n := 4) net4_S0 isSortingNetwork_net4_S0 σ) ∧
        milnorThreeWeight (dsbPureBraid (n := 4) net4_S0 isSortingNetwork_net4_S0 σ) ≠ 0).card =
      0 ∧
    ((∑ σ ∈ Finset.univ.filter (fun σ : Fin net4_S0.length → Sign ↦
        IsUnlinked (dsbPureBraid (n := 4) net4_S0 isSortingNetwork_net4_S0 σ)),
      (milnorThreeWeight
        (dsbPureBraid (n := 4) net4_S0 isSortingNetwork_net4_S0 σ) : ℚ)) / 16 = 0) := by
  rcases dsb_summary_bridge isSortingNetwork_net4_S0 with ⟨hc, hs, _⟩
  have h1 : dsbNontrivCount4 net4_S0 = 0 := by decide
  have h2 : dsbWeightSum4 net4_S0 = 0 := by decide
  refine ⟨by convert hc.trans h1, ?_⟩
  have hcast : (∑ σ ∈ Finset.univ.filter (fun σ : Fin net4_S0.length → Sign ↦
      IsUnlinked (dsbPureBraid (n := 4) net4_S0 isSortingNetwork_net4_S0 σ)),
      (milnorThreeWeight (dsbPureBraid (n := 4) net4_S0 isSortingNetwork_net4_S0 σ) : ℚ)) =
      ((dsbWeightSum4 net4_S0 : ℕ) : ℚ) := by
    rw [← hs]; push_cast; rfl
  rw [hcast, h2]; norm_num

/-- **Section 5.4.1 (`S_1` DSB statistics)**: on `S_1 = 123212`, `4` of the `16` unlinked DSB
signatures are nontrivial, every nontrivial unlinked DSB has `milnorThreeWeight = 2`, and the
expected `milnorThreeWeight` over all `16` unlinked DSBs is `1 / 2`. -/
theorem dsb_stats_net4_S1 :
    (Finset.univ.filter fun σ : Fin net4_S1.length → Sign ↦
      IsUnlinked (dsbPureBraid (n := 4) net4_S1 isSortingNetwork_net4_S1 σ) ∧
        milnorThreeWeight (dsbPureBraid (n := 4) net4_S1 isSortingNetwork_net4_S1 σ) ≠ 0).card =
      4 ∧
    (∀ σ : Fin net4_S1.length → Sign,
      IsUnlinked (dsbPureBraid (n := 4) net4_S1 isSortingNetwork_net4_S1 σ) →
      milnorThreeWeight (dsbPureBraid (n := 4) net4_S1 isSortingNetwork_net4_S1 σ) ≠ 0 →
      milnorThreeWeight (dsbPureBraid (n := 4) net4_S1 isSortingNetwork_net4_S1 σ) = 2) ∧
    ((∑ σ ∈ Finset.univ.filter (fun σ : Fin net4_S1.length → Sign ↦
        IsUnlinked (dsbPureBraid (n := 4) net4_S1 isSortingNetwork_net4_S1 σ)),
      (milnorThreeWeight
        (dsbPureBraid (n := 4) net4_S1 isSortingNetwork_net4_S1 σ) : ℚ)) / 16 = 1 / 2) := by
  rcases dsb_summary_bridge isSortingNetwork_net4_S1 with ⟨hc, hs, hw2⟩
  have h1 : dsbNontrivCount4 net4_S1 = 4 := by decide
  have h2 : dsbWeightSum4 net4_S1 = 8 := by decide
  have h3 : ∀ m : Fin 64, isUnlinkedDsbBit4 net4_S1 m = true →
      dsbWeightBit4 net4_S1 m ≠ 0 → dsbWeightBit4 net4_S1 m = 2 := by decide
  refine ⟨by convert hc.trans h1, hw2 h3, ?_⟩
  have hcast : (∑ σ ∈ Finset.univ.filter (fun σ : Fin net4_S1.length → Sign ↦
      IsUnlinked (dsbPureBraid (n := 4) net4_S1 isSortingNetwork_net4_S1 σ)),
      (milnorThreeWeight (dsbPureBraid (n := 4) net4_S1 isSortingNetwork_net4_S1 σ) : ℚ)) =
      ((dsbWeightSum4 net4_S1 : ℕ) : ℚ) := by
    rw [← hs]; push_cast; rfl
  rw [hcast, h2]; norm_num

/-- **Section 5.4.1 (`S_2 = 132312` DSB statistics)**: on `S_2 = 132312`, `8` of the `16` unlinked
DSB signatures are nontrivial, every nontrivial unlinked DSB has `milnorThreeWeight = 2`, and the
expected `milnorThreeWeight` over all `16` unlinked DSBs is `1`. -/
theorem dsb_stats_net4_S2 :
    (Finset.univ.filter fun σ : Fin net4_S2.length → Sign ↦
      IsUnlinked (dsbPureBraid (n := 4) net4_S2 isSortingNetwork_net4_S2 σ) ∧
        milnorThreeWeight (dsbPureBraid (n := 4) net4_S2 isSortingNetwork_net4_S2 σ) ≠ 0).card =
      8 ∧
    (∀ σ : Fin net4_S2.length → Sign,
      IsUnlinked (dsbPureBraid (n := 4) net4_S2 isSortingNetwork_net4_S2 σ) →
      milnorThreeWeight (dsbPureBraid (n := 4) net4_S2 isSortingNetwork_net4_S2 σ) ≠ 0 →
      milnorThreeWeight (dsbPureBraid (n := 4) net4_S2 isSortingNetwork_net4_S2 σ) = 2) ∧
    ((∑ σ ∈ Finset.univ.filter (fun σ : Fin net4_S2.length → Sign ↦
        IsUnlinked (dsbPureBraid (n := 4) net4_S2 isSortingNetwork_net4_S2 σ)),
      (milnorThreeWeight
        (dsbPureBraid (n := 4) net4_S2 isSortingNetwork_net4_S2 σ) : ℚ)) / 16 = 1) := by
  rcases dsb_summary_bridge isSortingNetwork_net4_S2 with ⟨hc, hs, hw2⟩
  have h1 : dsbNontrivCount4 net4_S2 = 8 := by decide
  have h2 : dsbWeightSum4 net4_S2 = 16 := by decide
  have h3 : ∀ m : Fin 64, isUnlinkedDsbBit4 net4_S2 m = true →
      dsbWeightBit4 net4_S2 m ≠ 0 → dsbWeightBit4 net4_S2 m = 2 := by decide
  refine ⟨by convert hc.trans h1, hw2 h3, ?_⟩
  have hcast : (∑ σ ∈ Finset.univ.filter (fun σ : Fin net4_S2.length → Sign ↦
      IsUnlinked (dsbPureBraid (n := 4) net4_S2 isSortingNetwork_net4_S2 σ)),
      (milnorThreeWeight (dsbPureBraid (n := 4) net4_S2 isSortingNetwork_net4_S2 σ) : ℚ)) =
      ((dsbWeightSum4 net4_S2 : ℕ) : ℚ) := by
    rw [← hs]; push_cast; rfl
  rw [hcast, h2]; norm_num

/-- **Section 5.4.1 (`S_3 = 132132` DSB statistics)**: on `S_3 = 132132`, `8` of the `16` unlinked
DSB signatures are nontrivial, every nontrivial unlinked DSB has `milnorThreeWeight = 2`, and the
expected `milnorThreeWeight` over all `16` unlinked DSBs is `1`. -/
theorem dsb_stats_net4_S3 :
    (Finset.univ.filter fun σ : Fin net4_S3.length → Sign ↦
      IsUnlinked (dsbPureBraid (n := 4) net4_S3 isSortingNetwork_net4_S3 σ) ∧
        milnorThreeWeight (dsbPureBraid (n := 4) net4_S3 isSortingNetwork_net4_S3 σ) ≠ 0).card =
      8 ∧
    (∀ σ : Fin net4_S3.length → Sign,
      IsUnlinked (dsbPureBraid (n := 4) net4_S3 isSortingNetwork_net4_S3 σ) →
      milnorThreeWeight (dsbPureBraid (n := 4) net4_S3 isSortingNetwork_net4_S3 σ) ≠ 0 →
      milnorThreeWeight (dsbPureBraid (n := 4) net4_S3 isSortingNetwork_net4_S3 σ) = 2) ∧
    ((∑ σ ∈ Finset.univ.filter (fun σ : Fin net4_S3.length → Sign ↦
        IsUnlinked (dsbPureBraid (n := 4) net4_S3 isSortingNetwork_net4_S3 σ)),
      (milnorThreeWeight
        (dsbPureBraid (n := 4) net4_S3 isSortingNetwork_net4_S3 σ) : ℚ)) / 16 = 1) := by
  rcases dsb_summary_bridge isSortingNetwork_net4_S3 with ⟨hc, hs, hw2⟩
  have h1 : dsbNontrivCount4 net4_S3 = 8 := by decide
  have h2 : dsbWeightSum4 net4_S3 = 16 := by decide
  have h3 : ∀ m : Fin 64, isUnlinkedDsbBit4 net4_S3 m = true →
      dsbWeightBit4 net4_S3 m ≠ 0 → dsbWeightBit4 net4_S3 m = 2 := by decide
  refine ⟨by convert hc.trans h1, hw2 h3, ?_⟩
  have hcast : (∑ σ ∈ Finset.univ.filter (fun σ : Fin net4_S3.length → Sign ↦
      IsUnlinked (dsbPureBraid (n := 4) net4_S3 isSortingNetwork_net4_S3 σ)),
      (milnorThreeWeight (dsbPureBraid (n := 4) net4_S3 isSortingNetwork_net4_S3 σ) : ℚ)) =
      ((dsbWeightSum4 net4_S3 : ℕ) : ℚ) := by
    rw [← hs]; push_cast; rfl
  rw [hcast, h2]; norm_num

/-- **Figure 12 Erratum & Symmetry Law (`Sorting_involve_July.tex:852-862`, Section 5.4.1)**:
1. `dsbPureBraid net4_S3 _ sig4_witness` (`D(S_3, (+-++-+))`) is **not** unlinked
   (`|lk(0, 1)| = 1`), because on `S_3 = 132132` step `0` crosses `(0, 1)` with `+` while step `1`
   crosses `(2, 3)` with `-`.
2. Every unlinked DSB on `net4_S3` satisfies the reversal symmetry
   `|μ_3(0, 1, 2)| = |μ_3(1, 2, 3)|` and `|μ_3(0, 1, 3)| = |μ_3(0, 2, 3)|`, so **no** unlinked DSB
   on `net4_S3` can have `|μ_3(0, 1, 2)| = 1`, `|μ_3(0, 2, 3)| = 1`, and `milnorThreeWeight = 2`
   (in fact any unlinked DSB with `|μ_3(0, 1, 2)| = |μ_3(0, 2, 3)| = 1` would have weight `4`,
   contradicting `milnorThreeWeight ≤ 2`). -/
theorem fig12_dsb_net4_S3_erratum :
    let hS := isSortingNetwork_net4_S3
    (linkingNumber (dsbPureBraid (n := 4) net4_S3 hS sig4_witness) 0 1 (by decide)).natAbs = 1 ∧
    ¬ IsUnlinked (dsbPureBraid (n := 4) net4_S3 hS sig4_witness) ∧
    (∀ σ : Fin 6 → Sign, IsUnlinked (dsbPureBraid (n := 4) net4_S3 hS σ) →
      (milnorThree (dsbPureBraid (n := 4) net4_S3 hS σ) 0 1 2
        (by decide) (by decide)).natAbs =
      (milnorThree (dsbPureBraid (n := 4) net4_S3 hS σ) 1 2 3
        (by decide) (by decide)).natAbs ∧
      (milnorThree (dsbPureBraid (n := 4) net4_S3 hS σ) 0 1 3
        (by decide) (by decide)).natAbs =
      (milnorThree (dsbPureBraid (n := 4) net4_S3 hS σ) 0 2 3
        (by decide) (by decide)).natAbs) ∧
    ¬ ∃ σ : Fin 6 → Sign, IsUnlinked (dsbPureBraid (n := 4) net4_S3 hS σ) ∧
      (milnorThree (dsbPureBraid (n := 4) net4_S3 hS σ) 0 1 2
        (by decide) (by decide)).natAbs = 1 ∧
      (milnorThree (dsbPureBraid (n := 4) net4_S3 hS σ) 0 2 3
        (by decide) (by decide)).natAbs = 1 := by
  intro hS
  have hf01 : firstCrossing hS 0 1 (by decide) = 0 :=
    Fin.ext ((val_firstCrossing_eq_fcNat4 hS 0 1 (by decide)).trans (by decide))
  have hf23 : firstCrossing hS 2 3 (by decide) = 1 :=
    Fin.ext ((val_firstCrossing_eq_fcNat4 hS 2 3 (by decide)).trans (by decide))
  have hf03 : firstCrossing hS 0 3 (by decide) = 2 :=
    Fin.ext ((val_firstCrossing_eq_fcNat4 hS 0 3 (by decide)).trans (by decide))
  have hf13 : firstCrossing hS 1 3 (by decide) = 3 :=
    Fin.ext ((val_firstCrossing_eq_fcNat4 hS 1 3 (by decide)).trans (by decide))
  have hf02 : firstCrossing hS 0 2 (by decide) = 4 :=
    Fin.ext ((val_firstCrossing_eq_fcNat4 hS 0 2 (by decide)).trans (by decide))
  have hf12 : firstCrossing hS 1 2 (by decide) = 5 :=
    Fin.ext ((val_firstCrossing_eq_fcNat4 hS 1 2 (by decide)).trans (by decide))
  have hlk1 : (linkingNumber (dsbPureBraid (n := 4) net4_S3 hS sig4_witness)
      0 1 (by decide)).natAbs = 1 := by
    refine abs_linkingNumber_dsbPureBraid_eq_one_of_ne (n := 4) net4_S3 hS sig4_witness
      (0 : Fin 4) (1 : Fin 4) (by decide) ?_
    have hr1 : Fin.rev (1 : Fin 4) = 2 := rfl
    have hr0 : Fin.rev (0 : Fin 4) = 3 := rfl
    simp only [hr1, hr0, hf01, hf23]
    decide
  have hnot_unl : ¬ IsUnlinked (dsbPureBraid (n := 4) net4_S3 hS sig4_witness) := by
    intro hunl
    have h0 := hunl 0 1 (by decide)
    rw [h0] at hlk1; simp at hlk1
  have hmem012 : (⟨(0, 1, 2), ⟨by decide, by decide⟩⟩ : OrderedTriple 4) ∈
      diffTriples hS (isSortingNetwork_conjugateNetwork hS) := by
    rw [diffTriples_eq_diffTriples4]; decide
  have hmem123 : (⟨(1, 2, 3), ⟨by decide, by decide⟩⟩ : OrderedTriple 4) ∈
      diffTriples hS (isSortingNetwork_conjugateNetwork hS) := by
    rw [diffTriples_eq_diffTriples4]; decide
  have hmem013 : (⟨(0, 1, 3), ⟨by decide, by decide⟩⟩ : OrderedTriple 4) ∈
      diffTriples hS (isSortingNetwork_conjugateNetwork hS) := by
    rw [diffTriples_eq_diffTriples4]; decide
  have hmem023 : (⟨(0, 2, 3), ⟨by decide, by decide⟩⟩ : OrderedTriple 4) ∈
      diffTriples hS (isSortingNetwork_conjugateNetwork hS) := by
    rw [diffTriples_eq_diffTriples4]; decide
  have hsymm : ∀ σ : Fin 6 → Sign, IsUnlinked (dsbPureBraid (n := 4) net4_S3 hS σ) →
      (milnorThree (dsbPureBraid (n := 4) net4_S3 hS σ) 0 1 2
        (by decide) (by decide)).natAbs =
      (milnorThree (dsbPureBraid (n := 4) net4_S3 hS σ) 1 2 3
        (by decide) (by decide)).natAbs ∧
      (milnorThree (dsbPureBraid (n := 4) net4_S3 hS σ) 0 1 3
        (by decide) (by decide)).natAbs =
      (milnorThree (dsbPureBraid (n := 4) net4_S3 hS σ) 0 2 3
        (by decide) (by decide)).natAbs := by
    intro σ hunl
    have hunl' := (isUnlinked_dsbPureBraid_iff (n := 4) net4_S3 hS σ).mp hunl
    have hs01 := hunl' (0 : Fin 4) (1 : Fin 4) (by decide)
    have hs02 := hunl' (0 : Fin 4) (2 : Fin 4) (by decide)
    have hr0 : Fin.rev (0 : Fin 4) = 3 := rfl
    have hr1 : Fin.rev (1 : Fin 4) = 2 := rfl
    have hr2 : Fin.rev (2 : Fin 4) = 1 := rfl
    simp only [hr0, hr1, hr2, hf01, hf23, hf02, hf13] at hs01 hs02
    have m012 := natAbs_milnorThree_dsbPureBraid_of_isUnlinked (n := 4) net4_S3 hS σ hunl
      (0 : Fin 4) (1 : Fin 4) (2 : Fin 4) (by decide) (by decide)
    have m123 := natAbs_milnorThree_dsbPureBraid_of_isUnlinked (n := 4) net4_S3 hS σ hunl
      (1 : Fin 4) (2 : Fin 4) (3 : Fin 4) (by decide) (by decide)
    have m013 := natAbs_milnorThree_dsbPureBraid_of_isUnlinked (n := 4) net4_S3 hS σ hunl
      (0 : Fin 4) (1 : Fin 4) (3 : Fin 4) (by decide) (by decide)
    have m023 := natAbs_milnorThree_dsbPureBraid_of_isUnlinked (n := 4) net4_S3 hS σ hunl
      (0 : Fin 4) (2 : Fin 4) (3 : Fin 4) (by decide) (by decide)
    dsimp only at m012 m123 m013 m023
    rw [m012, m123, m013, m023]
    simp only [hmem012, hmem123, hmem013, hmem023, true_and, hf01, hf02, hf03, hf12, hf13, hf23]
    rw [← hs01, ← hs02]
    cases σ 0 <;> cases σ 2 <;> cases σ 4 <;> cases σ 5 <;> decide
  refine ⟨hlk1, hnot_unl, hsymm, ?_⟩
  rintro ⟨σ, hunl, h012, h023⟩
  have hs01 := ((isUnlinked_dsbPureBraid_iff (n := 4) net4_S3 hS σ).mp hunl)
    (0 : Fin 4) (1 : Fin 4) (by decide)
  have hs02 := ((isUnlinked_dsbPureBraid_iff (n := 4) net4_S3 hS σ).mp hunl)
    (0 : Fin 4) (2 : Fin 4) (by decide)
  have hr0 : Fin.rev (0 : Fin 4) = 3 := rfl
  have hr1 : Fin.rev (1 : Fin 4) = 2 := rfl
  have hr2 : Fin.rev (2 : Fin 4) = 1 := rfl
  simp only [hr0, hr1, hr2, hf01, hf23, hf02, hf13] at hs01 hs02
  have m012 := natAbs_milnorThree_dsbPureBraid_of_isUnlinked (n := 4) net4_S3 hS σ hunl
    (0 : Fin 4) (1 : Fin 4) (2 : Fin 4) (by decide) (by decide)
  have m023 := natAbs_milnorThree_dsbPureBraid_of_isUnlinked (n := 4) net4_S3 hS σ hunl
    (0 : Fin 4) (2 : Fin 4) (3 : Fin 4) (by decide) (by decide)
  dsimp only at m012 m023
  rw [m012] at h012; rw [m023] at h023
  simp only [hmem012, hmem023, true_and, hf01, hf02, hf03, hf12, hf23] at h012 h023
  rw [← hs01] at h023
  cases h_0 : σ 0 <;> cases h_2 : σ 2 <;> cases h_4 : σ 4 <;> cases h_5 : σ 5 <;>
    simp only [h_0, h_2, h_4, h_5] at h012 h023 <;> revert h012 h023 <;> decide

/-- Repaired unlinked DSB witness `(+, +, +, -, -, +)` on `S_3 = 132132` (corresponding to
`(+, -, +, +, -, +)` in lexicographic pair order) realizing `|μ_3(0, 1, 2)| = |μ_3(1, 2, 3)| = 1`
and `milnorThreeWeight = 2`. -/
def sig4_S3_012_123 : Fin 6 → Sign := ![.pos, .pos, .pos, .neg, .neg, .pos]

/-- Repaired unlinked DSB witness `(+, +, -, +, +, -)` on `S_3 = 132132` realizing
`|μ_3(0, 1, 3)| = |μ_3(0, 2, 3)| = 1` and `milnorThreeWeight = 2`. -/
def sig4_S3_013_023 : Fin 6 → Sign := ![.pos, .pos, .neg, .pos, .pos, .neg]

theorem isUnlinked_and_milnorThree_dsb_net4_S3_repaired :
    let hS := isSortingNetwork_net4_S3
    IsUnlinked (dsbPureBraid (n := 4) net4_S3 hS sig4_S3_012_123) ∧
    (milnorThree (dsbPureBraid (n := 4) net4_S3 hS sig4_S3_012_123) 0 1 2
      (by decide) (by decide)).natAbs = 1 ∧
    (milnorThree (dsbPureBraid (n := 4) net4_S3 hS sig4_S3_012_123) 1 2 3
      (by decide) (by decide)).natAbs = 1 ∧
    IsUnlinked (dsbPureBraid (n := 4) net4_S3 hS sig4_S3_013_023) ∧
    (milnorThree (dsbPureBraid (n := 4) net4_S3 hS sig4_S3_013_023) 0 1 3
      (by decide) (by decide)).natAbs = 1 ∧
    (milnorThree (dsbPureBraid (n := 4) net4_S3 hS sig4_S3_013_023) 0 2 3
      (by decide) (by decide)).natAbs = 1 := by
  intro hS
  have hf01 : firstCrossing hS 0 1 (by decide) = 0 :=
    Fin.ext ((val_firstCrossing_eq_fcNat4 hS 0 1 (by decide)).trans (by decide))
  have hf23 : firstCrossing hS 2 3 (by decide) = 1 :=
    Fin.ext ((val_firstCrossing_eq_fcNat4 hS 2 3 (by decide)).trans (by decide))
  have hf03 : firstCrossing hS 0 3 (by decide) = 2 :=
    Fin.ext ((val_firstCrossing_eq_fcNat4 hS 0 3 (by decide)).trans (by decide))
  have hf13 : firstCrossing hS 1 3 (by decide) = 3 :=
    Fin.ext ((val_firstCrossing_eq_fcNat4 hS 1 3 (by decide)).trans (by decide))
  have hf02 : firstCrossing hS 0 2 (by decide) = 4 :=
    Fin.ext ((val_firstCrossing_eq_fcNat4 hS 0 2 (by decide)).trans (by decide))
  have hf12 : firstCrossing hS 1 2 (by decide) = 5 :=
    Fin.ext ((val_firstCrossing_eq_fcNat4 hS 1 2 (by decide)).trans (by decide))
  have hr0 : Fin.rev (0 : Fin 4) = 3 := rfl
  have hr1 : Fin.rev (1 : Fin 4) = 2 := rfl
  have hr2 : Fin.rev (2 : Fin 4) = 1 := rfl
  have hr3 : Fin.rev (3 : Fin 4) = 0 := rfl
  have hunl1 : IsUnlinked (dsbPureBraid (n := 4) net4_S3 hS sig4_S3_012_123) := by
    rw [isUnlinked_dsbPureBraid_iff]
    intro p q hpq
    fin_cases p <;> fin_cases q <;>
      first
      | exact absurd hpq (by decide)
      | simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hr0, hr1, hr2, hr3,
          hf01, hf02, hf03, hf12, hf13, hf23, sig4_S3_012_123]
    all_goals rfl
  have hunl2 : IsUnlinked (dsbPureBraid (n := 4) net4_S3 hS sig4_S3_013_023) := by
    rw [isUnlinked_dsbPureBraid_iff]
    intro p q hpq
    fin_cases p <;> fin_cases q <;>
      first
      | exact absurd hpq (by decide)
      | simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hr0, hr1, hr2, hr3,
          hf01, hf02, hf03, hf12, hf13, hf23, sig4_S3_013_023]
    all_goals rfl
  have hmem012 : (⟨(0, 1, 2), ⟨by decide, by decide⟩⟩ : OrderedTriple 4) ∈
      diffTriples hS (isSortingNetwork_conjugateNetwork hS) := by
    rw [diffTriples_eq_diffTriples4]; decide
  have hmem123 : (⟨(1, 2, 3), ⟨by decide, by decide⟩⟩ : OrderedTriple 4) ∈
      diffTriples hS (isSortingNetwork_conjugateNetwork hS) := by
    rw [diffTriples_eq_diffTriples4]; decide
  have hmem013 : (⟨(0, 1, 3), ⟨by decide, by decide⟩⟩ : OrderedTriple 4) ∈
      diffTriples hS (isSortingNetwork_conjugateNetwork hS) := by
    rw [diffTriples_eq_diffTriples4]; decide
  have hmem023 : (⟨(0, 2, 3), ⟨by decide, by decide⟩⟩ : OrderedTriple 4) ∈
      diffTriples hS (isSortingNetwork_conjugateNetwork hS) := by
    rw [diffTriples_eq_diffTriples4]; decide
  refine ⟨hunl1, ?_, ?_, hunl2, ?_, ?_⟩
  · have m := natAbs_milnorThree_dsbPureBraid_of_isUnlinked (n := 4) net4_S3 hS sig4_S3_012_123
      hunl1 (0 : Fin 4) (1 : Fin 4) (2 : Fin 4) (by decide) (by decide)
    dsimp only at m; rw [m]
    simp [hmem012, hf01, hf02, hf12, sig4_S3_012_123]
  · have m := natAbs_milnorThree_dsbPureBraid_of_isUnlinked (n := 4) net4_S3 hS sig4_S3_012_123
      hunl1 (1 : Fin 4) (2 : Fin 4) (3 : Fin 4) (by decide) (by decide)
    dsimp only at m; rw [m]
    simp [hmem123, hf12, hf13, hf23, sig4_S3_012_123]
  · have m := natAbs_milnorThree_dsbPureBraid_of_isUnlinked (n := 4) net4_S3 hS sig4_S3_013_023
      hunl2 (0 : Fin 4) (1 : Fin 4) (3 : Fin 4) (by decide) (by decide)
    dsimp only at m; rw [m]
    simp [hmem013, hf01, hf03, hf13, sig4_S3_013_023]
  · have m := natAbs_milnorThree_dsbPureBraid_of_isUnlinked (n := 4) net4_S3 hS sig4_S3_013_023
      hunl2 (0 : Fin 4) (2 : Fin 4) (3 : Fin 4) (by decide) (by decide)
    dsimp only at m; rw [m]
    simp [hmem023, hf02, hf03, hf23, sig4_S3_013_023]

/-- **Overall Expected `milnorThreeWeight` across `sort(4)` (Section 5.4.1)**:
averaging over all `16` sorting networks in `sort(4)` (`256` pairwise-unlinked dynamic sorting
braids in total), the expected third-order Milnor L1 weight equals **`5 / 8`**. -/
theorem expected_milnorThreeWeight_unlinked_dsb_sort4 :
    (∑ S : sort4Finset,
      (∑ σ ∈ Finset.univ.filter (fun σ : Fin S.1.length → Sign ↦
          IsUnlinked (dsbPureBraid (n := 4) S.1 ((mem_sort4Finset_iff S.1).mp S.2) σ)),
        (milnorThreeWeight
          (dsbPureBraid (n := 4) S.1 ((mem_sort4Finset_iff S.1).mp S.2) σ) : ℚ)) / 16) /
    (sort4Finset.card : ℚ) = 5 / 8 := by
  have hsum_nat : (∑ S : sort4Finset,
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin S.1.length → Sign ↦
          IsUnlinked (dsbPureBraid (n := 4) S.1 ((mem_sort4Finset_iff S.1).mp S.2) σ)),
        milnorThreeWeight
          (dsbPureBraid (n := 4) S.1 ((mem_sort4Finset_iff S.1).mp S.2) σ)) =
      ∑ S ∈ sort4Finset, dsbWeightSum4 S := by
    rw [Finset.univ_eq_attach]
    refine Finset.sum_bij (fun S _ ↦ S.1) ?_ ?_ ?_ ?_
    · intro S _; exact S.2
    · intro a _ b _ h; exact Subtype.ext h
    · intro S hS; exact ⟨⟨S, hS⟩, Finset.mem_attach _ _, rfl⟩
    · intro S _; exact (dsb_summary_bridge ((mem_sort4Finset_iff S.1).mp S.2)).2.1
  have htot160 : ∑ S ∈ sort4Finset, dsbWeightSum4 S = 160 := by decide
  rw [card_sort4Finset]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  have hcast : (∑ S : sort4Finset,
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin S.1.length → Sign ↦
          IsUnlinked (dsbPureBraid (n := 4) S.1 ((mem_sort4Finset_iff S.1).mp S.2) σ)),
        (milnorThreeWeight
          (dsbPureBraid (n := 4) S.1 ((mem_sort4Finset_iff S.1).mp S.2) σ) : ℚ)) =
      ((∑ S ∈ sort4Finset, dsbWeightSum4 S : ℕ) : ℚ) := by
    rw [← hsum_nat]; push_cast; rfl
  rw [hcast, htot160]
  norm_num

end Section5_4_1_DynamicSortingBraids

end Papers.arxiv_2104_12715
