module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therrar Kadri, Mohammad El-Hindi, "On the
   Structure of the Generalized Group of Units", arXiv:2101.00103,
   https://arxiv.org/abs/2101.00103. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_00103.PrattTree

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Worked Pratt-Tree Example `p = 269` (`U^k(ℤ_{269^α})`) and Figure 1

This module formalizes the worked example `p = 269` (`U^k(ℤ_{269^α})`) and Figure 1 from Section 5
of Therrar Kadri and Mohammad El-Hindi, *On the Structure of the Generalized Group of Units*
(`arXiv:2101.00103v1`), under standard Lean axioms.

We compute the explicit Lucas–Pratt tree `prattTree 269`, verify its four branching levels,
prime set `{2, 3, 5, 11, 67, 269}`, and five ascending Pratt prime chains, derive the step-by-step
and full-tree decompositions of `U^i(ℤ_{269})`, obtain the complete cyclic decompositions and
exact triviality threshold `α + 5 ≤ k` for `U^k(ℤ_{269^α})`, and verify the exact figure
discrepancies in `uk.eps` and `pt.eps` (Figure 1).

## Main declarations

* `prime_269`, `prattTree_269`, `prattTree_269_level_one` through `prattTree_269_chains`,
  `isPrattChain_prattTree_269_longest`: explicit Lucas–Pratt tree of `269`, its levels, and chains.
* `generalizedUnits_zmod_268_ringEquiv` through `generalizedUnits_zmod_five_step_ringEquiv`:
  level-by-level Pratt-tree reductions of `U^i(ℤ_{269})`.
* `generalizedUnits_one_zmod_269_ringEquiv` through `generalizedUnits_zmod_269_ringEquiv_one`,
  `generalizedUnits_zmod_269_fig_tree_ringEquiv`: explicit decompositions of `U^i(ℤ_{269})` and
  the full Figure 1(a) leaf decomposition.
* `generalizedUnits_zmod_269_pow_of_gt_five`, `generalizedUnits_zmod_269_pow_of_gt_five_explicit`,
  `generalizedUnits_zmod_269_pow_diag_of_five_le`,
  `subsingleton_generalizedUnits_zmod_269_pow_iff`: complete decompositions and triviality
  threshold for `U^k(ℤ_{269^α})`.
* `not_five_dvd_67_sub_one_and_not_mem_levelPrimes_two`,
  `not_nonempty_generalizedUnits_one_zmod_five_ringEquiv_zero_zmod_two`,
  `not_nonempty_generalizedUnits_two_zmod_five_ringEquiv_one_zmod_two`,
  `not_nonempty_generalizedUnits_three_zmod_269_sq_step_one`: counterexamples to the misprinted
  labels in Figure 1 (`pt.eps` and `uk.eps`).

## Source correspondence

* Section 5, Steps 1–4 & decompositions (`phk8.tex`, lines 1333–1489): `prime_269`,
  `prattTree_269` through `subsingleton_generalizedUnits_zmod_269_pow_iff`.
* Section 5, Figure 1 (`phk8.tex`, lines 1520–1536; `uk.eps` and `pt.eps`):
  `generalizedUnits_zmod_269_fig_tree_ringEquiv`,
  `not_five_dvd_67_sub_one_and_not_mem_levelPrimes_two`,
  `not_nonempty_generalizedUnits_one_zmod_five_ringEquiv_zero_zmod_two`,
  `not_nonempty_generalizedUnits_two_zmod_five_ringEquiv_one_zmod_two`,
  `not_nonempty_generalizedUnits_three_zmod_269_sq_step_one`.

## Formalization Notes

* Section 5, Figure 1(b) (`pt.eps`): under node `67`, the middle child is printed as `5` (with
  child `2`) rather than `3` (as in Step 2 of `phk8.tex` and `U^{k-2}(ℤ_3)` in `uk.eps`); `5` does
  not divide `67 - 1 = 66` (`not_five_dvd_67_sub_one_and_not_mem_levelPrimes_two`).
* Section 5, Figure 1(a) (`uk.eps`): (1) the root `U^k(ℤ_{269^α})` branches directly into
  `U^{k-1}(ℤ_{2^2})` and `U^{k-1}(ℤ_{67})`, which matches the `α = 1` modulus `ℤ_{269}`
  (`generalizedUnits_zmod_269_step_one_ringEquiv`) rather than `ℤ_{269^2}`
  (`not_nonempty_generalizedUnits_three_zmod_269_sq_step_one`); (2) the bottom-right leaf under
  `U^{k-3}(ℤ_5)` is printed as `U^{k-4}(ℤ_2)` rather than `U^{k-4}(ℤ_{2^2})` (matching
  `phk8.tex` line 1481, whereas `U^{k-3}(ℤ_5) ≃+* U^{k-4}(ℤ_2)` fails at `k = 4` and `k = 5`).
-/

public section

universe u

namespace Papers.arxiv_2101_00103

/-! ### Explicit Lucas–Pratt tree of `p = 269` -/

/-- `269` is prime. -/
theorem prime_269 : Nat.Prime 269 := by norm_num

private lemma prime_67 : Nat.Prime 67 := by norm_num
private lemma prime_11 : Nat.Prime 11 := by norm_num
private lemma prime_5 : Nat.Prime 5 := by norm_num

private lemma primeFactorsList_eq_of_prod {n : ℕ} {l : List ℕ} (hprod : l.prod = n)
    (hprime : ∀ p ∈ l, p.Prime) (hsorted : l.Pairwise (· ≤ ·)) :
    n.primeFactorsList = l :=
  (Nat.primeFactorsList_unique hprod hprime).symm.eq_of_pairwise
    (fun _ _ _ _ ↦ le_antisymm) (Nat.primeFactorsList_sorted n).pairwise hsorted

private lemma primeFactorsList_four : (4 : ℕ).primeFactorsList = [2, 2] :=
  primeFactorsList_eq_of_prod (by norm_num) (by decide) (by decide)

private lemma primeFactorsList_ten : (10 : ℕ).primeFactorsList = [2, 5] :=
  primeFactorsList_eq_of_prod (by norm_num) (by decide) (by decide)

private lemma primeFactorsList_sixtySix : (66 : ℕ).primeFactorsList = [2, 3, 11] :=
  primeFactorsList_eq_of_prod (by norm_num) (by decide) (by decide)

private lemma primeFactorsList_268 : (268 : ℕ).primeFactorsList = [2, 2, 67] :=
  primeFactorsList_eq_of_prod (by norm_num) (by decide) (by decide)

private lemma prattTree_3 : prattTree 3 = .node 3 [(1, .node 2 [])] := by
  rw [prattTree_of_two_lt (by norm_num), show (3 - 1 : ℕ) = 2 by norm_num,
    Nat.primeFactorsList_prime Nat.prime_two]
  simp [Nat.Prime.factorization_self Nat.prime_two]

private lemma prattTree_5 : prattTree 5 = .node 5 [(2, .node 2 [])] := by
  rw [prattTree_of_two_lt (by norm_num), show (5 - 1 : ℕ) = 4 by norm_num, primeFactorsList_four]
  simp [← Nat.primeFactorsList_count_eq, primeFactorsList_four]

private lemma prattTree_11 :
    prattTree 11 = .node 11 [(1, .node 2 []), (1, .node 5 [(2, .node 2 [])])] := by
  rw [prattTree_of_two_lt (by norm_num), show (11 - 1 : ℕ) = 10 by norm_num, primeFactorsList_ten]
  simp [← Nat.primeFactorsList_count_eq, primeFactorsList_ten, prattTree_5]

private lemma prattTree_67 : prattTree 67 = .node 67
    [(1, .node 2 []), (1, .node 3 [(1, .node 2 [])]),
     (1, .node 11 [(1, .node 2 []), (1, .node 5 [(2, .node 2 [])])])] := by
  rw [prattTree_of_two_lt (by norm_num), show (67 - 1 : ℕ) = 66 by norm_num,
    primeFactorsList_sixtySix]
  simp [← Nat.primeFactorsList_count_eq, primeFactorsList_sixtySix, prattTree_3, prattTree_11]

/-- Explicit Lucas–Pratt tree of `269` encoding the recursive prime-power steps for `269`. -/
theorem prattTree_269 : prattTree 269 = .node 269
    [(2, .node 2 []),
     (1, .node 67 [(1, .node 2 []), (1, .node 3 [(1, .node 2 [])]),
       (1, .node 11 [(1, .node 2 []), (1, .node 5 [(2, .node 2 [])])])])] := by
  rw [prattTree_of_two_lt (by norm_num), show (269 - 1 : ℕ) = 268 by norm_num, primeFactorsList_268]
  simp [← Nat.primeFactorsList_count_eq, primeFactorsList_268, prattTree_67]

/-- First level of `prattTree 269`: `[2, 67]`. -/
theorem prattTree_269_level_one : (prattTree 269).levelPrimes 1 = [2, 67] := by
  rw [prattTree_269]; decide

/-- Second level of `prattTree 269`: `[2, 3, 11]`. -/
theorem prattTree_269_level_two : (prattTree 269).levelPrimes 2 = [2, 3, 11] := by
  rw [prattTree_269]; decide

/-- Grouped second level of `prattTree 269`: `[[2, 3, 11]]`. -/
theorem prattTree_269_level_two_groups : (prattTree 269).levelGroups 2 = [[2, 3, 11]] := by
  rw [prattTree_269]; decide

/-- Witness refuting the misprinted child `5` under `67` in Figure 1(b) (`pt.eps`): `5` does not
divide `67 - 1 = 66`, `5` is absent from level `2` of `prattTree 269`, and `3` lies in level `2`. -/
theorem not_five_dvd_67_sub_one_and_not_mem_levelPrimes_two :
    ¬ (5 ∣ 67 - 1) ∧ 5 ∉ (prattTree 269).levelPrimes 2 ∧ 3 ∈ (prattTree 269).levelPrimes 2 := by
  rw [prattTree_269_level_two]
  decide

/-- Grouped third level of `prattTree 269`: `[[2], [2, 5]]` (written `(2; 2, 5)`). -/
theorem prattTree_269_level_three_groups : (prattTree 269).levelGroups 3 = [[2], [2, 5]] := by
  rw [prattTree_269]; decide

/-- Third-level prime list of `prattTree 269`: `[2, 2, 5]`. -/
theorem prattTree_269_level_three : (prattTree 269).levelPrimes 3 = [2, 2, 5] := by
  rw [prattTree_269]; decide

/-- Last non-empty level (level 4) of `prattTree 269`: `[2]`. -/
theorem prattTree_269_level_four : (prattTree 269).levelPrimes 4 = [2] := by
  rw [prattTree_269]; decide

/-- Level 5 of `prattTree 269` is empty and the tree has depth `4`. -/
theorem prattTree_269_level_five_and_depth :
    (prattTree 269).levelPrimes 5 = [] ∧ (prattTree 269).depth = 4 := by
  rw [prattTree_269]; decide

/-- Prime set of `prattTree 269`: `{2, 3, 5, 11, 67, 269}`. -/
theorem primeSet_prattTree_269 : (prattTree 269).primeSet = {2, 3, 5, 11, 67, 269} := by
  rw [prattTree_269]; decide

/-- All five ascending Pratt prime chains of `prattTree 269`:
`[2, 269]`, `[2, 67, 269]`, `[2, 3, 67, 269]`, `[2, 11, 67, 269]`, and `[2, 5, 11, 67, 269]`. -/
theorem prattTree_269_chains : (prattTree 269).chains =
    [[2, 269], [2, 67, 269], [2, 3, 67, 269], [2, 11, 67, 269], [2, 5, 11, 67, 269]] := by
  rw [prattTree_269]; decide

/-- The maximal chain `[2, 5, 11, 67, 269]` in `prattTree 269` is a valid `IsPrattChain`. -/
theorem isPrattChain_prattTree_269_longest : IsPrattChain [2, 5, 11, 67, 269] :=
  (isPrattChain_of_mem_chains_prattTree prime_269 (by rw [prattTree_269_chains]; decide)).1

/-! ### Level-by-level reductions and Figure 1(a) tree of `U^k(ℤ_{269})` -/

private def dropLeftZeroRing {A B : Type*} [Semiring A] [Semiring B] [Subsingleton A] :
    A × B ≃+* B := RingEquiv.prodComm.trans (RingEquiv.prodZeroRing B A).symm

/-- First-level factorization (`269 - 1 = 268 = 2^2 * 67`):
`U^i(ZMod 268) ≃+* U^i(ZMod (2 ^ 2)) × U^i(ZMod 67)`. -/
theorem generalizedUnits_zmod_268_ringEquiv (i : ℕ) :
    Nonempty (GeneralizedUnits i (ZMod 268) ≃+*
      GeneralizedUnits i (ZMod (2 ^ 2)) × GeneralizedUnits i (ZMod 67)) := by
  obtain ⟨eCongr⟩ := generalizedUnits_congr_ringEquiv i
    (ZMod.ringEquivCongr (by norm_num : 268 = 2 ^ 2 * 67))
  exact ⟨eCongr.trans (generalizedUnits_zmod_mul_of_coprime i
    (by decide : Nat.Coprime (2 ^ 2) 67)).some⟩

/-- First-level odd-prime reduction: for `i ≥ 1`,
`U^i(ZMod 269) ≃+* U^{i - 1}(ZMod (2 ^ 2)) × U^{i - 1}(ZMod 67)`. -/
theorem generalizedUnits_zmod_269_step_one_ringEquiv {i : ℕ} (hi : 1 ≤ i) :
    Nonempty (GeneralizedUnits i (ZMod 269) ≃+*
      GeneralizedUnits (i - 1) (ZMod (2 ^ 2)) × GeneralizedUnits (i - 1) (ZMod 67)) :=
  ⟨(generalizedUnits_zmod_odd_prime_ringEquiv prime_269 (by omega) hi).some.trans
    (generalizedUnits_zmod_268_ringEquiv (i - 1)).some⟩

/-- Second-level reduction (`67 - 1 = 66 = 2 * 3 * 11`): for `1 ≤ i`,
`U^i(ZMod 67) ≃+* U^{i - 1}(ZMod 2) × U^{i - 1}(ZMod 3) × U^{i - 1}(ZMod 11)`. -/
theorem generalizedUnits_zmod_67_ringEquiv {i : ℕ} (hi : 1 ≤ i) :
    Nonempty (GeneralizedUnits i (ZMod 67) ≃+*
      GeneralizedUnits (i - 1) (ZMod 2) × GeneralizedUnits (i - 1) (ZMod 3) ×
        GeneralizedUnits (i - 1) (ZMod 11)) := by
  obtain ⟨e67⟩ := generalizedUnits_zmod_odd_prime_ringEquiv prime_67 (by omega) hi
  have h66 : ZMod (67 - 1) ≃+* ZMod 2 × ZMod 3 × ZMod 11 :=
    (ZMod.ringEquivCongr (by norm_num : 67 - 1 = 2 * (3 * 11))).trans
      (ZMod.chineseRemainder (by decide : Nat.Coprime 2 (3 * 11)) |>.trans
        ((RingEquiv.refl _).prodCongr (ZMod.chineseRemainder (by decide : Nat.Coprime 3 11))))
  obtain ⟨eCongr⟩ := generalizedUnits_congr_ringEquiv (i - 1) h66
  obtain ⟨eProd1⟩ := generalizedUnits_prod_ringEquiv (i - 1) (ZMod 2) (ZMod 3 × ZMod 11)
  obtain ⟨eProd2⟩ := generalizedUnits_prod_ringEquiv (i - 1) (ZMod 3) (ZMod 11)
  exact ⟨e67.trans (eCongr.trans (eProd1.trans ((RingEquiv.refl _).prodCongr eProd2)))⟩

/-- Third-level reduction at `3` (`3 - 1 = 2`): for `2 ≤ i`,
`U^{i - 1}(ZMod 3) ≃+* U^{i - 2}(ZMod 2)`. -/
theorem generalizedUnits_zmod_three_step_ringEquiv {i : ℕ} (hi : 2 ≤ i) :
    Nonempty (GeneralizedUnits (i - 1) (ZMod 3) ≃+* GeneralizedUnits (i - 2) (ZMod 2)) :=
  ⟨(generalizedUnits_zmod_odd_prime_ringEquiv Nat.prime_three (by omega)
      (k := i - 1) (by omega)).some.trans
    (generalizedUnitsCongrIdx (by omega : i - 1 - 1 = i - 2) (ZMod 2))⟩

/-- Third-level reduction at `11` (`11 - 1 = 2 * 5`): for `2 ≤ i`,
`U^{i - 1}(ZMod 11) ≃+* U^{i - 2}(ZMod 2) × U^{i - 2}(ZMod 5)`. -/
theorem generalizedUnits_zmod_eleven_step_ringEquiv {i : ℕ} (hi : 2 ≤ i) :
    Nonempty (GeneralizedUnits (i - 1) (ZMod 11) ≃+*
      GeneralizedUnits (i - 2) (ZMod 2) × GeneralizedUnits (i - 2) (ZMod 5)) := by
  obtain ⟨e11⟩ :=
    generalizedUnits_zmod_odd_prime_ringEquiv prime_11 (by omega) (k := i - 1) (by omega)
  have h10 : ZMod (11 - 1) ≃+* ZMod 2 × ZMod 5 :=
    (ZMod.ringEquivCongr (by norm_num : 11 - 1 = 2 * 5)).trans
      (ZMod.chineseRemainder (by decide : Nat.Coprime 2 5))
  obtain ⟨eCongr⟩ := generalizedUnits_congr_ringEquiv (i - 1 - 1) h10
  obtain ⟨eProd⟩ := generalizedUnits_prod_ringEquiv (i - 1 - 1) (ZMod 2) (ZMod 5)
  exact ⟨e11.trans (eCongr.trans (eProd.trans
    ((generalizedUnitsCongrIdx (by omega : i - 1 - 1 = i - 2) _).prodCongr
      (generalizedUnitsCongrIdx (by omega : i - 1 - 1 = i - 2) _))))⟩

/-- Fourth-level reduction at `5` (`5 - 1 = 2 ^ 2`): for `3 ≤ i`,
`U^{i - 2}(ZMod 5) ≃+* U^{i - 3}(ZMod (2 ^ 2))`. -/
theorem generalizedUnits_zmod_five_step_ringEquiv {i : ℕ} (hi : 3 ≤ i) :
    Nonempty (GeneralizedUnits (i - 2) (ZMod 5) ≃+* GeneralizedUnits (i - 3) (ZMod (2 ^ 2))) := by
  obtain ⟨e5⟩ :=
    generalizedUnits_zmod_odd_prime_ringEquiv prime_5 (by omega) (k := i - 2) (by omega)
  obtain ⟨e4⟩ := generalizedUnits_congr_ringEquiv (i - 3)
    (ZMod.ringEquivCongr (by norm_num : 5 - 1 = 2 ^ 2))
  exact ⟨e5.trans ((generalizedUnitsCongrIdx (by omega : i - 2 - 1 = i - 3) (ZMod (5 - 1))).trans
    e4)⟩

/-- Complete Figure 1(a) leaf decomposition of `U^k(ZMod 269)` for `k ≥ 4`:
`U^k(ZMod 269) ≃+* U^{k - 1}(ZMod (2 ^ 2)) × U^{k - 2}(ZMod 2) × U^{k - 3}(ZMod 2) ×
  U^{k - 3}(ZMod 2) × U^{k - 4}(ZMod (2 ^ 2))`. -/
theorem generalizedUnits_zmod_269_fig_tree_ringEquiv {k : ℕ} (hk : 4 ≤ k) :
    Nonempty (GeneralizedUnits k (ZMod 269) ≃+*
      GeneralizedUnits (k - 1) (ZMod (2 ^ 2)) ×
        GeneralizedUnits (k - 2) (ZMod 2) ×
        GeneralizedUnits (k - 3) (ZMod 2) ×
        GeneralizedUnits (k - 3) (ZMod 2) ×
        GeneralizedUnits (k - 4) (ZMod (2 ^ 2))) := by
  obtain ⟨e1⟩ := generalizedUnits_zmod_269_step_one_ringEquiv (i := k) (by omega)
  obtain ⟨e2⟩ := generalizedUnits_zmod_67_ringEquiv (i := k - 1) (by omega)
  obtain ⟨e3⟩ := generalizedUnits_zmod_three_step_ringEquiv (i := k - 1) (by omega)
  obtain ⟨e11⟩ := generalizedUnits_zmod_eleven_step_ringEquiv (i := k - 1) (by omega)
  obtain ⟨e5⟩ := generalizedUnits_zmod_five_step_ringEquiv (i := k - 1) (by omega)
  have h2 : k - 1 - 1 = k - 2 := by omega
  have h3 : k - 1 - 2 = k - 3 := by omega
  have h4 : k - 1 - 3 = k - 4 := by omega
  let e11' : GeneralizedUnits (k - 1 - 1) (ZMod 11) ≃+*
      GeneralizedUnits (k - 3) (ZMod 2) × GeneralizedUnits (k - 4) (ZMod (2 ^ 2)) :=
    e11.trans
      ((generalizedUnitsCongrIdx h3 (ZMod 2)).prodCongr
        (e5.trans (generalizedUnitsCongrIdx h4 (ZMod (2 ^ 2)))))
  let e67' : GeneralizedUnits (k - 1) (ZMod 67) ≃+*
      GeneralizedUnits (k - 2) (ZMod 2) ×
        GeneralizedUnits (k - 3) (ZMod 2) ×
        GeneralizedUnits (k - 3) (ZMod 2) ×
        GeneralizedUnits (k - 4) (ZMod (2 ^ 2)) :=
    e2.trans <| (generalizedUnitsCongrIdx h2 (ZMod 2)).prodCongr <|
      ((e3.trans (generalizedUnitsCongrIdx h3 (ZMod 2))).prodCongr e11')
  exact ⟨e1.trans ((RingEquiv.refl _).prodCongr e67')⟩

/-! ### Explicit decompositions of `U^i(ℤ_{269})` and `U^k(ℤ_{269^α})` -/

/-- Explicit decomposition at `i = 1`: `U^1(ZMod 269) ≃+* ZMod 4 × ZMod 67`. -/
theorem generalizedUnits_one_zmod_269_ringEquiv :
    Nonempty (GeneralizedUnits 1 (ZMod 269) ≃+* ZMod 4 × ZMod 67) :=
  ⟨(generalizedUnits_zmod_269_step_one_ringEquiv (i := 1) (le_refl 1)).some.trans
    ((generalizedUnitsZeroRingEquiv (ZMod 4)).prodCongr (generalizedUnitsZeroRingEquiv (ZMod 67)))⟩

/-- Explicit cyclic form at `i = 1`: `U^1(ZMod 269) ≃+* ZMod 268`. -/
theorem generalizedUnits_one_zmod_269_cyclic_ringEquiv :
    Nonempty (GeneralizedUnits 1 (ZMod 269) ≃+* ZMod 268) :=
  ⟨generalizedUnits_one_zmod_269_ringEquiv.some.trans
    ((ZMod.chineseRemainder (by decide : Nat.Coprime 4 67)).symm.trans
      (ZMod.ringEquivCongr (by norm_num : 4 * 67 = 268)))⟩

/-- Explicit decomposition at `i = 2`: `U^2(ZMod 269) ≃+* ZMod 2 × ZMod 2 × ZMod 3 × ZMod 11`. -/
theorem generalizedUnits_two_zmod_269_ringEquiv :
    Nonempty (GeneralizedUnits 2 (ZMod 269) ≃+* ZMod 2 × ZMod 2 × ZMod 3 × ZMod 11) := by
  obtain ⟨e1⟩ := generalizedUnits_zmod_269_step_one_ringEquiv (i := 2) (by omega)
  obtain ⟨e4⟩ := generalizedUnits_one_zmod_four_ringEquiv
  obtain ⟨e67⟩ := generalizedUnits_zmod_67_ringEquiv (i := 1) (le_refl 1)
  exact ⟨e1.trans (e4.prodCongr (e67.trans
    ((generalizedUnitsZeroRingEquiv (ZMod 2)).prodCongr
      ((generalizedUnitsZeroRingEquiv (ZMod 3)).prodCongr
        (generalizedUnitsZeroRingEquiv (ZMod 11))))))⟩

/-- Explicit decomposition at `i = 3`: `U^3(ZMod 269) ≃+* ZMod 2 × ZMod 2 × ZMod 5`. -/
theorem generalizedUnits_three_zmod_269_ringEquiv :
    Nonempty (GeneralizedUnits 3 (ZMod 269) ≃+* ZMod 2 × ZMod 2 × ZMod 5) := by
  obtain ⟨e1⟩ := generalizedUnits_zmod_269_step_one_ringEquiv (i := 3) (by omega)
  have _ := subsingleton_generalizedUnits_zmod_four (k := 2) (le_refl 2)
  obtain ⟨e67⟩ := generalizedUnits_zmod_67_ringEquiv (i := 2) (by omega)
  have _ := generalizedUnits_one_zmod_two_subsingleton
  obtain ⟨e3⟩ := generalizedUnits_zmod_three_step_ringEquiv (i := 2) (le_refl 2)
  obtain ⟨e11⟩ := generalizedUnits_zmod_eleven_step_ringEquiv (i := 2) (le_refl 2)
  let e67' := e67.trans (dropLeftZeroRing.trans
    ((e3.trans (generalizedUnitsZeroRingEquiv (ZMod 2))).prodCongr
      (e11.trans ((generalizedUnitsZeroRingEquiv (ZMod 2)).prodCongr
        (generalizedUnitsZeroRingEquiv (ZMod 5))))))
  exact ⟨e1.trans (dropLeftZeroRing.trans e67')⟩

/-- Explicit decomposition at `i = 4`: `U^4(ZMod 269) ≃+* ZMod 4`. -/
theorem generalizedUnits_four_zmod_269_ringEquiv :
    Nonempty (GeneralizedUnits 4 (ZMod 269) ≃+* ZMod 4) := by
  obtain ⟨e1⟩ := generalizedUnits_zmod_269_step_one_ringEquiv (i := 4) (by omega)
  have _ := subsingleton_generalizedUnits_zmod_four (k := 3) (by omega)
  obtain ⟨e67⟩ := generalizedUnits_zmod_67_ringEquiv (i := 3) (by omega)
  have _ := generalizedUnits_zmod_two_subsingleton (k := 2) (by omega)
  have _ := subsingleton_generalizedUnits_zmod_three (i := 2) (le_refl 2)
  obtain ⟨e11⟩ := generalizedUnits_zmod_eleven_step_ringEquiv (i := 3) (by omega)
  have _ := generalizedUnits_one_zmod_two_subsingleton
  obtain ⟨e5⟩ := generalizedUnits_zmod_five_step_ringEquiv (i := 3) (le_refl 3)
  let e11' := e11.trans (dropLeftZeroRing.trans (e5.trans (generalizedUnitsZeroRingEquiv (ZMod 4))))
  exact ⟨e1.trans (dropLeftZeroRing.trans (e67.trans
    (dropLeftZeroRing.trans (dropLeftZeroRing.trans e11'))))⟩

/-- Explicit decomposition at `i = 5`: `U^5(ZMod 269) ≃+* ZMod 2` (a boolean ring). -/
theorem generalizedUnits_five_zmod_269_ringEquiv :
    Nonempty (GeneralizedUnits 5 (ZMod 269) ≃+* ZMod 2) := by
  obtain ⟨e4⟩ := generalizedUnits_four_zmod_269_ringEquiv
  obtain ⟨eCongr⟩ := unitRing_congr_ringEquiv e4
  obtain ⟨eU4⟩ := generalizedUnits_one_zmod_four_ringEquiv
  exact ⟨(generalizedUnitsSuccRingEquiv 4 (ZMod 269)).trans (eCongr.trans eU4)⟩

/-- `U^5(ZMod 269)` is a boolean ring. -/
theorem isBooleanRing_generalizedUnits_five_zmod_269 :
    IsBooleanRing (GeneralizedUnits 5 (ZMod 269)) :=
  (isBooleanRing_congr generalizedUnits_five_zmod_269_ringEquiv.some).mpr isBooleanRing_zmod_two

/-- For all `i ≥ 6`, `U^i(ZMod 269)` is trivial (`Subsingleton`). -/
theorem subsingleton_generalizedUnits_zmod_269 {i : ℕ} (hi : 6 ≤ i) :
    Subsingleton (GeneralizedUnits i (ZMod 269)) :=
  subsingleton_generalizedUnits_of_isBooleanRing_of_lt (by omega : 5 < i)
    isBooleanRing_generalizedUnits_five_zmod_269

/-- For all `i ≥ 6`, `U^i(ZMod 269)` is ring-isomorphic to `ZMod 1`. -/
theorem generalizedUnits_zmod_269_ringEquiv_one {i : ℕ} (hi : 6 ≤ i) :
    Nonempty (GeneralizedUnits i (ZMod 269) ≃+* ZMod 1) := by
  have _ := subsingleton_generalizedUnits_zmod_269 hi
  exact ⟨ringEquivOfSubsingleton _ (ZMod 1)⟩

/-- Counterexample at `k = 4` showing that the bottom-right leaf of Figure 1(a) (`uk.eps`) cannot
be `U^{k - 4}(ZMod 2)` (`|U^1(ZMod 5)| = 4 ≠ 2 = |U^0(ZMod 2)|`). -/
theorem not_nonempty_generalizedUnits_one_zmod_five_ringEquiv_zero_zmod_two :
    ¬ Nonempty (GeneralizedUnits (4 - 3) (ZMod 5) ≃+* GeneralizedUnits (4 - 4) (ZMod 2)) := by
  rintro ⟨eBad⟩
  obtain ⟨e5⟩ := generalizedUnits_one_zmod_odd_prime_ringEquiv (p := 5) (by decide) (by omega)
  have hLHS : Nat.card (GeneralizedUnits (4 - 3) (ZMod 5)) = 4 := by
    change Nat.card (GeneralizedUnits 1 (ZMod 5)) = 4
    rw [Nat.card_congr e5.toEquiv, Nat.card_zmod]
  have hRHS : Nat.card (GeneralizedUnits (4 - 4) (ZMod 2)) = 2 := by
    change Nat.card (ZMod 2) = 2; rw [Nat.card_zmod]
  have hEq := Nat.card_congr eBad.toEquiv
  omega

/-- Counterexample at `k = 5` showing that the bottom-right leaf of Figure 1(a) (`uk.eps`) cannot
be `U^{k - 4}(ZMod 2)` (`|U^2(ZMod 5)| = 2 ≠ 1 = |U^1(ZMod 2)|`). -/
theorem not_nonempty_generalizedUnits_two_zmod_five_ringEquiv_one_zmod_two :
    ¬ Nonempty (GeneralizedUnits (5 - 3) (ZMod 5) ≃+* GeneralizedUnits (5 - 4) (ZMod 2)) := by
  rintro ⟨eBad⟩
  obtain ⟨e5⟩ := generalizedUnits_zmod_five_pow_pred (k := 2) (by omega)
  obtain ⟨eCongr⟩ := generalizedUnits_congr_ringEquiv 2
    (ZMod.ringEquivCongr (by norm_num : 5 ^ (2 - 1) = 5))
  have _ := generalizedUnits_one_zmod_two_subsingleton
  have hLHS : Nat.card (GeneralizedUnits (5 - 3) (ZMod 5)) = 2 := by
    change Nat.card (GeneralizedUnits 2 (ZMod 5)) = 2
    rw [Nat.card_congr (eCongr.symm.trans e5).toEquiv, Nat.card_zmod]
  have hRHS : Nat.card (GeneralizedUnits (5 - 4) (ZMod 2)) = 1 := by
    change Nat.card (GeneralizedUnits 1 (ZMod 2)) = 1; exact Nat.card_unique
  have hEq := Nat.card_congr eBad.toEquiv
  omega

/-- Counterexample at `k = 3, α = 2` showing that the single-level branch of Figure 1(a)
(`uk.eps`) matches `U^k(ZMod 269)` (`α = 1`) rather than `U^k(ZMod (269 ^ α))` for `α ≥ 2`
(`|U^3(ZMod (269 ^ 2))| = 2640 ≠ 20 = |U^2(ZMod (2 ^ 2)) × U^2(ZMod 67)|`). -/
theorem not_nonempty_generalizedUnits_three_zmod_269_sq_step_one :
    ¬ Nonempty (GeneralizedUnits 3 (ZMod (269 ^ 2)) ≃+*
      GeneralizedUnits (3 - 1) (ZMod (2 ^ 2)) × GeneralizedUnits (3 - 1) (ZMod 67)) := by
  rintro ⟨eBad⟩
  obtain ⟨eLt⟩ := generalizedUnits_zmod_odd_prime_pow_of_lt prime_269 (by omega)
    (α := 2) (k := 3) (by omega)
  obtain ⟨e3⟩ := generalizedUnits_three_zmod_269_ringEquiv
  obtain ⟨e2⟩ := generalizedUnits_two_zmod_269_ringEquiv
  obtain ⟨eStep⟩ := generalizedUnits_zmod_269_step_one_ringEquiv (i := 3) (by omega)
  let eFin : ((j : Fin 2) → GeneralizedUnits (3 - j.val) (ZMod 269)) ≃+*
      GeneralizedUnits 3 (ZMod 269) × GeneralizedUnits 2 (ZMod 269) :=
    ⟨⟨fun g ↦ (g 0, g 1),
      fun p j ↦ match j with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2,
      fun g ↦ by ext j; fin_cases j <;> rfl,
      fun ⟨_, _⟩ ↦ rfl⟩,
     fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hCard3 : Nat.card (GeneralizedUnits 3 (ZMod 269)) = 20 := by
    rw [Nat.card_congr e3.toEquiv, Nat.card_prod, Nat.card_prod]
    simp
  have hCard2 : Nat.card (GeneralizedUnits 2 (ZMod 269)) = 132 := by
    rw [Nat.card_congr e2.toEquiv, Nat.card_prod, Nat.card_prod, Nat.card_prod]
    simp
  have hLHS : Nat.card (GeneralizedUnits 3 (ZMod (269 ^ 2))) = 2640 := by
    rw [Nat.card_congr (eLt.trans eFin).toEquiv, Nat.card_prod, hCard3, hCard2]
  have hRHS : Nat.card (GeneralizedUnits (3 - 1) (ZMod (2 ^ 2)) ×
      GeneralizedUnits (3 - 1) (ZMod 67)) = 20 := by
    rw [← Nat.card_congr eStep.toEquiv, hCard3]
  have hEq := Nat.card_congr eBad.toEquiv
  omega

private noncomputable def finAddCongrPiRingEquiv {α₁ α₂ : ℕ} (h : α₁ = α₂) (G : ℕ → Type u)
    [∀ n, NonAssocSemiring (G n)] :
    ((j : Fin α₁) → G j.val) ≃+* ((j : Fin α₂) → G j.val) :=
  match α₁, α₂, h with | _, _, rfl => RingEquiv.refl _

private noncomputable def generalizedUnitsFinSplitTail {k t : ℕ} (ht : t ≤ k) (R : Type u)
    [CommRing R] :
    ((j : Fin k) → GeneralizedUnits (k - j.val) R) ≃+*
      ((j : Fin (k - t)) → GeneralizedUnits (k - j.val) R) ×
        ((j : Fin t) → GeneralizedUnits (t - j.val) R) :=
  let e1 := finAddCongrPiRingEquiv (by omega : k = (k - t) + t) (fun n ↦ GeneralizedUnits (k - n) R)
  let e2 : ((j : Fin ((k - t) + t)) → GeneralizedUnits (k - j.val) R) ≃+*
      ((j : Fin (k - t)) → GeneralizedUnits (k - j.val) R) ×
        ((j : Fin t) → GeneralizedUnits (k - ((k - t) + j.val)) R) :=
    ⟨⟨fun g ↦ (fun j ↦ g (Fin.castAdd t j), fun j ↦ g (Fin.natAdd (k - t) j)),
      fun p j ↦ Fin.addCases (fun i ↦ p.1 i) (fun i ↦ p.2 i) j,
      fun g ↦ by ext j; induction j using Fin.addCases <;> simp,
      fun ⟨_, _⟩ ↦ by ext i <;> simp⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  let e3 := RingEquiv.piCongrRight fun j : Fin t ↦
    generalizedUnitsCongrIdx (by omega : k - ((k - t) + j.val) = t - j.val) R
  e1.trans (e2.trans ((RingEquiv.refl _).prodCongr e3))

private noncomputable def generalizedUnitsFin5269Equiv :
    ((j : Fin 5) → GeneralizedUnits (5 - j.val) (ZMod 269)) ≃+*
      (ZMod 2 × ZMod 4 × (ZMod 2 × ZMod 2 × ZMod 5) ×
        (ZMod 2 × ZMod 2 × ZMod 3 × ZMod 11) × (ZMod 4 × ZMod 67)) :=
  let e0 := generalizedUnits_five_zmod_269_ringEquiv.some
  let e1 := generalizedUnits_four_zmod_269_ringEquiv.some
  let e2 := generalizedUnits_three_zmod_269_ringEquiv.some
  let e3 := generalizedUnits_two_zmod_269_ringEquiv.some
  let e4 := generalizedUnits_one_zmod_269_ringEquiv.some
  { toFun := fun g ↦ (e0 (g 0), e1 (g 1), e2 (g 2), e3 (g 3), e4 (g 4))
    invFun := fun ⟨x0, x1, x2, x3, x4⟩ j ↦ match j with
      | ⟨0, _⟩ => e0.symm x0 | ⟨1, _⟩ => e1.symm x1 | ⟨2, _⟩ => e2.symm x2
      | ⟨3, _⟩ => e3.symm x3 | ⟨4, _⟩ => e4.symm x4
    left_inv := fun g ↦ by ext j; fin_cases j <;> simp
    right_inv := fun ⟨_, _, _, _, _⟩ ↦ by simp
    map_mul' := fun _ _ ↦ by ext <;> simp [map_mul]
    map_add' := fun _ _ ↦ by ext <;> simp [map_add] }

private lemma subsingleton_pi_269 {m k : ℕ} (hm : m + 5 ≤ k) :
    Subsingleton ((j : Fin m) → GeneralizedUnits (k - j.val) (ZMod 269)) :=
  ⟨fun f g ↦ funext fun j ↦
    @Subsingleton.elim _ (subsingleton_generalizedUnits_zmod_269 (by omega)) (f j) (g j)⟩

/-- For `k ≥ 6` and `k < α`, `U^k(ZMod (269 ^ α))` decomposes via the five nontrivial iterates of
`U^i(ZMod 269)` into `(∏ j : Fin 5, U^{5 - j}(ZMod 269)) × ZMod (269 ^ (α - k))`. -/
theorem generalizedUnits_zmod_269_pow_of_gt_five {k α : ℕ} (hk : 6 ≤ k) (hα : k < α) :
    Nonempty (GeneralizedUnits k (ZMod (269 ^ α)) ≃+*
      (((j : Fin 5) → GeneralizedUnits (5 - j.val) (ZMod 269)) × ZMod (269 ^ (α - k)))) := by
  obtain ⟨eGt⟩ := generalizedUnits_zmod_odd_prime_pow_of_gt prime_269 (by omega) hα
  have _ := subsingleton_pi_269 (m := k - 5) (k := k) (by omega)
  let eSplit := (generalizedUnitsFinSplitTail (by omega : 5 ≤ k) (ZMod 269)).trans dropLeftZeroRing
  exact ⟨eGt.trans (eSplit.prodCongr (RingEquiv.refl _))⟩

/-- Explicit cyclic decomposition of `U^k(ZMod (269 ^ α))` for `6 ≤ k < α`:
`U^k(ZMod (269 ^ α)) ≃+* ℤ_2 × ℤ_4 × (ℤ_2 × ℤ_2 × ℤ_5) × (ℤ_2 × ℤ_2 × ℤ_3 × ℤ_{11}) ×
(ℤ_4 × ℤ_{67}) × ℤ_{269^{α - k}}`. -/
theorem generalizedUnits_zmod_269_pow_of_gt_five_explicit {k α : ℕ} (hk : 6 ≤ k) (hα : k < α) :
    Nonempty (GeneralizedUnits k (ZMod (269 ^ α)) ≃+*
      ((ZMod 2 × ZMod 4 × (ZMod 2 × ZMod 2 × ZMod 5) ×
        (ZMod 2 × ZMod 2 × ZMod 3 × ZMod 11) × (ZMod 4 × ZMod 67)) ×
          ZMod (269 ^ (α - k)))) := by
  obtain ⟨e⟩ := generalizedUnits_zmod_269_pow_of_gt_five hk hα
  exact ⟨e.trans (generalizedUnitsFin5269Equiv.prodCongr (RingEquiv.refl _))⟩

/-- Explicit cyclic decomposition of `U^k(ZMod (269 ^ k))` for `k ≥ 5`:
`U^k(ZMod (269 ^ k)) ≃+* ℤ_2 × ℤ_4 × (ℤ_2 × ℤ_2 × ℤ_5) × (ℤ_2 × ℤ_2 × ℤ_3 × ℤ_{11}) ×
(ℤ_4 × ℤ_{67})`. -/
theorem generalizedUnits_zmod_269_pow_diag_of_five_le {k : ℕ} (hk : 5 ≤ k) :
    Nonempty (GeneralizedUnits k (ZMod (269 ^ k)) ≃+*
      (ZMod 2 × ZMod 4 × (ZMod 2 × ZMod 2 × ZMod 5) ×
        (ZMod 2 × ZMod 2 × ZMod 3 × ZMod 11) × (ZMod 4 × ZMod 67))) := by
  obtain ⟨eDiag⟩ := generalizedUnits_zmod_odd_prime_pow_diag prime_269 (by omega) (k := k)
  have _ := subsingleton_pi_269 (m := k - 5) (k := k) (by omega)
  let eSplit := (generalizedUnitsFinSplitTail hk (ZMod 269)).trans dropLeftZeroRing
  exact ⟨eDiag.trans (eSplit.trans generalizedUnitsFin5269Equiv)⟩

/-- For `k ≥ α + 5`, `U^k(ZMod (269 ^ α))` is trivial (`Subsingleton`). -/
theorem subsingleton_generalizedUnits_zmod_269_pow_of_add_five_le {k α : ℕ} (hk : α + 5 ≤ k) :
    Subsingleton (GeneralizedUnits k (ZMod (269 ^ α))) := by
  obtain ⟨eLe⟩ := generalizedUnits_zmod_odd_prime_pow_of_le prime_269 (by omega) (by omega : α ≤ k)
  have _ := subsingleton_pi_269 hk
  exact eLe.toEquiv.subsingleton

/-- Exact triviality threshold for `U^k(ZMod (269 ^ α))` when `α ≥ 1`: `U^k(ZMod (269 ^ α))` is
trivial if and only if `α + 5 ≤ k`. -/
theorem subsingleton_generalizedUnits_zmod_269_pow_iff {k α : ℕ} (hα : 1 ≤ α) :
    Subsingleton (GeneralizedUnits k (ZMod (269 ^ α))) ↔ α + 5 ≤ k := by
  refine ⟨fun hSub ↦ ?_, subsingleton_generalizedUnits_zmod_269_pow_of_add_five_le⟩
  by_contra hlt
  rcases lt_or_ge k α with hkα | hαk
  · obtain ⟨e⟩ := generalizedUnits_zmod_odd_prime_pow_of_ge prime_269 (by omega) hkα.le
    have hPi : Subsingleton (ZMod (269 ^ (α - k))) :=
      ⟨fun x y ↦ congrArg Prod.snd (@Subsingleton.elim _ (e.toEquiv.subsingleton_congr.mp hSub)
        (0, x) (0, y))⟩
    rw [ZMod.subsingleton_iff] at hPi
    have hgt1 : 1 < 269 ^ (α - k) := Nat.one_lt_pow (by omega) (by omega)
    omega
  · obtain ⟨e⟩ := generalizedUnits_zmod_odd_prime_pow_of_le prime_269 (by omega) hαk
    have hSubPi := e.toEquiv.subsingleton_congr.mp hSub
    let jLast : Fin α := ⟨α - 1, by omega⟩
    have hSubLast : Subsingleton (GeneralizedUnits (k - (α - 1)) (ZMod 269)) := by
      classical
      refine ⟨fun x y ↦ ?_⟩
      let fx : (j : Fin α) → GeneralizedUnits (k - j.val) (ZMod 269) := fun j ↦
        if hj : j = jLast then hj ▸ x else 0
      let fy : (j : Fin α) → GeneralizedUnits (k - j.val) (ZMod 269) := fun j ↦
        if hj : j = jLast then hj ▸ y else 0
      simpa [fx, fy] using congr_fun (@Subsingleton.elim _ hSubPi fx fy) jLast
    have h5 := subsingleton_generalizedUnits_of_le (by omega : k - (α - 1) ≤ 5) hSubLast
    obtain ⟨e5⟩ := generalizedUnits_five_zmod_269_ringEquiv
    exact @false_of_nontrivial_of_subsingleton (ZMod 2) inferInstance
      (e5.toEquiv.subsingleton_congr.mp h5)

end Papers.arxiv_2101_00103
