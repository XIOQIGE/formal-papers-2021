module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami, and
   Sai Sandeep, "Conditional Dichotomy of Boolean Ordered Promise CSPs", lipics-icalp-2021-37,
   DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.37. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2021_37.PCSP
public import Papers.lipics_icalp_2021_37.Shapley
import Papers.lipics_icalp_2021_37.AdversarialPairs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adversarial 2-to-1 Minor (Section 5, Theorem 23)

This module formalizes Section 5 (Theorem 23) of Brakensiek, Guruswami, and Sandeep (ICALP 2021):
for every integer `n ≥ 2`, there exist monotone Boolean functions `f : (Fin (2 * n) → Bool) → Bool`
and `g : (Fin n → Bool) → Bool` such that `g = minorOf f (canonicalTwoToOne n)` (where
`canonicalTwoToOne n` maps `i ↦ ⌊i / 2⌋`, the 0-indexed version of `i ↦ ⌈i / 2⌉`), yet:
* `Φ_g(0) = Ω(1)` (specifically `Φ_g(0) ≥ 1 / 100` for `n ≥ 200`), and `Φ_g(j) = O(1 / n)` for
  every `j ≠ 0`;
* `Φ_f(2) = Ω(1)` (specifically `Φ_f(2) ≥ 1 / 10` for `n ≥ 200`), and `Φ_f(i) = O(1 / n)` for
  every `i ≠ 2`.
-/

namespace Papers.lipics_icalp_2021_37

open Finset Cslib.BitString MeasureTheory

public section

/-! ### Construction of `advG`, `advF0`, and `advF` -/

/-- Number of coordinates `j ≠ 0` where `x j = true`. -/
@[expose] def advTailWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin n => j.1 ≠ 0 ∧ x j = true).card

/-- Target monotone Boolean function `g : (Fin n → Bool) → Bool` of Section 5:
`1` if `∑_{j ≠ 0} x_j ≥ 51n/100`, `0` if `∑_{j ≠ 0} x_j ≤ 49n/100`, and `x 0` otherwise. -/
@[expose] def advG (n : ℕ) (x : Fin n → Bool) : Bool :=
  if 51 * n ≤ 100 * advTailWeight x then true
  else if 100 * advTailWeight x ≤ 49 * n then false
  else if h : 0 < n then x ⟨0, h⟩ else false

/-- Number of pairs `(y_{2k+1}, y_{2k+2})` equal to `(b, b)` for `k ∈ Fin (n - 1)`. -/
@[expose] def advPairCount (n : ℕ) (y : Fin (2 * n - 1) → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter fun k : Fin (n - 1) =>
    y ⟨2 * k.1 + 1, by omega⟩ = b ∧ y ⟨2 * k.1 + 2, by omega⟩ = b).card

/-- Closed-form realization of the 3-step partial monotone completion `f : {0, 1}^{2n-1} → {0, 1}`
from Section 5 (for `n ≥ 2`). -/
@[expose] def advF0 (n : ℕ) (hn : 2 ≤ n) (y : Fin (2 * n - 1) → Bool) : Bool :=
  if 49 * n < 100 * advPairCount n y true then
    if 100 * (n - 1 - advPairCount n y false) < 51 * n then y ⟨0, by omega⟩ else true
  else
    if 100 * (n - 1 - advPairCount n y false) < 51 * n then false else y ⟨1, by omega⟩

/-- Drop coordinate `1` from `y : Fin (2 * n) → Bool` to obtain a vector in `Fin (2 * n - 1) → Bool`
(mapping `0 ↦ 0` and `t ↦ t + 1` for `t ≥ 1`). -/
@[expose] def dropCoordOne (n : ℕ) (hn : 2 ≤ n) (y : Fin (2 * n) → Bool) :
    Fin (2 * n - 1) → Bool :=
  fun t => if t.1 = 0 then y ⟨0, by omega⟩ else y ⟨t.1 + 1, by omega⟩

/-- The `2n`-variable monotone Boolean function `f' : (Fin (2 * n) → Bool) → Bool` of Theorem 23,
obtained from `advF0` by inserting dummy coordinate `1`. -/
@[expose] def advF (n : ℕ) (hn : 2 ≤ n) (y : Fin (2 * n) → Bool) : Bool :=
  advF0 n hn (dropCoordOne n hn y)

/-! ### Monotonicity and Minor Identity -/

theorem monotone_advG (n : ℕ) : Monotone (advG n) := by
  intro x y hxy
  have hw : advTailWeight x ≤ advTailWeight y := by
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.1, Bool.eq_true_of_true_le (hj.2 ▸ hxy j)⟩
  unfold advG
  split_ifs
  all_goals
    (first | exact le_rfl | exact Bool.false_le _ | exact Bool.le_true _ | exact hxy _ | omega)

private lemma advPairCount_true_mono {n : ℕ} {x y : Fin (2 * n - 1) → Bool} (hxy : x ≤ y) :
    advPairCount n x true ≤ advPairCount n y true := by
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact ⟨Bool.eq_true_of_true_le (hk.1 ▸ hxy _), Bool.eq_true_of_true_le (hk.2 ▸ hxy _)⟩

private lemma advPairCount_false_anti {n : ℕ} {x y : Fin (2 * n - 1) → Bool} (hxy : x ≤ y) :
    advPairCount n y false ≤ advPairCount n x false := by
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact ⟨Bool.eq_false_of_le_false (hk.1 ▸ hxy _), Bool.eq_false_of_le_false (hk.2 ▸ hxy _)⟩

theorem monotone_advF0 (n : ℕ) (hn : 2 ≤ n) : Monotone (advF0 n hn) := by
  intro x y hxy
  have h1 := advPairCount_true_mono hxy
  have h0 := advPairCount_false_anti hxy
  unfold advF0
  split_ifs
  all_goals
    (first | exact le_rfl | exact Bool.false_le _ | exact Bool.le_true _ | exact hxy _ | omega)

theorem monotone_advF (n : ℕ) (hn : 2 ≤ n) : Monotone (advF n hn) := by
  intro x y hxy
  apply monotone_advF0 n hn
  intro t
  unfold dropCoordOne
  split_ifs <;> exact hxy _

theorem minorOf_advF_eq_advG (n : ℕ) (hn : 2 ≤ n) :
    minorOf (advF n hn) (canonicalTwoToOne n) = advG n := by
  funext x
  rw [minorOf_apply]
  unfold advF advF0 advG
  have hdrop_zero : dropCoordOne n hn (x ∘ canonicalTwoToOne n) ⟨0, by omega⟩ =
      x ⟨0, by omega⟩ := by
    simp only [dropCoordOne, Function.comp_apply, ↓reduceIte]
    congr 1; apply Fin.ext; rw [canonicalTwoToOne_val]; simp
  have hdrop_pair : ∀ k : Fin (n - 1),
      dropCoordOne n hn (x ∘ canonicalTwoToOne n) ⟨2 * k.1 + 1, by omega⟩ = x ⟨k.1 + 1, by omega⟩ ∧
      dropCoordOne n hn (x ∘ canonicalTwoToOne n) ⟨2 * k.1 + 2, by omega⟩ =
        x ⟨k.1 + 1, by omega⟩ := by
    intro k
    constructor
    · simp only [dropCoordOne, Function.comp_apply, show 2 * k.1 + 1 ≠ 0 by omega, ↓reduceIte]
      congr 1; apply Fin.ext; rw [canonicalTwoToOne_val]; dsimp; omega
    · simp only [dropCoordOne, Function.comp_apply, show 2 * k.1 + 2 ≠ 0 by omega, ↓reduceIte]
      congr 1; apply Fin.ext; rw [canonicalTwoToOne_val]; dsimp; omega
  have hm1 : advPairCount n (dropCoordOne n hn (x ∘ canonicalTwoToOne n)) true =
      advTailWeight x := by
    unfold advPairCount advTailWeight
    refine Finset.card_bij (fun k _ => (⟨k.1 + 1, by omega⟩ : Fin n)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdrop_pair k] at hk ⊢
      exact ⟨by omega, hk.1⟩
    · intro k₁ _ k₂ _ hEq
      exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1 - 1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdrop_pair]
      have hjEq : (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      rw [hjEq]
      exact ⟨hj.2, hj.2⟩
  have hm0 : n - 1 - advPairCount n (dropCoordOne n hn (x ∘ canonicalTwoToOne n)) false =
      advTailWeight x := by
    have hcomp : advPairCount n (dropCoordOne n hn (x ∘ canonicalTwoToOne n)) false +
        advPairCount n (dropCoordOne n hn (x ∘ canonicalTwoToOne n)) true = n - 1 := by
      unfold advPairCount
      have hdisj : Disjoint
          (Finset.univ.filter fun k : Fin (n - 1) =>
            dropCoordOne n hn (x ∘ canonicalTwoToOne n) ⟨2 * k.1 + 1, by omega⟩ = false ∧
            dropCoordOne n hn (x ∘ canonicalTwoToOne n) ⟨2 * k.1 + 2, by omega⟩ = false)
          (Finset.univ.filter fun k : Fin (n - 1) =>
            dropCoordOne n hn (x ∘ canonicalTwoToOne n) ⟨2 * k.1 + 1, by omega⟩ = true ∧
            dropCoordOne n hn (x ∘ canonicalTwoToOne n) ⟨2 * k.1 + 2, by omega⟩ = true) := by
        rw [Finset.disjoint_left]
        intro k hk0 hk1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk0 hk1
        rw [hk0.1] at hk1
        exact Bool.false_ne_true hk1.1
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : (Finset.univ.filter fun k : Fin (n - 1) =>
            dropCoordOne n hn (x ∘ canonicalTwoToOne n) ⟨2 * k.1 + 1, by omega⟩ = false ∧
            dropCoordOne n hn (x ∘ canonicalTwoToOne n) ⟨2 * k.1 + 2, by omega⟩ = false) ∪
          (Finset.univ.filter fun k : Fin (n - 1) =>
            dropCoordOne n hn (x ∘ canonicalTwoToOne n) ⟨2 * k.1 + 1, by omega⟩ = true ∧
            dropCoordOne n hn (x ∘ canonicalTwoToOne n) ⟨2 * k.1 + 2, by omega⟩ = true) =
          Finset.univ := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          hdrop_pair k]
        cases x ⟨k.1 + 1, by omega⟩ <;> simp
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    omega
  rw [hm1, hm0, hdrop_zero]
  split_ifs
  all_goals first | rfl | omega

/-! ### Shapley Values of `advG` -/

theorem shapleyValue_advG_zero_ge (n : ℕ) (hn : 200 ≤ n) :
    (1 : ℝ) / 100 ≤ shapleyValue (advG n) ⟨0, by omega⟩ := by
  rw [shapleyValue_eq_avg_levelDensity]
  let z0 : Fin n := ⟨0, by omega⟩
  let lo : ℕ := 49 * n / 100 + 1
  let hi : ℕ := (51 * n - 1) / 100
  have hdens_one : ∀ k : ℕ, lo ≤ k → k ≤ hi → levelDensity (advG n) z0 k = 1 := by
    intro k hk1 hk2
    have h49 : 49 * n < 100 * k := by omega
    have h51 : 100 * k < 51 * n := by omega
    rw [levelDensity_eq_div]
    have heq : (boundary (advG n) z0).filter (fun S : Finset (Fin n) => S.card = k) =
        (Finset.univ.erase z0).powersetCard k := by
      ext S
      simp only [Finset.mem_filter, mem_boundary_iff, Finset.mem_powersetCard,
        Finset.subset_iff, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨hz0, -, -⟩, hScard⟩
        exact ⟨fun j hj hEq => hz0 (hEq ▸ hj), hScard⟩
      · rintro ⟨hsub, hScard⟩
        have hz0 : z0 ∉ S := fun hmem => hsub hmem rfl
        refine ⟨⟨hz0, ?_, ?_⟩, hScard⟩
        · have hw : advTailWeight (indVec S) = k := by
            unfold advTailWeight
            have hfilt : (Finset.univ.filter fun j : Fin n => j.1 ≠ 0 ∧ indVec S j = true) = S := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, indVec_apply,
                decide_eq_true_eq]
              constructor
              · exact And.right
              · intro hj; exact ⟨fun h0 => hz0 ((Fin.ext h0 : j = z0) ▸ hj), hj⟩
            rw [hfilt, hScard]
          unfold advG
          rw [hw]
          simp [show ¬ (51 * n ≤ 100 * k) by omega, show ¬ (100 * k ≤ 49 * n) by omega,
            show 0 < n by omega, indVec_apply, hz0, z0]
        · have hw : advTailWeight (indVec (insert z0 S)) = k := by
            unfold advTailWeight
            have hfilt : (Finset.univ.filter fun j : Fin n =>
                j.1 ≠ 0 ∧ indVec (insert z0 S) j = true) = S := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, indVec_apply,
                decide_eq_true_eq, Finset.mem_insert]
              constructor
              · rintro ⟨hj0, rfl | hjS⟩
                · exact absurd rfl hj0
                · exact hjS
              · intro hjS; exact ⟨fun h0 => hz0 ((Fin.ext h0 : j = z0) ▸ hjS), Or.inr hjS⟩
            rw [hfilt, hScard]
          unfold advG
          rw [hw]
          simp [show ¬ (51 * n ≤ 100 * k) by omega, show ¬ (100 * k ≤ 49 * n) by omega,
            show 0 < n by omega, indVec_apply, z0]
    have hcard : ((Finset.univ.erase z0).powersetCard k).card = Nat.choose (n - 1) k := by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ z0),
        Finset.card_univ, Fintype.card_fin]
    have hpos_ch : (Nat.choose (n - 1) k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
    rw [heq, hcard, div_self hpos_ch]
  have hnn : ∀ k : ℕ, 0 ≤ levelDensity (advG n) z0 k := fun k => by
    rw [levelDensity_eq_div]; positivity
  let I : Finset ℕ := Finset.Icc lo hi
  have hI_sub : I ⊆ Finset.range n := by
    intro k hk; simp only [I, Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  have hsum_ge : (I.card : ℝ) ≤ ∑ k ∈ Finset.range n, levelDensity (advG n) z0 k := by
    calc (I.card : ℝ) = ∑ _k ∈ I, (1 : ℝ) := by simp
      _ = ∑ k ∈ I, levelDensity (advG n) z0 k :=
          Finset.sum_congr rfl fun k hk =>
            (hdens_one k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2).symm
      _ ≤ ∑ k ∈ Finset.range n, levelDensity (advG n) z0 k :=
          Finset.sum_le_sum_of_subset_of_nonneg hI_sub fun k _ _ => hnn k
  have hI_card : n ≤ 100 * I.card := by
    have hc : I.card = hi + 1 - lo := Nat.card_Icc lo hi
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 100) hn_pos]
  have hI_cardR : (n : ℝ) ≤ 100 * (I.card : ℝ) := by exact_mod_cast hI_card
  linarith

theorem shapleyValue_advG_pos_le (n : ℕ) (hn : 2 ≤ n) (j : Fin n) (hj : j.1 ≠ 0) :
    shapleyValue (advG n) j ≤ 1 / ((n : ℝ) - 1) := by
  have heq_other : ∀ k : Fin n, k.1 ≠ 0 → shapleyValue (advG n) k = shapleyValue (advG n) j := by
    intro k hk
    let τ : Equiv.Perm (Fin n) := Equiv.swap k j
    have hτ0 : τ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (fun h => hk (congrArg Fin.val h).symm)
        (fun h => hj (congrArg Fin.val h).symm)
    have hinv : (fun x => advG n (x ∘ τ)) = advG n := by
      funext x
      have hw : advTailWeight (x ∘ τ) = advTailWeight x := by
        unfold advTailWeight
        refine Finset.card_bij (fun a _ => τ a) ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at ha ⊢
          exact ⟨fun h0 =>
            ha.1 (congrArg Fin.val (τ.injective ((Fin.ext h0).trans hτ0.symm))), ha.2⟩
        · intro a₁ _ a₂ _ hEq; exact τ.injective hEq
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          refine ⟨τ.symm b, ?_, τ.apply_symm_apply b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
            Equiv.apply_symm_apply]
          refine ⟨fun h0 => ?_, hb.2⟩
          have hb0 : b = ⟨0, by omega⟩ := by
            have hEq : τ.symm b = ⟨0, by omega⟩ := Fin.ext h0
            have := congrArg τ hEq; simpa [hτ0] using this
          exact hb.1 (congrArg Fin.val hb0)
      have h0 : (x ∘ τ) ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by simp [hτ0]
      unfold advG
      rw [hw]
      split_ifs
      all_goals first | rfl | exact h0
    have hperm := shapleyValue_comp_perm (advG n) τ k
    rw [hinv] at hperm
    have hsymm : τ.symm k = j := by simp [τ]
    rw [hsymm] at hperm
    exact hperm
  let T : Finset (Fin n) := Finset.univ.erase ⟨0, by omega⟩
  have hT_card : (T.card : ℝ) = (n : ℝ) - 1 := by
    have hc : T.card = n - 1 := by simp [T, Finset.card_erase_of_mem]
    rw [hc, Nat.cast_sub (by omega)]; simp
  have hsum_le : ∑ k ∈ T, shapleyValue (advG n) k ≤ 1 := by
    calc ∑ k ∈ T, shapleyValue (advG n) k
        ≤ ∑ k : Fin n, shapleyValue (advG n) k :=
          Finset.sum_le_univ_sum_of_nonneg fun k => shapleyValue_nonneg _ k
      _ ≤ 1 := sum_shapleyValue_le_one (monotone_advG n)
  have hsum_eq : ∑ k ∈ T, shapleyValue (advG n) k = ((n : ℝ) - 1) * shapleyValue (advG n) j := by
    calc ∑ k ∈ T, shapleyValue (advG n) k
        = ∑ _k ∈ T, shapleyValue (advG n) j :=
          Finset.sum_congr rfl fun k hk =>
            heq_other k (fun h0 => (Finset.mem_erase.1 hk).1 (Fin.ext h0))
      _ = (T.card : ℝ) * shapleyValue (advG n) j := by simp
      _ = ((n : ℝ) - 1) * shapleyValue (advG n) j := by rw [hT_card]
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [le_div_iff₀ hpos, mul_comm]
  linarith

/-! ### Dummy-Coordinate Reduction from `advF` to `advF0` -/

private lemma shapleyValue_advF_eq (n : ℕ) (hn : 2 ≤ n) :
    shapleyValue (advF n hn) ⟨1, by omega⟩ = 0 ∧
    shapleyValue (advF n hn) ⟨0, by omega⟩ = shapleyValue (advF0 n hn) ⟨0, by omega⟩ ∧
    ∀ t : Fin (2 * n - 1), t.1 ≠ 0 →
      shapleyValue (advF n hn) ⟨t.1 + 1, by omega⟩ = shapleyValue (advF0 n hn) t := by
  let emb : Fin (2 * n - 1) ↪ Fin (2 * n) :=
    ⟨fun t => if t.1 = 0 then ⟨0, by omega⟩ else ⟨t.1 + 1, by omega⟩, by
      intro a b hEq
      apply Fin.ext
      dsimp at hEq
      split_ifs at hEq with ha hb <;>
        (have := congrArg Fin.val hEq; dsimp at this; omega)⟩
  have hdrop : ∀ y : Fin (2 * n) → Bool, dropCoordOne n hn y = y ∘ emb := fun y => by
    funext t
    change (if t.1 = 0 then y ⟨0, by omega⟩ else y ⟨t.1 + 1, by omega⟩) =
      y (if t.1 = 0 then ⟨0, by omega⟩ else ⟨t.1 + 1, by omega⟩)
    split_ifs <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [shapleyValue_eq_integral_pivotal]
    have h0 : ∀ p : ℝ, pivotalProb (advF n hn) ⟨1, by omega⟩ p = 0 := by
      intro p
      rw [pivotalProb_eq_bernoulliAverage]
      unfold bernoulliAverage
      apply Finset.sum_eq_zero
      intro y _
      have heq : dropCoordOne n hn (Function.update y ⟨1, by omega⟩ false) =
          dropCoordOne n hn (Function.update y ⟨1, by omega⟩ true) := by
        funext t; unfold dropCoordOne; split_ifs with ht0
        · simp [Function.update, Fin.ext_iff]
        · have hne : (⟨t.1 + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨1, by omega⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [Function.update, hne]
      simp [advF, heq]
    simp [h0]
  · rw [shapleyValue_eq_integral_pivotal, shapleyValue_eq_integral_pivotal]
    congr 1; funext p
    rw [pivotalProb_eq_bernoulliAverage, pivotalProb_eq_bernoulliAverage]
    have hrew : (fun y : Fin (2 * n) → Bool =>
        if advF n hn (Function.update y ⟨0, by omega⟩ false) = false ∧
            advF n hn (Function.update y ⟨0, by omega⟩ true) = true then (1 : ℝ) else 0) =
        (fun y : Fin (2 * n) → Bool =>
          (fun x : Fin (2 * n - 1) → Bool =>
            if advF0 n hn (Function.update x ⟨0, by omega⟩ false) = false ∧
                advF0 n hn (Function.update x ⟨0, by omega⟩ true) = true then (1 : ℝ) else 0)
            (y ∘ emb)) := by
      funext y
      have hupd (b : Bool) : dropCoordOne n hn (Function.update y ⟨0, by omega⟩ b) =
          Function.update (y ∘ emb) ⟨0, by omega⟩ b := by
        funext t; rw [hdrop]
        by_cases ht : t = ⟨0, by omega⟩
        · subst ht
          have hemb0 : emb ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
            change (if (0 : ℕ) = 0 then (⟨0, by omega⟩ : Fin (2 * n)) else ⟨0 + 1, by omega⟩) = _
            simp
          simp [hemb0]
        · have ht0 : t.1 ≠ 0 := fun h => ht (Fin.ext h)
          have hne : emb t ≠ ⟨0, by omega⟩ := fun h => by
            have hval := congrArg Fin.val h
            change (if t.1 = 0 then (⟨0, by omega⟩ : Fin (2 * n)) else ⟨t.1 + 1, by omega⟩).1 = 0
              at hval
            simp only [ht0, ↓reduceIte] at hval
            omega
          simp [ht, hne]
      simp [advF, hupd]
    rw [hrew]
    exact bernoulliAverage_comp_emb emb p
      (fun x : Fin (2 * n - 1) → Bool =>
        if advF0 n hn (Function.update x ⟨0, by omega⟩ false) = false ∧
            advF0 n hn (Function.update x ⟨0, by omega⟩ true) = true then (1 : ℝ) else 0)
  · intro t ht0
    rw [shapleyValue_eq_integral_pivotal, shapleyValue_eq_integral_pivotal]
    congr 1; funext p
    rw [pivotalProb_eq_bernoulliAverage, pivotalProb_eq_bernoulliAverage]
    have hrew : (fun y : Fin (2 * n) → Bool =>
        if advF n hn (Function.update y ⟨t.1 + 1, by omega⟩ false) = false ∧
            advF n hn (Function.update y ⟨t.1 + 1, by omega⟩ true) = true then (1 : ℝ) else 0) =
        (fun y : Fin (2 * n) → Bool =>
          (fun x : Fin (2 * n - 1) → Bool =>
            if advF0 n hn (Function.update x t false) = false ∧
                advF0 n hn (Function.update x t true) = true then (1 : ℝ) else 0)
            (y ∘ emb)) := by
      funext y
      have hupd (b : Bool) : dropCoordOne n hn (Function.update y ⟨t.1 + 1, by omega⟩ b) =
          Function.update (y ∘ emb) t b := by
        funext s; rw [hdrop]
        have hemb_t : emb t = ⟨t.1 + 1, by omega⟩ := by
          change (if t.1 = 0 then (⟨0, by omega⟩ : Fin (2 * n)) else ⟨t.1 + 1, by omega⟩) = _
          simp [ht0]
        by_cases hs : s = t
        · subst hs; simp [hemb_t]
        · have hne : emb s ≠ emb t := fun h => hs (emb.injective h)
          rw [← hemb_t]
          simp [hs, hne]
      simp [advF, hupd]
    rw [hrew]
    exact bernoulliAverage_comp_emb emb p
      (fun x : Fin (2 * n - 1) → Bool =>
        if advF0 n hn (Function.update x t false) = false ∧
            advF0 n hn (Function.update x t true) = true then (1 : ℝ) else 0)

/-! ### Pair-0 Decomposition Helper for `advPairCount` -/

/-- Embedding of the remaining `n - 2` pairs `{3, ..., 2n - 2}` into `Fin (2 * n - 1)`. -/
private def restPairsEmb (n : ℕ) (hn : 2 ≤ n) : Fin (2 * (n - 2)) ↪ Fin (2 * n - 1) :=
  ⟨fun i => ⟨i.1 + 3, by omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

/-- Exact decomposition of `advPairCount n y b` into pair `0` (`(y 1, y 2)`) plus the remaining
`n - 2` pairs `pairMatchCount (y ∘ restPairsEmb n hn) b`. -/
private lemma advPairCount_eq_pair0_add_rest (n : ℕ) (hn : 2 ≤ n) (y : Fin (2 * n - 1) → Bool)
    (b : Bool) :
    advPairCount n y b =
      (if y ⟨1, by omega⟩ = b ∧ y ⟨2, by omega⟩ = b then 1 else 0) +
        pairMatchCount (y ∘ restPairsEmb n hn) b := by
  let F := Finset.univ.filter fun k : Fin (n - 1) =>
    y ⟨2 * k.1 + 1, by omega⟩ = b ∧ y ⟨2 * k.1 + 2, by omega⟩ = b
  let k0 : Fin (n - 1) := ⟨0, by omega⟩
  have hrest : (F.erase k0).card = pairMatchCount (y ∘ restPairsEmb n hn) b := by
    rw [pairMatchCount_eq_card]
    refine Finset.card_bij (fun k hk => (⟨k.1 - 1, by
      have h0 : k.1 ≠ 0 := fun h => (Finset.mem_erase.1 hk).1 (Fin.ext h)
      omega⟩ : Fin (n - 2))) ?_ ?_ ?_
    · intro k hk
      have hk0 : k.1 ≠ 0 := fun h => (Finset.mem_erase.1 hk).1 (Fin.ext h)
      have hkF := (Finset.mem_filter.1 (Finset.mem_erase.1 hk).2).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      change y ⟨2 * (k.1 - 1) + 3, by omega⟩ = b ∧ y ⟨2 * (k.1 - 1) + 1 + 3, by omega⟩ = b
      have he1 : (⟨2 * (k.1 - 1) + 3, by omega⟩ : Fin (2 * n - 1)) = ⟨2 * k.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have he2 : (⟨2 * (k.1 - 1) + 1 + 3, by omega⟩ : Fin (2 * n - 1)) =
          ⟨2 * k.1 + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [he1, he2]; exact hkF
    · intro k₁ hk₁ k₂ hk₂ hEq
      have h1 : k₁.1 ≠ 0 := fun h => (Finset.mem_erase.1 hk₁).1 (Fin.ext h)
      have h2 : k₂.1 ≠ 0 := fun h => (Finset.mem_erase.1 hk₂).1 (Fin.ext h)
      exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
    · intro k hk
      have hkP : y ⟨2 * k.1 + 3, by omega⟩ = b ∧ y ⟨2 * k.1 + 1 + 3, by omega⟩ = b :=
        (Finset.mem_filter.1 hk).2
      have hk1_ne : (⟨k.1 + 1, by omega⟩ : Fin (n - 1)) ≠ k0 :=
        fun h => by have := congrArg Fin.val h; dsimp [k0] at this; omega
      refine ⟨⟨k.1 + 1, by omega⟩,
        Finset.mem_erase.2 ⟨hk1_ne, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩,
        Fin.ext (Nat.add_sub_cancel k.1 1)⟩
      have he1 : (⟨2 * (k.1 + 1) + 1, by omega⟩ : Fin (2 * n - 1)) = ⟨2 * k.1 + 3, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have he2 : (⟨2 * (k.1 + 1) + 2, by omega⟩ : Fin (2 * n - 1)) = ⟨2 * k.1 + 1 + 3, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [he1, he2]; exact hkP
  change F.card = _
  rw [← hrest]
  by_cases h0 : k0 ∈ F
  · have hcond : y ⟨1, by omega⟩ = b ∧ y ⟨2, by omega⟩ = b := by
      simpa [F, k0] using (Finset.mem_filter.1 h0).2
    simp only [hcond, and_self, ↓reduceIte]
    rw [← Finset.card_erase_add_one h0]; ring
  · have hcond : ¬ (y ⟨1, by omega⟩ = b ∧ y ⟨2, by omega⟩ = b) := fun hc =>
      h0 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [k0] using hc⟩)
    simp only [hcond, ↓reduceIte, zero_add, Finset.erase_eq_of_notMem h0]

private lemma pairMatchCount_rest_update {n : ℕ} (hn : 2 ≤ n) (y : Fin (2 * n - 1) → Bool)
    (idx : Fin (2 * n - 1)) (hidx : idx.1 ≤ 2) (c b : Bool) :
    pairMatchCount (Function.update y idx c ∘ restPairsEmb n hn) b =
      pairMatchCount (y ∘ restPairsEmb n hn) b := by
  have hfn : Function.update y idx c ∘ restPairsEmb n hn = y ∘ restPairsEmb n hn := by
    funext i
    change Function.update y idx c ⟨i.1 + 3, by omega⟩ = y ⟨i.1 + 3, by omega⟩
    have hne : (⟨i.1 + 3, by omega⟩ : Fin (2 * n - 1)) ≠ idx :=
      fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  rw [hfn]

private lemma continuous_pivotalProb {m : ℕ} (f : (Fin m → Bool) → Bool) (i : Fin m) :
    Continuous (fun p : ℝ => pivotalProb f i p) := by
  simp only [pivotalProb_eq_bernoulliAverage]
  unfold bernoulliAverage bernoulliWeight
  have hprod : ∀ (s : Finset (Fin m)) (y : Fin m → Bool),
      Continuous (fun p : ℝ => ∏ j ∈ s, if y j then p else 1 - p) := fun s y => by
    induction s using Finset.induction_on with
    | empty => simp only [prod_empty]; exact continuous_const
    | @insert a s has ih =>
      simp only [Finset.prod_insert has]
      have ha : Continuous (fun p : ℝ => if y a then p else 1 - p) := by
        cases y a
        · simp only [Bool.false_eq_true, ↓reduceIte]; fun_prop
        · simp only [↓reduceIte]; fun_prop
      exact ha.mul ih
  have hsum : ∀ (S : Finset (Fin m → Bool)),
      Continuous (fun p : ℝ => ∑ y ∈ S, (∏ j : Fin m, if y j then p else 1 - p) *
        if f (Function.update y i false) = false ∧ f (Function.update y i true) = true
        then (1 : ℝ) else 0) := fun S => by
    induction S using Finset.induction_on with
    | empty => simp only [sum_empty]; exact continuous_const
    | @insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact ((hprod Finset.univ a).mul continuous_const).add ih
  exact hsum Finset.univ

/-! ### Shapley Values of `advF0` -/

/-- Upper bound `Φ_{advF0}(0) ≤ 25 / n` for `n ≥ 200`. -/
private lemma shapleyValue_advF0_zero_le (n : ℕ) (hn : 200 ≤ n) :
    shapleyValue (advF0 n (by omega)) ⟨0, by omega⟩ ≤ 25 / (n : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  rw [shapleyValue_eq_integral_pivotal]
  let emb : Fin (2 * (n - 1)) ↪ Fin (2 * n - 1) :=
    ⟨fun i => ⟨i.1 + 1, by omega⟩,
     fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hm_emb : ∀ (y : Fin (2 * n - 1) → Bool) (b : Bool),
      advPairCount n y b = pairMatchCount (y ∘ emb) b := fun y b => by
    rw [pairMatchCount_eq_card]
    unfold advPairCount
    apply congrArg Finset.card; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  have hpiv_le : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      pivotalProb (advF0 n hn2) ⟨0, by omega⟩ p ≤ 25 / (n : ℝ) := by
    intro p ⟨hp0, hp1⟩
    have hbw_nn : ∀ y : Fin (2 * n - 1) → Bool, 0 ≤ bernoulliWeight p y := fun y =>
      Finset.prod_nonneg fun i _ => by cases y i <;> simp <;> linarith
    have hpiv_cond : ∀ y : Fin (2 * n - 1) → Bool,
        advF0 n hn2 (Function.update y ⟨0, by omega⟩ false) = false ∧
        advF0 n hn2 (Function.update y ⟨0, by omega⟩ true) = true →
        49 * n < 100 * advPairCount n y true ∧ 100 * (n - 1 - advPairCount n y false) < 51 * n := by
      intro y ⟨hf, ht⟩
      have hm (b c : Bool) : advPairCount n (Function.update y ⟨0, by omega⟩ c) b =
          advPairCount n y b := by
        unfold advPairCount
        apply congrArg Finset.card; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hne1 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * n - 1)) ≠ ⟨0, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : (⟨2 * k.1 + 2, by omega⟩ : Fin (2 * n - 1)) ≠ ⟨0, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [hne1, hne2]
      unfold advF0 at hf ht
      simp only [hm] at hf ht
      have hu1 (c : Bool) : Function.update y ⟨0, by omega⟩ c ⟨1, by omega⟩ = y ⟨1, by omega⟩ := by
        simp [Function.update, Fin.ext_iff]
      simp only [hu1] at hf ht
      by_contra hnot
      push Not at hnot
      by_cases hC : 49 * n < 100 * advPairCount n y true
      · have hD : ¬ (100 * (n - 1 - advPairCount n y false) < 51 * n) := by
          have := hnot hC; omega
        simp only [hC, hD, ↓reduceIte] at hf
        exact Bool.false_ne_true hf.symm
      · simp only [hC, ↓reduceIte] at hf ht
        by_cases hD : 100 * (n - 1 - advPairCount n y false) < 51 * n
        · simp only [hD, ↓reduceIte] at ht
          exact Bool.false_ne_true ht
        · simp only [hD, ↓reduceIte] at hf ht
          rw [hf] at ht; exact Bool.false_ne_true ht
    have hδ : (0 : ℝ) < (n : ℝ) / 5 := by positivity
    by_cases hp : p ≤ 1 / 2
    · have hpt : ∀ y : Fin (2 * n - 1) → Bool,
          (if advF0 n hn2 (Function.update y ⟨0, by omega⟩ false) = false ∧
              advF0 n hn2 (Function.update y ⟨0, by omega⟩ true) = true then (1 : ℝ) else 0) ≤
          if (n : ℝ) / 5 ≤ |(pairMatchCount (y ∘ emb) true : ℝ) -
              ((n - 1 : ℕ) : ℝ) * p ^ 2| then (1 : ℝ) else 0 := by
        intro y
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          have hcond := (hpiv_cond y h1).1
          rw [hm_emb y true] at hcond
          have hcondR : (49 : ℝ) * (n : ℝ) < 100 * (pairMatchCount (y ∘ emb) true : ℝ) := by
            exact_mod_cast hcond
          have hp2 : p ^ 2 ≤ 1 / 4 := by nlinarith
          have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
          have hexp : ((n - 1 : ℕ) : ℝ) * p ^ 2 ≤ (n : ℝ) / 4 := by nlinarith
          have habs : (n : ℝ) / 5 ≤
              |(pairMatchCount (y ∘ emb) true : ℝ) - ((n - 1 : ℕ) : ℝ) * p ^ 2| := by
            rw [le_abs]; left; linarith
          exact h2 habs
        · norm_num
        · exact le_rfl
      calc pivotalProb (advF0 n hn2) ⟨0, by omega⟩ p
          ≤ bernoulliAverage p (fun y : Fin (2 * n - 1) → Bool =>
              if (n : ℝ) / 5 ≤ |(pairMatchCount (y ∘ emb) true : ℝ) -
                ((n - 1 : ℕ) : ℝ) * p ^ 2| then (1 : ℝ) else 0) := by
            rw [pivotalProb_eq_bernoulliAverage]
            unfold bernoulliAverage
            exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt y) (hbw_nn y)
        _ = bernoulliAverage p (fun z : Fin (2 * (n - 1)) → Bool =>
              if (n : ℝ) / 5 ≤ |(pairMatchCount z true : ℝ) -
                ((n - 1 : ℕ) : ℝ) * p ^ 2| then (1 : ℝ) else 0) :=
            bernoulliAverage_comp_emb emb p
              (fun z : Fin (2 * (n - 1)) → Bool =>
                if (n : ℝ) / 5 ≤ |(pairMatchCount z true : ℝ) -
                  ((n - 1 : ℕ) : ℝ) * p ^ 2| then (1 : ℝ) else 0)
        _ ≤ ((n - 1 : ℕ) : ℝ) / (4 * ((n : ℝ) / 5) ^ 2) := by
            simpa using bernoulliAverage_pair_tail_le (n - 1) p hp0 hp1 true hδ
        _ ≤ 25 / (n : ℝ) := by
            have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
            rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
    · have hpt : ∀ y : Fin (2 * n - 1) → Bool,
          (if advF0 n hn2 (Function.update y ⟨0, by omega⟩ false) = false ∧
              advF0 n hn2 (Function.update y ⟨0, by omega⟩ true) = true then (1 : ℝ) else 0) ≤
          if (n : ℝ) / 5 ≤ |(pairMatchCount (y ∘ emb) false : ℝ) -
              ((n - 1 : ℕ) : ℝ) * (1 - p) ^ 2| then (1 : ℝ) else 0 := by
        intro y
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          have hcond := (hpiv_cond y h1).2
          have hm0_le : advPairCount n y false ≤ n - 1 := by
            unfold advPairCount; exact (Finset.card_filter_le _ _).trans_eq (by simp)
          have hcond' : 49 * n - 100 < 100 * advPairCount n y false := by omega
          rw [hm_emb y false] at hcond'
          have hcondR : (49 : ℝ) * (n : ℝ) - 100 < 100 * (pairMatchCount (y ∘ emb) false : ℝ) := by
            have hle : 100 ≤ 49 * n := by omega
            have hcast : ((49 * n - 100 : ℕ) : ℝ) = (49 : ℝ) * (n : ℝ) - 100 := by
              rw [Nat.cast_sub hle]; push_cast; ring
            rw [← hcast]; exact_mod_cast hcond'
          have h1p2 : (1 - p) ^ 2 ≤ 1 / 4 := by nlinarith
          have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
          have hexp : ((n - 1 : ℕ) : ℝ) * (1 - p) ^ 2 ≤ (n : ℝ) / 4 := by nlinarith
          have hn200 : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have habs : (n : ℝ) / 5 ≤
              |(pairMatchCount (y ∘ emb) false : ℝ) - ((n - 1 : ℕ) : ℝ) * (1 - p) ^ 2| := by
            rw [le_abs]; left; linarith
          exact h2 habs
        · norm_num
        · exact le_rfl
      calc pivotalProb (advF0 n hn2) ⟨0, by omega⟩ p
          ≤ bernoulliAverage p (fun y : Fin (2 * n - 1) → Bool =>
              if (n : ℝ) / 5 ≤ |(pairMatchCount (y ∘ emb) false : ℝ) -
                ((n - 1 : ℕ) : ℝ) * (1 - p) ^ 2| then (1 : ℝ) else 0) := by
            rw [pivotalProb_eq_bernoulliAverage]
            unfold bernoulliAverage
            exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt y) (hbw_nn y)
        _ = bernoulliAverage p (fun z : Fin (2 * (n - 1)) → Bool =>
              if (n : ℝ) / 5 ≤ |(pairMatchCount z false : ℝ) -
                ((n - 1 : ℕ) : ℝ) * (1 - p) ^ 2| then (1 : ℝ) else 0) :=
            bernoulliAverage_comp_emb emb p
              (fun z : Fin (2 * (n - 1)) → Bool =>
                if (n : ℝ) / 5 ≤ |(pairMatchCount z false : ℝ) -
                  ((n - 1 : ℕ) : ℝ) * (1 - p) ^ 2| then (1 : ℝ) else 0)
        _ ≤ ((n - 1 : ℕ) : ℝ) / (4 * ((n : ℝ) / 5) ^ 2) := by
            simpa using bernoulliAverage_pair_tail_le (n - 1) p hp0 hp1 false hδ
        _ ≤ 25 / (n : ℝ) := by
            have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
            rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
  have hcont : Continuous (fun p : ℝ => pivotalProb (advF0 n hn2) ⟨0, by omega⟩ p) :=
    continuous_pivotalProb (advF0 n hn2) ⟨0, by omega⟩
  calc ∫ p in (0 : ℝ)..1, pivotalProb (advF0 n hn2) ⟨0, by omega⟩ p
      ≤ ∫ _p in (0 : ℝ)..1, (25 / (n : ℝ)) :=
        intervalIntegral.integral_mono_on (by norm_num)
          (hcont.intervalIntegrable _ _) intervalIntegrable_const hpiv_le
    _ = 25 / (n : ℝ) := by simp

/-- Lower bound `Φ_{advF0}(1) ≥ 1 / 10` for `n ≥ 200`. -/
private lemma shapleyValue_advF0_one_ge (n : ℕ) (hn : 200 ≤ n) :
    (1 : ℝ) / 10 ≤ shapleyValue (advF0 n (by omega)) ⟨1, by omega⟩ := by
  have hn2 : 2 ≤ n := by omega
  rw [shapleyValue_eq_integral_pivotal]
  let emb := restPairsEmb n hn2
  have hpiv_ge : ∀ p ∈ Set.Icc (2 / 5 : ℝ) (3 / 5),
      (1 : ℝ) / 2 ≤ pivotalProb (advF0 n hn2) ⟨1, by omega⟩ p := by
    intro p ⟨hp1, hp2⟩
    have hp0 : 0 ≤ p := by linarith
    have hp_le1 : p ≤ 1 := by linarith
    have hbw_nn : ∀ y : Fin (2 * n - 1) → Bool, 0 ≤ bernoulliWeight p y := fun y =>
      Finset.prod_nonneg fun i _ => by cases y i <;> simp <;> linarith
    have hδ : (0 : ℝ) < (n : ℝ) / 10 := by positivity
    have hgood : ∀ y : Fin (2 * n - 1) → Bool,
        1 - (if (n : ℝ) / 10 ≤ |(pairMatchCount (y ∘ emb) true : ℝ) -
                ((n - 2 : ℕ) : ℝ) * p ^ 2| then (1 : ℝ) else 0) -
          (if (n : ℝ) / 10 ≤ |(pairMatchCount (y ∘ emb) false : ℝ) -
                ((n - 2 : ℕ) : ℝ) * (1 - p) ^ 2| then (1 : ℝ) else 0) ≤
        if advF0 n hn2 (Function.update y ⟨1, by omega⟩ false) = false ∧
            advF0 n hn2 (Function.update y ⟨1, by omega⟩ true) = true then (1 : ℝ) else 0 := by
      intro y
      by_cases hA : (n : ℝ) / 10 ≤ |(pairMatchCount (y ∘ emb) true : ℝ) -
          ((n - 2 : ℕ) : ℝ) * p ^ 2|
      · simp only [hA, ↓reduceIte]; split_ifs <;> norm_num
      · by_cases hB : (n : ℝ) / 10 ≤ |(pairMatchCount (y ∘ emb) false : ℝ) -
            ((n - 2 : ℕ) : ℝ) * (1 - p) ^ 2|
        · simp only [hA, hB, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [hA, hB, ↓reduceIte, sub_zero]
          push Not at hA hB
          have hp2_le : p ^ 2 ≤ 9 / 25 := by nlinarith
          have h1p2_le : (1 - p) ^ 2 ≤ 9 / 25 := by nlinarith
          have hn2_le : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
          have hm1_lt : (pairMatchCount (y ∘ emb) true : ℝ) < (23 / 50 : ℝ) * (n : ℝ) := by
            have := (abs_lt.1 hA).2; nlinarith
          have hm0_lt : (pairMatchCount (y ∘ emb) false : ℝ) < (23 / 50 : ℝ) * (n : ℝ) := by
            have := (abs_lt.1 hB).2; nlinarith
          have hn200 : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hm1_nat : 100 * (pairMatchCount (y ∘ emb) true + 1) ≤ 49 * n := by
            have : (100 : ℝ) * ((pairMatchCount (y ∘ emb) true : ℝ) + 1) ≤ 49 * (n : ℝ) := by
              linarith
            exact_mod_cast this
          have hm0_nat : 100 * (pairMatchCount (y ∘ emb) false + 2) ≤ 49 * n := by
            have : (100 : ℝ) * ((pairMatchCount (y ∘ emb) false : ℝ) + 2) ≤ 49 * (n : ℝ) := by
              linarith
            exact_mod_cast this
          have hstep (c : Bool) : advF0 n hn2 (Function.update y ⟨1, by omega⟩ c) = c := by
            unfold advF0
            have h1 := advPairCount_eq_pair0_add_rest n hn2 (Function.update y ⟨1, by omega⟩ c) true
            have h0 := advPairCount_eq_pair0_add_rest n hn2 (Function.update y ⟨1, by omega⟩ c)
              false
            rw [pairMatchCount_rest_update hn2 y ⟨1, by omega⟩ (by dsimp; omega)] at h1 h0
            have h1le : advPairCount n (Function.update y ⟨1, by omega⟩ c) true ≤
                pairMatchCount (y ∘ emb) true + 1 := by
              rw [h1]; dsimp [emb]; split_ifs <;> omega
            have h0le : advPairCount n (Function.update y ⟨1, by omega⟩ c) false ≤
                pairMatchCount (y ∘ emb) false + 1 := by
              rw [h0]; dsimp [emb]; split_ifs <;> omega
            simp [show ¬ (49 * n < 100 * advPairCount n (Function.update y ⟨1, by omega⟩ c) true)
                by omega,
              show ¬ (100 * (n - 1 - advPairCount n (Function.update y ⟨1, by omega⟩ c) false) <
                51 * n) by omega]
          simp [hstep false, hstep true]
    have hsum_bw : bernoulliAverage p (fun _ : Fin (2 * n - 1) → Bool => (1 : ℝ)) = 1 := by
      unfold bernoulliAverage bernoulliWeight
      simp only [mul_one]
      rw [← Fintype.prod_sum (fun (_ : Fin (2 * n - 1)) (c : Bool) => if c then p else 1 - p)]
      exact Finset.prod_eq_one fun _ _ => by rw [Fintype.sum_bool]; simp
    have hlin_sub : ∀ (A B C : (Fin (2 * n - 1) → Bool) → ℝ),
        bernoulliAverage p (fun y => A y - B y - C y) =
        bernoulliAverage p A - bernoulliAverage p B - bernoulliAverage p C := fun A B C => by
      unfold bernoulliAverage; simp_rw [mul_sub, Finset.sum_sub_distrib]
    have htail1 : bernoulliAverage p (fun y : Fin (2 * n - 1) → Bool =>
        if (n : ℝ) / 10 ≤ |(pairMatchCount (y ∘ emb) true : ℝ) - ((n - 2 : ℕ) : ℝ) * p ^ 2|
        then (1 : ℝ) else 0) ≤ ((n - 2 : ℕ) : ℝ) / (4 * ((n : ℝ) / 10) ^ 2) := by
      rw [bernoulliAverage_comp_emb emb p (fun z : Fin (2 * (n - 2)) → Bool =>
        if (n : ℝ) / 10 ≤ |(pairMatchCount z true : ℝ) -
          ((n - 2 : ℕ) : ℝ) * p ^ 2| then (1 : ℝ) else 0)]
      simpa using bernoulliAverage_pair_tail_le (n - 2) p hp0 hp_le1 true hδ
    have htail0 : bernoulliAverage p (fun y : Fin (2 * n - 1) → Bool =>
        if (n : ℝ) / 10 ≤ |(pairMatchCount (y ∘ emb) false : ℝ) -
          ((n - 2 : ℕ) : ℝ) * (1 - p) ^ 2| then (1 : ℝ) else 0) ≤
        ((n - 2 : ℕ) : ℝ) / (4 * ((n : ℝ) / 10) ^ 2) := by
      rw [bernoulliAverage_comp_emb emb p (fun z : Fin (2 * (n - 2)) → Bool =>
        if (n : ℝ) / 10 ≤ |(pairMatchCount z false : ℝ) -
          ((n - 2 : ℕ) : ℝ) * (1 - p) ^ 2| then (1 : ℝ) else 0)]
      simpa using bernoulliAverage_pair_tail_le (n - 2) p hp0 hp_le1 false hδ
    have havg_ge : 1 - 2 * (((n - 2 : ℕ) : ℝ) / (4 * ((n : ℝ) / 10) ^ 2)) ≤
        pivotalProb (advF0 n hn2) ⟨1, by omega⟩ p := by
      have hmono : bernoulliAverage p (fun y =>
          1 - (if (n : ℝ) / 10 ≤ |(pairMatchCount (y ∘ emb) true : ℝ) -
                ((n - 2 : ℕ) : ℝ) * p ^ 2| then (1 : ℝ) else 0) -
            (if (n : ℝ) / 10 ≤ |(pairMatchCount (y ∘ emb) false : ℝ) -
                ((n - 2 : ℕ) : ℝ) * (1 - p) ^ 2| then (1 : ℝ) else 0)) ≤
          pivotalProb (advF0 n hn2) ⟨1, by omega⟩ p := by
        rw [pivotalProb_eq_bernoulliAverage]
        unfold bernoulliAverage
        exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hgood y) (hbw_nn y)
      rw [hlin_sub, hsum_bw] at hmono; linarith
    have hsmall : 2 * (((n - 2 : ℕ) : ℝ) / (4 * ((n : ℝ) / 10) ^ 2)) ≤ 1 / 2 := by
      have hn2_le : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
      have hn200 : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpos : (0 : ℝ) < 4 * ((n : ℝ) / 10) ^ 2 := by positivity
      rw [mul_div_assoc', div_le_iff₀ hpos]; nlinarith
    linarith
  have hcont : Continuous (fun p : ℝ => pivotalProb (advF0 n hn2) ⟨1, by omega⟩ p) :=
    continuous_pivotalProb (advF0 n hn2) ⟨1, by omega⟩
  have hnn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ pivotalProb (advF0 n hn2) ⟨1, by omega⟩ p := by
    intro p ⟨hp0, hp1⟩
    rw [pivotalProb_eq_bernoulliAverage]
    unfold bernoulliAverage bernoulliWeight
    refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (by dsimp only; split_ifs <;> norm_num)
    exact Finset.prod_nonneg fun i _ => by cases y i <;> simp <;> linarith
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (2 / 5))
    (hcont.intervalIntegrable (μ := volume) (2 / 5 : ℝ) (3 / 5))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (3 / 5))
    (hcont.intervalIntegrable (μ := volume) (3 / 5 : ℝ) 1)
  have hpart1 : 0 ≤ ∫ p in (0 : ℝ)..(2 / 5), pivotalProb (advF0 n hn2) ⟨1, by omega⟩ p :=
    intervalIntegral.integral_nonneg (by norm_num) fun p hp => hnn p ⟨hp.1, by linarith [hp.2]⟩
  have hpart3 : 0 ≤ ∫ p in (3 / 5 : ℝ)..1, pivotalProb (advF0 n hn2) ⟨1, by omega⟩ p :=
    intervalIntegral.integral_nonneg (by norm_num) fun p hp => hnn p ⟨by linarith [hp.1], hp.2⟩
  have hmid : (1 : ℝ) / 10 ≤
      ∫ p in (2 / 5 : ℝ)..(3 / 5), pivotalProb (advF0 n hn2) ⟨1, by omega⟩ p := by
    calc (1 : ℝ) / 10 = ∫ _p in (2 / 5 : ℝ)..(3 / 5), (1 / 2 : ℝ) := by
          rw [intervalIntegral.integral_const]; norm_num
      _ ≤ ∫ p in (2 / 5 : ℝ)..(3 / 5), pivotalProb (advF0 n hn2) ⟨1, by omega⟩ p :=
          intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
            (hcont.intervalIntegrable _ _) hpiv_ge
  linarith

/-- Upper bound `Φ_{advF0}(2) ≤ 30 / n` for `n ≥ 200` via the Beta-integral + Chebyshev bound. -/
private lemma shapleyValue_advF0_two_le (n : ℕ) (hn : 200 ≤ n) :
    shapleyValue (advF0 n (by omega)) ⟨2, by omega⟩ ≤ 30 / (n : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  rw [shapleyValue_eq_integral_pivotal]
  let emb := restPairsEmb n hn2
  let r1 : ℕ := 49 * n / 100
  let r0 : ℕ := (49 * n - 100) / 100
  have hr1_le : r1 ≤ n - 2 := by omega
  have hr0_le : r0 ≤ n - 2 := by omega
  have hpiv_imp : ∀ y : Fin (2 * n - 1) → Bool,
      advF0 n hn2 (Function.update y ⟨2, by omega⟩ false) = false ∧
      advF0 n hn2 (Function.update y ⟨2, by omega⟩ true) = true →
      pairMatchCount (y ∘ emb) true = r1 ∨ pairMatchCount (y ∘ emb) false = r0 := by
    intro y ⟨hf, ht⟩
    let yF := Function.update y ⟨2, by omega⟩ false
    let yT := Function.update y ⟨2, by omega⟩ true
    have hm1_F : advPairCount n yF true = pairMatchCount (y ∘ emb) true := by
      have h := advPairCount_eq_pair0_add_rest n hn2 yF true
      rw [pairMatchCount_rest_update hn2 y ⟨2, by omega⟩ (by dsimp; omega)] at h
      have h2 : yF ⟨2, by omega⟩ = false := by simp [yF]
      simp [h, h2, emb]
    have hm1_T : advPairCount n yT true =
        (if y ⟨1, by omega⟩ = true then 1 else 0) + pairMatchCount (y ∘ emb) true := by
      have h := advPairCount_eq_pair0_add_rest n hn2 yT true
      rw [pairMatchCount_rest_update hn2 y ⟨2, by omega⟩ (by dsimp; omega)] at h
      have h1 : yT ⟨1, by omega⟩ = y ⟨1, by omega⟩ := by simp [yT, Fin.ext_iff]
      have h2 : yT ⟨2, by omega⟩ = true := by simp [yT]
      simp [h, h1, h2, emb]
    have hm0_T : advPairCount n yT false = pairMatchCount (y ∘ emb) false := by
      have h := advPairCount_eq_pair0_add_rest n hn2 yT false
      rw [pairMatchCount_rest_update hn2 y ⟨2, by omega⟩ (by dsimp; omega)] at h
      have h2 : yT ⟨2, by omega⟩ = true := by simp [yT]
      simp [h, h2, emb]
    have hm0_F : advPairCount n yF false =
        (if y ⟨1, by omega⟩ = false then 1 else 0) + pairMatchCount (y ∘ emb) false := by
      have h := advPairCount_eq_pair0_add_rest n hn2 yF false
      rw [pairMatchCount_rest_update hn2 y ⟨2, by omega⟩ (by dsimp; omega)] at h
      have h1 : yF ⟨1, by omega⟩ = y ⟨1, by omega⟩ := by simp [yF, Fin.ext_iff]
      have h2 : yF ⟨2, by omega⟩ = false := by simp [yF]
      simp [h, h1, h2, emb]
    have hm0_le : pairMatchCount (y ∘ emb) false ≤ n - 2 := by
      rw [pairMatchCount_eq_card]; exact (Finset.card_filter_le _ _).trans_eq (by simp)
    by_contra hneither
    push Not at hneither
    have hC_same : (49 * n < 100 * advPairCount n yF true) ↔
        (49 * n < 100 * advPairCount n yT true) := by
      rw [hm1_F, hm1_T]; cases y ⟨1, by omega⟩
      · simp
      · simp; omega
    have hD_same : (100 * (n - 1 - advPairCount n yF false) < 51 * n) ↔
        (100 * (n - 1 - advPairCount n yT false) < 51 * n) := by
      rw [hm0_F, hm0_T]; cases y ⟨1, by omega⟩
      · simp; omega
      · simp
    have hy0 : yF ⟨0, by omega⟩ = yT ⟨0, by omega⟩ := by
      simp [yF, yT, Fin.ext_iff]
    have hy1 : yF ⟨1, by omega⟩ = yT ⟨1, by omega⟩ := by
      simp [yF, yT, Fin.ext_iff]
    have hsame : advF0 n hn2 yF = advF0 n hn2 yT := by
      unfold advF0; simp only [hC_same, hD_same, hy0, hy1]
    change advF0 n hn2 yF = false at hf
    change advF0 n hn2 yT = true at ht
    rw [hsame, ht] at hf
    exact Bool.false_ne_true hf.symm
  let P1 : ℝ → ℝ := fun p =>
    (Nat.choose (n - 2) r1 : ℝ) * (p ^ 2) ^ r1 * (1 - p ^ 2) ^ ((n - 2) - r1)
  let P0 : ℝ → ℝ := fun p =>
    (Nat.choose (n - 2) r0 : ℝ) * ((1 - p) ^ 2) ^ r0 * (1 - (1 - p) ^ 2) ^ ((n - 2) - r0)
  have hpiv_le : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      pivotalProb (advF0 n hn2) ⟨2, by omega⟩ p ≤ P1 p + P0 p := by
    intro p ⟨hp0, hp1⟩
    have hbw_nn : ∀ y : Fin (2 * n - 1) → Bool, 0 ≤ bernoulliWeight p y := fun y =>
      Finset.prod_nonneg fun i _ => by cases y i <;> simp <;> linarith
    have hpt : ∀ y : Fin (2 * n - 1) → Bool,
        (if advF0 n hn2 (Function.update y ⟨2, by omega⟩ false) = false ∧
            advF0 n hn2 (Function.update y ⟨2, by omega⟩ true) = true then (1 : ℝ) else 0) ≤
        (if pairMatchCount (y ∘ emb) true = r1 then (1 : ℝ) else 0) +
          (if pairMatchCount (y ∘ emb) false = r0 then (1 : ℝ) else 0) := by
      intro y
      by_cases h1 : advF0 n hn2 (Function.update y ⟨2, by omega⟩ false) = false ∧
          advF0 n hn2 (Function.update y ⟨2, by omega⟩ true) = true
      · simp only [h1, and_self, ↓reduceIte]
        rcases hpiv_imp y h1 with hm1 | hm0
        · simp only [hm1, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [hm0, ↓reduceIte]; split_ifs <;> norm_num
      · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
    have hsum_add : ∀ A B : (Fin (2 * n - 1) → Bool) → ℝ,
        bernoulliAverage p (fun y => A y + B y) =
        bernoulliAverage p A + bernoulliAverage p B := fun A B => by
      unfold bernoulliAverage; simp_rw [mul_add, Finset.sum_add_distrib]
    calc pivotalProb (advF0 n hn2) ⟨2, by omega⟩ p
        ≤ bernoulliAverage p (fun y =>
            (if pairMatchCount (y ∘ emb) true = r1 then (1 : ℝ) else 0) +
            (if pairMatchCount (y ∘ emb) false = r0 then (1 : ℝ) else 0)) := by
          rw [pivotalProb_eq_bernoulliAverage]
          unfold bernoulliAverage
          exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt y) (hbw_nn y)
      _ = bernoulliAverage p (fun y =>
              if pairMatchCount (y ∘ emb) true = r1 then (1 : ℝ) else 0) +
          bernoulliAverage p (fun y =>
              if pairMatchCount (y ∘ emb) false = r0 then (1 : ℝ) else 0) :=
          hsum_add _ _
      _ = P1 p + P0 p := by
          rw [bernoulliAverage_comp_emb emb p
                (fun z : Fin (2 * (n - 2)) → Bool => if pairMatchCount z true = r1 then 1 else 0),
              bernoulliAverage_comp_emb emb p
                (fun z : Fin (2 * (n - 2)) → Bool => if pairMatchCount z false = r0 then 1 else 0),
              bernoulliAverage_pair_eq_choose (n - 2) r1 p true,
              bernoulliAverage_pair_eq_choose (n - 2) r0 p false]
          simp [P1, P0]
  have hP1_lo : ∀ p ∈ Set.Icc (0 : ℝ) (1 / 2), P1 p ≤ 25 / (n : ℝ) := by
    intro p ⟨hp0, hp1⟩
    have hp_le1 : p ≤ 1 := by linarith
    have hδ : (0 : ℝ) < (n : ℝ) / 5 := by positivity
    have hbw_nn : ∀ z : Fin (2 * (n - 2)) → Bool, 0 ≤ bernoulliWeight p z := fun z =>
      Finset.prod_nonneg fun i _ => by cases z i <;> simp <;> linarith
    have hpt : ∀ z : Fin (2 * (n - 2)) → Bool,
        (if pairMatchCount z true = r1 then (1 : ℝ) else 0) ≤
        if (n : ℝ) / 5 ≤ |(pairMatchCount z true : ℝ) -
          ((n - 2 : ℕ) : ℝ) * p ^ 2| then (1 : ℝ) else 0 := by
      intro z; split_ifs with h1 h2
      · exact le_rfl
      · exfalso; rw [h1] at h2
        have hr1_ge : (49 : ℝ) * (n : ℝ) - 100 ≤ 100 * (r1 : ℝ) := by
          have : 49 * n - 100 ≤ 100 * r1 := by omega
          have hle : 100 ≤ 49 * n := by omega
          have hcast : ((49 * n - 100 : ℕ) : ℝ) = (49 : ℝ) * (n : ℝ) - 100 := by
            rw [Nat.cast_sub hle]; push_cast; ring
          rw [← hcast]; exact_mod_cast this
        have hp2 : p ^ 2 ≤ 1 / 4 := by nlinarith
        have hn2_le : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
        have hn200 : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hexp : ((n - 2 : ℕ) : ℝ) * p ^ 2 ≤ (n : ℝ) / 4 := by nlinarith
        have habs : (n : ℝ) / 5 ≤ |(r1 : ℝ) - ((n - 2 : ℕ) : ℝ) * p ^ 2| := by
          rw [le_abs]; left; linarith
        exact h2 habs
      · norm_num
      · exact le_rfl
    calc P1 p = bernoulliAverage p (fun z : Fin (2 * (n - 2)) → Bool =>
            if pairMatchCount z true = r1 then (1 : ℝ) else 0) := by
            simpa [P1] using (bernoulliAverage_pair_eq_choose (n - 2) r1 p true).symm
      _ ≤ bernoulliAverage p (fun z : Fin (2 * (n - 2)) → Bool =>
            if (n : ℝ) / 5 ≤ |(pairMatchCount z true : ℝ) -
              ((n - 2 : ℕ) : ℝ) * p ^ 2| then (1 : ℝ) else 0) := by
            unfold bernoulliAverage
            exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hbw_nn z)
      _ ≤ ((n - 2 : ℕ) : ℝ) / (4 * ((n : ℝ) / 5) ^ 2) := by
          simpa using bernoulliAverage_pair_tail_le (n - 2) p hp0 hp_le1 true hδ
      _ ≤ 25 / (n : ℝ) := by
          have hn2_le : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
  have hP0_hi : ∀ p ∈ Set.Icc (1 / 2 : ℝ) 1, P0 p ≤ 25 / (n : ℝ) := by
    intro p ⟨hp1, hp2⟩
    have hp0 : 0 ≤ p := by linarith
    have hδ : (0 : ℝ) < (n : ℝ) / 5 := by positivity
    have hbw_nn : ∀ z : Fin (2 * (n - 2)) → Bool, 0 ≤ bernoulliWeight p z := fun z =>
      Finset.prod_nonneg fun i _ => by cases z i <;> simp <;> linarith
    have hpt : ∀ z : Fin (2 * (n - 2)) → Bool,
        (if pairMatchCount z false = r0 then (1 : ℝ) else 0) ≤
        if (n : ℝ) / 5 ≤ |(pairMatchCount z false : ℝ) -
          ((n - 2 : ℕ) : ℝ) * (1 - p) ^ 2| then (1 : ℝ) else 0 := by
      intro z; split_ifs with h1 h2
      · exact le_rfl
      · exfalso; rw [h1] at h2
        have hr0_ge : (49 : ℝ) * (n : ℝ) - 200 ≤ 100 * (r0 : ℝ) := by
          have : 49 * n - 200 ≤ 100 * r0 := by omega
          have hle : 200 ≤ 49 * n := by omega
          have hcast : ((49 * n - 200 : ℕ) : ℝ) = (49 : ℝ) * (n : ℝ) - 200 := by
            rw [Nat.cast_sub hle]; push_cast; ring
          rw [← hcast]; exact_mod_cast this
        have h1p2 : (1 - p) ^ 2 ≤ 1 / 4 := by nlinarith
        have hn2_le : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
        have hn200 : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hexp : ((n - 2 : ℕ) : ℝ) * (1 - p) ^ 2 ≤ (n : ℝ) / 4 := by nlinarith
        have habs : (n : ℝ) / 5 ≤ |(r0 : ℝ) - ((n - 2 : ℕ) : ℝ) * (1 - p) ^ 2| := by
          rw [le_abs]; left; linarith
        exact h2 habs
      · norm_num
      · exact le_rfl
    calc P0 p = bernoulliAverage p (fun z : Fin (2 * (n - 2)) → Bool =>
            if pairMatchCount z false = r0 then (1 : ℝ) else 0) := by
            simpa [P0] using (bernoulliAverage_pair_eq_choose (n - 2) r0 p false).symm
      _ ≤ bernoulliAverage p (fun z : Fin (2 * (n - 2)) → Bool =>
            if (n : ℝ) / 5 ≤ |(pairMatchCount z false : ℝ) -
              ((n - 2 : ℕ) : ℝ) * (1 - p) ^ 2| then (1 : ℝ) else 0) := by
            unfold bernoulliAverage
            exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hbw_nn z)
      _ ≤ ((n - 2 : ℕ) : ℝ) / (4 * ((n : ℝ) / 5) ^ 2) := by
          simpa using bernoulliAverage_pair_tail_le (n - 2) p hp0 hp2 false hδ
      _ ≤ 25 / (n : ℝ) := by
          have hn2_le : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
  have hcont_piv : Continuous (fun p : ℝ => pivotalProb (advF0 n hn2) ⟨2, by omega⟩ p) :=
    continuous_pivotalProb (advF0 n hn2) ⟨2, by omega⟩
  have hcont_P1 : Continuous P1 := by unfold P1; fun_prop
  have hcont_P0 : Continuous P0 := by unfold P0; fun_prop
  have hinv : 1 / (((n - 2 : ℕ) : ℝ) + 1) ≤ 2 / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn200 : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hc : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hc, div_le_div_iff₀ (by linarith) hn_pos]; linarith
  have hI1 : ∫ p in (0 : ℝ)..1, P1 p ≤ 15 / (n : ℝ) := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hcont_P1.intervalIntegrable (μ := volume) (0 : ℝ) (1 / 2))
      (hcont_P1.intervalIntegrable (μ := volume) (1 / 2 : ℝ) 1)
    have hlo : ∫ p in (0 : ℝ)..(1 / 2), P1 p ≤ 25 / (2 * (n : ℝ)) := by
      calc ∫ p in (0 : ℝ)..(1 / 2), P1 p
          ≤ ∫ _p in (0 : ℝ)..(1 / 2), (25 / (n : ℝ)) :=
            intervalIntegral.integral_mono_on (by norm_num)
              (hcont_P1.intervalIntegrable _ _) intervalIntegrable_const hP1_lo
        _ = 25 / (2 * (n : ℝ)) := by rw [intervalIntegral.integral_const]; ring
    have hhi := integral_half_one_pair_choose_le (n - 2) r1 hr1_le
    have hadd : (25 : ℝ) / (2 * (n : ℝ)) + 2 / (n : ℝ) ≤ 15 / (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have : (25 : ℝ) / (2 * (n : ℝ)) + 2 / (n : ℝ) = (29 / 2) / (n : ℝ) := by ring
      rw [this]; gcongr; norm_num
    linarith
  have hI0 : ∫ p in (0 : ℝ)..1, P0 p ≤ 15 / (n : ℝ) := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hcont_P0.intervalIntegrable (μ := volume) (0 : ℝ) (1 / 2))
      (hcont_P0.intervalIntegrable (μ := volume) (1 / 2 : ℝ) 1)
    have hlo := integral_zero_half_pair_choose_le (n - 2) r0 hr0_le
    have hhi : ∫ p in (1 / 2 : ℝ)..1, P0 p ≤ 25 / (2 * (n : ℝ)) := by
      calc ∫ p in (1 / 2 : ℝ)..1, P0 p
          ≤ ∫ _p in (1 / 2 : ℝ)..1, (25 / (n : ℝ)) :=
            intervalIntegral.integral_mono_on (by norm_num)
              (hcont_P0.intervalIntegrable _ _) intervalIntegrable_const hP0_hi
        _ = 25 / (2 * (n : ℝ)) := by rw [intervalIntegral.integral_const]; ring
    have hadd : (25 : ℝ) / (2 * (n : ℝ)) + 2 / (n : ℝ) ≤ 15 / (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have : (25 : ℝ) / (2 * (n : ℝ)) + 2 / (n : ℝ) = (29 / 2) / (n : ℝ) := by ring
      rw [this]; gcongr; norm_num
    linarith
  have hle_sum : ∫ p in (0 : ℝ)..1, pivotalProb (advF0 n hn2) ⟨2, by omega⟩ p ≤
      (∫ p in (0 : ℝ)..1, P1 p) + (∫ p in (0 : ℝ)..1, P0 p) := by
    rw [← intervalIntegral.integral_add (hcont_P1.intervalIntegrable _ _)
      (hcont_P0.intervalIntegrable _ _)]
    exact intervalIntegral.integral_mono_on (by norm_num)
      (hcont_piv.intervalIntegrable _ _)
      ((hcont_P1.add hcont_P0).intervalIntegrable _ _) hpiv_le
  have h30 : (15 : ℝ) / (n : ℝ) + 15 / (n : ℝ) = 30 / (n : ℝ) := by ring
  linarith

/-- Upper bound `Φ_{advF0}(i) ≤ 1 / (2n - 4)` for every `i ≥ 3` (`n ≥ 3`), by symmetry among
all `2n - 4` coordinates `i ≥ 3`. -/
private lemma shapleyValue_advF0_ge3_le (n : ℕ) (hn : 3 ≤ n) (i : Fin (2 * n - 1))
    (hi : 3 ≤ i.1) :
    shapleyValue (advF0 n (by omega)) i ≤ 1 / (2 * (n : ℝ) - 4) := by
  have hn2 : 2 ≤ n := by omega
  have hneF : ∀ a b : Fin (2 * n - 1), a.1 ≠ b.1 → a ≠ b :=
    fun _ _ h he => h (congrArg Fin.val he)
  have heq_other : ∀ j : Fin (2 * n - 1), 3 ≤ j.1 →
      shapleyValue (advF0 n hn2) j = shapleyValue (advF0 n hn2) i := by
    intro j hj
    let ki : ℕ := (i.1 - 1) / 2
    let kj : ℕ := (j.1 - 1) / 2
    have hki_ge : 1 ≤ ki := by omega
    have hkj_ge : 1 ≤ kj := by omega
    have hki_lt : ki < n - 1 := by omega
    have hkj_lt : kj < n - 1 := by omega
    let s1 : Equiv.Perm (Fin (2 * n - 1)) :=
      Equiv.swap (⟨2 * kj + 1, by omega⟩ : Fin (2 * n - 1)) ⟨2 * ki + 1, by omega⟩
    let s2 : Equiv.Perm (Fin (2 * n - 1)) :=
      Equiv.swap (⟨2 * kj + 2, by omega⟩ : Fin (2 * n - 1)) ⟨2 * ki + 2, by omega⟩
    have hfix_s1 (x : Fin (2 * n - 1)) (h1 : x.1 ≠ 2 * kj + 1) (h2 : x.1 ≠ 2 * ki + 1) :
        s1 x = x := Equiv.swap_apply_of_ne_of_ne (hneF _ _ h1) (hneF _ _ h2)
    have hfix_s2 (x : Fin (2 * n - 1)) (h1 : x.1 ≠ 2 * kj + 2) (h2 : x.1 ≠ 2 * ki + 2) :
        s2 x = x := Equiv.swap_apply_of_ne_of_ne (hneF _ _ h1) (hneF _ _ h2)
    let swapPairs : Equiv.Perm (Fin (2 * n - 1)) :=
      if kj = ki then Equiv.refl _ else s1.trans s2
    let j1 : Fin (2 * n - 1) := swapPairs j
    let swapIn : Equiv.Perm (Fin (2 * n - 1)) :=
      if j1 = i then Equiv.refl _
      else Equiv.swap (⟨2 * ki + 1, by omega⟩ : Fin (2 * n - 1)) ⟨2 * ki + 2, by omega⟩
    let τ : Equiv.Perm (Fin (2 * n - 1)) := swapPairs.trans swapIn
    have hswapPairs_inv : ∀ (x : Fin (2 * n - 1) → Bool),
        advF0 n hn2 (x ∘ swapPairs) = advF0 n hn2 x := by
      intro x
      by_cases hkj_eq : kj = ki
      · simp [swapPairs, hkj_eq]
      · have h0 : swapPairs ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          simp only [swapPairs, hkj_eq, ↓reduceIte, Equiv.trans_apply]
          rw [hfix_s1 _ (by dsimp; omega) (by dsimp; omega),
              hfix_s2 _ (by dsimp; omega) (by dsimp; omega)]
        have h1 : swapPairs ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
          simp only [swapPairs, hkj_eq, ↓reduceIte, Equiv.trans_apply]
          rw [hfix_s1 _ (by dsimp; omega) (by dsimp; omega),
              hfix_s2 _ (by dsimp; omega) (by dsimp; omega)]
        let πk : Equiv.Perm (Fin (n - 1)) := Equiv.swap ⟨kj, hkj_lt⟩ ⟨ki, hki_lt⟩
        have hpair : ∀ k : Fin (n - 1),
            swapPairs ⟨2 * k.1 + 1, by omega⟩ = ⟨2 * (πk k).1 + 1, by omega⟩ ∧
            swapPairs ⟨2 * k.1 + 2, by omega⟩ = ⟨2 * (πk k).1 + 2, by omega⟩ := by
          intro k
          simp only [swapPairs, hkj_eq, ↓reduceIte, Equiv.trans_apply, πk]
          by_cases hk1 : k = ⟨kj, hkj_lt⟩
          · subst hk1; simp only [Equiv.swap_apply_left]; constructor
            · rw [show s1 ⟨2 * kj + 1, by omega⟩ = ⟨2 * ki + 1, by omega⟩ from
                Equiv.swap_apply_left _ _,
                hfix_s2 _ (by dsimp; omega) (by dsimp; omega)]
            · rw [hfix_s1 _ (by dsimp; omega) (by dsimp; omega)]
              exact Equiv.swap_apply_left _ _
          · by_cases hk2 : k = ⟨ki, hki_lt⟩
            · subst hk2; simp only [Equiv.swap_apply_right]; constructor
              · rw [show s1 ⟨2 * ki + 1, by omega⟩ = ⟨2 * kj + 1, by omega⟩ from
                  Equiv.swap_apply_right _ _,
                  hfix_s2 _ (by dsimp; omega) (by dsimp; omega)]
              · rw [hfix_s1 _ (by dsimp; omega) (by dsimp; omega)]
                exact Equiv.swap_apply_right _ _
            · have hk1v : k.1 ≠ kj := fun h => hk1 (Fin.ext h)
              have hk2v : k.1 ≠ ki := fun h => hk2 (Fin.ext h)
              simp only [Equiv.swap_apply_of_ne_of_ne hk1 hk2]; constructor
              · rw [hfix_s1 _ (by dsimp; omega) (by dsimp; omega),
                    hfix_s2 _ (by dsimp; omega) (by dsimp; omega)]
              · rw [hfix_s1 _ (by dsimp; omega) (by dsimp; omega),
                    hfix_s2 _ (by dsimp; omega) (by dsimp; omega)]
        have hm : ∀ b : Bool, advPairCount n (x ∘ swapPairs) b = advPairCount n x b := by
          intro b; unfold advPairCount
          refine Finset.card_bij (fun k _ => πk k) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
              (hpair k).1, (hpair k).2] at hk ⊢; exact hk
          · intro k₁ _ k₂ _ hEq; exact πk.injective hEq
          · intro k hk
            refine ⟨πk.symm k, ?_, πk.apply_symm_apply k⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
              (hpair (πk.symm k)).1, (hpair (πk.symm k)).2, Equiv.apply_symm_apply] at hk ⊢
            exact hk
        unfold advF0
        simp only [hm true, hm false, Function.comp_apply, h0, h1]
    have hswapIn_inv : ∀ (x : Fin (2 * n - 1) → Bool),
        advF0 n hn2 (x ∘ swapIn) = advF0 n hn2 x := by
      intro x
      by_cases hji : j1 = i
      · simp [swapIn, hji]
      · have h0 : swapIn ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          simp only [swapIn, hji, ↓reduceIte]
          exact Equiv.swap_apply_of_ne_of_ne (hneF _ _ (by dsimp; omega))
            (hneF _ _ (by dsimp; omega))
        have h1 : swapIn ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
          simp only [swapIn, hji, ↓reduceIte]
          exact Equiv.swap_apply_of_ne_of_ne (hneF _ _ (by dsimp; omega))
            (hneF _ _ (by dsimp; omega))
        have hm : ∀ b : Bool, advPairCount n (x ∘ swapIn) b = advPairCount n x b := by
          intro b; unfold advPairCount
          apply congrArg Finset.card; ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
            swapIn, hji, ↓reduceIte]
          by_cases hk : k.1 = ki
          · have hk1 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * n - 1)) = ⟨2 * ki + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hk2 : (⟨2 * k.1 + 2, by omega⟩ : Fin (2 * n - 1)) = ⟨2 * ki + 2, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hk1, hk2, Equiv.swap_apply_left, Equiv.swap_apply_right, and_comm]
          · rw [Equiv.swap_apply_of_ne_of_ne (hneF _ _ (by dsimp; omega))
                  (hneF _ _ (by dsimp; omega)),
                Equiv.swap_apply_of_ne_of_ne (hneF _ _ (by dsimp; omega))
                  (hneF _ _ (by dsimp; omega))]
        unfold advF0
        simp only [hm true, hm false, Function.comp_apply, h0, h1]
    have hτ_inv : (fun x => advF0 n hn2 (x ∘ τ)) = advF0 n hn2 := by
      funext x
      have hcomp : x ∘ τ = (x ∘ swapIn) ∘ swapPairs := by funext a; rfl
      rw [hcomp, hswapPairs_inv, hswapIn_inv]
    have hτj : τ j = i := by
      have hj_cases : j = ⟨2 * kj + 1, by omega⟩ ∨ j = ⟨2 * kj + 2, by omega⟩ := by
        by_cases hodd : j.1 % 2 = 1
        · left; exact Fin.ext (by dsimp; omega)
        · right; exact Fin.ext (by dsimp; omega)
      have hi_cases : i = ⟨2 * ki + 1, by omega⟩ ∨ i = ⟨2 * ki + 2, by omega⟩ := by
        by_cases hodd : i.1 % 2 = 1
        · left; exact Fin.ext (by dsimp; omega)
        · right; exact Fin.ext (by dsimp; omega)
      have hj1_cases : j1 = ⟨2 * ki + 1, by omega⟩ ∨ j1 = ⟨2 * ki + 2, by omega⟩ := by
        by_cases hkj_eq : kj = ki
        · have hj1_eq : j1 = j := by simp [j1, swapPairs, hkj_eq]
          rcases hj_cases with hj1 | hj2
          · left; exact hj1_eq.trans (hj1.trans (Fin.ext (by dsimp; omega)))
          · right; exact hj1_eq.trans (hj2.trans (Fin.ext (by dsimp; omega)))
        · rcases hj_cases with hj1 | hj2
          · left
            calc j1 = swapPairs ⟨2 * kj + 1, by omega⟩ := congrArg swapPairs hj1
              _ = s2 (s1 ⟨2 * kj + 1, by omega⟩) := by
                simp only [swapPairs, hkj_eq, ↓reduceIte, Equiv.trans_apply]
              _ = s2 ⟨2 * ki + 1, by omega⟩ := congrArg s2 (Equiv.swap_apply_left _ _)
              _ = ⟨2 * ki + 1, by omega⟩ := hfix_s2 _ (by dsimp; omega) (by dsimp; omega)
          · right
            calc j1 = swapPairs ⟨2 * kj + 2, by omega⟩ := congrArg swapPairs hj2
              _ = s2 (s1 ⟨2 * kj + 2, by omega⟩) := by
                simp only [swapPairs, hkj_eq, ↓reduceIte, Equiv.trans_apply]
              _ = s2 ⟨2 * kj + 2, by omega⟩ :=
                congrArg s2 (hfix_s1 _ (by dsimp; omega) (by dsimp; omega))
              _ = ⟨2 * ki + 2, by omega⟩ := Equiv.swap_apply_left _ _
      change swapIn j1 = i
      by_cases hji : j1 = i
      · simp [swapIn, hji]
      · simp only [swapIn, hji, ↓reduceIte]
        rcases hj1_cases with hA | hA <;> rcases hi_cases with hB | hB
        · exact absurd (hA.trans hB.symm) hji
        · rw [hA, Equiv.swap_apply_left]; exact hB.symm
        · rw [hA, Equiv.swap_apply_right]; exact hB.symm
        · exact absurd (hA.trans hB.symm) hji
    have hperm := shapleyValue_comp_perm (advF0 n hn2) τ.symm j
    have hτ_symm_inv : (fun x => advF0 n hn2 (x ∘ τ.symm)) = advF0 n hn2 := by
      funext x
      have h1 := congrFun hτ_inv (x ∘ τ.symm)
      simpa [Function.comp_assoc] using h1.symm
    rw [hτ_symm_inv, Equiv.symm_symm, hτj] at hperm
    exact hperm
  let T : Finset (Fin (2 * n - 1)) := Finset.univ.filter fun j : Fin (2 * n - 1) => 3 ≤ j.1
  have hT_card : (T.card : ℝ) = 2 * (n : ℝ) - 4 := by
    have hbij : T.card = (Finset.univ : Finset (Fin (2 * n - 4))).card := by
      refine Finset.card_bij (fun (j : Fin (2 * n - 1)) hj => (⟨j.1 - 3, by
        have := (Finset.mem_filter.1 hj).2; omega⟩ : Fin (2 * n - 4))) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hEq
        have ha3 := (Finset.mem_filter.1 ha).2
        have hb3 := (Finset.mem_filter.1 hb).2
        exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
      · intro k _
        exact ⟨⟨k.1 + 3, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
    have hc : T.card = 2 * n - 4 := by simpa using hbij
    rw [hc, Nat.cast_sub (by omega)]; push_cast; ring
  have hsum_le : ∑ j ∈ T, shapleyValue (advF0 n hn2) j ≤ 1 := by
    calc ∑ j ∈ T, shapleyValue (advF0 n hn2) j
        ≤ ∑ j : Fin (2 * n - 1), shapleyValue (advF0 n hn2) j :=
          Finset.sum_le_univ_sum_of_nonneg fun j => shapleyValue_nonneg _ j
      _ ≤ 1 := sum_shapleyValue_le_one (monotone_advF0 n hn2)
  have hsum_eq : ∑ j ∈ T, shapleyValue (advF0 n hn2) j =
      (2 * (n : ℝ) - 4) * shapleyValue (advF0 n hn2) i := by
    calc ∑ j ∈ T, shapleyValue (advF0 n hn2) j
        = ∑ _j ∈ T, shapleyValue (advF0 n hn2) i :=
          Finset.sum_congr rfl fun j hj => heq_other j (Finset.mem_filter.1 hj).2
      _ = (T.card : ℝ) * shapleyValue (advF0 n hn2) i := by simp
      _ = (2 * (n : ℝ) - 4) * shapleyValue (advF0 n hn2) i := by rw [hT_card]
  have hpos : (0 : ℝ) < 2 * (n : ℝ) - 4 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [le_div_iff₀ hpos, mul_comm]
  linarith

/-! ### Theorem 23 (Adversarial 2-to-1 Minor) -/

/-- **Theorem 23 (Adversarial 2-to-1 Minor)** (Brakensiek--Guruswami--Sandeep, ICALP 2021):
For every integer `n ≥ 2`, there exist monotone Boolean functions `f : (Fin (2 * n) → Bool) → Bool`
and `g : (Fin n → Bool) → Bool` such that `g = minorOf f (canonicalTwoToOne n)` (with
`canonicalTwoToOne n : i ↦ ⌊i / 2⌋`), and for all `n ≥ 200`:
1. `Φ_g(0) ≥ 1 / 100` (`Ω(1)`), and `Φ_g(j) ≤ 1 / (n - 1)` (`O(1 / n) = o(1)`) for all `j ≠ 0`;
2. `Φ_f(2) ≥ 1 / 10` (`Ω(1)`), and `Φ_f(i) ≤ 30 / n` (`O(1 / n) = o(1)`) for all `i ≠ 2`. -/
theorem theorem23_adversarial_minor :
    ∃ (f : ∀ n ≥ 2, (Fin (2 * n) → Bool) → Bool) (g : ∀ n ≥ 2, (Fin n → Bool) → Bool),
      (∀ n (hn : 2 ≤ n), Monotone (f n hn) ∧ Monotone (g n hn) ∧
        minorOf (f n hn) (canonicalTwoToOne n) = g n hn) ∧
      (∀ n (hn : 200 ≤ n),
        (1 : ℝ) / 100 ≤ shapleyValue (g n (by omega)) ⟨0, by omega⟩ ∧
        (∀ j : Fin n, j.1 ≠ 0 → shapleyValue (g n (by omega)) j ≤ 1 / ((n : ℝ) - 1)) ∧
        (1 : ℝ) / 10 ≤ shapleyValue (f n (by omega)) ⟨2, by omega⟩ ∧
        (∀ i : Fin (2 * n), i.1 ≠ 2 → shapleyValue (f n (by omega)) i ≤ 30 / (n : ℝ))) := by
  refine ⟨fun n hn => advF n hn, fun n _ => advG n, ?_, ?_⟩
  · intro n hn
    exact ⟨monotone_advF n hn, monotone_advG n, minorOf_advF_eq_advG n hn⟩
  · intro n hn
    have hshift := shapleyValue_advF_eq n (by omega)
    refine ⟨shapleyValue_advG_zero_ge n hn,
      fun j hj => shapleyValue_advG_pos_le n (by omega) j hj, ?_, ?_⟩
    · have h2 := hshift.2.2 ⟨1, by omega⟩ (by dsimp; omega)
      rw [show (⟨2, by omega⟩ : Fin (2 * n)) = ⟨(⟨1, by omega⟩ : Fin (2 * n - 1)).1 + 1, by omega⟩
        from rfl, h2]
      exact shapleyValue_advF0_one_ge n hn
    · intro i hi2
      by_cases hi0 : i.1 = 0
      · have hiEq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hiEq, hshift.2.1]
        have h25 := shapleyValue_advF0_zero_le n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have : (25 : ℝ) / (n : ℝ) ≤ 30 / (n : ℝ) := by gcongr; norm_num
        exact h25.trans this
      · by_cases hi1 : i.1 = 1
        · have hiEq : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [hiEq, hshift.1]
          positivity
        · by_cases hi3 : i.1 = 3
          · have h3 := hshift.2.2 ⟨2, by omega⟩ (by dsimp; omega)
            have hiEq : i = ⟨(⟨2, by omega⟩ : Fin (2 * n - 1)).1 + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hiEq, h3]
            exact shapleyValue_advF0_two_le n hn
          · let t : Fin (2 * n - 1) := ⟨i.1 - 1, by omega⟩
            have ht_eq : (⟨t.1 + 1, by omega⟩ : Fin (2 * n)) = i := Fin.ext (by dsimp [t]; omega)
            have hsh := hshift.2.2 t (by dsimp [t]; omega)
            rw [ht_eq] at hsh
            rw [hsh]
            have hle := shapleyValue_advF0_ge3_le n (by omega) t (by dsimp [t]; omega)
            have hn200 : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have hcmp : 1 / (2 * (n : ℝ) - 4) ≤ 30 / (n : ℝ) := by
              rw [div_le_div_iff₀ (by linarith) (by linarith)]
              linarith
            exact hle.trans hcmp

end

end Papers.lipics_icalp_2021_37
