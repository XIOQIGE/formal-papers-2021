module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Roche-Newton, Audie Warren,
   "Additive and multiplicative Sidon sets", arXiv:2103.13066 (v1),
   https://arxiv.org/abs/2103.13066. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SidonSubset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Topology.Basic

import PaperLib.Combinatorics.Additive.SidonDensityPillar
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Basic
import Papers.arxiv_2103_13066.ProbabilisticSidonBounds

/-!
# Random Subset Energy Bounds and Optimality of the Combined Sidon Lower Bound

This module formalizes Section 3.1 (`\eqref{energy}`, and the optimality
analysis of `\eqref{combo}`) of Oliver Roche-Newton and Audie Warren, *"Additive and multiplicative
Sidon sets"* (`arXiv:2103.13066v1`), under standard Lean axioms together with the atomic
Kohayakawa–Lee–Rödl pillars `Nat.kohayakawa_lee_rodl_random_addSidon`,
`Nat.kohayakawa_lee_rodl_random_addSidon_subcritical`, and
`Nat.kohayakawa_lee_rodl_random_addSidon_supercritical`.

## Main declarations

* `randomIntervalAddEnergySum`, `intervalAddQuadCount`,
  `randomIntervalAddEnergySum_eq_choose_sum`,
  `randomIntervalAddEnergySum_eq_card_sq_add_choose`: quadruple-support binomial formula.
* `intervalAddQuadCount_four_ge`, `randomIntervalAddEnergySum_div_choose_le`,
  `intervalAddQuadCount_four_mul_choose_ge`,
  `max_sq_rpow_four_div_le_randomIntervalAddEnergySum_div_choose`: expected energy bounds.
* `not_exists_const_randomIntervalAddEnergySum_div_choose_eq`,
  `not_exists_const_randomIntervalAddEnergySum_div_choose_le_of_lt_half`: explicit disproofs of
  the literal `\eqref{energy}` expectation formula and `O(m^4 / n)` bound for `a < 1/2`.
* `powersetCard_Icc_floor_rpow_nonempty`, `klr_random_addSidon`,
  `tendsto_random_addSidon_floor_rpow_subcritical`,
  `tendsto_random_addSidon_floor_rpow_supercritical`,
  `exists_finset_Icc_energy_five_halves_and_addSidon_sharp`: KLR theorem and sharpness at
  `E[B] ≍ |B|^(5/2)`.
* `rpow_four_thirds_div_addEnergy_le_rpow_two_thirds_card`,
  `tendsto_energy_sidon_ratio_div_rpow_one_third_zero_of_lt_half`,
  `eventually_energy_sidon_ratio_div_rpow_one_third_lt_of_lt_half`,
  `not_eventually_exists_subset_Icc_energy_sidon_ratio_ge_of_lt_half`,
  `tendsto_random_energy_ratio_and_addSidon_subcritical`,
  `tendsto_random_energy_and_addSidon_supercritical`: refutation for `1/3 ≤ a < 1/2`,
  repaired subcritical matching for `1/2 ≤ a ≤ 2/3`, and supercritical simultaneous
  concentration for `2/3 ≤ a ≤ 1`.

## Source correspondence

* Section 3.1, Theorem 3.2 (`\label{thm:KLR}`, lines 400–407):
  `klr_random_addSidon`,
  `tendsto_random_addSidon_floor_rpow_subcritical`,
  `tendsto_random_addSidon_floor_rpow_supercritical`.
* Section 3.1, `\eqref{energy}` and transition `E_+(B) ≈ |B|^{5/2}` (lines 411–417):
  `randomIntervalAddEnergySum_eq_card_sq_add_choose`,
  `randomIntervalAddEnergySum_div_choose_le`,
  `max_sq_rpow_four_div_le_randomIntervalAddEnergySum_div_choose`,
  `not_exists_const_randomIntervalAddEnergySum_div_choose_eq`,
  `not_exists_const_randomIntervalAddEnergySum_div_choose_le_of_lt_half`,
  `exists_finset_Icc_energy_five_halves_and_addSidon_sharp`,
  `tendsto_random_energy_and_addSidon_supercritical`.
* Section 3.1, subcritical matching and `1/3 ≤ a < 1/2` erratum (lines 418–422):
  `rpow_four_thirds_div_addEnergy_le_rpow_two_thirds_card`,
  `tendsto_energy_sidon_ratio_div_rpow_one_third_zero_of_lt_half`,
  `eventually_energy_sidon_ratio_div_rpow_one_third_lt_of_lt_half`,
  `not_eventually_exists_subset_Icc_energy_sidon_ratio_ge_of_lt_half`,
  `tendsto_random_energy_ratio_and_addSidon_subcritical`.

## Formalization Notes

In Section 3.1 (`\eqref{energy}` and lines 418–422), `\binom{n-4}{m-4}/\binom{n}{m}` omits the
`2 m^2 - m` trivial quadruples, which dominate `m^4 / n` when `1/3 ≤ a < 1/2`; see
`README.md#formalization-notes` (Item 1).
-/

public section

namespace Papers.arxiv_2103_13066

open Filter Finset Topology
open scoped Pointwise Combinatorics.Additive

/-- Total additive energy summed over all `m`-element subsets `B ⊆ Finset.Icc 1 n`. -/
def randomIntervalAddEnergySum (n m : ℕ) : ℕ := ∑ B ∈ (Finset.Icc 1 n).powersetCard m, E[B]

/-- Unapplied definitional equality for `randomIntervalAddEnergySum`. -/
theorem randomIntervalAddEnergySum_def :
    randomIntervalAddEnergySum = fun n m ↦ ∑ B ∈ (Finset.Icc 1 n).powersetCard m, E[B] := by
  funext n m; rw [randomIntervalAddEnergySum]

/-- Applied evaluation rule for `randomIntervalAddEnergySum`. -/
@[simp] theorem randomIntervalAddEnergySum_apply (n m : ℕ) :
    randomIntervalAddEnergySum n m = ∑ B ∈ (Finset.Icc 1 n).powersetCard m, E[B] := by
  rw [randomIntervalAddEnergySum]

/-- Count of additive quadruples in `(Finset.Icc 1 n) ^ 4` with `#({a, b, c, d} : Finset ℕ) = k`. -/
def intervalAddQuadCount (n k : ℕ) : ℕ :=
  #{q ∈ ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n)) |
      q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ #({q.1.1, q.1.2, q.2.1, q.2.2} : Finset ℕ) = k}

/-- Unapplied definitional equality for `intervalAddQuadCount`. -/
theorem intervalAddQuadCount_def :
    intervalAddQuadCount = fun n k ↦
      #{q ∈ ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n)) |
          q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ #({q.1.1, q.1.2, q.2.1, q.2.2} : Finset ℕ) = k} := by
  funext n k; rw [intervalAddQuadCount]

/-- Applied evaluation rule for `intervalAddQuadCount`. -/
@[simp] theorem intervalAddQuadCount_apply (n k : ℕ) :
    intervalAddQuadCount n k =
      #{q ∈ ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n)) |
          q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ #({q.1.1, q.1.2, q.2.1, q.2.2} : Finset ℕ) = k} := by
  rw [intervalAddQuadCount]

private lemma card_offDiag_Icc (n : ℕ) : #(Finset.Icc 1 n).offDiag = n * (n - 1) := by
  rw [offDiag_card, Nat.card_Icc, show n + 1 - 1 = n by omega, Nat.mul_sub_left_distrib, mul_one]

private lemma card_pair_quad_le_two {a b c d : ℕ} (h : (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    #({a, b, c, d} : Finset ℕ) ≤ 2 :=
  (card_le_card (t := {a, b}) fun _ hw ↦ by
    simp only [mem_insert, mem_singleton] at hw ⊢
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto).trans ((card_insert_le _ _).trans (by simp))

private lemma intervalAddQuadCount_one (n : ℕ) : intervalAddQuadCount n 1 = n := by
  rw [intervalAddQuadCount_apply]; let I := Finset.Icc 1 n
  have hEq : (((I ×ˢ I) ×ˢ (I ×ˢ I)).filter fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
      #({q.1.1, q.1.2, q.2.1, q.2.2} : Finset ℕ) = 1) = I.image fun a ↦ ((a, a), (a, a)) := by
    ext ⟨⟨a, b⟩, c, d⟩; simp only [mem_filter, mem_product, mem_image]
    refine ⟨fun ⟨⟨⟨ha, _⟩, _⟩, _, hc⟩ ↦ ?_, fun ⟨x, hx, hE⟩ ↦ ?_⟩
    · obtain ⟨z, hz⟩ := card_eq_one.mp hc
      have hm : ∀ w ∈ ({a, b, c, d} : Finset ℕ), w = z := fun _ hw ↦ mem_singleton.mp (hz ▸ hw)
      exact ⟨z, hm a (by simp) ▸ ha, by
        rw [hm a (by simp), hm b (by simp), hm c (by simp), hm d (by simp)]⟩
    · simp only [Prod.ext_iff] at hE; rcases hE with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨⟨⟨hx, hx⟩, ⟨hx, hx⟩⟩, rfl, by simp⟩
  rw [hEq, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).1).1),
    Nat.card_Icc]; omega

private lemma intervalAddQuadCount_two (n : ℕ) : intervalAddQuadCount n 2 = 2 * n * (n - 1) := by
  rw [intervalAddQuadCount_apply]; let I := Finset.Icc 1 n
  let S₁ := I.offDiag.image fun p ↦ (p, p); let S₂ := I.offDiag.image fun p ↦ (p, p.swap)
  have hdisj : Disjoint S₁ S₂ := disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp h1; obtain ⟨⟨c, d⟩, _, hE⟩ := mem_image.mp h2
    simp only [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap] at hE
    exact (mem_offDiag.mp hp).2.2 (by omega)
  have hEq : (((I ×ˢ I) ×ˢ (I ×ˢ I)).filter fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
      #({q.1.1, q.1.2, q.2.1, q.2.2} : Finset ℕ) = 2) = S₁ ∪ S₂ := by
    ext ⟨⟨a, b⟩, c, d⟩
    simp only [mem_filter, mem_product, mem_union, mem_image, mem_offDiag, S₁, S₂]
    refine ⟨fun ⟨⟨⟨ha, hb⟩, _⟩, habcd, hc2⟩ ↦ ?_, ?_⟩
    · have htriv : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
        by_contra hnt
        have h3 := three_le_card_support_of_nonTrivialAddQuadruple (by exact_mod_cast habcd)
          fun hr ↦ hr.elim
            (fun ⟨h1, h2⟩ ↦ hnt (Or.inl ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩))
            (fun ⟨h1, h2⟩ ↦ hnt (Or.inr ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩))
        rw [← show (({a, b, c, d} : Finset ℕ).image (Nat.cast : ℕ → ℝ)) =
          {(a : ℝ), (b : ℝ), (c : ℝ), (d : ℝ)} by simp,
          card_image_of_injective _ Nat.cast_injective] at h3; omega
      have hab : a ≠ b := fun h ↦ by
        subst h; rcases htriv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hc2
      rcases htriv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨(a, b), ⟨ha, hb, hab⟩, rfl⟩
      · exact Or.inr ⟨(a, b), ⟨ha, hb, hab⟩, rfl⟩
    · rintro (⟨⟨x, y⟩, ⟨ha, hb, hab⟩, hE⟩ | ⟨⟨x, y⟩, ⟨ha, hb, hab⟩, hE⟩) <;>
          simp only [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap] at hE <;>
          rcases hE with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · exact ⟨⟨⟨ha, hb⟩, ⟨ha, hb⟩⟩, rfl, by
          rw [show ({x, y, x, y} : Finset ℕ) = {x, y} by
            ext; simp only [mem_insert, mem_singleton]; tauto, card_pair hab]⟩
      · exact ⟨⟨⟨ha, hb⟩, ⟨hb, ha⟩⟩, add_comm x y, by
          rw [show ({x, y, y, x} : Finset ℕ) = {x, y} by
            ext; simp only [mem_insert, mem_singleton]; tauto, card_pair hab]⟩
  rw [hEq, card_union_of_disjoint hdisj,
    card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), card_offDiag_Icc]; ring

private lemma intervalAddQuadCount_three_le (n : ℕ) :
    intervalAddQuadCount n 3 ≤ 2 * n * (n - 1) := by
  rw [intervalAddQuadCount_apply]; let I := Finset.Icc 1 n
  let Q3 := ((I ×ˢ I) ×ˢ (I ×ˢ I)).filter fun q ↦
    q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ #({q.1.1, q.1.2, q.2.1, q.2.2} : Finset ℕ) = 3
  let Q3L := Q3.filter fun q ↦ q.1.1 = q.1.2; let Q3R := Q3.filter fun q ↦ q.2.1 = q.2.2
  have hsub : Q3 ⊆ Q3L ∪ Q3R := fun ⟨⟨a, b⟩, c, d⟩ hq ↦ by
    obtain ⟨_, habcd, hc3⟩ := mem_filter.mp hq; dsimp only at habcd hc3
    by_cases hab : a = b; · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hq, hab⟩))
    · refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨hq, ?_⟩)); by_contra hcd
      have hac : a ≠ c := fun h ↦ by
        have h2 : #({a, b, c, d} : Finset ℕ) ≤ 2 := card_pair_quad_le_two (Or.inl ⟨h, by omega⟩)
        omega
      have had : a ≠ d := fun h ↦ by
        have h2 : #({a, b, c, d} : Finset ℕ) ≤ 2 := card_pair_quad_le_two (Or.inr ⟨h, by omega⟩)
        omega
      have h4 : #({a, b, c, d} : Finset ℕ) = 4 := by
        rw [card_insert_of_notMem (by simp [hab, hac, had]),
          card_insert_of_notMem (by simp; omega), card_pair hcd]
      omega
  have hL : #Q3L ≤ #I.offDiag := card_le_card_of_injOn Prod.snd (fun q hq ↦ by
    obtain ⟨hqQ, hab⟩ := mem_filter.mp (mem_coe.mp hq); obtain ⟨hp, _, hc3⟩ := mem_filter.mp hqQ
    obtain ⟨hc, hd⟩ := mem_product.mp (mem_product.mp hp).2
    refine mem_coe.mpr (mem_offDiag.mpr ⟨hc, hd, fun h ↦ ?_⟩)
    have h2 : #({q.1.1, q.1.2, q.2.1, q.2.2} : Finset ℕ) ≤ 2 :=
      (card_le_card (t := {q.1.1, q.2.1}) fun _ hw ↦ by
        simp only [mem_insert, mem_singleton] at hw ⊢; omega).trans
        ((card_insert_le _ _).trans (by simp))
    omega) fun ⟨⟨a₁, _⟩, _⟩ h₁ ⟨⟨a₂, _⟩, _⟩ h₂ hEq ↦ by
      obtain ⟨hq₁, hab₁⟩ := mem_filter.mp (mem_coe.mp h₁)
      obtain ⟨hq₂, hab₂⟩ := mem_filter.mp (mem_coe.mp h₂)
      obtain ⟨_, hadd₁, _⟩ := mem_filter.mp hq₁; obtain ⟨_, hadd₂, _⟩ := mem_filter.mp hq₂
      dsimp only at hab₁ hab₂ hadd₁ hadd₂ hEq; subst hEq
      obtain rfl : a₁ = a₂ := (by omega); subst hab₁ hab₂; rfl
  have hR : #Q3R ≤ #Q3L := card_le_card_of_injOn (fun q ↦ (q.2, q.1)) (fun q hq ↦ by
    obtain ⟨hqQ, hcd⟩ := mem_filter.mp (mem_coe.mp hq)
    obtain ⟨hp, hadd, hc3⟩ := mem_filter.mp hqQ; obtain ⟨h12, h34⟩ := mem_product.mp hp
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h34, h12⟩, hadd.symm, by
      rwa [show ({q.2.1, q.2.2, q.1.1, q.1.2} : Finset ℕ) = {q.1.1, q.1.2, q.2.1, q.2.2} by
        ext; simp only [mem_insert, mem_singleton]; tauto]⟩, hcd⟩))
    fun _ _ _ _ hEq ↦ by rcases Prod.mk.inj hEq with ⟨h1, h2⟩; exact Prod.ext h2 h1
  exact (card_le_card hsub).trans ((card_union_le Q3L Q3R).trans
    ((Nat.add_le_add hL (hR.trans hL)).trans_eq (by rw [card_offDiag_Icc]; ring)))

private lemma intervalAddQuadCount_four_le (n : ℕ) :
    intervalAddQuadCount n 4 ≤ n * (n - 1) * (n - 2) := by
  rw [intervalAddQuadCount_apply]; let I := Finset.Icc 1 n
  let Q4 := ((I ×ˢ I) ×ˢ (I ×ˢ I)).filter fun q ↦
    q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ #({q.1.1, q.1.2, q.2.1, q.2.2} : Finset ℕ) = 4
  let cod := I.sigma fun a ↦ (I.erase a).sigma fun b ↦ (I.erase a).erase b
  let f : (ℕ × ℕ) × (ℕ × ℕ) → Σ _ : ℕ, Σ _ : ℕ, ℕ := fun q ↦ ⟨q.1.1, ⟨q.1.2, q.2.1⟩⟩
  have hle3 : ∀ x y z w : ℕ, (x = y ∨ x = z ∨ y = z) → #({x, y, z, w} : Finset ℕ) ≤ 3 := by
    intro x y z w h
    have h3 : ∀ a b c : ℕ, #({a, b, c} : Finset ℕ) ≤ 3 := fun _ _ _ ↦
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
    rcases h with rfl | rfl | rfl
    · exact (card_le_card (t := {x, z, w}) fun _ h ↦ by simp at h ⊢; tauto).trans (h3 _ _ _)
    · exact (card_le_card (t := {x, y, w}) fun _ h ↦ by simp at h ⊢; tauto).trans (h3 _ _ _)
    · exact (card_le_card (t := {x, y, w}) fun _ h ↦ by simp at h ⊢; tauto).trans (h3 _ _ _)
  have hf_maps : Set.MapsTo f (Q4 : Set ((ℕ × ℕ) × (ℕ × ℕ)))
      (cod : Set (Σ _ : ℕ, Σ _ : ℕ, ℕ)) := fun ⟨⟨a, b⟩, c, d⟩ hq ↦ by
    obtain ⟨hprod, _, hc4⟩ := mem_filter.mp (mem_coe.mp hq); dsimp only at hc4
    obtain ⟨⟨ha, hb⟩, hc, _⟩ := (mem_product.mp hprod).imp mem_product.mp mem_product.mp
    simp only [f, mem_coe, cod, mem_sigma, mem_erase]
    exact ⟨ha, ⟨fun h ↦ by have := hle3 a b c d (Or.inl h.symm); omega, hb⟩,
      fun h ↦ by have := hle3 a b c d (Or.inr (Or.inr h.symm)); omega,
      fun h ↦ by have := hle3 a b c d (Or.inr (Or.inl h.symm)); omega, hc⟩
  have hf_inj : Set.InjOn f (Q4 : Set ((ℕ × ℕ) × (ℕ × ℕ))) :=
    fun ⟨⟨a₁, b₁⟩, c₁, d₁⟩ h₁ ⟨⟨a₂, b₂⟩, c₂, d₂⟩ h₂ hEq ↦ by
      obtain ⟨_, hadd₁, _⟩ := mem_filter.mp (mem_coe.mp h₁)
      obtain ⟨_, hadd₂, _⟩ := mem_filter.mp (mem_coe.mp h₂)
      dsimp only [f] at hadd₁ hadd₂ hEq; cases hEq; obtain rfl : d₁ = d₂ := (by omega); rfl
  have hI : #I = n := by simp [I]
  refine (card_le_card_of_injOn f hf_maps hf_inj).trans_eq ?_
  simp only [cod, card_sigma]
  calc ∑ a ∈ I, ∑ b ∈ I.erase a, #((I.erase a).erase b)
      = ∑ a ∈ I, ∑ _b ∈ I.erase a, (n - 2) := sum_congr rfl fun a ha ↦ sum_congr rfl
        fun b hb ↦ by rw [card_erase_of_mem hb, card_erase_of_mem ha, hI]; omega
    _ = ∑ a ∈ I, (n - 1) * (n - 2) := sum_congr rfl fun a ha ↦ by
        simp only [sum_const, smul_eq_mul, card_erase_of_mem ha, hI]
    _ = n * (n - 1) * (n - 2) := by simp only [sum_const, smul_eq_mul, hI]; ring

/-- Exact quadruple-support binomial formula for `randomIntervalAddEnergySum n m` (`4 ≤ m`). -/
theorem randomIntervalAddEnergySum_eq_choose_sum {n m : ℕ} (hm4 : 4 ≤ m) :
    randomIntervalAddEnergySum n m =
      intervalAddQuadCount n 1 * (n - 1).choose (m - 1) +
        intervalAddQuadCount n 2 * (n - 2).choose (m - 2) +
        intervalAddQuadCount n 3 * (n - 3).choose (m - 3) +
        intervalAddQuadCount n 4 * (n - 4).choose (m - 4) := by
  rw [randomIntervalAddEnergySum_apply]; let I := Finset.Icc 1 n
  let Q := ((I ×ˢ I) ×ˢ (I ×ˢ I)).filter fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2
  have hI : #I = n := by simp [I]
  have hfilter : ∀ B ∈ I.powersetCard m,
      ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2) =
        Q.filter (quadSupport · ⊆ B) := fun B hB ↦ by
    have hBI : B ⊆ I := (mem_powersetCard.mp hB).1
    ext q; simp only [Q, mem_filter, mem_product, quadSupport_subset_iff]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, h3, h4⟩, hab⟩ ↦
        ⟨⟨⟨⟨hBI h1, hBI h2⟩, hBI h3, hBI h4⟩, hab⟩, h1, h2, h3, h4⟩,
      fun ⟨⟨_, hab⟩, h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3, h4⟩, hab⟩⟩
  have hswap : ∑ B ∈ I.powersetCard m, E[B] =
      ∑ q ∈ Q, #((I.powersetCard m).filter (quadSupport q ⊆ ·)) :=
    (sum_congr rfl fun B hB ↦ by
      rw [Finset.addEnergy_eq_card_filter B B, hfilter B hB, card_filter]).trans
      (sum_comm.trans (sum_congr rfl fun _ _ ↦ (card_filter _ _).symm))
  have hfib : ∑ q ∈ Q, #((I.powersetCard m).filter (quadSupport q ⊆ ·)) =
      ∑ k ∈ ({1, 2, 3, 4} : Finset ℕ), intervalAddQuadCount n k * (n - k).choose (m - k) := by
    have hmaps : ∀ q ∈ Q, #(quadSupport q) ∈ ({1, 2, 3, 4} : Finset ℕ) := fun q _ ↦ by
      have hpos : 1 ≤ #(quadSupport q) := card_pos.mpr ⟨q.1.1, by simp [quadSupport_apply]⟩
      have hle4 := card_quadSupport_le_four q; simp only [mem_insert, mem_singleton]; omega
    rw [← sum_fiberwise_of_maps_to hmaps
      (fun q ↦ #((I.powersetCard m).filter (quadSupport q ⊆ ·)))]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_le_m : k ≤ m := by simp only [mem_insert, mem_singleton] at hk; omega
    have hterm : ∑ q ∈ Q with #(quadSupport q) = k,
        #((I.powersetCard m).filter (quadSupport q ⊆ ·)) =
          ∑ q ∈ Q with #(quadSupport q) = k, (n - k).choose (m - k) :=
      sum_congr rfl fun q hq ↦ by
        obtain ⟨hqQ, hqc⟩ := mem_filter.mp hq
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (mem_product.mp (mem_filter.mp hqQ).1).imp
          mem_product.mp mem_product.mp
        rw [Finset.card_filter_powersetCard_subset _ I m
          (quadSupport_subset_iff.mpr ⟨h1, h2, h3, h4⟩) (hqc ▸ hk_le_m), hI, hqc]
    rw [hterm, sum_const, smul_eq_mul, intervalAddQuadCount_apply]
    congr 2; ext q; simp only [Q, mem_filter, quadSupport_apply]; tauto
  rw [hswap, hfib]; simp [sum_insert, sum_singleton, add_assoc]

private lemma choose_step {n m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    (n - (k - 1)) * (n - k).choose (m - k) =
      (m - (k - 1)) * (n - (k - 1)).choose (m - (k - 1)) := by
  have h := Nat.add_one_mul_choose_eq (n - k) (m - k)
  rw [show n - k + 1 = n - (k - 1) by omega, show m - k + 1 = m - (k - 1) by omega] at h
  linarith

private lemma choose_three_id {n m : ℕ} (hm3 : 3 ≤ m) (hmn : m ≤ n) :
    n * (n - 1) * (n - 2) * (n - 3).choose (m - 3) = m * (m - 1) * (m - 2) * n.choose m := by
  have h1 := choose_step (k := 1) (by omega) (by omega) hmn
  have h2 := choose_step (k := 2) (by omega) (by omega) hmn
  have h3 := choose_step (k := 3) (by omega) hm3 hmn
  simp only [Nat.sub_self, Nat.sub_zero] at h1
  rw [mul_assoc (n * (n - 1)), h3, show n * (n - 1) * ((m - 2) * (n - 2).choose (m - 2)) =
    (m - 2) * (n * ((n - 1) * (n - 2).choose (m - 2))) by ring, h2,
    show (m - 2) * (n * ((m - 1) * (n - 1).choose (m - 1))) =
      (m - 1) * (m - 2) * (n * (n - 1).choose (m - 1)) by ring, h1]; ring

private lemma choose_four_id {n m : ℕ} (hm4 : 4 ≤ m) (hmn : m ≤ n) :
    n * (n - 1) * (n - 2) * (n - 3) * (n - 4).choose (m - 4) =
      m * (m - 1) * (m - 2) * (m - 3) * n.choose m := by
  rw [mul_assoc (n * (n - 1) * (n - 2)), choose_step (k := 4) (by omega) hm4 hmn,
    show n * (n - 1) * (n - 2) * ((m - 3) * (n - 3).choose (m - 3)) =
      (m - 3) * (n * (n - 1) * (n - 2) * (n - 3).choose (m - 3)) by ring,
    choose_three_id (by omega) hmn]; ring

/-- Simplified formula separating trivial (`k ≤ 2`) and non-trivial (`k ∈ {3, 4}`) quadruples. -/
theorem randomIntervalAddEnergySum_eq_card_sq_add_choose {n m : ℕ} (hm4 : 4 ≤ m) (hmn : m ≤ n) :
    randomIntervalAddEnergySum n m =
      (2 * m ^ 2 - m) * n.choose m + intervalAddQuadCount n 3 * (n - 3).choose (m - 3) +
        intervalAddQuadCount n 4 * (n - 4).choose (m - 4) := by
  rw [randomIntervalAddEnergySum_eq_choose_sum hm4,
    intervalAddQuadCount_one, intervalAddQuadCount_two]
  have h1 := choose_step (k := 1) (by omega) (by omega) hmn
  have h2 := choose_step (k := 2) (by omega) (by omega) hmn
  simp only [Nat.sub_self, Nat.sub_zero] at h1 h2
  have htriv : m + 2 * m * (m - 1) = 2 * m ^ 2 - m := by
    rcases m with _ | k; · omega
    · simp only [Nat.add_sub_cancel]; ring_nf; omega
  rw [show n * (n - 1).choose (m - 1) + 2 * n * (n - 1) * (n - 2).choose (m - 2) =
      (m + 2 * m * (m - 1)) * n.choose m by
    rw [show 2 * n * (n - 1) * (n - 2).choose (m - 2) =
      2 * n * ((n - 1) * (n - 2).choose (m - 2)) by ring, h2,
      show n * (n - 1).choose (m - 1) + 2 * n * ((m - 1) * (n - 1).choose (m - 1)) =
        (1 + 2 * (m - 1)) * (n * (n - 1).choose (m - 1)) by ring, h1]; ring, htriv]

/-- Lower bound on 4-element-support additive quadruples in `Finset.Icc 1 n` for `8 ≤ n`. -/
theorem intervalAddQuadCount_four_ge {n : ℕ} (hn : 8 ≤ n) :
    n ^ 3 ≤ 3375 * intervalAddQuadCount n 4 := by
  rw [intervalAddQuadCount_apply]; set t : ℕ := n / 8; have ht : 1 ≤ t := by omega
  let D := Finset.Icc 1 t ×ˢ (Finset.Icc (2 * t + 1) (3 * t) ×ˢ Finset.Icc (4 * t + 1) (5 * t))
  let f : ℕ × ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun xyz ↦
    ((xyz.1, xyz.2.1 + xyz.2.2 - xyz.1), (xyz.2.1, xyz.2.2))
  have hf_maps : Set.MapsTo f (D : Set (ℕ × ℕ × ℕ))
      ((((Finset.Icc 1 n ×ˢ Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n)).filter
        fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
          #({q.1.1, q.1.2, q.2.1, q.2.2} : Finset ℕ) = 4) : Set ((ℕ × ℕ) × (ℕ × ℕ))) :=
    fun ⟨x, y, z⟩ hxyz ↦ by
      simp only [D, mem_coe, mem_product, mem_Icc] at hxyz
      rcases hxyz with ⟨⟨hx1, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
      simp only [f, mem_coe, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨⟨hx1, by omega⟩, ⟨by omega, by omega⟩⟩,
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩, by omega, by
          rw [card_insert_of_notMem (by simp; omega),
            card_insert_of_notMem (by simp; omega), card_pair (by omega)]⟩
  have hf_inj : Set.InjOn f (D : Set (ℕ × ℕ × ℕ)) := fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ hEq ↦ by
    simp only [f, Prod.mk.injEq] at hEq; rcases hEq with ⟨⟨rfl, _⟩, rfl, rfl⟩; rfl
  have hD : #D = t ^ 3 := by
    simp only [D, card_product, Nat.card_Icc]
    rw [show t + 1 - 1 = t by omega, show 3 * t + 1 - (2 * t + 1) = t by omega,
      show 5 * t + 1 - (4 * t + 1) = t by omega]; ring
  exact (Nat.pow_le_pow_left (show n ≤ 15 * t by omega) 3).trans
    ((by rw [hD]; ring : (15 * t) ^ 3 = 3375 * #D).trans_le
      (Nat.mul_le_mul_left 3375 (card_le_card_of_injOn f hf_maps hf_inj)))

private lemma addEnergy_le_card_cube (B : Finset ℕ) : E[B] ≤ #B ^ 3 := by
  rw [Finset.addEnergy_eq_card_filter]
  refine (card_le_card_of_injOn (t := (B ×ˢ B) ×ˢ B) (fun q ↦ (q.1, q.2.1))
    (fun _ hq ↦ by simp only [mem_coe, mem_filter, mem_product] at hq ⊢; exact ⟨hq.1.1, hq.1.2.1⟩)
    fun ⟨⟨a₁, b₁⟩, c₁, d₁⟩ h₁ ⟨⟨a₂, b₂⟩, c₂, d₂⟩ h₂ hEq ↦ ?_).trans_eq
    (by simp [card_product, pow_three, mul_assoc])
  simp only [mem_coe, mem_filter, Prod.mk.injEq] at h₁ h₂ hEq
  rcases hEq with ⟨⟨rfl, rfl⟩, rfl⟩; obtain rfl : d₁ = d₂ := (by omega); rfl

/-- Upper bound on the expected additive energy of uniformly random `m`-element subsets of
`Finset.Icc 1 n` for `1 ≤ m ≤ n`. -/
theorem randomIntervalAddEnergySum_div_choose_le {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (randomIntervalAddEnergySum n m : ℝ) / (n.choose m : ℝ) ≤
      4 * (m : ℝ) ^ 2 + (m : ℝ) ^ 4 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hch_pos : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmn
  rw [div_le_iff₀ hch_pos]
  by_cases hm4 : m < 4
  · have hsum_nat : randomIntervalAddEnergySum n m ≤ 4 * m ^ 2 * n.choose m := by
      rw [randomIntervalAddEnergySum_apply]
      calc ∑ B ∈ (Finset.Icc 1 n).powersetCard m, E[B]
          ≤ ∑ _B ∈ (Finset.Icc 1 n).powersetCard m, 4 * m ^ 2 := sum_le_sum fun B hB ↦
            (addEnergy_le_card_cube B).trans (by rw [(mem_powersetCard.mp hB).2]; nlinarith)
        _ = 4 * m ^ 2 * n.choose m := by simp [card_powersetCard, Nat.card_Icc, mul_comm]
    have : (randomIntervalAddEnergySum n m : ℝ) ≤ 4 * (m : ℝ) ^ 2 * (n.choose m : ℝ) := by
      exact_mod_cast hsum_nat
    nlinarith [show 0 ≤ (m : ℝ) ^ 4 / (n : ℝ) * (n.choose m : ℝ) by positivity]
  · push Not at hm4
    have hk3_le : intervalAddQuadCount n 3 * (n - 3).choose (m - 3) ≤ 2 * m ^ 2 * n.choose m :=
      Nat.le_of_mul_le_mul_left (calc
        (n - 2) * (intervalAddQuadCount n 3 * (n - 3).choose (m - 3))
            ≤ (n - 2) * (2 * n * (n - 1) * (n - 3).choose (m - 3)) := by
              gcongr; exact intervalAddQuadCount_three_le n
        _ = 2 * m * (m - 1) * (m - 2) * n.choose m := by
              rw [show (n - 2) * (2 * n * (n - 1) * (n - 3).choose (m - 3)) =
                2 * (n * (n - 1) * (n - 2) * (n - 3).choose (m - 3)) by ring,
                choose_three_id (by omega) hmn]; ring
        _ ≤ 2 * m * m * (n - 2) * n.choose m := Nat.mul_le_mul_right _
              (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le m 1)) (by omega))
        _ = (n - 2) * (2 * m ^ 2 * n.choose m) := by ring) (by omega)
    have hk4_le :
        n * (intervalAddQuadCount n 4 * (n - 4).choose (m - 4)) ≤ m ^ 4 * n.choose m := by
      have hmn3 : (m - 3) * n ≤ m * (n - 3) := by
        zify [show 3 ≤ m by omega, show 3 ≤ n by omega]; nlinarith
      exact Nat.le_of_mul_le_mul_left (calc
        (n - 3) * (n * (intervalAddQuadCount n 4 * (n - 4).choose (m - 4)))
            ≤ (n - 3) * (n * (n * (n - 1) * (n - 2) * (n - 4).choose (m - 4))) := by
              gcongr; exact intervalAddQuadCount_four_le n
        _ = m * (m - 1) * (m - 2) * ((m - 3) * n) * n.choose m := by
              rw [show (n - 3) * (n * (n * (n - 1) * (n - 2) * (n - 4).choose (m - 4))) =
                n * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4).choose (m - 4)) by ring,
                choose_four_id hm4 hmn]; ring
        _ ≤ m * m * m * (m * (n - 3)) * n.choose m := Nat.mul_le_mul_right _ (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le m 1)) (Nat.sub_le m 2)) hmn3)
        _ = (n - 3) * (m ^ 4 * n.choose m) := by ring) (by omega)
    have hnat : n * randomIntervalAddEnergySum n m ≤ (4 * n * m ^ 2 + m ^ 4) * n.choose m := by
      rw [randomIntervalAddEnergySum_eq_card_sq_add_choose hm4 hmn, show
        n * ((2 * m ^ 2 - m) * n.choose m + intervalAddQuadCount n 3 * (n - 3).choose (m - 3) +
          intervalAddQuadCount n 4 * (n - 4).choose (m - 4)) =
          n * ((2 * m ^ 2 - m) * n.choose m + intervalAddQuadCount n 3 * (n - 3).choose (m - 3)) +
            n * (intervalAddQuadCount n 4 * (n - 4).choose (m - 4)) by ring]
      exact (Nat.add_le_add (Nat.mul_le_mul_left n (Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hk3_le)) hk4_le).trans_eq (by ring)
    have hreal : (n : ℝ) * (randomIntervalAddEnergySum n m : ℝ) ≤
        (4 * (n : ℝ) * (m : ℝ) ^ 2 + (m : ℝ) ^ 4) * (n.choose m : ℝ) := by exact_mod_cast hnat
    exact (by rw [mul_comm (n : ℝ), mul_inv_cancel_right₀ hn_pos.ne'] :
      (randomIntervalAddEnergySum n m : ℝ) =
        (n : ℝ) * (randomIntervalAddEnergySum n m : ℝ) * (n : ℝ)⁻¹).trans_le
      ((mul_le_mul_of_nonneg_right hreal (inv_nonneg.mpr hn_pos.le)).trans_eq (by field_simp))

/-- Lower bound on the non-trivial four-element quadruple expectation term over `Finset.Icc 1 n`.
-/
theorem intervalAddQuadCount_four_mul_choose_ge {n m : ℕ} (hn : 8 ≤ n) (hm : 4 ≤ m)
    (hmn : m ≤ n) :
    (1 / 54000 : ℝ) * (m : ℝ) ^ 4 / (n : ℝ) ≤
      (intervalAddQuadCount n 4 : ℝ) * ((n - 4).choose (m - 4) : ℝ) / (n.choose m : ℝ) := by
  have hnat : m ^ 4 * n.choose m ≤
      54000 * n * (intervalAddQuadCount n 4 * (n - 4).choose (m - 4)) := calc
    m ^ 4 * n.choose m = (m * m * m * m) * n.choose m := by ring
    _ ≤ (m * (2 * (m - 1)) * (2 * (m - 2)) * (4 * (m - 3))) * n.choose m := by gcongr <;> omega
    _ = 16 * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4).choose (m - 4)) := by
          rw [show m * (2 * (m - 1)) * (2 * (m - 2)) * (4 * (m - 3)) * n.choose m =
            16 * (m * (m - 1) * (m - 2) * (m - 3) * n.choose m) by ring, choose_four_id hm hmn]
    _ ≤ 16 * (n * n * n * n * (n - 4).choose (m - 4)) := by gcongr <;> omega
    _ = 16 * n * (n ^ 3 * (n - 4).choose (m - 4)) := by ring
    _ ≤ 16 * n * (3375 * intervalAddQuadCount n 4 * (n - 4).choose (m - 4)) := by
          gcongr; exact intervalAddQuadCount_four_ge hn
    _ = 54000 * n * (intervalAddQuadCount n 4 * (n - 4).choose (m - 4)) := by ring
  have hreal : (m : ℝ) ^ 4 * (n.choose m : ℝ) ≤
      54000 * (n : ℝ) * ((intervalAddQuadCount n 4 : ℝ) * ((n - 4).choose (m - 4) : ℝ)) := by
    exact_mod_cast hnat
  rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < n by omega))
    (by exact_mod_cast Nat.choose_pos hmn)]; linarith

/-- Matching two-regime lower bound on the expected additive energy over `Finset.Icc 1 n` for
`8 ≤ n` and `4 ≤ m ≤ n`. -/
theorem max_sq_rpow_four_div_le_randomIntervalAddEnergySum_div_choose {n m : ℕ}
    (hn : 8 ≤ n) (hm : 4 ≤ m) (hmn : m ≤ n) :
    (1 / 54000 : ℝ) * max ((m : ℝ) ^ 2) ((m : ℝ) ^ 4 / (n : ℝ)) ≤
      (randomIntervalAddEnergySum n m : ℝ) / (n.choose m : ℝ) := by
  have hch_pos : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmn
  have hdecomp : ((2 * m ^ 2 - m : ℕ) : ℝ) +
      (intervalAddQuadCount n 4 : ℝ) * ((n - 4).choose (m - 4) : ℝ) / (n.choose m : ℝ) ≤
      (randomIntervalAddEnergySum n m : ℝ) / (n.choose m : ℝ) := by
    rw [randomIntervalAddEnergySum_eq_card_sq_add_choose hm hmn, Nat.cast_add, Nat.cast_add,
      add_div, add_div, Nat.cast_mul, mul_div_cancel_right₀ _ hch_pos.ne', Nat.cast_mul,
      Nat.cast_mul]
    linarith [show 0 ≤ (intervalAddQuadCount n 3 : ℝ) * ((n - 3).choose (m - 3) : ℝ) /
      (n.choose m : ℝ) by positivity]
  have hsq : (m : ℝ) ^ 2 ≤ ((2 * m ^ 2 - m : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_sub_of_add_le (by nlinarith : m ^ 2 + m ≤ 2 * m ^ 2)
  have h4 := intervalAddQuadCount_four_mul_choose_ge hn hm hmn
  rw [mul_max_of_nonneg _ _ (by norm_num)]; refine max_le ?_ ?_
  · nlinarith [show 0 ≤ (intervalAddQuadCount n 4 : ℝ) * ((n - 4).choose (m - 4) : ℝ) /
      (n.choose m : ℝ) by positivity]
  · rw [mul_div_assoc] at h4; linarith [show 0 ≤ ((2 * m ^ 2 - m : ℕ) : ℝ) from Nat.cast_nonneg _]

private lemma floor_rpow_le {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ 1) (n : ℕ) :
    ⌊(n : ℝ) ^ a⌋₊ ≤ n := by
  rcases n with _ | k; · simp [Real.zero_rpow ha₀.ne']
  · exact Nat.floor_le_of_le <| (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Nat.succ_pos k) ha₁).trans_eq (Real.rpow_one _)

private lemma tendsto_floor_rpow_div_rpow {a : ℝ} (ha₀ : 0 < a) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) ^ a⌋₊ : ℝ) / (n : ℝ) ^ a) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) ^ a)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop ha₀).comp tendsto_natCast_atTop_atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hp : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos (by positivity) a
    simpa [sub_div, div_self hp.ne', one_div] using
      div_le_div_of_nonneg_right (Nat.sub_one_lt_floor ((n : ℝ) ^ a)).le hp.le
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact (div_le_one (Real.rpow_pos_of_pos (by positivity) a)).mpr (Nat.floor_le (by positivity))

/-- Nonemptiness of `(Finset.Icc 1 n).powersetCard ⌊(n : ℝ) ^ a⌋₊` for `0 < a ≤ 1`. -/
theorem powersetCard_Icc_floor_rpow_nonempty {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ 1) (n : ℕ) :
    ((Finset.Icc 1 n).powersetCard ⌊(n : ℝ) ^ a⌋₊).Nonempty :=
  Finset.powersetCard_nonempty.mpr <| by simpa using floor_rpow_le ha₀ ha₁ n

/-- Subcritical Kohayakawa–Lee–Rödl concentration (`1 / 3 ≤ a ≤ 2 / 3`) for `m(n) = ⌊n ^ a⌋₊`. -/
theorem tendsto_random_addSidon_floor_rpow_subcritical {a ε : ℝ}
    (ha₁ : (1 : ℝ) / 3 ≤ a) (ha₂ : a ≤ (2 : ℝ) / 3) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).powersetCard ⌊(n : ℝ) ^ a⌋₊ |>.filter fun B ↦
          (n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤ (B.maxAddSidonCard : ℝ) ∧
            (B.maxAddSidonCard : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + ε)).card : ℝ) /
        (n.choose ⌊(n : ℝ) ^ a⌋₊ : ℝ)) atTop (𝓝 1) :=
  Nat.kohayakawa_lee_rodl_random_addSidon_subcritical ha₁ ha₂ hε
    (floor_rpow_le (by linarith) (by linarith)) (tendsto_floor_rpow_div_rpow (by linarith))

/-- Supercritical Kohayakawa–Lee–Rödl concentration (`2 / 3 ≤ a ≤ 1`) for `m(n) = ⌊n ^ a⌋₊`. -/
theorem tendsto_random_addSidon_floor_rpow_supercritical {a ε : ℝ}
    (ha₁ : (2 : ℝ) / 3 ≤ a) (ha₂ : a ≤ 1) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).powersetCard ⌊(n : ℝ) ^ a⌋₊ |>.filter fun B ↦
          (#B : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (B.maxAddSidonCard : ℝ) ∧
            (B.maxAddSidonCard : ℝ) ≤ (#B : ℝ) ^ ((1 : ℝ) / 2 + ε)).card : ℝ) /
        (n.choose ⌊(n : ℝ) ^ a⌋₊ : ℝ)) atTop (𝓝 1) :=
  Nat.kohayakawa_lee_rodl_random_addSidon_supercritical ha₁ ha₂ hε
    (floor_rpow_le (by linarith) ha₂) (tendsto_floor_rpow_div_rpow (by linarith))

private lemma nat_maxAddSidonCard_ge_rpow_four_thirds_div_addEnergy {B : Finset ℕ}
    (hB : B.Nonempty) :
    (3 / 8 : ℝ) * (#B : ℝ) ^ ((4 : ℝ) / 3) / (E[B] : ℝ) ^ ((1 : ℝ) / 3) ≤
      (B.maxAddSidonCard : ℝ) := by
  let f : (ℕ × ℕ) × (ℕ × ℕ) → (ℝ × ℝ) × (ℝ × ℝ) := fun q ↦
    (((q.1.1 : ℝ), (q.1.2 : ℝ)), ((q.2.1 : ℝ), (q.2.2 : ℝ)))
  have hf_inj : Function.Injective f := fun ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ hEq ↦ by
    simp only [f, Prod.mk.injEq, Nat.cast_inj] at hEq; rcases hEq with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; rfl
  have hE_eq : E[B.image (Nat.cast : ℕ → ℝ)] = E[B] := by
    rw [Finset.addEnergy_eq_card_filter, Finset.addEnergy_eq_card_filter,
      ← card_image_of_injective _ hf_inj]
    congr 1; ext ⟨⟨a', b'⟩, c', d'⟩; simp only [mem_filter, mem_product, mem_image, f]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, ⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩⟩, habcd⟩
      exact ⟨((a, b), (c, d)), ⟨⟨⟨ha, hb⟩, hc, hd⟩, by exact_mod_cast habcd⟩, rfl⟩
    · rintro ⟨⟨⟨a, b⟩, c, d⟩, ⟨⟨⟨ha, hb⟩, hc, hd⟩, habcd⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨h1, h2⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact ⟨⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, ⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩⟩, by exact_mod_cast habcd⟩
  have hsid_le : (B.image (Nat.cast : ℕ → ℝ)).maxAddSidonCard ≤ B.maxAddSidonCard := by
    obtain ⟨S', hS'B, hS'Sid, hS'card⟩ :=
      Finset.exists_subset_isAddSidon_card_eq (B.image (Nat.cast : ℕ → ℝ))
    rcases Finset.subset_image_iff.mp hS'B with ⟨S, hSB, rfl⟩
    rw [← hS'card, card_image_of_injective S (Nat.cast_injective (R := ℝ))]
    refine Finset.card_le_maxAddSidonCard hSB fun a ha b hb c hc d hd heq ↦ ?_
    have hm : ∀ {x : ℕ}, x ∈ (S : Set ℕ) → (x : ℝ) ∈ ((S.image (Nat.cast : ℕ → ℝ)) : Set ℝ) :=
      fun hx ↦ mem_coe.mpr (mem_image_of_mem _ (mem_coe.mp hx))
    exact (hS'Sid (hm ha) (hm hb) (hm hc) (hm hd) (by exact_mod_cast heq)).imp
      (fun ⟨h1, h2⟩ ↦ ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩)
      fun ⟨h1, h2⟩ ↦ ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩
  have hB' := maxAddSidonCard_ge_rpow_four_thirds_div_addEnergy (hB.image Nat.cast)
  rw [card_image_of_injective _ Nat.cast_injective, hE_eq] at hB'
  exact hB'.trans (by exact_mod_cast hsid_le)

private lemma card_filter_addEnergy_gt_mul_le (n m : ℕ) (T : ℝ) :
    (#(((Finset.Icc 1 n).powersetCard m).filter fun B ↦ T < (E[B] : ℝ)) : ℝ) * T ≤
      (randomIntervalAddEnergySum n m : ℝ) := by
  rw [← nsmul_eq_mul, ← sum_const, randomIntervalAddEnergySum_apply, Nat.cast_sum]
  exact (sum_le_sum fun _ hB ↦ (mem_filter.mp hB).2.le).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _)

/-- Simultaneous sharpness at the `E[B] ≍ |B| ^ (5 / 2)` transition (`a = 2 / 3`). -/
theorem exists_finset_Icc_energy_five_halves_and_addSidon_sharp {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n B, N ≤ n ∧ B ⊆ Finset.Icc 1 n ∧ N ≤ #B ∧
      (1 / 4 : ℝ) * (#B : ℝ) ^ ((5 : ℝ) / 2) ≤ (E[B] : ℝ) ∧
      (E[B] : ℝ) ≤ 12 * (#B : ℝ) ^ ((5 : ℝ) / 2) ∧
      (#B : ℝ) ^ ((1 : ℝ) / 2) / 6 ≤ (B.maxAddSidonCard : ℝ) ∧
      (#B : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (B.maxAddSidonCard : ℝ) ∧
      (B.maxAddSidonCard : ℝ) ≤ (#B : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  let m : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) ^ ((2 : ℝ) / 3)⌋₊
  have htend_m : Tendsto (fun n : ℕ ↦ (m n : ℝ)) atTop atTop := tendsto_atTop.mpr fun b ↦
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (b + 1)).mono fun n hn ↦ by
        dsimp only [Function.comp] at hn
        linarith [Nat.sub_one_lt_floor ((n : ℝ) ^ ((2 : ℝ) / 3))]
  have hklr := (tendsto_random_addSidon_floor_rpow_supercritical (a := 2 / 3) le_rfl (by norm_num)
    hε).eventually (Ioi_mem_nhds (by norm_num : (2 / 3 : ℝ) < 1))
  obtain ⟨n, hn_prop⟩ := eventually_atTop.mp ((eventually_ge_atTop (max N 8)).and
    ((htend_m.eventually_ge_atTop (max (N : ℝ) 4)).and hklr))
  obtain ⟨hn_ge, hm_ge, hklr_n⟩ := hn_prop n le_rfl
  have hm_le_n : m n ≤ n := floor_rpow_le (by norm_num) (by norm_num) n
  have hm4 : 4 ≤ m n := (by exact_mod_cast le_trans (le_max_right (N : ℝ) 4) hm_ge)
  have hmN : N ≤ m n := (by exact_mod_cast le_trans (le_max_left (N : ℝ) 4) hm_ge)
  have hm_pos : (0 : ℝ) < (m n : ℝ) := (by exact_mod_cast (show 0 < m n by omega))
  have hch_pos : (0 : ℝ) < (n.choose (m n) : ℝ) := (by exact_mod_cast Nat.choose_pos hm_le_n)
  set S := (Finset.Icc 1 n).powersetCard (m n); have hS_card : #S = n.choose (m n) := by
    simp [S, Nat.card_Icc]
  let S_klr := S.filter fun B ↦ (#B : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (B.maxAddSidonCard : ℝ) ∧
    (B.maxAddSidonCard : ℝ) ≤ (#B : ℝ) ^ ((1 : ℝ) / 2 + ε)
  let S_bad := S.filter fun B ↦ 9 * (m n : ℝ) ^ ((5 : ℝ) / 2) < (E[B] : ℝ)
  have hm_sq_le : (m n : ℝ) ^ 2 ≤ (m n : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (m n : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ m n by omega))
      (by norm_num)
  have hm4_div_le : (m n : ℝ) ^ 4 / (n : ℝ) ≤ (m n : ℝ) ^ ((5 : ℝ) / 2) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by omega : 0 < 8) (le_trans (le_max_right N 8) hn_ge)
    have hm32 : (m n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow hm_pos.le (Nat.floor_le (by positivity)) (by norm_num)).trans_eq
        (by rw [← Real.rpow_mul hn_pos.le]; norm_num)
    rw [div_le_iff₀ hn_pos, show (m n : ℝ) ^ 4 = (m n : ℝ) ^ ((5 : ℝ) / 2) *
      (m n : ℝ) ^ ((3 : ℝ) / 2) by rw [← Real.rpow_add hm_pos]; norm_num]
    exact mul_le_mul_of_nonneg_left hm32 (by positivity)
  have hE_sum : (randomIntervalAddEnergySum n (m n) : ℝ) ≤
      5 * (m n : ℝ) ^ ((5 : ℝ) / 2) * (n.choose (m n) : ℝ) := (div_le_iff₀ hch_pos).mp
    ((randomIntervalAddEnergySum_div_choose_le (by omega) hm_le_n).trans (by linarith))
  have hbad_le : (#S_bad : ℝ) ≤ (5 / 9 : ℝ) * (n.choose (m n) : ℝ) := by
    nlinarith [card_filter_addEnergy_gt_mul_le n (m n) (9 * (m n : ℝ) ^ ((5 : ℝ) / 2)), hE_sum,
      Real.rpow_pos_of_pos hm_pos ((5 : ℝ) / 2)]
  have hinter_ne : (S_klr ∩ (S \ S_bad)).Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hcard_le : (#S_klr : ℝ) + (#(S \ S_bad) : ℝ) ≤ (n.choose (m n) : ℝ) := by
      exact_mod_cast (card_union_of_disjoint (disjoint_iff_inter_eq_empty.mpr hEmp)).symm.trans_le
        ((card_le_card (union_subset (filter_subset _ S) sdiff_subset)).trans hS_card.le)
    have hsdiff : (#(S \ S_bad) : ℝ) = (n.choose (m n) : ℝ) - (#S_bad : ℝ) := by
      rw [card_sdiff_of_subset (filter_subset _ S),
        Nat.cast_sub (card_le_card (filter_subset _ S)), hS_card]
    linarith [(lt_div_iff₀ hch_pos).mp hklr_n]
  obtain ⟨B, hB⟩ := hinter_ne; obtain ⟨hB_klr, hB_sdiff⟩ := mem_inter.mp hB
  obtain ⟨hBS, hB_low, hB_up⟩ := mem_filter.mp hB_klr; have hBm := (mem_powersetCard.mp hBS).2
  have hB_ne : B.Nonempty := card_pos.mp (by omega)
  have hB_pos : (0 : ℝ) < (#B : ℝ) := hBm ▸ hm_pos
  have hEB_le9 : (E[B] : ℝ) ≤ 9 * (#B : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [hBm]; exact not_lt.mp fun h ↦ (mem_sdiff.mp hB_sdiff).2 (mem_filter.mpr ⟨hBS, h⟩)
  have hEB_rpow : (E[B] : ℝ) ^ ((1 : ℝ) / 3) ≤ (9 / 4 : ℝ) * (#B : ℝ) ^ ((5 : ℝ) / 6) := by
    have h9 : (9 : ℝ) ^ ((1 : ℝ) / 3) ≤ 9 / 4 := le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0)
      (by norm_num) (by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]; norm_num)
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hEB_le9 (by norm_num)).trans
      ((by rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hB_pos.le]; norm_num :
        (9 * (#B : ℝ) ^ ((5 : ℝ) / 2)) ^ ((1 : ℝ) / 3) =
          (9 : ℝ) ^ ((1 : ℝ) / 3) * (#B : ℝ) ^ ((5 : ℝ) / 6)).trans_le
        (mul_le_mul_of_nonneg_right h9 (by positivity)))
  have hEB_pos : 0 < (E[B] : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by exact_mod_cast Finset.addEnergy_self_pos hB_ne) _
  have hsixth : (#B : ℝ) ^ ((1 : ℝ) / 2) / 6 ≤ (B.maxAddSidonCard : ℝ) := by
    refine (?_ : (#B : ℝ) ^ ((1 : ℝ) / 2) / 6 ≤
      (3 / 8 : ℝ) * (#B : ℝ) ^ ((4 : ℝ) / 3) / (E[B] : ℝ) ^ ((1 : ℝ) / 3)).trans
      (nat_maxAddSidonCard_ge_rpow_four_thirds_div_addEnergy hB_ne)
    rw [div_le_div_iff₀ (by norm_num) hEB_pos, show (#B : ℝ) ^ ((4 : ℝ) / 3) =
      (#B : ℝ) ^ ((1 : ℝ) / 2) * (#B : ℝ) ^ ((5 : ℝ) / 6) by
      rw [← Real.rpow_add hB_pos]; norm_num]
    nlinarith [mul_le_mul_of_nonneg_left hEB_rpow (by positivity : 0 ≤ (#B : ℝ) ^ ((1 : ℝ) / 2))]
  have hEB_ge : (1 / 4 : ℝ) * (#B : ℝ) ^ ((5 : ℝ) / 2) ≤ (E[B] : ℝ) := by
    have hBB_sub : B + B ⊆ Finset.Icc 2 (2 * n) := fun x hx ↦ by
      rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
      have haI := mem_Icc.mp ((mem_powersetCard.mp hBS).1 ha)
      have hbI := mem_Icc.mp ((mem_powersetCard.mp hBS).1 hb)
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hBB_le : #(B + B) ≤ 2 * n := (card_le_card hBB_sub).trans (by rw [Nat.card_Icc]; omega)
    have hcs_nat : #B ^ 4 ≤ (2 * n) * E[B] :=
      (by ring : #B ^ 4 = #B ^ 2 * #B ^ 2) ▸
        (Finset.le_card_add_mul_addEnergy B B).trans (Nat.mul_le_mul_right _ hBB_le)
    have hcs : (#B : ℝ) ^ 4 ≤ 2 * (n : ℝ) * (E[B] : ℝ) := by exact_mod_cast hcs_nat
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by omega : 0 < 8) (le_trans (le_max_right N 8) hn_ge)
    have hm_ge4_real : (4 : ℝ) ≤ (#B : ℝ) := by rw [hBm]; exact_mod_cast hm4
    have hn23_le : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (5 / 4 : ℝ) * (#B : ℝ) := by
      have hlt : (n : ℝ) ^ ((2 : ℝ) / 3) < (m n : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [← hBm] at hlt
      linarith
    have h54 : ((5 / 4 : ℝ) ^ ((3 : ℝ) / 2)) ≤ 2 :=
      le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num)
        (by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num)
    have hn_le_2B : (n : ℝ) ≤ 2 * (#B : ℝ) ^ ((3 : ℝ) / 2) := calc
      (n : ℝ) = ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_mul hn_pos.le]; norm_num
      _ ≤ ((5 / 4 : ℝ) * (#B : ℝ)) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hn23_le (by norm_num)
      _ = (5 / 4 : ℝ) ^ ((3 : ℝ) / 2) * (#B : ℝ) ^ ((3 : ℝ) / 2) :=
        Real.mul_rpow (by norm_num) hB_pos.le
      _ ≤ 2 * (#B : ℝ) ^ ((3 : ℝ) / 2) := mul_le_mul_of_nonneg_right h54 (by positivity)
    have hB4_split : (#B : ℝ) ^ 4 = (#B : ℝ) ^ ((3 : ℝ) / 2) * (#B : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_add hB_pos]; norm_num
    have hmul_le : (#B : ℝ) ^ ((3 : ℝ) / 2) * (#B : ℝ) ^ ((5 : ℝ) / 2) ≤
        (#B : ℝ) ^ ((3 : ℝ) / 2) * (4 * (E[B] : ℝ)) := calc
      (#B : ℝ) ^ ((3 : ℝ) / 2) * (#B : ℝ) ^ ((5 : ℝ) / 2) = (#B : ℝ) ^ 4 := hB4_split.symm
      _ ≤ 2 * (n : ℝ) * (E[B] : ℝ) := hcs
      _ ≤ 2 * (2 * (#B : ℝ) ^ ((3 : ℝ) / 2)) * (E[B] : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ = (#B : ℝ) ^ ((3 : ℝ) / 2) * (4 * (E[B] : ℝ)) := by ring
    linarith [le_of_mul_le_mul_left hmul_le (Real.rpow_pos_of_pos hB_pos ((3 : ℝ) / 2))]
  exact ⟨n, B, le_trans (le_max_left N 8) hn_ge, (mem_powersetCard.mp hBS).1, hBm ▸ hmN,
    hEB_ge, hEB_le9.trans (by gcongr; norm_num), hsixth, hB_low, hB_up⟩

/-- Deterministic upper bound `(#B)^(4/3) / E[B]^(1/3) ≤ (#B)^(2/3)` for nonempty `B : Finset ℕ`. -/
theorem rpow_four_thirds_div_addEnergy_le_rpow_two_thirds_card {B : Finset ℕ} (hB : B.Nonempty) :
    (#B : ℝ) ^ ((4 : ℝ) / 3) / (E[B] : ℝ) ^ ((1 : ℝ) / 3) ≤ (#B : ℝ) ^ ((2 : ℝ) / 3) := by
  have hB_pos : (0 : ℝ) < (#B : ℝ) := by exact_mod_cast card_pos.mpr hB
  have hE_ge : (#B : ℝ) ^ 2 ≤ (E[B] : ℝ) := by exact_mod_cast Finset.le_addEnergy_self (s := B)
  have hrpow_ge : (#B : ℝ) ^ ((2 : ℝ) / 3) ≤ (E[B] : ℝ) ^ ((1 : ℝ) / 3) :=
    (by rw [← Real.rpow_natCast (#B : ℝ) 2, ← Real.rpow_mul hB_pos.le]; norm_num :
      (#B : ℝ) ^ ((2 : ℝ) / 3) = ((#B : ℝ) ^ 2) ^ ((1 : ℝ) / 3)).trans_le
      (Real.rpow_le_rpow (by positivity) hE_ge (by norm_num))
  rw [div_le_iff₀ (lt_of_lt_of_le (Real.rpow_pos_of_pos hB_pos _) hrpow_ge),
    show (#B : ℝ) ^ ((4 : ℝ) / 3) = (#B : ℝ) ^ ((2 : ℝ) / 3) * (#B : ℝ) ^ ((2 : ℝ) / 3) by
      rw [← Real.rpow_add hB_pos]; norm_num]
  exact mul_le_mul_of_nonneg_left hrpow_ge (by positivity)

/-- Errata refutation for `0 < a < 1 / 2`: the supremum of the normalized ratio tends to `0`. -/
theorem tendsto_energy_sidon_ratio_div_rpow_one_third_zero_of_lt_half {a : ℝ} (ha₀ : 0 < a)
    (ha : a < 1 / 2) :
    Tendsto (fun n : ℕ ↦
      ((Finset.Icc 1 n).powersetCard ⌊(n : ℝ) ^ a⌋₊).sup'
        (powersetCard_Icc_floor_rpow_nonempty ha₀ (ha.le.trans (by norm_num)) n)
        (fun B ↦ ((#B : ℝ) ^ ((4 : ℝ) / 3) / (E[B] : ℝ) ^ ((1 : ℝ) / 3)) /
          (n : ℝ) ^ ((1 : ℝ) / 3))) atTop (𝓝 0) := by
  have htend_ub : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 * a / 3 - 1 / 3)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < -(2 * a / 3 - 1 / 3))).comp
      tendsto_natCast_atTop_atTop |>.congr fun n ↦ by simp [neg_sub]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_ub ?_ ?_
  · refine Eventually.of_forall fun n ↦ ?_
    obtain ⟨B, hB⟩ := powersetCard_Icc_floor_rpow_nonempty ha₀ (ha.le.trans (by norm_num)) n
    exact (le_sup' (fun B ↦ ((#B : ℝ) ^ ((4 : ℝ) / 3) / (E[B] : ℝ) ^ ((1 : ℝ) / 3)) /
      (n : ℝ) ^ ((1 : ℝ) / 3)) hB).trans' (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    refine sup'_le _ _ fun B hB ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hBm : #B = ⌊(n : ℝ) ^ a⌋₊ := (mem_powersetCard.mp hB).2
    have hm1 : 1 ≤ #B := hBm ▸ Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hn1) ha₀.le)
    calc ((#B : ℝ) ^ ((4 : ℝ) / 3) / (E[B] : ℝ) ^ ((1 : ℝ) / 3)) / (n : ℝ) ^ ((1 : ℝ) / 3)
        ≤ (#B : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3) := div_le_div_of_nonneg_right
          (rpow_four_thirds_div_addEnergy_le_rpow_two_thirds_card (card_pos.mp hm1))
          (by positivity)
      _ ≤ ((n : ℝ) ^ a) ^ ((2 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3) :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity)
            (hBm ▸ Nat.floor_le (by positivity)) (by norm_num)) (by positivity)
      _ = (n : ℝ) ^ (2 * a / 3 - 1 / 3) := by
          rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_sub hn_pos]; congr 1; ring

/-- Uniform eventual corollary for `0 < a < 1 / 2`. -/
theorem eventually_energy_sidon_ratio_div_rpow_one_third_lt_of_lt_half {a δ : ℝ} (ha₀ : 0 < a)
    (ha : a < 1 / 2) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ B ∈ (Finset.Icc 1 n).powersetCard ⌊(n : ℝ) ^ a⌋₊,
      ((#B : ℝ) ^ ((4 : ℝ) / 3) / (E[B] : ℝ) ^ ((1 : ℝ) / 3)) /
        (n : ℝ) ^ ((1 : ℝ) / 3) < δ := by
  have ht := tendsto_energy_sidon_ratio_div_rpow_one_third_zero_of_lt_half ha₀ ha
  filter_upwards [ht.eventually (eventually_lt_nhds hδ)] with n hn B hB
  exact (le_sup' (fun B ↦ ((#B : ℝ) ^ ((4 : ℝ) / 3) / (E[B] : ℝ) ^ ((1 : ℝ) / 3)) /
    (n : ℝ) ^ ((1 : ℝ) / 3)) hB).trans_lt hn

private lemma tendsto_bad_energy_subcritical {a ε : ℝ} (ha₁ : (1 : ℝ) / 2 ≤ a) (ha₂ : a ≤ 1)
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      ((((Finset.Icc 1 n).powersetCard ⌊(n : ℝ) ^ a⌋₊).filter fun B ↦
          (n : ℝ) ^ (2 * ε) * (17 * (⌊(n : ℝ) ^ a⌋₊ : ℝ) ^ 4 / (n : ℝ)) < (E[B] : ℝ)).card : ℝ) /
        (n.choose ⌊(n : ℝ) ^ a⌋₊ : ℝ)) atTop (𝓝 0) := by
  have ha₀ : 0 < a := by linarith
  have hm_half : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * (n : ℝ) ^ a ≤ (⌊(n : ℝ) ^ a⌋₊ : ℝ) :=
    ((tendsto_floor_rpow_div_rpow ha₀).eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mp
      (eventually_ge_atTop 1 |>.mono fun n hn1 hdiv ↦ (le_div_iff₀
        (Real.rpow_pos_of_pos (by exact_mod_cast hn1) a)).mp hdiv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 * ε by positivity)).comp
      tendsto_natCast_atTop_atTop) (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1, hm_half] with n hn1 hm_lb
  set m := ⌊(n : ℝ) ^ a⌋₊; have hn_pos : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast hn1)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn1)
  have hm1 : 1 ≤ m := Nat.floor_pos.mpr (Real.one_le_rpow hn_ge1 ha₀.le)
  have hm_pos : (0 : ℝ) < (m : ℝ) := (by exact_mod_cast hm1)
  have hm_le_n : m ≤ n := floor_rpow_le ha₀ ha₂ n
  have hch_pos : (0 : ℝ) < (n.choose m : ℝ) := (by exact_mod_cast Nat.choose_pos hm_le_n)
  have h4m2 : 4 * (m : ℝ) ^ 2 ≤ 16 * (m : ℝ) ^ 4 / (n : ℝ) := by
    have hn_le_2a : (n : ℝ) ≤ (n : ℝ) ^ (2 * a) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith : (1 : ℝ) ≤ 2 * a)
    have hrp : ((n : ℝ) ^ a) ^ 2 = (n : ℝ) ^ (2 * a) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ a) 2, ← Real.rpow_mul hn_pos.le]
      simp only [Nat.cast_ofNat, mul_comm a 2]
    rw [le_div_iff₀ hn_pos]
    nlinarith [pow_le_pow_left₀ (by positivity) hm_lb 2, hrp, hn_le_2a, sq_nonneg (m : ℝ)]
  have havg : (randomIntervalAddEnergySum n m : ℝ) ≤
      (17 * (m : ℝ) ^ 4 / (n : ℝ)) * (n.choose m : ℝ) := (div_le_iff₀ hch_pos).mp
    ((randomIntervalAddEnergySum_div_choose_le hm1 hm_le_n).trans (by
      linarith [show 16 * (m : ℝ) ^ 4 / (n : ℝ) + (m : ℝ) ^ 4 / (n : ℝ) =
        17 * (m : ℝ) ^ 4 / (n : ℝ) by ring]))
  have hmarkov := card_filter_addEnergy_gt_mul_le n m
    ((n : ℝ) ^ (2 * ε) * (17 * (m : ℝ) ^ 4 / (n : ℝ)))
  have hle_div : (#(((Finset.Icc 1 n).powersetCard m).filter fun B ↦
      (n : ℝ) ^ (2 * ε) * (17 * (m : ℝ) ^ 4 / (n : ℝ)) < (E[B] : ℝ)) : ℝ) * (n : ℝ) ^ (2 * ε) ≤
      (n.choose m : ℝ) := le_of_mul_le_mul_right (by linarith only [hmarkov, havg])
    (show 0 < 17 * (m : ℝ) ^ 4 / (n : ℝ) by positivity)
  dsimp only [Function.comp]
  rw [div_le_iff₀ hch_pos, Real.rpow_neg hn_pos.le, inv_mul_eq_div,
    le_div_iff₀' (Real.rpow_pos_of_pos hn_pos _)]; linarith

/-- Repaired subcritical optimality (`1 / 2 ≤ a ≤ 2 / 3`) for `m(n) = ⌊n ^ a⌋₊`. -/
theorem tendsto_random_energy_ratio_and_addSidon_subcritical {a ε : ℝ} (ha₁ : (1 : ℝ) / 2 ≤ a)
    (ha₂ : a ≤ (2 : ℝ) / 3) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).powersetCard ⌊(n : ℝ) ^ a⌋₊ |>.filter fun B ↦
          (n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤
            (#B : ℝ) ^ ((4 : ℝ) / 3) / (E[B] : ℝ) ^ ((1 : ℝ) / 3) ∧
          (#B : ℝ) ^ ((4 : ℝ) / 3) / (E[B] : ℝ) ^ ((1 : ℝ) / 3) ≤
            (8 / 3 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3 + ε) ∧
          (n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤ (B.maxAddSidonCard : ℝ) ∧
          (B.maxAddSidonCard : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + ε)).card : ℝ) /
        (n.choose ⌊(n : ℝ) ^ a⌋₊ : ℝ)) atTop (𝓝 1) := by
  let m : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) ^ a⌋₊
  let P1 : ℕ → Finset ℕ → Prop := fun n B ↦
    (n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤ (B.maxAddSidonCard : ℝ) ∧
      (B.maxAddSidonCard : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + ε)
  let Pbad : ℕ → Finset ℕ → Prop := fun n B ↦
    (n : ℝ) ^ (2 * ε) * (17 * (m n : ℝ) ^ 4 / (n : ℝ)) < (E[B] : ℝ)
  let Pgood : ℕ → Finset ℕ → Prop := fun n B ↦
    (n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤ (#B : ℝ) ^ ((4 : ℝ) / 3) / (E[B] : ℝ) ^ ((1 : ℝ) / 3) ∧
    (#B : ℝ) ^ ((4 : ℝ) / 3) / (E[B] : ℝ) ^ ((1 : ℝ) / 3) ≤
      (8 / 3 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3 + ε) ∧ P1 n B
  have ha₀ : 0 < a := (by linarith); have ha_le1 : a ≤ 1 := (by linarith)
  have hklr := tendsto_random_addSidon_floor_rpow_subcritical (by linarith) ha₂ hε
  have hbad := tendsto_bad_energy_subcritical ha₁ ha_le1 hε
  have hgood_lb : ∀ᶠ n : ℕ in atTop,
      ((((Finset.Icc 1 n).powersetCard (m n)).filter (P1 n)).card : ℝ) / (n.choose (m n) : ℝ) -
      ((((Finset.Icc 1 n).powersetCard (m n)).filter (Pbad n)).card : ℝ) / (n.choose (m n) : ℝ) ≤
      ((((Finset.Icc 1 n).powersetCard (m n)).filter (Pgood n)).card : ℝ) /
        (n.choose (m n) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1,
      ((tendsto_rpow_atTop (by positivity : 0 < ε / 3)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop ((17 : ℝ) ^ ((1 : ℝ) / 3))]
      with n hn1 hn_eps
    dsimp only [Function.comp] at hn_eps
    have hn_pos : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast hn1)
    have hm1 : 1 ≤ m n := Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hn1) ha₀.le)
    have hch_pos : (0 : ℝ) < (n.choose (m n) : ℝ) :=
      by exact_mod_cast Nat.choose_pos (floor_rpow_le ha₀ ha_le1 n)
    set S := (Finset.Icc 1 n).powersetCard (m n)
    have hsub : S.filter (P1 n) \ S.filter (Pbad n) ⊆ S.filter (Pgood n) := fun B hB ↦ by
      obtain ⟨hB1, hBnotbad⟩ := mem_sdiff.mp hB; obtain ⟨hBS, hKLR⟩ := mem_filter.mp hB1
      have hBm : #B = m n := (mem_powersetCard.mp hBS).2
      have hB_pos : (0 : ℝ) < (#B : ℝ) := (by exact_mod_cast (hBm ▸ hm1))
      have hB_ne : B.Nonempty := card_pos.mp (hBm ▸ hm1)
      have hEB_le : (E[B] : ℝ) ≤ (n : ℝ) ^ (2 * ε) * (17 * (#B : ℝ) ^ 4 / (n : ℝ)) := by
        rw [hBm]; exact not_lt.mp fun hlt ↦ hBnotbad (mem_filter.mpr ⟨hBS, hlt⟩)
      have hratio_ub : (#B : ℝ) ^ ((4 : ℝ) / 3) / (E[B] : ℝ) ^ ((1 : ℝ) / 3) ≤
          (8 / 3 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3 + ε) := by
        have h1 := nat_maxAddSidonCard_ge_rpow_four_thirds_div_addEnergy hB_ne
        rw [mul_div_assoc] at h1; linarith [hKLR.2]
      have hrp_n : ((n : ℝ) ^ (2 * ε)) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ (2 * ε / 3) := by
        rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
      have hrp_B : ((#B : ℝ) ^ 4) ^ ((1 : ℝ) / 3) = (#B : ℝ) ^ ((4 : ℝ) / 3) := by
        rw [← Real.rpow_natCast (#B : ℝ) 4, ← Real.rpow_mul hB_pos.le]; norm_num
      have hE_rpow : (E[B] : ℝ) ^ ((1 : ℝ) / 3) ≤ (17 : ℝ) ^ ((1 : ℝ) / 3) *
          (n : ℝ) ^ (2 * ε / 3) * (#B : ℝ) ^ ((4 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hEB_le (by norm_num)).trans_eq (by
          rw [Real.mul_rpow (by positivity) (by positivity), hrp_n,
            Real.div_rpow (by positivity) hn_pos.le,
            Real.mul_rpow (by positivity) (by positivity), hrp_B]; ring)
      have hE_pos : 0 < (E[B] : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_pos_of_pos (by exact_mod_cast Finset.addEnergy_self_pos hB_ne) _
      have h1 : (n : ℝ) ^ ((1 : ℝ) / 3 - ε) * (n : ℝ) ^ (2 * ε / 3) / (n : ℝ) ^ ((1 : ℝ) / 3) =
          ((n : ℝ) ^ (ε / 3))⁻¹ := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos, ← Real.rpow_neg hn_pos.le]
        congr 1; ring
      have h2 : (n : ℝ) ^ ((1 : ℝ) / 3 - ε) * ((17 : ℝ) ^ ((1 : ℝ) / 3) *
          (n : ℝ) ^ (2 * ε / 3) * (#B : ℝ) ^ ((4 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3)) =
          ((17 : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ (ε / 3)) * (#B : ℝ) ^ ((4 : ℝ) / 3) := by
        calc (n : ℝ) ^ ((1 : ℝ) / 3 - ε) * ((17 : ℝ) ^ ((1 : ℝ) / 3) *
              (n : ℝ) ^ (2 * ε / 3) * (#B : ℝ) ^ ((4 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3))
            = ((n : ℝ) ^ ((1 : ℝ) / 3 - ε) * (n : ℝ) ^ (2 * ε / 3) / (n : ℝ) ^ ((1 : ℝ) / 3)) *
                (17 : ℝ) ^ ((1 : ℝ) / 3) * (#B : ℝ) ^ ((4 : ℝ) / 3) := by ring
          _ = ((17 : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ (ε / 3)) * (#B : ℝ) ^ ((4 : ℝ) / 3) := by
                rw [h1]; ring
      have hratio_lb : (n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤
          (#B : ℝ) ^ ((4 : ℝ) / 3) / (E[B] : ℝ) ^ ((1 : ℝ) / 3) :=
        (le_div_iff₀ hE_pos).mpr <| (mul_le_mul_of_nonneg_left hE_rpow (by positivity)).trans
          (h2.trans_le ((mul_le_mul_of_nonneg_right
            ((div_le_one (Real.rpow_pos_of_pos hn_pos _)).mpr hn_eps)
            (by positivity)).trans_eq (one_mul _)))
      exact mem_filter.mpr ⟨hBS, hratio_lb, hratio_ub, hKLR⟩
    have hcard_real : (#(S.filter (P1 n)) : ℝ) ≤
        (#(S.filter (Pgood n)) : ℝ) + (#(S.filter (Pbad n)) : ℝ) := by
      exact_mod_cast (card_le_card (show S.filter (P1 n) ⊆
        S.filter (P1 n) \ S.filter (Pbad n) ∪ S.filter (Pbad n) from fun x hx ↦
          by by_cases hx2 : x ∈ S.filter (Pbad n) <;> simp [hx, hx2])).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_le_card hsub) _))
    rw [← sub_div, div_le_div_iff_of_pos_right hch_pos]; linarith
  have hsub_t : Tendsto (fun n : ℕ ↦
      ((((Finset.Icc 1 n).powersetCard (m n)).filter (P1 n)).card : ℝ) / (n.choose (m n) : ℝ) -
      ((((Finset.Icc 1 n).powersetCard (m n)).filter (Pbad n)).card : ℝ) / (n.choose (m n) : ℝ))
      atTop (𝓝 1) := by simpa only [sub_zero] using hklr.sub hbad
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub_t tendsto_const_nhds hgood_lb
    (Eventually.of_forall fun n ↦ ?_)
  have hle : (#(((Finset.Icc 1 n).powersetCard (m n)).filter (Pgood n)) : ℝ) ≤
      (n.choose (m n) : ℝ) := by
    exact_mod_cast (card_filter_le _ _).trans (by simp [Nat.card_Icc])
  by_cases hc : n.choose (m n) = 0; · simp [m, hc]
  · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hc)).mpr hle

/-- Public recall of the general `m(n) = n ^ a (1 + o(1))` Kohayakawa–Lee–Rödl Theorem 3.2. -/
theorem klr_random_addSidon {a ε : ℝ} (ha₁ : (1 : ℝ) / 3 ≤ a) (ha₂ : a ≤ 1) (hε : 0 < ε)
    {m : ℕ → ℕ} (hm_le : ∀ n : ℕ, m n ≤ n)
    (hm_asymp : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) ^ a) atTop (𝓝 1)) :
    (a ≤ (2 : ℝ) / 3 →
      Tendsto (fun n : ℕ ↦
        (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
            (n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤ (B.maxAddSidonCard : ℝ) ∧
              (B.maxAddSidonCard : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + ε)).card : ℝ) /
          (n.choose (m n) : ℝ)) atTop (𝓝 1)) ∧
    ((2 : ℝ) / 3 ≤ a →
      Tendsto (fun n : ℕ ↦
        (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
            (#B : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (B.maxAddSidonCard : ℝ) ∧
              (B.maxAddSidonCard : ℝ) ≤ (#B : ℝ) ^ ((1 : ℝ) / 2 + ε)).card : ℝ) /
          (n.choose (m n) : ℝ)) atTop (𝓝 1)) :=
  Nat.kohayakawa_lee_rodl_random_addSidon ha₁ ha₂ hε hm_le hm_asymp

/-- Explicit disproof under standard Lean axioms of the literal `\eqref{energy}` expectation
formula `𝔼[E_+(B)] = c · m ^ 4 / n` across `4 ≤ m ≤ n`. -/
theorem not_exists_const_randomIntervalAddEnergySum_div_choose_eq :
    ¬ ∃ c : ℝ, ∀ n m : ℕ, 4 ≤ m → m ≤ n →
      (randomIntervalAddEnergySum n m : ℝ) / (n.choose m : ℝ) = c * (m : ℝ) ^ 4 / (n : ℝ) := by
  rintro ⟨c, hc⟩
  let n : ℕ := max 8 (⌊|c| * 10⌋₊ + 9)
  have hn8 : 8 ≤ n := le_max_left _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hch_pos : (0 : ℝ) < (n.choose 4 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 4 ≤ n)
  have hnat : 28 * n.choose 4 ≤ randomIntervalAddEnergySum n 4 := by
    rw [randomIntervalAddEnergySum_eq_card_sq_add_choose le_rfl (by omega : 4 ≤ n)]
    omega
  have hlb : (28 : ℝ) ≤ (randomIntervalAddEnergySum n 4 : ℝ) / (n.choose 4 : ℝ) := by
    rw [le_div_iff₀ hch_pos]
    exact_mod_cast hnat
  have heq := hc n 4 le_rfl (by omega : 4 ≤ n)
  have hmul : 28 * (n : ℝ) ≤ c * 256 := by
    have h1 := (le_div_iff₀ hn_pos).mp (heq ▸ hlb)
    norm_num at h1
    exact h1
  have hn_gt : |c| * 10 + 8 < (n : ℝ) := by
    have hle : (⌊|c| * 10⌋₊ + 9 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_max_right 8 (⌊|c| * 10⌋₊ + 9)
    linarith [Nat.lt_floor_add_one (|c| * 10)]
  linarith [le_abs_self c, abs_nonneg c]

private lemma tendsto_floor_rpow_atTop {a : ℝ} (ha₀ : 0 < a) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) ^ a⌋₊ : ℝ)) atTop atTop :=
  tendsto_atTop.mpr fun b ↦
    (((tendsto_rpow_atTop ha₀).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (b + 1)).mono
      fun n hn ↦ by dsimp only [Function.comp] at hn; linarith [Nat.sub_one_lt_floor ((n : ℝ) ^ a)]

/-- Explicit disproof under standard Lean axioms of the `O(m ^ 4 / n)` expected-energy upper
bound for `m(n) = ⌊n ^ a⌋₊` when `0 < a < 1 / 2`. -/
theorem not_exists_const_randomIntervalAddEnergySum_div_choose_le_of_lt_half {a : ℝ} (ha₀ : 0 < a)
    (ha : a < 1 / 2) :
    ¬ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (randomIntervalAddEnergySum n ⌊(n : ℝ) ^ a⌋₊ : ℝ) / (n.choose ⌊(n : ℝ) ^ a⌋₊ : ℝ) ≤
        C * (⌊(n : ℝ) ^ a⌋₊ : ℝ) ^ 4 / (n : ℝ) := by
  rintro ⟨C, hC⟩
  let m : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) ^ a⌋₊
  have htend_ub : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 * a - 1)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < -(2 * a - 1))).comp
      tendsto_natCast_atTop_atTop |>.congr fun n ↦ by simp [neg_sub]
  have htend_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_ub
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    calc (m n : ℝ) ^ 2 / (n : ℝ)
        ≤ ((n : ℝ) ^ a) ^ 2 / (n : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
            (Nat.floor_le (by positivity)) 2) hn_pos.le
      _ = (n : ℝ) ^ (2 * a - 1) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ a) 2, ← Real.rpow_mul hn_pos.le,
            Real.rpow_sub hn_pos, Real.rpow_one]
          congr 1; push_cast; ring
  have htend_rhs : Tendsto (fun n : ℕ ↦ C * ((m n : ℝ) ^ 2 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul htend_ratio
  have hev_small := htend_rhs.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 54000))
  have hev_m4 := (tendsto_floor_rpow_atTop ha₀).eventually_ge_atTop 4
  obtain ⟨n, hn8, hm4_real, hC_n, hsmall⟩ :=
    ((eventually_ge_atTop 8).and (hev_m4.and (hC.and hev_small))).exists
  have hm4 : 4 ≤ m n := by exact_mod_cast hm4_real
  have hm_le : m n ≤ n := floor_rpow_le ha₀ (ha.le.trans (by norm_num)) n
  have hm_sq_pos : (0 : ℝ) < (m n : ℝ) ^ 2 := by
    have : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast (show 0 < m n by omega)
    positivity
  have hlb := le_max_left ((m n : ℝ) ^ 2) ((m n : ℝ) ^ 4 / (n : ℝ))
  have hmax := max_sq_rpow_four_div_le_randomIntervalAddEnergySum_div_choose hn8 hm4 hm_le
  have h1 : (1 / 54000 : ℝ) * (m n : ℝ) ^ 2 ≤ (C * ((m n : ℝ) ^ 2 / (n : ℝ))) * (m n : ℝ) ^ 2 := by
    have h2 : (1 / 54000 : ℝ) * (m n : ℝ) ^ 2 ≤ C * (m n : ℝ) ^ 4 / (n : ℝ) := by
      nlinarith [hC_n]
    linarith [show C * (m n : ℝ) ^ 4 / (n : ℝ) = (C * ((m n : ℝ) ^ 2 / (n : ℝ))) * (m n : ℝ) ^ 2 by
      ring]
  linarith [le_of_mul_le_mul_right h1 hm_sq_pos]

/-- Explicit disproof under standard Lean axioms of the `1 / 3 ≤ a < 1 / 2` matching claim
(`|B| ^ (4 / 3) / E_+(B) ^ (1 / 3) ≫ n ^ (1 / 3)`) for `m(n) = ⌊n ^ a⌋₊`. -/
theorem not_eventually_exists_subset_Icc_energy_sidon_ratio_ge_of_lt_half {a c : ℝ} (ha₀ : 0 < a)
    (ha : a < 1 / 2) (hc : 0 < c) :
    ¬ ∀ᶠ n : ℕ in atTop, ∃ B ∈ (Finset.Icc 1 n).powersetCard ⌊(n : ℝ) ^ a⌋₊,
      c * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (#B : ℝ) ^ ((4 : ℝ) / 3) / (E[B] : ℝ) ^ ((1 : ℝ) / 3) := by
  intro hex
  have hall := eventually_energy_sidon_ratio_div_rpow_one_third_lt_of_lt_half ha₀ ha hc
  obtain ⟨n, hn1, hall_n, B, hB, hge⟩ := ((eventually_ge_atTop 1).and (hall.and hex)).exists
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hn1) _
  have hlt := (div_lt_iff₀ hn_pos).mp (hall_n B hB)
  linarith

/-- Supercritical simultaneous energy and Sidon concentration (`2 / 3 ≤ a ≤ 1`) for
`m(n) = ⌊n ^ a⌋₊`. -/
theorem tendsto_random_energy_and_addSidon_supercritical {a ε : ℝ} (ha₁ : (2 : ℝ) / 3 ≤ a)
    (ha₂ : a ≤ 1) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).powersetCard ⌊(n : ℝ) ^ a⌋₊ |>.filter fun B ↦
          (E[B] : ℝ) ≤ (n : ℝ) ^ (2 * ε) * (17 * (#B : ℝ) ^ 4 / (n : ℝ)) ∧
          (#B : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (B.maxAddSidonCard : ℝ) ∧
          (B.maxAddSidonCard : ℝ) ≤ (#B : ℝ) ^ ((1 : ℝ) / 2 + ε)).card : ℝ) /
        (n.choose ⌊(n : ℝ) ^ a⌋₊ : ℝ)) atTop (𝓝 1) := by
  let m : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) ^ a⌋₊
  let P1 : ℕ → Finset ℕ → Prop := fun _ B ↦
    (#B : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (B.maxAddSidonCard : ℝ) ∧
      (B.maxAddSidonCard : ℝ) ≤ (#B : ℝ) ^ ((1 : ℝ) / 2 + ε)
  let Pbad : ℕ → Finset ℕ → Prop := fun n B ↦
    (n : ℝ) ^ (2 * ε) * (17 * (m n : ℝ) ^ 4 / (n : ℝ)) < (E[B] : ℝ)
  let Pgood : ℕ → Finset ℕ → Prop := fun n B ↦
    (E[B] : ℝ) ≤ (n : ℝ) ^ (2 * ε) * (17 * (#B : ℝ) ^ 4 / (n : ℝ)) ∧ P1 n B
  have ha₀ : 0 < a := (by linarith)
  have hklr := tendsto_random_addSidon_floor_rpow_supercritical ha₁ ha₂ hε
  have hbad := tendsto_bad_energy_subcritical (by linarith : (1 : ℝ) / 2 ≤ a) ha₂ hε
  have hgood_lb : ∀ᶠ n : ℕ in atTop,
      ((((Finset.Icc 1 n).powersetCard (m n)).filter (P1 n)).card : ℝ) / (n.choose (m n) : ℝ) -
      ((((Finset.Icc 1 n).powersetCard (m n)).filter (Pbad n)).card : ℝ) / (n.choose (m n) : ℝ) ≤
      ((((Finset.Icc 1 n).powersetCard (m n)).filter (Pgood n)).card : ℝ) /
        (n.choose (m n) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hch_pos : (0 : ℝ) < (n.choose (m n) : ℝ) :=
      by exact_mod_cast Nat.choose_pos (floor_rpow_le ha₀ ha₂ n)
    set S := (Finset.Icc 1 n).powersetCard (m n)
    have hsub : S.filter (P1 n) \ S.filter (Pbad n) ⊆ S.filter (Pgood n) := fun B hB ↦ by
      obtain ⟨hB1, hBnotbad⟩ := mem_sdiff.mp hB; obtain ⟨hBS, hKLR⟩ := mem_filter.mp hB1
      have hBm : #B = m n := (mem_powersetCard.mp hBS).2
      have hEB_le : (E[B] : ℝ) ≤ (n : ℝ) ^ (2 * ε) * (17 * (#B : ℝ) ^ 4 / (n : ℝ)) := by
        rw [hBm]; exact not_lt.mp fun hlt ↦ hBnotbad (mem_filter.mpr ⟨hBS, hlt⟩)
      exact mem_filter.mpr ⟨hBS, hEB_le, hKLR⟩
    have hcard_real : (#(S.filter (P1 n)) : ℝ) ≤
        (#(S.filter (Pgood n)) : ℝ) + (#(S.filter (Pbad n)) : ℝ) := by
      exact_mod_cast (card_le_card (show S.filter (P1 n) ⊆
        S.filter (P1 n) \ S.filter (Pbad n) ∪ S.filter (Pbad n) from fun x hx ↦
          by by_cases hx2 : x ∈ S.filter (Pbad n) <;> simp [hx, hx2])).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_le_card hsub) _))
    rw [← sub_div, div_le_div_iff_of_pos_right hch_pos]; linarith
  have hsub_t : Tendsto (fun n : ℕ ↦
      ((((Finset.Icc 1 n).powersetCard (m n)).filter (P1 n)).card : ℝ) / (n.choose (m n) : ℝ) -
      ((((Finset.Icc 1 n).powersetCard (m n)).filter (Pbad n)).card : ℝ) / (n.choose (m n) : ℝ))
      atTop (𝓝 1) := by simpa only [sub_zero] using hklr.sub hbad
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub_t tendsto_const_nhds hgood_lb
    (Eventually.of_forall fun n ↦ ?_)
  have hle : (#(((Finset.Icc 1 n).powersetCard (m n)).filter (Pgood n)) : ℝ) ≤
      (n.choose (m n) : ℝ) := by
    exact_mod_cast (card_filter_le _ _).trans (by simp [Nat.card_Icc])
  by_cases hc : n.choose (m n) = 0; · simp [m, hc]
  · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hc)).mpr hle

end Papers.arxiv_2103_13066
