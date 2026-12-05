module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi, Sophie Stevens, "Attaining
   the Exponent 5/4 for the Sum-Product Problem in Finite Fields", arXiv:2103.08252,
   https://arxiv.org/abs/2103.08252, DOI: https://doi.org/10.1093/imrn/rnab338. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08252.MomentEnergy
public import Papers.arxiv_2103_08252.TrilinearEnergy
public import PaperLib.Combinatorics.PointPlaneIncidence.SumProduct

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed-Energy Bounds I (`arxiv-2103.08252`, Lemmas 4 and 5)

Formalizes Subsection 2.2 (*Energy Bounds I*, lines 190–265) of Mohammadi and Stevens
(`arXiv:2103.08252`) under standard Lean axioms (`Projectivization` incidence bounds): Lemma 4
(``) for `A ≠ {0}` (and `A = {0}` counterexamples) and Lemma 5
(``) for all `A`. Source note (`main.tex` l. 196): Lemma 4 requires `A ≠ {0}`.
-/

public section

namespace Papers.arxiv_2103_08252

open Finset Real
open scoped BigOperators Pointwise Combinatorics.Additive

/-! ### 1. Field Energy Bridges and Singleton Identities -/

/-- When `(0 : F) ∉ C`, `fieldMulMomentEnergy C U 2` equals `Eₘ[C, U \ {0}]`. -/
lemma fieldMulMomentEnergy_two_eq_mulEnergy_erase_zero {F : Type*} [Field F] [DecidableEq F]
    {C : Finset F} (hC : (0 : F) ∉ C) (U : Finset F) :
    fieldMulMomentEnergy C U 2 = (Eₘ[C, U.erase 0] : ℝ) := by
  rw [fieldMulMomentEnergy_eq_mulMomentEnergy_toUnitsFinset hC, mulMomentEnergy_two,
    ← mulEnergy_ofUnitsFinset, ofUnitsFinset_toUnitsFinset, ofUnitsFinset_toUnitsFinset,
    erase_eq_of_notMem hC]

/-- When `(0 : F) ∉ C` and `(0 : F) ∉ U`, `fieldMulMomentEnergy C U 2` equals `Eₘ[C, U]`. -/
lemma fieldMulMomentEnergy_two_eq_mulEnergy {F : Type*} [Field F] [DecidableEq F]
    {C U : Finset F} (hC : (0 : F) ∉ C) (hU : (0 : F) ∉ U) :
    fieldMulMomentEnergy C U 2 = (Eₘ[C, U] : ℝ) := by
  rw [fieldMulMomentEnergy_two_eq_mulEnergy_erase_zero hC U, erase_eq_of_notMem hU]

/-- `fieldMulMomentEnergy A {0} k = 0`. -/
@[simp] lemma fieldMulMomentEnergy_singleton_zero_right {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (k : ℝ) : fieldMulMomentEnergy A ({0} : Finset F) k = 0 := by
  simp [fieldMulMomentEnergy_def]

/-- Exact evaluation `fieldMulMomentEnergy {0} U 2 = #(U.erase 0) ^ 2`. -/
lemma fieldMulMomentEnergy_singleton_zero_left {F : Type*} [Field F] [DecidableEq F]
    (U : Finset F) : fieldMulMomentEnergy ({0} : Finset F) U 2 = (#(U.erase 0) : ℝ) ^ 2 := by
  rcases (U.erase 0).eq_empty_or_nonempty with hU | ⟨u, hu⟩
  · simp [fieldMulMomentEnergy_def, fieldDivSet_def, hU]
  · have hdiv : fieldDivSet ({0} : Finset F) U = {0} := by
      ext x; simp only [mem_fieldDivSet_iff, mem_singleton]
      exact ⟨fun ⟨_, rfl, _, _, _, h⟩ ↦ h ▸ zero_div _,
        fun hx ↦ ⟨0, rfl, u, mem_of_mem_erase hu, ne_of_mem_erase hu, hx ▸ zero_div u⟩⟩
    rw [fieldMulMomentEnergy_def, hdiv, sum_singleton, fieldDivRep_def,
      filter_true_of_mem fun _ h ↦ by rw [mem_singleton.mp (mem_product.mp h).1, zero_div],
      card_product, card_singleton, one_mul, rpow_two]

/-- `addMomentEnergy {0} {0} k = 1` in any commutative additive group. -/
lemma addMomentEnergy_singleton_zero {G : Type*} [AddCommGroup G] [DecidableEq G] (k : ℝ) :
    addMomentEnergy ({0} : Finset G) ({0} : Finset G) k = 1 := by
  have hconv : ({0} : Finset G).addConvolution (-({0} : Finset G)) 0 = 1 := by
    rw [addConvolution]
    have hprod : ({0} : Finset G) ×ˢ (-({0} : Finset G)) = {(0, 0)} := by simp
    rw [hprod, filter_true_of_mem (by simp), card_singleton]
  rw [addMomentEnergy_def, show ({0} : Finset G) - {0} = {0} by simp, sum_singleton, hconv]
  norm_num

private lemma ofUnitsFinset_mono {F : Type*} [Field F] {S T : Finset Fˣ} (h : S ⊆ T) :
    ofUnitsFinset S ⊆ ofUnitsFinset T := fun _ hx ↦
  let ⟨u, hu, e⟩ := mem_ofUnitsFinset.mp hx; mem_ofUnitsFinset.mpr ⟨u, h hu, e⟩

private lemma fieldMulMomentEnergy_two_le {F : Type*} [Field F] [DecidableEq F]
    {C : Finset F} (hC0 : (0 : F) ∉ C) (U : Finset F) : fieldMulMomentEnergy C U 2 ≤
      (#C : ℝ) * (#(U.erase 0) : ℝ) * min (#C : ℝ) (#(U.erase 0) : ℝ) := by
  rw [fieldMulMomentEnergy_eq_mulMomentEnergy_toUnitsFinset hC0 U 2]
  refine (mulMomentEnergy_le_card_mul_min_rpow (toUnitsFinset C) (toUnitsFinset U)
    (k := 2) (by norm_num)).trans_eq ?_
  rw [card_toUnitsFinset, card_toUnitsFinset, erase_eq_of_notMem hC0,
    show (2 - 1 : ℝ) = 1 by norm_num, rpow_one]

private lemma fieldMulMomentEnergy_insert_zero_self_le {F : Type*} [Field F] [DecidableEq F]
    {B₀ : Finset F} (hB₀ne : B₀.Nonempty) (hB₀0 : (0 : F) ∉ B₀) {k : ℝ} (hk : 0 ≤ k) :
    fieldMulMomentEnergy (insert 0 B₀) (insert 0 B₀) k ≤ 2 * fieldMulMomentEnergy B₀ B₀ k := by
  let B := insert 0 B₀; have hb0 : ∀ {b : F}, b ∈ B₀ → b ≠ 0 := fun hb e ↦ hB₀0 (e ▸ hb)
  have hdiv0 : (0 : F) ∉ fieldDivSet B₀ B₀ := by
    rintro h; obtain ⟨_, ha, _, _, hb, hab⟩ := mem_fieldDivSet_iff.mp h
    exact hB₀0 ((div_eq_zero_iff.mp hab).resolve_right hb ▸ ha)
  have hsub : fieldDivSet B B ⊆ insert 0 (fieldDivSet B₀ B₀) := fun x hx ↦ by
    rcases mem_fieldDivSet_iff.mp hx with ⟨a, ha, b, hb, hb', rfl⟩
    rcases mem_insert.mp ha with rfl | ha'; · simp
    exact mem_insert_of_mem <| mem_fieldDivSet_iff.mpr
      ⟨a, ha', b, (mem_insert.mp hb).resolve_left hb', hb', rfl⟩
  have h01 : fieldDivRep B B 0 ≤ fieldDivRep B₀ B₀ 1 := by
    rw [fieldDivRep_def, fieldDivRep_def, erase_insert hB₀0, erase_eq_of_notMem hB₀0]
    refine card_le_card_of_injOn (fun p ↦ (p.2, p.2)) (fun ⟨_, b⟩ hp ↦ by
      have hb := (mem_product.mp (mem_filter.mp (mem_coe.mp hp)).1).2
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hb, hb⟩, div_self (hb0 hb)⟩))
      (fun _ h₁ _ h₂ h ↦ by
        simp only [mem_coe, mem_filter, mem_product] at h₁ h₂
        exact Prod.ext (((div_eq_zero_iff.mp h₁.2).resolve_right (hb0 h₁.1.2)).trans
          ((div_eq_zero_iff.mp h₂.2).resolve_right (hb0 h₂.1.2)).symm) (Prod.mk.inj h).1)
  have hrep : ∀ x ≠ (0 : F), fieldDivRep B B x ≤ fieldDivRep B₀ B₀ x := fun x hx0 ↦ by
    rw [fieldDivRep_def, fieldDivRep_def, erase_insert hB₀0, erase_eq_of_notMem hB₀0]
    exact card_le_card fun ⟨_, _⟩ h ↦ by
      simp only [mem_filter, mem_product, B, mem_insert] at h ⊢
      exact ⟨⟨h.1.1.resolve_left fun h0 ↦ hx0 (by simpa [h0] using h.2.symm), h.1.2⟩, h.2⟩
  obtain ⟨b₀, hb₀⟩ := hB₀ne; rw [fieldMulMomentEnergy_def, fieldMulMomentEnergy_def, two_mul]
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
  rw [sum_insert hdiv0]; exact add_le_add ((rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr h01) hk).trans (single_le_sum (f := fun x ↦ (fieldDivRep B₀ B₀ x : ℝ) ^ k)
    (fun _ _ ↦ by positivity) (mem_fieldDivSet_iff.mpr
    ⟨b₀, hb₀, b₀, hb₀, hb0 hb₀, div_self (hb0 hb₀)⟩))) (sum_le_sum fun x hx ↦
    rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (hrep x fun e ↦ hdiv0 (e ▸ hx))) hk)

private lemma erase_zero_nonempty_of_ne_singleton {F : Type*} [DecidableEq F] [Zero F]
    {A : Finset F} (hAne : A.Nonempty) (hAne0 : A ≠ {0}) : (A.erase 0).Nonempty :=
  nonempty_iff_ne_empty.mpr fun h ↦ hAne0 <| eq_of_subset_of_card_le (fun x hx ↦ mem_singleton.mpr
    (by_contra fun hx0 ↦ notMem_empty x (h ▸ mem_erase.mpr ⟨hx0, hx⟩)))
    (card_singleton (0 : F) ▸ hAne.card_pos)

private lemma energy_rpow_four_le {a l s τ : ℝ}
    (h : a ≤ 6 * (2 : ℝ) ^ (4 : ℝ) * l * s * τ ^ (4 : ℝ)) : a ≤ 96 * l * s * τ ^ 4 := by
  rwa [show (6 * (2 : ℝ) ^ (4 : ℝ)) = 96 by norm_num,
    show τ ^ (4 : ℝ) = τ ^ (4 : ℕ) by rw [← rpow_natCast τ 4]; norm_num] at h

/-! ### 2. Rudnev Bound for `mulAddEnergy` and Shared Arithmetic Core -/

private lemma mul_sqrt_eq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x * √x = x ^ (3 / 2 : ℝ) := by
  rcases eq_or_lt_of_le hx with rfl | hp; · norm_num
  · rw [sqrt_eq_rpow, ← rpow_one_add' hp.le (by norm_num)]; norm_num

private lemma rpow_three_halves_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
  rw [← rpow_natCast _ 2, ← rpow_mul hx,
    show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]

private lemma mulAddEnergy_comm_left_mid_le {F : Type*} [Field F] (X Y Z : Finset F) :
    mulAddEnergy X Y Z ≤ mulAddEnergy Y X Z := by
  classical
  rw [mulAddEnergy_eq_card_filter, mulAddEnergy_eq_card_filter]
  refine card_le_card_of_injOn (fun t ↦ ((t.1.2.1, t.1.1, t.1.2.2), (t.2.2.1, t.2.1, t.2.2.2)))
    (fun t ht ↦ by simp only [mem_coe, mem_filter, mem_product] at ht ⊢; exact
      ⟨⟨⟨ht.1.1.2.1, ht.1.1.1, ht.1.1.2.2⟩, ⟨ht.1.2.2.1, ht.1.2.1, ht.1.2.2.2⟩⟩,
        by linear_combination ht.2⟩) fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ _ ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ _ h ↦ by
      simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩; rfl

private lemma mulAddEnergy_le_sq_mul_mul_sq_left {F : Type*} [Field F] {X Y Z : Finset F}
    (hX0 : (0 : F) ∉ X) : mulAddEnergy X Y Z ≤ #X ^ 2 * #Y * #Z ^ 2 := by
  classical
  rw [mulAddEnergy_eq_card_filter,
    show #X ^ 2 * #Y * #Z ^ 2 = #((X ×ˢ X) ×ˢ (Y ×ˢ (Z ×ˢ Z))) by simp [sq]; ring]
  refine card_le_card_of_injOn (fun t ↦ ((t.1.1, t.2.1), (t.2.2.1, (t.1.2.2, t.2.2.2))))
    (fun t ht ↦ by simp only [mem_coe, mem_filter, mem_product] at ht ⊢; exact
      ⟨⟨ht.1.1.1, ht.1.2.1⟩, ⟨ht.1.2.2.1, ⟨ht.1.1.2.2, ht.1.2.2.2⟩⟩⟩)
    fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ h₁ ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ h₂ heq ↦ by
      simp only [Prod.mk.injEq, mem_coe, mem_filter, mem_product] at h₁ h₂ heq
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, ⟨rfl, rfl⟩⟩⟩
      exact Prod.ext (Prod.ext rfl (Prod.ext (mul_left_cancel₀ (fun h0 ↦ hX0 (h0 ▸ h₁.1.1.1))
        (by linear_combination h₁.2 - h₂.2)) rfl)) rfl

/-- Arbitrary-characteristic bound on `Finset.mulAddEnergy X Y Z` when `0 ∉ X` and `0 ∉ Y`. -/
lemma exists_const_mulAddEnergy_le_charP.{u} {C₀ : ℝ} (hC₀ : 0 ≤ C₀) : ∃ C : ℝ, 0 < C ∧
    ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p] (X Y Z : Finset F),
      (0 : F) ∉ X → (0 : F) ∉ Y → (p ≠ 0 → (#X : ℝ) * #Y * #Z ≤ C₀ * (p : ℝ) ^ 2) →
        (mulAddEnergy X Y Z : ℝ) ≤ C * (((#X : ℝ) * #Y * #Z) ^ (3 / 2 : ℝ) +
          (max #Z (min #X #Y) : ℝ) * ((#X : ℝ) * #Y * #Z)) := by
  obtain ⟨C_z, _, hCz⟩ := Projectivization.exists_const_hyperplaneIncidences_le_of_charZero.{u}
  obtain ⟨C_p, _, hCp⟩ :=
    Projectivization.exists_const_hyperplaneIncidences_le_of_card_le_mul_sq.{u} hC₀
  let K := max 1 (max C_z C_p); refine ⟨4 * K, by positivity, fun F _ _ p _ X Y Z hX0 hY0 hp ↦ ?_⟩
  set N : ℝ := (#X : ℝ) * #Y * #Z; have hN0 : 0 ≤ N := by positivity
  have h_big {a b : ℕ} (hab : b < a) (heq : a * b = #X * #Y * #Z)
      (hle : mulAddEnergy X Y Z ≤ a * b ^ 2) :
      (mulAddEnergy X Y Z : ℝ) ≤ 4 * K * (N ^ (3 / 2 : ℝ) + (max #Z (min #X #Y) : ℝ) * N) := by
    have h1 : ((a * b ^ 2 : ℕ) : ℝ) ^ 2 ≤ (N ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [rpow_three_halves_sq hN0,
        show N = ((#X * #Y * #Z : ℕ) : ℝ) by dsimp [N]; push_cast; ring]
      exact_mod_cast (by rw [← heq]; calc (a * b ^ 2) ^ 2 = (a * b) ^ 2 * (b * b) := by ring
        _ ≤ (a * b) ^ 2 * (a * b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right b hab.le)
        _ = (a * b) ^ 3 := by ring : (a * b ^ 2) ^ 2 ≤ (#X * #Y * #Z) ^ 3)
    have hK1 : 1 ≤ K := le_max_left _ _
    have := (Nat.cast_le.mpr hle).trans (le_of_pow_le_pow_left₀ (by decide) (by positivity) h1)
    nlinarith [show 0 ≤ (max #Z (min #X #Y) : ℝ) * N by positivity, rpow_nonneg hN0 (3 / 2 : ℝ)]
  by_cases hXbig : #Y * #Z < #X
  · exact h_big hXbig (by ring) ((mulAddEnergy_comm_left_mid_le X Y Z).trans
      ((mulAddEnergy_le_sq_mul_mul_sq_left hY0).trans_eq (by ring)))
  · push Not at hXbig; by_cases hYbig : #X * #Z < #Y
    · exact h_big hYbig (by ring) ((mulAddEnergy_le_sq_mul_mul_sq_left hX0).trans_eq (by ring))
    · push Not at hYbig
      let P := (X ×ˢ Z ×ˢ (-Y)).map (Projectivization.tupleChartEmbedding F 0)
      let Q := ((-Z) ×ˢ Y ×ˢ X).map (Projectivization.tupleChartEmbedding F 2)
      have hPQ : (#P : ℝ) = N ∧ (#Q : ℝ) = N := by
        simp only [P, Q, Projectivization.card_product_map_tupleChartEmbedding, card_neg, N]
        exact ⟨by push_cast; ring, by push_cast; ring⟩
      have hcoll : (Projectivization.maxCollinear P : ℝ) ≤ (#Z : ℝ) + √N := by
        have h1 : Projectivization.maxCollinear P ≤ max #X (max #Z #Y) := by simpa [P, card_neg]
          using Projectivization.maxCollinear_product_map_tupleChartEmbedding_le 0 X Z (-Y)
        have hsqX : (#X : ℝ) ≤ √N := (sqrt_sq (Nat.cast_nonneg _)).symm.trans_le (sqrt_le_sqrt
          (by have : (#X : ℝ) ≤ #Y * #Z := by exact_mod_cast hXbig
              dsimp [N]; nlinarith [Nat.cast_nonneg (α := ℝ) #X]))
        have hsqY : (#Y : ℝ) ≤ √N := (sqrt_sq (Nat.cast_nonneg _)).symm.trans_le (sqrt_le_sqrt
          (by have : (#Y : ℝ) ≤ #X * #Z := by exact_mod_cast hYbig
              dsimp [N]; nlinarith [Nat.cast_nonneg (α := ℝ) #Y]))
        refine (Nat.cast_le.mpr h1).trans ?_; simp only [Nat.cast_max, max_le_iff]
        exact ⟨le_add_of_nonneg_of_le (Nat.cast_nonneg _) hsqX,
          le_add_of_le_of_nonneg le_rfl (sqrt_nonneg N),
          le_add_of_nonneg_of_le (Nat.cast_nonneg _) hsqY⟩
      have hR : (#Q : ℝ) * √(#P : ℝ) + (#P : ℝ) * √(#Q : ℝ) +
          (Projectivization.maxCollinear P : ℝ) * ((#P : ℝ) + (#Q : ℝ)) ≤
          4 * N ^ (3 / 2 : ℝ) + 2 * ((#Z : ℝ) * N) := by
        rw [hPQ.1, hPQ.2, ← mul_sqrt_eq_rpow_three_halves hN0]
        nlinarith [mul_le_mul_of_nonneg_right hcoll (by positivity : 0 ≤ N + N)]
      have hinc : (mulAddEnergy X Y Z : ℝ) ≤ K * (4 * N ^ (3 / 2 : ℝ) + 2 * ((#Z : ℝ) * N)) := by
        have hK := le_max_right (1 : ℝ) (max C_z C_p)
        rw [mulAddEnergy_eq_hyperplaneIncidences]; rcases eq_or_ne p 0 with rfl | hp0
        · have := CharP.charP_to_charZero F; exact (hCz F P Q).trans
            (mul_le_mul ((le_max_left _ _).trans hK) hR (by positivity) (by positivity))
        · exact (hCp F p hp0 P Q (hPQ.1 ▸ hp hp0)).trans
            (mul_le_mul ((le_max_right _ _).trans hK) hR (by positivity) (by positivity))
      have hZ : (#Z : ℝ) * N ≤ (max #Z (min #X #Y) : ℝ) * N :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left #Z (min #X #Y)) hN0
      linarith [mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ K),
        show 0 ≤ K * ((max #Z (min #X #Y) : ℝ) * N) by positivity]

private lemma mixedEnergyI_core_bound {nA nB nS nU : ℕ} (hnB : nB ≤ nA) (hnS : 0 < nS)
    (hnU : 0 < nU) {L τ E_B E_CU T K_B K_T : ℝ} (hL_gt : (2 / 3 : ℝ) < L) (h1τ : 1 ≤ τ)
    (hτB : τ ≤ nB) (hK_B : 0 ≤ K_B) (hK_T : 0 < K_T) (hE_B_le : E_B ≤ K_B * L * nS * τ ^ 4)
    (hE_CU_nonneg : 0 ≤ E_CU) (hE_CU_triv : E_CU ≤ (nB : ℝ) * nU * min (nB : ℝ) nU)
    (hPair : E_CU * ((nS : ℝ) * τ / (12 * L * nA)) ^ 2 ≤ T)
    (hT_le : T ≤ K_T * (((nS : ℝ) * nB * nU) ^ (3 / 2 : ℝ) +
      (max nU (min nS nB) : ℝ) * ((nS : ℝ) * nB * nU))) : E_B * E_CU ^ 2 ≤
    max (82944 * K_B * K_T ^ 2) (6 * K_B) * L ^ 5 * (nA : ℝ) ^ 7 * (nU : ℝ) ^ 3 := by
  have hL_pos : 0 < L := by linarith
  have hBA : (nB : ℝ) ≤ nA := Nat.cast_le.mpr hnB
  have hB_pos : (0 : ℝ) < nB := by linarith
  have hA_pos : (0 : ℝ) < nA := by linarith
  set N : ℝ := (nS : ℝ) * nB * nU; set M : ℕ := max nU (min nS nB)
  have hN_pos : 0 < N := by dsimp [N]; positivity
  by_cases hdom : (M : ℝ) * N ≤ N ^ (3 / 2 : ℝ)
  · have hT_hi : T ≤ 2 * K_T * N ^ (3 / 2 : ℝ) := by
      simp only [M, Nat.cast_max, Nat.cast_min] at hdom; nlinarith
    set D : ℝ := (nS : ℝ) * τ / (12 * L * nA)
    have hsq := pow_le_pow_left₀ (mul_nonneg hE_CU_nonneg (sq_nonneg D)) (hPair.trans hT_hi) 2
    rw [mul_pow, ← pow_mul, mul_pow, mul_pow, rpow_three_halves_sq hN_pos.le] at hsq
    norm_num at hsq
    have hrew : (K_B * L * nS * τ ^ 4) * (4 * K_T ^ 2 * N ^ 3) = (82944 * K_B * K_T ^ 2 *
        L ^ 5 * ((nA : ℝ) ^ 4 * (nB : ℝ) ^ 3) * (nU : ℝ) ^ 3) * D ^ 4 := by
      dsimp only [D, N]; field_simp [hL_pos.ne', hA_pos.ne']; ring
    have hK := le_max_left (82944 * K_B * K_T ^ 2) (6 * K_B)
    have hA7 : (nA : ℝ) ^ 4 * (nB : ℝ) ^ 3 ≤ (nA : ℝ) ^ 7 :=
      (by gcongr : (nA : ℝ) ^ 4 * (nB : ℝ) ^ 3 ≤ (nA : ℝ) ^ 4 * (nA : ℝ) ^ 3).trans_eq (by ring)
    exact (le_of_mul_le_mul_right ((by ring : E_B * E_CU ^ 2 * D ^ 4 = E_B * (E_CU ^ 2 *
      D ^ 4)).le.trans ((mul_le_mul hE_B_le hsq (by positivity) (by positivity)).trans_eq hrew))
      (by positivity : 0 < D ^ 4)).trans (by gcongr)
  · push Not at hdom; rw [← mul_sqrt_eq_rpow_three_halves hN_pos.le, mul_comm] at hdom
    have hN_lt : (nS : ℝ) * nB * nU < (M : ℝ) ^ 2 := (sq_sqrt hN_pos.le).symm.trans_lt
      (pow_lt_pow_left₀ (lt_of_mul_lt_mul_right hdom hN_pos.le) (sqrt_nonneg _) (by decide))
    have hEB_B : E_B ≤ K_B * L * nS * (nB : ℝ) ^ 4 := hE_B_le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hτB 4) (by positivity))
    have htriv : E_B * E_CU ^ 2 ≤ K_B * L * (nA : ℝ) ^ 7 * (nU : ℝ) ^ 3 := by
      rcases le_or_gt (min nS nB) nU with hmin | hmin
      · have hSB : (nS : ℝ) * nB ≤ nU := (lt_of_mul_lt_mul_right
          (by rwa [show M = nU from max_eq_left hmin, sq] at hN_lt) (by positivity)).le
        have hECU := hE_CU_triv.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
        exact ((mul_le_mul hEB_B (pow_le_pow_left₀ hE_CU_nonneg hECU 2) (sq_nonneg _)
          (by positivity)).trans_eq (by ring)).trans ((by gcongr :
            K_B * L * ((nS : ℝ) * nB) * (nB : ℝ) ^ 7 * (nU : ℝ) ^ 2 ≤
            K_B * L * nU * (nA : ℝ) ^ 7 * (nU : ℝ) ^ 2).trans_eq (by ring))
      · rcases le_total nB nS with hBS | hSB
        · have hSU : (nS : ℝ) * nU ≤ nA := hBA.trans' (lt_of_mul_lt_mul_right (by
            rw [show M = nB from (max_eq_right hmin.le).trans (min_eq_right hBS), sq] at hN_lt
            linarith) hB_pos.le).le
          have hECU := hE_CU_triv.trans
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
          exact ((mul_le_mul hEB_B (pow_le_pow_left₀ hE_CU_nonneg hECU 2) (sq_nonneg _)
            (by positivity)).trans_eq (by ring)).trans ((by gcongr :
              K_B * L * ((nS : ℝ) * nU) * (nB : ℝ) ^ 6 * (nU : ℝ) ^ 3 ≤
              K_B * L * nA * (nA : ℝ) ^ 6 * (nU : ℝ) ^ 3).trans_eq (by ring))
        · rw [show M = nS from (max_eq_right hmin.le).trans (min_eq_left hSB), sq] at hN_lt
          have hle : (nS : ℝ) * nS ≤ nS * (nB * nU) := by
            exact_mod_cast Nat.mul_le_mul_left nS (hSB.trans (Nat.le_mul_of_pos_right nB hnU))
          linarith
    have hL4 : (1 : ℝ) ≤ 6 * L ^ 4 := by linarith [pow_le_pow_left₀ (by norm_num) hL_gt.le 4]
    have hKL : K_B * L ≤ max (82944 * K_B * K_T ^ 2) (6 * K_B) * L ^ 5 :=
      (by nlinarith [mul_le_mul_of_nonneg_right hL4 hL_pos.le] : K_B * L ≤ 6 * K_B * L ^ 5).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    exact htriv.trans (by gcongr)

private lemma energy_mul_sq_le_of_inj {α β γ : Type*}
    (Q : Finset ((α × α) × (α × α))) (R : α → Finset β) (T : Finset γ) {C : Finset α}
    {D_lo : ℝ} (hD : 0 ≤ D_lo) (hQ : ∀ x ∈ Q, x.1.1 ∈ C ∧ x.1.2 ∈ C)
    (hR : ∀ c ∈ C, D_lo ≤ (#(R c) : ℝ)) (f : (Σ _ : (α × α) × (α × α), β × β) → γ)
    (hf : ∀ p ∈ Q.sigma fun x ↦ R x.1.1 ×ˢ R x.1.2, f p ∈ T)
    (hinj : Set.InjOn f ↑(Q.sigma fun x ↦ R x.1.1 ×ˢ R x.1.2)) :
    (#Q : ℝ) * D_lo ^ 2 ≤ (#T : ℝ) := by
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card_of_injOn f hf hinj))
  rw [card_sigma, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]; refine sum_le_sum fun x hx ↦ ?_
  rw [card_product, Nat.cast_mul, sq]
  exact mul_le_mul (hR x.1.1 (hQ x hx).1) (hR x.1.2 (hQ x hx).2) hD (Nat.cast_nonneg _)

/-! ### 3. Lemma 4 (``) and `A = {0}` Counterexample -/

private lemma mulEnergy_mul_sq_le_trilinearMulAddEnergy {F : Type*} [Field F] [DecidableEq F]
    {C U' B S : Finset F} {D_lo : ℝ} (hD_lo : 0 ≤ D_lo)
    (hconv : ∀ c ∈ C, D_lo ≤ (S.addConvolution B c : ℝ)) :
    (Eₘ[C, U'] : ℝ) * D_lo ^ 2 ≤ (trilinearMulAddEnergy U' B S : ℝ) := by
  rw [mulEnergy, trilinearMulAddEnergy_def]
  refine energy_mul_sq_le_of_inj
    (((C ×ˢ C) ×ˢ U' ×ˢ U').filter fun x ↦ x.1.1 * x.2.1 = x.1.2 * x.2.2)
    (fun c ↦ (S ×ˢ B).filter fun sb ↦ sb.1 + sb.2 = c) _ hD_lo
    (fun _ hx ↦ mem_product.mp (mem_product.mp (mem_filter.mp hx).1).1)
    (fun c hc ↦ by rw [← addConvolution]; exact hconv c hc)
    (fun p ↦ ((p.1.2.1, p.2.1.2, p.2.1.1), (p.1.2.2, p.2.2.2, p.2.2.1))) (fun p hp ↦ by
      simp only [mem_sigma, mem_filter, mem_product, mem_trilinearMulAddEnergyFinset] at hp ⊢
      rcases hp with ⟨⟨⟨_, hu₁, hu₂⟩, hm⟩, ⟨⟨⟨hs₁, hb₁⟩, h1⟩, ⟨⟨hs₂, hb₂⟩, h2⟩⟩⟩
      exact ⟨⟨hu₁, hb₁, hs₁⟩, ⟨hu₂, hb₂, hs₂⟩, by rw [add_comm _ p.2.1.1, h1,
        mul_comm p.1.2.1, hm, add_comm _ p.2.2.1, h2, mul_comm p.1.2.2]⟩)
    fun ⟨⟨⟨_, _⟩, _, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ h₁ ⟨⟨⟨_, _⟩, _, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ h₂ heq ↦ by
      simp only [Prod.mk.injEq, mem_coe, mem_sigma, mem_filter, mem_product] at h₁ h₂ heq
      rcases heq with ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩; exact Sigma.ext (Prod.ext (Prod.ext
        (h₁.2.1.2.symm.trans h₂.2.1.2) (h₁.2.2.2.symm.trans h₂.2.2.2)) rfl) HEq.rfl

/-- **Lemma 4 (``) in arbitrary characteristic**: for finite `A ⊆ F` with
`A ≠ {0}` over `[Field F] [CharP F p]`, gives `C ⊆ B ⊆ A` (`0 ∉ C`, `|A|/2 ≤ |B|`,
`|B| / (c₁ (logFactor #A) ^ 3) ≤ |C|`) bounding
`addMomentEnergy B B 4 * (fieldMulMomentEnergy C U 2) ^ 2`. -/
theorem exists_subsets_add_mul_sq_momentEnergy_charP.{u} :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ K : ℝ → ℝ, (∀ C₀, 0 ≤ C₀ → 0 < K C₀) ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p] (A : Finset F),
        A ≠ ({0} : Finset F) → ∃ C B : Finset F, C ⊆ B ∧ B ⊆ A ∧ (0 : F) ∉ C ∧
          (#A : ℝ) / 2 ≤ (#B : ℝ) ∧ (#B : ℝ) / (c₁ * (logFactor #A) ^ 3) ≤ (#C : ℝ) ∧
          ∀ (C₀ : ℝ), 0 ≤ C₀ → ∀ (U : Finset F),
            (p ≠ 0 → (#U : ℝ) * (#A : ℝ) * (#(A - A) : ℝ) ≤ C₀ * (p : ℝ) ^ 2) →
            addMomentEnergy B B 4 * (fieldMulMomentEnergy C U 2) ^ 2 ≤
              K C₀ * (logFactor #A) ^ 5 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 3 := by
  let c₂ : ℝ := 13824; let c₁ : ℝ := 27648
  let K_T := fun C₀ ↦ (exists_const_trilinearMulAddEnergy_le_charP.{u} (le_max_right C₀ 0)).choose
  let K : ℝ → ℝ := fun C₀ ↦ max (82944 * 96 * (K_T C₀) ^ 2) (6 * 96)
  have hK_pos : ∀ C₀, 0 ≤ C₀ → 0 < K C₀ := fun _ _ ↦ by positivity
  refine ⟨c₁, by norm_num [c₁], K, hK_pos, fun F _ _ p _ A hAne0 ↦ ?_⟩
  let L := logFactor #A; have hL_gt := two_div_three_lt_logFactor #A
  have hL_pos := logFactor_pos #A; have hden1 : 0 < c₁ * L ^ 3 := by positivity
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨∅, ∅, Subset.rfl, Subset.rfl, notMem_empty 0, by norm_num, by norm_num,
      fun _ _ _ _ ↦ by simp⟩
  · by_cases hAsmall : (#A : ℝ) ≤ c₁ * L ^ 3
    · obtain ⟨a₀, ha₀⟩ := erase_zero_nonempty_of_ne_singleton hAne hAne0
      have h0a : (0 : F) ∉ ({a₀} : Finset F) := by simp [(ne_of_mem_erase ha₀).symm]
      refine ⟨{a₀}, A, singleton_subset_iff.mpr (mem_of_mem_erase ha₀), Subset.rfl, h0a,
        by linarith [Nat.cast_nonneg (α := ℝ) #A],
        by rw [card_singleton, Nat.cast_one, div_le_one hden1]; exact hAsmall, fun C₀ _ U _ ↦ ?_⟩
      rcases U.eq_empty_or_nonempty with rfl | hUne; · simp
      have hEA : addMomentEnergy A A 4 ≤ (#A : ℝ) ^ 7 := by
        have h5 := (addMomentEnergy_self_le_card_rpow A (k := 4) (by norm_num)).trans_eq
          (by rw [show (4 : ℝ) + 1 = ((5 : ℕ) : ℝ) by norm_num, rpow_natCast])
        exact h5.trans (pow_le_pow_right₀ (Nat.one_le_cast.mpr hAne.card_pos) (by decide : 5 ≤ 7))
      have hEC : fieldMulMomentEnergy ({a₀} : Finset F) U 2 ^ 2 ≤ (#U : ℝ) ^ 3 :=
        (pow_le_pow_left₀ (fieldMulMomentEnergy_nonneg _ _ _) ((fieldMulMomentEnergy_two_le
          h0a U).trans (by simpa using (mul_le_of_le_one_right (Nat.cast_nonneg _)
          (min_le_left _ _)).trans (Nat.cast_le.mpr card_erase_le))) 2).trans
          (pow_le_pow_right₀ (Nat.one_le_cast.mpr hUne.card_pos) (by decide : 2 ≤ 3))
      have h1K : (1 : ℝ) ≤ K C₀ * L ^ 5 := (by
        linarith [pow_le_pow_left₀ (by norm_num) hL_gt.le 5] : (1 : ℝ) ≤ 6 * 96 * L ^ 5).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      exact (mul_le_mul hEA hEC (sq_nonneg _) (by positivity)).trans
        ((le_mul_of_one_le_left (by positivity) h1K).trans_eq (by ring))
    · push Not at hAsmall
      obtain ⟨C₀_s, B, S, τ, hCB, hBA, hSB, h1τ, hτB_fn, _, hBhalf, hC_lo, _, hShi, hconv⟩ :=
        exists_subsets_addMomentEnergy_regular A (k := 4) (by norm_num)
      rw [show (144 * ((4 : ℝ) + 2) * (2 : ℝ) ^ (4 : ℝ)) = c₂ by norm_num [c₂]] at hC_lo
      let C := C₀_s.erase 0; have hC0 : (0 : F) ∉ C := notMem_erase 0 C₀_s
      have hC_sub_B : C ⊆ B := (erase_subset 0 C₀_s).trans hCB
      have hC_ge2 : 2 ≤ #C₀_s := Nat.succ_le_of_lt (by
        exact_mod_cast ((one_lt_div (by positivity)).mpr
          (by dsimp [c₁, c₂] at hAsmall ⊢; linarith : (c₂ : ℝ) * L ^ 3 < #B)).trans_le hC_lo)
      have hpred : #C₀_s - 1 ≤ #C := pred_card_le_card_erase
      have hC_lo_half : (#B : ℝ) / (c₁ * L ^ 3) ≤ #C := by
        have : (#C₀_s : ℝ) ≤ 2 * #C := by exact_mod_cast (by omega : #C₀_s ≤ 2 * #C)
        have hd : (#B : ℝ) / (c₁ * L ^ 3) = (#B : ℝ) / (c₂ * L ^ 3) / 2 := by
          dsimp [c₁, c₂]; ring
        linarith
      have hBne : B.Nonempty := (card_pos.mp (by omega : 0 < #C)).mono hC_sub_B
      have hEB_le := energy_rpow_four_le hShi
      have hSne : S.Nonempty := nonempty_iff_ne_empty.mpr fun hSe ↦ by
        have := one_le_addMomentEnergy_self hBne (k := 4) (by norm_num)
        simp [hSe] at hEB_le; linarith
      refine ⟨C, B, hC_sub_B, hBA, hC0, hBhalf, hC_lo_half, fun C₀ hC₀ U hp_cap ↦ ?_⟩
      rcases (U.erase 0).eq_empty_or_nonempty with hUe | hUne
      · rw [fieldMulMomentEnergy_two_eq_mulEnergy_erase_zero hC0 U, hUe, mulEnergy_empty_right]
        have := (hK_pos C₀ hC₀).le
        simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero]
        positivity
      · let U' := U.erase 0; have hU' : (#U' : ℝ) ≤ #U := Nat.cast_le.mpr card_erase_le
        have hKT :=
          (exists_const_trilinearMulAddEnergy_le_charP.{u} (le_max_right C₀ 0)).choose_spec
        have hT_le := hKT.2 F p U' B S (notMem_erase 0 U) fun hp0 ↦ by
          have : (#B : ℝ) ≤ #A := Nat.cast_le.mpr (card_le_card hBA)
          have : (#S : ℝ) ≤ #(A - A) :=
            Nat.cast_le.mpr (card_le_card (hSB.trans (sub_subset_sub hBA hBA)))
          exact (by gcongr : (#U' : ℝ) * #B * #S ≤ #U * #A * #(A - A)).trans
            ((hp_cap hp0).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
        rw [show (#U' : ℝ) * #B * #S = #S * #B * #U' by ring, min_comm (#B : ℝ) #S] at hT_le
        have hCB' : (#C : ℝ) ≤ #B := Nat.cast_le.mpr (card_le_card hC_sub_B)
        exact (mixedEnergyI_core_bound (card_le_card hBA) hSne.card_pos hUne.card_pos hL_gt h1τ
          (hτB_fn hAne) (by norm_num) hKT.1 hEB_le (fieldMulMomentEnergy_nonneg _ _ _)
          ((fieldMulMomentEnergy_two_le hC0 U).trans (by gcongr))
          ((fieldMulMomentEnergy_two_eq_mulEnergy_erase_zero hC0 U).symm ▸
            mulEnergy_mul_sq_le_trilinearMulAddEnergy (by positivity)
              fun c hc ↦ (hconv c (mem_of_mem_erase hc)).1) hT_le).trans (by gcongr)

/-- **Lemma 4 (``) over prime fields `ZMod p`**. -/
theorem exists_subsets_add_mul_sq_momentEnergy_zmod :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ K : ℝ → ℝ, (∀ C₀, 0 ≤ C₀ → 0 < K C₀) ∧
    ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), A ≠ ({0} : Finset (ZMod p)) →
    ∃ C B : Finset (ZMod p), C ⊆ B ∧ B ⊆ A ∧ (0 : ZMod p) ∉ C ∧ (#A : ℝ) / 2 ≤ (#B : ℝ) ∧
    (#B : ℝ) / (c₁ * (logFactor #A) ^ 3) ≤ (#C : ℝ) ∧ ∀ (C₀ : ℝ), 0 ≤ C₀ →
    ∀ (U : Finset (ZMod p)), (#U : ℝ) * (#A : ℝ) * (#(A - A) : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
    addMomentEnergy B B 4 * (fieldMulMomentEnergy C U 2) ^ 2 ≤
      K C₀ * (logFactor #A) ^ 5 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 3 :=
  let ⟨c₁, hc₁, K, hK, hm⟩ := exists_subsets_add_mul_sq_momentEnergy_charP.{0}
  ⟨c₁, hc₁, K, hK, fun p _ A hA ↦ let ⟨C, B, h1, h2, h3, h4, h5, hU⟩ := hm (ZMod p) p A hA
    ⟨C, B, h1, h2, h3, h4, h5, fun C₀ hC₀ U hcap ↦ hU C₀ hC₀ U fun _ ↦ hcap⟩⟩

/-- **Lemma 4 (``) in characteristic zero** (no cardinality cutoff). -/
theorem exists_subsets_add_mul_sq_momentEnergy_charZero.{u} :
    ∃ c₁ K : ℝ, 0 < c₁ ∧ 0 < K ∧
    ∀ (F : Type u) [Field F] [CharZero F] [DecidableEq F] (A : Finset F),
    A ≠ ({0} : Finset F) → ∃ C B : Finset F, C ⊆ B ∧ B ⊆ A ∧ (0 : F) ∉ C ∧
    (#A : ℝ) / 2 ≤ (#B : ℝ) ∧ (#B : ℝ) / (c₁ * (logFactor #A) ^ 3) ≤ (#C : ℝ) ∧
    ∀ (U : Finset F), addMomentEnergy B B 4 * (fieldMulMomentEnergy C U 2) ^ 2 ≤
      K * (logFactor #A) ^ 5 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 3 :=
  let ⟨c₁, hc₁, K, hK, hm⟩ := exists_subsets_add_mul_sq_momentEnergy_charP.{u}
  ⟨c₁, K 0, hc₁, hK 0 le_rfl, fun F _ _ _ A hA ↦
    let _ := CharP.ofCharZero F; let ⟨C, B, h1, h2, h3, h4, h5, hU⟩ := hm F 0 A hA
    ⟨C, B, h1, h2, h3, h4, h5, fun U ↦ hU 0 le_rfl U fun hp ↦ (hp rfl).elim⟩⟩

/-- **Lemma 4 (``) in arbitrary characteristic using `Eₘ[C, U]`** (`0 ∉ U`). -/
theorem exists_subsets_add_mulEnergy_sq_charP.{u} :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ K : ℝ → ℝ, (∀ C₀, 0 ≤ C₀ → 0 < K C₀) ∧
    ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p] (A : Finset F),
    A ≠ ({0} : Finset F) → ∃ C B : Finset F, C ⊆ B ∧ B ⊆ A ∧ (0 : F) ∉ C ∧
    (#A : ℝ) / 2 ≤ (#B : ℝ) ∧ (#B : ℝ) / (c₁ * (logFactor #A) ^ 3) ≤ (#C : ℝ) ∧
    ∀ (C₀ : ℝ), 0 ≤ C₀ → ∀ (U : Finset F), (0 : F) ∉ U →
    (p ≠ 0 → (#U : ℝ) * (#A : ℝ) * (#(A - A) : ℝ) ≤ C₀ * (p : ℝ) ^ 2) →
    addMomentEnergy B B 4 * (Eₘ[C, U] : ℝ) ^ 2 ≤
      K C₀ * (logFactor #A) ^ 5 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 3 :=
  let ⟨c₁, hc₁, K, hK, hm⟩ := exists_subsets_add_mul_sq_momentEnergy_charP.{u}
  ⟨c₁, hc₁, K, hK, fun F _ _ p _ A hA ↦ let ⟨C, B, h1, h2, h3, h4, h5, hU⟩ := hm F p A hA
    ⟨C, B, h1, h2, h3, h4, h5, fun C₀ hC₀ U hU0 hcap ↦
      fieldMulMomentEnergy_two_eq_mulEnergy h3 hU0 ▸ hU C₀ hC₀ U hcap⟩⟩

private lemma absurd_singleton_zero_subsets {F : Type*} [Field F] [DecidableEq F] {c₁ K α : ℝ}
    (hc₁ : 0 < c₁) {C B U : Finset F} (hCB : C ⊆ B) (hBA : B ⊆ {0})
    (hB : (#({0} : Finset F) : ℝ) / 2 ≤ (#B : ℝ))
    (hC : (#B : ℝ) / (c₁ * (logFactor #({0} : Finset F)) ^ 3) ≤ (#C : ℝ)) (hU0 : (0 : F) ∉ U)
    (hmU : Nat.floor (max (K * (logFactor 1) ^ α) 0) + 1 ≤ #U)
    (hbd : addMomentEnergy B B 4 * (fieldMulMomentEnergy C U 2) ^ 2 ≤
      K * (logFactor #({0} : Finset F)) ^ α * (#({0} : Finset F) : ℝ) ^ 7 * (#U : ℝ) ^ 3) :
    False := by
  have hB0 : B = {0} := eq_of_subset_of_card_le hBA (by
    rw [card_singleton] at hB ⊢
    exact Nat.succ_le_of_lt ((Nat.cast_pos (α := ℝ)).mp (by linarith)))
  subst hB0; have hC0 : C = {0} := eq_of_subset_of_card_le (hCB.trans hBA) (by
    rw [card_singleton] at hC ⊢; have := logFactor_pos 1
    exact Nat.succ_le_of_lt ((Nat.cast_pos (α := ℝ)).mp (lt_of_lt_of_le (by positivity) hC)))
  subst hC0
  rw [addMomentEnergy_singleton_zero, one_mul, fieldMulMomentEnergy_singleton_zero_left,
    erase_eq_of_notMem hU0, card_singleton, Nat.cast_one, one_pow, mul_one] at hbd
  have hgt : K * (logFactor 1) ^ α < (#U : ℝ) := (le_max_left _ 0).trans_lt
    ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hmU))
  nlinarith [mul_lt_mul_of_pos_right hgt (pow_pos (Nat.cast_pos.mpr (by omega : 0 < #U)) 3)]

/-- **Sharpness of `A ≠ {0}` in Lemma 4 (characteristic zero)**: fails at `A = {0}`. -/
theorem not_exists_const_lemma4_without_ne_singleton_zero (F : Type*) [Field F] [CharZero F]
    [DecidableEq F] :
    ¬ ∃ c₁ K α : ℝ, 0 < c₁ ∧ ∀ (A : Finset F), ∃ C B : Finset F, C ⊆ B ∧ B ⊆ A ∧
      (#A : ℝ) / 2 ≤ (#B : ℝ) ∧ (#B : ℝ) / (c₁ * (logFactor #A) ^ 3) ≤ (#C : ℝ) ∧
      ∀ (U : Finset F), addMomentEnergy B B 4 * (fieldMulMomentEnergy C U 2) ^ 2 ≤
        K * (logFactor #A) ^ α * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 3 := by
  rintro ⟨c₁, K, α, hc₁, hmain⟩; obtain ⟨C, B, hCB, hBA, hB, hC, hU⟩ := hmain {0}
  let U : Finset F := (Icc 1 (Nat.floor (max (K * (logFactor 1) ^ α) 0) + 1)).image Nat.cast
  exact absurd_singleton_zero_subsets hc₁ hCB hBA hB hC (by simp [U])
    (by rw [card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega) (hU U)

/-- **Sharpness of `A ≠ {0}` in Lemma 4 over `ZMod p`**: fails at `A = {0}` (`U = univ \ {0}`). -/
theorem not_exists_const_lemma4_without_ne_singleton_zero_zmod :
    ¬ ∃ c₁ K α : ℝ, 0 < c₁ ∧ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
    ∃ C B : Finset (ZMod p), C ⊆ B ∧ B ⊆ A ∧ (#A : ℝ) / 2 ≤ (#B : ℝ) ∧
    (#B : ℝ) / (c₁ * (logFactor #A) ^ 3) ≤ (#C : ℝ) ∧
    ∀ (U : Finset (ZMod p)), (0 : ZMod p) ∉ U →
    (#U : ℝ) * (#A : ℝ) * (#(A - A) : ℝ) ≤ (p : ℝ) ^ 2 →
    addMomentEnergy B B 4 * (fieldMulMomentEnergy C U 2) ^ 2 ≤
      K * (logFactor #A) ^ α * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 3 := by
  rintro ⟨c₁, K, α, hc₁, hmain⟩; let m := Nat.floor (max (K * (logFactor 1) ^ α) 0) + 1
  obtain ⟨p, hpN, hpPrime⟩ := Nat.exists_infinite_primes (m + 1)
  have : Fact p.Prime := ⟨hpPrime⟩; obtain ⟨C, B, hCB, hBA, hB, hC, hU⟩ := hmain p {0}
  let U : Finset (ZMod p) := univ.erase 0
  have hUc : #U = p - 1 := by rw [card_erase_of_mem (mem_univ 0), card_univ, ZMod.card]
  refine absurd_singleton_zero_subsets hc₁ hCB hBA hB hC (notMem_erase 0 univ)
    (by rw [hUc]; dsimp [m] at hpN; omega) (hU U (notMem_erase 0 univ) ?_)
  rw [show ({0} : Finset (ZMod p)) - {0} = {0} by simp, card_singleton, Nat.cast_one,
    mul_one, mul_one, hUc]
  nlinarith [show ((p - 1 : ℕ) : ℝ) ≤ p by exact_mod_cast Nat.sub_le p 1,
    show (1 : ℝ) ≤ p by exact_mod_cast (by dsimp [m] at hpN; omega : 1 ≤ p)]

/-! ### 4. Lemma 5 (``) -/

private lemma addEnergy_mul_sq_le_mulAddEnergy {F : Type*} [Field F] [DecidableEq F]
    {C U B₀ S : Finset F} {D_lo : ℝ} (hD_lo : 0 ≤ D_lo)
    (hconv : ∀ c ∈ C, D_lo ≤ (#((S ×ˢ B₀).filter fun sb ↦ sb.1 * sb.2 = c) : ℝ)) :
    (E[C, U] : ℝ) * D_lo ^ 2 ≤ (mulAddEnergy S B₀ U : ℝ) := by
  rw [addEnergy, mulAddEnergy_eq_card_filter]
  refine energy_mul_sq_le_of_inj
    (((C ×ˢ C) ×ˢ U ×ˢ U).filter fun x ↦ x.1.1 + x.2.1 = x.1.2 + x.2.2)
    (fun c ↦ (S ×ˢ B₀).filter fun sb ↦ sb.1 * sb.2 = c) _ (C := C) hD_lo
    (fun _ hx ↦ mem_product.mp (mem_product.mp (mem_filter.mp hx).1).1)
    (fun c hc ↦ by exact hconv c hc)
    (fun p ↦ ((p.2.1.1, p.2.1.2, p.1.2.1), (p.2.2.1, p.2.2.2, p.1.2.2))) (fun p hp ↦ by
      simp only [mem_sigma, mem_filter, mem_product] at hp ⊢
      rcases hp with ⟨⟨⟨_, hu₁, hu₂⟩, hadd⟩, ⟨⟨⟨hs₁, hb₁⟩, h1⟩, ⟨⟨hs₂, hb₂⟩, h2⟩⟩⟩
      exact ⟨⟨⟨hs₁, hb₁, hu₁⟩, ⟨hs₂, hb₂, hu₂⟩⟩, by rw [h1, h2]; exact hadd⟩)
    fun ⟨⟨⟨_, _⟩, _, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ h₁ ⟨⟨⟨_, _⟩, _, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ h₂ heq ↦ by
      simp only [Prod.mk.injEq, mem_coe, mem_sigma, mem_filter, mem_product] at h₁ h₂ heq
      rcases heq with ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩; exact Sigma.ext (Prod.ext (Prod.ext
        (h₁.2.1.2.symm.trans h₂.2.1.2) (h₁.2.2.2.symm.trans h₂.2.2.2)) rfl) HEq.rfl

private lemma units_convolution_eq_filter_mul {F : Type*} [Field F] [DecidableEq F]
    (S_u B_u : Finset Fˣ) (u : Fˣ) : S_u.convolution B_u u =
      #((ofUnitsFinset S_u ×ˢ ofUnitsFinset B_u).filter fun sb ↦ sb.1 * sb.2 = (u : F)) := by
  rw [convolution]; refine card_bij (fun sb _ ↦ ((sb.1 : F), (sb.2 : F))) (fun sb h ↦ by
    simp only [mem_filter, mem_product, mem_ofUnitsFinset] at h ⊢
    exact ⟨⟨⟨_, h.1.1, rfl⟩, ⟨_, h.1.2, rfl⟩⟩,
      by simpa [Units.val_mul] using congrArg Units.val h.2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Units.ext (Prod.mk.inj h).1) (Units.ext (Prod.mk.inj h).2))
    fun ⟨_, _⟩ hp ↦ by
      simp only [mem_filter, mem_product, mem_ofUnitsFinset] at hp
      rcases hp with ⟨⟨⟨s, hs, rfl⟩, ⟨b, hb, rfl⟩⟩, hmul⟩
      exact ⟨(s, b), mem_filter.mpr ⟨mem_product.mpr ⟨hs, hb⟩, Units.ext hmul⟩, rfl⟩

/-- **Lemma 5 (``) in arbitrary characteristic**: for **all** finite `A ⊆ F`
over `[Field F] [CharP F p]`, gives `C ⊆ B ⊆ A` (`|A|/2 ≤ |B|`,
`|B| / (c₁ (logFactor #A) ^ 3) ≤ |C|`) bounding
`fieldMulMomentEnergy B B 4 * (addMomentEnergy C U 2) ^ 2`. -/
theorem exists_subsets_mul_add_sq_momentEnergy_charP.{u} :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ K : ℝ → ℝ, (∀ C₀, 0 ≤ C₀ → 0 < K C₀) ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p] (A : Finset F),
        ∃ C B : Finset F, C ⊆ B ∧ B ⊆ A ∧
          (#A : ℝ) / 2 ≤ (#B : ℝ) ∧ (#B : ℝ) / (c₁ * (logFactor #A) ^ 3) ≤ (#C : ℝ) ∧
          ∀ (C₀ : ℝ), 0 ≤ C₀ → ∀ (U : Finset F),
            (p ≠ 0 → (#U : ℝ) * (#A : ℝ) * (#(fieldDivSet A A) : ℝ) ≤ C₀ * (p : ℝ) ^ 2) →
            fieldMulMomentEnergy B B 4 * (addMomentEnergy C U 2) ^ 2 ≤
              K C₀ * (logFactor #A) ^ 5 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 3 := by
  let c₂ : ℝ := 13824; let c₁ : ℝ := 27648
  let K_M := fun C₀ ↦ (exists_const_mulAddEnergy_le_charP.{u} (le_max_right C₀ 0)).choose
  let K : ℝ → ℝ := fun C₀ ↦ max (82944 * 192 * (K_M C₀) ^ 2) (6 * 192)
  have hK_pos : ∀ C₀, 0 ≤ C₀ → 0 < K C₀ := fun _ _ ↦ by positivity
  refine ⟨c₁, by norm_num [c₁], K, hK_pos, fun F _ _ p _ A ↦ ?_⟩
  let L := logFactor #A; have hL_gt := two_div_three_lt_logFactor #A
  have hL_pos := logFactor_pos #A; have hden1 : 0 < c₁ * L ^ 3 := by positivity
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨∅, ∅, Subset.rfl, Subset.rfl, by norm_num, by norm_num, fun _ _ _ _ ↦ by simp⟩
  · by_cases hA_zero : A = {0}
    · subst hA_zero; refine ⟨{0}, {0}, Subset.rfl, Subset.rfl, by norm_num, ?_, fun C₀ hC₀ U _ ↦ ?_⟩
      · rw [card_singleton, Nat.cast_one, div_le_one (by simpa [L] using hden1)]
        have := pow_le_pow_left₀ (by norm_num) (two_div_three_lt_logFactor 1).le 3
        dsimp [c₁]; linarith
      · have := (hK_pos C₀ hC₀).le
        rw [fieldMulMomentEnergy_singleton_zero_right, zero_mul]; positivity
    · let A_u := toUnitsFinset A
      have hAu_ne : A_u.Nonempty := card_pos.mp ((card_toUnitsFinset A).symm ▸
        (erase_zero_nonempty_of_ne_singleton hAne hA_zero).card_pos)
      have hAu_le : #A_u ≤ #A := (card_toUnitsFinset A).trans_le card_erase_le
      have hL_Au := logFactor_mono hAu_le; have hLAu_pos := logFactor_pos #A_u
      obtain ⟨C_u, B_u, S_u, τ, hCB_u, hBA_u, hSB_u, h1τ, hτB_fn, _, hBhalf_u, hC_lo_u, _,
          hShi_u, hconv_u⟩ := exists_subsets_mulMomentEnergy_regular A_u (k := 4) (by norm_num)
      rw [show (144 * ((4 : ℝ) + 2) * (2 : ℝ) ^ (4 : ℝ)) = c₂ by norm_num [c₂]] at hC_lo_u
      let C := ofUnitsFinset C_u; let B₀ := ofUnitsFinset B_u; let S := ofUnitsFinset S_u
      let B : Finset F := if (0 : F) ∈ A then insert 0 B₀ else B₀
      have hB₀0 := zero_notMem_ofUnitsFinset B_u; have hS0 := zero_notMem_ofUnitsFinset S_u
      have hC_sub_B₀ : C ⊆ B₀ := ofUnitsFinset_mono hCB_u
      have hB₀_sub_A : B₀ ⊆ A := fun _ hx ↦
        let ⟨_, hu, e⟩ := mem_ofUnitsFinset.mp hx; e ▸ mem_toUnitsFinset.mp (hBA_u hu)
      have hS_sub_div : S ⊆ fieldDivSet A A := (show S ⊆ fieldDivSet B₀ B₀ by
        dsimp [S, B₀]; rw [← ofUnitsFinset_div]; exact ofUnitsFinset_mono hSB_u).trans
        (fieldDivSet_mono hB₀_sub_A hB₀_sub_A)
      have hBu_ne : B_u.Nonempty := card_pos.mp ((Nat.cast_pos (α := ℝ)).mp
        (lt_of_lt_of_le (by have := (Nat.cast_pos (α := ℝ)).mpr hAu_ne.card_pos; positivity)
          hBhalf_u))
      have hB₀_ne : B₀.Nonempty := card_pos.mp ((card_ofUnitsFinset B_u).symm ▸ hBu_ne.card_pos)
      have hS_ne : S.Nonempty := nonempty_iff_ne_empty.mpr fun hSe ↦ by
        have := one_le_mulMomentEnergy_self hBu_ne (k := 4) (by norm_num)
        simp [show #S_u = 0 by simpa [S, hSe] using (card_ofUnitsFinset S_u).symm] at hShi_u
        linarith
      have hEB₀ : fieldMulMomentEnergy B₀ B₀ 4 ≤ 96 * L * (#S : ℝ) * τ ^ 4 := by
        rw [fieldMulMomentEnergy_eq_mulMomentEnergy_toUnitsFinset hB₀0,
          toUnitsFinset_ofUnitsFinset B_u, show (#S : ℝ) = #S_u by simp [S]]
        exact (energy_rpow_four_le hShi_u).trans (by gcongr)
      have hB_props : C ⊆ B ∧ B ⊆ A ∧ (#A : ℝ) / 2 ≤ (#B : ℝ) ∧ (#B : ℝ) ≤ 2 * #B_u ∧
          fieldMulMomentEnergy B B 4 ≤ 192 * L * (#S : ℝ) * τ ^ 4 := by
        dsimp [B]; split_ifs with h0A
        · have hAu_c : (#A_u : ℝ) = #A - 1 := by
            rw [card_toUnitsFinset, card_erase_of_mem h0A, Nat.cast_sub hAne.card_pos]; norm_num
          have hBc : (#B₀ : ℝ) + 1 ≤ 2 * #B_u := by
            rw [card_ofUnitsFinset]
            exact_mod_cast (by have := hBu_ne.card_pos; omega : #B_u + 1 ≤ 2 * #B_u)
          refine ⟨hC_sub_B₀.trans (subset_insert 0 B₀), insert_subset h0A hB₀_sub_A,
            by rw [card_insert_of_notMem hB₀0, card_ofUnitsFinset]; push_cast; linarith,
            by rw [card_insert_of_notMem hB₀0]; push_cast; exact hBc,
            (fieldMulMomentEnergy_insert_zero_self_le hB₀_ne hB₀0 (by norm_num)).trans
              (by linarith)⟩
        · refine ⟨hC_sub_B₀, hB₀_sub_A,
            by rw [card_ofUnitsFinset, ← card_toUnitsFinset_of_zero_notMem h0A]; exact hBhalf_u,
            by rw [card_ofUnitsFinset]; linarith [Nat.cast_nonneg (α := ℝ) #B₀],
            hEB₀.trans (by gcongr; norm_num)⟩
      have hC_lo : (#B : ℝ) / (c₁ * L ^ 3) ≤ (#C : ℝ) := by
        rw [show (#C : ℝ) = #C_u by simp [C]]
        refine ((div_le_div_of_nonneg_right hB_props.2.2.2.1 hden1.le).trans_eq
          (by dsimp [c₁, c₂]; ring)).trans ((div_le_div_of_nonneg_left (Nat.cast_nonneg _)
            (by positivity) (by gcongr : c₂ * logFactor #A_u ^ 3 ≤ c₂ * L ^ 3)).trans hC_lo_u)
      refine ⟨C, B, hB_props.1, hB_props.2.1, hB_props.2.2.1, hC_lo, fun C₀ hC₀ U hp_cap ↦ ?_⟩
      rcases U.eq_empty_or_nonempty with rfl | hUne; · simp
      have hKM := (exists_const_mulAddEnergy_le_charP.{u} (le_max_right C₀ 0)).choose_spec
      have hT_le := hKM.2 F p S B₀ U hS0 hB₀0 fun hp0 ↦ by
        have := Nat.cast_le (α := ℝ).mpr (card_le_card hS_sub_div)
        have := Nat.cast_le (α := ℝ).mpr (card_le_card hB₀_sub_A)
        rw [show (#S : ℝ) * #B₀ * #U = #U * #B₀ * #S by ring]
        exact (by gcongr : (#U : ℝ) * #B₀ * #S ≤ #U * #A * #(fieldDivSet A A)).trans
          ((hp_cap hp0).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
      have hconv_C : ∀ c ∈ C, (#S : ℝ) * τ / (12 * L * (#A : ℝ)) ≤
          (#((S ×ˢ B₀).filter fun sb ↦ sb.1 * sb.2 = c) : ℝ) := fun c hc ↦ by
        obtain ⟨u, hu, rfl⟩ := mem_ofUnitsFinset.mp hc
        have h1 := (hconv_u u hu).1; rw [units_convolution_eq_filter_mul S_u B_u u] at h1
        have hAu' : (#A_u : ℝ) ≤ #A := Nat.cast_le.mpr hAu_le
        exact (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (by linarith))
          (by positivity) (by gcongr : 12 * logFactor #A_u * (#A_u : ℝ) ≤ 12 * L * #A)).trans
          (by simpa [S] using h1)
      have hECU := (addMomentEnergy_mono_left U hC_sub_B₀ (by norm_num)).trans
        (addMomentEnergy_le_card_mul_min_rpow B₀ U (k := 2) (by norm_num))
      rw [show (2 - 1 : ℝ) = 1 by norm_num, rpow_one] at hECU
      exact mixedEnergyI_core_bound (card_le_card hB₀_sub_A) hS_ne.card_pos hUne.card_pos hL_gt
        h1τ (by simpa [B₀] using hτB_fn hAu_ne) (by norm_num) hKM.1 hB_props.2.2.2.2
        (addMomentEnergy_nonneg _ _ _) hECU ((addMomentEnergy_two C U).symm ▸
          addEnergy_mul_sq_le_mulAddEnergy (by positivity) hconv_C) hT_le

/-- **Lemma 5 (``) over prime fields `ZMod p`** (valid for all `A`). -/
theorem exists_subsets_mul_add_sq_momentEnergy_zmod :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ K : ℝ → ℝ, (∀ C₀, 0 ≤ C₀ → 0 < K C₀) ∧
    ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), ∃ C B : Finset (ZMod p),
    C ⊆ B ∧ B ⊆ A ∧ (#A : ℝ) / 2 ≤ (#B : ℝ) ∧
    (#B : ℝ) / (c₁ * (logFactor #A) ^ 3) ≤ (#C : ℝ) ∧ ∀ (C₀ : ℝ), 0 ≤ C₀ →
    ∀ (U : Finset (ZMod p)), (#U : ℝ) * (#A : ℝ) * (#(fieldDivSet A A) : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
    fieldMulMomentEnergy B B 4 * (addMomentEnergy C U 2) ^ 2 ≤
      K C₀ * (logFactor #A) ^ 5 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 3 :=
  let ⟨c₁, hc₁, K, hK, hm⟩ := exists_subsets_mul_add_sq_momentEnergy_charP.{0}
  ⟨c₁, hc₁, K, hK, fun p _ A ↦ let ⟨C, B, h1, h2, h3, h4, hU⟩ := hm (ZMod p) p A
    ⟨C, B, h1, h2, h3, h4, fun C₀ hC₀ U hcap ↦ hU C₀ hC₀ U fun _ ↦ hcap⟩⟩

/-- **Lemma 5 (``) in characteristic zero** (valid for all `A`, no cutoff). -/
theorem exists_subsets_mul_add_sq_momentEnergy_charZero.{u} :
    ∃ c₁ K : ℝ, 0 < c₁ ∧ 0 < K ∧
    ∀ (F : Type u) [Field F] [CharZero F] [DecidableEq F] (A : Finset F),
    ∃ C B : Finset F, C ⊆ B ∧ B ⊆ A ∧ (#A : ℝ) / 2 ≤ (#B : ℝ) ∧
    (#B : ℝ) / (c₁ * (logFactor #A) ^ 3) ≤ (#C : ℝ) ∧ ∀ (U : Finset F),
    fieldMulMomentEnergy B B 4 * (addMomentEnergy C U 2) ^ 2 ≤
      K * (logFactor #A) ^ 5 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 3 :=
  let ⟨c₁, hc₁, K, hK, hm⟩ := exists_subsets_mul_add_sq_momentEnergy_charP.{u}
  ⟨c₁, K 0, hc₁, hK 0 le_rfl, fun F _ _ _ A ↦
    let _ := CharP.ofCharZero F; let ⟨C, B, h1, h2, h3, h4, hU⟩ := hm F 0 A
    ⟨C, B, h1, h2, h3, h4, fun U ↦ hU 0 le_rfl U fun hp ↦ (hp rfl).elim⟩⟩

/-- **Lemma 5 (``) in arbitrary characteristic using `E[C, U]`**. -/
theorem exists_subsets_mul_addEnergy_sq_charP.{u} :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ K : ℝ → ℝ, (∀ C₀, 0 ≤ C₀ → 0 < K C₀) ∧
    ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p] (A : Finset F),
    ∃ C B : Finset F, C ⊆ B ∧ B ⊆ A ∧ (#A : ℝ) / 2 ≤ (#B : ℝ) ∧
    (#B : ℝ) / (c₁ * (logFactor #A) ^ 3) ≤ (#C : ℝ) ∧ ∀ (C₀ : ℝ), 0 ≤ C₀ →
    ∀ (U : Finset F), (p ≠ 0 → (#U : ℝ) * (#A : ℝ) * (#(fieldDivSet A A) : ℝ) ≤
      C₀ * (p : ℝ) ^ 2) → fieldMulMomentEnergy B B 4 * (E[C, U] : ℝ) ^ 2 ≤
      K C₀ * (logFactor #A) ^ 5 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 3 :=
  let ⟨c₁, hc₁, K, hK, hm⟩ := exists_subsets_mul_add_sq_momentEnergy_charP.{u}
  ⟨c₁, hc₁, K, hK, fun F _ _ p _ A ↦ let ⟨C, B, h1, h2, h3, h4, hU⟩ := hm F p A
    ⟨C, B, h1, h2, h3, h4, fun C₀ hC₀ U hcap ↦ addMomentEnergy_two C U ▸ hU C₀ hC₀ U hcap⟩⟩

end Papers.arxiv_2103_08252
