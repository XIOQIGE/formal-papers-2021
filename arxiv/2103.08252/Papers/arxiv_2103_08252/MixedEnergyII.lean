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
public import Papers.arxiv_2103_08252.BilinearIncidence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed-Energy Bounds II (`arxiv-2103.08252`, Lemmas 8 and 9)

Formalizes Section 2.3 (*Energy Bounds II*, lines 266–325) of Mohammadi–Stevens
(`arXiv:2103.08252`): Lemma 8 (``, `exists_subsets_mul_add_momentEnergy_*`),
Lemma 9 (``, `exists_subsets_add_mul_momentEnergy_*` under `A ≠ {0}`),
sharpness counterexample `not_exists_const_lemma9_without_ne_singleton_zero` at `A = {0}`, and
witnesses `witness_mixedEnergyII_{zmod5,rat}`.

## Formalization notes

In `main.tex` line 321, Lemma 9 omits `A ≠ {0}`: at `A = {0}` and `U = (ZMod p)ˣ`,
`\E_4({0}) * \E_4^\times({0}, U) = (p - 1) ^ 4` while
`|A - A| |A| |A / U| |U| ^ 2 = (p - 1) ^ 2 ≤ p ^ 4`.
-/

public section

namespace Papers.arxiv_2103_08252

open Finset Real
open scoped BigOperators Pointwise

section Helpers

private lemma ne_singleton_zero_iff {α : Type*} [Zero α] [DecidableEq α] (A : Finset α) :
    A ≠ {0} ↔ A = ∅ ∨ (A.erase 0).Nonempty :=
  ⟨fun h ↦ or_iff_not_imp_left.mpr fun hne ↦ by_contra fun h0 ↦ (subset_singleton_iff.mp fun x
    hx ↦ mem_singleton.mpr (by_contra fun hx0 ↦ h0 ⟨x, mem_erase.mpr ⟨hx0, hx⟩⟩)).elim hne h,
   fun h hA ↦ by rcases h with rfl | ⟨_, ha⟩ <;> simp_all⟩

private lemma ofUnitsFinset_subset {F : Type*} [Field F] {S T : Finset Fˣ} (h : S ⊆ T) :
    ofUnitsFinset S ⊆ ofUnitsFinset T := fun _ hx ↦
  let ⟨u, hu, he⟩ := mem_ofUnitsFinset.mp hx; mem_ofUnitsFinset.mpr ⟨u, h hu, he⟩

private lemma card_mul_min_cube_mono {c u a u' : ℝ} (hc0 : 0 ≤ c) (hu0 : 0 ≤ u)
    (hca : c ≤ a) (huu : u ≤ u') : c * u * (min c u) ^ 3 ≤ a * u' * (min a u') ^ 3 :=
  mul_le_mul (mul_le_mul hca huu hu0 (hc0.trans hca)) (pow_le_pow_left₀ (le_min hc0 hu0)
    (min_le_min hca huu) 3) (pow_nonneg (le_min hc0 hu0) 3)
    (mul_nonneg (hc0.trans hca) (hu0.trans huu))

private lemma energy_dyadic_scale {m n : ℕ} {E x y t : ℝ} (hmn : m ≤ n) (hx : x ≤ y)
    (hx0 : 0 ≤ x) (hE : E ≤ 6 * (2 : ℝ) ^ (4 : ℝ) * logFactor m * x * t ^ (4 : ℝ)) :
    E ≤ 96 * logFactor n * y * t ^ 4 := by
  rw [show (6 : ℝ) * (2 : ℝ) ^ (4 : ℝ) = 96 by norm_num,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hE
  have := logFactor_mono hmn; have := logFactor_pos n; exact hE.trans (by gcongr)

private lemma twelve_log_mono {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    0 < 12 * logFactor m * (m : ℝ) ∧ 12 * logFactor m * (m : ℝ) ≤ 12 * logFactor n * (n : ℝ) :=
  ⟨mul_pos (mul_pos (by norm_num) (logFactor_pos m)) (Nat.cast_pos.mpr hm),
   by have := logFactor_mono hmn; have := (logFactor_pos n).le; gcongr⟩

private lemma card_le_add_sdiff {α β : Type*} [DecidableEq β] (g : Finset β → Finset α)
    (D₁ D₂ : Finset β) (h : ∀ x ∈ g D₁, x ∈ g D₂ ∨ x ∈ g (D₁ \ D₂)) :
    (#(g D₁) : ℝ) ≤ (#(g D₂) : ℝ) + (#(g (D₁ \ D₂)) : ℝ) := by
  classical
  exact_mod_cast (card_le_card (t := g D₂ ∪ g (D₁ \ D₂)) fun x hx ↦
    (h x hx).elim (mem_union_left _) (mem_union_right _)).trans (card_union_le _ _)

private lemma rpow_three_quarters_half_pow4 {X U : ℝ} (hX : 0 ≤ X) (hU : 0 ≤ U) :
    (X ^ (3 / 4 : ℝ) * U ^ (1 / 2 : ℝ)) ^ 4 = X ^ 3 * U ^ 2 := by
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hX, ← Real.rpow_natCast, ← Real.rpow_mul hU]
  norm_num

private lemma fieldDivRep_le_card_right {F : Type*} [Field F] [DecidableEq F]
    (A B : Finset F) (x : F) : fieldDivRep A B x ≤ #(B.erase 0) := by
  rw [fieldDivRep_def]; refine card_le_card_of_injOn Prod.snd
    (fun _ h ↦ (mem_product.mp (mem_filter.mp h).1).2) fun ⟨a₁, _⟩ h₁ ⟨a₂, _⟩ h₂ hb ↦ ?_
  dsimp at hb; subst hb; simp only [mem_coe, mem_filter, mem_product, mem_erase] at h₁ h₂
  exact Prod.ext (by rw [← div_mul_cancel₀ a₁ h₁.1.2.1, h₁.2, ← h₂.2,
    div_mul_cancel₀ a₂ h₁.1.2.1]) rfl

private lemma sum_fieldDivRep {F : Type*} [Field F] [DecidableEq F] (A B : Finset F) :
    ∑ x ∈ fieldDivSet A B, fieldDivRep A B x = #A * #(B.erase 0) := by
  simp_rw [fieldDivRep_def]; rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem fun ⟨a, b⟩
    hab ↦ let ⟨ha, hb⟩ := mem_product.mp hab
    mem_fieldDivSet_iff.mpr ⟨a, ha, b, (mem_erase.mp hb).2, (mem_erase.mp hb).1, rfl⟩,
    card_product]

private lemma fieldMulMomentEnergy_le_card_pow_five {F : Type*} [Field F] [DecidableEq F]
    (B : Finset F) : fieldMulMomentEnergy B B 4 ≤ (#B : ℝ) ^ 5 := by
  have hsum : ∑ x ∈ fieldDivSet B B, (fieldDivRep B B x : ℝ) ≤ (#B : ℝ) ^ 2 := by
    exact_mod_cast (sum_fieldDivRep B B).trans_le
      ((Nat.mul_le_mul_left #B card_erase_le).trans_eq (sq #B).symm)
  rw [fieldMulMomentEnergy_def, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num]
  calc ∑ x ∈ fieldDivSet B B, (fieldDivRep B B x : ℝ) ^ ((4 : ℕ) : ℝ)
      ≤ ∑ x ∈ fieldDivSet B B, (fieldDivRep B B x : ℝ) * (#B : ℝ) ^ 3 := sum_le_sum fun x _ ↦ by
        rw [Real.rpow_natCast, pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
          ((fieldDivRep_le_card_right B B x).trans card_erase_le)) 3) (Nat.cast_nonneg _)
    _ = (∑ x ∈ fieldDivSet B B, (fieldDivRep B B x : ℝ)) * (#B : ℝ) ^ 3 := (sum_mul ..).symm
    _ ≤ (#B : ℝ) ^ 2 * (#B : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = (#B : ℝ) ^ 5 := by ring

private lemma fieldMulMomentEnergy_insert_zero_le {F : Type*} [Field F] [DecidableEq F]
    (B₀ : Finset F) (hB₀ : (0 : F) ∉ B₀) : fieldMulMomentEnergy (insert 0 B₀) (insert 0 B₀) 4 ≤
      fieldMulMomentEnergy B₀ B₀ 4 + (#B₀ : ℝ) ^ 4 := by
  have h0 : (0 : F) ∉ fieldDivSet B₀ B₀ := fun h ↦
    let ⟨_, ha, _, _, hb0, hab⟩ := mem_fieldDivSet_iff.mp h
    (div_eq_zero_iff.mp hab).elim (fun h' ↦ hB₀ (h' ▸ ha)) hb0
  have hsub : fieldDivSet (insert 0 B₀) (insert 0 B₀) ⊆ insert 0 (fieldDivSet B₀ B₀) := by
    rintro x hx; rcases mem_fieldDivSet_iff.mp hx with ⟨a, ha, b, hb, hb0, rfl⟩
    rcases mem_insert.mp ha with rfl | haB₀; · rw [zero_div]; exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_fieldDivSet_iff.mpr
      ⟨a, haB₀, b, (mem_insert.mp hb).resolve_left hb0, hb0, rfl⟩)
  rw [fieldMulMomentEnergy_def, fieldMulMomentEnergy_def]
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
  rw [sum_insert h0, add_comm, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine add_le_add (sum_le_sum fun x hx ↦ Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr
    (by rw [fieldDivRep_def, fieldDivRep_def]; refine card_le_card fun ⟨a, b⟩ hab ↦ ?_
        simp only [mem_filter, mem_product, mem_insert, erase_insert hB₀,
          erase_eq_of_notMem hB₀] at hab ⊢
        exact ⟨⟨hab.1.1.resolve_left fun ha0 ↦
          h0 (by rw [ha0, zero_div] at hab; exact hab.2 ▸ hx), hab.1.2⟩, hab.2⟩)) (by norm_num))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
      ((fieldDivRep_le_card_right _ _ 0).trans_eq (congrArg Finset.card (erase_insert hB₀)))) 4)

private lemma addMomentEnergy_insert_zero_le {F : Type*} [Field F] [DecidableEq F]
    (B₀ : Finset F) : addMomentEnergy (insert 0 B₀) (insert 0 B₀) 4 ≤
      81 * addMomentEnergy B₀ B₀ 4 + 16 * (#(insert 0 B₀) : ℝ) ^ 2 := by
  let B := insert (0 : F) B₀
  have hconv : ∀ x : F, B.addConvolution (-B) x ≤ B₀.addConvolution (-B₀) x + 2 := fun x ↦ by
    rw [← card_sub_eq, ← card_sub_eq]
    refine (card_le_card (t := (B₀ ×ˢ B₀).filter (fun p ↦ p.1 - p.2 = x) ∪ {(0, -x), (x, 0)})
      fun ⟨b₁, b₂⟩ hp ↦ ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_le_two _))
    simp only [B, mem_filter, mem_product, mem_insert] at hp
    rcases hp with ⟨⟨rfl | hb₁', rfl | hb₂'⟩, heq⟩ <;> [
      rw [show (0 : F) = -x by linear_combination -heq];
      rw [show b₂ = -x by linear_combination -heq];
      rw [show b₁ = x by linear_combination heq];
      exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hb₁', hb₂'⟩, heq⟩)] <;>
      exact mem_union_right _ (by simp)
  have hr : ∀ r : ℕ, ((r + 2 : ℕ) : ℝ) ^ (4 : ℝ) ≤ 81 * (r : ℝ) ^ (4 : ℝ) + 16 := fun r ↦ by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    rcases r with _ | r; · norm_num
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith :
      ((r + 1 + 2 : ℕ) : ℝ) ≤ 3 * ((r + 1 : ℕ) : ℝ)) 4,
      show (3 * ((r + 1 : ℕ) : ℝ)) ^ 4 = 81 * ((r + 1 : ℕ) : ℝ) ^ 4 by ring]
  have hsum : addMomentEnergy B₀ B₀ 4 =
      ∑ x ∈ B - B, (B₀.addConvolution (-B₀) x : ℝ) ^ (4 : ℝ) := by
    rw [addMomentEnergy_def]; refine sum_subset (sub_subset_sub (subset_insert 0 B₀)
      (subset_insert 0 B₀)) fun x _ hx ↦ by
        have : B₀.addConvolution (-B₀) x = 0 := by_contra fun hne ↦
          hx (sub_eq_add_neg B₀ B₀ ▸ addConvolution_pos.mp (Nat.pos_of_ne_zero hne))
        simp [this]
  rw [addMomentEnergy_def, hsum]; refine (sum_le_sum fun x _ ↦ (Real.rpow_le_rpow
    (Nat.cast_nonneg _) (Nat.cast_le.mpr (hconv x)) (by norm_num)).trans (hr _)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have : (#(B - B) : ℝ) ≤ (#B : ℝ) ^ 2 := by exact_mod_cast card_sub_le.trans_eq (sq #B).symm
  linarith

private lemma convolution_units_eq_card_filter_mul {F : Type*} [Field F] [DecidableEq F]
    (S' B' : Finset Fˣ) (c' : Fˣ) : S'.convolution B' c' = #((ofUnitsFinset S' ×ˢ
      ofUnitsFinset B').filter fun sb ↦ sb.1 * sb.2 = (c' : F)) := by
  rw [convolution]; refine card_bij (fun p _ ↦ ((p.1 : F), (p.2 : F)))
    (fun ⟨_, _⟩ hp ↦ let ⟨hp, he⟩ := mem_filter.mp hp; let ⟨hs, hb⟩ := mem_product.mp hp
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_ofUnitsFinset.mpr ⟨_, hs, rfl⟩,
        mem_ofUnitsFinset.mpr ⟨_, hb, rfl⟩⟩, by simpa [Units.val_mul] using congrArg Units.val he⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Units.ext (Prod.mk.inj h).1) (Units.ext (Prod.mk.inj h).2))
    fun ⟨_, _⟩ hp ↦ by
      rcases mem_filter.mp hp with ⟨hprod, heq⟩; rcases mem_product.mp hprod with ⟨hx, hy⟩
      obtain ⟨s, hs, rfl⟩ := mem_ofUnitsFinset.mp hx; obtain ⟨b, hb, rfl⟩ := mem_ofUnitsFinset.mp hy
      exact ⟨(s, b), mem_filter.mpr ⟨mem_product.mpr ⟨hs, hb⟩,
        Units.ext (by simpa [Units.val_mul] using heq)⟩, rfl⟩

private lemma double_count_prod_card_le {α β : Type*} [DecidableEq α]
    {D C U' S B₀ : Finset α} (f₁ f₂ : α × α → α) {t num den₀ den : ℝ} {T : Finset β}
    (φ : α × α × α × α → β) (hφ : Function.Injective φ)
    (hD : ∀ d ∈ D, t ≤ (#((C ×ˢ U').filter fun cu ↦ f₁ cu = d) : ℝ))
    (hC : ∀ c ∈ C, num / den₀ ≤ (#((S ×ˢ B₀).filter fun sb ↦ f₂ sb = c) : ℝ))
    (hnum : 0 ≤ num) (hden₀ : 0 < den₀) (hden_le : den₀ ≤ den)
    (hmap : ∀ d ∈ D, ∀ c ∈ C, ∀ u ∈ U', f₁ (c, u) = d →
      ∀ s ∈ S, ∀ b ∈ B₀, f₂ (s, b) = c → φ (s, b, d, u) ∈ T) :
    (#D : ℝ) * t * num ≤ den * (#T : ℝ) := by
  let E₃ := D.sigma fun d ↦ (C ×ˢ U').filter fun cu ↦ f₁ cu = d
  let Fset := E₃.sigma fun x ↦ (S ×ˢ B₀).filter fun sb ↦ f₂ sb = x.2.1
  have hDt : (#D : ℝ) * t ≤ (#E₃ : ℝ) := by
    simp only [E₃, card_sigma, Nat.cast_sum]; simpa [sum_const, nsmul_eq_mul] using sum_le_sum hD
  have hF_lo : num / den₀ * (#E₃ : ℝ) ≤ (#Fset : ℝ) := by
    simp only [Fset, card_sigma, Nat.cast_sum]
    simpa [sum_const, nsmul_eq_mul, mul_comm] using sum_le_sum (s := E₃) fun x hx ↦
      hC x.2.1 (mem_product.mp (mem_filter.mp (mem_sigma.mp hx).2).1).1
  have hF_le : #Fset ≤ #T := card_le_card_of_injOn (fun y ↦ φ (y.2.1, y.2.2, y.1.1, y.1.2.2))
    (fun ⟨⟨d, c, u⟩, ⟨s, b⟩⟩ hy ↦ by
      simp only [Fset, E₃, mem_coe, mem_sigma, mem_filter, mem_product] at hy
      exact hmap d hy.1.1 c hy.1.2.1.1 u hy.1.2.1.2 hy.1.2.2 s hy.2.1.1 b hy.2.1.2 hy.2.2)
    fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ h₁ ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ h₂ heq ↦ by
      obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using hφ heq
      have hc₁ := (mem_filter.mp (mem_sigma.mp (mem_coe.mp h₁)).2).2
      have hc₂ := (mem_filter.mp (mem_sigma.mp (mem_coe.mp h₂)).2).2
      dsimp only at hc₁ hc₂; rw [hc₁] at hc₂; subst hc₂; rfl
  exact ((div_le_iff₀ hden₀).mp (((show (#D : ℝ) * t * num / den₀ = num / den₀ * ((#D : ℝ) * t)
    by ring).trans_le (mul_le_mul_of_nonneg_left hDt (div_nonneg hnum hden₀.le))).trans
    (hF_lo.trans (by exact_mod_cast hF_le)))).trans
    ((mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg _)).trans_eq (mul_comm _ _))

private lemma subadditive_partition_const {α : Type*} [DecidableEq α] (f : Finset α → ℝ)
    (hf0 : f ∅ = 0) (hfsub : ∀ A B : Finset α, B ⊆ A → f A ≤ f B + f (A \ B)) {D₀ : Finset α}
    {m : ℕ} (hm : 1 ≤ m) {C : ℝ} (hC : 0 ≤ C) (hsmall : ∀ D' ⊆ D₀, #D' ≤ m → f D' ≤ C) :
    ∀ n : ℕ, ∀ D ⊆ D₀, #D ≤ n → f D ≤ (((#D + m - 1) / m : ℕ) : ℝ) * C
  | 0, D, _, hDn => by obtain rfl : D = ∅ := card_eq_zero.mp (by omega); rw [hf0]; positivity
  | n + 1, D, hDsub, hDn => by
    by_cases hD0 : D = ∅; · subst hD0; rw [hf0]; positivity
    by_cases hDm : #D ≤ m
    · have := (nonempty_iff_ne_empty.mpr hD0).card_pos
      rw [show (#D + m - 1) / m = 1 by rw [show #D + m - 1 = m * 1 + (#D - 1) by omega,
        Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)], Nat.cast_one, one_mul]
      exact hsmall D hDsub hDm
    · push Not at hDm; obtain ⟨D₁, hD₁sub, hD₁card⟩ := exists_subset_card_eq hDm.le
      have hD₂card : #(D \ D₁) = #D - m := by rw [card_sdiff_of_subset hD₁sub, hD₁card]
      have hk_eq : (#D + m - 1) / m = (#(D \ D₁) + m - 1) / m + 1 :=
        (congrArg (· / m) (by omega : #D + m - 1 = (#(D \ D₁) + m - 1) + m)).trans
          (Nat.add_div_right _ (by omega))
      refine (hfsub D D₁ hD₁sub).trans ((add_le_add (hsmall D₁ (hD₁sub.trans hDsub) hD₁card.le)
        (subadditive_partition_const f hf0 hfsub hm hC hsmall n (D \ D₁)
          (sdiff_subset.trans hDsub) (by omega))).trans_eq ?_)
      rw [hk_eq]; push_cast; ring

private lemma three_term_max_cases {X T₁ T₂ T₃ : ℝ} (h : X ≤ T₁ + T₂ + T₃) :
    X ≤ 3 * T₁ ∨ X ≤ 3 * T₂ ∨ X ≤ 3 * T₃ := by by_contra! h'; linarith

private lemma mixedEnergy_case3 {A U B₀ S D τ t L K₁ : ℝ} (hDpos : 0 < D) (hS0 : 0 ≤ S)
    (hτpos : 0 < τ) (htpos : 0 < t) (hB_le : B₀ ≤ A) (hτA : τ ≤ A) (ht_A : t ≤ A) (ht_U : t ≤ U)
    (hDt : D * t ≤ A * U) (hK₁ : 0 ≤ K₁) (hL : 0 ≤ L)
    (hbound : D * t * S * τ ≤ K₁ * L * A * (B₀ * D)) :
    S * τ ^ 4 * D * t ^ 4 ≤ K₁ * L * A ^ 7 * U ^ 2 := by
  have hA0 := (htpos.trans_le ht_A).le; have hU0 := htpos.le.trans ht_U
  have hSτt : S * τ * t ≤ K₁ * L * A ^ 2 :=
    (le_of_mul_le_mul_left (by linarith : D * (S * τ * t) ≤ D * (K₁ * L * A * B₀)) hDpos).trans
      ((mul_le_mul_of_nonneg_left hB_le (by positivity)).trans_eq (by ring))
  exact (show S * τ ^ 4 * D * t ^ 4 = (τ ^ 3 * (S * τ * t)) * ((D * t) * (t * t)) by ring).trans_le
    ((by gcongr : _ ≤ (A ^ 3 * (K₁ * L * A ^ 2)) * ((A * U) * (A * U))).trans_eq (by ring))

private lemma zmod_energy_core_bound {F : Type*} {A U B₀ S D : Finset F} {τ t K_inc count : ℝ}
    (hB₀A : B₀ ⊆ A) (hSne : S.Nonempty) (hDne : D.Nonempty) (hUne : U.Nonempty) (h1τ : 1 ≤ τ)
    (hτB₀ : τ ≤ (#B₀ : ℝ)) (h1t : 1 ≤ t) (htA : t ≤ (#A : ℝ)) (htU : t ≤ (#U : ℝ))
    (hSτ : (#S : ℝ) * τ ≤ (#B₀ : ℝ) ^ 2) (hDt : (#D : ℝ) * t ≤ (#A : ℝ) * (#U : ℝ))
    (hinc : count ≤ K_inc * (((#S : ℝ) * (#B₀ : ℝ) * (#D : ℝ)) ^ (3 / 4 : ℝ) *
      (#U : ℝ) ^ (1 / 2 : ℝ) + (#S : ℝ) * (#U : ℝ) + (#B₀ : ℝ) * (#D : ℝ)))
    (hcore_dc : (#D : ℝ) * t * (#S : ℝ) * τ ≤ 12 * logFactor #A * (#A : ℝ) * count) :
    (#S : ℝ) * τ ^ 4 * (#D : ℝ) * t ^ 4 ≤
      8 * (max (36 * K_inc) 1) ^ 4 * (logFactor #A) ^ 4 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 2 := by
  set K₁ := max (36 * K_inc) 1; set L := logFactor #A
  set A₀ : ℝ := (#A : ℝ); set U₀ : ℝ := (#U : ℝ); set B : ℝ := (#B₀ : ℝ)
  set S₀ : ℝ := (#S : ℝ); set D₀ : ℝ := (#D : ℝ)
  have hK₁ : 1 ≤ K₁ := le_max_right _ _; have hL : 1 / 2 ≤ L := half_le_logFactor #A
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hUpos : 0 < U₀ := Nat.cast_pos.mpr hUne.card_pos
  have hSpos : 0 < S₀ := Nat.cast_pos.mpr hSne.card_pos
  have hDpos : 0 < D₀ := Nat.cast_pos.mpr hDne.card_pos
  have hB_le : B ≤ A₀ := Nat.cast_le.mpr (card_le_card hB₀A)
  have hBpos : 0 < B := zero_lt_one.trans_le (h1τ.trans hτB₀)
  have hApos : 0 < A₀ := hBpos.trans_le hB_le
  have hKL : K₁ * L ≤ 8 * K₁ ^ 4 * L ^ 4 := by
    have : (1 : ℝ) ≤ 8 * L ^ 3 := by linarith [pow_le_pow_left₀ (by norm_num) hL 3]
    have : (1 : ℝ) ≤ K₁ ^ 3 := one_le_pow₀ hK₁
    exact (show K₁ * L = 1 * 1 * (K₁ * L) by ring).trans_le
      ((by gcongr : _ ≤ K₁ ^ 3 * (8 * L ^ 3) * (K₁ * L)).trans_eq (by ring))
  have hmain := (hcore_dc.trans (mul_le_mul_of_nonneg_left hinc (by positivity))).trans_eq
    (mul_assoc _ _ _).symm
  have hscale : ∀ {X : ℝ}, D₀ * t * S₀ * τ ≤ 3 * (12 * L * A₀ * K_inc * X) → 0 ≤ X →
      D₀ * t * S₀ * τ ≤ K₁ * L * A₀ * X := fun hX h0 ↦ hX.trans (by
    have := le_max_left (36 * K_inc) 1
    have : 3 * (12 * L * A₀ * K_inc) ≤ K₁ * L * A₀ := by nlinarith [mul_nonneg hLpos.le hApos.le]
    exact (mul_le_mul_of_nonneg_right this h0).trans_eq' (by ring))
  rcases three_term_max_cases (by linarith : D₀ * t * S₀ * τ ≤ 12 * L * A₀ * K_inc *
      ((S₀ * B * D₀) ^ (3 / 4 : ℝ) * U₀ ^ (1 / 2 : ℝ)) + 12 * L * A₀ * K_inc * (S₀ * U₀) +
      12 * L * A₀ * K_inc * (B * D₀)) with h1 | h2 | h3
  · have h4 : (D₀ * t * S₀ * τ) ^ 4 ≤ (K₁ * L * A₀) ^ 4 * ((S₀ * B * D₀) ^ 3 * U₀ ^ 2) :=
      (pow_le_pow_left₀ (by positivity) (hscale h1 (by positivity)) 4).trans_eq
        (by rw [mul_pow, rpow_three_quarters_half_pow4 (by positivity) hUpos.le])
    have hcancel : S₀ * τ ^ 4 * D₀ * t ^ 4 ≤ K₁ ^ 4 * L ^ 4 * A₀ ^ 4 * B ^ 3 * U₀ ^ 2 :=
      le_of_mul_le_mul_left (a := D₀ ^ 3 * S₀ ^ 3) (by linarith
        [(show (D₀ * t * S₀ * τ) ^ 4 = D₀ ^ 3 * S₀ ^ 3 * (S₀ * τ ^ 4 * D₀ * t ^ 4) by ring),
         (show (K₁ * L * A₀) ^ 4 * ((S₀ * B * D₀) ^ 3 * U₀ ^ 2) =
           D₀ ^ 3 * S₀ ^ 3 * (K₁ ^ 4 * L ^ 4 * A₀ ^ 4 * B ^ 3 * U₀ ^ 2) by ring)]) (by positivity)
    exact (hcancel.trans_eq (by ring)).trans ((by gcongr; norm_num :
      1 * K₁ ^ 4 * L ^ 4 * A₀ ^ 4 * B ^ 3 * U₀ ^ 2 ≤
        8 * K₁ ^ 4 * L ^ 4 * A₀ ^ 4 * A₀ ^ 3 * U₀ ^ 2).trans_eq (by ring))
  · have hSτA := hSτ.trans (pow_le_pow_left₀ hBpos.le hB_le 2)
    have hτA := hτB₀.trans hB_le
    have hDtτ : D₀ * t * τ ≤ K₁ * L * A₀ * U₀ :=
      le_of_mul_le_mul_left (by linarith [hscale h2 (by positivity)]) hSpos
    calc S₀ * τ ^ 4 * D₀ * t ^ 4 = (S₀ * τ) * τ ^ 2 * (D₀ * t * τ) * t ^ 2 * t := by ring
      _ ≤ A₀ ^ 2 * A₀ ^ 2 * (K₁ * L * A₀ * U₀) * A₀ ^ 2 * U₀ := by gcongr
      _ = (K₁ * L) * (A₀ ^ 7 * U₀ ^ 2) := by ring
      _ ≤ (8 * K₁ ^ 4 * L ^ 4) * (A₀ ^ 7 * U₀ ^ 2) :=
          mul_le_mul_of_nonneg_right hKL (by positivity)
      _ = 8 * K₁ ^ 4 * L ^ 4 * A₀ ^ 7 * U₀ ^ 2 := by ring
  · have hm3 := mixedEnergy_case3 hDpos hSpos.le (zero_lt_one.trans_le h1τ)
      (zero_lt_one.trans_le h1t) hB_le (hτB₀.trans hB_le) htA htU hDt (by positivity) hLpos.le
      (hscale h3 (by positivity))
    calc S₀ * τ ^ 4 * D₀ * t ^ 4 ≤ (K₁ * L) * (A₀ ^ 7 * U₀ ^ 2) := by linarith
      _ ≤ (8 * K₁ ^ 4 * L ^ 4) * (A₀ ^ 7 * U₀ ^ 2) :=
          mul_le_mul_of_nonneg_right hKL (by positivity)
      _ = 8 * K₁ ^ 4 * L ^ 4 * A₀ ^ 7 * U₀ ^ 2 := by ring

private lemma charP_partition_algebra {A U B₀ S D τ t K₁ M L p m k c : ℝ}
    (hUpos : 0 < U) (hSpos : 0 < S) (hDpos : 0 < D) (hp_pos : 0 < p) (hm_pos : 0 < m)
    (hk0 : 0 ≤ k) (hτpos : 0 < τ) (htpos : 0 < t) (hK₁ : 1 ≤ K₁) (hM : 1 ≤ M) (hL : 1 / 2 ≤ L)
    (hc0 : 0 ≤ c) (hB0 : 0 ≤ B₀) (hB_le : B₀ ≤ A) (hS_le : S ≤ A ^ 2) (hτA : τ ≤ A) (htA : t ≤ A)
    (htU : t ≤ U) (hSτ : S * τ ≤ A ^ 2) (hDt : D * t ≤ A * U)
    (hcapM : A ^ 8 * U ^ 2 ≤ M ^ 3 * p ^ 6) (hkm : k * m ≤ 2 * D)
    (hm_inv : 1 / m ≤ 2 * (S * B₀) / p ^ 2) (hc : 3 * c ≤ K₁ * L * A) (hmain : D * t * S * τ ≤
      c * (k * ((S * B₀ * m) ^ (3 / 4 : ℝ) * U ^ (1 / 2 : ℝ) + S * U + B₀ * m))) :
    S * τ ^ 4 * D * t ^ 4 ≤ 128 * K₁ ^ 3 * M ^ 3 * L ^ 4 * A ^ 7 * U ^ 2 := by
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL; have hApos : 0 < A := htpos.trans_le htA
  have hk_div : k ≤ 2 * D / m := (le_div_iff₀ hm_pos).mpr hkm
  have hprod_cube : S * τ ^ 4 * D * t ^ 4 ≤ A ^ 3 * U * (t * τ) ^ 3 :=
    (show S * τ ^ 4 * D * t ^ 4 = (S * τ) * (D * t) * (t * τ) ^ 3 by ring).trans_le
      ((by gcongr : _ ≤ A ^ 2 * (A * U) * (t * τ) ^ 3).trans_eq (by ring))
  have hL_le3 : L ^ 3 ≤ 2 * L ^ 4 := (one_mul _).symm.trans_le
    ((by gcongr; linarith : 1 * L ^ 3 ≤ (2 * L) * L ^ 3).trans_eq (by ring))
  have hcap' : A ^ 8 * U ^ 2 / p ^ 6 ≤ M ^ 3 := (div_le_iff₀ (by positivity)).mpr hcapM
  rcases three_term_max_cases (by linarith : D * t * S * τ ≤ c * (k * ((S * B₀ * m) ^
      (3 / 4 : ℝ) * U ^ (1 / 2 : ℝ))) + c * (k * (S * U)) + c * (k * (B₀ * m))) with h1 | h2 | h3
  · have h4 : (D * S) ^ 4 * (t * τ) ^ 4 ≤
        (K₁ * L * A) ^ 4 * (2 * D / m) ^ 4 * ((S * B₀ * m) ^ 3 * U ^ 2) :=
      (show (D * S) ^ 4 * (t * τ) ^ 4 = (D * t * S * τ) ^ 4 by ring).trans_le
        ((pow_le_pow_left₀ (by positivity) (by linarith :
          D * t * S * τ ≤ (3 * c) * k * ((S * B₀ * m) ^ (3 / 4 : ℝ) * U ^ (1 / 2 : ℝ))) 4).trans
          (by rw [mul_pow, mul_pow, rpow_three_quarters_half_pow4 (by positivity) hUpos.le]
              gcongr))
    have htτ4 : (t * τ) ^ 4 ≤ 32 * K₁ ^ 4 * L ^ 4 * A ^ 8 * U ^ 2 / p ^ 2 := by
      refine le_of_mul_le_mul_left (a := (D * S) ^ 4) ?_ (by positivity)
      calc (D * S) ^ 4 * (t * τ) ^ 4
          ≤ 16 * (K₁ * L * A) ^ 4 * D ^ 4 * (S * B₀) ^ 3 * (1 / m) * U ^ 2 :=
              h4.trans_eq (by field_simp [hm_pos.ne']; ring)
        _ ≤ 16 * (K₁ * L * A) ^ 4 * D ^ 4 * (S * B₀) ^ 3 * (2 * (S * B₀) / p ^ 2) * U ^ 2 := by
              gcongr
        _ = (D * S) ^ 4 * (32 * K₁ ^ 4 * L ^ 4 * A ^ 4 * B₀ ^ 4 * U ^ 2 / p ^ 2) := by ring
        _ ≤ (D * S) ^ 4 * (32 * K₁ ^ 4 * L ^ 4 * A ^ 4 * A ^ 4 * U ^ 2 / p ^ 2) := by gcongr
        _ = (D * S) ^ 4 * (32 * K₁ ^ 4 * L ^ 4 * A ^ 8 * U ^ 2 / p ^ 2) := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity)
      (((pow_le_pow_left₀ (by positivity) hprod_cube 4).trans_eq (by ring)).trans
        (((by gcongr : (A ^ 3 * U) ^ 4 * ((t * τ) ^ 4) ^ 3 ≤ (A ^ 3 * U) ^ 4 *
          (32 * K₁ ^ 4 * L ^ 4 * A ^ 8 * U ^ 2 / p ^ 2) ^ 3).trans_eq (by ring)).trans
          (((by gcongr <;> [norm_num; exact hcap'.trans (pow_le_pow_right₀ hM (by norm_num))] :
            32 ^ 3 * (K₁ ^ 3 * L ^ 3 * A ^ 7 * U ^ 2) ^ 4 * (A ^ 8 * U ^ 2 / p ^ 6) ≤
              64 ^ 4 * (K₁ ^ 3 * (2 * L ^ 4) * A ^ 7 * U ^ 2) ^ 4 * M ^ 12).trans_eq (by ring)))))
  · have htτ : t * τ ≤ 4 * K₁ * L * A ^ 4 * U / p ^ 2 :=
      le_of_mul_le_mul_left (a := D * S) (calc
        D * S * (t * τ) ≤ (3 * c) * (k * (S * U)) := by linarith
        _ ≤ 2 * K₁ * L * A * D * (1 / m) * (S * U) :=
            ((by gcongr : (3 * c) * (k * (S * U)) ≤
              (K₁ * L * A) * (2 * D / m * (S * U))).trans_eq (by ring))
        _ ≤ 2 * K₁ * L * A * D * (2 * (S * B₀) / p ^ 2) * (S * U) := by gcongr
        _ = D * S * (4 * K₁ * L * A * B₀ * S * U / p ^ 2) := by ring
        _ ≤ D * S * (4 * K₁ * L * A * A * A ^ 2 * U / p ^ 2) := by gcongr
        _ = D * S * (4 * K₁ * L * A ^ 4 * U / p ^ 2) := by ring) (mul_pos hDpos hSpos)
    calc
      S * τ ^ 4 * D * t ^ 4 ≤ A ^ 3 * U * (4 * K₁ * L * A ^ 4 * U / p ^ 2) ^ 3 :=
          hprod_cube.trans (by gcongr)
      _ = 64 * K₁ ^ 3 * L ^ 3 * A ^ 7 * U ^ 2 * (A ^ 8 * U ^ 2 / p ^ 6) := by ring
      _ ≤ 64 * K₁ ^ 3 * (2 * L ^ 4) * A ^ 7 * U ^ 2 * M ^ 3 := by gcongr
      _ = 128 * K₁ ^ 3 * M ^ 3 * L ^ 4 * A ^ 7 * U ^ 2 := by ring
  · have hbound : D * t * S * τ ≤ (2 * K₁) * L * A * (B₀ * D) := (h3.trans_eq (by ring)).trans
      ((by gcongr : (3 * c) * (k * m * B₀) ≤ (K₁ * L * A) * ((2 * D) * B₀)).trans_eq (by ring))
    have hL3 : (1 : ℝ) ≤ 8 * L ^ 3 := by linarith [pow_le_pow_left₀ (by norm_num) hL 3]
    calc
      S * τ ^ 4 * D * t ^ 4 ≤ 2 * (K₁ * 1) * (1 * L) * 1 * (A ^ 7 * U ^ 2) :=
        (mixedEnergy_case3 hDpos hSpos.le hτpos htpos hB_le hτA htA htU hDt (by positivity)
          hLpos.le hbound).trans_eq (by ring)
      _ ≤ 16 * (K₁ * K₁ ^ 2) * ((8 * L ^ 3) * L) * M ^ 3 * (A ^ 7 * U ^ 2) := by
          gcongr <;> [norm_num; exact one_le_pow₀ hK₁; exact one_le_pow₀ hM]
      _ = 128 * K₁ ^ 3 * M ^ 3 * L ^ 4 * A ^ 7 * U ^ 2 := by ring

private lemma charP_energy_core_bound {F : Type*} [DecidableEq F] {p : ℕ}
    {A U B₀ S D : Finset F} {τ t C₀ K_inc : ℝ} (hC₀ : 0 ≤ C₀) (hK_pos : 0 < K_inc)
    (hUne : U.Nonempty) (hB₀ne : B₀.Nonempty) (hSne : S.Nonempty) (hDne : D.Nonempty)
    (hB₀A : B₀ ⊆ A) (h1τ : 1 ≤ τ) (h1t : 1 ≤ t) (hτB₀ : τ ≤ (#B₀ : ℝ)) (htA : t ≤ (#A : ℝ))
    (htU : t ≤ (#U : ℝ)) (hSτ : (#S : ℝ) * τ ≤ (#B₀ : ℝ) ^ 2)
    (hDt : (#D : ℝ) * t ≤ (#A : ℝ) * (#U : ℝ)) (hU2 : (#U : ℝ) < (#A : ℝ) ^ 2)
    (hcap : p ≠ 0 → (#A : ℝ) ^ 10 * (#U : ℝ) ≤ C₀ ^ 3 * (p : ℝ) ^ 6)
    (count : Finset F → ℝ) (hcount0 : count ∅ = 0)
    (hcount_sub : ∀ D₁ D₂ : Finset F, D₂ ⊆ D₁ → count D₁ ≤ count D₂ + count (D₁ \ D₂))
    (hInc_count : ∀ D' : Finset F,
      (p ≠ 0 → (#D' : ℝ) * (#B₀ : ℝ) * (#S : ℝ) ≤ max C₀ 1 * (p : ℝ) ^ 2) → count D' ≤ K_inc *
        (((#S : ℝ) * (#B₀ : ℝ) * (#D' : ℝ)) ^ (3 / 4 : ℝ) * (#U : ℝ) ^ (1 / 2 : ℝ) +
          (#S : ℝ) * (#U : ℝ) + (#B₀ : ℝ) * (#D' : ℝ)))
    (hcore_dc : (#D : ℝ) * t * (#S : ℝ) * τ ≤ 12 * logFactor #A * (#A : ℝ) * count D) :
    (#S : ℝ) * τ ^ 4 * (#D : ℝ) * t ^ 4 ≤
      max (8 * (max (36 * K_inc) 1) ^ 4) (128 * (max (36 * K_inc) 1) ^ 3 * (max C₀ 1) ^ 3) *
        (logFactor #A) ^ 4 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 2 := by
  set M := max C₀ 1; set K₁ := max (36 * K_inc) 1; set L := logFactor #A
  have hK₁ : 1 ≤ K₁ := le_max_right _ _; have hM : 1 ≤ M := le_max_right _ _
  have hB_le : (#B₀ : ℝ) ≤ #A := Nat.cast_le.mpr (card_le_card hB₀A)
  have hL : 1 / 2 ≤ L := half_le_logFactor #A
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.mpr (hB₀ne.mono hB₀A).card_pos
  have hUpos : (0 : ℝ) < #U := Nat.cast_pos.mpr hUne.card_pos
  have hB₀pos : (0 : ℝ) < #B₀ := Nat.cast_pos.mpr hB₀ne.card_pos
  have hSpos : (0 : ℝ) < #S := Nat.cast_pos.mpr hSne.card_pos
  have hDpos : (0 : ℝ) < #D := Nat.cast_pos.mpr hDne.card_pos
  have hSτA := hSτ.trans (pow_le_pow_left₀ hB₀pos.le hB_le 2)
  by_cases hsmall : p = 0 ∨ (#D : ℝ) * (#B₀ : ℝ) * (#S : ℝ) ≤ M * (p : ℝ) ^ 2
  · exact (zmod_energy_core_bound hB₀A hSne hDne hUne h1τ hτB₀ h1t htA htU hSτ hDt
      (hInc_count D fun hp0 ↦ hsmall.resolve_left hp0) hcore_dc).trans
      (by gcongr; exact le_max_left _ _)
  · push Not at hsmall; rcases hsmall with ⟨hp0, hbig⟩
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
    have hS_le : (#S : ℝ) ≤ (#A : ℝ) ^ 2 := (le_mul_of_one_le_right hSpos.le h1τ).trans hSτA
    have hC₀M : C₀ ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hC₀ (le_max_left C₀ 1) 3
    have hA10 : (#A : ℝ) ^ 10 ≤ M ^ 3 * (p : ℝ) ^ 6 :=
      (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr hUne.card_pos)).trans
        ((hcap hp0).trans (mul_le_mul_of_nonneg_right hC₀M (by positivity)))
    have hMp1 : 1 ≤ M * (p : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hM
      (one_le_pow₀ (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hp0)))
    have hA3 : (#A : ℝ) ^ 3 ≤ M * (p : ℝ) ^ 2 := le_of_pow_le_pow_left₀ (by norm_num)
      (by positivity) ((show ((#A : ℝ) ^ 3) ^ 10 = ((#A : ℝ) ^ 10) ^ 3 by ring).trans_le
        ((pow_le_pow_left₀ (by positivity) hA10 3).trans
          ((le_mul_of_one_le_right (by positivity) hMp1).trans_eq (by ring))))
    have hSB₀_pos : 0 < (#S : ℝ) * (#B₀ : ℝ) := mul_pos hSpos hB₀pos
    have hSB₀_le : (#S : ℝ) * (#B₀ : ℝ) ≤ M * (p : ℝ) ^ 2 :=
      ((mul_le_mul hS_le hB_le hB₀pos.le (by positivity)).trans_eq (by ring)).trans hA3
    set R : ℝ := M * (p : ℝ) ^ 2 / ((#S : ℝ) * (#B₀ : ℝ)); set m : ℕ := Nat.floor R
    have hm1 : 1 ≤ m := Nat.floor_pos.mpr ((one_le_div hSB₀_pos).mpr hSB₀_le)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hmR : (m : ℝ) ≤ R := Nat.floor_le (by positivity)
    have hRm2 : R < 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1; linarith [Nat.lt_floor_add_one R]
    have hm_lt : m < #D := (Nat.cast_lt (α := ℝ)).mp (hmR.trans_lt ((div_lt_iff₀ hSB₀_pos).mpr
      (by rw [mul_assoc, mul_comm (#B₀ : ℝ)] at hbig; exact hbig)))
    have hpart := subadditive_partition_const count hcount0 hcount_sub hm1
      (by positivity : 0 ≤ K_inc * (((#S : ℝ) * (#B₀ : ℝ) * (m : ℝ)) ^ (3 / 4 : ℝ) *
        (#U : ℝ) ^ (1 / 2 : ℝ) + (#S : ℝ) * (#U : ℝ) + (#B₀ : ℝ) * (m : ℝ)))
      (fun D' _ hD'm ↦ (hInc_count D' fun _ ↦ ((mul_le_mul_of_nonneg_left
        ((Nat.cast_le.mpr hD'm).trans hmR) hSB₀_pos.le).trans_eq
          (by dsimp only [R]; field_simp [hSB₀_pos.ne'])).trans_eq' (by ring)).trans
        (mul_le_mul_of_nonneg_left (by have hD'R : (#D' : ℝ) ≤ m := Nat.cast_le.mpr hD'm; gcongr)
          hK_pos.le)) #D D Subset.rfl le_rfl
    have hkm : (((#D + m - 1) / m : ℕ) : ℝ) * (m : ℝ) ≤ 2 * (#D : ℝ) := by
      exact_mod_cast (Nat.div_mul_le_self (#D + m - 1) m).trans (by omega : #D + m - 1 ≤ 2 * #D)
    have hm_inv : 1 / (m : ℝ) ≤ 2 * ((#S : ℝ) * (#B₀ : ℝ)) / (p : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hm_pos (by positivity), one_mul]
      exact (le_mul_of_one_le_left (by positivity) hM).trans
        (((div_lt_iff₀ hSB₀_pos).mp hRm2).le.trans_eq (by ring))
    have hcapM : (#A : ℝ) ^ 8 * (#U : ℝ) ^ 2 ≤ M ^ 3 * (p : ℝ) ^ 6 := le_of_mul_le_mul_left
      ((show (#A : ℝ) ^ 2 * ((#A : ℝ) ^ 8 * (#U : ℝ) ^ 2) = (#A : ℝ) ^ 10 * (#U : ℝ) * (#U : ℝ) by
        ring).trans_le ((mul_le_mul (hcap hp0) hU2.le hUpos.le (by positivity)).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀M (by positivity))
          (by positivity)).trans_eq (by ring)))) (sq_pos_of_pos hApos)
    have hc : 3 * (12 * L * (#A : ℝ) * K_inc) ≤ K₁ * L * (#A : ℝ) := by
      nlinarith [le_max_left (36 * K_inc) 1, mul_nonneg hLpos.le hApos.le]
    exact (charP_partition_algebra hUpos hSpos hDpos hp_pos hm_pos (Nat.cast_nonneg _)
      (zero_lt_one.trans_le h1τ) (zero_lt_one.trans_le h1t) hK₁ hM hL (by positivity) hB₀pos.le
      hB_le hS_le (hτB₀.trans hB_le) htA htU hSτA hDt hcapM hkm hm_inv hc
      ((hcore_dc.trans (mul_le_mul_of_nonneg_left hpart
        (mul_nonneg (mul_nonneg (by norm_num) hLpos.le) hApos.le))).trans_eq (by ring))).trans
      (by gcongr; exact le_max_right _ _)

private lemma insert_zero_density_bounds {F : Type*} [Field F] [DecidableEq F]
    (A B₀ C : Finset F) (hAne : (A.erase 0).Nonempty) (hCB₀ : C ⊆ B₀) (hB₀A₀ : B₀ ⊆ A.erase 0)
    (hB₀half : (#(A.erase 0) : ℝ) / 2 ≤ (#B₀ : ℝ))
    (hClo₀ : (#B₀ : ℝ) / (13824 * (logFactor #(A.erase 0)) ^ 3) ≤ (#C : ℝ)) :
    let B := if (0 : F) ∈ A then insert 0 B₀ else B₀
    C ⊆ B ∧ B ⊆ A ∧ B₀ ⊆ A ∧ (0 : F) ∉ B₀ ∧ (0 : F) ∉ C ∧ B₀.Nonempty ∧ C.Nonempty ∧
      (#A : ℝ) / 2 ≤ (#B : ℝ) ∧ (#B : ℝ) / (27648 * (logFactor #A) ^ 3) ≤ (#C : ℝ) := by
  intro B
  have hB₀0 : (0 : F) ∉ B₀ := fun h ↦ notMem_erase 0 A (hB₀A₀ h)
  have hB₀A : B₀ ⊆ A := hB₀A₀.trans (erase_subset 0 A)
  have hB₀pos : 0 < #B₀ := Nat.cast_pos.mp
    (lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hAne.card_pos) two_pos) hB₀half)
  have hB₀B : B₀ ⊆ B := by dsimp [B]; split_ifs <;> [exact subset_insert 0 B₀; exact Subset.rfl]
  have hBA : B ⊆ A := by
    dsimp [B]; split_ifs with h0 <;> [exact insert_subset h0 hB₀A; exact hB₀A]
  have hBhalf_and_le : (#A : ℝ) / 2 ≤ (#B : ℝ) ∧ (#B : ℝ) ≤ 2 * (#B₀ : ℝ) := by
    dsimp [B]; split_ifs with h0
    · rw [card_insert_of_notMem hB₀0]
      have h1 : (#(A.erase 0) : ℝ) = (#A : ℝ) - 1 := by
        rw [card_erase_of_mem h0, Nat.cast_sub (card_pos.mpr ⟨0, h0⟩), Nat.cast_one]
      have hB1 : (1 : ℝ) ≤ (#B₀ : ℝ) := Nat.one_le_cast.mpr hB₀pos
      push_cast; exact ⟨by linarith, by linarith⟩
    · rw [erase_eq_of_notMem h0] at hB₀half
      exact ⟨hB₀half, by linarith [Nat.cast_nonneg (α := ℝ) #B₀]⟩
  have hL'pos := logFactor_pos #(A.erase 0)
  have hClo : (#B : ℝ) / (27648 * (logFactor #A) ^ 3) ≤ (#C : ℝ) := calc
    (#B : ℝ) / (27648 * (logFactor #A) ^ 3)
        ≤ (2 * (#B₀ : ℝ)) / (2 * (13824 * (logFactor #(A.erase 0)) ^ 3)) := div_le_div₀
          (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hBhalf_and_le.2 (mul_pos (by norm_num)
            (mul_pos (by norm_num) (pow_pos hL'pos 3)))
          (by linarith [pow_le_pow_left₀ hL'pos.le (logFactor_mono (card_erase_le (a := 0))) 3])
    _ = (#B₀ : ℝ) / (13824 * (logFactor #(A.erase 0)) ^ 3) := by ring
    _ ≤ (#C : ℝ) := hClo₀
  have hB₀ne : B₀.Nonempty := card_pos.mp hB₀pos
  exact ⟨hCB₀.trans hB₀B, hBA, hB₀A, hB₀0, fun h ↦ hB₀0 (hCB₀ h), hB₀ne, card_pos.mp
    (Nat.cast_pos.mp (lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr (hB₀ne.mono hB₀B).card_pos)
      (mul_pos (by norm_num) (pow_pos (logFactor_pos #A) 3))) hClo)), hBhalf_and_le.1, hClo⟩

private lemma mixed_energy_finish {A U E_B E_CU Rtriv cB cR : ℝ} (S τ Kcore : ℝ) {n : ℕ}
    (hA0 : 0 ≤ A) (hU0 : 0 ≤ U) (hECU0 : 0 ≤ E_CU) (hcB : 0 ≤ cB) (h1cR : 1 ≤ cR)
    (hS0 : 0 ≤ S) (hKcore : 0 ≤ Kcore) (hE_B : E_B ≤ cB * (96 * logFactor n * S * τ ^ 4) + Rtriv)
    (hE_B_triv : E_B ≤ A ^ 5) (hE_CU_min : E_CU ≤ A * U * (min A U) ^ 3)
    (hR_le : Rtriv ≤ cR * A ^ 4)
    (hdyadic : U < A ^ 2 → ∃ D t : ℝ, 0 ≤ D ∧ 0 ≤ t ∧ E_CU ≤ 96 * logFactor n * D * t ^ 4 ∧
      S * τ ^ 4 * D * t ^ 4 ≤ Kcore * (logFactor n) ^ 4 * A ^ 7 * U ^ 2) :
    E_B * E_CU ≤ (cB * 9216 * Kcore + 64 * cR) * (logFactor n) ^ 6 * A ^ 7 * U ^ 2 := by
  have hL := half_le_logFactor n; have hL0 : 0 ≤ logFactor n := by linarith
  have hL6 : (1 : ℝ) ≤ 64 * (logFactor n) ^ 6 := by
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hL 6]
  have hE_AU : E_CU ≤ A ^ 4 * U := hE_CU_min.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_min hA0 hU0) (min_le_left _ _) 3) (mul_nonneg hA0 hU0)).trans_eq
      (by ring))
  by_cases hU2 : A ^ 2 ≤ U
  · have htriv : E_B * E_CU ≤ A ^ 7 * U ^ 2 :=
      (mul_le_mul hE_B_triv hE_AU hECU0 (by positivity)).trans ((show A ^ 5 * (A ^ 4 * U) =
        A ^ 7 * A ^ 2 * U by ring).trans_le ((by gcongr : _ ≤ A ^ 7 * U * U).trans_eq (by ring)))
    have hc64 : (64 : ℝ) ≤ cB * 9216 * Kcore + 64 * cR := by nlinarith
    exact (htriv.trans_eq (one_mul _).symm).trans ((by gcongr :
      1 * (A ^ 7 * U ^ 2) ≤ 64 * (logFactor n) ^ 6 * (A ^ 7 * U ^ 2)).trans (by
        rw [mul_assoc _ (A ^ 7)]; gcongr))
  · push Not at hU2; obtain ⟨D, t, _, _, hE_CU, halg⟩ := hdyadic hU2
    have hprod1 : cB * (96 * logFactor n * S * τ ^ 4) * E_CU ≤
        cB * 9216 * Kcore * (logFactor n) ^ 6 * A ^ 7 * U ^ 2 := calc
      cB * (96 * logFactor n * S * τ ^ 4) * E_CU
          ≤ cB * (96 * logFactor n * S * τ ^ 4) * (96 * logFactor n * D * t ^ 4) := by gcongr
      _ = cB * 9216 * (logFactor n) ^ 2 * (S * τ ^ 4 * D * t ^ 4) := by ring
      _ ≤ cB * 9216 * (logFactor n) ^ 2 * (Kcore * (logFactor n) ^ 4 * A ^ 7 * U ^ 2) := by gcongr
      _ = cB * 9216 * Kcore * (logFactor n) ^ 6 * A ^ 7 * U ^ 2 := by ring
    have hE_U4 : E_CU ≤ A * U ^ 4 := hE_CU_min.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_min hA0 hU0) (min_le_right _ _) 3) (mul_nonneg hA0 hU0)).trans_eq
        (by ring))
    have hA4E : A ^ 4 * E_CU ≤ A ^ 7 * U ^ 2 := by
      rcases le_total U A with hUA | hAU
      · exact ((mul_le_mul_of_nonneg_left hE_U4 (by positivity)).trans_eq (by ring)).trans
          ((by gcongr : A ^ 5 * U ^ 2 * U ^ 2 ≤ A ^ 5 * A ^ 2 * U ^ 2).trans_eq (by ring))
      · exact ((mul_le_mul_of_nonneg_left hE_AU (by positivity)).trans_eq (by ring)).trans
          ((by gcongr : A ^ 7 * A * U ≤ A ^ 7 * U * U).trans_eq (by ring))
    have hprod2 : Rtriv * E_CU ≤ 64 * cR * (logFactor n) ^ 6 * A ^ 7 * U ^ 2 := calc
      Rtriv * E_CU ≤ cR * (A ^ 4 * E_CU) := by rw [← mul_assoc]; gcongr
      _ ≤ cR * (64 * (logFactor n) ^ 6 * (A ^ 7 * U ^ 2)) := mul_le_mul_of_nonneg_left
          ((hA4E.trans_eq (one_mul _).symm).trans (by gcongr)) (by linarith)
      _ = 64 * cR * (logFactor n) ^ 6 * A ^ 7 * U ^ 2 := by ring
    exact (mul_le_mul_of_nonneg_right hE_B hECU0).trans ((add_mul _ _ _).trans_le (by linarith))

private lemma bilinearMulEqAdd_rhs_mono {D B₀ S U U' K bilinear : ℝ}
    (hK : 0 ≤ K) (hD0 : 0 ≤ D) (hB0 : 0 ≤ B₀) (hS0 : 0 ≤ S) (hU'0 : 0 ≤ U') (hU'U : U' ≤ U)
    (h : bilinear ≤ K * ((D * B₀ * S) ^ (3 / 4 : ℝ) * U' ^ (1 / 2 : ℝ) + S * U' + B₀ * D)) :
    bilinear ≤ K * ((S * B₀ * D) ^ (3 / 4 : ℝ) * U ^ (1 / 2 : ℝ) + S * U + B₀ * D) :=
  h.trans (mul_le_mul_of_nonneg_left (by rw [show D * B₀ * S = S * B₀ * D by ring]; gcongr) hK)

private lemma card_prod4_le {α : Type*} {A B C D A' B' C' D' : Finset α}
    (hA : A ⊆ A') (hB : B ⊆ B') (hC : C ⊆ C') (hD : D ⊆ D') {R : ℝ}
    (hR : (#A' : ℝ) * (#B' : ℝ) * (#C' : ℝ) * (#D' : ℝ) ^ 2 ≤ R) :
    (#A : ℝ) * (#B : ℝ) * (#C : ℝ) * (#D : ℝ) ^ 2 ≤ R :=
  le_trans (by have := Nat.cast_le (α := ℝ).mpr (card_le_card hA)
               have := Nat.cast_le (α := ℝ).mpr (card_le_card hB)
               have := Nat.cast_le (α := ℝ).mpr (card_le_card hC)
               have := Nat.cast_le (α := ℝ).mpr (card_le_card hD); gcongr) hR

end Helpers

/-! ### 2. Lemma 8 (``): Multiplicative–Additive Mixed Energy -/

section Lemma8

private lemma lemma8_from_core {F : Type*} [Field F] [DecidableEq F] {K_core : ℝ}
    (hK : 0 ≤ K_core) (P : Finset F → Finset F → Prop)
    (hcore : ∀ (A U B₀ S D_t : Finset F) (τ t : ℝ), B₀ ⊆ A → B₀.Nonempty → S.Nonempty →
      D_t.Nonempty → U.Nonempty → 1 ≤ τ → τ ≤ #B₀ → 1 ≤ t → t ≤ #A → t ≤ #U →
      (#S : ℝ) * τ ≤ (#B₀ : ℝ) ^ 2 → (#D_t : ℝ) * t ≤ (#A : ℝ) * (#U : ℝ) →
      (#U : ℝ) < (#A : ℝ) ^ 2 → S ⊆ fieldDivSet A A → D_t ⊆ A - U → (#D_t : ℝ) * t * (#S : ℝ) *
        τ ≤ 12 * logFactor #A * (#A : ℝ) * (bilinearAddMulCount S B₀ D_t (-U) : ℝ) →
      P A U → (#S : ℝ) * τ ^ 4 * (#D_t : ℝ) * t ^ 4 ≤
        K_core * (logFactor #A) ^ 4 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 2) (A : Finset F) :
    ∃ C B : Finset F, C ⊆ B ∧ B ⊆ A ∧ (#A : ℝ) / 2 ≤ (#B : ℝ) ∧
      (#B : ℝ) / (27648 * (logFactor #A) ^ 3) ≤ (#C : ℝ) ∧ ∀ U : Finset F, P A U →
        fieldMulMomentEnergy B B 4 * addMomentEnergy C U 4 ≤
          (9216 * K_core + 64) * (logFactor #A) ^ 6 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 2 := by
  by_cases hAne : (A.erase 0).Nonempty
  · let A' := toUnitsFinset A
    have hA'ne : A'.Nonempty := card_pos.mp (card_toUnitsFinset A ▸ hAne.card_pos)
    obtain ⟨C', B', S', τ, hC'B', hB'A', hS'B', h1τ, hτB', hS'τ, hB'half, hC'lo,
        _, hE4B', hreg⟩ := exists_subsets_mulMomentEnergy_regular A' (k := 4) (by norm_num)
    let C := ofUnitsFinset C'; let B₀ := ofUnitsFinset B'; let S := ofUnitsFinset S'
    let B := if (0 : F) ∈ A then insert 0 B₀ else B₀
    have hA'leA : #A' ≤ #A := card_toUnitsFinset A ▸ card_erase_le
    rw [show 144 * ((4 : ℝ) + 2) * (2 : ℝ) ^ (4 : ℝ) * (logFactor #A') ^ 3 =
      13824 * (logFactor #A') ^ 3 by norm_num, card_toUnitsFinset] at hC'lo
    rw [card_toUnitsFinset] at hB'half
    obtain ⟨hCB, hBA, hB₀A, hB₀0, _, hB₀ne, hCne, hBhalf, hClo⟩ :=
      insert_zero_density_bounds A B₀ C hAne (ofUnitsFinset_subset hC'B')
        ((ofUnitsFinset_subset hB'A').trans_eq (ofUnitsFinset_toUnitsFinset A))
        (by rwa [card_ofUnitsFinset]) (by rwa [card_ofUnitsFinset, card_ofUnitsFinset])
    have hEB₀_eq : fieldMulMomentEnergy B₀ B₀ 4 = mulMomentEnergy B' B' 4 :=
      (fieldMulMomentEnergy_eq_mulMomentEnergy_toUnitsFinset hB₀0 B₀ 4).trans
        (by dsimp [B₀]; rw [toUnitsFinset_ofUnitsFinset])
    have hE_B₀ : fieldMulMomentEnergy B₀ B₀ 4 ≤ 96 * logFactor #A * (#S : ℝ) * τ ^ 4 :=
      hEB₀_eq ▸ energy_dyadic_scale hA'leA (by dsimp [S]; rw [card_ofUnitsFinset])
        (Nat.cast_nonneg _) hE4B'
    have hSne : S.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ by
      have hB'ne : B'.Nonempty := card_pos.mp (card_ofUnitsFinset B' ▸ hB₀ne.card_pos)
      have := hEB₀_eq ▸ mulMomentEnergy_pos hB'ne hB'ne 4; simp [h] at hE_B₀; linarith
    have hEB : fieldMulMomentEnergy B B 4 ≤
        1 * (96 * logFactor #A * (#S : ℝ) * τ ^ 4) + (#B₀ : ℝ) ^ 4 := by
      rw [one_mul]; dsimp [B]; split_ifs
      · exact (fieldMulMomentEnergy_insert_zero_le B₀ hB₀0).trans (add_le_add hE_B₀ le_rfl)
      · exact hE_B₀.trans (le_add_of_nonneg_right (by positivity))
    refine ⟨C, B, hCB, hBA, hBhalf, hClo, fun U hPU ↦ ?_⟩
    by_cases hU : U = ∅; · subst hU; simp
    have hUne := nonempty_iff_ne_empty.mpr hU; have hCA := hCB.trans hBA
    have hCA_R : (#C : ℝ) ≤ #A := Nat.cast_le.mpr (card_le_card hCA)
    have hE_min : addMomentEnergy C U 4 ≤ (#A : ℝ) * (#U : ℝ) * (min (#A : ℝ) (#U : ℝ)) ^ 3 := by
      have h1 := addMomentEnergy_le_card_mul_min_rpow C U (by norm_num : (1 : ℝ) ≤ 4)
      rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      exact h1.trans (card_mul_min_cube_mono (Nat.cast_nonneg _) (Nat.cast_nonneg _) hCA_R le_rfl)
    refine (mixed_energy_finish (#S : ℝ) τ K_core (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (addMomentEnergy_nonneg _ _ _) zero_le_one le_rfl (Nat.cast_nonneg _) hK hEB
      ((fieldMulMomentEnergy_le_card_pow_five B).trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (card_le_card hBA)) 5)) hE_min
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card hB₀A)) 4).trans_eq
        (one_mul _).symm) fun hU2 ↦ ?_).trans_eq (by ring)
    obtain ⟨t, hDne, h1t, ht_min, hDreg, _, hE4_hi⟩ :=
      exists_dyadicShell_addMomentEnergy hCne hUne (by norm_num : (0 : ℝ) ≤ 4)
    set D_t := dyadicShell (C - U) (fun x ↦ (C.addConvolution (-U) x : ℝ)) t
    have hDsubCU : D_t ⊆ C - U := dyadicShell_subset
    have hDt_le : (#D_t : ℝ) * t ≤ (#A : ℝ) * (#U : ℝ) :=
      ((by simpa [sum_const, nsmul_eq_mul] using sum_le_sum fun x hx ↦ (hDreg x hx).1 :
        (#D_t : ℝ) * t ≤ ∑ x ∈ D_t, (C.addConvolution (-U) x : ℝ)).trans
        ((sum_le_sum_of_subset_of_nonneg hDsubCU fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq
          (by simpa [addMomentEnergy_def] using addMomentEnergy_one C U))).trans
        (mul_le_mul_of_nonneg_right hCA_R (Nat.cast_nonneg _))
    have hlog := twelve_log_mono hA'ne.card_pos hA'leA
    have hdc := double_count_prod_card_le (D := D_t) (C := C) (U' := U) (S := S) (B₀ := B₀)
      (fun cu ↦ cu.1 - cu.2) (fun sb ↦ sb.1 * sb.2) (t := t) (num := (#S : ℝ) * τ)
      (fun p ↦ ((p.1, p.2.1), (p.2.2.1, p.2.2.2))) (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h ↦ by
        cases h; rfl) (fun d hd ↦ by rw [card_sub_eq]; exact (hDreg d hd).1)
      (fun c hc ↦ by
        obtain ⟨c', hc', rfl⟩ := mem_ofUnitsFinset.mp hc
        have hconv := (hreg c' hc').1; rw [convolution_units_eq_card_filter_mul] at hconv
        dsimp [S]; rwa [card_ofUnitsFinset])
      (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hlog.1 hlog.2
      (T := ((S ×ˢ B₀) ×ˢ (D_t ×ˢ U)).filter fun x ↦ x.2.1 = x.1.1 * x.1.2 - x.2.2)
      fun d hd _ _ u hu heq1 s hs b hb heq2 ↦ mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
        ⟨hs, hb⟩, mem_product.mpr ⟨hd, hu⟩⟩, by dsimp at heq1 heq2 ⊢; rw [heq2, heq1]⟩
    rw [card_filter_eq_mul_sub_eq_bilinearAddMulCount_neg] at hdc
    exact ⟨#D_t, t, Nat.cast_nonneg _, by linarith, energy_dyadic_scale ((min_le_left _ _).trans
        (card_le_card hCA)) le_rfl (Nat.cast_nonneg _) hE4_hi,
      hcore A U B₀ S D_t τ t hB₀A hB₀ne hSne hDne hUne h1τ (by simpa [B₀] using hτB' hA'ne)
        h1t (ht_min.trans ((min_le_left _ _).trans hCA_R)) (ht_min.trans (min_le_right _ _))
        (by simpa [S, B₀] using hS'τ) hDt_le hU2 ((ofUnitsFinset_div B' B' ▸
          ofUnitsFinset_subset hS'B').trans (fieldDivSet_mono hB₀A hB₀A))
        (hDsubCU.trans (sub_subset_sub_right hCA)) (by rw [mul_assoc]; exact hdc) hPU⟩
  · rw [not_nonempty_iff_eq_empty] at hAne
    have hL3 : (1 : ℝ) ≤ 27648 * (logFactor #A) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (half_le_logFactor #A) 3; linarith
    refine ⟨A, A, Subset.rfl, Subset.rfl, by linarith, div_le_self (Nat.cast_nonneg _) hL3,
      fun U _ ↦ by
        rw [fieldMulMomentEnergy_def, fieldDivSet_def, hAne, div_empty, sum_empty, zero_mul]
        positivity⟩

/-- **Lemma 8 (``, `ZMod p` exact `p ^ 4`-cap version)**: for `C₀ ≥ 0`,
there exist `c₁, K > 0` such that for prime `p` and `A : Finset (ZMod p)`, there exist
`C ⊆ B ⊆ A` with `|A| / 2 ≤ |B|` and `|B| / (c₁ * (logFactor |A|) ^ 3) ≤ |C|` satisfying
`\E_4^\times(B) * \E_4(C, U) ≤ K * (logFactor |A|) ^ 6 * |A| ^ 7 * |U| ^ 2` whenever
`|A / A| * |A| * |A - U| * |U| ^ 2 ≤ C₀ * p ^ 4`. -/
theorem exists_subsets_mul_add_momentEnergy_zmod {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ c₁ K : ℝ, 0 < c₁ ∧ 0 < K ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), ∃ C B : Finset (ZMod p),
        C ⊆ B ∧ B ⊆ A ∧ (#A : ℝ) / 2 ≤ (#B : ℝ) ∧
        (#B : ℝ) / (c₁ * (logFactor #A) ^ 3) ≤ (#C : ℝ) ∧
        ∀ U : Finset (ZMod p),
          (#(fieldDivSet A A) : ℝ) * (#A : ℝ) * (#(A - U) : ℝ) * (#U : ℝ) ^ 2 ≤
            C₀ * (p : ℝ) ^ 4 →
          fieldMulMomentEnergy B B 4 * addMomentEnergy C U 4 ≤
            K * (logFactor #A) ^ 6 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 2 := by
  obtain ⟨K_inc, _, hInc⟩ := exists_const_bilinearAddMulCount_le_zmod hC₀
  let K_core := 8 * (max (36 * K_inc) 1) ^ 4
  refine ⟨27648, 9216 * K_core + 64, by norm_num, by positivity, fun p _ A ↦
    lemma8_from_core (by positivity : 0 ≤ K_core)
      (fun A U ↦ (#(fieldDivSet A A) : ℝ) * (#A : ℝ) * (#(A - U) : ℝ) * (#U : ℝ) ^ 2 ≤
        C₀ * (p : ℝ) ^ 4)
      (fun A U B₀ S D_t τ t hB₀A _ hSne hDne hUne h1τ hτB₀ h1t htA htU hSτ hDt_le _ hSA
        hDsubAU hcore_dc hcap ↦ by
        have hinc := hInc p S B₀ D_t (-U)
          (by rw [card_neg]; exact card_prod4_le hSA hB₀A hDsubAU Subset.rfl hcap)
        rw [card_neg] at hinc
        exact zmod_energy_core_bound hB₀A hSne hDne hUne h1τ hτB₀ h1t htA htU hSτ hDt_le
          hinc hcore_dc) A⟩

/-- **Lemma 8 (``, arbitrary `[Field F] [CharP F p]` version)**:
under `p ≠ 0 → |A| ^ 10 * |U| ≤ C₀ ^ 3 * p ^ 6`, yields `C ⊆ B ⊆ A` with
`\E_4^\times(B) * \E_4(C, U) ≤ K * (logFactor |A|) ^ 6 * |A| ^ 7 * |U| ^ 2`. -/
theorem exists_subsets_mul_add_momentEnergy_charP.{u} {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ c₁ K : ℝ, 0 < c₁ ∧ 0 < K ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p] (A : Finset F),
        ∃ C B : Finset F, C ⊆ B ∧ B ⊆ A ∧ (#A : ℝ) / 2 ≤ (#B : ℝ) ∧
          (#B : ℝ) / (c₁ * (logFactor #A) ^ 3) ≤ (#C : ℝ) ∧
          ∀ U : Finset F, (p ≠ 0 → (#A : ℝ) ^ 10 * (#U : ℝ) ≤ C₀ ^ 3 * (p : ℝ) ^ 6) →
            fieldMulMomentEnergy B B 4 * addMomentEnergy C U 4 ≤
              K * (logFactor #A) ^ 6 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 2 := by
  let M := max C₀ 1
  obtain ⟨K_inc, hK_pos, hInc⟩ :=
    exists_const_bilinearAddMulCount_le_charP.{u} (C₀ := M) (by positivity)
  let K_core := max (8 * (max (36 * K_inc) 1) ^ 4) (128 * (max (36 * K_inc) 1) ^ 3 * M ^ 3)
  refine ⟨27648, 9216 * K_core + 64, by norm_num, by positivity, fun F _ _ p _ A ↦
    lemma8_from_core (by positivity : 0 ≤ K_core)
      (fun A U ↦ p ≠ 0 → (#A : ℝ) ^ 10 * (#U : ℝ) ≤ C₀ ^ 3 * (p : ℝ) ^ 6)
      (fun A U B₀ S D_t τ t hB₀A hB₀ne hSne hDne hUne h1τ hτB₀ h1t htA htU hSτ hDt_le hU2 _ _
        hcore_dc hcap ↦ charP_energy_core_bound hC₀ hK_pos hUne hB₀ne hSne hDne hB₀A h1τ h1t
          hτB₀ htA htU hSτ hDt_le hU2 hcap (fun D' ↦ (bilinearAddMulCount S B₀ D' (-U) : ℝ))
          (by simp)
          (fun D₁ D₂ _ ↦ card_le_add_sdiff (fun D' ↦ bilinearAddMulFinset S B₀ D' (-U)) D₁ D₂
            fun x hx ↦ by
              rw [mem_bilinearAddMulFinset] at hx; by_cases hx2 : x.2.1 ∈ D₂
              · exact Or.inl (mem_bilinearAddMulFinset.mpr ⟨hx.1, hx.2.1, hx2, hx.2.2.2⟩)
              · exact Or.inr (mem_bilinearAddMulFinset.mpr
                  ⟨hx.1, hx.2.1, mem_sdiff.mpr ⟨hx.2.2.1, hx2⟩, hx.2.2.2⟩))
          (fun D' hcap' ↦ by
            simpa [card_neg] using hInc F p S B₀ D' (-U) fun hp0 ↦ by have := hcap' hp0; linarith)
          hcore_dc) A⟩

/-- **Lemma 8 (``, characteristic-zero version)** holding unconditionally with
no cardinality restriction. -/
theorem exists_subsets_mul_add_momentEnergy_charZero.{u} :
    ∃ c₁ K : ℝ, 0 < c₁ ∧ 0 < K ∧
      ∀ (F : Type u) [Field F] [CharZero F] [DecidableEq F] (A : Finset F),
        ∃ C B : Finset F, C ⊆ B ∧ B ⊆ A ∧ (#A : ℝ) / 2 ≤ (#B : ℝ) ∧
          (#B : ℝ) / (c₁ * (logFactor #A) ^ 3) ≤ (#C : ℝ) ∧
          ∀ U : Finset F, fieldMulMomentEnergy B B 4 * addMomentEnergy C U 4 ≤
            K * (logFactor #A) ^ 6 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 2 := by
  obtain ⟨c₁, K, hc₁, hK, hmain⟩ := exists_subsets_mul_add_momentEnergy_charP.{u} (C₀ := 0) le_rfl
  exact ⟨c₁, K, hc₁, hK, fun F _ _ _ A ↦
    let ⟨C, B, hCB, hBA, hBhalf, hClo, hbound⟩ := @hmain F _ _ 0 (CharP.ofCharZero F) A
    ⟨C, B, hCB, hBA, hBhalf, hClo, fun U ↦ hbound U fun h ↦ (h rfl).elim⟩⟩

end Lemma8

/-! ### 3. Lemma 9 (``): Additive–Multiplicative Mixed Energy -/

section Lemma9

private lemma lemma9_from_core {F : Type*} [Field F] [DecidableEq F] {K_core : ℝ}
    (hK : 0 ≤ K_core) (P : Finset F → Finset F → Prop)
    (hcore : ∀ (A U B₀ S D : Finset F) (τ t : ℝ), B₀ ⊆ A → B₀.Nonempty → S.Nonempty →
      D.Nonempty → (U.erase 0).Nonempty → 1 ≤ τ → τ ≤ #B₀ → 1 ≤ t → t ≤ #A → t ≤ #U →
      (#S : ℝ) * τ ≤ (#B₀ : ℝ) ^ 2 → (#D : ℝ) * t ≤ (#A : ℝ) * (#U : ℝ) →
      (#U : ℝ) < (#A : ℝ) ^ 2 → S ⊆ A - A → D ⊆ fieldDivSet A U → (#D : ℝ) * t * (#S : ℝ) * τ ≤
        12 * logFactor #A * (#A : ℝ) * (bilinearMulEqAddCount D B₀ S (U.erase 0) : ℝ) →
      P A U → (#S : ℝ) * τ ^ 4 * (#D : ℝ) * t ^ 4 ≤
        K_core * (logFactor #A) ^ 4 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 2)
    (A : Finset F) (hA0 : A ≠ {0}) :
    ∃ C B : Finset F, C ⊆ B ∧ B ⊆ A ∧ (#A : ℝ) / 2 ≤ (#B : ℝ) ∧
      (#B : ℝ) / (27648 * (logFactor #A) ^ 3) ≤ (#C : ℝ) ∧ ∀ U : Finset F, P A U →
        addMomentEnergy B B 4 * fieldMulMomentEnergy C U 4 ≤
          (746496 * K_core + 1024) * (logFactor #A) ^ 6 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 2 := by
  rcases (ne_singleton_zero_iff A).mp hA0 with rfl | hAne
  · exact ⟨∅, ∅, Subset.rfl, Subset.rfl, by simp, by simp, fun U _ ↦ by
      rw [addMomentEnergy_empty_left, zero_mul]; positivity⟩
  · let A₀ := A.erase 0
    obtain ⟨C, B₀, S, τ, hCB₀, hB₀A₀, hSB₀, h1τ, hτB₀, hSτ, hB₀half, hClo₀, _, hE4B₀, hreg⟩ :=
      exists_subsets_addMomentEnergy_regular A₀ (k := 4) (by norm_num)
    let B := if (0 : F) ∈ A then insert 0 B₀ else B₀
    have hA₀leA : #A₀ ≤ #A := card_erase_le
    rw [show 144 * ((4 : ℝ) + 2) * (2 : ℝ) ^ (4 : ℝ) * (logFactor #A₀) ^ 3 =
      13824 * (logFactor #A₀) ^ 3 by norm_num] at hClo₀
    obtain ⟨hCB, hBA, hB₀A, _, hC0, hB₀ne, hCne, hBhalf, hClo⟩ :=
      insert_zero_density_bounds A B₀ C hAne hCB₀ hB₀A₀ hB₀half hClo₀
    have hE_B₀ : addMomentEnergy B₀ B₀ 4 ≤ 96 * logFactor #A * (#S : ℝ) * τ ^ 4 :=
      energy_dyadic_scale hA₀leA le_rfl (Nat.cast_nonneg _) hE4B₀
    have hSne : S.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ by
      have := addMomentEnergy_pos hB₀ne hB₀ne 4; simp [h] at hE_B₀; linarith
    have hEB : addMomentEnergy B B 4 ≤
        81 * (96 * logFactor #A * (#S : ℝ) * τ ^ 4) + 16 * (#A : ℝ) ^ 2 := by
      have := logFactor_pos #A
      have h0 : 0 ≤ 96 * logFactor #A * (#S : ℝ) * τ ^ 4 := by positivity
      dsimp only [B]; split_ifs with h0m
      · exact (addMomentEnergy_insert_zero_le B₀).trans (add_le_add (by gcongr)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
            (Nat.cast_le.mpr (card_le_card (insert_subset h0m hB₀A))) 2) (by norm_num)))
      · linarith [sq_nonneg (#A : ℝ)]
    refine ⟨C, B, hCB, hBA, hBhalf, hClo, fun U hPU ↦ ?_⟩
    by_cases hU'ne : (U.erase 0).Nonempty
    · have hCA := hCB.trans hBA; have hCA_R : (#C : ℝ) ≤ #A := Nat.cast_le.mpr (card_le_card hCA)
      have hU'_le : (#(toUnitsFinset U) : ℝ) ≤ #U := by
        rw [card_toUnitsFinset]; exact Nat.cast_le.mpr card_erase_le
      have hE_min : fieldMulMomentEnergy C U 4 ≤
          (#A : ℝ) * (#U : ℝ) * (min (#A : ℝ) (#U : ℝ)) ^ 3 := by
        rw [fieldMulMomentEnergy_eq_mulMomentEnergy_toUnitsFinset hC0]
        have h1 := mulMomentEnergy_le_card_mul_min_rpow (toUnitsFinset C) (toUnitsFinset U)
          (by norm_num : (1 : ℝ) ≤ 4)
        rw [card_toUnitsFinset_of_zero_notMem hC0, show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast] at h1
        exact h1.trans (card_mul_min_cube_mono (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          hCA_R hU'_le)
      have hEB_triv : addMomentEnergy B B 4 ≤ (#A : ℝ) ^ 5 := by
        have h1 := addMomentEnergy_self_le_card_rpow B (by norm_num : (1 : ℝ) ≤ 4)
        rw [show (4 : ℝ) + 1 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
        exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (card_le_card hBA)) 5)
      have h1A : (1 : ℝ) ≤ #A := Nat.one_le_cast.mpr (hCne.mono hCA).card_pos
      have hR_le : 16 * (#A : ℝ) ^ 2 ≤ 16 * (#A : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left (by nlinarith [one_le_pow₀ h1A (n := 2)]) (by norm_num)
      refine (mixed_energy_finish (#S : ℝ) τ K_core (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (fieldMulMomentEnergy_nonneg _ _ _) (by norm_num) (by norm_num) (Nat.cast_nonneg _)
        hK hEB hEB_triv hE_min hR_le fun hU2 ↦ ?_).trans_eq (by ring)
      let C' := toUnitsFinset C; let U' := toUnitsFinset U
      have hC'card : #C' = #C := card_toUnitsFinset_of_zero_notMem hC0
      have hC'ne : C'.Nonempty := card_pos.mp (hC'card ▸ hCne.card_pos)
      have hU'ne' : U'.Nonempty := card_pos.mp (card_toUnitsFinset U ▸ hU'ne.card_pos)
      obtain ⟨t, hD'ne, h1t, ht_min, hD'reg, _, hE4_hi⟩ :=
        exists_dyadicShell_mulMomentEnergy hC'ne hU'ne' (by norm_num : (0 : ℝ) ≤ 4)
      set D' := dyadicShell (C' / U') (fun x ↦ (C'.convolution U'⁻¹ x : ℝ)) t
      let D := ofUnitsFinset D'
      have hDCU : D ⊆ fieldDivSet C U := by
        have hsub : D ⊆ ofUnitsFinset (C' / U') := ofUnitsFinset_subset dyadicShell_subset
        rw [ofUnitsFinset_div, ofUnitsFinset_toUnitsFinset, ofUnitsFinset_toUnitsFinset,
          erase_eq_of_notMem hC0] at hsub
        exact hsub.trans (fieldDivSet_mono Subset.rfl (erase_subset 0 U))
      have hDne : D.Nonempty :=
        card_pos.mp (by dsimp only [D]; rw [card_ofUnitsFinset]; exact hD'ne.card_pos)
      have hDreg : ∀ d ∈ D, t ≤ (fieldDivRep C U d : ℝ) := fun d hd ↦ by
        obtain ⟨u, hu, rfl⟩ := mem_ofUnitsFinset.mp hd
        have h := (hD'reg u hu).1; rwa [← fieldDivRep_coe_unit] at h
      have hDt_le : (#D : ℝ) * t ≤ (#A : ℝ) * (#U : ℝ) :=
        ((by simpa [sum_const, nsmul_eq_mul] using sum_le_sum hDreg :
          (#D : ℝ) * t ≤ ∑ d ∈ D, (fieldDivRep C U d : ℝ)).trans (by
            exact_mod_cast (sum_le_sum_of_subset hDCU).trans_eq (sum_fieldDivRep C U))).trans
          (mul_le_mul hCA_R (Nat.cast_le.mpr card_erase_le)
            (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hEC : fieldMulMomentEnergy C U 4 ≤ 96 * logFactor #A * (#D : ℝ) * t ^ 4 := by
        rw [fieldMulMomentEnergy_eq_mulMomentEnergy_toUnitsFinset hC0]
        exact (energy_dyadic_scale ((min_le_left _ _).trans (hC'card ▸ card_le_card hCA)) le_rfl
          (Nat.cast_nonneg _) hE4_hi).trans_eq (by dsimp only [D]; rw [card_ofUnitsFinset])
      have hlog := twelve_log_mono hAne.card_pos hA₀leA
      have hdc := double_count_prod_card_le (D := D) (C := C) (U' := U.erase 0) (S := S)
        (B₀ := B₀) (fun cu ↦ cu.1 / cu.2) (fun sb ↦ sb.1 + sb.2) (t := t)
        (num := (#S : ℝ) * τ) (fun p ↦ ((p.2.2.1, p.2.1), (p.1, p.2.2.2)))
        (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h ↦ by cases h; rfl)
        (fun d hd ↦ by rw [← fieldDivRep_def]; exact hDreg d hd)
        (fun c hc ↦ by rw [card_add_eq]; exact (hreg c hc).1)
        (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hlog.1 hlog.2
        (T := bilinearMulEqAddFinset D B₀ S (U.erase 0))
        fun d hd _ _ u hu heq1 s hs b hb heq2 ↦ mem_bilinearMulEqAddFinset.mpr ⟨hd, hb, hs, hu, by
          dsimp only at heq1 heq2; rw [← heq1, div_mul_cancel₀ _ (mem_erase.mp hu).1, ← heq2]⟩
      rw [← bilinearMulEqAddCount_def] at hdc
      exact ⟨#D, t, Nat.cast_nonneg _, by linarith, hEC,
        hcore A U B₀ S D τ t hB₀A hB₀ne hSne hDne hU'ne h1τ (hτB₀ hAne) h1t
          (ht_min.trans ((min_le_left _ _).trans (hC'card ▸ hCA_R)))
          (ht_min.trans ((min_le_right _ _).trans hU'_le)) hSτ hDt_le hU2
          (hSB₀.trans (sub_subset_sub hB₀A hB₀A)) (hDCU.trans (fieldDivSet_mono hCA Subset.rfl))
          (by rw [mul_assoc]; exact hdc) hPU⟩
    · rw [not_nonempty_iff_eq_empty] at hU'ne
      rw [fieldMulMomentEnergy_def, fieldDivSet_def, hU'ne, div_empty, sum_empty, mul_zero]
      positivity

/-- **Lemma 9 (``, `ZMod p` exact `p ^ 4`-cap version)**: for `C₀ ≥ 0`,
there exist `c₁, K > 0` such that for prime `p` and `A : Finset (ZMod p)` with `A ≠ {0}`, there
exist `C ⊆ B ⊆ A` with `|A| / 2 ≤ |B|` and `|B| / (c₁ * (logFactor |A|) ^ 3) ≤ |C|` satisfying
`\E_4(B) * \E_4^\times(C, U) ≤ K * (logFactor |A|) ^ 6 * |A| ^ 7 * |U| ^ 2` whenever
`|A - A| * |A| * |A / U| * |U| ^ 2 ≤ C₀ * p ^ 4`. -/
theorem exists_subsets_add_mul_momentEnergy_zmod {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ c₁ K : ℝ, 0 < c₁ ∧ 0 < K ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), A ≠ {0} →
        ∃ C B : Finset (ZMod p), C ⊆ B ∧ B ⊆ A ∧ (#A : ℝ) / 2 ≤ (#B : ℝ) ∧
          (#B : ℝ) / (c₁ * (logFactor #A) ^ 3) ≤ (#C : ℝ) ∧
          ∀ U : Finset (ZMod p),
            (#(A - A) : ℝ) * (#A : ℝ) * (#(fieldDivSet A U) : ℝ) * (#U : ℝ) ^ 2 ≤
              C₀ * (p : ℝ) ^ 4 →
            addMomentEnergy B B 4 * fieldMulMomentEnergy C U 4 ≤
              K * (logFactor #A) ^ 6 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 2 := by
  obtain ⟨K_inc, hK_pos, hInc⟩ := exists_const_bilinearMulEqAddCount_le_zmod hC₀
  let K_core := 8 * (max (36 * K_inc) 1) ^ 4
  refine ⟨27648, 746496 * K_core + 1024, by norm_num, by positivity, fun p _ A hA0 ↦
    lemma9_from_core (by positivity : 0 ≤ K_core)
      (fun A U ↦ (#(A - A) : ℝ) * (#A : ℝ) * (#(fieldDivSet A U) : ℝ) * (#U : ℝ) ^ 2 ≤
        C₀ * (p : ℝ) ^ 4)
      (fun A U B₀ S D τ t hB₀A _ hSne hDne hU'ne h1τ hτB₀ h1t htA htU hSτ hDt_le _ hSA
        hDsubAU hcore_dc hcap ↦ zmod_energy_core_bound hB₀A hSne hDne
          (hU'ne.mono (erase_subset 0 U)) h1τ hτB₀ h1t htA htU hSτ hDt_le
          (bilinearMulEqAdd_rhs_mono hK_pos.le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_le.mpr card_erase_le)
            (hInc p D B₀ S (U.erase 0) (card_prod4_le hDsubAU hB₀A hSA (erase_subset 0 U)
              (by linarith)))) hcore_dc) A hA0⟩

/-- **Lemma 9 (``, arbitrary `[Field F] [CharP F p]` version)**:
under `A ≠ {0}` and `p ≠ 0 → |A| ^ 10 * |U| ≤ C₀ ^ 3 * p ^ 6`, yields `C ⊆ B ⊆ A` with
`\E_4(B) * \E_4^\times(C, U) ≤ K * (logFactor |A|) ^ 6 * |A| ^ 7 * |U| ^ 2`. -/
theorem exists_subsets_add_mul_momentEnergy_charP.{u} {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ c₁ K : ℝ, 0 < c₁ ∧ 0 < K ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p] (A : Finset F), A ≠ {0} →
        ∃ C B : Finset F, C ⊆ B ∧ B ⊆ A ∧ (#A : ℝ) / 2 ≤ (#B : ℝ) ∧
          (#B : ℝ) / (c₁ * (logFactor #A) ^ 3) ≤ (#C : ℝ) ∧
          ∀ U : Finset F, (p ≠ 0 → (#A : ℝ) ^ 10 * (#U : ℝ) ≤ C₀ ^ 3 * (p : ℝ) ^ 6) →
            addMomentEnergy B B 4 * fieldMulMomentEnergy C U 4 ≤
              K * (logFactor #A) ^ 6 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 2 := by
  let M := max C₀ 1
  obtain ⟨K_inc, hK_pos, hInc⟩ :=
    exists_const_bilinearMulEqAddCount_le_charP.{u} (C₀ := M) (by positivity)
  let K_core := max (8 * (max (36 * K_inc) 1) ^ 4) (128 * (max (36 * K_inc) 1) ^ 3 * M ^ 3)
  refine ⟨27648, 746496 * K_core + 1024, by norm_num, by positivity, fun F _ _ p _ A hA0 ↦
    lemma9_from_core (by positivity : 0 ≤ K_core)
      (fun A U ↦ p ≠ 0 → (#A : ℝ) ^ 10 * (#U : ℝ) ≤ C₀ ^ 3 * (p : ℝ) ^ 6)
      (fun A U B₀ S D τ t hB₀A hB₀ne hSne hDne hU'ne h1τ hτB₀ h1t htA htU hSτ hDt_le hU2 _ _
        hcore_dc hcap ↦ charP_energy_core_bound hC₀ hK_pos (hU'ne.mono (erase_subset 0 U)) hB₀ne
          hSne hDne hB₀A h1τ h1t hτB₀ htA htU hSτ hDt_le hU2 hcap
          (fun D' ↦ (bilinearMulEqAddCount D' B₀ S (U.erase 0) : ℝ)) (by simp)
          (fun D₁ D₂ _ ↦ card_le_add_sdiff (fun D' ↦ bilinearMulEqAddFinset D' B₀ S (U.erase 0))
            D₁ D₂ fun x hx ↦ by
              rw [mem_bilinearMulEqAddFinset] at hx; by_cases hx2 : x.1.1 ∈ D₂
              · exact Or.inl (mem_bilinearMulEqAddFinset.mpr ⟨hx2, hx.2⟩)
              · exact Or.inr (mem_bilinearMulEqAddFinset.mpr ⟨mem_sdiff.mpr ⟨hx.1, hx2⟩, hx.2⟩))
          (fun D' hcap' ↦ bilinearMulEqAdd_rhs_mono hK_pos.le (Nat.cast_nonneg _)
            (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            (Nat.cast_le.mpr card_erase_le) (hInc F p D' B₀ S (U.erase 0) hcap'))
          hcore_dc) A hA0⟩

/-- **Lemma 9 (``, characteristic-zero version)** holding unconditionally with
no cardinality restriction whenever `A ≠ {0}`. -/
theorem exists_subsets_add_mul_momentEnergy_charZero.{u} :
    ∃ c₁ K : ℝ, 0 < c₁ ∧ 0 < K ∧
      ∀ (F : Type u) [Field F] [CharZero F] [DecidableEq F] (A : Finset F), A ≠ {0} →
        ∃ C B : Finset F, C ⊆ B ∧ B ⊆ A ∧ (#A : ℝ) / 2 ≤ (#B : ℝ) ∧
          (#B : ℝ) / (c₁ * (logFactor #A) ^ 3) ≤ (#C : ℝ) ∧
          ∀ U : Finset F, addMomentEnergy B B 4 * fieldMulMomentEnergy C U 4 ≤
            K * (logFactor #A) ^ 6 * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 2 := by
  obtain ⟨c₁, K, hc₁, hK, hmain⟩ := exists_subsets_add_mul_momentEnergy_charP.{u} (C₀ := 0) le_rfl
  exact ⟨c₁, K, hc₁, hK, fun F _ _ _ A hA0 ↦
    let ⟨C, B, hCB, hBA, hBhalf, hClo, hbound⟩ := @hmain F _ _ 0 (CharP.ofCharZero F) A hA0
    ⟨C, B, hCB, hBA, hBhalf, hClo, fun U ↦ hbound U fun h ↦ (h rfl).elim⟩⟩

end Lemma9

/-! ### 4. Sharpness of `A ≠ {0}` in Lemma 9 and Non-Vacuity Witnesses -/

section CounterexampleAndWitnesses

/-- **Sharpness of `A ≠ {0}` in Lemma 9**: dropping `A ≠ {0}` makes the `ZMod p` statement of
Lemma 9 false for every `c₁, K > 0` and every `α : ℕ`, witnessed at `A = {0}` and
`U = (univ : Finset (ZMod p)).erase 0`. -/
theorem not_exists_const_lemma9_without_ne_singleton_zero :
    ¬ ∃ (c₁ K : ℝ) (α : ℕ), 0 < c₁ ∧ 0 < K ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        ∃ C B : Finset (ZMod p), C ⊆ B ∧ B ⊆ A ∧ (#A : ℝ) / 2 ≤ (#B : ℝ) ∧
          (#B : ℝ) / (c₁ * (logFactor #A) ^ 3) ≤ (#C : ℝ) ∧
          ∀ U : Finset (ZMod p),
            (#(A - A) : ℝ) * (#A : ℝ) * (#(fieldDivSet A U) : ℝ) * (#U : ℝ) ^ 2 ≤
              1 * (p : ℝ) ^ 4 →
            addMomentEnergy B B 4 * fieldMulMomentEnergy C U 4 ≤
              K * (logFactor #A) ^ α * (#A : ℝ) ^ 7 * (#U : ℝ) ^ 2 := by
  rintro ⟨c₁, K, α, hc₁, hK, hmain⟩
  obtain ⟨p, hpM, hp_prime⟩ := Nat.exists_infinite_primes (Nat.floor (K * (logFactor 1) ^ α) + 4)
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨C, B, hCB, hBA, hBhalf, hClo, hbound⟩ := hmain p ({0} : Finset (ZMod p))
  have hB_eq : B = {0} := by
    rw [card_singleton] at hBhalf
    rcases subset_singleton_iff.mp hBA with rfl | rfl <;> [norm_num at hBhalf; rfl]
  have hC_eq : C = {0} := by
    rcases subset_singleton_iff.mp (hCB.trans hBA) with rfl | rfl
    · have hL1 : 0 < logFactor 1 := logFactor_pos 1
      have hpos : (0 : ℝ) < (c₁ * (logFactor 1) ^ 3)⁻¹ := by positivity
      rw [hB_eq, card_singleton, Nat.cast_one, one_div, card_empty, Nat.cast_zero] at hClo
      linarith
    · rfl
  let U : Finset (ZMod p) := (univ : Finset (ZMod p)).erase 0
  have hU_card : #U = p - 1 := by rw [card_erase_of_mem (mem_univ 0), card_univ, ZMod.card p]
  have hdiv_eq : fieldDivSet ({0} : Finset (ZMod p)) U = {0} := by
    ext x; simp only [mem_fieldDivSet_iff, mem_singleton]
    refine ⟨by rintro ⟨a, rfl, b, _, _, rfl⟩; simp, ?_⟩
    rintro rfl; obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < #U)
    exact ⟨0, rfl, u, hu, (mem_erase.mp hu).1, zero_div u⟩
  have hres := hbound U (by
    rw [show ({0} : Finset (ZMod p)) - {0} = {0} by simp, hdiv_eq, card_singleton, Nat.cast_one,
      hU_card]
    have := Nat.pow_le_pow_left (Nat.sub_le p 1) 2
    have := Nat.pow_le_pow_right (by omega : 1 ≤ p) (by norm_num : 2 ≤ 4)
    exact_mod_cast (by nlinarith : 1 * 1 * 1 * (p - 1) ^ 2 ≤ 1 * p ^ 4))
  rw [hB_eq, hC_eq, card_singleton, show addMomentEnergy ({0} : Finset (ZMod p)) {0} 4 = 1 by
      rw [addMomentEnergy_def, show ({0} : Finset (ZMod p)) - {0} = {0} by simp, sum_singleton,
        ← card_sub_eq, singleton_product_singleton, filter_true_of_mem (by simp), card_singleton,
        Nat.cast_one, Real.one_rpow],
    show fieldMulMomentEnergy ({0} : Finset (ZMod p)) U 4 = ((p - 1 : ℕ) : ℝ) ^ 4 by
      rw [fieldMulMomentEnergy_def, hdiv_eq, sum_singleton, fieldDivRep_def,
        erase_eq_of_notMem (notMem_erase 0 univ), singleton_product, filter_true_of_mem fun _ hx ↦
          by obtain ⟨u, _, rfl⟩ := mem_map.mp hx; simp, card_map, hU_card,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
    hU_card, one_mul, Nat.cast_one, one_pow, mul_one] at hres
  have hpm1 : K * (logFactor 1) ^ α < ((p - 1 : ℕ) : ℝ) ^ 2 := by
    have hpf := Nat.lt_floor_add_one (K * (logFactor 1) ^ α)
    have hp3 : ((Nat.floor (K * (logFactor 1) ^ α) + 3 : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : Nat.floor (K * (logFactor 1) ^ α) + 3 ≤ p - 1)
    have hpm2 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p - 1)
    push_cast at hpf hp3; nlinarith
  have hpos2 : 0 < ((p - 1 : ℕ) : ℝ) ^ 2 := by
    have : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  linarith [mul_lt_mul_of_pos_right hpm1 hpos2]

private lemma fieldMulMomentEnergy_pos_of_one_mem {F : Type*} [Field F] [DecidableEq F]
    {A B : Finset F} (hA : (1 : F) ∈ A) (hB : (1 : F) ∈ B) : 0 < fieldMulMomentEnergy A B 4 :=
  fieldMulMomentEnergy_def A B 4 ▸ sum_pos' (fun _ _ ↦ by positivity) ⟨1, mem_fieldDivSet_iff.mpr
    ⟨1, hA, 1, hB, one_ne_zero, div_one 1⟩, Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by
      rw [fieldDivRep_def]; exact card_pos.mpr ⟨(1, 1), mem_filter.mpr
        ⟨mem_product.mpr ⟨hA, mem_erase.mpr ⟨one_ne_zero, hB⟩⟩, div_one 1⟩⟩)) _⟩

/-- Concrete non-vacuity witness on `ZMod 5` certifying `Nat.Prime 5`, `A ≠ {0}`, both `p ^ 4`
caps of Lemmas 8 and 9 (`C₀ = 1`), the `CharP` `5 ^ 6` cap, and strictly positive energies. -/
theorem witness_mixedEnergyII_zmod5 :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let A : Finset (ZMod 5) := {0, 1}; let U : Finset (ZMod 5) := {1, 2}
    Nat.Prime 5 ∧ A ≠ {0} ∧
      (#(fieldDivSet A A) : ℝ) * (#A : ℝ) * (#(A - U) : ℝ) * (#U : ℝ) ^ 2 ≤ 1 * (5 : ℝ) ^ 4 ∧
      (#(A - A) : ℝ) * (#A : ℝ) * (#(fieldDivSet A U) : ℝ) * (#U : ℝ) ^ 2 ≤ 1 * (5 : ℝ) ^ 4 ∧
      (#A : ℝ) ^ 10 * (#U : ℝ) ≤ 1 ^ 3 * (5 : ℝ) ^ 6 ∧
      0 < fieldMulMomentEnergy A A 4 * addMomentEnergy A U 4 ∧
      0 < addMomentEnergy A A 4 * fieldMulMomentEnergy A U 4 := by
  intro _ A U
  have ⟨hA, hU, hA0, hA1, hU1⟩ :
      #A = 2 ∧ #U = 2 ∧ (0 : ZMod 5) ∈ A ∧ (1 : ZMod 5) ∈ A ∧ (1 : ZMod 5) ∈ U := by decide
  have hbox : ∀ x y : ℕ, x ≤ 4 → y ≤ 4 → (x : ℝ) * 2 * (y : ℝ) * 2 ^ 2 ≤ 1 * (5 : ℝ) ^ 4 :=
    fun x y hx hy ↦ by exact_mod_cast (by nlinarith : x * 2 * y * 2 ^ 2 ≤ 1 * 5 ^ 4)
  refine ⟨Nat.prime_five, (ne_singleton_zero_iff A).mpr (Or.inr ⟨1, mem_erase.mpr ⟨one_ne_zero,
      hA1⟩⟩),
    by rw [hA, hU]; push_cast; exact hbox _ _
        (by simpa [hA] using (card_fieldDivSet_le_card_div A A).trans card_div_le)
        (by simpa [hA, hU] using card_sub_le (s := A) (t := U)),
    by rw [hA, hU]; push_cast; exact hbox _ _ (by simpa [hA] using card_sub_le (s := A) (t := A))
        (by simpa [hA, hU] using (card_fieldDivSet_le_card_div A U).trans card_div_le),
    by rw [hA, hU]; norm_num,
    mul_pos (fieldMulMomentEnergy_pos_of_one_mem hA1 hA1) (addMomentEnergy_pos ⟨0, hA0⟩
      ⟨1, hU1⟩ 4), mul_pos (addMomentEnergy_pos ⟨0, hA0⟩ ⟨0, hA0⟩ 4)
      (fieldMulMomentEnergy_pos_of_one_mem hA1 hU1)⟩

/-- Concrete characteristic-zero non-vacuity witness on `ℚ` certifying `A ≠ {0}` and strictly
positive energy products in Lemmas 8 and 9. -/
theorem witness_mixedEnergyII_rat :
    let A : Finset ℚ := {0, 1}; let U : Finset ℚ := {1, 2}
    A ≠ {0} ∧ 0 < fieldMulMomentEnergy A A 4 * addMomentEnergy A U 4 ∧
      0 < addMomentEnergy A A 4 * fieldMulMomentEnergy A U 4 := by
  intro A U
  have hA0 : (0 : ℚ) ∈ A := mem_insert_self _ _
  have hA1 : (1 : ℚ) ∈ A := mem_insert_of_mem (mem_singleton_self _)
  exact ⟨(ne_singleton_zero_iff A).mpr (Or.inr ⟨1, mem_erase.mpr ⟨one_ne_zero, hA1⟩⟩),
    mul_pos (fieldMulMomentEnergy_pos_of_one_mem hA1 hA1)
      (addMomentEnergy_pos ⟨0, hA0⟩ ⟨1, mem_insert_self _ _⟩ 4),
    mul_pos (addMomentEnergy_pos ⟨0, hA0⟩ ⟨0, hA0⟩ 4)
      (fieldMulMomentEnergy_pos_of_one_mem hA1 (mem_insert_self _ _))⟩

end CounterexampleAndWitnesses

end Papers.arxiv_2103_08252
