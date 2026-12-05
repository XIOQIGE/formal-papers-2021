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
public import Papers.arxiv_2103_08252.MixedEnergyI
public import Papers.arxiv_2103_08252.MixedEnergyII
public import Papers.arxiv_2103_08252.DoubleCounting

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Sum-Product Theorem (`arxiv-2103.08252`, Theorem 2 and Section 4)

Formalizes Section 4 (*Proof of Main Theorem*, `main.tex` lines 116–126 and 398–480) of Ali
Mohammadi and Sophie Stevens, *"Attaining the Exponent 5/4 for the Sum-Product Problem in Finite
Fields"* (`arXiv:2103.08252`), under standard Lean axioms.

## Main declarations

* `exists_const_max_card_add_mul_ge_charP`, `exists_const_max_card_sub_mul_ge_charP`,
  `exists_const_max_card_add_fieldDiv_ge_charP`, `exists_const_max_card_sub_fieldDiv_ge_charP`:
  all four binary-operator variants of Theorem 2 (``) in arbitrary characteristic.
* `exists_const_max_card_add_div_ge_charP`, `exists_const_max_card_sub_div_ge_charP`:
  pointwise quotient-set corollaries via `card_fieldDivSet_le_card_div`.
* `theorem_main`, `theorem_main_zmod`, `theorem_main_charZero`: simultaneous-constant Theorem 2
  over fields of characteristic `p ≠ 2`, prime fields `ZMod p`, and characteristic-zero fields.
* `corollary_eleven_ninths_zmod`: recovery of the `11 / 9` exponent in the `|A| ≪ p^{1/2}` range.
* `witness_main_zmod17`, `witness_main_rat`: unconditional non-degenerate joint-hypothesis
  witnesses.

## Formalization notes

None in Section 4 itself (the `A ≠ {0}` guard needed by Lemmas 4 and 9 holds automatically on
every refinement stage in the large-set regime).
-/

public section

namespace Papers.arxiv_2103_08252

open Finset Real
open scoped BigOperators Pointwise

/-! ### 1. Parameterized Operators, Plünnecke–Ruzsa Bounds, and Algebraic Helpers -/

section Helpers

private def addOpSet {F : Type*} [Field F] [DecidableEq F]
    (useSub : Bool) (A : Finset F) : Finset F :=
  if useSub then A - A else A + A

private def mulOpSet {F : Type*} [Field F] [DecidableEq F]
    (useDiv : Bool) (A : Finset F) : Finset F :=
  if useDiv then fieldDivSet A A else A * A

private lemma addOpSet_mono {F : Type*} [Field F] [DecidableEq F]
    (useSub : Bool) {A B : Finset F} (h : A ⊆ B) : addOpSet useSub A ⊆ addOpSet useSub B := by
  cases useSub <;> simp only [addOpSet, Bool.false_eq_true, ↓reduceIte]
  · exact add_subset_add h h
  · exact sub_subset_sub h h

private lemma mulOpSet_mono {F : Type*} [Field F] [DecidableEq F]
    (useDiv : Bool) {A B : Finset F} (h : A ⊆ B) : mulOpSet useDiv A ⊆ mulOpSet useDiv B := by
  cases useDiv <;> simp only [mulOpSet, Bool.false_eq_true, ↓reduceIte]
  · exact mul_subset_mul h h
  · exact fieldDivSet_mono h h

private lemma card_le_card_addOpSet {F : Type*} [Field F] [DecidableEq F]
    (useSub : Bool) {A : Finset F} (hA : A.Nonempty) : #A ≤ #(addOpSet useSub A) := by
  obtain ⟨a, ha⟩ := hA
  cases useSub <;> simp only [addOpSet, Bool.false_eq_true, ↓reduceIte]
  · exact card_le_card_of_injOn (· + a) (fun _ hx ↦ add_mem_add hx ha)
      fun _ _ _ _ h ↦ add_right_cancel h
  · exact card_le_card_of_injOn (· - a) (fun _ hx ↦ sub_mem_sub hx ha)
      fun _ _ _ _ h ↦ sub_left_inj.mp h

private lemma card_sub_self_le {F : Type*} [Field F] [DecidableEq F]
    (useSub : Bool) {A : Finset F} (hA : A.Nonempty) :
    (#(A - A) : ℝ) ≤ (#(addOpSet useSub A) : ℝ) ^ 2 / (#A : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hA.card_pos)]
  cases useSub <;> simp only [addOpSet, Bool.false_eq_true, ↓reduceIte]
  · simpa [one_nsmul, pow_one] using
      (Nat.cast_le (α := ℝ)).mpr (card_nsmul_sub_nsmul_mul_pow_le A (k := 1) (l := 1) (by decide))
  · simpa [one_nsmul, pow_one] using (Nat.cast_le (α := ℝ)).mpr
      (card_nsmul_sub_nsmul_mul_pow_le_of_sub A (k := 1) (l := 1) (by decide))

private lemma card_sub_sub_le {F : Type*} [Field F] [DecidableEq F]
    (useSub : Bool) {A ℰ : Finset F} (hA : A.Nonempty) (hℰ : ℰ ⊆ A - (A - A)) :
    (#ℰ : ℝ) ≤ (#(addOpSet useSub A) : ℝ) ^ 3 / (#A : ℝ) ^ 2 := by
  have hsub : ℰ ⊆ 2 • A - 1 • A := fun x hx ↦ by
    obtain ⟨a, ha, d, hd, rfl⟩ := mem_sub.mp (hℰ hx)
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_sub.mp hd
    rw [show 2 • A = A + A by rw [succ_nsmul, one_nsmul], one_nsmul]
    exact mem_sub.mpr ⟨a + c, add_mem_add ha hc, b, hb, by ring⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hA.card_pos) 2)]
  cases useSub <;> simp only [addOpSet, Bool.false_eq_true, ↓reduceIte]
  · exact_mod_cast card_nsmul_sub_nsmul_mul_pow_le A (k := 2) (l := 1) (by decide)
  · exact_mod_cast card_nsmul_sub_nsmul_mul_pow_le_of_sub A (k := 2) (l := 1) (by decide)

private lemma card_toUnits_pow_div_pow_le {F : Type*} [Field F] [DecidableEq F]
    (useDiv : Bool) {A : Finset F} (hA2 : 2 ≤ #A) {k l : ℕ} (hkl : 1 ≤ k + l) :
    (#(toUnitsFinset A ^ k / toUnitsFinset A ^ l) : ℝ) ≤
      2 ^ (k + l - 1) * (#(mulOpSet useDiv A) : ℝ) ^ (k + l) / (#A : ℝ) ^ (k + l - 1) := by
  set A_u := toUnitsFinset A
  have hAu_ge : #A - 1 ≤ #A_u := by rw [card_toUnitsFinset]; exact pred_card_le_card_erase
  have hA_le_2Au : (#A : ℝ) ≤ 2 * (#A_u : ℝ) := by exact_mod_cast (by omega : #A ≤ 2 * #A_u)
  have hpr : #(A_u ^ k / A_u ^ l) * #A_u ^ (k + l - 1) ≤ #(mulOpSet useDiv A) ^ (k + l) := by
    cases useDiv <;> simp only [mulOpSet, Bool.false_eq_true, ↓reduceIte]
    · exact (card_pow_div_pow_mul_pow_le A_u hkl).trans
        (Nat.pow_le_pow_left (card_mul_toUnitsFinset_le A A) _)
    · exact (card_pow_div_pow_mul_pow_le_of_div A_u hkl).trans
        (Nat.pow_le_pow_left (card_div_toUnitsFinset_le A A) _)
  have hprR : (#(A_u ^ k / A_u ^ l) : ℝ) * (#A_u : ℝ) ^ (k + l - 1) ≤
      (#(mulOpSet useDiv A) : ℝ) ^ (k + l) := by exact_mod_cast hpr
  have hpow : (#A : ℝ) ^ (k + l - 1) ≤ 2 ^ (k + l - 1) * (#A_u : ℝ) ^ (k + l - 1) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le_2Au _).trans_eq (mul_pow 2 _ _)
  rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega : 0 < #A)) _)]
  calc (#(A_u ^ k / A_u ^ l) : ℝ) * (#A : ℝ) ^ (k + l - 1)
      ≤ (#(A_u ^ k / A_u ^ l) : ℝ) * (2 ^ (k + l - 1) * (#A_u : ℝ) ^ (k + l - 1)) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = 2 ^ (k + l - 1) * ((#(A_u ^ k / A_u ^ l) : ℝ) * (#A_u : ℝ) ^ (k + l - 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprR (by positivity)

private lemma card_fieldDivSet_subset_zero_notMem_le {F : Type*} [Field F] [DecidableEq F]
    (useDiv : Bool) {A X : Finset F} (hA2 : 2 ≤ #A) (hXA : X ⊆ A) (hX0 : (0 : F) ∉ X) :
    (#(fieldDivSet X X) : ℝ) ≤ 2 * (#(mulOpSet useDiv A) : ℝ) ^ 2 / (#A : ℝ) := by
  have hsub : fieldDivSet X X ⊆ ofUnitsFinset (toUnitsFinset A ^ 1 / toUnitsFinset A ^ 1) := by
    rw [pow_one, ofUnitsFinset_div, ofUnitsFinset_toUnitsFinset]
    have hX_sub : X ⊆ A.erase 0 := fun _ hx ↦ mem_erase.mpr ⟨fun h ↦ hX0 (h ▸ hx), hXA hx⟩
    exact fieldDivSet_mono hX_sub hX_sub
  have hcard : (#(fieldDivSet X X) : ℝ) ≤
      (#(toUnitsFinset A ^ 1 / toUnitsFinset A ^ 1) : ℝ) := by
    simpa only [card_ofUnitsFinset] using (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
  simpa using hcard.trans (card_toUnits_pow_div_pow_le useDiv hA2 (k := 1) (l := 1) (by decide))

private lemma card_fieldDivSet_iter_le {F : Type*} [Field F] [DecidableEq F]
    (useDiv : Bool) {A A₈ B₂ ℱ₂ ℰ₂ : Finset F} (hA2 : 2 ≤ #A) (hA₈A : A₈ ⊆ A)
    (hB₂A : B₂ ⊆ A) (hA₈0 : (0 : F) ∉ A₈) (hB₂0 : (0 : F) ∉ B₂)
    (hℱ₂ : ℱ₂ ⊆ fieldDivSet B₂ B₂) (hℰ₂ : ℰ₂ ⊆ fieldDivSet A₈ ℱ₂) :
    (#ℰ₂ : ℝ) ≤ 4 * (#(mulOpSet useDiv A) : ℝ) ^ 3 / (#A : ℝ) ^ 2 := by
  have hsub : ℰ₂ ⊆ ofUnitsFinset (toUnitsFinset A ^ 2 / toUnitsFinset A ^ 1) := fun x hx ↦ by
    obtain ⟨a, ha, f, hf, _, rfl⟩ := mem_fieldDivSet_iff.mp (hℰ₂ hx)
    obtain ⟨b₁, hb₁, b₂, hb₂, hb₂0, rfl⟩ := mem_fieldDivSet_iff.mp (hℱ₂ hf)
    have ha0 : a ≠ 0 := fun h ↦ hA₈0 (h ▸ ha)
    have hb₁0 : b₁ ≠ 0 := fun h ↦ hB₂0 (h ▸ hb₁)
    let ua : Fˣ := Units.mk0 a ha0
    let ub₁ : Fˣ := Units.mk0 b₁ hb₁0
    let ub₂ : Fˣ := Units.mk0 b₂ hb₂0
    refine mem_ofUnitsFinset.mpr ⟨(ua * ub₂) / ub₁, mem_div.mpr ⟨ua * ub₂, ?_, ub₁, ?_, rfl⟩, ?_⟩
    · rw [sq]
      exact mul_mem_mul (mem_toUnitsFinset.mpr (hA₈A ha)) (mem_toUnitsFinset.mpr (hB₂A hb₂))
    · rw [pow_one]
      exact mem_toUnitsFinset.mpr (hB₂A hb₁)
    · simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_mk0, ua, ub₁, ub₂]
      field_simp [hb₁0, hb₂0]
  have hcard : (#ℰ₂ : ℝ) ≤ (#(toUnitsFinset A ^ 2 / toUnitsFinset A) : ℝ) := by
    simpa only [card_ofUnitsFinset, pow_one] using (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
  have hpr := card_toUnits_pow_div_pow_le useDiv hA2 (k := 2) (l := 1) (by decide)
  rw [show (2 : ℕ) + 1 - 1 = 2 by decide] at hpr
  norm_num at hpr
  exact hcard.trans hpr

private lemma refinement_step_card {x y z c Lx L : ℝ} (hc : 0 < c) (hLx : 0 < Lx)
    (hLxL : Lx ≤ L) (hy0 : 0 ≤ y) (hxy : x / 2 ≤ y) (hyz : y / (c * Lx ^ 3) ≤ z) :
    x / (2 * c * L ^ 3) ≤ z := by
  have hL : 0 < L := hLx.trans_le hLxL
  have h1 : y / (c * L ^ 3) ≤ z :=
    (div_le_div_of_nonneg_left hy0 (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLx.le hLxL 3) hc.le)).trans hyz
  calc x / (2 * c * L ^ 3) = (x / 2) / (c * L ^ 3) := by ring
    _ ≤ y / (c * L ^ 3) := div_le_div_of_nonneg_right hxy (by positivity)
    _ ≤ z := h1

private lemma rpow_four_thirds_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (4 / 3 : ℝ)) ^ 3 = x ^ 4 := by
  rw [← rpow_natCast (x ^ (4 / 3 : ℝ)) 3, ← rpow_mul hx,
    show (4 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]

private lemma p_fail_sq_bound {a M L C_p p f g : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hL : (1 / 2 : ℝ) ≤ L) (hCp : 0 < C_p) (hp_lo : a ^ 2 / C_p ^ 2 ≤ p)
    (hgt : 1 * p ^ 2 < f * g) (hfg : f * g ≤ 2 * M ^ 4 / a) :
    ((1 / 2 : ℝ) ^ 40 * (2 * C_p)⁻¹) * a ^ (5 / 4 : ℝ) / L ^ 40 ≤ M := by
  have h1 : a ^ 4 / C_p ^ 4 ≤ p ^ 2 := by
    have hpow := pow_le_pow_left₀ (div_nonneg (sq_nonneg a) (sq_nonneg C_p)) hp_lo 2
    rw [div_pow, ← pow_mul, ← pow_mul] at hpow
    exact hpow
  have hA5 : a ^ 5 ≤ 2 * C_p ^ 4 * M ^ 4 := by
    have h4 : a ^ 4 * a ≤ 2 * M ^ 4 * C_p ^ 4 :=
      (div_le_div_iff₀ (pow_pos hCp 4) ha).mp (by linarith)
    linarith
  have hpow4 : (a ^ (5 / 4 : ℝ)) ^ 4 ≤ (2 * C_p * M) ^ 4 := by
    rw [← rpow_natCast (a ^ (5 / 4 : ℝ)) 4, ← rpow_mul ha.le,
      show (5 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, rpow_natCast]
    have : (2 * C_p * M) ^ 4 = 16 * C_p ^ 4 * M ^ 4 := by ring
    linarith [mul_nonneg (pow_nonneg hCp.le 4) (pow_nonneg hM 4)]
  have h2 : a ^ (5 / 4 : ℝ) ≤ 2 * C_p * M :=
    le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow4
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  rw [div_le_iff₀ (pow_pos hLpos 40)]
  calc ((1 / 2 : ℝ) ^ 40 * (2 * C_p)⁻¹) * a ^ (5 / 4 : ℝ)
      ≤ L ^ 40 * ((2 * C_p)⁻¹ * (2 * C_p * M)) := by
        have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hL 40
        rw [mul_assoc]
        exact mul_le_mul hpow (mul_le_mul_of_nonneg_left h2 (by positivity))
          (by positivity) (by positivity)
    _ = M * L ^ 40 := by field_simp [(by positivity : 0 < 2 * C_p).ne']

private lemma p_fail_sixth_bound {a M L C_p p lhs : ℝ} (ha1 : 1 ≤ a) (hM : 0 ≤ M)
    (hL : (1 / 2 : ℝ) ≤ L) (hCp : 0 < C_p) (hp_lo : a ^ 2 / C_p ^ 2 ≤ p)
    (hgt : 1 ^ 3 * p ^ 6 < lhs) (hlhs : lhs ≤ 4 * a ^ 8 * M ^ 3) :
    ((1 / 2 : ℝ) ^ 40 * (2 * C_p ^ 4)⁻¹) * a ^ (5 / 4 : ℝ) / L ^ 40 ≤ M := by
  have ha : 0 < a := by linarith
  have h1 : a ^ 12 / C_p ^ 12 ≤ p ^ 6 := by
    have hpow := pow_le_pow_left₀ (div_nonneg (sq_nonneg a) (sq_nonneg C_p)) hp_lo 6
    rw [div_pow, ← pow_mul, ← pow_mul] at hpow
    exact hpow
  have h3 : a ^ 12 ≤ 4 * C_p ^ 12 * M ^ 3 * a ^ 8 := by
    have hlt : a ^ 12 / C_p ^ 12 ≤ 4 * a ^ 8 * M ^ 3 := by linarith
    rw [div_le_iff₀ (pow_pos hCp 12)] at hlt; linarith
  have h4 : a ^ 4 ≤ 4 * C_p ^ 12 * M ^ 3 :=
    le_of_mul_le_mul_right (by simpa [show a ^ 4 * a ^ 8 = a ^ 12 by ring] using h3)
      (pow_pos ha 8)
  have hpow3 : (a ^ (5 / 4 : ℝ)) ^ 3 ≤ (2 * C_p ^ 4 * M) ^ 3 := by
    have hle : (a ^ (5 / 4 : ℝ)) ^ 3 ≤ a ^ 4 := by
      rw [← rpow_natCast (a ^ (5 / 4 : ℝ)) 3, ← rpow_mul ha.le,
        show (5 / 4 : ℝ) * ((3 : ℕ) : ℝ) = (15 / 4 : ℝ) by norm_num, ← rpow_natCast a 4]
      exact rpow_le_rpow_of_exponent_le ha1 (by norm_num)
    have : (2 * C_p ^ 4 * M) ^ 3 = 8 * C_p ^ 12 * M ^ 3 := by ring
    linarith [mul_nonneg (pow_nonneg hCp.le 12) (pow_nonneg hM 3)]
  have h2 : a ^ (5 / 4 : ℝ) ≤ 2 * C_p ^ 4 * M :=
    le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow3
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  rw [div_le_iff₀ (pow_pos hLpos 40)]
  calc ((1 / 2 : ℝ) ^ 40 * (2 * C_p ^ 4)⁻¹) * a ^ (5 / 4 : ℝ)
      ≤ L ^ 40 * ((2 * C_p ^ 4)⁻¹ * (2 * C_p ^ 4 * M)) := by
        have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hL 40
        rw [mul_assoc]
        exact mul_le_mul hpow (mul_le_mul_of_nonneg_left h2 (by positivity))
          (by positivity) (by positivity)
    _ = M * L ^ 40 := by field_simp [(by positivity : 0 < 2 * C_p ^ 4).ne']

private lemma fieldMulMomentEnergy_pos_of_nonempty {F : Type*} [Field F] [DecidableEq F]
    {B : Finset F} (hBne : B.Nonempty) (hB0 : (0 : F) ∉ B) (k : ℝ) :
    0 < fieldMulMomentEnergy B B k := by
  rw [fieldMulMomentEnergy_eq_mulMomentEnergy_toUnitsFinset hB0]
  have hBu : (toUnitsFinset B).Nonempty :=
    card_pos.mp ((card_toUnitsFinset_of_zero_notMem hB0).symm ▸ hBne.card_pos)
  exact mulMomentEnergy_pos hBu hBu k

/-- Algebraic core of Section 4.2: combines Propositions 1–2 with Lemmas 4, 5, 8, and 9 to deduce
`a ^ 20 ≤ (16 * C_ref ^ 48 * K_prod) * (L ^ 40 * M) ^ 16`. -/
private lemma main_energy_algebra {a a8 M L P E_B1 E_B2 E4A E4M E4a_E1 E4m_E2 E2a_F1 E2m_F2
    f1 f2 e1 e2 nu1 nu2 mu1 mu2 K_add K_mul K4 K5 K8 K9 C_ref : ℝ}
    (ha_pos : 0 < a) (hL_ge : (1 / 2 : ℝ) ≤ L) (hP_pos : 0 < P) (hP_eq : P = E_B1 * E_B2)
    (hE4A : 0 ≤ E4A) (hE4M : 0 ≤ E4M) (hE4a_E1 : 0 ≤ E4a_E1) (hE4m_E2 : 0 ≤ E4m_E2)
    (hf1 : 0 ≤ f1) (hf2 : 0 ≤ f2) (hnu1 : 0 ≤ nu1) (hnu2 : 0 ≤ nu2)
    (hK_add : 0 < K_add) (hK_mul : 0 < K_mul) (hK4 : 0 < K4) (hK5 : 0 < K5)
    (hK8 : 0 < K8) (hK9 : 0 < K9) (hC_ref : 0 < C_ref)
    (ha_le : a ≤ C_ref * L ^ 12 * a8)
    (hF1 : f1 ^ 3 * nu1 ^ 4 ≤ E_B1) (hF2 : f2 ^ 3 * nu2 ^ 4 ≤ E_B2)
    (hE1 : e1 ^ 2 * mu1 ^ 4 ≤ E2a_F1 ^ 2) (hE2 : e2 ^ 2 * mu2 ^ 4 ≤ E2m_F2 ^ 2)
    (hP1 : a8 ^ 24 * E_B1 ≤ K_add * L ^ 19 * M ^ 8 * E4A ^ 2 * E4a_E1 * mu1 ^ 4 * nu1 ^ 4)
    (hP2 : a8 ^ 24 * E_B2 ≤ K_mul * L ^ 19 * M ^ 8 * E4M ^ 2 * E4m_E2 * mu2 ^ 4 * nu2 ^ 4)
    (hL8 : E4M * E4a_E1 ≤ K8 * L ^ 6 * a ^ 7 * e1 ^ 2)
    (hL9 : E4A * E4m_E2 ≤ K9 * L ^ 6 * a ^ 7 * e2 ^ 2)
    (hL5 : E4M * E2a_F1 ^ 2 ≤ K5 * L ^ 5 * a ^ 7 * f1 ^ 3)
    (hL4 : E4A * E2m_F2 ^ 2 ≤ K4 * L ^ 5 * a ^ 7 * f2 ^ 3) :
    a ^ 20 ≤ (16 * C_ref ^ 48 * (K_add * K_mul * K8 * K9 * K5 * K4)) * (L ^ 40 * M) ^ 16 := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL_ge
  have hEB1_nn : 0 ≤ E_B1 := (mul_nonneg (pow_nonneg hf1 3) (pow_nonneg hnu1 4)).trans hF1
  have hEB2_nn : 0 ≤ E_B2 := (mul_nonneg (pow_nonneg hf2 3) (pow_nonneg hnu2 4)).trans hF2
  have hstep1 : a8 ^ 48 * P ≤ (K_add * K_mul * L ^ 38 * M ^ 16 * E4A * E4M *
      (mu1 ^ 4 * nu1 ^ 4 * mu2 ^ 4 * nu2 ^ 4)) * ((E4M * E4a_E1) * (E4A * E4m_E2)) := by
    calc a8 ^ 48 * P = (a8 ^ 24 * E_B1) * (a8 ^ 24 * E_B2) := by rw [hP_eq]; ring
      _ ≤ _ := (mul_le_mul hP1 hP2 (by positivity) (by positivity)).trans_eq (by ring)
  have hstep2 : a8 ^ 48 * P ≤ ((K_add * K_mul * K8 * K9) * L ^ 50 * M ^ 16 * a ^ 14 *
      (nu1 ^ 4 * nu2 ^ 4)) * ((E4M * (e1 ^ 2 * mu1 ^ 4)) * (E4A * (e2 ^ 2 * mu2 ^ 4))) :=
    (hstep1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hL8 hL9 (by positivity) (by positivity)) (by positivity))).trans_eq (by ring)
  have hstep3 : a8 ^ 48 * P ≤ ((K_add * K_mul * K8 * K9) * L ^ 50 * M ^ 16 * a ^ 14 *
      (nu1 ^ 4 * nu2 ^ 4)) * ((E4M * E2a_F1 ^ 2) * (E4A * E2m_F2 ^ 2)) :=
    hstep2.trans (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hE1 hE4M)
      (mul_le_mul_of_nonneg_left hE2 hE4A) (by positivity) (by positivity)) (by positivity))
  have hstep4 : a8 ^ 48 * P ≤
      (K_add * K_mul * K8 * K9 * K5 * K4) * L ^ 60 * M ^ 16 * a ^ 28 * P :=
    ((hstep3.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hL5 hL4 (by positivity) (by positivity)) (by positivity))).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_left
      (hP_eq ▸ mul_le_mul hF1 hF2 (by positivity) hEB1_nn) (by positivity))
  have ha8_48 : a8 ^ 48 ≤ (K_add * K_mul * K8 * K9 * K5 * K4) * L ^ 60 * M ^ 16 * a ^ 28 :=
    le_of_mul_le_mul_right hstep4 hP_pos
  have ha_48 : a ^ 48 ≤
      (C_ref ^ 48 * (K_add * K_mul * K8 * K9 * K5 * K4)) * L ^ 636 * M ^ 16 * a ^ 28 := by
    have hpow : a ^ 48 ≤ C_ref ^ 48 * L ^ 576 * a8 ^ 48 :=
      (pow_le_pow_left₀ ha_pos.le ha_le 48).trans_eq (by ring)
    exact hpow.trans ((mul_le_mul_of_nonneg_left ha8_48 (by positivity)).trans_eq (by ring))
  have ha_20 : a ^ 20 ≤ (C_ref ^ 48 * (K_add * K_mul * K8 * K9 * K5 * K4)) * L ^ 636 * M ^ 16 :=
    le_of_mul_le_mul_right
      (by simpa [show a ^ 20 * a ^ 28 = a ^ 48 by ring] using ha_48) (pow_pos ha_pos 28)
  have hL4 : L ^ 636 ≤ 16 * L ^ 640 := by
    have h1 : (1 : ℝ) ≤ (2 * L) ^ 4 := one_le_pow₀ (by linarith)
    calc L ^ 636 = L ^ 636 * 1 := (mul_one _).symm
      _ ≤ L ^ 636 * (2 * L) ^ 4 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 16 * L ^ 640 := by ring
  have hLmul := mul_le_mul_of_nonneg_left hL4
    (by positivity : 0 ≤ C_ref ^ 48 * (K_add * K_mul * K8 * K9 * K5 * K4))
  exact (ha_20.trans (mul_le_mul_of_nonneg_right hLmul (by positivity))).trans_eq (by ring)

end Helpers

/-! ### 2. Unified Parameterized Core Proof of Theorem 2 -/

section CoreTheorem

private lemma exists_prop1_param.{u} (useSub : Bool) :
    ∃ K : ℝ, 0 < K ∧ ∀ (F : Type u) [Field F] [DecidableEq F] (X : Finset F),
      ∃ B ⊆ X, ∃ ℱ ⊆ B - B, ∃ ℰ ⊆ X - ℱ, ∃ ν μ : ℝ,
        (5 / 6 : ℝ) * (#X : ℝ) ≤ (#B : ℝ) ∧ 1 ≤ ν ∧
        (#ℱ : ℝ) * ν ^ (4 / 3 : ℝ) ≤ addMomentEnergy B B (4 / 3) ∧
        1 ≤ μ ∧ (#ℰ : ℝ) * μ ^ 2 ≤ addMomentEnergy X ℱ 2 ∧
        (#X : ℝ) ^ 24 * (addMomentEnergy B B (4 / 3)) ^ 3 ≤
          K * (logFactor #X) ^ 19 * (#(addOpSet useSub X) : ℝ) ^ 8 *
            (addMomentEnergy X X 4) ^ 2 * addMomentEnergy X ℰ 4 * μ ^ 4 * ν ^ 4 := by
  cases useSub
  · obtain ⟨K, hK, h⟩ := exists_subset_rss_additive_sum.{u}
    refine ⟨K, hK, fun F _ _ X ↦ ?_⟩
    obtain ⟨B, hB, ℱ, hℱ, ℰ, hℰ, ν, μ, h1, h2, _, _, h5, h6, _, _, h9, h10⟩ := h F X
    exact ⟨B, hB, ℱ, hℱ, ℰ, hℰ, ν, μ, h1, h2, h5, h6, h9, h10⟩
  · obtain ⟨K, hK, h⟩ := exists_subset_rss_additive_sub.{u}
    refine ⟨K, hK, fun F _ _ X ↦ ?_⟩
    obtain ⟨B, hB, ℱ, hℱ, ℰ, hℰ, ν, μ, h1, h2, _, _, h5, h6, _, _, h9, h10⟩ := h F X
    exact ⟨B, hB, ℱ, hℱ, ℰ, hℰ, ν, μ, h1, h2, h5, h6, h9, h10⟩

private lemma exists_prop2_param.{u} (useDiv : Bool) :
    ∃ K : ℝ, 0 < K ∧ ∀ (F : Type u) [Field F] [DecidableEq F] (X : Finset F),
      ∃ B ⊆ X, ∃ ℱ ⊆ fieldDivSet B B, ∃ ℰ ⊆ fieldDivSet X ℱ, ∃ ν μ : ℝ,
        (0 : F) ∉ ℱ ∧ (0 : F) ∉ ℰ ∧ ((X.erase 0).Nonempty → (0 : F) ∉ B) ∧
        (#X : ℝ) / 2 ≤ (#B : ℝ) ∧ 1 ≤ ν ∧
        (#ℱ : ℝ) * ν ^ (4 / 3 : ℝ) ≤ fieldMulMomentEnergy B B (4 / 3) ∧
        1 ≤ μ ∧ (#ℰ : ℝ) * μ ^ 2 ≤ fieldMulMomentEnergy X ℱ 2 ∧
        (#X : ℝ) ^ 24 * (fieldMulMomentEnergy B B (4 / 3)) ^ 3 ≤
          K * (logFactor #X) ^ 19 * (#(mulOpSet useDiv X) : ℝ) ^ 8 *
            (fieldMulMomentEnergy X X 4) ^ 2 * fieldMulMomentEnergy X ℰ 4 * μ ^ 4 * ν ^ 4 := by
  cases useDiv
  · obtain ⟨K, hK, h⟩ := exists_subset_rss_field_mul.{u}
    refine ⟨K, hK, fun F _ _ X ↦ ?_⟩
    obtain ⟨B, hB, ℱ, hℱ, ℰ, hℰ, ν, μ, h1, h2, h3, h4, h5, _, _, h8, h9, _, _, h12, h13⟩ := h F X
    exact ⟨B, hB, ℱ, hℱ, ℰ, hℰ, ν, μ, h1, h2, h3, h4, h5, h8, h9, h12, h13⟩
  · obtain ⟨K, hK, h⟩ := exists_subset_rss_field_div.{u}
    refine ⟨K, hK, fun F _ _ X ↦ ?_⟩
    obtain ⟨B, hB, ℱ, hℱ, ℰ, hℰ, ν, μ, h1, h2, h3, h4, h5, _, _, h8, h9, _, _, h12, h13⟩ := h F X
    exact ⟨B, hB, ℱ, hℱ, ℰ, hℰ, ν, μ, h1, h2, h3, h4, h5, h8, h9, h12, h13⟩

private lemma lemma8_lift {F : Type*} [Field F] [DecidableEq F] {A A₆ A₇ A₈ ℰ₁ : Finset F}
    {K₈ L : ℝ} (hK₈ : 0 < K₈) (hA₈₇ : A₈ ⊆ A₇) (hA₆A : A₆ ⊆ A) (hL₆ : logFactor #A₆ ≤ L)
    (hbd : fieldMulMomentEnergy A₇ A₇ 4 * addMomentEnergy A₈ ℰ₁ 4 ≤
      K₈ * (logFactor #A₆) ^ 6 * (#A₆ : ℝ) ^ 7 * (#ℰ₁ : ℝ) ^ 2) :
    fieldMulMomentEnergy A₈ A₈ 4 * addMomentEnergy A₈ ℰ₁ 4 ≤
      K₈ * L ^ 6 * (#A : ℝ) ^ 7 * (#ℰ₁ : ℝ) ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_right
    (fieldMulMomentEnergy_mono (k := (4 : ℝ)) hA₈₇ hA₈₇ (by norm_num))
    (addMomentEnergy_nonneg A₈ ℰ₁ 4)
  have hLpow : (logFactor #A₆) ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ (logFactor_pos _).le hL₆ 6
  have hApow : (#A₆ : ℝ) ^ 7 ≤ (#A : ℝ) ^ 7 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card hA₆A)) 7
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hLpow hK₈.le) hApow
    (pow_nonneg (Nat.cast_nonneg _) 7)
    (mul_nonneg hK₈.le (pow_nonneg ((logFactor_pos _).le.trans hL₆) 6))
  exact (h1.trans hbd).trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))

private lemma lemma9_lift {F : Type*} [Field F] [DecidableEq F] {A A₄ A₅ A₆ A₈ ℰ₂ : Finset F}
    {K₉ L : ℝ} (hK₉ : 0 < K₉) (hA₈₆ : A₈ ⊆ A₆) (hA₆₅ : A₆ ⊆ A₅) (hA₄A : A₄ ⊆ A)
    (hL₄ : logFactor #A₄ ≤ L)
    (hbd : addMomentEnergy A₅ A₅ 4 * fieldMulMomentEnergy A₆ ℰ₂ 4 ≤
      K₉ * (logFactor #A₄) ^ 6 * (#A₄ : ℝ) ^ 7 * (#ℰ₂ : ℝ) ^ 2) :
    addMomentEnergy A₈ A₈ 4 * fieldMulMomentEnergy A₈ ℰ₂ 4 ≤
      K₉ * L ^ 6 * (#A : ℝ) ^ 7 * (#ℰ₂ : ℝ) ^ 2 := by
  have h1 := mul_le_mul
    (addMomentEnergy_mono (k := (4 : ℝ)) (hA₈₆.trans hA₆₅) (hA₈₆.trans hA₆₅) (by norm_num))
    (fieldMulMomentEnergy_mono (k := (4 : ℝ)) hA₈₆ (Subset.rfl : ℰ₂ ⊆ ℰ₂) (by norm_num))
    (fieldMulMomentEnergy_nonneg _ _ _) (addMomentEnergy_nonneg _ _ _)
  have hLpow : (logFactor #A₄) ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ (logFactor_pos _).le hL₄ 6
  have hApow : (#A₄ : ℝ) ^ 7 ≤ (#A : ℝ) ^ 7 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card hA₄A)) 7
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hLpow hK₉.le) hApow
    (pow_nonneg (Nat.cast_nonneg _) 7)
    (mul_nonneg hK₉.le (pow_nonneg ((logFactor_pos _).le.trans hL₄) 6))
  exact (h1.trans hbd).trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))

private lemma lemma5_lift {F : Type*} [Field F] [DecidableEq F] {A A₂ A₃ A₄ A₈ ℱ₁ : Finset F}
    {K₅ L : ℝ} (hK₅ : 0 < K₅) (hA₈₄ : A₈ ⊆ A₄) (hA₄₃ : A₄ ⊆ A₃) (hA₂A : A₂ ⊆ A)
    (hL₂ : logFactor #A₂ ≤ L)
    (hbd : fieldMulMomentEnergy A₃ A₃ 4 * (addMomentEnergy A₄ ℱ₁ 2) ^ 2 ≤
      K₅ * (logFactor #A₂) ^ 5 * (#A₂ : ℝ) ^ 7 * (#ℱ₁ : ℝ) ^ 3) :
    fieldMulMomentEnergy A₈ A₈ 4 * (addMomentEnergy A₈ ℱ₁ 2) ^ 2 ≤
      K₅ * L ^ 5 * (#A : ℝ) ^ 7 * (#ℱ₁ : ℝ) ^ 3 := by
  have h1 := mul_le_mul
    (fieldMulMomentEnergy_mono (k := (4 : ℝ)) (hA₈₄.trans hA₄₃) (hA₈₄.trans hA₄₃) (by norm_num))
    (pow_le_pow_left₀ (addMomentEnergy_nonneg _ _ _)
      (addMomentEnergy_mono (k := (2 : ℝ)) hA₈₄ (Subset.rfl : ℱ₁ ⊆ ℱ₁) (by norm_num)) 2)
    (sq_nonneg _) (fieldMulMomentEnergy_nonneg _ _ _)
  have hLpow : (logFactor #A₂) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (logFactor_pos _).le hL₂ 5
  have hApow : (#A₂ : ℝ) ^ 7 ≤ (#A : ℝ) ^ 7 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card hA₂A)) 7
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hLpow hK₅.le) hApow
    (pow_nonneg (Nat.cast_nonneg _) 7)
    (mul_nonneg hK₅.le (pow_nonneg ((logFactor_pos _).le.trans hL₂) 5))
  exact (h1.trans hbd).trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg (Nat.cast_nonneg _) 3))

private lemma lemma4_lift {F : Type*} [Field F] [DecidableEq F] {A A₁ A₂ A₈ ℱ₂ : Finset F}
    {K₄ L : ℝ} (hA₈₂ : A₈ ⊆ A₂) (hA₂₁ : A₂ ⊆ A₁)
    (hbd : addMomentEnergy A₁ A₁ 4 * (fieldMulMomentEnergy A₂ ℱ₂ 2) ^ 2 ≤
      K₄ * L ^ 5 * (#A : ℝ) ^ 7 * (#ℱ₂ : ℝ) ^ 3) :
    addMomentEnergy A₈ A₈ 4 * (fieldMulMomentEnergy A₈ ℱ₂ 2) ^ 2 ≤
      K₄ * L ^ 5 * (#A : ℝ) ^ 7 * (#ℱ₂ : ℝ) ^ 3 :=
  (mul_le_mul
    (addMomentEnergy_mono (k := (4 : ℝ)) (hA₈₂.trans hA₂₁) (hA₈₂.trans hA₂₁) (by norm_num))
    (pow_le_pow_left₀ (fieldMulMomentEnergy_nonneg _ _ _)
      (fieldMulMomentEnergy_mono (k := (2 : ℝ)) hA₈₂ (Subset.rfl : ℱ₂ ⊆ ℱ₂) (by norm_num)) 2)
    (sq_nonneg _) (addMomentEnergy_nonneg _ _ _)).trans hbd

private lemma prop1_lift {F : Type*} [Field F] [DecidableEq F] (useSub : Bool)
    {A₈ B₁ ℰ₁ : Finset F} {K_add L M ν₁ μ₁ : ℝ} (hK_add : 0 < K_add)
    (hL₈ : logFactor #A₈ ≤ L) (hM₈ : (#(addOpSet useSub A₈) : ℝ) ≤ M)
    (hμ₁ : 0 ≤ μ₁) (hν₁ : 0 ≤ ν₁)
    (hbd : (#A₈ : ℝ) ^ 24 * (addMomentEnergy B₁ B₁ (4 / 3)) ^ 3 ≤
      K_add * (logFactor #A₈) ^ 19 * (#(addOpSet useSub A₈) : ℝ) ^ 8 *
        (addMomentEnergy A₈ A₈ 4) ^ 2 * addMomentEnergy A₈ ℰ₁ 4 * μ₁ ^ 4 * ν₁ ^ 4) :
    (#A₈ : ℝ) ^ 24 * (addMomentEnergy B₁ B₁ (4 / 3)) ^ 3 ≤
      K_add * L ^ 19 * M ^ 8 * (addMomentEnergy A₈ A₈ 4) ^ 2 *
        addMomentEnergy A₈ ℰ₁ 4 * μ₁ ^ 4 * ν₁ ^ 4 := by
  have h1 : K_add * (logFactor #A₈) ^ 19 * (#(addOpSet useSub A₈) : ℝ) ^ 8 ≤
      K_add * L ^ 19 * M ^ 8 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (logFactor_pos _).le hL₈ 19) hK_add.le)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hM₈ 8) (pow_nonneg (Nat.cast_nonneg _) 8)
      (mul_nonneg hK_add.le (pow_nonneg ((logFactor_pos _).le.trans hL₈) 19))
  have hE : 0 ≤ (addMomentEnergy A₈ A₈ 4) ^ 2 * addMomentEnergy A₈ ℰ₁ 4 * μ₁ ^ 4 * ν₁ ^ 4 :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (addMomentEnergy_nonneg _ _ _))
      (pow_nonneg hμ₁ 4)) (pow_nonneg hν₁ 4)
  exact (hbd.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_right h1 hE).trans_eq (by ring))

private lemma prop2_lift {F : Type*} [Field F] [DecidableEq F] (useDiv : Bool)
    {A₈ B₂ ℰ₂ : Finset F} {K_mul L M ν₂ μ₂ : ℝ} (hK_mul : 0 < K_mul)
    (hL₈ : logFactor #A₈ ≤ L) (hM₈ : (#(mulOpSet useDiv A₈) : ℝ) ≤ M)
    (hμ₂ : 0 ≤ μ₂) (hν₂ : 0 ≤ ν₂)
    (hbd : (#A₈ : ℝ) ^ 24 * (fieldMulMomentEnergy B₂ B₂ (4 / 3)) ^ 3 ≤
      K_mul * (logFactor #A₈) ^ 19 * (#(mulOpSet useDiv A₈) : ℝ) ^ 8 *
        (fieldMulMomentEnergy A₈ A₈ 4) ^ 2 * fieldMulMomentEnergy A₈ ℰ₂ 4 * μ₂ ^ 4 * ν₂ ^ 4) :
    (#A₈ : ℝ) ^ 24 * (fieldMulMomentEnergy B₂ B₂ (4 / 3)) ^ 3 ≤
      K_mul * L ^ 19 * M ^ 8 * (fieldMulMomentEnergy A₈ A₈ 4) ^ 2 *
        fieldMulMomentEnergy A₈ ℰ₂ 4 * μ₂ ^ 4 * ν₂ ^ 4 := by
  have h1 : K_mul * (logFactor #A₈) ^ 19 * (#(mulOpSet useDiv A₈) : ℝ) ^ 8 ≤
      K_mul * L ^ 19 * M ^ 8 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (logFactor_pos _).le hL₈ 19) hK_mul.le)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hM₈ 8) (pow_nonneg (Nat.cast_nonneg _) 8)
      (mul_nonneg hK_mul.le (pow_nonneg ((logFactor_pos _).le.trans hL₈) 19))
  have hE : 0 ≤ (fieldMulMomentEnergy A₈ A₈ 4) ^ 2 * fieldMulMomentEnergy A₈ ℰ₂ 4 *
      μ₂ ^ 4 * ν₂ ^ 4 :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (fieldMulMomentEnergy_nonneg _ _ _))
      (pow_nonneg hμ₂ 4)) (pow_nonneg hν₂ 4)
  exact (hbd.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_right h1 hE).trans_eq (by ring))

private lemma mul_three_div_cancel_a {x y z a M : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (hx : x ≤ M ^ 2 / a) (hy : y ≤ a) (hz : z ≤ 2 * M ^ 2 / a) :
    x * y * z ≤ 2 * M ^ 4 / a := by
  have hm := mul_le_mul (mul_le_mul hx hy hy0 (by positivity)) hz hz0 (by positivity)
  refine hm.trans_eq ?_
  field_simp [ha.ne']

private lemma mul_three_div_cancel_a' {x y z a M : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (hx : x ≤ 2 * M ^ 2 / a) (hy : y ≤ a) (hz : z ≤ M ^ 2 / a) :
    x * y * z ≤ 2 * M ^ 4 / a := by
  have hm := mul_le_mul (mul_le_mul hx hy hy0 (by positivity)) hz hz0 (by positivity)
  refine hm.trans_eq ?_
  field_simp [ha.ne']

private lemma pow10_mul_div_sq {x y a M : ℝ} (ha : 0 < a) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ a) (hy : y ≤ 4 * M ^ 3 / a ^ 2) :
    x ^ 10 * y ≤ 4 * a ^ 8 * M ^ 3 := by
  have hm := mul_le_mul (pow_le_pow_left₀ hx0 hx 10) hy hy0 (by positivity)
  refine hm.trans_eq ?_
  field_simp [ha.ne']

private lemma pow10_mul_div_sq_one {x y a M : ℝ} (ha : 0 < a) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ a) (hy : y ≤ M ^ 3 / a ^ 2) :
    x ^ 10 * y ≤ a ^ 8 * M ^ 3 := by
  have hm := mul_le_mul (pow_le_pow_left₀ hx0 hx 10) hy hy0 (by positivity)
  refine hm.trans_eq ?_
  field_simp [ha.ne']

private lemma sumProduct_five_fourths_core.{u} (useSub useDiv : Bool)
    {C_p : ℝ} (hCp : 0 < C_p) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p] (A : Finset F),
        (p ≠ 0 → (#A : ℝ) ≤ C_p * (p : ℝ) ^ (1 / 2 : ℝ)) →
        c * (#A : ℝ) ^ (5 / 4 : ℝ) / (logFactor #A) ^ 40 ≤
          max (#(addOpSet useSub A) : ℝ) (#(mulOpSet useDiv A) : ℝ) := by
  obtain ⟨c₄, hc₄, K₄_fn, hK₄_fn, hL4⟩ := exists_subsets_add_mul_sq_momentEnergy_charP.{u}
  obtain ⟨c₅, hc₅, K₅_fn, hK₅_fn, hL5⟩ := exists_subsets_mul_add_sq_momentEnergy_charP.{u}
  obtain ⟨c₉, K₉, hc₉, hK₉, hL9⟩ :=
    exists_subsets_add_mul_momentEnergy_charP.{u} (C₀ := 1) zero_le_one
  obtain ⟨c₈, K₈, hc₈, hK₈, hL8⟩ :=
    exists_subsets_mul_add_momentEnergy_charP.{u} (C₀ := 1) zero_le_one
  obtain ⟨K_add, hK_add, hProp1⟩ := exists_prop1_param.{u} useSub
  obtain ⟨K_mul, hK_mul, hProp2⟩ := exists_prop2_param.{u} useDiv
  let K₄ := K₄_fn 1; have hK₄ : 0 < K₄ := hK₄_fn 1 zero_le_one
  let K₅ := K₅_fn 1; have hK₅ : 0 < K₅ := hK₅_fn 1 zero_le_one
  let C_ref : ℝ := 16 * c₄ * c₅ * c₉ * c₈; have hC_ref : 0 < C_ref := by positivity
  let C_thresh : ℝ := max (4 * C_ref) (4 * 2 ^ 12); have hC_thresh : 0 < C_thresh := by positivity
  let c_small : ℝ := ((C_thresh * 2 ^ 148) ^ (1 / 4 : ℝ))⁻¹
  let c_p4 : ℝ := (1 / 2 : ℝ) ^ 40 * (2 * C_p)⁻¹
  let c_p3 : ℝ := (1 / 2 : ℝ) ^ 40 * (2 * C_p ^ 4)⁻¹
  let K_main : ℝ := 16 * C_ref ^ 48 * (K_add * K_mul * K₈ * K₉ * K₅ * K₄)
  have hK_main : 0 < K_main := by positivity
  let c_main : ℝ := (K_main ^ (1 / 16 : ℝ))⁻¹
  let c : ℝ := min c_small (min c_p4 (min c_p3 c_main))
  refine ⟨c, by positivity, fun F _ _ p _ A hp_cap ↦ ?_⟩
  let M : ℝ := max (#(addOpSet useSub A) : ℝ) (#(mulOpSet useDiv A) : ℝ)
  let L : ℝ := logFactor #A
  have hL_ge : (1 / 2 : ℝ) ≤ L := half_le_logFactor #A
  have hL_pos : 0 < L := logFactor_pos #A
  have hM_nn : 0 ≤ M := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp only [card_empty, CharP.cast_eq_zero,
      Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0), mul_zero, zero_div]
    exact hM_nn
  have hA_le_M : (#A : ℝ) ≤ M :=
    (Nat.cast_le.mpr (card_le_card_addOpSet useSub hAne)).trans (le_max_left _ _)
  have hscale : ∀ {c' : ℝ}, c ≤ c' → c' * (#A : ℝ) ^ (5 / 4 : ℝ) / L ^ 40 ≤ M →
      c * (#A : ℝ) ^ (5 / 4 : ℝ) / L ^ 40 ≤ M := fun hcc' hbd ↦
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcc' (by positivity))
      (by positivity)).trans hbd
  by_cases hSmall : (#A : ℝ) ≤ C_thresh * L ^ 12
  · have hA5 : (#A : ℝ) ^ 5 ≤ (C_thresh * 2 ^ 148) * (L ^ 40 * M) ^ 4 := by
      have hL148 : (1 : ℝ) ≤ 2 ^ 148 * L ^ 148 := by
        simpa [mul_pow] using one_le_pow₀ (n := 148) (by linarith : (1 : ℝ) ≤ 2 * L)
      have hL12 : L ^ 12 ≤ 2 ^ 148 * L ^ 160 :=
        ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hL148 (by positivity))).trans_eq
          (by ring)
      calc (#A : ℝ) ^ 5 = (#A : ℝ) * (#A : ℝ) ^ 4 := by ring
        _ ≤ (C_thresh * L ^ 12) * M ^ 4 :=
              mul_le_mul hSmall (pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le_M 4)
                (by positivity) (by positivity)
        _ ≤ (C_thresh * (2 ^ 148 * L ^ 160)) * M ^ 4 := by gcongr
        _ = (C_thresh * 2 ^ 148) * (L ^ 40 * M) ^ 4 := by ring
    have hpow4 : (c_small * (#A : ℝ) ^ (5 / 4 : ℝ)) ^ 4 ≤ (L ^ 40 * M) ^ 4 := by
      rw [mul_pow, ← rpow_natCast ((#A : ℝ) ^ (5 / 4 : ℝ)) 4, ← rpow_mul (Nat.cast_nonneg _),
        show (5 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, rpow_natCast,
        show c_small ^ 4 = (C_thresh * 2 ^ 148)⁻¹ by
          dsimp [c_small]
          rw [inv_pow, ← rpow_natCast ((C_thresh * 2 ^ 148) ^ (1 / 4 : ℝ)) 4,
            ← rpow_mul (by positivity)]
          norm_num]
      exact (mul_le_mul_of_nonneg_left hA5 (by positivity)).trans_eq
        (by field_simp [(by positivity : 0 < C_thresh * 2 ^ 148).ne'])
    exact hscale (min_le_left _ _) ((div_le_iff₀ (pow_pos hL_pos 40)).mpr
      ((le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow4).trans_eq (mul_comm _ _)))
  · push Not at hSmall
    have hA_gt4 : (4 : ℝ) < (#A : ℝ) := by
      have h2 : (4 * 2 ^ 12 : ℝ) * (1 / 2 : ℝ) ^ 12 ≤ C_thresh * L ^ 12 :=
        mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by norm_num) hL_ge 12)
          (by positivity) hC_thresh.le
      linarith [show (4 : ℝ) = (4 * 2 ^ 12) * (1 / 2 : ℝ) ^ 12 by norm_num]
    have hA_ge2 : 2 ≤ #A := by
      by_contra hlt; have : (#A : ℝ) ≤ 1 := by exact_mod_cast (by omega : #A ≤ 1)
      linarith
    have hA_ge1 : (1 : ℝ) ≤ (#A : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hA_pos : (0 : ℝ) < (#A : ℝ) := by linarith
    have hA_gt_ref : 4 * C_ref * L ^ 12 < (#A : ℝ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hSmall
    have hAne0 : A ≠ {0} := fun h ↦ by rw [h, card_singleton] at hA_ge2; omega
    -- Section 4.1: four-stage refinement A ⊇ A₁ ⊇ A₂ ⊇ A₃ ⊇ A₄ ⊇ A₅ ⊇ A₆ ⊇ A₇ ⊇ A₈
    obtain ⟨A₂, A₁, hA₂₁, hA₁A, h0A₂, hA₁_lo, hA₂_lo, hL4_bd⟩ := hL4 F p A hAne0
    obtain ⟨A₄, A₃, hA₄₃, hA₃₂, hA₃_lo, hA₄_lo, hL5_bd⟩ := hL5 F p A₂
    have hA₂A : A₂ ⊆ A := hA₂₁.trans hA₁A
    have hA₄₂ : A₄ ⊆ A₂ := hA₄₃.trans hA₃₂
    have hA₄A : A₄ ⊆ A := hA₄₂.trans hA₂A
    have h0A₄ : (0 : F) ∉ A₄ := fun h ↦ h0A₂ (hA₄₂ h)
    obtain ⟨A₆, A₅, hA₆₅, hA₅₄, hA₅_lo, hA₆_lo, hL9_bd⟩ :=
      hL9 F p A₄ fun h ↦ h0A₄ (h ▸ mem_singleton_self 0)
    obtain ⟨A₈, A₇, hA₈₇, hA₇₆, hA₇_lo, hA₈_lo, hL8_bd⟩ := hL8 F p A₆
    have hA₆₄ : A₆ ⊆ A₄ := hA₆₅.trans hA₅₄
    have hA₆A : A₆ ⊆ A := hA₆₄.trans hA₄A
    have hA₈₆ : A₈ ⊆ A₆ := hA₈₇.trans hA₇₆
    have hA₈₄ : A₈ ⊆ A₄ := hA₈₆.trans hA₆₄
    have hA₈₂ : A₈ ⊆ A₂ := hA₈₄.trans hA₄₂
    have hA₈A : A₈ ⊆ A := hA₈₂.trans hA₂A
    have hA₂_sz := refinement_step_card hc₄ hL_pos le_rfl (Nat.cast_nonneg _) hA₁_lo hA₂_lo
    have hA₄_sz := refinement_step_card hc₅ (logFactor_pos _) (logFactor_mono (card_le_card hA₂A))
      (Nat.cast_nonneg _) hA₃_lo hA₄_lo
    have hA₆_sz := refinement_step_card hc₉ (logFactor_pos _) (logFactor_mono (card_le_card hA₄A))
      (Nat.cast_nonneg _) hA₅_lo hA₆_lo
    have hA₈_sz := refinement_step_card hc₈ (logFactor_pos _) (logFactor_mono (card_le_card hA₆A))
      (Nat.cast_nonneg _) hA₇_lo hA₈_lo
    have hA₈_size : (#A : ℝ) / (C_ref * L ^ 12) ≤ (#A₈ : ℝ) := by
      have h2 : (#A : ℝ) / (4 * c₄ * c₅ * L ^ 6) ≤ (#A₄ : ℝ) :=
        ((div_le_div_of_nonneg_right hA₂_sz (by positivity)).trans hA₄_sz).trans_eq' (by ring)
      have h3 : (#A : ℝ) / (8 * c₄ * c₅ * c₉ * L ^ 9) ≤ (#A₆ : ℝ) :=
        ((div_le_div_of_nonneg_right h2 (by positivity)).trans hA₆_sz).trans_eq' (by ring)
      exact ((div_le_div_of_nonneg_right h3 (by positivity)).trans hA₈_sz).trans_eq'
        (by dsimp [C_ref]; ring)
    have hA_le_A₈ : (#A : ℝ) ≤ C_ref * L ^ 12 * (#A₈ : ℝ) := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at hA₈_size
    have hA₈_gt4 : (4 : ℝ) < (#A₈ : ℝ) :=
      lt_of_lt_of_le ((lt_div_iff₀ (by positivity)).mpr (by linarith)) hA₈_size
    have h0A₈ : (0 : F) ∉ A₈ := fun h ↦ h0A₂ (hA₈₂ h)
    have hA₈_er_ne : (A₈.erase 0).Nonempty := by
      rw [erase_eq_of_notMem h0A₈]; exact card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (by linarith))
    -- Apply Propositions 1 and 2 to A₈
    obtain ⟨B₁, hB₁A₈, ℱ₁, hℱ₁B₁, ℰ₁, hℰ₁A₈, ν₁, μ₁, hB₁_lo, h1ν₁, hℱ₁_bd, h1μ₁, hℰ₁_bd,
      hP1_raw⟩ := hProp1 F A₈
    obtain ⟨B₂, hB₂A₈, ℱ₂, hℱ₂B₂, ℰ₂, hℰ₂A₈, ν₂, μ₂, _, _, h0B₂_fn, hB₂_lo, h1ν₂,
      hℱ₂_bd, h1μ₂, hℰ₂_bd, hP2_raw⟩ := hProp2 F A₈
    have h0B₂ : (0 : F) ∉ B₂ := h0B₂_fn hA₈_er_ne
    have hB₁_ne : B₁.Nonempty := card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (by linarith))
    have hB₂_ne : B₂.Nonempty := card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (by linarith))
    -- Plünnecke–Ruzsa cardinality bounds for Section 4.3 p-constraints
    have hSadd_le_M : (#(addOpSet useSub A) : ℝ) ≤ M := le_max_left _ _
    have hSmul_le_M : (#(mulOpSet useDiv A) : ℝ) ≤ M := le_max_right _ _
    have hAsubA_le : (#(A - A) : ℝ) ≤ M ^ 2 / (#A : ℝ) :=
      (card_sub_self_le useSub hAne).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hSadd_le_M 2) hA_pos.le)
    have hℱ₁_le : (#ℱ₁ : ℝ) ≤ M ^ 2 / (#A : ℝ) :=
      (Nat.cast_le.mpr (card_le_card (hℱ₁B₁.trans (sub_subset_sub (hB₁A₈.trans hA₈A)
        (hB₁A₈.trans hA₈A))))).trans hAsubA_le
    have hℰ₁_le : (#ℰ₁ : ℝ) ≤ M ^ 3 / (#A : ℝ) ^ 2 :=
      (card_sub_sub_le useSub hAne (hℰ₁A₈.trans (sub_subset_sub hA₈A
        (hℱ₁B₁.trans (sub_subset_sub (hB₁A₈.trans hA₈A) (hB₁A₈.trans hA₈A)))))).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hSadd_le_M 3)
          (by positivity))
    have hA₂div_le : (#(fieldDivSet A₂ A₂) : ℝ) ≤ 2 * M ^ 2 / (#A : ℝ) :=
      (card_fieldDivSet_subset_zero_notMem_le useDiv hA_ge2 hA₂A h0A₂).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hSmul_le_M 2) (by norm_num)) hA_pos.le)
    have hℱ₂_le : (#ℱ₂ : ℝ) ≤ 2 * M ^ 2 / (#A : ℝ) :=
      (Nat.cast_le.mpr (card_le_card (hℱ₂B₂.trans (fieldDivSet_mono (hB₂A₈.trans hA₈₂)
        (hB₂A₈.trans hA₈₂))))).trans hA₂div_le
    have hℰ₂_le : (#ℰ₂ : ℝ) ≤ 4 * M ^ 3 / (#A : ℝ) ^ 2 :=
      (card_fieldDivSet_iter_le useDiv hA_ge2 hA₈A (hB₂A₈.trans hA₈A) h0A₈ h0B₂ hℱ₂B₂
        hℰ₂A₈).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hSmul_le_M 3) (by norm_num)) (by positivity))
    have hp_sq_lo : p ≠ 0 → (#A : ℝ) ^ 2 / C_p ^ 2 ≤ (p : ℝ) := fun hp0 ↦ by
      have hsq : (#A : ℝ) ^ 2 ≤ C_p ^ 2 * (p : ℝ) := by
        calc (#A : ℝ) ^ 2 ≤ (C_p * (p : ℝ) ^ (1 / 2 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hp_cap hp0) 2
          _ = C_p ^ 2 * (p : ℝ) := by
              rw [mul_pow, ← rpow_natCast ((p : ℝ) ^ (1 / 2 : ℝ)) 2,
                ← rpow_mul (Nat.cast_nonneg p)]
              norm_num
      rwa [div_le_iff₀ (sq_pos_of_pos hCp), mul_comm]
    -- Section 4.3: Check the four p-constraints
    by_cases hp1 : p ≠ 0 → (#A₆ : ℝ) ^ 10 * (#ℰ₁ : ℝ) ≤ 1 ^ 3 * (p : ℝ) ^ 6
    · by_cases hp2 : p ≠ 0 → (#A₄ : ℝ) ^ 10 * (#ℰ₂ : ℝ) ≤ 1 ^ 3 * (p : ℝ) ^ 6
      · by_cases hp3 : p ≠ 0 → (#ℱ₂ : ℝ) * (#A : ℝ) * (#(A - A) : ℝ) ≤ 1 * (p : ℝ) ^ 2
        · by_cases hp4 : p ≠ 0 →
              (#ℱ₁ : ℝ) * (#A₂ : ℝ) * (#(fieldDivSet A₂ A₂) : ℝ) ≤ 1 * (p : ℝ) ^ 2
          · -- All four p-constraints hold: Section 4.2 calculation
            have hL8_use := lemma8_lift hK₈ hA₈₇ hA₆A (logFactor_mono (card_le_card hA₆A))
              (hL8_bd ℰ₁ hp1)
            have hL9_use := lemma9_lift hK₉ hA₈₆ hA₆₅ hA₄A (logFactor_mono (card_le_card hA₄A))
              (hL9_bd ℰ₂ hp2)
            have hL5_use := lemma5_lift hK₅ hA₈₄ hA₄₃ hA₂A (logFactor_mono (card_le_card hA₂A))
              (hL5_bd 1 zero_le_one ℱ₁ hp4)
            have hL4_use := lemma4_lift hA₈₂ hA₂₁ (hL4_bd 1 zero_le_one ℱ₂ hp3)
            have hP1 := prop1_lift useSub hK_add (logFactor_mono (card_le_card hA₈A))
              ((Nat.cast_le.mpr (card_le_card (addOpSet_mono useSub hA₈A))).trans hSadd_le_M)
              (by linarith) (by linarith) hP1_raw
            have hP2 := prop2_lift useDiv hK_mul (logFactor_mono (card_le_card hA₈A))
              ((Nat.cast_le.mpr (card_le_card (mulOpSet_mono useDiv hA₈A))).trans hSmul_le_M)
              (by linarith) (by linarith) hP2_raw
            have hF1_cube : (#ℱ₁ : ℝ) ^ 3 * ν₁ ^ 4 ≤ (addMomentEnergy B₁ B₁ (4 / 3)) ^ 3 := by
              have h := pow_le_pow_left₀
                (mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (by linarith) _)) hℱ₁_bd 3
              rwa [mul_pow, rpow_four_thirds_cube (by linarith)] at h
            have hF2_cube : (#ℱ₂ : ℝ) ^ 3 * ν₂ ^ 4 ≤ (fieldMulMomentEnergy B₂ B₂ (4 / 3)) ^ 3 := by
              have h := pow_le_pow_left₀
                (mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (by linarith) _)) hℱ₂_bd 3
              rwa [mul_pow, rpow_four_thirds_cube (by linarith)] at h
            have hE1_sq : (#ℰ₁ : ℝ) ^ 2 * μ₁ ^ 4 ≤ (addMomentEnergy A₈ ℱ₁ 2) ^ 2 := by
              have h := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hℰ₁_bd 2
              rwa [mul_pow, ← pow_mul] at h
            have hE2_sq : (#ℰ₂ : ℝ) ^ 2 * μ₂ ^ 4 ≤ (fieldMulMomentEnergy A₈ ℱ₂ 2) ^ 2 := by
              have h := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hℰ₂_bd 2
              rwa [mul_pow, ← pow_mul] at h
            have hP_pos : 0 < (addMomentEnergy B₁ B₁ (4 / 3)) ^ 3 *
                (fieldMulMomentEnergy B₂ B₂ (4 / 3)) ^ 3 :=
              mul_pos (pow_pos (addMomentEnergy_pos hB₁_ne hB₁_ne _) 3)
                (pow_pos (fieldMulMomentEnergy_pos_of_nonempty hB₂_ne h0B₂ _) 3)
            have hA20 : (#A : ℝ) ^ 20 ≤ K_main * (L ^ 40 * M) ^ 16 :=
              main_energy_algebra hA_pos hL_ge hP_pos rfl (addMomentEnergy_nonneg _ _ _)
                (fieldMulMomentEnergy_nonneg _ _ _) (addMomentEnergy_nonneg _ _ _)
                (fieldMulMomentEnergy_nonneg _ _ _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                (by linarith) (by linarith) hK_add hK_mul hK₄ hK₅ hK₈ hK₉ hC_ref hA_le_A₈
                hF1_cube hF2_cube hE1_sq hE2_sq hP1 hP2 hL8_use hL9_use hL5_use hL4_use
            have hc_main_pow : c_main ^ 16 = K_main⁻¹ := by
              dsimp [c_main]
              rw [inv_pow, ← rpow_natCast (K_main ^ (1 / 16 : ℝ)) 16, ← rpow_mul hK_main.le]
              norm_num
            have hpow16 : (c_main * (#A : ℝ) ^ (5 / 4 : ℝ)) ^ 16 ≤ (L ^ 40 * M) ^ 16 := by
              rw [mul_pow, ← rpow_natCast ((#A : ℝ) ^ (5 / 4 : ℝ)) 16,
                ← rpow_mul (Nat.cast_nonneg _),
                show (5 / 4 : ℝ) * ((16 : ℕ) : ℝ) = ((20 : ℕ) : ℝ) by norm_num, rpow_natCast,
                hc_main_pow]
              exact (mul_le_mul_of_nonneg_left hA20 (inv_nonneg.mpr hK_main.le)).trans_eq
                (inv_mul_cancel_left₀ hK_main.ne' _)
            exact hscale ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
              ((div_le_iff₀ (pow_pos hL_pos 40)).mpr
                ((le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow16).trans_eq
                  (mul_comm _ _)))
          · push Not at hp4; obtain ⟨hp0, hgt⟩ := hp4
            have hA₂_le : (#A₂ : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr (card_le_card hA₂A)
            have hprod : (#ℱ₁ : ℝ) * (#A₂ : ℝ) * (#(fieldDivSet A₂ A₂) : ℝ) ≤
                2 * M ^ 4 / (#A : ℝ) :=
              mul_three_div_cancel_a hA_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                hℱ₁_le hA₂_le hA₂div_le
            exact hscale ((min_le_right _ _).trans (min_le_left _ _))
              (p_fail_sq_bound hA_pos hM_nn hL_ge hCp (hp_sq_lo hp0) hgt hprod)
        · push Not at hp3; obtain ⟨hp0, hgt⟩ := hp3
          have hprod : (#ℱ₂ : ℝ) * (#A : ℝ) * (#(A - A) : ℝ) ≤ 2 * M ^ 4 / (#A : ℝ) :=
            mul_three_div_cancel_a' hA_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              hℱ₂_le le_rfl hAsubA_le
          exact hscale ((min_le_right _ _).trans (min_le_left _ _))
            (p_fail_sq_bound hA_pos hM_nn hL_ge hCp (hp_sq_lo hp0) hgt hprod)
      · push Not at hp2; obtain ⟨hp0, hgt⟩ := hp2
        have hA₄_le : (#A₄ : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr (card_le_card hA₄A)
        have hprod : (#A₄ : ℝ) ^ 10 * (#ℰ₂ : ℝ) ≤ 4 * (#A : ℝ) ^ 8 * M ^ 3 :=
          pow10_mul_div_sq hA_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) hA₄_le hℰ₂_le
        exact hscale ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          (p_fail_sixth_bound hA_ge1 hM_nn hL_ge hCp (hp_sq_lo hp0) hgt hprod)
    · push Not at hp1; obtain ⟨hp0, hgt⟩ := hp1
      have hA₆_le : (#A₆ : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr (card_le_card hA₆A)
      have hle4 : (#A₆ : ℝ) ^ 10 * (#ℰ₁ : ℝ) ≤ 4 * (#A : ℝ) ^ 8 * M ^ 3 :=
        (pow10_mul_div_sq_one hA_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) hA₆_le hℰ₁_le).trans
          (by
            have h0 : 0 ≤ (#A : ℝ) ^ 8 * M ^ 3 :=
              mul_nonneg (pow_nonneg hA_pos.le 8) (pow_nonneg hM_nn 3)
            exact ((one_mul _).symm.trans_le
              (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 4) h0)).trans_eq
              (mul_assoc _ _ _).symm)
      exact hscale ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        (p_fail_sixth_bound hA_ge1 hM_nn hL_ge hCp (hp_sq_lo hp0) hgt hle4)

end CoreTheorem

/-! ### 3. Public Main Theorems (All Four Operator Variants and Specializations) -/

section PublicTheorems

/-- **Theorem 2 (``, sum-product variant)**: for any `C_p > 0`, there exists
`c > 0` such that over any field `F` of characteristic `p` and any finite `A ⊆ F` with
`|A| ≤ C_p * p ^ (1 / 2)` (when `p ≠ 0`),
`c * |A| ^ (5 / 4) / (logFactor |A|) ^ 40 ≤ max(|A + A|, |A * A|)`. -/
theorem exists_const_max_card_add_mul_ge_charP.{u} {C_p : ℝ} (hCp : 0 < C_p) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p] (A : Finset F),
        (p ≠ 0 → (#A : ℝ) ≤ C_p * (p : ℝ) ^ (1 / 2 : ℝ)) →
        c * (#A : ℝ) ^ (5 / 4 : ℝ) / (logFactor #A) ^ 40 ≤
          max (#(A + A) : ℝ) (#(A * A) : ℝ) := by
  simpa [addOpSet, mulOpSet] using sumProduct_five_fourths_core.{u} false false hCp

/-- **Theorem 2 (``, difference-product variant)**:
`c * |A| ^ (5 / 4) / (logFactor |A|) ^ 40 ≤ max(|A - A|, |A * A|)`. -/
theorem exists_const_max_card_sub_mul_ge_charP.{u} {C_p : ℝ} (hCp : 0 < C_p) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p] (A : Finset F),
        (p ≠ 0 → (#A : ℝ) ≤ C_p * (p : ℝ) ^ (1 / 2 : ℝ)) →
        c * (#A : ℝ) ^ (5 / 4 : ℝ) / (logFactor #A) ^ 40 ≤
          max (#(A - A) : ℝ) (#(A * A) : ℝ) := by
  simpa [addOpSet, mulOpSet] using sumProduct_five_fourths_core.{u} true false hCp

/-- **Theorem 2 (``, sum-ratio variant, zero-guarded)**:
`c * |A| ^ (5 / 4) / (logFactor |A|) ^ 40 ≤ max(|A + A|, |fieldDivSet A A|)`. -/
theorem exists_const_max_card_add_fieldDiv_ge_charP.{u} {C_p : ℝ} (hCp : 0 < C_p) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p] (A : Finset F),
        (p ≠ 0 → (#A : ℝ) ≤ C_p * (p : ℝ) ^ (1 / 2 : ℝ)) →
        c * (#A : ℝ) ^ (5 / 4 : ℝ) / (logFactor #A) ^ 40 ≤
          max (#(A + A) : ℝ) (#(fieldDivSet A A) : ℝ) := by
  simpa [addOpSet, mulOpSet] using sumProduct_five_fourths_core.{u} false true hCp

/-- **Theorem 2 (``, difference-ratio variant, zero-guarded)**:
`c * |A| ^ (5 / 4) / (logFactor |A|) ^ 40 ≤ max(|A - A|, |fieldDivSet A A|)`. -/
theorem exists_const_max_card_sub_fieldDiv_ge_charP.{u} {C_p : ℝ} (hCp : 0 < C_p) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p] (A : Finset F),
        (p ≠ 0 → (#A : ℝ) ≤ C_p * (p : ℝ) ^ (1 / 2 : ℝ)) →
        c * (#A : ℝ) ^ (5 / 4 : ℝ) / (logFactor #A) ^ 40 ≤
          max (#(A - A) : ℝ) (#(fieldDivSet A A) : ℝ) := by
  simpa [addOpSet, mulOpSet] using sumProduct_five_fourths_core.{u} true true hCp

/-- **Theorem 2 (sum-ratio corollary with pointwise `A / A`)** via
`card_fieldDivSet_le_card_div`. -/
theorem exists_const_max_card_add_div_ge_charP.{u} {C_p : ℝ} (hCp : 0 < C_p) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p] (A : Finset F),
        (p ≠ 0 → (#A : ℝ) ≤ C_p * (p : ℝ) ^ (1 / 2 : ℝ)) →
        c * (#A : ℝ) ^ (5 / 4 : ℝ) / (logFactor #A) ^ 40 ≤
          max (#(A + A) : ℝ) (#(A / A) : ℝ) := by
  obtain ⟨c, hc, h⟩ := exists_const_max_card_add_fieldDiv_ge_charP.{u} hCp
  exact ⟨c, hc, fun F _ _ p _ A hp ↦ (h F p A hp).trans
    (max_le_max_left _ (Nat.cast_le.mpr (card_fieldDivSet_le_card_div A A)))⟩

/-- **Theorem 2 (difference-ratio corollary with pointwise `A / A`)** via
`card_fieldDivSet_le_card_div`. -/
theorem exists_const_max_card_sub_div_ge_charP.{u} {C_p : ℝ} (hCp : 0 < C_p) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p] (A : Finset F),
        (p ≠ 0 → (#A : ℝ) ≤ C_p * (p : ℝ) ^ (1 / 2 : ℝ)) →
        c * (#A : ℝ) ^ (5 / 4 : ℝ) / (logFactor #A) ^ 40 ≤
          max (#(A - A) : ℝ) (#(A / A) : ℝ) := by
  obtain ⟨c, hc, h⟩ := exists_const_max_card_sub_fieldDiv_ge_charP.{u} hCp
  exact ⟨c, hc, fun F _ _ p _ A hp ↦ (h F p A hp).trans
    (max_le_max_left _ (Nat.cast_le.mpr (card_fieldDivSet_le_card_div A A)))⟩

private lemma theorem_main_all_charP.{u} {C_p : ℝ} (hCp : 0 < C_p) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p] (A : Finset F),
        (p ≠ 0 → (#A : ℝ) ≤ C_p * (p : ℝ) ^ (1 / 2 : ℝ)) →
        c * (#A : ℝ) ^ (5 / 4 : ℝ) / (logFactor #A) ^ 40 ≤
          min (min (max (#(A + A) : ℝ) (#(A * A) : ℝ)) (max (#(A - A) : ℝ) (#(A * A) : ℝ)))
              (min (max (#(A + A) : ℝ) (#(fieldDivSet A A) : ℝ))
                   (max (#(A - A) : ℝ) (#(fieldDivSet A A) : ℝ))) := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_const_max_card_add_mul_ge_charP.{u} hCp
  obtain ⟨c₂, hc₂, h₂⟩ := exists_const_max_card_sub_mul_ge_charP.{u} hCp
  obtain ⟨c₃, hc₃, h₃⟩ := exists_const_max_card_add_fieldDiv_ge_charP.{u} hCp
  obtain ⟨c₄, hc₄, h₄⟩ := exists_const_max_card_sub_fieldDiv_ge_charP.{u} hCp
  let c := min (min c₁ c₂) (min c₃ c₄)
  refine ⟨c, by positivity, fun F _ _ p _ A hp ↦ ?_⟩
  have hle : ∀ {c' R : ℝ}, c ≤ c' →
      c' * (#A : ℝ) ^ (5 / 4 : ℝ) / (logFactor #A) ^ 40 ≤ R →
      c * (#A : ℝ) ^ (5 / 4 : ℝ) / (logFactor #A) ^ 40 ≤ R := fun hcc' hR ↦
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcc' (by positivity))
      (pow_nonneg (logFactor_pos #A).le 40)).trans hR
  exact le_min
    (le_min (hle ((min_le_left _ _).trans (min_le_left _ _)) (h₁ F p A hp))
      (hle ((min_le_left _ _).trans (min_le_right _ _)) (h₂ F p A hp)))
    (le_min (hle ((min_le_right _ _).trans (min_le_left _ _)) (h₃ F p A hp))
      (hle ((min_le_right _ _).trans (min_le_right _ _)) (h₄ F p A hp)))

/-- **Combined Theorem 2 (``)**: a single uniform constant `c > 0` works
simultaneously for all four operator choices `(+, *)`, `(-, *)`, `(+, /)`, `(-, /)` over every
field of characteristic `p ≠ 2`. -/
theorem theorem_main.{u} {C_p : ℝ} (hCp : 0 < C_p) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p], p ≠ 2 →
        ∀ (A : Finset F), (p ≠ 0 → (#A : ℝ) ≤ C_p * (p : ℝ) ^ (1 / 2 : ℝ)) →
        c * (#A : ℝ) ^ (5 / 4 : ℝ) / (logFactor #A) ^ 40 ≤
          min (min (max (#(A + A) : ℝ) (#(A * A) : ℝ)) (max (#(A - A) : ℝ) (#(A * A) : ℝ)))
              (min (max (#(A + A) : ℝ) (#(fieldDivSet A A) : ℝ))
                   (max (#(A - A) : ℝ) (#(fieldDivSet A A) : ℝ))) :=
  let ⟨c, hc, h⟩ := theorem_main_all_charP.{u} hCp
  ⟨c, hc, fun F _ _ p _ _ A hp ↦ h F p A hp⟩

/-- **Theorem 2 over prime fields `ZMod p`**: holds simultaneously for all four operator choices
whenever `|A| ≤ C_p * p ^ (1 / 2)`. -/
theorem theorem_main_zmod {C_p : ℝ} (hCp : 0 < C_p) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        (#A : ℝ) ≤ C_p * (p : ℝ) ^ (1 / 2 : ℝ) →
        c * (#A : ℝ) ^ (5 / 4 : ℝ) / (logFactor #A) ^ 40 ≤
          min (min (max (#(A + A) : ℝ) (#(A * A) : ℝ)) (max (#(A - A) : ℝ) (#(A * A) : ℝ)))
              (min (max (#(A + A) : ℝ) (#(fieldDivSet A A) : ℝ))
                   (max (#(A - A) : ℝ) (#(fieldDivSet A A) : ℝ))) :=
  let ⟨c, hc, h⟩ := theorem_main_all_charP.{0} hCp
  ⟨c, hc, fun p _ A hp ↦ h (ZMod p) p A fun _ ↦ hp⟩

/-- **Theorem 2 in characteristic zero**: unconditional simultaneous bound for all four operator
choices with no cardinality cutoff. -/
theorem theorem_main_charZero.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] [CharZero F] [DecidableEq F] (A : Finset F),
        c * (#A : ℝ) ^ (5 / 4 : ℝ) / (logFactor #A) ^ 40 ≤
          min (min (max (#(A + A) : ℝ) (#(A * A) : ℝ)) (max (#(A - A) : ℝ) (#(A * A) : ℝ)))
              (min (max (#(A + A) : ℝ) (#(fieldDivSet A A) : ℝ))
                   (max (#(A - A) : ℝ) (#(fieldDivSet A A) : ℝ))) := by
  obtain ⟨c, hc, h⟩ := theorem_main_all_charP.{u} (C_p := 1) zero_lt_one
  refine ⟨c, hc, fun F _ _ _ A ↦ ?_⟩
  have : CharP F 0 := CharP.ofCharZero F
  exact h F 0 A fun hp ↦ (hp rfl).elim

/-- **Recovery of the `11 / 9` benchmark** over `ZMod p` in the `|A| ≤ C_p * p ^ (1 / 2)` range
(since `5 / 4 = 11 / 9 + 1 / 36`). -/
theorem corollary_eleven_ninths_zmod {C_p : ℝ} (hCp : 0 < C_p) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        (#A : ℝ) ≤ C_p * (p : ℝ) ^ (1 / 2 : ℝ) →
        c * (#A : ℝ) ^ (11 / 9 : ℝ) / (logFactor #A) ^ 40 ≤
          max (#(A + A) : ℝ) (#(A * A) : ℝ) := by
  obtain ⟨c, hc, h⟩ := exists_const_max_card_add_mul_ge_charP.{0} hCp
  refine ⟨c, hc, fun p _ A hp ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [Real.zero_rpow (by norm_num : (11 / 9 : ℝ) ≠ 0)]
  · have hexp : (#A : ℝ) ^ (11 / 9 : ℝ) ≤ (#A : ℝ) ^ (5 / 4 : ℝ) :=
      rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hAne.card_pos) (by norm_num)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hc.le)
      (pow_nonneg (logFactor_pos #A).le 40)).trans (h (ZMod p) p A fun _ ↦ hp)

end PublicTheorems

/-! ### 4. Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section Witnesses

/-- Concrete non-degenerate joint-hypothesis witness on `ZMod 17` certifying `Nat.Prime 17`,
`17 ≠ 2`, `#A = 4`, `(#A : ℝ) ≤ 1 * (17 : ℝ) ^ (1 / 2 : ℝ)`, and positive cardinalities for
`A + A`, `A * A`, and `fieldDivSet A A`. -/
theorem witness_main_zmod17 :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let A : Finset (ZMod 17) := {1, 2, 3, 4}
    Nat.Prime 17 ∧ (17 : ℕ) ≠ 2 ∧ #A = 4 ∧ 2 ≤ #A ∧
      (#A : ℝ) ≤ 1 * (17 : ℝ) ^ (1 / 2 : ℝ) ∧
      0 < #(A + A) ∧ 0 < #(A * A) ∧ 0 < #(fieldDivSet A A) := by
  intro _ A
  have hA : #A = 4 := by decide
  have h1A : (1 : ZMod 17) ∈ A := by decide
  have h17 : (#A : ℝ) ≤ 1 * (17 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hA, one_mul]
    refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
    rw [← rpow_natCast ((17 : ℝ) ^ (1 / 2 : ℝ)) 2, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 17)]
    norm_num
  refine ⟨by decide, by decide, hA, by omega, h17,
    card_pos.mpr ⟨1 + 1, add_mem_add h1A h1A⟩,
    card_pos.mpr ⟨1 * 1, mul_mem_mul h1A h1A⟩,
    card_pos.mpr ⟨1 / 1, mem_fieldDivSet_iff.mpr ⟨1, h1A, 1, h1A, one_ne_zero, rfl⟩⟩⟩

/-- Concrete characteristic-zero non-degenerate witness on `ℚ` with `#A = 4` and positive
cardinalities for `A + A`, `A * A`, and `fieldDivSet A A`. -/
theorem witness_main_rat :
    let A : Finset ℚ := {1, 2, 3, 4}
    #A = 4 ∧ 2 ≤ #A ∧ 0 < #(A + A) ∧ 0 < #(A * A) ∧ 0 < #(fieldDivSet A A) := by
  intro A
  have hA : #A = 4 := by decide
  have h1A : (1 : ℚ) ∈ A := by decide
  exact ⟨hA, by omega,
    card_pos.mpr ⟨1 + 1, add_mem_add h1A h1A⟩,
    card_pos.mpr ⟨1 * 1, mul_mem_mul h1A h1A⟩,
    card_pos.mpr ⟨1 / 1, mem_fieldDivSet_iff.mpr ⟨1, h1A, 1, h1A, one_ne_zero, rfl⟩⟩⟩

end Witnesses

end Papers.arxiv_2103_08252
