module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlotte Aten, Alex Iosevich, "A
   multi-linear geometric estimate", arXiv:2112.00810, https://arxiv.org/abs/2112.00810.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2112_00810.MainTheorem
public import Papers.arxiv_2112_00810.RowSpace

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Applicability Dichotomy, Planar Ternary Bounds, and Sharp Example

Formalizes Section 4 (`sec:applicability`, `main.tex:418-464`) and Section 5 (`sec:sharp_example`,
`main.tex:466-485`) of Charlotte Aten and Alex Iosevich, *A multi-linear geometric estimate*
(`arXiv:2112.00810v1`): `two_div_le_one_sub_alpha`, `applicability_dichotomy`,
`exists_subgroup_card_half`, `subgroupSquareSet`, `planar_ternary_alpha_gt`,
`planar_ternary_card_gt`, `sharpRelation`, `relationForm_sharpRelation_eq_ternaryDotForm`,
`isNonDegenerateAt_sharpRelation`, `powerSubgroup`, `powerSubgroupSquareSet`,
`sharpRelation_image_powerSubgroupSquareSet`, and witnesses `sharp_witness_q5_s2`,
`sharp_witness_q13_s3`.
-/

namespace Papers.arxiv_2112_00810

public section

/-! ### 1. Applicability dichotomy (`sec:applicability`) -/

section ApplicabilityDichotomy

/-- For any finite subset `E` of an `F`-vector space over a finite field `F` of size `q` with
projective index `α`, `2 / q ≤ 1 - α * (1 - 2 / q)`. -/
theorem two_div_le_one_sub_alpha {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [DecidableEq V] {E : Finset V} {α : ℝ}
    (hα : HasProjectiveIndex (F := F) E α) :
    2 / (Fintype.card F : ℝ) ≤ 1 - α * (1 - 2 / (Fintype.card F : ℝ)) := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqpos : (0 : ℝ) < Fintype.card F := by exact_mod_cast (by omega : 0 < Fintype.card F)
  rcases eq_or_lt_of_le hq2 with hqeq2 | hqgt2
  · rw [show (Fintype.card F : ℝ) = 2 by exact_mod_cast hqeq2.symm]; norm_num
  · have hfpos : 0 < 1 - 2 / (Fintype.card F : ℝ) :=
      sub_pos.mpr ((div_lt_one hqpos).mpr (by exact_mod_cast hqgt2))
    rcases E.eq_empty_or_nonempty with rfl | hEne
    · rw [hasProjectiveIndex_iff, projectivePairCount_def] at hα
      simp only [Finset.product_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
        mul_zero, div_zero] at hα
      linarith [mul_nonpos_of_nonpos_of_nonneg hα hfpos.le]
    · have hcard_le : projectivePairCount (F := F) E ≤ (Fintype.card F - 2) * E.card := by
        rw [projectivePairCount_def]
        refine (Finset.card_filter_le _ _).trans_eq ?_
        rw [Finset.card_product]; congr 1
        have hsub : (Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ a ≠ 1) =
            (Finset.univ.erase (0 : F)).erase 1 := by ext a; simp [Finset.mem_erase, and_comm]
        rw [hsub, Finset.card_erase_of_mem
          (Finset.mem_erase.mpr ⟨(zero_ne_one : (0 : F) ≠ 1).symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
      have hα_le : α ≤ 1 := le_trans (hasProjectiveIndex_iff.mp hα)
        ((div_le_one (mul_pos (sub_pos.mpr (by exact_mod_cast hqgt2))
          (by exact_mod_cast hEne.card_pos))).mpr (by
            have := (Nat.cast_le (α := ℝ)).mpr hcard_le
            rwa [Nat.cast_mul, Nat.cast_sub hq2, Nat.cast_ofNat] at this))
      calc 2 / (Fintype.card F : ℝ) = 1 - 1 * (1 - 2 / (Fintype.card F : ℝ)) := by ring
        _ ≤ 1 - α * (1 - 2 / (Fintype.card F : ℝ)) := by gcongr

private lemma mul_le_pow_pred_of_four_le {n ℓ : ℕ} (hn : 4 ≤ n) (hℓ : 2 ≤ ℓ) :
    n * ℓ ≤ ℓ ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => exact (Nat.mul_le_mul_right ℓ (by nlinarith : 4 ≤ ℓ ^ 2)).trans_eq (by ring)
  | succ k hk ih =>
      have hℓ_le : ℓ ≤ ℓ ^ (k - 1) := by
        simpa [pow_one] using Nat.pow_le_pow_right (by omega : 0 < ℓ) (by omega : 1 ≤ k - 1)
      calc (k + 1) * ℓ = k * ℓ + ℓ := by ring
        _ ≤ ℓ ^ (k - 1) + ℓ ^ (k - 1) := Nat.add_le_add ih hℓ_le
        _ = 2 * ℓ ^ (k - 1) := by ring
        _ ≤ ℓ * ℓ ^ (k - 1) := Nat.mul_le_mul_right _ hℓ
        _ = ℓ ^ (k + 1 - 1) := by rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']

private lemma nat_dichotomy {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ)
    (h : ℓ ^ (n - 1) + n < n * ℓ + 2) :
    ℓ = 1 ∨ n = 2 ∨ (n = 3 ∧ ℓ = 2) := by
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · exact Or.inl rfl
  rcases eq_or_lt_of_le hn with rfl | hn3
  · exact Or.inr (Or.inl rfl)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn3) with rfl | hn4
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hℓ2) with rfl | hℓ3
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · have : 3 * ℓ ≤ ℓ ^ 2 := by nlinarith
      rw [show (3 - 1 : ℕ) = 2 by rfl] at h; omega
  · have := mul_le_pow_pred_of_four_le hn4 hℓ2; omega

/-- With `B = span(E)`, `ℓ = dim(B)`, and `r = ℓ ^ (n - 1)`, the strict main-theorem size bound
`(E.card : ℝ) > q^((r + n - 1)/n) * (1 - α(1 - 2/q))^(1/n)` forces `ℓ = 1`, `n = 2`, or
`(n = 3 ∧ ℓ = 2)`. -/
theorem applicability_dichotomy {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d n : ℕ} (hn : 2 ≤ n) (E : Finset (Fin d → F)) {α : ℝ}
    (hα : HasProjectiveIndex (F := F) E α) :
    let ℓ := Module.finrank F (Submodule.span F (E : Set (Fin d → F)))
    let r := ℓ ^ (n - 1)
    (Fintype.card F : ℝ) ^ (((r : ℝ) + (n : ℝ) - 1) / (n : ℝ)) *
      (1 - α * (1 - 2 / (Fintype.card F : ℝ))) ^ ((1 : ℝ) / (n : ℝ)) < (E.card : ℝ) →
    ℓ = 1 ∨ n = 2 ∨ (n = 3 ∧ ℓ = 2) := by
  classical
  intro ℓ r hE
  let q : ℝ := Fintype.card F
  let c : ℝ := 1 - α * (1 - 2 / q)
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_pos : 0 < q := by dsimp only [q]; exact_mod_cast (by omega : 0 < Fintype.card F)
  have hc_pos : 0 < c := one_sub_mul_one_sub_two_div_pos hα
  have hrhs_pos : 0 < q ^ (((r : ℝ) + n - 1) / n) * c ^ ((1 : ℝ) / n) :=
    mul_pos (Real.rpow_pos_of_pos hq_pos _) (Real.rpow_pos_of_pos hc_pos _)
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hpow : q ^ (r + n - 1) * c < (E.card : ℝ) ^ n := by
    have hlt := pow_lt_pow_left₀ hE hrhs_pos.le (by omega : n ≠ 0)
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le,
      ← Real.rpow_mul hc_pos.le] at hlt
    rwa [show (((r : ℝ) + n - 1) / n) * n = ((r + n - 1 : ℕ) : ℝ) by
        rw [div_mul_cancel₀ _ hn_ne, Nat.cast_sub (by omega : 1 ≤ r + n), Nat.cast_add,
          Nat.cast_one],
      show ((1 : ℝ) / n) * n = 1 by field_simp [hn_ne], Real.rpow_natCast, Real.rpow_one] at hlt
  have h2pow : 2 * q ^ (r + n - 2) < (E.card : ℝ) ^ n := by
    have hsplit : q ^ (r + n - 1) = q ^ (r + n - 2) * q := by
      rw [show r + n - 1 = (r + n - 2) + 1 by omega, pow_succ]
    calc 2 * q ^ (r + n - 2) = q ^ (r + n - 1) * (2 / q) := by
          rw [hsplit]; field_simp [hq_pos.ne']
      _ ≤ q ^ (r + n - 1) * c :=
        mul_le_mul_of_nonneg_left (two_div_le_one_sub_alpha hα) (pow_nonneg hq_pos.le _)
      _ < (E.card : ℝ) ^ n := hpow
  by_cases hℓ0 : ℓ = 0
  · exfalso
    have hEsub : E ⊆ ({0} : Finset (Fin d → F)) := fun v hv ↦ by
      have hvB : v ∈ Submodule.span F (E : Set (Fin d → F)) := Submodule.subset_span hv
      rw [Submodule.finrank_eq_zero.mp hℓ0, Submodule.mem_bot] at hvB; simp [hvB]
    have hEn_le : (E.card : ℝ) ^ n ≤ 1 := pow_le_one₀ (Nat.cast_nonneg _)
      (by exact_mod_cast (Finset.card_le_card hEsub).trans_eq (Finset.card_singleton 0))
    have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast (by omega : 1 ≤ Fintype.card F)
    linarith [one_le_pow₀ hq1 (n := r + n - 2)]
  · have hℓ1 : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
    let B := Submodule.span F (E : Set (Fin d → F))
    let _ : Finite B := Module.finite_of_finite F; let _ : Fintype B := Fintype.ofFinite B
    have hcard_le : E.card ≤ Fintype.card B :=
      ((Finset.card_le_card (t := Finset.univ.image (Subtype.val : B → Fin d → F)) fun v hv ↦
        Finset.mem_image.mpr ⟨⟨v, Submodule.subset_span hv⟩, Finset.mem_univ _, rfl⟩).trans
        Finset.card_image_le).trans_eq Finset.card_univ
    have hBcard : Fintype.card B = Fintype.card F ^ ℓ := by
      rw [Fintype.card_congr (Module.finBasisOfFinrankEq F B rfl).equivFun.toEquiv,
        Fintype.card_fun, Fintype.card_fin]
    have hE_le : (E.card : ℝ) ≤ q ^ ℓ := by
      rw [hBcard] at hcard_le; simpa [q] using (Nat.cast_le (α := ℝ)).mpr hcard_le
    have hEn_le : (E.card : ℝ) ^ n ≤ q ^ (n * ℓ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hE_le n).trans_eq (by rw [← pow_mul, mul_comm ℓ n])
    have hq_pow_lt : q ^ (r + n - 2) < q ^ (n * ℓ) := by
      linarith [pow_nonneg hq_pos.le (r + n - 2)]
    have hq1 : 1 < q := by dsimp only [q]; exact_mod_cast (by omega : 1 < Fintype.card F)
    exact nat_dichotomy hn hℓ1 (by have := (pow_lt_pow_iff_right₀ hq1).mp hq_pow_lt; omega)

end ApplicabilityDichotomy

/-! ### 2. Index-2 subgroup square example and planar ternary bounds -/

section SubgroupExampleAndPlanarBounds

/-- Every finite field `F` of odd cardinality has a multiplicative subgroup `A ≤ Fˣ` of order
`(q - 1) / 2`. -/
theorem exists_subgroup_card_half {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) :
    ∃ (A : Subgroup Fˣ) (_ : Fintype A), Fintype.card A = (Fintype.card F - 1) / 2 := by
  classical
  refine ⟨MonoidHom.range (powMonoidHom 2), inferInstance, ?_⟩
  rw [← Nat.card_eq_fintype_card, IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card,
    Fintype.card_units]
  obtain ⟨k, _⟩ := hq; rw [Nat.gcd_eq_right ⟨k, by omega⟩]

/-- The planar product `A^2 ⊂ F^2` associated to a subgroup `A ≤ Fˣ`. -/
noncomputable def subgroupSquareSet {F : Type*} [Field F] [Fintype F]
    (A : Subgroup Fˣ) : Finset (Fin 2 → F) := by
  classical
  exact (Fintype.piFinset fun _ : Fin 2 ↦ Finset.univ.filter fun u : Fˣ ↦ u ∈ A).image
    fun x i ↦ (x i : F)

lemma subgroupSquareSet_def {F : Type*} [Field F] [Fintype F] (A : Subgroup Fˣ) :
    subgroupSquareSet A = by
      classical
      exact (Fintype.piFinset fun _ : Fin 2 ↦ Finset.univ.filter fun u : Fˣ ↦ u ∈ A).image
        fun x i ↦ (x i : F) := by rfl

@[simp]
lemma mem_subgroupSquareSet_iff {F : Type*} [Field F] [Fintype F]
    {A : Subgroup Fˣ} {v : Fin 2 → F} :
    v ∈ subgroupSquareSet A ↔ ∀ i : Fin 2, ∃ u ∈ A, (u : F) = v i := by
  classical
  rw [subgroupSquareSet_def]
  simp only [Finset.mem_image, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨x, hx, h⟩ i ↦ ⟨x i, hx i, congrFun h i⟩,
    fun hv ↦ by choose x hx hxv using hv; exact ⟨x, hx, funext hxv⟩⟩

/-- The cardinality of `A^2 ⊂ F^2` equals `|A|^2`. -/
theorem subgroupSquareSet_card {F : Type*} [Field F] [Fintype F]
    (A : Subgroup Fˣ) [Fintype A] :
    (subgroupSquareSet A).card = Fintype.card A ^ 2 := by
  classical
  have hmem : ∀ v ∈ subgroupSquareSet A, ∀ i : Fin 2, v i ≠ 0 := fun v hv i h0 ↦ by
    obtain ⟨u, _, hu⟩ := mem_subgroupSquareSet_iff.mp hv i; exact u.ne_zero (hu.trans h0)
  let e : subgroupSquareSet A ≃ (Fin 2 → A) :=
    { toFun := fun v i ↦ ⟨Units.mk0 (v.1 i) (hmem v.1 v.2 i), by
        obtain ⟨u, huA, huv⟩ := mem_subgroupSquareSet_iff.mp v.2 i
        exact (Units.ext huv.symm : Units.mk0 (v.1 i) _ = u) ▸ huA⟩
      invFun := fun x ↦ ⟨fun i ↦ ((x i : Fˣ) : F),
        mem_subgroupSquareSet_iff.mpr fun i ↦ ⟨(x i : Fˣ), (x i).2, rfl⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext (Units.ext rfl) }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

/-- When `|A| = (q - 1) / 2`, the cardinality of `A^2 ⊂ F^2` is `((q - 1) / 2)^2`. -/
theorem subgroupSquareSet_card_half {F : Type*} [Field F] [Fintype F]
    {A : Subgroup Fˣ} [Fintype A] (hA : Fintype.card A = (Fintype.card F - 1) / 2) :
    (subgroupSquareSet A).card = ((Fintype.card F - 1) / 2) ^ 2 := by
  rw [subgroupSquareSet_card, hA]

/-- For an odd finite field `F` of order `q` and a subgroup `A ≤ Fˣ` of order `(q - 1) / 2`,
the set `E = A^2 ⊂ F^2` has projective index `(q - 3) / (2 * (q - 2))`. -/
theorem subgroupSquareSet_hasProjectiveIndex {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Odd (Fintype.card F)) {A : Subgroup Fˣ} [Fintype A]
    (hA : Fintype.card A = (Fintype.card F - 1) / 2) :
    HasProjectiveIndex (F := F) (subgroupSquareSet A)
      (((Fintype.card F : ℝ) - 3) / (2 * ((Fintype.card F : ℝ) - 2))) := by
  classical
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨k, hk⟩ := hq
  let E := subgroupSquareSet A
  let S := Finset.univ.filter fun a : F ↦ a ≠ 1 ∧ ∃ u ∈ A, (u : F) = a
  have hfilter :
      (((Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ a ≠ 1) ×ˢ E).filter
        fun p ↦ p.1 • p.2 ∈ E) = S ×ˢ E := by
    ext ⟨a, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, S, E,
      mem_subgroupSquareSet_iff]
    constructor
    · rintro ⟨⟨⟨ha0, ha1⟩, hv⟩, hav⟩
      obtain ⟨b, hbA, hbv⟩ := hav 0; obtain ⟨c, hcA, hcv⟩ := hv 0
      have hbc : Units.mk0 a ha0 * c = b :=
        Units.ext (by simpa [Pi.smul_apply, smul_eq_mul, hcv] using hbv.symm)
      refine ⟨⟨ha1, Units.mk0 a ha0, ?_, rfl⟩, hv⟩
      rw [eq_mul_inv_of_mul_eq hbc]; exact A.mul_mem hbA (A.inv_mem hcA)
    · rintro ⟨⟨ha1, u, huA, rfl⟩, hv⟩
      refine ⟨⟨⟨u.ne_zero, ha1⟩, hv⟩, fun i ↦ ?_⟩
      obtain ⟨c, hcA, hcv⟩ := hv i
      exact ⟨u * c, A.mul_mem huA hcA, by simp [Pi.smul_apply, smul_eq_mul, hcv]⟩
  have hScard : S.card = (Fintype.card F - 3) / 2 := by
    have himg : ((Finset.univ : Finset A).erase 1).image (fun u : A ↦ ((u : Fˣ) : F)) = S := by
      ext a
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, Finset.mem_filter,
        S, and_true, true_and]
      exact ⟨fun ⟨u, hu1, h⟩ ↦ h ▸ ⟨fun e ↦ hu1 (Subtype.ext (Units.ext e)), u, u.2, rfl⟩,
        fun ⟨ha1, u, huA, h⟩ ↦ ⟨⟨u, huA⟩, fun e ↦ ha1 (h.symm.trans
          (congrArg (fun x : A ↦ ((x : Fˣ) : F)) e)), h⟩⟩
    have hinj : Function.Injective (fun u : A ↦ ((u : Fˣ) : F)) :=
      Units.val_injective.comp Subtype.val_injective
    rw [← himg, Finset.card_image_of_injective _ hinj,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hA]; omega
  have hpair : projectivePairCount (F := F) (subgroupSquareSet A) =
      ((Fintype.card F - 3) / 2) * (subgroupSquareSet A).card := by
    rw [projectivePairCount_def]; convert congrArg Finset.card hfilter using 1
    rw [Finset.card_product, hScard]
  have hEcard_pos : 0 < (subgroupSquareSet A).card := by
    rw [subgroupSquareSet_card A, hA]; exact pow_pos (by omega : 0 < (Fintype.card F - 1) / 2) 2
  have hq3_cast : (((Fintype.card F - 3) / 2 : ℕ) : ℝ) = ((Fintype.card F : ℝ) - 3) / 2 := by
    rw [show Fintype.card F - 3 = 2 * (k - 1) by omega, Nat.mul_div_cancel_left _ (by omega)]
    linarith [show (Fintype.card F : ℝ) = 2 * ((k - 1 : ℕ) : ℝ) + 3 by
      exact_mod_cast (by omega : Fintype.card F = 2 * (k - 1) + 3)]
  have hq2_ne : (Fintype.card F : ℝ) - 2 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : Fintype.card F ≠ 2))
  rw [hasProjectiveIndex_iff, ge_iff_le, hpair, Nat.cast_mul, hq3_cast]
  exact le_of_eq (by field_simp [hq2_ne, Nat.cast_ne_zero.mpr hEcard_pos.ne'])

/-- Algebraic simplification of the ternary threshold factor for the index-2 subgroup example. -/
theorem subgroupSquareSet_rhs_eq {q : ℝ} (hq : 2 < q) :
    q ^ 6 * (1 - ((q - 3) / (2 * (q - 2))) * (1 - 2 / q)) =
      (1 / 2 : ℝ) * q ^ 6 + (3 / 2 : ℝ) * q ^ 5 := by
  field_simp [(by linarith : q ≠ 0), (by linarith : q - 2 ≠ 0)]; ring

/-- The index-2 subgroup square set `E = A^2 ⊂ F_q^2` fails the strict planar ternary bound
`(E.card : ℝ)^3 > (1/2) * q^6 + (3/2) * q^5` for every odd finite field `F`. -/
theorem subgroupSquareSet_fails_threshold {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {A : Subgroup Fˣ} [Fintype A]
    (hA : Fintype.card A = (Fintype.card F - 1) / 2) :
    ((subgroupSquareSet A).card : ℝ) ^ 3 ≤
      (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ 6 + (3 / 2 : ℝ) * (Fintype.card F : ℝ) ^ 5 := by
  obtain ⟨k, hk⟩ := hq
  have hcard : ((subgroupSquareSet A).card : ℝ) = (((Fintype.card F : ℝ) - 1) / 2) ^ 2 := by
    rw [subgroupSquareSet_card A, hA, Nat.cast_pow]; congr 1
    rw [show Fintype.card F - 1 = 2 * k by omega, Nat.mul_div_cancel_left _ (by omega)]
    linarith [show (Fintype.card F : ℝ) = 2 * (k : ℝ) + 1 by exact_mod_cast hk]
  have hle_q6 : ((Fintype.card F : ℝ) - 1) ^ 6 ≤ (Fintype.card F : ℝ) ^ 6 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := F)))
      (by linarith) 6
  rw [hcard, show ((((Fintype.card F : ℝ) - 1) / 2) ^ 2) ^ 3 =
    ((Fintype.card F : ℝ) - 1) ^ 6 / 64 by ring]
  linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card F)) 5,
    pow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card F)) 6]

/-- In the planar ternary case (`n = 3, d = 2, r = 4`), exceeding the main-theorem threshold
over a field of size `q > 2` forces `α > (q^6 - |E|^3) / (q^6 - 2 q^5)`. -/
theorem planar_ternary_alpha_gt {F : Type*} [Fintype F]
    (hq : 2 < Fintype.card F) (E : Finset (Fin 2 → F)) {α : ℝ}
    (hE : (Fintype.card F : ℝ) ^ 6 * (1 - α * (1 - 2 / (Fintype.card F : ℝ))) <
      (E.card : ℝ) ^ 3) :
    ((Fintype.card F : ℝ) ^ 6 - (E.card : ℝ) ^ 3) /
      ((Fintype.card F : ℝ) ^ 6 - 2 * (Fintype.card F : ℝ) ^ 5) < α := by
  let q : ℝ := Fintype.card F
  have hq2 : 2 < q := by dsimp only [q]; exact_mod_cast hq
  have hden_pos : 0 < q ^ 6 - 2 * q ^ 5 :=
    (mul_pos (pow_pos (by linarith : 0 < q) 5) (sub_pos.mpr hq2)).trans_eq (by ring)
  rw [show q ^ 6 * (1 - α * (1 - 2 / q)) = q ^ 6 - α * (q ^ 6 - 2 * q ^ 5) by
    field_simp [(by linarith : q ≠ 0)]] at hE
  rw [div_lt_iff₀ hden_pos]; linarith

/-- In the planar ternary case (`n = 3, d = 2, r = 4`), exceeding the main-theorem threshold
for any projective index `α` forces `|E|^3 > 2 q^5`. -/
theorem planar_ternary_card_gt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {E : Finset (Fin 2 → F)} {α : ℝ} (hα : HasProjectiveIndex (F := F) E α)
    (hE : (Fintype.card F : ℝ) ^ 6 * (1 - α * (1 - 2 / (Fintype.card F : ℝ))) <
      (E.card : ℝ) ^ 3) :
    2 * (Fintype.card F : ℝ) ^ 5 < (E.card : ℝ) ^ 3 := by
  let q : ℝ := Fintype.card F
  have hq_pos : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  calc 2 * q ^ 5 = q ^ 6 * (2 / q) := by field_simp [hq_pos.ne']
    _ ≤ q ^ 6 * (1 - α * (1 - 2 / q)) :=
      mul_le_mul_of_nonneg_left (two_div_le_one_sub_alpha hα) (pow_nonneg hq_pos.le 6)
    _ < (E.card : ℝ) ^ 3 := hE

end SubgroupExampleAndPlanarBounds

/-! ### 3. Sharp example (`sec:sharp_example`) -/

section SharpExample

/-- The diagonal relation `θ = {(0,0,0), (1,1,1)} ⊂ (Fin 2)^3`. -/
def sharpRelation : Finset (Fin 3 → Fin 2) := {fun _ ↦ 0, fun _ ↦ 1}

lemma sharpRelation_def :
    sharpRelation = ({fun _ ↦ 0, fun _ ↦ 1} : Finset (Fin 3 → Fin 2)) := by rfl

/-- The relation form of `sharpRelation` over `F` equals `ternaryDotForm F 2`. -/
theorem relationForm_sharpRelation_eq_ternaryDotForm (F : Type*) [CommSemiring F] :
    relationForm F sharpRelation = ternaryDotForm F 2 := by
  ext x; dsimp only [LinearMap.compMultilinearMap_apply]
  rw [relationForm_tprod, ternaryDotForm_tprod, sharpRelation_def,
    Finset.sum_pair (fun h ↦ absurd (congrFun h 0) (by decide)), Fin.prod_univ_three,
    Fin.prod_univ_three, Fin.sum_univ_two]

/-- The form `relationForm F sharpRelation` is non-degenerate in every coordinate `k : Fin 3`. -/
theorem isNonDegenerateAt_sharpRelation (F : Type*) [CommSemiring F] (k : Fin 3) :
    IsNonDegenerateAt (relationForm F sharpRelation) k :=
  relationForm_sharpRelation_eq_ternaryDotForm F ▸ ternaryDotForm_isNonDegenerateAt F 2 k

/-- The multiplicative subgroup `Γ ≤ Fˣ` of `s`-th powers. -/
def powerSubgroup (F : Type*) [Field F] (s : ℕ) : Subgroup Fˣ :=
  MonoidHom.range (powMonoidHom s)

lemma powerSubgroup_def (F : Type*) [Field F] (s : ℕ) :
    powerSubgroup F s = MonoidHom.range (powMonoidHom s) := by rfl

@[simp]
lemma mem_powerSubgroup_iff {F : Type*} [Field F] {s : ℕ} {u : Fˣ} :
    u ∈ powerSubgroup F s ↔ ∃ x : Fˣ, x ^ s = u := by rfl

/-- When `1 ≤ s` and `s ∣ q - 1` over a finite field `F` of size `q`, `powerSubgroup F s` has
order `(q - 1) / s`. -/
theorem powerSubgroup_card {F : Type*} [Field F] [Fintype F] {s : ℕ}
    (hs : 1 ≤ s) (hdvd : s ∣ Fintype.card F - 1) :
    Nat.card (powerSubgroup F s) = (Fintype.card F - 1) / s := by
  classical
  rw [powerSubgroup_def, IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card,
    Fintype.card_units]
  exact (congr_arg ((Fintype.card F - 1) / ·) (Nat.gcd_eq_right hdvd)).trans
    (Nat.div_eq_of_eq_mul_right hs (Nat.mul_div_cancel' hdvd).symm)

/-- The planar product `E = Γ^2 ⊂ F^2` of the `s`-th power subgroup `Γ ≤ Fˣ`. -/
noncomputable def powerSubgroupSquareSet (F : Type*) [Field F] [Fintype F]
    (s : ℕ) : Finset (Fin 2 → F) := subgroupSquareSet (powerSubgroup F s)

lemma powerSubgroupSquareSet_def (F : Type*) [Field F] [Fintype F] (s : ℕ) :
    powerSubgroupSquareSet F s = subgroupSquareSet (powerSubgroup F s) := by rfl

@[simp]
lemma mem_powerSubgroupSquareSet_iff {F : Type*} [Field F] [Fintype F] {s : ℕ}
    {v : Fin 2 → F} :
    v ∈ powerSubgroupSquareSet F s ↔ ∀ i : Fin 2, ∃ u ∈ powerSubgroup F s, (u : F) = v i := by
  rw [powerSubgroupSquareSet_def, mem_subgroupSquareSet_iff]

/-- When `1 ≤ s` and `s ∣ q - 1`, `powerSubgroupSquareSet F s` has cardinality
`((q - 1) / s)^2`. -/
theorem powerSubgroupSquareSet_card {F : Type*} [Field F] [Fintype F] {s : ℕ}
    (hs : 1 ≤ s) (hdvd : s ∣ Fintype.card F - 1) :
    (powerSubgroupSquareSet F s).card = ((Fintype.card F - 1) / s) ^ 2 := by
  have _ : Fintype (powerSubgroup F s) := Fintype.ofFinite _
  rw [powerSubgroupSquareSet_def, subgroupSquareSet_card, ← Nat.card_eq_fintype_card,
    powerSubgroup_card hs hdvd]

/-- The image of `E^3` under `ϖ = relationForm F sharpRelation` equals `Γ + Γ`. -/
theorem sharpRelation_image_powerSubgroupSquareSet (F : Type*) [Field F] [Fintype F]
    (s : ℕ) :
    let Γ := powerSubgroup F s
    let E := powerSubgroupSquareSet F s
    { t : F | ∃ x : Fin 3 → (Fin 2 → F), (∀ i, x i ∈ E) ∧
        relationForm F sharpRelation (PiTensorProduct.tprod F x) = t } =
      { t : F | ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, (γ₁ : F) + (γ₂ : F) = t } := by
  intro Γ E; ext t
  simp only [Set.mem_ofPred_eq, E, mem_powerSubgroupSquareSet_iff,
    relationForm_sharpRelation_eq_ternaryDotForm, ternaryDotForm_tprod, Fin.sum_univ_two]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a00, ha00, h00⟩ := hx 0 0; obtain ⟨a10, ha10, h10⟩ := hx 1 0
    obtain ⟨a20, ha20, h20⟩ := hx 2 0; obtain ⟨a01, ha01, h01⟩ := hx 0 1
    obtain ⟨a11, ha11, h11⟩ := hx 1 1; obtain ⟨a21, ha21, h21⟩ := hx 2 1
    exact ⟨a00 * a10 * a20, Γ.mul_mem (Γ.mul_mem ha00 ha10) ha20,
      a01 * a11 * a21, Γ.mul_mem (Γ.mul_mem ha01 ha11) ha21,
      by simp [h00, h10, h20, h01, h11, h21]⟩
  · rintro ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩
    refine ⟨fun j ↦ if j = 0 then ![(γ₁ : F), (γ₂ : F)] else ![1, 1], fun j i ↦ ?_, by simp⟩
    fin_cases j <;> fin_cases i <;>
      first | exact ⟨γ₁, hγ₁, rfl⟩ | exact ⟨γ₂, hγ₂, rfl⟩ | exact ⟨1, Γ.one_mem, rfl⟩

/-- If some nonzero element `t ∈ Fˣ` is not a sum of two nonzero `s`-th powers, then
`relationForm F sharpRelation` does not cover `Fˣ` on `E^3`. -/
theorem sharpRelation_not_covering_of_not_sum_two_powers {F : Type*} [Field F] [Fintype F]
    {s : ℕ} (ht : ∃ t : F, t ≠ 0 ∧
      t ∉ { u : F | ∃ γ₁ ∈ powerSubgroup F s, ∃ γ₂ ∈ powerSubgroup F s,
        (γ₁ : F) + (γ₂ : F) = u }) :
    ¬ (∀ t : F, t ≠ 0 →
      ∃ x : Fin 3 → (Fin 2 → F), (∀ i, x i ∈ powerSubgroupSquareSet F s) ∧
        relationForm F sharpRelation (PiTensorProduct.tprod F x) = t) := by
  intro hcov; obtain ⟨t, ht0, ht_not⟩ := ht; obtain ⟨x, hxE, hxt⟩ := hcov t ht0
  exact ht_not ((sharpRelation_image_powerSubgroupSquareSet F s).subset ⟨x, hxE, hxt⟩)

namespace SharpWitness
scoped instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
scoped instance instFactPrime13 : Fact (Nat.Prime 13) := ⟨by decide⟩
end SharpWitness

open scoped SharpWitness

private lemma sharp_witness_aux (p : ℕ) [Fact (Nat.Prime p)] {s c : ℕ}
    (hs : 1 ≤ s) (hdvd : s ∣ p - 1) (hc : ((p - 1) / s) ^ 2 = c)
    (hnot : ∀ a b : (ZMod p)ˣ,
      ((a ^ s : (ZMod p)ˣ) : ZMod p) + ((b ^ s : (ZMod p)ˣ) : ZMod p) ≠ 1) :
    let E := powerSubgroupSquareSet (ZMod p) s
    E.card = c ∧ IsNonDegenerateAt (relationForm (ZMod p) sharpRelation) ⟨2, by decide⟩ ∧
      ∃ t : ZMod p, t ≠ 0 ∧ ¬ ∃ x : Fin 3 → (Fin 2 → ZMod p), (∀ i, x i ∈ E) ∧
        relationForm (ZMod p) sharpRelation (PiTensorProduct.tprod (ZMod p) x) = t := by
  refine ⟨?_, isNonDegenerateAt_sharpRelation (ZMod p) ⟨2, by decide⟩, ⟨1, one_ne_zero, ?_⟩⟩
  · simpa [ZMod.card, hc] using
      powerSubgroupSquareSet_card (F := ZMod p) (s := s) hs (by simpa [ZMod.card] using hdvd)
  · intro hcov
    rcases (sharpRelation_image_powerSubgroupSquareSet (ZMod p) s).subset hcov with
      ⟨γ₁, hγ₁, γ₂, hγ₂, hab⟩
    obtain ⟨a, rfl⟩ := mem_powerSubgroup_iff.mp hγ₁
    obtain ⟨b, rfl⟩ := mem_powerSubgroup_iff.mp hγ₂
    exact hnot a b hab

/-- Concrete inhabited witness of the sharp non-covering example for `q = 5` and `s = 2`. -/
theorem sharp_witness_q5_s2 :
    let E := powerSubgroupSquareSet (ZMod 5) 2
    E.card = 4 ∧ IsNonDegenerateAt (relationForm (ZMod 5) sharpRelation) ⟨2, by decide⟩ ∧
      ∃ t : ZMod 5, t ≠ 0 ∧ ¬ ∃ x : Fin 3 → (Fin 2 → ZMod 5), (∀ i, x i ∈ E) ∧
        relationForm (ZMod 5) sharpRelation (PiTensorProduct.tprod (ZMod 5) x) = t :=
  sharp_witness_aux 5 (by decide) (by decide) rfl (by decide)

/-- Concrete inhabited witness of the sharp non-covering example for `q = 13` and `s = 3`. -/
theorem sharp_witness_q13_s3 :
    let E := powerSubgroupSquareSet (ZMod 13) 3
    E.card = 16 ∧ IsNonDegenerateAt (relationForm (ZMod 13) sharpRelation) ⟨2, by decide⟩ ∧
      ∃ t : ZMod 13, t ≠ 0 ∧ ¬ ∃ x : Fin 3 → (Fin 2 → ZMod 13), (∀ i, x i ∈ E) ∧
        relationForm (ZMod 13) sharpRelation (PiTensorProduct.tprod (ZMod 13) x) = t :=
  sharp_witness_aux 13 (by decide) (by decide) rfl (by decide)

end SharpExample
end
end Papers.arxiv_2112_00810
