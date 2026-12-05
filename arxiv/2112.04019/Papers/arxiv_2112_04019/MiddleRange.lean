module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, "The b-symbol
   weight hierarchy of the Kasami codes", arXiv:2112.04019 (v1),
   https://arxiv.org/abs/2112.04019, DOI: https://doi.org/10.1016/j.disc.2023.113774.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2112_04019.GeneralizedHierarchy

/-!
# Kasami Codes: Middle Range `m < b ≤ 2 * m`
Formalizes Section 3.2 of `main.tex` (`m < b ≤ 2 * m`): Lemma 10 (`card_kasamiGamma1`),
`kasamiTheta_ne_zero_of_lt_two_mul`, Lemma 15 (`kasamiDelta1`–`5`, repaired `kasamiDelta4_eq`,
printed `Δ_4` counterexamples), Theorem 16 (`bSymbolNorm` middle formulas), `#T_2` bounds,
GHW attainment, Griesmer shortening, `#A_2(j)` obstruction, and the `m = 2` Example.
## Source correspondence
* `main.tex` (`arXiv:2112.04019v1`): Section 3.2 (`726-1075`).
-/
public section
namespace Papers.arxiv_2112_04019
open Finset TauCeti
private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma two_pow_add_eq {R : Type*} [Semiring R] {a c d : ℕ} (h : a + c = d) :
    (2 : R) ^ a * (2 : R) ^ c = (2 : R) ^ d := by rw [← pow_add, h]
private lemma norm_ne_zero {m : ℕ} {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {x : K} (hx : x ≠ 0) : Algebra.norm F x ≠ 0 := fun h0 ↦
  pow_ne_zero (2 ^ m + 1) hx (by simpa [h0] using (algebraMap_norm_eq_pow_succ hm hF hK x).symm)
private lemma two_mul_pow_sub1 {n : ℕ} (hn : 1 ≤ n) : 2 * (2 : ℤ) ^ (n - 1) = (2 : ℤ) ^ n := by
  conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
private lemma two_pow_two_mul_sub1 {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℤ) ^ (2 * m - 1) = 2 * (2 : ℤ) ^ (m - 1) * (2 : ℤ) ^ (m - 1) := by
  rw [← two_pow_add_eq (R := ℤ) (show m + (m - 1) = 2 * m - 1 by omega), ← two_mul_pow_sub1 hm]
private lemma sum_Icc_sub_mul_two_pow_full {b : ℕ} (hb : 1 ≤ b) :
    ∑ j ∈ Icc 1 (b - 1), ((b : ℤ) - j) * (2 : ℤ) ^ (j - 1) = (2 : ℤ) ^ b - b - 1 := by
  rw [sum_Icc_sub_mul_two_pow_int b (b - 1),
    show (b : ℤ) - ((b - 1 : ℕ) : ℤ) + 1 = 2 by zify [hb]; ring, two_mul_pow_sub1 hb]
private lemma sum_Icc_split_mid {M : Type*} [AddCommMonoid M] {m b : ℕ} (hm : 1 ≤ m)
    (hmb : m < b) (g : ℕ → M) : ∑ j ∈ Icc 1 (b - 1), g j =
      (∑ j ∈ Icc 1 (m - 1), g j) + g m + ∑ j ∈ Icc (m + 1) (b - 1), g j := by
  have h1 : Icc 1 (b - 1) = Icc 1 m ∪ Icc (m + 1) (b - 1) := by ext; simp; omega
  rw [h1, sum_union (disjoint_left.mpr fun j a c ↦ by simp only [mem_Icc] at a c; omega)]
  congr 1; conv_lhs => rw [← Nat.sub_add_cancel hm]
  rw [sum_Icc_succ_top (by omega), Nat.sub_add_cancel hm]
private lemma sum_Icc_sub_mul_two_pow_sub {m b : ℕ} (hmb : m < b) :
    ∑ j ∈ Icc (m + 1) (b - 1), ((b : ℤ) - j) * (2 : ℤ) ^ (j - m - 1) =
      (2 : ℤ) ^ (b - m) - ((b : ℤ) - m) - 1 := by
  refine mul_left_cancel₀ (by positivity : (2 : ℤ) ^ m ≠ 0) ?_
  have hfull := sum_Icc_sub_mul_two_pow_full (by omega : 1 ≤ b)
  rw [show Icc 1 (b - 1) = Icc 1 m ∪ Icc (m + 1) (b - 1) by ext; simp; omega,
    sum_union (disjoint_left.mpr fun j a c ↦ by simp only [mem_Icc] at a c; omega),
    sum_Icc_sub_mul_two_pow_int b m] at hfull
  rw [mul_sum, sum_congr rfl fun j hj ↦ by
    have := (mem_Icc.mp hj).1
    rw [mul_left_comm, two_pow_add_eq (show m + (j - m - 1) = j - 1 by omega)]]
  linear_combination hfull - two_pow_add_eq (R := ℤ) (show m + (b - m) = b by omega)
private lemma card_univ_fin_zmod2 (n : ℕ) : (univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
  rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
private lemma kasamiWord_one_ne_zero {m : ℕ} {F K : Type*} [Field F] [Fintype F] [Field K]
    [Fintype K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] (hm : 1 ≤ m)
    (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K}
    (hθ : IsPrimitiveRoot θ (kasamiLength m)) (β : F) : kasamiWord m (F := F) θ (1, β) ≠ 0 :=
  fun h ↦ one_ne_zero ((kasamiWord_eq_zero_iff hm hF hK hθ 1 β).mp h).1
/-! ### Lemma 10 and nonvanishing of `Θ_j` for `1 ≤ j < 2 * m` -/
section Lemma10
/-- **Lemma 10**: `#Γ_1(j) = 0` (`j < m`), `1` (`j = m`), or `2^(j-m-1)`. -/
theorem card_kasamiGamma1 {m j : ℕ} {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [Algebra (ZMod 2) F] [Algebra F K] (hm : 1 ≤ m)
    (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K}
    (hθ : IsPrimitiveRoot θ (kasamiLength m)) (hj : 1 ≤ j) :
    (kasamiGamma1 F θ j).card = if j < m then 0 else if j = m then 1 else 2 ^ (j - m - 1) := by
  obtain ⟨hη_int, hη_deg⟩ := natDegree_minpoly_of_isPrimitiveRoot hm hF
    (isPrimitiveRoot_kasamiEta hm hF hK hθ)
  have hc := card_filter_monic_const_one_aeval_eq_zero (kasamiEta_ne_zero hm hF hK hθ) hη_int hj
  rw [hη_deg] at hc; rw [kasamiGamma1_def]; simp_rw [kasamiOmega_def]; exact hc
/-- For `1 ≤ j < 2 * m`, `kasamiTheta θ j u ≠ 0` for all `u : Fin (j - 1) → ZMod 2`. -/
theorem kasamiTheta_ne_zero_of_lt_two_mul {m j : ℕ} {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] (hm : 1 ≤ m) (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K}
    (hθ : IsPrimitiveRoot θ (kasamiLength m)) (hj1 : 1 ≤ j) (hj2m : j < 2 * m)
    (u : Fin (j - 1) → ZMod 2) : kasamiTheta θ j u ≠ 0 := by
  classical
  obtain ⟨hθ_int, hθ_deg⟩ := natDegree_minpoly_of_isPrimitiveRoot (by omega) hK
    (by rwa [← kasamiLength_def] : IsPrimitiveRoot θ (2 ^ (2 * m) - 1))
  have hc := card_filter_monic_const_one_aeval_eq_zero (hθ.ne_zero (kasamiLength_pos hm).ne')
    hθ_int hj1
  simp only [hθ_deg, hj2m, ↓reduceIte, card_eq_zero, filter_eq_empty_iff] at hc
  exact fun h0 ↦ hc (mem_univ u) (by simpa [kasamiTheta_def] using h0)
end Lemma10
/-! ### Lemma 15: `Δ_1`–`Δ_5` and repaired `Δ_4` -/
section Lemma15
variable (F K : Type*) [Field F] [Field K] [Fintype K] [DecidableEq K]
  [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
/-- The auxiliary grouped exponential sum `Δ_1` (`main.tex:769`). -/
noncomputable def kasamiDelta1 (m : ℕ) (θ : K) (α : K) (β : F) : ℤ :=
  ∑ j ∈ Icc 1 (m - 1), ((m + 1 : ℤ) - j) * ∑ u : Fin (j - 1) → ZMod 2,
    kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u)
/-- Definitional expansion of `kasamiDelta1`. -/
theorem kasamiDelta1_def (m : ℕ) (θ : K) (α : K) (β : F) : kasamiDelta1 F K m θ α β =
    ∑ j ∈ Finset.Icc 1 (m - 1), ((m + 1 : ℤ) - j) * ∑ u : Fin (j - 1) → ZMod 2,
      kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u) := by rfl
/-- The auxiliary grouped exponential sum `Δ_2` (`main.tex:771`). -/
noncomputable def kasamiDelta2 (m : ℕ) (θ : K) (α : K) (β : F) : ℤ := ∑ u : Fin (m - 1) → ZMod 2,
  kasamiCharSum F K (α * kasamiTheta θ m u) (β * kasamiOmega F θ m u)
/-- Definitional expansion of `kasamiDelta2`. -/
theorem kasamiDelta2_def (m : ℕ) (θ : K) (α : K) (β : F) : kasamiDelta2 F K m θ α β =
    ∑ u : Fin (m - 1) → ZMod 2,
      kasamiCharSum F K (α * kasamiTheta θ m u) (β * kasamiOmega F θ m u) := by rfl
/-- The auxiliary grouped exponential sum `Δ_3` (`main.tex:774`). -/
noncomputable def kasamiDelta3 (m b : ℕ) (θ : K) (α : K) (β : F) : ℤ :=
  ∑ j ∈ Icc 1 (m - 1), ((b : ℤ) - j) * ∑ u : Fin (j - 1) → ZMod 2,
    kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u)
/-- Definitional expansion of `kasamiDelta3`. -/
theorem kasamiDelta3_def (m b : ℕ) (θ : K) (α : K) (β : F) : kasamiDelta3 F K m b θ α β =
    ∑ j ∈ Finset.Icc 1 (m - 1), ((b : ℤ) - j) * ∑ u : Fin (j - 1) → ZMod 2,
      kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u) := by rfl
/-- The auxiliary grouped exponential sum `Δ_4` (`main.tex:776`). -/
noncomputable def kasamiDelta4 (m b : ℕ) (θ : K) (α : K) (β : F) : ℤ := ((b : ℤ) - m) *
  ∑ u : Fin (m - 1) → ZMod 2, kasamiCharSum F K (α * kasamiTheta θ m u) (β * kasamiOmega F θ m u)
/-- Definitional expansion of `kasamiDelta4`. -/
theorem kasamiDelta4_def (m b : ℕ) (θ : K) (α : K) (β : F) : kasamiDelta4 F K m b θ α β =
    ((b : ℤ) - m) * ∑ u : Fin (m - 1) → ZMod 2,
      kasamiCharSum F K (α * kasamiTheta θ m u) (β * kasamiOmega F θ m u) := by rfl
/-- The auxiliary grouped exponential sum `Δ_5` (`main.tex:778`). -/
noncomputable def kasamiDelta5 (m b : ℕ) (θ : K) (α : K) (β : F) : ℤ :=
  ∑ j ∈ Icc (m + 1) (b - 1), ((b : ℤ) - j) * ∑ u : Fin (j - 1) → ZMod 2,
    kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u)
/-- Definitional expansion of `kasamiDelta5`. -/
theorem kasamiDelta5_def (m b : ℕ) (θ : K) (α : K) (β : F) : kasamiDelta5 F K m b θ α β =
    ∑ j ∈ Finset.Icc (m + 1) (b - 1), ((b : ℤ) - j) * ∑ u : Fin (j - 1) → ZMod 2,
      kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u) := by rfl
end Lemma15
private lemma sum_kasamiCharSum_lt_two_mul {m j : ℕ} {F K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K]
    [Algebra F K] [IsScalarTower (ZMod 2) F K] (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hj1 : 1 ≤ j) (hj2m : j < 2 * m) {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) :
    ∑ u : Fin (j - 1) → ZMod 2,
        kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u) =
      -((2 : ℤ) ^ m + 1) * (2 : ℤ) ^ (j - 1) + (2 : ℤ) ^ m * ((kasamiGamma1 F θ j).card : ℤ) +
        (2 : ℤ) ^ (m + 1) * ((kasamiT2 F θ j α β).card : ℤ) := by
  have hpt (u : Fin (j - 1) → ZMod 2) : kasamiCharSum F K (α * kasamiTheta θ j u)
      (β * kasamiOmega F θ j u) = (-((2 : ℤ) ^ m + 1) + if u ∈ kasamiGamma1 F θ j then
        (2 : ℤ) ^ m else 0) + if u ∈ kasamiT2 F θ j α β then (2 : ℤ) ^ (m + 1) else 0 := by
    by_cases hΓ : u ∈ kasamiGamma1 F θ j
    · have hΩ := (mem_kasamiGamma1_iff F).mp hΓ
      have hT : u ∉ kasamiT2 F θ j α β := fun h ↦ ((mem_kasamiT2_iff F).mp h).1 hΩ
      rw [hΩ, mul_zero, kasamiCharSum_eq F K hm hF hK]
      simp [hΓ, hT, mul_ne_zero hα (kasamiTheta_ne_zero_of_lt_two_mul hm hK hθ hj1 hj2m u)]
    · have hΩ : kasamiOmega F θ j u ≠ 0 := mt (mem_kasamiGamma1_iff F).mpr hΓ
      rw [kasamiCharSum_eq F K hm hF hK, map_mul, ← div_mul_div_comm]
      by_cases hT : u ∈ kasamiT2 F θ j α β
      · simp [hΓ, hT, mul_ne_zero hβ hΩ, ((mem_kasamiT2_iff F).mp hT).2, pow_succ]; ring
      · have htr0 := (zmod2_cases _).resolve_right fun h1 ↦ hT ((mem_kasamiT2_iff F).mpr ⟨hΩ, h1⟩)
        simp [hΓ, hT, mul_ne_zero hβ hΩ, htr0]; ring
  simp_rw [hpt, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, card_univ_fin_zmod2,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; rw [pow_succ' (2 : ℤ) m]; ring
section Lemma15Evals
variable {m b : ℕ} {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
  [DecidableEq K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
  [IsScalarTower (ZMod 2) F K]
/-- **Lemma 15, `Δ_3`**: evaluation for `1 ≤ m` and `α ≠ 0, β ≠ 0`. -/
theorem kasamiDelta3_eq (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (b : ℕ) {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) : kasamiDelta3 F K m b θ α β =
      -((b : ℤ) - m + 2) * 2 ^ (2 * m - 1) + (m + b) * 2 ^ (m - 1) + b + 1 + 2 ^ (m + 1) *
        ∑ j ∈ Finset.Icc 1 (m - 1), ((b : ℤ) - j) * (kasamiT2 F θ j α β).card := by
  have hsum : kasamiDelta3 F K m b θ α β =
      ∑ j ∈ Icc 1 (m - 1), (-((2 : ℤ) ^ m + 1) * (((b : ℤ) - j) * (2 : ℤ) ^ (j - 1)) +
        (2 : ℤ) ^ (m + 1) * (((b : ℤ) - j) * ((kasamiT2 F θ j α β).card : ℤ))) := by
    rw [kasamiDelta3_def]; refine sum_congr rfl fun j hj ↦ ?_
    have hm1 := mem_Icc.mp hj; have hg := card_kasamiGamma1 hm hF hK hθ hm1.1
    simp only [show j < m by omega, ↓reduceIte] at hg
    rw [sum_kasamiCharSum_lt_two_mul hm hF hK hθ hm1.1 (by omega) hα hβ, hg]; norm_num; ring
  rw [hsum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_Icc_sub_mul_two_pow_int,
    show ((b : ℤ) - ((m - 1 : ℕ) : ℤ) + 1) = (b : ℤ) - m + 2 by zify [hm]; ring,
    ← two_mul_pow_sub1 hm]; nlinarith [two_pow_two_mul_sub1 hm]
/-- **Lemma 15, `Δ_1`**: evaluation for `1 ≤ m` and `α ≠ 0, β ≠ 0`. -/
theorem kasamiDelta1_eq (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) : kasamiDelta1 F K m θ α β =
      -3 * 2 ^ (2 * m - 1) + (2 * m + 1) * 2 ^ (m - 1) + m + 2 + 2 ^ (m + 1) *
        ∑ j ∈ Finset.Icc 1 (m - 1), ((m + 1 : ℤ) - j) * (kasamiT2 F θ j α β).card := by
  rw [show kasamiDelta1 F K m θ α β = kasamiDelta3 F K m (m + 1) θ α β from rfl,
    kasamiDelta3_eq hm hF hK hθ (m + 1) hα hβ]; push_cast; ring
/-- **Lemma 15, `Δ_2`**: evaluation for `1 ≤ m` and `α ≠ 0, β ≠ 0`. -/
theorem kasamiDelta2_eq (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) : kasamiDelta2 F K m θ α β =
      -2 ^ (2 * m - 1) + 2 ^ (m - 1) + 2 ^ (m + 1) * (kasamiT2 F θ m α β).card := by
  have hg := card_kasamiGamma1 hm hF hK hθ hm; simp only [lt_irrefl, ↓reduceIte] at hg
  rw [kasamiDelta2_def, sum_kasamiCharSum_lt_two_mul hm hF hK hθ hm (by omega) hα hβ, hg,
    Nat.cast_one, mul_one, ← two_mul_pow_sub1 hm]; nlinarith [two_pow_two_mul_sub1 hm]
/-- **Lemma 15, repaired `Δ_4`**: `+(b - m) * 2 ^ (m - 1)` instead of printed
`-(b - m) * 2 ^ (m - 1)` (`main.tex:792`), since `Δ_4 = (b - m) * Δ_2`. -/
theorem kasamiDelta4_eq (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (b : ℕ) {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) :
    kasamiDelta4 F K m b θ α β = -((b : ℤ) - m) * 2 ^ (2 * m - 1) + ((b : ℤ) - m) * 2 ^ (m - 1) +
      ((b : ℤ) - m) * 2 ^ (m + 1) * (kasamiT2 F θ m α β).card := by
  rw [show kasamiDelta4 F K m b θ α β = ((b : ℤ) - m) * kasamiDelta2 F K m θ α β from rfl,
    kasamiDelta2_eq hm hF hK hθ hα hβ]; ring
/-- **Lemma 15, `Δ_5`**: evaluation for `1 ≤ m < b ≤ 2 * m` and `α ≠ 0, β ≠ 0`. -/
theorem kasamiDelta5_eq (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hmb : m < b) (hb2m : b ≤ 2 * m) {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) :
    kasamiDelta5 F K m b θ α β = -2 ^ (b + m) + ((b : ℤ) - m + 1) * 2 ^ (2 * m) + 2 ^ (m + 1) *
      ∑ j ∈ Finset.Icc (m + 1) (b - 1), ((b : ℤ) - j) * (kasamiT2 F θ j α β).card := by
  have hsum : kasamiDelta5 F K m b θ α β =
      ∑ j ∈ Icc (m + 1) (b - 1), (-(2 : ℤ) ^ (2 * m) * (((b : ℤ) - j) * (2 : ℤ) ^ (j - m - 1)) +
        (2 : ℤ) ^ (m + 1) * (((b : ℤ) - j) * ((kasamiT2 F θ j α β).card : ℤ))) := by
    rw [kasamiDelta5_def]; refine sum_congr rfl fun j hj ↦ ?_
    have hm1 := mem_Icc.mp hj; have hg := card_kasamiGamma1 hm hF hK hθ (by omega : 1 ≤ j)
    simp only [show ¬ j < m by omega, show j ≠ m by omega, ↓reduceIte] at hg
    rw [sum_kasamiCharSum_lt_two_mul hm hF hK hθ (by omega) (by omega) hα hβ, hg, Nat.cast_pow,
      Nat.cast_ofNat, ← two_pow_add_eq (R := ℤ) (show m + (j - m - 1) = j - 1 by omega),
      ← two_pow_add_eq (R := ℤ) (two_mul m).symm]; ring
  rw [hsum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_Icc_sub_mul_two_pow_sub hmb, neg_mul,
    mul_sub, mul_sub, mul_one, two_pow_add_eq (R := ℤ) (show 2 * m + (b - m) = b + m by omega)]
  ring
/-- **Counterexample to printed `Δ_4` (`main.tex:792`)**: `kasamiDelta4` exceeds printed RHS. -/
theorem kasamiDelta4_ne_printed (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hmb : m < b) {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) :
    let printed : ℤ := -((b : ℤ) - m) * 2 ^ (2 * m - 1) - ((b : ℤ) - m) * 2 ^ (m - 1) +
      ((b : ℤ) - m) * 2 ^ (m + 1) * (kasamiT2 F θ m α β).card
    kasamiDelta4 F K m b θ α β - printed = 2 * ((b : ℤ) - m) * 2 ^ (m - 1) ∧
      0 < 2 * ((b : ℤ) - m) * 2 ^ (m - 1) ∧ kasamiDelta4 F K m b θ α β ≠ printed := by
  intro printed
  have hdiff : kasamiDelta4 F K m b θ α β - printed = 2 * ((b : ℤ) - m) * 2 ^ (m - 1) := by
    rw [kasamiDelta4_eq hm hF hK hθ b hα hβ]; dsimp only [printed]; ring
  have hpos : (0 : ℤ) < 2 * ((b : ℤ) - m) * 2 ^ (m - 1) :=
    mul_pos (mul_pos (by omega) (by omega)) (by positivity)
  exact ⟨hdiff, hpos, fun heq ↦ by rw [heq, sub_self] at hdiff; linarith⟩
/-- Explicit genuine-carrier witness at `m = 2, b = 3` refuting the printed `Δ_4` sign. -/
theorem exists_kasamiDelta4_ne_printed :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : Algebra (ZMod 2) F)
      (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Algebra (ZMod 2) K)
      (_ : Algebra F K) (_ : IsScalarTower (ZMod 2) F K) (θ : K) (α : K) (β : F),
      Fintype.card F = 2 ^ 2 ∧ Fintype.card K = 2 ^ (2 * 2) ∧ IsPrimitiveRoot θ (kasamiLength 2) ∧
        α ≠ 0 ∧ β ≠ 0 ∧ kasamiDelta4 F K 2 3 θ α β ≠
          -((3 : ℤ) - 2) * 2 ^ (2 * 2 - 1) - ((3 : ℤ) - 2) * 2 ^ (2 - 1) +
            ((3 : ℤ) - 2) * 2 ^ (2 + 1) * (kasamiT2 F θ 2 α β).card := by
  obtain ⟨F, _, _, _, _, K, _, _, _, _, _, _, θ, hF, hK, hθ⟩ :=
    exists_kasamiFields (m := 2) (by omega)
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, K, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, θ, 1, 1, hF, hK,
    hθ, one_ne_zero, one_ne_zero, (kasamiDelta4_ne_printed (m := 2) (b := 3) (by omega) hF hK hθ
      (by omega) (one_ne_zero : (1 : K) ≠ 0) (one_ne_zero : (1 : F) ≠ 0)).2.2⟩
end Lemma15Evals
/-! ### Theorem 16: `w_b(c(α, β))` for `m < b ≤ 2 * m` -/
section Theorem16
variable {m b : ℕ} {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
  [DecidableEq K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
  [IsScalarTower (ZMod 2) F K]
/-- **Theorem 16, boundary cases**: `w_b(c(α, β))` for `α = 0 ∨ β = 0`. -/
theorem bSymbolNorm_kasamiWord_middle_of_zero_or
    (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hmb : m < b) (hb2m : b ≤ 2 * m) (α : K) (β : F) (h0 : α = 0 ∨ β = 0) :
    bSymbolWeight b (kasamiWord m θ (α, β)) =
      if α = 0 then if β = 0 then 0 else 2 ^ (2 * m) - 1 else (2 ^ b - 1) * 2 ^ (2 * m - b) := by
  have hb1 : 1 ≤ b := by omega
  have h2b_ne : (2 : ℤ) ^ b ≠ 0 := by positivity
  by_cases hα : α = 0
  · subst hα; by_cases hβ : β = 0
    · subst hβ; simp only [↓reduceIte]
      change bSymbolWeight b (kasamiWord m (F := F) θ 0) = 0; simp
    · simp only [↓reduceIte, hβ]
      have hT4 := two_pow_mul_bSymbolNorm_kasamiWord hm hF hK hθ hb1 (0 : K) β
      have hnorm0 : Algebra.norm F (0 : K) = 0 := (algebraMap F K).injective (by
        rw [algebraMap_norm_eq_pow_succ hm hF hK, zero_pow (Nat.succ_ne_zero _), map_zero])
      have hsumG : ∑ j ∈ Icc 1 (b - 1), ((b : ℤ) - j) * ((kasamiGamma1 F θ j).card : ℤ) =
          (2 : ℤ) ^ (b - m) - 1 := by
        have hgm := card_kasamiGamma1 hm hF hK hθ hm; simp only [lt_irrefl, ↓reduceIte] at hgm
        rw [sum_Icc_split_mid hm hmb, sum_eq_zero fun j hj ↦ by
            have := (mem_Icc.mp hj).2
            simp [card_kasamiGamma1 hm hF hK hθ (mem_Icc.mp hj).1, show j < m by omega],
          zero_add, sum_congr rfl fun j hj ↦ by
            have := mem_Icc.mp hj; have hg := card_kasamiGamma1 hm hF hK hθ (by omega : 1 ≤ j)
            simp only [show ¬ j < m by omega, show j ≠ m by omega, ↓reduceIte] at hg
            rw [hg, Nat.cast_pow, Nat.cast_ofNat],
          sum_Icc_sub_mul_two_pow_sub hmb, hgm, Nat.cast_one, mul_one]; ring
      have hsum0 : ∑ j ∈ Icc 1 (b - 1), ((b : ℤ) - j) * ∑ u : Fin (j - 1) → ZMod 2,
            kasamiCharSum F K (0 * kasamiTheta θ j u) (β * kasamiOmega F θ j u) =
          ∑ j ∈ Icc 1 (b - 1), (-((2 : ℤ) ^ m + 1) * (((b : ℤ) - j) * (2 : ℤ) ^ (j - 1)) +
            ((2 : ℤ) ^ (2 * m) + (2 : ℤ) ^ m) * (((b : ℤ) - j) *
              ((kasamiGamma1 F θ j).card : ℤ))) := sum_congr rfl fun j _ ↦ by
        have hpt (u : Fin (j - 1) → ZMod 2) : kasamiCharSum F K (0 * kasamiTheta θ j u)
            (β * kasamiOmega F θ j u) = -((2 : ℤ) ^ m + 1) +
              if u ∈ kasamiGamma1 F θ j then (2 : ℤ) ^ (2 * m) + 2 ^ m else 0 := by
          by_cases hΓ : u ∈ kasamiGamma1 F θ j
          · rw [zero_mul, (mem_kasamiGamma1_iff F).mp hΓ, mul_zero,
              kasamiCharSum_eq F K hm hF hK]; simp [hΓ]; ring
          · rw [zero_mul, kasamiCharSum_eq F K hm hF hK, hnorm0, zero_div, map_zero]
            simp [hΓ, mul_ne_zero hβ (mt (mem_kasamiGamma1_iff F).mpr hΓ)]; ring
        simp_rw [hpt, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, card_univ_fin_zmod2,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; rw [show 2 * m = m * 2 by ring]; ring
      rw [show kasamiCharSum F K (0 : K) β = -(2 : ℤ) ^ m - 1 by
          rw [kasamiCharSum_eq F K hm hF hK, hnorm0, zero_div, map_zero]; simp [hβ],
        hsum0, sum_add_distrib, ← mul_sum, ← mul_sum, sum_Icc_sub_mul_two_pow_full hb1, hsumG]
        at hT4
      have hsub : ((2 : ℤ) ^ (2 * m) + (2 : ℤ) ^ m) * (2 : ℤ) ^ (b - m) =
          ((2 : ℤ) ^ m + 1) * (2 : ℤ) ^ b := by
        rw [← two_pow_add_eq (R := ℤ) (two_mul m).symm, add_mul, mul_assoc,
          two_pow_add_eq (show m + (b - m) = b by omega)]; ring
      zify [Nat.one_le_pow (2 * m) 2 (by omega)]
      exact mul_left_cancel₀ h2b_ne (by rw [hT4]; linear_combination -hsub)
  · have hβ : β = 0 := h0.resolve_left hα; subst hβ; simp only [hα, ↓reduceIte]
    have hT4 := two_pow_mul_bSymbolNorm_kasamiWord hm hF hK hθ hb1 α (0 : F)
    have hsum1 : ∑ j ∈ Icc 1 (b - 1), ((b : ℤ) - j) * ∑ u : Fin (j - 1) → ZMod 2,
          kasamiCharSum F K (α * kasamiTheta θ j u) (0 * kasamiOmega F θ j u) =
        ∑ j ∈ Icc 1 (b - 1), -(((b : ℤ) - j) * (2 : ℤ) ^ (j - 1)) := sum_congr rfl fun j hj ↦ by
      have hm1 := mem_Icc.mp hj
      rw [sum_congr rfl fun u _ ↦ show kasamiCharSum F K (α * kasamiTheta θ j u)
          (0 * kasamiOmega F θ j u) = -1 by
        rw [zero_mul, kasamiCharSum_eq F K hm hF hK]
        simp [mul_ne_zero hα (kasamiTheta_ne_zero_of_lt_two_mul hm hK hθ hm1.1 (by omega) u)]]
      simp [sum_const]
    rw [show kasamiCharSum F K α (0 : F) = -1 by rw [kasamiCharSum_eq F K hm hF hK]; simp [hα],
      hsum1, sum_neg_distrib, sum_Icc_sub_mul_two_pow_full hb1] at hT4
    zify [Nat.one_le_pow b 2 (by omega)]; refine mul_left_cancel₀ h2b_ne ?_
    rw [hT4, ← two_pow_add_eq (R := ℤ) (show b + (2 * m - b) = 2 * m by omega)]; ring
/-- **Theorem 16, generic `ℤ` identity**: exact formula for
`2^b * w_b(c(α, β))` when `m < b ≤ 2 * m` and `α ≠ 0, β ≠ 0`. -/
theorem two_pow_mul_bSymbolNorm_kasamiWord_middle
    (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hmb : m < b) (hb2m : b ≤ 2 * m) {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) :
    (2 : ℤ) ^ b * (bSymbolWeight b (kasamiWord m θ (α, β)) : ℤ) =
      (2 : ℤ) ^ b * (2 ^ (2 * m) + 2 ^ m - 1 : ℤ) - 2 ^ (2 * m) -
        (b : ℤ) * (kasamiCharSum F K α β + 2 ^ m + 1) -
        2 ^ (m + 1) * ∑ j ∈ Finset.Icc 1 (b - 1), ((b : ℤ) - j) * (kasamiT2 F θ j α β).card := by
  have hT4 := two_pow_mul_bSymbolNorm_kasamiWord hm hF hK hθ (by omega : 1 ≤ b) α β
  rw [sum_Icc_split_mid hm hmb, ← kasamiDelta3_def, ← kasamiDelta4_def, ← kasamiDelta5_def,
    kasamiDelta3_eq hm hF hK hθ b hα hβ, kasamiDelta4_eq hm hF hK hθ b hα hβ,
    kasamiDelta5_eq hm hF hK hθ hmb hb2m hα hβ] at hT4
  rw [hT4, pow_add (2 : ℤ) b m, (two_mul_pow_sub1 (by omega : 1 ≤ 2 * m)).symm,
    (two_mul_pow_sub1 hm).symm, sum_Icc_split_mid hm hmb (fun j ↦ ((b : ℤ) - j) * _)]; ring
/-- **Theorem 16, `ℚ` formula**: division by `2 ^ b` for `m < b ≤ 2 * m` and
`α ≠ 0, β ≠ 0`. -/
theorem bSymbolNorm_kasamiWord_middle_rat
    (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hmb : m < b) (hb2m : b ≤ 2 * m) {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) :
    (bSymbolWeight b (kasamiWord m θ (α, β)) : ℚ) =
      2 ^ (2 * m) + 2 ^ m - 2 ^ (2 * m - b) - 1 -
        (b : ℚ) * (kasamiCharSum F K α β + 2 ^ m + 1) / 2 ^ b - (1 / (2 : ℚ) ^ (b - m - 1)) *
          ∑ j ∈ Finset.Icc 1 (b - 1), ((b - j : ℕ) : ℚ) * (kasamiT2 F θ j α β).card := by
  have hc := congrArg (Int.cast : ℤ → ℚ)
    (two_pow_mul_bSymbolNorm_kasamiWord_middle hm hF hK hθ hmb hb2m hα hβ); push_cast at hc
  rw [sum_congr rfl fun j hj ↦ by rw [← Nat.cast_sub (by have := mem_Icc.mp hj; omega)]] at hc
  refine mul_left_cancel₀ (by positivity : (2 : ℚ) ^ b ≠ 0) ?_
  rw [hc, ← two_pow_add_eq (R := ℚ) (show b + (2 * m - b) = 2 * m by omega)]; field_simp
  rw [← two_pow_add_eq (R := ℚ) (show m + 1 + (b - m - 1) = b by omega)]; ring
end Theorem16
/-! ### `#T_2` upper bound, GHW attainment, Griesmer shortening, and `#A_2` obstruction -/
section BoundsAndGriesmer
/-- Trivial upper bound on `#T_2(j; α, β)` (`main.tex:1014-1020`). -/
def kasamiT2Bound (m j : ℕ) : ℕ :=
  if j < m then 2 ^ (j - 1) else if j = m then 2 ^ (m - 1) - 1 else 2 ^ (j - 1) - 2 ^ (j - m - 1)
/-- Definitional expansion of `kasamiT2Bound`. -/
theorem kasamiT2Bound_def (m j : ℕ) : kasamiT2Bound m j =
    if j < m then 2 ^ (j - 1) else if j = m then 2 ^ (m - 1) - 1 else 2 ^ (j - 1) - 2 ^ (j - m - 1)
  := by rfl
private lemma card_sdiff_kasamiGamma1 {m j : ℕ} {F K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] [Fintype K] [Algebra (ZMod 2) F] [Algebra F K]
    (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (hj : 1 ≤ j) :
    (Finset.univ \ kasamiGamma1 F θ j).card = kasamiT2Bound m j := by
  have hs := card_sdiff_add_card_eq_card (subset_univ (kasamiGamma1 F θ j))
  rw [card_univ_fin_zmod2, card_kasamiGamma1 hm hF hK hθ hj] at hs
  rw [kasamiT2Bound_def]; split_ifs at hs ⊢ with h1 h2
  · omega
  · subst h2; have := Nat.one_le_pow (j - 1) 2 (by omega); omega
  · have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : j - m - 1 ≤ j - 1); omega
/-- `#T_2(j; α, β) ≤ kasamiT2Bound m j` for every `1 ≤ j`. -/
theorem card_kasamiT2_le {m j : ℕ} {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (hj : 1 ≤ j) (α : K) (β : F) :
    (kasamiT2 F θ j α β).card ≤ kasamiT2Bound m j := by
  rw [← card_sdiff_kasamiGamma1 hm hF hK hθ hj, kasamiT2_def]
  exact card_le_card (filter_subset _ _)
/-- **Attainment of `d_b(C) = d_b^GHW(C)` (`main.tex:1022-1047`)**. -/
theorem bSymbolNorm_eq_genHammingWeight_of_T2_eq_bound
    {m b : ℕ} {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    [IsScalarTower (ZMod 2) F K] (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hmb : m < b) (hb2m : b ≤ 2 * m) {α₀ : K} (hα₀ : α₀ ≠ 0) {β₀ : F} (hβ₀ : β₀ ≠ 0)
    (hS : kasamiCharSum F K α₀ β₀ = 2 ^ m - 1)
    (hT2 : ∀ j ∈ Finset.Icc 1 (b - 1), (kasamiT2 F θ j α₀ β₀).card = kasamiT2Bound m j) :
    bSymbolWeight b (kasamiWord m θ (α₀, β₀)) =
      2 ^ (2 * m) - 2 ^ m - 2 ^ (2 * m - b) + 1 ∧
      bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) =
        generalizedHammingWeight (kasamiCode m (F := F) θ) b ∧
      bSymbolWeight b (kasamiWord m θ (α₀, β₀)) =
        bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) := by
  have hb1 : 1 ≤ b := by omega
  have hmid := two_pow_mul_bSymbolNorm_kasamiWord_middle hm hF hK hθ hmb hb2m hα₀ hβ₀
  have hsumB : ∑ j ∈ Icc 1 (b - 1), ((b : ℤ) - j) * (kasamiT2Bound m j : ℤ) =
      (2 : ℤ) ^ b - (2 : ℤ) ^ (b - m) - (b : ℤ) := by
    rw [sum_Icc_split_mid hm hmb (fun j ↦ ((b : ℤ) - j) * (kasamiT2Bound m j : ℤ)),
      sum_congr rfl fun j hj ↦ show ((b : ℤ) - j) * (kasamiT2Bound m j : ℤ) =
          ((b : ℤ) - j) * (2 : ℤ) ^ (j - 1) by
        simp [kasamiT2Bound_def, show j < m by have := (mem_Icc.mp hj).2; omega],
      show ((b : ℤ) - m) * (kasamiT2Bound m m : ℤ) = ((b : ℤ) - m) * (2 : ℤ) ^ (m - 1) -
        ((b : ℤ) - m) by simp [kasamiT2Bound_def, Nat.one_le_pow (m - 1) 2 (by omega)]; ring,
      sum_congr rfl fun j hj ↦ show ((b : ℤ) - j) * (kasamiT2Bound m j : ℤ) =
          ((b : ℤ) - j) * (2 : ℤ) ^ (j - 1) - ((b : ℤ) - j) * (2 : ℤ) ^ (j - m - 1) by
        have := mem_Icc.mp hj
        simp only [kasamiT2Bound_def, show ¬ j < m by omega, show j ≠ m by omega, ↓reduceIte]
        rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega))]; push_cast; ring,
      sum_sub_distrib, sum_Icc_sub_mul_two_pow_sub hmb]
    linarith [(sum_Icc_split_mid hm hmb (fun j ↦ ((b : ℤ) - j) * (2 : ℤ) ^ (j - 1))).symm.trans
      (sum_Icc_sub_mul_two_pow_full hb1)]
  have h2mb_le : 2 ^ (2 * m - b) ≤ 2 ^ (2 * m) - 2 ^ m := Nat.le_sub_of_add_le (by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 * m - b ≤ m)
    have := (Nat.pow_le_pow_right (by omega) hm).trans_eq' (by norm_num : 2 ^ 1 = 2)
    nlinarith [show 2 ^ (2 * m) = 2 ^ m * 2 ^ m by rw [two_mul, pow_add]])
  have hw_eq : bSymbolWeight b (kasamiWord m θ (α₀, β₀)) =
      2 ^ (2 * m) - 2 ^ m - 2 ^ (2 * m - b) + 1 := by
    zify [Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : m ≤ 2 * m), h2mb_le]
    refine mul_left_cancel₀ (by positivity : (2 : ℤ) ^ b ≠ 0) ?_
    rw [sum_congr rfl fun j hj ↦ by rw [hT2 j hj], hsumB, hS] at hmid
    rw [hmid, pow_succ' (2 : ℤ) m, ← two_pow_add_eq (R := ℤ) (show b + (2 * m - b) = 2 * m by
      omega)]; ring_nf; rw [two_pow_add_eq (R := ℤ) (show m + (b - m) = b by omega)]; ring
  have hghw : generalizedHammingWeight (kasamiCode m (F := F) θ) b =
      2 ^ (2 * m) - 2 ^ m - 2 ^ (2 * m - b) + 1 := by
    rw [genHammingWeight_kasamiCode hm hF hK hθ hb1 (by omega)]
    simp only [show ¬ b ≤ m by omega, hb2m, ↓reduceIte]
  have hd_eq : bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) =
      bSymbolWeight b (kasamiWord m θ (α₀, β₀)) := le_antisymm
    (InformationTheory.bSymbolMinDist_le_bSymbolWeight (kasamiCode m (F := F) θ).zero_mem
      (kasamiWord_mem_kasamiCode m θ α₀ β₀)
      (fun h ↦ hα₀ ((kasamiWord_eq_zero_iff hm hF hK hθ α₀ β₀).mp h).1))
    (hw_eq ▸ hghw ▸ genHammingWeight_le_bSymbolMinDist_kasamiCode hm hF hK hθ hb1 (by omega))
  exact ⟨hw_eq, by rw [hd_eq, hw_eq, hghw], hd_eq.symm⟩
/-- **Griesmer shortening corollary (`main.tex:1049-1053`)**: shortening `kasamiCode m θ` onto
`bSymbolSupport b (kasamiWord m θ (α₀, β₀))` yields a Griesmer code. -/
theorem isGriesmerCode_shorten_kasamiCode_middle
    {m b : ℕ} {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    [IsScalarTower (ZMod 2) F K] (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hmb : m < b) (hb2m : b ≤ 2 * m) {α₀ : K} (hα₀ : α₀ ≠ 0) {β₀ : F} (hβ₀ : β₀ ≠ 0)
    (hS : kasamiCharSum F K α₀ β₀ = 2 ^ m - 1)
    (hT2 : ∀ j ∈ Finset.Icc 1 (b - 1), (kasamiT2 F θ j α₀ β₀).card = kasamiT2Bound m j) :
    TauCeti.LinearCode.IsGriesmerCode (TauCeti.shorten (kasamiCode m (F := F) θ)
      (InformationTheory.bSymbolSupport b (kasamiWord m θ (α₀, β₀)) :
        Set (Fin (kasamiLength m)))) :=
  (InformationTheory.isGriesmerCode_shorten_bSymbolSupport (isCyclicCode_kasamiCode hm hF hK hθ)
    (by omega : 1 ≤ b) (by rw [finrank_kasamiCode hm hF hK hθ]; omega)
    (kasamiWord_mem_kasamiCode m θ α₀ β₀)
    (fun h ↦ hα₀ ((kasamiWord_eq_zero_iff hm hF hK hθ α₀ β₀).mp h).1) (by
      rw [ZMod.card, hammingMinDist_kasamiCode hm hF hK hθ,
        griesmerBound_kasamiCode_middle hm hmb hb2m, (bSymbolNorm_eq_genHammingWeight_of_T2_eq_bound
          hm hF hK hθ hmb hb2m hα₀ hβ₀ hS hT2).1])).2.2
/-- For `1 ≤ j < 2 * m`, `kasamiA2 F θ j` avoids `0` (`kasamiA2 F θ j ⊆ F \ {0}`). -/
theorem kasamiA2_subset_nonzero {m j : ℕ} {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (hj1 : 1 ≤ j) (hj2m : j < 2 * m) :
    kasamiA2 F θ j ⊆ Finset.univ.erase (0 : F) := fun y hy ↦ by
  rw [kasamiA2_def, mem_image] at hy; obtain ⟨u, hu, rfl⟩ := hy; exact mem_erase.mpr ⟨div_ne_zero
    (norm_ne_zero hm hF hK (kasamiTheta_ne_zero_of_lt_two_mul hm hK hθ hj1 hj2m u))
    (fun h0 ↦ (mem_sdiff.mp hu).2 ((mem_kasamiGamma1_iff F).mpr h0)), mem_univ _⟩
/-- **Obstruction (`main.tex:1067`)**: if `#A_2(j) > 2 ^ (m - 1)` for some `1 ≤ j`, then no
`(α₀, β₀) ∈ Kˣ × Fˣ` can saturate `#T_2(j; α₀, β₀) = kasamiT2Bound m j`. -/
theorem not_exists_T2_eq_bound_of_card_kasamiA2_gt
    {m j : ℕ} {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
    [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] (hm : 1 ≤ m)
    (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (hj1 : 1 ≤ j)
    (hcard : 2 ^ (m - 1) < (kasamiA2 F θ j).card) : ¬ ∃ (α₀ : K) (β₀ : F), α₀ ≠ 0 ∧ β₀ ≠ 0 ∧
      (kasamiT2 F θ j α₀ β₀).card = kasamiT2Bound m j := by
  rintro ⟨α₀, β₀, hα₀, hβ₀, hT2⟩
  have heq_set : kasamiT2 F θ j α₀ β₀ = univ \ kasamiGamma1 F θ j := eq_of_subset_of_card_le
    (by rw [kasamiT2_def]; exact filter_subset _ _)
    (by rw [hT2, card_sdiff_kasamiGamma1 hm hF hK hθ hj1])
  let c : F := Algebra.norm F α₀ / β₀
  have hli : LinearIndependent (ZMod 2) (fun _ : Fin 1 ↦ c) :=
    Fintype.linearIndependent_iff.mpr fun a ha k ↦ by
      simp only [univ_unique, Fin.default_eq_zero, sum_singleton, Algebra.smul_def] at ha
      simpa [Subsingleton.elim k 0] using (algebraMap (ZMod 2) F).injective (by
        rw [map_zero]
        exact (mul_eq_zero.mp ha).resolve_right (div_ne_zero (norm_ne_zero hm hF hK hα₀) hβ₀))
  have hfib := (FiniteField.card_filter_trace_mul_eq (K := ZMod 2) (L := F) hli
    (fun _ : Fin 1 ↦ 1)).2
  rw [ZMod.card, finrank_zmod_two_eq hF, Fintype.card_fin] at hfib
  have hA2_sub : kasamiA2 F θ j ⊆
      univ.filter fun y : F ↦ ∀ _ : Fin 1, Algebra.trace (ZMod 2) F (c * y) = 1 :=
    fun y hy ↦ by
      rw [kasamiA2_def, mem_image] at hy; obtain ⟨u, hu, rfl⟩ := hy; rw [← heq_set] at hu
      exact mem_filter.mpr ⟨mem_univ _, fun _ ↦ ((mem_kasamiT2_iff F).mp hu).2⟩
  have hle : (kasamiA2 F θ j).card ≤ 2 ^ (m - 1) :=
    (card_le_card hA2_sub).trans_eq (by convert hfib)
  omega
end BoundsAndGriesmer
/-! ### Exact `m = 2` Example (`b = 3, 4`, `main.tex:1068-1075`) -/
section ExampleM2
private noncomputable def m2Ratio (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K]
    (θ : K) : F := Algebra.norm F (1 + θ) / (1 + kasamiEta F θ)
private lemma char2_add_eq_zero {E : Type*} [Field E] [Algebra (ZMod 2) E] {x y : E} :
    x + y = 0 ↔ x = y := by
  have _ : CharP E 2 := charP_of_injective_algebraMap' (ZMod 2) 2; exact CharTwo.add_eq_zero
private lemma card4_pow_three {F : Type*} [Field F] [Fintype F] (hF : Fintype.card F = 2 ^ 2)
    {x : F} (hx : x ≠ 0) : x ^ 3 = 1 :=
  mul_left_cancel₀ hx (by simpa [hF, pow_succ'] using FiniteField.pow_card x)
private lemma char2_quad_factor {E : Type*} [Field E] [Algebra (ZMod 2) E] {x : E} (hx1 : 1 + x ≠ 0)
    (hx3 : x ^ 3 = 1) : 1 + x + x ^ 2 = 0 := by
  have _ : CharP E 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  exact (mul_eq_zero.mp (by rw [show (1 + x) * (1 + x + x ^ 2) = 1 + x ^ 3 + 2 * (x + x ^ 2) by
    ring, hx3, h2, zero_mul, add_zero, show (1 : E) + 1 = 2 by ring, h2])).resolve_left hx1
private lemma trace_eq_one_card4 {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hF : Fintype.card F = 2 ^ 2) {x : F} (hx0 : x ≠ 0) :
    Algebra.trace (ZMod 2) F x = 1 ↔ x ≠ 1 := by
  classical
  have htr (y : F) : algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F y) = y + y ^ 2 := by
    rw [FiniteField.algebraMap_trace_eq_sum_pow (K := ZMod 2) (L := F) y,
      show Nat.card (ZMod 2) = 2 by rw [Nat.card_eq_fintype_card, ZMod.card],
      finrank_zmod_two_eq hF, sum_range_succ, sum_range_one]; simp
  refine ⟨fun h1 h ↦ one_ne_zero (h1.symm.trans ((algebraMap (ZMod 2) F).injective (by
    have _ : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2
    rw [h, htr 1, one_pow, CharTwo.add_self_eq_zero, map_zero]))), fun hx1 ↦
    (algebraMap (ZMod 2) F).injective (by rw [htr x, map_one]; exact char2_add_eq_zero.mp (by
      have hq := char2_quad_factor (fun h ↦ hx1 (char2_add_eq_zero.mp h).symm)
        (card4_pow_three hF hx0)
      linear_combination hq))⟩
private lemma m2_kasamiCharSum {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    [IsScalarTower (ZMod 2) F K] (hF : Fintype.card F = 2 ^ 2) (hK : Fintype.card K = 2 ^ (2 * 2))
    {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) :
    kasamiCharSum F K α β = if Algebra.norm F α / β = 1 then -5 else 3 := by
  have hc0 := div_ne_zero (norm_ne_zero (by omega) hF hK hα) hβ
  have htr1 : Algebra.trace (ZMod 2) F (1 : F) = 0 :=
    (zmod2_cases _).resolve_right fun h ↦ ((trace_eq_one_card4 hF one_ne_zero).mp h) rfl
  rw [kasamiCharSum_eq F K (by omega : 1 ≤ 2) hF hK]
  by_cases hc : Algebra.norm F α / β = 1 <;> simp [hβ, hc, htr1, (trace_eq_one_card4 hF hc0).mpr]
private lemma m2_ratio_props {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] (hF : Fintype.card F = 2 ^ 2)
    (hK : Fintype.card K = 2 ^ (2 * 2)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2)) :
    1 + kasamiEta F θ ≠ 0 ∧ m2Ratio F θ ≠ 0 ∧ m2Ratio F θ ≠ 1 ∧ m2Ratio F θ ^ 3 = 1 ∧
      1 + kasamiEta F θ + kasamiEta F θ ^ 2 = 0 ∧ kasamiEta F θ ≠ 0 ∧ kasamiEta F θ ≠ 1 ∧
      kasamiEta F θ ^ 3 = 1 ∧ 1 + m2Ratio F θ + m2Ratio F θ ^ 2 = 0 := by
  classical
  have hηp := isPrimitiveRoot_kasamiEta (by omega : 1 ≤ 2) hF hK hθ
  have h1η : 1 + kasamiEta F θ ≠ 0 := fun h0 ↦ hηp.ne_one (by omega) (char2_add_eq_zero.mp h0).symm
  have hr1 : m2Ratio F θ ≠ 1 := fun h ↦ by
    have hm := congrArg (algebraMap F K) ((div_eq_one_iff_eq h1η).mp h)
    rw [algebraMap_norm_eq_pow_succ (by omega : 1 ≤ 2) hF hK, map_add, map_one,
      algebraMap_kasamiEta (by omega : 1 ≤ 2) hF hK, show 2 ^ 2 + 1 = 5 by rfl,
      show (1 + θ) ^ 5 = (1 + θ) ^ 4 * (1 + θ) by ring,
      show (1 + θ) ^ 4 = 1 + θ ^ 4 by simpa [one_pow] using add_pow_two_pow 2 1 θ] at hm
    have hd := hθ.dvd_of_pow_eq_one 3 (char2_add_eq_zero.mp ((mul_eq_zero.mp (by
      rw [show θ * (θ ^ 3 + 1) = (1 + θ ^ 4) * (1 + θ) - (1 + θ ^ 5) by ring, hm,
        sub_self])).resolve_left (hθ.ne_zero (kasamiLength_pos (by omega : 1 ≤ 2)).ne')))
    rw [kasamiLength_def] at hd; norm_num at hd
  have hr0 : m2Ratio F θ ≠ 0 := div_ne_zero (norm_ne_zero (by omega) hF hK fun h0 ↦
    hθ.ne_one (by rw [kasamiLength_def]; omega) (char2_add_eq_zero.mp h0).symm) h1η
  have hr3 : m2Ratio F θ ^ 3 = 1 := card4_pow_three hF hr0
  have hη3 : kasamiEta F θ ^ 3 = 1 := by simpa [show 2 ^ 2 - 1 = 3 by norm_num] using hηp.pow_eq_one
  refine ⟨h1η, hr0, hr1, hr3, char2_quad_factor h1η hη3, kasamiEta_ne_zero (by omega) hF hK hθ,
    hηp.ne_one (by omega), hη3, char2_quad_factor (fun h ↦ hr1 (char2_add_eq_zero.mp h).symm) hr3⟩
private lemma m2_norm_div_r {F K : Type*} [Field F] [Field K] [Algebra F K] {r : F}
    (hr3 : r ^ 3 = 1) : Algebra.norm F (1 : K) / r ^ 2 = r := by
  rw [map_one, one_div]; exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ, hr3])
private lemma m2_T2_j1_j2 {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    (hF : Fintype.card F = 2 ^ 2) (hK : Fintype.card K = 2 ^ (2 * 2))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2)) {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) :
    (kasamiT2 F θ 1 α β).card = (if (Algebra.norm F α / β) * m2Ratio F θ = 1 then 0 else 1) ∧
    (kasamiT2 F θ 2 α β).card =
      (if (Algebra.norm F α / β) * m2Ratio F θ ^ 2 = 1 then 0 else 1) := by
  obtain ⟨h1η, hr0, -⟩ := m2_ratio_props hF hK hθ
  have hc0 := div_ne_zero (norm_ne_zero (by omega) hF hK hα) hβ
  have hstep {j : ℕ} {u₀ : Fin (j - 1) → ZMod 2} (q : F) (hj : 1 ≤ j) (hb : kasamiT2Bound 2 j = 1)
      (hΩ0 : kasamiOmega F θ j u₀ ≠ 0) (hrat : Algebra.norm F (kasamiTheta θ j u₀) /
        kasamiOmega F θ j u₀ = q) (hq0 : q ≠ 0) :
      (kasamiT2 F θ j α β).card = if (Algebra.norm F α / β) * q = 1 then 0 else 1 := by
    have hdiff : univ \ kasamiGamma1 F θ j = {u₀} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, mt (mem_kasamiGamma1_iff F).mp hΩ0⟩))
      (by rw [card_sdiff_kasamiGamma1 (by omega) hF hK hθ hj, hb, card_singleton])).symm
    rw [kasamiT2_def, hdiff, filter_singleton, hrat]; by_cases hcq : (Algebra.norm F α / β) * q = 1
    · simp [hcq, show Algebra.trace (ZMod 2) F (1 : F) ≠ 1 from
        fun h ↦ ((trace_eq_one_card4 hF one_ne_zero).mp h) rfl]
    · simp [hcq, (trace_eq_one_card4 hF (mul_ne_zero hc0 hq0)).mpr hcq]
  let u₀ : Fin (2 - 1) → ZMod 2 := fun _ ↦ 0
  have hΩ0 : kasamiOmega F θ 2 u₀ = (1 + kasamiEta F θ) ^ 2 := by
    rw [kasamiOmega_def, Fin.sum_univ_one]
    simpa [u₀, one_pow, pow_one] using (add_pow_two_pow 1 (1 : F) (kasamiEta F θ)).symm
  have hrat2 : Algebra.norm F (kasamiTheta θ 2 u₀) / kasamiOmega F θ 2 u₀ = m2Ratio F θ ^ 2 := by
    rw [hΩ0, show kasamiTheta θ 2 u₀ = (1 + θ) ^ 2 by
      rw [kasamiTheta_def, Fin.sum_univ_one]
      simpa [u₀, one_pow, pow_one] using (add_pow_two_pow 1 (1 : K) θ).symm,
      map_pow, m2Ratio, div_pow]
  refine ⟨hstep (u₀ := (fun _ ↦ 0)) (m2Ratio F θ) (by omega) (by decide)
      (by simpa [kasamiOmega_one] using h1η)
      (by rw [kasamiTheta_one, kasamiOmega_one, m2Ratio]) hr0,
    hstep (m2Ratio F θ ^ 2) (by omega) (by decide) (hΩ0 ▸ pow_ne_zero 2 h1η) hrat2
      (pow_ne_zero 2 hr0)⟩
private lemma m2_card_T2_3 {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    (hF : Fintype.card F = 2 ^ 2) (hK : Fintype.card K = 2 ^ (2 * 2))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2)) :
    (kasamiT2 F θ 3 (1 : K) (m2Ratio F θ ^ 2)).card = 3 := by
  classical
  have _ : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have _ : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have h2F : (2 : F) = 0 := CharTwo.two_eq_zero; have h2K : (2 : K) = 0 := CharTwo.two_eq_zero
  obtain ⟨h1η, hr0, hr1, hr3, hηpoly, hη0, hη1, hη3, -⟩ := m2_ratio_props hF hK hθ
  have hP : 1 + θ + θ ^ 3 + θ ^ 4 + θ ^ 5 + θ ^ 7 + θ ^ 8 = 0 := by
    have hm := congrArg (algebraMap F K) hηpoly; rw [map_add, map_add, map_one, map_pow, map_zero,
      algebraMap_kasamiEta (by omega : 1 ≤ 2) hF hK, show 2 ^ 2 + 1 = 5 by rfl] at hm
    refine (mul_eq_zero.mp (by
      rw [show (1 + θ + θ ^ 3 + θ ^ 4 + θ ^ 5 + θ ^ 7 + θ ^ 8) * (θ ^ 2 + θ + 1) =
        (1 + θ ^ 5 + (θ ^ 5) ^ 2) + 2 * (θ + θ ^ 2 + θ ^ 3 + θ ^ 4 + θ ^ 5 + θ ^ 6 + θ ^ 7 +
          θ ^ 8 + θ ^ 9) by ring, hm, h2K, zero_mul, add_zero])).resolve_right fun h0 ↦ by
      have hd := hθ.dvd_of_pow_eq_one 3 (char2_add_eq_zero.mp (by
        rw [show θ ^ 3 + 1 = (θ + 1) * (θ ^ 2 + θ + 1) - 2 * (θ ^ 2 + θ) by ring, h0, h2K]; ring))
      rw [kasamiLength_def] at hd; norm_num at hd
  have hΩ_val (u : Fin (3 - 1) → ZMod 2) : kasamiOmega F θ 3 u = algebraMap (ZMod 2) F (u 0) *
      kasamiEta F θ + algebraMap (ZMod 2) F (u 1) * kasamiEta F θ ^ 2 := by
    rw [kasamiOmega_def, Fin.sum_univ_two, hη3]
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd, pow_one]
    linear_combination h2F
  have hN1θ : Algebra.norm F (1 + θ) = m2Ratio F θ * kasamiEta F θ ^ 2 := by
    rw [m2Ratio, ← char2_add_eq_zero.mp hηpoly]; exact (div_mul_cancel₀ _ h1η).symm
  have hN4 (x : K) : Algebra.norm F (x ^ 4) = Algebra.norm F x := by
    rw [map_pow]; simpa [hF] using FiniteField.pow_card (Algebra.norm F x)
  have h1θ4 : (1 + θ) ^ 4 = 1 + θ ^ 4 := by simpa [one_pow] using add_pow_two_pow 2 1 θ
  have hset : kasamiT2 F θ 3 (1 : K) (m2Ratio F θ ^ 2) = univ.erase (fun _ ↦ 0) := by
    ext u; simp only [mem_erase, ne_eq, mem_univ, and_true, mem_kasamiT2_iff, m2_norm_div_r hr3]
    have htr_ok (hΩ : kasamiOmega F θ 3 u ≠ 0) (hne :
        m2Ratio F θ * (Algebra.norm F (kasamiTheta θ 3 u) / kasamiOmega F θ 3 u) ≠ 1) :
        kasamiOmega F θ 3 u ≠ 0 ∧ Algebra.trace (ZMod 2) F
          (m2Ratio F θ * (Algebra.norm F (kasamiTheta θ 3 u) / kasamiOmega F θ 3 u)) = 1 :=
      ⟨hΩ, (trace_eq_one_card4 hF (mul_ne_zero hr0 (div_ne_zero (norm_ne_zero (by omega) hF hK
        (kasamiTheta_ne_zero_of_lt_two_mul (m := 2) (by omega) hK hθ (by omega) (by omega) u))
        hΩ))).mpr hne⟩
    have hinv_ok {q : F} (hΩ : kasamiOmega F θ 3 u = q) (hq0 : q ≠ 0) (hq1 : q ≠ 1)
        (hN1 : m2Ratio F θ * Algebra.norm F (kasamiTheta θ 3 u) = 1) :=
      htr_ok (hΩ ▸ hq0) (by rw [hΩ, ← mul_div_assoc, hN1, one_div]; exact inv_ne_one.mpr hq1)
    refine ⟨fun h hu ↦ h.1 (by rw [hu, hΩ_val]; simp), fun hne ↦ ?_⟩
    rcases zmod2_cases (u 0) with h0 | h0 <;> rcases zmod2_cases (u 1) with h1 | h1
    · exact absurd (funext fun i ↦ by fin_cases i <;> [exact h0; exact h1]) hne
    · refine hinv_ok (by rw [hΩ_val, h0, h1]; simp) (pow_ne_zero 2 hη0)
        (fun h ↦ hη1 (by linear_combination -kasamiEta F θ * h + hη3)) ?_
      have hN := congrArg (Algebra.norm F) (show (1 + θ) ^ 4 * θ * kasamiTheta θ 3 u = 1 by
        rw [show kasamiTheta θ 3 u = 1 + θ ^ 2 + θ ^ 3 by
          rw [kasamiTheta_def, Fin.sum_univ_two, h0, h1]; simp, h1θ4, show (1 + θ ^ 4) * θ *
          (1 + θ ^ 2 + θ ^ 3) = 1 + (1 + θ + θ ^ 3 + θ ^ 4 + θ ^ 5 + θ ^ 7 + θ ^ 8) - 2 * 1 by
          ring, hP, h2K]; ring)
      rw [map_mul, map_mul, hN4, hN1θ, map_one, ← kasamiEta_def F θ] at hN
      linear_combination hN - m2Ratio F θ * Algebra.norm F (kasamiTheta θ 3 u) * hη3
    · refine hinv_ok (by rw [hΩ_val, h0, h1]; simp) hη0 hη1 ?_
      have hN := congrArg (Algebra.norm F) (show (1 + θ) ^ 4 * kasamiTheta θ 3 u = θ ^ 8 by
        rw [show kasamiTheta θ 3 u = 1 + θ + θ ^ 3 by
          rw [kasamiTheta_def, Fin.sum_univ_two, h0, h1]; simp, h1θ4, show (1 + θ ^ 4) *
          (1 + θ + θ ^ 3) = θ ^ 8 + (1 + θ + θ ^ 3 + θ ^ 4 + θ ^ 5 + θ ^ 7 + θ ^ 8) - 2 * θ ^ 8
          by ring, hP, h2K]; ring)
      rw [map_mul, hN4, hN1θ, map_pow, ← kasamiEta_def F θ, show kasamiEta F θ ^ 8 =
        kasamiEta F θ ^ 2 * (kasamiEta F θ ^ 3) ^ 2 by ring, hη3, one_pow, mul_one] at hN
      exact mul_right_cancel₀ (pow_ne_zero 2 hη0) (by linear_combination hN)
    · have hΩ : kasamiOmega F θ 3 u = 1 := by
        rw [hΩ_val, h0, h1, map_one, one_mul, one_mul]
        exact (char2_add_eq_zero.mp (by rwa [add_assoc] at hηpoly)).symm
      refine htr_ok (hΩ ▸ one_ne_zero) ?_; rw [show kasamiTheta θ 3 u = (1 + θ) ^ 3 by
        rw [kasamiTheta_def, Fin.sum_univ_two, h0, h1]; simp only [Fin.val_zero, Fin.val_one,
          Nat.zero_add, Nat.reduceAdd, map_one, one_mul, pow_one, show 1 + (θ + θ ^ 2) + θ ^ 3 =
            (1 + θ) ^ 3 - 2 * (θ + θ ^ 2) by ring, h2K]; ring, hΩ, div_one, map_pow, hN1θ,
        mul_pow, hr3, one_mul, show (kasamiEta F θ ^ 2) ^ 3 = (kasamiEta F θ ^ 3) ^ 2 by ring,
        hη3, one_pow, mul_one]; exact hr1
  rw [hset, card_erase_of_mem (mem_univ _), card_univ_fin_zmod2]; norm_num
private lemma m2_hw3_fn {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    [IsScalarTower (ZMod 2) F K] (hF : Fintype.card F = 2 ^ 2) (hK : Fintype.card K = 2 ^ (2 * 2))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2)) {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) :
    (2 : ℤ) ^ 3 * (bSymbolWeight 3 (kasamiWord 2 θ (α, β)) : ℤ) =
      2 ^ 3 * (2 ^ (2 * 2) + 2 ^ 2 - 1 : ℤ) - 2 ^ (2 * 2) -
        3 * ((if Algebra.norm F α / β = 1 then -5 else 3) + 2 ^ 2 + 1) -
        2 ^ (2 + 1) * (2 * ((if (Algebra.norm F α / β) * m2Ratio F θ = 1 then 0 else 1 : ℕ) : ℤ) +
          ((if (Algebra.norm F α / β) * m2Ratio F θ ^ 2 = 1 then 0 else 1 : ℕ) : ℤ)) := by
  classical
  have hmid := two_pow_mul_bSymbolNorm_kasamiWord_middle (m := 2) (b := 3) (by omega) hF hK hθ
    (by omega) (by omega) hα hβ
  have hsum : ∑ j ∈ Icc 1 (3 - 1), (((3 : ℕ) : ℤ) - j) * (kasamiT2 F θ j α β).card =
      2 * (kasamiT2 F θ 1 α β).card + (kasamiT2 F θ 2 α β).card := by
    rw [show Icc 1 (3 - 1) = {1, 2} by decide, sum_pair (by decide)]; norm_num
  obtain ⟨ht1, ht2⟩ := m2_T2_j1_j2 hF hK hθ hα hβ
  rw [hmid, hsum, ht1, ht2, m2_kasamiCharSum hF hK hα hβ]; rfl
/-- **Example (`main.tex:1068-1075`), `m = 2` generalized Hamming weights**: `d_3^H(C) = 11` and
`d_4^H(C) = 12` (`main.tex:1074` prints `\dd_3(C)` by typo for `\dd_4(C) = 12`). -/
theorem genHammingWeight_three_four_kasamiCode_m2
    {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]
    (hF : Fintype.card F = 2 ^ 2) (hK : Fintype.card K = 2 ^ (2 * 2))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2)) :
    generalizedHammingWeight (kasamiCode 2 (F := F) θ) 3 = 11 ∧
      generalizedHammingWeight (kasamiCode 2 (F := F) θ) 4 = 12 := by
  have h3 := genHammingWeight_kasamiCode (m := 2) (b := 3) (by omega) hF hK hθ (by omega) (by omega)
  have h4 := genHammingWeight_kasamiCode (m := 2) (b := 4) (by omega) hF hK hθ (by omega) (by omega)
  norm_num at h3 h4; exact ⟨h3, h4⟩
private lemma m2_bSymbolMinDist_upper {b : ℕ} {F K : Type*} [Field F] [Fintype F] [Field K]
    [Fintype K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    (hF : Fintype.card F = 2 ^ 2) (hK : Fintype.card K = 2 ^ (2 * 2)) {θ : K}
    (hθ : IsPrimitiveRoot θ (kasamiLength 2))
    {k : ℕ} (hk : bSymbolWeight b (kasamiWord 2 θ (1, m2Ratio F θ ^ 2)) = k) :
    bSymbolMinDist b (kasamiCode 2 (F := F) θ : Set (Fin (kasamiLength 2) → ZMod 2)) ≤ k :=
  hk ▸ InformationTheory.bSymbolMinDist_le_bSymbolWeight (kasamiCode 2 (F := F) θ).zero_mem
    (kasamiWord_mem_kasamiCode 2 θ 1 (m2Ratio F θ ^ 2))
    (kasamiWord_one_ne_zero (by omega) hF hK hθ _)
/-- **Example (`main.tex:1068-1071`), `m = 2, b = 3`**: `d_3(C) = 12 > 11 = d_3^H(C)`. -/
theorem bSymbolMinDist_three_kasamiCode_m2
    {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]
    (hF : Fintype.card F = 2 ^ 2) (hK : Fintype.card K = 2 ^ (2 * 2))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2)) :
    bSymbolMinDist 3 (kasamiCode 2 (F := F) θ : Set (Fin (kasamiLength 2) → ZMod 2)) = 12 := by
  classical
  obtain ⟨-, hr0, hr1, hr3, -, -, -, -, hsum_r⟩ := m2_ratio_props hF hK hθ
  have hr2_1 : m2Ratio F θ * m2Ratio F θ ≠ 1 :=
    fun h ↦ hr1 (by linear_combination -m2Ratio F θ * h + hr3)
  have hCne : kasamiCode 2 (F := F) θ ≠ ⊥ :=
    kasamiCode_ne_bot (m := 2) (by omega) hF hK hθ
  refine le_antisymm (m2_bSymbolMinDist_upper hF hK hθ (by
    have hmid := m2_hw3_fn hF hK hθ (one_ne_zero : (1 : K) ≠ 0) (pow_ne_zero 2 hr0)
    rw [m2_norm_div_r hr3] at hmid; simp only [hr1, hr2_1,
      show m2Ratio F θ * m2Ratio F θ ^ 2 = 1 by rw [← pow_succ', hr3], ↓reduceIte] at hmid; omega))
    ?_
  rw [InformationTheory.le_bSymbolMinDist_iff_bSymbolWeight hCne]
  intro v hv hv0; obtain ⟨α, β, rfl⟩ := mem_kasamiCode_iff.mp hv
  by_cases hα : α = 0
  · have hβ : β ≠ 0 :=
      fun h ↦ hv0 ((kasamiWord_eq_zero_iff (m := 2) (by omega) hF hK hθ α β).mpr ⟨hα, h⟩)
    rw [bSymbolNorm_kasamiWord_middle_of_zero_or (m := 2) (b := 3) (by omega) hF hK hθ (by omega)
      (by omega) α β (Or.inl hα)]; simp [hα, hβ]
  · by_cases hβ : β = 0
    · rw [bSymbolNorm_kasamiWord_middle_of_zero_or (m := 2) (b := 3) (by omega) hF hK hθ (by omega)
        (by omega) α β (Or.inr hβ)]; simp [hα]
    · have hmid := m2_hw3_fn hF hK hθ hα hβ; set c : F := Algebra.norm F α / β
      have hc0 := div_ne_zero (norm_ne_zero (by omega) hF hK hα) hβ
      have h0 : (c - 1) * (c * m2Ratio F θ - 1) * (c * m2Ratio F θ ^ 2 - 1) = 0 := by
        rw [show (c - 1) * (c * m2Ratio F θ - 1) * (c * m2Ratio F θ ^ 2 - 1) = c ^ 3 *
            m2Ratio F θ ^ 3 - c ^ 2 * m2Ratio F θ * (1 + m2Ratio F θ + m2Ratio F θ ^ 2) +
            c * (1 + m2Ratio F θ + m2Ratio F θ ^ 2) - 1 by ring, card4_pow_three hF hc0, hr3,
          hsum_r]; ring
      by_cases h1 : c = 1
      · simp only [h1, one_mul, ↓reduceIte, hr1,
          show m2Ratio F θ ^ 2 ≠ 1 by simpa [sq] using hr2_1] at hmid; omega
      · by_cases h2 : c * m2Ratio F θ = 1
        · have h13 : c * m2Ratio F θ ^ 2 ≠ 1 := fun h ↦ hr1 (by
            have hm : c * m2Ratio F θ * m2Ratio F θ = c * m2Ratio F θ := by
              rw [mul_assoc, ← sq, h, h2]
            exact mul_left_cancel₀ (mul_ne_zero hc0 hr0) (by simpa [mul_one] using hm))
          simp only [h1, h2, h13, ↓reduceIte] at hmid; omega
        · have h3 : c * m2Ratio F θ ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
            (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)))
          simp only [h1, h2, h3, ↓reduceIte] at hmid; omega
/-- **Example (`main.tex:1072-1075`), `m = 2, b = 4`**: `d_4(C) = 13 > 12 = d_4^H(C)`. -/
theorem bSymbolMinDist_four_kasamiCode_m2
    {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]
    (hF : Fintype.card F = 2 ^ 2) (hK : Fintype.card K = 2 ^ (2 * 2))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2)) :
    bSymbolMinDist 4 (kasamiCode 2 (F := F) θ : Set (Fin (kasamiLength 2) → ZMod 2)) = 13 := by
  classical
  have hlt : 12 < bSymbolMinDist 4 (kasamiCode 2 (F := F) θ : Set (Fin (kasamiLength 2) → ZMod 2))
      := (bSymbolMinDist_three_kasamiCode_m2 hF hK hθ) ▸ InformationTheory.bSymbolMinDist_lt_succ
    (kasamiCode 2 (F := F) θ) (by rw [finrank_kasamiCode (m := 2) (by omega) hF hK hθ]; omega)
  obtain ⟨-, hr0, hr1, hr3, -⟩ := m2_ratio_props hF hK hθ
  have hmid := two_pow_mul_bSymbolNorm_kasamiWord_middle (m := 2) (b := 4)
    (by omega) hF hK hθ (by omega) (by omega) (one_ne_zero : (1 : K) ≠ 0) (pow_ne_zero 2 hr0)
  obtain ⟨ht1, ht2⟩ := m2_T2_j1_j2 hF hK hθ (one_ne_zero : (1 : K) ≠ 0) (pow_ne_zero 2 hr0)
  have hS : kasamiCharSum F K (1 : K) (m2Ratio F θ ^ 2) = 3 := by
    rw [m2_kasamiCharSum hF hK one_ne_zero (pow_ne_zero 2 hr0), m2_norm_div_r hr3]; simp [hr1]
  rw [show Icc 1 (4 - 1) = insert 1 {2, 3} by decide, sum_insert (by decide),
    sum_pair (by decide), ht1, ht2, m2_norm_div_r hr3,
    show m2Ratio F θ * m2Ratio F θ ^ 2 = 1 by rw [← pow_succ', hr3], m2_card_T2_3 hF hK hθ, hS]
    at hmid
  simp only [show m2Ratio F θ * m2Ratio F θ ≠ 1 from
      fun h ↦ hr1 (by linear_combination -m2Ratio F θ * h + hr3),
    ↓reduceIte, Nat.cast_one, mul_one, Nat.cast_zero, mul_zero] at hmid
  exact le_antisymm (m2_bSymbolMinDist_upper hF hK hθ (by omega)) (by omega)
end ExampleM2
end Papers.arxiv_2112_04019
