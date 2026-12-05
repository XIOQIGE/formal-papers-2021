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
# Kasami Codes: Small-Range (`1 ≤ b ≤ m`) and Large-Range (`3m < b`) Theory

Formalizes Sections 3.1 (`1 ≤ b ≤ m`) and 3.4 (`3m < b ≤ n`) of Zhu–Shi (`arXiv:2112.04019v1`):
Lemma 7, Theorem 6, Lemma 8, Theorem 9 (`b = 2` weights, Example 10), `kasamiMb`, Lemma 11,
repaired Theorem 11 + `(3, 3)` counterexample, Theorem 20.
-/

public section
namespace Papers.arxiv_2112_04019
open Finset TauCeti Polynomial InformationTheory

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod2_ne0 (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by revert a; decide
private lemma eq_char2 {E : Type*} [Field E] [Algebra (ZMod 2) E] {a b : E} (h : a + b = 0) :
    a = b := have _ : CharP E 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  (add_left_cancel (h.trans (CharTwo.add_self_eq_zero a).symm)).symm
private lemma one_add_ne0 {E : Type*} [Field E] [Algebra (ZMod 2) E] {x : E} {n : ℕ}
    (hx : IsPrimitiveRoot x n) (hn : 2 ≤ n) : 1 + x ≠ 0 := fun h0 ↦
  (Nat.not_lt_of_ge (Nat.le_of_dvd one_pos (hx.dvd_of_pow_eq_one 1
    (by rw [(eq_char2 h0).symm, one_pow])))) (by omega)
private lemma pow2_split {a b : ℕ} (h : b ≤ a) : (2 : ℤ) ^ a = (2 : ℤ) ^ b * 2 ^ (a - b) := by
  rw [← pow_add, Nat.add_sub_cancel' h]
private lemma eq_of_pow2_mul {b x n : ℕ} (h : (2 : ℤ) ^ b * x = (2 : ℤ) ^ b * n) : x = n :=
  (Nat.cast_inj (R := ℤ)).mp (mul_left_cancel₀ (pow_ne_zero b (by norm_num)) h)
private lemma icc_pred_int {b : ℕ} (hb : 1 ≤ b) :
    ∑ j ∈ Icc 1 (b - 1), ((b : ℤ) - j) * (2 : ℤ) ^ (j - 1) = (2 : ℤ) ^ b - 1 - b := by
  rw [sum_Icc_sub_mul_two_pow_int b (b - 1), Nat.cast_sub hb]; push_cast
  rw [show ((b : ℤ) - ((b : ℤ) - 1) + 1) * (2 : ℤ) ^ (b - 1) = (2 : ℤ) ^ (b - 1) * 2 by ring,
    ← pow_succ, Nat.sub_add_cancel hb]; ring
private lemma sum_Icc_sub_mul_two_pow_nat {b M : ℕ} (hb : 1 ≤ b) (hM : M ≤ b - 1) :
    ∑ j ∈ Icc 1 M, (b - j) * 2 ^ (j - 1) = (b - M + 1) * 2 ^ M - b - 1 := by
  have hint := sum_Icc_sub_mul_two_pow_int b M
  have hge : b + 1 ≤ (b - M + 1) * 2 ^ M := Int.ofNat_le.mp <| by
    have : (0 : ℤ) ≤ _ := hint ▸ sum_nonneg fun j hj ↦
      mul_nonneg (by have := (mem_Icc.mp hj).2; omega) (by positivity)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; linarith
  refine (Nat.cast_inj (R := ℤ)).mp ?_
  rw [Nat.sub_sub, Nat.cast_sub hge, Nat.cast_sum, sum_congr rfl fun j hj ↦ by
    rw [Nat.cast_mul, Nat.cast_sub ((mem_Icc.mp hj).2.trans (by omega)), Nat.cast_pow]]
  push_cast at hint ⊢; rw [hint, Nat.cast_sub (by omega)]; ring
private lemma sum_pair_branches {K F M : Type*} [Fintype K] [Fintype F] [DecidableEq K]
    [DecidableEq F] [Zero K] [Zero F] [AddCommMonoid M] (t1 t2 : K × F → ZMod 2) (g : K × F → M) :
    ∑ p : K × F, g p = g (0, 0) + ∑ p ∈ univ.filter (fun p : K × F ↦ p.2 = 0 ∧ p.1 ≠ 0), g p +
      ∑ p ∈ univ.filter (fun p ↦ p.2 ≠ 0 ∧ t1 p = 0 ∧ t2 p = 0), g p +
      ∑ p ∈ univ.filter (fun p ↦ p.2 ≠ 0 ∧ t1 p = 0 ∧ t2 p = 1), g p +
      ∑ p ∈ univ.filter (fun p ↦ p.2 ≠ 0 ∧ t1 p = 1 ∧ t2 p = 0), g p +
      ∑ p ∈ univ.filter (fun p ↦ p.2 ≠ 0 ∧ t1 p = 1 ∧ t2 p = 1), g p := by
  rw [← sum_filter_add_sum_filter_not univ (fun p : K × F ↦ p.2 = 0) g,
    ← sum_filter_add_sum_filter_not (univ.filter fun p : K × F ↦ p.2 = 0) (·.1 = 0) g,
    ← sum_filter_add_sum_filter_not (univ.filter fun p : K × F ↦ p.2 ≠ 0) (t1 · = 0) g,
    ← sum_filter_add_sum_filter_not ((univ.filter (·.2 ≠ 0)).filter (t1 · = 0)) (t2 · = 0) g,
    ← sum_filter_add_sum_filter_not ((univ.filter (·.2 ≠ 0)).filter (¬ t1 · = 0)) (t2 · = 0) g]
  simp only [filter_filter, zmod2_ne0, and_assoc, add_assoc, sum_singleton, show univ.filter
    (fun p : K × F ↦ p.2 = 0 ∧ p.1 = 0) = {(0, 0)} from by ext p; simp [Prod.ext_iff, and_comm]]

/-! ### Nonvanishing of `Ω_j(u)` (`j < m`) and `Θ_j(u)` (`j < 2 * m`) -/
section Nonvanishing
variable {m j : ℕ} {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
omit [Algebra (ZMod 2) K] in
/-- For `1 ≤ j < m`, `kasamiGamma1 F θ j = ∅` (`main.tex:342`). -/
theorem kasamiGamma1_eq_empty_of_lt [DecidableEq F] (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hj1 : 1 ≤ j) (hjm : j < m) : kasamiGamma1 F θ j = ∅ := by
  have ⟨hi, hd⟩ := natDegree_minpoly_of_isPrimitiveRoot hm hF
    (isPrimitiveRoot_kasamiEta hm hF hK hθ)
  have hc := card_filter_monic_const_one_aeval_eq_zero (kasamiEta_ne_zero hm hF hK hθ) hi hj1
  simp only [hd, hjm, ↓reduceIte] at hc
  exact card_eq_zero.mp (by simpa [kasamiGamma1_def, kasamiOmega_def] using hc)
omit [Algebra (ZMod 2) K] in
/-- For `1 ≤ j < m`, `kasamiOmega F θ j u ≠ 0` (`main.tex:342`). -/
theorem kasamiOmega_ne_zero_of_lt (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hj1 : 1 ≤ j) (hjm : j < m) (u : Fin (j - 1) → ZMod 2) : kasamiOmega F θ j u ≠ 0 := by
  classical
  exact fun h0 ↦ notMem_empty u <|
    kasamiGamma1_eq_empty_of_lt hm hF hK hθ hj1 hjm ▸ (mem_kasamiGamma1_iff F).mpr h0
omit [Fintype F] [Algebra (ZMod 2) F] [Algebra F K] in
/-- For `1 ≤ j < 2 * m`, `kasamiGamma2 θ j = ∅` (`main.tex:362`). -/
theorem kasamiGamma2_eq_empty_of_lt [DecidableEq K] (hm : 1 ≤ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hj1 : 1 ≤ j) (hj2m : j < 2 * m) : kasamiGamma2 θ j = ∅ := by
  obtain ⟨hi, hd⟩ := natDegree_minpoly_of_isPrimitiveRoot (by omega) hK (kasamiLength_def m ▸ hθ)
  have hc := card_filter_monic_const_one_aeval_eq_zero (hθ.ne_zero (kasamiLength_pos hm).ne') hi hj1
  simp only [hd, hj2m, ↓reduceIte] at hc
  exact card_eq_zero.mp (by simpa [kasamiGamma2_def, kasamiTheta_def] using hc)
omit [Fintype F] [Algebra (ZMod 2) F] [Algebra F K] in
/-- For `1 ≤ j < 2 * m`, `kasamiTheta θ j u ≠ 0` (`main.tex:362`). -/
theorem kasamiTheta_ne_zero_of_lt (hm : 1 ≤ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (hj1 : 1 ≤ j) (hj2m : j < 2 * m)
    (u : Fin (j - 1) → ZMod 2) : kasamiTheta θ j u ≠ 0 := by
  classical
  exact fun h0 ↦ notMem_empty u <|
    kasamiGamma2_eq_empty_of_lt hm hK hθ hj1 hj2m ▸ mem_kasamiGamma2_iff.mpr h0
end Nonvanishing

/-! ### Lemma 7 and Theorem 6 -/
section Lemma7AndTheorem6
/-- **Lemma 7**: `∑_{j=1}^{b-1} (b - j) * 2^(j - 1) = 2^b - 1 - b` (`1 ≤ b`). -/
theorem sum_Icc_sub_mul_two_pow_pred {b : ℕ} (hb : 1 ≤ b) :
    ∑ j ∈ Icc 1 (b - 1), (b - j) * 2 ^ (j - 1) = 2 ^ b - 1 - b := by
  rw [sum_Icc_sub_mul_two_pow_nat hb le_rfl, show b - (b - 1) + 1 = 2 by omega, mul_comm,
    ← pow_succ, Nat.sub_add_cancel hb, Nat.sub_right_comm]
variable {m b : ℕ} {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]
/-- **Theorem 6 (`\label{cor1}`, boundary cases)**: `w_b(c(α, β))` when `α = 0` or `β = 0`. -/
theorem bSymbolNorm_kasamiWord_small_of_zero_or (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hb1 : 1 ≤ b) (hbm : b ≤ m) (α : K) (β : F) :
    (α = 0 ∧ β = 0 → bSymbolWeight b (kasamiWord m θ (α, β)) = 0) ∧
    (α ≠ 0 ∧ β = 0 → bSymbolWeight b (kasamiWord m θ (α, β)) = (2 ^ b - 1) * 2 ^ (2 * m - b)) ∧
    (α = 0 ∧ β ≠ 0 → bSymbolWeight b (kasamiWord m θ (α, β)) =
      (2 ^ b - 1) * (2 ^ (2 * m - b) + 2 ^ (m - b))) := by
  classical
  have hc (c : ℤ) (hS : kasamiCharSum F K α β = c) (hJ : ∀ j ∈ Icc 1 (b - 1), ∀ u,
      kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u) = c) :
      (2 : ℤ) ^ b * bSymbolWeight b (kasamiWord m θ (α, β)) =
        (2 ^ b - 1) * (2 ^ (2 * m) - 1) - (2 ^ b - 1) * c := by
    rw [two_pow_mul_bSymbolNorm_kasamiWord hm hF hK hθ hb1 α β, hS, sum_congr rfl fun j hj ↦
      (by simp [hJ j hj]; ring : ((b : ℤ) - j) * ∑ u : Fin (j - 1) → ZMod 2,
        kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u) =
        (((b : ℤ) - j) * (2 : ℤ) ^ (j - 1)) * c), ← sum_mul, icc_pred_int hb1]; ring
  refine ⟨fun ⟨h1, h2⟩ ↦ by
    subst h1 h2; change bSymbolWeight b (kasamiWord m θ 0) = 0; simp, ?_, ?_⟩
  · rintro ⟨hα, rfl⟩; refine eq_of_pow2_mul ((hc (-1) (by simp [kasamiCharSum_eq F K hm hF hK,
        hα]) fun j hj u ↦ by simp [kasamiCharSum_eq F K hm hF hK, hα, kasamiTheta_ne_zero_of_lt hm
          hK hθ (mem_Icc.mp hj).1 ((mem_Icc.mp hj).2.trans_lt (by omega)) u]).trans <| by
      zify [Nat.one_le_pow b 2 (by omega)]; rw [pow2_split (by omega : b ≤ 2 * m)]; ring)
  · rintro ⟨rfl, hβ⟩; refine eq_of_pow2_mul ((hc (-(2 : ℤ) ^ m - 1)
        (by simp [kasamiCharSum_eq F K hm hF hK, hβ]) fun j hj u ↦ by
          simp [kasamiCharSum_eq F K hm hF hK, hβ, kasamiOmega_ne_zero_of_lt hm hF hK hθ
            (mem_Icc.mp hj).1 ((mem_Icc.mp hj).2.trans_lt (by omega)) u]).trans <| by
      zify [Nat.one_le_pow b 2 (by omega)]
      rw [pow2_split (by omega : b ≤ 2 * m), pow2_split hbm]; ring)
/-- **Theorem 6 (`\label{cor1}`, integer form)**: `2^b * w_b(c(α, β))` (`1 ≤ b ≤ m`, `β ≠ 0`). -/
theorem two_pow_mul_bSymbolNorm_kasamiWord_small [DecidableEq K]
    (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (hb1 : 1 ≤ b) (hbm : b ≤ m)
    (α : K) {β : F} (hβ : β ≠ 0) :
    (2 : ℤ) ^ b * (bSymbolWeight b (kasamiWord m θ (α, β)) : ℤ) =
      (2 ^ b - 1 : ℤ) * (2 ^ (2 * m) + 2 ^ m : ℤ) -
        (b : ℤ) * (kasamiCharSum F K α β + 2 ^ m + 1) -
        2 ^ (m + 1) * ∑ j ∈ Icc 1 (b - 1), ((b : ℤ) - (j : ℤ)) * (kasamiT1 F θ j α β).card := by
  classical
  have hm1 := two_pow_mul_bSymbolNorm_kasamiWord hm hF hK hθ hb1 α β
  have hSu j (hj : j ∈ Icc 1 (b - 1)) : ∑ u : Fin (j - 1) → ZMod 2, kasamiCharSum F K
      (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u) = (2 : ℤ) ^ (j - 1) * (-(2 : ℤ) ^ m - 1)
      + (2 : ℤ) ^ (m + 1) * (kasamiT1 F θ j α β).card := by
    have hpt u : kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u) =
        (-(2 : ℤ) ^ m - 1) + if u ∈ kasamiT1 F θ j α β then (2 : ℤ) ^ (m + 1) else 0 := by
      have hne := mul_ne_zero hβ (kasamiOmega_ne_zero_of_lt hm hF hK hθ (mem_Icc.mp hj).1
        ((mem_Icc.mp hj).2.trans_lt (by omega)) u)
      rw [kasamiCharSum_eq F K hm hF hK, map_mul, ← div_mul_div_comm]; simp only [hne, ↓reduceIte]
      by_cases hu : u ∈ kasamiT1 F θ j α β
      · simp [hu, (mem_kasamiT1_iff F).mp hu, pow_succ]; ring
      · simp [hu, (zmod2_cases _).resolve_right fun h ↦ hu ((mem_kasamiT1_iff F).mpr h)]
    simp_rw [hpt, sum_add_distrib, sum_const, card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    push_cast; ring
  rw [sum_congr rfl fun j hj ↦ congrArg _ (hSu j hj)] at hm1
  simp_rw [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, icc_pred_int hb1,
    mul_comm _ ((2 : ℤ) ^ (m + 1)), mul_assoc, ← mul_sum] at hm1; rw [hm1]; ring
/-- **Theorem 6 (`\label{cor1}`, rational form)**: Exact `ℚ` formula (`1 ≤ b ≤ m`, `β ≠ 0`). -/
theorem bSymbolNorm_kasamiWord_small_rat [DecidableEq K]
    (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (hb1 : 1 ≤ b) (hbm : b ≤ m)
    (α : K) {β : F} (hβ : β ≠ 0) :
    (bSymbolWeight b (kasamiWord m θ (α, β)) : ℚ) =
      2 ^ (2 * m) + 2 ^ m - 2 ^ (2 * m - b) - 2 ^ (m - b) -
        (b : ℚ) * (kasamiCharSum F K α β + 2 ^ m + 1) / 2 ^ b -
        (2 : ℚ) ^ ((m + 1 : ℤ) - b) * ∑ j ∈ Icc 1 (b - 1),
          ((b - j : ℕ) : ℚ) * (kasamiT1 F θ j α β).card := by
  have h2b : (2 : ℚ) ^ b ≠ 0 := by positivity
  have hQ := congrArg (Int.cast (R := ℚ))
    (two_pow_mul_bSymbolNorm_kasamiWord_small hm hF hK hθ hb1 hbm α hβ)
  push_cast at hQ; refine mul_left_cancel₀ h2b ?_
  rw [hQ, ← sum_congr rfl fun j hj ↦ congrArg (· * ((kasamiT1 F θ j α β).card : ℚ))
    (Nat.cast_sub ((mem_Icc.mp hj).2.trans (by omega))).symm]
  simp only [mul_sub, mul_add, mul_div_cancel₀ _ h2b, ← mul_assoc,
    show (2 : ℚ) ^ b * (2 : ℚ) ^ ((m + 1 : ℤ) - b) = (2 : ℚ) ^ (m + 1) by
      rw [← zpow_natCast (2 : ℚ) b, ← zpow_add₀ (by norm_num), ← zpow_natCast]; congr 1; omega,
    show (2 : ℚ) ^ (2 * m) = 2 ^ b * 2 ^ (2 * m - b) from mod_cast pow2_split (by omega),
    show (2 : ℚ) ^ m = 2 ^ b * 2 ^ (m - b) from mod_cast pow2_split hbm]; ring
end Lemma7AndTheorem6

/-! ### Lemma 8 and bounds on `#A_1(j)`, `#T_1(j; α, β)` -/
section Lemma8AndBounds
/-- **Lemma 8**: `#{x : F | ∀ i ∈ M, Tr_m(x * b_i) = 1} = 2 ^ (m - M.card)`. -/
theorem card_filter_trace_basis_mul_eq_one {m : ℕ} {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (b : Module.Basis (Fin m) (ZMod 2) F) (M : Finset (Fin m)) :
    (univ.filter fun x : F ↦ ∀ i ∈ M, Algebra.trace (ZMod 2) F (x * b i) = 1).card =
      2 ^ (m - M.card) := by
  classical
  have hr := (FiniteField.card_filter_trace_mul_eq (K := ZMod 2) (L := F) (κ := M)
    (b.linearIndependent.comp Subtype.val Subtype.val_injective) (fun _ ↦ 1)).2
  rw [ZMod.card, Module.finrank_eq_card_basis b, Fintype.card_fin, Fintype.card_coe] at hr
  exact hr ▸ congrArg card (Finset.ext fun x ↦ by simp [mul_comm])
/-- `#A_1(j) ≤ 2 ^ (j - 1)` (`main.tex:454`). -/
theorem card_kasamiA1_le {F K : Type*} [Field F] [Field K] [Algebra (ZMod 2) F]
    [Algebra (ZMod 2) K] [Algebra F K] [DecidableEq F] (θ : K) (j : ℕ) :
    (kasamiA1 F θ j).card ≤ 2 ^ (j - 1) := (kasamiA1_def (F := F) θ j).symm ▸
  card_image_le.trans_eq (by rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin])
/-- `#T_1(j; α, β) ≤ 2 ^ (j - 1)` (`main.tex:341`). -/
theorem card_kasamiT1_le {F K : Type*} [Field F] [Field K] [Algebra (ZMod 2) F]
    [Algebra (ZMod 2) K] [Algebra F K] (θ : K) (j : ℕ) (α : K) (β : F) :
    (kasamiT1 F θ j α β).card ≤ 2 ^ (j - 1) :=
  (card_le_univ _).trans_eq (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin])
end Lemma8AndBounds

/-! ### Case `b = 2`: Theorem 9 and Example 10 -/
section CaseB2
variable {m : ℕ} {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]
omit [IsScalarTower (ZMod 2) F K] in
/-- For `2 ≤ m`, `N(1 + θ) / (1 + η) ∉ ({0, 1} : Set F)` (`main.tex:457, 496-498`). -/
theorem norm_one_add_div_one_add_kasamiEta_notMem (hm : 2 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) :
    Algebra.norm F (1 + θ) / (1 + kasamiEta F θ) ∉ ({0, 1} : Set F) := by
  have h2m := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hm
  have h4m := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ 2 * m)
  have h1θ := one_add_ne0 hθ (by rw [kasamiLength_def]; omega)
  have h1η := one_add_ne0 (isPrimitiveRoot_kasamiEta (by omega) hF hK hθ) (by omega)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨div_ne_zero (Algebra.norm_ne_zero_iff (R := F) (S := K).mpr h1θ) h1η, fun h1 ↦ ?_⟩
  have hmap := congrArg (algebraMap F K) ((div_eq_one_iff_eq h1η).mp h1)
  rw [algebraMap_norm_eq_pow_succ (by omega) hF hK, map_add, map_one, pow_add, pow_one,
    add_pow_two_pow m 1 θ, one_pow, algebraMap_kasamiEta (by omega) hF hK, show (1 + θ ^ (2 ^ m)) *
      (1 + θ) = (1 + θ ^ (2 ^ m + 1)) + (θ ^ (2 ^ m) + θ) by rw [pow_add, pow_one]; ring] at hmap
  have hd := hθ.dvd_of_pow_eq_one (2 ^ m - 1) (mul_right_cancel₀ (hθ.ne_zero (kasamiLength_pos
    (by omega)).ne') (by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ m), eq_char2
      (add_left_cancel (hmap.trans (add_zero _).symm)), one_mul]))
  rw [kasamiLength_def] at *; exact absurd (Nat.le_of_dvd (by omega) hd) (not_le_of_gt
    (Nat.sub_lt_sub_right (by omega) (Nat.pow_lt_pow_right (by omega) (by omega))))
omit [IsScalarTower (ZMod 2) F K] in
/-- For `2 ≤ m`, `1` and `N(1 + θ) / (1 + η)` are `ZMod 2`-linearly independent (`main.tex:457`). -/
theorem linearIndependent_one_ratio_one (hm : 2 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) :
    LinearIndependent (ZMod 2) ![(1 : F), Algebra.norm F (1 + θ) / (1 + kasamiEta F θ)] := by
  have hnot := norm_one_add_div_one_add_kasamiEta_notMem hm hF hK hθ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
  change c 0 • (1 : F) + c 1 • (Algebra.norm F (1 + θ) / (1 + kasamiEta F θ)) = 0 at hc
  rcases zmod2_cases (c 0) with h0 | h0 <;> rcases zmod2_cases (c 1) with h1 | h1 <;>
    simp only [h0, h1, zero_smul, zero_add, add_zero, one_smul] at hc
  exacts [fun i ↦ by fin_cases i <;> assumption, absurd hc hnot.1, absurd hc one_ne_zero,
    absurd (eq_char2 hc).symm hnot.2]
omit [Fintype F] [Fintype K] [IsScalarTower (ZMod 2) F K] in
private lemma card_T1_one (θ : K) (α : K) (β : F) :
    (kasamiT1 F θ 1 α β).card = if Algebra.trace (ZMod 2) F ((Algebra.norm F α / β) *
        (Algebra.norm F (1 + θ) / (1 + kasamiEta F θ))) = 1 then 1 else 0 := by
  split_ifs with h
  · rw [eq_univ_iff_forall.mpr fun u ↦ (mem_kasamiT1_iff F).mpr (by simpa using h), card_univ,
      Fintype.card_fun]; simp
  · rw [kasamiT1_def, card_eq_zero, filter_eq_empty_iff]; intro u _; simp [h]
/-- **Theorem 9 (`\label{symbolpair}`, weight branches)**: Evaluates `w_2(c(α, β))` (`2 ≤ m`). -/
theorem bSymbolWeight_two_kasamiWord [DecidableEq F] [DecidableEq K] (hm : 2 ≤ m)
    (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K}
    (hθ : IsPrimitiveRoot θ (kasamiLength m)) (α : K) (β : F) :
    bSymbolWeight 2 (kasamiWord m θ (α, β)) = if β = 0 then if α = 0 then 0 else 3 * 2 ^ (2 * m - 2)
      else let t1 := Algebra.trace (ZMod 2) F (Algebra.norm F α / β)
        let t2 := Algebra.trace (ZMod 2) F
          ((Algebra.norm F α / β) * (Algebra.norm F (1 + θ) / (1 + kasamiEta F θ)))
        if t1 = 0 then if t2 = 0 then 3 * (2 ^ (2 * m - 2) + 2 ^ (m - 2))
          else 3 * 2 ^ (2 * m - 2) + 2 ^ (m - 2)
        else if t2 = 0 then 3 * 2 ^ (2 * m - 2) - 2 ^ (m - 2)
          else 3 * (2 ^ (2 * m - 2) - 2 ^ (m - 2)) := by
  rcases eq_or_ne β 0 with rfl | hβ
  · have hb := bSymbolNorm_kasamiWord_small_of_zero_or
      (b := 2) (by omega) hF hK hθ (by omega) hm α 0
    rcases eq_or_ne α 0 with rfl | hα <;> simp [*, hb.1, hb.2.1]
  have hm1 := two_pow_mul_bSymbolNorm_kasamiWord_small (b := 2) (by omega) hF hK hθ (by omega) hm
    α hβ
  rw [show Icc 1 (2 - 1) = {1} from Icc_self 1, sum_singleton, card_T1_one] at hm1
  have hS := kasamiCharSum_eq F K (by omega) hF hK α β; simp only [hβ, ↓reduceIte] at hS ⊢
  have hm2le : 2 ^ (m - 2) ≤ 2 ^ (2 * m - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hm3le : 2 ^ (m - 2) ≤ 3 * 2 ^ (2 * m - 2) := by omega
  rcases zmod2_cases (Algebra.trace (ZMod 2) F (Algebra.norm F α / β)) with ht1 | ht1 <;>
    rcases zmod2_cases (Algebra.trace (ZMod 2) F ((Algebra.norm F α / β) *
      (Algebra.norm F (1 + θ) / (1 + kasamiEta F θ)))) with ht2 | ht2 <;>
    (simp only [ht1, ht2, one_ne_zero, zero_ne_one, ↓reduceIte] at hS hm1 ⊢; rw [hS] at hm1
     exact eq_of_pow2_mul (hm1.trans <| by
       zify [hm2le, hm3le]; rw [pow_succ (2 : ℤ) m, pow2_split (by omega : 2 ≤ 2 * m),
         pow2_split hm]; ring))
omit [IsScalarTower (ZMod 2) F K] in
private lemma card_pair_nz_trace [DecidableEq F] (hm : 2 ≤ m)
    (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K}
    (hθ : IsPrimitiveRoot θ (kasamiLength m)) {c₀ c₁ : ZMod 2} (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) :
    (univ.filter fun p : K × F ↦ p.2 ≠ 0 ∧ Algebra.trace (ZMod 2) F (Algebra.norm F p.1 / p.2) =
      c₀ ∧ Algebra.trace (ZMod 2) F ((Algebra.norm F p.1 / p.2) *
        (Algebra.norm F (1 + θ) / (1 + kasamiEta F θ))) = c₁).card =
      2 ^ (3 * m - 2) - 2 ^ (m - 2) := by
  classical
  let r := Algebra.norm F (1 + θ) / (1 + kasamiEta F θ)
  have hfib := (FiniteField.card_filter_units_trace_mul_eq (K := ZMod 2) (L := F) (κ := Fin 2)
    (linearIndependent_one_ratio_one hm hF hK hθ) (c := ![c₀, c₁])
    (hc.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩))).2
  rw [ZMod.card, finrank_zmod_two_eq hF, Fintype.card_fin] at hfib
  let S : Finset Fˣ := univ.filter fun x : Fˣ ↦
    Algebra.trace (ZMod 2) F (x : F) = c₀ ∧ Algebra.trace (ZMod 2) F ((x : F) * r) = c₁
  rw [← card_bij (s := (univ : Finset Kˣ) ×ˢ S) (fun q _ ↦ ((q.1 : K), Algebra.norm F (q.1 : K) /
      (q.2 : F))) (fun q hq ↦ by
      have hn := Algebra.norm_ne_zero_iff (R := F) (S := K).mpr q.1.ne_zero
      simpa [S, r, div_ne_zero hn q.2.ne_zero, div_div_eq_mul_div, mul_div_cancel_left₀ _ hn]
        using (mem_filter.mp (mem_product.mp hq).2).2) (fun q₁ _ q₂ _ hq ↦ by
      have h1 : q₁.1 = q₂.1 := Units.ext (Prod.mk.inj hq).1
      exact Prod.ext h1 <| Units.ext <| inv_inj.mp <| mul_left_cancel₀
        (Algebra.norm_ne_zero_iff (R := F) (S := K).mpr q₂.1.ne_zero)
        (by simpa [h1, div_eq_mul_inv] using (Prod.mk.inj hq).2))
    (fun p hp ↦ by
      obtain ⟨-, _, h0, h1⟩ := mem_filter.mp hp
      have hq0 : Algebra.norm F p.1 / p.2 ≠ 0 := fun h ↦ by
        rw [h, map_zero] at h0; rw [h, zero_mul, map_zero] at h1; cases hc <;> simp_all
      have hp1 : p.1 ≠ 0 := fun h ↦ by simp [h] at hq0
      exact ⟨(Units.mk0 p.1 hp1, Units.mk0 _ hq0), by simp [S, r, h0, h1], Prod.ext rfl <| by
        dsimp; rw [div_div_eq_mul_div, mul_div_cancel_left₀ _
          (Algebra.norm_ne_zero_iff (R := F) (S := K).mpr hp1)]⟩),
    card_product, card_univ, Fintype.card_units, hK, show S.card = 2 ^ (m - 2) from
      hfib.symm ▸ congrArg card (Finset.ext fun x ↦ by simp [S, Fin.forall_fin_two, mul_comm, r]),
    Nat.sub_mul, one_mul, ← pow_add, show 2 * m + (m - 2) = 3 * m - 2 by omega]
omit [IsScalarTower (ZMod 2) F K] in
/-- Exact counts of `(α, β) ∈ K × F` across the 5 nonzero branches for `b = 2` (`main.tex:472`). -/
theorem card_filter_symbolpair_branches [DecidableEq F] [DecidableEq K] (hm : 2 ≤ m)
    (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K}
    (hθ : IsPrimitiveRoot θ (kasamiLength m)) :
    let r := Algebra.norm F (1 + θ) / (1 + kasamiEta F θ)
    (univ.filter fun p : K × F ↦ p.2 ≠ 0 ∧ Algebra.trace (ZMod 2) F (Algebra.norm F p.1 / p.2) = 1
      ∧ Algebra.trace (ZMod 2) F ((Algebra.norm F p.1 / p.2) * r) = 1).card =
        2 ^ (3 * m - 2) - 2 ^ (m - 2) ∧
    (univ.filter fun p : K × F ↦ p.2 ≠ 0 ∧ Algebra.trace (ZMod 2) F (Algebra.norm F p.1 / p.2) = 1
      ∧ Algebra.trace (ZMod 2) F ((Algebra.norm F p.1 / p.2) * r) = 0).card =
        2 ^ (3 * m - 2) - 2 ^ (m - 2) ∧
    (univ.filter fun p : K × F ↦ p.2 ≠ 0 ∧ Algebra.trace (ZMod 2) F (Algebra.norm F p.1 / p.2) = 0
      ∧ Algebra.trace (ZMod 2) F ((Algebra.norm F p.1 / p.2) * r) = 1).card =
        2 ^ (3 * m - 2) - 2 ^ (m - 2) ∧
    (univ.filter fun p : K × F ↦ p.2 ≠ 0 ∧ Algebra.trace (ZMod 2) F (Algebra.norm F p.1 / p.2) = 0
      ∧ Algebra.trace (ZMod 2) F ((Algebra.norm F p.1 / p.2) * r) = 0).card =
        2 ^ (3 * m - 2) - 2 ^ (2 * m) + 3 * 2 ^ (m - 2) ∧
    (univ.filter fun p : K × F ↦ p.2 = 0 ∧ p.1 ≠ 0).card = 2 ^ (2 * m) - 1 := by
  have c11 := card_pair_nz_trace hm hF hK hθ (c₀ := 1) (c₁ := 1) (Or.inl one_ne_zero)
  have c10 := card_pair_nz_trace hm hF hK hθ (c₀ := 1) (c₁ := 0) (Or.inl one_ne_zero)
  have c01 := card_pair_nz_trace hm hF hK hθ (c₀ := 0) (c₁ := 1) (Or.inr one_ne_zero)
  have hb0 : (univ.filter fun p : K × F ↦ p.2 = 0 ∧ p.1 ≠ 0).card = 2 ^ (2 * m) - 1 := by
    rw [← card_bij (s := (univ : Finset Kˣ)) (fun u _ ↦ ((u : K), (0 : F)))
      (fun u _ ↦ mem_filter.mpr ⟨mem_univ _, rfl, u.ne_zero⟩) (fun _ _ _ _ h ↦ Units.ext
      (Prod.mk.inj h).1) fun p hp ↦ ⟨Units.mk0 p.1 (mem_filter.mp hp).2.2, mem_univ _,
      Prod.ext rfl (mem_filter.mp hp).2.1.symm⟩, card_univ, Fintype.card_units, hK]
  have hsum := sum_pair_branches (fun p : K × F ↦ Algebra.trace (ZMod 2) F (Algebra.norm F p.1 /
    p.2)) (fun p : K × F ↦ Algebra.trace (ZMod 2) F ((Algebra.norm F p.1 / p.2) *
      (Algebra.norm F (1 + θ) / (1 + kasamiEta F θ)))) (fun _ : K × F ↦ (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_prod, hK, hF, ← pow_add,
    show 2 * m + m = 3 * m by ring, hb0, c01, c10, c11] at hsum
  have h3m : 2 ^ (3 * m) = 2 ^ 2 * 2 ^ (3 * m - 2) := by rw [← pow_add]; congr 1; omega
  have h1 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : m - 2 ≤ 3 * m - 2)
  have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 * m ≤ 3 * m - 2)
  have h3 := Nat.one_le_pow (2 * m) 2 (by omega); exact ⟨c11, c10, c01, by omega, hb0⟩
/-- **Theorem 9 (`\label{symbolpair}`, minimum distance)**: `d_2(kasamiCode m θ)` for `2 ≤ m`. -/
theorem bSymbolMinDist_two_kasamiCode (hm : 2 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) :
    bSymbolMinDist 2 (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) =
      3 * (2 ^ (2 * m - 2) - 2 ^ (m - 2)) := by
  classical
  obtain ⟨⟨α₀, β₀⟩, hm₀⟩ := card_pos.mp ((card_filter_symbolpair_branches hm hF hK hθ).1
    ▸ Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
  obtain ⟨-, hβ₀, ht1, ht2⟩ := mem_filter.mp hm₀
  refine le_antisymm ((show bSymbolWeight 2 (kasamiWord m θ (α₀, β₀)) = 3 * (2 ^ (2 * m - 2) -
      2 ^ (m - 2)) by simp [bSymbolWeight_two_kasamiWord hm hF hK hθ, hβ₀, ht1, ht2]) ▸
    bSymbolMinDist_le_bSymbolWeight (kasamiCode m (F := F) θ).zero_mem (kasamiWord_mem_kasamiCode
      m θ α₀ β₀) fun h0 ↦ hβ₀ ((kasamiWord_eq_zero_iff (by omega) hF hK hθ α₀ β₀).mp h0).2) ?_
  rw [le_bSymbolMinDist_iff_bSymbolWeight (kasamiCode_ne_bot (by omega) hF hK hθ)]
  intro v hv hv0; obtain ⟨α, β, rfl⟩ := mem_kasamiCode_iff.mp hv
  have hle := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : m - 2 ≤ 2 * m - 2)
  have hpos := Nat.one_le_pow (m - 2) 2 (by omega); rw [bSymbolWeight_two_kasamiWord hm hF hK hθ]
  rcases eq_or_ne β 0 with rfl | hβ
  · have hα0 : α ≠ 0 := fun h ↦ hv0 ((kasamiWord_eq_zero_iff (by omega) hF hK hθ α 0).mpr ⟨h, rfl⟩)
    simp only [hα0, ↓reduceIte]; omega
  · simp only [hβ, ↓reduceIte]; split_ifs <;> omega
/-- **Theorem 9 (`\label{symbolpair}`, weight enumerator)**: Complete `b = 2` weight polynomial. -/
theorem bSymbolWeightPolynomial_two_kasamiCode (hm : 2 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) :
    bSymbolWeightPolynomial 2 (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) =
      1 + ((2 : Polynomial ℤ) ^ (3 * m - 2) - 2 ^ (m - 2)) *
        (X ^ (3 * (2 ^ (2 * m - 2) - 2 ^ (m - 2))) + X ^ (3 * 2 ^ (2 * m - 2) - 2 ^ (m - 2)) +
          X ^ (3 * 2 ^ (2 * m - 2) + 2 ^ (m - 2))) +
        ((2 : Polynomial ℤ) ^ (3 * m - 2) - 2 ^ (2 * m) + 3 * 2 ^ (m - 2)) *
          X ^ (3 * (2 ^ (2 * m - 2) + 2 ^ (m - 2))) +
        ((2 : Polynomial ℤ) ^ (2 * m) - 1) * X ^ (3 * 2 ^ (2 * m - 2)) := by
  classical
  have hfin := Set.toFinite (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2))
  let g (p : K × F) : Polynomial ℤ := X ^ bSymbolWeight 2 (kasamiWord m θ p)
  let r := Algebra.norm F (1 + θ) / (1 + kasamiEta F θ)
  obtain ⟨c11, c10, c01, c00, cb0⟩ := card_filter_symbolpair_branches hm hF hK hθ
  have hw := bSymbolWeight_two_kasamiWord hm hF hK hθ
  have hc (P : K × F → Prop) [DecidablePred P] (w : ℕ) (hwP : ∀ p, P p → g p = X ^ w) :
      ∑ p ∈ univ.filter P, g p = ((univ.filter P).card : Polynomial ℤ) * X ^ w := by
    rw [sum_congr rfl fun p hp ↦ hwP p (mem_filter.mp hp).2, sum_const, nsmul_eq_mul]
  rw [bSymbolWeightPolynomial_eq_sum_X_pow hfin, (sum_bij (fun p _ ↦ kasamiWord m θ p)
    (fun p _ ↦ hfin.mem_toFinset.mpr (kasamiWord_mem_kasamiCode m θ p.1 p.2))
    (fun _ _ _ _ h ↦ kasamiWord_injective (by omega) hF hK hθ h)
    (fun c hc ↦ by
      obtain ⟨α, β, h⟩ := mem_kasamiCode_iff.mp (hfin.mem_toFinset.mp hc)
      exact ⟨(α, β), mem_univ _, h⟩) fun _ _ ↦ rfl).symm,
    sum_pair_branches (fun p : K × F ↦ Algebra.trace (ZMod 2) F (Algebra.norm F p.1 / p.2))
      (fun p : K × F ↦ Algebra.trace (ZMod 2) F ((Algebra.norm F p.1 / p.2) * r)) g,
    show g (0, 0) = 1 by simp [g, hw],
    hc _ (3 * 2 ^ (2 * m - 2)) fun p h ↦ by simp [g, hw, h.1, h.2],
    hc _ (3 * (2 ^ (2 * m - 2) + 2 ^ (m - 2))) fun p h ↦ by simp [g, hw, h.1, h.2.1, h.2.2, r],
    hc _ (3 * 2 ^ (2 * m - 2) + 2 ^ (m - 2)) fun p h ↦ by simp [g, hw, h.1, h.2.1, h.2.2, r],
    hc _ (3 * 2 ^ (2 * m - 2) - 2 ^ (m - 2)) fun p h ↦ by simp [g, hw, h.1, h.2.1, h.2.2, r],
    hc _ (3 * (2 ^ (2 * m - 2) - 2 ^ (m - 2))) fun p h ↦ by simp [g, hw, h.1, h.2.1, h.2.2, r],
    cb0, c00, c01, c10, c11, Nat.cast_sub (Nat.one_le_pow (2 * m) 2 (by omega)), Nat.cast_add,
    Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega)), Nat.cast_sub
      (Nat.pow_le_pow_right (by omega) (by omega))]; push_cast; ring
/-- **Example 10 (`\label{ex13}`, `m = 2, b = 2`)**: `[15, 6, 6]`, `d_2 = 9`. -/
theorem bSymbolWeightPolynomial_two_kasamiCode_m2 (hF : Fintype.card F = 2 ^ 2)
    (hK : Fintype.card K = 2 ^ (2 * 2)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2)) :
    bSymbolMinDist 2 (kasamiCode 2 (F := F) θ : Set (Fin (kasamiLength 2) → ZMod 2)) = 9 ∧
      bSymbolWeightPolynomial 2 (kasamiCode 2 (F := F) θ : Set (Fin (kasamiLength 2) → ZMod 2)) =
        1 + 15 * X ^ 9 + 15 * X ^ 11 + 15 * X ^ 12 + 15 * X ^ 13 + 3 * X ^ 15 :=
  ⟨by rw [bSymbolMinDist_two_kasamiCode le_rfl hF hK hθ]; norm_num,
   by rw [bSymbolWeightPolynomial_two_kasamiCode le_rfl hF hK hθ]; norm_num; ring⟩
/-- **Example 10 (`\label{ex13}`, `m = 3, b = 2`)**: `[63, 9, 28]`, `d_2 = 42`. -/
theorem bSymbolWeightPolynomial_two_kasamiCode_m3 (hF : Fintype.card F = 2 ^ 3)
    (hK : Fintype.card K = 2 ^ (2 * 3)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 3)) :
    bSymbolMinDist 2 (kasamiCode 3 (F := F) θ : Set (Fin (kasamiLength 3) → ZMod 2)) = 42 ∧
      bSymbolWeightPolynomial 2 (kasamiCode 3 (F := F) θ : Set (Fin (kasamiLength 3) → ZMod 2)) =
        1 + 126 * X ^ 42 + 126 * X ^ 46 + 63 * X ^ 48 + 126 * X ^ 50 + 70 * X ^ 54 :=
  ⟨by rw [bSymbolMinDist_two_kasamiCode (by omega) hF hK hθ]; norm_num,
   by rw [bSymbolWeightPolynomial_two_kasamiCode (by omega) hF hK hθ]; norm_num; ring⟩
/-- **Example 10 (`\label{ex13}`, `m = 4, b = 2`)**: `[255, 12, 120]`, `d_2 = 180`. -/
theorem bSymbolWeightPolynomial_two_kasamiCode_m4 (hF : Fintype.card F = 2 ^ 4)
    (hK : Fintype.card K = 2 ^ (2 * 4)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 4)) :
    bSymbolMinDist 2 (kasamiCode 4 (F := F) θ : Set (Fin (kasamiLength 4) → ZMod 2)) = 180 ∧
      bSymbolWeightPolynomial 2 (kasamiCode 4 (F := F) θ : Set (Fin (kasamiLength 4) → ZMod 2)) =
        1 + 1020 * X ^ 180 + 1020 * X ^ 188 + 255 * X ^ 192 + 1020 * X ^ 196 + 780 * X ^ 204 :=
  ⟨by rw [bSymbolMinDist_two_kasamiCode (by omega) hF hK hθ]; norm_num,
   by rw [bSymbolWeightPolynomial_two_kasamiCode (by omega) hF hK hθ]; norm_num; ring⟩
end CaseB2

/-! ### `m(b)`, Lemma 11, Repaired Theorem 11, `(3, 3)` Counterexample, and `\label{cor13}` -/
section MbAndTheorem11
section MbDefs
variable (F : Type*) {K : Type*} [Field F] [Field K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K]
  [Algebra F K] [DecidableEq F]
/-- The finite union `{1} ∪ ⋃_{j=1}^k A_1(j)` (`main.tex:575-577`). -/
noncomputable def kasamiUnionA1 (θ : K) (k : ℕ) : Finset F :=
  insert 1 ((Icc 1 k).biUnion (kasamiA1 F θ))
/-- Definitional expansion of `kasamiUnionA1`. -/
theorem kasamiUnionA1_def (θ : K) (k : ℕ) :
    kasamiUnionA1 F θ k = insert 1 ((Icc 1 k).biUnion (kasamiA1 F θ)) := by rfl
/-- Largest `k ≤ b - 1` with `kasamiUnionA1 F θ k` of size `2 ^ k` and `ZMod 2`-independent. -/
noncomputable def kasamiMb (θ : K) (b : ℕ) : ℕ :=
  sSup {k : ℕ | k ≤ b - 1 ∧ (kasamiUnionA1 F θ k).card = 2 ^ k ∧
    LinearIndependent (ZMod 2) (Subtype.val : kasamiUnionA1 F θ k → F)}
/-- Definitional expansion of `kasamiMb`. -/
theorem kasamiMb_def (θ : K) (b : ℕ) :
    kasamiMb F θ b = sSup {k : ℕ | k ≤ b - 1 ∧ (kasamiUnionA1 F θ k).card = 2 ^ k ∧
      LinearIndependent (ZMod 2) (Subtype.val : kasamiUnionA1 F θ k → F)} := by rfl
/-- Defining properties of `kasamiMb`: `k ≤ b - 1`, cardinality `2 ^ k`, and linear independence. -/
theorem kasamiMb_spec (θ : K) (b : ℕ) :
    kasamiMb F θ b ≤ b - 1 ∧ (kasamiUnionA1 F θ (kasamiMb F θ b)).card = 2 ^ kasamiMb F θ b ∧
      LinearIndependent (ZMod 2) (Subtype.val : kasamiUnionA1 F θ (kasamiMb F θ b) → F) := by
  have hU0 : kasamiUnionA1 F θ 0 = {1} := by simp [kasamiUnionA1_def]
  refine kasamiMb_def F θ b ▸ Nat.sSup_mem (s := {k : ℕ | k ≤ b - 1 ∧
    (kasamiUnionA1 F θ k).card = 2 ^ k ∧
    LinearIndependent (ZMod 2) (Subtype.val : kasamiUnionA1 F θ k → F)})
    ⟨0, Nat.zero_le _, by simp [hU0], Fintype.linearIndependent_iff.mpr fun c hc x ↦ ?_⟩
    ⟨b - 1, fun _ h ↦ h.1⟩
  have h1 : ∀ y : kasamiUnionA1 F θ 0, (y : F) = 1 := fun y ↦ by simpa [hU0] using y.2
  rw [sum_eq_single x (fun y _ hy ↦ absurd (Subtype.ext ((h1 y).trans (h1 x).symm)) hy)
    (fun h ↦ absurd (mem_univ x) h), h1 x, Algebra.smul_def, mul_one] at hc
  exact (algebraMap (ZMod 2) F).injective (hc.trans (map_zero _).symm)
end MbDefs
section MbLemmas
variable {F K : Type*} [Field F] [Field K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K]
  [Algebra F K] [DecidableEq F]
/-- Lower bound on `kasamiMb` from any witnessing `k ≤ b - 1`. -/
theorem le_kasamiMb {θ : K} {b k : ℕ} (hk : k ≤ b - 1)
    (hcard : (kasamiUnionA1 F θ k).card = 2 ^ k)
    (hli : LinearIndependent (ZMod 2) (Subtype.val : kasamiUnionA1 F θ k → F)) :
    k ≤ kasamiMb F θ b := le_csSup ⟨b - 1, fun _ hm ↦ hm.1⟩ ⟨hk, hcard, hli⟩
/-- **Lemma 11 (`\label{lem11}`, integer form)**: weighted geometric sum up to `m(b)`. -/
theorem sum_Icc_sub_mul_two_pow_kasamiMb_int (θ : K) (b : ℕ) :
    ∑ j ∈ Icc 1 (kasamiMb F θ b), ((b : ℤ) - (j : ℤ)) * (2 : ℤ) ^ (j - 1) =
      ((b : ℤ) - (kasamiMb F θ b : ℤ) + 1) * (2 : ℤ) ^ kasamiMb F θ b - (b : ℤ) - 1 :=
  sum_Icc_sub_mul_two_pow_int b (kasamiMb F θ b)
/-- **Lemma 11 (`\label{lem11}`, `ℕ` form)**: weighted geometric sum up to `m(b)` (`1 ≤ b`). -/
theorem sum_Icc_sub_mul_two_pow_kasamiMb (θ : K) {b : ℕ} (hb : 1 ≤ b) :
    ∑ j ∈ Icc 1 (kasamiMb F θ b), (b - j) * 2 ^ (j - 1) =
      (b - kasamiMb F θ b + 1) * 2 ^ kasamiMb F θ b - b - 1 := by
  have hle := (kasamiMb_spec F θ b).1
  have hint := sum_Icc_sub_mul_two_pow_kasamiMb_int (F := F) θ b
  have hge : b + 1 ≤ (b - kasamiMb F θ b + 1) * 2 ^ kasamiMb F θ b := Int.ofNat_le.mp <| by
    have : (0 : ℤ) ≤ _ := hint ▸ sum_nonneg fun j hj ↦
      mul_nonneg (by have := (mem_Icc.mp hj).2; omega) (by positivity)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; linarith
  refine (Nat.cast_inj (R := ℤ)).mp ?_
  rw [Nat.sub_sub, Nat.cast_sub hge, Nat.cast_sum, sum_congr rfl fun j hj ↦ by
    rw [Nat.cast_mul, Nat.cast_sub ((mem_Icc.mp hj).2.trans (by omega)), Nat.cast_pow]]
  push_cast at hint ⊢; rw [hint, Nat.cast_sub (by omega)]; ring
/-- `2 ^ kasamiMb F θ b ≤ m` (`main.tex:619`). -/
theorem pow_kasamiMb_le_m {m b : ℕ} [Fintype F] (hF : Fintype.card F = 2 ^ m) (θ : K) :
    2 ^ kasamiMb F θ b ≤ m := by
  have ⟨_, hc, hl⟩ := kasamiMb_spec F θ b
  simpa [Fintype.card_coe, hc, finrank_zmod_two_eq hF] using hl.fintype_card_le_finrank
/-- If `kasamiMb F θ b = b - 1`, then `2 ^ (b - 1) ≤ m` (`main.tex:619`). -/
theorem kasamiMb_eq_pred_imp_two_pow_le {m b : ℕ} [Fintype F] (hF : Fintype.card F = 2 ^ m)
    {θ : K} (hmb : kasamiMb F θ b = b - 1) : 2 ^ (b - 1) ≤ m := hmb ▸ pow_kasamiMb_le_m hF θ
/-- Existence count (`2 ^ (m - 2 ^ m(b))` units `x ∈ Fˣ`) for Theorem 11 (`main.tex:595-597`). -/
theorem card_filter_units_trace_kasamiUnionA1_eq {b : ℕ} [Fintype F] (θ : K) :
    (univ.filter fun x : Fˣ ↦
      ∀ y ∈ kasamiUnionA1 F θ (kasamiMb F θ b), Algebra.trace (ZMod 2) F ((x : F) * y) = 1).card =
      Fintype.card (ZMod 2) ^ (Module.finrank (ZMod 2) F - 2 ^ kasamiMb F θ b) := by
  have ⟨_, hc, hl⟩ := kasamiMb_spec F θ b
  have hr := (FiniteField.card_filter_units_trace_mul_eq (K := ZMod 2) (L := F) (κ :=
    kasamiUnionA1 F θ (kasamiMb F θ b)) hl (c := fun _ ↦ 1) ⟨⟨1, mem_insert_self 1 _⟩,
    one_ne_zero⟩).2
  rw [Fintype.card_coe, hc] at hr; exact hr ▸ congrArg card (Finset.ext fun x ↦ by simp [mul_comm])
end MbLemmas

section Theorem11
variable {m b : ℕ} {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Field K] [Fintype K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
  [IsScalarTower (ZMod 2) F K]
/-- **Repaired Theorem 11 (first clause, integer form)**: Upper bound for `d_b(C)` (`1 ≤ b ≤ m`). -/
theorem bSymbolMinDist_kasamiCode_le_of_small (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hb1 : 1 ≤ b) (hbm : b ≤ m) :
    (2 : ℤ) ^ b *
        (bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) : ℤ) ≤
      (2 : ℤ) ^ b * (2 ^ (2 * m) - 2 ^ (2 * m - b) + 2 ^ (m - b) + 2 ^ m : ℤ) -
        ((b : ℤ) - (kasamiMb F θ b : ℤ) + 1) * (2 : ℤ) ^ (m + 1 + kasamiMb F θ b) := by
  classical
  have hc := card_filter_units_trace_kasamiUnionA1_eq (F := F) (b := b) θ
  rw [ZMod.card, finrank_zmod_two_eq hF] at hc
  obtain ⟨x, hx⟩ := card_pos.mp (hc ▸ pow_pos (by omega : 0 < 2) _)
  have hxf := (mem_filter.mp hx).2; let β : F := (x : F)⁻¹
  have hβ : β ≠ 0 := inv_ne_zero x.ne_zero
  have hmin := bSymbolMinDist_le_bSymbolWeight (b := b) (kasamiCode m (F := F) θ).zero_mem
    (kasamiWord_mem_kasamiCode m θ 1 β) fun h0 ↦
      one_ne_zero ((kasamiWord_eq_zero_iff hm hF hK hθ 1 β).mp h0).1
  have hsum : ∑ j ∈ Icc 1 (kasamiMb F θ b), ((b : ℤ) - j) * (2 : ℤ) ^ (j - 1) ≤
      ∑ j ∈ Icc 1 (b - 1), ((b : ℤ) - j) * (kasamiT1 F θ j 1 β).card := (sum_congr rfl fun j hj ↦
    by rw [show kasamiT1 F θ j 1 β = univ from eq_univ_iff_forall.mpr fun u ↦ by
        rw [mem_kasamiT1_iff, map_one, one_div, inv_inv]
        exact hxf _ (mem_insert_of_mem (mem_biUnion.mpr ⟨j, hj, by
          rw [kasamiA1_def]; exact mem_image_of_mem _ (mem_univ _)⟩)), card_univ,
        Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl).trans_le
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (kasamiMb_spec F θ b).1) fun j hj _ ↦
      mul_nonneg (by have := (mem_Icc.mp hj).2; omega) (Nat.cast_nonneg _))
  have hw := two_pow_mul_bSymbolNorm_kasamiWord_small hm hF hK hθ hb1 hbm 1 hβ
  rw [kasamiCharSum_eq F K hm hF hK, map_one, one_div, inv_inv,
    show Algebra.trace (ZMod 2) F (x : F) = 1 by simpa using hxf 1 (mem_insert_self 1 _)] at hw
  simp only [hβ, ↓reduceIte, one_ne_zero] at hw
  refine (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hmin) (by positivity)).trans ?_
  rw [hw, ← sub_nonneg]
  have hpos2 : (0 : ℤ) ≤ (2 : ℤ) ^ (m + 1) := by positivity
  refine (mul_nonneg hpos2 (sub_nonneg.mpr hsum)).trans_eq ?_
  rw [mul_sub, sum_Icc_sub_mul_two_pow_kasamiMb_int, pow_add (2 : ℤ) (m + 1),
    pow_succ' (2 : ℤ) m, pow2_split (by omega : b ≤ 2 * m), pow2_split hbm]; ring
/-- **Repaired Theorem 11 (first clause, rational form)**: Exact `ℚ` form (`main.tex:591`). -/
theorem bSymbolMinDist_kasamiCode_le_of_small_rat (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hb1 : 1 ≤ b) (hbm : b ≤ m) :
    (bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) : ℚ) ≤
      2 ^ (2 * m) - 2 ^ (2 * m - b) + 2 ^ (m - b) + 2 ^ m *
        (1 - ((b : ℚ) - (kasamiMb F θ b : ℚ) + 1) *
          (2 : ℚ) ^ ((1 + (kasamiMb F θ b : ℤ)) - b)) := by
  have hQ := (Int.cast_le (R := ℚ)).mpr (bSymbolMinDist_kasamiCode_le_of_small hm hF hK hθ hb1 hbm)
  push_cast at hQ
  have hz : (2 : ℚ) ^ b * ((2 : ℚ) ^ m * (2 : ℚ) ^ ((1 + (kasamiMb F θ b : ℤ)) - b)) =
      (2 : ℚ) ^ (m + 1 + kasamiMb F θ b) := by
    rw [mul_left_comm, ← zpow_natCast (2 : ℚ) b, ← zpow_add₀ (by norm_num),
      ← zpow_natCast (2 : ℚ) m, ← zpow_add₀ (by norm_num), ← zpow_natCast]; congr 1; omega
  exact le_of_mul_le_mul_left (by nlinarith [hQ, hz]) (by positivity : (0 : ℚ) < (2 : ℚ) ^ b)
/-- **Theorem 11 (equality at `m(b) = b - 1`)**: `d_b(C) = d_b^H(C)`. -/
theorem bSymbolMinDist_kasamiCode_of_kasamiMb_eq_pred (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hb1 : 1 ≤ b) (hbm : b ≤ m) (hmb : kasamiMb F θ b = b - 1) :
    bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) =
        generalizedHammingWeight (kasamiCode m (F := F) θ) b ∧
      bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) =
        (2 ^ b - 1) * (2 ^ (2 * m - b) - 2 ^ (m - b)) := by
  have hgen : generalizedHammingWeight (kasamiCode m (F := F) θ) b =
      (2 ^ b - 1) * (2 ^ (2 * m - b) - 2 ^ (m - b)) := by
    simpa [hbm] using genHammingWeight_kasamiCode hm hF hK hθ hb1 (by omega : b ≤ 3 * m)
  have hle := bSymbolMinDist_kasamiCode_le_of_small hm hF hK hθ hb1 hbm; rw [hmb] at hle
  have hpow : (2 : ℤ) ^ b * (2 ^ (2 * m) - 2 ^ (2 * m - b) + 2 ^ (m - b) + 2 ^ m : ℤ) - ((b : ℤ) -
      ((b - 1 : ℕ) : ℤ) + 1) * (2 : ℤ) ^ (m + 1 + (b - 1)) = (2 : ℤ) ^ b * (((2 ^ b - 1) *
      (2 ^ (2 * m - b) - 2 ^ (m - b)) : ℕ) : ℤ) := by
    rw [show (2 : ℤ) ^ (m + 1 + (b - 1)) = 2 ^ b * 2 ^ m by rw [← pow_add]; congr 1; omega]
    zify [hb1, Nat.one_le_pow b 2 (by omega), Nat.pow_le_pow_right (by omega : 1 ≤ 2)
      (by omega : m - b ≤ 2 * m - b)]
    rw [pow2_split (by omega : b ≤ 2 * m), pow2_split hbm]; ring
  have heq := le_antisymm (Int.ofNat_le.mp (le_of_mul_le_mul_left (hle.trans_eq hpow)
    (by positivity))) (hgen ▸ genHammingWeight_le_bSymbolMinDist_kasamiCode hm hF hK hθ hb1
    (by omega))
  exact ⟨heq.trans hgen.symm, heq⟩
omit [IsScalarTower (ZMod 2) F K] in
private lemma kasamiUnionA1_one_eq (hm : 2 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) :
    let r := Algebra.norm F (1 + θ) / (1 + kasamiEta F θ)
    kasamiUnionA1 F θ 1 = {1, r} ∧ (kasamiUnionA1 F θ 1).card = 2 ^ 1 ∧
      LinearIndependent (ZMod 2) (Subtype.val : kasamiUnionA1 F θ 1 → F) := by
  let r := Algebra.norm F (1 + θ) / (1 + kasamiEta F θ)
  have hr1 : r ≠ 1 := fun h ↦ norm_one_add_div_one_add_kasamiEta_notMem hm hF hK hθ (Or.inr h)
  have hset : kasamiUnionA1 F θ 1 = {1, r} := by ext y; simp [kasamiUnionA1_def, kasamiA1_def, r]
  let e : Fin 2 ≃ kasamiUnionA1 F θ 1 := ⟨![⟨1, hset ▸ mem_insert_self 1 _⟩,
    ⟨r, hset ▸ mem_insert_of_mem (mem_singleton_self r)⟩], fun x ↦ if x.1 = 1 then 0 else 1,
    fun i ↦ by fin_cases i <;> simp [hr1], fun x ↦ by
      rcases (by simpa [hset] using x.2 : x.1 = 1 ∨ x.1 = r) with h | h <;> ext <;> simp [h, hr1]⟩
  exact ⟨hset, by rw [hset, card_pair hr1.symm]; norm_num, (linearIndependent_equiv' e
    (by ext i; fin_cases i <;> simp [e, r])).mp (linearIndependent_one_ratio_one hm hF hK hθ)⟩
omit [IsScalarTower (ZMod 2) F K] in
/-- For `m = 3, b = 3`, `kasamiMb F θ 3 = 1` (`main.tex:627` table, refuting `2 ≤ m(b)`). -/
theorem kasamiMb_m3_b3_eq_one (hF : Fintype.card F = 2 ^ 3) (hK : Fintype.card K = 2 ^ (2 * 3))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 3)) : kasamiMb F θ 3 = 1 := by
  have hup : kasamiMb F θ 3 ≤ 1 := by
    have := pow_kasamiMb_le_m (b := 3) hF θ; by_contra hgt
    have : 2 ^ 2 ≤ 2 ^ kasamiMb F θ 3 := Nat.pow_le_pow_right (by omega) (by omega); omega
  have ⟨_, hc, hl⟩ := kasamiUnionA1_one_eq (m := 3) (by omega) hF hK hθ
  exact le_antisymm hup (le_kasamiMb (by omega : 1 ≤ 3 - 1) hc hl)
omit [IsScalarTower (ZMod 2) F K] in
/-- Universal `(m, b) = (3, 3)` counterexample to printed Theorem 11 (`≥ 53`, while `d_3 ≤ 51`). -/
theorem not_printed_thm11_ge_m3_b3 (hF : Fintype.card F = 2 ^ 3)
    (hK : Fintype.card K = 2 ^ (2 * 3)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 3)) :
    bSymbolMinDist 3 (kasamiCode 3 (F := F) θ : Set (Fin (kasamiLength 3) → ZMod 2)) ≤ 51 ∧
      (2 : ℚ) ^ (2 * 3) - 2 ^ (2 * 3 - 3) + 2 ^ (3 - 3) + 2 ^ 3 * (1 - ((3 : ℚ) -
        (kasamiMb F θ 3 : ℚ) + 1) * (2 : ℚ) ^ ((1 + (kasamiMb F θ 3 : ℤ)) - 3)) = 53 ∧
      ¬ ((2 : ℚ) ^ (2 * 3) - 2 ^ (2 * 3 - 3) + 2 ^ (3 - 3) + 2 ^ 3 * (1 - ((3 : ℚ) -
          (kasamiMb F θ 3 : ℚ) + 1) * (2 : ℚ) ^ ((1 + (kasamiMb F θ 3 : ℤ)) - 3)) ≤
        (bSymbolMinDist 3 (kasamiCode 3 (F := F) θ : Set (Fin (kasamiLength 3) → ZMod 2)) :
          ℚ)) := by
  classical
  let r := Algebra.norm F (1 + θ) / (1 + kasamiEta F θ)
  have hnot := norm_one_add_div_one_add_kasamiEta_notMem (by omega : 2 ≤ 3) hF hK hθ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  have hli3 : LinearIndependent (ZMod 2) ![1, r, r ^ 2] := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
    change c 0 • (1 : F) + c 1 • r + c 2 • r ^ 2 = 0 at hc
    rcases zmod2_cases (c 0) with hc0 | hc0 <;> rcases zmod2_cases (c 1) with hc1 | hc1 <;>
      rcases zmod2_cases (c 2) with hc2 | hc2 <;>
      simp only [hc0, hc1, hc2, zero_smul, zero_add, add_zero, one_smul] at hc
    · exact fun i ↦ by fin_cases i <;> assumption
    · exact absurd (sq_eq_zero_iff.mp hc) hnot.1
    · exact absurd hc hnot.1
    · exact (mul_eq_zero.mp (by rw [mul_add, mul_one, ← sq]; exact hc : r * (1 + r) = 0)).elim
        (absurd · hnot.1) fun h ↦ absurd (eq_char2 h).symm hnot.2
    · exact absurd hc one_ne_zero
    · exact absurd (eq_char2 (sq_eq_zero_iff.mp ((add_pow_two_pow 1 (1 : F) r).trans <| by
        simpa using hc))).symm hnot.2
    · exact absurd (eq_char2 hc).symm hnot.2
    · have _ : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2
      have hr3 : r ^ 3 = 1 := eq_char2
        (by linear_combination (1 + r) * hc - (r + r ^ 2) * CharTwo.two_eq_zero (R := F))
      have hr8 : r ^ 8 = r := (show (8 : ℕ) = 2 ^ 3 by norm_num) ▸ hF ▸ FiniteField.pow_card r
      exact absurd (mul_right_cancel₀ hnot.1 ((by rw [hr3]; ring : r * r =
        r ^ 2 * r ^ 3 * r ^ 3).trans (by rw [← pow_add, ← pow_add, hr8, one_mul]))) hnot.2
  have hfib := (FiniteField.card_filter_units_trace_mul_eq (K := ZMod 2) (L := F) (κ := Fin 3)
    hli3 (c := fun _ ↦ 1) ⟨0, one_ne_zero⟩).2
  rw [ZMod.card, finrank_zmod_two_eq hF, Fintype.card_fin, Nat.sub_self, pow_zero] at hfib
  obtain ⟨x₀, hx₀⟩ := card_pos.mp ((show (univ.filter fun x : Fˣ ↦ ∀ i : Fin 3, Algebra.trace
    (ZMod 2) F (![1, r, r ^ 2] i * (x : F)) = 1).card = 1 by convert hfib) ▸ zero_lt_one)
  have hx₀f := (mem_filter.mp hx₀).2; let β : F := (x₀ : F)⁻¹
  have hβ : β ≠ 0 := inv_ne_zero x₀.ne_zero
  have hw := two_pow_mul_bSymbolNorm_kasamiWord_small (m := 3) (b := 3) (by omega) hF hK hθ
    (by omega) le_rfl 1 hβ
  rw [show kasamiCharSum F K 1 β = 7 by
      rw [kasamiCharSum_eq F K (by omega) hF hK, map_one, one_div, inv_inv,
        show Algebra.trace (ZMod 2) F (x₀ : F) = 1 by simpa using hx₀f 0]
      simp [hβ],
    show Icc 1 (3 - 1) = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2),
    show (kasamiT1 F θ 1 1 β).card = 1 by rw [card_T1_one, map_one, one_div, inv_inv,
      show Algebra.trace (ZMod 2) F ((x₀ : F) * r) = 1 by simpa [mul_comm] using hx₀f 1]; simp]
    at hw
  have h1t : (1 : ℤ) ≤ (kasamiT1 F θ 2 1 β).card := Int.ofNat_le.mpr (card_pos.mpr ⟨0, by
    rw [mem_kasamiT1_iff, map_one, one_div, inv_inv, show kasamiTheta θ 2 0 = (1 + θ) ^ 2 by
      simpa [kasamiTheta_def] using (add_pow_two_pow 1 1 θ).symm, show kasamiOmega F θ 2 0 =
      (1 + kasamiEta F θ) ^ 2 by simpa [kasamiOmega_def] using
      (add_pow_two_pow 1 1 (kasamiEta F θ)).symm, map_pow, ← div_pow]
    simpa [mul_comm] using hx₀f 2⟩)
  have hmin : bSymbolMinDist 3 (kasamiCode 3 (F := F) θ : Set (Fin (kasamiLength 3) → ZMod 2)) ≤
      51 := (bSymbolMinDist_le_bSymbolWeight (b := 3) (kasamiCode 3 (F := F) θ).zero_mem
    (kasamiWord_mem_kasamiCode 3 θ 1 β) fun h0 ↦ one_ne_zero ((kasamiWord_eq_zero_iff (by omega)
      hF hK hθ 1 β).mp h0).1).trans (Int.ofNat_le.mp (le_of_mul_le_mul_left
        (by norm_num at hw ⊢; linarith) (by norm_num : (0 : ℤ) < 8)))
  have hmb1 := kasamiMb_m3_b3_eq_one hF hK hθ
  refine ⟨hmin, by rw [hmb1]; norm_num, ?_⟩
  rw [hmb1]; norm_num; linarith [show ((_ : ℕ) : ℚ) ≤ 51 from mod_cast hmin]
/-- **Corollary `\label{cor13}`**: Shortening onto `bSymbolSupport b c₀` gives a Griesmer code. -/
theorem isGriesmerCode_shorten_kasamiCode_of_kasamiMb_eq_pred
    (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (hb1 : 1 ≤ b) (hbm : b ≤ m)
    (hmb : kasamiMb F θ b = b - 1) {c₀ : Fin (kasamiLength m) → ZMod 2}
    (hc₀ : c₀ ∈ kasamiCode m (F := F) θ)
    (hwc₀ : bSymbolWeight b c₀ =
      bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2))) :
    c₀ ≠ 0 ∧ Module.finrank (ZMod 2) (shorten (kasamiCode m (F := F) θ)
        (bSymbolSupport b c₀ : Set (Fin (kasamiLength m)))) = b ∧
      (shorten (kasamiCode m (F := F) θ) (bSymbolSupport b c₀ : Set (Fin (kasamiLength m))) :
          Set (↥(bSymbolSupport b c₀ : Set (Fin (kasamiLength m))) → ZMod 2)).hammingMinDist =
        2 ^ (2 * m - 1) - 2 ^ (m - 1) ∧ LinearCode.IsGriesmerCode (shorten (kasamiCode m
          (F := F) θ) (bSymbolSupport b c₀ : Set (Fin (kasamiLength m)))) := by
  have hd := (bSymbolMinDist_kasamiCode_of_kasamiMb_eq_pred hm hF hK hθ hb1 hbm hmb).2
  have hc₀0 : c₀ ≠ 0 := (bSymbolWeight_pos_iff hb1).mp <| by
    rw [hwc₀, hd]; exact Nat.mul_pos (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega)))
      (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
  have hdist := hammingMinDist_kasamiCode hm hF hK hθ
  obtain ⟨hdim, hmd, hgr⟩ := isGriesmerCode_shorten_bSymbolSupport (isCyclicCode_kasamiCode hm hF hK
    hθ) hb1 (by rw [finrank_kasamiCode hm hF hK hθ]; omega) hc₀ hc₀0
    (by rw [ZMod.card, hdist, griesmerBound_kasamiCode_small hm hbm, hwc₀, hd])
  exact ⟨hc₀0, hdim, hmd.trans hdist, hgr⟩
omit [IsScalarTower (ZMod 2) F K] in
/-- For `m = 2, b = 2`, `kasamiMb F θ 2 = 1 = 2 - 1` (`main.tex:673-676`). -/
theorem kasamiMb_m2_b2_eq_one (hF : Fintype.card F = 2 ^ 2) (hK : Fintype.card K = 2 ^ (2 * 2))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2)) : kasamiMb F θ 2 = 1 :=
  le_antisymm (kasamiMb_spec F θ 2).1 (le_kasamiMb le_rfl (kasamiUnionA1_one_eq (m := 2) le_rfl
    hF hK hθ).2.1 (kasamiUnionA1_one_eq (m := 2) le_rfl hF hK hθ).2.2)
omit [DecidableEq F] in
/-- **Example (`m = 2, b = 2`, `main.tex:673-676`)**: Griesmer `[9, 2, 6]` shortened code. -/
theorem isGriesmerCode_shorten_kasamiCode_m2_b2 (hF : Fintype.card F = 2 ^ 2)
    (hK : Fintype.card K = 2 ^ (2 * 2)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2)) :
    ∃ c₀ ∈ kasamiCode 2 (F := F) θ, c₀ ≠ 0 ∧ bSymbolWeight 2 c₀ = 9 ∧
      (bSymbolSupport 2 c₀).card = 9 ∧ Module.finrank (ZMod 2) (shorten (kasamiCode 2 (F := F) θ)
        (bSymbolSupport 2 c₀ : Set (Fin (kasamiLength 2)))) = 2 ∧
      (shorten (kasamiCode 2 (F := F) θ) (bSymbolSupport 2 c₀ : Set (Fin (kasamiLength 2))) :
          Set (↥(bSymbolSupport 2 c₀ : Set (Fin (kasamiLength 2))) → ZMod 2)).hammingMinDist = 6 ∧
      LinearCode.IsGriesmerCode (shorten (kasamiCode 2 (F := F) θ)
        (bSymbolSupport 2 c₀ : Set (Fin (kasamiLength 2)))) := by
  classical
  obtain ⟨c₀, hc₀, _, hcw⟩ := exists_bSymbolWeight_eq_bSymbolMinDist (b := 2)
    (kasamiCode_ne_bot (by omega) hF hK hθ)
  obtain ⟨hc₀0, hdim, hmd, hgr⟩ := isGriesmerCode_shorten_kasamiCode_of_kasamiMb_eq_pred (by omega)
    hF hK hθ (by omega) le_rfl (kasamiMb_m2_b2_eq_one hF hK hθ) hc₀ hcw
  have hd9 := (bSymbolWeightPolynomial_two_kasamiCode_m2 hF hK hθ).1
  exact ⟨c₀, hc₀, hc₀0, hcw.trans hd9, by rw [card_bSymbolSupport, hcw, hd9], hdim,
    by simpa using hmd, hgr⟩
end Theorem11
/-- **Definition `\label{support}`**: `bSymbolSupport b x` as union of left-shift supports. -/
theorem bSymbolSupport_eq_biUnion_leftCyclicShift {R : Type*} [Semiring R] [DecidableEq R]
    {n : ℕ} (b : ℕ) (x : Fin n → R) :
    bSymbolSupport b x = (univ : Finset (Fin b)).biUnion (fun j : Fin b ↦
      univ.filter fun i : Fin n ↦ (((cyclicShiftEquiv R n).symm ^ (j : ℕ)) x) i ≠ 0) ∧
    (bSymbolSupport b x)ᶜ = univ.filter (fun i : Fin n ↦
      ∀ j : Fin b, (((cyclicShiftEquiv R n).symm ^ (j : ℕ)) x) i = 0) :=
  ⟨Finset.ext fun i ↦ by rw [mem_bSymbolSupport_iff_leftCyclicShift]; simp [mem_biUnion],
   Finset.ext fun i ↦ by rw [mem_compl, mem_bSymbolSupport_iff_leftCyclicShift]; simp⟩
end MbAndTheorem11

/-! ### Subsection 3.4: Case `3m < b ≤ n`, Theorem 20 -/
section CaseLarge
variable {m b : ℕ} {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]
/-- **Theorem 20 (`\label{thm20}`, word weight)**: `w_b(c(α, β)) = 2^(2m) - 1` (`3m < b`). -/
theorem bSymbolNorm_kasamiWord_large (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hb : 3 * m < b) {α : K} {β : F} (h0 : (α, β) ≠ 0) :
    bSymbolWeight b (kasamiWord m θ (α, β)) = 2 ^ (2 * m) - 1 :=
  kasamiLength_def m ▸ bSymbolWeight_eq_card_of_finrank_lt (isCyclicCode_kasamiCode hm hF hK hθ)
    (by rwa [finrank_kasamiCode hm hF hK hθ]) (kasamiWord_mem_kasamiCode m θ α β) fun h ↦
      h0 (Prod.ext_iff.mpr ((kasamiWord_eq_zero_iff hm hF hK hθ α β).mp h))
/-- **Theorem 20 (`\label{thm20}`, minimum distance)**: `d_b(kasamiCode m θ) = 2^(2m) - 1`. -/
theorem bSymbolMinDist_kasamiCode_large (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hb : 3 * m < b) :
    bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) =
      2 ^ (2 * m) - 1 :=
  kasamiLength_def m ▸ bSymbolMinDist_eq_card_of_finrank_lt (isCyclicCode_kasamiCode hm hF hK hθ)
    (kasamiCode_ne_bot hm hF hK hθ) (by rwa [finrank_kasamiCode hm hF hK hθ])
/-- **Theorem 20 (`\label{thm20}`, weight enumerator)**: `3m < b` weight polynomial. -/
theorem bSymbolWeightPolynomial_kasamiCode_large (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hb : 3 * m < b) :
    bSymbolWeightPolynomial b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) =
      1 + ((2 : Polynomial ℤ) ^ (3 * m) - 1) * X ^ (2 ^ (2 * m) - 1) := by
  have hp := bSymbolWeightPolynomial_eq_of_finrank_lt (isCyclicCode_kasamiCode hm hF hK hθ)
    (kasamiCode_ne_bot hm hF hK hθ) (by rwa [finrank_kasamiCode hm hF hK hθ])
  rw [ZMod.card, finrank_kasamiCode hm hF hK hθ] at hp; simpa [kasamiLength_def] using hp
end CaseLarge

end Papers.arxiv_2112_04019
