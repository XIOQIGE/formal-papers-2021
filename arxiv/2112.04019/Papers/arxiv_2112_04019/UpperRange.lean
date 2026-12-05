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
# Kasami Codes: Upper-Range Weights (`2m < b ≤ 3m`)
Formalizes Section 3.3 (`2m < b ≤ 3m`) of Zhu–Shi (`arXiv:2112.04019v1`): Lemma 13 (`Γ_1`, `Γ_2`),
Lemma 25 (`kasamiDelta6`..`kasamiDelta14`, repaired `Δ_7` + counterexample), Theorem 19 (repaired
sign + counterexample), `card_kasamiT3_le`, `kasamiA3_subset_nonzero`, `m = 2` enumerators, and
`dvd_bSymbolWeightDistribution_of_two_mul_lt` (refuting `61, 64` at `m = 3, b = 7`).
## Source correspondence
* `main.tex` (`arXiv:2112.04019v1`), Section 3.3 (`1149-1490`).
-/
public section
namespace Papers.arxiv_2112_04019
open Finset Polynomial TauCeti InformationTheory

/-! ### Lemma 13: Cardinalities and disjointness of `Γ_1` and `Γ_2` -/
private lemma card_kasamiGamma1_local {m : ℕ} {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [Algebra (ZMod 2) F] [Algebra F K] (hm : 1 ≤ m)
    (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K}
    (hθ : IsPrimitiveRoot θ (kasamiLength m)) {j : ℕ} (hj : 1 ≤ j) :
    (kasamiGamma1 F θ j).card = if j < m then 0 else if j = m then 1 else 2 ^ (j - m - 1) := by
  obtain ⟨hi, hd⟩ := natDegree_minpoly_of_isPrimitiveRoot hm hF
    (isPrimitiveRoot_kasamiEta hm hF hK hθ)
  simpa only [kasamiGamma1_def, kasamiOmega_def, hd] using
    card_filter_monic_const_one_aeval_eq_zero (kasamiEta_ne_zero hm hF hK hθ) hi hj
/-- **Lemma 13 (`\label{lem13}`, part 1)**: Cardinality of `kasamiGamma2 θ j` for `1 ≤ j`. -/
theorem card_kasamiGamma2 {m : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] (hm : 1 ≤ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) {j : ℕ} (hj : 1 ≤ j) :
    (kasamiGamma2 θ j).card =
      if j < 2 * m then 0 else if j = 2 * m then 1 else 2 ^ (j - 2 * m - 1) := by
  obtain ⟨hi, hd⟩ :=
    natDegree_minpoly_of_isPrimitiveRoot (by omega) hK (by simpa [kasamiLength_def] using hθ)
  simpa only [kasamiGamma2_def, kasamiTheta_def, hd] using
    card_filter_monic_const_one_aeval_eq_zero (hθ.ne_zero (kasamiLength_pos hm).ne') hi hj
section Disjoint
variable {m : ℕ} {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
/-- **Lemma 13 (`\label{lem13}`, part 2)**: `Γ_1(j)` and `Γ_2(j)` are disjoint (`1 ≤ j ≤ 3m-1`). -/
theorem disjoint_kasamiGamma1_kasamiGamma2 (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    {j : ℕ} (hj1 : 1 ≤ j) (hj3m : j ≤ 3 * m - 1) :
    Disjoint (kasamiGamma1 F θ j) (kasamiGamma2 θ j) := by
  rw [Finset.disjoint_left]; intro u hu1 hu2
  obtain ⟨hi1, hd1⟩ := natDegree_minpoly_of_isPrimitiveRoot hm hF
    (isPrimitiveRoot_kasamiEta hm hF hK hθ)
  obtain ⟨hi2, hd2⟩ := natDegree_minpoly_of_isPrimitiveRoot (by omega) hK
    (by simpa [kasamiLength_def] using hθ)
  have hd1' : minpoly (ZMod 2) (kasamiEta F θ) ∣ kasamiMonicPoly j u := minpoly.dvd_iff.mpr <| by
    rw [aeval_kasamiMonicPoly]; simpa [kasamiOmega_def] using (mem_kasamiGamma1_iff F).mp hu1
  have hd2' : minpoly (ZMod 2) θ ∣ kasamiMonicPoly j u := minpoly.dvd_iff.mpr <| by
    rw [aeval_kasamiMonicPoly]; simpa [kasamiTheta_def] using mem_kasamiGamma2_iff.mp hu2
  obtain ⟨hpm, hpd, -⟩ := monic_and_natDegree_kasamiMonicPoly hj1 u
  have hle := natDegree_le_of_dvd (((minpoly.irreducible hi2).coprime_iff_not_dvd.mpr fun h ↦ by
    have := natDegree_le_of_dvd h (minpoly.monic hi1).ne_zero; rw [hd1, hd2] at this; omega
    ).mul_dvd hd2' hd1') hpm.ne_zero
  rw [natDegree_mul (minpoly.monic hi2).ne_zero (minpoly.monic hi1).ne_zero, hd1, hd2, hpd] at hle
  omega
/-- Empty-intersection form of Lemma 13 (`Γ_1(j) ∩ Γ_2(j) = ∅`). -/
theorem kasamiGamma1_inter_kasamiGamma2 (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    {j : ℕ} (hj1 : 1 ≤ j) (hj3m : j ≤ 3 * m - 1) :
    kasamiGamma1 F θ j ∩ kasamiGamma2 θ j = ∅ := by
  classical
  exact disjoint_iff_inter_eq_empty.mp (disjoint_kasamiGamma1_kasamiGamma2 hm hF hK hθ hj1 hj3m)
end Disjoint

/-! ### Lemma 25: `Δ_6..Δ_14` and repaired `Δ_7` -/
private lemma zmod2_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  fin_cases z <;> [exact absurd rfl hz; rfl]
private lemma eq_char2 {E : Type*} [Field E] [Algebra (ZMod 2) E] {a b : E} (h : a + b = 0) :
    a = b := by
  have _ : CharP E 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  rw [← zero_add b, ← CharTwo.add_self_eq_zero a, add_assoc, h, add_zero]
private lemma sum_Icc_sub_two_pow (c : ℤ) {N M : ℕ} (hNM : N ≤ M) :
    ∑ j ∈ Icc (N + 1) M, (c - j) * (2 : ℤ) ^ (j - 1) =
      (c - M + 1) * (2 : ℤ) ^ M - (c - N + 1) * (2 : ℤ) ^ N := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ M _ ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; push_cast; rw [pow_succ]; ring
private lemma two_pow_split {a b : ℕ} (hab : a ≤ b) :
    (2 : ℤ) ^ b = (2 : ℤ) ^ a * (2 : ℤ) ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab]

section DeltaDefs
variable (F : Type*) {K : Type*} [Field F] [Field K] [Fintype K] [DecidableEq K]
  [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
private noncomputable def dSum (c : ℤ) (a b : ℕ) (θ α : K) (β : F) : ℤ := ∑ j ∈ Icc a b,
  (c - j) * ∑ u, kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u)
/-- `Δ_6` (`main.tex:1189`). -/
noncomputable def kasamiDelta6 (m : ℕ) (θ α : K) (β : F) : ℤ := dSum F (2*m+1) 1 (m-1) θ α β
/-- Definitional expansion of `kasamiDelta6`. -/
theorem kasamiDelta6_def (m : ℕ) (θ α : K) (β : F) : kasamiDelta6 F m θ α β =
    ∑ j ∈ Icc 1 (m - 1), ((2 * m + 1 : ℤ) - j) * ∑ u,
      kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u) := by rfl
/-- `Δ_7` (`main.tex:1190`). -/
noncomputable def kasamiDelta7 (m : ℕ) (θ α : K) (β : F) : ℤ := ((m : ℤ) + 1) *
  ∑ u : Fin (m - 1) → ZMod 2, kasamiCharSum F K (α * kasamiTheta θ m u) (β * kasamiOmega F θ m u)
/-- Definitional expansion of `kasamiDelta7`. -/
theorem kasamiDelta7_def (m : ℕ) (θ α : K) (β : F) : kasamiDelta7 F m θ α β = ((m : ℤ) + 1) *
    ∑ u, kasamiCharSum F K (α * kasamiTheta θ m u) (β * kasamiOmega F θ m u) := by rfl
/-- `Δ_8` (`main.tex:1190-1191`). -/
noncomputable def kasamiDelta8 (m : ℕ) (θ α : K) (β : F) : ℤ := dSum F (2*m+1) (m+1) (2*m-1) θ α β
/-- Definitional expansion of `kasamiDelta8`. -/
theorem kasamiDelta8_def (m : ℕ) (θ α : K) (β : F) : kasamiDelta8 F m θ α β =
    ∑ j ∈ Icc (m + 1) (2 * m - 1), ((2 * m + 1 : ℤ) - j) *
      ∑ u, kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u) := by rfl
/-- `Δ_9` (`main.tex:1193`). -/
noncomputable def kasamiDelta9 (m : ℕ) (θ α : K) (β : F) : ℤ := ∑ u : Fin (2 * m - 1) → ZMod 2,
  kasamiCharSum F K (α * kasamiTheta θ (2 * m) u) (β * kasamiOmega F θ (2 * m) u)
/-- Definitional expansion of `kasamiDelta9`. -/
theorem kasamiDelta9_def (m : ℕ) (θ α : K) (β : F) : kasamiDelta9 F m θ α β =
    ∑ u, kasamiCharSum F K (α * kasamiTheta θ (2 * m) u) (β * kasamiOmega F θ (2 * m) u) := by rfl
/-- `Δ_{10}` (`main.tex:1195`). -/
noncomputable def kasamiDelta10 (m b : ℕ) (θ α : K) (β : F) : ℤ := dSum F b 1 (m - 1) θ α β
/-- Definitional expansion of `kasamiDelta10`. -/
theorem kasamiDelta10_def (m b : ℕ) (θ α : K) (β : F) : kasamiDelta10 F m b θ α β =
    ∑ j ∈ Icc 1 (m - 1), ((b : ℤ) - j) *
      ∑ u, kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u) := by rfl
/-- `Δ_{11}` (`main.tex:1196`). -/
noncomputable def kasamiDelta11 (m b : ℕ) (θ α : K) (β : F) : ℤ := ((b : ℤ) - m) *
  ∑ u : Fin (m - 1) → ZMod 2, kasamiCharSum F K (α * kasamiTheta θ m u) (β * kasamiOmega F θ m u)
/-- Definitional expansion of `kasamiDelta11`. -/
theorem kasamiDelta11_def (m b : ℕ) (θ α : K) (β : F) : kasamiDelta11 F m b θ α β = ((b : ℤ) - m) *
    ∑ u, kasamiCharSum F K (α * kasamiTheta θ m u) (β * kasamiOmega F θ m u) := by rfl
/-- `Δ_{12}` (`main.tex:1197`). -/
noncomputable def kasamiDelta12 (m b : ℕ) (θ α : K) (β : F) : ℤ := dSum F b (m+1) (2*m-1) θ α β
/-- Definitional expansion of `kasamiDelta12`. -/
theorem kasamiDelta12_def (m b : ℕ) (θ α : K) (β : F) : kasamiDelta12 F m b θ α β =
    ∑ j ∈ Icc (m + 1) (2 * m - 1), ((b : ℤ) - j) *
      ∑ u, kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u) := by rfl
/-- `Δ_{13}` (`main.tex:1198`). -/
noncomputable def kasamiDelta13 (m b : ℕ) (θ α : K) (β : F) : ℤ := ((b : ℤ) - 2 * m) *
  ∑ u, kasamiCharSum F K (α * kasamiTheta θ (2 * m) u) (β * kasamiOmega F θ (2 * m) u)
/-- Definitional expansion of `kasamiDelta13`. -/
theorem kasamiDelta13_def (m b : ℕ) (θ α : K) (β : F) : kasamiDelta13 F m b θ α β =
    ((b : ℤ) - 2 * m) * ∑ u,
      kasamiCharSum F K (α * kasamiTheta θ (2 * m) u) (β * kasamiOmega F θ (2 * m) u) := by rfl
/-- `Δ_{14}` (`main.tex:1199`). -/
noncomputable def kasamiDelta14 (m b : ℕ) (θ α : K) (β : F) : ℤ := dSum F b (2*m+1) (b-1) θ α β
/-- Definitional expansion of `kasamiDelta14`. -/
theorem kasamiDelta14_def (m b : ℕ) (θ α : K) (β : F) : kasamiDelta14 F m b θ α β =
    ∑ j ∈ Icc (2 * m + 1) (b - 1), ((b : ℤ) - j) *
      ∑ u, kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u) := by rfl
end DeltaDefs
section DeltaEval
variable {m : ℕ} {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
  [DecidableEq K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
  [IsScalarTower (ZMod 2) F K]
private lemma sum_charSum_at {j : ℕ} (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hj1 : 1 ≤ j) (hj3m : j ≤ 3 * m - 1) {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) :
    ∑ u : Fin (j - 1) → ZMod 2,
        kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u) =
      (if j < m then -((2 : ℤ) ^ m + 1) * (2 : ℤ) ^ (j - 1)
        else if j = m then -((2 : ℤ) ^ (2 * m - 1) - (2 : ℤ) ^ (m - 1))
        else -(2 : ℤ) ^ m * (2 : ℤ) ^ (j - 1)) +
        (2 : ℤ) ^ (m + 1) * ((kasamiT3 F θ j α β).card : ℤ) := by
  classical
  let G1 := kasamiGamma1 F θ j; let T3 := kasamiT3 F θ j α β
  have hpt : ∀ u, kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u) =
      -(2 : ℤ) ^ m - 1 + (if u ∈ G1 then (2 : ℤ) ^ m else 0) +
        (if u ∈ T3 then (2 : ℤ) ^ (m + 1) else 0) := fun u ↦ by
    by_cases h1 : u ∈ G1
    · have hθ0 := fun h ↦ disjoint_left.mp
        (disjoint_kasamiGamma1_kasamiGamma2 hm hF hK hθ hj1 hj3m) h1 (mem_kasamiGamma2_iff.mpr h)
      have h3 : u ∉ T3 := fun hu ↦ ((mem_kasamiT3_iff F).mp hu).1 ((mem_kasamiGamma1_iff F).mp h1)
      simp only [kasamiCharSum_eq F K hm hF hK, (mem_kasamiGamma1_iff F).mp h1, mul_zero,
        ↓reduceIte, mul_ne_zero hα hθ0, h1, h3, add_zero]; ring
    · have hω : kasamiOmega F θ j u ≠ 0 := fun h ↦ h1 ((mem_kasamiGamma1_iff F).mpr h)
      by_cases h3 : u ∈ T3
      · obtain ⟨_, _, htr⟩ := (mem_kasamiT3_iff F).mp h3
        have ht0 : Algebra.trace (ZMod 2) F (Algebra.norm F (α * kasamiTheta θ j u) /
            (β * kasamiOmega F θ j u)) ≠ 0 := by
          rw [map_mul, mul_div_mul_comm, htr]; exact one_ne_zero
        simp only [kasamiCharSum_eq F K hm hF hK, mul_ne_zero hβ hω, ht0, ↓reduceIte, h1, h3,
          add_zero, pow_succ]; ring
      · have htr0 : Algebra.trace (ZMod 2) F (Algebra.norm F (α * kasamiTheta θ j u) /
            (β * kasamiOmega F θ j u)) = 0 := by
          by_cases hθ0 : kasamiTheta θ j u = 0; · simp [hθ0]
          by_contra hne; rw [map_mul, mul_div_mul_comm] at hne
          exact h3 ((mem_kasamiT3_iff F).mpr ⟨hω, hθ0, zmod2_ne_zero hne⟩)
        simp only [kasamiCharSum_eq F K hm hF hK, mul_ne_zero hβ hω, htr0, ↓reduceIte, h1, h3,
          add_zero]
  simp_rw [hpt, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]
  dsimp only [G1, T3]; rw [card_kasamiGamma1_local hm hF hK hθ hj1, pow_succ]; split_ifs with h1 h2
  · push_cast; ring
  · rw [h2, two_pow_split (a := m) (b := 2 * m - 1) (by omega), show 2 * m - 1 - m = m - 1 by omega,
      two_pow_split (a := 1) (b := m) hm, pow_one]; push_cast; ring
  · push_cast; rw [two_pow_split (a := m) (b := j - 1) (by omega),
      show j - 1 - m = j - m - 1 by omega]; ring
private lemma sum_weighted_lt_m (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) (c : ℤ) :
    ∑ j ∈ Icc 1 (m - 1), (c - j) * ∑ u : Fin (j - 1) → ZMod 2,
        kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u) =
      -(c - m + 2) * (2 : ℤ) ^ (2 * m - 1) + (c + m) * (2 : ℤ) ^ (m - 1) + c + 1 +
        (2 : ℤ) ^ (m + 1) * ∑ j ∈ Icc 1 (m - 1), (c - j) * ((kasamiT3 F θ j α β).card : ℤ) := by
  trans ∑ j ∈ Icc 1 (m - 1), (-((2 : ℤ) ^ m + 1) * ((c - j) * (2 : ℤ) ^ (j - 1)) +
      (2 : ℤ) ^ (m + 1) * ((c - j) * ((kasamiT3 F θ j α β).card : ℤ)))
  · refine sum_congr rfl fun j hj ↦ ?_; have := mem_Icc.mp hj
    rw [sum_charSum_at hm hF hK hθ this.1 (by omega) hα hβ, ite_eq_left_iff.mpr (by omega)]; ring
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_Icc_sub_two_pow c (Nat.zero_le (m - 1)),
    Nat.cast_sub hm, Nat.cast_one, Nat.cast_zero, pow_zero,
    two_pow_split (a := m) (b := 2 * m - 1) (by omega), show 2 * m - 1 - m = m - 1 by omega,
    show (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) by rw [two_pow_split (a := 1) (b := m) hm, pow_one]]
  ring
private lemma sum_weighted_gt_m (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) (c : ℤ) {M N : ℕ} (hmM : m ≤ M) (hMN : M ≤ N)
    (hN : N ≤ 3 * m - 1) : ∑ j ∈ Icc (M + 1) N, (c - j) * ∑ u : Fin (j - 1) → ZMod 2,
        kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u) =
      -(2 : ℤ) ^ m * ((c - N + 1) * (2 : ℤ) ^ N - (c - M + 1) * (2 : ℤ) ^ M) +
        (2 : ℤ) ^ (m + 1) * ∑ j ∈ Icc (M + 1) N, (c - j) * ((kasamiT3 F θ j α β).card : ℤ) := by
  trans ∑ j ∈ Icc (M + 1) N, (-(2 : ℤ) ^ m * ((c - j) * (2 : ℤ) ^ (j - 1)) +
      (2 : ℤ) ^ (m + 1) * ((c - j) * ((kasamiT3 F θ j α β).card : ℤ)))
  · refine sum_congr rfl fun j hj ↦ ?_; have := mem_Icc.mp hj
    rw [sum_charSum_at hm hF hK hθ (by omega) (by omega) hα hβ,
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; ring
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_Icc_sub_two_pow c hMN]
private lemma sum_weighted_m_2m (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) (c : ℤ) :
    ∑ j ∈ Icc (m + 1) (2 * m - 1), (c - j) * ∑ u : Fin (j - 1) → ZMod 2,
        kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u) =
      -(c - 2 * m + 2) * (2 : ℤ) ^ (3 * m - 1) + (c - m + 1) * (2 : ℤ) ^ (2 * m) +
        (2 : ℤ) ^ (m + 1) * ∑ j ∈ Icc (m+1) (2*m-1), (c - j) * ((kasamiT3 F θ j α β).card : ℤ) := by
  rw [sum_weighted_gt_m hm hF hK hθ hα hβ c le_rfl (by omega) (by omega),
    Nat.cast_sub (by omega : 1 ≤ 2 * m), two_pow_split (a := m) (b := 2 * m) (by omega),
    two_pow_split (a := m) (b := 3 * m - 1) (by omega), show 2 * m - m = m by omega,
    show 3 * m - 1 - m = 2 * m - 1 by omega]; push_cast; ring
/-- **Lemma 25 (`\label{lem25}`, `Δ_6`)**. -/
theorem kasamiDelta6_eq (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) : kasamiDelta6 F m θ α β =
      -((m : ℤ) + 3) * (2 : ℤ) ^ (2 * m - 1) + (3 * m + 1) * (2 : ℤ) ^ (m - 1) + 2 * m + 2 +
        (2 : ℤ) ^ (m + 1) * ∑ j ∈ Icc 1 (m - 1),
          ((2 * m + 1 : ℤ) - j) * ((kasamiT3 F θ j α β).card : ℤ) := by
  rw [kasamiDelta6_def, sum_weighted_lt_m hm hF hK hθ hα hβ]; ring
/-- **Lemma 25 (`\label{lem25}`, repaired `Δ_7`)**: omits the spurious `+ 1` (`main.tex:1210`). -/
theorem kasamiDelta7_eq (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) : kasamiDelta7 F m θ α β =
      -((m : ℤ) + 1) * ((2 : ℤ) ^ (2 * m - 1) - (2 : ℤ) ^ (m - 1)) +
        (2 : ℤ) ^ (m + 1) * (m + 1) * ((kasamiT3 F θ m α β).card : ℤ) := by
  rw [kasamiDelta7_def, sum_charSum_at hm hF hK hθ hm (by omega) hα hβ,
    ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]; ring
/-- **Lemma 25 (`\label{lem25}`, `Δ_8`)**. -/
theorem kasamiDelta8_eq (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) : kasamiDelta8 F m θ α β =
      -3 * (2 : ℤ) ^ (3 * m - 1) + ((m : ℤ) + 2) * (2 : ℤ) ^ (2 * m) +
        (2 : ℤ) ^ (m + 1) * ∑ j ∈ Icc (m + 1) (2 * m - 1),
          ((2 * m + 1 : ℤ) - j) * ((kasamiT3 F θ j α β).card : ℤ) := by
  rw [kasamiDelta8_def, sum_weighted_m_2m hm hF hK hθ hα hβ]; ring
/-- **Lemma 25 (`\label{lem25}`, `Δ_9`)**. -/
theorem kasamiDelta9_eq (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) : kasamiDelta9 F m θ α β =
      -(2 : ℤ) ^ (3 * m - 1) + (2 : ℤ) ^ (m + 1) * ((kasamiT3 F θ (2 * m) α β).card : ℤ) := by
  rw [kasamiDelta9_def, sum_charSum_at hm hF hK hθ (by omega) (by omega) hα hβ,
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), two_pow_split (a := m)
    (b := 3 * m - 1) (by omega), show 3 * m - 1 - m = 2 * m - 1 by omega]; ring
/-- **Lemma 25 (`\label{lem25}`, `Δ_{10}`)**: `1..m-1` sum. -/
theorem kasamiDelta10_eq {b : ℕ} (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) : kasamiDelta10 F m b θ α β =
      -((b : ℤ) - m + 2) * (2 : ℤ) ^ (2 * m - 1) + ((b : ℤ) + m) * (2 : ℤ) ^ (m - 1) + b + 1 +
        (2 : ℤ) ^ (m + 1) * ∑ j ∈ Icc 1 (m - 1), ((b : ℤ) - j) * ((kasamiT3 F θ j α β).card : ℤ) :=
  (kasamiDelta10_def F m b θ α β).trans (sum_weighted_lt_m hm hF hK hθ hα hβ b)
/-- **Lemma 25 (`\label{lem25}`, `Δ_{11}`)**: equals `(b - m) * Δ_2`. -/
theorem kasamiDelta11_eq {b : ℕ} (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) : kasamiDelta11 F m b θ α β =
      -((b : ℤ) - m) * (2 : ℤ) ^ (2 * m - 1) + ((b : ℤ) - m) * (2 : ℤ) ^ (m - 1) +
        (2 : ℤ) ^ (m + 1) * ((b : ℤ) - m) * ((kasamiT3 F θ m α β).card : ℤ) := by
  rw [kasamiDelta11_def, sum_charSum_at hm hF hK hθ hm (by omega) hα hβ,
    ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]; ring
/-- **Lemma 25 (`\label{lem25}`, `Δ_{12}`)**: `(m+1)..(2m-1)` sum. -/
theorem kasamiDelta12_eq {b : ℕ} (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) : kasamiDelta12 F m b θ α β =
      -((b : ℤ) - 2 * m + 2) * (2 : ℤ) ^ (3 * m - 1) + ((b : ℤ) - m + 1) * (2 : ℤ) ^ (2 * m) +
        (2 : ℤ) ^ (m + 1) * ∑ j ∈ Icc (m + 1) (2 * m - 1),
          ((b : ℤ) - j) * ((kasamiT3 F θ j α β).card : ℤ) :=
  (kasamiDelta12_def F m b θ α β).trans (sum_weighted_m_2m hm hF hK hθ hα hβ b)
/-- **Lemma 25 (`\label{lem25}`, `Δ_{13}`)**: equals `(b - 2 * m) * Δ_9`. -/
theorem kasamiDelta13_eq {b : ℕ} (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) : kasamiDelta13 F m b θ α β =
      -((b : ℤ) - 2 * m) * (2 : ℤ) ^ (3 * m - 1) +
        ((b : ℤ) - 2 * m) * (2 : ℤ) ^ (m + 1) * ((kasamiT3 F θ (2 * m) α β).card : ℤ) := by
  rw [kasamiDelta13_def, ← kasamiDelta9_def, kasamiDelta9_eq hm hF hK hθ hα hβ]; ring
/-- **Lemma 25 (`\label{lem25}`, `Δ_{14}`)**: valid for `2 * m < b ≤ 3 * m`. -/
theorem kasamiDelta14_eq {b : ℕ} (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (h2mb : 2 * m < b) (hb3m : b ≤ 3 * m) {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) :
    kasamiDelta14 F m b θ α β =
      -(2 : ℤ) ^ (b + m) + ((b : ℤ) - 2 * m + 1) * (2 : ℤ) ^ (3 * m) +
        (2 : ℤ) ^ (m + 1) * ∑ j ∈ Icc (2 * m + 1) (b - 1),
          ((b : ℤ) - j) * ((kasamiT3 F θ j α β).card : ℤ) := by
  rw [kasamiDelta14_def, sum_weighted_gt_m hm hF hK hθ hα hβ _ (by omega) (by omega) (by omega),
    Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one, two_pow_split (a := m) (b := b + m) (by omega),
    show b + m - m = b by omega, two_pow_split (a := m) (b := 3 * m) (by omega),
    show 3 * m - m = 2 * m by omega, two_pow_split (a := 1) (b := b) (by omega)]; push_cast; ring
/-- Universal discrepancy of `Δ_7`: exceeds printed `main.tex:1210` by `m + 1 ≠ 0`. -/
theorem kasamiDelta7_ne_printed (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) : kasamiDelta7 F m θ α β ≠
      -((m : ℤ) + 1) * ((2 : ℤ) ^ (2 * m - 1) - (2 : ℤ) ^ (m - 1) + 1) +
        (2 : ℤ) ^ (m + 1) * (m + 1) * ((kasamiT3 F θ m α β).card : ℤ) := by
  rw [kasamiDelta7_eq hm hF hK hθ hα hβ]; intro h
  have : (m : ℤ) + 1 = 0 := by linear_combination h
  omega
end DeltaEval
/-- Concrete genuine-carrier counterexample (`m = 1`) to printed `Δ_7` (`main.tex:1210`). -/
theorem exists_kasamiDelta7_ne_printed :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : Algebra (ZMod 2) F)
      (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Algebra (ZMod 2) K)
      (_ : Algebra F K) (_ : IsScalarTower (ZMod 2) F K) (θ : K) (α : K) (β : F),
      Fintype.card F = 2 ^ 1 ∧ Fintype.card K = 2 ^ (2 * 1) ∧
        IsPrimitiveRoot θ (kasamiLength 1) ∧ α ≠ 0 ∧ β ≠ 0 ∧ kasamiDelta7 F 1 θ α β ≠
          -((1 : ℤ) + 1) * ((2 : ℤ) ^ (2 * 1 - 1) - (2 : ℤ) ^ (1 - 1) + 1) +
            (2 : ℤ) ^ (1 + 1) * (1 + 1) * ((kasamiT3 F θ 1 α β).card : ℤ) := by
  obtain ⟨F, iF1, iF2, iF3, iF4, K, iK1, iK2, iK3, iK4, iFK, iST, θ, hF, hK, hθ⟩ :=
    exists_kasamiFields (m := 1) le_rfl
  exact ⟨F, iF1, iF2, iF3, iF4, K, iK1, iK2, iK3, iK4, iFK, iST, θ, 1, 1, hF, hK, hθ,
    one_ne_zero, one_ne_zero, kasamiDelta7_ne_printed le_rfl hF hK hθ one_ne_zero one_ne_zero⟩
/-! ### Theorem 19: Upper-range `b`-symbol weights (`2m < b ≤ 3m`) -/
section Theorem19
private lemma sum_Icc_split_five {m b : ℕ} (hm : 1 ≤ m) (h2mb : 2 * m < b) (g : ℕ → ℤ) :
    ∑ j ∈ Icc 1 (b - 1), g j = (∑ j ∈ Icc 1 (m - 1), g j) + g m +
      (∑ j ∈ Icc (m + 1) (2 * m - 1), g j) + g (2 * m) + ∑ j ∈ Icc (2 * m + 1) (b - 1), g j := by
  have hs : ∀ {a x y : ℕ}, a ≤ x + 1 → x ≤ y → Icc a y = Icc a x ∪ Icc (x + 1) y :=
    fun _ _ ↦ by ext; simp; omega
  have hd : ∀ a x y, Disjoint (Icc a x) (Icc (x + 1) y) := fun _ _ _ ↦
    disjoint_left.mpr fun _ ha hb ↦ by simp at ha hb; omega
  rw [hs (a := 1) (x := 2 * m) (y := b - 1) (by omega) (by omega), sum_union (hd _ _ _),
    show 2 * m = (2 * m - 1) + 1 by omega, sum_Icc_succ_top (by omega), Nat.add_sub_cancel,
    hs (a := 1) (x := m) (y := 2 * m - 1) (by omega) (by omega), sum_union (hd _ _ _),
    show m = (m - 1) + 1 by omega, sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
private lemma bSymbolWeight_eq_len_of_axis {m b : ℕ} {E : Type*} [Field E] [Module (ZMod 2) E]
    (hm : 1 ≤ m) (hdim : Module.finrank (ZMod 2) E < b)
    (ι : E →ₗ[ZMod 2] (Fin (kasamiLength m) → ZMod 2)) (hι : Function.Injective ι) {γ : E}
    (hγn : γ ^ kasamiLength m = 1)
    (hs : ∀ x : E, (cyclicShiftEquiv (ZMod 2) (kasamiLength m)).symm (ι x) = ι (x * γ))
    {x : E} (hx : x ≠ 0) : bSymbolWeight b (ι x) = 2 ^ (2 * m) - 1 := by
  have _ : NeZero (kasamiLength m) := neZero_kasamiLength hm
  have hC : IsCyclicCode (LinearMap.range ι) := fun _ ⟨y, hy⟩ ↦
    ⟨y * γ ^ (kasamiLength m - 1), (cyclicShiftEquiv (ZMod 2) (kasamiLength m)).symm.injective
      (by rw [← hy, hs, mul_assoc, ← pow_succ, Nat.sub_add_cancel (kasamiLength_pos hm), hγn,
        mul_one, cyclicShift_def, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply])⟩
  exact (bSymbolWeight_eq_card_of_finrank_lt hC ((LinearEquiv.ofInjective ι hι).finrank_eq ▸ hdim)
    ⟨x, rfl⟩ fun h0 ↦ hx (hι (h0.trans (map_zero ι).symm))).trans (kasamiLength_def m)
/-- **Theorem 19 (`\label{thm19}`, boundary cases)**: `w_b(c(0, 0)) = 0` and axis words have
weight `2 ^ (2 * m) - 1` for `2 * m < b`. -/
theorem bSymbolNorm_kasamiWord_upper_of_zero_or {m b : ℕ} {F K : Type*}
    [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]
    (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (h2mb : 2 * m < b) (α : K) (β : F) :
    (α = 0 ∧ β = 0 → bSymbolWeight b (kasamiWord m (F := F) θ (α, β)) = 0) ∧
      (((α ≠ 0 ∧ β = 0) ∨ (α = 0 ∧ β ≠ 0)) →
        bSymbolWeight b (kasamiWord m (F := F) θ (α, β)) = 2 ^ (2 * m) - 1) := by
  refine ⟨by rintro ⟨rfl, rfl⟩; simp [show ((0 : K), (0 : F)) = 0 from rfl], fun h ↦ ?_⟩
  rcases h with ⟨hα, rfl⟩ | ⟨rfl, hβ⟩
  · exact bSymbolWeight_eq_len_of_axis hm (by rw [finrank_zmod_two_eq hK]; exact h2mb)
      ((kasamiWord m (F := F) θ).comp (LinearMap.inl (ZMod 2) K F))
      ((kasamiWord_injective hm hF hK hθ).comp fun _ _ h ↦ (Prod.ext_iff.mp h).1)
      hθ.pow_eq_one (fun x ↦ by simp [leftCyclicShift_kasamiWord hm hF hK hθ]) hα
  · exact bSymbolWeight_eq_len_of_axis hm (by rw [finrank_zmod_two_eq hF]; omega)
      ((kasamiWord m (F := F) θ).comp (LinearMap.inr (ZMod 2) K F))
      ((kasamiWord_injective hm hF hK hθ).comp fun _ _ h ↦ (Prod.ext_iff.mp h).2)
      (kasamiEta_pow_kasamiLength hm hF hK hθ)
      (fun y ↦ by simp [leftCyclicShift_kasamiWord hm hF hK hθ]) hβ
/-- **Theorem 19 (`\label{thm19}`, integer form, repaired sign)**: for `2 * m < b ≤ 3 * m` and
`α ≠ 0`, `β ≠ 0`, `2 ^ b * w_b(c(α, β))` carries `- 2 ^ (m + 1) ∑ (b - j) #T_3(j; α, β)`. -/
theorem two_pow_mul_bSymbolNorm_kasamiWord_upper {m b : ℕ} {F K : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]
    (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (h2mb : 2 * m < b) (hb3m : b ≤ 3 * m)
    {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) :
    (2 : ℤ) ^ b * (bSymbolWeight b (kasamiWord m (F := F) θ (α, β)) : ℤ) =
      (2 : ℤ) ^ b * ((2 : ℤ) ^ (2 * m) + (2 : ℤ) ^ m - 1) - (2 : ℤ) ^ (2 * m) -
        (b : ℤ) * (kasamiCharSum F K α β + (2 : ℤ) ^ m + 1) -
        (2 : ℤ) ^ (m + 1) * ∑ j ∈ Icc 1 (b - 1),
          ((b : ℤ) - j) * ((kasamiT3 F θ j α β).card : ℤ) := by
  have hmain := two_pow_mul_bSymbolNorm_kasamiWord hm hF hK hθ (by omega : 1 ≤ b) α β
  have hsplit := sum_Icc_split_five hm h2mb fun j ↦ ((b : ℤ) - j) * ∑ u : Fin (j - 1) → ZMod 2,
    kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u)
  have hst3 := sum_Icc_split_five hm h2mb fun j ↦ ((b : ℤ) - j) * ((kasamiT3 F θ j α β).card : ℤ)
  push_cast at hsplit hst3
  rw [← kasamiDelta10_def F m b θ α β, ← kasamiDelta11_def F m b θ α β,
    ← kasamiDelta12_def F m b θ α β, ← kasamiDelta13_def F m b θ α β,
    ← kasamiDelta14_def F m b θ α β, kasamiDelta10_eq hm hF hK hθ hα hβ,
    kasamiDelta11_eq hm hF hK hθ hα hβ, kasamiDelta12_eq hm hF hK hθ hα hβ,
    kasamiDelta13_eq hm hF hK hθ hα hβ, kasamiDelta14_eq hm hF hK hθ h2mb hb3m hα hβ] at hsplit
  rw [hsplit] at hmain
  rw [hmain, hst3, pow_add (2 : ℤ) b m, two_pow_split (a := 1) (b := m) hm,
    two_pow_split (a := 1) (b := 2 * m) (by omega), two_pow_split (a := 1) (b := 3 * m) (by omega)]
  ring
/-- **Theorem 19 (`\label{thm19}`, rational form, repaired sign)**: matches `thm30`
(`main.tex:1579-1581`) with `+ 2 ^ (m + 1) ∑` inside `- (1 / 2 ^ b)(...)`, correcting the printed
`- 2 ^ (m + 1) ∑` in `main.tex:1335, 1455`. -/
theorem bSymbolNorm_kasamiWord_upper_rat {m b : ℕ} {F K : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]
    (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (h2mb : 2 * m < b) (hb3m : b ≤ 3 * m)
    {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) :
    (bSymbolWeight b (kasamiWord m (F := F) θ (α, β)) : ℚ) =
      (2 : ℚ) ^ (2 * m) + (2 : ℚ) ^ m - 1 - 1 / (2 : ℚ) ^ (b - 2 * m) -
        (1 / (2 : ℚ) ^ b) * ((b : ℚ) * ((kasamiCharSum F K α β : ℚ) + (2 : ℚ) ^ m + 1) +
          (2 : ℚ) ^ (m + 1) * ∑ j ∈ Icc 1 (b - 1),
            ((b - j : ℕ) : ℚ) * ((kasamiT3 F θ j α β).card : ℚ)) := by
  have hz := congrArg (Int.cast (R := ℚ))
    (two_pow_mul_bSymbolNorm_kasamiWord_upper hm hF hK hθ h2mb hb3m hα hβ)
  have hpow : (2 : ℚ) ^ b ≠ 0 := pow_ne_zero b (by norm_num)
  have hdiv : (2 : ℚ) ^ (2 * m) * (1 / (2 : ℚ) ^ b) = 1 / (2 : ℚ) ^ (b - 2 * m) := by
    rw [mul_one_div, div_eq_div_iff hpow (pow_ne_zero _ (by norm_num)), one_mul, ← pow_add,
      show 2 * m + (b - 2 * m) = b by omega]
  push_cast at hz
  rw [sum_congr rfl fun j hj ↦ by rw [Nat.cast_sub (by have := mem_Icc.mp hj; omega)], ← hdiv]
  apply mul_left_cancel₀ hpow
  linear_combination hz + ((2 : ℚ) ^ (2 * m) + (b : ℚ) * ((kasamiCharSum F K α β : ℚ) +
    (2 : ℚ) ^ m + 1) + (2 : ℚ) ^ (m + 1) * ∑ j ∈ Icc 1 (b - 1),
      ((b : ℚ) - j) * ((kasamiT3 F θ j α β).card : ℚ)) * (mul_one_div_cancel hpow)
/-- **Counterexample to printed sign in Theorem 19 (`main.tex:1335, 1455`)** at `m = 2, b = 5`. -/
theorem exists_kasamiWord_thm19_printed_ne :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : Algebra (ZMod 2) F)
      (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Algebra (ZMod 2) K)
      (_ : Algebra F K) (_ : IsScalarTower (ZMod 2) F K) (θ : K) (α : K) (β : F),
      Fintype.card F = 2 ^ 2 ∧ Fintype.card K = 2 ^ (2 * 2) ∧
        IsPrimitiveRoot θ (kasamiLength 2) ∧ α ≠ 0 ∧ β ≠ 0 ∧
        let printed : ℚ := (2 : ℚ) ^ (2 * 2) + (2 : ℚ) ^ 2 - 1 - 1 / (2 : ℚ) ^ (5 - 2 * 2) -
          (1 / (2 : ℚ) ^ 5) * ((5 : ℚ) * ((kasamiCharSum F K α β : ℚ) + (2 : ℚ) ^ 2 + 1) -
            (2 : ℚ) ^ (2 + 1) * ∑ j ∈ Icc 1 (5 - 1),
              ((5 - j : ℕ) : ℚ) * ((kasamiT3 F θ j α β).card : ℚ))
        (bSymbolWeight 5 (kasamiWord 2 (F := F) θ (α, β)) : ℚ) < printed ∧
          (bSymbolWeight 5 (kasamiWord 2 (F := F) θ (α, β)) : ℚ) ≠ printed := by
  obtain ⟨F, iF1, iF2, iF3, iF4, K, iK1, iK2, iK3, iK4, iFK, iST, θ, hF, hK, hθ⟩ :=
    exists_kasamiFields (m := 2) (by omega)
  have h1p : ∀ {E : Type} [Field E] [Algebra (ZMod 2) E] {n : ℕ} {γ : E}, 1 < n →
      IsPrimitiveRoot γ n → (1 : E) + γ ≠ 0 := fun hn hγ h0 ↦ absurd
    (hγ.pow_inj (i := 1) (j := 0) hn (by omega) (by simpa using (eq_char2 h0).symm)) (by omega)
  have h1θ := h1p (by rw [kasamiLength_def]; norm_num) hθ
  have h1η := h1p (by norm_num) (isPrimitiveRoot_kasamiEta (by omega : 1 ≤ 2) hF hK hθ)
  let r : F := Algebra.norm F (1 + θ) / (1 + kasamiEta F θ)
  have hr0 : r ≠ 0 := div_ne_zero (Algebra.norm_eq_zero_iff.not.mpr h1θ) h1η
  obtain ⟨y, hy⟩ : ∃ y : F, Algebra.trace (ZMod 2) F y = 1 := by_contra fun hnot ↦ by
    push Not at hnot; exact Algebra.trace_ne_zero (ZMod 2) F
      (LinearMap.ext fun y ↦ by_contra fun hne ↦ hnot y (zmod2_ne_zero hne))
  let β : F := r * y⁻¹
  have hβ0 : β ≠ 0 :=
    mul_ne_zero hr0 (inv_ne_zero fun h0 ↦ by rw [h0, map_zero] at hy; exact zero_ne_one hy)
  refine ⟨F, iF1, iF2, iF3, iF4, K, iK1, iK2, iK3, iK4, iFK, iST, θ, 1, β,
    hF, hK, hθ, one_ne_zero, hβ0, ?_⟩
  have hT1 : 1 ≤ (kasamiT3 F θ 1 (1 : K) β).card := card_pos.mpr ⟨Fin.elim0, by
    rw [mem_kasamiT3_iff F, kasamiTheta_one, kasamiOmega_one]; refine ⟨h1η, h1θ, ?_⟩
    rw [map_one, one_div, show β⁻¹ * r = y by
      simp only [β, mul_inv_rev, inv_inv]; rw [mul_assoc, inv_mul_cancel₀ hr0, mul_one], hy]⟩
  have hsum_pos : (0 : ℚ) < ∑ j ∈ Icc 1 (5 - 1),
      ((5 - j : ℕ) : ℚ) * ((kasamiT3 F θ j (1 : K) β).card : ℚ) := by
    have := single_le_sum (f := fun j ↦ (5 - j) * (kasamiT3 F θ j (1 : K) β).card)
      (fun _ _ ↦ Nat.zero_le _) (show 1 ∈ Icc 1 (5 - 1) by decide)
    exact_mod_cast (by omega : 0 < ∑ j ∈ Icc 1 (5 - 1), (5 - j) * (kasamiT3 F θ j (1 : K) β).card)
  suffices hlt : (bSymbolWeight 5 (kasamiWord 2 (F := F) θ ((1 : K), β)) : ℚ) < _ from ⟨hlt, hlt.ne⟩
  rw [bSymbolNorm_kasamiWord_upper_rat (by omega : 1 ≤ 2) hF hK hθ (b := 5)
    (by omega) (by omega) (α := (1 : K)) one_ne_zero hβ0]; push_cast; linarith
end Theorem19
/-! ### `T_3` upper bound, `A_3 ⊆ Fˣ`, `m = 2` enumerators, and `m = 3` orbit divisibility -/
section BoundsAndExamples
/-- Piecewise upper bound on `#T_3(j; α, β)` (`main.tex:1461-1469`). -/
def kasamiT3Bound (m j : ℕ) : ℕ :=
  if j < m then 2 ^ (j - 1) else if j = m then 2 ^ (m - 1) - 1
  else if j < 2 * m then 2 ^ (j - 1) - 2 ^ (j - m - 1)
  else if j = 2 * m then 2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1
  else 2 ^ (j - 1) - 2 ^ (j - m - 1) - 2 ^ (j - 2 * m - 1)
/-- Definitional expansion of `kasamiT3Bound`. -/
theorem kasamiT3Bound_def (m j : ℕ) : kasamiT3Bound m j =
    if j < m then 2 ^ (j - 1) else if j = m then 2 ^ (m - 1) - 1
    else if j < 2 * m then 2 ^ (j - 1) - 2 ^ (j - m - 1)
    else if j = 2 * m then 2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1
    else 2 ^ (j - 1) - 2 ^ (j - m - 1) - 2 ^ (j - 2 * m - 1) := by rfl
/-- Trivial upper bound `#T_3(j; α, β) ≤ kasamiT3Bound m j` (`main.tex:1460-1469`). -/
theorem card_kasamiT3_le {m j : ℕ} {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (hj1 : 1 ≤ j) (hj3m : j ≤ 3 * m - 1)
    (α : K) (β : F) : (kasamiT3 F θ j α β).card ≤ kasamiT3Bound m j := by
  have hle : (kasamiT3 F θ j α β).card ≤
      2 ^ (j - 1) - ((kasamiGamma1 F θ j).card + (kasamiGamma2 θ j).card) := by
    have hsub : kasamiT3 F θ j α β ⊆ univ \ (kasamiGamma1 F θ j ∪ kasamiGamma2 θ j) := by
      rw [kasamiT3_def]; exact filter_subset _ _
    refine (card_le_card hsub).trans_eq ?_
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      card_union_of_disjoint (disjoint_kasamiGamma1_kasamiGamma2 hm hF hK hθ hj1 hj3m)]
  rw [card_kasamiGamma1_local hm hF hK hθ hj1, card_kasamiGamma2 hm hK hθ hj1] at hle
  rw [kasamiT3Bound_def]; rcases lt_trichotomy j m with h1 | rfl | h1
  · simpa [h1, show j < 2 * m by omega] using hle
  · simpa [show ¬ j < j by omega, show j < 2 * j by omega] using hle
  · rcases lt_trichotomy j (2 * m) with h2 | rfl | h2
    · simpa [show ¬ j < m by omega, show j ≠ m by omega, h2] using hle
    · simpa [show ¬ 2 * m < m by omega, show 2 * m ≠ m by omega,
        show 2 * m - m - 1 = m - 1 by omega, Nat.sub_add_eq] using hle
    · simpa [show ¬ j < m by omega, show j ≠ m by omega, show ¬ j < 2 * m by omega,
        show j ≠ 2 * m by omega, Nat.sub_add_eq] using hle
/-- Every element of `kasamiA3 F θ j` is nonzero (`main.tex:1474`). -/
theorem kasamiA3_subset_nonzero {m j : ℕ} {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m)) (θ : K) :
    (0 : F) ∉ kasamiA3 F θ j ∧ ∀ x ∈ kasamiA3 F θ j, x ≠ 0 := by
  have hmem : ∀ x ∈ kasamiA3 F θ j, x ≠ 0 := fun x hx ↦ by
    rw [kasamiA3_def, mem_image] at hx; obtain ⟨u, hu, rfl⟩ := hx
    have hnot := (mem_sdiff.mp hu).2
    refine div_ne_zero (fun h ↦ ?_) fun h ↦ hnot (mem_union_left _ ((mem_kasamiGamma1_iff F).mpr h))
    have h' := congrArg (algebraMap F K) h
    rw [map_zero, algebraMap_norm_eq_pow_succ hm hF hK] at h'
    exact pow_ne_zero _ (fun hθ0 ↦ hnot (mem_union_right _ (mem_kasamiGamma2_iff.mpr hθ0))) h'
  exact ⟨fun h0 ↦ hmem 0 h0 rfl, hmem⟩
private lemma bSymbolWeight_ge_of_bSymbolMinDist {m b d : ℕ} {F K : Type*} [Field F] [Fintype F]
    [Field K] [Fintype K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    [IsScalarTower (ZMod 2) F K] (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hd : bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) = d) :
    ∀ c ∈ kasamiCode m (F := F) θ, c ≠ 0 → d ≤ bSymbolWeight b c :=
  (le_bSymbolMinDist_iff_bSymbolWeight (kasamiCode_ne_bot hm hF hK hθ)).mp hd.ge
private lemma card_kasamiCode_m2 {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]
    (hF : Fintype.card F = 2 ^ 2) (hK : Fintype.card K = 2 ^ (2 * 2))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2))
    (hfin : (kasamiCode 2 (F := F) θ : Set (Fin (kasamiLength 2) → ZMod 2)).Finite) :
    hfin.toFinset.card = 64 := by
  have _ : Fintype ↥(kasamiCode 2 (F := F) θ) := Fintype.ofFinite _
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := kasamiCode 2 (F := F) θ)
  rw [ZMod.card, finrank_kasamiCode (by omega) hF hK hθ, ← Nat.card_eq_fintype_card] at h
  exact ((Nat.card_eq_card_finite_toFinset hfin).symm.trans h).trans (by norm_num)
/-- **Example (i), `b = 6` (`main.tex:1481-1483`)**: `d_6(C) = 15 = d_6^H(C)` and `1 + 63 X^15`. -/
theorem bSymbolMinDist_and_weightPolynomial_kasamiCode_m2_b6 {F K : Type*}
    [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]
    (hF : Fintype.card F = 2 ^ 2) (hK : Fintype.card K = 2 ^ (2 * 2))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2)) :
    bSymbolMinDist 6 (kasamiCode 2 (F := F) θ : Set (Fin (kasamiLength 2) → ZMod 2)) = 15 ∧
      generalizedHammingWeight (kasamiCode 2 (F := F) θ) 6 = 15 ∧
      bSymbolWeightPolynomial 6 (kasamiCode 2 (F := F) θ : Set (Fin (kasamiLength 2) → ZMod 2)) =
        1 + 63 * X ^ 15 := by
  classical
  have hd6 : bSymbolMinDist 6 (kasamiCode 2 (F := F) θ : Set (Fin (kasamiLength 2) → ZMod 2)) =
      15 := by
    rw [bSymbolMinDist_eq_card_of_finrank_le (isCyclicCode_kasamiCode (by omega) hF hK hθ)
      (kasamiCode_ne_bot (by omega) hF hK hθ) (by rw [finrank_kasamiCode (by omega) hF hK hθ]),
      kasamiLength_def]; norm_num
  have hfin := Set.toFinite (kasamiCode 2 (F := F) θ : Set (Fin (kasamiLength 2) → ZMod 2))
  have h0 : (0 : Fin (kasamiLength 2) → ZMod 2) ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr (kasamiCode 2 (F := F) θ).zero_mem
  refine ⟨hd6, ?_, ?_⟩
  · rw [genHammingWeight_kasamiCode (by omega) hF hK hθ (by omega) (by omega)]; norm_num
  rw [bSymbolWeightPolynomial_eq_sum_X_pow hfin, ← add_sum_erase hfin.toFinset _ h0,
    bSymbolWeight_zero, pow_zero, sum_congr rfl fun c hc ↦ show X ^ bSymbolWeight 6 c = X ^ 15 by
      have hce := mem_erase.mp hc; have := bSymbolWeight_ge_of_bSymbolMinDist (by omega) hF hK hθ
        hd6 c (hfin.mem_toFinset.mp hce.2) hce.1
      have := (bSymbolWeight_le 6 c).trans_eq (by rw [kasamiLength_def])
      rw [show bSymbolWeight 6 c = 15 by omega], sum_const, nsmul_eq_mul, card_erase_of_mem h0,
    card_kasamiCode_m2 hF hK hθ hfin]; norm_num
private lemma existsUnique_proj5_zero_m2 {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]
    (hF : Fintype.card F = 2 ^ 2) (hK : Fintype.card K = 2 ^ (2 * 2))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2)) (i : Fin (kasamiLength 2)) :
    ∃! c : Fin (kasamiLength 2) → ZMod 2,
      c ∈ kasamiCode 2 (F := F) θ ∧ c ≠ 0 ∧ bSymbolRead 5 (kasamiLength 2) c i = 0 := by
  classical
  have hd6 := (bSymbolMinDist_and_weightPolynomial_kasamiCode_m2_b6 hF hK hθ).1
  let C := kasamiCode 2 (F := F) θ
  have hdim : Module.finrank (ZMod 2) C = 6 := finrank_kasamiCode (by omega : 1 ≤ 2) hF hK hθ
  let φ5 : C →ₗ[ZMod 2] (Fin 5 → ZMod 2) := (LinearMap.proj i).comp
    ((bSymbolReadLinearMap 5 (kasamiLength 2) (ZMod 2) (ZMod 2)).comp C.subtype)
  have hφ5 : ∀ c : C, φ5 c = bSymbolRead 5 (kasamiLength 2) c.1 i := fun c ↦ by
    simp [φ5, bSymbolReadLinearMap_apply]
  have hle1 : Module.finrank (ZMod 2) (LinearMap.ker φ5) ≤ 1 := by
    let ψ : LinearMap.ker φ5 →ₗ[ZMod 2] ZMod 2 := ((LinearMap.proj
      ((cyclicShiftPerm (kasamiLength 2) ^ 5) i)).comp C.subtype).domRestrict (LinearMap.ker φ5)
    have hψ0 : ∀ x : LinearMap.ker φ5, ψ x = 0 → x = 0 := fun ⟨c, hcφ⟩ hψ ↦ by
      by_contra hc0; have hnot6 : i ∉ bSymbolSupport 6 c.1 := by
        rw [mem_bSymbolSupport_iff]; rintro ⟨j, hj⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hlt | heq
        · have hc5 := congrFun ((hφ5 c).symm.trans (LinearMap.mem_ker.mp hcφ)) ⟨j.1, hlt⟩
          rw [bSymbolRead_apply] at hc5; exact hj hc5
        · simp only [ψ, LinearMap.domRestrict_apply, LinearMap.comp_apply, LinearMap.proj_apply,
            Submodule.coe_subtype] at hψ; exact hj (by simpa [heq] using hψ)
      have : bSymbolWeight 6 c.1 < 15 := by
        rw [← card_bSymbolSupport, show (15 : ℕ) = (univ : Finset (Fin (kasamiLength 2))).card by
          simp [kasamiLength_def]]
        exact card_lt_card (ssubset_univ_iff.mpr fun hu ↦ hnot6 (by rw [hu]; exact mem_univ i))
      have := bSymbolWeight_ge_of_bSymbolMinDist (by omega) hF hK hθ hd6 c.1 c.2
        fun h ↦ hc0 (Subtype.ext (Subtype.ext h)); omega
    simpa [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective (f := ψ)
      fun x y hxy ↦ Subtype.ext (Subtype.ext (_root_.funext fun j ↦ eq_char2 (congrFun (congrArg
        (fun z : LinearMap.ker φ5 ↦ z.1.1) (hψ0 (x + y) (by
          rw [LinearMap.map_add, hxy]; exact CharTwo.add_self_eq_zero _))) j)))
  have hker1 : Module.finrank (ZMod 2) (LinearMap.ker φ5) = 1 := by
    have := φ5.finrank_range_add_finrank_ker; have := (Submodule.finrank_le
      (LinearMap.range φ5)).trans_eq (by rw [Module.finrank_pi, Fintype.card_fin]); omega
  have _ : Fintype (LinearMap.ker φ5) := Fintype.ofFinite _
  have hcard : Fintype.card (LinearMap.ker φ5) = 2 := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker φ5)
    rwa [ZMod.card, hker1, pow_one] at h
  obtain ⟨v, hv⟩ := card_eq_one.mp (show (univ.erase (0 : LinearMap.ker φ5)).card = 1 by
    rw [card_erase_of_mem (mem_univ _), card_univ, hcard])
  have hv0 : v ≠ 0 := (mem_erase.mp (hv ▸ mem_singleton_self v)).1
  refine ⟨v.1.1, ⟨v.1.2, fun h ↦ hv0 (Subtype.ext (Subtype.ext h)),
    (hφ5 v.1).symm.trans (LinearMap.mem_ker.mp v.2)⟩, fun d ⟨hdm, hd0, hdφ⟩ ↦ ?_⟩
  let d' : LinearMap.ker φ5 := ⟨⟨d, hdm⟩, LinearMap.mem_ker.mpr ((hφ5 ⟨d, hdm⟩).trans hdφ)⟩
  exact congrArg (fun x : LinearMap.ker φ5 ↦ x.1.1) (mem_singleton.mp (hv ▸ mem_erase.mpr
    ⟨fun h ↦ hd0 (congrArg (fun x : LinearMap.ker φ5 ↦ x.1.1) (h : d' = 0)), mem_univ _⟩))
/-- **Example (i), `b = 5` (`main.tex:1478-1480`)**: `d_5(C) = 14` and `1 + 15 X^14 + 48 X^15`. -/
theorem bSymbolMinDist_and_weightPolynomial_kasamiCode_m2_b5 {F K : Type*}
    [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]
    (hF : Fintype.card F = 2 ^ 2) (hK : Fintype.card K = 2 ^ (2 * 2))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2)) :
    bSymbolMinDist 5 (kasamiCode 2 (F := F) θ : Set (Fin (kasamiLength 2) → ZMod 2)) = 14 ∧
      generalizedHammingWeight (kasamiCode 2 (F := F) θ) 5 = 14 ∧
      bSymbolWeightPolynomial 5 (kasamiCode 2 (F := F) θ : Set (Fin (kasamiLength 2) → ZMod 2)) =
        1 + 15 * X ^ 14 + 48 * X ^ 15 := by
  classical
  have hghw5 : generalizedHammingWeight (kasamiCode 2 (F := F) θ) 5 = 14 := by
    rw [genHammingWeight_kasamiCode (by omega) hF hK hθ (by omega) (by omega)]; norm_num
  have hd5 : bSymbolMinDist 5 (kasamiCode 2 (F := F) θ : Set (Fin (kasamiLength 2) → ZMod 2)) =
      14 := by
    have := hghw5 ▸ genHammingWeight_le_bSymbolMinDist_kasamiCode (by omega) hF hK hθ
      (by omega) (by omega)
    have := finrank_kasamiCode (by omega : 1 ≤ 2) hF hK hθ
    have hlt := bSymbolMinDist_lt_succ (kasamiCode 2 (F := F) θ) (r := 5) (by omega)
    rw [(bSymbolMinDist_and_weightPolynomial_kasamiCode_m2_b6 hF hK hθ).1] at hlt; omega
  have hw5_ge := bSymbolWeight_ge_of_bSymbolMinDist (by omega) hF hK hθ hd5
  have h15 : (univ : Finset (Fin (kasamiLength 2))).card = 15 := by simp [kasamiLength_def]
  have hdiff_eq : ∀ {i} {c : Fin (kasamiLength 2) → ZMod 2}, c ∈ kasamiCode 2 (F := F) θ →
      c ≠ 0 → bSymbolRead 5 (kasamiLength 2) c i = 0 →
      bSymbolWeight 5 c = 14 ∧ univ \ bSymbolSupport 5 c = {i} :=
    fun {i c} hc hc0 hci ↦ by
      have hi_not : i ∉ bSymbolSupport 5 c := fun hm ↦ (mem_bSymbolSupport_iff.mp hm).elim
        fun j hj ↦ hj (by simpa [bSymbolRead_apply] using congrFun hci j)
      have : bSymbolWeight 5 c < 15 := by
        rw [← card_bSymbolSupport, ← h15]
        exact card_lt_card (ssubset_univ_iff.mpr fun hu ↦ hi_not (by rw [hu]; exact mem_univ i))
      have := hw5_ge c hc hc0
      have hs := card_sdiff_add_card_eq_card (subset_univ (bSymbolSupport 5 c))
      rw [h15, card_bSymbolSupport, show bSymbolWeight 5 c = 14 by omega] at hs
      obtain ⟨a, ha⟩ := card_eq_one.mp (show (univ \ bSymbolSupport 5 c).card = 1 by omega)
      exact ⟨by omega, (mem_singleton.mp (ha ▸ mem_sdiff.mpr ⟨mem_univ _, hi_not⟩)) ▸ ha⟩
  have huniq := fun i ↦ existsUnique_proj5_zero_m2 (F := F) hF hK hθ i
  have hfin := Set.toFinite (kasamiCode 2 (F := F) θ : Set (Fin (kasamiLength 2) → ZMod 2))
  let S14 := hfin.toFinset.filter fun c ↦ bSymbolWeight 5 c = 14
  have hcw := fun i ↦ (huniq i).choose_spec.1
  have hS14 : S14.card = 15 := by
    rw [← h15]; symm; refine card_bij (fun i _ ↦ (huniq i).choose)
      (fun i _ ↦ mem_filter.mpr ⟨hfin.mem_toFinset.mpr (hcw i).1,
        (hdiff_eq (hcw i).1 (hcw i).2.1 (hcw i).2.2).1⟩)
      (fun i₁ _ i₂ _ heq ↦ singleton_injective ((hdiff_eq (hcw i₁).1 (hcw i₁).2.1
        (hcw i₁).2.2).2.symm.trans (heq ▸ (hdiff_eq (hcw i₂).1 (hcw i₂).2.1 (hcw i₂).2.2).2)))
      fun c hc ↦ by
        have hc' := mem_filter.mp hc
        have hs := card_sdiff_add_card_eq_card (subset_univ (bSymbolSupport 5 c))
        rw [h15, card_bSymbolSupport, hc'.2] at hs
        obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (univ \ bSymbolSupport 5 c).card by omega)
        exact ⟨i, mem_univ _, ((huniq i).choose_spec.2 c ⟨hfin.mem_toFinset.mp hc'.1,
          fun h ↦ by simp [h] at hc', _root_.funext fun j ↦ by
            rw [bSymbolRead_apply]; by_contra hj
            exact (mem_sdiff.mp hi).2 (mem_bSymbolSupport_iff.mpr ⟨j, hj⟩)⟩).symm⟩
  have h0 : (0 : Fin (kasamiLength 2) → ZMod 2) ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr (kasamiCode 2 (F := F) θ).zero_mem
  have hS14_sub : S14 ⊆ hfin.toFinset.erase 0 := fun c hc ↦
    let hc' := mem_filter.mp hc; mem_erase.mpr ⟨fun h0 ↦ by simp [h0] at hc', hc'.1⟩
  have hrem : (hfin.toFinset.erase 0 \ S14).card = 48 := by
    have hs := card_sdiff_add_card_eq_card hS14_sub
    rw [card_erase_of_mem h0, card_kasamiCode_m2 hF hK hθ hfin, hS14] at hs; omega
  refine ⟨hd5, hghw5, ?_⟩
  rw [bSymbolWeightPolynomial_eq_sum_X_pow hfin, ← add_sum_erase hfin.toFinset _ h0,
    bSymbolWeight_zero, pow_zero, ← sum_sdiff hS14_sub,
    sum_congr rfl fun c hc ↦ show X ^ bSymbolWeight 5 c = X ^ 15 by
      have hs := mem_sdiff.mp hc; have hce := mem_erase.mp hs.1
      have := hw5_ge c (hfin.mem_toFinset.mp hce.2) hce.1
      have := (bSymbolWeight_le 5 c).trans_eq (by rw [kasamiLength_def])
      have : bSymbolWeight 5 c ≠ 14 := fun h ↦ hs.2 (mem_filter.mpr ⟨hce.2, h⟩)
      rw [show bSymbolWeight 5 c = 15 by omega],
    sum_congr rfl fun c hc ↦ show X ^ bSymbolWeight 5 c = X ^ 14 by rw [(mem_filter.mp hc).2],
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hS14, hrem]; norm_num; ring
/-- **Orbit divisibility (`2m < b`)**: every weight `1 ≤ w < n` in `kasamiCode m θ` partitions
into cyclic shift orbits of exact size `n = kasamiLength m`, so `n ∣ A_w^{(b)}(C)`. -/
theorem dvd_bSymbolWeightDistribution_of_two_mul_lt {m b w : ℕ} {F K : Type*}
    [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]
    (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (h2mb : 2 * m < b)
    (hw1 : 1 ≤ w) (hwn : w < kasamiLength m) :
    kasamiLength m ∣ bSymbolWeightDistribution b
      (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) w := by
  classical
  let n := kasamiLength m; let L := (cyclicShiftEquiv (ZMod 2) n).symm
  have hfin := Set.toFinite (kasamiCode m (F := F) θ : Set (Fin n → ZMod 2))
  let S := hfin.toFinset.filter fun c ↦ bSymbolWeight b c = w
  rw [bSymbolWeightDistribution_eq_card_filter hfin]; change n ∣ S.card
  let orb (c : Fin n → ZMod 2) := univ.image fun t : Fin n ↦ (L ^ (t : ℕ)) c
  have hLn : L ^ n = 1 := LinearEquiv.ext fun c ↦ _root_.funext fun i ↦ by
    have _ : NeZero n := neZero_kasamiLength hm; rw [leftCyclicShift_pow_apply,
      FunLike.coe_one_eq_id, id_eq]; congr 1; exact Fin.ext (by
      rw [cyclicShiftPerm_pow_apply_val, Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
  have hL_pow : ∀ (u k : ℕ) (c : Fin n → ZMod 2), (L ^ k) ((L ^ u) c) = (L ^ (k + u)) c ∧
      bSymbolWeight b ((L ^ u) c) = bSymbolWeight b c := fun u k c ↦
    ⟨by rw [← mul_apply_eq_comp, ← pow_add], Nat.rec rfl
      (fun m ih ↦ by rw [pow_succ', mul_apply_eq_comp, bSymbolWeight_leftCyclicShift, ih]) u⟩
  have horb_card : ∀ c ∈ S, (orb c).card = n := fun c hcS ↦ by
    have hcw : bSymbolWeight b c = w := (mem_filter.mp hcS).2
    obtain ⟨α, β, rfl⟩ := mem_kasamiCode_iff.mp (hfin.mem_toFinset.mp (mem_filter.mp hcS).1)
    have hα0 : α ≠ 0 := fun h0 ↦ by
      subst h0; have hup := bSymbolNorm_kasamiWord_upper_of_zero_or hm hF hK hθ h2mb 0 β
      by_cases hβ0 : β = 0 <;> [have := hup.1 ⟨rfl, hβ0⟩;
        have := (hup.2 (Or.inr ⟨rfl, hβ0⟩)).trans (kasamiLength_def m).symm] <;> omega
    refine (card_image_of_injective _ fun t₁ t₂ ht ↦ ?_).trans (Fintype.card_fin n)
    rw [leftCyclicShift_pow_kasamiWord hm hF hK hθ,
      leftCyclicShift_pow_kasamiWord hm hF hK hθ] at ht
    exact Fin.ext (hθ.pow_inj t₁.2 t₂.2
      (mul_left_cancel₀ hα0 (congrArg Prod.fst (kasamiWord_injective hm hF hK hθ ht))))
  have horb_sub : ∀ {c₁ c₂} {t₁ t₂ : Fin n},
      (L ^ (t₁ : ℕ)) c₁ = (L ^ (t₂ : ℕ)) c₂ → orb c₂ ⊆ orb c₁ := fun {c₁ c₂ t₁ t₂} hx y hy ↦ by
    obtain ⟨k, -, rfl⟩ := mem_image.mp hy; refine mem_image.mpr
      ⟨⟨((k : ℕ) + (n - t₂) + t₁) % n, Nat.mod_lt _ (kasamiLength_pos hm)⟩, mem_univ _, ?_⟩
    have hmod : ∀ u, (L ^ (u % n)) c₁ = (L ^ u) c₁ := fun u ↦ by
      conv_rhs => rw [← Nat.div_add_mod u n, add_comm, pow_add, pow_mul, hLn, one_pow, mul_one]
    have hL2 : (L ^ ((k : ℕ) + (n - t₂))) ((L ^ (t₂ : ℕ)) c₂) = (L ^ (k : ℕ)) c₂ := by
      rw [(hL_pow t₂ _ c₂).1, show (k : ℕ) + (n - t₂) + t₂ = k + n by omega,
        pow_add, mul_apply_eq_comp, hLn]; rfl
    exact (hmod _).trans (by rw [← (hL_pow t₁ ((k : ℕ) + (n - t₂)) c₁).1, hx, hL2])
  let P := S.image orb
  have hP_part : P.biUnion id = S := by
    ext c; simp only [P, mem_biUnion, mem_image, id_eq]
    refine ⟨fun ⟨_, ⟨d, hdS, rfl⟩, hc⟩ ↦ ?_, fun hcS ↦
      ⟨orb c, ⟨c, hcS, rfl⟩, mem_image.mpr ⟨⟨0, kasamiLength_pos hm⟩, mem_univ _, by simp⟩⟩⟩
    obtain ⟨t, -, rfl⟩ := mem_image.mp hc; have hc := mem_filter.mp hdS
    exact mem_filter.mpr ⟨hfin.mem_toFinset.mpr (leftCyclicShift_pow_mem_of_isCyclicCode
      (isCyclicCode_kasamiCode hm hF hK hθ) (hfin.mem_toFinset.mp hc.1) _),
      (hL_pow t 0 d).2.trans hc.2⟩
  have hP_disj : (P : Set (Finset (Fin n → ZMod 2))).PairwiseDisjoint id := by
    intro A hA B hB hAB; obtain ⟨c₁, _, rfl⟩ := mem_image.mp (mem_coe.mp hA)
    obtain ⟨c₂, _, rfl⟩ := mem_image.mp (mem_coe.mp hB)
    dsimp only [Function.onFun, id_eq]; rw [disjoint_left]; intro x hx₁ hx₂
    obtain ⟨t₁, -, rfl⟩ := mem_image.mp hx₁; obtain ⟨t₂, -, hx2⟩ := mem_image.mp hx₂
    exact hAB (Subset.antisymm (horb_sub hx2) (horb_sub hx2.symm))
  rw [← hP_part, card_biUnion hP_disj, sum_congr rfl (g := fun _ ↦ n) fun A hA ↦ by
      obtain ⟨c, hcS, rfl⟩ := mem_image.mp hA; exact horb_card c hcS,
    sum_const, smul_eq_mul]; exact dvd_mul_left n _
/-- **Refutation of printed `main.tex:1486`**: `63 ∣ A_w^{(7)}` for `1 ≤ w < 63`,
refuting `61` and `64`. -/
theorem not_weightDistribution_kasamiCode_m3_b7_printed {F K : Type*}
    [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]
    (hF : Fintype.card F = 2 ^ 3) (hK : Fintype.card K = 2 ^ (2 * 3))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 3)) :
    bSymbolWeightDistribution 7
        (kasamiCode 3 (F := F) θ : Set (Fin (kasamiLength 3) → ZMod 2)) 61 ≠ 61 ∧
      bSymbolWeightDistribution 7
        (kasamiCode 3 (F := F) θ : Set (Fin (kasamiLength 3) → ZMod 2)) 62 ≠ 64 := by
  have hlen : kasamiLength 3 = 63 := by rw [kasamiLength_def]; norm_num
  have hdvd : ∀ w, 1 ≤ w → w < 63 → 63 ∣ bSymbolWeightDistribution 7
      (kasamiCode 3 (F := F) θ : Set (Fin (kasamiLength 3) → ZMod 2)) w := fun w hw1 hw63 ↦
    (dvd_of_eq hlen.symm).trans (dvd_bSymbolWeightDistribution_of_two_mul_lt (by omega) hF hK hθ
      (b := 7) (by omega) hw1 (hlen ▸ hw63))
  exact ⟨fun h ↦ by have := hdvd 61 (by omega) (by omega); rw [h] at this; omega,
    fun h ↦ by have := hdvd 62 (by omega) (by omega); rw [h] at this; omega⟩
end BoundsAndExamples
end Papers.arxiv_2112_04019
