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

public import Papers.arxiv_2112_04019.SmallRange
public import Papers.arxiv_2112_04019.MiddleRange
public import Papers.arxiv_2112_04019.UpperRange

/-!
# Kasami Codes: Conclusion (Theorem 30), Hierarchy Monotonicity, and `m = 2` Enumerators

Formalizes Section 4 and the remaining weight-hierarchy and concrete enumerator
claims of Zhu–Shi (`arXiv:2112.04019v1`):

* Invariant reductions (`main.tex:1534-1541`): $\mathcal{T}_3 = \mathcal{T}_2 = \mathcal{T}_1$
  when $1 \le b \le m$ and $\mathcal{T}_3 = \mathcal{T}_2$ when $m < b \le 2m$.
* Cyclic hierarchy monotonicity (`main.tex:179`): strict monotonicity
  $d_1(C) < d_2(C) < \dots < d_{3m}(C)$ and stabilization $d_b(C) = n$ for $3m \le b$.
* Theorem 30 (`\label{thm30}`, `main.tex:1544-1595`): complete piecewise characterization of
  $w_b(\mathbf{c}(\alpha, \beta))$ in terms of $\#\mathcal{T}_3(j; \alpha, \beta)$ across all
  $(\alpha, \beta) \in \mathbb{F}_{q^2} \times \mathbb{F}_q$ and $1 \le b \le n$, together with the
  range bounds for $d_b(C)$ in all four regimes.
* `m = 2` weight enumerators for $b = 3, 4$ (`main.tex:1070, 1073`):
  $1 + 15 T^{12} + 15 T^{13} + 30 T^{14} + 3 T^{15}$ and $1 + 15 T^{13} + 15 T^{14} + 33 T^{15}$.

## Main declarations

* `Papers.arxiv_2112_04019.kasamiT3_eq_kasamiT2_of_lt`,
  `Papers.arxiv_2112_04019.kasamiT2_eq_kasamiT1_of_lt`,
  `Papers.arxiv_2112_04019.kasamiT3_eq_kasamiT2_eq_kasamiT1_small`,
  `Papers.arxiv_2112_04019.kasamiT3_eq_kasamiT2_middle`.
* `Papers.arxiv_2112_04019.bSymbolMinDist_kasamiCode_strictMonoOn`,
  `Papers.arxiv_2112_04019.bSymbolMinDist_kasamiCode_eq_length_of_le`,
  `Papers.arxiv_2112_04019.bSymbolMinDist_one_kasamiCode`.
* `Papers.arxiv_2112_04019.thm30_bSymbolNorm_kasamiWord`,
  `Papers.arxiv_2112_04019.thm30_bSymbolMinDist_range`.
* `Papers.arxiv_2112_04019.bSymbolWeightPolynomial_three_kasamiCode_m2`,
  `Papers.arxiv_2112_04019.bSymbolWeightPolynomial_four_kasamiCode_m2`.

## Source correspondence

* `main.tex` (`arXiv:2112.04019v1`):
  * Section 1 (`main.tex:179`): `bSymbolMinDist_kasamiCode_strictMonoOn`,
    `bSymbolMinDist_kasamiCode_eq_length_of_le`, `bSymbolMinDist_one_kasamiCode`.
  * Section 3.2, Example (`main.tex:1069-1075`):
    `bSymbolWeightPolynomial_three_kasamiCode_m2`, `bSymbolWeightPolynomial_four_kasamiCode_m2`.
  * Section 4, Conclusion (`main.tex:1534-1595`): `kasamiT3_eq_kasamiT2_eq_kasamiT1_small`,
    `kasamiT3_eq_kasamiT2_middle`, `thm30_bSymbolNorm_kasamiWord`, `thm30_bSymbolMinDist_range`.
-/

public section

namespace Papers.arxiv_2112_04019

open Finset Polynomial TauCeti InformationTheory

/-! ### Invariant reductions (`T_3 = T_2 = T_1` and `T_3 = T_2`) -/

section InvariantReduction

variable {m b j : ℕ} {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]

omit [Fintype F] in
/-- For `1 ≤ j < 2 * m`, $\mathcal{T}_3(j; \alpha, \beta) = \mathcal{T}_2(j; \alpha, \beta)$
because $\Gamma_2(j) = \emptyset$. -/
theorem kasamiT3_eq_kasamiT2_of_lt (hm : 1 ≤ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (hj1 : 1 ≤ j) (hj2m : j < 2 * m)
    (α : K) (β : F) :
    kasamiT3 F θ j α β = kasamiT2 F θ j α β := by
  rw [kasamiT3_def, kasamiT2_def, kasamiGamma2_eq_empty_of_lt hm hK hθ hj1 hj2m, union_empty]

omit [DecidableEq K] in
/-- For `1 ≤ j < m`, $\mathcal{T}_2(j; \alpha, \beta) = \mathcal{T}_1(j; \alpha, \beta)$
because $\Gamma_1(j) = \emptyset$. -/
theorem kasamiT2_eq_kasamiT1_of_lt (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hj1 : 1 ≤ j) (hjm : j < m) (α : K) (β : F) :
    kasamiT2 F θ j α β = kasamiT1 F θ j α β := by
  rw [kasamiT2_def, kasamiT1_def, kasamiGamma1_eq_empty_of_lt hm hF hK hθ hj1 hjm, sdiff_empty]

/-- **Section 4 (`main.tex:1537-1538`)**: When `1 ≤ b ≤ m` and `1 ≤ j ≤ b - 1`, all three sets
$\mathcal{T}_3$, $\mathcal{T}_2$, $\mathcal{T}_1$ coincide. -/
theorem kasamiT3_eq_kasamiT2_eq_kasamiT1_small (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hbm : b ≤ m) (hj : j ∈ Icc 1 (b - 1)) (α : K) (β : F) :
    kasamiT3 F θ j α β = kasamiT2 F θ j α β ∧ kasamiT2 F θ j α β = kasamiT1 F θ j α β := by
  have h1 : 1 ≤ j := (mem_Icc.mp hj).1
  have hjm : j < m := lt_of_le_of_lt (mem_Icc.mp hj).2 (by omega)
  exact ⟨kasamiT3_eq_kasamiT2_of_lt hm hK hθ h1 (by omega) α β,
    kasamiT2_eq_kasamiT1_of_lt hm hF hK hθ h1 hjm α β⟩

omit [Fintype F] in
/-- **Section 4 (`main.tex:1539`)**: When `m < b ≤ 2 * m` and `1 ≤ j ≤ b - 1`,
$\mathcal{T}_3(j; \alpha, \beta) = \mathcal{T}_2(j; \alpha, \beta)$. -/
theorem kasamiT3_eq_kasamiT2_middle (hm : 1 ≤ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (hb2m : b ≤ 2 * m)
    (hj : j ∈ Icc 1 (b - 1)) (α : K) (β : F) :
    kasamiT3 F θ j α β = kasamiT2 F θ j α β := by
  have h1 : 1 ≤ j := (mem_Icc.mp hj).1
  have hb1 : 1 ≤ b := le_trans h1 ((mem_Icc.mp hj).2.trans (Nat.sub_le b 1))
  have hj2m : j < 2 * m := Nat.lt_of_le_of_lt (mem_Icc.mp hj).2
    (Nat.sub_lt hb1 one_pos) |>.trans_le hb2m
  exact kasamiT3_eq_kasamiT2_of_lt hm hK hθ h1 hj2m α β

end InvariantReduction

/-! ### Section 1 hierarchy monotonicity (`main.tex:179`) -/

section HierarchyMonotonicity

variable {m b : ℕ} {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]

/-- **Section 1 (`main.tex:179`)**: `d_1(C) = d_1^H(C) = 2^(2m-1) - 2^(m-1)`. -/
theorem bSymbolMinDist_one_kasamiCode (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) :
    bSymbolMinDist 1 (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) =
      2 ^ (2 * m - 1) - 2 ^ (m - 1) := by
  rw [bSymbolMinDist_one_eq_hammingMinDist, hammingMinDist_kasamiCode hm hF hK hθ]

/-- **Section 1 (`main.tex:179`)**: `b ↦ d_b(C)` is strictly increasing on `0..3m`. -/
theorem bSymbolMinDist_kasamiCode_strictMonoOn (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) :
    StrictMonoOn
      (fun b ↦ bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)))
      (Set.Iic (3 * m)) := by
  simpa only [finrank_kasamiCode hm hF hK hθ] using
    bSymbolMinDist_strictMonoOn (kasamiCode m (F := F) θ)

/-- **Section 1 (`main.tex:179`)**: `d_b(C) = n` for all `3 * m ≤ b`. -/
theorem bSymbolMinDist_kasamiCode_eq_length_of_le (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (h3mb : 3 * m ≤ b) :
    bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) =
      kasamiLength m :=
  bSymbolMinDist_eq_card_of_finrank_le (isCyclicCode_kasamiCode hm hF hK hθ)
    (kasamiCode_ne_bot hm hF hK hθ) (by rwa [finrank_kasamiCode hm hF hK hθ])

end HierarchyMonotonicity

/-! ### Theorem 30 (`\label{thm30}`, `main.tex:1544-1595`) -/

section Theorem30

variable {m b : ℕ} {F K : Type*} [Field F] [Fintype F]
  [Field K] [Fintype K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
  [IsScalarTower (ZMod 2) F K]

private lemma bSymbolNorm_kasamiWord_of_zero_right (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hb1 : 1 ≤ b) {α : K} (hα : α ≠ 0) :
    bSymbolWeight b (kasamiWord m (F := F) θ (α, 0)) =
      if b ≤ 2 * m then (2 ^ b - 1) * 2 ^ (2 * m - b) else kasamiLength m := by
  classical
  by_cases hbm : b ≤ m
  · simp only [show b ≤ 2 * m by omega, ↓reduceIte]
    exact (bSymbolNorm_kasamiWord_small_of_zero_or hm hF hK hθ hb1 hbm α 0).2.1 ⟨hα, rfl⟩
  · by_cases hb2m : b ≤ 2 * m
    · simp only [hb2m, ↓reduceIte]
      have hm2 := bSymbolNorm_kasamiWord_middle_of_zero_or hm hF hK hθ (by omega) hb2m α (0 : F)
        (Or.inr rfl)
      simpa [hα] using hm2
    · simp only [hb2m, ↓reduceIte, kasamiLength_def]
      exact (bSymbolNorm_kasamiWord_upper_of_zero_or hm hF hK hθ (by omega) α (0 : F)).2
        (Or.inl ⟨hα, rfl⟩)

private lemma bSymbolNorm_kasamiWord_of_zero_left (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hb1 : 1 ≤ b) {β : F} (hβ : β ≠ 0) :
    bSymbolWeight b (kasamiWord m (F := F) θ (0, β)) =
      if b ≤ m then (2 ^ b - 1) * (2 ^ (2 * m - b) + 2 ^ (m - b)) else kasamiLength m := by
  classical
  by_cases hbm : b ≤ m
  · simp only [hbm, ↓reduceIte]
    exact (bSymbolNorm_kasamiWord_small_of_zero_or hm hF hK hθ hb1 hbm 0 β).2.2 ⟨rfl, hβ⟩
  · simp only [hbm, ↓reduceIte]
    by_cases hb2m : b ≤ 2 * m
    · have hm2 := bSymbolNorm_kasamiWord_middle_of_zero_or hm hF hK hθ (by omega) hb2m (0 : K) β
        (Or.inl rfl)
      simpa [hβ, kasamiLength_def] using hm2
    · exact (bSymbolNorm_kasamiWord_upper_of_zero_or hm hF hK hθ (by omega) (0 : K) β).2
        (Or.inr ⟨rfl, hβ⟩) |>.trans (kasamiLength_def m).symm

/-- **Theorem 30 (`\label{thm30}`, part 1, `main.tex:1547-1586`)**: Complete piecewise evaluation of
`w_b(c(α, β))` in terms of `S(α, β)` and `#T_3(j; α, β)` across all `(α, β) ∈ K × F` and
`1 ≤ b`. -/
theorem thm30_bSymbolNorm_kasamiWord [DecidableEq F] [DecidableEq K] (hm : 1 ≤ m)
    (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hb1 : 1 ≤ b) (α : K) (β : F) :
    (α = 0 ∧ β = 0 → bSymbolWeight b (kasamiWord m (F := F) θ (α, β)) = 0) ∧
    (α = 0 ∧ β ≠ 0 →
      (b ≤ m → bSymbolWeight b (kasamiWord m (F := F) θ (α, β)) =
        (2 ^ b - 1) * (2 ^ (2 * m - b) + 2 ^ (m - b))) ∧
      (m + 1 ≤ b → bSymbolWeight b (kasamiWord m (F := F) θ (α, β)) = kasamiLength m)) ∧
    (α ≠ 0 ∧ β = 0 →
      (b ≤ 2 * m → bSymbolWeight b (kasamiWord m (F := F) θ (α, β)) =
        (2 ^ b - 1) * 2 ^ (2 * m - b)) ∧
      (2 * m + 1 ≤ b → bSymbolWeight b (kasamiWord m (F := F) θ (α, β)) = kasamiLength m)) ∧
    (α ≠ 0 ∧ β ≠ 0 →
      (b ≤ m → (bSymbolWeight b (kasamiWord m (F := F) θ (α, β)) : ℚ) =
        (2 : ℚ) ^ (2 * m) + (2 : ℚ) ^ m - (2 : ℚ) ^ (2 * m - b) - (2 : ℚ) ^ (m - b) -
          (b : ℚ) * ((kasamiCharSum F K α β : ℚ) + (2 : ℚ) ^ m + 1) / (2 : ℚ) ^ b -
          (2 : ℚ) ^ (m + 1 - b) * ∑ j ∈ Icc 1 (b - 1),
            ((b - j : ℕ) : ℚ) * ((kasamiT3 F θ j α β).card : ℚ)) ∧
      (m + 1 ≤ b ∧ b ≤ 2 * m → (bSymbolWeight b (kasamiWord m (F := F) θ (α, β)) : ℚ) =
        (2 : ℚ) ^ (2 * m) + (2 : ℚ) ^ m - (2 : ℚ) ^ (2 * m - b) - 1 -
          (b : ℚ) * ((kasamiCharSum F K α β : ℚ) + (2 : ℚ) ^ m + 1) / (2 : ℚ) ^ b -
          (1 / (2 : ℚ) ^ (b - m - 1)) * ∑ j ∈ Icc 1 (b - 1),
            ((b - j : ℕ) : ℚ) * ((kasamiT3 F θ j α β).card : ℚ)) ∧
      (2 * m + 1 ≤ b ∧ b ≤ 3 * m → (bSymbolWeight b (kasamiWord m (F := F) θ (α, β)) : ℚ) =
        (2 : ℚ) ^ (2 * m) + (2 : ℚ) ^ m - 1 - 1 / (2 : ℚ) ^ (b - 2 * m) -
          (b : ℚ) * ((kasamiCharSum F K α β : ℚ) + (2 : ℚ) ^ m + 1) / (2 : ℚ) ^ b -
          (1 / (2 : ℚ) ^ (b - m - 1)) * ∑ j ∈ Icc 1 (b - 1),
            ((b - j : ℕ) : ℚ) * ((kasamiT3 F θ j α β).card : ℚ)) ∧
      (3 * m + 1 ≤ b → bSymbolWeight b (kasamiWord m (F := F) θ (α, β)) = kasamiLength m)) := by
  refine ⟨fun ⟨hα, hβ⟩ ↦ by subst hα hβ; change bSymbolWeight b (kasamiWord m θ 0) = 0; simp,
    fun ⟨hα, hβ⟩ ↦ ⟨fun hbm ↦ ?_, fun hmb ↦ ?_⟩,
    fun ⟨hα, hβ⟩ ↦ ⟨fun hb2m ↦ ?_, fun h2mb ↦ ?_⟩,
    fun ⟨hα, hβ⟩ ↦ ⟨fun hbm ↦ ?_, fun ⟨hmb, hb2m⟩ ↦ ?_, fun ⟨h2mb, hb3m⟩ ↦ ?_, fun h3mb ↦ ?_⟩⟩
  · subst hα; simpa [hbm] using bSymbolNorm_kasamiWord_of_zero_left hm hF hK hθ hb1 hβ
  · subst hα; simpa [show ¬ b ≤ m by omega] using
      bSymbolNorm_kasamiWord_of_zero_left hm hF hK hθ hb1 hβ
  · subst hβ; simpa [hb2m] using bSymbolNorm_kasamiWord_of_zero_right hm hF hK hθ hb1 hα
  · subst hβ; simpa [show ¬ b ≤ 2 * m by omega] using
      bSymbolNorm_kasamiWord_of_zero_right hm hF hK hθ hb1 hα
  · have hr := bSymbolNorm_kasamiWord_small_rat hm hF hK hθ hb1 hbm α hβ
    have hT : ∑ j ∈ Icc 1 (b - 1), ((b - j : ℕ) : ℚ) * ((kasamiT1 F θ j α β).card : ℚ) =
        ∑ j ∈ Icc 1 (b - 1), ((b - j : ℕ) : ℚ) * ((kasamiT3 F θ j α β).card : ℚ) :=
      sum_congr rfl fun j hj ↦ by
        obtain ⟨h32, h21⟩ := kasamiT3_eq_kasamiT2_eq_kasamiT1_small hm hF hK hθ hbm hj α β
        rw [h32, h21]
    have hpow : (2 : ℚ) ^ ((m + 1 : ℤ) - b) = (2 : ℚ) ^ (m + 1 - b) := by
      rw [← zpow_natCast (2 : ℚ), Nat.cast_sub (by omega)]; push_cast; rfl
    simpa [hT, hpow] using hr
  · have hr := bSymbolNorm_kasamiWord_middle_rat hm hF hK hθ (by omega) hb2m hα hβ
    have hT : ∑ j ∈ Icc 1 (b - 1), ((b - j : ℕ) : ℚ) * ((kasamiT2 F θ j α β).card : ℚ) =
        ∑ j ∈ Icc 1 (b - 1), ((b - j : ℕ) : ℚ) * ((kasamiT3 F θ j α β).card : ℚ) :=
      sum_congr rfl fun j hj ↦ by
        rw [kasamiT3_eq_kasamiT2_middle hm hK hθ hb2m hj α β]
    have hdiv : (b : ℚ) * ((kasamiCharSum F K α β : ℚ) + (2 : ℚ) ^ m + 1) / (2 : ℚ) ^ b =
        (1 / (2 : ℚ) ^ b) * ((b : ℚ) * ((kasamiCharSum F K α β : ℚ) + (2 : ℚ) ^ m + 1)) := by
      ring
    simpa [hT, ← hdiv] using hr
  · have hr := bSymbolNorm_kasamiWord_upper_rat hm hF hK hθ (by omega) hb3m hα hβ
    have h2b : (2 : ℚ) ^ b ≠ 0 := by positivity
    have hmul : (1 / (2 : ℚ) ^ b) * ((2 : ℚ) ^ (m + 1) *
        ∑ j ∈ Icc 1 (b - 1), ((b - j : ℕ) : ℚ) * ((kasamiT3 F θ j α β).card : ℚ)) =
        (1 / (2 : ℚ) ^ (b - m - 1)) *
        ∑ j ∈ Icc 1 (b - 1), ((b - j : ℕ) : ℚ) * ((kasamiT3 F θ j α β).card : ℚ) := by
      have hp : (1 : ℚ) / (2 : ℚ) ^ b * (2 : ℚ) ^ (m + 1) = 1 / (2 : ℚ) ^ (b - m - 1) := by
        rw [one_div_mul_eq_div, div_eq_div_iff h2b (by positivity), one_mul, ← pow_add]
        congr 1; omega
      rw [← mul_assoc, hp]
    have hdiv : (1 / (2 : ℚ) ^ b) *
        ((b : ℚ) * ((kasamiCharSum F K α β : ℚ) + (2 : ℚ) ^ m + 1)) =
        (b : ℚ) * ((kasamiCharSum F K α β : ℚ) + (2 : ℚ) ^ m + 1) / (2 : ℚ) ^ b := by ring
    rw [mul_add, hdiv, hmul] at hr
    linarith
  · exact (bSymbolNorm_kasamiWord_large hm hF hK hθ (by omega) (by simp [hα, hβ])).trans
      (kasamiLength_def m).symm

/-- **Theorem 30 (`\label{thm30}`, part 2, `main.tex:1587-1595`)**: Range bounds on the minimum
`b`-symbol distance `d_b(C)` of the Kasami code across all four regimes of `1 ≤ b`. -/
theorem thm30_bSymbolMinDist_range (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hb1 : 1 ≤ b) :
    (b ≤ m → (2 ^ b - 1) * (2 ^ (2 * m - b) - 2 ^ (m - b)) ≤
        bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) ∧
      bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) ≤
        (2 ^ b - 1) * 2 ^ (2 * m - b)) ∧
    (m + 1 ≤ b ∧ b ≤ 2 * m → 2 ^ (2 * m) - 2 ^ m - 2 ^ (2 * m - b) + 1 ≤
        bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) ∧
      bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) ≤
        (2 ^ b - 1) * 2 ^ (2 * m - b)) ∧
    (2 * m + 1 ≤ b ∧ b ≤ 3 * m → 2 ^ (2 * m) - 2 ^ (3 * m - b) ≤
        bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) ∧
      bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) ≤
        kasamiLength m) ∧
    (3 * m + 1 ≤ b →
      bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) =
        kasamiLength m) := by
  have hword10 : ∀ hb2m : b ≤ 2 * m,
      bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) ≤
        (2 ^ b - 1) * 2 ^ (2 * m - b) := fun hb2m ↦ by
    have hmem := kasamiWord_mem_kasamiCode m (F := F) θ 1 0
    have hne : kasamiWord m (F := F) θ (1, 0) ≠ 0 := fun h0 ↦
      one_ne_zero ((kasamiWord_eq_zero_iff hm hF hK hθ 1 0).mp h0).1
    have hle := bSymbolMinDist_le_bSymbolWeight (b := b) (kasamiCode m (F :=
      F) θ).zero_mem hmem hne
    simpa [hb2m] using hle.trans_eq
      (bSymbolNorm_kasamiWord_of_zero_right hm hF hK hθ hb1 one_ne_zero)
  refine ⟨fun hbm ↦ ⟨?_, hword10 (by omega)⟩, fun ⟨hmb, hb2m⟩ ↦ ⟨?_, hword10 hb2m⟩,
    fun ⟨h2mb, hb3m⟩ ↦ ⟨?_, bSymbolMinDist_le_card b _⟩, fun h3mb ↦ ?_⟩
  · have hlo := genHammingWeight_le_bSymbolMinDist_kasamiCode hm hF hK hθ hb1 (by omega)
    rw [genHammingWeight_kasamiCode hm hF hK hθ hb1 (by omega)] at hlo
    simpa [hbm] using hlo
  · have hlo := genHammingWeight_le_bSymbolMinDist_kasamiCode hm hF hK hθ hb1 (by omega)
    rw [genHammingWeight_kasamiCode hm hF hK hθ hb1 (by omega)] at hlo
    simpa [show ¬ b ≤ m by omega, hb2m] using hlo
  · have hlo := genHammingWeight_le_bSymbolMinDist_kasamiCode hm hF hK hθ hb1 hb3m
    rw [genHammingWeight_kasamiCode hm hF hK hθ hb1 hb3m] at hlo
    simpa [show ¬ b ≤ m by omega, show ¬ b ≤ 2 * m by omega] using hlo
  · rw [bSymbolMinDist_kasamiCode_large hm hF hK hθ (by omega), kasamiLength_def]

end Theorem30

/-! ### Exact `m = 2` weight polynomials for `b = 3, 4` (`main.tex:1070, 1073`) -/

section ExampleM2Enumerators

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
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
private noncomputable def m2Ratio' (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K]
    (θ : K) : F := Algebra.norm F (1 + θ) / (1 + kasamiEta F θ)
private lemma m2_ratio_props' {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] (hF : Fintype.card F = 2 ^ 2)
    (hK : Fintype.card K = 2 ^ (2 * 2)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2)) :
    1 + kasamiEta F θ ≠ 0 ∧ m2Ratio' F θ ≠ 0 ∧ m2Ratio' F θ ≠ 1 ∧ m2Ratio' F θ ^ 3 = 1 ∧
      1 + kasamiEta F θ + kasamiEta F θ ^ 2 = 0 ∧ kasamiEta F θ ≠ 0 ∧ kasamiEta F θ ≠ 1 ∧
      kasamiEta F θ ^ 3 = 1 ∧ 1 + m2Ratio' F θ + m2Ratio' F θ ^ 2 = 0 ∧
      (m2Ratio' F θ = kasamiEta F θ ∨ m2Ratio' F θ = kasamiEta F θ ^ 2) := by
  classical
  have _ : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have h2F : (2 : F) = 0 := CharTwo.two_eq_zero
  have hηp := isPrimitiveRoot_kasamiEta (by omega : 1 ≤ 2) hF hK hθ
  have h1η : 1 + kasamiEta F θ ≠ 0 := fun h0 ↦ hηp.ne_one (by omega) (char2_add_eq_zero.mp h0).symm
  have hr1 : m2Ratio' F θ ≠ 1 := fun h ↦ by
    have hm := congrArg (algebraMap F K) ((div_eq_one_iff_eq h1η).mp h)
    rw [algebraMap_norm_eq_pow_succ (by omega : 1 ≤ 2) hF hK, map_add, map_one,
      algebraMap_kasamiEta (by omega : 1 ≤ 2) hF hK, show 2 ^ 2 + 1 = 5 by rfl,
      show (1 + θ) ^ 5 = (1 + θ) ^ 4 * (1 + θ) by ring,
      show (1 + θ) ^ 4 = 1 + θ ^ 4 by simpa [one_pow] using add_pow_two_pow 2 1 θ] at hm
    have hd := hθ.dvd_of_pow_eq_one 3 (char2_add_eq_zero.mp ((mul_eq_zero.mp (by
      rw [show θ * (θ ^ 3 + 1) = (1 + θ ^ 4) * (1 + θ) - (1 + θ ^ 5) by ring, hm,
        sub_self])).resolve_left (hθ.ne_zero (kasamiLength_pos (by omega : 1 ≤ 2)).ne')))
    rw [kasamiLength_def] at hd; norm_num at hd
  have hr0 : m2Ratio' F θ ≠ 0 := div_ne_zero (Algebra.norm_eq_zero_iff.not.mpr fun h0 ↦
    hθ.ne_one (by rw [kasamiLength_def]; omega) (char2_add_eq_zero.mp h0).symm) h1η
  have hr3 : m2Ratio' F θ ^ 3 = 1 := card4_pow_three hF hr0
  have hη3 : kasamiEta F θ ^ 3 = 1 := by simpa [show 2 ^ 2 - 1 = 3 by norm_num] using hηp.pow_eq_one
  have hηq := char2_quad_factor h1η hη3
  have hrq := char2_quad_factor (fun h ↦ hr1 (char2_add_eq_zero.mp h).symm) hr3
  have hor : m2Ratio' F θ = kasamiEta F θ ∨ m2Ratio' F θ = kasamiEta F θ ^ 2 := by
    have hmul : (m2Ratio' F θ - kasamiEta F θ) * (m2Ratio' F θ - kasamiEta F θ ^ 2) = 0 := by
      calc (m2Ratio' F θ - kasamiEta F θ) * (m2Ratio' F θ - kasamiEta F θ ^ 2)
          = (1 + m2Ratio' F θ + m2Ratio' F θ ^ 2) -
              m2Ratio' F θ * (1 + kasamiEta F θ + kasamiEta F θ ^ 2) +
              (kasamiEta F θ ^ 3 - 1) := by ring
        _ = 0 := by rw [hrq, hηq, hη3]; ring
    rcases mul_eq_zero.mp hmul with h | h <;> [left; right] <;> exact sub_eq_zero.mp h
  refine ⟨h1η, hr0, hr1, hr3, hηq, kasamiEta_ne_zero (by omega) hF hK hθ,
    hηp.ne_one (by omega), hη3, hrq, hor⟩

private lemma m2_b3_b4_word_formula {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    [IsScalarTower (ZMod 2) F K] (hF : Fintype.card F = 2 ^ 2) (hK : Fintype.card K = 2 ^ (2 * 2))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2)) {α : K} (hα : α ≠ 0) {β : F} (hβ : β ≠ 0) :
    let c : F := Algebra.norm F α / β
    let r : F := m2Ratio' F θ
    bSymbolWeight 3 (kasamiWord 2 (F := F) θ (α, β)) =
      (if c = 1 then 14 else if c = r then 12 else 13) ∧
    bSymbolWeight 4 (kasamiWord 2 (F := F) θ (α, β)) =
      (if c = 1 then 15 else if c = r then 13 else 14) := by
  classical
  have _ : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have _ : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have h2F : (2 : F) = 0 := CharTwo.two_eq_zero; have h2K : (2 : K) = 0 := CharTwo.two_eq_zero
  obtain ⟨h1η, hr0, hr1, hr3, hηpoly, hη0, hη1, hη3, hrq, hrer⟩ := m2_ratio_props' hF hK hθ
  set r := m2Ratio' F θ; set c := Algebra.norm F α / β
  have hc0 : c ≠ 0 := div_ne_zero (Algebra.norm_eq_zero_iff.not.mpr hα) hβ
  have hc3 : c ^ 3 = 1 := card4_pow_three hF hc0
  have hcr : c = 1 ∨ c = r ∨ c = r ^ 2 := by
    have hmul : (c - 1) * (c - r) * (c - r ^ 2) = 0 := by
      calc (c - 1) * (c - r) * (c - r ^ 2)
          = (c ^ 3 - 1) + (1 - r ^ 3) + (r * c - c ^ 2) * (1 + r + r ^ 2) := by ring
        _ = 0 := by rw [hc3, hr3, hrq]; ring
    rcases mul_eq_zero.mp hmul with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
  have htr1 : Algebra.trace (ZMod 2) F (1 : F) = 0 :=
    (zmod2_cases _).resolve_right fun h ↦ ((trace_eq_one_card4 hF one_ne_zero).mp h) rfl
  have hS_val : (c = 1 → kasamiCharSum F K α β = -5) ∧
      (c ≠ 1 → kasamiCharSum F K α β = 3) := by
    rw [kasamiCharSum_eq F K (by omega : 1 ≤ 2) hF hK]
    simp only [hβ, ↓reduceIte]
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · have htr : Algebra.trace (ZMod 2) F (Algebra.norm F α / β) = 0 := by
        change Algebra.trace (ZMod 2) F c = 0; rw [h1, htr1]
      simp only [htr, ↓reduceIte]; norm_num
    · have htr : Algebra.trace (ZMod 2) F (Algebra.norm F α / β) ≠ 0 := by
        rw [show Algebra.norm F α / β = c from rfl, (trace_eq_one_card4 hF hc0).mpr h1]
        exact one_ne_zero
      simp only [htr, ↓reduceIte]; norm_num
  have hT1_val : (c * r = 1 → (kasamiT2 F θ 1 α β).card = 0) ∧
      (c * r ≠ 1 → (kasamiT2 F θ 1 α β).card = 1) := by
    have hdiff : Finset.univ \ kasamiGamma1 F θ 1 = {Fin.elim0} := by
      rw [kasamiGamma1_eq_empty_of_lt (by omega) hF hK hθ le_rfl (by omega), sdiff_empty]
      ext u; simp only [mem_univ, mem_singleton, true_iff]; funext i; exact Fin.elim0 i
    rw [kasamiT2_def, hdiff, filter_singleton, kasamiTheta_one, kasamiOmega_one]
    have hcr1 : c * r ≠ 0 := mul_ne_zero hc0 hr0
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have htr : Algebra.trace (ZMod 2) F (Algebra.norm F α / β *
          (Algebra.norm F (1 + θ) / (1 + kasamiEta F θ))) ≠ 1 := by
        change Algebra.trace (ZMod 2) F (c * r) ≠ 1; rw [h, htr1]; exact zero_ne_one
      simp only [htr, ↓reduceIte, card_empty]
    · have htr : Algebra.trace (ZMod 2) F (Algebra.norm F α / β *
          (Algebra.norm F (1 + θ) / (1 + kasamiEta F θ))) = 1 :=
        (trace_eq_one_card4 hF hcr1).mpr h
      simp only [htr, ↓reduceIte, card_singleton]
  have hT2_val : (c * r ^ 2 = 1 → (kasamiT2 F θ 2 α β).card = 0) ∧
      (c * r ^ 2 ≠ 1 → (kasamiT2 F θ 2 α β).card = 1) := by
    let u₀ : Fin (2 - 1) → ZMod 2 := fun _ ↦ 0
    have hΩ0 : kasamiOmega F θ 2 u₀ = (1 + kasamiEta F θ) ^ 2 := by
      rw [kasamiOmega_def, Fin.sum_univ_one]
      simpa [u₀, one_pow, pow_one] using (add_pow_two_pow 1 (1 : F) (kasamiEta F θ)).symm
    have hrat2 : Algebra.norm F (kasamiTheta θ 2 u₀) / kasamiOmega F θ 2 u₀ = r ^ 2 := by
      rw [hΩ0, show kasamiTheta θ 2 u₀ = (1 + θ) ^ 2 by
        rw [kasamiTheta_def, Fin.sum_univ_one]
        simpa [u₀, one_pow, pow_one] using (add_pow_two_pow 1 (1 : K) θ).symm,
        map_pow, ← div_pow]
      rfl
    have hdiff : Finset.univ \ kasamiGamma1 F θ 2 = {u₀} := by
      ext u; simp only [mem_sdiff, mem_univ, true_and, mem_kasamiGamma1_iff F, mem_singleton]
      rcases zmod2_cases (u 0) with hu0 | hu0
      · have hu : u = u₀ := funext fun i ↦ by fin_cases i; exact hu0
        subst hu; simp [hΩ0, h1η]
      · have hne : u ≠ u₀ := fun h ↦ one_ne_zero (hu0.symm.trans (congrFun h 0))
        have hOm : kasamiOmega F θ 2 u = 0 := by
          rw [kasamiOmega_def, Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one, hu0, map_one,
            one_mul]; exact hηpoly
        simp [hne, hOm]
    rw [kasamiT2_def, hdiff, filter_singleton, hrat2]
    have hcr2 : c * r ^ 2 ≠ 0 := mul_ne_zero hc0 (pow_ne_zero 2 hr0)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have htr : Algebra.trace (ZMod 2) F (Algebra.norm F α / β * r ^ 2) ≠ 1 := by
        change Algebra.trace (ZMod 2) F (c * r ^ 2) ≠ 1; rw [h, htr1]; exact zero_ne_one
      simp only [htr, ↓reduceIte, card_empty]
    · have htr : Algebra.trace (ZMod 2) F (Algebra.norm F α / β * r ^ 2) = 1 :=
        (trace_eq_one_card4 hF hcr2).mpr h
      simp only [htr, ↓reduceIte, card_singleton]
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
  have hN1θ : Algebra.norm F (1 + θ) = r * kasamiEta F θ ^ 2 := by
    rw [show r = Algebra.norm F (1 + θ) / (1 + kasamiEta F θ) from rfl,
      ← char2_add_eq_zero.mp hηpoly]
    exact (div_mul_cancel₀ _ h1η).symm
  have hN4 (x : K) : Algebra.norm F (x ^ 4) = Algebra.norm F x := by
    rw [map_pow]; simpa [hF] using FiniteField.pow_card (Algebra.norm F x)
  have h1θ4 : (1 + θ) ^ 4 = 1 + θ ^ 4 := by simpa [one_pow] using add_pow_two_pow 2 1 θ
  have hN1_01 : r * Algebra.norm F (kasamiTheta θ 3 ![0, 1]) = 1 := by
    have hN := congrArg (Algebra.norm F) (show (1 + θ) ^ 4 * θ * kasamiTheta θ 3 ![0, 1] = 1 by
      rw [show kasamiTheta θ 3 ![0, 1] = 1 + θ ^ 2 + θ ^ 3 by
        rw [kasamiTheta_def, Fin.sum_univ_two]; simp, h1θ4, show (1 + θ ^ 4) * θ *
        (1 + θ ^ 2 + θ ^ 3) = 1 + (1 + θ + θ ^ 3 + θ ^ 4 + θ ^ 5 + θ ^ 7 + θ ^ 8) - 2 * 1 by
        ring, hP, h2K]; ring)
    rw [map_mul, map_mul, hN4, hN1θ, map_one, ← kasamiEta_def F θ] at hN
    linear_combination hN - r * Algebra.norm F (kasamiTheta θ 3 ![0, 1]) * hη3
  have hN1_10 : r * Algebra.norm F (kasamiTheta θ 3 ![1, 0]) = 1 := by
    have hN := congrArg (Algebra.norm F) (show (1 + θ) ^ 4 * kasamiTheta θ 3 ![1, 0] = θ ^ 8 by
      rw [show kasamiTheta θ 3 ![1, 0] = 1 + θ + θ ^ 3 by
        rw [kasamiTheta_def, Fin.sum_univ_two]; simp, h1θ4, show (1 + θ ^ 4) *
        (1 + θ + θ ^ 3) = θ ^ 8 + (1 + θ + θ ^ 3 + θ ^ 4 + θ ^ 5 + θ ^ 7 + θ ^ 8) - 2 * θ ^ 8
        by ring, hP, h2K]; ring)
    rw [map_mul, hN4, hN1θ, map_pow, ← kasamiEta_def F θ, show kasamiEta F θ ^ 8 =
      kasamiEta F θ ^ 2 * (kasamiEta F θ ^ 3) ^ 2 by ring, hη3, one_pow, mul_one] at hN
    exact mul_right_cancel₀ (pow_ne_zero 2 hη0) (by linear_combination hN)
  have hrat_01 : (r = kasamiEta F θ →
      Algebra.norm F (kasamiTheta θ 3 ![0, 1]) / kasamiOmega F θ 3 ![0, 1] = 1) ∧
      (r = kasamiEta F θ ^ 2 →
      Algebra.norm F (kasamiTheta θ 3 ![0, 1]) / kasamiOmega F θ 3 ![0, 1] = r) := by
    have hΩ01 : kasamiOmega F θ 3 ![0, 1] = kasamiEta F θ ^ 2 := by rw [hΩ_val]; simp
    have hN01 : Algebra.norm F (kasamiTheta θ 3 ![0, 1]) = r ^ 2 :=
      mul_left_cancel₀ hr0 (by linear_combination hN1_01 - hr3)
    rw [hΩ01, hN01]
    refine ⟨fun h ↦ by rw [h, div_self (pow_ne_zero 2 hη0)], fun h ↦ ?_⟩
    rw [div_eq_iff (pow_ne_zero 2 hη0), h]; ring
  have hrat_10 : (r = kasamiEta F θ →
      Algebra.norm F (kasamiTheta θ 3 ![1, 0]) / kasamiOmega F θ 3 ![1, 0] = r) ∧
      (r = kasamiEta F θ ^ 2 →
      Algebra.norm F (kasamiTheta θ 3 ![1, 0]) / kasamiOmega F θ 3 ![1, 0] = 1) := by
    have hΩ10 : kasamiOmega F θ 3 ![1, 0] = kasamiEta F θ := by rw [hΩ_val]; simp
    have hN10 : Algebra.norm F (kasamiTheta θ 3 ![1, 0]) = r ^ 2 :=
      mul_left_cancel₀ hr0 (by linear_combination hN1_10 - hr3)
    rw [hΩ10, hN10]
    refine ⟨fun h ↦ by rw [h, sq, mul_div_cancel_right₀ _ hη0], fun h ↦ ?_⟩
    rw [div_eq_one_iff_eq hη0, h]
    calc (kasamiEta F θ ^ 2) ^ 2 = kasamiEta F θ ^ 3 * kasamiEta F θ := by ring
      _ = kasamiEta F θ := by rw [hη3, one_mul]
  have hΩ11_val : kasamiOmega F θ 3 ![1, 1] = 1 := by
    rw [hΩ_val]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul]
    exact (char2_add_eq_zero.mp (by linear_combination hηpoly)).symm
  have hrat_11 : Algebra.norm F (kasamiTheta θ 3 ![1, 1]) / kasamiOmega F θ 3 ![1, 1] = 1 := by
    have hΘ11 : kasamiTheta θ 3 ![1, 1] = (1 + θ) ^ 3 := by
      rw [kasamiTheta_def, Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd, map_one, one_mul, pow_one]
      linear_combination -(θ + θ ^ 2) * h2K
    rw [hΩ11_val, div_one, hΘ11, map_pow, hN1θ, mul_pow, hr3, one_mul,
      show (kasamiEta F θ ^ 2) ^ 3 = (kasamiEta F θ ^ 3) ^ 2 by ring, hη3, one_pow]
  have hmem (u : Fin (3 - 1) → ZMod 2) : u ∈ kasamiT2 F θ 3 α β ↔
      kasamiOmega F θ 3 u ≠ 0 ∧ c * (Algebra.norm F (kasamiTheta θ 3 u) /
        kasamiOmega F θ 3 u) ≠ 1 := by
    rw [mem_kasamiT2_iff F]; refine and_congr_right fun hΩ ↦ ?_
    have hθu : kasamiTheta θ 3 u ≠ 0 := kasamiTheta_ne_zero_of_lt_two_mul (m := 2) (by omega)
      hK hθ (by omega) (by omega) u
    exact trace_eq_one_card4 hF (mul_ne_zero hc0 (div_ne_zero
      (Algebra.norm_eq_zero_iff.not.mpr hθu) hΩ))
  have heq_set {S : Finset (Fin 2 → ZMod 2)}
      (h00 : (![0, 0] : Fin 2 → ZMod 2) ∉ S)
      (h01 : (![0, 1] : Fin 2 → ZMod 2) ∈ S ↔
        c * (Algebra.norm F (kasamiTheta θ 3 ![0, 1]) / kasamiOmega F θ 3 ![0, 1]) ≠ 1)
      (h10 : (![1, 0] : Fin 2 → ZMod 2) ∈ S ↔
        c * (Algebra.norm F (kasamiTheta θ 3 ![1, 0]) / kasamiOmega F θ 3 ![1, 0]) ≠ 1)
      (h11 : (![1, 1] : Fin 2 → ZMod 2) ∈ S ↔ c ≠ 1) : kasamiT2 F θ 3 α β = S := by
    ext u
    rcases zmod2_cases (u 0) with hu0 | hu0 <;> rcases zmod2_cases (u 1) with hu1 | hu1
    · have hu : u = (![0, 0] : Fin 2 → ZMod 2) :=
        funext fun i ↦ by fin_cases i <;> [exact hu0; exact hu1]
      subst hu
      rw [hmem, hΩ_val]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, zero_mul, add_zero, ne_eq,
        not_true_eq_false, false_and, false_iff]
      exact h00
    · have hu : u = (![0, 1] : Fin 2 → ZMod 2) :=
        funext fun i ↦ by fin_cases i <;> [exact hu0; exact hu1]
      subst hu
      have hΩ01 : kasamiOmega F θ 3 ![0, 1] ≠ 0 := by
        rw [hΩ_val]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, zero_mul, map_one,
          one_mul, zero_add]
        exact pow_ne_zero 2 hη0
      rw [hmem, h01]
      exact and_iff_right hΩ01
    · have hu : u = (![1, 0] : Fin 2 → ZMod 2) :=
        funext fun i ↦ by fin_cases i <;> [exact hu0; exact hu1]
      subst hu
      have hΩ10 : kasamiOmega F θ 3 ![1, 0] ≠ 0 := by
        rw [hΩ_val]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul, map_zero,
          zero_mul, add_zero]
        exact hη0
      rw [hmem, h10]
      exact and_iff_right hΩ10
    · have hu : u = (![1, 1] : Fin 2 → ZMod 2) :=
        funext fun i ↦ by fin_cases i <;> [exact hu0; exact hu1]
      subst hu
      have hΩ11 : kasamiOmega F θ 3 ![1, 1] ≠ 0 := hΩ11_val.symm ▸ one_ne_zero
      rw [hmem, hrat_11, mul_one, h11]
      exact and_iff_right hΩ11
  have h01_10 : (![0, 1] : Fin 2 → ZMod 2) ≠ ![1, 0] := by decide
  have h01_11 : (![0, 1] : Fin 2 → ZMod 2) ≠ ![1, 1] := by decide
  have h10_11 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![1, 1] := by decide
  have hr2_ne_1 : r ^ 2 ≠ 1 := fun h ↦ hr1 (by linear_combination -r * h + hr3)
  have hrr : r * r ≠ 1 := by simpa [sq] using hr2_ne_1
  have hr2r : r ^ 2 * r = 1 := by rw [← pow_succ, hr3]
  have hr_ne_r2 : r ≠ r ^ 2 := fun h ↦ hr1 (mul_left_cancel₀ hr0 (by simpa [sq] using h.symm))
  have hm3 := two_pow_mul_bSymbolNorm_kasamiWord_middle (m := 2) (b := 3) (by omega) hF hK hθ
    (by omega) (by omega) hα hβ
  have hm4 := two_pow_mul_bSymbolNorm_kasamiWord_middle (m := 2) (b := 4) (by omega) hF hK hθ
    (by omega) (by omega) hα hβ
  have hsum3 : ∑ j ∈ Icc 1 (3 - 1), (((3 : ℕ) : ℤ) - j) * (kasamiT2 F θ j α β).card =
      2 * (kasamiT2 F θ 1 α β).card + (kasamiT2 F θ 2 α β).card := by
    rw [show Icc 1 (3 - 1) = {1, 2} by decide, sum_pair (by decide)]; norm_num
  have hsum4 : ∑ j ∈ Icc 1 (4 - 1), (((4 : ℕ) : ℤ) - j) * (kasamiT2 F θ j α β).card =
      3 * (kasamiT2 F θ 1 α β).card + 2 * (kasamiT2 F θ 2 α β).card +
        (kasamiT2 F θ 3 α β).card := by
    rw [show Icc 1 (4 - 1) = insert 1 {2, 3} by decide, sum_insert (by decide),
      sum_pair (by decide)]; norm_num; ring
  change (2 : ℤ) ^ 3 * (bSymbolWeight 3 (kasamiWord 2 θ (α, β)) : ℤ) =
    (2 : ℤ) ^ 3 * (2 ^ (2 * 2) + 2 ^ 2 - 1 : ℤ) - 2 ^ (2 * 2) -
      ((3 : ℕ) : ℤ) * (kasamiCharSum F K α β + 2 ^ 2 + 1) -
      2 ^ (2 + 1) * ∑ j ∈ Icc 1 (3 - 1), (((3 : ℕ) : ℤ) - j) * (kasamiT2 F θ j α β).card
    at hm3
  change (2 : ℤ) ^ 4 * (bSymbolWeight 4 (kasamiWord 2 θ (α, β)) : ℤ) =
    (2 : ℤ) ^ 4 * (2 ^ (2 * 2) + 2 ^ 2 - 1 : ℤ) - 2 ^ (2 * 2) -
      ((4 : ℕ) : ℤ) * (kasamiCharSum F K α β + 2 ^ 2 + 1) -
      2 ^ (2 + 1) * ∑ j ∈ Icc 1 (4 - 1), (((4 : ℕ) : ℤ) - j) * (kasamiT2 F θ j α β).card
    at hm4
  rw [hsum3] at hm3; rw [hsum4] at hm4
  rcases hcr with h1 | h2 | h3
  · have hT3 : (kasamiT2 F θ 3 α β).card = 1 := by
      rcases hrer with hre | hre
      · rw [heq_set (S := {![1, 0]}) (by decide)
          (iff_of_false (by decide) (by rw [hrat_01.1 hre, h1, mul_one]; exact not_not.mpr rfl))
          (iff_of_true (by decide) (by rw [hrat_10.1 hre, h1, one_mul]; exact hr1))
          (iff_of_false (by decide) (by rw [h1]; exact not_not.mpr rfl)), card_singleton]
      · rw [heq_set (S := {![0, 1]}) (by decide)
          (iff_of_true (by decide) (by rw [hrat_01.2 hre, h1, one_mul]; exact hr1))
          (iff_of_false (by decide) (by rw [hrat_10.2 hre, h1, mul_one]; exact not_not.mpr rfl))
          (iff_of_false (by decide) (by rw [h1]; exact not_not.mpr rfl)), card_singleton]
    have hcr' : c * r ≠ 1 := by rwa [h1, one_mul]
    have hcr2' : c * r ^ 2 ≠ 1 := by rwa [h1, one_mul]
    rw [hS_val.1 h1, hT1_val.2 hcr', hT2_val.2 hcr2'] at hm3
    rw [hS_val.1 h1, hT1_val.2 hcr', hT2_val.2 hcr2', hT3] at hm4
    have hw3 : bSymbolWeight 3 (kasamiWord 2 (F := F) θ (α, β)) = 14 := by omega
    have hw4 : bSymbolWeight 4 (kasamiWord 2 (F := F) θ (α, β)) = 15 := by omega
    exact ⟨by simp [hw3, h1], by simp [hw4, h1]⟩
  · have hT3 : (kasamiT2 F θ 3 α β).card = 3 := by
      have hS3 : kasamiT2 F θ 3 α β = {![0, 1], ![1, 0], ![1, 1]} := by
        rcases hrer with hre | hre
        · exact heq_set (S := {![0, 1], ![1, 0], ![1, 1]}) (by decide)
            (iff_of_true (by decide) (by rw [hrat_01.1 hre, h2, mul_one]; exact hr1))
            (iff_of_true (by decide) (by rw [hrat_10.1 hre, h2]; exact hrr))
            (iff_of_true (by decide) (by rw [h2]; exact hr1))
        · exact heq_set (S := {![0, 1], ![1, 0], ![1, 1]}) (by decide)
            (iff_of_true (by decide) (by rw [hrat_01.2 hre, h2]; exact hrr))
            (iff_of_true (by decide) (by rw [hrat_10.2 hre, h2, mul_one]; exact hr1))
            (iff_of_true (by decide) (by rw [h2]; exact hr1))
      rw [hS3, card_insert_of_notMem (by simp [h01_10, h01_11]),
        card_insert_of_notMem (by simp [h10_11]), card_singleton]
    have hc1 : c ≠ 1 := h2 ▸ hr1
    have hcr1 : c * r ≠ 1 := by rwa [h2]
    have hcr2 : c * r ^ 2 = 1 := by rw [h2, ← pow_succ', hr3]
    rw [hS_val.2 hc1, hT1_val.2 hcr1, hT2_val.1 hcr2] at hm3
    rw [hS_val.2 hc1, hT1_val.2 hcr1, hT2_val.1 hcr2, hT3] at hm4
    have hw3 : bSymbolWeight 3 (kasamiWord 2 (F := F) θ (α, β)) = 12 := by omega
    have hw4 : bSymbolWeight 4 (kasamiWord 2 (F := F) θ (α, β)) = 13 := by omega
    exact ⟨by simp [hw3, h2, hr1], by simp [hw4, h2, hr1]⟩
  · have hT3 : (kasamiT2 F θ 3 α β).card = 2 := by
      rcases hrer with hre | hre
      · rw [heq_set (S := {![0, 1], ![1, 1]}) (by decide)
          (iff_of_true (by decide) (by rw [hrat_01.1 hre, h3, mul_one]; exact hr2_ne_1))
          (iff_of_false (by decide) (by rw [hrat_10.1 hre, h3, hr2r]; exact not_not.mpr rfl))
          (iff_of_true (by decide) (by rw [h3]; exact hr2_ne_1)), card_pair h01_11]
      · rw [heq_set (S := {![1, 0], ![1, 1]}) (by decide)
          (iff_of_false (by decide) (by rw [hrat_01.2 hre, h3, hr2r]; exact not_not.mpr rfl))
          (iff_of_true (by decide) (by rw [hrat_10.2 hre, h3, mul_one]; exact hr2_ne_1))
          (iff_of_true (by decide) (by rw [h3]; exact hr2_ne_1)), card_pair h10_11]
    have hc1 : c ≠ 1 := h3 ▸ hr2_ne_1
    have hcr_ne : c ≠ r := h3 ▸ hr_ne_r2.symm
    have hcr1 : c * r = 1 := by rw [h3, ← pow_succ, hr3]
    have hcr2 : c * r ^ 2 ≠ 1 := fun h ↦ hr1 (by
      have hm : c * r ^ 2 = r := by
        rw [h3, ← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_succ, hr3, one_mul]
      exact hm ▸ h)
    rw [hS_val.2 hc1, hT1_val.1 hcr1, hT2_val.2 hcr2] at hm3
    rw [hS_val.2 hc1, hT1_val.1 hcr1, hT2_val.2 hcr2, hT3] at hm4
    have hw3 : bSymbolWeight 3 (kasamiWord 2 (F := F) θ (α, β)) = 13 := by omega
    have hw4 : bSymbolWeight 4 (kasamiWord 2 (F := F) θ (α, β)) = 14 := by omega
    exact ⟨by simp [hw3, hc1, hcr_ne], by simp [hw4, hc1, hcr_ne]⟩

private lemma card_filter_kasami_norm_div_eq {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] [Algebra F K] (_hF : Fintype.card F = 2 ^ 2)
    (hK : Fintype.card K = 2 ^ (2 * 2)) (u : F) (hu : u ≠ 0) :
    (Finset.univ.filter fun p : K × F ↦ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ Algebra.norm F p.1 / p.2 = u).card =
      15 := by
  have hK_units : (Finset.univ : Finset Kˣ).card = 15 := by
    rw [card_univ, Fintype.card_units, hK]; norm_num
  rw [← hK_units]
  refine (card_bij (fun (a : Kˣ) _ ↦ (a.1, Algebra.norm F a.1 / u))
    (fun a _ ↦ mem_filter.mpr ⟨mem_univ _, a.ne_zero,
      div_ne_zero (Algebra.norm_eq_zero_iff.not.mpr a.ne_zero) hu,
      div_div_cancel₀ (Algebra.norm_eq_zero_iff.not.mpr a.ne_zero)⟩)
    (fun a₁ _ a₂ _ h ↦ Units.ext (congrArg Prod.fst h))
    fun p hp ↦ by
      rcases p with ⟨α, β⟩
      obtain ⟨hα, hβ, hab⟩ := (mem_filter.mp hp).2
      dsimp only at hα hβ hab
      refine ⟨Units.mk0 α hα, mem_univ _, Prod.ext rfl ?_⟩
      exact (div_eq_iff hu).mpr (((div_eq_iff hβ).mp hab).trans (mul_comm u β))).symm

private lemma m2_weightPoly_eval {F K : Type*} [Field F] [Fintype F]
    [Field K] [Fintype K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    [IsScalarTower (ZMod 2) F K] (hF : Fintype.card F = 2 ^ 2) (hK : Fintype.card K = 2 ^ (2 * 2))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2)) (b : ℕ) :
    bSymbolWeightPolynomial b (kasamiCode 2 (F := F) θ : Set (Fin (kasamiLength 2) → ZMod 2)) =
      ∑ p : K × F, X ^ bSymbolWeight b (kasamiWord 2 (F := F) θ p) := by
  have hfin := Set.toFinite (kasamiCode 2 (F := F) θ : Set (Fin (kasamiLength 2) → ZMod 2))
  rw [bSymbolWeightPolynomial_eq_sum_X_pow hfin]
  symm
  refine sum_bij (fun p _ ↦ kasamiWord 2 (F := F) θ p)
    (fun p _ ↦ hfin.mem_toFinset.mpr (kasamiWord_mem_kasamiCode 2 θ p.1 p.2))
    (fun p₁ _ p₂ _ h ↦ kasamiWord_injective (by omega) hF hK hθ h)
    (fun c hc ↦ by
      obtain ⟨α, β, rfl⟩ := mem_kasamiCode_iff.mp (hfin.mem_toFinset.mp hc)
      exact ⟨(α, β), mem_univ _, rfl⟩)
    fun _ _ ↦ rfl

private lemma sum_kasami_b3_b4_aux {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    (hF : Fintype.card F = 2 ^ 2) (hK : Fintype.card K = 2 ^ (2 * 2))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2)) (f : K × F → Polynomial ℤ) :
    ∑ p : K × F, f p = f (0, 0) +
      (∑ p ∈ Finset.univ.filter fun p : K × F ↦ p.1 = 0 ∧ p.2 ≠ 0, f p) +
      (∑ p ∈ Finset.univ.filter fun p : K × F ↦ p.1 ≠ 0 ∧ p.2 = 0, f p) +
      (∑ p ∈ Finset.univ.filter fun p : K × F ↦
        p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ Algebra.norm F p.1 / p.2 = 1, f p) +
      (∑ p ∈ Finset.univ.filter fun p : K × F ↦
        p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ Algebra.norm F p.1 / p.2 = m2Ratio' F θ, f p) +
      (∑ p ∈ Finset.univ.filter fun p : K × F ↦
        p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ Algebra.norm F p.1 / p.2 = m2Ratio' F θ ^ 2, f p) := by
  obtain ⟨-, hr0, hr1, hr3, -, -, -, -, hrq, -⟩ := m2_ratio_props' hF hK hθ
  have hr_ne_r2 : m2Ratio' F θ ≠ m2Ratio' F θ ^ 2 := fun h ↦
    hr1 (mul_left_cancel₀ hr0 (by simpa [sq] using h.symm))
  have hr2_ne_1 : m2Ratio' F θ ^ 2 ≠ 1 :=
    fun h ↦ hr1 (by linear_combination -m2Ratio' F θ * h + hr3)
  let S0 : Finset (K × F) := {(0, 0)}
  let S1 : Finset (K × F) := Finset.univ.filter fun p : K × F ↦ p.1 = 0 ∧ p.2 ≠ 0
  let S2 : Finset (K × F) := Finset.univ.filter fun p : K × F ↦ p.1 ≠ 0 ∧ p.2 = 0
  let S3 : Finset (K × F) := Finset.univ.filter fun p : K × F ↦
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ Algebra.norm F p.1 / p.2 = 1
  let S4 : Finset (K × F) := Finset.univ.filter fun p : K × F ↦
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ Algebra.norm F p.1 / p.2 = m2Ratio' F θ
  let S5 : Finset (K × F) := Finset.univ.filter fun p : K × F ↦
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ Algebra.norm F p.1 / p.2 = m2Ratio' F θ ^ 2
  have huniv : (Finset.univ : Finset (K × F)) = S0 ∪ (S1 ∪ (S2 ∪ (S3 ∪ (S4 ∪ S5)))) := by
    ext ⟨α, β⟩; simp only [S0, S1, S2, S3, S4, S5, mem_univ, mem_union, mem_singleton, mem_filter,
      true_and, true_iff]
    by_cases hα : α = 0 <;> by_cases hβ : β = 0
    · left; exact Prod.ext hα hβ
    · right; left; exact ⟨hα, hβ⟩
    · right; right; left; exact ⟨hα, hβ⟩
    · right; right; right
      set c := Algebra.norm F α / β
      have hc0 : c ≠ 0 := div_ne_zero (Algebra.norm_eq_zero_iff.not.mpr hα) hβ
      have hc3 := card4_pow_three hF hc0
      rcases mul_eq_zero.mp (show (c - 1) * (c - m2Ratio' F θ) * (c - m2Ratio' F θ ^ 2) = 0 by
        linear_combination hc3 + (c - 1) * hr3 + (c - c ^ 2) * hrq) with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · left; exact ⟨hα, hβ, sub_eq_zero.mp h1⟩
        · right; left; exact ⟨hα, hβ, sub_eq_zero.mp h2⟩
      · right; right; exact ⟨hα, hβ, sub_eq_zero.mp h3⟩
  have hd0 : Disjoint S0 (S1 ∪ (S2 ∪ (S3 ∪ (S4 ∪ S5)))) :=
    disjoint_left.mpr fun p h0 hrest ↦ by
      obtain rfl := mem_singleton.mp h0
      simp only [S1, S2, S3, S4, S5, mem_union, mem_filter, mem_univ, true_and] at hrest
      tauto
  have hd1 : Disjoint S1 (S2 ∪ (S3 ∪ (S4 ∪ S5))) :=
    disjoint_left.mpr fun p h1 hrest ↦ by
      obtain ⟨h11, _⟩ := (mem_filter.mp h1).2
      simp only [S2, S3, S4, S5, mem_union, mem_filter, mem_univ, true_and] at hrest
      tauto
  have hd2 : Disjoint S2 (S3 ∪ (S4 ∪ S5)) :=
    disjoint_left.mpr fun p h2 hrest ↦ by
      obtain ⟨_, h22⟩ := (mem_filter.mp h2).2
      simp only [S3, S4, S5, mem_union, mem_filter, mem_univ, true_and] at hrest
      tauto
  have hd3 : Disjoint S3 (S4 ∪ S5) :=
    disjoint_left.mpr fun p h3 h45 ↦ by
      simp only [S3, S4, S5, mem_union, mem_filter, mem_univ, true_and] at h3 h45
      rcases h45 with h4 | h5
      · exact hr1 (h4.2.2.symm.trans h3.2.2)
      · exact hr2_ne_1 (h5.2.2.symm.trans h3.2.2)
  have hd4 : Disjoint S4 S5 :=
    disjoint_left.mpr fun p h4 h5 ↦ by
      simp only [S4, S5, mem_filter, mem_univ, true_and] at h4 h5
      exact hr_ne_r2 (h4.2.2.symm.trans h5.2.2)
  calc ∑ p : K × F, f p
      = ∑ p ∈ S0 ∪ (S1 ∪ (S2 ∪ (S3 ∪ (S4 ∪ S5)))), f p := by rw [huniv]
    _ = f (0, 0) + ∑ x ∈ S1, f x + ∑ x ∈ S2, f x + ∑ x ∈ S3, f x + ∑ x ∈ S4, f x +
          ∑ x ∈ S5, f x := by
        rw [sum_union hd0, sum_union hd1, sum_union hd2, sum_union hd3, sum_union hd4,
          sum_singleton]
        ring

/-- **Example (`main.tex:1070`), `m = 2, b = 3`**: complete `3`-symbol weight enumerator
`1 + 15 X^12 + 15 X^13 + 30 X^14 + 3 X^15`. -/
theorem bSymbolWeightPolynomial_three_kasamiCode_m2 {F K : Type*} [Field F] [Fintype F]
    [Field K] [Fintype K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    [IsScalarTower (ZMod 2) F K] (hF : Fintype.card F = 2 ^ 2) (hK : Fintype.card K = 2 ^ (2 * 2))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2)) :
    bSymbolWeightPolynomial 3 (kasamiCode 2 (F := F) θ : Set (Fin (kasamiLength 2) → ZMod 2)) =
      1 + 15 * X ^ 12 + 15 * X ^ 13 + 30 * X ^ 14 + 3 * X ^ 15 := by
  classical
  obtain ⟨-, hr0, hr1, hr3, -, -, -, -, -, -⟩ := m2_ratio_props' hF hK hθ
  have hr2_0 : m2Ratio' F θ ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hr_ne_r2 : m2Ratio' F θ ≠ m2Ratio' F θ ^ 2 := fun h ↦
    hr1 (mul_left_cancel₀ hr0 (by simpa [sq] using h.symm))
  have hr2_ne_1 : m2Ratio' F θ ^ 2 ≠ 1 :=
    fun h ↦ hr1 (by linear_combination -m2Ratio' F θ * h + hr3)
  rw [m2_weightPoly_eval hF hK hθ 3, sum_kasami_b3_b4_aux hF hK hθ _]
  have h00 : (X : Polynomial ℤ) ^ bSymbolWeight 3 (kasamiWord 2 (F := F) θ (0, 0)) = 1 := by
    rw [show ((0 : K), (0 : F)) = 0 from rfl, map_zero, bSymbolWeight_zero, pow_zero]
  have hS1 : (Finset.univ.filter fun p : K × F ↦ p.1 = 0 ∧ p.2 ≠ 0).card = 3 := by
    rw [← show (Finset.univ : Finset Fˣ).card =
      3 by rw [card_univ, Fintype.card_units, hF]; norm_num]
    exact (card_bij (fun b _ ↦ (0, b.1)) (fun b _ ↦ mem_filter.mpr ⟨mem_univ _, rfl, b.ne_zero⟩)
      (fun _ _ _ _ h ↦ Units.ext (congrArg Prod.snd h))
      fun ⟨α, β⟩ hp ↦ let h' := (mem_filter.mp hp).2
        ⟨Units.mk0 β h'.2, mem_univ _, Prod.ext h'.1.symm rfl⟩).symm
  have hS2 : (Finset.univ.filter fun p : K × F ↦ p.1 ≠ 0 ∧ p.2 = 0).card = 15 := by
    rw [← show (Finset.univ : Finset Kˣ).card =
      15 by rw [card_univ, Fintype.card_units, hK]; norm_num]
    exact (card_bij (fun a _ ↦ (a.1, 0)) (fun a _ ↦ mem_filter.mpr ⟨mem_univ _, a.ne_zero, rfl⟩)
      (fun _ _ _ _ h ↦ Units.ext (congrArg Prod.fst h))
      fun ⟨α, β⟩ hp ↦ let h' := (mem_filter.mp hp).2
        ⟨Units.mk0 α h'.1, mem_univ _, Prod.ext rfl h'.2.symm⟩).symm
  have hSum1 : (∑ p ∈ Finset.univ.filter fun p : K × F ↦ p.1 = 0 ∧ p.2 ≠ 0,
      (X : Polynomial ℤ) ^ bSymbolWeight 3 (kasamiWord 2 (F := F) θ p)) = 3 * X ^ 15 := by
    rw [sum_congr rfl (g := fun _ ↦ (X : Polynomial ℤ) ^ 15) fun p hp ↦ by
      rcases p with ⟨α, β⟩
      obtain ⟨hp1, hp2⟩ := (mem_filter.mp hp).2; dsimp only at hp1 hp2; subst hp1
      have hb := bSymbolNorm_kasamiWord_middle_of_zero_or (m := 2) (b := 3) (by omega) hF hK hθ
        (by omega) (by omega) 0 β (Or.inl rfl)
      simp only [hp2, ↓reduceIte] at hb; norm_num at hb; rw [hb], sum_const, hS1]; norm_num
  have hSum2 : (∑ p ∈ Finset.univ.filter fun p : K × F ↦ p.1 ≠ 0 ∧ p.2 = 0,
      (X : Polynomial ℤ) ^ bSymbolWeight 3 (kasamiWord 2 (F := F) θ p)) = 15 * X ^ 14 := by
    rw [sum_congr rfl (g := fun _ ↦ (X : Polynomial ℤ) ^ 14) fun p hp ↦ by
      rcases p with ⟨α, β⟩
      obtain ⟨hp1, hp2⟩ := (mem_filter.mp hp).2; dsimp only at hp1 hp2; subst hp2
      have hb := bSymbolNorm_kasamiWord_middle_of_zero_or (m := 2) (b := 3) (by omega) hF hK hθ
        (by omega) (by omega) α 0 (Or.inr rfl)
      simp only [hp1, ↓reduceIte] at hb; norm_num at hb; rw [hb], sum_const, hS2]; norm_num
  have hSum3 : (∑ p ∈ Finset.univ.filter fun p : K × F ↦
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ Algebra.norm F p.1 / p.2 = 1,
      (X : Polynomial ℤ) ^ bSymbolWeight 3 (kasamiWord 2 (F := F) θ p)) = 15 * X ^ 14 := by
    rw [sum_congr rfl (g := fun _ ↦ (X : Polynomial ℤ) ^ 14) fun p hp ↦ by
      rcases p with ⟨α, β⟩
      obtain ⟨hp1, hp2, hrat⟩ := (mem_filter.mp hp).2; dsimp only at hp1 hp2 hrat
      have hw := (m2_b3_b4_word_formula hF hK hθ hp1 hp2).1
      simp only [hrat, ↓reduceIte] at hw; rw [hw],
      sum_const, card_filter_kasami_norm_div_eq hF hK 1 one_ne_zero]; norm_num
  have hSum4 : (∑ p ∈ Finset.univ.filter fun p : K × F ↦
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ Algebra.norm F p.1 / p.2 = m2Ratio' F θ,
      (X : Polynomial ℤ) ^ bSymbolWeight 3 (kasamiWord 2 (F := F) θ p)) = 15 * X ^ 12 := by
    rw [sum_congr rfl (g := fun _ ↦ (X : Polynomial ℤ) ^ 12) fun p hp ↦ by
      rcases p with ⟨α, β⟩
      obtain ⟨hp1, hp2, hrat⟩ := (mem_filter.mp hp).2; dsimp only at hp1 hp2 hrat
      have hw := (m2_b3_b4_word_formula hF hK hθ hp1 hp2).1
      simp only [hrat, hr1, ↓reduceIte] at hw; rw [hw],
      sum_const, card_filter_kasami_norm_div_eq hF hK (m2Ratio' F θ) hr0]; norm_num
  have hSum5 : (∑ p ∈ Finset.univ.filter fun p : K × F ↦
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ Algebra.norm F p.1 / p.2 = m2Ratio' F θ ^ 2,
      (X : Polynomial ℤ) ^ bSymbolWeight 3 (kasamiWord 2 (F := F) θ p)) = 15 * X ^ 13 := by
    rw [sum_congr rfl (g := fun _ ↦ (X : Polynomial ℤ) ^ 13) fun p hp ↦ by
      rcases p with ⟨α, β⟩
      obtain ⟨hp1, hp2, hrat⟩ := (mem_filter.mp hp).2; dsimp only at hp1 hp2 hrat
      have hw := (m2_b3_b4_word_formula hF hK hθ hp1 hp2).1
      simp only [hrat, hr2_ne_1, hr_ne_r2.symm, ↓reduceIte] at hw; rw [hw],
      sum_const, card_filter_kasami_norm_div_eq hF hK (m2Ratio' F θ ^ 2) hr2_0]; norm_num
  rw [h00, hSum1, hSum2, hSum3, hSum4, hSum5]; ring

/-- **Example (`main.tex:1073`), `m = 2, b = 4`**: complete `4`-symbol weight enumerator
`1 + 15 X^13 + 15 X^14 + 33 X^15`. -/
theorem bSymbolWeightPolynomial_four_kasamiCode_m2 {F K : Type*} [Field F] [Fintype F]
    [Field K] [Fintype K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    [IsScalarTower (ZMod 2) F K] (hF : Fintype.card F = 2 ^ 2) (hK : Fintype.card K = 2 ^ (2 * 2))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength 2)) :
    bSymbolWeightPolynomial 4 (kasamiCode 2 (F := F) θ : Set (Fin (kasamiLength 2) → ZMod 2)) =
      1 + 15 * X ^ 13 + 15 * X ^ 14 + 33 * X ^ 15 := by
  classical
  obtain ⟨-, hr0, hr1, hr3, -, -, -, -, -, -⟩ := m2_ratio_props' hF hK hθ
  have hr2_0 : m2Ratio' F θ ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hr_ne_r2 : m2Ratio' F θ ≠ m2Ratio' F θ ^ 2 := fun h ↦
    hr1 (mul_left_cancel₀ hr0 (by simpa [sq] using h.symm))
  have hr2_ne_1 : m2Ratio' F θ ^ 2 ≠ 1 :=
    fun h ↦ hr1 (by linear_combination -m2Ratio' F θ * h + hr3)
  rw [m2_weightPoly_eval hF hK hθ 4, sum_kasami_b3_b4_aux hF hK hθ _]
  have h00 : (X : Polynomial ℤ) ^ bSymbolWeight 4 (kasamiWord 2 (F := F) θ (0, 0)) = 1 := by
    rw [show ((0 : K), (0 : F)) = 0 from rfl, map_zero, bSymbolWeight_zero, pow_zero]
  have hS1 : (Finset.univ.filter fun p : K × F ↦ p.1 = 0 ∧ p.2 ≠ 0).card = 3 := by
    rw [← show (Finset.univ : Finset Fˣ).card =
      3 by rw [card_univ, Fintype.card_units, hF]; norm_num]
    exact (card_bij (fun b _ ↦ (0, b.1)) (fun b _ ↦ mem_filter.mpr ⟨mem_univ _, rfl, b.ne_zero⟩)
      (fun _ _ _ _ h ↦ Units.ext (congrArg Prod.snd h))
      fun ⟨α, β⟩ hp ↦ let h' := (mem_filter.mp hp).2
        ⟨Units.mk0 β h'.2, mem_univ _, Prod.ext h'.1.symm rfl⟩).symm
  have hS2 : (Finset.univ.filter fun p : K × F ↦ p.1 ≠ 0 ∧ p.2 = 0).card = 15 := by
    rw [← show (Finset.univ : Finset Kˣ).card =
      15 by rw [card_univ, Fintype.card_units, hK]; norm_num]
    exact (card_bij (fun a _ ↦ (a.1, 0)) (fun a _ ↦ mem_filter.mpr ⟨mem_univ _, a.ne_zero, rfl⟩)
      (fun _ _ _ _ h ↦ Units.ext (congrArg Prod.fst h))
      fun ⟨α, β⟩ hp ↦ let h' := (mem_filter.mp hp).2
        ⟨Units.mk0 α h'.1, mem_univ _, Prod.ext rfl h'.2.symm⟩).symm
  have hSum1 : (∑ p ∈ Finset.univ.filter fun p : K × F ↦ p.1 = 0 ∧ p.2 ≠ 0,
      (X : Polynomial ℤ) ^ bSymbolWeight 4 (kasamiWord 2 (F := F) θ p)) = 3 * X ^ 15 := by
    rw [sum_congr rfl (g := fun _ ↦ (X : Polynomial ℤ) ^ 15) fun p hp ↦ by
      rcases p with ⟨α, β⟩
      obtain ⟨hp1, hp2⟩ := (mem_filter.mp hp).2; dsimp only at hp1 hp2; subst hp1
      have hb := bSymbolNorm_kasamiWord_middle_of_zero_or (m := 2) (b := 4) (by omega) hF hK hθ
        (by omega) (by omega) 0 β (Or.inl rfl)
      simp only [hp2, ↓reduceIte] at hb; norm_num at hb; rw [hb], sum_const, hS1]; norm_num
  have hSum2 : (∑ p ∈ Finset.univ.filter fun p : K × F ↦ p.1 ≠ 0 ∧ p.2 = 0,
      (X : Polynomial ℤ) ^ bSymbolWeight 4 (kasamiWord 2 (F := F) θ p)) = 15 * X ^ 15 := by
    rw [sum_congr rfl (g := fun _ ↦ (X : Polynomial ℤ) ^ 15) fun p hp ↦ by
      rcases p with ⟨α, β⟩
      obtain ⟨hp1, hp2⟩ := (mem_filter.mp hp).2; dsimp only at hp1 hp2; subst hp2
      have hb := bSymbolNorm_kasamiWord_middle_of_zero_or (m := 2) (b := 4) (by omega) hF hK hθ
        (by omega) (by omega) α 0 (Or.inr rfl)
      simp only [hp1, ↓reduceIte] at hb; norm_num at hb; rw [hb], sum_const, hS2]; norm_num
  have hSum3 : (∑ p ∈ Finset.univ.filter fun p : K × F ↦
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ Algebra.norm F p.1 / p.2 = 1,
      (X : Polynomial ℤ) ^ bSymbolWeight 4 (kasamiWord 2 (F := F) θ p)) = 15 * X ^ 15 := by
    rw [sum_congr rfl (g := fun _ ↦ (X : Polynomial ℤ) ^ 15) fun p hp ↦ by
      rcases p with ⟨α, β⟩
      obtain ⟨hp1, hp2, hrat⟩ := (mem_filter.mp hp).2; dsimp only at hp1 hp2 hrat
      have hw := (m2_b3_b4_word_formula hF hK hθ hp1 hp2).2
      simp only [hrat, ↓reduceIte] at hw; rw [hw],
      sum_const, card_filter_kasami_norm_div_eq hF hK 1 one_ne_zero]; norm_num
  have hSum4 : (∑ p ∈ Finset.univ.filter fun p : K × F ↦
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ Algebra.norm F p.1 / p.2 = m2Ratio' F θ,
      (X : Polynomial ℤ) ^ bSymbolWeight 4 (kasamiWord 2 (F := F) θ p)) = 15 * X ^ 13 := by
    rw [sum_congr rfl (g := fun _ ↦ (X : Polynomial ℤ) ^ 13) fun p hp ↦ by
      rcases p with ⟨α, β⟩
      obtain ⟨hp1, hp2, hrat⟩ := (mem_filter.mp hp).2; dsimp only at hp1 hp2 hrat
      have hw := (m2_b3_b4_word_formula hF hK hθ hp1 hp2).2
      simp only [hrat, hr1, ↓reduceIte] at hw; rw [hw],
      sum_const, card_filter_kasami_norm_div_eq hF hK (m2Ratio' F θ) hr0]; norm_num
  have hSum5 : (∑ p ∈ Finset.univ.filter fun p : K × F ↦
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ Algebra.norm F p.1 / p.2 = m2Ratio' F θ ^ 2,
      (X : Polynomial ℤ) ^ bSymbolWeight 4 (kasamiWord 2 (F := F) θ p)) = 15 * X ^ 14 := by
    rw [sum_congr rfl (g := fun _ ↦ (X : Polynomial ℤ) ^ 14) fun p hp ↦ by
      rcases p with ⟨α, β⟩
      obtain ⟨hp1, hp2, hrat⟩ := (mem_filter.mp hp).2; dsimp only at hp1 hp2 hrat
      have hw := (m2_b3_b4_word_formula hF hK hθ hp1 hp2).2
      simp only [hrat, hr2_ne_1, hr_ne_r2.symm, ↓reduceIte] at hw; rw [hw],
      sum_const, card_filter_kasami_norm_div_eq hF hK (m2Ratio' F θ ^ 2) hr2_0]; norm_num
  rw [h00, hSum1, hSum2, hSum3, hSum4, hSum5]; ring

end ExampleM2Enumerators

end Papers.arxiv_2112_04019
