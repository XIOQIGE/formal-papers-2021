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

public import PaperLib.Combinatorics.Additive.LowEnergyThreshold
public import Papers.arxiv_2103_13066.PrimeProductConstruction
public import Papers.arxiv_2103_13066.ProbabilisticSidonBounds

import PaperLib.Combinatorics.Additive.LowEnergyPillar
import PaperLib.Combinatorics.Additive.SidonDensityPillar

/-!
# Low-Energy Subset Lower Bounds and Collapse at Threshold `K = 2`

Formalizes Section 3.2 through the Shakan refinement of Oliver Roche-Newton and Audie Warren,
*"Additive and multiplicative Sidon sets"* (`arXiv:2103.13066v1`, lines 435–524): sumset/prodset
Sidon and Cauchy–Schwarz bounds, `\eqref{basic}` via Komlós–Sulyok–Szemerédi (and `K = 3`
under standard Lean axioms), Theorem 3.4, counterexample `{1, 2, 3}`,
structural `K = 2` collapse to Sidon sets (`primeProductSet` energy + `(#A)^{2/3}` upper bound
at `K = 2` vs trivial full cardinality at `K > 4`), repaired Theorem 3.5
(`max (t_{+, K}, t_{*, K}) ≫ |A|^{5/8}` for every `K > 2` and `K = 3`, generalized to
`2 < β < 3`), and Shakan's `|A|^{33/52 - ε}` refinement.

## Main declarations

* `Papers.arxiv_2103_13066.maxAddSidonCard_sq_le_two_mul_card_add_self`,
  `Papers.arxiv_2103_13066.maxMulSidonCard_sq_le_two_mul_card_mul_self`,
  `Papers.arxiv_2103_13066.card_pow_four_div_card_add_self_le_addEnergy`,
  `Papers.arxiv_2103_13066.card_pow_four_div_card_mul_self_le_mulEnergy`,
  `Papers.arxiv_2103_13066.sum_product_bound_of_klurmanPohoataSidonConjecture`: Sidon and
  Cauchy–Schwarz sumset/prodset bounds and sum-product reduction.
* `exists_const_rpow_half_le_maxLowAddEnergyCard`,
  `exists_const_rpow_half_le_max_lowEnergyCard`,
  `exists_const_rpow_half_le_max_lowEnergyCardWith`,
  `rpow_half_le_two_five_zero_zero_zero_mul_maxLowAddEnergyCardWith_three`,
  `exists_const_rpow_half_le_maxLowAddEnergyCardWith_three`,
  `exists_const_rpow_half_le_maxLowAddEnergyCardWith_of_two_lt`: square-root
  low-energy lower bounds `\eqref{basic}` at `K = 2`, `K = 3`, and general `K > 2`.
* `card_nonTrivialAddQuadruples_one_two_three`,
  `not_forall_nonTrivialAddQuadruples_lt_sq_imp_addEnergy_lt`,
  `three_fourths_maxLowAddEnergyCard_le_maxAddSidonCard`,
  `half_maxLowMulEnergyCard_le_maxMulSidonCard`,
  `exists_const_rpow_le_max_lowEnergyCard_iff_sidon`,
  `mulEnergy_primeProductSet_le`,
  `maxLowMulEnergyCardWith_primeProductSet_eq_card`: `{1, 2, 3}`
  counterexample, Footnote 2 refutation, `K = 2` Sidon collapse, and `primeProductSet` energy
  analysis.
* `rudnev_shkredov_stevens_low_energy_subset`,
  `lowEnergySubsetBound_eleven_fourths`,
  `exists_const_rpow_two_sub_half_le_maxLowAddEnergyCardWith`,
  `exists_const_rpow_two_sub_half_le_maxLowMulEnergyCardWith`,
  `exists_const_rpow_five_eighths_le_maxLowAddEnergyCardWith_of_addEnergy`,
  `exists_const_rpow_five_eighths_le_maxLowMulEnergyCardWith_of_mulEnergy`,
  `exists_const_rpow_two_sub_half_le_max_lowEnergyCardWith_of_lowEnergySubsetBound`,
  `exists_const_rpow_five_eighths_le_max_lowEnergyCardWith`,
  `exists_const_rpow_five_eighths_le_max_lowEnergyCardWith_three`,
  `exists_pos_forall_finset_rpow_le_max_lowEnergyCardWith`,
  `exists_const_rpow_thirty_three_fifty_seconds_sub_le_max_lowEnergyCardWith`:
  Theorem 3.4, standalone additive/multiplicative and combined `5/8`
  low-energy subset theorems, literal constant-1 Question 3.3 witness for `K > 2`, and
  Shakan `33/52 - ε` refinement.

## Source correspondence

* Section 3.2, sumset/prodset motivation (lines 438–447):
  `maxAddSidonCard_sq_le_two_mul_card_add_self`, `maxMulSidonCard_sq_le_two_mul_card_mul_self`,
  `sum_product_bound_of_klurmanPohoataSidonConjecture`,
  `card_pow_four_div_card_add_self_le_addEnergy`,
  `card_pow_four_div_card_mul_self_le_mulEnergy`.
* Section 3.2, Question 3.3 (`\label{question}`, lines 454–459):
  `exists_pos_forall_finset_rpow_le_max_lowEnergyCardWith`.
* Section 3.2, `\eqref{basic}` (lines 460–464): `exists_const_rpow_half_le_max_lowEnergyCard`,
  `exists_const_rpow_half_le_max_lowEnergyCardWith`,
  `exists_const_rpow_half_le_maxLowAddEnergyCardWith_three`,
  `exists_const_rpow_half_le_maxLowAddEnergyCardWith_of_two_lt`.
* Section 3.2, Theorem 3.4 (`\label{thm:BW}`, lines 466–471):
  `rudnev_shkredov_stevens_low_energy_subset`, `lowEnergySubsetBound_eleven_fourths`.
* Section 3.2, Footnote 2 and Theorem 3.5 (`|A|^{5/8}` bound, lines 448–515):
  `card_nonTrivialAddQuadruples_one_two_three`,
  `exists_finset_card_nonTrivialAddQuadruples_lt_sq_and_two_mul_sq_le_addEnergy`,
  `not_forall_nonTrivialAddQuadruples_lt_sq_imp_addEnergy_lt`,
  `three_fourths_maxLowAddEnergyCard_le_maxAddSidonCard`,
  `half_maxLowMulEnergyCard_le_maxMulSidonCard`,
  `exists_const_rpow_le_max_lowEnergyCard_iff_sidon`,
  `exists_const_rpow_two_sub_half_le_maxLowAddEnergyCardWith`,
  `exists_const_rpow_two_sub_half_le_maxLowMulEnergyCardWith`,
  `exists_const_rpow_five_eighths_le_maxLowAddEnergyCardWith_of_addEnergy`,
  `exists_const_rpow_five_eighths_le_maxLowMulEnergyCardWith_of_mulEnergy`,
  `exists_const_rpow_two_sub_half_le_max_lowEnergyCardWith_of_lowEnergySubsetBound`,
  `exists_const_rpow_five_eighths_le_max_lowEnergyCardWith`,
  `exists_const_rpow_five_eighths_le_max_lowEnergyCardWith_three`.
* Section 3.2, Shakan `33/52 - o(1)` remark and `primeProductSet` remark (lines 517–524):
  `exists_const_rpow_thirty_three_fifty_seconds_sub_le_max_lowEnergyCardWith`,
  `mulEnergy_primeProductSet_le`, `maxLowMulEnergyCardWith_primeProductSet_eq_card`,
  `exists_finset_mulEnergy_le_four_mul_sq_and_max_lowEnergyCard_le`.

## Formalization Notes

Because `E_+(B) = 2 |B|^2 - |B| + E_+^0(B)` has `2 |B|^2 - |B|` trivial ordered solutions rather
than `|B|^2`, `E_+^0(B) < |B|^2` does not imply `E_+(B) < 2 |B|^2` (failing on `B = {1, 2, 3}`),
and at literal `K = 2` one has `(3/4) t_+(A) ≤ s_+(A)` and `(1/2) t_*(A) ≤ s_*(A)`; all claimed
bounds hold for every threshold `K > 2` (in particular `K = 3`). See
`README.md#formalization-notes` (Item 2).
-/

public section

namespace Papers.arxiv_2103_13066

open Finset
open scoped Pointwise Combinatorics.Additive

/-! ### 1. Sumset/Prodset Sidon Inequalities and Cauchy–Schwarz Energy Bounds -/

private lemma sq_le_two_mul_of_choose_two_le {s m : ℕ} (h : (s + 1).choose 2 ≤ m) :
    s ^ 2 ≤ 2 * m := by
  rcases Nat.even_mul_succ_self s with ⟨k, hk⟩
  have := Nat.choose_two_right (s + 1)
  rw [Nat.add_sub_cancel, Nat.mul_comm (s + 1) s, hk] at this
  nlinarith [show s * (s + 1) = 2 * (s + 1).choose 2 by omega]

/-- Additive Sidon subset cardinality squared bound: `s_+(A)^2 ≤ 2 * #(A + A)`. -/
theorem maxAddSidonCard_sq_le_two_mul_card_add_self (A : Finset ℝ) :
    (A.maxAddSidonCard : ℝ) ^ 2 ≤ 2 * (#(A + A) : ℝ) := by
  exact_mod_cast sq_le_two_mul_of_choose_two_le (Finset.choose_maxAddSidonCard_le_card_add_self A)

/-- Multiplicative Sidon subset cardinality squared bound: `s_*(A)^2 ≤ 2 * #(A * A)`. -/
theorem maxMulSidonCard_sq_le_two_mul_card_mul_self (A : Finset ℝ) :
    (A.maxMulSidonCard : ℝ) ^ 2 ≤ 2 * (#(A * A) : ℝ) := by
  exact_mod_cast sq_le_two_mul_of_choose_two_le (Finset.choose_maxMulSidonCard_le_card_mul_self A)

/-- Cauchy–Schwarz additive energy bound in product form: `(#A)^4 ≤ E[A] * #(A + A)`. -/
theorem card_pow_four_le_addEnergy_mul_card_add_self (A : Finset ℝ) :
    (#A : ℝ) ^ 4 ≤ (E[A] : ℝ) * (#(A + A) : ℝ) := by
  exact_mod_cast (mul_comm #(A + A) E[A]) ▸
    (show #A ^ 4 = #A ^ 2 * #A ^ 2 by ring) ▸ Finset.le_card_add_mul_addEnergy A A

/-- Cauchy–Schwarz multiplicative energy bound in product form: `(#A)^4 ≤ Eₘ[A] * #(A * A)`. -/
theorem card_pow_four_le_mulEnergy_mul_card_mul_self (A : Finset ℝ) :
    (#A : ℝ) ^ 4 ≤ (Eₘ[A] : ℝ) * (#(A * A) : ℝ) := by
  exact_mod_cast (mul_comm #(A * A) Eₘ[A]) ▸
    (show #A ^ 4 = #A ^ 2 * #A ^ 2 by ring) ▸ Finset.le_card_mul_mul_mulEnergy A A

/-- Cauchy–Schwarz additive energy lower bound for nonempty `A`: `(#A)^4 / #(A + A) ≤ E[A]`. -/
theorem card_pow_four_div_card_add_self_le_addEnergy {A : Finset ℝ} (hA : A.Nonempty) :
    (#A : ℝ) ^ 4 / (#(A + A) : ℝ) ≤ (E[A] : ℝ) :=
  (div_le_iff₀ (by exact_mod_cast (hA.add hA).card_pos)).mpr
    (card_pow_four_le_addEnergy_mul_card_add_self A)

/-- Cauchy–Schwarz multiplicative energy lower bound for nonempty `A`:
`(#A)^4 / #(A * A) ≤ Eₘ[A]`. -/
theorem card_pow_four_div_card_mul_self_le_mulEnergy {A : Finset ℝ} (hA : A.Nonempty) :
    (#A : ℝ) ^ 4 / (#(A * A) : ℝ) ≤ (Eₘ[A] : ℝ) :=
  (div_le_iff₀ (by exact_mod_cast (hA.mul hA).card_pos)).mpr
    (card_pow_four_le_mulEnergy_mul_card_mul_self A)

/-- `Real.KlurmanPohoataSidonConjecture` implies `C' * (#A)^(1 + 2c) ≤ max #(A + A) #(A * A)`. -/
theorem sum_product_bound_of_klurmanPohoataSidonConjecture
    (h : Real.KlurmanPohoataSidonConjecture) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ C' : ℝ, 0 < C' ∧ ∀ A : Finset ℝ,
      C' * (#A : ℝ) ^ (1 + c') ≤ max (#(A + A) : ℝ) (#(A * A) : ℝ) := by
  rw [Real.klurmanPohoataSidonConjecture_iff] at h; obtain ⟨c, hc_pos, C, hC_pos, hkp⟩ := h
  refine ⟨2 * c, by linarith, C ^ 2 / 2, by positivity, fun A ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [Real.zero_rpow (by linarith : 1 + 2 * c ≠ 0)]
  · have hpow_sq : ((#A : ℝ) ^ ((1 : ℝ) / 2 + c)) ^ 2 = (#A : ℝ) ^ (1 + 2 * c) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; push_cast; ring
    have hsq := pow_le_pow_left₀ (by positivity) (hkp A) 2; rw [mul_pow, hpow_sq] at hsq
    rcases le_total (A.maxAddSidonCard : ℝ) (A.maxMulSidonCard : ℝ) with hle | hle
    · rw [max_eq_right hle] at hsq
      linarith [maxMulSidonCard_sq_le_two_mul_card_mul_self A,
        le_max_right (#(A + A) : ℝ) (#(A * A) : ℝ)]
    · rw [max_eq_left hle] at hsq
      linarith [maxAddSidonCard_sq_le_two_mul_card_add_self A,
        le_max_left (#(A + A) : ℝ) (#(A * A) : ℝ)]

/-! ### 2. Square-Root Lower Bound `\eqref{basic}` and Probabilistic Markov–Chebyshev Engine -/

/-- Square-root additive low-energy lower bound at `K = 2` via Komlós–Sulyok–Szemerédi. -/
theorem exists_const_rpow_half_le_maxLowAddEnergyCard :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
      c * (#A : ℝ) ^ ((1 : ℝ) / 2) ≤ (A.maxLowAddEnergyCard : ℝ) := by
  obtain ⟨c, hc_pos, hKSS⟩ := Real.komlos_sulyok_szemeredi_addSidon
  exact ⟨c, hc_pos, fun A ↦ (hKSS A).trans (by
    exact_mod_cast Finset.maxAddSidonCard_le_maxLowAddEnergyCard A)⟩

/-- Square-root maximum low-energy lower bound `max (t_+(A), t_*(A)) ≫ |A|^{1/2}` via
Komlós–Sulyok–Szemerédi. -/
theorem exists_const_rpow_half_le_max_lowEnergyCard :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
      c * (#A : ℝ) ^ ((1 : ℝ) / 2) ≤
        max (A.maxLowAddEnergyCard : ℝ) (A.maxLowMulEnergyCard : ℝ) := by
  obtain ⟨c, hc_pos, hbound⟩ := exists_const_rpow_half_le_maxLowAddEnergyCard
  exact ⟨c, hc_pos, fun A ↦ (hbound A).trans (le_max_left _ _)⟩

private lemma exists_subset_card_ge_and_lt_of_bernoulli
    (S : Finset ℝ) (f : Finset ℝ → ℝ) (p m_lb e_ub θ₁ θ₂ : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hm : m_lb < p * (#S : ℝ)) (he : 0 < e_ub)
    (hf_nn : ∀ B ∈ S.powerset, 0 ≤ f B)
    (hmarkov : ∑ B ∈ S.powerset, f B * bernoulliWeight S B p ≤ θ₁ * e_ub)
    (hcheb : p * (1 - p) * (#S : ℝ) ≤ θ₂ * (p * (#S : ℝ) - m_lb) ^ 2) (hθ : θ₁ + θ₂ < 1) :
    ∃ B ⊆ S, m_lb ≤ (#B : ℝ) ∧ f B < e_ub := by
  classical
  let E₁ := S.powerset.filter fun B ↦ e_ub ≤ f B
  let E₂ := S.powerset.filter fun B ↦ (#B : ℝ) < m_lb
  have hw_nn : ∀ B, 0 ≤ bernoulliWeight S B p := fun _ ↦ bernoulliWeight_nonneg hp₀ hp₁
  have hE₁_sum : ∑ B ∈ E₁, bernoulliWeight S B p ≤ θ₁ := by
    have h1 := (mul_sum E₁ (fun B ↦ bernoulliWeight S B p) e_ub).trans_le
      (sum_le_sum fun B hB ↦ mul_le_mul_of_nonneg_right (mem_filter.mp hB).2 (hw_nn B))
    have h2 := sum_le_sum_of_subset_of_nonneg (filter_subset (fun B ↦ e_ub ≤ f B) S.powerset)
      fun B hB _ ↦ mul_nonneg (hf_nn B hB) (hw_nn B)
    exact le_of_mul_le_mul_left (h1.trans (h2.trans (hmarkov.trans_eq (mul_comm _ _)))) he
  have hdiff_pos : 0 < p * (#S : ℝ) - m_lb := sub_pos.mpr hm
  have hE₂_sum : ∑ B ∈ E₂, bernoulliWeight S B p ≤ θ₂ := by
    have h1 : (p * (#S : ℝ) - m_lb) ^ 2 * ∑ B ∈ E₂, bernoulliWeight S B p ≤
        ∑ B ∈ E₂, ((#B : ℝ) - p * (#S : ℝ)) ^ 2 * bernoulliWeight S B p := by
      rw [mul_sum]; refine sum_le_sum fun B hB ↦ mul_le_mul_of_nonneg_right ?_ (hw_nn B)
      rw [show ((#B : ℝ) - p * (#S : ℝ)) ^ 2 = (p * (#S : ℝ) - (#B : ℝ)) ^ 2 by ring]
      exact pow_le_pow_left₀ hdiff_pos.le (by linarith [(mem_filter.mp hB).2]) 2
    have h2 := (sum_le_sum_of_subset_of_nonneg (filter_subset (fun B ↦ (#B : ℝ) < m_lb)
      S.powerset) fun B _ _ ↦ mul_nonneg (sq_nonneg _) (hw_nn B)).trans_eq
      (sum_powerset_sq_sub_mean_mul_bernoulliWeight S p)
    exact le_of_mul_le_mul_left (h1.trans (h2.trans (hcheb.trans_eq (mul_comm _ _))))
      (sq_pos_of_pos hdiff_pos)
  have hgood : (S.powerset \ (E₁ ∪ E₂)).Nonempty := by
    have hui := sum_union_inter (s₁ := E₁) (s₂ := E₂) (f := fun B ↦ bernoulliWeight S B p)
    have hnn : 0 ≤ ∑ B ∈ E₁ ∩ E₂, bernoulliWeight S B p := sum_nonneg fun B _ ↦ hw_nn B
    by_contra hEmpty; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hEmpty
    have htot := sum_le_sum_of_subset_of_nonneg hEmpty fun B _ _ ↦ hw_nn B
    rw [sum_powerset_bernoulliWeight] at htot; linarith
  obtain ⟨B, hB⟩ := hgood; rw [Finset.mem_sdiff, mem_powerset, mem_union, not_or] at hB
  exact ⟨B, hB.1, not_lt.mp fun h ↦ hB.2.2 (mem_filter.mpr ⟨mem_powerset.mpr hB.1, h⟩),
    not_le.mp fun h ↦ hB.2.1 (mem_filter.mpr ⟨mem_powerset.mpr hB.1, h⟩)⟩

private lemma exists_subset_third_bernoulli {A S : Finset ℝ} (f : Finset ℝ → ℝ)
    {p δ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hSA : S ⊆ A) (hS : (#A : ℝ) / 3 ≤ (#S : ℝ))
    (hpn : 250 ≤ p * (#A : ℝ)) (hδ : 0 < δ) (hf_nn : ∀ B ∈ S.powerset, 0 ≤ f B)
    (hmarkov : ∑ B ∈ S.powerset, f B * bernoulliWeight S B p ≤
      (1 / 10 : ℝ) * (δ * ((1 / 10 : ℝ) * p * (#A : ℝ)) ^ 2)) :
    ∃ B ⊆ S, 1 ≤ #B ∧ (1 / 10 : ℝ) * p * (#A : ℝ) ≤ (#B : ℝ) ∧ f B < δ * (#B : ℝ) ^ 2 := by
  have hm_pos : 0 < (1 / 10 : ℝ) * p * (#A : ℝ) := by linarith
  have hcheb : p * (1 - p) * (#S : ℝ) ≤
      (1 / 10 : ℝ) * (p * (#S : ℝ) - (1 / 10 : ℝ) * p * (#A : ℝ)) ^ 2 := by
    have hSn : (#S : ℝ) ≤ (#A : ℝ) := by exact_mod_cast card_le_card hSA
    have hsq := pow_le_pow_left₀ (by positivity) (by
      nlinarith : (1 / 5 : ℝ) * (p * (#A : ℝ)) ≤ p * (#S : ℝ) - (1 / 10 : ℝ) * p * (#A : ℝ)) 2
    nlinarith [show 0 ≤ p * (1 - p) by positivity, show p * (1 - p) ≤ p by nlinarith,
      mul_le_mul_of_nonneg_left hSn (show 0 ≤ p * (1 - p) by positivity)]
  obtain ⟨B, hBS, hBm, hBe⟩ := exists_subset_card_ge_and_lt_of_bernoulli S f p
    ((1 / 10 : ℝ) * p * (#A : ℝ)) (δ * ((1 / 10 : ℝ) * p * (#A : ℝ)) ^ 2) (1 / 10) (1 / 10)
    hp₀ hp₁ (by nlinarith) (mul_pos hδ (sq_pos_of_pos hm_pos)) hf_nn hmarkov hcheb (by norm_num)
  exact ⟨B, hBS, by exact_mod_cast (by linarith : (0 : ℝ) < (#B : ℝ)), hBm,
    hBe.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm_pos.le hBm 2) hδ.le)⟩

private lemma card_le_maxLowAddEnergyCardWith_of_bernoulli (K : ℝ) {A S : Finset ℝ}
    {p δ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hSA : S ⊆ A) (hS : (#A : ℝ) / 3 ≤ (#S : ℝ))
    (hpn : 250 ≤ p * (#A : ℝ)) (hδ : 0 < δ) (hδK : 2 + δ ≤ K)
    (hmarkov : ∑ B ∈ S.powerset, (#(nonTrivialAddQuadruples B) : ℝ) * bernoulliWeight S B p ≤
      (1 / 10 : ℝ) * (δ * ((1 / 10 : ℝ) * p * (#A : ℝ)) ^ 2)) :
    (1 / 10 : ℝ) * p * (#A : ℝ) ≤ (A.maxLowAddEnergyCardWith K : ℝ) := by
  obtain ⟨B, hBS, hB1, hBm, hBe⟩ := exists_subset_third_bernoulli
    (fun B ↦ (#(nonTrivialAddQuadruples B) : ℝ)) hp₀ hp₁ hSA hS hpn hδ
    (fun _ _ ↦ Nat.cast_nonneg _) hmarkov
  have hB1' : (1 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hB1
  have hdec : (E[B] : ℝ) + (#B : ℝ) =
      2 * (#B : ℝ) ^ 2 + (#(nonTrivialAddQuadruples B) : ℝ) := by
    exact_mod_cast addEnergy_add_card_eq_two_mul_card_sq_add_card_nonTrivialAddQuadruples B
  have hB_le : (#B : ℝ) ≤ (A.maxLowAddEnergyCardWith K : ℝ) := by
    exact_mod_cast Finset.card_le_maxLowAddEnergyCardWith (K := K) (hBS.trans hSA)
      (by nlinarith [sq_nonneg (#B : ℝ)])
  exact hBm.trans hB_le

private lemma card_le_maxLowMulEnergyCardWith_of_bernoulli (K : ℝ) {A S : Finset ℝ}
    {p δ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hSA : S ⊆ A) (hS : (#A : ℝ) / 3 ≤ (#S : ℝ))
    (hpn : 250 ≤ p * (#A : ℝ)) (hδ : 0 < δ) (hδK : 2 + δ ≤ K)
    (hmarkov : ∑ B ∈ S.powerset, (#(nonTrivialMulQuadruples B) : ℝ) * bernoulliWeight S B p ≤
      (1 / 10 : ℝ) * (δ * ((1 / 10 : ℝ) * p * (#A : ℝ)) ^ 2)) :
    (1 / 10 : ℝ) * p * (#A : ℝ) ≤ (A.maxLowMulEnergyCardWith K : ℝ) := by
  obtain ⟨B, hBS, hB1, hBm, hBe⟩ := exists_subset_third_bernoulli
    (fun B ↦ (#(nonTrivialMulQuadruples B) : ℝ)) hp₀ hp₁ hSA hS hpn hδ
    (fun _ _ ↦ Nat.cast_nonneg _) hmarkov
  have hB1' : (1 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hB1
  have hdec : (Eₘ[B] : ℝ) + (#B : ℝ) =
      2 * (#B : ℝ) ^ 2 + (#(nonTrivialMulQuadruples B) : ℝ) := by
    exact_mod_cast mulEnergy_add_card_eq_two_mul_card_sq_add_card_nonTrivialMulQuadruples B
  have hB_le : (#B : ℝ) ≤ (A.maxLowMulEnergyCardWith K : ℝ) := by
    exact_mod_cast Finset.card_le_maxLowMulEnergyCardWith (K := K) (hBS.trans hSA)
      (by nlinarith [sq_nonneg (#B : ℝ)])
  exact hBm.trans hB_le

private lemma disjoint_pair_of_mem_nonTrivialAddQuadruples {S : Finset ℝ}
    {q : (ℝ × ℝ) × (ℝ × ℝ)} (hq : q ∈ nonTrivialAddQuadruples S) :
    q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 ∧ q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 := by
  rcases mem_nonTrivialAddQuadruples.mp hq with ⟨_, _, _, _, heq, hnt⟩
  exact ⟨fun h ↦ hnt (Or.inl ⟨h, by linarith⟩), fun h ↦ hnt (Or.inr ⟨h, by linarith⟩),
    fun h ↦ hnt (Or.inr ⟨by linarith, h⟩), fun h ↦ hnt (Or.inl ⟨by linarith, h⟩)⟩

private lemma disjoint_pair_of_mem_nonTrivialMulQuadruples {S : Finset ℝ} (h0 : (0 : ℝ) ∉ S)
    {q : (ℝ × ℝ) × (ℝ × ℝ)} (hq : q ∈ nonTrivialMulQuadruples S) :
    q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 ∧ q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 := by
  rcases mem_nonTrivialMulQuadruples.mp hq with ⟨ha, hb, _, _, heq, hnt⟩
  have ha0 : q.1.1 ≠ 0 := fun h ↦ h0 (h ▸ ha); have hb0 : q.1.2 ≠ 0 := fun h ↦ h0 (h ▸ hb)
  exact ⟨fun h ↦ hnt (Or.inl ⟨h, mul_left_cancel₀ ha0 (h ▸ heq)⟩),
    fun h ↦ hnt (Or.inr ⟨h, mul_right_cancel₀ ha0 (by simpa [mul_comm, ← h] using heq)⟩),
    fun h ↦ hnt (Or.inr ⟨mul_right_cancel₀ hb0 (by simpa [mul_comm, h] using heq), h⟩),
    fun h ↦ hnt (Or.inl ⟨mul_right_cancel₀ hb0 (h ▸ heq), h⟩)⟩

private lemma card_quadSupport_eq_of_disj {a b c d : ℝ}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    #(quadSupport ((a, b), (c, d))) = (if a = b then 1 else 2) + (if c = d then 1 else 2) := by
  classical
  have hdisj : Disjoint ({a, b} : Finset ℝ) ({c, d} : Finset ℝ) :=
    disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      simp only [mem_insert, mem_singleton] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> contradiction
  rw [quadSupport_apply, show ({a, b, c, d} : Finset ℝ) = {a, b} ∪ {c, d} by
    ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto, card_union_of_disjoint hdisj]
  congr 1 <;> [by_cases h : a = b; by_cases h : c = d] <;> simp [h]

private lemma sum_quad_rpow_le (S : Finset ℝ) (Q : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (e : ℕ)
    {p : ℝ} (hp₀ : 0 ≤ p) (hcard : #Q ≤ e) (hQS : ∀ q ∈ Q, q.1.1 ∈ S ∧ q.2.1 ∈ S)
    (hdisj : ∀ q ∈ Q, q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 ∧ q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2)
    (h2 : #(Q.filter fun q ↦ #(quadSupport q) = 2) ≤ #S)
    (hl : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁.1.1 = q₁.1.2 → q₂.1.1 = q₂.1.2 →
      q₁.1.1 = q₂.1.1 → q₁.2.1 = q₂.2.1 → q₁.2.2 = q₂.2.2)
    (hr : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁.2.1 = q₁.2.2 → q₂.2.1 = q₂.2.2 →
      q₁.1.1 = q₂.1.1 → q₁.2.1 = q₂.2.1 → q₁.1.2 = q₂.1.2) :
    ∑ q ∈ Q, p ^ #(quadSupport q) ≤
      (#S : ℝ) * p ^ 2 + (2 * (#S : ℝ) ^ 2) * p ^ 3 + (e : ℝ) * p ^ 4 := by
  have hsub : Q.filter (fun q ↦ #(quadSupport q) = 3) ⊆
      (Q.filter fun q ↦ q.1.1 = q.1.2) ∪ (Q.filter fun q ↦ q.2.1 = q.2.2) :=
    fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq ↦ by
      obtain ⟨hqQ, hc3⟩ := mem_filter.mp hq
      obtain ⟨hac, had, hbc, hbd⟩ := hdisj _ hqQ
      rw [card_quadSupport_eq_of_disj hac had hbc hbd] at hc3
      have hor : a = b ∨ c = d := by by_contra h; simp only [not_or] at h; simp [h.1, h.2] at hc3
      exact hor.elim (fun h ↦ mem_union_left _ (mem_filter.mpr ⟨hqQ, h⟩))
        (fun h ↦ mem_union_right _ (mem_filter.mpr ⟨hqQ, h⟩))
  have hinj : ∀ (P : ((ℝ × ℝ) × (ℝ × ℝ)) → Prop) [DecidablePred P],
      (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, P q₁ → P q₂ → q₁.1.1 = q₂.1.1 → q₁.2.1 = q₂.2.1 → q₁ = q₂) →
      #(Q.filter P) ≤ #S ^ 2 := fun P _ hP ↦
    (card_le_card_of_injOn (fun q ↦ (q.1.1, q.2.1))
      (fun q hq ↦ mem_coe.mpr (mem_product.mpr (hQS q (mem_filter.mp (mem_coe.mp hq)).1)))
      fun q₁ h₁ q₂ h₂ hEq ↦ hP q₁ (mem_filter.mp (mem_coe.mp h₁)).1 q₂
        (mem_filter.mp (mem_coe.mp h₂)).1 (mem_filter.mp (mem_coe.mp h₁)).2
        (mem_filter.mp (mem_coe.mp h₂)).2 (Prod.mk.inj hEq).1
        (Prod.mk.inj hEq).2).trans_eq (by rw [card_product, sq])
  have hQL := hinj (fun q ↦ q.1.1 = q.1.2) fun q₁ h₁ q₂ h₂ e₁ e₂ ha hc ↦
    Prod.ext (Prod.ext ha (e₁.symm.trans (ha.trans e₂)))
      (Prod.ext hc (hl q₁ h₁ q₂ h₂ e₁ e₂ ha hc))
  have hQR := hinj (fun q ↦ q.2.1 = q.2.2) fun q₁ h₁ q₂ h₂ e₁ e₂ ha hc ↦
    Prod.ext (Prod.ext ha (hr q₁ h₁ q₂ h₂ e₁ e₂ ha hc))
      (Prod.ext hc (e₁.symm.trans (hc.trans e₂)))
  have h3 : #(Q.filter fun q ↦ #(quadSupport q) = 3) ≤ 2 * #S ^ 2 :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  calc ∑ q ∈ Q, p ^ #(quadSupport q)
      ≤ ∑ q ∈ Q, ((if #(quadSupport q) = 2 then p ^ 2 else 0) +
          (if #(quadSupport q) = 3 then p ^ 3 else 0) + p ^ 4) := sum_le_sum fun q hq ↦ by
        have hge2 : 2 ≤ #(quadSupport q) :=
          (card_pair (hdisj q hq).1).symm.trans_le (card_le_card (s := {q.1.1, q.2.1})
            (t := quadSupport q) fun x hx ↦ by
              rw [quadSupport_apply]; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
        have hle4 := card_quadSupport_le_four q
        rcases (show #(quadSupport q) = 2 ∨ #(quadSupport q) = 3 ∨ #(quadSupport q) = 4
          by omega) with h | h | h <;> rw [h] <;> norm_num
        all_goals positivity
    _ = (#(Q.filter fun q ↦ #(quadSupport q) = 2) : ℝ) * p ^ 2 +
          (#(Q.filter fun q ↦ #(quadSupport q) = 3) : ℝ) * p ^ 3 + (#Q : ℝ) * p ^ 4 := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul,
          sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul]
    _ ≤ (#S : ℝ) * p ^ 2 + (2 * (#S : ℝ) ^ 2) * p ^ 3 + (e : ℝ) * p ^ 4 := by
        have h2' : (#(Q.filter fun q ↦ #(quadSupport q) = 2) : ℝ) ≤ (#S : ℝ) := by
          exact_mod_cast h2
        have h3' : (#(Q.filter fun q ↦ #(quadSupport q) = 3) : ℝ) ≤ 2 * (#S : ℝ) ^ 2 := by
          exact_mod_cast h3
        have h4' : (#Q : ℝ) ≤ (e : ℝ) := by exact_mod_cast hcard
        gcongr

private lemma sum_nonTrivialAddQuadruples_rpow_le (S : Finset ℝ) {p : ℝ} (hp₀ : 0 ≤ p) :
    ∑ q ∈ nonTrivialAddQuadruples S, p ^ #(quadSupport q) ≤
      (#S : ℝ) * p ^ 2 + (2 * (#S : ℝ) ^ 2) * p ^ 3 + (E[S] : ℝ) * p ^ 4 :=
  sum_quad_rpow_le S (nonTrivialAddQuadruples S) E[S] hp₀
    (by
      have := addEnergy_add_card_eq_two_mul_card_sq_add_card_nonTrivialAddQuadruples S
      have : #S ≤ 2 * #S ^ 2 := by nlinarith
      omega)
    (fun q hq ↦ by rcases mem_nonTrivialAddQuadruples.mp hq with ⟨h1, _, h3, _⟩; exact ⟨h1, h3⟩)
    (fun _ hq ↦ disjoint_pair_of_mem_nonTrivialAddQuadruples hq)
    (by
      rw [filter_eq_empty_iff.mpr fun q hq hc2 ↦ by
        rcases mem_nonTrivialAddQuadruples.mp hq with ⟨_, _, _, _, heq, hnt⟩
        have := three_le_card_support_of_nonTrivialAddQuadruple heq hnt
        rw [quadSupport_apply] at hc2; omega]
      exact Nat.zero_le _)
    (fun _ h₁ _ h₂ _ _ _ _ ↦ by
      linarith [(mem_nonTrivialAddQuadruples.mp h₁).2.2.2.2.1,
        (mem_nonTrivialAddQuadruples.mp h₂).2.2.2.2.1])
    (fun _ h₁ _ h₂ _ _ _ _ ↦ by
      linarith [(mem_nonTrivialAddQuadruples.mp h₁).2.2.2.2.1,
        (mem_nonTrivialAddQuadruples.mp h₂).2.2.2.2.1])

private lemma sum_nonTrivialMulQuadruples_rpow_le {S : Finset ℝ} (h0 : (0 : ℝ) ∉ S)
    {p : ℝ} (hp₀ : 0 ≤ p) :
    ∑ q ∈ nonTrivialMulQuadruples S, p ^ #(quadSupport q) ≤
      (#S : ℝ) * p ^ 2 + (2 * (#S : ℝ) ^ 2) * p ^ 3 + (Eₘ[S] : ℝ) * p ^ 4 :=
  sum_quad_rpow_le S (nonTrivialMulQuadruples S) Eₘ[S] hp₀
    (by
      have := mulEnergy_add_card_eq_two_mul_card_sq_add_card_nonTrivialMulQuadruples S
      have : #S ≤ 2 * #S ^ 2 := by nlinarith
      omega)
    (fun q hq ↦ by rcases mem_nonTrivialMulQuadruples.mp hq with ⟨h1, _, h3, _⟩; exact ⟨h1, h3⟩)
    (fun _ hq ↦ disjoint_pair_of_mem_nonTrivialMulQuadruples h0 hq)
    (by
      have hform : ∀ q ∈ (nonTrivialMulQuadruples S).filter fun q ↦ #(quadSupport q) = 2,
          q = ((q.1.1, q.1.1), (-q.1.1, -q.1.1)) := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq ↦ by
        obtain ⟨hqnt, hc2⟩ := mem_filter.mp hq
        obtain ⟨hac, had, hbc, hbd⟩ := disjoint_pair_of_mem_nonTrivialMulQuadruples h0 hqnt
        have heq := (mem_nonTrivialMulQuadruples.mp hqnt).2.2.2.2.1
        rw [card_quadSupport_eq_of_disj hac had hbc hbd] at hc2
        have hab : a = b := by by_contra h; by_cases hcd : c = d <;> simp [h, hcd] at hc2
        have hcd : c = d := by by_contra h; simp [hab, h] at hc2
        dsimp only at heq hac; rw [← hab, ← hcd] at heq
        rcases mul_eq_zero.mp (show (c - a) * (c + a) = 0 by linear_combination -heq) with h1 | h2
        · exact (hac (by linarith)).elim
        · rw [← hab, ← hcd, show c = -a by linarith]
      exact card_le_card_of_injOn (fun q ↦ q.1.1)
        (fun q hq ↦ mem_coe.mpr (mem_nonTrivialMulQuadruples.mp
          (mem_filter.mp (mem_coe.mp hq)).1).1)
        fun q₁ h₁ q₂ h₂ hEq ↦ by
          dsimp only at hEq; rw [hform q₁ (mem_coe.mp h₁), hform q₂ (mem_coe.mp h₂), hEq])
    (fun q₁ h₁ q₂ h₂ e₁ e₂ ha hc ↦ mul_left_cancel₀
      (fun h ↦ h0 (h ▸ (mem_nonTrivialMulQuadruples.mp h₁).2.2.1)) (by
        have he₁ := (mem_nonTrivialMulQuadruples.mp h₁).2.2.2.2.1
        have he₂ := (mem_nonTrivialMulQuadruples.mp h₂).2.2.2.2.1
        calc q₁.2.1 * q₁.2.2 = q₁.1.1 * q₁.1.2 := he₁.symm
          _ = q₂.1.1 * q₂.1.2 := by rw [← e₁, ha, e₂]
          _ = q₁.2.1 * q₂.2.2 := by rw [he₂, ← hc]))
    (fun q₁ h₁ q₂ h₂ e₁ e₂ ha hc ↦ mul_left_cancel₀
      (fun h ↦ h0 (h ▸ (mem_nonTrivialMulQuadruples.mp h₁).1)) (by
        have he₁ := (mem_nonTrivialMulQuadruples.mp h₁).2.2.2.2.1
        have he₂ := (mem_nonTrivialMulQuadruples.mp h₂).2.2.2.2.1
        calc q₁.1.1 * q₁.1.2 = q₁.2.1 * q₁.2.2 := he₁
          _ = q₂.2.1 * q₂.2.2 := by rw [← e₁, hc, e₂]
          _ = q₁.1.1 * q₂.1.2 := by rw [← he₂, ← ha]))

/-- Elementary `p`-random subset proof of `|A|^{1/2} ≪ t_{+, 3}(A)` under standard Lean
axioms. -/
theorem rpow_half_le_two_five_zero_zero_zero_mul_maxLowAddEnergyCardWith_three (A : Finset ℝ) :
    (1 / 25000 : ℝ) * (#A : ℝ) ^ ((1 : ℝ) / 2) ≤ (A.maxLowAddEnergyCardWith 3 : ℝ) := by
  by_cases hA_empty : A = ∅
  · subst hA_empty; simp [Real.zero_rpow]
  have hAne : A.Nonempty := nonempty_iff_ne_empty.mpr hA_empty
  by_cases hsmall : #A < 25000 ^ 2
  · have h1 : (1 : ℝ) ≤ (A.maxLowAddEnergyCardWith 3 : ℝ) := by
      exact_mod_cast Finset.one_le_maxLowAddEnergyCardWith (by norm_num) hAne
    have hle : (#A : ℝ) ^ ((1 : ℝ) / 2) ≤ 25000 := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt (show (#A : ℝ) ≤ 25000 ^ 2 by exact_mod_cast hsmall.le)).trans_eq
        (Real.sqrt_sq (by norm_num))
    linarith
  · push Not at hsmall; set n : ℝ := (#A : ℝ); set r : ℝ := n ^ ((1 : ℝ) / 2)
    have hn_ge : (25000 : ℝ) ^ 2 ≤ n := by
      change (25000 : ℝ) ^ 2 ≤ (#A : ℝ); exact_mod_cast hsmall
    have hr_ge : 25000 ≤ r := by
      dsimp only [r]; rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25000)).symm.trans_le (Real.sqrt_le_sqrt hn_ge)
    have hr_sq : r ^ 2 = n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    set p : ℝ := 1 / (100 * r); have hp₀ : 0 ≤ p := by positivity
    have hp₁ : p ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hpn : p * n = (1 / 100 : ℝ) * r := by simp only [p]; field_simp; rw [hr_sq]
    have hEA : (E[A] : ℝ) ≤ n ^ 3 := by
      have hnat : E[A] ≤ #A ^ 3 := by
        rw [Finset.addEnergy_eq_card_filter]
        refine (Finset.card_le_card_of_injOn (t := (A ×ˢ A) ×ˢ A) (fun x ↦ (x.1, x.2.1))
          (fun x hx ↦ by
            simp only [mem_coe, mem_filter, mem_product] at hx ⊢; exact ⟨hx.1.1, hx.1.2.1⟩)
          fun ⟨⟨a₁, b₁⟩, c₁, d₁⟩ hx ⟨⟨a₂, b₂⟩, c₂, d₂⟩ hy hEq ↦ by
            simp only [mem_coe, mem_filter, Prod.mk.injEq] at hx hy hEq
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hEq
            rw [show d₁ = d₂ by linarith [hx.2, hy.2]]).trans_eq (by simp; ring)
      change (E[A] : ℝ) ≤ (#A : ℝ) ^ 3; exact_mod_cast hnat
    have hmarkov : ∑ B ∈ A.powerset, (#(nonTrivialAddQuadruples B) : ℝ) * bernoulliWeight A B p ≤
        (1 / 10 : ℝ) * (1 * ((1 / 10 : ℝ) * p * (#A : ℝ)) ^ 2) := by
      rw [sum_powerset_card_nonTrivialAddQuadruples_mul_bernoulliWeight]
      have hsum := sum_nonTrivialAddQuadruples_rpow_le A hp₀
      have hp2 : (#A : ℝ) * p ^ 2 = 1 / 10000 := by
        change n * p ^ 2 = 1 / 10000; simp only [p]; rw [← hr_sq]; field_simp; ring
      have hp3 : (2 * (#A : ℝ) ^ 2) * p ^ 3 = r / 500000 := by
        change (2 * n ^ 2) * p ^ 3 = r / 500000; simp only [p]; rw [← hr_sq]; field_simp; ring
      have hp4 : n ^ 3 * p ^ 4 = n / 100000000 := by simp only [p]; rw [← hr_sq]; field_simp; ring
      have h4_le : (E[A] : ℝ) * p ^ 4 ≤ n ^ 3 * p ^ 4 := by gcongr
      have hrhs : (1 / 10 : ℝ) * (1 * ((1 / 10 : ℝ) * p * (#A : ℝ)) ^ 2) = n / 10000000 := by
        change (1 / 10 : ℝ) * (1 * ((1 / 10 : ℝ) * p * n) ^ 2) = n / 10000000
        rw [show (1 / 10 : ℝ) * p * n = (1 / 10 : ℝ) * (p * n) by ring, hpn]; ring_nf; rw [hr_sq]
      nlinarith [hr_ge, hr_sq]
    have hres := card_le_maxLowAddEnergyCardWith_of_bernoulli 3 hp₀ hp₁ (Subset.refl A)
      (by linarith) (by change 250 ≤ p * n; linarith) one_pos (by norm_num) hmarkov
    have hlhs : (1 / 25000 : ℝ) * r ≤ (1 / 10 : ℝ) * p * (#A : ℝ) := by
      change (1 / 25000 : ℝ) * r ≤ (1 / 10 : ℝ) * p * n
      rw [show (1 / 10 : ℝ) * p * n = (1 / 10 : ℝ) * (p * n) by ring, hpn]; linarith
    exact hlhs.trans hres

/-- Unconditional elementary `K = 3` square-root lower bound under standard Lean axioms. -/
theorem exists_const_rpow_half_le_maxLowAddEnergyCardWith_three :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
      c * (#A : ℝ) ^ ((1 : ℝ) / 2) ≤ (A.maxLowAddEnergyCardWith 3 : ℝ) :=
  ⟨1 / 25000, by norm_num, rpow_half_le_two_five_zero_zero_zero_mul_maxLowAddEnergyCardWith_three⟩

/-! ### 3. Discrepancy Counterexamples and `K = 2` Collapse to Sidon Cardinality -/

private lemma natCast_quad_bij (B₀ : Finset ℕ)
    (R₀ : ((ℕ × ℕ) × (ℕ × ℕ)) → Prop) [DecidablePred R₀]
    (R : ((ℝ × ℝ) × (ℝ × ℝ)) → Prop) [DecidablePred R]
    (hiff : ∀ a b c d : ℕ, R₀ ((a, b), (c, d)) ↔ R (((a : ℝ), (b : ℝ)), ((c : ℝ), (d : ℝ)))) :
    #(((B₀ ×ˢ B₀) ×ˢ (B₀ ×ˢ B₀)).filter R₀) =
      #((((B₀.image (Nat.cast : ℕ → ℝ)) ×ˢ (B₀.image (Nat.cast : ℕ → ℝ))) ×ˢ
        ((B₀.image (Nat.cast : ℕ → ℝ)) ×ˢ (B₀.image (Nat.cast : ℕ → ℝ)))).filter R) :=
  card_bij (fun q _ ↦ (((q.1.1 : ℝ), (q.1.2 : ℝ)), ((q.2.1 : ℝ), (q.2.2 : ℝ))))
    (fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq ↦ by
      simp only [mem_filter, mem_product, mem_image] at hq ⊢
      exact ⟨⟨⟨⟨a, hq.1.1.1, rfl⟩, ⟨b, hq.1.1.2, rfl⟩⟩,
        ⟨⟨c, hq.1.2.1, rfl⟩, ⟨d, hq.1.2.2, rfl⟩⟩⟩, (hiff a b c d).mp hq.2⟩)
    (fun ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ _ ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ _ h ↦ by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext (Nat.cast_injective h.1.1) (Nat.cast_injective h.1.2))
        (Prod.ext (Nat.cast_injective h.2.1) (Nat.cast_injective h.2.2)))
    (fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq ↦ by
      simp only [mem_filter, mem_product, mem_image] at hq
      rcases hq with ⟨⟨⟨⟨a₀, ha, rfl⟩, ⟨b₀, hb, rfl⟩⟩, ⟨⟨c₀, hc, rfl⟩, ⟨d₀, hd, rfl⟩⟩⟩, hr⟩
      exact ⟨((a₀, b₀), (c₀, d₀)), mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha, hb⟩,
        mem_product.mpr ⟨hc, hd⟩⟩, (hiff a₀ b₀ c₀ d₀).mpr hr⟩, rfl⟩)

/-- On `B = {1, 2, 3}`, `#(nonTrivialAddQuadruples B) = 4 < 9 = #B^2`,
yet `2 * #B^2 = 18 ≤ 19 = E[B]`. -/
theorem card_nonTrivialAddQuadruples_one_two_three :
    let B : Finset ℝ := {1, 2, 3}
    #(nonTrivialAddQuadruples B) = 4 ∧ E[B] = 19 ∧
      #(nonTrivialAddQuadruples B) < #B ^ 2 ∧ 2 * #B ^ 2 ≤ E[B] := by
  dsimp only; let B₀ : Finset ℕ := {1, 2, 3}; let B : Finset ℝ := {1, 2, 3}
  have hB_eq : B = B₀.image (Nat.cast : ℕ → ℝ) := by ext x; simp [B, B₀]
  have hB_card : #B = 3 := by rw [hB_eq, card_image_of_injective _ Nat.cast_injective]; decide
  have hQ_card : #(nonTrivialAddQuadruples B) = 4 := by
    rw [nonTrivialAddQuadruples_def, hB_eq, ← natCast_quad_bij B₀
      (fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
        ¬ ((q.1.1 = q.2.1 ∧ q.1.2 = q.2.2) ∨ (q.1.1 = q.2.2 ∧ q.1.2 = q.2.1))) _
      (fun a b c d ↦ by simp only [← Nat.cast_add, Nat.cast_inj])]; decide
  have hE_eq := addEnergy_add_card_eq_two_mul_card_sq_add_card_nonTrivialAddQuadruples B
  rw [hB_card] at hE_eq ⊢
  change #(nonTrivialAddQuadruples B) = 4 ∧ E[B] = 19 ∧
    #(nonTrivialAddQuadruples B) < 3 ^ 2 ∧ 2 * 3 ^ 2 ≤ E[B]
  omega

/-- There exists a nonempty finite set `B : Finset ℝ` satisfying
`#(nonTrivialAddQuadruples B) < #B^2` yet `2 * #B^2 ≤ E[B]`. -/
theorem exists_finset_card_nonTrivialAddQuadruples_lt_sq_and_two_mul_sq_le_addEnergy :
    ∃ B : Finset ℝ, B.Nonempty ∧ #(nonTrivialAddQuadruples B) < #B ^ 2 ∧ 2 * #B ^ 2 ≤ E[B] := by
  obtain ⟨_, _, h1, h2⟩ := card_nonTrivialAddQuadruples_one_two_three
  exact ⟨{1, 2, 3}, by simp, h1, h2⟩

private lemma exists_subset_avoiding_quads {B : Finset ℝ} (Q : Finset ((ℝ × ℝ) × (ℝ × ℝ)))
    {k : ℕ} (hk : 1 ≤ k) (hQ_lt : #Q < #B)
    (hfib : ∀ S ∈ Q.image quadSupport, k ≤ #{q ∈ Q | quadSupport q = S}) :
    ∃ B' ⊆ B, (k - 1) * #B ≤ k * #B' ∧ ∀ q ∈ Q, ¬ quadSupport q ⊆ B' := by
  let H := Q.image quadSupport
  let rep : Finset ℝ → ℝ := fun S ↦ if h : S.Nonempty then S.min' h else 0
  let D := H.image rep; let B' := B \ D
  have hkH : k * #H ≤ #Q :=
    calc k * #H = ∑ _S ∈ H, k := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ H, #{q ∈ Q | quadSupport q = S} := sum_le_sum hfib
      _ = #Q := (card_eq_sum_card_fiberwise fun q hq ↦
          mem_coe.mpr (mem_image_of_mem _ (mem_coe.mp hq))).symm
  have hB_le : #B ≤ #B' + #H :=
    ((card_le_card fun x hx ↦ by
      by_cases hxD : x ∈ D <;>
        [exact mem_union_right _ hxD; exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxD⟩)]).trans
      (card_union_le B' D)).trans (Nat.add_le_add_left card_image_le _)
  have hcard : (k - 1) * #B ≤ k * #B' := by
    have hkm : k * #B ≤ k * #B' + k * #H := by nlinarith
    have hstep : (k - 1) * #B + #B = k * #B := by
      cases k with | zero => omega | succ m => simp [Nat.succ_mul]
    omega
  refine ⟨B', sdiff_subset, hcard, fun q hq hsub ↦ ?_⟩
  have hSne : (quadSupport q).Nonempty := ⟨q.1.1, by simp [quadSupport_apply]⟩
  have hrep_S : rep (quadSupport q) ∈ quadSupport q := by
    dsimp only [rep]; split_ifs; exact min'_mem _ hSne
  exact (mem_sdiff.mp (hsub hrep_S)).2 (mem_image_of_mem _ (mem_image_of_mem _ hq))

private lemma four_le_fiber_of_mem_nonTrivialAddQuadruples {B : Finset ℝ}
    {q : (ℝ × ℝ) × (ℝ × ℝ)} (hq : q ∈ nonTrivialAddQuadruples B) :
    4 ≤ #{r ∈ nonTrivialAddQuadruples B | quadSupport r = quadSupport q} := by
  rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases mem_nonTrivialAddQuadruples.mp hq with ⟨ha, hb, hc, hd, heq, _⟩
  obtain ⟨hac, had, hbc, hbd⟩ := disjoint_pair_of_mem_nonTrivialAddQuadruples hq
  let F := (nonTrivialAddQuadruples B).filter
    (fun r ↦ quadSupport r = quadSupport ((a, b), (c, d)))
  have hmem : ∀ x y z w : ℝ, x ∈ B → y ∈ B → z ∈ B → w ∈ B → x + y = z + w →
      x ≠ z → x ≠ w → ({x, y, z, w} : Finset ℝ) = {a, b, c, d} → ((x, y), (z, w)) ∈ F :=
    fun x y z w hx hy hz hw hsum hxz hxw hsup ↦ mem_filter.mpr ⟨mem_nonTrivialAddQuadruples.mpr
      ⟨hx, hy, hz, hw, hsum, fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ hxz h1) (fun ⟨h1, _⟩ ↦ hxw h1)⟩,
      by simpa only [quadSupport_apply] using hsup⟩
  have h4 : ∀ q₁ q₂ q₃ q₄ : (ℝ × ℝ) × (ℝ × ℝ), q₁ ∈ F → q₂ ∈ F → q₃ ∈ F → q₄ ∈ F →
      q₁ ≠ q₂ → q₁ ≠ q₃ → q₁ ≠ q₄ → q₂ ≠ q₃ → q₂ ≠ q₄ → q₃ ≠ q₄ → 4 ≤ #F := by
    intro q₁ q₂ q₃ q₄ h1 h2 h3 h4 h12 h13 h14 h23 h24 h34
    have hsub : {q₁, q₂, q₃, q₄} ⊆ F := fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    exact (by rw [card_insert_of_notMem (by simp [h12, h13, h14]),
      card_insert_of_notMem (by simp [h23, h24]), card_pair h34] :
      #({q₁, q₂, q₃, q₄} : Finset _) = 4) ▸ card_le_card hsub
  by_cases hab : a = b
  · subst hab; have hcd : c ≠ d := fun h ↦ hac (by linarith)
    refine h4 ((a, a), (c, d)) ((a, a), (d, c)) ((c, d), (a, a)) ((d, c), (a, a))
      (hmem a a c d ha ha hc hd heq hac had rfl)
      (hmem a a d c ha ha hd hc (by linarith) had hac (by ext; simp; tauto))
      (hmem c d a a hc hd ha ha heq.symm hac.symm hac.symm (by ext; simp; tauto))
      (hmem d c a a hd hc ha ha (by linarith) had.symm had.symm (by ext; simp; tauto))
      ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [ne_eq, Prod.mk.injEq] <;> tauto
  · refine h4 ((a, b), (c, d)) ((b, a), (c, d)) ((c, d), (a, b)) ((c, d), (b, a))
      (hmem a b c d ha hb hc hd heq hac had rfl)
      (hmem b a c d hb ha hc hd (by linarith) hbc hbd (by ext; simp; tauto))
      (hmem c d a b hc hd ha hb heq.symm hac.symm hbc.symm (by ext; simp; tauto))
      (hmem c d b a hc hd hb ha (by linarith) hbc.symm hac.symm (by ext; simp; tauto))
      ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [ne_eq, Prod.mk.injEq] <;> tauto

/-- Additive collapse at `K = 2`: `3 * A.maxLowAddEnergyCard ≤ 4 * A.maxAddSidonCard`. -/
theorem three_mul_maxLowAddEnergyCard_le_four_mul_maxAddSidonCard (A : Finset ℝ) :
    3 * A.maxLowAddEnergyCard ≤ 4 * A.maxAddSidonCard := by
  by_cases hAne : A.Nonempty
  · obtain ⟨B, hBA, hEB, hBcard⟩ := Finset.exists_subset_addEnergy_lt_card_eq hAne
    have hQ_lt : #(nonTrivialAddQuadruples B) < #B := by
      have := addEnergy_add_card_eq_two_mul_card_sq_add_card_nonTrivialAddQuadruples B; omega
    obtain ⟨B', hB'B, hB'_card, hB'_avoid⟩ := exists_subset_avoiding_quads
      (nonTrivialAddQuadruples B) (k := 4) (by omega) hQ_lt fun S hS ↦ by
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hS
        exact four_le_fiber_of_mem_nonTrivialAddQuadruples hq
    have hB'Sid : Set.IsAddSidon (B' : Set ℝ) := fun a ha b hb c hc d hd heq ↦ by
      by_contra hnt
      exact hB'_avoid ((a, b), (c, d)) (mem_nonTrivialAddQuadruples.mpr ⟨hB'B (mem_coe.mp ha),
        hB'B (mem_coe.mp hb), hB'B (mem_coe.mp hc), hB'B (mem_coe.mp hd), heq, hnt⟩)
        (quadSupport_subset_iff.mpr ⟨ha, hb, hc, hd⟩)
    have := Finset.card_le_maxAddSidonCard (hB'B.trans hBA) hB'Sid; rw [← hBcard]; omega
  · rw [not_nonempty_iff_eq_empty.mp hAne]; simp

/-- Real-valued additive collapse at `K = 2`: `(3 / 4) * t_+(A) ≤ s_+(A)`. -/
theorem three_fourths_maxLowAddEnergyCard_le_maxAddSidonCard (A : Finset ℝ) :
    (3 / 4 : ℝ) * (A.maxLowAddEnergyCard : ℝ) ≤ (A.maxAddSidonCard : ℝ) := by
  have h : (3 * A.maxLowAddEnergyCard : ℝ) ≤ ((4 * A.maxAddSidonCard : ℕ) : ℝ) := by
    exact_mod_cast three_mul_maxLowAddEnergyCard_le_four_mul_maxAddSidonCard A
  push_cast at h; linarith

/-- Multiplicative collapse at `K = 2`: `A.maxLowMulEnergyCard ≤ 2 * A.maxMulSidonCard`. -/
theorem maxLowMulEnergyCard_le_two_mul_maxMulSidonCard (A : Finset ℝ) :
    A.maxLowMulEnergyCard ≤ 2 * A.maxMulSidonCard := by
  by_cases hAne : A.Nonempty
  · obtain ⟨B, hBA, hEB, hBcard⟩ := Finset.exists_subset_mulEnergy_lt_card_eq hAne
    have hQ_lt : #(nonTrivialMulQuadruples B) < #B := by
      have := mulEnergy_add_card_eq_two_mul_card_sq_add_card_nonTrivialMulQuadruples B; omega
    obtain ⟨B', hB'B, hB'_card, hB'_avoid⟩ := exists_subset_avoiding_quads
      (nonTrivialMulQuadruples B) (k := 2) (by omega) hQ_lt fun S hS ↦ by
        obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, hq, rfl⟩ := mem_image.mp hS
        rcases mem_nonTrivialMulQuadruples.mp hq with ⟨ha, hb, hc, hd, heq, hnt⟩
        dsimp only at ha hb hc hd heq hnt
        have hq₂ : ((c, d), (a, b)) ∈ nonTrivialMulQuadruples B :=
          mem_nonTrivialMulQuadruples.mpr ⟨hc, hd, ha, hb, heq.symm, fun h ↦ by
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only at h1 h2
            · exact hnt (Or.inl ⟨h1.symm, h2.symm⟩)
            · exact hnt (Or.inr ⟨h2.symm, h1.symm⟩)⟩
        have hne : ((a, b), (c, d)) ≠ ((c, d), (a, b)) := fun h ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj h).1; exact hnt (Or.inl ⟨rfl, rfl⟩)
        exact (card_pair hne).symm.trans_le (card_le_card fun q hq' ↦ by
          rcases mem_insert.mp hq' with rfl | hq''
          · exact mem_filter.mpr ⟨hq, rfl⟩
          · rw [mem_singleton.mp hq'']; exact mem_filter.mpr ⟨hq₂, by ext; simp; tauto⟩)
    have hB'Sid : Set.IsMulSidon (B' : Set ℝ) := fun a ha b hb c hc d hd heq ↦ by
      by_contra hnt
      exact hB'_avoid ((a, b), (c, d)) (mem_nonTrivialMulQuadruples.mpr ⟨hB'B (mem_coe.mp ha),
        hB'B (mem_coe.mp hb), hB'B (mem_coe.mp hc), hB'B (mem_coe.mp hd), heq, hnt⟩)
        (quadSupport_subset_iff.mpr ⟨ha, hb, hc, hd⟩)
    have := Finset.card_le_maxMulSidonCard (hB'B.trans hBA) hB'Sid; rw [← hBcard]; omega
  · rw [not_nonempty_iff_eq_empty.mp hAne]; simp

/-- Real-valued multiplicative collapse at `K = 2`: `(1 / 2) * t_*(A) ≤ s_*(A)`. -/
theorem half_maxLowMulEnergyCard_le_maxMulSidonCard (A : Finset ℝ) :
    (1 / 2 : ℝ) * (A.maxLowMulEnergyCard : ℝ) ≤ (A.maxMulSidonCard : ℝ) := by
  have h : (A.maxLowMulEnergyCard : ℝ) ≤ ((2 * A.maxMulSidonCard : ℕ) : ℝ) := by
    exact_mod_cast maxLowMulEnergyCard_le_two_mul_maxMulSidonCard A
  push_cast at h; linarith

/-- At threshold `K = 2`, `max (t_+(A), t_*(A)) ≫ |A|^α` is equivalent to
`max (s_+(A), s_*(A)) ≫ |A|^α`. -/
theorem exists_const_rpow_le_max_lowEnergyCard_iff_sidon (α : ℝ) :
    (∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
        c * (#A : ℝ) ^ α ≤ max (A.maxLowAddEnergyCard : ℝ) (A.maxLowMulEnergyCard : ℝ)) ↔
      (∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
        c * (#A : ℝ) ^ α ≤ max (A.maxAddSidonCard : ℝ) (A.maxMulSidonCard : ℝ)) := by
  constructor
  · rintro ⟨c, hc_pos, hlow⟩; refine ⟨c / 2, by positivity, fun A ↦ ?_⟩
    have hmax : max (A.maxLowAddEnergyCard : ℝ) (A.maxLowMulEnergyCard : ℝ) ≤
        2 * max (A.maxAddSidonCard : ℝ) (A.maxMulSidonCard : ℝ) := by
      rw [mul_max_of_nonneg _ _ (by norm_num)]
      exact max_le_max (by linarith [three_fourths_maxLowAddEnergyCard_le_maxAddSidonCard A])
        (by linarith [half_maxLowMulEnergyCard_le_maxMulSidonCard A])
    linarith [hlow A]
  · rintro ⟨c, hc_pos, hsid⟩; refine ⟨c, hc_pos, fun A ↦ (hsid A).trans (max_le_max ?_ ?_)⟩
    · exact_mod_cast Finset.maxAddSidonCard_le_maxLowAddEnergyCard A
    · exact_mod_cast Finset.maxMulSidonCard_le_maxLowMulEnergyCard A

/-- Multiplicative energy bound on `primeProductSet n`: `Eₘ[primeProductSet n] ≤ 4 * #A^2`. -/
theorem mulEnergy_primeProductSet_le (n : ℕ) :
    Eₘ[primeProductSet n] ≤ 4 * #(primeProductSet n) ^ 2 := by
  let P := primeLowerSet n; let Q := primeUpperSet n; let A := primeProductSet n
  let f : ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × Bool) → (ℕ × ℕ) × (ℕ × ℕ) := fun x ↦
    let p₁ := x.1.1.1; let q₁ := x.1.1.2; let p₂ := x.1.2.1; let q₂ := x.1.2.2
    ((p₁ * q₁, p₂ * q₂), ((if x.2.1 then p₁ else p₂) * (if x.2.2 then q₁ else q₂),
      (if x.2.1 then p₂ else p₁) * (if x.2.2 then q₂ else q₁)))
  let D := ((P ×ˢ Q) ×ˢ (P ×ˢ Q)) ×ˢ (univ : Finset (Bool × Bool))
  have hsub : ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun r ↦ r.1.1 * r.1.2 = r.2.1 * r.2.2) ⊆
      D.image f := by
    intro ⟨⟨r11, r12⟩, ⟨r21, r22⟩⟩ hr; obtain ⟨hprod, hmul⟩ := mem_filter.mp hr
    have hm1 := mem_product.mp (mem_product.mp hprod).1
    have hm2 := mem_product.mp (mem_product.mp hprod).2
    obtain ⟨p₁, hp₁, q₁, hq₁, h1⟩ := mem_primeProductSet.mp hm1.1
    obtain ⟨p₂, hp₂, q₂, hq₂, h2⟩ := mem_primeProductSet.mp hm1.2
    obtain ⟨p₃, hp₃, q₃, hq₃, h3⟩ := mem_primeProductSet.mp hm2.1
    obtain ⟨p₄, hp₄, q₄, hq₄, h4⟩ := mem_primeProductSet.mp hm2.2
    rcases mem_primeLowerSet.mp hp₁ with ⟨hp₁_le, hp₁_p⟩
    rcases mem_primeLowerSet.mp hp₂ with ⟨hp₂_le, hp₂_p⟩
    rcases mem_primeLowerSet.mp hp₃ with ⟨_, hp₃_p⟩
    rcases mem_primeLowerSet.mp hp₄ with ⟨_, hp₄_p⟩
    rcases mem_primeUpperSet.mp hq₁ with ⟨_, _, hq₁_p⟩
    rcases mem_primeUpperSet.mp hq₃ with ⟨hq₃_gt, _, hq₃_p⟩
    rcases mem_primeUpperSet.mp hq₄ with ⟨hq₄_gt, _, hq₄_p⟩
    dsimp only at h1 h2 h3 h4 hmul
    have hdvd : ∀ {p x : ℕ}, p.Prime → p ≤ n → p ∣ x * (q₃ * q₄) → p ∣ x := fun hp hpn h ↦
      (hp.dvd_mul.mp h).resolve_right fun hq ↦ (hp.dvd_mul.mp hq).elim
        (fun h3' ↦ by have := (hq₃_p.eq_one_or_self_of_dvd _ h3').resolve_left hp.ne_one; omega)
        (fun h4' ↦ by have := (hq₄_p.eq_one_or_self_of_dvd _ h4').resolve_left hp.ne_one; omega)
    have heq : (p₁ * p₂) * (q₁ * q₂) = (p₃ * p₄) * (q₃ * q₄) := by
      rw [← h1, ← h2, ← h3, ← h4] at hmul; linarith
    have hp_split : (p₁ = p₃ ∧ p₂ = p₄) ∨ (p₁ = p₄ ∧ p₂ = p₃) := by
      rcases (hp₁_p.dvd_mul.mp (hdvd hp₁_p hp₁_le ⟨p₂ * (q₁ * q₂), by linarith⟩)).imp
        (fun h ↦ (hp₃_p.eq_one_or_self_of_dvd _ h).resolve_left hp₁_p.ne_one)
        (fun h ↦ (hp₄_p.eq_one_or_self_of_dvd _ h).resolve_left hp₁_p.ne_one) with h13 | h14
      · have hcancel := Nat.eq_of_mul_eq_mul_left hp₁_p.pos (by rw [← h13] at heq; linarith :
          p₁ * (p₂ * (q₁ * q₂)) = p₁ * (p₄ * (q₃ * q₄)))
        exact Or.inl ⟨h13, (hp₄_p.eq_one_or_self_of_dvd _
          (hdvd hp₂_p hp₂_le ⟨q₁ * q₂, by linarith⟩)).resolve_left hp₂_p.ne_one⟩
      · have hcancel := Nat.eq_of_mul_eq_mul_left hp₁_p.pos (by rw [← h14] at heq; linarith :
          p₁ * (p₂ * (q₁ * q₂)) = p₁ * (p₃ * (q₃ * q₄)))
        exact Or.inr ⟨h14, (hp₃_p.eq_one_or_self_of_dvd _
          (hdvd hp₂_p hp₂_le ⟨q₁ * q₂, by linarith⟩)).resolve_left hp₂_p.ne_one⟩
    have hq_mul : q₁ * q₂ = q₃ * q₄ := by
      have hp_pos : 0 < p₁ * p₂ := Nat.mul_pos hp₁_p.pos hp₂_p.pos
      rcases hp_split with ⟨h13, h24⟩ | ⟨h14, h23⟩
      · exact Nat.eq_of_mul_eq_mul_left hp_pos (by rwa [← h13, ← h24] at heq)
      · exact Nat.eq_of_mul_eq_mul_left hp_pos (by rwa [← h14, ← h23, mul_comm p₂ p₁] at heq)
    have hq_split : (q₁ = q₃ ∧ q₂ = q₄) ∨ (q₁ = q₄ ∧ q₂ = q₃) := by
      rcases hq₁_p.dvd_mul.mp ⟨q₂, hq_mul.symm⟩ with h | h
      · have h13 : q₁ = q₃ := (hq₃_p.eq_one_or_self_of_dvd _ h).resolve_left hq₁_p.ne_one
        exact Or.inl ⟨h13, Nat.eq_of_mul_eq_mul_left hq₁_p.pos (by rwa [← h13] at hq_mul)⟩
      · have h14 : q₁ = q₄ := (hq₄_p.eq_one_or_self_of_dvd _ h).resolve_left hq₁_p.ne_one
        exact Or.inr ⟨h14, Nat.eq_of_mul_eq_mul_left hq₁_p.pos
          (by rwa [← h14, mul_comm q₃ q₁] at hq_mul)⟩
    have hD : ∀ b₁ b₂ : Bool, (((p₁, q₁), (p₂, q₂)), (b₁, b₂)) ∈ D := fun _ _ ↦
      mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hp₁, hq₁⟩,
        mem_product.mpr ⟨hp₂, hq₂⟩⟩, mem_univ _⟩
    rcases hp_split with ⟨h13, h24⟩ | ⟨h14, h23⟩ <;> rcases hq_split with ⟨j13, j24⟩ | ⟨j14, j23⟩
    · exact mem_image.mpr ⟨_, hD true true, by
        rw [← h1, ← h2, ← h3, ← h4]; simp [f, h13, h24, j13, j24]⟩
    · exact mem_image.mpr ⟨_, hD true false, by
        rw [← h1, ← h2, ← h3, ← h4]; simp [f, h13, h24, j14, j23]⟩
    · exact mem_image.mpr ⟨_, hD false true, by
        rw [← h1, ← h2, ← h3, ← h4]; simp [f, h14, h23, j13, j24]⟩
    · exact mem_image.mpr ⟨_, hD false false, by
        rw [← h1, ← h2, ← h3, ← h4]; simp [f, h14, h23, j14, j23]⟩
  rw [Finset.mulEnergy_eq_card_filter]
  exact (card_le_card hsub).trans (card_image_le.trans_eq (by
    simp only [D, card_product, card_univ, Fintype.card_prod, Fintype.card_bool,
      card_primeProductSet]; ring))

/-- For any threshold `K > 4`, the full prime-product set `primeProductSet n` (cast to `ℝ`) has
sub-threshold multiplicative energy `Eₘ[A] ≤ 4 * #A^2 < K * #A^2` whenever nonempty, so
`t_{*, K}(A) = #A` and `primeProductSet n` gives no non-trivial upper bound on `t_{*, K}`. -/
theorem maxLowMulEnergyCardWith_primeProductSet_eq_card {K : ℝ} (hK : 4 < K) (n : ℕ) :
    ((primeProductSet n).image (Nat.cast : ℕ → ℝ)).maxLowMulEnergyCardWith K =
      #(primeProductSet n) := by
  set A₀ := primeProductSet n
  set A : Finset ℝ := A₀.image (Nat.cast : ℕ → ℝ)
  have hcard : #A = #A₀ := card_image_of_injective _ Nat.cast_injective
  rcases A.eq_empty_or_nonempty with hEmp | hAne
  · rw [← hcard, hEmp, Finset.maxLowMulEnergyCardWith_empty, card_empty]
  · apply le_antisymm ((Finset.maxLowMulEnergyCardWith_le_card K A).trans_eq hcard)
    rw [← hcard]
    have hbij : Eₘ[A₀] = Eₘ[A] := by
      rw [Finset.mulEnergy_eq_card_filter, Finset.mulEnergy_eq_card_filter]
      exact natCast_quad_bij A₀ (fun q ↦ q.1.1 * q.1.2 = q.2.1 * q.2.2) _
        fun a b c d ↦ by simp only [← Nat.cast_mul, Nat.cast_inj]
    have hEm : (Eₘ[A] : ℝ) ≤ 4 * (#A : ℝ) ^ 2 := by
      rw [hcard, ← hbij]; exact_mod_cast mulEnergy_primeProductSet_le n
    have hsq_pos : 0 < (#A : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hAne.card_pos)
    exact Finset.card_le_maxLowMulEnergyCardWith Subset.rfl (by nlinarith)

/-- At literal threshold `K = 2`, `primeProductSet n` satisfies `Eₘ[A] ≤ 4 * #A^2` AND
collapses to `max (t_+(A), t_*(A)) ≤ C * (#A)^{2/3}`. -/
theorem exists_finset_mulEnergy_le_four_mul_sq_and_max_lowEnergyCard_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ A : Finset ℝ,
      N ≤ #A ∧ 3 ≤ #A ∧ (Eₘ[A] : ℝ) ≤ 4 * (#A : ℝ) ^ 2 ∧
        max (A.maxLowAddEnergyCard : ℝ) (A.maxLowMulEnergyCard : ℝ) ≤
          C * (#A : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C₄, hC₄_pos, hmul_ev⟩ := eventually_maxMulSidonCard_primeProductSet_le
  set C₂ : ℝ := 4 * Real.sqrt 2 / Real.log 2
  have hC₂_pos : 0 < C₂ := by have := Real.log_pos one_lt_two; positivity
  set C : ℝ := 2 * max (6 * C₂) C₄
  refine ⟨C, by positivity, fun N ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (eventually_le_card_primeProductSet.and
    (eventually_maxAddSidonCard_primeProductSet_le.and hmul_ev))
  let n : ℕ := max N (max 3 n₀); let A₀ : Finset ℕ := primeProductSet n
  let A : Finset ℝ := A₀.image (Nat.cast : ℕ → ℝ)
  have hA_card : #A = #A₀ := card_image_of_injective _ Nat.cast_injective
  obtain ⟨hn_card, hadd_ub, hmul_ub⟩ := hn₀ n (le_trans (le_max_right 3 n₀) (le_max_right N _))
  have hNA : N ≤ #A := hA_card ▸ (le_max_left N _).trans hn_card
  have h3A : 3 ≤ #A := hA_card ▸ le_trans (le_trans (le_max_left 3 n₀) (le_max_right N _)) hn_card
  have hA₀_pos : (0 : ℝ) < (#A₀ : ℝ) := by exact_mod_cast (by omega : 0 < #A₀)
  have hEmA : (Eₘ[A] : ℝ) ≤ 4 * (#A : ℝ) ^ 2 := by
    have hbij : Eₘ[A₀] = Eₘ[A] := by
      rw [Finset.mulEnergy_eq_card_filter, Finset.mulEnergy_eq_card_filter]
      exact natCast_quad_bij A₀ (fun q ↦ q.1.1 * q.1.2 = q.2.1 * q.2.2) _
        fun a b c d ↦ by simp only [← Nat.cast_mul, Nat.cast_inj]
    rw [hA_card, ← hbij]; exact_mod_cast mulEnergy_primeProductSet_le n
  have hlog6 : Real.log (#A₀ : ℝ) ≤ 6 * (#A₀ : ℝ) ^ ((1 : ℝ) / 6) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hA₀_pos ((1 : ℝ) / 6))
    rw [Real.log_rpow hA₀_pos] at h1; linarith
  have himg : ∀ {B : Finset ℕ} {x : ℕ}, x ∈ (B : Set ℕ) →
      (x : ℝ) ∈ ((B.image (Nat.cast : ℕ → ℝ) : Finset ℝ) : Set ℝ) :=
    fun hx ↦ mem_coe.mpr (mem_image_of_mem _ (mem_coe.mp hx))
  have hadd_sid : (A.maxAddSidonCard : ℝ) ≤ (A₀.maxAddSidonCard : ℝ) := by
    exact_mod_cast (show A.maxAddSidonCard ≤ A₀.maxAddSidonCard by
      obtain ⟨B', hB'A, hB'Sid, hB'card⟩ := Finset.exists_subset_isAddSidon_card_eq A
      rcases Finset.subset_image_iff.mp hB'A with ⟨B, hBA, rfl⟩
      rw [← hB'card, card_image_of_injective B (Nat.cast_injective (R := ℝ))]
      exact Finset.card_le_maxAddSidonCard hBA fun a ha b hb c hc d hd heq ↦
        (hB'Sid (himg ha) (himg hb) (himg hc) (himg hd) (by exact_mod_cast heq)).imp
          (fun ⟨h1, h2⟩ ↦ ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩))
  have hmul_sid : (A.maxMulSidonCard : ℝ) ≤ (A₀.maxMulSidonCard : ℝ) := by
    exact_mod_cast (show A.maxMulSidonCard ≤ A₀.maxMulSidonCard by
      obtain ⟨B', hB'A, hB'Sid, hB'card⟩ := Finset.exists_subset_isMulSidon_card_eq A
      rcases Finset.subset_image_iff.mp hB'A with ⟨B, hBA, rfl⟩
      rw [← hB'card, card_image_of_injective B (Nat.cast_injective (R := ℝ))]
      exact Finset.card_le_maxMulSidonCard hBA fun a ha b hb c hc d hd heq ↦
        (hB'Sid (himg ha) (himg hb) (himg hc) (himg hd) (by exact_mod_cast heq)).imp
          (fun ⟨h1, h2⟩ ↦ ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩))
  have hrpow : (#A₀ : ℝ) ^ ((1 : ℝ) / 2) * (#A₀ : ℝ) ^ ((1 : ℝ) / 6) =
      (#A₀ : ℝ) ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_add hA₀_pos]; norm_num
  have hlow_add : (A.maxLowAddEnergyCard : ℝ) ≤ C * (#A : ℝ) ^ ((2 : ℝ) / 3) := by
    calc (A.maxLowAddEnergyCard : ℝ) ≤ 2 * (A₀.maxAddSidonCard : ℝ) := by
          linarith [three_fourths_maxLowAddEnergyCard_le_maxAddSidonCard A]
      _ ≤ 2 * (C₂ * (#A₀ : ℝ) ^ ((1 : ℝ) / 2) * (6 * (#A₀ : ℝ) ^ ((1 : ℝ) / 6))) := by
          gcongr; exact hadd_ub.trans (by gcongr)
      _ ≤ 2 * (max (6 * C₂) C₄ * (#A₀ : ℝ) ^ ((2 : ℝ) / 3)) := by
          rw [show C₂ * (#A₀ : ℝ) ^ ((1 : ℝ) / 2) * (6 * (#A₀ : ℝ) ^ ((1 : ℝ) / 6)) =
            6 * C₂ * (#A₀ : ℝ) ^ ((2 : ℝ) / 3) by rw [← hrpow]; ring]
          gcongr; exact le_max_left _ _
      _ = C * (#A : ℝ) ^ ((2 : ℝ) / 3) := by rw [hA_card]; simp only [C]; ring
  have hlow_mul : (A.maxLowMulEnergyCard : ℝ) ≤ C * (#A : ℝ) ^ ((2 : ℝ) / 3) := by
    calc (A.maxLowMulEnergyCard : ℝ) ≤ 2 * (A₀.maxMulSidonCard : ℝ) := by
          linarith [half_maxLowMulEnergyCard_le_maxMulSidonCard A]
      _ ≤ 2 * (max (6 * C₂) C₄ * (#A₀ : ℝ) ^ ((2 : ℝ) / 3)) := by
          gcongr
          exact hmul_ub.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      _ = C * (#A : ℝ) ^ ((2 : ℝ) / 3) := by rw [hA_card]; simp only [C]; ring
  exact ⟨A, hNA, h3A, hEmA, max_le hlow_add hlow_mul⟩

/-! ### 4. Repaired `|A|^{5/8}` Low-Energy Subset Lower Bound for `K > 2` -/

/-- Rudnev–Shkredov–Stevens low-energy subset bound at exponent `11 / 4` over `ℝ`. -/
theorem lowEnergySubsetBound_eleven_fourths : Real.LowEnergySubsetBound ((11 : ℝ) / 4) := by
  rw [Real.lowEnergySubsetBound_iff]
  exact Finset.rudnev_shkredov_stevens_low_energy_subset

/-- Probabilistic extraction of a low-energy subset: for any exponent `2 < β < 3` and threshold
`K > 2`, `Real.LowEnergySubsetBound β` implies `max (t_{+, K}(A), t_{*, K}(A)) ≫ |A|^{2 - β / 2}`.
-/
theorem exists_const_rpow_two_sub_half_le_max_lowEnergyCardWith_of_lowEnergySubsetBound
    {β K : ℝ} (hβ₀ : 2 < β) (hβ₁ : β < 3) (hK : 2 < K)
    (hLE : Real.LowEnergySubsetBound β) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
      c * (#A : ℝ) ^ ((2 : ℝ) - β / 2) ≤
        max (A.maxLowAddEnergyCardWith K : ℝ) (A.maxLowMulEnergyCardWith K : ℝ) := by
  rw [Real.lowEnergySubsetBound_iff] at hLE
  obtain ⟨C₀, _, hRSS⟩ := hLE
  let C : ℝ := max C₀ 1; have hC_ge1 : 1 ≤ C := le_max_right _ _
  have hC₀_le : C₀ ≤ C := le_max_left _ _; have hC_pos : 0 < C := by linarith
  let δ : ℝ := min 1 (K - 2); have hδ_pos : 0 < δ := lt_min one_pos (sub_pos.mpr hK)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _; have hδ_leK : δ ≤ K - 2 := min_le_right _ _
  let α : ℝ := β / 2 - 1; let γ : ℝ := (2 : ℝ) - β / 2
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hαγ : α + γ = 1 := by dsimp [α, γ]; ring
  let c₀ : ℝ := Real.sqrt δ / (1000 * Real.sqrt C)
  let N₀ : ℕ := max 6 (Nat.ceil (max ((25000 * Real.sqrt C / Real.sqrt δ) ^ (1 / γ))
    (max ((60 / δ) ^ (1 / α)) (3000 / δ))))
  have hN₀_ge6 : 6 ≤ N₀ := le_max_left _ _
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  let c : ℝ := min c₀ (1 / (N₀ : ℝ) ^ γ)
  refine ⟨c, lt_min (by positivity) (by positivity), fun A ↦ ?_⟩
  by_cases hA_empty : A = ∅
  · subst hA_empty; simp [Real.zero_rpow (by linarith : (2 : ℝ) - β / 2 ≠ 0)]
  have hAne : A.Nonempty := nonempty_iff_ne_empty.mpr hA_empty
  by_cases hsmall : #A < N₀
  · have h1 : (1 : ℝ) ≤ (A.maxLowAddEnergyCardWith K : ℝ) := by
      exact_mod_cast Finset.one_le_maxLowAddEnergyCardWith (by linarith) hAne
    have hrpow : (#A : ℝ) ^ γ ≤ (N₀ : ℝ) ^ γ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hsmall.le) hγ_pos.le
    have hmul : c * (#A : ℝ) ^ γ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq
          (by have := Real.rpow_pos_of_pos hN₀_pos γ; field_simp))
    exact hmul.trans (h1.trans (le_max_left _ _))
  · push Not at hsmall; set n : ℝ := (#A : ℝ)
    have hn_ge6 : 6 ≤ n := by change (6 : ℝ) ≤ (#A : ℝ); exact_mod_cast hN₀_ge6.trans hsmall
    have hn_pos : 0 < n := by linarith
    have hn_ge1 : 1 ≤ n := by linarith
    have hceil_le : max ((25000 * Real.sqrt C / Real.sqrt δ) ^ (1 / γ))
        (max ((60 / δ) ^ (1 / α)) (3000 / δ)) ≤ n := (Nat.le_ceil _).trans (by
      change ((Nat.ceil _ : ℕ) : ℝ) ≤ (#A : ℝ); exact_mod_cast le_trans (le_max_right 6 _) hsmall)
    set rα : ℝ := n ^ α; set rγ : ℝ := n ^ γ
    have hrγ_pos : 0 < rγ := Real.rpow_pos_of_pos hn_pos _
    have hr_prod : rα * rγ = n := by
      simp only [rα, rγ, ← Real.rpow_add hn_pos, hαγ, Real.rpow_one]
    have hrα_sq : rα ^ 2 = n ^ (β - 2) := by
      simp only [rα, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      congr 1; dsimp [α]; ring
    set p : ℝ := Real.sqrt δ / (100 * Real.sqrt C * rα); have hp₀ : 0 ≤ p := by positivity
    have hsqrt_δ1 : Real.sqrt δ ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt hδ_le1
    have hsqrt_C1 : 1 ≤ Real.sqrt C := Real.sqrt_one ▸ Real.sqrt_le_sqrt hC_ge1
    have hrα_ge1 : 1 ≤ rα := Real.one_le_rpow hn_ge1 hα_pos.le
    have hp₁ : p ≤ 1 := (div_le_div₀ (by norm_num) hsqrt_δ1 (by positivity)
      (by nlinarith : (100 : ℝ) ≤ 100 * Real.sqrt C * rα)).trans (by norm_num)
    have hp_sq : p ^ 2 = δ / (10000 * C * n ^ (β - 2)) := by
      simp only [p, div_pow, mul_pow, Real.sq_sqrt hδ_pos.le, Real.sq_sqrt hC_pos.le, hrα_sq]
      ring
    set m_lb : ℝ := (1 / 10 : ℝ) * p * n; set e_ub : ℝ := δ * m_lb ^ 2
    have hm_eq : m_lb = c₀ * rγ := by simp only [m_lb, c₀, p]; rw [← hr_prod]; field_simp; ring
    have he_eq : e_ub = (δ / 100) * p ^ 2 * n ^ 2 := by simp only [e_ub, m_lb]; ring
    have hpn_ge : 250 ≤ p * n := by
      have hγ_ge : 25000 * Real.sqrt C / Real.sqrt δ ≤ rγ := by
        have hpow := Real.rpow_le_rpow (by positivity) ((le_max_left _ _).trans hceil_le) hγ_pos.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at hpow
      have hmul := mul_le_mul_of_nonneg_left hγ_ge
        (by positivity : 0 ≤ Real.sqrt δ / (100 * Real.sqrt C))
      have hpn_eq : p * n = (Real.sqrt δ / (100 * Real.sqrt C)) * rγ := by
        simp only [p]; rw [← hr_prod]; field_simp
      have hlhs : (Real.sqrt δ / (100 * Real.sqrt C)) *
          (25000 * Real.sqrt C / Real.sqrt δ) = 250 := by field_simp; norm_num
      linarith
    have hp_small : 2 * p ≤ δ / 3000 := by
      have hrα_ge : 60 / δ ≤ rα := by
        have hpow := Real.rpow_le_rpow (by positivity)
          ((le_max_left _ _).trans ((le_max_right _ _).trans hceil_le)) hα_pos.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one] at hpow
      have hp_le : p ≤ 1 / (100 * rα) :=
        div_le_div₀ (by positivity) hsqrt_δ1 (by positivity) (by nlinarith)
      have h100 : 1 / (100 * rα) ≤ δ / 6000 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := (div_le_iff₀ hδ_pos).mp hrα_ge; linarith
      linarith
    have h2_term : ∀ {S : Finset ℝ}, (#S : ℝ) ≤ n →
        (#S : ℝ) * p ^ 2 ≤ (δ / 3000) * p ^ 2 * n ^ 2 := fun {S} hSn ↦ by
      have h2_n := (le_max_right _ _).trans ((le_max_right _ _).trans hceil_le)
      have hn_sq : n ≤ (δ / 3000) * n ^ 2 := by have := (div_le_iff₀ hδ_pos).mp h2_n; nlinarith
      exact (mul_le_mul_of_nonneg_right (hSn.trans hn_sq) (sq_nonneg _)).trans_eq (by ring)
    have h3_term : ∀ {S : Finset ℝ}, (#S : ℝ) ≤ n →
        2 * (#S : ℝ) ^ 2 * p ^ 3 ≤ (δ / 3000) * p ^ 2 * n ^ 2 := fun {S} hSn ↦ by
      calc 2 * (#S : ℝ) ^ 2 * p ^ 3 ≤ 2 * n ^ 2 * p ^ 3 := by gcongr
        _ = (2 * p) * p ^ 2 * n ^ 2 := by ring
        _ ≤ (δ / 3000) * p ^ 2 * n ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp_small (sq_nonneg _))
              (sq_nonneg _)
    have hn4_le : C * n ^ β * p ^ 4 ≤ (δ / 3000) * p ^ 2 * n ^ 2 := by
      have hnβ : n ^ β = n ^ 2 * n ^ (β - 2) := by
        rw [← Real.rpow_natCast n 2, ← Real.rpow_add hn_pos]; congr 1; ring
      have hterm : C * n ^ β * p ^ 2 = (δ / 10000) * n ^ 2 := by
        rw [hnβ, hp_sq]; have := Real.rpow_pos_of_pos hn_pos (β - 2); field_simp
      calc C * n ^ β * p ^ 4 = (C * n ^ β * p ^ 2) * p ^ 2 := by ring
        _ = (δ / 10000) * (p ^ 2 * n ^ 2) := by rw [hterm]; ring
        _ ≤ (δ / 3000) * p ^ 2 * n ^ 2 := by
            linarith [mul_le_mul_of_nonneg_right (by linarith : δ / 10000 ≤ δ / 3000)
              (by positivity : 0 ≤ p ^ 2 * n ^ 2)]
    obtain ⟨A', hA'A, hA'_half, hminE⟩ := hRSS A
    have hminE' := hminE.trans (mul_le_mul_of_nonneg_right hC₀_le (by positivity))
    have hc_le : c * rγ ≤ m_lb :=
      hm_eq ▸ mul_le_mul_of_nonneg_right (min_le_left _ _) hrγ_pos.le
    have he_rhs3 : 3 * ((δ / 3000) * p ^ 2 * n ^ 2) ≤ (1 / 10 : ℝ) * e_ub := by
      rw [he_eq]; linarith [show 0 ≤ p ^ 2 * n ^ 2 by positivity]
    rcases min_le_iff.mp hminE' with hE_add | hE_mul
    · have hS_le : (#A' : ℝ) ≤ n := by
        change (#A' : ℝ) ≤ (#A : ℝ); exact_mod_cast card_le_card hA'A
      have hmarkov : ∑ B ∈ A'.powerset, (#(nonTrivialAddQuadruples B) : ℝ) *
          bernoulliWeight A' B p ≤ (1 / 10 : ℝ) * e_ub := by
        rw [sum_powerset_card_nonTrivialAddQuadruples_mul_bernoulliWeight]
        have hsum := sum_nonTrivialAddQuadruples_rpow_le A' hp₀
        have h4 := (mul_le_mul_of_nonneg_right hE_add (pow_nonneg hp₀ 4)).trans hn4_le
        linarith [h2_term hS_le, h3_term hS_le]
      exact (hc_le.trans (card_le_maxLowAddEnergyCardWith_of_bernoulli K hp₀ hp₁ hA'A
        (by linarith) hpn_ge hδ_pos (by linarith) hmarkov)).trans (le_max_left _ _)
    · let S : Finset ℝ := A'.erase 0; have hSA' : S ⊆ A' := erase_subset 0 A'
      have hS_nat : #A' ≤ #S + 1 := by
        by_cases h0 : (0 : ℝ) ∈ A'
        · have := card_erase_add_one h0; change #S + 1 = #A' at this; omega
        · rw [show S = A' from erase_eq_of_notMem h0]; omega
      have hS_card : n / 3 ≤ (#S : ℝ) := by
        have hreal : (#A' : ℝ) ≤ (#S : ℝ) + 1 := by exact_mod_cast hS_nat
        change (#A : ℝ) / 3 ≤ (#S : ℝ); linarith
      have hS_le : (#S : ℝ) ≤ n := by
        change (#S : ℝ) ≤ (#A : ℝ); exact_mod_cast card_le_card (hSA'.trans hA'A)
      have hES_le : (Eₘ[S] : ℝ) ≤ C * n ^ β :=
        (by exact_mod_cast Finset.mulEnergy_mono hSA' hSA' : (Eₘ[S] : ℝ) ≤ (Eₘ[A'] : ℝ)).trans
          hE_mul
      have hmarkov : ∑ B ∈ S.powerset, (#(nonTrivialMulQuadruples B) : ℝ) *
          bernoulliWeight S B p ≤ (1 / 10 : ℝ) * e_ub := by
        rw [sum_powerset_card_nonTrivialMulQuadruples_mul_bernoulliWeight]
        have hsum := sum_nonTrivialMulQuadruples_rpow_le (notMem_erase 0 A') hp₀
        have h4 := (mul_le_mul_of_nonneg_right hES_le (pow_nonneg hp₀ 4)).trans hn4_le
        linarith [h2_term hS_le, h3_term hS_le]
      exact (hc_le.trans (card_le_maxLowMulEnergyCardWith_of_bernoulli K hp₀ hp₁
        (hSA'.trans hA'A) hS_card hpn_ge hδ_pos (by linarith) hmarkov)).trans (le_max_right _ _)

/-- Low-energy subset lower bound for every threshold `K > 2`: there exists `c > 0` such that
every finite `A : Finset ℝ` satisfies `c * (#A)^{5/8} ≤ max (t_{+, K}(A), t_{*, K}(A))`. -/
theorem exists_const_rpow_five_eighths_le_max_lowEnergyCardWith {K : ℝ} (hK : 2 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
      c * (#A : ℝ) ^ ((5 : ℝ) / 8) ≤
        max (A.maxLowAddEnergyCardWith K : ℝ) (A.maxLowMulEnergyCardWith K : ℝ) := by
  simpa [show (2 : ℝ) - ((11 : ℝ) / 4) / 2 = 5 / 8 by norm_num] using
    exists_const_rpow_two_sub_half_le_max_lowEnergyCardWith_of_lowEnergySubsetBound
      (by norm_num) (by norm_num) hK lowEnergySubsetBound_eleven_fourths

/-- Low-energy subset lower bound at explicit threshold `K = 3`:
`max (t_{+, 3}(A), t_{*, 3}(A)) ≫ |A|^{5/8}` for every finite `A ⊆ ℝ`. -/
theorem exists_const_rpow_five_eighths_le_max_lowEnergyCardWith_three :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
      c * (#A : ℝ) ^ ((5 : ℝ) / 8) ≤
        max (A.maxLowAddEnergyCardWith 3 : ℝ) (A.maxLowMulEnergyCardWith 3 : ℝ) :=
  exists_const_rpow_five_eighths_le_max_lowEnergyCardWith (by norm_num : (2 : ℝ) < 3)

/-- Shakan low-energy subset refinement: for every `K > 2` and `0 < ε < 33 / 52`, one has
`max (t_{+, K}(A), t_{*, K}(A)) ≫ |A|^{33 / 52 - ε}` where `33 / 52 = 5 / 8 + 1 / 104`. -/
theorem exists_const_rpow_thirty_three_fifty_seconds_sub_le_max_lowEnergyCardWith
    {K : ℝ} (hK : 2 < K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < (33 : ℝ) / 52) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
      c * (#A : ℝ) ^ ((33 : ℝ) / 52 - ε) ≤
        max (A.maxLowAddEnergyCardWith K : ℝ) (A.maxLowMulEnergyCardWith K : ℝ) := by
  let ε' : ℝ := min ε ((1 : ℝ) / 16)
  have hε'₀ : 0 < ε' := lt_min hε₀ (by norm_num)
  have hε'₁ : ε' ≤ 1 / 16 := min_le_right _ _
  have hLE : Real.LowEnergySubsetBound ((71 : ℝ) / 26 + 2 * ε') := by
    rw [Real.lowEnergySubsetBound_iff]
    exact Finset.shakan_low_energy_subset (by linarith)
  obtain ⟨c, hc, hbound⟩ :=
    exists_const_rpow_two_sub_half_le_max_lowEnergyCardWith_of_lowEnergySubsetBound
      (β := (71 : ℝ) / 26 + 2 * ε') (by linarith) (by linarith) hK hLE
  refine ⟨c, hc, fun A ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [Real.zero_rpow (by linarith : (33 : ℝ) / 52 - ε ≠ 0)]
  · have hle : (#A : ℝ) ^ ((33 : ℝ) / 52 - ε) ≤
        (#A : ℝ) ^ ((2 : ℝ) - ((71 : ℝ) / 26 + 2 * ε') / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hAne.card_pos)
        (by have : ε' ≤ ε := min_le_left _ _; linarith)
    exact (mul_le_mul_of_nonneg_left hle hc.le).trans (hbound A)

/-! ### 5. Footnote 2 Refutation, Recalls, Standalone Extraction, and Question 3.3 Witness -/

/-- Explicit disproof of Footnote 2 (`#(nonTrivialAddQuadruples B) < #B ^ 2 → E[B] < 2 * #B ^ 2`)
under standard Lean axioms, witnessed by `B = {1, 2, 3}`. -/
theorem not_forall_nonTrivialAddQuadruples_lt_sq_imp_addEnergy_lt :
    ¬ ∀ B : Finset ℝ, #(nonTrivialAddQuadruples B) < #B ^ 2 → E[B] < 2 * #B ^ 2 := by
  intro h
  obtain ⟨_, _, hlt, hge⟩ := card_nonTrivialAddQuadruples_one_two_three
  exact absurd (h {1, 2, 3} hlt) (not_lt_of_ge hge)

/-- Recall of Theorem 3.4: every finite `A ⊆ ℝ` contains a subset `A' ⊆ A`
with `#A' ≥ #A / 2` and `min (E[A'] : ℝ) (Eₘ[A'] : ℝ) ≤ C * (#A : ℝ) ^ ((11 : ℝ) / 4)`. -/
theorem rudnev_shkredov_stevens_low_energy_subset :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ, ∃ A' ⊆ A,
      (#A : ℝ) / 2 ≤ (#A' : ℝ) ∧ min (E[A'] : ℝ) (Eₘ[A'] : ℝ) ≤ C * (#A : ℝ) ^ ((11 : ℝ) / 4) :=
  Finset.rudnev_shkredov_stevens_low_energy_subset

/-- General-`K` square-root low-energy lower bound `\eqref{basic}` for `K ≥ 2` via
Komlós–Sulyok–Szemerédi. -/
theorem exists_const_rpow_half_le_max_lowEnergyCardWith {K : ℝ} (hK : 2 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
      c * (#A : ℝ) ^ ((1 : ℝ) / 2) ≤
        max (A.maxLowAddEnergyCardWith K : ℝ) (A.maxLowMulEnergyCardWith K : ℝ) := by
  obtain ⟨c, hc_pos, hKSS⟩ := Real.komlos_sulyok_szemeredi_addSidon
  refine ⟨c, hc_pos, fun A ↦ (hKSS A).trans ?_⟩
  exact (by exact_mod_cast Finset.maxAddSidonCard_le_maxLowAddEnergyCardWith hK A :
    (A.maxAddSidonCard : ℝ) ≤ (A.maxLowAddEnergyCardWith K : ℝ)).trans (le_max_left _ _)

private lemma addEnergy_le_card_cube (A : Finset ℝ) : (E[A] : ℝ) ≤ (#A : ℝ) ^ 3 := by
  have hnat : E[A] ≤ #A ^ 3 := by
    rw [Finset.addEnergy_eq_card_filter]
    refine (Finset.card_le_card_of_injOn (t := (A ×ˢ A) ×ˢ A) (fun x ↦ (x.1, x.2.1))
      (fun x hx ↦ by
        simp only [mem_coe, mem_filter, mem_product] at hx ⊢; exact ⟨hx.1.1, hx.1.2.1⟩)
      fun ⟨⟨a₁, b₁⟩, c₁, d₁⟩ hx ⟨⟨a₂, b₂⟩, c₂, d₂⟩ hy hEq ↦ by
        simp only [mem_coe, mem_filter, Prod.mk.injEq] at hx hy hEq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hEq
        rw [show d₁ = d₂ by linarith [hx.2, hy.2]]).trans_eq (by simp; ring)
  exact_mod_cast hnat

private lemma bernoulli_sublinear_energy_params {β K C : ℝ}
    (hβ₀ : 2 < β) (hβ₁ : β ≤ 3) (hK : 2 < K) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧
      (∀ A : Finset ℝ, A.Nonempty → #A < 6 → c * (#A : ℝ) ^ ((2 : ℝ) - β / 2) ≤ 1) ∧
      (∀ A : Finset ℝ, 6 ≤ #A →
        (c * (#A : ℝ) ^ ((2 : ℝ) - β / 2) ≤ (A.maxLowAddEnergyCardWith K : ℝ) ∧
          c * (#A : ℝ) ^ ((2 : ℝ) - β / 2) ≤ (A.maxLowMulEnergyCardWith K : ℝ)) ∨
        ∃ p δ : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ 250 ≤ p * (#A : ℝ) ∧ 0 < δ ∧ 2 + δ ≤ K ∧
          c * (#A : ℝ) ^ ((2 : ℝ) - β / 2) ≤ (1 / 10 : ℝ) * p * (#A : ℝ) ∧
          ∀ (S : Finset ℝ) (E_val : ℝ), S ⊆ A → E_val ≤ C * (#A : ℝ) ^ β →
            (#S : ℝ) * p ^ 2 + (2 * (#S : ℝ) ^ 2) * p ^ 3 + E_val * p ^ 4 ≤
              (1 / 10 : ℝ) * (δ * ((1 / 10 : ℝ) * p * (#A : ℝ)) ^ 2)) := by
  let C₁ : ℝ := max C 1; have hC₁_ge1 : 1 ≤ C₁ := le_max_right _ _
  have hC_le : C ≤ C₁ := le_max_left _ _; have hC₁_pos : 0 < C₁ := by linarith
  let δ : ℝ := min 1 (K - 2); have hδ_pos : 0 < δ := lt_min one_pos (sub_pos.mpr hK)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _; have hδ_leK : δ ≤ K - 2 := min_le_right _ _
  let α : ℝ := β / 2 - 1; let γ : ℝ := (2 : ℝ) - β / 2
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hαγ : α + γ = 1 := by dsimp [α, γ]; ring
  let c₀ : ℝ := Real.sqrt δ / (1000 * Real.sqrt C₁)
  let N₀ : ℕ := max 6 (Nat.ceil (max ((25000 * Real.sqrt C₁ / Real.sqrt δ) ^ (1 / γ))
    (max ((60 / δ) ^ (1 / α)) (3000 / δ))))
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  let c : ℝ := min c₀ (1 / (N₀ : ℝ) ^ γ)
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc_pos, fun A _ h6 ↦ ?_, fun A _ ↦ ?_⟩
  · have hrpow : (#A : ℝ) ^ γ ≤ (N₀ : ℝ) ^ γ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : #A ≤ N₀)) hγ_pos.le
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq
        (by have := Real.rpow_pos_of_pos hN₀_pos γ; field_simp))
  · by_cases hsmall : #A < N₀
    · have hAne : A.Nonempty := card_pos.mp (by omega)
      have hrpow : (#A : ℝ) ^ γ ≤ (N₀ : ℝ) ^ γ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hsmall.le) hγ_pos.le
      have hmul : c * (#A : ℝ) ^ γ ≤ 1 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
          ((mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq
            (by have := Real.rpow_pos_of_pos hN₀_pos γ; field_simp))
      have hadd1 : (1 : ℝ) ≤ (A.maxLowAddEnergyCardWith K : ℝ) := by
        exact_mod_cast Finset.one_le_maxLowAddEnergyCardWith (by linarith) hAne
      have hmul1 : (1 : ℝ) ≤ (A.maxLowMulEnergyCardWith K : ℝ) := by
        exact_mod_cast Finset.one_le_maxLowMulEnergyCardWith (by linarith) hAne
      exact Or.inl ⟨hmul.trans hadd1, hmul.trans hmul1⟩
    · push Not at hsmall; set n : ℝ := (#A : ℝ)
      have hn_pos : 0 < n := by change (0 : ℝ) < (#A : ℝ); exact_mod_cast (by omega : 0 < #A)
      have hn_ge1 : 1 ≤ n := by change (1 : ℝ) ≤ (#A : ℝ); exact_mod_cast (by omega : 1 ≤ #A)
      have hceil_le : max ((25000 * Real.sqrt C₁ / Real.sqrt δ) ^ (1 / γ))
          (max ((60 / δ) ^ (1 / α)) (3000 / δ)) ≤ n := (Nat.le_ceil _).trans (by
        change ((Nat.ceil _ : ℕ) : ℝ) ≤ (#A : ℝ); exact_mod_cast le_trans (le_max_right 6 _) hsmall)
      set rα : ℝ := n ^ α; set rγ : ℝ := n ^ γ
      have hrγ_pos : 0 < rγ := Real.rpow_pos_of_pos hn_pos _
      have hr_prod : rα * rγ = n := by
        simp only [rα, rγ, ← Real.rpow_add hn_pos, hαγ, Real.rpow_one]
      have hrα_sq : rα ^ 2 = n ^ (β - 2) := by
        simp only [rα, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        congr 1; dsimp [α]; ring
      set p : ℝ := Real.sqrt δ / (100 * Real.sqrt C₁ * rα); have hp₀ : 0 ≤ p := by positivity
      have hsqrt_δ1 : Real.sqrt δ ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt hδ_le1
      have hsqrt_C1 : 1 ≤ Real.sqrt C₁ := Real.sqrt_one ▸ Real.sqrt_le_sqrt hC₁_ge1
      have hrα_ge1 : 1 ≤ rα := Real.one_le_rpow hn_ge1 hα_pos.le
      have hp₁ : p ≤ 1 := (div_le_div₀ (by norm_num) hsqrt_δ1 (by positivity)
        (by nlinarith : (100 : ℝ) ≤ 100 * Real.sqrt C₁ * rα)).trans (by norm_num)
      have hp_sq : p ^ 2 = δ / (10000 * C₁ * n ^ (β - 2)) := by
        simp only [p, div_pow, mul_pow, Real.sq_sqrt hδ_pos.le, Real.sq_sqrt hC₁_pos.le, hrα_sq]
        ring
      have hpn_ge : 250 ≤ p * n := by
        have hγ_ge : 25000 * Real.sqrt C₁ / Real.sqrt δ ≤ rγ := by
          have hpow := Real.rpow_le_rpow (by positivity)
            ((le_max_left _ _).trans hceil_le) hγ_pos.le
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ_pos.ne',
            Real.rpow_one] at hpow
        have hmul := mul_le_mul_of_nonneg_left hγ_ge
          (by positivity : 0 ≤ Real.sqrt δ / (100 * Real.sqrt C₁))
        have hpn_eq : p * n = (Real.sqrt δ / (100 * Real.sqrt C₁)) * rγ := by
          simp only [p]; rw [← hr_prod]; field_simp
        have hlhs : (Real.sqrt δ / (100 * Real.sqrt C₁)) *
            (25000 * Real.sqrt C₁ / Real.sqrt δ) = 250 := by field_simp; norm_num
        linarith
      have hc_le : c * rγ ≤ (1 / 10 : ℝ) * p * n := by
        have hm_eq : (1 / 10 : ℝ) * p * n = c₀ * rγ := by
          simp only [c₀, p]; rw [← hr_prod]; field_simp; ring
        exact hm_eq ▸ mul_le_mul_of_nonneg_right (min_le_left _ _) hrγ_pos.le
      refine Or.inr ⟨p, δ, hp₀, hp₁, hpn_ge, hδ_pos, by linarith, hc_le, fun S E_val hSA hE ↦ ?_⟩
      have hSn : (#S : ℝ) ≤ n := by
        change (#S : ℝ) ≤ (#A : ℝ); exact_mod_cast card_le_card hSA
      have hp_small : 2 * p ≤ δ / 3000 := by
        have hrα_ge : 60 / δ ≤ rα := by
          have hpow := Real.rpow_le_rpow (by positivity)
            ((le_max_left _ _).trans ((le_max_right _ _).trans hceil_le)) hα_pos.le
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne',
            Real.rpow_one] at hpow
        have hp_le : p ≤ 1 / (100 * rα) :=
          div_le_div₀ (by positivity) hsqrt_δ1 (by positivity) (by nlinarith)
        have h100 : 1 / (100 * rα) ≤ δ / 6000 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have := (div_le_iff₀ hδ_pos).mp hrα_ge; linarith
        linarith
      have h2_term : (#S : ℝ) * p ^ 2 ≤ (δ / 3000) * p ^ 2 * n ^ 2 := by
        have h2_n := (le_max_right _ _).trans ((le_max_right _ _).trans hceil_le)
        have hn_sq : n ≤ (δ / 3000) * n ^ 2 := by have := (div_le_iff₀ hδ_pos).mp h2_n; nlinarith
        exact (mul_le_mul_of_nonneg_right (hSn.trans hn_sq) (sq_nonneg _)).trans_eq (by ring)
      have h3_term : 2 * (#S : ℝ) ^ 2 * p ^ 3 ≤ (δ / 3000) * p ^ 2 * n ^ 2 := by
        calc 2 * (#S : ℝ) ^ 2 * p ^ 3 ≤ 2 * n ^ 2 * p ^ 3 := by gcongr
          _ = (2 * p) * p ^ 2 * n ^ 2 := by ring
          _ ≤ (δ / 3000) * p ^ 2 * n ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp_small (sq_nonneg _))
                (sq_nonneg _)
      have hE_le : E_val ≤ C₁ * n ^ β :=
        hE.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
      have hn4_le : C₁ * n ^ β * p ^ 4 ≤ (δ / 3000) * p ^ 2 * n ^ 2 := by
        have hnβ : n ^ β = n ^ 2 * n ^ (β - 2) := by
          rw [← Real.rpow_natCast n 2, ← Real.rpow_add hn_pos]; congr 1; ring
        have hterm : C₁ * n ^ β * p ^ 2 = (δ / 10000) * n ^ 2 := by
          rw [hnβ, hp_sq]; have := Real.rpow_pos_of_pos hn_pos (β - 2); field_simp
        calc C₁ * n ^ β * p ^ 4 = (C₁ * n ^ β * p ^ 2) * p ^ 2 := by ring
          _ = (δ / 10000) * (p ^ 2 * n ^ 2) := by rw [hterm]; ring
          _ ≤ (δ / 3000) * p ^ 2 * n ^ 2 := by
              linarith [mul_le_mul_of_nonneg_right (by linarith : δ / 10000 ≤ δ / 3000)
                (by positivity : 0 ≤ p ^ 2 * n ^ 2)]
      have h4_term : E_val * p ^ 4 ≤ (δ / 3000) * p ^ 2 * n ^ 2 :=
        (mul_le_mul_of_nonneg_right hE_le (pow_nonneg hp₀ 4)).trans hn4_le
      have he_rhs : 3 * ((δ / 3000) * p ^ 2 * n ^ 2) =
          (1 / 10 : ℝ) * (δ * ((1 / 10 : ℝ) * p * n) ^ 2) := by ring
      linarith

private lemma exists_const_rpow_two_sub_half_le_maxLowAddEnergyCardWith_of_le {β K C : ℝ}
    (hβ₀ : 2 < β) (hβ₁ : β ≤ 3) (hK : 2 < K) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
      (E[A] : ℝ) ≤ C * (#A : ℝ) ^ β →
        c * (#A : ℝ) ^ ((2 : ℝ) - β / 2) ≤ (A.maxLowAddEnergyCardWith K : ℝ) := by
  obtain ⟨c, hc_pos, hlt6, hge6⟩ := bernoulli_sublinear_energy_params hβ₀ hβ₁ hK hC
  refine ⟨c, hc_pos, fun A hEA ↦ ?_⟩
  by_cases hA_empty : A = ∅
  · subst hA_empty; simp [Real.zero_rpow (by linarith : (2 : ℝ) - β / 2 ≠ 0)]
  have hAne : A.Nonempty := nonempty_iff_ne_empty.mpr hA_empty
  by_cases h6 : #A < 6
  · have h1 : (1 : ℝ) ≤ (A.maxLowAddEnergyCardWith K : ℝ) := by
      exact_mod_cast Finset.one_le_maxLowAddEnergyCardWith (by linarith) hAne
    exact (hlt6 A hAne h6).trans h1
  · push Not at h6
    rcases hge6 A h6 with ⟨hadd, _⟩ | ⟨p, δ, hp₀, hp₁, hpn, hδ_pos, hδK, hc_le, hbound⟩
    · exact hadd
    · have hmarkov : ∑ B ∈ A.powerset, (#(nonTrivialAddQuadruples B) : ℝ) *
          bernoulliWeight A B p ≤
            (1 / 10 : ℝ) * (δ * ((1 / 10 : ℝ) * p * (#A : ℝ)) ^ 2) := by
        rw [sum_powerset_card_nonTrivialAddQuadruples_mul_bernoulliWeight]
        exact (sum_nonTrivialAddQuadruples_rpow_le A hp₀).trans
          (hbound A (E[A] : ℝ) Subset.rfl hEA)
      exact hc_le.trans (card_le_maxLowAddEnergyCardWith_of_bernoulli K hp₀ hp₁ Subset.rfl
        (by linarith) hpn hδ_pos hδK hmarkov)

/-- Elementary unconditional square-root additive low-energy lower bound `|A|^{1/2} ≪ t_{+, K}(A)`
for every threshold `K > 2` under standard Lean axioms (without Komlós–Sulyok–Szemerédi). -/
theorem exists_const_rpow_half_le_maxLowAddEnergyCardWith_of_two_lt {K : ℝ} (hK : 2 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
      c * (#A : ℝ) ^ ((1 : ℝ) / 2) ≤ (A.maxLowAddEnergyCardWith K : ℝ) := by
  obtain ⟨c, hc_pos, hbound⟩ := exists_const_rpow_two_sub_half_le_maxLowAddEnergyCardWith_of_le
    (β := 3) (by norm_num) (by norm_num) hK one_pos
  refine ⟨c, hc_pos, fun A ↦ ?_⟩
  have hle : (#A : ℝ) ^ ((1 : ℝ) / 2) ≤ (#A : ℝ) ^ ((2 : ℝ) - (3 : ℝ) / 2) := by norm_num
  exact (mul_le_mul_of_nonneg_left hle hc_pos.le).trans
    (hbound A (by simpa using addEnergy_le_card_cube A))

/-- Standalone additive low-energy subset extraction theorem: for any `2 < β < 3`, `K > 2`, and
`C > 0`, every finite `A ⊆ ℝ` with `E[A] ≤ C * (#A)^β` satisfies `t_{+, K}(A) ≫ (#A)^{2 - β/2}`.
-/
theorem exists_const_rpow_two_sub_half_le_maxLowAddEnergyCardWith {β K C : ℝ}
    (hβ₀ : 2 < β) (hβ₁ : β < 3) (hK : 2 < K) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
      (E[A] : ℝ) ≤ C * (#A : ℝ) ^ β →
        c * (#A : ℝ) ^ ((2 : ℝ) - β / 2) ≤ (A.maxLowAddEnergyCardWith K : ℝ) :=
  exists_const_rpow_two_sub_half_le_maxLowAddEnergyCardWith_of_le hβ₀ hβ₁.le hK hC

/-- Standalone multiplicative low-energy subset extraction theorem: for any `2 < β < 3`, `K > 2`,
and `C > 0`, every finite `A ⊆ ℝ` with `Eₘ[A] ≤ C * (#A)^β` satisfies
`t_{*, K}(A) ≫ (#A)^{2 - β/2}`. -/
theorem exists_const_rpow_two_sub_half_le_maxLowMulEnergyCardWith {β K C : ℝ}
    (hβ₀ : 2 < β) (hβ₁ : β < 3) (hK : 2 < K) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
      (Eₘ[A] : ℝ) ≤ C * (#A : ℝ) ^ β →
        c * (#A : ℝ) ^ ((2 : ℝ) - β / 2) ≤ (A.maxLowMulEnergyCardWith K : ℝ) := by
  obtain ⟨c, hc_pos, hlt6, hge6⟩ := bernoulli_sublinear_energy_params hβ₀ hβ₁.le hK hC
  refine ⟨c, hc_pos, fun A hEA ↦ ?_⟩
  by_cases hA_empty : A = ∅
  · subst hA_empty; simp [Real.zero_rpow (by linarith : (2 : ℝ) - β / 2 ≠ 0)]
  have hAne : A.Nonempty := nonempty_iff_ne_empty.mpr hA_empty
  by_cases h6 : #A < 6
  · have h1 : (1 : ℝ) ≤ (A.maxLowMulEnergyCardWith K : ℝ) := by
      exact_mod_cast Finset.one_le_maxLowMulEnergyCardWith (by linarith) hAne
    exact (hlt6 A hAne h6).trans h1
  · push Not at h6
    rcases hge6 A h6 with ⟨_, hmul⟩ | ⟨p, δ, hp₀, hp₁, hpn, hδ_pos, hδK, hc_le, hbound⟩
    · exact hmul
    · let S : Finset ℝ := A.erase 0
      have hSA : S ⊆ A := erase_subset 0 A
      have hS_nat : #A ≤ #S + 1 := by
        by_cases h0 : (0 : ℝ) ∈ A
        · have := card_erase_add_one h0; change #S + 1 = #A at this; omega
        · rw [show S = A from erase_eq_of_notMem h0]; omega
      have hS_card : (#A : ℝ) / 3 ≤ (#S : ℝ) := by
        have h1 : (#A : ℝ) ≤ (#S : ℝ) + 1 := by exact_mod_cast hS_nat
        have h2 : (6 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast h6
        linarith
      have hES : (Eₘ[S] : ℝ) ≤ C * (#A : ℝ) ^ β :=
        (by exact_mod_cast Finset.mulEnergy_mono hSA hSA : (Eₘ[S] : ℝ) ≤ (Eₘ[A] : ℝ)).trans hEA
      have hmarkov : ∑ B ∈ S.powerset, (#(nonTrivialMulQuadruples B) : ℝ) *
          bernoulliWeight S B p ≤ (1 / 10 : ℝ) * (δ * ((1 / 10 : ℝ) * p * (#A : ℝ)) ^ 2) := by
        rw [sum_powerset_card_nonTrivialMulQuadruples_mul_bernoulliWeight]
        exact (sum_nonTrivialMulQuadruples_rpow_le (notMem_erase 0 A) hp₀).trans
          (hbound S (Eₘ[S] : ℝ) hSA hES)
      exact hc_le.trans (card_le_maxLowMulEnergyCardWith_of_bernoulli K hp₀ hp₁ hSA
        hS_card hpn hδ_pos hδK hmarkov)

/-- Additive low-energy subset extraction at exponent `11 / 4`: for any `K > 2` and `C > 0`,
`E[A] ≤ C * (#A)^{11/4}` implies `t_{+, K}(A) ≫ (#A)^{5/8}`. -/
theorem exists_const_rpow_five_eighths_le_maxLowAddEnergyCardWith_of_addEnergy {K C : ℝ}
    (hK : 2 < K) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
      (E[A] : ℝ) ≤ C * (#A : ℝ) ^ ((11 : ℝ) / 4) →
        c * (#A : ℝ) ^ ((5 : ℝ) / 8) ≤ (A.maxLowAddEnergyCardWith K : ℝ) := by
  simpa [show (2 : ℝ) - ((11 : ℝ) / 4) / 2 = 5 / 8 by norm_num] using
    exists_const_rpow_two_sub_half_le_maxLowAddEnergyCardWith
      (β := (11 : ℝ) / 4) (by norm_num) (by norm_num) hK hC

/-- Multiplicative low-energy subset extraction at exponent `11 / 4`: for any `K > 2` and `C > 0`,
`Eₘ[A] ≤ C * (#A)^{11/4}` implies `t_{*, K}(A) ≫ (#A)^{5/8}`. -/
theorem exists_const_rpow_five_eighths_le_maxLowMulEnergyCardWith_of_mulEnergy {K C : ℝ}
    (hK : 2 < K) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
      (Eₘ[A] : ℝ) ≤ C * (#A : ℝ) ^ ((11 : ℝ) / 4) →
        c * (#A : ℝ) ^ ((5 : ℝ) / 8) ≤ (A.maxLowMulEnergyCardWith K : ℝ) := by
  simpa [show (2 : ℝ) - ((11 : ℝ) / 4) / 2 = 5 / 8 by norm_num] using
    exists_const_rpow_two_sub_half_le_maxLowMulEnergyCardWith
      (β := (11 : ℝ) / 4) (by norm_num) (by norm_num) hK hC

private lemma two_le_maxLowAddEnergyCardWith_of_two_le {K : ℝ} (hK : 2 < K)
    {A : Finset ℝ} (hA : 2 ≤ #A) : 2 ≤ A.maxLowAddEnergyCardWith K := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq hA
  have hQ_empty : nonTrivialAddQuadruples B = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro q hq
    rcases mem_nonTrivialAddQuadruples.mp hq with ⟨h1, h2, h3, h4, heq, hnt⟩
    have h3le := three_le_card_support_of_nonTrivialAddQuadruple heq hnt
    have hsub : ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset ℝ) ⊆ B :=
      insert_subset_iff.mpr ⟨h1, insert_subset_iff.mpr
        ⟨h2, insert_subset_iff.mpr ⟨h3, singleton_subset_iff.mpr h4⟩⟩⟩
    have hle2 := (card_le_card hsub).trans_eq hB
    omega
  have hE_eq := addEnergy_add_card_eq_two_mul_card_sq_add_card_nonTrivialAddQuadruples B
  rw [hB, hQ_empty, card_empty] at hE_eq
  have hE6 : (E[B] : ℝ) = 6 := by exact_mod_cast (by omega : E[B] = 6)
  have hB_real : (#B : ℝ) = 2 := by exact_mod_cast hB
  have hEB : (E[B] : ℝ) < K * (#B : ℝ) ^ 2 := by rw [hE6, hB_real]; linarith
  exact hB ▸ Finset.card_le_maxLowAddEnergyCardWith hBA hEB

/-- Literal constant-1 Question 3.3 positive witness for every threshold
`K > 2`: there exists `κ > 0` such that `(#A : ℝ) ^ κ ≤ max (t_{+, K}(A), t_{*, K}(A))`
for all finite `A : Finset ℝ`. -/
theorem exists_pos_forall_finset_rpow_le_max_lowEnergyCardWith {K : ℝ} (hK : 2 < K) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ A : Finset ℝ,
      (#A : ℝ) ^ κ ≤ max (A.maxLowAddEnergyCardWith K : ℝ) (A.maxLowMulEnergyCardWith K : ℝ) := by
  obtain ⟨c, hc_pos, hbound⟩ := exists_const_rpow_five_eighths_le_max_lowEnergyCardWith hK
  let M : ℝ := max 2 ((1 / c) ^ ((16 : ℝ) / 5))
  have hM_pos : 0 < M := by positivity
  have hM_ge2 : 2 ≤ M := le_max_left _ _
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let κ : ℝ := min ((5 : ℝ) / 16) (Real.log 2 / Real.log M)
  have hκ_pos : 0 < κ := lt_min (by norm_num) (div_pos hlog2_pos hlogM_pos)
  refine ⟨κ, hκ_pos, fun A ↦ ?_⟩
  rcases Nat.lt_trichotomy #A 1 with h0 | h1 | h2
  · have hA0 : #A = 0 := by omega
    rw [hA0, Nat.cast_zero, Real.zero_rpow hκ_pos.ne']
    exact le_max_of_le_left (Nat.cast_nonneg _)
  · rw [h1, Nat.cast_one, Real.one_rpow]
    have hAne : A.Nonempty := card_pos.mp (by omega)
    have h1_le : (1 : ℝ) ≤ (A.maxLowAddEnergyCardWith K : ℝ) := by
      exact_mod_cast Finset.one_le_maxLowAddEnergyCardWith (by linarith) hAne
    exact h1_le.trans (le_max_left _ _)
  · have hA2 : 2 ≤ #A := h2
    by_cases hAM : (#A : ℝ) ≤ M
    · have h2_le : (2 : ℝ) ≤ (A.maxLowAddEnergyCardWith K : ℝ) := by
        exact_mod_cast two_le_maxLowAddEnergyCardWith_of_two_le hK hA2
      have hrpow1 : (#A : ℝ) ^ κ ≤ M ^ κ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hAM hκ_pos.le
      have hrpow2 : M ^ κ ≤ M ^ (Real.log 2 / Real.log M) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (min_le_right _ _)
      have hrpow3 : M ^ (Real.log 2 / Real.log M) = 2 := by
        rw [Real.rpow_def_of_pos hM_pos, mul_div_cancel₀ _ hlogM_pos.ne',
          Real.exp_log (by norm_num)]
      exact (hrpow1.trans (hrpow2.trans_eq hrpow3)).trans (h2_le.trans (le_max_left _ _))
    · push Not at hAM
      set n : ℝ := (#A : ℝ)
      have hn_ge1 : 1 ≤ n := by linarith
      have hrpow1 : n ^ κ ≤ n ^ ((5 : ℝ) / 16) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (min_le_left _ _)
      have hcinv : 1 / c ≤ n ^ ((5 : ℝ) / 16) := by
        have hbase : (1 / c) ^ ((16 : ℝ) / 5) ≤ n := (le_max_right _ _).trans hAM.le
        have hpow := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 5 / 16)
        rwa [← Real.rpow_mul (by positivity), show ((16 : ℝ) / 5) * (5 / 16) = 1 by norm_num,
          Real.rpow_one] at hpow
      have h1_le : 1 ≤ c * n ^ ((5 : ℝ) / 16) := by
        have := mul_le_mul_of_nonneg_left hcinv hc_pos.le
        rwa [mul_one_div_cancel hc_pos.ne'] at this
      have hrpow2 : n ^ ((5 : ℝ) / 16) ≤ c * n ^ ((5 : ℝ) / 8) := by
        calc n ^ ((5 : ℝ) / 16) = 1 * n ^ ((5 : ℝ) / 16) := (one_mul _).symm
          _ ≤ (c * n ^ ((5 : ℝ) / 16)) * n ^ ((5 : ℝ) / 16) :=
              mul_le_mul_of_nonneg_right h1_le (by positivity)
          _ = c * (n ^ ((5 : ℝ) / 16) * n ^ ((5 : ℝ) / 16)) := by ring
          _ = c * n ^ ((5 : ℝ) / 8) := by
              rw [← Real.rpow_add (by linarith)]; norm_num
      exact (hrpow1.trans hrpow2).trans (hbound A)

end Papers.arxiv_2103_13066
