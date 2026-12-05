module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos A. Astudillo, Ekram Hossain, Nelson
   L. S. da Fonseca, "Random Access Based on Maximum Average Distance Code for Massive MTC in
   Cellular IoT Networks", arXiv:2105.12871 (v1), https://arxiv.org/abs/2105.12871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_12871.ExpectedValidCodewords

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Performance Comparison Between OptCeRA and CeRA

This module formalizes the analytical performance comparisons and LTE-M / NOMA numerical witness
in Sections IV and V of Astudillo, Hossain, and da Fonseca, *"Random Access Based on Maximum
Average Distance Code for Massive MTC in Cellular IoT Networks"* (`arXiv:2105.12871v1`):

1. **Expected inferred valid codewords** (`optCeRACode_nonempty_of_mul_eq_sq`,
   `optCeRA_lt_cera_expectedValidCodewords`, `optCeRA_le_cera_expectedValidCodewords`): for equal
   codebook size `M = q * k = a ^ 2` (`2 ≤ a < q`), `(2, q, k)`-OptCeRA satisfies
   `𝔼[V_OptCeRA] ≤ 𝔼[V_CeRA]` for all device counts `K`, with strict inequality `<` whenever
   `2 ≤ K`.
2. **Resource allocation and RA success probabilities** (`optCeRA_le_cera_resourceAllocProb`,
   `optCeRA_lt_cera_resourceAllocProb`, `optCeRA_le_cera_raSuccessProb`,
   `optCeRA_eq_cera_raSuccessProb_of_le`, `optCeRA_lt_cera_raSuccessProb`): OptCeRA weakly
   dominates CeRA in `P_alloc` and `P_S` for all `R ≥ 0`, agrees with CeRA in `P_S` when
   `𝔼[V_CeRA] ≤ R` (`P_alloc = 1`), and strictly outperforms CeRA in both `P_alloc` and `P_S`
   in the resource-constrained regime `0 < R < 𝔼[V_CeRA]`.
3. **Expected grant utilization and LTE-M / NOMA witness** (`optCeRA_gt_cera_expectedGrantUtil`,
   `optCeRA_ge_cera_expectedGrantUtil`, `section_five_lte_m_noma_witness`): OptCeRA achieves
   strictly higher expected grant utilization `𝔼[η]` for all `2 ≤ K` and all resource budgets
   (including when `P_alloc = 1`), verified concretely on the LTE-M / NOMA configuration `q = 64`,
   `n = 2`, `k = 4`, `a = 16`, `M = 256`, `K = 20`, `R ∈ {96, 100}`.

## Main declarations

- `Papers.arxiv_2105_12871.optCeRACode_nonempty_of_mul_eq_sq`,
  `Papers.arxiv_2105_12871.optCeRA_lt_cera_expectedValidCodewords`,
  `Papers.arxiv_2105_12871.optCeRA_le_cera_expectedValidCodewords`.
- `Papers.arxiv_2105_12871.optCeRA_le_cera_resourceAllocProb`,
  `Papers.arxiv_2105_12871.optCeRA_lt_cera_resourceAllocProb`,
  `Papers.arxiv_2105_12871.optCeRA_le_cera_raSuccessProb`,
  `Papers.arxiv_2105_12871.optCeRA_eq_cera_raSuccessProb_of_le`,
  `Papers.arxiv_2105_12871.optCeRA_lt_cera_raSuccessProb`.
- `Papers.arxiv_2105_12871.optCeRA_gt_cera_expectedGrantUtil`,
  `Papers.arxiv_2105_12871.optCeRA_ge_cera_expectedGrantUtil`,
  `Papers.arxiv_2105_12871.section_five_lte_m_noma_witness`.

## Source correspondence

- Sections IV–V (Practical considerations, numerical results, and Figure 2):
  `optCeRA_lt_cera_expectedValidCodewords`, `optCeRA_le_cera_expectedValidCodewords`,
  `optCeRA_le_cera_resourceAllocProb`, `optCeRA_lt_cera_resourceAllocProb`,
  `optCeRA_le_cera_raSuccessProb`, `optCeRA_eq_cera_raSuccessProb_of_le`,
  `optCeRA_lt_cera_raSuccessProb`, `optCeRA_gt_cera_expectedGrantUtil`,
  `optCeRA_ge_cera_expectedGrantUtil`, `section_five_lte_m_noma_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2105_12871

open Finset

/-! ### Analytical comparison and LTE-M / NOMA numerical witness -/

section AnalyticalComparison

/-- Nonemptiness of `optCeRACode 2 q k _` under equal-size parameterization `q * k = a ^ 2` with
`2 ≤ a < q`. -/
theorem optCeRACode_nonempty_of_mul_eq_sq {q a k : ℕ} (ha : 2 ≤ a) (haq : a < q)
    (hM : q * k = a ^ 2) :
    (optCeRACode 2 q k (by omega)).Nonempty := by
  have hk1 : 1 ≤ k := Nat.pos_of_mul_pos_left (hM ▸ Nat.pow_pos (by omega))
  have hk2 : k ≤ q ^ (2 - 1) := by
    have hlt : q * k < q * q := by rw [hM, sq]; exact Nat.mul_self_lt_mul_self haq
    simpa using Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hlt)
  exact optCeRACode_nonempty (by omega) (by omega) hk1 hk2

private lemma sub_pow_eq_sub_mul_sum (b c : ℝ) (K : ℕ) :
    b ^ K - c ^ K = (b - c) * ∑ j ∈ Finset.range K, b ^ j * c ^ (K - 1 - j) := by
  induction K with
  | zero => simp
  | @succ K ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsplit : b ^ (K + 1) - c ^ (K + 1) = c * (b ^ K - c ^ K) + (b - c) * b ^ K := by ring
    have hterm : ∀ j ∈ Finset.range K, c * (b ^ j * c ^ (K - 1 - j)) = b ^ j * c ^ (K - j) := by
      intro j hj; have hjK : j < K := Finset.mem_range.mp hj
      have hpow : c ^ (K - j) = c * c ^ (K - 1 - j) := by rw [← pow_succ']; congr 1; omega
      rw [hpow]; ring
    rw [hsplit, ih, mul_left_comm c (b - c), Finset.mul_sum, Finset.sum_congr rfl hterm, ← mul_add]

/-- **Strict reduction in expected inferred valid codewords**: for equal codebook size
`M = q * k = a ^ 2` with `2 ≤ a < q` and `2 ≤ K` contending devices, `(2, q, k)`-OptCeRA infers
strictly fewer expected valid codewords than sub-alphabet `(2, a)`-CeRA. -/
theorem optCeRA_lt_cera_expectedValidCodewords {q a k K : ℕ} (ha : 2 ≤ a) (haq : a < q)
    (hM : q * k = a ^ 2) (hK : 2 ≤ K) :
    let hC_opt := optCeRACode_nonempty_of_mul_eq_sq ha haq hM
    let hC_cera := ceraCode_nonempty (by omega) haq.le
    expectedValidCodewords K (optCeRACode 2 q k (by omega)) hC_opt <
      expectedValidCodewords K (ceraCode 2 a q haq.le) hC_cera := by
  intro hC_opt hC_cera
  have hq : 0 < q := by omega
  have ha0 : 0 < a := by omega
  have hk1 : 1 ≤ k := Nat.pos_of_mul_pos_left (hM ▸ Nat.pow_pos ha0)
  have hk2 : k ≤ q :=
    Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (by rw [hM, sq]; exact Nat.mul_self_lt_mul_self haq))
  rw [expectedValidCodewords_optCeRA K hq hk1 hk2, expectedValidCodewords_cera K ha0 haq.le]
  have haR : (2 : ℝ) ≤ a := mod_cast ha
  have hqR : (a : ℝ) < q := mod_cast haq
  have ha_pos : (0 : ℝ) < a := by linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have hk_ge : (1 : ℝ) ≤ k := mod_cast hk1
  have hMR : (q : ℝ) * (k : ℝ) = (a : ℝ) ^ 2 := mod_cast hM
  let x : ℝ := (a : ℝ)⁻¹; let y : ℝ := (q : ℝ)⁻¹; let s : ℝ := 1 - x; let t : ℝ := 1 - y
  let u : ℝ := s ^ 2; let v : ℝ := 1 - 2 * y + ((q : ℝ) * (k : ℝ))⁻¹
  have hyx : y < x := inv_strictAnti₀ ha_pos hqR
  have hxy_pos : 0 < x - y := sub_pos.mpr hyx
  have hs_pos : 0 < s := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have hs_lt_one : s < 1 := sub_lt_self 1 (inv_pos.mpr ha_pos)
  have hu_pos : 0 < u := sq_pos_of_pos hs_pos
  have hu_lt_s : u < s := by simpa [u, sq] using mul_lt_mul_of_pos_left hs_lt_one hs_pos
  have hqk_inv : ((q : ℝ) * (k : ℝ))⁻¹ = x ^ 2 := by rw [hMR]; ring
  have hv_sub_u : v - u = 2 * (x - y) := by dsimp only [v, u, s]; rw [hqk_inv]; ring
  have ht_sub_s : t - s = x - y := by dsimp only [t, s]; ring
  have hv_pos : 0 < v := by linarith [hu_pos, hxy_pos, hv_sub_u]
  have hv_le_t : v ≤ t := by
    dsimp only [v, t]; linarith [inv_anti₀ hq_pos (le_mul_of_one_le_right hq_pos.le hk_ge)]
  have hsum_lt :
      (∑ j ∈ Finset.range K, v ^ j * u ^ (K - 1 - j)) <
        ∑ j ∈ Finset.range K, t ^ j * s ^ (K - 1 - j) := by
    refine Finset.sum_lt_sum (fun j _ ↦ mul_le_mul (pow_le_pow_left₀ hv_pos.le hv_le_t j)
      (pow_le_pow_left₀ hu_pos.le hu_lt_s.le (K - 1 - j))
      (pow_nonneg hu_pos.le _) (pow_nonneg (hv_pos.le.trans hv_le_t) _))
      ⟨0, Finset.mem_range.mpr (by omega), by
        simp only [pow_zero, one_mul, Nat.sub_zero]
        exact pow_lt_pow_left₀ hu_lt_s hu_pos.le (by omega)⟩
  have hpow_lt : v ^ K - u ^ K < 2 * (t ^ K - s ^ K) := by
    rw [sub_pow_eq_sub_mul_sum v u K, sub_pow_eq_sub_mul_sum t s K, hv_sub_u, ht_sub_s]
    linarith [mul_lt_mul_of_pos_left hsum_lt (by linarith : 0 < 2 * (x - y))]
  have hu_pow : u ^ K = (s ^ K) ^ 2 := by dsimp only [u]; rw [← pow_mul, mul_comm 2 K, pow_mul]
  have hinner_lt : 1 - (2 * t ^ K - v ^ K) < (1 - s ^ K) ^ 2 := by
    rw [(by rw [hu_pow]; ring : (1 - s ^ K) ^ 2 = 1 - (2 * s ^ K - u ^ K))]; linarith
  rw [hMR]
  simpa only [s, t, v, x, y, hMR] using mul_lt_mul_of_pos_left hinner_lt (sq_pos_of_pos ha_pos)

/-- Weak inequality `𝔼[V_OptCeRA] ≤ 𝔼[V_CeRA]` across all device counts `K : ℕ` (with equality
for `K ≤ 1` and strict inequality for `K ≥ 2`). -/
theorem optCeRA_le_cera_expectedValidCodewords {q a k : ℕ} (ha : 2 ≤ a) (haq : a < q)
    (hM : q * k = a ^ 2) (K : ℕ) :
    let hC_opt := optCeRACode_nonempty_of_mul_eq_sq ha haq hM
    let hC_cera := ceraCode_nonempty (by omega) haq.le
    expectedValidCodewords K (optCeRACode 2 q k (by omega)) hC_opt ≤
      expectedValidCodewords K (ceraCode 2 a q haq.le) hC_cera := by
  intro hC_opt hC_cera
  rcases Nat.lt_trichotomy K 1 with h0 | rfl | h2
  · obtain rfl : K = 0 := by omega
    have hq : 0 < q := by omega
    have ha0 : 0 < a := by omega
    have hk1 : 1 ≤ k := Nat.pos_of_mul_pos_left (hM ▸ Nat.pow_pos ha0)
    have hk2 : k ≤ q :=
      Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (by rw [hM, sq]; exact Nat.mul_self_lt_mul_self haq))
    rw [expectedValidCodewords_optCeRA 0 hq hk1 hk2, expectedValidCodewords_cera 0 ha0 haq.le]
    norm_num
  · have hq : 0 < q := by omega
    have ha0 : 0 < a := by omega
    have hk1 : 1 ≤ k := Nat.pos_of_mul_pos_left (hM ▸ Nat.pow_pos ha0)
    have hk2 : k ≤ q :=
      Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (by rw [hM, sq]; exact Nat.mul_self_lt_mul_self haq))
    rw [expectedValidCodewords_optCeRA 1 hq hk1 hk2, expectedValidCodewords_cera 1 ha0 haq.le]
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha0R : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha0.ne'
    simp only [pow_one]
    have hopt1 : (q : ℝ) * (k : ℝ) *
        (1 - (2 * (1 - (q : ℝ)⁻¹) - (1 - 2 * (q : ℝ)⁻¹ + ((q : ℝ) * (k : ℝ))⁻¹))) = 1 := by
      field_simp; ring
    have hcera1 : (a : ℝ) ^ 2 * (1 - (1 - (a : ℝ)⁻¹)) ^ 2 = 1 := by
      field_simp; ring
    rw [hopt1, hcera1]
  · exact (optCeRA_lt_cera_expectedValidCodewords ha haq hM h2).le

private lemma resourceAllocProb_anti_of_pos {R v₁ v₂ : ℝ} (hR : 0 ≤ R) (hv₁ : 0 < v₁)
    (hle : v₁ ≤ v₂) :
    resourceAllocProb R v₂ ≤ resourceAllocProb R v₁ := by
  rw [resourceAllocProb_def, resourceAllocProb_def]; split_ifs with h2 h1 h1'
  · exact div_le_div_of_nonneg_left hR hv₁ hle
  · exact (div_le_one (lt_of_le_of_lt hR h2)).mpr h2.le
  · exact absurd (lt_of_lt_of_le h1' hle) h2
  · exact le_rfl

private lemma resourceAllocProb_strictAnti_of_pos {R v₁ v₂ : ℝ} (hR : 0 < R) (hv₁ : 0 < v₁)
    (hlt : v₁ < v₂) (hRv₂ : R < v₂) :
    resourceAllocProb R v₂ < resourceAllocProb R v₁ := by
  rw [resourceAllocProb_def, resourceAllocProb_def]; simp only [hRv₂, ↓reduceIte]; split_ifs with h1
  · exact div_lt_div_of_pos_left hR hv₁ hlt
  · exact (div_lt_one (lt_trans hR hRv₂)).mpr hRv₂

/-- Weak dominance in resource allocation probability `P_alloc` for `(2, q, k)`-OptCeRA over
equal-size `(2, a)`-CeRA whenever `0 ≤ R`. -/
theorem optCeRA_le_cera_resourceAllocProb {q a k K : ℕ} (ha : 2 ≤ a) (haq : a < q)
    (hM : q * k = a ^ 2) (hK : 2 ≤ K) {R : ℝ} (hR : 0 ≤ R) :
    let hC_opt := optCeRACode_nonempty_of_mul_eq_sq ha haq hM
    let hC_cera := ceraCode_nonempty (by omega) haq.le
    resourceAllocProb R (expectedValidCodewords K (ceraCode 2 a q haq.le) hC_cera) ≤
      resourceAllocProb R (expectedValidCodewords K (optCeRACode 2 q k (by omega)) hC_opt) := by
  intro hC_opt hC_cera
  exact resourceAllocProb_anti_of_pos hR
    (lt_of_lt_of_le zero_lt_one (one_le_expectedValidCodewords (by omega) _ hC_opt))
    (optCeRA_lt_cera_expectedValidCodewords ha haq hM hK).le

/-- Strict improvement in resource allocation probability `P_alloc` for `(2, q, k)`-OptCeRA over
equal-size `(2, a)`-CeRA in the resource-constrained regime `0 < R < 𝔼[V_CeRA]`. -/
theorem optCeRA_lt_cera_resourceAllocProb {q a k K : ℕ} (ha : 2 ≤ a) (haq : a < q)
    (hM : q * k = a ^ 2) (hK : 2 ≤ K) {R : ℝ} (hR : 0 < R)
    (hVR : R < expectedValidCodewords K (ceraCode 2 a q haq.le)
      (ceraCode_nonempty (by omega) haq.le)) :
    let hC_opt := optCeRACode_nonempty_of_mul_eq_sq ha haq hM
    let hC_cera := ceraCode_nonempty (by omega) haq.le
    resourceAllocProb R (expectedValidCodewords K (ceraCode 2 a q haq.le) hC_cera) <
      resourceAllocProb R (expectedValidCodewords K (optCeRACode 2 q k (by omega)) hC_opt) := by
  intro hC_opt hC_cera
  exact resourceAllocProb_strictAnti_of_pos hR
    (lt_of_lt_of_le zero_lt_one (one_le_expectedValidCodewords (by omega) _ hC_opt))
    (optCeRA_lt_cera_expectedValidCodewords ha haq hM hK) hVR

private lemma card_optCeRA_eq_cera {q a k : ℕ} (ha : 2 ≤ a) (haq : a < q) (hM : q * k = a ^ 2) :
    (optCeRACode 2 q k (by omega)).card = (ceraCode 2 a q haq.le).card := by
  have hk2 : k ≤ q ^ (2 - 1) := by
    have hlt : q * k < q * q := by rw [hM, sq]; exact Nat.mul_self_lt_mul_self haq
    simpa using Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hlt)
  rw [card_optCeRACode (by decide) (by omega) hk2, card_ceraCode, hM]

private lemma four_le_card_ceraCode {a q : ℕ} (ha : 2 ≤ a) (haq : a ≤ q) :
    4 ≤ (ceraCode 2 a q haq).card := by
  rw [card_ceraCode]; have h2 : 2 ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left ha 2; omega

/-- Weak dominance in RA success probability `P_S = P_N * P_alloc` for `(2, q, k)`-OptCeRA over
equal-size `(2, a)`-CeRA whenever `0 ≤ R`. -/
theorem optCeRA_le_cera_raSuccessProb {q a k K : ℕ} (ha : 2 ≤ a) (haq : a < q)
    (hM : q * k = a ^ 2) (hK : 2 ≤ K) {R : ℝ} (hR : 0 ≤ R) :
    let hC_opt := optCeRACode_nonempty_of_mul_eq_sq ha haq hM
    let hC_cera := ceraCode_nonempty (by omega) haq.le
    let C_opt := optCeRACode 2 q k (by omega); let C_cera := ceraCode 2 a q haq.le
    raSuccessProb K C_cera.card R (expectedValidCodewords K C_cera hC_cera) ≤
      raSuccessProb K C_opt.card R (expectedValidCodewords K C_opt hC_opt) := by
  intro hC_opt hC_cera C_opt C_cera
  rw [raSuccessProb_def, raSuccessProb_def, card_optCeRA_eq_cera ha haq hM]
  exact mul_le_mul_of_nonneg_left
    (optCeRA_le_cera_resourceAllocProb ha haq hM hK hR) (nonCollisionProb_nonneg K C_cera.card)

/-- Equality of RA success probability `P_S` between `(2, q, k)`-OptCeRA and equal-size
`(2, a)`-CeRA in the resource-sufficient regime `𝔼[V_CeRA] ≤ R` where `P_alloc = 1` for both. -/
theorem optCeRA_eq_cera_raSuccessProb_of_le {q a k K : ℕ} (ha : 2 ≤ a) (haq : a < q)
    (hM : q * k = a ^ 2) (hK : 2 ≤ K) {R : ℝ}
    (hRV : expectedValidCodewords K (ceraCode 2 a q haq.le)
      (ceraCode_nonempty (by omega) haq.le) ≤ R) :
    let hC_opt := optCeRACode_nonempty_of_mul_eq_sq ha haq hM
    let hC_cera := ceraCode_nonempty (by omega) haq.le
    let C_opt := optCeRACode 2 q k (by omega); let C_cera := ceraCode 2 a q haq.le
    raSuccessProb K C_cera.card R (expectedValidCodewords K C_cera hC_cera) =
      raSuccessProb K C_opt.card R (expectedValidCodewords K C_opt hC_opt) := by
  intro hC_opt hC_cera C_opt C_cera
  have hlt := optCeRA_lt_cera_expectedValidCodewords ha haq hM hK
  have hnot1 : ¬ expectedValidCodewords K C_cera hC_cera > R := not_lt.mpr hRV
  have hnot2 : ¬ expectedValidCodewords K C_opt hC_opt > R := not_lt.mpr (hlt.le.trans hRV)
  rw [raSuccessProb_def, raSuccessProb_def, resourceAllocProb_def, resourceAllocProb_def]
  simp only [hnot1, hnot2, ↓reduceIte]; rw [card_optCeRA_eq_cera ha haq hM]

/-- Strict improvement in RA success probability `P_S = P_N * P_alloc` for `(2, q, k)`-OptCeRA
over equal-size `(2, a)`-CeRA in the resource-constrained regime `0 < R < 𝔼[V_CeRA]`. -/
theorem optCeRA_lt_cera_raSuccessProb {q a k K : ℕ} (ha : 2 ≤ a) (haq : a < q)
    (hM : q * k = a ^ 2) (hK : 2 ≤ K) {R : ℝ} (hR : 0 < R)
    (hVR : R < expectedValidCodewords K (ceraCode 2 a q haq.le)
      (ceraCode_nonempty (by omega) haq.le)) :
    let hC_opt := optCeRACode_nonempty_of_mul_eq_sq ha haq hM
    let hC_cera := ceraCode_nonempty (by omega) haq.le
    let C_opt := optCeRACode 2 q k (by omega); let C_cera := ceraCode 2 a q haq.le
    raSuccessProb K C_cera.card R (expectedValidCodewords K C_cera hC_cera) <
      raSuccessProb K C_opt.card R (expectedValidCodewords K C_opt hC_opt) := by
  intro hC_opt hC_cera C_opt C_cera
  rw [raSuccessProb_def, raSuccessProb_def, card_optCeRA_eq_cera ha haq hM]
  have hM4 : 4 ≤ C_cera.card := four_le_card_ceraCode ha haq.le
  have hPN_pos : 0 < nonCollisionProb K C_cera.card := by
    rw [nonCollisionProb_def]
    exact pow_pos (sub_pos.mpr
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < C_cera.card)))) (K - 1)
  exact mul_lt_mul_of_pos_left
    (optCeRA_lt_cera_resourceAllocProb ha haq hM hK hR hVR) hPN_pos

/-- **Strict improvement in expected grant utilization**: for equal codebook size
`M = q * k = a ^ 2` with `2 ≤ a < q` and `2 ≤ K` contending devices, `(2, q, k)`-OptCeRA achieves
strictly higher expected grant utilization `𝔼[η] = 𝔼[C] / 𝔼[V]` than `(2, a)`-CeRA for all
resource budgets. -/
theorem optCeRA_gt_cera_expectedGrantUtil {q a k K : ℕ} (ha : 2 ≤ a) (haq : a < q)
    (hM : q * k = a ^ 2) (hK : 2 ≤ K) :
    let hC_opt := optCeRACode_nonempty_of_mul_eq_sq ha haq hM
    let hC_cera := ceraCode_nonempty (by omega) haq.le
    let C_opt := optCeRACode 2 q k (by omega); let C_cera := ceraCode 2 a q haq.le
    expectedGrantUtil (expectedSelectedCodewords K C_cera hC_cera)
        (expectedValidCodewords K C_cera hC_cera) <
      expectedGrantUtil (expectedSelectedCodewords K C_opt hC_opt)
        (expectedValidCodewords K C_opt hC_opt) := by
  intro hC_opt hC_cera C_opt C_cera
  rw [expectedGrantUtil_def, expectedGrantUtil_def]
  have hEC_eq : expectedSelectedCodewords K C_opt hC_opt =
      expectedSelectedCodewords K C_cera hC_cera := by
    rw [expectedSelectedCodewords_eq, expectedSelectedCodewords_eq, card_optCeRA_eq_cera ha haq hM]
  have hM4 : 4 ≤ C_cera.card := four_le_card_ceraCode ha haq.le
  have hEC_pos : 0 < expectedSelectedCodewords K C_cera hC_cera := by
    rw [expectedSelectedCodewords_eq]
    have hMpos : (0 : ℝ) < C_cera.card := by exact_mod_cast (by omega : 0 < C_cera.card)
    have hinv_lt : (C_cera.card : ℝ)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < C_cera.card))
    exact mul_pos hMpos (sub_pos.mpr
      (pow_lt_one₀ (sub_pos.mpr hinv_lt).le (sub_lt_self 1 (inv_pos.mpr hMpos)) (by omega)))
  have hV_opt_pos : 0 < expectedValidCodewords K C_opt hC_opt :=
    lt_of_lt_of_le zero_lt_one (one_le_expectedValidCodewords (by omega) _ hC_opt)
  rw [hEC_eq]
  exact div_lt_div_of_pos_left hEC_pos hV_opt_pos
    (optCeRA_lt_cera_expectedValidCodewords ha haq hM hK)

/-- Weak dominance in expected grant utilization `𝔼[η_CeRA] ≤ 𝔼[η_OptCeRA]` for `1 ≤ K`. -/
theorem optCeRA_ge_cera_expectedGrantUtil {q a k K : ℕ} (ha : 2 ≤ a) (haq : a < q)
    (hM : q * k = a ^ 2) (hK : 1 ≤ K) :
    let hC_opt := optCeRACode_nonempty_of_mul_eq_sq ha haq hM
    let hC_cera := ceraCode_nonempty (by omega) haq.le
    let C_opt := optCeRACode 2 q k (by omega); let C_cera := ceraCode 2 a q haq.le
    expectedGrantUtil (expectedSelectedCodewords K C_cera hC_cera)
        (expectedValidCodewords K C_cera hC_cera) ≤
      expectedGrantUtil (expectedSelectedCodewords K C_opt hC_opt)
        (expectedValidCodewords K C_opt hC_opt) := by
  intro hC_opt hC_cera C_opt C_cera
  rw [expectedGrantUtil_def, expectedGrantUtil_def]
  have hEC_eq : expectedSelectedCodewords K C_opt hC_opt =
      expectedSelectedCodewords K C_cera hC_cera := by
    rw [expectedSelectedCodewords_eq, expectedSelectedCodewords_eq, card_optCeRA_eq_cera ha haq hM]
  have hM4 : 4 ≤ C_cera.card := four_le_card_ceraCode ha haq.le
  have hEC_nonneg : 0 ≤ expectedSelectedCodewords K C_cera hC_cera := by
    rw [expectedSelectedCodewords_eq]
    have hMpos : (0 : ℝ) < C_cera.card := by exact_mod_cast (by omega : 0 < C_cera.card)
    have hinv_le : (C_cera.card : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ C_cera.card))
    exact mul_nonneg hMpos.le (sub_nonneg.mpr
      (pow_le_one₀ (sub_nonneg.mpr hinv_le) (sub_le_self 1 (inv_nonneg.mpr hMpos.le))))
  have hV_opt_pos : 0 < expectedValidCodewords K C_opt hC_opt :=
    lt_of_lt_of_le zero_lt_one (one_le_expectedValidCodewords hK _ hC_opt)
  rw [hEC_eq]
  exact div_le_div_of_nonneg_left hEC_nonneg hV_opt_pos
    (optCeRA_le_cera_expectedValidCodewords ha haq hM K)

/-- Concrete LTE-M / NOMA numerical witness (`q = 64`, `n = 2`, `k = 4`, `a = 16`, `M = 256`,
`K = 20`, `R = (10 - 2) * 6 * 2 = 96` and `R = 100`): `(2, 64, 4)`-OptCeRA is a `(2, 256)_64`-MAD
code while `(2, 16)`-CeRA is not, and OptCeRA achieves strictly fewer expected inferred valid
codewords and strictly higher resource allocation probability, RA success probability, and
expected grant utilization. -/
theorem section_five_lte_m_noma_witness :
    let C_opt := optCeRACode 2 64 4 (by decide); let C_cera := ceraCode 2 16 64 (by decide)
    let hC_opt : C_opt.Nonempty :=
      optCeRACode_nonempty (by decide) (by decide) (by decide) (by decide)
    let hC_cera : C_cera.Nonempty := ceraCode_nonempty (by decide) (by decide)
    C_opt.card = 256 ∧ C_cera.card = 256 ∧
      IsMADCode C_opt ∧ ¬ IsMADCode C_cera ∧
      expectedValidCodewords 20 C_opt hC_opt < expectedValidCodewords 20 C_cera hC_cera ∧
      resourceAllocProb 96 (expectedValidCodewords 20 C_cera hC_cera) <
        resourceAllocProb 96 (expectedValidCodewords 20 C_opt hC_opt) ∧
      resourceAllocProb 100 (expectedValidCodewords 20 C_cera hC_cera) <
        resourceAllocProb 100 (expectedValidCodewords 20 C_opt hC_opt) ∧
      raSuccessProb 20 256 96 (expectedValidCodewords 20 C_cera hC_cera) <
        raSuccessProb 20 256 96 (expectedValidCodewords 20 C_opt hC_opt) ∧
      raSuccessProb 20 256 100 (expectedValidCodewords 20 C_cera hC_cera) <
        raSuccessProb 20 256 100 (expectedValidCodewords 20 C_opt hC_opt) ∧
      expectedGrantUtil (expectedSelectedCodewords 20 C_cera hC_cera)
          (expectedValidCodewords 20 C_cera hC_cera) <
        expectedGrantUtil (expectedSelectedCodewords 20 C_opt hC_opt)
          (expectedValidCodewords 20 C_opt hC_opt) := by
  intro C_opt C_cera hC_opt hC_cera
  have hcard_opt : C_opt.card = 256 := card_optCeRACode (by decide) (by decide) (by decide)
  have hcard_cera : C_cera.card = 256 := card_ceraCode 2 16 64 (by decide)
  have hMAD_opt : IsMADCode C_opt :=
    isMADCode_optCeRACode (by decide) (by decide) (by decide) (by decide)
  have hnot_cera : ¬ IsMADCode C_cera :=
    not_isMADCode_ceraCode (by decide) (by decide) (by decide) ⟨4, rfl⟩
  have hV_cera : expectedValidCodewords 20 C_cera hC_cera =
      (16 : ℝ) ^ 2 * (1 - (1 - (16 : ℝ)⁻¹) ^ 20) ^ 2 :=
    expectedValidCodewords_cera 20 (by decide) (by decide)
  have h100 : (100 : ℝ) < expectedValidCodewords 20 C_cera hC_cera := by rw [hV_cera]; norm_num
  have h96 : (96 : ℝ) < expectedValidCodewords 20 C_cera hC_cera := by linarith
  have d16 : 2 ≤ 16 := by decide
  have d64 : 16 < 64 := by decide
  have dM : 64 * 4 = 16 ^ 2 := rfl
  have dK : 2 ≤ 20 := by decide
  have h96_pos : (0 : ℝ) < 96 := by norm_num
  have h100_pos : (0 : ℝ) < 100 := by norm_num
  have hlt_ps96 := optCeRA_lt_cera_raSuccessProb d16 d64 dM dK h96_pos h96
  have hlt_ps100 := optCeRA_lt_cera_raSuccessProb d16 d64 dM dK h100_pos h100
  dsimp only at hlt_ps96 hlt_ps100; rw [hcard_opt, hcard_cera] at hlt_ps96 hlt_ps100
  exact ⟨hcard_opt, hcard_cera, hMAD_opt, hnot_cera,
    optCeRA_lt_cera_expectedValidCodewords d16 d64 dM dK,
    optCeRA_lt_cera_resourceAllocProb d16 d64 dM dK h96_pos h96,
    optCeRA_lt_cera_resourceAllocProb d16 d64 dM dK h100_pos h100,
    hlt_ps96, hlt_ps100, optCeRA_gt_cera_expectedGrantUtil d16 d64 dM dK⟩

end AnalyticalComparison

end Papers.arxiv_2105_12871
