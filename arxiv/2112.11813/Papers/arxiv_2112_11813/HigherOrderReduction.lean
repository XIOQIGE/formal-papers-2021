module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Hauke, Agamemnon Zafeiropoulos,
   "Weak Poissonian Correlations", arXiv:2112.11813, https://arxiv.org/abs/2112.11813, DOI:
   https://doi.org/10.1007/s10231-024-01463-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11813.Definitions
public import Papers.arxiv_2112_11813.EquidistributionAndSmallScales
public import Papers.arxiv_2112_11813.HigherOrderEquivalence

import PaperLib.NumberTheory.Discrepancy.Sequence
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalities

/-!
# Order Reduction and Equidistribution for Higher-Order Weak Correlations

Order-reduction hierarchy for weak Poissonian $(k, \beta)$-correlations ($k \ge 2$,
$0 \le \beta < 1$) and full characterization of Poissonian $(k, 0)$-correlations via
equidistribution modulo $1$:

1. **Order reduction ($0 \le \beta < 1$)**: Poissonian $(k, \beta)$-correlations imply
   $(2, \beta)$-correlations, $\beta$-PPC, $(k - 1, \beta)$-correlations (for $k > 2$),
   $(m, \beta)$-correlations for all $2 \le m \le k$, $\alpha$-PPC for all
   $0 \le \alpha \le \beta$, and equidistribution modulo $1$.
2. **Equivalence at $\beta = 0$**: for every $k \ge 2$, a real sequence has Poissonian
   $(k, 0)$-correlations if and only if it is equidistributed modulo $1$.

## Main declarations

- **Order reduction and pair-correlation consequences**:
  `Papers.arxiv_2112_11813.hasHigherBetaPPC_two_of_hasHigherBetaPPC`,
  `Papers.arxiv_2112_11813.hasBetaPPC_of_hasHigherBetaPPC_self`,
  `Papers.arxiv_2112_11813.hasHigherBetaPPC_pred_of_hasHigherBetaPPC`,
  `Papers.arxiv_2112_11813.hasHigherBetaPPC_of_hasHigherBetaPPC_ge`,
  `Papers.arxiv_2112_11813.hasBetaPPC_of_hasHigherBetaPPC_le`,
  `Papers.arxiv_2112_11813.isEquidistributedModOne_of_hasHigherBetaPPC`.
- **Zero-parameter higher-order correlations and equidistribution**:
  `Papers.arxiv_2112_11813.hasHigherBetaPPC_zero_of_isEquidistributedModOne`,
  `Papers.arxiv_2112_11813.hasBetaPPC_zero_of_hasHigherBetaPPC_zero`,
  `Papers.arxiv_2112_11813.hasHigherBetaPPC_zero_iff_isEquidistributedModOne`.

## Source correspondence

Formalized from `main.tex` (`arXiv:2112.11813`):

- Section 1.3 and Section 9 (Theorem 8 `\label{higher_order_weak}`, Remark after the proof):
  `Papers.arxiv_2112_11813.hasHigherBetaPPC_two_of_hasHigherBetaPPC`,
  `Papers.arxiv_2112_11813.hasBetaPPC_of_hasHigherBetaPPC_self`,
  `Papers.arxiv_2112_11813.hasHigherBetaPPC_pred_of_hasHigherBetaPPC`,
  `Papers.arxiv_2112_11813.hasHigherBetaPPC_of_hasHigherBetaPPC_ge`,
  `Papers.arxiv_2112_11813.hasBetaPPC_of_hasHigherBetaPPC_le`,
  `Papers.arxiv_2112_11813.isEquidistributedModOne_of_hasHigherBetaPPC`.
- Section 1.3 and Section 9 (Theorem 7 `\label{thm7}`):
  `Papers.arxiv_2112_11813.hasHigherBetaPPC_zero_of_isEquidistributedModOne`,
  `Papers.arxiv_2112_11813.hasBetaPPC_zero_of_hasHigherBetaPPC_zero`,
  `Papers.arxiv_2112_11813.hasHigherBetaPPC_zero_iff_isEquidistributedModOne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11813

private lemma ereal_limsup_le_iff_eventually {f : ℕ → ℝ} {L : ℝ} :
    Filter.limsup (fun N ↦ (f N : EReal)) Filter.atTop ≤ (L : EReal) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, f N ≤ L + ε := by
  constructor
  · intro h ε hε
    have hlt : Filter.limsup (fun N ↦ (f N : EReal)) Filter.atTop < ((L + ε : ℝ) : EReal) :=
      h.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    exact (Filter.eventually_lt_of_limsup_lt hlt).mono fun N hN ↦ (EReal.coe_lt_coe_iff.mp hN).le
  · intro h
    rw [Filter.limsup_le_iff]; intro y hy
    induction y using EReal.rec with
    | bot => exact absurd hy (not_lt_of_ge bot_le)
    | top => exact Filter.Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
    | coe r =>
      have hr : L < r := EReal.coe_lt_coe_iff.mp hy
      exact (h ((r - L) / 2) (by linarith)).mono fun _ hN ↦ EReal.coe_lt_coe_iff.mpr (by linarith)

/-! ### Order reduction for weak higher-order correlations -/

private lemma higherCorrStar_two_pow_le_higherCorrStar (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    (β a b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (higherCorrStar x 2 β (fun _ ↦ a) (fun _ ↦ b) N) ^ (k - 1) ≤
      higherCorrStar x k β (fun _ ↦ a) (fun _ ↦ b) N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [higherCorrStar_eq_sum_prod x le_rfl β _ _ hN, higherCorrStar_eq_sum_prod x hk β _ _ hN]
  have hsum2 : ∑ i ∈ Finset.Icc 1 N, ∏ _j : Fin (2 - 1), (coordCount x β a b N i : ℝ) =
      ∑ i ∈ Finset.Icc 1 N, (coordCount x β a b N i : ℝ) := by simp
  have hsumk : ∑ i ∈ Finset.Icc 1 N, ∏ _j : Fin (k - 1), (coordCount x β a b N i : ℝ) =
      ∑ i ∈ Finset.Icc 1 N, (coordCount x β a b N i : ℝ) ^ (k - 1) := by simp
  rw [hsum2, hsumk, div_pow, div_le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos hNpos _) _)
    (Real.rpow_pos_of_pos hNpos _)]
  have hjensen : (∑ i ∈ Finset.Icc 1 N, (coordCount x β a b N i : ℝ)) ^ (k - 1) ≤
      (N : ℝ) ^ (k - 2) * ∑ i ∈ Finset.Icc 1 N, (coordCount x β a b N i : ℝ) ^ (k - 1) := by
    have h := pow_sum_le_card_mul_sum_pow (s := Finset.Icc 1 N)
      (f := fun i ↦ (coordCount x β a b N i : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) (k - 2)
    rwa [Nat.card_Icc, show N + 1 - 1 = N by omega, show k - 2 + 1 = k - 1 by omega] at h
  have hNpow : ((N : ℝ) ^ (((2 : ℕ) : ℝ) - (((2 : ℕ) : ℝ) - 1) * β)) ^ (k - 1) =
      (N : ℝ) ^ (k - 2) * (N : ℝ) ^ ((k : ℝ) - ((k : ℝ) - 1) * β) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ _) (k - 1), ← Real.rpow_mul hNpos.le,
      ← Real.rpow_natCast (N : ℝ) (k - 2), ← Real.rpow_add hNpos]
    congr 1; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)]
    push_cast; ring
  rw [hNpow]
  have h1 := mul_le_mul_of_nonneg_right hjensen (Real.rpow_pos_of_pos hNpos
    ((k : ℝ) - ((k : ℝ) - 1) * β)).le
  linarith

private lemma higherCorrStar_two_mul_pred_le (x : ℕ → ℝ) {k : ℕ} (hk : 2 < k)
    (β a b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    higherCorrStar x 2 β (fun _ ↦ a) (fun _ ↦ b) N *
        higherCorrStar x (k - 1) β (fun _ ↦ a) (fun _ ↦ b) N ≤
      higherCorrStar x k β (fun _ ↦ a) (fun _ ↦ b) N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [higherCorrStar_eq_sum_prod x le_rfl β _ _ hN,
    higherCorrStar_eq_sum_prod x (by omega : 2 ≤ k - 1) β _ _ hN,
    higherCorrStar_eq_sum_prod x (by omega : 2 ≤ k) β _ _ hN]
  have hsum2 : ∑ i ∈ Finset.Icc 1 N, ∏ _j : Fin (2 - 1), (coordCount x β a b N i : ℝ) =
      ∑ i ∈ Finset.Icc 1 N, (coordCount x β a b N i : ℝ) := by simp
  have hsump : ∑ i ∈ Finset.Icc 1 N, ∏ _j : Fin (k - 1 - 1), (coordCount x β a b N i : ℝ) =
      ∑ i ∈ Finset.Icc 1 N, (coordCount x β a b N i : ℝ) ^ (k - 2) := by
    simp [show k - 1 - 1 = k - 2 by omega]
  have hsumk : ∑ i ∈ Finset.Icc 1 N, ∏ _j : Fin (k - 1), (coordCount x β a b N i : ℝ) =
      ∑ i ∈ Finset.Icc 1 N, (coordCount x β a b N i : ℝ) ^ (k - 1) := by simp
  rw [hsum2, hsump, hsumk, div_mul_div_comm]
  have hD_mul : (N : ℝ) ^ (((2 : ℕ) : ℝ) - (((2 : ℕ) : ℝ) - 1) * β) *
      (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) - (((k - 1 : ℕ) : ℝ) - 1) * β) =
      (N : ℝ) * (N : ℝ) ^ ((k : ℝ) - ((k : ℝ) - 1) * β) := by
    rw [← Real.rpow_add hNpos]; conv_rhs => lhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]; congr 1; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
  rw [hD_mul, div_le_div_iff₀ (mul_pos hNpos (Real.rpow_pos_of_pos hNpos _))
    (Real.rpow_pos_of_pos hNpos _)]
  have hcheb : (∑ i ∈ Finset.Icc 1 N, (coordCount x β a b N i : ℝ)) *
      (∑ i ∈ Finset.Icc 1 N, (coordCount x β a b N i : ℝ) ^ (k - 2)) ≤
      (N : ℝ) * ∑ i ∈ Finset.Icc 1 N, (coordCount x β a b N i : ℝ) ^ (k - 1) := by
    have hm : MonovaryOn (fun i ↦ (coordCount x β a b N i : ℝ))
        (fun i ↦ (coordCount x β a b N i : ℝ) ^ (k - 2)) (Finset.Icc 1 N) :=
      (monovaryOn_self _ _).pow_right₀ (fun _ _ ↦ Nat.cast_nonneg _) (k - 2)
    have h := hm.sum_mul_sum_le_card_mul_sum
    rw [Nat.card_Icc, show N + 1 - 1 = N by omega] at h
    refine h.trans_eq ?_; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  have h1 := mul_le_mul_of_nonneg_right hcheb
    (Real.rpow_pos_of_pos hNpos ((k : ℝ) - ((k : ℝ) - 1) * β)).le
  linarith

private lemma tendsto_higherCorrStar_cube_of_hasHigherBetaPPC (x : ℕ → ℝ) {m : ℕ} (hm : 2 ≤ m)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hxm : HasHigherBetaPPC x m β)
    {a b : ℝ} (hab : a ≤ b) (h0 : β = 0 → -(1 / 2 : ℝ) ≤ a ∧ b ≤ 1 / 2) :
    Filter.Tendsto (fun N ↦ higherCorrStar x m β (fun _ ↦ a) (fun _ ↦ b) N)
      Filter.atTop (nhds ((b - a) ^ (m - 1))) := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβpos
  · have hiff := (equivalent_k_correl_zero_tfae x hm).out 1 2
    have ht := hiff.mp hxm (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ⟨(h0 rfl).1, hab, (h0 rfl).2⟩)
    simpa [Finset.prod_const, Fintype.card_fin] using ht
  · have hiff := (equivalent_k_correl_tfae x hm hβpos hβ1).out 1 2
    have ht := hiff.mp hxm (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ hab)
    simpa [Finset.prod_const, Fintype.card_fin] using ht

/-- Poissonian $(k, \beta)$-correlations for $k \ge 2$ and $0 \le \beta < 1$ imply Poissonian
$(2, \beta)$-correlations. -/
theorem hasHigherBetaPPC_two_of_hasHigherBetaPPC (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hx : HasHigherBetaPPC x k β) :
    HasHigherBetaPPC x 2 β := by
  have hlim2 : ∀ a b : ℝ, a ≤ b → (β = 0 → -(1 / 2 : ℝ) ≤ a ∧ b ≤ 1 / 2) →
      Filter.limsup (fun N ↦ (higherCorrStar x 2 β (fun _ ↦ a) (fun _ ↦ b) N : EReal))
        Filter.atTop ≤ (((b - a) ^ (2 - 1) : ℝ) : EReal) := by
    intro a b hab h0
    have hcube_k := tendsto_higherCorrStar_cube_of_hasHigherBetaPPC x hk hβ0 hβ1 hx hab h0
    rw [show (b - a) ^ (2 - 1) = b - a by norm_num, ereal_limsup_le_iff_eventually]
    intro ε hε
    have hδ_pos : 0 < (b - a + ε) ^ (k - 1) - (b - a) ^ (k - 1) :=
      sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (sub_nonneg.mpr hab) (by omega))
    filter_upwards [Filter.eventually_ge_atTop 1, Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hcube_k _ hδ_pos)] with N hN1 hN
    rw [Real.dist_eq] at hN
    have hle_pow : (higherCorrStar x 2 β (fun _ ↦ a) (fun _ ↦ b) N) ^ (k - 1) ≤
        (b - a + ε) ^ (k - 1) :=
      (higherCorrStar_two_pow_le_higherCorrStar x hk β a b hN1).trans
        (by linarith [(abs_lt.mp hN).2])
    by_contra hgt; push Not at hgt
    have hpow_gt : (b - a + ε) ^ (k - 1) <
        (higherCorrStar x 2 β (fun _ ↦ a) (fun _ ↦ b) N) ^ (k - 1) :=
      pow_lt_pow_left₀ hgt (by linarith) (by omega)
    linarith
  rcases eq_or_lt_of_le hβ0 with rfl | hβpos
  · exact ((equivalent_k_correl_zero_tfae x le_rfl).out 3 1).mp
      fun a b ha hab hb ↦ hlim2 a b hab (fun _ ↦ ⟨ha, hb⟩)
  · exact ((equivalent_k_correl_tfae x le_rfl hβpos hβ1).out 3 1).mp
      fun a b hab ↦ hlim2 a b hab (fun h ↦ absurd h hβpos.ne')

/-- For $k \ge 2$ and $0 \le \beta < 1$, Poissonian $(k, \beta)$-correlations imply
$\beta$-PPC. -/
theorem hasBetaPPC_of_hasHigherBetaPPC_self (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hx : HasHigherBetaPPC x k β) :
    HasBetaPPC x β := by
  have h2 := hasHigherBetaPPC_two_of_hasHigherBetaPPC x hk hβ0 hβ1 hx
  rcases eq_or_lt_of_le hβ0 with rfl | hβpos
  · rw [hasHigherBetaPPC_zero_iff] at h2; rw [hasBetaPPC_zero_iff]; intro s hs0 hs
    have ht := h2 (fun _ ↦ -s) (fun _ ↦ s) (fun _ ↦ ⟨by linarith, by linarith, hs⟩)
    simp_rw [higherCorr_two_symm_eq_pairCorr] at ht
    simpa [show s - -s = 2 * s by ring] using ht
  · rw [hasHigherBetaPPC_of_ne_zero_iff x 2 hβpos.ne'] at h2
    rw [hasBetaPPC_of_ne_zero_iff x hβpos.ne']; intro s hs0
    have ht := h2 (fun _ ↦ -s) (fun _ ↦ s) (fun _ ↦ by linarith)
    simp_rw [higherCorr_two_symm_eq_pairCorr] at ht
    simpa [show s - -s = 2 * s by ring] using ht

/-- Order reduction for weak higher-order correlations: for $k > 2$ and $0 \le \beta < 1$,
Poissonian $(k, \beta)$-correlations imply Poissonian $(k - 1, \beta)$-correlations. -/
theorem hasHigherBetaPPC_pred_of_hasHigherBetaPPC (x : ℕ → ℝ) {k : ℕ} (hk : 2 < k)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hx : HasHigherBetaPPC x k β) :
    HasHigherBetaPPC x (k - 1) β := by
  have hk2 : 2 ≤ k := by omega
  have hkm1 : 2 ≤ k - 1 := by omega
  have h2 := hasHigherBetaPPC_two_of_hasHigherBetaPPC x hk2 hβ0 hβ1 hx
  have hstrict : ∀ a b : ℝ, a < b → (β = 0 → -(1 / 2 : ℝ) ≤ a ∧ b ≤ 1 / 2) →
      Filter.limsup (fun N ↦ (higherCorrStar x (k - 1) β (fun _ ↦ a) (fun _ ↦ b) N : EReal))
        Filter.atTop ≤ (((b - a) ^ (k - 1 - 1) : ℝ) : EReal) := by
    intro a b hab h0
    have htk := tendsto_higherCorrStar_cube_of_hasHigherBetaPPC x hk2 hβ0 hβ1 hx hab.le h0
    have ht2 := tendsto_higherCorrStar_cube_of_hasHigherBetaPPC x le_rfl hβ0 hβ1 h2 hab.le h0
    rw [show (b - a) ^ (2 - 1) = b - a by norm_num] at ht2
    have hdiv : Filter.Tendsto (fun N ↦ higherCorrStar x k β (fun _ ↦ a) (fun _ ↦ b) N /
        higherCorrStar x 2 β (fun _ ↦ a) (fun _ ↦ b) N)
        Filter.atTop (nhds ((b - a) ^ (k - 1 - 1))) := by
      have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      have hpow_div : (b - a) ^ (k - 1) / (b - a) = (b - a) ^ (k - 1 - 1) := by
        have hkeq : k - 1 = (k - 1 - 1) + 1 := by omega
        conv_lhs => rw [hkeq]
        rw [pow_succ, mul_div_cancel_right₀ _ hba]
      simpa only [Pi.div_def, hpow_div] using htk.div ht2 hba
    rw [ereal_limsup_le_iff_eventually]; intro ε hε
    have hpos2 : ∀ᶠ N : ℕ in Filter.atTop, 0 < higherCorrStar x 2 β (fun _ ↦ a) (fun _ ↦ b) N := by
      filter_upwards [Filter.eventually_atTop.mpr
        (Metric.tendsto_atTop.mp ht2 ((b - a) / 2) (half_pos (sub_pos.mpr hab)))] with N hN
      rw [Real.dist_eq] at hN; linarith [(abs_lt.mp hN).1]
    filter_upwards [Filter.eventually_ge_atTop 1, hpos2, Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hdiv ε hε)] with N hN1 h2pos hqN
    have hle := (le_div_iff₀' h2pos).mpr (higherCorrStar_two_mul_pred_le x hk β a b hN1)
    rw [Real.dist_eq] at hqN; linarith [(abs_lt.mp hqN).2]
  have hall : ∀ a b : ℝ, a ≤ b → (β = 0 → -(1 / 2 : ℝ) ≤ a ∧ b ≤ 1 / 2) →
      Filter.limsup (fun N ↦ (higherCorrStar x (k - 1) β (fun _ ↦ a) (fun _ ↦ b) N : EReal))
        Filter.atTop ≤ (((b - a) ^ (k - 1 - 1) : ℝ) : EReal) := by
    intro a b hab h0
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact hstrict a b hlt h0
    · rw [sub_self, zero_pow (by omega : k - 1 - 1 ≠ 0), ereal_limsup_le_iff_eventually]
      intro ε hε
      let δ : ℝ := min (1 / 4) (min (ε / 2) (1 / 2))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (half_pos hε) (by norm_num))
      let a' : ℝ := if a ≤ 0 then a else a - δ
      let b' : ℝ := if a ≤ 0 then a + δ else a
      have ha'b' : a' < b' := by dsimp only [a', b']; split_ifs <;> linarith
      have ha_in : a' ≤ a ∧ a ≤ b' := by
        dsimp only [a', b']; split_ifs <;> exact ⟨by linarith, by linarith⟩
      have hdiff_eq : b' - a' = δ := by dsimp only [a', b']; split_ifs <;> ring
      have h0' : β = 0 → -(1 / 2 : ℝ) ≤ a' ∧ b' ≤ 1 / 2 := fun hβ ↦ by
        have ha0 := h0 hβ; have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
        dsimp only [a', b']; split_ifs <;> constructor <;> linarith
      have hpow_le : δ ^ (k - 1 - 1) ≤ ε / 2 := by
        have hδ1 : δ ≤ 1 := (min_le_left (1 / 4) _).trans (by norm_num)
        have hδe : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
        calc δ ^ (k - 1 - 1) ≤ δ ^ 1 := pow_le_pow_of_le_one hδ_pos.le hδ1 (by omega)
          _ = δ := pow_one δ
          _ ≤ ε / 2 := hδe
      have hev := (ereal_limsup_le_iff_eventually.mp (hstrict a' b' ha'b' h0'))
        (ε / 2) (half_pos hε)
      filter_upwards [hev] with N hN
      have hmono := higherCorrStar_mono x (k - 1) β
        (a₁ := fun _ ↦ a) (b₁ := fun _ ↦ a) (a₂ := fun _ ↦ a') (b₂ := fun _ ↦ b')
        (fun _ ↦ ha_in) N
      rw [hdiff_eq] at hN; linarith
  rcases eq_or_lt_of_le hβ0 with rfl | hβpos
  · exact ((equivalent_k_correl_zero_tfae x hkm1).out 3 1).mp
      fun a b ha hab hb ↦ hall a b hab (fun _ ↦ ⟨ha, hb⟩)
  · exact ((equivalent_k_correl_tfae x hkm1 hβpos hβ1).out 3 1).mp
      fun a b hab ↦ hall a b hab (fun h ↦ absurd h hβpos.ne')

/-- Iterated order-reduction: for $2 \le m \le k$ and $0 \le \beta < 1$, Poissonian
$(k, \beta)$-correlations imply Poissonian $(m, \beta)$-correlations. -/
theorem hasHigherBetaPPC_of_hasHigherBetaPPC_ge (x : ℕ → ℝ) {m k : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hx : HasHigherBetaPPC x k β) :
    HasHigherBetaPPC x m β := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · exact hx
    · exact ih (by omega)
        (hasHigherBetaPPC_pred_of_hasHigherBetaPPC x (by omega : 2 < k + 1) hβ0 hβ1 hx)

/-- For $k \ge 2$ and $0 \le \alpha \le \beta < 1$, Poissonian $(k, \beta)$-correlations imply
weak Poissonian pair correlations with parameter $\alpha$. -/
theorem hasBetaPPC_of_hasHigherBetaPPC_le (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β < 1) (hx : HasHigherBetaPPC x k β) :
    HasBetaPPC x α := by
  have hβ : HasBetaPPC x β := hasBetaPPC_of_hasHigherBetaPPC_self x hk (hα.trans hαβ) hβ1 hx
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · exact hβ
  · exact hasBetaPPC_of_lt x hα hlt hβ1.le hβ

/-- For $k \ge 2$ and $0 \le \beta < 1$, Poissonian $(k, \beta)$-correlations imply
equidistribution modulo $1$. -/
theorem isEquidistributedModOne_of_hasHigherBetaPPC (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hx : HasHigherBetaPPC x k β) :
    Real.IsEquidistributedModOne x :=
  isEquidistributedModOne_of_hasBetaPPC x hβ0 hβ1.le
    (hasBetaPPC_of_hasHigherBetaPPC_self x hk hβ0 hβ1 hx)

/-! ### Equivalence of $(k, 0)$-correlations and uniform distribution -/

private lemma card_filter_Icc_le_discrepancy {x : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (((Finset.Icc 1 N).filter fun j ↦ u ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ v).card : ℝ) /
        (N : ℝ) ≤
      (v - u) +
        NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract (x j)) N +
        1 / (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let ω : ℕ → Fin 1 → ℝ := fun j _ ↦ Int.fract (x j)
  let D : ℝ := NumberTheory.Discrepancy.seqExtremeDiscrepancy ω N
  have hIco_le (c d : ℝ) (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
      (((Finset.Icc 1 N).filter fun j ↦ c ≤ Int.fract (x j) ∧ Int.fract (x j) < d).card : ℝ) /
          (N : ℝ) ≤ (d - c) + D := by
    have hdisc :=
      NumberTheory.Discrepancy.abs_div_card_filter_axisBox_sub_volume_le_seqExtremeDiscrepancy
        ω hN (x := fun _ ↦ c) (y := fun _ ↦ d)
        ⟨fun _ ↦ hc, fun _ ↦ hcd.trans hd⟩ ⟨fun _ ↦ hc.trans hcd, fun _ ↦ hd⟩ (fun _ ↦ hcd)
    have hvol : MeasureTheory.volume.real
        (NumberTheory.Discrepancy.axisBox (fun _ : Fin 1 ↦ c) (fun _ ↦ d)) = d - c := by
      rw [NumberTheory.Discrepancy.volume_real_axisBox (fun _ ↦ hcd)]; simp
    have hfilt : ((Finset.Icc 1 N).filter fun j ↦
        ω j ∈ NumberTheory.Discrepancy.axisBox (fun _ : Fin 1 ↦ c) (fun _ ↦ d)) =
        (Finset.Icc 1 N).filter fun j ↦ c ≤ Int.fract (x j) ∧ Int.fract (x j) < d := by
      refine Finset.filter_congr fun j _ ↦ ?_
      simp [ω, NumberTheory.Discrepancy.mem_axisBox, Set.mem_Ico]
    rw [hvol, hfilt] at hdisc; linarith [(abs_le.mp hdisc).2]
  by_cases hv1 : v = 1
  · subst hv1
    have hfilt : ((Finset.Icc 1 N).filter fun j ↦ u ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ 1) =
        (Finset.Icc 1 N).filter fun j ↦ u ≤ Int.fract (x j) ∧ Int.fract (x j) < 1 :=
      Finset.filter_congr fun j _ ↦
        ⟨fun h ↦ ⟨h.1, Int.fract_lt_one (x j)⟩, fun h ↦ ⟨h.1, h.2.le⟩⟩
    rw [hfilt]; linarith [hIco_le u 1 hu huv le_rfl, show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
  · let v' : ℝ := min 1 (v + 1 / (N : ℝ))
    have hv_lt : v < v' :=
      lt_min (lt_of_le_of_ne hv hv1) (by linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity])
    have hsub : ((Finset.Icc 1 N).filter fun j ↦ u ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ v).card ≤
        ((Finset.Icc 1 N).filter fun j ↦ u ≤ Int.fract (x j) ∧ Int.fract (x j) < v').card :=
      Finset.card_le_card fun j hj ↦ by
        rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1, hj.2.2.trans_lt hv_lt⟩
    have h1 : (((Finset.Icc 1 N).filter fun j ↦
          u ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ v).card : ℝ) / (N : ℝ) ≤
        (((Finset.Icc 1 N).filter fun j ↦
          u ≤ Int.fract (x j) ∧ Int.fract (x j) < v').card : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) hNpos.le
    have h2 := hIco_le u v' hu (huv.trans hv_lt.le) (min_le_left _ _)
    have hv'_le : v' ≤ v + 1 / (N : ℝ) := min_le_right _ _
    linarith

private lemma coordCount_zero_div_le (x : ℕ → ℝ) {a b : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1 / 2) {N : ℕ} (hN : 1 ≤ N) (i : ℕ) :
    (coordCount x 0 a b N i : ℝ) / (N : ℝ) ≤
      (b - a) +
        2 * NumberTheory.Discrepancy.seqExtremeDiscrepancy
          (fun j (_ : Fin 1) ↦ Int.fract (x j)) N + 2 / (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let D : ℝ := NumberTheory.Discrepancy.seqExtremeDiscrepancy
    (fun j (_ : Fin 1) ↦ Int.fract (x j)) N
  have hD0 : 0 ≤ D := NumberTheory.Discrepancy.seqExtremeDiscrepancy_nonneg _ _
  have h1N : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  let t : ℝ := Int.fract (x i)
  have ht0 : 0 ≤ t := Int.fract_nonneg (x i)
  have ht1 : t < 1 := Int.fract_lt_one (x i)
  have hmem (j : ℕ) :
      (a ≤ (N : ℝ) ^ (0 : ℝ) * signedDistModOne (x i - x j) ∧
        (N : ℝ) ^ (0 : ℝ) * signedDistModOne (x i - x j) ≤ b) →
      (t - b ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ t - a) ∨
      (t - b + 1 ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ t - a + 1) ∨
      (t - b - 1 ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ t - a - 1) := by
    rw [Real.rpow_zero, one_mul, signedDistModOne_sub_eq_fract]
    intro ⟨hlo, hhi⟩
    set u : ℝ := t - Int.fract (x j)
    have hu_lo : -1 < u := by linarith [Int.fract_lt_one (x j)]
    have hu_hi : u < 1 := by linarith [Int.fract_nonneg (x j)]
    obtain ⟨m, hm⟩ := exists_int_sub_signedDistModOne u
    have hsm := signedDistModOne_mem_Ioc u
    have hm_bound : m = -1 ∨ m = 0 ∨ m = 1 := by
      have h1 : (-2 : ℤ) < m := by exact_mod_cast (by linarith [hsm.2] : (-2 : ℝ) < (m : ℝ))
      have h2 : m < 2 := by exact_mod_cast (by linarith [hsm.1] : (m : ℝ) < 2)
      omega
    rcases hm_bound with rfl | rfl | rfl
    · right; left
      have : u = signedDistModOne u - 1 := by push_cast at hm; linarith
      exact ⟨by linarith, by linarith⟩
    · left
      have : u = signedDistModOne u := by push_cast at hm; linarith
      exact ⟨by linarith, by linarith⟩
    · right; right
      have : u = signedDistModOne u + 1 := by push_cast at hm; linarith
      exact ⟨by linarith, by linarith⟩
  -- Helper: bound coordCount by one interval [u, v] ⊆ [0, 1] of length b - a
  have hsingle (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (hlen : v - u = b - a)
      (hsub : ∀ j ∈ Finset.Icc 1 N,
        a ≤ (N : ℝ) ^ (0 : ℝ) * signedDistModOne (x i - x j) ∧
          (N : ℝ) ^ (0 : ℝ) * signedDistModOne (x i - x j) ≤ b →
        u ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ v) :
      (coordCount x 0 a b N i : ℝ) / (N : ℝ) ≤ (b - a) + 2 * D + 2 / (N : ℝ) := by
    have hcard : coordCount x 0 a b N i ≤
        ((Finset.Icc 1 N).filter fun j ↦ u ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ v).card := by
      rw [coordCount_def]
      exact Finset.card_le_card fun j hj ↦ by
        rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hsub j hj.1 hj.2⟩
    have hcast : (coordCount x 0 a b N i : ℝ) / (N : ℝ) ≤
        (((Finset.Icc 1 N).filter fun j ↦ u ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ v).card : ℝ) /
          (N : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hcard) hNpos.le
    have h1 : (((Finset.Icc 1 N).filter fun j ↦ u ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ v).card :
        ℝ) / (N : ℝ) ≤ (v - u) + D + 1 / (N : ℝ) := by
      convert card_filter_Icc_le_discrepancy (x := x) hN hu huv hv
    exact (hcast.trans h1).trans
      (by rw [show (2 : ℝ) / (N : ℝ) = 1 / (N : ℝ) + 1 / (N : ℝ) by ring]; linarith)
  -- Helper: bound coordCount by two intervals [u₁, v₁], [u₂, v₂] ⊆ [0, 1] of total length b - a
  have htwo (u₁ v₁ u₂ v₂ : ℝ) (hu₁ : 0 ≤ u₁) (huv₁ : u₁ ≤ v₁) (hv₁ : v₁ ≤ 1)
      (hu₂ : 0 ≤ u₂) (huv₂ : u₂ ≤ v₂) (hv₂ : v₂ ≤ 1)
      (hlen : (v₁ - u₁) + (v₂ - u₂) = b - a)
      (hsub : ∀ j ∈ Finset.Icc 1 N,
        a ≤ (N : ℝ) ^ (0 : ℝ) * signedDistModOne (x i - x j) ∧
          (N : ℝ) ^ (0 : ℝ) * signedDistModOne (x i - x j) ≤ b →
        (u₁ ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ v₁) ∨
        (u₂ ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ v₂)) :
      (coordCount x 0 a b N i : ℝ) / (N : ℝ) ≤ (b - a) + 2 * D + 2 / (N : ℝ) := by
    have hcard : coordCount x 0 a b N i ≤
        ((Finset.Icc 1 N).filter fun j ↦ u₁ ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ v₁).card +
        ((Finset.Icc 1 N).filter fun j ↦ u₂ ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ v₂).card := by
      rw [coordCount_def]
      refine (Finset.card_le_card (t :=
        ((Finset.Icc 1 N).filter fun j ↦ u₁ ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ v₁) ∪
        ((Finset.Icc 1 N).filter fun j ↦ u₂ ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ v₂))
        fun j hj ↦ ?_).trans (Finset.card_union_le _ _)
      rw [Finset.mem_filter] at hj; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      exact (hsub j hj.1 hj.2).imp (⟨hj.1, ·⟩) (⟨hj.1, ·⟩)
    have hcast : (coordCount x 0 a b N i : ℝ) / (N : ℝ) ≤
        (((Finset.Icc 1 N).filter fun j ↦ u₁ ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ v₁).card : ℝ) /
          (N : ℝ) +
        (((Finset.Icc 1 N).filter fun j ↦ u₂ ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ v₂).card : ℝ) /
          (N : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hNpos.le
    have h1 : (((Finset.Icc 1 N).filter fun j ↦
        u₁ ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ v₁).card : ℝ) / (N : ℝ) ≤
        (v₁ - u₁) + D + 1 / (N : ℝ) := by
      convert card_filter_Icc_le_discrepancy (x := x) hN hu₁ huv₁ hv₁
    have h2 : (((Finset.Icc 1 N).filter fun j ↦
        u₂ ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ v₂).card : ℝ) / (N : ℝ) ≤
        (v₂ - u₂) + D + 1 / (N : ℝ) := by
      convert card_filter_Icc_le_discrepancy (x := x) hN hu₂ huv₂ hv₂
    exact (hcast.trans (add_le_add h1 h2)).trans
      (by rw [show (2 : ℝ) / (N : ℝ) = 1 / (N : ℝ) + 1 / (N : ℝ) by ring]; linarith)
  by_cases hlow : t - b < 0
  · rcases le_or_gt 0 (t - a) with hta0 | hta0
    · refine htwo 0 (t - a) (t - b + 1) 1 le_rfl hta0 (by linarith) (by linarith) (by linarith)
        le_rfl (by ring) fun j _ hj ↦ ?_
      have hf0 := Int.fract_nonneg (x j); have hf1 := Int.fract_lt_one (x j)
      rcases hmem j hj with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl ⟨hf0, h2⟩
      · exact Or.inr ⟨h1, hf1.le⟩
      · exfalso; linarith
    · refine hsingle (t - b + 1) (t - a + 1) (by linarith) (by linarith) (by linarith) (by ring)
        fun j _ hj ↦ ?_
      have hf0 := Int.fract_nonneg (x j); have hf1 := Int.fract_lt_one (x j)
      rcases hmem j hj with ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
      · exfalso; linarith
      · exact ⟨h1, h2⟩
      · exfalso; linarith
  · push Not at hlow
    by_cases hhigh : 1 < t - a
    · by_cases htb1 : t - b ≤ 1
      · refine htwo (t - b) 1 0 (t - a - 1) hlow htb1 le_rfl le_rfl (by linarith) (by linarith)
          (by ring) fun j _ hj ↦ ?_
        have hf0 := Int.fract_nonneg (x j); have hf1 := Int.fract_lt_one (x j)
        rcases hmem j hj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl ⟨h1, hf1.le⟩
        · exfalso; linarith
        · exact Or.inr ⟨hf0, h2⟩
      · push Not at htb1
        refine hsingle (t - b - 1) (t - a - 1) (by linarith) (by linarith) (by linarith) (by ring)
          fun j _ hj ↦ ?_
        have hf0 := Int.fract_nonneg (x j); have hf1 := Int.fract_lt_one (x j)
        rcases hmem j hj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
        · exfalso; linarith
        · exfalso; linarith
        · exact ⟨h1, h2⟩
    · push Not at hhigh
      by_cases hta_eq1 : t - a = 1
      · refine htwo (t - b) 1 0 0 hlow (by linarith) le_rfl le_rfl le_rfl zero_le_one
          (by linarith) fun j _ hj ↦ ?_
        have hf0 := Int.fract_nonneg (x j); have hf1 := Int.fract_lt_one (x j)
        rcases hmem j hj with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl ⟨h1, by linarith⟩
        · exfalso; linarith
        · exact Or.inr ⟨hf0, by linarith⟩
      · refine hsingle (t - b) (t - a) hlow (by linarith) hhigh (by ring) fun j _ hj ↦ ?_
        have hf0 := Int.fract_nonneg (x j); have hf1 := Int.fract_lt_one (x j)
        have hta_lt1 : t - a < 1 := lt_of_le_of_ne hhigh hta_eq1
        rcases hmem j hj with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ⟨h1, h2⟩
        · exfalso; linarith
        · exfalso; linarith

/-- For every $k \ge 2$, any sequence equidistributed modulo $1$ has Poissonian
$(k, 0)$-correlations. -/
theorem hasHigherBetaPPC_zero_of_isEquidistributedModOne (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    (hx : Real.IsEquidistributedModOne x) : HasHigherBetaPPC x k 0 := by
  let ω : ℕ → Fin 1 → ℝ := fun j _ ↦ Int.fract (x j)
  have hD0 : Filter.Tendsto (NumberTheory.Discrepancy.seqExtremeDiscrepancy ω)
      Filter.atTop (nhds 0) :=
    (NumberTheory.Discrepancy.isUniformlyDistributedCube_iff_tendsto_seqExtremeDiscrepancy ω).mp
      ((NumberTheory.Discrepancy.isUniformlyDistributedCube_finOne_fract_iff x).mpr hx)
  refine ((equivalent_k_correl_zero_tfae x hk).out 3 1).mp fun a b ha hab hb ↦ ?_
  have hup_lim : Filter.Tendsto
      (fun N : ℕ ↦ ((b - a) + 2 * NumberTheory.Discrepancy.seqExtremeDiscrepancy ω N +
        2 / (N : ℝ)) ^ (k - 1))
      Filter.atTop (nhds ((b - a) ^ (k - 1))) := by
    have h2N : Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
      simpa only [mul_one_div, mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 : ℝ)
    have hbase : Filter.Tendsto
        (fun N : ℕ ↦ (b - a) + 2 * NumberTheory.Discrepancy.seqExtremeDiscrepancy ω N +
          2 / (N : ℝ))
        Filter.atTop (nhds (b - a)) := by
      simpa only [mul_zero, add_zero] using (tendsto_const_nhds.add (hD0.const_mul 2)).add h2N
    exact hbase.pow (k - 1)
  have hle_ev : ∀ᶠ N : ℕ in Filter.atTop,
      higherCorrStar x k 0 (fun _ ↦ a) (fun _ ↦ b) N ≤
        ((b - a) + 2 * NumberTheory.Discrepancy.seqExtremeDiscrepancy ω N + 2 / (N : ℝ)) ^
          (k - 1) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    rw [higherCorrStar_eq_sum_prod x hk 0 _ _ hN1]
    have hden : (N : ℝ) ^ ((k : ℝ) - ((k : ℝ) - 1) * (0 : ℝ)) = (N : ℝ) ^ (k - 1) * (N : ℝ) := by
      rw [mul_zero, sub_zero, Real.rpow_natCast, ← pow_succ, show k - 1 + 1 = k by omega]
    rw [hden, ← div_div, Finset.sum_div]
    have hterm (i : ℕ) :
        (∏ _j : Fin (k - 1), (coordCount x 0 a b N i : ℝ)) / (N : ℝ) ^ (k - 1) ≤
          ((b - a) + 2 * NumberTheory.Discrepancy.seqExtremeDiscrepancy ω N + 2 / (N : ℝ)) ^
            (k - 1) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← div_pow]
      exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hNpos.le)
        (coordCount_zero_div_le x ha hab hb hN1 i) (k - 1)
    calc (∑ i ∈ Finset.Icc 1 N,
            (∏ _j : Fin (k - 1), (coordCount x 0 a b N i : ℝ)) / (N : ℝ) ^ (k - 1)) / (N : ℝ)
        ≤ (∑ _i ∈ Finset.Icc 1 N,
            ((b - a) + 2 * NumberTheory.Discrepancy.seqExtremeDiscrepancy ω N + 2 / (N : ℝ)) ^
              (k - 1)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hterm i) hNpos.le
      _ = ((b - a) + 2 * NumberTheory.Discrepancy.seqExtremeDiscrepancy ω N + 2 / (N : ℝ)) ^
            (k - 1) := by
          rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul,
            mul_div_cancel_left₀ _ hNpos.ne']
  rw [ereal_limsup_le_iff_eventually]; intro ε hε
  filter_upwards [hle_ev, Filter.eventually_atTop.mpr
    (Metric.tendsto_atTop.mp hup_lim ε hε)] with N hle hclose
  rw [Real.dist_eq] at hclose; linarith [(abs_lt.mp hclose).2]

/-- For every $k \ge 2$, Poissonian $(k, 0)$-correlations imply $0$-PPC. -/
theorem hasBetaPPC_zero_of_hasHigherBetaPPC_zero (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    (hx : HasHigherBetaPPC x k 0) : HasBetaPPC x 0 :=
  hasBetaPPC_of_hasHigherBetaPPC_self x hk le_rfl zero_lt_one hx


/-- Equivalence of Poissonian $(k, 0)$-correlations and equidistribution modulo $1$: for every
integer $k \ge 2$, a real sequence has Poissonian $(k, 0)$-correlations if and only if it is
equidistributed modulo $1$. -/
theorem hasHigherBetaPPC_zero_iff_isEquidistributedModOne (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    HasHigherBetaPPC x k 0 ↔ Real.IsEquidistributedModOne x :=
  ⟨fun hx ↦ (hasBetaPPC_zero_iff_isEquidistributedModOne x).mp
      (hasBetaPPC_zero_of_hasHigherBetaPPC_zero x hk hx),
    hasHigherBetaPPC_zero_of_isEquidistributedModOne x hk⟩

end Papers.arxiv_2112_11813
