module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sapna Thapar, Deepak Mishra, Ravikant
   Saini, "Decoding Orders and Power Allocation for Untrusted NOMA: A Secrecy Perspective",
   arXiv:2103.16503 (v1), https://arxiv.org/abs/2103.16503, DOI:
   https://doi.org/10.1109/WCNC45663.2020.9120802. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.RadioPropagation.Decibel
public import Papers.arxiv_2103_16503.DecodingOrderStrategy
public import Papers.arxiv_2103_16503.SuboptimalOrder
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum Secrecy Rate Optimization, Per-Order $(P3)$ Erratum, and Section V Power Allocation

This module formalizes Section IV-C (`Problem (P3)`), Section IV-D (`Joint Solution`, Eqs. 11–12),
the Case-1 erratum on Section V-B (`WCNC_draft.tex:279`), and Section V (`Numerical Results and
Discussion`) of `arXiv:2103.16503v1`:

- **Section IV-C & IV-D**: Uniform upper bounds on SINR, data rate, secrecy rate, and sum secrecy
  rate; per-order optimization $(P3)$ (`orderAchievableRates`, `optimalOrderSumSecrecyRate`);
  two-stage joint optimization over $\mathbb{S}$ (`optimalOrderRateSet`,
  `jointOptimalSumSecrecyRate`, `exists_optimal_secureDecodingOrder`,
  `exists_secureDecodingOrder_eq_jointOptimalSumSecrecyRate`,
  `jointOptimalSumSecrecyRate_eq_max_optimalOrderRateSet`).
- **Case-1 Erratum (`WCNC_draft.tex:279`)**: Section V-B claims that a unique optimal power
  allocation solution exists for every decoding order $\mathcal{D}_o \in \mathbb{S}$. We prove
  that for $\mathcal{D}_{55} = \mathrm{algo1SystemDecodingOrder}\, 54 \in \mathbb{S}$:
  1. `sumSecrecyRate` is independent of $\alpha_2$ for every sorted channel profile $g$,
     $0 \le \zeta \le 1$, and $\rho_t > 0$, refuting uniqueness unconditionally
     (`not_existsUnique_optimalPA_algo1SystemDecodingOrder_54`).
  2. At concrete parameters $g = (3, 2, 1)$, $\zeta = 1/10$, $\rho_t = 10$, the supremum
     `optimalOrderSumSecrecyRate = logb 2 (31 / 21)` is not attained on the open feasible simplex
     `IsValidPA2` (`not_exists_optimalPA_algo1SystemDecodingOrder_54`).
  3. Positively confirming Fig. 4 for $\mathcal{D}_{10}$, an interior optimal PA exists at the
     concrete parameters (`exists_optimalPA_suboptimalDecodingOrder_concrete`).
- **Section V**: Gain-monotonicity mechanism behind Section V-D
  (`nomaSecrecyRate_anti_eavesdropperGain`), Section V system constants ($L_p = 1$, $e = 3$,
  $\zeta = 1/10$, $-90\text{ dBm}$ noise power via `RadioPropagation.dBmToWatts`), FPA/ODO/OPA
  benchmark objectives and dominance inequalities, and the symbolic channel-dependent power
  allocation family `channelPowerAlloc`.

## Main declarations

- `Papers.arxiv_2103_16503.orderAchievableRates`, `optimalOrderSumSecrecyRate`,
  `optimalOrderRateSet`, `jointOptimalSumSecrecyRate`, `exists_optimal_secureDecodingOrder`,
  `exists_secureDecodingOrder_eq_jointOptimalSumSecrecyRate`,
  `jointOptimalSumSecrecyRate_eq_max_optimalOrderRateSet`.
- `Papers.arxiv_2103_16503.sumSecrecyRate_algo1SystemDecodingOrder_54_paFromPair_indep`,
  `not_existsUnique_optimalPA_algo1SystemDecodingOrder_54`,
  `optimalOrderSumSecrecyRate_algo1SystemDecodingOrder_54_concrete`,
  `not_exists_optimalPA_algo1SystemDecodingOrder_54`,
  `not_forall_secureDecodingOrder_exists_unique_optimalPA`,
  `exists_optimalPA_suboptimalDecodingOrder_concrete`.
- `Papers.arxiv_2103_16503.nomaSINR_strictMono_gain`,
  `nomaDataRate_strictMono_gain`, `nomaSecrecyRate_anti_eavesdropperGain`.
- `Papers.arxiv_2103_16503.sectionVNoisePowerWatts`, `sectionVFpaPair`, `sectionVOrder100`,
  `fpaSumSecrecyRate`, `odoSumSecrecyRate`, `opaSumSecrecyRate`,
  `fpaSumSecrecyRate_le_opaSumSecrecyRate`, `fpaSumSecrecyRate_le_odoSumSecrecyRate`,
  `opaSumSecrecyRate_le_jointOptimalSumSecrecyRate`,
  `odoSumSecrecyRate_le_jointOptimalSumSecrecyRate`, `channelPowerAlloc`,
  `isValidPowerAlloc_channelPowerAlloc`, `channelPowerAlloc_zero`,
  `channelPowerAlloc_strictMono_of_pos`, `channelPowerAlloc_strictAnti_of_neg`.

## Source correspondence

- Section IV-C (``, Problem $(P3)$) and Section IV-D (Eqs. 11–12, ``,
  ``): `orderAchievableRates`, `optimalOrderSumSecrecyRate`, `optimalOrderRateSet`,
  `jointOptimalSumSecrecyRate`, `exists_optimal_secureDecodingOrder`,
  `exists_secureDecodingOrder_eq_jointOptimalSumSecrecyRate`,
  `jointOptimalSumSecrecyRate_eq_max_optimalOrderRateSet`.
- Section V-B (`WCNC_draft.tex:279`, Fig. 4):
  `not_existsUnique_optimalPA_algo1SystemDecodingOrder_54`,
  `not_exists_optimalPA_algo1SystemDecodingOrder_54`,
  `not_forall_secureDecodingOrder_exists_unique_optimalPA`,
  `exists_optimalPA_suboptimalDecodingOrder_concrete`.
- Section V, V-D, and V-E: `nomaSecrecyRate_anti_eavesdropperGain`, `sectionVPathLossConst`,
  `sectionVPathLossExponent`, `sectionVResidualSICFactor`, `sectionVNoisePowerDBm`,
  `sectionVNoisePowerWatts`, `sectionVFpaPair`, `sectionVOrder100`, `fpaSumSecrecyRate`,
  `odoSumSecrecyRate`, `opaSumSecrecyRate`, `channelPowerAlloc`,
  `isValidPowerAlloc_channelPowerAlloc`.

## Formalization Notes

Case-1 erratum on `WCNC_draft.tex:279` (Section V-B): `(P3)` over the open domain $(C3)$–$(C5)$
does not admit an optimal power allocation for every $\mathcal{D}_o \in \mathbb{S}$, nor is a
maximizer unique when $\mathcal{R}^o_s$ is constant in $\alpha_2$ (witnessed by
$\mathcal{D}_{55} \in \mathbb{S}$). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_16503

open PaperLib
open scoped BigOperators

/-! ### Section IV-C & IV-D: Uniform Upper Bounds, Problem $(P3)$, and Joint Optimization -/

/-- Upper bound on SINR across the feasible power allocation domain: under `IsValidPowerAlloc α`,
`IsSortedChannelGains g`, $\zeta \ge 0$, and $\rho_t > 0$, every SINR $\gamma^o_{nm}$ is bounded
above by the interference-free strongest-user SNR $\rho_t g(0)$. -/
theorem nomaSINR_le_mul_gain_zero {N : ℕ} [NeZero N] (D : SystemDecodingOrder N)
    {α g : Fin N → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ : 0 ≤ ζ) (hρ : 0 < ρt) (n m : Fin N) :
    nomaSINR D α g ζ ρt n m ≤ ρt * g 0 := by
  rw [nomaSINR_def]
  have h1 : α n * g m ≤ 1 * g 0 :=
    mul_le_mul (le_of_lt (hα.lt_one n)) (hg.le_zero m) (hg.nonneg m) zero_le_one
  have h2 : 1 / ρt ≤ sicInterferenceFactor D α ζ n m * g m + 1 / ρt :=
    le_add_of_nonneg_left
      (mul_nonneg (sicInterferenceFactor_nonneg D hα.nonneg hζ n m) (hg.nonneg m))
  have hρ_inv : 0 < 1 / ρt := one_div_pos.mpr hρ
  have h3 :
      (α n * g m) / (sicInterferenceFactor D α ζ n m * g m + 1 / ρt) ≤
        (1 * g 0) / (1 / ρt) :=
    div_le_div₀ (mul_nonneg zero_le_one (hg.nonneg 0)) h1 hρ_inv h2
  have h4 : (1 * g 0) / (1 / ρt) = ρt * g 0 := by
    rw [one_mul, one_div, div_inv_eq_mul, mul_comm]
  linarith

/-- Upper bound on achievable data rate across the feasible power allocation domain:
$R^o_{nm} \le \log_2(1 + \rho_t g(0))$. -/
theorem nomaDataRate_le_logb_gain_zero {N : ℕ} [NeZero N] (D : SystemDecodingOrder N)
    {α g : Fin N → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ : 0 ≤ ζ) (hρ : 0 < ρt) (n m : Fin N) :
    nomaDataRate D α g ζ ρt n m ≤ Real.logb 2 (1 + ρt * g 0) := by
  rw [nomaDataRate_def]
  have hsinr_nonneg : 0 ≤ nomaSINR D α g ζ ρt n m :=
    nomaSINR_nonneg D hα.nonneg hg.nonneg hζ hρ n m
  have hsinr_le : nomaSINR D α g ζ ρt n m ≤ ρt * g 0 :=
    nomaSINR_le_mul_gain_zero D hα hg hζ hρ n m
  exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)

/-- Upper bound on single-user secrecy rate across the feasible power allocation domain:
$R^o_{sn} \le \log_2(1 + \rho_t g(0))$. -/
theorem nomaSecrecyRate_le_logb_gain_zero (D : SystemDecodingOrder 3)
    {α g : Fin 3 → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ : 0 ≤ ζ) (hρ : 0 < ρt) (n : Fin 3) :
    nomaSecrecyRate D α g ζ ρt n ≤ Real.logb 2 (1 + ρt * g 0) := by
  rw [nomaSecrecyRate_def]
  have h0 : 0 ≤ Real.logb 2 (1 + ρt * g 0) :=
    Real.logb_nonneg one_lt_two (by linarith [mul_pos hρ (hg.pos 0)])
  have hself : nomaDataRate D α g ζ ρt n n ≤ Real.logb 2 (1 + ρt * g 0) :=
    nomaDataRate_le_logb_gain_zero D hα hg hζ hρ n n
  have heave : 0 ≤ maxEavesdropperRate D α g ζ ρt n := by
    fin_cases n
    · exact le_trans (nomaDataRate_nonneg D hα.nonneg hg.nonneg hζ hρ 0 1)
        (le_maxEavesdropperRate D α g ζ ρt (by decide))
    · exact le_trans (nomaDataRate_nonneg D hα.nonneg hg.nonneg hζ hρ 1 0)
        (le_maxEavesdropperRate D α g ζ ρt (by decide))
    · exact le_trans (nomaDataRate_nonneg D hα.nonneg hg.nonneg hζ hρ 2 0)
        (le_maxEavesdropperRate D α g ζ ρt (by decide))
  exact max_le h0 (by linarith)

/-- Upper bound on the 3-user sum secrecy rate across the feasible power allocation domain:
$\mathcal{R}^o_s \le 3 \log_2(1 + \rho_t g(0))$. -/
theorem sumSecrecyRate_le_three_mul_logb (D : SystemDecodingOrder 3)
    {α g : Fin 3 → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ : 0 ≤ ζ) (hρ : 0 < ρt) :
    sumSecrecyRate D α g ζ ρt ≤ 3 * Real.logb 2 (1 + ρt * g 0) := by
  rw [sumSecrecyRate_eq_add]
  have h0 := nomaSecrecyRate_le_logb_gain_zero D hα hg hζ hρ 0
  have h1 := nomaSecrecyRate_le_logb_gain_zero D hα hg hζ hρ 1
  have h2 := nomaSecrecyRate_le_logb_gain_zero D hα hg hζ hρ 2
  linarith

/-- The equal power share pair $(1/3, 1/3)$ satisfies the two-parameter constraints `IsValidPA2`. -/
theorem isValidPA2_one_third : IsValidPA2 (1 / 3) (1 / 3) := by
  rw [isValidPA2_iff_pos_and_add_lt_one]
  norm_num

/-- Set of achievable sum secrecy rates for Problem $(P3)$ under a fixed system decoding order
$D$. -/
def orderAchievableRates (D : SystemDecodingOrder 3) (g : Fin 3 → ℝ) (ζ ρt : ℝ) : Set ℝ :=
  {r : ℝ | ∃ α₁ α₂ : ℝ, IsValidPA2 α₁ α₂ ∧ r = sumSecrecyRate D (paFromPair α₁ α₂) g ζ ρt}

theorem orderAchievableRates_def (D : SystemDecodingOrder 3) (g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    orderAchievableRates D g ζ ρt =
      {r : ℝ | ∃ α₁ α₂ : ℝ, IsValidPA2 α₁ α₂ ∧ r = sumSecrecyRate D (paFromPair α₁ α₂) g ζ ρt} := by
  unfold orderAchievableRates; rfl

@[simp, grind =]
theorem mem_orderAchievableRates (D : SystemDecodingOrder 3) (g : Fin 3 → ℝ) (ζ ρt r : ℝ) :
    r ∈ orderAchievableRates D g ζ ρt ↔
      ∃ α₁ α₂ : ℝ, IsValidPA2 α₁ α₂ ∧ r = sumSecrecyRate D (paFromPair α₁ α₂) g ζ ρt := by
  rw [orderAchievableRates_def]; rfl

/-- The set of achievable sum secrecy rates for Problem $(P3)$ is nonempty for every decoding order
$D$. -/
theorem orderAchievableRates_nonempty (D : SystemDecodingOrder 3) (g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    (orderAchievableRates D g ζ ρt).Nonempty :=
  ⟨sumSecrecyRate D (paFromPair (1 / 3) (1 / 3)) g ζ ρt,
    (mem_orderAchievableRates _ _ _ _ _).mpr ⟨1 / 3, 1 / 3, isValidPA2_one_third, rfl⟩⟩

/-- Under sorted positive channel gains, $\zeta \ge 0$, and $\rho_t > 0$, the set of achievable sum
secrecy rates for Problem $(P3)$ is bounded above by $3 \log_2(1 + \rho_t g(0))$. -/
theorem bddAbove_orderAchievableRates (D : SystemDecodingOrder 3) {g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt) :
    BddAbove (orderAchievableRates D g ζ ρt) := by
  refine ⟨3 * Real.logb 2 (1 + ρt * g 0), ?_⟩
  rintro r hr
  rw [mem_orderAchievableRates] at hr
  rcases hr with ⟨α₁, α₂, hα, rfl⟩
  exact sumSecrecyRate_le_three_mul_logb D
    ((isValidPowerAlloc_paFromPair_iff α₁ α₂).mpr hα) hg hζ hρ

/-- Per-order optimal sum secrecy rate $\mathcal{R}^{o*}_s = \sup_{(\alpha_1, \alpha_2)}
\mathcal{R}^o_s(\alpha_1, \alpha_2)$ for Problem $(P3)$. -/
noncomputable def optimalOrderSumSecrecyRate (D : SystemDecodingOrder 3) (g : Fin 3 → ℝ)
    (ζ ρt : ℝ) : ℝ :=
  sSup (orderAchievableRates D g ζ ρt)

theorem optimalOrderSumSecrecyRate_def (D : SystemDecodingOrder 3) (g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    optimalOrderSumSecrecyRate D g ζ ρt = sSup (orderAchievableRates D g ζ ρt) := by
  unfold optimalOrderSumSecrecyRate; rfl

/-- Every feasible two-parameter power allocation $(\alpha_1, \alpha_2)$ achieves sum secrecy rate
at most the per-order optimal value $\mathcal{R}^{o*}_s$. -/
theorem sumSecrecyRate_le_optimalOrderSumSecrecyRate (D : SystemDecodingOrder 3)
    {α₁ α₂ : ℝ} (hα : IsValidPA2 α₁ α₂) {g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt) :
    sumSecrecyRate D (paFromPair α₁ α₂) g ζ ρt ≤ optimalOrderSumSecrecyRate D g ζ ρt := by
  rw [optimalOrderSumSecrecyRate_def]
  exact le_csSup (bddAbove_orderAchievableRates D hg hζ hρ)
    ((mem_orderAchievableRates _ _ _ _ _).mpr ⟨α₁, α₂, hα, rfl⟩)

/-- The per-order optimal sum secrecy rate $\mathcal{R}^{o*}_s$ is nonnegative under sorted
positive channel gains, $\zeta \ge 0$, and $\rho_t > 0$. -/
theorem optimalOrderSumSecrecyRate_nonneg (D : SystemDecodingOrder 3) {g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt) :
    0 ≤ optimalOrderSumSecrecyRate D g ζ ρt :=
  le_trans (sumSecrecyRate_nonneg D (paFromPair (1 / 3) (1 / 3)) g ζ ρt)
    (sumSecrecyRate_le_optimalOrderSumSecrecyRate D isValidPA2_one_third hg hζ hρ)

/-- The achievable sum secrecy rate set for $(P2)$ is nonempty. -/
theorem achievableSumSecrecyRatesP2_nonempty (g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    (achievableSumSecrecyRatesP2 g ζ ρt).Nonempty :=
  ⟨sumSecrecyRate suboptimalDecodingOrder (paFromPair (1 / 3) (1 / 3)) g ζ ρt,
    (mem_achievableSumSecrecyRatesP2 _ _ _ _).mpr
      ⟨suboptimalDecodingOrder, suboptimalDecodingOrder_mem_secureDecodingOrders,
        1 / 3, 1 / 3, isValidPA2_one_third, rfl⟩⟩

/-- Under sorted positive channel gains, $\zeta \ge 0$, and $\rho_t > 0$, the achievable sum
secrecy rate set for $(P2)$ is bounded above by $3 \log_2(1 + \rho_t g(0))$. -/
theorem bddAbove_achievableSumSecrecyRatesP2 {g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt) :
    BddAbove (achievableSumSecrecyRatesP2 g ζ ρt) := by
  refine ⟨3 * Real.logb 2 (1 + ρt * g 0), ?_⟩
  rintro r hr
  rw [mem_achievableSumSecrecyRatesP2] at hr
  rcases hr with ⟨D, _, α₁, α₂, hα, rfl⟩
  exact sumSecrecyRate_le_three_mul_logb D
    ((isValidPowerAlloc_paFromPair_iff α₁ α₂).mpr hα) hg hζ hρ

/-- Jointly optimal system sum secrecy rate
$\hat{\mathcal{R}}_s = \sup_{D \in \mathbb{S},\, (\alpha_1, \alpha_2)} \mathcal{R}^o_s(\alpha_1,
\alpha_2)$ for Problem $(P2)$. -/
noncomputable def jointOptimalSumSecrecyRate (g : Fin 3 → ℝ) (ζ ρt : ℝ) : ℝ :=
  sSup (achievableSumSecrecyRatesP2 g ζ ρt)

theorem jointOptimalSumSecrecyRate_def (g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    jointOptimalSumSecrecyRate g ζ ρt = sSup (achievableSumSecrecyRatesP2 g ζ ρt) := by
  unfold jointOptimalSumSecrecyRate; rfl

/-- The jointly optimal sum secrecy rate equals the supremum of Problem $(P1)$. -/
theorem jointOptimalSumSecrecyRate_eq_sSup_P1 (g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    jointOptimalSumSecrecyRate g ζ ρt = sSup (achievableSumSecrecyRatesP1 g ζ ρt) := by
  rw [jointOptimalSumSecrecyRate_def, achievableSumSecrecyRatesP1_eq_P2]

/-- The finite set $\mathbb{R} = \{\mathcal{R}^{o*}_s \mid \mathcal{D}_o \in \mathbb{S}\}$ of
per-order optimal sum secrecy rates over all Lemma 2 candidate decoding orders $\mathbb{S}$
(Section IV-D). -/
noncomputable def optimalOrderRateSet (g : Fin 3 → ℝ) (ζ ρt : ℝ) : Finset ℝ :=
  secureDecodingOrders.image (fun D ↦ optimalOrderSumSecrecyRate D g ζ ρt)

theorem optimalOrderRateSet_def (g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    optimalOrderRateSet g ζ ρt =
      secureDecodingOrders.image (fun D ↦ optimalOrderSumSecrecyRate D g ζ ρt) := by
  unfold optimalOrderRateSet; rfl

/-- The set $\mathbb{R}$ of per-order optimal sum secrecy rates over $\mathbb{S}$ is nonempty. -/
theorem optimalOrderRateSet_nonempty (g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    (optimalOrderRateSet g ζ ρt).Nonempty :=
  secureDecodingOrders_nonempty.image _

/-- Existence of an optimal secure decoding order $\hat{\mathcal{D}}_o \in \mathbb{S}$ maximizing
the per-order optimal sum secrecy rate $\mathcal{R}^{o*}_s$ over $\mathbb{S}$, and attaining the
maximum $\max_{\mathcal{D}_o \in \mathbb{S}}(\mathbb{R})$ (Eq. 11). -/
theorem exists_optimal_secureDecodingOrder (g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    ∃ D ∈ secureDecodingOrders,
      (∀ D' ∈ secureDecodingOrders,
        optimalOrderSumSecrecyRate D' g ζ ρt ≤ optimalOrderSumSecrecyRate D g ζ ρt) ∧
      optimalOrderSumSecrecyRate D g ζ ρt =
        (optimalOrderRateSet g ζ ρt).max' (optimalOrderRateSet_nonempty g ζ ρt) := by
  have hS : (optimalOrderRateSet g ζ ρt).Nonempty := optimalOrderRateSet_nonempty g ζ ρt
  have hmem : (optimalOrderRateSet g ζ ρt).max' hS ∈ optimalOrderRateSet g ζ ρt :=
    Finset.max'_mem _ hS
  have hmem' : (optimalOrderRateSet g ζ ρt).max' hS ∈
      secureDecodingOrders.image (fun D ↦ optimalOrderSumSecrecyRate D g ζ ρt) := by
    rwa [← optimalOrderRateSet_def]
  rcases Finset.mem_image.mp hmem' with ⟨D, hD, hD_eq⟩
  refine ⟨D, hD, ?_, hD_eq⟩
  intro D' hD'
  rw [hD_eq]
  have hmemD' : optimalOrderSumSecrecyRate D' g ζ ρt ∈ optimalOrderRateSet g ζ ρt := by
    rw [optimalOrderRateSet_def]
    exact Finset.mem_image_of_mem _ hD'
  exact Finset.le_max' (optimalOrderRateSet g ζ ρt) _ hmemD'

/-- Every feasible pair $(D, (\alpha_1, \alpha_2))$ with $D \in \mathbb{S}$ and
`IsValidPA2 α₁ α₂` achieves sum secrecy rate at most `jointOptimalSumSecrecyRate`. -/
theorem le_jointOptimalSumSecrecyRate {D : SystemDecodingOrder 3} (hD : D ∈ secureDecodingOrders)
    {α₁ α₂ : ℝ} (hα : IsValidPA2 α₁ α₂) {g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt) :
    sumSecrecyRate D (paFromPair α₁ α₂) g ζ ρt ≤ jointOptimalSumSecrecyRate g ζ ρt := by
  rw [jointOptimalSumSecrecyRate_def]
  exact le_csSup (bddAbove_achievableSumSecrecyRatesP2 hg hζ hρ)
    ((mem_achievableSumSecrecyRatesP2 _ _ _ _).mpr ⟨D, hD, α₁, α₂, hα, rfl⟩)

/-- For every secure decoding order $D \in \mathbb{S}$, its per-order optimal sum secrecy rate
$\mathcal{R}^{o*}_s$ is at most the jointly optimal sum secrecy rate $\hat{\mathcal{R}}_s$. -/
theorem optimalOrderSumSecrecyRate_le_jointOptimalSumSecrecyRate {D : SystemDecodingOrder 3}
    (hD : D ∈ secureDecodingOrders) {g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt) :
    optimalOrderSumSecrecyRate D g ζ ρt ≤ jointOptimalSumSecrecyRate g ζ ρt := by
  rw [optimalOrderSumSecrecyRate_def]
  refine csSup_le (orderAchievableRates_nonempty D g ζ ρt) ?_
  rintro r hr
  rw [mem_orderAchievableRates] at hr
  rcases hr with ⟨α₁, α₂, hα, rfl⟩
  exact le_jointOptimalSumSecrecyRate hD hα hg hζ hρ

/-- Two-stage joint optimization theorem: there exists an optimal secure decoding order
$\hat{\mathcal{D}}_o \in \mathbb{S}$ whose per-order optimal sum secrecy rate $\mathcal{R}^{o*}_s$
equals the jointly optimal sum secrecy rate $\hat{\mathcal{R}}_s$. -/
theorem exists_secureDecodingOrder_eq_jointOptimalSumSecrecyRate {g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt) :
    ∃ D ∈ secureDecodingOrders,
      optimalOrderSumSecrecyRate D g ζ ρt = jointOptimalSumSecrecyRate g ζ ρt := by
  obtain ⟨D, hD, hmax, _⟩ := exists_optimal_secureDecodingOrder g ζ ρt
  refine ⟨D, hD, le_antisymm
    (optimalOrderSumSecrecyRate_le_jointOptimalSumSecrecyRate hD hg hζ hρ) ?_⟩
  rw [jointOptimalSumSecrecyRate_def]
  refine csSup_le (achievableSumSecrecyRatesP2_nonempty g ζ ρt) ?_
  rintro r hr
  rw [mem_achievableSumSecrecyRatesP2] at hr
  rcases hr with ⟨D', hD', α₁, α₂, hα, rfl⟩
  exact le_trans
    (sumSecrecyRate_le_optimalOrderSumSecrecyRate D' hα hg hζ hρ)
    (hmax D' hD')

/-- Exact identity $\hat{\mathcal{R}}_s = \max_{\mathcal{D}_o \in \mathbb{S}}(\mathbb{R})$
between the jointly optimal sum secrecy rate and the maximum over the per-order optimal rate set
$\mathbb{R}$ (Eq. 12). -/
theorem jointOptimalSumSecrecyRate_eq_max_optimalOrderRateSet {g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt) :
    jointOptimalSumSecrecyRate g ζ ρt =
      (optimalOrderRateSet g ζ ρt).max' (optimalOrderRateSet_nonempty g ζ ρt) := by
  obtain ⟨D, hD, hmax, hmax_eq⟩ := exists_optimal_secureDecodingOrder g ζ ρt
  obtain ⟨D', hD', hjoint⟩ := exists_secureDecodingOrder_eq_jointOptimalSumSecrecyRate hg hζ hρ
  have hle₁ : optimalOrderSumSecrecyRate D' g ζ ρt ≤ optimalOrderSumSecrecyRate D g ζ ρt :=
    hmax D' hD'
  have hle₂ : optimalOrderSumSecrecyRate D g ζ ρt ≤ jointOptimalSumSecrecyRate g ζ ρt :=
    optimalOrderSumSecrecyRate_le_jointOptimalSumSecrecyRate hD hg hζ hρ
  rw [hjoint] at hle₁
  exact (le_antisymm hle₂ hle₁).symm.trans hmax_eq

/-! ### Case-1 Erratum on Section V-B (`WCNC_draft.tex:279`): $(P3)$ Unattained & Non-Unique -/

/-- The system decoding order $\mathcal{D}_{55} = \mathrm{algo1SystemDecodingOrder}\, 54$ belongs
to `secureDecodingOrders` ($\mathbb{S}$). -/
theorem algo1SystemDecodingOrder_54_mem_secureDecodingOrders :
    algo1SystemDecodingOrder ⟨54, by decide⟩ ∈ secureDecodingOrders := by
  rw [mem_secureDecodingOrders, ← algo2Check_eq_true_iff]
  decide

/-- Under $\mathcal{D}_{55}$, user $U_2$ (`1`) has identically zero secrecy rate for all valid
parameters ($\alpha, g, \zeta, \rho_t$) with $0 \le \zeta \le 1$. -/
theorem nomaSecrecyRate_algo1SystemDecodingOrder_54_one_eq_zero
    {α g : Fin 3 → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hρ : 0 < ρt) :
    nomaSecrecyRate (algo1SystemDecodingOrder ⟨54, by decide⟩) α g ζ ρt 1 = 0 :=
  nomaSecrecyRate_eq_zero_of_lt_of_decodedBefore_subset hα hg hζ₀ hζ₁ hρ (m := 0) (by decide)
    (by decide)

/-- Under $\mathcal{D}_{55}$, user $U_3$ (`2`) has identically zero secrecy rate for all valid
parameters ($\alpha, g, \zeta, \rho_t$) with $0 \le \zeta \le 1$. -/
theorem nomaSecrecyRate_algo1SystemDecodingOrder_54_two_eq_zero
    {α g : Fin 3 → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hρ : 0 < ρt) :
    nomaSecrecyRate (algo1SystemDecodingOrder ⟨54, by decide⟩) α g ζ ρt 2 = 0 :=
  nomaSecrecyRate_eq_zero_of_lt_of_decodedBefore_subset hα hg hζ₀ hζ₁ hρ (m := 0) (by decide)
    (by decide)

private theorem sicInterferenceFactor_order54_zero (a₁ a₂ ζ : ℝ) :
    (sicInterferenceFactor (algo1SystemDecodingOrder ⟨54, by decide⟩) (paFromPair a₁ a₂) ζ 0 0 =
      1 - a₁) ∧
    (sicInterferenceFactor (algo1SystemDecodingOrder ⟨54, by decide⟩) (paFromPair a₁ a₂) ζ 0 1 =
      ζ * (1 - a₁)) ∧
    (sicInterferenceFactor (algo1SystemDecodingOrder ⟨54, by decide⟩) (paFromPair a₁ a₂) ζ 0 2 =
      1 - a₁) := by
  let D := algo1SystemDecodingOrder ⟨54, by decide⟩
  have hb0 : decodedBefore D 0 0 = ∅ := by decide
  have ha0 : decodedAfter D 0 0 = {1, 2} := by decide
  have hb1 : decodedBefore D 1 0 = {1, 2} := by decide
  have ha1 : decodedAfter D 1 0 = ∅ := by decide
  have hb2 : decodedBefore D 2 0 = ∅ := by decide
  have ha2 : decodedAfter D 2 0 = {1, 2} := by decide
  simp only [sicInterferenceFactor_def, D, hb0, ha0, hb1, ha1, hb2, ha2, Finset.mem_singleton,
    Fin.isValue, Fin.reduceEq, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
    Finset.sum_empty, paFromPair_one, paFromPair_two, mul_zero, zero_add, add_zero]
  refine ⟨by ring, by ring, by ring⟩

private theorem sumSecrecyRate_order54_eq_user0 {a₁ a₂ : ℝ} (ha : IsValidPA2 a₁ a₂)
    {g : Fin 3 → ℝ} {ζ ρt : ℝ} (hg : IsSortedChannelGains g) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1)
    (hρ : 0 < ρt) :
    sumSecrecyRate (algo1SystemDecodingOrder ⟨54, by decide⟩) (paFromPair a₁ a₂) g ζ ρt =
      nomaSecrecyRate (algo1SystemDecodingOrder ⟨54, by decide⟩) (paFromPair a₁ a₂) g ζ ρt 0 := by
  have hα := (isValidPowerAlloc_paFromPair_iff a₁ a₂).mpr ha
  rw [sumSecrecyRate_eq_add,
    nomaSecrecyRate_algo1SystemDecodingOrder_54_one_eq_zero hα hg hζ₀ hζ₁ hρ,
    nomaSecrecyRate_algo1SystemDecodingOrder_54_two_eq_zero hα hg hζ₀ hζ₁ hρ,
    add_zero, add_zero]

/-- Under $\mathcal{D}_{55} \in \mathbb{S}$, for every sorted channel profile $g$, residual factor
$0 \le \zeta \le 1$, and $\rho_t > 0$, the sum secrecy rate $\mathcal{R}^{55}_s$ over the
two-parameter feasible domain `IsValidPA2` depends solely on $\alpha_1$ and is completely
independent of $\alpha_2$. -/
theorem sumSecrecyRate_algo1SystemDecodingOrder_54_paFromPair_indep {g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hg : IsSortedChannelGains g) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hρ : 0 < ρt)
    {a₁ a₂ a₂' : ℝ} (ha : IsValidPA2 a₁ a₂) (ha' : IsValidPA2 a₁ a₂') :
    sumSecrecyRate (algo1SystemDecodingOrder ⟨54, by decide⟩) (paFromPair a₁ a₂) g ζ ρt =
      sumSecrecyRate (algo1SystemDecodingOrder ⟨54, by decide⟩) (paFromPair a₁ a₂') g ζ ρt := by
  rw [sumSecrecyRate_order54_eq_user0 ha hg hζ₀ hζ₁ hρ,
    sumSecrecyRate_order54_eq_user0 ha' hg hζ₀ hζ₁ hρ]
  obtain ⟨h00, h01, h02⟩ := sicInterferenceFactor_order54_zero a₁ a₂ ζ
  obtain ⟨h00', h01', h02'⟩ := sicInterferenceFactor_order54_zero a₁ a₂' ζ
  have hrate : ∀ m : Fin 3,
      nomaDataRate (algo1SystemDecodingOrder ⟨54, by decide⟩) (paFromPair a₁ a₂) g ζ ρt 0 m =
        nomaDataRate (algo1SystemDecodingOrder ⟨54, by decide⟩)
          (paFromPair a₁ a₂') g ζ ρt 0 m := by
    intro m
    rw [nomaDataRate_def, nomaDataRate_def, nomaSINR_def, nomaSINR_def, paFromPair_zero,
      paFromPair_zero]
    rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · rw [h00, h00']
    · rw [h01, h01']
    · rw [h02, h02']
  have hmax :
      maxEavesdropperRate (algo1SystemDecodingOrder ⟨54, by decide⟩)
          (paFromPair a₁ a₂) g ζ ρt 0 =
        maxEavesdropperRate (algo1SystemDecodingOrder ⟨54, by decide⟩)
          (paFromPair a₁ a₂') g ζ ρt 0 := by
    rw [maxEavesdropperRate_def, maxEavesdropperRate_def]
    exact Finset.sup'_congr (eavesdropperSet_nonempty 0) rfl fun m _ ↦ hrate m
  rw [nomaSecrecyRate_def, nomaSecrecyRate_def, hrate 0, hmax]

/-- For every valid channel profile $g$, $0 \le \zeta \le 1$, and $\rho_t > 0$, Problem $(P3)$
under $\mathcal{D}_{55} \in \mathbb{S}$ never admits a unique optimal power allocation in
`IsValidPA2`, refuting the uniqueness claim in `WCNC_draft.tex:279`. -/
theorem not_existsUnique_optimalPA_algo1SystemDecodingOrder_54 {g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hg : IsSortedChannelGains g) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hρ : 0 < ρt) :
    ¬ ∃! p : ℝ × ℝ, IsValidPA2 p.1 p.2 ∧
      sumSecrecyRate (algo1SystemDecodingOrder ⟨54, by decide⟩)
          (paFromPair p.1 p.2) g ζ ρt =
        optimalOrderSumSecrecyRate (algo1SystemDecodingOrder ⟨54, by decide⟩) g ζ ρt := by
  rintro ⟨⟨a₁, a₂⟩, ⟨ha, heq⟩, huniq⟩
  let a₂' : ℝ := if a₂ = (1 - a₁) / 2 then (1 - a₁) / 3 else (1 - a₁) / 2
  have ha' : IsValidPA2 a₁ a₂' := by
    rw [isValidPA2_iff_pos_and_add_lt_one]
    have h1p : 0 < a₁ := ha.left_pos
    have h1l : a₁ < 1 := ha.left_lt_one
    by_cases h : a₂ = (1 - a₁) / 2
    · simp only [a₂', h, ↓reduceIte]
      exact ⟨h1p, by linarith, by linarith⟩
    · simp only [a₂', h, ↓reduceIte]
      exact ⟨h1p, by linarith, by linarith⟩
  have heq' :
      sumSecrecyRate (algo1SystemDecodingOrder ⟨54, by decide⟩)
          (paFromPair a₁ a₂') g ζ ρt =
        optimalOrderSumSecrecyRate (algo1SystemDecodingOrder ⟨54, by decide⟩) g ζ ρt := by
    rw [← sumSecrecyRate_algo1SystemDecodingOrder_54_paFromPair_indep hg hζ₀ hζ₁ hρ ha ha']
    exact heq
  have hp_eq := huniq (a₁, a₂') ⟨ha', heq'⟩
  have ha₂_eq : a₂' = a₂ := congrArg Prod.snd hp_eq
  by_cases h : a₂ = (1 - a₁) / 2
  · simp only [a₂', h, ↓reduceIte] at ha₂_eq
    linarith [ha.left_lt_one]
  · simp only [a₂', h, ↓reduceIte] at ha₂_eq
    exact h ha₂_eq.symm

private theorem order54_sinr_eval {a₁ a₂ : ℝ} (ha : IsValidPA2 a₁ a₂) :
    (nomaSINR (algo1SystemDecodingOrder ⟨54, by decide⟩) (paFromPair a₁ a₂) ![3, 2, 1]
        (1 / 10) 10 0 0 = (30 * a₁) / (31 - 30 * a₁)) ∧
    (nomaSINR (algo1SystemDecodingOrder ⟨54, by decide⟩) (paFromPair a₁ a₂) ![3, 2, 1]
        (1 / 10) 10 0 1 = (20 * a₁) / (3 - 2 * a₁)) ∧
    (nomaSINR (algo1SystemDecodingOrder ⟨54, by decide⟩) (paFromPair a₁ a₂) ![3, 2, 1]
        (1 / 10) 10 0 2 = (10 * a₁) / (11 - 10 * a₁)) := by
  have h1l : a₁ < 1 := ha.left_lt_one
  obtain ⟨h00, h01, h02⟩ := sicInterferenceFactor_order54_zero a₁ a₂ (1 / 10)
  simp only [nomaSINR_def, h00, h01, h02, paFromPair_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  refine ⟨?_, ?_, ?_⟩ <;> (rw [div_eq_div_iff (by linarith) (by linarith)]; ring)

private theorem order54_rate_eval {a₁ a₂ : ℝ} (ha : IsValidPA2 a₁ a₂) :
    sumSecrecyRate (algo1SystemDecodingOrder ⟨54, by decide⟩) (paFromPair a₁ a₂) ![3, 2, 1]
        (1 / 10) 10 =
      max 0 (Real.logb 2 ((31 * (3 - 2 * a₁)) / ((31 - 30 * a₁) * (3 + 18 * a₁)))) := by
  let D := algo1SystemDecodingOrder ⟨54, by decide⟩
  have hα := (isValidPowerAlloc_paFromPair_iff a₁ a₂).mpr ha
  have hg := isSortedChannelGains_three_two_one
  rw [sumSecrecyRate_order54_eq_user0 ha hg (by norm_num) (by norm_num) (by norm_num)]
  obtain ⟨s00, s01, s02⟩ := order54_sinr_eval ha
  have h1p : 0 < a₁ := ha.left_pos
  have h1l : a₁ < 1 := ha.left_lt_one
  have h21 : nomaSINR D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 2 ≤
      nomaSINR D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 1 := by
    rw [s02, s01, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have heve :
      maxEavesdropperRate D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 =
        nomaDataRate D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 1 := by
    refine le_antisymm ?_ (le_maxEavesdropperRate D _ _ _ _ (by decide))
    rw [maxEavesdropperRate_le_iff]
    intro m hm
    rw [nomaDataRate_le_nomaDataRate_iff
      (nomaSINR_nonneg D hα.nonneg hg.nonneg (by norm_num) (by norm_num) 0 m)
      (nomaSINR_nonneg D hα.nonneg hg.nonneg (by norm_num) (by norm_num) 0 1)]
    fin_cases m
    · exact absurd rfl hm
    · exact le_rfl
    · exact h21
  have hden0 : 0 < 31 - 30 * a₁ := by linarith
  have hden1 : 0 < 3 - 2 * a₁ := by linarith
  have hden2 : 0 < 3 + 18 * a₁ := by linarith
  have hpos0 : 1 + nomaSINR D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 0 ≠ 0 := by
    rw [s00]
    exact ne_of_gt (by positivity)
  have hpos1 : 1 + nomaSINR D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 1 ≠ 0 := by
    rw [s01]
    exact ne_of_gt (by positivity)
  have hratio :
      (1 + nomaSINR D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 0) /
          (1 + nomaSINR D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 1) =
        (31 * (3 - 2 * a₁)) / ((31 - 30 * a₁) * (3 + 18 * a₁)) := by
    have h1 : 1 + 30 * a₁ / (31 - 30 * a₁) = 31 / (31 - 30 * a₁) := by
      rw [one_add_div hden0.ne']; ring
    have h2 : 1 + 20 * a₁ / (3 - 2 * a₁) = (3 + 18 * a₁) / (3 - 2 * a₁) := by
      rw [one_add_div hden1.ne']; ring
    rw [s00, s01, h1, h2, div_eq_iff (div_ne_zero hden2.ne' hden1.ne'), div_mul_div_comm,
      div_eq_div_iff hden0.ne' (mul_ne_zero (mul_ne_zero hden0.ne' hden2.ne') hden1.ne')]
    ring
  rw [nomaSecrecyRate_def, heve, nomaDataRate_def, nomaDataRate_def,
    ← Real.logb_div hpos0 hpos1, hratio]

/-- For every feasible power allocation $(\alpha_1, \alpha_2)$ in `IsValidPA2`, the sum secrecy
rate under $\mathcal{D}_{55}$ at $g = (3, 2, 1)$, $\zeta = 1/10$, $\rho_t = 10$ is strictly below
$\log_2(31 / 21)$. -/
theorem sumSecrecyRate_algo1SystemDecodingOrder_54_lt_logb_31_21 {a₁ a₂ : ℝ}
    (ha : IsValidPA2 a₁ a₂) :
    sumSecrecyRate (algo1SystemDecodingOrder ⟨54, by decide⟩) (paFromPair a₁ a₂) ![3, 2, 1]
        (1 / 10) 10 <
      Real.logb 2 (31 / 21) := by
  rw [order54_rate_eval ha, max_lt_iff]
  have h1p : 0 < a₁ := ha.left_pos
  have h1l : a₁ < 1 := ha.left_lt_one
  refine ⟨(Real.logb_pos_iff one_lt_two (by norm_num)).mpr (by norm_num), ?_⟩
  have hlt :
      (31 * (3 - 2 * a₁)) / ((31 - 30 * a₁) * (3 + 18 * a₁)) < 31 / 21 := by
    rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (by norm_num)]
    nlinarith
  exact (Real.logb_lt_logb_iff one_lt_two
    (div_pos (mul_pos (by norm_num) (by linarith)) (mul_pos (by linarith) (by linarith)))
    (by norm_num)).mpr hlt

/-- Exact value $\mathcal{R}^{55*}_s = \log_2(31 / 21)$ of the Problem $(P3)$ supremum under
$\mathcal{D}_{55}$ at $g = (3, 2, 1)$, $\zeta = 1/10$, $\rho_t = 10$. -/
theorem optimalOrderSumSecrecyRate_algo1SystemDecodingOrder_54_concrete :
    optimalOrderSumSecrecyRate (algo1SystemDecodingOrder ⟨54, by decide⟩) ![3, 2, 1]
        (1 / 10) 10 =
      Real.logb 2 (31 / 21) := by
  let D := algo1SystemDecodingOrder ⟨54, by decide⟩
  have hg := isSortedChannelGains_three_two_one
  refine le_antisymm ?_ ?_
  · rw [optimalOrderSumSecrecyRate_def]
    refine csSup_le (orderAchievableRates_nonempty D ![3, 2, 1] (1 / 10) 10) ?_
    rintro r hr
    rw [mem_orderAchievableRates] at hr
    rcases hr with ⟨a₁, a₂, ha, rfl⟩
    exact le_of_lt (sumSecrecyRate_algo1SystemDecodingOrder_54_lt_logb_31_21 ha)
  · let F : ℝ → ℝ :=
      fun t ↦ Real.logb 2 ((31 * (3 - 2 * t)) / ((31 - 30 * t) * (3 + 18 * t)))
    have hcont : ContinuousAt F 1 := by
      have hden : ((31 - 30 * (1 : ℝ)) * (3 + 18 * 1)) ≠ 0 := by norm_num
      have harg_pos :
          0 < (31 * (3 - 2 * (1 : ℝ))) / ((31 - 30 * 1) * (3 + 18 * 1)) := by
        norm_num
      have hdiv :
          ContinuousAt (fun t : ℝ ↦ (31 * (3 - 2 * t)) / ((31 - 30 * t) * (3 + 18 * t))) 1 :=
        ContinuousAt.div
          (continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)))
          ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul
            (continuousAt_const.add (continuousAt_const.mul continuousAt_id)))
          hden
      have hlog :
          ContinuousAt (Real.logb 2)
            ((fun t : ℝ ↦ (31 * (3 - 2 * t)) / ((31 - 30 * t) * (3 + 18 * t))) 1) :=
        Real.continuousAt_logb harg_pos.ne'
      exact ContinuousAt.comp
        (f := fun t : ℝ ↦ (31 * (3 - 2 * t)) / ((31 - 30 * t) * (3 + 18 * t))) hlog hdiv
    have htend : Filter.Tendsto F (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.logb 2 (31 / 21))) := by
      have hval : F 1 = Real.logb 2 (31 / 21) := by
        dsimp [F]
        norm_num
      rw [← hval]
      exact hcont.continuousWithinAt
    have hle_ev :
        ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1),
          F t ≤ optimalOrderSumSecrecyRate D ![3, 2, 1] (1 / 10) 10 := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (53 / 54 : ℝ) < 1)] with t ht
      have ha : IsValidPA2 t ((1 - t) / 2) := by
        rw [isValidPA2_iff_pos_and_add_lt_one]
        exact ⟨by linarith [ht.1], by linarith [ht.2], by linarith [ht.2]⟩
      have hlog_pos : 0 ≤ F t := by
        dsimp [F]
        refine Real.logb_nonneg one_lt_two ?_
        rw [one_le_div (mul_pos (by linarith [ht.2]) (by linarith [ht.1]))]
        nlinarith [ht.1, ht.2]
      have hrate :
          F t = sumSecrecyRate D (paFromPair t ((1 - t) / 2)) ![3, 2, 1] (1 / 10) 10 := by
        rw [order54_rate_eval ha, max_eq_right hlog_pos]
      rw [hrate]
      exact sumSecrecyRate_le_optimalOrderSumSecrecyRate D ha hg (by norm_num) (by norm_num)
    exact le_of_tendsto htend hle_ev

/-- Under $\mathcal{D}_{55} \in \mathbb{S}$ at $g = (3, 2, 1)$, $\zeta = 1/10$, $\rho_t = 10$,
the Problem $(P3)$ supremum $\mathcal{R}^{55*}_s$ is strictly unattained on the open feasible
simplex `IsValidPA2`, refuting the existence claim in `WCNC_draft.tex:279`. -/
theorem not_exists_optimalPA_algo1SystemDecodingOrder_54 :
    ¬ ∃ p : ℝ × ℝ, IsValidPA2 p.1 p.2 ∧
      sumSecrecyRate (algo1SystemDecodingOrder ⟨54, by decide⟩) (paFromPair p.1 p.2)
          ![3, 2, 1] (1 / 10) 10 =
        optimalOrderSumSecrecyRate (algo1SystemDecodingOrder ⟨54, by decide⟩)
          ![3, 2, 1] (1 / 10) 10 := by
  rintro ⟨⟨a₁, a₂⟩, ha, heq⟩
  rw [optimalOrderSumSecrecyRate_algo1SystemDecodingOrder_54_concrete] at heq
  exact (ne_of_lt (sumSecrecyRate_algo1SystemDecodingOrder_54_lt_logb_31_21 ha)) heq

/-- Case-1 refutation of `WCNC_draft.tex:279`: it is false that every secure decoding order
$D \in \mathbb{S}$ admits an optimal (or unique optimal) two-parameter power allocation in `(P3)`
over $(C3)$–$(C5)$. -/
theorem not_forall_secureDecodingOrder_exists_unique_optimalPA :
    (¬ ∀ D ∈ secureDecodingOrders,
      ∃ p : ℝ × ℝ, IsValidPA2 p.1 p.2 ∧
        sumSecrecyRate D (paFromPair p.1 p.2) ![3, 2, 1] (1 / 10) 10 =
          optimalOrderSumSecrecyRate D ![3, 2, 1] (1 / 10) 10) ∧
    (¬ ∀ {g : Fin 3 → ℝ} {ζ ρt : ℝ}, IsSortedChannelGains g → 0 ≤ ζ → ζ ≤ 1 → 0 < ρt →
      ∀ D ∈ secureDecodingOrders,
        ∃! p : ℝ × ℝ, IsValidPA2 p.1 p.2 ∧
          sumSecrecyRate D (paFromPair p.1 p.2) g ζ ρt = optimalOrderSumSecrecyRate D g ζ ρt) :=
  ⟨fun h ↦ not_exists_optimalPA_algo1SystemDecodingOrder_54
      (h _ algo1SystemDecodingOrder_54_mem_secureDecodingOrders),
   fun h ↦ not_existsUnique_optimalPA_algo1SystemDecodingOrder_54
      isSortedChannelGains_three_two_one (by norm_num) (by norm_num) (by norm_num)
      (h (g := ![3, 2, 1]) (ζ := 1 / 10) (ρt := 10)
        isSortedChannelGains_three_two_one (by norm_num) (by norm_num) (by norm_num)
        _ algo1SystemDecodingOrder_54_mem_secureDecodingOrders)⟩

private theorem suboptimal_equalThirds_sumSecrecyRate :
    sumSecrecyRate suboptimalDecodingOrder (paFromPair (1 / 3) (1 / 3)) ![3, 2, 1] (1 / 10) 10 =
      Real.logb 2 (1677 / 154) := by
  have hpa : paFromPair (1 / 3) (1 / 3) = ![1 / 3, 1 / 3, 1 / 3] := by
    funext n; fin_cases n <;> simp; norm_num
  have hα : IsValidPowerAlloc ![1 / 3, 1 / 3, 1 / 3] := isValidPowerAlloc_equalThirds
  have hg := isSortedChannelGains_three_two_one
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ :=
    sicInterferenceFactor_suboptimalDecodingOrder_equalThirds
  have hsinr : ∀ n m : Fin 3,
      0 ≤ nomaSINR suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1] (1 / 10) 10 n m :=
    nomaSINR_nonneg suboptimalDecodingOrder hα.nonneg hg.nonneg (by norm_num) (by norm_num)
  have hrate_eq : ∀ {n m₁ m₂ : Fin 3} (hm₁ : m₁ ≠ n) (hm₂ : m₂ ≠ n) (hne : m₁ ≠ m₂),
      nomaSINR suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1] (1 / 10) 10 n m₂ ≤
        nomaSINR suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1] (1 / 10) 10 n m₁ →
      nomaSINR suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1] (1 / 10) 10 n m₁ ≤
        nomaSINR suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1] (1 / 10) 10 n n →
      ∀ r : ℝ,
        (1 + nomaSINR suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1] (1 / 10) 10 n n) /
            (1 + nomaSINR suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1]
              (1 / 10) 10 n m₁) = r →
        nomaSecrecyRate suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1] (1 / 10) 10 n =
          Real.logb 2 r := by
    intro n m₁ m₂ hm₁ hm₂ hne h12 hself r hr
    have heve :
        maxEavesdropperRate suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1]
            (1 / 10) 10 n =
          nomaDataRate suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1]
            (1 / 10) 10 n m₁ := by
      refine le_antisymm ?_ (le_maxEavesdropperRate _ _ _ _ _ hm₁)
      rw [maxEavesdropperRate_le_iff]
      intro m hm
      rw [nomaDataRate_le_nomaDataRate_iff (hsinr n m) (hsinr n m₁)]
      have hcases : m = m₁ ∨ m = m₂ := by
        fin_cases n <;> fin_cases m₁ <;> fin_cases m₂ <;> fin_cases m <;> simp_all
      rcases hcases with rfl | rfl <;> [exact le_rfl; exact h12]
    have hle :
        nomaDataRate suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1] (1 / 10) 10 n m₁ ≤
          nomaDataRate suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1]
            (1 / 10) 10 n n := by
      rw [nomaDataRate_le_nomaDataRate_iff (hsinr n m₁) (hsinr n n)]
      exact hself
    rw [nomaSecrecyRate_def, heve, max_eq_right (sub_nonneg.mpr hle), nomaDataRate_def,
      nomaDataRate_def, ← Real.logb_div
        (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (hsinr n n)))
        (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (hsinr n m₁))),
      hr]
  have s00 : nomaSINR suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1] (1 / 10) 10 0 0 =
      10 / 3 := by rw [nomaSINR_def, h00]; norm_num
  have s01 : nomaSINR suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1] (1 / 10) 10 0 1 =
      20 / 43 := by rw [nomaSINR_def, h01]; norm_num
  have s02 : nomaSINR suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1] (1 / 10) 10 0 2 =
      10 / 23 := by rw [nomaSINR_def, h02]; norm_num
  have s10 : nomaSINR suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1] (1 / 10) 10 1 0 =
      10 / 21 := by rw [nomaSINR_def, h10]; norm_num
  have s11 : nomaSINR suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1] (1 / 10) 10 1 1 =
      20 / 7 := by rw [nomaSINR_def, h11]; norm_num
  have s12 : nomaSINR suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1] (1 / 10) 10 1 2 =
      5 / 7 := by rw [nomaSINR_def, h12]; norm_num
  have s20 : nomaSINR suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1] (1 / 10) 10 2 0 =
      5 / 6 := by rw [nomaSINR_def, h20]; norm_num
  have s21 : nomaSINR suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1] (1 / 10) 10 2 1 =
      4 / 5 := by rw [nomaSINR_def, h21]; norm_num
  have s22 : nomaSINR suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1] (1 / 10) 10 2 2 =
      2 := by rw [nomaSINR_def, h22]; norm_num
  have r0 := hrate_eq (n := 0) (m₁ := 1) (m₂ := 2) (by decide) (by decide) (by decide)
    (by rw [s02, s01]; norm_num) (by rw [s01, s00]; norm_num) (559 / 189)
    (by rw [s00, s01]; norm_num)
  have r1 := hrate_eq (n := 1) (m₁ := 2) (m₂ := 0) (by decide) (by decide) (by decide)
    (by rw [s10, s12]; norm_num) (by rw [s12, s11]; norm_num) (9 / 4)
    (by rw [s11, s12]; norm_num)
  have r2 := hrate_eq (n := 2) (m₁ := 0) (m₂ := 1) (by decide) (by decide) (by decide)
    (by rw [s21, s20]; norm_num) (by rw [s20, s22]; norm_num) (18 / 11)
    (by rw [s22, s20]; norm_num)
  rw [hpa, sumSecrecyRate_eq_add, r0, r1, r2,
    ← Real.logb_mul (by norm_num) (by norm_num),
    ← Real.logb_mul (by norm_num) (by norm_num)]
  norm_num

private theorem suboptimal_boundary_lt {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hsum : a₁ + a₂ ≤ 1) (hbd : a₁ = 0 ∨ a₂ = 0 ∨ a₁ + a₂ = 1) :
    sumSecrecyRate suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 <
      Real.logb 2 (1677 / 154) := by
  let D := suboptimalDecodingOrder
  have hα : ∀ i, 0 ≤ paFromPair a₁ a₂ i := fun i ↦ by
    fin_cases i <;> simp <;> linarith
  have hg := isSortedChannelGains_three_two_one.nonneg
  have hsinr : ∀ n m : Fin 3,
      0 ≤ nomaSINR D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n m :=
    nomaSINR_nonneg D hα hg (by norm_num) (by norm_num)
  have hrate_nonneg : ∀ n m : Fin 3,
      0 ≤ nomaDataRate D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n m :=
    nomaDataRate_nonneg D hα hg (by norm_num) (by norm_num)
  have huser_le_ratio : ∀ n m : Fin 3, m ≠ n → ∀ C : ℝ, 1 ≤ C →
      (1 + nomaSINR D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n n) /
          (1 + nomaSINR D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n m) ≤ C →
      nomaSecrecyRate D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n ≤ Real.logb 2 C := by
    intro n m hm C hC hrat
    rw [nomaSecrecyRate_def, max_le_iff]
    refine ⟨Real.logb_nonneg one_lt_two hC, ?_⟩
    have hlog_le :
        nomaDataRate D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n n -
            nomaDataRate D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n m ≤
          Real.logb 2 C := by
      have hp1 : 0 < 1 + nomaSINR D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n n := by
        linarith [hsinr n n]
      have hp2 : 0 < 1 + nomaSINR D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n m := by
        linarith [hsinr n m]
      rw [nomaDataRate_def, nomaDataRate_def, ← Real.logb_div hp1.ne' hp2.ne']
      exact Real.logb_le_logb_of_le one_lt_two (div_pos hp1 hp2) hrat
    have heave := le_maxEavesdropperRate D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 hm
    linarith
  have hzero_of_pa : ∀ n : Fin 3, paFromPair a₁ a₂ n = 0 →
      nomaSecrecyRate D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n = 0 := by
    intro n hpn
    have hs : nomaSINR D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n n = 0 := by
      rw [nomaSINR_def, hpn, zero_mul, zero_div]
    rw [nomaSecrecyRate_eq_zero_iff, nomaDataRate_def, hs, add_zero, Real.logb_one]
    fin_cases n
    · exact le_trans (hrate_nonneg 0 1) (le_maxEavesdropperRate D _ _ _ _ (by decide))
    · exact le_trans (hrate_nonneg 1 0) (le_maxEavesdropperRate D _ _ _ _ (by decide))
    · exact le_trans (hrate_nonneg 2 0) (le_maxEavesdropperRate D _ _ _ _ (by decide))
  have hsub_eval : ∀ n m : Fin 3,
      nomaSINR D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n m =
        (paFromPair a₁ a₂ n * ![3, 2, 1] m) /
          (sicInterferenceFactor D (paFromPair a₁ a₂) (1 / 10) n m * ![3, 2, 1] m + 1 / 10) :=
    fun n m ↦ nomaSINR_def D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n m
  have hb00 : decodedBefore D 0 0 = {1, 2} := by decide
  have ha00 : decodedAfter D 0 0 = ∅ := by decide
  have hb01 : decodedBefore D 1 0 = ∅ := by decide
  have ha01 : decodedAfter D 1 0 = {1, 2} := by decide
  have hb10 : decodedBefore D 0 1 = ∅ := by decide
  have ha10 : decodedAfter D 0 1 = {0, 2} := by decide
  have hb11 : decodedBefore D 1 1 = {0, 2} := by decide
  have ha11 : decodedAfter D 1 1 = ∅ := by decide
  have hb12 : decodedBefore D 2 1 = {0} := by decide
  have ha12 : decodedAfter D 2 1 = {2} := by decide
  have hb20 : decodedBefore D 0 2 = {1} := by decide
  have ha20 : decodedAfter D 0 2 = {0} := by decide
  have hb21 : decodedBefore D 1 2 = {0} := by decide
  have ha21 : decodedAfter D 1 2 = {1} := by decide
  have hb22 : decodedBefore D 2 2 = {0, 1} := by decide
  have ha22 : decodedAfter D 2 2 = ∅ := by decide
  rcases hbd with rfl | rfl | h12
  · have hr0 : nomaSecrecyRate D (paFromPair 0 a₂) ![3, 2, 1] (1 / 10) 10 0 = 0 :=
      hzero_of_pa 0 (paFromPair_zero _ _)
    have hr2 : nomaSecrecyRate D (paFromPair 0 a₂) ![3, 2, 1] (1 / 10) 10 2 = 0 := by
      refine nomaSecrecyRate_eq_zero_of_le D _ _ _ _ (m := 0) (by decide) ?_
      rw [nomaDataRate_le_nomaDataRate_iff (hsinr 2 2) (hsinr 2 0), hsub_eval 2 2, hsub_eval 2 0,
        sicInterferenceFactor_def, sicInterferenceFactor_def, hb22, ha22, hb20, ha20]
      simp only [paFromPair_zero, paFromPair_one, paFromPair_two, Finset.mem_singleton,
        Fin.isValue, Fin.reduceEq, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
        Finset.sum_empty, add_zero, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hr1 : nomaSecrecyRate D (paFromPair 0 a₂) ![3, 2, 1] (1 / 10) 10 1 ≤ Real.logb 2 7 := by
      refine huser_le_ratio 1 0 (by decide) 7 (by norm_num) ?_
      rw [hsub_eval 1 1, hsub_eval 1 0, sicInterferenceFactor_def, sicInterferenceFactor_def,
        hb11, ha11, hb10, ha10]
      simp only [paFromPair_zero, paFromPair_one, paFromPair_two, Finset.mem_singleton,
        Fin.isValue, Fin.reduceEq, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
        Finset.sum_empty, add_zero, zero_add, mul_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hd11 : 0 < 1 / 10 * (1 - 0 - a₂) * 2 + 1 / 10 := by linarith
      have hd10 : 0 < (1 - 0 - a₂) * 3 + 1 / 10 := by linarith
      have hden : 0 < 1 + a₂ * 3 / ((1 - 0 - a₂) * 3 + 1 / 10) :=
        add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg ha₂ (by norm_num)) hd10.le)
      rw [div_le_iff₀ hden, one_add_div hd11.ne', one_add_div hd10.ne', mul_div_assoc',
        div_le_div_iff₀ hd11 hd10]
      have hsq : 0 ≤ (540 * a₂ - 451) ^ 2 := sq_nonneg _
      linarith
    rw [sumSecrecyRate_eq_add, hr0, hr2, zero_add, add_zero]
    exact lt_of_le_of_lt hr1
      ((Real.logb_lt_logb_iff one_lt_two (by norm_num) (by norm_num)).mpr (by norm_num))
  · have hr1 : nomaSecrecyRate D (paFromPair a₁ 0) ![3, 2, 1] (1 / 10) 10 1 = 0 :=
      hzero_of_pa 1 (paFromPair_one _ _)
    have hr2 : nomaSecrecyRate D (paFromPair a₁ 0) ![3, 2, 1] (1 / 10) 10 2 = 0 := by
      refine nomaSecrecyRate_eq_zero_of_le D _ _ _ _ (m := 1) (by decide) ?_
      rw [nomaDataRate_le_nomaDataRate_iff (hsinr 2 2) (hsinr 2 1), hsub_eval 2 2, hsub_eval 2 1,
        sicInterferenceFactor_def, sicInterferenceFactor_def, hb22, ha22, hb21, ha21]
      simp only [paFromPair_zero, paFromPair_one, paFromPair_two, Finset.mem_singleton,
        Fin.isValue, Fin.reduceEq, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
        Finset.sum_empty, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hr0 : nomaSecrecyRate D (paFromPair a₁ 0) ![3, 2, 1] (1 / 10) 10 0 ≤ Real.logb 2 5 := by
      refine huser_le_ratio 0 1 (by decide) 5 (by norm_num) ?_
      rw [hsub_eval 0 0, hsub_eval 0 1, sicInterferenceFactor_def, sicInterferenceFactor_def,
        hb00, ha00, hb01, ha01]
      simp only [paFromPair_zero, paFromPair_one, paFromPair_two, Finset.mem_singleton,
        Fin.isValue, Fin.reduceEq, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
        Finset.sum_empty, add_zero, zero_add, mul_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hd00 : 0 < 1 / 10 * (1 - a₁ - 0) * 3 + 1 / 10 := by linarith
      have hd01 : 0 < (1 - a₁ - 0) * 2 + 1 / 10 := by linarith
      have hden : 0 < 1 + a₁ * 2 / ((1 - a₁ - 0) * 2 + 1 / 10) :=
        add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg ha₁ (by norm_num)) hd01.le)
      rw [div_le_iff₀ hden, one_add_div hd00.ne', one_add_div hd01.ne', mul_div_assoc',
        div_le_div_iff₀ hd00 hd01]
      have hsq : 0 ≤ (540 * a₁ - 401) ^ 2 + 20639 := by positivity
      linarith
    rw [sumSecrecyRate_eq_add, hr1, hr2, add_zero, add_zero]
    exact lt_of_le_of_lt hr0
      ((Real.logb_lt_logb_iff one_lt_two (by norm_num) (by norm_num)).mpr (by norm_num))
  · have hr2 : nomaSecrecyRate D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 2 = 0 := by
      apply hzero_of_pa 2
      rw [paFromPair_two]; linarith
    have hr0 : nomaSecrecyRate D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 ≤ Real.logb 2 5 := by
      refine huser_le_ratio 0 1 (by decide) 5 (by norm_num) ?_
      rw [hsub_eval 0 0, hsub_eval 0 1, sicInterferenceFactor_def, sicInterferenceFactor_def,
        hb00, ha00, hb01, ha01]
      simp only [paFromPair_zero, paFromPair_one, paFromPair_two, Finset.mem_singleton,
        Fin.isValue, Fin.reduceEq, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
        Finset.sum_empty, add_zero, zero_add, mul_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have ha2_eq : a₂ + (1 - a₁ - a₂) = 1 - a₁ := by ring
      rw [ha2_eq]
      have hd00 : 0 < 1 / 10 * (1 - a₁) * 3 + 1 / 10 := by linarith
      have hd01 : 0 < (1 - a₁) * 2 + 1 / 10 := by linarith
      have hden : 0 < 1 + a₁ * 2 / ((1 - a₁) * 2 + 1 / 10) :=
        add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg ha₁ (by norm_num)) hd01.le)
      rw [div_le_iff₀ hden, one_add_div hd00.ne', one_add_div hd01.ne', mul_div_assoc',
        div_le_div_iff₀ hd00 hd01]
      have hsq : 0 ≤ (540 * a₁ - 401) ^ 2 + 20639 := by positivity
      linarith
    have hr1 : nomaSecrecyRate D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 1 ≤ Real.logb 2 2 := by
      refine huser_le_ratio 1 2 (by decide) 2 (by norm_num) ?_
      rw [hsub_eval 1 1, hsub_eval 1 2, sicInterferenceFactor_def, sicInterferenceFactor_def,
        hb11, ha11, hb12, ha12]
      simp only [paFromPair_zero, paFromPair_one, paFromPair_two, Finset.mem_singleton,
        Fin.isValue, Fin.reduceEq, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
        Finset.sum_empty, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have hsub0 : 1 - a₁ - a₂ = 0 := by linarith
      rw [hsub0, add_zero]
      have hd11 : 0 < 1 / 10 * a₁ * 2 + 1 / 10 := by linarith
      have hd12 : 0 < (1 / 10 * a₁ + 0) * 1 + 1 / 10 := by linarith
      have hden : 0 < 1 + a₂ * 1 / ((1 / 10 * a₁ + 0) * 1 + 1 / 10) :=
        add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg ha₂ zero_le_one) hd12.le)
      rw [div_le_iff₀ hden, one_add_div hd11.ne', one_add_div hd12.ne', mul_div_assoc',
        div_le_div_iff₀ hd11 hd12]
      nlinarith [mul_nonneg ha₁ (by linarith : 0 ≤ 1 - a₁)]
    rw [sumSecrecyRate_eq_add, hr2, add_zero]
    have hsum_le :
        nomaSecrecyRate D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 +
            nomaSecrecyRate D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 1 ≤
          Real.logb 2 10 := by
      calc
        nomaSecrecyRate D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 +
            nomaSecrecyRate D (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 1
          ≤ Real.logb 2 5 + Real.logb 2 2 := add_le_add hr0 hr1
        _ = Real.logb 2 10 := by
          rw [← Real.logb_mul (by norm_num) (by norm_num)]
          norm_num
    exact lt_of_le_of_lt hsum_le
      ((Real.logb_lt_logb_iff one_lt_two (by norm_num) (by norm_num)).mpr (by norm_num))

/-- Positive verification of Fig. 4 (`WCNC_draft.tex:279`) for the sub-optimal decoding order
$\mathcal{D}_{10}$: at $g = (3, 2, 1)$, $\zeta = 1/10$, $\rho_t = 10$, Problem $(P3)$ admits an
attaining optimal power allocation pair $(\alpha_1^*, \alpha_2^*)$ inside `IsValidPA2`. -/
theorem exists_optimalPA_suboptimalDecodingOrder_concrete :
    ∃ p : ℝ × ℝ, IsValidPA2 p.1 p.2 ∧
      sumSecrecyRate suboptimalDecodingOrder (paFromPair p.1 p.2) ![3, 2, 1] (1 / 10) 10 =
        optimalOrderSumSecrecyRate suboptimalDecodingOrder ![3, 2, 1] (1 / 10) 10 := by
  let K : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  let f : ℝ × ℝ → ℝ :=
    fun p ↦ sumSecrecyRate suboptimalDecodingOrder (paFromPair p.1 p.2) ![3, 2, 1] (1 / 10) 10
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have hK_sub : K ⊆ (Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1) := by
    intro p hp
    exact ⟨⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩, ⟨hp.2.1, by linarith [hp.1, hp.2.2]⟩⟩
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  have hcont_sinr : ∀ n m : Fin 3,
      ContinuousOn (fun p : ℝ × ℝ ↦
        nomaSINR suboptimalDecodingOrder (paFromPair p.1 p.2) ![3, 2, 1] (1 / 10) 10 n m) K := by
    intro n m
    have hpa_cont : ∀ i : Fin 3, Continuous (fun p : ℝ × ℝ ↦ paFromPair p.1 p.2 i) := by
      intro i
      fin_cases i
      · simpa [paFromPair_def] using continuous_fst
      · simpa [paFromPair_def] using continuous_snd
      · have h2 : Continuous (fun p : ℝ × ℝ ↦ 1 - p.1 - p.2) :=
          (continuous_const.sub continuous_fst).sub continuous_snd
        simpa [paFromPair_two] using h2
    have hsum_cont : ∀ s : Finset (Fin 3),
        Continuous (fun p : ℝ × ℝ ↦ ∑ i ∈ s, paFromPair p.1 p.2 i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hpa_cont a).add ih
    have hI_cont :
        Continuous (fun p : ℝ × ℝ ↦
          sicInterferenceFactor suboptimalDecodingOrder (paFromPair p.1 p.2) (1 / 10) n m) := by
      simp only [sicInterferenceFactor_def]
      exact (continuous_const.mul (hsum_cont _)).add (hsum_cont _)
    have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ paFromPair p.1 p.2 n * ![3, 2, 1] m) K :=
      ((hpa_cont n).mul continuous_const).continuousOn
    have hden : ContinuousOn (fun p : ℝ × ℝ ↦
        sicInterferenceFactor suboptimalDecodingOrder (paFromPair p.1 p.2) (1 / 10) n m *
          ![3, 2, 1] m + 1 / 10) K :=
      ((hI_cont.mul continuous_const).add continuous_const).continuousOn
    have hden_ne : ∀ p ∈ K,
        sicInterferenceFactor suboptimalDecodingOrder (paFromPair p.1 p.2) (1 / 10) n m *
          ![3, 2, 1] m + 1 / 10 ≠ 0 := by
      intro p hp
      have hα_nonneg : ∀ i : Fin 3, 0 ≤ paFromPair p.1 p.2 i := by
        intro i; fin_cases i <;> simp <;> linarith [hp.1, hp.2.1, hp.2.2]
      exact ne_of_gt (nomaSINR_denom_pos suboptimalDecodingOrder hα_nonneg
        isSortedChannelGains_three_two_one.nonneg (by norm_num) (by norm_num) n m)
    exact ContinuousOn.congr (ContinuousOn.div₀ hnum hden hden_ne)
      (fun p _ ↦ by rw [nomaSINR_def])
  have hcont_rate : ∀ n m : Fin 3,
      ContinuousOn (fun p : ℝ × ℝ ↦
        nomaDataRate suboptimalDecodingOrder (paFromPair p.1 p.2)
          ![3, 2, 1] (1 / 10) 10 n m) K := by
    intro n m
    have harg : ContinuousOn (fun p : ℝ × ℝ ↦
        1 + nomaSINR suboptimalDecodingOrder (paFromPair p.1 p.2) ![3, 2, 1] (1 / 10) 10 n m) K :=
      continuousOn_const.add (hcont_sinr n m)
    have harg_ne : ∀ p ∈ K,
        1 + nomaSINR suboptimalDecodingOrder (paFromPair p.1 p.2)
          ![3, 2, 1] (1 / 10) 10 n m ≠ 0 := by
      intro p hp
      have hα_nonneg : ∀ i : Fin 3, 0 ≤ paFromPair p.1 p.2 i := by
        intro i; fin_cases i <;> simp <;> linarith [hp.1, hp.2.1, hp.2.2]
      exact ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (nomaSINR_nonneg suboptimalDecodingOrder
        hα_nonneg isSortedChannelGains_three_two_one.nonneg (by norm_num) (by norm_num) n m))
    have hlog : ContinuousOn (fun p : ℝ × ℝ ↦
        Real.log (1 + nomaSINR suboptimalDecodingOrder (paFromPair p.1 p.2)
          ![3, 2, 1] (1 / 10) 10 n m)) K :=
      Real.continuousOn_log.comp harg (fun p hp ↦ harg_ne p hp)
    exact ContinuousOn.congr (hlog.div_const (Real.log 2))
      (fun p _ ↦ by rw [nomaDataRate_def, Real.logb])
  have hcont_f : ContinuousOn f K := by
    have hsec : ∀ n : Fin 3,
        ContinuousOn (fun p : ℝ × ℝ ↦
          nomaSecrecyRate suboptimalDecodingOrder (paFromPair p.1 p.2) ![3, 2, 1] (1 / 10) 10 n)
          K := by
      intro n
      have heave :
          ContinuousOn (fun p : ℝ × ℝ ↦
            maxEavesdropperRate suboptimalDecodingOrder (paFromPair p.1 p.2) ![3, 2, 1]
              (1 / 10) 10 n) K := by
        let m₁ : Fin 3 := if n = 0 then 1 else 0
        let m₂ : Fin 3 := if n = 2 then 1 else 2
        have hm₁ : m₁ ≠ n := by fin_cases n <;> decide
        have hm₂ : m₂ ≠ n := by fin_cases n <;> decide
        have heq_max : ∀ p : ℝ × ℝ,
            maxEavesdropperRate suboptimalDecodingOrder (paFromPair p.1 p.2) ![3, 2, 1]
                (1 / 10) 10 n =
              max (nomaDataRate suboptimalDecodingOrder (paFromPair p.1 p.2) ![3, 2, 1]
                  (1 / 10) 10 n m₁)
                (nomaDataRate suboptimalDecodingOrder (paFromPair p.1 p.2) ![3, 2, 1]
                  (1 / 10) 10 n m₂) := by
          intro p
          refine le_antisymm ?_ (max_le
            (le_maxEavesdropperRate _ _ _ _ _ hm₁) (le_maxEavesdropperRate _ _ _ _ _ hm₂))
          rw [maxEavesdropperRate_le_iff]
          intro m hm
          have hcases : m = m₁ ∨ m = m₂ := by
            fin_cases n <;> fin_cases m <;> simp_all [m₁, m₂]
          rcases hcases with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        refine ContinuousOn.congr (ContinuousOn.sup (hcont_rate n m₁) (hcont_rate n m₂))
          (fun p _ ↦ heq_max p)
      exact ContinuousOn.congr
        (ContinuousOn.sup continuousOn_const ((hcont_rate n n).sub heave))
        (fun p _ ↦ nomaSecrecyRate_def _ _ _ _ _ _)
    exact ContinuousOn.congr (((hsec 0).add (hsec 1)).add (hsec 2))
      (fun p _ ↦ sumSecrecyRate_eq_add _ _ _ _ _)
  have h13 : ((1 / 3 : ℝ), (1 / 3 : ℝ)) ∈ K := ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨p, hpK, hp_max⟩ := hK_compact.exists_isMaxOn ⟨(1 / 3, 1 / 3), h13⟩ hcont_f
  have hp_ge : Real.logb 2 (1677 / 154) ≤ f p := by
    rw [← suboptimal_equalThirds_sumSecrecyRate]
    exact hp_max h13
  have hp_in : IsValidPA2 p.1 p.2 := by
    rw [isValidPA2_iff_pos_and_add_lt_one]
    by_contra hnot
    have hbd : p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = 1 := by
      have hp1 := hpK.1
      have hp2 := hpK.2.1
      have hpsum := hpK.2.2
      by_cases h1 : p.1 = 0
      · exact Or.inl h1
      · by_cases h2 : p.2 = 0
        · exact Or.inr (Or.inl h2)
        · right; right
          have h1p : 0 < p.1 := lt_of_le_of_ne hp1 (Ne.symm h1)
          have h2p : 0 < p.2 := lt_of_le_of_ne hp2 (Ne.symm h2)
          by_contra hsum_ne
          exact hnot ⟨h1p, h2p, lt_of_le_of_ne hpsum hsum_ne⟩
    exact absurd (suboptimal_boundary_lt hpK.1 hpK.2.1 hpK.2.2 hbd) (not_lt_of_ge hp_ge)
  refine ⟨p, hp_in, le_antisymm
    (sumSecrecyRate_le_optimalOrderSumSecrecyRate suboptimalDecodingOrder hp_in
      isSortedChannelGains_three_two_one (by norm_num) (by norm_num)) ?_⟩
  rw [optimalOrderSumSecrecyRate_def]
  refine csSup_le (orderAchievableRates_nonempty _ _ _ _) ?_
  rintro r hr
  rw [mem_orderAchievableRates] at hr
  rcases hr with ⟨a₁, a₂, ha, rfl⟩
  have hmemK : ((a₁, a₂) : ℝ × ℝ) ∈ K := ⟨ha.left_pos.le, ha.right_pos.le, ha.add_lt_one.le⟩
  exact hp_max hmemK

/-! ### Section V: Gain Monotonicity (Section V-D), System Parameters, Benchmarks & Symbolic PA -/

/-- For a valid power allocation $\alpha_n > 0$, $\zeta \ge 0$, and $\rho_t > 0$, the SINR
$\gamma^o_{nm}$ is strictly increasing with the receiver's channel power gain $g_m > 0$
(analytical mechanism for Section V-D). -/
theorem nomaSINR_strictMono_gain {N : ℕ} (D : SystemDecodingOrder N) {α : Fin N → ℝ}
    {ζ ρt g₁ g₂ : ℝ} (n m : Fin N) (hα : ∀ i, 0 ≤ α i) (hαn : 0 < α n) (hζ : 0 ≤ ζ)
    (hρ : 0 < ρt) (hg₁ : 0 < g₁) (hg₁₂ : g₁ < g₂) :
    nomaSINR D α (Function.update (fun _ ↦ g₁) m g₁) ζ ρt n m <
      nomaSINR D α (Function.update (fun _ ↦ g₁) m g₂) ζ ρt n m := by
  simp only [nomaSINR_def, Function.update_self]
  have hI : 0 ≤ sicInterferenceFactor D α ζ n m := sicInterferenceFactor_nonneg D hα hζ n m
  have hd₁ : 0 < sicInterferenceFactor D α ζ n m * g₁ + 1 / ρt :=
    add_pos_of_nonneg_of_pos (mul_nonneg hI hg₁.le) (one_div_pos.mpr hρ)
  have hd₂ : 0 < sicInterferenceFactor D α ζ n m * g₂ + 1 / ρt :=
    add_pos_of_nonneg_of_pos (mul_nonneg hI (lt_trans hg₁ hg₁₂).le) (one_div_pos.mpr hρ)
  rw [div_lt_div_iff₀ hd₁ hd₂]
  have hdiff : 0 < α n * (1 / ρt) * (g₂ - g₁) :=
    mul_pos (mul_pos hαn (one_div_pos.mpr hρ)) (sub_pos.mpr hg₁₂)
  linarith

/-- For a valid power allocation $\alpha$ with $\alpha_n > 0$, $\zeta \ge 0$, and $\rho_t > 0$,
the achievable data rate $R^o_{nm}$ is strictly increasing with the receiver's channel power gain
$g_m > 0$ (analytical mechanism for Section V-D). -/
theorem nomaDataRate_strictMono_gain {N : ℕ} (D : SystemDecodingOrder N) {α : Fin N → ℝ}
    {ζ ρt g₁ g₂ : ℝ} (n m : Fin N) (hα : ∀ i, 0 ≤ α i) (hαn : 0 < α n) (hζ : 0 ≤ ζ)
    (hρ : 0 < ρt) (hg₁ : 0 < g₁) (hg₁₂ : g₁ < g₂) :
    nomaDataRate D α (Function.update (fun _ ↦ g₁) m g₁) ζ ρt n m <
      nomaDataRate D α (Function.update (fun _ ↦ g₁) m g₂) ζ ρt n m := by
  have hg_nonneg₁ : ∀ k, 0 ≤ Function.update (fun _ ↦ g₁) m g₁ k := fun k ↦ by
    by_cases hk : k = m <;> simp [hk, hg₁.le]
  have hg_nonneg₂ : ∀ k, 0 ≤ Function.update (fun _ ↦ g₁) m g₂ k := fun k ↦ by
    by_cases hk : k = m <;> simp [hk, hg₁.le, (lt_trans hg₁ hg₁₂).le]
  rw [nomaDataRate_lt_nomaDataRate_iff
    (nomaSINR_nonneg D hα hg_nonneg₁ hζ hρ n m)
    (nomaSINR_nonneg D hα hg_nonneg₂ hζ hρ n m)]
  exact nomaSINR_strictMono_gain D n m hα hαn hζ hρ hg₁ hg₁₂

/-- For a valid power allocation $\alpha$, $\zeta \ge 0$, and $\rho_t > 0$, decreasing an internal
eavesdropper $U_m$'s ($m \ne n$) channel power gain $g'_m \le g_m$ while keeping all other gains
fixed cannot decrease $U_n$'s achievable secrecy rate $R^o_{sn}$ (analytical mechanism for
Section V-D). -/
theorem nomaSecrecyRate_anti_eavesdropperGain (D : SystemDecodingOrder 3) {α g : Fin 3 → ℝ}
    {ζ ρt g' : ℝ} (hα : ∀ i, 0 ≤ α i) (hg : ∀ k, 0 ≤ g k) (hζ : 0 ≤ ζ) (hρ : 0 < ρt)
    {n m : Fin 3} (hmn : m ≠ n) (hg'_nonneg : 0 ≤ g') (hg'_le : g' ≤ g m) :
    nomaSecrecyRate D α g ζ ρt n ≤ nomaSecrecyRate D α (Function.update g m g') ζ ρt n := by
  rw [nomaSecrecyRate_def, nomaSecrecyRate_def]
  have hself :
      nomaDataRate D α (Function.update g m g') ζ ρt n n = nomaDataRate D α g ζ ρt n n := by
    simp [nomaDataRate_def, nomaSINR_def, Function.update_of_ne hmn.symm]
  have heave :
      maxEavesdropperRate D α (Function.update g m g') ζ ρt n ≤
        maxEavesdropperRate D α g ζ ρt n := by
    rw [maxEavesdropperRate_le_iff]
    intro k hkn
    by_cases hkm : k = m
    · rcases hkm with rfl
      have hsinr_le :
          nomaSINR D α (Function.update g k g') ζ ρt n k ≤ nomaSINR D α g ζ ρt n k := by
        simp only [nomaSINR_def, Function.update_self]
        have hI := sicInterferenceFactor_nonneg D hα hζ n k
        have hd' : 0 < sicInterferenceFactor D α ζ n k * g' + 1 / ρt :=
          add_pos_of_nonneg_of_pos (mul_nonneg hI hg'_nonneg) (one_div_pos.mpr hρ)
        have hd : 0 < sicInterferenceFactor D α ζ n k * g k + 1 / ρt :=
          add_pos_of_nonneg_of_pos (mul_nonneg hI (hg k)) (one_div_pos.mpr hρ)
        rw [div_le_div_iff₀ hd' hd]
        have hmul : α n * (1 / ρt) * g' ≤ α n * (1 / ρt) * g k :=
          mul_le_mul_of_nonneg_left hg'_le (mul_nonneg (hα n) (one_div_pos.mpr hρ).le)
        nlinarith [mul_nonneg (hα n) hI]
      have hrate_le :
          nomaDataRate D α (Function.update g k g') ζ ρt n k ≤ nomaDataRate D α g ζ ρt n k := by
        rw [nomaDataRate_le_nomaDataRate_iff
          (nomaSINR_nonneg D hα (fun i ↦ by
            by_cases hi : i = k
            · rcases hi with rfl; simpa using hg'_nonneg
            · simp [hi, hg i]) hζ hρ n k)
          (nomaSINR_nonneg D hα hg hζ hρ n k)]
        exact hsinr_le
      exact le_trans hrate_le (le_maxEavesdropperRate D α g ζ ρt hmn)
    · have heq :
          nomaDataRate D α (Function.update g m g') ζ ρt n k =
            nomaDataRate D α g ζ ρt n k := by
        simp [nomaDataRate_def, nomaSINR_def, Function.update_of_ne hkm]
      rw [heq]
      exact le_maxEavesdropperRate D α g ζ ρt hkn
  rw [hself]
  exact max_le_max le_rfl (by linarith)

/-- Section V path loss constant $L_p = 1$. -/
def sectionVPathLossConst : ℝ := 1

theorem sectionVPathLossConst_def : sectionVPathLossConst = 1 := by
  unfold sectionVPathLossConst; rfl

/-- Section V path loss exponent $e = 3$. -/
def sectionVPathLossExponent : ℝ := 3

theorem sectionVPathLossExponent_def : sectionVPathLossExponent = 3 := by
  unfold sectionVPathLossExponent; rfl

/-- Section V residual imperfect-SIC factor $\zeta = 0.1 = 1 / 10$. -/
noncomputable def sectionVResidualSICFactor : ℝ := 1 / 10

theorem sectionVResidualSICFactor_def : sectionVResidualSICFactor = 1 / 10 := by
  unfold sectionVResidualSICFactor; rfl

/-- Section V AWGN noise power in decibel-milliwatts: $-90\text{ dBm}$. -/
def sectionVNoisePowerDBm : ℝ := -90

theorem sectionVNoisePowerDBm_def : sectionVNoisePowerDBm = -90 := by
  unfold sectionVNoisePowerDBm; rfl

/-- Section V AWGN noise power $\sigma^2$ in Watts corresponding to $-90\text{ dBm}$, bridged via
canonical `RadioPropagation.dBmToWatts`. -/
noncomputable def sectionVNoisePowerWatts : ℝ :=
  RadioPropagation.dBmToWatts sectionVNoisePowerDBm

theorem sectionVNoisePowerWatts_def :
    sectionVNoisePowerWatts = RadioPropagation.dBmToWatts sectionVNoisePowerDBm := by
  unfold sectionVNoisePowerWatts; rfl

/-- The Section V noise power `-90 dBm` equals $10^{-12}\text{ W}$ and is strictly positive. -/
theorem sectionVNoisePowerWatts_eq : sectionVNoisePowerWatts = (10 : ℝ) ^ (-12 : ℝ) := by
  rw [sectionVNoisePowerWatts_def, RadioPropagation.dBmToWatts_def, sectionVNoisePowerDBm_def]
  norm_num

theorem sectionVNoisePowerWatts_pos : 0 < sectionVNoisePowerWatts := by
  rw [sectionVNoisePowerWatts_def]
  exact RadioPropagation.dBmToWatts_pos sectionVNoisePowerDBm

/-- Section V-E fixed power allocation pair $(\alpha_1, \alpha_2) = (0.1667, 0.3333)$. -/
noncomputable def sectionVFpaPair : ℝ × ℝ := (1667 / 10000, 3333 / 10000)

theorem sectionVFpaPair_def : sectionVFpaPair = (1667 / 10000, 3333 / 10000) := by
  unfold sectionVFpaPair; rfl

/-- The Section V-E fixed power allocation `(0.1667, 0.3333)` satisfies `IsValidPA2` (with
$\alpha_3 = 0.5$). -/
theorem isValidPA2_sectionVFpaPair : IsValidPA2 sectionVFpaPair.1 sectionVFpaPair.2 := by
  rw [sectionVFpaPair_def, isValidPA2_iff_pos_and_add_lt_one]
  norm_num

/-- Decoding order $\mathcal{D}_{100} = \mathrm{algo1SystemDecodingOrder}\, 99$ studied in
Section V-D (Fig. 6). -/
@[expose] def sectionVOrder100 : SystemDecodingOrder 3 :=
  algo1SystemDecodingOrder ⟨99, by decide⟩

theorem sectionVOrder100_def : sectionVOrder100 = algo1SystemDecodingOrder ⟨99, by decide⟩ := rfl

/-- The Section V-D decoding order $\mathcal{D}_{100}$ belongs to `allUserSecrecyOrders` (hence
also to $\mathbb{S}$). -/
theorem sectionVOrder100_mem_allUserSecrecyOrders :
    sectionVOrder100 ∈ allUserSecrecyOrders := by
  rw [sectionVOrder100_def, mem_allUserSecrecyOrders, ← algo1Equiv_apply,
    ← algo1Equiv_symm_apply, Equiv.symm_apply_apply]
  decide

theorem sectionVOrder100_mem_secureDecodingOrders :
    sectionVOrder100 ∈ secureDecodingOrders :=
  subsetFreeSecureOrders_subset_secureDecodingOrders
    (allUserSecrecyOrders_subset_subsetFreeSecureOrders sectionVOrder100_mem_allUserSecrecyOrders)

/-- Sum secrecy rate of the Fixed Power Allocation (FPA) benchmark scheme: fixed power allocation
$(\alpha_1, \alpha_2)$ evaluated at the sub-optimal decoding order $\mathcal{D}_{10}$. -/
noncomputable def fpaSumSecrecyRate (α₁ α₂ : ℝ) (g : Fin 3 → ℝ) (ζ ρt : ℝ) : ℝ :=
  sumSecrecyRate suboptimalDecodingOrder (paFromPair α₁ α₂) g ζ ρt

theorem fpaSumSecrecyRate_def (α₁ α₂ : ℝ) (g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    fpaSumSecrecyRate α₁ α₂ g ζ ρt =
      sumSecrecyRate suboptimalDecodingOrder (paFromPair α₁ α₂) g ζ ρt := by
  unfold fpaSumSecrecyRate; rfl

/-- Sum secrecy rate of the Optimal Decoding Order (ODO) benchmark scheme: maximum sum secrecy rate
over all secure decoding orders $D \in \mathbb{S}$ under a fixed power allocation
$(\alpha_1, \alpha_2)$. -/
noncomputable def odoSumSecrecyRate (α₁ α₂ : ℝ) (g : Fin 3 → ℝ) (ζ ρt : ℝ) : ℝ :=
  (secureDecodingOrders.image
    (fun D ↦ sumSecrecyRate D (paFromPair α₁ α₂) g ζ ρt)).max'
    (secureDecodingOrders_nonempty.image _)

theorem odoSumSecrecyRate_def (α₁ α₂ : ℝ) (g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    odoSumSecrecyRate α₁ α₂ g ζ ρt =
      (secureDecodingOrders.image
        (fun D ↦ sumSecrecyRate D (paFromPair α₁ α₂) g ζ ρt)).max'
        (secureDecodingOrders_nonempty.image _) := by
  unfold odoSumSecrecyRate; rfl

/-- Sum secrecy rate of the Optimal Power Allocation (OPA) benchmark scheme: optimal power
allocation $(P3)$ evaluated at the sub-optimal decoding order $\mathcal{D}_{10}$. -/
noncomputable def opaSumSecrecyRate (g : Fin 3 → ℝ) (ζ ρt : ℝ) : ℝ :=
  optimalOrderSumSecrecyRate suboptimalDecodingOrder g ζ ρt

theorem opaSumSecrecyRate_def (g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    opaSumSecrecyRate g ζ ρt = optimalOrderSumSecrecyRate suboptimalDecodingOrder g ζ ρt := by
  unfold opaSumSecrecyRate; rfl

/-- The OPA scheme (optimized PA under $\mathcal{D}_{10}$) achieves at least the sum secrecy rate of
the FPA scheme (any fixed valid PA under $\mathcal{D}_{10}$). -/
theorem fpaSumSecrecyRate_le_opaSumSecrecyRate {α₁ α₂ : ℝ} (hα : IsValidPA2 α₁ α₂)
    {g : Fin 3 → ℝ} {ζ ρt : ℝ} (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt) :
    fpaSumSecrecyRate α₁ α₂ g ζ ρt ≤ opaSumSecrecyRate g ζ ρt := by
  rw [fpaSumSecrecyRate_def, opaSumSecrecyRate_def]
  exact sumSecrecyRate_le_optimalOrderSumSecrecyRate suboptimalDecodingOrder hα hg hζ hρ

/-- The ODO scheme (optimal secure decoding order under fixed PA) achieves at least the sum secrecy
rate of the FPA scheme (sub-optimal decoding order $\mathcal{D}_{10}$ under the same fixed PA). -/
theorem fpaSumSecrecyRate_le_odoSumSecrecyRate (α₁ α₂ : ℝ) (g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    fpaSumSecrecyRate α₁ α₂ g ζ ρt ≤ odoSumSecrecyRate α₁ α₂ g ζ ρt := by
  rw [fpaSumSecrecyRate_def, odoSumSecrecyRate_def]
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun D ↦ sumSecrecyRate D (paFromPair α₁ α₂) g ζ ρt)
      suboptimalDecodingOrder_mem_secureDecodingOrders)

/-- The jointly optimal scheme achieves at least the sum secrecy rate of the OPA scheme. -/
theorem opaSumSecrecyRate_le_jointOptimalSumSecrecyRate {g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt) :
    opaSumSecrecyRate g ζ ρt ≤ jointOptimalSumSecrecyRate g ζ ρt := by
  rw [opaSumSecrecyRate_def]
  exact optimalOrderSumSecrecyRate_le_jointOptimalSumSecrecyRate
    suboptimalDecodingOrder_mem_secureDecodingOrders hg hζ hρ

/-- The jointly optimal scheme achieves at least the sum secrecy rate of the ODO scheme for any
fixed valid PA $(\alpha_1, \alpha_2)$. -/
theorem odoSumSecrecyRate_le_jointOptimalSumSecrecyRate {α₁ α₂ : ℝ} (hα : IsValidPA2 α₁ α₂)
    {g : Fin 3 → ℝ} {ζ ρt : ℝ} (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt) :
    odoSumSecrecyRate α₁ α₂ g ζ ρt ≤ jointOptimalSumSecrecyRate g ζ ρt := by
  rw [odoSumSecrecyRate_def, Finset.max'_le_iff]
  intro r hr
  rcases Finset.mem_image.mp hr with ⟨D, hD, rfl⟩
  exact le_jointOptimalSumSecrecyRate hD hα hg hζ hρ

/-- Symbolic channel-dependent power allocation
$$\alpha_n = \frac{1 / (|h_n|^2)^\beta}{\sum_{k \in \mathcal{N}} 1 / (|h_k|^2)^\beta}$$
with channel-exponent parameter $\beta \in \mathbb{R}$ (Section V). -/
noncomputable def channelPowerAlloc (g : Fin 3 → ℝ) (β : ℝ) (n : Fin 3) : ℝ :=
  (1 / (g n ^ β)) / ∑ k : Fin 3, (1 / (g k ^ β))

theorem channelPowerAlloc_def (g : Fin 3 → ℝ) (β : ℝ) (n : Fin 3) :
    channelPowerAlloc g β n = (1 / (g n ^ β)) / ∑ k : Fin 3, (1 / (g k ^ β)) := by
  unfold channelPowerAlloc; rfl

@[simp, grind =]
theorem channelPowerAlloc_apply (g : Fin 3 → ℝ) (β : ℝ) (n : Fin 3) :
    channelPowerAlloc g β n = (1 / (g n ^ β)) / ∑ k : Fin 3, (1 / (g k ^ β)) := by
  unfold channelPowerAlloc; rfl

/-- Under sorted positive channel gains, the normalizing denominator
$\sum_{k \in \mathcal{N}} 1 / (g(k))^\beta$ of `channelPowerAlloc` is strictly positive. -/
theorem channelPowerAlloc_denom_pos {g : Fin 3 → ℝ} (hg : IsSortedChannelGains g) (β : ℝ) :
    0 < ∑ k : Fin 3, (1 / (g k ^ β)) := by
  refine Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty
  exact one_div_pos.mpr (Real.rpow_pos_of_pos (hg.pos k) β)

/-- Under sorted positive channel gains, the symbolic channel-dependent power allocation
`channelPowerAlloc g β` satisfies `IsValidPowerAlloc` for every real exponent
$\beta \in \mathbb{R}$. -/
theorem isValidPowerAlloc_channelPowerAlloc {g : Fin 3 → ℝ} (hg : IsSortedChannelGains g)
    (β : ℝ) :
    IsValidPowerAlloc (channelPowerAlloc g β) := by
  rw [isValidPowerAlloc_fin3_iff]
  have hden : 0 < ∑ k : Fin 3, (1 / (g k ^ β)) := channelPowerAlloc_denom_pos hg β
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [channelPowerAlloc_def]
    exact div_pos (one_div_pos.mpr (Real.rpow_pos_of_pos (hg.pos n) β)) hden
  · rw [channelPowerAlloc_def, channelPowerAlloc_def, channelPowerAlloc_def,
      ← add_div, ← add_div]
    have hsum :
        1 / g 0 ^ β + 1 / g 1 ^ β + 1 / g 2 ^ β = ∑ k : Fin 3, (1 / (g k ^ β)) :=
      (Fin.sum_univ_three (fun k : Fin 3 ↦ 1 / (g k ^ β))).symm
    rw [hsum]
    exact div_self (ne_of_gt hden)

/-- When $\beta = 0$, the symbolic channel-dependent power allocation assigns equal power share
$1 / 3$ to every user. -/
theorem channelPowerAlloc_zero (g : Fin 3 → ℝ) (n : Fin 3) :
    channelPowerAlloc g 0 n = 1 / 3 := by
  rw [channelPowerAlloc_def, Fin.sum_univ_three]
  simp only [Real.rpow_zero]
  norm_num

/-- For positive exponent $\beta > 0$, the symbolic channel-dependent power allocation is strictly
increasing with user index ($m < n \implies \alpha_m < \alpha_n$), assigning higher power share to
users with weaker channel conditions. -/
theorem channelPowerAlloc_strictMono_of_pos {g : Fin 3 → ℝ} (hg : IsSortedChannelGains g)
    {β : ℝ} (hβ : 0 < β) :
    StrictMono (channelPowerAlloc g β) := by
  intro m n hmn
  rw [channelPowerAlloc_def, channelPowerAlloc_def]
  have hden : 0 < ∑ k : Fin 3, (1 / (g k ^ β)) := channelPowerAlloc_denom_pos hg β
  have hgnm : g n < g m := hg.lt_of_lt hmn
  have hrpow : g n ^ β < g m ^ β := Real.rpow_lt_rpow (hg.nonneg n) hgnm hβ
  have hinv : 1 / (g m ^ β) < 1 / (g n ^ β) :=
    one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos (hg.pos n) β) hrpow
  exact div_lt_div_of_pos_right hinv hden

/-- For negative exponent $\beta < 0$, the symbolic channel-dependent power allocation is strictly
decreasing with user index ($m < n \implies \alpha_n < \alpha_m$), assigning higher power share to
users with stronger channel conditions. -/
theorem channelPowerAlloc_strictAnti_of_neg {g : Fin 3 → ℝ} (hg : IsSortedChannelGains g)
    {β : ℝ} (hβ : β < 0) :
    StrictAnti (channelPowerAlloc g β) := by
  intro m n hmn
  rw [channelPowerAlloc_def, channelPowerAlloc_def]
  have hden : 0 < ∑ k : Fin 3, (1 / (g k ^ β)) := channelPowerAlloc_denom_pos hg β
  have hgnm : g n < g m := hg.lt_of_lt hmn
  have hrpow : g m ^ β < g n ^ β := Real.rpow_lt_rpow_of_neg (hg.pos n) hgnm hβ
  have hinv : 1 / (g n ^ β) < 1 / (g m ^ β) :=
    one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos (hg.pos m) β) hrpow
  exact div_lt_div_of_pos_right hinv hden

end Papers.arxiv_2103_16503

end
