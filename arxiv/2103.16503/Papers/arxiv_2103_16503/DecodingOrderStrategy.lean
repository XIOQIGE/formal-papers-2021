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

public import Papers.arxiv_2103_16503.SecrecyRates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proposed Decoding Order Strategy for Untrusted NOMA

This module formalizes Sections III-A and III-B (Algorithm 2), Section IV-A ($|\mathbb{S}| = 76$),
and the Case-1 erratum on Lemma 2 and Algorithm 2 sufficiency (`WCNC_draft.tex:174, 225`) from
`arXiv:2103.16503v1`.

In Section III-A, we establish the before/after sets and SINR under the conventional decoding
order $\mathcal{D}_{216}$, prove Lemma 1 (no weaker user can achieve positive secrecy against a
stronger user under $\mathcal{D}_{216}$), and prove Remark 1 (only $U_1$ achieves a positive
secrecy rate under $\mathcal{D}_{216}$). In Section III-B, we formalize Lemma 2
($\mathbb{S}_{on}^{bn} \neq \mathbb{S}_{om}^{bn}$ for $m < n$), Algorithm 2 (`algo2Check`),
its equivalence with `IsSecureDecodingOrder`, and the Section IV-A count $|\mathbb{S}| = 76$.

Finally, we formalize the Case-1 erratum refuting the claim in `WCNC_draft.tex:174, 225` that
every $\mathcal{D}_o \in \mathbb{S}$ ensures positive secrecy rate to all users:
1. Subset-freeness ($\mathbb{S}_{on}^{bn} \not\subseteq \mathbb{S}_{om}^{bn}$ for $m < n$) is
   necessary for all-user positive secrecy
   (`isSubsetFreeSecureOrder_of_forall_nomaSecrecyRate_pos`), ruling out $61$ of the $76$ orders
   in $\mathbb{S}$ (witnessed by $\mathcal{D}_{182} = \mathrm{algo1SystemDecodingOrder}\, 181$).
2. Among the $15$ subset-free orders, $\mathcal{D}_{70}$ (`algo1SystemDecodingOrder 69`) still
   fails `CanAllUsersAchievePositiveSecrecy`.
3. The sharp feasible set is `allUserSecrecyOrders` of cardinality $14$, characterized iff by
   `canAllUsersAchievePositiveSecrecy_iff_mem_allUserSecrecyOrders`.

## Main declarations

- Section III-A (`D_216`): `Papers.arxiv_2103_16503.decodedBefore_conventionalDecodingOrder`,
  `Papers.arxiv_2103_16503.decodedAfter_conventionalDecodingOrder`,
  `Papers.arxiv_2103_16503.nomaSINR_conventionalDecodingOrder` (Eq. 6),
  `Papers.arxiv_2103_16503.nomaSINR_conventionalDecodingOrder_strictAnti_receiver`,
  `Papers.arxiv_2103_16503.nomaDataRate_conventionalDecodingOrder_strictAnti_receiver`,
  `Papers.arxiv_2103_16503.nomaSINR_conventionalDecodingOrder_lt_of_lt`,
  `Papers.arxiv_2103_16503.nomaDataRate_conventionalDecodingOrder_lt_of_lt` (Lemma 1),
  `Papers.arxiv_2103_16503.nomaSecrecyRate_conventionalDecodingOrder_eq_strongerUsers` (Eq. 7),
  `Papers.arxiv_2103_16503.nomaSecrecyRate_conventionalDecodingOrder_eq_zero_of_lt`,
  `_one_eq_zero`, `_two_eq_zero`, `_zero_pos`, and `_pos_iff` (Remark 1).
- Section III-B & Algorithm 2 (`|S| = 76`):
  `Papers.arxiv_2103_16503.nomaSINR_lt_of_lt_of_decodedBefore_eq`,
  `Papers.arxiv_2103_16503.nomaDataRate_lt_of_lt_of_decodedBefore_eq`,
  `Papers.arxiv_2103_16503.nomaSecrecyRate_eq_zero_of_lt_of_decodedBefore_eq`,
  `Papers.arxiv_2103_16503.decodedBefore_ne_of_lt_of_nomaSINR_lt`,
  `Papers.arxiv_2103_16503.decodedBefore_ne_of_lt_of_nomaDataRate_lt`,
  `Papers.arxiv_2103_16503.decodedBefore_ne_of_lt_of_nomaSecrecyRate_pos`,
  `Papers.arxiv_2103_16503.isSecureDecodingOrder_of_forall_nomaSecrecyRate_pos` (Lemma 2),
  `Papers.arxiv_2103_16503.algo2PairPass`, `Papers.arxiv_2103_16503.algo2Check`,
  `Papers.arxiv_2103_16503.algo2Check_eq_and`,
  `Papers.arxiv_2103_16503.algo2SecureDecodingOrders`,
  `Papers.arxiv_2103_16503.algo2PairPass_eq_true_iff`,
  `Papers.arxiv_2103_16503.algo2Check_eq_true_iff`,
  `Papers.arxiv_2103_16503.algo2SecureDecodingOrders_eq_secureDecodingOrders`,
  `Papers.arxiv_2103_16503.card_algo2SecureDecodingOrders`,
  `Papers.arxiv_2103_16503.card_secureDecodingOrders`,
  `Papers.arxiv_2103_16503.not_isSecureDecodingOrder_conventionalDecodingOrder`,
  `Papers.arxiv_2103_16503.conventionalDecodingOrder_notMem_secureDecodingOrders`,
  `Papers.arxiv_2103_16503.isSecureDecodingOrder_suboptimalDecodingOrder`,
  `Papers.arxiv_2103_16503.suboptimalDecodingOrder_mem_secureDecodingOrders`, and
  `Papers.arxiv_2103_16503.secureDecodingOrders_nonempty`.
- Case-1 Erratum & 14-Order Repair:
  `Papers.arxiv_2103_16503.nomaSINR_lt_of_lt_of_decodedBefore_subset`,
  `Papers.arxiv_2103_16503.nomaDataRate_lt_of_lt_of_decodedBefore_subset`,
  `Papers.arxiv_2103_16503.nomaSecrecyRate_eq_zero_of_lt_of_decodedBefore_subset`,
  `Papers.arxiv_2103_16503.isSubsetFreeSecureOrder_of_forall_nomaSecrecyRate_pos`,
  `Papers.arxiv_2103_16503.card_subsetFreeSecureOrders`,
  `Papers.arxiv_2103_16503.card_secureDecodingOrders_sdiff_subsetFree`,
  `Papers.arxiv_2103_16503.algo1SystemDecodingOrder_181_mem_secureDecodingOrders`,
  `Papers.arxiv_2103_16503.not_isSubsetFreeSecureOrder_algo1SystemDecodingOrder_181`,
  `Papers.arxiv_2103_16503.nomaSecrecyRate_algo1SystemDecodingOrder_181_one_eq_zero`,
  `Papers.arxiv_2103_16503.nomaSecrecyRate_algo1SystemDecodingOrder_181_two_eq_zero`,
  `Papers.arxiv_2103_16503.CanAllUsersAchievePositiveSecrecy`,
  `Papers.arxiv_2103_16503.not_canAllUsersAchievePositiveSecrecy_of_not_isSubsetFreeSecureOrder`,
  `Papers.arxiv_2103_16503.not_forall_secureDecodingOrder_canAllUsersAchievePositiveSecrecy`,
  `Papers.arxiv_2103_16503.algo1SystemDecodingOrder_69_mem_subsetFreeSecureOrders`,
  `Papers.arxiv_2103_16503.not_canAllUsersAchievePositiveSecrecy_algo1SystemDecodingOrder_69`,
  `Papers.arxiv_2103_16503.allUserSecrecyOrderIndices`,
  `Papers.arxiv_2103_16503.allUserSecrecyOrders`,
  `Papers.arxiv_2103_16503.card_allUserSecrecyOrders`,
  `Papers.arxiv_2103_16503.allUserSecrecyOrders_subset_subsetFreeSecureOrders`,
  `Papers.arxiv_2103_16503.nonvacuity_allUserSecrecyWitnessParams`,
  `Papers.arxiv_2103_16503.canAllUsersAchievePositiveSecrecy_of_mem_allUserSecrecyOrders`, and
  `Papers.arxiv_2103_16503.canAllUsersAchievePositiveSecrecy_iff_mem_allUserSecrecyOrders`.

## Source correspondence

- Section III-A, Eq. (6), Lemma 1, Eq. (7) (``), and Remark 1:
  `decodedBefore_conventionalDecodingOrder`, `decodedAfter_conventionalDecodingOrder`,
  `nomaSINR_conventionalDecodingOrder`, `nomaSINR_conventionalDecodingOrder_lt_of_lt`,
  `nomaDataRate_conventionalDecodingOrder_lt_of_lt`,
  `nomaSecrecyRate_conventionalDecodingOrder_eq_strongerUsers`,
  `nomaSecrecyRate_conventionalDecodingOrder_eq_zero_of_lt`,
  `nomaSecrecyRate_conventionalDecodingOrder_one_eq_zero`,
  `nomaSecrecyRate_conventionalDecodingOrder_two_eq_zero`,
  `nomaSecrecyRate_conventionalDecodingOrder_zero_pos`, and
  `nomaSecrecyRate_conventionalDecodingOrder_pos_iff`.
- Section III-B (``), Lemma 2 (``), Eqs. (8)–(9), Algorithm 2
  (``), and Section IV-A ($|\mathbb{S}| = 76$):
  `nomaSINR_lt_of_lt_of_decodedBefore_eq`, `nomaDataRate_lt_of_lt_of_decodedBefore_eq`,
  `nomaSecrecyRate_eq_zero_of_lt_of_decodedBefore_eq`, `decodedBefore_ne_of_lt_of_nomaSINR_lt`,
  `decodedBefore_ne_of_lt_of_nomaDataRate_lt`, `decodedBefore_ne_of_lt_of_nomaSecrecyRate_pos`,
  `isSecureDecodingOrder_of_forall_nomaSecrecyRate_pos`, `algo2PairPass`, `algo2Check`,
  `algo2Check_eq_and`, `algo2SecureDecodingOrders`, `algo2PairPass_eq_true_iff`,
  `algo2Check_eq_true_iff`, `algo2SecureDecodingOrders_eq_secureDecodingOrders`,
  `card_algo2SecureDecodingOrders`, and `card_secureDecodingOrders`.
- Case-1 Erratum (`WCNC_draft.tex:174, 225`):
  `isSubsetFreeSecureOrder_of_forall_nomaSecrecyRate_pos`,
  `not_forall_secureDecodingOrder_canAllUsersAchievePositiveSecrecy`,
  `not_canAllUsersAchievePositiveSecrecy_algo1SystemDecodingOrder_69`, `allUserSecrecyOrders`,
  and `canAllUsersAchievePositiveSecrecy_iff_mem_allUserSecrecyOrders`.

## Formalization Notes

Case-1 erratum on `WCNC_draft.tex:174, 225`: Lemma 2 ($\mathbb{S}_{on}^{bn} \neq
\mathbb{S}_{om}^{bn}$) is only necessary, not sufficient, to guarantee positive secrecy rates
for all users. Exactly $61$ of the $76$ orders in $\mathbb{S}$ violate subset-freeness
($\mathbb{S}_{on}^{bn} \subseteq \mathbb{S}_{om}^{bn}$, e.g. $\mathcal{D}_{182}$), and one of
the remaining $15$ subset-free orders ($\mathcal{D}_{70}$) is still infeasible for simultaneous
all-user positive secrecy. The sharp feasible set is `allUserSecrecyOrders` of size $14$.
-/

public section

namespace Papers.arxiv_2103_16503

open scoped BigOperators

/-! ### Section III-A: Conventional Decoding Order Analysis -/

/-- Under the conventional system decoding order $\mathcal{D}_{216}$, every receiver $U_m$
decodes all users weaker than $U_n$ ($i > n$) before decoding $U_n$. -/
theorem decodedBefore_conventionalDecodingOrder (m n : Fin 3) :
    decodedBefore conventionalDecodingOrder m n = Finset.univ.filter (fun i ↦ n < i) := by
  fin_cases m <;> fin_cases n <;> decide

/-- Under the conventional system decoding order $\mathcal{D}_{216}$, every receiver $U_m$
decodes all users stronger than $U_n$ ($j < n$) after decoding $U_n$. -/
theorem decodedAfter_conventionalDecodingOrder (m n : Fin 3) :
    decodedAfter conventionalDecodingOrder m n = Finset.univ.filter (fun j ↦ j < n) := by
  fin_cases m <;> fin_cases n <;> decide

/-- Under $\mathcal{D}_{216}$, no user is decoded before $U_3$ (`2`), i.e.,
$\mathbb{S}_{om}^{b3} = \emptyset$. -/
@[simp, grind =]
theorem decodedBefore_conventionalDecodingOrder_two (m : Fin 3) :
    decodedBefore conventionalDecodingOrder m 2 = ∅ := by
  fin_cases m <;> decide

/-- Under $\mathcal{D}_{216}$, users $U_1$ and $U_2$ (`0` and `1`) are decoded after $U_3$ (`2`),
i.e., $\mathbb{S}_{om}^{a3} = \{1, 2\}$. -/
@[simp, grind =]
theorem decodedAfter_conventionalDecodingOrder_two (m : Fin 3) :
    decodedAfter conventionalDecodingOrder m 2 = {0, 1} := by
  fin_cases m <;> decide

/-- Under $\mathcal{D}_{216}$, only $U_3$ (`2`) is decoded before $U_2$ (`1`), i.e.,
$\mathbb{S}_{om}^{b2} = \{3\}$. -/
@[simp, grind =]
theorem decodedBefore_conventionalDecodingOrder_one (m : Fin 3) :
    decodedBefore conventionalDecodingOrder m 1 = {2} := by
  fin_cases m <;> decide

/-- Under $\mathcal{D}_{216}$, only $U_1$ (`0`) is decoded after $U_2$ (`1`), i.e.,
$\mathbb{S}_{om}^{a2} = \{1\}$. -/
@[simp, grind =]
theorem decodedAfter_conventionalDecodingOrder_one (m : Fin 3) :
    decodedAfter conventionalDecodingOrder m 1 = {0} := by
  fin_cases m <;> decide

/-- Under $\mathcal{D}_{216}$, users $U_2$ and $U_3$ (`1` and `2`) are decoded before $U_1$ (`0`),
i.e., $\mathbb{S}_{om}^{b1} = \{2, 3\}$. -/
@[simp, grind =]
theorem decodedBefore_conventionalDecodingOrder_zero (m : Fin 3) :
    decodedBefore conventionalDecodingOrder m 0 = {1, 2} := by
  fin_cases m <;> decide

/-- Under $\mathcal{D}_{216}$, no user is decoded after $U_1$ (`0`), i.e.,
$\mathbb{S}_{om}^{a1} = \emptyset$. -/
@[simp, grind =]
theorem decodedAfter_conventionalDecodingOrder_zero (m : Fin 3) :
    decodedAfter conventionalDecodingOrder m 0 = ∅ := by
  fin_cases m <;> decide

/-- Under $\mathcal{D}_{216}$, the set of users decoded before $U_n$ is independent of $U_m$
($\mathbb{S}_{om_1}^{bn} = \mathbb{S}_{om_2}^{bn}$). -/
theorem decodedBefore_conventionalDecodingOrder_eq (m₁ m₂ n : Fin 3) :
    decodedBefore conventionalDecodingOrder m₁ n =
      decodedBefore conventionalDecodingOrder m₂ n := by
  rw [decodedBefore_conventionalDecodingOrder, decodedBefore_conventionalDecodingOrder]

/-- Under $\mathcal{D}_{216}$, the set of users decoded after $U_n$ is independent of $U_m$
($\mathbb{S}_{om_1}^{an} = \mathbb{S}_{om_2}^{an}$). -/
theorem decodedAfter_conventionalDecodingOrder_eq (m₁ m₂ n : Fin 3) :
    decodedAfter conventionalDecodingOrder m₁ n =
      decodedAfter conventionalDecodingOrder m₂ n := by
  rw [decodedAfter_conventionalDecodingOrder, decodedAfter_conventionalDecodingOrder]

/-- Under $\mathcal{D}_{216}$, the SIC interference fraction experienced while decoding $U_n$ is
the same at every receiver $U_m$. -/
theorem sicInterferenceFactor_conventionalDecodingOrder_eq (α : Fin 3 → ℝ) (ζ : ℝ)
    (n m₁ m₂ : Fin 3) :
    sicInterferenceFactor conventionalDecodingOrder α ζ n m₁ =
      sicInterferenceFactor conventionalDecodingOrder α ζ n m₂ :=
  sicInterferenceFactor_eq_of_decodedBefore_eq (decodedBefore_conventionalDecodingOrder_eq m₁ m₂ n)

/-- Closed-form expression for the SINR $\gamma^{216}_{nm}$ when $U_n$ is decoded by $U_m$
under the conventional decoding order $\mathcal{D}_{216}$ (Eq. 6). -/
theorem nomaSINR_conventionalDecodingOrder (α g : Fin 3 → ℝ) (ζ ρt : ℝ) (n m : Fin 3) :
    nomaSINR conventionalDecodingOrder α g ζ ρt n m =
      (α n * g m) /
        ((ζ * (∑ i ∈ Finset.univ.filter (fun i ↦ n < i), α i) +
            ∑ j ∈ Finset.univ.filter (fun j ↦ j < n), α j) * g m + 1 / ρt) := by
  rw [nomaSINR_def, sicInterferenceFactor_def,
    decodedBefore_conventionalDecodingOrder, decodedAfter_conventionalDecodingOrder]

/-- Under $\mathcal{D}_{216}$, for any target message $U_n$, a stronger receiver $U_{m_1}$
($m_1 < m_2$) achieves a strictly higher SINR than $U_{m_2}$ ($\gamma^{216}_{n m_2} <
\gamma^{216}_{n m_1}$). -/
theorem nomaSINR_conventionalDecodingOrder_strictAnti_receiver {α g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt)
    (n : Fin 3) {m₁ m₂ : Fin 3} (hm : m₁ < m₂) :
    nomaSINR conventionalDecodingOrder α g ζ ρt n m₂ <
      nomaSINR conventionalDecodingOrder α g ζ ρt n m₁ := by
  have hI :
      sicInterferenceFactor conventionalDecodingOrder α ζ n m₂ =
        sicInterferenceFactor conventionalDecodingOrder α ζ n m₁ :=
    sicInterferenceFactor_conventionalDecodingOrder_eq α ζ n m₂ m₁
  rw [nomaSINR_def, nomaSINR_def, ← hI]
  have hd₂ : 0 < sicInterferenceFactor conventionalDecodingOrder α ζ n m₂ * g m₂ + 1 / ρt :=
    nomaSINR_denom_pos conventionalDecodingOrder hα.nonneg hg.nonneg hζ hρ n m₂
  have hd₁ : 0 < sicInterferenceFactor conventionalDecodingOrder α ζ n m₂ * g m₁ + 1 / ρt := by
    rw [hI]
    exact nomaSINR_denom_pos conventionalDecodingOrder hα.nonneg hg.nonneg hζ hρ n m₁
  rw [div_lt_div_iff₀ hd₂ hd₁]
  have hsub : 0 < (α n * (1 / ρt)) * (g m₁ - g m₂) :=
    mul_pos (mul_pos (hα.pos n) (one_div_pos.mpr hρ)) (sub_pos.mpr (hg.lt_of_lt hm))
  linarith

/-- Under $\mathcal{D}_{216}$, for any target message $U_n$, a stronger receiver $U_{m_1}$
($m_1 < m_2$) achieves a strictly higher data rate than $U_{m_2}$ ($R^{216}_{n m_2} <
R^{216}_{n m_1}$). -/
theorem nomaDataRate_conventionalDecodingOrder_strictAnti_receiver {α g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt)
    (n : Fin 3) {m₁ m₂ : Fin 3} (hm : m₁ < m₂) :
    nomaDataRate conventionalDecodingOrder α g ζ ρt n m₂ <
      nomaDataRate conventionalDecodingOrder α g ζ ρt n m₁ := by
  rw [nomaDataRate_lt_nomaDataRate_iff
    (nomaSINR_nonneg conventionalDecodingOrder hα.nonneg hg.nonneg hζ hρ n m₂)
    (nomaSINR_nonneg conventionalDecodingOrder hα.nonneg hg.nonneg hζ hρ n m₁)]
  exact nomaSINR_conventionalDecodingOrder_strictAnti_receiver hα hg hζ hρ n hm

/-- Under $\mathcal{D}_{216}$, any stronger user $U_m$ ($m < n$) achieves a strictly higher SINR
when decoding weaker user $U_n$'s signal than $U_n$ achieves itself
($\gamma^{216}_{nn} < \gamma^{216}_{nm}$, Lemma 1). -/
theorem nomaSINR_conventionalDecodingOrder_lt_of_lt {α g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt)
    {m n : Fin 3} (hmn : m < n) :
    nomaSINR conventionalDecodingOrder α g ζ ρt n n <
      nomaSINR conventionalDecodingOrder α g ζ ρt n m :=
  nomaSINR_conventionalDecodingOrder_strictAnti_receiver hα hg hζ hρ n hmn

/-- Under $\mathcal{D}_{216}$, any stronger user $U_m$ ($m < n$) achieves a strictly higher data
rate when decoding weaker user $U_n$'s signal than $U_n$ achieves itself
($R^{216}_{nn} < R^{216}_{nm}$, Lemma 1). -/
theorem nomaDataRate_conventionalDecodingOrder_lt_of_lt {α g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt)
    {m n : Fin 3} (hmn : m < n) :
    nomaDataRate conventionalDecodingOrder α g ζ ρt n n <
      nomaDataRate conventionalDecodingOrder α g ζ ρt n m :=
  nomaDataRate_conventionalDecodingOrder_strictAnti_receiver hα hg hζ hρ n hmn

/-- For any weaker user $U_n$ ($0 < n$), the set $\{m \in \mathcal{N} \mid m < n\}$ of stronger
users is nonempty because it contains $U_1$ (`0 : Fin 3`). -/
theorem strongerUsers_nonempty {n : Fin 3} (hn : 0 < n) :
    (Finset.univ.filter (fun m : Fin 3 ↦ m < n)).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hn⟩⟩

/-- Under $\mathcal{D}_{216}$, for any weaker user $U_n$ ($0 < n$), the worst-case eavesdropper
rate is determined by the stronger users $m < n$ (Eq. 7). -/
theorem nomaSecrecyRate_conventionalDecodingOrder_eq_strongerUsers {α g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt)
    {n : Fin 3} (hn : 0 < n) :
    nomaSecrecyRate conventionalDecodingOrder α g ζ ρt n =
      max 0 (Real.logb 2 (1 + nomaSINR conventionalDecodingOrder α g ζ ρt n n) -
        (Finset.univ.filter (fun m : Fin 3 ↦ m < n)).sup' (strongerUsers_nonempty hn)
          (fun m ↦ Real.logb 2 (1 + nomaSINR conventionalDecodingOrder α g ζ ρt n m))) := by
  rw [nomaSecrecyRate_def, nomaDataRate_def]
  congr 2
  have hsup :
      maxEavesdropperRate conventionalDecodingOrder α g ζ ρt n =
        (Finset.univ.filter (fun m : Fin 3 ↦ m < n)).sup' (strongerUsers_nonempty hn)
          (fun m ↦ nomaDataRate conventionalDecodingOrder α g ζ ρt n m) := by
    apply le_antisymm
    · rw [maxEavesdropperRate_le_iff]
      intro m hmn
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · exact Finset.le_sup' (fun k ↦ nomaDataRate conventionalDecodingOrder α g ζ ρt n k)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hlt⟩)
      · have h0m : (0 : Fin 3) < m := lt_trans hn hgt
        have hle0 :
            nomaDataRate conventionalDecodingOrder α g ζ ρt n m ≤
              nomaDataRate conventionalDecodingOrder α g ζ ρt n 0 :=
          le_of_lt (nomaDataRate_conventionalDecodingOrder_strictAnti_receiver hα hg hζ hρ n h0m)
        exact le_trans hle0
          (Finset.le_sup' (fun k ↦ nomaDataRate conventionalDecodingOrder α g ζ ρt n k)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hn⟩))
    · rw [Finset.sup'_le_iff]
      intro m hm
      rw [Finset.mem_filter] at hm
      exact le_maxEavesdropperRate conventionalDecodingOrder α g ζ ρt (ne_of_lt hm.2)
  rw [hsup]
  refine Finset.sup'_congr (strongerUsers_nonempty hn) rfl fun m _ ↦ ?_
  rw [nomaDataRate_def]

/-- Under $\mathcal{D}_{216}$, the information of any weaker user $U_n$ cannot be secured against
a stronger user $U_m$ ($m < n$), resulting in $R^{216}_{sn} = 0$ (Lemma 1). -/
theorem nomaSecrecyRate_conventionalDecodingOrder_eq_zero_of_lt {α g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt)
    {m n : Fin 3} (hmn : m < n) :
    nomaSecrecyRate conventionalDecodingOrder α g ζ ρt n = 0 :=
  nomaSecrecyRate_eq_zero_of_le conventionalDecodingOrder α g ζ ρt (ne_of_lt hmn)
    (le_of_lt (nomaDataRate_conventionalDecodingOrder_lt_of_lt hα hg hζ hρ hmn))

/-- Under $\mathcal{D}_{216}$, user $U_2$'s secrecy rate is identically zero ($R^{216}_{s2} = 0$,
Remark 1). -/
theorem nomaSecrecyRate_conventionalDecodingOrder_one_eq_zero {α g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt) :
    nomaSecrecyRate conventionalDecodingOrder α g ζ ρt 1 = 0 :=
  nomaSecrecyRate_conventionalDecodingOrder_eq_zero_of_lt hα hg hζ hρ (m := 0) (by decide)

/-- Under $\mathcal{D}_{216}$, user $U_3$'s secrecy rate is identically zero ($R^{216}_{s3} = 0$,
Remark 1). -/
theorem nomaSecrecyRate_conventionalDecodingOrder_two_eq_zero {α g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt) :
    nomaSecrecyRate conventionalDecodingOrder α g ζ ρt 2 = 0 :=
  nomaSecrecyRate_conventionalDecodingOrder_eq_zero_of_lt hα hg hζ hρ (m := 0) (by decide)

/-- Under $\mathcal{D}_{216}$, the strongest user $U_1$ (`0`) achieves a strictly positive
secrecy rate ($R^{216}_{s1} > 0$, Remark 1). -/
theorem nomaSecrecyRate_conventionalDecodingOrder_zero_pos {α g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt) :
    0 < nomaSecrecyRate conventionalDecodingOrder α g ζ ρt 0 := by
  rw [nomaSecrecyRate_pos_iff_sinr conventionalDecodingOrder hα hg hζ hρ 0]
  intro m hm
  exact nomaSINR_conventionalDecodingOrder_strictAnti_receiver hα hg hζ hρ 0
    (Fin.pos_iff_ne_zero.mpr hm)

/-- Complete characterization of secrecy under $\mathcal{D}_{216}$: user $U_n$ achieves positive
secrecy rate if and only if $n = 0$ (Remark 1). -/
theorem nomaSecrecyRate_conventionalDecodingOrder_pos_iff {α g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt)
    (n : Fin 3) :
    0 < nomaSecrecyRate conventionalDecodingOrder α g ζ ρt n ↔ n = 0 := by
  fin_cases n <;> dsimp
  · exact iff_of_true (nomaSecrecyRate_conventionalDecodingOrder_zero_pos hα hg hζ hρ) rfl
  · rw [nomaSecrecyRate_conventionalDecodingOrder_one_eq_zero hα hg hζ hρ]
    simp only [lt_self_iff_false, false_iff]; decide
  · rw [nomaSecrecyRate_conventionalDecodingOrder_two_eq_zero hα hg hζ hρ]
    simp only [lt_self_iff_false, false_iff]; decide

/-! ### Section III-B: Decoding Order Strategy from a Secrecy Perspective and Algorithm 2 -/

/-- If $m < n$ and $\mathbb{S}_{on}^{bn} = \mathbb{S}_{om}^{bn}$, then $U_m$ achieves strictly
higher SINR than $U_n$ when decoding $U_n$ ($\gamma^o_{nn} < \gamma^o_{nm}$, Eqs. 8–9). -/
theorem nomaSINR_lt_of_lt_of_decodedBefore_eq {D : SystemDecodingOrder 3} {α g : Fin 3 → ℝ}
    {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ)
    (hρ : 0 < ρt) {m n : Fin 3} (hmn : m < n)
    (hS : decodedBefore D n n = decodedBefore D m n) :
    nomaSINR D α g ζ ρt n n < nomaSINR D α g ζ ρt n m :=
  nomaSINR_lt_of_sicInterferenceFactor_eq D hα hg hζ hρ
    (sicInterferenceFactor_eq_of_decodedBefore_eq hS) (hg.lt_of_lt hmn)

/-- If $m < n$ and $\mathbb{S}_{on}^{bn} = \mathbb{S}_{om}^{bn}$, then $U_m$ achieves strictly
higher data rate than $U_n$ when decoding $U_n$ ($R^o_{nn} < R^o_{nm}$). -/
theorem nomaDataRate_lt_of_lt_of_decodedBefore_eq {D : SystemDecodingOrder 3} {α g : Fin 3 → ℝ}
    {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ)
    (hρ : 0 < ρt) {m n : Fin 3} (hmn : m < n)
    (hS : decodedBefore D n n = decodedBefore D m n) :
    nomaDataRate D α g ζ ρt n n < nomaDataRate D α g ζ ρt n m := by
  rw [nomaDataRate_lt_nomaDataRate_iff
    (nomaSINR_nonneg D hα.nonneg hg.nonneg hζ hρ n n)
    (nomaSINR_nonneg D hα.nonneg hg.nonneg hζ hρ n m)]
  exact nomaSINR_lt_of_lt_of_decodedBefore_eq hα hg hζ hρ hmn hS

/-- If $m < n$ and $\mathbb{S}_{on}^{bn} = \mathbb{S}_{om}^{bn}$, then $R^o_{sn} = 0$. -/
theorem nomaSecrecyRate_eq_zero_of_lt_of_decodedBefore_eq {D : SystemDecodingOrder 3}
    {α g : Fin 3 → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ : 0 ≤ ζ) (hρ : 0 < ρt) {m n : Fin 3} (hmn : m < n)
    (hS : decodedBefore D n n = decodedBefore D m n) :
    nomaSecrecyRate D α g ζ ρt n = 0 :=
  nomaSecrecyRate_eq_zero_of_le D α g ζ ρt (ne_of_lt hmn)
    (le_of_lt (nomaDataRate_lt_of_lt_of_decodedBefore_eq hα hg hζ hρ hmn hS))

/-- For $U_n$ to achieve strictly higher direct SINR than $U_m$ ($m < n$) when decoding $U_n$,
we must have $\mathbb{S}_{on}^{bn} \neq \mathbb{S}_{om}^{bn}$ (Lemma 2). -/
theorem decodedBefore_ne_of_lt_of_nomaSINR_lt {D : SystemDecodingOrder 3} {α g : Fin 3 → ℝ}
    {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ)
    (hρ : 0 < ρt) {m n : Fin 3} (hmn : m < n)
    (hγ : nomaSINR D α g ζ ρt n m < nomaSINR D α g ζ ρt n n) :
    decodedBefore D n n ≠ decodedBefore D m n :=
  fun hS ↦ lt_asymm hγ (nomaSINR_lt_of_lt_of_decodedBefore_eq hα hg hζ hρ hmn hS)

/-- For $U_n$ to achieve strictly higher direct data rate than $U_m$ ($m < n$) when decoding
$U_n$, we must have $\mathbb{S}_{on}^{bn} \neq \mathbb{S}_{om}^{bn}$ (Lemma 2). -/
theorem decodedBefore_ne_of_lt_of_nomaDataRate_lt {D : SystemDecodingOrder 3} {α g : Fin 3 → ℝ}
    {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ)
    (hρ : 0 < ρt) {m n : Fin 3} (hmn : m < n)
    (hR : nomaDataRate D α g ζ ρt n m < nomaDataRate D α g ζ ρt n n) :
    decodedBefore D n n ≠ decodedBefore D m n :=
  fun hS ↦ lt_asymm hR (nomaDataRate_lt_of_lt_of_decodedBefore_eq hα hg hζ hρ hmn hS)

/-- For $R^o_{sn} > 0$ at any weaker user $U_n$ against $U_m$ ($m < n$), we must have
$\mathbb{S}_{on}^{bn} \neq \mathbb{S}_{om}^{bn}$ (Lemma 2). -/
theorem decodedBefore_ne_of_lt_of_nomaSecrecyRate_pos {D : SystemDecodingOrder 3}
    {α g : Fin 3 → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ : 0 ≤ ζ) (hρ : 0 < ρt) {m n : Fin 3} (hmn : m < n)
    (hRs : 0 < nomaSecrecyRate D α g ζ ρt n) :
    decodedBefore D n n ≠ decodedBefore D m n := by
  intro hS
  rw [nomaSecrecyRate_eq_zero_of_lt_of_decodedBefore_eq hα hg hζ hρ hmn hS] at hRs
  exact lt_irrefl 0 hRs

/-- Any 3-user decoding order $D$ providing positive secrecy rates for all users must satisfy
`IsSecureDecodingOrder D` (Lemma 2). -/
theorem isSecureDecodingOrder_of_forall_nomaSecrecyRate_pos {D : SystemDecodingOrder 3}
    {α g : Fin 3 → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ : 0 ≤ ζ) (hρ : 0 < ρt) (hRs : ∀ n : Fin 3, 0 < nomaSecrecyRate D α g ζ ρt n) :
    IsSecureDecodingOrder D := by
  rw [isSecureDecodingOrder_iff]
  intro m n hmn
  exact decodedBefore_ne_of_lt_of_nomaSecrecyRate_pos hα hg hζ hρ hmn (hRs n)

/-- Stagewise matrix check for column pair `(c2, c1)` with target user `q = c1` (Algorithm 2):
at stage `0` or `2` it fails if both columns decode `c1`; at stage `1` it fails if both decode
`c1` and decoded the same user at stage `0`. -/
@[expose] def algo2PairPass (D : SystemDecodingOrder 3) (c2 c1 : Fin 3) : Bool :=
  !(D c1 0 == c1 && D c2 0 == c1) &&
  !(D c1 1 == c1 && D c2 1 == c1 && D c1 0 == D c2 0) &&
  !(D c1 2 == c1 && D c2 2 == c1)

theorem algo2PairPass_def (D : SystemDecodingOrder 3) (c2 c1 : Fin 3) :
    algo2PairPass D c2 c1 =
      (!(D c1 0 == c1 && D c2 0 == c1) &&
       !(D c1 1 == c1 && D c2 1 == c1 && D c1 0 == D c2 0) &&
       !(D c1 2 == c1 && D c2 2 == c1)) :=
  rfl

/-- Boolean test checking `algo2PairPass D c2 c1` over all column pairs `c2 < c1`
(Algorithm 2). -/
@[expose] def algo2Check (D : SystemDecodingOrder 3) : Bool :=
  decide (∀ c2 c1 : Fin 3, c2 < c1 → algo2PairPass D c2 c1 = true)

theorem algo2Check_def (D : SystemDecodingOrder 3) :
    algo2Check D = decide (∀ c2 c1 : Fin 3, c2 < c1 → algo2PairPass D c2 c1 = true) :=
  rfl

/-- Explicit expansion of `algo2Check` over `(0, 1)`, `(0, 2)`, and `(1, 2)`. -/
theorem algo2Check_eq_and (D : SystemDecodingOrder 3) :
    algo2Check D = (algo2PairPass D 0 1 && algo2PairPass D 0 2 && algo2PairPass D 1 2) := by
  rw [algo2Check_def]
  cases h01 : algo2PairPass D 0 1 <;>
    cases h02 : algo2PairPass D 0 2 <;>
    cases h12 : algo2PairPass D 1 2 <;>
    simp only [Bool.and_self, Bool.and_true, Bool.and_false, decide_eq_true_iff,
      decide_eq_false_iff_not] <;>
    try exact fun h ↦ Bool.false_ne_true (h01 ▸ h 0 1 (by decide))
  · exact fun h ↦ Bool.false_ne_true (h02 ▸ h 0 2 (by decide))
  · exact fun h ↦ Bool.false_ne_true (h02 ▸ h 0 2 (by decide))
  · exact fun h ↦ Bool.false_ne_true (h12 ▸ h 1 2 (by decide))
  · intro c2 c1 hlt
    fin_cases c2 <;> fin_cases c1 <;>
      first | exact False.elim (lt_irrefl _ hlt)
            | exact False.elim (not_lt_of_gt (by decide) hlt)
            | assumption

/-- The finset $\mathbb{S}$ of system decoding orders selected by `algo2Check` (Algorithm 2). -/
@[expose] def algo2SecureDecodingOrders : Finset (SystemDecodingOrder 3) :=
  Finset.univ.filter (fun D ↦ algo2Check D = true)

theorem algo2SecureDecodingOrders_def :
    algo2SecureDecodingOrders = Finset.univ.filter (fun D ↦ algo2Check D = true) :=
  rfl

@[simp, grind =]
theorem mem_algo2SecureDecodingOrders (D : SystemDecodingOrder 3) :
    D ∈ algo2SecureDecodingOrders ↔ algo2Check D = true := by
  rw [algo2SecureDecodingOrders_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem algo2PairPass_aux (u v : Fin 6) (n : Fin 3) :
    ((!(userPerm u 0 == n && userPerm v 0 == n) &&
      !(userPerm u 1 == n && userPerm v 1 == n && userPerm u 0 == userPerm v 0) &&
      !(userPerm u 2 == n && userPerm v 2 == n)) = true) ↔
      Finset.univ.filter (fun i : Fin 3 ↦ (userPerm u).symm i < (userPerm u).symm n) ≠
        Finset.univ.filter (fun i : Fin 3 ↦ (userPerm v).symm i < (userPerm v).symm n) := by
  revert u v n
  decide

/-- The stagewise column-pair test `algo2PairPass D m n` succeeds if and only if
$\mathbb{S}_{on}^{bn} \neq \mathbb{S}_{om}^{bn}$. -/
@[simp, grind =]
theorem algo2PairPass_eq_true_iff (D : SystemDecodingOrder 3) (m n : Fin 3) :
    algo2PairPass D m n = true ↔ decodedBefore D n n ≠ decodedBefore D m n := by
  rw [algo2PairPass_def, decodedBefore_def, decodedBefore_def]
  have hu : D n = userPerm (userPermIndex (D n)) := (userPerm_userPermIndex (D n)).symm
  have hv : D m = userPerm (userPermIndex (D m)) := (userPerm_userPermIndex (D m)).symm
  let u := userPermIndex (D n)
  let v := userPermIndex (D m)
  change ((!(D n 0 == n && D m 0 == n) &&
      !(D n 1 == n && D m 1 == n && D n 0 == D m 0) &&
      !(D n 2 == n && D m 2 == n)) = true) ↔
      Finset.univ.filter (fun i : Fin 3 ↦ (D n).symm i < (D n).symm n) ≠
        Finset.univ.filter (fun i : Fin 3 ↦ (D m).symm i < (D m).symm n)
  rw [hu, hv]
  exact algo2PairPass_aux u v n

/-- The stagewise matrix check `algo2Check D` succeeds iff `IsSecureDecodingOrder D`. -/
@[simp, grind =]
theorem algo2Check_eq_true_iff (D : SystemDecodingOrder 3) :
    algo2Check D = true ↔ IsSecureDecodingOrder D := by
  rw [algo2Check_def, decide_eq_true_iff, isSecureDecodingOrder_iff]
  simp only [algo2PairPass_eq_true_iff]

/-- `algo2SecureDecodingOrders` coincides with `secureDecodingOrders`. -/
theorem algo2SecureDecodingOrders_eq_secureDecodingOrders :
    algo2SecureDecodingOrders = secureDecodingOrders := by
  ext D
  rw [mem_algo2SecureDecodingOrders, mem_secureDecodingOrders, algo2Check_eq_true_iff]

private theorem card_algo2Check_fin216 :
    ((Finset.univ : Finset (Fin 216)).filter
      (fun o ↦ algo2Check (algo1SystemDecodingOrder o) = true)).card = 76 := by
  decide

/-- The stagewise test `algo2SecureDecodingOrders` selects $76$ orders (Section IV-A). -/
theorem card_algo2SecureDecodingOrders :
    algo2SecureDecodingOrders.card = 76 := by
  have hmap :
      algo2SecureDecodingOrders =
        ((Finset.univ : Finset (Fin 216)).filter
          (fun o ↦ algo2Check (algo1SystemDecodingOrder o) = true)).map
            algo1Equiv.toEmbedding := by
    ext D
    rw [mem_algo2SecureDecodingOrders, Finset.mem_map_equiv]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, algo1Equiv_symm_apply]
    have hD : algo1SystemDecodingOrder (algo1Index D) = D := algo1Equiv.right_inv D
    rw [hD]
  rw [hmap, Finset.card_map, card_algo2Check_fin216]

/-- Out of $216$ 3-user system decoding orders, $76$ belong to $\mathbb{S}$ (Section IV-A). -/
theorem card_secureDecodingOrders :
    secureDecodingOrders.card = 76 := by
  rw [← algo2SecureDecodingOrders_eq_secureDecodingOrders, card_algo2SecureDecodingOrders]

/-- The conventional system decoding order $\mathcal{D}_{216}$ is not in $\mathbb{S}$. -/
theorem not_isSecureDecodingOrder_conventionalDecodingOrder :
    ¬ IsSecureDecodingOrder conventionalDecodingOrder := by
  rw [← algo2Check_eq_true_iff]
  decide

/-- The conventional system decoding order $\mathcal{D}_{216}$ does not belong to
`secureDecodingOrders`. -/
theorem conventionalDecodingOrder_notMem_secureDecodingOrders :
    conventionalDecodingOrder ∉ secureDecodingOrders := by
  rw [mem_secureDecodingOrders]
  exact not_isSecureDecodingOrder_conventionalDecodingOrder

/-- The sub-optimal system decoding order $\mathcal{D}_{10}$ satisfies `IsSecureDecodingOrder`.
-/
theorem isSecureDecodingOrder_suboptimalDecodingOrder :
    IsSecureDecodingOrder suboptimalDecodingOrder := by
  rw [← algo2Check_eq_true_iff]
  decide

/-- The proposed sub-optimal system decoding order $\mathcal{D}_{10}$ belongs to $\mathbb{S}$. -/
theorem suboptimalDecodingOrder_mem_secureDecodingOrders :
    suboptimalDecodingOrder ∈ secureDecodingOrders := by
  rw [mem_secureDecodingOrders]
  exact isSecureDecodingOrder_suboptimalDecodingOrder

/-- The set $\mathbb{S}$ of 3-user Lemma 2 candidate decoding orders is nonempty. -/
theorem secureDecodingOrders_nonempty :
    secureDecodingOrders.Nonempty :=
  ⟨suboptimalDecodingOrder, suboptimalDecodingOrder_mem_secureDecodingOrders⟩

/-! ### Case-1 Erratum: Lemma 2 Sufficiency Disproof and Exact 14-Order Repair -/

/-- Strengthened subset obstruction for SINR: if $\mathbb{S}_{on}^{bn} \subseteq
\mathbb{S}_{om}^{bn}$ for a stronger user $m < n$ with $0 \le \zeta \le 1$, then
$\gamma^o_{nn} < \gamma^o_{nm}$. -/
theorem nomaSINR_lt_of_lt_of_decodedBefore_subset {D : SystemDecodingOrder 3} {α g : Fin 3 → ℝ}
    {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g) (hζ₀ : 0 ≤ ζ)
    (hζ₁ : ζ ≤ 1) (hρ : 0 < ρt) {m n : Fin 3} (hmn : m < n)
    (hsub : decodedBefore D n n ⊆ decodedBefore D m n) :
    nomaSINR D α g ζ ρt n n < nomaSINR D α g ζ ρt n m :=
  nomaSINR_lt_of_sicInterferenceFactor_le D hα hg hζ₀ hρ
    (sicInterferenceFactor_le_of_decodedBefore_subset hα.nonneg hζ₁ hsub) (hg.lt_of_lt hmn)

/-- Strengthened subset obstruction for data rates: if $\mathbb{S}_{on}^{bn} \subseteq
\mathbb{S}_{om}^{bn}$ for $m < n$ with $0 \le \zeta \le 1$, then $R^o_{nn} < R^o_{nm}$. -/
theorem nomaDataRate_lt_of_lt_of_decodedBefore_subset {D : SystemDecodingOrder 3} {α g : Fin 3 → ℝ}
    {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g) (hζ₀ : 0 ≤ ζ)
    (hζ₁ : ζ ≤ 1) (hρ : 0 < ρt) {m n : Fin 3} (hmn : m < n)
    (hsub : decodedBefore D n n ⊆ decodedBefore D m n) :
    nomaDataRate D α g ζ ρt n n < nomaDataRate D α g ζ ρt n m := by
  rw [nomaDataRate_lt_nomaDataRate_iff
    (nomaSINR_nonneg D hα.nonneg hg.nonneg hζ₀ hρ n n)
    (nomaSINR_nonneg D hα.nonneg hg.nonneg hζ₀ hρ n m)]
  exact nomaSINR_lt_of_lt_of_decodedBefore_subset hα hg hζ₀ hζ₁ hρ hmn hsub

/-- Strengthened subset obstruction for secrecy rates: if $\mathbb{S}_{on}^{bn} \subseteq
\mathbb{S}_{om}^{bn}$ for some $m < n$ with $0 \le \zeta \le 1$, then $R^o_{sn} = 0$. -/
theorem nomaSecrecyRate_eq_zero_of_lt_of_decodedBefore_subset {D : SystemDecodingOrder 3}
    {α g : Fin 3 → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hρ : 0 < ρt) {m n : Fin 3} (hmn : m < n)
    (hsub : decodedBefore D n n ⊆ decodedBefore D m n) :
    nomaSecrecyRate D α g ζ ρt n = 0 :=
  nomaSecrecyRate_eq_zero_of_le D α g ζ ρt (ne_of_lt hmn)
    (le_of_lt (nomaDataRate_lt_of_lt_of_decodedBefore_subset hα hg hζ₀ hζ₁ hρ hmn hsub))

/-- Any 3-user decoding order $D$ yielding positive secrecy rates for all users when
$0 \le \zeta \le 1$ must satisfy `IsSubsetFreeSecureOrder D`. -/
theorem isSubsetFreeSecureOrder_of_forall_nomaSecrecyRate_pos {D : SystemDecodingOrder 3}
    {α g : Fin 3 → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hρ : 0 < ρt)
    (hRs : ∀ n : Fin 3, 0 < nomaSecrecyRate D α g ζ ρt n) :
    IsSubsetFreeSecureOrder D := by
  rw [isSubsetFreeSecureOrder_iff]
  intro m n hmn hsub
  have hz := nomaSecrecyRate_eq_zero_of_lt_of_decodedBefore_subset hα hg hζ₀ hζ₁ hρ hmn hsub
  exact lt_irrefl 0 (hz ▸ hRs n)

private theorem card_subsetFreeCheck_fin216 :
    ((Finset.univ : Finset (Fin 216)).filter
      (fun o ↦ decide (IsSubsetFreeSecureOrder (algo1SystemDecodingOrder o)))).card = 15 := by
  decide

/-- Exactly $15$ of the $216$ 3-user decoding orders satisfy `IsSubsetFreeSecureOrder`. -/
theorem card_subsetFreeSecureOrders :
    subsetFreeSecureOrders.card = 15 := by
  have hmap :
      subsetFreeSecureOrders =
        ((Finset.univ : Finset (Fin 216)).filter
          (fun o ↦ decide (IsSubsetFreeSecureOrder (algo1SystemDecodingOrder o)))).map
            algo1Equiv.toEmbedding := by
    ext D
    rw [mem_subsetFreeSecureOrders, Finset.mem_map_equiv]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      algo1Equiv_symm_apply]
    have hD : algo1SystemDecodingOrder (algo1Index D) = D := algo1Equiv.right_inv D
    rw [hD]
  rw [hmap, Finset.card_map, card_subsetFreeCheck_fin216]

/-- Exactly $61$ of the $76$ orders in `secureDecodingOrders` ($\mathbb{S}$) violate
subset-freeness and therefore cannot achieve positive all-user secrecy. -/
theorem card_secureDecodingOrders_sdiff_subsetFree :
    (secureDecodingOrders \ subsetFreeSecureOrders).card = 61 := by
  rw [Finset.card_sdiff_of_subset subsetFreeSecureOrders_subset_secureDecodingOrders,
    card_secureDecodingOrders, card_subsetFreeSecureOrders]

/-- The order $\mathcal{D}_{182} = \mathrm{algo1SystemDecodingOrder}\, 181$ belongs to
`secureDecodingOrders` ($\mathbb{S}$). -/
theorem algo1SystemDecodingOrder_181_mem_secureDecodingOrders :
    algo1SystemDecodingOrder ⟨181, by decide⟩ ∈ secureDecodingOrders := by
  rw [mem_secureDecodingOrders, ← algo2Check_eq_true_iff]
  decide

/-- The order $\mathcal{D}_{182} = \mathrm{algo1SystemDecodingOrder}\, 181$ violates
`IsSubsetFreeSecureOrder`. -/
theorem not_isSubsetFreeSecureOrder_algo1SystemDecodingOrder_181 :
    ¬ IsSubsetFreeSecureOrder (algo1SystemDecodingOrder ⟨181, by decide⟩) := by
  decide

/-- Under $\mathcal{D}_{182}$, user $U_2$ (`1`) has identically zero secrecy rate for all valid
parameters ($\alpha, g, \zeta, \rho_t$) with $0 \le \zeta \le 1$. -/
theorem nomaSecrecyRate_algo1SystemDecodingOrder_181_one_eq_zero
    {α g : Fin 3 → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hρ : 0 < ρt) :
    nomaSecrecyRate (algo1SystemDecodingOrder ⟨181, by decide⟩) α g ζ ρt 1 = 0 :=
  nomaSecrecyRate_eq_zero_of_lt_of_decodedBefore_subset hα hg hζ₀ hζ₁ hρ (m := 0) (by decide)
    (by decide)

/-- Under $\mathcal{D}_{182}$, user $U_3$ (`2`) has identically zero secrecy rate for all valid
parameters ($\alpha, g, \zeta, \rho_t$) with $0 \le \zeta \le 1$. -/
theorem nomaSecrecyRate_algo1SystemDecodingOrder_181_two_eq_zero
    {α g : Fin 3 → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hρ : 0 < ρt) :
    nomaSecrecyRate (algo1SystemDecodingOrder ⟨181, by decide⟩) α g ζ ρt 2 = 0 :=
  nomaSecrecyRate_eq_zero_of_lt_of_decodedBefore_subset hα hg hζ₀ hζ₁ hρ (m := 0) (by decide)
    (by decide)

/-- Feasibility predicate expressing that decoding order $D$ admits at least one valid tuple
$(\alpha, g, \zeta, \rho_t)$ yielding strictly positive secrecy rates for all three users. -/
def CanAllUsersAchievePositiveSecrecy (D : SystemDecodingOrder 3) : Prop :=
  ∃ (α g : Fin 3 → ℝ) (ζ ρt : ℝ),
    IsValidPowerAlloc α ∧ IsSortedChannelGains g ∧ 0 ≤ ζ ∧ ζ ≤ 1 ∧ 0 < ρt ∧
      ∀ n : Fin 3, 0 < nomaSecrecyRate D α g ζ ρt n

theorem canAllUsersAchievePositiveSecrecy_def (D : SystemDecodingOrder 3) :
    CanAllUsersAchievePositiveSecrecy D =
      (∃ (α g : Fin 3 → ℝ) (ζ ρt : ℝ),
        IsValidPowerAlloc α ∧ IsSortedChannelGains g ∧ 0 ≤ ζ ∧ ζ ≤ 1 ∧ 0 < ρt ∧
          ∀ n : Fin 3, 0 < nomaSecrecyRate D α g ζ ρt n) := by
  unfold CanAllUsersAchievePositiveSecrecy
  rfl

theorem canAllUsersAchievePositiveSecrecy_iff (D : SystemDecodingOrder 3) :
    CanAllUsersAchievePositiveSecrecy D ↔
      ∃ (α g : Fin 3 → ℝ) (ζ ρt : ℝ),
        IsValidPowerAlloc α ∧ IsSortedChannelGains g ∧ 0 ≤ ζ ∧ ζ ≤ 1 ∧ 0 < ρt ∧
          ∀ n : Fin 3, 0 < nomaSecrecyRate D α g ζ ρt n := by
  rw [canAllUsersAchievePositiveSecrecy_def]

/-- Any order violating `IsSubsetFreeSecureOrder` fails `CanAllUsersAchievePositiveSecrecy`. -/
theorem not_canAllUsersAchievePositiveSecrecy_of_not_isSubsetFreeSecureOrder
    {D : SystemDecodingOrder 3} (h : ¬ IsSubsetFreeSecureOrder D) :
    ¬ CanAllUsersAchievePositiveSecrecy D := by
  rw [canAllUsersAchievePositiveSecrecy_iff]
  rintro ⟨α, g, ζ, ρt, hα, hg, hζ₀, hζ₁, hρ, hRs⟩
  exact h (isSubsetFreeSecureOrder_of_forall_nomaSecrecyRate_pos hα hg hζ₀ hζ₁ hρ hRs)

/-- Case-1 refutation of the sufficiency claim in `WCNC_draft.tex:174, 225`: not every decoding
order in $\mathbb{S}$ (`secureDecodingOrders`) can ensure positive secrecy rates to all users. -/
theorem not_forall_secureDecodingOrder_canAllUsersAchievePositiveSecrecy :
    ¬ ∀ D ∈ secureDecodingOrders, CanAllUsersAchievePositiveSecrecy D :=
  fun h ↦ not_canAllUsersAchievePositiveSecrecy_of_not_isSubsetFreeSecureOrder
    not_isSubsetFreeSecureOrder_algo1SystemDecodingOrder_181
    (h _ algo1SystemDecodingOrder_181_mem_secureDecodingOrders)

/-- The order $\mathcal{D}_{70} = \mathrm{algo1SystemDecodingOrder}\, 69$ satisfies
`IsSubsetFreeSecureOrder` and belongs to the 15-element set `subsetFreeSecureOrders`. -/
theorem algo1SystemDecodingOrder_69_mem_subsetFreeSecureOrders :
    algo1SystemDecodingOrder ⟨69, by decide⟩ ∈ subsetFreeSecureOrders := by
  rw [mem_subsetFreeSecureOrders]
  decide

/-- Even though $\mathcal{D}_{70} = \mathrm{algo1SystemDecodingOrder}\, 69$ is subset-free, it
still cannot achieve positive secrecy rates for all three users simultaneously. -/
theorem not_canAllUsersAchievePositiveSecrecy_algo1SystemDecodingOrder_69 :
    ¬ CanAllUsersAchievePositiveSecrecy (algo1SystemDecodingOrder ⟨69, by decide⟩) := by
  rw [canAllUsersAchievePositiveSecrecy_iff]
  rintro ⟨α, g, ζ, ρt, hα, hg, hζ₀, hζ₁, hρ, hRs⟩
  let D : SystemDecodingOrder 3 := algo1SystemDecodingOrder ⟨69, by decide⟩
  have hI11 : sicInterferenceFactor D α ζ 1 1 = ζ * α 2 + α 0 := by
    rw [sicInterferenceFactor_def, show decodedBefore D 1 1 = {2} by decide,
      show decodedAfter D 1 1 = {0} by decide, Finset.sum_singleton, Finset.sum_singleton]
  have hI12 : sicInterferenceFactor D α ζ 1 2 = ζ * (α 0 + α 2) := by
    rw [sicInterferenceFactor_def, show decodedBefore D 2 1 = {0, 2} by decide,
      show decodedAfter D 2 1 = ∅ by decide, Finset.sum_pair (by decide), Finset.sum_empty,
      add_zero]
  have hI22 : sicInterferenceFactor D α ζ 2 2 = ζ * α 0 + α 1 := by
    rw [sicInterferenceFactor_def, show decodedBefore D 2 2 = {0} by decide,
      show decodedAfter D 2 2 = {1} by decide, Finset.sum_singleton, Finset.sum_singleton]
  have hI20 : sicInterferenceFactor D α ζ 2 0 = ζ * α 1 + α 0 := by
    rw [sicInterferenceFactor_def, show decodedBefore D 0 2 = {1} by decide,
      show decodedAfter D 0 2 = {0} by decide, Finset.sum_singleton, Finset.sum_singleton]
  have hsinr1 : nomaSINR D α g ζ ρt 1 2 < nomaSINR D α g ζ ρt 1 1 :=
    (nomaSecrecyRate_pos_iff_sinr D hα hg hζ₀ hρ 1).mp (hRs 1) 2 (by decide)
  have hsinr2 : nomaSINR D α g ζ ρt 2 0 < nomaSINR D α g ζ ρt 2 2 :=
    (nomaSecrecyRate_pos_iff_sinr D hα hg hζ₀ hρ 2).mp (hRs 2) 0 (by decide)
  rw [nomaSINR_def, nomaSINR_def, div_lt_div_iff₀
    (nomaSINR_denom_pos D hα.nonneg hg.nonneg hζ₀ hρ 1 2)
    (nomaSINR_denom_pos D hα.nonneg hg.nonneg hζ₀ hρ 1 1), hI11, hI12] at hsinr1
  rw [nomaSINR_def, nomaSINR_def, div_lt_div_iff₀
    (nomaSINR_denom_pos D hα.nonneg hg.nonneg hζ₀ hρ 2 0)
    (nomaSINR_denom_pos D hα.nonneg hg.nonneg hζ₀ hρ 2 2), hI22, hI20] at hsinr2
  have hsinr1' :
      g 2 * ((ζ * α 2 + α 0) * g 1 + 1 / ρt) < g 1 * (ζ * (α 0 + α 2) * g 2 + 1 / ρt) := by
    refine lt_of_mul_lt_mul_left ?_ (hα.nonneg 1)
    have h1 : α 1 * (g 2 * ((ζ * α 2 + α 0) * g 1 + 1 / ρt)) =
        α 1 * g 2 * ((ζ * α 2 + α 0) * g 1 + 1 / ρt) := by ring
    have h2 : α 1 * (g 1 * (ζ * (α 0 + α 2) * g 2 + 1 / ρt)) =
        α 1 * g 1 * (ζ * (α 0 + α 2) * g 2 + 1 / ρt) := by ring
    linarith
  have hsinr2' :
      g 0 * ((ζ * α 0 + α 1) * g 2 + 1 / ρt) < g 2 * ((ζ * α 1 + α 0) * g 0 + 1 / ρt) := by
    refine lt_of_mul_lt_mul_left ?_ (hα.nonneg 2)
    have h1 : α 2 * (g 0 * ((ζ * α 0 + α 1) * g 2 + 1 / ρt)) =
        α 2 * g 0 * ((ζ * α 0 + α 1) * g 2 + 1 / ρt) := by ring
    have h2 : α 2 * (g 2 * ((ζ * α 1 + α 0) * g 0 + 1 / ρt)) =
        α 2 * g 2 * ((ζ * α 1 + α 0) * g 0 + 1 / ρt) := by ring
    linarith
  have hbound1 : (1 - ζ) * α 0 * g 1 * g 2 < (g 1 - g 2) / ρt := by
    have hid : (g 1 - g 2) / ρt - (1 - ζ) * α 0 * g 1 * g 2 =
        g 1 * (ζ * (α 0 + α 2) * g 2 + 1 / ρt) -
          g 2 * ((ζ * α 2 + α 0) * g 1 + 1 / ρt) := by ring
    linarith
  have hbound1' : (1 - ζ) * α 0 * g 0 * g 1 * g 2 < (g 1 - g 2) * g 0 / ρt := by
    have hmul := mul_lt_mul_of_pos_right hbound1 (hg.pos 0)
    have hr : (g 1 - g 2) / ρt * g 0 = (g 1 - g 2) * g 0 / ρt := by ring
    have hl : (1 - ζ) * α 0 * g 1 * g 2 * g 0 = (1 - ζ) * α 0 * g 0 * g 1 * g 2 := by ring
    linarith
  have hbound2 : (g 0 - g 2) / ρt < (1 - ζ) * (α 0 - α 1) * g 0 * g 2 := by
    have hid : (1 - ζ) * (α 0 - α 1) * g 0 * g 2 - (g 0 - g 2) / ρt =
        g 2 * ((ζ * α 1 + α 0) * g 0 + 1 / ρt) -
          g 0 * ((ζ * α 0 + α 1) * g 2 + 1 / ρt) := by ring
    linarith
  have hα1_nonneg : 0 ≤ (1 - ζ) * α 1 * g 0 * g 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hζ₁) (hα.nonneg 1)) (hg.nonneg 0))
      (hg.nonneg 2)
  have hbound2' : (g 0 - g 2) * g 1 / ρt < (1 - ζ) * α 0 * g 0 * g 1 * g 2 := by
    have hid : (1 - ζ) * α 0 * g 0 * g 2 - (1 - ζ) * (α 0 - α 1) * g 0 * g 2 =
        (1 - ζ) * α 1 * g 0 * g 2 := by ring
    have hmul := mul_lt_mul_of_pos_right (by linarith : (g 0 - g 2) / ρt <
      (1 - ζ) * α 0 * g 0 * g 2) (hg.pos 1)
    have hr : (1 - ζ) * α 0 * g 0 * g 2 * g 1 = (1 - ζ) * α 0 * g 0 * g 1 * g 2 := by ring
    have hl : (g 0 - g 2) / ρt * g 1 = (g 0 - g 2) * g 1 / ρt := by ring
    linarith
  have hmulρ : (g 0 - g 2) * g 1 < (g 1 - g 2) * g 0 := by
    have h := mul_lt_mul_of_pos_right (lt_trans hbound2' hbound1') hρ
    rwa [div_mul_cancel₀ _ (ne_of_gt hρ), div_mul_cancel₀ _ (ne_of_gt hρ)] at h
  have hg02_lt : g 0 * g 2 < g 1 * g 2 := by
    have hid : g 1 * g 2 - g 0 * g 2 = (g 1 - g 2) * g 0 - (g 0 - g 2) * g 1 := by ring
    linarith
  exact lt_asymm hg02_lt (mul_lt_mul_of_pos_right (hg.lt_of_lt (by decide)) (hg.pos 2))

/-- Exact 0-based `Fin 216` enumeration indices of the $14$ 3-user system decoding orders that
admit positive secrecy rates for all three users simultaneously. -/
@[expose] def allUserSecrecyOrderIndices : Finset (Fin 216) :=
  {9, 11, 27, 29, 33, 63, 65, 81, 83, 99, 101, 105, 119, 137}

theorem allUserSecrecyOrderIndices_def :
    allUserSecrecyOrderIndices =
      {9, 11, 27, 29, 33, 63, 65, 81, 83, 99, 101, 105, 119, 137} :=
  rfl

/-- Exact 14-element finset of 3-user system decoding orders capable of simultaneously achieving
strictly positive secrecy rates for all three users. -/
@[expose] def allUserSecrecyOrders : Finset (SystemDecodingOrder 3) :=
  allUserSecrecyOrderIndices.map algo1Equiv.toEmbedding

theorem allUserSecrecyOrders_def :
    allUserSecrecyOrders = allUserSecrecyOrderIndices.map algo1Equiv.toEmbedding :=
  rfl

@[simp, grind =]
theorem mem_allUserSecrecyOrders (D : SystemDecodingOrder 3) :
    D ∈ allUserSecrecyOrders ↔ algo1Index D ∈ allUserSecrecyOrderIndices := by
  rw [allUserSecrecyOrders_def, Finset.mem_map_equiv]
  rfl

/-- There are exactly $14$ decoding orders in `allUserSecrecyOrders`. -/
theorem card_allUserSecrecyOrders :
    allUserSecrecyOrders.card = 14 := by
  rw [allUserSecrecyOrders_def, Finset.card_map]
  decide

/-- Every order in `allUserSecrecyOrders` belongs to `subsetFreeSecureOrders`. -/
theorem allUserSecrecyOrders_subset_subsetFreeSecureOrders :
    allUserSecrecyOrders ⊆ subsetFreeSecureOrders := by
  intro D hD
  rw [mem_subsetFreeSecureOrders]
  rw [mem_allUserSecrecyOrders] at hD
  have hD' : algo1SystemDecodingOrder (algo1Index D) = D := algo1Equiv.right_inv D
  rw [← hD']
  simp only [allUserSecrecyOrderIndices, Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h]; decide)

/-- Standalone non-vacuity lemma inhabiting the exact intended-domain hypotheses on channel
gains $g = (3, 2, 1)$, imperfect SIC factor $\zeta = 1/10$, transmit SNR $\rho_t = 10$, and the
three witness power allocations. -/
theorem nonvacuity_allUserSecrecyWitnessParams :
    IsSortedChannelGains (![3, 2, 1] : Fin 3 → ℝ) ∧
      (0 : ℝ) ≤ 1 / 10 ∧ (1 / 10 : ℝ) ≤ 1 ∧ (0 : ℝ) < 10 ∧
      IsValidPowerAlloc (![1 / 10, 1 / 10, 4 / 5] : Fin 3 → ℝ) ∧
      IsValidPowerAlloc (![1 / 5, 1 / 10, 7 / 10] : Fin 3 → ℝ) ∧
      IsValidPowerAlloc (![1 / 10, 1 / 5, 7 / 10] : Fin 3 → ℝ) := by
  refine ⟨(isSortedChannelGains_fin3_iff _).mpr ⟨by norm_num, by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
  · rw [isValidPowerAlloc_fin3_iff]
    refine ⟨fun n ↦ ?_, by norm_num⟩
    fin_cases n <;> norm_num

private def witnessGainN : Fin 3 → ℕ :=
  ![3, 2, 1]

private def witnessDen100 (D : SystemDecodingOrder 3) (α10 gN : Fin 3 → ℕ)
    (n m : Fin 3) : ℕ :=
  ((∑ i ∈ decodedBefore D m n, α10 i) + 10 * ∑ j ∈ decodedAfter D m n, α10 j) * gN m + 10

private theorem nomaSINR_witness_eq (D : SystemDecodingOrder 3) (α10 gN : Fin 3 → ℕ)
    (n m : Fin 3) :
    nomaSINR D (fun i ↦ (α10 i : ℝ) / 10) (fun i ↦ (gN i : ℝ)) (1 / 10) 10 n m =
      (10 * (α10 n : ℝ) * (gN m : ℝ)) / (witnessDen100 D α10 gN n m : ℝ) := by
  rw [nomaSINR_def, sicInterferenceFactor_def, witnessDen100]
  push_cast
  rw [← Finset.sum_div, ← Finset.sum_div]
  field_simp

private theorem canAllUsersAchievePositiveSecrecy_of_nat (D : SystemDecodingOrder 3)
    (α10 : Fin 3 → ℕ) (hα : IsValidPowerAlloc (fun i ↦ (α10 i : ℝ) / 10))
    (hα_pos : ∀ n, 0 < α10 n)
    (hnat : ∀ n m : Fin 3, m ≠ n →
      witnessGainN m * witnessDen100 D α10 witnessGainN n n <
        witnessGainN n * witnessDen100 D α10 witnessGainN n m) :
    CanAllUsersAchievePositiveSecrecy D := by
  have hnv := nonvacuity_allUserSecrecyWitnessParams
  have hgain : (fun i ↦ (witnessGainN i : ℝ)) = (![3, 2, 1] : Fin 3 → ℝ) := by
    funext i; fin_cases i <;> norm_num [witnessGainN]
  rw [canAllUsersAchievePositiveSecrecy_iff]
  refine ⟨fun i ↦ (α10 i : ℝ) / 10, ![3, 2, 1], 1 / 10, 10,
    hα, hnv.1, hnv.2.1, hnv.2.2.1, hnv.2.2.2.1, ?_⟩
  intro n
  rw [nomaSecrecyRate_pos_iff_sinr D hα hnv.1 hnv.2.1 hnv.2.2.2.1 n]
  intro m hmn
  rw [← hgain, nomaSINR_witness_eq, nomaSINR_witness_eq]
  have hd_pos : ∀ k : Fin 3, 0 < (witnessDen100 D α10 witnessGainN n k : ℝ) :=
    fun k ↦ by exact_mod_cast Nat.add_pos_right _ (by decide : 0 < 10)
  rw [div_lt_div_iff₀ (hd_pos m) (hd_pos n)]
  have hα_pos' : (0 : ℝ) < (α10 n : ℝ) := by exact_mod_cast hα_pos n
  have hnat' :
      ((witnessGainN m : ℝ) * (witnessDen100 D α10 witnessGainN n n : ℝ)) <
        ((witnessGainN n : ℝ) * (witnessDen100 D α10 witnessGainN n m : ℝ)) := by
    exact_mod_cast hnat n m hmn
  have hmul := mul_lt_mul_of_pos_left hnat' (mul_pos (by norm_num : (0 : ℝ) < 10) hα_pos')
  linarith

/-- Every decoding order $D \in \mathrm{allUserSecrecyOrders}$ achieves strictly positive secrecy
rates for all three users simultaneously at $g = (3, 2, 1)$, $\zeta = 1/10$, $\rho_t = 10$ (with
$\alpha = (1/5, 1/10, 7/10)$ for $o = 63$, $(1/10, 1/5, 7/10)$ for $o = 119$, and
$(1/10, 1/10, 4/5)$ for the other $12$ indices). -/
theorem canAllUsersAchievePositiveSecrecy_of_mem_allUserSecrecyOrders
    {D : SystemDecodingOrder 3} (hD : D ∈ allUserSecrecyOrders) :
    CanAllUsersAchievePositiveSecrecy D := by
  rw [mem_allUserSecrecyOrders] at hD
  have hDo : algo1SystemDecodingOrder (algo1Index D) = D := algo1Equiv.right_inv D
  have hnv := nonvacuity_allUserSecrecyWitnessParams
  have hαA : IsValidPowerAlloc (fun i ↦ ((![1, 1, 8] i : ℕ) : ℝ) / 10) := by
    have heq : (fun i ↦ ((![1, 1, 8] i : ℕ) : ℝ) / 10) = ![1 / 10, 1 / 10, 4 / 5] := by
      funext i; fin_cases i <;> norm_num
    rw [heq]; exact hnv.2.2.2.2.1
  have hαB : IsValidPowerAlloc (fun i ↦ ((![2, 1, 7] i : ℕ) : ℝ) / 10) := by
    have heq : (fun i ↦ ((![2, 1, 7] i : ℕ) : ℝ) / 10) = ![1 / 5, 1 / 10, 7 / 10] := by
      funext i; fin_cases i <;> norm_num
    rw [heq]; exact hnv.2.2.2.2.2.1
  have hαC : IsValidPowerAlloc (fun i ↦ ((![1, 2, 7] i : ℕ) : ℝ) / 10) := by
    have heq : (fun i ↦ ((![1, 2, 7] i : ℕ) : ℝ) / 10) = ![1 / 10, 1 / 5, 7 / 10] := by
      funext i; fin_cases i <;> norm_num
    rw [heq]; exact hnv.2.2.2.2.2.2
  rw [← hDo]
  simp only [allUserSecrecyOrderIndices, Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (rw [h]; first
      | exact canAllUsersAchievePositiveSecrecy_of_nat _ ![1, 1, 8] hαA (by decide) (by decide)
      | exact canAllUsersAchievePositiveSecrecy_of_nat _ ![2, 1, 7] hαB (by decide) (by decide)
      | exact canAllUsersAchievePositiveSecrecy_of_nat _ ![1, 2, 7] hαC (by decide) (by decide))

private theorem subsetFreeSecureOrders_eq_insert_69 :
    subsetFreeSecureOrders =
      insert (algo1SystemDecodingOrder ⟨69, by decide⟩) allUserSecrecyOrders := by
  symm
  have hnot : algo1SystemDecodingOrder ⟨69, by decide⟩ ∉ allUserSecrecyOrders := by
    rw [mem_allUserSecrecyOrders, ← algo1Equiv_apply, ← algo1Equiv_symm_apply,
      Equiv.symm_apply_apply]
    decide
  refine Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨algo1SystemDecodingOrder_69_mem_subsetFreeSecureOrders,
      allUserSecrecyOrders_subset_subsetFreeSecureOrders⟩) ?_
  rw [Finset.card_insert_of_notMem hnot, card_allUserSecrecyOrders, card_subsetFreeSecureOrders]

/-- Sharp characterization of all 3-user system decoding orders that admit strictly positive
secrecy rates for all three users simultaneously: `CanAllUsersAchievePositiveSecrecy D` holds
if and only if $D \in \mathrm{allUserSecrecyOrders}$ ($14$ orders out of $216$). -/
theorem canAllUsersAchievePositiveSecrecy_iff_mem_allUserSecrecyOrders
    (D : SystemDecodingOrder 3) :
    CanAllUsersAchievePositiveSecrecy D ↔ D ∈ allUserSecrecyOrders := by
  constructor
  · intro hcan
    have hfree : D ∈ subsetFreeSecureOrders := by
      rw [mem_subsetFreeSecureOrders]
      rcases (canAllUsersAchievePositiveSecrecy_iff D).mp hcan with
        ⟨α, g, ζ, ρt, hα, hg, hζ₀, hζ₁, hρ, hRs⟩
      exact isSubsetFreeSecureOrder_of_forall_nomaSecrecyRate_pos hα hg hζ₀ hζ₁ hρ hRs
    rw [subsetFreeSecureOrders_eq_insert_69, Finset.mem_insert] at hfree
    rcases hfree with rfl | hmem
    · exact False.elim (not_canAllUsersAchievePositiveSecrecy_algo1SystemDecodingOrder_69 hcan)
    · exact hmem
  · exact canAllUsersAchievePositiveSecrecy_of_mem_allUserSecrecyOrders

end Papers.arxiv_2103_16503

end
