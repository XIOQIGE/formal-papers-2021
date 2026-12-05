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

public import PaperLib.InformationTheory.ChannelCapacity.NomaChannel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2103_16503.SystemModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SIC Interference Sets, SINR, Achievable Rates, and Secrecy Rates

This module formalizes Section II-C (Equations 3–5) and the secure-decoding-order sets from
Section III-B of `arXiv:2103.16503v1`, including before/after SIC decoding sets, imperfect-SIC
interference factors, signal-to-interference-plus-noise ratios (SINR), achievable information rates
(bridged to `InformationTheory.NomaChannel.nomaInterfRate`), achievable secrecy rates, and both
the Lemma 2 candidate set `secureDecodingOrders` ($\mathbb{S}$) and its subset-free refinement
`subsetFreeSecureOrders`.

## Main declarations

- `Papers.arxiv_2103_16503.decodedBefore` and `Papers.arxiv_2103_16503.decodedAfter`:
  Before-sets $\mathbb{S}_{om}^{bn}$ and after-sets $\mathbb{S}_{om}^{an}$ in the SIC process at
  receiver $U_m$ relative to user $U_n$.
- `Papers.arxiv_2103_16503.sicInterferenceFactor` and
  `Papers.arxiv_2103_16503.sicInterferenceFactor_le_of_decodedBefore_subset`: Combined residual
  and undecoded interference fraction
  $\zeta \sum_{i \in \mathbb{S}_{om}^{bn}} \alpha_i + \sum_{j \in \mathbb{S}_{om}^{an}} \alpha_j$,
  with subset antitonicity in $\mathbb{S}_{om}^{bn}$ for $0 \le \zeta \le 1$.
- `Papers.arxiv_2103_16503.nomaSINR` and
  `Papers.arxiv_2103_16503.nomaSINR_lt_of_sicInterferenceFactor_le`: Signal-to-interference-plus-
  noise ratio $\gamma^o_{nm}$ (Eq. 3) and strict dominance under smaller channel gain and no
  smaller interference.
- `Papers.arxiv_2103_16503.nomaDataRate` and
  `Papers.arxiv_2103_16503.nomaDataRate_eq_nomaInterfRate`: Achievable information rate
  $R^o_{nm} = \log_2(1 + \gamma^o_{nm})$ (Eq. 4) and its exact identity with
  `InformationTheory.NomaChannel.nomaInterfRate`.
- `Papers.arxiv_2103_16503.eavesdropperSet`,
  `Papers.arxiv_2103_16503.maxEavesdropperRate`, and
  `Papers.arxiv_2103_16503.nomaSecrecyRate`: Eavesdropper index set $\mathcal{N} \setminus \{n\}$,
  worst-case internal eavesdropper rate $\max_{m \in \mathcal{N} \setminus \{n\}} R^o_{nm}$, and
  achievable user secrecy rate $R^o_{sn} = \{R^o_{nn} - \max_{m \neq n} R^o_{nm}\}^+$ (Eq. 5).
- `Papers.arxiv_2103_16503.IsSecureDecodingOrder`,
  `Papers.arxiv_2103_16503.secureDecodingOrders`,
  `Papers.arxiv_2103_16503.IsSubsetFreeSecureOrder`, and
  `Papers.arxiv_2103_16503.subsetFreeSecureOrders`: The Lemma 2 necessary-condition set
  $\mathbb{S}$ and its subset-free refinement excluding $\mathbb{S}_{on}^{bn} \subseteq
  \mathbb{S}_{om}^{bn}$ ($m < n$).

## Source correspondence

- Section II-C, Equation (3) (``), Equation (4) (``), and
  Equation (5) (``): `decodedBefore`, `decodedAfter`,
  `sicInterferenceFactor`, `nomaSINR`, `nomaSINR_eq_physicalPowerRatio`, `nomaDataRate`,
  `nomaDataRate_eq_nomaInterfRate`, `eavesdropperSet`, `maxEavesdropperRate`, `nomaSecrecyRate`,
  `nomaSecrecyRate_pos_iff_rate`, and `nomaSecrecyRate_pos_iff_sinr`.
- Section III-B, Lemma 2 (``), and repaired sufficiency predicate:
  `sicInterferenceFactor_le_of_decodedBefore_subset`,
  `nomaSINR_lt_of_sicInterferenceFactor_le`, `IsSecureDecodingOrder`, `secureDecodingOrders`,
  `IsSubsetFreeSecureOrder`, and `subsetFreeSecureOrders`.

## Formalization Notes

See `Papers/arxiv_2103_16503/DecodingOrderStrategy.lean` and `README.md#formalization-notes`
for the Case-1 disproof showing `secureDecodingOrders` ($\mathbb{S}$) is strictly larger than the
set of orders guaranteeing positive all-user secrecy, via `IsSubsetFreeSecureOrder` and the
exact 14-order characterization.
-/

public section

namespace Papers.arxiv_2103_16503

open PaperLib
open scoped BigOperators

/-! ### Section II-C: Before/After SIC Sets and Interference Factors -/

/-- The set $\mathbb{S}_{om}^{bn}$ of users $i \in \mathcal{N}$ whose signals are decoded before
user $U_n$ by receiver $U_m$ under system decoding order $D$. -/
@[expose] def decodedBefore {N : ℕ} (D : SystemDecodingOrder N) (m n : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun i ↦ (D m).symm i < (D m).symm n)

theorem decodedBefore_def {N : ℕ} (D : SystemDecodingOrder N) (m n : Fin N) :
    decodedBefore D m n = Finset.univ.filter (fun i ↦ (D m).symm i < (D m).symm n) :=
  rfl

/-- The set $\mathbb{S}_{om}^{an}$ of users $j \in \mathcal{N}$ whose signals are decoded after
user $U_n$ by receiver $U_m$ under system decoding order $D$. -/
@[expose] def decodedAfter {N : ℕ} (D : SystemDecodingOrder N) (m n : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j ↦ (D m).symm n < (D m).symm j)

theorem decodedAfter_def {N : ℕ} (D : SystemDecodingOrder N) (m n : Fin N) :
    decodedAfter D m n = Finset.univ.filter (fun j ↦ (D m).symm n < (D m).symm j) :=
  rfl

@[simp, grind =]
theorem mem_decodedBefore {N : ℕ} (D : SystemDecodingOrder N) (m n i : Fin N) :
    i ∈ decodedBefore D m n ↔ (D m).symm i < (D m).symm n := by
  simp [decodedBefore]

@[simp, grind =]
theorem mem_decodedAfter {N : ℕ} (D : SystemDecodingOrder N) (m n j : Fin N) :
    j ∈ decodedAfter D m n ↔ (D m).symm n < (D m).symm j := by
  simp [decodedAfter]

/-- A user $U_n$ is never decoded strictly before itself. -/
theorem notMem_decodedBefore_self {N : ℕ} (D : SystemDecodingOrder N) (m n : Fin N) :
    n ∉ decodedBefore D m n := by
  simp

/-- A user $U_n$ is never decoded strictly after itself. -/
theorem notMem_decodedAfter_self {N : ℕ} (D : SystemDecodingOrder N) (m n : Fin N) :
    n ∉ decodedAfter D m n := by
  simp

/-- Every user decoded before $U_n$ belongs to $\mathcal{N} \setminus \{n\}$. -/
theorem decodedBefore_subset_erase {N : ℕ} (D : SystemDecodingOrder N) (m n : Fin N) :
    decodedBefore D m n ⊆ Finset.univ.erase n := by
  intro i hi
  rw [Finset.mem_erase]
  refine ⟨?_, Finset.mem_univ i⟩
  rintro rfl
  exact notMem_decodedBefore_self D m i hi

/-- Every user decoded after $U_n$ belongs to $\mathcal{N} \setminus \{n\}$. -/
theorem decodedAfter_subset_erase {N : ℕ} (D : SystemDecodingOrder N) (m n : Fin N) :
    decodedAfter D m n ⊆ Finset.univ.erase n := by
  intro j hj
  rw [Finset.mem_erase]
  refine ⟨?_, Finset.mem_univ j⟩
  rintro rfl
  exact notMem_decodedAfter_self D m j hj

/-- The sets of users decoded before and after $U_n$ by receiver $U_m$ are disjoint. -/
theorem disjoint_decodedBefore_decodedAfter {N : ℕ} (D : SystemDecodingOrder N) (m n : Fin N) :
    Disjoint (decodedBefore D m n) (decodedAfter D m n) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_decodedBefore] at hi₁
  rw [mem_decodedAfter] at hi₂
  exact lt_asymm hi₁ hi₂

/-- The before-set $\mathbb{S}_{om}^{bn}$ and after-set $\mathbb{S}_{om}^{an}$ partition
$\mathcal{N} \setminus \{n\}$. -/
theorem decodedBefore_union_decodedAfter {N : ℕ} (D : SystemDecodingOrder N) (m n : Fin N) :
    decodedBefore D m n ∪ decodedAfter D m n = Finset.univ.erase n := by
  ext i
  simp only [Finset.mem_union, mem_decodedBefore, mem_decodedAfter, Finset.mem_erase,
    Finset.mem_univ, and_true]
  rw [← ne_iff_lt_or_gt]
  exact (D m).symm.injective.ne_iff

/-- The after-set $\mathbb{S}_{om}^{an}$ is the complement of the before-set
$\mathbb{S}_{om}^{bn}$ inside $\mathcal{N} \setminus \{n\}$. -/
theorem decodedAfter_eq_sdiff {N : ℕ} (D : SystemDecodingOrder N) (m n : Fin N) :
    decodedAfter D m n = (Finset.univ.erase n) \ decodedBefore D m n := by
  rw [← decodedBefore_union_decodedAfter D m n,
    Finset.union_sdiff_cancel_left (disjoint_decodedBefore_decodedAfter D m n)]

/-- The before-set $\mathbb{S}_{om}^{bn}$ is the complement of the after-set
$\mathbb{S}_{om}^{an}$ inside $\mathcal{N} \setminus \{n\}$. -/
theorem decodedBefore_eq_sdiff {N : ℕ} (D : SystemDecodingOrder N) (m n : Fin N) :
    decodedBefore D m n = (Finset.univ.erase n) \ decodedAfter D m n := by
  rw [← decodedBefore_union_decodedAfter D m n,
    Finset.union_sdiff_cancel_right (disjoint_decodedBefore_decodedAfter D m n)]

/-- Two receivers $U_{m_1}$ and $U_{m_2}$ decode the same set of users before $U_n$ if and only if
they decode the same set of users after $U_n$. -/
theorem decodedBefore_eq_iff_decodedAfter_eq {N : ℕ} (D : SystemDecodingOrder N)
    (m₁ m₂ n : Fin N) :
    decodedBefore D m₁ n = decodedBefore D m₂ n ↔
      decodedAfter D m₁ n = decodedAfter D m₂ n := by
  constructor <;> intro h
  · rw [decodedAfter_eq_sdiff D m₁ n, decodedAfter_eq_sdiff D m₂ n, h]
  · rw [decodedBefore_eq_sdiff D m₁ n, decodedBefore_eq_sdiff D m₂ n, h]

/-- Inclusion of before-sets reverses to inclusion of after-sets: if
$\mathbb{S}_{om_1}^{bn} \subseteq \mathbb{S}_{om_2}^{bn}$, then
$\mathbb{S}_{om_2}^{an} \subseteq \mathbb{S}_{om_1}^{an}$. -/
theorem decodedAfter_subset_of_decodedBefore_subset {N : ℕ} (D : SystemDecodingOrder N)
    {m₁ m₂ n : Fin N} (hsub : decodedBefore D m₁ n ⊆ decodedBefore D m₂ n) :
    decodedAfter D m₂ n ⊆ decodedAfter D m₁ n := by
  rw [decodedAfter_eq_sdiff D m₂ n, decodedAfter_eq_sdiff D m₁ n]
  exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub

/-- In a 3-user NOMA system, the set of users decoded before $U_n$ by $U_m$ is never equal to the
set of users decoded after $U_n$ by $U_m$ ($\mathbb{S}_{om}^{bn} \neq \mathbb{S}_{om}^{an}$). -/
theorem decodedBefore_ne_decodedAfter (D : SystemDecodingOrder 3) (m n : Fin 3) :
    decodedBefore D m n ≠ decodedAfter D m n := by
  intro h
  have hdisj := disjoint_decodedBefore_decodedAfter D m n
  rw [← h, Finset.disjoint_self_iff_empty] at hdisj
  have hunion := decodedBefore_union_decodedAfter D m n
  rw [← h, hdisj, Finset.empty_union] at hunion
  have hcard := congrArg Finset.card hunion
  have herase : (Finset.univ.erase n).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_fin]
  rw [Finset.card_empty, herase] at hcard
  exact absurd hcard (by decide)

/-- Partition identity for the interference sum: for any system decoding order $D$ and any pair
$(n, m)$, the sum of power allocations over $\mathcal{N} \setminus \{n\}$ splits into the sum over
$\mathbb{S}_{om}^{bn}$ plus the sum over $\mathbb{S}_{om}^{an}$. -/
theorem sum_decodedBefore_add_sum_decodedAfter {N : ℕ} (D : SystemDecodingOrder N)
    (α : Fin N → ℝ) (n m : Fin N) :
    (∑ i ∈ decodedBefore D m n, α i) + (∑ j ∈ decodedAfter D m n, α j) =
      ∑ i ∈ Finset.univ.erase n, α i := by
  rw [← Finset.sum_union (disjoint_decodedBefore_decodedAfter D m n),
    decodedBefore_union_decodedAfter]

/-- Combined residual and undecoded SIC interference power fraction
$\zeta \sum_{i \in \mathbb{S}_{om}^{bn}} \alpha_i + \sum_{j \in \mathbb{S}_{om}^{an}} \alpha_j$
experienced when receiver $U_m$ decodes user $U_n$'s signal under imperfect SIC factor $\zeta$. -/
def sicInterferenceFactor {N : ℕ} (D : SystemDecodingOrder N) (α : Fin N → ℝ) (ζ : ℝ)
    (n m : Fin N) : ℝ :=
  ζ * (∑ i ∈ decodedBefore D m n, α i) + ∑ j ∈ decodedAfter D m n, α j

theorem sicInterferenceFactor_def {N : ℕ} (D : SystemDecodingOrder N) (α : Fin N → ℝ) (ζ : ℝ)
    (n m : Fin N) :
    sicInterferenceFactor D α ζ n m =
      ζ * (∑ i ∈ decodedBefore D m n, α i) + ∑ j ∈ decodedAfter D m n, α j := by
  unfold sicInterferenceFactor; rfl

/-- Expression for `sicInterferenceFactor` showing explicitly how cancellation of decoded-before
users reduces interference by $(1 - \zeta) \sum_{i \in \mathbb{S}_{om}^{bn}} \alpha_i$. -/
theorem sicInterferenceFactor_eq_sum_erase_sub {N : ℕ} (D : SystemDecodingOrder N)
    (α : Fin N → ℝ) (ζ : ℝ) (n m : Fin N) :
    sicInterferenceFactor D α ζ n m =
      (∑ i ∈ Finset.univ.erase n, α i) - (1 - ζ) * (∑ i ∈ decodedBefore D m n, α i) := by
  rw [sicInterferenceFactor_def, ← sum_decodedBefore_add_sum_decodedAfter D α n m]
  ring

/-- The SIC interference factor is nonnegative whenever power allocations $\alpha_i \ge 0$ and the
residual interference factor $\zeta \ge 0$. -/
theorem sicInterferenceFactor_nonneg {N : ℕ} (D : SystemDecodingOrder N) {α : Fin N → ℝ} {ζ : ℝ}
    (hα : ∀ i, 0 ≤ α i) (hζ : 0 ≤ ζ) (n m : Fin N) :
    0 ≤ sicInterferenceFactor D α ζ n m := by
  rw [sicInterferenceFactor_def]
  exact add_nonneg
    (mul_nonneg hζ (Finset.sum_nonneg fun i _ ↦ hα i))
    (Finset.sum_nonneg fun j _ ↦ hα j)

/-- If two receivers $U_{m_1}$ and $U_{m_2}$ decode the same set of users before $U_n$, they
experience identical SIC interference fractions while decoding $U_n$. -/
theorem sicInterferenceFactor_eq_of_decodedBefore_eq {N : ℕ} {D : SystemDecodingOrder N}
    {α : Fin N → ℝ} {ζ : ℝ} {n m₁ m₂ : Fin N}
    (h : decodedBefore D m₁ n = decodedBefore D m₂ n) :
    sicInterferenceFactor D α ζ n m₁ = sicInterferenceFactor D α ζ n m₂ := by
  have ha : decodedAfter D m₁ n = decodedAfter D m₂ n :=
    (decodedBefore_eq_iff_decodedAfter_eq D m₁ m₂ n).mp h
  rw [sicInterferenceFactor_def, sicInterferenceFactor_def, h, ha]

/-- Subset antitonicity of SIC interference: if receiver $U_{m_2}$ decodes a subset of the users
decoded before $U_n$ by $U_{m_1}$ ($\mathbb{S}_{om_2}^{bn} \subseteq \mathbb{S}_{om_1}^{bn}$),
and $\alpha_i \ge 0$, $\zeta \le 1$, then $U_{m_1}$ experiences no more interference than
$U_{m_2}$. -/
theorem sicInterferenceFactor_le_of_decodedBefore_subset {N : ℕ} {D : SystemDecodingOrder N}
    {α : Fin N → ℝ} {ζ : ℝ} (hα : ∀ i, 0 ≤ α i) (hζ : ζ ≤ 1) {n m₁ m₂ : Fin N}
    (hsub : decodedBefore D m₂ n ⊆ decodedBefore D m₁ n) :
    sicInterferenceFactor D α ζ n m₁ ≤ sicInterferenceFactor D α ζ n m₂ := by
  rw [sicInterferenceFactor_eq_sum_erase_sub, sicInterferenceFactor_eq_sum_erase_sub]
  have hsum : ∑ i ∈ decodedBefore D m₂ n, α i ≤ ∑ i ∈ decodedBefore D m₁ n, α i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hα i
  have hmul : (1 - ζ) * ∑ i ∈ decodedBefore D m₂ n, α i ≤
      (1 - ζ) * ∑ i ∈ decodedBefore D m₁ n, α i :=
    mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hζ)
  linarith

/-! ### Section II-C: SINR, Achievable Information Rates, and Secrecy Rates -/

/-- Signal-to-interference-plus-noise ratio
$$\gamma^o_{nm} = \frac{\alpha_n |h_m|^2}{\left(\zeta \sum_{i \in \mathbb{S}_{om}^{bn}} \alpha_i +
\sum_{j \in \mathbb{S}_{om}^{an}} \alpha_j\right) |h_m|^2 + \frac{1}{\rho_t}}$$
when user $U_n$'s signal is decoded by receiver $U_m$ (Eq. 3). -/
noncomputable def nomaSINR {N : ℕ} (D : SystemDecodingOrder N) (α g : Fin N → ℝ) (ζ ρt : ℝ)
    (n m : Fin N) : ℝ :=
  (α n * g m) / (sicInterferenceFactor D α ζ n m * g m + 1 / ρt)

theorem nomaSINR_def {N : ℕ} (D : SystemDecodingOrder N) (α g : Fin N → ℝ) (ζ ρt : ℝ)
    (n m : Fin N) :
    nomaSINR D α g ζ ρt n m =
      (α n * g m) / (sicInterferenceFactor D α ζ n m * g m + 1 / ρt) := by
  unfold nomaSINR; rfl

/-- The denominator of `nomaSINR` is strictly positive for nonnegative power allocations,
nonnegative channel gains, $\zeta \ge 0$, and positive transmit SNR $\rho_t > 0$. -/
theorem nomaSINR_denom_pos {N : ℕ} (D : SystemDecodingOrder N) {α g : Fin N → ℝ} {ζ ρt : ℝ}
    (hα : ∀ i, 0 ≤ α i) (hg : ∀ m, 0 ≤ g m) (hζ : 0 ≤ ζ) (hρ : 0 < ρt) (n m : Fin N) :
    0 < sicInterferenceFactor D α ζ n m * g m + 1 / ρt :=
  add_pos_of_nonneg_of_pos
    (mul_nonneg (sicInterferenceFactor_nonneg D hα hζ n m) (hg m))
    (one_div_pos.mpr hρ)

/-- The SINR $\gamma^o_{nm}$ is nonnegative when $\alpha_i \ge 0$, $g_m \ge 0$, $\zeta \ge 0$, and
$\rho_t > 0$. -/
theorem nomaSINR_nonneg {N : ℕ} (D : SystemDecodingOrder N) {α g : Fin N → ℝ} {ζ ρt : ℝ}
    (hα : ∀ i, 0 ≤ α i) (hg : ∀ m, 0 ≤ g m) (hζ : 0 ≤ ζ) (hρ : 0 < ρt) (n m : Fin N) :
    0 ≤ nomaSINR D α g ζ ρt n m := by
  rw [nomaSINR_def]
  exact div_nonneg (mul_nonneg (hα n) (hg m))
    (le_of_lt (nomaSINR_denom_pos D hα hg hζ hρ n m))

/-- The SINR $\gamma^o_{nm}$ is strictly positive under valid power allocation, positive channel
gains, $\zeta \ge 0$, and $\rho_t > 0$. -/
theorem nomaSINR_pos {N : ℕ} (D : SystemDecodingOrder N) {α g : Fin N → ℝ} {ζ ρt : ℝ}
    (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt)
    (n m : Fin N) :
    0 < nomaSINR D α g ζ ρt n m := by
  rw [nomaSINR_def]
  exact div_pos (mul_pos (hα.pos n) (hg.pos m))
    (nomaSINR_denom_pos D hα.nonneg hg.nonneg hζ hρ n m)

/-- Physical power-ratio equivalence for $\gamma^o_{nm}$: substituting
$\rho_t = P_t / \sigma^2$ yields
$\gamma^o_{nm} = \frac{\alpha_n P_t |h_m|^2}{I^o_{nm} P_t |h_m|^2 + \sigma^2}$. -/
theorem nomaSINR_eq_physicalPowerRatio {N : ℕ} (D : SystemDecodingOrder N) (α g : Fin N → ℝ)
    (ζ Pt σSq : ℝ) (hPt : 0 < Pt) (n m : Fin N) :
    nomaSINR D α g ζ (nomaTransmitSNR Pt σSq) n m =
      (α n * Pt * g m) / (sicInterferenceFactor D α ζ n m * Pt * g m + σSq) := by
  rw [nomaSINR_def, nomaTransmitSNR_def, one_div_div]
  have hPt_ne : Pt ≠ 0 := ne_of_gt hPt
  have hnum : α n * Pt * g m = (α n * g m) * Pt := by ring
  have hden :
      sicInterferenceFactor D α ζ n m * Pt * g m + σSq =
        (sicInterferenceFactor D α ζ n m * g m + σSq / Pt) * Pt := by
    calc
      sicInterferenceFactor D α ζ n m * Pt * g m + σSq =
          sicInterferenceFactor D α ζ n m * g m * Pt + (σSq / Pt) * Pt := by
        rw [div_mul_cancel₀ σSq hPt_ne]
        ring
      _ = (sicInterferenceFactor D α ζ n m * g m + σSq / Pt) * Pt := by ring
  rw [hnum, hden, mul_div_mul_right _ _ hPt_ne]

/-- If receiver $U_m$ has strictly stronger channel gain than $U_n$ ($g(n) < g(m)$) and
experiences no larger SIC interference ($I^o_{nm} \le I^o_{nn}$), then $U_m$ achieves a strictly
higher SINR than $U_n$ when decoding $U_n$'s signal ($\gamma^o_{nn} < \gamma^o_{nm}$). -/
theorem nomaSINR_lt_of_sicInterferenceFactor_le {N : ℕ} (D : SystemDecodingOrder N)
    {α g : Fin N → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ : 0 ≤ ζ) (hρ : 0 < ρt) {n m : Fin N}
    (hI : sicInterferenceFactor D α ζ n m ≤ sicInterferenceFactor D α ζ n n)
    (hgnm : g n < g m) :
    nomaSINR D α g ζ ρt n n < nomaSINR D α g ζ ρt n m := by
  rw [nomaSINR_def, nomaSINR_def]
  have hdn : 0 < sicInterferenceFactor D α ζ n n * g n + 1 / ρt :=
    nomaSINR_denom_pos D hα.nonneg hg.nonneg hζ hρ n n
  have hdm : 0 < sicInterferenceFactor D α ζ n m * g m + 1 / ρt :=
    nomaSINR_denom_pos D hα.nonneg hg.nonneg hζ hρ n m
  rw [div_lt_div_iff₀ hdn hdm]
  have hmul_I :
      sicInterferenceFactor D α ζ n m * (g n * g m) ≤
        sicInterferenceFactor D α ζ n n * (g n * g m) :=
    mul_le_mul_of_nonneg_right hI (mul_nonneg (hg.nonneg n) (hg.nonneg m))
  have hterm : 0 < α n * (1 / ρt) * (g m - g n) :=
    mul_pos (mul_pos (hα.pos n) (one_div_pos.mpr hρ)) (sub_pos.mpr hgnm)
  have hnonneg :
      0 ≤ α n * (sicInterferenceFactor D α ζ n n - sicInterferenceFactor D α ζ n m) *
        (g n * g m) :=
    mul_nonneg (mul_nonneg (hα.nonneg n) (sub_nonneg.mpr hI))
      (mul_nonneg (hg.nonneg n) (hg.nonneg m))
  linarith

/-- Specialization of `nomaSINR_lt_of_sicInterferenceFactor_le` for equal SIC interference
factors ($I^o_{nn} = I^o_{nm}$). -/
theorem nomaSINR_lt_of_sicInterferenceFactor_eq {N : ℕ} (D : SystemDecodingOrder N)
    {α g : Fin N → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ : 0 ≤ ζ) (hρ : 0 < ρt) {n m : Fin N}
    (hI : sicInterferenceFactor D α ζ n n = sicInterferenceFactor D α ζ n m)
    (hgnm : g n < g m) :
    nomaSINR D α g ζ ρt n n < nomaSINR D α g ζ ρt n m :=
  nomaSINR_lt_of_sicInterferenceFactor_le D hα hg hζ hρ (le_of_eq hI.symm) hgnm

/-- Achievable information rate $R^o_{nm} = \log_2(1 + \gamma^o_{nm})$ when user $U_n$'s signal is
decoded by receiver $U_m$ (Eq. 4). -/
noncomputable def nomaDataRate {N : ℕ} (D : SystemDecodingOrder N) (α g : Fin N → ℝ) (ζ ρt : ℝ)
    (n m : Fin N) : ℝ :=
  Real.logb 2 (1 + nomaSINR D α g ζ ρt n m)

theorem nomaDataRate_def {N : ℕ} (D : SystemDecodingOrder N) (α g : Fin N → ℝ) (ζ ρt : ℝ)
    (n m : Fin N) :
    nomaDataRate D α g ζ ρt n m = Real.logb 2 (1 + nomaSINR D α g ζ ρt n m) := by
  unfold nomaDataRate; rfl

/-- Canonical `PaperLib` rate identity: for complex channel gains $h_k \in \mathbb{C}$, total
transmit power $P_t > 0$, noise variance $\sigma^2$, and $\rho_t = P_t / \sigma^2$, `nomaDataRate`
coincides with `InformationTheory.NomaChannel.nomaInterfRate` at signal fraction $\alpha_n$ and
interference fraction `sicInterferenceFactor D α ζ n m`. -/
theorem nomaDataRate_eq_nomaInterfRate {N : ℕ} (D : SystemDecodingOrder N) (α : Fin N → ℝ)
    (h : Fin N → ℂ) (ζ Pt σSq : ℝ) (hPt : 0 < Pt) (n m : Fin N) :
    nomaDataRate D α (fun k ↦ Complex.normSq (h k)) ζ (nomaTransmitSNR Pt σSq) n m =
      InformationTheory.NomaChannel.nomaInterfRate
        (α n) (sicInterferenceFactor D α ζ n m) Pt (h m) σSq := by
  rw [nomaDataRate_def, nomaSINR_eq_physicalPowerRatio D α (fun k ↦ Complex.normSq (h k))
    ζ Pt σSq hPt n m, InformationTheory.NomaChannel.nomaInterfRate_def]

/-- The achievable data rate $R^o_{nm}$ is nonnegative whenever $\alpha_i \ge 0$, $g_m \ge 0$,
$\zeta \ge 0$, and $\rho_t > 0$. -/
theorem nomaDataRate_nonneg {N : ℕ} (D : SystemDecodingOrder N) {α g : Fin N → ℝ} {ζ ρt : ℝ}
    (hα : ∀ i, 0 ≤ α i) (hg : ∀ m, 0 ≤ g m) (hζ : 0 ≤ ζ) (hρ : 0 < ρt) (n m : Fin N) :
    0 ≤ nomaDataRate D α g ζ ρt n m := by
  rw [nomaDataRate_def]
  exact Real.logb_nonneg one_lt_two (by linarith [nomaSINR_nonneg D hα hg hζ hρ n m])

/-- For nonnegative SINRs, strict inequality of data rates $R^o_{n_1 m_1} < R^o_{n_2 m_2}$ is
equivalent to strict inequality of the corresponding SINRs
$\gamma^o_{n_1 m_1} < \gamma^o_{n_2 m_2}$. -/
theorem nomaDataRate_lt_nomaDataRate_iff {N₁ N₂ : ℕ}
    {D₁ : SystemDecodingOrder N₁} {D₂ : SystemDecodingOrder N₂}
    {α₁ g₁ : Fin N₁ → ℝ} {α₂ g₂ : Fin N₂ → ℝ} {ζ₁ ρt₁ ζ₂ ρt₂ : ℝ}
    {n₁ m₁ : Fin N₁} {n₂ m₂ : Fin N₂}
    (h₁ : 0 ≤ nomaSINR D₁ α₁ g₁ ζ₁ ρt₁ n₁ m₁)
    (h₂ : 0 ≤ nomaSINR D₂ α₂ g₂ ζ₂ ρt₂ n₂ m₂) :
    nomaDataRate D₁ α₁ g₁ ζ₁ ρt₁ n₁ m₁ < nomaDataRate D₂ α₂ g₂ ζ₂ ρt₂ n₂ m₂ ↔
      nomaSINR D₁ α₁ g₁ ζ₁ ρt₁ n₁ m₁ < nomaSINR D₂ α₂ g₂ ζ₂ ρt₂ n₂ m₂ := by
  rw [nomaDataRate_def, nomaDataRate_def,
    Real.logb_lt_logb_iff one_lt_two (by linarith) (by linarith), add_lt_add_iff_left]

/-- For nonnegative SINRs, weak inequality of data rates $R^o_{n_1 m_1} \le R^o_{n_2 m_2}$ is
equivalent to weak inequality of the corresponding SINRs
$\gamma^o_{n_1 m_1} \le \gamma^o_{n_2 m_2}$. -/
theorem nomaDataRate_le_nomaDataRate_iff {N₁ N₂ : ℕ}
    {D₁ : SystemDecodingOrder N₁} {D₂ : SystemDecodingOrder N₂}
    {α₁ g₁ : Fin N₁ → ℝ} {α₂ g₂ : Fin N₂ → ℝ} {ζ₁ ρt₁ ζ₂ ρt₂ : ℝ}
    {n₁ m₁ : Fin N₁} {n₂ m₂ : Fin N₂}
    (h₁ : 0 ≤ nomaSINR D₁ α₁ g₁ ζ₁ ρt₁ n₁ m₁)
    (h₂ : 0 ≤ nomaSINR D₂ α₂ g₂ ζ₂ ρt₂ n₂ m₂) :
    nomaDataRate D₁ α₁ g₁ ζ₁ ρt₁ n₁ m₁ ≤ nomaDataRate D₂ α₂ g₂ ζ₂ ρt₂ n₂ m₂ ↔
      nomaSINR D₁ α₁ g₁ ζ₁ ρt₁ n₁ m₁ ≤ nomaSINR D₂ α₂ g₂ ζ₂ ρt₂ n₂ m₂ := by
  rw [← not_lt, nomaDataRate_lt_nomaDataRate_iff h₂ h₁, not_lt]

/-- The set $\mathcal{N} \setminus \{n\}$ of internal eavesdroppers against user $U_n$ in a 3-user
untrusted NOMA system. -/
@[expose] def eavesdropperSet (n : Fin 3) : Finset (Fin 3) :=
  Finset.univ.erase n

theorem eavesdropperSet_def (n : Fin 3) :
    eavesdropperSet n = Finset.univ.erase n :=
  rfl

@[simp, grind =]
theorem mem_eavesdropperSet (n m : Fin 3) :
    m ∈ eavesdropperSet n ↔ m ≠ n := by
  simp [eavesdropperSet]

/-- For every user $U_n$ in 3-user NOMA, the set of internal eavesdroppers
$\mathcal{N} \setminus \{n\}$ is nonempty. -/
theorem eavesdropperSet_nonempty (n : Fin 3) :
    (eavesdropperSet n).Nonempty := by
  fin_cases n
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

/-- The maximum achievable eavesdropper data rate
$\max_{m \in \mathcal{N} \setminus \{n\}} R^o_{nm}$ with which other users decode user $U_n$'s
message. -/
noncomputable def maxEavesdropperRate (D : SystemDecodingOrder 3) (α g : Fin 3 → ℝ) (ζ ρt : ℝ)
    (n : Fin 3) : ℝ :=
  (eavesdropperSet n).sup' (eavesdropperSet_nonempty n) (fun m ↦ nomaDataRate D α g ζ ρt n m)

theorem maxEavesdropperRate_def (D : SystemDecodingOrder 3) (α g : Fin 3 → ℝ) (ζ ρt : ℝ)
    (n : Fin 3) :
    maxEavesdropperRate D α g ζ ρt n =
      (eavesdropperSet n).sup' (eavesdropperSet_nonempty n)
        (fun m ↦ nomaDataRate D α g ζ ρt n m) := by
  unfold maxEavesdropperRate; rfl

/-- Every internal eavesdropper $m \neq n$ achieves rate at most `maxEavesdropperRate`. -/
theorem le_maxEavesdropperRate (D : SystemDecodingOrder 3) (α g : Fin 3 → ℝ) (ζ ρt : ℝ)
    {n m : Fin 3} (hmn : m ≠ n) :
    nomaDataRate D α g ζ ρt n m ≤ maxEavesdropperRate D α g ζ ρt n := by
  rw [maxEavesdropperRate_def]
  exact Finset.le_sup' (fun k ↦ nomaDataRate D α g ζ ρt n k)
    ((mem_eavesdropperSet n m).mpr hmn)

/-- The maximum eavesdropper rate for user $U_n$ is strictly less than $r$ if and only if every
eavesdropper $m \neq n$ achieves data rate $R^o_{nm} < r$. -/
theorem maxEavesdropperRate_lt_iff (D : SystemDecodingOrder 3) (α g : Fin 3 → ℝ) (ζ ρt : ℝ)
    (n : Fin 3) (r : ℝ) :
    maxEavesdropperRate D α g ζ ρt n < r ↔
      ∀ m : Fin 3, m ≠ n → nomaDataRate D α g ζ ρt n m < r := by
  rw [maxEavesdropperRate_def, Finset.sup'_lt_iff]
  simp only [mem_eavesdropperSet]

/-- The maximum eavesdropper rate for user $U_n$ is at most $r$ if and only if every
eavesdropper $m \neq n$ achieves data rate $R^o_{nm} \le r$. -/
theorem maxEavesdropperRate_le_iff (D : SystemDecodingOrder 3) (α g : Fin 3 → ℝ) (ζ ρt : ℝ)
    (n : Fin 3) (r : ℝ) :
    maxEavesdropperRate D α g ζ ρt n ≤ r ↔
      ∀ m : Fin 3, m ≠ n → nomaDataRate D α g ζ ρt n m ≤ r := by
  rw [maxEavesdropperRate_def, Finset.sup'_le_iff]
  simp only [mem_eavesdropperSet]

/-- Achievable secrecy rate
$$R^o_{sn} = \left\{R^o_{nn} - \max_{m \in \mathcal{N} \setminus \{n\}} R^o_{nm}\right\}^+$$
of user $U_n$ in a 3-user untrusted NOMA system (Eq. 5). -/
noncomputable def nomaSecrecyRate (D : SystemDecodingOrder 3) (α g : Fin 3 → ℝ) (ζ ρt : ℝ)
    (n : Fin 3) : ℝ :=
  max 0 (nomaDataRate D α g ζ ρt n n - maxEavesdropperRate D α g ζ ρt n)

theorem nomaSecrecyRate_def (D : SystemDecodingOrder 3) (α g : Fin 3 → ℝ) (ζ ρt : ℝ)
    (n : Fin 3) :
    nomaSecrecyRate D α g ζ ρt n =
      max 0 (nomaDataRate D α g ζ ρt n n - maxEavesdropperRate D α g ζ ρt n) := by
  unfold nomaSecrecyRate; rfl

/-- The achievable secrecy rate $R^o_{sn}$ is always nonnegative. -/
theorem nomaSecrecyRate_nonneg (D : SystemDecodingOrder 3) (α g : Fin 3 → ℝ) (ζ ρt : ℝ)
    (n : Fin 3) :
    0 ≤ nomaSecrecyRate D α g ζ ρt n := by
  rw [nomaSecrecyRate_def]
  exact le_max_left 0 _

/-- User $U_n$'s achievable secrecy rate is zero if and only if its direct decoding rate $R^o_{nn}$
does not exceed the maximum eavesdropper rate. -/
theorem nomaSecrecyRate_eq_zero_iff (D : SystemDecodingOrder 3) (α g : Fin 3 → ℝ) (ζ ρt : ℝ)
    (n : Fin 3) :
    nomaSecrecyRate D α g ζ ρt n = 0 ↔
      nomaDataRate D α g ζ ρt n n ≤ maxEavesdropperRate D α g ζ ρt n := by
  rw [nomaSecrecyRate_def, max_eq_left_iff, sub_nonpos]

/-- If any eavesdropper $U_m$ ($m \neq n$) achieves a data rate $R^o_{nm} \ge R^o_{nn}$ when
decoding $U_n$, then user $U_n$'s achievable secrecy rate is zero ($R^o_{sn} = 0$). -/
theorem nomaSecrecyRate_eq_zero_of_le (D : SystemDecodingOrder 3) (α g : Fin 3 → ℝ) (ζ ρt : ℝ)
    {n m : Fin 3} (hmn : m ≠ n)
    (hle : nomaDataRate D α g ζ ρt n n ≤ nomaDataRate D α g ζ ρt n m) :
    nomaSecrecyRate D α g ζ ρt n = 0 := by
  rw [nomaSecrecyRate_eq_zero_iff]
  exact le_trans hle (le_maxEavesdropperRate D α g ζ ρt hmn)

/-- User $U_n$ achieves a strictly positive secrecy rate $R^o_{sn} > 0$ if and only if its direct
decoding rate $R^o_{nn}$ is strictly higher than the decoding rate $R^o_{nm}$ at every other user
$m \neq n$. -/
theorem nomaSecrecyRate_pos_iff_rate (D : SystemDecodingOrder 3) (α g : Fin 3 → ℝ) (ζ ρt : ℝ)
    (n : Fin 3) :
    0 < nomaSecrecyRate D α g ζ ρt n ↔
      ∀ m : Fin 3, m ≠ n → nomaDataRate D α g ζ ρt n m < nomaDataRate D α g ζ ρt n n := by
  rw [nomaSecrecyRate_def, lt_max_iff, sub_pos, maxEavesdropperRate_lt_iff]
  simp only [lt_self_iff_false, false_or]

/-- Under valid power allocation, positive sorted channel gains, $\zeta \ge 0$, and $\rho_t > 0$,
user $U_n$ achieves a strictly positive secrecy rate $R^o_{sn} > 0$ if and only if its direct SINR
$\gamma^o_{nn}$ exceeds every eavesdropper's SINR $\gamma^o_{nm}$ ($m \neq n$). -/
theorem nomaSecrecyRate_pos_iff_sinr (D : SystemDecodingOrder 3) {α g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g) (hζ : 0 ≤ ζ) (hρ : 0 < ρt)
    (n : Fin 3) :
    0 < nomaSecrecyRate D α g ζ ρt n ↔
      ∀ m : Fin 3, m ≠ n → nomaSINR D α g ζ ρt n m < nomaSINR D α g ζ ρt n n := by
  rw [nomaSecrecyRate_pos_iff_rate]
  refine forall_congr' fun m ↦ imp_congr_right fun _ ↦ ?_
  exact nomaDataRate_lt_nomaDataRate_iff
    (nomaSINR_nonneg D hα.nonneg hg.nonneg hζ hρ n m)
    (nomaSINR_nonneg D hα.nonneg hg.nonneg hζ hρ n n)

/-! ### Lemma 2 Candidate Set and Subset-Free Refinement -/

/-- A 3-user system decoding order $D$ satisfies the Lemma 2 necessary condition if for every
weaker user $U_n$ and stronger user $U_m$ ($m < n$), the set of users decoded before $U_n$ by
$U_n$ differs from the set of users decoded before $U_n$ by $U_m$
($\mathbb{S}_{on}^{bn} \neq \mathbb{S}_{om}^{bn}$). -/
@[expose] def IsSecureDecodingOrder (D : SystemDecodingOrder 3) : Prop :=
  ∀ m n : Fin 3, m < n → decodedBefore D n n ≠ decodedBefore D m n

theorem isSecureDecodingOrder_def (D : SystemDecodingOrder 3) :
    IsSecureDecodingOrder D =
      (∀ m n : Fin 3, m < n → decodedBefore D n n ≠ decodedBefore D m n) :=
  rfl

@[simp, grind =]
theorem isSecureDecodingOrder_iff (D : SystemDecodingOrder 3) :
    IsSecureDecodingOrder D ↔
      ∀ m n : Fin 3, m < n → decodedBefore D n n ≠ decodedBefore D m n :=
  Iff.rfl

/-- Decidability of the Lemma 2 predicate `IsSecureDecodingOrder`. -/
instance instDecidablePredIsSecureDecodingOrder :
    DecidablePred IsSecureDecodingOrder :=
  fun D ↦ inferInstanceAs
    (Decidable (∀ m n : Fin 3, m < n → decodedBefore D n n ≠ decodedBefore D m n))

/-- The finite set $\mathbb{S}$ of all 3-user system decoding orders satisfying the Lemma 2
necessary condition `IsSecureDecodingOrder`. -/
@[expose] def secureDecodingOrders : Finset (SystemDecodingOrder 3) :=
  Finset.univ.filter IsSecureDecodingOrder

theorem secureDecodingOrders_def :
    secureDecodingOrders = Finset.univ.filter IsSecureDecodingOrder :=
  rfl

@[simp, grind =]
theorem mem_secureDecodingOrders (D : SystemDecodingOrder 3) :
    D ∈ secureDecodingOrders ↔ IsSecureDecodingOrder D := by
  simp [secureDecodingOrders]

/-- Strengthened necessary condition for positive secrecy at weaker users against stronger users:
for every $m < n$, $\mathbb{S}_{on}^{bn}$ is not even a subset of $\mathbb{S}_{om}^{bn}$ (since
$\mathbb{S}_{on}^{bn} \subseteq \mathbb{S}_{om}^{bn}$ forces $R^o_{sn} = 0$ identically when
$0 \le \zeta \le 1$). -/
@[expose] def IsSubsetFreeSecureOrder (D : SystemDecodingOrder 3) : Prop :=
  ∀ m n : Fin 3, m < n → ¬ decodedBefore D n n ⊆ decodedBefore D m n

theorem isSubsetFreeSecureOrder_def (D : SystemDecodingOrder 3) :
    IsSubsetFreeSecureOrder D =
      (∀ m n : Fin 3, m < n → ¬ decodedBefore D n n ⊆ decodedBefore D m n) :=
  rfl

@[simp, grind =]
theorem isSubsetFreeSecureOrder_iff (D : SystemDecodingOrder 3) :
    IsSubsetFreeSecureOrder D ↔
      ∀ m n : Fin 3, m < n → ¬ decodedBefore D n n ⊆ decodedBefore D m n :=
  Iff.rfl

/-- Decidability of the subset-free predicate `IsSubsetFreeSecureOrder`. -/
instance instDecidablePredIsSubsetFreeSecureOrder :
    DecidablePred IsSubsetFreeSecureOrder :=
  fun D ↦ inferInstanceAs
    (Decidable (∀ m n : Fin 3, m < n → ¬ decodedBefore D n n ⊆ decodedBefore D m n))

/-- Every subset-free decoding order satisfies `IsSecureDecodingOrder`. -/
theorem IsSubsetFreeSecureOrder.isSecureDecodingOrder {D : SystemDecodingOrder 3}
    (h : IsSubsetFreeSecureOrder D) :
    IsSecureDecodingOrder D := by
  intro m n hmn heq
  exact h m n hmn (heq ▸ Finset.Subset.rfl)

/-- The finite set of all 3-user system decoding orders satisfying `IsSubsetFreeSecureOrder`. -/
@[expose] def subsetFreeSecureOrders : Finset (SystemDecodingOrder 3) :=
  Finset.univ.filter IsSubsetFreeSecureOrder

theorem subsetFreeSecureOrders_def :
    subsetFreeSecureOrders = Finset.univ.filter IsSubsetFreeSecureOrder :=
  rfl

@[simp, grind =]
theorem mem_subsetFreeSecureOrders (D : SystemDecodingOrder 3) :
    D ∈ subsetFreeSecureOrders ↔ IsSubsetFreeSecureOrder D := by
  simp [subsetFreeSecureOrders]

/-- The subset-free secure decoding orders form a subset of $\mathbb{S}$ (`secureDecodingOrders`).
-/
theorem subsetFreeSecureOrders_subset_secureDecodingOrders :
    subsetFreeSecureOrders ⊆ secureDecodingOrders := by
  intro D hD
  rw [mem_secureDecodingOrders]
  exact ((mem_subsetFreeSecureOrders D).mp hD).isSecureDecodingOrder

end Papers.arxiv_2103_16503

end
