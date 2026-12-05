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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2103_16503.SecrecyRates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum Secrecy Rate, Sub-Optimal Decoding Order $\mathcal{D}_{10}$, and Non-Convexity

This module formalizes Section IV-A, Section IV-B, and the non-convexity observation of
Section IV-C (`WCNC_draft.tex:259`) of `arXiv:2103.16503v1`:

- **Section IV-A**: System sum secrecy rate $\mathcal{R}^o_s = \sum_{n \in \mathcal{N}} R^o_{sn}$
  (Eq. 10), two-parameter power allocation constraints $(C3)$–$(C5)$ (`IsValidPA2`, `paFromPair`),
  and exact equivalence of optimization problems $(P1)$ and $(P2)$.
- **Section IV-B**: Design insights (i)–(ii) for $\mathcal{D}_{10}$, unique characterization among
  all $216$ orders, direct-rate optimality $R^o_{nn} \le R^{10}_{nn}$, strongest-user secrecy
  optimality $R^o_{s1} \le R^{10}_{s1}$, and a simultaneous all-user positive-secrecy witness.
- **Section IV-C**: Non-convexity of every user's secrecy rate $R^{10}_{sn}$
  ($n \in \mathrm{Fin}\ 3$) and sum secrecy rate $\mathcal{R}^{10}_s$, and non-concavity of
  $R^{10}_{s3}$ and $\mathcal{R}^{10}_s$, over $\{(\alpha_1, \alpha_2) \mid
  \mathrm{IsValidPA2}\ \alpha_1\ \alpha_2\}$.

## Main declarations

- `Papers.arxiv_2103_16503.sumSecrecyRate`, `sumSecrecyRate_eq_add`, `sumSecrecyRate_nonneg`:
  System sum secrecy rate $\mathcal{R}^o_s$.
- `Papers.arxiv_2103_16503.IsValidPA2`, `paFromPair`, `isValidPowerAlloc_paFromPair_iff`,
  `achievableSumSecrecyRatesP1`, `achievableSumSecrecyRatesP2`,
  `achievableSumSecrecyRatesP1_eq_P2`, `sSup_achievableSumSecrecyRatesP1_eq_P2`: Reduced 2D power
  allocation simplex $(C3)$–$(C5)$ and $(P1) \leftrightarrow (P2)$ equivalence.
- `Papers.arxiv_2103_16503.DecodesSelfAtLastStage`, `DecodesSelfLast`,
  `DecodesOthersStrongToWeak`, `eq_suboptimalDecodingOrder_iff`: Insights (i)–(ii) and unique
  characterization of $\mathcal{D}_{10}$.
- `Papers.arxiv_2103_16503.sicInterferenceFactor_suboptimalDecodingOrder_self_le`,
  `nomaSINR_self_le_suboptimalDecodingOrder`, `nomaDataRate_self_le_suboptimalDecodingOrder`,
  `sicInterferenceFactor_le_suboptimalDecodingOrder_zero_of_ne`,
  `nomaSINR_suboptimalDecodingOrder_zero_le_of_ne`,
  `nomaDataRate_suboptimalDecodingOrder_zero_le_of_ne`,
  `nomaSecrecyRate_zero_le_suboptimalDecodingOrder`: Direct-rate and $U_1$-secrecy optimality.
- `Papers.arxiv_2103_16503.isValidPowerAlloc_equalThirds`, `isSortedChannelGains_three_two_one`,
  `sicInterferenceFactor_suboptimalDecodingOrder_equalThirds`,
  `nomaSecrecyRate_suboptimalDecodingOrder_pos_concrete`,
  `exists_all_users_pos_secrecyRate_suboptimalDecodingOrder`: Positive all-user secrecy witness.
- `Papers.arxiv_2103_16503.not_convexOn_sumSecrecyRate`, `not_concaveOn_sumSecrecyRate`,
  `not_convexOn_nomaSecrecyRate_user`, `not_concaveOn_nomaSecrecyRate_two`: Non-convexity and
  non-concavity over the feasible simplex.

## Source correspondence

- Section IV-A, Eq. (10) (``), $(P1)$–$(P2)$: `sumSecrecyRate`, `IsValidPA2`,
  `paFromPair`, `isValidPowerAlloc_paFromPair_iff`, `achievableSumSecrecyRatesP1`,
  `achievableSumSecrecyRatesP2`, `achievableSumSecrecyRatesP1_eq_P2`,
  `sSup_achievableSumSecrecyRatesP1_eq_P2`.
- Section IV-B, Insights (i)–(ii) for $\mathcal{D}_{10}$ (Fig. 2(b)): `DecodesSelfAtLastStage`,
  `DecodesSelfLast`, `DecodesOthersStrongToWeak`, `eq_suboptimalDecodingOrder_iff`,
  `nomaDataRate_self_le_suboptimalDecodingOrder`, `nomaSecrecyRate_zero_le_suboptimalDecodingOrder`,
  `exists_all_users_pos_secrecyRate_suboptimalDecodingOrder`.
- Section IV-C (``, `WCNC_draft.tex:259`): `not_convexOn_sumSecrecyRate`,
  `not_concaveOn_sumSecrecyRate`, `not_convexOn_nomaSecrecyRate_user`,
  `not_concaveOn_nomaSecrecyRate_two`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_16503

open scoped BigOperators

/-! ### Section IV-A: Sum Secrecy Rate and Equivalence of Problems $(P1)$ and $(P2)$ -/

/-- Sum secrecy rate $\mathcal{R}^o_s = \sum_{n \in \mathcal{N}} R^o_{sn}$ of a 3-user untrusted
NOMA system under system decoding order $D$. -/
noncomputable def sumSecrecyRate (D : SystemDecodingOrder 3) (α g : Fin 3 → ℝ) (ζ ρt : ℝ) : ℝ :=
  ∑ n : Fin 3, nomaSecrecyRate D α g ζ ρt n

theorem sumSecrecyRate_def (D : SystemDecodingOrder 3) (α g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    sumSecrecyRate D α g ζ ρt = ∑ n : Fin 3, nomaSecrecyRate D α g ζ ρt n := by
  unfold sumSecrecyRate; rfl

/-- Explicit three-user expansion of the system sum secrecy rate
$\mathcal{R}^o_s = R^o_{s1} + R^o_{s2} + R^o_{s3}$. -/
theorem sumSecrecyRate_eq_add (D : SystemDecodingOrder 3) (α g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    sumSecrecyRate D α g ζ ρt =
      nomaSecrecyRate D α g ζ ρt 0 + nomaSecrecyRate D α g ζ ρt 1 +
        nomaSecrecyRate D α g ζ ρt 2 := by
  rw [sumSecrecyRate_def, Fin.sum_univ_three]

/-- The system sum secrecy rate $\mathcal{R}^o_s$ is always nonnegative. -/
theorem sumSecrecyRate_nonneg (D : SystemDecodingOrder 3) (α g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    0 ≤ sumSecrecyRate D α g ζ ρt := by
  rw [sumSecrecyRate_def]
  exact Finset.sum_nonneg fun n _ ↦ nomaSecrecyRate_nonneg D α g ζ ρt n

/-- Reduced two-parameter power allocation constraints
$\alpha_1 + \alpha_2 < 1$, $0 < \alpha_1 < 1$, and $0 < \alpha_2 < 1$
for a 3-user NOMA system with $\alpha_3 = 1 - \alpha_1 - \alpha_2$. -/
def IsValidPA2 (α₁ α₂ : ℝ) : Prop :=
  α₁ + α₂ < 1 ∧ 0 < α₁ ∧ α₁ < 1 ∧ 0 < α₂ ∧ α₂ < 1

theorem isValidPA2_def (α₁ α₂ : ℝ) :
    IsValidPA2 α₁ α₂ = (α₁ + α₂ < 1 ∧ 0 < α₁ ∧ α₁ < 1 ∧ 0 < α₂ ∧ α₂ < 1) := by
  unfold IsValidPA2; rfl

@[simp, grind =]
theorem isValidPA2_iff (α₁ α₂ : ℝ) :
    IsValidPA2 α₁ α₂ ↔ α₁ + α₂ < 1 ∧ 0 < α₁ ∧ α₁ < 1 ∧ 0 < α₂ ∧ α₂ < 1 :=
  Iff.rfl

/-- Simplified characterization of `IsValidPA2`: since $\alpha_1 > 0$, $\alpha_2 > 0$, and
$\alpha_1 + \alpha_2 < 1$ automatically imply $\alpha_1 < 1$ and $\alpha_2 < 1$, the two-parameter
constraints reduce to the open simplex $\{(\alpha_1, \alpha_2) \mid 0 < \alpha_1,\, 0 < \alpha_2,\,
\alpha_1 + \alpha_2 < 1\}$. -/
theorem isValidPA2_iff_pos_and_add_lt_one (α₁ α₂ : ℝ) :
    IsValidPA2 α₁ α₂ ↔ 0 < α₁ ∧ 0 < α₂ ∧ α₁ + α₂ < 1 := by
  rw [isValidPA2_iff]
  constructor
  · rintro ⟨hsum, h1, _, h2, _⟩
    exact ⟨h1, h2, hsum⟩
  · rintro ⟨h1, h2, hsum⟩
    refine ⟨hsum, h1, by linarith, h2, by linarith⟩

/-- Under `IsValidPA2`, the first two power allocation coefficients satisfy
$\alpha_1 + \alpha_2 < 1$. -/
theorem IsValidPA2.add_lt_one {α₁ α₂ : ℝ} (h : IsValidPA2 α₁ α₂) : α₁ + α₂ < 1 := h.1

/-- Under `IsValidPA2`, the first power allocation coefficient satisfies $0 < \alpha_1$. -/
theorem IsValidPA2.left_pos {α₁ α₂ : ℝ} (h : IsValidPA2 α₁ α₂) : 0 < α₁ := h.2.1

/-- Under `IsValidPA2`, the first power allocation coefficient satisfies $\alpha_1 < 1$. -/
theorem IsValidPA2.left_lt_one {α₁ α₂ : ℝ} (h : IsValidPA2 α₁ α₂) : α₁ < 1 := h.2.2.1

/-- Under `IsValidPA2`, the second power allocation coefficient satisfies $0 < \alpha_2$. -/
theorem IsValidPA2.right_pos {α₁ α₂ : ℝ} (h : IsValidPA2 α₁ α₂) : 0 < α₂ := h.2.2.2.1

/-- Under `IsValidPA2`, the second power allocation coefficient satisfies $\alpha_2 < 1$. -/
theorem IsValidPA2.right_lt_one {α₁ α₂ : ℝ} (h : IsValidPA2 α₁ α₂) : α₂ < 1 := h.2.2.2.2

/-- Under `IsValidPA2`, the third coefficient satisfies $0 < 1 - \alpha_1 - \alpha_2$. -/
theorem IsValidPA2.third_pos {α₁ α₂ : ℝ} (h : IsValidPA2 α₁ α₂) : 0 < 1 - α₁ - α₂ := by
  linarith [h.add_lt_one]

/-- Under `IsValidPA2`, the third coefficient satisfies $1 - \alpha_1 - \alpha_2 < 1$. -/
theorem IsValidPA2.third_lt_one {α₁ α₂ : ℝ} (h : IsValidPA2 α₁ α₂) : 1 - α₁ - α₂ < 1 := by
  linarith [h.left_pos, h.right_pos]

/-- Three-user power allocation vector $\alpha = (\alpha_1, \alpha_2, 1 - \alpha_1 - \alpha_2)$
parameterized by the first two power allocation coefficients $(\alpha_1, \alpha_2)$. -/
def paFromPair (α₁ α₂ : ℝ) : Fin 3 → ℝ :=
  ![α₁, α₂, 1 - α₁ - α₂]

theorem paFromPair_def (α₁ α₂ : ℝ) :
    paFromPair α₁ α₂ = ![α₁, α₂, 1 - α₁ - α₂] := by
  unfold paFromPair; rfl

@[simp, grind =]
theorem paFromPair_zero (α₁ α₂ : ℝ) : paFromPair α₁ α₂ 0 = α₁ := by rw [paFromPair_def]; rfl

@[simp, grind =]
theorem paFromPair_one (α₁ α₂ : ℝ) : paFromPair α₁ α₂ 1 = α₂ := by rw [paFromPair_def]; rfl

@[simp, grind =]
theorem paFromPair_two (α₁ α₂ : ℝ) : paFromPair α₁ α₂ 2 = 1 - α₁ - α₂ := by
  rw [paFromPair_def]; rfl

/-- For any real pair $(\alpha_1, \alpha_2)$, the three entries of `paFromPair α₁ α₂` sum to $1$. -/
theorem sum_paFromPair (α₁ α₂ : ℝ) : ∑ n : Fin 3, paFromPair α₁ α₂ n = 1 := by
  rw [Fin.sum_univ_three, paFromPair_zero, paFromPair_one, paFromPair_two]; ring

/-- Exact equivalence between the 3-variable power allocation constraints (`IsValidPowerAlloc`) on
$(\alpha_1, \alpha_2, 1 - \alpha_1 - \alpha_2)$ and the reduced 2-variable constraints
(`IsValidPA2`) on $(\alpha_1, \alpha_2)$. -/
theorem isValidPowerAlloc_paFromPair_iff (α₁ α₂ : ℝ) :
    IsValidPowerAlloc (paFromPair α₁ α₂) ↔ IsValidPA2 α₁ α₂ := by
  rw [isValidPowerAlloc_fin3_iff, isValidPA2_iff_pos_and_add_lt_one,
    paFromPair_zero, paFromPair_one, paFromPair_two]
  constructor
  · rintro ⟨hpos, _⟩
    exact ⟨by simpa using hpos 0, by simpa using hpos 1,
      by have := hpos 2; rw [paFromPair_two] at this; linarith⟩
  · rintro ⟨h0, h1, hsum⟩
    refine ⟨fun n ↦ ?_, by ring⟩
    fin_cases n <;> simp <;> linarith

/-- Any valid 3-user power allocation vector $\alpha$ is reconstructed from its first two entries
via `paFromPair (α 0) (α 1) = α`. -/
theorem paFromPair_zero_one {α : Fin 3 → ℝ} (hα : IsValidPowerAlloc α) :
    paFromPair (α 0) (α 1) = α := by
  have hsum : α 0 + α 1 + α 2 = 1 := by rw [← Fin.sum_univ_three]; exact hα.sum_eq_one
  funext n
  fin_cases n
  · exact paFromPair_zero (α 0) (α 1)
  · exact paFromPair_one (α 0) (α 1)
  · change paFromPair (α 0) (α 1) 2 = α 2; rw [paFromPair_two]; linarith

/-- For any valid 3-user power allocation vector $\alpha$, its first two entries $(\alpha_0,
\alpha_1)$ satisfy the reduced two-parameter constraints `IsValidPA2`. -/
theorem isValidPA2_zero_one {α : Fin 3 → ℝ} (hα : IsValidPowerAlloc α) :
    IsValidPA2 (α 0) (α 1) := by
  rw [← isValidPowerAlloc_paFromPair_iff, paFromPair_zero_one hα]; exact hα

/-- Set of achievable system sum secrecy rates for joint optimization problem over secure
decoding orders $D \in \mathbb{S}$ and three-user power allocation vectors $\alpha$ satisfying
`IsValidPowerAlloc`. -/
def achievableSumSecrecyRatesP1 (g : Fin 3 → ℝ) (ζ ρt : ℝ) : Set ℝ :=
  {r : ℝ | ∃ D ∈ secureDecodingOrders, ∃ α : Fin 3 → ℝ,
    IsValidPowerAlloc α ∧ r = sumSecrecyRate D α g ζ ρt}

theorem achievableSumSecrecyRatesP1_def (g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    achievableSumSecrecyRatesP1 g ζ ρt =
      {r : ℝ | ∃ D ∈ secureDecodingOrders, ∃ α : Fin 3 → ℝ,
        IsValidPowerAlloc α ∧ r = sumSecrecyRate D α g ζ ρt} := by
  unfold achievableSumSecrecyRatesP1; rfl

@[simp, grind =]
theorem mem_achievableSumSecrecyRatesP1 (g : Fin 3 → ℝ) (ζ ρt r : ℝ) :
    r ∈ achievableSumSecrecyRatesP1 g ζ ρt ↔
      ∃ D ∈ secureDecodingOrders, ∃ α : Fin 3 → ℝ,
        IsValidPowerAlloc α ∧ r = sumSecrecyRate D α g ζ ρt :=
  Iff.rfl

/-- Set of achievable system sum secrecy rates for the reformulated joint optimization problem
over secure decoding orders $D \in \mathbb{S}$ and two-parameter power allocations
$(\alpha_1, \alpha_2)$ satisfying `IsValidPA2`. -/
def achievableSumSecrecyRatesP2 (g : Fin 3 → ℝ) (ζ ρt : ℝ) : Set ℝ :=
  {r : ℝ | ∃ D ∈ secureDecodingOrders, ∃ α₁ α₂ : ℝ,
    IsValidPA2 α₁ α₂ ∧ r = sumSecrecyRate D (paFromPair α₁ α₂) g ζ ρt}

theorem achievableSumSecrecyRatesP2_def (g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    achievableSumSecrecyRatesP2 g ζ ρt =
      {r : ℝ | ∃ D ∈ secureDecodingOrders, ∃ α₁ α₂ : ℝ,
        IsValidPA2 α₁ α₂ ∧ r = sumSecrecyRate D (paFromPair α₁ α₂) g ζ ρt} := by
  unfold achievableSumSecrecyRatesP2; rfl

@[simp, grind =]
theorem mem_achievableSumSecrecyRatesP2 (g : Fin 3 → ℝ) (ζ ρt r : ℝ) :
    r ∈ achievableSumSecrecyRatesP2 g ζ ρt ↔
      ∃ D ∈ secureDecodingOrders, ∃ α₁ α₂ : ℝ,
        IsValidPA2 α₁ α₂ ∧ r = sumSecrecyRate D (paFromPair α₁ α₂) g ζ ρt :=
  Iff.rfl

/-- The three-parameter and two-parameter joint optimization formulations have identical sets of
achievable sum secrecy rates. -/
theorem achievableSumSecrecyRatesP1_eq_P2 (g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    achievableSumSecrecyRatesP1 g ζ ρt = achievableSumSecrecyRatesP2 g ζ ρt := by
  ext r
  rw [mem_achievableSumSecrecyRatesP1, mem_achievableSumSecrecyRatesP2]
  constructor
  · rintro ⟨D, hD, α, hα, rfl⟩
    refine ⟨D, hD, α 0, α 1, isValidPA2_zero_one hα, ?_⟩
    rw [paFromPair_zero_one hα]
  · rintro ⟨D, hD, α₁, α₂, hα, rfl⟩
    exact ⟨D, hD, paFromPair α₁ α₂, (isValidPowerAlloc_paFromPair_iff α₁ α₂).mpr hα, rfl⟩

theorem sSup_achievableSumSecrecyRatesP1_eq_P2 (g : Fin 3 → ℝ) (ζ ρt : ℝ) :
    sSup (achievableSumSecrecyRatesP1 g ζ ρt) = sSup (achievableSumSecrecyRatesP2 g ζ ρt) := by
  rw [achievableSumSecrecyRatesP1_eq_P2]

/-! ### Section IV-B: Proposed Sub-optimal Decoding Order $\mathcal{D}_{10}$ -/

/-- General $N$-user predicate for decoding self last: every user $U_n$ decodes its own signal
at the final SIC stage $N - 1$. -/
@[expose] def DecodesSelfAtLastStage {N : ℕ} [NeZero N] (D : SystemDecodingOrder N) : Prop :=
  ∀ n : Fin N, D n ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩ = n

theorem decodesSelfAtLastStage_def {N : ℕ} [NeZero N] (D : SystemDecodingOrder N) :
    DecodesSelfAtLastStage D =
      (∀ n : Fin N, D n ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩ = n) :=
  rfl

@[simp, grind =]
theorem decodesSelfAtLastStage_iff {N : ℕ} [NeZero N] (D : SystemDecodingOrder N) :
    DecodesSelfAtLastStage D ↔
      ∀ n : Fin N, D n ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩ = n :=
  Iff.rfl

/-- Three-user predicate for decoding self last: every user $U_n$ decodes its own signal at the
final stage (`2 : Fin 3`). -/
@[expose] def DecodesSelfLast (D : SystemDecodingOrder 3) : Prop :=
  ∀ n : Fin 3, D n 2 = n

theorem decodesSelfLast_def (D : SystemDecodingOrder 3) :
    DecodesSelfLast D = (∀ n : Fin 3, D n 2 = n) :=
  rfl

@[simp, grind =]
theorem decodesSelfLast_iff (D : SystemDecodingOrder 3) :
    DecodesSelfLast D ↔ ∀ n : Fin 3, D n 2 = n :=
  Iff.rfl

instance instDecidablePredDecodesSelfLast : DecidablePred DecodesSelfLast :=
  fun D ↦ inferInstanceAs (Decidable (∀ n : Fin 3, D n 2 = n))

/-- For 3-user NOMA, `DecodesSelfAtLastStage` coincides with `DecodesSelfLast`. -/
theorem decodesSelfAtLastStage_three_iff (D : SystemDecodingOrder 3) :
    DecodesSelfAtLastStage D ↔ DecodesSelfLast D :=
  Iff.rfl

/-- The proposed sub-optimal decoding order $\mathcal{D}_{10}$ satisfies `DecodesSelfLast`: every
user decodes its own message at the final stage. -/
theorem decodesSelfLast_suboptimalDecodingOrder : DecodesSelfLast suboptimalDecodingOrder := by
  decide

/-- Under the sub-optimal decoding order $\mathcal{D}_{10}$, each user $U_n$ decodes all other
users before decoding its own signal ($\mathbb{S}_{10,n}^{bn} = \mathcal{N} \setminus \{n\}$). -/
theorem decodedBefore_suboptimalDecodingOrder_self (n : Fin 3) :
    decodedBefore suboptimalDecodingOrder n n = Finset.univ.erase n := by
  fin_cases n <;> decide

/-- Under the sub-optimal decoding order $\mathcal{D}_{10}$, no users remain undecoded after user
$U_n$ decodes its own signal ($\mathbb{S}_{10,n}^{an} = \emptyset$). -/
theorem decodedAfter_suboptimalDecodingOrder_self (n : Fin 3) :
    decodedAfter suboptimalDecodingOrder n n = ∅ := by
  fin_cases n <;> decide

/-- Under the sub-optimal decoding order $\mathcal{D}_{10}$, when user $U_n$ decodes its own
signal, it experiences only residual SIC interference
$\zeta \sum_{i \in \mathcal{N} \setminus \{n\}} \alpha_i$ and zero undecoded-user interference. -/
theorem sicInterferenceFactor_suboptimalDecodingOrder_self (α : Fin 3 → ℝ) (ζ : ℝ) (n : Fin 3) :
    sicInterferenceFactor suboptimalDecodingOrder α ζ n n =
      ζ * ∑ i ∈ Finset.univ.erase n, α i := by
  rw [sicInterferenceFactor_def, decodedBefore_suboptimalDecodingOrder_self,
    decodedAfter_suboptimalDecodingOrder_self, Finset.sum_empty, add_zero]

/-- Self-decoding interference minimality: for any system decoding order $D$ and any user $U_n$,
when $\alpha_i \ge 0$ and $\zeta \le 1$, the self-decoding SIC interference factor under
$\mathcal{D}_{10}$ is less than or equal to that under $D$. -/
theorem sicInterferenceFactor_suboptimalDecodingOrder_self_le (D : SystemDecodingOrder 3)
    {α : Fin 3 → ℝ} {ζ : ℝ} (hα : ∀ i, 0 ≤ α i) (hζ₁ : ζ ≤ 1) (n : Fin 3) :
    sicInterferenceFactor suboptimalDecodingOrder α ζ n n ≤
      sicInterferenceFactor D α ζ n n := by
  rw [sicInterferenceFactor_suboptimalDecodingOrder_self, sicInterferenceFactor_def,
    ← sum_decodedBefore_add_sum_decodedAfter D α n n, mul_add]
  have ha : 0 ≤ ∑ j ∈ decodedAfter D n n, α j := Finset.sum_nonneg fun j _ ↦ hα j
  have hmul : ζ * (∑ j ∈ decodedAfter D n n, α j) ≤ 1 * (∑ j ∈ decodedAfter D n n, α j) :=
    mul_le_mul_of_nonneg_right hζ₁ ha
  linarith

/-- Direct SINR optimality: under valid power allocation, sorted positive channel gains,
$0 \le \zeta \le 1$, and $\rho_t > 0$, the sub-optimal decoding order $\mathcal{D}_{10}$ maximizes
every user's direct SINR $\gamma^o_{nn}$ over all system decoding orders $D$. -/
theorem nomaSINR_self_le_suboptimalDecodingOrder (D : SystemDecodingOrder 3)
    {α g : Fin 3 → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hρ : 0 < ρt) (n : Fin 3) :
    nomaSINR D α g ζ ρt n n ≤ nomaSINR suboptimalDecodingOrder α g ζ ρt n n := by
  rw [nomaSINR_def, nomaSINR_def]
  have hnum : 0 ≤ α n * g n := mul_nonneg (hα.nonneg n) (hg.nonneg n)
  have hden_sub : 0 < sicInterferenceFactor suboptimalDecodingOrder α ζ n n * g n + 1 / ρt :=
    nomaSINR_denom_pos suboptimalDecodingOrder hα.nonneg hg.nonneg hζ₀ hρ n n
  have hI := sicInterferenceFactor_suboptimalDecodingOrder_self_le D hα.nonneg hζ₁ n
  have hgm : 0 ≤ g n := hg.nonneg n
  exact div_le_div_of_nonneg_left hnum hden_sub (by nlinarith)

/-- Direct data rate optimality: under valid power allocation, sorted positive channel gains,
$0 \le \zeta \le 1$, and $\rho_t > 0$, the sub-optimal decoding order $\mathcal{D}_{10}$ maximizes
every user's direct data rate $R^o_{nn}$ over all system decoding orders $D$. -/
theorem nomaDataRate_self_le_suboptimalDecodingOrder (D : SystemDecodingOrder 3)
    {α g : Fin 3 → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hρ : 0 < ρt) (n : Fin 3) :
    nomaDataRate D α g ζ ρt n n ≤ nomaDataRate suboptimalDecodingOrder α g ζ ρt n n := by
  rw [nomaDataRate_le_nomaDataRate_iff
    (nomaSINR_nonneg D hα.nonneg hg.nonneg hζ₀ hρ n n)
    (nomaSINR_nonneg suboptimalDecodingOrder hα.nonneg hg.nonneg hζ₀ hρ n n)]
  exact nomaSINR_self_le_suboptimalDecodingOrder D hα hg hζ₀ hζ₁ hρ n

/-- Three-user predicate for decoding others from strongest to weakest channel: during the first
two SIC stages (`0` and `1`), each receiver $U_n$ decodes the remaining users in order from
stronger channel to weaker channel (`D n 0 < D n 1`). -/
@[expose] def DecodesOthersStrongToWeak (D : SystemDecodingOrder 3) : Prop :=
  ∀ n : Fin 3, D n 0 < D n 1

theorem decodesOthersStrongToWeak_def (D : SystemDecodingOrder 3) :
    DecodesOthersStrongToWeak D = (∀ n : Fin 3, D n 0 < D n 1) :=
  rfl

@[simp, grind =]
theorem decodesOthersStrongToWeak_iff (D : SystemDecodingOrder 3) :
    DecodesOthersStrongToWeak D ↔ ∀ n : Fin 3, D n 0 < D n 1 :=
  Iff.rfl

instance instDecidablePredDecodesOthersStrongToWeak :
    DecidablePred DecodesOthersStrongToWeak :=
  fun D ↦ inferInstanceAs (Decidable (∀ n : Fin 3, D n 0 < D n 1))

/-- The proposed sub-optimal decoding order $\mathcal{D}_{10}$ satisfies
`DecodesOthersStrongToWeak`: for the first two stages, every user decodes the other two users
from stronger channel to weaker channel. -/
theorem decodesOthersStrongToWeak_suboptimalDecodingOrder :
    DecodesOthersStrongToWeak suboptimalDecodingOrder := by decide

private theorem perm_eq_suboptimalDecodingOrder_iff (n : Fin 3) (p : Equiv.Perm (Fin 3)) :
    p = suboptimalDecodingOrder n ↔ p 2 = n ∧ p 0 < p 1 := by
  fin_cases n <;> revert p <;> decide

/-- Unique characterization of $\mathcal{D}_{10}$: `suboptimalDecodingOrder` is the unique
3-user system decoding order satisfying both `DecodesSelfLast` and
`DecodesOthersStrongToWeak`. -/
theorem eq_suboptimalDecodingOrder_iff (D : SystemDecodingOrder 3) :
    D = suboptimalDecodingOrder ↔ DecodesSelfLast D ∧ DecodesOthersStrongToWeak D := by
  rw [funext_iff, decodesSelfLast_iff, decodesOthersStrongToWeak_iff, ← forall_and]
  exact forall_congr' fun n ↦ perm_eq_suboptimalDecodingOrder_iff n (D n)

/-- Under $\mathcal{D}_{10}$, every internal eavesdropper $m \neq 0$ decodes the strongest user
$U_1$ (`0 : Fin 3`) at the very first stage, so no signals are decoded before $U_1$
($\mathbb{S}_{10,m}^{b1} = \emptyset$). -/
theorem decodedBefore_suboptimalDecodingOrder_zero_of_ne {m : Fin 3} (hm : m ≠ 0) :
    decodedBefore suboptimalDecodingOrder m 0 = ∅ := by
  fin_cases m <;> first | exact False.elim (hm rfl) | decide

/-- Under $\mathcal{D}_{10}$, every internal eavesdropper $m \neq 0$ decodes both remaining users
after decoding the strongest user $U_1$ (`0 : Fin 3`)
($\mathbb{S}_{10,m}^{a1} = \mathcal{N} \setminus \{1\}$). -/
theorem decodedAfter_suboptimalDecodingOrder_zero_of_ne {m : Fin 3} (hm : m ≠ 0) :
    decodedAfter suboptimalDecodingOrder m 0 = Finset.univ.erase 0 := by
  fin_cases m <;> first | exact False.elim (hm rfl) | decide

/-- Under $\mathcal{D}_{10}$, any internal eavesdropper $m \neq 0$ decoding user $0$ experiences
the full uncancelled interference sum $\sum_{j \in \mathcal{N} \setminus \{0\}} \alpha_j$. -/
theorem sicInterferenceFactor_suboptimalDecodingOrder_zero_of_ne (α : Fin 3 → ℝ) (ζ : ℝ)
    {m : Fin 3} (hm : m ≠ 0) :
    sicInterferenceFactor suboptimalDecodingOrder α ζ 0 m =
      ∑ j ∈ Finset.univ.erase 0, α j := by
  rw [sicInterferenceFactor_def, decodedBefore_suboptimalDecodingOrder_zero_of_ne hm,
    decodedAfter_suboptimalDecodingOrder_zero_of_ne hm, Finset.sum_empty, mul_zero, zero_add]

/-- Eavesdropper interference maximality for the strongest user $U_1$ (`0 : Fin 3`): for any
system decoding order $D$ and any eavesdropper $m \neq 0$, when $\alpha_i \ge 0$ and $\zeta \le 1$,
the interference experienced by $U_m$ when decoding $U_1$ is maximized by $\mathcal{D}_{10}$. -/
theorem sicInterferenceFactor_le_suboptimalDecodingOrder_zero_of_ne (D : SystemDecodingOrder 3)
    {α : Fin 3 → ℝ} {ζ : ℝ} (hα : ∀ i, 0 ≤ α i) (hζ₁ : ζ ≤ 1) {m : Fin 3} (hm : m ≠ 0) :
    sicInterferenceFactor D α ζ 0 m ≤
      sicInterferenceFactor suboptimalDecodingOrder α ζ 0 m := by
  rw [sicInterferenceFactor_suboptimalDecodingOrder_zero_of_ne α ζ hm, sicInterferenceFactor_def,
    ← sum_decodedBefore_add_sum_decodedAfter D α 0 m]
  have hb : 0 ≤ ∑ i ∈ decodedBefore D m 0, α i := Finset.sum_nonneg fun i _ ↦ hα i
  have hmul : ζ * (∑ i ∈ decodedBefore D m 0, α i) ≤ 1 * (∑ i ∈ decodedBefore D m 0, α i) :=
    mul_le_mul_of_nonneg_right hζ₁ hb
  linarith

/-- Under valid power allocation, sorted positive channel gains, $0 \le \zeta \le 1$, and
$\rho_t > 0$, $\mathcal{D}_{10}$ minimizes the SINR $\gamma^o_{1m}$ of every eavesdropper
$m \neq 0$ against the strongest user $U_1$ (`0 : Fin 3`) over all 216 system decoding orders. -/
theorem nomaSINR_suboptimalDecodingOrder_zero_le_of_ne (D : SystemDecodingOrder 3)
    {α g : Fin 3 → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hρ : 0 < ρt) {m : Fin 3} (hm : m ≠ 0) :
    nomaSINR suboptimalDecodingOrder α g ζ ρt 0 m ≤ nomaSINR D α g ζ ρt 0 m := by
  rw [nomaSINR_def, nomaSINR_def]
  have hnum : 0 ≤ α 0 * g m := mul_nonneg (hα.nonneg 0) (hg.nonneg m)
  have hden_D : 0 < sicInterferenceFactor D α ζ 0 m * g m + 1 / ρt :=
    nomaSINR_denom_pos D hα.nonneg hg.nonneg hζ₀ hρ 0 m
  have hI := sicInterferenceFactor_le_suboptimalDecodingOrder_zero_of_ne D hα.nonneg hζ₁ hm
  have hgm : 0 ≤ g m := hg.nonneg m
  exact div_le_div_of_nonneg_left hnum hden_D (by nlinarith)

/-- Under valid power allocation, sorted positive channel gains, $0 \le \zeta \le 1$, and
$\rho_t > 0$, $\mathcal{D}_{10}$ minimizes the data rate $R^o_{1m}$ of every eavesdropper
$m \neq 0$ against the strongest user $U_1$ (`0 : Fin 3`) over all 216 system decoding orders. -/
theorem nomaDataRate_suboptimalDecodingOrder_zero_le_of_ne (D : SystemDecodingOrder 3)
    {α g : Fin 3 → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hρ : 0 < ρt) {m : Fin 3} (hm : m ≠ 0) :
    nomaDataRate suboptimalDecodingOrder α g ζ ρt 0 m ≤ nomaDataRate D α g ζ ρt 0 m := by
  rw [nomaDataRate_le_nomaDataRate_iff
    (nomaSINR_nonneg suboptimalDecodingOrder hα.nonneg hg.nonneg hζ₀ hρ 0 m)
    (nomaSINR_nonneg D hα.nonneg hg.nonneg hζ₀ hρ 0 m)]
  exact nomaSINR_suboptimalDecodingOrder_zero_le_of_ne D hα hg hζ₀ hζ₁ hρ hm

/-- Global optimality of $\mathcal{D}_{10}$ for the strongest user $U_1$ (`0 : Fin 3`): across
all 216 system decoding orders $D$, the sub-optimal decoding order $\mathcal{D}_{10}$ achieves the
maximum possible secrecy rate $R^o_{s1}$ for user $U_1$. -/
theorem nomaSecrecyRate_zero_le_suboptimalDecodingOrder {α g : Fin 3 → ℝ} {ζ ρt : ℝ}
    (D : SystemDecodingOrder 3) (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hρ : 0 < ρt) :
    nomaSecrecyRate D α g ζ ρt 0 ≤
      nomaSecrecyRate suboptimalDecodingOrder α g ζ ρt 0 := by
  rw [nomaSecrecyRate_def, nomaSecrecyRate_def]
  have hself := nomaDataRate_self_le_suboptimalDecodingOrder D hα hg hζ₀ hζ₁ hρ 0
  have heave :
      maxEavesdropperRate suboptimalDecodingOrder α g ζ ρt 0 ≤
        maxEavesdropperRate D α g ζ ρt 0 := by
    rw [maxEavesdropperRate_le_iff]
    intro m hm
    exact le_trans
      (nomaDataRate_suboptimalDecodingOrder_zero_le_of_ne D hα hg hζ₀ hζ₁ hρ hm)
      (le_maxEavesdropperRate D α g ζ ρt hm)
  exact max_le_max le_rfl (by linarith)

/-- Under `IsValidPowerAlloc α`, `IsSortedChannelGains g`, strict imperfect SIC $0 \le \zeta < 1$,
and $\rho_t > 0$, user $U_n$ attains the maximum possible direct data rate $R^{10}_{nn}$ if and only
if $U_n$ decodes its own signal at the final SIC stage (`D n 2 = n`, Insight (i)). -/
theorem nomaDataRate_self_eq_suboptimalDecodingOrder_iff (D : SystemDecodingOrder 3)
    {α g : Fin 3 → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hρ : 0 < ρt) (n : Fin 3) :
    nomaDataRate D α g ζ ρt n n = nomaDataRate suboptimalDecodingOrder α g ζ ρt n n ↔
      D n 2 = n := by
  constructor
  · intro heq
    by_contra hne
    have hafter : D n 2 ∈ decodedAfter D n n := by
      rw [mem_decodedAfter]
      have hsymm : (D n).symm (D n 2) = 2 := (D n).symm_apply_apply 2
      rw [hsymm]
      have hne_symm : (D n).symm n ≠ 2 := by
        intro h
        exact hne (((D n).symm.injective) (by rw [hsymm, h]))
      exact lt_of_le_of_ne (Fin.le_last _) hne_symm
    have hsum_pos : 0 < ∑ j ∈ decodedAfter D n n, α j := by
      have hle : α (D n 2) ≤ ∑ j ∈ decodedAfter D n n, α j :=
        Finset.single_le_sum (fun j _ ↦ hα.nonneg j) hafter
      exact lt_of_lt_of_le (hα.pos _) hle
    have hI_lt :
        sicInterferenceFactor suboptimalDecodingOrder α ζ n n <
          sicInterferenceFactor D α ζ n n := by
      rw [sicInterferenceFactor_suboptimalDecodingOrder_self, sicInterferenceFactor_def,
        ← sum_decodedBefore_add_sum_decodedAfter D α n n, mul_add]
      have hmul : ζ * (∑ j ∈ decodedAfter D n n, α j) < 1 * (∑ j ∈ decodedAfter D n n, α j) :=
        mul_lt_mul_of_pos_right hζ₁ hsum_pos
      linarith
    have hsinr_lt :
        nomaSINR D α g ζ ρt n n < nomaSINR suboptimalDecodingOrder α g ζ ρt n n := by
      rw [nomaSINR_def, nomaSINR_def]
      have hnum : 0 < α n * g n := mul_pos (hα.pos n) (hg.pos n)
      have hden_sub : 0 < sicInterferenceFactor suboptimalDecodingOrder α ζ n n * g n + 1 / ρt :=
        nomaSINR_denom_pos suboptimalDecodingOrder hα.nonneg hg.nonneg hζ₀ hρ n n
      have hden_lt :
          sicInterferenceFactor suboptimalDecodingOrder α ζ n n * g n + 1 / ρt <
            sicInterferenceFactor D α ζ n n * g n + 1 / ρt := by
        nlinarith [hg.pos n]
      exact div_lt_div_of_pos_left hnum hden_sub hden_lt
    have hrate_lt :
        nomaDataRate D α g ζ ρt n n < nomaDataRate suboptimalDecodingOrder α g ζ ρt n n := by
      rw [nomaDataRate_lt_nomaDataRate_iff
        (nomaSINR_nonneg D hα.nonneg hg.nonneg hζ₀ hρ n n)
        (nomaSINR_nonneg suboptimalDecodingOrder hα.nonneg hg.nonneg hζ₀ hρ n n)]
      exact hsinr_lt
    exact absurd heq (ne_of_lt hrate_lt)
  · intro hlast
    have hbefore : decodedBefore D n n = Finset.univ.erase n := by
      ext i
      simp only [mem_decodedBefore, Finset.mem_erase, Finset.mem_univ, and_true]
      have hsymm_n : (D n).symm n = 2 := by
        calc (D n).symm n = (D n).symm (D n 2) := congrArg (D n).symm hlast.symm
          _ = 2 := (D n).symm_apply_apply 2
      constructor
      · intro hlt
        rintro rfl
        exact lt_irrefl _ hlt
      · intro hne_i
        rw [hsymm_n]
        refine lt_of_le_of_ne (Fin.le_last _) ?_
        intro h2
        apply hne_i
        exact (D n).symm.injective (h2.trans hsymm_n.symm)
    have hafter : decodedAfter D n n = ∅ := by
      rw [decodedAfter_eq_sdiff, hbefore, Finset.sdiff_self]
    have hI :
        sicInterferenceFactor D α ζ n n =
          sicInterferenceFactor suboptimalDecodingOrder α ζ n n := by
      rw [sicInterferenceFactor_suboptimalDecodingOrder_self, sicInterferenceFactor_def,
        hbefore, hafter, Finset.sum_empty, add_zero]
    rw [nomaDataRate_def, nomaDataRate_def, nomaSINR_def, nomaSINR_def, hI]

/-- Design insight (ii) for user $U_2$ (`1 : Fin 3`) against stronger eavesdropper $U_1$ (`0`):
$\mathcal{D}_{10}$ minimizes $R^o_{2,1}$ over all $216$ decoding orders because $U_1$ decodes $U_2$
at stage $0$. -/
theorem nomaDataRate_suboptimalDecodingOrder_one_zero_le (D : SystemDecodingOrder 3)
    {α g : Fin 3 → ℝ} {ζ ρt : ℝ} (hα : IsValidPowerAlloc α) (hg : IsSortedChannelGains g)
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hρ : 0 < ρt) :
    nomaDataRate suboptimalDecodingOrder α g ζ ρt 1 0 ≤ nomaDataRate D α g ζ ρt 1 0 := by
  rw [nomaDataRate_le_nomaDataRate_iff
    (nomaSINR_nonneg suboptimalDecodingOrder hα.nonneg hg.nonneg hζ₀ hρ 1 0)
    (nomaSINR_nonneg D hα.nonneg hg.nonneg hζ₀ hρ 1 0)]
  rw [nomaSINR_def, nomaSINR_def]
  have hI :
      sicInterferenceFactor D α ζ 1 0 ≤
        sicInterferenceFactor suboptimalDecodingOrder α ζ 1 0 := by
    have hb : decodedBefore suboptimalDecodingOrder 0 1 = ∅ := by decide
    have ha : decodedAfter suboptimalDecodingOrder 0 1 = Finset.univ.erase 1 := by decide
    rw [sicInterferenceFactor_def, sicInterferenceFactor_def, hb, ha, Finset.sum_empty, mul_zero,
      zero_add, ← sum_decodedBefore_add_sum_decodedAfter D α 1 0]
    have hsub := mul_le_mul_of_nonneg_right hζ₁
      (Finset.sum_nonneg fun i _ ↦ hα.nonneg i : 0 ≤ ∑ i ∈ decodedBefore D 0 1, α i)
    linarith
  have hnum : 0 ≤ α 1 * g 0 := mul_nonneg (hα.nonneg 1) (hg.nonneg 0)
  have hden_D : 0 < sicInterferenceFactor D α ζ 1 0 * g 0 + 1 / ρt :=
    nomaSINR_denom_pos D hα.nonneg hg.nonneg hζ₀ hρ 1 0
  have hgm : 0 ≤ g 0 := hg.nonneg 0
  exact div_le_div_of_nonneg_left hnum hden_D (by nlinarith)

/-! ### Joint Intended-Domain Non-Vacuity & Positive All-User Secrecy under $\mathcal{D}_{10}$ -/

/-- Equal power allocation $\alpha = (1/3, 1/3, 1/3)$ satisfies the 3-user power allocation
constraints `IsValidPowerAlloc`. -/
theorem isValidPowerAlloc_equalThirds : IsValidPowerAlloc ![1 / 3, 1 / 3, 1 / 3] := by
  rw [isValidPowerAlloc_fin3_iff]
  exact ⟨fun n ↦ by fin_cases n <;> norm_num, by norm_num⟩

/-- The concrete channel power gain profile $g = (3, 2, 1)$ satisfies `IsSortedChannelGains`. -/
theorem isSortedChannelGains_three_two_one : IsSortedChannelGains ![3, 2, 1] := by
  rw [isSortedChannelGains_fin3_iff]; norm_num

private theorem sicInterferenceFactor_suboptimal_eval (α : Fin 3 → ℝ) (ζ : ℝ) :
    (sicInterferenceFactor suboptimalDecodingOrder α ζ 0 0 = ζ * (α 1 + α 2)) ∧
    (sicInterferenceFactor suboptimalDecodingOrder α ζ 0 1 = α 1 + α 2) ∧
    (sicInterferenceFactor suboptimalDecodingOrder α ζ 0 2 = α 1 + α 2) ∧
    (sicInterferenceFactor suboptimalDecodingOrder α ζ 1 0 = α 0 + α 2) ∧
    (sicInterferenceFactor suboptimalDecodingOrder α ζ 1 1 = ζ * (α 0 + α 2)) ∧
    (sicInterferenceFactor suboptimalDecodingOrder α ζ 1 2 = ζ * α 0 + α 2) ∧
    (sicInterferenceFactor suboptimalDecodingOrder α ζ 2 0 = ζ * α 1 + α 0) ∧
    (sicInterferenceFactor suboptimalDecodingOrder α ζ 2 1 = ζ * α 0 + α 1) ∧
    (sicInterferenceFactor suboptimalDecodingOrder α ζ 2 2 = ζ * (α 0 + α 1)) := by
  have hb00 : decodedBefore suboptimalDecodingOrder 0 0 = {1, 2} := by decide
  have ha00 : decodedAfter suboptimalDecodingOrder 0 0 = ∅ := by decide
  have hb10 : decodedBefore suboptimalDecodingOrder 1 0 = ∅ := by decide
  have ha10 : decodedAfter suboptimalDecodingOrder 1 0 = {1, 2} := by decide
  have hb20 : decodedBefore suboptimalDecodingOrder 2 0 = ∅ := by decide
  have ha20 : decodedAfter suboptimalDecodingOrder 2 0 = {1, 2} := by decide
  have hb01 : decodedBefore suboptimalDecodingOrder 0 1 = ∅ := by decide
  have ha01 : decodedAfter suboptimalDecodingOrder 0 1 = {0, 2} := by decide
  have hb11 : decodedBefore suboptimalDecodingOrder 1 1 = {0, 2} := by decide
  have ha11 : decodedAfter suboptimalDecodingOrder 1 1 = ∅ := by decide
  have hb21 : decodedBefore suboptimalDecodingOrder 2 1 = {0} := by decide
  have ha21 : decodedAfter suboptimalDecodingOrder 2 1 = {2} := by decide
  have hb02 : decodedBefore suboptimalDecodingOrder 0 2 = {1} := by decide
  have ha02 : decodedAfter suboptimalDecodingOrder 0 2 = {0} := by decide
  have hb12 : decodedBefore suboptimalDecodingOrder 1 2 = {0} := by decide
  have ha12 : decodedAfter suboptimalDecodingOrder 1 2 = {1} := by decide
  have hb22 : decodedBefore suboptimalDecodingOrder 2 2 = {0, 1} := by decide
  have ha22 : decodedAfter suboptimalDecodingOrder 2 2 = ∅ := by decide
  simp only [sicInterferenceFactor_def, hb00, ha00, hb10, ha10, hb20, ha20, hb01, ha01, hb11,
    ha11, hb21, ha21, hb02, ha02, hb12, ha12, hb22, ha22, Finset.mem_singleton, Fin.isValue,
    Fin.reduceEq, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty,
    add_zero, zero_add, mul_zero, and_self]

/-- Under equal power allocation $\alpha = (1/3, 1/3, 1/3)$, explicit evaluation of
`sicInterferenceFactor` for `suboptimalDecodingOrder` on all pairs $(n, m)$. -/
theorem sicInterferenceFactor_suboptimalDecodingOrder_equalThirds :
    (sicInterferenceFactor suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] (1 / 10) 0 0 = 1 / 15) ∧
    (sicInterferenceFactor suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] (1 / 10) 0 1 = 2 / 3) ∧
    (sicInterferenceFactor suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] (1 / 10) 0 2 = 2 / 3) ∧
    (sicInterferenceFactor suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] (1 / 10) 1 0 = 2 / 3) ∧
    (sicInterferenceFactor suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] (1 / 10) 1 1 = 1 / 15) ∧
    (sicInterferenceFactor suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] (1 / 10) 1 2 = 11 / 30) ∧
    (sicInterferenceFactor suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] (1 / 10) 2 0 = 11 / 30) ∧
    (sicInterferenceFactor suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] (1 / 10) 2 1 =
      11 / 30) ∧
    (sicInterferenceFactor suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] (1 / 10) 2 2 =
      1 / 15) := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ :=
    sicInterferenceFactor_suboptimal_eval ![1 / 3, 1 / 3, 1 / 3] (1 / 10)
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  norm_num

/-- Under the proposed sub-optimal decoding order $\mathcal{D}_{10}$ with residual SIC factor
$\zeta = 1 / 10$, equal power allocation $\alpha = (1/3, 1/3, 1/3)$, sorted channel power gains
$g = (3, 2, 1)$, and transmit SNR $\rho_t = 10$, every user $n \in \mathrm{Fin}\ 3$ simultaneously
achieves a strictly positive secrecy rate $R^{10}_{sn} > 0$. -/
theorem nomaSecrecyRate_suboptimalDecodingOrder_pos_concrete (n : Fin 3) :
    0 < nomaSecrecyRate suboptimalDecodingOrder ![1 / 3, 1 / 3, 1 / 3] ![3, 2, 1]
      (1 / 10) 10 n := by
  rw [nomaSecrecyRate_pos_iff_sinr suboptimalDecodingOrder isValidPowerAlloc_equalThirds
    isSortedChannelGains_three_two_one (by norm_num) (by norm_num)]
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ :=
    sicInterferenceFactor_suboptimalDecodingOrder_equalThirds
  intro m hmn
  fin_cases n <;> fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hmn ⊢
  · exact False.elim (hmn rfl)
  · rw [nomaSINR_def, nomaSINR_def, h01, h00]; norm_num
  · rw [nomaSINR_def, nomaSINR_def, h02, h00]; norm_num
  · rw [nomaSINR_def, nomaSINR_def, h10, h11]; norm_num
  · exact False.elim (hmn rfl)
  · rw [nomaSINR_def, nomaSINR_def, h12, h11]; norm_num
  · rw [nomaSINR_def, nomaSINR_def, h20, h22]; norm_num
  · rw [nomaSINR_def, nomaSINR_def, h21, h22]; norm_num
  · exact False.elim (hmn rfl)

/-- Joint intended-domain non-vacuity witness: there exist valid power allocations $\alpha$, sorted
positive channel gains $g$, imperfect SIC factor $0 < \zeta < 1$, and positive transmit SNR
$\rho_t > 0$ under which the sub-optimal decoding order $\mathcal{D}_{10}$ provides strictly
positive secrecy rates to all three users simultaneously. -/
theorem exists_all_users_pos_secrecyRate_suboptimalDecodingOrder :
    ∃ (α g : Fin 3 → ℝ) (ζ ρt : ℝ),
      IsValidPowerAlloc α ∧ IsSortedChannelGains g ∧ 0 < ζ ∧ ζ < 1 ∧ 0 < ρt ∧
        ∀ n : Fin 3, 0 < nomaSecrecyRate suboptimalDecodingOrder α g ζ ρt n :=
  ⟨![1 / 3, 1 / 3, 1 / 3], ![3, 2, 1], 1 / 10, 10,
    isValidPowerAlloc_equalThirds, isSortedChannelGains_three_two_one,
    by norm_num, by norm_num, by norm_num,
    nomaSecrecyRate_suboptimalDecodingOrder_pos_concrete⟩

/-! ### Section IV-C: Non-Convexity and Non-Concavity over the Feasible PA Simplex -/

private theorem nomaSINR_suboptimal_paFromPair {a₁ a₂ : ℝ} (ha : IsValidPA2 a₁ a₂) :
    (nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 0 =
      (30 * a₁) / (4 - 3 * a₁)) ∧
    (nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 1 =
      (20 * a₁) / (21 - 20 * a₁)) ∧
    (nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 2 =
      (10 * a₁) / (11 - 10 * a₁)) ∧
    (nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 1 0 =
      (30 * a₂) / (31 - 30 * a₂)) ∧
    (nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 1 1 =
      (20 * a₂) / (3 - 2 * a₂)) ∧
    (nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 1 2 =
      (10 * a₂) / (11 - 9 * a₁ - 10 * a₂)) ∧
    (nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 2 0 =
      (30 * (1 - a₁ - a₂)) / (30 * a₁ + 3 * a₂ + 1)) ∧
    (nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 2 1 =
      (20 * (1 - a₁ - a₂)) / (2 * a₁ + 20 * a₂ + 1)) ∧
    (nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 2 2 =
      (10 * (1 - a₁ - a₂)) / (a₁ + a₂ + 1)) := by
  have h1p : 0 < a₁ := ha.left_pos
  have h1l : a₁ < 1 := ha.left_lt_one
  have h2p : 0 < a₂ := ha.right_pos
  have h2l : a₂ < 1 := ha.right_lt_one
  have hsum : a₁ + a₂ < 1 := ha.add_lt_one
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ :=
    sicInterferenceFactor_suboptimal_eval (paFromPair a₁ a₂) (1 / 10)
  simp only [nomaSINR_def, h00, h01, h02, h10, h11, h12, h20, h21, h22,
    paFromPair_zero, paFromPair_one, paFromPair_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [div_eq_div_iff (by linarith) (by linarith)]; ring)

private theorem secrecy_at_of_sinr {a₁ a₂ r : ℝ} (ha : IsValidPA2 a₁ a₂)
    {n m₁ m₂ : Fin 3} (hm₁ : m₁ ≠ n) (hm₂ : m₂ ≠ n) (hne : m₁ ≠ m₂)
    (h12 : nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n m₂ ≤
      nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n m₁)
    (hself : nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n m₁ ≤
      nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n n)
    (hr : (1 + nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n n) /
      (1 + nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n m₁) =
      r) :
    nomaSecrecyRate suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n =
      Real.logb 2 r := by
  have hα := ((isValidPowerAlloc_paFromPair_iff a₁ a₂).mpr ha).nonneg
  have hg := isSortedChannelGains_three_two_one.nonneg
  have heve :
      maxEavesdropperRate suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n =
        nomaDataRate suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n m₁ := by
    refine le_antisymm ?_ (le_maxEavesdropperRate _ _ _ _ _ hm₁)
    rw [maxEavesdropperRate_le_iff]
    intro m hm
    rw [nomaDataRate_le_nomaDataRate_iff
      (nomaSINR_nonneg suboptimalDecodingOrder hα hg (by norm_num) (by norm_num) n m)
      (nomaSINR_nonneg suboptimalDecodingOrder hα hg (by norm_num) (by norm_num) n m₁)]
    have hcases : m = m₁ ∨ m = m₂ := by
      fin_cases n <;> fin_cases m₁ <;> fin_cases m₂ <;> fin_cases m <;> simp_all
    rcases hcases with rfl | rfl <;> [exact le_rfl; exact h12]
  have hrate :
      nomaDataRate suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n m₁ ≤
        nomaDataRate suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n n := by
    rw [nomaDataRate_le_nomaDataRate_iff
      (nomaSINR_nonneg suboptimalDecodingOrder hα hg (by norm_num) (by norm_num) n m₁)
      (nomaSINR_nonneg suboptimalDecodingOrder hα hg (by norm_num) (by norm_num) n n)]
    exact hself
  have hpos_nn :
      1 + nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n n ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
      (nomaSINR_nonneg suboptimalDecodingOrder hα hg (by norm_num) (by norm_num) n n))
  have hpos_nm :
      1 + nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 n m₁ ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
      (nomaSINR_nonneg suboptimalDecodingOrder hα hg (by norm_num) (by norm_num) n m₁))
  rw [nomaSecrecyRate_def, heve, max_eq_right (sub_nonneg.mpr hrate), nomaDataRate_def,
    nomaDataRate_def, ← Real.logb_div hpos_nn hpos_nm, hr]

private theorem secrecy_two_eq_zero_of_le {a₁ a₂ : ℝ} (ha : IsValidPA2 a₁ a₂)
    (hle : nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 2 2 ≤
      nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 2 0) :
    nomaSecrecyRate suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 2 = 0 := by
  have hα := ((isValidPowerAlloc_paFromPair_iff a₁ a₂).mpr ha).nonneg
  have hg := isSortedChannelGains_three_two_one.nonneg
  refine nomaSecrecyRate_eq_zero_of_le _ _ _ _ _ (m := 0) (by decide) ?_
  rw [nomaDataRate_le_nomaDataRate_iff
    (nomaSINR_nonneg suboptimalDecodingOrder hα hg (by norm_num) (by norm_num) 2 2)
    (nomaSINR_nonneg suboptimalDecodingOrder hα hg (by norm_num) (by norm_num) 2 0)]
  exact hle

private theorem isValidPA2_p1 : IsValidPA2 (4 / 5) (1 / 10) :=
  (isValidPA2_iff_pos_and_add_lt_one _ _).mpr (by norm_num)

private theorem isValidPA2_p2 : IsValidPA2 (1 / 20) (1 / 2) :=
  (isValidPA2_iff_pos_and_add_lt_one _ _).mpr (by norm_num)

private theorem isValidPA2_pmid : IsValidPA2 (17 / 40) (3 / 10) :=
  (isValidPA2_iff_pos_and_add_lt_one _ _).mpr (by norm_num)

private theorem isValidPA2_q1 : IsValidPA2 (1 / 10) (1 / 10) :=
  (isValidPA2_iff_pos_and_add_lt_one _ _).mpr (by norm_num)

private theorem isValidPA2_q2 : IsValidPA2 (1 / 20) (1 / 10) :=
  (isValidPA2_iff_pos_and_add_lt_one _ _).mpr (by norm_num)

private theorem isValidPA2_qmid : IsValidPA2 (3 / 40) (1 / 10) :=
  (isValidPA2_iff_pos_and_add_lt_one _ _).mpr (by norm_num)

private theorem nomaSecrecyRate_eval_of_eves {a₁ a₂ r₀ r₁ r₂ : ℝ} (ha : IsValidPA2 a₁ a₂)
    {m₂₀ m₂₁ : Fin 3} (hm₂₀ : m₂₀ ≠ 2) (hm₂₁ : m₂₁ ≠ 2) (hne₂ : m₂₀ ≠ m₂₁)
    (h0_le : nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 2 ≤
      nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 1)
    (h0_self : nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 1 ≤
      nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 0)
    (hr₀ : (1 + nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 0) /
      (1 + nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 1) = r₀)
    (h1_le : nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 1 0 ≤
      nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 1 2)
    (h1_self : nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 1 2 ≤
      nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 1 1)
    (hr₁ : (1 + nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 1 1) /
      (1 + nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 1 2) = r₁)
    (h2_le : nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 2 m₂₁ ≤
      nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 2 m₂₀)
    (h2_self : nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 2 m₂₀ ≤
      nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 2 2)
    (hr₂ : (1 + nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 2 2) /
      (1 + nomaSINR suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 2 m₂₀) =
      r₂) :
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 0 =
      Real.logb 2 r₀) ∧
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 1 =
      Real.logb 2 r₁) ∧
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair a₁ a₂) ![3, 2, 1] (1 / 10) 10 2 =
      Real.logb 2 r₂) :=
  ⟨secrecy_at_of_sinr ha (by decide) (by decide) (by decide) h0_le h0_self hr₀,
   secrecy_at_of_sinr ha (by decide) (by decide) (by decide) h1_le h1_self hr₁,
   secrecy_at_of_sinr ha hm₂₀ hm₂₁ hne₂ h2_le h2_self hr₂⟩

private theorem nomaSecrecyRate_at_p1 :
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair (4 / 5) (1 / 10)) ![3, 2, 1]
      (1 / 10) 10 0 = Real.logb 2 (80 / 21)) ∧
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair (4 / 5) (1 / 10)) ![3, 2, 1]
      (1 / 10) 10 1 = Real.logb 2 (24 / 19)) ∧
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair (4 / 5) (1 / 10)) ![3, 2, 1]
      (1 / 10) 10 2 = Real.logb 2 (667 / 627)) := by
  obtain ⟨s00, s01, s02, s10, s11, s12, s20, s21, s22⟩ :=
    nomaSINR_suboptimal_paFromPair isValidPA2_p1
  exact nomaSecrecyRate_eval_of_eves isValidPA2_p1 (m₂₀ := 1) (m₂₁ := 0)
    (by decide) (by decide) (by decide)
    (by rw [s02, s01]; norm_num) (by rw [s01, s00]; norm_num) (by rw [s00, s01]; norm_num)
    (by rw [s10, s12]; norm_num) (by rw [s12, s11]; norm_num) (by rw [s11, s12]; norm_num)
    (by rw [s20, s21]; norm_num) (by rw [s21, s22]; norm_num) (by rw [s22, s21]; norm_num)

private theorem nomaSecrecyRate_at_p2 :
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair (1 / 20) (1 / 2)) ![3, 2, 1]
      (1 / 10) 10 0 = Real.logb 2 (2140 / 1617)) ∧
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair (1 / 20) (1 / 2)) ![3, 2, 1]
      (1 / 10) 10 1 = Real.logb 2 (96 / 31)) ∧
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair (1 / 20) (1 / 2)) ![3, 2, 1]
      (1 / 10) 10 2 = 0) := by
  obtain ⟨s00, s01, s02, s10, s11, s12, s20, s21, s22⟩ :=
    nomaSINR_suboptimal_paFromPair isValidPA2_p2
  refine ⟨?_, ?_, ?_⟩
  · exact secrecy_at_of_sinr isValidPA2_p2 (m₁ := 1) (m₂ := 2) (by decide) (by decide)
      (by decide) (by rw [s02, s01]; norm_num) (by rw [s01, s00]; norm_num)
      (by rw [s00, s01]; norm_num)
  · exact secrecy_at_of_sinr isValidPA2_p2 (m₁ := 0) (m₂ := 2) (by decide) (by decide)
      (by decide) (by rw [s12, s10]; norm_num) (by rw [s10, s11]; norm_num)
      (by rw [s11, s10]; norm_num)
  · exact secrecy_two_eq_zero_of_le isValidPA2_p2 (by rw [s22, s20]; norm_num)

private theorem nomaSecrecyRate_at_pmid :
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair (17 / 40) (3 / 10)) ![3, 2, 1]
      (1 / 10) 10 0 = Real.logb 2 (15475 / 4578)) ∧
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair (17 / 40) (3 / 10)) ![3, 2, 1]
      (1 / 10) 10 1 = Real.logb 2 (167 / 82)) ∧
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair (17 / 40) (3 / 10)) ![3, 2, 1]
      (1 / 10) 10 2 = Real.logb 2 (28103 / 18423)) := by
  obtain ⟨s00, s01, s02, s10, s11, s12, s20, s21, s22⟩ :=
    nomaSINR_suboptimal_paFromPair isValidPA2_pmid
  exact nomaSecrecyRate_eval_of_eves isValidPA2_pmid (m₂₀ := 1) (m₂₁ := 0)
    (by decide) (by decide) (by decide)
    (by rw [s02, s01]; norm_num) (by rw [s01, s00]; norm_num) (by rw [s00, s01]; norm_num)
    (by rw [s10, s12]; norm_num) (by rw [s12, s11]; norm_num) (by rw [s11, s12]; norm_num)
    (by rw [s20, s21]; norm_num) (by rw [s21, s22]; norm_num) (by rw [s22, s21]; norm_num)

private theorem nomaSecrecyRate_at_q1 :
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair (1 / 10) (1 / 10)) ![3, 2, 1]
      (1 / 10) 10 0 = Real.logb 2 (1273 / 777)) ∧
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair (1 / 10) (1 / 10)) ![3, 2, 1]
      (1 / 10) 10 1 = Real.logb 2 (156 / 101)) ∧
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair (1 / 10) (1 / 10)) ![3, 2, 1]
      (1 / 10) 10 2 = Real.logb 2 (989 / 849)) := by
  obtain ⟨s00, s01, s02, s10, s11, s12, s20, s21, s22⟩ :=
    nomaSINR_suboptimal_paFromPair isValidPA2_q1
  exact nomaSecrecyRate_eval_of_eves isValidPA2_q1 (m₂₀ := 0) (m₂₁ := 1)
    (by decide) (by decide) (by decide)
    (by rw [s02, s01]; norm_num) (by rw [s01, s00]; norm_num) (by rw [s00, s01]; norm_num)
    (by rw [s10, s12]; norm_num) (by rw [s12, s11]; norm_num) (by rw [s11, s12]; norm_num)
    (by rw [s21, s20]; norm_num) (by rw [s20, s22]; norm_num) (by rw [s22, s20]; norm_num)

private theorem nomaSecrecyRate_at_q2 :
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair (1 / 20) (1 / 10)) ![3, 2, 1]
      (1 / 10) 10 0 = Real.logb 2 (2140 / 1617)) ∧
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair (1 / 20) (1 / 10)) ![3, 2, 1]
      (1 / 10) 10 1 = Real.logb 2 (48 / 31)) ∧
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair (1 / 20) (1 / 10)) ![3, 2, 1]
      (1 / 10) 10 2 = 0) := by
  obtain ⟨s00, s01, s02, s10, s11, s12, s20, s21, s22⟩ :=
    nomaSINR_suboptimal_paFromPair isValidPA2_q2
  refine ⟨?_, ?_, ?_⟩
  · exact secrecy_at_of_sinr isValidPA2_q2 (m₁ := 1) (m₂ := 2) (by decide) (by decide)
      (by decide) (by rw [s02, s01]; norm_num) (by rw [s01, s00]; norm_num)
      (by rw [s00, s01]; norm_num)
  · exact secrecy_at_of_sinr isValidPA2_q2 (m₁ := 0) (m₂ := 2) (by decide) (by decide)
      (by decide) (by rw [s12, s10]; norm_num) (by rw [s10, s11]; norm_num)
      (by rw [s11, s10]; norm_num)
  · exact secrecy_two_eq_zero_of_le isValidPA2_q2 (by rw [s22, s20]; norm_num)

private theorem nomaSecrecyRate_at_qmid :
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair (3 / 40) (1 / 10)) ![3, 2, 1]
      (1 / 10) 10 0 = Real.logb 2 (3133 / 2114)) ∧
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair (3 / 40) (1 / 10)) ![3, 2, 1]
      (1 / 10) 10 1 = Real.logb 2 (4476 / 2891)) ∧
    (nomaSecrecyRate suboptimalDecodingOrder (paFromPair (3 / 40) (1 / 10)) ![3, 2, 1]
      (1 / 10) 10 2 = Real.logb 2 (26767 / 26602)) := by
  obtain ⟨s00, s01, s02, s10, s11, s12, s20, s21, s22⟩ :=
    nomaSINR_suboptimal_paFromPair isValidPA2_qmid
  exact nomaSecrecyRate_eval_of_eves isValidPA2_qmid (m₂₀ := 0) (m₂₁ := 1)
    (by decide) (by decide) (by decide)
    (by rw [s02, s01]; norm_num) (by rw [s01, s00]; norm_num) (by rw [s00, s01]; norm_num)
    (by rw [s10, s12]; norm_num) (by rw [s12, s11]; norm_num) (by rw [s11, s12]; norm_num)
    (by rw [s21, s20]; norm_num) (by rw [s20, s22]; norm_num) (by rw [s22, s20]; norm_num)

private theorem nomaSecrecyRate_midpoint_gt (n : Fin 3) :
    (1 / 2 : ℝ) * nomaSecrecyRate suboptimalDecodingOrder
        (paFromPair (4 / 5) (1 / 10)) ![3, 2, 1] (1 / 10) 10 n +
      (1 / 2 : ℝ) * nomaSecrecyRate suboptimalDecodingOrder
        (paFromPair (1 / 20) (1 / 2)) ![3, 2, 1] (1 / 10) 10 n <
      nomaSecrecyRate suboptimalDecodingOrder
        (paFromPair (17 / 40) (3 / 10)) ![3, 2, 1] (1 / 10) 10 n := by
  obtain ⟨hp10, hp11, hp12⟩ := nomaSecrecyRate_at_p1
  obtain ⟨hp20, hp21, hp22⟩ := nomaSecrecyRate_at_p2
  obtain ⟨hm0, hm1, hm2⟩ := nomaSecrecyRate_at_pmid
  fin_cases n
  · dsimp only [Fin.zero_eta, Fin.isValue]; rw [hp10, hp20, hm0]
    have hlog : Real.logb 2 ((80 / 21 : ℝ) * (2140 / 1617)) <
        Real.logb 2 ((15475 / 4578 : ℝ) ^ 2) :=
      (Real.logb_lt_logb_iff one_lt_two (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [Real.logb_mul (by norm_num) (by norm_num), Real.logb_pow] at hlog
    push_cast at hlog; linarith
  · dsimp only [Fin.mk_one, Fin.isValue]; rw [hp11, hp21, hm1]
    have hlog : Real.logb 2 ((24 / 19 : ℝ) * (96 / 31)) <
        Real.logb 2 ((167 / 82 : ℝ) ^ 2) :=
      (Real.logb_lt_logb_iff one_lt_two (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [Real.logb_mul (by norm_num) (by norm_num), Real.logb_pow] at hlog
    push_cast at hlog; linarith
  · dsimp only [Fin.reduceFinMk, Fin.isValue]; rw [hp12, hp22, hm2]
    have hlog : Real.logb 2 (667 / 627 : ℝ) < Real.logb 2 ((28103 / 18423 : ℝ) ^ 2) :=
      (Real.logb_lt_logb_iff one_lt_two (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [Real.logb_pow] at hlog
    push_cast at hlog; linarith

/-- For every user $n \in \mathrm{Fin}\ 3$, the individual user secrecy rate $R^{10}_{sn}$ is a
non-convex function of the two-parameter power allocation $(\alpha_1, \alpha_2)$ over the
feasible simplex $\{(\alpha_1, \alpha_2) \mid \mathrm{IsValidPA2}\ \alpha_1\ \alpha_2\}$. -/
theorem not_convexOn_nomaSecrecyRate_user (n : Fin 3) :
    ¬ ConvexOn ℝ {p : ℝ × ℝ | IsValidPA2 p.1 p.2}
      (fun p ↦ nomaSecrecyRate suboptimalDecodingOrder (paFromPair p.1 p.2)
        ![3, 2, 1] (1 / 10) 10 n) := by
  intro hconv
  have hp1 : ((4 / 5 : ℝ), (1 / 10 : ℝ)) ∈ {p : ℝ × ℝ | IsValidPA2 p.1 p.2} := isValidPA2_p1
  have hp2 : ((1 / 20 : ℝ), (1 / 2 : ℝ)) ∈ {p : ℝ × ℝ | IsValidPA2 p.1 p.2} := isValidPA2_p2
  have hle := hconv.2 hp1 hp2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid :
      (1 / 2 : ℝ) • ((4 / 5 : ℝ), (1 / 10 : ℝ)) + (1 / 2 : ℝ) • ((1 / 20 : ℝ), (1 / 2 : ℝ)) =
        ((17 / 40 : ℝ), (3 / 10 : ℝ)) := by
    ext <;> simp <;> norm_num
  rw [hmid, smul_eq_mul, smul_eq_mul] at hle
  dsimp only at hle
  linarith [nomaSecrecyRate_midpoint_gt n]

/-- The system sum secrecy rate $\mathcal{R}^{10}_s$ is a non-convex function of the two-parameter
power allocation $(\alpha_1, \alpha_2)$ over the feasible simplex
$\{(\alpha_1, \alpha_2) \mid \mathrm{IsValidPA2}\ \alpha_1\ \alpha_2\}$. -/
theorem not_convexOn_sumSecrecyRate :
    ¬ ConvexOn ℝ {p : ℝ × ℝ | IsValidPA2 p.1 p.2}
      (fun p ↦ sumSecrecyRate suboptimalDecodingOrder (paFromPair p.1 p.2)
        ![3, 2, 1] (1 / 10) 10) := by
  intro hconv
  have hp1 : ((4 / 5 : ℝ), (1 / 10 : ℝ)) ∈ {p : ℝ × ℝ | IsValidPA2 p.1 p.2} := isValidPA2_p1
  have hp2 : ((1 / 20 : ℝ), (1 / 2 : ℝ)) ∈ {p : ℝ × ℝ | IsValidPA2 p.1 p.2} := isValidPA2_p2
  have hle := hconv.2 hp1 hp2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid :
      (1 / 2 : ℝ) • ((4 / 5 : ℝ), (1 / 10 : ℝ)) + (1 / 2 : ℝ) • ((1 / 20 : ℝ), (1 / 2 : ℝ)) =
        ((17 / 40 : ℝ), (3 / 10 : ℝ)) := by
    ext <;> simp <;> norm_num
  rw [hmid, smul_eq_mul, smul_eq_mul] at hle
  dsimp only at hle
  rw [sumSecrecyRate_eq_add, sumSecrecyRate_eq_add, sumSecrecyRate_eq_add] at hle
  linarith [nomaSecrecyRate_midpoint_gt 0, nomaSecrecyRate_midpoint_gt 1,
    nomaSecrecyRate_midpoint_gt 2]

/-- The weakest user's secrecy rate $R^{10}_{s3}$ is a non-concave function of the two-parameter
power allocation $(\alpha_1, \alpha_2)$ over the feasible simplex
$\{(\alpha_1, \alpha_2) \mid \mathrm{IsValidPA2}\ \alpha_1\ \alpha_2\}$. -/
theorem not_concaveOn_nomaSecrecyRate_two :
    ¬ ConcaveOn ℝ {p : ℝ × ℝ | IsValidPA2 p.1 p.2}
      (fun p ↦ nomaSecrecyRate suboptimalDecodingOrder (paFromPair p.1 p.2)
        ![3, 2, 1] (1 / 10) 10 2) := by
  intro hconc
  have hq1 : ((1 / 10 : ℝ), (1 / 10 : ℝ)) ∈ {p : ℝ × ℝ | IsValidPA2 p.1 p.2} := isValidPA2_q1
  have hq2 : ((1 / 20 : ℝ), (1 / 10 : ℝ)) ∈ {p : ℝ × ℝ | IsValidPA2 p.1 p.2} := isValidPA2_q2
  have hle := hconc.2 hq1 hq2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid :
      (1 / 2 : ℝ) • ((1 / 10 : ℝ), (1 / 10 : ℝ)) + (1 / 2 : ℝ) • ((1 / 20 : ℝ), (1 / 10 : ℝ)) =
        ((3 / 40 : ℝ), (1 / 10 : ℝ)) := by
    ext <;> simp <;> norm_num
  obtain ⟨_, _, hq12⟩ := nomaSecrecyRate_at_q1
  obtain ⟨_, _, hq22⟩ := nomaSecrecyRate_at_q2
  obtain ⟨_, _, hqm2⟩ := nomaSecrecyRate_at_qmid
  rw [hmid, smul_eq_mul, smul_eq_mul] at hle
  dsimp only at hle
  rw [hq12, hq22, hqm2] at hle
  have hlog : Real.logb 2 ((26767 / 26602 : ℝ) ^ 2) < Real.logb 2 (989 / 849 : ℝ) :=
    (Real.logb_lt_logb_iff one_lt_two (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [Real.logb_pow] at hlog
  push_cast at hlog
  linarith

/-- The system sum secrecy rate $\mathcal{R}^{10}_s$ is a non-concave function of the
two-parameter power allocation $(\alpha_1, \alpha_2)$ over the feasible simplex
$\{(\alpha_1, \alpha_2) \mid \mathrm{IsValidPA2}\ \alpha_1\ \alpha_2\}$. -/
theorem not_concaveOn_sumSecrecyRate :
    ¬ ConcaveOn ℝ {p : ℝ × ℝ | IsValidPA2 p.1 p.2}
      (fun p ↦ sumSecrecyRate suboptimalDecodingOrder (paFromPair p.1 p.2)
        ![3, 2, 1] (1 / 10) 10) := by
  intro hconc
  have hq1 : ((1 / 10 : ℝ), (1 / 10 : ℝ)) ∈ {p : ℝ × ℝ | IsValidPA2 p.1 p.2} := isValidPA2_q1
  have hq2 : ((1 / 20 : ℝ), (1 / 10 : ℝ)) ∈ {p : ℝ × ℝ | IsValidPA2 p.1 p.2} := isValidPA2_q2
  have hle := hconc.2 hq1 hq2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid :
      (1 / 2 : ℝ) • ((1 / 10 : ℝ), (1 / 10 : ℝ)) + (1 / 2 : ℝ) • ((1 / 20 : ℝ), (1 / 10 : ℝ)) =
        ((3 / 40 : ℝ), (1 / 10 : ℝ)) := by
    ext <;> simp <;> norm_num
  obtain ⟨hq10, hq11, hq12⟩ := nomaSecrecyRate_at_q1
  obtain ⟨hq20, hq21, hq22⟩ := nomaSecrecyRate_at_q2
  obtain ⟨hqm0, hqm1, hqm2⟩ := nomaSecrecyRate_at_qmid
  rw [hmid, smul_eq_mul, smul_eq_mul] at hle
  dsimp only at hle
  rw [sumSecrecyRate_eq_add, sumSecrecyRate_eq_add, sumSecrecyRate_eq_add,
    hq10, hq11, hq12, hq20, hq21, hq22, hqm0, hqm1, hqm2] at hle
  have hlog :
      Real.logb 2 (((3133 / 2114 : ℝ) * (4476 / 2891) * (26767 / 26602)) ^ 2) <
        Real.logb 2 (((1273 / 777 : ℝ) * (156 / 101) * (989 / 849)) *
          ((2140 / 1617 : ℝ) * (48 / 31))) :=
    (Real.logb_lt_logb_iff one_lt_two (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [Real.logb_pow, Real.logb_mul (by norm_num) (by norm_num),
    Real.logb_mul (by norm_num) (by norm_num), Real.logb_mul (by norm_num) (by norm_num),
    Real.logb_mul (by norm_num) (by norm_num), Real.logb_mul (by norm_num) (by norm_num),
    Real.logb_mul (by norm_num) (by norm_num)] at hlog
  push_cast at hlog
  linarith

end Papers.arxiv_2103_16503

end
