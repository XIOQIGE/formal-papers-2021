module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sapna Thapar, Deepak Mishra, and Ravikant Saini, "Decoding Orders for Securing Untrusted NOMA",
arXiv:2103.16478 (v1), https://arxiv.org/abs/2103.16478, published in IEEE Networking Letters,
Vol. 3, Issue 1, pp. 27-30 (January 2021), https://doi.org/10.1109/LNET.2021.3051757. Original
paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2103_16478.Defs

/-!
# Decoding Orders for Securing Untrusted NOMA: Section 3 (`arXiv:2103.16478v1`)

Formalization of Section 3 of Sapna Thapar, Deepak Mishra, and Ravikant Saini,
*Decoding Orders for Securing Untrusted NOMA* (`arXiv:2103.16478v1`, `Letter_Round3.tex`),
covering the total count of decoding orders, security analysis of conventional NOMA, the corrected
SINR comparison criterion, the repaired feasibility characterization for securing weaker users,
unconditional security of stronger users under suitable power allocation, and exact counts of secure
decoding orders for `N = 2, 3, 4`.

## Main declarations

- **Total decoding orders (Section 3.1)**:
  `Papers.arxiv_2103_16478.card_decodingOrder`,
  `Papers.arxiv_2103_16478.card_columnInjectiveMatrix`,
  `Papers.arxiv_2103_16478.card_columnBijectiveMatrix`.
- **Conventional NOMA analysis (Section 3.2)**:
  `Papers.arxiv_2103_16478.sinr_conventionalOrder`,
  `Papers.arxiv_2103_16478.DownlinkNoma.sinr_conventionalOrder`,
  `Papers.arxiv_2103_16478.sinr_conventionalOrder_le_of_lt`,
  `Papers.arxiv_2103_16478.sinr_conventionalOrder_lt_of_lt`,
  `Papers.arxiv_2103_16478.dataRate_conventionalOrder_le_of_lt`,
  `Papers.arxiv_2103_16478.secrecyRate_conventionalOrder_eq_zero_of_lt`,
  `Papers.arxiv_2103_16478.secrecyRate_conventionalOrder_eq_zero_of_pos`,
  `Papers.arxiv_2103_16478.IsPhysicalNoma.secrecyRate_conventionalOrder_eq_zero_of_pos`,
  `Papers.arxiv_2103_16478.sinr_conventionalOrder_lt_of_gt`,
  `Papers.arxiv_2103_16478.dataRate_conventionalOrder_lt_of_gt`,
  `Papers.arxiv_2103_16478.IsPhysicalNoma.sinr_conventionalOrder_lt_of_gt`,
  `Papers.arxiv_2103_16478.IsPhysicalNoma.dataRate_conventionalOrder_lt_of_gt`,
  `Papers.arxiv_2103_16478.secrecyRate_conventionalOrder_zero_pos`,
  `Papers.arxiv_2103_16478.secrecyRate_conventionalOrder_pos_iff`,
  `Papers.arxiv_2103_16478.IsPhysicalNoma.secrecyRate_conventionalOrder_pos_iff`.
- **Proposed secure decoding order criterion and power-allocation feasibility (Section 3.3)**:
  `Papers.arxiv_2103_16478.sinr_lt_sinr_iff_interferenceFactor`,
  `Papers.arxiv_2103_16478.sinr_lt_sinr_iff_ratio`,
  `Papers.arxiv_2103_16478.exists_pa_sinr_lt_self_iff`,
  `Papers.arxiv_2103_16478.exists_pa_dataRate_lt_self_iff`,
  `Papers.arxiv_2103_16478.exists_isPhysicalNoma_sinr_lt_self_of_lt`,
  `Papers.arxiv_2103_16478.exists_isPhysicalNoma_sinr_lt_self_iff`,
  `Papers.arxiv_2103_16478.exists_isPhysicalNoma_sinr_lt_self_sampleThreeUserNoma`,
  `Papers.arxiv_2103_16478.not_exists_pa_sinr_lt_self_of_ge`,
  `Papers.arxiv_2103_16478.infeasibleTwoUserNoma`,
  `Papers.arxiv_2103_16478.secureTwoUserOrder`,
  `Papers.arxiv_2103_16478.not_exists_isPhysicalNoma_sinr_lt_self_two`,
  `Papers.arxiv_2103_16478.exists_pa_sinr_lt_self_of_gt`,
  `Papers.arxiv_2103_16478.exists_pa_dataRate_lt_self_of_gt`,
  `Papers.arxiv_2103_16478.exists_isPhysicalNoma_sinr_lt_self_of_gt`,
  `Papers.arxiv_2103_16478.sinr_lt_self_of_gt_of_interferenceFactor_le`,
  `Papers.arxiv_2103_16478.sinr_lt_self_of_gt_of_decodedAfter_subset`,
  `Papers.arxiv_2103_16478.sinr_lt_self_of_gt_of_isLastStage`,
  `Papers.arxiv_2103_16478.not_isSecureDecodingOrder_conventionalOrder`,
  `Papers.arxiv_2103_16478.secureDecodingOrderSet_ssubset_univ`.
- **Exact counts of secure decoding orders (Section 3.3, Remark 2)**:
  `Papers.arxiv_2103_16478.colSecureSet`, `Papers.arxiv_2103_16478.insertNat`,
  `Papers.arxiv_2103_16478.sortNat`, `Papers.arxiv_2103_16478.colSecureCount`,
  `Papers.arxiv_2103_16478.card_colSecureSet`,
  `Papers.arxiv_2103_16478.card_secureDecodingOrderSet_eq_sum`,
  `Papers.arxiv_2103_16478.card_secureDecodingOrderSet_two`,
  `Papers.arxiv_2103_16478.card_secureDecodingOrderSet_three`,
  `Papers.arxiv_2103_16478.card_secureDecodingOrderSet_four`.

## Source correspondence

All references are to `Letter_Round3.tex` (`arXiv:2103.16478v1`):
- Section 3.1 (``, Proposition ``):
  `card_decodingOrder`, `card_columnInjectiveMatrix`, `card_columnBijectiveMatrix`.
- Section 3.2 (Eq. (4), Lemma ``, Corollary ``, Remark 1):
  `sinr_conventionalOrder`, `sinr_conventionalOrder_le_of_lt`,
  `secrecyRate_conventionalOrder_eq_zero_of_pos`, `sinr_conventionalOrder_lt_of_gt`,
  `secrecyRate_conventionalOrder_pos_iff`.
- Section 3.3 (Eq. (5) ``, Theorem ``, Corollary ``,
  Remark ``):
  `sinr_lt_sinr_iff_interferenceFactor`, `sinr_lt_sinr_iff_ratio`,
  `exists_pa_sinr_lt_self_iff`, `exists_pa_dataRate_lt_self_iff`,
  `exists_isPhysicalNoma_sinr_lt_self_of_lt`, `exists_pa_sinr_lt_self_of_gt`,
  `sinr_lt_self_of_gt_of_decodedAfter_subset`,
  `card_secureDecodingOrderSet_two`, `card_secureDecodingOrderSet_three`,
  `card_secureDecodingOrderSet_four`.

  Note: for Corollary ``, a suitable positive normalized power allocation securing `n < m`
  always exists for every decoding order (`exists_pa_sinr_lt_self_of_gt`), while arbitrary orders
  can require a PA constraint whenever `decodedAfter (D n) n ⊈ decodedAfter (D m) n`; every
  positive power allocation suffices under `IsLastStageDecodingOrder`
  (`sinr_lt_self_of_gt_of_isLastStage`).

## Formalization Notes

- **Section 3.3, Eq. (5) (``)**: In `Letter_Round3.tex` (`arXiv:2103.16478v1`),
  Eq. (5) omits the channel power gains `|h_m|^2` and `|h_n|^2` multiplying the interference terms
  in the numerator and denominator of the left-hand side. The exact equivalence for
  `\gamma^o_{nn} > \gamma^o_{nm}` is proved in `sinr_lt_sinr_iff_ratio` and
  `sinr_lt_sinr_iff_interferenceFactor`.
- **Section 3.3, Theorem 1 (``)**: Under `m < n`, `(D m).symm n < (D n).symm n`,
  `StrictAnti g`, `0 < g n`, `0 ≤ ζ ≤ 1`, and `0 < ρₜ`, a positive normalized power allocation
  satisfying `sinr g α ζ ρₜ D n m < sinr g α ζ ρₜ D n n` exists if and only if
  `1 / (ρₜ * g n) - 1 / (ρₜ * g m) < 1 - ζ` (`exists_pa_sinr_lt_self_iff`). When `ζ = 1` or when
  `1 - ζ ≤ 1 / (ρₜ * g n) - 1 / (ρₜ * g m)`, no positive normalized power allocation satisfies this
  inequality, as formalized by `not_exists_pa_sinr_lt_self_of_ge` and the concrete two-user
  `IsPhysicalNoma` counterexample `not_exists_isPhysicalNoma_sinr_lt_self_two`.
-/

@[expose] public section

namespace Papers.arxiv_2103_16478

open scoped BigOperators

/-! ### Total Number of Decoding Orders -/

section TotalDecodingOrders

/-- The total number of `N`-user decoding orders equals `(N!) ^ N`. -/
theorem card_decodingOrder (N : ℕ) :
    Fintype.card (DecodingOrder N) = (Nat.factorial N) ^ N := by
  rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]

/-- The total number of `N × N` matrices over `Fin N` with injective columns equals
`(N!) ^ N`. -/
theorem card_columnInjectiveMatrix (N : ℕ) :
    Fintype.card
      {M : Matrix (Fin N) (Fin N) (Fin N) // ∀ m, Function.Injective (fun k ↦ M k m)} =
      (Nat.factorial N) ^ N := by
  rw [← Fintype.card_congr (decodingOrderEquivColInjectiveMatrix N), card_decodingOrder]

/-- The total number of `N × N` matrices over `Fin N` with bijective columns equals
`(N!) ^ N`. -/
theorem card_columnBijectiveMatrix (N : ℕ) :
    Fintype.card
      {M : Matrix (Fin N) (Fin N) (Fin N) // ∀ m, Function.Bijective (fun k ↦ M k m)} =
      (Nat.factorial N) ^ N := by
  rw [← Fintype.card_congr (decodingOrderEquivColBijectiveMatrix N), card_decodingOrder]

end TotalDecodingOrders

/-! ### Conventional NOMA in the Untrusted Scenario -/

section ConventionalNoma

/-- Explicit SINR expression when user `m` decodes user `n` under `conventionalOrder N`. -/
theorem sinr_conventionalOrder {N : ℕ} (g α : Fin N → ℝ) (ζ ρₜ : ℝ) (n m : Fin N) :
    sinr g α ζ ρₜ (conventionalOrder N) n m =
      (α n * g m) /
        ((ζ * (∑ i ∈ Finset.Ioi n, α i) + ∑ j ∈ Finset.Iio n, α j) * g m + 1 / ρₜ) := by
  rw [sinr_def, conventionalOrder_apply, interferenceFactor_def, decodedBefore_revPerm,
    decodedAfter_revPerm]

/-- Explicit SINR expression in a `DownlinkNoma` configuration under `conventionalOrder N`. -/
theorem DownlinkNoma.sinr_conventionalOrder {N : ℕ} (C : DownlinkNoma N) (n m : Fin N) :
    C.sinr (conventionalOrder N) n m =
      (C.powerAlloc n * C.gainSq m) /
        ((C.sicFactor * (∑ i ∈ Finset.Ioi n, C.powerAlloc i) +
            ∑ j ∈ Finset.Iio n, C.powerAlloc j) * C.gainSq m + 1 / C.snr) := by
  rw [DownlinkNoma.sinr_def, Papers.arxiv_2103_16478.sinr_conventionalOrder]

private lemma sinr_le_sinr_of_same_interference {I a x y r : ℝ} (hI : 0 ≤ I) (ha : 0 ≤ a)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hr : 0 < r) :
    (a * x) / (I * x + 1 / r) ≤ (a * y) / (I * y + 1 / r) := by
  have hy : 0 ≤ y := hx.trans hxy
  have hdenx : 0 < I * x + 1 / r := add_pos_of_nonneg_of_pos (mul_nonneg hI hx) (one_div_pos.mpr hr)
  have hdeny : 0 < I * y + 1 / r := add_pos_of_nonneg_of_pos (mul_nonneg hI hy) (one_div_pos.mpr hr)
  rw [div_le_div_iff₀ hdenx hdeny]
  have hrpos : 0 < 1 / r := one_div_pos.mpr hr
  nlinarith [mul_nonneg ha (mul_nonneg hrpos.le (sub_nonneg.mpr hxy))]

private lemma sinr_lt_sinr_of_same_interference {I a x y r : ℝ} (hI : 0 ≤ I) (ha : 0 < a)
    (hx : 0 ≤ x) (hxy : x < y) (hr : 0 < r) :
    (a * x) / (I * x + 1 / r) < (a * y) / (I * y + 1 / r) := by
  have hy : 0 ≤ y := hx.trans hxy.le
  have hdenx : 0 < I * x + 1 / r := add_pos_of_nonneg_of_pos (mul_nonneg hI hx) (one_div_pos.mpr hr)
  have hdeny : 0 < I * y + 1 / r := add_pos_of_nonneg_of_pos (mul_nonneg hI hy) (one_div_pos.mpr hr)
  rw [div_lt_div_iff₀ hdenx hdeny]
  have hrpos : 0 < 1 / r := one_div_pos.mpr hr
  nlinarith [mul_pos ha (mul_pos hrpos (sub_pos.mpr hxy))]

/-- Under `conventionalOrder N`, a weaker user `n` achieves at most as high an SINR for its own
signal as any stronger user `m < n`. -/
theorem sinr_conventionalOrder_le_of_lt {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ} {m n : Fin N}
    (hmn : m < n) (hg : Antitone g) (hg0 : ∀ k, 0 ≤ g k) (hα : ∀ k, 0 ≤ α k) (hζ : 0 ≤ ζ)
    (hρ : 0 < ρₜ) :
    sinr g α ζ ρₜ (conventionalOrder N) n n ≤ sinr g α ζ ρₜ (conventionalOrder N) n m := by
  rw [sinr_def, sinr_def, conventionalOrder_apply]
  exact sinr_le_sinr_of_same_interference (interferenceFactor_nonneg hα hζ Fin.revPerm n)
    (hα n) (hg0 n) (hg hmn.le) hρ

/-- Under `conventionalOrder N` with strictly positive power allocation `α n` and strictly
decreasing channel gains, a weaker user `n` achieves strictly lower SINR for its own signal than
any stronger user `m < n`. -/
theorem sinr_conventionalOrder_lt_of_lt {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ} {m n : Fin N}
    (hmn : m < n) (hg : StrictAnti g) (hg0 : ∀ k, 0 ≤ g k) (hα : ∀ k, 0 ≤ α k)
    (hαn : 0 < α n) (hζ : 0 ≤ ζ) (hρ : 0 < ρₜ) :
    sinr g α ζ ρₜ (conventionalOrder N) n n < sinr g α ζ ρₜ (conventionalOrder N) n m := by
  rw [sinr_def, sinr_def, conventionalOrder_apply]
  exact sinr_lt_sinr_of_same_interference (interferenceFactor_nonneg hα hζ Fin.revPerm n)
    hαn (hg0 n) (hg hmn) hρ

/-- Under `conventionalOrder N`, a weaker user `n` achieves at most as high a data rate for its own
signal as any stronger user `m < n`. -/
theorem dataRate_conventionalOrder_le_of_lt {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ} {m n : Fin N}
    (hmn : m < n) (hg : Antitone g) (hg0 : ∀ k, 0 ≤ g k) (hα : ∀ k, 0 ≤ α k) (hζ : 0 ≤ ζ)
    (hρ : 0 < ρₜ) :
    dataRate g α ζ ρₜ (conventionalOrder N) n n ≤
      dataRate g α ζ ρₜ (conventionalOrder N) n m := by
  rw [dataRate_le_dataRate_iff (sinr_nonneg hg0 hα hζ hρ.le _ _ _)
    (sinr_nonneg hg0 hα hζ hρ.le _ _ _)]
  exact sinr_conventionalOrder_le_of_lt hmn hg hg0 hα hζ hρ

/-- Under `conventionalOrder N`, whenever there exists a stronger user `m < n`, user `n` has
zero secrecy rate. -/
theorem secrecyRate_conventionalOrder_eq_zero_of_lt {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ}
    {m n : Fin N} (hmn : m < n) (hg : Antitone g) (hg0 : ∀ k, 0 ≤ g k) (hα : ∀ k, 0 ≤ α k)
    (hζ : 0 ≤ ζ) (hρ : 0 < ρₜ) :
    secrecyRate g α ζ ρₜ (conventionalOrder N) n = 0 := by
  have hN : 2 ≤ N := by
    have hm := m.isLt
    have hn := n.isLt
    have hlt : m.1 < n.1 := hmn
    omega
  rw [secrecyRate_eq_zero_iff hN]
  exact ⟨m, hmn.ne, dataRate_conventionalOrder_le_of_lt hmn hg hg0 hα hζ hρ⟩

/-- Under `conventionalOrder N`, every user `n` other than the strongest user (`0 < n.1`) has
zero secrecy rate. -/
theorem secrecyRate_conventionalOrder_eq_zero_of_pos {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ}
    {n : Fin N} (hn : 0 < n.1) (hg : Antitone g) (hg0 : ∀ k, 0 ≤ g k) (hα : ∀ k, 0 ≤ α k)
    (hζ : 0 ≤ ζ) (hρ : 0 < ρₜ) :
    secrecyRate g α ζ ρₜ (conventionalOrder N) n = 0 :=
  secrecyRate_conventionalOrder_eq_zero_of_lt (m := ⟨0, lt_trans hn n.isLt⟩)
    (Fin.mk_lt_mk.mpr hn) hg hg0 hα hζ hρ

/-- In a physical `DownlinkNoma` configuration under `conventionalOrder N`, every non-strongest
user (`0 < n.1`) has zero secrecy rate. -/
theorem IsPhysicalNoma.secrecyRate_conventionalOrder_eq_zero_of_pos {N : ℕ} (C : DownlinkNoma N)
    [IsPhysicalNoma C] {n : Fin N} (hn : 0 < n.1) :
    C.secrecyRate (conventionalOrder N) n = 0 := by
  rw [DownlinkNoma.secrecyRate_def]
  exact Papers.arxiv_2103_16478.secrecyRate_conventionalOrder_eq_zero_of_pos hn
    (IsPhysicalNoma.gainSq_strictAnti C).antitone (fun k ↦ (IsPhysicalNoma.gainSq_pos C k).le)
    (IsPhysicalNoma.powerAlloc_nonneg C) IsPhysicalNoma.sicFactor_nonneg
    (IsPhysicalNoma.snr_pos C)

/-- Under `conventionalOrder N`, a stronger user `n` always achieves strictly higher SINR for its
own signal than any weaker user `m > n`. -/
theorem sinr_conventionalOrder_lt_of_gt {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ} {n m : Fin N}
    (hnm : n < m) (hg : StrictAnti g) (hg0 : ∀ k, 0 ≤ g k) (hα : ∀ k, 0 ≤ α k)
    (hαn : 0 < α n) (hζ : 0 ≤ ζ) (hρ : 0 < ρₜ) :
    sinr g α ζ ρₜ (conventionalOrder N) n m < sinr g α ζ ρₜ (conventionalOrder N) n n := by
  rw [sinr_def, sinr_def, conventionalOrder_apply]
  exact sinr_lt_sinr_of_same_interference (interferenceFactor_nonneg hα hζ Fin.revPerm n)
    hαn (hg0 m) (hg hnm) hρ

/-- Under `conventionalOrder N`, a stronger user `n` always achieves strictly higher data rate for
its own signal than any weaker user `m > n`. -/
theorem dataRate_conventionalOrder_lt_of_gt {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ} {n m : Fin N}
    (hnm : n < m) (hg : StrictAnti g) (hg0 : ∀ k, 0 ≤ g k) (hα : ∀ k, 0 ≤ α k)
    (hαn : 0 < α n) (hζ : 0 ≤ ζ) (hρ : 0 < ρₜ) :
    dataRate g α ζ ρₜ (conventionalOrder N) n m <
      dataRate g α ζ ρₜ (conventionalOrder N) n n := by
  rw [dataRate_lt_dataRate_iff (sinr_nonneg hg0 hα hζ hρ.le _ _ _)
    (sinr_nonneg hg0 hα hζ hρ.le _ _ _)]
  exact sinr_conventionalOrder_lt_of_gt hnm hg hg0 hα hαn hζ hρ

/-- In a physical `DownlinkNoma` configuration under `conventionalOrder N`, every stronger user
`n` achieves strictly higher SINR for its own signal than any weaker user `m > n`. -/
theorem IsPhysicalNoma.sinr_conventionalOrder_lt_of_gt {N : ℕ} (C : DownlinkNoma N)
    [IsPhysicalNoma C] {n m : Fin N} (hnm : n < m) :
    C.sinr (conventionalOrder N) n m < C.sinr (conventionalOrder N) n n := by
  rw [DownlinkNoma.sinr_def, DownlinkNoma.sinr_def]
  exact Papers.arxiv_2103_16478.sinr_conventionalOrder_lt_of_gt hnm
    (IsPhysicalNoma.gainSq_strictAnti C) (fun k ↦ (IsPhysicalNoma.gainSq_pos C k).le)
    (IsPhysicalNoma.powerAlloc_nonneg C) (IsPhysicalNoma.powerAlloc_pos n)
    IsPhysicalNoma.sicFactor_nonneg (IsPhysicalNoma.snr_pos C)

/-- In a physical `DownlinkNoma` configuration under `conventionalOrder N`, every stronger user
`n` achieves strictly higher data rate for its own signal than any weaker user `m > n`. -/
theorem IsPhysicalNoma.dataRate_conventionalOrder_lt_of_gt {N : ℕ} (C : DownlinkNoma N)
    [IsPhysicalNoma C] {n m : Fin N} (hnm : n < m) :
    C.dataRate (conventionalOrder N) n m < C.dataRate (conventionalOrder N) n n := by
  rw [DownlinkNoma.dataRate_def, DownlinkNoma.dataRate_def]
  exact Papers.arxiv_2103_16478.dataRate_conventionalOrder_lt_of_gt hnm
    (IsPhysicalNoma.gainSq_strictAnti C) (fun k ↦ (IsPhysicalNoma.gainSq_pos C k).le)
    (IsPhysicalNoma.powerAlloc_nonneg C) (IsPhysicalNoma.powerAlloc_pos n)
    IsPhysicalNoma.sicFactor_nonneg (IsPhysicalNoma.snr_pos C)

/-- For `2 ≤ N`, the strongest user (`0`) achieves a strictly positive secrecy rate under
`conventionalOrder N`. -/
theorem secrecyRate_conventionalOrder_zero_pos {N : ℕ} (hN : 2 ≤ N) {g α : Fin N → ℝ}
    {ζ ρₜ : ℝ} (hg : StrictAnti g) (hg0 : ∀ k, 0 ≤ g k) (hα : ∀ k, 0 ≤ α k)
    (hα0 : 0 < α ⟨0, by omega⟩) (hζ : 0 ≤ ζ) (hρ : 0 < ρₜ) :
    0 < secrecyRate g α ζ ρₜ (conventionalOrder N) ⟨0, by omega⟩ := by
  rw [secrecyRate_pos_iff_forall_sinr_lt hN (fun m ↦ sinr_nonneg hg0 hα hζ hρ.le _ _ _)]
  intro m hm
  have hlt : (⟨0, by omega⟩ : Fin N) < m := by
    rw [Fin.lt_def]
    exact Nat.pos_of_ne_zero (fun h0 ↦ hm (Fin.ext h0))
  exact sinr_conventionalOrder_lt_of_gt hlt hg hg0 hα hα0 hζ hρ

/-- For `2 ≤ N`, under `conventionalOrder N`, a user `n` achieves positive secrecy rate if and
only if it is the strongest user (`n.1 = 0`). -/
theorem secrecyRate_conventionalOrder_pos_iff {N : ℕ} (hN : 2 ≤ N) {g α : Fin N → ℝ}
    {ζ ρₜ : ℝ} (hg : StrictAnti g) (hg0 : ∀ k, 0 ≤ g k) (hα : ∀ k, 0 ≤ α k)
    (hα0 : 0 < α ⟨0, by omega⟩) (hζ : 0 ≤ ζ) (hρ : 0 < ρₜ) (n : Fin N) :
    0 < secrecyRate g α ζ ρₜ (conventionalOrder N) n ↔ n.1 = 0 := by
  constructor
  · intro hpos
    by_contra hne
    have hn : 0 < n.1 := Nat.pos_of_ne_zero hne
    have hzero := secrecyRate_conventionalOrder_eq_zero_of_pos hn hg.antitone hg0 hα hζ hρ
    linarith
  · intro hn0
    have hEq : n = ⟨0, by omega⟩ := Fin.ext hn0
    rw [hEq]
    exact secrecyRate_conventionalOrder_zero_pos hN hg hg0 hα hα0 hζ hρ

/-- In a physical `DownlinkNoma` configuration with `2 ≤ N`, a user `n` achieves positive secrecy
rate under `conventionalOrder N` if and only if `n.1 = 0`. -/
theorem IsPhysicalNoma.secrecyRate_conventionalOrder_pos_iff {N : ℕ} (hN : 2 ≤ N)
    (C : DownlinkNoma N) [IsPhysicalNoma C] (n : Fin N) :
    0 < C.secrecyRate (conventionalOrder N) n ↔ n.1 = 0 := by
  rw [DownlinkNoma.secrecyRate_def]
  exact Papers.arxiv_2103_16478.secrecyRate_conventionalOrder_pos_iff hN
    (IsPhysicalNoma.gainSq_strictAnti C) (fun k ↦ (IsPhysicalNoma.gainSq_pos C k).le)
    (IsPhysicalNoma.powerAlloc_nonneg C) (IsPhysicalNoma.powerAlloc_pos ⟨0, by omega⟩)
    IsPhysicalNoma.sicFactor_nonneg (IsPhysicalNoma.snr_pos C) n

end ConventionalNoma

/-! ### SINR Secrecy Criterion and Power-Allocation Feasibility -/

section SecureDecodingStrategy

private lemma interferenceFactor_eq_sic_sum_add {N : ℕ} (α : Fin N → ℝ) (ζ : ℝ)
    (d : Equiv.Perm (Fin N)) (n : Fin N) :
    interferenceFactor α ζ d n =
      ζ * (∑ i ∈ Finset.univ.erase n, α i) + (1 - ζ) * (∑ j ∈ decodedAfter d n, α j) := by
  rw [interferenceFactor_def]
  have hunion :
      ∑ i ∈ Finset.univ.erase n, α i =
        (∑ i ∈ decodedBefore d n, α i) + ∑ j ∈ decodedAfter d n, α j := by
    rw [← decodedBefore_union_decodedAfter d n,
      Finset.sum_union (disjoint_decodedBefore_decodedAfter d n)]
  rw [hunion]
  ring

/-- Corrected SINR comparison criterion: user `n` achieves strictly higher SINR for its own
signal than user `m` if and only if its normalized interference-plus-noise term is strictly
smaller. -/
theorem sinr_lt_sinr_iff_interferenceFactor {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ}
    {D : DecodingOrder N} {n m : Fin N} (hgm : 0 < g m) (hgn : 0 < g n) (hα : ∀ k, 0 ≤ α k)
    (hαn : 0 < α n) (hζ : 0 ≤ ζ) (hρ : 0 < ρₜ) :
    sinr g α ζ ρₜ D n m < sinr g α ζ ρₜ D n n ↔
      interferenceFactor α ζ (D n) n + 1 / (ρₜ * g n) <
        interferenceFactor α ζ (D m) n + 1 / (ρₜ * g m) := by
  have hIm : 0 ≤ interferenceFactor α ζ (D m) n := interferenceFactor_nonneg hα hζ (D m) n
  have hIn : 0 ≤ interferenceFactor α ζ (D n) n := interferenceFactor_nonneg hα hζ (D n) n
  have hdenm : 0 < interferenceFactor α ζ (D m) n * g m + 1 / ρₜ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hIm hgm.le) (one_div_pos.mpr hρ)
  have hdenn : 0 < interferenceFactor α ζ (D n) n * g n + 1 / ρₜ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hIn hgn.le) (one_div_pos.mpr hρ)
  rw [sinr_def, sinr_def, div_lt_div_iff₀ hdenm hdenn]
  have hscale :
      α n * g m * (interferenceFactor α ζ (D n) n * g n + 1 / ρₜ) <
        α n * g n * (interferenceFactor α ζ (D m) n * g m + 1 / ρₜ) ↔
      (α n * g m * g n) * (interferenceFactor α ζ (D n) n + 1 / (ρₜ * g n)) <
        (α n * g m * g n) * (interferenceFactor α ζ (D m) n + 1 / (ρₜ * g m)) := by
    have hlhs :
        α n * g m * (interferenceFactor α ζ (D n) n * g n + 1 / ρₜ) =
          (α n * g m * g n) * (interferenceFactor α ζ (D n) n + 1 / (ρₜ * g n)) := by
      field_simp [hgm.ne', hgn.ne', hρ.ne']
    have hrhs :
        α n * g n * (interferenceFactor α ζ (D m) n * g m + 1 / ρₜ) =
          (α n * g m * g n) * (interferenceFactor α ζ (D m) n + 1 / (ρₜ * g m)) := by
      field_simp [hgm.ne', hgn.ne', hρ.ne']
    rw [hlhs, hrhs]
  rw [hscale, mul_lt_mul_iff_right₀ (mul_pos (mul_pos hαn hgm) hgn)]

/-- Corrected ratio form of the SINR comparison criterion: user `n` achieves strictly higher SINR
for its own signal than user `m` if and only if the ratio of total interference-plus-noise terms
exceeds `g m / g n`. -/
theorem sinr_lt_sinr_iff_ratio {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ} {D : DecodingOrder N}
    {n m : Fin N} (hgm : 0 < g m) (hgn : 0 < g n) (hα : ∀ k, 0 ≤ α k) (hαn : 0 < α n)
    (hζ : 0 ≤ ζ) (hρ : 0 < ρₜ) :
    sinr g α ζ ρₜ D n m < sinr g α ζ ρₜ D n n ↔
      g m / g n <
        (interferenceFactor α ζ (D m) n * g m + 1 / ρₜ) /
          (interferenceFactor α ζ (D n) n * g n + 1 / ρₜ) := by
  have hIm : 0 ≤ interferenceFactor α ζ (D m) n := interferenceFactor_nonneg hα hζ (D m) n
  have hIn : 0 ≤ interferenceFactor α ζ (D n) n := interferenceFactor_nonneg hα hζ (D n) n
  have hdenm : 0 < interferenceFactor α ζ (D m) n * g m + 1 / ρₜ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hIm hgm.le) (one_div_pos.mpr hρ)
  have hdenn : 0 < interferenceFactor α ζ (D n) n * g n + 1 / ρₜ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hIn hgn.le) (one_div_pos.mpr hρ)
  rw [sinr_def, sinr_def, div_lt_div_iff₀ hdenm hdenn, div_lt_div_iff₀ hgn hdenn]
  have hlhs :
      α n * g m * (interferenceFactor α ζ (D n) n * g n + 1 / ρₜ) =
        α n * (g m * (interferenceFactor α ζ (D n) n * g n + 1 / ρₜ)) := by
    ring
  have hrhs :
      α n * g n * (interferenceFactor α ζ (D m) n * g m + 1 / ρₜ) =
        α n * ((interferenceFactor α ζ (D m) n * g m + 1 / ρₜ) * g n) := by
    ring
  rw [hlhs, hrhs, mul_lt_mul_iff_right₀ hαn]

private noncomputable def concentratedPA {N : ℕ} (u : Fin N) (ε : ℝ) : Fin N → ℝ :=
  fun p ↦ if p = u then 1 - ε else ε / ((N - 1 : ℕ) : ℝ)

private lemma concentratedPA_pos {N : ℕ} (hN : 2 ≤ N) (u : Fin N) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (p : Fin N) :
    0 < concentratedPA u ε p := by
  rw [concentratedPA]
  split_ifs
  · linarith
  · have hN1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos hε0 hN1

private lemma sum_concentratedPA_eq_one {N : ℕ} (hN : 2 ≤ N) (u : Fin N) (ε : ℝ) :
    ∑ p : Fin N, concentratedPA u ε p = 1 := by
  have hN1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Finset.add_sum_erase Finset.univ (concentratedPA u ε) (Finset.mem_univ u)]
  have hterm : concentratedPA u ε u = 1 - ε := by simp [concentratedPA]
  have hrest :
      ∑ p ∈ Finset.univ.erase u, concentratedPA u ε p =
        ∑ _p ∈ Finset.univ.erase u, ε / ((N - 1 : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp [concentratedPA, (Finset.mem_erase.mp hp).1]
  rw [hterm, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_fin, nsmul_eq_mul]
  field_simp [hN1]
  ring

private theorem gap_lt_one_sub_of_exists_pa_sinr_lt_self {N : ℕ} {g : Fin N → ℝ} {ζ ρₜ : ℝ}
    {D : DecodingOrder N} {m n : Fin N} (hmn : m < n) (hg : StrictAnti g) (hgn : 0 < g n)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρₜ)
    (hex : ∃ α : Fin N → ℝ, (∀ p, 0 < α p) ∧ (∑ p, α p = 1) ∧
      sinr g α ζ ρₜ D n m < sinr g α ζ ρₜ D n n) :
    1 / (ρₜ * g n) - 1 / (ρₜ * g m) < 1 - ζ := by
  have hgm : 0 < g m := hgn.trans (hg hmn)
  rcases hex with ⟨α, hα_pos, hα_sum, hsinr⟩
  have hα_nonneg : ∀ k, 0 ≤ α k := fun k ↦ (hα_pos k).le
  rw [sinr_lt_sinr_iff_interferenceFactor hgm hgn hα_nonneg (hα_pos n) hζ0 hρ] at hsinr
  have hdiff :
      1 / (ρₜ * g n) - 1 / (ρₜ * g m) <
        (1 - ζ) * ((∑ j ∈ decodedAfter (D m) n, α j) -
          (∑ j ∈ decodedAfter (D n) n, α j)) := by
    have hIm := interferenceFactor_eq_sic_sum_add α ζ (D m) n
    have hIn := interferenceFactor_eq_sic_sum_add α ζ (D n) n
    linarith
  have hAm_le : ∑ j ∈ decodedAfter (D m) n, α j ≤ 1 := by
    calc
      ∑ j ∈ decodedAfter (D m) n, α j ≤ ∑ p : Fin N, α p :=
        Finset.sum_le_univ_sum_of_nonneg hα_nonneg
      _ = 1 := hα_sum
  have hAn_nonneg : 0 ≤ ∑ j ∈ decodedAfter (D n) n, α j :=
    Finset.sum_nonneg fun j _ ↦ hα_nonneg j
  have hsub_le :
      (∑ j ∈ decodedAfter (D m) n, α j) - (∑ j ∈ decodedAfter (D n) n, α j) ≤ 1 := by
    linarith
  have hmul_le :
      (1 - ζ) * ((∑ j ∈ decodedAfter (D m) n, α j) -
        (∑ j ∈ decodedAfter (D n) n, α j)) ≤ 1 - ζ := by
    nlinarith [sub_nonneg.mpr hζ1]
  exact lt_of_lt_of_le hdiff hmul_le

/-- Sharp feasibility characterization for securing a weaker user `n` against a stronger user
`m < n` when `m` decodes `n` strictly earlier than `n` decodes itself: a positive normalized
power allocation achieving `sinr g α ζ ρₜ D n m < sinr g α ζ ρₜ D n n` exists if and only if
`1 / (ρₜ * g n) - 1 / (ρₜ * g m) < 1 - ζ`. -/
theorem exists_pa_sinr_lt_self_iff {N : ℕ} {g : Fin N → ℝ} {ζ ρₜ : ℝ} {D : DecodingOrder N}
    {m n : Fin N} (hmn : m < n) (hstage : (D m).symm n < (D n).symm n) (hg : StrictAnti g)
    (hgn : 0 < g n) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρₜ) :
    (∃ α : Fin N → ℝ, (∀ p, 0 < α p) ∧ (∑ p, α p = 1) ∧
      sinr g α ζ ρₜ D n m < sinr g α ζ ρₜ D n n) ↔
      1 / (ρₜ * g n) - 1 / (ρₜ * g m) < 1 - ζ := by
  have hgm : 0 < g m := hgn.trans (hg hmn)
  have hN : 2 ≤ N := by
    have hm := m.isLt
    have hn := n.isLt
    have hlt : m.1 < n.1 := hmn
    omega
  constructor
  · exact gap_lt_one_sub_of_exists_pa_sinr_lt_self hmn hg hgn hζ0 hζ1 hρ
  · intro hfeas
    have hgap_pos : 0 < 1 / (ρₜ * g n) - 1 / (ρₜ * g m) := by
      have h1 : ρₜ * g n < ρₜ * g m := mul_lt_mul_of_pos_left (hg hmn) hρ
      have h2 : 0 < ρₜ * g n := mul_pos hρ hgn
      exact sub_pos.mpr (one_div_lt_one_div_of_lt h2 h1)
    let δ : ℝ := (1 - ζ) - (1 / (ρₜ * g n) - 1 / (ρₜ * g m))
    have hδ_pos : 0 < δ := sub_pos.mpr hfeas
    have h1ζ_pos : 0 < 1 - ζ := lt_trans hgap_pos hfeas
    let ε : ℝ := δ / (4 * (1 - ζ))
    have hε_pos : 0 < ε := div_pos hδ_pos (by linarith)
    have hε_lt : ε < 1 := by
      rw [div_lt_one (by linarith)]
      have hδ_le : δ < 1 - ζ := by
        dsimp [δ]
        linarith
      linarith
    obtain ⟨u₀, hu₀_in, hu₀_notIn⟩ := exists_mem_decodedAfter_notMem_of_symm_lt hstage
    refine ⟨concentratedPA u₀ ε, fun p ↦ concentratedPA_pos hN u₀ hε_pos hε_lt p,
      sum_concentratedPA_eq_one hN u₀ ε, ?_⟩
    have hα_pos := fun p ↦ concentratedPA_pos hN u₀ hε_pos hε_lt p
    have hα_nonneg := fun p ↦ (hα_pos p).le
    rw [sinr_lt_sinr_iff_interferenceFactor hgm hgn hα_nonneg (hα_pos n) hζ0 hρ]
    have hAm_ge : 1 - ε ≤ ∑ j ∈ decodedAfter (D m) n, concentratedPA u₀ ε j := by
      have hsingle :
          concentratedPA u₀ ε u₀ ≤ ∑ j ∈ decodedAfter (D m) n, concentratedPA u₀ ε j :=
        Finset.single_le_sum (fun j _ ↦ hα_nonneg j) hu₀_in
      simpa [concentratedPA] using hsingle
    have hAn_le : ∑ j ∈ decodedAfter (D n) n, concentratedPA u₀ ε j ≤ ε := by
      have hsub : decodedAfter (D n) n ⊆ Finset.univ.erase u₀ := by
        intro j hj
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
        rintro rfl
        exact hu₀_notIn hj
      have hsum_erase : ∑ j ∈ Finset.univ.erase u₀, concentratedPA u₀ ε j = ε := by
        have htot := sum_concentratedPA_eq_one hN u₀ ε
        rw [← Finset.add_sum_erase Finset.univ (concentratedPA u₀ ε) (Finset.mem_univ u₀)] at htot
        have hu₀_val : concentratedPA u₀ ε u₀ = 1 - ε := by simp [concentratedPA]
        linarith
      calc
        ∑ j ∈ decodedAfter (D n) n, concentratedPA u₀ ε j
            ≤ ∑ j ∈ Finset.univ.erase u₀, concentratedPA u₀ ε j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ ↦ hα_nonneg j)
        _ = ε := hsum_erase
    have hdiff_ge :
        1 - 2 * ε ≤
          (∑ j ∈ decodedAfter (D m) n, concentratedPA u₀ ε j) -
            (∑ j ∈ decodedAfter (D n) n, concentratedPA u₀ ε j) := by
      linarith
    have hscaled :
        (1 - ζ) * (1 - 2 * ε) ≤
          interferenceFactor (concentratedPA u₀ ε) ζ (D m) n -
            interferenceFactor (concentratedPA u₀ ε) ζ (D n) n := by
      rw [interferenceFactor_eq_sic_sum_add, interferenceFactor_eq_sic_sum_add]
      nlinarith [h1ζ_pos.le]
    have h2ε : 2 * (1 - ζ) * ε = δ / 2 := by
      dsimp [ε]
      field_simp [h1ζ_pos.ne']
      ring
    linarith

/-- Sharp feasibility characterization in terms of achievable data rates when `m < n` and
`(D m).symm n < (D n).symm n`. -/
theorem exists_pa_dataRate_lt_self_iff {N : ℕ} {g : Fin N → ℝ} {ζ ρₜ : ℝ} {D : DecodingOrder N}
    {m n : Fin N} (hmn : m < n) (hstage : (D m).symm n < (D n).symm n) (hg : StrictAnti g)
    (hgn : 0 < g n) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρₜ) :
    (∃ α : Fin N → ℝ, (∀ p, 0 < α p) ∧ (∑ p, α p = 1) ∧
      dataRate g α ζ ρₜ D n m < dataRate g α ζ ρₜ D n n) ↔
      1 / (ρₜ * g n) - 1 / (ρₜ * g m) < 1 - ζ := by
  have hgm : 0 < g m := hgn.trans (hg hmn)
  rw [← exists_pa_sinr_lt_self_iff hmn hstage hg hgn hζ0 hζ1 hρ]
  refine exists_congr fun α ↦ and_congr_right fun hα ↦ and_congr_right fun _ ↦ ?_
  have hα0 : ∀ k, 0 ≤ α k := fun k ↦ (hα k).le
  exact dataRate_lt_dataRate_iff (sinr_pos hgm hα0 (hα n) hζ0 hρ D).le
    (sinr_pos hgn hα0 (hα n) hζ0 hρ D).le

private def withPowerAlloc {N : ℕ} (C₀ : DownlinkNoma N) (α : Fin N → ℝ) : DownlinkNoma N where
  channelGain := C₀.channelGain
  powerAlloc := α
  txPower := C₀.txPower
  noiseVar := C₀.noiseVar
  sicFactor := C₀.sicFactor

private lemma isPhysicalNoma_withPowerAlloc {N : ℕ} (C₀ : DownlinkNoma N) [IsPhysicalNoma C₀]
    {α : Fin N → ℝ} (hα_pos : ∀ p, 0 < α p) (hα_sum : ∑ p, α p = 1) :
    IsPhysicalNoma (withPowerAlloc C₀ α) where
  channelGain_gainSq_strictAnti := IsPhysicalNoma.channelGain_gainSq_strictAnti (C := C₀)
  channelGain_ne_zero := IsPhysicalNoma.channelGain_ne_zero (C := C₀)
  powerAlloc_pos := hα_pos
  powerAlloc_sum := hα_sum
  txPower_pos := IsPhysicalNoma.txPower_pos (C := C₀)
  noiseVar_pos := IsPhysicalNoma.noiseVar_pos (C := C₀)
  sicFactor_nonneg := IsPhysicalNoma.sicFactor_nonneg (C := C₀)
  sicFactor_le_one := IsPhysicalNoma.sicFactor_le_one (C := C₀)

private lemma gainSq_withPowerAlloc {N : ℕ} (C₀ : DownlinkNoma N) (α : Fin N → ℝ) (k : Fin N) :
    (withPowerAlloc C₀ α).gainSq k = C₀.gainSq k := by
  rw [DownlinkNoma.gainSq_def, DownlinkNoma.gainSq_def, withPowerAlloc]

private lemma snr_withPowerAlloc {N : ℕ} (C₀ : DownlinkNoma N) (α : Fin N → ℝ) :
    (withPowerAlloc C₀ α).snr = C₀.snr := by
  rw [DownlinkNoma.snr_def, DownlinkNoma.snr_def, withPowerAlloc]

private lemma sinr_withPowerAlloc {N : ℕ} (C₀ : DownlinkNoma N) (α : Fin N → ℝ)
    (D : DecodingOrder N) (n m : Fin N) :
    (withPowerAlloc C₀ α).sinr D n m = sinr C₀.gainSq α C₀.sicFactor C₀.snr D n m := by
  rw [DownlinkNoma.sinr_def]
  have hgain : (withPowerAlloc C₀ α).gainSq = C₀.gainSq := funext (gainSq_withPowerAlloc C₀ α)
  have hsnr : (withPowerAlloc C₀ α).snr = C₀.snr := snr_withPowerAlloc C₀ α
  rw [hgain, hsnr]
  rfl

/-- Given a physical `DownlinkNoma` configuration `C₀` satisfying the sharp feasibility threshold
`1 / (C₀.snr * C₀.gainSq n) - 1 / (C₀.snr * C₀.gainSq m) < 1 - C₀.sicFactor` for `m < n` and
`(D m).symm n < (D n).symm n`, there exists a physical `DownlinkNoma` configuration `C` with the
same channel gains, transmit power, noise variance, and SIC factor satisfying
`C.sinr D n m < C.sinr D n n`. -/
theorem exists_isPhysicalNoma_sinr_lt_self_of_lt {N : ℕ} (C₀ : DownlinkNoma N) [IsPhysicalNoma C₀]
    {D : DecodingOrder N} {m n : Fin N} (hmn : m < n) (hstage : (D m).symm n < (D n).symm n)
    (hfeas :
      1 / (C₀.snr * C₀.gainSq n) - 1 / (C₀.snr * C₀.gainSq m) < 1 - C₀.sicFactor) :
    ∃ C : DownlinkNoma N, IsPhysicalNoma C ∧ C.channelGain = C₀.channelGain ∧
      C.txPower = C₀.txPower ∧ C.noiseVar = C₀.noiseVar ∧ C.sicFactor = C₀.sicFactor ∧
      C.sinr D n m < C.sinr D n n := by
  obtain ⟨α, hα_pos, hα_sum, hsinr⟩ :=
    (exists_pa_sinr_lt_self_iff hmn hstage (IsPhysicalNoma.gainSq_strictAnti C₀)
      (IsPhysicalNoma.gainSq_pos C₀ n) IsPhysicalNoma.sicFactor_nonneg
      IsPhysicalNoma.sicFactor_le_one (IsPhysicalNoma.snr_pos C₀)).mpr hfeas
  refine ⟨withPowerAlloc C₀ α, isPhysicalNoma_withPowerAlloc C₀ hα_pos hα_sum,
    rfl, rfl, rfl, rfl, ?_⟩
  rw [sinr_withPowerAlloc, sinr_withPowerAlloc]
  exact hsinr

/-- Full equivalence characterization for securing a weaker user `n` against a stronger user
`m < n` inside a physical `DownlinkNoma` configuration sharing `C₀`'s channels, powers, noise,
and SIC factor when `(D m).symm n < (D n).symm n`. -/
theorem exists_isPhysicalNoma_sinr_lt_self_iff {N : ℕ} (C₀ : DownlinkNoma N) [IsPhysicalNoma C₀]
    {D : DecodingOrder N} {m n : Fin N} (hmn : m < n) (hstage : (D m).symm n < (D n).symm n) :
    (∃ C : DownlinkNoma N, IsPhysicalNoma C ∧ C.channelGain = C₀.channelGain ∧
      C.txPower = C₀.txPower ∧ C.noiseVar = C₀.noiseVar ∧ C.sicFactor = C₀.sicFactor ∧
      C.sinr D n m < C.sinr D n n) ↔
      1 / (C₀.snr * C₀.gainSq n) - 1 / (C₀.snr * C₀.gainSq m) < 1 - C₀.sicFactor := by
  constructor
  · rintro ⟨C, hphys, hch, htx, hnoise, hsic, hsinr⟩
    have hgain : C.gainSq = C₀.gainSq := by
      ext k
      rw [DownlinkNoma.gainSq_def, DownlinkNoma.gainSq_def, hch]
    have hsnr : C.snr = C₀.snr := by
      rw [DownlinkNoma.snr_def, DownlinkNoma.snr_def, htx, hnoise]
    refine (exists_pa_sinr_lt_self_iff hmn hstage (IsPhysicalNoma.gainSq_strictAnti C₀)
      (IsPhysicalNoma.gainSq_pos C₀ n) IsPhysicalNoma.sicFactor_nonneg
      IsPhysicalNoma.sicFactor_le_one (IsPhysicalNoma.snr_pos C₀)).mp ⟨C.powerAlloc,
        @IsPhysicalNoma.powerAlloc_pos N C hphys, @IsPhysicalNoma.powerAlloc_sum N C hphys, ?_⟩
    rw [DownlinkNoma.sinr_def, DownlinkNoma.sinr_def, hgain, hsnr, hsic] at hsinr
    exact hsinr
  · exact exists_isPhysicalNoma_sinr_lt_self_of_lt C₀ hmn hstage

/-- Positive feasibility witness on `sampleThreeUserNoma`: for any decoding order `D` in which
user `0` decodes user `2` strictly earlier than user `2` decodes itself, `sampleThreeUserNoma`
admits a physical power allocation securing user `2` against user `0`. -/
theorem exists_isPhysicalNoma_sinr_lt_self_sampleThreeUserNoma {D : DecodingOrder 3}
    (hstage : (D 0).symm 2 < (D 2).symm 2) :
    ∃ C : DownlinkNoma 3, IsPhysicalNoma C ∧
      C.channelGain = sampleThreeUserNoma.channelGain ∧
      C.txPower = sampleThreeUserNoma.txPower ∧
      C.noiseVar = sampleThreeUserNoma.noiseVar ∧
      C.sicFactor = sampleThreeUserNoma.sicFactor ∧
      C.sinr D 2 0 < C.sinr D 2 2 := by
  refine exists_isPhysicalNoma_sinr_lt_self_of_lt sampleThreeUserNoma (by decide : (0 : Fin 3) < 2)
    hstage ?_
  have htx : sampleThreeUserNoma.txPower = 10 := rfl
  have hnoise : sampleThreeUserNoma.noiseVar = 1 := rfl
  have hsic : sampleThreeUserNoma.sicFactor = 1 / 10 := rfl
  have hch0 : sampleThreeUserNoma.channelGain 0 = ((3 : ℕ) : ℂ) := rfl
  have hch2 : sampleThreeUserNoma.channelGain 2 = ((1 : ℕ) : ℂ) := rfl
  rw [DownlinkNoma.snr_def, DownlinkNoma.gainSq_def, DownlinkNoma.gainSq_def,
    htx, hnoise, hsic, hch0, hch2]
  norm_num

/-- Infeasibility counterpart of the weaker-user security criterion: whenever
`1 - ζ ≤ 1 / (ρₜ * g n) - 1 / (ρₜ * g m)` (in particular when `ζ = 1`), no positive normalized
power allocation achieves `sinr g α ζ ρₜ D n m < sinr g α ζ ρₜ D n n`. -/
theorem not_exists_pa_sinr_lt_self_of_ge {N : ℕ} {g : Fin N → ℝ} {ζ ρₜ : ℝ} {D : DecodingOrder N}
    {m n : Fin N} (hmn : m < n) (hg : StrictAnti g) (hgn : 0 < g n) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1) (hρ : 0 < ρₜ)
    (hinfeas : 1 - ζ ≤ 1 / (ρₜ * g n) - 1 / (ρₜ * g m)) :
    ¬ ∃ α : Fin N → ℝ, (∀ p, 0 < α p) ∧ (∑ p, α p = 1) ∧
      sinr g α ζ ρₜ D n m < sinr g α ζ ρₜ D n n :=
  fun hex ↦ not_lt_of_ge hinfeas
    (gap_lt_one_sub_of_exists_pa_sinr_lt_self hmn hg hgn hζ0 hζ1 hρ hex)

/-- Concrete two-user physical NOMA configuration exhibiting infeasibility when
`1 - ζ ≤ 1 / (ρₜ * g 1) - 1 / (ρₜ * g 0)`: with channel gains `2` and `1`, transmit power `1`,
noise variance `1`, and SIC factor `1 / 2`, no choice of positive normalized power allocation on
top of this system makes the weaker user's self-SINR exceed the stronger user's eavesdropping SINR
even under the secure decoding order. -/
noncomputable def infeasibleTwoUserNoma : DownlinkNoma 2 where
  channelGain i := if i.1 = 0 then (2 : ℂ) else (1 : ℂ)
  powerAlloc _ := 1 / 2
  txPower := 1
  noiseVar := 1
  sicFactor := 1 / 2

/-- Two-user secure decoding order: the stronger user `0` decodes user `1` at stage `0`, while
the weaker user `1` decodes itself at stage `1`. -/
def secureTwoUserOrder : DecodingOrder 2 :=
  fun i ↦ if i.1 = 0 then Fin.revPerm else Equiv.refl (Fin 2)

/-- Definitional unfolding of `secureTwoUserOrder`. -/
theorem secureTwoUserOrder_def :
    secureTwoUserOrder = fun i : Fin 2 ↦ if i.1 = 0 then Fin.revPerm else Equiv.refl (Fin 2) :=
  rfl

/-- User `0` uses `Fin.revPerm` under `secureTwoUserOrder`. -/
@[simp, grind =]
theorem secureTwoUserOrder_zero : secureTwoUserOrder 0 = Fin.revPerm := rfl

/-- User `1` uses the identity permutation under `secureTwoUserOrder`. -/
@[simp, grind =]
theorem secureTwoUserOrder_one : secureTwoUserOrder 1 = Equiv.refl (Fin 2) := rfl

/-- `secureTwoUserOrder` is a secure decoding order for two users. -/
theorem isSecureDecodingOrder_secureTwoUserOrder : IsSecureDecodingOrder secureTwoUserOrder := by
  decide

/-- Physical validity witness for `infeasibleTwoUserNoma`. -/
instance instIsPhysicalNomaInfeasibleTwoUserNoma : IsPhysicalNoma infeasibleTwoUserNoma where
  channelGain_gainSq_strictAnti a b hab := by
    fin_cases a <;> fin_cases b <;> simp_all [infeasibleTwoUserNoma]
  channelGain_ne_zero i := by
    fin_cases i <;> simp [infeasibleTwoUserNoma]
  powerAlloc_pos _ := by norm_num [infeasibleTwoUserNoma]
  powerAlloc_sum := by norm_num [infeasibleTwoUserNoma]
  txPower_pos := by norm_num [infeasibleTwoUserNoma]
  noiseVar_pos := by norm_num [infeasibleTwoUserNoma]
  sicFactor_nonneg := by norm_num [infeasibleTwoUserNoma]
  sicFactor_le_one := by norm_num [infeasibleTwoUserNoma]

/-- No physical `DownlinkNoma 2` system sharing the channel gains, transmit power, noise variance,
and SIC factor of `infeasibleTwoUserNoma` achieves a strictly higher self-SINR than eavesdropping
SINR for the weaker user under `secureTwoUserOrder`. -/
theorem not_exists_isPhysicalNoma_sinr_lt_self_two :
    ¬ ∃ C : DownlinkNoma 2, IsPhysicalNoma C ∧
      C.channelGain = infeasibleTwoUserNoma.channelGain ∧
      C.txPower = infeasibleTwoUserNoma.txPower ∧
      C.noiseVar = infeasibleTwoUserNoma.noiseVar ∧
      C.sicFactor = infeasibleTwoUserNoma.sicFactor ∧
      C.sinr secureTwoUserOrder 1 0 < C.sinr secureTwoUserOrder 1 1 := by
  rintro ⟨C, hphys, hch, htx, hnoise, hsic, hsinr⟩
  have hgain : C.gainSq = infeasibleTwoUserNoma.gainSq := by
    ext k
    rw [DownlinkNoma.gainSq_def, DownlinkNoma.gainSq_def, hch]
  have hsnr : C.snr = infeasibleTwoUserNoma.snr := by
    rw [DownlinkNoma.snr_def, DownlinkNoma.snr_def, htx, hnoise]
  have hfeas :
      1 - infeasibleTwoUserNoma.sicFactor ≤
        1 / (infeasibleTwoUserNoma.snr * infeasibleTwoUserNoma.gainSq 1) -
          1 / (infeasibleTwoUserNoma.snr * infeasibleTwoUserNoma.gainSq 0) := by
    rw [DownlinkNoma.snr_def, DownlinkNoma.gainSq_def, DownlinkNoma.gainSq_def]
    simp [infeasibleTwoUserNoma]
    norm_num
  refine not_exists_pa_sinr_lt_self_of_ge (D := secureTwoUserOrder) (m := (0 : Fin 2))
    (n := (1 : Fin 2)) (by decide) (IsPhysicalNoma.gainSq_strictAnti infeasibleTwoUserNoma)
    (IsPhysicalNoma.gainSq_pos infeasibleTwoUserNoma 1)
    IsPhysicalNoma.sicFactor_nonneg IsPhysicalNoma.sicFactor_le_one
    (IsPhysicalNoma.snr_pos infeasibleTwoUserNoma) hfeas ⟨C.powerAlloc,
      @IsPhysicalNoma.powerAlloc_pos 2 C hphys,
      @IsPhysicalNoma.powerAlloc_sum 2 C hphys, ?_⟩
  rw [DownlinkNoma.sinr_def, DownlinkNoma.sinr_def, hgain, hsnr, hsic] at hsinr
  exact hsinr

/-- For any decoding order `D`, a stronger user `n < m` can always be secured against a weaker
user `m` by choosing a suitable positive normalized power allocation concentrating power on `n`. -/
theorem exists_pa_sinr_lt_self_of_gt {N : ℕ} {g : Fin N → ℝ} {ζ ρₜ : ℝ} (D : DecodingOrder N)
    {n m : Fin N} (hnm : n < m) (hg : StrictAnti g) (hgm : 0 < g m) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1) (hρ : 0 < ρₜ) :
    ∃ α : Fin N → ℝ, (∀ p, 0 < α p) ∧ (∑ p, α p = 1) ∧
      sinr g α ζ ρₜ D n m < sinr g α ζ ρₜ D n n := by
  have hgn : 0 < g n := hgm.trans (hg hnm)
  have hN : 2 ≤ N := by
    have hn := n.isLt
    have hm := m.isLt
    have hlt : n.1 < m.1 := hnm
    omega
  let Δ : ℝ := 1 / (ρₜ * g m) - 1 / (ρₜ * g n)
  have hΔ_pos : 0 < Δ := by
    have h1 : ρₜ * g m < ρₜ * g n := mul_lt_mul_of_pos_left (hg hnm) hρ
    have h2 : 0 < ρₜ * g m := mul_pos hρ hgm
    exact sub_pos.mpr (one_div_lt_one_div_of_lt h2 h1)
  let ε : ℝ := min (1 / 2) (Δ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_lt : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_lt_Δ : ε < Δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨concentratedPA n ε, fun p ↦ concentratedPA_pos hN n hε_pos hε_lt p,
    sum_concentratedPA_eq_one hN n ε, ?_⟩
  have hα_pos := fun p ↦ concentratedPA_pos hN n hε_pos hε_lt p
  have hα_nonneg := fun p ↦ (hα_pos p).le
  rw [sinr_lt_sinr_iff_interferenceFactor hgm hgn hα_nonneg (hα_pos n) hζ0 hρ]
  have hIn_le : interferenceFactor (concentratedPA n ε) ζ (D n) n ≤ ε := by
    calc
      interferenceFactor (concentratedPA n ε) ζ (D n) n
          ≤ ∑ i ∈ Finset.univ.erase n, concentratedPA n ε i :=
        interferenceFactor_le_sum_erase hα_nonneg hζ1 (D n) n
      _ = ε := by
        have htot := sum_concentratedPA_eq_one hN n ε
        rw [← Finset.add_sum_erase Finset.univ (concentratedPA n ε) (Finset.mem_univ n)] at htot
        have hn_val : concentratedPA n ε n = 1 - ε := by simp [concentratedPA]
        linarith
  have hIm_nonneg : 0 ≤ interferenceFactor (concentratedPA n ε) ζ (D m) n :=
    interferenceFactor_nonneg hα_nonneg hζ0 (D m) n
  linarith

/-- For any decoding order `D`, a stronger user `n < m` can always achieve strictly higher data
rate for its own signal than a weaker user `m` under a suitable positive normalized power
allocation. -/
theorem exists_pa_dataRate_lt_self_of_gt {N : ℕ} {g : Fin N → ℝ} {ζ ρₜ : ℝ} (D : DecodingOrder N)
    {n m : Fin N} (hnm : n < m) (hg : StrictAnti g) (hgm : 0 < g m) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1) (hρ : 0 < ρₜ) :
    ∃ α : Fin N → ℝ, (∀ p, 0 < α p) ∧ (∑ p, α p = 1) ∧
      dataRate g α ζ ρₜ D n m < dataRate g α ζ ρₜ D n n := by
  have hgn : 0 < g n := hgm.trans (hg hnm)
  obtain ⟨α, hα_pos, hα_sum, hsinr⟩ :=
    exists_pa_sinr_lt_self_of_gt D hnm hg hgm hζ0 hζ1 hρ
  have hα0 : ∀ k, 0 ≤ α k := fun k ↦ (hα_pos k).le
  refine ⟨α, hα_pos, hα_sum, ?_⟩
  rw [dataRate_lt_dataRate_iff (sinr_pos hgm hα0 (hα_pos n) hζ0 hρ D).le
    (sinr_pos hgn hα0 (hα_pos n) hζ0 hρ D).le]
  exact hsinr

/-- For any physical `DownlinkNoma` configuration `C₀`, any decoding order `D`, and any pair
`n < m`, there exists a physical `DownlinkNoma` configuration `C` with the same channel gains,
transmit power, noise variance, and SIC factor satisfying `C.sinr D n m < C.sinr D n n`. -/
theorem exists_isPhysicalNoma_sinr_lt_self_of_gt {N : ℕ} (C₀ : DownlinkNoma N)
    [IsPhysicalNoma C₀] (D : DecodingOrder N) {n m : Fin N} (hnm : n < m) :
    ∃ C : DownlinkNoma N, IsPhysicalNoma C ∧ C.channelGain = C₀.channelGain ∧
      C.txPower = C₀.txPower ∧ C.noiseVar = C₀.noiseVar ∧ C.sicFactor = C₀.sicFactor ∧
      C.sinr D n m < C.sinr D n n := by
  obtain ⟨α, hα_pos, hα_sum, hsinr⟩ :=
    exists_pa_sinr_lt_self_of_gt D hnm (IsPhysicalNoma.gainSq_strictAnti C₀)
      (IsPhysicalNoma.gainSq_pos C₀ m) (IsPhysicalNoma.sicFactor_nonneg (C := C₀))
      (IsPhysicalNoma.sicFactor_le_one (C := C₀)) (IsPhysicalNoma.snr_pos C₀)
  refine ⟨withPowerAlloc C₀ α, isPhysicalNoma_withPowerAlloc C₀ hα_pos hα_sum,
    rfl, rfl, rfl, rfl, ?_⟩
  rw [sinr_withPowerAlloc, sinr_withPowerAlloc]
  exact hsinr

/-- Whenever a stronger user `n < m` experiences at most as much effective interference when
decoding itself as user `m` experiences when decoding `n`, `sinr g α ζ ρₜ D n m` is strictly
less than `sinr g α ζ ρₜ D n n` for every positive power allocation. -/
theorem sinr_lt_self_of_gt_of_interferenceFactor_le {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ}
    {D : DecodingOrder N} {n m : Fin N} (hnm : n < m) (hg : StrictAnti g) (hgm : 0 < g m)
    (hα : ∀ k, 0 ≤ α k) (hαn : 0 < α n) (hζ : 0 ≤ ζ) (hρ : 0 < ρₜ)
    (hI : interferenceFactor α ζ (D n) n ≤ interferenceFactor α ζ (D m) n) :
    sinr g α ζ ρₜ D n m < sinr g α ζ ρₜ D n n := by
  have hgn : 0 < g n := hgm.trans (hg hnm)
  rw [sinr_lt_sinr_iff_interferenceFactor hgm hgn hα hαn hζ hρ]
  have h1 : ρₜ * g m < ρₜ * g n := mul_lt_mul_of_pos_left (hg hnm) hρ
  have h2 : 0 < ρₜ * g m := mul_pos hρ hgm
  have hnoise : 1 / (ρₜ * g n) < 1 / (ρₜ * g m) := one_div_lt_one_div_of_lt h2 h1
  linarith

/-- Whenever `decodedAfter (D n) n ⊆ decodedAfter (D m) n` for `n < m` and `ζ ≤ 1`,
`sinr g α ζ ρₜ D n m < sinr g α ζ ρₜ D n n` holds for every positive power allocation. -/
theorem sinr_lt_self_of_gt_of_decodedAfter_subset {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ}
    {D : DecodingOrder N} {n m : Fin N} (hnm : n < m) (hg : StrictAnti g) (hgm : 0 < g m)
    (hα : ∀ k, 0 ≤ α k) (hαn : 0 < α n) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρₜ)
    (hsub : decodedAfter (D n) n ⊆ decodedAfter (D m) n) :
    sinr g α ζ ρₜ D n m < sinr g α ζ ρₜ D n n := by
  refine sinr_lt_self_of_gt_of_interferenceFactor_le hnm hg hgm hα hαn hζ0 hρ ?_
  rw [interferenceFactor_eq_sic_sum_add, interferenceFactor_eq_sic_sum_add]
  have hsum : ∑ j ∈ decodedAfter (D n) n, α j ≤ ∑ j ∈ decodedAfter (D m) n, α j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ ↦ hα j)
  have h1ζ : 0 ≤ 1 - ζ := sub_nonneg.mpr hζ1
  nlinarith

/-- Under any last-stage decoding order (`IsLastStageDecodingOrder D`), a stronger user `n < m`
achieves strictly higher SINR for its own signal than any weaker user `m` for every positive
power allocation. -/
theorem sinr_lt_self_of_gt_of_isLastStage {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ}
    {D : DecodingOrder N} (hD : IsLastStageDecodingOrder D) {n m : Fin N} (hnm : n < m)
    (hg : StrictAnti g) (hgm : 0 < g m) (hα : ∀ k, 0 ≤ α k) (hαn : 0 < α n) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1) (hρ : 0 < ρₜ) :
    sinr g α ζ ρₜ D n m < sinr g α ζ ρₜ D n n := by
  refine sinr_lt_self_of_gt_of_decodedAfter_subset hnm hg hgm hα hαn hζ0 hζ1 hρ ?_
  intro j hj
  rw [mem_decodedAfter_iff] at hj
  have hne : j ≠ n := fun h ↦ absurd (h ▸ hj) (lt_irrefl _)
  exact absurd (hD n j hne) (not_lt_of_gt hj)

end SecureDecodingStrategy

/-! ### Exact Count of Secure Decoding Orders for Small User Counts -/

section SecureDecodingOrderCounts

/-- The finite set of valid `m`-th columns for a fixed vector `s` of self-decoding stages:
permutations `d` decoding user `m` at stage `s m` and every weaker user `n > m` strictly
before stage `s n`. -/
def colSecureSet {N : ℕ} (m : Fin N) (s : Fin N → Fin N) :
    Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun d ↦ d.symm m = s m ∧ ∀ n : Fin N, m < n → d.symm n < s n

/-- Definitional unfolding of `colSecureSet`. -/
theorem colSecureSet_def {N : ℕ} (m : Fin N) (s : Fin N → Fin N) :
    colSecureSet m s =
      Finset.univ.filter fun d ↦ d.symm m = s m ∧ ∀ n : Fin N, m < n → d.symm n < s n :=
  rfl

/-- Membership characterization for `colSecureSet`. -/
@[simp, grind =]
theorem mem_colSecureSet_iff {N : ℕ} {m : Fin N} {s : Fin N → Fin N} {d : Equiv.Perm (Fin N)} :
    d ∈ colSecureSet m s ↔ d.symm m = s m ∧ ∀ n : Fin N, m < n → d.symm n < s n := by
  simp [colSecureSet]

/-- Inserts a natural number into a sorted list in nondecreasing order. -/
def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

/-- Sorts a list of natural numbers in nondecreasing order. -/
def sortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

private lemma perm_insertNat (x : ℕ) : ∀ l : List ℕ, (insertNat x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    dsimp [insertNat]
    split_ifs
    · exact List.Perm.refl _
    · exact ((perm_insertNat x ys).cons y).trans (List.Perm.swap x y ys)

private lemma perm_sortNat : ∀ l : List ℕ, (sortNat l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (perm_insertNat x (sortNat xs)).trans ((perm_sortNat xs).cons x)

private lemma pairwise_insertNat (x : ℕ) :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → (insertNat x l).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
    dsimp [insertNat]
    split_ifs with hxy
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, h⟩
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hxy
      · exact hxy.trans (List.rel_of_pairwise_cons h hmem)
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, pairwise_insertNat x h.of_cons⟩
      rcases List.mem_cons.mp ((perm_insertNat x ys).mem_iff.mp hz) with rfl | hmem
      · exact Nat.le_of_not_le hxy
      · exact List.rel_of_pairwise_cons h hmem

private lemma pairwise_sortNat : ∀ l : List ℕ, (sortNat l).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | x :: xs => pairwise_insertNat x (pairwise_sortNat xs)

/-- Exact closed-form count of valid `m`-th columns for self-decoding stage vector `s`, computed
from the sorted available stage capacities for weaker users `n > m`. -/
def colSecureCount (N : ℕ) (m : Fin N) (s : Fin N → Fin N) : ℕ :=
  m.1.factorial *
    (((sortNat
      ((List.finRange (N - 1 - m.1)).map fun r ↦
        let n : Fin N := ⟨m.1 + 1 + r.1, by have hm := m.isLt; have hr := r.isLt; omega⟩
        if s m < s n then (s n).1 - 1 else (s n).1)).zipIdx).map
      fun p ↦ p.1 - p.2).prod

private lemma prod_map_zipIdx_ofFn (a : ℕ) :
    ∀ {k : ℕ} (g : Fin k → ℕ),
      (((List.ofFn g).zipIdx a).map fun p ↦ p.1 - p.2).prod = ∏ i : Fin k, (g i - (a + i.1))
  | 0, g => by simp
  | k + 1, g => by
    rw [List.ofFn_succ, List.zipIdx_cons, List.map_cons, List.prod_cons,
      prod_map_zipIdx_ofFn (a + 1) (fun i ↦ g i.succ), Fin.prod_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [add_assoc, add_comm 1 i.1]

private lemma prod_sub_idx_eq_factorial :
    ∀ k : ℕ, ∏ i : Fin k, (k - i.1) = k.factorial
  | 0 => by simp
  | k + 1 => by
    rw [Fin.prod_univ_succ, Nat.factorial_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [prod_sub_idx_eq_factorial k]

private lemma card_filter_injective_mem_of_monotone {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {k : ℕ} (S : Fin k → Finset α), Monotone S →
      (Finset.univ.filter fun f : Fin k → α ↦
        Function.Injective f ∧ ∀ i, f i ∈ S i).card =
        ∏ i : Fin k, ((S i).card - i.1)
  | 0, S, _ => by
    have hsub :
        (Finset.univ.filter fun f : Fin 0 → α ↦
          Function.Injective f ∧ ∀ i, f i ∈ S i) = Finset.univ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨fun x y _ ↦ Subsingleton.elim x y, fun i ↦ Fin.elim0 i⟩
    rw [hsub, Finset.card_univ, Fintype.card_unique]
    simp
  | k + 1, S, hS => by
    classical
    let base : Finset (Fin k → α) :=
      Finset.univ.filter fun f' ↦ Function.Injective f' ∧ ∀ i, f' i ∈ S i.castSucc
    let fiber : (Fin k → α) → Finset α :=
      fun f' ↦ S (Fin.last k) \ Finset.univ.image f'
    have hbij :
        (Finset.univ.filter fun f : Fin (k + 1) → α ↦
          Function.Injective f ∧ ∀ i, f i ∈ S i).card =
          (base.sigma fiber).card := by
      refine Finset.card_bij (fun f _ ↦ ⟨f ∘ Fin.castSucc, f (Fin.last k)⟩) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
        · simp only [base, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hf.1.comp (Fin.castSucc_injective k), fun i ↦ hf.2 i.castSucc⟩
        · simp only [fiber, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨hf.2 (Fin.last k), ?_⟩
          rintro ⟨i, hi⟩
          exact Fin.castSucc_ne_last i (hf.1 hi)
      · intro f₁ _ f₂ _ heq
        simp only [Sigma.mk.injEq, heq_eq_eq] at heq
        funext i
        cases i using Fin.lastCases with
        | last => exact heq.2
        | cast i => exact congrFun heq.1 i
      · rintro ⟨f', x⟩ hmem
        rw [Finset.mem_sigma] at hmem
        simp only [base, fiber, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff] at hmem
        rcases hmem with ⟨⟨hf'_inj, hf'_mem⟩, ⟨hx_mem, hx_not⟩⟩
        refine ⟨Fin.snoc f' x, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · intro i j hij
            cases i using Fin.lastCases with
            | last =>
              cases j using Fin.lastCases with
              | last => rfl
              | cast j =>
                rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
                exact False.elim (hx_not (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hij.symm⟩))
            | cast i =>
              cases j using Fin.lastCases with
              | last =>
                rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
                exact False.elim (hx_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hij⟩))
              | cast j =>
                rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
                exact congrArg Fin.castSucc (hf'_inj hij)
          · intro i
            cases i using Fin.lastCases with
            | last =>
              rw [Fin.snoc_last]
              exact hx_mem
            | cast i =>
              rw [Fin.snoc_castSucc]
              exact hf'_mem i
        · simp only [Sigma.mk.injEq, heq_eq_eq]
          exact ⟨by simp, by simp⟩
    have hsigma :
        (base.sigma fiber).card = base.card * ((S (Fin.last k)).card - k) := by
      rw [Finset.card_sigma]
      have hcon :
          ∀ f' ∈ base, (fiber f').card = (S (Fin.last k)).card - k := by
        intro f' hf'
        simp only [base, Finset.mem_filter, Finset.mem_univ, true_and] at hf'
        have hsub : Finset.univ.image f' ⊆ S (Fin.last k) := by
          intro y hy
          rw [Finset.mem_image] at hy
          rcases hy with ⟨i, _, rfl⟩
          exact hS (Fin.le_last i.castSucc) (hf'.2 i)
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hf'.1,
          Finset.card_fin]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul]
    have hIH := card_filter_injective_mem_of_monotone (fun i : Fin k ↦ S i.castSucc)
      (fun i j hij ↦ hS (Fin.castSucc_le_castSucc_iff.mpr hij))
    rw [hbij, hsigma, hIH, Fin.prod_univ_castSucc]
    simp

private def tailIdx {N : ℕ} (m : Fin N) (r : Fin (N - 1 - m.1)) : Fin N :=
  ⟨m.1 + 1 + r.1, by have hm := m.isLt; have hr := r.isLt; omega⟩

private def headIdx {N : ℕ} (m : Fin N) (i : Fin m.1) : Fin N :=
  ⟨i.1, lt_trans i.2 m.2⟩

private lemma tailIdx_injective {N : ℕ} (m : Fin N) : Function.Injective (tailIdx m) := by
  intro r₁ r₂ h
  ext
  have hv := congrArg Fin.val h
  simp only [tailIdx] at hv
  omega

private lemma headIdx_injective {N : ℕ} (m : Fin N) : Function.Injective (headIdx m) := by
  intro i₁ i₂ h
  ext
  have hv := congrArg Fin.val h
  simp only [headIdx] at hv
  exact hv

private def tailValidSet {N : ℕ} (m : Fin N) (s : Fin N → Fin N) :
    Finset (Fin (N - 1 - m.1) → Fin N) :=
  Finset.univ.filter fun f ↦
    Function.Injective f ∧ ∀ r, f r ≠ s m ∧ f r < s (tailIdx m r)

private def headValidSet {N : ℕ} (m : Fin N) (s : Fin N → Fin N)
    (f : Fin (N - 1 - m.1) → Fin N) : Finset (Fin m.1 → Fin N) :=
  Finset.univ.filter fun g ↦
    Function.Injective g ∧ ∀ i, g i ∉ insert (s m) (Finset.univ.image f)

private def splitFun {N : ℕ} (m : Fin N) (s : Fin N → Fin N)
    (f : Fin (N - 1 - m.1) → Fin N) (g : Fin m.1 → Fin N) (j : Fin N) : Fin N :=
  if hj : j.1 < m.1 then g ⟨j.1, hj⟩
  else if hj' : j.1 = m.1 then s m
  else f ⟨j.1 - m.1 - 1, by have hjn := j.isLt; omega⟩

private lemma splitFun_lt {N : ℕ} (m : Fin N) (s : Fin N → Fin N)
    (f : Fin (N - 1 - m.1) → Fin N) (g : Fin m.1 → Fin N) {j : Fin N} (h : j.1 < m.1) :
    splitFun m s f g j = g ⟨j.1, h⟩ := by
  simp [splitFun, h]

private lemma splitFun_eq {N : ℕ} (m : Fin N) (s : Fin N → Fin N)
    (f : Fin (N - 1 - m.1) → Fin N) (g : Fin m.1 → Fin N) {j : Fin N} (h : j.1 = m.1) :
    splitFun m s f g j = s m := by
  simp [splitFun, h]

private lemma splitFun_gt {N : ℕ} (m : Fin N) (s : Fin N → Fin N)
    (f : Fin (N - 1 - m.1) → Fin N) (g : Fin m.1 → Fin N) {j : Fin N} (h : m.1 < j.1) :
    splitFun m s f g j = f ⟨j.1 - m.1 - 1, by omega⟩ := by
  simp [splitFun, Nat.not_lt_of_gt h, Nat.ne_of_gt h]

private lemma perm_split_toFun_inj {N : ℕ} (m : Fin N) (s : Fin N → Fin N)
    {f : Fin (N - 1 - m.1) → Fin N} {g : Fin m.1 → Fin N}
    (hf_inj : Function.Injective f) (hf_prop : ∀ r, f r ≠ s m ∧ f r < s (tailIdx m r))
    (hg_inj : Function.Injective g)
    (hg_prop : ∀ i, g i ∉ insert (s m) (Finset.univ.image f)) :
    Function.Injective (splitFun m s f g) := by
  intro j₁ j₂ h
  rcases lt_trichotomy j₁.1 m.1 with h₁ | h₁ | h₁ <;>
    rcases lt_trichotomy j₂.1 m.1 with h₂ | h₂ | h₂
  · rw [splitFun_lt m s f g h₁, splitFun_lt m s f g h₂] at h
    have hij : (⟨j₁.1, h₁⟩ : Fin m.1) = ⟨j₂.1, h₂⟩ := hg_inj h
    have hv : (⟨j₁.1, h₁⟩ : Fin m.1).1 = (⟨j₂.1, h₂⟩ : Fin m.1).1 := congrArg Fin.val hij
    exact Fin.ext hv
  · rw [splitFun_lt m s f g h₁, splitFun_eq m s f g h₂] at h
    exact False.elim (hg_prop ⟨j₁.1, h₁⟩ (h ▸ Finset.mem_insert_self _ _))
  · rw [splitFun_lt m s f g h₁, splitFun_gt m s f g h₂] at h
    exact False.elim (hg_prop ⟨j₁.1, h₁⟩
      (h ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ _))))
  · rw [splitFun_eq m s f g h₁, splitFun_lt m s f g h₂] at h
    exact False.elim (hg_prop ⟨j₂.1, h₂⟩ (h.symm ▸ Finset.mem_insert_self _ _))
  · exact Fin.ext (h₁.trans h₂.symm)
  · rw [splitFun_eq m s f g h₁, splitFun_gt m s f g h₂] at h
    exact False.elim ((hf_prop _).1 h.symm)
  · rw [splitFun_gt m s f g h₁, splitFun_lt m s f g h₂] at h
    exact False.elim (hg_prop ⟨j₂.1, h₂⟩
      (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ _))))
  · rw [splitFun_gt m s f g h₁, splitFun_eq m s f g h₂] at h
    exact False.elim ((hf_prop _).1 h)
  · rw [splitFun_gt m s f g h₁, splitFun_gt m s f g h₂] at h
    have hv : j₁.1 - m.1 - 1 = j₂.1 - m.1 - 1 := congrArg Fin.val (hf_inj h)
    exact Fin.ext (by omega)

private lemma card_colSecureSet_eq_factorial_mul_tailValid (N : ℕ) (m : Fin N)
    (s : Fin N → Fin N) :
    (colSecureSet m s).card = m.1.factorial * (tailValidSet m s).card := by
  classical
  have hsymm :
      (colSecureSet m s).card =
        (Finset.univ.filter fun p : Equiv.Perm (Fin N) ↦
          p m = s m ∧ ∀ n : Fin N, m < n → p n < s n).card := by
    refine Finset.card_bij (fun d _ ↦ d.symm) ?_ ?_ ?_
    · intro d hd
      rw [mem_colSecureSet_iff] at hd
      simpa using hd
    · intro d₁ _ d₂ _ h
      exact Equiv.symm_bijective.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p.symm, mem_colSecureSet_iff.mpr (by simpa using hp), Equiv.symm_symm p⟩
  have hsplit :
      (Finset.univ.filter fun p : Equiv.Perm (Fin N) ↦
        p m = s m ∧ ∀ n : Fin N, m < n → p n < s n).card =
        ((tailValidSet m s).sigma (headValidSet m s)).card := by
    refine Finset.card_bij
      (fun p _ ↦ ⟨fun r ↦ p (tailIdx m r), fun i ↦ p (headIdx m i)⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_sigma]
      refine ⟨?_, ?_⟩
      · simp only [tailValidSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨p.injective.comp (tailIdx_injective m), fun r ↦ ⟨?_, ?_⟩⟩
        · rw [← hp.1]
          exact p.injective.ne (fun heq ↦ by
            have hv := congrArg Fin.val heq
            simp only [tailIdx] at hv
            omega)
        · exact hp.2 (tailIdx m r) (by simp [Fin.lt_def, tailIdx]; omega)
      · simp only [headValidSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨p.injective.comp (headIdx_injective m), fun i hmem ↦ ?_⟩
        rcases Finset.mem_insert.mp hmem with hsm | himg
        · rw [← hp.1] at hsm
          have heq := congrArg Fin.val (p.injective hsm)
          simp only [headIdx] at heq
          exact Nat.lt_irrefl _ (heq ▸ i.2)
        · rw [Finset.mem_image] at himg
          rcases himg with ⟨r, _, hr⟩
          have heq := congrArg Fin.val (p.injective hr)
          simp only [tailIdx, headIdx] at heq
          have hi := i.2
          omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      refine Equiv.Perm.ext fun j ↦ ?_
      rcases lt_trichotomy j.1 m.1 with hlt | heqm | hgt
      · have hj : headIdx m ⟨j.1, hlt⟩ = j := rfl
        rw [← hj]
        exact congrFun heq.2 ⟨j.1, hlt⟩
      · have hjm : j = m := Fin.ext heqm
        rw [hjm, hp₁.1, hp₂.1]
      · have hjm : tailIdx m ⟨j.1 - m.1 - 1, by have hj := j.isLt; omega⟩ = j := by
          ext; simp [tailIdx]; omega
        rw [← hjm]
        exact congrFun heq.1 ⟨j.1 - m.1 - 1, by have hj := j.isLt; omega⟩
    · rintro ⟨f, g⟩ hfg
      rw [Finset.mem_sigma] at hfg
      simp only [tailValidSet, headValidSet, Finset.mem_filter, Finset.mem_univ,
        true_and] at hfg
      rcases hfg with ⟨⟨hf_inj, hf_prop⟩, ⟨hg_inj, hg_prop⟩⟩
      have htoFun_inj := perm_split_toFun_inj m s hf_inj hf_prop hg_inj hg_prop
      let p : Equiv.Perm (Fin N) :=
        Equiv.ofBijective (splitFun m s f g) (Finite.injective_iff_bijective.mp htoFun_inj)
      refine ⟨p, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨splitFun_eq m s f g rfl, fun n hmn ↦ ?_⟩
        have hlt : m.1 < n.1 := hmn
        have hval : p n = f ⟨n.1 - m.1 - 1, by have hn := n.isLt; omega⟩ :=
          splitFun_gt m s f g hlt
        have htail : tailIdx m ⟨n.1 - m.1 - 1, by have hn := n.isLt; omega⟩ = n := by
          ext; simp [tailIdx]; omega
        have hr := (hf_prop ⟨n.1 - m.1 - 1, by have hn := n.isLt; omega⟩).2
        rw [hval]
        rwa [htail] at hr
      · simp only [Sigma.mk.injEq, heq_eq_eq]
        constructor
        · funext r
          have hgt : m.1 < (tailIdx m r).1 := by simp [tailIdx]; omega
          have hval : p (tailIdx m r) =
              f ⟨(tailIdx m r).1 - m.1 - 1, by have h := (tailIdx m r).isLt; omega⟩ :=
            splitFun_gt m s f g hgt
          rw [hval]
          congr 1
          ext
          simp only [tailIdx]
          omega
        · funext i
          have hlt : (headIdx m i).1 < m.1 := i.2
          exact splitFun_lt m s f g hlt
  have hhead : ∀ f ∈ tailValidSet m s, (headValidSet m s f).card = m.1.factorial := by
    intro f hf
    simp only [tailValidSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let U : Finset (Fin N) := Finset.univ \ insert (s m) (Finset.univ.image f)
    have hrewrite :
        headValidSet m s f =
          Finset.univ.filter fun g : Fin m.1 → Fin N ↦
            Function.Injective g ∧ ∀ i, g i ∈ U := by
      ext g
      simp [headValidSet, U]
    rw [hrewrite, card_filter_injective_mem_of_monotone (fun _ : Fin m.1 ↦ U)
      (fun _ _ _ ↦ Finset.Subset.refl _)]
    have hnotMem : s m ∉ Finset.univ.image f := by
      rw [Finset.mem_image]
      rintro ⟨r, _, hr⟩
      exact (hf.2 r).1 hr
    have hUcard : U.card = m.1 := by
      have himg : (Finset.univ.image f).card = N - 1 - m.1 := by
        rw [Finset.card_image_of_injective _ hf.1, Finset.card_fin]
      have hins : (insert (s m) (Finset.univ.image f)).card = N - m.1 := by
        rw [Finset.card_insert_of_notMem hnotMem, himg]
        have hm := m.isLt
        omega
      have hsub : insert (s m) (Finset.univ.image f) ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_fin, hins]
      have hm := m.isLt
      omega
    simp_rw [hUcard]
    exact prod_sub_idx_eq_factorial m.1
  rw [hsymm, hsplit, Finset.card_sigma, Finset.sum_congr rfl hhead, Finset.sum_const,
    smul_eq_mul, mul_comm]

private lemma card_tailValidSet_eq_prod_sorted (N : ℕ) (m : Fin N) (s : Fin N → Fin N) :
    (tailValidSet m s).card =
      (((sortNat
        ((List.finRange (N - 1 - m.1)).map fun r ↦
          let n : Fin N := ⟨m.1 + 1 + r.1, by have hm := m.isLt; have hr := r.isLt; omega⟩
          if s m < s n then (s n).1 - 1 else (s n).1)).zipIdx).map
        fun p ↦ p.1 - p.2).prod := by
  let k := N - 1 - m.1
  let tailS : Fin k → Fin N := fun r ↦ s (tailIdx m r)
  let σ : Equiv.Perm (Fin k) := Tuple.sort tailS
  let S : Fin k → Finset (Fin N) := fun r ↦ (Finset.Iio (tailS (σ r))).erase (s m)
  have hS_mono : Monotone S := by
    intro r₁ r₂ hr
    exact Finset.erase_subset_erase _ (Finset.Iio_subset_Iio (Tuple.monotone_sort tailS hr))
  have htail :
      (tailValidSet m s).card =
        (Finset.univ.filter fun f' : Fin k → Fin N ↦
          Function.Injective f' ∧ ∀ r, f' r ∈ S r).card := by
    refine Finset.card_bij (fun f _ ↦ f ∘ σ) ?_ ?_ ?_
    · intro f hf
      simp only [tailValidSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      refine ⟨hf.1.comp σ.injective, fun r ↦ ?_⟩
      exact Finset.mem_erase.mpr ⟨(hf.2 (σ r)).1, Finset.mem_Iio.mpr (hf.2 (σ r)).2⟩
    · intro f₁ _ f₂ _ h
      funext r
      simpa using congrFun h (σ.symm r)
    · intro f' hf'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hf'
      refine ⟨f' ∘ σ.symm, ?_, ?_⟩
      · simp only [tailValidSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hf'.1.comp σ.symm.injective, fun r ↦ ?_⟩
        have hr := Finset.mem_erase.mp (hf'.2 (σ.symm r))
        have hlt : f' (σ.symm r) < tailS r := by
          simpa using Finset.mem_Iio.mp hr.2
        exact ⟨hr.1, hlt⟩
      · funext r
        simp
  have hcardS : ∀ r : Fin k,
      (S r).card = if s m < tailS (σ r) then (tailS (σ r)).1 - 1 else (tailS (σ r)).1 := by
    intro r
    dsimp [S]
    by_cases hlt : s m < tailS (σ r)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
        Finset.card_erase_of_mem (Finset.mem_Iio.mpr hlt), Fin.card_Iio]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
        Finset.erase_eq_of_notMem (by simpa [Finset.mem_Iio] using hlt), Fin.card_Iio]
  let g : Fin k → ℕ := fun r ↦ if s m < tailS r then (tailS r).1 - 1 else (tailS r).1
  have hg_mono : Monotone (g ∘ σ) := by
    intro r₁ r₂ hr
    have hcard := Finset.card_le_card (hS_mono hr)
    simpa [g, hcardS] using hcard
  have hsort_eq :
      sortNat ((List.finRange k).map g) = List.ofFn (g ∘ σ) := by
    have hperm :
        (sortNat ((List.finRange k).map g)).Perm (List.ofFn (g ∘ σ)) := by
      refine (perm_sortNat ((List.finRange k).map g)).trans ?_
      rw [← List.ofFn_eq_map]
      exact (σ.ofFn_comp_perm g).symm
    exact List.Perm.eq_of_pairwise' (pairwise_sortNat _)
      hg_mono.sortedLE_ofFn.pairwise hperm
  rw [htail, card_filter_injective_mem_of_monotone S hS_mono]
  change _ = (((sortNat ((List.finRange k).map g)).zipIdx).map
    fun p ↦ p.1 - p.2).prod
  rw [hsort_eq, prod_map_zipIdx_ofFn]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp [g, hcardS]

/-- The cardinality of `colSecureSet m s` equals the closed-form count `colSecureCount N m s`. -/
theorem card_colSecureSet (N : ℕ) (m : Fin N) (s : Fin N → Fin N) :
    (colSecureSet m s).card = colSecureCount N m s := by
  rw [card_colSecureSet_eq_factorial_mul_tailValid, card_tailValidSet_eq_prod_sorted,
    colSecureCount]

/-- Exact column-factoring formula for the number of secure decoding orders:
`(secureDecodingOrderSet N).card = ∑ s : Fin N → Fin N, ∏ m : Fin N, colSecureCount N m s`. -/
theorem card_secureDecodingOrderSet_eq_sum (N : ℕ) :
    (secureDecodingOrderSet N).card =
      ∑ s : Fin N → Fin N, ∏ m : Fin N, colSecureCount N m s := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun D : DecodingOrder N ↦ fun n ↦ (D n).symm n)
    (s := secureDecodingOrderSet N) (t := (Finset.univ : Finset (Fin N → Fin N)))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [hfib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hpi :
      (secureDecodingOrderSet N).filter (fun D ↦ (fun n ↦ (D n).symm n) = s) =
        Fintype.piFinset (fun m ↦ colSecureSet m s) := by
    ext D
    simp only [Finset.mem_filter, mem_secureDecodingOrderSet_iff, isSecureDecodingOrder_def,
      Fintype.mem_piFinset, mem_colSecureSet_iff, funext_iff]
    constructor
    · rintro ⟨hsec, hs⟩ m
      refine ⟨hs m, fun n hmn ↦ ?_⟩
      rw [← hs n]
      exact hsec hmn
    · intro h
      refine ⟨fun m n hmn ↦ ?_, fun n ↦ (h n).1⟩
      rw [(h n).1]
      exact (h m).2 n hmn
  rw [hpi, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun m _ ↦ card_colSecureSet N m s

private def sumOverTuples (N : ℕ) : (k : ℕ) → ((Fin k → Fin N) → ℕ) → ℕ
  | 0, f => f finZeroElim
  | k + 1, f =>
    ((List.finRange N).map fun a ↦ sumOverTuples N k (fun s' ↦ f (Fin.cons a s'))).sum

private lemma sum_fun_fin_succ {n : ℕ} {α : Type*} [Fintype α]
    (f : (Fin (n + 1) → α) → ℕ) :
    ∑ s : Fin (n + 1) → α, f s = ∑ a : α, ∑ s' : Fin n → α, f (Fin.cons a s') := by
  classical
  rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).symm f
    (fun p ↦ f (Fin.cons p.1 p.2)) (fun s ↦ by simp)]
  exact Fintype.sum_prod_type _

private lemma sum_eq_sumOverTuples (N : ℕ) :
    ∀ (k : ℕ) (f : (Fin k → Fin N) → ℕ), ∑ s : Fin k → Fin N, f s = sumOverTuples N k f
  | 0, f => by
    rw [Fintype.sum_unique]
    rfl
  | k + 1, f => by
    rw [sum_fun_fin_succ, Fin.sum_univ_def]
    simp_rw [sum_eq_sumOverTuples N k]
    rfl

private lemma card_secureDecodingOrderSet_eq_computable (N : ℕ) :
    (secureDecodingOrderSet N).card =
      sumOverTuples N N (fun s ↦ ((List.finRange N).map fun m ↦ colSecureCount N m s).prod) := by
  rw [card_secureDecodingOrderSet_eq_sum]
  simp_rw [Fin.prod_univ_def]
  exact sum_eq_sumOverTuples N N _

/-- Exact count of secure decoding orders for a two-user system (`1`). -/
theorem card_secureDecodingOrderSet_two : (secureDecodingOrderSet 2).card = 1 := by
  rw [card_secureDecodingOrderSet_eq_computable 2]
  decide

/-- Exact count of secure decoding orders for a three-user system (`12`). -/
theorem card_secureDecodingOrderSet_three : (secureDecodingOrderSet 3).card = 12 := by
  rw [card_secureDecodingOrderSet_eq_computable 3]
  decide

/-- For `2 ≤ N`, `conventionalOrder N` is not a secure decoding order. -/
theorem not_isSecureDecodingOrder_conventionalOrder {N : ℕ} (hN : 2 ≤ N) :
    ¬ IsSecureDecodingOrder (conventionalOrder N) := by
  intro hsec
  have h01 : (⟨0, by omega⟩ : Fin N) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
  have hlt := hsec h01
  rw [conventionalOrder_apply, conventionalOrder_apply] at hlt
  exact lt_irrefl _ hlt

/-- For `2 ≤ N`, the set of secure decoding orders is a strict subset of `Finset.univ`. -/
theorem secureDecodingOrderSet_ssubset_univ {N : ℕ} (hN : 2 ≤ N) :
    secureDecodingOrderSet N ⊂ Finset.univ := by
  refine Finset.ssubset_univ_iff.mpr ?_
  intro huniv
  have hmem : conventionalOrder N ∈ secureDecodingOrderSet N := by
    rw [huniv]
    exact Finset.mem_univ _
  rw [mem_secureDecodingOrderSet_iff] at hmem
  exact not_isSecureDecodingOrder_conventionalOrder hN hmem

/-- Exact count of secure decoding orders for a four-user system (`3036`). -/
theorem card_secureDecodingOrderSet_four : (secureDecodingOrderSet 4).card = 3036 := by
  rw [card_secureDecodingOrderSet_eq_computable 4]
  decide

end SecureDecodingOrderCounts

end Papers.arxiv_2103_16478
