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

public import Papers.arxiv_2103_16478.FavourableOrders

/-!
# Compiled-Source Discrepancy Witnesses and Sharp Repairs (`arXiv:2103.16478v1`)

Machine-checked counterexamples on genuine `IsPhysicalNoma` configurations witnessing the three
compiled mathematical discrepancies in Sapna Thapar, Deepak Mishra, and Ravikant Saini,
*Decoding Orders for Securing Untrusted NOMA* (`arXiv:2103.16478v1`, `Letter_Round3.tex`),
together with sharp repaired formulations:

1. **Section 3.3, Eq. (5) (``, lines 130–132)**: Eq. (5) omits the channel power gains
   `|h_m|^2` and `|h_n|^2` multiplying the interference terms on the left-hand side. Concrete
   `IsPhysicalNoma 2` examples (`eq5CounterexampleForward` and `eq5CounterexampleBackward`) witness
   that neither implication holds in general between literal Eq. (5) and `γ^o_{nm} < γ^o_{nn}`;
   the exact equivalence is `sinr_lt_sinr_iff_ratio`.
2. **Section 3.3, Theorem 1 (``, lines 125–127)**: Under `m < n` and
   `(D m).symm n < (D n).symm n`, positive secrecy rate for user `n` against user `m` admits a
   nonnegative normalized power allocation if and only if
   `1 / (ρₜ * g n) - 1 / (ρₜ * g m) < 1 - ζ`. No nonnegative normalized power allocation succeeds
   when `1 - ζ ≤ 1 / (ρₜ * g n) - 1 / (ρₜ * g m)` (`not_exists_nonneg_pa_sinr_lt_self_of_ge`)
   or when `ζ = 1` (`not_exists_nonneg_pa_zeta_one`, `zetaOneTwoUserNoma`). On
   `infeasibleTwoUserNoma`, user `1` has zero secrecy rate under every decoding order `D` and
   every nonnegative (hence also positive) normalized power allocation
   (`not_exists_isPhysicalNoma_infeasibleTwoUserNoma_all_orders`,
   `secrecyRate_infeasibleTwoUserNoma_eq_zero_of_nonneg_pa`,
   `not_exists_isPhysicalNoma_secrecyRate_pos_two`), directly refuting Theorem 1's claim
   (`not_forall_theorem1_secrecyRate_pos`, `not_forall_theorem1_pa_secrecyRate_pos`).
3. **Section 4.1 (`Letter_Round3.tex`, line 173)**: Defining `O` literally as those orders in
   `S` where *no* user decodes itself last makes `O = ∅` for all `N ≥ 1`
   (`literalNonFavourableSet_eq_empty`) because `D 0 (Fin.last _) = 0` on every `D ∈ S`, breaking
   `L ∪ O = S` for `N ≥ 3`. Moreover, on the repaired complement `S \ L`, arbitrary pairs
   `(D_O ∈ S \ L, D_L ∈ L)` need not satisfy `R_{sn}(D_O) ≤ R_{sn}(D_L)`, as witnessed on a
   `C1`-feasible `IsPhysicalNoma 3` system (`sec41CounterexampleNoma_secrecyRate_fav_lt_nonFav`),
   whereas last-stage projection `toLastStageOrder D_O` and the `OP` maximum over `L` dominate
   `S \ L` (`secrecyRate_le_toLastStageOrder`,
   `optimalMinSecrecyRateOn_nonFavourable_le_favourable`).

## Main declarations

- **Eq. (5) discrepancies**: `Papers.arxiv_2103_16478.eq5LHS`, `Papers.arxiv_2103_16478.eq5RHS`,
  `Papers.arxiv_2103_16478.eq5CounterexampleForward`,
  `Papers.arxiv_2103_16478.eq5CounterexampleForward_sinr_lt`,
  `Papers.arxiv_2103_16478.eq5CounterexampleForward_not_eq5`,
  `Papers.arxiv_2103_16478.eq5CounterexampleBackward`,
  `Papers.arxiv_2103_16478.eq5CounterexampleBackward_eq5`,
  `Papers.arxiv_2103_16478.eq5CounterexampleBackward_not_sinr_lt`.
- **Theorem 1 infeasibility for nonnegative PA and `ζ = 1`**:
  `Papers.arxiv_2103_16478.not_exists_nonneg_pa_sinr_lt_self_of_ge`,
  `Papers.arxiv_2103_16478.not_exists_nonneg_pa_zeta_one`,
  `Papers.arxiv_2103_16478.not_exists_nonneg_pa_infeasibleTwoUserNoma`,
  `Papers.arxiv_2103_16478.not_exists_nonneg_pa_infeasibleTwoUserNoma_all_orders`,
  `Papers.arxiv_2103_16478.not_exists_isPhysicalNoma_infeasibleTwoUserNoma_all_orders`,
  `Papers.arxiv_2103_16478.secrecyRate_infeasibleTwoUserNoma_eq_zero_of_nonneg_pa`,
  `Papers.arxiv_2103_16478.not_exists_nonneg_pa_secrecyRate_pos_two`,
  `Papers.arxiv_2103_16478.infeasibleTwoUserNoma_secrecyRate_eq_zero`,
  `Papers.arxiv_2103_16478.isPhysicalNoma_infeasibleTwoUserNoma_secrecyRate_eq_zero`,
  `Papers.arxiv_2103_16478.not_exists_isPhysicalNoma_secrecyRate_pos_two`,
  `Papers.arxiv_2103_16478.not_forall_theorem1_secrecyRate_pos`,
  `Papers.arxiv_2103_16478.not_forall_theorem1_pa_secrecyRate_pos`,
  `Papers.arxiv_2103_16478.zetaOneTwoUserNoma`,
  `Papers.arxiv_2103_16478.not_exists_isPhysicalNoma_zetaOneTwoUserNoma`.
- **Section 4.1 (`O` and pairwise dominance)**:
  `Papers.arxiv_2103_16478.literalNonFavourableSet`,
  `Papers.arxiv_2103_16478.literalNonFavourableSet_eq_empty`,
  `Papers.arxiv_2103_16478.favourableDecodingOrderSet_union_literal_ne_secure`,
  `Papers.arxiv_2103_16478.orderNonFavThree`, `Papers.arxiv_2103_16478.orderFavThree`,
  `Papers.arxiv_2103_16478.sec41CounterexampleNoma`,
  `Papers.arxiv_2103_16478.orderNonFavThree_mem_nonFavourable`,
  `Papers.arxiv_2103_16478.orderFavThree_mem_favourable`,
  `Papers.arxiv_2103_16478.sec41CounterexampleNoma_C1_nonFav`,
  `Papers.arxiv_2103_16478.sec41CounterexampleNoma_C1_fav`,
  `Papers.arxiv_2103_16478.sec41CounterexampleNoma_secrecyRate_fav_lt_nonFav`.

## Source correspondence

All references are to `Letter_Round3.tex` (`arXiv:2103.16478v1`):
- Section 3.3, Eq. (5) (``, lines 130–132): `eq5LHS`, `eq5RHS`,
  `eq5CounterexampleForward_*`, `eq5CounterexampleBackward_*`.
- Section 3.3, Theorem 1 (``, lines 125–127):
  `not_exists_nonneg_pa_sinr_lt_self_of_ge`, `not_exists_nonneg_pa_zeta_one`,
  `not_exists_isPhysicalNoma_infeasibleTwoUserNoma_all_orders`,
  `not_exists_isPhysicalNoma_secrecyRate_pos_two`,
  `not_forall_theorem1_secrecyRate_pos`, `not_forall_theorem1_pa_secrecyRate_pos`,
  `zetaOneTwoUserNoma`, `not_exists_isPhysicalNoma_zetaOneTwoUserNoma`.
- Section 4.1 (line 173, definition of `O` and pairwise dominance): `literalNonFavourableSet`,
  `literalNonFavourableSet_eq_empty`, `favourableDecodingOrderSet_union_literal_ne_secure`,
  `sec41CounterexampleNoma_secrecyRate_fav_lt_nonFav`.

## Formalization Notes

See `README.md#formalization-notes` for full prose explanations and repaired statements for
all three items above.
-/

@[expose] public section

namespace Papers.arxiv_2103_16478

open scoped BigOperators

/-! ### Section 3.3, Eq. (5) Counterexamples -/

section Eq5Counterexamples

/-- Literal left-hand side of Eq. (5) (``) in `Letter_Round3.tex`
(`arXiv:2103.16478v1`), omitting the channel power gain factors `|h_m|^2` and `|h_n|^2` on the
interference sums. -/
noncomputable def eq5LHS {N : ℕ} (α : Fin N → ℝ) (ζ ρₜ : ℝ) (D : DecodingOrder N)
    (n m : Fin N) : ℝ :=
  (interferenceFactor α ζ (D m) n + 1 / ρₜ) / (interferenceFactor α ζ (D n) n + 1 / ρₜ)

/-- Definitional unfolding of `eq5LHS`. -/
theorem eq5LHS_def {N : ℕ} (α : Fin N → ℝ) (ζ ρₜ : ℝ) (D : DecodingOrder N) (n m : Fin N) :
    eq5LHS α ζ ρₜ D n m =
      (interferenceFactor α ζ (D m) n + 1 / ρₜ) /
        (interferenceFactor α ζ (D n) n + 1 / ρₜ) := rfl

/-- Right-hand side `|h_m|^2 / |h_n|^2` of Eq. (5) (``). -/
noncomputable def eq5RHS {N : ℕ} (g : Fin N → ℝ) (n m : Fin N) : ℝ := g m / g n

/-- Definitional unfolding of `eq5RHS`. -/
theorem eq5RHS_def {N : ℕ} (g : Fin N → ℝ) (n m : Fin N) : eq5RHS g n m = g m / g n := rfl

/-- Physical two-user NOMA configuration where `C.sinr secureTwoUserOrder 1 0 < C.sinr
secureTwoUserOrder 1 1` holds while the literal Eq. (5) inequality fails. -/
noncomputable def eq5CounterexampleForward : DownlinkNoma 2 where
  channelGain i := if i.1 = 0 then (2 : ℂ) else (1 : ℂ)
  powerAlloc i := if i.1 = 0 then 4 / 5 else 1 / 5
  txPower := 1
  noiseVar := 1
  sicFactor := 0

/-- Physical validity witness for `eq5CounterexampleForward`. -/
instance instIsPhysicalNomaEq5CounterexampleForward :
    IsPhysicalNoma eq5CounterexampleForward where
  channelGain_gainSq_strictAnti a b hab := by
    fin_cases a <;> fin_cases b <;> simp_all [eq5CounterexampleForward]
  channelGain_ne_zero i := by
    fin_cases i <;> simp [eq5CounterexampleForward]
  powerAlloc_pos i := by
    fin_cases i <;> norm_num [eq5CounterexampleForward]
  powerAlloc_sum := by
    norm_num [eq5CounterexampleForward]
  txPower_pos := by norm_num [eq5CounterexampleForward]
  noiseVar_pos := by norm_num [eq5CounterexampleForward]
  sicFactor_nonneg := by norm_num [eq5CounterexampleForward]
  sicFactor_le_one := by norm_num [eq5CounterexampleForward]

private lemma eq5Forward_eval :
    eq5CounterexampleForward.gainSq 0 = 4 ∧ eq5CounterexampleForward.gainSq 1 = 1 ∧
      eq5CounterexampleForward.powerAlloc 0 = 4 / 5 ∧
      eq5CounterexampleForward.powerAlloc 1 = 1 / 5 ∧
      eq5CounterexampleForward.snr = 1 ∧ eq5CounterexampleForward.sicFactor = 0 := by
  rw [DownlinkNoma.gainSq_def, DownlinkNoma.gainSq_def, DownlinkNoma.snr_def]
  have h0 : eq5CounterexampleForward.channelGain 0 = (2 : ℂ) := rfl
  have h1 : eq5CounterexampleForward.channelGain 1 = (1 : ℂ) := rfl
  have hp0 : eq5CounterexampleForward.powerAlloc 0 = 4 / 5 := rfl
  have hp1 : eq5CounterexampleForward.powerAlloc 1 = 1 / 5 := rfl
  have htx : eq5CounterexampleForward.txPower = 1 := rfl
  have hnv : eq5CounterexampleForward.noiseVar = 1 := rfl
  have hζ : eq5CounterexampleForward.sicFactor = 0 := rfl
  simp only [h0, h1, hp0, hp1, htx, hnv, hζ]
  norm_num

private lemma secureTwoUserOrder_decoded_one :
    decodedBefore (secureTwoUserOrder 0) 1 = ∅ ∧
      decodedAfter (secureTwoUserOrder 0) 1 = {0} ∧
      decodedBefore (secureTwoUserOrder 1) 1 = {0} ∧
      decodedAfter (secureTwoUserOrder 1) 1 = ∅ := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Under `eq5CounterexampleForward` and `secureTwoUserOrder`, the weaker user strictly outperforms
the stronger user's eavesdropping SINR (`γ^o_{10} < γ^o_{11}`). -/
theorem eq5CounterexampleForward_sinr_lt :
    eq5CounterexampleForward.sinr secureTwoUserOrder 1 0 <
      eq5CounterexampleForward.sinr secureTwoUserOrder 1 1 := by
  rw [DownlinkNoma.sinr_def, DownlinkNoma.sinr_def, sinr_def, sinr_def, interferenceFactor_def,
    interferenceFactor_def]
  rcases secureTwoUserOrder_decoded_one with ⟨hb0, ha0, hb1, ha1⟩
  rcases eq5Forward_eval with ⟨hg0, hg1, hp0, hp1, hsnr, hζ⟩
  rw [hb0, ha0, hb1, ha1]
  simp only [Finset.sum_empty, Finset.sum_singleton, hg0, hg1, hp0, hp1, hsnr, hζ]
  norm_num

/-- On `eq5CounterexampleForward`, the literal Eq. (5) inequality fails (`9 / 5 < 4`). -/
theorem eq5CounterexampleForward_not_eq5 :
    ¬ eq5RHS eq5CounterexampleForward.gainSq 1 0 <
      eq5LHS eq5CounterexampleForward.powerAlloc eq5CounterexampleForward.sicFactor
        eq5CounterexampleForward.snr secureTwoUserOrder 1 0 := by
  rw [eq5RHS_def, eq5LHS_def, interferenceFactor_def, interferenceFactor_def]
  rcases secureTwoUserOrder_decoded_one with ⟨hb0, ha0, hb1, ha1⟩
  rcases eq5Forward_eval with ⟨hg0, hg1, hp0, _, hsnr, hζ⟩
  rw [hb0, ha0, hb1, ha1]
  simp only [Finset.sum_empty, Finset.sum_singleton, hg0, hg1, hp0, hsnr, hζ]
  norm_num

/-- Physical two-user NOMA configuration where literal Eq. (5) holds (`8 / 3 > 9 / 4`) while the
weaker user's self-SINR is strictly smaller than the stronger user's eavesdropping SINR
(`25 / 12 < 75 / 31`). -/
noncomputable def eq5CounterexampleBackward : DownlinkNoma 2 where
  channelGain i := if i.1 = 0 then (3 / 4 : ℂ) else (1 / 2 : ℂ)
  powerAlloc i := if i.1 = 0 then 1 / 6 else 5 / 6
  txPower := 10
  noiseVar := 1
  sicFactor := 0

/-- Physical validity witness for `eq5CounterexampleBackward`. -/
instance instIsPhysicalNomaEq5CounterexampleBackward :
    IsPhysicalNoma eq5CounterexampleBackward where
  channelGain_gainSq_strictAnti a b hab := by
    fin_cases a <;> fin_cases b <;> simp_all [eq5CounterexampleBackward]; norm_num
  channelGain_ne_zero i := by
    fin_cases i <;> simp [eq5CounterexampleBackward]
  powerAlloc_pos i := by
    fin_cases i <;> norm_num [eq5CounterexampleBackward]
  powerAlloc_sum := by
    norm_num [eq5CounterexampleBackward]
  txPower_pos := by norm_num [eq5CounterexampleBackward]
  noiseVar_pos := by norm_num [eq5CounterexampleBackward]
  sicFactor_nonneg := by norm_num [eq5CounterexampleBackward]
  sicFactor_le_one := by norm_num [eq5CounterexampleBackward]

private lemma eq5Backward_eval :
    eq5CounterexampleBackward.gainSq 0 = 9 / 16 ∧ eq5CounterexampleBackward.gainSq 1 = 1 / 4 ∧
      eq5CounterexampleBackward.powerAlloc 0 = 1 / 6 ∧
      eq5CounterexampleBackward.powerAlloc 1 = 5 / 6 ∧
      eq5CounterexampleBackward.snr = 10 ∧ eq5CounterexampleBackward.sicFactor = 0 := by
  rw [DownlinkNoma.gainSq_def, DownlinkNoma.gainSq_def, DownlinkNoma.snr_def]
  have h0 : eq5CounterexampleBackward.channelGain 0 = (3 / 4 : ℂ) := rfl
  have h1 : eq5CounterexampleBackward.channelGain 1 = (1 / 2 : ℂ) := rfl
  have hp0 : eq5CounterexampleBackward.powerAlloc 0 = 1 / 6 := rfl
  have hp1 : eq5CounterexampleBackward.powerAlloc 1 = 5 / 6 := rfl
  have htx : eq5CounterexampleBackward.txPower = 10 := rfl
  have hnv : eq5CounterexampleBackward.noiseVar = 1 := rfl
  have hζ : eq5CounterexampleBackward.sicFactor = 0 := rfl
  simp only [h0, h1, hp0, hp1, htx, hnv, hζ]
  have hn0 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by
    have hr : (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by norm_num
    rw [hr, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hn1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    have hr : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hr, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  rw [hn0, hn1]
  norm_num

/-- On `eq5CounterexampleBackward`, the literal Eq. (5) inequality holds (`9 / 4 < 8 / 3`). -/
theorem eq5CounterexampleBackward_eq5 :
    eq5RHS eq5CounterexampleBackward.gainSq 1 0 <
      eq5LHS eq5CounterexampleBackward.powerAlloc eq5CounterexampleBackward.sicFactor
        eq5CounterexampleBackward.snr secureTwoUserOrder 1 0 := by
  rw [eq5RHS_def, eq5LHS_def, interferenceFactor_def, interferenceFactor_def]
  rcases secureTwoUserOrder_decoded_one with ⟨hb0, ha0, hb1, ha1⟩
  rcases eq5Backward_eval with ⟨hg0, hg1, hp0, _, hsnr, hζ⟩
  rw [hb0, ha0, hb1, ha1]
  simp only [Finset.sum_empty, Finset.sum_singleton, hg0, hg1, hp0, hsnr, hζ]
  norm_num

/-- On `eq5CounterexampleBackward`, the weaker user fails security (`γ^o_{11} < γ^o_{10}`),
disproving the backward direction of literal Eq. (5). -/
theorem eq5CounterexampleBackward_not_sinr_lt :
    ¬ eq5CounterexampleBackward.sinr secureTwoUserOrder 1 0 <
      eq5CounterexampleBackward.sinr secureTwoUserOrder 1 1 := by
  rw [DownlinkNoma.sinr_def, DownlinkNoma.sinr_def, sinr_def, sinr_def, interferenceFactor_def,
    interferenceFactor_def]
  rcases secureTwoUserOrder_decoded_one with ⟨hb0, ha0, hb1, ha1⟩
  rcases eq5Backward_eval with ⟨hg0, hg1, hp0, hp1, hsnr, hζ⟩
  rw [hb0, ha0, hb1, ha1]
  simp only [Finset.sum_empty, Finset.sum_singleton, hg0, hg1, hp0, hp1, hsnr, hζ]
  norm_num

end Eq5Counterexamples

/-! ### Section 3.3, Theorem 1 Nonnegative-PA and `ζ = 1` Counterexamples -/

section Theorem1Counterexamples

private lemma interferenceFactor_eq_sic_sum_add_ce {N : ℕ} (α : Fin N → ℝ) (ζ : ℝ)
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

/-- Strengthening `not_exists_pa_sinr_lt_self_of_ge` to arbitrary nonnegative normalized power
allocations (`0 ≤ α p`): whenever `1 - ζ ≤ 1 / (ρₜ * g n) - 1 / (ρₜ * g m)`, no nonnegative
normalized power allocation achieves `sinr g α ζ ρₜ D n m < sinr g α ζ ρₜ D n n`. -/
theorem not_exists_nonneg_pa_sinr_lt_self_of_ge {N : ℕ} {g : Fin N → ℝ} {ζ ρₜ : ℝ}
    {D : DecodingOrder N} {m n : Fin N} (hmn : m < n) (hg : StrictAnti g) (hgn : 0 < g n)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρₜ)
    (hinfeas : 1 - ζ ≤ 1 / (ρₜ * g n) - 1 / (ρₜ * g m)) :
    ¬ ∃ α : Fin N → ℝ, (∀ p, 0 ≤ α p) ∧ (∑ p, α p = 1) ∧
      sinr g α ζ ρₜ D n m < sinr g α ζ ρₜ D n n := by
  have hgm : 0 < g m := hgn.trans (hg hmn)
  rintro ⟨α, hα_nonneg, hα_sum, hsinr⟩
  have hαn_pos : 0 < α n := by
    by_contra hle
    have hαn0 : α n = 0 := le_antisymm (not_lt.mp hle) (hα_nonneg n)
    have hsnn : sinr g α ζ ρₜ D n n = 0 := by
      rw [sinr_def, hαn0]
      simp
    have hsnm : 0 ≤ sinr g α ζ ρₜ D n m := by
      rw [sinr_def]
      exact div_nonneg (mul_nonneg (hα_nonneg n) hgm.le)
        (add_nonneg (mul_nonneg (interferenceFactor_nonneg hα_nonneg hζ0 (D m) n) hgm.le)
          (one_div_nonneg.mpr hρ.le))
    rw [hsnn] at hsinr
    exact not_lt_of_ge hsnm hsinr
  rw [sinr_lt_sinr_iff_interferenceFactor hgm hgn hα_nonneg hαn_pos hζ0 hρ] at hsinr
  have hdiff :
      1 / (ρₜ * g n) - 1 / (ρₜ * g m) <
        (1 - ζ) * ((∑ j ∈ decodedAfter (D m) n, α j) -
          (∑ j ∈ decodedAfter (D n) n, α j)) := by
    have hIm := interferenceFactor_eq_sic_sum_add_ce α ζ (D m) n
    have hIn := interferenceFactor_eq_sic_sum_add_ce α ζ (D n) n
    linarith
  have hAm_le : ∑ j ∈ decodedAfter (D m) n, α j ≤ 1 := by
    calc
      ∑ j ∈ decodedAfter (D m) n, α j ≤ ∑ p : Fin N, α p :=
        Finset.sum_le_univ_sum_of_nonneg hα_nonneg
      _ = 1 := hα_sum
  have hAn_nonneg : 0 ≤ ∑ j ∈ decodedAfter (D n) n, α j :=
    Finset.sum_nonneg fun j _ ↦ hα_nonneg j
  have hsub_le : (∑ j ∈ decodedAfter (D m) n, α j) - (∑ j ∈ decodedAfter (D n) n, α j) ≤ 1 := by
    linarith
  have hmul_le :
      (1 - ζ) * ((∑ j ∈ decodedAfter (D m) n, α j) - (∑ j ∈ decodedAfter (D n) n, α j)) ≤
        1 - ζ := by
    nlinarith [sub_nonneg.mpr hζ1]
  exact absurd (lt_of_lt_of_le hdiff hmul_le) (not_lt_of_ge hinfeas)

/-- At `ζ = 1` (totally unsuccessful SIC, explicitly included in `0 ≤ ζ ≤ 1` in Section 2.1), no
decoding order and no nonnegative normalized power allocation can secure a weaker user `n` against
a stronger user `m < n`. -/
theorem not_exists_nonneg_pa_zeta_one {N : ℕ} {g : Fin N → ℝ} {ρₜ : ℝ} (D : DecodingOrder N)
    {m n : Fin N} (hmn : m < n) (hg : StrictAnti g) (hgn : 0 < g n) (hρ : 0 < ρₜ) :
    ¬ ∃ α : Fin N → ℝ, (∀ p, 0 ≤ α p) ∧ (∑ p, α p = 1) ∧
      sinr g α 1 ρₜ D n m < sinr g α 1 ρₜ D n n := by
  have hgm : 0 < g m := hgn.trans (hg hmn)
  have h1 : ρₜ * g n < ρₜ * g m := mul_lt_mul_of_pos_left (hg hmn) hρ
  have h2 : 0 < ρₜ * g n := mul_pos hρ hgn
  have hinfeas : (1 : ℝ) - 1 ≤ 1 / (ρₜ * g n) - 1 / (ρₜ * g m) := by
    have hgap : 0 < 1 / (ρₜ * g n) - 1 / (ρₜ * g m) :=
      sub_pos.mpr (one_div_lt_one_div_of_lt h2 h1)
    linarith
  exact not_exists_nonneg_pa_sinr_lt_self_of_ge hmn hg hgn (by norm_num) (by norm_num) hρ hinfeas

private lemma infeasibleTwoUserNoma_gap_ge :
    1 - infeasibleTwoUserNoma.sicFactor ≤
      1 / (infeasibleTwoUserNoma.snr * infeasibleTwoUserNoma.gainSq 1) -
        1 / (infeasibleTwoUserNoma.snr * infeasibleTwoUserNoma.gainSq 0) := by
  rw [DownlinkNoma.snr_def, DownlinkNoma.gainSq_def, DownlinkNoma.gainSq_def]
  have h0 : infeasibleTwoUserNoma.channelGain 0 = (2 : ℂ) := rfl
  have h1 : infeasibleTwoUserNoma.channelGain 1 = (1 : ℂ) := rfl
  have htx : infeasibleTwoUserNoma.txPower = 1 := rfl
  have hnv : infeasibleTwoUserNoma.noiseVar = 1 := rfl
  have hζ : infeasibleTwoUserNoma.sicFactor = 1 / 2 := rfl
  simp only [h0, h1, htx, hnv, hζ]
  norm_num

/-- Even allowing boundary zero power allocations (`0 ≤ α p`), no normalized power allocation
secures the weaker user on top of `infeasibleTwoUserNoma` under `secureTwoUserOrder`. -/
theorem not_exists_nonneg_pa_infeasibleTwoUserNoma :
    ¬ ∃ α : Fin 2 → ℝ, (∀ p, 0 ≤ α p) ∧ (∑ p, α p = 1) ∧
      sinr infeasibleTwoUserNoma.gainSq α infeasibleTwoUserNoma.sicFactor
        infeasibleTwoUserNoma.snr secureTwoUserOrder 1 0 <
      sinr infeasibleTwoUserNoma.gainSq α infeasibleTwoUserNoma.sicFactor
        infeasibleTwoUserNoma.snr secureTwoUserOrder 1 1 :=
  not_exists_nonneg_pa_sinr_lt_self_of_ge (by decide : (0 : Fin 2) < 1)
    (IsPhysicalNoma.gainSq_strictAnti infeasibleTwoUserNoma)
    (IsPhysicalNoma.gainSq_pos infeasibleTwoUserNoma 1) IsPhysicalNoma.sicFactor_nonneg
    IsPhysicalNoma.sicFactor_le_one (IsPhysicalNoma.snr_pos infeasibleTwoUserNoma)
    infeasibleTwoUserNoma_gap_ge

/-- Extending `not_exists_nonneg_pa_infeasibleTwoUserNoma` to all decoding orders: no nonnegative
normalized power allocation achieves `sinr ... D 1 0 < sinr ... D 1 1` on top of
`infeasibleTwoUserNoma` under *any* decoding order `D : DecodingOrder 2`. -/
theorem not_exists_nonneg_pa_infeasibleTwoUserNoma_all_orders (D : DecodingOrder 2) :
    ¬ ∃ α : Fin 2 → ℝ, (∀ p, 0 ≤ α p) ∧ (∑ p, α p = 1) ∧
      sinr infeasibleTwoUserNoma.gainSq α infeasibleTwoUserNoma.sicFactor
        infeasibleTwoUserNoma.snr D 1 0 <
      sinr infeasibleTwoUserNoma.gainSq α infeasibleTwoUserNoma.sicFactor
        infeasibleTwoUserNoma.snr D 1 1 :=
  not_exists_nonneg_pa_sinr_lt_self_of_ge (by decide : (0 : Fin 2) < 1)
    (IsPhysicalNoma.gainSq_strictAnti infeasibleTwoUserNoma)
    (IsPhysicalNoma.gainSq_pos infeasibleTwoUserNoma 1) IsPhysicalNoma.sicFactor_nonneg
    IsPhysicalNoma.sicFactor_le_one (IsPhysicalNoma.snr_pos infeasibleTwoUserNoma)
    infeasibleTwoUserNoma_gap_ge

/-- Extending `not_exists_isPhysicalNoma_sinr_lt_self_two` to all decoding orders: no physical
two-user NOMA system sharing the channel gains, transmit power, noise variance, and SIC factor of
`infeasibleTwoUserNoma` achieves a strictly higher self-SINR than eavesdropping SINR for user `1`
under *any* decoding order `D : DecodingOrder 2`. -/
theorem not_exists_isPhysicalNoma_infeasibleTwoUserNoma_all_orders (D : DecodingOrder 2) :
    ¬ ∃ C : DownlinkNoma 2, IsPhysicalNoma C ∧
      C.channelGain = infeasibleTwoUserNoma.channelGain ∧
      C.txPower = infeasibleTwoUserNoma.txPower ∧
      C.noiseVar = infeasibleTwoUserNoma.noiseVar ∧
      C.sicFactor = infeasibleTwoUserNoma.sicFactor ∧
      C.sinr D 1 0 < C.sinr D 1 1 := by
  rintro ⟨C, hphys, hch, htx, hnoise, hsic, hsinr⟩
  have hgain : C.gainSq = infeasibleTwoUserNoma.gainSq := by
    ext k
    rw [DownlinkNoma.gainSq_def, DownlinkNoma.gainSq_def, hch]
  have hsnr : C.snr = infeasibleTwoUserNoma.snr := by
    rw [DownlinkNoma.snr_def, DownlinkNoma.snr_def, htx, hnoise]
  refine not_exists_pa_sinr_lt_self_of_ge (D := D) (m := (0 : Fin 2)) (n := (1 : Fin 2))
    (by decide) (IsPhysicalNoma.gainSq_strictAnti infeasibleTwoUserNoma)
    (IsPhysicalNoma.gainSq_pos infeasibleTwoUserNoma 1) IsPhysicalNoma.sicFactor_nonneg
    IsPhysicalNoma.sicFactor_le_one (IsPhysicalNoma.snr_pos infeasibleTwoUserNoma)
    infeasibleTwoUserNoma_gap_ge ⟨C.powerAlloc, @IsPhysicalNoma.powerAlloc_pos 2 C hphys,
      @IsPhysicalNoma.powerAlloc_sum 2 C hphys, ?_⟩
  rw [DownlinkNoma.sinr_def, DownlinkNoma.sinr_def, hgain, hsnr, hsic] at hsinr
  exact hsinr

/-- Under every decoding order `D : DecodingOrder 2` and every nonnegative (hence also positive)
normalized power allocation `α` (`0 ≤ α p`, `∑ p, α p = 1`), user `1` has zero secrecy rate on
`infeasibleTwoUserNoma`'s channel gains, SIC factor, and transmit SNR. -/
theorem secrecyRate_infeasibleTwoUserNoma_eq_zero_of_nonneg_pa (D : DecodingOrder 2)
    {α : Fin 2 → ℝ} (hα0 : ∀ p, 0 ≤ α p) (hα1 : ∑ p, α p = 1) :
    secrecyRate infeasibleTwoUserNoma.gainSq α infeasibleTwoUserNoma.sicFactor
      infeasibleTwoUserNoma.snr D 1 = 0 := by
  refine le_antisymm (not_lt.mp fun hpos ↦ ?_) (secrecyRate_nonneg _ _ _ _ _ 1)
  have hsinr_nonneg :
      ∀ m : Fin 2, 0 ≤ sinr infeasibleTwoUserNoma.gainSq α infeasibleTwoUserNoma.sicFactor
        infeasibleTwoUserNoma.snr D 1 m :=
    sinr_nonneg (fun k ↦ (IsPhysicalNoma.gainSq_pos infeasibleTwoUserNoma k).le) hα0
      IsPhysicalNoma.sicFactor_nonneg (IsPhysicalNoma.snr_pos infeasibleTwoUserNoma).le D 1
  have hlt :=
    (secrecyRate_pos_iff_forall_sinr_lt (by decide) hsinr_nonneg).mp hpos 0 (by decide)
  exact not_exists_nonneg_pa_infeasibleTwoUserNoma_all_orders D ⟨α, hα0, hα1, hlt⟩

/-- No nonnegative normalized power allocation achieves strictly positive secrecy rate for user `1`
on top of `infeasibleTwoUserNoma` under *any* decoding order `D : DecodingOrder 2`. -/
theorem not_exists_nonneg_pa_secrecyRate_pos_two (D : DecodingOrder 2) :
    ¬ ∃ α : Fin 2 → ℝ, (∀ p, 0 ≤ α p) ∧ (∑ p, α p = 1) ∧
      0 < secrecyRate infeasibleTwoUserNoma.gainSq α infeasibleTwoUserNoma.sicFactor
        infeasibleTwoUserNoma.snr D 1 := by
  rintro ⟨α, hα0, hα1, hpos⟩
  have hzero :
      secrecyRate infeasibleTwoUserNoma.gainSq α infeasibleTwoUserNoma.sicFactor
        infeasibleTwoUserNoma.snr D 1 = 0 :=
    secrecyRate_infeasibleTwoUserNoma_eq_zero_of_nonneg_pa D hα0 hα1
  linarith

/-- `infeasibleTwoUserNoma` has zero secrecy rate for user `1` under every decoding order
`D : DecodingOrder 2`. -/
theorem infeasibleTwoUserNoma_secrecyRate_eq_zero (D : DecodingOrder 2) :
    infeasibleTwoUserNoma.secrecyRate D 1 = 0 := by
  rw [DownlinkNoma.secrecyRate_def]
  exact secrecyRate_infeasibleTwoUserNoma_eq_zero_of_nonneg_pa D
    (IsPhysicalNoma.powerAlloc_nonneg infeasibleTwoUserNoma)
    (IsPhysicalNoma.powerAlloc_sum (C := infeasibleTwoUserNoma))

/-- Every physical two-user NOMA system sharing the channel gains, transmit power, noise variance,
and SIC factor of `infeasibleTwoUserNoma` has zero secrecy rate for user `1` under every decoding
order `D : DecodingOrder 2`. -/
theorem isPhysicalNoma_infeasibleTwoUserNoma_secrecyRate_eq_zero (D : DecodingOrder 2)
    (C : DownlinkNoma 2) [IsPhysicalNoma C]
    (hch : C.channelGain = infeasibleTwoUserNoma.channelGain)
    (htx : C.txPower = infeasibleTwoUserNoma.txPower)
    (hnoise : C.noiseVar = infeasibleTwoUserNoma.noiseVar)
    (hsic : C.sicFactor = infeasibleTwoUserNoma.sicFactor) :
    C.secrecyRate D 1 = 0 := by
  have hgain : C.gainSq = infeasibleTwoUserNoma.gainSq := by
    ext k
    rw [DownlinkNoma.gainSq_def, DownlinkNoma.gainSq_def, hch]
  have hsnr : C.snr = infeasibleTwoUserNoma.snr := by
    rw [DownlinkNoma.snr_def, DownlinkNoma.snr_def, htx, hnoise]
  rw [DownlinkNoma.secrecyRate_def, hgain, hsnr, hsic]
  exact secrecyRate_infeasibleTwoUserNoma_eq_zero_of_nonneg_pa D
    (IsPhysicalNoma.powerAlloc_nonneg C) (IsPhysicalNoma.powerAlloc_sum (C := C))

/-- No physical two-user NOMA system sharing the channel gains, transmit power, noise variance,
and SIC factor of `infeasibleTwoUserNoma` achieves strictly positive secrecy rate for user `1`
under *any* decoding order `D : DecodingOrder 2`. -/
theorem not_exists_isPhysicalNoma_secrecyRate_pos_two (D : DecodingOrder 2) :
    ¬ ∃ C : DownlinkNoma 2, IsPhysicalNoma C ∧
      C.channelGain = infeasibleTwoUserNoma.channelGain ∧
      C.txPower = infeasibleTwoUserNoma.txPower ∧
      C.noiseVar = infeasibleTwoUserNoma.noiseVar ∧
      C.sicFactor = infeasibleTwoUserNoma.sicFactor ∧
      0 < C.secrecyRate D 1 := by
  rintro ⟨C, hphys, hch, htx, hnoise, hsic, hpos⟩
  have hzero : C.secrecyRate D 1 = 0 :=
    isPhysicalNoma_infeasibleTwoUserNoma_secrecyRate_eq_zero D C hch htx hnoise hsic
  linarith

/-- Direct refutation of Theorem 1 (``, `Letter_Round3.tex` lines 125–127):
even when `m < n` and `(D m).symm n < (D n).symm n` hold (as for `m = 0`, `n = 1`, and
`D = secureTwoUserOrder`), a physical NOMA configuration `C₀` need not admit any physical power
allocation yielding strictly positive secrecy rate `0 < C.secrecyRate D n`. -/
theorem not_forall_theorem1_secrecyRate_pos :
    ¬ ∀ (C₀ : DownlinkNoma 2) [IsPhysicalNoma C₀] (D : DecodingOrder 2) (m n : Fin 2),
      m < n → (D m).symm n < (D n).symm n →
      ∃ C : DownlinkNoma 2, IsPhysicalNoma C ∧
        C.channelGain = C₀.channelGain ∧
        C.txPower = C₀.txPower ∧
        C.noiseVar = C₀.noiseVar ∧
        C.sicFactor = C₀.sicFactor ∧
        0 < C.secrecyRate D n := by
  intro h
  have hstage : (secureTwoUserOrder 0).symm 1 < (secureTwoUserOrder 1).symm 1 := by decide
  exact not_exists_isPhysicalNoma_secrecyRate_pos_two secureTwoUserOrder
    (h infeasibleTwoUserNoma secureTwoUserOrder 0 1 (by decide) hstage)

/-- Direct PA-level refutation of Theorem 1: under the full hypotheses `m < n`,
`(D m).symm n < (D n).symm n`, strictly antitone positive channel gains `g`, `0 ≤ ζ ≤ 1`, and
`0 < ρₜ`, a positive normalized power allocation yielding `0 < secrecyRate g α ζ ρₜ D n` need
not exist. -/
theorem not_forall_theorem1_pa_secrecyRate_pos :
    ¬ ∀ (g : Fin 2 → ℝ) (ζ ρₜ : ℝ) (D : DecodingOrder 2) (m n : Fin 2),
      m < n → (D m).symm n < (D n).symm n →
      StrictAnti g → (∀ k, 0 < g k) → 0 ≤ ζ → ζ ≤ 1 → 0 < ρₜ →
      ∃ α : Fin 2 → ℝ, (∀ p, 0 < α p) ∧ (∑ p, α p = 1) ∧
        0 < secrecyRate g α ζ ρₜ D n := by
  intro h
  have hstage : (secureTwoUserOrder 0).symm 1 < (secureTwoUserOrder 1).symm 1 := by decide
  obtain ⟨α, hα_pos, hα_sum, hpos⟩ := h infeasibleTwoUserNoma.gainSq
    infeasibleTwoUserNoma.sicFactor infeasibleTwoUserNoma.snr secureTwoUserOrder 0 1
    (by decide) hstage (IsPhysicalNoma.gainSq_strictAnti infeasibleTwoUserNoma)
    (IsPhysicalNoma.gainSq_pos infeasibleTwoUserNoma) IsPhysicalNoma.sicFactor_nonneg
    IsPhysicalNoma.sicFactor_le_one (IsPhysicalNoma.snr_pos infeasibleTwoUserNoma)
  exact not_exists_nonneg_pa_secrecyRate_pos_two secureTwoUserOrder
    ⟨α, fun p ↦ (hα_pos p).le, hα_sum, hpos⟩

/-- Concrete high-SNR two-user physical NOMA configuration with `ζ = 1` (`Pₜ = 100`, `σ² = 1`),
demonstrating that Theorem 1's infeasibility also occurs at `ζ = 1` regardless of transmit SNR. -/
noncomputable def zetaOneTwoUserNoma : DownlinkNoma 2 where
  channelGain i := if i.1 = 0 then (2 : ℂ) else (1 : ℂ)
  powerAlloc _ := 1 / 2
  txPower := 100
  noiseVar := 1
  sicFactor := 1

/-- Physical validity witness for `zetaOneTwoUserNoma`. -/
instance instIsPhysicalNomaZetaOneTwoUserNoma : IsPhysicalNoma zetaOneTwoUserNoma where
  channelGain_gainSq_strictAnti a b hab := by
    fin_cases a <;> fin_cases b <;> simp_all [zetaOneTwoUserNoma]
  channelGain_ne_zero i := by
    fin_cases i <;> simp [zetaOneTwoUserNoma]
  powerAlloc_pos _ := by norm_num [zetaOneTwoUserNoma]
  powerAlloc_sum := by norm_num [zetaOneTwoUserNoma]
  txPower_pos := by norm_num [zetaOneTwoUserNoma]
  noiseVar_pos := by norm_num [zetaOneTwoUserNoma]
  sicFactor_nonneg := by norm_num [zetaOneTwoUserNoma]
  sicFactor_le_one := by norm_num [zetaOneTwoUserNoma]

/-- No physical two-user NOMA system with the channels, transmit power, noise variance, and
`ζ = 1` of `zetaOneTwoUserNoma` achieves strictly positive secrecy rate for the weaker user under
any decoding order `D`. -/
theorem not_exists_isPhysicalNoma_zetaOneTwoUserNoma (D : DecodingOrder 2) :
    ¬ ∃ C : DownlinkNoma 2, IsPhysicalNoma C ∧
      C.channelGain = zetaOneTwoUserNoma.channelGain ∧
      C.txPower = zetaOneTwoUserNoma.txPower ∧
      C.noiseVar = zetaOneTwoUserNoma.noiseVar ∧
      C.sicFactor = zetaOneTwoUserNoma.sicFactor ∧
      C.sinr D 1 0 < C.sinr D 1 1 := by
  rintro ⟨C, hphys, hch, htx, hnoise, hsic, hsinr⟩
  have hgain : C.gainSq = zetaOneTwoUserNoma.gainSq := by
    ext k
    rw [DownlinkNoma.gainSq_def, DownlinkNoma.gainSq_def, hch]
  have hsnr : C.snr = zetaOneTwoUserNoma.snr := by
    rw [DownlinkNoma.snr_def, DownlinkNoma.snr_def, htx, hnoise]
  have hζ1 : C.sicFactor = 1 := hsic
  refine not_exists_nonneg_pa_zeta_one D (by decide : (0 : Fin 2) < 1)
    (IsPhysicalNoma.gainSq_strictAnti zetaOneTwoUserNoma)
    (IsPhysicalNoma.gainSq_pos zetaOneTwoUserNoma 1)
    (IsPhysicalNoma.snr_pos zetaOneTwoUserNoma) ⟨C.powerAlloc,
      fun p ↦ (@IsPhysicalNoma.powerAlloc_pos 2 C hphys p).le,
      @IsPhysicalNoma.powerAlloc_sum 2 C hphys, ?_⟩
  rw [DownlinkNoma.sinr_def, DownlinkNoma.sinr_def, hgain, hsnr, hζ1] at hsinr
  exact hsinr

end Theorem1Counterexamples

/-! ### Section 4.1 (`O` Definition and Pairwise Dominance Counterexample) -/

section Section41Counterexamples

/-- Literal set `O` described in Section 4.1 (line 173 of `Letter_Round3.tex`): secure decoding
orders in which *no* user decodes its own signal at the last stage. -/
def literalNonFavourableSet (n : ℕ) : Finset (DecodingOrder (n + 1)) :=
  (secureDecodingOrderSet (n + 1)).filter fun D ↦ ∀ m : Fin (n + 1), D m (Fin.last n) ≠ m

/-- Definitional unfolding of `literalNonFavourableSet`. -/
theorem literalNonFavourableSet_def (n : ℕ) :
    literalNonFavourableSet n =
      (secureDecodingOrderSet (n + 1)).filter
        (fun D ↦ ∀ m : Fin (n + 1), D m (Fin.last n) ≠ m) := rfl

/-- Membership characterization for `literalNonFavourableSet`. -/
@[simp, grind =]
theorem mem_literalNonFavourableSet_iff {n : ℕ} {D : DecodingOrder (n + 1)} :
    D ∈ literalNonFavourableSet n ↔
      IsSecureDecodingOrder D ∧ ∀ m : Fin (n + 1), D m (Fin.last n) ≠ m := by
  simp [literalNonFavourableSet]

/-- The literal set `O` ("no user decodes its own data at the last stage") is empty for every
`N = n + 1 ≥ 1`, because `D 0 (Fin.last n) = 0` holds in every secure decoding order. -/
theorem literalNonFavourableSet_eq_empty (n : ℕ) : literalNonFavourableSet n = ∅ := by
  ext D
  simp only [mem_literalNonFavourableSet_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hsec, hno⟩
  exact hno 0 (isSecureDecodingOrder_apply_last_zero hsec)

/-- Because `literalNonFavourableSet n = ∅`, the literal union `L ∪ O` fails to recover `S` for
every user count `N = n + 1 ≥ 3`. -/
theorem favourableDecodingOrderSet_union_literal_ne_secure {n : ℕ} (hn : 2 ≤ n) :
    favourableDecodingOrderSet (n + 1) ∪ literalNonFavourableSet n ≠
      secureDecodingOrderSet (n + 1) := by
  rw [literalNonFavourableSet_eq_empty, Finset.union_empty]
  exact (favourableDecodingOrderSet_ssubset_secureDecodingOrderSet (by omega)).ne

/-- Non-favourable secure three-user decoding order `D_O ∈ S \ L` with columns
`[1, 2, 0]`, `[2, 1, 0]`, `[1, 0, 2]`. -/
def orderNonFavThree : DecodingOrder 3 := fun m ↦
  match m with
  | 0 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 1 => Equiv.swap 0 2
  | 2 => Equiv.swap 0 1

/-- Favourable three-user decoding order `D_L ∈ L` with columns
`[1, 2, 0]`, `[0, 2, 1]`, `[1, 0, 2]`. -/
def orderFavThree : DecodingOrder 3 := fun m ↦
  match m with
  | 0 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1

/-- `orderNonFavThree` belongs to the repaired complement `nonFavourableDecodingOrderSet 3`. -/
theorem orderNonFavThree_mem_nonFavourable :
    orderNonFavThree ∈ nonFavourableDecodingOrderSet 3 := by
  rw [mem_nonFavourableDecodingOrderSet_iff]
  decide

/-- `orderFavThree` belongs to `favourableDecodingOrderSet 3`. -/
theorem orderFavThree_mem_favourable :
    orderFavThree ∈ favourableDecodingOrderSet 3 := by
  rw [mem_favourableDecodingOrderSet_iff]
  decide

/-- Concrete three-user physical NOMA configuration exhibiting a `C1`-feasible non-favourable
order `orderNonFavThree ∈ S \ L` and a `C1`-feasible favourable order `orderFavThree ∈ L` where
user `2` achieves strictly higher secrecy rate under `orderNonFavThree` than under `orderFavThree`.
-/
noncomputable def sec41CounterexampleNoma : DownlinkNoma 3 where
  channelGain i := if i.1 = 0 then (5 / 2 : ℂ) else if i.1 = 1 then (2 : ℂ) else (1 : ℂ)
  powerAlloc i := if i.1 = 0 then 4 / 5 else 1 / 10
  txPower := 10
  noiseVar := 1
  sicFactor := 0

private lemma sec41_gainSq (i : Fin 3) :
    sec41CounterexampleNoma.gainSq i =
      if i.1 = 0 then 25 / 4 else if i.1 = 1 then 4 else 1 := by
  rw [DownlinkNoma.gainSq_def]
  fin_cases i
  · change ‖(5 / 2 : ℂ)‖ ^ 2 = 25 / 4
    have hr : (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) := by norm_num
    rw [hr, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  · change ‖(2 : ℂ)‖ ^ 2 = 4
    norm_num
  · change ‖(1 : ℂ)‖ ^ 2 = 1
    norm_num

private lemma sec41_powerAlloc (i : Fin 3) :
    sec41CounterexampleNoma.powerAlloc i = if i.1 = 0 then 4 / 5 else 1 / 10 := rfl

private lemma sec41_snr : sec41CounterexampleNoma.snr = 10 := by
  rw [DownlinkNoma.snr_def]
  have htx : sec41CounterexampleNoma.txPower = 10 := rfl
  have hnv : sec41CounterexampleNoma.noiseVar = 1 := rfl
  rw [htx, hnv]
  norm_num

private lemma sec41_sic : sec41CounterexampleNoma.sicFactor = 0 := rfl

/-- Physical validity witness for `sec41CounterexampleNoma`. -/
instance instIsPhysicalNomaSec41CounterexampleNoma :
    IsPhysicalNoma sec41CounterexampleNoma where
  channelGain_gainSq_strictAnti a b hab := by
    change sec41CounterexampleNoma.gainSq b < sec41CounterexampleNoma.gainSq a
    rw [sec41_gainSq a, sec41_gainSq b]
    fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
  channelGain_ne_zero i := by
    fin_cases i <;> simp [sec41CounterexampleNoma]
  powerAlloc_pos i := by
    rw [sec41_powerAlloc]
    fin_cases i <;> norm_num
  powerAlloc_sum := by
    simp_rw [sec41_powerAlloc, Fin.sum_univ_three]
    norm_num
  txPower_pos := by norm_num [sec41CounterexampleNoma]
  noiseVar_pos := by norm_num [sec41CounterexampleNoma]
  sicFactor_nonneg := by norm_num [sec41CounterexampleNoma]
  sicFactor_le_one := by norm_num [sec41CounterexampleNoma]

private lemma sum_finset_fin3_ce (S : Finset (Fin 3)) (f : Fin 3 → ℝ) :
    ∑ j ∈ S, f j = (if (0 : Fin 3) ∈ S then f 0 else 0) +
      (if (1 : Fin 3) ∈ S then f 1 else 0) + (if (2 : Fin 3) ∈ S then f 2 else 0) := by
  calc
    ∑ j ∈ S, f j = ∑ j ∈ Finset.univ ∩ S, f j := by rw [Finset.univ_inter]
    _ = ∑ j : Fin 3, if j ∈ S then f j else 0 := (Finset.sum_ite_mem _ _ _).symm
    _ = (if (0 : Fin 3) ∈ S then f 0 else 0) +
        (if (1 : Fin 3) ∈ S then f 1 else 0) + (if (2 : Fin 3) ∈ S then f 2 else 0) := by
      rw [Fin.sum_univ_three]

private lemma sec41_sinr_lt_iff_eval (D : DecodingOrder 3) (n m : Fin 3) :
    sec41CounterexampleNoma.sinr D n m < sec41CounterexampleNoma.sinr D n n ↔
      (∑ j ∈ decodedAfter (D n) n, sec41CounterexampleNoma.powerAlloc j) +
          1 / (sec41CounterexampleNoma.snr * sec41CounterexampleNoma.gainSq n) <
        (∑ j ∈ decodedAfter (D m) n, sec41CounterexampleNoma.powerAlloc j) +
          1 / (sec41CounterexampleNoma.snr * sec41CounterexampleNoma.gainSq m) := by
  rw [DownlinkNoma.sinr_def, DownlinkNoma.sinr_def,
    sinr_lt_sinr_iff_interferenceFactor (IsPhysicalNoma.gainSq_pos sec41CounterexampleNoma m)
      (IsPhysicalNoma.gainSq_pos sec41CounterexampleNoma n)
      (IsPhysicalNoma.powerAlloc_nonneg sec41CounterexampleNoma)
      (IsPhysicalNoma.powerAlloc_pos n) IsPhysicalNoma.sicFactor_nonneg
      (IsPhysicalNoma.snr_pos sec41CounterexampleNoma),
    interferenceFactor_def, interferenceFactor_def]
  simp only [sec41_sic, zero_mul, zero_add]

private lemma orderNonFavThree_symm_val :
    ∀ m x : Fin 3, ((orderNonFavThree m).symm x).1 =
      if m.1 = 0 then (if x.1 = 0 then 2 else if x.1 = 1 then 0 else 1)
      else if m.1 = 1 then (if x.1 = 0 then 2 else if x.1 = 1 then 1 else 0)
      else (if x.1 = 0 then 1 else if x.1 = 1 then 0 else 2) := by
  decide

private lemma orderFavThree_symm_val :
    ∀ m x : Fin 3, ((orderFavThree m).symm x).1 =
      if m.1 = 0 then (if x.1 = 0 then 2 else if x.1 = 1 then 0 else 1)
      else if m.1 = 1 then (if x.1 = 0 then 0 else if x.1 = 1 then 2 else 1)
      else (if x.1 = 0 then 1 else if x.1 = 1 then 0 else 2) := by
  decide

/-- Every user achieves strictly positive secrecy rate under `orderNonFavThree` on
`sec41CounterexampleNoma` (so `orderNonFavThree` is `C1`-feasible for `OP`). -/
theorem sec41CounterexampleNoma_C1_nonFav (n : Fin 3) :
    0 < sec41CounterexampleNoma.secrecyRate orderNonFavThree n := by
  rw [DownlinkNoma.secrecyRate_def,
    secrecyRate_pos_iff_forall_sinr_lt (by decide)
      (fun k ↦ IsPhysicalNoma.sinr_nonneg sec41CounterexampleNoma orderNonFavThree n k)]
  intro m hm
  change sec41CounterexampleNoma.sinr orderNonFavThree n m <
    sec41CounterexampleNoma.sinr orderNonFavThree n n
  rw [sec41_sinr_lt_iff_eval, sum_finset_fin3_ce, sum_finset_fin3_ce, sec41_snr, sec41_gainSq,
    sec41_gainSq]
  simp only [sec41_powerAlloc, mem_decodedAfter_iff, Fin.lt_def, orderNonFavThree_symm_val]
  fin_cases n <;> fin_cases m <;> simp at hm ⊢ <;> norm_num

/-- Every user achieves strictly positive secrecy rate under `orderFavThree` on
`sec41CounterexampleNoma` (so `orderFavThree` is `C1`-feasible for `OP`). -/
theorem sec41CounterexampleNoma_C1_fav (n : Fin 3) :
    0 < sec41CounterexampleNoma.secrecyRate orderFavThree n := by
  rw [DownlinkNoma.secrecyRate_def,
    secrecyRate_pos_iff_forall_sinr_lt (by decide)
      (fun k ↦ IsPhysicalNoma.sinr_nonneg sec41CounterexampleNoma orderFavThree n k)]
  intro m hm
  change sec41CounterexampleNoma.sinr orderFavThree n m <
    sec41CounterexampleNoma.sinr orderFavThree n n
  rw [sec41_sinr_lt_iff_eval, sum_finset_fin3_ce, sum_finset_fin3_ce, sec41_snr, sec41_gainSq,
    sec41_gainSq]
  simp only [sec41_powerAlloc, mem_decodedAfter_iff, Fin.lt_def, orderFavThree_symm_val]
  fin_cases n <;> fin_cases m <;> simp at hm ⊢ <;> norm_num

/-- Counterexample to arbitrary pairwise dominance between `O = S \ L` and `L`: on the physical
three-user system `sec41CounterexampleNoma`, user `2` achieves strictly higher secrecy rate under
`orderNonFavThree ∈ S \ L` than under `orderFavThree ∈ L`. -/
theorem sec41CounterexampleNoma_secrecyRate_fav_lt_nonFav :
    sec41CounterexampleNoma.secrecyRate orderFavThree 2 <
      sec41CounterexampleNoma.secrecyRate orderNonFavThree 2 := by
  have hpos_fav : 0 < sec41CounterexampleNoma.secrecyRate orderFavThree 2 :=
    sec41CounterexampleNoma_C1_fav 2
  have hpos_non : 0 < sec41CounterexampleNoma.secrecyRate orderNonFavThree 2 :=
    sec41CounterexampleNoma_C1_nonFav 2
  have hself :
      sec41CounterexampleNoma.dataRate orderFavThree 2 2 =
        sec41CounterexampleNoma.dataRate orderNonFavThree 2 2 := by
    rw [DownlinkNoma.dataRate_def, DownlinkNoma.dataRate_def, dataRate_def, dataRate_def,
      sinr_def, sinr_def, interferenceFactor_def, interferenceFactor_def]
    have hbf : decodedBefore (orderFavThree 2) 2 = {0, 1} := by decide
    have haf : decodedAfter (orderFavThree 2) 2 = ∅ := by decide
    have hbn : decodedBefore (orderNonFavThree 2) 2 = {0, 1} := by decide
    have han : decodedAfter (orderNonFavThree 2) 2 = ∅ := by decide
    rw [hbf, haf, hbn, han]
  have h20 :
      sec41CounterexampleNoma.dataRate orderNonFavThree 2 0 =
        sec41CounterexampleNoma.dataRate orderFavThree 2 0 := by
    rw [DownlinkNoma.dataRate_def, DownlinkNoma.dataRate_def, dataRate_def, dataRate_def,
      sinr_def, sinr_def, interferenceFactor_def, interferenceFactor_def]
    have hbf : decodedBefore (orderFavThree 0) 2 = {1} := by decide
    have haf : decodedAfter (orderFavThree 0) 2 = {0} := by decide
    have hbn : decodedBefore (orderNonFavThree 0) 2 = {1} := by decide
    have han : decodedAfter (orderNonFavThree 0) 2 = {0} := by decide
    rw [hbf, haf, hbn, han]
  have h20_lt_21_fav :
      sec41CounterexampleNoma.dataRate orderFavThree 2 0 <
        sec41CounterexampleNoma.dataRate orderFavThree 2 1 := by
    rw [DownlinkNoma.dataRate_def, DownlinkNoma.dataRate_def,
      dataRate_lt_dataRate_iff (IsPhysicalNoma.sinr_nonneg sec41CounterexampleNoma _ _ _)
        (IsPhysicalNoma.sinr_nonneg sec41CounterexampleNoma _ _ _)]
    rw [sinr_def, sinr_def, interferenceFactor_def, interferenceFactor_def]
    have hb0 : decodedBefore (orderFavThree 0) 2 = {1} := by decide
    have ha0 : decodedAfter (orderFavThree 0) 2 = {0} := by decide
    have hb1 : decodedBefore (orderFavThree 1) 2 = {0} := by decide
    have ha1 : decodedAfter (orderFavThree 1) 2 = {1} := by decide
    rw [hb0, ha0, hb1, ha1]
    simp only [Finset.sum_singleton, sec41_sic, zero_mul, zero_add, sec41_snr, sec41_gainSq,
      sec41_powerAlloc]
    norm_num
  have h21_non_lt_fav :
      sec41CounterexampleNoma.dataRate orderNonFavThree 2 1 <
        sec41CounterexampleNoma.dataRate orderFavThree 2 1 := by
    rw [DownlinkNoma.dataRate_def, DownlinkNoma.dataRate_def,
      dataRate_lt_dataRate_iff (IsPhysicalNoma.sinr_nonneg sec41CounterexampleNoma _ _ _)
        (IsPhysicalNoma.sinr_nonneg sec41CounterexampleNoma _ _ _)]
    rw [sinr_def, sinr_def, interferenceFactor_def, interferenceFactor_def]
    have hbn : decodedBefore (orderNonFavThree 1) 2 = ∅ := by decide
    have han : decodedAfter (orderNonFavThree 1) 2 = {0, 1} := by decide
    have hbf : decodedBefore (orderFavThree 1) 2 = {0} := by decide
    have haf : decodedAfter (orderFavThree 1) 2 = {1} := by decide
    rw [hbn, han, hbf, haf]
    simp only [Finset.sum_empty, Finset.sum_singleton, sec41_sic, zero_mul, zero_add, sec41_snr,
      sec41_gainSq, sec41_powerAlloc]
    norm_num [Finset.sum_pair]
  have hmax_lt :
      maxEavesdropperRate sec41CounterexampleNoma.gainSq sec41CounterexampleNoma.powerAlloc
          sec41CounterexampleNoma.sicFactor sec41CounterexampleNoma.snr orderNonFavThree 2 <
        maxEavesdropperRate sec41CounterexampleNoma.gainSq sec41CounterexampleNoma.powerAlloc
          sec41CounterexampleNoma.sicFactor sec41CounterexampleNoma.snr orderFavThree 2 := by
    rw [maxEavesdropperRate_eq_sup' (by decide), maxEavesdropperRate_eq_sup' (by decide),
      Finset.sup'_lt_iff]
    intro m hm
    have h1_mem : (1 : Fin 3) ∈ Finset.univ.erase (2 : Fin 3) := by decide
    have hm_ne : m ≠ 2 := (Finset.mem_erase.mp hm).1
    fin_cases m
    · have hlt :
          dataRate sec41CounterexampleNoma.gainSq sec41CounterexampleNoma.powerAlloc
              sec41CounterexampleNoma.sicFactor sec41CounterexampleNoma.snr orderNonFavThree 2 0 <
            dataRate sec41CounterexampleNoma.gainSq sec41CounterexampleNoma.powerAlloc
              sec41CounterexampleNoma.sicFactor sec41CounterexampleNoma.snr orderFavThree 2 1 := by
        simpa only [DownlinkNoma.dataRate_def] using h20.trans_lt h20_lt_21_fav
      exact hlt.trans_le (Finset.le_sup'
        (fun k ↦ dataRate sec41CounterexampleNoma.gainSq sec41CounterexampleNoma.powerAlloc
          sec41CounterexampleNoma.sicFactor sec41CounterexampleNoma.snr orderFavThree 2 k) h1_mem)
    · have hlt :
          dataRate sec41CounterexampleNoma.gainSq sec41CounterexampleNoma.powerAlloc
              sec41CounterexampleNoma.sicFactor sec41CounterexampleNoma.snr orderNonFavThree 2 1 <
            dataRate sec41CounterexampleNoma.gainSq sec41CounterexampleNoma.powerAlloc
              sec41CounterexampleNoma.sicFactor sec41CounterexampleNoma.snr orderFavThree 2 1 := by
        simpa only [DownlinkNoma.dataRate_def] using h21_non_lt_fav
      exact hlt.trans_le (Finset.le_sup'
        (fun k ↦ dataRate sec41CounterexampleNoma.gainSq sec41CounterexampleNoma.powerAlloc
          sec41CounterexampleNoma.sicFactor sec41CounterexampleNoma.snr orderFavThree 2 k) h1_mem)
    · exact False.elim (hm_ne rfl)
  rw [DownlinkNoma.secrecyRate_def, secrecyRate_def] at hpos_fav hpos_non
  rw [DownlinkNoma.secrecyRate_def, DownlinkNoma.secrecyRate_def, secrecyRate_def, secrecyRate_def]
  have hf_eq :
      max 0 (dataRate sec41CounterexampleNoma.gainSq sec41CounterexampleNoma.powerAlloc
          sec41CounterexampleNoma.sicFactor sec41CounterexampleNoma.snr orderFavThree 2 2 -
        maxEavesdropperRate sec41CounterexampleNoma.gainSq sec41CounterexampleNoma.powerAlloc
          sec41CounterexampleNoma.sicFactor sec41CounterexampleNoma.snr orderFavThree 2) =
        dataRate sec41CounterexampleNoma.gainSq sec41CounterexampleNoma.powerAlloc
          sec41CounterexampleNoma.sicFactor sec41CounterexampleNoma.snr orderFavThree 2 2 -
        maxEavesdropperRate sec41CounterexampleNoma.gainSq sec41CounterexampleNoma.powerAlloc
          sec41CounterexampleNoma.sicFactor sec41CounterexampleNoma.snr orderFavThree 2 :=
    max_eq_right <| by
      rcases lt_max_iff.mp hpos_fav with h0 | hpos
      · exact absurd h0 (lt_irrefl 0)
      · exact hpos.le
  have hn_eq :
      max 0 (dataRate sec41CounterexampleNoma.gainSq sec41CounterexampleNoma.powerAlloc
          sec41CounterexampleNoma.sicFactor sec41CounterexampleNoma.snr orderNonFavThree 2 2 -
        maxEavesdropperRate sec41CounterexampleNoma.gainSq sec41CounterexampleNoma.powerAlloc
          sec41CounterexampleNoma.sicFactor sec41CounterexampleNoma.snr orderNonFavThree 2) =
        dataRate sec41CounterexampleNoma.gainSq sec41CounterexampleNoma.powerAlloc
          sec41CounterexampleNoma.sicFactor sec41CounterexampleNoma.snr orderNonFavThree 2 2 -
        maxEavesdropperRate sec41CounterexampleNoma.gainSq sec41CounterexampleNoma.powerAlloc
          sec41CounterexampleNoma.sicFactor sec41CounterexampleNoma.snr orderNonFavThree 2 :=
    max_eq_right <| by
      rcases lt_max_iff.mp hpos_non with h0 | hpos
      · exact absurd h0 (lt_irrefl 0)
      · exact hpos.le
  rw [hf_eq, hn_eq]
  have hself' :
      dataRate sec41CounterexampleNoma.gainSq sec41CounterexampleNoma.powerAlloc
          sec41CounterexampleNoma.sicFactor sec41CounterexampleNoma.snr orderFavThree 2 2 =
        dataRate sec41CounterexampleNoma.gainSq sec41CounterexampleNoma.powerAlloc
          sec41CounterexampleNoma.sicFactor sec41CounterexampleNoma.snr orderNonFavThree 2 2 := by
    simpa only [DownlinkNoma.dataRate_def] using hself
  linarith

end Section41Counterexamples

end Papers.arxiv_2103_16478
