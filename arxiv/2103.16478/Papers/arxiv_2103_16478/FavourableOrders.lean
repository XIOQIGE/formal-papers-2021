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

public import Papers.arxiv_2103_16478.DecodingOrders

/-!
# Optimization Problem and Favourable Decoding Orders (`arXiv:2103.16478v1`)

Formalization of Sections 4 and 4.1 of Sapna Thapar, Deepak Mishra, and Ravikant Saini,
*Decoding Orders for Securing Untrusted NOMA* (`arXiv:2103.16478v1`, `Letter_Round3.tex`),
covering the minimum-secrecy-rate optimization problem `OP`, optimality of last-stage self-decoding
orders (Proposition 2, set `L`, and exact cardinality `((N - 1)!) ^ N` in Proposition 3),
reduction of `OP` from `S` to `L`, the benchmark metric over `S`, and the structural property that
user `0` always decodes itself last in every secure decoding order for `N ≥ 1`.

## Main declarations

- **Optimization problem `OP` and benchmark (Sections 4 and 5)**:
  `Papers.arxiv_2103_16478.minSecrecyRate`,
  `Papers.arxiv_2103_16478.DownlinkNoma.minSecrecyRate`,
  `Papers.arxiv_2103_16478.feasibleOrderSet`, `Papers.arxiv_2103_16478.optimalMinSecrecyRateOn`,
  `Papers.arxiv_2103_16478.exists_optimal_order_of_nonempty`,
  `Papers.arxiv_2103_16478.benchmarkMinSecrecyRate`.
- **Favourable last-stage decoding orders (Section 4.1)**:
  `Papers.arxiv_2103_16478.decodedAfter_eq_empty_of_isLastStage`,
  `Papers.arxiv_2103_16478.interferenceFactor_eq_of_isLastStage`,
  `Papers.arxiv_2103_16478.interferenceFactor_min_of_isLastStage`,
  `Papers.arxiv_2103_16478.sinr_self_le_of_isLastStage`,
  `Papers.arxiv_2103_16478.dataRate_self_le_of_isLastStage`,
  `Papers.arxiv_2103_16478.sinr_self_lt_of_isLastStage`,
  `Papers.arxiv_2103_16478.toLastStagePerm`, `Papers.arxiv_2103_16478.toLastStageOrder`,
  `Papers.arxiv_2103_16478.toLastStageOrder_apply_last`,
  `Papers.arxiv_2103_16478.isLastStageDecodingOrder_toLastStageOrder`,
  `Papers.arxiv_2103_16478.isSecureDecodingOrder_toLastStageOrder`,
  `Papers.arxiv_2103_16478.secrecyRate_le_toLastStageOrder`,
  `Papers.arxiv_2103_16478.optimalMinSecrecyRateOn_favourable_eq_secure`,
  `Papers.arxiv_2103_16478.optimalMinSecrecyRateOn_nonFavourable_le_favourable`,
  `Papers.arxiv_2103_16478.card_favourableDecodingOrderSet`,
  `Papers.arxiv_2103_16478.favourableDecodingOrderSet_eq_secureDecodingOrderSet_two`,
  `Papers.arxiv_2103_16478.favourableDecodingOrderSet_ssubset_secureDecodingOrderSet`,
  `Papers.arxiv_2103_16478.isSecureDecodingOrder_apply_last_zero`.

## Source correspondence

All references are to `Letter_Round3.tex` (`arXiv:2103.16478v1`):
- Section 4 (``): `minSecrecyRate`, `DownlinkNoma.minSecrecyRate`,
  `feasibleOrderSet`, `optimalMinSecrecyRateOn`, `exists_optimal_order_of_nonempty`.
- Section 4.1 (Proposition ``): `sinr_self_le_of_isLastStage`,
  `dataRate_self_le_of_isLastStage`, `sinr_self_lt_of_isLastStage`, `toLastStageOrder`,
  `secrecyRate_le_toLastStageOrder`, `optimalMinSecrecyRateOn_favourable_eq_secure`,
  `optimalMinSecrecyRateOn_nonFavourable_le_favourable`.
- Section 4.1 (Proposition ``):
  `card_favourableDecodingOrderSet`, `favourableDecodingOrderSet_eq_secureDecodingOrderSet_two`,
  `favourableDecodingOrderSet_ssubset_secureDecodingOrderSet`.
- Section 5 (benchmark scheme, ``): `benchmarkMinSecrecyRate`.

## Formalization Notes

- **Section 4.1 (line 173, definition of `O`)**: `Letter_Round3.tex` (`arXiv:2103.16478v1`)
  defines `O` as the orders of `S` in which *no* user decodes its own data at the last stage
  while asserting `L ∪ O = S`. However, in every secure order `D ∈ S` for `N ≥ 1`, user `0`
  necessarily decodes itself at the last stage (`isSecureDecodingOrder_apply_last_zero`), so the
  literal set of secure orders with no last-stage user is empty; `nonFavourableDecodingOrderSet`
  uses the repaired complement `S \ L`. Moreover, dominance of `L` over `S \ L` holds under
  the last-stage projection `toLastStageOrder` and at the optimum of `OP`
  (`optimalMinSecrecyRateOn_nonFavourable_le_favourable`), rather than between arbitrary pairs
  `(D₁ ∈ S \ L, D₂ ∈ L)`.
-/

@[expose] public section

namespace Papers.arxiv_2103_16478

open scoped BigOperators

/-! ### Optimization Problem and Benchmark -/

section OptimizationProblem

/-- Minimum achievable secrecy rate across all users under decoding order `D` (guarded to `0`
when `N = 0`). -/
noncomputable def minSecrecyRate {N : ℕ} (g α : Fin N → ℝ) (ζ ρₜ : ℝ)
    (D : DecodingOrder N) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then
    Finset.univ.inf' h (fun n ↦ secrecyRate g α ζ ρₜ D n)
  else 0

/-- Definitional unfolding of `minSecrecyRate`. -/
theorem minSecrecyRate_def {N : ℕ} (g α : Fin N → ℝ) (ζ ρₜ : ℝ) (D : DecodingOrder N) :
    minSecrecyRate g α ζ ρₜ D =
      if h : (Finset.univ : Finset (Fin N)).Nonempty then
        Finset.univ.inf' h (fun n ↦ secrecyRate g α ζ ρₜ D n)
      else 0 := rfl

/-- When `0 < N`, `minSecrecyRate` equals the finite infimum of `secrecyRate` over `Fin N`. -/
theorem minSecrecyRate_eq_inf' {N : ℕ} (hN : 0 < N) (g α : Fin N → ℝ) (ζ ρₜ : ℝ)
    (D : DecodingOrder N) :
    minSecrecyRate g α ζ ρₜ D =
      Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun n ↦ secrecyRate g α ζ ρₜ D n) := by
  rw [minSecrecyRate_def]
  split_ifs with hne
  · rfl
  · exact False.elim (hne ⟨⟨0, hN⟩, Finset.mem_univ _⟩)

/-- `minSecrecyRate` bounds every user's `secrecyRate` from below. -/
theorem minSecrecyRate_le {N : ℕ} (g α : Fin N → ℝ) (ζ ρₜ : ℝ) (D : DecodingOrder N)
    (n : Fin N) :
    minSecrecyRate g α ζ ρₜ D ≤ secrecyRate g α ζ ρₜ D n := by
  rw [minSecrecyRate_eq_inf' n.pos]
  exact Finset.inf'_le (fun k ↦ secrecyRate g α ζ ρₜ D k) (Finset.mem_univ n)

/-- For `0 < N`, `r ≤ minSecrecyRate` if and only if `r` bounds every user's `secrecyRate` from
below. -/
theorem le_minSecrecyRate_iff {N : ℕ} (hN : 0 < N) {g α : Fin N → ℝ} {ζ ρₜ : ℝ}
    {D : DecodingOrder N} {r : ℝ} :
    r ≤ minSecrecyRate g α ζ ρₜ D ↔ ∀ n, r ≤ secrecyRate g α ζ ρₜ D n := by
  rw [minSecrecyRate_eq_inf' hN]
  exact (Finset.le_inf'_iff ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    (fun n ↦ secrecyRate g α ζ ρₜ D n)).trans
    ⟨fun h n ↦ h n (Finset.mem_univ n), fun h n _ ↦ h n⟩

/-- `minSecrecyRate` is always nonnegative. -/
theorem minSecrecyRate_nonneg {N : ℕ} (g α : Fin N → ℝ) (ζ ρₜ : ℝ) (D : DecodingOrder N) :
    0 ≤ minSecrecyRate g α ζ ρₜ D := by
  rw [minSecrecyRate_def]
  split_ifs with hne
  · exact (Finset.le_inf'_iff _ _).mpr fun n _ ↦ secrecyRate_nonneg g α ζ ρₜ D n
  · exact le_rfl

/-- For `0 < N`, `minSecrecyRate` is strictly positive if and only if every user achieves strictly
positive secrecy rate. -/
theorem minSecrecyRate_pos_iff {N : ℕ} (hN : 0 < N) {g α : Fin N → ℝ} {ζ ρₜ : ℝ}
    {D : DecodingOrder N} :
    0 < minSecrecyRate g α ζ ρₜ D ↔ ∀ n, 0 < secrecyRate g α ζ ρₜ D n := by
  constructor
  · intro h n
    exact lt_of_lt_of_le h (minSecrecyRate_le g α ζ ρₜ D n)
  · intro h
    rw [minSecrecyRate_eq_inf' hN]
    exact (Finset.lt_inf'_iff _).mpr fun n _ ↦ h n

/-- Minimum secrecy rate across all users of a `DownlinkNoma` configuration `C` under `D`. -/
noncomputable def DownlinkNoma.minSecrecyRate {N : ℕ} (C : DownlinkNoma N)
    (D : DecodingOrder N) : ℝ :=
  Papers.arxiv_2103_16478.minSecrecyRate C.gainSq C.powerAlloc C.sicFactor C.snr D

/-- Definitional unfolding of `DownlinkNoma.minSecrecyRate`. -/
theorem DownlinkNoma.minSecrecyRate_def {N : ℕ} (C : DownlinkNoma N) (D : DecodingOrder N) :
    C.minSecrecyRate D =
      Papers.arxiv_2103_16478.minSecrecyRate C.gainSq C.powerAlloc C.sicFactor C.snr D := rfl

/-- `DownlinkNoma.minSecrecyRate` is always nonnegative. -/
theorem DownlinkNoma.minSecrecyRate_nonneg {N : ℕ} (C : DownlinkNoma N) (D : DecodingOrder N) :
    0 ≤ C.minSecrecyRate D :=
  Papers.arxiv_2103_16478.minSecrecyRate_nonneg _ _ _ _ _

/-- `DownlinkNoma.minSecrecyRate` bounds every user's `C.secrecyRate` from below. -/
theorem DownlinkNoma.minSecrecyRate_le {N : ℕ} (C : DownlinkNoma N) (D : DecodingOrder N)
    (n : Fin N) :
    C.minSecrecyRate D ≤ C.secrecyRate D n :=
  Papers.arxiv_2103_16478.minSecrecyRate_le _ _ _ _ D n

/-- For `0 < N`, `C.minSecrecyRate D` is strictly positive if and only if every user achieves
strictly positive `C.secrecyRate D n`. -/
theorem DownlinkNoma.minSecrecyRate_pos_iff {N : ℕ} (hN : 0 < N) (C : DownlinkNoma N)
    (D : DecodingOrder N) :
    0 < C.minSecrecyRate D ↔ ∀ n, 0 < C.secrecyRate D n :=
  Papers.arxiv_2103_16478.minSecrecyRate_pos_iff hN

/-- Subset of decoding orders in `A` satisfying constraint `C1`: strictly positive secrecy rate
for every user. -/
noncomputable def feasibleOrderSet {N : ℕ} (C : DownlinkNoma N) (A : Finset (DecodingOrder N)) :
    Finset (DecodingOrder N) :=
  @Finset.filter _ (fun D ↦ ∀ n, 0 < C.secrecyRate D n) (Classical.decPred _) A

/-- Definitional unfolding of `feasibleOrderSet`. -/
theorem feasibleOrderSet_def {N : ℕ} (C : DownlinkNoma N) (A : Finset (DecodingOrder N)) :
    feasibleOrderSet C A =
      @Finset.filter _ (fun D ↦ ∀ n, 0 < C.secrecyRate D n) (Classical.decPred _) A := rfl

/-- Membership characterization for `feasibleOrderSet`. -/
@[simp, grind =]
theorem mem_feasibleOrderSet_iff {N : ℕ} {C : DownlinkNoma N} {A : Finset (DecodingOrder N)}
    {D : DecodingOrder N} :
    D ∈ feasibleOrderSet C A ↔ D ∈ A ∧ ∀ n, 0 < C.secrecyRate D n := by
  rw [feasibleOrderSet_def]
  exact @Finset.mem_filter _ (fun D ↦ ∀ n, 0 < C.secrecyRate D n) (Classical.decPred _) A D

/-- Optimal minimum secrecy rate over orders in `A` satisfying `C1` (guarded to `0` if the
feasible subset is empty). -/
noncomputable def optimalMinSecrecyRateOn {N : ℕ} (C : DownlinkNoma N)
    (A : Finset (DecodingOrder N)) : ℝ :=
  if h : (feasibleOrderSet C A).Nonempty then
    (feasibleOrderSet C A).sup' h (fun D ↦ C.minSecrecyRate D)
  else 0

/-- Definitional unfolding of `optimalMinSecrecyRateOn`. -/
theorem optimalMinSecrecyRateOn_def {N : ℕ} (C : DownlinkNoma N)
    (A : Finset (DecodingOrder N)) :
    optimalMinSecrecyRateOn C A =
      if h : (feasibleOrderSet C A).Nonempty then
        (feasibleOrderSet C A).sup' h (fun D ↦ C.minSecrecyRate D)
      else 0 := rfl

/-- `optimalMinSecrecyRateOn` is always nonnegative. -/
theorem optimalMinSecrecyRateOn_nonneg {N : ℕ} (C : DownlinkNoma N)
    (A : Finset (DecodingOrder N)) :
    0 ≤ optimalMinSecrecyRateOn C A := by
  rw [optimalMinSecrecyRateOn_def]
  split_ifs with hne
  · obtain ⟨D, hD⟩ := hne
    exact (C.minSecrecyRate_nonneg D).trans
      (Finset.le_sup' (fun X ↦ C.minSecrecyRate X) hD)
  · exact le_rfl

/-- Every feasible decoding order in `A` achieves at most `optimalMinSecrecyRateOn C A`. -/
theorem minSecrecyRate_le_optimalMinSecrecyRateOn {N : ℕ} (C : DownlinkNoma N)
    {A : Finset (DecodingOrder N)} {D : DecodingOrder N} (hD : D ∈ A)
    (hC1 : ∀ n, 0 < C.secrecyRate D n) :
    C.minSecrecyRate D ≤ optimalMinSecrecyRateOn C A := by
  have hmem : D ∈ feasibleOrderSet C A := mem_feasibleOrderSet_iff.mpr ⟨hD, hC1⟩
  have hne : (feasibleOrderSet C A).Nonempty := ⟨D, hmem⟩
  rw [optimalMinSecrecyRateOn_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' (fun X ↦ C.minSecrecyRate X) hmem

/-- Whenever `feasibleOrderSet C A` is nonempty, `optimalMinSecrecyRateOn C A` is attained by a
feasible decoding order `Dopt ∈ A`. -/
theorem exists_optimal_order_of_nonempty {N : ℕ} (C : DownlinkNoma N)
    {A : Finset (DecodingOrder N)} (hne : (feasibleOrderSet C A).Nonempty) :
    ∃ Dopt ∈ A, (∀ n, 0 < C.secrecyRate Dopt n) ∧
      C.minSecrecyRate Dopt = optimalMinSecrecyRateOn C A ∧
      ∀ D ∈ A, (∀ n, 0 < C.secrecyRate D n) → C.minSecrecyRate D ≤ C.minSecrecyRate Dopt := by
  obtain ⟨Dopt, hDopt_mem, hDopt_eq⟩ := Finset.exists_mem_eq_sup' hne (fun D ↦ C.minSecrecyRate D)
  obtain ⟨hDopt_A, hDopt_C1⟩ := mem_feasibleOrderSet_iff.mp hDopt_mem
  have hopt : optimalMinSecrecyRateOn C A = C.minSecrecyRate Dopt := by
    rw [optimalMinSecrecyRateOn_def, dite_eq_left_of_eq_true (eq_true hne)]
    exact hDopt_eq
  refine ⟨Dopt, hDopt_A, hDopt_C1, hopt.symm, fun D hDA hDC1 ↦ ?_⟩
  rw [← hopt]
  exact minSecrecyRate_le_optimalMinSecrecyRateOn C hDA hDC1

/-- Benchmark scheme of Section 5: the arithmetic mean of minimum secrecy rates across all secure
decoding orders in `secureDecodingOrderSet N` (guarded to `0` when empty). -/
noncomputable def benchmarkMinSecrecyRate {N : ℕ} (C : DownlinkNoma N) : ℝ :=
  if (secureDecodingOrderSet N).Nonempty then
    (∑ D ∈ secureDecodingOrderSet N, C.minSecrecyRate D) / ((secureDecodingOrderSet N).card : ℝ)
  else 0

/-- Definitional unfolding of `benchmarkMinSecrecyRate`. -/
theorem benchmarkMinSecrecyRate_def {N : ℕ} (C : DownlinkNoma N) :
    benchmarkMinSecrecyRate C =
      if (secureDecodingOrderSet N).Nonempty then
        (∑ D ∈ secureDecodingOrderSet N, C.minSecrecyRate D) /
          ((secureDecodingOrderSet N).card : ℝ)
      else 0 := rfl

/-- `benchmarkMinSecrecyRate` is always nonnegative. -/
theorem benchmarkMinSecrecyRate_nonneg {N : ℕ} (C : DownlinkNoma N) :
    0 ≤ benchmarkMinSecrecyRate C := by
  rw [benchmarkMinSecrecyRate_def]
  split_ifs
  · exact div_nonneg (Finset.sum_nonneg fun D _ ↦ C.minSecrecyRate_nonneg D) (Nat.cast_nonneg _)
  · exact le_rfl

end OptimizationProblem

/-! ### Favourable Secure Decoding Orders and Exact Counts -/

section FavourableOrders

private lemma interferenceFactor_eq_sic_sum_add_local {N : ℕ} (α : Fin N → ℝ) (ζ : ℝ)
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

private lemma sinr_le_of_interferenceFactor_le {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ}
    {d₁ d₂ : Equiv.Perm (Fin N)} {n m : Fin N} (hgm : 0 < g m) (hαn : 0 ≤ α n)
    (hI₁ : 0 ≤ interferenceFactor α ζ d₁ n)
    (hI : interferenceFactor α ζ d₁ n ≤ interferenceFactor α ζ d₂ n) (hρ : 0 < ρₜ) :
    (α n * g m) / (interferenceFactor α ζ d₂ n * g m + 1 / ρₜ) ≤
      (α n * g m) / (interferenceFactor α ζ d₁ n * g m + 1 / ρₜ) := by
  have hden₁ : 0 < interferenceFactor α ζ d₁ n * g m + 1 / ρₜ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hI₁ hgm.le) (one_div_pos.mpr hρ)
  have hle : interferenceFactor α ζ d₁ n * g m + 1 / ρₜ ≤
      interferenceFactor α ζ d₂ n * g m + 1 / ρₜ := by
    nlinarith
  exact div_le_div_of_nonneg_left (mul_nonneg hαn hgm.le) hden₁ hle

private lemma sinr_lt_of_interferenceFactor_lt {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ}
    {d₁ d₂ : Equiv.Perm (Fin N)} {n m : Fin N} (hgm : 0 < g m) (hαn : 0 < α n)
    (hI₁ : 0 ≤ interferenceFactor α ζ d₁ n)
    (hI : interferenceFactor α ζ d₁ n < interferenceFactor α ζ d₂ n) (hρ : 0 < ρₜ) :
    (α n * g m) / (interferenceFactor α ζ d₂ n * g m + 1 / ρₜ) <
      (α n * g m) / (interferenceFactor α ζ d₁ n * g m + 1 / ρₜ) := by
  have hden₁ : 0 < interferenceFactor α ζ d₁ n * g m + 1 / ρₜ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hI₁ hgm.le) (one_div_pos.mpr hρ)
  have hlt : interferenceFactor α ζ d₁ n * g m + 1 / ρₜ <
      interferenceFactor α ζ d₂ n * g m + 1 / ρₜ := by
    nlinarith
  exact div_lt_div_of_pos_left (mul_pos hαn hgm) hden₁ hlt

/-- Under any `IsLastStageDecodingOrder`, no user is decoded after user `n` in column `n`. -/
theorem decodedAfter_eq_empty_of_isLastStage {N : ℕ} {D : DecodingOrder N}
    (hD : IsLastStageDecodingOrder D) (n : Fin N) :
    decodedAfter (D n) n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  rw [mem_decodedAfter_iff] at hj
  have hne : j ≠ n := fun h ↦ absurd (h ▸ hj) (lt_irrefl _)
  exact absurd (hD n j hne) (not_lt_of_gt hj)

/-- Under any `IsLastStageDecodingOrder`, user `n` experiences only residual SIC interference when
decoding its own signal. -/
theorem interferenceFactor_eq_of_isLastStage {N : ℕ} {α : Fin N → ℝ} {ζ : ℝ}
    {D : DecodingOrder N} (hD : IsLastStageDecodingOrder D) (n : Fin N) :
    interferenceFactor α ζ (D n) n = ζ * ∑ i ∈ Finset.univ.erase n, α i := by
  rw [interferenceFactor_eq_sic_sum_add_local, decodedAfter_eq_empty_of_isLastStage hD n]
  simp

/-- Under `IsLastStageDecodingOrder`, user `n` achieves the minimum possible self-decoding
interference factor across all decoding orders. -/
theorem interferenceFactor_min_of_isLastStage {N : ℕ} {α : Fin N → ℝ} {ζ : ℝ}
    {D : DecodingOrder N} (hD : IsLastStageDecodingOrder D) (hα : ∀ i, 0 ≤ α i)
    (hζ1 : ζ ≤ 1) (D' : DecodingOrder N) (n : Fin N) :
    interferenceFactor α ζ (D n) n ≤ interferenceFactor α ζ (D' n) n := by
  rw [interferenceFactor_eq_of_isLastStage hD n, interferenceFactor_eq_sic_sum_add_local]
  have hsum : 0 ≤ ∑ j ∈ decodedAfter (D' n) n, α j := Finset.sum_nonneg fun j _ ↦ hα j
  have h1ζ : 0 ≤ 1 - ζ := sub_nonneg.mpr hζ1
  nlinarith

/-- Under `IsLastStageDecodingOrder`, user `n` achieves the maximum possible self-decoding SINR
`sinr g α ζ ρₜ D n n` across all decoding orders. -/
theorem sinr_self_le_of_isLastStage {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ}
    {D : DecodingOrder N} (hD : IsLastStageDecodingOrder D) {n : Fin N} (hgn : 0 < g n)
    (hα : ∀ i, 0 ≤ α i) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρₜ) (D' : DecodingOrder N) :
    sinr g α ζ ρₜ D' n n ≤ sinr g α ζ ρₜ D n n := by
  rw [sinr_def, sinr_def]
  exact sinr_le_of_interferenceFactor_le hgn (hα n)
    (interferenceFactor_nonneg hα hζ0 (D n) n)
    (interferenceFactor_min_of_isLastStage hD hα hζ1 D' n) hρ

/-- Under `IsLastStageDecodingOrder`, user `n` achieves the maximum possible self-decoding data
rate `dataRate g α ζ ρₜ D n n` across all decoding orders. -/
theorem dataRate_self_le_of_isLastStage {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ}
    {D : DecodingOrder N} (hD : IsLastStageDecodingOrder D) {n : Fin N} (hgn : 0 < g n)
    (hα : ∀ i, 0 ≤ α i) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρₜ) (D' : DecodingOrder N) :
    dataRate g α ζ ρₜ D' n n ≤ dataRate g α ζ ρₜ D n n := by
  have h₁ : 0 ≤ sinr g α ζ ρₜ D' n n := by
    rw [sinr_def]
    exact div_nonneg (mul_nonneg (hα n) hgn.le)
      (add_nonneg (mul_nonneg (interferenceFactor_nonneg hα hζ0 (D' n) n) hgn.le)
        (one_div_nonneg.mpr hρ.le))
  have h₂ : 0 ≤ sinr g α ζ ρₜ D n n := by
    rw [sinr_def]
    exact div_nonneg (mul_nonneg (hα n) hgn.le)
      (add_nonneg (mul_nonneg (interferenceFactor_nonneg hα hζ0 (D n) n) hgn.le)
        (one_div_nonneg.mpr hρ.le))
  rw [dataRate_le_dataRate_iff h₁ h₂]
  exact sinr_self_le_of_isLastStage hD hgn hα hζ0 hζ1 hρ D'

/-- Whenever `ζ < 1`, all power allocations are strictly positive, and `D' n` does not decode `n`
after all other users, any `IsLastStageDecodingOrder` yields strictly larger self-SINR at user
`n`. -/
theorem sinr_self_lt_of_isLastStage {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ}
    {D : DecodingOrder N} (hD : IsLastStageDecodingOrder D) {n : Fin N} (hgn : 0 < g n)
    (hα : ∀ i, 0 < α i) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hρ : 0 < ρₜ)
    {D' : DecodingOrder N} (hnot : ∃ j, j ≠ n ∧ (D' n).symm n < (D' n).symm j) :
    sinr g α ζ ρₜ D' n n < sinr g α ζ ρₜ D n n := by
  have hα0 : ∀ i, 0 ≤ α i := fun i ↦ (hα i).le
  obtain ⟨j, _, hj⟩ := hnot
  have hj_mem : j ∈ decodedAfter (D' n) n := mem_decodedAfter_iff.mpr hj
  have hsum_pos : 0 < ∑ i ∈ decodedAfter (D' n) n, α i :=
    Finset.sum_pos (fun i _ ↦ hα i) ⟨j, hj_mem⟩
  have hI_lt : interferenceFactor α ζ (D n) n < interferenceFactor α ζ (D' n) n := by
    rw [interferenceFactor_eq_of_isLastStage hD n, interferenceFactor_eq_sic_sum_add_local]
    have hmul : 0 < (1 - ζ) * ∑ i ∈ decodedAfter (D' n) n, α i :=
      mul_pos (sub_pos.mpr hζ1) hsum_pos
    linarith
  rw [sinr_def, sinr_def]
  exact sinr_lt_of_interferenceFactor_lt hgn (hα n)
    (interferenceFactor_nonneg hα0 hζ0 (D n) n) hI_lt hρ

/-- Forward map shifting stage `k₀` to stage `n` and decreasing stages strictly above `k₀` by
`1`. -/
def shiftToLastFun {n : ℕ} (k₀ s : Fin (n + 1)) : Fin (n + 1) :=
  if s.1 < k₀.1 then s
  else if s.1 = k₀.1 then Fin.last n
  else ⟨s.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩

/-- Inverse map shifting stage `n` back to `k₀` and increasing stages `≥ k₀` below `n` by `1`. -/
def shiftToLastInv {n : ℕ} (k₀ t : Fin (n + 1)) : Fin (n + 1) :=
  if t.1 < k₀.1 then t
  else if h : t.1 = n then k₀
  else ⟨t.1 + 1, Nat.succ_lt_succ (lt_of_le_of_ne (Nat.lt_succ_iff.mp t.isLt) h)⟩

private lemma shiftToLastFun_lt {n : ℕ} {k₀ s : Fin (n + 1)} (h : s.1 < k₀.1) :
    shiftToLastFun k₀ s = s := by
  simp [shiftToLastFun, h]

private lemma shiftToLastFun_eq {n : ℕ} {k₀ s : Fin (n + 1)} (h : s.1 = k₀.1) :
    shiftToLastFun k₀ s = Fin.last n := by
  simp [shiftToLastFun, h]

private lemma shiftToLastFun_gt {n : ℕ} {k₀ s : Fin (n + 1)} (h : k₀.1 < s.1) :
    shiftToLastFun k₀ s = ⟨s.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩ := by
  simp [shiftToLastFun, Nat.not_lt_of_gt h, Nat.ne_of_gt h]

private lemma shiftToLastInv_lt {n : ℕ} {k₀ t : Fin (n + 1)} (h : t.1 < k₀.1) :
    shiftToLastInv k₀ t = t := by
  simp [shiftToLastInv, h]

private lemma shiftToLastInv_last {n : ℕ} (k₀ : Fin (n + 1)) :
    shiftToLastInv k₀ (Fin.last n) = k₀ := by
  have hnot : ¬ n < k₀.1 := by have hk := k₀.isLt; omega
  simp [shiftToLastInv, hnot]

private lemma shiftToLastInv_ge {n : ℕ} {k₀ t : Fin (n + 1)} (h₁ : k₀.1 ≤ t.1) (h₂ : t.1 ≠ n) :
    shiftToLastInv k₀ t =
      ⟨t.1 + 1, Nat.succ_lt_succ (lt_of_le_of_ne (Nat.lt_succ_iff.mp t.isLt) h₂)⟩ := by
  simp [shiftToLastInv, Nat.not_lt_of_ge h₁, h₂]

/-- Permutation shifting stage `k₀` to the final stage `Fin.last n` while preserving the
relative order of all other stages. -/
def shiftToLast {n : ℕ} (k₀ : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun := shiftToLastFun k₀
  invFun := shiftToLastInv k₀
  left_inv s := by
    have hk := k₀.isLt
    have hs := s.isLt
    rcases lt_trichotomy s.1 k₀.1 with hlt | heq | hgt
    · rw [shiftToLastFun_lt hlt, shiftToLastInv_lt hlt]
    · rw [shiftToLastFun_eq heq, shiftToLastInv_last]
      exact Fin.ext heq.symm
    · rw [shiftToLastFun_gt hgt, shiftToLastInv_ge (by dsimp only; omega) (by dsimp only; omega)]
      exact Fin.ext (by dsimp only; omega)
  right_inv t := by
    have hk := k₀.isLt
    have ht := t.isLt
    by_cases hlt : t.1 < k₀.1
    · rw [shiftToLastInv_lt hlt, shiftToLastFun_lt hlt]
    · by_cases heq : t.1 = n
      · have hteq : t = Fin.last n := Fin.ext heq
        rw [hteq, shiftToLastInv_last, shiftToLastFun_eq rfl]
      · rw [shiftToLastInv_ge (Nat.le_of_not_lt hlt) heq,
          shiftToLastFun_gt (by dsimp only; omega)]
        exact Fin.ext (by dsimp only; omega)

private lemma shiftToLast_apply_self {n : ℕ} (k₀ : Fin (n + 1)) :
    shiftToLast k₀ k₀ = Fin.last n :=
  shiftToLastFun_eq rfl

private lemma shiftToLast_symm_last {n : ℕ} (k₀ : Fin (n + 1)) :
    (shiftToLast k₀).symm (Fin.last n) = k₀ :=
  shiftToLastInv_last k₀

private lemma shiftToLast_strictMonoOn {n : ℕ} (k₀ : Fin (n + 1)) {s₁ s₂ : Fin (n + 1)}
    (hs₁ : s₁ ≠ k₀) (hs₂ : s₂ ≠ k₀) (hlt : s₁ < s₂) :
    shiftToLast k₀ s₁ < shiftToLast k₀ s₂ := by
  have hne₁ : s₁.1 ≠ k₀.1 := fun h ↦ hs₁ (Fin.ext h)
  have hne₂ : s₂.1 ≠ k₀.1 := fun h ↦ hs₂ (Fin.ext h)
  have hltv : s₁.1 < s₂.1 := hlt
  change shiftToLastFun k₀ s₁ < shiftToLastFun k₀ s₂
  by_cases h₁ : s₁.1 < k₀.1
  · rw [shiftToLastFun_lt h₁]
    by_cases h₂ : s₂.1 < k₀.1
    · rw [shiftToLastFun_lt h₂]
      exact hlt
    · rw [shiftToLastFun_gt (by omega)]
      rw [Fin.lt_def]
      dsimp only
      omega
  · have h₁gt : k₀.1 < s₁.1 := by omega
    have h₂gt : k₀.1 < s₂.1 := by omega
    rw [shiftToLastFun_gt h₁gt, shiftToLastFun_gt h₂gt, Fin.lt_def]
    dsimp only
    omega

/-- Permutation moving user `m` to the last stage while preserving the relative order of all
other users `j ≠ m`. -/
def toLastStagePerm {N : ℕ} (m : Fin N) (d : Equiv.Perm (Fin N)) : Equiv.Perm (Fin N) :=
  match N, m, d with
  | 0, m, _ => Fin.elim0 m
  | _ + 1, m, d => d * (shiftToLast (d.symm m)).symm

/-- Definitional characterization of `toLastStagePerm` at a successor user count `n + 1`. -/
theorem toLastStagePerm_succ {n : ℕ} (m : Fin (n + 1)) (d : Equiv.Perm (Fin (n + 1))) :
    toLastStagePerm m d = d * (shiftToLast (d.symm m)).symm := rfl

/-- Under `toLastStagePerm m d`, user `m` is decoded at stage `Fin.last n`. -/
theorem toLastStagePerm_apply_last {n : ℕ} (m : Fin (n + 1)) (d : Equiv.Perm (Fin (n + 1))) :
    toLastStagePerm m d (Fin.last n) = m := by
  rw [toLastStagePerm_succ, Equiv.Perm.mul_apply, shiftToLast_symm_last, Equiv.apply_symm_apply]

/-- Moving `m` to the last stage leaves every other user `j ≠ m` with at least as large a
`decodedAfter` set. -/
theorem decodedAfter_subset_toLastStagePerm_of_ne {N : ℕ} {m j : Fin N} (hjm : j ≠ m)
    (d : Equiv.Perm (Fin N)) :
    decodedAfter d j ⊆ decodedAfter (toLastStagePerm m d) j := by
  rcases N with _ | n
  · exact Fin.elim0 m
  · intro x hx
    rw [mem_decodedAfter_iff] at hx ⊢
    have hsymm : ∀ y, (toLastStagePerm m d).symm y = shiftToLast (d.symm m) (d.symm y) := by
      intro y
      rw [toLastStagePerm_succ, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_symm]
    rw [hsymm j, hsymm x]
    have hjk : d.symm j ≠ d.symm m := d.symm.injective.ne hjm
    by_cases hxm : x = m
    · subst hxm
      rw [shiftToLast_apply_self]
      exact Fin.lt_last_iff_ne_last.mpr fun hlast ↦
        hjk ((shiftToLast (d.symm x)).injective (hlast.trans (shiftToLast_apply_self _).symm))
    · have hxk : d.symm x ≠ d.symm m := d.symm.injective.ne hxm
      exact shiftToLast_strictMonoOn (d.symm m) hjk hxk hx

/-- Last-stage projection of any decoding order `D`, obtained by shifting each user `m` to the
final stage in its own column while preserving the relative order of all other users. -/
def toLastStageOrder {N : ℕ} (D : DecodingOrder N) : DecodingOrder N :=
  fun m ↦ toLastStagePerm m (D m)

/-- Definitional unfolding of `toLastStageOrder`. -/
theorem toLastStageOrder_def {N : ℕ} (D : DecodingOrder N) :
    toLastStageOrder D = fun m ↦ toLastStagePerm m (D m) := rfl

/-- Evaluation of `toLastStageOrder` at column `m`. -/
@[simp, grind =]
theorem toLastStageOrder_apply {N : ℕ} (D : DecodingOrder N) (m : Fin N) :
    toLastStageOrder D m = toLastStagePerm m (D m) := rfl

/-- `toLastStageOrder D` is always a last-stage decoding order. -/
theorem isLastStageDecodingOrder_toLastStageOrder {N : ℕ} (D : DecodingOrder N) :
    IsLastStageDecodingOrder (toLastStageOrder D) := by
  rcases N with _ | n
  · intro m
    exact Fin.elim0 m
  · rw [isLastStageDecodingOrder_iff_apply_last]
    intro m
    rw [toLastStageOrder_apply]
    exact toLastStagePerm_apply_last m (D m)

/-- For a nonempty `(n + 1)`-user system, every user `m` decodes itself at the final stage
`Fin.last n` under `toLastStageOrder D`. -/
theorem toLastStageOrder_apply_last {n : ℕ} (D : DecodingOrder (n + 1)) (m : Fin (n + 1)) :
    toLastStageOrder D m (Fin.last n) = m := by
  rw [toLastStageOrder_apply]
  exact toLastStagePerm_apply_last m (D m)

/-- `toLastStageOrder D` is always a secure decoding order. -/
theorem isSecureDecodingOrder_toLastStageOrder {N : ℕ} (D : DecodingOrder N) :
    IsSecureDecodingOrder (toLastStageOrder D) :=
  (isLastStageDecodingOrder_toLastStageOrder D).isSecureDecodingOrder

/-- `toLastStageOrder D` always belongs to `favourableDecodingOrderSet N`. -/
theorem toLastStageOrder_mem_favourableDecodingOrderSet {N : ℕ} (D : DecodingOrder N) :
    toLastStageOrder D ∈ favourableDecodingOrderSet N :=
  (mem_favourableDecodingOrderSet_iff _).mpr (isLastStageDecodingOrder_toLastStageOrder D)

/-- `toLastStageOrder D` always belongs to `secureDecodingOrderSet N`. -/
theorem toLastStageOrder_mem_secureDecodingOrderSet {N : ℕ} (D : DecodingOrder N) :
    toLastStageOrder D ∈ secureDecodingOrderSet N :=
  favourableDecodingOrderSet_subset_secureDecodingOrderSet N
    (toLastStageOrder_mem_favourableDecodingOrderSet D)

/-- Shifting every user's self-decoding stage to the last position simultaneously increases or
preserves every user's achievable secrecy rate. -/
theorem secrecyRate_le_toLastStageOrder {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ}
    (hg : ∀ k, 0 < g k) (hα : ∀ k, 0 ≤ α k) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρₜ)
    (D : DecodingOrder N) (n : Fin N) :
    secrecyRate g α ζ ρₜ D n ≤ secrecyRate g α ζ ρₜ (toLastStageOrder D) n := by
  have hg0 : ∀ k, 0 ≤ g k := fun k ↦ (hg k).le
  have h1ζ : 0 ≤ 1 - ζ := sub_nonneg.mpr hζ1
  have hself : dataRate g α ζ ρₜ D n n ≤ dataRate g α ζ ρₜ (toLastStageOrder D) n n :=
    dataRate_self_le_of_isLastStage (isLastStageDecodingOrder_toLastStageOrder D) (hg n)
      hα hζ0 hζ1 hρ D
  have heaves : maxEavesdropperRate g α ζ ρₜ (toLastStageOrder D) n ≤
      maxEavesdropperRate g α ζ ρₜ D n := by
    rw [maxEavesdropperRate_def, maxEavesdropperRate_def]
    split_ifs with hne
    · rw [Finset.sup'_le_iff]
      intro m hm
      have hmn : n ≠ m := (Finset.mem_erase.mp hm).1.symm
      have hI : interferenceFactor α ζ (D m) n ≤
          interferenceFactor α ζ (toLastStageOrder D m) n := by
        rw [interferenceFactor_eq_sic_sum_add_local, interferenceFactor_eq_sic_sum_add_local,
          toLastStageOrder_apply]
        have hsum : ∑ j ∈ decodedAfter (D m) n, α j ≤
            ∑ j ∈ decodedAfter (toLastStagePerm m (D m)) n, α j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (decodedAfter_subset_toLastStagePerm_of_ne hmn (D m)) (fun j _ _ ↦ hα j)
        nlinarith
      have hsinr : sinr g α ζ ρₜ (toLastStageOrder D) n m ≤ sinr g α ζ ρₜ D n m := by
        rw [sinr_def, sinr_def]
        exact sinr_le_of_interferenceFactor_le (hg m) (hα n)
          (interferenceFactor_nonneg hα hζ0 (D m) n) hI hρ
      have hrate : dataRate g α ζ ρₜ (toLastStageOrder D) n m ≤ dataRate g α ζ ρₜ D n m := by
        rw [dataRate_le_dataRate_iff (sinr_nonneg hg0 hα hζ0 hρ.le _ _ _)
          (sinr_nonneg hg0 hα hζ0 hρ.le _ _ _)]
        exact hsinr
      exact hrate.trans (Finset.le_sup' (fun k ↦ dataRate g α ζ ρₜ D n k) hm)
    · exact le_rfl
  rw [secrecyRate_def, secrecyRate_def]
  exact max_le_max_left 0 (sub_le_sub hself heaves)

/-- In any physical `DownlinkNoma` configuration, `toLastStageOrder D` achieves at least as high
a secrecy rate as `D` at every user. -/
theorem DownlinkNoma.secrecyRate_le_toLastStageOrder {N : ℕ} (C : DownlinkNoma N)
    [IsPhysicalNoma C] (D : DecodingOrder N) (n : Fin N) :
    C.secrecyRate D n ≤ C.secrecyRate (toLastStageOrder D) n := by
  rw [DownlinkNoma.secrecyRate_def, DownlinkNoma.secrecyRate_def]
  exact Papers.arxiv_2103_16478.secrecyRate_le_toLastStageOrder (IsPhysicalNoma.gainSq_pos C)
    (IsPhysicalNoma.powerAlloc_nonneg C) IsPhysicalNoma.sicFactor_nonneg
    IsPhysicalNoma.sicFactor_le_one (IsPhysicalNoma.snr_pos C) D n

/-- In any physical `DownlinkNoma` configuration, `toLastStageOrder D` achieves at least as high
a minimum secrecy rate as `D`. -/
theorem DownlinkNoma.minSecrecyRate_le_toLastStageOrder {N : ℕ} (C : DownlinkNoma N)
    [IsPhysicalNoma C] (D : DecodingOrder N) :
    C.minSecrecyRate D ≤ C.minSecrecyRate (toLastStageOrder D) := by
  rcases N with _ | k
  · rw [DownlinkNoma.minSecrecyRate_def, DownlinkNoma.minSecrecyRate_def,
      Papers.arxiv_2103_16478.minSecrecyRate_def, Papers.arxiv_2103_16478.minSecrecyRate_def]
    simp
  · rw [DownlinkNoma.minSecrecyRate_def, DownlinkNoma.minSecrecyRate_def,
      le_minSecrecyRate_iff (Nat.succ_pos k)]
    intro n
    exact (C.minSecrecyRate_le D n).trans (C.secrecyRate_le_toLastStageOrder D n)

private lemma optimalMinSecrecyRateOn_le_favourable_of_subset {N : ℕ} (C : DownlinkNoma N)
    [IsPhysicalNoma C] (A : Finset (DecodingOrder N)) :
    optimalMinSecrecyRateOn C A ≤ optimalMinSecrecyRateOn C (favourableDecodingOrderSet N) := by
  rw [optimalMinSecrecyRateOn_def]
  split_ifs with hA
  · obtain ⟨D₀, hD₀_mem, hD₀_eq⟩ := Finset.exists_mem_eq_sup' hA C.minSecrecyRate
    obtain ⟨_, hD₀_C1⟩ := mem_feasibleOrderSet_iff.mp hD₀_mem
    have hC1_last : ∀ n, 0 < C.secrecyRate (toLastStageOrder D₀) n := fun n ↦
      (hD₀_C1 n).trans_le (C.secrecyRate_le_toLastStageOrder D₀ n)
    rw [hD₀_eq]
    exact (C.minSecrecyRate_le_toLastStageOrder D₀).trans
      (minSecrecyRate_le_optimalMinSecrecyRateOn C
        (toLastStageOrder_mem_favourableDecodingOrderSet D₀) hC1_last)
  · exact optimalMinSecrecyRateOn_nonneg C (favourableDecodingOrderSet N)

/-- For any physical `DownlinkNoma` configuration, restricting `OP` from `secureDecodingOrderSet`
to `favourableDecodingOrderSet` preserves the exact optimal minimum secrecy rate. -/
theorem optimalMinSecrecyRateOn_favourable_eq_secure {N : ℕ} (C : DownlinkNoma N)
    [IsPhysicalNoma C] :
    optimalMinSecrecyRateOn C (favourableDecodingOrderSet N) =
      optimalMinSecrecyRateOn C (secureDecodingOrderSet N) := by
  refine le_antisymm ?_ (optimalMinSecrecyRateOn_le_favourable_of_subset C _)
  rw [optimalMinSecrecyRateOn_def]
  split_ifs with hL
  · obtain ⟨D₀, hD₀_mem, hD₀_eq⟩ := Finset.exists_mem_eq_sup' hL C.minSecrecyRate
    obtain ⟨hD₀_L, hD₀_C1⟩ := mem_feasibleOrderSet_iff.mp hD₀_mem
    rw [hD₀_eq]
    exact minSecrecyRate_le_optimalMinSecrecyRateOn C
      (favourableDecodingOrderSet_subset_secureDecodingOrderSet N hD₀_L) hD₀_C1
  · exact optimalMinSecrecyRateOn_nonneg C (secureDecodingOrderSet N)

/-- For any physical `DownlinkNoma` configuration, the optimal minimum secrecy rate over
`nonFavourableDecodingOrderSet` is at most that over `favourableDecodingOrderSet`. -/
theorem optimalMinSecrecyRateOn_nonFavourable_le_favourable {N : ℕ} (C : DownlinkNoma N)
    [IsPhysicalNoma C] :
    optimalMinSecrecyRateOn C (nonFavourableDecodingOrderSet N) ≤
      optimalMinSecrecyRateOn C (favourableDecodingOrderSet N) :=
  optimalMinSecrecyRateOn_le_favourable_of_subset C (nonFavourableDecodingOrderSet N)

private def fixLastPermEquiv (n : ℕ) :
    {d : Equiv.Perm (Fin (n + 1)) // d (Fin.last n) = Fin.last n} ≃ Equiv.Perm (Fin n) where
  toFun d :=
    { toFun := fun i ↦
        ⟨(d.1 i.castSucc).1, Fin.lt_last_iff_ne_last.mpr fun hlast ↦
          Fin.castSucc_ne_last i (d.1.injective (hlast.trans d.2.symm))⟩
      invFun := fun i ↦
        ⟨(d.1.symm i.castSucc).1, Fin.lt_last_iff_ne_last.mpr fun hlast ↦
          Fin.castSucc_ne_last i (d.1.symm.injective
            (hlast.trans (d.1.symm_apply_eq.mpr d.2.symm).symm))⟩
      left_inv := fun i ↦ Fin.ext <| by
        dsimp only
        have hstep :
            (⟨(d.1 i.castSucc).1, Fin.lt_last_iff_ne_last.mpr fun hlast ↦
              Fin.castSucc_ne_last i (d.1.injective (hlast.trans d.2.symm))⟩ : Fin n).castSucc =
            d.1 i.castSucc := by
          ext
          rfl
        rw [hstep]
        exact congrArg Fin.val (d.1.symm_apply_apply i.castSucc)
      right_inv := fun i ↦ Fin.ext <| by
        dsimp only
        have hstep :
            (⟨(d.1.symm i.castSucc).1, Fin.lt_last_iff_ne_last.mpr fun hlast ↦
              Fin.castSucc_ne_last i (d.1.symm.injective
                (hlast.trans (d.1.symm_apply_eq.mpr d.2.symm).symm))⟩ : Fin n).castSucc =
            d.1.symm i.castSucc := by
          ext
          rfl
        rw [hstep]
        exact congrArg Fin.val (d.1.apply_symm_apply i.castSucc) }
  invFun p :=
    ⟨{ toFun := Fin.lastCases (Fin.last n) (fun i ↦ (p i).castSucc)
       invFun := Fin.lastCases (Fin.last n) (fun i ↦ (p.symm i).castSucc)
       left_inv := fun k ↦ by cases k using Fin.lastCases <;> simp
       right_inv := fun k ↦ by cases k using Fin.lastCases <;> simp },
     by simp⟩
  left_inv d := by
    refine Subtype.ext <| Equiv.Perm.ext fun k ↦ ?_
    cases k using Fin.lastCases with
    | last =>
      change Fin.lastCases (Fin.last n) _ (Fin.last n) = d.1 (Fin.last n)
      rw [Fin.lastCases_last, d.2]
    | cast i =>
      change Fin.lastCases (Fin.last n) _ i.castSucc = d.1 i.castSucc
      rw [Fin.lastCases_castSucc]
      exact Fin.ext rfl
  right_inv p := by
    refine Equiv.Perm.ext fun i ↦ Fin.ext ?_
    simp only [Equiv.coe_fn_mk, Fin.lastCases_castSucc, Fin.val_castSucc]

private def colLastEquiv (n : ℕ) (m : Fin (n + 1)) :
    {d : Equiv.Perm (Fin (n + 1)) // d (Fin.last n) = m} ≃
      {d : Equiv.Perm (Fin (n + 1)) // d (Fin.last n) = Fin.last n} where
  toFun d := ⟨Equiv.swap m (Fin.last n) * d.1, by simp [d.2]⟩
  invFun d := ⟨Equiv.swap m (Fin.last n) * d.1, by simp [d.2]⟩
  left_inv d := by ext k; simp
  right_inv d := by ext k; simp

/-- Total number of favourable (last-stage) secure decoding orders for an `N`-user system equals
`((N - 1)!) ^ N`. -/
theorem card_favourableDecodingOrderSet (N : ℕ) :
    (favourableDecodingOrderSet N).card = ((N - 1).factorial) ^ N := by
  classical
  rcases N with _ | n
  · have huniv : favourableDecodingOrderSet 0 = Finset.univ := by
      ext D
      simp only [mem_favourableDecodingOrderSet_iff, Finset.mem_univ, iff_true]
      intro i
      exact Fin.elim0 i
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  · let colSet : Fin (n + 1) → Finset (Equiv.Perm (Fin (n + 1))) := fun m ↦
      Finset.univ.filter fun d ↦ d (Fin.last n) = m
    have hpi : favourableDecodingOrderSet (n + 1) = Fintype.piFinset colSet := by
      ext D
      simp only [mem_favourableDecodingOrderSet_iff, isLastStageDecodingOrder_iff_apply_last,
        Fintype.mem_piFinset, colSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hpi, Fintype.card_piFinset]
    have hcard : ∀ m : Fin (n + 1), (colSet m).card = n.factorial := by
      intro m
      have hsub : (colSet m).card =
          Fintype.card {d : Equiv.Perm (Fin (n + 1)) // d (Fin.last n) = m} := by
        rw [Fintype.card_subtype]
      rw [hsub, Fintype.card_congr ((colLastEquiv n m).trans (fixLastPermEquiv n)),
        Fintype.card_perm, Fintype.card_fin]
    simp_rw [hcard, Finset.prod_const, Finset.card_fin]
    simp

/-- For two users, `favourableDecodingOrderSet 2` equals `{secureTwoUserOrder}`. -/
theorem favourableDecodingOrderSet_two_eq :
    favourableDecodingOrderSet 2 = {secureTwoUserOrder} := by
  have hmem : secureTwoUserOrder ∈ favourableDecodingOrderSet 2 := by
    rw [mem_favourableDecodingOrderSet_iff, isLastStageDecodingOrder_iff_apply_last]
    intro m
    fin_cases m <;> simp [Fin.last]
  have hcard : (favourableDecodingOrderSet 2).card = 1 := by
    rw [card_favourableDecodingOrderSet]
    norm_num
  obtain ⟨D, hD⟩ := Finset.card_eq_one.mp hcard
  rw [hD] at hmem ⊢
  rw [Finset.mem_singleton.mp hmem]

/-- For two users, `secureDecodingOrderSet 2` equals `{secureTwoUserOrder}`. -/
theorem secureDecodingOrderSet_two_eq :
    secureDecodingOrderSet 2 = {secureTwoUserOrder} := by
  have hmem : secureTwoUserOrder ∈ secureDecodingOrderSet 2 :=
    (mem_secureDecodingOrderSet_iff _).mpr isSecureDecodingOrder_secureTwoUserOrder
  obtain ⟨D, hD⟩ := Finset.card_eq_one.mp card_secureDecodingOrderSet_two
  rw [hD] at hmem ⊢
  rw [Finset.mem_singleton.mp hmem]

/-- For two users, `favourableDecodingOrderSet 2` and `secureDecodingOrderSet 2` coincide. -/
theorem favourableDecodingOrderSet_eq_secureDecodingOrderSet_two :
    favourableDecodingOrderSet 2 = secureDecodingOrderSet 2 :=
  favourableDecodingOrderSet_two_eq.trans secureDecodingOrderSet_two_eq.symm

/-- For two users, `nonFavourableDecodingOrderSet 2` is empty. -/
theorem nonFavourableDecodingOrderSet_two :
    nonFavourableDecodingOrderSet 2 = ∅ := by
  have hdisj := disjoint_favourableDecodingOrderSet_nonFavourableDecodingOrderSet 2
  rw [favourableDecodingOrderSet_eq_secureDecodingOrderSet_two] at hdisj
  ext D
  simp only [Finset.notMem_empty, iff_false]
  intro hmem
  exact Finset.disjoint_right.mp hdisj hmem
    (nonFavourableDecodingOrderSet_subset_secureDecodingOrderSet 2 hmem)

/-- Exact count of favourable decoding orders for `N = 3` (`8`). -/
theorem card_favourableDecodingOrderSet_three :
    (favourableDecodingOrderSet 3).card = 8 := by
  rw [card_favourableDecodingOrderSet]
  norm_num

/-- Exact count of non-favourable secure decoding orders for `N = 3` (`4`). -/
theorem card_nonFavourableDecodingOrderSet_three :
    (nonFavourableDecodingOrderSet 3).card = 4 := by
  have hunion := favourableDecodingOrderSet_union_nonFavourableDecodingOrderSet 3
  have hdisj := disjoint_favourableDecodingOrderSet_nonFavourableDecodingOrderSet 3
  have hsum : (favourableDecodingOrderSet 3).card + (nonFavourableDecodingOrderSet 3).card =
      (secureDecodingOrderSet 3).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [card_favourableDecodingOrderSet_three, card_secureDecodingOrderSet_three] at hsum
  omega

/-- Exact count of favourable decoding orders for `N = 4` (`1296`). -/
theorem card_favourableDecodingOrderSet_four :
    (favourableDecodingOrderSet 4).card = 1296 := by
  rw [card_favourableDecodingOrderSet]
  norm_num

/-- Exact count of non-favourable secure decoding orders for `N = 4` (`1740`). -/
theorem card_nonFavourableDecodingOrderSet_four :
    (nonFavourableDecodingOrderSet 4).card = 1740 := by
  have hunion := favourableDecodingOrderSet_union_nonFavourableDecodingOrderSet 4
  have hdisj := disjoint_favourableDecodingOrderSet_nonFavourableDecodingOrderSet 4
  have hsum : (favourableDecodingOrderSet 4).card + (nonFavourableDecodingOrderSet 4).card =
      (secureDecodingOrderSet 4).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [card_favourableDecodingOrderSet_four, card_secureDecodingOrderSet_four] at hsum
  omega

private lemma witnessNonFavourable_exists {N : ℕ} (hN : 3 ≤ N) :
    ∃ D : DecodingOrder N, IsSecureDecodingOrder D ∧ ¬ IsLastStageDecodingOrder D := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
  let last : Fin (n + 3) := Fin.last (n + 2)
  let penult : Fin (n + 3) := ⟨n + 1, by omega⟩
  let pLast : Equiv.Perm (Fin (n + 3)) := Equiv.swap penult last
  let pCol : DecodingOrder (n + 3) := fun m ↦
    if m = last then pLast else Equiv.swap m last * Equiv.swap (0 : Fin (n + 3)) m
  have h0_ne_last : (0 : Fin (n + 3)) ≠ last := by
    intro h
    have hv := congrArg Fin.val h
    simp [last] at hv
  have hcol_last : ∀ {m : Fin (n + 3)}, m ≠ last → pCol m 0 = last := by
    intro m hm
    have hite : pCol m = Equiv.swap m last * Equiv.swap (0 : Fin (n + 3)) m := by
      dsimp [pCol]
      split_ifs with h
      · exact False.elim (hm h)
      · rfl
    rw [hite, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_left]
  have hcol_self : ∀ {m : Fin (n + 3)}, m ≠ last → pCol m last = m := by
    intro m hm
    have hite : pCol m = Equiv.swap m last * Equiv.swap (0 : Fin (n + 3)) m := by
      dsimp [pCol]
      split_ifs with h
      · exact False.elim (hm h)
      · rfl
    rw [hite, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h0_ne_last.symm hm.symm,
      Equiv.swap_apply_right]
  refine ⟨pCol, ?_, ?_⟩
  · intro i j hij
    by_cases hj : j = last
    · subst hj
      have hi : i ≠ last := hij.ne
      have hi0 : (pCol i).symm last = 0 := (pCol i).symm_apply_eq.mpr (hcol_last hi).symm
      have hj_pen : (pCol last).symm last = penult := by
        have hite : pCol last = pLast := by
          dsimp [pCol]
          exact ite_eq_left_of_eq_true pLast _ (eq_true rfl)
        rw [hite, Equiv.symm_apply_eq]
        exact (Equiv.swap_apply_left penult last).symm
      rw [hi0, hj_pen]
      change (0 : Fin (n + 3)).1 < penult.1
      simp [penult]
    · have hj_lt : j < last := Fin.lt_last_iff_ne_last.mpr hj
      have hi : i ≠ last := (hij.trans hj_lt).ne
      have hjj : (pCol j).symm j = last := (pCol j).symm_apply_eq.mpr (hcol_self hj).symm
      have hij_ne : (pCol i).symm j ≠ last := by
        intro heq
        have hj_eq : j = pCol i last := (pCol i).symm_apply_eq.mp heq
        rw [hcol_self hi] at hj_eq
        exact hij.ne hj_eq.symm
      rw [hjj]
      exact Fin.lt_last_iff_ne_last.mpr hij_ne
  · rw [isLastStageDecodingOrder_iff_apply_last]
    intro h
    have hlast := h last
    have hite : pCol last = pLast := by
      dsimp [pCol]
      exact ite_eq_left_of_eq_true pLast _ (eq_true rfl)
    change pCol last last = last at hlast
    rw [hite] at hlast
    have hpen : penult = last := (Equiv.swap_apply_right penult last).symm.trans hlast
    have hv : (penult : ℕ) = (last : ℕ) := congrArg Fin.val hpen
    simp [penult, last] at hv

/-- For `3 ≤ N`, `favourableDecodingOrderSet N` is a strict subset of `secureDecodingOrderSet N`. -/
theorem favourableDecodingOrderSet_ssubset_secureDecodingOrderSet {N : ℕ} (hN : 3 ≤ N) :
    favourableDecodingOrderSet N ⊂ secureDecodingOrderSet N := by
  refine Finset.ssubset_iff_subset_ne.mpr
    ⟨favourableDecodingOrderSet_subset_secureDecodingOrderSet N, fun heq ↦ ?_⟩
  obtain ⟨D, hsec, hnot⟩ := witnessNonFavourable_exists hN
  have hmem : D ∈ favourableDecodingOrderSet N := by
    rw [heq, mem_secureDecodingOrderSet_iff]
    exact hsec
  exact hnot ((mem_favourableDecodingOrderSet_iff D).mp hmem)

/-- In every secure decoding order for `N ≥ 1`, the strongest user `0` decodes itself at the last
stage `Fin.last n`. -/
theorem isSecureDecodingOrder_apply_last_zero {n : ℕ} {D : DecodingOrder (n + 1)}
    (hD : IsSecureDecodingOrder D) :
    D 0 (Fin.last n) = 0 := by
  by_contra hne
  have h0lt : (0 : Fin (n + 1)) < D 0 (Fin.last n) := Fin.pos_iff_ne_zero.mpr hne
  have hsec := hD h0lt
  rw [(D 0).symm_apply_apply (Fin.last n)] at hsec
  exact absurd (Fin.le_last ((D _).symm _)) (not_le_of_gt hsec)

end FavourableOrders

end Papers.arxiv_2103_16478
