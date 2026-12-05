module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "Probability of Consensus of
   Hegselmann-Krause Dynamics", arXiv:2103.02756, https://arxiv.org/abs/2103.02756. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02756.OneDimStar
public import Papers.arxiv_2103_02756.MeasureBounds

/-!
# Case-1 Repair of Lemma `pL12` (`n = 6, 7`) and One-Dimensional Theorem `pT2`

Completes the Case-1 repair of Lemma `pL12` (`main.tex:332-373`) for `n = 6, 7` via the inductive
invariants `StarOrInv6` and `StarOrInv7`, proves `SatisfiesStar ε x₀ → IsConsensus ε x₀` for
`4 ≤ n ≤ 7` (`0 ≤ ε`), formalizes Theorem `pT2` (`main.tex:89-97, 395-397`) on `ℝ` and
`EuclideanSpace ℝ (Fin 1)`, and verifies non-vacuity on `[0, 1]^6` and `[0, 1]^7` profiles under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_02756.InvLeft6`, `InvRight6`, `StarOrInv6`, `InvLeft7`, `InvRight7`,
  `StarOrInv7`: inductive invariant predicates repairing `(*)` for `n = 6, 7`.
- `Papers.arxiv_2103_02756.isConsensus_of_satisfiesStar_le_seven`: Case-1 consensus repair for
  `4 ≤ n ≤ 7` under `(*)`.
- `Papers.arxiv_2103_02756.prob_consensus_eq_connected_of_le_four_oneDim`,
  `Papers.arxiv_2103_02756.prob_consensus_ge_satisfiesStar_oneDim`,
  `Papers.arxiv_2103_02756.prob_consensus_bounds_oneDim`: one-dimensional Theorem `pT2`
  (with `P.real` and `EuclideanSpace ℝ (Fin 1)` variants).
- `Papers.arxiv_2103_02756.pT2_nonvacuity_fin_six_seven`: intended-domain non-vacuity check on
  `[0, 1]^6` and `[0, 1]^7`.

## Source correspondence

- `main.tex`, Section 2 (`pT2`, L89–97) and Section 4 (L332–397).

## Formalization notes

- Lemma `pL12` (`main.tex:332-373`) is false in one step at `n = 6, 7`; repaired inductively here
  via `StarOrInv6` and `StarOrInv7` (see `Papers/arxiv_2103_02756/README.md`).
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2103_02756

section OrderAveragingHelpers

private theorem avg_le_avg_of_subset {n : ℕ} {S T : Finset (Fin n)} (hST : S ⊆ T)
    (hS : S.Nonempty) (y : Fin n → ℝ) (hdom : ∀ a ∈ S, ∀ b ∈ T \ S, y a ≤ y b) :
    (S.card : ℝ)⁻¹ * ∑ a ∈ S, y a ≤ (T.card : ℝ)⁻¹ * ∑ b ∈ T, y b := by
  rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀
    (Nat.cast_pos.mpr (Finset.card_pos.mpr hS))
    (Nat.cast_pos.mpr (Finset.card_pos.mpr (hS.mono hST)))]
  have hcard : (T.card : ℝ) = S.card + (T \ S).card := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hST).symm.trans (add_comm _ _)
  have hsum : ∑ b ∈ T, y b = ∑ a ∈ S, y a + ∑ b ∈ T \ S, y b := by
    rw [← Finset.sum_sdiff hST, add_comm]
  have hdiff : (S.card : ℝ) * ∑ b ∈ T \ S, y b - ((T \ S).card : ℝ) * ∑ a ∈ S, y a =
      ∑ a ∈ S, ∑ b ∈ T \ S, (y b - y a) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  linarith [Finset.sum_nonneg fun a ha ↦ Finset.sum_nonneg fun b hb ↦ sub_nonneg.mpr
    (hdom a ha b hb), show (∑ b ∈ T, y b) * S.card - (∑ a ∈ S, y a) * T.card =
    ∑ a ∈ S, ∑ b ∈ T \ S, (y b - y a) by rw [hcard, hsum, ← hdiff]; ring]

private theorem avg_ge_avg_of_subset {n : ℕ} {S T : Finset (Fin n)} (hST : S ⊆ T)
    (hS : S.Nonempty) (y : Fin n → ℝ) (hdom : ∀ a ∈ S, ∀ b ∈ T \ S, y b ≤ y a) :
    (T.card : ℝ)⁻¹ * ∑ b ∈ T, y b ≤ (S.card : ℝ)⁻¹ * ∑ a ∈ S, y a := by
  have h := avg_le_avg_of_subset hST hS (fun i ↦ -y i) fun a ha b hb ↦ neg_le_neg (hdom a ha b hb)
  simp only [Finset.sum_neg_distrib, mul_neg] at h; linarith

private theorem hkNeighbors_eq_univ_of_ends {n : ℕ} {ε : ℝ} {y : Fin n → ℝ} (hy : Monotone y)
    (i first last : Fin n) (hf : ∀ k, first ≤ k) (hl : ∀ k, k ≤ last)
    (hL : y i - y first ≤ ε) (hR : y last - y i ≤ ε) : hkNeighbors ε y i = Finset.univ := by
  ext k; simp only [mem_hkNeighbors_iff, Finset.mem_univ, iff_true, Real.dist_eq, abs_le]
  have := hy (hf k); have := hy (hl k); constructor <;> linarith

private theorem hkStep_eq_Icc {n : ℕ} {ε : ℝ} {y : Fin n → ℝ} (hy : Monotone y)
    (i a b : Fin n) (hL : y i - y a ≤ ε) (hR : y b - y i ≤ ε)
    (hLo : ∀ k : Fin n, k < a → ε < y i - y k) (hRo : ∀ k : Fin n, b < k → ε < y k - y i)
    (c : ℕ) (s : ℝ)
    (hc : (Finset.univ.filter (fun k : Fin n ↦ a ≤ k ∧ k ≤ b)).card = c)
    (hs : (∑ k : Fin n, if a ≤ k ∧ k ≤ b then y k else 0) = s) : hkStep ε y i = s / c := by
  have hN : hkNeighbors ε y i = Finset.univ.filter (fun k : Fin n ↦ a ≤ k ∧ k ≤ b) := by
    ext k; simp only [mem_hkNeighbors_iff, Real.dist_eq, abs_le, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨hk1, hk2⟩ ↦ ⟨?_, ?_⟩, fun ⟨hk1, hk2⟩ ↦ ?_⟩
    · by_contra! hlt; exact absurd hk1 (not_le_of_gt (by linarith [hLo k hlt]))
    · by_contra! hgt; exact absurd hk2 (not_le_of_gt (hRo k hgt))
    · have := hy hk1; have := hy hk2; constructor <;> linarith
  rw [hkStep_apply, hN, smul_eq_mul, hc, Finset.sum_filter, hs, inv_mul_eq_div]

private theorem hkStep_ge_prefix {n : ℕ} {ε : ℝ} {y : Fin n → ℝ} (hy : Monotone y)
    (first m : Fin n) (hf : ∀ k, first ≤ k) (h : y m - y first ≤ ε) (c : ℕ) (s : ℝ)
    (hc : (Finset.univ.filter (fun j : Fin n ↦ j ≤ m)).card = c)
    (hs : (∑ j : Fin n, if j ≤ m then y j else 0) = s) : s / c ≤ hkStep ε y first := by
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j ≤ m)
  have hsub : S ⊆ hkNeighbors ε y first := fun j hj ↦ by
    rw [mem_hkNeighbors_iff, Real.dist_eq, abs_le]
    have := hy (hf j); have := hy (Finset.mem_filter.mp hj).2; constructor <;> linarith
  have havg := avg_le_avg_of_subset hsub ⟨first, by simp [S, hf m]⟩ y fun a ha b hb ↦
    hy ((Finset.mem_filter.mp ha).2.trans
      (by simpa [S] using (Finset.mem_sdiff.mp hb).2 : m < b).le)
  change (S.card : ℝ)⁻¹ * ∑ j ∈ S, y j ≤ _ at havg
  rw [hc, Finset.sum_filter, hs, inv_mul_eq_div] at havg; rwa [hkStep_apply, smul_eq_mul]

private theorem hkStep_le_suffix {n : ℕ} {ε : ℝ} {y : Fin n → ℝ} (hy : Monotone y)
    (last m : Fin n) (hl : ∀ k, k ≤ last) (h : y last - y m ≤ ε) (c : ℕ) (s : ℝ)
    (hc : (Finset.univ.filter (fun j : Fin n ↦ m ≤ j)).card = c)
    (hs : (∑ j : Fin n, if m ≤ j then y j else 0) = s) : hkStep ε y last ≤ s / c := by
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ m ≤ j)
  have hsub : S ⊆ hkNeighbors ε y last := fun j hj ↦ by
    rw [mem_hkNeighbors_iff, Real.dist_eq, abs_le]
    have := hy (Finset.mem_filter.mp hj).2; have := hy (hl j); constructor <;> linarith
  have havg := avg_ge_avg_of_subset hsub ⟨last, by simp [S, hl m]⟩ y fun a ha b hb ↦
    hy ((by simpa [S] using (Finset.mem_sdiff.mp hb).2 : b < m).le.trans
      (Finset.mem_filter.mp ha).2)
  change _ ≤ (S.card : ℝ)⁻¹ * ∑ j ∈ S, y j at havg
  rw [hc, Finset.sum_filter, hs] at havg
  rw [hkStep_apply, smul_eq_mul]; exact havg.trans (le_of_eq (inv_mul_eq_div _ _))

private theorem connected_of_two_spans {n : ℕ} {ε : ℝ} {x : Fin n → ℝ} (hn : 0 < n) (m : Fin n)
    (hL : TauCeti.orderStatistic m x - TauCeti.orderStatistic ⟨0, hn⟩ x ≤ ε)
    (hR : TauCeti.orderStatistic ⟨n - 1, by omega⟩ x - TauCeti.orderStatistic m x ≤ ε) :
    (hkGraph ε x).Connected := by
  have hy : Monotone (x ∘ Tuple.sort x) := Tuple.monotone_sort x
  rw [← TauCeti.orderStatistic_comp_perm m x (Tuple.sort x),
    ← TauCeti.orderStatistic_comp_perm ⟨0, hn⟩ x (Tuple.sort x)] at hL
  rw [← TauCeti.orderStatistic_comp_perm ⟨n - 1, by omega⟩ x (Tuple.sort x),
    ← TauCeti.orderStatistic_comp_perm m x (Tuple.sort x)] at hR
  simp only [orderStatistic_eq_of_monotone hy] at hL hR
  rw [← connected_hkGraph_comp_perm ε x (Tuple.sort x),
    connected_hkGraph_iff_succ_le_eps_of_monotone hy]
  refine ⟨hn, fun k hk ↦ ?_⟩
  by_cases hkm : k + 1 ≤ m.val
  · have := hy (show (⟨0, hn⟩ : Fin n) ≤ ⟨k, by omega⟩ from Fin.mk_le_mk.mpr (Nat.zero_le k))
    have := hy (show (⟨k + 1, hk⟩ : Fin n) ≤ m from Fin.le_def.mpr hkm); linarith
  · have := hy (show m ≤ ⟨k, by omega⟩ from Fin.le_def.mpr (by simp; omega))
    have := hy (show (⟨k + 1, hk⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
    linarith

private theorem monotone_neg_rev {n : ℕ} {y : Fin n → ℝ} (hy : Monotone y) :
    Monotone (fun j : Fin n ↦ -y j.rev) :=
  fun _ _ hab ↦ neg_le_neg (hy (Fin.rev_le_rev.mpr hab))

private theorem mono6 {y : Fin 6 → ℝ} (hy : Monotone y) :
    y 0 ≤ y 1 ∧ y 1 ≤ y 2 ∧ y 2 ≤ y 3 ∧ y 3 ≤ y 4 ∧ y 4 ≤ y 5 :=
  ⟨hy (by decide), hy (by decide), hy (by decide), hy (by decide), hy (by decide)⟩

private theorem mono7 {y : Fin 7 → ℝ} (hy : Monotone y) :
    y 0 ≤ y 1 ∧ y 1 ≤ y 2 ∧ y 2 ≤ y 3 ∧ y 3 ≤ y 4 ∧ y 4 ≤ y 5 ∧ y 5 ≤ y 6 :=
  ⟨hy (by decide), hy (by decide), hy (by decide), hy (by decide), hy (by decide), hy (by decide)⟩

end OrderAveragingHelpers

section RepairFinSix

/-- Left-anchored invariant on `Fin 6`: `x_{(4)} - x_{(0)} ≤ ε` and `x_{(5)} - x_{(4)} ≤ ε`. -/
def InvLeft6 (ε : ℝ) (x : Fin 6 → ℝ) : Prop :=
  TauCeti.orderStatistic 4 x - TauCeti.orderStatistic 0 x ≤ ε ∧
    TauCeti.orderStatistic 5 x - TauCeti.orderStatistic 4 x ≤ ε

/-- Characterization of `InvLeft6`. -/
@[simp] theorem invLeft6_iff (ε : ℝ) (x : Fin 6 → ℝ) :
    InvLeft6 ε x ↔ TauCeti.orderStatistic 4 x - TauCeti.orderStatistic 0 x ≤ ε ∧
      TauCeti.orderStatistic 5 x - TauCeti.orderStatistic 4 x ≤ ε := Iff.rfl

/-- Permutation invariance of `InvLeft6`. -/
theorem invLeft6_comp_perm (ε : ℝ) (x : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    InvLeft6 ε (x ∘ σ) ↔ InvLeft6 ε x := by simp [invLeft6_iff]

/-- Right-anchored invariant on `Fin 6`: `x_{(5)} - x_{(1)} ≤ ε` and `x_{(1)} - x_{(0)} ≤ ε`. -/
def InvRight6 (ε : ℝ) (x : Fin 6 → ℝ) : Prop :=
  TauCeti.orderStatistic 5 x - TauCeti.orderStatistic 1 x ≤ ε ∧
    TauCeti.orderStatistic 1 x - TauCeti.orderStatistic 0 x ≤ ε

/-- Characterization of `InvRight6`. -/
@[simp] theorem invRight6_iff (ε : ℝ) (x : Fin 6 → ℝ) :
    InvRight6 ε x ↔ TauCeti.orderStatistic 5 x - TauCeti.orderStatistic 1 x ≤ ε ∧
      TauCeti.orderStatistic 1 x - TauCeti.orderStatistic 0 x ≤ ε := Iff.rfl

/-- Permutation invariance of `InvRight6`. -/
theorem invRight6_comp_perm (ε : ℝ) (x : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    InvRight6 ε (x ∘ σ) ↔ InvRight6 ε x := by simp [invRight6_iff]

/-- Disjunctive inductive invariant on `Fin 6`: `(*)` or `InvLeft6` or `InvRight6`. -/
def StarOrInv6 (ε : ℝ) (x : Fin 6 → ℝ) : Prop :=
  SatisfiesStar ε x ∨ InvLeft6 ε x ∨ InvRight6 ε x

/-- Characterization of `StarOrInv6`. -/
@[simp] theorem starOrInv6_iff (ε : ℝ) (x : Fin 6 → ℝ) :
    StarOrInv6 ε x ↔ SatisfiesStar ε x ∨ InvLeft6 ε x ∨ InvRight6 ε x := Iff.rfl

/-- Permutation invariance of `StarOrInv6`. -/
theorem starOrInv6_comp_perm (ε : ℝ) (x : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    StarOrInv6 ε (x ∘ σ) ↔ StarOrInv6 ε x := by simp

/-- Any profile satisfying `StarOrInv6 ε x` has a connected interaction graph. -/
theorem connected_of_starOrInv6 {ε : ℝ} {x : Fin 6 → ℝ} (h : StarOrInv6 ε x) :
    (hkGraph ε x).Connected := by
  rcases (starOrInv6_iff ε x).mp h with hS | hL | hR
  · exact connected_of_satisfiesStar hS
  · rw [invLeft6_iff] at hL; exact connected_of_two_spans (by omega) 4 hL.1 hL.2
  · rw [invRight6_iff] at hR; exact connected_of_two_spans (by omega) 1 hR.2 hR.1

private theorem invRight6_of_invLeft6_neg_rev {ε : ℝ} {y : Fin 6 → ℝ} (hy : Monotone y)
    (h : InvLeft6 ε (hkStep ε (fun k ↦ -y k.rev))) : InvRight6 ε (hkStep ε y) := by
  rw [invLeft6_iff] at h
  simp only [orderStatistic_eq_of_monotone (monotone_hkStep_of_monotone ε (monotone_neg_rev hy)),
    hkStep_neg_rev] at h
  rw [invRight6_iff]; simp only [orderStatistic_eq_of_monotone (monotone_hkStep_of_monotone ε hy)]
  change -hkStep ε y 1 - -hkStep ε y 5 ≤ ε ∧ -hkStep ε y 0 - -hkStep ε y 1 ≤ ε at h
  exact ⟨by linarith, by linarith⟩

private theorem invLeft6_hkStep_monotone {ε : ℝ} (hε : 0 ≤ ε) {y : Fin 6 → ℝ} (hy : Monotone y)
    (h04 : y 4 - y 0 ≤ ε) (h45 : y 5 - y 4 ≤ ε) : InvLeft6 ε (hkStep ε y) := by
  obtain ⟨hy01, hy12, hy23, hy34, hy45⟩ := mono6 hy
  have h4_val : hkStep ε y 4 = (y 0 + y 1 + y 2 + y 3 + y 4 + y 5) / 6 := by
    rw [hkStep_apply, hkNeighbors_eq_univ_of_ends hy 4 0 5 Fin.zero_le Fin.le_last h04 h45,
      Finset.card_univ, Fintype.card_fin, Fin.sum_univ_six, smul_eq_mul]; ring
  have h5_le : hkStep ε y 5 ≤ (y 4 + y 5) / 2 := (hkStep_le_suffix (ε := ε) hy 5 4 Fin.le_last
    h45 2 (y 4 + y 5) (by decide) (by simp [Fin.sum_univ_six])).trans_eq (by norm_num)
  have h40' : hkStep ε y 4 - hkStep ε y 0 ≤ ε := by
    by_cases h05 : y 5 - y 0 ≤ ε
    · rw [hkStep_eq_of_isEpsTrivial ((isEpsTrivial_iff_orderStatistic (by omega)).mpr (by
        simp only [orderStatistic_eq_of_monotone hy]; exact h05)) 4 0, sub_self]; exact hε
    · have h0_val : hkStep ε y 0 = (y 0 + y 1 + y 2 + y 3 + y 4) / 5 := (hkStep_eq_Icc (ε := ε)
        hy 0 0 4 (by simp [hε]) h04 (fun _ hk ↦ absurd hk (Fin.not_lt_zero _))
        (fun k hk ↦ by have : k = 5 := Fin.ext (by omega); subst this; exact lt_of_not_ge h05)
        5 (y 0 + y 1 + y 2 + y 3 + y 4) (by decide) (by simp [Fin.sum_univ_six])).trans
        (by norm_num)
      linarith
  rw [invLeft6_iff]; simp only [orderStatistic_eq_of_monotone (monotone_hkStep_of_monotone ε hy)]
  exact ⟨h40', by linarith⟩

private theorem invRight6_hkStep_monotone {ε : ℝ} (hε : 0 ≤ ε) {y : Fin 6 → ℝ} (hy : Monotone y)
    (h15 : y 5 - y 1 ≤ ε) (h01 : y 1 - y 0 ≤ ε) : InvRight6 ε (hkStep ε y) :=
  invRight6_of_invLeft6_neg_rev hy (invLeft6_hkStep_monotone hε (monotone_neg_rev hy)
    (by change -y 1 - -y 5 ≤ ε; linarith) (by change -y 0 - -y 1 ≤ ε; linarith))

private theorem star_left_case_six {ε : ℝ} {y : Fin 6 → ℝ} (hy : Monotone y)
    (h14 : y 4 - y 1 ≤ ε) (hsum : (y 5 - y 4) + (y 1 - y 0) ≤ ε)
    (h40 : ε < y 4 - y 0) (h30 : y 3 - y 0 ≤ ε) : InvLeft6 ε (hkStep ε y) := by
  obtain ⟨hy01, hy12, hy23, hy34, hy45⟩ := mono6 hy
  have h4_val : hkStep ε y 4 = (y 1 + y 2 + y 3 + y 4 + y 5) / 5 := (hkStep_eq_Icc (ε := ε) hy 4
    1 5 h14 (by linarith) (fun k hk ↦ by rw [show k = 0 from Fin.ext (by omega)]; exact h40)
    (fun k hk ↦ absurd hk (Fin.not_lt.mpr (Fin.le_last k))) 5 (y 1 + y 2 + y 3 + y 4 + y 5)
    (by decide) (by simp [Fin.sum_univ_six])).trans (by norm_num)
  have h0_ge : (y 0 + y 1 + y 2 + y 3) / 4 ≤ hkStep ε y 0 := (le_of_eq (by norm_num)).trans
    (hkStep_ge_prefix (ε := ε) hy 0 3 Fin.zero_le h30 4 (y 0 + y 1 + y 2 + y 3) (by decide)
      (by simp [Fin.sum_univ_six]))
  have h5_le : hkStep ε y 5 ≤ (y 4 + y 5) / 2 := (hkStep_le_suffix (ε := ε) hy 5 4 Fin.le_last
    (by linarith) 2 (y 4 + y 5) (by decide) (by simp [Fin.sum_univ_six])).trans_eq (by norm_num)
  rw [invLeft6_iff]; simp only [orderStatistic_eq_of_monotone (monotone_hkStep_of_monotone ε hy)]
  exact ⟨by linarith, by linarith⟩

private theorem satisfiesStar_fin6_of_mono {ε : ℝ} {y : Fin 6 → ℝ} (hy : Monotone y)
    (h14 : y 4 - y 1 ≤ ε) (hsum : (y 5 - y 4) + (y 1 - y 0) ≤ ε) : SatisfiesStar ε y := by
  rw [satisfiesStar_iff]; refine ⟨by omega, ?_, ?_⟩ <;>
    simp only [orderStatistic_eq_of_monotone hy, starLeftIdx_eq, starRightIdx_eq] <;>
    first | exact h14 | exact hsum

private theorem starOrInv6_hkStep_monotone {ε : ℝ} (hε : 0 ≤ ε) {y : Fin 6 → ℝ}
    (hy : Monotone y) (h : StarOrInv6 ε y) : StarOrInv6 ε (hkStep ε y) := by
  rw [starOrInv6_iff] at h ⊢
  rcases h with hS | hL | hR
  · rw [satisfiesStar_iff] at hS
    obtain ⟨_, h14, hsum⟩ := hS
    simp only [orderStatistic_eq_of_monotone hy, starLeftIdx_eq, starRightIdx_eq] at h14 hsum
    change y 4 - y 1 ≤ ε at h14; change (y 5 - y 4) + (y 1 - y 0) ≤ ε at hsum
    obtain ⟨hy01, hy12, hy23, hy34, hy45⟩ := mono6 hy
    by_cases h40 : y 4 - y 0 ≤ ε
    · exact Or.inr (Or.inl (invLeft6_hkStep_monotone hε hy h40 (by linarith)))
    · by_cases h51 : y 5 - y 1 ≤ ε
      · exact Or.inr (Or.inr (invRight6_hkStep_monotone hε hy h51 (by linarith)))
      · by_cases h30 : y 3 - y 0 ≤ ε
        · exact Or.inr (Or.inl (star_left_case_six hy h14 hsum (lt_of_not_ge h40) h30))
        · by_cases h52 : y 5 - y 2 ≤ ε
          · exact Or.inr (Or.inr (invRight6_of_invLeft6_neg_rev hy
              (star_left_case_six (monotone_neg_rev hy) (by change -y 1 - -y 4 ≤ ε; linarith)
                (by change (-y 0 - -y 1) + (-y 4 - -y 5) ≤ ε; linarith)
                (by change ε < -y 1 - -y 5; linarith) (by change -y 2 - -y 5 ≤ ε; linarith))))
          · have hv0 : hkStep ε y 0 = (y 0 + y 1 + y 2) / 3 := (hkStep_eq_Icc (ε := ε) hy 0 0 2
              (by simp [hε]) (by linarith) (fun _ hk ↦ absurd hk (Fin.not_lt_zero _))
              (fun k hk ↦ by have : y 3 ≤ y k := hy (Fin.le_def.mpr (by omega)); linarith)
              3 (y 0 + y 1 + y 2) (by decide) (by simp [Fin.sum_univ_six])).trans (by norm_num)
            have hv1 : hkStep ε y 1 = (y 0 + y 1 + y 2 + y 3 + y 4) / 5 := (hkStep_eq_Icc (ε := ε)
              hy 1 0 4 (by linarith) h14 (fun _ hk ↦ absurd hk (Fin.not_lt_zero _))
              (fun k hk ↦ by rw [show k = 5 from Fin.ext (by omega)]; exact lt_of_not_ge h51)
              5 (y 0 + y 1 + y 2 + y 3 + y 4) (by decide) (by simp [Fin.sum_univ_six])).trans
              (by norm_num)
            have hv4 : hkStep ε y 4 = (y 1 + y 2 + y 3 + y 4 + y 5) / 5 := (hkStep_eq_Icc (ε := ε)
              hy 4 1 5 h14 (by linarith)
              (fun k hk ↦ by rw [show k = 0 from Fin.ext (by omega)]; exact lt_of_not_ge h40)
              (fun k hk ↦ absurd hk (Fin.not_lt.mpr (Fin.le_last k)))
              5 (y 1 + y 2 + y 3 + y 4 + y 5) (by decide) (by simp [Fin.sum_univ_six])).trans
              (by norm_num)
            have hv5 : hkStep ε y 5 = (y 3 + y 4 + y 5) / 3 := (hkStep_eq_Icc (ε := ε) hy 5 3 5
              (by linarith) (by simp [hε])
              (fun k hk ↦ by have : y k ≤ y 2 := hy (Fin.le_def.mpr (by omega)); linarith)
              (fun k hk ↦ absurd hk (Fin.not_lt.mpr (Fin.le_last k)))
              3 (y 3 + y 4 + y 5) (by decide) (by simp [Fin.sum_univ_six])).trans (by norm_num)
            exact Or.inl (satisfiesStar_fin6_of_mono (monotone_hkStep_of_monotone ε hy)
              (by linarith) (by linarith))
  · rw [invLeft6_iff] at hL; simp only [orderStatistic_eq_of_monotone hy] at hL
    exact Or.inr (Or.inl (invLeft6_hkStep_monotone hε hy hL.1 hL.2))
  · rw [invRight6_iff] at hR; simp only [orderStatistic_eq_of_monotone hy] at hR
    exact Or.inr (Or.inr (invRight6_hkStep_monotone hε hy hR.1 hR.2))

/-- One synchronous HK step preserves `StarOrInv6` for `0 ≤ ε`. -/
theorem starOrInv6_hkStep {ε : ℝ} (hε : 0 ≤ ε) {x : Fin 6 → ℝ} (h : StarOrInv6 ε x) :
    StarOrInv6 ε (hkStep ε x) := by
  rw [← starOrInv6_comp_perm ε x (Tuple.sort x)] at h
  rw [← starOrInv6_comp_perm ε (hkStep ε x) (Tuple.sort x), ← hkStep_comp_perm]
  exact starOrInv6_hkStep_monotone hε (Tuple.monotone_sort x) h

/-- Case-1 repair of Lemma `pL12` for `n = 6`: condition `(*)` implies consensus for `0 ≤ ε`. -/
theorem isConsensus_of_satisfiesStar_fin_six {ε : ℝ} (hε : 0 ≤ ε) {x₀ : Fin 6 → ℝ}
    (hstar : SatisfiesStar ε x₀) : IsConsensus ε x₀ :=
  isConsensus_of_forall_connected fun t ↦ connected_of_starOrInv6 (Nat.rec
    (by simpa [starOrInv6_iff] using Or.inl hstar)
    (fun _ ih ↦ by rw [hkTrajectory_succ]; exact starOrInv6_hkStep hε ih) t)

end RepairFinSix

section RepairFinSeven

/-- Left-anchored invariant on `Fin 7`: `x_{(4)} - x_{(0)} ≤ ε` and `x_{(6)} - x_{(4)} ≤ ε`. -/
def InvLeft7 (ε : ℝ) (x : Fin 7 → ℝ) : Prop :=
  TauCeti.orderStatistic 4 x - TauCeti.orderStatistic 0 x ≤ ε ∧
    TauCeti.orderStatistic 6 x - TauCeti.orderStatistic 4 x ≤ ε

/-- Characterization of `InvLeft7`. -/
@[simp] theorem invLeft7_iff (ε : ℝ) (x : Fin 7 → ℝ) :
    InvLeft7 ε x ↔ TauCeti.orderStatistic 4 x - TauCeti.orderStatistic 0 x ≤ ε ∧
      TauCeti.orderStatistic 6 x - TauCeti.orderStatistic 4 x ≤ ε := Iff.rfl

/-- Permutation invariance of `InvLeft7`. -/
theorem invLeft7_comp_perm (ε : ℝ) (x : Fin 7 → ℝ) (σ : Equiv.Perm (Fin 7)) :
    InvLeft7 ε (x ∘ σ) ↔ InvLeft7 ε x := by simp [invLeft7_iff]

/-- Right-anchored invariant on `Fin 7`: `x_{(6)} - x_{(2)} ≤ ε` and `x_{(2)} - x_{(0)} ≤ ε`. -/
def InvRight7 (ε : ℝ) (x : Fin 7 → ℝ) : Prop :=
  TauCeti.orderStatistic 6 x - TauCeti.orderStatistic 2 x ≤ ε ∧
    TauCeti.orderStatistic 2 x - TauCeti.orderStatistic 0 x ≤ ε

/-- Characterization of `InvRight7`. -/
@[simp] theorem invRight7_iff (ε : ℝ) (x : Fin 7 → ℝ) :
    InvRight7 ε x ↔ TauCeti.orderStatistic 6 x - TauCeti.orderStatistic 2 x ≤ ε ∧
      TauCeti.orderStatistic 2 x - TauCeti.orderStatistic 0 x ≤ ε := Iff.rfl

/-- Permutation invariance of `InvRight7`. -/
theorem invRight7_comp_perm (ε : ℝ) (x : Fin 7 → ℝ) (σ : Equiv.Perm (Fin 7)) :
    InvRight7 ε (x ∘ σ) ↔ InvRight7 ε x := by simp [invRight7_iff]

/-- Disjunctive inductive invariant on `Fin 7`: `(*)` or `InvLeft7` or `InvRight7`. -/
def StarOrInv7 (ε : ℝ) (x : Fin 7 → ℝ) : Prop :=
  SatisfiesStar ε x ∨ InvLeft7 ε x ∨ InvRight7 ε x

/-- Characterization of `StarOrInv7`. -/
@[simp] theorem starOrInv7_iff (ε : ℝ) (x : Fin 7 → ℝ) :
    StarOrInv7 ε x ↔ SatisfiesStar ε x ∨ InvLeft7 ε x ∨ InvRight7 ε x := Iff.rfl

/-- Permutation invariance of `StarOrInv7`. -/
theorem starOrInv7_comp_perm (ε : ℝ) (x : Fin 7 → ℝ) (σ : Equiv.Perm (Fin 7)) :
    StarOrInv7 ε (x ∘ σ) ↔ StarOrInv7 ε x := by simp

/-- Any profile satisfying `StarOrInv7 ε x` has a connected interaction graph. -/
theorem connected_of_starOrInv7 {ε : ℝ} {x : Fin 7 → ℝ} (h : StarOrInv7 ε x) :
    (hkGraph ε x).Connected := by
  rcases (starOrInv7_iff ε x).mp h with hS | hL | hR
  · exact connected_of_satisfiesStar hS
  · rw [invLeft7_iff] at hL; exact connected_of_two_spans (by omega) 4 hL.1 hL.2
  · rw [invRight7_iff] at hR; exact connected_of_two_spans (by omega) 2 hR.2 hR.1

private theorem invRight7_of_invLeft7_neg_rev {ε : ℝ} {y : Fin 7 → ℝ} (hy : Monotone y)
    (h : InvLeft7 ε (hkStep ε (fun k ↦ -y k.rev))) : InvRight7 ε (hkStep ε y) := by
  rw [invLeft7_iff] at h
  simp only [orderStatistic_eq_of_monotone (monotone_hkStep_of_monotone ε (monotone_neg_rev hy)),
    hkStep_neg_rev] at h
  rw [invRight7_iff]; simp only [orderStatistic_eq_of_monotone (monotone_hkStep_of_monotone ε hy)]
  change -hkStep ε y 2 - -hkStep ε y 6 ≤ ε ∧ -hkStep ε y 0 - -hkStep ε y 2 ≤ ε at h
  exact ⟨by linarith, by linarith⟩

private theorem invLeft7_of_invRight7_neg_rev {ε : ℝ} {y : Fin 7 → ℝ} (hy : Monotone y)
    (h : InvRight7 ε (hkStep ε (fun k ↦ -y k.rev))) : InvLeft7 ε (hkStep ε y) := by
  rw [invRight7_iff] at h
  simp only [orderStatistic_eq_of_monotone (monotone_hkStep_of_monotone ε (monotone_neg_rev hy)),
    hkStep_neg_rev] at h
  rw [invLeft7_iff]; simp only [orderStatistic_eq_of_monotone (monotone_hkStep_of_monotone ε hy)]
  change -hkStep ε y 0 - -hkStep ε y 4 ≤ ε ∧ -hkStep ε y 4 - -hkStep ε y 6 ≤ ε at h
  exact ⟨by linarith, by linarith⟩

private theorem invLeft7_hkStep_monotone {ε : ℝ} {y : Fin 7 → ℝ} (hy : Monotone y)
    (h04 : y 4 - y 0 ≤ ε) (h46 : y 6 - y 4 ≤ ε) : InvLeft7 ε (hkStep ε y) := by
  obtain ⟨hy01, hy12, hy23, hy34, hy45, hy56⟩ := mono7 hy
  have h4_val : hkStep ε y 4 = (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6) / 7 := by
    rw [hkStep_apply, hkNeighbors_eq_univ_of_ends hy 4 0 6 Fin.zero_le Fin.le_last h04 h46,
      Finset.card_univ, Fintype.card_fin, Fin.sum_univ_seven, smul_eq_mul]; ring
  have h0_ge : (y 0 + y 1 + y 2 + y 3 + y 4) / 5 ≤ hkStep ε y 0 := (le_of_eq (by norm_num)).trans
    (hkStep_ge_prefix (ε := ε) hy 0 4 Fin.zero_le h04 5 (y 0 + y 1 + y 2 + y 3 + y 4) (by decide)
      (by simp [Fin.sum_univ_seven]))
  have h6_le : hkStep ε y 6 ≤ (y 4 + y 5 + y 6) / 3 := (hkStep_le_suffix (ε := ε) hy 6 4
    Fin.le_last h46 3 (y 4 + y 5 + y 6) (by decide) (by simp [Fin.sum_univ_seven])).trans_eq
    (by norm_num)
  rw [invLeft7_iff]; simp only [orderStatistic_eq_of_monotone (monotone_hkStep_of_monotone ε hy)]
  exact ⟨by linarith, by linarith⟩

private theorem invRight7_hkStep_monotone {ε : ℝ} {y : Fin 7 → ℝ} (hy : Monotone y)
    (h26 : y 6 - y 2 ≤ ε) (h02 : y 2 - y 0 ≤ ε) : InvRight7 ε (hkStep ε y) :=
  invRight7_of_invLeft7_neg_rev hy (invLeft7_hkStep_monotone (monotone_neg_rev hy)
    (by change -y 2 - -y 6 ≤ ε; linarith) (by change -y 0 - -y 2 ≤ ε; linarith))

private theorem star_tf_case_seven {ε : ℝ} {y : Fin 7 → ℝ} (hy : Monotone y)
    (h24 : y 4 - y 2 ≤ ε) (hsum : (y 6 - y 4) + (y 2 - y 0) ≤ ε)
    (h62 : ε < y 6 - y 2) (h52 : y 5 - y 2 ≤ ε) : InvRight7 ε (hkStep ε y) := by
  obtain ⟨hy01, hy12, hy23, hy34, hy45, hy56⟩ := mono7 hy
  have h2_val : hkStep ε y 2 = (y 0 + y 1 + y 2 + y 3 + y 4 + y 5) / 6 := (hkStep_eq_Icc (ε := ε)
    hy 2 0 5 (by linarith) h52 (fun _ hk ↦ absurd hk (Fin.not_lt_zero _))
    (fun k hk ↦ by have : k = 6 := Fin.ext (by omega); subst this; exact h62)
    6 (y 0 + y 1 + y 2 + y 3 + y 4 + y 5) (by decide) (by simp [Fin.sum_univ_seven])).trans
    (by norm_num)
  have h0_ge : (y 0 + y 1 + y 2) / 3 ≤ hkStep ε y 0 := (le_of_eq (by norm_num)).trans
    (hkStep_ge_prefix (ε := ε) hy 0 2 Fin.zero_le (by linarith) 3 (y 0 + y 1 + y 2) (by decide)
      (by simp [Fin.sum_univ_seven]))
  have h6_le : hkStep ε y 6 ≤ (y 4 + y 5 + y 6) / 3 := (hkStep_le_suffix (ε := ε) hy 6 4
    Fin.le_last (by linarith) 3 (y 4 + y 5 + y 6) (by decide)
    (by simp [Fin.sum_univ_seven])).trans_eq (by norm_num)
  rw [invRight7_iff]; simp only [orderStatistic_eq_of_monotone (monotone_hkStep_of_monotone ε hy)]
  exact ⟨by linarith, by linarith⟩

private theorem satisfiesStar_fin7_of_mono {ε : ℝ} {y : Fin 7 → ℝ} (hy : Monotone y)
    (h24 : y 4 - y 2 ≤ ε) (hsum : (y 6 - y 4) + (y 2 - y 0) ≤ ε) : SatisfiesStar ε y := by
  rw [satisfiesStar_iff]; refine ⟨by omega, ?_, ?_⟩ <;>
    simp only [orderStatistic_eq_of_monotone hy, starLeftIdx_eq, starRightIdx_eq] <;>
    first | exact h24 | exact hsum

private theorem starOrInv7_hkStep_monotone {ε : ℝ} {y : Fin 7 → ℝ}
    (hy : Monotone y) (h : StarOrInv7 ε y) : StarOrInv7 ε (hkStep ε y) := by
  rw [starOrInv7_iff] at h ⊢
  rcases h with hS | hL | hR
  · rw [satisfiesStar_iff] at hS
    obtain ⟨_, h24, hsum⟩ := hS
    simp only [orderStatistic_eq_of_monotone hy, starLeftIdx_eq, starRightIdx_eq] at h24 hsum
    change y 4 - y 2 ≤ ε at h24; change (y 6 - y 4) + (y 2 - y 0) ≤ ε at hsum
    obtain ⟨hy01, hy12, hy23, hy34, hy45, hy56⟩ := mono7 hy
    by_cases h40 : y 4 - y 0 ≤ ε
    · exact Or.inr (Or.inl (invLeft7_hkStep_monotone hy h40 (by linarith)))
    · by_cases h62 : y 6 - y 2 ≤ ε
      · exact Or.inr (Or.inr (invRight7_hkStep_monotone hy h62 (by linarith)))
      · have h0_ge : (y 0 + y 1 + y 2) / 3 ≤ hkStep ε y 0 := (le_of_eq (by norm_num)).trans
          (hkStep_ge_prefix (ε := ε) hy 0 2 Fin.zero_le (by linarith) 3 (y 0 + y 1 + y 2)
            (by decide) (by simp [Fin.sum_univ_seven]))
        have h6_le : hkStep ε y 6 ≤ (y 4 + y 5 + y 6) / 3 := (hkStep_le_suffix (ε := ε) hy 6 4
          Fin.le_last (by linarith) 3 (y 4 + y 5 + y 6) (by decide)
          (by simp [Fin.sum_univ_seven])).trans_eq (by norm_num)
        by_cases h52 : y 5 - y 2 ≤ ε
        · by_cases h41 : y 4 - y 1 ≤ ε
          · have hv2 : hkStep ε y 2 = (y 0 + y 1 + y 2 + y 3 + y 4 + y 5) / 6 := (hkStep_eq_Icc
              (ε := ε) hy 2 0 5 (by linarith) h52 (fun _ hk ↦ absurd hk (Fin.not_lt_zero _))
              (fun k hk ↦ by rw [show k = 6 from Fin.ext (by omega)]; exact lt_of_not_ge h62)
              6 (y 0 + y 1 + y 2 + y 3 + y 4 + y 5) (by decide)
              (by simp [Fin.sum_univ_seven])).trans (by norm_num)
            have hv4 : hkStep ε y 4 = (y 1 + y 2 + y 3 + y 4 + y 5 + y 6) / 6 := (hkStep_eq_Icc
              (ε := ε) hy 4 1 6 h41 (by linarith)
              (fun k hk ↦ by rw [show k = 0 from Fin.ext (by omega)]; exact lt_of_not_ge h40)
              (fun k hk ↦ absurd hk (Fin.not_lt.mpr (Fin.le_last k)))
              6 (y 1 + y 2 + y 3 + y 4 + y 5 + y 6) (by decide)
              (by simp [Fin.sum_univ_seven])).trans (by norm_num)
            exact Or.inl (satisfiesStar_fin7_of_mono (monotone_hkStep_of_monotone ε hy)
              (by linarith) (by linarith))
          · exact Or.inr (Or.inr (star_tf_case_seven hy h24 hsum (lt_of_not_ge h62) h52))
        · by_cases h41 : y 4 - y 1 ≤ ε
          · exact Or.inr (Or.inl (invLeft7_of_invRight7_neg_rev hy
              (star_tf_case_seven (monotone_neg_rev hy) (by change -y 2 - -y 4 ≤ ε; linarith)
                (by change (-y 0 - -y 2) + (-y 4 - -y 6) ≤ ε; linarith)
                (by change ε < -y 0 - -y 4; linarith) (by change -y 1 - -y 4 ≤ ε; linarith))))
          · have hv2 : hkStep ε y 2 = (y 0 + y 1 + y 2 + y 3 + y 4) / 5 := (hkStep_eq_Icc (ε := ε)
              hy 2 0 4 (by linarith) h24 (fun _ hk ↦ absurd hk (Fin.not_lt_zero _))
              (fun k hk ↦ by have : y 5 ≤ y k := hy (Fin.le_def.mpr (by omega)); linarith)
              5 (y 0 + y 1 + y 2 + y 3 + y 4) (by decide) (by simp [Fin.sum_univ_seven])).trans
              (by norm_num)
            have hv4 : hkStep ε y 4 = (y 2 + y 3 + y 4 + y 5 + y 6) / 5 := (hkStep_eq_Icc (ε := ε)
              hy 4 2 6 h24 (by linarith)
              (fun k hk ↦ by have : y k ≤ y 1 := hy (Fin.le_def.mpr (by omega)); linarith)
              (fun k hk ↦ absurd hk (Fin.not_lt.mpr (Fin.le_last k)))
              5 (y 2 + y 3 + y 4 + y 5 + y 6) (by decide) (by simp [Fin.sum_univ_seven])).trans
              (by norm_num)
            exact Or.inl (satisfiesStar_fin7_of_mono (monotone_hkStep_of_monotone ε hy)
              (by linarith) (by linarith))
  · rw [invLeft7_iff] at hL; simp only [orderStatistic_eq_of_monotone hy] at hL
    exact Or.inr (Or.inl (invLeft7_hkStep_monotone hy hL.1 hL.2))
  · rw [invRight7_iff] at hR; simp only [orderStatistic_eq_of_monotone hy] at hR
    exact Or.inr (Or.inr (invRight7_hkStep_monotone hy hR.1 hR.2))

/-- One synchronous HK step preserves `StarOrInv7`. -/
theorem starOrInv7_hkStep {ε : ℝ} {x : Fin 7 → ℝ} (h : StarOrInv7 ε x) :
    StarOrInv7 ε (hkStep ε x) := by
  rw [← starOrInv7_comp_perm ε x (Tuple.sort x)] at h
  rw [← starOrInv7_comp_perm ε (hkStep ε x) (Tuple.sort x), ← hkStep_comp_perm]
  exact starOrInv7_hkStep_monotone (Tuple.monotone_sort x) h

/-- Case-1 repair of Lemma `pL12` for `n = 7`: condition `(*)` implies consensus. -/
theorem isConsensus_of_satisfiesStar_fin_seven {ε : ℝ} {x₀ : Fin 7 → ℝ}
    (hstar : SatisfiesStar ε x₀) : IsConsensus ε x₀ :=
  isConsensus_of_forall_connected fun t ↦ connected_of_starOrInv7 (Nat.rec
    (by simpa [starOrInv7_iff] using Or.inl hstar)
    (fun _ ih ↦ by rw [hkTrajectory_succ]; exact starOrInv7_hkStep ih) t)

/-- Combined Case-1 repair of Lemma `pL12`: condition `(*)` implies consensus for `4 ≤ n ≤ 7`. -/
theorem isConsensus_of_satisfiesStar_le_seven {n : ℕ} (hn4 : 4 ≤ n) (hn7 : n ≤ 7)
    {ε : ℝ} (hε : 0 ≤ ε) {x₀ : Fin n → ℝ} (hstar : SatisfiesStar ε x₀) :
    IsConsensus ε x₀ := by
  by_cases hn5 : n ≤ 5
  · exact isConsensus_of_satisfiesStar_le_five hn4 hn5 hε hstar
  · have hn67 : n = 6 ∨ n = 7 := by omega
    rcases hn67 with rfl | rfl
    · exact isConsensus_of_satisfiesStar_fin_six hε hstar
    · exact isConsensus_of_satisfiesStar_fin_seven hstar

end RepairFinSeven

section EuclideanBridge

private theorem toLp_one_dist_eq (u v : EuclideanSpace ℝ (Fin 1)) :
    dist u v = dist (u 0) (v 0) := by
  rw [PiLp.dist_eq_of_L2]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- Neighborhoods in `EuclideanSpace ℝ (Fin 1)` coincide with those of coordinate `0`. -/
theorem toLp_one_hkNeighbors_eq {n : ℕ} (ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin 1))
    (i : Fin n) : hkNeighbors ε x i = hkNeighbors ε (fun j ↦ x j 0) i := by
  ext j; simp [mem_hkNeighbors_iff, toLp_one_dist_eq]

/-- Interaction graphs in `EuclideanSpace ℝ (Fin 1)` equal those of coordinate `0`. -/
theorem toLp_one_hkGraph_eq {n : ℕ} (ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin 1)) :
    hkGraph ε x = hkGraph ε (fun j ↦ x j 0) := by
  ext i j; simp [hkGraph_adj, toLp_one_dist_eq]

/-- One HK step on `EuclideanSpace ℝ (Fin 1)` acts via scalar `hkStep` on coordinate `0`. -/
theorem toLp_one_hkStep_apply {n : ℕ} (ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin 1))
    (i : Fin n) : hkStep ε x i 0 = hkStep ε (fun j ↦ x j 0) i := by
  rw [hkStep_apply, hkStep_apply, toLp_one_hkNeighbors_eq, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul]; congr 1; simp [WithLp.ofLp_sum]

/-- HK trajectories on `EuclideanSpace ℝ (Fin 1)` project to scalar trajectories. -/
theorem toLp_one_hkTrajectory_apply {n : ℕ} (ε : ℝ) (x₀ : Fin n → EuclideanSpace ℝ (Fin 1))
    (t : ℕ) (i : Fin n) : hkTrajectory ε x₀ t i 0 = hkTrajectory ε (fun j ↦ x₀ j 0) t i := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [hkTrajectory_succ, hkTrajectory_succ, toLp_one_hkStep_apply,
      show (fun j ↦ hkTrajectory ε x₀ t j 0) = hkTrajectory ε (fun j ↦ x₀ j 0) t from funext ih]

/-- Diameter in `EuclideanSpace ℝ (Fin 1)` equals the scalar diameter of coordinate `0`. -/
theorem toLp_one_hkDiameter_eq {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 1)) :
    hkDiameter x = hkDiameter (fun j ↦ x j 0) := by
  by_cases hn : 0 < n
  · rw [hkDiameter_def hn, hkDiameter_def hn]; congr 1; funext p
    exact toLp_one_dist_eq (x p.1) (x p.2)
  · rw [le_antisymm (hkDiameter_le le_rfl fun i _ ↦ False.elim (hn i.pos)) (hkDiameter_nonneg _),
      le_antisymm (hkDiameter_le le_rfl fun i _ ↦ False.elim (hn i.pos)) (hkDiameter_nonneg _)]

/-- `δ`-triviality in `EuclideanSpace ℝ (Fin 1)` reduces to scalar `δ`-triviality. -/
theorem toLp_one_isEpsTrivial_iff {n : ℕ} (δ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin 1)) :
    IsEpsTrivial δ x ↔ IsEpsTrivial δ (fun j ↦ x j 0) := by
  simp [isEpsTrivial_iff, toLp_one_dist_eq]

/-- Consensus in `EuclideanSpace ℝ (Fin 1)` holds iff coordinate `0` reaches consensus. -/
theorem toLp_one_isConsensus_iff {n : ℕ} (ε : ℝ) (x₀ : Fin n → EuclideanSpace ℝ (Fin 1)) :
    IsConsensus ε x₀ ↔ IsConsensus ε (fun j ↦ x₀ j 0) := by
  simp only [isConsensus_iff, toLp_one_hkDiameter_eq]
  rw [show (fun t ↦ hkDiameter (fun j ↦ hkTrajectory ε x₀ t j 0)) =
      fun t ↦ hkDiameter (hkTrajectory ε (fun j ↦ x₀ j 0) t) from
    funext fun t ↦ congrArg hkDiameter (funext (toLp_one_hkTrajectory_apply ε x₀ t))]

end EuclideanBridge

section TheoremPT2

/-- Theorem `pT2`, part 1 (`ENNReal`): `P(consensus) = P(G(0) is connected)` for `1 ≤ n ≤ 4`. -/
theorem prob_consensus_eq_connected_of_le_four_oneDim {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) {ε : ℝ} (hε : 0 ≤ ε)
    {X₀ : Fin n → Ω → ℝ} :
    P (consensusEvent ε X₀) = P {ω | (hkGraph ε (fun i ↦ X₀ i ω)).Connected} := by
  congr 1; ext ω
  rw [mem_consensusEvent_iff, isConsensus_iff_connected_of_le_four_oneDim hn1 hn4 hε]; rfl

/-- Theorem `pT2`, part 1 (`P.real`): `P(consensus) = P(G(0) is connected)` for `1 ≤ n ≤ 4`. -/
theorem probReal_consensus_eq_connected_of_le_four_oneDim {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) {ε : ℝ} (hε : 0 ≤ ε)
    {X₀ : Fin n → Ω → ℝ} :
    P.real (consensusEvent ε X₀) = P.real {ω | (hkGraph ε (fun i ↦ X₀ i ω)).Connected} := by
  simp only [measureReal_def, prob_consensus_eq_connected_of_le_four_oneDim hn1 hn4 hε]

/-- `ε`-triviality implies `(*)` in probability for `4 ≤ n` (`ENNReal`). -/
theorem prob_isEpsTrivial_le_satisfiesStar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 4 ≤ n) {ε : ℝ} {X₀ : Fin n → Ω → ℝ} :
    P {ω | IsEpsTrivial ε (fun i ↦ X₀ i ω)} ≤ P {ω | SatisfiesStar ε (fun i ↦ X₀ i ω)} :=
  measure_mono fun _ hω ↦ isEpsTrivial_implies_satisfiesStar hn hω

/-- `ε`-triviality implies `(*)` in probability for `4 ≤ n` (`P.real`). -/
theorem probReal_isEpsTrivial_le_satisfiesStar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 4 ≤ n) {ε : ℝ} {X₀ : Fin n → Ω → ℝ} :
    P.real {ω | IsEpsTrivial ε (fun i ↦ X₀ i ω)} ≤
      P.real {ω | SatisfiesStar ε (fun i ↦ X₀ i ω)} :=
  ENNReal.toReal_mono (measure_ne_top P _) (prob_isEpsTrivial_le_satisfiesStar hn)

/-- Theorem `pT2`, part 2 (`ENNReal`, `4 ≤ n ≤ 7`): `P((*)) ≤ P(consensus)`. -/
theorem prob_consensus_ge_satisfiesStar_of_le_seven_oneDim {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn4 : 4 ≤ n) (hn7 : n ≤ 7) {ε : ℝ} (hε : 0 ≤ ε)
    {X₀ : Fin n → Ω → ℝ} :
    P {ω | SatisfiesStar ε (fun i ↦ X₀ i ω)} ≤ P (consensusEvent ε X₀) :=
  measure_mono fun ω hω ↦ (mem_consensusEvent_iff ε X₀ ω).mpr
    (isConsensus_of_satisfiesStar_le_seven hn4 hn7 hε hω)

/-- Theorem `pT2`, part 2 (`P.real`, `4 ≤ n ≤ 7`): `P((*)) ≤ P(consensus)`. -/
theorem probReal_consensus_ge_satisfiesStar_of_le_seven_oneDim {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn4 : 4 ≤ n) (hn7 : n ≤ 7)
    {ε : ℝ} (hε : 0 ≤ ε) {X₀ : Fin n → Ω → ℝ} :
    P.real {ω | SatisfiesStar ε (fun i ↦ X₀ i ω)} ≤ P.real (consensusEvent ε X₀) :=
  ENNReal.toReal_mono (measure_ne_top P _)
    (prob_consensus_ge_satisfiesStar_of_le_seven_oneDim hn4 hn7 hε)

/-- Theorem `pT2`, part 2 (`ENNReal`, `5 ≤ n ≤ 7`): `P((*)) ≤ P(consensus)`. -/
theorem prob_consensus_ge_satisfiesStar_oneDim {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn5 : 5 ≤ n) (hn7 : n ≤ 7) {ε : ℝ} (hε : 0 ≤ ε)
    {X₀ : Fin n → Ω → ℝ} :
    P {ω | SatisfiesStar ε (fun i ↦ X₀ i ω)} ≤ P (consensusEvent ε X₀) :=
  prob_consensus_ge_satisfiesStar_of_le_seven_oneDim (by omega) hn7 hε

/-- Theorem `pT2`, part 2 (`P.real`, `5 ≤ n ≤ 7`): `P((*)) ≤ P(consensus)`. -/
theorem probReal_consensus_ge_satisfiesStar_oneDim {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn5 : 5 ≤ n) (hn7 : n ≤ 7)
    {ε : ℝ} (hε : 0 ≤ ε) {X₀ : Fin n → Ω → ℝ} :
    P.real {ω | SatisfiesStar ε (fun i ↦ X₀ i ω)} ≤ P.real (consensusEvent ε X₀) :=
  probReal_consensus_ge_satisfiesStar_of_le_seven_oneDim (by omega) hn7 hε

/-- Theorem `pT2`, general bounds (`ENNReal`, `n ≥ 1`, `0 ≤ ε`). -/
theorem prob_consensus_bounds_oneDim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn1 : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) {X₀ : Fin n → Ω → ℝ} :
    P {ω | IsEpsTrivial ε (fun i ↦ X₀ i ω) ∨ SatisfiesStarStar ε (fun i ↦ X₀ i ω)} ≤
        P (consensusEvent ε X₀) ∧
      P (consensusEvent ε X₀) ≤ P {ω | (hkGraph ε (fun i ↦ X₀ i ω)).Connected} := by
  refine ⟨measure_mono fun ω hω ↦ ?_, measure_mono fun ω hω ↦ ?_⟩
  · rw [mem_consensusEvent_iff]; rcases hω with htriv | hss
    · exact isConsensus_of_isEpsTrivial hε htriv
    · exact isConsensus_of_satisfiesStarStar hε hss
  · rw [mem_consensusEvent_iff] at hω; by_contra hdisc
    exact not_isConsensus_of_not_connected_oneDim hn1 hε hdisc hω

/-- Theorem `pT2`, general bounds (`P.real`, `n ≥ 1`, `0 ≤ ε`). -/
theorem probReal_consensus_bounds_oneDim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn1 : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) {X₀ : Fin n → Ω → ℝ} :
    P.real {ω | IsEpsTrivial ε (fun i ↦ X₀ i ω) ∨ SatisfiesStarStar ε (fun i ↦ X₀ i ω)} ≤
        P.real (consensusEvent ε X₀) ∧
      P.real (consensusEvent ε X₀) ≤ P.real {ω | (hkGraph ε (fun i ↦ X₀ i ω)).Connected} :=
  ⟨ENNReal.toReal_mono (measure_ne_top P _) (prob_consensus_bounds_oneDim hn1 hε).1,
    ENNReal.toReal_mono (measure_ne_top P _) (prob_consensus_bounds_oneDim hn1 hε).2⟩

/-- Theorem `pT2`, part 1 on `EuclideanSpace ℝ (Fin 1)` (`ENNReal`). -/
theorem prob_consensus_eq_connected_of_le_four_euclideanSpace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) {ε : ℝ} (hε : 0 ≤ ε)
    {X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin 1)} :
    P (consensusEvent ε X₀) = P {ω | (hkGraph ε (fun i ↦ X₀ i ω)).Connected} := by
  congr 1; ext ω
  rw [mem_consensusEvent_iff, toLp_one_isConsensus_iff, Set.mem_ofPred_eq, toLp_one_hkGraph_eq,
    isConsensus_iff_connected_of_le_four_oneDim hn1 hn4 hε]

/-- Theorem `pT2`, part 1 on `EuclideanSpace ℝ (Fin 1)` (`P.real`). -/
theorem probReal_consensus_eq_connected_of_le_four_euclideanSpace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) {ε : ℝ} (hε : 0 ≤ ε)
    {X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin 1)} :
    P.real (consensusEvent ε X₀) = P.real {ω | (hkGraph ε (fun i ↦ X₀ i ω)).Connected} := by
  simp only [measureReal_def, prob_consensus_eq_connected_of_le_four_euclideanSpace hn1 hn4 hε]

/-- Theorem `pT2`, part 2 on `EuclideanSpace ℝ (Fin 1)` (`ENNReal`, `5 ≤ n ≤ 7`). -/
theorem prob_consensus_ge_satisfiesStar_euclideanSpace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn5 : 5 ≤ n) (hn7 : n ≤ 7) {ε : ℝ} (hε : 0 ≤ ε)
    {X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin 1)} :
    P {ω | SatisfiesStar ε (fun i ↦ X₀ i ω 0)} ≤ P (consensusEvent ε X₀) :=
  measure_mono fun ω hω ↦ (mem_consensusEvent_iff ε X₀ ω).mpr
    ((toLp_one_isConsensus_iff ε _).mpr
      (isConsensus_of_satisfiesStar_le_seven (by omega) hn7 hε hω))

/-- Theorem `pT2`, part 2 on `EuclideanSpace ℝ (Fin 1)` (`P.real`, `5 ≤ n ≤ 7`). -/
theorem probReal_consensus_ge_satisfiesStar_euclideanSpace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn5 : 5 ≤ n) (hn7 : n ≤ 7)
    {ε : ℝ} (hε : 0 ≤ ε) {X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin 1)} :
    P.real {ω | SatisfiesStar ε (fun i ↦ X₀ i ω 0)} ≤ P.real (consensusEvent ε X₀) :=
  ENNReal.toReal_mono (measure_ne_top P _)
    (prob_consensus_ge_satisfiesStar_euclideanSpace hn5 hn7 hε)

/-- Theorem `pT2`, general bounds on `EuclideanSpace ℝ (Fin 1)` (`ENNReal`, `n ≥ 1`, `0 ≤ ε`). -/
theorem prob_consensus_bounds_euclideanSpace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn1 : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) {X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin 1)} :
    P {ω | IsEpsTrivial ε (fun i ↦ X₀ i ω) ∨ SatisfiesStarStar ε (fun i ↦ X₀ i ω 0)} ≤
        P (consensusEvent ε X₀) ∧
      P (consensusEvent ε X₀) ≤ P {ω | (hkGraph ε (fun i ↦ X₀ i ω)).Connected} := by
  have hev : consensusEvent ε X₀ = consensusEvent ε (fun i ω ↦ X₀ i ω 0) :=
    Set.ext fun ω ↦ by simp only [mem_consensusEvent_iff, toLp_one_isConsensus_iff]
  have h1 : {ω | IsEpsTrivial ε (fun i ↦ X₀ i ω) ∨ SatisfiesStarStar ε (fun i ↦ X₀ i ω 0)} =
      {ω | IsEpsTrivial ε (fun i ↦ X₀ i ω 0) ∨ SatisfiesStarStar ε (fun i ↦ X₀ i ω 0)} :=
    Set.ext fun ω ↦ by simp only [Set.mem_ofPred_eq, toLp_one_isEpsTrivial_iff]
  have h2 : {ω | (hkGraph ε (fun i ↦ X₀ i ω)).Connected} =
      {ω | (hkGraph ε (fun i ↦ X₀ i ω 0)).Connected} :=
    Set.ext fun ω ↦ by simp only [Set.mem_ofPred_eq, toLp_one_hkGraph_eq]
  rw [hev, h1, h2]; exact prob_consensus_bounds_oneDim hn1 hε

/-- Theorem `pT2`, general bounds on `EuclideanSpace ℝ (Fin 1)` (`P.real`, `n ≥ 1`, `0 ≤ ε`). -/
theorem probReal_consensus_bounds_euclideanSpace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn1 : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    {X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin 1)} :
    P.real {ω | IsEpsTrivial ε (fun i ↦ X₀ i ω) ∨ SatisfiesStarStar ε (fun i ↦ X₀ i ω 0)} ≤
        P.real (consensusEvent ε X₀) ∧
      P.real (consensusEvent ε X₀) ≤ P.real {ω | (hkGraph ε (fun i ↦ X₀ i ω)).Connected} :=
  ⟨ENNReal.toReal_mono (measure_ne_top P _) (prob_consensus_bounds_euclideanSpace hn1 hε).1,
    ENNReal.toReal_mono (measure_ne_top P _) (prob_consensus_bounds_euclideanSpace hn1 hε).2⟩

end TheoremPT2

section NonVacuity

private theorem hkStep_half_eval {n : ℕ} {x : Fin n → ℝ} {i : Fin n} (S : Finset (Fin n))
    (v : ℝ) (hS : ∀ j, j ∈ S ↔ -(1 / 2) ≤ x j - x i ∧ x j - x i ≤ 1 / 2)
    (hv : (S.card : ℝ)⁻¹ * ∑ j ∈ S, x j = v) : hkStep (1 / 2) x i = v := by
  have hN : hkNeighbors (1 / 2) x i = S := by
    ext j; rw [mem_hkNeighbors_iff, Real.dist_eq, abs_le]; exact (hS j).symm
  rw [hkStep_apply, hN, smul_eq_mul, hv]

private theorem probReal_const_pos_of_star {n : ℕ} (hn5 : 5 ≤ n) (hn7 : n ≤ 7)
    {x : Fin n → ℝ} (hstar : SatisfiesStar (1 / 2) x) :
    0 < (Measure.dirac ()).real (consensusEvent (1 / 2) fun i (_ : Unit) ↦ x i) := by
  have hle := probReal_consensus_ge_satisfiesStar_oneDim (P := Measure.dirac ()) (ε := 1 / 2)
    hn5 hn7 (by norm_num) (X₀ := fun i (_ : Unit) ↦ x i)
  have huniv : {ω : Unit | SatisfiesStar (1 / 2) (fun i ↦ x i)} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ hstar
  rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one] at hle; linarith

/-- Intended-domain non-vacuity check for the Case-1 repair of `pL12` and Theorem `pT2` on
non-degenerate `[0, 1]^6` and `[0, 1]^7` profiles (scaled `pL12` counterexamples at `ε = 1 / 2`
reaching consensus via `StarOrInv6` / `StarOrInv7`). -/
theorem pT2_nonvacuity_fin_six_seven :
    let x₆ : Fin 6 → ℝ := ![0, 9 / 20, 19 / 20, 19 / 20, 19 / 20, 1]
    let x₇ : Fin 7 → ℝ := ![0, 0, 9 / 20, 19 / 20, 19 / 20, 19 / 20, 1]
    let P : Measure Unit := Measure.dirac ()
    (∀ i, x₆ i ∈ Set.Icc (0 : ℝ) 1) ∧ ¬ IsEpsTrivial (1 / 2) x₆ ∧
      SatisfiesStar (1 / 2) x₆ ∧ ¬ SatisfiesStar (1 / 2) (hkStep (1 / 2) x₆) ∧
      StarOrInv6 (1 / 2) (hkStep (1 / 2) x₆) ∧ IsConsensus (1 / 2) x₆ ∧
      (∀ i, x₇ i ∈ Set.Icc (0 : ℝ) 1) ∧ ¬ IsEpsTrivial (1 / 2) x₇ ∧
      SatisfiesStar (1 / 2) x₇ ∧ ¬ SatisfiesStar (1 / 2) (hkStep (1 / 2) x₇) ∧
      StarOrInv7 (1 / 2) (hkStep (1 / 2) x₇) ∧ IsConsensus (1 / 2) x₇ ∧
      0 < P.real (consensusEvent (1 / 2) fun i (_ : Unit) ↦ x₆ i) ∧
      0 < P.real (consensusEvent (1 / 2) fun i (_ : Unit) ↦ x₇ i) := by
  intro x₆ x₇ P
  have hx6_box : ∀ i, x₆ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> simp [x₆] <;> norm_num
  have hx7_box : ∀ i, x₇ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> simp [x₇] <;> norm_num
  have hx6_ntriv : ¬ IsEpsTrivial (1 / 2) x₆ := fun h ↦ by
    have hd := (isEpsTrivial_iff (1 / 2) x₆).mp h 0 5
    simp [x₆, Real.dist_eq] at hd; norm_num at hd
  have hx7_ntriv : ¬ IsEpsTrivial (1 / 2) x₇ := fun h ↦ by
    have hd := (isEpsTrivial_iff (1 / 2) x₇).mp h 0 6
    simp [x₇, Real.dist_eq] at hd; norm_num at hd
  have hx6_mono : Monotone x₆ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [x₆] at * <;> norm_num
  have hx7_mono : Monotone x₇ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [x₇] at * <;> norm_num
  have hx6_star : SatisfiesStar (1 / 2) x₆ :=
    satisfiesStar_fin6_of_mono hx6_mono (by simp [x₆]; norm_num) (by simp [x₆]; norm_num)
  have hx7_star : SatisfiesStar (1 / 2) x₇ :=
    satisfiesStar_fin7_of_mono hx7_mono (by simp [x₇]; norm_num) (by simp [x₇]; norm_num)
  have hx6_step_nstar : ¬ SatisfiesStar (1 / 2) (hkStep (1 / 2) x₆) := by
    have h0 : hkStep (1 / 2) x₆ 0 = 9 / 40 := hkStep_half_eval {0, 1} _
      (fun j ↦ by fin_cases j <;> simp [Fin.ext_iff, x₆] <;> norm_num) (by simp [x₆]; norm_num)
    have h1 : hkStep (1 / 2) x₆ 1 = 33 / 50 := hkStep_half_eval {0, 1, 2, 3, 4} _
      (fun j ↦ by fin_cases j <;> simp [Fin.ext_iff, x₆] <;> norm_num) (by simp [x₆]; norm_num)
    have h4 : hkStep (1 / 2) x₆ 4 = 43 / 50 := hkStep_half_eval {1, 2, 3, 4, 5} _
      (fun j ↦ by fin_cases j <;> simp [Fin.ext_iff, x₆] <;> norm_num) (by simp [x₆]; norm_num)
    have h5 : hkStep (1 / 2) x₆ 5 = 77 / 80 := hkStep_half_eval {2, 3, 4, 5} _
      (fun j ↦ by fin_cases j <;> simp [Fin.ext_iff, x₆] <;> norm_num) (by simp [x₆]; norm_num)
    rw [satisfiesStar_iff]; rintro ⟨_, -, hsum⟩
    simp only [orderStatistic_eq_of_monotone (monotone_hkStep_of_monotone (1 / 2) hx6_mono),
      starLeftIdx_eq, starRightIdx_eq] at hsum
    change (hkStep (1 / 2) x₆ 5 - hkStep (1 / 2) x₆ 4) +
        (hkStep (1 / 2) x₆ 1 - hkStep (1 / 2) x₆ 0) ≤ 1 / 2 at hsum
    rw [h0, h1, h4, h5] at hsum; norm_num at hsum
  have hx7_step_nstar : ¬ SatisfiesStar (1 / 2) (hkStep (1 / 2) x₇) := by
    have h0 : hkStep (1 / 2) x₇ 0 = 3 / 20 := hkStep_half_eval {0, 1, 2} _
      (fun j ↦ by fin_cases j <;> simp [Fin.ext_iff, x₇] <;> norm_num) (by simp [x₇]; norm_num)
    have h2 : hkStep (1 / 2) x₇ 2 = 11 / 20 := hkStep_half_eval {0, 1, 2, 3, 4, 5} _
      (fun j ↦ by fin_cases j <;> simp [Fin.ext_iff, x₇] <;> norm_num) (by simp [x₇]; norm_num)
    have h4 : hkStep (1 / 2) x₇ 4 = 43 / 50 := hkStep_half_eval {2, 3, 4, 5, 6} _
      (fun j ↦ by fin_cases j <;> simp [Fin.ext_iff, x₇] <;> norm_num) (by simp [x₇]; norm_num)
    have h6 : hkStep (1 / 2) x₇ 6 = 77 / 80 := hkStep_half_eval {3, 4, 5, 6} _
      (fun j ↦ by fin_cases j <;> simp [Fin.ext_iff, x₇] <;> norm_num) (by simp [x₇]; norm_num)
    rw [satisfiesStar_iff]; rintro ⟨_, -, hsum⟩
    simp only [orderStatistic_eq_of_monotone (monotone_hkStep_of_monotone (1 / 2) hx7_mono),
      starLeftIdx_eq, starRightIdx_eq] at hsum
    change (hkStep (1 / 2) x₇ 6 - hkStep (1 / 2) x₇ 4) +
        (hkStep (1 / 2) x₇ 2 - hkStep (1 / 2) x₇ 0) ≤ 1 / 2 at hsum
    rw [h0, h2, h4, h6] at hsum; norm_num at hsum
  exact ⟨hx6_box, hx6_ntriv, hx6_star, hx6_step_nstar,
    starOrInv6_hkStep (by norm_num) ((starOrInv6_iff _ _).mpr (Or.inl hx6_star)),
    isConsensus_of_satisfiesStar_fin_six (by norm_num) hx6_star,
    hx7_box, hx7_ntriv, hx7_star, hx7_step_nstar,
    starOrInv7_hkStep ((starOrInv7_iff _ _).mpr (Or.inl hx7_star)),
    isConsensus_of_satisfiesStar_fin_seven hx7_star,
    probReal_const_pos_of_star (by omega) (by omega) hx6_star,
    probReal_const_pos_of_star (by omega) (by omega) hx7_star⟩

end NonVacuity

end Papers.arxiv_2103_02756
