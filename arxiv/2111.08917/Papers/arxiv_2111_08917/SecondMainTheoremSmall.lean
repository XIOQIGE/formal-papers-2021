module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ta Thi Hoai An, Nguyen Viet Phuong,
   "Non-Archimedean second main theorem sharing small functions", arXiv:2111.08917,
   https://arxiv.org/abs/2111.08917. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08917.DeterminantAuxiliary
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Section 3: Non-Archimedean Second Main Theorem for Small Functions

This module completes Section 3 of `main.tex` (`\ref{lm1}` and
`\ref{th1}`):

* `lemma1` (`\ref{lm1}`, lines 161–274): For any nonconstant meromorphic function `f` over an
  algebraically closed complete ultrametric normed field `K` of characteristic zero and `5` distinct
  small functions `a : Fin 5 → WithTop (MeromorphicFun K)` with respect to `f`,
  `2 * T(r, f) ≤ ∑ i : Fin 5, \overline{N}(r, 1/(f - a i)) + S(r, f)`.
* `theorem1` (`\ref{th1}`, lines 92–94 and 276–285): For `q ≥ 5` distinct small functions
  `a : Fin q → WithTop (MeromorphicFun K)` with respect to `f`,
  `(2 * q / 5) * T(r, f) ≤ ∑ i : Fin q, \overline{N}(r, 1/(f - a i)) + S(r, f)`.

## Source correspondence

* `main.tex`:
  - Section 3, Lemma `\ref{lm1}` (lines 161–274): `lemma1` (with `[CharZero K]`; see
    `README.md#formalization-notes`).
  - Section 1 & 3, Theorem `\ref{th1}` (lines 92–94, 276–285): `theorem1` (with `[CharZero K]`).
-/

public section

namespace Papers.arxiv_2111_08917

open Filter PaperLib.NonarchimedeanNevanlinna Real Set
open scoped Topology Asymptotics

section NormalizedBounds

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

/-- Bundle of smallness hypotheses for the three 2×2 minors of `smtDet`. -/
private lemma smtMinors_isSmallFun [CharZero K] {f a₄ a₅ : MeromorphicFun K} (hf : ¬ f.IsConst)
    (h4s : IsSmallFun f (a₄ : WithTop (MeromorphicFun K)))
    (h5s : IsSmallFun f (a₅ : WithTop (MeromorphicFun K))) :
    IsSmallFun f (smtMinor₁ a₄ a₅ : WithTop (MeromorphicFun K)) ∧
      IsSmallFun f (smtMinor₂ a₄ a₅ : WithTop (MeromorphicFun K)) ∧
      IsSmallFun f (smtMinor₃ a₄ a₅ : WithTop (MeromorphicFun K)) :=
  ⟨smtMinor₁_isSmallFun hf h4s h5s, smtMinor₂_isSmallFun hf h4s h5s,
    smtMinor₃_isSmallFun h4s h5s⟩

/-- Proximity upper bound for the normalized configuration `(⊤, 0, 1, a₄, a₅)`:
`m(r, 1/f) + m(r, 1/(f-1)) + m(r, 1/(f-a₄)) + m(r, 1/(f-a₅)) ≤ m(r, 1/H) + S(r, f)`. -/
private theorem normalized_proximity_bound [CharZero K] {f a₄ a₅ : MeromorphicFun K}
    (hf : ¬ f.IsConst)
    (h4s : IsSmallFun f (a₄ : WithTop (MeromorphicFun K)))
    (h5s : IsSmallFun f (a₅ : WithTop (MeromorphicFun K)))
    (h40 : a₄ ≠ 0) (h41 : a₄ ≠ 1) (h50 : a₅ ≠ 0) (h51 : a₅ ≠ 1) (h45 : a₄ ≠ a₅)
    (hH : smtDet f a₄ a₅ ≠ 0) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ᶠ r in atTop,
      proximity f⁻¹ r + proximity (f - 1)⁻¹ r +
          proximity (f - a₄)⁻¹ r + proximity (f - a₅)⁻¹ r ≤
        proximity (smtDet f a₄ a₅)⁻¹ r + S r := by
  have h41' : a₄ - 1 ≠ 0 := sub_ne_zero.mpr h41
  have h51' : a₅ - 1 ≠ 0 := sub_ne_zero.mpr h51
  have h45' : a₄ - a₅ ≠ 0 := sub_ne_zero.mpr h45
  let targets : Fin 4 → MeromorphicFun K
    | 0 => 0
    | 1 => 1
    | 2 => a₄
    | 3 => a₅
  have htargets_sm : ∀ i : Fin 4, IsSmallFun f (targets i : WithTop (MeromorphicFun K)) := by
    intro i; fin_cases i
    · simp [targets]
    · exact isSmallFun_one hf
    · exact h4s
    · exact h5s
  have hft_ne : ∀ i : Fin 4, f - targets i ≠ 0 := fun i h0 ↦
    not_isSmallFun_self hf ((sub_eq_zero.mp h0) ▸ htargets_sm i)
  obtain ⟨hM1_sm, hM2_sm, hM3_sm⟩ := smtMinors_isSmallFun hf h4s h5s
  let sep : Fin 5 → MeromorphicFun K
    | 0 => a₄
    | 1 => a₅
    | 2 => a₄ - 1
    | 3 => a₅ - 1
    | 4 => a₄ - a₅
  have hsep_ne : ∀ k : Fin 5, sep k ≠ 0 := by
    intro k; fin_cases k <;> simp [sep, h40, h50, h41', h51', h45']
  have hsep_sm : ∀ k : Fin 5, IsSmallFun f (((sep k)⁻¹ : MeromorphicFun K) :
      WithTop (MeromorphicFun K)) := by
    intro k; fin_cases k
    · exact h4s.inv hf
    · exact h5s.inv hf
    · exact (h4s.sub (isSmallFun_one hf)).inv hf
    · exact (h5s.sub (isSmallFun_one hf)).inv hf
    · exact (h4s.sub h5s).inv hf
  let δ : ℝ → ℝ := fun r ↦ min 1 (Finset.univ.inf' Finset.univ_nonempty fun k : Fin 5 ↦
    gaussNorm (sep k) r)
  have hδ_pos : ∀ {r : ℝ}, 0 < r → 0 < δ r := fun {r} hr ↦ by
    refine lt_min zero_lt_one ?_
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k : Fin 5 ↦ gaussNorm (sep k) r)
    rw [hk]
    exact gaussNorm_pos (hsep_ne k) hr
  have hδ_le_one : ∀ r : ℝ, δ r ≤ 1 := fun r ↦ min_le_left _ _
  have hδ_le_diff : ∀ {r : ℝ}, 0 < r → ∀ (i j : Fin 4), i ≠ j →
      δ r ≤ gaussNorm (targets i - targets j) r := by
    intro r hr i j hij
    have hle : ∀ k : Fin 5, δ r ≤ gaussNorm (sep k) r := fun k ↦
      (min_le_right _ _).trans
        (Finset.inf'_le (f := fun k : Fin 5 ↦ gaussNorm (sep k) r) (Finset.mem_univ k))
    fin_cases i <;> fin_cases j <;> simp only [targets, ne_eq, not_true_eq_false] at hij ⊢
    · simpa [gaussNorm_one hr] using hδ_le_one r
    · simpa [sep] using hle 0
    · simpa [sep] using hle 1
    · simpa [gaussNorm_one hr] using hδ_le_one r
    · rw [show (1 : MeromorphicFun K) - a₄ = -(a₄ - 1) by ring, gaussNorm_neg]
      exact hle 2
    · rw [show (1 : MeromorphicFun K) - a₅ = -(a₅ - 1) by ring, gaussNorm_neg]
      exact hle 3
    · simpa [sep] using hle 0
    · simpa [sep] using hle 2
    · simpa [sep] using hle 4
    · simpa [sep] using hle 1
    · simpa [sep] using hle 3
    · rw [show a₅ - a₄ = -(a₄ - a₅) by ring, gaussNorm_neg]
      exact hle 4
  have hlog_inv_δ : ∀ {r : ℝ}, 0 < r →
      Real.posLog (δ r)⁻¹ ≤ ∑ k : Fin 5, proximity (sep k)⁻¹ r := by
    intro r hr
    by_cases h1 : (1 : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty fun k : Fin 5 ↦
        gaussNorm (sep k) r
    · have hδ1 : δ r = 1 := min_eq_left h1
      rw [hδ1, inv_one, Real.posLog_one]
      exact Finset.sum_nonneg fun k _ ↦ proximity_nonneg _ r
    · push Not at h1
      have hδ_inf : δ r = Finset.univ.inf' Finset.univ_nonempty fun k : Fin 5 ↦
          gaussNorm (sep k) r := min_eq_right h1.le
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun k : Fin 5 ↦ gaussNorm (sep k) r)
      have hδ_eq : δ r = gaussNorm (sep k₀) r := hδ_inf.trans hk₀
      calc Real.posLog (δ r)⁻¹
          = Real.posLog (gaussNorm (sep k₀) r)⁻¹ := by rw [hδ_eq]
        _ = proximity (sep k₀)⁻¹ r := by rw [proximity_def, gaussNorm_inv _ hr]
        _ ≤ ∑ k : Fin 5, proximity (sep k)⁻¹ r :=
            Finset.single_le_sum (f := fun k : Fin 5 ↦ proximity (sep k)⁻¹ r)
              (fun k _ ↦ proximity_nonneg _ r) (Finset.mem_univ k₀)
  let S_sep : ℝ → ℝ := fun r ↦ ∑ k : Fin 5, proximity (sep k)⁻¹ r
  let S_row : ℝ → ℝ := fun r ↦
    (∑ i : Fin 4, (proximity (targets i) r + proximity (deriv (targets i)) r +
      proximity (2 * targets i - 1) r)) +
    proximity (smtMinor₁ a₄ a₅) r + proximity (smtMinor₂ a₄ a₅) r + proximity (smtMinor₃ a₄ a₅) r
  have hS_sep : IsSmallError f S_sep :=
    IsSmallError.sum Finset.univ _ fun k _ ↦ (hsep_sm k).proximity
  have hS_row : IsSmallError f S_row := by
    have hsum : IsSmallError f (fun r ↦ ∑ i : Fin 4,
        (proximity (targets i) r + proximity (deriv (targets i)) r +
          proximity (2 * targets i - 1) r)) := by
      refine IsSmallError.sum Finset.univ _ fun i _ ↦ ?_
      have h2t : IsSmallFun f (((2 : MeromorphicFun K) * targets i - 1 : MeromorphicFun K) :
          WithTop (MeromorphicFun K)) := by
        have h2 : (2 : MeromorphicFun K) = algebraMap K (MeromorphicFun K) 2 :=
          (map_ofNat (algebraMap K (MeromorphicFun K)) 2).symm
        rw [h2]
        exact ((isSmallFun_algebraMap hf 2).mul (htargets_sm i)).sub (isSmallFun_one hf)
      exact ((htargets_sm i).proximity.add (htargets_sm i).deriv.proximity).add h2t.proximity
    exact ((hsum.add hM1_sm.proximity).add hM2_sm.proximity).add hM3_sm.proximity
  refine ⟨fun r ↦ 4 * S_sep r + S_row r, (hS_sep.const_mul 4).add hS_row, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hSsep_nn : 0 ≤ S_sep r := Finset.sum_nonneg fun k _ ↦ proximity_nonneg _ r
  have hSrow_nn : 0 ≤ S_row r := by
    refine add_nonneg (add_nonneg (add_nonneg ?_ (proximity_nonneg _ r))
      (proximity_nonneg _ r)) (proximity_nonneg _ r)
    exact Finset.sum_nonneg fun i _ ↦
      add_nonneg (add_nonneg (proximity_nonneg _ r) (proximity_nonneg _ r)) (proximity_nonneg _ r)
  have hprox_ge_δ : ∀ j : Fin 4, δ r ≤ gaussNorm (f - targets j) r →
      proximity (f - targets j)⁻¹ r ≤ S_sep r := by
    intro j hj
    rw [proximity_def, gaussNorm_inv _ hrpos]
    have hinv_le : (gaussNorm (f - targets j) r)⁻¹ ≤ (δ r)⁻¹ := inv_anti₀ (hδ_pos hrpos) hj
    have hnn : 0 ≤ (gaussNorm (f - targets j) r)⁻¹ := inv_nonneg.mpr (gaussNorm_nonneg _ r)
    exact (Real.posLog_le_posLog (by linarith) hinv_le).trans (hlog_inv_δ hrpos)
  have hsum4 : proximity f⁻¹ r + proximity (f - 1)⁻¹ r +
      proximity (f - a₄)⁻¹ r + proximity (f - a₅)⁻¹ r =
      ∑ j : Fin 4, proximity (f - targets j)⁻¹ r := by
    simp [Fin.sum_univ_four, targets]
  rw [hsum4]
  by_cases hex : ∃ i₀ : Fin 4, gaussNorm (f - targets i₀) r < δ r
  · obtain ⟨i₀, hi₀⟩ := hex
    have hother : ∀ j : Fin 4, j ≠ i₀ → δ r ≤ gaussNorm (f - targets j) r := by
      intro j hj
      have hdist := hδ_le_diff hrpos j i₀ hj
      have heq : targets j - targets i₀ = (f - targets i₀) - (f - targets j) := by ring
      have htri := gaussNorm_sub_le (f - targets i₀) (f - targets j) hrpos
      rw [← heq] at htri
      rcases le_max_iff.mp (hdist.trans htri) with h | h
      · exact absurd (h.trans_lt hi₀) (lt_irrefl _)
      · exact h
    have hH_div : proximity (smtDet f a₄ a₅ / (f - targets i₀)) r ≤ S_row r := by
      have hi₀_mem : targets i₀ = 0 ∨ targets i₀ = 1 ∨ targets i₀ = a₄ ∨ targets i₀ = a₅ := by
        fin_cases i₀ <;> simp [targets]
      have hfi0 : f - targets i₀ ≠ 0 := hft_ne i₀
      have hrow := smtDet_row_reduce f a₄ a₅ (targets i₀) hi₀_mem
      have hdiv_eq : smtDet f a₄ a₅ / (f - targets i₀) =
          (((f - targets i₀) * (deriv (f - targets i₀) / (f - targets i₀)) +
            deriv (targets i₀) +
            targets i₀ * (deriv (f - targets i₀) / (f - targets i₀))) * smtMinor₁ a₄ a₅) -
          ((deriv (f - targets i₀) / (f - targets i₀)) * smtMinor₂ a₄ a₅) +
          (((f - targets i₀) + (2 * targets i₀ - 1)) * smtMinor₃ a₄ a₅) := by
        rw [hrow, deriv_sub]
        field_simp
      have hld0 : proximity (deriv (f - targets i₀) / (f - targets i₀)) r = 0 :=
        proximity_deriv_div_self_eq_zero (f - targets i₀) hr
      have hfi_prox0 : proximity (f - targets i₀) r = 0 := by
        rw [proximity_def, Real.posLog_eq_zero_iff, abs_of_nonneg (gaussNorm_nonneg _ r)]
        exact hi₀.le.trans (hδ_le_one r)
      have hT1 : proximity (((f - targets i₀) * (deriv (f - targets i₀) / (f - targets i₀)) +
            deriv (targets i₀) +
            targets i₀ * (deriv (f - targets i₀) / (f - targets i₀))) * smtMinor₁ a₄ a₅) r ≤
          proximity (targets i₀) r + proximity (deriv (targets i₀)) r +
            proximity (smtMinor₁ a₄ a₅) r := by
        have hp1 := proximity_mul_le
          ((f - targets i₀) * (deriv (f - targets i₀) / (f - targets i₀)) +
            deriv (targets i₀) + targets i₀ * (deriv (f - targets i₀) / (f - targets i₀)))
          (smtMinor₁ a₄ a₅) hrpos
        have hp2 := proximity_add_le_max
          ((f - targets i₀) * (deriv (f - targets i₀) / (f - targets i₀)) + deriv (targets i₀))
          (targets i₀ * (deriv (f - targets i₀) / (f - targets i₀))) hrpos
        have hp3 := proximity_add_le_max
          ((f - targets i₀) * (deriv (f - targets i₀) / (f - targets i₀)))
          (deriv (targets i₀)) hrpos
        have hp4 : proximity ((f - targets i₀) *
            (deriv (f - targets i₀) / (f - targets i₀))) r ≤ 0 := by
          have := proximity_mul_le (f - targets i₀)
            (deriv (f - targets i₀) / (f - targets i₀)) hrpos
          linarith
        have hp5 : proximity (targets i₀ *
            (deriv (f - targets i₀) / (f - targets i₀))) r ≤ proximity (targets i₀) r := by
          have := proximity_mul_le (targets i₀)
            (deriv (f - targets i₀) / (f - targets i₀)) hrpos
          linarith
        have hnn_a := proximity_nonneg (targets i₀) r
        have hnn_da := proximity_nonneg (deriv (targets i₀)) r
        have hmax1 : max (proximity ((f - targets i₀) *
              (deriv (f - targets i₀) / (f - targets i₀))) r)
            (proximity (deriv (targets i₀)) r) ≤ proximity (deriv (targets i₀)) r :=
          max_le (by linarith) le_rfl
        have hmax2 : max (proximity ((f - targets i₀) *
              (deriv (f - targets i₀) / (f - targets i₀)) + deriv (targets i₀)) r)
            (proximity (targets i₀ * (deriv (f - targets i₀) / (f - targets i₀))) r) ≤
            proximity (targets i₀) r + proximity (deriv (targets i₀)) r :=
          max_le (by linarith) (by linarith)
        linarith
      have hT2 : proximity ((deriv (f - targets i₀) / (f - targets i₀)) * smtMinor₂ a₄ a₅) r ≤
          proximity (smtMinor₂ a₄ a₅) r := by
        have := proximity_mul_le (deriv (f - targets i₀) / (f - targets i₀))
          (smtMinor₂ a₄ a₅) hrpos
        linarith
      have hT3 : proximity (((f - targets i₀) + (2 * targets i₀ - 1)) * smtMinor₃ a₄ a₅) r ≤
          proximity (2 * targets i₀ - 1) r + proximity (smtMinor₃ a₄ a₅) r := by
        have hp1 := proximity_mul_le ((f - targets i₀) + (2 * targets i₀ - 1))
          (smtMinor₃ a₄ a₅) hrpos
        have hp2 := proximity_add_le_max (f - targets i₀) (2 * targets i₀ - 1) hrpos
        have hmax : max (proximity (f - targets i₀) r) (proximity (2 * targets i₀ - 1) r) ≤
            proximity (2 * targets i₀ - 1) r :=
          max_le (by linarith [proximity_nonneg (2 * targets i₀ - 1) r]) le_rfl
        linarith
      rw [hdiv_eq]
      have hadd := proximity_add_le
        (((f - targets i₀) * (deriv (f - targets i₀) / (f - targets i₀)) +
            deriv (targets i₀) + targets i₀ * (deriv (f - targets i₀) / (f - targets i₀))) *
          smtMinor₁ a₄ a₅ - (deriv (f - targets i₀) / (f - targets i₀)) * smtMinor₂ a₄ a₅)
        (((f - targets i₀) + (2 * targets i₀ - 1)) * smtMinor₃ a₄ a₅) hrpos
      have hsub := proximity_sub_le
        (((f - targets i₀) * (deriv (f - targets i₀) / (f - targets i₀)) +
            deriv (targets i₀) + targets i₀ * (deriv (f - targets i₀) / (f - targets i₀))) *
          smtMinor₁ a₄ a₅)
        ((deriv (f - targets i₀) / (f - targets i₀)) * smtMinor₂ a₄ a₅) hrpos
      have hsingle : proximity (targets i₀) r + proximity (deriv (targets i₀)) r +
          proximity (2 * targets i₀ - 1) r ≤
          ∑ i : Fin 4, (proximity (targets i) r + proximity (deriv (targets i)) r +
            proximity (2 * targets i - 1) r) :=
        Finset.single_le_sum
          (f := fun i : Fin 4 ↦
            proximity (targets i) r + proximity (deriv (targets i)) r +
              proximity (2 * targets i - 1) r)
          (fun i _ ↦ add_nonneg
            (add_nonneg (proximity_nonneg _ r) (proximity_nonneg _ r)) (proximity_nonneg _ r))
          (Finset.mem_univ i₀)
      dsimp only [S_row]
      linarith
    have hi₀_bound : proximity (f - targets i₀)⁻¹ r ≤
        proximity (smtDet f a₄ a₅)⁻¹ r + S_row r := by
      have hfac : (f - targets i₀)⁻¹ =
          (smtDet f a₄ a₅ / (f - targets i₀)) * (smtDet f a₄ a₅)⁻¹ := by
        field_simp
      rw [hfac]
      have := proximity_mul_le (smtDet f a₄ a₅ / (f - targets i₀)) (smtDet f a₄ a₅)⁻¹ hrpos
      linarith
    have hsplit : (∑ j : Fin 4, proximity (f - targets j)⁻¹ r) =
        proximity (f - targets i₀)⁻¹ r +
          ∑ j ∈ Finset.univ.erase i₀, proximity (f - targets j)⁻¹ r :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    have hrest : (∑ j ∈ Finset.univ.erase i₀, proximity (f - targets j)⁻¹ r) ≤ 4 * S_sep r := by
      calc (∑ j ∈ Finset.univ.erase i₀, proximity (f - targets j)⁻¹ r)
          ≤ ∑ _ ∈ Finset.univ.erase i₀, S_sep r :=
            Finset.sum_le_sum fun j hj ↦ hprox_ge_δ j (hother j (Finset.ne_of_mem_erase hj))
        _ = ((Finset.univ.erase i₀).card : ℝ) * S_sep r := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * S_sep r := by
            gcongr
            have hcard : (Finset.univ.erase i₀).card ≤ 4 :=
              (Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp)
            exact_mod_cast hcard
    rw [hsplit]
    linarith
  · push Not at hex
    have hsum_all : (∑ j : Fin 4, proximity (f - targets j)⁻¹ r) ≤ 4 * S_sep r := by
      calc (∑ j : Fin 4, proximity (f - targets j)⁻¹ r)
          ≤ ∑ _ : Fin 4, S_sep r := Finset.sum_le_sum fun j _ ↦ hprox_ge_δ j (hex j)
        _ = 4 * S_sep r := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    linarith [proximity_nonneg (smtDet f a₄ a₅)⁻¹ r]

/-- Pointwise zero-order cancellation for the normalized configuration:
`∑_{i=2}^5 (N(r, 1/(f - a_i)) - \overline{N}(r, 1/(f - a_i))) ≤ N(r, 1/H) + S(r, f)`. -/
private theorem normalized_zero_cancellation [CharZero K] {f a₄ a₅ : MeromorphicFun K}
    (hf : ¬ f.IsConst)
    (h4s : IsSmallFun f (a₄ : WithTop (MeromorphicFun K)))
    (h5s : IsSmallFun f (a₅ : WithTop (MeromorphicFun K)))
    (h40 : a₄ ≠ 0) (h41 : a₄ ≠ 1) (h50 : a₅ ≠ 0) (h51 : a₅ ≠ 1) (h45 : a₄ ≠ a₅)
    (hH : smtDet f a₄ a₅ ≠ 0) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ᶠ r in atTop,
      valence f⁻¹ r + valence (f - 1)⁻¹ r + valence (f - a₄)⁻¹ r + valence (f - a₅)⁻¹ r -
        (reducedValence f⁻¹ r + reducedValence (f - 1)⁻¹ r +
          reducedValence (f - a₄)⁻¹ r + reducedValence (f - a₅)⁻¹ r) ≤
      valence (smtDet f a₄ a₅)⁻¹ r + S r := by
  have h41' : a₄ - 1 ≠ 0 := sub_ne_zero.mpr h41
  have h51' : a₅ - 1 ≠ 0 := sub_ne_zero.mpr h51
  have h45' : a₄ - a₅ ≠ 0 := sub_ne_zero.mpr h45
  let targets : Fin 4 → MeromorphicFun K
    | 0 => 0
    | 1 => 1
    | 2 => a₄
    | 3 => a₅
  have htargets_sm : ∀ i : Fin 4, IsSmallFun f (targets i : WithTop (MeromorphicFun K)) := by
    intro i; fin_cases i
    · simp [targets]
    · exact isSmallFun_one hf
    · exact h4s
    · exact h5s
  have hft_ne : ∀ i : Fin 4, f - targets i ≠ 0 := fun i h0 ↦
    not_isSmallFun_self hf ((sub_eq_zero.mp h0) ▸ htargets_sm i)
  let sep : Fin 5 → MeromorphicFun K
    | 0 => a₄
    | 1 => a₅
    | 2 => a₄ - 1
    | 3 => a₅ - 1
    | 4 => a₄ - a₅
  have hsep_sm : ∀ k : Fin 5, IsSmallFun f (((sep k)⁻¹ : MeromorphicFun K) :
      WithTop (MeromorphicFun K)) := by
    intro k; fin_cases k
    · exact h4s.inv hf
    · exact h5s.inv hf
    · exact (h4s.sub (isSmallFun_one hf)).inv hf
    · exact (h5s.sub (isSmallFun_one hf)).inv hf
    · exact (h4s.sub h5s).inv hf
  obtain ⟨hM1_sm, hM2_sm, hM3_sm⟩ := smtMinors_isSmallFun hf h4s h5s
  let errF : Fin 12 → MeromorphicFun K
    | 0 => (sep 0)⁻¹
    | 1 => (sep 1)⁻¹
    | 2 => (sep 2)⁻¹
    | 3 => (sep 3)⁻¹
    | 4 => (sep 4)⁻¹
    | 5 => a₄
    | 6 => a₅
    | 7 => deriv a₄
    | 8 => deriv a₅
    | 9 => smtMinor₁ a₄ a₅
    | 10 => smtMinor₂ a₄ a₅
    | 11 => smtMinor₃ a₄ a₅
  have hdiv_ge_of_terms : ∀ {x y : MeromorphicFun K} {m : ℤ} {z : K},
      (x ≠ 0 → m ≤ divOrder x z) → (y ≠ 0 → m ≤ divOrder y z) →
      (x + y ≠ 0 → m ≤ divOrder (x + y) z) := by
    intro x y m z hx hy hxy
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [zero_add] at hxy ⊢; exact hy hxy
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [add_zero] at hxy ⊢; exact hx hxy
    exact (le_min (hx hx0) (hy hy0)).trans (divOrder_add_ge hx0 hy0 hxy z)
  have hdiv_sub_ge_of_terms : ∀ {x y : MeromorphicFun K} {m : ℤ} {z : K},
      (x ≠ 0 → m ≤ divOrder x z) → (y ≠ 0 → m ≤ divOrder y z) →
      (x - y ≠ 0 → m ≤ divOrder (x - y) z) := by
    intro x y m z hx hy hxy
    rw [sub_eq_add_neg] at hxy ⊢
    exact hdiv_ge_of_terms hx (fun hy0 ↦ by rw [divOrder_neg]; exact hy (neg_ne_zero.mp hy0)) hxy
  have hsingle_bound : ∀ (i : Fin 4) (z : K),
      (zeroOrder (f - targets i) z : ℤ) - 1 ≤
        (zeroOrder (smtDet f a₄ a₅) z : ℤ) +
          (poleOrder a₄ z : ℤ) + (poleOrder a₅ z : ℤ) +
          (poleOrder (deriv a₄) z : ℤ) + (poleOrder (deriv a₅) z : ℤ) +
          (poleOrder (smtMinor₁ a₄ a₅) z : ℤ) + (poleOrder (smtMinor₂ a₄ a₅) z : ℤ) +
          (poleOrder (smtMinor₃ a₄ a₅) z : ℤ) := by
    intro i z
    set s : ℕ := zeroOrder (f - targets i) z
    by_cases hs : s < 2
    · omega
    push Not at hs
    have hs_pos : 0 < s := by omega
    have hft0 : f - targets i ≠ 0 := hft_ne i
    have hdiv_ft : divOrder (f - targets i) z = (s : ℤ) := by
      have hp0 : poleOrder (f - targets i) z = 0 :=
        (zeroOrder_eq_zero_or_poleOrder_eq_zero _ z).resolve_left hs_pos.ne'
      rw [divOrder_eq_zeroOrder_sub_poleOrder, hp0, Nat.cast_zero, sub_zero]
    have hd_ft : deriv (f - targets i) ≠ 0 := by
      intro hd0
      have h0 := (zeroOrder_deriv_of_pos hs_pos).1
      rw [hd0, zeroOrder_zero] at h0
      omega
    have hdiv_dft : divOrder (deriv (f - targets i)) z = (s : ℤ) - 1 := by
      rw [divOrder_deriv_of_ne_zero hft0 (by omega), hdiv_ft]
    have hpa : (poleOrder (targets i) z : ℤ) ≤ (poleOrder a₄ z : ℤ) + (poleOrder a₅ z : ℤ) := by
      fin_cases i <;> simp [targets] <;> omega
    have hpda : (poleOrder (deriv (targets i)) z : ℤ) ≤
        (poleOrder (deriv a₄) z : ℤ) + (poleOrder (deriv a₅) z : ℤ) := by
      fin_cases i <;> simp [targets] <;> omega
    have hp2a : (poleOrder (2 * targets i - 1) z : ℤ) ≤
        (poleOrder a₄ z : ℤ) + (poleOrder a₅ z : ℤ) := by
      have h1 : poleOrder (2 * targets i - 1) z ≤ max (poleOrder (2 * targets i) z) 0 := by
        simpa [poleOrder_one] using poleOrder_sub_le_max (2 * targets i) 1 z
      have h2 : poleOrder (2 * targets i) z ≤ poleOrder (targets i) z := by
        have h2' : (2 : MeromorphicFun K) = algebraMap K (MeromorphicFun K) 2 := by
          rw [map_ofNat]
        rw [h2']
        simpa [poleOrder_algebraMap] using poleOrder_mul_le (algebraMap K _ 2) (targets i) z
      have h3 : poleOrder (2 * targets i - 1) z ≤ poleOrder (targets i) z := by omega
      exact (Nat.cast_le.mpr h3).trans hpa
    set P : ℤ := (poleOrder a₄ z : ℤ) + (poleOrder a₅ z : ℤ) +
        (poleOrder (deriv a₄) z : ℤ) + (poleOrder (deriv a₅) z : ℤ) +
        (poleOrder (smtMinor₁ a₄ a₅) z : ℤ) + (poleOrder (smtMinor₂ a₄ a₅) z : ℤ) +
        (poleOrder (smtMinor₃ a₄ a₅) z : ℤ)
    have hm : (s : ℤ) - 1 - P ≤ divOrder (smtDet f a₄ a₅) z := by
      have hi_mem : targets i = 0 ∨ targets i = 1 ∨ targets i = a₄ ∨ targets i = a₅ := by
        fin_cases i <;> simp [targets]
      rw [smtDet_row_reduce f a₄ a₅ (targets i) hi_mem, ← deriv_sub] at hH ⊢
      refine hdiv_ge_of_terms (hdiv_sub_ge_of_terms ?_ ?_) ?_ hH
      · intro h1
        have hM1_ne : smtMinor₁ a₄ a₅ ≠ 0 := (mul_ne_zero_iff.mp h1).2
        have hg_ne : (f - targets i) * deriv (f - targets i) + deriv (targets i) * (f - targets i) +
            targets i * deriv (f - targets i) ≠ 0 := (mul_ne_zero_iff.mp h1).1
        rw [divOrder_mul hg_ne hM1_ne z]
        have hM1_ge : -(poleOrder (smtMinor₁ a₄ a₅) z : ℤ) ≤ divOrder (smtMinor₁ a₄ a₅) z :=
          neg_poleOrder_le_divOrder _ z
        have hg_ge : (s : ℤ) - 1 - ((poleOrder a₄ z : ℤ) + (poleOrder a₅ z : ℤ) +
            (poleOrder (deriv a₄) z : ℤ) + (poleOrder (deriv a₅) z : ℤ)) ≤
            divOrder ((f - targets i) * deriv (f - targets i) +
              deriv (targets i) * (f - targets i) +
              targets i * deriv (f - targets i)) z := by
          refine hdiv_ge_of_terms (hdiv_ge_of_terms ?_ ?_) ?_ hg_ne
          · intro _
            rw [divOrder_mul hft0 hd_ft z, hdiv_ft, hdiv_dft]; omega
          · intro h0
            have hda0 : deriv (targets i) ≠ 0 := (mul_ne_zero_iff.mp h0).1
            rw [divOrder_mul hda0 hft0 z, hdiv_ft]
            have := neg_poleOrder_le_divOrder (deriv (targets i)) z
            omega
          · intro h0
            have ha0 : targets i ≠ 0 := (mul_ne_zero_iff.mp h0).1
            rw [divOrder_mul ha0 hd_ft z, hdiv_dft]
            have := neg_poleOrder_le_divOrder (targets i) z
            omega
        omega
      · intro h2
        have hM2_ne : smtMinor₂ a₄ a₅ ≠ 0 := (mul_ne_zero_iff.mp h2).2
        rw [divOrder_mul hd_ft hM2_ne z, hdiv_dft]
        have := neg_poleOrder_le_divOrder (smtMinor₂ a₄ a₅) z
        omega
      · intro h3
        have hM3_ne : smtMinor₃ a₄ a₅ ≠ 0 := (mul_ne_zero_iff.mp h3).2
        have hh_ne : (f - targets i) ^ 2 + (2 * targets i - 1) * (f - targets i) ≠ 0 :=
          (mul_ne_zero_iff.mp h3).1
        rw [divOrder_mul hh_ne hM3_ne z]
        have hM3_ge := neg_poleOrder_le_divOrder (smtMinor₃ a₄ a₅) z
        have hh_ge : (s : ℤ) - ((poleOrder a₄ z : ℤ) + (poleOrder a₅ z : ℤ)) ≤
            divOrder ((f - targets i) ^ 2 + (2 * targets i - 1) * (f - targets i)) z := by
          refine hdiv_ge_of_terms ?_ ?_ hh_ne
          · intro _
            rw [divOrder_pow, hdiv_ft]; omega
          · intro h0
            have h2a0 : 2 * targets i - 1 ≠ 0 := (mul_ne_zero_iff.mp h0).1
            rw [divOrder_mul h2a0 hft0 z, hdiv_ft]
            have := neg_poleOrder_le_divOrder (2 * targets i - 1) z
            omega
        omega
    have hle_zero : divOrder (smtDet f a₄ a₅) z ≤ (zeroOrder (smtDet f a₄ a₅) z : ℤ) := by
      rw [divOrder_eq_zeroOrder_sub_poleOrder]; omega
    omega
  have hpair_bound : ∀ (i j : Fin 4), i ≠ j → ∀ z : K,
      min (zeroOrder (f - targets i) z) (zeroOrder (f - targets j) z) ≤
        ∑ k : Fin 5, poleOrder (sep k)⁻¹ z := by
    intro i j hij z
    by_cases h0 : zeroOrder (f - targets i) z = 0 ∨ zeroOrder (f - targets j) z = 0
    · rcases h0 with h | h <;> simp [h]
    push Not at h0
    have hpi : 0 < divOrder (f - targets i) z := by
      have hp0 : poleOrder (f - targets i) z = 0 :=
        (zeroOrder_eq_zero_or_poleOrder_eq_zero _ z).resolve_left h0.1
      rw [divOrder_eq_zeroOrder_sub_poleOrder, hp0]; omega
    have hpj : 0 < divOrder (f - targets j) z := by
      have hp0 : poleOrder (f - targets j) z = 0 :=
        (zeroOrder_eq_zero_or_poleOrder_eq_zero _ z).resolve_left h0.2
      rw [divOrder_eq_zeroOrder_sub_poleOrder, hp0]; omega
    have hdiff_ne : targets j - targets i ≠ 0 := by
      refine sub_ne_zero.mpr fun heq ↦ hij ?_
      fin_cases i <;> fin_cases j <;>
        simp [targets, h40, h41, h50, h51, h45, h40.symm, h41.symm, h50.symm, h51.symm,
          h45.symm] at heq ⊢
    have hdiff_eq : (f - targets i) - (f - targets j) = targets j - targets i := by ring
    have hmin := divOrder_sub_ge (hft_ne i) (hft_ne j) (hdiff_eq ▸ hdiff_ne) z
    rw [hdiff_eq] at hmin
    have hmin_n : min (zeroOrder (f - targets i) z) (zeroOrder (f - targets j) z) ≤
        zeroOrder (targets j - targets i) z := by
      have hdivi : divOrder (f - targets i) z = zeroOrder (f - targets i) z := by
        rw [zeroOrder_def]; omega
      have hdivj : divOrder (f - targets j) z = zeroOrder (f - targets j) z := by
        rw [zeroOrder_def]; omega
      have hle_zo : divOrder (targets j - targets i) z ≤ zeroOrder (targets j - targets i) z := by
        rw [divOrder_eq_zeroOrder_sub_poleOrder]; omega
      omega
    have hzo_le : zeroOrder (targets j - targets i) z ≤ ∑ k : Fin 5, poleOrder (sep k)⁻¹ z := by
      have hsum5 : ∑ k : Fin 5, poleOrder (sep k)⁻¹ z =
          zeroOrder a₄ z + zeroOrder a₅ z + zeroOrder (a₄ - 1) z +
            zeroOrder (a₅ - 1) z + zeroOrder (a₄ - a₅) z := by
        simp [Fin.sum_univ_five, sep]
      have h14 : zeroOrder (1 - a₄) z = zeroOrder (a₄ - 1) z := by
        rw [show (1 : MeromorphicFun K) - a₄ = -(a₄ - 1) by ring, zeroOrder_neg]
      have h15 : zeroOrder (1 - a₅) z = zeroOrder (a₅ - 1) z := by
        rw [show (1 : MeromorphicFun K) - a₅ = -(a₅ - 1) by ring, zeroOrder_neg]
      have h54 : zeroOrder (a₅ - a₄) z = zeroOrder (a₄ - a₅) z := by
        rw [show a₅ - a₄ = -(a₄ - a₅) by ring, zeroOrder_neg]
      rw [hsum5]
      fin_cases i <;> fin_cases j <;> simp [targets, h14, h15, h54] at hij ⊢ <;> omega
    exact hmin_n.trans hzo_le
  have hpt : ∀ z : K,
      ∑ i : Fin 4, (poleOrder (f - targets i)⁻¹ z : ℝ) ≤
        (∑ i : Fin 4, ((if poleOrder (f - targets i)⁻¹ z = 0 then (0 : ℕ) else 1 : ℕ) : ℝ)) +
        (poleOrder (smtDet f a₄ a₅)⁻¹ z : ℝ) +
        3 * (∑ k : Fin 5, (poleOrder (sep k)⁻¹ z : ℝ)) +
        (poleOrder a₄ z : ℝ) + (poleOrder a₅ z : ℝ) +
        (poleOrder (deriv a₄) z : ℝ) + (poleOrder (deriv a₅) z : ℝ) +
        (poleOrder (smtMinor₁ a₄ a₅) z : ℝ) + (poleOrder (smtMinor₂ a₄ a₅) z : ℝ) +
        (poleOrder (smtMinor₃ a₄ a₅) z : ℝ) := by
    intro z
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
      (fun i ↦ zeroOrder (f - targets i) z) Finset.univ_nonempty
    have hsplitL : ∑ i : Fin 4, (poleOrder (f - targets i)⁻¹ z : ℝ) =
        (zeroOrder (f - targets i_max) z : ℝ) +
          ∑ j ∈ Finset.univ.erase i_max, (zeroOrder (f - targets j) z : ℝ) := by
      simp only [poleOrder_inv]
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ i_max)).symm
    have hrest : ∑ j ∈ Finset.univ.erase i_max, (zeroOrder (f - targets j) z : ℝ) ≤
        3 * (∑ k : Fin 5, (poleOrder (sep k)⁻¹ z : ℝ)) := by
      calc ∑ j ∈ Finset.univ.erase i_max, (zeroOrder (f - targets j) z : ℝ)
          ≤ ∑ _ ∈ Finset.univ.erase i_max, (∑ k : Fin 5, (poleOrder (sep k)⁻¹ z : ℝ)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hne : i_max ≠ j := (Finset.ne_of_mem_erase hj).symm
            have hle_m : zeroOrder (f - targets j) z ≤ zeroOrder (f - targets i_max) z :=
              hi_max j (Finset.mem_univ j)
            have hpb := hpair_bound i_max j hne z
            rw [min_eq_right hle_m] at hpb
            exact_mod_cast hpb
        _ = ((Finset.univ.erase i_max).card : ℝ) * (∑ k : Fin 5, (poleOrder (sep k)⁻¹ z : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 3 * (∑ k : Fin 5, (poleOrder (sep k)⁻¹ z : ℝ)) := by
            have : (Finset.univ.erase i_max).card = 3 := by simp
            rw [this]; norm_num
    have hmax_bound : (zeroOrder (f - targets i_max) z : ℝ) ≤
        ((if poleOrder (f - targets i_max)⁻¹ z = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) +
        (poleOrder (smtDet f a₄ a₅)⁻¹ z : ℝ) +
        (poleOrder a₄ z : ℝ) + (poleOrder a₅ z : ℝ) +
        (poleOrder (deriv a₄) z : ℝ) + (poleOrder (deriv a₅) z : ℝ) +
        (poleOrder (smtMinor₁ a₄ a₅) z : ℝ) + (poleOrder (smtMinor₂ a₄ a₅) z : ℝ) +
        (poleOrder (smtMinor₃ a₄ a₅) z : ℝ) := by
      rw [poleOrder_inv, poleOrder_inv]
      by_cases h0 : zeroOrder (f - targets i_max) z = 0
      · simp only [h0, Nat.cast_zero, ↓reduceIte, zero_add]
        positivity
      · simp only [h0, ↓reduceIte, Nat.cast_one]
        have hs1 := hsingle_bound i_max z
        have hs1R : (zeroOrder (f - targets i_max) z : ℝ) - 1 ≤
            (zeroOrder (smtDet f a₄ a₅) z : ℝ) +
            (poleOrder a₄ z : ℝ) + (poleOrder a₅ z : ℝ) +
            (poleOrder (deriv a₄) z : ℝ) + (poleOrder (deriv a₅) z : ℝ) +
            (poleOrder (smtMinor₁ a₄ a₅) z : ℝ) + (poleOrder (smtMinor₂ a₄ a₅) z : ℝ) +
            (poleOrder (smtMinor₃ a₄ a₅) z : ℝ) := by exact_mod_cast hs1
        linarith
    have hred_ge : ((if poleOrder (f - targets i_max)⁻¹ z = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) ≤
        ∑ i : Fin 4, ((if poleOrder (f - targets i)⁻¹ z = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) :=
      Finset.single_le_sum
        (f := fun i : Fin 4 ↦ ((if poleOrder (f - targets i)⁻¹ z = 0 then (0 : ℕ) else 1 : ℕ) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i_max)
    rw [hsplitL]
    linarith
  let S_err : ℝ → ℝ := fun r ↦
    3 * (∑ k : Fin 5, valence (sep k)⁻¹ r) +
      valence a₄ r + valence a₅ r + valence (deriv a₄) r + valence (deriv a₅) r +
      valence (smtMinor₁ a₄ a₅) r + valence (smtMinor₂ a₄ a₅) r + valence (smtMinor₃ a₄ a₅) r
  have hS_err : IsSmallError f S_err := by
    have h1 : IsSmallError f (fun r ↦ ∑ k : Fin 5, valence (sep k)⁻¹ r) :=
      IsSmallError.sum Finset.univ _ fun k _ ↦ (hsep_sm k).valence
    exact (((((((h1.const_mul 3).add h4s.valence).add h5s.valence).add
      h4s.deriv.valence).add h5s.deriv.valence).add
      hM1_sm.valence).add hM2_sm.valence).add hM3_sm.valence
  refine ⟨S_err, hS_err, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  let red : ℕ → ℕ := fun m ↦ if m = 0 then 0 else 1
  let err7 : Fin 7 → MeromorphicFun K
    | 0 => a₄
    | 1 => a₅
    | 2 => deriv a₄
    | 3 => deriv a₅
    | 4 => smtMinor₁ a₄ a₅
    | 5 => smtMinor₂ a₄ a₅
    | 6 => smtMinor₃ a₄ a₅
  let rhsT : Fin 4 ⊕ Option (Fin 5 ⊕ Fin 7) → MeromorphicFun K
    | Sum.inl i => (f - targets i)⁻¹
    | Sum.inr none => (smtDet f a₄ a₅)⁻¹
    | Sum.inr (some (Sum.inl k)) => (sep k)⁻¹
    | Sum.inr (some (Sum.inr j)) => err7 j
  let rhsW : Fin 4 ⊕ Option (Fin 5 ⊕ Fin 7) → ℕ → ℕ
    | Sum.inl _ => red
    | Sum.inr _ => id
  let rhsC : Fin 4 ⊕ Option (Fin 5 ⊕ Fin 7) → ℝ
    | Sum.inl _ => 1
    | Sum.inr none => 1
    | Sum.inr (some (Sum.inl _)) => 3
    | Sum.inr (some (Sum.inr _)) => 1
  have hint := sum_weightedValence_le_of_pointwise
    (s := (Finset.univ : Finset (Fin 4)))
    (t := (Finset.univ : Finset (Fin 4 ⊕ Option (Fin 5 ⊕ Fin 7))))
    (a := fun _ ↦ 1) (w := fun _ ↦ id) (u := fun i ↦ (f - targets i)⁻¹)
    (b := rhsC) (v := rhsW) (f := rhsT)
    (fun _ _ ↦ rfl)
    (fun x _ ↦ by rcases x with _ | (_ | (_ | _)) <;> simp [rhsW, red])
    (fun z ↦ by
      simp only [Fintype.sum_sum_type, Fintype.sum_option, Fin.sum_univ_seven, one_mul, id_eq,
        rhsC, rhsW, rhsT, err7, red, ← Finset.mul_sum]
      have := hpt z
      linarith) hr
  simp only [Fintype.sum_sum_type, Fintype.sum_option, Fin.sum_univ_seven, Fin.sum_univ_four,
    one_mul, rhsC, rhsW, rhsT, err7, red, targets, sub_zero, ← Finset.mul_sum,
    ← valence_def, ← reducedValence_def] at hint
  dsimp only [S_err]
  linarith

/-- Characteristic upper bound for `H = smtDet f a₄ a₅`:
`T(r, H) ≤ 2 * T(r, f) + \overline{N}(r, f) + S(r, f)`. -/
private theorem normalized_characteristic_smtDet_bound [CharZero K] {f a₄ a₅ : MeromorphicFun K}
    (hf : ¬ f.IsConst)
    (h4s : IsSmallFun f (a₄ : WithTop (MeromorphicFun K)))
    (h5s : IsSmallFun f (a₅ : WithTop (MeromorphicFun K))) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ᶠ r in atTop,
      characteristic (smtDet f a₄ a₅) r ≤ 2 * characteristic f r + reducedValence f r + S r := by
  have hf0 : f ≠ 0 := fun h ↦ hf (h ▸ isConst_zero)
  obtain ⟨hM1_sm, hM2_sm, hM3_sm⟩ := smtMinors_isSmallFun hf h4s h5s
  let S : ℝ → ℝ := fun r ↦
    characteristic (smtMinor₁ a₄ a₅) r + characteristic (smtMinor₂ a₄ a₅) r +
      characteristic (smtMinor₃ a₄ a₅) r
  have hS : IsSmallError f S :=
    ((isSmallFun_coe_iff.mp hM1_sm).add (isSmallFun_coe_iff.mp hM2_sm)).add
      (isSmallFun_coe_iff.mp hM3_sm)
  refine ⟨S, hS, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hmf : proximity (deriv f) r ≤ proximity f r := by
    have hfac : deriv f = (deriv f / f) * f := (div_mul_cancel₀ _ hf0).symm
    calc proximity (deriv f) r
        = proximity ((deriv f / f) * f) r := by rw [← hfac]
      _ ≤ proximity (deriv f / f) r + proximity f r := proximity_mul_le _ _ hrpos
      _ = proximity f r := by rw [proximity_deriv_div_self_eq_zero f hr, zero_add]
  have hmH : proximity (smtDet f a₄ a₅) r ≤ 2 * proximity f r +
      proximity (smtMinor₁ a₄ a₅) r + proximity (smtMinor₂ a₄ a₅) r +
      proximity (smtMinor₃ a₄ a₅) r := by
    rw [smtDet_eq_minors]
    have h1 := proximity_add_le_max ((f * deriv f) * smtMinor₁ a₄ a₅ - deriv f * smtMinor₂ a₄ a₅)
      ((f * (f - 1)) * smtMinor₃ a₄ a₅) hrpos
    have hsub_max : proximity ((f * deriv f) * smtMinor₁ a₄ a₅ - deriv f * smtMinor₂ a₄ a₅) r ≤
        max (proximity ((f * deriv f) * smtMinor₁ a₄ a₅) r)
          (proximity (deriv f * smtMinor₂ a₄ a₅) r) := by
      rw [sub_eq_add_neg]
      simpa using proximity_add_le_max ((f * deriv f) * smtMinor₁ a₄ a₅)
        (-(deriv f * smtMinor₂ a₄ a₅)) hrpos
    have ht1 : proximity ((f * deriv f) * smtMinor₁ a₄ a₅) r ≤
        2 * proximity f r + proximity (smtMinor₁ a₄ a₅) r := by
      have ha := proximity_mul_le (f * deriv f) (smtMinor₁ a₄ a₅) hrpos
      have hb := proximity_mul_le f (deriv f) hrpos
      linarith
    have ht2 : proximity (deriv f * smtMinor₂ a₄ a₅) r ≤
        proximity f r + proximity (smtMinor₂ a₄ a₅) r := by
      have ha := proximity_mul_le (deriv f) (smtMinor₂ a₄ a₅) hrpos
      linarith
    have ht3 : proximity ((f * (f - 1)) * smtMinor₃ a₄ a₅) r ≤
        2 * proximity f r + proximity (smtMinor₃ a₄ a₅) r := by
      have ha := proximity_mul_le (f * (f - 1)) (smtMinor₃ a₄ a₅) hrpos
      have hb := proximity_mul_le f (f - 1) hrpos
      have hc : proximity (f - 1) r ≤ proximity f r := by
        rw [sub_eq_add_neg]
        have := proximity_add_le_max f (-1) hrpos
        simpa [proximity_one hrpos, max_eq_left (proximity_nonneg f r)] using this
      linarith
    have hnnf := proximity_nonneg f r
    have hnn1 := proximity_nonneg (smtMinor₁ a₄ a₅) r
    have hnn2 := proximity_nonneg (smtMinor₂ a₄ a₅) r
    have hnn3 := proximity_nonneg (smtMinor₃ a₄ a₅) r
    have hm12 : max (proximity ((f * deriv f) * smtMinor₁ a₄ a₅) r)
        (proximity (deriv f * smtMinor₂ a₄ a₅) r) ≤
        2 * proximity f r + proximity (smtMinor₁ a₄ a₅) r + proximity (smtMinor₂ a₄ a₅) r :=
      max_le (by linarith) (by linarith)
    have hm123 : max (proximity ((f * deriv f) * smtMinor₁ a₄ a₅ -
          deriv f * smtMinor₂ a₄ a₅) r)
        (proximity ((f * (f - 1)) * smtMinor₃ a₄ a₅) r) ≤
        2 * proximity f r + proximity (smtMinor₁ a₄ a₅) r +
          proximity (smtMinor₂ a₄ a₅) r + proximity (smtMinor₃ a₄ a₅) r :=
      max_le (by linarith) (by linarith)
    linarith
  have hNH : valence (smtDet f a₄ a₅) r ≤ 2 * valence f r + reducedValence f r +
      valence (smtMinor₁ a₄ a₅) r + valence (smtMinor₂ a₄ a₅) r +
      valence (smtMinor₃ a₄ a₅) r := by
    let red : ℕ → ℕ := fun m ↦ if m = 0 then 0 else 1
    let rhsU : Fin 5 → MeromorphicFun K
      | 0 => f
      | 1 => f
      | 2 => smtMinor₁ a₄ a₅
      | 3 => smtMinor₂ a₄ a₅
      | 4 => smtMinor₃ a₄ a₅
    let rhsW : Fin 5 → ℕ → ℕ
      | 0 => id
      | 1 => red
      | 2 => id
      | 3 => id
      | 4 => id
    let rhsC : Fin 5 → ℝ
      | 0 => 2
      | 1 => 1
      | 2 => 1
      | 3 => 1
      | 4 => 1
    have hpt : ∀ z : K, (poleOrder (smtDet f a₄ a₅) z : ℝ) ≤
        2 * (poleOrder f z : ℝ) + ((red (poleOrder f z) : ℕ) : ℝ) +
        (poleOrder (smtMinor₁ a₄ a₅) z : ℝ) + (poleOrder (smtMinor₂ a₄ a₅) z : ℝ) +
        (poleOrder (smtMinor₃ a₄ a₅) z : ℝ) := by
      intro z
      rw [smtDet_eq_minors]
      have h1 := poleOrder_add_le_max ((f * deriv f) * smtMinor₁ a₄ a₅ -
        deriv f * smtMinor₂ a₄ a₅) ((f * (f - 1)) * smtMinor₃ a₄ a₅) z
      have h2 := poleOrder_sub_le_max ((f * deriv f) * smtMinor₁ a₄ a₅)
        (deriv f * smtMinor₂ a₄ a₅) z
      have hpdf := poleOrder_deriv_le_add_one f z
      have ht1 : poleOrder ((f * deriv f) * smtMinor₁ a₄ a₅) z ≤
          2 * poleOrder f z + red (poleOrder f z) + poleOrder (smtMinor₁ a₄ a₅) z := by
        have ha := poleOrder_mul_le (f * deriv f) (smtMinor₁ a₄ a₅) z
        have hb := poleOrder_mul_le f (deriv f) z
        dsimp only [red]; omega
      have ht2 : poleOrder (deriv f * smtMinor₂ a₄ a₅) z ≤
          poleOrder f z + red (poleOrder f z) + poleOrder (smtMinor₂ a₄ a₅) z := by
        have ha := poleOrder_mul_le (deriv f) (smtMinor₂ a₄ a₅) z
        dsimp only [red]; omega
      have ht3 : poleOrder ((f * (f - 1)) * smtMinor₃ a₄ a₅) z ≤
          2 * poleOrder f z + poleOrder (smtMinor₃ a₄ a₅) z := by
        have ha := poleOrder_mul_le (f * (f - 1)) (smtMinor₃ a₄ a₅) z
        have hb := poleOrder_mul_le f (f - 1) z
        have hc : poleOrder (f - 1) z ≤ poleOrder f z := by
          simpa [poleOrder_one] using poleOrder_sub_le_max f 1 z
        omega
      have hnat : poleOrder ((f * deriv f) * smtMinor₁ a₄ a₅ -
          deriv f * smtMinor₂ a₄ a₅ + (f * (f - 1)) * smtMinor₃ a₄ a₅) z ≤
          2 * poleOrder f z + red (poleOrder f z) +
          poleOrder (smtMinor₁ a₄ a₅) z + poleOrder (smtMinor₂ a₄ a₅) z +
          poleOrder (smtMinor₃ a₄ a₅) z := by omega
      exact_mod_cast hnat
    have hint := sum_weightedValence_le_of_pointwise
      (s := ({0} : Finset (Fin 1))) (t := (Finset.univ : Finset (Fin 5)))
      (a := fun _ ↦ 1) (w := fun _ ↦ id) (u := fun _ ↦ smtDet f a₄ a₅)
      (b := rhsC) (v := rhsW) (f := rhsU)
      (fun _ _ ↦ rfl)
      (fun j _ ↦ by fin_cases j <;> simp [rhsW, red])
      (fun z ↦ by
        simp only [Finset.sum_singleton, Fin.sum_univ_five, one_mul, id_eq, rhsC, rhsW, rhsU]
        exact hpt z) hr
    simp only [Finset.sum_singleton, Fin.sum_univ_five, one_mul, rhsC, rhsW, rhsU, red,
      ← valence_def, ← reducedValence_def] at hint
    linarith
  rw [characteristic_def (smtDet f a₄ a₅), characteristic_def f]
  dsimp only [S]
  rw [characteristic_def (smtMinor₁ a₄ a₅), characteristic_def (smtMinor₂ a₄ a₅),
    characteristic_def (smtMinor₃ a₄ a₅)]
  linarith

/-- Normalized small-function Second Main Theorem for five targets `(⊤, 0, 1, a₄, a₅)` with `a₄, a₅`
finite, distinct, small with respect to `f`, and different from `0, 1`. -/
private theorem lemma1_normalized [CharZero K] {f a₄ a₅ : MeromorphicFun K}
    (hf : ¬ f.IsConst)
    (h4s : IsSmallFun f (a₄ : WithTop (MeromorphicFun K)))
    (h5s : IsSmallFun f (a₅ : WithTop (MeromorphicFun K)))
    (h40 : a₄ ≠ 0) (h41 : a₄ ≠ 1) (h50 : a₅ ≠ 0) (h51 : a₅ ≠ 1) (h45 : a₄ ≠ a₅) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ᶠ r in atTop,
      2 * characteristic f r ≤
        reducedValence f r + reducedValence f⁻¹ r + reducedValence (f - 1)⁻¹ r +
          reducedValence (f - a₄)⁻¹ r + reducedValence (f - a₅)⁻¹ r + S r := by
  by_cases h4c : a₄.IsConst
  · obtain ⟨c₄, rfl⟩ := isConst_def.mp h4c
    have hc4_0 : c₄ ≠ 0 := by rintro rfl; exact h40 (map_zero _)
    have hc4_1 : c₄ ≠ 1 := by rintro rfl; exact h41 (map_one _)
    let c4 : Fin 4 → WithTop K
      | 0 => ⊤
      | 1 => (0 : K)
      | 2 => (1 : K)
      | 3 => c₄
    have hc4_inj : Function.Injective c4 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [c4, hc4_0, hc4_1] at hij ⊢
    obtain ⟨C, hSMT⟩ := second_main_theorem_withTop c4 hc4_inj hf
    refine ⟨fun _ ↦ C, isSmallError_const hf C, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    have h1 := hSMT hr
    simp only [Fin.sum_univ_four, c4, WithTop.map_top, WithTop.map_coe, map_zero, map_one,
      targetReducedValence_top, targetReducedValence_coe, sub_zero] at h1
    have hlog0 : 0 ≤ Real.log r := Real.log_nonneg hr
    have hnn5 : 0 ≤ reducedValence (f - a₅)⁻¹ r := reducedValence_nonneg _ hr
    norm_num at h1
    linarith
  · by_cases h5c : a₅.IsConst
    · obtain ⟨c₅, rfl⟩ := isConst_def.mp h5c
      have hc5_0 : c₅ ≠ 0 := by rintro rfl; exact h50 (map_zero _)
      have hc5_1 : c₅ ≠ 1 := by rintro rfl; exact h51 (map_one _)
      let c4 : Fin 4 → WithTop K
        | 0 => ⊤
        | 1 => (0 : K)
        | 2 => (1 : K)
        | 3 => c₅
      have hc4_inj : Function.Injective c4 := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [c4, hc5_0, hc5_1] at hij ⊢
      obtain ⟨C, hSMT⟩ := second_main_theorem_withTop c4 hc4_inj hf
      refine ⟨fun _ ↦ C, isSmallError_const hf C, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
      have h1 := hSMT hr
      simp only [Fin.sum_univ_four, c4, WithTop.map_top, WithTop.map_coe, map_zero, map_one,
        targetReducedValence_top, targetReducedValence_coe, sub_zero] at h1
      have hlog0 : 0 ≤ Real.log r := Real.log_nonneg hr
      have hnn4 : 0 ≤ reducedValence (f - a₄)⁻¹ r := reducedValence_nonneg _ hr
      norm_num at h1
      linarith
    · have hH : smtDet f a₄ a₅ ≠ 0 := smtDet_ne_zero hf h5c h4s h5s h40 h41 h50 h51 h45
      obtain ⟨S_prox, hS_prox, hprox⟩ :=
        normalized_proximity_bound hf h4s h5s h40 h41 h50 h51 h45 hH
      obtain ⟨S_zero, hS_zero, hzero⟩ :=
        normalized_zero_cancellation hf h4s h5s h40 h41 h50 h51 h45 hH
      obtain ⟨S_H, hS_H, hcharH⟩ :=
        normalized_characteristic_smtDet_bound hf h4s h5s
      have hfmt0 : IsSmallError f (fun r ↦ characteristic f r - characteristic f⁻¹ r) := by
        have hf0 : f ≠ 0 := fun h ↦ hf (h ▸ isConst_zero)
        have h := (isSmallError_of_isBigO_one hf (characteristic_inv_sub_isBigO_one hf0)).neg
        simpa using h
      have hfmt1 : IsSmallError f (fun r ↦ characteristic f r - characteristic (f - 1)⁻¹ r) := by
        have hf1 : f ≠ algebraMap K (MeromorphicFun K) 1 := fun h ↦ hf (isConst_def.mpr ⟨1, h⟩)
        have h := (isSmallError_of_isBigO_one hf (first_main_theorem hf1)).neg
        simpa [map_one] using h
      have hfmt4 : IsSmallError f (fun r ↦ characteristic f r - characteristic (f - a₄)⁻¹ r) := by
        have h := (target_characteristic_sub_isSmallError hf h4s).neg
        simpa [targetRecip_coe] using h
      have hfmt5 : IsSmallError f (fun r ↦ characteristic f r - characteristic (f - a₅)⁻¹ r) := by
        have h := (target_characteristic_sub_isSmallError hf h5s).neg
        simpa [targetRecip_coe] using h
      have hinvH : IsSmallError f
          (fun r ↦ characteristic (smtDet f a₄ a₅)⁻¹ r - characteristic (smtDet f a₄ a₅) r) :=
        isSmallError_of_isBigO_one hf (characteristic_inv_sub_isBigO_one hH)
      let S_tot : ℝ → ℝ := fun r ↦
        (characteristic f r - characteristic f⁻¹ r) +
        (characteristic f r - characteristic (f - 1)⁻¹ r) +
        (characteristic f r - characteristic (f - a₄)⁻¹ r) +
        (characteristic f r - characteristic (f - a₅)⁻¹ r) +
        (characteristic (smtDet f a₄ a₅)⁻¹ r - characteristic (smtDet f a₄ a₅) r) +
        S_prox r + S_zero r + S_H r
      have hS_tot : IsSmallError f S_tot :=
        ((((((hfmt0.add hfmt1).add hfmt4).add hfmt5).add hinvH).add hS_prox).add hS_zero).add hS_H
      refine ⟨S_tot, hS_tot, ?_⟩
      filter_upwards [hprox, hzero, hcharH] with r hr_p hr_z hr_H
      have hcf0 := characteristic_def f⁻¹ r
      have hcf1 := characteristic_def (f - 1)⁻¹ r
      have hcf4 := characteristic_def (f - a₄)⁻¹ r
      have hcf5 := characteristic_def (f - a₅)⁻¹ r
      have hcHi := characteristic_def (smtDet f a₄ a₅)⁻¹ r
      dsimp only [S_tot]
      linarith

end NormalizedBounds

section Section3MainTheorems

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

/-- Five-small-function Second Main Theorem in characteristic zero:
for any nonconstant meromorphic function `f` and `5` distinct small functions
`a : Fin 5 → WithTop (MeromorphicFun K)` with respect to `f`,
`2 * T(r, f) ≤ ∑ i : Fin 5, \overline{N}(r, 1/(f - a i)) + S(r, f)`. -/
theorem lemma1 [CharZero K] {f : MeromorphicFun K} (hf : ¬ f.IsConst)
    (a : Fin 5 → WithTop (MeromorphicFun K)) (hinj : Function.Injective a)
    (hsmall : ∀ i : Fin 5, IsSmallFun f (a i)) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ᶠ r in atTop,
      2 * characteristic f r ≤ (∑ i : Fin 5, targetReducedValence f (a i) r) + S r := by
  have h01 : a 0 ≠ a 1 := fun h ↦ by have := hinj h; omega
  have h02 : a 0 ≠ a 2 := fun h ↦ by have := hinj h; omega
  have h12 : a 1 ≠ a 2 := fun h ↦ by have := hinj h; omega
  let F : MeromorphicFun K := mobiusFun (a 0) (a 1) (a 2) f
  let L : WithTop (MeromorphicFun K) → WithTop (MeromorphicFun K) := mobiusTarget (a 0) (a 1) (a 2)
  have hF_nc : ¬ F.IsConst :=
    mobiusFun_not_isConst hf h01 h02 h12 (hsmall 0) (hsmall 1) (hsmall 2)
  have hL_inj : Function.Injective L := mobiusTarget_injective h01 h02 h12
  have hL0 : L (a 0) = ⊤ := mobiusTarget_first h01 h02 h12
  have hL1 : L (a 1) = ((0 : MeromorphicFun K) : WithTop (MeromorphicFun K)) :=
    mobiusTarget_second h01 h02 h12
  have hL2 : L (a 2) = ((1 : MeromorphicFun K) : WithTop (MeromorphicFun K)) :=
    mobiusTarget_third h01 h02 h12
  have hL3_nt : L (a 3) ≠ ⊤ := fun h ↦ by
    have := hinj (hL_inj (h.trans hL0.symm)); omega
  have hL4_nt : L (a 4) ≠ ⊤ := fun h ↦ by
    have := hinj (hL_inj (h.trans hL0.symm)); omega
  let b₄ : MeromorphicFun K := (L (a 3)).untop hL3_nt
  let b₅ : MeromorphicFun K := (L (a 4)).untop hL4_nt
  have hb₄_eq : (b₄ : WithTop (MeromorphicFun K)) = L (a 3) := WithTop.coe_untop _ hL3_nt
  have hb₅_eq : (b₅ : WithTop (MeromorphicFun K)) = L (a 4) := WithTop.coe_untop _ hL4_nt
  have hb4_0 : b₄ ≠ 0 := by
    intro h
    have : L (a 3) = L (a 1) := by rw [← hb₄_eq, h, hL1]
    have := hinj (hL_inj this); omega
  have hb4_1 : b₄ ≠ 1 := by
    intro h
    have : L (a 3) = L (a 2) := by rw [← hb₄_eq, h, hL2]
    have := hinj (hL_inj this); omega
  have hb5_0 : b₅ ≠ 0 := by
    intro h
    have : L (a 4) = L (a 1) := by rw [← hb₅_eq, h, hL1]
    have := hinj (hL_inj this); omega
  have hb5_1 : b₅ ≠ 1 := by
    intro h
    have : L (a 4) = L (a 2) := by rw [← hb₅_eq, h, hL2]
    have := hinj (hL_inj this); omega
  have hb45 : b₄ ≠ b₅ := by
    intro h
    have : L (a 3) = L (a 4) := by rw [← hb₄_eq, ← hb₅_eq, h]
    have := hinj (hL_inj this); omega
  have hb4_sm : IsSmallFun F (b₄ : WithTop (MeromorphicFun K)) := by
    rw [hb₄_eq]
    exact isSmallFun_mobiusTarget hf h01 h02 h12 (hsmall 0) (hsmall 1) (hsmall 2) (hsmall 3)
  have hb5_sm : IsSmallFun F (b₅ : WithTop (MeromorphicFun K)) := by
    rw [hb₅_eq]
    exact isSmallFun_mobiusTarget hf h01 h02 h12 (hsmall 0) (hsmall 1) (hsmall 2) (hsmall 4)
  obtain ⟨S_F, hS_F, hnorm⟩ :=
    lemma1_normalized hF_nc hb4_sm hb5_sm hb4_0 hb4_1 hb5_0 hb5_1 hb45
  have hS_f : IsSmallError f S_F :=
    (isSmallError_mobiusFun_iff hf h01 h02 h12 (hsmall 0) (hsmall 1) (hsmall 2)).mp hS_F
  have hT_diff : IsSmallError f (fun r ↦ characteristic f r - characteristic F r) := by
    have h := (characteristic_mobiusFun_sub_isSmallError hf h01 h02 h12
      (hsmall 0) (hsmall 1) (hsmall 2)).neg
    simpa [F] using h
  have hN_diff : ∀ i : Fin 5, IsSmallError f
      (fun r ↦ targetReducedValence F (L (a i)) r - targetReducedValence f (a i) r) := fun i ↦
    targetReducedValence_mobiusFun_sub_isSmallError hf h01 h02 h12
      (hsmall 0) (hsmall 1) (hsmall 2) (hsmall i)
  let S_tot : ℝ → ℝ := fun r ↦
    2 * (characteristic f r - characteristic F r) +
      (∑ i : Fin 5, (targetReducedValence F (L (a i)) r - targetReducedValence f (a i) r)) + S_F r
  have hS_tot : IsSmallError f S_tot :=
    ((hT_diff.const_mul 2).add (IsSmallError.sum Finset.univ _ fun i _ ↦ hN_diff i)).add hS_f
  refine ⟨S_tot, hS_tot, ?_⟩
  filter_upwards [hnorm] with r hr
  have hsum_L : (∑ i : Fin 5, targetReducedValence F (L (a i)) r) =
      reducedValence F r + reducedValence F⁻¹ r + reducedValence (F - 1)⁻¹ r +
        reducedValence (F - b₄)⁻¹ r + reducedValence (F - b₅)⁻¹ r := by
    rw [Fin.sum_univ_five, hL0, hL1, hL2, ← hb₄_eq, ← hb₅_eq,
      targetReducedValence_top, targetReducedValence_coe, targetReducedValence_coe,
      targetReducedValence_coe, targetReducedValence_coe, sub_zero]
  dsimp only [S_tot]
  rw [Finset.sum_sub_distrib, hsum_L]
  linarith

/-- Non-Archimedean Second Main Theorem sharing `q ≥ 5` small functions in characteristic zero:
for any nonconstant meromorphic function `f` and `q ≥ 5` distinct small functions
`a : Fin q → WithTop (MeromorphicFun K)` with respect to `f`,
`(2 * q / 5) * T(r, f) ≤ ∑ i : Fin q, \overline{N}(r, 1/(f - a i)) + S(r, f)`. -/
theorem theorem1 [CharZero K] {q : ℕ} (hq : 5 ≤ q) {f : MeromorphicFun K} (hf : ¬ f.IsConst)
    (a : Fin q → WithTop (MeromorphicFun K)) (hinj : Function.Injective a)
    (hsmall : ∀ i : Fin q, IsSmallFun f (a i)) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ᶠ r in atTop,
      (2 * (q : ℝ) / 5) * characteristic f r ≤
        (∑ i : Fin q, targetReducedValence f (a i) r) + S r := by
  classical
  let subs : Finset (Finset (Fin q)) := (Finset.univ : Finset (Fin q)).powersetCard 5
  have hsub_ineq : ∀ s ∈ subs, ∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ᶠ r in atTop,
      2 * characteristic f r ≤ (∑ i ∈ s, targetReducedValence f (a i) r) + S r := by
    intro s hs
    have hcard : s.card = 5 := (Finset.mem_powersetCard.mp hs).2
    let e : Fin 5 ≃ s := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    have he_inj : Function.Injective (fun k : Fin 5 ↦ a (e k).1) := fun k₁ k₂ h ↦
      e.injective (Subtype.ext (hinj h))
    obtain ⟨S, hS, hev⟩ := lemma1 hf (fun k : Fin 5 ↦ a (e k).1) he_inj (fun k ↦ hsmall (e k).1)
    refine ⟨S, hS, ?_⟩
    filter_upwards [hev] with r hr
    have hsum_eq : (∑ k : Fin 5, targetReducedValence f (a (e k).1) r) =
        ∑ i ∈ s, targetReducedValence f (a i) r := by
      calc (∑ k : Fin 5, targetReducedValence f (a (e k).1) r)
          = ∑ x : s, targetReducedValence f (a x.1) r :=
            Equiv.sum_comp e (fun x : s ↦ targetReducedValence f (a x.1) r)
        _ = ∑ i ∈ s, targetReducedValence f (a i) r :=
            Finset.sum_coe_sort s (fun i ↦ targetReducedValence f (a i) r)
    rwa [hsum_eq] at hr
  choose S_sub hS_sub h_ev using hsub_ineq
  have hchoose_pos : (0 : ℝ) < ((q - 1).choose 4 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 4 ≤ q - 1)
  have hcard_subs : subs.card = q.choose 5 := by
    simp [subs, Finset.card_powersetCard]
  have hcount_i : ∀ i : Fin q, (subs.filter (fun s ↦ i ∈ s)).card = (q - 1).choose 4 := by
    intro i
    have hbij : (subs.filter (fun s ↦ i ∈ s)).card =
        ((Finset.univ.erase i : Finset (Fin q)).powersetCard 4).card := by
      refine Finset.card_bij (fun s _ ↦ s.erase i) ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ x⟩, ?_⟩
        rw [Finset.card_erase_of_mem hs.2, hs.1.2]
      · intro s₁ hs₁ s₂ hs₂ heq
        have h1 : i ∈ s₁ := (Finset.mem_filter.mp hs₁).2
        have h2 : i ∈ s₂ := (Finset.mem_filter.mp hs₂).2
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      · intro t ht
        rw [Finset.mem_powersetCard] at ht
        have hi_nt : i ∉ t := fun h ↦ (Finset.mem_erase.mp (ht.1 h)).1 rfl
        refine ⟨insert i t, ?_, Finset.erase_insert hi_nt⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hi_nt, ht.2]⟩,
          Finset.mem_insert_self i t⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  have hchoose_id : (q : ℝ) * ((q - 1).choose 4 : ℝ) = 5 * (q.choose 5 : ℝ) := by
    have hnat : q * (q - 1).choose 4 = 5 * q.choose 5 := by
      have h := Nat.add_one_mul_choose_eq (q - 1) 4
      have hq1 : q - 1 + 1 = q := by omega
      rw [hq1] at h
      linarith
    exact_mod_cast hnat
  let S_avg : ℝ → ℝ := fun r ↦
    (((q - 1).choose 4 : ℝ)⁻¹) * ∑ s ∈ subs.attach, S_sub s.1 s.2 r
  have hS_avg : IsSmallError f S_avg :=
    (IsSmallError.sum subs.attach _ fun s _ ↦ hS_sub s.1 s.2).const_mul _
  refine ⟨S_avg, hS_avg, ?_⟩
  have hall : ∀ᶠ r in atTop, ∀ s ∈ subs.attach,
      2 * characteristic f r ≤ (∑ i ∈ s.1, targetReducedValence f (a i) r) + S_sub s.1 s.2 r :=
    Filter.eventually_all_finset subs.attach |>.mpr fun s _ ↦ h_ev s.1 s.2
  filter_upwards [hall] with r hr
  have hsum_le : ∑ _ ∈ subs.attach, (2 * characteristic f r) ≤
      ∑ s ∈ subs.attach, ((∑ i ∈ s.1, targetReducedValence f (a i) r) + S_sub s.1 s.2 r) :=
    Finset.sum_le_sum fun s hs ↦ hr s hs
  rw [Finset.sum_const, Finset.card_attach, hcard_subs, nsmul_eq_mul, Finset.sum_add_distrib]
    at hsum_le
  have hdouble : (∑ s ∈ subs.attach, ∑ i ∈ s.1, targetReducedValence f (a i) r) =
      ((q - 1).choose 4 : ℝ) * ∑ i : Fin q, targetReducedValence f (a i) r := by
    have h1 : (∑ s ∈ subs.attach, ∑ i ∈ s.1, targetReducedValence f (a i) r) =
        ∑ s ∈ subs, ∑ i ∈ s, targetReducedValence f (a i) r :=
      Finset.sum_attach subs (fun s ↦ ∑ i ∈ s, targetReducedValence f (a i) r)
    rw [h1]
    have h2 : (∑ s ∈ subs, ∑ i ∈ s, targetReducedValence f (a i) r) =
        ∑ s ∈ subs, ∑ i : Fin q, if i ∈ s then targetReducedValence f (a i) r else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h2, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, hcount_i i, nsmul_eq_mul]
  rw [hdouble] at hsum_le
  have hmul_le : ((q - 1).choose 4 : ℝ) * ((2 * (q : ℝ) / 5) * characteristic f r) ≤
      ((q - 1).choose 4 : ℝ) * ((∑ i : Fin q, targetReducedValence f (a i) r) + S_avg r) := by
    have hL : ((q - 1).choose 4 : ℝ) * ((2 * (q : ℝ) / 5) * characteristic f r) =
        (q.choose 5 : ℝ) * (2 * characteristic f r) := by
      calc ((q - 1).choose 4 : ℝ) * ((2 * (q : ℝ) / 5) * characteristic f r)
          = (2 / 5) * ((q : ℝ) * ((q - 1).choose 4 : ℝ)) * characteristic f r := by ring
        _ = (2 / 5) * (5 * (q.choose 5 : ℝ)) * characteristic f r := by rw [hchoose_id]
        _ = (q.choose 5 : ℝ) * (2 * characteristic f r) := by ring
    have hR : ((q - 1).choose 4 : ℝ) * ((∑ i : Fin q, targetReducedValence f (a i) r) + S_avg r) =
        ((q - 1).choose 4 : ℝ) * (∑ i : Fin q, targetReducedValence f (a i) r) +
          ∑ s ∈ subs.attach, S_sub s.1 s.2 r := by
      dsimp only [S_avg]
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hchoose_pos.ne', one_mul]
    rw [hL, hR]
    exact hsum_le
  exact le_of_mul_le_mul_left hmul_le hchoose_pos

end Section3MainTheorems

end Papers.arxiv_2111_08917
