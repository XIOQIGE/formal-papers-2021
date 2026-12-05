module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Gyuyoung Hwang, Hansol Park,
   "Emergent behaviors of homogeneous Lohe Hermitian sphere particles under time-delayed
   interactions", arXiv:2101.03451 (v1), https://arxiv.org/abs/2101.03451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Razumikhin
public import Papers.arxiv_2101_03451.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Papers.arxiv_2101_03451.Counterexamples.DelayBounds
import Papers.arxiv_2101_03451.PracticalAggregation.CompleteNetwork
import Papers.arxiv_2101_03451.WellPosedness

/-!
# Dini and General-Network Differential Counterexamples on `(0, 2τ)`

This module constructs genuine-carrier counterexamples on `HS 2` with `N = 3` particles satisfying
all standing assumptions of `arXiv:2101.03451v1` (`a ≡ 1 > 0` symmetric, `Ω ≡ 0` skew-Hermitian,
`κ₀ = 1 > 0`, continuous unit-sphere initial histories `φ` on `[-τ, 0]`, and global delayed
solutions `z`):

1. **`ensemblePairDeficit_dini_and_general_deriv_counterexample_lt_delay`** (`κ₁ = 0`,
   `τ = 1 / 1000`, `t = τ / 2 ∈ (0, τ)`): both the ensemble pair-deficit upper right Dini
   derivative inequality (`Lemma L4.5`) and the general-network pairwise squared-deficit
   (`Lemma L4.8`) fail without `τ ≤ t`.
2. **`sl_dini_counterexample_lt_delay`** (`κ₁ = -κ₀ / 2`, `τ = 1 / 1000`, `t = τ / 4 ∈ (0, 2τ)`):
   the Stuart–Landau delayed diameter upper right Dini derivative inequality (`Lemma L3.3`) fails
   without `2 * τ ≤ t`.

## Main declarations

* `ensemblePairDeficit_dini_and_general_deriv_counterexample_lt_delay`
* `sl_dini_counterexample_lt_delay`

## Source correspondence

* `arXiv:2101.03451v1`, Section 3.1 (`Lemma L3.3`), Section 4.1 (`Lemma L4.5`), and Section 4.2
  (`Lemma L4.8`): `sl_dini_counterexample_lt_delay`,
  `ensemblePairDeficit_dini_and_general_deriv_counterexample_lt_delay`.

## Formalization notes

* `Lemmas L4.5` and `L4.8` invoke the delay-difference bounds of `Lemmas L4.3` and `L4.7` and
  therefore require `τ ≤ t`.
* `Lemma L3.3` invokes `Lemma L3.2` with `u = τ` and `s = τ`, integrating over `[t - 2τ, t - τ]`
  and `[t - τ, t]`, and therefore requires `2 * τ ≤ t`.
-/

public section

open Filter Finset Function Metric Real Set Topology
open scoped BigOperators ComplexConjugate Matrix NNReal

namespace Papers.arxiv_2101_03451

private noncomputable def ce1cTau : ℝ := 1 / 1000

private lemma hN3 : 0 < 3 := by decide

private lemma mem_skewAdjoint_zero_ens {d N : ℕ} :
    ∀ _ : Fin N, (0 : Matrix (Fin d) (Fin d) ℂ) ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ) :=
  fun _ ↦ zero_mem _

private lemma norm_inner_sub_inner_le {d : ℕ} {u₁ v₁ u₂ v₂ : HS d}
    (hu₁ : ‖u₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    ‖inner ℂ u₁ v₁ - inner ℂ u₂ v₂‖ ≤ ‖v₁ - v₂‖ + ‖u₁ - u₂‖ := by
  have hsplit : inner ℂ u₁ v₁ - inner ℂ u₂ v₂ =
      inner ℂ u₁ (v₁ - v₂) + inner ℂ (u₁ - u₂) v₂ := by
    rw [inner_sub_right, inner_sub_left]; ring
  rw [hsplit]
  calc
    ‖inner ℂ u₁ (v₁ - v₂) + inner ℂ (u₁ - u₂) v₂‖
        ≤ ‖inner ℂ u₁ (v₁ - v₂)‖ + ‖inner ℂ (u₁ - u₂) v₂‖ := norm_add_le _ _
    _ ≤ ‖u₁‖ * ‖v₁ - v₂‖ + ‖u₁ - u₂‖ * ‖v₂‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = ‖v₁ - v₂‖ + ‖u₁ - u₂‖ := by rw [hu₁, hv₂, one_mul, mul_one]

private lemma abs_re_sub_le_norm_sub (w₁ w₂ : ℂ) : |w₁.re - w₂.re| ≤ ‖w₁ - w₂‖ := by
  simpa [Complex.sub_re] using Complex.abs_re_le_norm (w₁ - w₂)

private noncomputable def ce1cTheta (j : Fin 3) (s : ℝ) : ℝ :=
  match j with
  | 0 => -Real.pi * (s / (ce1cTau / 2))
  | 1 => Real.arccos (3 / 5) - (Real.pi - Real.arccos (3 / 5)) * (s / (ce1cTau / 2))
  | 2 => -Real.pi * (s / (ce1cTau / 2))

private noncomputable def ce1cHist (s : ℝ) : Ensemble 2 3 :=
  fun j ↦ hs2Vec (Real.cos (ce1cTheta j s)) (Real.sin (ce1cTheta j s))

private lemma ce1cHist_continuous : Continuous ce1cHist := by
  refine continuous_pi fun j ↦ unit_arc_continuous (ce1cTheta j) ?_
  fin_cases j
  · exact continuous_const.mul (continuous_id.div_const _)
  · exact continuous_const.sub (continuous_const.mul (continuous_id.div_const _))
  · exact continuous_const.mul (continuous_id.div_const _)

private lemma ce1cHist_zero_0 : ce1cHist 0 0 = hs2Vec 1 0 := by
  simp [ce1cHist, ce1cTheta]

private lemma ce1cHist_zero_1 : ce1cHist 0 1 = hs2Vec (3 / 5 : ℝ) (4 / 5 : ℝ) := by
  have hθ : ce1cTheta 1 0 = Real.arccos (3 / 5) := by simp [ce1cTheta]
  change hs2Vec (Real.cos (ce1cTheta 1 0)) (Real.sin (ce1cTheta 1 0)) = _
  rw [hθ, Real.cos_arccos (by norm_num) (by norm_num), Real.sin_arccos]
  have hsq : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]

private lemma ce1cHist_zero_2 : ce1cHist 0 2 = hs2Vec 1 0 := by
  simp [ce1cHist, ce1cTheta]

private lemma ce1cHist_mid (k : Fin 3) : ce1cHist (-(ce1cTau / 2)) k = hs2Vec (-1) 0 := by
  have hθ : ce1cTheta k (-(ce1cTau / 2)) = Real.pi := by
    fin_cases k <;> dsimp [ce1cTheta, ce1cTau] <;> ring
  change hs2Vec (Real.cos (ce1cTheta k (-(ce1cTau / 2))))
    (Real.sin (ce1cTheta k (-(ce1cTau / 2)))) = hs2Vec (-1) 0
  rw [hθ, Real.cos_pi, Real.sin_pi]
  simp

/-- On `HS 2` with `N = 3`, `a ≡ 1`, `Ω ≡ 0`, `κ₀ = 1`, `κ₁ = 0`, and `τ = 1 / 1000`, there exist
a continuous unit-sphere initial history `φ` on `[-τ, 0]` and a global solution `z` to the delayed
LHS system such that at `t = τ / 2 ∈ (0, τ)`, `Real.upperRightDini (ensemblePairDeficit hN z) t`
strictly exceeds the printed quadratic complete-network upper bound and
`deriv (fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2) t` strictly exceeds the printed general-network
pairwise upper bound, proving that `τ ≤ t` is necessary for both differential inequalities. -/
theorem ensemblePairDeficit_dini_and_general_deriv_counterexample_lt_delay :
    ∃ (φ z : ℝ → Ensemble 2 3),
      ContinuousOn φ (Set.Icc (-(1 / 1000 : ℝ)) 0) ∧
      (∀ j : Fin 3, ∀ r ∈ Set.Icc (-(1 / 1000 : ℝ)) 0, ‖φ r j‖ = 1) ∧
      IsGlobalCompleteLHSSol 1 0 φ (1 / 1000) z ∧
      let t : ℝ := (1 / 1000 : ℝ) / 2
      let L : ℝ := ensemblePairDeficit (by decide : 0 < 3) z t
      let C2 : ℝ := completeDelayConst 1 0 3
      let C3 : ℝ := generalEntryDelayConst 1 0 (fun _ _ : Fin 3 ↦ 1)
        (fun _ : Fin 3 ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ))
      0 < t ∧ t < (1 / 1000 : ℝ) ∧ 0 < L ∧
      ¬ (Real.upperRightDini (ensemblePairDeficit (by decide : 0 < 3) z) t ≤
          ((2 * (1 : ℝ) * L ^ 2 +
            (-2 * 1 + 2 * C2 * 1 * (1 / 1000) + 4 * |(0 : ℝ)| +
              2 * C2 * 1 * (1 / 1000) / 3) * L +
            (4 * C2 * |(0 : ℝ)| * (1 / 1000) +
              4 * C2 * (1 / 1000) / 3 * (1 + 2 * |(0 : ℝ)|)) : ℝ) : EReal)) ∧
      HasDerivAt (fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2)
        (deriv (fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2) t) t ∧
      ¬ (deriv (fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2) t ≤
          2 * ‖pairDeficit z 0 1 t‖ *
            omegaOpDiam (fun _ : Fin 3 ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ)) +
          (2 * (1 : ℝ) / 3) * ∑ k : Fin 3,
            |(1 : ℝ) - 1| * (‖pairDeficit z k 0 t‖ + ‖pairDeficit z k 1 t‖ +
              2 * (1 / 1000) * C3) * ‖pairDeficit z 0 1 t‖ +
          (4 * C3 * |(0 : ℝ)| * (1 / 1000) / 3) * (1 + 1) * ‖pairDeficit z 0 1 t‖ -
          (2 * (1 : ℝ) / 3) * ∑ k : Fin 3, ((1 : ℝ) + 1) * ‖pairDeficit z 0 1 t‖ ^ 2 +
          (2 * (1 : ℝ) / 3) * ∑ k : Fin 3,
            ((1 : ℝ) * (‖pairDeficit z k 0 t‖ + (1 / 1000) * C3) +
             (1 : ℝ) * (‖pairDeficit z k 1 t‖ + (1 / 1000) * C3)) * ‖pairDeficit z 0 1 t‖ ^ 2 +
          (2 * C3 * 1 * (1 / 1000) / 3) * (1 + 1) * ‖pairDeficit z 0 1 t‖ +
          (2 * C3 * 1 * (1 / 1000) / 3) * (1 + 1) *
            (‖pairDeficit z 0 1 t‖ ^ 2 + ‖pairDeficit z 0 1 t‖) +
          (4 * |(0 : ℝ)| / 3) * ∑ k : Fin 3,
            ‖pairDeficit z 0 1 t‖ *
              ((1 : ℝ) * (‖pairDeficit z k 0 t‖ + (1 / 1000) * C3) +
               (1 : ℝ) * (‖pairDeficit z k 1 t‖ + (1 / 1000) * C3))) := by
  have hτ_pos : (0 : ℝ) < ce1cTau := by dsimp [ce1cTau]; norm_num
  obtain ⟨z, hz_lhs, -⟩ := existsUnique_isGlobalLHSSol 1 0 (fun _ _ ↦ 1) (fun _ ↦ 0)
    mem_skewAdjoint_zero_ens ce1cHist hτ_pos ce1cHist_continuous.continuousOn
  have hz_comp : IsGlobalCompleteLHSSol 1 0 ce1cHist ce1cTau z :=
    (isGlobalCompleteLHSSol_iff _ _ _ _ _).mpr hz_lhs
  have hφ_norm : ∀ j : Fin 3, ∀ r ∈ Set.Icc (-ce1cTau) 0, ‖ce1cHist r j‖ = 1 :=
    fun j r _ ↦ unit_arc_norm _
  let t : ℝ := (1 / 1000 : ℝ) / 2
  have ht_pos : 0 < t := by dsimp [t]; norm_num
  have ht_lt : t < ce1cTau := by dsimp [t, ce1cTau]; norm_num
  have hnorm_t : ∀ j : Fin 3, ‖z t j‖ = 1 := fun j ↦
    norm_eq_one_of_isGlobalLHSSol 1 0 (fun _ _ ↦ 1) (fun _ ↦ 0) mem_skewAdjoint_zero_ens
      ce1cHist ce1cTau hτ_pos.le hφ_norm hz_lhs j t ht_pos.le
  have hshift_eq : t - ce1cTau = -(ce1cTau / 2) := by dsimp [t, ce1cTau]; ring
  have hinit :=
    ((isGlobalLHSSol_iff 1 0 (fun _ _ ↦ 1) (fun _ ↦ 0) ce1cHist ce1cTau z).mp hz_lhs).1
  have hdel_mem : t - ce1cTau ∈ Set.Icc (-ce1cTau) 0 := by
    rw [hshift_eq]; constructor <;> dsimp [ce1cTau] <;> norm_num
  have hdel : ∀ k : Fin 3, z (t - ce1cTau) k = hs2Vec (-1) 0 := fun k ↦ by
    rw [hinit (t - ce1cTau) hdel_mem, hshift_eq, ce1cHist_mid k]
  have hclose : ∀ j : Fin 3, ‖z t j - ce1cHist 0 j‖ ≤ 1 / 1000 := fun j ↦ by
    have h1 := norm_sub_le_of_isGlobalCompleteLHSSol_zero_k1 hN3 1 ce1cTau zero_le_one hτ_pos.le
      ce1cHist z hφ_norm hz_comp j ht_pos.le
    dsimp [t, ce1cTau] at h1 ⊢
    linarith
  have hL_err : ∀ i j : Fin 3,
      ‖pairDeficit z i j t - (1 - inner ℂ (ce1cHist 0 i) (ce1cHist 0 j))‖ ≤ 2 / 1000 :=
    fun i j ↦ by
      have hsub : pairDeficit z i j t - (1 - inner ℂ (ce1cHist 0 i) (ce1cHist 0 j)) =
          -(inner ℂ (z t i) (z t j) - inner ℂ (ce1cHist 0 i) (ce1cHist 0 j)) := by
        rw [pairDeficit_def]; ring
      rw [hsub, norm_neg]
      exact (norm_inner_sub_inner_le (hnorm_t i)
        (show ‖ce1cHist 0 j‖ = 1 from unit_arc_norm _)).trans (by linarith [hclose i, hclose j])
  have hL01_err : ‖pairDeficit z 0 1 t - (2 / 5 : ℂ)‖ ≤ 2 / 1000 := by
    have h := hL_err 0 1
    rw [ce1cHist_zero_0, ce1cHist_zero_1, inner_hs2Vec] at h
    convert h using 2
    norm_num
  have hL02_le : ‖pairDeficit z 0 2 t‖ ≤ 2 / 1000 := by
    have h := hL_err 0 2
    rw [ce1cHist_zero_0, ce1cHist_zero_2, inner_hs2Vec] at h
    simpa using h
  have hL20_le : ‖pairDeficit z 2 0 t‖ ≤ 2 / 1000 := by
    have hconj : pairDeficit z 2 0 t = starRingEnd ℂ (pairDeficit z 0 2 t) := by
      rw [pairDeficit_def, pairDeficit_def, map_sub, map_one, inner_conj_symm]
    rw [hconj, Complex.norm_conj]
    exact hL02_le
  have hL21_err : ‖pairDeficit z 2 1 t - (2 / 5 : ℂ)‖ ≤ 2 / 1000 := by
    have h := hL_err 2 1
    rw [ce1cHist_zero_2, ce1cHist_zero_1, inner_hs2Vec] at h
    convert h using 2
    norm_num
  have hL01_lo : (398 / 1000 : ℝ) ≤ ‖pairDeficit z 0 1 t‖ := by
    have h := norm_sub_norm_le ((2 / 5 : ℂ)) (pairDeficit z 0 1 t)
    rw [norm_sub_rev, show ‖(2 / 5 : ℂ)‖ = 2 / 5 by norm_num] at h
    linarith [h.trans hL01_err]
  have hL01_hi : ‖pairDeficit z 0 1 t‖ ≤ 402 / 1000 := by
    have h := norm_sub_norm_le (pairDeficit z 0 1 t) (2 / 5 : ℂ)
    rw [show ‖(2 / 5 : ℂ)‖ = 2 / 5 by norm_num] at h
    linarith [h.trans hL01_err]
  have hL21_hi : ‖pairDeficit z 2 1 t‖ ≤ 402 / 1000 := by
    have h := norm_sub_norm_le (pairDeficit z 2 1 t) (2 / 5 : ℂ)
    rw [show ‖(2 / 5 : ℂ)‖ = 2 / 5 by norm_num] at h
    linarith [h.trans hL21_err]
  have hL_all_hi : ∀ p q : Fin 3, ‖pairDeficit z p q t‖ ≤ 402 / 1000 := fun p q ↦ by
    have hdiag : ∀ r : Fin 3, pairDeficit z r r t = 0 := fun r ↦ by
      rw [pairDeficit_def, inner_self_eq_norm_sq_to_K, hnorm_t r]; norm_num
    have hsymm : ∀ r s : Fin 3, ‖pairDeficit z s r t‖ = ‖pairDeficit z r s t‖ := fun r s ↦ by
      have hc : pairDeficit z s r t = starRingEnd ℂ (pairDeficit z r s t) := by
        rw [pairDeficit_def, pairDeficit_def, map_sub, map_one, inner_conj_symm]
      rw [hc, Complex.norm_conj]
    fin_cases p <;> fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [hdiag 0, norm_zero]; norm_num
    · exact hL01_hi
    · exact hL02_le.trans (by norm_num)
    · rw [hsymm 0 1]; exact hL01_hi
    · rw [hdiag 1, norm_zero]; norm_num
    · rw [hsymm 2 1]; exact hL21_hi
    · exact hL20_le.trans (by norm_num)
    · exact hL21_hi
    · rw [hdiag 2, norm_zero]; norm_num
  have hL_hi : ensemblePairDeficit hN3 z t ≤ 402 / 1000 :=
    ensemblePairDeficit_le hN3 hL_all_hi
  have hL_lo : (398 / 1000 : ℝ) ≤ ensemblePairDeficit hN3 z t :=
    hL01_lo.trans (norm_pairDeficit_le hN3 z t 0 1)
  have hL_pos : 0 < ensemblePairDeficit hN3 z t :=
    (by norm_num : (0 : ℝ) < 398 / 1000).trans_le hL_lo
  have hdel_err : ∀ k p : Fin 3,
      ‖delayedPairDeficit z ce1cTau k p t -
        (1 - inner ℂ (hs2Vec (-1) 0) (ce1cHist 0 p))‖ ≤ 1 / 1000 := fun k p ↦ by
    have hsub : delayedPairDeficit z ce1cTau k p t -
        (1 - inner ℂ (hs2Vec (-1) 0) (ce1cHist 0 p)) =
        -inner ℂ (hs2Vec (-1) 0) (z t p - ce1cHist 0 p) := by
      rw [delayedPairDeficit_def, hdel k, inner_sub_right]; ring
    rw [hsub, norm_neg]
    calc ‖inner ℂ (hs2Vec (-1) 0) (z t p - ce1cHist 0 p)‖
        ≤ ‖hs2Vec (-1) 0‖ * ‖z t p - ce1cHist 0 p‖ := norm_inner_le_norm _ _
      _ = ‖z t p - ce1cHist 0 p‖ := by
          rw [norm_hs2Vec_eq_of_sq zero_le_one (by norm_num), one_mul]
      _ ≤ 1 / 1000 := hclose p
  have hdel_p0 : ∀ k : Fin 3, ‖delayedPairDeficit z ce1cTau k 0 t - 2‖ ≤ 1 / 1000 := fun k ↦ by
    have h := hdel_err k 0
    rw [ce1cHist_zero_0, inner_hs2Vec] at h
    convert h using 2; norm_num
  have hdel_p1 : ∀ k : Fin 3, ‖delayedPairDeficit z ce1cTau k 1 t - (8 / 5 : ℂ)‖ ≤ 1 / 1000 :=
    fun k ↦ by
      have h := hdel_err k 1
      rw [ce1cHist_zero_1, inner_hs2Vec] at h
      convert h using 2; norm_num
  have hdel_p2 : ∀ k : Fin 3, ‖delayedPairDeficit z ce1cTau k 2 t - 2‖ ≤ 1 / 1000 := fun k ↦ by
    have h := hdel_err k 2
    rw [ce1cHist_zero_2, inner_hs2Vec] at h
    convert h using 2; norm_num
  have hderiv_pos_pair : ∀ i j : Fin 3,
      ‖pairDeficit z i j t - (2 / 5 : ℂ)‖ ≤ 2 / 1000 →
      (∀ k : Fin 3, ‖delayedPairDeficit z ce1cTau k i t - 2‖ ≤ 1 / 1000) →
      (∀ k : Fin 3, ‖delayedPairDeficit z ce1cTau k j t - (8 / 5 : ℂ)‖ ≤ 1 / 1000) →
      HasDerivAt (fun s ↦ ‖pairDeficit z i j s‖ ^ 2)
        (deriv (fun s ↦ ‖pairDeficit z i j s‖ ^ 2) t) t ∧
      (1 / 10 : ℝ) ≤ deriv (fun s ↦ ‖pairDeficit z i j s‖ ^ 2) t := by
    intro i j hLij_e hdi hdj
    have hLji_e : ‖pairDeficit z j i t - (2 / 5 : ℂ)‖ ≤ 2 / 1000 := by
      have hc : pairDeficit z j i t - (2 / 5 : ℂ) =
          starRingEnd ℂ (pairDeficit z i j t - (2 / 5 : ℂ)) := by
        rw [pairDeficit_def, pairDeficit_def, map_sub, map_sub, map_one, inner_conj_symm,
          map_div₀, map_ofNat, map_ofNat]
      rw [hc, Complex.norm_conj]; exact hLij_e
    have hLij_lo : (398 / 1000 : ℝ) ≤ ‖pairDeficit z i j t‖ := by
      have h := norm_sub_norm_le (2 / 5 : ℂ) (pairDeficit z i j t)
      rw [norm_sub_rev, show ‖(2 / 5 : ℂ)‖ = 2 / 5 by norm_num] at h
      linarith [h.trans hLij_e]
    have hLij_hi : ‖pairDeficit z i j t‖ ≤ 402 / 1000 := by
      have h := norm_sub_norm_le (pairDeficit z i j t) (2 / 5 : ℂ)
      rw [show ‖(2 / 5 : ℂ)‖ = 2 / 5 by norm_num] at h
      linarith [h.trans hLij_e]
    have hd := deriv_sq_complete_k1_zero 1 ce1cTau hτ_pos.le ce1cHist z hφ_norm hz_comp i j ht_pos
    refine ⟨hd.deriv ▸ hd, ?_⟩
    rw [hd.deriv]
    have hterm_re : ∀ k : Fin 3,
        ((2 - starRingEnd ℂ (delayedPairDeficit z ce1cTau k i t) -
            delayedPairDeficit z ce1cTau k j t) * ((‖pairDeficit z i j t‖ ^ 2 : ℝ) : ℂ)).re ≤
          -(1598 / 1000 : ℝ) * ‖pairDeficit z i j t‖ ^ 2 := fun k ↦ by
      have hre : ((2 - starRingEnd ℂ (delayedPairDeficit z ce1cTau k i t) -
          delayedPairDeficit z ce1cTau k j t) * ((‖pairDeficit z i j t‖ ^ 2 : ℝ) : ℂ)).re =
          (2 - (delayedPairDeficit z ce1cTau k i t).re -
            (delayedPairDeficit z ce1cTau k j t).re) * ‖pairDeficit z i j t‖ ^ 2 := by
        simp only [Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.re_ofNat, sub_zero, mul_zero]
      rw [hre]
      have h1 := (abs_re_sub_le_norm_sub _ 2).trans (hdi k)
      have h2 := (abs_re_sub_le_norm_sub _ (8 / 5 : ℂ)).trans (hdj k)
      rw [show (2 : ℂ).re = 2 by norm_num] at h1
      rw [show (8 / 5 : ℂ).re = 8 / 5 by norm_num] at h2
      have hle1 : (1999 / 1000 : ℝ) ≤ (delayedPairDeficit z ce1cTau k i t).re := by
        linarith [(abs_le.mp h1).1]
      have hle2 : (1599 / 1000 : ℝ) ≤ (delayedPairDeficit z ce1cTau k j t).re := by
        linarith [(abs_le.mp h2).1]
      nlinarith [sq_nonneg ‖pairDeficit z i j t‖]
    have hsum_le : ∑ k : Fin 3,
        ((2 - starRingEnd ℂ (delayedPairDeficit z ce1cTau k i t) -
            delayedPairDeficit z ce1cTau k j t) * ((‖pairDeficit z i j t‖ ^ 2 : ℝ) : ℂ)).re ≤
        3 * (-(1598 / 1000 : ℝ) * ‖pairDeficit z i j t‖ ^ 2) := by
      rw [Fin.sum_univ_three]
      linarith [hterm_re 0, hterm_re 1, hterm_re 2]
    have hdiag_ge : -(1620 / 1000 : ℝ) * ‖pairDeficit z i j t‖ ^ 2 - 4 / 1000 ≤
        ((2 - starRingEnd ℂ (delayedPairDeficit z ce1cTau i i t) -
            delayedPairDeficit z ce1cTau j j t) * ((‖pairDeficit z i j t‖ ^ 2 : ℝ) : ℂ) +
          (delayedPairDeficit z ce1cTau j j t - delayedPairDeficit z ce1cTau i j t +
            starRingEnd ℂ (delayedPairDeficit z ce1cTau i i t) -
            starRingEnd ℂ (delayedPairDeficit z ce1cTau j i t)) * pairDeficit z j i t).re := by
      have hre1 : ((2 - starRingEnd ℂ (delayedPairDeficit z ce1cTau i i t) -
          delayedPairDeficit z ce1cTau j j t) * ((‖pairDeficit z i j t‖ ^ 2 : ℝ) : ℂ)).re =
          (2 - (delayedPairDeficit z ce1cTau i i t).re -
            (delayedPairDeficit z ce1cTau j j t).re) * ‖pairDeficit z i j t‖ ^ 2 := by
        simp only [Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.re_ofNat, sub_zero, mul_zero]
      have h1 := (abs_re_sub_le_norm_sub _ 2).trans (hdi i)
      have h2 := (abs_re_sub_le_norm_sub _ (8 / 5 : ℂ)).trans (hdj j)
      rw [show (2 : ℂ).re = 2 by norm_num] at h1
      rw [show (8 / 5 : ℂ).re = 8 / 5 by norm_num] at h2
      have hge1 : -(1620 / 1000 : ℝ) * ‖pairDeficit z i j t‖ ^ 2 ≤
          ((2 - starRingEnd ℂ (delayedPairDeficit z ce1cTau i i t) -
            delayedPairDeficit z ce1cTau j j t) * ((‖pairDeficit z i j t‖ ^ 2 : ℝ) : ℂ)).re := by
        rw [hre1]
        have hcoef : -(1620 / 1000 : ℝ) ≤
            2 - (delayedPairDeficit z ce1cTau i i t).re -
              (delayedPairDeficit z ce1cTau j j t).re := by
          linarith [(abs_le.mp h1).2, (abs_le.mp h2).2]
        exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      set u : ℂ := delayedPairDeficit z ce1cTau j j t - delayedPairDeficit z ce1cTau i j t +
        starRingEnd ℂ (delayedPairDeficit z ce1cTau i i t) -
        starRingEnd ℂ (delayedPairDeficit z ce1cTau j i t)
      have hu : ‖u‖ ≤ 4 / 1000 := by
        have heq : u = (delayedPairDeficit z ce1cTau j j t - 8 / 5) -
            (delayedPairDeficit z ce1cTau i j t - 8 / 5) +
            starRingEnd ℂ (delayedPairDeficit z ce1cTau i i t - 2) -
            starRingEnd ℂ (delayedPairDeficit z ce1cTau j i t - 2) := by
          dsimp [u]; rw [map_sub, map_sub]; norm_num; ring
        rw [heq]
        calc ‖(delayedPairDeficit z ce1cTau j j t - 8 / 5) -
                (delayedPairDeficit z ce1cTau i j t - 8 / 5) +
                starRingEnd ℂ (delayedPairDeficit z ce1cTau i i t - 2) -
                starRingEnd ℂ (delayedPairDeficit z ce1cTau j i t - 2)‖
            ≤ ‖(delayedPairDeficit z ce1cTau j j t - 8 / 5) -
                (delayedPairDeficit z ce1cTau i j t - 8 / 5) +
                starRingEnd ℂ (delayedPairDeficit z ce1cTau i i t - 2)‖ +
              ‖starRingEnd ℂ (delayedPairDeficit z ce1cTau j i t - 2)‖ := norm_sub_le _ _
          _ ≤ (‖(delayedPairDeficit z ce1cTau j j t - 8 / 5) -
                  (delayedPairDeficit z ce1cTau i j t - 8 / 5)‖ +
                ‖starRingEnd ℂ (delayedPairDeficit z ce1cTau i i t - 2)‖) +
              ‖starRingEnd ℂ (delayedPairDeficit z ce1cTau j i t - 2)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ((‖delayedPairDeficit z ce1cTau j j t - 8 / 5‖ +
                  ‖delayedPairDeficit z ce1cTau i j t - 8 / 5‖) +
                ‖delayedPairDeficit z ce1cTau i i t - 2‖) +
              ‖delayedPairDeficit z ce1cTau j i t - 2‖ := by
              rw [Complex.norm_conj, Complex.norm_conj]
              exact add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
          _ ≤ ((1 / 1000 + 1 / 1000) + 1 / 1000) + 1 / 1000 :=
              add_le_add (add_le_add (add_le_add (hdj j) (hdj i)) (hdi i)) (hdi j)
          _ = 4 / 1000 := by norm_num
      have hge2 : -(4 / 1000 : ℝ) ≤ (u * pairDeficit z j i t).re := by
        have hnorm_p : ‖u * pairDeficit z j i t‖ ≤ 4 / 1000 := by
          rw [norm_mul]
          have hLji_le1 : ‖pairDeficit z j i t‖ ≤ 1 := by
            have h : ‖pairDeficit z j i t‖ - 2 / 5 ≤ 2 / 1000 := by
              simpa [show ‖(2 / 5 : ℂ)‖ = 2 / 5 by norm_num] using
                (norm_sub_norm_le (pairDeficit z j i t) (2 / 5 : ℂ)).trans hLji_e
            exact (sub_le_iff_le_add.mp h).trans (by norm_num)
          exact (mul_le_mul hu hLji_le1 (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
        have hre_le := (Complex.abs_re_le_norm (u * pairDeficit z j i t)).trans hnorm_p
        linarith [(abs_le.mp hre_le).1]
      rw [Complex.add_re]; linarith [hge1, hge2]
    have hscalar1 : ∀ x s d : ℝ, 398 / 1000 ≤ x →
        s ≤ 3 * (-(1598 / 1000 : ℝ) * x ^ 2) → -(1620 / 1000 : ℝ) * x ^ 2 - 4 / 1000 ≤ d →
        (1 / 10 : ℝ) ≤ -(2 * (1 : ℝ) / 3) * s + (2 * (1 : ℝ) / 3) * d :=
      fun x s d hx hs hd' ↦ by nlinarith
    exact hscalar1 _ _ _ hLij_lo hsum_le hdiag_ge
  have hd01 := hderiv_pos_pair 0 1 hL01_err hdel_p0 hdel_p1
  have hd21 := hderiv_pos_pair 2 1 hL21_err hdel_p2 hdel_p1
  obtain ⟨p, q, hpq_eq⟩ := exists_eq_ensemblePairDeficit hN3 z t
  have hnorm_symm : ∀ s : ℝ, ∀ r₁ r₂ : Fin 3,
      ‖pairDeficit z r₂ r₁ s‖ = ‖pairDeficit z r₁ r₂ s‖ := fun s r₁ r₂ ↦ by
    have hc : pairDeficit z r₂ r₁ s = starRingEnd ℂ (pairDeficit z r₁ r₂ s) := by
      rw [pairDeficit_def, pairDeficit_def, map_sub, map_one, inner_conj_symm]
    rw [hc, Complex.norm_conj]
  have hpq_deriv_pos : 0 < deriv (fun s ↦ ‖pairDeficit z p q s‖ ^ 2) t ∧
      HasDerivAt (fun s ↦ ‖pairDeficit z p q s‖ ^ 2)
        (deriv (fun s ↦ ‖pairDeficit z p q s‖ ^ 2) t) t := by
    have hdiag0 : ∀ r : Fin 3, ‖pairDeficit z r r t‖ = 0 := fun r ↦ by
      rw [pairDeficit_def, inner_self_eq_norm_sq_to_K, hnorm_t r]; norm_num
    have h10_pos : (0 : ℝ) < 1 / 10 := by norm_num
    fin_cases p <;> fin_cases q <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hpq_eq ⊢
    · exfalso; rw [hdiag0 0] at hpq_eq; linarith
    · exact ⟨h10_pos.trans_le hd01.2, hd01.1⟩
    · exfalso; linarith [(hL_lo.trans_eq hpq_eq).trans hL02_le]
    · have hfun : (fun s ↦ ‖pairDeficit z 1 0 s‖ ^ 2) = fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2 :=
        funext fun s ↦ by rw [hnorm_symm s 0 1]
      exact ⟨by simpa only [hfun] using h10_pos.trans_le hd01.2,
        by simpa only [hfun] using hd01.1⟩
    · exfalso; rw [hdiag0 1] at hpq_eq; linarith
    · have hfun : (fun s ↦ ‖pairDeficit z 1 2 s‖ ^ 2) = fun s ↦ ‖pairDeficit z 2 1 s‖ ^ 2 :=
        funext fun s ↦ by rw [hnorm_symm s 2 1]
      exact ⟨by simpa only [hfun] using h10_pos.trans_le hd21.2,
        by simpa only [hfun] using hd21.1⟩
    · exfalso; linarith [(hL_lo.trans_eq hpq_eq).trans hL20_le]
    · exact ⟨h10_pos.trans_le hd21.2, hd21.1⟩
    · exfalso; rw [hdiag0 2] at hpq_eq; linarith
  have hdini_nonneg : (0 : EReal) ≤ Real.upperRightDini (ensemblePairDeficit hN3 z) t := by
    have hderiv_norm : HasDerivAt (fun s ↦ ‖pairDeficit z p q s‖)
        (deriv (fun s ↦ ‖pairDeficit z p q s‖ ^ 2) t / (2 * ensemblePairDeficit hN3 z t)) t := by
      have hsqrt := hpq_deriv_pos.2.sqrt (sq_pos_of_pos (hpq_eq ▸ hL_pos)).ne'
      have hfun : (fun s ↦ Real.sqrt (‖pairDeficit z p q s‖ ^ 2)) =
          fun s ↦ ‖pairDeficit z p q s‖ := funext fun s ↦ Real.sqrt_sq (norm_nonneg _)
      rw [hfun, Real.sqrt_sq (norm_nonneg _), ← hpq_eq] at hsqrt
      exact hsqrt
    have hpos_slope : 0 < deriv (fun s ↦ ‖pairDeficit z p q s‖ ^ 2) t /
        (2 * ensemblePairDeficit hN3 z t) :=
      div_pos hpq_deriv_pos.1 (mul_pos zero_lt_two hL_pos)
    have htend := hderiv_norm.tendsto_slope_zero_right
    have hev_pos : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        0 < h⁻¹ • (‖pairDeficit z p q (t + h)‖ - ‖pairDeficit z p q t‖) :=
      htend.eventually (Ioi_mem_nhds hpos_slope)
    have hcont_sub : Tendsto (fun y : ℝ ↦ y - t) (𝓝[>] t) (𝓝 0) := by
      have hc : ContinuousAt (fun y : ℝ ↦ y - t) t := continuousAt_id.sub continuousAt_const
      simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hmap : Tendsto (fun y : ℝ ↦ y - t) (𝓝[>] t) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hcont_sub, eventually_of_mem self_mem_nhdsWithin fun y hy ↦ sub_pos.mpr hy⟩
    have hev_ge : ∀ᶠ y in 𝓝[>] t,
        ensemblePairDeficit hN3 z t ≤ ensemblePairDeficit hN3 z y := by
      filter_upwards [hmap.eventually hev_pos, self_mem_nhdsWithin] with y hy_pos (hyt : t < y)
      rw [smul_eq_mul] at hy_pos
      have hsub_pos : 0 < y - t := sub_pos.mpr hyt
      have hdiff_pos : 0 < ‖pairDeficit z p q (t + (y - t))‖ - ‖pairDeficit z p q t‖ := by
        by_contra hle
        have hprod : (y - t)⁻¹ * (‖pairDeficit z p q (t + (y - t))‖ - ‖pairDeficit z p q t‖) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hsub_pos.le) (not_lt.mp hle)
        linarith
      rw [add_sub_cancel] at hdiff_pos
      calc ensemblePairDeficit hN3 z t = ‖pairDeficit z p q t‖ := hpq_eq
        _ ≤ ‖pairDeficit z p q y‖ := by linarith
        _ ≤ ensemblePairDeficit hN3 z y := norm_pairDeficit_le hN3 z y p q
    exact Real.nonneg_upperRightDini_of_frequently_ge hev_ge.frequently
  have hc2 : completeDelayConst 1 0 3 = 4 / 3 := by
    rw [completeDelayConst_def]; norm_num
  have hc3 : generalEntryDelayConst 1 0 (fun _ _ : Fin 3 ↦ 1)
      (fun _ : Fin 3 ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ)) = 4 / 3 := by
    rw [generalEntryDelayConst_def]
    have hsup0 : ((Finset.univ.sup
        (fun _ : Fin 3 ↦ ‖Matrix.entryMaxNorm ((0 : Matrix (Fin 2) (Fin 2) ℂ).map norm)‖₊) :
        ℝ≥0) : ℝ) = 0 := by
      have hzero : Matrix.entryMaxNorm ((0 : Matrix (Fin 2) (Fin 2) ℂ).map norm) = 0 := by
        simp
      rw [hzero]
      have hle : Finset.univ.sup (fun _ : Fin 3 ↦ ‖(0 : ℝ)‖₊) ≤ 0 :=
        Finset.sup_le fun _ _ ↦ by simp
      exact NNReal.coe_eq_zero.mpr (le_antisymm hle bot_le)
    have hmax1 : Matrix.entryMaxNorm (Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ)) = 1 := by
      refine le_antisymm
        ((Matrix.entryMaxNorm_le_iff _).mpr ⟨zero_le_one, fun _ _ ↦ by norm_num⟩) ?_
      simpa using Matrix.abs_entry_le_entryMaxNorm (Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ)) 0 0
    rw [hsup0, hmax1]; norm_num
  have hω0 : omegaOpDiam (fun _ : Fin 3 ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
    rw [omegaOpDiam_def]
    have hle : Finset.univ.sup (fun _ : Fin 3 × Fin 3 ↦
        ‖((0 : Matrix (Fin 2) (Fin 2) ℂ) - 0).toEuclideanLin.toContinuousLinearMap‖₊) ≤ 0 :=
      Finset.sup_le fun _ _ ↦ by simp
    exact NNReal.coe_eq_zero.mpr (le_antisymm hle bot_le)
  refine ⟨ce1cHist, z, ce1cHist_continuous.continuousOn, hφ_norm, hz_comp, ht_pos, ht_lt, hL_pos,
    ?_, hd01.1, ?_⟩
  · intro hle
    have h0le := EReal.coe_le_coe_iff.mp (hdini_nonneg.trans hle)
    change (0 : ℝ) ≤ 2 * 1 * ensemblePairDeficit hN3 z t ^ 2 +
      (-2 * 1 + 2 * completeDelayConst 1 0 3 * 1 * (1 / 1000) + 4 * |(0 : ℝ)| +
        2 * completeDelayConst 1 0 3 * 1 * (1 / 1000) / 3) * ensemblePairDeficit hN3 z t +
      (4 * completeDelayConst 1 0 3 * |(0 : ℝ)| * (1 / 1000) +
        4 * completeDelayConst 1 0 3 * (1 / 1000) / 3 * (1 + 2 * |(0 : ℝ)|)) at h0le
    rw [hc2] at h0le
    simp only [abs_zero, mul_zero, zero_mul, add_zero, zero_add] at h0le
    have hscalar2 : ∀ x : ℝ, 398 / 1000 ≤ x → x ≤ 402 / 1000 →
        ¬ (0 ≤ 2 * 1 * x ^ 2 + (-2 * 1 + 2 * (4 / 3) * 1 * (1 / 1000) +
          2 * (4 / 3) * 1 * (1 / 1000) / 3) * x + 4 * (4 / 3) * (1 / 1000) / 3 * 1) :=
      fun x hx1 hx2 h0 ↦ by nlinarith
    exact hscalar2 _ hL_lo hL_hi h0le
  · intro hle
    let C3_0 := generalEntryDelayConst 1 0 (fun _ _ : Fin 3 ↦ 1)
      (fun _ : Fin 3 ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ))
    change deriv (fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2) t ≤
      2 * ‖pairDeficit z 0 1 t‖ * omegaOpDiam (fun _ : Fin 3 ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ)) +
      (2 * (1 : ℝ) / 3) * ∑ k : Fin 3,
        |(1 : ℝ) - 1| * (‖pairDeficit z k 0 t‖ + ‖pairDeficit z k 1 t‖ + 2 * (1 / 1000) * C3_0) *
          ‖pairDeficit z 0 1 t‖ +
      (4 * C3_0 * |(0 : ℝ)| * (1 / 1000) / 3) * (1 + 1) * ‖pairDeficit z 0 1 t‖ -
      (2 * (1 : ℝ) / 3) * ∑ k : Fin 3, ((1 : ℝ) + 1) * ‖pairDeficit z 0 1 t‖ ^ 2 +
      (2 * (1 : ℝ) / 3) * ∑ k : Fin 3,
        ((1 : ℝ) * (‖pairDeficit z k 0 t‖ + (1 / 1000) * C3_0) +
         (1 : ℝ) * (‖pairDeficit z k 1 t‖ + (1 / 1000) * C3_0)) * ‖pairDeficit z 0 1 t‖ ^ 2 +
      (2 * C3_0 * 1 * (1 / 1000) / 3) * (1 + 1) * ‖pairDeficit z 0 1 t‖ +
      (2 * C3_0 * 1 * (1 / 1000) / 3) * (1 + 1) *
        (‖pairDeficit z 0 1 t‖ ^ 2 + ‖pairDeficit z 0 1 t‖) +
      (4 * |(0 : ℝ)| / 3) * ∑ k : Fin 3,
        ‖pairDeficit z 0 1 t‖ *
          ((1 : ℝ) * (‖pairDeficit z k 0 t‖ + (1 / 1000) * C3_0) +
           (1 : ℝ) * (‖pairDeficit z k 1 t‖ + (1 / 1000) * C3_0)) at hle
    have hc3' : C3_0 = 4 / 3 := hc3
    rw [hω0, hc3'] at hle
    simp only [sub_self, abs_zero, mul_zero, zero_mul, zero_div, Finset.sum_const_zero, add_zero,
      one_mul, mul_one] at hle
    have hsum1 : ∑ _k : Fin 3, ((1 : ℝ) + 1) * ‖pairDeficit z 0 1 t‖ ^ 2 =
        6 * ‖pairDeficit z 0 1 t‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsum2 : ∑ k : Fin 3,
        (‖pairDeficit z k 0 t‖ + 1 / 1000 * (4 / 3) +
          (‖pairDeficit z k 1 t‖ + 1 / 1000 * (4 / 3))) * ‖pairDeficit z 0 1 t‖ ^ 2 ≤
        3 * ((402 / 1000 + 1 / 1000 * (4 / 3) + (402 / 1000 + 1 / 1000 * (4 / 3))) *
          ‖pairDeficit z 0 1 t‖ ^ 2) := by
      refine (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
        (add_le_add (add_le_add (hL_all_hi k 0) le_rfl)
          (add_le_add (hL_all_hi k 1) le_rfl)) (sq_nonneg _)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hsum1] at hle
    have hmul2 := mul_le_mul_of_nonneg_left hsum2 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hscalar3 : ∀ x s d01 : ℝ, 398 / 1000 ≤ x → x ≤ 402 / 1000 → (1 / 10 : ℝ) ≤ d01 →
        (2 / 3 : ℝ) * s ≤
          (2 / 3 : ℝ) * (3 * ((402 / 1000 + 1 / 1000 * (4 / 3) +
            (402 / 1000 + 1 / 1000 * (4 / 3))) * x ^ 2)) →
        ¬ (d01 ≤ 0 - (2 / 3 : ℝ) * (6 * x ^ 2) + (2 / 3 : ℝ) * s +
          (2 * (4 / 3) * (1 / 1000) / 3) * (1 + 1) * x +
          (2 * (4 / 3) * (1 / 1000) / 3) * (1 + 1) * (x ^ 2 + x)) :=
      fun x s d01 hx1 hx2 hd01_ge hs hd_le ↦ by nlinarith
    exact hscalar3 _ _ _ hL01_lo hL01_hi hd01.2 hmul2 hle

/-! ### 2. Counterexample for `Lemma L3.3` on `(0, 2τ)` -/

private noncomputable def ce3Tau : ℝ := 1 / 1000

private noncomputable def ce3Hist (r : ℝ) : Ensemble 2 3 :=
  fun _ ↦ hs2Vec (Real.cos (2 * Real.pi * r / ce3Tau)) (Real.sin (2 * Real.pi * r / ce3Tau))

private lemma ce3Hist_continuous : Continuous ce3Hist :=
  continuous_pi fun _ ↦
    unit_arc_continuous _ ((continuous_const.mul continuous_id).div_const _)

private lemma ce3Hist_norm (r : ℝ) (j : Fin 3) : ‖ce3Hist r j‖ = 1 :=
  unit_arc_norm _

private lemma ce3Hist_zero (j : Fin 3) : ce3Hist 0 j = hs2Vec 1 0 := by
  simp [ce3Hist]

private lemma ce3Hist_neg_three_quarter (j : Fin 3) :
    ce3Hist (-(3 * ce3Tau / 4)) j = hs2Vec 0 1 := by
  have hτ_ne : ce3Tau ≠ 0 := by dsimp [ce3Tau]; norm_num
  have hθ : 2 * Real.pi * (-(3 * ce3Tau / 4)) / ce3Tau = -(3 * Real.pi / 2) := by
    field_simp [hτ_ne]; ring
  have hcos : Real.cos (-(3 * Real.pi / 2)) = 0 := by
    rw [Real.cos_neg, show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hsin : Real.sin (-(3 * Real.pi / 2)) = 1 := by
    rw [Real.sin_neg, show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two, neg_neg]
  change hs2Vec (Real.cos (2 * Real.pi * (-(3 * ce3Tau / 4)) / ce3Tau))
    (Real.sin (2 * Real.pi * (-(3 * ce3Tau / 4)) / ce3Tau)) = hs2Vec 0 1
  rw [hθ, hcos, hsin]
  simp

private lemma hs2Vec_real_smul_decomp (a b : ℝ) :
    (a • hs2Vec 1 0 + b • hs2Vec 0 1 : HS 2) = hs2Vec (a : ℂ) (b : ℂ) := by
  ext i
  fin_cases i <;> simp [Complex.real_smul]

private lemma hasDerivAt_ce3Hist_neg_three_quarter :
    HasDerivAt (fun r ↦ ce3Hist r 0)
      (hs2Vec ((-(2 * Real.pi / ce3Tau) : ℝ) : ℂ) 0) (-(3 * ce3Tau / 4)) := by
  have hτ_ne : ce3Tau ≠ 0 := by dsimp [ce3Tau]; norm_num
  have hθ : 2 * Real.pi * (-(3 * ce3Tau / 4)) / ce3Tau = -(3 * Real.pi / 2) := by
    field_simp [hτ_ne]; ring
  have hcos : Real.cos (-(3 * Real.pi / 2)) = 0 := by
    rw [Real.cos_neg, show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hsin : Real.sin (-(3 * Real.pi / 2)) = 1 := by
    rw [Real.sin_neg, show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two, neg_neg]
  have hd_ang : HasDerivAt (fun r ↦ 2 * Real.pi * r / ce3Tau)
      (2 * Real.pi / ce3Tau) (-(3 * ce3Tau / 4)) := by
    have h1 := ((hasDerivAt_id (-(3 * ce3Tau / 4))).const_mul (2 * Real.pi)).div_const ce3Tau
    simpa [mul_one] using h1
  have hd_cos : HasDerivAt (fun r ↦ Real.cos (2 * Real.pi * r / ce3Tau))
      (-(2 * Real.pi / ce3Tau)) (-(3 * ce3Tau / 4)) := by
    refine hd_ang.cos.congr_deriv ?_
    rw [hθ, hsin]; ring
  have hd_sin : HasDerivAt (fun r ↦ Real.sin (2 * Real.pi * r / ce3Tau))
      0 (-(3 * ce3Tau / 4)) := by
    refine hd_ang.sin.congr_deriv ?_
    rw [hθ, hcos]; ring
  have hd_sum : HasDerivAt (fun r ↦ ce3Hist r 0)
      (-(2 * Real.pi / ce3Tau) • hs2Vec 1 0 + (0 : ℝ) • hs2Vec 0 1) (-(3 * ce3Tau / 4)) := by
    have h1 := (hd_cos.smul_const (hs2Vec 1 0)).add (hd_sin.smul_const (hs2Vec 0 1))
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    exact (hs2Vec_real_smul_decomp _ _).symm
  refine hd_sum.congr_deriv ?_
  simpa using hs2Vec_real_smul_decomp (-(2 * Real.pi / ce3Tau)) 0

/-- On `HS 2` with `N = 3`, `κ₀ = 1`, `κ₁ = -1 / 2`, and `τ = 1 / 1000`, extending a rotating
unit-circle history `φ(r) = (cos(2πr/τ), sin(2πr/τ))` smoothly to `r ≤ 0` and solving the
Stuart–Landau delayed LHS system for `r ≥ 0` yields a global solution `z` such that at
`t = τ / 4 ∈ (0, 2τ)`, `Real.upperRightDini (delayedEnsembleDiam hN z τ) t ≥ 2000`, strictly
exceeding the printed right-hand side of `Lemma L3.3` (`< 5`). Thus `2 * τ ≤ t` is necessary. -/
theorem sl_dini_counterexample_lt_delay :
    ∃ (φ z : ℝ → Ensemble 2 3),
      ContinuousOn φ (Set.Icc (-(1 / 1000 : ℝ)) 0) ∧
      (∀ j : Fin 3, ∀ r ∈ Set.Icc (-(1 / 1000 : ℝ)) 0, ‖φ r j‖ = 1) ∧
      IsGlobalSLLHSSol 1 φ (1 / 1000) z ∧
      let t : ℝ := (1 / 1000 : ℝ) / 4
      0 < t ∧ t < 2 * (1 / 1000 : ℝ) ∧
      ¬ (Real.upperRightDini (delayedEnsembleDiam (by decide : 0 < 3) z (1 / 1000)) t ≤
          ((1 * ‖ensembleCenter (z (t - 1 / 1000)) - ensembleCenter (z (t - 2 * (1 / 1000)))‖ -
            (1 / 2 : ℝ) * delayedEnsembleDiam (by decide : 0 < 3) z (1 / 1000) t *
              (2 - delayedEnsembleDiam (by decide : 0 < 3) z (1 / 1000) t ^ 2 / 2 -
                delayedEnsembleDiam (by decide : 0 < 3) z (1 / 1000) (t - 1 / 1000) ^ 2 / 2) +
            (4 * (1 : ℝ) ^ 2 * (1 / 1000) * ((3 : ℝ) + 1) / (3 : ℝ) ^ 2) *
              sSup (delayedEnsembleDiam (by decide : 0 < 3) z (1 / 1000) ''
                Set.Ioo (t - 2 * (1 / 1000)) t) : ℝ) : EReal)) := by
  have hτ_pos : (0 : ℝ) < ce3Tau := by dsimp [ce3Tau]; norm_num
  obtain ⟨z_sol, hz_sol_lhs, -⟩ := existsUnique_isGlobalLHSSol 1 (-1 / 2) (fun _ _ ↦ 1)
    (fun _ ↦ 0) mem_skewAdjoint_zero_ens ce3Hist hτ_pos ce3Hist_continuous.continuousOn
  have hz_sol_iff :=
    (isGlobalLHSSol_iff 1 (-1 / 2) (fun _ _ ↦ 1) (fun _ ↦ 0) ce3Hist ce3Tau z_sol).mp hz_sol_lhs
  have hz_sol_symm : ∀ r : ℝ, -ce3Tau ≤ r → ∀ j : Fin 3, z_sol r j = z_sol r 0 := by
    intro r hr j
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 j
    let z_perm : ℝ → Ensemble 2 3 := fun s i ↦ z_sol s (σ i)
    have hσ_invol : ∀ x : Fin 3, σ (σ x) = x := fun x ↦ by
      fin_cases j <;> fin_cases x <;> decide
    have hz_perm_lhs : IsGlobalLHSSol 1 (-1 / 2) (fun _ _ ↦ 1) (fun _ ↦ 0) ce3Hist ce3Tau
        z_perm := by
      rw [isGlobalLHSSol_iff]
      refine ⟨fun s hs ↦ funext fun i ↦ ?_, fun i ↦ hz_sol_iff.2.1 (σ i), fun i s hs ↦ ?_⟩
      · change z_sol s (σ i) = ce3Hist s i
        rw [hz_sol_iff.1 s hs]; rfl
      · refine (hz_sol_iff.2.2 (σ i) s hs).congr_deriv ?_
        simp only [lhsRHS_apply, map_zero, LinearMap.zero_apply, zero_add, Complex.ofReal_one,
          one_smul]
        congr 1
        · congr 1
          exact Finset.sum_equiv σ
            (fun k ↦ by
              simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_iff_not]
              exact ⟨fun h ↦ by rw [h, hσ_invol i], fun h ↦ by rw [← h, hσ_invol k]⟩)
            (fun k _ ↦ by dsimp [z_perm]; rw [hσ_invol k])
        · congr 1
          exact Finset.sum_equiv σ
            (fun k ↦ by
              simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_iff_not]
              exact ⟨fun h ↦ by rw [h, hσ_invol i], fun h ↦ by rw [← h, hσ_invol k]⟩)
            (fun k _ ↦ by dsimp [z_perm]; rw [hσ_invol k])
    have heq := eqOn_of_isGlobalLHSSol 1 (-1 / 2) (fun _ _ ↦ 1) (fun _ ↦ 0) ce3Hist hτ_pos
      hz_perm_lhs hz_sol_lhs hr
    have heq0 : z_perm r 0 = z_sol r 0 := congr_fun heq 0
    simpa [z_perm, σ] using heq0
  let z : ℝ → Ensemble 2 3 := fun s ↦ if s ≤ 0 then ce3Hist s else z_sol s
  have hz_neg_eq : ∀ s : ℝ, s ≤ 0 → z s = ce3Hist s := fun s hs ↦ by
    dsimp [z]; exact ite_eq_left_iff.mpr fun h ↦ (h hs).elim
  have hz_pos_eq : ∀ s : ℝ, 0 < s → z s = z_sol s := fun s hs ↦ by
    dsimp [z]; exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hs h).elim
  have hz_eq_sol : ∀ s : ℝ, -ce3Tau ≤ s → z s = z_sol s := fun s hs ↦ by
    rcases le_or_gt s 0 with hs0 | hs0
    · exact (hz_neg_eq s hs0).trans (hz_sol_iff.1 s ⟨hs, hs0⟩).symm
    · exact hz_pos_eq s hs0
  have hz_lhs : IsGlobalLHSSol 1 (-1 / 2) (fun _ _ ↦ 1) (fun _ ↦ 0) ce3Hist ce3Tau z := by
    rw [isGlobalLHSSol_iff]
    refine ⟨fun s hs ↦ hz_neg_eq s hs.2, fun j ↦ ?_, fun j s hs ↦ ?_⟩
    · exact (hz_sol_iff.2.1 j).congr fun s hs ↦ congr_fun (hz_eq_sol s hs) j
    · have hev : (fun u ↦ z u j) =ᶠ[𝓝 s] fun u ↦ z_sol u j := by
        filter_upwards [Ioi_mem_nhds hs] with u (hu : 0 < u)
        exact congr_fun (hz_pos_eq u hu) j
      have hderiv := (hz_sol_iff.2.2 j s hs).congr_of_eventuallyEq hev
      rwa [← hz_eq_sol s (by linarith [hs.out, hτ_pos]),
        ← hz_eq_sol (s - ce3Tau) (by linarith [hs.out])] at hderiv
  have hz_sl : IsGlobalSLLHSSol 1 ce3Hist ce3Tau z := by
    rw [isGlobalSLLHSSol_iff]
    have hz_iff := (isGlobalLHSSol_iff 1 (-1 / 2) (fun _ _ ↦ 1) (fun _ ↦ 0) ce3Hist ce3Tau z).mp
      hz_lhs
    refine ⟨hz_iff.1, hz_iff.2.1, fun j s hs ↦ ?_⟩
    have hnorm : ∀ k : Fin 3, ‖z s k‖ = 1 := fun k ↦
      norm_eq_one_of_isGlobalLHSSol 1 (-1 / 2) (fun _ _ ↦ 1) (fun _ ↦ 0)
        mem_skewAdjoint_zero_ens ce3Hist ce3Tau hτ_pos.le (fun m r _ ↦ ce3Hist_norm r m)
        hz_lhs k s hs.le
    have heq := congr_fun (lhsRHS_sl_eq_slRHS 1 hnorm (zτ := z (s - ce3Tau))) j
    rw [show -(1 : ℝ) / 2 = -1 / 2 by ring] at heq
    rw [← heq]
    exact hz_iff.2.2 j s hs
  have hz_norm_all : ∀ r : ℝ, ∀ j : Fin 3, ‖z r j‖ = 1 := fun r j ↦ by
    rcases le_or_gt r 0 with hr | hr
    · rw [hz_neg_eq r hr]; exact ce3Hist_norm r j
    · exact norm_eq_one_of_isGlobalSLLHSSol 1 ce3Hist ce3Tau hτ_pos.le
        (fun m s _ ↦ ce3Hist_norm s m) hz_sl j r hr.le
  have hz_symm_all : ∀ r : ℝ, ∀ j : Fin 3, z r j = z r 0 := fun r j ↦ by
    rcases le_or_gt r 0 with hr | hr
    · rw [hz_neg_eq r hr]; rfl
    · have h1 := congr_fun (hz_eq_sol r (by linarith)) j
      have h2 := congr_fun (hz_eq_sol r (by linarith)) 0
      rw [h1, h2]
      exact hz_sol_symm r (by linarith) j
  have hdiam_eq_pair : ∀ r : ℝ, delayedEnsembleDiam hN3 z ce3Tau r = ‖z r 0 - z (r - ce3Tau) 0‖ :=
    fun r ↦ le_antisymm
      (delayedEnsembleDiam_le hN3 fun i j ↦ by
        rw [hz_symm_all r i, hz_symm_all (r - ce3Tau) j])
      (norm_sub_delayed_le_delayedEnsembleDiam hN3 z ce3Tau r 0 0)
  let t : ℝ := ce3Tau / 4
  have ht_pos : 0 < t := by dsimp [t, ce3Tau]; norm_num
  have ht_lt_tau : t < ce3Tau := by dsimp [t, ce3Tau]; norm_num
  have ht_lt_two_tau : t < 2 * ce3Tau := by dsimp [t, ce3Tau]; norm_num
  have hshift_eq : t - ce3Tau = -(3 * ce3Tau / 4) := by dsimp [t, ce3Tau]; ring
  have hv_cont_eq : delayedEnsembleDiam hN3 z ce3Tau =ᶠ[𝓝 t]
      fun s ↦ ‖z s 0 - ce3Hist (s - ce3Tau) 0‖ := by
    filter_upwards [Ioo_mem_nhds ht_pos ht_lt_tau] with s hs
    rw [hdiam_eq_pair s, hz_neg_eq (s - ce3Tau) (by linarith [hs.2])]
  have hz_t_deriv : HasDerivAt (fun s ↦ z s 0) (slRHS 1 (z t) (z (t - ce3Tau)) 0) t :=
    ((isGlobalSLLHSSol_iff 1 ce3Hist ce3Tau z).mp hz_sl).2.2 0 t ht_pos
  have hhist_t_deriv :
      HasDerivAt (fun s ↦ ce3Hist (s - ce3Tau) 0)
        (hs2Vec ((-(2 * Real.pi / ce3Tau) : ℝ) : ℂ) 0) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - ce3Tau) 1 t := (hasDerivAt_id t).sub_const ce3Tau
    have hg : HasDerivAt (fun r ↦ ce3Hist r 0)
        (hs2Vec ((-(2 * Real.pi / ce3Tau) : ℝ) : ℂ) 0) (t - ce3Tau) := by
      simpa [hshift_eq] using hasDerivAt_ce3Hist_neg_three_quarter
    simpa [Function.comp_def] using hg.hasFDerivAt.comp_hasDerivAt t hsub
  have hv_deriv := hz_t_deriv.sub hhist_t_deriv
  have hz_del_t : z (t - ce3Tau) 0 = hs2Vec 0 1 := by
    rw [hz_neg_eq (t - ce3Tau) (by linarith), hshift_eq, ce3Hist_neg_three_quarter]
  have hz_t_close : ‖z t 0 - hs2Vec 1 0‖ ≤ 1 / 2000 := by
    have h0 : z 0 0 = hs2Vec 1 0 := by rw [hz_neg_eq 0 le_rfl, ce3Hist_zero]
    have h1 := norm_sub_le_mul_generalOpDelayConst 1 (-1 / 2) (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one)
      (fun _ ↦ 0) mem_skewAdjoint_zero_ens ce3Hist ce3Tau hτ_pos.le (by norm_num)
      (fun m r _ ↦ ce3Hist_norm r m) hz_lhs 0 le_rfl ht_pos.le
    rw [sub_zero, h0] at h1
    have hC : generalOpDelayConst 1 (-1 / 2) (fun _ _ : Fin 3 ↦ (1 : ℝ))
        (fun _ : Fin 3 ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ)) = 2 := by
      rw [generalOpDelayConst_def]
      have hsup0 : ((Finset.univ.sup (fun _ : Fin 3 ↦
          ‖(0 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin.toContinuousLinearMap‖₊) : ℝ≥0) : ℝ) =
          0 := by
        have hle : Finset.univ.sup (fun _ : Fin 3 ↦
            ‖(0 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin.toContinuousLinearMap‖₊) ≤ 0 :=
          Finset.sup_le fun _ _ ↦ by simp
        exact NNReal.coe_eq_zero.mpr (le_antisymm hle bot_le)
      have hmax1 : Matrix.entryMaxNorm (Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ)) = 1 := by
        refine le_antisymm
          ((Matrix.entryMaxNorm_le_iff _).mpr ⟨zero_le_one, fun _ _ ↦ by norm_num⟩) ?_
        simpa using Matrix.abs_entry_le_entryMaxNorm (Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ)) 0 0
      rw [hsup0, hmax1]; norm_num
    rw [hC] at h1
    dsimp [t, ce3Tau] at h1 ⊢
    linarith
  have he01_norm_sq : ‖hs2Vec 1 0 - hs2Vec 0 1‖ ^ 2 = 2 := by
    rw [hs2Vec_sub, norm_sq_hs2Vec]; norm_num
  have he01_lo : (14 / 10 : ℝ) ≤ ‖hs2Vec 1 0 - hs2Vec 0 1‖ := by
    nlinarith [norm_nonneg (hs2Vec 1 0 - hs2Vec 0 1), he01_norm_sq]
  have he01_hi : ‖hs2Vec 1 0 - hs2Vec 0 1‖ ≤ 142 / 100 := by
    nlinarith [norm_nonneg (hs2Vec 1 0 - hs2Vec 0 1), he01_norm_sq]
  set vt : HS 2 := z t 0 - ce3Hist (t - ce3Tau) 0
  have hvt_eq : vt = z t 0 - hs2Vec 0 1 := by
    dsimp [vt]; rw [hshift_eq, ce3Hist_neg_three_quarter]
  have hvt_split : vt = (hs2Vec 1 0 - hs2Vec 0 1) + (z t 0 - hs2Vec 1 0) := by
    rw [hvt_eq]; abel
  have hvt_lo : (1 : ℝ) ≤ ‖vt‖ := by
    have htri := norm_sub_norm_le (hs2Vec 1 0 - hs2Vec 0 1) (-(z t 0 - hs2Vec 1 0))
    rw [sub_neg_eq_add, ← hvt_split, norm_neg] at htri
    linarith [htri, he01_lo, hz_t_close]
  have hvt_hi : ‖vt‖ ≤ 3 / 2 := by
    have htri := norm_add_le (hs2Vec 1 0 - hs2Vec 0 1) (z t 0 - hs2Vec 1 0)
    rw [← hvt_split] at htri
    linarith [htri, he01_hi, hz_t_close]
  have hz_rhs_norm : ‖slRHS 1 (z t) (z (t - ce3Tau)) 0‖ ≤ 2 := by
    rw [slRHS_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / (3 : ℕ))]
    have hsum : ‖∑ k ∈ Finset.univ.erase 0, (z (t - ce3Tau) k -
        ((Complex.re (inner ℂ (z (t - ce3Tau) k) (z t 0)) : ℝ) : ℂ) • z t 0)‖ ≤ 4 := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k ∈ (Finset.univ.erase (0 : Fin 3)), ‖z (t - ce3Tau) k -
          ((Complex.re (inner ℂ (z (t - ce3Tau) k) (z t 0)) : ℝ) : ℂ) • z t 0‖ ≤ 2 := fun k _ ↦ by
        refine (norm_sub_le _ _).trans ?_
        rw [hz_norm_all (t - ce3Tau) k, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          hz_norm_all t 0, mul_one]
        have hre : |(inner ℂ (z (t - ce3Tau) k) (z t 0)).re| ≤ 1 :=
          (Complex.abs_re_le_norm _).trans
            ((norm_inner_le_norm _ _).trans
              (by rw [hz_norm_all (t - ce3Tau) k, hz_norm_all t 0, mul_one]))
        linarith
      have hcard : (Finset.univ.erase (0 : Fin 3)).card = 2 := by decide
      calc ∑ k ∈ Finset.univ.erase 0, ‖z (t - ce3Tau) k -
              ((Complex.re (inner ℂ (z (t - ce3Tau) k) (z t 0)) : ℝ) : ℂ) • z t 0‖
          ≤ ∑ _k ∈ Finset.univ.erase (0 : Fin 3), (2 : ℝ) := Finset.sum_le_sum hterm
        _ = 4 := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
    have hdiv : (1 : ℝ) / (3 : ℕ) * 4 ≤ 2 := by norm_num
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans hdiv
  have hpi_ge2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hderiv_re_lo : 2000 * ‖vt‖ ≤
      (inner ℂ vt (slRHS 1 (z t) (z (t - ce3Tau)) 0 -
        hs2Vec ((-(2 * Real.pi / ce3Tau) : ℝ) : ℂ) 0)).re := by
    let w : HS 2 := hs2Vec (((2 * Real.pi / ce3Tau : ℝ)) : ℂ) 0
    have hw_eq : -hs2Vec ((-(2 * Real.pi / ce3Tau) : ℝ) : ℂ) 0 = w := by
      ext i; fin_cases i <;> simp [w]
    have hmain : (inner ℂ (hs2Vec 1 0 - hs2Vec 0 1) w).re = 2 * Real.pi / ce3Tau := by
      rw [inner_sub_left, inner_hs2Vec, inner_hs2Vec]
      simp
    have hw_norm : ‖w‖ = 2 * Real.pi / ce3Tau := by
      refine norm_hs2Vec_eq_of_sq (by positivity) ?_
      simp [Complex.norm_real, abs_of_pos hτ_pos]
    have herr1 : |(inner ℂ (z t 0 - hs2Vec 1 0) w).re| ≤ Real.pi := by
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [hw_norm]
      have h1 : ‖z t 0 - hs2Vec 1 0‖ * (2 * Real.pi / ce3Tau) ≤
          (1 / 2000 : ℝ) * (2 * Real.pi / ce3Tau) :=
        mul_le_mul_of_nonneg_right hz_t_close (by positivity)
      refine h1.trans_eq ?_
      dsimp [ce3Tau]; ring
    have herr2 : |(inner ℂ vt (slRHS 1 (z t) (z (t - ce3Tau)) 0)).re| ≤ 3 := by
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      nlinarith [norm_nonneg vt, norm_nonneg (slRHS 1 (z t) (z (t - ce3Tau)) 0)]
    have hsplit_re : (inner ℂ vt (slRHS 1 (z t) (z (t - ce3Tau)) 0 -
        hs2Vec ((-(2 * Real.pi / ce3Tau) : ℝ) : ℂ) 0)).re =
        (inner ℂ (hs2Vec 1 0 - hs2Vec 0 1) w).re +
          (inner ℂ (z t 0 - hs2Vec 1 0) w).re +
          (inner ℂ vt (slRHS 1 (z t) (z (t - ce3Tau)) 0)).re := by
      rw [sub_eq_add_neg, hw_eq, inner_add_right, Complex.add_re]
      nth_rw 2 [hvt_split]
      rw [inner_add_left, Complex.add_re]
      ring
    rw [hsplit_re, hmain]
    have htau_val : 2 * Real.pi / ce3Tau = 2000 * Real.pi := by dsimp [ce3Tau]; ring
    rw [htau_val]
    linarith [(abs_le.mp herr1).1, (abs_le.mp herr2).1]
  have hd_norm : HasDerivAt (fun s ↦ ‖z s 0 - ce3Hist (s - ce3Tau) 0‖)
      ((inner ℂ vt (slRHS 1 (z t) (z (t - ce3Tau)) 0 -
        hs2Vec ((-(2 * Real.pi / ce3Tau) : ℝ) : ℂ) 0)).re / ‖vt‖) t := by
    have hv_deriv' : HasDerivAt (fun s ↦ z s 0 - ce3Hist (s - ce3Tau) 0)
        (slRHS 1 (z t) (z (t - ce3Tau)) 0 - hs2Vec ((-(2 * Real.pi / ce3Tau) : ℝ) : ℂ) 0) t :=
      hv_deriv
    have hvt_ne : ‖z t 0 - ce3Hist (t - ce3Tau) 0‖ ^ 2 ≠ 0 := by
      change ‖vt‖ ^ 2 ≠ 0
      exact (sq_pos_of_pos (by linarith)).ne'
    have hsq := (hasDerivAt_norm_sq hv_deriv').sqrt hvt_ne
    have hfun : (fun s ↦ Real.sqrt (‖z s 0 - ce3Hist (s - ce3Tau) 0‖ ^ 2)) =
        fun s ↦ ‖z s 0 - ce3Hist (s - ce3Tau) 0‖ := funext fun s ↦ Real.sqrt_sq (norm_nonneg _)
    rw [hfun] at hsq
    change HasDerivAt (fun s ↦ ‖z s 0 - ce3Hist (s - ce3Tau) 0‖)
      ((2 * (inner ℂ vt (slRHS 1 (z t) (z (t - ce3Tau)) 0 -
        hs2Vec ((-(2 * Real.pi / ce3Tau) : ℝ) : ℂ) 0)).re) / (2 * Real.sqrt (‖vt‖ ^ 2))) t at hsq
    rw [Real.sqrt_sq (norm_nonneg _)] at hsq
    refine hsq.congr_deriv ?_
    have hne : ‖vt‖ ≠ 0 := by linarith
    field_simp [hne]
  have hdini_ge :
      ((2000 : ℝ) : EReal) ≤ Real.upperRightDini (delayedEnsembleDiam hN3 z ce3Tau) t := by
    have hcongr := Real.upperRightDini_congr
      (hv_cont_eq.filter_mono nhdsWithin_le_nhds) (by
        rw [hdiam_eq_pair t]; change ‖z t 0 - z (t - ce3Tau) 0‖ = ‖vt‖
        dsimp [vt]; rw [hz_del_t, hshift_eq, ce3Hist_neg_three_quarter])
    rw [hcongr, Real.upperRightDini_eq_of_hasDerivAt hd_norm, EReal.coe_le_coe_iff]
    exact (le_div_iff₀ (by linarith)).mpr hderiv_re_lo
  have hdiam_le_two : ∀ (hp : 0 < 3) (r : ℝ), delayedEnsembleDiam hp z ce3Tau r ≤ 2 := fun hp r ↦
    delayedEnsembleDiam_le hp fun i j ↦
      (norm_sub_le (z r i) (z (r - ce3Tau) j)).trans
        (by rw [hz_norm_all r i, hz_norm_all (r - ce3Tau) j]; norm_num)
  have hcenter_le :
      ‖ensembleCenter (z (t - ce3Tau)) - ensembleCenter (z (t - 2 * ce3Tau))‖ ≤ 2 := by
    have hcn : ∀ r : ℝ, ‖ensembleCenter (z r)‖ ≤ 1 := fun r ↦ by
      rw [ensembleCenter_def, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ ((3 : ℕ) : ℝ)⁻¹)]
      have hsum : ‖∑ k : Fin 3, z r k‖ ≤ 3 := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        calc ∑ k : Fin 3, ‖z r k‖ = ∑ _k : Fin 3, (1 : ℝ) :=
              Finset.sum_congr rfl fun k _ ↦ hz_norm_all r k
          _ = 3 := by simp
      norm_num at *
      linarith
    exact (norm_sub_le _ _).trans (by linarith [hcn (t - ce3Tau), hcn (t - 2 * ce3Tau)])
  refine ⟨ce3Hist, z, ce3Hist_continuous.continuousOn, fun j r _ ↦ ce3Hist_norm r j, hz_sl,
    ht_pos, ht_lt_two_tau, fun hle ↦ ?_⟩
  have h2000 : ((2000 : ℝ) : EReal) ≤ _ := hdini_ge.trans hle
  rw [EReal.coe_le_coe_iff] at h2000
  have hsup_le_two :
      sSup (delayedEnsembleDiam (by decide : 0 < 3) z (1 / 1000) ''
        Set.Ioo (t - 2 * (1 / 1000)) t) ≤ 2 := by
    refine csSup_le ⟨delayedEnsembleDiam (by decide : 0 < 3) z (1 / 1000) (t - 1 / 1000),
      ⟨t - 1 / 1000, ⟨by dsimp [t, ce3Tau]; norm_num, by dsimp [t, ce3Tau]; norm_num⟩, rfl⟩⟩ ?_
    rintro _ ⟨r, -, rfl⟩
    exact hdiam_le_two _ r
  have hquad_le : -(1 / 2 : ℝ) * delayedEnsembleDiam (by decide : 0 < 3) z (1 / 1000) t *
      (2 - delayedEnsembleDiam (by decide : 0 < 3) z (1 / 1000) t ^ 2 / 2 -
        delayedEnsembleDiam (by decide : 0 < 3) z (1 / 1000) (t - 1 / 1000) ^ 2 / 2) ≤ 2 := by
    have hd1_nn := delayedEnsembleDiam_nonneg (by decide : 0 < 3) z (1 / 1000) t
    have hd1_hi := hdiam_le_two (by decide : 0 < 3) t
    have hd2_nn := delayedEnsembleDiam_nonneg (by decide : 0 < 3) z (1 / 1000) (t - 1 / 1000)
    have hd2_hi := hdiam_le_two (by decide : 0 < 3) (t - 1 / 1000)
    dsimp [ce3Tau] at hd1_hi hd2_hi
    nlinarith [sq_nonneg (delayedEnsembleDiam (by decide : 0 < 3) z (1 / 1000) t),
      sq_nonneg (delayedEnsembleDiam (by decide : 0 < 3) z (1 / 1000) (t - 1 / 1000))]
  have hterm3 : (4 * (1 : ℝ) ^ 2 * (1 / 1000) * ((3 : ℝ) + 1) / (3 : ℝ) ^ 2) *
      sSup (delayedEnsembleDiam (by decide : 0 < 3) z (1 / 1000) ''
        Set.Ioo (t - 2 * (1 / 1000)) t) ≤ 1 := by
    have hcoeff_nn :
        0 ≤ 4 * (1 : ℝ) ^ 2 * (1 / 1000 : ℝ) * ((3 : ℝ) + 1) / (3 : ℝ) ^ 2 := by positivity
    exact (mul_le_mul_of_nonneg_left hsup_le_two hcoeff_nn).trans (by norm_num)
  dsimp [t, ce3Tau] at hcenter_le hquad_le hterm3 h2000
  linarith

end Papers.arxiv_2101_03451
