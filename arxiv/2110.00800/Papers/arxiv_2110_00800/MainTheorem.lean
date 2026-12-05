module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Hoi-To Wai, "State Dependent
   Performative Prediction with Stochastic Approximation", arXiv:2110.00800,
   https://arxiv.org/abs/2110.00800. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2110_00800.MainLemmas

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Repaired Boundedness Lemma, Main Convergence Theorem, Harmonic Rate, and 2D Joint Witness

Controlled-Markov performative SA convergence for Qiang Li and Hoi-To Wai, *"State Dependent
Performative Prediction with
Stochastic Approximation"* (`arXiv:2110.00800v1`, `main.tex:426-454, 558-570, 1090-1180`):
`lemma_repaired_bdd_part1`, `lemma_repaired_bdd_part2`, `thm_main_bounded_mse`,
`thm_main_convergence`, `thm_main_exp_transient`, `cor_main_harmonic_rate`, and
`exists_thm_main_joint_witness_2d`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). -/

public section

noncomputable section

namespace Papers.arxiv_2110_00800

open Filter Finset MeasureTheory ProbabilityTheory Performative Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Repaired Lemma 3 -/

section LemmaBdd

private theorem icc_insert_right {a b : ℕ} (h : a ≤ b) :
    Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
  ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private def ubCoeffB (Δ₀ μ_t σ C₁ C₃ L_hat ς : ℝ) : ℝ := ς * (2 * (2 * σ ^ 2 + C₁) +
  μ_t * L_hat + (C₃ + 3 * μ_t * L_hat) * (barDelta Δ₀ ς L_hat σ C₁ μ_t / 2))

private def ubSeq (Δ₀ μ_t σ C₁ C₂ C₃ L_hat : ℝ) (γ : ℕ → ℝ) : ℕ → ℝ
  | 0 => Δ₀
  | k + 1 =>
    let up : ℕ → ℝ := fun s ↦ if s ≤ k then ubSeq Δ₀ μ_t σ C₁ C₂ C₃ L_hat γ s else 0
    prodFactor γ μ_t 1 (k + 1) * Δ₀ + ((2 / μ_t) * (2 * σ ^ 2 + C₁) + L_hat) * γ (k + 1) +
      (∑ s ∈ Finset.Icc 1 k, γ (s + 1) ^ 2 * prodFactor γ μ_t (s + 2) (k + 1) *
        (C₂ * up s + C₃ * up (s - 1))) + γ 1 * prodFactor γ μ_t 2 (k + 1) *
        (L_hat * (1 + 3 * Δ₀) + γ 1 * (2 * σ ^ 2 + C₁)) +
      3 * γ (k + 1) * L_hat * ubSeq Δ₀ μ_t σ C₁ C₂ C₃ L_hat γ k

private theorem ubSeq_one_le (Δ₀ μ_t σ C₁ C₂ C₃ L_hat : ℝ) (γ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ubSeq Δ₀ μ_t σ C₁ C₂ C₃ L_hat γ n = prodFactor γ μ_t 1 n * Δ₀ +
      ((2 / μ_t) * (2 * σ ^ 2 + C₁) + L_hat) * γ n + (∑ s ∈ Finset.Icc 1 (n - 1),
        γ (s + 1) ^ 2 * prodFactor γ μ_t (s + 2) n * (C₂ * ubSeq Δ₀ μ_t σ C₁ C₂ C₃ L_hat γ s +
          C₃ * ubSeq Δ₀ μ_t σ C₁ C₂ C₃ L_hat γ (s - 1))) + γ 1 * prodFactor γ μ_t 2 n *
        (L_hat * (1 + 3 * Δ₀) + γ 1 * (2 * σ ^ 2 + C₁)) +
      3 * γ n * L_hat * ubSeq Δ₀ μ_t σ C₁ C₂ C₃ L_hat γ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, ubSeq]; dsimp only; congr 3; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsk := (Finset.mem_Icc.mp hs).2; simp only [hsk, show s - 1 ≤ k by omega, ↓reduceIte]

section LemmaPriv

variable {Δ₀ μ_t L C₁ C₂ C₃ L_hat ς : ℝ} {γ : ℕ → ℝ}

private theorem prodFactor_adm_nonneg (hLh : 0 < L_hat) (hC3 : 0 ≤ C₃)
    (hγ : IsAdmissibleStepSize μ_t L C₂ C₃ L_hat γ) {m n : ℕ} (hm : 1 ≤ m) :
    0 ≤ prodFactor γ μ_t m n :=
  prodFactor_nonneg fun _ hi ↦ hγ.mul_effMu_le_one hLh hC3 (hm.trans (Finset.mem_Icc.mp hi).1)

private theorem prodFactor_half_nonneg (hLh : 0 < L_hat) (hC3 : 0 ≤ C₃)
    (hγ : IsAdmissibleStepSize μ_t L C₂ C₃ L_hat γ) {m n : ℕ} (hm : 1 ≤ m) :
    0 ≤ prodFactor γ (μ_t / 2) m n := prodFactor_nonneg fun i hi ↦ by
  have := hγ.mul_effMu_le_one hLh hC3 (hm.trans (Finset.mem_Icc.mp hi).1)
  nlinarith [(hγ.pos i).le]

private theorem sum_prodFactor_mul_succ (a : ℝ) (f : ℕ → ℝ) {m k : ℕ} (hm : m ≤ k + 1) :
    ∑ s ∈ Finset.Icc m (k + 1), prodFactor γ a (s + 1) (k + 1) * f s =
      (1 - γ (k + 1) * a) * ∑ s ∈ Finset.Icc m k, prodFactor γ a (s + 1) k * f s + f (k + 1) := by
  rw [icc_insert_right hm, Nat.add_sub_cancel, Finset.sum_insert (by simp),
    prodFactor_of_lt γ a (by omega), one_mul, Finset.mul_sum, add_comm]
  congr 1; exact Finset.sum_congr rfl fun s hs ↦ by
    rw [← mul_assoc, prodFactor_succ_right γ a (by have := (Finset.mem_Icc.mp hs).2; omega)]

private theorem sum_gamma_prodFactor_eq {k : ℕ} (hk : 1 ≤ k) :
    ∑ s ∈ Finset.Icc 1 (k - 1), γ (s + 1) * prodFactor γ μ_t (s + 2) k * μ_t =
      1 - prodFactor γ μ_t 2 k := by
  induction k, hk using Nat.le_induction with
  | base => simp [prodFactor_of_lt]
  | succ k hk ih =>
    have hmul : ∑ s ∈ Finset.Icc 1 (k - 1), γ (s + 1) * prodFactor γ μ_t (s + 2) (k + 1) * μ_t =
        (1 - γ (k + 1) * μ_t) * ∑ s ∈ Finset.Icc 1 (k - 1),
          γ (s + 1) * prodFactor γ μ_t (s + 2) k * μ_t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [prodFactor_succ_right γ μ_t (by have := (Finset.mem_Icc.mp hs).2; omega)]; ring
    rw [Nat.add_sub_cancel, icc_insert_right hk, Finset.sum_insert (by simp; omega),
      prodFactor_of_lt γ μ_t (by omega), mul_one, hmul, ih,
      prodFactor_succ_right γ μ_t (by omega : 2 ≤ k + 1)]; ring

private theorem delta_le_ubSeq (σ : ℝ) {Δ : ℕ → ℝ} (hLh : 0 < L_hat) (hC2 : 0 ≤ C₂)
    (hC3 : 0 ≤ C₃) (hγ : IsAdmissibleStepSize μ_t L C₂ C₃ L_hat γ) (hrec : ∀ k : ℕ, 1 ≤ k →
      Δ k ≤ prodFactor γ μ_t 1 k * Δ 0 + ((2 / μ_t) * (2 * σ ^ 2 + C₁) + L_hat) * γ k +
        (∑ s ∈ Finset.Icc 1 (k - 1), γ (s + 1) ^ 2 * prodFactor γ μ_t (s + 2) k *
          (C₂ * Δ s + C₃ * Δ (s - 1))) + γ 1 * prodFactor γ μ_t 2 k *
          (L_hat * (1 + 3 * Δ 0) + γ 1 * (2 * σ ^ 2 + C₁)) + 3 * γ k * L_hat * Δ (k - 1)) :
    ∀ k : ℕ, Δ k ≤ ubSeq (Δ 0) μ_t σ C₁ C₂ C₃ L_hat γ k := by
  let U := ubSeq (Δ 0) μ_t σ C₁ C₂ C₃ L_hat γ
  intro k; induction k using Nat.strong_induction_on with | ind k ih => ?_
  rcases k with _ | n
  · simp [ubSeq]
  · have hU := ubSeq_one_le (Δ 0) μ_t σ C₁ C₂ C₃ L_hat γ (n := n + 1) (by omega)
    have hΔ := hrec (n + 1) (by omega); rw [Nat.add_sub_cancel] at hΔ hU
    have hsum_le : ∑ s ∈ Finset.Icc 1 n, γ (s + 1) ^ 2 * prodFactor γ μ_t (s + 2) (n + 1) *
          (C₂ * Δ s + C₃ * Δ (s - 1)) ≤ ∑ s ∈ Finset.Icc 1 n, γ (s + 1) ^ 2 *
          prodFactor γ μ_t (s + 2) (n + 1) * (C₂ * U s + C₃ * U (s - 1)) :=
      Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left (by
        have := (Finset.mem_Icc.mp hs).2; have := ih s (by omega); have := ih (s - 1) (by omega)
        gcongr) (mul_nonneg (sq_nonneg _) (prodFactor_adm_nonneg hLh hC3 hγ (by omega)))
    have := mul_le_mul_of_nonneg_left (ih n (by omega))
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (hγ.pos (n + 1)).le) hLh.le)
    change Δ (n + 1) ≤ U (n + 1); dsimp only [U] at hU ⊢; linarith

private theorem ubSeq_bounds (σ : ℝ) (hΔ0 : 0 ≤ Δ₀) (hμ_t : 0 < μ_t) (hLh : 0 < L_hat)
    (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂) (hC3 : 0 ≤ C₃) (hς : 1 ≤ ς)
    (hγ : IsAdmissibleStepSize μ_t L C₂ C₃ L_hat γ) :
    ∀ k : ℕ, 0 ≤ ubSeq Δ₀ μ_t σ C₁ C₂ C₃ L_hat γ k ∧
      ubSeq Δ₀ μ_t σ C₁ C₂ C₃ L_hat γ k ≤ barDelta Δ₀ ς L_hat σ C₁ μ_t / 2 := by
  let U := ubSeq Δ₀ μ_t σ C₁ C₂ C₃ L_hat γ; let A := (2 / μ_t) * (2 * σ ^ 2 + C₁) + L_hat
  let M := 3 * Δ₀ + (7 * ς / (3 * L_hat)) * A
  have hA_nn : 0 ≤ A := (by positivity); have hM_nn : 0 ≤ M := (by positivity)
  rw [show barDelta Δ₀ ς L_hat σ C₁ μ_t / 2 = M by dsimp only [M, A]; rw [barDelta_apply]; ring]
  intro k; induction k using Nat.strong_induction_on with | ind k ih => ?_
  rcases k with _ | n
  · exact ⟨by simpa [ubSeq] using hΔ0, by rw [ubSeq]; dsimp only [M]; linarith
      [show 0 ≤ (7 * ς / (3 * L_hat)) * A by positivity]⟩
  · set m := n + 1; have hm1 : 1 ≤ m := (by omega); set G := prodFactor γ μ_t 2 m
    have hU := ubSeq_one_le Δ₀ μ_t σ C₁ C₂ C₃ L_hat γ hm1
    set S := ∑ s ∈ Finset.Icc 1 (m - 1),
      γ (s + 1) ^ 2 * prodFactor γ μ_t (s + 2) m * (C₂ * U s + C₃ * U (s - 1))
    have hg1 := (hγ.pos 1).le; have hgm := (hγ.pos m).le
    have hG2_nn := prodFactor_adm_nonneg hLh hC3 hγ (m := 2) (n := m) (by omega)
    have hG2_le1 : G ≤ 1 := prodFactor_le_one (fun i _ ↦ mul_nonneg (hγ.pos i).le hμ_t.le)
      fun i hi ↦ hγ.mul_effMu_le_one hLh hC3 (by have := (Finset.mem_Icc.mp hi).1; omega)
    refine ⟨?_, ?_⟩
    · have := prodFactor_adm_nonneg hLh hC3 hγ (m := 1) (n := m) le_rfl
      have : 0 ≤ S := Finset.sum_nonneg fun s hs ↦ by
        have := (Finset.mem_Icc.mp hs).2; have := (ih s (by omega)).1
        have := (ih (s - 1) (by omega)).1
        have := prodFactor_adm_nonneg hLh hC3 hγ (m := s + 2) (n := m) (by omega); positivity
      have := (ih (m - 1) (by omega)).1; change 0 ≤ ubSeq Δ₀ μ_t σ C₁ C₂ C₃ L_hat γ m
      rw [hU]; positivity
    · have h3L j (hj : 1 ≤ j) : 3 * L_hat * γ j ≤ 1 / 3 := le_of_mul_le_mul_right (by
        nlinarith [(hγ.le_c3 j hj).trans (min_le_left _ _), (hγ.pos j).le] :
        (3 * L_hat * γ j) * μ_t ≤ (1 / 3) * μ_t) hμ_t
      have h9 j (hj : 1 ≤ j) : γ j ≤ 1 / (9 * L_hat) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith [h3L j hj])
      have hS_bd : S ≤ (1 - G) * (5 / 6 - 3 * L_hat * γ m) * M := by
        refine (Finset.sum_le_sum (g := fun s ↦ γ (s + 1) * prodFactor γ μ_t (s + 2) m * μ_t *
            ((5 / 6 - 3 * L_hat * γ m) * M)) fun s hs ↦ ?_).trans_eq
          (by rw [← Finset.sum_mul, sum_gamma_prodFactor_eq hm1]; ring)
        have := (Finset.mem_Icc.mp hs).2
        have hGs := prodFactor_adm_nonneg hLh hC3 hγ (m := s + 2) (n := m) (by omega)
        have hc : C₂ * γ (s + 1) + C₃ * γ (s + 1) ≤ (5 / 6 - 3 * L_hat * γ m) * μ_t := by
          have := mul_le_mul_of_nonneg_left (hγ.antitone (by omega : s + 1 ≤ m))
            (by positivity : 0 ≤ 3 * L_hat * μ_t)
          linarith [hγ.le_c2 (s + 1) (by omega),
            (hγ.le_c3 (s + 1) (by omega)).trans (min_le_left _ _)]
        have hUc : C₂ * U s + C₃ * U (s - 1) ≤ (C₂ + C₃) * M := by
          have := (ih s (by omega)).2; have := (ih (s - 1) (by omega)).2; nlinarith
        exact ((mul_le_mul_of_nonneg_left hUc (mul_nonneg (sq_nonneg _) hGs)).trans_eq
          (by ring)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hM_nn)
          (mul_nonneg (hγ.pos (s + 1)).le hGs)).trans_eq (by ring))
      have hM_sum : S + 3 * γ m * L_hat * U (m - 1) ≤ M * ((5 / 6) * (1 - G) + (1 / 3) * G) := by
        have h1 : 3 * γ m * L_hat * U (m - 1) ≤ (3 * L_hat * γ m) * M :=
          (mul_le_mul_of_nonneg_left (ih (m - 1) (by omega)).2
            (by positivity)).trans_eq' (by ring)
        linarith [mul_le_mul_of_nonneg_left (add_le_add_left
          (mul_le_mul_of_nonneg_right (h3L m hm1) hG2_nn) ((5 / 6) * (1 - G))) hM_nn]
      have hΔ0_bd : prodFactor γ μ_t 1 m * Δ₀ + 3 * γ 1 * G * L_hat * Δ₀ ≤ G * (4 / 3) * Δ₀ := by
        rw [prodFactor_succ_left γ μ_t hm1]; have := h3L 1 le_rfl
        nlinarith [mul_nonneg hg1 hμ_t.le, mul_nonneg hG2_nn hΔ0]
      have hA_bd : A * γ m + γ 1 * G * (L_hat + γ 1 * (2 * σ ^ 2 + C₁)) ≤
          ((1 / 9) * (1 - G) + (2 / 9) * G) * (A / L_hat) := by
        have hAt : L_hat + γ 1 * (2 * σ ^ 2 + C₁) ≤ A := by
          have hle : γ 1 ≤ 2 / μ_t :=
            (le_div_iff₀ hμ_t).mpr (by linarith [hγ.mul_effMu_le_one hLh hC3 le_rfl])
          have := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2 * σ ^ 2 + C₁)
          dsimp only [A]; linarith
        have h1 : A * γ m ≤ (1 / 9) * (A / L_hat) :=
          (mul_le_mul_of_nonneg_left (h9 m hm1) hA_nn).trans_eq (by field_simp [hLh.ne'])
        have h2 : γ 1 * G * (L_hat + γ 1 * (2 * σ ^ 2 + C₁)) ≤ (1 / 9) * G * (A / L_hat) :=
          ((mul_le_mul_of_nonneg_left (mul_le_mul (h9 1 le_rfl) hAt (by positivity)
            (by positivity)) hG2_nn).trans_eq' (by ring)).trans_eq
            (by dsimp only [G]; field_simp [hLh.ne'])
        linarith
      have hid : G * (4 / 3) * Δ₀ + ((1 / 9) * (1 - G) + (2 / 9) * G) * (A / L_hat) +
          M * ((5 / 6) * (1 - G) + (1 / 3) * G) = M - (((1 / 2) * (1 - G) + (2 / 3) * G) * Δ₀ +
            (((7 * ς - 2) / 18) * (1 - G) + ((14 * ς - 2) / 9) * G) * (A / L_hat)) := by
        dsimp only [M]; field_simp [hLh.ne']; ring
      have hnonneg : 0 ≤ ((1 / 2) * (1 - G) + (2 / 3) * G) * Δ₀ +
          (((7 * ς - 2) / 18) * (1 - G) + ((14 * ς - 2) / 9) * G) * (A / L_hat) := by
        have := sub_nonneg.mpr hG2_le1
        have : 0 ≤ 7 * ς - 2 := (by linarith); have : 0 ≤ 14 * ς - 2 := (by linarith); positivity
      have hsplit : γ 1 * G * (L_hat * (1 + 3 * Δ₀) + γ 1 * (2 * σ ^ 2 + C₁)) =
          3 * γ 1 * G * L_hat * Δ₀ + γ 1 * G * (L_hat + γ 1 * (2 * σ ^ 2 + C₁)) := by ring
      change ubSeq Δ₀ μ_t σ C₁ C₂ C₃ L_hat γ m ≤ M; rw [hU]
      dsimp only [U, G, A, S] at *; linarith

section LemmaHyp

variable (σ : ℝ) (hΔ0 : 0 ≤ Δ₀) (hμ_t : 0 < μ_t) (hLh : 0 < L_hat) (hC1 : 0 ≤ C₁)
  (hC2 : 0 ≤ C₂) (hC3 : 0 ≤ C₃) (hς : 1 ≤ ς) (hς_rat : ∀ k : ℕ, 1 ≤ k → γ (k - 1) ≤ ς * γ k)
  (hγ : IsAdmissibleStepSize μ_t L C₂ C₃ L_hat γ)

include σ hΔ0 hμ_t hLh hC1 hC2 hC3 hς hς_rat hγ in
private theorem ubSeq_step_ineq {n : ℕ} (hn : 2 ≤ n) :
    let U := ubSeq Δ₀ μ_t σ C₁ C₂ C₃ L_hat γ
    U n ≤ (1 - γ n * (μ_t / 2)) * U (n - 1) + ubCoeffB Δ₀ μ_t σ C₁ C₃ L_hat ς * γ n ^ 2 +
      3 * L_hat * (γ n * U (n - 1) - γ (n - 1) * U (n - 2)) := by
  intro U; set A := (2 / μ_t) * (2 * σ ^ 2 + C₁) + L_hat; set olΔ := barDelta Δ₀ ς L_hat σ C₁ μ_t
  have hex : U n = (1 - γ n * μ_t + γ n ^ 2 * C₂) * U (n - 1) + A * (γ n - (1 - γ n * μ_t) *
      γ (n - 1)) + (γ n ^ 2 * C₃ * U (n - 2) + 3 * L_hat * μ_t * γ n * γ (n - 1) * U (n - 2)) +
      3 * L_hat * (γ n * U (n - 1) - γ (n - 1) * U (n - 2)) := by
    have hUn := ubSeq_one_le Δ₀ μ_t σ C₁ C₂ C₃ L_hat γ (n := n) (by omega)
    have hUp := ubSeq_one_le Δ₀ μ_t σ C₁ C₂ C₃ L_hat γ (n := n - 1) (by omega)
    rw [show n - 1 - 1 = n - 2 by omega] at hUp
    have hsum : (∑ s ∈ Finset.Icc 1 (n - 1), γ (s + 1) ^ 2 * prodFactor γ μ_t (s + 2) n *
          (C₂ * U s + C₃ * U (s - 1))) = γ n ^ 2 * (C₂ * U (n - 1) + C₃ * U (n - 2)) +
        (1 - γ n * μ_t) * ∑ s ∈ Finset.Icc 1 (n - 2), γ (s + 1) ^ 2 *
          prodFactor γ μ_t (s + 2) (n - 1) * (C₂ * U s + C₃ * U (s - 1)) := by
      rw [icc_insert_right (by omega : 1 ≤ n - 1), Finset.sum_insert (by simp; omega),
        show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega,
        prodFactor_of_lt γ μ_t (by omega), mul_one, Finset.mul_sum]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun s hs ↦ ?_)
      have hp := prodFactor_succ_right γ μ_t (m := s + 2) (n := n - 1)
        (by have := (Finset.mem_Icc.mp hs).2; omega)
      rw [show n - 1 + 1 = n by omega] at hp; rw [hp]; ring
    have hp1 := prodFactor_succ_right γ μ_t (m := 1) (n := n - 1) (by omega)
    have hp2 := prodFactor_succ_right γ μ_t (m := 2) (n := n - 1) (by omega)
    dsimp only [U, A] at hsum ⊢; rw [show n - 1 + 1 = n by omega] at hp1 hp2
    exact (by dsimp only [U, A]
              rw [hUn, congrArg ((1 - γ n * μ_t) * ·) hUp, hsum, hp1, hp2]; ring :
      U n = (1 - γ n * μ_t) * U (n - 1) + A * (γ n - (1 - γ n * μ_t) * γ (n - 1)) +
        γ n ^ 2 * (C₂ * U (n - 1) + C₃ * U (n - 2)) + 3 * L_hat * (γ n * U (n - 1) -
        (1 - γ n * μ_t) * γ (n - 1) * U (n - 2))).trans (by dsimp only [U]; ring)
  have hU1 := ubSeq_bounds σ hΔ0 hμ_t hLh hC1 hC2 hC3 hς hγ (n - 1)
  have hU2 := ubSeq_bounds σ hΔ0 hμ_t hLh hC1 hC2 hC3 hς hγ (n - 2)
  have hgn := (hγ.pos n).le; have hc2 := hγ.le_c2 n (by omega)
  have hanti := hγ.antitone (by omega : n - 1 ≤ n); have hrat := hς_rat n (by omega)
  have h1 := mul_le_mul_of_nonneg_right
    (by nlinarith : 1 - γ n * μ_t + γ n ^ 2 * C₂ ≤ 1 - γ n * (μ_t / 2)) hU1.1
  have hA_step : A * (γ n - (1 - γ n * μ_t) * γ (n - 1)) ≤
      ς * (2 * (2 * σ ^ 2 + C₁) + μ_t * L_hat) * γ n ^ 2 := by
    have := mul_le_mul_of_nonneg_left hrat (mul_nonneg hμ_t.le hgn)
    exact (mul_le_mul_of_nonneg_left (by linarith : γ n - (1 - γ n * μ_t) * γ (n - 1) ≤
      μ_t * ς * γ n ^ 2) (by dsimp only [A]; positivity)).trans_eq
      (by dsimp only [A]; field_simp [hμ_t.ne'])
  have hU2_step : γ n ^ 2 * C₃ * U (n - 2) + 3 * L_hat * μ_t * γ n * γ (n - 1) * U (n - 2) ≤
      ς * (C₃ + 3 * μ_t * L_hat) * (olΔ / 2) * γ n ^ 2 := by
    have : 0 ≤ C₃ * (olΔ / 2) := mul_nonneg hC3 (hU2.1.trans hU2.2)
    have hc3_u : C₃ * U (n - 2) ≤ ς * C₃ * (olΔ / 2) := by
      have := mul_le_mul_of_nonneg_left hU2.2 hC3; nlinarith
    have h3l := mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith : γ n * γ (n - 1) ≤
      ς * γ n ^ 2) (by positivity : 0 ≤ 3 * L_hat * μ_t)) hU2.2 hU2.1 (by positivity)
    linarith [mul_le_mul_of_nonneg_right hc3_u (sq_nonneg (γ n))]
  have hB : ubCoeffB Δ₀ μ_t σ C₁ C₃ L_hat ς * γ n ^ 2 = ς * (2 * (2 * σ ^ 2 + C₁) + μ_t * L_hat) *
      γ n ^ 2 + ς * (C₃ + 3 * μ_t * L_hat) * (olΔ / 2) * γ n ^ 2 := by dsimp only [ubCoeffB]; ring
  linarith

include σ hΔ0 hμ_t hLh hC1 hC2 hC3 hς hς_rat hγ in
private theorem ubSeq_unroll_two : ∀ k : ℕ, 1 ≤ k →
    let U := ubSeq Δ₀ μ_t σ C₁ C₂ C₃ L_hat γ; let Gbar := prodFactor γ (μ_t / 2)
    U k ≤ Gbar 2 k * U 1 + ubCoeffB Δ₀ μ_t σ C₁ C₃ L_hat ς *
        (∑ s ∈ Finset.Icc 2 k, Gbar (s + 1) k * γ s ^ 2) + 3 * L_hat *
      (∑ s ∈ Finset.Icc 2 k, Gbar (s + 1) k * (γ s * U (s - 1) - γ (s - 1) * U (s - 2))) := by
  intro k hk; induction k, hk using Nat.le_induction with
  | base => dsimp only; rw [prodFactor_of_lt γ (μ_t / 2) (by omega), one_mul]; simp
  | succ k hk ih =>
    dsimp only at ih ⊢; set U := ubSeq Δ₀ μ_t σ C₁ C₂ C₃ L_hat γ
    set Gbar := prodFactor γ (μ_t / 2); set B := ubCoeffB Δ₀ μ_t σ C₁ C₃ L_hat ς
    have hstep := ubSeq_step_ineq σ hΔ0 hμ_t hLh hC1 hC2 hC3 hς hς_rat hγ (n := k + 1) (by omega)
    have h1_nn : 0 ≤ 1 - γ (k + 1) * (μ_t / 2) := by
      have := hγ.mul_effMu_le_one hLh hC3 (k := k + 1) (by omega); nlinarith [(hγ.pos (k + 1)).le]
    have hmul_ih := mul_le_mul_of_nonneg_left ih h1_nn
    rw [mul_add, mul_add, ← mul_assoc _ (Gbar 2 k),
      (prodFactor_succ_right γ (μ_t / 2) (by omega : 2 ≤ k + 1)).symm, mul_left_comm _ B,
      eq_sub_of_add_eq (sum_prodFactor_mul_succ (γ := γ) (μ_t / 2) (fun s ↦ γ s ^ 2)
        (by omega : 2 ≤ k + 1)).symm, mul_left_comm _ (3 * L_hat), eq_sub_of_add_eq
        (sum_prodFactor_mul_succ (γ := γ) (μ_t / 2) (fun s ↦ γ s * U (s - 1) - γ (s - 1) *
          U (s - 2)) (by omega : 2 ≤ k + 1)).symm] at hmul_ih
    dsimp only at hstep; rw [Nat.add_sub_cancel, show k + 1 - 2 = k - 1 by omega] at hstep hmul_ih
    dsimp only [U, Gbar, B] at hstep hmul_ih ⊢; linarith

end LemmaHyp

private theorem sum_prodFactor_diff_le {x : ℕ → ℝ} (hμ_t : 0 < μ_t) (hLh : 0 < L_hat)
    (hC3 : 0 ≤ C₃) (hγ : IsAdmissibleStepSize μ_t L C₂ C₃ L_hat γ) (hx : ∀ s : ℕ, 0 ≤ x s)
    {k : ℕ} (hk : 2 ≤ k) :
    ∑ s ∈ Finset.Icc 2 k, prodFactor γ (μ_t / 2) (s + 1) k * (x s - x (s - 1)) ≤ x k := by
  let Gbar := prodFactor γ (μ_t / 2); let f : ℕ → ℝ := fun s ↦ Gbar s k * x (s - 1)
  have htel : ∑ s ∈ Finset.Icc 2 k, (f (s + 1) - f s) = x k - Gbar 2 k * x 1 := by
    rw [show Finset.Icc 2 k = Finset.Ico 2 (k + 1) by ext s; simp, Finset.sum_Ico_sub f
      (by omega)]
    dsimp only [f, Gbar]
    rw [prodFactor_of_lt γ (μ_t / 2) (by omega), one_mul, Nat.add_sub_cancel]
  refine (Finset.sum_le_sum (g := fun s ↦ f (s + 1) - f s) fun s hs ↦ ?_).trans (by
    have hnn := mul_nonneg (prodFactor_half_nonneg hLh hC3 hγ (m := 2) (n := k) (by omega)) (hx 1)
    rw [htel]; linarith)
  have hG_nn := prodFactor_half_nonneg hLh hC3 hγ (m := s + 1) (n := k)
    (by have := (Finset.mem_Icc.mp hs).2; omega)
  have hle : Gbar s k ≤ Gbar (s + 1) k := by
    dsimp only [Gbar]; rw [prodFactor_succ_left γ (μ_t / 2) (Finset.mem_Icc.mp hs).2]
    linarith [mul_nonneg (mul_nonneg (hγ.pos s).le (half_pos hμ_t).le) hG_nn]
  dsimp only [f]; rw [Nat.add_sub_cancel]; linarith [mul_le_mul_of_nonneg_right hle (hx (s - 1))]

end LemmaPriv

/-- **Repaired Lemma 3, Part (i)** (`\label{lem:bdd}`, `main.tex:558-562`):
Every sequence `(Δ k)` with `0 ≤ Δ 0` satisfying `\label{eq:lem5}` (`poisson_mse_ineq`) under any
admissible step-size schedule `γ` is uniformly bounded by `barDelta (Δ 0) ς L_hat σ C₁ μ_t`. -/
theorem lemma_repaired_bdd_part1 {μ_t L σ C₁ C₂ C₃ L_hat ς : ℝ} {γ : ℕ → ℝ} {Δ : ℕ → ℝ}
    (hΔ0 : 0 ≤ Δ 0) (hμ_t : 0 < μ_t) (hLh : 0 < L_hat) (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂)
    (hC3 : 0 ≤ C₃) (hς : 1 ≤ ς) (hγ : IsAdmissibleStepSize μ_t L C₂ C₃ L_hat γ)
    (hrec : ∀ k : ℕ, 1 ≤ k → Δ k ≤ prodFactor γ μ_t 1 k * Δ 0 +
      ((2 / μ_t) * (2 * σ ^ 2 + C₁) + L_hat) * γ k + (∑ s ∈ Finset.Icc 1 (k - 1),
        γ (s + 1) ^ 2 * prodFactor γ μ_t (s + 2) k * (C₂ * Δ s + C₃ * Δ (s - 1))) +
      γ 1 * prodFactor γ μ_t 2 k * (L_hat * (1 + 3 * Δ 0) + γ 1 * (2 * σ ^ 2 + C₁)) +
      3 * γ k * L_hat * Δ (k - 1)) : ∀ k : ℕ, Δ k ≤ barDelta (Δ 0) ς L_hat σ C₁ μ_t := fun k ↦ by
  linarith [delta_le_ubSeq σ hLh hC2 hC3 hγ hrec k,
    ubSeq_bounds σ hΔ0 hμ_t hLh hC1 hC2 hC3 hς hγ k]

/-- **Repaired Lemma 3, Part (ii)** (`\label{lem:bdd}`, `main.tex:563-566`):
Every sequence `(Δ k)` with `0 ≤ Δ 0` satisfying `\label{eq:lem5}` (`poisson_mse_ineq`) under an
admissible step-size schedule `γ` with `γ (k - 1) ≤ ς * γ k` (`1 ≤ ς`) achieves the repaired
`O(γ k)` bound with the verbatim `fluctuationConst` and repaired `barDelta` for all `k ≥ 1`. -/
theorem lemma_repaired_bdd_part2 {μ_t L σ C₁ C₂ C₃ L_hat ς : ℝ} {γ : ℕ → ℝ} {Δ : ℕ → ℝ}
    (hΔ0 : 0 ≤ Δ 0) (hμ_t : 0 < μ_t) (hLh : 0 < L_hat) (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂)
    (hC3 : 0 ≤ C₃) (hς : 1 ≤ ς) (hς_rat : ∀ k : ℕ, 1 ≤ k → γ (k - 1) ≤ ς * γ k)
    (hγ : IsAdmissibleStepSize μ_t L C₂ C₃ L_hat γ) (hrec : ∀ k : ℕ, 1 ≤ k →
      Δ k ≤ prodFactor γ μ_t 1 k * Δ 0 + ((2 / μ_t) * (2 * σ ^ 2 + C₁) + L_hat) * γ k +
        (∑ s ∈ Finset.Icc 1 (k - 1), γ (s + 1) ^ 2 * prodFactor γ μ_t (s + 2) k *
          (C₂ * Δ s + C₃ * Δ (s - 1))) + γ 1 * prodFactor γ μ_t 2 k *
          (L_hat * (1 + 3 * Δ 0) + γ 1 * (2 * σ ^ 2 + C₁)) + 3 * γ k * L_hat * Δ (k - 1)) :
    ∀ k : ℕ, 1 ≤ k → Δ k ≤ prodFactor γ (μ_t / 2) 1 k * Δ 0 +
      fluctuationConst ς L_hat σ C₁ C₃ μ_t (barDelta (Δ 0) ς L_hat σ C₁ μ_t) * γ k := by
  let U := ubSeq (Δ 0) μ_t σ C₁ C₂ C₃ L_hat γ; let olΔ := barDelta (Δ 0) ς L_hat σ C₁ μ_t
  let K₁ := (3 / μ_t) * (2 * σ ^ 2 + C₁) + 2 * L_hat + 6 * L_hat * Δ 0
  let B := ubCoeffB (Δ 0) μ_t σ C₁ C₃ L_hat ς
  have holΔ_nn : 0 ≤ olΔ := by
    have := ubSeq_bounds σ hΔ0 hμ_t hLh hC1 hC2 hC3 hς hγ 0; linarith [this.1, this.2]
  have hU1_bd : U 1 ≤ (1 - γ 1 * (μ_t / 2)) * Δ 0 + K₁ * γ 1 := by
    have hU1 : U 1 = (1 - γ 1 * μ_t) * Δ 0 + ((2 / μ_t) * (2 * σ ^ 2 + C₁) + 2 * L_hat +
        6 * L_hat * Δ 0 + γ 1 * (2 * σ ^ 2 + C₁)) * γ 1 := by
      change ubSeq (Δ 0) μ_t σ C₁ C₂ C₃ L_hat γ 1 = _; simp [ubSeq, prodFactor_of_lt]; ring
    have h2s : γ 1 * (2 * σ ^ 2 + C₁) ≤ (1 / μ_t) * (2 * σ ^ 2 + C₁) := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ hμ_t).mpr (hγ.mul_effMu_le_one hLh hC3 le_rfl)) (by positivity)
    have hg1 := (hγ.pos 1).le; have := mul_nonneg (mul_nonneg hg1 hμ_t.le) hΔ0
    rw [hU1]; dsimp only [K₁]; nlinarith [show (2 / μ_t) * (2 * σ ^ 2 + C₁) +
      (1 / μ_t) * (2 * σ ^ 2 + C₁) = (3 / μ_t) * (2 * σ ^ 2 + C₁) by ring]
  have hK1_le_fluct : K₁ + (4 / μ_t) * B + (3 / 2) * L_hat * olΔ ≤
      fluctuationConst ς L_hat σ C₁ C₃ μ_t olΔ := by
    have : 0 ≤ 14 * ς - 3 := (by linarith); have : 0 ≤ 7 * ς - 2 := (by linarith)
    have hdiff : fluctuationConst ς L_hat σ C₁ C₃ μ_t olΔ - (K₁ + (4 / μ_t) * B +
        (3 / 2) * L_hat * olΔ) = 3 * L_hat * Δ 0 + ((14 * ς - 3) / μ_t) * (2 * σ ^ 2 + C₁) +
        (7 * ς - 2) * L_hat + (2 * ς / μ_t) * ((C₃ + 3 * μ_t * L_hat) * olΔ) := by
      dsimp only [K₁, B, ubCoeffB, olΔ]
      rw [fluctuationConst_apply, barDelta_apply]; field_simp [hLh.ne', hμ_t.ne']; ring
    rw [← sub_nonneg, hdiff]; positivity
  intro k hk; have hΔU := delta_le_ubSeq σ hLh hC2 hC3 hγ hrec k
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have : 0 ≤ (4 / μ_t) * B + (3 / 2) * L_hat * olΔ := by dsimp only [B, ubCoeffB]; positivity
    have := (hγ.pos 1).le; rw [prodFactor_self]
    exact (hΔU.trans hU1_bd).trans (by gcongr; linarith)
  · have hunroll := ubSeq_unroll_two σ hΔ0 hμ_t hLh hC1 hC2 hC3 hς hς_rat hγ k hk
    dsimp only at hunroll; set Gbar := prodFactor γ (μ_t / 2); have hμ_half := half_pos hμ_t
    have hG2_nn := prodFactor_half_nonneg hLh hC3 hγ (m := 2) (n := k) (by omega)
    have hg1_half : γ 1 * (μ_t / 2) ≤ 1 := by
      have := hγ.mul_effMu_le_one hLh hC3 le_rfl; nlinarith [(hγ.pos 1).le]
    have hrat_half : ∀ ℓ : ℕ, 2 ≤ ℓ → γ (ℓ - 1) / γ ℓ ≤ 1 + (μ_t / 2 / 2) * γ ℓ := fun ℓ hℓ ↦ by
      have := hγ.ratio_le ℓ (by omega); linarith
    have hG1_mul := prodFactor_mul_first_le hμ_half (fun j _ ↦ hγ.pos j)
      (fun _ _ _ hij ↦ hγ.antitone hij) hg1_half hrat_half hk
    have hG2_U1 : Gbar 2 k * U 1 ≤ Gbar 1 k * Δ 0 + K₁ * γ k := by
      have : 0 ≤ K₁ := (by positivity); have := mul_le_mul_of_nonneg_left hU1_bd hG2_nn
      have hG : Gbar 2 k * (1 - γ 1 * (μ_t / 2)) = Gbar 1 k := by
        dsimp only [Gbar]; rw [prodFactor_succ_left γ (μ_t / 2) hk, mul_comm]
      nlinarith
    have hsum_sq :
        B * (∑ s ∈ Finset.Icc 2 k, Gbar (s + 1) k * γ s ^ 2) ≤ (4 / μ_t) * B * γ k := by
      have hIcc : ∑ s ∈ Finset.Icc 2 k, Gbar (s + 1) k * γ s ^ 2 ≤
          ∑ s ∈ Finset.Icc 1 k, γ s ^ 2 * Gbar (s + 1) k := by
        rw [Finset.sum_congr rfl fun s _ ↦ mul_comm (Gbar (s + 1) k) (γ s ^ 2)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
          fun s _ _ ↦ mul_nonneg (sq_nonneg _) (prodFactor_half_nonneg hLh hC3 hγ (by omega))
      have hsum_le : ∑ s ∈ Finset.Icc 2 k, Gbar (s + 1) k * γ s ^ 2 ≤ (4 / μ_t) * γ k :=
        (hIcc.trans (sum_sq_mul_prodFactor_le hμ_half (fun j _ ↦ hγ.pos j)
          (fun _ _ _ hij ↦ hγ.antitone hij) (by rw [le_div_iff₀ hμ_half]; linarith)
          hrat_half hk)).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left hsum_le (by dsimp only [B, ubCoeffB]; positivity)).trans_eq
        (by ring)
    have htel_bd : 3 * L_hat * (∑ s ∈ Finset.Icc 2 k, Gbar (s + 1) k *
          (γ s * U (s - 1) - γ (s - 1) * U (s - 2))) ≤ (3 / 2) * L_hat * olΔ * γ k := by
      have hU_prev := (ubSeq_bounds σ hΔ0 hμ_t hLh hC1 hC2 hC3 hς hγ (k - 1)).2
      have hsum := sum_prodFactor_diff_le hμ_t hLh hC3 hγ (fun s ↦
        mul_nonneg (hγ.pos s).le (ubSeq_bounds σ hΔ0 hμ_t hLh hC1 hC2 hC3 hς hγ (s - 1)).1) hk2
      exact (mul_le_mul_of_nonneg_left (hsum.trans (show γ k * U (k - 1) ≤ (olΔ / 2) * γ k by
        nlinarith [(hγ.pos k).le])) (by positivity : 0 ≤ 3 * L_hat)).trans_eq (by ring)
    have hfinal := mul_le_mul_of_nonneg_right hK1_le_fluct (hγ.pos k).le; linarith

end LemmaBdd

/-! ### 2. Main Convergence Theorems and Harmonic Rate -/

section MainTheorems

private theorem admissible_param_signs {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [MeasurableSpace Z] [PseudoMetricSpace Z]
    {μ L σ ε L_PH L_bar L_hat : ℝ} {D : E → Measure Z} {P : Kernel (E × Z) Z}
    {gradL hatGradL : E → Z → E} {θ_ps : E} {γ : ℕ → ℝ} (hlip : IsJointLipschitzGrad L gradL)
    (hnoise : IsLocallyBoundedGradNoise σ D gradL θ_ps)
    (hsmooth : IsSmoothPoissonKernel L_PH P hatGradL)
    (hLhat : HasLocallyBoundedPoisson L_hat P hatGradL θ_ps) (hLbar : σ + L ≤ L_bar)
    (hstab : ε * L < μ) (hγ : IsAdmissibleStepSize (effMu μ L ε) L
      (constC2 (varsigma (γ 1) (effMu μ L ε)) L_PH L_bar)
      (constC3 (varsigma (γ 1) (effMu μ L ε)) L_PH L_bar L_hat (effMu μ L ε)) L_hat γ) :
    let μ_t := effMu μ L ε; let ς := varsigma (γ 1) μ_t
    0 < μ_t ∧ 0 < L_hat ∧ 0 ≤ constC1 ς L_PH L_bar L_hat μ_t ∧
      0 ≤ constC2 ς L_PH L_bar ∧ 0 ≤ constC3 ς L_PH L_bar L_hat μ_t ∧ 1 ≤ ς := by
  have hμ_t : 0 < effMu μ L ε := by rw [effMu_apply]; linarith
  have : 0 ≤ L_bar := by
    linarith [(isLocallyBoundedGradNoise_iff.mp hnoise).1, (isJointLipschitzGrad_iff.mp hlip).1]
  have := (isSmoothPoissonKernel_iff.mp hsmooth).1
  have hLh := (hasLocallyBoundedPoisson_iff.mp hLhat).1
  have hς := one_le_varsigma (hγ.pos 1).le hμ_t.le; have := zero_le_one.trans hς
  refine ⟨hμ_t, hLh, ?_, ?_, ?_, hς⟩ <;>
    (simp only [constC1_apply, constC2_apply, constC3_apply]; positivity)

section SharedMain

variable {Ω E Z : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [MeasurableSpace Z] [PseudoMetricSpace Z]
  {P_Ω : Measure Ω} {ℱ : Filtration ℕ mΩ} {P : Kernel (E × Z) Z} {μ L σ ε L_PH L_bar L_hat : ℝ}
  {D : E → Measure Z} {ℓ : E → Z → ℝ} {gradL hatGradL : E → Z → E} {θ_ps : E} {γ : ℕ → ℝ}
  {θ : ℕ → Ω → E} {z : ℕ → Ω → Z} [IsProbabilityMeasure P_Ω] [IsMarkovKernel P]
  [∀ θ', IsProbabilityMeasure (D θ')] (hSA : IsControlledMarkovSA P_Ω ℱ P gradL γ θ z)
  (hstrong : IsStronglyConvexLoss μ ℓ gradL) (hlip : IsJointLipschitzGrad L gradL)
  (hnoise : IsLocallyBoundedGradNoise σ D gradL θ_ps) (hpois : IsPoissonSolution D P gradL hatGradL)
  (hsmooth : IsSmoothPoissonKernel L_PH P hatGradL) (hsens : IsEpsilonSensitive D ε)
  (hps : IsPerformativeStable D ℓ θ_ps) (hLhat : HasLocallyBoundedPoisson L_hat P hatGradL θ_ps)
  (hLbar : σ + L ≤ L_bar) (hstab : ε * L < μ) (hγ : IsAdmissibleStepSize (effMu μ L ε) L
    (constC2 (varsigma (γ 1) (effMu μ L ε)) L_PH L_bar)
    (constC3 (varsigma (γ 1) (effMu μ L ε)) L_PH L_bar L_hat (effMu μ L ε)) L_hat γ)
  (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2) (hintℓ : ∀ θ' θ'', Integrable (ℓ θ') (D θ''))
  (hintg : ∀ θ' θ'', Integrable (gradL θ') (D θ''))
  (hint0 : Integrable (fun ω ↦ ‖θ 0 ω - θ_ps‖ ^ 2) P_Ω)

include hSA hstrong hlip hnoise hpois hsmooth hsens hps hLhat hLbar hstab hγ hd hintℓ hintg hint0

/-- **Uniform MSE boundedness under Theorem 1 hypotheses** (`\label{th:main}`, Lemma 3(i)):
under Assumptions 1–6 (`ε * L < μ`), `IsPerformativeStable`, and `HasLocallyBoundedPoisson`, MSE
stays bounded by `barDelta`. -/
theorem thm_main_bounded_mse :
    let μ_t := effMu μ L ε; let ς := varsigma (γ 1) μ_t; let C₁ := constC1 ς L_PH L_bar L_hat μ_t
    ∀ k : ℕ, ∫ ω, ‖θ k ω - θ_ps‖ ^ 2 ∂P_Ω ≤
      barDelta (∫ ω, ‖θ 0 ω - θ_ps‖ ^ 2 ∂P_Ω) ς L_hat σ C₁ μ_t := by
  dsimp only; obtain ⟨hμ_t, hLh, hC1, hC2, hC3, hς⟩ :=
    admissible_param_signs hlip hnoise hsmooth hLhat hLbar hstab hγ
  exact lemma_repaired_bdd_part1 (integral_nonneg fun _ ↦ sq_nonneg _) hμ_t hLh hC1 hC2 hC3
    hς hγ fun _ hk ↦ poisson_mse_ineq hSA hstrong hlip hnoise hpois hsmooth hsens hps hLhat
      hLbar hμ_t hγ hd hintℓ hintg hint0 hk

/-- **Theorem 1** (`\label{th:main}`, `main.tex:426-447`):
under Assumptions 1–6 (`ε * L < μ`) and `HasLocallyBoundedPoisson`, MSE decays with
`prodFactor` plus `O(γ k)` for all `k ≥ 1`. -/
theorem thm_main_convergence :
    let μ_t := effMu μ L ε; let ς := varsigma (γ 1) μ_t
    let C₁ := constC1 ς L_PH L_bar L_hat μ_t; let C₃ := constC3 ς L_PH L_bar L_hat μ_t
    let Δ₀ := ∫ ω, ‖θ 0 ω - θ_ps‖ ^ 2 ∂P_Ω
    ∀ k : ℕ, 1 ≤ k → ∫ ω, ‖θ k ω - θ_ps‖ ^ 2 ∂P_Ω ≤ prodFactor γ (μ_t / 2) 1 k * Δ₀ +
      fluctuationConst ς L_hat σ C₁ C₃ μ_t (barDelta Δ₀ ς L_hat σ C₁ μ_t) * γ k := by
  dsimp only; obtain ⟨hμ_t, hLh, hC1, hC2, hC3, hς⟩ :=
    admissible_param_signs hlip hnoise hsmooth hLhat hLbar hstab hγ
  exact lemma_repaired_bdd_part2 (integral_nonneg fun _ ↦ sq_nonneg _) hμ_t hLh hC1 hC2 hC3
    hς (fun _ hk ↦ hγ.prev_le_varsigma_mul hμ_t.le hk) hγ fun _ hk ↦
      poisson_mse_ineq hSA hstrong hlip hnoise hpois hsmooth hsens hps hLhat hLbar hμ_t hγ
        hd hintℓ hintg hint0 hk

/-- **Exponential-transient form of Theorem 1** (`main.tex:452`): replaces `prodFactor` by
`Real.exp (-(effMu μ L ε / 2) * ∑ i ∈ Finset.Icc 1 k, γ i)`. -/
theorem thm_main_exp_transient :
    let μ_t := effMu μ L ε; let ς := varsigma (γ 1) μ_t
    let C₁ := constC1 ς L_PH L_bar L_hat μ_t; let C₃ := constC3 ς L_PH L_bar L_hat μ_t
    let Δ₀ := ∫ ω, ‖θ 0 ω - θ_ps‖ ^ 2 ∂P_Ω
    ∀ k : ℕ, 1 ≤ k → ∫ ω, ‖θ k ω - θ_ps‖ ^ 2 ∂P_Ω ≤
      Real.exp (-(μ_t / 2) * ∑ i ∈ Finset.Icc 1 k, γ i) * Δ₀ +
        fluctuationConst ς L_hat σ C₁ C₃ μ_t (barDelta Δ₀ ς L_hat σ C₁ μ_t) * γ k := by
  intro μ_t ς C₁ C₃ Δ₀ k hk
  obtain ⟨_, hLh, _, _, hC3, _⟩ := admissible_param_signs hlip hnoise hsmooth hLhat hLbar hstab hγ
  have hexp : prodFactor γ (μ_t / 2) 1 k ≤ Real.exp (-(μ_t / 2) * ∑ i ∈ Finset.Icc 1 k, γ i) :=
    prodFactor_le_exp_neg_sum fun i hi ↦ by
      have := hγ.mul_effMu_le_one hLh hC3 (Finset.mem_Icc.mp hi).1; nlinarith [(hγ.pos i).le]
  linarith [thm_main_convergence hSA hstrong hlip hnoise hpois hsmooth hsens hps hLhat hLbar hstab
      hγ hd hintℓ hintg hint0 k hk,
    mul_le_mul_of_nonneg_right hexp (integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ Δ₀)]

end SharedMain

private theorem log_ratio_le_sum_harmonic {a₁ : ℝ} (ha₁ : 1 ≤ a₁) {k : ℕ} (hk : 1 ≤ k) :
    Real.log ((a₁ + (k : ℝ) + 1) / (a₁ + 1)) ≤ ∑ i ∈ Finset.Icc 1 k, 1 / (a₁ + (i : ℝ)) := by
  have hstep (i : ℕ) :
      Real.log (a₁ + (i : ℝ) + 1) - Real.log (a₁ + (i : ℝ)) ≤ 1 / (a₁ + (i : ℝ)) := by
    have hd : 0 < a₁ + (i : ℝ) := by positivity
    rw [← Real.log_div (by positivity) hd.ne']
    linarith [Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < a₁ + (i : ℝ) + 1) hd),
      show (a₁ + (i : ℝ) + 1) / (a₁ + (i : ℝ)) - 1 = 1 / (a₁ + (i : ℝ)) by
        field_simp [hd.ne']; ring]
  rw [Real.log_div (by positivity) (by positivity)]
  induction k, hk using Nat.le_induction with
  | base => simpa using hstep 1
  | succ k hk ih =>
    rw [icc_insert_right (by omega : 1 ≤ k + 1), Nat.add_sub_cancel, Finset.sum_insert (by simp)]
    have hs := hstep (k + 1); push_cast at hs ⊢; rw [← add_assoc] at hs ⊢; linarith

/-- **Harmonic `O(1 / k)` diminishing step-size corollary** (`main.tex:449-453`): under
Assumptions 1–6 (`ε * L < μ`), `HasLocallyBoundedPoisson`, `σ + L ≤ L_bar`, and joint strong
measurability of `gradL`, there exist `a₀ ≥ 8 / effMu μ L ε`, `a₁ ≥ 1` with `O(1 / k)` rate. -/
theorem cor_main_harmonic_rate {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [PseudoMetricSpace Z]
    {P : Kernel (E × Z) Z} [IsMarkovKernel P] {μ L σ ε L_PH L_bar L_hat : ℝ} {D : E → Measure Z}
    [∀ θ', IsProbabilityMeasure (D θ')] {ℓ : E → Z → ℝ} {gradL hatGradL : E → Z → E} {θ_ps : E}
    (hstrong : IsStronglyConvexLoss μ ℓ gradL) (hlip : IsJointLipschitzGrad L gradL)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradL))
    (hnoise : IsLocallyBoundedGradNoise σ D gradL θ_ps)
    (hpois : IsPoissonSolution D P gradL hatGradL) (hsmooth : IsSmoothPoissonKernel L_PH P hatGradL)
    (hsens : IsEpsilonSensitive D ε) (hps : IsPerformativeStable D ℓ θ_ps)
    (hLhat : HasLocallyBoundedPoisson L_hat P hatGradL θ_ps) (hLbar : σ + L ≤ L_bar)
    (hstab : ε * L < μ) (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (hintℓ : ∀ θ' θ'', Integrable (ℓ θ') (D θ''))
    (hintg : ∀ θ' θ'', Integrable (gradL θ') (D θ'')) (θ₀ : E) (z₀ : Z) :
    ∃ (a₀ a₁ : ℝ) (P_Ω : Measure (ℕ → Z)) (_ : IsProbabilityMeasure P_Ω)
      (θ : ℕ → (ℕ → Z) → E) (z : ℕ → (ℕ → Z) → Z), 8 / effMu μ L ε ≤ a₀ ∧ 1 ≤ a₁ ∧
      (∀ ω, θ 0 ω = θ₀) ∧ (∀ ω, z 0 ω = z₀) ∧ let γ := fun k : ℕ ↦ a₀ / (a₁ + (k : ℝ));
      let μ_t := effMu μ L ε; let ς := varsigma (γ 1) μ_t
      let C₁ := constC1 ς L_PH L_bar L_hat μ_t; let C₃ := constC3 ς L_PH L_bar L_hat μ_t
      let C := fluctuationConst ς L_hat σ C₁ C₃ μ_t
        (barDelta (‖θ₀ - θ_ps‖ ^ 2) ς L_hat σ C₁ μ_t);
      IsControlledMarkovSA P_Ω Filtration.piLE P gradL γ θ z ∧
      IsAdmissibleStepSize μ_t L (constC2 ς L_PH L_bar) C₃ L_hat γ ∧ ∀ k : ℕ, 1 ≤ k →
        ∫ ω, ‖θ k ω - θ_ps‖ ^ 2 ∂P_Ω ≤ Real.exp (-(μ_t / 2) * ∑ i ∈ Finset.Icc 1 k, γ i) *
          ‖θ₀ - θ_ps‖ ^ 2 + C * γ k ∧ ∫ ω, ‖θ k ω - θ_ps‖ ^ 2 ∂P_Ω ≤
          ((a₁ + 1) * ‖θ₀ - θ_ps‖ ^ 2 + C * a₀) / (a₁ + (k : ℝ)) := by
  have hμ_t : 0 < effMu μ L ε := by rw [effMu_apply]; linarith
  have hLb : 0 ≤ L_bar := by
    linarith [(isLocallyBoundedGradNoise_iff.mp hnoise).1, (isJointLipschitzGrad_iff.mp hlip).1]
  obtain ⟨a₀, a₁, ha₀, ha₁, hγ⟩ := exists_harmonic_isAdmissibleStepSize (L := L) hμ_t
    (isSmoothPoissonKernel_iff.mp hsmooth).1 hLb (hasLocallyBoundedPoisson_iff.mp hLhat).1
  let γ := fun k : ℕ ↦ a₀ / (a₁ + (k : ℝ))
  obtain ⟨P_Ω, hPΩ, θ, z, hθ0, hz0, hSA⟩ := exists_isControlledMarkovSA P hgrad_sm γ θ₀ z₀
  have hint0 : Integrable (fun ω ↦ ‖θ 0 ω - θ_ps‖ ^ 2) P_Ω :=
    (integrable_const (‖θ₀ - θ_ps‖ ^ 2)).congr (Filter.Eventually.of_forall fun ω ↦ by simp [hθ0])
  have hΔ0 : ∫ ω, ‖θ 0 ω - θ_ps‖ ^ 2 ∂P_Ω = ‖θ₀ - θ_ps‖ ^ 2 := by
    simp_rw [hθ0]; rw [integral_const, probReal_univ, one_smul]
  refine ⟨a₀, a₁, P_Ω, hPΩ, θ, z, ha₀, ha₁, hθ0, hz0, hSA, hγ, fun k hk ↦ ?_⟩
  have hexp_bd := thm_main_exp_transient hSA hstrong hlip hnoise hpois hsmooth hsens hps hLhat
    hLbar hstab hγ hd hintℓ hintg hint0 k hk
  rw [hΔ0] at hexp_bd; refine ⟨hexp_bd, hexp_bd.trans ?_⟩
  have hsum_eq : ∑ i ∈ Finset.Icc 1 k, γ i = a₀ * ∑ i ∈ Finset.Icc 1 k, 1 / (a₁ + (i : ℝ)) := by
    simp only [γ, Finset.mul_sum, mul_one_div]
  have hlog := log_ratio_le_sum_harmonic ha₁ hk
  have hmul := mul_le_mul_of_nonneg_right
    (by linarith [(div_le_iff₀ hμ_t).mp ha₀] : 1 ≤ (effMu μ L ε / 2) * a₀)
    ((Real.log_nonneg ((one_le_div (by positivity : 0 < a₁ + 1)).mpr (by linarith))).trans hlog)
  have h1 := Real.exp_le_exp.mpr (by rw [hsum_eq, ← mul_assoc]; linarith :
    -(effMu μ L ε / 2) * ∑ i ∈ Finset.Icc 1 k, γ i ≤ -Real.log ((a₁ + (k : ℝ) + 1) / (a₁ + 1)))
  rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) (by positivity)), inv_div] at h1
  have hexp_le : Real.exp (-(effMu μ L ε / 2) * ∑ i ∈ Finset.Icc 1 k, γ i) ≤
      (a₁ + 1) / (a₁ + (k : ℝ)) := h1.trans (div_le_div_of_nonneg_left (by positivity)
    (add_pos_of_pos_of_nonneg (by linarith) (Nat.cast_nonneg k)) (by linarith))
  calc Real.exp (-(effMu μ L ε / 2) * ∑ i ∈ Finset.Icc 1 k, γ i) * ‖θ₀ - θ_ps‖ ^ 2 + _
      ≤ ((a₁ + 1) / (a₁ + (k : ℝ))) * ‖θ₀ - θ_ps‖ ^ 2 + _ := by gcongr
    _ = _ := by dsimp only [γ]; ring

/-- **Constant step-size trajectory convergence corollary** (`main.tex:449, 452`): under
Assumptions 1–6 (`ε * L < μ`), `HasLocallyBoundedPoisson`, `σ + L ≤ L_bar`, and joint strong
measurability of `gradL`, there exists `γ₀ > 0` such that the constant schedule `γ k = γ₀`
admits a coupled process with geometric transient contraction `(1 - γ₀ * (μ - L * ε) / 2) ^ k`
and `O(γ₀)` steady-state fluctuation bound. -/
theorem cor_main_const_step_rate {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [PseudoMetricSpace Z]
    {P : Kernel (E × Z) Z} [IsMarkovKernel P] {μ L σ ε L_PH L_bar L_hat : ℝ} {D : E → Measure Z}
    [∀ θ', IsProbabilityMeasure (D θ')] {ℓ : E → Z → ℝ} {gradL hatGradL : E → Z → E} {θ_ps : E}
    (hstrong : IsStronglyConvexLoss μ ℓ gradL) (hlip : IsJointLipschitzGrad L gradL)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradL))
    (hnoise : IsLocallyBoundedGradNoise σ D gradL θ_ps)
    (hpois : IsPoissonSolution D P gradL hatGradL) (hsmooth : IsSmoothPoissonKernel L_PH P hatGradL)
    (hsens : IsEpsilonSensitive D ε) (hps : IsPerformativeStable D ℓ θ_ps)
    (hLhat : HasLocallyBoundedPoisson L_hat P hatGradL θ_ps) (hLbar : σ + L ≤ L_bar)
    (hstab : ε * L < μ) (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (hintℓ : ∀ θ' θ'', Integrable (ℓ θ') (D θ''))
    (hintg : ∀ θ' θ'', Integrable (gradL θ') (D θ'')) (θ₀ : E) (z₀ : Z) :
    ∃ (γ₀ : ℝ) (P_Ω : Measure (ℕ → Z)) (_ : IsProbabilityMeasure P_Ω)
      (θ : ℕ → (ℕ → Z) → E) (z : ℕ → (ℕ → Z) → Z), 0 < γ₀ ∧
      (∀ ω, θ 0 ω = θ₀) ∧ (∀ ω, z 0 ω = z₀) ∧
      let μ_t := effMu μ L ε; let ς := varsigma γ₀ μ_t
      let C₁ := constC1 ς L_PH L_bar L_hat μ_t; let C₃ := constC3 ς L_PH L_bar L_hat μ_t
      let C := fluctuationConst ς L_hat σ C₁ C₃ μ_t
        (barDelta (‖θ₀ - θ_ps‖ ^ 2) ς L_hat σ C₁ μ_t);
      IsControlledMarkovSA P_Ω Filtration.piLE P gradL (fun _ ↦ γ₀) θ z ∧
      IsAdmissibleStepSize μ_t L (constC2 ς L_PH L_bar) C₃ L_hat (fun _ ↦ γ₀) ∧ ∀ k : ℕ, 1 ≤ k →
        ∫ ω, ‖θ k ω - θ_ps‖ ^ 2 ∂P_Ω ≤ (1 - γ₀ * (μ_t / 2)) ^ k * ‖θ₀ - θ_ps‖ ^ 2 + C * γ₀ ∧
        ∫ ω, ‖θ k ω - θ_ps‖ ^ 2 ∂P_Ω ≤
          Real.exp (-(μ_t / 2) * ((k : ℝ) * γ₀)) * ‖θ₀ - θ_ps‖ ^ 2 + C * γ₀ := by
  have hμ_t : 0 < effMu μ L ε := by rw [effMu_apply]; linarith
  have hLb : 0 ≤ L_bar := by
    linarith [(isLocallyBoundedGradNoise_iff.mp hnoise).1, (isJointLipschitzGrad_iff.mp hlip).1]
  obtain ⟨γ₀, hγ₀, hγ⟩ := exists_const_isAdmissibleStepSize (L := L) hμ_t
    (isSmoothPoissonKernel_iff.mp hsmooth).1 hLb (hasLocallyBoundedPoisson_iff.mp hLhat).1
  obtain ⟨P_Ω, hPΩ, θ, z, hθ0, hz0, hSA⟩ :=
    exists_isControlledMarkovSA P hgrad_sm (fun _ ↦ γ₀) θ₀ z₀
  have hint0 : Integrable (fun ω ↦ ‖θ 0 ω - θ_ps‖ ^ 2) P_Ω :=
    (integrable_const (‖θ₀ - θ_ps‖ ^ 2)).congr (Filter.Eventually.of_forall fun ω ↦ by simp [hθ0])
  have hΔ0 : ∫ ω, ‖θ 0 ω - θ_ps‖ ^ 2 ∂P_Ω = ‖θ₀ - θ_ps‖ ^ 2 := by
    simp_rw [hθ0]; rw [integral_const, probReal_univ, one_smul]
  refine ⟨γ₀, P_Ω, hPΩ, θ, z, hγ₀, hθ0, hz0, hSA, hγ, fun k hk ↦ ?_⟩
  have hconv := thm_main_convergence hSA hstrong hlip hnoise hpois hsmooth hsens hps hLhat
    hLbar hstab hγ hd hintℓ hintg hint0 k hk
  have hexp := thm_main_exp_transient hSA hstrong hlip hnoise hpois hsmooth hsens hps hLhat
    hLbar hstab hγ hd hintℓ hintg hint0 k hk
  have hprod : prodFactor (fun _ : ℕ ↦ γ₀) (effMu μ L ε / 2) 1 k =
      (1 - γ₀ * (effMu μ L ε / 2)) ^ k := by
    rw [prodFactor_apply, Finset.prod_const, Nat.card_Icc]; simp
  have hsum : ∑ _i ∈ Finset.Icc 1 k, γ₀ = (k : ℝ) * γ₀ := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  rw [hΔ0, hprod] at hconv
  rw [hΔ0, hsum] at hexp
  exact ⟨hconv, hexp⟩

end MainTheorems

/-! ### 3. Non-Degenerate 2D Joint Witness (`exists_thm_main_joint_witness_2d`) -/

section Witness2D

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)
private def w2dClamp (v : Vec2) : Vec2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ max (-1) (min 1 (v i)))
private theorem w2dClamp_mem (v : Vec2) (i : Fin 2) : -1 ≤ w2dClamp v i ∧ w2dClamp v i ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
private theorem w2dClamp_self {v : Vec2} (h : ∀ i : Fin 2, -1 ≤ v i ∧ v i ≤ 1) :
    w2dClamp v = v := by ext i; exact max_eq_right (h i).1 ▸ min_eq_right (h i).2 ▸ rfl
private theorem norm_w2dClamp_sub_le (x y : Vec2) : ‖w2dClamp x - w2dClamp y‖ ≤ ‖x - y‖ :=
  le_of_sq_le_sq (by
    simp_rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have h : |max (-1) (min 1 (x i)) - max (-1) (min 1 (y i))| ≤ |x i - y i| :=
      ((abs_max_sub_max_le_max (-1) (min 1 (x i)) (-1) (min 1 (y i))).trans_eq (by simp)).trans
        ((abs_min_sub_min_le_max 1 (x i) 1 (y i)).trans_eq (by simp))
    simpa [w2dClamp, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2) (norm_nonneg _)
private theorem norm_w2dClamp_le (v : Vec2) : ‖w2dClamp v‖ ≤ 2 := le_of_sq_le_sq (by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h1 i : ‖w2dClamp v i‖ ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [w2dClamp_mem v i]
  linarith [h1 0, h1 1]) (by norm_num)
private theorem continuous_w2dClamp : Continuous w2dClamp :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa [dist_eq_norm] using norm_w2dClamp_sub_le x y).continuous
private def w2dU : Vec2 := !₂[1 / 2, 0]
private def w2dMean (θ : Vec2) : Vec2 := !₂[1 / 4, 1 / 4] + (1 / 8 : ℝ) • w2dClamp θ
private theorem continuous_w2dMean : Continuous w2dMean :=
  continuous_const.add (continuous_w2dClamp.const_smul (1 / 8 : ℝ))
private theorem norm_w2dMean_sub_le (x y : Vec2) :
    ‖w2dMean x - w2dMean y‖ ≤ (1 / 8) * ‖x - y‖ := by
  rw [show w2dMean x - w2dMean y = (1 / 8 : ℝ) • (w2dClamp x - w2dClamp y) by
      simp [w2dMean, smul_sub], norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact mul_le_mul_of_nonneg_left (norm_w2dClamp_sub_le x y) (by norm_num)
private theorem w2dClamp_mean_add_sub_u (θ : Vec2) : w2dClamp (w2dMean θ + w2dU) =
    w2dMean θ + w2dU ∧ w2dClamp (w2dMean θ - w2dU) = w2dMean θ - w2dU := by
  constructor <;> refine w2dClamp_self fun i ↦ ?_ <;> (fin_cases i <;>
    simp [w2dMean, w2dU] <;> constructor <;> linarith [w2dClamp_mem θ 0, w2dClamp_mem θ 1])
private def w2dDist (θ : Vec2) : Measure Vec2 := (1 / 2 : ℝ≥0∞) •
  Measure.dirac (w2dMean θ + w2dU) + (1 / 2 : ℝ≥0∞) • Measure.dirac (w2dMean θ - w2dU)
private theorem half_ne_top : (1 / 2 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
private theorem int_half_dirac {F : Type*} [NormedAddCommGroup F] (p : Vec2)
    (f : Vec2 → F) : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac p) :=
  (integrable_dirac (by simp)).smul_measure half_ne_top
private theorem integrable_w2dDist {F : Type*} [NormedAddCommGroup F]
    (θ : Vec2) (f : Vec2 → F) : Integrable f (w2dDist θ) :=
  (int_half_dirac _ f).add_measure (int_half_dirac _ f)
private theorem integral_w2dDist {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (θ : Vec2) (f : Vec2 → F) : ∫ z, f z ∂(w2dDist θ) =
      (1 / 2 : ℝ) • f (w2dMean θ + w2dU) + (1 / 2 : ℝ) • f (w2dMean θ - w2dU) := by
  rw [w2dDist, integral_add_measure (int_half_dirac _ f) (int_half_dirac _ f),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num]
private def w2dKernel : Kernel (Vec2 × Vec2) Vec2 where
  toFun q := (1 / 2 : ℝ≥0∞) • w2dDist q.1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (w2dClamp q.2)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    have hd {f : Vec2 × Vec2 → Vec2} (hf : Continuous f) :
        Measurable fun q ↦ Measure.dirac (f q) s := by
      simp_rw [Measure.dirac_apply' _ hs]
      exact (measurable_const.indicator hs).comp hf.measurable
    have hm : Continuous (fun q : Vec2 × Vec2 ↦ w2dMean q.1) :=
      continuous_w2dMean.comp continuous_fst
    simp only [w2dDist, add_apply, smul_apply, smul_eq_mul]
    exact ((((hd (hm.add continuous_const)).const_mul _).add ((hd
      (hm.sub continuous_const)).const_mul _)).const_mul _).add
      ((hd (continuous_w2dClamp.comp continuous_snd)).const_mul _)
private def w2dLoss (θ z : Vec2) : ℝ := (1 / 2 : ℝ) * ‖θ - w2dClamp z‖ ^ 2
private def w2dGradL (θ z : Vec2) : Vec2 := θ - w2dClamp z
private def w2dPoisson (θ z : Vec2) : Vec2 := (-2 : ℝ) • (w2dClamp z - w2dMean θ)
private theorem decoupledGrad_w2d (θ θ' : Vec2) :
    decoupledGrad w2dDist w2dGradL θ θ' = θ - w2dMean θ' := by
  rw [decoupledGrad_apply, integral_w2dDist]; simp only [w2dGradL, (w2dClamp_mean_add_sub_u θ').1,
    (w2dClamp_mean_add_sub_u θ').2]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
private theorem kernelExpect_w2dPoisson (θ z : Vec2) :
    kernelExpect (sliceKernel w2dKernel θ) (w2dPoisson θ) z = w2dMean θ - w2dClamp z := by
  rw [kernelExpect_apply, sliceKernel_apply]; simp only [w2dKernel, Kernel.coe_mk]
  rw [integral_add_measure ((integrable_w2dDist θ _).smul_measure half_ne_top)
      (int_half_dirac _ _), integral_smul_measure, integral_smul_measure, integral_w2dDist,
    integral_dirac, show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num]
  simp only [w2dPoisson, (w2dClamp_mean_add_sub_u θ).1, (w2dClamp_mean_add_sub_u θ).2,
    w2dClamp_self (w2dClamp_mem z)]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

/-- **Non-degenerate 2D joint satisfiability witness for Theorem 1 and `cor_main_harmonic_rate`**:
on `EuclideanSpace ℝ (Fin 2)` with `θ₀ ≠ θ_ps` and `P (0, !₂[1, 0]) ≠ P (0, !₂[0, 1])`,
all Theorem 1 hypotheses hold jointly with `O(1 / k)` harmonic trajectory convergence. -/
theorem exists_thm_main_joint_witness_2d :
    ∃ (D : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
      (_ : ∀ θ, IsProbabilityMeasure (D θ)) (P : Kernel (EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) (_ : IsMarkovKernel P)
      (ℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) (gradL hatGradL :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (θ_ps θ₀ z₀ : EuclideanSpace ℝ (Fin 2)) (μ L σ ε L_PH L_bar L_hat : ℝ),
      θ₀ ≠ θ_ps ∧ P (0, !₂[1, 0]) ≠ P (0, !₂[0, 1]) ∧ IsStronglyConvexLoss μ ℓ gradL ∧
      IsJointLipschitzGrad L gradL ∧ StronglyMeasurable (Function.uncurry gradL) ∧
      IsLocallyBoundedGradNoise σ D gradL θ_ps ∧ IsPoissonSolution D P gradL hatGradL ∧
      IsSmoothPoissonKernel L_PH P hatGradL ∧ IsEpsilonSensitive D ε ∧
      IsPerformativeStable D ℓ θ_ps ∧ HasLocallyBoundedPoisson L_hat P hatGradL θ_ps ∧
      σ + L ≤ L_bar ∧ ε * L < μ ∧ (∀ θ' θ'', Integrable (ℓ θ') (D θ'')) ∧
      (∀ θ' θ'', Integrable (gradL θ') (D θ'')) ∧ ∃ (a₀ a₁ : ℝ)
        (P_Ω : Measure (ℕ → EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure P_Ω)
        (θ z : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)),
        8 / effMu μ L ε ≤ a₀ ∧ 1 ≤ a₁ ∧ (∀ ω, θ 0 ω = θ₀) ∧ (∀ ω, z 0 ω = z₀) ∧
        let γ := fun k : ℕ ↦ a₀ / (a₁ + (k : ℝ)); let μ_t := effMu μ L ε
        let ς := varsigma (γ 1) μ_t; let C₁ := constC1 ς L_PH L_bar L_hat μ_t
        let C₃ := constC3 ς L_PH L_bar L_hat μ_t
        let C := fluctuationConst ς L_hat σ C₁ C₃ μ_t
          (barDelta (‖θ₀ - θ_ps‖ ^ 2) ς L_hat σ C₁ μ_t);
        IsControlledMarkovSA P_Ω Filtration.piLE P gradL γ θ z ∧
        IsAdmissibleStepSize μ_t L (constC2 ς L_PH L_bar) C₃ L_hat γ ∧ ∀ k : ℕ, 1 ≤ k →
          ∫ ω, ‖θ k ω - θ_ps‖ ^ 2 ∂P_Ω ≤ Real.exp (-(μ_t / 2) * ∑ i ∈ Finset.Icc 1 k, γ i) *
            ‖θ₀ - θ_ps‖ ^ 2 + C * γ k ∧ ∫ ω, ‖θ k ω - θ_ps‖ ^ 2 ∂P_Ω ≤
            ((a₁ + 1) * ‖θ₀ - θ_ps‖ ^ 2 + C * a₀) / (a₁ + (k : ℝ)) := by
  have hD_prob (θ : Vec2) : IsProbabilityMeasure (w2dDist θ) :=
    ⟨by simp [w2dDist, ENNReal.inv_two_add_inv_two]⟩
  have hP_mkv : IsMarkovKernel w2dKernel :=
    ⟨fun q ↦ ⟨by simp [w2dKernel, (hD_prob q.1).measure_univ, ENNReal.inv_two_add_inv_two]⟩⟩
  let θ_ps : Vec2 := !₂[2 / 7, 2 / 7]; let θ₀ : Vec2 := !₂[1, -1]
  have hne_ps : θ₀ ≠ θ_ps := fun h ↦ by have := congrArg (· 0) h; norm_num [θ₀, θ_ps] at this
  have hne_P : w2dKernel (0, !₂[1, 0]) ≠ w2dKernel (0, !₂[0, 1]) := fun heq ↦ by
    have hs := congrArg (· {(!₂[1, 0] : Vec2)}) heq
    have hc1 : w2dClamp !₂[1, 0] = !₂[1, 0] := by ext i; fin_cases i <;> simp [w2dClamp]
    have hc2 : w2dClamp !₂[0, 1] = !₂[0, 1] := by ext i; fin_cases i <;> simp [w2dClamp]
    simp only [w2dKernel, Kernel.coe_mk, add_apply, smul_apply, hc1, hc2, Measure.dirac_apply' _
      (MeasurableSet.singleton _), Set.indicator_singleton, Pi.one_apply, smul_eq_mul,
      ENNReal.add_right_inj (ENNReal.mul_ne_top half_ne_top (measure_ne_top _ _))] at hs
    simp [show (!₂[0, 1] : Vec2) ≠ !₂[1, 0] from fun h ↦ by simpa using congrArg (· 0) h] at hs
  have hstrong : IsStronglyConvexLoss 1 w2dLoss w2dGradL := isStronglyConvexLoss_iff.mpr
    ⟨zero_lt_one, fun θ z ↦ ((TauCeti.hasFDerivAt_norm_sq_sub (w2dClamp z) θ).const_mul
      (1 / 2)).congr_fderiv (by ext v; simp [w2dGradL]), fun z ↦ by
      rw [strongConvexOn_iff_convex, show (fun θ : Vec2 ↦ w2dLoss θ z - 1 / (2 : ℝ) * ‖θ‖ ^ 2) =
          fun θ : Vec2 ↦ ‖w2dClamp z‖ ^ 2 / 2 - (innerSL ℝ (w2dClamp z)) θ by
        ext θ; dsimp only [w2dLoss]; rw [norm_sub_sq_real, innerSL_apply_apply, real_inner_comm]
        ring]
      exact (convexOn_const _ convex_univ).sub
        ((innerSL ℝ (w2dClamp z)).toLinearMap.concaveOn convex_univ)⟩
  have hlip : IsJointLipschitzGrad 1 w2dGradL := isJointLipschitzGrad_iff.mpr ⟨zero_le_one,
    fun θ θ' z z' ↦ by
      rw [one_mul, dist_eq_norm, show w2dGradL θ z - w2dGradL θ' z' = (θ - θ') - (w2dClamp z -
        w2dClamp z') by dsimp only [w2dGradL]; abel]
      linarith [norm_sub_le (θ - θ') (w2dClamp z - w2dClamp z'), norm_w2dClamp_sub_le z z']⟩
  have hgrad_sm : StronglyMeasurable (Function.uncurry w2dGradL) :=
    (continuous_fst.sub (continuous_w2dClamp.comp continuous_snd)).stronglyMeasurable
  have hps_mean : w2dMean θ_ps = θ_ps := by
    have hc := w2dClamp_self (v := θ_ps) fun i ↦ by fin_cases i <;> norm_num [θ_ps]
    ext i; fin_cases i <;> (simp [w2dMean, hc, θ_ps]; norm_num)
  have hps_norm : ‖θ_ps‖ ≤ 1 := le_of_sq_le_sq (by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, θ_ps]; norm_num) (by norm_num)
  have hnoise : IsLocallyBoundedGradNoise 3 w2dDist w2dGradL θ_ps :=
    isLocallyBoundedGradNoise_iff.mpr ⟨by norm_num, fun θ z ↦ by
      rw [decoupledGrad_w2d, hps_mean, show w2dGradL θ z - (θ - θ_ps) = θ_ps - w2dClamp z by
        dsimp only [w2dGradL]; abel]
      linarith [norm_sub_le θ_ps (w2dClamp z), norm_w2dClamp_le z, norm_nonneg (θ - θ_ps)]⟩
  have hpois : IsPoissonSolution w2dDist w2dKernel w2dGradL w2dPoisson :=
    isPoissonSolution_iff.mpr ⟨(((continuous_w2dClamp.comp continuous_snd).sub
        (continuous_w2dMean.comp continuous_fst)).const_smul (-2 : ℝ)).stronglyMeasurable,
      fun θ z ↦ by rw [decoupledGrad_w2d, kernelExpect_w2dPoisson]; ext i
                   simp only [w2dGradL, w2dPoisson, PiLp.sub_apply, PiLp.smul_apply,
                     smul_eq_mul]; ring⟩
  have hsmooth : IsSmoothPoissonKernel (1 / 8) w2dKernel w2dPoisson :=
    isSmoothPoissonKernel_iff.mpr ⟨by norm_num, fun θ θ' z ↦ by
      rw [kernelExpect_w2dPoisson, kernelExpect_w2dPoisson, show (w2dMean θ - w2dClamp z) -
        (w2dMean θ' - w2dClamp z) = w2dMean θ - w2dMean θ' by abel]
      exact norm_w2dMean_sub_le θ θ'⟩
  have hsens : IsEpsilonSensitive w2dDist (1 / 8) := isEpsilonSensitive_iff.mpr ⟨by norm_num,
    fun θ θ' ↦ by
      let f (a s : Vec2) : Measure Vec2 := (1 / 2 : ℝ≥0∞) • Measure.dirac (w2dMean a + s)
      have hs s : TauCeti.wassersteinEDist 1 (f θ s) (f θ' s) =
          (1 / 2 : ℝ≥0∞) * edist (w2dMean θ) (w2dMean θ') := by
        rw [TauCeti.wassersteinEDist_smul (by norm_num) half_ne_top,
          TauCeti.wassersteinEDist_dirac_dirac one_ne_zero]; simp [edist_dist, dist_eq_norm]
      have h1 := TauCeti.wassersteinEDist_add_rpow_le (p := (1 : ℝ≥0∞)) (f θ w2dU) (f θ (-w2dU))
        (f θ' w2dU) (f θ' (-w2dU))
      simp only [hs, ENNReal.toReal_one, ENNReal.rpow_one, ← add_mul, ENNReal.add_halves,
        one_mul] at h1
      dsimp only [f] at h1; rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← w2dDist, ← w2dDist] at h1
      exact h1.trans (by simpa only [edist_dist, dist_eq_norm] using
        ENNReal.ofReal_le_ofReal (norm_w2dMean_sub_le θ θ'))⟩
  have hintℓ := fun θ' θ'' ↦ integrable_w2dDist θ'' (w2dLoss θ')
  have hintg := fun θ' θ'' ↦ integrable_w2dDist θ'' (w2dGradL θ')
  have hps : IsPerformativeStable w2dDist w2dLoss θ_ps := by
    have hsc : StrongConvexOn Set.univ 1 (fun θ' ↦ decoupledRisk w2dDist w2dLoss θ' θ_ps) := by
      simpa only [decoupledRisk_apply] using strongConvexOn_integral convex_univ
        (isStronglyConvexLoss_iff.mp hstrong).2.2 fun x _ ↦ hintℓ x θ_ps
    rw [isPerformativeStable_iff_decoupledGrad_eq_zero zero_le_one hsc
      ((hasLipschitzGrad_decoupledRisk zero_le_one (hlip.hasLipschitzGrad hstrong) (fun x ↦
        hintℓ x θ_ps) (fun x ↦ hintg x θ_ps)).hasFDerivAt θ_ps), decoupledGrad_w2d, hps_mean,
      sub_self]
  have hLhat : HasLocallyBoundedPoisson 6 w2dKernel w2dPoisson θ_ps :=
    hasLocallyBoundedPoisson_iff.mpr ⟨by norm_num, fun θ z ↦ by
      have hcore : ‖w2dClamp z - w2dMean θ‖ ≤ 3 * (1 + ‖θ - θ_ps‖) := by
        rw [show w2dClamp z - w2dMean θ = (w2dClamp z - θ_ps) - (w2dMean θ - θ_ps) by abel]
        linarith [norm_sub_le (w2dClamp z - θ_ps) (w2dMean θ - θ_ps),
          norm_sub_le (w2dClamp z) θ_ps, norm_w2dClamp_le z, norm_nonneg (θ - θ_ps),
          (norm_w2dMean_sub_le θ θ_ps).trans_eq' (by rw [hps_mean])]
      rw [kernelExpect_w2dPoisson, max_le_iff]
      exact ⟨by rw [w2dPoisson, norm_smul, Real.norm_eq_abs]; norm_num; linarith,
        by rw [norm_sub_rev]; linarith [norm_nonneg (θ - θ_ps)]⟩⟩
  exact ⟨w2dDist, hD_prob, w2dKernel, hP_mkv, w2dLoss, w2dGradL, w2dPoisson, θ_ps, θ₀, 0,
    1, 1, 3, 1 / 8, 1 / 8, 4, 6, hne_ps, hne_P, hstrong, hlip, hgrad_sm, hnoise, hpois, hsmooth,
    hsens, hps, hLhat, by norm_num, by norm_num, hintℓ, hintg, cor_main_harmonic_rate hstrong
      hlip hgrad_sm hnoise hpois hsmooth hsens hps hLhat (by norm_num : (3 : ℝ) + 1 ≤ 4)
      (by norm_num : (1 / 8 : ℝ) * 1 < 1) measurable_edist hintℓ hintg θ₀ 0⟩

end Witness2D

end Papers.arxiv_2110_00800
end
