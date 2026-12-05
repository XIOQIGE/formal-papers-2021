module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Akshay, D. Rabinovich, E. Campos, J.
   Biamonte, "Parameter Concentration in Quantum Approximate Optimization", arXiv:2103.11976,
   https://arxiv.org/abs/2103.11976, DOI: https://doi.org/10.1103/PhysRevA.104.L010401. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11976.DepthTwoRefinement

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Depth $p = 2$ QAOA Parameter Concentration

This module completes Section 4.2 (`Parameter concentration for p=2`, `main.tex:181-240`) of
`arXiv:2103.11976`, establishing the $O(1/n^4)$ parameter concentration theorems
(`\eqref{2_layer_concentration}`, `parameterConcentratesWith_two`, `parameterConcentrates_two`).
-/

public section

namespace Papers.arxiv_2103_11976

open Filter
open scoped Real

/-! ### Step 6: Headline $p = 2$ Parameter Concentration Theorem -/

private lemma eq_ofTwo (θ : QAOAParams 2) :
    θ = QAOAParams.ofTwo (θ.gamma 0) (θ.beta 0) (θ.gamma 1) (θ.beta 1) := by
  ext k <;> fin_cases k <;> simp

/-- Headline $p = 2$ Parameter Concentration Theorem (eq. `\eqref{2_layer_concentration}`,
`main.tex:224-228`): for any family of computational-basis target states `t n`, depth-$2$ QAOA
optimal parameters concentrate at rate $O(1/n^4)$ ($l = 4$). -/
theorem parameterConcentratesWith_two (t : (n : ℕ) → (Fin n → Bool)) :
    ParameterConcentratesWith (fun n ↦ optimalParamSet (p := 2) (t n)) 4 := by
  rcases asymptotics_two_primary with ⟨C, hC⟩
  have hC0 : 0 ≤ C := by
    rcases optimalParamSet_nonempty (p := 2) (t ((10 : ℕ) ^ 28)) with ⟨θ, hθ⟩
    rw [eq_ofTwo θ] at hθ
    by_cases hβ : θ.beta 1 ≤ Real.pi / 2
    · have h := (hC ((10 : ℕ) ^ 28) le_rfl (t _) _ _ _ _ hθ hβ).2.2.2
      have hpos : (0 : ℝ) < (((10 : ℕ) ^ 28 : ℕ) : ℝ) ^ 2 := by positivity
      exact (div_nonneg_iff.mp (le_trans (abs_nonneg _) h)).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    · push Not at hβ
      -- Reflect into primary branch.
      have hdomγ0 := hθ.1.1 0; have hdomγ1 := hθ.1.1 1
      have hdomβ0 := hθ.1.2 0; have hdomβ1 := hθ.1.2 1
      simp only [QAOAParams.ofTwo_gamma_zero, QAOAParams.ofTwo_gamma_one,
        QAOAParams.ofTwo_beta_zero, QAOAParams.ofTwo_beta_one] at hdomγ0 hdomγ1 hdomβ0 hdomβ1
      -- First map coordinates modulo domain via periodicity if any hits 0; note `β₁' = π - β₁ <
      -- π/2`.
      let mod2pi : ℝ → ℝ := fun a ↦ if a = 0 then 0 else 2 * Real.pi - a
      let modpi : ℝ → ℝ := fun a ↦ if a = 0 then 0 else Real.pi - a
      let θr := QAOAParams.ofTwo (mod2pi (θ.gamma 0)) (modpi (θ.beta 0))
        (mod2pi (θ.gamma 1)) (modpi (θ.beta 1))
      have hmod2pi : ∀ a, 0 ≤ a → a < 2 * Real.pi → 0 ≤ mod2pi a ∧ mod2pi a < 2 * Real.pi := by
        intro a ha0 ha1; dsimp [mod2pi]; split_ifs with h
        · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
        · have hpos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm h)
          exact ⟨by linarith, by linarith⟩
      have hmodpi : ∀ a, 0 ≤ a → a < Real.pi → 0 ≤ modpi a ∧ modpi a < Real.pi := by
        intro a ha0 ha1; dsimp [modpi]; split_ifs with h
        · exact ⟨le_rfl, Real.pi_pos⟩
        · have hpos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm h)
          exact ⟨by linarith, by linarith⟩
      have hθr_opt : IsOptimalParams (t ((10 : ℕ) ^ 28)) θr := by
        rw [isOptimalParams_iff_max_overlap]
        refine ⟨⟨fun k ↦ by
            fin_cases k
            · simpa [θr] using hmod2pi _ hdomγ0.1 hdomγ0.2
            · simpa [θr] using hmod2pi _ hdomγ1.1 hdomγ1.2,
          fun k ↦ by
            fin_cases k
            · simpa [θr] using hmodpi _ hdomβ0.1 hdomβ0.2
            · simpa [θr] using hmodpi _ hdomβ1.1 hdomβ1.2⟩, fun θ' _ ↦ ?_⟩
        have heq_ov : qaoaOverlap (t ((10 : ℕ) ^ 28)) θr =
            qaoaOverlap (t ((10 : ℕ) ^ 28))
              (QAOAParams.ofTwo (θ.gamma 0) (θ.beta 0) (θ.gamma 1) (θ.beta 1)).reflect := by
          have h1 : ∀ (a : ℝ), ∃ m : ℤ, mod2pi a = (2 * Real.pi - a) + m * (2 * Real.pi) :=
            fun a ↦ by
            dsimp [mod2pi]; split_ifs with ha
            · subst ha; exact ⟨-1, by push_cast; ring⟩
            · exact ⟨0, by simp⟩
          have h2 : ∀ (a : ℝ), ∃ m : ℤ, modpi a = (Real.pi - a) + m * Real.pi := fun a ↦ by
            dsimp [modpi]; split_ifs with ha
            · subst ha; exact ⟨-1, by push_cast; ring⟩
            · exact ⟨0, by simp⟩
          rcases h1 (θ.gamma 0) with ⟨m0, hm0⟩
          rcases h1 (θ.gamma 1) with ⟨m1, hm1⟩
          rcases h2 (θ.beta 0) with ⟨k0, hk0⟩
          rcases h2 (θ.beta 1) with ⟨k1, hk1⟩
          rw [qaoaOverlap_eq_scaled, qaoaOverlap_eq_scaled]
          congr 2
          let base := (QAOAParams.ofTwo (θ.gamma 0) (θ.beta 0) (θ.gamma 1) (θ.beta 1)).reflect
          have hs1 := scaledAmplitude_add_two_pi_gamma (n := (10 : ℕ) ^ 28) base 0 m0
          let b1 : QAOAParams 2 :=
            ⟨Function.update base.gamma 0 (base.gamma 0 + m0 * (2 * Real.pi)), base.beta⟩
          have hs2 := scaledAmplitude_add_two_pi_gamma (n := (10 : ℕ) ^ 28) b1 1 m1
          let b2 : QAOAParams 2 :=
            ⟨Function.update b1.gamma 1 (b1.gamma 1 + m1 * (2 * Real.pi)), b1.beta⟩
          have hs3 := norm_scaledAmplitude_add_pi_beta (n := (10 : ℕ) ^ 28) b2 0 k0
          let b3 : QAOAParams 2 := ⟨b2.gamma, Function.update b2.beta 0 (b2.beta 0 + k0 * Real.pi)⟩
          have hs4 := norm_scaledAmplitude_add_pi_beta (n := (10 : ℕ) ^ 28) b3 1 k1
          have hθr_eq : θr = ⟨b3.gamma, Function.update b3.beta 1 (b3.beta 1 + k1 * Real.pi)⟩ := by
            ext k <;> fin_cases k <;> simp [θr, b3, b2, b1, base, hm0, hm1, hk0, hk1]
          rw [hθr_eq, hs4, hs3, hs2, hs1]
        rw [heq_ov, qaoaOverlap_reflect]
        exact qaoaOverlap_le_of_isOptimalParams hθ θ'
      have hβr : modpi (θ.beta 1) ≤ Real.pi / 2 := by
        dsimp [modpi]
        have hne : θ.beta 1 ≠ 0 := by linarith [Real.pi_pos]
        simp only [hne, ↓reduceIte]; linarith
      have h := (hC ((10 : ℕ) ^ 28) le_rfl (t _) _ _ _ _ hθr_opt hβr).2.2.2
      have hpos : (0 : ℝ) < (((10 : ℕ) ^ 28 : ℕ) : ℝ) ^ 2 := by positivity
      exact (div_nonneg_iff.mp (le_trans (abs_nonneg _) h)).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  refine ⟨by norm_num, 4 * (30 + 2 * C) ^ 2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop ((10 : ℕ) ^ 28)] with n hn
  refine ⟨optimalParamSet_nonempty (t n), fun θ hθ ↦ ?_⟩
  have hn' : (10 : ℕ) ^ 28 ≤ n + 1 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Helper: reflect any optimal parameter vector cleanly into the other branch.
  have hrefl_opt_of : ∀ {k : ℕ} (hk : (10 : ℕ) ^ 28 ≤ k) {q : QAOAParams 2},
      IsOptimalParams (t k) q → q.beta 1 ≤ Real.pi / 2 →
      IsOptimalParams (t k) q.reflect := by
    intro k hk q hq hq_le
    rw [eq_ofTwo q] at hq
    obtain ⟨hqβ1, hqx1, hqx2, hqy1, hqy2⟩ := localize_two_primary hk hq hq_le
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hdom_refl : q.reflect.InDomain := QAOAParams.reflect_inDomain
      (fun j ↦ by
        fin_cases j
        · change 0 < q.gamma 0 ∧ q.gamma 0 < 2 * Real.pi
          constructor <;> linarith [(abs_le.mp hqy1).1, (abs_le.mp hqy1).2, Real.pi_gt_three]
        · change 0 < q.gamma 1 ∧ q.gamma 1 < 2 * Real.pi
          constructor <;> linarith [(abs_le.mp hqy2).1, (abs_le.mp hqy2).2, Real.pi_gt_three])
      (fun j ↦ by
        fin_cases j
        · change 0 < q.beta 0 ∧ q.beta 0 < Real.pi
          have h1 : Real.pi - 1 / 10000 ≤ (k : ℝ) * q.beta 0 := by linarith [(abs_le.mp hqx1).1]
          exact ⟨by nlinarith only [h1, hk_pos, Real.pi_gt_three],
            lt_trans hqβ1 (by linarith [Real.pi_pos])⟩
        · change 0 < q.beta 1 ∧ q.beta 1 < Real.pi
          have h1 : Real.pi - 1 / 10000 ≤ (k : ℝ) * q.beta 1 := by linarith [(abs_le.mp hqx2).1]
          exact ⟨by nlinarith only [h1, hk_pos, Real.pi_gt_three],
            lt_of_le_of_lt hq_le (by linarith [Real.pi_pos])⟩)
    rw [isOptimalParams_iff_max_overlap]
    refine ⟨hdom_refl, fun θ' _ ↦ ?_⟩
    rw [qaoaOverlap_reflect]
    rw [← eq_ofTwo q] at hq
    exact qaoaOverlap_le_of_isOptimalParams hq θ'
  -- Obtain a primary-branch optimal point at `n + 1`, and a symmetric reflection at `n` if needed.
  have hprim_of_any : ∀ {k : ℕ}, (10 : ℕ) ^ 28 ≤ k →
      ∀ q : QAOAParams 2, IsOptimalParams (t k) q →
        (q.beta 1 ≤ Real.pi / 2) ∨
          (IsOptimalParams (t k) q.reflect ∧ q.reflect.beta 1 ≤ Real.pi / 2) := by
    intro k hk q hq
    by_cases hle : q.beta 1 ≤ Real.pi / 2
    · exact Or.inl hle
    · push Not at hle
      -- First reflect modulo period to get into primary branch, prove interiority, hence exact
      -- `q.reflect`!
      let mod2pi : ℝ → ℝ := fun a ↦ if a = 0 then 0 else 2 * Real.pi - a
      let modpi : ℝ → ℝ := fun a ↦ if a = 0 then 0 else Real.pi - a
      let qr := QAOAParams.ofTwo (mod2pi (q.gamma 0)) (modpi (q.beta 0))
        (mod2pi (q.gamma 1)) (modpi (q.beta 1))
      have hdomγ0 := hq.1.1 0; have hdomγ1 := hq.1.1 1
      have hdomβ0 := hq.1.2 0; have hdomβ1 := hq.1.2 1
      have hmod2pi : ∀ a, 0 ≤ a → a < 2 * Real.pi → 0 ≤ mod2pi a ∧ mod2pi a < 2 * Real.pi := by
        intro a ha0 ha1; dsimp [mod2pi]; split_ifs with h
        · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
        · have hpos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm h)
          exact ⟨by linarith, by linarith⟩
      have hmodpi : ∀ a, 0 ≤ a → a < Real.pi → 0 ≤ modpi a ∧ modpi a < Real.pi := by
        intro a ha0 ha1; dsimp [modpi]; split_ifs with h
        · exact ⟨le_rfl, Real.pi_pos⟩
        · have hpos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm h)
          exact ⟨by linarith, by linarith⟩
      have hqr_opt : IsOptimalParams (t k) qr := by
        rw [isOptimalParams_iff_max_overlap]
        refine ⟨⟨fun j ↦ by
            fin_cases j
            · simpa [qr] using hmod2pi _ hdomγ0.1 hdomγ0.2
            · simpa [qr] using hmod2pi _ hdomγ1.1 hdomγ1.2,
          fun j ↦ by
            fin_cases j
            · simpa [qr] using hmodpi _ hdomβ0.1 hdomβ0.2
            · simpa [qr] using hmodpi _ hdomβ1.1 hdomβ1.2⟩, fun θ' _ ↦ ?_⟩
        have heq_ov : qaoaOverlap (t k) qr = qaoaOverlap (t k) q.reflect := by
          have h1 : ∀ a : ℝ, ∃ m : ℤ, mod2pi a = (2 * Real.pi - a) + m * (2 * Real.pi) := fun a ↦ by
            dsimp [mod2pi]; split_ifs with ha
            · subst ha; exact ⟨-1, by push_cast; ring⟩
            · exact ⟨0, by simp⟩
          have h2 : ∀ a : ℝ, ∃ m : ℤ, modpi a = (Real.pi - a) + m * Real.pi := fun a ↦ by
            dsimp [modpi]; split_ifs with ha
            · subst ha; exact ⟨-1, by push_cast; ring⟩
            · exact ⟨0, by simp⟩
          rcases h1 (q.gamma 0) with ⟨m0, hm0⟩; rcases h1 (q.gamma 1) with ⟨m1, hm1⟩
          rcases h2 (q.beta 0) with ⟨k0, hk0⟩; rcases h2 (q.beta 1) with ⟨k1, hk1⟩
          rw [qaoaOverlap_eq_scaled, qaoaOverlap_eq_scaled]
          congr 2
          have hs1 := scaledAmplitude_add_two_pi_gamma (n := k) q.reflect 0 m0
          let b1 : QAOAParams 2 :=
            ⟨Function.update q.reflect.gamma 0 (q.reflect.gamma 0 +
              m0 * (2 * Real.pi)), q.reflect.beta⟩
          have hs2 := scaledAmplitude_add_two_pi_gamma (n := k) b1 1 m1
          let b2 : QAOAParams 2 :=
            ⟨Function.update b1.gamma 1 (b1.gamma 1 + m1 * (2 * Real.pi)), b1.beta⟩
          have hs3 := norm_scaledAmplitude_add_pi_beta (n := k) b2 0 k0
          let b3 : QAOAParams 2 := ⟨b2.gamma, Function.update b2.beta 0 (b2.beta 0 + k0 * Real.pi)⟩
          have hs4 := norm_scaledAmplitude_add_pi_beta (n := k) b3 1 k1
          have hqr_eq : qr = ⟨b3.gamma, Function.update b3.beta 1 (b3.beta 1 + k1 * Real.pi)⟩ := by
            ext j <;> fin_cases j <;> simp [qr, b3, b2, b1, hm0, hm1, hk0, hk1]
          rw [hqr_eq, hs4, hs3, hs2, hs1]
        rw [heq_ov, qaoaOverlap_reflect]
        exact qaoaOverlap_le_of_isOptimalParams hq θ'
      have hqr_le : modpi (q.beta 1) ≤ Real.pi / 2 := by
        dsimp [modpi]
        have hne : q.beta 1 ≠ 0 := by linarith [Real.pi_pos]
        simp only [hne, ↓reduceIte]; linarith
      obtain ⟨_, hqx1, hqx2, hqy1, hqy2⟩ := localize_two_primary hk hqr_opt hqr_le
      -- Since `mod2pi (q.gamma j)` and `modpi (q.beta j)` are strictly positive, none of `q`'s
      -- coords was `0`!
      have hg0_ne : q.gamma 0 ≠ 0 := by
        intro h0; simp [mod2pi, h0] at hqy1; linarith [Real.pi_gt_three, hqy1]
      have hg1_ne : q.gamma 1 ≠ 0 := by
        intro h0; simp [mod2pi, h0] at hqy2; linarith [Real.pi_gt_three, hqy2]
      have hb0_ne : q.beta 0 ≠ 0 := by
        intro h0; simp [modpi, h0] at hqx1; linarith [Real.pi_gt_three, hqx1]
      have hb1_ne : q.beta 1 ≠ 0 := by linarith [Real.pi_pos]
      have hqr_eq_refl : qr = q.reflect := by
        ext j <;> fin_cases j <;> simp [qr, mod2pi, modpi, hg0_ne, hg1_ne, hb0_ne, hb1_ne]
      rw [hqr_eq_refl] at hqr_opt
      exact Or.inr ⟨hqr_opt, by simp; linarith⟩
  -- Pick a primary-branch optimal point `θp` at `n + 1`.
  have hprim_succ : ∃ θp ∈ optimalParamSet (p := 2) (t (n + 1)), θp.beta 1 ≤ Real.pi / 2 := by
    rcases optimalParamSet_nonempty (p := 2) (t (n + 1)) with ⟨q, hq⟩
    rcases hprim_of_any hn' q hq with hle | ⟨hqr, hle⟩
    · exact ⟨q, hq, hle⟩
    · exact ⟨q.reflect, hqr, hle⟩
  rcases hprim_succ with ⟨θp, hθp, hθp_le⟩
  -- Helper: step distance between two primary-branch optimal points at `n` and `n + 1`.
  have hstep_prim : ∀ (q₁ q₂ : QAOAParams 2),
      IsOptimalParams (t n) q₁ → q₁.beta 1 ≤ Real.pi / 2 →
      IsOptimalParams (t (n + 1)) q₂ → q₂.beta 1 ≤ Real.pi / 2 →
      QAOAParams.sqDist q₂ q₁ ≤ 4 * (30 + 2 * C) ^ 2 / (n : ℝ) ^ (4 : ℝ) := by
    intro q₁ q₂ hq1 hq1_le hq2 hq2_le
    rw [eq_ofTwo q₁] at hq1; rw [eq_ofTwo q₂] at hq2
    obtain ⟨hb2_1, hg2_1, hb1_1, hg1_1⟩ := hC n hn (t n) _ _ _ _ hq1 hq1_le
    obtain ⟨hb2_2, hg2_2, hb1_2, hg1_2⟩ := hC (n + 1) hn' (t (n + 1)) _ _ _ _ hq2 hq2_le
    have hn1_ge : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hn2_le_n3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
      have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith only [hn1r]
    have hC3_le' : C / (n : ℝ) ^ 3 ≤ C / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left hC0 (by positivity) hn2_le_n3
    have hC3_le : C / ((n + 1 : ℕ) : ℝ) ^ 3 ≤ C / (n : ℝ) ^ 2 :=
      le_trans (by gcongr) hC3_le'
    have hC2_le : C / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ C / (n : ℝ) ^ 2 := by gcongr
    have hpi_step : |Real.pi / ((n + 1 : ℕ) : ℝ) - Real.pi / (n : ℝ)| ≤ 4 / (n : ℝ) ^ 2 := by
      have heq : Real.pi / ((n + 1 : ℕ) : ℝ) - Real.pi / (n : ℝ) =
          -Real.pi / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by push_cast; field_simp; ring
      rw [heq, abs_div, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos (by positivity)]
      calc Real.pi / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤ 4 / ((n : ℝ) * (n : ℝ)) := by
            gcongr; exact Real.pi_lt_four.le
        _ = 4 / (n : ℝ) ^ 2 := by ring
    have h4pi_step : |4 * Real.pi / (n : ℝ) ^ 2 - 4 * Real.pi / ((n + 1 : ℕ) : ℝ) ^ 2| ≤
        16 / (n : ℝ) ^ 2 := by
      have hpos : 0 ≤ 4 * Real.pi / (n : ℝ) ^ 2 - 4 * Real.pi / ((n + 1 : ℕ) : ℝ) ^ 2 := by
        have : 4 * Real.pi / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * Real.pi / (n : ℝ) ^ 2 := by gcongr
        linarith
      rw [abs_of_nonneg hpos]
      have : 0 ≤ 4 * Real.pi / ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
      calc 4 * Real.pi / (n : ℝ) ^ 2 - 4 * Real.pi / ((n + 1 : ℕ) : ℝ) ^ 2
          ≤ 4 * Real.pi / (n : ℝ) ^ 2 := by linarith
        _ ≤ 16 / (n : ℝ) ^ 2 := by gcongr; linarith [Real.pi_lt_four]
    have hd_b1 : |q₂.beta 0 - q₁.beta 0| ≤ (30 + 2 * C) / (n : ℝ) ^ 2 := by
      have htri : |q₂.beta 0 - q₁.beta 0| ≤
          |q₂.beta 0 - Real.pi / ((n + 1 : ℕ) : ℝ)| +
          |Real.pi / ((n + 1 : ℕ) : ℝ) - Real.pi / (n : ℝ)| +
          |q₁.beta 0 - Real.pi / (n : ℝ)| := by
        calc |q₂.beta 0 - q₁.beta 0|
            ≤ |q₂.beta 0 - Real.pi / ((n + 1 : ℕ) : ℝ)| +
              |Real.pi / ((n + 1 : ℕ) : ℝ) - q₁.beta 0| := abs_sub_le _ _ _
          _ ≤ |q₂.beta 0 - Real.pi / ((n + 1 : ℕ) : ℝ)| +
              (|Real.pi / ((n + 1 : ℕ) : ℝ) - Real.pi / (n : ℝ)| +
               |Real.pi / (n : ℝ) - q₁.beta 0|) := by gcongr; exact abs_sub_le _ _ _
          _ = |q₂.beta 0 - Real.pi / ((n + 1 : ℕ) : ℝ)| +
              |Real.pi / ((n + 1 : ℕ) : ℝ) - Real.pi / (n : ℝ)| +
              |q₁.beta 0 - Real.pi / (n : ℝ)| := by
            rw [abs_sub_comm (Real.pi / (n : ℝ)) (q₁.beta 0)]; ring
      linarith [show (0 : ℝ) ≤ 26 / (n : ℝ) ^ 2 by positivity,
        show (30 + 2 * C) / (n : ℝ) ^ 2 = 4 / (n : ℝ) ^ 2 + 26 / (n : ℝ) ^ 2 +
          C / (n : ℝ) ^ 2 + C / (n : ℝ) ^ 2 by ring]
    have hd_b2 : |q₂.beta 1 - q₁.beta 1| ≤ (30 + 2 * C) / (n : ℝ) ^ 2 := by
      set L₁ := Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2
      set L₂ := Real.pi / ((n + 1 : ℕ) : ℝ) - 4 * Real.pi / ((n + 1 : ℕ) : ℝ) ^ 2
      have hL : |L₂ - L₁| ≤ 20 / (n : ℝ) ^ 2 := by
        dsimp [L₁, L₂]
        rw [show (Real.pi / ((n + 1 : ℕ) : ℝ) - 4 * Real.pi / ((n + 1 : ℕ) : ℝ) ^ 2) -
          (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2) =
          (Real.pi / ((n + 1 : ℕ) : ℝ) - Real.pi / (n : ℝ)) +
          (4 * Real.pi / (n : ℝ) ^ 2 - 4 * Real.pi / ((n + 1 : ℕ) : ℝ) ^ 2) by ring]
        exact le_trans (abs_add_le _ _) <| by
          linarith only [hpi_step, h4pi_step,
            show 4 / (n : ℝ) ^ 2 + 16 / (n : ℝ) ^ 2 = 20 / (n : ℝ) ^ 2 by ring]
      have htri : |q₂.beta 1 - q₁.beta 1| ≤ |q₂.beta 1 - L₂| + |L₂ - L₁| + |q₁.beta 1 - L₁| := by
        calc |q₂.beta 1 - q₁.beta 1|
            ≤ |q₂.beta 1 - L₂| + |L₂ - q₁.beta 1| := abs_sub_le _ _ _
          _ ≤ |q₂.beta 1 - L₂| + (|L₂ - L₁| + |L₁ - q₁.beta 1|) := by
            gcongr; exact abs_sub_le _ _ _
          _ = |q₂.beta 1 - L₂| + |L₂ - L₁| + |q₁.beta 1 - L₁| := by
            rw [abs_sub_comm L₁ (q₁.beta 1)]; ring
      linarith [show (0 : ℝ) ≤ 10 / (n : ℝ) ^ 2 by positivity,
        show (30 + 2 * C) / (n : ℝ) ^ 2 = 20 / (n : ℝ) ^ 2 + 10 / (n : ℝ) ^ 2 +
          C / (n : ℝ) ^ 2 + C / (n : ℝ) ^ 2 by ring]
    have hd_g1 : |q₂.gamma 0 - q₁.gamma 0| ≤ (30 + 2 * C) / (n : ℝ) ^ 2 := by
      have htri : |q₂.gamma 0 - q₁.gamma 0| ≤ |q₂.gamma 0 - Real.pi| + |q₁.gamma 0 - Real.pi| := by
        have := abs_sub (q₂.gamma 0 - Real.pi) (q₁.gamma 0 - Real.pi)
        simpa [sub_sub_sub_cancel_right] using this
      linarith [show (0 : ℝ) ≤ 30 / (n : ℝ) ^ 2 by positivity,
        show (30 + 2 * C) / (n : ℝ) ^ 2 =
          30 / (n : ℝ) ^ 2 + C / (n : ℝ) ^ 2 + C / (n : ℝ) ^ 2 by ring]
    have hd_g2 : |q₂.gamma 1 - q₁.gamma 1| ≤ (30 + 2 * C) / (n : ℝ) ^ 2 := by
      set L₁ := Real.pi - 2 * Real.pi / (n : ℝ)
      set L₂ := Real.pi - 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
      have hL : |L₂ - L₁| ≤ 8 / (n : ℝ) ^ 2 := by
        dsimp [L₁, L₂]
        rw [show (Real.pi - 2 * Real.pi / ((n + 1 : ℕ) : ℝ)) - (Real.pi - 2 * Real.pi / (n : ℝ)) =
          -2 * (Real.pi / ((n + 1 : ℕ) : ℝ) - Real.pi / (n : ℝ)) by ring,
          abs_mul, abs_neg, abs_of_nonneg zero_le_two]
        linarith [show 2 * (4 / (n : ℝ) ^ 2) = 8 / (n : ℝ) ^ 2 by ring]
      have htri : |q₂.gamma 1 - q₁.gamma 1| ≤
        |q₂.gamma 1 - L₂| + |L₂ - L₁| + |q₁.gamma 1 - L₁| := by
        calc |q₂.gamma 1 - q₁.gamma 1|
            ≤ |q₂.gamma 1 - L₂| + |L₂ - q₁.gamma 1| := abs_sub_le _ _ _
          _ ≤ |q₂.gamma 1 - L₂| + (|L₂ - L₁| + |L₁ - q₁.gamma 1|) := by
            gcongr; exact abs_sub_le _ _ _
          _ = |q₂.gamma 1 - L₂| + |L₂ - L₁| + |q₁.gamma 1 - L₁| := by
            rw [abs_sub_comm L₁ (q₁.gamma 1)]; ring
      linarith [show (0 : ℝ) ≤ 22 / (n : ℝ) ^ 2 by positivity,
        show (30 + 2 * C) / (n : ℝ) ^ 2 = 8 / (n : ℝ) ^ 2 + 22 / (n : ℝ) ^ 2 +
          C / (n : ℝ) ^ 2 + C / (n : ℝ) ^ 2 by ring]
    rw [eq_ofTwo q₁, eq_ofTwo q₂, QAOAParams.sqDist_ofTwo]
    have hrpow : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ 4 := by norm_cast
    rw [hrpow]
    have hsq_of : ∀ a : ℝ, |a| ≤ (30 + 2 * C) / (n : ℝ) ^ 2 →
        a ^ 2 ≤ (30 + 2 * C) ^ 2 / (n : ℝ) ^ 4 := fun a ha ↦ by
      rw [← sq_abs]
      calc |a| ^ 2 ≤ ((30 + 2 * C) / (n : ℝ) ^ 2) ^ 2 := by gcongr
        _ = (30 + 2 * C) ^ 2 / (n : ℝ) ^ 4 := by ring
    have h1 := hsq_of _ hd_b1
    have h2 := hsq_of _ hd_b2
    have h3 := hsq_of _ hd_g1
    have h4 := hsq_of _ hd_g2
    linarith [show 4 * (30 + 2 * C) ^ 2 / (n : ℝ) ^ 4 =
      (30 + 2 * C) ^ 2 / (n : ℝ) ^ 4 + (30 + 2 * C) ^ 2 / (n : ℝ) ^ 4 +
      (30 + 2 * C) ^ 2 / (n : ℝ) ^ 4 + (30 + 2 * C) ^ 2 / (n : ℝ) ^ 4 by ring]
  -- Dispatch on whether `θ` lies on the primary branch or the symmetric reflected branch.
  rcases hprim_of_any hn θ hθ with hθ_le | ⟨hθr_opt, hθr_le⟩
  · exact ⟨θp, hθp, hstep_prim θ θp hθ hθ_le hθp hθp_le⟩
  · refine ⟨θp.reflect, hrefl_opt_of hn' hθp hθp_le, ?_⟩
    have hdist : QAOAParams.sqDist θp.reflect θ = QAOAParams.sqDist θp θ.reflect := by
      rw [← QAOAParams.sqDist_reflect θp θ.reflect, QAOAParams.reflect_reflect]
    rw [hdist]
    exact hstep_prim θ.reflect θp hθr_opt hθr_le hθp hθp_le

/-- Definition 1 (`Parameter Concentration`) holds for depth $p = 2$ variational state
preparation (`main.tex:224-228`). -/
theorem parameterConcentrates_two (t : (n : ℕ) → (Fin n → Bool)) :
    ParameterConcentrates (fun n ↦ optimalParamSet (p := 2) (t n)) :=
  ⟨4, parameterConcentratesWith_two t⟩

end Papers.arxiv_2103_11976
