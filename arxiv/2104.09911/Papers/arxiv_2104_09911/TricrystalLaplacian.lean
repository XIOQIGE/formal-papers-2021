/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Angulo Pava, Ramón G. Plaza,
   "Instability theory of kink and anti-kink profiles for the sine-Gordon equation on Josephson
   tricrystal boundaries", arXiv:2104.09911, https://arxiv.org/abs/2104.09911. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09911.TricrystalLaplacianExt

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Spectral Properties of the Tricrystal Laplacian Extensions (`Proposition \ref{T}`)

Formalization of the spectral assertions of Proposition `\ref{T}` from Angulo Pava & Plaza
(`arXiv:2104.09911`), re-exporting `TricrystalLaplacianExt` and `HalfLineNeumannResolvent`:

1. **Uncoupled Neumann Extension `T_∞`**: `nonDiscreteSpectrum_tricrystalLaplacianNeumann` and
   `spectrum_tricrystalLaplacianNeumann` (`σ_ess(T_∞) = σ(T_∞) = [0, ∞)` via explicit compactly
   supported oscillatory Weyl sequences).
2. **Essential Spectrum of `T_λ`**: `nonDiscreteSpectrum_tricrystalLaplacianExt`
   (`σ_ess(T_λ) = [0, ∞)` for every `λ ∈ ℝ` via Weyl's theorem on the rank-1 Krein resolvent
   difference `(T_λ + α²I)⁻¹ - (T_∞ + α²I)⁻¹`).
3. **Point Spectrum and Morse Index of `T_λ`**:
   - `pointSpectrum_tricrystalLaplacianExt_eq_empty_of_nonneg`: for `λ ≥ 0` (in particular
     `λ > 0`), `σ_p((T_λ)_ℂ) = ∅` and `σ((T_λ)_ℂ) = [0, ∞)`.
   - `pointSpectrum_and_morseIndex_tricrystalLaplacianExt_of_neg`: for `λ < 0`, `(T_λ)_ℂ` has the
     unique simple negative eigenvalue `r₀ = -(∑ |c_j| / λ)²`, `σ_p((T_λ)_ℂ) = {r₀}`,
     `σ((T_λ)_ℂ) = {r₀} ∪ [0, ∞)`, and Morse index `1`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Interval LinearPMap NNReal Topology

namespace Papers.arxiv_2104_09911

open TauCeti (Complexification W1p Wkp)
open TauCeti.W1p (halfLineOpens halfLineEval)
open TauCeti.Wkp (halfLineH2Deriv halfLineH2DerivL halfLineH2DerivToH1L halfLineH2SecondDeriv
  halfLineH2SecondDerivL halfLineH2ToH1L halfLineH2Val halfLineH2ValueL)

private theorem ae_halfLineOpens_iff' {P : ℝ → Prop} :
    (∀ᵐ x ∂volume.restrict (halfLineOpens : Set ℝ), P x) ↔
      (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), P x) := by
  rw [TauCeti.W1p.coe_halfLineOpens]

private theorem setIntegral_halfLineOpens' (f : ℝ → ℝ) :
    ∫ x in (halfLineOpens : Set ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
  rw [TauCeti.W1p.coe_halfLineOpens]

/-! ### Spectral Properties (Proposition `\ref{T}`) -/

private def cosBump (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ 1 then (1 - Real.cos (2 * Real.pi * t)) ^ 2 else 0

private def cosBump' (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ 1 then
    4 * Real.pi * (1 - Real.cos (2 * Real.pi * t)) * Real.sin (2 * Real.pi * t)
  else 0

private def cosBump'' (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ 1 then
    8 * Real.pi ^ 2 * (Real.sin (2 * Real.pi * t) ^ 2 +
      (1 - Real.cos (2 * Real.pi * t)) * Real.cos (2 * Real.pi * t))
  else 0

private lemma continuous_ite_Icc_zero {g : ℝ → ℝ} (hg : Continuous g)
    (h0 : g 0 = 0) (h1 : g 1 = 0) :
    Continuous fun t : ℝ ↦ if 0 ≤ t ∧ t ≤ 1 then g t else 0 := by
  have heq : (fun t : ℝ ↦ if 0 ≤ t ∧ t ≤ 1 then g t else 0) =
      fun t : ℝ ↦ g (max 0 (min 1 t)) := funext fun t ↦ by
    split_ifs with h
    · rw [min_eq_right h.2, max_eq_right h.1]
    · rcases lt_or_ge t 0 with ht0 | ht0
      · rw [min_eq_right (by linarith), max_eq_left ht0.le, h0]
      · rw [min_eq_left (lt_of_not_ge fun h1' ↦ h ⟨ht0, h1'⟩).le, max_eq_right zero_le_one, h1]
  exact heq ▸ hg.comp (continuous_const.max (continuous_const.min continuous_id))

private lemma hasDerivAt_ite_Icc_zero {g g' : ℝ → ℝ} (h0 : g 0 = 0) (h1 : g 1 = 0)
    (h0' : g' 0 = 0) (h1' : g' 1 = 0) (hd : ∀ t, HasDerivAt g (g' t) t) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ if 0 ≤ t ∧ t ≤ 1 then g t else 0)
      (if 0 ≤ x ∧ x ≤ 1 then g' x else 0) x := by
  set F : ℝ → ℝ := fun t ↦ if 0 ≤ t ∧ t ≤ 1 then g t else 0
  have hF0 : ∀ t ∈ Iic (0 : ℝ), F t = 0 := fun t ht ↦ by
    rcases lt_or_eq_of_le (mem_Iic.mp ht) with hlt | rfl
    · have hn : ¬(0 ≤ t ∧ t ≤ 1) := fun h ↦ by linarith [h.1]
      simp only [F, hn, ↓reduceIte]
    · simp [F, h0]
  have hF1 : ∀ t ∈ Ici (1 : ℝ), F t = 0 := fun t ht ↦ by
    rcases lt_or_eq_of_le (mem_Ici.mp ht) with hlt | rfl
    · have hn : ¬(0 ≤ t ∧ t ≤ 1) := fun h ↦ by linarith [h.2]
      simp only [F, hn, ↓reduceIte]
    · simp [F, h1]
  have hle0 : x ≤ 0 → HasDerivWithinAt F (if 0 ≤ x ∧ x ≤ 1 then g' x else 0) (Iic 0) x :=
    fun hx ↦ by
      have hc := (hasDerivWithinAt_const x (Iic 0) (0 : ℝ)).congr hF0 (hF0 x hx)
      rcases hx.eq_or_lt with rfl | hlt
      · simpa [h0'] using hc
      · have hn : ¬(0 ≤ x ∧ x ≤ 1) := fun h ↦ by linarith [h.1]
        simpa only [hn, ↓reduceIte] using hc
  have hge1 : 1 ≤ x → HasDerivWithinAt F (if 0 ≤ x ∧ x ≤ 1 then g' x else 0) (Ici 1) x :=
    fun hx ↦ by
      have hc := (hasDerivWithinAt_const x (Ici 1) (0 : ℝ)).congr hF1 (hF1 x hx)
      rcases hx.eq_or_lt with rfl | hlt
      · simpa [h1'] using hc
      · have hn : ¬(0 ≤ x ∧ x ≤ 1) := fun h ↦ by linarith [h.2]
        simpa only [hn, ↓reduceIte] using hc
  have hIcc : 0 ≤ x ∧ x ≤ 1 →
      HasDerivWithinAt F (if 0 ≤ x ∧ x ≤ 1 then g' x else 0) (Icc 0 1) x := fun hx ↦ by
    have heq : (if 0 ≤ x ∧ x ≤ 1 then g' x else 0) = g' x := by split_ifs; rfl
    rw [heq]
    refine (hd x).hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
    · dsimp only [F]; split_ifs with h
      · rfl
      · exact absurd ht h
    · dsimp only [F]; split_ifs; rfl
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · exact (hle0 hx0.le).hasDerivAt (Iic_mem_nhds hx0)
  · exact ((hle0 le_rfl).union (hIcc ⟨le_rfl, zero_le_one⟩)).hasDerivAt
      (Filter.mem_of_superset (Iio_mem_nhds zero_lt_one) fun t ht ↦
        (le_or_gt t 0).imp id fun h ↦ ⟨h.le, ht.le⟩)
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · exact (hIcc ⟨hx0.le, hx1.le⟩).hasDerivAt (Icc_mem_nhds hx0 hx1)
    · exact ((hIcc ⟨zero_le_one, le_rfl⟩).union (hge1 le_rfl)).hasDerivAt
        (Filter.mem_of_superset (Ioi_mem_nhds zero_lt_one) fun t ht ↦
          (le_or_gt t 1).imp (fun h ↦ ⟨ht.le, h⟩) le_of_lt)
    · exact (hge1 hx1.le).hasDerivAt (Ici_mem_nhds hx1)

private lemma cosBump_props :
    Continuous cosBump ∧ Continuous cosBump' ∧ Continuous cosBump'' ∧
      (∀ t, HasDerivAt cosBump (cosBump' t) t) ∧
      (∀ t, HasDerivAt cosBump' (cosBump'' t) t) ∧
      (∀ t, |cosBump' t| ≤ 8 * Real.pi) ∧ (∀ t, |cosBump'' t| ≤ 24 * Real.pi ^ 2) := by
  have hd_s : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.sin (2 * Real.pi * t))
      (2 * Real.pi * Real.cos (2 * Real.pi * x)) x := fun x ↦ by
    convert ((hasDerivAt_id' x).const_mul (2 * Real.pi)).sin using 1; ring
  have hd_c : ∀ x : ℝ, HasDerivAt (fun t ↦ 1 - Real.cos (2 * Real.pi * t))
      (2 * Real.pi * Real.sin (2 * Real.pi * x)) x := fun x ↦ by
    convert (hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id' x).const_mul (2 * Real.pi)).cos)
      using 1; ring
  have hd1 : ∀ x : ℝ, HasDerivAt (fun t ↦ (1 - Real.cos (2 * Real.pi * t)) ^ 2)
      (4 * Real.pi * (1 - Real.cos (2 * Real.pi * x)) * Real.sin (2 * Real.pi * x)) x :=
    fun x ↦ by convert (hd_c x).pow 2 using 1; ring
  have hd2 : ∀ x : ℝ, HasDerivAt
      (fun t ↦ 4 * Real.pi * (1 - Real.cos (2 * Real.pi * t)) * Real.sin (2 * Real.pi * t))
      (8 * Real.pi ^ 2 * (Real.sin (2 * Real.pi * x) ^ 2 +
        (1 - Real.cos (2 * Real.pi * x)) * Real.cos (2 * Real.pi * x))) x := fun x ↦ by
    convert ((hd_c x).const_mul (4 * Real.pi)).mul (hd_s x) using 1; ring
  refine ⟨continuous_ite_Icc_zero (by fun_prop) (by simp) (by simp),
    continuous_ite_Icc_zero (by fun_prop) (by simp) (by simp),
    continuous_ite_Icc_zero (by fun_prop) (by simp) (by simp),
    fun x ↦ hasDerivAt_ite_Icc_zero (by simp) (by simp) (by simp) (by simp) hd1 x,
    fun x ↦ hasDerivAt_ite_Icc_zero (by simp) (by simp) (by simp) (by simp) hd2 x,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · dsimp only [cosBump']; split_ifs
    · have h1 := Real.abs_cos_le_one (2 * Real.pi * t)
      have h2 := Real.abs_sin_le_one (2 * Real.pi * t)
      have h1mc : |1 - Real.cos (2 * Real.pi * t)| ≤ 2 := by
        linarith [abs_sub (1 : ℝ) (Real.cos (2 * Real.pi * t)), abs_one (α := ℝ)]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
      calc 4 * Real.pi * |1 - Real.cos (2 * Real.pi * t)| * |Real.sin (2 * Real.pi * t)|
          ≤ 4 * Real.pi * 2 * 1 := by gcongr
        _ = 8 * Real.pi := by ring
    · rw [abs_zero]; positivity
  · dsimp only [cosBump'']; split_ifs
    · have h1 := Real.abs_cos_le_one (2 * Real.pi * t)
      have h2 := Real.abs_sin_le_one (2 * Real.pi * t)
      have h1mc : |1 - Real.cos (2 * Real.pi * t)| ≤ 2 := by
        linarith [abs_sub (1 : ℝ) (Real.cos (2 * Real.pi * t)), abs_one (α := ℝ)]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 8 * Real.pi ^ 2)]
      have htri : |Real.sin (2 * Real.pi * t) ^ 2 +
          (1 - Real.cos (2 * Real.pi * t)) * Real.cos (2 * Real.pi * t)| ≤ 3 := by
        calc _ ≤ |Real.sin (2 * Real.pi * t) ^ 2| +
              |(1 - Real.cos (2 * Real.pi * t)) * Real.cos (2 * Real.pi * t)| := abs_add_le _ _
          _ = |Real.sin (2 * Real.pi * t)| ^ 2 +
              |1 - Real.cos (2 * Real.pi * t)| * |Real.cos (2 * Real.pi * t)| := by
                rw [abs_pow, abs_mul]
          _ ≤ 1 ^ 2 + 2 * 1 := by gcongr
          _ = 3 := by norm_num
      calc 8 * Real.pi ^ 2 * _ ≤ 8 * Real.pi ^ 2 * 3 :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = 24 * Real.pi ^ 2 := by ring
    · rw [abs_zero]; positivity

private lemma mem_weylSpectrum_tricrystalLaplacianNeumann_of_pos (c : Fin 3 → ℝ)
    (hc : ∀ j, c j ≠ 0) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) ∈ (tricrystalLaplacianNeumann c).complexifyL2.weylSpectrum := by
  let k0 : ℝ := Real.sqrt r / |c 0|
  have hk0 : 0 < k0 := div_pos (Real.sqrt_pos.mpr hr) (abs_pos.mpr (hc 0))
  have hc0_sq : c 0 ^ 2 * k0 ^ 2 = r := by
    dsimp only [k0]; rw [div_pow, Real.sq_sqrt hr.le, sq_abs]
    exact mul_div_cancel₀ r (pow_ne_zero 2 (hc 0))
  obtain ⟨hb_c, hb'_c, hb''_c, hb_d, hb'_d, hB₁, hB₂⟩ := cosBump_props
  let M₁ : ℝ := 8 * Real.pi
  let M₂ : ℝ := 24 * Real.pi ^ 2
  let m : ℕ := Nat.ceil (k0 / (2 * Real.pi)) + 1
  let L : ℕ → ℝ := fun n ↦ 2 * Real.pi * ((n + m : ℕ) : ℝ) / k0
  let a : ℕ → ℝ := fun n ↦
    1 + (2 * Real.pi / k0) * (((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + 1))
  have hL_ge1 : ∀ n : ℕ, 1 ≤ L n := fun n ↦ by
    dsimp only [L]; rw [one_le_div hk0]
    have hm : k0 / (2 * Real.pi) ≤ ((n + m : ℕ) : ℝ) := (Nat.le_ceil _).trans <| by
      dsimp only [m]; exact_mod_cast (show Nat.ceil (k0 / (2 * Real.pi)) ≤ n + _ by omega)
    have h2pi : 0 < 2 * Real.pi := by positivity
    calc k0 = 2 * Real.pi * (k0 / (2 * Real.pi)) := by field_simp [h2pi.ne']
      _ ≤ 2 * Real.pi * ((n + m : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hm h2pi.le
  have hL_pos : ∀ n : ℕ, 0 < L n := fun n ↦ lt_of_lt_of_le zero_lt_one (hL_ge1 n)
  have ha_ge1 : ∀ n : ℕ, 1 ≤ a n := fun n ↦ by
    dsimp only [a]
    have hnn : 0 ≤ (2 * Real.pi / k0) * (((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + 1)) := by
      positivity
    linarith
  have ha_step : ∀ n : ℕ, a n + L n < a (n + 1) := fun n ↦ by
    have hcast : (((n + 1 + m : ℕ) : ℝ)) = ((n + m : ℕ) : ℝ) + 1 := by push_cast; ring
    dsimp only [a, L]; rw [hcast]
    have hdiff : 1 + (2 * Real.pi / k0) * ((((n + m : ℕ) : ℝ) + 1) *
          ((((n + m : ℕ) : ℝ) + 1) + 1)) -
        (1 + (2 * Real.pi / k0) * (((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + 1)) +
          2 * Real.pi * ((n + m : ℕ) : ℝ) / k0) =
        (2 * Real.pi / k0) * (((n + m : ℕ) : ℝ) + 2) := by ring
    have hpos : 0 < (2 * Real.pi / k0) * (((n + m : ℕ) : ℝ) + 2) := by positivity
    linarith
  have ha_mono : StrictMono a :=
    strictMono_nat_of_lt_succ fun n ↦ by linarith [ha_step n, hL_pos n]
  let χ : ℕ → ℝ → ℝ := fun n x ↦ cosBump ((x - a n) / L n)
  let χ' : ℕ → ℝ → ℝ := fun n x ↦ (L n)⁻¹ * cosBump' ((x - a n) / L n)
  let χ'' : ℕ → ℝ → ℝ := fun n x ↦ (L n)⁻¹ ^ 2 * cosBump'' ((x - a n) / L n)
  let f : ℕ → ℝ → ℝ := fun n x ↦ χ n x * Real.cos (k0 * x)
  let f' : ℕ → ℝ → ℝ := fun n x ↦ χ' n x * Real.cos (k0 * x) - k0 * χ n x * Real.sin (k0 * x)
  let f'' : ℕ → ℝ → ℝ := fun n x ↦
    χ'' n x * Real.cos (k0 * x) - 2 * k0 * χ' n x * Real.sin (k0 * x) -
      k0 ^ 2 * χ n x * Real.cos (k0 * x)
  have hχ_zero : ∀ n x, x ≤ a n ∨ a n + L n ≤ x → χ n x = 0 ∧ χ' n x = 0 ∧ χ'' n x = 0 :=
    fun n x hx ↦ by
      have hLn := hL_pos n
      have hsub : (x - a n) / L n ≤ 0 ∨ 1 ≤ (x - a n) / L n := hx.imp
        (fun h ↦ div_nonpos_of_nonpos_of_nonneg (by linarith) hLn.le)
        (fun h ↦ (one_le_div hLn).mpr (by linarith))
      have hb0 : ∀ t, t ≤ 0 ∨ 1 ≤ t → cosBump t = 0 ∧ cosBump' t = 0 ∧ cosBump'' t = 0 :=
        fun t ht ↦ by
          dsimp only [cosBump, cosBump', cosBump'']
          rcases ht with h | h <;> rcases h.eq_or_lt with rfl | hlt
          · simp
          · have hn : ¬(0 ≤ t ∧ t ≤ 1) := fun h' ↦ by linarith [h'.1]
            simp [hn]
          · simp
          · have hn : ¬(0 ≤ t ∧ t ≤ 1) := fun h' ↦ by linarith [h'.2]
            simp [hn]
      obtain ⟨h1, h2, h3⟩ := hb0 _ hsub
      exact ⟨h1, by dsimp only [χ']; rw [h2, mul_zero], by dsimp only [χ'']; rw [h3, mul_zero]⟩
  have hf_cont : ∀ n, Continuous (f n) := fun n ↦ (hb_c.comp (by fun_prop)).mul (by fun_prop)
  have hf'_cont : ∀ n, Continuous (f' n) := fun n ↦
    ((continuous_const.mul (hb'_c.comp (by fun_prop))).mul (by fun_prop)).sub
      ((continuous_const.mul (hb_c.comp (by fun_prop))).mul (by fun_prop))
  have hf''_cont : ∀ n, Continuous (f'' n) := fun n ↦
    (((continuous_const.mul (hb''_c.comp (by fun_prop))).mul (by fun_prop)).sub
      ((continuous_const.mul (continuous_const.mul (hb'_c.comp (by fun_prop)))).mul
        (by fun_prop))).sub ((continuous_const.mul (hb_c.comp (by fun_prop))).mul (by fun_prop))
  have hmemLp_supp : ∀ {g : ℝ → ℝ} (n : ℕ), Continuous g →
      (∀ x, x ≤ a n ∨ a n + L n ≤ x → g x = 0) → MemLp g 2 (volume.restrict (Ioi 0)) :=
    fun {g} n hgc hg0 ↦ (hgc.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a n) (b := a n + L n))
        fun x hx ↦ by
          by_contra hnot; exact hx (hg0 x ((le_or_gt x (a n)).imp id fun h ↦
            le_of_not_ge fun h2 ↦ hnot ⟨h.le, h2⟩)))).restrict _
  have hlin_d : ∀ n x, HasDerivAt (fun t : ℝ ↦ (t - a n) / L n) (L n)⁻¹ x := fun n x ↦ by
    convert ((hasDerivAt_id' x).sub_const (a n)).div_const (L n) using 1; rw [one_div]
  have hχ_d : ∀ n x, HasDerivAt (χ n) (χ' n x) x := fun n x ↦ by
    have hcomp := (hb_d ((x - a n) / L n)).comp x (hlin_d n x)
    rw [show cosBump' ((x - a n) / L n) * (L n)⁻¹ = χ' n x by dsimp only [χ']; ring] at hcomp
    exact hcomp
  have hχ'_d : ∀ n x, HasDerivAt (χ' n) (χ'' n x) x := fun n x ↦ by
    have hcomp := ((hb'_d ((x - a n) / L n)).comp x (hlin_d n x)).const_mul (L n)⁻¹
    rw [show (L n)⁻¹ * (cosBump'' ((x - a n) / L n) * (L n)⁻¹) = χ'' n x by
      dsimp only [χ'']; ring] at hcomp
    exact hcomp
  have hcos_d : ∀ x, HasDerivAt (fun t : ℝ ↦ Real.cos (k0 * t)) (-Real.sin (k0 * x) * k0) x :=
    fun x ↦ by convert ((hasDerivAt_id' x).const_mul k0).cos using 1; ring
  have hsin_d : ∀ x, HasDerivAt (fun t : ℝ ↦ Real.sin (k0 * t)) (Real.cos (k0 * x) * k0) x :=
    fun x ↦ by convert ((hasDerivAt_id' x).const_mul k0).sin using 1; ring
  let hH2 : ℕ → HalfLineH2 := fun n ↦
    mkHalfLineH2 (hf_cont n) (hf'_cont n) (hf''_cont n)
      (hmemLp_supp n (hf_cont n) fun x hx ↦ by dsimp only [f]; rw [(hχ_zero n x hx).1, zero_mul])
      (hmemLp_supp n (hf'_cont n) fun x hx ↦ by
        dsimp only [f']; rw [(hχ_zero n x hx).1, (hχ_zero n x hx).2.1]; ring)
      (hmemLp_supp n (hf''_cont n) fun x hx ↦ by
        dsimp only [f'']; rw [(hχ_zero n x hx).1, (hχ_zero n x hx).2.1, (hχ_zero n x hx).2.2]; ring)
      (fun x ↦ by convert (hχ_d n x).mul (hcos_d x) using 1; ring)
      (fun x ↦ by
        convert ((hχ'_d n x).mul (hcos_d x)).sub (((hχ_d n x).const_mul k0).mul (hsin_d x)) using 1
        ring)
  let vH2 : ℕ → TricrystalH2 := fun n ↦ WithLp.toLp 2 fun j ↦ if j = 0 then hH2 n else 0
  have hv_neu : ∀ n, InTricrystalNeumannDom c (vH2 n) := fun n j ↦ by
    change c j * halfLineH2Deriv (if j = 0 then hH2 n else 0) 0 = 0
    split_ifs
    · dsimp only [hH2]; rw [halfLineH2Deriv_mkHalfLineH2 _ _ _ _ _ _ _ _ le_rfl]
      have h0 := hχ_zero n 0 (Or.inl (by linarith [ha_ge1 n]))
      dsimp only [f']; rw [h0.1, h0.2.1]; ring
    · simp
  have hv_norm_sq : ∀ n, ‖tricrystalH2ToL2CLM (vH2 n)‖ ^ 2 = ∫ x in Ioi (0 : ℝ), (f n x) ^ 2 :=
    fun n ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ j : Fin 3, ‖tricrystalH2ToL2CLM (vH2 n) j‖ ^ 2 =
          if j = 0 then ‖halfLineH2ValueL (hH2 n)‖ ^ 2 else 0 := fun j ↦ by
        rw [tricrystalH2ToL2CLM_apply]
        change ‖halfLineH2ValueL (if j = 0 then hH2 n else 0)‖ ^ 2 = _; split_ifs <;> simp
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, setIntegral_halfLineOpens']
      refine integral_congr_ae ?_
      have hv := TauCeti.Wkp.halfLineH2ValueL_apply (hH2 n) ▸
        W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L (hH2 n))
      filter_upwards [hv, ae_restrict_mem measurableSet_Ioi] with x hx hxIoi
      rw [RCLike.inner_apply, conj_trivial, hx, ← TauCeti.Wkp.halfLineH2Val_def]
      dsimp only [hH2]; rw [halfLineH2Val_mkHalfLineH2 _ _ _ _ _ _ _ _ (mem_Ioi.mp hxIoi).le, sq]
  have hv_norm_ge : ∀ n, L n / 4 ≤ ‖tricrystalH2ToL2CLM (vH2 n)‖ ^ 2 := fun n ↦ by
    rw [hv_norm_sq n]
    have hint_f : IntegrableOn (fun x ↦ (f n x) ^ 2) (Ioi 0) volume :=
      (memLp_two_iff_integrable_sq (hf_cont n).aestronglyMeasurable).mp
        (hmemLp_supp n (hf_cont n) fun x hx ↦ by dsimp only [f]; rw [(hχ_zero n x hx).1, zero_mul])
    have hab : a n + L n / 4 ≤ a n + 3 * L n / 4 := by linarith [hL_pos n]
    have hsub_ioi : Ioc (a n + L n / 4) (a n + 3 * L n / 4) ⊆ Ioi (0 : ℝ) := fun x hx ↦
      (by linarith [ha_ge1 n, hL_pos n] : (0 : ℝ) < a n + L n / 4).trans hx.1
    have hmono : ∫ x in Ioc (a n + L n / 4) (a n + 3 * L n / 4), (f n x) ^ 2 ≤
        ∫ x in Ioi (0 : ℝ), (f n x) ^ 2 :=
      setIntegral_mono_set hint_f (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hsub_ioi.eventuallySubset
    have hlb : ∫ x in (a n + L n / 4)..(a n + 3 * L n / 4), (1 + Real.cos (2 * k0 * x)) / 2 ≤
        ∫ x in Ioc (a n + L n / 4) (a n + 3 * L n / 4), (f n x) ^ 2 := by
      rw [← intervalIntegral.integral_of_le hab]
      refine intervalIntegral.integral_mono_on hab (Continuous.intervalIntegrable (by fun_prop) _ _)
        (((hf_cont n).pow 2).intervalIntegrable _ _) fun x hx ↦ ?_
      set t := (x - a n) / L n
      have ht : 1 / 4 ≤ t ∧ t ≤ 3 / 4 :=
        ⟨(le_div_iff₀ (hL_pos n)).mpr (by linarith [hx.1]),
         (div_le_iff₀ (hL_pos n)).mpr (by linarith [hx.2])⟩
      have hcos_le : Real.cos (2 * Real.pi * t) ≤ 0 := by
        have hpi := Real.pi_pos
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [ht.1]) (by nlinarith [ht.2])
      have hb_ge : 1 ≤ (cosBump t) ^ 2 := by
        have ht_in : 0 ≤ t ∧ t ≤ 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hb_eq : cosBump t = (1 - Real.cos (2 * Real.pi * t)) ^ 2 := by
          dsimp only [cosBump]; split_ifs; rfl
        rw [hb_eq]
        have h1mc : 1 ≤ 1 - Real.cos (2 * Real.pi * t) := by linarith
        have hsq : 1 ≤ (1 - Real.cos (2 * Real.pi * t)) ^ 2 := by
          nlinarith [sq_nonneg (1 - Real.cos (2 * Real.pi * t) - 1)]
        nlinarith [sq_nonneg ((1 - Real.cos (2 * Real.pi * t)) ^ 2 - 1)]
      have hcos_sq : (1 + Real.cos (2 * k0 * x)) / 2 = Real.cos (k0 * x) ^ 2 := by
        rw [show 2 * k0 * x = 2 * (k0 * x) by ring, Real.cos_two_mul]; ring
      dsimp only [f, χ]; rw [mul_pow, hcos_sq]; nlinarith [sq_nonneg (Real.cos (k0 * x))]
    have hftc : ∫ x in (a n + L n / 4)..(a n + 3 * L n / 4), (1 + Real.cos (2 * k0 * x)) / 2 =
        L n / 4 := by
      have hderiv : ∀ x ∈ uIcc (a n + L n / 4) (a n + 3 * L n / 4),
          HasDerivAt (fun t ↦ t / 2 + Real.sin (2 * k0 * t) / (4 * k0))
            ((1 + Real.cos (2 * k0 * x)) / 2) x := fun x _ ↦ by
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * k0 * t) / (4 * k0))
            (Real.cos (2 * k0 * x) * (2 * k0) / (4 * k0)) x := by
          convert (((hasDerivAt_id' x).const_mul (2 * k0)).sin).div_const (4 * k0) using 1; ring
        convert ((hasDerivAt_id' x).div_const 2).add h2 using 1; field_simp [hk0.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hper : Real.sin (2 * k0 * (a n + 3 * L n / 4)) =
          Real.sin (2 * k0 * (a n + L n / 4)) := by
        have harg : 2 * k0 * (a n + 3 * L n / 4) =
            2 * k0 * (a n + L n / 4) + ((n + m : ℕ) : ℝ) * (2 * Real.pi) := by
          dsimp only [L]; field_simp [hk0.ne']; ring
        rw [harg, Real.sin_add_nat_mul_two_pi]
      rw [hper]; ring
    linarith
  have hv_norm_pos : ∀ n, 0 < ‖tricrystalH2ToL2CLM (vH2 n)‖ := fun n ↦
    lt_of_le_of_ne (norm_nonneg _) fun h ↦ by
      have := hv_norm_ge n; rw [← h, zero_pow two_ne_zero] at this; linarith [hL_pos n]
  have hv_res_le : ∀ n,
      ‖tricrystalSecondDerivCLM c (vH2 n) - r • tricrystalH2ToL2CLM (vH2 n)‖ ^ 2 ≤
        (c 0 ^ 2 * (M₂ + 2 * k0 * M₁)) ^ 2 / L n := fun n ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ j : Fin 3,
        ‖(tricrystalSecondDerivCLM c (vH2 n) - r • tricrystalH2ToL2CLM (vH2 n)) j‖ ^ 2 =
          if j = 0 then ‖(-(c 0 ^ 2)) • halfLineH2SecondDerivL (hH2 n) -
            r • halfLineH2ValueL (hH2 n)‖ ^ 2 else 0 := fun j ↦ by
      rw [PiLp.sub_apply, PiLp.smul_apply, tricrystalSecondDerivCLM_apply,
        tricrystalH2ToL2CLM_apply]
      change ‖(-(c j ^ 2)) • halfLineH2SecondDerivL (if j = 0 then hH2 n else 0) -
          r • halfLineH2ValueL (if j = 0 then hH2 n else 0)‖ ^ 2 = _
      split_ifs with hj
      · subst hj; rfl
      · simp
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, setIntegral_halfLineOpens']
    let q : ℝ → ℝ := fun x ↦ -(c 0 ^ 2) * (χ'' n x * Real.cos (k0 * x) -
      2 * k0 * χ' n x * Real.sin (k0 * x))
    have hcongr : ∫ x in Ioi (0 : ℝ),
          ⟪(((-(c 0 ^ 2)) • halfLineH2SecondDerivL (hH2 n) -
              r • halfLineH2ValueL (hH2 n) : HalfLineL2) : ℝ → ℝ) x,
            (((-(c 0 ^ 2)) • halfLineH2SecondDerivL (hH2 n) -
              r • halfLineH2ValueL (hH2 n) : HalfLineL2) : ℝ → ℝ) x⟫_ℝ =
        ∫ x in Ioi (0 : ℝ), (q x) ^ 2 := by
      refine integral_congr_ae ?_
      have hv := TauCeti.Wkp.halfLineH2ValueL_apply (hH2 n) ▸
        W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L (hH2 n))
      filter_upwards [ae_halfLineOpens_iff'.mp
          (Lp.coeFn_sub ((-(c 0 ^ 2)) • halfLineH2SecondDerivL (hH2 n))
            (r • halfLineH2ValueL (hH2 n))),
        ae_halfLineOpens_iff'.mp (Lp.coeFn_smul (-(c 0 ^ 2)) (halfLineH2SecondDerivL (hH2 n))),
        ae_halfLineOpens_iff'.mp (Lp.coeFn_smul r (halfLineH2ValueL (hH2 n))),
        halfLineH2SecondDeriv_mkHalfLineH2_ae (f := f n) (f' := f' n) (f'' := f'' n)
          _ _ _ _ _ _ _ _, hv, ae_restrict_mem measurableSet_Ioi] with x hsub hs1 hs2 h2 hval hxIoi
      rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hs1, hs2, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      change (-(c 0 ^ 2) * halfLineH2SecondDeriv (hH2 n) x -
          r * (halfLineH2ValueL (hH2 n) : ℝ → ℝ) x) *
        (-(c 0 ^ 2) * halfLineH2SecondDeriv (hH2 n) x -
          r * (halfLineH2ValueL (hH2 n) : ℝ → ℝ) x) = (q x) ^ 2
      rw [hval, ← TauCeti.Wkp.halfLineH2Val_def]
      dsimp only [hH2]
      rw [h2, halfLineH2Val_mkHalfLineH2 _ _ _ _ _ _ _ _ (mem_Ioi.mp hxIoi).le, ← sq]
      congr 1; dsimp only [f'', f, q]; linear_combination hc0_sq * (χ n x * Real.cos (k0 * x))
    rw [hcongr]
    have hq_cont : Continuous q :=
      continuous_const.mul (((continuous_const.mul (hb''_c.comp (by fun_prop))).mul
        (by fun_prop)).sub ((continuous_const.mul (continuous_const.mul
        (hb'_c.comp (by fun_prop)))).mul (by fun_prop)))
    have hq_eq : ∫ x in Ioi (0 : ℝ), (q x) ^ 2 = ∫ x in Ioc (a n) (a n + L n), (q x) ^ 2 := by
      have hsub : Ioc (a n) (a n + L n) ⊆ Ioi (0 : ℝ) := fun x hx ↦
        (by linarith [ha_ge1 n] : (0 : ℝ) < a n).trans hx.1
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1; funext x
      by_cases hx : x ∈ Ioc (a n) (a n + L n)
      · simp [hx, hsub hx]
      · have hout := hχ_zero n x (by by_contra hn; push Not at hn; exact hx ⟨hn.1, hn.2.le⟩)
        have hqx : q x = 0 := by dsimp only [q]; rw [hout.2.1, hout.2.2]; ring
        by_cases hIoi : x ∈ Ioi (0 : ℝ) <;> simp [hx, hIoi, hqx]
    rw [hq_eq]
    have hq_pt : ∀ x, (q x) ^ 2 ≤ (c 0 ^ 2 * (M₂ + 2 * k0 * M₁) / L n) ^ 2 := fun x ↦ by
      rw [← sq_abs (q x)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have hχ'b : |χ' n x| ≤ M₁ / L n := by
        dsimp only [χ']; rw [abs_mul, abs_of_pos (inv_pos.mpr (hL_pos n)), ← div_eq_inv_mul]
        exact div_le_div_of_nonneg_right (hB₁ _) (hL_pos n).le
      have hχ''b : |χ'' n x| ≤ M₂ / L n := by
        dsimp only [χ'']; rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr (hL_pos n)) 2)]
        have hinv2 : (L n)⁻¹ ^ 2 ≤ (L n)⁻¹ := by
          rw [sq]; exact mul_le_of_le_one_left (inv_nonneg.mpr (hL_pos n).le)
            (inv_le_one_of_one_le₀ (hL_ge1 n))
        calc (L n)⁻¹ ^ 2 * |cosBump'' ((x - a n) / L n)|
            ≤ (L n)⁻¹ * M₂ := mul_le_mul hinv2 (hB₂ _) (abs_nonneg _) (inv_nonneg.mpr (hL_pos n).le)
          _ = M₂ / L n := by rw [div_eq_inv_mul]
      dsimp only [q]; rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
      have htri : |χ'' n x * Real.cos (k0 * x) - 2 * k0 * χ' n x * Real.sin (k0 * x)| ≤
          (M₂ + 2 * k0 * M₁) / L n := by
        calc _ ≤ |χ'' n x * Real.cos (k0 * x)| + |(2 * k0) * χ' n x * Real.sin (k0 * x)| := by
                simpa only [mul_assoc] using abs_sub _ _
          _ = |χ'' n x| * |Real.cos (k0 * x)| +
                (2 * k0) * |χ' n x| * |Real.sin (k0 * x)| := by
                rw [abs_mul, abs_mul ((2 * k0) * χ' n x), abs_mul (2 * k0),
                  abs_of_pos (by positivity : 0 < 2 * k0)]
          _ ≤ |χ'' n x| * 1 + (2 * k0) * |χ' n x| * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity))
          _ ≤ M₂ / L n + 2 * k0 * (M₁ / L n) := by
                rw [mul_one, mul_one]
                exact add_le_add hχ''b (mul_le_mul_of_nonneg_left hχ'b (by positivity))
          _ = (M₂ + 2 * k0 * M₁) / L n := by ring
      calc c 0 ^ 2 * _ ≤ c 0 ^ 2 * ((M₂ + 2 * k0 * M₁) / L n) :=
            mul_le_mul_of_nonneg_left htri (sq_nonneg _)
        _ = c 0 ^ 2 * (M₂ + 2 * k0 * M₁) / L n := by ring
    have hq_int : IntegrableOn (fun x ↦ (q x) ^ 2) (Ioc (a n) (a n + L n)) volume :=
      ((hq_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    calc ∫ x in Ioc (a n) (a n + L n), (q x) ^ 2
        ≤ ∫ _ in Ioc (a n) (a n + L n), (c 0 ^ 2 * (M₂ + 2 * k0 * M₁) / L n) ^ 2 :=
          integral_mono hq_int (integrableOn_const (by
            rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)) hq_pt
      _ = L n * (c 0 ^ 2 * (M₂ + 2 * k0 * M₁) / L n) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith [hL_pos n])]; ring
      _ = (c 0 ^ 2 * (M₂ + 2 * k0 * M₁)) ^ 2 / L n := by
          have hLn := (hL_pos n).ne'; field_simp [hLn]
  let uReal : ℕ → TricrystalL2 := fun n ↦
    (‖tricrystalH2ToL2CLM (vH2 n)‖)⁻¹ • tricrystalH2ToL2CLM (vH2 n)
  have hu_dom : ∀ n, WithLp.toLp 2 (Complexification.ofReal (uReal n)) ∈
      (tricrystalLaplacianNeumann c).complexifyL2.domain := fun n ↦
    ofReal_mem_complexifyL2_domain ((tricrystalLaplacianNeumann_domain c).symm ▸
      (tricrystalNeumannDom c).smul_mem _ ((mem_tricrystalNeumannDom_iff c _).mpr
        ⟨vH2 n, hv_neu n, rfl⟩))
  let uSeq : ℕ → (tricrystalLaplacianNeumann c).complexifyL2.domain :=
    fun n ↦ ⟨WithLp.toLp 2 (Complexification.ofReal (uReal n)), hu_dom n⟩
  refine ⟨uSeq, orthonormal_iff_ite.mpr fun i j ↦ ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      simp [uSeq, inner_self_eq_norm_sq_to_K, uReal, norm_smul, inv_mul_cancel₀ (hv_norm_pos i).ne']
    · simp only [hij, ↓reduceIte]
      apply Complex.ext
      · rw [WithLp.complexification_re_inner, Complex.zero_re]
        simp only [uSeq, Complexification.ofReal_re, Complexification.ofReal_im,
          inner_zero_left, add_zero, uReal, inner_smul_left, inner_smul_right, starRingEnd_apply,
          star_trivial]
        have h0 : ⟪tricrystalH2ToL2CLM (vH2 i), tricrystalH2ToL2CLM (vH2 j)⟫_ℝ = 0 := by
          rw [tricrystalL2_inner_eq]; refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [tricrystalH2ToL2CLM_apply, tricrystalH2ToL2CLM_apply]
          change ⟪halfLineH2ValueL (if k = 0 then hH2 i else 0),
            halfLineH2ValueL (if k = 0 then hH2 j else 0)⟫_ℝ = 0
          split_ifs
          · rw [L2.inner_def, setIntegral_halfLineOpens']
            refine integral_eq_zero_of_ae ?_
            have hvi := TauCeti.Wkp.halfLineH2ValueL_apply (hH2 i) ▸
              W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L (hH2 i))
            have hvj := TauCeti.Wkp.halfLineH2ValueL_apply (hH2 j) ▸
              W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L (hH2 j))
            filter_upwards [hvi, hvj, ae_restrict_mem measurableSet_Ioi] with x hxi hxj hxIoi
            rw [RCLike.inner_apply, conj_trivial, hxi, hxj, ← TauCeti.Wkp.halfLineH2Val_def,
              ← TauCeti.Wkp.halfLineH2Val_def]
            dsimp only [hH2]
            rw [halfLineH2Val_mkHalfLineH2 _ _ _ _ _ _ _ _ (mem_Ioi.mp hxIoi).le,
              halfLineH2Val_mkHalfLineH2 _ _ _ _ _ _ _ _ (mem_Ioi.mp hxIoi).le]
            have hdisj : ∀ p q, p < q → f p x * f q x = 0 := fun p q hpq ↦ by
              have hsep := (ha_step p).trans_le (ha_mono.monotone (Nat.succ_le_of_lt hpq))
              rcases le_or_gt x (a p + L p) with h | h
              · dsimp only [f]; rw [(hχ_zero q x (Or.inl (h.trans hsep.le))).1]; ring
              · dsimp only [f]; rw [(hχ_zero p x (Or.inr h.le)).1]; ring
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · rw [mul_comm]; exact hdisj i j hlt
            · exact hdisj j i hgt
          · simp
        rw [h0, mul_zero, mul_zero]
      · rw [WithLp.complexification_im_inner, Complex.zero_im]; simp [uSeq]
  · let C : ℝ := 2 * (c 0 ^ 2 * (M₂ + 2 * k0 * M₁))
    have hbound : ∀ n : ℕ,
        ‖(tricrystalLaplacianNeumann c).complexifyL2 (uSeq n) - (r : ℂ) • (uSeq n : TricrystalL2C)‖
          ≤ C / L n := fun n ↦ by
      have hvm : tricrystalH2ToL2CLM (vH2 n) ∈ (tricrystalLaplacianNeumann c).domain :=
        (tricrystalLaplacianNeumann_domain c).symm ▸
          (mem_tricrystalNeumannDom_iff c _).mpr ⟨vH2 n, hv_neu n, rfl⟩
      have hu_eq : (tricrystalLaplacianNeumann c).complexifyL2 (uSeq n) -
            (r : ℂ) • (uSeq n : TricrystalL2C) =
          WithLp.toLp 2 (Complexification.ofReal
            ((‖tricrystalH2ToL2CLM (vH2 n)‖)⁻¹ •
              (tricrystalSecondDerivCLM c (vH2 n) - r • tricrystalH2ToL2CLM (vH2 n)))) := by
        have hreal_app : tricrystalLaplacianNeumann c
              ⟨uReal n, (tricrystalLaplacianNeumann c).domain.smul_mem _ hvm⟩ =
            (‖tricrystalH2ToL2CLM (vH2 n)‖)⁻¹ • tricrystalSecondDerivCLM c (vH2 n) := by
          change tricrystalLaplacianNeumann c
              ((‖tricrystalH2ToL2CLM (vH2 n)‖)⁻¹ • ⟨tricrystalH2ToL2CLM (vH2 n), hvm⟩) = _
          rw [LinearPMap.map_smul, tricrystalLaplacianNeumann_apply hvm]
        apply WithLp.ofLp_injective 2; apply Complexification.ext
        · simp only [WithLp.ofLp_sub, Complexification.sub_re, LinearPMap.complexifyL2_apply_re,
            WithLp.ofLp_smul, Complexification.smul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_smul, sub_zero, Complexification.ofReal_re, uSeq]
          rw [hreal_app, smul_sub]; dsimp only [uReal]; rw [smul_comm]
        · simp only [WithLp.ofLp_sub, Complexification.sub_im, LinearPMap.complexifyL2_apply_im,
            WithLp.ofLp_smul, Complexification.smul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_smul, zero_add, Complexification.ofReal_im, uSeq]
          rw [show tricrystalLaplacianNeumann c
              ⟨0, (tricrystalLaplacianNeumann c).domain.zero_mem⟩ = 0 from LinearPMap.map_zero _,
            smul_zero, sub_self]
      rw [hu_eq, WithLp.complexification_norm_toLp_ofReal, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_norm]
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, inv_pow, div_pow]
      have hinv_le : (‖tricrystalH2ToL2CLM (vH2 n)‖ ^ 2)⁻¹ ≤ 4 / L n := by
        rw [← one_div, div_le_div_iff₀ (pow_pos (hv_norm_pos n) 2) (hL_pos n)]
        linarith [hv_norm_ge n]
      calc (‖tricrystalH2ToL2CLM (vH2 n)‖ ^ 2)⁻¹ *
            ‖tricrystalSecondDerivCLM c (vH2 n) - r • tricrystalH2ToL2CLM (vH2 n)‖ ^ 2
          ≤ (4 / L n) * ((c 0 ^ 2 * (M₂ + 2 * k0 * M₁)) ^ 2 / L n) :=
            mul_le_mul hinv_le (hv_res_le n) (sq_nonneg _) (by positivity)
        _ = C ^ 2 / L n ^ 2 := by dsimp only [C]; ring
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    have hL_top : Tendsto L atTop atTop := by
      have hnat : Tendsto (fun n : ℕ ↦ ((n + m : ℕ) : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat m)
      simpa only [L, mul_div_right_comm] using
        hnat.const_mul_atTop (by positivity : 0 < 2 * Real.pi / k0)
    have hlim : Tendsto (fun n ↦ C * (L n)⁻¹) atTop (𝓝 0) :=
      mul_zero C ▸ (tendsto_inv_atTop_zero.comp hL_top).const_mul C
    simpa only [div_eq_mul_inv] using hlim

/-- The essential (non-discrete) spectrum of the uncoupled Neumann extension `(T_∞)_ℂ` is
`[0, ∞)`. -/
theorem nonDiscreteSpectrum_tricrystalLaplacianNeumann (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) :
    (tricrystalLaplacianNeumann c).complexifyL2.nonDiscreteSpectrum =
      Complex.ofReal '' Ici (0 : ℝ) := by
  have hSA := isSelfAdjoint_tricrystalLaplacianNeumann_complexifyL2 c hc
  refine hSA.nonDiscreteSpectrum_eq_ofReal_Ici_of_isNonnegative
    (complexifyL2_hasLowerBound (isNonnegative_tricrystalLaplacianNeumann c)) ?_
  rintro _ ⟨r, hr, rfl⟩
  rcases hr.eq_or_lt with rfl | hpos
  · refine hSA.isClosed_nonDiscreteSpectrum.mem_of_tendsto (b := atTop)
      (f := fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) ?_
      (Eventually.of_forall fun n ↦ hSA.weylSpectrum_subset_nonDiscreteSpectrum
        (mem_weylSpectrum_tricrystalLaplacianNeumann_of_pos c hc
          (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))))
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
  · exact hSA.weylSpectrum_subset_nonDiscreteSpectrum
      (mem_weylSpectrum_tricrystalLaplacianNeumann_of_pos c hc hpos)

/-- The full spectrum of the uncoupled Neumann extension `(T_∞)_ℂ` is `[0, ∞)`. -/
theorem spectrum_tricrystalLaplacianNeumann (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) :
    (tricrystalLaplacianNeumann c).complexifyL2.spectrum = Complex.ofReal '' Ici (0 : ℝ) :=
  (isSelfAdjoint_tricrystalLaplacianNeumann_complexifyL2 c
      hc).spectrum_eq_ofReal_Ici_of_isNonnegative
    (complexifyL2_hasLowerBound (isNonnegative_tricrystalLaplacianNeumann c))
    (nonDiscreteSpectrum_tricrystalLaplacianNeumann c hc).symm.subset

/-- **Proposition `\ref{T}` (essential spectrum of `T_λ`)**: for every `λ : ℝ` (including `λ ≠ 0`
and `λ = 0`), `σ_ess((T_λ)_ℂ) = [0, ∞)` by Weyl's theorem on the rank-1 Krein resolvent
difference `(T_λ + α²I)⁻¹ - (T_∞ + α²I)⁻¹`. -/
theorem nonDiscreteSpectrum_tricrystalLaplacianExt (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) (lam : ℝ) :
    (tricrystalLaplacianExt c lam).complexifyL2.nonDiscreteSpectrum =
      Complex.ofReal '' Ici (0 : ℝ) := by
  obtain ⟨α, hα, hden⟩ := exists_pos_krein_param c hc lam
  have hR_ext := isResolventAt_tricrystalLaplacianExt c hc lam α hα hden
  have hR_neu := isResolventAt_tricrystalLaplacianNeumann c hc α hα
  have hres_ext : (-(α ^ 2) : ℂ) ∈ (tricrystalLaplacianExt c lam).complexifyL2.resolventSet := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_pow] using
      (isResolventAt_complexifyL2_ofReal hR_ext).mem_resolventSet
  have hres_neu : (-(α ^ 2) : ℂ) ∈ (tricrystalLaplacianNeumann c).complexifyL2.resolventSet := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_pow] using
      (isResolventAt_complexifyL2_ofReal hR_neu).mem_resolventSet
  let ψL2 := tricrystalH2ToL2CLM (tricrystalExtHomogH2 c hc α hα)
  let denom := α * (lam * α + ∑ j : Fin 3, |c j|)
  let K : TricrystalL2 →L[ℝ] TricrystalL2 := ((-denom⁻¹) • innerSL ℝ ψL2).smulRight ψL2
  have hdiff : (tricrystalLaplacianExt c lam).complexifyL2.subInv (-(α ^ 2) : ℂ) -
        (tricrystalLaplacianNeumann c).complexifyL2.subInv (-(α ^ 2) : ℂ) = K.complexifyL2 := by
    have h1 := subInv_complexifyL2_ofReal hR_ext
    have h2 := subInv_complexifyL2_ofReal hR_neu
    simp only [Complex.ofReal_neg, Complex.ofReal_pow] at h1 h2
    rw [h1, h2, tricrystalExtResolventCLM_eq, ContinuousLinearMap.complexifyL2_add,
      add_sub_cancel_left]
  have hK_cpt : IsCompactOperator K.complexifyL2 := by
    let ψC : TricrystalL2C := WithLp.toLp 2 (Complexification.ofReal ψL2)
    have hrange : LinearMap.range (K.complexifyL2 : TricrystalL2C →ₗ[ℂ] TricrystalL2C) ≤
        Submodule.span ℂ {ψC} := by
      rintro _ ⟨z, rfl⟩
      refine Submodule.mem_span_singleton.mpr
        ⟨⟨(-denom⁻¹) * ⟪ψL2, z.ofLp.re⟫_ℝ, (-denom⁻¹) * ⟪ψL2, z.ofLp.im⟫_ℝ⟩, ?_⟩
      apply WithLp.ofLp_injective 2; apply Complexification.ext <;>
        simp [K, ψC, Complexification.smul_re, Complexification.smul_im]
    have : FiniteDimensional ℂ (Submodule.span ℂ {ψC}) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton ψC)
    have : FiniteDimensional ℂ
        (LinearMap.range (K.complexifyL2 : TricrystalL2C →ₗ[ℂ] TricrystalL2C)) :=
      Submodule.finiteDimensional_of_le hrange
    exact (LinearMap.hasFiniteRange_iff_range.mpr
      (Module.Finite.iff_fg.mp inferInstance)).isCompactOperator
  rw [(isSelfAdjoint_tricrystalLaplacianExt_complexifyL2 c hc
      lam).nonDiscreteSpectrum_eq_of_isCompactOperator_subInv_sub
    (isSelfAdjoint_tricrystalLaplacianNeumann_complexifyL2 c hc) hres_ext hres_neu
    (hdiff.symm ▸ hK_cpt)]
  exact nonDiscreteSpectrum_tricrystalLaplacianNeumann c hc

private lemma eq_zero_of_tricrystalSecondDeriv_eq_smul_nonneg (c : Fin 3 → ℝ)
    (hc : ∀ j, c j ≠ 0) {r : ℝ} (hr : 0 ≤ r) {u : TricrystalH2}
    (hode : tricrystalSecondDerivCLM c u = r • tricrystalH2ToL2CLM u) : u = 0 := by
  ext j : 1; rw [PiLp.zero_apply]
  have hj_ae : halfLineH2SecondDeriv (u j) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ (-(r / c j ^ 2)) * halfLineH2Val (u j) x := by
    have heq := congrArg (fun f : TricrystalL2 ↦ f j) hode
    rw [tricrystalSecondDerivCLM_apply, PiLp.smul_apply, tricrystalH2ToL2CLM_apply] at heq
    have hval := TauCeti.Wkp.halfLineH2ValueL_apply (u j) ▸
      W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L (u j))
    filter_upwards [ae_halfLineOpens_iff'.mp (Lp.ext_iff.mp heq),
      ae_halfLineOpens_iff'.mp (Lp.coeFn_smul (-(c j ^ 2)) (halfLineH2SecondDerivL (u j))),
      ae_halfLineOpens_iff'.mp (Lp.coeFn_smul r (halfLineH2ValueL (u j))), hval] with
        x hx hs1 hs2 hvx
    rw [hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hx
    change -(c j ^ 2) * halfLineH2SecondDeriv (u j) x =
      r * (halfLineH2ValueL (u j) : ℝ → ℝ) x at hx
    rw [hvx, ← TauCeti.Wkp.halfLineH2Val_def] at hx
    have hc0 := hc j
    have hneg : -(c j ^ 2) * halfLineH2SecondDeriv (u j) x = r * halfLineH2Val (u j) x := hx
    field_simp [hc0]; linarith
  let E : ℝ → ℝ := fun x ↦ c j ^ 2 * (halfLineH2Deriv (u j) x) ^ 2 +
    r * (halfLineH2Val (u j) x) ^ 2
  have hE_const : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → E b = E a := fun {a b} ha hab ↦ by
    have h1 := TauCeti.W1p.halfLineEval_sq_sub_eq_two_mul_integral
      (TauCeti.Wkp.halfLineH2ToH1L (u j)) ha hab
    have h2 := TauCeti.W1p.halfLineEval_sq_sub_eq_two_mul_integral
      (TauCeti.Wkp.halfLineH2DerivToH1L (u j)) ha hab
    have hi : ∀ v : HalfLineH1, IntervalIntegrable
        (fun t ↦ halfLineEval v t * (W1p.gradient v : ℝ → ℝ) t) volume a b := fun v ↦ by
      have hv_m : MemLp (W1p.value v : ℝ → ℝ) 2 (volume.restrict (Ioi (0 : ℝ))) := by
        rw [← TauCeti.W1p.coe_halfLineOpens]; exact Lp.memLp (W1p.value v)
      have hg_m : MemLp (W1p.gradient v : ℝ → ℝ) 2 (volume.restrict (Ioi (0 : ℝ))) := by
        rw [← TauCeti.W1p.coe_halfLineOpens]; exact Lp.memLp (W1p.gradient v)
      have hint : IntegrableOn (fun t ↦ halfLineEval v t * (W1p.gradient v : ℝ → ℝ) t)
          (Ioi (0 : ℝ)) volume :=
        (hv_m.ae_eq (W1p.value_ae_eq_halfLineEval v)).integrable_mul hg_m
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)))
    have hsum0 : c j ^ 2 * (2 * ∫ t in a..b,
            halfLineEval (TauCeti.Wkp.halfLineH2DerivToH1L (u j)) t *
              (W1p.gradient (TauCeti.Wkp.halfLineH2DerivToH1L (u j)) : ℝ → ℝ) t) +
        r * (2 * ∫ t in a..b, halfLineEval (TauCeti.Wkp.halfLineH2ToH1L (u j)) t *
          (W1p.gradient (TauCeti.Wkp.halfLineH2ToH1L (u j)) : ℝ → ℝ) t) = 0 := by
      rw [← mul_assoc, ← mul_assoc, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hi _).const_mul _) ((hi _).const_mul _)]
      refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hj_ae,
        (ae_restrict_iff' measurableSet_Ioi).mp (TauCeti.Wkp.gradient_ae_eq_halfLineH2Deriv (u j)),
        (ae_restrict_iff' measurableSet_Ioi).mp
          (TauCeti.Wkp.halfLineH2SecondDeriv_ae_eq_gradient (u j))] with t hode_t hg1 hg2 hmem
      rw [uIoc_of_le hab] at hmem
      have htpos : t ∈ Ioi (0 : ℝ) := ha.trans_lt hmem.1
      have h1' : (W1p.gradient (TauCeti.Wkp.halfLineH2ToH1L (u j)) : ℝ → ℝ) t =
          halfLineH2Deriv (u j) t := by
        have := hg1 htpos; rwa [TauCeti.Wkp.halfLineH2DerivL_apply] at this
      rw [h1', (hg2 htpos).symm, hode_t htpos, ← TauCeti.Wkp.halfLineH2Val_def,
        ← TauCeti.Wkp.halfLineH2Deriv_def]
      have hc0 := hc j; field_simp [hc0]; ring
    dsimp only [E]
    rw [TauCeti.Wkp.halfLineH2Deriv_def, TauCeti.Wkp.halfLineH2Deriv_def,
      TauCeti.Wkp.halfLineH2Val_def, TauCeti.Wkp.halfLineH2Val_def]
    rw [← h1, ← h2] at hsum0; linarith
  have hE_tend : Tendsto E atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using
      (((TauCeti.Wkp.tendsto_halfLineH2Deriv_atTop (u j)).pow 2).const_mul (c j ^ 2)).add
        (((TauCeti.Wkp.tendsto_halfLineH2Val_atTop (u j)).pow 2).const_mul r)
  have hderiv0 : ∀ a : ℝ, 0 ≤ a → halfLineH2Deriv (u j) a = 0 := fun a ha ↦ by
    have h0 : E a = 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr' ((eventually_ge_atTop a).mono fun b hb ↦ (hE_const ha hb).symm))
      hE_tend
    exact sq_eq_zero_iff.mp <| by
      have hc2 : 0 < c j ^ 2 := sq_pos_of_ne_zero (hc j)
      nlinarith [sq_nonneg (halfLineH2Deriv (u j) a), sq_nonneg (halfLineH2Val (u j) a)]
  have hval0 : halfLineH2Val (u j) 0 = 0 := by
    have hconst : ∀ b : ℝ, 0 ≤ b → halfLineH2Val (u j) b = halfLineH2Val (u j) 0 := fun b hb ↦ by
      have hftc := TauCeti.Wkp.halfLineH2Val_sub_eq_integral_deriv (u j) le_rfl hb
      have hint0 : ∫ t in (0 : ℝ)..b, halfLineH2Deriv (u j) t = 0 :=
        (intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hb] at ht; exact hderiv0 t ht.1).trans intervalIntegral.integral_zero
      linarith
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun b hb ↦ (hconst b hb).symm))
      (TauCeti.Wkp.tendsto_halfLineH2Val_atTop (u j))
  exact TauCeti.Wkp.eq_zero_of_ae_secondDeriv_eq_mul_halfLine
    (fun R _ ↦ integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
    hj_ae hval0 (hderiv0 0 le_rfl)

private lemma notMem_pointSpectrum_tricrystalLaplacianExt_of_nonneg (c : Fin 3 → ℝ)
    (hc : ∀ j, c j ≠ 0) (lam : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) ∉ (tricrystalLaplacianExt c lam).complexifyL2.pointSpectrum := by
  rintro ⟨x, hx0, hTx⟩
  have hx_mem := ((tricrystalLaplacianExt c lam).mem_complexifyL2_domain _).mp x.2
  obtain ⟨ur, _, hur_eq⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp
    (tricrystalLaplacianExt_domain c lam ▸ hx_mem.1)
  obtain ⟨ui, _, hui_eq⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp
    (tricrystalLaplacianExt_domain c lam ▸ hx_mem.2)
  have hre : tricrystalSecondDerivCLM c ur = r • tricrystalH2ToL2CLM ur := by
    have h := congrArg (fun z : TricrystalL2C ↦ z.ofLp.re) hTx
    rwa [LinearPMap.complexifyL2_apply_re, WithLp.ofLp_smul, Complexification.smul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero,
      show (⟨x.1.ofLp.re, hx_mem.1⟩ : (tricrystalLaplacianExt c lam).domain) =
        ⟨tricrystalH2ToL2CLM ur, hur_eq.symm ▸ hx_mem.1⟩ from Subtype.ext hur_eq.symm,
      tricrystalLaplacianExt_apply, ← hur_eq] at h
  have him : tricrystalSecondDerivCLM c ui = r • tricrystalH2ToL2CLM ui := by
    have h := congrArg (fun z : TricrystalL2C ↦ z.ofLp.im) hTx
    rwa [LinearPMap.complexifyL2_apply_im, WithLp.ofLp_smul, Complexification.smul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_smul, zero_add,
      show (⟨x.1.ofLp.im, hx_mem.2⟩ : (tricrystalLaplacianExt c lam).domain) =
        ⟨tricrystalH2ToL2CLM ui, hui_eq.symm ▸ hx_mem.2⟩ from Subtype.ext hui_eq.symm,
      tricrystalLaplacianExt_apply, ← hui_eq] at h
  apply hx0; apply WithLp.ofLp_injective 2; apply Complexification.ext
  · rw [← hur_eq, eq_zero_of_tricrystalSecondDeriv_eq_smul_nonneg c hc hr hre, map_zero]; rfl
  · rw [← hui_eq, eq_zero_of_tricrystalSecondDeriv_eq_smul_nonneg c hc hr him, map_zero]; rfl

/-- **Proposition `\ref{T}` (empty point spectrum for `λ ≥ 0`, in particular `λ > 0`)**: for
`lam ≥ 0`, `(T_λ)_ℂ` has no eigenvalues (`σ_p((T_λ)_ℂ) = ∅`) and `σ((T_λ)_ℂ) = [0, ∞)`. -/
theorem pointSpectrum_tricrystalLaplacianExt_eq_empty_of_nonneg (c : Fin 3 → ℝ)
    (hc : ∀ j, c j ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam) :
    (tricrystalLaplacianExt c lam).complexifyL2.pointSpectrum = ∅ ∧
      (tricrystalLaplacianExt c lam).complexifyL2.spectrum = Complex.ofReal '' Ici (0 : ℝ) := by
  have hspec : (tricrystalLaplacianExt c lam).complexifyL2.spectrum =
      Complex.ofReal '' Ici (0 : ℝ) :=
    (isSelfAdjoint_tricrystalLaplacianExt_complexifyL2 c hc
        lam).spectrum_eq_ofReal_Ici_of_isNonnegative
      (complexifyL2_hasLowerBound (isNonnegative_tricrystalLaplacianExt_of_nonneg c hlam))
      (nonDiscreteSpectrum_tricrystalLaplacianExt c hc lam).symm.subset
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_, hspec⟩
  obtain ⟨r, hr, rfl⟩ := hspec ▸ LinearPMap.pointSpectrum_subset_spectrum _ hz
  exact notMem_pointSpectrum_tricrystalLaplacianExt_of_nonneg c hc lam hr hz

/-- **Proposition `\ref{T}` (unique simple negative eigenvalue and Morse index 1 for `λ < 0`)**:
for `lam < 0`, `(T_λ)_ℂ` has the unique simple negative eigenvalue `r₀ = -(∑ |c_j| / λ)²`,
no other eigenvalues (`σ_p((T_λ)_ℂ) = {r₀}`), full spectrum `{r₀} ∪ [0, ∞)`, and Morse index `1`. -/
theorem pointSpectrum_and_morseIndex_tricrystalLaplacianExt_of_neg (c : Fin 3 → ℝ)
    (hc : ∀ j, c j ≠ 0) {lam : ℝ} (hlam : lam < 0) :
    let r₀ : ℝ := -((∑ j : Fin 3, |c j|) / lam) ^ 2
    r₀ < 0 ∧
      (tricrystalLaplacianExt c lam).complexifyL2.pointSpectrum = {(r₀ : ℂ)} ∧
      (tricrystalLaplacianExt c lam).complexifyL2.spectrum =
        {(r₀ : ℂ)} ∪ Complex.ofReal '' Ici (0 : ℝ) ∧
      Module.finrank ℂ (LinearMap.ker
        ((tricrystalLaplacianExt c lam).complexifyL2.smulSub (r₀ : ℂ))) = 1 ∧
      HasMorseIndex (tricrystalLaplacianExt c lam).complexifyL2
        (isSelfAdjoint_tricrystalLaplacianExt_complexifyL2 c hc lam) 1 := by
  let S_c : ℝ := ∑ j : Fin 3, |c j|
  have hSc : 0 < S_c := Finset.sum_pos (fun j _ ↦ abs_pos.mpr (hc j)) Finset.univ_nonempty
  let α₀ : ℝ := -S_c / lam
  have hα₀ : 0 < α₀ := div_pos_of_neg_of_neg (neg_neg_of_pos hSc) hlam
  let r₀ : ℝ := -(S_c / lam) ^ 2
  have hr₀_eq : r₀ = -(α₀ ^ 2) := by dsimp only [r₀, α₀]; rw [neg_div, neg_sq]
  have hr₀_neg : r₀ < 0 := hr₀_eq ▸ neg_neg_of_pos (sq_pos_of_pos hα₀)
  let ψ := tricrystalExtHomogH2 c hc α₀ hα₀
  have hψ_dom_real : InTricrystalDeltaPrimeDom c lam ψ :=
    ⟨by rw [tricrystalExtHomogH2_deriv_zero, tricrystalExtHomogH2_deriv_zero],
     by rw [tricrystalExtHomogH2_deriv_zero, tricrystalExtHomogH2_deriv_zero], by
       rw [Finset.sum_congr rfl fun j _ ↦ tricrystalExtHomogH2_val_zero c hc α₀ hα₀ j,
         tricrystalExtHomogH2_deriv_zero c hc α₀ hα₀ 0]
       dsimp only [α₀, S_c]; field_simp [hlam.ne]⟩
  have hψ_mem : tricrystalH2ToL2CLM ψ ∈ (tricrystalLaplacianExt c lam).domain :=
    (tricrystalLaplacianExt_domain c lam).symm ▸
      (mem_tricrystalDeltaPrimeDom_iff c lam _).mpr ⟨ψ, hψ_dom_real, rfl⟩
  let ψC : TricrystalL2C := WithLp.toLp 2 (Complexification.ofReal (tricrystalH2ToL2CLM ψ))
  have hψC_mem : ψC ∈ (tricrystalLaplacianExt c lam).complexifyL2.domain :=
    ofReal_mem_complexifyL2_domain hψ_mem
  have hψC_eig : (tricrystalLaplacianExt c lam).complexifyL2 ⟨ψC, hψC_mem⟩ = (r₀ : ℂ) • ψC := by
    apply WithLp.ofLp_injective 2; apply Complexification.ext
    · simp only [LinearPMap.complexifyL2_apply_re, WithLp.ofLp_smul, Complexification.smul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero, ψC, Complexification.ofReal_re]
      rw [tricrystalLaplacianExt_apply hψ_mem, tricrystalExtHomogH2_ode c hc α₀ hα₀, hr₀_eq]
    · simp only [LinearPMap.complexifyL2_apply_im, WithLp.ofLp_smul, Complexification.smul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_smul, zero_add, ψC, Complexification.ofReal_im]
      rw [show tricrystalLaplacianExt c lam ⟨0, (tricrystalLaplacianExt c lam).domain.zero_mem⟩ =
        0 from LinearPMap.map_zero _, smul_zero]
  have hψC_ne : ψC ≠ 0 := fun h0 ↦ tricrystalExtHomogH2_ne_zero c hc α₀ hα₀ <| by
    simpa [ψC] using congrArg (fun z : TricrystalL2C ↦ z.ofLp.re) h0
  have hr₀_pt : (r₀ : ℂ) ∈ (tricrystalLaplacianExt c lam).complexifyL2.pointSpectrum :=
    ⟨⟨ψC, hψC_mem⟩, hψC_ne, hψC_eig⟩
  have hSA := isSelfAdjoint_tricrystalLaplacianExt_complexifyL2 c hc lam
  have hspec : (tricrystalLaplacianExt c lam).complexifyL2.spectrum =
      {(r₀ : ℂ)} ∪ Complex.ofReal '' Ici (0 : ℝ) := by
    refine Subset.antisymm (fun z hz ↦ ?_) (union_subset
      (singleton_subset_iff.mpr (LinearPMap.pointSpectrum_subset_spectrum _ hr₀_pt))
      ((nonDiscreteSpectrum_tricrystalLaplacianExt c hc lam).symm.subset.trans
        (LinearPMap.nonDiscreteSpectrum_subset_spectrum _)))
    have hz_eq : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (hSA.spectrum_subset_im_eq_zero hz).symm
    rw [← hz_eq] at hz ⊢
    rcases lt_or_ge z.re 0 with hlt | hge
    · by_cases heq : z.re = r₀
      · exact Or.inl (by rw [heq]; rfl)
      · let α := Real.sqrt (-z.re)
        have hα : 0 < α := Real.sqrt_pos.mpr (neg_pos.mpr hlt)
        have hr_sq : z.re = -(α ^ 2) := by rw [Real.sq_sqrt (neg_nonneg.mpr hlt.le), neg_neg]
        have hden : lam * α + S_c ≠ 0 := fun h0 ↦ heq <| by
          have : α = α₀ := by dsimp only [α₀]; field_simp [hlam.ne]; linarith
          rw [hr_sq, hr₀_eq, this]
        exact absurd ((isResolventAt_complexifyL2_ofReal
          (isResolventAt_tricrystalLaplacianExt c hc lam α hα hden)).mem_resolventSet)
          (by simpa only [LinearPMap.mem_spectrum_iff, hr_sq] using hz)
    · exact Or.inr ⟨z.re, hge, rfl⟩
  have hpt : (tricrystalLaplacianExt c lam).complexifyL2.pointSpectrum = {(r₀ : ℂ)} := by
    refine Subset.antisymm (fun z hz ↦ ?_) (singleton_subset_iff.mpr hr₀_pt)
    rcases hspec ▸ LinearPMap.pointSpectrum_subset_spectrum _ hz with h1 | ⟨r, hr, rfl⟩
    · exact h1
    · exact absurd hz (notMem_pointSpectrum_tricrystalLaplacianExt_of_nonneg c hc lam hr)
  have hd_T := dense_tricrystalLaplacian_complexifyL2 c
  have hsym_T := (isFormalAdjoint_tricrystalLaplacian c).complexifyL2
  have hbound_T : (tricrystalLaplacian c).complexifyL2.HasLowerBound 0 :=
    complexifyL2_hasLowerBound (isNonnegative_tricrystalLaplacian c)
  have hdef_T : (tricrystalLaplacian c).complexifyL2.deficiencyIndexPlus ≤ (1 : ℕ) := by
    rw [deficiencyIndexPlus_tricrystalLaplacian_eq_one c hc]; simp
  have hle_T := le_complexifyL2 (tricrystalLaplacian_le_ext c lam)
  have hsemi := semibounded_morse_index_le hd_T hsym_T hbound_T hdef_T hle_T hSA
  have : FiniteDimensional ℂ
      (LinearMap.ker ((tricrystalLaplacianExt c lam).complexifyL2.smulSub (r₀ : ℂ))) :=
    hsemi.2.2.1 r₀ hr₀_neg
  have hfin := LinearPMap.finite_spectrum_inter_Iio_of_hasLowerBound hd_T hsym_T hbound_T hdef_T
    hle_T hSA
  have hr₀_in : r₀ ∈ hfin.1.toFinset := hfin.1.mem_toFinset.mpr
    ⟨LinearPMap.pointSpectrum_subset_spectrum _ hr₀_pt, hr₀_neg⟩
  have hker_le : Module.finrank ℂ
      (LinearMap.ker ((tricrystalLaplacianExt c lam).complexifyL2.smulSub (r₀ : ℂ))) ≤ 1 :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr₀_in).trans hsemi.2.2.2
  have hker_ge : 1 ≤ Module.finrank ℂ
      (LinearMap.ker ((tricrystalLaplacianExt c lam).complexifyL2.smulSub (r₀ : ℂ))) := by
    have hmem : (⟨ψC, hψC_mem⟩ : (tricrystalLaplacianExt c lam).complexifyL2.domain) ∈
        LinearMap.ker ((tricrystalLaplacianExt c lam).complexifyL2.smulSub (r₀ : ℂ)) := by
      rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, hψC_eig, sub_self]
    have hψ_sub_ne : (⟨ψC, hψC_mem⟩ : (tricrystalLaplacianExt c lam).complexifyL2.domain) ≠ 0 :=
      fun h ↦ hψC_ne (congrArg Subtype.val h)
    calc (1 : ℕ) = Module.finrank ℂ (Submodule.span ℂ
          {(⟨ψC, hψC_mem⟩ : (tricrystalLaplacianExt c lam).complexifyL2.domain)}) :=
        (finrank_span_singleton (K := ℂ) hψ_sub_ne).symm
      _ ≤ _ := Submodule.finrank_mono (Submodule.span_le.mpr (singleton_subset_iff.mpr hmem))
  have : FiniteDimensional ℂ
      (((tricrystalLaplacianExt c lam).complexifyL2.realSpectralPVM hSA).proj
        (Iio 0) measurableSet_Iio).range := hsemi.2.1.1
  have hmorse_ge : 1 ≤ Module.finrank ℂ
      (((tricrystalLaplacianExt c lam).complexifyL2.realSpectralPVM hSA).proj
        (Iio 0) measurableSet_Iio).range := by
    have hne_proj := LinearPMap.realSpectralPVM_proj_ne_zero_of_isOpen hSA isOpen_Iio
      ⟨r₀, hr₀_neg, LinearPMap.pointSpectrum_subset_spectrum _ hr₀_pt⟩
    obtain ⟨ξ, hξ⟩ : ∃ ξ : TricrystalL2C,
        ((tricrystalLaplacianExt c lam).complexifyL2.realSpectralPVM hSA).proj
          (Iio 0) measurableSet_Iio ξ ≠ 0 := by
      by_contra h; push Not at h; exact hne_proj (ContinuousLinearMap.ext h)
    have hrange_mem : (((tricrystalLaplacianExt c lam).complexifyL2.realSpectralPVM hSA).proj
        (Iio 0) measurableSet_Iio) ξ ∈
        (((tricrystalLaplacianExt c lam).complexifyL2.realSpectralPVM hSA).proj
          (Iio 0) measurableSet_Iio).range := ⟨ξ, rfl⟩
    calc (1 : ℕ) = Module.finrank ℂ (Submodule.span ℂ
          {((((tricrystalLaplacianExt c lam).complexifyL2.realSpectralPVM hSA).proj
            (Iio 0) measurableSet_Iio) ξ)}) :=
        (finrank_span_singleton (K := ℂ) hξ).symm
      _ ≤ _ := Submodule.finrank_mono (Submodule.span_le.mpr (singleton_subset_iff.mpr hrange_mem))
  exact ⟨hr₀_neg, hpt, hspec, le_antisymm hker_le hker_ge,
    (hasMorseIndex_iff_finiteDimensional_finrank _ hSA 1).mpr
      ⟨hsemi.2.1.1, le_antisymm hsemi.2.1.2 hmorse_ge⟩⟩

/-- **Proposition `\ref{T}` (empty point spectrum for `λ > 0`)**: for `lam > 0`, `(T_λ)_ℂ` has no
eigenvalues (`σ_p((T_λ)_ℂ) = ∅`) and `σ((T_λ)_ℂ) = [0, ∞)`. -/
theorem pointSpectrum_tricrystalLaplacianExt_eq_empty_of_pos (c : Fin 3 → ℝ)
    (hc : ∀ j, c j ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    (tricrystalLaplacianExt c lam).complexifyL2.pointSpectrum = ∅ ∧
      (tricrystalLaplacianExt c lam).complexifyL2.spectrum = Complex.ofReal '' Ici (0 : ℝ) :=
  pointSpectrum_tricrystalLaplacianExt_eq_empty_of_nonneg c hc hlam.le

/-- **Proposition `\ref{T}` (complete spectral classification of `T_λ`)**: for every
`c : Fin 3 → ℝ` with `∀ j, c j ≠ 0` and every `lam : ℝ`:
1. `σ_ess((T_λ)_ℂ) = [0, ∞)` (`nonDiscreteSpectrum`);
2. for `lam ≥ 0`, `σ_p((T_λ)_ℂ) = ∅` and `σ((T_λ)_ℂ) = [0, ∞)`;
3. for `lam < 0`, `r₀ = -(∑ |c_j| / lam)²` is the unique simple negative eigenvalue
   (`σ_p((T_λ)_ℂ) = {r₀}`, geometric multiplicity `1`), `σ((T_λ)_ℂ) = {r₀} ∪ [0, ∞)`, and
   `(T_λ)_ℂ` has Morse index `1`. -/
theorem tricrystalLaplacianExt_spectrum_classification (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (lam : ℝ) :
    (tricrystalLaplacianExt c lam).complexifyL2.nonDiscreteSpectrum =
        Complex.ofReal '' Ici (0 : ℝ) ∧
      (0 ≤ lam →
        (tricrystalLaplacianExt c lam).complexifyL2.pointSpectrum = ∅ ∧
          (tricrystalLaplacianExt c lam).complexifyL2.spectrum = Complex.ofReal '' Ici (0 : ℝ)) ∧
      (lam < 0 →
        let r₀ : ℝ := -((∑ j : Fin 3, |c j|) / lam) ^ 2
        (tricrystalLaplacianExt c lam).complexifyL2.pointSpectrum = {(r₀ : ℂ)} ∧
          Module.finrank ℂ (LinearMap.ker
            ((tricrystalLaplacianExt c lam).complexifyL2.smulSub (r₀ : ℂ))) = 1 ∧
          (tricrystalLaplacianExt c lam).complexifyL2.spectrum =
            {(r₀ : ℂ)} ∪ Complex.ofReal '' Ici (0 : ℝ) ∧
          HasMorseIndex (tricrystalLaplacianExt c lam).complexifyL2
            (isSelfAdjoint_tricrystalLaplacianExt_complexifyL2 c hc lam) 1) := by
  refine ⟨nonDiscreteSpectrum_tricrystalLaplacianExt c hc lam,
    fun hlam ↦ pointSpectrum_tricrystalLaplacianExt_eq_empty_of_nonneg c hc hlam, fun hlam ↦ ?_⟩
  obtain ⟨_, hpt, hspec, hker, hmorse⟩ :=
    pointSpectrum_and_morseIndex_tricrystalLaplacianExt_of_neg c hc hlam
  exact ⟨hpt, hker, hspec, hmorse⟩

/-- Unconditional non-degenerate witness for `Proposition \ref{T}` with distinct velocities
`c = ![1, 2, 3]`, exhibiting `lam = 1 ≥ 0` (`σ_p = ∅`, `σ = [0, ∞)`), `lam = -6 < 0` (simple
negative eigenvalue `-1`, `σ_p = {-1}`, `σ = {-1} ∪ [0, ∞)`, Morse index `1`), and the uncoupled
Neumann extension `T_∞` (`σ = [0, ∞)`). -/
theorem proposition_T_nonempty_witness :
    let c : Fin 3 → ℝ := ![1, 2, 3]
    (tricrystalLaplacianExt c 1).complexifyL2.pointSpectrum = ∅ ∧
      (tricrystalLaplacianExt c 1).complexifyL2.spectrum = Complex.ofReal '' Ici (0 : ℝ) ∧
      (tricrystalLaplacianExt c (-6)).complexifyL2.pointSpectrum = {(-1 : ℂ)} ∧
      Module.finrank ℂ (LinearMap.ker
        ((tricrystalLaplacianExt c (-6)).complexifyL2.smulSub (-1 : ℂ))) = 1 ∧
      (tricrystalLaplacianExt c (-6)).complexifyL2.spectrum =
        {(-1 : ℂ)} ∪ Complex.ofReal '' Ici (0 : ℝ) ∧
      (∃ hSA : IsSelfAdjoint (tricrystalLaplacianExt c (-6)).complexifyL2,
        HasMorseIndex (tricrystalLaplacianExt c (-6)).complexifyL2 hSA 1) ∧
      (tricrystalLaplacianNeumann c).complexifyL2.spectrum = Complex.ofReal '' Ici (0 : ℝ) := by
  intro c
  have hc0 : c 0 = 1 := rfl
  have hc1 : c 1 = 2 := rfl
  have hc2 : c 2 = 3 := rfl
  have hc : ∀ j : Fin 3, c j ≠ 0 := fun j ↦ by
    fin_cases j <;> dsimp [c] <;> norm_num
  have hsum : ∑ j : Fin 3, |c j| = 6 := by
    rw [Fin.sum_univ_three, hc0, hc1, hc2, abs_of_pos zero_lt_one, abs_of_pos two_pos,
      abs_of_pos three_pos]
    norm_num
  have hr₀ : (((-((∑ j : Fin 3, |c j|) / (-6 : ℝ)) ^ 2 : ℝ) : ℂ)) = (-1 : ℂ) := by
    rw [hsum]
    have hval : (-((6 : ℝ) / (-6 : ℝ)) ^ 2 : ℝ) = -1 := by norm_num
    rw [hval, Complex.ofReal_neg, Complex.ofReal_one]
  have hpos := pointSpectrum_tricrystalLaplacianExt_eq_empty_of_pos c hc zero_lt_one
  have hneg := pointSpectrum_and_morseIndex_tricrystalLaplacianExt_of_neg c hc
    (by norm_num : (-6 : ℝ) < 0)
  dsimp only at hr₀ hneg
  rw [hr₀] at hneg
  exact ⟨hpos.1, hpos.2, hneg.2.1, hneg.2.2.2.1, hneg.2.2.1,
    ⟨isSelfAdjoint_tricrystalLaplacianExt_complexifyL2 c hc (-6), hneg.2.2.2.2⟩,
    spectrum_tricrystalLaplacianNeumann c hc⟩

end Papers.arxiv_2104_09911

end
