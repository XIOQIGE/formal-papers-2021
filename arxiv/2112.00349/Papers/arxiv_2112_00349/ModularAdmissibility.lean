module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Ciesielski, Grzegorz Lewicki,
   "Admissibility of Frechet spaces", arXiv:2112.00349, https://arxiv.org/abs/2112.00349.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.OrliczSpace
public import Papers.arxiv_2112_00349.ModularSpacesNorms
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Modular F-Admissibility, Musielak-Orlicz Spaces, and Section 4 Errata

This module completes the formalization of Section 4 ("Applications to modular spaces") of Maciej
Ciesielski and Grzegorz Lewicki, *"Admissibility of Frechet spaces"* (`arXiv:2112.00349v1`), in
standard Lean axioms.

We prove Theorem 4.7 (`\label{final}`): any family of semimodulars on `T →ₘ[μ] W` (and any
single semimodular) satisfying the modular admissibility requirements of Definition 3.2 produces
an `IsFAdmissible 𝕜 μ W` space (`modularSubmodule ρ`) for all generated $F$-norms (`generatedFNorm`,
`generatedFNormTwo`) and generated $s$-norms (`generatedSNorm`, `generatedSNormTwo`).

We then instantiate Remark 4.8 (`\label{examples}`) on concrete $s$-convex and non-$\Delta_2$
Orlicz/Musielak–Orlicz spaces (including power functions `t ↦ t^p` for `0 < p ≤ 1` and the
non-$\Delta_2$ exponential Orlicz sequence space `φ(t) = exp t - 1` on `(ℕ, Measure.count)`),
and conclude with explicit counterexamples witnessing the two Section 4 source discrepancies.

## Main declarations

* `Papers.«arxiv-2112.00349».IsModularAdmissible`: modular admissibility conditions matching
  Definition 3.2 for a semimodular `ρ : Semimodular 𝕜 (T →ₘ[μ] W)`.
* `Papers.«arxiv-2112.00349».tendsto_generatedFNormVal_zero_iff`,
  `Papers.«arxiv-2112.00349».tendsto_generatedSNormVal_zero_iff`: characterizations of sequential
  convergence to zero for generated $F$-norms and $s$-norms.
* `Papers.«arxiv-2112.00349».isFAdmissible_generatedFNorm`,
  `Papers.«arxiv-2112.00349».isFAdmissible_generatedFNormTwo`,
  `Papers.«arxiv-2112.00349».isFAdmissible_generatedSNorm`,
  `Papers.«arxiv-2112.00349».isFAdmissible_generatedSNormTwo`: Theorem 4.7 (`\label{final}`).
* `Papers.«arxiv-2112.00349».IsOrliczFunction`,
  `Papers.«arxiv-2112.00349».orliczSemimodular`,
  `Papers.«arxiv-2112.00349».orliczFiniteSubmodule`,
  `Papers.«arxiv-2112.00349».isModularAdmissible_orlicz`,
  `Papers.«arxiv-2112.00349».orliczPow`,
  `Papers.«arxiv-2112.00349».expOrlicz`,
  `Papers.«arxiv-2112.00349».isModularAdmissible_orliczPow_seq`,
  `Papers.«arxiv-2112.00349».isModularAdmissible_expOrlicz_seq`,
  `Papers.«arxiv-2112.00349».expOrlicz_fails_delta2`: Remark 4.8 concrete instantiations.
* `Papers.«arxiv-2112.00349».jumpSemimodular_not_tendsto_zero_on_finiteRay`,
  `Papers.«arxiv-2112.00349».literalReciprocalSConvex_collapses`: explicit counterexamples
  witnessing the two Section 4 source discrepancies.

## Source correspondence

* Section 4, Theorem 4.7 (`\label{final}`, lines 871–886) -> `IsModularAdmissible`,
  `isFAdmissible_generatedFNorm`, `isFAdmissible_generatedFNormTwo`,
  `isFAdmissible_generatedSNorm`, `isFAdmissible_generatedSNormTwo`
* Section 4, Remark 4.8 (`\label{examples}`, lines 887–892) -> `IsOrliczFunction`,
  `orliczSemimodular`, `isModularAdmissible_orliczPow_seq`,
  `isModularAdmissible_expOrlicz_seq`, `expOrlicz_fails_delta2`

## Formalization notes

See `Papers/arxiv-2112.00349/ModularSpaces.lean` and `README.md#formalization-notes` for
the full descriptions of the two Section 4 errata, witnessed here by
`jumpSemimodular_not_tendsto_zero_on_finiteRay` and `literalReciprocalSConvex_collapses`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2112_00349

/-! ### Theorem 4.7: F-Admissibility of Generated F-Norm and s-Norm Modular Spaces -/

/-- Modular admissibility conditions for a semimodular `ρ` on `T →ₘ[μ] W`:
1. `simple_le`: `simpleFiniteSupport 𝕜 μ W ≤ modularSubmodule ρ`;
2. `solid`: if `‖f t‖ ≤ ‖g t‖` a.e. and `g ∈ modularSubmodule ρ`, then `f ∈ modularSubmodule ρ`
   and `ρ (u⁻¹ • f) ≤ ρ (u⁻¹ • g)` for every `u > 0`;
3. `tendsto_indicator_of_norm`: if `‖w n‖ → 0` and `μ A < ∞`, then `ρ (u⁻¹ • (w n · χ_A)) → 0`
   for every `u > 0`;
4. `tendsto_indicator_iff_measure`: for `w ≠ 0` and `μ (A n) < ∞`,
   `∀ u > 0, ρ (u⁻¹ • (w · χ_{A n})) → 0` iff `μ (A n) → 0`;
5. `tendsto_of_ae_tendsto`: if `f_n → f` a.e. and `‖f_n t‖ ≤ ‖f t‖` a.e. in
   `modularSubmodule ρ`, then `ρ (u⁻¹ • (f_n - f)) → 0` for every `u > 0`. -/
structure IsModularAdmissible (𝕜 : Type*) [RCLike 𝕜] {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (ρ : Semimodular 𝕜 (T →ₘ[μ] W)) : Prop where
  /-- Containment of finite-support simple functions. -/
  simple_le : simpleFiniteSupport 𝕜 μ W ≤ modularSubmodule ρ
  /-- Solidity and raywise monotonicity under `a.e.` pointwise norm domination. -/
  solid : ∀ {f : T →ₘ[μ] W} {g : modularSubmodule ρ},
    (∀ᵐ t ∂μ, ‖f t‖ ≤ ‖(g : T →ₘ[μ] W) t‖) →
    f ∈ modularSubmodule ρ ∧ ∀ u : ℝ, 0 < u → ρ (((u : 𝕜)⁻¹) • f) ≤ ρ (((u : 𝕜)⁻¹) • g.1)
  /-- Norm convergence to zero in `W` implies modular convergence of indicators. -/
  tendsto_indicator_of_norm : ∀ {A : Set T} (hA : MeasurableSet A) (_hμA : μ A < ⊤)
    (w : ℕ → W), Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 0) →
    ∀ u : ℝ, 0 < u →
      Tendsto (fun n ↦ ρ (((u : 𝕜)⁻¹) • aeIndicator μ A hA (w n))) atTop (𝓝 0)
  /-- Characterization of `μ(A n) → 0` via nonzero constant indicators. -/
  tendsto_indicator_iff_measure : ∀ (A : ℕ → Set T) (hA : ∀ n, MeasurableSet (A n))
    (_hμA : ∀ n, μ (A n) < ⊤) {w : W}, w ≠ 0 →
    ((∀ u : ℝ, 0 < u →
      Tendsto (fun n ↦ ρ (((u : 𝕜)⁻¹) • aeIndicator μ (A n) (hA n) w)) atTop (𝓝 0)) ↔
      Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0))
  /-- Dominated `a.e.` convergence implies modular convergence of differences. -/
  tendsto_of_ae_tendsto : ∀ (f : modularSubmodule ρ) (fn : ℕ → modularSubmodule ρ),
    (∀ᵐ t ∂μ, Tendsto (fun n ↦ (fn n : T →ₘ[μ] W) t) atTop (𝓝 ((f : T →ₘ[μ] W) t))) →
    (∀ n, ∀ᵐ t ∂μ, ‖(fn n : T →ₘ[μ] W) t‖ ≤ ‖(f : T →ₘ[μ] W) t‖) →
    ∀ u : ℝ, 0 < u → Tendsto (fun n ↦ ρ (((u : 𝕜)⁻¹) • (fn n - f).1)) atTop (𝓝 0)

/-- Characterization of convergence to zero in `generatedSNormVal` when `0 < s`. -/
theorem tendsto_generatedSNormVal_zero_iff {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] {m : ℕ} [NeZero m] {s : ℝ} (hs0 : 0 < s) (ρ : Fin m → Semimodular 𝕜 X)
    (hρ : ∀ i, IsSConvexSemimodular s (ρ i))
    {f : (Fin (m + 1) → ℝ) → ℝ} (hf : IsCoordMonotoneConvex f)
    {z : ℕ → X} (hz : ∀ n, z n ∈ modularSubmodule (Semimodular.sup ρ)) :
    Tendsto (fun n ↦ generatedSNormVal s ρ f (z n)) atTop (𝓝 0) ↔
      ∀ u : ℝ, 0 < u → ∀ i : Fin m, Tendsto (fun n ↦ ρ i (((u : 𝕜)⁻¹) • z n)) atTop (𝓝 0) := by
  constructor
  · intro h_tend u hu i
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact Eventually.of_forall fun _ ↦ le_top
    · set δ : ℝ := min 1 (ε.toReal)
      have hδ : 0 < δ := lt_min zero_lt_one (ENNReal.toReal_pos hε.ne' hε_top)
      let k₀ : ℝ := u ^ s
      have hk₀ : 0 < k₀ := Real.rpow_pos_of_pos hu s
      have hk₀_inv : (k₀ ^ s⁻¹ : ℝ) = u := Real.rpow_rpow_inv hu.le hs0.ne'
      let e₁ : Fin (m + 1) → ℝ := Fin.cons 1 fun _ ↦ 0
      have he₁_pos : 0 < f e₁ :=
        hf.pos_of_ne_zero (fun h0 ↦ one_ne_zero (congrArg (fun v ↦ v 0) h0))
      have he₁_le : ∀ k : ℝ, ∀ y : X,
          f e₁ ≤ f (Fin.cons 1 fun j ↦ (ρ j (((k ^ s⁻¹ : ℝ) : 𝕜)⁻¹ • y)).toReal) :=
        fun k y ↦ hf.mono_one e₁ _ rfl rfl
          (fun j ↦ by
            cases j using Fin.cases with | zero => exact zero_le_one | succ _ => exact le_rfl)
          (fun j ↦ by cases j using Fin.cases <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      let w₀ : Fin (m + 1) → ℝ := Pi.single i.succ δ
      have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hδ.ne' (by
        simpa [w₀] using congrArg (fun v ↦ v i.succ) h0)
      have hw₀_pos : 0 < f w₀ := hf.pos_of_ne_zero hw₀_ne
      obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1
        ((hf.continuous.continuousAt (x := w₀)) (Ioi_mem_nhds (half_lt_self hw₀_pos)))
      let k₁ : ℝ := min k₀ (k₀ * η / 2)
      have hk₁ : 0 < k₁ := lt_min hk₀ (div_pos (mul_pos hk₀ hη) two_pos)
      let c : ℝ := min (k₁ * f e₁) (k₀ * (f w₀ / 2))
      have hc : 0 < c := lt_min (mul_pos hk₁ he₁_pos) (mul_pos hk₀ (half_pos hw₀_pos))
      filter_upwards [h_tend (Iio_mem_nhds hc)] with n hn
      by_contra! hgt
      have hδ_le : ENNReal.ofReal δ ≤ ρ i (((u : 𝕜)⁻¹) • z n) :=
        (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans
          ((ENNReal.ofReal_toReal_eq_iff.2 hε_top).symm ▸ hgt.le)
      obtain ⟨k_adm, hk_adm, hfin_adm⟩ := exists_sNorm_adm_scale hs0 ρ (hz n)
      have hSn_ne : {r : ℝ | ∃ k : ℝ, 0 < k ∧ (∀ j, ρ j (((k ^ s⁻¹ : ℝ) : 𝕜)⁻¹ • z n) < ⊤) ∧
          r = k * f (Fin.cons 1 fun j ↦
            (ρ j (((k ^ s⁻¹ : ℝ) : 𝕜)⁻¹ • z n)).toReal)}.Nonempty :=
        ⟨_, k_adm, hk_adm, hfin_adm, rfl⟩
      have hc_le : c ≤ generatedSNormVal s ρ f (z n) := by
        refine le_csInf hSn_ne ?_
        rintro r ⟨k, hk, hfin_k, rfl⟩
        rcases le_or_gt k₁ k with hk_ge | hk_lt
        · exact (min_le_left _ _).trans
            (mul_le_mul hk_ge (he₁_le k (z n)) (hf.nonneg _) hk.le)
        · have hkk₀ : k ≤ k₀ := hk_lt.le.trans (min_le_left _ _)
          have h_scale_le : (k / k₀) ^ s⁻¹ ≤ 1 :=
            Real.rpow_le_one (div_nonneg hk.le hk₀.le) ((div_le_one hk₀).2 hkk₀) (inv_pos.2 hs0).le
          have h_smul_eq : (((k / k₀) ^ s⁻¹ : ℝ) : 𝕜) • (((k ^ s⁻¹ : ℝ) : 𝕜)⁻¹ • z n) =
              ((u : 𝕜)⁻¹ • z n) := by
            have hreal : (k / k₀) ^ s⁻¹ * (k ^ s⁻¹)⁻¹ = u⁻¹ := by
              rw [Real.div_rpow hk.le hk₀.le, hk₀_inv, div_mul_eq_mul_div,
                mul_inv_cancel₀ (Real.rpow_pos_of_pos hk s⁻¹).ne', one_div]
            rw [smul_smul, ← map_inv₀, ← map_mul, hreal, map_inv₀]
          have h_sconv := (hρ i).smul_le hs0 (Real.rpow_nonneg (div_nonneg hk.le hk₀.le) s⁻¹)
            h_scale_le (((k ^ s⁻¹ : ℝ) : 𝕜)⁻¹ • z n)
          rw [h_smul_eq, Real.rpow_inv_rpow (div_nonneg hk.le hk₀.le) hs0.ne'] at h_sconv
          have hδ_le' : δ ≤ (k / k₀) * (ρ i (((k ^ s⁻¹ : ℝ) : 𝕜)⁻¹ • z n)).toReal := by
            have h_toReal := ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin_k i).ne) (hδ_le.trans h_sconv)
            rwa [ENNReal.toReal_ofReal hδ.le, ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (div_nonneg hk.le hk₀.le)] at h_toReal
          have h_kδ_le : (k₀ / k) * δ ≤ (ρ i (((k ^ s⁻¹ : ℝ) : 𝕜)⁻¹ • z n)).toReal := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hk]
            have := mul_le_mul_of_nonneg_left hδ_le' hk₀.le
            rw [← mul_assoc, mul_div_cancel₀ _ hk₀.ne'] at this
            simpa [mul_comm] using this
          let u_low : Fin (m + 1) → ℝ := Fin.cons 1 (Pi.single i ((k₀ / k) * δ))
          have h_mono_u : f u_low ≤
              f (Fin.cons 1 fun j ↦ (ρ j (((k ^ s⁻¹ : ℝ) : 𝕜)⁻¹ • z n)).toReal) := by
            refine hf.mono_one u_low _ rfl rfl (fun j ↦ ?_) (fun j ↦ ?_)
            · cases j using Fin.cases with
              | zero => exact zero_le_one
              | succ j =>
                dsimp [u_low]
                rw [Fin.cons_succ, Pi.single_apply]
                split_ifs <;> positivity
            · cases j using Fin.cases with
              | zero => exact le_rfl
              | succ j =>
                dsimp [u_low]
                rw [Fin.cons_succ, Fin.cons_succ, Pi.single_apply]
                split_ifs with hj
                · subst hj; exact h_kδ_le
                · exact ENNReal.toReal_nonneg
          let y : Fin (m + 1) → ℝ := (k / k₀) • u_low
          have hy_eq : y = Fin.cons (k / k₀) (Pi.single i δ) := by
            ext j
            cases j using Fin.cases with
            | zero => simp [y, u_low]
            | succ j =>
              dsimp [y, u_low]
              change (k / k₀) * (Pi.single i ((k₀ / k) * δ) : Fin m → ℝ) j =
                (Pi.single i δ : Fin m → ℝ) j
              rw [Pi.single_apply, Pi.single_apply]
              split_ifs
              · field_simp [hk.ne', hk₀.ne']
              · simp
          have hy_dist : dist y w₀ < η := by
            rw [hy_eq, dist_pi_lt_iff hη]
            intro j
            cases j using Fin.cases with
            | zero =>
              have hw0 : w₀ 0 = 0 := by simp [w₀, Fin.succ_ne_zero]
              rw [Fin.cons_zero, hw0, Real.dist_eq, sub_zero, abs_of_pos (div_pos hk hk₀)]
              have hk_lt_half : k < k₀ * η / 2 := hk_lt.trans_le (min_le_right _ _)
              rw [div_lt_iff₀ hk₀]
              linarith
            | succ j =>
              have hwj : w₀ j.succ = (Pi.single i δ : Fin m → ℝ) j := by
                dsimp [w₀]
                rw [Pi.single_apply, Pi.single_apply]
                by_cases hj : j = i
                · subst hj; simp
                · have hjs : j.succ ≠ i.succ := fun h ↦ hj (Fin.succ_inj.1 h)
                  simp [hj, hjs]
              rw [Fin.cons_succ, hwj, dist_self]
              exact hη
          have hfy : f w₀ / 2 < f y := hball (Metric.mem_ball.2 hy_dist)
          have hy_conv : f y ≤ (k / k₀) * f u_low := by
            have hcomb : (k / k₀) • u_low + (1 - k / k₀) • (0 : Fin (m + 1) → ℝ) = y := by
              simp [y]
            rw [← hcomb]
            simpa [hf.map_zero] using hf.convex.2 (Set.mem_univ u_low) (Set.mem_univ 0)
              (div_nonneg hk.le hk₀.le) (sub_nonneg.2 ((div_le_one hk₀).2 hkk₀))
              (add_sub_cancel (k / k₀) 1)
          have h_lower : k₀ * (f w₀ / 2) ≤ k * f u_low := by
            have hmul := mul_le_mul_of_nonneg_left (hfy.le.trans hy_conv) hk₀.le
            rwa [← mul_assoc, mul_div_cancel₀ _ hk₀.ne'] at hmul
          exact (min_le_right _ _).trans
            (h_lower.trans (mul_le_mul_of_nonneg_left h_mono_u hk.le))
      exact not_lt_of_ge hc_le hn
  · intro h_coord
    rw [Metric.tendsto_atTop]
    intro ε hε
    let c₀ : ℝ := f (Fin.cons 1 fun _ ↦ 0)
    have hc₀ : 0 < c₀ :=
      hf.pos_of_ne_zero (fun h0 ↦ one_ne_zero (congrArg (fun v ↦ v 0) h0))
    let k : ℝ := ε / (2 * (c₀ + 1))
    have hk : 0 < k := div_pos hε (by positivity)
    let u : ℝ := k ^ s⁻¹
    have hu : 0 < u := Real.rpow_pos_of_pos hk s⁻¹
    have hk_c₀ : k * c₀ < ε / 2 := by
      dsimp [k]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (c₀ + 1)) two_pos]
      nlinarith [hε, hc₀]
    have hcont := hf.continuous.continuousAt (x := Fin.cons 1 fun _ : Fin m ↦ 0)
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1
      (hcont (Iio_mem_nhds (lt_add_of_pos_right c₀ (div_pos (half_pos hε) hk))))
    have hfin_coord : ∀ᶠ n in atTop,
        ∀ i : Fin m, ρ i (((u : 𝕜)⁻¹) • z n) < ENNReal.ofReal (min 1 η) := by
      rw [eventually_all]
      intro i
      exact (h_coord u hu i) (Iio_mem_nhds (ENNReal.ofReal_pos.2 (lt_min zero_lt_one hη)))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hfin_coord
    refine ⟨N, fun n hn ↦ ?_⟩
    have hfin_n : ∀ i, ρ i (((k ^ s⁻¹ : ℝ) : 𝕜)⁻¹ • z n) < ⊤ := fun i ↦
      (hN n hn i).trans ENNReal.ofReal_lt_top
    have h_dist : dist (Fin.cons 1 (fun i ↦ (ρ i (((k ^ s⁻¹ : ℝ) : 𝕜)⁻¹ • z n)).toReal) :
          Fin (m + 1) → ℝ)
        (Fin.cons 1 (fun _ : Fin m ↦ (0 : ℝ))) < η := by
      rw [dist_pi_lt_iff hη]
      intro j
      cases j using Fin.cases with
      | zero => simpa using hη
      | succ i =>
        have hlt_real : (ρ i (((u : 𝕜)⁻¹) • z n)).toReal < min 1 η :=
          (ENNReal.lt_ofReal_iff_toReal_lt (hfin_n i).ne).1 (hN n hn i)
        have hlt_η : (ρ i (((u : 𝕜)⁻¹) • z n)).toReal < η := hlt_real.trans_le (min_le_right _ _)
        simpa [u, Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hlt_η
    have hf_lt : f (Fin.cons 1 fun i ↦ (ρ i (((k ^ s⁻¹ : ℝ) : 𝕜)⁻¹ • z n)).toReal) <
        c₀ + ε / 2 / k :=
      hball (Metric.mem_ball.2 h_dist)
    have h_val_lt : generatedSNormVal s ρ f (z n) < ε := by
      refine (generatedSNormVal_le_of_lt_top s ρ hf hk hfin_n).trans_lt ?_
      have hmul : k * f (Fin.cons 1 fun i ↦ (ρ i (((k ^ s⁻¹ : ℝ) : 𝕜)⁻¹ • z n)).toReal) <
          k * (c₀ + ε / 2 / k) :=
        mul_lt_mul_of_pos_left hf_lt hk
      have h_eq : k * (c₀ + ε / 2 / k) = k * c₀ + ε / 2 := by
        rw [mul_add, mul_div_cancel₀ _ hk.ne']
      linarith
    simpa [Real.dist_eq, abs_of_nonneg (generatedSNormVal_nonneg s ρ hf (z n))] using h_val_lt

/-- Monotonicity of `generatedFNormVal` under coordinatewise domination of semimodulars along
every ray (used to prove `IsFAdmissible.solid`). -/
private lemma generatedFNormVal_le_of_forall_le {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] {m : ℕ} [NeZero m] (ρ : Fin m → Semimodular 𝕜 X)
    (f : FNorm ℝ (Fin (m + 1) → ℝ)) (hf : IsCoordMonotoneFNorm f) {x : X}
    {y : X} (hy : y ∈ modularSubmodule (Semimodular.sup ρ))
    (hle : ∀ (i : Fin m) (u : ℝ), 0 < u → ρ i (((u : 𝕜)⁻¹) • x) ≤ ρ i (((u : 𝕜)⁻¹) • y)) :
    generatedFNormVal ρ f x ≤ generatedFNormVal ρ f y := by
  refine le_csInf ?_ ?_
  · obtain ⟨t, ht, htx⟩ := modularSubmodule_subset_finiteRaySet _ hy
    refine ⟨_, t⁻¹, inv_pos.2 ht, fun i ↦ ?_, rfl⟩
    rw [← map_inv₀, inv_inv]
    exact (Semimodular.le_sup ρ i _).trans_lt htx
  · rintro _ ⟨k, hk, hfin_y, rfl⟩
    have hfin_x : ∀ i, ρ i (((k : 𝕜)⁻¹) • x) < ⊤ :=
      fun i ↦ (hle i k hk).trans_lt (hfin_y i)
    refine (generatedFNormVal_le_of_lt_top ρ f hk hfin_x).trans ?_
    refine hf _ _ (fun j ↦ ?_) (fun j ↦ ?_)
    · cases j using Fin.cases with
      | zero => exact hk.le
      | succ _ => exact ENNReal.toReal_nonneg
    · cases j using Fin.cases with
      | zero => exact le_rfl
      | succ i => exact ENNReal.toReal_mono (hfin_y i).ne (hle i k hk)

/-- Monotonicity of `generatedSNormVal` under coordinatewise domination of semimodulars along
every ray (used to prove `IsFAdmissible.solid`). -/
private lemma generatedSNormVal_le_of_forall_le {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] {m : ℕ} [NeZero m] {s : ℝ} (hs0 : 0 < s) (ρ : Fin m → Semimodular 𝕜 X)
    {f : (Fin (m + 1) → ℝ) → ℝ} (hf : IsCoordMonotoneConvex f) {x : X}
    {y : X} (hy : y ∈ modularSubmodule (Semimodular.sup ρ))
    (hle : ∀ (i : Fin m) (u : ℝ), 0 < u → ρ i (((u : 𝕜)⁻¹) • x) ≤ ρ i (((u : 𝕜)⁻¹) • y)) :
    generatedSNormVal s ρ f x ≤ generatedSNormVal s ρ f y := by
  refine le_csInf ?_ ?_
  · obtain ⟨k, hk, hfin⟩ := exists_sNorm_adm_scale hs0 ρ hy
    exact ⟨_, k, hk, hfin, rfl⟩
  · rintro _ ⟨k, hk, hfin_y, rfl⟩
    have hk_pow : 0 < k ^ s⁻¹ := Real.rpow_pos_of_pos hk s⁻¹
    have hfin_x : ∀ i, ρ i (((k ^ s⁻¹ : ℝ) : 𝕜)⁻¹ • x) < ⊤ :=
      fun i ↦ (hle i (k ^ s⁻¹) hk_pow).trans_lt (hfin_y i)
    refine (generatedSNormVal_le_of_lt_top s ρ hf hk hfin_x).trans ?_
    refine mul_le_mul_of_nonneg_left (hf.mono_one _ _ rfl rfl (fun j ↦ ?_) (fun j ↦ ?_)) hk.le
    · cases j using Fin.cases with
      | zero => exact zero_le_one
      | succ _ => exact ENNReal.toReal_nonneg
    · cases j using Fin.cases with
      | zero => exact le_rfl
      | succ i => exact ENNReal.toReal_mono (hfin_y i).ne (hle i (k ^ s⁻¹) hk_pow)

/-- Helper lifting `simpleFiniteSupport 𝕜 μ W` into `modularSubmodule (Semimodular.sup ρ)` when
each coordinate semimodular satisfies `IsModularAdmissible`. -/
private lemma simpleFiniteSupport_le_modularSubmodule_sup {𝕜 T W : Type*} [RCLike 𝕜]
    [MeasurableSpace T] {μ : Measure T} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {m : ℕ} [NeZero m] {ρ : Fin m → Semimodular 𝕜 (T →ₘ[μ] W)}
    (hρ : ∀ i, IsModularAdmissible 𝕜 μ W (ρ i)) :
    simpleFiniteSupport 𝕜 μ W ≤ modularSubmodule (Semimodular.sup ρ) := by
  rw [simpleFiniteSupport_def, Submodule.span_le]
  rintro g ⟨A, hA, hμA, w, rfl⟩
  rw [SetLike.mem_coe, mem_modularSubmodule_sup_iff]
  intro i
  exact (hρ i).simple_le (aeIndicator_mem_simpleFiniteSupport 𝕜 μ W hA hμA w)

/-- If every coordinate semimodular `ρ i` satisfies `IsModularAdmissible 𝕜 μ W (ρ i)`, then
`(modularSubmodule (Semimodular.sup ρ), generatedFNorm ρ f hf)` is $F$-admissible. -/
theorem isFAdmissible_generatedFNorm {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {m : ℕ} [NeZero m] (ρ : Fin m → Semimodular 𝕜 (T →ₘ[μ] W))
    (hρ : ∀ i, IsModularAdmissible 𝕜 μ W (ρ i))
    (f : FNorm ℝ (Fin (m + 1) → ℝ)) (hf : IsCoordMonotoneFNorm f) :
    IsFAdmissible 𝕜 μ W (modularSubmodule (Semimodular.sup ρ)) (generatedFNorm ρ f hf) where
  simple_le := simpleFiniteSupport_le_modularSubmodule_sup hρ
  solid {g₁ g₂} hle := by
    have hg₁ : g₁ ∈ modularSubmodule (Semimodular.sup ρ) := by
      rw [mem_modularSubmodule_sup_iff]
      intro i
      let g₂i : modularSubmodule (ρ i) := ⟨g₂.1, (mem_modularSubmodule_sup_iff ρ).1 g₂.2 i⟩
      exact ((hρ i).solid (g := g₂i) hle).1
    refine ⟨hg₁, ?_⟩
    change generatedFNormVal ρ f g₁ ≤ generatedFNormVal ρ f g₂.1
    refine generatedFNormVal_le_of_forall_le ρ f hf g₂.2 fun i u hu ↦ ?_
    let g₂i : modularSubmodule (ρ i) := ⟨g₂.1, (mem_modularSubmodule_sup_iff ρ).1 g₂.2 i⟩
    exact ((hρ i).solid (g := g₂i) hle).2 u hu
  tendsto_indicator_of_norm {A} hA hμA w hw := by
    change Tendsto (fun n ↦ generatedFNormVal ρ f (aeIndicator μ A hA (w n))) atTop (𝓝 0)
    have hmem : ∀ n, aeIndicator μ A hA (w n) ∈ modularSubmodule (Semimodular.sup ρ) :=
      fun n ↦ simpleFiniteSupport_le_modularSubmodule_sup hρ
        (aeIndicator_mem_simpleFiniteSupport 𝕜 μ W hA hμA (w n))
    rw [tendsto_generatedFNormVal_zero_iff ρ f hf hmem]
    intro u hu i
    exact (hρ i).tendsto_indicator_of_norm hA hμA w (by simpa using hw) u hu
  tendsto_indicator_iff_measure A hA hμA {w} hw := by
    let i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
    have hmem : ∀ n, aeIndicator μ (A n) (hA n) w ∈ modularSubmodule (Semimodular.sup ρ) :=
      fun n ↦ simpleFiniteSupport_le_modularSubmodule_sup hρ
        (aeIndicator_mem_simpleFiniteSupport 𝕜 μ W (hA n) (hμA n) w)
    constructor
    · intro h_tend
      have h_coord : ∀ u : ℝ, 0 < u → ∀ i : Fin m,
          Tendsto (fun n ↦ ρ i (((u : 𝕜)⁻¹) • aeIndicator μ (A n) (hA n) w)) atTop (𝓝 0) :=
        (tendsto_generatedFNormVal_zero_iff ρ f hf hmem).1 h_tend
      exact ((hρ i₀).tendsto_indicator_iff_measure A hA hμA hw).1 (fun u hu ↦ h_coord u hu i₀)
    · intro hμ_tend
      change Tendsto (fun n ↦ generatedFNormVal ρ f (aeIndicator μ (A n) (hA n) w)) atTop (𝓝 0)
      rw [tendsto_generatedFNormVal_zero_iff ρ f hf hmem]
      intro u hu i
      exact ((hρ i).tendsto_indicator_iff_measure A hA hμA hw).2 hμ_tend u hu
  tendsto_of_ae_tendsto g gn hae hdom := by
    change Tendsto (fun n ↦ generatedFNormVal ρ f (gn n - g).1) atTop (𝓝 0)
    rw [tendsto_generatedFNormVal_zero_iff ρ f hf (fun n ↦ (gn n - g).2)]
    intro u hu i
    let gi : modularSubmodule (ρ i) := ⟨g.1, (mem_modularSubmodule_sup_iff ρ).1 g.2 i⟩
    let gni : ℕ → modularSubmodule (ρ i) :=
      fun n ↦ ⟨(gn n).1, (mem_modularSubmodule_sup_iff ρ).1 (gn n).2 i⟩
    exact (hρ i).tendsto_of_ae_tendsto gi gni hae hdom u hu

/-- If a semimodular `ρ` satisfies `IsModularAdmissible 𝕜 μ W ρ`, then
`(modularSubmodule ρ, generatedFNormTwo ρ f hf)` is $F$-admissible. -/
theorem isFAdmissible_generatedFNormTwo {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (ρ : Semimodular 𝕜 (T →ₘ[μ] W)) (hρ : IsModularAdmissible 𝕜 μ W ρ)
    (f : FNorm ℝ (Fin 2 → ℝ)) (hf : IsCoordMonotoneFNorm f) :
    IsFAdmissible 𝕜 μ W (modularSubmodule ρ) (generatedFNormTwo ρ f hf) := by
  let ρ1 : Fin 1 → Semimodular 𝕜 (T →ₘ[μ] W) := fun _ ↦ ρ
  have hρ1 : ∀ i : Fin 1, IsModularAdmissible 𝕜 μ W (ρ1 i) := fun _ ↦ hρ
  have h_iso := isFAdmissible_generatedFNorm ρ1 hρ1 f hf
  refine
    { simple_le := hρ.simple_le
      solid := fun {g₁ g₂} hle ↦ by
        obtain ⟨hg₁, hnorm⟩ := hρ.solid hle
        refine ⟨hg₁, ?_⟩
        have hg₂_sup : g₂.1 ∈ modularSubmodule (Semimodular.sup ρ1) :=
          (mem_modularSubmodule_sup_iff ρ1).2 fun _ ↦ g₂.2
        exact generatedFNormVal_le_of_forall_le ρ1 f hf hg₂_sup fun _ u hu ↦ hnorm u hu
      tendsto_indicator_of_norm := h_iso.tendsto_indicator_of_norm
      tendsto_indicator_iff_measure := h_iso.tendsto_indicator_iff_measure
      tendsto_of_ae_tendsto := fun g gn hae hdom ↦ by
        change Tendsto (fun n ↦ generatedFNormVal ρ1 f (gn n - g).1) atTop (𝓝 0)
        rw [tendsto_generatedFNormVal_zero_iff ρ1 f hf
          (fun n ↦ (mem_modularSubmodule_sup_iff ρ1).2 fun _ ↦ (gn n - g).2)]
        intro u hu _
        exact hρ.tendsto_of_ae_tendsto g gn hae hdom u hu }

/-- For $s$-convex modular-admissible semimodulars `ρ i` (`0 < s`) and a coordinate-monotone
convex functional `f`, `(modularSubmodule (Semimodular.sup ρ),
(generatedSNorm s hs0 ρ hρ_cvx hf).toFNorm hs0)` is $F$-admissible. -/
theorem isFAdmissible_generatedSNorm {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {m : ℕ} [NeZero m] (s : ℝ) (hs0 : 0 < s) (ρ : Fin m → Semimodular 𝕜 (T →ₘ[μ] W))
    (hρ_cvx : ∀ i, IsSConvexSemimodular s (ρ i)) (hρ : ∀ i, IsModularAdmissible 𝕜 μ W (ρ i))
    {f : (Fin (m + 1) → ℝ) → ℝ} (hf : IsCoordMonotoneConvex f) :
    IsFAdmissible 𝕜 μ W (modularSubmodule (Semimodular.sup ρ))
      ((generatedSNorm s hs0 ρ hρ_cvx hf).toFNorm hs0) where
  simple_le := simpleFiniteSupport_le_modularSubmodule_sup hρ
  solid {g₁ g₂} hle := by
    have hg₁ : g₁ ∈ modularSubmodule (Semimodular.sup ρ) := by
      rw [mem_modularSubmodule_sup_iff]
      intro i
      let g₂i : modularSubmodule (ρ i) := ⟨g₂.1, (mem_modularSubmodule_sup_iff ρ).1 g₂.2 i⟩
      exact ((hρ i).solid (g := g₂i) hle).1
    refine ⟨hg₁, ?_⟩
    change generatedSNormVal s ρ f g₁ ≤ generatedSNormVal s ρ f g₂.1
    refine generatedSNormVal_le_of_forall_le hs0 ρ hf g₂.2 fun i u hu ↦ ?_
    let g₂i : modularSubmodule (ρ i) := ⟨g₂.1, (mem_modularSubmodule_sup_iff ρ).1 g₂.2 i⟩
    exact ((hρ i).solid (g := g₂i) hle).2 u hu
  tendsto_indicator_of_norm {A} hA hμA w hw := by
    change Tendsto (fun n ↦ generatedSNormVal s ρ f (aeIndicator μ A hA (w n))) atTop (𝓝 0)
    have hmem : ∀ n, aeIndicator μ A hA (w n) ∈ modularSubmodule (Semimodular.sup ρ) :=
      fun n ↦ simpleFiniteSupport_le_modularSubmodule_sup hρ
        (aeIndicator_mem_simpleFiniteSupport 𝕜 μ W hA hμA (w n))
    rw [tendsto_generatedSNormVal_zero_iff hs0 ρ hρ_cvx hf hmem]
    intro u hu i
    exact (hρ i).tendsto_indicator_of_norm hA hμA w (by simpa using hw) u hu
  tendsto_indicator_iff_measure A hA hμA {w} hw := by
    let i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
    have hmem : ∀ n, aeIndicator μ (A n) (hA n) w ∈ modularSubmodule (Semimodular.sup ρ) :=
      fun n ↦ simpleFiniteSupport_le_modularSubmodule_sup hρ
        (aeIndicator_mem_simpleFiniteSupport 𝕜 μ W (hA n) (hμA n) w)
    constructor
    · intro h_tend
      have h_coord : ∀ u : ℝ, 0 < u → ∀ i : Fin m,
          Tendsto (fun n ↦ ρ i (((u : 𝕜)⁻¹) • aeIndicator μ (A n) (hA n) w)) atTop (𝓝 0) :=
        (tendsto_generatedSNormVal_zero_iff hs0 ρ hρ_cvx hf hmem).1 h_tend
      exact ((hρ i₀).tendsto_indicator_iff_measure A hA hμA hw).1 (fun u hu ↦ h_coord u hu i₀)
    · intro hμ_tend
      change Tendsto (fun n ↦ generatedSNormVal s ρ f (aeIndicator μ (A n) (hA n) w)) atTop (𝓝 0)
      rw [tendsto_generatedSNormVal_zero_iff hs0 ρ hρ_cvx hf hmem]
      intro u hu i
      exact ((hρ i).tendsto_indicator_iff_measure A hA hμA hw).2 hμ_tend u hu
  tendsto_of_ae_tendsto g gn hae hdom := by
    change Tendsto (fun n ↦ generatedSNormVal s ρ f (gn n - g).1) atTop (𝓝 0)
    rw [tendsto_generatedSNormVal_zero_iff hs0 ρ hρ_cvx hf (fun n ↦ (gn n - g).2)]
    intro u hu i
    let gi : modularSubmodule (ρ i) := ⟨g.1, (mem_modularSubmodule_sup_iff ρ).1 g.2 i⟩
    let gni : ℕ → modularSubmodule (ρ i) :=
      fun n ↦ ⟨(gn n).1, (mem_modularSubmodule_sup_iff ρ).1 (gn n).2 i⟩
    exact (hρ i).tendsto_of_ae_tendsto gi gni hae hdom u hu

/-- For an $s$-convex modular-admissible semimodular `ρ` (`0 < s`) and a coordinate-monotone
convex functional `f : (Fin 2 → ℝ) → ℝ`, `(modularSubmodule ρ,
(generatedSNormTwo s hs0 ρ hρ_cvx hf).toFNorm hs0)` is $F$-admissible. -/
theorem isFAdmissible_generatedSNormTwo {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (s : ℝ) (hs0 : 0 < s) (ρ : Semimodular 𝕜 (T →ₘ[μ] W)) (hρ_cvx : IsSConvexSemimodular s ρ)
    (hρ : IsModularAdmissible 𝕜 μ W ρ) {f : (Fin 2 → ℝ) → ℝ} (hf : IsCoordMonotoneConvex f) :
    IsFAdmissible 𝕜 μ W (modularSubmodule ρ)
      ((generatedSNormTwo s hs0 ρ hρ_cvx hf).toFNorm hs0) := by
  let ρ1 : Fin 1 → Semimodular 𝕜 (T →ₘ[μ] W) := fun _ ↦ ρ
  have hρ1_cvx : ∀ i : Fin 1, IsSConvexSemimodular s (ρ1 i) := fun _ ↦ hρ_cvx
  have hρ1 : ∀ i : Fin 1, IsModularAdmissible 𝕜 μ W (ρ1 i) := fun _ ↦ hρ
  have h_iso := isFAdmissible_generatedSNorm s hs0 ρ1 hρ1_cvx hρ1 hf
  refine
    { simple_le := hρ.simple_le
      solid := fun {g₁ g₂} hle ↦ by
        obtain ⟨hg₁, hnorm⟩ := hρ.solid hle
        refine ⟨hg₁, ?_⟩
        have hg₂_sup : g₂.1 ∈ modularSubmodule (Semimodular.sup ρ1) :=
          (mem_modularSubmodule_sup_iff ρ1).2 fun _ ↦ g₂.2
        exact generatedSNormVal_le_of_forall_le hs0 ρ1 hf hg₂_sup fun _ u hu ↦ hnorm u hu
      tendsto_indicator_of_norm := h_iso.tendsto_indicator_of_norm
      tendsto_indicator_iff_measure := h_iso.tendsto_indicator_iff_measure
      tendsto_of_ae_tendsto := fun g gn hae hdom ↦ by
        change Tendsto (fun n ↦ generatedSNormVal s ρ1 f (gn n - g).1) atTop (𝓝 0)
        rw [tendsto_generatedSNormVal_zero_iff hs0 ρ1 hρ1_cvx hf
          (fun n ↦ (mem_modularSubmodule_sup_iff ρ1).2 fun _ ↦ (gn n - g).2)]
        intro u hu _
        exact hρ.tendsto_of_ae_tendsto g gn hae hdom u hu }

/-! ### Remark 4.8: Musielak-Orlicz & Non-Delta2 Exponential Orlicz Sequence Instantiations -/

/-- A function `φ : ℝ → ℝ` is a nondegenerate $s$-convex Orlicz function (`0 < s ≤ 1`) if
`φ 0 = 0`, `φ` is strictly positive on `(0, ∞)`, monotone and continuous on `[0, ∞)`, satisfies
general subconvexity `φ (a u + b v) ≤ φ u + φ v` whenever `a + b = 1`, and satisfies
$s$-convexity `φ (a u + b v) ≤ a ^ s φ u + b ^ s φ v` whenever `a ^ s + b ^ s = 1`. -/
structure IsOrliczFunction (s : ℝ) (φ : ℝ → ℝ) : Prop where
  /-- Nonnegativity on `[0, ∞)`. -/
  nonneg : ∀ t, 0 ≤ t → 0 ≤ φ t
  /-- Vanishing at zero. -/
  map_zero : φ 0 = 0
  /-- Strict positivity for `t > 0`. -/
  pos_of_pos : ∀ t, 0 < t → 0 < φ t
  /-- Monotonicity on `[0, ∞)`. -/
  mono : ∀ ⦃u v⦄, 0 ≤ u → u ≤ v → φ u ≤ φ v
  /-- Continuity on `[0, ∞)`. -/
  continuousOn : ContinuousOn φ (Ici 0)
  /-- Subconvexity on convex combinations (`a + b = 1`). -/
  subconvex : ∀ ⦃a b u v : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 → 0 ≤ u → 0 ≤ v →
    φ (a * u + b * v) ≤ φ u + φ v
  /-- $s$-convexity on `[0, ∞)` (`a ^ s + b ^ s = 1`). -/
  sconvex : ∀ ⦃a b u v : ℝ⦄, 0 ≤ a → 0 ≤ b → a ^ s + b ^ s = 1 → 0 ≤ u → 0 ≤ v →
    φ (a * u + b * v) ≤ a ^ s * φ u + b ^ s * φ v

private lemma IsOrliczFunction.measurable_ennreal_comp {s : ℝ} {φ : ℝ → ℝ}
    (hφ : IsOrliczFunction s φ) :
    Measurable (fun r : ℝ ↦ ENNReal.ofReal (φ (max r 0))) := by
  refine Measurable.ennreal_ofReal ?_
  have hcont : Continuous (fun r : ℝ ↦ φ (max r 0)) :=
    hφ.continuousOn.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r 0
  exact hcont.measurable

private lemma IsOrliczFunction.aemeasurable_aeFun {T W : Type*} [MeasurableSpace T]
    (μ : Measure T) [NormedAddCommGroup W] {s : ℝ} {φ : ℝ → ℝ} (hφ : IsOrliczFunction s φ)
    (f : T →ₘ[μ] W) :
    AEMeasurable (fun t ↦ ENNReal.ofReal (φ ‖f t‖)) μ := by
  have hEq : (fun t ↦ ENNReal.ofReal (φ ‖f t‖)) =
      fun t ↦ ENNReal.ofReal (φ (max ‖f t‖ 0)) := by
    ext t; rw [max_eq_left (norm_nonneg (f t))]
  rw [hEq]
  exact hφ.measurable_ennreal_comp.comp_aemeasurable f.aestronglyMeasurable.norm.aemeasurable

/-- Orlicz semimodular `ρ_φ(f) = ∫⁻ t, ENNReal.ofReal (φ ‖f t‖) ∂μ` on `T →ₘ[μ] W`
associated to an $s$-convex Orlicz function `φ`. -/
noncomputable def orliczSemimodular (𝕜 : Type*) [RCLike 𝕜] {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {s : ℝ} (φ : ℝ → ℝ) (hφ : IsOrliczFunction s φ) :
    Semimodular 𝕜 (T →ₘ[μ] W) where
  toFun f := ∫⁻ t, ENNReal.ofReal (φ ‖f t‖) ∂μ
  map_zero' := by
    have h0 : ∀ᵐ t ∂μ, ENNReal.ofReal (φ ‖((0 : T →ₘ[μ] W) : T → W) t‖) = 0 := by
      filter_upwards [AEEqFun.coeFn_zero (α := T) (β := W) (μ := μ)] with t ht
      simp [ht, hφ.map_zero]
    rw [lintegral_congr_ae h0, lintegral_zero]
  eq_zero_of_forall_smul' f hf := by
    have h1 := hf 1 (by norm_num)
    have hsm : ((1 : ℝ) : 𝕜) • f = f := by simp
    rw [hsm, lintegral_eq_zero_iff' (hφ.aemeasurable_aeFun μ f)] at h1
    apply AEEqFun.ext
    filter_upwards [h1, AEEqFun.coeFn_zero (α := T) (β := W) (μ := μ)] with t ht h0
    rw [Pi.zero_apply] at h0
    rw [h0]
    rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at ht
    by_contra hne
    exact not_lt_of_ge ht (hφ.pos_of_pos _ (norm_pos_iff.2 hne))
  map_smul_of_norm_eq_one' d f hd := by
    refine lintegral_congr_ae ?_
    filter_upwards [AEEqFun.coeFn_smul d f] with t ht
    simp [ht, norm_smul, hd]
  convex_le' {a b} f g ha hb hab := by
    have h_ae : ∀ᵐ t ∂μ, ENNReal.ofReal (φ ‖((a : 𝕜) • f + (b : 𝕜) • g) t‖) ≤
        ENNReal.ofReal (φ ‖f t‖) + ENNReal.ofReal (φ ‖g t‖) := by
      filter_upwards [AEEqFun.coeFn_add ((a : 𝕜) • f) ((b : 𝕜) • g),
        AEEqFun.coeFn_smul (a : 𝕜) f, AEEqFun.coeFn_smul (b : 𝕜) g] with t hadd hfa hgb
      have h_norm : ‖((a : 𝕜) • f + (b : 𝕜) • g) t‖ ≤ a * ‖f t‖ + b * ‖g t‖ := by
        rw [hadd, Pi.add_apply, hfa, hgb, Pi.smul_apply, Pi.smul_apply]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
          abs_of_nonneg ha, abs_of_nonneg hb]
      have h_phi : φ ‖((a : 𝕜) • f + (b : 𝕜) • g) t‖ ≤ φ ‖f t‖ + φ ‖g t‖ :=
        (hφ.mono (norm_nonneg _) h_norm).trans
          (hφ.subconvex ha hb hab (norm_nonneg _) (norm_nonneg _))
      refine (ENNReal.ofReal_le_ofReal h_phi).trans ?_
      rw [ENNReal.ofReal_add (hφ.nonneg _ (norm_nonneg _)) (hφ.nonneg _ (norm_nonneg _))]
    calc
      ∫⁻ t, ENNReal.ofReal (φ ‖((a : 𝕜) • f + (b : 𝕜) • g) t‖) ∂μ
        ≤ ∫⁻ t, (ENNReal.ofReal (φ ‖f t‖) + ENNReal.ofReal (φ ‖g t‖)) ∂μ :=
          lintegral_mono_ae h_ae
      _ = ∫⁻ t, ENNReal.ofReal (φ ‖f t‖) ∂μ + ∫⁻ t, ENNReal.ofReal (φ ‖g t‖) ∂μ :=
          lintegral_add_left' (hφ.aemeasurable_aeFun μ f) _

/-- Definitional unfolding of `orliczSemimodular`. -/
theorem orliczSemimodular_def (𝕜 : Type*) [RCLike 𝕜] {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {s : ℝ} (φ : ℝ → ℝ) (hφ : IsOrliczFunction s φ) :
    (orliczSemimodular 𝕜 μ W φ hφ : (T →ₘ[μ] W) → ℝ≥0∞) =
      fun f ↦ ∫⁻ t, ENNReal.ofReal (φ ‖f t‖) ∂μ :=
  rfl

/-- Pointwise evaluation of `orliczSemimodular`. -/
@[simp, grind =]
theorem orliczSemimodular_apply (𝕜 : Type*) [RCLike 𝕜] {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {s : ℝ} (φ : ℝ → ℝ) (hφ : IsOrliczFunction s φ) (f : T →ₘ[μ] W) :
    orliczSemimodular 𝕜 μ W φ hφ f = ∫⁻ t, ENNReal.ofReal (φ ‖f t‖) ∂μ :=
  rfl

/-- `orliczSemimodular` is $s$-convex whenever `φ` is an $s$-convex Orlicz function. -/
theorem isSConvexSemimodular_orlicz (𝕜 : Type*) [RCLike 𝕜] {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {s : ℝ} (φ : ℝ → ℝ) (hφ : IsOrliczFunction s φ) :
    IsSConvexSemimodular s (orliczSemimodular 𝕜 μ W φ hφ) := by
  intro a b f g ha hb hab
  have h_ae : ∀ᵐ t ∂μ, ENNReal.ofReal (φ ‖((a : 𝕜) • f + (b : 𝕜) • g) t‖) ≤
      ENNReal.ofReal (a ^ s) * ENNReal.ofReal (φ ‖f t‖) +
        ENNReal.ofReal (b ^ s) * ENNReal.ofReal (φ ‖g t‖) := by
    filter_upwards [AEEqFun.coeFn_add ((a : 𝕜) • f) ((b : 𝕜) • g),
      AEEqFun.coeFn_smul (a : 𝕜) f, AEEqFun.coeFn_smul (b : 𝕜) g] with t hadd hfa hgb
    have h_norm : ‖((a : 𝕜) • f + (b : 𝕜) • g) t‖ ≤ a * ‖f t‖ + b * ‖g t‖ := by
      rw [hadd, Pi.add_apply, hfa, hgb, Pi.smul_apply, Pi.smul_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
        abs_of_nonneg ha, abs_of_nonneg hb]
    have h_phi : φ ‖((a : 𝕜) • f + (b : 𝕜) • g) t‖ ≤ a ^ s * φ ‖f t‖ + b ^ s * φ ‖g t‖ :=
      (hφ.mono (norm_nonneg _) h_norm).trans
        (hφ.sconvex ha hb hab (norm_nonneg _) (norm_nonneg _))
    refine (ENNReal.ofReal_le_ofReal h_phi).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg ha s) (hφ.nonneg _ (norm_nonneg _)))
      (mul_nonneg (Real.rpow_nonneg hb s) (hφ.nonneg _ (norm_nonneg _))),
      ENNReal.ofReal_mul (Real.rpow_nonneg ha s), ENNReal.ofReal_mul (Real.rpow_nonneg hb s)]
  calc
    (orliczSemimodular 𝕜 μ W φ hφ) ((a : 𝕜) • f + (b : 𝕜) • g)
      ≤ ∫⁻ t, (ENNReal.ofReal (a ^ s) * ENNReal.ofReal (φ ‖f t‖) +
          ENNReal.ofReal (b ^ s) * ENNReal.ofReal (φ ‖g t‖)) ∂μ :=
        lintegral_mono_ae h_ae
    _ = ENNReal.ofReal (a ^ s) * (orliczSemimodular 𝕜 μ W φ hφ) f +
          ENNReal.ofReal (b ^ s) * (orliczSemimodular 𝕜 μ W φ hφ) g := by
        rw [lintegral_add_left' ((hφ.aemeasurable_aeFun μ f).const_mul _),
          lintegral_const_mul'' _ (hφ.aemeasurable_aeFun μ f),
          lintegral_const_mul'' _ (hφ.aemeasurable_aeFun μ g)]
        rfl

/-- General modular admissibility theorem for Orlicz sequence spaces `(ℕ, Measure.count)` when
`φ` satisfies the local `Δ₂` condition near `0` (`∀ c > 0, ∃ C > 0, δ > 0, ∀ t ∈ [0, δ],
φ (c * t) ≤ C * φ t`). This encompasses both non-locally-convex $p$-power sequence spaces
(`0 < p ≤ 1`) and non-$\Delta_2$-at-$\infty$ exponential Orlicz sequence spaces (`exp t - 1`). -/
theorem isModularAdmissible_orlicz_count (𝕜 : Type*) [RCLike 𝕜] (W : Type*)
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] {s : ℝ} (hs0 : 0 < s) (φ : ℝ → ℝ)
    (hφ : IsOrliczFunction s φ)
    (hΔ0 : ∀ c : ℝ, 0 < c → ∃ C > 0, ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t ≤ δ → φ (c * t) ≤ C * φ t) :
    IsModularAdmissible 𝕜 (Measure.count : Measure ℕ) W
      (orliczSemimodular 𝕜 (Measure.count : Measure ℕ) W φ hφ) := by
  let μ : Measure ℕ := Measure.count
  let ρ := orliczSemimodular 𝕜 μ W φ hφ
  have h_sconv := isSConvexSemimodular_orlicz 𝕜 μ W φ hφ
  have h_eq_ray : (modularSubmodule ρ : Set (ℕ →ₘ[μ] W)) = finiteRaySet ρ :=
    modularSubmodule_eq_finiteRay_of_isSConvex hs0 h_sconv
  have h_ae_eval : ∀ (f : ℕ →ₘ[μ] W), ρ f = ∑' n : ℕ, ENNReal.ofReal (φ ‖f n‖) := by
    intro f
    change (∫⁻ n, ENNReal.ofReal (φ ‖f n‖) ∂Measure.count) = _
    exact lintegral_count _
  have h_pt_eq_of_ae : ∀ {P : ℕ → Prop}, (∀ᵐ n ∂μ, P n) → ∀ n : ℕ, P n := by
    intro P hP n
    by_contra hnot
    have h1 : μ ({n} : Set ℕ) = 0 :=
      measure_mono_null (Set.singleton_subset_iff.2 hnot) (ae_iff.1 hP)
    simp [μ] at h1
  have h_ae_mem_iff : ∀ f : ℕ →ₘ[μ] W, f ∈ modularSubmodule ρ ↔
      ∃ r : ℝ, 0 < r ∧ ∑' n : ℕ, ENNReal.ofReal (φ (r * ‖f n‖)) < ⊤ := by
    intro f
    change f ∈ (modularSubmodule ρ : Set (ℕ →ₘ[μ] W)) ↔ _
    rw [h_eq_ray]
    constructor
    · rintro ⟨r, hr, hrf⟩
      refine ⟨r, hr, ?_⟩
      rw [h_ae_eval] at hrf
      refine hrf.trans_eq' ?_
      refine tsum_congr fun n ↦ ?_
      have hn : (((r : 𝕜) • f : ℕ →ₘ[μ] W) : ℕ → W) n = (r : 𝕜) • (f : ℕ → W) n :=
        h_pt_eq_of_ae (AEEqFun.coeFn_smul (r : 𝕜) f) n
      rw [hn, norm_smul, RCLike.norm_ofReal, abs_of_pos hr]
    · rintro ⟨r, hr, hsum⟩
      refine ⟨r, hr, ?_⟩
      rw [h_ae_eval]
      refine hsum.trans_eq' ?_
      refine tsum_congr fun n ↦ ?_
      have hn : (((r : 𝕜) • f : ℕ →ₘ[μ] W) : ℕ → W) n = (r : 𝕜) • (f : ℕ → W) n :=
        h_pt_eq_of_ae (AEEqFun.coeFn_smul (r : 𝕜) f) n
      rw [hn, norm_smul, RCLike.norm_ofReal, abs_of_pos hr]
  refine
    { simple_le := ?_
      solid := ?_
      tendsto_indicator_of_norm := ?_
      tendsto_indicator_iff_measure := ?_
      tendsto_of_ae_tendsto := ?_ }
  · rw [simpleFiniteSupport_def, Submodule.span_le]
    rintro g ⟨A, hA, hμA, w, rfl⟩
    change aeIndicator μ A hA w ∈ (modularSubmodule ρ : Set (ℕ →ₘ[μ] W))
    rw [h_eq_ray]
    refine ⟨1, one_pos, ?_⟩
    have hsm : ((1 : ℝ) : 𝕜) • aeIndicator μ A hA w = aeIndicator μ A hA w := by simp
    rw [hsm]
    have h_ae : ∀ᵐ t ∂μ, ENNReal.ofReal (φ ‖(aeIndicator μ A hA w : ℕ → W) t‖) =
        A.indicator (fun _ ↦ ENNReal.ofReal (φ ‖w‖)) t := by
      filter_upwards [aeIndicator_coeFn μ A hA w] with t ht
      by_cases hmem : t ∈ A <;> simp [ht, hmem, hφ.map_zero]
    change (∫⁻ t, ENNReal.ofReal (φ ‖(aeIndicator μ A hA w : ℕ → W) t‖) ∂μ) < ⊤
    rw [lintegral_congr_ae h_ae, lintegral_indicator hA, setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμA
  · intro f g hle
    have hle_pt : ∀ n : ℕ, ‖(f : ℕ → W) n‖ ≤ ‖((g : ℕ →ₘ[μ] W) : ℕ → W) n‖ :=
      h_pt_eq_of_ae hle
    have hf_mem : f ∈ modularSubmodule ρ := by
      obtain ⟨r, hr, hgr⟩ := (h_ae_mem_iff g.1).1 g.2
      rw [h_ae_mem_iff]
      refine ⟨r, hr, lt_of_le_of_lt (CompleteLattice.summable.tsum_le_tsum
        (fun n ↦ ENNReal.ofReal_le_ofReal ?_) CompleteLattice.summable) hgr⟩
      exact hφ.mono (mul_nonneg hr.le (norm_nonneg _)) (mul_le_mul_of_nonneg_left (hle_pt n) hr.le)
    refine ⟨hf_mem, fun u hu ↦ ?_⟩
    rw [h_ae_eval, h_ae_eval]
    refine CompleteLattice.summable.tsum_le_tsum (fun n ↦ ENNReal.ofReal_le_ofReal ?_)
      CompleteLattice.summable
    have hf_pt : (((((u : 𝕜)⁻¹) • f) : ℕ →ₘ[μ] W) : ℕ → W) n = (u : 𝕜)⁻¹ • (f : ℕ → W) n :=
      h_pt_eq_of_ae (AEEqFun.coeFn_smul ((u : 𝕜)⁻¹) f) n
    have hg_pt : (((((u : 𝕜)⁻¹) • g.1) : ℕ →ₘ[μ] W) : ℕ → W) n =
        (u : 𝕜)⁻¹ • ((g : ℕ →ₘ[μ] W) : ℕ → W) n :=
      h_pt_eq_of_ae (AEEqFun.coeFn_smul ((u : 𝕜)⁻¹) g.1) n
    rw [hf_pt, hg_pt, norm_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hu]
    exact hφ.mono (mul_nonneg (inv_nonneg.2 hu.le) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hle_pt n) (inv_nonneg.2 hu.le))
  · intro A hA hμA w hw u hu
    have h_eval : ∀ k : ℕ,
        (orliczSemimodular 𝕜 (Measure.count : Measure ℕ) W φ hφ)
          (((u : 𝕜)⁻¹) • aeIndicator Measure.count A hA (w k)) =
          ENNReal.ofReal (φ (u⁻¹ * ‖w k‖)) * Measure.count A := by
      intro k
      have h_ae : ∀ᵐ t ∂Measure.count,
          ENNReal.ofReal (φ ‖((((u : 𝕜)⁻¹) • aeIndicator Measure.count A hA (w k) :
            ℕ →ₘ[Measure.count] W) : ℕ → W) t‖) =
            A.indicator (fun _ ↦ ENNReal.ofReal (φ (u⁻¹ * ‖w k‖))) t := by
        filter_upwards [AEEqFun.coeFn_smul ((u : 𝕜)⁻¹) (aeIndicator Measure.count A hA (w k)),
          aeIndicator_coeFn Measure.count A hA (w k)] with t hsm hind
        by_cases hmem : t ∈ A
        · rw [hsm, Pi.smul_apply, hind, indicator_of_mem hmem, indicator_of_mem hmem,
            norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hu]
        · rw [hsm, Pi.smul_apply, hind, indicator_of_notMem hmem, indicator_of_notMem hmem,
            smul_zero, norm_zero, hφ.map_zero, ENNReal.ofReal_zero]
      change (∫⁻ t, ENNReal.ofReal
        (φ ‖((((u : 𝕜)⁻¹) • aeIndicator Measure.count A hA (w k) :
          ℕ →ₘ[Measure.count] W) : ℕ → W) t‖) ∂Measure.count) = _
      rw [lintegral_congr_ae h_ae, lintegral_indicator hA, setLIntegral_const]
    simp_rw [h_eval]
    have h_zero : Tendsto (fun k ↦ ENNReal.ofReal (φ (u⁻¹ * ‖w k‖))) atTop (𝓝 0) := by
      have h_norm0 : Tendsto (fun k ↦ u⁻¹ * ‖w k‖) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hw
      have h_cont : Continuous (fun r : ℝ ↦ ENNReal.ofReal (φ (max r 0))) :=
        ENNReal.continuous_ofReal.comp
          (hφ.continuousOn.comp_continuous (continuous_id.max continuous_const)
            fun r ↦ le_max_right r 0)
      have h0 : ENNReal.ofReal (φ (max (0 : ℝ) 0)) = 0 := by simp [hφ.map_zero]
      exact (h0 ▸ h_cont.continuousAt.tendsto.comp h_norm0).congr fun k ↦ by
        dsimp
        rw [max_eq_left (mul_nonneg (inv_nonneg.2 hu.le) (norm_nonneg (w k)))]
    simpa [zero_mul] using ENNReal.Tendsto.mul_const h_zero (Or.inr hμA.ne)
  · intro A hA _hμA w hw
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h_eval : ∀ (u : ℝ) (hu : 0 < u) (k : ℕ),
        (orliczSemimodular 𝕜 (Measure.count : Measure ℕ) W φ hφ)
          (((u : 𝕜)⁻¹) • aeIndicator Measure.count (A k) (hA k) w) =
          ENNReal.ofReal (φ (u⁻¹ * ‖w‖)) * Measure.count (A k) := by
      intro u hu k
      have h_ae : ∀ᵐ t ∂Measure.count,
          ENNReal.ofReal (φ ‖((((u : 𝕜)⁻¹) • aeIndicator Measure.count (A k) (hA k) w :
            ℕ →ₘ[Measure.count] W) : ℕ → W) t‖) =
            (A k).indicator (fun _ ↦ ENNReal.ofReal (φ (u⁻¹ * ‖w‖))) t := by
        filter_upwards [AEEqFun.coeFn_smul ((u : 𝕜)⁻¹) (aeIndicator Measure.count (A k) (hA k) w),
          aeIndicator_coeFn Measure.count (A k) (hA k) w] with t hsm hind
        by_cases hmem : t ∈ A k
        · rw [hsm, Pi.smul_apply, hind, indicator_of_mem hmem, indicator_of_mem hmem,
            norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hu]
        · rw [hsm, Pi.smul_apply, hind, indicator_of_notMem hmem, indicator_of_notMem hmem,
            smul_zero, norm_zero, hφ.map_zero, ENNReal.ofReal_zero]
      change (∫⁻ t, ENNReal.ofReal
        (φ ‖((((u : 𝕜)⁻¹) • aeIndicator Measure.count (A k) (hA k) w :
          ℕ →ₘ[Measure.count] W) : ℕ → W) t‖) ∂Measure.count) = _
      rw [lintegral_congr_ae h_ae, lintegral_indicator (hA k), setLIntegral_const]
    constructor
    · intro h
      have h1 := h 1 one_pos
      simp_rw [h_eval 1 one_pos] at h1
      have hc_pos : 0 < ENNReal.ofReal (φ ((1 : ℝ)⁻¹ * ‖w‖)) :=
        ENNReal.ofReal_pos.2 (hφ.pos_of_pos _ (by simpa using hw_pos))
      have hc_ne_top : ENNReal.ofReal (φ ((1 : ℝ)⁻¹ * ‖w‖)) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [ENNReal.tendsto_nhds_zero] at h1 ⊢
      intro ε hε
      have h_div := h1 (ENNReal.ofReal (φ ((1 : ℝ)⁻¹ * ‖w‖)) * ε)
        (ENNReal.mul_pos hc_pos.ne' hε.ne')
      filter_upwards [h_div] with k hk
      exact (ENNReal.mul_le_mul_iff_right hc_pos.ne' hc_ne_top).1 hk
    · intro hμ_tend u hu
      simp_rw [h_eval u hu]
      simpa [mul_zero] using
        ENNReal.Tendsto.const_mul hμ_tend (Or.inr ENNReal.ofReal_ne_top)
  · intro f fn hae hdom u hu
    obtain ⟨r, hr, hsum_r⟩ := (h_ae_mem_iff f.1).1 f.2
    have h_ae_conv : ∀ n : ℕ, Tendsto (fun k ↦ ((fn k : ℕ →ₘ[μ] W) : ℕ → W) n)
        atTop (𝓝 ((f : ℕ →ₘ[μ] W) n)) :=
      h_pt_eq_of_ae hae
    have h_dom_pt : ∀ k n : ℕ, ‖((fn k : ℕ →ₘ[μ] W) : ℕ → W) n‖ ≤ ‖((f : ℕ →ₘ[μ] W) : ℕ → W) n‖ :=
      fun k ↦ h_pt_eq_of_ae (hdom k)
    obtain ⟨C, hC, δ, hδ, hΔ⟩ := hΔ0 (2 / (u * r)) (by positivity)
    have h_ofReal_zero : Tendsto (fun n ↦ ENNReal.ofReal (φ (r * ‖(f : ℕ → W) n‖))) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum_r.ne
    have h_small : ∃ N : ℕ, ∀ n ≥ N, r * ‖(f : ℕ → W) n‖ ≤ δ := by
      have h_phi_pos : 0 < ENNReal.ofReal (φ δ) := ENNReal.ofReal_pos.2 (hφ.pos_of_pos δ hδ)
      obtain ⟨N, hN⟩ := eventually_atTop.1 (h_ofReal_zero (Iio_mem_nhds h_phi_pos))
      refine ⟨N, fun n hn ↦ ?_⟩
      by_contra! hgt
      have hmono := ENNReal.ofReal_le_ofReal (hφ.mono hδ.le hgt.le)
      exact not_le_of_gt (hN n hn) hmono
    obtain ⟨N, hN⟩ := h_small
    let bound : ℕ → ℝ≥0∞ := fun n ↦
      if n < N then ENNReal.ofReal (φ (2 * u⁻¹ * ‖(f : ℕ → W) n‖))
      else ENNReal.ofReal C * ENNReal.ofReal (φ (r * ‖(f : ℕ → W) n‖))
    have h_bound_ne_top : (∫⁻ n, bound n ∂μ) ≠ ⊤ := by
      rw [lintegral_count]
      have h_fin_tsum :
          (∑' n : ℕ, if n < N then ENNReal.ofReal (φ (2 * u⁻¹ * ‖(f : ℕ → W) n‖)) else 0) =
            ∑ n ∈ Finset.range N, ENNReal.ofReal (φ (2 * u⁻¹ * ‖(f : ℕ → W) n‖)) := by
        rw [tsum_eq_sum (s := Finset.range N) (fun n hn ↦ by
          have hnot : ¬(n < N) := by simpa [Finset.mem_range] using hn
          exact ite_eq_right hnot)]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hlt : n < N := Finset.mem_range.1 hn
        exact ite_eq_left hlt
      have h_split : (∑' n : ℕ, bound n) ≤
          (∑ n ∈ Finset.range N, ENNReal.ofReal (φ (2 * u⁻¹ * ‖(f : ℕ → W) n‖))) +
            ENNReal.ofReal C * ∑' n : ℕ, ENNReal.ofReal (φ (r * ‖(f : ℕ → W) n‖)) := by
        calc
          ∑' n : ℕ, bound n
            ≤ ∑' n : ℕ, ((if n < N then ENNReal.ofReal (φ (2 * u⁻¹ * ‖(f : ℕ → W) n‖)) else 0) +
                ENNReal.ofReal C * ENNReal.ofReal (φ (r * ‖(f : ℕ → W) n‖))) :=
              CompleteLattice.summable.tsum_le_tsum (fun n ↦ by
                dsimp [bound]
                by_cases hn : n < N
                · rw [ite_eq_left hn, ite_eq_left hn]
                  exact le_self_add
                · rw [ite_eq_right hn, ite_eq_right hn, zero_add]) CompleteLattice.summable
          _ = (∑' n : ℕ, if n < N then ENNReal.ofReal (φ (2 * u⁻¹ * ‖(f : ℕ → W) n‖)) else 0) +
                ∑' n : ℕ, ENNReal.ofReal C * ENNReal.ofReal (φ (r * ‖(f : ℕ → W) n‖)) :=
              CompleteLattice.summable.tsum_add CompleteLattice.summable
          _ = (∑ n ∈ Finset.range N, ENNReal.ofReal (φ (2 * u⁻¹ * ‖(f : ℕ → W) n‖))) +
                ENNReal.ofReal C * ∑' n : ℕ, ENNReal.ofReal (φ (r * ‖(f : ℕ → W) n‖)) := by
              rw [h_fin_tsum, ENNReal.tsum_mul_left]
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
        ⟨(ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.ofReal_lt_top).ne,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum_r.ne⟩) h_split
    have h_dom_k : ∀ k : ℕ,
        (fun n ↦ ENNReal.ofReal (φ ‖((((u : 𝕜)⁻¹) • (fn k - f).1 : ℕ →ₘ[μ] W) : ℕ → W) n‖))
          ≤ᵐ[μ] bound := by
      intro k
      refine Eventually.of_forall fun n ↦ ?_
      have hpt : ((((u : 𝕜)⁻¹) • (fn k - f).1 : ℕ →ₘ[μ] W) : ℕ → W) n =
          (u : 𝕜)⁻¹ • (((fn k : ℕ →ₘ[μ] W) : ℕ → W) n - ((f : ℕ →ₘ[μ] W) : ℕ → W) n) := by
        have h1 : ((((u : 𝕜)⁻¹) • (fn k - f).1 : ℕ →ₘ[μ] W) : ℕ → W) n =
            (u : 𝕜)⁻¹ • ((fn k - f).1 : ℕ → W) n :=
          h_pt_eq_of_ae (AEEqFun.coeFn_smul ((u : 𝕜)⁻¹) (fn k - f).1) n
        have h2 : ((fn k - f).1 : ℕ → W) n =
            ((fn k : ℕ →ₘ[μ] W) : ℕ → W) n - ((f : ℕ →ₘ[μ] W) : ℕ → W) n :=
          h_pt_eq_of_ae (AEEqFun.coeFn_sub (fn k).1 f.1) n
        rw [h1, h2]
      have h_norm_le : ‖((((u : 𝕜)⁻¹) • (fn k - f).1 : ℕ →ₘ[μ] W) : ℕ → W) n‖ ≤
          2 * u⁻¹ * ‖(f : ℕ → W) n‖ := by
        rw [hpt, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hu]
        have hsub : ‖(fn k : ℕ → W) n - (f : ℕ → W) n‖ ≤ 2 * ‖(f : ℕ → W) n‖ := by
          calc
            ‖(fn k : ℕ → W) n - (f : ℕ → W) n‖
              ≤ ‖(fn k : ℕ → W) n‖ + ‖(f : ℕ → W) n‖ := norm_sub_le _ _
            _ ≤ ‖(f : ℕ → W) n‖ + ‖(f : ℕ → W) n‖ := add_le_add (h_dom_pt k n) le_rfl
            _ = 2 * ‖(f : ℕ → W) n‖ := by ring
        calc
          u⁻¹ * ‖(fn k : ℕ → W) n - (f : ℕ → W) n‖
            ≤ u⁻¹ * (2 * ‖(f : ℕ → W) n‖) := mul_le_mul_of_nonneg_left hsub (inv_nonneg.2 hu.le)
          _ = 2 * u⁻¹ * ‖(f : ℕ → W) n‖ := by ring
      have h_phi_le := ENNReal.ofReal_le_ofReal (hφ.mono (norm_nonneg _) h_norm_le)
      dsimp [bound]
      split_ifs with hn
      · exact h_phi_le
      · have hn_ge : N ≤ n := not_lt.1 hn
        have h_eq_mul : 2 * u⁻¹ * ‖(f : ℕ → W) n‖ = (2 / (u * r)) * (r * ‖(f : ℕ → W) n‖) := by
          field_simp [hu.ne', hr.ne']
        have h_delta := hΔ (r * ‖(f : ℕ → W) n‖) (mul_nonneg hr.le (norm_nonneg _)) (hN n hn_ge)
        rw [← h_eq_mul] at h_delta
        exact h_phi_le.trans ((ENNReal.ofReal_le_ofReal h_delta).trans
          (by rw [ENNReal.ofReal_mul hC.le]))
    have h_lim : ∀ᵐ n ∂μ, Tendsto (fun k ↦ ENNReal.ofReal
        (φ ‖((((u : 𝕜)⁻¹) • (fn k - f).1 : ℕ →ₘ[μ] W) : ℕ → W) n‖)) atTop (𝓝 0) := by
      refine Eventually.of_forall fun n ↦ ?_
      have h_norm0 : Tendsto (fun k ↦
          ‖((((u : 𝕜)⁻¹) • (fn k - f).1 : ℕ →ₘ[μ] W) : ℕ → W) n‖) atTop (𝓝 0) := by
        have hsub : Tendsto (fun k ↦
            ((fn k : ℕ →ₘ[μ] W) : ℕ → W) n - ((f : ℕ →ₘ[μ] W) : ℕ → W) n) atTop (𝓝 0) := by
          simpa using (h_ae_conv n).sub_const (((f : ℕ →ₘ[μ] W) : ℕ → W) n)
        have hsm : Tendsto (fun k ↦
            ((((u : 𝕜)⁻¹) • (fn k - f).1 : ℕ →ₘ[μ] W) : ℕ → W) n) atTop (𝓝 0) := by
          have hmul : Tendsto (fun k ↦ (u : 𝕜)⁻¹ •
              (((fn k : ℕ →ₘ[μ] W) : ℕ → W) n - ((f : ℕ →ₘ[μ] W) : ℕ → W) n)) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds (x := (u : 𝕜)⁻¹)).smul hsub
          refine hmul.congr fun k ↦ ?_
          have h1 : ((((u : 𝕜)⁻¹) • (fn k - f).1 : ℕ →ₘ[μ] W) : ℕ → W) n =
              (u : 𝕜)⁻¹ • ((fn k - f).1 : ℕ → W) n :=
            h_pt_eq_of_ae (AEEqFun.coeFn_smul ((u : 𝕜)⁻¹) (fn k - f).1) n
          have h2 : ((fn k - f).1 : ℕ → W) n =
              ((fn k : ℕ →ₘ[μ] W) : ℕ → W) n - ((f : ℕ →ₘ[μ] W) : ℕ → W) n :=
            h_pt_eq_of_ae (AEEqFun.coeFn_sub (fn k).1 f.1) n
          rw [h1, h2]
        simpa using hsm.norm
      have h_cont : Continuous (fun t : ℝ ↦ ENNReal.ofReal (φ (max t 0))) :=
        ENNReal.continuous_ofReal.comp
          (hφ.continuousOn.comp_continuous (continuous_id.max continuous_const)
            fun t ↦ le_max_right t 0)
      have h0 : ENNReal.ofReal (φ (max (0 : ℝ) 0)) = 0 := by simp [hφ.map_zero]
      exact (h0 ▸ h_cont.continuousAt.tendsto.comp h_norm0).congr fun k ↦ by
        dsimp
        rw [max_eq_left (norm_nonneg _)]
    have h_meas : ∀ k, Measurable (fun n : ℕ ↦
        ENNReal.ofReal (φ ‖((((u : 𝕜)⁻¹) • (fn k - f).1 : ℕ →ₘ[μ] W) : ℕ → W) n‖)) :=
      fun _ ↦ Measurable.of_discrete
    simpa [ρ, orliczSemimodular] using
      tendsto_lintegral_of_dominated_convergence bound h_meas h_dom_k h_bound_ne_top h_lim

/-- Power Orlicz function `φ(t) = t ^ p` for `0 < p ≤ 1` (covering non-locally-convex
$\ell_p$ sequence spaces when `p < 1`). -/
noncomputable def orliczPow (p : ℝ) (t : ℝ) : ℝ :=
  (max t 0) ^ p

/-- Definitional unfolding of `orliczPow`. -/
theorem orliczPow_def (p : ℝ) : orliczPow p = fun t : ℝ ↦ (max t 0) ^ p :=
  rfl

/-- Pointwise evaluation of `orliczPow`. -/
@[simp, grind =]
theorem orliczPow_apply (p : ℝ) (t : ℝ) : orliczPow p t = (max t 0) ^ p :=
  rfl

/-- The power function `orliczPow p` (`0 < p ≤ 1`) satisfies `IsOrliczFunction p`. -/
theorem isOrliczFunction_orliczPow {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsOrliczFunction p (orliczPow p) where
  nonneg t _ := Real.rpow_nonneg (le_max_right t 0) p
  map_zero := by simp [orliczPow, Real.zero_rpow hp0.ne']
  pos_of_pos t ht := by
    simp only [orliczPow, max_eq_left ht.le]
    exact Real.rpow_pos_of_pos ht p
  mono u v hu huv := by
    simp only [orliczPow, max_eq_left hu, max_eq_left (hu.trans huv)]
    exact Real.rpow_le_rpow hu huv hp0.le
  continuousOn := by
    refine Continuous.continuousOn ?_
    exact (continuous_id.max continuous_const).rpow_const fun x ↦ Or.inr hp0.le
  subconvex a b u v ha hb hab hu hv := by
    simp only [orliczPow, max_eq_left (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)),
      max_eq_left hu, max_eq_left hv]
    let x₁ : ℝ≥0 := ⟨a * u, mul_nonneg ha hu⟩
    let x₂ : ℝ≥0 := ⟨b * v, mul_nonneg hb hv⟩
    have hr := NNReal.rpow_add_le_add_rpow x₁ x₂ hp0.le hp1
    have hle : (a * u + b * v) ^ p ≤ (a * u) ^ p + (b * v) ^ p := by exact_mod_cast hr
    have ha_le : a ≤ 1 := by linarith
    have hb_le : b ≤ 1 := by linarith
    have hap : a ^ p ≤ 1 := Real.rpow_le_one ha ha_le hp0.le
    have hbp : b ^ p ≤ 1 := Real.rpow_le_one hb hb_le hp0.le
    rw [Real.mul_rpow ha hu, Real.mul_rpow hb hv] at hle
    exact hle.trans (add_le_add
      (mul_le_of_le_one_left (Real.rpow_nonneg hu p) hap)
      (mul_le_of_le_one_left (Real.rpow_nonneg hv p) hbp))
  sconvex a b u v ha hb hab hu hv := by
    simp only [orliczPow, max_eq_left (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)),
      max_eq_left hu, max_eq_left hv]
    let x₁ : ℝ≥0 := ⟨a * u, mul_nonneg ha hu⟩
    let x₂ : ℝ≥0 := ⟨b * v, mul_nonneg hb hv⟩
    have hr := NNReal.rpow_add_le_add_rpow x₁ x₂ hp0.le hp1
    have hle : (a * u + b * v) ^ p ≤ (a * u) ^ p + (b * v) ^ p := by exact_mod_cast hr
    rwa [Real.mul_rpow ha hu, Real.mul_rpow hb hv] at hle

/-- Exponential Orlicz function `φ(t) = exp t - 1` (fails the global `Δ₂` condition). -/
noncomputable def expOrlicz (t : ℝ) : ℝ :=
  Real.exp (max t 0) - 1

/-- Definitional unfolding of `expOrlicz`. -/
theorem expOrlicz_def : expOrlicz = fun t : ℝ ↦ Real.exp (max t 0) - 1 :=
  rfl

/-- Pointwise evaluation of `expOrlicz`. -/
@[simp, grind =]
theorem expOrlicz_apply (t : ℝ) : expOrlicz t = Real.exp (max t 0) - 1 :=
  rfl

/-- Compatibility between `expOrlicz` and the canonical Young function `MeasureTheory.expYoung`
on `[0, ∞)`. -/
theorem ennreal_ofReal_expOrlicz_eq_expYoung (t : ℝ≥0) :
    ENNReal.ofReal (expOrlicz t) = MeasureTheory.expYoung t := by
  rw [expOrlicz_apply, max_eq_left t.coe_nonneg, MeasureTheory.expYoung_apply]

/-- `expOrlicz` satisfies `IsOrliczFunction 1` (convex Orlicz function). -/
theorem isOrliczFunction_expOrlicz : IsOrliczFunction 1 expOrlicz where
  nonneg t _ := sub_nonneg.2 (Real.one_le_exp (le_max_right t 0))
  map_zero := by simp [expOrlicz]
  pos_of_pos t ht := by
    simp only [expOrlicz, max_eq_left ht.le, sub_pos]
    exact Real.one_lt_exp_iff.2 ht
  mono u v hu huv := by
    simp only [expOrlicz, max_eq_left hu, max_eq_left (hu.trans huv)]
    exact sub_le_sub_right (Real.exp_le_exp.2 huv) 1
  continuousOn := by
    refine Continuous.continuousOn ?_
    exact (Real.continuous_exp.comp (continuous_id.max continuous_const)).sub continuous_const
  subconvex a b u v ha hb hab hu hv := by
    simp only [expOrlicz, max_eq_left (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)),
      max_eq_left hu, max_eq_left hv]
    have hconv := convexOn_exp.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    have h1 : a * Real.exp u + b * Real.exp v - 1 ≤
        (Real.exp u - 1) + (Real.exp v - 1) := by
      have ha1 : a ≤ 1 := by linarith
      have hb1 : b ≤ 1 := by linarith
      have h_le : a * Real.exp u + b * Real.exp v - 1 =
          a * (Real.exp u - 1) + b * (Real.exp v - 1) := by
        calc
          a * Real.exp u + b * Real.exp v - 1 =
              a * Real.exp u + b * Real.exp v - (a + b) := by rw [hab]
          _ = a * (Real.exp u - 1) + b * (Real.exp v - 1) := by ring
      rw [h_le]
      exact add_le_add
        (mul_le_of_le_one_left (sub_nonneg.2 (Real.one_le_exp hu)) ha1)
        (mul_le_of_le_one_left (sub_nonneg.2 (Real.one_le_exp hv)) hb1)
    exact (sub_le_sub_right hconv 1).trans h1
  sconvex a b u v ha hb hab hu hv := by
    simp only [Real.rpow_one] at hab ⊢
    simp only [expOrlicz, max_eq_left (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)),
      max_eq_left hu, max_eq_left hv]
    have hconv := convexOn_exp.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    have h_eq : a * Real.exp u + b * Real.exp v - 1 =
        a * (Real.exp u - 1) + b * (Real.exp v - 1) := by
      calc
        a * Real.exp u + b * Real.exp v - 1 =
            a * Real.exp u + b * Real.exp v - (a + b) := by rw [hab]
        _ = a * (Real.exp u - 1) + b * (Real.exp v - 1) := by ring
    exact h_eq ▸ (sub_le_sub_right hconv 1)

/-- The non-locally-convex (`0 < p ≤ 1`) power Orlicz sequence space `(ℓ_p, ρ_{t^p})` is
modular-admissible on `(ℕ, Measure.count)`. -/
theorem isModularAdmissible_orliczPow_seq (𝕜 : Type*) [RCLike 𝕜] (W : Type*)
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsModularAdmissible 𝕜 (Measure.count : Measure ℕ) W
      (orliczSemimodular 𝕜 (Measure.count : Measure ℕ) W (orliczPow p)
        (isOrliczFunction_orliczPow hp0 hp1)) := by
  refine isModularAdmissible_orlicz_count 𝕜 W hp0 _ (isOrliczFunction_orliczPow hp0 hp1) ?_
  intro c hc
  refine ⟨c ^ p, Real.rpow_pos_of_pos hc p, 1, zero_lt_one, fun t ht _ ↦ ?_⟩
  simp only [orliczPow, max_eq_left (mul_nonneg hc.le ht), max_eq_left ht]
  rw [Real.mul_rpow hc.le ht]

/-- The non-$\Delta_2$ exponential Orlicz sequence space `(ℓ_{exp}, ρ_{exp t - 1})` is
modular-admissible on `(ℕ, Measure.count)`, hence any generated $F$-norm or $s$-norm on `ℓ_{exp}`
makes it $F$-admissible without assuming the $\Delta_2$ condition. -/
theorem isModularAdmissible_expOrlicz_seq (𝕜 : Type*) [RCLike 𝕜] (W : Type*)
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] :
    IsModularAdmissible 𝕜 (Measure.count : Measure ℕ) W
      (orliczSemimodular 𝕜 (Measure.count : Measure ℕ) W expOrlicz isOrliczFunction_expOrlicz) := by
  refine isModularAdmissible_orlicz_count 𝕜 W zero_lt_one _ isOrliczFunction_expOrlicz ?_
  intro c hc
  refine ⟨2 * c * Real.exp c, by positivity, 1, zero_lt_one, fun t ht0 ht1 ↦ ?_⟩
  simp only [expOrlicz, max_eq_left (mul_nonneg hc.le ht0), max_eq_left ht0]
  have h1 : Real.exp (c * t) - 1 ≤ c * t * Real.exp (c * t) := by
    have h_neg : 1 - c * t ≤ Real.exp (-(c * t)) := by linarith [Real.add_one_le_exp (-(c * t))]
    have hmul := mul_le_mul_of_nonneg_left h_neg (Real.exp_pos (c * t)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have h2 : c * t * Real.exp (c * t) ≤ c * Real.exp c * t := by
    have h_exp : Real.exp (c * t) ≤ Real.exp c :=
      Real.exp_le_exp.2 (mul_le_of_le_one_right hc.le ht1)
    calc
      c * t * Real.exp (c * t) = (c * Real.exp (c * t)) * t := by ring
      _ ≤ (c * Real.exp c) * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_exp hc.le) ht0
      _ = c * Real.exp c * t := by ring
  have h3 : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  have h_le2 : c * Real.exp c * t ≤ (2 * c * Real.exp c) * t := by
    have hpos : 0 ≤ c * Real.exp c * t := by positivity
    linarith
  calc
    Real.exp (c * t) - 1 ≤ c * t * Real.exp (c * t) := h1
    _ ≤ c * Real.exp c * t := h2
    _ ≤ (2 * c * Real.exp c) * t := h_le2
    _ ≤ (2 * c * Real.exp c) * (Real.exp t - 1) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)

/-- `expOrlicz` fails the global `Δ₂` condition: for every `C > 0`, there exists `t > 0` such
that `expOrlicz (2 * t) > C * expOrlicz t`. -/
theorem expOrlicz_fails_delta2 :
    ∀ C : ℝ, 0 < C → ∃ t : ℝ, 0 < t ∧ C * expOrlicz t < expOrlicz (2 * t) := by
  intro C hC
  let t : ℝ := max 1 (Real.log (C + 2))
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  refine ⟨t, ht0, ?_⟩
  simp only [expOrlicz, max_eq_left (mul_nonneg two_pos.le ht0.le), max_eq_left ht0.le]
  have het : C + 2 ≤ Real.exp t := by
    have hlog : Real.log (C + 2) ≤ t := le_max_right _ _
    calc
      C + 2 = Real.exp (Real.log (C + 2)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp t := Real.exp_le_exp.2 hlog
  have hexp2 : Real.exp (2 * t) = Real.exp t * Real.exp t := by
    rw [two_mul, Real.exp_add]
  nlinarith [Real.one_le_exp ht0.le]

/-! ### Section 4 Source Discrepancy Counterexamples -/

/-- The discrete jump semimodular on `ℝ`: `ρ(0) = 0` and `ρ(x) = 1` for `x ≠ 0`. -/
noncomputable def jumpSemimodular : Semimodular ℝ ℝ where
  toFun x := if x = 0 then 0 else 1
  map_zero' := by simp
  eq_zero_of_forall_smul' x hx := by
    by_contra hx0
    have h1 := hx 1 zero_le_one
    simp [hx0] at h1
  map_smul_of_norm_eq_one' d x hd := by
    have hd0 : d ≠ 0 := fun h0 ↦ by simp [h0] at hd
    by_cases hx : x = 0 <;> simp [hx, hd0]
  convex_le' {a b} x y _ _ _ := by
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hxy : a * x + b * y = 0 <;>
      simp [hx, hy, hxy]
    all_goals split_ifs <;> norm_num

/-- For `jumpSemimodular`, the vector `1` belongs to `finiteRaySet jumpSemimodular`
(`ρ(1 · 1) = 1 < ⊤`), yet `1` does not belong to `modularSubmodule jumpSemimodular`
(`lim_{t → 0^+} ρ(t · 1) = 1 ≠ 0`), and the generated functional `generatedFNormVal` with
`f = ‖·‖_∞` fails scalar-multiplication continuity at `(0, 1)`. -/
theorem jumpSemimodular_not_tendsto_zero_on_finiteRay :
    (1 : ℝ) ∈ finiteRaySet jumpSemimodular ∧
      (1 : ℝ) ∉ modularSubmodule jumpSemimodular ∧
      ¬ Tendsto (fun t : ℝ ↦
        generatedFNormVal (fun _ : Fin 1 ↦ jumpSemimodular) (FNorm.ofNorm ℝ (Fin 2 → ℝ))
          (t • (1 : ℝ)))
          (𝓝[>] 0) (𝓝 0) := by
  refine ⟨⟨1, one_pos, by simp [jumpSemimodular]⟩, ?_, ?_⟩
  · intro hx
    have hlim : Tendsto (fun t : ℝ ↦ jumpSemimodular (t • (1 : ℝ))) (𝓝[>] 0) (𝓝 0) := hx
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, jumpSemimodular (t • (1 : ℝ)) = 1 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [jumpSemimodular, ht.ne']
    have hconst : Tendsto (fun t : ℝ ↦ jumpSemimodular (t • (1 : ℝ))) (𝓝[>] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (h1.mono fun _ h ↦ h.symm)
    exact one_ne_zero (tendsto_nhds_unique hconst hlim)
  · intro h_tend
    have h_ge : ∀ t : ℝ, 0 < t →
        (1 : ℝ) ≤ generatedFNormVal (fun _ : Fin 1 ↦ jumpSemimodular) (FNorm.ofNorm ℝ (Fin 2 → ℝ))
          (t • (1 : ℝ)) := by
      intro t ht
      have hne : {r : ℝ | ∃ k : ℝ, 0 < k ∧
          (∀ _ : Fin 1, jumpSemimodular (k⁻¹ • (t • (1 : ℝ))) < ⊤) ∧
          r = FNorm.ofNorm ℝ (Fin 2 → ℝ) (Fin.cons k fun _ : Fin 1 ↦
            (jumpSemimodular (k⁻¹ • (t • (1 : ℝ)))).toReal)}.Nonempty :=
        ⟨_, 1, one_pos, fun _ ↦ by
          dsimp [jumpSemimodular]
          split_ifs <;> simp, rfl⟩
      refine le_csInf hne ?_
      rintro r ⟨k, hk, _, rfl⟩
      have hkt : k⁻¹ * (t * (1 : ℝ)) ≠ 0 := by simp [hk.ne', ht.ne']
      have hval : (jumpSemimodular (k⁻¹ • (t • (1 : ℝ)))).toReal = 1 := by
        dsimp [jumpSemimodular]
        rw [ite_eq_right hkt]
        simp
      have hge1 : (1 : ℝ) ≤
          FNorm.ofNorm ℝ (Fin 2 → ℝ) (Fin.cons k fun _ : Fin 1 ↦ (1 : ℝ)) := by
        rw [FNorm.ofNorm_apply]
        simpa using norm_le_pi_norm (Fin.cons k fun _ : Fin 1 ↦ (1 : ℝ) : Fin 2 → ℝ) 1
      refine hge1.trans_eq ?_
      congr 1
      ext j
      cases j using Fin.cases with
      | zero => rfl
      | succ i => exact hval.symm
    have h_lt := (Metric.tendsto_nhds.1 h_tend) (1 / 2) (by norm_num)
    have h_ev := eventually_nhdsWithin_iff.1 h_lt
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 h_ev
    have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have hdist := hball hmem (half_pos hδ)
    have h_le1 := h_ge (δ / 2) (half_pos hδ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (zero_le_one.trans h_le1)] at hdist
    linarith

/-- Under the reciprocal-exponent inequality `a^{1/s} + b^{1/s} = 1 → ρ(ax + by) ≤ a^{1/s} ρ x +
b^{1/s} ρ y` for `0 < s < 1`:
1. Whenever `a = b = (1/2)^s`, we have `a^{1/s} + b^{1/s} = 1` while `a + b = 2^{1 - s} > 1`.
2. Consequently, for every semimodular `ρ : Semimodular 𝕜 X` over `ℝ` or `ℂ` (`RCLike 𝕜`)
   satisfying that inequality, every vector `x ∈ finiteRaySet ρ` collapses to `x = 0`. -/
theorem literalReciprocalSConvex_collapses {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    let a : ℝ := (1 / 2 : ℝ) ^ s
    0 < a ∧ a ^ s⁻¹ + a ^ s⁻¹ = 1 ∧ 1 < a + a ∧
      ∀ {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] (ρ : Semimodular 𝕜 X),
        (∀ (u v : ℝ) (x y : X), 0 ≤ u → 0 ≤ v → u ^ s⁻¹ + v ^ s⁻¹ = 1 →
          ρ ((u : 𝕜) • x + (v : 𝕜) • y) ≤
            ENNReal.ofReal (u ^ s⁻¹) * ρ x + ENNReal.ofReal (v ^ s⁻¹) * ρ y) →
        ∀ x ∈ finiteRaySet ρ, x = 0 := by
  intro a
  have ha0 : 0 < a := Real.rpow_pos_of_pos (by norm_num) s
  have has : a ^ s⁻¹ = 1 / 2 := Real.rpow_rpow_inv (by norm_num) hs0.ne'
  have hab : a ^ s⁻¹ + a ^ s⁻¹ = 1 := by rw [has]; norm_num
  have h_gt : 1 < a + a := by
    have hpow : (1 / 2 : ℝ) < a := by
      have h1 : (1 / 2 : ℝ) ^ (1 : ℝ) < (1 / 2 : ℝ) ^ s :=
        Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hs1
      simpa [a] using h1
    linarith
  refine ⟨ha0, hab, h_gt, fun {𝕜 X} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] ρ h_lit x hx_ray ↦ ?_⟩
  let c : ℝ := a + a
  have hc0 : 0 < c := zero_lt_one.trans h_gt
  have h_expand : ∀ z : X, ρ ((c : 𝕜) • z) ≤ ρ z := fun z ↦ by
    calc
      ρ ((c : 𝕜) • z)
        = ρ ((a : 𝕜) • z + (a : 𝕜) • z) := by rw [← add_smul, ← RCLike.ofReal_add]
      _ ≤ ENNReal.ofReal (a ^ s⁻¹) * ρ z + ENNReal.ofReal (a ^ s⁻¹) * ρ z :=
          h_lit a a z z ha0.le ha0.le hab
      _ = ρ z := by
          rw [has, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  have h_pow : ∀ (n : ℕ) (z : X), ρ (((c ^ n : ℝ) : 𝕜) • z) ≤ ρ z := by
    intro n
    induction n with
    | zero =>
      intro z
      simp
    | succ n ih =>
      intro z
      have hmul : ((c ^ (n + 1) : ℝ) : 𝕜) • z = (c : 𝕜) • (((c ^ n : ℝ) : 𝕜) • z) := by
        rw [pow_succ', RCLike.ofReal_mul, mul_smul]
      rw [hmul]
      exact (h_expand _).trans (ih z)
  obtain ⟨t, ht0, htx⟩ := hx_ray
  have hd_fin : ∀ d : ℝ, 0 ≤ d → ρ ((d : 𝕜) • x) < ⊤ := fun d hd ↦ by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (d / t) h_gt
    have hd_le : d ≤ c ^ n * t := ((div_lt_iff₀ ht0).mp hn).le
    calc
      ρ ((d : 𝕜) • x)
        ≤ ρ (((c ^ n * t : ℝ) : 𝕜) • x) := ρ.mono_smul hd hd_le x
      _ = ρ (((c ^ n : ℝ) : 𝕜) • ((t : 𝕜) • x)) := by rw [RCLike.ofReal_mul, mul_smul]
      _ ≤ ρ ((t : 𝕜) • x) := h_pow n ((t : 𝕜) • x)
      _ < ⊤ := htx
  have hz_zero : ∀ z : X, ρ z < ⊤ → ρ z = 0 := fun z hz_fin ↦ by
    let u : ℝ := c⁻¹
    have hu0 : 0 < u := inv_pos.mpr hc0
    have hu1 : u < 1 := inv_lt_one_of_one_lt₀ h_gt
    let q : ℝ := u ^ s⁻¹
    have hq1 : q < 1 := Real.rpow_lt_one hu0.le hu1 (inv_pos.mpr hs0)
    let v : ℝ := (1 - q) ^ s
    have hv0 : 0 ≤ v := Real.rpow_nonneg (sub_nonneg.mpr hq1.le) s
    have huv_sum : u ^ s⁻¹ + v ^ s⁻¹ = 1 := by
      dsimp [v]
      rw [Real.rpow_rpow_inv (sub_nonneg.mpr hq1.le) hs0.ne']
      ring
    have hstep : ρ z ≤ ENNReal.ofReal q * ρ z := by
      have hcomb : (u : 𝕜) • ((c : 𝕜) • z) + (v : 𝕜) • (0 : X) = z := by
        rw [smul_zero, add_zero, smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hc0.ne',
          RCLike.ofReal_one, one_smul]
      calc
        ρ z = ρ ((u : 𝕜) • ((c : 𝕜) • z) + (v : 𝕜) • (0 : X)) := hcomb.symm ▸ rfl
        _ ≤ ENNReal.ofReal (u ^ s⁻¹) * ρ ((c : 𝕜) • z) + ENNReal.ofReal (v ^ s⁻¹) * ρ 0 :=
            h_lit u v ((c : 𝕜) • z) 0 hu0.le hv0 huv_sum
        _ = ENNReal.ofReal q * ρ ((c : 𝕜) • z) := by simp [q]
        _ ≤ ENNReal.ofReal q * ρ z := mul_le_mul_right (h_expand z) _
    by_contra hz0
    have hmul_lt : ENNReal.ofReal q * ρ z < ρ z := by
      nth_rw 2 [← one_mul (ρ z)]
      rw [mul_comm (ENNReal.ofReal q) (ρ z), mul_comm (1 : ℝ≥0∞) (ρ z)]
      exact ENNReal.mul_lt_mul_right hz0 hz_fin.ne (ENNReal.ofReal_lt_one.mpr hq1)
    exact not_le_of_gt hmul_lt hstep
  exact ρ.eq_zero_of_forall_smul fun d hd ↦ hz_zero ((d : 𝕜) • x) (hd_fin d hd)

end Papers.arxiv_2112_00349
