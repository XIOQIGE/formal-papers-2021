module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Guo, Duong H. Phong, Freid Tong,
   "Stability estimates for the complex Monge-Ampère and Hessian equations", arXiv:2106.03913,
   https://arxiv.org/abs/2106.03913, DOI: https://doi.org/10.1007/s00526-022-02344-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_03913.LevelSetIteration

/-!
# Uniform Stability Estimates for Complex Monge–Ampère and $k$-Hessian Equations

Formalizes the completion of the proof of Theorem 1 of Guo–Phong–Tong
(`arXiv:2106.03913`, Section 2 and Section 3, lines 472–665), combining the level-set iteration
(`Papers.arxiv_2106_03913.LevelSetIteration`) and Lemma 1
(`Papers.arxiv_2106_03913.KolodziejLemma`) across all three cases:

* `Papers.arxiv_2106_03913.thm_main_caseI`: Theorem 1, Case I ($k = n$,
  $t \in (0, 1]$, $p_1 > n$).
* `Papers.arxiv_2106_03913.thm_main_caseII`: Theorem 1, Case II
  ($1 \le k < n$, $\chi = 0$, $t = 1$, $p_2 > n/k$).
* `Papers.arxiv_2106_03913.thm_main_caseIII`: Theorem 1, Case III
  ($1 \le k < n$, $t \in (0, 1]$, $\chi$ big, $p_3 > n^2/k$).
* `Papers.arxiv_2106_03913.fubiniStudy_caseI_stability_witness`: concrete non-vacuity witness on
  $(\mathbb{CP}^1, \omega_{\mathrm{FS}})$.
-/

@[expose] public section
noncomputable section

open Bundle Filter Finset MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

namespace Papers.arxiv_2106_03913

/-! ### Part 3: Unified Stability Reduction and Theorem 1 -/

section MainTheoremProof

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- Ordered unified stability reduction (`main.tex` lines 325–330 & 604–665) under the symmetry
choice $\int_{\{v_t < u_t\}} (e^f + e^h)\,d\mu_\omega \le V_\omega$. -/
private theorem gpt_unified_stability_ordered [ConnectedSpace M] [Nonempty M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    {β₀ C_mass M₀ K_orlicz p σ_a exp_phi0 r_cap : ℝ}
    (hβ₀ : 0 < β₀) (hC_mass : 0 < C_mass) (hM₀ : 0 < M₀) (hK_orlicz : 0 < K_orlicz)
    (hp : (n : ℝ) < p) (hσ_a : 0 < σ_a) (hr_cap : 0 < r_cap) (hr_cap_lt1 : r_cap < 1)
    (P : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ → Prop)
    (hexp_phi0_ge : (n : ℝ) + 1 ≤ exp_phi0)
    (hexp_dom : 1 ≤ exp_phi0 * ((p - (n : ℝ)) / (p * (n : ℝ))))
    (hstep : ∀ (t : ℝ), 0 < t → t ≤ 1 →
      ∀ (u v f h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        IsKHessianDensitySol hω hn χ t k u f →
        IsKHessianDensitySol hω hn χ t k v h →
        (∫ x, Real.exp (f x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal) →
        (∫ x, Real.exp (h x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal) →
        (∫ x in {y : M | v y < u y},
          (Real.exp (f x) + Real.exp (h x)) ∂hω.kahlerVolMeasure ≤
            (hω.kahlerVolMeasure Set.univ).toReal) →
        IsSupDiffNormalized u v →
        oscillationOn u ≤ β₀ → oscillationOn v ≤ β₀ →
        P f → P h →
        (kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) / kahlerFamilyVol hω hn χ t ≤ C_mass) ∧
        (l1LogLPNorm p (fun x ↦ Real.exp (((n : ℝ) / (k : ℝ)) * h x))
          hω.kahlerVolMeasure ≤ K_orlicz) ∧
        (∀ r : ℝ, 0 < r → r ≤ r_cap →
          (∫ x, |Real.exp (f x) - Real.exp (h x)| ∂hω.kahlerVolMeasure ≤
            r ^ ((n : ℝ) + 3 + σ_a)) →
          gptSublevelMass hω hn χ t k (shiftBySupOne u) (shiftBySupOne u - (u - v)) h
            (β₀ + 2) r 0 ≤ M₀ * r ^ exp_phi0)) :
    ∃ C_stab : ℝ, 0 < C_stab ∧
      ∀ (t : ℝ), 0 < t → t ≤ 1 →
        ∀ (u v f h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
          IsKHessianDensitySol hω hn χ t k u f →
          IsKHessianDensitySol hω hn χ t k v h →
          (∫ x, Real.exp (f x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal) →
          (∫ x, Real.exp (h x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal) →
          (∫ x in {y : M | v y < u y},
            (Real.exp (f x) + Real.exp (h x)) ∂hω.kahlerVolMeasure ≤
              (hω.kahlerVolMeasure Set.univ).toReal) →
          IsSupDiffNormalized u v →
          oscillationOn u ≤ β₀ → oscillationOn v ≤ β₀ →
          P f → P h →
          ∀ x : M, |u x - v x| ≤
            C_stab * (∫ y, |Real.exp (f y) - Real.exp (h y)| ∂hω.kahlerVolMeasure) ^
              (1 / ((n : ℝ) + 3 + σ_a)) := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  have hn0 : 0 < n := Nat.lt_of_lt_of_le hk1 hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hexp_phi0_pos : 0 < exp_phi0 := by linarith
  have hp_pos : 0 < p := hn_pos.trans hp
  set β₁ : ℝ := 2 * β₀ + 2
  have hβ₁ : 0 < β₁ := by positivity
  obtain ⟨c₀, C_exp0, hc₀_pos, hC_exp0_pos, hexp_int⟩ :=
    exists_gpt_exp_integral_bound hω hn hk1 hkn hχ_closed hχ_inv hχ_nn
  set C_exp : ℝ := C_exp0 * Real.exp (β₁ * M₀)
  have hC_exp_pos : 0 < C_exp := by positivity
  set δ₀ : ℝ := (p - (n : ℝ)) / (p * (n : ℝ))
  have hδ₀_pos : 0 < δ₀ := div_pos (sub_pos.mpr hp) (mul_pos hp_pos hn_pos)
  set C_Y : ℝ := ((Nat.ceil p).factorial : ℝ) * Real.exp 1
  set C_final : ℝ := (2 / c₀) ^ p * (K_orlicz + C_Y * C_exp)
  have hC_final_pos : 0 < C_final := by positivity
  set B₀ : ℝ := (C_mass * C_final) ^ ((1 : ℝ) / p)
  have hB₀_pos : 0 < B₀ := by positivity
  set r₀ : ℝ := min r_cap ((1 / (2 * B₀ * M₀ ^ δ₀)) ^ ((1 : ℝ) / (exp_phi0 * δ₀)))
  have hr₀_pos : 0 < r₀ := lt_min hr_cap (by positivity)
  have hr₀_le_cap : r₀ ≤ r_cap := min_le_left _ _
  have hr₀_lt1 : r₀ < 1 := hr₀_le_cap.trans_lt hr_cap_lt1
  have hr₀_small : B₀ * (M₀ * r₀ ^ exp_phi0) ^ δ₀ ≤ 1 / 2 := by
    have hr₀_le2 : r₀ ≤ (1 / (2 * B₀ * M₀ ^ δ₀)) ^ ((1 : ℝ) / (exp_phi0 * δ₀)) :=
      min_le_right _ _
    have hpow := Real.rpow_le_rpow hr₀_pos.le hr₀_le2 (by positivity : 0 ≤ exp_phi0 * δ₀)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one] at hpow
    rw [Real.mul_rpow hM₀.le (Real.rpow_nonneg hr₀_pos.le _), ← Real.rpow_mul hr₀_pos.le]
    calc B₀ * (M₀ ^ δ₀ * r₀ ^ (exp_phi0 * δ₀))
        = (B₀ * M₀ ^ δ₀) * r₀ ^ (exp_phi0 * δ₀) := by ring
      _ ≤ (B₀ * M₀ ^ δ₀) * (1 / (2 * B₀ * M₀ ^ δ₀)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 1 / 2 := by field_simp [hB₀_pos.ne', hM₀.ne']
  have h2neg_lt1 : (2 : ℝ) ^ (-δ₀) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hδ₀_pos)
  set C_hat : ℝ := (2 * B₀ * M₀ ^ δ₀) / (1 - (2 : ℝ) ^ (-δ₀))
  have hC_hat_pos : 0 < C_hat := div_pos (by positivity) (sub_pos.mpr h2neg_lt1)
  set C_small : ℝ := 3 * β₁ + C_hat
  have hC_small_pos : 0 < C_small := by positivity
  set C_stab : ℝ := max C_small ((2 * β₁) / r₀)
  refine ⟨C_stab, lt_of_lt_of_le hC_small_pos (le_max_left _ _),
    fun t ht0 ht1 u v f h hu_sol hv_sol hf_int hh_int hhalf hnorm hu_osc hv_osc hPf hPh ↦ ?_⟩
  obtain ⟨hu₁_sol, hv₁_sol, hnorm₁, hdiff_eq, _, hu₁_bounds, hv₁_bounds⟩ :=
    shiftBySupOne_properties hω hn χ t k u v f h hu_sol hv_sol hnorm hu_osc hv_osc
  set u₁ := shiftBySupOne u
  set v₁ := shiftBySupOne u - (u - v)
  obtain ⟨hmass_le, horlicz_le, hφ0_bound⟩ :=
    hstep t ht0 ht1 u v f h hu_sol hv_sol hf_int hh_int hhalf hnorm hu_osc hv_osc hPf hPh
  have hsmall_imp : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (∫ y, |Real.exp (f y) - Real.exp (h y)| ∂hω.kahlerVolMeasure ≤ r ^ ((n : ℝ) + 3 + σ_a)) →
      ∀ x : M, |u x - v x| ≤ C_small * r := by
    intro r hr0 hr_le_r₀ hl1
    have hr_le_cap : r ≤ r_cap := hr_le_r₀.trans hr₀_le_cap
    have hr_lt1 : r < 1 := hr_le_r₀.trans_lt hr₀_lt1
    have hφ0_exp : gptSublevelMass hω hn χ t k u₁ v₁ h β₁ r 0 ≤ M₀ * r ^ exp_phi0 := by
      have hsub : gptSublevel u₁ v₁ β₁ r 0 ⊆ gptSublevel u₁ v₁ (β₀ + 2) r 0 := by
        intro x hx
        rw [mem_gptSublevel_iff, gptSurplus_def] at hx ⊢
        nlinarith
      have hct_pos := kHessianMass_pos hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0
      have hVt_pos := kahlerFamilyVol_pos hω hn hχ_closed hχ_inv hχ_nn ht0
      have heh_int : Integrable (fun x : M ↦ Real.exp (((n : ℝ) / (k : ℝ)) * h x))
          hω.kahlerVolMeasure :=
        (Real.continuous_exp.comp (continuous_const.mul h.contMDiff.continuous))
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hmono : gptSublevelMass hω hn χ t k u₁ v₁ h β₁ r 0 ≤
          gptSublevelMass hω hn χ t k u₁ v₁ h (β₀ + 2) r 0 := by
        rw [gptSublevelMass_def, gptSublevelMass_def]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact setIntegral_mono_set heh_int.integrableOn (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
          (Eventually.of_forall hsub)
      exact hmono.trans (hφ0_bound r hr0 hr_le_cap hl1)
    have hφ0_le : gptSublevelMass hω hn χ t k u₁ v₁ h β₁ r 0 ≤ M₀ * r ^ ((n : ℝ) + 1) :=
      hφ0_exp.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hr0 hr_lt1.le hexp_phi0_ge) hM₀.le)
    have hφ0_nn := gptSublevelMass_nonneg hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0 u₁ v₁ h β₁ r 0
    have hAs_rpow : ∀ s : ℝ, 0 ≤ s →
        gptEnergy hω hn χ t k u₁ v₁ h β₁ r s / r ^ (n + 1) ≤ β₁ * M₀ := by
      intro s hs
      have h1 := gptEnergy_le_mul_gptSublevelMass_zero hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0
        u₁ v₁ h hβ₁.le hr0 hr_lt1.le hs
        (fun x ↦ (hu₁_bounds x).2) (fun x ↦ (hv₁_bounds x).1)
      have h2 : gptEnergy hω hn χ t k u₁ v₁ h β₁ r s ≤ (β₁ * M₀) * r ^ (n + 1) := by
        calc gptEnergy hω hn χ t k u₁ v₁ h β₁ r s
            ≤ β₁ * gptSublevelMass hω hn χ t k u₁ v₁ h β₁ r 0 := h1
          _ ≤ β₁ * (M₀ * r ^ ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left hφ0_le hβ₁.le
          _ = (β₁ * M₀) * r ^ (n + 1) := by
                rw [← Real.rpow_natCast r (n + 1)]; push_cast; ring
      rw [div_le_iff₀ (pow_pos hr0 _)]
      exact h2
    have hiter_raw := gpt_energy_le_sublevelMass_rpow hω hn hk1 hkn
      hχ_closed hχ_inv hχ_nn ht0 hc₀_pos hC_exp_pos hC_mass hp hK_orlicz h hmass_le horlicz_le
    have hiter_s : ∀ s s' : ℝ, 0 ≤ s → 0 ≤ s' →
        s' * gptSublevelMass hω hn χ t k u₁ v₁ h β₁ r (s + s') ≤
          B₀ * gptSublevelMass hω hn χ t k u₁ v₁ h β₁ r s ^ (1 + δ₀) := by
      intro s s' hs hs'
      have h1 := mul_gptSublevelMass_add_le_gptEnergy hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0
        u₁ v₁ h β₁ r (s := s) hs'
      have h2 := hexp_int t r s β₁ ht0 ht1 hr0 hr_lt1 hs u₁ v₁ f h hu₁_sol hv₁_sol
      have h3 : ∫ x in gptSublevel u₁ v₁ β₁ r s,
            Real.exp (c₀ * (gptSurplus u₁ v₁ β₁ r s x /
              gptEnergy hω hn χ t k u₁ v₁ h β₁ r s ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
              (((n : ℝ) + 1) / (n : ℝ))) ∂hω.kahlerVolMeasure ≤ C_exp := by
        calc _ ≤ C_exp0 * Real.exp (gptEnergy hω hn χ t k u₁ v₁ h β₁ r s / r ^ (n + 1)) := h2
          _ ≤ C_exp0 * Real.exp (β₁ * M₀) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hAs_rpow s hs)) hC_exp0_pos.le
          _ = C_exp := rfl
      have h4 : gptEnergy hω hn χ t k u₁ v₁ h β₁ r s ≤
          B₀ * gptSublevelMass hω hn χ t k u₁ v₁ h β₁ r s ^ (1 + δ₀) := by
        dsimp only [B₀, C_final, C_Y, δ₀]
        exact hiter_raw u₁ v₁ β₁ r s h3
      exact h1.trans h4
    have hsmall_φ0 : B₀ * gptSublevelMass hω hn χ t k u₁ v₁ h β₁ r 0 ^ δ₀ ≤ 1 / 2 := by
      have h1 : gptSublevelMass hω hn χ t k u₁ v₁ h β₁ r 0 ^ δ₀ ≤
          (M₀ * r₀ ^ exp_phi0) ^ δ₀ := by
        refine Real.rpow_le_rpow hφ0_nn ?_ hδ₀_pos.le
        exact hφ0_exp.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hr0.le hr_le_r₀ hexp_phi0_pos.le) hM₀.le)
      exact (mul_le_mul_of_nonneg_left h1 hB₀_pos.le).trans hr₀_small
    have hvanish := levelset_iteration_vanishes
      (fun s _ ↦ gptSublevelMass_nonneg hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0 u₁ v₁ h β₁ r s)
      (fun _ _ _ hs12 ↦ gptSublevelMass_anti hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0
        u₁ v₁ h β₁ r hs12)
      hB₀_pos hδ₀_pos hsmall_φ0 hiter_s
    set S_inf := 2 * B₀ * gptSublevelMass hω hn χ t k u₁ v₁ h β₁ r 0 ^ δ₀ /
      (1 - (2 : ℝ) ^ (-δ₀))
    have hS_le : S_inf ≤ C_hat * r := by
      have hφ_rpow : gptSublevelMass hω hn χ t k u₁ v₁ h β₁ r 0 ^ δ₀ ≤
          M₀ ^ δ₀ * r := by
        have h1 : gptSublevelMass hω hn χ t k u₁ v₁ h β₁ r 0 ^ δ₀ ≤
            (M₀ * r ^ exp_phi0) ^ δ₀ :=
          Real.rpow_le_rpow hφ0_nn hφ0_exp hδ₀_pos.le
        rw [Real.mul_rpow hM₀.le (Real.rpow_nonneg hr0.le _)] at h1
        have h2 : (r ^ exp_phi0) ^ δ₀ ≤ r := by
          rw [← Real.rpow_mul hr0.le]
          calc r ^ (exp_phi0 * δ₀)
              ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr0 hr_lt1.le hexp_dom
            _ = r := Real.rpow_one r
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      dsimp only [S_inf, C_hat]
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr h2neg_lt1).le
      calc 2 * B₀ * gptSublevelMass hω hn χ t k u₁ v₁ h β₁ r 0 ^ δ₀
          ≤ 2 * B₀ * (M₀ ^ δ₀ * r) := mul_le_mul_of_nonneg_left hφ_rpow (by positivity)
        _ = 2 * B₀ * M₀ ^ δ₀ * r := by ring
    have hsurp_le0 := gptSurplus_nonpos_of_gptSublevelMass_eq_zero hω hn hk1 hkn
      hχ_closed hχ_inv hχ_nn ht0 u₁ v₁ h β₁ r S_inf hvanish
    have hu₁_sub_v₁ : ∀ y : M, u₁ y - v₁ y ≤ C_small * r := fun y ↦ by
      have h1 := hsurp_le0 y
      rw [gptSurplus_def] at h1
      have h2 := (hu₁_bounds y).2
      dsimp only [C_small]
      nlinarith
    have hsup1 : sSup (Set.range fun y : M ↦ u₁ y - v₁ y) ≤ C_small * r := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨y, rfl⟩; exact hu₁_sub_v₁ y
    have hsup2 : sSup (Set.range fun y : M ↦ v₁ y - u₁ y) ≤ C_small * r := by
      rw [IsSupDiffNormalized_def] at hnorm₁; linarith
    intro x
    rw [← hdiff_eq x, abs_le]
    have hbd1 : u₁ x - v₁ x ≤ sSup (Set.range fun y : M ↦ u₁ y - v₁ y) :=
      le_csSup (isCompact_range (u₁.contMDiff.continuous.sub v₁.contMDiff.continuous)).bddAbove
        ⟨x, rfl⟩
    have hbd2 : v₁ x - u₁ x ≤ sSup (Set.range fun y : M ↦ v₁ y - u₁ y) :=
      le_csSup (isCompact_range (v₁.contMDiff.continuous.sub u₁.contMDiff.continuous)).bddAbove
        ⟨x, rfl⟩
    constructor <;> linarith
  set L : ℝ := ∫ y, |Real.exp (f y) - Real.exp (h y)| ∂hω.kahlerVolMeasure
  have hL_nn : 0 ≤ L := integral_nonneg fun _ ↦ abs_nonneg _
  set exp_main : ℝ := (n : ℝ) + 3 + σ_a
  have hexp_pos : 0 < exp_main := by positivity
  intro x
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · rw [← hL0, Real.zero_rpow (by positivity), mul_zero, abs_nonpos_iff]
    by_contra hne
    have hpos : 0 < |u x - v x| := abs_pos.mpr hne
    set r' := min r₀ (|u x - v x| / (2 * C_small))
    have hr'_pos : 0 < r' := lt_min hr₀_pos (by positivity)
    have h1 := hsmall_imp r' hr'_pos (min_le_left _ _)
      (by rw [show L = 0 from hL0.symm]
          exact Real.rpow_nonneg hr'_pos.le _) x
    have h2 : r' ≤ |u x - v x| / (2 * C_small) := min_le_right _ _
    have h3 : C_small * r' ≤ |u x - v x| / 2 := by
      rw [le_div_iff₀ (by norm_num)]; rw [le_div_iff₀ (by positivity)] at h2; linarith
    linarith
  · set r : ℝ := L ^ (1 / exp_main)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hL_pos _
    have hr_pow : r ^ exp_main = L := by
      dsimp only [r]
      rw [← Real.rpow_mul hL_nn, one_div_mul_cancel hexp_pos.ne', Real.rpow_one]
    rcases le_or_gt r r₀ with hr_le | hr_gt
    · calc |u x - v x| ≤ C_small * r := hsmall_imp r hr_pos hr_le hr_pow.ge x
        _ ≤ C_stab * r := mul_le_mul_of_nonneg_right (le_max_left _ _) hr_pos.le
    · have habs_le : |u x - v x| ≤ 2 * β₁ := by
        rw [← hdiff_eq x, abs_le]
        have hu1 := hu₁_bounds x
        have hv1 := hv₁_bounds x
        constructor <;> linarith
      calc |u x - v x| ≤ 2 * β₁ := habs_le
        _ = ((2 * β₁) / r₀) * r₀ := by field_simp [hr₀_pos.ne']
        _ ≤ ((2 * β₁) / r₀) * r := mul_le_mul_of_nonneg_left hr_gt.le (by positivity)
        _ ≤ C_stab * r := mul_le_mul_of_nonneg_right (le_max_right _ _) hr_pos.le

/-- Symmetric unified stability reduction (`main.tex` lines 325–330 & 341–343), choosing
$(u, v, f, h)$ or $(v, u, h, f)$ so $\int_{\{v < u\}} (e^f + e^h)\,d\mu_\omega \le V_\omega$. -/
private theorem gpt_unified_stability [ConnectedSpace M] [Nonempty M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    {β₀ C_mass M₀ K_orlicz p σ_a exp_phi0 r_cap : ℝ}
    (hβ₀ : 0 < β₀) (hC_mass : 0 < C_mass) (hM₀ : 0 < M₀) (hK_orlicz : 0 < K_orlicz)
    (hp : (n : ℝ) < p) (hσ_a : 0 < σ_a) (hr_cap : 0 < r_cap) (hr_cap_lt1 : r_cap < 1)
    (P : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ → Prop)
    (hexp_phi0_ge : (n : ℝ) + 1 ≤ exp_phi0)
    (hexp_dom : 1 ≤ exp_phi0 * ((p - (n : ℝ)) / (p * (n : ℝ))))
    (hstep : ∀ (t : ℝ), 0 < t → t ≤ 1 →
      ∀ (u v f h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        IsKHessianDensitySol hω hn χ t k u f →
        IsKHessianDensitySol hω hn χ t k v h →
        (∫ x, Real.exp (f x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal) →
        (∫ x, Real.exp (h x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal) →
        (∫ x in {y : M | v y < u y},
          (Real.exp (f x) + Real.exp (h x)) ∂hω.kahlerVolMeasure ≤
            (hω.kahlerVolMeasure Set.univ).toReal) →
        IsSupDiffNormalized u v →
        oscillationOn u ≤ β₀ → oscillationOn v ≤ β₀ →
        P f → P h →
        (kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) / kahlerFamilyVol hω hn χ t ≤ C_mass) ∧
        (l1LogLPNorm p (fun x ↦ Real.exp (((n : ℝ) / (k : ℝ)) * h x))
          hω.kahlerVolMeasure ≤ K_orlicz) ∧
        (∀ r : ℝ, 0 < r → r ≤ r_cap →
          (∫ x, |Real.exp (f x) - Real.exp (h x)| ∂hω.kahlerVolMeasure ≤
            r ^ ((n : ℝ) + 3 + σ_a)) →
          gptSublevelMass hω hn χ t k (shiftBySupOne u) (shiftBySupOne u - (u - v)) h
            (β₀ + 2) r 0 ≤ M₀ * r ^ exp_phi0)) :
    ∃ C_stab : ℝ, 0 < C_stab ∧
      ∀ (t : ℝ), 0 < t → t ≤ 1 →
        ∀ (u v f h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
          IsKHessianDensitySol hω hn χ t k u f →
          IsKHessianDensitySol hω hn χ t k v h →
          (∫ x, Real.exp (f x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal) →
          (∫ x, Real.exp (h x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal) →
          IsSupDiffNormalized u v →
          oscillationOn u ≤ β₀ → oscillationOn v ≤ β₀ →
          P f → P h →
          ∀ x : M, |u x - v x| ≤
            C_stab * (∫ y, |Real.exp (f y) - Real.exp (h y)| ∂hω.kahlerVolMeasure) ^
              (1 / ((n : ℝ) + 3 + σ_a)) := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  obtain ⟨C_stab, hC_pos, hord⟩ := gpt_unified_stability_ordered hω hn hk1 hkn
    hχ_closed hχ_inv hχ_nn hβ₀ hC_mass hM₀ hK_orlicz hp hσ_a hr_cap hr_cap_lt1 P
    hexp_phi0_ge hexp_dom hstep
  refine ⟨C_stab, hC_pos, fun t ht0 ht1 u v f h hu_sol hv_sol hf_int hh_int hnorm hu_osc hv_osc
      hPf hPh x ↦ ?_⟩
  let S₁ : Set M := {y : M | v y < u y}
  let S₂ : Set M := {y : M | u y < v y}
  have hS₁_meas : MeasurableSet S₁ :=
    (isOpen_lt v.contMDiff.continuous u.contMDiff.continuous).measurableSet
  have hS₂_meas : MeasurableSet S₂ :=
    (isOpen_lt u.contMDiff.continuous v.contMDiff.continuous).measurableSet
  have hdisj : Disjoint S₁ S₂ :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm (Set.mem_ofPred_eq.mp h1) (Set.mem_ofPred_eq.mp h2)
  have hsum_int : Integrable (fun y : M ↦ Real.exp (f y) + Real.exp (h y)) hω.kahlerVolMeasure :=
    ((Real.continuous_exp.comp f.contMDiff.continuous).add
      (Real.continuous_exp.comp h.contMDiff.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hunion_le :
      (∫ y in S₁, (Real.exp (f y) + Real.exp (h y)) ∂hω.kahlerVolMeasure) +
        (∫ y in S₂, (Real.exp (f y) + Real.exp (h y)) ∂hω.kahlerVolMeasure) ≤
      2 * (hω.kahlerVolMeasure Set.univ).toReal := by
    rw [← setIntegral_union hdisj hS₂_meas hsum_int.integrableOn hsum_int.integrableOn]
    have h1 := setIntegral_le_integral (s := S₁ ∪ S₂) hsum_int (ae_of_all _ fun _ ↦ by positivity)
    have hadd : (∫ x : M, Real.exp (f x) + Real.exp (h x) ∂hω.kahlerVolMeasure) =
        (∫ x : M, Real.exp (f x) ∂hω.kahlerVolMeasure) +
          ∫ x : M, Real.exp (h x) ∂hω.kahlerVolMeasure :=
      integral_add
        ((Real.continuous_exp.comp f.contMDiff.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((Real.continuous_exp.comp h.contMDiff.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    linarith
  rcases le_or_gt (∫ y in S₁, (Real.exp (f y) + Real.exp (h y)) ∂hω.kahlerVolMeasure)
      ((hω.kahlerVolMeasure Set.univ).toReal) with h1 | h1
  · exact hord t ht0 ht1 u v f h hu_sol hv_sol hf_int hh_int h1 hnorm hu_osc hv_osc hPf hPh x
  · have h2 : ∫ y in S₂, (Real.exp (h y) + Real.exp (f y)) ∂hω.kahlerVolMeasure ≤
        (hω.kahlerVolMeasure Set.univ).toReal := by
      have heq : (∫ y in S₂, (Real.exp (h y) + Real.exp (f y)) ∂hω.kahlerVolMeasure) =
          ∫ y in S₂, (Real.exp (f y) + Real.exp (h y)) ∂hω.kahlerVolMeasure := by
        refine setIntegral_congr_fun hS₂_meas fun _ _ ↦ add_comm _ _
      rw [heq]; linarith
    have hswap :=
      hord t ht0 ht1 v u h f hv_sol hu_sol hh_int hf_int h2 hnorm.symm hv_osc hu_osc hPh hPf x
    have hl1_eq : (∫ y, |Real.exp (h y) - Real.exp (f y)| ∂hω.kahlerVolMeasure) =
        ∫ y, |Real.exp (f y) - Real.exp (h y)| ∂hω.kahlerVolMeasure := by
      refine integral_congr_ae (ae_of_all _ fun _ ↦ abs_sub_comm _ _)
    rwa [abs_sub_comm, hl1_eq] at hswap

/-- Shared Lemma 1 sublevel integral bound on `gptSublevel u₁ v₁ (β₀ + 2) r 0`
from smooth solvability of the smoothed auxiliary density `e^{h̃}`. -/
private theorem gptSublevel_exp_le_of_kolodziej_solvable [Nonempty M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    {t β₀ σ_a r : ℝ} (ht0 : 0 < t) (hβ₀ : 0 < β₀) (hσ_a : 0 < σ_a)
    (hr0 : 0 < r) (hr_half : r ≤ 1 / 2) (hr_b0 : r ≤ kolodziejB0 k)
    (hr_vol : r ≤ (1 / 5 : ℝ) * (hω.kahlerVolMeasure Set.univ).toReal)
    (u v f h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hu_sol : IsKHessianDensitySol hω hn χ t k u f)
    (hv_sol : IsKHessianDensitySol hω hn χ t k v h)
    (hh_int : ∫ x, Real.exp (h x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal)
    (hhalf : ∫ x in {y : M | v y < u y},
      (Real.exp (f x) + Real.exp (h x)) ∂hω.kahlerVolMeasure ≤
        (hω.kahlerVolMeasure Set.univ).toReal)
    (hnorm : IsSupDiffNormalized u v)
    (hu_osc : oscillationOn u ≤ β₀) (hv_osc : oscillationOn v ≤ β₀)
    (hl1 : ∫ x, |Real.exp (f x) - Real.exp (h x)| ∂hω.kahlerVolMeasure ≤
      r ^ ((n : ℝ) + 3 + σ_a))
    (hsolve_htilde : ∀ htilde : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x : M, (1 / 20 : ℝ) * Real.exp (h x) ≤ Real.exp (htilde x)) →
      (∀ x : M, Real.exp (htilde x) ≤ 3 * Real.exp (h x)) →
      (∫ x, Real.exp (htilde x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal) →
      ∃ ρ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
        IsKHessianDensitySol hω hn χ t k ρ htilde ∧
        (∀ x : M, -(β₀ + 2) ≤ ρ x) ∧ (∀ x : M, ρ x ≤ 0)) :
    ∫ x in gptSublevel (shiftBySupOne u) (shiftBySupOne u - (u - v)) (β₀ + 2) r 0,
        Real.exp (h x) ∂hω.kahlerVolMeasure ≤
      kolodziejConst k * r ^ ((n : ℝ) + σ_a) := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  obtain ⟨hu₁_sol, hv₁_sol, _, _, hsub_eq, hu₁_bounds, _⟩ :=
    shiftBySupOne_properties hω hn χ t k u v f h hu_sol hv_sol hnorm hu_osc hv_osc
  set u₁ := shiftBySupOne u
  set v₁ := shiftBySupOne u - (u - v)
  set β₁ : ℝ := β₀ + 2
  have hβ₁ : 0 < β₁ := by positivity
  have hr_lt1 : r < 1 := by linarith
  have hl1_fifth : ∫ x, |Real.exp (f x) - Real.exp (h x)| ∂hω.kahlerVolMeasure ≤
      (1 / 5 : ℝ) * (hω.kahlerVolMeasure Set.univ).toReal := by
    have hexp_ge1 : (1 : ℝ) ≤ (n : ℝ) + 3 + σ_a := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have hr_pow_le : r ^ ((n : ℝ) + 3 + σ_a) ≤ r := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hr0 hr_lt1.le hexp_ge1
    exact hl1.trans (hr_pow_le.trans hr_vol)
  have hhalf₁ : ∫ x in {y : M | v₁ y < u₁ y},
      (Real.exp (f x) + Real.exp (h x)) ∂hω.kahlerVolMeasure ≤
        (hω.kahlerVolMeasure Set.univ).toReal := by
    simpa only [hsub_eq] using hhalf
  have hE₀_le := integral_exp_sublevel0_le hω u₁ v₁ f h hhalf₁ hl1_fifth
  obtain ⟨htilde, hhtilde_lo, hhtilde_hi, hhtilde_gap, hhtilde_int⟩ :=
    exists_kolodziej_smoothed_density hω u₁ v₁ h hr0 hh_int hE₀_le
  obtain ⟨ρ, hρ_sol, hρ_lo, hρ_hi⟩ := hsolve_htilde htilde hhtilde_lo hhtilde_hi hhtilde_int
  have hl1_γ : ∫ x, |Real.exp (f x) - Real.exp (h x)| ∂hω.kahlerVolMeasure ≤
      r ^ σ_a * r ^ (n + 3) := by
    have hsplit : r ^ ((n : ℝ) + 3 + σ_a) = r ^ σ_a * r ^ (n + 3) := by
      have heq : (n : ℝ) + 3 + σ_a = σ_a + ((n + 3 : ℕ) : ℝ) := by push_cast; ring
      rw [heq, Real.rpow_add hr0, Real.rpow_natCast]
    rwa [hsplit] at hl1
  have hkol := kolodziej_sublevel_exp_integral_bound hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0
    hr0 hr_half hr_b0 u₁ v₁ ρ f h htilde hu₁_sol hv₁_sol hρ_sol
    (fun x ↦ (hu₁_bounds x).1) (fun x ↦ (hu₁_bounds x).2) hρ_lo hρ_hi hhtilde_gap hl1_γ
  have hsub_kol : gptSublevel u₁ v₁ β₁ r 0 ⊆ kolodziejSublevel u₁ v₁ β₁ r 2 := by
    intro x hx
    change v₁ x ≤ (1 - r) * u₁ x - 3 * β₁ * r - 0 at hx
    change v₁ x ≤ u₁ x - (2 : ℕ) * β₁ * r
    push_cast
    have h1 := (hu₁_bounds x).1
    nlinarith
  have heh_int : Integrable (fun x : M ↦ Real.exp (h x)) hω.kahlerVolMeasure :=
    (Real.continuous_exp.comp h.contMDiff.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_le :
      ∫ x in gptSublevel u₁ v₁ β₁ r 0, Real.exp (h x) ∂hω.kahlerVolMeasure ≤
        ∫ x in kolodziejSublevel u₁ v₁ β₁ r 2, Real.exp (h x) ∂hω.kahlerVolMeasure :=
    setIntegral_mono_set heh_int.integrableOn (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      (Eventually.of_forall hsub_kol)
  have hrpow_eq : kolodziejConst k * r ^ σ_a * r ^ n = kolodziejConst k * r ^ ((n : ℝ) + σ_a) := by
    rw [← Real.rpow_natCast r n, mul_assoc, ← Real.rpow_add hr0]; ring_nf
  exact hint_le.trans (hkol.trans_eq hrpow_eq)

private lemma r_cap_bounds {r b c : ℝ} (hr : r ≤ min (1 / 2) (min b c)) :
    r ≤ 1 / 2 ∧ r ≤ b ∧ r ≤ c :=
  ⟨hr.trans (min_le_left _ _),
   hr.trans ((min_le_right _ _).trans (min_le_left _ _)),
   hr.trans ((min_le_right _ _).trans (min_le_right _ _))⟩

/-- **Theorem 1, Case I** ($k = n$, $t \in (0, 1]$, $p_1 > n$):
uniform stability estimate for degenerating complex Monge–Ampère equations
$$\sup_M |u_t - v_t| \le C \|e^f - e^h\|_{L^1(\omega^n)}^{1/(n + 3 + \sigma_1)}$$
independent of $t \in (0, 1]$. -/
theorem thm_main_caseI [ConnectedSpace M] [Nonempty M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    {p1 K β₀ : ℝ} (hp1 : (n : ℝ) < p1) (hK : 0 < K) (hβ₀ : 1 < β₀)
    (hosc : HasCaseIOscBound hω hn χ p1 (3 ^ (p1 + 1) * K) β₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (t : ℝ), 0 < t → t ≤ 1 →
        ∀ (u v f h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
          IsKHessianDensitySol hω hn χ t n u f →
          IsKHessianDensitySol hω hn χ t n v h →
          (∫ x, Real.exp (f x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal) →
          (∫ x, Real.exp (h x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal) →
          l1LogLPNorm p1 (fun x ↦ Real.exp (f x)) hω.kahlerVolMeasure ≤ K →
          l1LogLPNorm p1 (fun x ↦ Real.exp (h x)) hω.kahlerVolMeasure ≤ K →
          IsSupDiffNormalized u v →
          ∀ x : M, |u x - v x| ≤
            C * (∫ y, |Real.exp (f y) - Real.exp (h y)| ∂hω.kahlerVolMeasure) ^
              (1 / ((n : ℝ) + 3 + sigma1 p1 n)) := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  let _ : Measure.IsOpenPosMeasure hω.kahlerVolMeasure := hω.isOpenPosMeasure_kahlerVolMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hp1_pos : 0 < p1 := hn_pos.trans hp1
  have hσ1_pos : 0 < sigma1 p1 n := sigma1_pos hn0 hp1
  have hd1_pos : 0 < delta1 p1 n := delta1_pos hn0 hp1
  have hd1_lt : delta1 p1 n < 1 / (n : ℝ) := delta1_lt_inv_n hn0 hp1
  have hσ1_gt1 : 1 < sigma1 p1 n := by
    have h1 : (n : ℝ) < 1 / delta1 p1 n := by
      rw [lt_div_iff₀ hd1_pos]
      have h2 := (lt_div_iff₀ hn_pos).mp hd1_lt
      linarith
    rw [sigma1_def]; linarith
  set Vω : ℝ := (hω.kahlerVolMeasure Set.univ).toReal
  have hVω_pos : 0 < Vω :=
    ENNReal.toReal_pos hω.kahlerVolMeasure_univ_pos.ne' (measure_ne_top _ _)
  set r_cap : ℝ := min (1 / 2) (min (kolodziejB0 n) ((1 / 5 : ℝ) * Vω))
  have hr_cap_pos : 0 < r_cap :=
    lt_min (by norm_num) (lt_min (kolodziejB0_pos hn0) (by positivity))
  have hr_cap_lt1 : r_cap < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set C_mass : ℝ := 1 / Vω
  set M₀ : ℝ := kolodziejConst n / Vω
  have hC_mass_pos : 0 < C_mass := by positivity
  have hM₀_pos : 0 < M₀ := div_pos (kolodziejConst_pos hn0) hVω_pos
  let P : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ → Prop :=
    fun g ↦ l1LogLPNorm p1 (fun x ↦ Real.exp (g x)) hω.kahlerVolMeasure ≤ K
  obtain ⟨C_stab, hC_stab_pos, hmain⟩ := by
    refine gpt_unified_stability hω hn hn0 le_rfl
      hχ_closed hχ_inv hχ_nn (by linarith : 0 < β₀) hC_mass_pos hM₀_pos hK hp1 hσ1_pos
      (exp_phi0 := (n : ℝ) + sigma1 p1 n)
      hr_cap_pos hr_cap_lt1 P
      (by linarith : (n : ℝ) + 1 ≤ (n : ℝ) + sigma1 p1 n)
      (by
        rw [sigma1_def, ← delta1_def]
        have heq : (1 / delta1 p1 n - (n : ℝ) + 1 + (n : ℝ)) * delta1 p1 n =
            1 + delta1 p1 n := by
          field_simp [hd1_pos.ne']; ring
        linarith) ?_
    intro t ht0 ht1 u v f h hu_sol hv_sol hf_int hh_int hhalf hnorm hu_osc hv_osc _ hh_K
    have hmass_eq :
        kHessianMass hω hn χ t n ^ ((n : ℝ) / (n : ℝ)) / kahlerFamilyVol hω hn χ t = C_mass := by
      have hVt_pos := kahlerFamilyVol_pos hω hn hχ_closed hχ_inv hχ_nn ht0
      rw [div_self hn_pos.ne', Real.rpow_one, kHessianMass_n_eq_kahlerFamilyVol]
      dsimp only [C_mass, Vω]; field_simp [hVt_pos.ne', hVω_pos.ne']
    have horlicz_h : l1LogLPNorm p1 (fun x ↦ Real.exp (((n : ℝ) / (n : ℝ)) * h x))
        hω.kahlerVolMeasure ≤ K := by
      rw [div_self hn_pos.ne']; simpa using hh_K
    refine ⟨hmass_eq.le, horlicz_h, fun r hr0 hr_le hl1 ↦ ?_⟩
    have hkol_exp := gptSublevel_exp_le_of_kolodziej_solvable hω hn hn0 le_rfl
      hχ_closed hχ_inv hχ_nn ht0 (by linarith) hσ1_pos hr0
      (r_cap_bounds hr_le).1 (r_cap_bounds hr_le).2.1 (r_cap_bounds hr_le).2.2
      u v f h hu_sol hv_sol hh_int hhalf hnorm hu_osc hv_osc hl1
      (fun htilde _ hhtilde_hi hhtilde_int ↦ by
        have hωt := isKahler_degeneratingForm hχ_closed hχ_inv hχ_nn hω ht0
        have hct_pos := kHessianMass_pos hω hn hn0 le_rfl hχ_closed hχ_inv hχ_nn ht0
        let F_htilde : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
          ⟨fun x ↦ kHessianMass hω hn χ t n * Real.exp (htilde x),
            contMDiff_const.mul (Real.contDiff_exp.contMDiff.comp htilde.contMDiff)⟩
        have hF_int : ∫ x, F_htilde x ∂hω.kahlerVolMeasure =
            ∫ x, wedgePowerRatio hω hn (degeneratingForm χ «ω» t) n x ∂hω.kahlerVolMeasure := by
          change ∫ x, kHessianMass hω hn χ t n * Real.exp (htilde x) ∂hω.kahlerVolMeasure = _
          rw [integral_const_mul, hhtilde_int, kHessianMass_def]
          exact div_mul_cancel₀ _ hVω_pos.ne'
        obtain ⟨ρ, hρ_kpos, hρ_sup, hρ_ma⟩ :=
          twistedKHessianSolvable_n hω hn hn0 hωt F_htilde
            (fun _ ↦ mul_pos hct_pos (Real.exp_pos _)) hF_int
        have hρ_sol : IsKHessianDensitySol hω hn χ t n ρ htilde := ⟨hρ_kpos, hρ_ma⟩
        have hhtilde_orlicz := l1LogLPNorm_exp_smoothed_le hω hp1_pos.le h htilde hhtilde_hi hh_K
        have hρ_osc := hosc t ht0 ht1 ρ htilde hρ_sol hhtilde_int hhtilde_orlicz
        have hρ_bdd : BddAbove (Set.range ρ) ∧ BddBelow (Set.range ρ) :=
          ⟨(isCompact_range ρ.contMDiff.continuous).bddAbove,
           (isCompact_range ρ.contMDiff.continuous).bddBelow⟩
        refine ⟨ρ, hρ_sol, fun x ↦ ?_, fun x ↦ ?_⟩
        · have h1 := le_csSup hρ_bdd.1 ⟨x, rfl⟩
          have h2 := csInf_le hρ_bdd.2 ⟨x, rfl⟩
          rw [oscillationOn_def] at hρ_osc
          linarith
        · have h1 := le_csSup hρ_bdd.1 ⟨x, rfl⟩
          linarith)
    rw [gptSublevelMass_def]
    rw [hmass_eq, div_self hn_pos.ne']
    simp only [one_mul]
    exact (mul_le_mul_of_nonneg_left hkol_exp hC_mass_pos.le).trans_eq
      (by dsimp only [M₀, C_mass]; ring)
  refine ⟨C_stab, hC_stab_pos,
    fun t ht0 ht1 u v f h hu_sol hv_sol hf_int hh_int hf_K hh_K hnorm x ↦ ?_⟩
  have h1_le_3p : (1 : ℝ) ≤ 3 ^ (p1 + 1) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hu_osc := hosc t ht0 ht1 u f hu_sol hf_int
    (hf_K.trans (le_mul_of_one_le_left hK.le h1_le_3p))
  have hv_osc := hosc t ht0 ht1 v h hv_sol hh_int
    (hh_K.trans (le_mul_of_one_le_left hK.le h1_le_3p))
  exact hmain t ht0 ht1 u v f h hu_sol hv_sol hf_int hh_int hnorm hu_osc hv_osc hf_K hh_K x

omit [T2Space M] in
/-- Hölder interpolation from $L^1(E_2)$ and $L^{p_a}(M)$ ($p_a > n/k > 1$) to $L^{n/k}(E_2)$
(`main.tex` lines 483–515, Cases II & III). -/
private theorem rpow_nk_sublevel_integral_le_of_lp
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {p_a K M_kol r σ_a : ℝ}
    (hp_a : (n : ℝ) / (k : ℝ) < p_a) (_hK : 0 < K) (hM_kol : 0 < M_kol) (hr0 : 0 < r)
    (Ω : Set M) (_hΩ_meas : MeasurableSet Ω)
    (h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hL1_le : ∫ x in Ω, Real.exp (h x) ∂hω.kahlerVolMeasure ≤ M_kol * r ^ ((n : ℝ) + σ_a))
    (hLp_le : lpDensityNorm p_a (fun x ↦ Real.exp (h x)) hω.kahlerVolMeasure ≤ K) :
    ∫ x in Ω, Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure ≤
      (M_kol * r ^ ((n : ℝ) + σ_a)) ^ (1 / q2 p_a n k) *
        (K ^ p_a) ^ (1 - 1 / q2 p_a n k) := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_lt_n : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
  have hnk_gt1 : 1 < (n : ℝ) / (k : ℝ) := (one_lt_div hk_pos).mpr hk_lt_n
  have hp_gt1 : 1 < p_a := hnk_gt1.trans hp_a
  have hp_pos : 0 < p_a := zero_lt_one.trans hp_gt1
  set r_H : ℝ := q2 p_a n k
  have hr_H_gt1 : 1 < r_H := q2_gt_one hk1 hkn hp_a
  set q_H : ℝ := (k : ℝ) * (p_a - 1) / ((n : ℝ) - (k : ℝ))
  have hq_H_gt1 : 1 < q_H := by
    dsimp only [q_H]
    rw [one_lt_div (sub_pos.mpr hk_lt_n)]
    have h1 := (div_lt_iff₀ hk_pos).mp hp_a
    nlinarith
  have hpq : r_H.HolderConjugate q_H := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr_H_gt1, ?_⟩
    dsimp only [r_H, q_H]; rw [q2_def]
    field_simp [hk_pos.ne', (sub_pos.mpr hk_lt_n).ne', (sub_pos.mpr hp_gt1).ne',
      (sub_pos.mpr hp_a).ne']
    ring
  have h1_sub_inv : 1 - 1 / r_H = 1 / q_H := by
    have := hpq.inv_add_inv_eq_one
    ring_nf at this ⊢
    linarith
  have heh_cont : Continuous (fun x : M ↦ Real.exp (h x)) :=
    Real.continuous_exp.comp h.contMDiff.continuous
  let μ_Ω : Measure M := hω.kahlerVolMeasure.restrict Ω
  let f1 : M → ℝ := fun x ↦ Real.exp (h x) ^ (1 / r_H)
  let f2 : M → ℝ := fun x ↦ Real.exp (h x) ^ (p_a / q_H)
  have hf1_cont : Continuous f1 := heh_cont.rpow_const fun _ ↦ Or.inr (by positivity)
  have hf2_cont : Continuous f2 := heh_cont.rpow_const fun _ ↦ Or.inr (by positivity)
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ_Ω) hpq
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (Real.exp_nonneg _) _)
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (Real.exp_nonneg _) _)
    (MeasureTheory.memLp_of_bounded
      (ae_of_all _ fun x ↦ ⟨Real.rpow_nonneg (Real.exp_nonneg _) _,
        le_csSup (isCompact_range hf1_cont).bddAbove ⟨x, rfl⟩⟩)
      hf1_cont.aestronglyMeasurable _)
    (MeasureTheory.memLp_of_bounded
      (ae_of_all _ fun x ↦ ⟨Real.rpow_nonneg (Real.exp_nonneg _) _,
        le_csSup (isCompact_range hf2_cont).bddAbove ⟨x, rfl⟩⟩)
      hf2_cont.aestronglyMeasurable _)
  have hlhs_eq :
      (∫ x, Real.exp (h x) ^ (1 / r_H) * Real.exp (h x) ^ (p_a / q_H) ∂μ_Ω) =
        ∫ x in Ω, Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← Real.rpow_add (Real.exp_pos _), ← Real.exp_mul]
    congr 1
    have hexp : 1 / r_H + p_a / q_H = (n : ℝ) / (k : ℝ) := by
      dsimp only [r_H, q_H]; rw [q2_def]
      field_simp [hk_pos.ne', (sub_pos.mpr hk_lt_n).ne', (sub_pos.mpr hp_gt1).ne',
        (sub_pos.mpr hp_a).ne']
      ring
    rw [hexp]; ring
  have hrhs1 :
      (∫ x, (Real.exp (h x) ^ (1 / r_H)) ^ r_H ∂μ_Ω) ^ (1 / r_H) ≤
        (M_kol * r ^ ((n : ℝ) + σ_a)) ^ (1 / r_H) := by
    refine Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.rpow_nonneg (Real.exp_nonneg _) _) _)
      ?_ (by positivity)
    have heq : (∫ x, (Real.exp (h x) ^ (1 / r_H)) ^ r_H ∂μ_Ω) =
        ∫ x in Ω, Real.exp (h x) ∂hω.kahlerVolMeasure := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← Real.rpow_mul (Real.exp_nonneg _), one_div_mul_cancel (by positivity), Real.rpow_one]
    rwa [heq]
  have hrhs2 :
      (∫ x, (Real.exp (h x) ^ (p_a / q_H)) ^ q_H ∂μ_Ω) ^ (1 / q_H) ≤
        (K ^ p_a) ^ (1 / q_H) := by
    refine Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.rpow_nonneg (Real.exp_nonneg _) _) _)
      ?_ (by positivity)
    have heq : (∫ x, (Real.exp (h x) ^ (p_a / q_H)) ^ q_H ∂μ_Ω) =
        ∫ x in Ω, |Real.exp (h x)| ^ p_a ∂hω.kahlerVolMeasure := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [abs_of_pos (Real.exp_pos _), ← Real.rpow_mul (Real.exp_nonneg _),
        div_mul_cancel₀ _ (by positivity)]
    rw [heq]
    have hint_pa : ∫ x, |Real.exp (h x)| ^ p_a ∂hω.kahlerVolMeasure ≤ K ^ p_a := by
      rw [lpDensityNorm_def] at hLp_le
      have hnn : 0 ≤ ∫ x, |Real.exp (h x)| ^ p_a ∂hω.kahlerVolMeasure :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hLp_le hp_pos.le
      rwa [← Real.rpow_mul hnn, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
    exact (setIntegral_le_integral
      ((heh_cont.abs.rpow_const fun _ ↦ Or.inr hp_pos.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).trans hint_pa
  rw [hlhs_eq] at hholder
  rw [h1_sub_inv]
  exact hholder.trans (mul_le_mul hrhs1 hrhs2
    (Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (Real.rpow_nonneg (Real.exp_nonneg _) _) _) _)
    (Real.rpow_nonneg (by positivity) _))

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Scaling of the normalized wedge-power ratio $F_k(t \alpha) = t^k F_k(\alpha)$. -/
private theorem wedgePowerRatio_smul {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hkn : k ≤ n)
    (α : SmoothTwoForm 𝓘(ℝ, E) M) (t : ℝ) (x : M) :
    wedgePowerRatio hω hn (t • α) k x = t ^ k * wedgePowerRatio hω hn α k x := by
  have hzero_term : ∀ (s : ℝ), ∀ r ∈ Finset.range (k + 1), r ≠ k →
      (k.choose r : ℝ) * s ^ r *
        kahlerFormRatio hω hn
          (mixedBinomTopForm «ω» (0 : SmoothTwoForm 𝓘(ℝ, E) M) α hkn r) x = 0 := by
    intro s r hr hrk
    have hr_lt : r < k := by have := Finset.mem_range.mp hr; omega
    obtain ⟨m, hm⟩ : ∃ m, k - r = m + 1 := ⟨k - r - 1, by omega⟩
    have h0 : (0 : SmoothTwoForm 𝓘(ℝ, E) M).wedgePow (k - r) = 0 := by
      rw [hm, SmoothForm.wedgePow_succ]
      ext y v
      simp
    have hm0 : mixedBinomTopForm «ω» (0 : SmoothTwoForm 𝓘(ℝ, E) M) α hkn r = 0 := by
      simp [mixedBinomTopForm_def, hr_lt.le, h0, LinearEquiv.map_zero]
    have hz : kahlerFormRatio hω hn (0 : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) x = 0 := by
      rw [kahlerFormRatio_def, TauCeti.BandoMabuchi.topFormRatio_def]
      change (n.factorial : ℝ)⁻¹ * (0 / _) = 0
      simp
    rw [hm0, hz, mul_zero]
  have h1 : wedgePowerRatio hω hn (t • α) k x =
      t ^ k * kahlerFormRatio hω hn
        (mixedBinomTopForm «ω» (0 : SmoothTwoForm 𝓘(ℝ, E) M) α hkn k) x := by
    have h := wedgePowerRatio_add_smul_eq_sum hω hn hkn (0 : SmoothTwoForm 𝓘(ℝ, E) M) α t x
    rw [zero_add] at h
    rw [h, Finset.sum_eq_single k (hzero_term t)
      (fun hk_mem ↦ False.elim (hk_mem (Finset.mem_range.mpr (Nat.lt_succ_self k))))]
    simp
  have h2 : wedgePowerRatio hω hn α k x =
      kahlerFormRatio hω hn (mixedBinomTopForm «ω» (0 : SmoothTwoForm 𝓘(ℝ, E) M) α hkn k) x := by
    have h := wedgePowerRatio_add_smul_eq_sum hω hn hkn (0 : SmoothTwoForm 𝓘(ℝ, E) M) α 1 x
    rw [zero_add, one_smul] at h
    rw [h, Finset.sum_eq_single k (hzero_term 1)
      (fun hk_mem ↦ False.elim (hk_mem (Finset.mem_range.mpr (Nat.lt_succ_self k))))]
    simp
  rw [h1, h2]

/-- **Theorem 1, Case II** ($1 \le k < n$, $\chi = 0$, $t = 1$, $p_2 > n/k$):
uniform stability estimate for complex $k$-Hessian equations on $(M, \omega)$
$$\sup_M |u - v| \le C \|e^f - e^h\|_{L^1(\omega^n)}^{1/(n + 3 + \sigma_2)}.$$ -/
theorem thm_main_caseII [ConnectedSpace M] [Nonempty M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k < n)
    {p2 K β₀ : ℝ} (hp2 : (n : ℝ) / (k : ℝ) < p2) (hK : 0 < K) (hβ₀ : 1 < β₀)
    (hsolv : TwistedKHessianSolvable hω hn k «ω»)
    (hosc : HasCaseIIOscBound hω hn k p2 (3 * K) β₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u v f h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        IsKHessianDensitySol hω hn 0 1 k u f →
        IsKHessianDensitySol hω hn 0 1 k v h →
        (∫ x, Real.exp (f x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal) →
        (∫ x, Real.exp (h x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal) →
        lpDensityNorm p2 (fun x ↦ Real.exp (f x)) hω.kahlerVolMeasure ≤ K →
        lpDensityNorm p2 (fun x ↦ Real.exp (h x)) hω.kahlerVolMeasure ≤ K →
        IsSupDiffNormalized u v →
        ∀ x : M, |u x - v x| ≤
          C * (∫ y, |Real.exp (f y) - Real.exp (h y)| ∂hω.kahlerVolMeasure) ^
            (1 / ((n : ℝ) + 3 + sigma2 p2 n k)) := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  let _ : Measure.IsOpenPosMeasure hω.kahlerVolMeasure := hω.isOpenPosMeasure_kahlerVolMeasure
  have hn0 : 0 < n := Nat.lt_of_lt_of_le hk1 hkn.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hp2_pos : 0 < p2 := (div_pos hn_pos hk_pos).trans hp2
  have hσ2_pos : 0 < sigma2 p2 n k := sigma2_pos hk1 hkn hp2
  have hq2_gt1 : 1 < q2 p2 n k := q2_gt_one hk1 hkn hp2
  set Vω : ℝ := (hω.kahlerVolMeasure Set.univ).toReal
  have hVω_pos : 0 < Vω :=
    ENNReal.toReal_pos hω.kahlerVolMeasure_univ_pos.ne' (measure_ne_top _ _)
  set p_exp : ℝ := (n : ℝ) ^ 2 + (n : ℝ)
  have hp_gt_n : (n : ℝ) < p_exp := by dsimp only [p_exp]; nlinarith
  set K_orlicz : ℝ :=
    (1 + (((n : ℝ) ^ 2 + (n : ℝ)) / ((p2 - (n : ℝ) / (k : ℝ)) / ((n : ℝ) / (k : ℝ))))) ^
      ((n : ℝ) ^ 2 + (n : ℝ)) *
      (2 : ℝ) ^ ((p2 - (n : ℝ) / (k : ℝ)) / ((n : ℝ) / (k : ℝ))) * (Vω + 2 * K ^ p2) + 1
  have hK_orlicz_pos : 0 < K_orlicz := by
    have := sub_pos.mpr hp2; positivity
  set C_mass : ℝ := 1 / Vω
  have hC_mass_pos : 0 < C_mass := by positivity
  set M₀ : ℝ := C_mass *
    (kolodziejConst k ^ (1 / q2 p2 n k) * (K ^ p2) ^ (1 - 1 / q2 p2 n k))
  have hM₀_pos : 0 < M₀ := by
    have := kolodziejConst_pos hk1; positivity
  set r_cap : ℝ := min (1 / 2) (min (kolodziejB0 k) ((1 / 5 : ℝ) * Vω))
  have hr_cap_pos : 0 < r_cap :=
    lt_min (by norm_num) (lt_min (kolodziejB0_pos hk1) (by positivity))
  have hr_cap_lt1 : r_cap < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let P : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ → Prop :=
    fun g ↦ lpDensityNorm p2 (fun x ↦ Real.exp (g x)) hω.kahlerVolMeasure ≤ K
  have h0_inv : (0 : SmoothTwoForm 𝓘(ℝ, E) M).Invariant
      (SmoothAlmostComplexStructure.ofComplexManifold E M) := by
    simpa using hω.invariant.smul (0 : ℝ)
  obtain ⟨C_stab, hC_stab_pos, hmain⟩ := by
    refine gpt_unified_stability hω hn hk1 hkn.le
      SmoothForm.isClosed_zero h0_inv (fun _ _ ↦ by simp)
      (by linarith : 0 < β₀) hC_mass_pos hM₀_pos hK_orlicz_pos hp_gt_n hσ2_pos
      (exp_phi0 := (n : ℝ) + 1)
      hr_cap_pos hr_cap_lt1 P le_rfl
      (by
        dsimp only [p_exp]
        have heq : ((n : ℝ) + 1) *
            (((n : ℝ) ^ 2 + (n : ℝ) - (n : ℝ)) / (((n : ℝ) ^ 2 + (n : ℝ)) * (n : ℝ))) = 1 := by
          field_simp [hn_pos.ne', hn1_pos.ne']; ring
        exact heq.ge) ?_
    intro t ht0 ht1 u v f h hu_sol hv_sol hf_int hh_int hhalf hnorm hu_osc hv_osc _ hh_K
    have hωt_eq : degeneratingForm (0 : SmoothTwoForm 𝓘(ℝ, E) M) «ω» t = t • «ω» := by
      simp [degeneratingForm_def]
    have hmass_t : kHessianMass hω hn 0 t k = t ^ k := by
      rw [kHessianMass_def, hωt_eq]
      have hpt : ∀ x : M, wedgePowerRatio hω hn (t • «ω») k x = t ^ k := fun x ↦ by
        rw [wedgePowerRatio_smul hω hn hkn.le «ω» t x,
          wedgePowerRatio_self hω hn hkn.le, mul_one]
      simp_rw [hpt, integral_const, measureReal_def, smul_eq_mul]
      exact mul_div_cancel_left₀ _ hVω_pos.ne'
    have hvol_t : kahlerFamilyVol hω hn 0 t = t ^ n * Vω := by
      rw [kahlerFamilyVol_def, hωt_eq]
      have hpt : ∀ x : M, hω.maRatio (t • «ω») hn x = t ^ n := fun x ↦ by
        rw [← wedgePowerRatio_n_eq_maRatio, wedgePowerRatio_smul hω hn le_rfl «ω» t x,
          wedgePowerRatio_self hω hn le_rfl, mul_one]
      simp_rw [hpt, integral_const, measureReal_def, smul_eq_mul, mul_comm]
      rfl
    have hmass_le :
        kHessianMass hω hn 0 t k ^ ((n : ℝ) / (k : ℝ)) / kahlerFamilyVol hω hn 0 t ≤ C_mass := by
      rw [hmass_t, hvol_t, ← Real.rpow_natCast t k, ← Real.rpow_mul ht0.le,
        mul_div_cancel₀ _ hk_pos.ne', Real.rpow_natCast, div_mul_eq_div_div,
        div_self (pow_pos ht0 n).ne', one_div]
      exact (one_div Vω).ge
    have horlicz_h := l1LogLPNorm_rpow_le_of_lpDensityNorm hω hk1 hkn.le hp2 hK h hh_K
    refine ⟨hmass_le, horlicz_h, fun r hr0 hr_le hl1 ↦ ?_⟩
    have hkol_exp := gptSublevel_exp_le_of_kolodziej_solvable hω hn hk1 hkn.le
      SmoothForm.isClosed_zero h0_inv (fun _ _ ↦ by simp)
      ht0 (by linarith) hσ2_pos hr0
      (r_cap_bounds hr_le).1 (r_cap_bounds hr_le).2.1 (r_cap_bounds hr_le).2.2
      u v f h hu_sol hv_sol hh_int hhalf hnorm hu_osc hv_osc hl1
      (fun htilde _ hhtilde_hi hhtilde_int ↦ by
        have hωt := isKahler_degeneratingForm SmoothForm.isClosed_zero
          h0_inv (fun _ _ ↦ by simp) hω ht0
        have hct_pos := kHessianMass_pos hω hn hk1 hkn.le SmoothForm.isClosed_zero
          h0_inv (fun _ _ ↦ by simp) ht0
        let F_htilde : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
          ⟨fun x ↦ Real.exp (htilde x), Real.contDiff_exp.contMDiff.comp htilde.contMDiff⟩
        have hF_int : ∫ x, F_htilde x ∂hω.kahlerVolMeasure =
            ∫ x, wedgePowerRatio hω hn «ω» k x ∂hω.kahlerVolMeasure := by
          change ∫ x, Real.exp (htilde x) ∂hω.kahlerVolMeasure = _
          rw [hhtilde_int]
          simp only [wedgePowerRatio_self hω hn hkn.le, integral_const, measureReal_def,
            smul_eq_mul, mul_one]
        obtain ⟨ρ, hρ_kpos, hρ_sup, hρ_ma⟩ :=
          hsolv F_htilde (fun _ ↦ Real.exp_pos _) hF_int
        have hρ_sol1 : IsKHessianDensitySol hω hn 0 1 k ρ htilde := by
          have hω1 : degeneratingForm (0 : SmoothTwoForm 𝓘(ℝ, E) M) «ω» 1 = «ω» := by
            simp [degeneratingForm_def]
          refine ⟨?_, fun x ↦ ?_⟩
          · rw [hω1]; exact hρ_kpos
          · rw [hω1, kHessianMass_caseII hω hn hkn.le, one_mul]; exact hρ_ma x
        have hhtilde_lp := lpDensityNorm_exp_smoothed_le hω hp2_pos h htilde hhtilde_hi hh_K
        have hρ_osc := hosc ρ htilde hρ_sol1 hhtilde_int hhtilde_lp
        have hρ_bdd : BddAbove (Set.range ρ) ∧ BddBelow (Set.range ρ) :=
          ⟨(isCompact_range ρ.contMDiff.continuous).bddAbove,
           (isCompact_range ρ.contMDiff.continuous).bddBelow⟩
        have hρ_lo : ∀ x : M, -(β₀ + 2) ≤ ρ x := fun x ↦ by
          have h1 := le_csSup hρ_bdd.1 ⟨x, rfl⟩
          have h2 := csInf_le hρ_bdd.2 ⟨x, rfl⟩
          rw [oscillationOn_def] at hρ_osc; linarith
        have hρ_hi : ∀ x : M, ρ x ≤ 0 := fun x ↦ by
          have h1 := le_csSup hρ_bdd.1 ⟨x, rfl⟩; linarith
        -- Scale ρ by t when t ∈ (0, 1] so ω_t + i∂∂̄ (t ρ) = t (ω + i∂∂̄ ρ) solves the t-equation
        let ρ_t : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
          ⟨fun x ↦ t * ρ x, contMDiff_const.mul ρ.contMDiff⟩
        have hform_t :
            (degeneratingForm (0 : SmoothTwoForm 𝓘(ℝ, E) M) «ω» t).perturbedForm ρ_t =
              t • «ω».perturbedForm ρ := by
          have hρt_eq : ρ_t = t • ρ := rfl
          rw [hρt_eq, SmoothTwoForm.perturbedForm_def,
            SmoothTwoForm.perturbedForm_def, map_smul, smul_add, degeneratingForm_def, zero_add]
        refine ⟨ρ_t, ⟨?_, fun x ↦ ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩
        · rw [hform_t]
          refine ⟨hρ_kpos.1.smul t, fun x j hj ↦ ?_⟩
          rw [wedgePowerRatio_smul hω hn ((Finset.mem_Icc.mp hj).2.trans hkn.le)
            («ω».perturbedForm ρ) t x]
          exact mul_pos (pow_pos ht0 j) (hρ_kpos.2 x j hj)
        · rw [hform_t, wedgePowerRatio_smul hω hn hkn.le («ω».perturbedForm ρ) t x,
            hρ_ma x, hmass_t]
          rfl
        · change -(β₀ + 2) ≤ t * ρ x
          have h1 := hρ_lo x
          nlinarith
        · change t * ρ x ≤ 0
          exact mul_nonpos_of_nonneg_of_nonpos ht0.le (hρ_hi x))
    have hnk_sub := rpow_nk_sublevel_integral_le_of_lp hω hk1 hkn hp2 hK
      (kolodziejConst_pos hk1) hr0
      (gptSublevel (shiftBySupOne u) (shiftBySupOne u - (u - v)) (β₀ + 2) r 0)
      (measurableSet_gptSublevel _ _ _ _ _) h hkol_exp hh_K
    have hrpow_id :
        (kolodziejConst k * r ^ ((n : ℝ) + sigma2 p2 n k)) ^ (1 / q2 p2 n k) =
          kolodziejConst k ^ (1 / q2 p2 n k) * r ^ ((n : ℝ) + 1) := by
      rw [Real.mul_rpow (kolodziejConst_pos hk1).le (Real.rpow_nonneg hr0.le _),
        ← Real.rpow_mul hr0.le]
      congr 2
      rw [sigma2_def]
      field_simp [hq2_gt1.ne']
      ring
    rw [hrpow_id] at hnk_sub
    rw [gptSublevelMass_def]
    calc (kHessianMass hω hn 0 t k ^ ((n : ℝ) / (k : ℝ)) / kahlerFamilyVol hω hn 0 t) *
          ∫ x in gptSublevel (shiftBySupOne u) (shiftBySupOne u - (u - v)) (β₀ + 2) r 0,
            Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure
        ≤ C_mass *
            (kolodziejConst k ^ (1 / q2 p2 n k) * r ^ ((n : ℝ) + 1) *
              (K ^ p2) ^ (1 - 1 / q2 p2 n k)) :=
          mul_le_mul hmass_le hnk_sub
            (setIntegral_nonneg (measurableSet_gptSublevel _ _ _ _ _)
              fun _ _ ↦ Real.exp_nonneg _)
            hC_mass_pos.le
      _ = M₀ * r ^ ((n : ℝ) + 1) := by dsimp only [M₀]; ring
  refine ⟨C_stab, hC_stab_pos, fun u v f h hu_sol hv_sol hf_int hh_int hf_K hh_K hnorm x ↦ ?_⟩
  have hu_osc := hosc u f hu_sol hf_int (hf_K.trans (by linarith))
  have hv_osc := hosc v h hv_sol hh_int (hh_K.trans (by linarith))
  exact hmain 1 zero_lt_one le_rfl u v f h hu_sol hv_sol hf_int hh_int hnorm hu_osc hv_osc
    hf_K hh_K x

/-- **Theorem 1, Case III** ($1 \le k < n$, $t \in (0, 1]$, $\chi$ big,
$p_3 > n^2 / k$): uniform stability estimate for degenerating complex $k$-Hessian equations
$$\sup_M |u_t - v_t| \le C \|e^f - e^h\|_{L^1(\omega^n)}^{1/(n + 3 + \sigma_3)}$$
independent of $t \in (0, 1]$. -/
theorem thm_main_caseIII [ConnectedSpace M] [Nonempty M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k < n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    (hχ_big : 0 < ∫ x, hω.maRatio χ hn x ∂hω.kahlerVolMeasure)
    {p3 K β₀ : ℝ} (hp3 : (n : ℝ) ^ 2 / (k : ℝ) < p3) (hK : 0 < K) (hβ₀ : 1 < β₀)
    (hsolv : ∀ t : ℝ, 0 < t → t ≤ 1 →
      TwistedKHessianSolvable hω hn k (degeneratingForm χ «ω» t))
    (hosc : HasCaseIIIOscBound hω hn k χ p3 (3 * K) β₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (t : ℝ), 0 < t → t ≤ 1 →
        ∀ (u v f h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
          IsKHessianDensitySol hω hn χ t k u f →
          IsKHessianDensitySol hω hn χ t k v h →
          (∫ x, Real.exp (f x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal) →
          (∫ x, Real.exp (h x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal) →
          lpDensityNorm p3 (fun x ↦ Real.exp (f x)) hω.kahlerVolMeasure ≤ K →
          lpDensityNorm p3 (fun x ↦ Real.exp (h x)) hω.kahlerVolMeasure ≤ K →
          IsSupDiffNormalized u v →
          ∀ x : M, |u x - v x| ≤
            C * (∫ y, |Real.exp (f y) - Real.exp (h y)| ∂hω.kahlerVolMeasure) ^
              (1 / ((n : ℝ) + 3 + sigma3 p3 n k)) := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  let _ : Measure.IsOpenPosMeasure hω.kahlerVolMeasure := hω.isOpenPosMeasure_kahlerVolMeasure
  have hn0 : 0 < n := Nat.lt_of_lt_of_le hk1 hkn.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hp3_div : (n : ℝ) / (k : ℝ) < p3 := caseIII_p3_gt_div hk1 hkn hp3
  have hp3_pos : 0 < p3 := (div_pos hn_pos hk_pos).trans hp3_div
  have hσ3_pos : 0 < sigma3 p3 n k := sigma3_pos hk1 hkn hp3
  have hq3_gt1 : 1 < q3 p3 n k := q3_gt_one hk1 hkn hp3
  set Vω : ℝ := (hω.kahlerVolMeasure Set.univ).toReal
  have hVω_pos : 0 < Vω :=
    ENNReal.toReal_pos hω.kahlerVolMeasure_univ_pos.ne' (measure_ne_top _ _)
  obtain ⟨C_mass, hC_mass_pos, hmass_unif⟩ :=
    exists_kHessianMass_rpow_div_vol_bound_caseIII hω hn hk1 hkn.le
      hχ_closed hχ_inv hχ_nn hχ_big
  set p_exp : ℝ := (n : ℝ) ^ 2 + (n : ℝ)
  have hp_gt_n : (n : ℝ) < p_exp := by dsimp only [p_exp]; nlinarith
  set K_orlicz : ℝ :=
    (1 + (((n : ℝ) ^ 2 + (n : ℝ)) / ((p3 - (n : ℝ) / (k : ℝ)) / ((n : ℝ) / (k : ℝ))))) ^
      ((n : ℝ) ^ 2 + (n : ℝ)) *
      (2 : ℝ) ^ ((p3 - (n : ℝ) / (k : ℝ)) / ((n : ℝ) / (k : ℝ))) * (Vω + 2 * K ^ p3) + 1
  have hK_orlicz_pos : 0 < K_orlicz := by
    have := sub_pos.mpr hp3_div; positivity
  set M₀ : ℝ := C_mass *
    (kolodziejConst k ^ (1 / q3 p3 n k) * (K ^ p3) ^ (1 - 1 / q3 p3 n k))
  have hM₀_pos : 0 < M₀ := by
    have := kolodziejConst_pos hk1; positivity
  set r_cap : ℝ := min (1 / 2) (min (kolodziejB0 k) ((1 / 5 : ℝ) * Vω))
  have hr_cap_pos : 0 < r_cap :=
    lt_min (by norm_num) (lt_min (kolodziejB0_pos hk1) (by positivity))
  have hr_cap_lt1 : r_cap < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let P : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ → Prop :=
    fun g ↦ lpDensityNorm p3 (fun x ↦ Real.exp (g x)) hω.kahlerVolMeasure ≤ K
  obtain ⟨C_stab, hC_stab_pos, hmain⟩ := by
    refine gpt_unified_stability hω hn hk1 hkn.le
      hχ_closed hχ_inv hχ_nn (by linarith : 0 < β₀) hC_mass_pos hM₀_pos hK_orlicz_pos
      hp_gt_n hσ3_pos
      (exp_phi0 := (n : ℝ) + 1)
      hr_cap_pos hr_cap_lt1 P le_rfl
      (by
        dsimp only [p_exp]
        have heq : ((n : ℝ) + 1) *
            (((n : ℝ) ^ 2 + (n : ℝ) - (n : ℝ)) / (((n : ℝ) ^ 2 + (n : ℝ)) * (n : ℝ))) = 1 := by
          field_simp [hn_pos.ne', hn1_pos.ne']; ring
        exact heq.ge) ?_
    intro t ht0 ht1 u v f h hu_sol hv_sol hf_int hh_int hhalf hnorm hu_osc hv_osc _ hh_K
    have horlicz_h := l1LogLPNorm_rpow_le_of_lpDensityNorm hω hk1 hkn.le hp3_div hK h hh_K
    refine ⟨hmass_unif t ht0 ht1, horlicz_h, fun r hr0 hr_le hl1 ↦ ?_⟩
    have hkol_exp := gptSublevel_exp_le_of_kolodziej_solvable hω hn hk1 hkn.le
      hχ_closed hχ_inv hχ_nn ht0 (by linarith) hσ3_pos hr0
      (r_cap_bounds hr_le).1 (r_cap_bounds hr_le).2.1 (r_cap_bounds hr_le).2.2
      u v f h hu_sol hv_sol hh_int hhalf hnorm hu_osc hv_osc hl1
      (fun htilde _ hhtilde_hi hhtilde_int ↦ by
        have hct_pos := kHessianMass_pos hω hn hk1 hkn.le hχ_closed hχ_inv hχ_nn ht0
        let F_htilde : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
          ⟨fun x ↦ kHessianMass hω hn χ t k * Real.exp (htilde x),
            contMDiff_const.mul (Real.contDiff_exp.contMDiff.comp htilde.contMDiff)⟩
        have hF_int : ∫ x, F_htilde x ∂hω.kahlerVolMeasure =
            ∫ x, wedgePowerRatio hω hn (degeneratingForm χ «ω» t) k x ∂hω.kahlerVolMeasure := by
          change ∫ x, kHessianMass hω hn χ t k * Real.exp (htilde x) ∂hω.kahlerVolMeasure = _
          rw [integral_const_mul, hhtilde_int, kHessianMass_def]
          exact div_mul_cancel₀ _ hVω_pos.ne'
        obtain ⟨ρ, hρ_kpos, hρ_sup, hρ_ma⟩ :=
          hsolv t ht0 ht1 F_htilde (fun _ ↦ mul_pos hct_pos (Real.exp_pos _)) hF_int
        have hρ_sol : IsKHessianDensitySol hω hn χ t k ρ htilde := ⟨hρ_kpos, hρ_ma⟩
        have hhtilde_lp := lpDensityNorm_exp_smoothed_le hω hp3_pos h htilde hhtilde_hi hh_K
        have hρ_osc := hosc t ht0 ht1 ρ htilde hρ_sol hhtilde_int hhtilde_lp
        have hρ_bdd : BddAbove (Set.range ρ) ∧ BddBelow (Set.range ρ) :=
          ⟨(isCompact_range ρ.contMDiff.continuous).bddAbove,
           (isCompact_range ρ.contMDiff.continuous).bddBelow⟩
        refine ⟨ρ, hρ_sol, fun x ↦ ?_, fun x ↦ ?_⟩
        · have h1 := le_csSup hρ_bdd.1 ⟨x, rfl⟩
          have h2 := csInf_le hρ_bdd.2 ⟨x, rfl⟩
          rw [oscillationOn_def] at hρ_osc; linarith
        · have h1 := le_csSup hρ_bdd.1 ⟨x, rfl⟩; linarith)
    have hnk_sub := rpow_nk_sublevel_integral_le_of_lp hω hk1 hkn hp3_div hK
      (kolodziejConst_pos hk1) hr0
      (gptSublevel (shiftBySupOne u) (shiftBySupOne u - (u - v)) (β₀ + 2) r 0)
      (measurableSet_gptSublevel _ _ _ _ _) h hkol_exp hh_K
    have hq_eq : q2 p3 n k = q3 p3 n k := rfl
    rw [hq_eq] at hnk_sub
    have hrpow_id :
        (kolodziejConst k * r ^ ((n : ℝ) + sigma3 p3 n k)) ^ (1 / q3 p3 n k) =
          kolodziejConst k ^ (1 / q3 p3 n k) * r ^ ((n : ℝ) + 1) := by
      rw [Real.mul_rpow (kolodziejConst_pos hk1).le (Real.rpow_nonneg hr0.le _),
        ← Real.rpow_mul hr0.le]
      congr 2
      rw [sigma3_def]
      field_simp [hq3_gt1.ne']
      ring
    rw [hrpow_id] at hnk_sub
    rw [gptSublevelMass_def]
    calc (kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) / kahlerFamilyVol hω hn χ t) *
          ∫ x in gptSublevel (shiftBySupOne u) (shiftBySupOne u - (u - v)) (β₀ + 2) r 0,
            Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure
        ≤ C_mass *
            (kolodziejConst k ^ (1 / q3 p3 n k) * r ^ ((n : ℝ) + 1) *
              (K ^ p3) ^ (1 - 1 / q3 p3 n k)) :=
          mul_le_mul (hmass_unif t ht0 ht1) hnk_sub
            (setIntegral_nonneg (measurableSet_gptSublevel _ _ _ _ _)
              fun _ _ ↦ Real.exp_nonneg _)
            hC_mass_pos.le
      _ = M₀ * r ^ ((n : ℝ) + 1) := by dsimp only [M₀]; ring
  refine ⟨C_stab, hC_stab_pos,
    fun t ht0 ht1 u v f h hu_sol hv_sol hf_int hh_int hf_K hh_K hnorm x ↦ ?_⟩
  have hu_osc := hosc t ht0 ht1 u f hu_sol hf_int (hf_K.trans (by linarith))
  have hv_osc := hosc t ht0 ht1 v h hv_sol hh_int (hh_K.trans (by linarith))
  exact hmain t ht0 ht1 u v f h hu_sol hv_sol hf_int hh_int hnorm hu_osc hv_osc hf_K hh_K x

/-! ### Part 4: Concrete Non-Vacuity Witness on $(\mathbb{CP}^1, \omega_{\mathrm{FS}})$ -/

/-- **Non-vacuity witness on `(OnePoint ℂ, OnePoint.fubiniStudyForm)`**: the complex projective
line with the Fubini–Study Kähler form (`n = 1`, `χ = 0`, `t = 1`, `p₁ = 2`) satisfies every
hypothesis of `thm_main_caseI` on the canonical solution `(u = 0, v = 0, f = 0, h = 0)`. -/
theorem fubiniStudy_caseI_stability_witness :
    let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
    have : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
    let hω := OnePoint.isKahler_fubiniStudyForm
    let Vω := (hω.kahlerVolMeasure Set.univ).toReal
    HasCaseIOscBound hω (Module.finrank_self ℂ) 0 2 (3 ^ ((2 : ℝ) + 1) * (4 * Vω)) 2 →
      IsKHessianDensitySol hω (Module.finrank_self ℂ) 0 1 1 0 0 ∧
      (∫ x, Real.exp ((0 : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯) x)
        ∂hω.kahlerVolMeasure = Vω) ∧
      l1LogLPNorm 2 (fun x ↦ Real.exp ((0 : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯) x))
        hω.kahlerVolMeasure ≤ 4 * Vω ∧
      IsSupDiffNormalized (0 : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯) 0 ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ x : OnePoint ℂ,
          |(0 : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯) x - 0| ≤
            C * (∫ y, |Real.exp ((0 : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯) y) -
              Real.exp (0 : ℝ)| ∂hω.kahlerVolMeasure) ^
              (1 / ((1 : ℝ) + 3 + sigma1 2 1)) := by
  intro _ _ hω Vω hosc
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  let _ : Measure.IsOpenPosMeasure hω.kahlerVolMeasure := hω.isOpenPosMeasure_kahlerVolMeasure
  have hVω_pos : 0 < Vω :=
    ENNReal.toReal_pos hω.kahlerVolMeasure_univ_pos.ne' (measure_ne_top _ _)
  have hsol0 : IsKHessianDensitySol hω (Module.finrank_self ℂ) 0 1 1 0 0 := by
    have hω1 : degeneratingForm (0 : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ))
        OnePoint.fubiniStudyForm 1 = OnePoint.fubiniStudyForm := by
      simp [degeneratingForm_def]
    have hzero : realIDelDelBar ℂ
        (0 : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯) = 0 :=
      realIDelDelBar_const (0 : ℝ)
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [hω1, SmoothTwoForm.perturbedForm_def, hzero, add_zero]
      exact isKPositive_mono hω (Module.finrank_self ℂ) le_rfl
        ((isKPositive_n_iff_isKahler hω (Module.finrank_self ℂ) hω.isClosed).mpr hω)
    · rw [hω1, SmoothTwoForm.perturbedForm_def, hzero, add_zero,
        wedgePowerRatio_self hω (Module.finrank_self ℂ) le_rfl,
        kHessianMass_caseII hω (Module.finrank_self ℂ) le_rfl]
      simp
  have hint0 : ∫ x, Real.exp ((0 : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯) x)
      ∂hω.kahlerVolMeasure = Vω := by
    simp [Vω, measureReal_def]
  have horlicz0 :
      l1LogLPNorm 2 (fun x ↦ Real.exp ((0 : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯) x))
        hω.kahlerVolMeasure ≤ 4 * Vω := by
    rw [l1LogLPNorm_def]
    have hlog_le2 : Real.log (Real.exp 1 + 1) ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have hsq : (Real.log (Real.exp 1 + 1)) ^ (2 : ℝ) ≤ 4 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hlog0 : 0 ≤ Real.log (Real.exp 1 + 1) :=
        Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
      nlinarith
    have heq : (∫ x : OnePoint ℂ,
          |Real.exp ((0 : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯) x)| *
            (Real.log (Real.exp 1 +
              |Real.exp ((0 : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯) x)|)) ^ (2 : ℝ)
          ∂hω.kahlerVolMeasure) =
        (Real.log (Real.exp 1 + 1)) ^ (2 : ℝ) * Vω := by
      simp [Vω, measureReal_def, mul_comm]
    rw [heq]
    exact mul_le_mul_of_nonneg_right hsq hVω_pos.le
  have hnorm0 : IsSupDiffNormalized (0 : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯) 0 := rfl
  have h0_inv : (0 : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)).Invariant
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) := by
    simpa using hω.invariant.smul (0 : ℝ)
  obtain ⟨C, hC_pos, hC⟩ := thm_main_caseI hω (Module.finrank_self ℂ) Nat.one_pos
    SmoothForm.isClosed_zero h0_inv (fun _ _ ↦ by simp)
    (by norm_num : ((1 : ℕ) : ℝ) < 2) (by positivity : 0 < 4 * Vω)
    (by norm_num : (1 : ℝ) < 2) hosc
  refine ⟨hsol0, hint0, horlicz0, hnorm0, C, hC_pos, fun x ↦ ?_⟩
  simpa using hC 1 zero_lt_one le_rfl 0 0 0 0 hsol0 hsol0 hint0 hint0
    horlicz0 horlicz0 hnorm0 x

end MainTheoremProof

end Papers.arxiv_2106_03913
