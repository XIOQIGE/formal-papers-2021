module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14536.MeanValueBounds
public import Papers.arxiv_2107_14536.SupercriticalMajorBoxes

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Supercritical Vinogradov Mean Value Theorem and $\varepsilon$-Free Mean-Value Estimates

Direct circle-method proof of the supercritical $\varepsilon = 0$ Vinogradov mean value
theorem for $2t > k(k + 1)$, the unified critical-or-supercritical statement, and the sharp
$\varepsilon = 0$ fractional-power mean-value theorems
(`dyadicFracExpSum_meanValue_le_zero_eps`, `fracExpSum_meanValue_le_zero_eps`,
`scaled_fracExpSum_meanValue_le_zero_eps`) for Constantinos Poulias, *Diophantine Inequalities
of Fractional Degree*, *Mathematika* (2021), `arXiv:2107.14536v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_14536.vinogradovCount_supercritical_le`
- `Papers.arxiv_2107_14536.vinogradovCount_critical_or_supercritical_nat_le`
- `Papers.arxiv_2107_14536.vinogradovCount_critical_or_supercritical_le`
- `Papers.arxiv_2107_14536.dyadicFracExpSum_meanValue_le_zero_eps`
- `Papers.arxiv_2107_14536.dyadicFracExpSum_intervalIntegral_meanValue_le_zero_eps`
- `Papers.arxiv_2107_14536.fracExpSum_meanValue_le_zero_eps`
- `Papers.arxiv_2107_14536.fracExpSum_intervalIntegral_meanValue_le_zero_eps`
- `Papers.arxiv_2107_14536.scaled_fracExpSum_meanValue_le_zero_eps`
- `Papers.arxiv_2107_14536.scaled_fracExpSum_intervalIntegral_meanValue_le_zero_eps`

## Source correspondence

- `main.tex` (`\label{thm2.3.1}`, `\label{thm2.3.4}`,
  `\label{thm2.1.4}`, `\label{cor2.3.5}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Set
open scoped BigOperators

/-! ### Part 1: Supercritical $\varepsilon = 0$ Vinogradov mean value theorem -/

/-- **Supercritical Vinogradov mean value theorem** ($\varepsilon = 0$): for every degree
$k \ge 1$ and $t$ with $2t > k(k + 1)$, there exists $C > 0$ depending only on $k$ and $t$ such
that $J_{t, k}(N) \le C N^{2t - k(k + 1) / 2}$ for all $N \ge 1$. -/
theorem vinogradovCount_supercritical_le {k t : ℕ} (hk : 1 ≤ k) (ht : k * (k + 1) < 2 * t) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (MeasureTheory.vinogradovCount t k N : ℝ) ≤
        C * (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) := by
  obtain ⟨δ, C_w, hδ_pos, hCw_pos, hweyl⟩ := weylExponentialSum_minor_or_major hk
  obtain ⟨C_maj, hCmaj_pos, hmaj⟩ := integral_majorUnion_norm_weylExponentialSum_pow_le hk ht
  obtain ⟨C_bdg, hCbdg_pos, hbdg⟩ :=
    MeasureTheory.bourgainDemeterGuth_weylExponentialSum_critical hk hδ_pos
  let d : ℕ := 2 * t - k * (k + 1)
  have hd_add : d + k * (k + 1) = 2 * t := Nat.sub_add_cancel ht.le
  have h2crit : 2 * MeasureTheory.vinogradovCritical k = k * (k + 1) :=
    MeasureTheory.two_mul_vinogradovCritical k
  have hd_ge2 : 2 ≤ d := by dsimp [d]; omega
  let C : ℝ := C_maj + C_w ^ d * C_bdg
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  let cube : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8)
  let M : Set (Fin k → ℝ) := majorBoxUnion k N R
  let m : Set (Fin k → ℝ) := cube \ M
  have hM_sub : M ⊆ cube := fun α hα ↦ by
    dsimp [M] at hα
    rw [majorBoxUnion_def] at hα
    rcases Set.mem_iUnion₂.mp hα with ⟨q, _, hαq⟩
    rcases Set.mem_iUnion₂.mp hαq with ⟨a, _, haM⟩
    rw [majorBox_def] at haM
    exact Set.mem_univ_pi.mpr haM.1
  have hcube_meas : MeasurableSet cube := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hM_meas : MeasurableSet M := measurableSet_majorBoxUnion k N R
  have hm_meas : MeasurableSet m := hcube_meas.diff hM_meas
  let f : (Fin k → ℝ) → ℝ := fun α ↦ ‖MeasureTheory.weylExponentialSum k N α‖ ^ (2 * t)
  have hf_cont : Continuous f := (MeasureTheory.continuous_weylExponentialSum k N).norm.pow (2 * t)
  have hf_cube : IntegrableOn f cube volume :=
    hf_cont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hsplit : (MeasureTheory.vinogradovCount t k N : ℝ) =
      (∫ α in M, f α) + (∫ α in m, f α) := by
    rw [← MeasureTheory.integral_norm_weylExponentialSum_pow_eq_vinogradovCount t k N]
    change ∫ α in cube, f α = (∫ α in M, f α) + (∫ α in m, f α)
    have hunion : M ∪ m = cube := Set.union_sdiff_cancel hM_sub
    conv_lhs => rw [← hunion]
    exact setIntegral_union disjoint_sdiff_self_right hm_meas
      (hf_cube.mono_set hM_sub) (hf_cube.mono_set Set.sdiff_subset)
  have hmaj_part : ∫ α in M, f α ≤
      C_maj * (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) :=
    hmaj N hN
  let g : (Fin k → ℝ) → ℝ := fun α ↦ ‖MeasureTheory.weylExponentialSum k N α‖ ^ (k * (k + 1))
  have hg_cont : Continuous g :=
    (MeasureTheory.continuous_weylExponentialSum k N).norm.pow (k * (k + 1))
  have hg_cube : IntegrableOn g cube volume :=
    hg_cont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hpt : ∀ α ∈ m, f α ≤ (C_w * (N : ℝ) ^ (1 - δ)) ^ d * g α := fun α hα ↦ by
    have hα_cube : ∀ j : Fin k, α j ∈ Set.Icc (0 : ℝ) 1 := Set.mem_univ_pi.mp hα.1
    have hα_notM : α ∉ M := hα.2
    have hweyl_pt : ‖MeasureTheory.weylExponentialSum k N α‖ ≤ C_w * (N : ℝ) ^ (1 - δ) := by
      rcases hweyl N hN α hα_cube with h_in | h_bd
      · exact absurd h_in hα_notM
      · exact h_bd
    have hpow_d : ‖MeasureTheory.weylExponentialSum k N α‖ ^ d ≤
        (C_w * (N : ℝ) ^ (1 - δ)) ^ d :=
      pow_le_pow_left₀ (norm_nonneg _) hweyl_pt d
    have hf_eq : f α = ‖MeasureTheory.weylExponentialSum k N α‖ ^ d * g α := by
      dsimp [f, g]
      rw [← pow_add, hd_add]
    rw [hf_eq]
    exact mul_le_mul_of_nonneg_right hpow_d (by dsimp [g]; positivity)
  have hminor_int_le : ∫ α in m, f α ≤ (C_w * (N : ℝ) ^ (1 - δ)) ^ d * ∫ α in cube, g α := by
    calc ∫ α in m, f α
        ≤ ∫ α in m, (C_w * (N : ℝ) ^ (1 - δ)) ^ d * g α :=
          setIntegral_mono_on (hf_cube.mono_set Set.sdiff_subset)
            ((hg_cube.mono_set Set.sdiff_subset).const_mul _) hm_meas hpt
      _ = (C_w * (N : ℝ) ^ (1 - δ)) ^ d * ∫ α in m, g α := integral_const_mul _ _
      _ ≤ (C_w * (N : ℝ) ^ (1 - δ)) ^ d * ∫ α in cube, g α := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_mono_set hg_cube (Filter.Eventually.of_forall fun _ ↦ by
            dsimp [g]; positivity) (MeasureTheory.ae_subset.mpr (by simp [m]))
  have hminor_part : ∫ α in m, f α ≤
      (C_w ^ d * C_bdg) * (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) := by
    have hexp_le : (d : ℝ) * (1 - δ) + ((MeasureTheory.vinogradovCritical k : ℝ) + δ) ≤
        2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2 := by
      have hd_cast : (d : ℝ) = 2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) := by
        have h1 : (d : ℝ) + ((k * (k + 1) : ℕ) : ℝ) = 2 * (t : ℝ) := by exact_mod_cast hd_add
        linarith
      have hcrit_cast : (MeasureTheory.vinogradovCritical k : ℝ) =
          ((k * (k + 1) : ℕ) : ℝ) / 2 := by
        have h1 : (2 : ℝ) * (MeasureTheory.vinogradovCritical k : ℝ) =
            ((k * (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast h2crit
        linarith
      have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
        linarith
      have hdelta_prod : 0 ≤ ((d : ℝ) - 1) * δ := mul_nonneg (by linarith) hδ_pos.le
      have heq : (d : ℝ) * (1 - δ) + ((MeasureTheory.vinogradovCritical k : ℝ) + δ) =
          (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) - ((d : ℝ) - 1) * δ := by
        rw [hd_cast, hcrit_cast]; ring
      linarith
    have hpow_comb : ((N : ℝ) ^ (1 - δ)) ^ d *
          (N : ℝ) ^ ((MeasureTheory.vinogradovCritical k : ℝ) + δ) ≤
        (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 - δ)) d, ← Real.rpow_mul hN_pos.le,
        mul_comm (1 - δ) (d : ℝ), ← Real.rpow_add hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 hexp_le
    calc ∫ α in m, f α
        ≤ (C_w * (N : ℝ) ^ (1 - δ)) ^ d * ∫ α in cube, g α := hminor_int_le
      _ ≤ (C_w * (N : ℝ) ^ (1 - δ)) ^ d *
            (C_bdg * (N : ℝ) ^ ((MeasureTheory.vinogradovCritical k : ℝ) + δ)) :=
          mul_le_mul_of_nonneg_left (hbdg N hN) (by positivity)
      _ = (C_w ^ d * C_bdg) *
            (((N : ℝ) ^ (1 - δ)) ^ d *
              (N : ℝ) ^ ((MeasureTheory.vinogradovCritical k : ℝ) + δ)) := by
          rw [mul_pow]; ring
      _ ≤ (C_w ^ d * C_bdg) * (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hpow_comb (by positivity)
  rw [hsplit]
  calc (∫ α in M, f α) + (∫ α in m, f α)
      ≤ C_maj * (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) +
          (C_w ^ d * C_bdg) * (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) :=
        add_le_add hmaj_part hminor_part
    _ = C * (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) := by
        dsimp [C]; ring

/-- Unified critical-or-supercritical Vinogradov mean value theorem for natural cutoff $N \ge 1$:
for $k \ge 1$, $2t \ge k(k + 1)$, and $\varepsilon > 0$, there exists $C > 0$ depending only on
$k$, $t$, and $\varepsilon$ such that
$J_{t, k}(N) \le C (N^{t + \varepsilon} + N^{2t - k(k + 1)/2})$ for all $N \ge 1$. -/
theorem vinogradovCount_critical_or_supercritical_nat_le {k t : ℕ} (hk : 1 ≤ k)
    (ht : k * (k + 1) ≤ 2 * t) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (MeasureTheory.vinogradovCount t k N : ℝ) ≤
        C * ((N : ℝ) ^ ((t : ℝ) + ε) +
          (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2)) := by
  rcases eq_or_lt_of_le ht with heq | hlt
  · have ht_eq : t = MeasureTheory.vinogradovCritical k := by
      have h2 := MeasureTheory.two_mul_vinogradovCritical k
      omega
    obtain ⟨C, hC_pos, hbd⟩ :=
      MeasureTheory.bourgainDemeterGuth_vinogradovMeanValue_critical hk hε
    refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have h1 := hbd N hN
    rw [← ht_eq] at h1
    have h2_nn : 0 ≤ (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) :=
      Real.rpow_nonneg hN_pos.le _
    exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h2_nn) hC_pos.le)
  · obtain ⟨C, hC_pos, hbd⟩ := vinogradovCount_supercritical_le hk hlt
    refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have h1 := hbd N hN
    have h1_nn : 0 ≤ (N : ℝ) ^ ((t : ℝ) + ε) := Real.rpow_nonneg hN_pos.le _
    exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h1_nn) hC_pos.le)

/-- Unified critical-or-supercritical Vinogradov mean value theorem for real cutoff $P \ge 1$
(Poulias Theorem 3.1): for $k \ge 1$, $2t \ge k(k + 1)$, and $\varepsilon > 0$, there exists
$C > 0$ depending only on $k$, $t$, and $\varepsilon$ such that
$J_{t, k}(P) \le C (P^{t + \varepsilon} + P^{2t - k(k + 1)/2})$ for all $P \ge 1$. -/
theorem vinogradovCount_critical_or_supercritical_le {k t : ℕ} (hk : 1 ≤ k)
    (ht : k * (k + 1) ≤ 2 * t) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 ≤ P →
      (MeasureTheory.vinogradovCount t k ⌊P⌋₊ : ℝ) ≤
        C * (P ^ ((t : ℝ) + ε) +
          P ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2)) := by
  obtain ⟨C, hC_pos, hbd⟩ := vinogradovCount_critical_or_supercritical_nat_le hk ht hε
  refine ⟨C, hC_pos, fun P hP ↦ ?_⟩
  have hP_pos : 0 < P := by linarith
  have hfl_ge1 : 1 ≤ ⌊P⌋₊ := Nat.le_floor (by simpa using hP)
  have hfl_le : (⌊P⌋₊ : ℝ) ≤ P := Nat.floor_le hP_pos.le
  have hexp1_nn : 0 ≤ (t : ℝ) + ε := by positivity
  have hexp2_nn : 0 ≤ 2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2 := by
    have h1 : ((k * (k + 1) : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast ht
    linarith
  have hpow1 : (⌊P⌋₊ : ℝ) ^ ((t : ℝ) + ε) ≤ P ^ ((t : ℝ) + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hfl_le hexp1_nn
  have hpow2 : (⌊P⌋₊ : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) ≤
      P ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hfl_le hexp2_nn
  exact (hbd ⌊P⌋₊ hfl_ge1).trans (mul_le_mul_of_nonneg_left (add_le_add hpow1 hpow2) hC_pos.le)

/-! ### Part 2: Sharp $\varepsilon = 0$ fractional-power mean-value theorems -/

/-- Sharp $\varepsilon = 0$ supercritical mean-value estimate for the dyadic fractional-power
exponential sum $g(\alpha; P)$ (Poulias Theorem 3.4, $\varepsilon = 0$ case): for non-integral
$\theta > 2$ and $2t > (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor + 2)$, there exists
$C > 0$ depending only on $\theta$ and $t$ such that
$\int_{-\kappa}^\kappa \|g(\alpha; P)\|^{2t}\,d\alpha \le C \kappa P^{2t - \theta}$ for all
$P \ge 1$ and $\kappa \ge 1$. -/
theorem dyadicFracExpSum_meanValue_le_zero_eps {θ : ℝ} {t : ℕ}
    (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    (ht : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) < 2 * t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ P α‖ ^ (2 * t) ≤
        C * κ * P ^ ((2 * t : ℝ) - θ) := by
  let k : ℕ := ⌊2 * θ⌋₊ + 1
  have hk : k = ⌊2 * θ⌋₊ + 1 := rfl
  have hk_ge5 : 5 ≤ k := by
    have h4 : 4 ≤ ⌊2 * θ⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega
  have hk_ge1 : 1 ≤ k := by omega
  have ht_ge1 : 1 ≤ t := by
    have hk2 : 2 ≤ k * (k + 1) := by nlinarith
    have hlt : k * (k + 1) < 2 * t := by dsimp [k]; exact ht
    omega
  obtain ⟨C₁, P₀, hC₁, hP₀, hred⟩ :=
    dyadicFracExpSum_meanValue_le_vinogradovCount hθ hθ_nint hk ht_ge1
  obtain ⟨C₂, hC₂, hvin⟩ := vinogradovCount_supercritical_le hk_ge1 (by dsimp [k]; exact ht)
  let exp₂ : ℝ := 2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2
  have hexp₂_pos : 0 < exp₂ := by
    have hlt : ((k * (k + 1) : ℕ) : ℝ) < 2 * (t : ℝ) := by
      exact_mod_cast (by dsimp [k]; exact ht : k * (k + 1) < 2 * t)
    dsimp [exp₂]; linarith
  let C_hi : ℝ := C₁ * C₂ * (2 : ℝ) ^ exp₂
  let C_lo : ℝ := 2 * (2 * P₀) ^ (2 * t)
  let C : ℝ := max C_hi C_lo
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp [C_lo]; positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun {P κ} hP hκ ↦ ?_⟩
  have hk_gt : 2 * θ < (k : ℝ) := by
    dsimp [k]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (2 * θ)
  have hexp_main : 0 ≤ (2 * t : ℝ) - θ := by
    have hk_le : k ≤ k * (k + 1) := Nat.le_mul_of_pos_right k (by positivity)
    have hk_lt : k < 2 * t := hk_le.trans_lt (by dsimp [k]; exact ht)
    have hθ_lt : 2 * θ < 2 * (t : ℝ) := hk_gt.trans (by exact_mod_cast hk_lt)
    linarith
  rcases le_or_gt P₀ P with hP_ge | hP_lt
  · have h1 := hred hP_ge hκ
    let Y : ℕ := 1 + ⌊Real.sqrt P⌋₊
    have hY_ge1 : 1 ≤ Y := by omega
    have h2 := hvin Y hY_ge1
    have hP_pos : 0 < P := by linarith
    have hY_le : (Y : ℝ) ≤ 2 * P ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq1 : 1 ≤ Real.sqrt P := Real.one_le_sqrt.mpr hP
      have hfl := Nat.floor_le (Real.sqrt_nonneg P)
      dsimp [Y]; push_cast; linarith
    have hYrpow : (Y : ℝ) ^ exp₂ ≤ (2 : ℝ) ^ exp₂ * P ^ (exp₂ / 2) := by
      calc (Y : ℝ) ^ exp₂ ≤ (2 * P ^ ((1 : ℝ) / 2)) ^ exp₂ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hY_le hexp₂_pos.le
        _ = (2 : ℝ) ^ exp₂ * (P ^ ((1 : ℝ) / 2)) ^ exp₂ :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hP_pos.le _)
        _ = (2 : ℝ) ^ exp₂ * P ^ (exp₂ / 2) := by
            rw [← Real.rpow_mul hP_pos.le]; congr 1; ring
    have hexp_sum : ((t : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ) + exp₂ / 2 =
        (2 * t : ℝ) - θ := by
      dsimp [exp₂]; ring
    have hPrpow : P ^ ((t : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ) * P ^ (exp₂ / 2) =
        P ^ ((2 * t : ℝ) - θ) := by
      rw [← Real.rpow_add hP_pos, hexp_sum]
    have hJ_bd : (MeasureTheory.vinogradovCount t k Y : ℝ) ≤
        C₂ * (2 : ℝ) ^ exp₂ * P ^ (exp₂ / 2) := by
      refine h2.trans ?_
      change C₂ * (Y : ℝ) ^ exp₂ ≤ _
      exact (mul_le_mul_of_nonneg_left hYrpow hC₂.le).trans_eq (by ring)
    have hPbase_nn : 0 ≤ C₁ * κ * P ^ ((t : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ) := by
      have : 0 ≤ P ^ ((t : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ) := Real.rpow_nonneg hP_pos.le _
      positivity
    calc ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ P α‖ ^ (2 * t)
        ≤ C₁ * κ * P ^ ((t : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ) *
            (MeasureTheory.vinogradovCount t k Y : ℝ) := h1
      _ ≤ C₁ * κ * P ^ ((t : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ) *
            (C₂ * (2 : ℝ) ^ exp₂ * P ^ (exp₂ / 2)) :=
          mul_le_mul_of_nonneg_left hJ_bd hPbase_nn
      _ = C_hi * κ * (P ^ ((t : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ) * P ^ (exp₂ / 2)) := by
          dsimp [C_hi]; ring
      _ = C_hi * κ * P ^ ((2 * t : ℝ) - θ) := by rw [hPrpow]
      _ ≤ C * κ * P ^ ((2 * t : ℝ) - θ) := by
          have : 0 ≤ P ^ ((2 * t : ℝ) - θ) := Real.rpow_nonneg hP_pos.le _
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) this
  · have hP_pos : 0 < P := by linarith
    have hpt : ∀ α : ℝ, ‖dyadicFracExpSum θ P α‖ ^ (2 * t) ≤ (2 * P₀) ^ (2 * t) := fun α ↦ by
      have htri : ‖dyadicFracExpSum θ P α‖ ≤ 2 * P₀ := by
        rw [dyadicFracExpSum_def]
        refine (norm_sum_le _ _).trans ?_
        have hcard : (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).card ≤ ⌊2 * P⌋₊ := by
          rw [Nat.card_Ioc]; omega
        calc ∑ _x ∈ Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊, ‖CircleMethod.stdExp _‖
            = ((Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).card : ℝ) := by simp [CircleMethod.norm_stdExp]
          _ ≤ (⌊2 * P⌋₊ : ℝ) := by exact_mod_cast hcard
          _ ≤ 2 * P := Nat.floor_le (by positivity)
          _ ≤ 2 * P₀ := by linarith
      exact pow_le_pow_left₀ (norm_nonneg _) htri _
    have hcont : Continuous (fun α : ℝ ↦ ‖dyadicFracExpSum θ P α‖ ^ (2 * t)) := by
      simp only [dyadicFracExpSum_def]; fun_prop
    have hint : ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ P α‖ ^ (2 * t) ≤
        ∫ _α in Set.Icc (-κ) κ, (2 * P₀) ^ (2 * t) :=
      setIntegral_mono_on hcont.integrableOn_Icc continuousOn_const.integrableOn_Icc
        measurableSet_Icc fun α _ ↦ hpt α
    have hconst : ∫ _α in Set.Icc (-κ) κ, (2 * P₀) ^ (2 * t) = (2 * P₀) ^ (2 * t) * (2 * κ) := by
      rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc, smul_eq_mul,
        sub_neg_eq_add, max_eq_left (by linarith)]; ring
    have h1_le : 1 ≤ P ^ ((2 * t : ℝ) - θ) := Real.one_le_rpow hP hexp_main
    calc ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ P α‖ ^ (2 * t)
        ≤ C_lo * κ := by rw [hconst] at hint; dsimp [C_lo]; linarith
      _ ≤ C_lo * κ * P ^ ((2 * t : ℝ) - θ) :=
          le_mul_of_one_le_right (by dsimp [C_lo]; positivity) h1_le
      _ ≤ C * κ * P ^ ((2 * t : ℝ) - θ) := by
          have : 0 ≤ P ^ ((2 * t : ℝ) - θ) := Real.rpow_nonneg hP_pos.le _
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) this

/-- Interval-integral form of `dyadicFracExpSum_meanValue_le_zero_eps`. -/
theorem dyadicFracExpSum_intervalIntegral_meanValue_le_zero_eps {θ : ℝ} {t : ℕ}
    (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    (ht : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) < 2 * t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ →
      ∫ α in (-κ)..κ, ‖dyadicFracExpSum θ P α‖ ^ (2 * t) ≤
        C * κ * P ^ ((2 * t : ℝ) - θ) := by
  obtain ⟨C, hC, hbd⟩ := dyadicFracExpSum_meanValue_le_zero_eps hθ hθ_nint ht
  refine ⟨C, hC, fun {P κ} hP hκ ↦ ?_⟩
  rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact hbd hP hκ

/-- Sharp $\varepsilon = 0$ supercritical mean-value estimate for the full fractional-power
exponential sum $f(\alpha; P)$ (Poulias Theorem 1.4, $\varepsilon = 0$ case): for non-integral
$\theta > 2$ and $2t > (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor + 2)$, there exists
$C > 0$ depending only on $\theta$ and $t$ such that
$\int_{-\kappa}^\kappa \|f(\alpha; P)\|^{2t}\,d\alpha \le C \kappa P^{2t - \theta}$ for all
$P \ge 1$ and $\kappa \ge 1$. -/
theorem fracExpSum_meanValue_le_zero_eps {θ : ℝ} {t : ℕ}
    (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    (ht : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) < 2 * t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖fracExpSum θ P α‖ ^ (2 * t) ≤
        C * κ * P ^ ((2 * t : ℝ) - θ) := by
  obtain ⟨C₀, hC₀, hdyad⟩ := dyadicFracExpSum_meanValue_le_zero_eps hθ hθ_nint ht
  have hk5 : 5 ≤ ⌊2 * θ⌋₊ + 1 := by
    have h4 : 4 ≤ ⌊2 * θ⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega
  have ht15 : 15 ≤ t := by
    have h30 : 30 ≤ (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) := by nlinarith
    omega
  have ht1 : 1 ≤ t := by omega
  have hexp_pos : 0 < (2 * t : ℝ) - θ + 0 := by
    have hth : 2 * θ < ((⌊2 * θ⌋₊ + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (2 * θ)
    have hk_le : ⌊2 * θ⌋₊ + 1 ≤ (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have hθ_lt_2t : 2 * θ < ((2 * t : ℕ) : ℝ) :=
      hth.trans_le (by exact_mod_cast (hk_le.trans ht.le))
    push_cast at hθ_lt_2t
    linarith
  have hasm := fracExpSum_meanValue_of_dyadic ht1 hexp_pos hC₀
    (fun {P κ} hP hκ ↦ by simpa using hdyad hP hκ)
  simpa using hasm

/-- Interval-integral form of `fracExpSum_meanValue_le_zero_eps` (Poulias Theorem 1.4,
$\varepsilon = 0$ case). -/
theorem fracExpSum_intervalIntegral_meanValue_le_zero_eps {θ : ℝ} {t : ℕ}
    (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    (ht : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) < 2 * t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ →
      ∫ α in (-κ)..κ, ‖fracExpSum θ P α‖ ^ (2 * t) ≤
        C * κ * P ^ ((2 * t : ℝ) - θ) := by
  obtain ⟨C, hC, hbd⟩ := fracExpSum_meanValue_le_zero_eps hθ hθ_nint ht
  refine ⟨C, hC, fun {P κ} hP hκ ↦ ?_⟩
  rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact hbd hP hκ

/-- Sharp $\varepsilon = 0$ scaled supercritical mean-value estimate for $f(\lambda \alpha; P)$
(Poulias Corollary 3.5, $\varepsilon = 0$ case): for any fixed real $\lambda$, non-integral
$\theta > 2$, and $2t > (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor + 2)$, there exists
$C > 0$ depending only on $\lambda$, $t$, and $\theta$ such that
$\int_{-\kappa}^\kappa \|f(\lambda \alpha; P)\|^{2t}\,d\alpha \le C \kappa P^{2t - \theta}$
whenever $P \ge 1$ and $\kappa |\lambda| \ge 1$. -/
theorem scaled_fracExpSum_meanValue_le_zero_eps {θ : ℝ} {t : ℕ} (lam : ℝ)
    (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    (ht : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) < 2 * t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ * |lam| →
      ∫ α in Set.Icc (-κ) κ, ‖fracExpSum θ P (lam * α)‖ ^ (2 * t) ≤
        C * κ * P ^ ((2 * t : ℝ) - θ) := by
  obtain ⟨C₀, hC₀, hmain⟩ := fracExpSum_meanValue_le_zero_eps hθ hθ_nint ht
  refine ⟨C₀ * max 1 |lam| / max 1 |lam| + C₀ * |lam|, ?_, fun {P κ} hP hκlam ↦ ?_⟩
  · by_cases hlam0 : lam = 0
    · simp [hlam0, hC₀]
    · positivity
  · have hlam_abs_pos : 0 < |lam| := by
      by_contra! hle
      have h0 : |lam| = 0 := le_antisymm hle (abs_nonneg lam)
      rw [h0, mul_zero] at hκlam; linarith
    have hκ_pos : 0 < κ := by
      by_contra! hle
      have hle0 : κ * |lam| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hlam_abs_pos.le
      linarith
    let κ' : ℝ := κ * |lam|
    have hint_eq : ∫ α in Set.Icc (-κ) κ, ‖fracExpSum θ P (lam * α)‖ ^ (2 * t) =
        |lam|⁻¹ * ∫ u in Set.Icc (-κ') κ', ‖fracExpSum θ P u‖ ^ (2 * t) := by
      let F : ℝ → ℝ := fun u ↦
        (Set.Icc (-κ') κ').indicator (fun v ↦ ‖fracExpSum θ P v‖ ^ (2 * t)) u
      have hF_eq : ∀ α : ℝ,
          (Set.Icc (-κ) κ).indicator (fun α ↦ ‖fracExpSum θ P (lam * α)‖ ^ (2 * t)) α =
            F (|lam| * α) := fun α ↦ by
        have hmem_iff : α ∈ Set.Icc (-κ) κ ↔ |lam| * α ∈ Set.Icc (-κ') κ' := by
          simp only [Set.mem_Icc, κ']
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩
          · rintro ⟨h1, h2⟩
            exact ⟨le_of_mul_le_mul_left (by linarith) hlam_abs_pos,
              le_of_mul_le_mul_left (by linarith) hlam_abs_pos⟩
        have hnorm : ‖fracExpSum θ P (lam * α)‖ = ‖fracExpSum θ P (|lam| * α)‖ := by
          rcases le_or_gt 0 lam with hpos | hneg
          · rw [abs_of_nonneg hpos]
          · rw [abs_of_neg hneg, neg_mul, ← star_fracExpSum, norm_star]
        by_cases hα : α ∈ Set.Icc (-κ) κ
        · have hα' : |lam| * α ∈ Set.Icc (-κ') κ' := hmem_iff.mp hα
          simp only [Set.indicator_of_mem hα, F, Set.indicator_of_mem hα', hnorm]
        · have hα' : |lam| * α ∉ Set.Icc (-κ') κ' := fun h ↦ hα (hmem_iff.mpr h)
          simp only [Set.indicator_of_notMem hα, F, Set.indicator_of_notMem hα']
      rw [← integral_indicator measurableSet_Icc,
        integral_congr_ae (Filter.Eventually.of_forall hF_eq),
        Measure.integral_comp_mul_left F |lam|, smul_eq_mul, abs_of_pos (inv_pos.mpr hlam_abs_pos)]
      congr 1
      exact integral_indicator measurableSet_Icc
    have hbd := hmain (P := P) (κ := κ') hP hκlam
    have hP_pos : 0 < P := by linarith
    have hP_nn : 0 ≤ P ^ ((2 * t : ℝ) - θ) := Real.rpow_nonneg hP_pos.le _
    calc ∫ α in Set.Icc (-κ) κ, ‖fracExpSum θ P (lam * α)‖ ^ (2 * t)
        = |lam|⁻¹ * ∫ u in Set.Icc (-κ') κ', ‖fracExpSum θ P u‖ ^ (2 * t) := hint_eq
      _ ≤ |lam|⁻¹ * (C₀ * κ' * P ^ ((2 * t : ℝ) - θ)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = C₀ * κ * P ^ ((2 * t : ℝ) - θ) := by
          dsimp [κ']; field_simp [hlam_abs_pos.ne']
      _ ≤ (C₀ * max 1 |lam| / max 1 |lam| + C₀ * |lam|) * κ * P ^ ((2 * t : ℝ) - θ) := by
          have hC_ge : C₀ ≤ C₀ * max 1 |lam| / max 1 |lam| + C₀ * |lam| := by
            have h1 : 0 < max 1 |lam| := by positivity
            have heq : C₀ * max 1 |lam| / max 1 |lam| = C₀ := by field_simp [h1.ne']
            rw [heq]; linarith [mul_nonneg hC₀.le (abs_nonneg lam)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_ge hκ_pos.le) hP_nn

/-- Interval-integral form of `scaled_fracExpSum_meanValue_le_zero_eps` (Poulias Corollary 3.5,
$\varepsilon = 0$ case). -/
theorem scaled_fracExpSum_intervalIntegral_meanValue_le_zero_eps {θ : ℝ} {t : ℕ} (lam : ℝ)
    (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    (ht : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) < 2 * t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ * |lam| →
      ∫ α in (-κ)..κ, ‖fracExpSum θ P (lam * α)‖ ^ (2 * t) ≤
        C * κ * P ^ ((2 * t : ℝ) - θ) := by
  obtain ⟨C, hC, hbd⟩ := scaled_fracExpSum_meanValue_le_zero_eps lam hθ hθ_nint ht
  refine ⟨C, hC, fun {P κ} hP hκlam ↦ ?_⟩
  have hκ_pos : 0 < κ := by
    by_contra! hle
    have hle0 : κ * |lam| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (abs_nonneg lam)
    linarith
  rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact hbd hP hκlam

end Papers.arxiv_2107_14536
