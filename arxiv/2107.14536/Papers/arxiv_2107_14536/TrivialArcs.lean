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

public import Papers.arxiv_2107_14536.Kernels
public import Papers.arxiv_2107_14536.SupercriticalVinogradov

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Trivial Arcs Analysis and Kernel Integrability

Global integrability of fractional-power exponential-sum products against Freeman and scaled
Fejér kernels, and formalization of Lemma 5.1 (trivial-arc integral decay) for Constantinos
Poulias, *Diophantine Inequalities of Fractional Degree*, *Mathematika* (2021),
`arXiv:2107.14536v1`, under standard Lean axioms:

1. **Global kernel product integrability**: `integrable_prod_fracExpSum_mul_freemanLowerKernel`,
   `integrable_prod_fracExpSum_mul_freemanUpperKernel`, and
   `integrable_prod_fracExpSum_mul_scaledFejerKernel`.
2. **Trivial-arc integral `Lemma 5.1` (`\label{lemma2.5.1}`)**: dyadic slab decomposition
   giving power-saving upper bounds and $o(P^{s - \theta})$ decay on $\mathfrak{t}$ against
   `freemanLowerKernel`, `freemanUpperKernel`, `CircleMethod.stdExp (-α * L)`, and
   `scaledFejerKernel τ` whenever $s \ge (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor
   + 2)$.

## Main declarations

- `Papers.«arxiv-2107.14536».integrable_prod_fracExpSum_mul_freemanLowerKernel`
- `Papers.«arxiv-2107.14536».integrable_prod_fracExpSum_mul_freemanUpperKernel`
- `Papers.«arxiv-2107.14536».integrable_prod_fracExpSum_mul_scaledFejerKernel`
- `Papers.«arxiv-2107.14536».norm_setIntegral_trivialArcs_stdExp_le`
- `Papers.«arxiv-2107.14536».norm_setIntegral_trivialArcs_le`
- `Papers.«arxiv-2107.14536».norm_setIntegral_trivialArcs_fejer_le`
- `Papers.«arxiv-2107.14536».tendsto_trivialArcs_integral_div_pow_zero`
- `Papers.«arxiv-2107.14536».tendsto_trivialArcs_fejer_integral_div_pow_zero`

## Source correspondence

- `main.tex` (`\label{lemma2.5.1}`, `\label{eq2.8.5}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Set
open scoped BigOperators Topology

/-! ### Private helpers -/

private lemma norm_sum_Icc_stdExp_le {P : ℝ} (hP : 0 ≤ P) (g : ℕ → ℝ) :
    ‖∑ x ∈ Finset.Icc 1 ⌊P⌋₊, CircleMethod.stdExp (g x)‖ ≤ P := by
  calc ‖∑ x ∈ Finset.Icc 1 ⌊P⌋₊, CircleMethod.stdExp (g x)‖
      ≤ ∑ _x ∈ Finset.Icc 1 ⌊P⌋₊, ‖CircleMethod.stdExp (g _x)‖ := norm_sum_le _ _
    _ = ((Finset.Icc 1 ⌊P⌋₊).card : ℝ) := by simp [CircleMethod.norm_stdExp]
    _ = (⌊P⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
    _ ≤ P := Nat.floor_le hP

private lemma prod_le_mean_pow {s : ℕ} (hs : 1 ≤ s) (a : Fin s → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∏ i : Fin s, a i ≤ (1 / (s : ℝ)) * ∑ i : Fin s, a i ^ s := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  let w : Fin s → ℝ := fun _ ↦ 1 / (s : ℝ)
  let z : Fin s → ℝ := fun i ↦ a i ^ s
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin s)), 0 ≤ w i := fun _ _ ↦ by positivity
  have hw' : ∑ i ∈ (Finset.univ : Finset (Fin s)), w i = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hs_pos.ne'
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin s)), 0 ≤ z i := fun i _ ↦ pow_nonneg (ha i) s
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw hw' hz
  have hprod : ∏ i : Fin s, z i ^ w i = ∏ i : Fin s, a i := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [z, w]
    rw [← Real.rpow_natCast (a i) s, ← Real.rpow_mul (ha i),
      mul_one_div_cancel hs_pos.ne', Real.rpow_one]
  have hsum : ∑ i : Fin s, w i * z i = (1 / (s : ℝ)) * ∑ i : Fin s, a i ^ s := by
    dsimp [w, z]; rw [Finset.mul_sum]
  rwa [hprod, hsum] at hgm

private lemma two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma tendsto_div_pow_zero_of_power_saving {f : ℝ → ℝ} {γ δ C P₀ : ℝ}
    (hδ : 0 < δ) (hbd : ∀ {P : ℝ}, P₀ ≤ P → 0 ≤ f P ∧ f P ≤ C * P ^ (γ - δ)) :
    Filter.Tendsto (fun P : ℝ ↦ f P / P ^ γ) Filter.atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_
    (by simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hδ) :
      Filter.Tendsto (fun P : ℝ ↦ C * P ^ (-δ)) Filter.atTop (𝓝 0))
  · rw [Filter.eventually_atTop]
    exact ⟨max 1 P₀, fun P hP ↦ div_nonneg (hbd ((le_max_right _ _).trans hP)).1
      (Real.rpow_nonneg (by linarith [le_max_left 1 P₀]) _)⟩
  · rw [Filter.eventually_atTop]
    refine ⟨max 1 P₀, fun P hP ↦ ?_⟩
    have hP_pos : 0 < P := by linarith [le_max_left 1 P₀]
    have hPγ_pos : 0 < P ^ γ := Real.rpow_pos_of_pos hP_pos γ
    calc f P / P ^ γ ≤ (C * P ^ (γ - δ)) / P ^ γ :=
          div_le_div_of_nonneg_right (hbd ((le_max_right _ _).trans hP)).2 hPγ_pos.le
      _ = C * P ^ (-δ) := by
          rw [mul_div_assoc, ← Real.rpow_sub hP_pos, show γ - δ - γ = -δ by ring]

private lemma integrable_prod_fracExpSum_mul_kernel {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ)
    (L : ℝ) {P : ℝ} (hP : 0 ≤ P) {K : ℝ → ℝ} (hK : Integrable K) :
    Integrable (fun α : ℝ ↦ (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
      CircleMethod.stdExp (-α * L) * (K α : ℂ)) := by
  have hcont : Continuous (fun α : ℝ ↦ (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
      CircleMethod.stdExp (-α * L)) := by
    simp only [fracExpSum_def]; fun_prop
  refine hK.ofReal.bdd_mul (c := P ^ s) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun α ↦ ?_)
  rw [norm_mul, CircleMethod.norm_stdExp, mul_one, norm_prod]
  calc ∏ i : Fin s, ‖fracExpSum θ P (lam i * α)‖
      ≤ ∏ _i : Fin s, P := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
        rw [fracExpSum_def]; exact norm_sum_Icc_stdExp_le hP _
    _ = P ^ s := by simp

/-! ### Part 1: Global kernel-product integrability -/

/-- Global integrability of the exponential-sum product multiplied by `freemanLowerKernel` and
optional phase `CircleMethod.stdExp (-α * L)`. -/
theorem integrable_prod_fracExpSum_mul_freemanLowerKernel {s h : ℕ} (hh : 1 ≤ h) (θ : ℝ)
    (lam : Fin s → ℝ) (L : ℝ) {τ P : ℝ} (hτ : 0 < τ) (hP : Real.exp 1 < P) :
    Integrable (fun α : ℝ ↦ (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
      CircleMethod.stdExp (-α * L) * (freemanLowerKernel h τ P α : ℂ)) :=
  integrable_prod_fracExpSum_mul_kernel θ lam L ((Real.exp_pos 1).le.trans hP.le)
    (integrable_freemanLowerKernel hh hτ hP)

/-- Global integrability of the exponential-sum product multiplied by `freemanUpperKernel` and
optional phase `CircleMethod.stdExp (-α * L)`. -/
theorem integrable_prod_fracExpSum_mul_freemanUpperKernel {s h : ℕ} (hh : 1 ≤ h) (θ : ℝ)
    (lam : Fin s → ℝ) (L : ℝ) {τ P : ℝ} (hτ : 0 < τ) (hP : Real.exp 1 < P) :
    Integrable (fun α : ℝ ↦ (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
      CircleMethod.stdExp (-α * L) * (freemanUpperKernel h τ P α : ℂ)) :=
  integrable_prod_fracExpSum_mul_kernel θ lam L ((Real.exp_pos 1).le.trans hP.le)
    (integrable_freemanUpperKernel hh hτ hP)

/-- Global integrability of the exponential-sum product multiplied by `scaledFejerKernel τ` and
optional phase `CircleMethod.stdExp (-α * L)`. -/
theorem integrable_prod_fracExpSum_mul_scaledFejerKernel {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ)
    (L : ℝ) {τ P : ℝ} (_hτ : 0 < τ) (hP : 0 ≤ P) :
    Integrable (fun α : ℝ ↦ (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
      CircleMethod.stdExp (-α * L) * (scaledFejerKernel τ α : ℂ)) :=
  integrable_prod_fracExpSum_mul_kernel θ lam L hP (integrable_scaledFejerKernel τ)

/-! ### Part 2: Lemma 5.1 (`\label{lemma2.5.1}`) — Trivial-arc integral is $o(P^{s - \theta})$ -/

private lemma trivialArcsPos_subset_iUnion_slab {θ P : ℝ} (hP : 0 < P) :
    trivialArcsPos θ P ⊆ ⋃ m : ℕ, Set.Ico ((2 : ℝ) ^ m * P ^ arcOmega θ)
      ((2 : ℝ) ^ (m + 1) * P ^ arcOmega θ) := by
  intro α hα
  rw [trivialArcsPos_def, Set.mem_Ici] at hα
  have hPω_pos : 0 < P ^ arcOmega θ := Real.rpow_pos_of_pos hP _
  have h1_le : 1 ≤ ⌊α / P ^ arcOmega θ⌋₊ :=
    Nat.le_floor (by simpa using (one_le_div hPω_pos).mpr hα)
  set m : ℕ := Nat.log 2 ⌊α / P ^ arcOmega θ⌋₊
  have hm1 : 2 ^ m ≤ ⌊α / P ^ arcOmega θ⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have hm2 : ⌊α / P ^ arcOmega θ⌋₊ < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hlo : (2 : ℝ) ^ m ≤ α / P ^ arcOmega θ :=
    (by exact_mod_cast hm1 : (2 : ℝ) ^ m ≤ (⌊α / P ^ arcOmega θ⌋₊ : ℝ)).trans
      (Nat.floor_le (div_nonneg (hPω_pos.le.trans hα) hPω_pos.le))
  have hhi : α / P ^ arcOmega θ < (2 : ℝ) ^ (m + 1) := by
    have hfl : (⌊α / P ^ arcOmega θ⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hm2
    linarith [Nat.lt_floor_add_one (α / P ^ arcOmega θ)]
  exact Set.mem_iUnion.mpr ⟨m, (le_div_iff₀ hPω_pos).mp hlo, (div_lt_iff₀ hPω_pos).mp hhi⟩

private lemma trivialArcsNeg_mem_iff_neg (θ P α : ℝ) :
    α ∈ trivialArcsNeg θ P ↔ -α ∈ trivialArcsPos θ P := by
  rw [trivialArcsNeg_def, trivialArcsPos_def, Set.mem_Iic, Set.mem_Ici]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma indicator_trivialArcsNeg_eq {E : Type*} [Zero E] (θ P : ℝ) {g : ℝ → E}
    (hg : ∀ α, g (-α) = g α) :
    (trivialArcsNeg θ P).indicator g = fun α ↦ (trivialArcsPos θ P).indicator g (-α) := by
  ext α
  by_cases hα : α ∈ trivialArcsNeg θ P
  · simp only [Set.indicator_of_mem hα,
      Set.indicator_of_mem ((trivialArcsNeg_mem_iff_neg θ P α).mp hα), hg]
  · simp only [Set.indicator_of_notMem hα,
      Set.indicator_of_notMem (mt (trivialArcsNeg_mem_iff_neg θ P α).mpr hα)]

private lemma trivialArcs_bound_of_kernel_decay {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) {s : ℕ}
    (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    ∃ C_arc P₀ : ℝ, 0 < C_arc ∧ Real.exp 1 < P₀ ∧
      ∀ {P B : ℝ} {K : ℝ → ℝ}, P₀ ≤ P → 0 ≤ B → Continuous K →
        (∀ α, K (-α) = K α) →
        (∀ α, P ^ arcOmega θ ≤ |α| → |K α| ≤ B * |α| ^ (-2 : ℤ)) →
        ∀ L : ℝ,
          ∫ α in trivialArcs θ P, ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) *
              CircleMethod.stdExp (-α * L) * (K α : ℂ)‖ ≤
            C_arc * B * P ^ ((s : ℝ) - θ - 3 * arcOmega θ / 4) := by
  set s₀ : ℕ := (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2)
  set t₀ : ℕ := s₀ / 2
  have hs₀_even : 2 * t₀ = s₀ := Nat.mul_div_cancel' (two_dvd_mul_succ (⌊2 * θ⌋₊ + 1))
  have hs_ge1 : 1 ≤ s := by
    have hs₀_pos : 1 ≤ s₀ := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    exact hs₀_pos.trans hs
  have hω_pos : 0 < arcOmega θ := arcOmega_pos θ
  set ε : ℝ := arcOmega θ / 4
  have hε_pos : 0 < ε := by positivity
  have hi_bd : ∀ i : Fin s, ∃ C_i P_i : ℝ, 0 < C_i ∧ 1 ≤ P_i ∧ ∀ {P κ : ℝ}, P_i ≤ P →
      P ^ arcOmega θ ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖fracExpSum θ P (lam i * α)‖ ^ s ≤
        C_i * κ * P ^ ((s : ℝ) - θ + ε) := by
    intro i
    obtain ⟨C₀, hC₀, hmv⟩ := scaled_fracExpSum_meanValue_le (lam i) hθ hθ_nint
      (by rw [hs₀_even]) hε_pos
    set P_i : ℝ := max 1 ((|lam i|⁻¹) ^ (1 / arcOmega θ))
    refine ⟨C₀, P_i, hC₀, le_max_left _ _, fun {P κ} hP hκ ↦ ?_⟩
    have hP1 : 1 ≤ P := (le_max_left _ _).trans hP
    have hP_pos : 0 < P := by linarith
    have hκ_lam : 1 ≤ κ * |lam i| := by
      have hP_req : (|lam i|⁻¹) ^ (1 / arcOmega θ) ≤ P := (le_max_right _ _).trans hP
      have h1 : |lam i|⁻¹ ≤ P ^ arcOmega θ := by
        have hp := Real.rpow_le_rpow (by positivity) hP_req hω_pos.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hω_pos.ne',
          Real.rpow_one] at hp
      exact (inv_le_iff_one_le_mul₀ (abs_pos.mpr (hlam i))).mp (h1.trans hκ)
    have hcont_s : Continuous (fun α : ℝ ↦ ‖fracExpSum θ P (lam i * α)‖ ^ s) := by
      simp only [fracExpSum_def]; fun_prop
    have hcont_s0 : Continuous (fun α : ℝ ↦ ‖fracExpSum θ P (lam i * α)‖ ^ (2 * t₀)) := by
      simp only [fracExpSum_def]; fun_prop
    have hint : ∫ α in Set.Icc (-κ) κ, ‖fracExpSum θ P (lam i * α)‖ ^ s ≤
        P ^ (s - s₀) * ∫ α in Set.Icc (-κ) κ, ‖fracExpSum θ P (lam i * α)‖ ^ (2 * t₀) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hcont_s.integrableOn_Icc
        (hcont_s0.const_mul (P ^ (s - s₀))).integrableOn_Icc measurableSet_Icc
        fun α _ ↦ ?_
      have htriv : ‖fracExpSum θ P (lam i * α)‖ ≤ P := by
        rw [fracExpSum_def]; exact norm_sum_Icc_stdExp_le hP_pos.le _
      have hpow_split : ‖fracExpSum θ P (lam i * α)‖ ^ s =
          ‖fracExpSum θ P (lam i * α)‖ ^ (s - s₀) *
            ‖fracExpSum θ P (lam i * α)‖ ^ (2 * t₀) := by
        rw [← pow_add, hs₀_even, Nat.sub_add_cancel hs]
      rw [hpow_split]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) htriv (s - s₀)) (pow_nonneg (norm_nonneg _) _)
    calc ∫ α in Set.Icc (-κ) κ, ‖fracExpSum θ P (lam i * α)‖ ^ s
        ≤ P ^ (s - s₀) * (C₀ * κ * P ^ ((2 * t₀ : ℝ) - θ + ε)) :=
          hint.trans (mul_le_mul_of_nonneg_left (hmv hP1 hκ_lam) (by positivity))
      _ = C₀ * κ * (P ^ ((s - s₀ : ℕ) : ℝ) * P ^ ((s₀ : ℝ) - θ + ε)) := by
          rw [← Real.rpow_natCast P (s - s₀),
            show (2 * t₀ : ℝ) = (s₀ : ℝ) by exact_mod_cast hs₀_even]
          ring
      _ = C₀ * κ * P ^ ((s : ℝ) - θ + ε) := by
          rw [← Real.rpow_add hP_pos]
          congr 2
          have hsub : ((s - s₀ : ℕ) : ℝ) = (s : ℝ) - (s₀ : ℝ) := Nat.cast_sub hs
          rw [hsub]; ring
  choose Ci Pi hCi_pos _ hbd_i using hi_bd
  set P₀ : ℝ := max (Real.exp 1 + 1)
    (Finset.univ.sup' ⟨⟨0, hs_ge1⟩, Finset.mem_univ _⟩ Pi)
  have hP₀_exp : Real.exp 1 < P₀ := by
    linarith [le_max_left (Real.exp 1 + 1)
      (Finset.univ.sup' ⟨⟨0, hs_ge1⟩, Finset.mem_univ _⟩ Pi)]
  set C_sum : ℝ := (1 / (s : ℝ)) * ∑ i : Fin s, Ci i
  have hC_sum_pos : 0 < C_sum := by
    have hsum : 0 < ∑ i : Fin s, Ci i :=
      Finset.sum_pos (fun i _ ↦ hCi_pos i) ⟨⟨0, hs_ge1⟩, Finset.mem_univ _⟩
    positivity
  refine ⟨8 * C_sum, P₀, by positivity, hP₀_exp, fun {P B K} hP hB _ hK_even hK_bd L ↦ ?_⟩
  have hP_pos : 0 < P := lt_of_lt_of_le (lt_trans (Real.exp_pos 1) hP₀_exp) hP
  have hPω_pos : 0 < P ^ arcOmega θ := Real.rpow_pos_of_pos hP_pos _
  let F : ℝ → ℝ := fun α ↦ ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) *
    CircleMethod.stdExp (-α * L) * (K α : ℂ)‖
  have hF_cont : Continuous F := by
    dsimp [F]
    have h1 : Continuous (fun α : ℝ ↦ (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
        CircleMethod.stdExp (-α * L) * (K α : ℂ)) := by
      simp only [fracExpSum_def]; fun_prop
    exact h1.norm
  have hF_even : ∀ α : ℝ, F (-α) = F α := fun α ↦ by
    dsimp [F]
    simp only [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real,
      Real.norm_eq_abs, hK_even α, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_neg, ← star_fracExpSum, norm_star]
  let S : ℕ → Set ℝ := fun m ↦ Set.Ico ((2 : ℝ) ^ m * P ^ arcOmega θ)
    ((2 : ℝ) ^ (m + 1) * P ^ arcOmega θ)
  have hSm_bd : ∀ m : ℕ, ∫ α in S m, F α ≤
      (2 * C_sum * B * P ^ ((s : ℝ) - θ - 3 * arcOmega θ / 4)) * (1 / 2 : ℝ) ^ m := fun m ↦ by
    set κ : ℝ := (2 : ℝ) ^ (m + 1) * P ^ arcOmega θ
    have hκ_ge : P ^ arcOmega θ ≤ κ := by
      dsimp [κ]; exact le_mul_of_one_le_left hPω_pos.le (one_le_pow₀ (by norm_num))
    have hSm_sub : S m ⊆ Set.Icc (-κ) κ := fun α hα ↦ by
      rw [Set.mem_Ico] at hα
      have h0 : 0 ≤ α := (by positivity : 0 ≤ (2 : ℝ) ^ m * P ^ arcOmega θ).trans hα.1
      exact ⟨by linarith [h0, hκ_ge, hPω_pos], hα.2.le⟩
    have hK_slab : ∀ α ∈ S m, |K α| ≤ B * ((2 : ℝ) ^ m * P ^ arcOmega θ) ^ (-2 : ℤ) :=
      fun α hα ↦ by
        rw [Set.mem_Ico] at hα
        have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα.1
        have hα_ge_Pω : P ^ arcOmega θ ≤ |α| := by
          rw [abs_of_pos hα_pos]
          exact (le_mul_of_one_le_left hPω_pos.le (one_le_pow₀ (by norm_num))).trans hα.1
        have h1 := hK_bd α hα_ge_Pω
        rw [abs_of_pos hα_pos] at h1
        have hpow : α ^ (-2 : ℤ) ≤ ((2 : ℝ) ^ m * P ^ arcOmega θ) ^ (-2 : ℤ) := by
          rw [zpow_neg, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by decide,
            zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hα.1 2)
        exact h1.trans (mul_le_mul_of_nonneg_left hpow hB)
    have hcont_sum : Continuous (fun α : ℝ ↦
        (B * ((2 : ℝ) ^ m * P ^ arcOmega θ) ^ (-2 : ℤ)) *
          ((1 / (s : ℝ)) * ∑ i : Fin s, ‖fracExpSum θ P (lam i * α)‖ ^ s)) := by
      simp only [fracExpSum_def]; fun_prop
    have hint_slab : ∫ α in S m, F α ≤
        (B * ((2 : ℝ) ^ m * P ^ arcOmega θ) ^ (-2 : ℤ)) *
          ((1 / (s : ℝ)) * ∑ i : Fin s,
            ∫ α in Set.Icc (-κ) κ, ‖fracExpSum θ P (lam i * α)‖ ^ s) := by
      have h1 : ∫ α in S m, F α ≤
          ∫ α in S m, (B * ((2 : ℝ) ^ m * P ^ arcOmega θ) ^ (-2 : ℤ)) *
            ((1 / (s : ℝ)) * ∑ i : Fin s, ‖fracExpSum θ P (lam i * α)‖ ^ s) := by
        refine setIntegral_mono_on (hF_cont.integrableOn_Icc.mono_set hSm_sub)
          (hcont_sum.integrableOn_Icc.mono_set hSm_sub) measurableSet_Ico fun α hα ↦ ?_
        dsimp [F]
        rw [norm_mul, norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real,
          Real.norm_eq_abs, norm_prod, mul_comm]
        exact mul_le_mul (hK_slab α hα) (prod_le_mean_pow hs_ge1 _ fun _ ↦ norm_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      rw [integral_const_mul, integral_const_mul] at h1
      have h2 : ∫ α in S m, ∑ i : Fin s, ‖fracExpSum θ P (lam i * α)‖ ^ s =
          ∑ i : Fin s, ∫ α in S m, ‖fracExpSum θ P (lam i * α)‖ ^ s :=
        integral_finsetSum Finset.univ fun i _ ↦
          ((by simp only [fracExpSum_def]; fun_prop : Continuous fun α ↦
            ‖fracExpSum θ P (lam i * α)‖ ^ s).integrableOn_Icc.mono_set hSm_sub)
      have h3 : ∀ i : Fin s, ∫ α in S m, ‖fracExpSum θ P (lam i * α)‖ ^ s ≤
          ∫ α in Set.Icc (-κ) κ, ‖fracExpSum θ P (lam i * α)‖ ^ s := fun i ↦
        setIntegral_mono_set
          ((by simp only [fracExpSum_def]; fun_prop : Continuous fun α ↦
            ‖fracExpSum θ P (lam i * α)‖ ^ s).integrableOn_Icc)
          (Filter.Eventually.of_forall fun _ ↦ by positivity)
          (MeasureTheory.ae_subset.mpr (by simp [Set.sdiff_eq_empty.mpr hSm_sub]))
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ h3 i) (by positivity)) (by positivity))
    have hPi_le : ∀ i : Fin s, Pi i ≤ P := fun i ↦
      (Finset.le_sup' Pi (Finset.mem_univ i)).trans ((le_max_right _ _).trans hP)
    have hsum_bd : (1 / (s : ℝ)) * ∑ i : Fin s,
          ∫ α in Set.Icc (-κ) κ, ‖fracExpSum θ P (lam i * α)‖ ^ s ≤
        C_sum * κ * P ^ ((s : ℝ) - θ + ε) := by
      calc (1 / (s : ℝ)) * ∑ i : Fin s,
              ∫ α in Set.Icc (-κ) κ, ‖fracExpSum θ P (lam i * α)‖ ^ s
          ≤ (1 / (s : ℝ)) * ∑ i : Fin s, Ci i * κ * P ^ ((s : ℝ) - θ + ε) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              hbd_i i (hPi_le i) hκ_ge) (by positivity)
        _ = C_sum * κ * P ^ ((s : ℝ) - θ + ε) := by
            dsimp [C_sum]; rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
    have hpow_comb :
        ((2 : ℝ) ^ m * P ^ arcOmega θ) ^ (-2 : ℤ) * κ * P ^ ((s : ℝ) - θ + ε) =
        2 * (1 / 2 : ℝ) ^ m * P ^ ((s : ℝ) - θ - 3 * arcOmega θ / 4) := by
      dsimp [κ]
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast, mul_pow, mul_inv,
        ← pow_mul, ← Real.rpow_natCast (P ^ arcOmega θ) 2, ← Real.rpow_mul hP_pos.le,
        ← Real.rpow_neg hP_pos.le]
      have h2m : ((2 : ℝ) ^ (m * 2))⁻¹ * (2 : ℝ) ^ (m + 1) = 2 * (1 / 2 : ℝ) ^ m := by
        rw [pow_succ, one_div, inv_pow]
        have hpow2 : (2 : ℝ) ^ (m * 2) = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
          rw [← pow_add, mul_two]
        rw [hpow2, mul_inv]
        field_simp
      have hP_exp : P ^ (-(arcOmega θ * (2 : ℕ))) * (P ^ arcOmega θ * P ^ ((s : ℝ) - θ + ε)) =
          P ^ ((s : ℝ) - θ - 3 * arcOmega θ / 4) := by
        rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]
        congr 1; dsimp [ε]; ring
      calc ((2 : ℝ) ^ (m * 2))⁻¹ * P ^ (-(arcOmega θ * (2 : ℕ))) *
            ((2 : ℝ) ^ (m + 1) * P ^ arcOmega θ) * P ^ ((s : ℝ) - θ + ε)
          = (((2 : ℝ) ^ (m * 2))⁻¹ * (2 : ℝ) ^ (m + 1)) *
              (P ^ (-(arcOmega θ * (2 : ℕ))) *
                (P ^ arcOmega θ * P ^ ((s : ℝ) - θ + ε))) := by ring
        _ = 2 * (1 / 2 : ℝ) ^ m * P ^ ((s : ℝ) - θ - 3 * arcOmega θ / 4) := by
            rw [h2m, hP_exp]
    calc ∫ α in S m, F α
        ≤ (B * ((2 : ℝ) ^ m * P ^ arcOmega θ) ^ (-2 : ℤ)) *
            (C_sum * κ * P ^ ((s : ℝ) - θ + ε)) :=
          hint_slab.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
      _ = C_sum * B *
            (((2 : ℝ) ^ m * P ^ arcOmega θ) ^ (-2 : ℤ) * κ * P ^ ((s : ℝ) - θ + ε)) := by
          ring
      _ = (2 * C_sum * B * P ^ ((s : ℝ) - θ - 3 * arcOmega θ / 4)) * (1 / 2 : ℝ) ^ m := by
          rw [hpow_comb]; ring
  set A : ℝ := 2 * C_sum * B * P ^ ((s : ℝ) - θ - 3 * arcOmega θ / 4)
  have hlint_pos : ∫⁻ α in trivialArcsPos θ P, ENNReal.ofReal (F α) ≤ ENNReal.ofReal (2 * A) := by
    calc ∫⁻ α in trivialArcsPos θ P, ENNReal.ofReal (F α)
        ≤ ∫⁻ α in ⋃ m : ℕ, S m, ENNReal.ofReal (F α) :=
          lintegral_mono_set (trivialArcsPos_subset_iUnion_slab hP_pos)
      _ ≤ ∑' m : ℕ, ∫⁻ α in S m, ENNReal.ofReal (F α) := lintegral_iUnion_le S _
      _ = ∑' m : ℕ, ENNReal.ofReal (∫ α in S m, F α) := by
          refine tsum_congr fun m ↦ ?_
          have hκ_sub : S m ⊆ Set.Icc (-((2 : ℝ) ^ (m + 1) * P ^ arcOmega θ))
              ((2 : ℝ) ^ (m + 1) * P ^ arcOmega θ) := fun α hα ↦ by
            rw [Set.mem_Ico] at hα
            exact ⟨by linarith [hα.1,
              show (0 : ℝ) ≤ (2 : ℝ) ^ m * P ^ arcOmega θ by positivity], hα.2.le⟩
          exact (ofReal_integral_eq_lintegral_ofReal
            (hF_cont.integrableOn_Icc.mono_set hκ_sub)
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (A * (1 / 2 : ℝ) ^ m) :=
          tsum_le_tsum fun m ↦ ENNReal.ofReal_le_ofReal (hSm_bd m)
      _ = ENNReal.ofReal (2 * A) := by
          have hsumm : Summable (fun m : ℕ ↦ A * (1 / 2 : ℝ) ^ m) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left A
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsumm,
            tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
            show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num, mul_comm A 2]
  have hm_pos : MeasurableSet (trivialArcsPos θ P) := by
    rw [trivialArcsPos_def]; exact measurableSet_Ici
  have hm_neg : MeasurableSet (trivialArcsNeg θ P) := by
    rw [trivialArcsNeg_def]; exact measurableSet_Iic
  have hfin_pos : ∫⁻ α in trivialArcsPos θ P, ENNReal.ofReal (F α) < ⊤ :=
    hlint_pos.trans_lt ENNReal.ofReal_lt_top
  have hint_p : IntegrableOn F (trivialArcsPos θ P) := by
    refine ⟨hF_cont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun α ↦ ‖F α‖ₑ) = fun α ↦ ENNReal.ofReal (F α) := by
      ext α; exact Real.eNorm_of_nonneg (norm_nonneg _)
    rwa [hnorm]
  have hint_pos : ∫ α in trivialArcsPos θ P, F α ≤ 2 * A := by
    have heq := ofReal_integral_eq_lintegral_ofReal hint_p
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (heq.le.trans hlint_pos)
  have hint_neg : ∫ α in trivialArcsNeg θ P, F α ≤ 2 * A := by
    have hneg_eq : ∫ α in trivialArcsNeg θ P, F α = ∫ α in trivialArcsPos θ P, F α := by
      rw [← integral_indicator hm_neg, ← integral_indicator hm_pos,
        indicator_trivialArcsNeg_eq θ P hF_even, integral_neg_eq_self]
    rw [hneg_eq]; exact hint_pos
  have htriv_union : ∫ α in trivialArcs θ P, F α ≤
      (∫ α in trivialArcsPos θ P, F α) + (∫ α in trivialArcsNeg θ P, F α) := by
    rw [trivialArcs_eq_union hP_pos]
    have hdisj : Disjoint (trivialArcsPos θ P) (trivialArcsNeg θ P) := by
      rw [Set.disjoint_left]; intro α h1 h2
      rw [trivialArcsPos_def, Set.mem_Ici] at h1
      rw [trivialArcsNeg_def, Set.mem_Iic] at h2
      linarith
    have hint_n : IntegrableOn F (trivialArcsNeg θ P) := by
      have hneg_l : ∫⁻ α in trivialArcsNeg θ P, ENNReal.ofReal (F α) =
          ∫⁻ α in trivialArcsPos θ P, ENNReal.ofReal (F α) := by
        rw [← lintegral_indicator hm_neg, ← lintegral_indicator hm_pos,
          indicator_trivialArcsNeg_eq θ P (fun α ↦ by rw [hF_even])]
        exact lintegral_neg_eq_self _
      refine ⟨hF_cont.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hnorm : (fun α ↦ ‖F α‖ₑ) = fun α ↦ ENNReal.ofReal (F α) := by
        ext α; exact Real.eNorm_of_nonneg (norm_nonneg _)
      rw [hnorm, hneg_l]
      exact hfin_pos
    rw [setIntegral_union hdisj hm_neg hint_p hint_n]
  calc ∫ α in trivialArcs θ P, F α
      ≤ 2 * A + 2 * A := htriv_union.trans (add_le_add hint_pos hint_neg)
    _ = 8 * C_sum * B * P ^ ((s : ℝ) - θ - 3 * arcOmega θ / 4) := by dsimp [A]; ring

/-- **Lemma 5.1** (`\label{lemma2.5.1}`): power-saving trivial-arc upper bound for both
`freemanLowerKernel` and `freemanUpperKernel` with optional phase
`CircleMethod.stdExp (-α * L)`. -/
theorem norm_setIntegral_trivialArcs_stdExp_le {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) {s h : ℕ} (hh : 1 ≤ h)
    (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ C P₀ : ℝ, 0 < δ ∧ 0 < C ∧ Real.exp 1 < P₀ ∧ ∀ (L : ℝ) {P : ℝ}, P₀ ≤ P →
      (∫ α in trivialArcs θ P, ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          CircleMethod.stdExp (-α * L) * (freemanLowerKernel h τ P α : ℂ)‖) ≤
        C * P ^ ((s : ℝ) - θ - δ) ∧
      (∫ α in trivialArcs θ P, ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          CircleMethod.stdExp (-α * L) * (freemanUpperKernel h τ P α : ℂ)‖) ≤
        C * P ^ ((s : ℝ) - θ - δ) := by
  obtain ⟨C_arc, P₀, hC_arc, hP₀_exp, hbd⟩ :=
    trivialArcs_bound_of_kernel_decay hθ hθ_nint hs hlam
  have hω_pos : 0 < arcOmega θ := arcOmega_pos θ
  set η : ℝ := arcOmega θ / (4 * (h : ℝ))
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hη_pos : 0 < η := by positivity
  set C_K : ℝ := ((h : ℝ) / τ) ^ h * η⁻¹ ^ h
  refine ⟨arcOmega θ / 2, C_arc * C_K, P₀, by positivity, by positivity, hP₀_exp,
    fun L {P} hP ↦ ?_⟩
  have hP_exp : Real.exp 1 < P := hP₀_exp.trans_le hP
  have hP_pos : 0 < P := (Real.exp_pos 1).trans hP_exp
  have hPω_ge1 : 1 ≤ P ^ arcOmega θ := Real.one_le_rpow
    ((by linarith [Real.add_one_lt_exp (one_ne_zero)] : 1 ≤ Real.exp 1).trans hP_exp.le)
    hω_pos.le
  set B : ℝ := C_K * P ^ (arcOmega θ / 4)
  have hB_nn : 0 ≤ B := by positivity
  have hlog_pow : ((h : ℝ) / τ) ^ h * (Real.log P) ^ h ≤ B := by
    have hlog := Real.log_le_rpow_div hP_pos.le hη_pos
    have hlog_pow1 : (Real.log P) ^ h ≤ (η⁻¹ * P ^ η) ^ h :=
      pow_le_pow_left₀
        (Real.log_nonneg (by linarith [Real.add_one_lt_exp (one_ne_zero), hP_exp]))
        (hlog.trans_eq (by ring)) h
    rw [mul_pow, ← Real.rpow_natCast (P ^ η) h, ← Real.rpow_mul hP_pos.le,
      show η * (h : ℝ) = arcOmega θ / 4 by dsimp [η]; field_simp [hh_pos.ne']] at hlog_pow1
    calc ((h : ℝ) / τ) ^ h * (Real.log P) ^ h
        ≤ ((h : ℝ) / τ) ^ h * (η⁻¹ ^ h * P ^ (arcOmega θ / 4)) :=
          mul_le_mul_of_nonneg_left hlog_pow1 (by positivity)
      _ = B := by dsimp [B, C_K]; ring
  have h_one : ∀ (K : ℝ → ℝ), Continuous K → (∀ α, K (-α) = K α) →
      (∀ α, P ^ arcOmega θ ≤ |α| →
        |K α| ≤ ((h : ℝ) / τ) ^ h * (Real.log P) ^ h * |α| ^ (-(h + 1 : ℤ))) →
      ∫ α in trivialArcs θ P, ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          CircleMethod.stdExp (-α * L) * (K α : ℂ)‖ ≤
        C_arc * C_K * P ^ ((s : ℝ) - θ - arcOmega θ / 2) := by
    intro K hK_cont hK_even hK_decay
    have hK_bd : ∀ α, P ^ arcOmega θ ≤ |α| → |K α| ≤ B * |α| ^ (-2 : ℤ) := fun α hα ↦ by
      have hα_ge1 : 1 ≤ |α| := hPω_ge1.trans hα
      have hzpow : |α| ^ (-(h + 1 : ℤ)) ≤ |α| ^ (-2 : ℤ) := by
        rw [zpow_neg, zpow_neg, show (h + 1 : ℤ) = ((h + 1 : ℕ) : ℤ) by omega,
          show (2 : ℤ) = ((2 : ℕ) : ℤ) by decide, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hα_ge1 (by omega))
      calc |K α| ≤ ((h : ℝ) / τ) ^ h * (Real.log P) ^ h * |α| ^ (-(h + 1 : ℤ)) := hK_decay α hα
        _ ≤ B * |α| ^ (-2 : ℤ) :=
            mul_le_mul hlog_pow hzpow (by positivity) hB_nn
    have h1 := hbd hP hB_nn hK_cont hK_even hK_bd L
    have hexp_eq : C_arc * B * P ^ ((s : ℝ) - θ - 3 * arcOmega θ / 4) =
        C_arc * C_K * P ^ ((s : ℝ) - θ - arcOmega θ / 2) := by
      dsimp [B]
      have hPrpow : P ^ (arcOmega θ / 4) * P ^ ((s : ℝ) - θ - 3 * arcOmega θ / 4) =
          P ^ ((s : ℝ) - θ - arcOmega θ / 2) := by
        rw [← Real.rpow_add hP_pos]; congr 1; ring
      calc C_arc * (C_K * P ^ (arcOmega θ / 4)) * P ^ ((s : ℝ) - θ - 3 * arcOmega θ / 4)
          = C_arc * C_K * (P ^ (arcOmega θ / 4) * P ^ ((s : ℝ) - θ - 3 * arcOmega θ / 4)) := by
              ring
        _ = C_arc * C_K * P ^ ((s : ℝ) - θ - arcOmega θ / 2) := by rw [hPrpow]
    exact h1.trans_eq hexp_eq
  refine ⟨h_one (freemanLowerKernel h τ P) ?_ (freemanLowerKernel_neg h τ P) ?_,
    h_one (freemanUpperKernel h τ P) ?_ (freemanUpperKernel_neg h τ P) ?_⟩
  · rw [funext (freemanLowerKernel_def h τ P)]; exact continuous_freemanKernel _ _ _
  · intro α hα
    exact abs_freemanLowerKernel_le_log_pow hh hτ hP_exp (abs_pos.mp (by linarith))
  · rw [funext (freemanUpperKernel_def h τ P)]; exact continuous_freemanKernel _ _ _
  · intro α hα
    exact abs_freemanUpperKernel_le_log_pow hh hτ hP_exp (abs_pos.mp (by linarith))

/-- **Lemma 5.1** (`\label{lemma2.5.1}`): power-saving trivial-arc upper bound for both
`freemanLowerKernel` and `freemanUpperKernel`. -/
theorem norm_setIntegral_trivialArcs_le {θ : ℝ} (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    {s h : ℕ} (hh : 1 ≤ h) (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ C P₀ : ℝ, 0 < δ ∧ 0 < C ∧ Real.exp 1 < P₀ ∧ ∀ {P : ℝ}, P₀ ≤ P →
      (∫ α in trivialArcs θ P, ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          (freemanLowerKernel h τ P α : ℂ)‖) ≤ C * P ^ ((s : ℝ) - θ - δ) ∧
      (∫ α in trivialArcs θ P, ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          (freemanUpperKernel h τ P α : ℂ)‖) ≤ C * P ^ ((s : ℝ) - θ - δ) := by
  obtain ⟨δ, C, P₀, hδ, hC, hP₀, hbd⟩ :=
    norm_setIntegral_trivialArcs_stdExp_le hθ hθ_nint hh hs hlam hτ
  refine ⟨δ, C, P₀, hδ, hC, hP₀, fun {P} hP ↦ ?_⟩
  simpa only [mul_zero, CircleMethod.stdExp_zero, mul_one] using hbd 0 hP

/-- Power-saving trivial-arc upper bound for `scaledFejerKernel τ` with optional phase
`CircleMethod.stdExp (-α * ν)` (used in Section 8 `(2.8.5)`). -/
theorem norm_setIntegral_trivialArcs_fejer_le {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) {s : ℕ}
    (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ C P₀ : ℝ, 0 < δ ∧ 0 < C ∧ Real.exp 1 < P₀ ∧ ∀ (ν : ℝ) {P : ℝ}, P₀ ≤ P →
      (∫ α in trivialArcs θ P, ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          CircleMethod.stdExp (-α * ν) * (scaledFejerKernel τ α : ℂ)‖) ≤
        C * P ^ ((s : ℝ) - θ - δ) := by
  obtain ⟨C_arc, P₀, hC_arc, hP₀_exp, hbd⟩ :=
    trivialArcs_bound_of_kernel_decay hθ hθ_nint hs hlam
  have hω_pos : 0 < arcOmega θ := arcOmega_pos θ
  set B : ℝ := (Real.pi ^ 2 * τ)⁻¹
  have hB_pos : 0 < B := by positivity
  refine ⟨3 * arcOmega θ / 4, C_arc * B, P₀, by positivity, by positivity, hP₀_exp,
    fun ν {P} hP ↦ ?_⟩
  have hP_exp : Real.exp 1 < P := hP₀_exp.trans_le hP
  have hPω_pos : 0 < P ^ arcOmega θ :=
    Real.rpow_pos_of_pos ((Real.exp_pos 1).trans hP_exp) _
  refine hbd hP hB_pos.le (continuous_scaledFejerKernel τ) (scaledFejerKernel_neg τ)
    (fun α hα ↦ ?_) ν
  have hα_ne : α ≠ 0 := abs_pos.mp (hPω_pos.trans_le hα)
  rw [abs_of_nonneg (scaledFejerKernel_nonneg hτ.le α), zpow_neg,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) by decide, zpow_natCast, sq_abs]
  calc scaledFejerKernel τ α ≤ (Real.pi ^ 2 * τ * α ^ 2)⁻¹ :=
        scaledFejerKernel_le_inv_sq hτ hα_ne
    _ = B * (α ^ 2)⁻¹ := by dsimp [B]; rw [mul_inv]

/-- $o(P^{s - \theta})$ limit form of **Lemma 5.1** (`\label{lemma2.5.1}`) for both
`freemanLowerKernel` and `freemanUpperKernel` (both absolute and signed integral norms). -/
theorem tendsto_trivialArcs_integral_div_pow_zero {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) {s h : ℕ} (hh : 1 ≤ h)
    (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) {τ : ℝ} (hτ : 0 < τ) (L : ℝ) :
    Filter.Tendsto (fun P : ℝ ↦ (∫ α in trivialArcs θ P,
      ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) * CircleMethod.stdExp (-α * L) *
        (freemanLowerKernel h τ P α : ℂ)‖) / P ^ ((s : ℝ) - θ)) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun P : ℝ ↦ (∫ α in trivialArcs θ P,
      ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) * CircleMethod.stdExp (-α * L) *
        (freemanUpperKernel h τ P α : ℂ)‖) / P ^ ((s : ℝ) - θ)) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun P : ℝ ↦ ‖∫ α in trivialArcs θ P,
      (∏ i : Fin s, fracExpSum θ P (lam i * α)) * CircleMethod.stdExp (-α * L) *
        (freemanLowerKernel h τ P α : ℂ)‖ / P ^ ((s : ℝ) - θ)) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun P : ℝ ↦ ‖∫ α in trivialArcs θ P,
      (∏ i : Fin s, fracExpSum θ P (lam i * α)) * CircleMethod.stdExp (-α * L) *
        (freemanUpperKernel h τ P α : ℂ)‖ / P ^ ((s : ℝ) - θ)) Filter.atTop (𝓝 0) := by
  obtain ⟨δ, _, _, hδ, _, _, hbd⟩ :=
    norm_setIntegral_trivialArcs_stdExp_le hθ hθ_nint hh hs hlam hτ
  have hm_triv : ∀ P : ℝ, MeasurableSet (trivialArcs θ P) := fun P ↦ by
    rw [trivialArcs_def]; exact (isClosed_le continuous_const continuous_abs).measurableSet
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tendsto_div_pow_zero_of_power_saving hδ fun {P} hP ↦
      ⟨setIntegral_nonneg (hm_triv P) fun _ _ ↦ norm_nonneg _, (hbd L hP).1⟩
  · exact tendsto_div_pow_zero_of_power_saving hδ fun {P} hP ↦
      ⟨setIntegral_nonneg (hm_triv P) fun _ _ ↦ norm_nonneg _, (hbd L hP).2⟩
  · exact tendsto_div_pow_zero_of_power_saving hδ fun hP ↦
      ⟨norm_nonneg _, (norm_integral_le_integral_norm _).trans (hbd L hP).1⟩
  · exact tendsto_div_pow_zero_of_power_saving hδ fun hP ↦
      ⟨norm_nonneg _, (norm_integral_le_integral_norm _).trans (hbd L hP).2⟩

/-- $o(P^{s - \theta})$ limit form of **Lemma 5.1** for `scaledFejerKernel τ` with optional
phase `CircleMethod.stdExp (-α * ν)`. -/
theorem tendsto_trivialArcs_fejer_integral_div_pow_zero {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) {s : ℕ}
    (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) {τ : ℝ} (hτ : 0 < τ) (ν : ℝ) :
    Filter.Tendsto (fun P : ℝ ↦ (∫ α in trivialArcs θ P,
      ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) * CircleMethod.stdExp (-α * ν) *
        (scaledFejerKernel τ α : ℂ)‖) / P ^ ((s : ℝ) - θ)) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun P : ℝ ↦ ‖∫ α in trivialArcs θ P,
      (∏ i : Fin s, fracExpSum θ P (lam i * α)) * CircleMethod.stdExp (-α * ν) *
        (scaledFejerKernel τ α : ℂ)‖ / P ^ ((s : ℝ) - θ)) Filter.atTop (𝓝 0) := by
  obtain ⟨δ, _, _, hδ, _, _, hbd⟩ :=
    norm_setIntegral_trivialArcs_fejer_le hθ hθ_nint hs hlam hτ
  have hm_triv : ∀ P : ℝ, MeasurableSet (trivialArcs θ P) := fun P ↦ by
    rw [trivialArcs_def]; exact (isClosed_le continuous_const continuous_abs).measurableSet
  refine ⟨?_, ?_⟩
  · exact tendsto_div_pow_zero_of_power_saving hδ fun {P} hP ↦
      ⟨setIntegral_nonneg (hm_triv P) fun _ _ ↦ norm_nonneg _, hbd ν hP⟩
  · exact tendsto_div_pow_zero_of_power_saving hδ fun hP ↦
      ⟨norm_nonneg _, (norm_integral_le_integral_norm _).trans (hbd ν hP)⟩

end Papers.arxiv_2107_14536
