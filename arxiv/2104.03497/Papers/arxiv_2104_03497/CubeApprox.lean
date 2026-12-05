module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moyan Qin, Huoxiong Wu, Qingying Xue, "The
   limiting weak type behaviors and The lower bound for a new weak $L\log L$ type norm of strong
   maximal operators", arXiv:2104.03497 (v1), https://arxiv.org/abs/2104.03497. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03497.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous Cube Approximation and Four-Term Decomposition

This module formalizes the tail-cutoff bound `exists_cube_tail_lt` and the four-term continuous
cube approximation `f₁, f₂, f₃, f₄` (`exists_continuous_cube_approx_at`,
`exists_continuous_cube_approx`) for functions in $L_{\Phi_n}(\mathbb{R}^n)$ from Qin–Wu–Xue
(`arXiv:2104.03497`, v1, `QWX-210408-2.tex`:239–262, 515, 566–578) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2104_03497

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- The closed coordinate cube `[-r, r]^n` in `Fin n → ℝ`. -/
def cubeBox (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun _ : Fin n ↦ Set.Icc (-r) r

theorem cubeBox_def (n : ℕ) (r : ℝ) :
    cubeBox n r = Set.univ.pi fun _ : Fin n ↦ Set.Icc (-r) r := by rfl

@[simp]
theorem mem_cubeBox {n : ℕ} {r : ℝ} {y : Fin n → ℝ} :
    y ∈ cubeBox n r ↔ ∀ k : Fin n, -r ≤ y k ∧ y k ≤ r := by
  rw [cubeBox_def]; simp only [Set.mem_univ_pi, Set.mem_Icc]

/-- Measurability of the closed coordinate cube `cubeBox n r`. -/
theorem measurableSet_cubeBox (n : ℕ) (r : ℝ) : MeasurableSet (cubeBox n r) := by
  rw [cubeBox_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Lebesgue volume of the closed coordinate cube `cubeBox n r` for `0 ≤ r`. -/
theorem volume_cubeBox (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume (cubeBox n r) = ENNReal.ofReal ((2 * r) ^ n) := by
  rw [cubeBox_def, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show r - -r = 2 * r by ring, ← ENNReal.ofReal_pow (by positivity)]

/-- For any `f ∈ L_{Φ_n}(ℝ^n)` and `ε > 0`, the `L_{Φ_n}` modular tail outside `[-r, r]^n` is at
most `ε` for all sufficiently large `r`. -/
theorem exists_cube_tail_lt {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r₀ : ℝ, 1 < r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      elPhiNorm n ((Set.univ.pi fun _ : Fin n ↦ Set.Icc (-r) r)ᶜ.indicator (fun y ↦ |f y|)) ≤
        ENNReal.ofReal ε := by
  let g : ℕ → (Fin n → ℝ) → ℝ := fun R y ↦ (cubeBox n R)ᶜ.indicator (fun z ↦ phiN n |f z|) y
  have hg_m : ∀ R : ℕ, AEStronglyMeasurable (g R) volume := fun R ↦
    hf.integrable_phiN.aestronglyMeasurable.indicator (measurableSet_cubeBox n R).compl
  have hg_bd : ∀ R : ℕ, ∀ᵐ y ∂volume, ‖g R y‖ ≤ phiN n |f y| := fun R ↦ .of_forall fun y ↦ by
    rw [Real.norm_eq_abs]; dsimp [g]; by_cases hy : y ∈ (cubeBox n R)ᶜ
    · rw [Set.indicator_of_mem hy, abs_of_nonneg (phiN_nonneg n _)]
    · rw [Set.indicator_of_notMem hy, abs_zero]; exact phiN_nonneg n _
  have hg_lim : ∀ᵐ y ∂volume, Tendsto (fun R : ℕ ↦ g R y) atTop (𝓝 0) := .of_forall fun y ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge (∑ k : Fin n, |y k|)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun R hR ↦ ?_)
    have hybox : y ∈ cubeBox n R := mem_cubeBox.mpr fun k ↦ abs_le.mp <|
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (y j)) (Finset.mem_univ k)).trans
        (hN.trans (by exact_mod_cast hR))
    simp [g, hybox]
  have htend := tendsto_integral_of_dominated_convergence (fun y ↦ phiN n |f y|)
    hg_m hf.integrable_phiN hg_bd hg_lim
  rw [integral_zero] at htend
  obtain ⟨R₀, hR₀⟩ := (htend.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  let R₁ : ℕ := max R₀ 2
  refine ⟨R₁, by exact_mod_cast (by omega : 1 < R₁), fun r hr ↦ ?_⟩
  have hsub : (cubeBox n r)ᶜ ⊆ (cubeBox n R₁)ᶜ := Set.compl_subset_compl.mpr fun y hy ↦ by
    rw [mem_cubeBox] at hy ⊢; exact fun k ↦ ⟨by linarith [(hy k).1], by linarith [(hy k).2]⟩
  have hmem : MemLPhi n ((cubeBox n r)ᶜ.indicator (fun y ↦ |f y|)) :=
    hf.abs.indicator (measurableSet_cubeBox n r).compl
  change elPhiNorm n ((cubeBox n r)ᶜ.indicator (fun y ↦ |f y|)) ≤ ENNReal.ofReal ε
  rw [elPhiNorm_eq_ofReal_lPhiNorm hmem]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hR₀ R₁ (le_max_left R₀ 2)).le)
  rw [lPhiNorm_def]
  refine integral_mono hmem.integrable_phiN
    (hf.integrable_phiN.indicator (measurableSet_cubeBox n R₁).compl) fun y ↦ ?_
  by_cases hy : y ∈ (cubeBox n r)ᶜ
  · simp [g, hy, hsub hy]
  · rw [Set.indicator_of_notMem hy, abs_zero, show phiN n 0 = 0 by rw [phiN_apply]; simp]
    exact Set.indicator_nonneg (fun _ _ ↦ phiN_nonneg n _) y

private noncomputable def clampR (M t : ℝ) : ℝ := max (-M) (min t M)

private lemma abs_clampR_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |clampR M t| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private lemma abs_sub_clampR_le_self {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |t - clampR M t| ≤ |t| := by
  dsimp [clampR]; rcases le_or_gt t M with htM | htM
  · rcases le_or_gt (-M) t with hMt | hMt
    · simp [min_eq_left htM, max_eq_right hMt]
    · rw [min_eq_left htM, max_eq_left hMt.le, abs_of_nonpos (by linarith),
        abs_of_neg (by linarith)]; linarith
  · rw [min_eq_right htM.le, max_eq_right (by linarith), abs_of_pos (by linarith),
      abs_of_pos (by linarith)]; linarith

private lemma abs_sub_clampR_le_of_abs_le {M a : ℝ} (ha : |a| ≤ M) (b : ℝ) :
    |a - clampR M b| ≤ |a - b| := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha; dsimp [clampR]; rcases le_or_gt b M with hbM | hbM
  · rcases le_or_gt (-M) b with hMb | hMb
    · rw [min_eq_left hbM, max_eq_right hMb]
    · rw [min_eq_left hbM, max_eq_left hMb.le, abs_of_nonneg (by linarith),
        abs_of_pos (by linarith)]; linarith
  · rw [min_eq_right hbM.le, max_eq_right (by linarith), abs_of_nonpos (by linarith),
      abs_of_neg (by linarith)]; linarith

private lemma phiN_max_le_add (n : ℕ) (a b : ℝ) : phiN n (max a b) ≤ phiN n a + phiN n b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (phiN_nonneg n a)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (phiN_nonneg n b)

private lemma phiN_add_le_const (n : ℕ) (a b : ℝ) :
    phiN n |a + b| ≤ 2 ^ (n - 1) * phiN n 2 * (phiN n |a| + phiN n |b|) := by
  have h1 : phiN n |a + b| ≤ phiN n (2 * max |a| |b|) :=
    phiN_mono n (by linarith [abs_add_le a b, le_max_left |a| |b|, le_max_right |a| |b|])
  have h2 : phiN n (2 * max |a| |b|) ≤ 2 ^ (n - 1) * phiN n 2 * phiN n (max |a| |b|) := by
    simpa [mul_assoc] using phiN_mul_le n (by norm_num : (0 : ℝ) ≤ 2)
      (le_max_of_le_left (abs_nonneg a))
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (phiN_max_le_add n |a| |b|)
    (mul_nonneg (by positivity) (phiN_nonneg n 2))))

private lemma phiN_le_const_mul_abs_of_le {n : ℕ} {t M : ℝ} (ht : 0 ≤ t) (htM : t ≤ M) :
    phiN n t ≤ (1 + (max (Real.log M) 0) ^ (n - 1)) * t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [phiN_apply]
  · rw [phiN_apply, max_eq_left ht_pos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max_right 0 (Real.log_le_log ht_pos htM)) _)) ht_pos.le

private lemma phiN_le_two_pow_add_three {n : ℕ} (hn : 1 ≤ n) {a b c d : ℝ}
    (hle : a ≤ b + c + d) :
    phiN n a ≤ 2 ^ (2 * n + 2) * (phiN n b + phiN n c + phiN n d) := by
  let m := max b (max c d)
  have hle3 : a ≤ 3 * m := by
    linarith [hle, le_max_left b (max c d), le_trans (le_max_left c d) (le_max_right b _),
      le_trans (le_max_right c d) (le_max_right b _)]
  have hlog32 : Real.log 3 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).mpr <| by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
  have hpow : (Real.log 3) ^ (n - 1) ≤ (2 : ℝ) ^ (n - 1) :=
    pow_le_pow_left₀ (Real.log_pos (by norm_num)).le hlog32 (n - 1)
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
  have hcoeff : 3 * 2 ^ (n - 1) * (1 + (Real.log 3) ^ (n - 1)) ≤ (2 : ℝ) ^ (2 * n + 2) := by
    calc 3 * 2 ^ (n - 1) * (1 + (Real.log 3) ^ (n - 1))
        ≤ 4 * 2 ^ (n - 1) * (2 ^ (n - 1) + 2 ^ (n - 1)) := by gcongr; norm_num
      _ = (2 : ℝ) ^ (2 * n + 1) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
            show (2 : ℝ) ^ (n - 1) + 2 ^ (n - 1) = 2 * 2 ^ (n - 1) by ring,
            ← pow_succ', ← pow_add, ← pow_add]; congr 1; omega
      _ ≤ (2 : ℝ) ^ (2 * n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hm_sum : phiN n m ≤ phiN n b + phiN n c + phiN n d := by
    have := (phiN_max_le_add n b (max c d)).trans (add_le_add le_rfl (phiN_max_le_add n c d))
    linarith
  exact (phiN_mono n hle3).trans ((phiN_three_mul_le n m).trans
    ((mul_le_mul_of_nonneg_right hcoeff (phiN_nonneg n m)).trans
      (mul_le_mul_of_nonneg_left hm_sum (by positivity))))

private lemma memLPhi_cubeBox_of_bdd {n : ℕ} {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    {g : (Fin n → ℝ) → ℝ} (hg : AEStronglyMeasurable g volume)
    (hbd : ∀ y ∈ cubeBox n r, |g y| ≤ C) : MemLPhi n ((cubeBox n r).indicator g) :=
  memLPhi_of_bounded_finiteMeasureSupport (C := C) (volume_cubeBox n hr ▸ ENNReal.ofReal_lt_top)
    (hg.indicator (measurableSet_cubeBox n r)) (.of_forall fun y ↦ by
      by_cases hy : y ∈ cubeBox n r
      · rw [Set.indicator_of_mem hy]; exact hbd y hy
      · rw [Set.indicator_of_notMem hy, abs_zero]; exact hC)
    (.of_forall fun y hy ↦ Set.indicator_of_notMem hy _)

private lemma exists_clamp_phiN_tail {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f)
    {rε δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 1 ≤ M ∧
      Integrable (fun y ↦ (cubeBox n rε).indicator
        (fun z ↦ phiN n |f z - clampR (M : ℝ) (f z)|) y) volume ∧
      ∫ y, (cubeBox n rε).indicator
        (fun z ↦ phiN n |f z - clampR (M : ℝ) (f z)|) y ≤ δ := by
  let h : ℕ → (Fin n → ℝ) → ℝ :=
    fun M y ↦ (cubeBox n rε).indicator (fun z ↦ phiN n |f z - clampR (M : ℝ) (f z)|) y
  have hh_m : ∀ M : ℕ, AEStronglyMeasurable (h M) volume := fun M ↦
    ((phiN_mono n).measurable.comp_aemeasurable (hf.aestronglyMeasurable.sub
      ((continuous_const.max (continuous_id.min continuous_const)).comp_aestronglyMeasurable
        hf.aestronglyMeasurable)).norm.aemeasurable).aestronglyMeasurable.indicator
      (measurableSet_cubeBox n rε)
  have hh_bd : ∀ M : ℕ, ∀ᵐ y ∂volume, ‖h M y‖ ≤ phiN n |f y| := fun M ↦ .of_forall fun y ↦ by
    rw [Real.norm_eq_abs]; dsimp [h]; by_cases hy : y ∈ cubeBox n rε
    · rw [Set.indicator_of_mem hy, abs_of_nonneg (phiN_nonneg n _)]
      exact phiN_mono n (abs_sub_clampR_le_self (Nat.cast_nonneg M) (f y))
    · rw [Set.indicator_of_notMem hy, abs_zero]; exact phiN_nonneg n _
  have hh_lim : ∀ᵐ y ∂volume, Tendsto (fun M : ℕ ↦ h M y) atTop (𝓝 0) := .of_forall fun y ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge |f y|
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun M hM ↦ ?_)
    have hle := abs_le.mp (hN.trans (by exact_mod_cast hM : (N : ℝ) ≤ M))
    have hcl : clampR (M : ℝ) (f y) = f y := by
      dsimp [clampR]; rw [min_eq_left hle.2, max_eq_right hle.1]
    by_cases hy : y ∈ cubeBox n rε <;> simp [h, hy, hcl]
  have htend := tendsto_integral_of_dominated_convergence (fun y ↦ phiN n |f y|)
    hh_m hf.integrable_phiN hh_bd hh_lim
  rw [integral_zero] at htend
  obtain ⟨M₀, hM₀⟩ := (htend.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
  exact ⟨max M₀ 1, le_max_right _ _, hf.integrable_phiN.mono' (hh_m _) (hh_bd _),
    (hM₀ (max M₀ 1) (le_max_left _ _)).le⟩

/-- Given a tail radius `r_ε > 1` whose outer `L_{Φ_n}` error is at most `ε`, constructs the
continuous cube approximation `f₁` supported on `[-r_ε, r_ε]^n` and error functions `f₂, f₃, f₄`. -/
theorem exists_continuous_cube_approx_at {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℝ) → ℝ}
    (hf : MemLPhi n f) {ε rε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (hrε : 1 < rε)
    (htail : elPhiNorm n ((Set.univ.pi fun _ : Fin n ↦ Set.Icc (-rε) rε)ᶜ.indicator
      (fun y ↦ |f y|)) ≤ ENNReal.ofReal ε) :
    ∃ (Aε : ℝ) (f₁ f₂ f₃ f₄ : (Fin n → ℝ) → ℝ), 0 < Aε ∧
      ContinuousOn f₁ (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-rε) rε) ∧
      (∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), f₁ y = 0) ∧
      (∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε) ∧
      (∀ y, 0 ≤ f₁ y) ∧ (∀ y, 0 ≤ f₂ y) ∧ (∀ y, 0 ≤ f₃ y) ∧ (∀ y, 0 ≤ f₄ y) ∧
      (∀ y, f₄ y = (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-rε) rε).indicator
        (fun _ ↦ ε / (2 * rε) ^ n) y) ∧
      (∀ y, f₁ y - f₃ y - f₄ y ≤ |f y| ∧ |f y| ≤ f₁ y + f₂ y + f₃ y ∧ f₁ y ≤ |f y| + f₃ y + f₄ y) ∧
      MemLPhi n f₁ ∧ MemLPhi n f₂ ∧ MemLPhi n f₃ ∧ MemLPhi n f₄ ∧
      elPhiNorm n f₂ ≤ ENNReal.ofReal ε ∧ elPhiNorm n f₃ ≤ ENNReal.ofReal ε ∧
      elPhiNorm n f₄ ≤ ENNReal.ofReal (2 * ε) ∧ lPhiNorm n f₄ ≤ 2 * ε ∧
      lPhiNorm n f₁ ≤ 2 ^ (2 * n + 2) * (lPhiNorm n f + 4 * ε) ∧
      |(∫ y, f₁ y) - (∫ y, |f y|)| ≤ 2 * ε := by
  let box := cubeBox n rε
  have hrε_nn : 0 ≤ rε := by linarith
  have hbox_meas : MeasurableSet box := measurableSet_cubeBox n rε
  let Cadd : ℝ := 2 ^ (n - 1) * phiN n 2
  have hCadd_pos : 0 < Cadd := by
    have : 0 < phiN n 2 := by rw [phiN_apply, max_eq_left (by norm_num)]; positivity
    positivity
  obtain ⟨M, hM1, hM_int_fun, hM_int⟩ := exists_clamp_phiN_tail hf (rε := rε)
    (div_pos hε (by positivity : 0 < 2 * Cadd))
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hclamp : Continuous (clampR (M : ℝ)) :=
    continuous_const.max (continuous_id.min continuous_const)
  let fM : (Fin n → ℝ) → ℝ := fun y ↦ clampR (M : ℝ) (f y)
  have hfM_mem : MemLPhi n (box.indicator fM) := memLPhi_cubeBox_of_bdd hrε_nn hM_pos.le
    (hclamp.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    fun y _ ↦ abs_clampR_le hM_pos.le (f y)
  let KM : ℝ := 1 + (max (Real.log (2 * (M : ℝ))) 0) ^ (n - 1)
  have hKM_pos : 0 < KM := by positivity
  obtain ⟨g₀, _, hg₀_sub, hg₀_cont, hg₀_int⟩ :=
    hfM_mem.integrable.exists_hasCompactSupport_integral_sub_le (div_pos hε (by positivity :
      0 < 2 * Cadd * KM))
  let ft : (Fin n → ℝ) → ℝ := fun y ↦ clampR (M : ℝ) (g₀ y)
  have hft_cont : Continuous ft := hclamp.comp hg₀_cont
  let η : ℝ := ε / (2 * rε) ^ n; have hη_pos : 0 < η := div_pos hε (by positivity)
  let Aε : ℝ := (M : ℝ) + η
  let f₁ : (Fin n → ℝ) → ℝ := box.indicator (fun y ↦ |ft y| + η)
  let f₂ : (Fin n → ℝ) → ℝ := boxᶜ.indicator (fun y ↦ |f y|)
  let f₃ : (Fin n → ℝ) → ℝ := box.indicator (fun y ↦ |f y - ft y|)
  let f₄ : (Fin n → ℝ) → ℝ := box.indicator (fun _ ↦ η)
  have hf₁_cont : ContinuousOn f₁ box :=
    ((continuous_abs.comp hft_cont).add continuous_const).continuousOn.congr
      fun _ hy ↦ Set.indicator_of_mem hy _
  have hf₁_out : ∀ y ∉ box, f₁ y = 0 := fun y hy ↦ Set.indicator_of_notMem hy _
  have hf₁_bd : ∀ y ∈ box, η ≤ f₁ y ∧ f₁ y ≤ Aε := fun y hy ↦ by
    simp only [f₁, Set.indicator_of_mem hy, Aε]
    exact ⟨le_add_of_nonneg_left (abs_nonneg _), by linarith [abs_clampR_le hM_pos.le (g₀ y)]⟩
  have hf₁_nn : ∀ y, 0 ≤ f₁ y := fun y ↦ by
    by_cases hy : y ∈ box <;> [exact hη_pos.le.trans (hf₁_bd y hy).1; rw [hf₁_out y hy]]
  have hf₂_nn : ∀ y, 0 ≤ f₂ y := fun y ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) y
  have hf₃_nn : ∀ y, 0 ≤ f₃ y := fun y ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) y
  have hf₄_nn : ∀ y, 0 ≤ f₄ y := fun y ↦ Set.indicator_nonneg (fun _ _ ↦ hη_pos.le) y
  have hsand : ∀ y, f₁ y - f₃ y - f₄ y ≤ |f y| ∧ |f y| ≤ f₁ y + f₂ y + f₃ y ∧
      f₁ y ≤ |f y| + f₃ y + f₄ y := fun y ↦ by
    by_cases hy : y ∈ box
    · simp only [f₁, f₂, f₃, f₄, Set.indicator_of_mem hy,
        Set.indicator_of_notMem (notMem_compl_iff.mpr hy)]
      have h1 : |ft y| - |f y - ft y| ≤ |f y| := by
        have := abs_add_le (f y) (ft y - f y)
        rw [show f y + (ft y - f y) = ft y by ring, abs_sub_comm] at this; linarith
      have h2 : |f y| ≤ |ft y| + |f y - ft y| := by
        simpa [add_sub_cancel] using abs_add_le (ft y) (f y - ft y)
      exact ⟨by linarith, by linarith, by linarith⟩
    · simp only [f₁, f₂, f₃, f₄, Set.indicator_of_notMem hy, Set.indicator_of_mem (mem_compl hy)]
      exact ⟨by linarith [abs_nonneg (f y)], by linarith, by linarith [abs_nonneg (f y)]⟩
  have hf₁_mem : MemLPhi n f₁ := memLPhi_cubeBox_of_bdd (C := Aε) hrε_nn (by positivity)
    ((continuous_abs.comp hft_cont).add continuous_const).aestronglyMeasurable fun y _ ↦ by
      rw [abs_of_nonneg (by positivity)]
      exact add_le_add (abs_clampR_le hM_pos.le (g₀ y)) le_rfl
  have hf₂_mem : MemLPhi n f₂ := hf.abs.indicator hbox_meas.compl
  have hf₃_mem : MemLPhi n f₃ := by
    rw [show f₃ = box.indicator (fun y ↦ |f y - box.indicator ft y|) by
      ext y; by_cases hy : y ∈ box <;> simp [f₃, hy]]
    exact (hf.sub (memLPhi_cubeBox_of_bdd hrε_nn hM_pos.le hft_cont.aestronglyMeasurable
      fun y _ ↦ abs_clampR_le hM_pos.le (g₀ y))).abs.indicator hbox_meas
  have hf₄_mem : MemLPhi n f₄ := by
    rw [show f₄ = (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-rε) rε).indicator (fun _ ↦ η) from rfl]
    exact MemLPhi.indicator_box _ _ _
  have hf₃_bound : lPhiNorm n f₃ ≤ ε := by
    let hMfun : (Fin n → ℝ) → ℝ :=
      fun y ↦ box.indicator (fun z ↦ phiN n |f z - clampR (M : ℝ) (f z)|) y
    have herr1_int : Integrable (fun y ↦ Cadd * hMfun y) volume := hM_int_fun.const_mul Cadd
    have herr2_int : Integrable (fun y ↦ Cadd * KM * ‖box.indicator fM y - g₀ y‖) volume :=
      (hfM_mem.integrable.sub hg₀_int).norm.const_mul (Cadd * KM)
    have hpt : ∀ y, phiN n |f₃ y| ≤ Cadd * hMfun y + Cadd * KM * ‖box.indicator fM y - g₀ y‖ := by
      intro y; by_cases hy : y ∈ box
      · have hle2M : |fM y - ft y| ≤ 2 * (M : ℝ) := by
          linarith [abs_sub (fM y) (ft y), abs_clampR_le hM_pos.le (f y),
            abs_clampR_le hM_pos.le (g₀ y)]
        have hsub : |fM y - ft y| ≤ |box.indicator fM y - g₀ y| := by
          rw [Set.indicator_of_mem hy]
          exact abs_sub_clampR_le_of_abs_le (abs_clampR_le hM_pos.le (f y)) (g₀ y)
        have hkm : phiN n |fM y - ft y| ≤ KM * ‖box.indicator fM y - g₀ y‖ :=
          (phiN_le_const_mul_abs_of_le (abs_nonneg _) hle2M).trans
            (mul_le_mul_of_nonneg_left (hsub.trans_eq (Real.norm_eq_abs _).symm) hKM_pos.le)
        rw [show |f₃ y| = |(f y - fM y) + (fM y - ft y)| by simp [f₃, hy, sub_add_sub_cancel]]
        refine (phiN_add_le_const n (f y - fM y) (fM y - ft y)).trans ?_
        have h1 : hMfun y = phiN n |f y - fM y| := Set.indicator_of_mem hy _
        change Cadd * (phiN n |f y - fM y| + phiN n |fM y - ft y|) ≤ _
        rw [← h1, mul_add, mul_assoc Cadd KM]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hkm hCadd_pos.le)
      · have h0 : hMfun y = 0 := Set.indicator_of_notMem hy _
        simp only [f₃, Set.indicator_of_notMem hy, abs_zero, phiN_apply, max_self, zero_mul]
        rw [h0, mul_zero, zero_add]; positivity
    have he1 : ∫ y, Cadd * hMfun y ≤ ε / 2 := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hM_int hCadd_pos.le).trans_eq (by field_simp)
    have he2 : ∫ y, Cadd * KM * ‖box.indicator fM y - g₀ y‖ ≤ ε / 2 := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hg₀_sub (by positivity)).trans_eq (by field_simp)
    have hsum := (integral_mono hf₃_mem.integrable_phiN (herr1_int.add herr2_int) hpt).trans_eq
      (integral_add herr1_int herr2_int)
    rw [lPhiNorm_def]; linarith
  have hf₄_int : ∫ y, f₄ y = ε := by
    rw [show f₄ = box.indicator (fun _ ↦ η) from rfl, integral_indicator hbox_meas,
      setIntegral_const, Measure.real_def, volume_cubeBox n hrε_nn,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have : (2 * rε) ^ n ≠ 0 := by positivity
    dsimp [η]; field_simp
  have hf₄_bound : lPhiNorm n f₄ ≤ 2 * ε := by
    have hη1 : η ≤ 1 := (div_le_self hε.le (one_le_pow₀ (by linarith))).trans (by linarith)
    have hphi_le : phiN n η ≤ 2 * η := by
      rcases eq_or_lt_of_le hn with rfl | hn2
      · rw [phiN_dim_one, max_eq_left hη_pos.le]
      · rw [phiN_eq_self_of_le_one hn2 hη_pos.le hη1]; linarith
    have hint : lPhiNorm n f₄ ≤ ∫ y, (2 * f₄ y) := by
      rw [lPhiNorm_def]
      refine integral_mono hf₄_mem.integrable_phiN (hf₄_mem.integrable.const_mul 2) fun y ↦ ?_
      by_cases hy : y ∈ box
      · simpa [f₄, hy, abs_of_pos hη_pos] using hphi_le
      · simp [f₄, hy, phiN_apply]
    rwa [integral_const_mul, hf₄_int] at hint
  have hf₂_l1 : ∫ y, f₂ y ≤ ε := by
    have hl1 := l1Norm_le_lPhiNorm hf₂_mem
    have heq : ∫ y, |f₂ y| = ∫ y, f₂ y :=
      integral_congr_ae (.of_forall fun y ↦ abs_of_nonneg (hf₂_nn y))
    have htail' : elPhiNorm n f₂ ≤ ENNReal.ofReal ε := by
      simpa only [f₂, box, cubeBox_def] using htail
    rw [elPhiNorm_eq_ofReal_lPhiNorm hf₂_mem, ENNReal.ofReal_le_ofReal_iff hε.le] at htail'
    linarith
  have hf₃_l1 : ∫ y, f₃ y ≤ ε := by
    have hl1 := l1Norm_le_lPhiNorm hf₃_mem
    have heq : ∫ y, |f₃ y| = ∫ y, f₃ y :=
      integral_congr_ae (.of_forall fun y ↦ abs_of_nonneg (hf₃_nn y))
    linarith
  have hf₁_lPhi : lPhiNorm n f₁ ≤ 2 ^ (2 * n + 2) * (lPhiNorm n f + 4 * ε) := by
    have h12 := integral_add (f := fun y ↦ phiN n |f y|) hf.integrable_phiN hf₃_mem.integrable_phiN
    have h123 := (integral_add (f := fun y ↦ phiN n |f y| + phiN n |f₃ y|)
      (hf.integrable_phiN.add hf₃_mem.integrable_phiN) hf₄_mem.integrable_phiN).trans
      (congrArg (· + ∫ y, phiN n |f₄ y|) h12)
    have hint : lPhiNorm n f₁ ≤
        2 ^ (2 * n + 2) * (lPhiNorm n f + lPhiNorm n f₃ + lPhiNorm n f₄) := by
      rw [lPhiNorm_def, lPhiNorm_def, lPhiNorm_def, lPhiNorm_def, ← h123, ← integral_const_mul]
      refine integral_mono hf₁_mem.integrable_phiN (((hf.integrable_phiN.add
        hf₃_mem.integrable_phiN).add hf₄_mem.integrable_phiN).const_mul _) fun y ↦
        phiN_le_two_pow_add_three hn (by
          rw [abs_of_nonneg (hf₁_nn y), abs_of_nonneg (hf₃_nn y), abs_of_nonneg (hf₄_nn y)]
          exact (hsand y).2.2)
    exact hint.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hl1_diff : |(∫ y, f₁ y) - (∫ y, |f y|)| ≤ 2 * ε := by
    have hup := (integral_mono hf₁_mem.integrable ((hf.integrable.abs.add
      hf₃_mem.integrable).add hf₄_mem.integrable) fun y ↦ (hsand y).2.2).trans_eq
      ((integral_add (f := fun y ↦ |f y| + f₃ y) (hf.integrable.abs.add hf₃_mem.integrable)
        hf₄_mem.integrable).trans (congrArg (· + ∫ y, f₄ y)
          (integral_add (f := fun y ↦ |f y|) hf.integrable.abs hf₃_mem.integrable)))
    have hlo := (integral_mono hf.integrable.abs ((hf₁_mem.integrable.add
      hf₂_mem.integrable).add hf₃_mem.integrable) fun y ↦ (hsand y).2.1).trans_eq
      ((integral_add (f := fun y ↦ f₁ y + f₂ y) (hf₁_mem.integrable.add hf₂_mem.integrable)
        hf₃_mem.integrable).trans (congrArg (· + ∫ y, f₃ y)
          (integral_add (f := fun y ↦ f₁ y) hf₁_mem.integrable hf₂_mem.integrable)))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htail' : elPhiNorm n f₂ ≤ ENNReal.ofReal ε := by
    simpa only [f₂, box, cubeBox_def] using htail
  refine ⟨Aε, f₁, f₂, f₃, f₄, by positivity, ?_, ?_, ?_, hf₁_nn, hf₂_nn,
    hf₃_nn, hf₄_nn, ?_, hsand, hf₁_mem, hf₂_mem, hf₃_mem, hf₄_mem, htail', ?_, ?_,
    hf₄_bound, hf₁_lPhi, hl1_diff⟩
  · simpa only [box, cubeBox_def] using hf₁_cont
  · simpa only [box, cubeBox_def] using hf₁_out
  · simpa only [box, cubeBox_def] using hf₁_bd
  · intro y; simp only [f₄, box, cubeBox_def, η]
  · rw [elPhiNorm_eq_ofReal_lPhiNorm hf₃_mem]; exact ENNReal.ofReal_le_ofReal hf₃_bound
  · rw [elPhiNorm_eq_ofReal_lPhiNorm hf₄_mem]; exact ENNReal.ofReal_le_ofReal hf₄_bound

/-- Existence of a continuous cube approximation `f₁` and four-term decomposition `f₁, f₂, f₃, f₄`
for any `f ∈ L_{Φ_n}(ℝ^n)` (`1 ≤ n`) and `0 < ε ≤ 1 / 4`. -/
theorem exists_continuous_cube_approx {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℝ) → ℝ}
    (hf : MemLPhi n f) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ (rε : ℝ), 1 < rε ∧ ∃ (Aε : ℝ) (f₁ f₂ f₃ f₄ : (Fin n → ℝ) → ℝ), 0 < Aε ∧
      ContinuousOn f₁ (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-rε) rε) ∧
      (∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), f₁ y = 0) ∧
      (∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε) ∧
      (∀ y, 0 ≤ f₁ y) ∧ (∀ y, 0 ≤ f₂ y) ∧ (∀ y, 0 ≤ f₃ y) ∧ (∀ y, 0 ≤ f₄ y) ∧
      (∀ y, f₄ y = (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-rε) rε).indicator
        (fun _ ↦ ε / (2 * rε) ^ n) y) ∧
      (∀ y, f₁ y - f₃ y - f₄ y ≤ |f y| ∧ |f y| ≤ f₁ y + f₂ y + f₃ y ∧ f₁ y ≤ |f y| + f₃ y + f₄ y) ∧
      MemLPhi n f₁ ∧ MemLPhi n f₂ ∧ MemLPhi n f₃ ∧ MemLPhi n f₄ ∧
      elPhiNorm n f₂ ≤ ENNReal.ofReal ε ∧ elPhiNorm n f₃ ≤ ENNReal.ofReal ε ∧
      elPhiNorm n f₄ ≤ ENNReal.ofReal (2 * ε) ∧ lPhiNorm n f₄ ≤ 2 * ε ∧
      lPhiNorm n f₁ ≤ 2 ^ (2 * n + 2) * (lPhiNorm n f + 4 * ε) ∧
      |(∫ y, f₁ y) - (∫ y, |f y|)| ≤ 2 * ε := by
  obtain ⟨rε, hrε, htail⟩ := exists_cube_tail_lt hf hε
  exact ⟨rε, hrε, exists_continuous_cube_approx_at hn hf hε hε1 hrε (htail rε le_rfl)⟩

end Papers.arxiv_2104_03497
