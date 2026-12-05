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

import Papers.arxiv_2104_03497.CubeApprox
import Papers.arxiv_2104_03497.LevelSetMeasure
import Papers.arxiv_2104_03497.LevelSetSandwiches
import Papers.arxiv_2104_03497.LinearMaximal
import Papers.arxiv_2104_03497.OrthantAndSlabMeasures

/-!
# Limiting Weak-Type Behaviors of Bilinear Strong Maximal Operators (`Theorem 3.1`)

This module formalizes Theorem 3.1 (equations `(3.1)` and `(3.2)`)
from Qin–Wu–Xue (`arXiv:2104.03497`, v1, `QWX-210408-2.tex`:500–682) under standard Lean axioms:

* `theorem3_eq31`, `theorem3_eq31_rpow`: the $\lambda \to 0^+$ limiting weak-type behavior of
  the bilinear strong maximal operator `multilinearStrongMaximal ![f, g]` for `2 ≤ n`.
* `theorem3_eq31_dim_one`, `theorem3_eq31_dim_one_counterexample`: the exact `n = 1` limit
  `(‖f‖_{L¹} ‖g‖_{L¹})^{1/2}` (differing by a factor of `1 / 2` from the literal `n`-dimensional
  formula) and disproof of the unguarded `n = 1` literal statement of `(3.1)`
  (`QWX-210408-2.tex`:504–505).
* `theorem3_eq32`: the $\lambda \to \infty$ vanishing limit for all `1 ≤ n`.
-/

public section

namespace Papers.arxiv_2104_03497

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

private lemma multilinearStrongMaximal_eq_zero_of_fst_ae_zero {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} (hf : ∀ᵐ x ∂volume, ‖f x‖ₑ = 0) :
    multilinearStrongMaximal ![f, g] = 0 := by
  have hcongr : multilinearStrongMaximal ![f, g] =
      multilinearStrongMaximal (Function.update ![f, g] 0 0) :=
    multilinearStrongMaximal_congr_ae fun j ↦ by
      fin_cases j
      · exact hf.mono fun x hx ↦ by simpa using hx
      · exact .of_forall fun _ ↦ rfl
  rw [hcongr]
  ext x
  exact multilinearStrongMaximal_update_zero ![f, g] 0 x

private lemma multilinearStrongMaximal_eq_zero_of_snd_ae_zero {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} (hg : ∀ᵐ x ∂volume, ‖g x‖ₑ = 0) :
    multilinearStrongMaximal ![f, g] = 0 := by
  have hcongr : multilinearStrongMaximal ![f, g] =
      multilinearStrongMaximal (Function.update ![f, g] 1 0) :=
    multilinearStrongMaximal_congr_ae fun j ↦ by
      fin_cases j
      · exact .of_forall fun _ ↦ rfl
      · exact hg.mono fun x hx ↦ by simpa using hx
  rw [hcongr]
  ext x
  exact multilinearStrongMaximal_update_zero ![f, g] 1 x

private lemma ae_enorm_zero_of_integral_abs_eq_zero {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Integrable f volume) (hL0 : ∫ x, |f x| = 0) : ∀ᵐ x ∂volume, ‖f x‖ₑ = 0 := by
  have hae : (fun x ↦ |f x|) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun x ↦ abs_nonneg (f x)) hf.abs).mp hL0
  exact hae.mono fun x hx ↦ by
    change |f x| = 0 at hx
    rw [Real.eNorm_eq_ofReal_abs, hx, ENNReal.ofReal_zero]

private lemma toReal_measure_union_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : Set α} (hA : μ A ≠ ∞) (hB : μ B ≠ ∞) :
    (μ (A ∪ B)).toReal ≤ (μ A).toReal + (μ B).toReal := by
  rw [← ENNReal.toReal_add hA hB]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA, hB⟩) (measure_union_le A B)

private lemma toReal_measure_union4_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E A₁ A₂ A₃ A₄ : Set α} (hsub : E ⊆ A₁ ∪ A₂ ∪ A₃ ∪ A₄)
    (h1 : μ A₁ ≠ ∞) (h2 : μ A₂ ≠ ∞) (h3 : μ A₃ ≠ ∞) (h4 : μ A₄ ≠ ∞) :
    (μ E).toReal ≤ (μ A₁).toReal + (μ A₂).toReal + (μ A₃).toReal + (μ A₄).toReal := by
  have h12 : μ (A₁ ∪ A₂) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (measure_union_le A₁ A₂)
  have h123 : μ (A₁ ∪ A₂ ∪ A₃) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h12, h3⟩) (measure_union_le (A₁ ∪ A₂) A₃)
  have h1234 : μ (A₁ ∪ A₂ ∪ A₃ ∪ A₄) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h123, h4⟩) (measure_union_le (A₁ ∪ A₂ ∪ A₃) A₄)
  calc (μ E).toReal ≤ (μ (A₁ ∪ A₂ ∪ A₃ ∪ A₄)).toReal :=
        ENNReal.toReal_mono h1234 (measure_mono hsub)
    _ ≤ (μ (A₁ ∪ A₂ ∪ A₃)).toReal + (μ A₄).toReal := toReal_measure_union_le h123 h4
    _ ≤ (μ (A₁ ∪ A₂)).toReal + (μ A₃).toReal + (μ A₄).toReal := by
        linarith [toReal_measure_union_le h12 h3]
    _ ≤ (μ A₁).toReal + (μ A₂).toReal + (μ A₃).toReal + (μ A₄).toReal := by
        linarith [toReal_measure_union_le h1 h2]

private lemma toReal_measure_union6_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E A₁ A₂ A₃ A₄ A₅ A₆ : Set α} (hsub : E ⊆ A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ ∪ A₆)
    (h1 : μ A₁ ≠ ∞) (h2 : μ A₂ ≠ ∞) (h3 : μ A₃ ≠ ∞)
    (h4 : μ A₄ ≠ ∞) (h5 : μ A₅ ≠ ∞) (h6 : μ A₆ ≠ ∞) :
    (μ E).toReal ≤ (μ A₁).toReal + (μ A₂).toReal + (μ A₃).toReal +
      (μ A₄).toReal + (μ A₅).toReal + (μ A₆).toReal := by
  have h12 : μ (A₁ ∪ A₂) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (measure_union_le A₁ A₂)
  have h123 : μ (A₁ ∪ A₂ ∪ A₃) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h12, h3⟩) (measure_union_le _ A₃)
  have h1234 : μ (A₁ ∪ A₂ ∪ A₃ ∪ A₄) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h123, h4⟩) (measure_union_le _ A₄)
  have h12345 : μ (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h1234, h5⟩) (measure_union_le _ A₅)
  have h123456 : μ (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ ∪ A₆) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h12345, h6⟩) (measure_union_le _ A₆)
  calc (μ E).toReal ≤ (μ (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ ∪ A₆)).toReal :=
        ENNReal.toReal_mono h123456 (measure_mono hsub)
    _ ≤ (μ (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅)).toReal + (μ A₆).toReal :=
        toReal_measure_union_le h12345 h6
    _ ≤ (μ (A₁ ∪ A₂ ∪ A₃ ∪ A₄)).toReal + (μ A₅).toReal + (μ A₆).toReal := by
        linarith [toReal_measure_union_le h1234 h5]
    _ ≤ (μ (A₁ ∪ A₂ ∪ A₃)).toReal + (μ A₄).toReal + (μ A₅).toReal + (μ A₆).toReal := by
        linarith [toReal_measure_union_le h123 h4]
    _ ≤ (μ (A₁ ∪ A₂)).toReal + (μ A₃).toReal + (μ A₄).toReal + (μ A₅).toReal +
          (μ A₆).toReal := by linarith [toReal_measure_union_le h12 h3]
    _ ≤ (μ A₁).toReal + (μ A₂).toReal + (μ A₃).toReal + (μ A₄).toReal +
          (μ A₅).toReal + (μ A₆).toReal := by linarith [toReal_measure_union_le h1 h2]

private lemma eventually_weakWeight_mul_error_sq_le {n : ℕ} (hn : 1 ≤ n)
    {C_op : ℝ} (hC : 0 < C_op)
    (hbound : ∀ g : (Fin n → ℝ) → ℝ, MemLPhi n g →
      eWeakLPhiNorm (strongMaximal g) ≤ ENNReal.ofReal C_op * elPhiNorm n g)
    {u₁ u₂ v₁ v₂ : (Fin n → ℝ) → ℝ} (hu₁ : MemLPhi n u₁) (hu₂ : MemLPhi n u₂)
    (hv₁ : MemLPhi n v₁) (hv₂ : MemLPhi n v₂) {t : ℝ} (ht : 0 < t)
    (hl₁ : lPhiNorm n u₁ ≤ 2 * t ^ 4) (hl₂ : lPhiNorm n u₂ ≤ 2 * t ^ 4)
    (hl₃ : lPhiNorm n v₁ ≤ 2 * t ^ 4) (hl₄ : lPhiNorm n v₂ ≤ 2 * t ^ 4)
    {η' : ℝ} (hη' : 0 < η') :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      weakLPhiWeight n lam *
          (volume {x | ENNReal.ofReal (Real.sqrt (t ^ 4) * lam ^ 2) <
            multilinearStrongMaximal ![u₁, v₁] x + multilinearStrongMaximal ![u₁, v₂] x +
              multilinearStrongMaximal ![u₂, v₁] x +
              multilinearStrongMaximal ![u₂, v₂] x}).toReal ≤
        16 * C_op * t ^ 3 + η' := by
  have hfin (g : (Fin n → ℝ) → ℝ) (hg : MemLPhi n g) : eWeakLPhiNorm (strongMaximal g) < ∞ :=
    (hbound g hg).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.elPhiNorm_lt_top)
  have hα : 0 < t / 2 := by positivity
  have hη4 : 0 < η' / 4 := by positivity
  have he₁ := eventually_weakWeight_mul_levelSet_le hn hC hbound hu₁ hα hη4
  have he₂ := eventually_weakWeight_mul_levelSet_le hn hC hbound hu₂ hα hη4
  have he₃ := eventually_weakWeight_mul_levelSet_le hn hC hbound hv₁ hα hη4
  have he₄ := eventually_weakWeight_mul_levelSet_le hn hC hbound hv₂ hα hη4
  filter_upwards [self_mem_nhdsWithin, he₁, he₂, he₃, he₄] with
    lam (hlam : 0 < lam) h1 h2 h3 h4
  have hw_nn : 0 ≤ weakLPhiWeight n lam := (weakLPhiWeight_pos hlam).le
  have hsq : Real.sqrt (Real.sqrt (t ^ 4)) = t := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg t), Real.sqrt_sq ht.le]
  have hsub := bilinearStrongMaximal_error_sq_subset (u₁ := u₁) (u₂ := u₂) (v₁ := v₁) (v₂ := v₂)
    (lam := lam) (ε := t ^ 4) hlam.le
  have heq_mul : t * lam / 2 = t / 2 * lam := by ring
  rw [hsq, heq_mul] at hsub
  have hf₁ := measure_levelSet_ne_top_of_bound (hfin u₁ hu₁) (mul_pos hα hlam)
  have hf₂ := measure_levelSet_ne_top_of_bound (hfin u₂ hu₂) (mul_pos hα hlam)
  have hf₃ := measure_levelSet_ne_top_of_bound (hfin v₁ hv₁) (mul_pos hα hlam)
  have hf₄ := measure_levelSet_ne_top_of_bound (hfin v₂ hv₂) (mul_pos hα hlam)
  have hvol := toReal_measure_union4_le hsub hf₁ hf₂ hf₃ hf₄
  have hmul := mul_le_mul_of_nonneg_left hvol hw_nn
  have hterm (g : (Fin n → ℝ) → ℝ) (hg : lPhiNorm n g ≤ 2 * t ^ 4) :
      C_op * lPhiNorm n g / (t / 2) ≤ 4 * C_op * t ^ 3 := by
    calc C_op * lPhiNorm n g / (t / 2) ≤ C_op * (2 * t ^ 4) / (t / 2) := by gcongr
      _ = 4 * C_op * t ^ 3 := by field_simp [ht.ne']; ring
  have hb₁ := hterm u₁ hl₁; have hb₂ := hterm u₂ hl₂
  have hb₃ := hterm v₁ hl₃; have hb₄ := hterm v₂ hl₄
  linarith only [h1, h2, h3, h4, hmul, hb₁, hb₂, hb₃, hb₄]

private lemma eventually_weakWeight_mul_error_cross_le {n : ℕ} (hn : 1 ≤ n)
    {C_op : ℝ} (hC : 0 < C_op)
    (hbound : ∀ g : (Fin n → ℝ) → ℝ, MemLPhi n g →
      eWeakLPhiNorm (strongMaximal g) ≤ ENNReal.ofReal C_op * elPhiNorm n g)
    {u v u₂ u₃ v₂ v₃ : (Fin n → ℝ) → ℝ} (hu : MemLPhi n u) (hv : MemLPhi n v)
    (hu₂ : MemLPhi n u₂) (hu₃ : MemLPhi n u₃) (hv₂ : MemLPhi n v₂) (hv₃ : MemLPhi n v₃)
    {t : ℝ} (ht : 0 < t) (hl₁ : lPhiNorm n u₂ ≤ 2 * t ^ 4) (hl₂ : lPhiNorm n u₃ ≤ 2 * t ^ 4)
    (hl₃ : lPhiNorm n v₂ ≤ 2 * t ^ 4) (hl₄ : lPhiNorm n v₃ ≤ 2 * t ^ 4)
    {η' : ℝ} (hη' : 0 < η') :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      weakLPhiWeight n lam *
          (volume {x | ENNReal.ofReal (Real.sqrt (t ^ 4) * lam ^ 2) <
            multilinearStrongMaximal ![u, v₂] x + multilinearStrongMaximal ![u, v₃] x +
              multilinearStrongMaximal ![u₂, v] x +
              multilinearStrongMaximal ![u₃, v] x}).toReal ≤
        (2 * C_op * (lPhiNorm n u + lPhiNorm n v) + 16 * C_op) * t + η' := by
  have hfin (g : (Fin n → ℝ) → ℝ) (hg : MemLPhi n g) : eWeakLPhiNorm (strongMaximal g) < ∞ :=
    (hbound g hg).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.elPhiNorm_lt_top)
  have hαA : 0 < 1 / (2 * t) := by positivity
  have hαB : 0 < t ^ 3 / 2 := by positivity
  have hη6 : 0 < η' / 6 := by positivity
  have heu := eventually_weakWeight_mul_levelSet_le hn hC hbound hu hαA hη6
  have hev := eventually_weakWeight_mul_levelSet_le hn hC hbound hv hαA hη6
  have hev₂ := eventually_weakWeight_mul_levelSet_le hn hC hbound hv₂ hαB hη6
  have hev₃ := eventually_weakWeight_mul_levelSet_le hn hC hbound hv₃ hαB hη6
  have heu₂ := eventually_weakWeight_mul_levelSet_le hn hC hbound hu₂ hαB hη6
  have heu₃ := eventually_weakWeight_mul_levelSet_le hn hC hbound hu₃ hαB hη6
  filter_upwards [self_mem_nhdsWithin, heu, hev, hev₂, hev₃, heu₂, heu₃] with
    lam (hlam : 0 < lam) h1 h2 h3 h4 h5 h6
  have hw_nn : 0 ≤ weakLPhiWeight n lam := (weakLPhiWeight_pos hlam).le
  have hsq : Real.sqrt (Real.sqrt (t ^ 4)) = t := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg t), Real.sqrt_sq ht.le]
  have hsq2 : Real.sqrt (t ^ 4) = t ^ 2 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg t)]
  have hsub := bilinearStrongMaximal_error_cross_subset (u := u) (v := v)
    (u₂ := u₂) (u₃ := u₃) (v₂ := v₂) (v₃ := v₃) (lam := lam) (ε := t ^ 4) hlam.le (by positivity)
  rw [hsq, hsq2] at hsub
  have hf1 := measure_levelSet_ne_top_of_bound (hfin u hu) (mul_pos hαA hlam)
  have hf2 := measure_levelSet_ne_top_of_bound (hfin v hv) (mul_pos hαA hlam)
  have hf3 := measure_levelSet_ne_top_of_bound (hfin v₂ hv₂) (mul_pos hαB hlam)
  have hf4 := measure_levelSet_ne_top_of_bound (hfin v₃ hv₃) (mul_pos hαB hlam)
  have hf5 := measure_levelSet_ne_top_of_bound (hfin u₂ hu₂) (mul_pos hαB hlam)
  have hf6 := measure_levelSet_ne_top_of_bound (hfin u₃ hu₃) (mul_pos hαB hlam)
  have heqA : lam / (2 * t) = (1 / (2 * t)) * lam := by ring
  have heqB : t * t ^ 2 * lam / 2 = (t ^ 3 / 2) * lam := by ring
  rw [heqA, heqB] at hsub
  have hvol := toReal_measure_union6_le hsub hf1 hf2 hf3 hf4 hf5 hf6
  have hmul := mul_le_mul_of_nonneg_left hvol hw_nn
  have hA (g : (Fin n → ℝ) → ℝ) :
      C_op * lPhiNorm n g / (1 / (2 * t)) = 2 * C_op * lPhiNorm n g * t := by
    field_simp [ht.ne']
  have hB (g : (Fin n → ℝ) → ℝ) (hg : lPhiNorm n g ≤ 2 * t ^ 4) :
      C_op * lPhiNorm n g / (t ^ 3 / 2) ≤ 4 * C_op * t := by
    calc C_op * lPhiNorm n g / (t ^ 3 / 2) ≤ C_op * (2 * t ^ 4) / (t ^ 3 / 2) := by gcongr
      _ = 4 * C_op * t := by field_simp [ht.ne']; ring
  rw [hA u] at h1; rw [hA v] at h2
  have hb3 := hB v₂ hl₃; have hb4 := hB v₃ hl₄
  have hb5 := hB u₂ hl₁; have hb6 := hB u₃ hl₂
  rw [hsq2]
  linarith only [h1, h2, h3, h4, h5, h6, hmul, hb3, hb4, hb5, hb6]

private lemma tendsto_exterior_bilinearStrongMaximal {n : ℕ} (hn : 2 ≤ n)
    {f₁ g₁ : (Fin n → ℝ) → ℝ} {rε ε Aε Rε : ℝ} (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε)
    (hRε : Rε = (2 * rε) ^ (n + 1) * Aε / ε + rε)
    (hf₁_int : Integrable f₁ volume)
    (hf₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), f₁ y = 0)
    (hf₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε)
    (hg₁_int : Integrable g₁ volume)
    (hg₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), g₁ y = 0)
    (hg₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ g₁ y ∧ g₁ y ≤ Aε)
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun lam : ℝ ↦ weakLPhiWeight n lam *
        (volume ({x | ∀ k, Rε < |x k|} ∩
          {x | ENNReal.ofReal (α * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x})).toReal)
      (𝓝[>] 0)
      (𝓝 (((2 : ℝ) ^ n / ((n - 1).factorial : ℝ)) / Real.sqrt α *
        Real.sqrt ((∫ y, f₁ y) * (∫ y, g₁ y)))) := by
  have hRε_pos : 0 < Rε := by rw [hRε]; positivity
  have hf₁_out' : ∀ y ∉ cubeBox n rε, f₁ y = 0 := fun y hy ↦
    hf₁_out y (by simpa only [cubeBox_def] using hy)
  have hf₁_bd' : ∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε := fun y hy ↦
    hf₁_bd y (by simpa only [cubeBox_def] using hy)
  have hg₁_out' : ∀ y ∉ cubeBox n rε, g₁ y = 0 := fun y hy ↦
    hg₁_out y (by simpa only [cubeBox_def] using hy)
  have hg₁_bd' : ∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ g₁ y ∧ g₁ y ≤ Aε := fun y hy ↦
    hg₁_bd y (by simpa only [cubeBox_def] using hy)
  have hf_pos := integral_f1_pos hrε hε hf₁_int hf₁_out' hf₁_bd'
  have hg_pos := integral_f1_pos hrε hε hg₁_int hg₁_out' hg₁_bd'
  have hM_pos : 0 < Real.sqrt ((∫ y, f₁ y) * (∫ y, g₁ y)) :=
    Real.sqrt_pos.mpr (mul_pos hf_pos hg_pos)
  have hlim := (tendsto_weakWeight_mul_hyperbolic_dim_ge_two hn (R := Rε) (r := rε)
    (M := Real.sqrt ((∫ y, f₁ y) * (∫ y, g₁ y))) (α := Real.sqrt α)
    hRε_pos (zero_lt_one.trans hrε) hM_pos (Real.sqrt_pos.mpr hα)).const_mul ((2 : ℝ) ^ n)
  have hval : (2 : ℝ) ^ n * (Real.sqrt ((∫ y, f₁ y) * (∫ y, g₁ y)) /
      (Real.sqrt α * ((n - 1).factorial : ℝ))) =
      ((2 : ℝ) ^ n / ((n - 1).factorial : ℝ)) / Real.sqrt α *
        Real.sqrt ((∫ y, f₁ y) * (∫ y, g₁ y)) := by ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  have harg : Real.sqrt (((∫ y, f₁ y) * (∫ y, g₁ y)) / (α * lam ^ 2)) =
      Real.sqrt ((∫ y, f₁ y) * (∫ y, g₁ y)) / (Real.sqrt α * lam) := by
    rw [Real.sqrt_div (mul_pos hf_pos hg_pos).le, Real.sqrt_mul hα.le, Real.sqrt_sq hlam.le]
  rw [measure_bilinearStrongMaximal_f1_g1_inter_exterior (by omega) hrε hε hAε hRε
      hf₁_int hf₁_out hf₁_bd hg₁_int hg₁_out hg₁_bd (mul_pos hα (sq_pos_of_pos hlam)),
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat, weakLPhiWeight_def, harg]
  ring

private lemma tendsto_exterior_bilinearStrongMaximal_dim_one
    {f₁ g₁ : (Fin 1 → ℝ) → ℝ} {rε ε Aε Rε : ℝ} (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε)
    (hRε : Rε = (2 * rε) ^ 2 * Aε / ε + rε)
    (hf₁_int : Integrable f₁ volume)
    (hf₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (-rε) rε), f₁ y = 0)
    (hf₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ 1 ≤ f₁ y ∧ f₁ y ≤ Aε)
    (hg₁_int : Integrable g₁ volume)
    (hg₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (-rε) rε), g₁ y = 0)
    (hg₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ 1 ≤ g₁ y ∧ g₁ y ≤ Aε)
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun lam : ℝ ↦ weakLPhiWeight 1 lam *
        (volume ({x | ∀ k, Rε < |x k|} ∩
          {x | ENNReal.ofReal (α * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x})).toReal)
      (𝓝[>] 0)
      (𝓝 ((1 : ℝ) / Real.sqrt α * Real.sqrt ((∫ y, f₁ y) * (∫ y, g₁ y)))) := by
  have hRε_pos : 0 < Rε := by rw [hRε]; positivity
  have hf₁_out' : ∀ y ∉ cubeBox 1 rε, f₁ y = 0 := fun y hy ↦
    hf₁_out y (by simpa only [cubeBox_def] using hy)
  have hf₁_bd' : ∀ y ∈ cubeBox 1 rε, ε / (2 * rε) ^ 1 ≤ f₁ y ∧ f₁ y ≤ Aε := fun y hy ↦
    hf₁_bd y (by simpa only [cubeBox_def] using hy)
  have hg₁_out' : ∀ y ∉ cubeBox 1 rε, g₁ y = 0 := fun y hy ↦
    hg₁_out y (by simpa only [cubeBox_def] using hy)
  have hg₁_bd' : ∀ y ∈ cubeBox 1 rε, ε / (2 * rε) ^ 1 ≤ g₁ y ∧ g₁ y ≤ Aε := fun y hy ↦
    hg₁_bd y (by simpa only [cubeBox_def] using hy)
  have hf_pos := integral_f1_pos hrε hε hf₁_int hf₁_out' hf₁_bd'
  have hg_pos := integral_f1_pos hrε hε hg₁_int hg₁_out' hg₁_bd'
  have hM_pos : 0 < Real.sqrt ((∫ y, f₁ y) * (∫ y, g₁ y)) :=
    Real.sqrt_pos.mpr (mul_pos hf_pos hg_pos)
  have hlim := (tendsto_weakWeight_dim_one_mul_hyperbolic (R := Rε) (r := rε)
    (M := Real.sqrt ((∫ y, f₁ y) * (∫ y, g₁ y))) (α := Real.sqrt α)
    hRε_pos (zero_lt_one.trans hrε) hM_pos (Real.sqrt_pos.mpr hα)).const_mul 2
  have hval : (2 : ℝ) * (Real.sqrt ((∫ y, f₁ y) * (∫ y, g₁ y)) / (2 * Real.sqrt α)) =
      (1 : ℝ) / Real.sqrt α * Real.sqrt ((∫ y, f₁ y) * (∫ y, g₁ y)) := by ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  have harg : Real.sqrt (((∫ y, f₁ y) * (∫ y, g₁ y)) / (α * lam ^ 2)) =
      Real.sqrt ((∫ y, f₁ y) * (∫ y, g₁ y)) / (Real.sqrt α * lam) := by
    rw [Real.sqrt_div (mul_pos hf_pos hg_pos).le, Real.sqrt_mul hα.le, Real.sqrt_sq hlam.le]
  rw [measure_bilinearStrongMaximal_f1_g1_inter_exterior le_rfl hrε hε hAε hRε
      hf₁_int hf₁_out hf₁_bd hg₁_int hg₁_out hg₁_bd (mul_pos hα (sq_pos_of_pos hlam)),
    ENNReal.toReal_mul, pow_one, ENNReal.toReal_ofNat, weakLPhiWeight_dim_one, harg]
  simp only [pow_zero]; ring

private lemma tendsto_slab_bilinearStrongMaximal_zero {n : ℕ} (hn : 1 ≤ n)
    {f₁ g₁ : (Fin n → ℝ) → ℝ} {rε ε Aε Rε : ℝ} (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε)
    (hRε : Rε = (2 * rε) ^ (n + 1) * Aε / ε + rε)
    (hf₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), f₁ y = 0)
    (hf₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε)
    (hg₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), g₁ y = 0)
    (hg₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ g₁ y ∧ g₁ y ≤ Aε)
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun lam : ℝ ↦ weakLPhiWeight n lam *
        (volume ({x | ∃ k, |x k| ≤ Rε} ∩
          {x | ENNReal.ofReal (α * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x})).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  have hRε_pos : 0 < Rε := by rw [hRε]; positivity
  let FS := Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦ 1 ≤ S.card ∧ S.card ≤ n - 1)
  let slabBound (β lam : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((2 * Rε) ^ n) +
    ∑ S ∈ FS, ENNReal.ofReal ((2 : ℝ) ^ (n - S.card) * (2 * Rε) ^ S.card) *
      volume (hyperbolicSet (n - S.card) Rε rε (Aε * (2 * rε) ^ (n - S.card) / (β * lam)))
  have hslab_ne : ∀ {β lam : ℝ}, slabBound β lam ≠ ∞ := fun {β lam} ↦
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.sum_ne_top.mpr fun S _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (volume_hyperbolicSet_ne_top hRε_pos (zero_lt_one.trans hrε))⟩
  have hlim_f := tendsto_weakWeight_slab_bound_zero hn (Rε := Rε) (rε := rε) (Aε := Aε)
    (α := α) hRε_pos (zero_lt_one.trans hrε) hAε hα
  have hlim_g := tendsto_weakWeight_slab_bound_zero hn (Rε := Rε) (rε := rε) (Aε := Aε)
    (α := 1) hRε_pos (zero_lt_one.trans hrε) hAε zero_lt_one
  have hlim_sum : Tendsto (fun lam : ℝ ↦
      weakLPhiWeight n lam * (slabBound α lam).toReal +
        weakLPhiWeight n lam * (slabBound 1 lam).toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero] using hlim_f.add hlim_g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sum ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    exact mul_nonneg (weakLPhiWeight_pos hlam).le ENNReal.toReal_nonneg
  · filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    have hsplit : {x | ∃ k, |x k| ≤ Rε} ∩
          {x | ENNReal.ofReal (α * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x} ⊆
        ({x | ∃ k, |x k| ≤ Rε} ∩ {x | ENNReal.ofReal (α * lam) < strongMaximal f₁ x}) ∪
          ({x | ∃ k, |x k| ≤ Rε} ∩ {x | ENNReal.ofReal (1 * lam) < strongMaximal g₁ x}) := by
      intro x ⟨hxR, hxlt⟩
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      by_contra hnot; push Not at hnot
      have h1 : strongMaximal f₁ x ≤ ENNReal.ofReal (α * lam) := hnot.1 hxR
      have h2 : strongMaximal g₁ x ≤ ENNReal.ofReal (1 * lam) := hnot.2 hxR
      refine hxlt.not_ge ((multilinearStrongMaximal_two_le_mul f₁ g₁ x).trans ?_)
      calc strongMaximal f₁ x * strongMaximal g₁ x
          ≤ ENNReal.ofReal (α * lam) * ENNReal.ofReal (1 * lam) := mul_le_mul' h1 h2
        _ = ENNReal.ofReal (α * lam ^ 2) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hα.le hlam.le)]; congr 1; ring
    have hf_le := measure_strongMaximal_f1_sdiff_exterior_le hrε hε hAε hRε hf₁_out hf₁_bd
      (mul_pos hα hlam)
    have hg_le := measure_strongMaximal_f1_sdiff_exterior_le hrε hε hAε hRε hg₁_out hg₁_bd
      (mul_pos zero_lt_one hlam)
    have hvol_le : volume ({x | ∃ k, |x k| ≤ Rε} ∩
          {x | ENNReal.ofReal (α * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x}) ≤
        slabBound α lam + slabBound 1 lam :=
      (measure_mono hsplit).trans ((measure_union_le _ _).trans (add_le_add hf_le hg_le))
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hslab_ne, hslab_ne⟩) hvol_le
    rw [ENNReal.toReal_add hslab_ne hslab_ne] at hto
    have hmul := mul_le_mul_of_nonneg_left hto (weakLPhiWeight_pos (n := n) hlam).le
    linarith only [hmul]

private lemma tendsto_weakWeight_bilinearLevelSet_general {n : ℕ} (hn : 1 ≤ n)
    {c_n : ℝ} (hc_pos : 0 < c_n)
    (hExt : ∀ {f₁ g₁ : (Fin n → ℝ) → ℝ} {rε ε Aε Rε : ℝ},
      1 < rε → 0 < ε → 0 < Aε → Rε = (2 * rε) ^ (n + 1) * Aε / ε + rε →
      Integrable f₁ volume →
      (∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), f₁ y = 0) →
      (∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
        ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε) →
      Integrable g₁ volume →
      (∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), g₁ y = 0) →
      (∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
        ε / (2 * rε) ^ n ≤ g₁ y ∧ g₁ y ≤ Aε) →
      ∀ {α : ℝ}, 0 < α → Tendsto (fun lam : ℝ ↦ weakLPhiWeight n lam *
        (volume ({x | ∀ k, Rε < |x k|} ∩
          {x | ENNReal.ofReal (α * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x})).toReal)
        (𝓝[>] 0) (𝓝 (c_n / Real.sqrt α * Real.sqrt ((∫ y, f₁ y) * (∫ y, g₁ y)))))
    {f g : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) (hg : MemLPhi n g) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
        (volume {x | ENNReal.ofReal (lam ^ 2) < multilinearStrongMaximal ![f, g] x}).toReal)
      (𝓝[>] 0) (𝓝 (c_n * Real.sqrt ((∫ x, |f x|) * (∫ x, |g x|)))) := by
  let Lf : ℝ := ∫ x, |f x|
  let Lg : ℝ := ∫ x, |g x|
  have hLf_nn : 0 ≤ Lf := integral_nonneg fun x ↦ abs_nonneg (f x)
  have hLg_nn : 0 ≤ Lg := integral_nonneg fun x ↦ abs_nonneg (g x)
  rcases eq_or_lt_of_le hLf_nn with hLf0 | hLf_pos
  · have hM0 := multilinearStrongMaximal_eq_zero_of_fst_ae_zero (g := g)
      (ae_enorm_zero_of_integral_abs_eq_zero hf.integrable hLf0.symm)
    rw [show ∫ x, |f x| = Lf from rfl, ← hLf0, zero_mul, Real.sqrt_zero, mul_zero]
    exact tendsto_const_nhds.congr fun lam ↦ by
      have hempty : {x | ENNReal.ofReal (lam ^ 2) < multilinearStrongMaximal ![f, g] x} = ∅ := by
        ext x; simp [hM0]
      rw [hempty, measure_empty, ENNReal.toReal_zero, mul_zero]
  rcases eq_or_lt_of_le hLg_nn with hLg0 | hLg_pos
  · have hM0 := multilinearStrongMaximal_eq_zero_of_snd_ae_zero (f := f)
      (ae_enorm_zero_of_integral_abs_eq_zero hg.integrable hLg0.symm)
    rw [show ∫ x, |g x| = Lg from rfl, ← hLg0, mul_zero, Real.sqrt_zero, mul_zero]
    exact tendsto_const_nhds.congr fun lam ↦ by
      have hempty : {x | ENNReal.ofReal (lam ^ 2) < multilinearStrongMaximal ![f, g] x} = ∅ := by
        ext x; simp [hM0]
      rw [hempty, measure_empty, ENNReal.toReal_zero, mul_zero]
  obtain ⟨C_op, hC, hbound⟩ := strongMaximal_weak_lPhi_bound hn
  rw [Metric.tendsto_nhds]
  intro η hη
  let target : ℝ := c_n * Real.sqrt (Lf * Lg)
  let phiLo : ℝ → ℝ := fun t ↦ c_n / Real.sqrt (1 + 2 * t ^ 2) *
    Real.sqrt (max (Lf - 2 * t ^ 4) 0 * max (Lg - 2 * t ^ 4) 0)
  let phiHi : ℝ → ℝ := fun t ↦ c_n / Real.sqrt (1 - 2 * t ^ 2) *
    Real.sqrt ((Lf + 2 * t ^ 4) * (Lg + 2 * t ^ 4))
  have hphiLo_lim : Tendsto phiLo (𝓝 0) (𝓝 target) := by
    have hcont : ContinuousAt phiLo 0 := by
      unfold phiLo
      refine ContinuousAt.mul (continuousAt_const.div ?_ (by norm_num)) ?_
      · exact ContinuousAt.sqrt (by fun_prop)
      · exact ContinuousAt.sqrt (ContinuousAt.mul
          ((continuousAt_id.pow 4 |>.const_mul 2 |> continuousAt_const.sub).max continuousAt_const)
          ((continuousAt_id.pow 4 |>.const_mul 2 |> continuousAt_const.sub).max continuousAt_const))
    simpa [phiLo, target, max_eq_left hLf_nn, max_eq_left hLg_nn, ← Real.sqrt_mul hLf_nn] using
      hcont.tendsto
  have hphiHi_lim : Tendsto phiHi (𝓝 0) (𝓝 target) := by
    have hcont : ContinuousAt phiHi 0 := by
      unfold phiHi
      refine ContinuousAt.mul
        (continuousAt_const.div (ContinuousAt.sqrt (by fun_prop)) (by norm_num))
        (ContinuousAt.sqrt (by fun_prop))
    simpa [phiHi, target] using hcont.tendsto
  let K_err : ℝ := 2 * C_op * (2 ^ (2 * n + 2) * (lPhiNorm n f + lPhiNorm n g + 8) +
    lPhiNorm n f + lPhiNorm n g + 16)
  have hK_pos : 0 < K_err := by
    have := lPhiNorm_nonneg n f; have := lPhiNorm_nonneg n g; positivity
  have hK_lim : Tendsto (fun t : ℝ ↦ K_err * t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul K_err
  have hsmall_t : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 4 ∧
      target - η / 2 < phiLo t ∧ phiHi t < target + η / 2 ∧ K_err * t < η / 4 := by
    have h1 := hphiLo_lim.eventually (lt_mem_nhds (sub_lt_self target (by positivity : 0 < η / 2)))
    have h2 := hphiHi_lim.eventually
      (gt_mem_nhds (lt_add_of_pos_right target (by positivity : 0 < η / 2)))
    have h3 := hK_lim.eventually (gt_mem_nhds (by positivity : 0 < η / 4))
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 / 4 ∧
        target - η / 2 < phiLo t ∧ phiHi t < target + η / 2 ∧ K_err * t < η / 4 := by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4),
        h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
        h3.filter_mono nhdsWithin_le_nhds] with t ht0 ht14 h1t h2t h3t
      exact ⟨ht0, ht14.2.le, h1t, h2t, h3t⟩
    obtain ⟨t, ht⟩ := hev.exists
    exact ⟨t, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩
  obtain ⟨t, ht_pos, ht_le, hlo_t, hhi_t, hK_t⟩ := hsmall_t
  let ε : ℝ := t ^ 4
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 4 := by
    calc t ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ ht_pos.le ht_le 4
      _ ≤ 1 / 4 := by norm_num
  have hsqrt_ε : Real.sqrt ε = t ^ 2 := by
    dsimp [ε]; rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg t)]
  have h2t_lt : 2 * Real.sqrt ε < 1 := by rw [hsqrt_ε]; nlinarith only [ht_le, ht_pos]
  obtain ⟨r₀f, hr₀f, htail_f⟩ := exists_cube_tail_lt hf hε_pos
  obtain ⟨r₀g, hr₀g, htail_g⟩ := exists_cube_tail_lt hg hε_pos
  let rε : ℝ := max r₀f r₀g
  have hrε : 1 < rε := lt_of_lt_of_le hr₀f (le_max_left _ _)
  obtain ⟨Aεf, f₁, f₂, f₃, f₄, hAεf, _, hf₁_out, hf₁_bd_f, hf₁_nn, hf₂_nn, hf₃_nn, hf₄_nn, _,
    hsand_f, hf₁_mem, hf₂_mem, hf₃_mem, hf₄_mem, hel_f₂, hel_f₃, hel_f₄, hl_f₄, hl_f₁, hIf_diff⟩ :=
    exists_continuous_cube_approx_at hn hf hε_pos hε_le hrε (htail_f rε (le_max_left _ _))
  obtain ⟨Aεg, g₁, g₂, g₃, g₄, hAεg, _, hg₁_out, hg₁_bd_g, hg₁_nn, hg₂_nn, hg₃_nn, hg₄_nn, _,
    hsand_g, hg₁_mem, hg₂_mem, hg₃_mem, hg₄_mem, hel_g₂, hel_g₃, hel_g₄, hl_g₄, hl_g₁, hIg_diff⟩ :=
    exists_continuous_cube_approx_at hn hg hε_pos hε_le hrε (htail_g rε (le_max_right _ _))
  let Aε : ℝ := max Aεf Aεg
  have hAε : 0 < Aε := lt_of_lt_of_le hAεf (le_max_left _ _)
  have hf₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε := fun y hy ↦
    ⟨(hf₁_bd_f y hy).1, (hf₁_bd_f y hy).2.trans (le_max_left _ _)⟩
  have hg₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ g₁ y ∧ g₁ y ≤ Aε := fun y hy ↦
    ⟨(hg₁_bd_g y hy).1, (hg₁_bd_g y hy).2.trans (le_max_right _ _)⟩
  let Rε : ℝ := (2 * rε) ^ (n + 1) * Aε / ε + rε
  have hl_to (u : (Fin n → ℝ) → ℝ) (hu : MemLPhi n u) {b : ℝ} (hb : 0 ≤ b)
      (h : elPhiNorm n u ≤ ENNReal.ofReal b) : lPhiNorm n u ≤ b := by
    rwa [elPhiNorm_eq_ofReal_lPhiNorm hu, ENNReal.ofReal_le_ofReal_iff hb] at h
  have hl_f₂ : lPhiNorm n f₂ ≤ 2 * t ^ 4 :=
    (hl_to f₂ hf₂_mem hε_pos.le hel_f₂).trans (by dsimp [ε]; linarith)
  have hl_f₃ : lPhiNorm n f₃ ≤ 2 * t ^ 4 :=
    (hl_to f₃ hf₃_mem hε_pos.le hel_f₃).trans (by dsimp [ε]; linarith)
  have hl_g₂ : lPhiNorm n g₂ ≤ 2 * t ^ 4 :=
    (hl_to g₂ hg₂_mem hε_pos.le hel_g₂).trans (by dsimp [ε]; linarith)
  have hl_g₃ : lPhiNorm n g₃ ≤ 2 * t ^ 4 :=
    (hl_to g₃ hg₃_mem hε_pos.le hel_g₃).trans (by dsimp [ε]; linarith)
  have hl_f₄' : lPhiNorm n f₄ ≤ 2 * t ^ 4 := hl_f₄
  have hl_g₄' : lPhiNorm n g₄ ≤ 2 * t ^ 4 := hl_g₄
  let α₁ : ℝ := 1 + 2 * Real.sqrt ε
  let α₂ : ℝ := 1 - 2 * Real.sqrt ε
  have hα₁_pos : 0 < α₁ := by positivity
  have hα₂_pos : 0 < α₂ := sub_pos.mpr h2t_lt
  have h_ext₁ := hExt hrε hε_pos hAε rfl hf₁_mem.integrable hf₁_out hf₁_bd
    hg₁_mem.integrable hg₁_out hg₁_bd hα₁_pos
  have h_ext₂ := hExt hrε hε_pos hAε rfl hf₁_mem.integrable hf₁_out hf₁_bd
    hg₁_mem.integrable hg₁_out hg₁_bd hα₂_pos
  have h_slab := tendsto_slab_bilinearStrongMaximal_zero hn hrε hε_pos hAε rfl
    hf₁_out hf₁_bd hg₁_out hg₁_bd hα₂_pos
  have hη16 : 0 < η / 16 := by positivity
  have h_err3 := eventually_weakWeight_mul_error_cross_le hn hC hbound hf hg hf₃_mem hf₄_mem
    hg₃_mem hg₄_mem ht_pos hl_f₃ hl_f₄' hl_g₃ hl_g₄' hη16
  have h_err4_lo := eventually_weakWeight_mul_error_sq_le hn hC hbound hf₃_mem hf₄_mem
    hg₃_mem hg₄_mem ht_pos hl_f₃ hl_f₄' hl_g₃ hl_g₄' hη16
  have h_err2 := eventually_weakWeight_mul_error_cross_le hn hC hbound hf₁_mem hg₁_mem hf₂_mem
    hf₃_mem hg₂_mem hg₃_mem ht_pos hl_f₂ hl_f₃ hl_g₂ hl_g₃ hη16
  have h_err4_hi := eventually_weakWeight_mul_error_sq_le hn hC hbound hf₂_mem hf₃_mem
    hg₂_mem hg₃_mem ht_pos hl_f₂ hl_f₃ hl_g₂ hl_g₃ hη16
  have h_lo_lim : target - η / 2 < c_n / Real.sqrt α₁ * Real.sqrt ((∫ y, f₁ y) * (∫ y, g₁ y)) := by
    have h1 : max (Lf - 2 * t ^ 4) 0 ≤ ∫ y, f₁ y :=
      max_le (by linarith [(abs_le.mp hIf_diff).1]) (integral_nonneg hf₁_nn)
    have h2 : max (Lg - 2 * t ^ 4) 0 ≤ ∫ y, g₁ y :=
      max_le (by linarith [(abs_le.mp hIg_diff).1]) (integral_nonneg hg₁_nn)
    have hle_phi : phiLo t ≤ c_n / Real.sqrt α₁ * Real.sqrt ((∫ y, f₁ y) * (∫ y, g₁ y)) := by
      dsimp [phiLo, α₁]; rw [hsqrt_ε]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul h1 h2
        (le_max_right _ _) (integral_nonneg hf₁_nn))) (by positivity)
    exact hlo_t.trans_le hle_phi
  have h_hi_lim : c_n / Real.sqrt α₂ * Real.sqrt ((∫ y, f₁ y) * (∫ y, g₁ y)) < target + η / 2 := by
    have h1 : ∫ y, f₁ y ≤ Lf + 2 * t ^ 4 := by linarith [(abs_le.mp hIf_diff).2]
    have h2 : ∫ y, g₁ y ≤ Lg + 2 * t ^ 4 := by linarith [(abs_le.mp hIg_diff).2]
    have hle_phi : c_n / Real.sqrt α₂ * Real.sqrt ((∫ y, f₁ y) * (∫ y, g₁ y)) ≤ phiHi t := by
      dsimp [phiHi, α₂]; rw [hsqrt_ε]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul h1 h2
        (integral_nonneg hg₁_nn) (by positivity))) (by positivity)
    exact hle_phi.trans_lt hhi_t
  filter_upwards [self_mem_nhdsWithin,
    h_ext₁.eventually (lt_mem_nhds (sub_lt_self _ hη16)),
    h_ext₂.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη16)),
    h_slab.eventually (gt_mem_nhds hη16),
    h_err3, h_err4_lo, h_err2, h_err4_hi] with
    lam (hlam : 0 < lam) he₁ he₂ hslab hr3 hr4_lo hr2 hr4_hi
  rw [show (2 * rε) ^ (n + 1) * Aε / ε + rε = Rε from rfl] at he₁ he₂ hslab
  have hw_nn : 0 ≤ weakLPhiWeight n lam := (weakLPhiWeight_pos hlam).le
  have hfin_bi (u v : (Fin n → ℝ) → ℝ) (hu : MemLPhi n u) (hv : MemLPhi n v) {β : ℝ} (hβ : 0 < β) :
      volume {x | ENNReal.ofReal β < multilinearStrongMaximal ![u, v] x} ≠ ∞ := by
    let hb := Real.sqrt β
    have hhb : 0 < hb := Real.sqrt_pos.mpr hβ
    have hsub : {x | ENNReal.ofReal β < multilinearStrongMaximal ![u, v] x} ⊆
        {x | ENNReal.ofReal hb < strongMaximal u x} ∪
          {x | ENNReal.ofReal hb < strongMaximal v x} := by
      intro x hx; simp only [Set.mem_union, Set.mem_ofPred_eq]
      by_contra hnot; push Not at hnot
      refine hx.not_ge ((multilinearStrongMaximal_two_le_mul u v x).trans ?_)
      calc strongMaximal u x * strongMaximal v x
          ≤ ENNReal.ofReal hb * ENNReal.ofReal hb := mul_le_mul' hnot.1 hnot.2
        _ = ENNReal.ofReal β := by rw [← ENNReal.ofReal_mul hhb.le, Real.mul_self_sqrt hβ.le]
    have hf_s (w : (Fin n → ℝ) → ℝ) (hw : MemLPhi n w) :
        volume {x | ENNReal.ofReal hb < strongMaximal w x} ≠ ∞ :=
      measure_levelSet_ne_top_of_bound ((hbound w hw).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.elPhiNorm_lt_top)) hhb
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf_s u hu, hf_s v hv⟩)
      ((measure_mono hsub).trans (measure_union_le _ _))
  have hfin_fg := hfin_bi f g hf hg (sq_pos_of_pos hlam)
  have hfin_fg₁ (α : ℝ) (hα : 0 < α) :=
    hfin_bi f₁ g₁ hf₁_mem hg₁_mem (mul_pos hα (sq_pos_of_pos hlam))
  have hfin_sum {a₁ a₂ a₃ a₄ : (Fin n → ℝ) → ℝ} (ha₁ : MemLPhi n a₁) (ha₂ : MemLPhi n a₂)
      (ha₃ : MemLPhi n a₃) (ha₄ : MemLPhi n a₄)
      {b₁ b₂ b₃ b₄ : (Fin n → ℝ) → ℝ} (hb₁ : MemLPhi n b₁) (hb₂ : MemLPhi n b₂)
      (hb₃ : MemLPhi n b₃) (hb₄ : MemLPhi n b₄) :
      volume {x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2) <
        multilinearStrongMaximal ![a₁, b₁] x + multilinearStrongMaximal ![a₂, b₂] x +
          multilinearStrongMaximal ![a₃, b₃] x + multilinearStrongMaximal ![a₄, b₄] x} ≠ ∞ := by
    have hsplit : {x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2) <
          multilinearStrongMaximal ![a₁, b₁] x + multilinearStrongMaximal ![a₂, b₂] x +
            multilinearStrongMaximal ![a₃, b₃] x + multilinearStrongMaximal ![a₄, b₄] x} ⊆
        {x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2 / 4) < multilinearStrongMaximal ![a₁, b₁] x} ∪
          {x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2 / 4) < multilinearStrongMaximal ![a₂, b₂] x} ∪
          {x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2 / 4) < multilinearStrongMaximal ![a₃, b₃] x} ∪
          {x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2 / 4) <
            multilinearStrongMaximal ![a₄, b₄] x} := by
      intro x hx; simp only [Set.mem_union, Set.mem_ofPred_eq] at hx ⊢
      by_contra hnot; push Not at hnot; rcases hnot with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have hq : 0 ≤ Real.sqrt ε * lam ^ 2 / 4 := by positivity
      refine hx.not_ge ((add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans ?_)
      rw [← ENNReal.ofReal_add hq hq, ← ENNReal.ofReal_add (by positivity) hq,
        ← ENNReal.ofReal_add (by positivity) hq]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hpos4 : 0 < Real.sqrt ε * lam ^ 2 / 4 := by positivity
    have hne1 := hfin_bi a₁ b₁ ha₁ hb₁ hpos4
    have hne2 := hfin_bi a₂ b₂ ha₂ hb₂ hpos4
    have hne3 := hfin_bi a₃ b₃ ha₃ hb₃ hpos4
    have hne4 := hfin_bi a₄ b₄ ha₄ hb₄ hpos4
    have h12 : volume (_ ∪ _) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) (measure_union_le _ _)
    have h123 : volume (_ ∪ _) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h12, hne3⟩) (measure_union_le _ _)
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h123, hne4⟩)
      ((measure_mono hsplit).trans (measure_union_le _ _))
  have hfin_e3 := hfin_sum hf hf hf₃_mem hf₄_mem hg₃_mem hg₄_mem hg hg
  have hfin_e4_lo := hfin_sum hf₃_mem hf₃_mem hf₄_mem hf₄_mem hg₃_mem hg₄_mem hg₃_mem hg₄_mem
  have hfin_e2 := hfin_sum hf₁_mem hf₁_mem hf₂_mem hf₃_mem hg₂_mem hg₃_mem hg₁_mem hg₁_mem
  have hfin_e4_hi := hfin_sum hf₂_mem hf₂_mem hf₃_mem hf₃_mem hg₂_mem hg₃_mem hg₂_mem hg₃_mem
  have hsdiff_sub := bilinearStrongMaximal_levelSet_sdiff_subset hf₁_nn hf₃_nn hf₄_nn
    hg₁_nn hg₃_nn hg₄_nn hf.aestronglyMeasurable hf₃_mem.aestronglyMeasurable
    hg.aestronglyMeasurable hg₃_mem.aestronglyMeasurable
    (fun y ↦ (hsand_f y).1) (fun y ↦ (hsand_g y).1) lam ε
  rw [show 1 + 2 * Real.sqrt ε = α₁ from rfl] at hsdiff_sub
  have hlow_ext : volume ({x | ∀ k, Rε < |x k|} ∩
        {x | ENNReal.ofReal (α₁ * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x}) ≤
      volume {x | ENNReal.ofReal (α₁ * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x} :=
    measure_mono Set.inter_subset_right
  have hlow_w : weakLPhiWeight n lam * (volume ({x | ∀ k, Rε < |x k|} ∩
        {x | ENNReal.ofReal (α₁ * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x})).toReal -
      weakLPhiWeight n lam * (volume {x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2) <
        multilinearStrongMaximal ![f, g₃] x + multilinearStrongMaximal ![f, g₄] x +
          multilinearStrongMaximal ![f₃, g] x + multilinearStrongMaximal ![f₄, g] x}).toReal -
      weakLPhiWeight n lam * (volume {x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2) <
        multilinearStrongMaximal ![f₃, g₃] x + multilinearStrongMaximal ![f₃, g₄] x +
          multilinearStrongMaximal ![f₄, g₃] x + multilinearStrongMaximal ![f₄, g₄] x}).toReal ≤
      weakLPhiWeight n lam *
        (volume {x | ENNReal.ofReal (lam ^ 2) < multilinearStrongMaximal ![f, g] x}).toReal := by
    have h1 := ENNReal.toReal_mono (hfin_fg₁ α₁ hα₁_pos) hlow_ext
    have h2 := toReal_measure_sub_le_of_sdiff_subset hsdiff_sub hfin_e3 hfin_e4_lo hfin_fg
    have h3 : (volume ({x | ∀ k, Rε < |x k|} ∩
          {x | ENNReal.ofReal (α₁ * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x})).toReal -
        (volume {x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2) <
          multilinearStrongMaximal ![f, g₃] x + multilinearStrongMaximal ![f, g₄] x +
            multilinearStrongMaximal ![f₃, g] x + multilinearStrongMaximal ![f₄, g] x}).toReal -
        (volume {x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2) <
          multilinearStrongMaximal ![f₃, g₃] x + multilinearStrongMaximal ![f₃, g₄] x +
            multilinearStrongMaximal ![f₄, g₃] x +
            multilinearStrongMaximal ![f₄, g₄] x}).toReal ≤
        (volume {x | ENNReal.ofReal (lam ^ 2) < multilinearStrongMaximal ![f, g] x}).toReal :=
      by linarith only [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left h3 hw_nn
    linarith only [hmul]
  have hunion_sub := bilinearStrongMaximal_levelSet_subset_union hf₁_nn hf₂_nn hf₃_nn
    hg₁_nn hg₂_nn hg₃_nn hf₁_mem.aestronglyMeasurable hf₂_mem.aestronglyMeasurable
    hg₁_mem.aestronglyMeasurable hg₂_mem.aestronglyMeasurable
    (fun y ↦ (hsand_f y).2.1) (fun y ↦ (hsand_g y).2.1) (lam := lam) h2t_lt
  rw [show 1 - 2 * Real.sqrt ε = α₂ from rfl] at hunion_sub
  have hsplit₁ : {x | ENNReal.ofReal (α₂ * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x} ⊆
      ({x | ∀ k, Rε < |x k|} ∩
        {x | ENNReal.ofReal (α₂ * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x}) ∪
      ({x | ∃ k, |x k| ≤ Rε} ∩
        {x | ENNReal.ofReal (α₂ * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x}) := by
    intro x hx; by_cases hall : ∀ k, Rε < |x k|
    · exact Or.inl ⟨hall, hx⟩
    · push Not at hall; exact Or.inr ⟨hall, hx⟩
  have hfin_ext : volume ({x | ∀ k, Rε < |x k|} ∩
      {x | ENNReal.ofReal (α₂ * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x}) ≠ ∞ :=
    ne_top_of_le_ne_top (hfin_fg₁ α₂ hα₂_pos) (measure_mono Set.inter_subset_right)
  have hfin_sl : volume ({x | ∃ k, |x k| ≤ Rε} ∩
      {x | ENNReal.ofReal (α₂ * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x}) ≠ ∞ :=
    ne_top_of_le_ne_top (hfin_fg₁ α₂ hα₂_pos) (measure_mono Set.inter_subset_right)
  have hup_w : weakLPhiWeight n lam *
        (volume {x | ENNReal.ofReal (lam ^ 2) < multilinearStrongMaximal ![f, g] x}).toReal ≤
      weakLPhiWeight n lam * (volume ({x | ∀ k, Rε < |x k|} ∩
        {x | ENNReal.ofReal (α₂ * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x})).toReal +
      weakLPhiWeight n lam * (volume ({x | ∃ k, |x k| ≤ Rε} ∩
        {x | ENNReal.ofReal (α₂ * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x})).toReal +
      weakLPhiWeight n lam * (volume {x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2) <
        multilinearStrongMaximal ![f₁, g₂] x + multilinearStrongMaximal ![f₁, g₃] x +
          multilinearStrongMaximal ![f₂, g₁] x + multilinearStrongMaximal ![f₃, g₁] x}).toReal +
      weakLPhiWeight n lam * (volume {x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2) <
        multilinearStrongMaximal ![f₂, g₂] x + multilinearStrongMaximal ![f₂, g₃] x +
          multilinearStrongMaximal ![f₃, g₂] x + multilinearStrongMaximal ![f₃, g₃] x}).toReal := by
    have h1 := toReal_measure_le_add_three_of_subset hunion_sub
      (hfin_fg₁ α₂ hα₂_pos) hfin_e2 hfin_e4_hi
    have h2 : (volume {x | ENNReal.ofReal (α₂ * lam ^ 2) <
          multilinearStrongMaximal ![f₁, g₁] x}).toReal ≤
        (volume ({x | ∀ k, Rε < |x k|} ∩
          {x | ENNReal.ofReal (α₂ * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x})).toReal +
        (volume ({x | ∃ k, |x k| ≤ Rε} ∩
          {x | ENNReal.ofReal (α₂ * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x})).toReal := by
      rw [← ENNReal.toReal_add hfin_ext hfin_sl]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_ext, hfin_sl⟩)
        ((measure_mono hsplit₁).trans (measure_union_le _ _))
    have h3 : (volume {x | ENNReal.ofReal (lam ^ 2) <
          multilinearStrongMaximal ![f, g] x}).toReal ≤
        (volume ({x | ∀ k, Rε < |x k|} ∩
          {x | ENNReal.ofReal (α₂ * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x})).toReal +
        (volume ({x | ∃ k, |x k| ≤ Rε} ∩
          {x | ENNReal.ofReal (α₂ * lam ^ 2) < multilinearStrongMaximal ![f₁, g₁] x})).toReal +
        (volume {x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2) <
          multilinearStrongMaximal ![f₁, g₂] x + multilinearStrongMaximal ![f₁, g₃] x +
            multilinearStrongMaximal ![f₂, g₁] x + multilinearStrongMaximal ![f₃, g₁] x}).toReal +
        (volume {x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2) <
          multilinearStrongMaximal ![f₂, g₂] x + multilinearStrongMaximal ![f₂, g₃] x +
            multilinearStrongMaximal ![f₃, g₂] x +
            multilinearStrongMaximal ![f₃, g₃] x}).toReal := by linarith only [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left h3 hw_nn
    linarith only [hmul]
  have hK_expand : K_err * t =
      2 * C_op * (2 ^ (2 * n + 2) * (lPhiNorm n f + lPhiNorm n g + 8)) * t +
        2 * C_op * (lPhiNorm n f + lPhiNorm n g) * t + 32 * C_op * t := by
    dsimp only [K_err]; ring
  have hK_lo_bd : (2 * C_op * (lPhiNorm n f + lPhiNorm n g) + 16 * C_op) * t +
      16 * C_op * t ^ 3 ≤ K_err * t := by
    have ht2 : t ^ 2 ≤ t := by nlinarith only [ht_le, ht_pos]
    have ht3 : t ^ 3 ≤ t := by nlinarith only [ht2, ht_le, ht_pos]
    have h1 : 16 * C_op * t ^ 3 ≤ 16 * C_op * t := by gcongr
    have h2 : 0 ≤ 2 * C_op * (2 ^ (2 * n + 2) * (lPhiNorm n f + lPhiNorm n g + 8)) * t := by
      have := lPhiNorm_nonneg n f; have := lPhiNorm_nonneg n g; positivity
    linarith only [h1, h2, hK_expand]
  have hK_hi_bd : (2 * C_op * (lPhiNorm n f₁ + lPhiNorm n g₁) + 16 * C_op) * t +
      16 * C_op * t ^ 3 ≤ K_err * t := by
    have ht2 : t ^ 2 ≤ t := by nlinarith only [ht_le, ht_pos]
    have ht3 : t ^ 3 ≤ t := by nlinarith only [ht2, ht_le, ht_pos]
    have h1 : 16 * C_op * t ^ 3 ≤ 16 * C_op * t := by gcongr
    have h2 : 2 * C_op * (lPhiNorm n f₁ + lPhiNorm n g₁) ≤
        2 * C_op * (2 ^ (2 * n + 2) * (lPhiNorm n f + lPhiNorm n g + 8)) := by
      have hε1 : 4 * ε ≤ 4 := by linarith only [hε_le]
      have hf1 : lPhiNorm n f₁ ≤ 2 ^ (2 * n + 2) * (lPhiNorm n f + 4) :=
        hl_f₁.trans (mul_le_mul_of_nonneg_left (by linarith only [hε1]) (by positivity))
      have hg1 : lPhiNorm n g₁ ≤ 2 ^ (2 * n + 2) * (lPhiNorm n g + 4) :=
        hl_g₁.trans (mul_le_mul_of_nonneg_left (by linarith only [hε1]) (by positivity))
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc lPhiNorm n f₁ + lPhiNorm n g₁
          ≤ 2 ^ (2 * n + 2) * (lPhiNorm n f + 4) +
              2 ^ (2 * n + 2) * (lPhiNorm n g + 4) := add_le_add hf1 hg1
        _ = 2 ^ (2 * n + 2) * (lPhiNorm n f + lPhiNorm n g + 8) := by ring
    have h3 : 0 ≤ 2 * C_op * (lPhiNorm n f + lPhiNorm n g) * t := by
      have := lPhiNorm_nonneg n f; have := lPhiNorm_nonneg n g; positivity
    have h2t : 2 * C_op * (lPhiNorm n f₁ + lPhiNorm n g₁) * t ≤
        2 * C_op * (2 ^ (2 * n + 2) * (lPhiNorm n f + lPhiNorm n g + 8)) * t :=
      mul_le_mul_of_nonneg_right h2 ht_pos.le
    rw [add_mul]
    linarith only [h1, h2t, h3, hK_expand]
  have hlo_final : target - η < weakLPhiWeight n lam *
      (volume {x | ENNReal.ofReal (lam ^ 2) < multilinearStrongMaximal ![f, g] x}).toReal := by
    rw [show ε = t ^ 4 from rfl] at hlow_w
    linarith only [hη, h_lo_lim, he₁, hr3, hr4_lo, hlow_w, hK_lo_bd, hK_t]
  have hhi_final : weakLPhiWeight n lam *
      (volume {x | ENNReal.ofReal (lam ^ 2) < multilinearStrongMaximal ![f, g] x}).toReal <
      target + η := by
    rw [show ε = t ^ 4 from rfl] at hup_w
    linarith only [hη, h_hi_lim, he₂, hslab, hr2, hr4_hi, hup_w, hK_hi_bd, hK_t]
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · rw [← weakLPhiWeight_def n lam]; linarith only [hlo_final]
  · rw [← weakLPhiWeight_def n lam]; linarith only [hhi_final]

/-- **Theorem 3.1** (equation `(3.1)`, repaired for `2 ≤ n`):
$\lambda \to 0^+$ limiting weak-type behavior of the bilinear strong maximal operator
`multilinearStrongMaximal ![f, g]`. -/
theorem theorem3_eq31 {n : ℕ} (hn : 2 ≤ n) {f g : (Fin n → ℝ) → ℝ}
    (hf : MemLPhi n f) (hg : MemLPhi n g) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
        (volume {x | ENNReal.ofReal (lam ^ 2) < multilinearStrongMaximal ![f, g] x}).toReal)
      (𝓝[>] 0)
      (𝓝 (((2 : ℝ) ^ n / ((n - 1).factorial : ℝ)) * Real.sqrt ((∫ x, |f x|) * (∫ x, |g x|)))) :=
  tendsto_weakWeight_bilinearLevelSet_general (by omega) (by positivity)
    (fun hrε hε hAε hRε hfi hfo hfb hgi hgo hgb _ hα ↦
      tendsto_exterior_bilinearStrongMaximal hn hrε hε hAε hRε hfi hfo hfb hgi hgo hgb hα)
    hf hg

/-- Power `(1 / 2 : ℝ)` formulation of **Theorem 3.1** (equation `(3.1)`, repaired for `2 ≤ n`). -/
theorem theorem3_eq31_rpow {n : ℕ} (hn : 2 ≤ n) {f g : (Fin n → ℝ) → ℝ}
    (hf : MemLPhi n f) (hg : MemLPhi n g) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
        (volume {x | ENNReal.ofReal (lam ^ 2) < multilinearStrongMaximal ![f, g] x}).toReal)
      (𝓝[>] 0)
      (𝓝 (((2 : ℝ) ^ n / ((n - 1).factorial : ℝ)) *
        ((∫ x, |f x|) * (∫ x, |g x|)) ^ (1 / 2 : ℝ))) := by
  simpa only [← Real.sqrt_eq_rpow] using theorem3_eq31 hn hf hg

/-- Exact **Theorem 3.1** (equation `(3.1)`) limit in dimension `n = 1`: with `Φ_1(t) = 2t`, the
limiting weak-type ratio equals `(‖f‖_{L¹} ‖g‖_{L¹})^{1/2}` rather than
`2 (‖f‖_{L¹} ‖g‖_{L¹})^{1/2}`. -/
theorem theorem3_eq31_dim_one {f g : (Fin 1 → ℝ) → ℝ}
    (hf : MemLPhi 1 f) (hg : MemLPhi 1 g) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (1 - 1))) *
        (volume {x | ENNReal.ofReal (lam ^ 2) < multilinearStrongMaximal ![f, g] x}).toReal)
      (𝓝[>] 0) (𝓝 (Real.sqrt ((∫ x, |f x|) * (∫ x, |g x|)))) := by
  simpa only [one_mul] using tendsto_weakWeight_bilinearLevelSet_general le_rfl zero_lt_one
    (fun hrε hε hAε hRε hfi hfo hfb hgi hgo hgb _ hα ↦
      tendsto_exterior_bilinearStrongMaximal_dim_one hrε hε hAε hRε hfi hfo hfb hgi hgo hgb hα)
    hf hg

/-- Counterexample refuting the unguarded `n = 1` literal statement of **Theorem 3.1**
(equation `(3.1)`, `QWX-210408-2.tex`:504–505): on `f = g = 1_{[-1, 1]} ∈ L_{Φ_1}(ℝ)`, the limit
is `2`, not `4`. -/
theorem theorem3_eq31_dim_one_counterexample :
    ∃ f g : (Fin 1 → ℝ) → ℝ, MemLPhi 1 f ∧ MemLPhi 1 g ∧
      0 < ∫ x, |f x| ∧ 0 < ∫ x, |g x| ∧
      ¬ Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (1 - 1))) *
          (volume {x | ENNReal.ofReal (lam ^ 2) < multilinearStrongMaximal ![f, g] x}).toReal)
        (𝓝[>] 0)
        (𝓝 (((2 : ℝ) ^ 1 / ((1 - 1).factorial : ℝ)) *
          Real.sqrt ((∫ x, |f x|) * (∫ x, |g x|)))) := by
  let f : (Fin 1 → ℝ) → ℝ := (cubeBox 1 1).indicator 1
  have hf : MemLPhi 1 f := by
    dsimp [f]; rw [cubeBox_def]; exact MemLPhi.indicator_box _ _ 1
  have hint : ∫ x, |f x| = 2 := by
    have hcongr : (fun x ↦ |f x|) = (cubeBox 1 1).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ cubeBox 1 1 <;> simp [f, hx]
    rw [hcongr, integral_indicator (measurableSet_cubeBox 1 1), setIntegral_const, Measure.real_def,
      volume_cubeBox 1 zero_le_one, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    norm_num
  refine ⟨f, f, hf, hf, by linarith, by linarith, fun hbad ↦ ?_⟩
  have huniq := tendsto_nhds_unique (theorem3_eq31_dim_one hf hf) hbad
  rw [hint] at huniq
  have hsq : Real.sqrt (2 * 2) = 2 := by
    rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq] at huniq
  norm_num at huniq

/-- **Theorem 3.1** (equation `(3.2)`): for every `1 ≤ n` and
`f, g ∈ L_{\Phi_n}(ℝ^n)`, the bilinear weak-type level measure vanishes as `λ → ∞`. -/
theorem theorem3_eq32 {n : ℕ} (hn : 1 ≤ n) {f g : (Fin n → ℝ) → ℝ}
    (hf : MemLPhi n f) (hg : MemLPhi n g) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
        (volume {x | ENNReal.ofReal (lam ^ 2) < multilinearStrongMaximal ![f, g] x}).toReal)
      atTop (𝓝 0) := by
  have hsum : Tendsto (fun lam : ℝ ↦
      (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
          (volume {x | ENNReal.ofReal lam < strongMaximal f x}).toReal +
        (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
          (volume {x | ENNReal.ofReal lam < strongMaximal g x}).toReal) atTop (𝓝 0) := by
    simpa only [add_zero] using (theorem1_part_ii hn hf).add (theorem1_part_ii hn hg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam (hlam : 0 < lam)
    rw [← weakLPhiWeight_def n lam]
    exact mul_nonneg (weakLPhiWeight_pos hlam).le ENNReal.toReal_nonneg
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam (hlam : 0 < lam)
    have hsub : {x | ENNReal.ofReal (lam ^ 2) < multilinearStrongMaximal ![f, g] x} ⊆
        {x | ENNReal.ofReal lam < strongMaximal f x} ∪
          {x | ENNReal.ofReal lam < strongMaximal g x} := by
      intro x hx; simp only [Set.mem_union, Set.mem_ofPred_eq]
      by_contra hnot; push Not at hnot
      refine hx.not_ge ((multilinearStrongMaximal_two_le_mul f g x).trans ?_)
      calc strongMaximal f x * strongMaximal g x
          ≤ ENNReal.ofReal lam * ENNReal.ofReal lam := mul_le_mul' hnot.1 hnot.2
        _ = ENNReal.ofReal (lam ^ 2) := by rw [← ENNReal.ofReal_mul hlam.le, sq]
    have hf_fin : volume {x | ENNReal.ofReal lam < strongMaximal f x} ≠ ∞ :=
      measure_levelSet_ne_top_of_bound (strongMaximal_memWeakLPhi hn hf).eWeakLPhiNorm_lt_top hlam
    have hg_fin : volume {x | ENNReal.ofReal lam < strongMaximal g x} ≠ ∞ :=
      measure_levelSet_ne_top_of_bound (strongMaximal_memWeakLPhi hn hg).eWeakLPhiNorm_lt_top hlam
    have hvol_le : (volume {x | ENNReal.ofReal (lam ^ 2) <
          multilinearStrongMaximal ![f, g] x}).toReal ≤
        (volume {x | ENNReal.ofReal lam < strongMaximal f x}).toReal +
          (volume {x | ENNReal.ofReal lam < strongMaximal g x}).toReal := by
      rw [← ENNReal.toReal_add hf_fin hg_fin]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_fin, hg_fin⟩)
        ((measure_mono hsub).trans (measure_union_le _ _))
    rw [← weakLPhiWeight_def n lam]
    have hmul := mul_le_mul_of_nonneg_left hvol_le (weakLPhiWeight_pos (n := n) hlam).le
    linarith only [hmul]

end Papers.arxiv_2104_03497
