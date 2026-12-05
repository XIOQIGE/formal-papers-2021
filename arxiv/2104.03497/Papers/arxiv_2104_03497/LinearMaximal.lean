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

public import Papers.arxiv_2104_03497.CubeApprox
public import Papers.arxiv_2104_03497.LevelSetSandwiches
public import Papers.arxiv_2104_03497.OrthantAndSlabMeasures

/-!
# Limiting Weak-Type Behaviors of Linear and Centered Strong Maximal Operators

This module formalizes Theorems 1.1 and 1.2 from Qin–Wu–Xue
(`arXiv:2104.03497`, v1, `QWX-210408-2.tex`:137–154, 200–464) under standard Lean axioms:

* `theorem1_memWeakLPhi`, `theorem2_memWeakLPhi`: weak-type membership for all `1 ≤ n`.
* `theorem1_part_i`, `theorem2_part_i`: $\lambda \to 0^+$ limiting weak-type behaviors for
  `2 ≤ n`.
* `theorem1_part_i_dim_one`, `theorem2_part_i_dim_one`,
  `theorem1_part_i_dim_one_counterexample`, `theorem2_part_i_dim_one_counterexample`: exact
  `n = 1` limits (differing by a factor of `1 / 2` from the literal `n`-dimensional formula) and
  disproofs of the unguarded `n = 1` literal claims (`QWX-210408-2.tex`:140, 151).
* `theorem1_part_ii`, `theorem2_part_ii`: $\lambda \to \infty$ vanishing limits for all `1 ≤ n`.
-/

public section

namespace Papers.arxiv_2104_03497

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

theorem measure_levelSet_ne_top_of_bound {n : ℕ} {M : (Fin n → ℝ) → ℝ≥0∞}
    (hfin : eWeakLPhiNorm M < ∞) {r : ℝ} (hr : 0 < r) :
    volume {x | ENNReal.ofReal r < M x} ≠ ∞ := by
  have hle : ENNReal.ofReal (weakLPhiWeight n r) * volume {x | ENNReal.ofReal r < M x} ≤
      eWeakLPhiNorm M := by
    simpa only [eNorm_eq_self] using mul_measure_le_eWeakLPhiNorm M hr
  have hlt : ENNReal.ofReal (weakLPhiWeight n r) * volume {x | ENNReal.ofReal r < M x} < ∞ :=
    hle.trans_lt hfin
  rcases ENNReal.mul_lt_top_iff.mp hlt with ⟨_, h⟩ | h0 | h0
  · exact h.ne
  · exact absurd h0 (ENNReal.ofReal_pos.mpr (weakLPhiWeight_pos hr)).ne'
  · rw [h0]; exact ENNReal.zero_ne_top

theorem toReal_measure_sub_le_of_sdiff_subset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A B C D : Set α} (hsub : A \ (B ∪ C) ⊆ D)
    (hB : μ B ≠ ∞) (hC : μ C ≠ ∞) (hD : μ D ≠ ∞) :
    (μ A).toReal - (μ B).toReal - (μ C).toReal ≤ (μ D).toReal := by
  have hcov : A ⊆ D ∪ (B ∪ C) := fun x hx ↦ by
    by_cases hbc : x ∈ B ∪ C
    · exact Or.inr hbc
    · exact Or.inl (hsub ⟨hx, hbc⟩)
  have hle : μ A ≤ μ D + (μ B + μ C) :=
    (measure_mono hcov).trans
      ((measure_union_le D (B ∪ C)).trans (add_le_add le_rfl (measure_union_le B C)))
  have hBC : μ B + μ C ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hB, hC⟩
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hD, hBC⟩) hle
  rw [ENNReal.toReal_add hD hBC, ENNReal.toReal_add hB hC] at hto
  linarith

theorem toReal_measure_le_add_three_of_subset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A B C D : Set α} (hsub : A ⊆ B ∪ C ∪ D)
    (hB : μ B ≠ ∞) (hC : μ C ≠ ∞) (hD : μ D ≠ ∞) :
    (μ A).toReal ≤ (μ B).toReal + (μ C).toReal + (μ D).toReal := by
  have hle : μ A ≤ μ B + μ C + μ D :=
    (measure_mono hsub).trans
      ((measure_union_le _ D).trans (add_le_add (measure_union_le B C) le_rfl))
  have hBC : μ B + μ C ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hB, hC⟩
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hBC, hD⟩) hle
  rwa [ENNReal.toReal_add hBC hD, ENNReal.toReal_add hB hC] at hto

theorem eventually_weakWeight_mul_levelSet_le {n : ℕ} (hn : 1 ≤ n)
    {M : ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ≥0∞} {C_op : ℝ} (hC : 0 < C_op)
    (hbound : ∀ g : (Fin n → ℝ) → ℝ, MemLPhi n g →
      eWeakLPhiNorm (M g) ≤ ENNReal.ofReal C_op * elPhiNorm n g)
    {g : (Fin n → ℝ) → ℝ} (hg : MemLPhi n g) {α η : ℝ} (hα : 0 < α) (hη : 0 < η) :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      weakLPhiWeight n lam * (volume {x | ENNReal.ofReal (α * lam) < M g x}).toReal ≤
        C_op * lPhiNorm n g / α + η := by
  have hfin : eWeakLPhiNorm (M g) < ∞ :=
    (hbound g hg).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.elPhiNorm_lt_top)
  have hweak_real : weakLPhiNorm (M g) ≤ C_op * lPhiNorm n g := by
    refine weakLPhiNorm_le_of_bound (mul_nonneg hC.le (lPhiNorm_nonneg n g)) ?_
    rw [ENNReal.ofReal_mul hC.le, ← elPhiNorm_eq_ofReal_lPhiNorm hg]; exact hbound g hg
  have hlim : Tendsto (fun lam : ℝ ↦
      ((1 + (max (Real.log (1 / (α * lam))) 0) ^ (n - 1)) /
        (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) * (C_op * lPhiNorm n g / α))
      (𝓝[>] 0) (𝓝 (C_op * lPhiNorm n g / α)) := by
    simpa only [one_mul] using
      (tendsto_weakWeight_ratio_const hn hα).mul_const (C_op * lPhiNorm n g / α)
  filter_upwards [self_mem_nhdsWithin,
    hlim.eventually (gt_mem_nhds (lt_add_of_pos_right (C_op * lPhiNorm n g / α) hη))] with
    lam (hlam : 0 < lam) hlt
  have hmul := mul_measure_toReal_le_weakLPhiNorm hfin (mul_pos hα hlam)
  have hmul' : weakLPhiWeight n (α * lam) *
      (volume {x | ENNReal.ofReal (α * lam) < M g x}).toReal ≤ C_op * lPhiNorm n g := by
    simpa only [eNorm_eq_self] using hmul.trans hweak_real
  have hden1 : 0 < 1 + (max (Real.log (1 / lam)) 0) ^ (n - 1) := by positivity
  have hden2 : 0 < 1 + (max (Real.log (1 / (α * lam))) 0) ^ (n - 1) := by positivity
  have hratio : weakLPhiWeight n lam / weakLPhiWeight n (α * lam) =
      ((1 + (max (Real.log (1 / (α * lam))) 0) ^ (n - 1)) /
        (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) / α := by
    rw [weakLPhiWeight_def, weakLPhiWeight_def]
    field_simp [hlam.ne', hα.ne', hden1.ne', hden2.ne']
  have hstep : weakLPhiWeight n lam * (volume {x | ENNReal.ofReal (α * lam) < M g x}).toReal =
      (weakLPhiWeight n lam / weakLPhiWeight n (α * lam)) *
        (weakLPhiWeight n (α * lam) *
          (volume {x | ENNReal.ofReal (α * lam) < M g x}).toReal) := by
    have hwpos : weakLPhiWeight n (α * lam) ≠ 0 := (weakLPhiWeight_pos (mul_pos hα hlam)).ne'
    field_simp [hwpos]
  rw [hstep, hratio]
  have hratio_nn : 0 ≤ ((1 + (max (Real.log (1 / (α * lam))) 0) ^ (n - 1)) /
      (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) / α := by positivity
  calc _ ≤ (((1 + (max (Real.log (1 / (α * lam))) 0) ^ (n - 1)) /
          (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) / α) * (C_op * lPhiNorm n g) :=
        mul_le_mul_of_nonneg_left hmul' hratio_nn
    _ = ((1 + (max (Real.log (1 / (α * lam))) 0) ^ (n - 1)) /
          (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) * (C_op * lPhiNorm n g / α) := by ring
    _ ≤ C_op * lPhiNorm n g / α + η := hlt.le

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι)
    {g : ι → ℝ → ℝ} {l : ι → ℝ} {F : Filter ℝ} (hg : ∀ i ∈ s, Tendsto (g i) F (𝓝 (l i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, g i x) F (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

theorem tendsto_weakWeight_slab_bound_zero {n : ℕ} (hn : 1 ≤ n)
    {Rε rε Aε α : ℝ} (hRε : 0 < Rε) (hrε : 0 < rε) (hAε : 0 < Aε) (hα : 0 < α) :
    Tendsto (fun lam : ℝ ↦ weakLPhiWeight n lam * ((ENNReal.ofReal ((2 * Rε) ^ n) +
        ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦
            1 ≤ S.card ∧ S.card ≤ n - 1),
          ENNReal.ofReal ((2 : ℝ) ^ (n - S.card) * (2 * Rε) ^ S.card) *
            volume (hyperbolicSet (n - S.card) Rε rε
              (Aε * (2 * rε) ^ (n - S.card) / (α * lam)))).toReal))
      (𝓝[>] 0) (𝓝 0) := by
  let FS := Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦ 1 ≤ S.card ∧ S.card ≤ n - 1)
  have hterm_ne : ∀ S ∈ FS, ∀ lam : ℝ,
      ENNReal.ofReal ((2 : ℝ) ^ (n - S.card) * (2 * Rε) ^ S.card) *
        volume (hyperbolicSet (n - S.card) Rε rε
          (Aε * (2 * rε) ^ (n - S.card) / (α * lam))) ≠ ∞ := fun _ _ _ ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_hyperbolicSet_ne_top hRε hrε)
  have hsum_lim : ∀ S ∈ FS, Tendsto (fun lam : ℝ ↦ weakLPhiWeight n lam *
      (ENNReal.ofReal ((2 : ℝ) ^ (n - S.card) * (2 * Rε) ^ S.card) *
        volume (hyperbolicSet (n - S.card) Rε rε
          (Aε * (2 * rε) ^ (n - S.card) / (α * lam)))).toReal) (𝓝[>] 0) (𝓝 0) := by
    intro S hS; have hSc := (Finset.mem_filter.mp hS).2
    have hn2 : 2 ≤ n := by omega
    have hlow := tendsto_weakWeight_mul_lowerDim_hyperbolic (n := n) (i := S.card) hn2 hSc.1 hSc.2
      (R := Rε) (r := rε) (K := Aε * (2 * rε) ^ (n - S.card)) (α := α)
      hRε hrε (mul_pos hAε (pow_pos (by positivity) _)) hα
    have hmul := hlow.const_mul ((2 : ℝ) ^ (n - S.card) * (2 * Rε) ^ S.card)
    rw [mul_zero] at hmul
    refine hmul.congr fun lam ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), weakLPhiWeight_def]; ring
  have htot : Tendsto (fun lam : ℝ ↦
      weakLPhiWeight n lam * (2 * Rε) ^ n + ∑ S ∈ FS, weakLPhiWeight n lam *
        (ENNReal.ofReal ((2 : ℝ) ^ (n - S.card) * (2 * Rε) ^ S.card) *
          volume (hyperbolicSet (n - S.card) Rε rε
            (Aε * (2 * rε) ^ (n - S.card) / (α * lam)))).toReal)
      (𝓝[>] 0) (𝓝 (0 + ∑ _ ∈ FS, 0)) :=
    ((by simpa only [← weakLPhiWeight_def] using
      tendsto_weakWeight_mul_const hn ((2 * Rε) ^ n) :
      Tendsto (fun lam : ℝ ↦ weakLPhiWeight n lam * (2 * Rε) ^ n) (𝓝[>] 0) (𝓝 0))).add
      (tendsto_finset_sum_nhds FS fun S hS ↦ hsum_lim S hS)
  simp only [Finset.sum_const_zero, add_zero] at htot
  refine htot.congr fun lam ↦ ?_
  have hsum_ne : ∑ S ∈ FS, ENNReal.ofReal ((2 : ℝ) ^ (n - S.card) * (2 * Rε) ^ S.card) *
      volume (hyperbolicSet (n - S.card) Rε rε (Aε * (2 * rε) ^ (n - S.card) / (α * lam))) ≠
      ∞ := ENNReal.sum_ne_top.mpr fun S hS ↦ hterm_ne S hS lam
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hsum_ne, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum fun S hS ↦ hterm_ne S hS lam, mul_add, Finset.mul_sum]

private lemma tendsto_weakWeight_levelSet_general {n : ℕ} (hn : 1 ≤ n)
    {M : ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ≥0∞} {C_op : ℝ} (hC : 0 < C_op)
    (hbound : ∀ g : (Fin n → ℝ) → ℝ, MemLPhi n g →
      eWeakLPhiNorm (M g) ≤ ENNReal.ofReal C_op * elPhiNorm n g)
    (hM_congr_zero : ∀ g : (Fin n → ℝ) → ℝ, (∀ᵐ x ∂volume, ‖g x‖ₑ = 0) → M g = 0)
    (hM_sdiff : ∀ {f f₁ f₃ f₄ : (Fin n → ℝ) → ℝ},
      (∀ y, 0 ≤ f₁ y) → (∀ y, 0 ≤ f₃ y) → (∀ y, 0 ≤ f₄ y) →
      AEStronglyMeasurable f volume → AEStronglyMeasurable f₃ volume →
      (∀ y, f₁ y - f₃ y - f₄ y ≤ |f y|) → ∀ {lam ε : ℝ}, 0 < lam →
        {x | ENNReal.ofReal ((1 + 2 * Real.sqrt ε) * lam) < M f₁ x} \
          ({x | ENNReal.ofReal (Real.sqrt ε * lam) < M f₃ x} ∪
            {x | ENNReal.ofReal (Real.sqrt ε * lam) < M f₄ x}) ⊆
          {x | ENNReal.ofReal lam < M f x})
    (hM_union : ∀ {f f₁ f₂ f₃ : (Fin n → ℝ) → ℝ},
      (∀ y, 0 ≤ f₁ y) → (∀ y, 0 ≤ f₂ y) → (∀ y, 0 ≤ f₃ y) →
      AEStronglyMeasurable f₁ volume → AEStronglyMeasurable f₂ volume →
      (∀ y, |f y| ≤ f₁ y + f₂ y + f₃ y) → ∀ {lam ε : ℝ}, 0 < lam → 2 * Real.sqrt ε < 1 →
        {x | ENNReal.ofReal lam < M f x} ⊆
          {x | ENNReal.ofReal ((1 - 2 * Real.sqrt ε) * lam) < M f₁ x} ∪
            {x | ENNReal.ofReal (Real.sqrt ε * lam) < M f₂ x} ∪
            {x | ENNReal.ofReal (Real.sqrt ε * lam) < M f₃ x})
    {c_n : ℝ} (hc_nn : 0 ≤ c_n)
    (hExt : ∀ {f₁ : (Fin n → ℝ) → ℝ} {rε ε Aε Rε : ℝ},
      1 < rε → 0 < ε → 0 < Aε → Rε = (2 * rε) ^ (n + 1) * Aε / ε + rε →
      Integrable f₁ volume →
      (∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), f₁ y = 0) →
      (∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
        ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε) →
      ∀ {α : ℝ}, 0 < α → Tendsto (fun lam : ℝ ↦ weakLPhiWeight n lam *
        (volume ({x | ∀ k, Rε < |x k|} ∩ {x | ENNReal.ofReal (α * lam) < M f₁ x})).toReal)
        (𝓝[>] 0) (𝓝 (c_n / α * ∫ y, f₁ y)))
    (hSlab : ∀ {f₁ : (Fin n → ℝ) → ℝ} {rε ε Aε Rε t : ℝ},
      1 < rε → 0 < ε → 0 < Aε → Rε = (2 * rε) ^ (n + 1) * Aε / ε + rε →
      (∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), f₁ y = 0) →
      (∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
        ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε) → 0 < t →
      volume ({x | ∃ k, |x k| ≤ Rε} ∩ {x | ENNReal.ofReal t < M f₁ x}) ≤
        ENNReal.ofReal ((2 * Rε) ^ n) +
          ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦
              1 ≤ S.card ∧ S.card ≤ n - 1),
            ENNReal.ofReal ((2 : ℝ) ^ (n - S.card) * (2 * Rε) ^ S.card) *
              volume (hyperbolicSet (n - S.card) Rε rε (Aε * (2 * rε) ^ (n - S.card) / t)))
    {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
      (volume {x | ENNReal.ofReal lam < M f x}).toReal) (𝓝[>] 0) (𝓝 (c_n * ∫ x, |f x|)) := by
  let L : ℝ := ∫ x, |f x|
  have hL_nn : 0 ≤ L := integral_nonneg fun x ↦ abs_nonneg (f x)
  by_cases hL0 : L = 0
  · have hae : (fun x ↦ |f x|) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun x ↦ abs_nonneg (f x))
        hf.integrable.abs).mp hL0
    have hae_enorm : ∀ᵐ x ∂volume, ‖f x‖ₑ = 0 := hae.mono fun x hx ↦ by
      change |f x| = 0 at hx; rw [Real.eNorm_eq_ofReal_abs, hx, ENNReal.ofReal_zero]
    have hM0 : M f = 0 := hM_congr_zero f hae_enorm
    rw [show ∫ x, |f x| = L from rfl, hL0, mul_zero]
    exact tendsto_const_nhds.congr fun lam ↦ by
      have hempty : {x | ENNReal.ofReal lam < M f x} = ∅ := by ext x; simp [hM0]
      rw [hempty, measure_empty, ENNReal.toReal_zero, mul_zero]
  · rw [Metric.tendsto_nhds]
    intro η hη
    let t : ℝ := min (1 / 4) (η / (16 * (c_n * (L + 1) + C_op + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hη (by positivity))
    have ht_le : t ≤ 1 / 4 := min_le_left _ _
    have ht_η : (c_n * (L + 1) + C_op + 1) * t ≤ η / 16 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
    have ht_cn : c_n * (L + 1) * t ≤ η / 16 :=
      (mul_le_mul_of_nonneg_right (by linarith [hC.le] :
        c_n * (L + 1) ≤ c_n * (L + 1) + C_op + 1) ht_pos.le).trans ht_η
    have ht_Cop : C_op * t ≤ η / 16 :=
      (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hc_nn (by linarith : 0 ≤ L + 1)] :
        C_op ≤ c_n * (L + 1) + C_op + 1) ht_pos.le).trans ht_η
    let ε : ℝ := t ^ 2
    have hε_pos : 0 < ε := sq_pos_of_pos ht_pos
    have hε_le : ε ≤ 1 / 4 := by nlinarith [ht_le, ht_pos]
    have hsqrt_ε : Real.sqrt ε = t := Real.sqrt_sq ht_pos.le
    have h2t_lt : 2 * Real.sqrt ε < 1 := by rw [hsqrt_ε]; linarith [ht_le]
    have hε_le_t : ε ≤ t := by nlinarith [ht_le, ht_pos]
    obtain ⟨rε, hrε, Aε, f₁, f₂, f₃, f₄, hAε, _, hf₁_out, hf₁_bd, hf₁_nn, hf₂_nn, hf₃_nn,
      hf₄_nn, _, hsand, hf₁_mem, hf₂_mem, hf₃_mem, hf₄_mem, hel₂, hel₃, hel₄, _, _, hI₁_diff⟩ :=
      exists_continuous_cube_approx hn hf hε_pos hε_le
    let Rε : ℝ := (2 * rε) ^ (n + 1) * Aε / ε + rε
    have hRε_pos : 0 < Rε := by dsimp [Rε]; positivity
    have hfin (g : (Fin n → ℝ) → ℝ) (hg : MemLPhi n g) : eWeakLPhiNorm (M g) < ∞ :=
      (hbound g hg).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.elPhiNorm_lt_top)
    have hl₂ : lPhiNorm n f₂ ≤ ε := by
      rwa [elPhiNorm_eq_ofReal_lPhiNorm hf₂_mem, ENNReal.ofReal_le_ofReal_iff hε_pos.le] at hel₂
    have hl₃ : lPhiNorm n f₃ ≤ ε := by
      rwa [elPhiNorm_eq_ofReal_lPhiNorm hf₃_mem, ENNReal.ofReal_le_ofReal_iff hε_pos.le] at hel₃
    have hl₄ : lPhiNorm n f₄ ≤ 2 * ε := by
      rwa [elPhiNorm_eq_ofReal_lPhiNorm hf₄_mem, ENNReal.ofReal_le_ofReal_iff (by positivity)]
        at hel₄
    let α₁ : ℝ := 1 + 2 * Real.sqrt ε
    let α₂ : ℝ := 1 - 2 * Real.sqrt ε
    have hα₁_pos : 0 < α₁ := by positivity
    have hα₂_pos : 0 < α₂ := sub_pos.mpr h2t_lt
    have hα₂_ge : 1 / 2 ≤ α₂ := by dsimp [α₂]; rw [hsqrt_ε]; linarith [ht_le]
    let I₁ : ℝ := ∫ y, f₁ y
    have hI₁_lo : L - 2 * ε ≤ I₁ := by linarith [(abs_le.mp hI₁_diff).1]
    have hI₁_hi : I₁ ≤ L + 2 * ε := by linarith [(abs_le.mp hI₁_diff).2]
    have h_ext₁ := hExt hrε hε_pos hAε rfl hf₁_mem.integrable hf₁_out hf₁_bd hα₁_pos
    have h_ext₂ := hExt hrε hε_pos hAε rfl hf₁_mem.integrable hf₁_out hf₁_bd hα₂_pos
    have hη8 : (0 : ℝ) < η / 8 := by positivity
    have h_err₂ := eventually_weakWeight_mul_levelSet_le hn hC hbound hf₂_mem ht_pos hη8
    have h_err₃ := eventually_weakWeight_mul_levelSet_le hn hC hbound hf₃_mem ht_pos hη8
    have h_err₄ := eventually_weakWeight_mul_levelSet_le hn hC hbound hf₄_mem ht_pos hη8
    have h_slab := tendsto_weakWeight_slab_bound_zero hn (Rε := Rε) (rε := rε) (Aε := Aε)
      (α := α₂) hRε_pos (zero_lt_one.trans hrε) hAε hα₂_pos
    filter_upwards [self_mem_nhdsWithin,
      h_ext₁.eventually (lt_mem_nhds (sub_lt_self (c_n / α₁ * I₁) hη8)),
      h_ext₂.eventually (gt_mem_nhds (lt_add_of_pos_right (c_n / α₂ * I₁) hη8)),
      h_err₂, h_err₃, h_err₄, h_slab.eventually (gt_mem_nhds hη8)] with
      lam (hlam : 0 < lam) he₁ he₂ hr₂ hr₃ hr₄ hslab
    rw [show (2 * rε) ^ (n + 1) * Aε / ε + rε = Rε from rfl] at he₁ he₂
    have hw_nn : 0 ≤ weakLPhiWeight n lam := (weakLPhiWeight_pos hlam).le
    have hfin_f := measure_levelSet_ne_top_of_bound (hfin f hf) hlam
    have hfin_f₁ : ∀ {α : ℝ}, 0 < α → volume {x | ENNReal.ofReal (α * lam) < M f₁ x} ≠ ∞ :=
      fun hα ↦ measure_levelSet_ne_top_of_bound (hfin f₁ hf₁_mem) (mul_pos hα hlam)
    have hfin_f₂ := measure_levelSet_ne_top_of_bound (hfin f₂ hf₂_mem)
      (mul_pos (Real.sqrt_pos.mpr hε_pos) hlam)
    have hfin_f₃ := measure_levelSet_ne_top_of_bound (hfin f₃ hf₃_mem)
      (mul_pos (Real.sqrt_pos.mpr hε_pos) hlam)
    have hfin_f₄ := measure_levelSet_ne_top_of_bound (hfin f₄ hf₄_mem)
      (mul_pos (Real.sqrt_pos.mpr hε_pos) hlam)
    have hsdiff_sub := hM_sdiff hf₁_nn hf₃_nn hf₄_nn hf.aestronglyMeasurable
      hf₃_mem.aestronglyMeasurable (fun y ↦ (hsand y).1) (ε := ε) hlam
    have hlow_ext : volume ({x | ∀ k, Rε < |x k|} ∩ {x | ENNReal.ofReal (α₁ * lam) < M f₁ x}) ≤
        volume {x | ENNReal.ofReal (α₁ * lam) < M f₁ x} := measure_mono Set.inter_subset_right
    have hlow_real : (volume ({x | ∀ k, Rε < |x k|} ∩
          {x | ENNReal.ofReal (α₁ * lam) < M f₁ x})).toReal -
        (volume {x | ENNReal.ofReal (Real.sqrt ε * lam) < M f₃ x}).toReal -
        (volume {x | ENNReal.ofReal (Real.sqrt ε * lam) < M f₄ x}).toReal ≤
        (volume {x | ENNReal.ofReal lam < M f x}).toReal := by
      have h1 := ENNReal.toReal_mono (hfin_f₁ hα₁_pos) hlow_ext
      have h2 := toReal_measure_sub_le_of_sdiff_subset hsdiff_sub hfin_f₃ hfin_f₄ hfin_f
      linarith
    have hlow_w : weakLPhiWeight n lam * (volume ({x | ∀ k, Rε < |x k|} ∩
          {x | ENNReal.ofReal (α₁ * lam) < M f₁ x})).toReal -
        weakLPhiWeight n lam * (volume {x | ENNReal.ofReal (Real.sqrt ε * lam) < M f₃ x}).toReal -
        weakLPhiWeight n lam * (volume {x | ENNReal.ofReal (Real.sqrt ε * lam) < M f₄ x}).toReal ≤
        weakLPhiWeight n lam * (volume {x | ENNReal.ofReal lam < M f x}).toReal := by
      have hmul := mul_le_mul_of_nonneg_left hlow_real hw_nn; linarith
    have hC3 : C_op * lPhiNorm n f₃ / t ≤ C_op * t := by
      calc C_op * lPhiNorm n f₃ / t ≤ C_op * ε / t := by gcongr
        _ = C_op * t := by dsimp [ε]; field_simp [ht_pos.ne']
    have hC4 : C_op * lPhiNorm n f₄ / t ≤ 2 * C_op * t := by
      calc C_op * lPhiNorm n f₄ / t ≤ C_op * (2 * ε) / t := by gcongr
        _ = 2 * C_op * t := by dsimp [ε]; field_simp [ht_pos.ne']
    have h_main_lo : c_n * L - 2 * c_n * (L + 1) * t ≤ c_n / α₁ * I₁ := by
      have hdiff : c_n * L - c_n / α₁ * I₁ ≤ 2 * c_n * (L + 1) * t := by
        have hα₁_ge : 1 ≤ α₁ := by dsimp [α₁]; linarith [Real.sqrt_nonneg ε]
        calc c_n * L - c_n / α₁ * I₁
            ≤ c_n * L - c_n / α₁ * (L - 2 * ε) := by gcongr
          _ = c_n * (2 * t * L + 2 * ε) / α₁ := by
              dsimp [α₁]; rw [hsqrt_ε]; field_simp [hα₁_pos.ne']; ring
          _ ≤ c_n * (2 * t * L + 2 * t) / 1 := by
              refine div_le_div₀ (by positivity) (by gcongr) zero_lt_one hα₁_ge
          _ = 2 * c_n * (L + 1) * t := by ring
      linarith
    have hlo_final : c_n * L - η <
        weakLPhiWeight n lam * (volume {x | ENNReal.ofReal lam < M f x}).toReal := by
      rw [hsqrt_ε] at hlow_w
      linarith [he₁, hr₃, hr₄, hlow_w, hC3, hC4, h_main_lo, ht_cn, ht_Cop]
    have hunion_sub := hM_union hf₁_nn hf₂_nn hf₃_nn hf₁_mem.aestronglyMeasurable
      hf₂_mem.aestronglyMeasurable (fun y ↦ (hsand y).2.1) hlam h2t_lt
    have hsplit₁ : {x | ENNReal.ofReal (α₂ * lam) < M f₁ x} ⊆
        ({x | ∀ k, Rε < |x k|} ∩ {x | ENNReal.ofReal (α₂ * lam) < M f₁ x}) ∪
          ({x | ∃ k, |x k| ≤ Rε} ∩ {x | ENNReal.ofReal (α₂ * lam) < M f₁ x}) := by
      intro x hx; by_cases hall : ∀ k, Rε < |x k|
      · exact Or.inl ⟨hall, hx⟩
      · push Not at hall; exact Or.inr ⟨hall, hx⟩
    have hslab_bound := hSlab hrε hε_pos hAε rfl hf₁_out hf₁_bd (mul_pos hα₂_pos hlam)
    have hfin_ext : volume ({x | ∀ k, Rε < |x k|} ∩
        {x | ENNReal.ofReal (α₂ * lam) < M f₁ x}) ≠ ∞ :=
      ne_top_of_le_ne_top (hfin_f₁ hα₂_pos) (measure_mono Set.inter_subset_right)
    let FS :=
      Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦ 1 ≤ S.card ∧ S.card ≤ n - 1)
    let slabRHS : ℝ≥0∞ := ENNReal.ofReal ((2 * Rε) ^ n) +
      ∑ S ∈ FS, ENNReal.ofReal ((2 : ℝ) ^ (n - S.card) * (2 * Rε) ^ S.card) *
        volume (hyperbolicSet (n - S.card) Rε rε
          (Aε * (2 * rε) ^ (n - S.card) / (α₂ * lam)))
    have hslabRHS_ne : slabRHS ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.sum_ne_top.mpr fun S _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (volume_hyperbolicSet_ne_top hRε_pos (zero_lt_one.trans hrε))⟩
    have hup_f₁ : (volume {x | ENNReal.ofReal (α₂ * lam) < M f₁ x}).toReal ≤
        (volume ({x | ∀ k, Rε < |x k|} ∩
          {x | ENNReal.ofReal (α₂ * lam) < M f₁ x})).toReal + slabRHS.toReal := by
      have h1 := (measure_mono hsplit₁).trans (measure_union_le (μ := volume) _ _)
      have h2 := h1.trans (add_le_add le_rfl hslab_bound)
      have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_ext, hslabRHS_ne⟩) h2
      rwa [ENNReal.toReal_add hfin_ext hslabRHS_ne] at hto
    have hup_real : (volume {x | ENNReal.ofReal lam < M f x}).toReal ≤
        (volume ({x | ∀ k, Rε < |x k|} ∩
          {x | ENNReal.ofReal (α₂ * lam) < M f₁ x})).toReal + slabRHS.toReal +
        (volume {x | ENNReal.ofReal (Real.sqrt ε * lam) < M f₂ x}).toReal +
        (volume {x | ENNReal.ofReal (Real.sqrt ε * lam) < M f₃ x}).toReal := by
      have h3 := toReal_measure_le_add_three_of_subset hunion_sub (hfin_f₁ hα₂_pos) hfin_f₂ hfin_f₃
      linarith
    have hup_w : weakLPhiWeight n lam * (volume {x | ENNReal.ofReal lam < M f x}).toReal ≤
        weakLPhiWeight n lam * (volume ({x | ∀ k, Rε < |x k|} ∩
          {x | ENNReal.ofReal (α₂ * lam) < M f₁ x})).toReal +
        weakLPhiWeight n lam * slabRHS.toReal +
        weakLPhiWeight n lam * (volume {x | ENNReal.ofReal (Real.sqrt ε * lam) < M f₂ x}).toReal +
        weakLPhiWeight n lam *
          (volume {x | ENNReal.ofReal (Real.sqrt ε * lam) < M f₃ x}).toReal := by
      have hmul := mul_le_mul_of_nonneg_left hup_real hw_nn; linarith
    have hC2 : C_op * lPhiNorm n f₂ / t ≤ C_op * t := by
      calc C_op * lPhiNorm n f₂ / t ≤ C_op * ε / t := by gcongr
        _ = C_op * t := by dsimp [ε]; field_simp [ht_pos.ne']
    have h_main_hi : c_n / α₂ * I₁ ≤ c_n * L + 4 * c_n * (L + 1) * t := by
      have hdiff : c_n / α₂ * I₁ - c_n * L ≤ 4 * c_n * (L + 1) * t := by
        have h12 : 1 - 2 * t ≠ 0 := by linarith [ht_le]
        calc c_n / α₂ * I₁ - c_n * L
            ≤ c_n / α₂ * (L + 2 * ε) - c_n * L := by gcongr
          _ = c_n * (2 * t * L + 2 * ε) / α₂ := by
              dsimp [α₂]; rw [hsqrt_ε]; field_simp [h12]; ring
          _ ≤ c_n * (2 * t * L + 2 * t) / (1 / 2) := by
              refine div_le_div₀ (by positivity) (by gcongr) (by norm_num) hα₂_ge
          _ = 4 * c_n * (L + 1) * t := by ring
      linarith
    have hhi_final :
        weakLPhiWeight n lam * (volume {x | ENNReal.ofReal lam < M f x}).toReal <
          c_n * L + η := by
      rw [hsqrt_ε] at hup_w
      linarith [he₂, hslab, hr₂, hr₃, hup_w, hC2, hC3, h_main_hi, ht_cn, ht_Cop]
    rw [Real.dist_eq, abs_lt]
    refine ⟨?_, ?_⟩
    · rw [← weakLPhiWeight_def n lam]; linarith
    · rw [← weakLPhiWeight_def n lam]; linarith

private lemma tendsto_exterior_strongMaximal {n : ℕ} (hn : 2 ≤ n)
    {f₁ : (Fin n → ℝ) → ℝ} {rε ε Aε Rε : ℝ} (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε)
    (hRε : Rε = (2 * rε) ^ (n + 1) * Aε / ε + rε) (hf₁_int : Integrable f₁ volume)
    (hf₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), f₁ y = 0)
    (hf₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun lam : ℝ ↦ weakLPhiWeight n lam *
      (volume ({x | ∀ k, Rε < |x k|} ∩
        {x | ENNReal.ofReal (α * lam) < strongMaximal f₁ x})).toReal)
      (𝓝[>] 0) (𝓝 (((2 : ℝ) ^ n / ((n - 1).factorial : ℝ)) / α * ∫ y, f₁ y)) := by
  have hRε_pos : 0 < Rε := by rw [hRε]; positivity
  have hf₁_out' : ∀ y ∉ cubeBox n rε, f₁ y = 0 := fun y hy ↦
    hf₁_out y (by simpa only [cubeBox_def] using hy)
  have hf₁_bd' : ∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε := fun y hy ↦
    hf₁_bd y (by simpa only [cubeBox_def] using hy)
  have hI_pos := integral_f1_pos hrε hε hf₁_int hf₁_out' hf₁_bd'
  have hlim := (tendsto_weakWeight_mul_hyperbolic_dim_ge_two hn (R := Rε) (r := rε)
    (M := ∫ y, f₁ y) (α := α) hRε_pos (zero_lt_one.trans hrε) hI_pos hα).const_mul ((2 : ℝ) ^ n)
  have hval : (2 : ℝ) ^ n * ((∫ y, f₁ y) / (α * ((n - 1).factorial : ℝ))) =
      ((2 : ℝ) ^ n / ((n - 1).factorial : ℝ)) / α * ∫ y, f₁ y := by ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [measure_strongMaximal_f1_inter_exterior (by omega) hrε hε hAε hRε hf₁_int hf₁_out hf₁_bd
    (mul_pos hα hlam), ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    weakLPhiWeight_def]
  ring

private lemma tendsto_exterior_strongMaximal_dim_one
    {f₁ : (Fin 1 → ℝ) → ℝ} {rε ε Aε Rε : ℝ} (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε)
    (hRε : Rε = (2 * rε) ^ 2 * Aε / ε + rε) (hf₁_int : Integrable f₁ volume)
    (hf₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (-rε) rε), f₁ y = 0)
    (hf₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ 1 ≤ f₁ y ∧ f₁ y ≤ Aε) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun lam : ℝ ↦ weakLPhiWeight 1 lam *
      (volume ({x | ∀ k, Rε < |x k|} ∩
        {x | ENNReal.ofReal (α * lam) < strongMaximal f₁ x})).toReal)
      (𝓝[>] 0) (𝓝 ((1 : ℝ) / α * ∫ y, f₁ y)) := by
  have hRε_pos : 0 < Rε := by rw [hRε]; positivity
  have hf₁_out' : ∀ y ∉ cubeBox 1 rε, f₁ y = 0 := fun y hy ↦
    hf₁_out y (by simpa only [cubeBox_def] using hy)
  have hf₁_bd' : ∀ y ∈ cubeBox 1 rε, ε / (2 * rε) ^ 1 ≤ f₁ y ∧ f₁ y ≤ Aε := fun y hy ↦
    hf₁_bd y (by simpa only [cubeBox_def] using hy)
  have hI_pos := integral_f1_pos hrε hε hf₁_int hf₁_out' hf₁_bd'
  have hlim := (tendsto_weakWeight_dim_one_mul_hyperbolic (R := Rε) (r := rε) (M := ∫ y, f₁ y)
    (α := α) hRε_pos (zero_lt_one.trans hrε) hI_pos hα).const_mul 2
  have hval : (2 : ℝ) * ((∫ y, f₁ y) / (2 * α)) = (1 : ℝ) / α * ∫ y, f₁ y := by ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [measure_strongMaximal_f1_inter_exterior le_rfl hrε hε hAε hRε hf₁_int hf₁_out hf₁_bd
    (mul_pos hα hlam), ENNReal.toReal_mul, pow_one, ENNReal.toReal_ofNat, weakLPhiWeight_dim_one]
  simp only [pow_zero]; ring

private lemma tendsto_exterior_centeredStrongMaximal {n : ℕ} (hn : 2 ≤ n)
    {f₁ : (Fin n → ℝ) → ℝ} {rε ε Aε Rε : ℝ} (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε)
    (hRε : Rε = (2 * rε) ^ (n + 1) * Aε / ε + rε) (hf₁_int : Integrable f₁ volume)
    (hf₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), f₁ y = 0)
    (hf₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun lam : ℝ ↦ weakLPhiWeight n lam *
      (volume ({x | ∀ k, Rε < |x k|} ∩
        {x | ENNReal.ofReal (α * lam) < centeredStrongMaximal f₁ x})).toReal)
      (𝓝[>] 0) (𝓝 (((1 : ℝ) / ((n - 1).factorial : ℝ)) / α * ∫ y, f₁ y)) := by
  have hRε_pos : 0 < Rε := by rw [hRε]; positivity
  have hf₁_out' : ∀ y ∉ cubeBox n rε, f₁ y = 0 := fun y hy ↦
    hf₁_out y (by simpa only [cubeBox_def] using hy)
  have hf₁_bd' : ∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε := fun y hy ↦
    hf₁_bd y (by simpa only [cubeBox_def] using hy)
  have hI_pos := integral_f1_pos hrε hε hf₁_int hf₁_out' hf₁_bd'
  have h2α : 0 < 2 ^ n * α := by positivity
  have hlim := (tendsto_weakWeight_mul_hyperbolic_dim_ge_two hn (R := Rε) (r := rε)
    (M := ∫ y, f₁ y) (α := 2 ^ n * α) hRε_pos (zero_lt_one.trans hrε) hI_pos h2α).const_mul
    ((2 : ℝ) ^ n)
  have hval : (2 : ℝ) ^ n * ((∫ y, f₁ y) / (2 ^ n * α * ((n - 1).factorial : ℝ))) =
      ((1 : ℝ) / ((n - 1).factorial : ℝ)) / α * ∫ y, f₁ y := by
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2ne]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [measure_centeredStrongMaximal_f1_inter_exterior (by omega) hrε hε hAε hRε hf₁_int hf₁_out
    hf₁_bd (mul_pos hα hlam), ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    weakLPhiWeight_def, show (2 : ℝ) ^ n * (α * lam) = 2 ^ n * α * lam by ring]
  ring

private lemma tendsto_exterior_centeredStrongMaximal_dim_one
    {f₁ : (Fin 1 → ℝ) → ℝ} {rε ε Aε Rε : ℝ} (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε)
    (hRε : Rε = (2 * rε) ^ 2 * Aε / ε + rε) (hf₁_int : Integrable f₁ volume)
    (hf₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (-rε) rε), f₁ y = 0)
    (hf₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ 1 ≤ f₁ y ∧ f₁ y ≤ Aε) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun lam : ℝ ↦ weakLPhiWeight 1 lam *
      (volume ({x | ∀ k, Rε < |x k|} ∩
        {x | ENNReal.ofReal (α * lam) < centeredStrongMaximal f₁ x})).toReal)
      (𝓝[>] 0) (𝓝 (((1 : ℝ) / 2) / α * ∫ y, f₁ y)) := by
  have hRε_pos : 0 < Rε := by rw [hRε]; positivity
  have hf₁_out' : ∀ y ∉ cubeBox 1 rε, f₁ y = 0 := fun y hy ↦
    hf₁_out y (by simpa only [cubeBox_def] using hy)
  have hf₁_bd' : ∀ y ∈ cubeBox 1 rε, ε / (2 * rε) ^ 1 ≤ f₁ y ∧ f₁ y ≤ Aε := fun y hy ↦
    hf₁_bd y (by simpa only [cubeBox_def] using hy)
  have hI_pos := integral_f1_pos hrε hε hf₁_int hf₁_out' hf₁_bd'
  have h2α : 0 < 2 * α := by positivity
  have hlim := (tendsto_weakWeight_dim_one_mul_hyperbolic (R := Rε) (r := rε) (M := ∫ y, f₁ y)
    (α := 2 * α) hRε_pos (zero_lt_one.trans hrε) hI_pos h2α).const_mul 2
  have hval : (2 : ℝ) * ((∫ y, f₁ y) / (2 * (2 * α))) = ((1 : ℝ) / 2) / α * ∫ y, f₁ y := by ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [measure_centeredStrongMaximal_f1_inter_exterior le_rfl hrε hε hAε hRε hf₁_int hf₁_out hf₁_bd
    (mul_pos hα hlam), ENNReal.toReal_mul, pow_one, ENNReal.toReal_ofNat, weakLPhiWeight_dim_one,
    show (2 : ℝ) ^ 1 * (α * lam) = 2 * α * lam by ring]
  simp only [pow_zero]; ring

/-! ### 1. Theorem 1.1: Uncentered Strong Maximal Operator -/

/-- Membership half of **Theorem 1.1**: for every `1 ≤ n` and
`f ∈ L_{\Phi_n}(ℝ^n)`, `strongMaximal f ∈ L_{\Phi_n}^{1,\infty}(ℝ^n)`. -/
theorem theorem1_memWeakLPhi {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) :
    MemWeakLPhi (strongMaximal f) :=
  strongMaximal_memWeakLPhi hn hf

/-- **Theorem 1.1(i)** (repaired for `2 ≤ n`): for `f ∈ L_{\Phi_n}(ℝ^n)` and `2 ≤ n`,
`lim_{λ → 0+} (λ / (1 + (log^+(1/λ))^{n-1})) |{M_n(f) > λ}| = (2^n / (n-1)!) ‖f‖_{L¹}`. -/
theorem theorem1_part_i {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
        (volume {x | ENNReal.ofReal lam < strongMaximal f x}).toReal)
      (𝓝[>] 0) (𝓝 (((2 : ℝ) ^ n / ((n - 1).factorial : ℝ)) * ∫ x, |f x|)) := by
  obtain ⟨C, hC, hbound⟩ := strongMaximal_weak_lPhi_bound (by omega : 1 ≤ n)
  exact tendsto_weakWeight_levelSet_general (by omega) hC hbound
    (fun g hg ↦ funext fun x ↦
      (congr_fun (strongMaximal_congr_ae (f := g) (g := (0 : (Fin n → ℝ) → ℝ))
        (hg.mono fun y hy ↦ by simp [hy])) x).trans (strongMaximal_zero x))
    (fun hf₁ hf₃ hf₄ hfm hf₃m hlow ↦ strongMaximal_levelSet_sdiff_subset hf₁ hf₃ hf₄ hfm hf₃m hlow)
    (fun hf₁ hf₂ hf₃ hf₁m hf₂m hup ↦ strongMaximal_levelSet_subset_union hf₁ hf₂ hf₃ hf₁m hf₂m hup)
    (by positivity)
    (fun hrε hε hAε hRε hi ho hb _ hα ↦
      tendsto_exterior_strongMaximal hn hrε hε hAε hRε hi ho hb hα)
    (fun hrε hε hAε hRε ho hb ht ↦
      measure_strongMaximal_f1_sdiff_exterior_le hrε hε hAε hRε ho hb ht)
    hf

/-- Exact **Theorem 1.1(i)** limit in dimension `n = 1`: with `Φ_1(t) = 2t`, the limiting weak-type
ratio equals `‖f‖_{L¹}` rather than `2 ‖f‖_{L¹}`. -/
theorem theorem1_part_i_dim_one {f : (Fin 1 → ℝ) → ℝ} (hf : MemLPhi 1 f) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (1 - 1))) *
        (volume {x | ENNReal.ofReal lam < strongMaximal f x}).toReal)
      (𝓝[>] 0) (𝓝 (∫ x, |f x|)) := by
  obtain ⟨C, hC, hbound⟩ := strongMaximal_weak_lPhi_bound (n := 1) le_rfl
  simpa only [one_mul] using tendsto_weakWeight_levelSet_general (n := 1) le_rfl hC hbound
    (fun g hg ↦ funext fun x ↦
      (congr_fun (strongMaximal_congr_ae (f := g) (g := (0 : (Fin 1 → ℝ) → ℝ))
        (hg.mono fun y hy ↦ by simp [hy])) x).trans (strongMaximal_zero x))
    (fun hf₁ hf₃ hf₄ hfm hf₃m hlow ↦ strongMaximal_levelSet_sdiff_subset hf₁ hf₃ hf₄ hfm hf₃m hlow)
    (fun hf₁ hf₂ hf₃ hf₁m hf₂m hup ↦ strongMaximal_levelSet_subset_union hf₁ hf₂ hf₃ hf₁m hf₂m hup)
    zero_le_one
    (fun hrε hε hAε hRε hi ho hb _ hα ↦
      tendsto_exterior_strongMaximal_dim_one hrε hε hAε hRε hi ho hb hα)
    (fun hrε hε hAε hRε ho hb ht ↦
      measure_strongMaximal_f1_sdiff_exterior_le hrε hε hAε hRε ho hb ht)
    hf

/-- Counterexample refuting the unguarded `n = 1` literal statement of **Theorem 1.1(i)**
(`QWX-210408-2.tex`:140): on `1_{[-1, 1]} ∈ L_{Φ_1}(ℝ)`, the limit is `2`, not `4`. -/
theorem theorem1_part_i_dim_one_counterexample :
    ∃ f : (Fin 1 → ℝ) → ℝ, MemLPhi 1 f ∧ 0 < ∫ x, |f x| ∧
      ¬ Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (1 - 1))) *
          (volume {x | ENNReal.ofReal lam < strongMaximal f x}).toReal)
        (𝓝[>] 0) (𝓝 (((2 : ℝ) ^ 1 / ((1 - 1).factorial : ℝ)) * ∫ x, |f x|)) := by
  let f : (Fin 1 → ℝ) → ℝ := (cubeBox 1 1).indicator 1
  have hf : MemLPhi 1 f := by
    dsimp [f]; rw [cubeBox_def]; exact MemLPhi.indicator_box _ _ 1
  have hint : ∫ x, |f x| = 2 := by
    have hcongr : (fun x ↦ |f x|) = (cubeBox 1 1).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ cubeBox 1 1 <;> simp [f, hx]
    rw [hcongr, integral_indicator (measurableSet_cubeBox 1 1), setIntegral_const, Measure.real_def,
      volume_cubeBox 1 zero_le_one, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    norm_num
  refine ⟨f, hf, by linarith, fun hbad ↦ ?_⟩
  have huniq := tendsto_nhds_unique (theorem1_part_i_dim_one hf) hbad
  rw [hint] at huniq; norm_num at huniq

/-- **Theorem 1.1(ii)**: for every `1 ≤ n` and `f ∈ L_{\Phi_n}(ℝ^n)`, the weighted
weak-type level measure vanishes as `λ → ∞`. -/
theorem theorem1_part_ii {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
        (volume {x | ENNReal.ofReal lam < strongMaximal f x}).toReal)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨C, hC, hbound⟩ := strongMaximal_weak_lPhi_bound hn
  let t : ℝ := min (1 / 4) (η / (16 * (C + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hη (by positivity))
  have ht_le : t ≤ 1 / 4 := min_le_left _ _
  have ht_η : 4 * C * t < η := by
    have h1 : t ≤ η / (16 * (C + 1)) := min_le_right _ _
    have hC1 : C + 1 ≠ 0 := by linarith
    calc 4 * C * t ≤ 4 * C * (η / (16 * (C + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (C / (C + 1)) * (η / 4) := by field_simp [hC1]; ring
      _ < 1 * η := mul_lt_mul'
          ((div_lt_one (by positivity)).mpr (lt_add_one C)).le (by linarith) (by positivity)
          zero_lt_one
      _ = η := one_mul η
  let ε : ℝ := t ^ 2
  have hε_pos : 0 < ε := sq_pos_of_pos ht_pos
  have hε_le : ε ≤ 1 / 4 := by nlinarith [ht_le, ht_pos]
  have hsqrt_ε : Real.sqrt ε = t := Real.sqrt_sq ht_pos.le
  have h2t_lt : 2 * Real.sqrt ε < 1 := by rw [hsqrt_ε]; linarith [ht_le]
  obtain ⟨rε, _, Aε, f₁, f₂, f₃, _, hAε, _, hf₁_out, hf₁_bd, hf₁_nn, hf₂_nn, hf₃_nn,
    _, _, hsand, hf₁_mem, hf₂_mem, hf₃_mem, _, hel₂, hel₃, _, _, _, _⟩ :=
    exists_continuous_cube_approx hn hf hε_pos hε_le
  have hl₂ : lPhiNorm n f₂ ≤ ε := by
    rwa [elPhiNorm_eq_ofReal_lPhiNorm hf₂_mem, ENNReal.ofReal_le_ofReal_iff hε_pos.le] at hel₂
  have hl₃ : lPhiNorm n f₃ ≤ ε := by
    rwa [elPhiNorm_eq_ofReal_lPhiNorm hf₃_mem, ENNReal.ofReal_le_ofReal_iff hε_pos.le] at hel₃
  have hfin₂ : eWeakLPhiNorm (strongMaximal f₂) < ∞ :=
    (hbound f₂ hf₂_mem).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₂_mem.elPhiNorm_lt_top)
  have hfin₃ : eWeakLPhiNorm (strongMaximal f₃) < ∞ :=
    (hbound f₃ hf₃_mem).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₃_mem.elPhiNorm_lt_top)
  have hweak₂ : weakLPhiNorm (strongMaximal f₂) ≤ C * ε := by
    refine weakLPhiNorm_le_of_bound (by positivity) ?_
    rw [ENNReal.ofReal_mul hC.le]
    refine (hbound f₂ hf₂_mem).trans (mul_le_mul_right ?_ _)
    rw [elPhiNorm_eq_ofReal_lPhiNorm hf₂_mem]; exact ENNReal.ofReal_le_ofReal hl₂
  have hweak₃ : weakLPhiNorm (strongMaximal f₃) ≤ C * ε := by
    refine weakLPhiNorm_le_of_bound (by positivity) ?_
    rw [ENNReal.ofReal_mul hC.le]
    refine (hbound f₃ hf₃_mem).trans (mul_le_mul_right ?_ _)
    rw [elPhiNorm_eq_ofReal_lPhiNorm hf₃_mem]; exact ENNReal.ofReal_le_ofReal hl₃
  let Λ₀ : ℝ := max (Aε / (1 - 2 * t)) (1 / t) + 1
  filter_upwards [eventually_ge_atTop Λ₀] with lam hlam
  have hlam_gt1 : Aε / (1 - 2 * t) < lam := by
    linarith [le_max_left (Aε / (1 - 2 * t)) (1 / t)]
  have hlam_gt2 : 1 / t < lam := by
    linarith [le_max_right (Aε / (1 - 2 * t)) (1 / t)]
  have hlam_pos : 0 < lam := (by positivity : 0 < 1 / t).trans hlam_gt2
  have h1_sub : 0 < 1 - 2 * t := by linarith [ht_le]
  have hlam₁ : Aε < (1 - 2 * Real.sqrt ε) * lam := by
    rw [hsqrt_ε]; exact (div_lt_iff₀' h1_sub).mp hlam_gt1
  have hlam₂ : 1 < Real.sqrt ε * lam := by
    rw [hsqrt_ε]; exact (div_lt_iff₀' ht_pos).mp hlam_gt2
  have hf₁_le : ∀ y, ‖f₁ y‖ₑ ≤ ENNReal.ofReal Aε := fun y ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf₁_nn y)]
    by_cases hy : y ∈ Set.univ.pi fun _ : Fin n ↦ Set.Icc (-rε) rε
    · exact ENNReal.ofReal_le_ofReal (hf₁_bd y hy).2
    · rw [hf₁_out y hy, ENNReal.ofReal_zero]; exact bot_le
  have he₁ : {x | ENNReal.ofReal ((1 - 2 * Real.sqrt ε) * lam) < strongMaximal f₁ x} = ∅ := by
    ext x; simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_lt]
    exact (strongMaximal_le_of_forall_le hf₁_le x).trans (ENNReal.ofReal_le_ofReal hlam₁.le)
  have hunion := strongMaximal_levelSet_subset_union hf₁_nn hf₂_nn hf₃_nn
    hf₁_mem.aestronglyMeasurable hf₂_mem.aestronglyMeasurable
    (fun y ↦ (hsand y).2.1) hlam_pos h2t_lt
  rw [he₁, Set.empty_union] at hunion
  have hfin_e₂ : volume {x | ENNReal.ofReal (Real.sqrt ε * lam) < strongMaximal f₂ x} ≠ ∞ :=
    measure_levelSet_ne_top_of_bound hfin₂ (by positivity)
  have hfin_e₃ : volume {x | ENNReal.ofReal (Real.sqrt ε * lam) < strongMaximal f₃ x} ≠ ∞ :=
    measure_levelSet_ne_top_of_bound hfin₃ (by positivity)
  have hvol_le : (volume {x | ENNReal.ofReal lam < strongMaximal f x}).toReal ≤
      (volume {x | ENNReal.ofReal (Real.sqrt ε * lam) < strongMaximal f₂ x}).toReal +
        (volume {x | ENNReal.ofReal (Real.sqrt ε * lam) < strongMaximal f₃ x}).toReal := by
    have h1 := (measure_mono hunion).trans (measure_union_le (μ := volume) _ _)
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_e₂, hfin_e₃⟩) h1
    rwa [ENNReal.toReal_add hfin_e₂ hfin_e₃] at hto
  have hw_tlam : Real.sqrt ε * lam / 2 ≤ weakLPhiWeight n (Real.sqrt ε * lam) := by
    have hlog : Real.log (1 / (Real.sqrt ε * lam)) ≤ 0 := by
      rw [one_div, Real.log_inv]; exact neg_nonpos.mpr (Real.log_nonneg hlam₂.le)
    rw [weakLPhiWeight_def, max_eq_right hlog]
    have hpow1 : (0 : ℝ) ^ (n - 1) ≤ 1 := by
      rcases eq_or_lt_of_le hn with rfl | hn2
      · simp
      · rw [zero_pow (by omega)]; exact zero_le_one
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have herr_bd (g : (Fin n → ℝ) → ℝ) (hfin_g : eWeakLPhiNorm (strongMaximal g) < ∞)
      (hw_g : weakLPhiNorm (strongMaximal g) ≤ C * ε) :
      weakLPhiWeight n lam *
          (volume {x | ENNReal.ofReal (Real.sqrt ε * lam) < strongMaximal g x}).toReal ≤
        2 * C * t := by
    have hmul :=
      mul_measure_toReal_le_weakLPhiNorm hfin_g (by positivity : 0 < Real.sqrt ε * lam)
    have hmul' : (Real.sqrt ε * lam / 2) *
        (volume {x | ENNReal.ofReal (Real.sqrt ε * lam) < strongMaximal g x}).toReal ≤ C * ε := by
      calc (Real.sqrt ε * lam / 2) * _ ≤ weakLPhiWeight n (Real.sqrt ε * lam) * _ :=
            mul_le_mul_of_nonneg_right hw_tlam ENNReal.toReal_nonneg
        _ ≤ weakLPhiNorm (strongMaximal g) := by simpa only [eNorm_eq_self] using hmul
        _ ≤ C * ε := hw_g
    calc weakLPhiWeight n lam *
          (volume {x | ENNReal.ofReal (Real.sqrt ε * lam) < strongMaximal g x}).toReal
        ≤ lam * (volume {x | ENNReal.ofReal (Real.sqrt ε * lam) < strongMaximal g x}).toReal :=
          mul_le_mul_of_nonneg_right (weakLPhiWeight_le_self n hlam_pos.le) ENNReal.toReal_nonneg
      _ = (2 / Real.sqrt ε) * ((Real.sqrt ε * lam / 2) *
            (volume {x | ENNReal.ofReal (Real.sqrt ε * lam) < strongMaximal g x}).toReal) := by
          rw [hsqrt_ε]; field_simp [ht_pos.ne']
      _ ≤ (2 / Real.sqrt ε) * (C * ε) := mul_le_mul_of_nonneg_left hmul' (by positivity)
      _ = 2 * C * t := by rw [hsqrt_ε]; dsimp [ε]; field_simp [ht_pos.ne']
  have hw_nn : 0 ≤ weakLPhiWeight n lam := (weakLPhiWeight_pos hlam_pos).le
  have hprod_nn : 0 ≤ weakLPhiWeight n lam *
      (volume {x | ENNReal.ofReal lam < strongMaximal f x}).toReal :=
    mul_nonneg hw_nn ENNReal.toReal_nonneg
  have hfin_bound : weakLPhiWeight n lam *
      (volume {x | ENNReal.ofReal lam < strongMaximal f x}).toReal < η := by
    have hmul_vol := mul_le_mul_of_nonneg_left hvol_le hw_nn
    have hb2 := herr_bd f₂ hfin₂ hweak₂
    have hb3 := herr_bd f₃ hfin₃ hweak₃
    linarith [ht_η]
  rw [← weakLPhiWeight_def n lam, Real.dist_eq, sub_zero, abs_of_nonneg hprod_nn]
  exact hfin_bound

/-! ### 2. Theorem 1.2: Centered Strong Maximal Operator -/

/-- Membership half of **Theorem 1.2**: for every `1 ≤ n` and
`f ∈ L_{\Phi_n}(ℝ^n)`, `centeredStrongMaximal f ∈ L_{\Phi_n}^{1,\infty}(ℝ^n)`. -/
theorem theorem2_memWeakLPhi {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) :
    MemWeakLPhi (centeredStrongMaximal f) :=
  centeredStrongMaximal_memWeakLPhi hn hf

/-- **Theorem 1.2(i)** (repaired for `2 ≤ n`): for `f ∈ L_{\Phi_n}(ℝ^n)` and `2 ≤ n`,
`lim_{λ → 0+} (λ / (1 + (log^+(1/λ))^{n-1})) |{M_n^c(f) > λ}| = (1 / (n-1)!) ‖f‖_{L¹}`. -/
theorem theorem2_part_i {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
        (volume {x | ENNReal.ofReal lam < centeredStrongMaximal f x}).toReal)
      (𝓝[>] 0) (𝓝 (((1 : ℝ) / ((n - 1).factorial : ℝ)) * ∫ x, |f x|)) := by
  obtain ⟨C, hC, hbound⟩ := centeredStrongMaximal_weak_lPhi_bound (by omega : 1 ≤ n)
  exact tendsto_weakWeight_levelSet_general (by omega) hC hbound
    (fun g hg ↦ funext fun x ↦
      (congr_fun (centeredStrongMaximal_congr_ae (f := g) (g := (0 : (Fin n → ℝ) → ℝ))
        (hg.mono fun y hy ↦ by simp [hy])) x).trans (centeredStrongMaximal_zero x))
    (fun hf₁ hf₃ hf₄ hfm hf₃m hlow ↦
      centeredStrongMaximal_levelSet_sdiff_subset hf₁ hf₃ hf₄ hfm hf₃m hlow)
    (fun hf₁ hf₂ hf₃ hf₁m hf₂m hup ↦
      centeredStrongMaximal_levelSet_subset_union hf₁ hf₂ hf₃ hf₁m hf₂m hup)
    (by positivity)
    (fun hrε hε hAε hRε hi ho hb _ hα ↦
      tendsto_exterior_centeredStrongMaximal hn hrε hε hAε hRε hi ho hb hα)
    (fun hrε hε hAε hRε ho hb ht ↦
      measure_centeredStrongMaximal_f1_sdiff_exterior_le hrε hε hAε hRε ho hb ht)
    hf

/-- Exact **Theorem 1.2(i)** limit in dimension `n = 1`: with `Φ_1(t) = 2t`, the limiting weak-type
ratio equals `(1 / 2) ‖f‖_{L¹}` rather than `‖f‖_{L¹}`. -/
theorem theorem2_part_i_dim_one {f : (Fin 1 → ℝ) → ℝ} (hf : MemLPhi 1 f) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (1 - 1))) *
        (volume {x | ENNReal.ofReal lam < centeredStrongMaximal f x}).toReal)
      (𝓝[>] 0) (𝓝 (((1 : ℝ) / 2) * ∫ x, |f x|)) := by
  obtain ⟨C, hC, hbound⟩ := centeredStrongMaximal_weak_lPhi_bound (n := 1) le_rfl
  exact tendsto_weakWeight_levelSet_general (n := 1) le_rfl hC hbound
    (fun g hg ↦ funext fun x ↦
      (congr_fun (centeredStrongMaximal_congr_ae (f := g) (g := (0 : (Fin 1 → ℝ) → ℝ))
        (hg.mono fun y hy ↦ by simp [hy])) x).trans (centeredStrongMaximal_zero x))
    (fun hf₁ hf₃ hf₄ hfm hf₃m hlow ↦
      centeredStrongMaximal_levelSet_sdiff_subset hf₁ hf₃ hf₄ hfm hf₃m hlow)
    (fun hf₁ hf₂ hf₃ hf₁m hf₂m hup ↦
      centeredStrongMaximal_levelSet_subset_union hf₁ hf₂ hf₃ hf₁m hf₂m hup)
    (by norm_num)
    (fun hrε hε hAε hRε hi ho hb _ hα ↦
      tendsto_exterior_centeredStrongMaximal_dim_one hrε hε hAε hRε hi ho hb hα)
    (fun hrε hε hAε hRε ho hb ht ↦
      measure_centeredStrongMaximal_f1_sdiff_exterior_le hrε hε hAε hRε ho hb ht)
    hf

/-- Counterexample refuting the unguarded `n = 1` literal statement of **Theorem 1.2(i)**
(`QWX-210408-2.tex`:151): on `1_{[-1, 1]} ∈ L_{Φ_1}(ℝ)`, the limit is `1`, not `2`. -/
theorem theorem2_part_i_dim_one_counterexample :
    ∃ f : (Fin 1 → ℝ) → ℝ, MemLPhi 1 f ∧ 0 < ∫ x, |f x| ∧
      ¬ Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (1 - 1))) *
          (volume {x | ENNReal.ofReal lam < centeredStrongMaximal f x}).toReal)
        (𝓝[>] 0) (𝓝 (((1 : ℝ) / ((1 - 1).factorial : ℝ)) * ∫ x, |f x|)) := by
  let f : (Fin 1 → ℝ) → ℝ := (cubeBox 1 1).indicator 1
  have hf : MemLPhi 1 f := by
    dsimp [f]; rw [cubeBox_def]; exact MemLPhi.indicator_box _ _ 1
  have hint : ∫ x, |f x| = 2 := by
    have hcongr : (fun x ↦ |f x|) = (cubeBox 1 1).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ cubeBox 1 1 <;> simp [f, hx]
    rw [hcongr, integral_indicator (measurableSet_cubeBox 1 1), setIntegral_const, Measure.real_def,
      volume_cubeBox 1 zero_le_one, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    norm_num
  refine ⟨f, hf, by linarith, fun hbad ↦ ?_⟩
  have huniq := tendsto_nhds_unique (theorem2_part_i_dim_one hf) hbad
  rw [hint] at huniq; norm_num at huniq

/-- **Theorem 1.2(ii)**: for every `1 ≤ n` and `f ∈ L_{\Phi_n}(ℝ^n)`, the
centered weak-type level measure vanishes as `λ → ∞`. -/
theorem theorem2_part_ii {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
        (volume {x | ENNReal.ofReal lam < centeredStrongMaximal f x}).toReal)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (theorem1_part_ii hn hf) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam (hlam : 0 < lam)
    rw [← weakLPhiWeight_def n lam]
    exact mul_nonneg (weakLPhiWeight_pos hlam).le ENNReal.toReal_nonneg
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam (hlam : 0 < lam)
    have hle : volume {x | ENNReal.ofReal lam < centeredStrongMaximal f x} ≤
        volume {x | ENNReal.ofReal lam < strongMaximal f x} :=
      measure_mono fun x hx ↦ hx.trans_le (centeredStrongMaximal_le_strongMaximal f x)
    have hfin : volume {x | ENNReal.ofReal lam < strongMaximal f x} ≠ ∞ :=
      measure_levelSet_ne_top_of_bound (strongMaximal_memWeakLPhi hn hf).eWeakLPhiNorm_lt_top hlam
    rw [← weakLPhiWeight_def n lam]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin hle) (weakLPhiWeight_pos hlam).le

end Papers.arxiv_2104_03497
