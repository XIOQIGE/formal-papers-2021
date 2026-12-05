module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efe A. Ok, Nik Weaver, "Lipschitz Bernoulli
   utility functions", arXiv:2104.11205, https://arxiv.org/abs/2104.11205, DOI:
   https://doi.org/10.1287/moor.2022.1270. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11205.Preorders
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
import TauCeti.Analysis.Normed.Module.Dual.KreinSmulian
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sections 3.3–3.4: Classical Expected Utility and Expected Multi-Utility Theorems

Formalizes Sections 3.3–3.4 of Ok & Weaver, *Lipschitz Bernoulli utility functions*
(`arXiv:2104.11205`, lines 581–656):

1. **Grandmont's Expected Utility Theorem** (`grandmont_expected_utility`): on a separable Borel
   metric space $X$, a total preorder $\succsim$ on $\Delta(X)$ admits a continuous and bounded
   Bernoulli utility function if and only if $\succsim$ is weakly continuous and affine.
2. **Dubra–Maccheroni–Ok Expected Multi-Utility Theorem** (`dmo_expected_multi_utility`): on a
   compact Borel metric space $X$, a preorder $\succsim$ on $\Delta(X)$ admits a continuous
   Bernoulli multi-utility if and only if $\succsim$ is weakly continuous and affine.
   Proved via weak-star embedding into `WeakDual ℝ C(X, ℝ)`, signed Riesz–Markov representation,
   Jordan decomposition with affinity cancellation, and the Krein–Šmulian theorem.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction

namespace Papers.arxiv_2104_11205

/-! ### 1. Mixture Continuity and Algebraic Identities -/

section MixHelpers

theorem continuous_probMix {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] :
    Continuous (fun z : ProbabilityMeasure X × ProbabilityMeasure X × unitInterval ↦
      probMix z.1 z.2.1 z.2.2.2.1 z.2.2.2.2) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  have heq : (fun z : ProbabilityMeasure X × ProbabilityMeasure X × unitInterval ↦
      ∫ x, f x ∂(probMix z.1 z.2.1 z.2.2.2.1 z.2.2.2.2 : Measure X)) =
      fun z ↦ (1 - (z.2.2 : ℝ)) * ∫ x, f x ∂(z.1 : Measure X) +
        (z.2.2 : ℝ) * ∫ x, f x ∂(z.2.1 : Measure X) := by
    ext ⟨p, q, t⟩
    exact integral_probMix p q t.2.1 t.2.2 (f.integrable _) (f.integrable _)
  rw [heq]
  have hI₁ : Continuous fun z : ProbabilityMeasure X × ProbabilityMeasure X × unitInterval ↦
      ∫ x, f x ∂(z.1 : Measure X) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp continuous_fst
  have hI₂ : Continuous fun z : ProbabilityMeasure X × ProbabilityMeasure X × unitInterval ↦
      ∫ x, f x ∂(z.2.1 : Measure X) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
      (continuous_fst.comp continuous_snd)
  have ht : Continuous fun z : ProbabilityMeasure X × ProbabilityMeasure X × unitInterval ↦
      (z.2.2 : ℝ) := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  fun_prop

theorem continuous_probMix_right {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (p q : ProbabilityMeasure X) :
    Continuous (fun t : unitInterval ↦ probMix p q t.2.1 t.2.2) :=
  continuous_probMix.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

theorem continuous_probMix_arg {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (p : ProbabilityMeasure X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Continuous (fun q : ProbabilityMeasure X ↦ probMix p q ht0 ht1) :=
  continuous_probMix.comp
    (continuous_const.prodMk (continuous_id.prodMk (continuous_const (y := (⟨t, ht0, ht1⟩ :
      unitInterval)))))

theorem probMix_seg_mix {X : Type*} [MeasurableSpace X] (p₀ p₁ : ProbabilityMeasure X)
    {a b t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    probMix (probMix p₀ p₁ ha0 ha1) (probMix p₀ p₁ hb0 hb1) ht0 ht1 =
      probMix p₀ p₁
        (add_nonneg (mul_nonneg (sub_nonneg.2 ht1) ha0) (mul_nonneg ht0 hb0))
        (by nlinarith) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [toMeasure_probMix, smul_add, smul_smul, ← ENNReal.ofReal_mul (sub_nonneg.2 ht1),
    ← ENNReal.ofReal_mul ht0]
  have h1 : (1 - t) * (1 - a) + t * (1 - b) = 1 - ((1 - t) * a + t * b) := by ring
  rw [add_add_add_comm, ← add_smul, ← add_smul,
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ha1))
      (mul_nonneg ht0 (sub_nonneg.2 hb1)),
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 ht1) ha0) (mul_nonneg ht0 hb0), h1]

theorem probMix_left_probMix_right {X : Type*} [MeasurableSpace X]
    (c z₁ z₂ : ProbabilityMeasure X) {d t : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    probMix c (probMix z₁ z₂ ht0 ht1) hd0 hd1 =
      probMix (probMix c z₁ hd0 hd1) (probMix c z₂ hd0 hd1) ht0 ht1 := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [toMeasure_probMix, smul_add, smul_smul, ← ENNReal.ofReal_mul hd0,
    ← ENNReal.ofReal_mul (sub_nonneg.2 ht1), ← ENNReal.ofReal_mul ht0]
  have hc : (1 - t) * (1 - d) + t * (1 - d) = 1 - d := by ring
  have hz₁ : (1 - t) * d = d * (1 - t) := by ring
  have hz₂ : t * d = d * t := by ring
  rw [add_add_add_comm, ← add_smul,
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hd1))
      (mul_nonneg ht0 (sub_nonneg.2 hd1)), hc, hz₁, hz₂]

end MixHelpers

/-! ### 2. Grandmont's Expected Utility Theorem (§3.3) -/

section Grandmont

private theorem strictPart_trans_left {α : Type*} {r : α → α → Prop}
    (hpre : IsPreorderOn Set.univ r) {a b c : α} (hab : r a b) (hbc : StrictPart r b c) :
    StrictPart r a c := by
  rw [strictPart_apply] at hbc ⊢
  exact ⟨hpre.trans (mem_univ a) (mem_univ b) (mem_univ c) hab hbc.1,
    fun hca ↦ hbc.2 (hpre.trans (mem_univ c) (mem_univ a) (mem_univ b) hca hab)⟩

private theorem strictPart_trans_right {α : Type*} {r : α → α → Prop}
    (hpre : IsPreorderOn Set.univ r) {a b c : α} (hab : StrictPart r a b) (hbc : r b c) :
    StrictPart r a c := by
  rw [strictPart_apply] at hab ⊢
  exact ⟨hpre.trans (mem_univ a) (mem_univ b) (mem_univ c) hab.1 hbc,
    fun hca ↦ hab.2 (hpre.trans (mem_univ b) (mem_univ c) (mem_univ a) hbc hca)⟩

private theorem strictPart_probMix_right {X : Type*} [MeasurableSpace X]
    {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop}
    (hpre : IsPreorderOn Set.univ r) (haff : IsAffineOn Set.univ r)
    {p a b : ProbabilityMeasure X} (ha : StrictPart r p a) (hb : StrictPart r p b)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : StrictPart r p (probMix a b ht0 ht1) := by
  rcases eq_or_lt_of_le ht0 with rfl | _
  · simpa using ha
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · simpa using hb
  have h1 : r p (probMix p b ht0 ht1) := by
    have hb_r : r p b := ((strictPart_apply r p b).1 hb).1
    have h := basiclemma_left hpre haff.isWeaklyAffineOn (mem_univ p) (mem_univ b) (mem_univ p)
      ht0 ht1 hb_r
    simpa using h
  have h2 : StrictPart r (probMix p b ht0 ht1) (probMix a b ht0 ht1) :=
    ((isAffineOn_iff Set.univ (StrictPart r)).1 haff.strictPart
      (mem_univ p) (mem_univ a) (mem_univ b) ht0 ht_lt).1 ha
  exact strictPart_trans_left hpre h1 h2

private theorem strictPart_probMix_left {X : Type*} [MeasurableSpace X]
    {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop}
    (hpre : IsPreorderOn Set.univ r) (haff : IsAffineOn Set.univ r)
    {a b q : ProbabilityMeasure X} (ha : StrictPart r a q) (hb : StrictPart r b q)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : StrictPart r (probMix a b ht0 ht1) q := by
  rcases eq_or_lt_of_le ht0 with rfl | _
  · simpa using ha
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · simpa using hb
  have h1 : StrictPart r (probMix a b ht0 ht1) (probMix q b ht0 ht1) :=
    ((isAffineOn_iff Set.univ (StrictPart r)).1 haff.strictPart
      (mem_univ a) (mem_univ q) (mem_univ b) ht0 ht_lt).1 ha
  have h2 : r (probMix q b ht0 ht1) q := by
    have hb_r : r b q := ((strictPart_apply r b q).1 hb).1
    have h := basiclemma_left hpre haff.isWeaklyAffineOn (mem_univ b) (mem_univ q) (mem_univ q)
      ht0 ht1 hb_r
    simpa using h
  exact strictPart_trans_right hpre h1 h2

private theorem inv_nat_add_one_nonneg (n : ℕ) : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ :=
  inv_nonneg.2 (add_nonneg (Nat.cast_nonneg n) zero_le_one)

private theorem inv_nat_add_one_le_one (n : ℕ) : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))

private theorem tendsto_probMix_inv_nat {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (p : ProbabilityMeasure X) (z : ℕ → ProbabilityMeasure X) :
    Tendsto (fun n : ℕ ↦ probMix p (z n) (inv_nat_add_one_nonneg n) (inv_nat_add_one_le_one n))
      atTop (𝓝 p) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hbound : ∀ n : ℕ,
      ‖∫ x, f x ∂(probMix p (z n) (inv_nat_add_one_nonneg n) (inv_nat_add_one_le_one n) :
          Measure X) - ∫ x, f x ∂(p : Measure X)‖ ≤
        (2 * ‖f‖) * ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    have hdn : (0 : ℝ) < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
    rw [integral_probMix p (z n) _ _ (f.integrable _) (f.integrable _)]
    have hdiff :
        (1 - ((n : ℝ) + 1)⁻¹) * ∫ x, f x ∂(p : Measure X) +
            ((n : ℝ) + 1)⁻¹ * ∫ x, f x ∂(z n : Measure X) - ∫ x, f x ∂(p : Measure X) =
          ((n : ℝ) + 1)⁻¹ * (∫ x, f x ∂(z n : Measure X) - ∫ x, f x ∂(p : Measure X)) := by
      ring
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hdn)]
    have hI (q : ProbabilityMeasure X) : |∫ x, f x ∂(q : Measure X)| ≤ ‖f‖ := by
      simpa [Real.norm_eq_abs, probReal_univ] using
        norm_integral_le_of_norm_le_const (μ := (q : Measure X)) (C := ‖f‖)
          (.of_forall fun x ↦ f.norm_coe_le_norm x)
    have hsub : |∫ x, f x ∂(z n : Measure X) - ∫ x, f x ∂(p : Measure X)| ≤ 2 * ‖f‖ :=
      (abs_sub _ _).trans (by linarith [hI (z n), hI p])
    calc ((n : ℝ) + 1)⁻¹ * |∫ x, f x ∂(z n : Measure X) - ∫ x, f x ∂(p : Measure X)|
        ≤ ((n : ℝ) + 1)⁻¹ * (2 * ‖f‖) := by gcongr
      _ = (2 * ‖f‖) * ((n : ℝ) + 1)⁻¹ := mul_comm _ _
  have hlim : Tendsto (fun n : ℕ ↦ (2 * ‖f‖) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 * ‖f‖)).mul
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim

private theorem exists_delta_strictPart_right {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop}
    (htot : IsTotalOn Set.univ r) (hcont : IsWeaklyContinuous r)
    {a b : ProbabilityMeasure X} (hab : StrictPart r a b) :
    ∃ (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1),
      ∀ z : ProbabilityMeasure X, StrictPart r a (probMix b z hδ0.le hδ1) := by
  by_contra h
  push Not at h
  have hseq : ∀ n : ℕ, ∃ z : ProbabilityMeasure X,
      r (probMix b z (inv_nat_add_one_nonneg n) (inv_nat_add_one_le_one n)) a := fun n ↦ by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ :=
      inv_pos.2 (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
    obtain ⟨z, hz⟩ := h ((n : ℝ) + 1)⁻¹ hpos (inv_nat_add_one_le_one n)
    rcases (isTotalOn_iff Set.univ r).1 htot a (mem_univ a) _ (mem_univ _) with h1 | h2
    · exact ⟨z, by_contra fun hba ↦ hz ((strictPart_apply r _ _).2 ⟨h1, hba⟩)⟩
    · exact ⟨z, h2⟩
  choose z hz using hseq
  have hlim : Tendsto (fun n : ℕ ↦
      (probMix b (z n) (inv_nat_add_one_nonneg n) (inv_nat_add_one_le_one n), a))
      atTop (𝓝 (b, a)) :=
    (tendsto_probMix_inv_nat b z).prodMk_nhds tendsto_const_nhds
  exact ((strictPart_apply r a b).1 hab).2
    ((isWeaklyContinuous_iff r).1 hcont |>.mem_of_tendsto hlim (.of_forall hz))

private theorem exists_delta_strictPart_left {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop}
    (htot : IsTotalOn Set.univ r) (hcont : IsWeaklyContinuous r)
    {a b : ProbabilityMeasure X} (hab : StrictPart r a b) :
    ∃ (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1),
      ∀ z : ProbabilityMeasure X, StrictPart r (probMix a z hδ0.le hδ1) b := by
  by_contra h
  push Not at h
  have hseq : ∀ n : ℕ, ∃ z : ProbabilityMeasure X,
      r b (probMix a z (inv_nat_add_one_nonneg n) (inv_nat_add_one_le_one n)) := fun n ↦ by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ :=
      inv_pos.2 (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
    obtain ⟨z, hz⟩ := h ((n : ℝ) + 1)⁻¹ hpos (inv_nat_add_one_le_one n)
    rcases (isTotalOn_iff Set.univ r).1 htot _ (mem_univ _) b (mem_univ b) with h1 | h2
    · exact ⟨z, by_contra fun hba ↦ hz ((strictPart_apply r _ _).2 ⟨h1, hba⟩)⟩
    · exact ⟨z, h2⟩
  choose z hz using hseq
  have hlim : Tendsto (fun n : ℕ ↦
      (b, probMix a (z n) (inv_nat_add_one_nonneg n) (inv_nat_add_one_le_one n)))
      atTop (𝓝 (b, a)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_probMix_inv_nat a z)
  exact ((strictPart_apply r a b).1 hab).2
    ((isWeaklyContinuous_iff r).1 hcont |>.mem_of_tendsto hlim (.of_forall hz))

private def segMix {X : Type*} [MeasurableSpace X] (p₀ p₁ : ProbabilityMeasure X) (t : ℝ) :
    ProbabilityMeasure X :=
  probMix p₀ p₁ (le_max_left 0 (min t 1)) (max_le zero_le_one (min_le_right t 1))

private theorem segMix_eq_probMix {X : Type*} [MeasurableSpace X] (p₀ p₁ : ProbabilityMeasure X)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : segMix p₀ p₁ t = probMix p₀ p₁ ht0 ht1 := by
  refine probMix_eq_of_params p₀ p₁ _ _ ht0 ht1 ?_
  rw [min_eq_left ht1, max_eq_right ht0]

private theorem segMix_continuous {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (p₀ p₁ : ProbabilityMeasure X) :
    Continuous (segMix p₀ p₁) := by
  let g : ℝ → unitInterval := fun t ↦
    ⟨max 0 (min t 1), le_max_left 0 (min t 1), max_le zero_le_one (min_le_right t 1)⟩
  have hg : Continuous g := Continuous.subtype_mk
    (continuous_const.max (continuous_id.min continuous_const)) _
  exact (continuous_probMix_right p₀ p₁).comp hg

private theorem segMix_strictMono {X : Type*} [MeasurableSpace X]
    {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop}
    (haff : IsAffineOn Set.univ r) {p₀ p₁ : ProbabilityMeasure X}
    (hp : StrictPart r p₁ p₀) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) (ht1 : t ≤ 1) :
    StrictPart r (segMix p₀ p₁ t) (segMix p₀ p₁ s) := by
  have hs1 : s < 1 := hst.trans_le ht1
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  let u : ℝ := (1 - t) / (1 - s)
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.2 ht1) h1s.le
  have hu1 : u < 1 := (div_lt_one h1s).2 (by linarith)
  have h1 : StrictPart r p₁ (probMix p₀ p₁ hs0 hs1.le) := by
    have h := ((isAffineOn_iff Set.univ (StrictPart r)).1 haff.strictPart
      (mem_univ p₁) (mem_univ p₀) (mem_univ p₁) hs0 hs1).1 hp
    simpa using h
  have h2 : StrictPart r (probMix p₁ (probMix p₀ p₁ hs0 hs1.le) hu0 hu1.le)
      (probMix (probMix p₀ p₁ hs0 hs1.le) (probMix p₀ p₁ hs0 hs1.le) hu0 hu1.le) :=
    ((isAffineOn_iff Set.univ (StrictPart r)).1 haff.strictPart
      (mem_univ p₁) (mem_univ (probMix p₀ p₁ hs0 hs1.le))
      (mem_univ (probMix p₀ p₁ hs0 hs1.le)) hu0 hu1).1 h1
  have hmix : probMix p₁ (probMix p₀ p₁ hs0 hs1.le) hu0 hu1.le =
      probMix p₀ p₁ (hs0.trans hst.le) ht1 := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [toMeasure_probMix, smul_add, smul_smul, ← ENNReal.ofReal_mul hu0]
    have hA : (1 - t) = u * (1 - s) := by dsimp [u]; field_simp [h1s.ne']
    have hB : t = (1 - u) + u * s := by dsimp [u]; field_simp [h1s.ne']; ring
    rw [add_left_comm, ← add_smul,
      ← ENNReal.ofReal_add (sub_nonneg.2 hu1.le) (mul_nonneg hu0 hs0), ← hA, ← hB]
  rw [segMix_eq_probMix p₀ p₁ (hs0.trans hst.le) ht1, segMix_eq_probMix p₀ p₁ hs0 hs1.le]
  simpa [hmix] using h2

private theorem probMix_eq_diracProba_of_apply_singleton_eq_one {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {q : ProbabilityMeasure X} {a : X} (ha : q {a} = 1) :
    q = diracProba a := by
  have hma : (q : Measure X) {a} = 1 := by
    simpa [ha] using (ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure q {a}).symm
  have hcompl : (q : Measure X) ({a}ᶜ) = 0 := by
    rw [measure_compl (measurableSet_singleton a) (measure_ne_top _ _), measure_univ, hma,
      tsub_self]
  apply ProbabilityMeasure.toMeasure_injective
  ext A hA
  change (q : Measure X) A = Measure.dirac a A
  by_cases haA : a ∈ A
  · rw [Measure.dirac_apply_of_mem haA]
    exact le_antisymm prob_le_one (hma ▸ measure_mono (singleton_subset_iff.2 haA))
  · rw [Measure.dirac_apply' _ hA, indicator_of_notMem haA]
    exact le_antisymm (hcompl ▸ measure_mono (subset_compl_singleton_iff.2 haA)) zero_le

private theorem grandmont_eval_finset_supp {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (U : ProbabilityMeasure X → ℝ) (u : X →ᵇ ℝ)
    (hu : ∀ x : X, (u x : ℝ) = U (diracProba x))
    (hU_aff : ∀ p q {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      U (probMix p q ht0 ht1) = (1 - t) * U p + t * U q)
    (s : Finset X) :
    ∀ q : ProbabilityMeasure X, (q : Measure X) (s : Set X)ᶜ = 0 →
      U q = ∫ x, u x ∂(q : Measure X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro q hq
    simp at hq
  | @insert a s has ih =>
    intro q hq
    let t : ℝ := (q {a} : ℝ)
    have ht0 : 0 ≤ t := NNReal.coe_nonneg _
    have ht1 : t ≤ 1 := q.apply_le_one {a}
    rcases eq_or_lt_of_le ht1 with ht_eq1 | ht_lt1
    · have ha1 : q {a} = 1 := NNReal.coe_injective ht_eq1
      have hqd : q = diracProba a := probMix_eq_diracProba_of_apply_singleton_eq_one ha1
      rw [hqd, ← hu a]
      change u a = ∫ x, u x ∂(Measure.dirac a)
      rw [integral_dirac]
    rcases eq_or_lt_of_le ht0 with ht_eq0 | ht_pos
    · have ha0 : (q : Measure X) {a} = 0 := by
        rw [← ProbabilityMeasure.null_iff_toMeasure_null]
        exact NNReal.coe_injective ht_eq0.symm
      have hsub : (s : Set X)ᶜ ⊆ ((insert a s : Finset X) : Set X)ᶜ ∪ {a} := by
        intro x hx
        by_cases hxa : x = a
        · exact Or.inr hxa
        · exact Or.inl fun hx_ins ↦ hx (by simpa [hxa] using hx_ins)
      have hqs0 : (q : Measure X) (s : Set X)ᶜ = 0 :=
        measure_mono_null hsub (measure_union_null hq ha0)
      exact ih q hqs0
    · have hma : (q : Measure X) {a} = ENNReal.ofReal t := by
        rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
        simp [t, ENNReal.ofReal_coe_nnreal]
      have hms_ins : (q : Measure X) ((insert a s : Finset X) : Set X) = 1 := by
        have hadd := measure_add_measure_compl (μ := (q : Measure X))
          (Finset.measurableSet (insert a s))
        rw [hq, add_zero, measure_univ] at hadd
        exact hadd
      have hdisj : Disjoint ({a} : Set X) (s : Set X) := disjoint_singleton_left.2 has
      have hsum_ins : (q : Measure X) {a} + (q : Measure X) (s : Set X) = 1 := by
        rw [← measure_union hdisj s.measurableSet, ← insert_eq, ← Finset.coe_insert]
        exact hms_ins
      have hms : (q : Measure X) (s : Set X) = ENNReal.ofReal (1 - t) := by
        have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal t + ENNReal.ofReal (1 - t) := by
          rw [← ENNReal.ofReal_add ht0 (sub_nonneg.2 ht_lt1.le), add_sub_cancel,
            ENNReal.ofReal_one]
        rw [hma, h1] at hsum_ins
        exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 hsum_ins
      have h1t_pos : 0 < 1 - t := sub_pos.2 ht_lt1
      have hof_ne0 : ENNReal.ofReal (1 - t) ≠ 0 := (ENNReal.ofReal_pos.2 h1t_pos).ne'
      let μ' : Measure X := (ENNReal.ofReal (1 - t))⁻¹ • ((q : Measure X).restrict (s : Set X))
      have hμ'_prob : IsProbabilityMeasure μ' := by
        refine ⟨?_⟩
        dsimp [μ']
        rw [_root_.smul_apply, Measure.restrict_apply_univ, hms, smul_eq_mul,
          ENNReal.inv_mul_cancel hof_ne0 ENNReal.ofReal_ne_top]
      let q' : ProbabilityMeasure X := ⟨μ', hμ'_prob⟩
      have hq's : (q' : Measure X) (s : Set X)ᶜ = 0 := by
        change μ' (s : Set X)ᶜ = 0
        dsimp [μ']
        rw [_root_.smul_apply, Measure.restrict_apply s.measurableSet.compl,
          compl_inter_self, measure_empty, smul_zero]
      have hq_mix : q = probMix q' (diracProba a) ht0 ht_lt1.le := by
        apply ProbabilityMeasure.toMeasure_injective
        ext A hA
        rw [toMeasure_probMix]
        have hLHS : (q : Measure X) A =
            (q : Measure X) (A ∩ s) + (q : Measure X) (A ∩ {a}) := by
          have h1 : (q : Measure X) A =
              (q : Measure X) (A ∩ ((insert a s : Finset X) : Set X)) := by
            have hsplit := measure_inter_add_sdiff (μ := (q : Measure X)) A
              (Finset.measurableSet (insert a s))
            have hdiff : (q : Measure X) (A \ ((insert a s : Finset X) : Set X)) = 0 :=
              measure_mono_null (fun _ hx ↦ hx.2) hq
            rw [hdiff, add_zero] at hsplit
            exact hsplit.symm
          have hdisj' : Disjoint (A ∩ (s : Set X)) (A ∩ {a}) :=
            hdisj.symm.mono inter_subset_right inter_subset_right
          rw [h1, Finset.coe_insert, insert_eq, union_comm, inter_union_distrib_left,
            measure_union hdisj' (hA.inter (measurableSet_singleton a))]
        have hRHS1 : (ENNReal.ofReal (1 - t) • (q' : Measure X)) A = (q : Measure X) (A ∩ s) := by
          change ENNReal.ofReal (1 - t) * μ' A = (q : Measure X) (A ∩ s)
          dsimp [μ']
          rw [_root_.smul_apply, smul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel hof_ne0 ENNReal.ofReal_ne_top, one_mul,
            Measure.restrict_apply hA]
        have hRHS2 : (ENNReal.ofReal t • (diracProba a : Measure X)) A =
            (q : Measure X) (A ∩ {a}) := by
          change ENNReal.ofReal t * Measure.dirac a A = (q : Measure X) (A ∩ {a})
          by_cases haA : a ∈ A
          · rw [Measure.dirac_apply_of_mem haA, mul_one, ← hma,
              inter_eq_right.2 (singleton_subset_iff.2 haA)]
          · rw [Measure.dirac_apply' _ hA, indicator_of_notMem haA, mul_zero,
              inter_singleton_eq_empty.2 haA, measure_empty]
        rw [_root_.add_apply, hRHS1, hRHS2, hLHS]
      rw [hq_mix, hU_aff q' (diracProba a) ht0 ht_lt1.le, ih q' hq's, ← hu a,
        integral_probMix q' (diracProba a) ht0 ht_lt1.le (u.integrable _) (u.integrable _)]
      congr 1
      change t * u a = t * ∫ x, u x ∂(Measure.dirac a)
      rw [integral_dirac]

/-- **Grandmont's Expected Utility Theorem**: on a separable Borel metric space `X`, a total
preorder `r` on `ProbabilityMeasure X` admits a continuous and bounded Bernoulli utility function
if and only if `r` is weakly continuous and affine. -/
theorem grandmont_expected_utility {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop}
    (hpre : IsPreorderOn Set.univ r) (htot : IsTotalOn Set.univ r) :
    AdmitsContinuousBoundedBernoulliUtility r ↔ IsWeaklyContinuous r ∧ IsAffineOn Set.univ r := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (admitsContinuousBoundedBernoulliUtility_iff_bcf r).1 h
    refine ⟨?_, ?_⟩
    · rw [isWeaklyContinuous_iff]
      let φ : ProbabilityMeasure X → ℝ := fun p ↦ ∫ x, u x ∂(p : Measure X)
      have hφ : Continuous φ := ProbabilityMeasure.continuous_integral_boundedContinuousFunction u
      have hset : {z : ProbabilityMeasure X × ProbabilityMeasure X | r z.1 z.2} =
          {z : ProbabilityMeasure X × ProbabilityMeasure X | φ z.2 ≤ φ z.1} := by
        ext ⟨p, q⟩; exact hu p q
      rw [hset]
      exact isClosed_le (hφ.comp continuous_snd) (hφ.comp continuous_fst)
    · exact IsBernoulliUtilityOn.isAffineOn univ_isProbConvex
        ((isBernoulliUtilityOn_iff Set.univ r u).2
          ⟨u.continuous.measurable, fun p _ ↦ u.integrable _, fun p _ q _ ↦ hu p q⟩)
  · rintro ⟨hcont, haff⟩
    rcases isEmpty_or_nonempty X with h_emp | _
    · rw [admitsContinuousBoundedBernoulliUtility_iff_bcf]
      exact ⟨0, fun p _ ↦ False.elim (h_emp.elim p.nonempty.some)⟩
    by_cases hall : ∀ p q : ProbabilityMeasure X, r p q
    · rw [admitsContinuousBoundedBernoulliUtility_iff_bcf]
      refine ⟨0, fun p q ↦ ?_⟩
      simp [hall p q]
    have hstrict_ex : ∃ p₁ p₀ : ProbabilityMeasure X, StrictPart r p₁ p₀ := by
      push Not at hall
      obtain ⟨q, p, hqp⟩ := hall
      rcases (isTotalOn_iff Set.univ r).1 htot p (mem_univ p) q (mem_univ q) with hpq | hqp'
      · exact ⟨p, q, (strictPart_apply r p q).2 ⟨hpq, hqp⟩⟩
      · exact False.elim (hqp hqp')
    obtain ⟨p₁, p₀, hp₁₀⟩ := hstrict_ex
    let c : ProbabilityMeasure X :=
      probMix p₀ p₁ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hpc : StrictPart r p₁ c := by
      have h := segMix_strictMono haff hp₁₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) le_rfl
      rw [segMix_eq_probMix p₀ p₁ zero_le_one le_rfl, probMix_one,
        segMix_eq_probMix p₀ p₁ (by norm_num) (by norm_num)] at h
      exact h
    have hcp : StrictPart r c p₀ := by
      have h := segMix_strictMono haff hp₁₀ le_rfl (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
      rw [segMix_eq_probMix p₀ p₁ le_rfl zero_le_one, probMix_zero,
        segMix_eq_probMix p₀ p₁ (by norm_num) (by norm_num)] at h
      exact h
    obtain ⟨δ₁, hδ₁0, hδ₁1, hδ₁_spec⟩ := exists_delta_strictPart_right htot hcont hpc
    obtain ⟨δ₂, hδ₂0, hδ₂1, hδ₂_spec⟩ := exists_delta_strictPart_left htot hcont hcp
    let δ : ℝ := min δ₁ (min δ₂ (1 / 2))
    have hδ0 : 0 < δ := lt_min hδ₁0 (lt_min hδ₂0 (by norm_num))
    have hδ_le1 : δ ≤ δ₁ := min_le_left _ _
    have hδ_le2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_half : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hδ1 : δ ≤ 1 := hδ_half.trans (by norm_num)
    have hcz_bounds : ∀ z : ProbabilityMeasure X,
        StrictPart r p₁ (probMix c z hδ0.le hδ1) ∧ StrictPart r (probMix c z hδ0.le hδ1) p₀ := by
      have hmix (z : ProbabilityMeasure X) (δ' : ℝ) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1)
          (hle : δ ≤ δ') :
          probMix c z hδ0.le hδ1 = probMix c (probMix c z hδ'0.le hδ'1)
            (div_nonneg hδ0.le hδ'0.le) ((div_le_one hδ'0).2 hle) := by
        apply ProbabilityMeasure.toMeasure_injective
        simp only [toMeasure_probMix, smul_add, smul_smul,
          ← ENNReal.ofReal_mul (div_nonneg hδ0.le hδ'0.le)]
        have h1 : (1 - δ / δ') + (δ / δ') * (1 - δ') = 1 - δ := by field_simp [hδ'0.ne']; ring
        have h2 : (δ / δ') * δ' = δ := by field_simp [hδ'0.ne']
        rw [← add_assoc, ← add_smul, ← ENNReal.ofReal_add (sub_nonneg.2 ((div_le_one hδ'0).2 hle))
          (mul_nonneg (div_nonneg hδ0.le hδ'0.le) (sub_nonneg.2 hδ'1)), h1, h2]
      intro z
      refine ⟨?_, ?_⟩
      · rw [hmix z δ₁ hδ₁0 hδ₁1 hδ_le1]
        exact strictPart_probMix_right hpre haff hpc (hδ₁_spec z) _ _
      · rw [hmix z δ₂ hδ₂0 hδ₂1 hδ_le2]
        exact strictPart_probMix_left hpre haff hcp (hδ₂_spec z) _ _
    let S_le (w : ProbabilityMeasure X) : Set ℝ :=
      {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ r w (segMix p₀ p₁ t)}
    let α (w : ProbabilityMeasure X) : ℝ := sSup (S_le w)
    have hS_closed (w : ProbabilityMeasure X) : IsClosed (S_le w) := by
      have hr_cl : IsClosed {z : ProbabilityMeasure X × ProbabilityMeasure X | r z.1 z.2} :=
        (isWeaklyContinuous_iff r).1 hcont
      exact isClosed_Icc.inter
        (hr_cl.preimage (continuous_const.prodMk (segMix_continuous p₀ p₁)))
    have hα_bounds (w : ProbabilityMeasure X) (hw0 : r w p₀) :
        0 ≤ α w ∧ α w ≤ 1 := by
      have h0 : (0 : ℝ) ∈ S_le w :=
        ⟨⟨le_rfl, zero_le_one⟩, by simpa [segMix_eq_probMix] using hw0⟩
      refine ⟨le_csSup ⟨1, fun t ht ↦ ht.1.2⟩ h0, csSup_le ⟨0, h0⟩ fun t ht ↦ ht.1.2⟩
    have hα_equiv (w : ProbabilityMeasure X) (hw0 : r w p₀) (hw1 : r p₁ w) :
        EquivPart r w (segMix p₀ p₁ (α w)) := by
      have h0 : (0 : ℝ) ∈ S_le w :=
        ⟨⟨le_rfl, zero_le_one⟩, by simpa [segMix_eq_probMix] using hw0⟩
      have hmem : α w ∈ S_le w := (hS_closed w).csSup_mem ⟨0, h0⟩ ⟨1, fun _ ht ↦ ht.1.2⟩
      rw [equivPart_apply]
      refine ⟨hmem.2, ?_⟩
      by_contra hnot
      have hlt1 : α w < 1 := by
        refine lt_of_le_of_ne hmem.1.2 fun heq ↦ hnot ?_
        simpa [heq, segMix_eq_probMix] using hw1
      have hopen : IsOpen {t : ℝ | ¬ r (segMix p₀ p₁ t) w} := by
        have hr_cl : IsClosed {z : ProbabilityMeasure X × ProbabilityMeasure X | r z.1 z.2} :=
          (isWeaklyContinuous_iff r).1 hcont
        exact (hr_cl.preimage ((segMix_continuous p₀ p₁).prodMk continuous_const)).isOpen_compl
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (α w) hnot
      let t : ℝ := min 1 (α w + ε / 2)
      have ht_gt : α w < t := lt_min hlt1 (by linarith)
      have ht0 : 0 ≤ t := hmem.1.1.trans ht_gt.le
      have ht1 : t ≤ 1 := min_le_left _ _
      have ht_ball : t ∈ Metric.ball (α w) ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 ht_gt)]
        linarith [min_le_right 1 (α w + ε / 2)]
      have ht_not : ¬ r (segMix p₀ p₁ t) w := hball ht_ball
      have ht_r : r w (segMix p₀ p₁ t) := by
        rcases (isTotalOn_iff Set.univ r).1 htot w (mem_univ w) (segMix p₀ p₁ t) (mem_univ _)
          with h1 | h2
        · exact h1
        · exact False.elim (ht_not h2)
      have ht_le : t ≤ α w := le_csSup ⟨1, fun _ hs ↦ hs.1.2⟩ ⟨⟨ht0, ht1⟩, ht_r⟩
      linarith
    have hα_unique (w : ProbabilityMeasure X) (hw0 : r w p₀) (hw1 : r p₁ w)
        {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ht : EquivPart r w (segMix p₀ p₁ t)) :
        t = α w := by
      have heq := (equivPart_apply _ _ _).1 <|
        (hpre.equivPart (S := Set.univ)).trans (mem_univ _) (mem_univ _) (mem_univ _)
          (hα_equiv w hw0 hw1).symm ht
      have hαb := hα_bounds w hw0
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ((strictPart_apply _ _ _).1 (segMix_strictMono haff hp₁₀ ht0 hlt hαb.2)).2 heq.2
      · exact ((strictPart_apply _ _ _).1 (segMix_strictMono haff hp₁₀ hαb.1 hgt ht1)).2 heq.1
    have hα_seg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : α (segMix p₀ p₁ t) = t := by
      have h0 : r (segMix p₀ p₁ t) p₀ := by
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · simpa [segMix_eq_probMix] using hpre.refl (mem_univ p₀)
        · have hs := ((strictPart_apply _ _ _).1
            (segMix_strictMono haff hp₁₀ le_rfl ht_pos ht1)).1
          simpa [segMix_eq_probMix] using hs
      have h1 : r p₁ (segMix p₀ p₁ t) := by
        rcases eq_or_lt_of_le ht1 with rfl | ht_lt
        · simpa [segMix_eq_probMix] using hpre.refl (mem_univ p₁)
        · have hs := ((strictPart_apply _ _ _).1
            (segMix_strictMono haff hp₁₀ ht0 ht_lt le_rfl)).1
          simpa [segMix_eq_probMix] using hs
      exact (hα_unique _ h0 h1 ht0 ht1
        ((equivPart_apply _ _ _).2 ⟨hpre.refl (mem_univ _), hpre.refl (mem_univ _)⟩)).symm
    have hα_ord (w₁ w₂ : ProbabilityMeasure X) (h10 : r w₁ p₀) (h11 : r p₁ w₁)
        (h20 : r w₂ p₀) (h21 : r p₁ w₂) : r w₁ w₂ ↔ α w₂ ≤ α w₁ := by
      have he₁ := (equivPart_apply _ _ _).1 (hα_equiv w₁ h10 h11)
      have he₂ := (equivPart_apply _ _ _).1 (hα_equiv w₂ h20 h21)
      have hiff : r w₁ w₂ ↔ r (segMix p₀ p₁ (α w₁)) (segMix p₀ p₁ (α w₂)) :=
        ⟨fun h ↦ hpre.trans (mem_univ _) (mem_univ _) (mem_univ _)
            (hpre.trans (mem_univ _) (mem_univ _) (mem_univ _) he₁.2 h) he₂.1,
          fun h ↦ hpre.trans (mem_univ _) (mem_univ _) (mem_univ _)
            (hpre.trans (mem_univ _) (mem_univ _) (mem_univ _) he₁.1 h) he₂.2⟩
      rw [hiff]
      have hb₁ := hα_bounds w₁ h10
      have hb₂ := hα_bounds w₂ h20
      constructor
      · intro hr12
        by_contra hlt
        rw [not_le] at hlt
        exact ((strictPart_apply _ _ _).1
          (segMix_strictMono haff hp₁₀ hb₁.1 hlt hb₂.2)).2 hr12
      · intro hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq]; exact hpre.refl (mem_univ _)
        · exact ((strictPart_apply _ _ _).1
            (segMix_strictMono haff hp₁₀ hb₂.1 hlt hb₁.2)).1
    let U : ProbabilityMeasure X → ℝ := fun z ↦ (α (probMix c z hδ0.le hδ1) - 1 / 2) / δ
    have hU_ord (z₁ z₂ : ProbabilityMeasure X) : r z₁ z₂ ↔ U z₁ ≥ U z₂ := by
      have haff_c : r z₁ z₂ ↔ r (probMix c z₁ hδ0.le hδ1) (probMix c z₂ hδ0.le hδ1) := by
        rw [probMix_comm c z₁ hδ0.le hδ1, probMix_comm c z₂ hδ0.le hδ1]
        exact (isAffineOn_iff Set.univ r).1 haff (mem_univ z₁) (mem_univ z₂) (mem_univ c)
          (sub_nonneg.2 hδ1) (sub_lt_self 1 hδ0)
      have hz₁_b := hcz_bounds z₁
      have hz₂_b := hcz_bounds z₂
      rw [haff_c, hα_ord _ _ ((strictPart_apply _ _ _).1 hz₁_b.2).1
        ((strictPart_apply _ _ _).1 hz₁_b.1).1
        ((strictPart_apply _ _ _).1 hz₂_b.2).1
        ((strictPart_apply _ _ _).1 hz₂_b.1).1]
      dsimp [U]
      constructor <;> intro h
      · exact div_le_div_of_nonneg_right (sub_le_sub_right h _) hδ0.le
      · linarith [(div_le_div_iff_of_pos_right hδ0).1 h]
    have hU_aff (z₁ z₂ : ProbabilityMeasure X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
        U (probMix z₁ z₂ ht0 ht1) = (1 - t) * U z₁ + t * U z₂ := by
      have hw₁ := hcz_bounds z₁
      have hw₂ := hcz_bounds z₂
      have hw₁₀ : r (probMix c z₁ hδ0.le hδ1) p₀ := ((strictPart_apply _ _ _).1 hw₁.2).1
      have hw₁₁ : r p₁ (probMix c z₁ hδ0.le hδ1) := ((strictPart_apply _ _ _).1 hw₁.1).1
      have hw₂₀ : r (probMix c z₂ hδ0.le hδ1) p₀ := ((strictPart_apply _ _ _).1 hw₂.2).1
      have hw₂₁ : r p₁ (probMix c z₂ hδ0.le hδ1) := ((strictPart_apply _ _ _).1 hw₂.1).1
      have hmix_eq := probMix_left_probMix_right c z₁ z₂ hδ0.le hδ1 ht0 ht1
      have hm₀ : r (probMix c (probMix z₁ z₂ ht0 ht1) hδ0.le hδ1) p₀ :=
        ((strictPart_apply _ _ _).1 (hcz_bounds _).2).1
      have hm₁ : r p₁ (probMix c (probMix z₁ z₂ ht0 ht1) hδ0.le hδ1) :=
        ((strictPart_apply _ _ _).1 (hcz_bounds _).1).1
      have hb₁ := hα_bounds (probMix c z₁ hδ0.le hδ1) hw₁₀
      have hb₂ := hα_bounds (probMix c z₂ hδ0.le hδ1) hw₂₀
      let s := (1 - t) * α (probMix c z₁ hδ0.le hδ1) + t * α (probMix c z₂ hδ0.le hδ1)
      have hs0 : 0 ≤ s := by dsimp [s]; nlinarith
      have hs1 : s ≤ 1 := by dsimp [s]; nlinarith
      have heq_s : probMix (segMix p₀ p₁ (α (probMix c z₁ hδ0.le hδ1)))
          (segMix p₀ p₁ (α (probMix c z₂ hδ0.le hδ1))) ht0 ht1 = segMix p₀ p₁ s := by
        rw [segMix_eq_probMix p₀ p₁ hb₁.1 hb₁.2, segMix_eq_probMix p₀ p₁ hb₂.1 hb₂.2,
          segMix_eq_probMix p₀ p₁ hs0 hs1]
        exact probMix_seg_mix p₀ p₁ hb₁.1 hb₁.2 hb₂.1 hb₂.2 ht0 ht1
      have hequiv : EquivPart r (probMix c (probMix z₁ z₂ ht0 ht1) hδ0.le hδ1)
          (segMix p₀ p₁ s) := by
        rw [hmix_eq, ← heq_s]
        exact basiclemma_both univ_isProbConvex hpre.equivPart haff.isWeaklyAffineOn.equivPart
          (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _) ht0 ht1
          (hα_equiv _ hw₁₀ hw₁₁) (hα_equiv _ hw₂₀ hw₂₁)
      have hαm : α (probMix c (probMix z₁ z₂ ht0 ht1) hδ0.le hδ1) = s :=
        (hα_unique _ hm₀ hm₁ hs0 hs1 hequiv).symm
      dsimp [U]
      rw [hαm]
      dsimp [s]
      ring
    have hU_bdd (z : ProbabilityMeasure X) : |U z| ≤ 1 / δ := by
      have hz_r : r (probMix c z hδ0.le hδ1) p₀ := ((strictPart_apply _ _ _).1 (hcz_bounds z).2).1
      have hb := hα_bounds (probMix c z hδ0.le hδ1) hz_r
      dsimp [U]
      rw [abs_div, abs_of_pos hδ0]
      exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hδ0.le
    have hU_cont : Continuous U := by
      rw [continuous_iff_continuousAt]
      intro z₀
      rw [ContinuousAt, tendsto_order]
      have hseg_b {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
          r (segMix p₀ p₁ b) p₀ ∧ r p₁ (segMix p₀ p₁ b) := by
        refine ⟨?_, ?_⟩
        · rcases eq_or_lt_of_le hb0 with rfl | hb_pos
          · simpa [segMix_eq_probMix] using hpre.refl (mem_univ p₀)
          · simpa [segMix_eq_probMix] using ((strictPart_apply _ _ _).1
              (segMix_strictMono haff hp₁₀ le_rfl hb_pos hb1)).1
        · rcases eq_or_lt_of_le hb1 with rfl | hb_lt
          · simpa [segMix_eq_probMix] using hpre.refl (mem_univ p₁)
          · simpa [segMix_eq_probMix] using ((strictPart_apply _ _ _).1
              (segMix_strictMono haff hp₁₀ hb0 hb_lt le_rfl)).1
      have hcl_le (a : ℝ) : IsClosed {z : ProbabilityMeasure X | U z ≤ a} := by
        let b : ℝ := 1 / 2 + δ * a
        have heq_set : {z : ProbabilityMeasure X | U z ≤ a} =
            {z : ProbabilityMeasure X | α (probMix c z hδ0.le hδ1) ≤ b} := by
          ext z; dsimp [U, b]; rw [div_le_iff₀ hδ0]; constructor <;> intro h <;> linarith
        rw [heq_set]
        by_cases hb0 : b < 0
        · have hem : {z : ProbabilityMeasure X | α (probMix c z hδ0.le hδ1) ≤ b} = ∅ := by
            ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
            exact hb0.trans_le (hα_bounds _ ((strictPart_apply _ _ _).1 (hcz_bounds z).2).1).1
          rw [hem]; exact isClosed_empty
        by_cases hb1 : 1 ≤ b
        · have hun : {z : ProbabilityMeasure X | α (probMix c z hδ0.le hδ1) ≤ b} = Set.univ := by
            ext z; simp only [mem_ofPred_eq, mem_univ, iff_true]
            exact (hα_bounds _ ((strictPart_apply _ _ _).1 (hcz_bounds z).2).1).2.trans hb1
          rw [hun]; exact isClosed_univ
        push Not at hb0 hb1
        obtain ⟨h0, h1⟩ := hseg_b hb0 hb1.le
        have heq_r : {z : ProbabilityMeasure X | α (probMix c z hδ0.le hδ1) ≤ b} =
            {z : ProbabilityMeasure X | r (segMix p₀ p₁ b) (probMix c z hδ0.le hδ1)} := by
          ext z
          have hord := hα_ord (segMix p₀ p₁ b) (probMix c z hδ0.le hδ1) h0 h1
            ((strictPart_apply _ _ _).1 (hcz_bounds z).2).1
            ((strictPart_apply _ _ _).1 (hcz_bounds z).1).1
          rw [hα_seg hb0 hb1.le] at hord; exact hord.symm
        rw [heq_r]
        exact ((isWeaklyContinuous_iff r).1 hcont).preimage
          (continuous_const.prodMk (continuous_probMix_arg c hδ0.le hδ1))
      have hcl_ge (a : ℝ) : IsClosed {z : ProbabilityMeasure X | a ≤ U z} := by
        let b : ℝ := 1 / 2 + δ * a
        have heq_set : {z : ProbabilityMeasure X | a ≤ U z} =
            {z : ProbabilityMeasure X | b ≤ α (probMix c z hδ0.le hδ1)} := by
          ext z; dsimp [U, b]; rw [le_div_iff₀ hδ0]; constructor <;> intro h <;> linarith
        rw [heq_set]
        by_cases hb0 : b ≤ 0
        · have hun : {z : ProbabilityMeasure X | b ≤ α (probMix c z hδ0.le hδ1)} = Set.univ := by
            ext z; simp only [mem_ofPred_eq, mem_univ, iff_true]
            exact hb0.trans (hα_bounds _ ((strictPart_apply _ _ _).1 (hcz_bounds z).2).1).1
          rw [hun]; exact isClosed_univ
        by_cases hb1 : 1 < b
        · have hem : {z : ProbabilityMeasure X | b ≤ α (probMix c z hδ0.le hδ1)} = ∅ := by
            ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
            exact (hα_bounds _ ((strictPart_apply _ _ _).1 (hcz_bounds z).2).1).2.trans_lt hb1
          rw [hem]; exact isClosed_empty
        push Not at hb0 hb1
        obtain ⟨h0, h1⟩ := hseg_b hb0.le hb1
        have heq_r : {z : ProbabilityMeasure X | b ≤ α (probMix c z hδ0.le hδ1)} =
            {z : ProbabilityMeasure X | r (probMix c z hδ0.le hδ1) (segMix p₀ p₁ b)} := by
          ext z
          have hord := hα_ord (probMix c z hδ0.le hδ1) (segMix p₀ p₁ b)
            ((strictPart_apply _ _ _).1 (hcz_bounds z).2).1
            ((strictPart_apply _ _ _).1 (hcz_bounds z).1).1 h0 h1
          rw [hα_seg hb0.le hb1] at hord; exact hord.symm
        rw [heq_r]
        exact ((isWeaklyContinuous_iff r).1 hcont).preimage
          ((continuous_probMix_arg c hδ0.le hδ1).prodMk continuous_const)
      refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
      · exact mem_of_superset ((hcl_le a).isOpen_compl.mem_nhds (by simpa using ha))
          fun _ h ↦ not_le.1 h
      · exact mem_of_superset ((hcl_ge a).isOpen_compl.mem_nhds (by simpa using ha))
          fun _ h ↦ not_le.1 h
    let u_fn : X → ℝ := fun x ↦ U (diracProba x)
    have hu_cont : Continuous u_fn := hU_cont.comp continuous_diracProba
    let u : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup u_fn hu_cont (1 / δ)
      (fun x ↦ by simpa [Real.norm_eq_abs] using hU_bdd (diracProba x))
    have hU_eq_int : ∀ p : ProbabilityMeasure X, U p = ∫ x, u x ∂(p : Measure X) := by
      intro p
      let f : ℕ → SimpleFunc X X := stronglyMeasurable_id.approx
      let q : ℕ → ProbabilityMeasure X := fun n ↦ p.map (f n)
      have hq_eval : ∀ n : ℕ, U (q n) = ∫ x, u x ∂(q n : Measure X) := fun n ↦ by
        refine grandmont_eval_finset_supp U u (fun _ ↦ rfl) hU_aff (f n).range (q n) ?_
        rw [ProbabilityMeasure.toMeasure_map,
          Measure.map_apply (f n).measurable (Finset.measurableSet _).compl]
        have hem : (f n) ⁻¹' (((f n).range : Finset X) : Set X)ᶜ = ∅ := by
          ext x
          simp only [mem_preimage, mem_compl_iff, Finset.mem_coe, SimpleFunc.mem_range,
            mem_range, exists_apply_eq_apply, not_true_eq_false, mem_empty_iff_false]
        rw [hem, measure_empty]
      have hq_lim : Tendsto q atTop (𝓝 p) := by
        rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
        intro g
        have heq_int (n : ℕ) :
            ∫ x, g x ∂(q n : Measure X) = ∫ x, g (f n x) ∂(p : Measure X) := by
          rw [ProbabilityMeasure.toMeasure_map]
          exact integral_map (f n).measurable.aemeasurable
            g.continuous.measurable.aestronglyMeasurable
        simp_rw [heq_int]
        exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
          (fun n ↦ (g.continuous.measurable.comp (f n).measurable).aestronglyMeasurable)
          (integrable_const ‖g‖)
          (fun n ↦ .of_forall fun x ↦ g.norm_coe_le_norm (f n x))
          (.of_forall fun x ↦
            (g.continuous.tendsto x).comp (stronglyMeasurable_id.tendsto_approx x))
      have hU_lim : Tendsto (fun n ↦ U (q n)) atTop (𝓝 (U p)) :=
        (hU_cont.tendsto p).comp hq_lim
      have hint_lim : Tendsto (fun n ↦ ∫ x, u x ∂(q n : Measure X)) atTop
          (𝓝 (∫ x, u x ∂(p : Measure X))) :=
        ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction u).tendsto p).comp
          hq_lim
      exact tendsto_nhds_unique hU_lim (by simpa only [hq_eval] using hint_lim)
    rw [admitsContinuousBoundedBernoulliUtility_iff_bcf]
    refine ⟨u, fun p q ↦ ?_⟩
    rw [hU_ord p q, hU_eq_int p, hU_eq_int q]

end Grandmont

/-! ### 3. Dubra–Maccheroni–Ok Expected Multi-Utility Theorem (§3.4) -/

section DMO

private def probWeakDual {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (p : ProbabilityMeasure X) : WeakDual ℝ C(X, ℝ) :=
  StrongDual.toWeakDual
    (signedRieszMarkovEquiv.symm (RadonSignedMeasure.ofMeasure (p : Measure X)))

private theorem probWeakDual_apply {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (p : ProbabilityMeasure X) (f : C(X, ℝ)) :
    probWeakDual p f = ∫ x, f x ∂(p : Measure X) := by
  rw [probWeakDual, StrongDual.toWeakDual_apply, signedRieszMarkovEquiv_symm_ofMeasure]

private theorem weakDual_add_apply {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (φ ψ : WeakDual ℝ E) (f : E) : (φ + ψ) f = φ f + ψ f := by
  rw [← WeakDual.toStrongDual_apply, map_add, add_apply, WeakDual.toStrongDual_apply,
    WeakDual.toStrongDual_apply]

private theorem weakDual_sub_apply {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (φ ψ : WeakDual ℝ E) (f : E) : (φ - ψ) f = φ f - ψ f := by
  rw [← WeakDual.toStrongDual_apply, map_sub, sub_apply, WeakDual.toStrongDual_apply,
    WeakDual.toStrongDual_apply]

private theorem weakDual_smul_apply {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (c : ℝ) (φ : WeakDual ℝ E) (f : E) : (c • φ) f = c * φ f := by
  rw [← WeakDual.toStrongDual_apply, map_smul, smul_apply, WeakDual.toStrongDual_apply,
    smul_eq_mul]

private theorem probWeakDual_probMix {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (p q : ProbabilityMeasure X) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    probWeakDual (probMix p q ht0 ht1) = (1 - t) • probWeakDual p + t • probWeakDual q := by
  refine DFunLike.ext _ _ fun f ↦ ?_
  rw [weakDual_add_apply, weakDual_smul_apply, weakDual_smul_apply, probWeakDual_apply,
    probWeakDual_apply, probWeakDual_apply]
  exact integral_probMix p q ht0 ht1
    ((ContinuousMap.equivBoundedOfCompact X ℝ f).integrable _)
    ((ContinuousMap.equivBoundedOfCompact X ℝ f).integrable _)

private theorem norm_toStrongDual_probWeakDual {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (p : ProbabilityMeasure X) :
    ‖WeakDual.toStrongDual (probWeakDual p)‖ = 1 := by
  rw [probWeakDual, StrongDual.toStrongDual_toWeakDual,
    LinearIsometryEquiv.norm_map, RadonSignedMeasure.norm_ofMeasure, probReal_univ]

private theorem continuous_probWeakDual {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] : Continuous (probWeakDual (X := X)) := by
  refine WeakDual.continuous_of_continuous_eval fun f ↦ ?_
  have heq : (fun p : ProbabilityMeasure X ↦ probWeakDual p f) =
      fun p : ProbabilityMeasure X ↦ ∫ x, f x ∂(p : Measure X) :=
    funext fun p ↦ probWeakDual_apply p f
  rw [heq]
  exact ProbabilityMeasure.continuous_integral_continuousMap f

private theorem injective_probWeakDual {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] : Function.Injective (probWeakDual (X := X)) := by
  intro p q hpq
  have h1 : signedRieszMarkovEquiv (WeakDual.toStrongDual (probWeakDual p)) =
      signedRieszMarkovEquiv (WeakDual.toStrongDual (probWeakDual q)) :=
    congrArg (fun φ ↦ signedRieszMarkovEquiv (WeakDual.toStrongDual φ)) hpq
  simp only [probWeakDual, StrongDual.toStrongDual_toWeakDual,
    LinearIsometryEquiv.apply_symm_apply] at h1
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  have hs_real : (p : Measure X).real s = (q : Measure X).real s := by
    have := congrArg (fun μ : RadonSignedMeasure X ↦ μ s) h1
    simpa [RadonSignedMeasure.ofMeasure_apply hs] using this
  rwa [measureReal_def, measureReal_def, ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top (p : Measure X) s) (measure_ne_top (q : Measure X) s)] at hs_real

private theorem isEmbedding_probWeakDual {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    Topology.IsEmbedding (probWeakDual (X := X)) := by
  refine ⟨⟨?_⟩, injective_probWeakDual⟩
  let tProb : TopologicalSpace (ProbabilityMeasure X) := inferInstance
  let tInd : TopologicalSpace (ProbabilityMeasure X) :=
    TopologicalSpace.induced (probWeakDual (X := X)) inferInstance
  refine le_antisymm (continuous_iff_le_induced.1 continuous_probWeakDual) ?_
  have hid_cont : @Continuous (ProbabilityMeasure X) (ProbabilityMeasure X) tInd tProb id := by
    rw [@ProbabilityMeasure.continuous_iff_forall_continuous_integral X _ _ _
      (ProbabilityMeasure X) tInd id]
    intro f
    have heq : (fun p : ProbabilityMeasure X ↦ ∫ x, f x ∂(p : Measure X)) =
        (fun φ : WeakDual ℝ C(X, ℝ) ↦ φ f.toContinuousMap) ∘ probWeakDual := by
      ext p; exact (probWeakDual_apply p f.toContinuousMap).symm
    dsimp; rw [heq]
    exact @Continuous.comp _ _ _ tInd _ _ _ _
      (WeakDual.eval_continuous f.toContinuousMap) continuous_induced_dom
  exact continuous_id_iff_le.1 hid_cont

private theorem ofReal_measureReal_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (s : Set X) : ENNReal.ofReal (μ.real s) = μ s := by
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ s)]

private theorem range_probWeakDual {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    Set.range (probWeakDual (X := X)) =
      {φ : WeakDual ℝ C(X, ℝ) | φ 1 = 1 ∧ ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ φ f} := by
  ext φ
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨?_, fun f hf ↦ ?_⟩
    · rw [probWeakDual_apply]; simp [probReal_univ]
    · rw [probWeakDual_apply]; exact integral_nonneg fun x ↦ hf x
  · rintro ⟨h1, hpos⟩
    let φs : StrongDual ℝ C(X, ℝ) := WeakDual.toStrongDual φ
    let μ : RadonSignedMeasure X := signedRieszMarkovEquiv φs
    have hμ0 : 0 ≤ μ := (signedRieszMarkovEquiv_nonneg_iff φs).2 hpos
    have hneg0 : μ.toSignedMeasure.toJordanDecomposition.negPart = 0 :=
      RadonSignedMeasure.negPart_eq_zero_of_nonneg hμ0
    let ν : Measure X := μ.toSignedMeasure.toJordanDecomposition.posPart
    have hφ_int (f : C(X, ℝ)) : φ f = ∫ x, f x ∂ν := by
      have h := signedRieszMarkovEquiv_apply_integral φs f
      change φ f = ∫ x, f x ∂ν - ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.negPart at h
      rw [hneg0, integral_zero_measure, sub_zero] at h
      exact h
    have hν1 : ν Set.univ = 1 := by
      have hreal : ν.real Set.univ = 1 := by
        simpa [integral_const, smul_eq_mul, mul_one] using (hφ_int 1).symm.trans h1
      rw [← ofReal_measureReal_eq ν Set.univ, hreal, ENNReal.ofReal_one]
    have hν_prob : IsProbabilityMeasure ν := ⟨hν1⟩
    let p : ProbabilityMeasure X := ⟨ν, hν_prob⟩
    refine ⟨p, ?_⟩
    refine DFunLike.ext _ _ fun f ↦ ?_
    rw [probWeakDual_apply]
    exact (hφ_int f).symm

/-- For a compact Borel metric space `X`, `ProbabilityMeasure X` is compact in the weak
topology. -/
theorem compactSpace_probabilityMeasure (X : Type*) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] : CompactSpace (ProbabilityMeasure X) := by
  have hcl : IsClosed (Set.range (probWeakDual (X := X))) := by
    rw [range_probWeakDual]
    have h1 : IsClosed {φ : WeakDual ℝ C(X, ℝ) | φ 1 = 1} :=
      isClosed_singleton.preimage (WeakDual.eval_continuous (1 : C(X, ℝ)))
    have h2 : IsClosed {φ : WeakDual ℝ C(X, ℝ) | ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ φ f} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
        isClosed_Ici.preimage (WeakDual.eval_continuous (𝕜 := ℝ) (E := C(X, ℝ)) f)
    exact h1.inter h2
  have hsub : Set.range (probWeakDual (X := X)) ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(X, ℝ)) 1 := by
    rintro _ ⟨p, rfl⟩
    simp [Metric.mem_closedBall, dist_zero_right, norm_toStrongDual_probWeakDual p]
  have hcomp_range : IsCompact (Set.range (probWeakDual (X := X))) :=
    (WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := C(X, ℝ)) 0 1).of_isClosed_subset hcl hsub
  have huniv : IsCompact (Set.univ : Set (ProbabilityMeasure X)) :=
    (isEmbedding_probWeakDual (X := X)).isCompact_iff.2 (by simpa using hcomp_range)
  exact isCompact_univ_iff.1 huniv

private theorem radonOfMeasure_congr {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ = ν) :
    RadonSignedMeasure.ofMeasure μ = RadonSignedMeasure.ofMeasure ν := by
  apply RadonSignedMeasure.ext
  ext s hs
  rw [RadonSignedMeasure.coe_toSignedMeasure, RadonSignedMeasure.coe_toSignedMeasure,
    RadonSignedMeasure.ofMeasure_apply hs, RadonSignedMeasure.ofMeasure_apply hs, h]

private theorem radonOfMeasure_add {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    RadonSignedMeasure.ofMeasure (μ + ν) =
      RadonSignedMeasure.ofMeasure μ + RadonSignedMeasure.ofMeasure ν := by
  apply RadonSignedMeasure.ext
  ext s hs
  rw [RadonSignedMeasure.coe_toSignedMeasure, RadonSignedMeasure.coe_toSignedMeasure,
    RadonSignedMeasure.add_apply, RadonSignedMeasure.ofMeasure_apply hs,
    RadonSignedMeasure.ofMeasure_apply hs, RadonSignedMeasure.ofMeasure_apply hs,
    measureReal_add_apply]

private theorem radonOfMeasure_smul {X : Type*} [MeasurableSpace X] {c : ℝ} (hc : 0 ≤ c)
    (μ : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure (ENNReal.ofReal c • μ)] :
    c • RadonSignedMeasure.ofMeasure μ =
      RadonSignedMeasure.ofMeasure (ENNReal.ofReal c • μ) := by
  apply RadonSignedMeasure.ext
  ext s hs
  rw [RadonSignedMeasure.coe_toSignedMeasure, RadonSignedMeasure.coe_toSignedMeasure,
    RadonSignedMeasure.smul_apply, RadonSignedMeasure.ofMeasure_apply hs,
    RadonSignedMeasure.ofMeasure_apply hs, measureReal_def, measureReal_def, _root_.smul_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

private theorem radonOfMeasure_inj {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : RadonSignedMeasure.ofMeasure μ = RadonSignedMeasure.ofMeasure ν) : μ = ν := by
  ext s hs
  have hr : μ.real s = ν.real s := by
    have := congrArg (fun τ : RadonSignedMeasure X ↦ τ s) h
    simpa [RadonSignedMeasure.ofMeasure_apply hs] using this
  rwa [measureReal_def, measureReal_def, ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top μ s) (measure_ne_top ν s)] at hr

private theorem radonPosPart_eq_self_of_nonneg {X : Type*} [MeasurableSpace X]
    {ρ : RadonSignedMeasure X} (hρ : 0 ≤ ρ) : ρ.posPart = ρ := by
  have hneg0 : ρ.toSignedMeasure.toJordanDecomposition.negPart = 0 :=
    RadonSignedMeasure.negPart_eq_zero_of_nonneg hρ
  have hneg : ρ.negPart = 0 := by
    apply RadonSignedMeasure.ext
    rw [RadonSignedMeasure.toSignedMeasure_zero]
    ext s hs
    rw [RadonSignedMeasure.coe_toSignedMeasure, RadonSignedMeasure.negPart_def,
      RadonSignedMeasure.ofMeasure_apply hs, hneg0, measureReal_zero]
    simp
  have hsub := RadonSignedMeasure.posPart_sub_negPart ρ
  rwa [hneg, sub_zero] at hsub

private theorem radonNorm_zero_univ_eq {X : Type*} [MeasurableSpace X] (μ : RadonSignedMeasure X)
    (h0 : μ Set.univ = 0) :
    μ.toSignedMeasure.toJordanDecomposition.posPart.real Set.univ =
        μ.toSignedMeasure.toJordanDecomposition.negPart.real Set.univ ∧
      ‖μ‖ = 2 * μ.toSignedMeasure.toJordanDecomposition.posPart.real Set.univ := by
  have hsub : μ.toSignedMeasure.toJordanDecomposition.posPart.real Set.univ -
      μ.toSignedMeasure.toJordanDecomposition.negPart.real Set.univ = 0 := by
    rw [← μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ]
    exact h0
  have heq : μ.toSignedMeasure.toJordanDecomposition.posPart.real Set.univ =
      μ.toSignedMeasure.toJordanDecomposition.negPart.real Set.univ := sub_eq_zero.1 hsub
  refine ⟨heq, ?_⟩
  rw [RadonSignedMeasure.norm_def, SignedMeasure.radonNorm_def, SignedMeasure.totalVariation,
    measureReal_add_apply, heq, two_mul]

private def dmoCone {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) :
    Set (WeakDual ℝ C(X, ℝ)) :=
  {φ | ∃ (c : ℝ) (p q : ProbabilityMeasure X), 0 ≤ c ∧ r p q ∧
    φ = c • (probWeakDual p - probWeakDual q)}

private theorem dmoCone_convex {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop}
    (hpre : IsPreorderOn Set.univ r) (haff : IsAffineOn Set.univ r) [Nonempty X] :
    Convex ℝ (dmoCone r) := by
  rw [convex_iff_forall_pos]
  rintro φ₁ ⟨c₁, p₁, q₁, hc₁, hpq₁, rfl⟩ φ₂ ⟨c₂, p₂, q₂, hc₂, hpq₂, rfl⟩ a b ha hb _
  let d₁ : ℝ := a * c₁
  let d₂ : ℝ := b * c₂
  have hd₁ : 0 ≤ d₁ := mul_nonneg ha.le hc₁
  have hd₂ : 0 ≤ d₂ := mul_nonneg hb.le hc₂
  let d : ℝ := d₁ + d₂
  rcases eq_or_lt_of_le (add_nonneg hd₁ hd₂) with hd0 | hd_pos
  · have hd₁0 : d₁ = 0 := by linarith
    have hd₂0 : d₂ = 0 := by linarith
    refine ⟨0, diracProba (Classical.arbitrary X), diracProba (Classical.arbitrary X),
      le_rfl, hpre.refl (mem_univ _), ?_⟩
    simp only [smul_smul]
    change d₁ • (probWeakDual p₁ - probWeakDual q₁) +
      d₂ • (probWeakDual p₂ - probWeakDual q₂) = 0 • _
    rw [hd₁0, hd₂0, zero_smul, zero_smul, add_zero, zero_smul]
  · let t : ℝ := d₂ / d
    have ht0 : 0 ≤ t := div_nonneg hd₂ hd_pos.le
    have ht1 : t ≤ 1 := (div_le_one hd_pos).2 (by linarith)
    let p : ProbabilityMeasure X := probMix p₁ p₂ ht0 ht1
    let q : ProbabilityMeasure X := probMix q₁ q₂ ht0 ht1
    have hpq : r p q :=
      basiclemma_both univ_isProbConvex hpre haff.isWeaklyAffineOn
        (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _) ht0 ht1 hpq₁ hpq₂
    refine ⟨d, p, q, hd_pos.le, hpq, ?_⟩
    have hp_eq : probWeakDual p = (1 - t) • probWeakDual p₁ + t • probWeakDual p₂ :=
      probWeakDual_probMix p₁ p₂ ht0 ht1
    have hq_eq : probWeakDual q = (1 - t) • probWeakDual q₁ + t • probWeakDual q₂ :=
      probWeakDual_probMix q₁ q₂ ht0 ht1
    have h1t : d * (1 - t) = d₁ := by dsimp [t, d]; field_simp [hd_pos.ne']; ring
    have h2t : d * t = d₂ := mul_div_cancel₀ d₂ hd_pos.ne'
    simp only [smul_smul]
    change d₁ • (probWeakDual p₁ - probWeakDual q₁) +
      d₂ • (probWeakDual p₂ - probWeakDual q₂) = d • (probWeakDual p - probWeakDual q)
    rw [hp_eq, hq_eq]
    refine DFunLike.ext _ _ fun f ↦ ?_
    rw [weakDual_add_apply, weakDual_smul_apply, weakDual_smul_apply, weakDual_smul_apply,
      weakDual_sub_apply, weakDual_sub_apply, weakDual_sub_apply,
      weakDual_add_apply, weakDual_add_apply, weakDual_smul_apply, weakDual_smul_apply,
      weakDual_smul_apply, weakDual_smul_apply]
    calc d₁ * (probWeakDual p₁ f - probWeakDual q₁ f) +
        d₂ * (probWeakDual p₂ f - probWeakDual q₂ f)
        = d * (1 - t) * (probWeakDual p₁ f - probWeakDual q₁ f) +
          d * t * (probWeakDual p₂ f - probWeakDual q₂ f) := by rw [h1t, h2t]
      _ = d * (((1 - t) * probWeakDual p₁ f + t * probWeakDual p₂ f) -
          ((1 - t) * probWeakDual q₁ f + t * probWeakDual q₂ f)) := by ring

private theorem dmoCone_inter_closedBall_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop}
    (hpre : IsPreorderOn Set.univ r) (haff : IsAffineOn Set.univ r)
    {R : ℝ} (hR : 0 ≤ R) :
    dmoCone r ∩ (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(X, ℝ)) R) =
      (fun z : ℝ × (ProbabilityMeasure X × ProbabilityMeasure X) ↦
        z.1 • (probWeakDual z.2.1 - probWeakDual z.2.2)) ''
        (Set.Icc (0 : ℝ) (R / 2) ×ˢ
          {z : ProbabilityMeasure X × ProbabilityMeasure X | r z.1 z.2}) := by
  ext φ
  constructor
  · rintro ⟨⟨c₀, p₀, q₀, hc₀, hpq₀, rfl⟩, hball⟩
    by_cases hφ0 : c₀ • (probWeakDual p₀ - probWeakDual q₀) = 0
    · refine ⟨(0, (p₀, p₀)), ⟨⟨le_rfl, by linarith⟩, hpre.refl (mem_univ p₀)⟩, ?_⟩
      simp [hφ0]
    have hc₀_pos : 0 < c₀ := lt_of_le_of_ne hc₀ fun h ↦ hφ0 (by simp [← h])
    let φs : StrongDual ℝ C(X, ℝ) :=
      WeakDual.toStrongDual (c₀ • (probWeakDual p₀ - probWeakDual q₀))
    let μ : RadonSignedMeasure X := signedRieszMarkovEquiv φs
    have hμ_eq : μ = c₀ • (RadonSignedMeasure.ofMeasure (p₀ : Measure X) -
        RadonSignedMeasure.ofMeasure (q₀ : Measure X)) := by
      dsimp [μ, φs, probWeakDual]
      simp only [map_smul, map_sub, StrongDual.toStrongDual_toWeakDual,
        LinearIsometryEquiv.apply_symm_apply]
    have hμ_univ : μ Set.univ = 0 := by
      rw [hμ_eq, RadonSignedMeasure.smul_apply, RadonSignedMeasure.sub_apply,
        RadonSignedMeasure.ofMeasure_apply MeasurableSet.univ,
        RadonSignedMeasure.ofMeasure_apply MeasurableSet.univ,
        probReal_univ, probReal_univ, sub_self, mul_zero]
    have ⟨hpos_neg, hnorm_eq⟩ := radonNorm_zero_univ_eq μ hμ_univ
    let μ_pos : Measure X := μ.toSignedMeasure.toJordanDecomposition.posPart
    let μ_neg : Measure X := μ.toSignedMeasure.toJordanDecomposition.negPart
    let c : ℝ := μ_pos.real Set.univ
    have hμ_norm_le : ‖μ‖ ≤ R := by
      dsimp [μ]
      rw [LinearIsometryEquiv.norm_map]
      simpa [φs, Metric.mem_closedBall, dist_zero_right] using hball
    have hμ_ne0 : μ ≠ 0 := fun h ↦ hφ0 <| WeakDual.toStrongDual.injective
      ((signedRieszMarkovEquiv (K := X)).injective (by simpa [μ, φs] using h))
    have hc_pos : 0 < c := by
      have hn : 0 < ‖μ‖ := norm_pos_iff.2 hμ_ne0
      dsimp [c, μ_pos]; linarith [hnorm_eq]
    have hc_le : c ≤ R / 2 := by dsimp [c, μ_pos]; linarith [hnorm_eq]
    have hofc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc_pos).ne'
    have hp_prob : IsProbabilityMeasure ((ENNReal.ofReal c)⁻¹ • μ_pos) := ⟨by
      rw [_root_.smul_apply, smul_eq_mul, ← ofReal_measureReal_eq μ_pos Set.univ]
      exact ENNReal.inv_mul_cancel hofc_ne0 ENNReal.ofReal_ne_top⟩
    have hq_prob : IsProbabilityMeasure ((ENNReal.ofReal c)⁻¹ • μ_neg) := ⟨by
      rw [_root_.smul_apply, smul_eq_mul, ← ofReal_measureReal_eq μ_neg Set.univ, ← hpos_neg]
      exact ENNReal.inv_mul_cancel hofc_ne0 ENNReal.ofReal_ne_top⟩
    let p : ProbabilityMeasure X := ⟨(ENNReal.ofReal c)⁻¹ • μ_pos, hp_prob⟩
    let q : ProbabilityMeasure X := ⟨(ENNReal.ofReal c)⁻¹ • μ_neg, hq_prob⟩
    have hcp_meas : ENNReal.ofReal c • (p : Measure X) = μ_pos := by
      change ENNReal.ofReal c • ((ENNReal.ofReal c)⁻¹ • μ_pos) = μ_pos
      rw [smul_smul, ENNReal.mul_inv_cancel hofc_ne0 ENNReal.ofReal_ne_top, one_smul]
    have hcq_meas : ENNReal.ofReal c • (q : Measure X) = μ_neg := by
      change ENNReal.ofReal c • ((ENNReal.ofReal c)⁻¹ • μ_neg) = μ_neg
      rw [smul_smul, ENNReal.mul_inv_cancel hofc_ne0 ENNReal.ofReal_ne_top, one_smul]
    have : IsFiniteMeasure (ENNReal.ofReal c • (p : Measure X)) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    have : IsFiniteMeasure (ENNReal.ofReal c • (q : Measure X)) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    have : IsFiniteMeasure (ENNReal.ofReal c₀ • (p₀ : Measure X)) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    have : IsFiniteMeasure (ENNReal.ofReal c₀ • (q₀ : Measure X)) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    have hφ_eq : c • (probWeakDual p - probWeakDual q) =
        c₀ • (probWeakDual p₀ - probWeakDual q₀) := by
      apply WeakDual.toStrongDual.injective
      apply (signedRieszMarkovEquiv (K := X)).injective
      change signedRieszMarkovEquiv
        (WeakDual.toStrongDual (c • (probWeakDual p - probWeakDual q))) = μ
      dsimp [probWeakDual]
      simp only [map_smul, map_sub, StrongDual.toStrongDual_toWeakDual,
        LinearIsometryEquiv.apply_symm_apply]
      rw [smul_sub, radonOfMeasure_smul hc_pos.le, radonOfMeasure_smul hc_pos.le,
        radonOfMeasure_congr hcp_meas, radonOfMeasure_congr hcq_meas,
        ← RadonSignedMeasure.posPart_def, ← RadonSignedMeasure.negPart_def,
        RadonSignedMeasure.posPart_sub_negPart]
    have hμ_le : μ ≤ c₀ • RadonSignedMeasure.ofMeasure (p₀ : Measure X) := by
      rw [hμ_eq, smul_sub]
      exact sub_le_self _ (smul_nonneg hc₀_pos.le (RadonSignedMeasure.ofMeasure_nonneg _))
    have hpos_le : μ.posPart ≤ c₀ • RadonSignedMeasure.ofMeasure (p₀ : Measure X) :=
      RadonSignedMeasure.posPart_le_of_le
        (smul_nonneg hc₀_pos.le (RadonSignedMeasure.ofMeasure_nonneg _)) hμ_le
    let ρ : RadonSignedMeasure X :=
      c₀ • RadonSignedMeasure.ofMeasure (p₀ : Measure X) - μ.posPart
    have hρ0 : 0 ≤ ρ := sub_nonneg.2 hpos_le
    let ν : Measure X := ρ.toSignedMeasure.toJordanDecomposition.posPart
    have hρ_eq : ρ = RadonSignedMeasure.ofMeasure ν :=
      (radonPosPart_eq_self_of_nonneg hρ0).symm.trans (RadonSignedMeasure.posPart_def ρ)
    have hp_sum : ENNReal.ofReal c₀ • (p₀ : Measure X) =
        ENNReal.ofReal c • (p : Measure X) + ν := by
      apply radonOfMeasure_inj
      rw [radonOfMeasure_add, ← radonOfMeasure_smul hc₀_pos.le, ← hρ_eq,
        radonOfMeasure_congr hcp_meas, ← RadonSignedMeasure.posPart_def]
      dsimp [ρ]; abel
    have hq_sum : ENNReal.ofReal c₀ • (q₀ : Measure X) =
        ENNReal.ofReal c • (q : Measure X) + ν := by
      apply radonOfMeasure_inj
      rw [radonOfMeasure_add, ← radonOfMeasure_smul hc₀_pos.le, ← hρ_eq,
        radonOfMeasure_congr hcq_meas, ← RadonSignedMeasure.negPart_def]
      have hρq : ρ = c₀ • RadonSignedMeasure.ofMeasure (q₀ : Measure X) - μ.negPart := by
        dsimp [ρ]
        have h1 := (RadonSignedMeasure.posPart_sub_negPart μ).trans hμ_eq
        rw [smul_sub] at h1; exact sub_eq_sub_iff_sub_eq_sub.1 h1.symm
      rw [hρq]; abel
    have hc_le_c0 : c + ν.real Set.univ = c₀ := by
      have h1 := congrArg (fun m : Measure X ↦ m.real Set.univ) hp_sum
      rw [measureReal_def, _root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hc₀_pos.le, ← measureReal_def, probReal_univ, mul_one,
        measureReal_add_apply, measureReal_def, _root_.smul_apply, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le, ← measureReal_def,
        probReal_univ, mul_one] at h1
      exact h1.symm
    have hpq : r p q := by
      have hcc0 : c ≤ c₀ := by linarith [measureReal_nonneg (μ := ν) (s := Set.univ)]
      rcases eq_or_lt_of_le hcc0 with heqc | hltc
      · have hν0 : ν = 0 := by
          have hreal0 : ν.real Set.univ = 0 := by linarith
          rw [← Measure.measure_univ_eq_zero, measureReal_def, ENNReal.toReal_eq_zero_iff] at *
          exact hreal0.resolve_right (measure_ne_top ν Set.univ)
        rw [hν0, add_zero, heqc] at hp_sum hq_sum
        have hofc0_ne0 : ENNReal.ofReal c₀ ≠ 0 := (ENNReal.ofReal_pos.2 hc₀_pos).ne'
        have h_eq_meas (m₀ m : ProbabilityMeasure X)
            (hm : ENNReal.ofReal c₀ • (m₀ : Measure X) = ENNReal.ofReal c₀ • (m : Measure X)) :
            m₀ = m := ProbabilityMeasure.toMeasure_injective <| by
          have hsc := congrArg ((ENNReal.ofReal c₀)⁻¹ • ·) hm
          simpa [smul_smul, ENNReal.inv_mul_cancel hofc0_ne0 ENNReal.ofReal_ne_top] using hsc
        rwa [← h_eq_meas p₀ p hp_sum, ← h_eq_meas q₀ q hq_sum]
      · have hν_real : ν.real Set.univ = c₀ - c := by linarith
        have hν_pos : 0 < c₀ - c := sub_pos.2 hltc
        have hofν_ne0 : ENNReal.ofReal (c₀ - c) ≠ 0 := (ENNReal.ofReal_pos.2 hν_pos).ne'
        have hz_prob : IsProbabilityMeasure ((ENNReal.ofReal (c₀ - c))⁻¹ • ν) := ⟨by
          rw [_root_.smul_apply, smul_eq_mul, ← ofReal_measureReal_eq ν Set.univ, hν_real]
          exact ENNReal.inv_mul_cancel hofν_ne0 ENNReal.ofReal_ne_top⟩
        let z : ProbabilityMeasure X := ⟨(ENNReal.ofReal (c₀ - c))⁻¹ • ν, hz_prob⟩
        let t : ℝ := (c₀ - c) / c₀
        have ht0 : 0 ≤ t := div_nonneg hν_pos.le hc₀_pos.le
        have ht1 : t < 1 := (div_lt_one hc₀_pos).2 (by linarith)
        have h1t : 1 - t = c / c₀ := by dsimp [t]; field_simp [hc₀_pos.ne']; ring
        have hofc0_ne0 : ENNReal.ofReal c₀ ≠ 0 := (ENNReal.ofReal_pos.2 hc₀_pos).ne'
        have hmix_eq (m₀ m : ProbabilityMeasure X)
            (hm : ENNReal.ofReal c₀ • (m₀ : Measure X) = ENNReal.ofReal c • (m : Measure X) + ν) :
            m₀ = probMix m z ht0 ht1.le := by
          apply ProbabilityMeasure.toMeasure_injective; rw [toMeasure_probMix]
          have hsc := congrArg ((ENNReal.ofReal c₀)⁻¹ • ·) hm
          simp only [smul_add, smul_smul,
            ENNReal.inv_mul_cancel hofc0_ne0 ENNReal.ofReal_ne_top, one_smul] at hsc
          rw [hsc]; congr 1
          · rw [← ENNReal.ofReal_inv_of_pos hc₀_pos,
              ← ENNReal.ofReal_mul (inv_nonneg.2 hc₀_pos.le), inv_mul_eq_div, h1t]
          · change (ENNReal.ofReal c₀)⁻¹ • ν =
              ENNReal.ofReal t • ((ENNReal.ofReal (c₀ - c))⁻¹ • ν)
            rw [smul_smul, ← ENNReal.ofReal_inv_of_pos hν_pos,
              ← ENNReal.ofReal_inv_of_pos hc₀_pos, ← ENNReal.ofReal_mul ht0]
            congr 1; dsimp [t]; field_simp [hc₀_pos.ne', hν_pos.ne']
        rw [hmix_eq p₀ p hp_sum, hmix_eq q₀ q hq_sum] at hpq₀
        exact ((isAffineOn_iff Set.univ r).1 haff (mem_univ p) (mem_univ q) (mem_univ z)
          ht0 ht1).2 hpq₀
    exact ⟨(c, (p, q)), ⟨⟨hc_pos.le, hc_le⟩, hpq⟩, hφ_eq⟩
  · rintro ⟨⟨t, ⟨p, q⟩⟩, ⟨⟨ht0, htR⟩, hpq⟩, rfl⟩
    refine ⟨⟨t, p, q, ht0, hpq, rfl⟩, ?_⟩
    rw [mem_preimage, Metric.mem_closedBall, dist_zero_right, map_smul, map_sub,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    have htri : ‖WeakDual.toStrongDual (probWeakDual p) -
        WeakDual.toStrongDual (probWeakDual q)‖ ≤ 2 := by
      calc ‖WeakDual.toStrongDual (probWeakDual p) - WeakDual.toStrongDual (probWeakDual q)‖
        ≤ ‖WeakDual.toStrongDual (probWeakDual p)‖ +
            ‖WeakDual.toStrongDual (probWeakDual q)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_toStrongDual_probWeakDual, norm_toStrongDual_probWeakDual]
        _ = 2 := by norm_num
    calc t * ‖WeakDual.toStrongDual (probWeakDual p) - WeakDual.toStrongDual (probWeakDual q)‖
      ≤ t * 2 := by gcongr
      _ ≤ (R / 2) * 2 := by gcongr
      _ = R := by ring

private theorem dmoCone_isClosed {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop}
    (hpre : IsPreorderOn Set.univ r) (hcont : IsWeaklyContinuous r) (haff : IsAffineOn Set.univ r)
    [Nonempty X] : IsClosed (dmoCone r) := by
  have hcomp_prob : CompactSpace (ProbabilityMeasure X) := compactSpace_probabilityMeasure X
  refine (dmoCone_convex hpre haff).isClosed_iff_forall_isClosed_inter_closedBall.2 fun R ↦ ?_
  rcases lt_or_ge R 0 with hR | hR
  · rw [Metric.closedBall_eq_empty.2 hR, preimage_empty, inter_empty]; exact isClosed_empty
  · rw [dmoCone_inter_closedBall_eq hpre haff hR]
    have hK1 : IsCompact (Set.Icc (0 : ℝ) (R / 2)) := isCompact_Icc
    have hK2 : IsCompact {z : ProbabilityMeasure X × ProbabilityMeasure X | r z.1 z.2} :=
      ((isWeaklyContinuous_iff r).1 hcont).isCompact
    have hcont_map : Continuous (fun z : ℝ × (ProbabilityMeasure X × ProbabilityMeasure X) ↦
        z.1 • (probWeakDual z.2.1 - probWeakDual z.2.2)) :=
      continuous_fst.smul ((continuous_probWeakDual.comp (continuous_fst.comp continuous_snd)).sub
        (continuous_probWeakDual.comp (continuous_snd.comp continuous_snd)))
    exact ((hK1.prod hK2).image hcont_map).isClosed

private theorem sub_notMem_dmoCone {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop}
    (hpre : IsPreorderOn Set.univ r) (haff : IsAffineOn Set.univ r)
    {p q : ProbabilityMeasure X} (hpq : ¬ r p q) :
    probWeakDual p - probWeakDual q ∉ dmoCone r := by
  rintro ⟨c, p', q', hc0, hpq', h_eq⟩
  have : IsFiniteMeasure (ENNReal.ofReal c • (p' : Measure X)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal c • (q' : Measure X)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hmeas_eq : (p : Measure X) + ENNReal.ofReal c • (q' : Measure X) =
      (q : Measure X) + ENNReal.ofReal c • (p' : Measure X) := by
    apply radonOfMeasure_inj
    rw [radonOfMeasure_add, radonOfMeasure_add, ← radonOfMeasure_smul hc0,
      ← radonOfMeasure_smul hc0]
    have h1 := congrArg (fun φ ↦ signedRieszMarkovEquiv (WeakDual.toStrongDual φ)) h_eq
    dsimp [probWeakDual] at h1
    simp only [map_smul, map_sub, StrongDual.toStrongDual_toWeakDual,
      LinearIsometryEquiv.apply_symm_apply] at h1
    rw [smul_sub] at h1
    exact (sub_eq_sub_iff_add_eq_add.1 h1).trans (add_comm _ _)
  have h1c_pos : 0 < 1 + c := by linarith
  let t : ℝ := c / (1 + c)
  have ht0 : 0 ≤ t := div_nonneg hc0 h1c_pos.le
  have ht1 : t < 1 := (div_lt_one h1c_pos).2 (by linarith)
  have h1t : 1 - t = (1 + c)⁻¹ := by dsimp [t]; field_simp [h1c_pos.ne']; ring
  have hmix_eq : probMix p q' ht0 ht1.le = probMix q p' ht0 ht1.le := by
    apply ProbabilityMeasure.toMeasure_injective; rw [toMeasure_probMix, toMeasure_probMix]
    have hsc := congrArg ((ENNReal.ofReal (1 + c))⁻¹ • ·) hmeas_eq
    simp only [smul_add, smul_smul] at hsc
    rw [← ENNReal.ofReal_inv_of_pos h1c_pos, ← h1t] at hsc
    have hmul : ENNReal.ofReal (1 - t) * ENNReal.ofReal c = ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_mul (sub_nonneg.2 ht1.le), h1t, inv_mul_eq_div]
    rwa [hmul] at hsc
  have h_mix_r : r (probMix p q' ht0 ht1.le) (probMix q q' ht0 ht1.le) := by
    rw [hmix_eq]
    exact basiclemma_left hpre haff.isWeaklyAffineOn (mem_univ p') (mem_univ q') (mem_univ q)
      ht0 ht1.le hpq'
  exact hpq (((isAffineOn_iff Set.univ r).1 haff (mem_univ p) (mem_univ q) (mem_univ q')
    ht0 ht1).2 h_mix_r)

/-- **Dubra–Maccheroni–Ok Expected Multi-Utility Theorem**: on a compact Borel metric space `X`,
a preorder `r` on `ProbabilityMeasure X` admits a continuous Bernoulli multi-utility if and only if
`r` is weakly continuous and affine. -/
theorem dmo_expected_multi_utility {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop}
    (hpre : IsPreorderOn Set.univ r) :
    (∃ 𝒰 : Set C(X, ℝ),
      IsBernoulliMultiUtilityOn Set.univ r ((fun f : C(X, ℝ) ↦ (f : X → ℝ)) '' 𝒰)) ↔
      IsWeaklyContinuous r ∧ IsAffineOn Set.univ r := by
  constructor
  · rintro ⟨𝒰, h𝒰⟩
    refine ⟨?_, h𝒰.isAffineOn univ_isProbConvex⟩
    rw [isWeaklyContinuous_iff]
    have hset : {z : ProbabilityMeasure X × ProbabilityMeasure X | r z.1 z.2} =
        ⋂ u ∈ 𝒰, {z : ProbabilityMeasure X × ProbabilityMeasure X |
          ∫ x, u x ∂(z.2 : Measure X) ≤ ∫ x, u x ∂(z.1 : Measure X)} := by
      ext ⟨p, q⟩
      simp only [mem_ofPred_eq, mem_iInter]
      rw [(isBernoulliMultiUtilityOn_iff _ _ _).1 h𝒰 |>.2.2 p (mem_univ p) q (mem_univ q)]
      simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rw [hset]
    refine isClosed_biInter fun u _ ↦ ?_
    have hc : Continuous fun p : ProbabilityMeasure X ↦ ∫ x, u x ∂(p : Measure X) :=
      ProbabilityMeasure.continuous_integral_continuousMap u
    exact isClosed_le (hc.comp continuous_snd) (hc.comp continuous_fst)
  · rintro ⟨hcont, haff⟩
    rcases isEmpty_or_nonempty X with h_emp | _
    · refine ⟨∅, ?_⟩
      rw [isBernoulliMultiUtilityOn_iff]
      refine ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun p _ ↦
        False.elim (h_emp.elim p.nonempty.some)⟩
    have h0C : (0 : WeakDual ℝ C(X, ℝ)) ∈ dmoCone r :=
      ⟨0, diracProba (Classical.arbitrary X), diracProba (Classical.arbitrary X), le_rfl,
        hpre.refl (mem_univ _), by simp⟩
    have hC_conv : Convex ℝ (dmoCone r) := dmoCone_convex hpre haff
    have hC_closed : IsClosed (dmoCone r) := dmoCone_isClosed hpre hcont haff
    let 𝒰 : Set C(X, ℝ) :=
      {v : C(X, ℝ) | ∀ p' q' : ProbabilityMeasure X, r p' q' →
        ∫ x, v x ∂(p' : Measure X) ≥ ∫ x, v x ∂(q' : Measure X)}
    refine ⟨𝒰, ?_⟩
    rw [isBernoulliMultiUtilityOn_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨v, _, rfl⟩; exact v.continuous.measurable
    · rintro _ ⟨v, _, rfl⟩ p _; exact (ContinuousMap.equivBoundedOfCompact X ℝ v).integrable _
    · intro p _ q _
      constructor
      · intro hpq _ ⟨v, hv, huv⟩; subst huv; exact hv p q hpq
      · intro hint
        by_contra hpq
        let _lc : LocallyConvexSpace ℝ (WeakDual ℝ C(X, ℝ)) := WeakBilin.locallyConvexSpace
        obtain ⟨l, a, hCa, hla⟩ :=
          geometric_hahn_banach_closed_point hC_conv hC_closed (sub_notMem_dmoCone hpre haff hpq)
        have ha_pos : 0 < a := by simpa using hCa 0 h0C
        have hC_nonpos : ∀ φ ∈ dmoCone r, l φ ≤ 0 := by
          intro φ hφ; by_contra hpos; rw [not_le] at hpos
          let c : ℝ := (a + 1) / l φ
          have hc_pos : 0 < c := div_pos (by linarith) hpos
          have hcφ : c • φ ∈ dmoCone r := by
            rcases hφ with ⟨c', p', q', hc', hpq', rfl⟩
            exact ⟨c * c', p', q', mul_nonneg hc_pos.le hc', hpq', smul_smul _ _ _⟩
          have hlt := hCa (c • φ) hcφ; rw [l.map_smul, smul_eq_mul] at hlt
          have heq : c * l φ = a + 1 := by dsimp [c]; field_simp [hpos.ne']
          linarith
        obtain ⟨u, hu⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ C(X, ℝ)) l
        let v : C(X, ℝ) := -u
        have hl_eval (m₁ m₂ : ProbabilityMeasure X) :
            l (probWeakDual m₁ - probWeakDual m₂) =
              ∫ x, u x ∂(m₁ : Measure X) - ∫ x, u x ∂(m₂ : Measure X) := by
          rw [← hu]; change (probWeakDual m₁ - probWeakDual m₂) u = _
          rw [weakDual_sub_apply, probWeakDual_apply, probWeakDual_apply]
        have hv_int (m : ProbabilityMeasure X) :
            ∫ x, v x ∂(m : Measure X) = - ∫ x, u x ∂(m : Measure X) := by
          change ∫ x, -(u x) ∂(m : Measure X) = _; exact integral_neg (fun x ↦ u x)
        have hv_mem : v ∈ 𝒰 := by
          intro p' q' hpq'
          have hle0 := hC_nonpos (probWeakDual p' - probWeakDual q')
            ⟨1, p', q', zero_le_one, hpq', by simp⟩
          rw [hl_eval p' q'] at hle0; rw [hv_int p', hv_int q']; linarith
        have hsep : ∫ x, v x ∂(p : Measure X) < ∫ x, v x ∂(q : Measure X) := by
          have hpos_diff : 0 < ∫ x, u x ∂(p : Measure X) - ∫ x, u x ∂(q : Measure X) := by
            linarith [hl_eval p q]
          rw [hv_int p, hv_int q]; linarith
        have hge := hint v ⟨v, hv_mem, rfl⟩; linarith

end DMO

end Papers.arxiv_2104_11205
