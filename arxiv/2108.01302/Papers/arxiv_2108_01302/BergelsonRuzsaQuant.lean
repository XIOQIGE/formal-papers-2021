module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr Neighborhoods in
   Generalized Difference Sets", arXiv:2108.01302, https://arxiv.org/abs/2108.01302, DOI:
   https://doi.org/10.37236/10622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Additive.Corner.Roth
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Papers.arxiv_2108_01302.BohrNeighborhood

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2108_01302.GroupRotation
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Quantitative Bergelson–Ruzsa Bohr Extraction on Monothetic Compact Rotations

Formalization of the quantitative Bohr neighborhood extraction from three-fold Haar convolutions
on monothetic compact abelian groups for John T. Griesmer,
*Bohr neighborhoods in generalized difference sets*
(`BohrNhoodsGeneralDiffs.tex`, lines 79–81).

## Main declarations

* `bergelsonRuzsaRank`, `bergelsonRuzsaRank_def`
* `bergelsonRuzsaRadius`, `bergelsonRuzsaRadius_def`, `bergelsonRuzsaRadius_pos`
* `tripleHaarConv`, `tripleHaarConv_def`, `tripleHaarConv_zero_ge`
* `exists_bohrSet_support_tripleHaarConv`
* `exists_bohrSet_bergelsonRuzsa_of_tripleHaarConv`
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2108_01302

/-! ### 1. Quantitative Bergelson–Ruzsa Rank and Radius -/

section QuantitativeParameters

private def brCornerN (δ : ℝ) : ℕ :=
  max 1 (cornersTheoremBound (δ / 36))

private def brLowerConst (δ : ℝ) : ℝ :=
  δ ^ 4 / (64 * (brCornerN δ : ℝ) ^ 4)

private def brCoeffBound (r s : ℤ) : ℝ :=
  Real.sqrt ((r.natAbs : ℝ) * (s.natAbs : ℝ)) + 1

private def brEta (r s : ℤ) (δ : ℝ) : ℝ :=
  brLowerConst δ / (6 * brCoeffBound r s)

/-- Explicit quantitative Bohr rank $d(r, s, \delta)$ in the Bergelson–Ruzsa theorem on
monothetic compact rotations (`\label{thm:BergelsonRuzsa}`). -/
def bergelsonRuzsaRank (r s : ℤ) (δ : ℝ) : ℕ :=
  ⌊(1 / brEta r s δ) ^ 2⌋₊ + 1

theorem bergelsonRuzsaRank_def (r s : ℤ) (δ : ℝ) :
    bergelsonRuzsaRank r s δ =
      ⌊(1 / (δ ^ 4 / (64 * (max 1 (cornersTheoremBound (δ / 36)) : ℝ) ^ 4) /
        (6 * (Real.sqrt ((r.natAbs : ℝ) * (s.natAbs : ℝ)) + 1)))) ^ 2⌋₊ +
        1 := by
  rw [bergelsonRuzsaRank, brEta, brLowerConst, brCornerN, brCoeffBound, Nat.cast_max, Nat.cast_one]

/-- Explicit quantitative Bohr radius $\varepsilon(r, s, t, \delta)$ in the Bergelson–Ruzsa
theorem on monothetic compact rotations (`\label{thm:BergelsonRuzsa}`). -/
def bergelsonRuzsaRadius (r s t : ℤ) (δ : ℝ) : ℝ :=
  intBohrScaleRadius t (brLowerConst δ / (3 * brCoeffBound r s))

theorem bergelsonRuzsaRadius_def (r s t : ℤ) (δ : ℝ) :
    bergelsonRuzsaRadius r s t δ =
      intBohrScaleRadius t
        (δ ^ 4 / (64 * (max 1 (cornersTheoremBound (δ / 36)) : ℝ) ^ 4) /
          (3 * (Real.sqrt ((r.natAbs : ℝ) * (s.natAbs : ℝ)) + 1))) := by
  rw [bergelsonRuzsaRadius, brLowerConst, brCornerN, brCoeffBound, Nat.cast_max, Nat.cast_one]

private lemma brCornerN_pos (δ : ℝ) : 0 < brCornerN δ :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private lemma brLowerConst_pos {δ : ℝ} (hδ : 0 < δ) : 0 < brLowerConst δ := by
  have hN : (0 : ℝ) < (brCornerN δ : ℝ) := Nat.cast_pos.mpr (brCornerN_pos δ)
  dsimp only [brLowerConst]
  positivity

private lemma brCoeffBound_ge_one (r s : ℤ) : 1 ≤ brCoeffBound r s := by
  dsimp only [brCoeffBound]
  linarith [Real.sqrt_nonneg ((r.natAbs : ℝ) * (s.natAbs : ℝ))]

private lemma brCoeffBound_pos (r s : ℤ) : 0 < brCoeffBound r s :=
  lt_of_lt_of_le zero_lt_one (brCoeffBound_ge_one r s)

private lemma brEta_pos (r s : ℤ) {δ : ℝ} (hδ : 0 < δ) : 0 < brEta r s δ :=
  div_pos (brLowerConst_pos hδ) (mul_pos (by norm_num) (brCoeffBound_pos r s))

/-- For nonzero integer weight `t` and positive density `δ > 0`, the quantitative
Bergelson–Ruzsa Bohr radius `bergelsonRuzsaRadius r s t δ` is strictly positive. -/
theorem bergelsonRuzsaRadius_pos {r s t : ℤ} {δ : ℝ} (ht : t ≠ 0) (hδ : 0 < δ) :
    0 < bergelsonRuzsaRadius r s t δ :=
  intBohrScaleRadius_pos ht
    (div_pos (brLowerConst_pos hδ) (mul_pos (by norm_num) (brCoeffBound_pos r s)))

end QuantitativeParameters

/-! ### 2. Triple Haar Convolution and Corners Theorem Lower Bound -/

section TripleHaarConvolution

/-- Three-fold Haar convolution
$$\Phi(z) = \int_K \int_K \int_K f(k + t s_1)\, f(k + t s_2)\,
  f(k + z - r s_1 - s s_2)\, dm(s_2)\, dm(s_1)\, dm(k)$$
for weights `r, s, t : ℤ` and `f : K → ℝ`. -/
@[expose] def tripleHaarConv {K : Type*} [AddCommGroup K] [MeasurableSpace K]
    (m : Measure K) (f : K → ℝ) (r s t : ℤ) (z : K) : ℝ :=
  ∫ k : K, ∫ s₁ : K, ∫ s₂ : K,
    f (k + t • s₁) * f (k + t • s₂) * f (k + z - r • s₁ - s • s₂) ∂m ∂m ∂m

theorem tripleHaarConv_def {K : Type*} [AddCommGroup K] [MeasurableSpace K]
    (m : Measure K) (f : K → ℝ) (r s t : ℤ) (z : K) :
    tripleHaarConv m f r s t z =
      ∫ k : K, ∫ s₁ : K, ∫ s₂ : K,
        f (k + t • s₁) * f (k + t • s₂) * f (k + z - r • s₁ - s • s₂) ∂m ∂m ∂m := rfl

private lemma integrable_of_nonneg_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hm : Measurable g) (hnn : ∀ x, 0 ≤ g x)
    {C : ℝ} (hbd : ∀ x, g x ≤ C) : Integrable g μ :=
  Integrable.of_bound hm.aestronglyMeasurable (max 0 C) (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]; exact (hbd x).trans (le_max_right 0 C))

private lemma ofReal_integral_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {g : α → ℝ} (hg : Integrable g μ) :
    ((∫ x : α, g x ∂μ : ℝ) : ℂ) = ∫ x : α, (g x : ℂ) ∂μ := by
  simpa only [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hg).symm

private lemma tripleHaarConv_zero_eq {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableAdd₂ K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {f : K → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ k, f k ∈ Set.Icc 0 1)
    {r s t : ℤ} (hrst : r + s + t = 0) :
    tripleHaarConv m f r s t 0 =
      ∫ u : K, ∫ w : K, f u * f (u - t • w) * f (u + s • w) ∂m ∂m := by
  have _ : m.IsNegInvariant :=
    Measure.isNegInvariant_of_isAddHaarMeasure_of_isFiniteMeasure m
  have hjoint : Integrable
      (fun p : K × K ↦ ∫ s₂ : K,
        f (p.1 + t • p.2) * f (p.1 + t • s₂) * f (p.1 - r • p.2 - s • s₂) ∂m)
      (m.prod m) := by
    have hm : Measurable (fun q : (K × K) × K ↦
        f (q.1.1 + t • q.1.2) * f (q.1.1 + t • q.2) * f (q.1.1 - r • q.1.2 - s • q.2)) :=
      ((hf_meas.comp (measurable_fst.fst.add
          ((continuous_zsmul t).measurable.comp measurable_fst.snd))).mul
        (hf_meas.comp (measurable_fst.fst.add
          ((continuous_zsmul t).measurable.comp measurable_snd)))).mul
        (hf_meas.comp ((measurable_fst.fst.sub
          ((continuous_zsmul r).measurable.comp measurable_fst.snd)).sub
          ((continuous_zsmul s).measurable.comp measurable_snd)))
    refine integrable_of_nonneg_le (C := 1)
      (hm.stronglyMeasurable.integral_prod_right' (ν := m)).measurable
      (fun _ ↦ integral_nonneg fun _ ↦
        mul_nonneg (mul_nonneg (hf_mem _).1 (hf_mem _).1) (hf_mem _).1)
      (fun _ ↦ (integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦
          mul_nonneg (mul_nonneg (hf_mem _).1 (hf_mem _).1) (hf_mem _).1)
        (integrable_const _) (Eventually.of_forall fun _ ↦
          ((mul_le_of_le_one_right (mul_nonneg (hf_mem _).1 (hf_mem _).1) (hf_mem _).2).trans
            (mul_le_of_le_one_left (hf_mem _).1 (hf_mem _).2)).trans (hf_mem _).2)).trans
        (by simp))
  calc tripleHaarConv m f r s t 0
      = ∫ k : K, ∫ s₁ : K, ∫ s₂ : K,
          f (k + t • s₁) * f (k + t • s₂) * f (k - r • s₁ - s • s₂) ∂m ∂m ∂m := by
        simp only [tripleHaarConv_def, add_zero]
    _ = ∫ s₁ : K, ∫ k : K, ∫ s₂ : K,
          f (k + t • s₁) * f (k + t • s₂) * f (k - r • s₁ - s • s₂) ∂m ∂m ∂m :=
        integral_integral_swap hjoint
    _ = ∫ s₁ : K, ∫ u : K, ∫ w : K, f u * f (u - t • w) * f (u + s • w) ∂m ∂m ∂m := by
        refine integral_congr_ae (Eventually.of_forall fun s₁ ↦ ?_)
        dsimp only
        rw [(integral_add_right_eq_self (μ := m) (fun k : K ↦ ∫ s₂ : K,
          f (k + t • s₁) * f (k + t • s₂) * f (k - r • s₁ - s • s₂) ∂m) (-(t • s₁))).symm]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        dsimp only; let eNeg : K ≃ᵐ K := (Homeomorph.neg K).toMeasurableEquiv
        have hmpNeg : MeasurePreserving eNeg m m := Measure.measurePreserving_neg m
        rw [← integral_add_left_eq_self (μ := m)
              (fun w : K ↦ f u * f (u - t • w) * f (u + s • w)) s₁,
            ← hmpNeg.integral_comp'
              (fun w : K ↦ f u * f (u - t • (s₁ + w)) * f (u + s • (s₁ + w)))]
        refine integral_congr_ae (Eventually.of_forall fun s₂ ↦ ?_)
        have ha1 : u + -(t • s₁) + t • s₁ = u := by abel
        have ha2 : u + -(t • s₁) + t • s₂ = u - t • (s₁ + -s₂) := by rw [smul_add, smul_neg]; abel
        have ha3 : u + -(t • s₁) - r • s₁ - s • s₂ = u + s • (s₁ + -s₂) := by
          have ht_eq : t = -r - s := by omega
          rw [ht_eq, sub_smul, neg_smul, smul_add, smul_neg]; abel
        change f (u + -(t • s₁) + t • s₁) * f (u + -(t • s₁) + t • s₂) *
            f (u + -(t • s₁) - r • s₁ - s • s₂) =
          f u * f (u - t • (s₁ + -s₂)) * f (u + s • (s₁ + -s₂))
        rw [ha1, ha2, ha3]
    _ = ∫ u : K, ∫ w : K, f u * f (u - t • w) * f (u + s • w) ∂m ∂m := by
        simp only [integral_const, probReal_univ, one_smul]

private lemma integral_nsmul_le {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableAdd₂ K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {ρ : ℤ →+ K} (hρ : DenseRange ρ) {h : ℕ} (hh : 1 ≤ h)
    {g : K → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    {M : ℝ} (hg_bd : ∀ x, g x ≤ M) :
    ∫ y : K, g ((h : ℤ) • y) ∂m ≤ (h : ℝ) * ∫ w : K, g w ∂m := by
  let φ : K → K := fun y ↦ (h : ℤ) • y
  have hφ_cont : Continuous φ := continuous_zsmul (h : ℤ)
  let H : Set K := Set.range φ
  have hH_closed : IsClosed H := (isCompact_range hφ_cont).isClosed
  have hH_meas : MeasurableSet H := hH_closed.measurableSet
  have hH_add : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x + y, smul_add _ _ _⟩
  have hH_neg : ∀ a ∈ H, -a ∈ H := by rintro _ ⟨x, rfl⟩; exact ⟨-x, smul_neg _ _⟩
  let U : Set K := ⋃ j ∈ Finset.range h, (ρ (j : ℤ) +ᵥ H)
  have hU_closed : IsClosed U :=
    isClosed_biUnion_finset (s := Finset.range h) fun j _ ↦
      (Homeomorph.addLeft (ρ (j : ℤ))).isClosed_image.mpr hH_closed
  have hU_univ : U = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hsub : Set.range ρ ⊆ U := by
      rintro _ ⟨n, rfl⟩
      have hh_pos : (0 : ℤ) < (h : ℤ) := Int.natCast_pos.mpr hh
      let j : ℕ := (n % (h : ℤ)).toNat
      have hj_coe : (j : ℤ) = n % (h : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg n hh_pos.ne')
      have hj_mem : j ∈ Finset.range h :=
        Finset.mem_range.mpr (Int.ofNat_lt.mp (hj_coe.symm ▸ Int.emod_lt_of_pos n hh_pos))
      refine Set.mem_biUnion hj_mem ⟨(h : ℤ) • ρ (n / (h : ℤ)), ⟨ρ (n / (h : ℤ)), rfl⟩, ?_⟩
      change ρ (j : ℤ) + (h : ℤ) • ρ (n / (h : ℤ)) = ρ n
      rw [← map_zsmul, ← map_add]; congr 1
      rw [hj_coe, zsmul_eq_mul, add_comm]; exact Int.mul_ediv_add_emod n (h : ℤ)
    have hcl : closure (Set.range ρ) ⊆ U := hU_closed.closure_subset_iff.mpr hsub
    rw [hρ.closure_range] at hcl; exact hcl (Set.mem_univ x)
  have hcov : 1 ≤ (h : ℝ) * m.real H := by
    have h1 : m U ≤ ∑ j ∈ Finset.range h, m (ρ (j : ℤ) +ᵥ H) :=
      measure_biUnion_finset_le (Finset.range h) (fun j ↦ ρ (j : ℤ) +ᵥ H)
    rw [hU_univ, measure_univ] at h1
    have hcoset : ∀ j : ℕ, m (ρ (j : ℤ) +ᵥ H) = m H := fun j ↦ by
      have heq : ρ (j : ℤ) +ᵥ H = (fun x : K ↦ -ρ (j : ℤ) + x) ⁻¹' H := by
        ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
      rw [heq, measure_preimage_add]
    simp_rw [hcoset, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    simpa [Measure.real] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top h) (measure_ne_top m H)) h1
  let μH : Measure K := m.restrict H
  have hFub : (∫ y : K, ∫ w : K, g (φ y + w) ∂μH ∂m) = ∫ w : K, ∫ y : K, g (φ y + w) ∂m ∂μH :=
    integral_integral_swap (integrable_of_nonneg_le
      (hg_meas.comp ((hφ_cont.measurable.comp measurable_fst).add measurable_snd))
      (fun _ ↦ hg_nn _) (fun _ ↦ hg_bd _))
  have hL : (∫ y : K, ∫ w : K, g (φ y + w) ∂μH ∂m) = ∫ w in H, g w ∂m := by
    have hinner : ∀ y : K, (∫ w : K, g (φ y + w) ∂μH) = ∫ w in H, g w ∂m := fun y ↦ by
      have ha : φ y ∈ H := ⟨y, rfl⟩
      let eAdd : K ≃ᵐ K := MeasurableEquiv.addLeft (φ y)
      have hmp : MeasurePreserving eAdd μH μH := by
        refine ⟨eAdd.measurable, ?_⟩
        ext s hs
        rw [Measure.map_apply eAdd.measurable hs,
          Measure.restrict_apply (eAdd.measurable hs), Measure.restrict_apply hs]
        have hpre : (eAdd ⁻¹' s) ∩ H = eAdd ⁻¹' (s ∩ H) := by
          ext w; simp only [Set.mem_inter_iff, Set.mem_preimage]
          change (φ y + w ∈ s ∧ w ∈ H) ↔ (φ y + w ∈ s ∧ φ y + w ∈ H)
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hH_add _ ha _ h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa using hH_add _ (hH_neg _ ha) _ h2⟩⟩
        rw [hpre]; exact measure_preimage_add m (φ y) (s ∩ H)
      exact hmp.integral_comp' g
    simp_rw [hinner, integral_const, probReal_univ, one_smul]
  have hR : (∫ w : K, ∫ y : K, g (φ y + w) ∂m ∂μH) = (m.real H) * ∫ y : K, g (φ y) ∂m := by
    have hinner : ∀ w ∈ H, (∫ y : K, g (φ y + w) ∂m) = ∫ y : K, g (φ y) ∂m := by
      rintro _ ⟨y₀, rfl⟩
      rw [← integral_add_right_eq_self (μ := m) (fun y : K ↦ g (φ y)) y₀]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only [φ]; rw [smul_add])
    rw [integral_congr_ae ((ae_restrict_iff' hH_meas).mpr (Eventually.of_forall hinner)),
      integral_const]
    simp [Measure.real]
  have hsub_int : ∫ w in H, g w ∂m ≤ ∫ w : K, g w ∂m :=
    setIntegral_le_integral (integrable_of_nonneg_le hg_meas hg_nn hg_bd)
      (Eventually.of_forall hg_nn)
  have hint_nn : 0 ≤ ∫ y : K, g (φ y) ∂m := integral_nonneg fun y ↦ hg_nn (φ y)
  have heq_mul : (m.real H) * ∫ y : K, g (φ y) ∂m = ∫ w in H, g w ∂m := by rw [← hR, ← hFub, hL]
  calc ∫ y : K, g ((h : ℤ) • y) ∂m
      = 1 * ∫ y : K, g (φ y) ∂m := (one_mul _).symm
    _ ≤ ((h : ℝ) * m.real H) * ∫ y : K, g (φ y) ∂m := mul_le_mul_of_nonneg_right hcov hint_nn
    _ = (h : ℝ) * ((m.real H) * ∫ y : K, g (φ y) ∂m) := by ring
    _ ≤ (h : ℝ) * ∫ w : K, g w ∂m :=
        mul_le_mul_of_nonneg_left (heq_mul.le.trans hsub_int) (Nat.cast_nonneg h)

/-- **Uniform corners-theorem lower bound on `tripleHaarConv m f r s t 0`**: for a monothetic
compact Hausdorff abelian group `K` (`ρ : ℤ →+ K` with `DenseRange ρ`), integer weights
`r, s, t` with `r + s + t = 0`, and measurable `f : K → [0, 1]` with `δ ≤ ∫ k, f k ∂m` (`δ > 0`),
$$\frac{\delta^4}{64 N^4} \le \mathrm{tripleHaarConv}(m, f, r, s, t)(0), \quad
  N = \max(1, \mathrm{cornersTheoremBound}(\delta / 36)).$$ -/
theorem tripleHaarConv_zero_ge {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableAdd₂ K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {ρ : ℤ →+ K} (hρ : DenseRange ρ)
    {r s t : ℤ} (hrst : r + s + t = 0)
    {f : K → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ k, f k ∈ Set.Icc 0 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ_int : δ ≤ ∫ k : K, f k ∂m) :
    δ ^ 4 / (64 * (max 1 (cornersTheoremBound (δ / 36)) : ℝ) ^ 4) ≤
      tripleHaarConv m f r s t 0 := by
  classical
  let N : ℕ := max 1 (cornersTheoremBound (δ / 36))
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hm_real_le_one : ∀ U : Set K, m.real U ≤ 1 := fun U ↦ by
    rw [Measure.real]
    exact (ENNReal.toReal_mono (measure_ne_top m _) (measure_mono (Set.subset_univ _))).trans
      (by simp)
  let A₀ : Set K := {u : K | δ / 2 ≤ f u}
  have hA₀_meas : MeasurableSet A₀ := measurableSet_le measurable_const hf_meas
  let ind : K → ℝ := A₀.indicator 1
  have hind_meas : Measurable ind := measurable_const.indicator hA₀_meas
  have hind_nn : ∀ u, 0 ≤ ind u := fun u ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u
  have hind_le_one : ∀ u, ind u ≤ 1 := fun u ↦ by
    dsimp only [ind]; by_cases hu : u ∈ A₀ <;> simp [hu]
  have hf_int : Integrable f m :=
    integrable_of_nonneg_le hf_meas (fun k ↦ (hf_mem k).1) (fun k ↦ (hf_mem k).2)
  have hmA₀ : δ / 2 ≤ m.real A₀ := by
    have hsplit := (integral_add_compl hA₀_meas hf_int).symm
    have h1 : ∫ k in A₀, f k ∂m ≤ m.real A₀ := by
      simpa [Measure.real] using setIntegral_mono_on hf_int.integrableOn
        (integrableOn_const (C := 1) (hs := measure_ne_top m A₀)) hA₀_meas (fun k _ ↦ (hf_mem k).2)
    have h2 : ∫ k in A₀ᶜ, f k ∂m ≤ (δ / 2) * m.real A₀ᶜ := by
      simpa [Measure.real, mul_comm] using setIntegral_mono_on hf_int.integrableOn
        (integrableOn_const (C := δ / 2) (hs := measure_ne_top m A₀ᶜ)) hA₀_meas.compl
        (fun k hk ↦ by simp only [A₀, mem_compl_iff, mem_ofPred_eq, not_le] at hk; exact hk.le)
    nlinarith [hm_real_le_one A₀ᶜ]
  let grid : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N
  let ptShift : K → K → ℕ × ℕ → K := fun x y p ↦ x + ((-t * (p.1 : ℤ) + s * (p.2 : ℤ)) • y)
  let E : K → K → Finset (ℕ × ℕ) := fun x y ↦ grid.filter (fun p ↦ ptShift x y p ∈ A₀)
  have hE_card_eq : ∀ x y : K, ((E x y).card : ℝ) = ∑ p ∈ grid, ind (ptShift x y p) := fun x y ↦ by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      dsimp only [ind]; by_cases hp : ptShift x y p ∈ A₀ <;> simp [hp]
  have hind_shift_int : ∀ y p, Integrable (fun x : K ↦ ind (ptShift x y p)) m := fun y p ↦
    integrable_of_nonneg_le (hind_meas.comp (measurable_id.add measurable_const))
      (fun _ ↦ hind_nn _) (fun _ ↦ hind_le_one _)
  have hE_avg_y : ∀ y : K, ∫ x : K, ((E x y).card : ℝ) ∂m = (N : ℝ) ^ 2 * m.real A₀ := fun y ↦ by
    simp_rw [hE_card_eq]
    rw [integral_finsetSum grid fun p _ ↦ hind_shift_int y p]
    have hterm : ∀ p : ℕ × ℕ, ∫ x : K, ind (ptShift x y p) ∂m = m.real A₀ := fun p ↦ by
      have hcomm : (fun x : K ↦ ind (ptShift x y p)) =
          fun x ↦ ind (((-t * (p.1 : ℤ) + s * (p.2 : ℤ)) • y) + x) := by
        ext x; simp [ptShift, add_comm]
      rw [hcomm, integral_add_left_eq_self ind _]
      simp [ind, integral_indicator hA₀_meas, Measure.real]
    simp_rw [hterm, Finset.sum_const, grid, Finset.card_product, Finset.card_range, nsmul_eq_mul,
      Nat.cast_mul, sq]
  let S_y : K → Set K := fun y ↦ {x : K | (δ / 4) * (N : ℝ) ^ 2 ≤ ((E x y).card : ℝ)}
  have hSy_meas : ∀ y : K, MeasurableSet (S_y y) := fun y ↦
    measurableSet_le measurable_const (by
      simp_rw [hE_card_eq]
      exact Finset.measurable_sum grid fun p _ ↦
        hind_meas.comp (measurable_id.add measurable_const))
  have hmSy : ∀ y : K, δ / 4 ≤ m.real (S_y y) := fun y ↦ by
    have hint_card : Integrable (fun x : K ↦ ((E x y).card : ℝ)) m := by
      simp_rw [hE_card_eq]; exact integrable_finsetSum grid fun p _ ↦ hind_shift_int y p
    have hsplit := (integral_add_compl (hSy_meas y) hint_card).symm
    have h1 : ∫ x in S_y y, ((E x y).card : ℝ) ∂m ≤ (N : ℝ) ^ 2 * m.real (S_y y) := by
      have hbd : ∀ x ∈ S_y y, ((E x y).card : ℝ) ≤ (N : ℝ) ^ 2 := fun x _ ↦ by
        exact_mod_cast (by simpa [sq] using (Finset.card_filter_le _ _).trans (by simp [grid]) :
          (E x y).card ≤ N ^ 2)
      simpa [Measure.real, mul_comm] using setIntegral_mono_on hint_card.integrableOn
        (integrableOn_const (C := (N : ℝ) ^ 2) (hs := measure_ne_top m (S_y y))) (hSy_meas y) hbd
    have h2 : ∫ x in (S_y y)ᶜ, ((E x y).card : ℝ) ∂m ≤
        ((δ / 4) * (N : ℝ) ^ 2) * m.real (S_y y)ᶜ := by
      simpa [Measure.real, mul_comm] using setIntegral_mono_on hint_card.integrableOn
        (integrableOn_const (C := (δ / 4) * (N : ℝ) ^ 2) (hs := measure_ne_top m (S_y y)ᶜ))
        (hSy_meas y).compl (fun x hx ↦ by
          simp only [S_y, mem_compl_iff, mem_ofPred_eq, not_le] at hx; exact hx.le)
    have havg := hE_avg_y y
    have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_real
    have h2' : ∫ x in (S_y y)ᶜ, ((E x y).card : ℝ) ∂m ≤ (δ / 4) * (N : ℝ) ^ 2 :=
      h2.trans (mul_le_of_le_one_right (by positivity) (hm_real_le_one _))
    nlinarith [hmA₀]
  let trip : K → K → ℝ := fun u w ↦ ind u * ind (u - t • w) * ind (u + s • w)
  have htrip_nn : ∀ u w, 0 ≤ trip u w := fun u w ↦
    mul_nonneg (mul_nonneg (hind_nn _) (hind_nn _)) (hind_nn _)
  have htrip_le_one : ∀ u w, trip u w ≤ 1 := fun u w ↦
    ((mul_le_of_le_one_right (mul_nonneg (hind_nn _) (hind_nn _)) (hind_le_one _)).trans
      (mul_le_of_le_one_left (hind_nn _) (hind_le_one _))).trans (hind_le_one _)
  let cornerSum : K → K → ℝ := fun x y ↦
    ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ h ∈ Finset.Ico 1 N,
      (trip (ptShift x y (a, b)) ((h : ℤ) • y) + trip (ptShift x y (a, b)) (-((h : ℤ) • y)))
  have hcornerSum_ge_one : ∀ y : K, ∀ x ∈ S_y y, 1 ≤ cornerSum x y := by
    intro y x hx
    have hnot : ¬ IsCornerFree ((E x y : Set (ℕ × ℕ))) :=
      corners_theorem_nat (by positivity : 0 < δ / 4)
        (by rw [show (δ / 4) / 9 = δ / 36 by ring]; exact le_max_right _ _)
        (E x y) (Finset.filter_subset _ _) hx
    rw [IsCornerFree] at hnot; push Not at hnot
    rcases hnot with ⟨x₁, y₁, x₂, y₂, hcorn, hx₁x₂⟩
    have hx₁y₁ := Finset.mem_coe.mp hcorn.fst_fst_mem
    have hx₁y₂ := Finset.mem_coe.mp hcorn.fst_snd_mem
    have hx₂y₁ := Finset.mem_coe.mp hcorn.snd_fst_mem
    have hx₁_lt : x₁ < N :=
      Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx₁y₁).1).1
    have hy₁_lt : y₁ < N :=
      Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx₁y₁).1).2
    have hx₂_lt : x₂ < N :=
      Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx₂y₁).1).1
    let d : ℤ := (x₂ : ℤ) - (x₁ : ℤ)
    have hd_ne : d ≠ 0 := by dsimp only [d]; omega
    let h : ℕ := d.natAbs
    have hh_mem : h ∈ Finset.Ico 1 N :=
      Finset.mem_Ico.mpr ⟨Int.natAbs_pos.mpr hd_ne, by dsimp only [h, d]; omega⟩
    have hy₂_eq : (y₂ : ℤ) = (y₁ : ℤ) + d := by
      have haddZ : (x₁ : ℤ) + (y₂ : ℤ) = (x₂ : ℤ) + (y₁ : ℤ) := by exact_mod_cast hcorn.add_eq_add
      dsimp only [d]; omega
    have hx₂_eq : (x₂ : ℤ) = (x₁ : ℤ) + d := by dsimp only [d]; omega
    let u₀ : K := ptShift x y (x₁, y₁)
    have hu₀ : u₀ ∈ A₀ := (Finset.mem_filter.mp hx₁y₁).2
    have hu₁ : u₀ - t • (d • y) ∈ A₀ := by
      have hmem := (Finset.mem_filter.mp hx₂y₁).2
      have heq : ptShift x y (x₂, y₁) = u₀ - t • (d • y) := by
        dsimp only [ptShift, u₀]
        rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← mul_smul, ← add_smul]
        congr 2; rw [hx₂_eq]; ring
      rwa [heq] at hmem
    have hu₂ : u₀ + s • (d • y) ∈ A₀ := by
      have hmem := (Finset.mem_filter.mp hx₁y₂).2
      have heq : ptShift x y (x₁, y₂) = u₀ + s • (d • y) := by
        dsimp only [ptShift, u₀]; rw [add_assoc, ← mul_smul, ← add_smul]
        congr 2; rw [hy₂_eq]; ring
      rwa [heq] at hmem
    have htrip_d : trip u₀ (d • y) = 1 := by simp [trip, ind, hu₀, hu₁, hu₂]
    have hpair_ge : 1 ≤ trip u₀ ((h : ℤ) • y) + trip u₀ (-((h : ℤ) • y)) := by
      rcases Int.natAbs_eq_iff.mp (rfl : d.natAbs = h) with hd_pos | hd_neg
      · rw [← hd_pos, htrip_d]; linarith [htrip_nn u₀ (-(d • y))]
      · rw [← show d • y = -((h : ℤ) • y) by rw [hd_neg, neg_smul], htrip_d]
        linarith [htrip_nn u₀ ((h : ℤ) • y)]
    let innerH : ℕ → ℕ → ℝ := fun a b ↦ ∑ h' ∈ Finset.Ico 1 N,
      (trip (ptShift x y (a, b)) ((h' : ℤ) • y) + trip (ptShift x y (a, b)) (-((h' : ℤ) • y)))
    have h1 := Finset.single_le_sum
      (f := fun h' : ℕ ↦ trip u₀ ((h' : ℤ) • y) + trip u₀ (-((h' : ℤ) • y)))
      (fun _ _ ↦ add_nonneg (htrip_nn _ _) (htrip_nn _ _)) hh_mem
    have h2 := Finset.single_le_sum (f := fun b : ℕ ↦ innerH x₁ b)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (htrip_nn _ _) (htrip_nn _ _))
      (Finset.mem_range.mpr hy₁_lt)
    have h3 := Finset.single_le_sum (f := fun a : ℕ ↦ ∑ b ∈ Finset.range N, innerH a b)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        add_nonneg (htrip_nn _ _) (htrip_nn _ _)) (Finset.mem_range.mpr hx₁_lt)
    exact hpair_ge.trans (h1.trans (h2.trans h3))
  have htrip_meas : Measurable (Function.uncurry trip) :=
    ((hind_meas.comp measurable_fst).mul
      (hind_meas.comp
        (measurable_fst.sub ((continuous_zsmul t).measurable.comp measurable_snd)))).mul
      (hind_meas.comp (measurable_fst.add ((continuous_zsmul s).measurable.comp measurable_snd)))
  let I₀ : ℝ := ∫ u : K, ∫ w : K, trip u w ∂m ∂m
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ htrip_nn _ _
  have htrip_x_int : ∀ y a b (w : K), Integrable (fun x : K ↦ trip (ptShift x y (a, b)) w) m :=
    fun y a b w ↦ integrable_of_nonneg_le
      (htrip_meas.comp ((measurable_id.add measurable_const).prodMk measurable_const))
      (fun _ ↦ htrip_nn _ _) (fun _ ↦ htrip_le_one _ _)
  have hterm_x : ∀ y a b (h : ℕ), Integrable (fun x : K ↦
      trip (ptShift x y (a, b)) ((h : ℤ) • y) + trip (ptShift x y (a, b)) (-((h : ℤ) • y))) m :=
    fun y a b h ↦ (htrip_x_int y a b _).add (htrip_x_int y a b _)
  have hsingle_term_le : ∀ (a b h : ℕ), 1 ≤ h → h < N →
      (∫ y : K, ∫ x : K, (trip (ptShift x y (a, b)) ((h : ℤ) • y) +
          trip (ptShift x y (a, b)) (-((h : ℤ) • y))) ∂m ∂m) ≤ 2 * (N : ℝ) * I₀ := by
    intro a b h hh1 hhN
    have hinner_x : ∀ y : K, (∫ x : K, (trip (ptShift x y (a, b)) ((h : ℤ) • y) +
          trip (ptShift x y (a, b)) (-((h : ℤ) • y))) ∂m) =
        (∫ u : K, trip u ((h : ℤ) • y) ∂m) + ∫ u : K, trip u (-((h : ℤ) • y)) ∂m := fun y ↦ by
      have hc1 : (fun x : K ↦ trip (ptShift x y (a, b)) ((h : ℤ) • y)) =
          fun x ↦ trip (((-t * (a : ℤ) + s * (b : ℤ)) • y) + x) ((h : ℤ) • y) := by
        ext x; simp [ptShift, add_comm]
      have hc2 : (fun x : K ↦ trip (ptShift x y (a, b)) (-((h : ℤ) • y))) =
          fun x ↦ trip (((-t * (a : ℤ) + s * (b : ℤ)) • y) + x) (-((h : ℤ) • y)) := by
        ext x; simp [ptShift, add_comm]
      rw [integral_add (htrip_x_int y a b _) (htrip_x_int y a b _), hc1, hc2,
        integral_add_left_eq_self (fun u : K ↦ trip u ((h : ℤ) • y)) _,
        integral_add_left_eq_self (fun u : K ↦ trip u (-((h : ℤ) • y))) _]
    simp_rw [hinner_x]
    let g : K → ℝ := fun w ↦ ∫ u : K, trip u w ∂m
    have hg_meas : Measurable g :=
      (htrip_meas.comp
        (measurable_snd.prodMk measurable_fst)).stronglyMeasurable.integral_prod_right'.measurable
    have hg_nn : ∀ w, 0 ≤ g w := fun w ↦ integral_nonneg fun u ↦ htrip_nn u w
    have hg_bd : ∀ w, g w ≤ 1 := fun w ↦
      (integral_mono_of_nonneg (Eventually.of_forall fun u ↦ htrip_nn u w) (integrable_const _)
        (Eventually.of_forall fun u ↦ htrip_le_one u w)).trans (by simp)
    have hi_g1 : Integrable (fun y : K ↦ g ((h : ℤ) • y)) m :=
      integrable_of_nonneg_le (hg_meas.comp (continuous_zsmul (h : ℤ)).measurable)
        (fun _ ↦ hg_nn _) (fun _ ↦ hg_bd _)
    have hi_g2 : Integrable (fun y : K ↦ g (-((h : ℤ) • y))) m :=
      integrable_of_nonneg_le
        (hg_meas.comp (continuous_neg.measurable.comp (continuous_zsmul (h : ℤ)).measurable))
        (fun _ ↦ hg_nn _) (fun _ ↦ hg_bd _)
    have hneg_eq : (∫ y : K, g (-((h : ℤ) • y)) ∂m) = ∫ y : K, g ((h : ℤ) • y) ∂m := by
      let eNeg : K ≃ᵐ K := (Homeomorph.neg K).toMeasurableEquiv
      have hmpNeg : MeasurePreserving eNeg m m := Measure.measurePreserving_neg m
      have hsm : (fun y : K ↦ g (-((h : ℤ) • y))) = fun y ↦ g ((h : ℤ) • (eNeg y)) := by
        ext y; exact congrArg g (smul_neg (h : ℤ) y).symm
      rw [hsm]; exact hmpNeg.integral_comp' (fun y : K ↦ g ((h : ℤ) • y))
    rw [integral_add hi_g1 hi_g2, hneg_eq]
    have hns := integral_nsmul_le m hρ hh1 hg_meas hg_nn hg_bd
    have hI₀_eq : (∫ w : K, g w ∂m) = I₀ := (integral_integral_swap (integrable_of_nonneg_le
      htrip_meas (fun p ↦ htrip_nn p.1 p.2) (fun p ↦ htrip_le_one p.1 p.2))).symm
    rw [hI₀_eq] at hns
    have hh_le : (h : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hhN.le
    nlinarith
  have hterm_int : ∀ (a b h : ℕ), Integrable (fun p : K × K ↦
      trip (ptShift p.2 p.1 (a, b)) ((h : ℤ) • p.1) +
        trip (ptShift p.2 p.1 (a, b)) (-((h : ℤ) • p.1))) (m.prod m) := fun a b h ↦ by
    have hm := (htrip_meas.comp ((measurable_snd.add
        ((continuous_zsmul (-t * (a : ℤ) + s * (b : ℤ))).measurable.comp measurable_fst)).prodMk
        ((continuous_zsmul (h : ℤ)).measurable.comp measurable_fst))).add
      (htrip_meas.comp ((measurable_snd.add
        ((continuous_zsmul (-t * (a : ℤ) + s * (b : ℤ))).measurable.comp measurable_fst)).prodMk
        (continuous_neg.measurable.comp
          ((continuous_zsmul (h : ℤ)).measurable.comp measurable_fst))))
    exact integrable_of_nonneg_le (C := 2) hm (fun _ ↦ add_nonneg (htrip_nn _ _) (htrip_nn _ _))
      (fun p ↦ by linarith [htrip_le_one (ptShift p.2 p.1 (a, b)) ((h : ℤ) • p.1),
        htrip_le_one (ptShift p.2 p.1 (a, b)) (-((h : ℤ) • p.1))])
  have hlower_sum : δ / 4 ≤ ∫ y : K, ∫ x : K, cornerSum x y ∂m ∂m := by
    have hinner : ∀ y : K, δ / 4 ≤ ∫ x : K, cornerSum x y ∂m := fun y ↦ by
      have hcs_int : Integrable (fun x : K ↦ cornerSum x y) m :=
        integrable_finsetSum (Finset.range N) fun a _ ↦
          integrable_finsetSum (Finset.range N) fun b _ ↦
            integrable_finsetSum (Finset.Ico 1 N) fun h _ ↦ hterm_x y a b h
      have hsplit := (integral_add_compl (hSy_meas y) hcs_int).symm
      have h1 : m.real (S_y y) ≤ ∫ x in S_y y, cornerSum x y ∂m := by
        simpa [Measure.real] using setIntegral_mono_on
          (integrableOn_const (C := 1) (hs := measure_ne_top m (S_y y)))
          hcs_int.integrableOn (hSy_meas y) (hcornerSum_ge_one y)
      have h2 : 0 ≤ ∫ x in (S_y y)ᶜ, cornerSum x y ∂m :=
        setIntegral_nonneg (hSy_meas y).compl fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            add_nonneg (htrip_nn _ _) (htrip_nn _ _)
      linarith [hmSy y]
    have hcs_outer_int : Integrable (fun y : K ↦ ∫ x : K, cornerSum x y ∂m) m :=
      (integrable_finsetSum (Finset.range N) fun a _ ↦
        integrable_finsetSum (Finset.range N) fun b _ ↦
          integrable_finsetSum (Finset.Ico 1 N) fun h _ ↦ hterm_int a b h).integral_prod_left
    calc δ / 4 = ∫ _y : K, (δ / 4) ∂m := by simp
      _ ≤ ∫ y : K, ∫ x : K, cornerSum x y ∂m ∂m := integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ (by positivity : (0 : ℝ) ≤ δ / 4))
          hcs_outer_int (Eventually.of_forall hinner)
  have htriple_swap : ∀ (F : ℕ → ℕ → ℕ → K → ℝ), (∀ a b h, Integrable (F a b h) m) →
      (∫ x : K, ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ h ∈ Finset.Ico 1 N, F a b h x ∂m) =
        ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ h ∈ Finset.Ico 1 N, ∫ x : K, F a b h x ∂m :=
    fun F hF ↦ by
      rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
        integrable_finsetSum _ fun h _ ↦ hF a b h]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun h _ ↦ hF a b h]
      exact Finset.sum_congr rfl fun b _ ↦ integral_finsetSum _ fun h _ ↦ hF a b h
  have hupper_sum : (∫ y : K, ∫ x : K, cornerSum x y ∂m ∂m) ≤ 2 * (N : ℝ) ^ 4 * I₀ := by
    have hswap_sum : (∫ y : K, ∫ x : K, cornerSum x y ∂m ∂m) =
        ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ h ∈ Finset.Ico 1 N,
          ∫ y : K, ∫ x : K, (trip (ptShift x y (a, b)) ((h : ℤ) • y) +
            trip (ptShift x y (a, b)) (-((h : ℤ) • y))) ∂m ∂m := by
      have hinner : ∀ y : K, ∫ x : K, cornerSum x y ∂m =
          ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ h ∈ Finset.Ico 1 N,
            ∫ x : K, (trip (ptShift x y (a, b)) ((h : ℤ) • y) +
              trip (ptShift x y (a, b)) (-((h : ℤ) • y))) ∂m :=
        fun y ↦ htriple_swap _ (hterm_x y)
      simp_rw [hinner]
      exact htriple_swap _ fun a b h ↦ (hterm_int a b h).integral_prod_left
    rw [hswap_sum]
    calc _ ≤ ∑ _a ∈ Finset.range N, ∑ _b ∈ Finset.range N, ∑ _h ∈ Finset.Ico 1 N,
            (2 * (N : ℝ) * I₀) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun h hh ↦
            hsingle_term_le a b h (Finset.mem_Ico.mp hh).1 (Finset.mem_Ico.mp hh).2
      _ ≤ 2 * (N : ℝ) ^ 4 * I₀ := by
          simp only [Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul]
          have hle1 : ((N - 1 : ℕ) : ℝ) * (2 * (N : ℝ) * I₀) ≤ (N : ℝ) * (2 * (N : ℝ) * I₀) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N 1)) (by positivity)
          nlinarith [sq_nonneg (N : ℝ)]
  have hI₀_ge : δ / (8 * (N : ℝ) ^ 4) ≤ I₀ := by rw [div_le_iff₀ (by positivity)]; linarith
  have hpt_f : ∀ u w : K,
      (δ / 2) ^ 3 * trip u w ≤ f u * f (u - t • w) * f (u + s • w) := fun u w ↦ by
    have hnn := mul_nonneg (mul_nonneg (hf_mem u).1 (hf_mem (u - t • w)).1) (hf_mem (u + s • w)).1
    by_cases hmem : u ∈ A₀ ∧ u - t • w ∈ A₀ ∧ u + s • w ∈ A₀
    · rcases hmem with ⟨hu, hu1, hu2⟩
      have htrip1 : trip u w = 1 := by simp [trip, ind, hu, hu1, hu2]
      have hfu : δ / 2 ≤ f u := hu; have hfu1 : δ / 2 ≤ f (u - t • w) := hu1
      have hfu2 : δ / 2 ≤ f (u + s • w) := hu2
      have hab : (δ / 2) ^ 2 ≤ f u * f (u - t • w) := by nlinarith
      rw [htrip1, mul_one, show (δ / 2) ^ 3 = (δ / 2) ^ 2 * (δ / 2) by ring]
      exact mul_le_mul hab hfu2 (by positivity) (mul_nonneg (hf_mem u).1 (hf_mem _).1)
    · have htrip0 : trip u w = 0 := by
        by_cases hu : u ∈ A₀
        · by_cases hu1 : u - t • w ∈ A₀
          · simp [trip, ind, show u + s • w ∉ A₀ from fun h ↦ hmem ⟨hu, hu1, h⟩]
          · simp [trip, ind, hu1]
        · simp [trip, ind, hu]
      rw [htrip0, mul_zero]; exact hnn
  have hconv_ge : (δ / 2) ^ 3 * I₀ ≤ tripleHaarConv m f r s t 0 := by
    rw [tripleHaarConv_zero_eq m hf_meas hf_mem hrst]
    have hf3_nn : ∀ u w : K, 0 ≤ f u * f (u - t • w) * f (u + s • w) := fun _ _ ↦
      mul_nonneg (mul_nonneg (hf_mem _).1 (hf_mem _).1) (hf_mem _).1
    have hf3_le : ∀ u w : K, f u * f (u - t • w) * f (u + s • w) ≤ 1 := fun _ _ ↦
      ((mul_le_of_le_one_right (mul_nonneg (hf_mem _).1 (hf_mem _).1) (hf_mem _).2).trans
        (mul_le_of_le_one_left (hf_mem _).1 (hf_mem _).2)).trans (hf_mem _).2
    have hprod_meas : Measurable (fun p : K × K ↦ f p.1 * f (p.1 - t • p.2) * f (p.1 + s • p.2)) :=
      ((hf_meas.comp measurable_fst).mul
        (hf_meas.comp
          (measurable_fst.sub ((continuous_zsmul t).measurable.comp measurable_snd)))).mul
        (hf_meas.comp (measurable_fst.add ((continuous_zsmul s).measurable.comp measurable_snd)))
    have hprod_int := integrable_of_nonneg_le (μ := m.prod m) hprod_meas
      (fun p ↦ hf3_nn p.1 p.2) (fun p ↦ hf3_le p.1 p.2)
    have h1 : ∀ u : K, (δ / 2) ^ 3 * ∫ w : K, trip u w ∂m ≤
        ∫ w : K, f u * f (u - t • w) * f (u + s • w) ∂m := fun u ↦ by
      rw [← integral_const_mul]
      exact integral_mono_of_nonneg
        (Eventually.of_forall fun w ↦ mul_nonneg (by positivity) (htrip_nn u w))
        (integrable_of_nonneg_le (hprod_meas.comp (measurable_const.prodMk measurable_id))
          (fun w ↦ hf3_nn u w) (fun w ↦ hf3_le u w)) (Eventually.of_forall fun w ↦ hpt_f u w)
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg
      (Eventually.of_forall fun u ↦ mul_nonneg (by positivity)
        (integral_nonneg fun w ↦ htrip_nn u w))
      hprod_int.integral_prod_left (Eventually.of_forall h1)
  have hfinal : δ ^ 4 / (64 * (N : ℝ) ^ 4) = (δ / 2) ^ 3 * (δ / (8 * (N : ℝ) ^ 4)) := by
    have hN4_ne : (N : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 hN_real.ne'; field_simp [hN4_ne]; ring
  rw [show (max 1 (cornersTheoremBound (δ / 36)) : ℝ) = (N : ℝ) by
    dsimp only [N]; rw [Nat.cast_max, Nat.cast_one]]
  exact hfinal.le.trans ((mul_le_mul_of_nonneg_left hI₀_ge (by positivity)).trans hconv_ge)

end TripleHaarConvolution

/-! ### 3. Fourier Approximation, Fiber Root Counting, and Quantitative Bohr Extraction -/

section QuantitativeBohrExtraction

private lemma integral_character_eq_ite {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [MeasurableSpace K] [BorelSpace K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    (χ : Multiplicative K →ₜ* Circle) :
    ∫ s : K, (χ (Multiplicative.ofAdd s) : ℂ) ∂m =
      by classical exact if χ = 1 then 1 else 0 := by
  classical
  split_ifs with hχ
  · subst hχ; simp
  · have hex : ∃ k₀ : K, (χ (Multiplicative.ofAdd k₀) : ℂ) ≠ 1 := by
      by_contra hall; push Not at hall; apply hχ; ext x
      have hx := hall (Multiplicative.toAdd x); rwa [ofAdd_toAdd] at hx
    rcases hex with ⟨k₀, hk₀⟩
    have hshift : ∫ s : K, (χ (Multiplicative.ofAdd s) : ℂ) ∂m =
        (χ (Multiplicative.ofAdd k₀) : ℂ) * ∫ s : K, (χ (Multiplicative.ofAdd s) : ℂ) ∂m := by
      rw [← integral_const_mul, ← integral_add_left_eq_self _ k₀]
      congr 1; ext s; rw [ofAdd_add, map_mul, Circle.coe_mul]
    have hmul : ((χ (Multiplicative.ofAdd k₀) : ℂ) - 1) *
        ∫ s : K, (χ (Multiplicative.ofAdd s) : ℂ) ∂m = 0 := by linear_combination -hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hk₀)

private lemma integral_character_mul_conj_eq_ite {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [MeasurableSpace K] [BorelSpace K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    (χ₁ χ₂ : Multiplicative K →ₜ* Circle) :
    ∫ s : K, (χ₁ (Multiplicative.ofAdd s) : ℂ) *
        starRingEnd ℂ (χ₂ (Multiplicative.ofAdd s) : ℂ) ∂m =
      by classical exact if χ₁ = χ₂ then 1 else 0 := by
  classical
  have hfun : (fun s : K ↦ (χ₁ (Multiplicative.ofAdd s) : ℂ) *
        starRingEnd ℂ (χ₂ (Multiplicative.ofAdd s) : ℂ)) =
      fun s ↦ ((χ₁ * χ₂⁻¹) (Multiplicative.ofAdd s) : ℂ) := by
    ext s
    have hinv : (χ₂⁻¹) (Multiplicative.ofAdd s) = (χ₂ (Multiplicative.ofAdd s))⁻¹ := by
      simpa only [zpow_neg_one] using char_zpow_apply χ₂ (-1) (Multiplicative.ofAdd s)
    rw [ContinuousMonoidHom.mul_apply, hinv, Circle.coe_mul, Circle.coe_inv_eq_conj]
  rw [hfun, integral_character_eq_ite m (χ₁ * χ₂⁻¹)]
  simp only [mul_inv_eq_one]

private lemma exists_l2Unit_trigPoly_approx_L1 {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {f : K → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ k, f k ∈ Set.Icc 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Multiplicative K →ₜ* Circle)) (a : (Multiplicative K →ₜ* Circle) → ℂ),
      let p : K → ℂ := fun k ↦ ∑ χ ∈ S, a χ * (χ (Multiplicative.ofAdd k) : ℂ)
      (∀ k, ‖p k‖ ≤ 3) ∧ (∑ χ ∈ S, ‖a χ‖ ^ 2 ≤ 1) ∧ (∫ k : K, ‖(f k : ℂ) - p k‖ ∂m < ε) := by
  classical
  let fc : K → ℂ := fun k ↦ (f k : ℂ)
  have hfc_meas : Measurable fc := Complex.continuous_ofReal.measurable.comp hf_meas
  have hfc_bd : ∀ k, ‖fc k‖ ≤ 1 := fun k ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf_mem k).1]; exact (hf_mem k).2
  have hfc_memLp : MemLp fc ⊤ m :=
    memLp_top_of_bound hfc_meas.aestronglyMeasurable 1 (Eventually.of_forall hfc_bd)
  let η : ℝ := min (1 / 4) (ε / 10)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨N, a₀, χ₀, hp₀_cont, hp₀_bd, _, hp₀_L2, hp₀_L1⟩ := exists_trigPoly_approx_finFamily m
    (d := 1) (f := fun _ ↦ fc) (fun _ ↦ hfc_memLp) one_pos (fun _ ↦ Eventually.of_forall hfc_bd) hη
  let p₀ : K → ℂ := fun k ↦ ∑ j : Fin (N 0), a₀ 0 j * (χ₀ 0 j (Multiplicative.ofAdd k) : ℂ)
  have hp₀_cont0 : Continuous p₀ := hp₀_cont 0
  have hp₀_bd0 : ∀ k, ‖p₀ k‖ ≤ 3 := fun k ↦ by linarith [hp₀_bd 0 k]
  let S : Finset (Multiplicative K →ₜ* Circle) := Finset.univ.image (χ₀ 0)
  let c₀ : (Multiplicative K →ₜ* Circle) → ℂ := fun χ ↦
    ∑ j ∈ Finset.univ with χ₀ 0 j = χ, a₀ 0 j
  have hp₀_eq : ∀ k : K, p₀ k = ∑ χ ∈ S, c₀ χ * (χ (Multiplicative.ofAdd k) : ℂ) := fun k ↦ by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := χ₀ 0)
      (fun j _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
      (fun j ↦ a₀ 0 j * (χ₀ 0 j (Multiplicative.ofAdd k) : ℂ))
    rw [show p₀ k = ∑ j ∈ Finset.univ, a₀ 0 j * (χ₀ 0 j (Multiplicative.ofAdd k) : ℂ) from rfl,
      ← hfib]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    dsimp only [c₀]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  let α : ℝ := 1 + 2 * η
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  let a : (Multiplicative K →ₜ* Circle) → ℂ := fun χ ↦ ((α⁻¹ : ℝ) : ℂ) * c₀ χ
  let p : K → ℂ := fun k ↦ ∑ χ ∈ S, a χ * (χ (Multiplicative.ofAdd k) : ℂ)
  have hp_eq : ∀ k : K, p k = ((α⁻¹ : ℝ) : ℂ) * p₀ k := fun k ↦ by
    rw [hp₀_eq k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun χ _ ↦ by dsimp only [a]; ring
  have hp_cont : Continuous p := (continuous_const.mul hp₀_cont0).congr fun k ↦ (hp_eq k).symm
  have hp_bd : ∀ k : K, ‖p k‖ ≤ 3 := fun k ↦ by
    rw [hp_eq k, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hα_pos.le)]
    have hinv_le : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by dsimp only [α]; linarith)
    calc α⁻¹ * ‖p₀ k‖ ≤ 1 * 3 := mul_le_mul hinv_le (hp₀_bd0 k) (norm_nonneg _) zero_le_one
      _ = 3 := one_mul 3
  refine ⟨S, a, hp_bd, ?_, ?_⟩
  · have hfc_L2 : eLpNorm fc 2 m ≤ ENNReal.ofReal 1 := by
      calc eLpNorm fc 2 m ≤ eLpNorm (fun _ : K ↦ (1 : ℝ)) 2 m :=
            eLpNorm_mono_real hfc_meas.aestronglyMeasurable hfc_bd
        _ = ENNReal.ofReal 1 := by
            rw [eLpNorm_const' (1 : ℝ) (by norm_num) (by simp), measure_univ, ENNReal.one_rpow,
              mul_one]; exact Real.eNorm_eq_ofReal zero_le_one
    have hp₀_sub : eLpNorm (fun k ↦ p₀ k - fc k) 2 m ≤ ENNReal.ofReal (2 * η) := by
      have hneg : (fun k ↦ p₀ k - fc k) = -(fun k ↦ fc k - p₀ k) := by ext k; simp
      rw [hneg, eLpNorm_neg]; exact (hp₀_L2 0).le
    have hp₀_L2_le : eLpNorm p₀ 2 m ≤ ENNReal.ofReal α := by
      have hadd : p₀ = fc + fun k ↦ p₀ k - fc k := by ext k; simp
      rw [hadd]
      calc eLpNorm (fc + fun k ↦ p₀ k - fc k) 2 m
          ≤ eLpNorm fc 2 m + eLpNorm (fun k ↦ p₀ k - fc k) 2 m := eLpNorm_add_le (by norm_num)
        _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (2 * η) := add_le_add hfc_L2 hp₀_sub
        _ = ENNReal.ofReal α := (ENNReal.ofReal_add zero_le_one (by positivity)).symm
    have hp_L2_le : eLpNorm p 2 m ≤ 1 := by
      have hsmul : p = ((α⁻¹ : ℝ) : ℂ) • p₀ := funext hp_eq
      rw [hsmul, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hα_pos.le)]
      calc ENNReal.ofReal α⁻¹ * eLpNorm p₀ 2 m
          ≤ ENNReal.ofReal α⁻¹ * ENNReal.ofReal α := mul_le_mul_of_nonneg_left hp₀_L2_le zero_le
        _ = ENNReal.ofReal (α⁻¹ * α) := (ENNReal.ofReal_mul (inv_nonneg.mpr hα_pos.le)).symm
        _ = 1 := by rw [inv_mul_cancel₀ hα_pos.ne', ENNReal.ofReal_one]
    have hp_int : Integrable (fun k : K ↦ ‖p k‖ ^ 2) m :=
      (hp_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hp_sq_le : ∫ k : K, ‖p k‖ ^ 2 ∂m ≤ 1 := by
      have h1 : eLpNorm p 2 m = (∫⁻ k : K, ‖p k‖ₑ ^ (2 : ℝ) ∂m) ^ (1 / (2 : ℝ)) := by
        simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := p) (μ := m) (p := 2)
          (by norm_num) (by simp) hp_cont.aestronglyMeasurable
      have hpow : (∫⁻ k : K, ‖p k‖ₑ ^ (2 : ℝ) ∂m) ≤ 1 := by
        have h2 := ENNReal.rpow_le_rpow (h1 ▸ hp_L2_le) (by norm_num : (0 : ℝ) ≤ 2)
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
          ENNReal.rpow_one, ENNReal.one_rpow] at h2
      have hofR : ENNReal.ofReal (∫ k : K, ‖p k‖ ^ 2 ∂m) = ∫⁻ k : K, ‖p k‖ₑ ^ (2 : ℝ) ∂m := by
        rw [ofReal_integral_eq_lintegral_ofReal hp_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun k ↦ ?_
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
        (hofR.trans_le (hpow.trans ENNReal.ofReal_one.symm.le))
    have hparseval : ((∑ χ ∈ S, ‖a χ‖ ^ 2 : ℝ) : ℂ) = ∫ k : K, p k * starRingEnd ℂ (p k) ∂m := by
      have hfun : (fun k : K ↦ p k * starRingEnd ℂ (p k)) =
          fun k ↦ ∑ χ₁ ∈ S, ∑ χ₂ ∈ S, (a χ₁ * starRingEnd ℂ (a χ₂)) *
            ((χ₁ (Multiplicative.ofAdd k) : ℂ) *
              starRingEnd ℂ (χ₂ (Multiplicative.ofAdd k) : ℂ)) := by
        ext k; simp only [p, map_sum]; rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun χ₁ _ ↦ Finset.sum_congr rfl fun χ₂ _ ↦ by rw [map_mul]; ring
      have hint2 : ∀ χ₁ χ₂ : Multiplicative K →ₜ* Circle,
          Integrable (fun k : K ↦ (a χ₁ * starRingEnd ℂ (a χ₂)) *
            ((χ₁ (Multiplicative.ofAdd k) : ℂ) *
              starRingEnd ℂ (χ₂ (Multiplicative.ofAdd k) : ℂ))) m := fun χ₁ χ₂ ↦
        (continuous_const.mul ((continuous_subtype_val.comp
          ((map_continuous χ₁).comp continuous_ofAdd)).mul
          (Complex.continuous_conj.comp (continuous_subtype_val.comp
            ((map_continuous χ₂).comp continuous_ofAdd))))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hfun, integral_finsetSum S fun χ₁ _ ↦ integrable_finsetSum S fun χ₂ _ ↦ hint2 χ₁ χ₂]
      have hinner : ∀ χ₁ ∈ S, (∫ k : K, ∑ χ₂ ∈ S, (a χ₁ * starRingEnd ℂ (a χ₂)) *
            ((χ₁ (Multiplicative.ofAdd k) : ℂ) *
              starRingEnd ℂ (χ₂ (Multiplicative.ofAdd k) : ℂ)) ∂m) =
            a χ₁ * starRingEnd ℂ (a χ₁) := fun χ₁ hχ₁ ↦ by
        rw [integral_finsetSum S fun χ₂ _ ↦ hint2 χ₁ χ₂]
        have hterm : ∀ χ₂ ∈ S, (∫ k : K, (a χ₁ * starRingEnd ℂ (a χ₂)) *
              ((χ₁ (Multiplicative.ofAdd k) : ℂ) *
                starRingEnd ℂ (χ₂ (Multiplicative.ofAdd k) : ℂ)) ∂m) =
              if χ₁ = χ₂ then a χ₁ * starRingEnd ℂ (a χ₁) else 0 := fun χ₂ _ ↦ by
          rw [integral_const_mul, integral_character_mul_conj_eq_ite m χ₁ χ₂]
          split_ifs with h
          · subst h; simp
          · simp
        rw [Finset.sum_congr rfl hterm]; simp [hχ₁]
      rw [Finset.sum_congr rfl hinner, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun χ _ ↦ by rw [Complex.ofReal_pow, ← Complex.mul_conj']
    have hre := congrArg Complex.re hparseval
    have hfun_re : (∫ k : K, p k * starRingEnd ℂ (p k) ∂m).re = ∫ k : K, ‖p k‖ ^ 2 ∂m := by
      have heq : (fun k : K ↦ p k * starRingEnd ℂ (p k)) = fun k ↦ ((‖p k‖ ^ 2 : ℝ) : ℂ) := by
        ext k; rw [Complex.ofReal_pow, ← Complex.mul_conj']
      rw [heq, ← ofReal_integral_eq m hp_int, Complex.ofReal_re]
    rw [Complex.ofReal_re, hfun_re] at hre; exact hre ▸ hp_sq_le
  · have hp₀_p : ∀ k : K, ‖p₀ k - p k‖ ≤ 6 * η := fun k ↦ by
      have hdiff : p₀ k - p k = ((2 * η / α : ℝ) : ℂ) * p₀ k := by
        have hR : (1 : ℝ) - α⁻¹ = 2 * η / α := by
          dsimp only [α]; field_simp [show (1 + 2 * η : ℝ) ≠ 0 by linarith]; ring
        have hc : (1 : ℂ) - ((α⁻¹ : ℝ) : ℂ) = ((2 * η / α : ℝ) : ℂ) := by
          simpa using congrArg Complex.ofReal hR
        rw [hp_eq k, ← hc]; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (by positivity) hα_pos.le)]
      have hdiv_le : 2 * η / α ≤ 2 * η := div_le_self (by positivity) (by dsimp only [α]; linarith)
      calc (2 * η / α) * ‖p₀ k‖ ≤ (2 * η) * 3 :=
            mul_le_mul hdiv_le (hp₀_bd0 k) (norm_nonneg _) (by positivity)
        _ = 6 * η := by ring
    have hint1 : Integrable (fun k : K ↦ ‖fc k - p₀ k‖) m :=
      integrable_of_nonneg_le (C := 4) (hfc_meas.sub hp₀_cont0.measurable).norm
        (fun _ ↦ norm_nonneg _) fun k ↦ (norm_sub_le _ _).trans (by linarith [hfc_bd k, hp₀_bd0 k])
    have hint2 : Integrable (fun k : K ↦ ‖p₀ k - p k‖) m :=
      (hp₀_cont0.sub hp_cont).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint3 : Integrable (fun k : K ↦ ‖fc k - p k‖) m :=
      integrable_of_nonneg_le (C := 4) (hfc_meas.sub hp_cont.measurable).norm
        (fun _ ↦ norm_nonneg _) (fun k ↦ (norm_sub_le _ _).trans (by linarith [hfc_bd k, hp_bd k]))
    have htri : ∫ k : K, ‖fc k - p k‖ ∂m ≤
        (∫ k : K, ‖fc k - p₀ k‖ ∂m) + ∫ k : K, ‖p₀ k - p k‖ ∂m := by
      rw [← integral_add hint1 hint2]
      exact integral_mono hint3 (hint1.add hint2) fun k ↦
        norm_sub_le_norm_sub_add_norm_sub (fc k) (p₀ k) (p k)
    have hp₀_p_int : ∫ k : K, ‖p₀ k - p k‖ ∂m ≤ 6 * η :=
      (integral_mono hint2 (integrable_const _) hp₀_p).trans (by simp)
    have h8η : 8 * η < ε := by have hle : η ≤ ε / 10 := min_le_right _ _; linarith
    have hL10 := hp₀_L1 0
    linarith

private lemma tripleHaarConv_sub_trigPoly_le {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableAdd₂ K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {f : K → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ k, f k ∈ Set.Icc 0 1)
    {p : K → ℂ} (hp_cont : Continuous p) (hp_bd : ∀ k, ‖p k‖ ≤ 3)
    (r s t : ℤ) (z : K) :
    ‖(tripleHaarConv m f r s t z : ℂ) -
        ∫ k : K, ∫ s₁ : K, ∫ s₂ : K,
          p (k + t • s₁) * p (k + t • s₂) * p (k + z - r • s₁ - s • s₂) ∂m ∂m ∂m‖ ≤
      13 * ∫ k : K, ‖(f k : ℂ) - p k‖ ∂m := by
  let fc : K → ℂ := fun k ↦ (f k : ℂ)
  have hfc_meas : Measurable fc := Complex.continuous_ofReal.measurable.comp hf_meas
  have hfc_bd : ∀ k, ‖fc k‖ ≤ 1 := fun k ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf_mem k).1]; exact (hf_mem k).2
  let m1 : K × K × K → K := fun q ↦ q.1 + t • q.2.1
  let m2 : K × K × K → K := fun q ↦ q.1 + t • q.2.2
  let m3 : K × K × K → K := fun q ↦ q.1 + z - r • q.2.1 - s • q.2.2
  have hm1 : Measurable m1 :=
    measurable_fst.add ((continuous_zsmul t).measurable.comp measurable_snd.fst)
  have hm2 : Measurable m2 :=
    measurable_fst.add ((continuous_zsmul t).measurable.comp measurable_snd.snd)
  have hm3 : Measurable m3 := ((measurable_fst.add measurable_const).sub
    ((continuous_zsmul r).measurable.comp measurable_snd.fst)).sub
    ((continuous_zsmul s).measurable.comp measurable_snd.snd)
  let F : K × K × K → ℂ := fun q ↦ fc (m1 q) * fc (m2 q) * fc (m3 q)
  let P : K × K × K → ℂ := fun q ↦ p (m1 q) * p (m2 q) * p (m3 q)
  have hF_meas : Measurable F :=
    ((hfc_meas.comp hm1).mul (hfc_meas.comp hm2)).mul (hfc_meas.comp hm3)
  have hP_meas : Measurable P :=
    ((hp_cont.measurable.comp hm1).mul (hp_cont.measurable.comp hm2)).mul
      (hp_cont.measurable.comp hm3)
  have hF_bd : ∀ q, ‖F q‖ ≤ 1 := fun q ↦ by
    simp only [F, norm_mul]
    exact ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hfc_bd _)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hfc_bd _))).trans (hfc_bd _)
  have hP_bd : ∀ q, ‖P q‖ ≤ 27 := fun q ↦ by
    simp only [P, norm_mul]
    have h12 : ‖p (m1 q)‖ * ‖p (m2 q)‖ ≤ 9 := by
      nlinarith [norm_nonneg (p (m1 q)), hp_bd (m1 q), hp_bd (m2 q)]
    nlinarith [norm_nonneg (p (m3 q)),
      mul_nonneg (norm_nonneg (p (m1 q))) (norm_nonneg (p (m2 q))), hp_bd (m3 q)]
  have hF_int : Integrable F (m.prod (m.prod m)) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1 (Eventually.of_forall hF_bd)
  have hP_int : Integrable P (m.prod (m.prod m)) :=
    Integrable.of_bound hP_meas.aestronglyMeasurable 27 (Eventually.of_forall hP_bd)
  have hF_conv : (tripleHaarConv m f r s t z : ℂ) =
      ∫ q : K × K × K, F q ∂(m.prod (m.prod m)) := by
    let fR : K × K × K → ℝ := fun q ↦ f (m1 q) * f (m2 q) * f (m3 q)
    have hfR_meas : Measurable fR :=
      ((hf_meas.comp hm1).mul (hf_meas.comp hm2)).mul (hf_meas.comp hm3)
    have hfR_nn : ∀ q, 0 ≤ fR q := fun q ↦
      mul_nonneg (mul_nonneg (hf_mem _).1 (hf_mem _).1) (hf_mem _).1
    have hfR_le : ∀ q, fR q ≤ 1 := fun q ↦
      ((mul_le_of_le_one_right (mul_nonneg (hf_mem _).1 (hf_mem _).1) (hf_mem _).2).trans
        (mul_le_of_le_one_left (hf_mem _).1 (hf_mem _).2)).trans (hf_mem _).2
    have hfR_int : Integrable fR (m.prod (m.prod m)) :=
      integrable_of_nonneg_le hfR_meas hfR_nn hfR_le
    have hreal : tripleHaarConv m f r s t z = ∫ q : K × K × K, fR q ∂(m.prod (m.prod m)) := by
      rw [tripleHaarConv_def]
      have h1 : ∀ k : K, (∫ s₁ : K, ∫ s₂ : K, fR (k, s₁, s₂) ∂m ∂m) =
          ∫ p₂ : K × K, fR (k, p₂) ∂(m.prod m) := fun k ↦
        (integral_prod (fun p₂ : K × K ↦ fR (k, p₂)) (integrable_of_nonneg_le
          (hfR_meas.comp (measurable_const.prodMk measurable_id))
          (fun p₂ ↦ hfR_nn (k, p₂)) (fun p₂ ↦ hfR_le (k, p₂)))).symm
      simp_rw [fR, m1, m2, m3] at h1; simp_rw [h1]; exact (integral_prod _ hfR_int).symm
    rw [hreal, ofReal_integral_eq (m.prod (m.prod m)) hfR_int]
    exact integral_congr_ae (Eventually.of_forall fun q ↦ by simp [F, fR, fc])
  have hP_prod : (∫ k : K, ∫ s₁ : K, ∫ s₂ : K,
        p (k + t • s₁) * p (k + t • s₂) * p (k + z - r • s₁ - s • s₂) ∂m ∂m ∂m) =
      ∫ q : K × K × K, P q ∂(m.prod (m.prod m)) := by
    have h1 : ∀ k : K, (∫ s₁ : K, ∫ s₂ : K, P (k, s₁, s₂) ∂m ∂m) =
        ∫ p₂ : K × K, P (k, p₂) ∂(m.prod m) := fun k ↦
      (integral_prod (fun p₂ : K × K ↦ P (k, p₂)) (Integrable.of_bound
        (hP_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 27
        (Eventually.of_forall fun p₂ ↦ hP_bd (k, p₂)))).symm
    simp_rw [P, m1, m2, m3] at h1; simp_rw [h1]; exact (integral_prod _ hP_int).symm
  rw [hF_conv, hP_prod, ← integral_sub hF_int hP_int]
  let diff : K → ℝ := fun u ↦ ‖fc u - p u‖
  have hdiff_meas : Measurable diff := (hfc_meas.sub hp_cont.measurable).norm
  have hdiff_le : ∀ u, diff u ≤ 4 := fun u ↦
    (norm_sub_le _ _).trans (by linarith [hfc_bd u, hp_bd u])
  let D₁ : K × K × K → ℝ := fun q ↦ diff (m1 q)
  let D₂ : K × K × K → ℝ := fun q ↦ diff (m2 q)
  let D₃ : K × K × K → ℝ := fun q ↦ diff (m3 q)
  have hD₁_int : Integrable D₁ (m.prod (m.prod m)) :=
    integrable_of_nonneg_le (hdiff_meas.comp hm1) (fun _ ↦ norm_nonneg _) (fun _ ↦ hdiff_le _)
  have hD₂_int : Integrable D₂ (m.prod (m.prod m)) :=
    integrable_of_nonneg_le (hdiff_meas.comp hm2) (fun _ ↦ norm_nonneg _) (fun _ ↦ hdiff_le _)
  have hD₃_int : Integrable D₃ (m.prod (m.prod m)) :=
    integrable_of_nonneg_le (hdiff_meas.comp hm3) (fun _ ↦ norm_nonneg _) (fun _ ↦ hdiff_le _)
  have hpt : ∀ q : K × K × K, ‖F q - P q‖ ≤ D₁ q + 3 * D₂ q + 9 * D₃ q := fun q ↦ by
    let a₁ := fc (m1 q); let a₂ := fc (m2 q); let a₃ := fc (m3 q)
    let b₁ := p (m1 q); let b₂ := p (m2 q); let b₃ := p (m3 q)
    have hsp : a₁ * a₂ * a₃ - b₁ * b₂ * b₃ =
        (a₁ - b₁) * a₂ * a₃ + b₁ * (a₂ - b₂) * a₃ + b₁ * b₂ * (a₃ - b₃) := by ring
    change ‖a₁ * a₂ * a₃ - b₁ * b₂ * b₃‖ ≤ _; rw [hsp]
    have ht1 : ‖(a₁ - b₁) * a₂ * a₃‖ ≤ D₁ q := by
      rw [norm_mul, norm_mul]
      exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hfc_bd _)).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hfc_bd _))
    have ht2 : ‖b₁ * (a₂ - b₂) * a₃‖ ≤ 3 * D₂ q := by
      rw [norm_mul, norm_mul]
      have h12 : ‖b₁‖ * ‖a₂ - b₂‖ ≤ 3 * D₂ q :=
        mul_le_mul_of_nonneg_right (hp_bd _) (norm_nonneg _)
      exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (hfc_bd _)).trans h12
    have ht3 : ‖b₁ * b₂ * (a₃ - b₃)‖ ≤ 9 * D₃ q := by
      rw [norm_mul, norm_mul]
      have h12 : ‖b₁‖ * ‖b₂‖ ≤ 9 := by nlinarith [norm_nonneg b₁, hp_bd (m1 q), hp_bd (m2 q)]
      exact mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
    calc ‖(a₁ - b₁) * a₂ * a₃ + b₁ * (a₂ - b₂) * a₃ + b₁ * b₂ * (a₃ - b₃)‖
        ≤ ‖(a₁ - b₁) * a₂ * a₃ + b₁ * (a₂ - b₂) * a₃‖ + ‖b₁ * b₂ * (a₃ - b₃)‖ := norm_add_le _ _
      _ ≤ ‖(a₁ - b₁) * a₂ * a₃‖ + ‖b₁ * (a₂ - b₂) * a₃‖ + ‖b₁ * b₂ * (a₃ - b₃)‖ := by
          linarith [norm_add_le ((a₁ - b₁) * a₂ * a₃) (b₁ * (a₂ - b₂) * a₃)]
      _ ≤ D₁ q + 3 * D₂ q + 9 * D₃ q := by linarith
  have hshift_prod : ∀ (g : K × K → K) (D : K × K × K → ℝ),
      (∀ q, D q = diff (q.1 + g q.2)) → Integrable D (m.prod (m.prod m)) →
      ∫ q : K × K × K, D q ∂(m.prod (m.prod m)) = ∫ k : K, diff k ∂m := fun g D hD hDi ↦ by
    rw [integral_prod_symm _ hDi]
    have hinner : ∀ p₂ : K × K, (∫ k : K, D (k, p₂) ∂m) = ∫ k : K, diff k ∂m := fun p₂ ↦ by
      have hcomm : (fun k : K ↦ D (k, p₂)) = fun k ↦ diff (g p₂ + k) := by
        ext k; rw [hD (k, p₂), add_comm]
      rw [hcomm]; exact integral_add_left_eq_self diff _
    simp_rw [hinner, integral_const, probReal_univ, one_smul]
  have hI₁ := hshift_prod (fun p₂ ↦ t • p₂.1) D₁ (fun _ ↦ rfl) hD₁_int
  have hI₂ := hshift_prod (fun p₂ ↦ t • p₂.2) D₂ (fun _ ↦ rfl) hD₂_int
  have hI₃ := hshift_prod (fun p₂ ↦ z - r • p₂.1 - s • p₂.2) D₃
    (fun q ↦ by dsimp only [D₃, m3]; congr 1; abel) hD₃_int
  have hsum_int : Integrable (fun q ↦ D₁ q + 3 * D₂ q) (m.prod (m.prod m)) :=
    hD₁_int.add (hD₂_int.const_mul 3)
  calc ‖∫ q : K × K × K, (F q - P q) ∂(m.prod (m.prod m))‖
      ≤ ∫ q : K × K × K, ‖F q - P q‖ ∂(m.prod (m.prod m)) := norm_integral_le_integral_norm _
    _ ≤ ∫ q : K × K × K, (D₁ q + 3 * D₂ q + 9 * D₃ q) ∂(m.prod (m.prod m)) :=
        integral_mono (hF_int.sub hP_int).norm (hsum_int.add (hD₃_int.const_mul 9)) hpt
    _ = (∫ q, (D₁ q + 3 * D₂ q) ∂(m.prod (m.prod m))) +
          ∫ q, (9 * D₃ q) ∂(m.prod (m.prod m)) := integral_add hsum_int (hD₃_int.const_mul 9)
    _ = 13 * ∫ k : K, diff k ∂m := by
        rw [integral_add hD₁_int (hD₂_int.const_mul 3), integral_const_mul, integral_const_mul,
          hI₁, hI₂, hI₃]; ring

private lemma trigPoly_tripleHaarConv_eq {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [DecidableEq (Multiplicative K →ₜ* Circle)]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    (S : Finset (Multiplicative K →ₜ* Circle)) (a : (Multiplicative K →ₜ* Circle) → ℂ)
    {r s t : ℤ} (hrst : r + s + t = 0) (z : K) :
    (let p : K → ℂ := fun k ↦ ∑ χ ∈ S, a χ * (χ (Multiplicative.ofAdd k) : ℂ)
     ∫ k : K, ∫ s₁ : K, ∫ s₂ : K,
       p (k + t • s₁) * p (k + t • s₂) * p (k + z - r • s₁ - s • s₂) ∂m ∂m ∂m) =
      ∑ χ ∈ S,
        (a χ * ∑ ψ₁ ∈ S with ψ₁ ^ t = χ ^ r ∧ ψ₁⁻¹ * χ⁻¹ ∈ S, a ψ₁ * a (ψ₁⁻¹ * χ⁻¹)) *
          (χ (Multiplicative.ofAdd z) : ℂ) := by
  dsimp only
  let p : K → ℂ := fun k ↦ ∑ χ ∈ S, a χ * (χ (Multiplicative.ofAdd k) : ℂ)
  have hchar_zsmul : ∀ (χ : Multiplicative K →ₜ* Circle) (c : ℤ) (x : K),
      (χ (Multiplicative.ofAdd (c • x)) : ℂ) = ((χ ^ c) (Multiplicative.ofAdd x) : ℂ) :=
    fun χ c x ↦ by rw [ofAdd_zsmul, map_zpow, ← char_zpow_apply]
  have hint_chi : ∀ (φ : Multiplicative K →ₜ* Circle) (c : ℂ),
      Integrable (fun x : K ↦ c * (φ (Multiplicative.ofAdd x) : ℂ)) m := fun φ _ ↦
    (continuous_const.mul (continuous_subtype_val.comp
      ((map_continuous φ).comp continuous_ofAdd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_triple : ∀ (c : (Multiplicative K →ₜ* Circle) → (Multiplicative K →ₜ* Circle) →
        (Multiplicative K →ₜ* Circle) → ℂ)
      (φ : (Multiplicative K →ₜ* Circle) → (Multiplicative K →ₜ* Circle) →
        (Multiplicative K →ₜ* Circle) → (Multiplicative K →ₜ* Circle)),
      (∫ x : K, ∑ ψ₁ ∈ S, ∑ ψ₂ ∈ S, ∑ χ ∈ S,
          c ψ₁ ψ₂ χ * (φ ψ₁ ψ₂ χ (Multiplicative.ofAdd x) : ℂ) ∂m) =
        ∑ ψ₁ ∈ S, ∑ ψ₂ ∈ S, ∑ χ ∈ S,
          c ψ₁ ψ₂ χ * (if φ ψ₁ ψ₂ χ = 1 then (1 : ℂ) else 0) := fun c φ ↦ by
    rw [integral_finsetSum S fun ψ₁ _ ↦ integrable_finsetSum S fun ψ₂ _ ↦
      integrable_finsetSum S fun χ _ ↦ hint_chi _ _]
    refine Finset.sum_congr rfl fun ψ₁ _ ↦ ?_
    rw [integral_finsetSum S fun ψ₂ _ ↦ integrable_finsetSum S fun χ _ ↦ hint_chi _ _]
    refine Finset.sum_congr rfl fun ψ₂ _ ↦ ?_
    rw [integral_finsetSum S fun χ _ ↦ hint_chi _ _]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [integral_const_mul, integral_character_eq_ite m (φ ψ₁ ψ₂ χ)]
    congr 1; split_ifs <;> rfl
  have hinner_k : ∀ k : K,
      (∫ s₁ : K, ∫ s₂ : K, p (k + t • s₁) * p (k + t • s₂) * p (k + z - r • s₁ - s • s₂) ∂m ∂m) =
        ∑ ψ₁ ∈ S, ∑ ψ₂ ∈ S, ∑ χ ∈ S,
          (a ψ₁ * a ψ₂ * a χ * (χ (Multiplicative.ofAdd z) : ℂ) *
            ((if ψ₁ ^ t * χ ^ (-r) = 1 then (1 : ℂ) else 0) *
              if ψ₂ ^ t * χ ^ (-s) = 1 then (1 : ℂ) else 0)) *
            ((ψ₁ * ψ₂ * χ) (Multiplicative.ofAdd k) : ℂ) := by
    intro k
    have hsplit : ∀ s₁ s₂ : K,
        p (k + t • s₁) * p (k + t • s₂) * p (k + z - r • s₁ - s • s₂) =
          ∑ ψ₁ ∈ S, ∑ ψ₂ ∈ S, ∑ χ ∈ S,
            (a ψ₁ * a ψ₂ * a χ * (χ (Multiplicative.ofAdd z) : ℂ) *
              ((ψ₁ * ψ₂ * χ) (Multiplicative.ofAdd k) : ℂ) *
              ((ψ₁ ^ t * χ ^ (-r)) (Multiplicative.ofAdd s₁) : ℂ)) *
              ((ψ₂ ^ t * χ ^ (-s)) (Multiplicative.ofAdd s₂) : ℂ) := by
      intro s₁ s₂; dsimp only [p]
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ψ₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ψ₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      have he1 : (ψ₁ (Multiplicative.ofAdd (k + t • s₁)) : ℂ) =
          (ψ₁ (Multiplicative.ofAdd k) : ℂ) * ((ψ₁ ^ t) (Multiplicative.ofAdd s₁) : ℂ) := by
        rw [ofAdd_add, map_mul, Circle.coe_mul, hchar_zsmul]
      have he2 : (ψ₂ (Multiplicative.ofAdd (k + t • s₂)) : ℂ) =
          (ψ₂ (Multiplicative.ofAdd k) : ℂ) * ((ψ₂ ^ t) (Multiplicative.ofAdd s₂) : ℂ) := by
        rw [ofAdd_add, map_mul, Circle.coe_mul, hchar_zsmul]
      have he3 : (χ (Multiplicative.ofAdd (k + z - r • s₁ - s • s₂)) : ℂ) =
          (χ (Multiplicative.ofAdd k) : ℂ) * (χ (Multiplicative.ofAdd z) : ℂ) *
            ((χ ^ (-r)) (Multiplicative.ofAdd s₁) : ℂ) *
            ((χ ^ (-s)) (Multiplicative.ofAdd s₂) : ℂ) := by
        have hadd : k + z - r • s₁ - s • s₂ = k + z + (-r) • s₁ + (-s) • s₂ := by
          rw [neg_smul, neg_smul]; abel
        rw [hadd, ofAdd_add, ofAdd_add, ofAdd_add, map_mul, map_mul, map_mul,
          Circle.coe_mul, Circle.coe_mul, Circle.coe_mul, hchar_zsmul, hchar_zsmul]
      simp only [ContinuousMonoidHom.mul_apply, Circle.coe_mul, he1, he2, he3]; ring
    have hinner_s₂ : ∀ s₁ : K,
        (∫ s₂ : K, p (k + t • s₁) * p (k + t • s₂) * p (k + z - r • s₁ - s • s₂) ∂m) =
          ∑ ψ₁ ∈ S, ∑ ψ₂ ∈ S, ∑ χ ∈ S,
            (a ψ₁ * a ψ₂ * a χ * (χ (Multiplicative.ofAdd z) : ℂ) *
              (if ψ₂ ^ t * χ ^ (-s) = 1 then (1 : ℂ) else 0) *
              ((ψ₁ * ψ₂ * χ) (Multiplicative.ofAdd k) : ℂ)) *
              ((ψ₁ ^ t * χ ^ (-r)) (Multiplicative.ofAdd s₁) : ℂ) := fun s₁ ↦ by
      refine (integral_congr_ae (Eventually.of_forall (hsplit s₁))).trans ?_
      rw [hint_triple]
      exact Finset.sum_congr rfl fun ψ₁ _ ↦ Finset.sum_congr rfl fun ψ₂ _ ↦
        Finset.sum_congr rfl fun χ _ ↦ by ring
    refine (integral_congr_ae (Eventually.of_forall hinner_s₂)).trans ?_
    rw [hint_triple]
    exact Finset.sum_congr rfl fun ψ₁ _ ↦ Finset.sum_congr rfl fun ψ₂ _ ↦
      Finset.sum_congr rfl fun χ _ ↦ by ring
  refine (integral_congr_ae (Eventually.of_forall hinner_k)).trans ?_
  rw [hint_triple]
  have hcomm : (∑ ψ₁ ∈ S, ∑ ψ₂ ∈ S, ∑ χ ∈ S,
        (a ψ₁ * a ψ₂ * a χ * (χ (Multiplicative.ofAdd z) : ℂ) *
          ((if ψ₁ ^ t * χ ^ (-r) = 1 then (1 : ℂ) else 0) *
            if ψ₂ ^ t * χ ^ (-s) = 1 then (1 : ℂ) else 0)) *
          if ψ₁ * ψ₂ * χ = 1 then (1 : ℂ) else 0) =
      ∑ χ ∈ S, ∑ ψ₁ ∈ S, ∑ ψ₂ ∈ S,
        a ψ₁ * a ψ₂ * a χ * (χ (Multiplicative.ofAdd z) : ℂ) *
          ((if ψ₁ ^ t * χ ^ (-r) = 1 then (1 : ℂ) else 0) *
            (if ψ₂ ^ t * χ ^ (-s) = 1 then (1 : ℂ) else 0) *
            if ψ₁ * ψ₂ * χ = 1 then (1 : ℂ) else 0) := by
    rw [Finset.sum_congr rfl fun ψ₁ _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun χ _ ↦ Finset.sum_congr rfl fun ψ₁ _ ↦
      Finset.sum_congr rfl fun ψ₂ _ ↦ by ring
  rw [hcomm]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  have hcollapse : ∀ ψ₁ ∈ S,
      (∑ ψ₂ ∈ S, a ψ₁ * a ψ₂ * a χ * (χ (Multiplicative.ofAdd z) : ℂ) *
        ((if ψ₁ ^ t * χ ^ (-r) = 1 then (1 : ℂ) else 0) *
          (if ψ₂ ^ t * χ ^ (-s) = 1 then (1 : ℂ) else 0) *
          if ψ₁ * ψ₂ * χ = 1 then (1 : ℂ) else 0)) =
      if ψ₁ ^ t = χ ^ r ∧ ψ₁⁻¹ * χ⁻¹ ∈ S then
        (a χ * (a ψ₁ * a (ψ₁⁻¹ * χ⁻¹))) * (χ (Multiplicative.ofAdd z) : ℂ) else 0 := by
    intro ψ₁ _
    by_cases hpow : ψ₁ ^ t = χ ^ r
    · have hpow1 : ψ₁ ^ t * χ ^ (-r) = 1 := by rw [hpow, zpow_neg, mul_inv_cancel]
      have hcond2 : ((ψ₁⁻¹ * χ⁻¹) ^ t * χ ^ (-s)) = 1 := by
        rw [mul_zpow, inv_zpow, inv_zpow, hpow, ← zpow_neg, ← zpow_neg, mul_assoc,
          ← zpow_add, ← zpow_add, show -r + (-t + -s) = 0 by omega, zpow_zero]
      have huniq : ∀ ψ₂ : Multiplicative K →ₜ* Circle, ψ₁ * ψ₂ * χ = 1 ↔ ψ₂ = ψ₁⁻¹ * χ⁻¹ :=
        fun ψ₂ ↦ ⟨fun h ↦ by calc ψ₂ = ψ₁⁻¹ * (ψ₁ * ψ₂ * χ) * χ⁻¹ := by group
            _ = ψ₁⁻¹ * 1 * χ⁻¹ := by rw [h]
            _ = ψ₁⁻¹ * χ⁻¹ := by group, fun h ↦ by rw [h]; group⟩
      by_cases hmem : ψ₁⁻¹ * χ⁻¹ ∈ S
      · simp only [hpow, hmem, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single (ψ₁⁻¹ * χ⁻¹)]
        · rw [← hpow, hpow1, hcond2, (huniq _).mpr rfl]; simp; ring
        · intro ψ₂ _ hne; simp [(huniq ψ₂).not.mpr hne]
        · intro hno; exact absurd hmem hno
      · simp only [hmem, and_false, ↓reduceIte]
        exact Finset.sum_eq_zero fun ψ₂ hψ₂ ↦ by
          simp [(huniq ψ₂).not.mpr (fun heq ↦ hmem (heq ▸ hψ₂))]
    · simp only [hpow, false_and, ↓reduceIte]
      have hpow_ne : ψ₁ ^ t * χ ^ (-r) ≠ 1 := fun h1 ↦ hpow <| by
        calc ψ₁ ^ t = (ψ₁ ^ t * χ ^ (-r)) * χ ^ r := by
              rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
          _ = χ ^ r := by rw [h1, one_mul]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp only [hpow_ne, ↓reduceIte, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hcollapse, ← Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]

private lemma card_char_zpow_fiber_le {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [DecidableEq (Multiplicative K →ₜ* Circle)]
    {ρ : ℤ →+ K} (hρ : DenseRange ρ) {k : ℤ} (hk : k ≠ 0)
    (T : Finset (Multiplicative K →ₜ* Circle)) (γ : Multiplicative K →ₜ* Circle) :
    (T.filter fun χ ↦ χ ^ k = γ).card ≤ k.natAbs := by
  let eval1 : (Multiplicative K →ₜ* Circle) → ℂ := fun χ ↦ (χ (Multiplicative.ofAdd (ρ 1)) : ℂ)
  have heval1_inj : Function.Injective eval1 := fun χ₁ χ₂ h ↦ by
    ext x
    have hZ : ∀ n : ℤ, χ₁ (Multiplicative.ofAdd (ρ n)) = χ₂ (Multiplicative.ofAdd (ρ n)) := by
      intro n
      have h1 : χ₁ (Multiplicative.ofAdd (ρ 1)) = χ₂ (Multiplicative.ofAdd (ρ 1)) := Subtype.ext h
      have hn : ρ n = n • ρ 1 := by simpa using map_zsmul ρ n 1
      rw [hn, ofAdd_zsmul, map_zpow, map_zpow, h1]
    have heq := hρ.equalizer
      (continuous_subtype_val.comp ((map_continuous χ₁).comp continuous_ofAdd))
      (continuous_subtype_val.comp ((map_continuous χ₂).comp continuous_ofAdd))
      (funext fun n ↦ congrArg Subtype.val (hZ n))
    have hx := congrFun heq (Multiplicative.toAdd x)
    change (χ₁ (Multiplicative.ofAdd (Multiplicative.toAdd x)) : ℂ) =
      (χ₂ (Multiplicative.ofAdd (Multiplicative.toAdd x)) : ℂ) at hx
    rw [ofAdd_toAdd] at hx; exact hx
  let P : Polynomial ℂ := Polynomial.X ^ k.natAbs -
    Polynomial.C ((γ (Multiplicative.ofAdd (ρ 1)) : ℂ) ^ (if 0 ≤ k then (1 : ℤ) else -1))
  have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (Int.natAbs_pos.mpr hk) _
  have hroots_le : (T.filter fun χ ↦ χ ^ k = γ).card ≤ P.roots.toFinset.card := by
    refine Finset.card_le_card_of_injOn eval1 (fun χ hχ ↦ ?_) (fun _ _ _ _ h ↦ heval1_inj h)
    rw [Finset.mem_coe, Finset.mem_filter] at hχ
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
    have hpow :
        (χ (Multiplicative.ofAdd (ρ 1)) : ℂ) ^ k = (γ (Multiplicative.ofAdd (ρ 1)) : ℂ) := by
      have h0 := congrArg (fun φ : Multiplicative K →ₜ* Circle ↦
        (φ (Multiplicative.ofAdd (ρ 1)) : ℂ)) hχ.2
      rwa [char_zpow_apply, Circle.coe_zpow] at h0
    rcases le_or_gt 0 k with hk_nn | hk_neg
    · simp only [hk_nn, ↓reduceIte, zpow_one]
      rw [← zpow_natCast, Int.natAbs_of_nonneg hk_nn, hpow]
    · simp only [hk_neg.not_ge, ↓reduceIte]
      rw [← zpow_natCast, Int.ofNat_natAbs_of_nonpos hk_neg.le, zpow_neg, zpow_neg, zpow_one, hpow]
  calc (T.filter fun χ ↦ χ ^ k = γ).card ≤ P.roots.toFinset.card := hroots_le
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = k.natAbs := Polynomial.natDegree_X_pow_sub_C _

private lemma norm_pair_sum_le {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [DecidableEq (Multiplicative K →ₜ* Circle)]
    {ρ : ℤ →+ K} (hρ : DenseRange ρ) {r s t : ℤ} (hr : r ≠ 0) (hs : s ≠ 0) (hrst : r + s + t = 0)
    (S : Finset (Multiplicative K →ₜ* Circle)) (a : (Multiplicative K →ₜ* Circle) → ℂ)
    (ha_l2 : ∑ χ ∈ S, ‖a χ‖ ^ 2 ≤ 1) :
    ∑ χ ∈ S, ∑ ψ₁ ∈ S with ψ₁ ^ t = χ ^ r ∧ ψ₁⁻¹ * χ⁻¹ ∈ S, ‖a ψ₁‖ * ‖a (ψ₁⁻¹ * χ⁻¹)‖ ≤
      Real.sqrt ((r.natAbs : ℝ) * (s.natAbs : ℝ)) := by
  let pairs := (S ×ˢ S).filter fun p : (Multiplicative K →ₜ* Circle) × _ ↦
    p.2 ^ t = p.1 ^ r ∧ p.2⁻¹ * p.1⁻¹ ∈ S
  have hpair_eq :
      ∑ χ ∈ S, ∑ ψ₁ ∈ S with ψ₁ ^ t = χ ^ r ∧ ψ₁⁻¹ * χ⁻¹ ∈ S, ‖a ψ₁‖ * ‖a (ψ₁⁻¹ * χ⁻¹)‖ =
        ∑ p ∈ pairs, ‖a p.2‖ * ‖a (p.2⁻¹ * p.1⁻¹)‖ := by
    simp only [pairs]; rw [Finset.sum_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun χ _ ↦ Finset.sum_filter _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq pairs
    (fun p ↦ ‖a p.2‖) (fun p ↦ ‖a (p.2⁻¹ * p.1⁻¹)‖)
  have hfiber_sum : ∀ {k : ℤ}, k ≠ 0 →
      ∑ q ∈ (S ×ˢ S).filter fun q ↦ q.1 ^ k = q.2 ^ t, ‖a q.2‖ ^ 2 ≤ (k.natAbs : ℝ) :=
    fun {k} hk ↦ by
      calc ∑ q ∈ (S ×ˢ S).filter fun q ↦ q.1 ^ k = q.2 ^ t, ‖a q.2‖ ^ 2
          = ∑ ψ ∈ S, ∑ χ ∈ S with χ ^ k = ψ ^ t, ‖a ψ‖ ^ 2 := by
              rw [Finset.sum_filter, Finset.sum_product_right]
              exact Finset.sum_congr rfl fun ψ _ ↦ (Finset.sum_filter _ _).symm
        _ ≤ ∑ ψ ∈ S, (k.natAbs : ℝ) * ‖a ψ‖ ^ 2 := Finset.sum_le_sum fun ψ _ ↦ by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (card_char_zpow_fiber_le hρ hk S (ψ ^ t))) (sq_nonneg _)
        _ = (k.natAbs : ℝ) * ∑ ψ ∈ S, ‖a ψ‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (k.natAbs : ℝ) := by
              simpa only [mul_one] using mul_le_mul_of_nonneg_left ha_l2 (Nat.cast_nonneg k.natAbs)
  have hsum1 : ∑ p ∈ pairs, ‖a p.2‖ ^ 2 ≤ (r.natAbs : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
      rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1.symm⟩)
      fun _ _ _ ↦ sq_nonneg _).trans (hfiber_sum hr)
  have hsum2 : ∑ p ∈ pairs, ‖a (p.2⁻¹ * p.1⁻¹)‖ ^ 2 ≤ (s.natAbs : ℝ) := by
    let phi : (Multiplicative K →ₜ* Circle) × (Multiplicative K →ₜ* Circle) →
        (Multiplicative K →ₜ* Circle) × (Multiplicative K →ₜ* Circle) :=
      fun p ↦ (p.1, p.2⁻¹ * p.1⁻¹)
    have hphi_inj : Set.InjOn phi (pairs : Set _) := fun p₁ _ p₂ _ h ↦ by
      have h1 : p₁.1 = p₂.1 := (Prod.ext_iff.mp h).1
      have h2 : p₁.2⁻¹ * p₁.1⁻¹ = p₂.2⁻¹ * p₂.1⁻¹ := (Prod.ext_iff.mp h).2
      rw [h1] at h2; exact Prod.ext h1 (inv_injective (mul_right_cancel h2))
    have himg_sub : pairs.image phi ⊆ (S ×ˢ S).filter fun q ↦ q.1 ^ s = q.2 ^ t := by
      rintro q hq; rw [Finset.mem_image] at hq; rcases hq with ⟨p, hp, rfl⟩
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp.1).1, hp.2.2⟩, ?_⟩
      change p.1 ^ s = (p.2⁻¹ * p.1⁻¹) ^ t
      rw [mul_zpow, inv_zpow, inv_zpow, hp.2.1, ← zpow_neg, ← zpow_neg, ← zpow_add]
      congr 1; omega
    calc ∑ p ∈ pairs, ‖a (p.2⁻¹ * p.1⁻¹)‖ ^ 2
        = ∑ q ∈ pairs.image phi, ‖a q.2‖ ^ 2 :=
            (Finset.sum_image (f := fun q ↦ ‖a q.2‖ ^ 2) hphi_inj).symm
      _ ≤ ∑ q ∈ (S ×ˢ S).filter fun q ↦ q.1 ^ s = q.2 ^ t, ‖a q.2‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ sq_nonneg _
      _ ≤ (s.natAbs : ℝ) := hfiber_sum hs
  rw [hpair_eq]
  exact Real.le_sqrt_of_sq_le
    (hcs.trans (mul_le_mul hsum1 hsum2
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)))

private lemma exists_bohrSet_support_tripleHaarConv_aux {K : Type*} [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {ρ : ℤ →+ K} (hρ : DenseRange ρ) {r s t : ℤ} (hr : r ≠ 0) (hs : s ≠ 0)
    (hrst : r + s + t = 0) {f : K → ℝ} (hf_meas : Measurable f)
    (hf_mem : ∀ k, f k ∈ Set.Icc 0 1) {δ : ℝ} (hδ : 0 < δ) (hδ_int : δ ≤ ∫ k : K, f k ∂m) :
    ∃ χ : Fin ⌊(1 / brEta r s δ) ^ 2⌋₊ → (Multiplicative ℤ →ₜ* Circle),
      bohrSet χ (brLowerConst δ / (3 * brCoeffBound r s)) ⊆
        Function.support (fun n : ℤ ↦ tripleHaarConv m f r s t (ρ n)) := by
  classical
  let c₀ : ℝ := brLowerConst δ; have hc₀_pos : 0 < c₀ := brLowerConst_pos hδ
  let M : ℝ := brCoeffBound r s; have hM_pos : 0 < M := brCoeffBound_pos r s
  let η : ℝ := brEta r s δ; have hη_pos : 0 < η := brEta_pos r s hδ
  have hzero_ge : c₀ ≤ tripleHaarConv m f r s t (ρ 0) := by
    rw [map_zero]
    simpa only [c₀, brLowerConst, brCornerN, Nat.cast_max, Nat.cast_one] using
      tripleHaarConv_zero_ge m hρ hrst hf_meas hf_mem hδ hδ_int
  obtain ⟨S, a, hp_bd, ha_l2, hL1_lt⟩ :=
    exists_l2Unit_trigPoly_approx_L1 m hf_meas hf_mem (by positivity : 0 < c₀ / 78)
  dsimp only at hp_bd ha_l2 hL1_lt
  let p : K → ℂ := fun k ↦ ∑ χ ∈ S, a χ * (χ (Multiplicative.ofAdd k) : ℂ)
  have hp_cont : Continuous p := continuous_finsetSum S fun χ _ ↦
    continuous_const.mul (continuous_subtype_val.comp ((map_continuous χ).comp continuous_ofAdd))
  let b : (Multiplicative K →ₜ* Circle) → ℂ := fun χ ↦
    a χ * ∑ ψ₁ ∈ S with ψ₁ ^ t = χ ^ r ∧ ψ₁⁻¹ * χ⁻¹ ∈ S, a ψ₁ * a (ψ₁⁻¹ * χ⁻¹)
  let Sbig : Finset (Multiplicative K →ₜ* Circle) := S.filter fun χ ↦ η < ‖a χ‖
  let Ssmall : Finset (Multiplicative K →ₜ* Circle) := S.filter fun χ ↦ ‖a χ‖ ≤ η
  have hcard_big : Sbig.card ≤ ⌊(1 / η) ^ 2⌋₊ := by
    have hsum_big : (Sbig.card : ℝ) * η ^ 2 ≤ 1 := by
      calc (Sbig.card : ℝ) * η ^ 2 = ∑ _χ ∈ Sbig, η ^ 2 := by simp [Finset.sum_const]
        _ ≤ ∑ χ ∈ Sbig, ‖a χ‖ ^ 2 := Finset.sum_le_sum fun χ hχ ↦
            sq_le_sq' (by linarith [(Finset.mem_filter.mp hχ).2]) (Finset.mem_filter.mp hχ).2.le
        _ ≤ ∑ χ ∈ S, ‖a χ‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
        _ ≤ 1 := ha_l2
    exact Nat.le_floor <| by
      have h1 := (le_div_iff₀ (sq_pos_of_pos hη_pos)).mpr hsum_big
      rwa [one_div, inv_pow, ← one_div]
  have hpair_bd := norm_pair_sum_le hρ hr hs hrst S a ha_l2
  have hb_norm_le : ∀ χ : Multiplicative K →ₜ* Circle,
      ‖b χ‖ ≤ ‖a χ‖ * ∑ ψ₁ ∈ S with ψ₁ ^ t = χ ^ r ∧ ψ₁⁻¹ * χ⁻¹ ∈ S,
        ‖a ψ₁‖ * ‖a (ψ₁⁻¹ * χ⁻¹)‖ := fun χ ↦ by
    dsimp only [b]; rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)) (norm_nonneg _)
  have hsmall_sum : ∑ χ ∈ Ssmall, ‖b χ‖ ≤ c₀ / 6 := by
    have h1 : ∑ χ ∈ Ssmall, ‖b χ‖ ≤
        η * ∑ χ ∈ Ssmall, ∑ ψ₁ ∈ S with ψ₁ ^ t = χ ^ r ∧ ψ₁⁻¹ * χ⁻¹ ∈ S,
          ‖a ψ₁‖ * ‖a (ψ₁⁻¹ * χ⁻¹)‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun χ hχ ↦ (hb_norm_le χ).trans
        (mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hχ).2
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    have h2 : ∑ χ ∈ Ssmall, ∑ ψ₁ ∈ S with ψ₁ ^ t = χ ^ r ∧ ψ₁⁻¹ * χ⁻¹ ∈ S,
          ‖a ψ₁‖ * ‖a (ψ₁⁻¹ * χ⁻¹)‖ ≤ Real.sqrt ((r.natAbs : ℝ) * (s.natAbs : ℝ)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hpair_bd
    have hM_ne : brCoeffBound r s ≠ 0 := hM_pos.ne'
    calc ∑ χ ∈ Ssmall, ‖b χ‖ ≤ η * Real.sqrt ((r.natAbs : ℝ) * (s.natAbs : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hη_pos.le)
      _ ≤ η * M := mul_le_mul_of_nonneg_left (by simp [M, brCoeffBound]) hη_pos.le
      _ = c₀ / 6 := by dsimp only [η, brEta, M, c₀]; field_simp [hM_ne]
  have hbig_sum : ∑ χ ∈ Sbig, ‖b χ‖ ≤ M := by
    have ha_le1 : ∀ χ ∈ S, ‖a χ‖ ≤ 1 := fun χ hχ ↦ by
      have hsq : ‖a χ‖ ^ 2 ≤ 1 :=
        (Finset.single_le_sum (f := fun ψ ↦ ‖a ψ‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hχ).trans ha_l2
      nlinarith [norm_nonneg (a χ)]
    calc ∑ χ ∈ Sbig, ‖b χ‖ ≤ ∑ χ ∈ S, ‖b χ‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ norm_nonneg _
      _ ≤ ∑ χ ∈ S, 1 * ∑ ψ₁ ∈ S with ψ₁ ^ t = χ ^ r ∧ ψ₁⁻¹ * χ⁻¹ ∈ S,
            ‖a ψ₁‖ * ‖a (ψ₁⁻¹ * χ⁻¹)‖ := Finset.sum_le_sum fun χ hχ ↦ (hb_norm_le χ).trans
          (mul_le_mul_of_nonneg_right (ha_le1 χ hχ)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ ≤ Real.sqrt ((r.natAbs : ℝ) * (s.natAbs : ℝ)) := by simpa only [one_mul] using hpair_bd
      _ ≤ M := by simp [M, brCoeffBound]
  let d : ℕ := ⌊(1 / η) ^ 2⌋₊
  let pad : Fin d → (Multiplicative K →ₜ* Circle) := fun i ↦
    if h : i.1 < Sbig.card then (Sbig.equivFin.symm ⟨i.1, h⟩).1 else 1
  let coeff : Fin d → ℂ := fun i ↦
    if h : i.1 < Sbig.card then b (Sbig.equivFin.symm ⟨i.1, h⟩).1 else 0
  let pull : (Multiplicative K →ₜ* Circle) → (Multiplicative ℤ →ₜ* Circle) := fun φ ↦
    φ.comp
      { toFun := fun n ↦ Multiplicative.ofAdd (ρ (Multiplicative.toAdd n))
        map_one' := by simp
        map_mul' := fun x y ↦ by
          change Multiplicative.ofAdd (ρ (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
          rw [map_add, ofAdd_add]
        continuous_toFun := continuous_of_discreteTopology }
  let χs : Fin d → (Multiplicative ℤ →ₜ* Circle) := fun i ↦ pull (pad i)
  refine ⟨χs, ?_⟩
  have hsum_split : ∀ {β : Type} [AddCommMonoid β] (g : (Multiplicative K →ₜ* Circle) → β),
      (∑ i : Fin d, if h : i.1 < Sbig.card then g (Sbig.equivFin.symm ⟨i.1, h⟩).1 else 0) =
        ∑ χ ∈ Sbig, g χ := fun g ↦ by
    let sIdx : Finset (Fin d) := Finset.univ.filter fun i ↦ i.1 < Sbig.card
    have heq : (∑ i : Fin d, if h : i.1 < Sbig.card then
          g (Sbig.equivFin.symm ⟨i.1, h⟩).1 else 0) =
        ∑ i ∈ sIdx, if h : i.1 < Sbig.card then g (Sbig.equivFin.symm ⟨i.1, h⟩).1 else 0 :=
      (Finset.sum_filter_of_ne fun i _ hi ↦ by by_contra h; simp [h] at hi).symm
    rw [heq]
    refine Finset.sum_bij (fun i hi ↦ (Sbig.equivFin.symm ⟨i.1, (Finset.mem_filter.mp hi).2⟩).1)
      (fun i hi ↦ (Sbig.equivFin.symm ⟨i.1, (Finset.mem_filter.mp hi).2⟩).2)
      (fun i₁ _ i₂ _ h ↦ Fin.ext
        (congrArg (Fin.val : Fin Sbig.card → ℕ) (Sbig.equivFin.symm.injective (Subtype.ext h))))
      (fun χ hχ ↦ ⟨⟨(Sbig.equivFin ⟨χ, hχ⟩).1,
          Nat.lt_of_lt_of_le (Sbig.equivFin ⟨χ, hχ⟩).2 hcard_big⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Sbig.equivFin ⟨χ, hχ⟩).2⟩, by
          simp only [Fin.eta, Equiv.symm_apply_apply]⟩)
      (fun i hi ↦ by simp only [(Finset.mem_filter.mp hi).2, ↓reduceDIte])
  have hsum_coeff_le : ∑ i : Fin d, ‖coeff i‖ ≤ M := by
    have hterm : ∀ i : Fin d, ‖coeff i‖ =
        if h : i.1 < Sbig.card then ‖b (Sbig.equivFin.symm ⟨i.1, h⟩).1‖ else 0 :=
      fun i ↦ by by_cases hi : i.1 < Sbig.card <;> simp [coeff, hi]
    simp_rw [hterm]; rw [hsum_split fun χ ↦ ‖b χ‖]; exact hbig_sum
  have happrox : ∀ n : ℤ,
      ‖(tripleHaarConv m f r s t (ρ n) : ℂ) -
          ∑ i : Fin d, coeff i * (χs i (Multiplicative.ofAdd n) : ℂ)‖ ≤ c₀ / 3 := by
    intro n
    have h1 := tripleHaarConv_sub_trigPoly_le m hf_meas hf_mem hp_cont hp_bd r s t (ρ n)
    have h2 := trigPoly_tripleHaarConv_eq m S a hrst (ρ n)
    have htrig_diff :
        (∑ χ ∈ S, b χ * (χ (Multiplicative.ofAdd (ρ n)) : ℂ)) -
          (∑ i : Fin d, coeff i * (χs i (Multiplicative.ofAdd n) : ℂ)) =
        ∑ χ ∈ Ssmall, b χ * (χ (Multiplicative.ofAdd (ρ n)) : ℂ) := by
      have hpart : (∑ χ ∈ S, b χ * (χ (Multiplicative.ofAdd (ρ n)) : ℂ)) =
          (∑ χ ∈ Sbig, b χ * (χ (Multiplicative.ofAdd (ρ n)) : ℂ)) +
            (∑ χ ∈ Ssmall, b χ * (χ (Multiplicative.ofAdd (ρ n)) : ℂ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not S (fun χ ↦ η < ‖a χ‖)]
        congr 1; simp only [Ssmall, not_lt]
      have hsub : (∑ i : Fin d, coeff i * (χs i (Multiplicative.ofAdd n) : ℂ)) =
          ∑ χ ∈ Sbig, b χ * (χ (Multiplicative.ofAdd (ρ n)) : ℂ) := by
        have hterm : ∀ i : Fin d, coeff i * (χs i (Multiplicative.ofAdd n) : ℂ) =
            if h : i.1 < Sbig.card then
              b (Sbig.equivFin.symm ⟨i.1, h⟩).1 *
                ((Sbig.equivFin.symm ⟨i.1, h⟩).1 (Multiplicative.ofAdd (ρ n)) : ℂ)
            else 0 := fun i ↦ by
          by_cases hi : i.1 < Sbig.card
          · simp only [coeff, χs, pad, pull, hi, ↓reduceDIte]; rfl
          · simp [coeff, hi]
        simp_rw [hterm]
        exact hsum_split fun χ ↦ b χ * (χ (Multiplicative.ofAdd (ρ n)) : ℂ)
      rw [hpart, hsub]; ring
    have hsmall_n : ‖∑ χ ∈ Ssmall, b χ * (χ (Multiplicative.ofAdd (ρ n)) : ℂ)‖ ≤ c₀ / 6 :=
      ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun χ _ ↦ by
        rw [norm_mul, Circle.norm_coe, mul_one])).trans hsmall_sum
    have hfull := h1.trans (mul_le_mul_of_nonneg_left hL1_lt.le (by norm_num))
    dsimp only [p] at hfull; rw [h2] at hfull
    calc ‖(tripleHaarConv m f r s t (ρ n) : ℂ) -
            ∑ i : Fin d, coeff i * (χs i (Multiplicative.ofAdd n) : ℂ)‖
        = ‖((tripleHaarConv m f r s t (ρ n) : ℂ) -
              ∑ χ ∈ S, b χ * (χ (Multiplicative.ofAdd (ρ n)) : ℂ)) +
            ((∑ χ ∈ S, b χ * (χ (Multiplicative.ofAdd (ρ n)) : ℂ)) -
              ∑ i : Fin d, coeff i * (χs i (Multiplicative.ofAdd n) : ℂ))‖ := by ring_nf
      _ ≤ ‖(tripleHaarConv m f r s t (ρ n) : ℂ) -
              ∑ χ ∈ S, b χ * (χ (Multiplicative.ofAdd (ρ n)) : ℂ)‖ +
            ‖(∑ χ ∈ S, b χ * (χ (Multiplicative.ofAdd (ρ n)) : ℂ)) -
              ∑ i : Fin d, coeff i * (χs i (Multiplicative.ofAdd n) : ℂ)‖ := norm_add_le _ _
      _ ≤ 13 * (c₀ / 78) + c₀ / 6 := by rw [htrig_diff]; exact add_le_add hfull hsmall_n
      _ = c₀ / 3 := by ring
  exact bohrSet_subset_support_of_approx_trigSum hc₀_pos hzero_ge happrox hM_pos hsum_coeff_le

/-- **Quantitative Bohr extraction for the support of `tripleHaarConv`**: on a monothetic compact
Hausdorff abelian group `K` (`ρ : ℤ →+ K` with `DenseRange ρ`), given nonzero integer weights
`r, s, t` with `r + s + t = 0` and measurable `f : K → [0, 1]` with `δ ≤ ∫ k, f k ∂m` (`δ > 0`),
there exist `bergelsonRuzsaRank r s δ` characters on `ℤ` whose Bohr neighborhood of radius
`brLowerConst δ / (3 * brCoeffBound r s)` lies in `Function.support (tripleHaarConv m f r s t ∘ ρ)`.
-/
theorem exists_bohrSet_support_tripleHaarConv {K : Type*} [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {ρ : ℤ →+ K} (hρ : DenseRange ρ) {r s t : ℤ} (hr : r ≠ 0) (hs : s ≠ 0)
    (hrst : r + s + t = 0) {f : K → ℝ} (hf_meas : Measurable f)
    (hf_mem : ∀ k, f k ∈ Set.Icc 0 1) {δ : ℝ} (hδ : 0 < δ) (hδ_int : δ ≤ ∫ k : K, f k ∂m) :
    ∃ χ : Fin (bergelsonRuzsaRank r s δ) → (Multiplicative ℤ →ₜ* Circle),
      bohrSet χ
          (δ ^ 4 / (64 * (max 1 (cornersTheoremBound (δ / 36)) : ℝ) ^ 4) /
            (3 * (Real.sqrt ((r.natAbs : ℝ) * (s.natAbs : ℝ)) + 1))) ⊆
        Function.support (fun n : ℤ ↦ tripleHaarConv m f r s t (ρ n)) := by
  obtain ⟨χ₀, hχ₀⟩ :=
    exists_bohrSet_support_tripleHaarConv_aux m hρ hr hs hrst hf_meas hf_mem hδ hδ_int
  let χ : Fin (bergelsonRuzsaRank r s δ) → (Multiplicative ℤ →ₜ* Circle) :=
    Fin.snoc (α := fun _ ↦ Multiplicative ℤ →ₜ* Circle) χ₀ 1
  refine ⟨χ, Subset.trans ?_ hχ₀⟩
  intro n hn i
  have hi := hn i.castSucc
  change ‖(χ i.castSucc (Multiplicative.ofAdd n) : ℂ) - 1‖ < _ at hi
  dsimp only [χ] at hi; rw [Fin.snoc_castSucc] at hi
  simpa only [brLowerConst, brCornerN, brCoeffBound, Nat.cast_max, Nat.cast_one] using hi

/-- **Quantitative Bergelson–Ruzsa Bohr extraction on monothetic compact rotations**: under the
hypotheses of `exists_bohrSet_support_tripleHaarConv`, the `t`-scaled support
`(t • ·) '' Function.support (fun n : ℤ ↦ tripleHaarConv m f r s t (ρ n))` contains a Bohr
neighborhood of `0` in `ℤ` of rank `bergelsonRuzsaRank r s δ` and radius
`bergelsonRuzsaRadius r s t δ`. -/
theorem exists_bohrSet_bergelsonRuzsa_of_tripleHaarConv {K : Type*} [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {ρ : ℤ →+ K} (hρ : DenseRange ρ) {r s t : ℤ} (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (hrst : r + s + t = 0) {f : K → ℝ} (hf_meas : Measurable f)
    (hf_mem : ∀ k, f k ∈ Set.Icc 0 1) {δ : ℝ} (hδ : 0 < δ) (hδ_int : δ ≤ ∫ k : K, f k ∂m) :
    ∃ χ : Fin (bergelsonRuzsaRank r s δ) → (Multiplicative ℤ →ₜ* Circle),
      bohrSet χ (bergelsonRuzsaRadius r s t δ) ⊆
        (t • ·) '' Function.support (fun n : ℤ ↦ tripleHaarConv m f r s t (ρ n)) := by
  obtain ⟨χ₀, hχ₀⟩ :=
    exists_bohrSet_support_tripleHaarConv_aux m hρ hr hs hrst hf_meas hf_mem hδ hδ_int
  obtain ⟨χ, hχ⟩ := exists_bohrSet_subset_zsmul_bohrSet_int ht χ₀
    (brLowerConst δ / (3 * brCoeffBound r s))
  exact ⟨χ, hχ.trans (Set.image_mono hχ₀)⟩

end QuantitativeBohrExtraction

end Papers.arxiv_2108_01302

end
