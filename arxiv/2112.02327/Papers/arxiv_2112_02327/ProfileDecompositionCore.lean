module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Zhao, "Cocompact imbedding theorem for
   functions of bounded variation into Lorentz spaces", arXiv:2112.02327,
   https://arxiv.org/abs/2112.02327. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02327.Prelims

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.BoundedVariation.Compactness
import TauCeti.Analysis.BoundedVariation.PolarDecomposition
import TauCeti.Analysis.BoundedVariation.TotalVariation
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.Analysis.BoundedVariation.VariationMeasure
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Lp

/-!
# Core Analytical Ingredients for Profile Decomposition in $\dot{BV}(\mathbb{R}^N)$

This module establishes analytical building blocks for Theorem 2.4 of Lin Zhao,
*Cocompact imbedding theorem for functions of bounded variation into Lorentz spaces*
(`arXiv:2112.02327v1`, Section 2):

1. `Papers.arxiv_2112_02327.exists_subseq_tendstoWeak_dotBV`: weak sequential compactness of
   norm-bounded sequences in $\dot{BV}(\mathbb{R}^N)$ ($N \ge 2$).
2. `Papers.arxiv_2112_02327.IsOrthogonalScaleShift`,
   `Papers.arxiv_2112_02327.IsOrthogonalScaleShift.symm`, and
   `Papers.arxiv_2112_02327.tendstoWeak_scaleShift_symm_comp_zero`: asymptotic orthogonality of
   dyadic scaling-translation frames and weak vanishing of relative group actions.
3. `Papers.arxiv_2112_02327.variationMeasure_singleton_eq_zero`: non-atomicity of the total
   variation measure for functions in $\dot{BV}(\mathbb{R}^N)$ ($N \ge 2$).
-/

public section

namespace Papers.arxiv_2112_02327

open Filter MeasureTheory Metric Module Set TopologicalSpace Topology TauCeti BoundedVariation
open scoped ENNReal NNReal Topology Distributions RealInnerProductSpace

/-! ### Weak Sequential Compactness in $\dot{BV}(\mathbb{R}^N)$ -/

section WeakCompactness

private lemma nontrivial_euclideanSpace_of_neZero (N : ℕ) [NeZero N] :
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  Module.nontrivial_of_finrank_pos
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne N))

private lemma setLIntegral_enorm_le_holder_oneStar {N : ℕ} (hN : 2 ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : AEStronglyMeasurable u volume)
    (S : Set (EuclideanSpace ℝ (Fin N))) :
    ∫⁻ x in S, ‖u x‖ₑ ∂volume ≤
      eLpNorm u (dotBVSobolevExp N) (volume.restrict S) *
        (volume S) ^ (1 - 1 / (dotBVSobolevExp N).toReal) := by
  have hp1 : (1 : ℝ≥0∞) ≤ dotBVSobolevExp N := one_le_dotBVSobolevExp hN
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict S) hp1 hu.restrict
  rw [eLpNorm_one_eq_lintegral_eNorm hu.restrict, ENNReal.toReal_one, div_one,
    Measure.restrict_apply_univ] at hle
  exact hle

private lemma tendstoInMeasure_of_tendsto_setLIntegral_enorm {N : ℕ}
    {u : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {w₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ∀ k, AEStronglyMeasurable (u k) volume) (hw₀ : AEStronglyMeasurable w₀ volume)
    {S : Set (EuclideanSpace ℝ (Fin N))}
    (hlim : Tendsto (fun k ↦ ∫⁻ x in S, ‖u k x - w₀ x‖ₑ ∂volume) atTop (𝓝 0)) :
    TendstoInMeasure (volume.restrict S) u atTop w₀ := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
  refine hlim.congr fun k ↦ ?_
  rw [eLpNorm_one_eq_lintegral_eNorm ((hu k).sub hw₀).restrict]
  rfl

private lemma memLp_oneStar_of_tendsto_setLIntegral {N : ℕ} (hN : 2 ≤ N)
    {u : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {w₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ∀ k, AEStronglyMeasurable (u k) volume) (hw₀ : AEStronglyMeasurable w₀ volume)
    (hconv : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K →
      Tendsto (fun k ↦ ∫⁻ x in K, ‖u k x - w₀ x‖ₑ ∂volume) atTop (𝓝 0))
    {C : ℝ≥0∞} (hC : C < ∞)
    (hbdd : ∀ k, eLpNorm (u k) (dotBVSobolevExp N) volume ≤ C) :
    MemLp w₀ (dotBVSobolevExp N) volume := by
  let E := EuclideanSpace ℝ (Fin N)
  set p := dotBVSobolevExp N
  have hp0 : p ≠ 0 := dotBVSobolevExp_ne_zero hN
  have hptop : p ≠ ∞ := dotBVSobolevExp_ne_top N
  set pR : ℝ := p.toReal
  have hpR_pos : 0 < pR := ENNReal.toReal_pos hp0 hptop
  have hball_bound (m : ℕ) : ∫⁻ x in closedBall (0 : E) (m + 1), ‖w₀ x‖ₑ ^ pR ∂volume ≤ C ^ pR := by
    let B : Set E := closedBall (0 : E) (m + 1)
    have htm :=
      tendstoInMeasure_of_tendsto_setLIntegral_enorm hu hw₀ (hconv B (isCompact_closedBall _ _))
    obtain ⟨ψ, hψ_mono, hae⟩ := htm.exists_seq_tendsto_ae
    have hae_lim : ∀ᵐ x ∂volume.restrict B,
        ‖w₀ x‖ₑ ^ pR = liminf (fun j ↦ ‖u (ψ j) x‖ₑ ^ pR) atTop := by
      filter_upwards [hae] with x hx
      have hcont : Continuous fun r : ℝ ↦ ‖r‖ₑ ^ pR := by
        have h1 : (fun r : ℝ ↦ ‖r‖ₑ ^ pR) =
            (fun y : ℝ ↦ ENNReal.ofReal y) ∘ (fun r : ℝ ↦ |r| ^ pR) := by
          ext r
          simp [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpR_pos.le]
        rw [h1]
        exact ENNReal.continuous_ofReal.comp (continuous_abs.rpow_const fun _ ↦ Or.inr hpR_pos.le)
      exact ((hcont.tendsto (w₀ x)).comp hx).liminf_eq.symm
    calc ∫⁻ x in B, ‖w₀ x‖ₑ ^ pR ∂volume
        = ∫⁻ x in B, liminf (fun j ↦ ‖u (ψ j) x‖ₑ ^ pR) atTop ∂volume := lintegral_congr_ae hae_lim
      _ ≤ liminf (fun j ↦ ∫⁻ x in B, ‖u (ψ j) x‖ₑ ^ pR ∂volume) atTop :=
          lintegral_liminf_le' fun j ↦ ((hu (ψ j)).restrict.eNorm.pow_const pR)
      _ ≤ liminf (fun j ↦ ∫⁻ x, ‖u (ψ j) x‖ₑ ^ pR ∂volume) atTop :=
          liminf_le_liminf (.of_forall fun j ↦ setLIntegral_le_lintegral B _)
      _ ≤ C ^ pR := by
          refine liminf_le_of_frequently_le' (Eventually.frequently (.of_forall fun j ↦ ?_))
          have hlp := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (hu (ψ j))
          have hle := ENNReal.rpow_le_rpow (hbdd (ψ j)) hpR_pos.le
          rw [hlp, ← ENNReal.rpow_mul, one_div_mul_cancel hpR_pos.ne', ENNReal.rpow_one] at hle
          exact hle
  have huniv : ∫⁻ x, ‖w₀ x‖ₑ ^ pR ∂volume ≤ C ^ pR := by
    let f_seq : ℕ → E → ℝ≥0∞ := fun m ↦ (closedBall (0 : E) (m + 1)).indicator fun x ↦ ‖w₀ x‖ₑ ^ pR
    have hmono : ∀ x : E, Monotone fun m ↦ f_seq m x := fun x m n hmn ↦ by
      dsimp only [f_seq]
      exact indicator_le_indicator_of_subset
        (closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hmn 1))
        (fun _ ↦ zero_le) x
    have hsup : (fun x ↦ ‖w₀ x‖ₑ ^ pR) = fun x ↦ ⨆ m : ℕ, f_seq m x := by
      ext x
      refine le_antisymm ?_ (iSup_le fun m ↦ indicator_le_self _ _ x)
      obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
      have hx_mem : x ∈ closedBall (0 : E) (m + 1) := by
        rw [mem_closedBall, dist_zero_right]
        exact hm.le.trans (by linarith)
      calc ‖w₀ x‖ₑ ^ pR = f_seq m x := (indicator_of_mem hx_mem fun y ↦ ‖w₀ y‖ₑ ^ pR).symm
        _ ≤ ⨆ m : ℕ, f_seq m x := le_iSup (fun m : ℕ ↦ f_seq m x) m
    rw [hsup, lintegral_iSup' (fun _ ↦ (hw₀.eNorm.pow_const pR).indicator measurableSet_closedBall)
      (.of_forall hmono)]
    refine iSup_le fun m ↦ ?_
    rw [lintegral_indicator measurableSet_closedBall]
    exact hball_bound m
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hw₀]
  exact (ENNReal.rpow_le_rpow huniv (one_div_nonneg.2 hpR_pos.le)).trans_lt
    (lt_top_iff_ne_top.2 (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hpR_pos.le)
      (ENNReal.rpow_ne_top_of_nonneg hpR_pos.le hC.ne)))

/-- **Weak sequential compactness in $\dot{BV}(\mathbb{R}^N)$ (`N ≥ 2`).** Every norm-bounded
sequence in $\dot{BV}(\mathbb{R}^N)$ admits a weakly convergent subsequence whose limit satisfies
`‖w‖ ≤ M`. -/
theorem exists_subseq_tendstoWeak_dotBV {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {v : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    {M : ℝ} (hM : ∀ k, ‖v k‖ ≤ M) :
    ∃ (w : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) (φ : ℕ → ℕ),
      StrictMono φ ∧ DotBV.TendstoWeak atTop (v ∘ φ) w ∧ ‖w‖ ≤ M := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_neZero N
  let E := EuclideanSpace ℝ (Fin N)
  have hM0 : 0 ≤ M := (norm_nonneg (v 0)).trans (hM 0)
  set p := dotBVSobolevExp N
  have hp0 : p ≠ 0 := dotBVSobolevExp_ne_zero hN
  have hptop : p ≠ ∞ := dotBVSobolevExp_ne_top N
  have hexp_nn : 0 ≤ 1 - 1 / p.toReal := by
    rw [sub_nonneg, div_le_one (ENNReal.toReal_pos hp0 hptop)]
    simpa using ENNReal.toReal_mono hptop (one_le_dotBVSobolevExp hN)
  set C_lor : ℝ≥0∞ :=
    dotBVSobolevSharpConst (volume : Measure E) * ENNReal.ofReal M
  have hC_lor_lt : C_lor < ∞ :=
    ENNReal.mul_lt_top (dotBVSobolevSharpConst_lt_top volume) ENNReal.ofReal_lt_top
  have hlor_bdd (k : ℕ) : eLpNorm (v k : E → ℝ) p volume ≤ C_lor := by
    have h1 := (dotBV_lorentz_embedding hN (one_le_dotBVSobolevExp hN) (v k)).1
    rw [eLorentzNorm_same_eq_eLpNorm (v k).locallyIntegrable.aestronglyMeasurable] at h1
    exact h1.trans (mul_le_mul_right (by
      rw [← _root_.ofReal_norm (v k)]
      exact ENNReal.ofReal_le_ofReal (hM k)) _)
  have hloc_bdd : ∀ K : Set E, IsCompact K → K ⊆ (⊤ : Opens E) →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ U ≤ (⊤ : Opens E) ∧ ∃ B : ℝ≥0,
        ∀ k, ∫⁻ x in U, ‖(v k : E → ℝ) x‖ₑ ∂volume ≤ B ∧
          totalVariationOn volume U (v k : E → ℝ) ≤ B := by
    intro K hK _
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : E)
    let U : Opens E := ⟨ball 0 (max R 1), isOpen_ball⟩
    have hU_fin : volume (U : Set E) ≠ ∞ := measure_ball_lt_top.ne
    let B_enn : ℝ≥0∞ :=
      C_lor * (volume (U : Set E)) ^ (1 - 1 / p.toReal) + ENNReal.ofReal M
    have hB_lt : B_enn < ∞ := ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top hC_lor_lt (ENNReal.rpow_ne_top_of_nonneg hexp_nn hU_fin).lt_top,
        ENNReal.ofReal_lt_top⟩
    refine ⟨U, fun x hx ↦ ?_, le_top, B_enn.toNNReal, fun k ↦ ?_⟩
    · have hxR : ‖x‖ < R := by simpa [mem_ball_zero_iff] using hKR hx
      change x ∈ ball (0 : E) (max R 1)
      rw [mem_ball_zero_iff]
      exact lt_of_lt_of_le hxR (le_max_left R 1)
    · rw [ENNReal.coe_toNNReal hB_lt.ne]
      refine ⟨?_, ?_⟩
      · calc ∫⁻ x in U, ‖(v k : E → ℝ) x‖ₑ ∂volume
            ≤ eLpNorm (v k : E → ℝ) p (volume.restrict (U : Set E)) *
                (volume (U : Set E)) ^ (1 - 1 / p.toReal) :=
              setLIntegral_enorm_le_holder_oneStar hN (v k).locallyIntegrable.aestronglyMeasurable _
          _ ≤ C_lor * (volume (U : Set E)) ^ (1 - 1 / p.toReal) :=
              mul_le_mul_left
                ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hlor_bdd k)) _
          _ ≤ B_enn := le_self_add
      · calc totalVariationOn volume U (v k : E → ℝ)
            ≤ totalVariationOn volume ⊤ (v k : E → ℝ) := totalVariationOn_mono le_top
          _ = ENNReal.ofReal ‖v k‖ := (DotBV.ofReal_norm (v k)).symm
          _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (hM k)
          _ ≤ B_enn := le_add_self
  obtain ⟨w₀, hw₀_loc, φ, hφ, hconv⟩ :=
    exists_subseq_tendsto_setLIntegral_enorm_sub_of_totalVariationOn_le
      (fun k ↦ (v k).locallyIntegrable.aestronglyMeasurable.restrict) hloc_bdd
  have hw₀_loc' : LocallyIntegrable w₀ volume := locallyIntegrableOn_univ.1 hw₀_loc
  have htv_le : totalVariationOn volume ⊤ w₀ ≤ ENNReal.ofReal M := by
    refine (totalVariationOn_le_liminf
      (.of_forall fun j ↦ (v (φ j)).locallyIntegrable.locallyIntegrableOn _)
      hw₀_loc fun K hK _ ↦ hconv K hK (subset_univ K)).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently (.of_forall fun j ↦ ?_))
    rw [← DotBV.ofReal_norm (v (φ j))]
    exact ENNReal.ofReal_le_ofReal (hM (φ j))
  have hw₀_lp : MemLp w₀ p volume :=
    memLp_oneStar_of_tendsto_setLIntegral hN
      (fun j ↦ (v (φ j)).locallyIntegrable.aestronglyMeasurable)
      hw₀_loc'.aestronglyMeasurable (fun K hK ↦ hconv K hK (subset_univ K))
      hC_lor_lt fun j ↦ hlor_bdd (φ j)
  have hw₀_van : VanishesAtInfinity w₀ volume :=
    VanishesAtInfinity.of_memLp hw₀_lp (zero_lt_one.trans (one_lt_dotBVSobolevExp hN))
      (lt_top_iff_ne_top.2 hptop)
  have hw₀_mem : MemDotBV volume w₀ :=
    memDotBV_iff.2 ⟨hw₀_loc', hw₀_van, htv_le.trans_lt ENNReal.ofReal_lt_top⟩
  let w : DotBV (volume : Measure E) := DotBV.ofFunction w₀ hw₀_mem
  have hconv_w : ∀ K : Set E, IsCompact K →
      Tendsto (fun j ↦ ∫⁻ x in K, ‖((v ∘ φ) j : E → ℝ) x - (w : E → ℝ) x‖ₑ ∂volume)
        atTop (𝓝 0) := by
    intro K hK
    refine (hconv K hK (subset_univ K)).congr fun j ↦ lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [DotBV.coeFn_ofFunction w₀ hw₀_mem] with x hx
    simp only [w, Function.comp_def]
    rw [hx]
  refine ⟨w, φ, hφ, DotBV.tendstoWeak_of_tendsto_lintegral_of_bdd hconv_w
    ⟨M, .of_forall fun j ↦ hM (φ j)⟩, ?_⟩
  rw [DotBV.norm_def, DotBV.totalVariationOn_ofFunction]
  exact ENNReal.toReal_le_of_le_ofReal hM0 htv_le

end WeakCompactness

/-! ### Pairwise Scale-Center Orthogonality -/

section Orthogonality

/-- Asymptotic orthogonality of two dyadic scaling-translation parameter sequences `(j₁, y₁)` and
`(j₂, y₂)` in `ℤ × ℝ^N`: `|j₁ k - j₂ k| + 2^{j₁ k} ‖y₁ k - y₂ k‖ → ∞`. -/
def IsOrthogonalScaleShift (N : ℕ) (j₁ j₂ : ℕ → ℤ)
    (y₁ y₂ : ℕ → EuclideanSpace ℝ (Fin N)) : Prop :=
  Tendsto (fun k ↦ |(j₁ k : ℝ) - (j₂ k : ℝ)| + (2 : ℝ) ^ (j₁ k) * ‖y₁ k - y₂ k‖) atTop atTop

/-- Definitional unfolding of `IsOrthogonalScaleShift`. -/
theorem isOrthogonalScaleShift_def (N : ℕ) (j₁ j₂ : ℕ → ℤ)
    (y₁ y₂ : ℕ → EuclideanSpace ℝ (Fin N)) :
    IsOrthogonalScaleShift N j₁ j₂ y₁ y₂ ↔
      Tendsto (fun k ↦ |(j₁ k : ℝ) - (j₂ k : ℝ)| + (2 : ℝ) ^ (j₁ k) * ‖y₁ k - y₂ k‖)
        atTop atTop :=
  Iff.rfl

/-- Simp and grind characterization of `IsOrthogonalScaleShift`. -/
@[simp, grind =]
theorem isOrthogonalScaleShift_iff (N : ℕ) (j₁ j₂ : ℕ → ℤ)
    (y₁ y₂ : ℕ → EuclideanSpace ℝ (Fin N)) :
    IsOrthogonalScaleShift N j₁ j₂ y₁ y₂ ↔
      Tendsto (fun k ↦ |(j₁ k : ℝ) - (j₂ k : ℝ)| + (2 : ℝ) ^ (j₁ k) * ‖y₁ k - y₂ k‖)
        atTop atTop :=
  Iff.rfl

/-- Symmetry of pairwise scale-center orthogonality `IsOrthogonalScaleShift`. -/
theorem IsOrthogonalScaleShift.symm {N : ℕ} {j₁ j₂ : ℕ → ℤ}
    {y₁ y₂ : ℕ → EuclideanSpace ℝ (Fin N)} (h : IsOrthogonalScaleShift N j₁ j₂ y₁ y₂) :
    IsOrthogonalScaleShift N j₂ j₁ y₂ y₁ := by
  rw [isOrthogonalScaleShift_def, Filter.tendsto_atTop] at h ⊢
  intro b
  set B : ℝ := max b 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right b 1)
  filter_upwards [h (B + B * (2 : ℝ) ^ B)] with k hk
  have habs : |(j₂ k : ℝ) - (j₁ k : ℝ)| = |(j₁ k : ℝ) - (j₂ k : ℝ)| := abs_sub_comm _ _
  have hnorm : ‖y₂ k - y₁ k‖ = ‖y₁ k - y₂ k‖ := norm_sub_rev _ _
  by_cases hdiff : B ≤ |(j₁ k : ℝ) - (j₂ k : ℝ)|
  · have hnn : 0 ≤ (2 : ℝ) ^ (j₂ k) * ‖y₂ k - y₁ k‖ := by positivity
    linarith [le_max_left b 1]
  · push Not at hdiff
    have hshift_gt : B * (2 : ℝ) ^ B < (2 : ℝ) ^ (j₁ k) * ‖y₁ k - y₂ k‖ := by linarith
    have hexp_ge : -B ≤ (j₂ k : ℝ) - (j₁ k : ℝ) := by
      have := (abs_lt.mp hdiff).2
      linarith
    have hpow_ge : ((2 : ℝ) ^ B)⁻¹ ≤ (2 : ℝ) ^ (j₂ k - j₁ k) := by
      rw [← Real.rpow_intCast (2 : ℝ), Int.cast_sub, ← Real.rpow_neg two_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp_ge
    have hprod : (2 : ℝ) ^ (j₂ k) * ‖y₂ k - y₁ k‖ =
        (2 : ℝ) ^ (j₂ k - j₁ k) * ((2 : ℝ) ^ (j₁ k) * ‖y₁ k - y₂ k‖) := by
      rw [hnorm, ← mul_assoc, ← zpow_add₀ two_ne_zero]
      congr 2; abel
    have hge_B : B ≤ (2 : ℝ) ^ (j₂ k) * ‖y₂ k - y₁ k‖ := by
      rw [hprod]
      have h1 : ((2 : ℝ) ^ B)⁻¹ * (B * (2 : ℝ) ^ B) ≤
          (2 : ℝ) ^ (j₂ k - j₁ k) * ((2 : ℝ) ^ (j₁ k) * ‖y₁ k - y₂ k‖) :=
        mul_le_mul hpow_ge hshift_gt.le (by positivity) (by positivity)
      have h2 : ((2 : ℝ) ^ B)⁻¹ * (B * (2 : ℝ) ^ B) = B := by
        have h2B : (2 : ℝ) ^ B ≠ 0 := (Real.rpow_pos_of_pos two_pos B).ne'
        field_simp [h2B]
      linarith
    have habs_nn : 0 ≤ |(j₂ k : ℝ) - (j₁ k : ℝ)| := abs_nonneg _
    linarith [le_max_left b 1]

private lemma scaleShift_symm_comp_eq {N : ℕ} [NeZero N] (j₁ j₂ : ℤ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin N))
    (w : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    (DotBV.scaleShift (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) j₁ y₁).symm
        (DotBV.scaleShift j₂ y₂ w) =
      DotBV.scaleShift (j₂ - j₁) ((2 : ℝ) ^ j₁ • (y₂ - y₁)) w := by
  have _ := nontrivial_euclideanSpace_of_neZero N
  rw [DotBV.scaleShift_symm, DotBV.scaleShift_comp]
  congr 2
  · abel
  · rw [neg_neg, sub_eq_add_neg, smul_add, smul_neg, add_comm]

private lemma tendsto_setLIntegral_scaleShift_testFunction {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ))
    {m : ℕ → ℤ} {z : ℕ → EuclideanSpace ℝ (Fin N)}
    (horth : Tendsto (fun k ↦ |(m k : ℝ)| + ‖z k‖) atTop atTop)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) :
    Tendsto (fun k ↦ ∫⁻ x in K,
      ‖(DotBV.scaleShift (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))
        (m k) (z k) (DotBV.ofFunction (φ : EuclideanSpace ℝ (Fin N) → ℝ)
          ((φ.contDiff.of_le (by simp)).memDotBV_of_hasCompactSupport
            φ.hasCompactSupport)) : EuclideanSpace ℝ (Fin N) → ℝ) x‖ₑ ∂volume)
      atTop (𝓝 0) := by
  have _ := nontrivial_euclideanSpace_of_neZero N
  let E := EuclideanSpace ℝ (Fin N)
  let hφ_mem : MemDotBV (volume : Measure E) (φ : E → ℝ) :=
    (φ.contDiff.of_le (by simp)).memDotBV_of_hasCompactSupport φ.hasCompactSupport
  let wφ := DotBV.ofFunction (φ : E → ℝ) hφ_mem
  have hd : Module.finrank ℝ E = N := finrank_euclideanSpace_fin
  have hN1_pos : (0 : ℤ) < (N : ℤ) - 1 := by omega
  obtain ⟨R₁, hKR₁⟩ := hK.isBounded.subset_ball (0 : E)
  obtain ⟨R₂, hφR₂⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : E)
  set R₁' : ℝ := max R₁ 1
  set R₂' : ℝ := max R₂ 1
  let Mφ : ℝ := ‖φ.toCompactlySupportedContinuousMap.toBoundedContinuousFunction‖
  have hMφ : ∀ x : E, |φ x| ≤ Mφ := fun x ↦ by
    simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm
      φ.toCompactlySupportedContinuousMap.toBoundedContinuousFunction ⟨x, trivial⟩
  have hIφ_lt : ∫⁻ x : E, ‖φ x‖ₑ ∂volume < ∞ :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).hasFiniteIntegral
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨L : ℕ, hL1, hL2⟩ : ∃ L : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ (((N : ℤ) - 1) * (-(L : ℤ))) * Mφ) * volume K ≤ ε ∧
      ENNReal.ofReal ((2 : ℝ) ^ (-(L : ℤ))) * (∫⁻ x : E, ‖φ x‖ₑ ∂volume) ≤ ε := by
    have ht1 : Tendsto (fun L : ℕ ↦
        ENNReal.ofReal ((2 : ℝ) ^ (((N : ℤ) - 1) * (-(L : ℤ))) * Mφ) * volume K) atTop (𝓝 0) := by
      have hexp : Tendsto (fun L : ℕ ↦ ((2 : ℝ)⁻¹) ^ ((N - 1) * L) * Mφ) atTop (𝓝 0) := by
        have hpow : Tendsto (fun L : ℕ ↦ ((2 : ℝ)⁻¹) ^ ((N - 1) * L)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_id.nsmul_atTop (by omega : 0 < N - 1))
        simpa using hpow.mul_const Mφ
      have hrew : ∀ L : ℕ, (2 : ℝ) ^ (((N : ℤ) - 1) * (-(L : ℤ))) * Mφ =
          ((2 : ℝ)⁻¹) ^ ((N - 1) * L) * Mφ := by
        intro L; congr 1
        have hcast : ((N : ℤ) - 1) * (-(L : ℤ)) = -(((N - 1) * L : ℕ) : ℤ) := by
          have : 1 ≤ N := by omega
          push_cast [Nat.cast_sub this]; ring
        rw [hcast, zpow_neg, zpow_natCast, inv_pow]
      simp_rw [hrew]
      simpa using
        ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hexp) (Or.inr hK.measure_lt_top.ne)
    have ht2 : Tendsto (fun L : ℕ ↦
        ENNReal.ofReal ((2 : ℝ) ^ (-(L : ℤ))) * (∫⁻ x : E, ‖φ x‖ₑ ∂volume)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun L : ℕ ↦ ((2 : ℝ)⁻¹) ^ L) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hrew : ∀ L : ℕ, (2 : ℝ) ^ (-(L : ℤ)) = ((2 : ℝ)⁻¹) ^ L := by
        intro L; rw [zpow_neg, zpow_natCast, inv_pow]
      simp_rw [hrew]
      simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hpow) (Or.inr hIφ_lt.ne)
    obtain ⟨L, hL⟩ :=
      ((ht1.eventually (ge_mem_nhds hε)).and (ht2.eventually (ge_mem_nhds hε))).exists
    exact ⟨L, hL.1, hL.2⟩
  rw [Filter.tendsto_atTop] at horth
  filter_upwards [horth ((L : ℝ) + R₁' + (2 : ℝ) ^ (L : ℤ) * R₂' + 1)] with k hk
  have hae : (fun x ↦ ‖(DotBV.scaleShift (m k) (z k) wφ : E → ℝ) x‖ₑ) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal ((2 : ℝ) ^ (((N : ℤ) - 1) * m k)) *
        ‖φ ((2 : ℝ) ^ (m k) • (x - z k))‖ₑ := by
    filter_upwards [DotBV.scaleShift_apply_ae (μ := (volume : Measure E)) (m k) (z k) wφ,
      dotBVScaleShiftFun_congr_ae (μ := (volume : Measure E)) (m k) (z k)
        (DotBV.coeFn_ofFunction (φ : E → ℝ) hφ_mem)] with x h1 h2
    rw [h1.trans h2, hd, dotBVScaleShiftFun_apply, eNorm_mul, Real.eNorm_eq_ofReal_abs,
      abs_of_pos (zpow_pos two_pos _)]
  rw [lintegral_congr_ae (ae_restrict_of_ae hae)]
  rcases le_or_gt (m k) (-(L : ℤ)) with hm_neg | hm_gt_neg
  · calc ∫⁻ x in K, ENNReal.ofReal ((2 : ℝ) ^ (((N : ℤ) - 1) * m k)) *
          ‖φ ((2 : ℝ) ^ (m k) • (x - z k))‖ₑ ∂volume
        ≤ ∫⁻ _ in K, ENNReal.ofReal ((2 : ℝ) ^ (((N : ℤ) - 1) * (-(L : ℤ))) * Mφ) ∂volume := by
          refine setLIntegral_mono' hK.measurableSet fun x _ ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (zpow_nonneg two_pos.le _)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (hMφ _) (abs_nonneg _) (by positivity))
          exact zpow_le_zpow_right₀ one_le_two (mul_le_mul_of_nonneg_left hm_neg hN1_pos.le)
      _ = ENNReal.ofReal ((2 : ℝ) ^ (((N : ℤ) - 1) * (-(L : ℤ))) * Mφ) * volume K :=
          setLIntegral_const K _
      _ ≤ ε := hL1
  · rcases le_or_gt (L : ℤ) (m k) with hm_pos | hm_lt_pos
    · set r : ℝ := (2 : ℝ) ^ (m k)
      have hr_pos : 0 < r := zpow_pos two_pos _
      let T : E ≃ₜ E := (Homeomorph.subRight (z k)).trans (Homeomorph.smul (Units.mk0 r hr_pos.ne'))
      have hT_map : Measure.map T.toMeasurableEquiv (volume : Measure E) =
          ENNReal.ofReal (|r ^ N|⁻¹) • volume := by
        have hme : Measurable (fun x : E ↦ x - z k) := by fun_prop
        rw [show (T.toMeasurableEquiv : E → E) = (r • ·) ∘ (· - z k) from funext fun _ ↦ rfl,
          ← Measure.map_map (measurable_const_smul r) hme,
          (measurePreserving_sub_right volume (z k)).map_eq,
          Measure.map_addHaar_smul volume hr_pos.ne', hd, abs_inv]
      have hchange : ∫⁻ x : E, ‖φ ((2 : ℝ) ^ (m k) • (x - z k))‖ₑ ∂volume =
          ENNReal.ofReal (|r ^ N|⁻¹) * ∫⁻ u : E, ‖φ u‖ₑ ∂volume := by
        have h1 := lintegral_map_equiv (μ := (volume : Measure E))
          (fun u : E ↦ ‖φ u‖ₑ) T.toMeasurableEquiv
        rw [hT_map, lintegral_smul_measure, smul_eq_mul] at h1
        exact h1.symm
      have hpow_eq : ENNReal.ofReal ((2 : ℝ) ^ (((N : ℤ) - 1) * m k)) *
          ENNReal.ofReal (|r ^ N|⁻¹) = ENNReal.ofReal ((2 : ℝ) ^ (-(m k))) := by
        rw [← ENNReal.ofReal_mul (zpow_nonneg two_pos.le _)]
        congr 1
        rw [abs_of_pos (pow_pos hr_pos N)]
        have hrN : (r ^ N)⁻¹ = (2 : ℝ) ^ (-((N : ℤ) * m k)) := by
          simp [r, ← zpow_natCast, ← zpow_mul, zpow_neg, mul_comm]
        rw [hrN, ← zpow_add₀ two_ne_zero]
        congr 1; ring
      calc ∫⁻ x in K, ENNReal.ofReal ((2 : ℝ) ^ (((N : ℤ) - 1) * m k)) *
            ‖φ ((2 : ℝ) ^ (m k) • (x - z k))‖ₑ ∂volume
          ≤ ∫⁻ x : E, ENNReal.ofReal ((2 : ℝ) ^ (((N : ℤ) - 1) * m k)) *
              ‖φ ((2 : ℝ) ^ (m k) • (x - z k))‖ₑ ∂volume := setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal ((2 : ℝ) ^ (((N : ℤ) - 1) * m k)) *
              (ENNReal.ofReal (|r ^ N|⁻¹) * ∫⁻ u : E, ‖φ u‖ₑ ∂volume) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hchange]
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-(m k))) * ∫⁻ u : E, ‖φ u‖ₑ ∂volume := by
            rw [← mul_assoc, hpow_eq]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(L : ℤ))) * ∫⁻ u : E, ‖φ u‖ₑ ∂volume :=
            mul_le_mul_left
              (ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ one_le_two (neg_le_neg hm_pos))) _
        _ ≤ ε := hL2
    · have hm_abs : |(m k : ℝ)| < (L : ℝ) := by
        rw [abs_lt]
        exact ⟨by exact_mod_cast hm_gt_neg, by exact_mod_cast hm_lt_pos⟩
      have hz_gt : R₁' + (2 : ℝ) ^ (L : ℤ) * R₂' < ‖z k‖ := by linarith
      have hzero : ∫⁻ x in K, ENNReal.ofReal ((2 : ℝ) ^ (((N : ℤ) - 1) * m k)) *
          ‖φ ((2 : ℝ) ^ (m k) • (x - z k))‖ₑ ∂volume = 0 := by
        refine setLIntegral_eq_zero hK.measurableSet fun x hxK ↦ ?_
        have hx1 : ‖x‖ < R₁' :=
          (by simpa [mem_ball_zero_iff] using hKR₁ hxK : ‖x‖ < R₁).trans_le (le_max_left R₁ 1)
        have hnot : (2 : ℝ) ^ (m k) • (x - z k) ∉ tsupport φ := by
          intro hmem
          have hy2 : ‖(2 : ℝ) ^ (m k) • (x - z k)‖ < R₂' :=
            (by simpa [mem_ball_zero_iff] using hφR₂ hmem : ‖_‖ < R₂).trans_le (le_max_left R₂ 1)
          rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg two_pos.le _)] at hy2
          have hsub_lt : ‖x - z k‖ < (2 : ℝ) ^ (-m k) * R₂' := by
            have := mul_lt_mul_of_pos_left hy2 (zpow_pos two_pos (-m k))
            rwa [← mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, one_mul] at this
          have hpow_le : (2 : ℝ) ^ (-m k) ≤ (2 : ℝ) ^ (L : ℤ) :=
            zpow_le_zpow_right₀ one_le_two (by omega)
          have hsub_le : ‖x - z k‖ ≤ (2 : ℝ) ^ (L : ℤ) * R₂' :=
            hsub_lt.le.trans (mul_le_mul_of_nonneg_right hpow_le (by positivity))
          have htri : ‖z k‖ ≤ ‖x‖ + ‖x - z k‖ := by
            simpa only [sub_sub_cancel] using norm_sub_le x (x - z k)
          linarith
        simp [image_eq_zero_of_notMem_tsupport hnot]
      rw [hzero]; exact zero_le

private lemma tendstoWeak_scaleShift_zero_of_orth {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {m : ℕ → ℤ} {z : ℕ → EuclideanSpace ℝ (Fin N)}
    (horth : Tendsto (fun k ↦ |(m k : ℝ)| + ‖z k‖) atTop atTop)
    (w : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    DotBV.TendstoWeak atTop (fun k ↦ DotBV.scaleShift (m k) (z k) w) 0 := by
  have _ := nontrivial_euclideanSpace_of_neZero N
  let E := EuclideanSpace ℝ (Fin N)
  set p := dotBVSobolevExp N
  have hp0 : p ≠ 0 := dotBVSobolevExp_ne_zero hN
  have hptop : p ≠ ∞ := dotBVSobolevExp_ne_top N
  have hexp_nn : 0 ≤ 1 - 1 / p.toReal := by
    rw [sub_nonneg, div_le_one (ENNReal.toReal_pos hp0 hptop)]
    simpa using ENNReal.toReal_mono hptop (one_le_dotBVSobolevExp hN)
  refine DotBV.tendstoWeak_of_tendsto_lintegral_of_bdd (fun K hK ↦ ?_)
    ⟨‖w‖, .of_forall fun k ↦
      ((DotBV.scaleShift (μ := (volume : Measure E)) (m k) (z k)).norm_map w).le⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hK_fin : volume K ≠ ∞ := hK.measure_lt_top.ne
  set M_K : ℝ≥0∞ := (volume K) ^ (1 - 1 / p.toReal) + 1
  have hMK_pos : 0 < M_K := by positivity
  have hMK_ne : M_K ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg hexp_nn hK_fin, ENNReal.one_ne_top⟩
  let δ : ℝ≥0∞ := (ε / 2) / M_K
  have hδ0 : δ ≠ 0 := ENNReal.div_ne_zero.2 ⟨(ENNReal.half_pos hε.ne').ne', hMK_ne⟩
  have hw_lp : MemLp (w : E → ℝ) p volume := by
    simpa [p, finrank_euclideanSpace_fin] using
      DotBV.memLp_oneStar (by simpa [finrank_euclideanSpace_fin] using hN) w
  obtain ⟨g, hgc, hwg, hg_supp, -⟩ :=
    hw_lp.exists_hasCompactSupport_eLpNorm_sub_le hptop (ENNReal.half_pos hδ0).ne'
  let eUniv : (⊤ : Opens E) ≃ₜ E := Homeomorph.Set.univ E
  have hgc' : HasCompactSupport (g ∘ eUniv) := hgc.comp_homeomorph eUniv
  have hg_supp' : Continuous (g ∘ eUniv) := hg_supp.comp eUniv.continuous
  let μ₀ : Measure ↥(⊤ : Opens E) := Measure.map eUniv.symm (volume : Measure E)
  have : IsFiniteMeasureOnCompacts μ₀ :=
    ⟨fun (K : Set ↥(⊤ : Opens E)) hK ↦ by
      rw [Measure.map_apply eUniv.symm.measurable hK.measurableSet]
      have hpre : eUniv.symm ⁻¹' K = eUniv '' K := by
        ext x
        exact ⟨fun hx ↦ ⟨eUniv.symm x, hx, eUniv.apply_symm_apply x⟩,
          fun ⟨a, ha, hax⟩ ↦ by subst hax; simpa using ha⟩
      rw [hpre]
      exact (hK.image eUniv.continuous).measure_lt_top⟩
  obtain ⟨φ, hφ_lp'⟩ := hgc'.exists_testFunction_eLpNorm_sub_le (n := (⊤ : ℕ∞)) (Ω := (⊤ : Opens E))
    (μ := μ₀) hg_supp' hptop (ENNReal.half_pos hδ0).ne'
  have hφ_lp : eLpNorm (g - (φ : E → ℝ)) p volume ≤ δ / 2 := by
    have hmap : Measure.map eUniv μ₀ = (volume : Measure E) := by
      dsimp [μ₀]
      rw [Measure.map_map eUniv.continuous.measurable eUniv.symm.measurable]
      have hid : (eUniv ∘ eUniv.symm : E → E) = id := funext fun x ↦ eUniv.apply_symm_apply x
      rw [hid, Measure.map_id]
    rw [← hmap, eLpNorm_map_measure
      (hg_supp.sub φ.continuous).aestronglyMeasurable eUniv.continuous.aemeasurable]
    exact hφ_lp'
  have hwφ_lp : eLpNorm ((w : E → ℝ) - (φ : E → ℝ)) p volume ≤ δ := by
    have htri : (w : E → ℝ) - (φ : E → ℝ) = ((w : E → ℝ) - g) + (g - (φ : E → ℝ)) := by ring
    rw [htri, ← ENNReal.add_halves δ]
    exact (eLpNorm_add_le (one_le_dotBVSobolevExp hN)).trans (add_le_add hwg hφ_lp)
  let hφ_mem : MemDotBV (volume : Measure E) (φ : E → ℝ) :=
    (φ.contDiff.of_le (by simp)).memDotBV_of_hasCompactSupport φ.hasCompactSupport
  let wφ := DotBV.ofFunction (φ : E → ℝ) hφ_mem
  have hwφ_sub : eLpNorm ((w - wφ : DotBV (volume : Measure E)) : E → ℝ) p volume ≤ δ := by
    refine (eLpNorm_congr_ae ?_).trans_le hwφ_lp
    filter_upwards [DotBV.coeFn_sub w wφ, DotBV.coeFn_ofFunction (φ : E → ℝ) hφ_mem] with x h1 h2
    rw [h1, Pi.sub_apply, h2]; rfl
  have htail := tendsto_setLIntegral_scaleShift_testFunction hN φ horth hK
  filter_upwards [ENNReal.tendsto_nhds_zero.1 htail (ε / 2) (ENNReal.half_pos hε.ne')] with k hk
  have hsplit : (fun x ↦ ‖(DotBV.scaleShift (m k) (z k) w : E → ℝ) x -
      (0 : DotBV (volume : Measure E)) x‖ₑ) =ᵐ[volume.restrict K]
      fun x ↦ ‖(DotBV.scaleShift (m k) (z k) (w - wφ) : E → ℝ) x +
        (DotBV.scaleShift (m k) (z k) wφ : E → ℝ) x‖ₑ := by
    filter_upwards [ae_restrict_of_ae (DotBV.coeFn_zero (μ := (volume : Measure E))),
      ae_restrict_of_ae (DotBV.coeFn_add (DotBV.scaleShift (m k) (z k) (w - wφ))
        (DotBV.scaleShift (m k) (z k) wφ))] with x h0 hadd
    have hsum : DotBV.scaleShift (m k) (z k) (w - wφ) + DotBV.scaleShift (m k) (z k) wφ =
        DotBV.scaleShift (m k) (z k) w := by
      rw [← map_add, sub_add_cancel]
    rw [h0, Pi.zero_apply, sub_zero, ← hsum, hadd, Pi.add_apply]
  have h1 : ∫⁻ x in K, ‖(DotBV.scaleShift (m k) (z k) (w - wφ) : E → ℝ) x‖ₑ ∂volume ≤ ε / 2 := by
    calc ∫⁻ x in K, ‖(DotBV.scaleShift (m k) (z k) (w - wφ) : E → ℝ) x‖ₑ ∂volume
        ≤ eLpNorm (DotBV.scaleShift (m k) (z k) (w - wφ) : E → ℝ) p (volume.restrict K) *
            (volume K) ^ (1 - 1 / p.toReal) :=
          setLIntegral_enorm_le_holder_oneStar hN
            (DotBV.scaleShift (m k) (z k) (w - wφ)).locallyIntegrable.aestronglyMeasurable K
      _ ≤ eLpNorm (DotBV.scaleShift (m k) (z k) (w - wφ) : E → ℝ) p volume * M_K :=
          mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) le_self_add
      _ = eLpNorm ((w - wφ : DotBV (volume : Measure E)) : E → ℝ) p volume * M_K := by
          rw [← eLorentzNorm_same_eq_eLpNorm
                (DotBV.scaleShift (m k) (z k) (w - wφ)).locallyIntegrable.aestronglyMeasurable p,
              (scaleShift_isometry_dotBV_and_lorentz hN (m k) (z k) p (w - wφ)).2,
              eLorentzNorm_same_eq_eLpNorm (w - wφ).locallyIntegrable.aestronglyMeasurable p]
      _ ≤ δ * M_K := mul_le_mul_left hwφ_sub _
      _ = ε / 2 := ENNReal.div_mul_cancel hMK_pos.ne' hMK_ne
  rw [lintegral_congr_ae hsplit]
  have hm1 : AEMeasurable (fun x ↦ ‖(DotBV.scaleShift (m k) (z k) (w - wφ) : E → ℝ) x‖ₑ)
      (volume.restrict K) :=
    (DotBV.scaleShift (m k) (z k)
      (w - wφ)).locallyIntegrable.aestronglyMeasurable.restrict.aemeasurable.eNorm
  calc ∫⁻ x in K, ‖(DotBV.scaleShift (m k) (z k) (w - wφ) : E → ℝ) x +
        (DotBV.scaleShift (m k) (z k) wφ : E → ℝ) x‖ₑ ∂volume
      ≤ ∫⁻ x in K, (‖(DotBV.scaleShift (m k) (z k) (w - wφ) : E → ℝ) x‖ₑ +
          ‖(DotBV.scaleShift (m k) (z k) wφ : E → ℝ) x‖ₑ) ∂volume :=
        lintegral_mono fun x ↦ eNorm_add_le _ _
    _ = (∫⁻ x in K, ‖(DotBV.scaleShift (m k) (z k) (w - wφ) : E → ℝ) x‖ₑ ∂volume) +
          ∫⁻ x in K, ‖(DotBV.scaleShift (m k) (z k) wφ : E → ℝ) x‖ₑ ∂volume :=
        lintegral_add_left' hm1 _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 hk
    _ = ε := ENNReal.add_halves ε

/-- If `(j₁, y₁)` and `(j₂, y₂)` are asymptotically orthogonal
(`IsOrthogonalScaleShift N j₁ j₂ y₁ y₂`), then for every `w ∈ DotBV(ℝ^N)`,
`(DotBV.scaleShift (j₁ k) (y₁ k)).symm (DotBV.scaleShift (j₂ k) (y₂ k) w)`
converges weakly to `0` in `DotBV(ℝ^N)`. -/
theorem tendstoWeak_scaleShift_symm_comp_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {j₁ j₂ : ℕ → ℤ} {y₁ y₂ : ℕ → EuclideanSpace ℝ (Fin N)}
    (horth : IsOrthogonalScaleShift N j₁ j₂ y₁ y₂)
    (w : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    DotBV.TendstoWeak atTop
      (fun k ↦ (DotBV.scaleShift (j₁ k) (y₁ k)).symm (DotBV.scaleShift (j₂ k) (y₂ k) w)) 0 := by
  have _ := nontrivial_euclideanSpace_of_neZero N
  simp_rw [scaleShift_symm_comp_eq]
  refine tendstoWeak_scaleShift_zero_of_orth hN ?_ w
  refine horth.congr fun k ↦ ?_
  rw [Int.cast_sub, abs_sub_comm, norm_smul, Real.norm_of_nonneg (zpow_nonneg two_pos.le _),
    norm_sub_rev]

end Orthogonality

/-! ### Non-Atomicity of the Variation Measure in `DotBV(ℝ^N)` -/

section VariationAtomFree

/-- For `N ≥ 2` and any `u ∈ L^{1*}(ℝ^N)` with finite total variation, the total variation
measure `variationMeasure volume ⊤ u` has no atoms (`μv {z} = 0` for every `z ∈ ℝ^N`). -/
lemma variationMeasure_singleton_eq_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_loc : LocallyIntegrable u volume)
    (hu_lp : MemLp u (dotBVSobolevExp N) volume)
    (htv : totalVariationOn volume ⊤ u < ∞) (z : EuclideanSpace ℝ (Fin N)) :
    variationMeasure volume ⊤ u {⟨z, trivial⟩} = 0 := by
  let E := EuclideanSpace ℝ (Fin N)
  let μv := variationMeasure volume ⊤ u
  have _ : IsFiniteMeasure μv :=
    isFiniteMeasure_variationMeasure (hu_loc.locallyIntegrableOn _) htv.ne
  have hfin_loc : ∀ K, IsCompact K → K ⊆ (⊤ : Opens E) →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U u ≠ ∞ :=
    fun _ _ _ ↦ ⟨⊤, subset_univ _, htv.ne⟩
  have hd : Module.finrank ℝ E = N := finrank_euclideanSpace_fin
  set p := dotBVSobolevExp N
  have hp0 : p ≠ 0 := dotBVSobolevExp_ne_zero hN
  have hptop : p ≠ ∞ := dotBVSobolevExp_ne_top N
  have hexp_eq : 1 - 1 / p.toReal = (N : ℝ)⁻¹ := by
    rw [toReal_dotBVSobolevExp]
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hN1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    field_simp [hN0, hN1]; ring
  obtain ⟨c, hc_pos, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := E)
  let δ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hδ_pos (m : ℕ) : 0 < δ m := by positivity
  let η : ℕ → E → ℝ := fun m ↦
    (hcut z (r := δ m) (R := 2 * δ m) (hδ_pos m).le (by linarith [hδ_pos m])).choose
  have hη_spec (m : ℕ) :=
    (hcut z (r := δ m) (R := 2 * δ m) (hδ_pos m).le (by linarith [hδ_pos m])).choose_spec
  let φ : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun m ↦ ⟨η m, (hη_spec m).1,
    (isCompact_closedBall z (2 * δ m)).of_isClosed_subset (isClosed_tsupport _) (hη_spec m).2.2.2.1,
    subset_univ _⟩
  have hpair_zero (v : E) :
      ⟪v, polarDensity volume ⊤ u ⟨z, trivial⟩⟫ * (μv {⟨z, trivial⟩}).toReal = 0 := by
    have hlim_lhs : Tendsto (fun m ↦
        ∫ x : (⊤ : Opens E), (φ m : E → ℝ) x * ⟪v, polarDensity volume ⊤ u x⟫ ∂μv)
        atTop (𝓝 (⟪v, polarDensity volume ⊤ u ⟨z, trivial⟩⟫ * (μv {⟨z, trivial⟩}).toReal)) := by
      have hdom : Tendsto (fun m ↦
          ∫ x : (⊤ : Opens E), (φ m : E → ℝ) x * ⟪v, polarDensity volume ⊤ u x⟫ ∂μv)
          atTop (𝓝 (∫ x : (⊤ : Opens E),
            ({⟨z, trivial⟩} : Set (⊤ : Opens E)).indicator (fun _ ↦ (1 : ℝ)) x *
              ⟪v, polarDensity volume ⊤ u x⟫ ∂μv)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖v‖)
          (fun m ↦ (((φ m).continuous.comp continuous_subtype_val).measurable.mul
            ((continuous_const.inner continuous_id).measurable.comp
              measurable_polarDensity)).aestronglyMeasurable)
          (integrable_const ‖v‖) (fun m ↦ ?_) (.of_forall fun x ↦ ?_)
        · filter_upwards [ae_norm_polarDensity_eq_one (hu_loc.locallyIntegrableOn _) hfin_loc]
            with x hpd
          rw [Real.norm_eq_abs, abs_mul]
          have h01 := (hη_spec m).2.1 (mem_range_self (x : E))
          have hη1 : |(φ m : E → ℝ) x| ≤ 1 := by
            change |η m x| ≤ 1; rw [abs_of_nonneg h01.1]; exact h01.2
          have hin : |⟪v, polarDensity volume ⊤ u x⟫| ≤ ‖v‖ := by
            have h := norm_inner_le_norm (𝕜 := ℝ) v (polarDensity volume ⊤ u x)
            rw [hpd, mul_one] at h; simpa [Real.norm_eq_abs] using h
          exact (mul_le_mul hη1 hin (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        · by_cases hxz : x = ⟨z, trivial⟩
          · subst hxz
            have hz1 (m : ℕ) : (φ m : E → ℝ) z = 1 :=
              (hη_spec m).2.2.1 (mem_closedBall_self (hδ_pos m).le)
            simp only [mem_singleton_iff, indicator_of_mem, one_mul, hz1]; exact tendsto_const_nhds
          · have hne : (x : E) ≠ z := fun h ↦ hxz (Subtype.ext h)
            simp only [mem_singleton_iff, hxz, not_false_eq_true, indicator_of_notMem, zero_mul]
            obtain ⟨M, hM⟩ := exists_nat_gt (2 / ‖(x : E) - z‖)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop M] with m hm
            have hnot : (x : E) ∉ closedBall z (2 * δ m) := by
              rw [mem_closedBall, dist_eq_norm, not_le]
              have hpos : 0 < ‖(x : E) - z‖ := norm_sub_pos_iff.2 hne
              have hm1 : (2 : ℝ) / ‖(x : E) - z‖ < (m : ℝ) + 1 :=
                hM.trans_le (by exact_mod_cast hm.trans (Nat.le_succ m))
              dsimp [δ]; rw [mul_one_div, div_lt_iff₀ (by positivity)]
              have := (div_lt_iff₀ hpos).1 hm1; linarith
            have h0 : (φ m : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport
              fun hmem ↦ hnot ((hη_spec m).2.2.2.1 hmem)
            rw [h0, zero_mul]
      have h_ind : ∫ x : (⊤ : Opens E),
          ({⟨z, trivial⟩} : Set (⊤ : Opens E)).indicator (fun _ ↦ (1 : ℝ)) x *
            ⟪v, polarDensity volume ⊤ u x⟫ ∂μv =
          ⟪v, polarDensity volume ⊤ u ⟨z, trivial⟩⟫ * (μv {⟨z, trivial⟩}).toReal := by
        have hfn : (fun x : (⊤ : Opens E) ↦
            ({⟨z, trivial⟩} : Set (⊤ : Opens E)).indicator (fun _ ↦ (1 : ℝ)) x *
              ⟪v, polarDensity volume ⊤ u x⟫) =
            ({⟨z, trivial⟩} : Set (⊤ : Opens E)).indicator
              (fun x ↦ ⟪v, polarDensity volume ⊤ u x⟫) := by
          ext x; by_cases hx : x = ⟨z, trivial⟩ <;> simp [hx]
        rw [hfn, integral_indicator (measurableSet_singleton _), integral_singleton, smul_eq_mul,
          mul_comm, measureReal_def]
      exact h_ind ▸ hdom
    have hlim_rhs : Tendsto (fun m ↦
        ∫ x : (⊤ : Opens E), (φ m : E → ℝ) x * ⟪v, polarDensity volume ⊤ u x⟫ ∂μv)
        atTop (𝓝 0) := by
      have hrew (m : ℕ) :
          ∫ x : (⊤ : Opens E), (φ m : E → ℝ) x * ⟪v, polarDensity volume ⊤ u x⟫ ∂μv =
            -∫ x, lineDeriv ℝ (φ m : E → ℝ) x v * u x ∂volume := by
        rw [integral_lineDeriv_mul_eq_neg_integral_mul_inner_polarDensity
          (hu_loc.locallyIntegrableOn _) hfin_loc (φ m) v, neg_neg]
      simp_rw [hrew]; rw [← neg_zero]
      refine Tendsto.neg (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
      set C₀ : ℝ := 2 * c * ‖v‖ * (volume.real (ball (0 : E) 1)) ^ ((N : ℝ)⁻¹)
      have hlp_lim : Tendsto (fun m ↦
          eLpNorm u p (volume.restrict (closedBall z (2 * δ m)))) atTop (𝓝 0) := by
        set pR : ℝ := p.toReal
        have hpR_pos : 0 < pR := ENNReal.toReal_pos hp0 hptop
        let f : ℕ → E → ℝ≥0∞ := fun m ↦ (closedBall z (2 * δ m)).indicator fun x ↦ ‖u x‖ₑ ^ pR
        have hf_anti : ∀ x : E, Antitone fun m ↦ f m x := fun x m n hmn ↦
          indicator_le_indicator_of_subset
            (closedBall_subset_closedBall (by dsimp [δ]; gcongr)) (fun _ ↦ zero_le) x
        have hf0_fin : ∫⁻ x, f 0 x ∂volume ≠ ∞ := by
          have hle : ∫⁻ x, f 0 x ∂volume ≤ ∫⁻ x, ‖u x‖ₑ ^ pR ∂volume :=
            (lintegral_indicator_le (fun x ↦ ‖u x‖ₑ ^ pR) (closedBall z (2 * δ 0))).trans
              (setLIntegral_le_lintegral _ _)
          refine hle.trans_lt ?_ |>.ne
          have hlp := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hu_loc.aestronglyMeasurable
          have hpow := ENNReal.rpow_lt_top_of_nonneg hpR_pos.le hu_lp.ne
          rwa [hlp, ← ENNReal.rpow_mul, one_div_mul_cancel hpR_pos.ne', ENNReal.rpow_one] at hpow
        have hinf_ae : (fun x ↦ ⨅ m : ℕ, f m x) =ᵐ[volume] 0 := by
          filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := (volume : Measure E)) z)]
            with x hx
          have hpos : 0 < ‖x - z‖ := norm_sub_pos_iff.2 hx
          obtain ⟨m, hm⟩ := exists_nat_gt (2 / ‖x - z‖)
          have hnot : x ∉ closedBall z (2 * δ m) := by
            rw [mem_closedBall, dist_eq_norm, not_le]
            have hm1 : (2 : ℝ) / ‖x - z‖ < (m : ℝ) + 1 :=
              hm.trans_le (by exact_mod_cast Nat.le_succ m)
            dsimp [δ]; rw [mul_one_div, div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hpos).1 hm1; linarith
          exact le_antisymm ((iInf_le (fun m ↦ f m x) m).trans_eq (indicator_of_notMem hnot _))
            zero_le
        have hint_lim : Tendsto (fun m ↦ ∫⁻ x, f m x ∂volume) atTop (𝓝 0) := by
          have h1 : Tendsto (fun m ↦ ∫⁻ x : E, f m x ∂volume) atTop
              (𝓝 (⨅ m, ∫⁻ x : E, f m x ∂volume)) :=
            tendsto_atTop_iInf fun m n hmn ↦
              lintegral_mono (μ := (volume : Measure E)) fun x ↦ hf_anti x hmn
          have h2 : (⨅ m, ∫⁻ x, f m x ∂volume) = 0 := by
            rw [← lintegral_iInf' (fun _ ↦
              (hu_loc.aestronglyMeasurable.eNorm.pow_const pR).indicator measurableSet_closedBall)
              (.of_forall hf_anti) hf0_fin, lintegral_congr_ae hinf_ae]
            simp
          rwa [h2] at h1
        have hrew_lp (m : ℕ) : eLpNorm u p (volume.restrict (closedBall z (2 * δ m))) =
            (∫⁻ x, f m x ∂volume) ^ (1 / pR) := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
            hu_loc.aestronglyMeasurable.restrict, lintegral_indicator measurableSet_closedBall]
        simp_rw [hrew_lp]
        simpa [Function.comp_def, one_div, ENNReal.zero_rpow_of_pos (inv_pos.2 hpR_pos)] using
          ((ENNReal.continuous_rpow_const (y := 1 / pR)).tendsto 0).comp hint_lim
      have hreal_lim : Tendsto (fun m ↦
          C₀ * (eLpNorm u p (volume.restrict (closedBall z (2 * δ m)))).toReal) atTop (𝓝 0) := by
        have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlp_lim
        simpa using ht.const_mul C₀
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hreal_lim
      have hint_bound : ENNReal.ofReal ‖∫ x, lineDeriv ℝ (φ m : E → ℝ) x v * u x ∂volume‖ ≤
          ENNReal.ofReal C₀ * eLpNorm u p (volume.restrict (closedBall z (2 * δ m))) := by
        rw [Real.norm_eq_abs, ← Real.eNorm_eq_ofReal_abs]
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        have hsupp : ∀ x ∉ closedBall z (2 * δ m),
            ‖lineDeriv ℝ (φ m : E → ℝ) x v * u x‖ₑ = 0 := fun x hx ↦ by
          have h0 : lineDeriv ℝ (φ m : E → ℝ) x v = 0 := by
            change lineDeriv ℝ (η m) x v = 0
            rw [((hη_spec m).1.differentiable (by simp) x).lineDeriv_eq_fderiv]
            have hnot : x ∉ tsupport _ := fun hm ↦ hx ((hη_spec m).2.2.2.1 hm)
            rw [fderiv_of_notMem_tsupport ℝ hnot]; simp
          simp [h0]
        rw [← lintegral_add_compl _ measurableSet_closedBall,
          setLIntegral_eq_zero measurableSet_closedBall.compl hsupp, add_zero]
        have hpt : ∀ x ∈ closedBall z (2 * δ m),
            ‖lineDeriv ℝ (φ m : E → ℝ) x v * u x‖ₑ ≤
              ENNReal.ofReal (c / δ m * ‖v‖) * ‖u x‖ₑ := fun x _ ↦ by
          rw [eNorm_mul, Real.eNorm_eq_ofReal_abs]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          change |lineDeriv ℝ (η m) x v| ≤ c / δ m * ‖v‖
          rw [((hη_spec m).1.differentiable (by simp) x).lineDeriv_eq_fderiv]
          have hg : ‖fderiv ℝ (η m) x‖ ≤ c / δ m := by
            dsimp only [η]
            simpa [norm_gradient_eq_norm_fderiv, two_mul] using (hη_spec m).2.2.2.2.1 x
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hg (norm_nonneg v))
        have hvol_ball : (volume (closedBall z (2 * δ m))) ^ (1 - 1 / p.toReal) =
            ENNReal.ofReal (2 * δ m) *
              ENNReal.ofReal ((volume.real (ball (0 : E) 1)) ^ ((N : ℝ)⁻¹)) := by
          rw [hexp_eq, Measure.addHaar_closedBall volume z (by positivity), hd,
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul, mul_inv_cancel₀ (by positivity : (N : ℝ) ≠ 0), ENNReal.rpow_one,
            ← ofReal_measureReal measure_ball_lt_top.ne,
            ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity)]
        calc ∫⁻ x in closedBall z (2 * δ m), ‖lineDeriv ℝ (φ m : E → ℝ) x v * u x‖ₑ ∂volume
            ≤ ∫⁻ x in closedBall z (2 * δ m),
                ENNReal.ofReal (c / δ m * ‖v‖) * ‖u x‖ₑ ∂volume :=
              setLIntegral_mono' measurableSet_closedBall hpt
          _ = ENNReal.ofReal (c / δ m * ‖v‖) *
                ∫⁻ x in closedBall z (2 * δ m), ‖u x‖ₑ ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (c / δ m * ‖v‖) *
                (eLpNorm u p (volume.restrict (closedBall z (2 * δ m))) *
                  (volume (closedBall z (2 * δ m))) ^ (1 - 1 / p.toReal)) :=
              mul_le_mul_right
                (setLIntegral_enorm_le_holder_oneStar hN hu_loc.aestronglyMeasurable _) _
          _ = ENNReal.ofReal C₀ * eLpNorm u p (volume.restrict (closedBall z (2 * δ m))) := by
              rw [hvol_ball, mul_comm (eLpNorm u p (volume.restrict (closedBall z (2 * δ m)))),
                ← mul_assoc (ENNReal.ofReal (c / δ m * ‖v‖)),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 2; dsimp [C₀]; field_simp [(hδ_pos m).ne']
      have hfin_rhs :
          ENNReal.ofReal C₀ * eLpNorm u p (volume.restrict (closedBall z (2 * δ m))) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hu_lp).ne
      have hto := ENNReal.toReal_mono hfin_rhs hint_bound
      rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)] at hto
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  by_contra hne
  have hae_pd := ae_norm_polarDensity_eq_one (hu_loc.locallyIntegrableOn _) hfin_loc
  have hex : ∃ x ∈ ({⟨z, trivial⟩} : Set (⊤ : Opens E)), ‖polarDensity volume ⊤ u x‖ = 1 := by
    by_contra hall; push Not at hall
    exact hne (measure_mono_null (fun x hx ↦ by
      rw [mem_singleton_iff] at hx; subst hx; exact hall ⟨z, trivial⟩ rfl) hae_pd)
  obtain ⟨x, hx_mem, hx_norm⟩ := hex
  rw [mem_singleton_iff] at hx_mem; subst hx_mem
  have h1 := hpair_zero (polarDensity volume ⊤ u ⟨z, trivial⟩)
  rw [real_inner_self_eq_norm_sq, hx_norm, one_pow, one_mul] at h1
  exact hne ((ENNReal.toReal_eq_zero_iff (x := μv {⟨z, trivial⟩})).mp h1 |>.resolve_right
    (measure_ne_top μv _))

end VariationAtomFree

end Papers.arxiv_2112_02327
