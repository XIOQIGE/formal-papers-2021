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

public import Papers.arxiv_2112_02327.ProfileDecompositionCore

import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.TotalVariation
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.Analysis.BoundedVariation.VariationMeasure

/-!
# Energy Splitting and Uniform Series Convergence for $\dot{BV}(\mathbb{R}^N)$ Profiles

This module proves the energy splitting inequality and uniform convergence of the profile
series for Theorem 2.4 of Lin Zhao, *Cocompact imbedding theorem for functions of bounded
variation into Lorentz spaces* (`arXiv:2112.02327v1`, Section 2):

1. `Papers.arxiv_2112_02327.tsum_norm_profile_le_liminf`: if `u : ℕ → DotBV(ℝ^N)` ($N \ge 2$)
   is norm-bounded, `(j n, y n)` are pairwise asymptotically orthogonal, and
   `(DotBV.scaleShift (j n k) (y n k)).symm (u k)` converges weakly to `w n` for every `n`, then
   `Summable (fun n ↦ ‖w n‖)` and `∑' n, ‖w n‖ ≤ liminf (fun k ↦ ‖u k‖) atTop`.
2. `Papers.arxiv_2112_02327.tendstoUniformly_sum_scaleShift`: whenever
   `Summable (fun n ↦ ‖w n‖)`, the partial sums
   `fun M k ↦ ∑ n ∈ Finset.range M, DotBV.scaleShift (j n k) (y n k) (w n)` converge in
   `DotBV(ℝ^N)` uniformly in `k : ℕ` to `fun k ↦ ∑' n, DotBV.scaleShift (j n k) (y n k) (w n)`.
-/

public section

namespace Papers.arxiv_2112_02327

open Filter MeasureTheory Metric Module Set TopologicalSpace Topology TauCeti BoundedVariation
open scoped ENNReal NNReal Topology

/-! ### Punctured-Annulus Localization and Scale-Shift Invariance -/

section AnnulusLocalization

private lemma nontrivial_euclideanSpace_energy (N : ℕ) [NeZero N] :
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  Module.nontrivial_of_finrank_pos
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne N))

private lemma exists_puncturedAnnulus_totalVariationOn_ge {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (w : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (Z : Finset (EuclideanSpace ℝ (Fin N))) {η : ℝ} (hη : 0 < η) :
    ∃ (r R δ : ℝ), 0 < r ∧ r < R ∧ 0 < δ ∧
      ‖w‖ - η ≤ (totalVariationOn volume
        ⟨{x : EuclideanSpace ℝ (Fin N) | r < ‖x‖ ∧ ‖x‖ < R} \
          ⋃ z ∈ Z, closedBall z δ,
          ((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)).sdiff
            (isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall)⟩
        (w : EuclideanSpace ℝ (Fin N) → ℝ)).toReal := by
  let E := EuclideanSpace ℝ (Fin N)
  let μv := variationMeasure volume ⊤ (w : E → ℝ)
  have _ : IsFiniteMeasure μv :=
    isFiniteMeasure_variationMeasure (w.locallyIntegrable.locallyIntegrableOn _)
      w.totalVariationOn_lt_top.ne
  have hfin_loc : ∀ K, IsCompact K → K ⊆ (⊤ : Opens E) →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U (w : E → ℝ) ≠ ∞ :=
    fun _ _ _ ↦ ⟨⊤, subset_univ _, w.totalVariationOn_lt_top.ne⟩
  have hw_lp : MemLp (w : E → ℝ) (dotBVSobolevExp N) volume := by
    simpa [finrank_euclideanSpace_fin] using
      DotBV.memLp_oneStar (by simpa [finrank_euclideanSpace_fin] using hN) w
  have hpt_zero (z : E) : μv {⟨z, trivial⟩} = 0 :=
    variationMeasure_singleton_eq_zero hN w.locallyIntegrable hw_lp w.totalVariationOn_lt_top z
  let A_seq : ℕ → Opens E := fun m ↦
    ⟨{x : E | 1 / ((m : ℝ) + 2) < ‖x‖ ∧ ‖x‖ < (m : ℝ) + 2},
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)⟩
  have hA_mono : Monotone A_seq := fun m n hmn x ⟨hx1, hx2⟩ ↦ ⟨by
    have : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := by gcongr
    linarith, by
    have : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by gcongr
    linarith⟩
  have hA_union : (⋃ m : ℕ, ((↑) ⁻¹' (A_seq m : Set E) : Set (⊤ : Opens E))) =
      {x : (⊤ : Opens E) | x ≠ ⟨0, trivial⟩} := by
    ext ⟨x, _⟩
    simp only [mem_iUnion, mem_preimage, Set.mem_ofPred_eq, ne_eq, A_seq]
    refine ⟨fun ⟨m, hm1, _⟩ h0 ↦ ?_, fun hx ↦ ?_⟩
    · cases h0
      simp at hm1
      linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]
    · have hpos : 0 < ‖x‖ := norm_pos_iff.2 fun h0 ↦ hx (Subtype.ext h0)
      obtain ⟨m₁, hm₁⟩ := exists_nat_gt (1 / ‖x‖)
      obtain ⟨m₂, hm₂⟩ := exists_nat_gt ‖x‖
      refine ⟨max m₁ m₂, ?_, ?_⟩
      · have h1 : 1 / ‖x‖ < ((max m₁ m₂ : ℕ) : ℝ) + 2 :=
          hm₁.trans_le (by exact_mod_cast (le_max_left m₁ m₂).trans (Nat.le_add_right _ 2))
        rw [div_lt_iff₀ hpos] at h1
        rw [div_lt_iff₀ (by positivity)]; linarith
      · exact hm₂.trans_le (by exact_mod_cast (le_max_right m₁ m₂).trans (Nat.le_add_right _ 2))
  have hA_lim : Tendsto (fun m ↦ (totalVariationOn volume (A_seq m) (w : E → ℝ)).toReal)
      atTop (𝓝 ‖w‖) := by
    have h1 : Tendsto (fun m ↦ μv ((↑) ⁻¹' (A_seq m : Set E))) atTop
        (𝓝 (μv {x : (⊤ : Opens E) | x ≠ ⟨0, trivial⟩})) := by
      rw [← hA_union]
      exact tendsto_measure_iUnion_atTop fun m n hmn _ hx ↦ hA_mono hmn hx
    have h2 : μv {x : (⊤ : Opens E) | x ≠ ⟨0, trivial⟩} = ENNReal.ofReal ‖w‖ := by
      have hcompl' : ({⟨0, trivial⟩} : Set (⊤ : Opens E))ᶜ =
          {x : (⊤ : Opens E) | x ≠ ⟨0, trivial⟩} := by
        ext x; simp
      have hsum := measure_add_measure_compl (μ := μv)
        (measurableSet_singleton (⟨0, trivial⟩ : (⊤ : Opens E)))
      rw [hcompl', hpt_zero 0, zero_add,
        variationMeasure_univ (w.locallyIntegrable.locallyIntegrableOn _) hfin_loc,
        ← DotBV.ofReal_norm w] at hsum
      exact hsum
    have h3 : ∀ m, μv ((↑) ⁻¹' (A_seq m : Set E)) = totalVariationOn volume (A_seq m) (w : E → ℝ) :=
      fun m ↦ variationMeasure_preimage_coe (w.locallyIntegrable.locallyIntegrableOn _)
        hfin_loc le_top
    simp_rw [h3] at h1
    rw [h2] at h1
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (norm_nonneg w)] using
      (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h1
  obtain ⟨m₀, hm₀⟩ := (hA_lim.eventually (le_mem_nhds (by linarith : ‖w‖ - η / 2 < ‖w‖))).exists
  let Ω_seq : ℕ → Opens E := fun k ↦
    ⟨(A_seq m₀ : Set E) \ ⋃ z ∈ Z, closedBall z (1 / ((k : ℝ) + 1)),
      (A_seq m₀).isOpen.sdiff (isClosed_biUnion_finset fun z _ ↦ isClosed_closedBall)⟩
  have hΩ_mono : Monotone Ω_seq := fun k l hkl x ⟨hxA, hxZ⟩ ↦ ⟨hxA, fun hmem ↦ hxZ (by
    simp only [mem_iUnion, exists_prop] at hmem ⊢
    obtain ⟨z, hzZ, hxb⟩ := hmem
    refine ⟨z, hzZ, closedBall_subset_closedBall ?_ hxb⟩
    gcongr)⟩
  have hΩ_union : (⋃ k : ℕ, ((↑) ⁻¹' (Ω_seq k : Set E) : Set (⊤ : Opens E))) =
      ((↑) ⁻¹' (A_seq m₀ : Set E)) \ ((↑) ⁻¹' (Z : Set E)) := by
    ext ⟨x, _⟩
    simp only [mem_iUnion, mem_preimage, Set.mem_sdiff, Ω_seq]
    refine ⟨fun ⟨k, hxA, hxZ⟩ ↦ ⟨hxA, fun hxmem ↦ hxZ (by
      simp only [mem_iUnion, exists_prop]
      exact ⟨x, hxmem, mem_closedBall_self (by positivity)⟩)⟩, fun ⟨hxA, hxZ⟩ ↦ ?_⟩
    by_cases hZe : Z.Nonempty
    · have hpos : ∀ z ∈ Z, 0 < ‖x - z‖ := fun z hz ↦ norm_sub_pos_iff.2 fun hxz ↦ hxZ (hxz ▸ hz)
      obtain ⟨k, hk⟩ := exists_nat_gt (Z.sup' hZe fun z ↦ 1 / ‖x - z‖)
      refine ⟨k, hxA, fun hmem ↦ ?_⟩
      simp only [mem_iUnion, exists_prop, mem_closedBall, dist_eq_norm] at hmem
      obtain ⟨z, hzZ, hxb⟩ := hmem
      have h1 : 1 / ‖x - z‖ < (k : ℝ) + 1 :=
        (Finset.le_sup' (fun z ↦ 1 / ‖x - z‖) hzZ).trans_lt
          (hk.trans (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      have := (div_lt_iff₀ (hpos z hzZ)).1 h1
      rw [le_div_iff₀ (by positivity)] at hxb
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hZe
      exact ⟨0, hxA, by simp [hZe]⟩
  have hZ_null : μv ((↑) ⁻¹' (Z : Set E)) = 0 := by
    have hsub : ((↑) ⁻¹' (Z : Set E) : Set (⊤ : Opens E)) ⊆
        ⋃ z ∈ Z, ({⟨z, trivial⟩} : Set (⊤ : Opens E)) := by
      rintro ⟨x, _⟩ hx; simp only [mem_preimage, Finset.mem_coe] at hx
      exact mem_biUnion hx rfl
    refine le_antisymm
      ((measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)) zero_le
    simp [hpt_zero]
  have hΩ_lim : Tendsto (fun k ↦ (totalVariationOn volume (Ω_seq k) (w : E → ℝ)).toReal)
      atTop (𝓝 (totalVariationOn volume (A_seq m₀) (w : E → ℝ)).toReal) := by
    have h1 : Tendsto (fun k ↦ μv ((↑) ⁻¹' (Ω_seq k : Set E))) atTop
        (𝓝 (μv (((↑) ⁻¹' (A_seq m₀ : Set E)) \ ((↑) ⁻¹' (Z : Set E))))) := by
      rw [← hΩ_union]
      exact tendsto_measure_iUnion_atTop fun k l hkl _ hx ↦ hΩ_mono hkl hx
    have h2 : μv (((↑) ⁻¹' (A_seq m₀ : Set E)) \ ((↑) ⁻¹' (Z : Set E))) =
        totalVariationOn volume (A_seq m₀) (w : E → ℝ) := by
      rw [measure_sdiff_null hZ_null]
      exact variationMeasure_preimage_coe (w.locallyIntegrable.locallyIntegrableOn _)
        hfin_loc le_top
    have h3 : ∀ k, μv ((↑) ⁻¹' (Ω_seq k : Set E)) =
        totalVariationOn volume (Ω_seq k) (w : E → ℝ) :=
      fun k ↦ variationMeasure_preimage_coe (w.locallyIntegrable.locallyIntegrableOn _)
        hfin_loc le_top
    simp_rw [h3] at h1
    rw [h2] at h1
    exact (ENNReal.tendsto_toReal (ne_top_of_le_ne_top w.totalVariationOn_lt_top.ne
      (totalVariationOn_mono le_top))).comp h1
  obtain ⟨k₀, hk₀⟩ := (hΩ_lim.eventually (le_mem_nhds (by linarith :
    (totalVariationOn volume (A_seq m₀) (w : E → ℝ)).toReal - η / 2 <
      (totalVariationOn volume (A_seq m₀) (w : E → ℝ)).toReal))).exists
  refine ⟨1 / ((m₀ : ℝ) + 2), (m₀ : ℝ) + 2, 1 / ((k₀ : ℝ) + 1),
    by positivity, ?_, by positivity, ?_⟩
  · have hpos : (0 : ℝ) < (m₀ : ℝ) + 2 := by positivity
    rw [div_lt_iff₀ hpos]
    nlinarith [Nat.cast_nonneg (α := ℝ) m₀]
  · change ‖w‖ - η ≤ (totalVariationOn volume (Ω_seq k₀) (w : E → ℝ)).toReal
    linarith

private lemma totalVariationOn_scaleShift_symm_eq {N : ℕ} [NeZero N] (j : ℤ)
    (y : EuclideanSpace ℝ (Fin N)) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (u : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    totalVariationOn volume Ω
        ((DotBV.scaleShift j y).symm u : EuclideanSpace ℝ (Fin N) → ℝ) =
      totalVariationOn volume
        ⟨(scaleShiftHomeomorph j y) '' (Ω : Set (EuclideanSpace ℝ (Fin N))),
          (scaleShiftHomeomorph j y).isOpenMap _ Ω.isOpen⟩
        (u : EuclideanSpace ℝ (Fin N) → ℝ) := by
  have _ := nontrivial_euclideanSpace_energy N
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  rw [DotBV.scaleShift_symm,
    totalVariationOn_congr_ae
      (ae_restrict_of_ae (DotBV.scaleShift_apply_ae (-j) (-((2 : ℝ) ^ j • y)) u))]
  set c : ℝ := (2 : ℝ) ^ (((N : ℤ) - 1) * (-j))
  set r : ℝ := (2 : ℝ) ^ (-j)
  have hc_pos : 0 < c := zpow_pos two_pos _
  have hr_pos : 0 < r := zpow_pos two_pos _
  have hfun : dotBVScaleShiftFun N (-j) (-((2 : ℝ) ^ j • y)) (u : EuclideanSpace ℝ (Fin N) → ℝ) =
      c • (fun x ↦ (fun w ↦ (u : EuclideanSpace ℝ (Fin N) → ℝ) (r • w)) (x + (2 : ℝ) ^ j • y)) := by
    ext x
    simp only [dotBVScaleShiftFun_apply, Pi.smul_apply, smul_eq_mul, c, r, sub_neg_eq_add]
  rw [hd, hfun, totalVariationOn_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hc_pos]
  let Ω₁ : Opens (EuclideanSpace ℝ (Fin N)) :=
    Opens.comap (ContinuousMap.addRight (-((2 : ℝ) ^ j • y))) Ω
  let Ω₂ : Opens (EuclideanSpace ℝ (Fin N)) :=
    ⟨(scaleShiftHomeomorph j y) '' (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (scaleShiftHomeomorph j y).isOpenMap _ Ω.isOpen⟩
  have htrans : totalVariationOn volume Ω
      (fun x ↦ (fun w ↦ (u : EuclideanSpace ℝ (Fin N) → ℝ) (r • w)) (x + (2 : ℝ) ^ j • y)) =
      totalVariationOn volume Ω₁ (fun w ↦ (u : EuclideanSpace ℝ (Fin N) → ℝ) (r • w)) := by
    refine totalVariationOn_comp_add_right
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) (V := Ω) (Ω := Ω₁)
      (u := fun w ↦ (u : EuclideanSpace ℝ (Fin N) → ℝ) (r • w)) (h := (2 : ℝ) ^ j • y)
      (fun x hx ↦ ?_) (fun w hw ↦ ?_)
    · change x + (2 : ℝ) ^ j • y + -((2 : ℝ) ^ j • y) ∈ (Ω : Set (EuclideanSpace ℝ (Fin N)))
      rw [add_neg_cancel_right]
      exact hx
    · change w + -((2 : ℝ) ^ j • y) ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))) at hw
      simpa only [sub_eq_add_neg] using hw
  have hdil_abs : totalVariationOn volume Ω₁
      (fun w ↦ (u : EuclideanSpace ℝ (Fin N) → ℝ) (r • w)) =
      ENNReal.ofReal (|r| / |r| ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) *
        totalVariationOn volume Ω₂ (u : EuclideanSpace ℝ (Fin N) → ℝ) := by
    refine totalVariationOn_comp_smul
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) (V := Ω₁) (Ω := Ω₂)
      (fun w hw ↦ ?_) (fun x hx ↦ ?_)
    · change w + -((2 : ℝ) ^ j • y) ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))) at hw
      refine ⟨w + -((2 : ℝ) ^ j • y), hw, ?_⟩
      simp only [scaleShiftHomeomorph_apply, smul_add, smul_neg, smul_smul, r]
      rw [← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, one_smul,
        neg_add_cancel_right]
    · obtain ⟨z, hz, rfl⟩ := hx
      simp only [scaleShiftHomeomorph_apply, Ω₁]
      have hrz : r⁻¹ • ((2 : ℝ) ^ (-j) • z + y) = z + (2 : ℝ) ^ j • y := by
        rw [smul_add]
        have h1 : r⁻¹ • ((2 : ℝ) ^ (-j) • z) = z := inv_smul_smul₀ hr_pos.ne' z
        have h2 : r⁻¹ • y = (2 : ℝ) ^ j • y := by
          dsimp only [r]
          rw [← zpow_neg, neg_neg]
        rw [h1, h2]
      rw [hrz]
      change z + (2 : ℝ) ^ j • y + -((2 : ℝ) ^ j • y) ∈ (Ω : Set (EuclideanSpace ℝ (Fin N)))
      rw [add_neg_cancel_right]
      exact hz
  have hdil : totalVariationOn volume Ω₁
      (fun w ↦ (u : EuclideanSpace ℝ (Fin N) → ℝ) (r • w)) =
      ENNReal.ofReal (r / r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) *
        totalVariationOn volume Ω₂ (u : EuclideanSpace ℝ (Fin N) → ℝ) := by
    simpa only [abs_of_pos hr_pos] using hdil_abs
  rw [htrans, hdil, hd, ← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le]
  have hfactor : c * (r / r ^ N) = 1 := by
    have hrN : r ^ N = (2 : ℝ) ^ ((-j) * (N : ℤ)) := by simp [r, ← zpow_natCast, ← zpow_mul]
    rw [hrN, div_eq_mul_inv, ← zpow_neg]
    calc c * (r * (2 : ℝ) ^ (-((-j) * (N : ℤ))))
        = (2 : ℝ) ^ (((N : ℤ) - 1) * (-j) + (-j) + -((-j) * (N : ℤ))) := by
          simp only [c, r, ← mul_assoc]
          rw [← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
      _ = (2 : ℝ) ^ (0 : ℤ) := by congr 1; ring
      _ = 1 := zpow_zero 2
  rw [hfactor, ENNReal.ofReal_one, one_mul]

private lemma toReal_totalVariationOn_le_liminf_of_tendstoWeak {N : ℕ}
    {v : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    {w : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    {B : ℝ} (hB : ∀ k, ‖v k‖ ≤ B) (hweak : DotBV.TendstoWeak atTop v w)
    (A : Opens (EuclideanSpace ℝ (Fin N))) :
    (totalVariationOn volume A (w : EuclideanSpace ℝ (Fin N) → ℝ)).toReal ≤
      liminf (fun k ↦ (totalVariationOn volume A (v k : EuclideanSpace ℝ (Fin N) → ℝ)).toReal)
        atTop := by
  have htv_le : totalVariationOn volume A (w : EuclideanSpace ℝ (Fin N) → ℝ) ≤
      liminf (fun k ↦ totalVariationOn volume A (v k : EuclideanSpace ℝ (Fin N) → ℝ)) atTop :=
    totalVariationOn_le_liminf
      (.of_forall fun k ↦ (v k).locallyIntegrable.locallyIntegrableOn _)
      (w.locallyIntegrable.locallyIntegrableOn _)
      (fun K hK _ ↦ hweak.tendsto_setLIntegral K hK)
  have hw_ne : totalVariationOn volume A (w : EuclideanSpace ℝ (Fin N) → ℝ) ≠ ∞ :=
    ne_top_of_le_ne_top w.totalVariationOn_lt_top.ne (totalVariationOn_mono le_top)
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop
      (fun k ↦ (totalVariationOn volume A (v k : EuclideanSpace ℝ (Fin N) → ℝ)).toReal) :=
    IsBoundedUnder.isCoboundedUnder_ge ⟨max B 0, eventually_map.2 (.of_forall fun k ↦ by
      have hk_le : totalVariationOn volume A (v k : EuclideanSpace ℝ (Fin N) → ℝ) ≤
          ENNReal.ofReal (max B 0) :=
        (totalVariationOn_mono le_top).trans
          ((DotBV.ofReal_norm (v k)).symm ▸
            ENNReal.ofReal_le_ofReal ((hB k).trans (le_max_left B 0)))
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hk_le).trans
        (ENNReal.toReal_ofReal (le_max_right B 0)).le)⟩
  have hlim0 : 0 ≤ liminf
      (fun k ↦ (totalVariationOn volume A (v k : EuclideanSpace ℝ (Fin N) → ℝ)).toReal) atTop :=
    le_liminf_of_le hcobdd (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr1, hr2⟩ := exists_between hlt
  have hr0 : 0 ≤ r := hlim0.trans hr1.le
  have hr_enn : ENNReal.ofReal r <
      liminf (fun k ↦ totalVariationOn volume A (v k : EuclideanSpace ℝ (Fin N) → ℝ)) atTop :=
    ((ENNReal.ofReal_lt_iff_lt_toReal hr0 hw_ne).2 hr2).trans_le htv_le
  have hev : ∀ᶠ k in atTop,
      r ≤ (totalVariationOn volume A (v k : EuclideanSpace ℝ (Fin N) → ℝ)).toReal := by
    filter_upwards [eventually_lt_of_lt_liminf hr_enn
      ⟨0, eventually_map.2 (.of_forall fun _ ↦ bot_le)⟩] with k hk
    have hk_ne : totalVariationOn volume A (v k : EuclideanSpace ℝ (Fin N) → ℝ) ≠ ∞ :=
      ne_top_of_le_ne_top (v k).totalVariationOn_lt_top.ne (totalVariationOn_mono le_top)
    exact ((ENNReal.ofReal_lt_iff_lt_toReal hr0 hk_ne).1 hk).le
  exact hr1.not_ge (le_liminf_of_le hcobdd hev)

end AnnulusLocalization

/-! ### Pairwise Frame Trichotomy and Energy Splitting -/

section EnergySplitting

private lemma isOrthogonalScaleShift_comp {N : ℕ} {j₁ j₂ : ℕ → ℤ}
    {y₁ y₂ : ℕ → EuclideanSpace ℝ (Fin N)}
    (h : IsOrthogonalScaleShift N j₁ j₂ y₁ y₂) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsOrthogonalScaleShift N (j₁ ∘ ψ) (j₂ ∘ ψ) (y₁ ∘ ψ) (y₂ ∘ ψ) := by
  rw [isOrthogonalScaleShift_def] at h ⊢
  exact h.comp hψ.tendsto_atTop

private def PairSeparated {N : ℕ} (j₁ j₂ : ℕ → ℤ)
    (y₁ y₂ : ℕ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ((∀ k, j₁ k ≤ j₂ k) ∧
    (Tendsto (fun k ↦ (2 : ℝ) ^ (j₁ k) * ‖y₂ k - y₁ k‖) atTop atTop ∨
      (Tendsto (fun k ↦ (2 : ℝ) ^ (j₁ k - j₂ k)) atTop (𝓝 0) ∧
        ∃ z : EuclideanSpace ℝ (Fin N),
          Tendsto (fun k ↦ (2 : ℝ) ^ (j₁ k) • (y₂ k - y₁ k)) atTop (𝓝 z)))) ∨
  ((∀ k, j₂ k ≤ j₁ k) ∧
    (Tendsto (fun k ↦ (2 : ℝ) ^ (j₂ k) * ‖y₁ k - y₂ k‖) atTop atTop ∨
      (Tendsto (fun k ↦ (2 : ℝ) ^ (j₂ k - j₁ k)) atTop (𝓝 0) ∧
        ∃ z : EuclideanSpace ℝ (Fin N),
          Tendsto (fun k ↦ (2 : ℝ) ^ (j₂ k) • (y₁ k - y₂ k)) atTop (𝓝 z))))

private lemma pairSeparated_comp {N : ℕ} {j₁ j₂ : ℕ → ℤ}
    {y₁ y₂ : ℕ → EuclideanSpace ℝ (Fin N)}
    (h : PairSeparated j₁ j₂ y₁ y₂) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    PairSeparated (j₁ ∘ ψ) (j₂ ∘ ψ) (y₁ ∘ ψ) (y₂ ∘ ψ) := by
  rcases h with ⟨hle, h1 | ⟨h2, z, hz⟩⟩ | ⟨hle, h1 | ⟨h2, z, hz⟩⟩
  · exact Or.inl ⟨fun k ↦ hle (ψ k), Or.inl (h1.comp hψ.tendsto_atTop)⟩
  · exact Or.inl ⟨fun k ↦ hle (ψ k),
      Or.inr ⟨h2.comp hψ.tendsto_atTop, z, hz.comp hψ.tendsto_atTop⟩⟩
  · exact Or.inr ⟨fun k ↦ hle (ψ k), Or.inl (h1.comp hψ.tendsto_atTop)⟩
  · exact Or.inr ⟨fun k ↦ hle (ψ k),
      Or.inr ⟨h2.comp hψ.tendsto_atTop, z, hz.comp hψ.tendsto_atTop⟩⟩

private lemma exists_subseq_pairSeparated_one {N : ℕ}
    {j₁ j₂ : ℕ → ℤ} {y₁ y₂ : ℕ → EuclideanSpace ℝ (Fin N)}
    (horth : IsOrthogonalScaleShift N j₁ j₂ y₁ y₂) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ PairSeparated (j₁ ∘ ψ) (j₂ ∘ ψ) (y₁ ∘ ψ) (y₂ ∘ ψ) := by
  let E := EuclideanSpace ℝ (Fin N)
  have haux : ∀ (a b : ℕ → ℤ) (x y : ℕ → E),
      IsOrthogonalScaleShift N a b x y → (∀ k, a k ≤ b k) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        (Tendsto (fun k ↦ (2 : ℝ) ^ (a (ψ k)) * ‖y (ψ k) - x (ψ k)‖) atTop atTop ∨
          (Tendsto (fun k ↦ (2 : ℝ) ^ (a (ψ k) - b (ψ k))) atTop (𝓝 0) ∧
            ∃ z : E, Tendsto (fun k ↦ (2 : ℝ) ^ (a (ψ k)) • (y (ψ k) - x (ψ k))) atTop (𝓝 z))) := by
    intro a b x y hab hle
    let s : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (a k) * ‖y k - x k‖
    by_cases hbdd : ∃ C : ℝ, ∀ k, s k ≤ C
    · obtain ⟨C, hC⟩ := hbdd
      have hC0 : 0 ≤ C := (by positivity : 0 ≤ s 0).trans (hC 0)
      have hmem : ∀ k, (2 : ℝ) ^ (a k) • (y k - x k) ∈ closedBall (0 : E) C := fun k ↦ by
        rw [mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (zpow_nonneg two_pos.le _)]
        exact hC k
      obtain ⟨z, _, ψ, hψ, hz⟩ := (isCompact_closedBall (0 : E) C).tendsto_subseq hmem
      refine ⟨ψ, hψ, Or.inr ⟨?_, z, hz⟩⟩
      have horth' := isOrthogonalScaleShift_comp hab hψ
      rw [isOrthogonalScaleShift_def, Filter.tendsto_atTop] at horth'
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨L : ℕ, hL⟩ : ∃ L : ℕ, ((2 : ℝ)⁻¹) ^ L < ε := by
        obtain ⟨L, hL⟩ :=
          ((tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually
            (gt_mem_nhds hε)).exists
        exact ⟨L, hL⟩
      filter_upwards [horth' ((L : ℝ) + C + 1)] with k hk
      dsimp only [Function.comp_apply] at hk
      have hs_le : (2 : ℝ) ^ (a (ψ k)) * ‖x (ψ k) - y (ψ k)‖ ≤ C := by
        rw [norm_sub_rev]; exact hC (ψ k)
      have habs : (L : ℝ) + 1 ≤ |(a (ψ k) : ℝ) - (b (ψ k) : ℝ)| := by linarith
      have hdiff : (a (ψ k)) - (b (ψ k)) ≤ -(L : ℤ) := by
        have h1 := hle (ψ k)
        have h2 : (a (ψ k) : ℝ) - (b (ψ k) : ℝ) ≤ 0 := sub_nonpos.2 (by exact_mod_cast h1)
        rw [abs_of_nonpos h2] at habs
        exact_mod_cast (by linarith : (a (ψ k) : ℝ) - (b (ψ k) : ℝ) ≤ -(L : ℝ))
      rw [Real.dist_eq, sub_zero, abs_of_pos (zpow_pos two_pos _)]
      calc (2 : ℝ) ^ (a (ψ k) - b (ψ k))
          ≤ (2 : ℝ) ^ (-(L : ℤ)) := zpow_le_zpow_right₀ one_le_two hdiff
        _ = ((2 : ℝ)⁻¹) ^ L := by rw [zpow_neg, zpow_natCast, inv_pow]
        _ < ε := hL
    · push Not at hbdd
      have hfreq : ∀ B : ℝ, ∃ᶠ k in atTop, B ≤ s k := fun B ↦ by
        rw [Filter.frequently_atTop]
        intro N₀
        obtain ⟨k, hk⟩ := hbdd
          (max B ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.2 (by omega)⟩ s))
        refine ⟨k, ?_, (le_max_left _ _).trans hk.le⟩
        by_contra hlt
        push Not at hlt
        have hle' := Finset.le_sup' s (Finset.mem_range.2 (by omega : k < N₀ + 1))
        linarith
          [le_max_right B ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.2 (by omega)⟩ s)]
      have hex : ∀ (n m : ℕ), ∃ k ≥ m, (n : ℝ) ≤ s k :=
        fun n m ↦ Filter.frequently_atTop.1 (hfreq (n : ℝ)) m
      let ψ : ℕ → ℕ := Nat.rec
        (Classical.choose (hex 0 0))
        (fun n prev ↦ Classical.choose (hex (n + 1) (prev + 1)))
      have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦ by
        have hspec := (Classical.choose_spec (hex (n + 1) (ψ n + 1))).1
        change ψ n < Classical.choose (hex (n + 1) (ψ n + 1))
        omega
      have hlim : ∀ n : ℕ, (n : ℝ) ≤ s (ψ n) := fun n ↦ by
        cases n with
        | zero => exact (Classical.choose_spec (hex 0 0)).2
        | succ n => exact (Classical.choose_spec (hex (n + 1) (ψ n + 1))).2
      refine ⟨ψ, hψ, Or.inl ?_⟩
      rw [Filter.tendsto_atTop]
      intro B
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge B
      filter_upwards [eventually_ge_atTop N₀] with k hk
      calc B ≤ (N₀ : ℝ) := hN₀
        _ ≤ (k : ℝ) := by exact_mod_cast hk
        _ ≤ s (ψ k) := hlim k
  by_cases hfreq1 : ∃ᶠ k in atTop, j₁ k ≤ j₂ k
  · obtain ⟨φ₁, hφ₁, hle₁⟩ := extraction_of_frequently_atTop hfreq1
    obtain ⟨ψ, hψ, hsep⟩ := haux (j₁ ∘ φ₁) (j₂ ∘ φ₁) (y₁ ∘ φ₁) (y₂ ∘ φ₁)
      (isOrthogonalScaleShift_comp horth hφ₁) hle₁
    exact ⟨φ₁ ∘ ψ, hφ₁.comp hψ, Or.inl ⟨fun k ↦ hle₁ (ψ k), hsep⟩⟩
  · rw [Filter.not_frequently] at hfreq1
    obtain ⟨φ₂, hφ₂, hle₂⟩ :=
      extraction_of_frequently_atTop ((hfreq1.mono fun _ h ↦ le_of_not_ge h).frequently)
    obtain ⟨ψ, hψ, hsep⟩ := haux (j₂ ∘ φ₂) (j₁ ∘ φ₂) (y₂ ∘ φ₂) (y₁ ∘ φ₂)
      (isOrthogonalScaleShift_comp horth.symm hφ₂) hle₂
    exact ⟨φ₂ ∘ ψ, hφ₂.comp hψ, Or.inr ⟨fun k ↦ hle₂ (ψ k), hsep⟩⟩

private lemma exists_subseq_pairwise_pairSeparated {N : ℕ}
    {j : ℕ → ℕ → ℤ} {y : ℕ → ℕ → EuclideanSpace ℝ (Fin N)}
    (horth : ∀ m n, m ≠ n → IsOrthogonalScaleShift N (j n) (j m) (y n) (y m))
    (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, p.1 ≠ p.2) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ p ∈ S, PairSeparated (fun k ↦ j p.1 (ψ k)) (fun k ↦ j p.2 (ψ k))
        (fun k ↦ y p.1 (ψ k)) (fun k ↦ y p.2 (ψ k)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
  | @insert a S ha ih =>
    obtain ⟨ψ₁, hψ₁, hS₁⟩ := ih fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    have ha_ne : a.1 ≠ a.2 := hS a (Finset.mem_insert_self _ _)
    obtain ⟨ψ₂, hψ₂, ha_sep⟩ := exists_subseq_pairSeparated_one
      (j₁ := j a.1 ∘ ψ₁) (j₂ := j a.2 ∘ ψ₁) (y₁ := y a.1 ∘ ψ₁) (y₂ := y a.2 ∘ ψ₁)
      (isOrthogonalScaleShift_comp (horth a.2 a.1 ha_ne.symm) hψ₁)
    refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, fun p hp ↦ ?_⟩
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hpS
    · exact ha_sep
    · exact pairSeparated_comp (hS₁ p hpS) hψ₂

private lemma eventually_disjoint_of_pairSeparated {N : ℕ}
    {j₁ j₂ : ℕ → ℤ} {y₁ y₂ : ℕ → EuclideanSpace ℝ (Fin N)}
    (hsep : PairSeparated j₁ j₂ y₁ y₂)
    {r R δ : ℝ} (hr : 0 < r) (hR : r < R) (hδ : 0 < δ)
    {Z₁ Z₂ : Finset (EuclideanSpace ℝ (Fin N))}
    (hZ₁ : ∀ z, Tendsto (fun k ↦ (2 : ℝ) ^ (j₁ k) • (y₂ k - y₁ k)) atTop (𝓝 z) → z ∈ Z₁)
    (hZ₂ : ∀ z, Tendsto (fun k ↦ (2 : ℝ) ^ (j₂ k) • (y₁ k - y₂ k)) atTop (𝓝 z) → z ∈ Z₂) :
    ∀ᶠ k in atTop, Disjoint
      ((scaleShiftHomeomorph (j₁ k) (y₁ k)) ''
        ({x : EuclideanSpace ℝ (Fin N) | r < ‖x‖ ∧ ‖x‖ < R} \ ⋃ z ∈ Z₁, closedBall z δ))
      ((scaleShiftHomeomorph (j₂ k) (y₂ k)) ''
        ({x : EuclideanSpace ℝ (Fin N) | r < ‖x‖ ∧ ‖x‖ < R} \ ⋃ z ∈ Z₂, closedBall z δ)) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hdir : ∀ (a b : ℕ → ℤ) (y_a y_b : ℕ → E) (Z_a Z_b : Finset E),
      (∀ k, a k ≤ b k) →
      (Tendsto (fun k ↦ (2 : ℝ) ^ (a k) * ‖y_b k - y_a k‖) atTop atTop ∨
        (Tendsto (fun k ↦ (2 : ℝ) ^ (a k - b k)) atTop (𝓝 0) ∧
          ∃ z : E, Tendsto (fun k ↦ (2 : ℝ) ^ (a k) • (y_b k - y_a k)) atTop (𝓝 z))) →
      (∀ z, Tendsto (fun k ↦ (2 : ℝ) ^ (a k) • (y_b k - y_a k)) atTop (𝓝 z) → z ∈ Z_a) →
      ∀ᶠ k in atTop, Disjoint
        ((scaleShiftHomeomorph (a k) (y_a k)) ''
          ({x : E | r < ‖x‖ ∧ ‖x‖ < R} \ ⋃ z ∈ Z_a, closedBall z δ))
        ((scaleShiftHomeomorph (b k) (y_b k)) ''
          ({x : E | r < ‖x‖ ∧ ‖x‖ < R} \ ⋃ z ∈ Z_b, closedBall z δ)) := by
    intro a b y_a y_b Z_a Z_b hle hcases hZa
    rcases hcases with hfar | ⟨hscale, z, hz⟩
    · rw [Filter.tendsto_atTop] at hfar
      filter_upwards [hfar (2 * R + 1)] with k hk
      rw [Set.disjoint_left]
      rintro _ ⟨x₁, ⟨⟨_, hx₁R⟩, _⟩, rfl⟩ ⟨x₂, ⟨⟨_, hx₂R⟩, _⟩, heq⟩
      simp only [scaleShiftHomeomorph_apply] at heq
      have hmul := congrArg (fun v : E ↦ (2 : ℝ) ^ (a k) • v) heq
      simp only [smul_add, smul_smul, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), add_neg_cancel,
        zpow_zero, one_smul] at hmul
      have hdiff : (2 : ℝ) ^ (a k) • (y_b k - y_a k) =
          x₁ - (2 : ℝ) ^ (a k - b k) • x₂ := by
        rw [smul_sub, sub_eq_iff_eq_add]
        calc (2 : ℝ) ^ (a k) • y_b k
            = ((2 : ℝ) ^ (a k + -b k) • x₂ + (2 : ℝ) ^ (a k) • y_b k) -
                (2 : ℝ) ^ (a k + -b k) • x₂ := by abel
          _ = (x₁ + (2 : ℝ) ^ (a k) • y_a k) - (2 : ℝ) ^ (a k + -b k) • x₂ := by rw [hmul]
          _ = (x₁ - (2 : ℝ) ^ (a k - b k) • x₂) + (2 : ℝ) ^ (a k) • y_a k := by
              rw [sub_eq_add_neg]; abel
      have hpow_le : (2 : ℝ) ^ (a k - b k) ≤ 1 := by
        simpa using zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (sub_nonpos.2 (hle k))
      have hnorm_rhs : ‖x₁ - (2 : ℝ) ^ (a k - b k) • x₂‖ ≤ 2 * R := by
        calc ‖x₁ - (2 : ℝ) ^ (a k - b k) • x₂‖
            ≤ ‖x₁‖ + ‖(2 : ℝ) ^ (a k - b k) • x₂‖ := norm_sub_le _ _
          _ = ‖x₁‖ + (2 : ℝ) ^ (a k - b k) * ‖x₂‖ := by
              rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg two_pos.le _)]
          _ ≤ R + 1 * R := add_le_add hx₁R.le
              (mul_le_mul hpow_le hx₂R.le (norm_nonneg _) zero_le_one)
          _ = 2 * R := by ring
      have hnorm_lhs : ‖(2 : ℝ) ^ (a k) • (y_b k - y_a k)‖ =
          (2 : ℝ) ^ (a k) * ‖y_b k - y_a k‖ := by
        rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg two_pos.le _)]
      rw [← hdiff, hnorm_lhs] at hnorm_rhs
      linarith
    · have hzZ : z ∈ Z_a := hZa z hz
      have hRpos : 0 < R := hr.trans hR
      have h1 := (Metric.tendsto_nhds.1 hscale) (δ / (2 * R)) (by positivity)
      have h2 := (Metric.tendsto_nhds.1 hz) (δ / 2) (by positivity)
      filter_upwards [h1, h2] with k hk1 hk2
      rw [Set.disjoint_left]
      rintro _ ⟨x₁, ⟨⟨_, hx₁R⟩, hx₁Z⟩, rfl⟩ ⟨x₂, ⟨⟨_, hx₂R⟩, _⟩, heq⟩
      have hx₁_far : δ < ‖x₁ - z‖ := by
        by_contra hle'
        push Not at hle'
        exact hx₁Z (mem_biUnion hzZ (mem_closedBall.2 (by simpa [dist_eq_norm] using hle')))
      simp only [scaleShiftHomeomorph_apply] at heq
      have hmul := congrArg (fun v : E ↦ (2 : ℝ) ^ (a k) • v) heq
      simp only [smul_add, smul_smul, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), add_neg_cancel,
        zpow_zero, one_smul] at hmul
      have hdiff : x₁ - z =
          ((2 : ℝ) ^ (a k) • (y_b k - y_a k) - z) + (2 : ℝ) ^ (a k - b k) • x₂ := by
        rw [smul_sub]
        calc x₁ - z
            = (x₁ + (2 : ℝ) ^ (a k) • y_a k) - (2 : ℝ) ^ (a k) • y_a k - z := by abel
          _ = ((2 : ℝ) ^ (a k + -b k) • x₂ + (2 : ℝ) ^ (a k) • y_b k) -
                (2 : ℝ) ^ (a k) • y_a k - z := by rw [← hmul]
          _ = ((2 : ℝ) ^ (a k) • y_b k - (2 : ℝ) ^ (a k) • y_a k - z) +
                (2 : ℝ) ^ (a k - b k) • x₂ := by rw [sub_eq_add_neg]; abel
      have hpow_lt : (2 : ℝ) ^ (a k - b k) < δ / (2 * R) := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (zpow_pos two_pos _)] at hk1
        exact hk1
      have hterm2 : ‖(2 : ℝ) ^ (a k - b k) • x₂‖ ≤ δ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg two_pos.le _)]
        calc (2 : ℝ) ^ (a k - b k) * ‖x₂‖
            ≤ (δ / (2 * R)) * R :=
              mul_le_mul hpow_lt.le hx₂R.le (norm_nonneg _) (by positivity)
          _ = δ / 2 := by field_simp [hRpos.ne']
      have htri : ‖x₁ - z‖ ≤
          ‖(2 : ℝ) ^ (a k) • (y_b k - y_a k) - z‖ + ‖(2 : ℝ) ^ (a k - b k) • x₂‖ := by
        rw [hdiff]; exact norm_add_le _ _
      rw [dist_eq_norm] at hk2
      linarith
  rcases hsep with ⟨hle, hcases⟩ | ⟨hle, hcases⟩
  · exact hdir j₁ j₂ y₁ y₂ Z₁ Z₂ hle hcases hZ₁
  · exact (hdir j₂ j₁ y₂ y₁ Z₂ Z₁ hle hcases hZ₂).mono fun _ h ↦ h.symm

private lemma totalVariationOn_bot_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (μ : Measure E) (u : E → ℝ) : totalVariationOn μ (⊥ : Opens E) u = 0 := by
  refine le_antisymm (totalVariationOn_le_iff.2 fun φ _ ↦ ?_) zero_le
  have hφ0 : φ = 0 := by
    ext x
    exact image_eq_zero_of_notMem_tsupport fun h ↦ False.elim (φ.tsupport_subset h)
  simp [hφ0]

/-- **Energy splitting across pairwise orthogonal frames (`arXiv:2112.02327v1`, Section 2,
Theorem 2.4).** If `u : ℕ → DotBV(ℝ^N)` ($N \ge 2$) is norm-bounded, `(j n, y n)` are pairwise
asymptotically orthogonal, and `(DotBV.scaleShift (j n k) (y n k)).symm (u k)` converges weakly to
`w n` for every `n`, then `Summable (fun n ↦ ‖w n‖)` and
`∑' n, ‖w n‖ ≤ liminf (fun k ↦ ‖u k‖) atTop`. -/
theorem tsum_norm_profile_le_liminf {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    {B : ℝ} (hB : ∀ k, ‖u k‖ ≤ B)
    {j : ℕ → ℕ → ℤ} {y : ℕ → ℕ → EuclideanSpace ℝ (Fin N)}
    (horth : ∀ m n, m ≠ n → IsOrthogonalScaleShift N (j n) (j m) (y n) (y m))
    {w : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    (hweak : ∀ n, DotBV.TendstoWeak atTop
      (fun k ↦ (DotBV.scaleShift (j n k) (y n k)).symm (u k)) (w n)) :
    Summable (fun n ↦ ‖w n‖) ∧ ∑' n, ‖w n‖ ≤ liminf (fun k ↦ ‖u k‖) atTop := by
  classical
  have _ := nontrivial_euclideanSpace_energy N
  let E := EuclideanSpace ℝ (Fin N)
  have hcobdd_u : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖u k‖) :=
    ⟨B, fun a ha ↦ let ⟨x, hxa, hxb⟩ := (ha.and (eventually_map.2 (.of_forall hB))).exists
      hxa.trans hxb⟩
  have hbdd_u : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖u k‖) :=
    ⟨0, eventually_map.2 (.of_forall fun k ↦ norm_nonneg (u k))⟩
  have hlim_nonneg : 0 ≤ liminf (fun k ↦ ‖u k‖) atTop :=
    le_liminf_of_le hcobdd_u (.of_forall fun k ↦ norm_nonneg (u k))
  have hfin_sum : ∀ M : ℕ, ∑ n ∈ Finset.range M, ‖w n‖ ≤ liminf (fun k ↦ ‖u k‖) atTop := by
    intro M
    rcases Nat.eq_zero_or_pos M with rfl | hM_pos
    · simpa using hlim_nonneg
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨φ₀, hφ₀_lim, hφ₀_atTop⟩ := exists_seq_tendsto_liminf (u := fun k ↦ ‖u k‖)
        (hb := hbdd_u) (hc := hcobdd_u)
      let u₁ : ℕ → DotBV (volume : Measure E) := fun k ↦ u (φ₀ k)
      let j₁ : ℕ → ℕ → ℤ := fun n k ↦ j n (φ₀ k)
      let y₁ : ℕ → ℕ → E := fun n k ↦ y n (φ₀ k)
      have horth₁ : ∀ m n, m ≠ n → IsOrthogonalScaleShift N (j₁ n) (j₁ m) (y₁ n) (y₁ m) := by
        intro m n hmn
        rw [isOrthogonalScaleShift_iff]
        exact ((isOrthogonalScaleShift_iff _ _ _ _ _).1 (horth m n hmn)).comp hφ₀_atTop
      obtain ⟨ψ, hψ_mono, hsep⟩ := exists_subseq_pairwise_pairSeparated horth₁
        (Finset.range M).offDiag (fun p hp ↦ (Finset.mem_offDiag.1 hp).2.2)
      let u₂ : ℕ → DotBV (volume : Measure E) := fun k ↦ u₁ (ψ k)
      let j₂ : ℕ → ℕ → ℤ := fun n k ↦ j₁ n (ψ k)
      let y₂ : ℕ → ℕ → E := fun n k ↦ y₁ n (ψ k)
      have hu₂_lim : Tendsto (fun k ↦ ‖u₂ k‖) atTop (𝓝 (liminf (fun k ↦ ‖u k‖) atTop)) :=
        hφ₀_lim.comp hψ_mono.tendsto_atTop
      have hweak₂ (n : ℕ) : DotBV.TendstoWeak atTop
          (fun k ↦ (DotBV.scaleShift (j₂ n k) (y₂ n k)).symm (u₂ k)) (w n) :=
        (hweak n).comp (hφ₀_atTop.comp hψ_mono.tendsto_atTop)
      let Z : ℕ → Finset E := fun n ↦
        (Finset.range M).biUnion fun m ↦
          if h : ∃ z : E, Tendsto (fun k ↦ (2 : ℝ) ^ (j₂ n k) • (y₂ m k - y₂ n k)) atTop (𝓝 z)
          then {Classical.choose h}
          else ∅
      have hZ_mem : ∀ n m, m ∈ Finset.range M → ∀ z : E,
          Tendsto (fun k ↦ (2 : ℝ) ^ (j₂ n k) • (y₂ m k - y₂ n k)) atTop (𝓝 z) → z ∈ Z n := by
        intro n m hm z hz
        simp only [Z, Finset.mem_biUnion]
        refine ⟨m, hm, ?_⟩
        have hex : ∃ z' : E,
            Tendsto (fun k ↦ (2 : ℝ) ^ (j₂ n k) • (y₂ m k - y₂ n k)) atTop (𝓝 z') := ⟨z, hz⟩
        rw [dite_eq_left hex, Finset.mem_singleton]
        exact tendsto_nhds_unique hz (Classical.choose_spec hex)
      let η : ℝ := ε / (4 * (M : ℝ))
      have hη_pos : 0 < η := by positivity
      choose r_n R_n δ_n hr_n hR_n hδ_n hloc_n using
        fun n : ℕ ↦ exists_puncturedAnnulus_totalVariationOn_ge hN (w n) (Z n) hη_pos
      let S_M : Finset ℕ := Finset.range M
      have hS_ne : S_M.Nonempty := ⟨0, Finset.mem_range.2 hM_pos⟩
      set r : ℝ := S_M.inf' hS_ne r_n
      set R : ℝ := S_M.sup' hS_ne R_n
      set δ : ℝ := S_M.inf' hS_ne δ_n
      have hr_pos : 0 < r := (Finset.lt_inf'_iff hS_ne).2 fun n _ ↦ hr_n n
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hS_ne).2 fun n _ ↦ hδ_n n
      have hr_le (n : ℕ) (hn : n ∈ S_M) : r ≤ r_n n := Finset.inf'_le r_n hn
      have hR_le (n : ℕ) (hn : n ∈ S_M) : R_n n ≤ R := Finset.le_sup' R_n hn
      have hδ_le (n : ℕ) (hn : n ∈ S_M) : δ ≤ δ_n n := Finset.inf'_le δ_n hn
      have hR_gt : r < R := (hr_le 0 (Finset.mem_range.2 hM_pos)).trans_lt
        ((hR_n 0).trans_le (hR_le 0 (Finset.mem_range.2 hM_pos)))
      let A : ℕ → Opens E := fun n ↦
        ⟨{x : E | r < ‖x‖ ∧ ‖x‖ < R} \ ⋃ z ∈ Z n, closedBall z δ,
          ((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)).sdiff
            (isClosed_biUnion_finset fun z _ ↦ isClosed_closedBall)⟩
      have hA_bound : ∀ n ∈ S_M,
          ‖w n‖ - η ≤ (totalVariationOn volume (A n) (w n : E → ℝ)).toReal := by
        intro n hn
        refine (hloc_n n).trans (ENNReal.toReal_mono
          (ne_top_of_le_ne_top (w n).totalVariationOn_lt_top.ne (totalVariationOn_mono le_top))
          (totalVariationOn_mono fun x hx ↦ ?_))
        refine ⟨⟨(hr_le n hn).trans_lt hx.1.1, hx.1.2.trans_le (hR_le n hn)⟩, fun hmem ↦ hx.2 ?_⟩
        simp only [mem_iUnion, exists_prop] at hmem ⊢
        obtain ⟨z, hzZ, hxb⟩ := hmem
        exact ⟨z, hzZ, closedBall_subset_closedBall (hδ_le n hn) hxb⟩
      let U : ℕ → ℕ → Opens E := fun n k ↦
        ⟨(scaleShiftHomeomorph (j₂ n k) (y₂ n k)) '' (A n : Set E),
          (scaleShiftHomeomorph (j₂ n k) (y₂ n k)).isOpenMap _ (A n).isOpen⟩
      have hdisj_all : ∀ᶠ k in atTop,
          ∀ p ∈ S_M.offDiag, Disjoint (U p.1 k : Set E) (U p.2 k : Set E) := by
        rw [eventually_all_finset]
        intro p hp
        have hp' := Finset.mem_offDiag.1 hp
        exact eventually_disjoint_of_pairSeparated (hsep p hp) hr_pos hR_gt hδ_pos
          (fun z hz ↦ hZ_mem p.1 p.2 hp'.2.1 z hz)
          (fun z hz ↦ hZ_mem p.2 p.1 hp'.1 z hz)
      have hsum_U_le : ∀ᶠ k in atTop,
          ∑ n ∈ S_M, (totalVariationOn volume (U n k) (u₂ k : E → ℝ)).toReal ≤ ‖u₂ k‖ := by
        filter_upwards [hdisj_all] with k hk
        have hdisj_pair : (S_M : Set ℕ).PairwiseDisjoint fun n ↦ (U n k : Set E) := by
          intro n hn m hm hnm
          exact hk (n, m) (Finset.mem_offDiag.2 ⟨hn, hm, hnm⟩)
        have hsup_eq : ∑ n ∈ S_M, totalVariationOn volume (U n k) (u₂ k : E → ℝ) =
            totalVariationOn volume (⨆ n ∈ S_M, U n k) (u₂ k : E → ℝ) := by
          clear hdisj_all hk
          revert hdisj_pair
          induction S_M using Finset.induction_on with
          | empty => intro _; simp [totalVariationOn_bot_eq_zero]
          | @insert a S ha ih =>
            intro hdisj_pair
            rw [Finset.sum_insert ha, Finset.iSup_insert,
              totalVariationOn_sup_of_disjoint ((u₂ k).locallyIntegrable.locallyIntegrableOn _),
              ih (hdisj_pair.subset (Finset.subset_insert _ _))]
            rw [disjoint_iff, Opens.ext_iff, Opens.coe_inf, Opens.coe_iSup, Opens.coe_bot,
              Set.eq_empty_iff_forall_notMem]
            rintro x ⟨hxa, hxs⟩
            simp only [Opens.coe_iSup, mem_iUnion, exists_prop] at hxs
            obtain ⟨m, hm, hxm⟩ := hxs
            exact Set.disjoint_left.1
              (hdisj_pair (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hm)
                (fun h ↦ ha (h ▸ hm))) hxa hxm
        have hle_enn : ∑ n ∈ S_M, totalVariationOn volume (U n k) (u₂ k : E → ℝ) ≤
            ENNReal.ofReal ‖u₂ k‖ := by
          rw [hsup_eq, DotBV.ofReal_norm (u₂ k)]
          exact totalVariationOn_mono le_top
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
        rw [ENNReal.toReal_sum (fun n _ ↦ ne_top_of_le_ne_top (u₂ k).totalVariationOn_lt_top.ne
          (totalVariationOn_mono le_top)), ENNReal.toReal_ofReal (norm_nonneg (u₂ k))] at hto
        exact hto
      have hterm_liminf (n : ℕ) (hn : n ∈ S_M) : ‖w n‖ - η ≤
          liminf (fun k ↦ (totalVariationOn volume (U n k) (u₂ k : E → ℝ)).toReal) atTop := by
        refine (hA_bound n hn).trans ((toReal_totalVariationOn_le_liminf_of_tendstoWeak
          (fun k ↦ by
            rw [LinearIsometryEquiv.norm_map (DotBV.scaleShift (j₂ n k) (y₂ n k)).symm]
            exact hB (φ₀ (ψ k))) (hweak₂ n) (A n)).trans_eq ?_)
        congr 1 with k
        exact congrArg ENNReal.toReal
          (totalVariationOn_scaleShift_symm_eq (j₂ n k) (y₂ n k) (A n) (u₂ k))
      have hev_terms : ∀ᶠ k in atTop,
          ∀ n ∈ S_M, ‖w n‖ - 2 * η ≤ (totalVariationOn volume (U n k) (u₂ k : E → ℝ)).toReal := by
        rw [eventually_all_finset]
        intro n hn
        exact (eventually_lt_of_lt_liminf (by linarith [hterm_liminf n hn] :
          ‖w n‖ - 2 * η < liminf (fun k ↦ (totalVariationOn volume (U n k) (u₂ k : E → ℝ)).toReal)
            atTop)
          ⟨0, eventually_map.2 (.of_forall fun _ ↦ ENNReal.toReal_nonneg)⟩).mono fun _ h ↦ h.le
      have hev_u₂ : ∀ᶠ k in atTop, ‖u₂ k‖ ≤ liminf (fun k ↦ ‖u k‖) atTop + ε / 2 :=
        hu₂_lim.eventually (ge_mem_nhds (by linarith :
          liminf (fun k ↦ ‖u k‖) atTop < liminf (fun k ↦ ‖u k‖) atTop + ε / 2))
      obtain ⟨k₀, hk_terms, hk_sum, hk_u₂⟩ :=
        (hev_terms.and (hsum_U_le.and hev_u₂)).exists
      have hsub_sum : ∑ n ∈ Finset.range M, (‖w n‖ - 2 * η) =
          (∑ n ∈ Finset.range M, ‖w n‖) - ε / 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp [η]
        have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM_pos.ne'
        field_simp [hM0]
        ring
      have hcomb : ∑ n ∈ Finset.range M, (‖w n‖ - 2 * η) ≤
          liminf (fun k ↦ ‖u k‖) atTop + ε / 2 :=
        (Finset.sum_le_sum hk_terms).trans (hk_sum.trans hk_u₂)
      linarith
  have hsumm : Summable (fun n ↦ ‖w n‖) :=
    summable_of_sum_range_le (fun n ↦ norm_nonneg (w n)) hfin_sum
  exact ⟨hsumm, Real.tsum_le_of_sum_range_le (fun n ↦ norm_nonneg (w n)) hfin_sum⟩

/-- Whenever `Summable (fun n ↦ ‖w n‖)` in `DotBV(ℝ^N)`, the partial sums
`fun M k ↦ ∑ n ∈ Finset.range M, DotBV.scaleShift (j n k) (y n k) (w n)` converge in `DotBV(ℝ^N)`
uniformly in `k : ℕ` to `fun k ↦ ∑' n, DotBV.scaleShift (j n k) (y n k) (w n)`. -/
theorem tendstoUniformly_sum_scaleShift {N : ℕ} [NeZero N]
    {j : ℕ → ℕ → ℤ} {y : ℕ → ℕ → EuclideanSpace ℝ (Fin N)}
    {w : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    (hsum : Summable (fun n ↦ ‖w n‖)) :
    TendstoUniformly
      (fun M k ↦ ∑ n ∈ Finset.range M, DotBV.scaleShift (j n k) (y n k) (w n))
      (fun k ↦ ∑' n, DotBV.scaleShift (j n k) (y n k) (w n)) atTop := by
  have _ := nontrivial_euclideanSpace_energy N
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have htail_lim : Tendsto (fun M ↦ ∑' n, ‖w (n + M)‖) atTop (𝓝 0) := by
    have heq : (fun M ↦ ∑' n, ‖w (n + M)‖) =
        fun M ↦ (∑' n, ‖w n‖) - ∑ n ∈ Finset.range M, ‖w n‖ := by
      ext M
      exact eq_sub_of_add_eq' (hsum.sum_add_tsum_nat_add M)
    rw [heq]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' n, ‖w n‖)).sub hsum.tendsto_sum_tsum_nat
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_nhds.1 htail_lim (ε / 2)
    (by linarith)).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop M₀] with M hM k
  have hsk : Summable (fun n ↦ DotBV.scaleShift (j n k) (y n k) (w n)) := by
    refine Summable.of_norm ?_
    simpa only [LinearIsometryEquiv.norm_map (DotBV.scaleShift (j _ k) (y _ k))] using hsum
  have hsplit : (∑' n, DotBV.scaleShift (j n k) (y n k) (w n)) -
      ∑ n ∈ Finset.range M, DotBV.scaleShift (j n k) (y n k) (w n) =
      ∑' n, DotBV.scaleShift (j (n + M) k) (y (n + M) k) (w (n + M)) := by
    rw [← hsk.sum_add_tsum_nat_add M, add_sub_cancel_left]
  rw [dist_eq_norm, hsplit]
  have htail : Summable (fun n ↦ ‖DotBV.scaleShift (j (n + M) k) (y (n + M) k) (w (n + M))‖) := by
    simpa only [LinearIsometryEquiv.norm_map (DotBV.scaleShift _ _)] using
      (summable_nat_add_iff M).2 hsum
  calc ‖∑' n, DotBV.scaleShift (j (n + M) k) (y (n + M) k) (w (n + M))‖
      ≤ ∑' n, ‖DotBV.scaleShift (j (n + M) k) (y (n + M) k) (w (n + M))‖ :=
        norm_tsum_le_tsum_norm htail
    _ = ∑' n, ‖w (n + M)‖ := by
        simp only [LinearIsometryEquiv.norm_map (DotBV.scaleShift _ _)]
    _ ≤ |∑' n, ‖w (n + M)‖ - 0| := by
        rw [sub_zero]; exact le_abs_self _
    _ < ε / 2 := by simpa [Real.dist_eq] using hM₀ M hM
    _ < ε := by linarith

end EnergySplitting

end Papers.arxiv_2112_02327
